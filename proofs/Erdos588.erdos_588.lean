import FormalConjectures.ErdosProblems.«588»
/-! Erdős 588 -/
lemma xF{p q:Prop}(h:p)(f:p->q:=by intro u;exact_mod_cast u):q:=f h
lemma xJ{p q:Prop}(h:p)(f:p->q:=by intro u;simpa using u):q:=f h
lemma xK{p q:Prop}(h:p)(f:p->q:=by intro u;linarith only[u]):q:=f h
lemma xO{p q r:Prop}(a:p)(b:q)(f:p->q->r:=by intro u v;linarith only[u,v]):r:=f a b
lemma xS{p q:Prop}(h:p)(f:p->q:=by intro u;grind):q:=f h
lemma zG{p:Prop}(h:p:=by grind):p:=h
lemma zR{p:Prop}(h:p:=by omega):p:=h
lemma zF{p:Prop}(h:p:=by simp):p:=h
lemma zB{p:Prop}(h:p:=by bound):p:=h
lemma zW{p:Prop}(h:p:=by norm_num):p:=h
lemma zL{p:Prop}(h:p:=by positivity):p:=h
lemma zb{p:Prop}(h:p:=by linarith):p:=h
lemma zA{p:Prop}(h:p:=by order):p:=h
lemma zQ{p:Prop}(h:p:=by ring):p:=h
lemma zX{p:Prop}(h:p:=by simp_all):p:=h
lemma ze{p:Prop}(h:p:=by nlinarith):p:=h
lemma zD{p:Prop}(h:p:=by aesop):p:=h
lemma zg{p:Prop}(h:p:=by fun_prop):p:=h
section
variable{α:Type*}{f:Filter α}{p q r s t:α->Prop}
abbrev f1(a:∀ᶠ i in f,p i)(h):=(a.mono h:∀ᶠ i in f,t i)
lemma f2(a:∀ᶠ i in f,p i)(b:∀ᶠ i in f,q i)(h:∀i,p i->q i->t i):∀ᶠ i in f,t i:=(a.and b).mono zG
abbrev f3(a)(b:∀ᶠ i in f,q i)(c:∀ᶠ i in f,r i)(h:∀i,p i->q i->r i->t i):=(f2 a (b.and c) λi u v=>h i u v.1 v.2:∀ᶠ i in f,t i)
abbrev f4(a)(b)(c:∀ᶠ i in f,r i)(d:∀ᶠ i in f,s i)(h:∀i,p i->q i->r i->s i->t i):=f3 a b (c.and d) λi u v w=>h i u v w.1 w.2
end
noncomputable section
alias Filter.Eventually.ah:=Filter.Eventually.exists
alias Finset.ai:=Finset.eq_empty_or_nonempty
alias Continuous.aj:=Continuous.tendsto
alias LinearMap.aq:=LinearMap.exists_leftInverse_of_injective
alias Filter.Tendsto.aw:=Filter.Tendsto.congr'
alias Filter.Tendsto.aB:=Filter.Tendsto.const_div_atTop
alias Filter.Tendsto.aG:=Filter.Tendsto.fst_nhds
alias Continuous.aJ:=Continuous.continuousAt
alias IsOpen.aS:=IsOpen.eventually_mem
alias Filter.Tendsto.aU:=Filter.Tendsto.mono_left
alias LinearMap.aY:=LinearMap.continuous_of_finiteDimensional
alias Finset.a0:=Finset.exists_max_image
alias Filter.Tendsto.a1:=Filter.Tendsto.snd_nhds
alias Filter.Tendsto.a3:=Filter.Tendsto.prodMk_nhds
alias Filter.Eventually.a4:=Filter.Eventually.and
alias Filter.Frequently.a5:=Filter.Frequently.and_eventually
alias Finset.a6:=Finset.finite_toSet
alias Submodule.a7:=Submodule.closed_of_finiteDimensional
alias ContinuousLinearMap.a8:=ContinuousLinearMap.le_opNorm
alias Function.Commute.a9:=Function.Commute.iterate_left
alias Real.bd:=Real.norm_eq_abs
alias Filter.Tendsto.bn:=Filter.Tendsto.sub
alias IsCompact.bB:=IsCompact.ultrafilter_le_nhds'
alias Exists.bJ:=Exists.choose_spec
alias Set.Finite.bQ:=Set.Finite.mem_toFinset
alias Module.Basis.bR:=Module.Basis.sum_equivFun
alias LT.lt.bW:=LT.lt.ne'
alias Finset.bY:=Finset.exists_min_image
alias LT.lt.b1:=LT.lt.trans_eq
alias Or.b2:=Or.resolve_left
alias Eq.b3:=Eq.trans_le
open _root_ renaming Polynomial->b4,MvPolynomial->b5,Finset->b6,Fintype->b7,Continuous->b8,Fin->b9,lt_div_iff₀->cj,Nonempty->ct,Filter->cC,TopologicalSpace->cF,IsCompact->cJ,Set->cN,T2Space->cO,add_zero->cP,inv_pow->cQ,pow_add->cS,sub_nonneg->cT,le_csSup->cU,BddAbove->c0,abs_le->c1,lt_min_iff->c2,lt_min->c3,exists_nat_one_div_lt->c4,pow_zero->c5,Monotone->c6,sub_nonpos->c7,sub_eq_zero->c8,sub_sub_sub_comm->c9,add_sub_add_comm->db,add_le_add_right->dd,not_lt->dk,sub_pos->du,tendsto_one_div_add_atTop_nhds_zero_nat->dx,abs_lt->dy,self_mem_nhdsWithin->dA,ContinuousAt->dD,False->dF,exists_surjective_nat->dG,Countable->dH,Bool->dJ,zero_lt_one->d1,Not->d2,trivial->d3,zpow_sub_one->d4,zpow_add_one->d5,lt_of_le_of_ne->d6,lt_add_of_pos_right->d7,StrictMono->d8,lt_add_one->d9,neg_sub->ek,neg_div->en,add_div->eo,DecidableEq->er,lt_of_mul_lt_mul_left->ew,max_le_iff->ey,div_eq_inv_mul->eC,abs_neg->eI,zero_sub->eJ,lt_of_mul_lt_mul_right->eM,max_le->eO,two_mul->eP,continuous_snd->eQ,continuous_fst->eV,inv_mul_le_iff₀->eW,dif_neg->eX,inv_pos->eZ,inv_nonneg->e3,norm_sub_le->e4,norm_add_le->e5,sub_le_iff_le_add->e6,mul_lt_mul_of_pos_right->e7,max_eq_right->e8,add_pos_of_pos_of_nonneg->e9,add_left_cancel->fc,sub_left_inj->fj,smul_zero->fp,congrArg₂->fu,map_add->fy,map_zero->fA,Submodule->fG,map_mul->fJ,isOpen_lt->fL,IsOpen->fM,sq_le_sq->fS,PseudoMetricSpace->fU,abs_pos->f0,isCompact_univ->f5,dist_self->f6,sub_sub->f7,sub_lt_self->f8,mul_eq_zero->f9,div_self->gj,mul_neg->gk,pow_unbounded_of_one_lt->gq,congrArg->gr,add_assoc->gv,add_right_comm->gy,ge_mem_nhds->gz,one_smul->gE,div_le_one->gH,sub_sub_cancel->gJ,inv_mul_cancel₀->gK,sq_pos_of_pos->gM,neg_le_abs->gQ,div_nonpos_of_nonpos_of_nonneg->gR,exists_rat_btwn->gU,le_of_tendsto'->gX,funext->gY,SecondCountableTopology->gZ,CompactSpace->g1,tendsto_pi_nhds->g2,abs_eq_zero->g3,lt_max_iff->g4,sq_sum_le_card_mul_sum_sq->g5,norm_le_pi_norm->g6,Finite->g7,NormedSpace->g8,smul_add->g9,fwdDiff_iter_eq_sum_shift->hJ,mul_right_cancel₀->hY,gt_mem_nhds->h9,map_sum->ig,max_lt->iu,nhdsWithin_le_nhds->iy,ContinuousOn->iB,IsPreconnected->iE,mapClusterPt_iff_ultrafilter->iF,MapClusterPt->iQ,inf_le_left->i0,inf_le_right->i1,inferInstance->i2,smul_inv_smul₀->i3,le_refl->i4,continuous_norm->i5,add_lt_add->i6,dist_comm->i7,mapClusterPt_iff_frequently->i8,div_ne_zero->i9,add_halves->ja,Module->jb,AddCommGroup->jd,isClosed_le->je,zero_le_one->jf,TrivSqZeroExt->jg,Derivation->jk,AlgebraicIndependent->jl,isUnit_one->jo,CompleteSpace->jq,div_left_inj'->jr,neg_lt_neg->js,sub_neg->ju,le_self_pow₀->jv,neg_injective->jw,inv_injective->jx,neg_ne_zero->jy,sub_le_sub_right->jz,AffineSubspace->jA,mem_affineSpan_pair_iff_exists_lineMap_eq->jB,pow_le_pow_right₀->jC,IntermediateField->jD,NumberField->jE,mul_div_cancel_right₀->jF,AbsoluteValue->jG,smul_ne_zero->jH,of_decide_eq_true->jI,map_inv₀->jK,decide_eq_true->jL,one_le_pow₀->jM
open Finset renaming range->jN,expect_le->jO,expect_const->jP,expect_comm->jQ,sum_range_succ'->jR,univ->jS,univ_nonempty->jU,expect_mul->jV,sum_range_succ->jW,sum_nonneg->jX,card_pos->jY,card_univ->jZ,mem_univ->j1,sum_image->j2,sum_subset->j3,card_image_of_injOn->j4,sum_div->j5,mem_union->j6,card_union_le->j7,monotone_filter_right->j8,mem_biUnion->j9,sum_comm->ka,card_sdiff_add_card_eq_card->kc,card_le_card_sdiff_add_card->kd,mem_sdiff->kg,sdiff_subset->kh,strongInductionOn->ki,sum_eq_zero->kj,mem_range->kk,subtype->kl,mem_subtype->km,mem_Icc->ko,card_image_le->kq,card_image_of_injective->kr,disjoint_left->kt,card_biUnion->kv,card_biUnion_le->kx,le_max'->kz,mem_insert_of_mem->kA,mem_insert->kB,sum_nonpos->kD,sum_product'->kE,card_filter_add_card_filter_not->kG,card_empty->kH,card_sigma->kJ,mem_sigma->kK,card_le_one->kM,image_mono->kN,exists_min_image->kO,mem_powerset->kP,powerset_nonempty->kQ,exists_max_image->kR,exists_le_of_sum_le->kU,card_filter_le->kV,mem_product->kW,exists_subset_card_eq->kX,card_filter->kY,sum_product->kZ,mem_sub->k0,sum_card_fiberwise_eq_card_filter->k1,mem_add->k2,image_image->k3,smul_sum->k4,sum_fiberwise_of_maps_to->k5,prod_le_prod->k6
open Prod renaming ext->k7,fst_add->k8,snd->k9,fst->lg,smul_fst->lj,norm_def->lJ,snd_sub->lP,fst_sub->lZ,snd_add->l0,smul_snd->l2,dist_eq->l3,fst_neg->l4,snd_neg->l5
open LinearMap renaming injective_iff_surjective->l6,ext->l7,BilinForm->l8,IsSymm->l9,mem_range->mb,range->mj,pi->mE,congr_fun->mI,comp_apply->mJ,id->mQ,toContinuousLinearMap->mR,add_apply->mY,sub_apply->m0,id_apply->m1,mem_ker->m2,ker->m3,ker_eq_bot->m4,inl->m5,proj->m6,snd->m7,fst->m8,smul_apply->m9
open Metric renaming mem_ball->nj,tendsto_nhds->nm,eventually_nhds_iff->nt,ball_mem_nhds->ny,mem_nhds_iff->nB,sphere->nC,mem_ball_self->nF,isOpen_ball->nJ,ball->nQ
open Equiv.Perm renaming one_apply->nW,mul_apply->n1
open Nat renaming eq_zero_or_pos->n2,le_induction->n3,findGreatest_spec->n4,findGreatest->n5,ceil_le->n6,cast_succ->n7,cast_one->n8,le_findGreatest->n9,cast_sum->oa,le_succ->od,tendsto_div_const_atTop->og,cast_pos->oh,ceil_pos->oo,lt_succ_self->oq,sSup_mem->ou,cast_smul_eq_nsmul->ox,div_le_self->oz
open Classical renaming arbitrary->oD,epsilon_spec->oH,epsilon->oK,byContradiction->oQ,typeDecidableEq->oR,propDecidable->oV
open Filter renaming Tendsto->oX,tendsto_atTop->o0,eventually_atTop->o1,tendsto_id->o2,eventually_curry_iff->o3,tendsto_def->o4,eventually_congr->o5,tendsto_atTop_mono->o6,tendsto_iff_comap->o7,exists_ultrafilter_iff->o8,inter_mem->o9
open Subtype renaming ext->pa,val->po,val_injective->pr,range_coe->ps
open Polynomial renaming evalRingHom->px,derivative_mul->pB,derivative->pC,natDegree_X->pD,natDegree_mul_le->pG,natDegree_add_le->pI,natDegree_C_mul_le->pK,eval_zero->pM,eq_zero_of_natDegree_lt_card_of_eval_eq_zero->pN,eval_eq_sum_range'->pR,C_mul'->pS,coeff_smul->pU,natDegree_smul_le->pX,leadingCoeff_ne_zero->p3,eval_finsetSum->p4,coeff_eq_zero_of_natDegree_lt->p5,eq_X_add_C_of_natDegree_le_one->p6,eval_mul->p7,eval_C->p8,fwdDiff_iter_eq_zero_of_degree_lt->p9,natDegree_comp_le->qa,natDegree_lt_iff_degree_lt->qb,degree_le_natDegree->qc,mem_degreeLT->qe,iterate_derivative_eq_zero->qf,natDegree_sub_le->qg,eval_sub->qi,eval_smul->qj
open Ultrafilter renaming of->qk,of_le->ql,eventually_or->qn,eventually_not->qo,eventually_exists_mem_iff->qr
open Pi renaming zero_apply->qu,smul_apply->qw,mul_apply->qx,add_apply->qy,sub_apply->qz
open Fintype renaming expect_equiv->qA,card->qB,expect_eq_sum_div_card->qC,card_le_of_injective->qD,card_bool->qE,card_pi->qF,exists_ne_map_eq_of_card_lt->qH,piFinset->qI
open Set renaming range->qJ,mem_iUnion->qK,InjOn->qM,univ->qN,Ioo_infinite->qO,ncard_eq_toFinset_card->qP,ncard_coe_finset->qQ,MapsTo->qT
open NumberField renaming mk->qU,FinitePlace->qW,InfinitePlace->qX,mulHeight₁_eq->qY
open Submodule renaming span->qZ,subset_span->q0,span_le->q1,smul_mem->q2,sum_mem->q3,sub_mem->q4,mem_bot->q5,exists_dual_map_eq_bot_of_notMem->q6,add_mem->q7,finrank_lt_finrank_of_lt->q8,exists_le_ker_of_lt_top->q9,coe_smul->rj,coe_add->ro
open MulZeroClass renaming zero_mul->rq,mul_zero->rx
open MvPolynomial renaming pderiv->rF,induction_on->rG,coeff_C_mul->rH,coeff->rJ,coeff_zero->rZ,ext->r0,C_mul'->r2,aeval->r3,aeval_X->r4,aeval_C->r5,aeval_eq_eval->r6,funext_set->r7
open Int renaming card_Icc->r8,eq_zero_of_dvd_of_natAbs_lt_natAbs->r9,induction_on->sb,cast_natCast->sh,natAbs->sv,ofNat_inj->sx
open Equiv renaming Perm->sC,addRight->sH
open Filter.Tendsto renaming add->s0,div_const->s3,limUnder_eq->s4
open DFunLike renaming congr_fun->s5
open Module renaming finrank->s6,finBasis->s7,Basis->s8
open AffineMap renaming lineMap_apply_module->s9,lineMap->tw
open Module.Basis renaming equivFun_symm_apply->tz,ofEquivFun->tA,equivFun_ofEquivFun->tB
open SemigroupAction renaming mul_smul->tC
open Algebra renaming FormallySmooth->tI,adjoin->tQ,linearMap->tR
open Ring renaming inverse->tU
open Bool renaming true->tX,false->t3
open Algebra.FormallySmooth renaming liftOfSurjective_apply->t4,liftOfSurjective->t6,comp->t7,of_isLocalization->t8
open IntermediateField renaming adjoin->t9,subset_adjoin->uf,finiteDimensional_adjoin->ui
open Quotient renaming mk->uj,out_eq->um,eq->uo,sound->uw,out->ux,exact->uz
open EuclideanSpace renaming single->uB
open ContinuousLinearEquiv renaming apply_symm_apply->uF,symm_apply_apply->uG,prodComm->uH
open Finset.Subset renaming rfl->uI,refl->uJ
open CompactIccSpace renaming isCompact_Icc->uK
open Function.Embedding renaming subtype->uO
open Max renaming max->uP
open Prod.mk renaming inj->uQ,injEq->uU,eta->uV
open Function renaming invFun->uW,leftInverse_invFun->uX,ne_iff->uY,injective_id->uZ,Commute->u1,iterate_add_apply->u2,comp_apply->u3
open Dist renaming dist->u4
open Real renaming sqrt->u5,sqrt_zero->u6
open Insert renaming insert->u7
open Infinite renaming exists_notMem_finset->u8
open Fin renaming cons->u9,cases->vb
open Eq renaming trans->vc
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
alias Filter.Tendsto.mc:=Filter.Tendsto.mul_const
alias Filter.Tendsto.sc:=Filter.Tendsto.sub_const
alias LE.le.t:=LE.le.trans
alias LE.le.tl:=LE.le.trans_lt
alias LE.le.tq:=LE.le.trans_eq
alias LT.lt.neG:=LT.lt.not_ge
alias LT.lt.te:=LT.lt.trans_le
open _root_ renaming Real->R0,Real->O,Nat->N0,Rat->QQ,Int->ZZ,nhds->N2,Real->R,Nat->N,abs_sub_comm->aC,abs_sub_le->aL,mul_div_cancel₀->dc,sub_zero->bZ,mul_comm->Mc,le_mul_of_one_le_left->lu,mul_div_assoc->Md,one_mul->om,mul_pos->MP,sub_self->bf,IsAlgebraic->Ia,pow_le_pow_left₀->Pw,le_rfl->LR,sub_add_cancel->ub,dist_zero_right->dz,le_of_mul_le_mul_right->lr,lt_of_lt_of_le->lO,continuous_const->Cc,le_abs_self->LA,le_of_tendsto->Lt,tendsto_nhds_unique->tu,div_eq_mul_inv->DQ,abs_zero->aZ,abs_div->av,abs_add_le->aA,zero_add->za,mul_ne_zero->mz,mul_le_of_le_one_right->Mo,dist_eq_norm->de,ge_of_tendsto->gf,congrFun->CF,le_of_mul_le_mul_left->LM,add_sub_cancel_left->af,le_total->la,le_of_sq_le_sq->LQ,min_le_right->mH,mul_one->mo,abs_sub->AS,pi_norm_le_iff_of_nonneg->Pn,if_pos->ip,if_neg->In,tendsto_finsetSum->tF,min_le_left->mL,le_of_eq->lq,inv_mul_eq_div->iq,map_smul->Mp,zero_lt_one->zo,sub_div->SD,one_ne_zero->Oz,add_mul->AM,smul_sub->Ss,mul_sub->Ml,div_lt_iff₀->DI,dif_pos->Dp,add_sub_cancel_right->au,squeeze_zero->Sq,lt_of_not_ge->ln,one_pos->oP,div_le_div_iff₀->DD,sq_abs->sa,le_of_tendsto_of_tendsto'->LO,le_of_lt->lF,le_of_tendsto_of_tendsto->lL,add_comm->Ad,zero_ne_one->zO,map_sub->mS,le_antisymm->ly,continuous_apply->nY,pos_of_mul_pos_right->pg,norm_smul->nr,mul_add->MD,exists_nat_gt->Eg,mul_right_comm->uL,add_nonneg->aN,pow_succ'->pW,div_pos->DV,tendsto_nhdsWithin_of_tendsto_nhds->tW,div_nonneg->dn,half_lt_self->Hl,pow_succ->pw,sq_pos_of_ne_zero->pz,mul_self_nonneg->mn,mul_pow->mw,squeeze_zero'->Sz,dist_triangle->Dt,norm_sub_norm_le->nN,inv_smul_smul₀->iV,sub_eq_add_neg->sE,mul_inv_cancel->ic,le_mul_of_one_le_right->lR,zero_div->zd,mul_left_cancel₀->ue,zpow_natCast->zn,norm_nonneg->Ng,max_eq_left->mq,mul_inv_cancel₀->mZ,nonneg_of_mul_nonneg_right->nO,inv_ne_zero->iz,smul_smul->sS,mul_div_cancel_left₀->Dc,sub_mul->sM,div_eq_iff->dQ
open _root_.Nat renaming mul_le_mul_right->NM,cast_mul->cM,mul_le_mul_left->ml,le_of_lt_succ->nL,le_ceil->lC,lt_succ_of_le->nS,add_le_add_right->Na,zero_le->nZ,le_mul_of_pos_left->np,cast_add->CA,add_le_add->aa,succ_pos->SU,cast_zero->cz,add_le_add_left->nA
open Real renaming dist_eq->Dq,sq_sqrt->qs
open Metric renaming mem_closedBall->mB,closedBall->cB
open Finset renaming mul_sum->Mu,mem_insert_self->ei,expect_add_distrib->ED,abs_sum_le_sum_abs->AB,card_le_mul_card_image_of_maps_to->Rm,expect_sub_distrib->Ed,sum_apply->sY,card_product->Cr,induction_on->iO,sum_filter->sf,expect_congr->ec,sum_mul->SM,card_eq_sum_card_fiberwise->cq,card_range->Cd,mem_product->mm,single_le_sum->oS,expect_nonneg->En,abs_expect_le->AE,mul_expect->mx,filter_subset_filter->ff
open Function renaming comp_apply->ca,iterate_succ_apply'->ia,iterate_succ_apply->IS,comp_def->CD,uncurry->uC
open Set renaming mem_univ->MU,finite_Iic->fI,indicator_of_notMem->Io
open Fintype renaming card_fin->cf,expect_const->eK,card_prod->rd,card_coe->cD,sum_prod_type->Sy
open MeasureTheory renaming integral_pos_of_integrable_nonneg_nonzero->iP,setIntegral_eq_integral_of_forall_compl_eq_zero->sF
open Filter renaming tendsto_atTop_mono'->TA
open _root_ renaming mul_le_mul_of_nonneg_right->mulR,mul_le_mul_of_nonneg_left->mulL,abs_nonneg->An,add_le_add->Aa,tendsto_const_nhds->Tc,smul_eq_mul->sQ,mul_nonneg->mN,div_le_div_of_nonneg_right->dv,le_trans->Ln,sq_nonneg->sN,div_le_iff₀->Di,le_div_iff₀->Li,le_add_of_nonneg_right->AR,le_add_of_nonneg_left->aD,nsmul_eq_mul->nE,div_mul_cancel₀->divC,tendsto_order->To,abs_of_nonneg->Ao,tendsto_nhds_unique_of_eventuallyEq->LU,congrArg->cA,tendsto_natCast_atTop_atTop->NL,NormedAddCommGroup->NA,le_max_left->Lx,le_max_right->lX,sub_sub_sub_cancel_right->uu,half_pos->Hp,abs_mul->Am,mul_assoc->mA,FiniteDimensional->FD,zero_le_one->zl,abs_of_pos->ao,lt_of_le_of_lt->LL,mul_le_of_le_one_left->mO,le_of_not_gt->lN,div_mul_eq_mul_div->Dd,sub_ne_zero->SZ,gt_mem_nhds->gx,mul_left_comm->Mf,isCompact_closedBall->iC,mul_le_mul->MM
open Function renaming Injective->Ij,Surjective->SJ,Bijective->Bj
open Real renaming norm_eq_abs->na
open _root_.Nat renaming cast_nonneg->CN,cast_le->Cl
open Finset renaming mem_filter->mf,mem_image->mG,mem_image_of_mem->mi,mem_union_left->mU,mem_union_right->ur,card_le_card->CL,card_le_card_of_injOn->cI,sum_congr->Sc,sum_le_sum->su,expect_le_expect->EE,expect_eq_sum_div_card->ee,sum_const->sK,sum_sub_distrib->Sd,sum_add_distrib->Sa,sum_le_sum_of_subset_of_nonneg->Sl,filter_subset->fb
open Filter renaming eventually_gt_atTop->eG,eventually_ge_atTop->EG,eventually_all_finite->ef,eventually_all->Ea,eventually_all_finset->eF,atTop->aT
open MeasureTheory renaming Integrable->iG
open scoped EuclideanGeometry in
private abbrev E2:=ℝ²
private abbrev RP:=b4 R
private abbrev MR(σ:Type*):=b5 σ R
private abbrev FS:=b6
private abbrev fT:=b7
private abbrev Lf:=@oX
private abbrev CT:=@b8
private abbrev F4:=b9 4
namespace FL
structure FA where
 o:FS E2
 c:FS E2
 g:E2->F4->E2
namespace FR
namespace Average
variable{α:Type*}
def shf(π:sC α)(m)(f:α->R)(x):=(𝔼 k∈jN m,f ((π^k) x):R)
abbrev q(h)(m)(f:α->R)(x):=show shf h m f x=(∑k∈jN m,_)/m by rw[shf,ee,Cd]
@[simp] lemma HZ(h)(f:α->R)(x):shf h 0 f x=0:=by simp[q]
section
variable(π:sC α)(m:N)
include π m
lemma Hb(f)(x):|shf π m f x|<=shf π m (λy=>|f y|) x:=AE ..
lemma sU(f g)(x):shf π m (λy=>f y-g y) x=shf π m f x-shf π m g x:=Ed ..
lemma UY{f g}(h:∀x,f x<=g x)(x):shf π m f x<=shf π m g x:=EE λ_ _=>h _
lemma PC{f}{M}(H:0<=M)(h:∀x,f x<=M)(x):shf π m f x<=M:=by
 rcases n2 m with rfl|hm;·exact xJ H
 ·exact jO zG<|λk _=>h _
lemma Hf{f}{M}(H:0<=M)(h:∀x,|f x|<=M)(x):|shf π m f x|<=M:=(Hb ..).t<|by grind[PC]
end
lemma PM[fT α](h:sC α)(f:α->R):𝔼 x,f (h x)=𝔼 x,f x:=qA h _ _<|λ_=>rfl
lemma sm[fT α](h){m}(hm:0< m)(f:α->R):𝔼 x,shf h m f x=𝔼 x,f x:=by unfold shf;rw[jQ];simp[PM];exact jP zG _
lemma QI[fT α](h){m}(M:0< m)(f:α->R):𝔼 x,|shf h m f x|<=𝔼 x,|f x|:=(EE (λ_ _=>Hb ..)).tq<|sm _ M _
abbrev Pt:=R×R
def P(p:Pt)(s t:R):Pt:=(uP p.1<|p.2+s,uP p.2<|p.1-t)
def up(c:R)(p:Pt):Pt:=(uP c 0+p.1,uP (-c) 0+p.2)
lemma SC(c)(p)(s t):up c (P p s t)=P (up c p) (s+c) (t+c):=by simp[up,P];grind
def Ee(d:R)(p q:Pt):Prop:=0<=q.2-p.2/\q.2-p.2<=q.1-p.1/\q.1-p.1<=q.2-p.2+d/\(p.2<p.1->d<=q.1-p.1)
def zz(d:R)(p q:Pt):=if p.2<p.1 then q.1-p.1 else q.2-p.2+d/2
lemma Ww{d p q}(s t)(H:Ee d p q):let u:=P p s t;let v:=P q (s+d) t
 Ee d u v/\q.1-p.1<=v.1-u.1/\zz d p q<=zz d u v/\((p.2<p.1↔u.2<u.1)\/zz d p q+d/2<=zz d u v):=by simp only[Ee,zz,P] at*;grind
section
variable(h:sC α)(f:α->R)(a b:R)
def bb(c:R)(n:N)(x):=∑j∈jN n,f ((h^j) x)-c*n
def pp:N->α->Pt | 0,_=>(0,0) | n+1,x=>P (pp n x) (bb h f b (n+1) x)<|bb h f a (n+1) x
def qq(n)(x):=up (f x-a)<|pp h f a b n<|h x
lemma Wx(c n x):bb h f c (n+1) x=bb h f c n (h x)+f x-c:=by simp[bb,jR,pw];ring
lemma Wv(n x):qq h f a b (n+1) x=P (qq h f a b n x) (bb h f b (n+2) x+(b-a)) (bb h f a (n+2) x):=by rw[qq,qq,pp,SC,Wx h f b<|n+1,Wx h f a<|n+1];congr 1<;>ring
def GG (n:N)(x):=zz (b-a) (pp h f a b (n+1) x)<|qq h f a b n x
variable{a b}(e:a<b)
include e
lemma pg(n:N)(x):Ee (b-a) (pp h f a b (n+1) x)<|qq h f a b n x:=by induction n with
 |zero=>simp[pp,qq,up,P,Ee,bb];grind |succ n ih=>rw[Wv,pp];exact(Ww _ _ ih).1
lemma zm(n k:N)(x)(l:n<=k):let p:=pp h f a b (n+1) x;let u:=pp h f a b (k+1) x
 (qq h f a b n x).1-p.1<=(qq h f a b k x).1-u.1/\GG h f a b n x<=GG h f a b k x/\((p.2<p.1↔u.2<u.1)\/GG h f a b n x+(b-a)/2<=GG h f a b k x):=by induction k,l using n3 with
 |base=>simp |succ k _ ih=>have E:=(Ww (bb h f b (k+2) x) (bb h f a (k+2) x)<|pg h f e k x).2;simp only[GG,show pp h f a b (k+2) x=_ from pp.eq_2 _ _ _ _ _ _,Wv] at*;grind
lemma posG{n:N}{x}(g:b<shf h (n+1) f x):(pp h f a b (n+1) x).2<(pp h f a b (n+1) x).1:=by rw[q,cj<|by positivity] at g;have w:=mulR e.le (CN<|n+1:(0:R)<=_);rw[pp];simp only[P,bb];grind
lemma VM{n:N}{x}(g:shf h (n+1) f x<a):¬(pp h f a b (n+1) x).2<(pp h f a b (n+1) x).1:=by rw[q,DI<|by positivity] at g;have w:=mulR e.le (CN<|n+1:(0:R)<=_);rw[pp];simp only[P,bb];grind
lemma dm[fT α](n:N):𝔼 x,((qq h f a b n x).1-(pp h f a b (n+1) x).1)<=𝔼 x,uP (f x-a) 0:=by
 apply Ln (b:=𝔼 x,(uP (f x-a) 0+(pp h f a b n<|h x).1-(pp h f a b n x).1));·exact EE λx _=>by rw[pp,qq];simp[P,up];grind
 ·rw[Ed,ED,PM h<|λx=>(pp h f a b n x).1,au]
end
def xi(π)(K)(f)(x:α):=((jN<|K+1).sup' (nonempty_range_iff.2 zR)<|λm=>shf π m f x:R)
lemma lx(h){m K}(hm:m<=K)(f:α->R)(x):shf h m f x<=xi h K f x:=le_sup' (λl=>shf h l f x) zG
lemma KO(h)(K)(f:α->R)(x):0<=xi h K f x:=by simpa using lx h (nZ K) f x
lemma Nq[fT α](H)(K){f:α->R}(p:∀x,0<=f x){t}(ht:0<t):(𝔼 x,if t<xi H K f x then t else 0)<=𝔼 x,f x:=by
 rw[show 𝔼 x,f x=𝔼 x,uP (f x-0) 0 by simp[max_eq_left<|p _]];apply Ln _<|dm H f ht K;apply EE;intro x _;have G:=pg H f ht K x;split
 ·rename_i u;let⟨m,M,e⟩:=exists_mem_eq_sup' (s:=jN<|K+1) zF<|λm=>shf H m f x;change t<(jN<|K+1).sup' _ _ at u;rw[e] at u;rcases m with _|m;·simp at u;grind
  ·exact (show t<=_ from by simpa using (pg H f ht m x).2.2.2<|posG H f ht u).t (zm H f ht m K x zG).1
 ·grind[Ee]
lemma Xm[fT α][ct α](H)(K){f:α->R}{M t}(P:0<=M)(F:∀x,0<=f x)(b:∀x,f x<=M)(p:0<t):𝔼 x,xi H K f x<=t+M/t*𝔼 x,f x:=by
 let h (x:α):xi H K f x<=t+M/t*if t<xi H K f x then t else 0:=by
  split
  ·rw[divC _ p.bW];exact(sup'_le _ _<|λm _=>PC H m P b x).t<|aD p.le
  ·grind
 let T:=EE (s:=(jS:FS α)) λx _=>h x;rw[ED,eK,<-mx] at T;exact T.t<|by gcongr t+M/t*?_;exact Nq H K F p
lemma QD[fT α](H:sC α)(j:N)(g:α->R):𝔼 x,|g ((H^j) x)-g x|<=j*𝔼 x,|g (H x)-g x|:=by induction j with
 |zero=>simp |succ j ih=>simp[pW];let h:=EE (s:=(jS:FS α)) λx _=>aL (g<|H<|(H^j) x) (g<|(H^j) x)<|g x;rw[ED,PM (H^j)<|λx=>|g (H x)-g x|] at h;grind
lemma ji[fT α](h:sC α)(g:α->R):𝔼 x,|g (h⁻¹ x)-g x|=𝔼 x,|g (h x)-g x|:=by apply qA h⁻¹;simp[aC]
abbrev sJ[fT α](H){m}(hm:0< m)(g):=(by
 let h (x:α):|shf H m g x-g x|<=𝔼 j∈jN m,|g ((H^j) x)-g x|:=by calc|shf H m g x-g x|
   _=|𝔼 j∈jN m,(g _-g x)|:=by rw[Ed,jP zG,shf]
   _<=_:=AE ..
 apply(EE λx _=>h x).t;rw[jQ];exact jO zG<|λj hj=>(QD H j g).t<|mulR (by exact_mod_cast zG) zL:𝔼 x,|shf H m g x-g x|<=m*𝔼 x,|g (H x)-g x|)
lemma J[fT α]{f:α->R}(g h:α->R){M}(b:∀x,|f x|<=M):|𝔼 x,f x*g x-𝔼 x,f x*h x|<=M*𝔼 x,|g x-h x|:=by rw[<-Ed,mx];apply(AE ..).t;apply EE;intro x _;rw[<-Ml,Am];exact mulR (b x)<|An _
end Average
namespace Ay
abbrev U:cC N:=↑(qk (aT:cC N))
abbrev Uq(p):=(Filter.Eventually p U:Prop)
lemma UL:U<=aT:=ql _
def Ax{X}[cF X][ct X](f):=(U.limUnder f:X)
lemma Lc{X:Type*}[cF X][cO X][ct X]{f}{s:cN X}(S:cJ s)(h:Uq λn=>f n∈s):Lf f U<|N2<|Ax f:=by let⟨x,_,H⟩:=S.bB ((qk aT).map f) h;let t:Lf f U _:=H;rwa[Ax,t.limUnder_eq]
lemma lI{f}{M:R}(h:Uq λn=>|f n|<=M):Lf f U<|N2<|Ax f:=Lc (uK (a:=-M) (b:=M)) zG
lemma Im{f}{M:R}(h:∀n,0<=f n)(hb:∀n,f n<=M):Lf f U<|N2<|Ax f:=Lc (uK (a:=0) (b:=M)) (.fa zG)
lemma sw(p:N->N->Prop)(h:∀j,Uq λn=>p j n):∃P:N->N,Lf P U aT/\Uq λn=>∀j≤P n,p j n:=by
 let q:=λn k=>∀j≤k,p j n;let Q (k:N):Uq λn=>q n k:=(ef<|fI k).2 λj _=>h j;use λn=>n5 (q n) n,o0.2 ?_,?_;·exact λk=>by grind[f2,Q k,(EG k).fm UL,Nat.le_findGreatest]
 ·exact f1 (Q 0) λn H=>n4 (nZ n) H
section
variable{Ω:N->Type*}[∀n,fT<|Ω n]
abbrev Vl(Ω:N->Type*):=∀n,Ω n->R
abbrev PE(Ω:N->Type*):=∀n,sC<|Ω n
def BD(f:Vl Ω)(M):=∀n x,|f n x|<=M
def CO(f:Vl Ω)(n:N):R:=𝔼 x,f n x
def BJ(f:Vl Ω)(n:N):R:=𝔼 x,|f n x|
def Av(f g:Vl Ω)(n:N):R:=𝔼 x,|f n x-g n x|
def NR(f g:Vl Ω):Prop:=Lf (Av f g) U<|N2 0
def Ah(F:N->Vl Ω)(g):=∀ε:R,0<ε->∀ᶠ j in aT,Uq λn=>Av (F j) g n<=ε
lemma Kh(f:Vl Ω)(n):0<=BJ f n:=En λ_ _=>An _
lemma DN(f g:Vl Ω)(n):0<=Av f g n:=En λ_ _=>An _
lemma dC(f g:Vl Ω)(n):Av f g n=Av g f n:=ec rfl λ_ _=>aC ..
lemma dT(f g h:Vl Ω)(n):Av f h n<=Av f g n+Av g h n:=by unfold Av;rw[<-ED];exact EE zG
section
variable[∀n,ct<|Ω n]
lemma BD.m{f:Vl Ω}{M}(F:BD f M):Lf (CO f) U<|N2<|Ax<|CO f:=lI (.fa λn=>(AE ..).t<|jO jU λx _=>F n x)
end
lemma NR.r(f:Vl Ω):NR f f:=by rw[NR,show Av f f=λ_=>0 by funext n;simp[Av]];exact Tc
lemma NR.c{f g:Vl Ω}(h:NR f g):NR g f:=by rwa[NR,show Av g f=Av f g by funext n;exact dC ..]
lemma NR.trans{f g h:Vl Ω}(F:NR f g)(G:NR g h):NR f h:=by let H:=s0 F G;rw[cP] at H;exact Sq (DN f h) (dT f g h) H
lemma NR.e{f g:Vl Ω}(h:NR f g){ε}(e:0<ε):Uq λn=>Av f g n<=ε:=(To.1 h).2 ε e|>.m λ_ H=>H.le
lemma NR.g{f g:Vl Ω}(h:∀ε:R,0<ε->Uq λn=>Av f g n<=ε):NR f g:=To.2 ⟨λa A=>.fa λn=>A.te<|(DN _ _) n,λε hε=>(h (ε/2) zb).m zG⟩
lemma Ah.uq{F}{g h:Vl Ω}(G:Ah F g)(P:Ah F h):NR g h:=NR.g<|λE hε=>let e:0<E/2:=zb;let⟨j,q,J⟩:=((G _ e).a4<|P _ e).ah;f2 q J<|λn p H=>by grind[dC,dT g (F j) h n]
end
open Average
variable{Ω:N->Type*}[∀n,fT<|Ω n]
def BQ(π:PE Ω)(f:Vl Ω):Vl Ω:=λn x=>f n<|π n x
def Cj(π:PE Ω):PE Ω:=λn=>(π n)⁻¹
def PW(π:PE Ω)(k:N):PE Ω:=λn=>π n^k
def Sh(π:PE Ω)(f:Vl Ω)(m:N):Vl Ω:=λn=>shf (π n) m<|f n
def Inv(π)(f:Vl Ω):=NR (BQ π f) f
def PJ(π)(f g:Vl Ω):=Ah (Sh π f) g
omit[∀n,fT<|Ω n] in
lemma BD.v{f}{M}(F:BD f M)(H:0<=M) (h:PE Ω)(m:N):BD (Sh h f m) M:=λn=>Hf _ m H<|F n
section
variable[∀n,ct<|Ω n]{π:PE Ω}{f:Vl Ω}{M:O}
omit[∀n,fT<|Ω n] in
lemma BD.o(F:BD f M):0<=M:=(An _).t<|F 0<|oD _
end
section
variable{f g h:Vl Ω}{π σ:PE Ω}
lemma DA(h:PE Ω)(f g)(n:N):Av (BQ h f) (BQ h g) n=Av f g n:=PM (h n)<|λx=>|f n x-g n x|
lemma NR.m(h:NR f g)(H):NR (BQ H f)<|BQ H g:=by rwa[NR,show Av _ _=Av f g by funext n;exact DA ..]
lemma NR.s{r}(h:NR f g):Lf (λn=>r*Av f g n) U<|N2 0:=xS<|Filter.Tendsto.const_mul r h
lemma Inv.i(h:Inv π f):Inv (Cj π) f:=by rwa[Inv,NR,show Av _ f=Av _ f by funext n;exact ji _ _]
lemma Inv.o(h:Inv π f)(j):Inv (PW π j) f:=Sq (DN _ _) (λn=>QD (π n) j<|f n)<|NR.s h
lemma Ah.i{F}(h:Ah F g)(i:∀j,Inv π<|F j):Inv π g:=NR.g<|λE hε=>let e:0<E/3:=zb;let⟨j,J⟩:=(h _ e).ah;f2 J (NR.e (i j) e)<|λn p H=>let a:=dT (BQ π g) (BQ π<|F j) g n;by grind[DA,dC g,dT (BQ π<|F j) (F j) g n]
abbrev a(h:PE Ω)(f g){m}(M)(n):=(by simpa[Av,Sh,sU] using QI (h n) M<|λx=>f n x-g n x:Av (Sh h f m) (Sh h g m) n<=Av f g n)
lemma PJ.left(p:PJ π f g)(Q:NR f h):PJ π h g:=λE hε=>let e:0<E/2:=zb;f2 (p _ e) (eG 0)<|λj P J=>f2 P (Q.c.e e)<|λn q H=>by grind[a π h f J n,dT (Sh π h j) (Sh π f j) g n]
lemma Nl(π:PE Ω)(f)(j):Sh (Cj π) f j=BQ (PW (Cj π)<|j-1) (Sh π f j):=by funext n x;exact(show shf (π n)⁻¹ j (f n) x=shf (π n) j (f n) (((π n)⁻¹^(j-1)) x) from by rw[q,q,<-sum_range_reflect (λj=>(f n) _) j];apply cA (./(j:R));apply Sc rfl;intro i H;let h:j-1=i+(j-1-i):=zG;calc (f n) _
    _=(f n) (π n^i<|((π n)⁻¹^(i+(j-1-i))) x):=by simp[cS,cQ]
    _=_:=by rw[<-h])
lemma PJ.i(p:PJ π f g)(H:Inv π g):PJ (Cj π) f g:=by intro E hε;let e:0<E/2:=zb;apply f1<|p _ e;intro j J;let r:=PW (Cj π)<|j-1;apply f2 J<|NR.e (H.i.o<|j-1) e;intro n hn hn';rw[Nl];apply(dT _ (BQ r g) ..).t;rw[DA];grind
lemma BU{ε}(e:0<ε)(M):∃t:R,0<t/\M*t<ε:=⟨ε/(|M|+1),zL,by rw[<-Md,DI zG];grind[mulR (LA M) e.le]⟩
lemma PJ.T(p:PJ π f g)(i:Inv σ f)(c:∀n,Commute (π n)<|σ n):Inv σ g:=by
 apply Ah.i p;intro j;rcases n2 j with rfl|hj;·exact NR.r _
 rw[Inv,show BQ σ (Sh π f j)=Sh π (BQ σ f) j by funext n x;unfold BQ Sh shf;exact ec rfl<|λk _=>cA (f n)<|cA (λt:sC<|Ω n=>t x) ((c n).pow_left k).eq];solve_by_elim[Sq,DN,a]
abbrev PJ.y{z}(p:PJ π f g)(q:PJ σ g z):=show Ah _ z from λε e=>f3 (p _<|Hp e) (q _<|Hp e) (eG 0) λj P J h=>f2 P J λn Q H=>(dT _ (Sh σ g j) _ n).t<|(Aa ((a _ _ _ h _).t Q) H).t zb
end
def Cn(F:N->Vl Ω)(g:Vl Ω):Prop:=∀ε:R,0<ε->∃m:N,∀k:N,Uq λn=>∃E:Ω n->R,(∀x,0<=E x)/\𝔼 x,E x<=ε/\∀j:N,m<=j->j<=k->∀x,|F j n x-g n x|<=E x
variable{π σ:PE Ω}{f g h:Vl Ω}{M:O}
def GE(p):=(if p then 1 else 0:R)
def Fq{α}[fT α](p:α->Prop):=(𝔼 x,GE (p x):R)
lemma gA(p):0<=GE p:=by grind[GE]
lemma gl(p):GE p<=1:=by grind[GE]
lemma gO{p}(P:p):GE p=1:=ip P
lemma Go{p}(P:¬p):GE p=0:=In P
lemma GM{p q}(h:p->q):GE p<=GE q:=by
 by_cases P:p;·grind
 ·rw[Go P];exact gA _
variable{α ι:Type*}
section
variable[fT α]{p q:α->Prop}
lemma fN(p:α->Prop):0<=Fq p:=En λ_ _=>gA _
lemma fQ[ct α](p:α->Prop):Fq p<=1:=jO jU λ_ _=>gl _
lemma fq(h:∀x,p x->q x):Fq p<=Fq q:=EE λx _=>GM<|h x
lemma fO(p q:α->Prop):Fq (λx=>p x\/q x)<=Fq p+Fq q:=by
 unfold Fq;rw[<-ED];apply EE;intro x _;by_cases h:p x\/q x;·grind[AR,gA,aD]
 ·grind[Go h,aN (gA _)<|gA _]
lemma Je(S:FS ι)(p:ι->α->Prop):Fq (λx=>∃j∈S,p j x)<=∑j∈S,Fq (p j):=by induction S using iO with |empty=>simp[Fq,GE] |insert j S hj ih=>grind[Ln _<|Aa LR ih,Ln _ (fO ..)]
lemma fm{f:α->R}{t}(T:0<t)(F:∀x,0<=f x)(h:∀x,p x->t<=f x):Fq p<=(𝔼 x,f x)/t:=by
 rw[Li T,Fq,jV];apply EE;intro x _;by_cases P:p x
 ·rw[gO P,om];exact h x P
 ·rw[Go P,rq];exact F x
lemma Jd(h)(K){f:α->R}{t}(T:0<t)(F:∀x,0<=f x):Fq (λx=>t<xi h K f x)<=(𝔼 x,f x)/t:=by rw[Li T,Fq,jV];simpa[GE,ite_mul,om,rq] using Nq h K F T
end
def Prf(F:N->Vl Ω)(g:Vl Ω):Prop:=∀ε:R,0<ε->∀d:R,0<d->∃m:N,∀k:N,Uq λn=>Fq (λx=>∃j:N,m<=j/\j<=k/\ε< |F j n x-g n x|)<=d
lemma Cn.p{F}(h:Cn F g):Prf F g:=λH e d hδ=>let⟨m,p⟩:=h (d*H) zB;⟨m,λk=>f1 (p k)<|λn P=>let⟨E,q,M,hbound⟩:=P;by grind[Ln _<|(Di e).2 M,fm e q]⟩
lemma Ky(h:PE Ω)(f)(m n:N):BJ (Sh h f m) n<=BJ f n:=by
 rcases n2 m with rfl|hm
 ·simp only[BJ,Sh,HZ,aZ];exact EE λ_ _=>An _
 ·exact QI _ hm _
lemma DL(f g:Vl Ω)(n:N){ε}(e:0<ε):Fq (λx=>ε< |f n x-g n x|)<=Av f g n/ε:=fm e (λ_=>An _) zG
lemma Fp{α:Type*}[fT α](h:sC α)(p):Fq (λx=>p<|h x)=Fq p:=PM h<|λx=>GE<|p x
lemma Prf.u{F}(h:Prf F g)(i:Inv π g):Prf (λj=>BQ π<|F j) g:=by
 intro E e d D;let⟨m,M⟩:=h _ (Hp e) _<|Hp D;use m;intro k;apply f2 (M k)<|NR.e i (show 0<d/2*(E/2) by bound);intro n p H;let a:=λx=>∃j,m<=j/\j<=k/\E/2< |F j n x-g n x|;let b:=λx=>E/2< |BQ π g n x-g n x|;let h1:Fq (λx=>a<|π n x)<=d/2:=by rwa[Fp]
 let h2:=(DL _ _ _<|Hp e).t<|(Di<|Hp e).2 H;apply Ln _ (show Fq (λx=>a (π n x)\/b x)<=d from(fO ..).t zG);apply fq;intro x⟨j,hj,hj',hx⟩;by_cases B:b x;·exact .inr B
 ·refine .inl ⟨j,hj,hj',?_⟩;let P:=aL (BQ π (F j) n x) (BQ π g n x)<|g n x;unfold b at B;unfold BQ at hx P B;grind
variable[∀n,ct<|Ω n]
def TE(F:N->R)(m k:N)(a b:R):Prop:=∃i j:N,m< i/\i<=k/\m<j/\j<=k/\F i<a/\b<F j
lemma TS(h:PE Ω)(F:∀n,BJ f n<=M){a b δ:R}(e:a<b)(w:0<δ):∀ᶠ m:N in aT,∀k≥m,Uq λn=>Fq (λx=>TE (λj=>Sh h f j n x) m k a b)<=δ:=by
 let Z:=λj n x=>GG (h n) (f n) a b j x;let E:=λj n=>𝔼 x,Z j n x;let d:=(b-a)/2;let d0:0<d:=zG;let W (j n x):0<=Z j n x/\Z j n x<=(qq (h n) (f n) a b j x).1-(pp (h n) (f n) a b (j+1) x).1+d:=by let G:=pg (h n) (f n) e j x;unfold Z GG zz;grind[Ee]
 let B (j n):E j n<=M+|a|+d:=by
  apply Ln<|EE<|λx _=>(W j n x).2;rw[ED,eK];apply Aa ((dm _ _ e _).t _) LR;apply Ln (b:=𝔼 x,(|f n x|+|a|));·exact EE zG
  ·rw[ED,eK];exact Aa (F n) LR
 let T (j):Lf (E j) U<|N2<|Ax<|E j:=Im (λn=>En λx _=>(W j n x).1)<|B j;let r:=qJ<|λj=>Ax<|E j;let br:c0 r:=⟨M+|a|+d,by rintro _⟨j,rfl⟩;exact Lt (T j) (.fa<|B j)⟩;let⟨_,⟨j,rfl⟩,A⟩:=exists_lt_of_lt_csSup (Set.range_nonempty _) (show sSup r-δ*d<sSup r by linarith[MP w d0]);apply f1<|EG j;intro m l k L;let c:Ax (E k)-Ax (E m)<δ*d:=by let g:=LO (T j) (T m)<|λn=>EE<|λx _=>(zm (h n) (f n) e j m x l).2.1;linarith[cU br<|show Ax (E k)∈r from⟨k,rfl⟩]
 apply f1<|(To.1<|(T k).bn<|T m).2 _ c;intro n q;apply Ln _<|(Di d0).2 q.le;unfold E;rw[<-Ed];apply fm d0<|λx=>cT.2 (zm (h n) (f n) e m k x L).2.1;rintro x⟨_|i,_|u,I,J,H,K,y,z⟩<;>try omega
 let U:=VM (h n) (f n) e y;let V:=posG (h n) (f n) e z;let C (i:N)(l:m<=i)(r:i<=k):=(zm (h n) (f n) e i k x r).2;let T (i:N)(l:m<=i):=(zm (h n) (f n) e m i x l).2;have A:=C i zR zR;have B:=C u zR zR;have X:=T i zR;have Y:=T u zR;grind
def Fr(F:N->R)(m k:N)(e:R):Prop:=∃i j:N,m< i/\i<=k/\m<j/\j<=k/\e< |F i-F j|
lemma TR(h:PE Ω)(F:∀n,BJ f n<=M){e δ:R}(E:0<e)(D:0<δ):∀ᶠ m:N in aT,∀k≥m,Uq λn=>Fq (λx=>Fr (λj=>Sh h f j n x) m k e)<=δ:=by
 let T:=|M|/(δ/2)+1;let p:0<T:=zL;let L:M/T<=δ/2:=by rw[Di p];unfold T;rw[MD,mul_div_cancel₀ _ (Hp D).bW];grind
 let⟨s,_,S,H⟩:=(uK (a:=-T) (b:=T)).finite_cover_balls (show 0<e/4 by bound);let⟨t,t0,ta⟩:=BU (Hp D) (S.toFinset.card:R);simp only[Set.subset_def,Set.mem_Icc,qK,nj,Dq] at H;let R:=λc j k n x=>TE (λi=>Sh h f i n x) j k (c+e/4)<|c+e/2;apply f1 (p:=λm=>∀c∈S.toFinset,∀k≥m,Uq λn=>Fq (R c m k n)<=t)<|(eF _).2<|λc _=>TS h F zG t0;intro m q k v;apply f1<|(eF _).2<|λc u=>q c u k v;intro n W;let A:=λx=>T<xi (h n) k (λy=>|f n y|) x;apply Ln _<|show Fq (λx=>A x\/∃c∈S.toFinset,R c m k n x)<=δ from ?_
 ·apply fq;rintro x⟨i,j,I,J,K,L',d⟩;by_cases a:A x;·grind
  let B (i:N)(l:i<=k):|Sh h f i n x|<=T:=(Hb ..).t<|(lx _ l _ _).t<|lN a;have C (i j:N)(I:m< i)(J:i<=k)(K:m<j)(L:j<=k)(d:e<Sh h f j n x-Sh h f i n x):∃c∈S.toFinset,R c m k n x:=by let⟨c,U,A⟩:=H _<|c1.1<|B i J;exact⟨c,S.bQ.2 U,i,j,I,J,K,L,zG,zG⟩
  grind
 ·apply(fO ..).t;apply(Aa ((Jd _ _ p<|λx=>An<|f n x).t<|(dv (F n) p.le).t L)<|(Je _ _).t<|su W).t;rw[sK,nE];grind
lemma TI(h)(F:∀n,BJ f n<=M):∃u:N->N,Lf u U aT/\Prf (Sh h f) (λn=>Sh h f (u n) n):=by
 let r:=λi:N=>(1/(i+1):R);choose m B using λi=>o1.1<|TR h F (zB:0<r i) (zB:0<r i);let Q (k:N):Uq λn=>∀i≤k,m i<=k->Fq (λx=>Fr (λj=>Sh h f j n x) (m i) k<|r i)<=r i:=by
  refine(ef<|fI k).2 λi _=>?_;by_cases L:m i<=k;·exact f1 (B i _ LR _ L) zG
  ·exact .fa zG
 let⟨u,T,v⟩:=sw _ Q;refine⟨u,T,?_⟩;intro e E δ D;let⟨i,X⟩:=c4<|c3 E D;let⟨A,C⟩:=c2.1 X;use m i+1;intro k;apply f2 v<|T.ev<|EG<|uP k<|uP i<|m i+1;intro n q H;apply Ln _<|(q _ LR _ zR zR).t C.le;apply fq;rintro x⟨j,J,K,Y⟩;exact⟨j,u n,zR,zR,zR,LR,A.trans Y⟩
lemma TO(h)(F:∀n,BJ f n<=M){u}(T:Lf u U aT):Inv h<|λn=>Sh h f (u n) n:=by
 let t:Lf (λn=>2*M/u n) U<|N2 (0:R):=(NL.cp T).aB _;apply Sq (DN _ _) _ t;intro n;let m:=u n;let h:=h n;let f:=f n;apply Ln (b:=𝔼 x,(|f<|(h^m) x|+|f x|)/m)
 ·apply EE;intro x _;let E:∑j∈jN m,f (h^j<|h x)-∑j∈jN m,f ((h^j) x)=f ((h^m) x)-f x:=let e:=(jR (λj=>f _) m).s.t<|jW (λj=>f<|(h^j) x) m;by grind[pw,n1,c5,nW]
  change|shf h m f (h x)-shf h m f x|<=_;rw[q,q,<-SD,E,av,Nat.abs_cast];exact dv (AS ..) zF
 ·simp only[DQ,<-jV,ED,PM (h^m)<|λx=>|f x|];apply mulR _ zB;exact (Aa (F n)<|F n).t zG
structure Spd(π:PE Ω)(f w:Vl Ω):Prop where
 c:Inv π w
 o:Prf (Sh π f) w
 b:Prf (λj=>BQ (Cj π)<|Sh (Cj π) f j) w
lemma MF(h)(F:∀n,BJ f n<=M):∃w:Vl Ω,Spd h f w/\∀n,BJ w n<=M:=by
 let⟨u,T,P⟩:=TI h F;let I:=TO h F T;let g:=λn=>Sh h f (u n) n;refine⟨_,⟨I,P,?_⟩,λn=>(Ky h f (u n) n).t<|F n⟩;intro e E δ D;let r:=e/3;let d:=δ/3;let R:0<r:=zG;let Q:0<d:=zG;let⟨l,L⟩:=P _ R _ Q;let⟨m,M,H⟩:=((TR (Cj h) F R Q).a4<|EG l).ah;let a:=m+1;let b:=PW (Cj h) a;use a;intro k;apply f3 (L a) (M (uP a k) zR)<|NR.e (I.i.o a)<|MP Q R;intro n A B C;let w:=λx=>∃j,l<=j/\j<=a/\r< |Sh h f j n x-g n x|;let y:=λx=>Fr (λj=>Sh (Cj h) f j n x) m (uP a k) r;let z:=λx=>r< |BQ b g n x-g n x|;let Y:=λx=>y<|Cj h n x;let W:=λx=>w<|b n x;apply Ln _<|show Fq (λx=>W x\/Y x\/z x)<=δ from ?_
 ·apply fq;rintro x⟨j,J,K,U⟩;by_cases Z:z x;·grind
  by_cases A:W x;·grind
  refine .inr (.inl ⟨j,a,zR,zR,zR,zR,?_⟩);have V:|Sh h f a n (b n x)-g n (b n x)|<=r:=lN<|λq=>A ⟨a,zR,LR,q⟩;dsimp only;rw[Nl h f a];change r< |_-Sh h f a n ((h n)⁻¹^m<|(h n)⁻¹ x)|;rw[<-n1,<-pw];unfold z BQ b PW Cj at*;grind
 ·let t:Fq z<=d:=(DL _ _ n R).t<|(Di R).2 C;let e:Fq W<=d:=by unfold W;rw[Fp];exact A
  let i:Fq Y<=d:=by unfold Y;rw[Fp];exact B
  exact(fO ..).t ((Aa e ((fO ..).t<|Aa i t)).t zG)
lemma BD.ms(F:BD f M)(n):BJ f n<=M:=jO jU λx _=>F n x
lemma BD.u(F:BD f M)(h):∃u:N->N,Lf u U aT/\PJ h f (λn=>Sh h f (u n) n)/\Cn (Sh h f) (λn=>Sh h f (u n) n):=by
 let⟨u,T,P⟩:=TI h F.ms;let g:=λn=>Sh h f (u n) n;have H:Cn (Sh h f) g:=by
  intro e E;let m:=F.o;let⟨t,W,q⟩:=BU (Hp E)<|2*M;let⟨a,A⟩:=P _ (Hp E) t W;use a;intro k;apply f1<|A k;intro n B;let b:=λx=>∃j,a<=j/\j<=k/\e/2< |Sh h f j n x-g n x|;use λx=>e/2+2*M*GE (b x),λx=>aN (Hp E).le<|mN zL<|gA _,?_,?_;·rw[ED,eK,<-mx];exact(Aa LR<|mulL B zL).t zG
  ·intro j J K x;by_cases V:b x;·rw[gO V,mo];exact (AS ..).t<|(Aa (F.v m h j n x)<|F.v m h (u n) n x).t zG
   ·rw[Go V,rx,cP];exact lN<|λq=>V ⟨j,J,K,q⟩
 refine⟨u,T,?_,H⟩;intro e E;let⟨a,A⟩:=H _ E;exact f1 (EG a) λj J=>f1 (A j) λn⟨_,_,p,B⟩=>(EE λx _=>B j J LR x).t p
lemma BD.j(hf:BD f M)(h):∃u:N->N,Lf u U aT/\PJ h f (λn=>Sh h f (u n) n):=let⟨u,T,P,_⟩:=hf.u h;⟨u,T,P⟩
lemma PJ.cn(Q:PJ π f g)(h:BD f M)(G:BD g M):Cn (Sh π f) g:=by let⟨u,T,P,H⟩:=h.u π;let v:=λn=>Sh π f (u n) n;intro e E;let⟨a,A⟩:=H _<|Hp E;use a;intro k;apply f2 (A k)<|(Ah.uq P Q).e<|Hp E;intro n B C;let⟨D,D0,m,l⟩:=B;use λx=>D x+|v n x-g n x|,λx=>aN (D0 x)<|An _,?_,λj J K x=>(aL ..).t<|Aa (l j J K x) LR;rw[ED];exact(Aa m C).t zG
lemma BD.p(hf:BD f M)(h):∃g:Vl Ω,BD g M/\PJ h f g:=let⟨H,_,p⟩:=hf.j h;⟨_,λn=>hf.v hf.o h (H n) n,p⟩
lemma PJ.o(p:PJ π f g)(F:BD f M):Inv π g:=let⟨h,H,v⟩:=F.j π;(((Ah.uq v p).c.m π).trans<|TO π F.ms H).trans<|Ah.uq v p
abbrev PJ.t{z}{K}(p:PJ π f g)(F)(Z:BD z K)(i:Inv π z):=(by
 apply nm.2;intro ε E;let⟨t,H,hK⟩:=BU (Hp E) K;let⟨m,P,h⟩:=((p t H).a4<|eG 0).ah;apply f2 P<|(To.1<|by simpa using(NR.s (r:=(m:R)) i).cm M).2 _<|Hp E;intro n q hn';rw[Dq,bZ,aC];let he:=(J _ (g n)<|Z n).t<|mulL q Z.o;let e:|𝔼 x,shf (π n) m (f n) x*(z n) x-𝔼 x,(f n) x*(z n) x|<=M*(m*𝔼 x,|(z n) ((π n) x)-(z n) x|):=by rw[λh m f g=>(by simp only[shf,jV,mx];rw[jQ,jQ (f:=λx j=>f x*g ((h⁻¹^j) x))];apply ec rfl;intro j _;apply qA<|h^j;simp:𝔼 x,shf h m f x*g x=𝔼 x,f x*shf h⁻¹ m g x),<-ji (π n)<|z n];exact(J _ _<|F n).t<|mulL (sJ (π n)⁻¹ h<|z n)<|BD.o F
 rw[aC] at e;simp[Mc _<|z n _] at e;change|𝔼 x,z n x*f n x-𝔼 x,z n x*Sh π f m n x|<=M*(m*Av (BQ π z) z n) at e;grind:Lf (λn=>𝔼 x,z n x*g n x-𝔼 x,z n x*f n x) U<|N2 0)
end Ay
def DJ(F:FA)(r)(z):=(F.g z r:E2)
structure Gh(F:FA)(L a:R) where
 g:1<=L
 p:0<a
 JQ:a<=1
 c:FS E2
 b:c⊆F.o
 loc:E2->R×R
 q:qM loc ↑F.c
 H:∀z∈F.c,|(loc z).1|<=1
 G:E2->R->R
 SP:E2->R->R
 HG:∀i∈c,∀x:R,|x|<=1->|G i x|<=L
 sB:∀i∈c,∀x:R,|x|<=1->|SP i x|<=L
 D:∀i x y,SP i x=SP i y
 P:∀i x y,G i y-G i x=SP i x*(y-x)
 u:∀z∈F.c,∀r:F4,DJ F r z∈c/\G (DJ F r z) (loc z).1=(loc z).2
 Tv:∀z∈F.c,∀w∈F.c,∀r s:F4,r≠s->a<=|SP (DJ F r z) (loc z).1-SP (DJ F s w) (loc w).1|
 JR:∀i∈c,∀j∈c,i≠j->∀T:FS R,(∀x∈T,|x|<=1/\G i x=G j x)->#T<=2
def z(x:R):R:=if x<0 then 0 else if x=0 then 1/2 else 1
lemma te(x):0<=z x/\z x<=1:=by unfold z;bound
lemma EN:c6 z:=by
 intro x y h;rcases lt_trichotomy x 0 with X|X|X
 ·rw[z,ip X];exact(te y).1
 ·simp_all[z];grind
 ·grind[z]
lemma WA(y):(z y-z 0)*(y-0)=|y|/2:=by grind[z]
def cH(u v p q:R×R):R:=(v.1-u.1)*(q.1-p.1)+(v.2-u.2)*(q.2-p.2)
def Ga(p q:R×R):R:=|q.1-p.1|+|q.2-p.2|
lemma gN(p q):0<=Ga p q:=by unfold Ga;bound
lemma QH{p q}(h:p≠q):0<Ga p q:=by grind[Ga]
lemma PU(u v p q):cH u v p q<=Ga u v*Ga p q:=by unfold cH Ga;let o:=LA<|(v.1-u.1)*(q.1-p.1);let t:=LA<|(v.2-u.2)*(q.2-p.2);rw[Am] at o t;linarith[t,mN (An<|v.1-u.1)<|An<|q.2-p.2,mN (An<|v.2-u.2)<|An<|q.1-p.1]
def B(L:R):R:=5*(L+1)^2
def sep(L a:R):R:=a/(4*(L+2))
namespace Gh
variable{F:FA}{L a:O}(P:Gh F L a)
def n:R:=#P.c
lemma J:0<=P.n:=CN _
include P in
lemma V:0<L:=lO zo P.g
include P in
lemma j:0<sep L a:=by have:=P.p;have:=P.V;unfold sep;bound
def d(i)(p:R×R):=p.2-P.G i p.1
def A(i)(p):=z<|P.d i p
def k(p):=((B L*P.n*p.1-∑i∈P.c,P.A i p*P.SP i p.1,P.n*p.2+∑i∈P.c,P.A i p):R×R)
def x(i)(p q):=((P.A i q-P.A i p)*(P.d i q-P.d i p):R)
lemma QV(i)(p q):0<=P.x i p q:=by
 rcases la _<|P.d i q with h|h;·exact mN (cT.2<|EN h) zG
 ·exact mul_nonneg_of_nonpos_of_nonpos (c7.2<|EN h) zG
def IZ(i)(p q):=((P.A i q-P.A i p)*(q.2-p.2)-(P.A i q*P.SP i q.1-P.A i p*P.SP i p.1)*(q.1-p.1):R)
section
variable(p q:O×O)
lemma QZ:(B L-2*L)*P.n*(q.1-p.1)^2+P.n*(q.2-p.2)^2+∑i∈P.c,P.x i p q<=cH (P.k p) (P.k q) p q:=by rw[λp q=>(by simp[cH,k,IZ,Sd,<-SM];ring:cH (P.k p) (P.k q) p q=B L*P.n*(q.1-p.1)^2+P.n*(q.2-p.2)^2+∑i∈P.c,P.IZ i p q)];let e:∑i∈P.c,P.x i p q=∑i∈P.c,P.IZ i p q:=Sc rfl (λi h=>by unfold IZ x d;rw[P.D i q.1 p.1];linear_combination (P.A i p-P.A i q)*P.P i p.1 q.1);rw[e];grind[mN (mN P.V.le P.J)<|sN<|q.1-p.1]
lemma Tg:P.n*((q.1-p.1)^2+(q.2-p.2)^2)<=cH (P.k p) (P.k q) p q:=by
 apply Ln _<|P.QZ p q;let hl:=P.g;let h:0<=B L-2*L-1:=by unfold B;nlinarith
 grind[mN (mN h P.J)<|sN<|q.1-p.1,sum_nonneg,QV]
lemma WY:P.n*Ga p q<=2*Ga (P.k p) (P.k q):=by
 by_cases e:p=q
 ·subst q;simp[Ga]
 apply lr _<|QH e;linarith[((P.Tg p q).t (PU ..)),mulL (show Ga p q*Ga p q<=2*((q.1-p.1)^2+(q.2-p.2)^2) by unfold Ga;nlinarith[sa<|q.1-p.1,sa<|q.2-p.2,sN<||q.1-p.1|-|q.2-p.2|]) P.J]
end
abbrev NO{z}(Z):=(by unfold n;exact xF<|card_pos.2<|show P.c.Nonempty from⟨_,(P.u z Z 0).1⟩:1<=P.n)
lemma WT(i)(p q)(h:P.G i p.1=p.2):|q.2-p.2-P.SP i p.1*(q.1-p.1)|<=2*P.x i p q+L*(q.1-p.1)^2:=by rw[λq=>(by let e:P.d i p=0:=c8.2 h.s;unfold x A;rw[e,WA]:P.x i p q=|P.d i q|/2),dc _ zG,<-P.P,h];rw[show q.2-p.2-(P.G i q.1-p.2)=q.2-P.G i q.1 by ring];exact AR<|mN P.V.le<|sN _
lemma Qd{z}(Z:z∈F.c)(r)(q):|q.2-(P.loc z).2-P.SP (DJ F r z) (P.loc z).1*(q.1-(P.loc z).1)|<=2*∑i∈P.c,P.x i (P.loc z) q+L*(q.1-(P.loc z).1)^2:=by
 let⟨H,h⟩:=P.u z Z r;apply(P.WT _ _ _ h).t;gcongr;exact oS (λi _=>P.QV i ..) H
include P in
lemma ss{s t x y b}(S:a<=|s-t|)(hs:|s|<=L) (B:|y-s*x|<=b)(hc:|y-t*x|<=b):sep L a*(|x|+|y|)<=b/2:=by
 let l:=P.V;let d:a*|x|<=2*b:=by calc _<=|s-t| *|x|:=zB
   _=|y-t*x-(y-s*x)|:=by rw[<-Am];congr 1;ring
   _<=|y-t*x|+|y-s*x|:=AS ..
   _<=_:=zb
 let Y:|y|<=b+L*|x|:=by calc _=|y-s*x+s*x|:=by rw[ub]
   _<=|y-s*x|+|s*x|:=aA ..
   _<=_:=by rw[Am];bound
 let hby:=mulL Y P.p.le;let hdx:=mulL d l.le;let hba:=mO ((An _).t B) P.JQ;unfold sep;rw[Dd,Di zG];grind
section
variable{z:E2}(hz:z∈F.c)(q:O×O)
include hz
lemma kS:sep L a*Ga (P.loc z) q+(B L-3*L)*P.n*(q.1-(P.loc z).1)^2<=cH (P.k<|P.loc z) (P.k q) (P.loc z) q:=by let b:=P.loc z;apply Ln _<|P.QZ b q;grind[show sep L a*Ga b q<=∑i∈P.c,P.x i b q+L*(q.1-b.1)^2 from by
  let hl:=P.V;let hs:=P.ss (by grind[Tv]) (by grind[sB,u,H]) (P.Qd hz 0 q)<|P.Qd hz 1 q;unfold Ga;nlinarith,mN (mN P.V.le<|cT.2<|P.NO hz)
  <|sN<|q.1-b.1,mN P.J<|sN<|q.2-b.2]
end
lemma Qe{z w}(Z:z∈F.c)(W:w∈F.c)(n:z≠w):sep L a<=Ga (P.k<|P.loc z) (P.k<|P.loc w):=by apply lr _<|QH<|λe=>n<|P.q Z W e;exact(AR<|mN (mN (by unfold B;nlinarith) P.J) zB).t ((P.kS Z _).t (PU ..))
abbrev lH{z}(Z):=(let⟨i,h⟩:=P.u z Z 0;xS<|P.HG _ i _<|P.H z Z:|(P.loc z).2|<=L)
lemma QR(i)(p):|P.A i p|<=1:=by let⟨h,h'⟩:=te<|P.d i p;rwa[A,Ao h]
lemma Ry{p}(h:|p.2|<=L):|(P.k p).2|<=(L+1)*P.n:=by change|P.n*p.2+∑i∈P.c,P.A i p|<=_;calc _<=|P.n*p.2|+|∑i∈P.c,P.A i p|:=aA ..
  _<=P.n*L+∑_i∈P.c,(1:R):=by
   rw[Am,Ao P.J];exact Aa (mulL h P.J)
    ((AB ..).t<|by grind[su,QR])
  _=_:=by simp[n,sK];ring
lemma Wp{p}(h:|p.1|<=1):|(P.k p).1|<=(B L+L)*P.n:=by
 let d:0<=B L:=by unfold B;bound
 change|B L*P.n*p.1-∑i∈P.c,P.A i p*P.SP i p.1|<=_;calc _<=|B L*P.n*p.1|+|∑i∈P.c,P.A i p*P.SP i p.1|:=AS ..
  _<=B L*P.n+∑_i∈P.c,L:=by
   rw[Am,Ao<|mN d P.J];refine Aa (Mo (mN d P.J) h)
    ((AB ..).t<|su ?_);intro i H;rw[Am];exact(mO (An _)<|P.QR i p).t<|P.sB i H _ h
  _=_:=by simp[n,nE];ring
end Gh
namespace Gh
variable{F:FA}{L a:O}(P:Gh F L a)
def sit(i)(x):=((x,P.G i x):R×R)
def tc(i)(x):=P.k<|P.sit i x
lemma WV(i)(h:i∈P.c){x y}(X:|x|<=1)(_Y:|y|<=1):|P.G i y-P.G i x|<=3*L*|y-x|:=by rw[P.P,Am];exact mulR (by grind[P.sB _ h _ X,P.V])<|An _
def S(i j)(x):=(if P.SP j 0<=P.SP i 0 then P.A j<|P.sit i x else 1-P.A j (P.sit i x):R)
lemma QY(i j)(x):0<=P.S i j x/\P.S i j x<=4:=by unfold S A;split<;>grind[te]
section
variable{i j:E2}(hi:i∈P.c)(hj:j∈P.c){x y:O}
include i j hi hj x y
omit hi hj in
lemma AV(X:x<=y):|P.A j (P.sit i y)-P.A j (P.sit i x)|<=P.S i j y-P.S i j x:=by
 let e:P.d j (P.sit i y)-P.d j (P.sit i x)=(P.SP i 0-P.SP j 0)*(y-x):=by grind[d,sit,c9,P.P,P.D]
 unfold S A;split;·rw[Ao<|cT.2<|EN<|cT.1<|by grind[mN,sub_nonneg]]
 ·let D:=EN<|show P.d j (P.sit i y)<=P.d j (P.sit i x) from c7.1 (by grind[mul_nonpos_of_nonpos_of_nonneg,sub_nonneg]);grind
omit hi in
abbrev WI(h)(X):=(by rw[P.D j y x,<-sM,Am,Mc];exact(MM (P.sB _ hj _ h) (P.AV X) (An _) P.V.le).t<|AR<|mN P.V.le<|cT.2 X:|P.A j (P.sit i y)*P.SP j y-P.A j (P.sit i x)*P.SP j x|<=L*(P.S i j y-P.S i j x)+L*(y-x))
end
def M(i)(x):=(∑j∈P.c,P.S i j x:R)
lemma QT(i)(x):0<=P.M i x/\P.M i x<=4*P.n:=⟨jX<|λj _=>(P.QY i j x).1,(su<|λj _=>(P.QY i j x).2).t<|by simp[n,Mc]⟩
def bg(i)(x):=((B L+4*L)*P.n*x+(L+1)*P.M i x:R)
lemma aK{i}(h:i∈P.c){x y}(H:|x|<=1)(Y:|y|<=1)(X:x<=y):Ga (P.tc i x) (P.tc i y)<=P.bg i y-P.bg i x:=by unfold Ga bg;linarith[(show|(P.tc i y).1-(P.tc i x).1|<=B L*P.n*(y-x)+(L*(P.M i y-P.M i x)+P.n*(L*(y-x))) from by change|B L*P.n*y-∑j∈P.c,P.A j _*P.SP j y-(B L*P.n*x-∑j∈P.c,P.A j _*P.SP j x)|<=_;rw[c9,<-Ml,<-Sd];apply(AS ..).t;rw[Ao<|mN (mN (by unfold B;bound) P.J) zG];apply dd;apply(AB ..).t;apply(su<|λ_ J=>P.WI J H X).t;rw[Sa,<-Mu,Sd,sK,nE];exact LR),(show|(P.tc i y).2-(P.tc i x).2|<=P.n*(3*L*(y-x))+(P.M i y-P.M i x) from by
   let g:=P.WV i h H Y;rw[Ao<|cT.2 X] at g;change|P.n*P.G i y+∑j∈P.c,P.A j _-(P.n*P.G i x+∑j∈P.c,P.A j _)|<=_;rw[db,<-Ml,<-Sd,M,M,<-Sd];apply(aA ..).t;rw[Am,Ao P.J];exact Aa (mulL g P.J)
    ((AB ..).t<|su λ_ J=>P.AV X))]
end Gh
abbrev Ix:=ZZ×ZZ
def Bx(p:Ix)(k:N):FS Ix:=Icc (p.1-k) (p.1+k)×ˢ Icc (p.2-k) (p.2+k)
lemma BL{p q}{k}:q∈Bx p k↔(p.1-↑k<=q.1/\q.1<=p.1+↑k)/\p.2-↑k<=q.2/\q.2<=p.2+↑k:=by simp[Bx,mm]
lemma cx(p)(k):p∈Bx p k:=by simp[BL]
lemma mX{p q}{k}:p∈Bx q k↔q∈Bx p k:=by rw[BL,BL];omega
lemma ma{p q r}{j k}(h:p∈Bx q j)(H:q∈Bx r k):p∈Bx r (j+k):=by grind[BL]
lemma bm{p}{j k}(h:j<=k):Bx p j⊆Bx p k:=by grind[BL]
lemma Cx(p)(k):#(Bx p k)=(2*k+1)^2:=by let a:=r8;rw[Bx,Cr,a,a,sq];congr 1<;>omega
lemma GC(p q):Ga p q=Ga q p:=by simp[Ga,aC]
lemma Gg(p q r):Ga p r<=Ga p q+Ga q r:=by grind[Ga]
lemma gF(p q):|q.1-p.1|<=Ga p q:=AR<|An _
lemma gS(p q):|q.2-p.2|<=Ga p q:=aD<|An _
def La(h:R)(p:Ix):R×R:=(h*p.1,h*p.2)
def Gc(h:R)(p:R×R):Ix:=(⌊p.1/h⌋,⌊p.2/h⌋)
lemma fC{h}(H:0<h){x y:R}(e:⌊x/h⌋=⌊y/h⌋):|y-x|<h:=by let t:|y/h-x/h|<1:=(by grind[Int.floor_le<|x/h,Int.lt_floor_add_one<|x/h,abs_lt,Int.floor_le<|y/h,Int.lt_floor_add_one<|y/h]);rwa[<-SD,av,ao H,DI H,om] at t
lemma cG{h}(H:0<h){p q}(e:Gc h p=Gc h q):Ga p q<2*h:=by let⟨P,Q⟩:=uQ e;unfold Ga;grind[fC H P,fC H Q]
abbrev eE{h}(H)(p):=(cG H<|by simp[La,Gc,Dc _ H.bW]:Ga (La h<|Gc h p) p<2*h)
abbrev BO{h}(hh:0<h){p q}{r}(hn:Ga (La h p) (La h q)<=r):=by
 let a (i j:ZZ)(he:|h*j-h*i|<=r):i-(⌈r/h⌉₊:ZZ)<=j/\j<=i+(⌈r/h⌉₊:ZZ):=by rw[<-Ml,Am,ao hh] at he;let⟨h₁,h₂⟩:=c1.1<|((le_div_iff₀' hh).2 he).t<|lC _;use xF<|show(i:R)-↑⌈r/h⌉₊<=↑j by linarith,xF<|show(j:R)<=↑i+↑⌈r/h⌉₊by linarith
 exact BL.2 ⟨a _ _ ((gF ..).t hn),a _ _ ((gS ..).t hn)⟩
namespace Gh
variable{F:FA}{L a:O}(P:Gh F L a)
def m(z):=(Gc (sep L a/2)<|P.k<|P.loc z:Ix)
lemma Ii:qM P.m ↑F.c:=λx X y Y e=>by by_contra n;let l:=cG (Hp P.j) e;grind[P.Qe X Y n]
def uT(L a:R):N:=⌈(B L+2*L+1)/(sep L a/2)⌉₊+2
lemma IM{z}(Z:z∈F.c):P.m z∈Bx (0,0) (uT L a*#P.c):=by let h:=sep L a/2;let H:0<h:=Hp P.j;let u:=P.k<|P.loc z;let e:=eE H u;rw[GC] at e;apply bm _<|BO H (show Ga (La h (0,0)) (La h<|P.m z)<=(B L+2*L+1)*P.n+2*h by rw[show La h (0,0)=(0,0) by simp[La]];exact(Gg _ u _).t<|Aa (by simp[Ga];grind[P.Wp<|P.H z Z,P.Ry (p:=P.loc z)<|P.lH Z]) e.le);apply n6.2;rw[Di H];let h2:=mulR ((Di H).1<|lC<|(B L+2*L+1)/h) P.J;let h3:=mulR (P.NO Z) H.le;unfold uT;push_cast;change _<=(↑⌈(B L+2*L+1)/h⌉₊+2)*P.n*h;grind
end Gh
abbrev W(F:FA):=↥F.c×F4
def v{F}(f:W F):=(DJ F f.2 f.1:E2)
namespace Gh
variable{F:FA}{L a:O}(P:Gh F L a)
def o(f:W F):R:=(P.loc f.1).1
def w(f:W F):R×R:=P.k<|P.loc f.1
lemma fl(f:W F):v f∈P.c:=(P.u _ f.1.2 f.2).1
lemma fH(f):P.G (v f) (P.o f)=(P.loc f.1).2:=(P.u _ f.1.2 f.2).2
lemma fB(f):|P.o f|<=1:=P.H _ f.1.2
lemma QU(f):P.tc (v f) (P.o f)=P.w f:=by change P.k (P.sit (DJ F f.2 f.1) (P.loc f.1).1)=_;rw[(λz Z=>λr=>(k7 rfl (P.u z Z r).2:P.sit (DJ F r z) (P.loc z).1=P.loc z)) ↑f.1 f.1.2];rfl
lemma Qc{f g}(e:v f=v g)(x:P.o f=P.o g):f=g:=by let t:=P.fH f;rw[e,x] at t;apply k7<|pa<|P.q f.1.2 g.1.2<|k7 x (by grind[fH]);by_contra n;let h:=P.Tv _ f.1.2 _ g.1.2 f.2 g.2 n;change a<=|P.SP (v f) (P.o f)-P.SP (v g) (P.o g)|at h;rw[e,x,bf,aZ] at h;exact P.p.neG h
def e(i:E2):FS R:=(jS.filter λf:W F=>v f=i).image P.o
lemma MX{i}{x}:x∈P.e i↔∃f:W F,v f=i/\P.o f=x:=by simp[e]
abbrev QP(f):=P.MX.2 ⟨f,rfl,rfl⟩
abbrev t:=Σ i:↥P.c,b9 #(P.e i)
def TX(s:P.t):R:=((P.e s.1).orderEmbOfFin rfl) s.2
def f(f:W F):P.t:=⟨⟨v f,P.fl f⟩,((P.e _).orderIsoOfFin rfl).symm ⟨P.o f,P.QP f⟩⟩
lemma QW(f):(P.f f).1.1=v f:=rfl
lemma AX(f):P.TX (P.f f)=P.o f:=cA po<|((P.e<|v f).orderIsoOfFin rfl).apply_symm_apply ⟨P.o f,P.QP f⟩
lemma SX{s t}(h:s.1.1=t.1.1)(x:P.TX s=P.TX t):s=t:=by rcases s with⟨i,s⟩;rcases t with⟨j,t⟩;have he:i=j:=zG;subst j;have:=((P.e i).orderEmbOfFin rfl).injective x;grind
def ow:W F≃P.t:=Equiv.ofBijective P.f (by
 constructor
 ·intro f g h;apply P.Qc;·exact cA (λs:P.t=>s.1.1) h
  ·rw[<-P.AX f,<-P.AX g,h]
 ·exact λs=>let⟨f,i,x⟩:=P.MX.1<|(P.e s.1).orderEmbOfFin_mem rfl s.2;⟨f,P.SX i<|(P.AX f).t x⟩)
def Hs:sC P.t:=Equiv.sigmaCongrRight<|λi:↥P.c=>finRotate #(P.e i)
def s:sC<|W F:=P.ow.trans<|P.Hs.trans P.ow.symm
lemma QX(f):P.f (P.s f)=P.Hs (P.f f):=P.ow.apply_symm_apply _
lemma uc(f):v (P.s f)=v f:=by rw[<-P.QW,P.QX];rfl
def r(f):=((P.f f).2.1:N)
lemma oi{f g}(e:v f=v g):P.r f<P.r g↔P.o f<P.o g:=by rw[<-P.AX f,<-P.AX g];have h:(P.f f).1=(P.f g).1:=pa e;unfold r;generalize P.f f=a₁ at h⊢;generalize P.f g=a2 at h⊢;rcases a₁ with⟨i,k⟩;rcases a2 with⟨j,l⟩;change i=j at h;subst j;exact((P.e i).orderEmbOfFin rfl).lt_iff_lt.symm
lemma oJ{f g}(e:v f=v g)(hx:P.r f=P.r g):f=g:=by grind[P.Qc e,ly (dk.1<|((P.oi e.s).not).1 zR)<|dk.1<|((P.oi e).not).1 zR]
def T:FS<|W F:=jS.filter λf=>P.r f+1=#(P.e<|v f)
lemma mc{f}:f∈P.T↔P.r f+1=#(P.e<|v f):=by simp[T]
abbrev Qb:=cI v (λf _=>P.fl f)<|λf F g G e=>let h:=P.mc.1 F;let h₂:=P.mc.1 G;by rw[e] at h;exact P.oJ e zR
private lemma Ni{n:N}(i:b9 n)(h:i.1+1≠n):(finRotate n i).1=i.1+1:=by cases n with |zero=>omega |succ n=>rw[finRotate_apply,Fin.val_add_one,In<|λH=>by apply h;rw[H];rfl]
lemma Nx{f}(h:f∉P.T):P.r (P.s f)=P.r f+1:=by rw[P.mc] at h;unfold r;rw[P.QX];exact Ni _ h
abbrev nx{f}(h):=show _<_ by rw[<-P.oi (P.uc f).s,P.Nx h];omega
def i(f):=(P.bg (v f)<|P.o f:R)
lemma dB(f):|P.i f|<=(B L+8*L+4)*P.n:=by
 let hl:=P.V;let h0:0<=B L:=by unfold B;bound
 let hn:=P.J;apply(aA ..).t;rw[Am,Ao zB,Ao<|mN zG (P.QT (v f)<|P.o f).1];grind[Mo (show 0<=(B L+4*L)*P.n by positivity)<|P.fB f,mulL (P.QT (v f)<|P.o f).2<|show 0<=L+1 by grind]
abbrev gG{f g}(e:v f=v g)(x):=(by rw[<-P.QU f,<-P.QU g,i,i,e];exact P.aK (P.fl g) (P.fB _) (P.fB _) x:Ga (P.w f) (P.w g)<=P.i g-P.i f)
lemma gD{f g}(e:v f=v g):Ga (P.w f) (P.w g)<=2*(B L+8*L+4)*P.n:=by
 rcases la _<|P.o g with h|h;·linarith[(P.gG e h).t<|LA _,AS (P.i g)<|P.i f,P.dB g,P.dB f]
 ·grind[GC,(P.gG e.s h).t<|LA _,P.dB f,P.dB g]
def NK(f):=(Ga (P.w f)<|P.w<|P.s f:R)
lemma Wq:∑f:W F,P.NK f<=4*(B L+8*L+4)*P.n^2:=by
 apply(su (s:=jS)<|λf _=>show P.NK f<=P.i (P.s f)-P.i f+if f∈P.T then 4*(B L+8*L+4)*P.n else 0 from by unfold NK;split;linarith[P.gD (P.uc f).s,(abs_le.1<|P.dB f).2,(abs_le.1<|P.dB<|P.s f).1];next h=>linarith[P.gG (P.uc f).s (P.nx h).le]).t;rw[Sa,Sd,Equiv.sum_comp P.s P.i,bf,za,<-sf];simp;let hl:=P.V;let hd:0<=B L:=by unfold B;positivity
 let hn:=P.J;let c:(#P.T:R)<=P.n:=Cl.2 P.Qb;apply(mulR c zL).t;grind
variable{f g:W F}(he:v f=v g)
include f g he
lemma WN(x:P.o f<P.o g):sep L a<=(P.w g).1-(P.w f).1+P.SP (v f) (P.o f)*((P.w g).2-(P.w f).2):=by
 let H:=P.fH g;rw[<-he] at H;let E:=P.P (v f) (P.o f)<|P.o g;rw[P.fH f,H] at E;unfold o at E;let d:0<=B L-3*L:=by unfold B;nlinarith
 let u:=P.kS f.1.2<|P.loc g.1;unfold cH at u;rw[E] at u;unfold Ga at u;apply lr _<|du.2 x;unfold w o;linarith only[u,mulL ((LA<|(P.loc g.1).1-(P.loc f.1).1).t<|AR<|An<|(P.loc g.1).2-(P.loc f.1).2) P.j.le,mN (mN d P.J)<|sN<|(P.loc g.1).1-(P.loc f.1).1]
end Gh
namespace Ay
open Average
section
variable{Ω:N->Type*}[∀n,fT<|Ω n]{π:PE Ω}
section
variable{f g:Vl Ω}{M:O}
def increment(π:PE Ω)(u:Vl Ω):Vl Ω:=λn x=>u n (π n x)-u n x
def fW(π:PE Ω)(u:Vl Ω)(j:N):Vl Ω:=λn x=>(u n ((π n^j) x)-u n x)/j
def bK(π:PE Ω)(u:Vl Ω)(j:N):Vl Ω:=λn x=>(u n x-u n (((π n)⁻¹^j) x))/j
lemma Spd.u{u w}(h:Spd π (increment π u) w):Prf (fW π u) w:=by rw[<-(λh u=>(by funext j n x;rw[Sh,q,fW];apply cA (./(j:R));simpa[pW,n1,c5,nW,increment] using(Finset.sum_range_sub (λi=>u n<|(h n^i) x) j):Sh h (increment h u)=fW h u))];exact h.o
lemma Spd.m{u w}(h:Spd π (increment π u) w):Prf (bK π u) w:=by rw[<-(λH u=>(by funext j n x;rw[BQ,Sh,q,bK];apply cA (./(j:R));refine vc (Sc rfl ?_)<|Finset.sum_range_sub' (λi=>u n<|((H n)⁻¹^i) x) j;intro i _;unfold increment Cj;rw[pW,n1,<-n1 _<|(H n)⁻¹,<-pw,pW,n1,<-n1 (H n) _,ic,nW]:(λj=>BQ (Cj H)<|Sh (Cj H) (increment H u) j)=bK H u))];exact h.b
abbrev Ai(Ω:N->Type*):=∀n,Ω n->Prop
abbrev Oj(Ω:N->Type*):=∀n,(Ω n->Prop)->R
def gh(A:Ai Ω):Vl Ω:=λn x=>GE<|A n x
def eval(J:Oj Ω)(A:Ai Ω):N->R:=λn=>J n<|A n
def Stb(π:PE Ω)(A):=Inv π<|gh A
structure Opt(π:PE Ω)(J:Oj Ω)(A:Ai Ω):Prop where
 s:Stb π A
 x:∀B,Stb π B->Ax (eval J B)<=Ax (eval J A)
def uR(J:Oj Ω)(K):=∀n A,|J n A|<=K
omit[∀n,fT<|Ω n] in
lemma lh(A:Ai Ω):BD (gh A) 1:=λ_ _=>(Ao<|gA _).le.t<|gl _
omit[∀n,fT<|Ω n] in
abbrev uR.v{J}{K}(h:uR J K)(A:Ai Ω):=show Lf (eval J A) U _ from lI (.fa λn=>h n _)
lemma Stb.a(h:PE Ω):Stb h<|λ_ _=>True:=NR.r _
lemma TZ(H){J}{K}(h:uR J K):∃A:Ai Ω,Opt H J A:=by
 let S:=(λA=>Ax<|eval J A) ''{A|Stb H A};let s:S.Nonempty:=⟨_,_,Stb.a H,rfl⟩;let w:c0 S:=⟨K,by rintro _⟨A,_,rfl⟩;exact Lt (h.v A) (.fa λn=>(LA<|eval J A n).t<|h n<|A n)⟩;let b:=sSup S;let t:=λj:N=>(1:R)/(j+1);let u (j):0<t j:=zB;let x (j:N):∃A,Stb H A/\b-t j<Ax (eval J A):=xS<|exists_lt_of_lt_csSup s<|sub_lt_self b<|u j;choose A v a using x;let p:=λj n=>Av (BQ H<|gh<|A j) (gh<|A j) n<=t j/\b-t j<eval J (A j) n;let W (j):Uq λn=>p j n:=(NR.e (v j)<|u j).a4<|(To.1<|h.v<|A j).1 _<|a j;let⟨P,q,V⟩:=sw p W;let B:=λn=>A (P n) n;let T:Lf (λn=>t<|P n) U<|N2 0:=dx.cp q;use B,?_,?_
 ·apply Sz (.fa<|DN _ _) _ T;exact V.m λn Q=>(Q (P n) LR).1
 ·intro C c;apply(cU w ⟨C,c,rfl⟩).t;let l:=T.const_sub b;rw[bZ] at l;exact lL l (h.v B)
  <|V.m λn Q=>(Q (P n) LR).2.le
variable{α:Type*}[fT α][ct α]
end
variable{α:Type*}
lemma Ev[∀n,ct<|Ω n](f:Vl Ω){b}(B:0<b):∃r:R,0<r/\r<b/\∀π,Inv π f->Stb π (λn x=>f n x<r):=by
 let a:=λt n=>Fq λx=>f n x<t;let c:=λt=>Ax<|a t;let z (t):oX (a t) U<|N2<|c t:=Im (λ_=>fN _)<|λ_=>fQ _;let C:c6 c:=λt u v=>LO (z t) (z u) λn=>EE λ_ _=>GM λq=>q.te v;let⟨r,H,L⟩:=(C.countable_not_continuousAt.dense_compl R).exists_between B;let G:dD c r:=not_not.1 H;refine⟨r,L.1,L.2,λπ h=>NR.g ?_⟩;intro e E;let J:oX id (𝓝[>](0:R))<|N2 0:=tW o2;let I:=J.const_add r;let K:=J.const_sub r;rw[cP] at I;rw[bZ] at K;let T:=(G.tendsto.cp I).bn<|G.tendsto.cp K;let⟨d,D,P⟩:=(((To.1 T).2 e<|by simp[E]).a4 dA).ah;let v:0<d:=P;let W:=((z<|r+d).bn<|z<|r-d).add<|NR.s (r:=1/d) h;apply f1<|(To.1 W).2 e (by simpa using D);intro n n0;apply Ln _ n0.le;unfold a Fq Av;rw[mx,<-Ed,<-ED];apply EE;intro x _;unfold gh BQ;rw[div_mul_eq_mul_div,one_mul];apply show∀a b r:R,|GE (b<r)-GE (a<r)|<=GE (a<r+d)-GE (a<r-d)+|b-a|/d from ?_;clear*-v;intro a b r;by_cases U:|b-a|<d
 ·have V:=dn (An<|b-a) v.le;let L:=dy.1 U;grind[GE]
 ·let q:1<=|b-a|/d:=by rwa[le_div_iff₀ v,one_mul,<-dk]
  grind[GE]
def GX(A B:Ai Ω):Ai Ω:=λn x=>A n x/\B n x
def oM(A:Ai Ω):Ai Ω:=λn x=>¬A n x
lemma VA(p q P Q):|GE (p/\q)-GE (P/\Q)|<=|GE p-GE P|+|GE q-GE Q|:=by grind[GE]
lemma Stb.c{A}(h:Stb π A):Stb π<|oM A:=by rwa[Stb,Inv,NR,show Av _ _=Av (BQ π<|gh A) (gh A) by funext n;apply ec rfl;grind[BQ,gh,oM]]
lemma Stb.i{A B}(a:Stb π A)(b:Stb π B):Stb π<|GX A B:=by let h:=s0 a b;rw[cP] at h;apply Sq (DN _ _) _ h;intro n;unfold Av;rw[<-ED];exact EE λ_ _=>VA ..
section
variable{f:Vl Ω}(h:Inv π f)
include f h
lemma Inv.p{c}(φ:R->R)(F:∀x y,|φ x-φ y|<=c*|x-y|):Inv π<|λn x=>φ<|f n x:=by apply Sq (DN _ _) _<|NR.s (r:=c) h;intro n;unfold Av;rw[mx];exact EE λ_ _=>F ..
lemma Inv.a:Inv π<|λn x=>|f n x|:=h.p (c:=1) _ zG
abbrev Inv.scl(r):=h.p (λx=>r*x) λx y=>by rw[<-Ml,Am]
end
lemma Inv.add{f g}(h:Inv π f)(p:Inv π g):Inv π<|λn x=>f n x+g n x:=by let H:=s0 h p;rw[cP] at H;apply Sq (DN _ _) _ H;intro n;unfold Av;rw[<-ED];grind[BQ,EE]
lemma Inv.S{f g}(h:Inv π f)(H:Inv π g):Inv π<|λn x=>f n x-g n x:=xS<|h.add<|H.scl<|-1
end
abbrev Ro(Ω:N->Type*):=∀n,Ω n
variable{Ω:N->Type*}[∀n,fT<|Ω n]
def DH(r:Ro Ω)(f:Vl Ω):N->R:=λn=>f n<|r n
def Hr(r)(f:Vl Ω):=(Ax<|DH r f:R)
def CM(π:PE Ω)(r:Ro Ω):Ro Ω:=λn=>π n<|r n
def TY(P:Ro Ω->Prop):Prop:=∀ε:R,0<ε->∃A:Ai Ω,(Uq λn=>Fq (A n)<=ε)/\∀r:Ro Ω,(Uq λn=>¬A n (r n))->P r
def dY(j:N):R:=(1/(2:R))^j
lemma dP(j):0<dY j:=by unfold dY;simp
lemma dZ:Lf dY aT<|N2 0:=tendsto_pow_atTop_nhds_zero_of_lt_one zF zW
lemma Kp(S:FS N):∑i∈S,dY i<=2:=(summable_geometric_two.sum_le_tsum S<|λi _=>(dP i).le).tq tsum_geometric_two
lemma Ud(j k):dY (j+k)=dY j*dY k:=cS ..
section
variable{P Q:Ro Ω->Prop}
lemma TY.o(h:∀r,P r):TY P:=λε e=>⟨λ_ _=>dF,.fa<|λn=>by simp[Fq,GE,e.le],λr _=>h r⟩
lemma TY.m(h:TY P)(h':∀r,P r->Q r):TY Q:=λε e=>let⟨A,hA,hp⟩:=h _ e;by tauto
lemma TY.a(p:TY P)(q:TY Q):TY<|λr=>P r/\Q r:=by
 intro ε e;let⟨A,a,hp'⟩:=p _<|Hp e;let⟨B,b,hq'⟩:=q _<|Hp e;use λn x=>A n x\/B n x,?_,?_;·exact f2 a b λn hn hn'=>(fO ..).t zG
 ·aesop
lemma TY.M(h:TY P)(H):TY<|λr=>P<|Ay.CM H r:=by exact λε e=>let⟨A,a,p⟩:=h _ e;⟨λn x=>A n _,a.m λn q=>(Fp _ _).le.t q,λr Q=>p _ Q⟩
lemma Ki(A:N->Ai Ω)(c:N->R){ε}(C:∀j,Uq λn=>Fq (A j n)<=c j)(s:∀S:FS N,∑j∈S,c j<=ε):∃B:Ai Ω,(Uq λn=>Fq (B n)<=ε)/\∀r:Ro Ω,(Uq λn=>¬B n (r n))->∀j,Uq λn=>¬A j n (r n):=by
 let⟨H,h,v⟩:=sw _ C;use λn x=>∃j∈jN<|H n+1,A j n x,?_,?_;·exact f1 v λn p=>(Je _<|λj=>A j n).t<|(su zG).t<|s _
 ·intro r P j;grind[f2 P<|h.ev<|EG j]
abbrev TY.t{T:N->Ro Ω->Prop}(h:∀j,TY<|T j):=show TY _ by
 intro E e;choose A hA hT using λj=>h j _<|MP (Hp e)<|dP j;let s (S:FS N):∑j∈S,E/2*dY j<=E:=by rw[<-Mu];exact(mulL (Kp S) (Hp e).le).t zb
 let⟨B,b,u⟩:=Ki A _ hA s;use B,b,λr H j=>hT j r<|u r H j
lemma TY.l{P:Type*}[dH P]{T:P->Ro Ω->Prop}(h:∀i,TY<|T i):TY<|λr=>∀i,T i r:=by
 rcases isEmpty_or_nonempty P with H|H;·exact .o λ_ i=>isEmptyElim i
 let⟨f,F⟩:=dG P;apply(TY.t<|λj=>h _).m;intro r p i;obtain⟨j,rfl⟩:=F i;exact p j
lemma TY.e[∀n,ct<|Ω n](h:TY P)(A:Ai Ω){D}(d:0<D)(a:Uq λn=>D<=Fq (A n)):∃r:Ro Ω,P r/\Uq λn=>A n<|r n:=by let⟨B,b,hp⟩:=h _<|Hp d;let r:=λn=>oK<|λx=>A n x/\¬B n x;have he:Uq λn=>A n (r n)/\¬B n (r n):=f2 a b λn ha hb=>oH (p:=λx=>A n x/\¬B n x) (by by_contra! h';let h1:=fq h';linarith);aesop
abbrev TY.T{A:N->Ai Ω}{C}(c:0<=C)(h:∀j,Uq λn=>Fq (A j n)<=C*dY j):=show TY _ by
 intro E e;let t:=(dZ.cm C).mc 2;rw[rx,rq] at t;let⟨m,M⟩:=((To.1 t).2 _ e).ah;let s (S:FS N):∑j∈S,C*dY (m+j)<=E:=by simp[Ud,<-mA,<-Mu];exact(mulL (Kp S)<|mN c (dP m).le).t M.le
 let⟨B,b,H⟩:=Ki (λj=>A<|m+j) _ (λj=>h<|m+j) s;exact⟨B,b,λr p=>f1 (EG m)<|λj J=>by simpa[Nat.add_sub_of_le J] using H r p<|j-m⟩
abbrev TY.r{A:Ai Ω}(h:Lf (λn=>Fq<|A n) U _):=show TY _ by exact λε e=>⟨A,((To.1 h).2 _ e).m λ_ H=>H.le,λ_ p=>p⟩
omit[∀n,fT<|Ω n] in
lemma BD.s{f}{M}(F:BD f M)(r:Ro Ω):Lf (DH r f) U<|N2<|Hr r f:=lI (.fa λn=>F n _)
omit[∀n,fT<|Ω n] in
lemma BD.H{f}{M}(F:BD f M)(r:Ro Ω):|Hr r f|<=M:=Lt (F.s r).abs (.fa λn=>F n _)
lemma TY.f{f:Vl Ω}{M}(h:Uq λn=>BJ f n<=M):TY<|λr=>Lf (DH r f) U<|N2<|Hr r f:=by
 intro ε e;obtain⟨J,j,hJ0⟩:=(((To.1<|NL.aB _).2 _ e).a4<|eG 0).ah;use λn x=>(J:R)< |f n x|,?_,?_;·exact f1 h<|λn H=>let p:(0:R)<J:=zB;(fm p zF zG).t<|(dv H p.le).t j.le
 ·exact λr P=>lI<|P.m λ_ H=>lN H
lemma NR.Ty{f g:Vl Ω}(h:NR f g):TY<|λr=>Lf (λn=>f n (r n)-g n (r n)) U<|N2 0:=by
 let t (j):Lf (λn=>Fq _) U<|N2 0:=by let H:=s3 h<|dY j;rw[zd] at H;exact Sq (λ_=>fN _) (λn=>DL _ _ n<|dP j) H
 apply(TY.t
 <|λj=>TY.r<|t j).m;exact λr p=>nm.2<|λε e=>let⟨j,hj⟩:=((To.1 dZ).2 _ e).ah;f1 (p j)<|λn hn=>by rw[Dq,bZ];order
def Lg(F:N->Vl Ω)(g:Vl Ω)(r:Ro Ω):Prop:=∀ε:R,0<ε->∀ᶠ j in aT,Uq λn=>|F j n (r n)-g n (r n)|<ε
lemma Prf.Ty{F}{g:Vl Ω}(h:Prf F g):TY<|Lg F g:=let t (i:N):TY<|λr=>∀ᶠ j in aT,Uq λn=>|F j n (r n)-g n (r n)|<=dY i:=λE e=>let⟨m,M⟩:=h _ (dP i) _ e;let A:=λk n (x:Ω n)=>∃j:N,m<=j/\j<=k/\dY i< |F j n x-g n x|;let⟨P,H,v⟩:=sw _ M;⟨λn=>A (P n) n,v.m<|λn q=>q (P n) LR,λr p=>f1 (EG m)<|λj J=>f2 p (H.ev<|EG j)<|λn q hjn=>by grind⟩;(TY.t t).m<|λr p E e=>let⟨i,hi⟩:=((To.1 dZ).2 _ e).exists;(p i).m λ_ J=>J.m zA
structure Pl(Ω:N->Type*) where
 x:PE Ω
 y:PE Ω
 c:∀n,Commute (x n)<|y n
def Hq(π)(b:dJ):=(if b then π else Cj π:PE Ω)
def sn(b:dJ)(i:N):ZZ:=if b then i else-(i:ZZ)
def Rg(f:ZZ×ZZ->R)(u v)(i j):=(𝔼 b∈jN j,𝔼 a∈jN i,f (sn u a,sn v b):R)
def RM(f)(c):=∀u v:dJ,∀ε:R,0<ε->∃m:N,∀i≥m,∀j≥m,|Rg f u v i j-c|<ε
def rf(f:ZZ×ZZ->R)(k)(p):=(Rg (λq=>f<|q+p) tX tX k k:R)
def Hm(f)(c):=RM f c/\∀ε:R,0<ε->∃k:N,0<k/\∃d:R,|d|<ε/\RM (λp=>|rf f k p-c|) d
namespace Pl
variable(T:Pl Ω)
def t(p:ZZ×ZZ):PE Ω:=λn=>T.x n^p.1*T.y n^p.2
def fld(r)(f)(p):=(Hr (CM (T.t p) r) f:R)
def V(f)(u v)(i j):=(Sh (Hq T.y v) (Sh (Hq T.x u) f i) j:Vl Ω)
def o(f)(k):=(T.V f tX tX k k:Vl Ω)
omit[∀n,fT<|Ω n] in
lemma d(p q)(n):T.t (p+q) n=T.t p n*T.t q n:=by simp[t,k8,zpow_add];grind[mA,mA<|T.x n^q.1,((T.c n).zpow_zpow q.1 p.2).eq]
omit[∀n,fT<|Ω n] in
abbrev g(r)(f)(p q):=show T.fld _ f q=T.fld r f (q+p) by rw[fld,fld,show CM (T.t q) (CM (T.t p) r)=CM (T.t<|q+p) r by grind[CM,T.d,n1]]
omit[∀n,fT<|Ω n] in
lemma S(h:PE Ω)(u)(a n:N):h n^sn u a=Hq h u n^a:=by cases u<;>simp[Hq,sn,Cj]
omit[∀n,fT<|Ω n] in
lemma b{f}{M}(F:BD f M)(m:0<=M) (u v)(i j):BD (T.V f u v i j) M:=(F.v m _ i).v m _ j
end Pl
lemma ta{α}(S:FS α){f:α->N->R}{a:α->R}(h:∀i,Lf (f i) U<|N2<|a i):Lf (λn=>𝔼 i∈S,f i n) U<|N2<|𝔼 i∈S,a i:=by simp[ee];exact(tF S<|λi _=>h i).div_const _
omit[∀n,fT<|Ω n] in
lemma Pl.h(T:Pl Ω)(r:Ro Ω){f}{M}(F:BD f M) (u v:dJ)(i j:N):Hr r (T.V f u v i j)=Rg (T.fld r f) u v i j:=by apply s4;change Lf (λn=>T.V f u v i j n<|r n) U _;simp[λf u v i j n x=>show T.V f u v i j n x=Rg (λp=>f n<|T.t p n x) u v i j by simp[V,Sh,shf,Rg,t,n1,S]];exact ta _<|λb=>ta (jN i)<|λa=>F.s _
def ET(F:N->N->Vl Ω)(g:Vl Ω):Prop:=∀ε:R,0<ε->∃m:N,∀k:N,Uq λn=>∃E:Ω n->R,(∀x,0<=E x)/\𝔼 x,E x<=ε/\∀i≥m,i<=k->∀j≥m,j<=k->∀x,|F i j n x-g n x|<=E x
end
section
variable{f g h:Vl Ω}{M:O}{T:Pl Ω}
lemma Cn.r[∀n,ct<|Ω n]{F}{s}(f:Cn F g)(b:∀j,BD (F j) M)(G:BD g M)(Q:Cn (Sh s g) h):ET (λi j=>Sh s (F i) j) h:=by
 intro q hε;let e:0<q/3:=zb;let hM:=G.o;let⟨t,u,T⟩:=BU e<|2*M/(q/3);let⟨m,U⟩:=f t u;let⟨l,L⟩:=Q _ e;use uP m l;intro k;apply f2 (U k)<|L k;intro n v P;let⟨E,hE,p,hbound⟩:=v;let⟨D,V,H,hbound'⟩:=P;let d:=λx=>min (E x)<|2*M;let w (x):0<=d x:=zG;use λx=>xi (s n) k d x+D x,?_,?_,?_;·exact λx=>aN (KO ..)<|V x
 ·rw[ED];linarith[((Xm (s n) k zL w (λ_=>mH ..) e).t<|Aa LR<|mulL ((EE<|λ_ _=>mL _ _).t p) zL),H,T]
 ·intro i hi hi' j hj J x;apply(aL _ (Sh s g j n x) _).t;apply Aa _ zG;unfold Sh;rw[<-sU];apply(Hb ..).t;apply Ln _<|lx (s n) J d x;apply UY;exact λy=>le_min zG<|(AS _ _).t<|(Aa (b i n y)<|G n y).t zb
lemma ET.Ty{F}(h:ET F g)(b:∀i j,BD (F i j) M)(G:BD g M):TY<|λr=>∀ε:R,0<ε->∃m:N,∀i≥m,∀j≥m,|Hr r (F i j)-Hr r g|<ε:=by
 let t (a:N):TY<|λr=>∃m:N,∀i≥m,∀j≥m,|Hr r (F i j)-Hr r g|<=dY a:=by
  intro D d;let q:=dP a;let⟨m,v⟩:=h _<|MP d q;let A:=λk n (x:Ω n)=>∃i≥m,i<=k/\∃j≥m,j<=k/\dY a< |F i j n x-g n x|;let w (k):Uq λn=>Fq (A k n)<=D:=f1 (v k) λn p=>let⟨E,W,H,hbound⟩:=p;by grind[Ln _<|(Di q).2 H,fm q W]
  let⟨V,P,K⟩:=sw _ w;exact⟨λn=>A (V n) n,K.m<|λn p=>p (V n) LR,λr Q=>⟨m,λi T j z=>Lt (((b i j).s r).bn<|G.s r).abs<|f3 Q (P.ev<|EG i) (P.ev<|EG j) λn p u J=>lN<|λX=>p ⟨i,T,u,j,z,J,X⟩⟩⟩
 exact (TY.t t).m<|λr Q ε e=>let⟨a,q⟩:=((To.1 dZ).2 _ e).ah;let⟨m,v⟩:=Q a;⟨m,zG⟩
structure Pred(T:Pl Ω)(f g:Vl Ω)(M:R):Prop where
 i:BD f M
 o:BD g M
 w:∃h:Vl Ω,BD h M/\PJ T.x f h/\PJ T.y h g
lemma Pc[∀n,ct<|Ω n](T)(F:BD f M):∃g,Pred T f g M:=let⟨h,H,p⟩:=F.p T.x;let⟨g,G,q⟩:=H.p T.y;⟨g,F,G,h,H,p,q⟩
lemma Inv.y{H}(h:Inv H f)(z:ZZ):Inv (λn=>H n^z) f:=by cases z with
 |ofNat j=>exact h.o _
 |negSucc j=>exact h.i.o _
abbrev PJ.r{H}(h:PJ H f g)(i)(u):=(by
 cases u;·exact h.i i
 ·exact h:PJ (Hq H u) f g)
namespace Pred
variable[∀n,ct<|Ω n](h:Pred T f g M)
abbrev k(h:Pred T f g M):=let⟨_,_,p,q⟩:=h.w;q.T (p.o h.i)<|λn=>(T.c n).symm
abbrev c(h:Pred T f g M):=let⟨_,b,_,q⟩:=h.w;q.o b
lemma W(h:Pred T f g M):TY<|λr=>∀p:ZZ×ZZ,T.fld r g p=Hr r g:=TY.l<|λp=>let b:BD (BQ (T.t p) g) M:=λn x=>h.o n _;((λx y=>show Inv (T.t p) g by exact(NR.m (x.y p.1)<|λn=>T.y n^p.2).trans<|y.y p.2) (k h)<|c h).Ty.m λr H=>c8.1<|tu ((b.s r).bn<|h.o.s r) H
lemma r(h:Pred T f g M):TY<|λr=>RM (T.fld r f)<|Hr r g:=by apply TY.l;intro u;apply TY.l;intro v;apply((show ET (T.V f u v) g from let⟨_,b,p,q⟩:=h.w;((p.r (p.o h.i) u).cn h.i b).r (h.i.v h.i.o _) b<|(q.r h.c v).cn b h.o).Ty (T.b h.i h.i.o u v) h.o).m;intro r H;simp_all[T.h r h.i]
omit[∀n,ct<|Ω n] in
lemma S(h:Pred T f g M):Ah (T.o f) g:=let⟨_,_,p,q⟩:=h.w;p.y q
end Pred
end
variable{π:PE Ω}{f g:Vl Ω}{T:Pl Ω}{M:O}
lemma PJ.B(h:PJ π f g){ε}(e:0<ε):Uq λn=>BJ g n<=BJ f n+ε:=let⟨j,J⟩:=(h _ e).ah;f1 J (λn H=>xO ((abs_le.1 (((show|BJ (Sh π f j) n-BJ g n|<=Av _ g n from by unfold BJ;rw[<-Ed];exact(AE ..).t<|EE zG)).t H)).1)<|Ky π f j n)
lemma Pred.B(h:Pred T f g M){ε}(e:0<ε):Uq λn=>BJ g n<=BJ f n+ε:=let⟨_,_,p,q⟩:=h.w;f2 (p.B<|Hp e) (q.B<|Hp e) zG
def Dv(T:Pl Ω)(f g:Vl Ω)(k:N):Vl Ω:=λn x=>|T.o f (k+1) n x-g n x|
namespace Pred
variable[∀n,ct<|Ω n]
lemma D(h:Pred T f g M)(k):BD (Dv T f g k)<|2*M:=λn x=>by rw[Dv,abs_abs];exact(AS ..).t ((Aa (T.b h.i h.i.o tX tX (k+1) (k+1) n x)
 <|h.o n x).t zb)
omit[∀n,ct<|Ω n] in
lemma e(h:Pred T f g M){ε}(e:0<ε):∃k,Uq λn=>BJ (Dv T f g k) n<=ε:=by
 let j:=((h.S _ e).a4<|eG 0).ah;rcases j with _|k;·omega
 ·use k;grind[BJ,Dv,Av]
lemma d(h:Pred T f g M){r}(c:∀p,T.fld r g p=Hr r g)(k)(p):T.fld r (Dv T f g k) p=|rf (T.fld r f) (k+1) p-Hr r g|:=by let s:=CM (T.t p) r;let E:T.fld r (Dv T f g k) p=|Hr s (T.o f<|k+1)-Hr s g|:=s4<|(((T.b h.i h.i.o _ _ _ _).s s).bn<|h.o.s s).abs;let e:Hr s g=Hr r g:=c p;rw[E,e,Pl.o,T.h s h.i,rf];grind[funext<|T.g r f p]
abbrev H(h:Pred T f g M):=show TY<|λr=>Hm _<|Hr r g by choose D hD using λk=>Pc T<|h.D k;let s (t:R)(ht:0<t):∃k,Uq λn=>BJ (D k) n<=t:=let⟨k,K⟩:=h.e<|Hp ht;⟨k,by grind[f2 K<|(hD k).B<|Hp ht]⟩;apply(h.r.a (h.W.a (((λb=>show TY<|λr=>∀ε:R,0<ε->∃j,|Hr r<|D j|<ε by
  let T (k:N):TY<|λr=>∃j,|Hr r<|D j|<=dY k:=by
   intro d hδ;let K:=dP k;let⟨j,J⟩:=s (d*dY k) zL;refine⟨λn x=>dY k< |D j n x|,?_,?_⟩;·exact f1 J λn H=>(fm K zF<|λ_ X=>X.le).t<|(Di K).2 H
   ·exact λr p=>⟨j,Lt ((b j).s r).abs<|p.m λ_ H=>lN H⟩
  apply(TY.t T).m;intro r p ε e;let⟨k,K⟩:=((To.1 dZ).2 _ e).ah;let⟨j,J⟩:=p k;grind)<|λk=>(hD k).o).a<|TY.t<|λk=>(hD k).r))).m;exact λr⟨hr,hc,hsmall,hrect⟩=>⟨hr,λε e=>let⟨k,K⟩:=hsmall _ e;⟨k+1,SU _,_,K,by rw[<-funext<|h.d hc k];exact hrect k⟩⟩
end Pred
variable[∀n,ct<|Ω n](h:Pred T f g M)
include h
lemma Pred.p(F:∀n x,0<=f n x):TY<|λr=>Hm (T.fld r f) (Hr r g)/\∀p:ZZ×ZZ,0<T.fld r f p->0<Hr r g:=h.H.a ((by apply TY.l;intro p;apply(((by
 let q (j):TY<|λr=>dY j<Hr r f->0<Hr r g:=by
  intro e E;let a:=dP j;let⟨r,R,u,H⟩:=Ev g<|MP E a;let A:=λn x=>g n x<r;let Z:=gh A;refine⟨λn x=>dY j<f n x/\A n x,?_,?_⟩
  ·let⟨_,b,p,q⟩:=h.w;let W:=(q.t b (lh A)<|H _ h.c).add<|p.t h.i (lh A)<|H _ h.k;apply f1<|(To.1 W).1 (r-e*dY j) zG;intro n hn;have C:𝔼 x,Z n x*g n x<=r:=jO jU λx _=>by by_cases X:g n x<r<;>simp[Z,gh,A,GE,X]<;>grind
   apply Ln _<|show (𝔼 x,Z n x*f n x)/dY j<=e from (Di a).2 (by unfold Z at C⊢;grind);exact fm a (λx=>mN (gA _)<|F n x)<|by intro x h;rw[show Z n x=1 from gO h.2,om];exact h.1.le
  ·exact λr₀ p H=>R.te<|gf (h.o.s r₀)<|f2 p ((To.1<|h.i.s r₀).1 _ H) λn Q P=>lN<|λu=>Q ⟨P,u⟩
 exact (TY.t q).m<|λr p H=>let⟨j,J⟩:=((To.1 dZ).2 _ H).ah;p j J:TY<|λr=>0<Hr r f->0<Hr r g).M<|T.t p).a h.W).m;intro r⟨hr,hc⟩ h';rw[<-hc p];exact hr h'))
end Ay
section
open Ay
section
variable{F:FA}{L a δ:O}
abbrev Gh.Qf(P:Gh F L a):=show#F.c<=(2*_+1)^2 by rw[<-Cx _];exact cI P.m (λ_ x=>P.IM x) P.Ii
structure PH(L a δ:R) where
 f:N->FA
 pH:∀n,Gh (f n) L a
 D:∀n,δ*(pH n).n^2<=#(f n).c u:∀n,(f n).c.Nonempty
 P:0<δ
 S:Lf λn=>#(pH n).c aT aT
abbrev Jz(Q:∀{F:FA},Gh F L a->Prop)(d)(h:∀m:N,∃F:FA,∃P:Gh F L a,Q P/\m<=#F.o/\δ*(#F.o:R)^2<=#F.c):=(by
 choose F P hQ hP using λn=>h<|n+1;let hc (n:N):(n:R)+1<=#(F n).o:=xF (hP n).1;let D (n):=(hP n).2;let t:Lf (λn=>(#(F n).o:R)) aT aT:=by apply TA aT _ NL;exact .fa zG
 use! F,P,?_,?_,d,?_,hQ;·exact λn=>Ln (by unfold Gh.n;gcongr;exact(P n).b)<|D n
 ·exact λn=>let hp:(0:R)<#(F n).o:=zG;let p:=lO zB<|D n;jY.1<|xF p
 ·apply o0.2;intro m;let B:=(2*(Gh.uT L a*m)+1)^2;apply f1<|(((tendsto_pow_atTop (by decide:2≠0)).cp t).const_mul_atTop d).ev<|eG (B:R);intro n H;by_contra! hlt;exact(H.te<|D n).neG<|by exact_mod_cast ((P n).Qf.t<|by unfold B;gcongr):∃S:PH L a δ,∀n,Q<|S.pH n)
namespace PH
variable(S:PH L a δ)
abbrev g(n):=W<|S.f n
abbrev Si(n):=↥(S.f n).c
instance n(n:N):ct<|S.Si n:=(S.u n).to_subtype
instance Qi(n:N):ct<|S.g n:=⟨(oD<|S.Si n,0)⟩
def s:PE S.g:=λn=>(S.pH n).s
def first:Vl S.g:=λn f=>((S.pH n).w f).1
def y:Vl S.g:=λn f=>((S.pH n).w f).2
def SP:Vl S.g:=λn f=>(S.pH n).SP (v f)<|(S.pH n).o f
def l:Vl S.g:=λn f=>(S.pH n).NK f
def b(L δ):=4*(B L+8*L+4)/δ
lemma Zn(n):1<=(S.pH n).n:=by let⟨x,X⟩:=S.u n;exact(S.pH n).NO X
lemma zs(n):0<(S.pH n).n:=d1.te<|S.Zn n
lemma zS:Lf (λn=>(S.pH n).n) U aT:=(NL.cp S.S).aU UL
lemma q(n):δ*(S.pH n).n^2<=qB (S.g n):=(S.D n).t<|by change(#(S.f n).c:R)<=(qB _:R);rw[λF=>(zF:qB (W F)=#F.c*4)];grind
lemma j(n):(0:R)<qB (S.g n):=zL
lemma t(n):CO S.l n<=b L δ:=by
 let hL:=(S.pH n).V;let d:=S.P;let hd:0<=B L:=by unfold B;bound
 rw[CO,ee,jZ,b,DD (S.j n) d];apply (mulR (S.pH n).Wq d.le).t<|Ln (lq zQ)<|mulL (S.q n) zG
lemma x(n):BJ (increment S.s S.first) n<=b L δ:=by apply Ln _<|S.t n;exact EE λf _=>gF ..
lemma sB:BD S.SP L:=λn f=>(S.pH n).sB _ ((S.pH n).fl f) _<|(S.pH n).fB f
end PH
namespace Ay
abbrev Th(Ω:N->Type*):=λn=>Ω n×F4
variable{α:Type*}
def l(A:α×F4->Prop)(x:α×F4):Prop:=∀i,A (x.1,i)
def LC[fT α](W:α×F4->R)(A:α×F4->Prop):R:=𝔼 x,GE (A x)*W x
def Rn(A R:α×F4->Prop)(x):=A x/\¬R x
def rv(A R:α×F4->Prop)(x):=A x/\R x
lemma rU[fT α](f:α×F4->R):𝔼 x:α×F4,∑i:F4,f (x.1,i)=4*𝔼 x,f x:=by rw[qC,qC,Sy,Sy f];simp[sK,cf,nE,<-Mu];ring
lemma KR[fT α]{W:α×F4->R}(hW:∀x,1<=W x)(A):0<=LC W A:=En λx _=>mN (gA _) zG
lemma KQ[fT α]{W:α×F4->R}(hW:∀x,1<=W x)(A):LC W A<=𝔼 x,W x:=EE λx _=>mO zG<|gl _
variable{Ω:N->Type*}[∀n,fT<|Ω n][∀n,ct<|Ω n]
def el(A:Ai<|Th Ω):Ai<|Th Ω:=λn=>l<|A n
def oj(W:Vl<|Th Ω)(b:R):Oj<|Th Ω:=λn A=>Fq (l A)-12*b*LC (W n) A
variable{π:PE<|Th Ω}{W p:Vl<|Th Ω}{A R:Ai<|Th Ω}{b K:O}
lemma KH(w:∀n x,1<=W n x)(k:∀n,CO W n<=K)(hb:0<b)(B:12*b*K<=1/2):uR (oj W b) 1:=by
 intro n A;let c:=(mulL ((KQ (w n) A).t<|k n) zG).t B;unfold oj;exact c1.2 ⟨by grind[fN],xO (mN zL<|KR (w n) A)<|fQ<|l A⟩
end Ay
end
namespace Ay
variable{Ω:N->Type*}[∀n,fT<|Ω n][∀n,ct<|Ω n]{π:PE<|Th Ω}{W p:Vl<|Th Ω}{A R:Ai<|Th Ω}{b K:O}
lemma DE{α}[fT α](A R:α×F4->Prop)(W p:α×F4->O)(b:O)(P:∀x,R x->p x<=2*b*W x):let a:=Fq<|l A;let c:=Fq<|l<|Rn A R;let j:=a-12*b*LC W A;let J:=c-12*b*LC W (Rn A R)
  a-c<=2*(J-j)-12*(𝔼 x,GE (rv A R x)*p x-𝔼 x,GE (rv A R x)*GE (l A x)):=by
 let H:𝔼 x,GE (rv A R x)*p x<=2*b*LC W (rv A R):=by
  rw[LC,mx];apply EE;intro x _;by_cases h:rv A R x
  ·rw[gO h,om,om];exact P x h.2
  ·rw[Go h,rq,rq,rx]
 dsimp only;rw[show LC W A=LC W (Rn A R)+LC W (rv A R) from by unfold LC;rw[<-ED];apply ec rfl;intro x _;by_cases P:R x<;>simp only[Rn,rv,P,not_true,not_false_eq_true,and_false,and_true,Go _,rq,za,cP]];linarith[(show Fq (l A)-Fq (l<|Rn A R)<=4*𝔼 x,GE (rv A R x)*GE (l A x) by
  let f:=λx=>GE (rv A R x)*GE (l A x);rw[<-rU f,Fq,Fq,<-Ed];apply EE;intro x _;let F (i:F4)(_:i∈jS):0<=f (x.1,i):=mN (gA _)<|gA _;by_cases a:l A x
  ·rw[gO a];by_cases r:l (Rn A R) x
   ·rw[gO r,bf];exact jX F
   rw[Go r,bZ];unfold l Rn at r;push d2 at r;let⟨i,h⟩:=r;exact (show f (x.1,i)=1 by unfold f;rw[gO ⟨a i,h<|a i⟩,gO<|show l A (x.1,i) from a,om]).ge.t<|oS F<|j1 i
  ·rw[Go a];exact(c7.2<|gA _).t<|jX F),H]
structure Ri(π:PE<|Th Ω)(W:Vl<|Th Ω)(b:O) where
 m:Ai<|Th Ω
 p:Vl<|Th Ω
 s:Stb π m
 D:BD p 1
 G:∀n x,0<=p n x
 P:PJ π (gh<|el m) p
 d:1/2<=Ax (CO<|gh<|el m)
 w:∀n x,m n x->b*W n x<=p n x
abbrev Un(i:Inv π W)(w)(k:∀n,CO W n<=K)(P:0<b)(H):=(by
 let u:=KH w k P H;let⟨A,a⟩:=TZ π u;let f:=gh<|el A;let F:BD f 1:=lh _;let⟨q,_,Q⟩:=F.j π;let p:=λn=>Sh π f (q n) n;let U (n x):0<=p n x:=En λ_ _=>(λ_=>gA _) _;let v:=λn=>F.v zl π (q n) n;let⟨r,z,u',T⟩:=Ev (λn x=>p n x-b*W n x) P;let V:=T _<|(Q.o F).S<|i.scl b;let R:=λn x=>p n x-b*W n x<r;let t (n x)(h:R n x):p n x<=2*b*W n x:=by linarith[h,u',lR P.le<|w n x]
 let e:NR f<|gh<|el<|GX A<|oM R:=let C:=GX A<|oM R;let D:=GX A R;let J:=oj W b;let Z:=Q.t (lh _) (lh D)<|a.s.i V;let e:=((u.v C).bn<|u.v A).cm 2|>.sub (Z.cm 12);let hsup:=a.x C<|a.s.i V.c;NR.g (λc hε=>f1 ((To.1 e).2 _<|show 2*(Ax (eval J C)-Ax (eval J A))-12*0<c by grind) λn d=>by rw[λA R n=>(by rw[Fq,Fq,<-Ed];exact ec rfl λx _=>Ao<|cT.2<|GM<|λh i=>(h i).1:Av (gh<|el A) (gh<|el<|GX A<|oM R) n=Fq (l<|A n)-Fq (l<|Rn (A n)<|R n))];exact(DE (A n) (R n) (W n) (p n) b<|t n).t d.le);use GX A<|oM R,p,a.s.i<|Stb.c V,v,U,Q.left e,?_,?_
 ·rw[<-let v:=gh<|el<|GX A<|oM R;(by let he:=tu (F.m.bn (lh _).m).abs<|Sq (λn=>An<|CO f n-CO v n) (λn=>by unfold CO;rw[<-Ed];exact AE _ _) e;grind:Ax (CO f)=Ax (CO v))];let u:=KH w k P H;let B:Ai<|Th Ω:=λ_ _=>True;let g (n):1/2<=eval (oj W b) B n:=by
   let hu':=(mulL ((KQ (w n)<|B n).t<|k n) zG).t H;let e:Fq (l<|B n)=1:=by let T (x):GE (l (B n) x)=1:=gO<|λ_=>d3;simp[Fq,T]
   rw[eval,oj,e];linarith
  apply(gf (u.v B) (.fa g)).t;apply(a.x B<|Stb.a π).t;exact LO (u.v A) (lh _).m
  <|λn=>sub_le_self _<|mN zL<|KR (w n) _
 ·intro n x X;let T:=lN X.2;grind:Nonempty<|Ri π W b)
namespace Ri
variable(R:Ri π W b)
abbrev c:=R.P.o<|lh _
end Ri
end Ay
end
namespace PH
open Ay
variable{L a δ:O}(S:PH L a δ)
def thr(L δ:R):R:=1/(24*(1+2*b L δ))
def wG{Ω:N->Type*}(w z:Vl Ω):Vl Ω:=λn x=>1+|w n x|+|z n x|
structure Data where
 w:Vl S.g
 z:Vl S.g
 sX:Spd S.s (increment S.s S.first) w
 DY:Spd S.s (increment S.s S.y) z
 Wf:∀n,BJ w n<=b L δ
 Wg:∀n,BJ z n<=b L δ
 e:Ri (Ω:=S.Si) S.s (wG w z)<|thr L δ
include S in
lemma G:0<=b L δ:=(Kh _ 0).t<|S.x 0
include S in
lemma T:0<thr L δ:=by let h:=S.G;unfold thr;bound
lemma Wr:ct S.Data:=by
 let⟨w,H,W⟩:=MF S.s S.x;let⟨z,p,Z⟩:=MF S.s<|λn=>(by apply Ln _<|S.t n;exact EE λf _=>gS _ _:BJ (increment S.s S.y) n<=b L δ);let P (n x):1<=wG w z n x:=(AR<|An _).t<|AR<|An _;let m (n):CO (wG w z) n<=1+2*b L δ:=by unfold CO wG;rw[ED,ED,eK];let q:=W n;let Q:=Z n;unfold BJ at q Q;linarith
 let⟨R⟩:=Un (((show Inv S.s<|λ_ _=>1 from NR.r<|λ_ _=>1).add H.c.a).add p.c.a) P m S.T (by let h:=S.G;unfold thr;grind);use! w,z,H,p,W,Z,R
namespace Data
variable{S}(D:S.Data)
def se(n)(x):=∀i,D.e.m n (x,i)
def mr:Vl S.g:=gh<|el D.e.m
lemma cw:Prf (Sh S.s D.mr) D.e.p:=(D.e.P.cn (lh _) D.e.D).p
lemma Wc:Prf (λj=>BQ (Cj S.s)<|Sh (Cj S.s) D.mr j) D.e.p:=(((D.e.P.i D.e.c).cn (lh _) D.e.D).p).u D.e.c.i
end Data
end PH
open Ay
abbrev Tr(d):=ZMod (2*d+1)×ZMod (2*d+1)
def tl(d:N)(p:Ix):Tr d:=(p.1,p.2)
lemma IA(d)(p q):tl d (p+q)=tl d p+tl d q:=by simp[tl]
lemma tJ(d):qM (tl d) ↑(Bx (0,0) d):=λp P q Q e=>let hp':=BL.1 P;let hq':=BL.1 Q;let a:=ZMod.intCast_eq_intCast_iff_dvd_sub;by grind[r9 ((a p.1 q.1<|2*d+1).1<|cA lg e) zR,r9 ((a p.2 q.2 _).1<|cA k9 e) zR]
lemma QB(d):qB (Tr d)=(2*d+1)^2:=by rw[rd,ZMod.card,sq]
def Ou(d:N->N):Pl<|λn=>Tr<|d n where x _:=sH (1,0);y _:=sH (0,1);c n:=Equiv.ext<|by simp
lemma oU(d:N->N)(p:Ix)(n:N)(x):(Ou d).t p n x=x+tl _ p:=by change(sH _^p.1) ((sH _^p.2) x)=_;ext<;>simp[tl,zsmul_eq_mul]
namespace PH
variable{L a δ:O}(S:PH L a δ)
def d(n:N):N:=(Gh.uT L a+1)*#(S.pH n).c
abbrev c(n):=Tr<|S.d n
def pl:Pl S.c:=Ou _
def k(n:N)(s:S.Si n):S.c n:=tl _<|(S.pH n).m s
def r(n:N):S.c n->S.Si n:=uW<|S.k n
def w(n)(x):=S.k n (S.r n x)=x
lemma kI(n):Ij<|S.k n:=by
 intro x y e;let b:Gh.uT L a*#(S.pH n).c<=S.d n:=by grind[d]
 apply pa<|(S.pH n).Ii x.2 y.2<|tJ _ (bm b<|(S.pH n).IM x.2) (bm b<|(S.pH n).IM y.2) e
lemma M(n)(s):S.r n (S.k n s)=s:=uX (S.kI n) s
lemma H(n)(s):S.w n<|S.k n s:=cA _<|S.M n s
lemma Wm(p:Ix):Uq λn=>∀s t:S.Si n,S.pl.t p n (S.k n s)=S.k n t↔(S.pH n).m s+p=(S.pH n).m t:=by
 refine f1 ((S.S.mono_left UL).ev<|EG<|p.1.natAbs+p.2.natAbs) λn hn=>?_;intro s t;rw[pl,oU,k,k,<-IA];use ?_,cA _;apply tJ _
 ·let hs:=BL.1<|(S.pH n).IM s.2;rw[mem_coe,BL,d,AM,om];simp;omega
 ·let ht:=BL.1<|(S.pH n).IM t.2;rw[mem_coe,BL,d,AM,om];omega
def o(f:Vl S.Si):Vl S.c:=λn x=>if S.w n x then f n<|S.r n x else 0
def J(A:Ai S.Si):Ai S.c:=λn x=>S.w n x/\A n (S.r n x)
def F(n:N):R:=(qB<|S.Si n:R)/qB (S.c n)
lemma K(n):S.F n<=1:=(Di zB).2<|by rw[om];exact_mod_cast qD _<|S.kI n
def i(L a δ:R):R:=δ/(2*(Gh.uT L a+(1:R))+1)^2
lemma p(A)(n):Fq (S.J A n)=S.F n*Fq (A n):=by change CO (gh<|S.J A) n=S.F n*CO (gh A) n;rw[show gh (S.J A)=S.o (gh A) from by funext n x;by_cases h:S.w n x<;>simp[gh,J,o,h,GE],λf n=>(by rw[CO,CO,qC,qC,λf n=>(by rw[<-show ∑x∈jS.image<|S.k n,S.o f n x=∑x,S.o f n x by apply j3 zG;intro x _ X;let H:¬S.w n x:=λh=>X<|mG.2 ⟨S.r n x,j1 _,h⟩;rw[o,In H],j2 (S.kI n).injOn];simp[λf n s=>(by rw[o,ip<|S.H n s,S.M]:S.o f n (S.k n s)=f n s)]:∑x,S.o f n x=∑s,f n s),F];field_simp:CO (S.o f) n=S.F n*CO f n)]
lemma rX(n)(g:S.Si n->R):𝔼 f:S.g n,g f.1=𝔼 s,g s:=by rw[qC,qC,Sy,rd,cf];simp only[sK,jZ,cf,nE,<-Mu];push_cast;ring
def oF(i:F4)(r:Ro S.c):Ro S.g:=λn=>(S.r n<|r n,i)
def A(r:Ro ..):=Uq λn=>S.w n<|r n
def V(r)(p:Ix):=(CM (S.pl.t p) r:Ro S.c)
lemma tY{P}(h:TY P):TY<|λr=>∀p:Ix,P<|S.V r p:=TY.l λp=>h.M<|S.pl.t p
lemma tE{P}(h:TY P):TY<|λr=>∀p:Ix,S.A (S.V r p)->∀i,P<|S.oF i<|S.V r p:=by
 apply S.tY (P:=λr=>S.A r->∀i,P<|S.oF i r);apply(TY.l λi=>(show TY<|λr:Ro S.c=>S.A r->P _ from by
  intro e hε;let⟨A,a,q⟩:=h (e/4) zG;use S.J<|λn s=>A n (s,i),?_,?_
  ·apply f1 a;intro n Q;rw[S.p];apply(mO (fN _)<|S.K n).t;apply(let f:=λx=>GE _;(by rw[<-S.rX,<-rU f];exact by grind[EE,oS,gA,mem_univ i]:𝔼 s:S.Si n,f (s,i)<=4*𝔼 x,f x)).t;change 4*Fq (A n)<=e;linarith
  ·intro r u H;apply q;apply f2 u H;intro n Q hn';tauto)).m;tauto
namespace Data
variable{S}(D:S.Data)
def m:Ai S.c:=S.J D.se
lemma Wa:Uq λn=>i L a δ/4<=Fq (D.m n):=by
 filter_upwards[((To.1 (lh _).m).1 (1/4)
  <|lO zW D.e.d).m λ_ h=>h.le] with n h;rw[λn=>(by rw[m,S.p,CO];exact cA _ (S.rX n<|λs=>GE _).s:Fq (D.m n)=S.F n*CO D.mr n),div_eq_mul_one_div];exact MM (by
  let h:=S.Zn n;rw[i,F,DD zL zL,cD _,QB];push_cast;apply(mulL (Pw zL (show 2*(S.d n:R)+1<=(2*(Gh.uT L a+(1:R))+1)*(S.pH n).n by unfold d Gh.n;grind[Gh.n]) 2) S.P.le).t;rw[mw];exact Ln (lq zQ)
  <|mulR (S.D n)<|sN _) h zF<|by unfold F;positivity
lemma root{P}(h:TY P):∃r:Ro S.c,P r/\S.A r/\Uq λn=>D.se n<|S.r n<|r n:=let⟨r,q,p⟩:=h.e D.m (DV (by let hd:=S.P;unfold i;bound) zF) D.Wa;⟨r,q,p.m λ_ H=>H.1,p.m λ_ H=>H.2⟩
end Data
end PH
section
variable{L a δ:O}{St LB:Type*}
def my(o:R×R)(s:R)(x:R×R):R×R:=((x.1-o.1)/s,(x.2-o.2)/s)
structure Bl(S:PH L a δ)(ra:St->F4->LB) (X:St->R×R)(m:LB->R) where
 scl:N->R
 e:∀n,0<scl n
 A:Lf scl U<|N2 0
 y:N->R×R
 Hz:∀n,|(y n).1|<=1
 Vt:∀n,|(y n).2|<=L
 z:St->N->E2
 i:LB->N->E2
 c:∀s,Uq λn=>z s n∈(S.f n).c
 bE:∀l,Uq λn=>i l n∈(S.pH n).c
 j:∀s t,s≠t->Uq λn=>z s n≠z t n
 Spl:∀l k,l≠k->Uq λn=>i l n≠i k n
 T:∀s r,Uq λn=>DJ (S.f n) r (z s n)=i (ra s r) n
 q:∀s,Lf (λn=>my (y n) (scl n)<|(S.pH n).loc<|z s n) U<|N2<|X s
 SP:∀s r,Lf (λn=>(S.pH n).SP (i (ra s r) n) ((S.pH n).loc<|z s n).1) U<|N2<|m<|ra s r
namespace Bl
variable{S:PH L a δ}{ra:St->F4->LB}{X:St->O×O}{m:LB->O}
section
variable(B:Bl S ra X m)
include B
lemma W(s):Lf (λn=>(((S.pH n).loc<|B.z s n).1-(B.y n).1)/B.scl n) U<|N2 (X s).1:=(B.q s).aG
lemma g(s):Lf (λn=>(((S.pH n).loc<|B.z s n).2-(B.y n).2)/B.scl n) U<|N2 (X s).2:=(B.q s).a1
lemma t(s t){r q}(H:r≠q):a<=|m (ra s r)-m (ra t q)|:=gf ((B.SP s r).bn<|B.SP t q).abs<|f4 (B.c s) (B.c t) (B.T s r) (B.T t q) λn p P h T=>by grind[(S.pH n).Tv _ p _ P _ _ H]
lemma G{s t}{r q}(h:ra s r=ra t q):(X t).2-(X s).2=m (ra s r)*((X t).1-(X s).1):=by
 let u:=λs n=>((S.pH n).loc<|B.z s n).1;let p:=λs n=>((S.pH n).loc<|B.z s n).2;let a:=λn=>(S.pH n).SP (B.i (ra s r) n)<|u s n;let d:=λn=>(u t n-u s n)/B.scl n;let D:=λn=>(p t n-p s n)/B.scl n;let y:Lf D U<|N2<|(X t).2-(X s).2:=by grind[SD,uu,(B.g t).sub<|B.g s]
 let A:Lf a U _:=B.SP ..;apply tu y;apply (A.mul<|show Lf d U<|N2<|(X t).1-(X s).1 by grind[SD,uu,(B.W t).sub<|B.W s]).aw;filter_upwards[B.c s,B.c t,B.T s r,B.T t q] with n v V P Q;grind[((S.pH n).u _ v r).2,((S.pH n).u _ V q).2,(S.pH n).P,Md]
end
def r(B:Bl S ra X m){Site' Label':Type*}(u:Site'↪St)(v:Label'↪LB)(atRole':Site'->F4->Label')(huv:∀s r,ra (u s) r=v (atRole' s r)):Bl S atRole' (X∘u)<|m∘v where
 scl:=B.scl;e:=B.e;A:=B.A;y:=B.y;Hz:=B.Hz;Vt:=B.Vt;z:=B.z∘u;i:=B.i∘v;c s:=B.c<|u s;bE l:=B.bE<|v l;j _ _ h:=B.j _ _<|u.injective.ne h;Spl _ _ h:=B.Spl _ _<|v.injective.ne h;T s r:=by simpa[huv] using B.T (u s) r
 q s:=B.q<|u s;SP s r:=by simpa[huv] using B.SP (u s) r
end Bl
end
lemma sT{α}(f:N->α){K:FS α}(h:Uq λn=>f n∈K):∃a:α,Uq λn=>f n=a:=by induction K using iO with
 |empty=>let⟨_,H⟩:=h.ah;simp at H
 |insert a K _ ih=>
  simp at h;rcases qn.1 h with h|h;·use a
  ·exact ih h
lemma QL{p q}{a b}(P:Lf p U<|N2 a)(Q:Lf q U<|N2 b):Lf (λn=>Ga (p n)<|q n) U<|N2<|Ga a b:=(Q.aG.bn P.aG).abs.add (Q.a1.bn P.a1).abs
lemma PZ(p q z):Ga (p-z) (q-z)=Ga p q:=by simp[Ga]
section
variable{L a δ:O}{S:PH L a δ}
structure RD(S:PH L a δ) where
 root:Ro S.c
 oc:S.A root
namespace RD
variable(B:RD S)
abbrev n:={p:Ix//S.A<|S.V B.root p}
abbrev i:=B.n×F4
def k:B.n:=⟨(0,0),B.oc⟩
instance Qg:ct B.n:=⟨B.k⟩
def Fi(p:B.n):Ro S.Si:=λn=>S.r n<|S.V B.root p n
def f(i:B.i):Ro S.g:=λn=>(B.Fi i.1 n,i.2)
def z(p)(n):=(B.Fi p n:E2)
def raw(p)(n):=(S.pH n).loc<|B.z p n
def HJ(p)(n):=(S.pH n).k<|B.raw p n
def Be(n):=(S.pH n).m<|S.r n<|B.root n
def MH(L a):=sep L a/2
def lK(p)(n):=B.HJ p n-La (MH L a) (B.Be n)
def u(p):=(Ax<|B.lK p:R×R)
lemma mP(S:PH L a δ):0<MH L a:=Hp (S.pH 0).j
lemma zM(p)(n):B.z p n∈(S.f n).c:=(B.Fi p n).2
lemma IY(p):Uq λn=>B.Be n+p.1=(S.pH n).m (B.z p n):=f3 B.oc p.2 (S.Wm p) (λn H h t=>(t ..).1<|by rw[H];exact h.s)
lemma ID{p q}(h:p≠q):Uq λn=>B.z p n≠B.z q n:=by grind[f2,B.IY p,B.IY q]
lemma OD(p:B.n):Uq λn=>Ga (La (MH L a) p) (B.lK p n)<2*MH L a:=f1 (B.IY p) (λn H=>let h:=eE (mP S)<|B.HJ p n;by change Ga (La _<|(S.pH n).m<|B.z p n) _<_ at h;rw[<-H,λh p q=>(by simp[La,MD]:La h (p+q)=La h p+La h q),Ad] at h;rwa[<-PZ ..,au] at h)
lemma Rk(p):Lf (B.lK p) U<|N2<|B.u p:=let c:=La (MH L a) p;let K:=2*MH L a;Lc (uK (a:=(c.1-K,c.2-K)) (b:=(c.1+K,c.2+K))) (f1 (B.OD p) (λn h=>let h1:=c1.1 ((gF ..).t h.le);let h2:=c1.1 ((gS ..).t h.le);⟨⟨zG,zG⟩,⟨zG,zG⟩⟩))
lemma UC(p:B.n):Ga (La (MH L a) p) (B.u p)<=2*MH L a:=Lt (QL Tc<|B.Rk p)
 <|(B.OD p).m λ_ n=>n.le
lemma Ds(p q):Lf (λn=>B.HJ q n-B.HJ p n) U<|N2<|B.u q-B.u p:=by simpa[lK,uu] using(B.Rk q).bn<|B.Rk p
abbrev JS(p q):=by simpa[lK,PZ] using QL (B.Rk p)<|B.Rk q
lemma FU{i j}(h:Uq λn=>B.f i n=B.f j n):i=j:=k7 (by by_contra P;let⟨n,H,p⟩:=((h.m λ_ H=>cA lg H).a4<|B.ID P).ah;exact p<|cA _ H)<|let⟨n,H⟩:=h.ah;cA (λf:S.g n=>f.2) H
lemma Oa(p)(f:Ro S.g){K:R}(h:Uq λn=>Ga (B.HJ p n) ((S.pH n).w<|f n)<=K):∃j:B.i,Uq λn=>B.f j n=f n:=by
 let⟨q,Q⟩:=(show∃q:B.n,Uq λn=>B.Fi q n=(λn=>(f n).1) n from by
  let s:=λn=>(f n).1;let d:=λn=>(S.pH n).m (s n)-(S.pH n).m (B.z p n);let t:=MH L a;let T:=mP S;let D:Uq λn=>d n∈Bx (0,0) ⌈(K+4*t)/t⌉₊:=by
   apply f1 h;intro n H;let P:=S.pH n;let x:=B.HJ p n;let y:=P.k<|P.loc<|s n;let i:=P.m<|B.z p n;let j:=P.m<|s n;let X:Ga (La t i) x<2*t:=eE T x;let Y:Ga (La t j) y<2*t:=eE T y;let e:Ga (La t i) (La t j)<=K+4*t:=by rw[GC] at Y;change Ga x y<=K at H;grind[Gg (La t i) x<|La t j,Gg x y<|La t j]
   let hb:=BL.1<|BO T e;change j-i∈_;rw[BL];simp;grind
  let⟨q,Q⟩:=sT d D;let e:Uq λn=>S.k n (s n)=S.V B.root (p.1+q) n:=by apply f3 Q (B.IY p) B.oc;intro n H hp ho;let e:(S.pH n).m (s n)=B.Be n+(p.1+q):=zG;rw[PH.k,e,IA,PH.V,CM,PH.pl,oU];tauto
  refine⟨⟨p.1+q,(f1 e λn H=>H▸(S.H ..))⟩,?_⟩;apply f1 e;intro n H;change S.r n _=s n;rw[<-H,S.M]);let⟨i,u⟩:=sT (λn=>(f n).2) (.fa λ_=>j1 _);exact⟨(q,i),(Q.a4 u).m λ_ H=>k7 H.1 H.2.s⟩
end RD
end
namespace RD
variable{L a δ:O}{S:PH L a δ}(B:RD S)
def lA(i)(n):=v<|B.f i n
def aE(i j):=Uq λn=>B.lA i n=B.lA j n
def bS:Setoid B.i where r:=B.aE;iseqv:=⟨λ_=>.fa λ_=>rfl,λh=>h.m λ_ n=>n.s,λh H=>(h.a4 H).m λ_ n=>n.1.t n.2⟩
abbrev W:=Quotient B.bS
def r(i:B.i):B.W:=uj B.bS i
def o(s)(r):=(B.r (s,r):B.W)
def p(l:B.W):B.i:=l.out
def rol(l):=(B.p l).2
def Lq(l):=B.lA<|B.p l
def SP(l):=(Hr (B.f<|B.p l) S.SP:R)
lemma cR(l):B.r (B.p l)=l:=um _
lemma si{i j}:B.aE i j↔B.r i=B.r j:=(@uo _ B.bS i j).symm
lemma Lz(i):Uq λn=>B.lA i n=B.Lq (B.r i) n:=B.si.2 (B.cR _).s
lemma lb{l k}(h:l≠k):Uq λn=>B.Lq l n≠B.Lq k n:=qo.2<|λe=>h<|(B.cR l).s.t<|(B.si.1 e).t<|B.cR k
lemma BM(l)(n):B.Lq l n∈(S.pH n).c:=(S.pH n).fl _
lemma Hy(i):Lf (DH (B.f i) S.SP) U<|N2<|B.SP<|B.r i:=let j:=B.p<|B.r i;(S.sB.s<|B.f j).aw<|f1 (B.Lz i)<|λn H=>by change(S.pH n).SP (B.lA j n) _=(S.pH n).SP (B.lA i n) _;rw[H];apply Gh.D
lemma sB(l):|B.SP l|<=L:=S.sB.H _
lemma g{i j}(h:i.2≠j.2):a<=|B.SP (B.r i)-B.SP (B.r j)|:=gf ((B.Hy i).bn<|B.Hy j).abs (.fa λn=>(S.pH n).Tv _ (B.zM _ n) _ (B.zM _ n) _ _ h)
lemma SR{i j}(h:B.r i=B.r j):i.2=j.2:=by by_contra e;let s:=B.g e;rw[h,bf,aZ] at s;exact(S.pH 0).p.neG s
lemma rA(p)(r):B.rol (B.o p r)=r:=B.SR<|B.cR _
lemma Os(p):Ij<|B.o p:=λr s h=>B.SR (i:=(p,r)) (j:=(p,s)) h
def x(l)(p):=∃i:F4,B.o p i=l
lemma iA(p)(i):B.x (B.o p i) p:=⟨i,rfl⟩
lemma ir{l}{p}(h:B.x l p):B.o p (B.rol l)=l:=by obtain⟨i,rfl⟩:=h;rw[B.rA]
lemma iI{l}{p}(h:B.x l p):Uq λn=>(S.pH n).G (B.Lq l n) (B.raw p n).1=(B.raw p n).2:=by obtain⟨i,rfl⟩:=h;apply f1<|B.Lz (p,i);intro n H;change B.lA (p,i) n=B.Lq (B.o p i) n at H;rw[<-H];exact((S.pH n).u _ (B.zM p n) i).2
lemma IC{l k}(Q:l≠k)(T:FS B.n)(t:∀p∈T,B.x l p/\B.x k p):#T<=2:=by
 let h:=(ef T.a6).2 λp P=>(B.iI (t p P).1).a4<|B.iI (t p P).2;let⟨n,H,d,e⟩:=(h.a4 ((B.lb Q).a4 ((show Uq λn=>qM (λp=>B.z p n) ↑T from by
  exact (show Uq λn=>∀p∈(T:cN B.n),∀q∈(T:cN B.n),p≠q->B.z p n≠B.z q n by
   refine(ef T.a6).2 λp _=>(ef T.a6).2 λq _=>?_;by_cases h:p=q;·aesop
   ·grind[B.ID h]).m λ_ H p P q u h=>zG)))).ah;rw[<-j4<|λp P q u v=>let V:=(H p P).1;by change(B.raw p n).1=(B.raw q n).1 at v;rw[v,(H q u).1] at V;exact e P u<|(S.pH n).q (B.zM p n) (B.zM q n)<|k7 v V.s];apply(S.pH n).JR _ (B.BM l n) _ (B.BM k n) d;intro y Y;obtain⟨p,P,rfl⟩:=mG.1 Y;use (S.pH n).H _<|B.zM p n,zG
end RD
section
variable{L a δ:O}{S:PH L a δ}
namespace PH
variable(S)
def vB(f):=Lf (DH f S.l) U (N2<|Hr f S.l)/\Lf (DH (CM (Cj S.s) f) S.l) U (N2<|Hr (CM (Cj S.s) f) S.l)/\Uq λn=>f n∉(S.pH n).T
lemma Ws:TY S.vB:=let h:=TY.f (.fa<|λn=>let e:=ec rfl λx _=>Ao<|gN _ _;e.le.t<|S.t n);h.a ((h.M _).a (TY.r (by
  apply Sq (λ_=>fN _) _<|S.zS.aB<|1/δ;intro n;let P:=S.pH n;let d:=S.P;let H:=S.zs n;rw[Fq,ee,jZ,show(1:R)/δ/(S.pH n).n=1/(δ*(S.pH n).n) by ring,DD (S.j n) zB];rw[(show ∑f:S.g n,GE (f∈P.T)=(#P.T:R) by calc
    _=∑f:S.g n,if f∈P.T then(1:R) else 0:=by
     apply Sc rfl;intro f _;by_cases h:f∈P.T;·rw[gO h,ip h]
     ·rw[Go h,In h]
    _=_:=zF)];let c:(#P.T:R)<=P.n:=Cl.2 P.Qb;linarith[mulR c (MP d H).le,S.q n])))
end PH
namespace RD
variable(B:RD S)
structure RT where
 next:sC B.i
 F:∀i,Uq λn=>B.f (next i) n=S.s n (B.f i n)
 WW:∀i,Uq λn=>B.f i n∉(S.pH n).T
namespace RT
variable{B}(R:B.RT)
lemma x(i)(k:ZZ):∀ᶠ n in U,B.f ((R.next^k) i) n=(S.s n^k) (B.f i n):=by induction k using sb generalizing i with
 |zero=>simp |succ k ih=>apply f2 (ih _)<|R.F i;intro n H h;rw[d5,d5,n1,n1,H,h] |pred k ih=>apply f2 (ih _)<|show∀ᶠ n in U,B.f (R.next⁻¹ i) n=(S.s n)⁻¹ (B.f i n) from f1 (R.F<|R.next⁻¹ i) λn H=>zX;intro n H h;rw[d4,d4,n1,n1,H,h]
lemma w(i):B.r (R.next i)=B.r i:=B.si.1<|f1 (R.F i)<|λn h=>by rw[lA,h];exact(S.pH n).uc _
lemma g(i)(k:ZZ):B.r ((R.next^k) i)=B.r i:=by induction k using sb generalizing i with
 |zero=>simp |succ k ih=>rw[d5,n1,ih,R.w] |pred k ih=>let h:=R.w<|R.next⁻¹ i;rw[<-n1,ic,nW] at h;rw[d4,n1,ih,<-h]
def y(B:RD S)(i):=((B.u i.1).1+B.SP (B.r i)*(B.u i.1).2:O)
lemma s{i j:B.i}(E:B.r i=B.r j)(H:Uq λn=>(S.pH n).r (B.f i n)<(S.pH n).r (B.f j n)):y B i+sep L a<=y B j:=by let J:=gf ((B.Ds i.1 j.1).aG.add<|(B.Hy i).mul (B.Ds i.1 j.1).a1)<|f2 H (B.si.2 E) λn a b=>(S.pH n).WN b<|((S.pH n).oi b).1 a;unfold y;rw[E] at J⊢;simp at J;linarith
lemma b(i):Uq λn=>(S.pH n).r (B.f (R.next i) n)=(S.pH n).r (B.f i n)+1:=f2 (R.F i) (R.WW i)<|λn h H=>by rw[h];exact(S.pH n).Nx H
lemma h(i)(k:N):y B i+k*sep L a<=y B ((R.next^k) i):=by induction k with
 |zero=>simp |succ k ih=>rw[pW,n1,n7];let x:=(R.next^k) i;linarith[s (R.w x).s<|(R.b x).m zG]
include R in
lemma f{i j}(e:B.r i=B.r j) (p:Uq λn=>(S.pH n).r (B.f i n)<=(S.pH n).r (B.f j n)):∃k:N,(R.next^k) i=j:=by
 by_contra! h;let w (k:N):Uq λn=>(S.pH n).r (B.f ((R.next^k) i) n)<(S.pH n).r (B.f j n):=by induction k using Nat.strong_induction_on with |h k ih=>
   refine f3 (show Uq<|λn=>(S.pH n).r (B.f ((R.next^k) i) n)<=(S.pH n).r (B.f j n) from ?_) ((B.si (i:=(R.next^k) i) (j:=j)).2<|by simpa using (R.g i k).t e) (qo.2<|mt B.FU<|h k) ?_;·cases k with
    |zero=>simpa |succ k=>rw[pW,n1];exact f2 (ih k zR) (R.b<|(R.next^k) i) zG
   ·intro n a b c;exact d6 a<|λH=>c<|(S.pH n).oJ b H
 let⟨k,K⟩:=Eg<|(y B j-y B i)/sep L a;rw[DI (S.pH 0).j] at K;linarith[(S.pH 0).j,R.h i k,s (by simpa using (R.g i k).t e)<|w k]
abbrev G{i j}(e):=(by
 let h:Uq λn=>(S.pH n).r _<=(S.pH n).r _\/(S.pH n).r (B.f j n)<=(S.pH n).r (B.f i n):=.fa λ_=>la ..;rcases qn.1 h with h|h
 ·let⟨k,K⟩:=R.f e h;tauto
 ·let⟨k,K⟩:=R.f e.s h;use-(k:ZZ),zB:∃k:ZZ,(R.next^k) i=j)
lemma v{α:Type*}(v:B.i->α)(h:∀i,v (R.next i)=v i){i j}(e:B.r i=B.r j):v i=v j:=by obtain⟨k,rfl⟩:=R.G e;clear e;induction k using sb generalizing i with |zero=>simp |succ k ih=>rw[d5,n1,<-ih,h] |pred k ih=>let H:=h<|R.next⁻¹ i;rw[<-n1,ic,nW] at H;rw[d4,n1,<-ih,<-H]
lemma V(i)(k l)(h:k<=l):y B ((R.next^k) i)+(l-k:ZZ)*sep L a<=y B ((R.next^l) i):=by let d:=(l-k).toNat;let D:=Int.toNat_of_nonneg<|cT.2 h;let H:=R.h ((R.next^k) i) d;rw[show(R.next^d) ((R.next^k) i)=(R.next^l) i by rw[<-zn,<-n1,<-zpow_add,D,ub]] at H;rwa[<-D,sh]
lemma m(i):Ij<|λk:ZZ=>(R.next^k) i:=let L:d8<|λk:ZZ=>y B _:=λk l K=>(d7 _<|MP zL (S.pH 0).j).te<|R.V i k l K.le;λ_ _ he=>L.injective zG
lemma j(i):Ij<|λk:ZZ=>((R.next^k) i).1:=λk l e=>R.m i<|k7 e<|B.SR<|(R.g i k).t (R.g i l).s
lemma D{i j}(e:B.r i=B.r j):|y B j-y B i|<=L*Ga (B.u i.1) (B.u j.1):=by
 unfold y;rw[<-e,db,<-Ml];apply(aA ..).t;rw[Am,Ga,MD];exact Aa (lu (An _)<|(S.pH 0).g)
 <|mulR (B.sB _)<|An _
lemma r(i)(k l):|((l-k:ZZ):O)| *sep L a<=L*Ga (B.u ((R.next^k) i).1) (B.u ((R.next^l) i).1):=by
 apply Ln _<|D<|(R.g i k).t (R.g i l).s;rcases la k l with h|h
 ·rw[Ao (zL:(0:O)<=((l-k:ZZ):O))];grind[R.V i k l h]
 ·rw[abs_of_nonpos (by exact_mod_cast c7.2 h:((l-k:ZZ):O)<=(0:O))];let hh:=R.V i l k h;grind
end RT
end RD
namespace Ay
variable{Ω:N->Type*}[∀n,fT<|Ω n]{π:PE Ω}
def et(π:PE Ω)(v)(r):=Lf (DH r v) U (N2<|Hr r v)/\Lf (λn=>v n (π n<|r n)-v n (r n)) U (N2 0)
lemma Inv.d{v}(h:Inv π v){M}(V:∀n,BJ v n<=M):TY<|et π v:=(TY.f (.fa V)).a<|NR.Ty h
lemma Inv.b{v}(h:Inv π v){M}(V:BD v M):TY<|et π v:=(TY.o V.s).a<|NR.Ty h
lemma gL(P:N->Prop):Lf (λn=>GE<|P n) U<|N2<|GE<|Uq λn=>P n:=by
 by_cases p:Uq λn=>P n
 ·rw[gO p];exact Tc.aw<|p.m λ_ h=>(gO h).s
 ·rw[Go p];exact Tc.aw<|(qo.2 p).m<|by grind[Go]
lemma Gi{p q}(h:GE p=GE q):p↔q:=by grind[GE]
end Ay
namespace PH.Data
variable(D:S.Data)
structure Gdt(r:Ro S.g):Prop where
 wK:S.vB r
 w:et S.s D.w r
 z:et S.s D.z r
 p:et S.s D.e.p r
 lV:et S.s (gh D.e.m) r
 xp:Lg (fW S.s S.first) D.w r
 yp:Lg (fW S.s S.y) D.z r
 cp:Lg (Sh S.s D.mr) D.e.p r
lemma TG:TY D.Gdt:=(S.Ws.a<|(((D.sX.c.d D.Wf).a<|D.DY.c.d D.Wg).a<|(D.e.c.b D.e.D).a<|Inv.b D.e.s<|lh _).a<|(D.sX.u.Ty.a D.DY.u.Ty).a D.cw.Ty).m<|by exact λr⟨h1,⟨⟨h2,h3⟩,h4,h5⟩,⟨h6,h7⟩,h8⟩=>⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
end PH.Data
namespace RD
variable(B:RD S)(D:S.Data)
def va(v)(l):=Hr (B.f<|B.p l) v
def wx(l):=B.va D.w l
def wy(l):=B.va D.z l
def vl(l):=(B.wx D l,B.wy D l)
def rt(l):=B.va D.e.p l
def lV(l):=Uq λn=>D.e.m n<|B.f (B.p l) n
def se(p):=Uq λn=>D.se n<|B.Fi p n
structure GD:Prop where
 y:∀i,D.Gdt<|B.f i
 s:B.se D B.k
lemma GD.r{B:RD S}{D}(h:B.GD D):ct B.RT:=by let h:=λi=>(h.y i).wK;let q (i:B.i):∃j,Uq λn=>B.f j n=S.s n (B.f i n):=B.Oa i.1 _<|((To.1<|(h i).1).2 _<|d9 _).m λ_ H=>H.le;let Q (i:B.i):∃j,Uq λn=>B.f j n=(S.s n)⁻¹ (B.f i n):=B.Oa i.1 _ (K:=Hr _ S.l+1)<|f1 ((To.1<|(h i).2.1).2 _<|d9 _) (λn H=>let j:=(S.s n)⁻¹<|B.f i n;by change Ga _ ((S.pH n).w<|S.s n j)<_ at H;rw[show S.s n j=B.f i n by unfold j;simp,GC] at H;exact H.le);choose s hs' using q;choose t ht' using Q;let p (i):s (t i)=i:=B.FU<|f2 (hs'<|t i) (ht' i) (λn H P=>by simp_all);let T (i):t (s i)=i:=B.FU<|f2 (ht'<|s i) (hs' i) (λn H P=>by simp_all);use! s,t,T,p,hs',λi=>(h i).2.2
abbrev vu{v}(R:B.RT)(h:∀i,et S.s v<|B.f i)(i):=show Hr (B.f i) v=B.va v (_) by let V:=λj=>Hr (B.f j) v;let e (j):V (R.next j)=V j:=c8.1<|LU ((h _).1.bn (h j).1) (h j).2<|f1 (R.F j) (λn H=>by simp[DH,H]);exact R.v V e (B.cR _).s
lemma Vb(l):GE (B.lV D l)=B.va (gh D.e.m) l:=(s4<|gL _).s
namespace GD
variable{B D}(h:B.GD D)
include h
abbrev o(i):=show Lf _ U<|N2<|B.wx D<|_ by let⟨R⟩:=h.r;rw[wx,<-B.vu R (λj=>(h.y j).w) i];exact(h.y i).w.1
abbrev F(i):=show Lf _ U<|N2<|B.wy D<|_ by let⟨R⟩:=h.r;rw[wy,<-B.vu R (λj=>(h.y j).z) i];exact(h.y i).z.1
abbrev K(i):=show Lf _ U<|N2<|B.rt D<|_ by let⟨R⟩:=h.r;rw[rt,<-B.vu R (λj=>(h.y j).p) i];exact(h.y i).p.1
abbrev v(i):=show B.lV D _↔Uq λn=>_ by let⟨R⟩:=h.r;apply Gi;rw[B.Vb,<-B.vu R (λj=>(h.y j).lV) i];exact(gL _).limUnder_eq
lemma c{p}(P:B.se D p)(r):B.lV D<|B.o p r:=(h.v _).2<|P.m λ_ n=>n r
lemma T{l}(H:B.lV D l):PH.thr L δ*(1+|B.wx D l|+|B.wy D l|)<=B.rt D l:=let a:=h.y<|B.p l;lL ((((a.w.1).abs.const_add 1).add (a.z.1).abs).cm _) a.p.1<|H.m λn p=>D.e.w n _ p
abbrev g{l}(H):=(by rw[Li S.T,Mc];exact(h.T H).t<|(LA _).t<|D.e.D.H _:1+|B.wx D l|+|B.wy D l|<=1/PH.thr L δ)
end GD
end RD
end
lemma Ay.Lg.t{Ω:N->Type*}{F:N->Vl Ω}{g}{r}{a:N->R}{c}(h:Lg F g r)(f:∀j,Lf (DH r<|F j) U<|N2<|a j)(G:Lf (DH r g) U<|N2 c):Lf a aT<|N2 c:=by exact nm.2<|λε e=>f1 (h _<|Hp e)<|λj J=>(Lt ((f j).bn G).abs<|J.m λ_ n=>n.le).tl<|Hl e
namespace RD.RT
variable{L a δ:O}{S:PH L a δ}{B:RD S}{D:S.Data}(R:B.RT)
def P(i)(k:ZZ):=(((R.next^k) i).1:B.n)
def t(i)(k):=(B.u<|R.P i k:O×O)
def A(i)(k):=((((R.t i k).1-(B.u i.1).1)/k,((R.t i k).2-(B.u i.1).2)/k):O×O)
def H(D)(i)(k):=(𝔼 j∈jN k,GE (B.se D<|R.P i j):O)
def n(D)(i)(k):=(𝔼 j∈jN k,GE (B.se D<|R.P i<|-(j:ZZ)-1):O)
lemma z(i):R.P i 0=i.1:=by simp[P]
lemma p(i)(k):B.o (R.P i k) i.2=B.r i:=by let e:=R.g i k;unfold P o;grind[SR,Prod.mk.eta]
lemma W(i)(k):Lf (λn=>(fW S.s S.first k n<|B.f i n,fW S.s S.y k n<|B.f i n)) U<|N2<|R.A i k:=let d:=B.Ds i.1<|R.P i k;((d.aG.div_const (k:O)).a3<|d.a1.div_const (k:O)).aw<|f1 (R.x i k)<|λn h=>by rw[zn<|S.s n] at h;simp only[fW,<-h];rfl
lemma i(i)(k):Lf (λn=>(bK S.s S.first k n<|B.f i n,bK S.s S.y k n<|B.f i n)) U<|N2<|R.A i<|-(k:ZZ):=by let d:=B.Ds (R.P i<|-(k:ZZ)) i.1;unfold A t;rw[Int.cast_neg,sh,div_neg,div_neg,<-en,<-en,ek,ek];exact ((d.aG.div_const (k:O)).a3<|d.a1.div_const (k:O)).aw<|f1 (R.x i<|-(k:ZZ))<|λn h=>by rw[zpow_neg<|S.s n,zn _,<-cQ _] at h;simp only[bK,<-h];rfl
lemma k(D)(i)(k):Lf (λn=>D.mr n<|S.s n^k<|B.f i n) U<|N2<|GE<|B.se D<|R.P i k:=by apply(gL<|λn=>D.se n _).aw;filter_upwards[R.x i k] with n h;rw[<-h];rfl
lemma d(D)(i)(k):Lf (DH (B.f i)<|Sh S.s D.mr k) U<|N2<|R.H D i k:=by apply ta;intro j;simpa using R.k D i j
abbrev l(h:B.GD D)(i):=show Lf (λk:N=>R.A i k) aT<|N2<|B.vl D<|_ from((h.y i).xp.t (λj=>(R.W i j).aG)<|h.o i).a3<|(h.y i).yp.t (λj=>(R.W i j).a1)<|h.F i
include R in
lemma u(h:B.GD D)(l):sep L a<=B.wx D l+B.SP l*B.wy D l:=by let i:=B.p l;let m:=R.l h i;let e:B.r i=l:=B.cR _;rw[e] at m;apply gf<|m.aG.add<|m.a1.cm<|B.SP l;apply f1<|eG 0;intro k hk;rw[<-e];exact(by let H:=R.h i k;let c:=R.g i k;rw[zn] at c;unfold y at H;rw[c] at H;unfold A t P;simp[<-Md,<-eo];rw[Li (zB:0<(k:O))];grind)
end RD.RT
namespace Ay
abbrev Ts(Ω):=N->N->Ai Ω
variable{Ω:N->Type*}[∀n,fT<|Ω n]
def Fu(T:Ts Ω)(j m k:N):Ai Ω:=λn x=>∃a:N,m<=a/\a<=k/\¬T j a n x
def Vd(T:Ts Ω):Prop:=∀j:N,∀d:R,0<d->∃m:N,∀k:N,Uq λn=>Fq (Fu T j m k n)<=d
structure SH(T:Ts Ω) where
 s:N->N
 S:N->N
 G:Lf S U aT
 r:∀j,Uq λn=>Fq (Fu T j (s j) (S n) n)<=dY j^2
lemma Prf.V{F}{g:Vl Ω}(h:Prf F g):Vd<|λj k n x=>|F k n x-g n x|<=dY j:=λj D d=>by unfold Fu;simpa using h _ (dP j) D d
lemma Vd.a{A B:Ts Ω}(h:Vd A)(Q:Vd B):Vd<|λj k n x=>A j k n x/\B j k n x:=by
 intro j δ d;let⟨a,p⟩:=h j _<|Hp d;let⟨b,P⟩:=Q j _<|Hp d;use uP a b;intro k;apply f2 (p k)<|P k;intro n q H;apply Ln _ ((fO ..).t<|(Aa q H).t zb);apply fq;intro x⟨l,hl,hl',hx⟩;rcases not_and_or.1 hx with hx|hx;·exact .inl ⟨l,zA,hl',hx⟩
 ·exact .inr ⟨l,zA,hl',hx⟩
lemma Vd.S{T:Ts Ω}(h:Vd T):ct<|SH T:=by choose m hm using λj=>h j _<|pow_pos (dP j) 2;let p:=λk n=>∀j≤k,Fq (Fu T j (m j) k n)<=dY j^2;let P (k):Uq λn=>p k n:=(ef<|fI k).2 zB;let⟨q,H,v⟩:=sw p P;use m,q,H,?_;intro j;grind[f2 v<|H.ev<|EG j]
lemma dO(j):dY j<=1:=pow_le_one₀ zF zW
end Ay
section
variable{L a δ:O}{S:PH L a δ}
namespace PH.Data
variable(D:S.Data)
def t:Ts S.g:=λj k n f=>(|fW S.s S.first k n f-D.w n f|<=dY j/\|bK S.s S.first k n f-D.w n f|<=dY j)/\(|fW S.s S.y k n f-D.z n f|<=dY j/\|bK S.s S.y k n f-D.z n f|<=dY j)/\|Sh S.s D.mr k n f-D.e.p n f|<=dY j/\|BQ (Cj S.s) (Sh (Cj S.s) D.mr k) n f-D.e.p n f|<=dY j
lemma Wh:Vd D.t:=(D.sX.u.V.a D.sX.m.V).a<|(D.DY.u.V.a D.DY.m.V).a<|D.cw.V.a D.Wc.V
variable{D}(G:SH D.t)
def bF(j:N):Ai S.g:=λn=>Fu D.t j (G.s j) (G.S n) n
def BS(j:N):Ai S.Si:=λn s=>∃i,bF G j n (s,i)
def BC(j:N):Ai S.c:=S.J<|BS G j
lemma Nj(j):Uq λn=>Fq (BC G j n)<=4*dY j^2:=by
 apply f1<|G.r j;intro n H;rw[BC,S.p];apply(mO (fN _)<|S.K n).t;apply Ln _<|mulL H zF;let f:=λx=>GE<|bF G j n x;change Fq _<=4*𝔼 x,f x;rw[<-rU f,Fq,<-S.rX];apply EE;intro x _;let F (i:F4)(_:i∈jS):0<=f (x.1,i):=gA _;by_cases h:BS G j n x.1
 ·rw[gO h];let⟨i,p⟩:=h;exact(gO p).ge.t<|oS F<|j1 i
 ·grind[Go h,sum_nonneg F]
end PH.Data
namespace Ay
variable{Ω:N->Type*}[∀n,fT<|Ω n][∀n,ct<|Ω n]
def os(T:Pl Ω)(r)(A:Ai Ω)(p:Ix):=Uq λn=>A n<|CM (T.t p) r n
omit[∀n,fT<|Ω n][∀n,ct<|Ω n] in
abbrev Kq(T:Pl Ω)(r)(A):=(by funext p;exact(gL<|λn=>A n _).limUnder_eq:T.fld r (gh A)=λp=>GE<|os T r A p)
def Eu(T)(r:Ro Ω)(A):=∃c:R,Hm (λp=>GE<|os T r A p) c/\∀p:Ix,os T r A p->0<c
lemma LF(T:Pl Ω)(A):TY<|λr=>Eu T r A:=let⟨g,G⟩:=Pc T<|lh A;(G.p<|λ_ _=>gA _).m<|by intro r⟨hr,hr'⟩;rw[Kq] at hr hr';exact⟨_,hr,λp P=>hr' p<|d1.b1 (gO P).s⟩
lemma Kr(T)(A:N->Ai Ω){C}(hC:0<=C)(h:∀j,Uq λn=>Fq (A j n)<=C*dY j^2):TY<|λr=>∀ᶠ j in aT,∃c:R,|c|<=dY j/\Hm (λp=>GE<|os T r (A j) p) c:=by
 choose g hg using λj=>Pc T<|lh<|A j;let E:=λj n (x:Ω n)=>dY j< |g j n x|;let e (j):Uq λn=>Fq (E j n)<=(C+1)*dY j:=let J:=dP j;f2 (h j) ((hg j).B<|pow_pos J 2) (λn P H=>let m:BJ (gh<|A j) n=Fq (A j n):=ec rfl λ_ _=>Ao<|gA _;by rw[m] at H;apply(fm J zF<|λ_ X=>X.le).t;rw[Di J];change BJ (g j) n<=_;grind);apply((TY.T zb e).a<|TY.t<|λj=>(hg j).H).m;intro r⟨hr,hh⟩;apply f1 hr;intro j J;refine⟨Hr r<|g j,?_,?_⟩;·exact Lt ((hg j).o.s r).abs<|J.m λ_ P=>lN P
 ·rw[<-Kq];exact hh j
end Ay
namespace RD
open PH.Data
variable(B:RD S){D:S.Data}(G:SH D.t)
def H(j)(p):=os S.pl B.root (BC G j) p
structure AU(R:B.RT)(i:B.i)(j k:N):Prop where
 y:|(R.A i k).1-B.wx D (B.r i)|<=dY j
 s:|(R.A i<|-(k:ZZ)).1-B.wx D (B.r i)|<=dY j
 c:|(R.A i k).2-B.wy D (B.r i)|<=dY j
 q:|(R.A i<|-(k:ZZ)).2-B.wy D (B.r i)|<=dY j
 J:|R.H D i k-B.rt D (B.r i)|<=dY j
 F:|R.n D i k-B.rt D (B.r i)|<=dY j
lemma Ae(h:B.GD D)(R:B.RT){i}{j k}(H:¬B.H G j i.1.1)(p:G.s j<=k):B.AU (D:=D) R i j k:=by
 let t:=f3 (qo.2 H) i.1.2 (G.G.ev<|EG k) λn H o K=>by by_contra t;exact H ⟨o,i.2,k,p,K,t⟩
 let u:=R.W i k;let v:=R.i i k;exact⟨Lt (u.aG.bn<|h.o i).abs<|t.m λ_ e=>e.1.1,Lt (v.aG.bn<|h.o i).abs<|t.m λ_ e=>e.1.2,Lt (u.a1.bn<|h.F i).abs<|t.m λ_ e=>e.2.1.1,Lt (v.a1.bn<|h.F i).abs<|t.m λ_ e=>e.2.1.2,Lt ((R.d D i k).bn<|h.K i).abs
  <|t.m λ_ e=>e.2.2.1,Lt ((show Lf _ U<|N2<|R.n D i k from by change Lf (λn=>𝔼 j∈jN k,D.mr n ((S.s n)⁻¹^j<|(S.s n)⁻¹<|B.f i n)) ..;apply ta;intro j;simpa[d4,zpow_neg,zn,cQ,n1] using R.k D i<|-(j:ZZ)-1).bn<|h.K i).abs<|t.m λ_ e=>e.2.2.2⟩
end RD
abbrev JO:=F4->b9 3->R
abbrev QA:=F4->b9 3->QQ
variable{D:S.Data}
namespace PH.Data
variable(D)
def j(n:N)(s:S.Si n):JO:=λi=>![S.SP n (s,i),D.w n (s,i),D.z n (s,i)]
variable{D}(G:SH D.t)
def V(q:QA)(k j:N):Ai S.c:=S.J<|λn s=>D.se n s/\¬BS G j n s/\∀i c,|D.j n s i c-(q i c:R)|<dY k
end PH.Data
namespace RD
open PH.Data
variable(B:RD S)
def Ej(D:S.Data)(p:B.n):JO:=λi=>![B.SP<|B.o p i,B.wx D<|B.o p i,B.wy D<|B.o p i]
lemma GD.G{B:RD S}(h:B.GD D)(p)(i)(c):Lf (λn=>D.j n (B.Fi p n) i c) U<|N2<|B.Ej D p i c:=by
 fin_cases c;·exact B.Hy (p,i)
 ·exact h.o (p,i)
 ·exact h.F (p,i)
lemma ov{A}{p}(h:os S.pl B.root (S.J A) p):∃q:B.n,q.1=p/\Uq λn=>A n<|B.Fi q n:=⟨⟨p,h.m λ_ H=>H.1⟩,rfl,h.m λ_ H=>H.2⟩
lemma oA(A)(p:B.n):os S.pl B.root (S.J A) p↔Uq λn=>A n<|B.Fi p n:=⟨λh=>h.m λ_ H=>H.2,λh=>(p.2.a4 h).m λ_ H=>H⟩
variable(G:SH D.t)
lemma Oq(p:B.n)(j):¬B.H G j p↔Uq λn=>¬BS G j n (B.Fi p n):=by simp[H,BC,B.oA]
structure RH:Prop where
 y:B.GD D
 ks:Eu S.pl B.root D.m
 F:∀q k j,Eu S.pl B.root<|V G q k j
 T:∀p:Ix,∀ᶠ j in aT,¬B.H G j p
 sparse:∀ᶠ j in aT,∃c:R,|c|<=dY j/\Hm (λp=>GE<|B.H G j p) c
def JT(D)(p q)(ε):=∀i c,|B.Ej D p i c-B.Ej D q i c|<ε
abbrev Tx(v:JO)(k):=show∃q:QA,∀i c,|_|<dY k by let h (i c):∃q:QQ,|v i c-(q:R)|<dY k:=xS<|exists_rat_btwn<|lt_add_of_pos_right (v i c)<|dP k;choose q Q using h;use q,Q
namespace RH
variable{B G}(h:B.RH G)
include h
lemma d:∃c:R,0<c/\Hm (λp=>GE<|os S.pl B.root D.m p) c:=let⟨c,H,C⟩:=h.ks;⟨c,C _<|(B.oA D.se _).2 h.y.s,H⟩
lemma s{p}(P:B.se D p){ε}(e:0<ε):∀ᶠ j in aT,∃E:Ix->Prop,∃c:R,0<c/\Hm (λx=>GE<|E x) c/\∀x,E x->∃q:B.n,q.1=x/\B.se D q/\¬B.H G j x/\B.JT D q p ε:=by
 let⟨k,hk⟩:=((To.1 dZ).2 _<|Hp e).ah;let⟨q,Q⟩:=Tx (B.Ej D p) k;apply f1<|h.T p;intro j J;let⟨c,u,C⟩:=h.F q k j;refine⟨_,c,C p<|by rw[V,B.oA];exact P.a4<|((B.Oq G p j).1 J).a4<|Ea.2 λi=>Ea.2 λc=>(To.1 ((h.y.G p i c).sc _).abs).2 _<|Q i c,u,?_⟩;intro x X;let⟨r,H,m,b,ha⟩:∃r:B.n,r.1=x/\B.se D r/\¬B.H G j x/\∀i c,|B.Ej D r i c-(q i c:R)|<=dY k:=by
  obtain⟨r,rfl,H⟩:=B.ov X;refine⟨r,rfl,H.m<|λ_ n=>n.1,(B.Oq G r j).2 ?_,?_⟩;·exact H.m λ_ n=>n.2.1
  ·exact λi c=>Lt ((h.y.G r i c).sc _).abs<|H.m zG
 use r,H,m,b;intro i s;grind
end RH
end RD
def h(n:N):FS ZZ:=(jN n).image<|λi:N=>(i:ZZ)
def FC(i j:N):FS Ix:=h i×ˢ h j
def vs(A)(i j):=(FC i j).filter A
lemma MV{A}{p}{i j}:p∈vs A i j↔p∈FC i j/\A p:=mf
lemma MI{x}{n}:x∈h n↔0<=x/\x<n:=by
 rw[h,mG];constructor;·grind
 ·exact λhx=>⟨x.toNat,zG,zR⟩
lemma me{p}{i j}:p∈FC i j↔(0<=p.1/\p.1< i)/\0<=p.2/\p.2<j:=by simp[FC,MI]
lemma Rb(n):FC n n⊆Bx (0,0) n:=by grind[me,BL]
lemma gs{α:Type*}(A)(X:FS α):∑x∈X,GE (A x)=(#(X.filter A):R):=by simp[GE]
end
lemma NU(f:Ix->R)(i j):∑x∈FC i j,f x=∑b∈jN j,∑a∈jN i,f (a,b):=by simp[FC,sum_product_right,λ(f:ZZ->R) i=>(by simp[h]:∑x∈h i,f x=∑j∈range i,f j)]
lemma RM.v{A}{c}(h:RM (λp=>GE<|A p) c){ε}(e:0<ε):∀ᶠ n:N in aT,(c-ε)*(n:R)^2<=#(vs A n n)/\(#(vs A n n):R)<=(c+ε)*(n:R)^2:=let⟨m,M⟩:=h tX tX ε e;f2 (EG m) (eG 0)<|λn P H=>by rw[show(#(vs A n n):R)=Rg (λx=>GE<|A x) tX tX n n*(n:R)^2 from by rw[vs,<-gs,show∑x∈FC n n,(λx=>GE<|A x) x=Rg (λx=>GE<|A x) tX tX n n*n*n by rw[NU];simp[Rg,sn,ee,Cd,<-j5];field_simp];ring];let⟨h1,h2⟩:=dy.1<|M n P n P;bound
abbrev Τ:=N×N×Ix
def RB{I X Y:Type*}(V:cC I)(E:I->b6 X)(f:I->X->Y)(w:I->R)(W:∀ᶠ i in V,0<w i):cC Y where
 sets:={s|∀ε:R,0<ε->∀ᶠ i in V,(#((E i).filter λq=>f i q∉s):R)<ε*w i}
 univ_sets:=λε e=>f1 W λi h=>by simp_all
 sets_of_superset:=by intro s t H p ε e;apply f1<|H ε e;intro i r;apply LL _ r;exact Cl.2<|CL<|j8 _ λ_ _ h=>λS=>h<|p S
 inter_sets:=by
  intro s t H h ε e;apply f2 (H _<|Hp e)<|h _<|Hp e;intro i a b;refine LL (b:=((#((E i).filter λq=>f i q∉s)+#((E i).filter λq=>f i q∉t):N):R)) ?_ ?_
  ·apply Cl.2;refine Ln (CL ?_) (j7 ..);intro q Q;simp[mf,j6] at Q⊢;tauto
  rw[CA];linarith
def Ty(K:N):cC Τ:=RB ((aT:cC N).curry U) (λi=>Bx 0<|K*i.2) (λi q=>(i.1,i.2,q)) (λi=>(i.2:R)^2)<|o3.2 (.of_forall λ_=>f1 ((eG 0).fm UL) λn h=>zL)
lemma Et{K}{P:Τ->Prop}:(∀ᶠ x in Ty K,P x)↔∀ε:O,0<ε->∀ᶠ T:N in aT,Uq λR=>(#((Bx 0<|K*R).filter<|λq=>¬P (T,R,q)):O)<ε*(R:O)^2:=Iff.rfl
lemma tG(K):Lf (λx:Τ=>x.2.1) (Ty K) U:=by refine o4.2 λs S=>Et.2 λε hε=>?_;refine .fa λ_=>?_;filter_upwards[S,(eG 0).fm UL] with R hr hR;simp_all
lemma TL(K):Lf (λx:Τ=>x.1) (Ty K) aT:=by refine o4.2 λs S=>Et.2 λε hε=>?_;filter_upwards[S] with T ht;simp_all[f1<|(eG 0).fm UL]
lemma yP(K):∀ᶠ x in Ty K,x.2.2∈Bx 0 (K*x.2.1):=Et.2 λε hε=>.fa λT=>f1 ((eG 0).fm UL)<|λR hR=>by simp_all
def l1(p:R×R):R:=|p.1|+|p.2|
def AH(p q:R×R):R:=p.1*q.1+p.2*q.2
def Az(p q:R×R):R:=p.1*q.2-p.2*q.1
lemma DS(p):0<=l1 p:=aN (An _)<|An _
lemma Ho(p q):l1 (q-p)=Ga p q:=rfl
lemma HC(p):|p.1|<=l1 p:=AR<|An _
lemma IB(p):|p.2|<=l1 p:=aD<|An _
lemma DP(r)(p):l1 (r•p)=|r| *l1 p:=by simp[l1,lj,sQ,Am,MD]
lemma Cu(p q):l1 (p+q)<=l1 p+l1 q:=by simp[l1];grind
lemma DB(p q):|AH p q|<=l1 p*l1 q:=by apply(aA ..).t;rw[Am,Am,l1,AM];grind[Aa,mulL,HC _,An _,IB _]
namespace RD.RT
variable{L a δ:O}{S:PH L a δ}{B:RD S}{D:S.Data}(R:B.RT)
def pd(L δ):=1/PH.thr L δ
lemma sP(S:PH L a δ):0<pd L δ:=DV zo S.T
lemma KS(h:B.GD D){p}(P:B.se D p)(i):l1 (B.vl D<|B.o p i)<=pd L δ:=by let hh:=h.g<|h.c P i;grind[vl,l1,pd]
def AI(D)(p)(i j):=Az (B.vl D<|B.o p i) (B.vl D<|B.o p j)=0
end RD.RT
def iR(p:Ix):R×R:=((p.1:R),(p.2:R))
lemma KY(p q):iR (p+q)=iR p+iR q:=by simp[iR]
lemma iS(p q):iR (p-q)=iR p-iR q:=by simp[iR]
namespace RD
variable{L a δ:O}{S:PH L a δ}(B:RD S)(D:S.Data)
def BZ(f:B.n->R)(p:Ix):R:=if h:S.A _ then f ⟨p,h⟩ else 0
@[simp] lemma ND(f)(p):B.BZ f p.1=f p:=by rw[BZ,Dp p.2]
structure Ph where
 y:B.GD D
 A:(R×R)≃L[R]R×R
 X:B.n->R×R
 s:B.W->R
 w:Bl S B.o X B.SP
 JU:∀p r,(X p).2=B.SP (B.o p r)*(X p).1+s (B.o p r)
 c:Ix->R×R
 scl:Ix->N->R
abbrev d(d):=B.W->b9 d->R
abbrev CW(d):=(b9 d->R)×R×R
namespace Ph
variable{B D}(P:B.Ph D)
def t(l):=(P.A<|(MH L a)⁻¹•B.vl D l:R×R)
def d(l):=((P.t l).1:R)
def o(q)(T:N)(p):=((T:R)⁻¹•P.A (iR<|p-q):R×R)
def g(q)(T)(p):=((P.scl q T)⁻¹•(P.X p-P.c q):R×R)
def k(q)(T)(l):=((P.s l+B.SP l*(P.c q).1-(P.c q).2)/P.scl q T:R)
structure AU(q:Ix)(T K:N)(ε:R):Prop where
 e:0<P.scl q T
 m:∀p:B.n,p.1∈Bx q (K*T)\/l1 (P.g q T p)<=K->l1 (P.g q T p-P.o q T p.1)<=ε
structure Ge:Prop where
 e:P.c (0,0)=(0,0)
 q:∀l,0<P.d l
 m:∀l,P.t l=(P.d l,B.SP l*P.d l)
 we:∃c:R,0<c/\∀l,c<=P.d l
 J:∃C:R,0<C/\∀l,B.lV D l->P.d l<=C
 Ae:∀K:N,∀ε:R,0<ε->∀ᶠ T in aT,P.AU (0,0) T K ε
variable{d:N}(v:B.d d)
def f(l:B.W):CW d:=(v l,B.SP l,P.d l)
def V(r)(f:CW d->R):=(B.BZ<|λp=>if B.lV D<|B.o p r then f<|P.f v<|B.o p r else 0:Ix->R)
def F(f:(F4->CW d)->R):Ix->R:=B.BZ<|λp=>if B.se D p then f<|P.f v∘B.o p else 0
structure Gen:Prop where
 m:∃C:R,0<C/\∀l,∀j,|v l j|<=C
 e:∀r:F4,∀f:CW d->R,CT f->∃c:R,Hm (P.V v r f) c/\((∀x,0<=f x)->∀l,B.rol l=r->B.lV D l->0<f (P.f v l)->0<c)
 ks:∀f:(F4->CW d)->R,CT f->∃c:R,Hm (P.F v f) c/\((∀x,0<=f x)->∀p,B.se D p->0<f (P.f v∘B.o p)->0<c)
end Ph
end RD
end FR
end FL
section
open MeasureTheory
namespace FL.FR
namespace Sw
open Ay
abbrev Pt:=R×R
def DG(n:N):=Icc (-(n:ZZ)) n
def OF{E}[Norm E](f:E->R)(K):=∀x,K<=‖x‖->f x=0
lemma iN:Lf (λn:N=>(n:R)⁻¹) aT<|N2 0:=tendsto_inv_atTop_zero.cp NL
variable{ι:Type*}
section
variable{F:cC ι}
section
variable{f g:ι->O}{a:O}
lemma Ci(G:Lf g F<|N2 a)(C)(h:∀ε:R,0<ε->∀ᶠ i in F,|f i-g i|<=C*ε):Lf f F<|N2 a:=nm.2<|λε e=>let t:=ε/2/(|C|+1);let T:0<t:=zL;f2 (h t T) (nm.1 G _<|Hp e) λi hi H=>by rw[Dq];rw[Dq] at H;let he:(|C|+1)*t=ε/2:=zG;grind[mulR (LA C) T.le]
abbrev Vq(C)(h:∀ε:R,0<ε->∀ᶠ i in F,|f i-a|<=C*ε):=Ci Tc C h
abbrev tZ(C)(h):=(Vq C<|by simpa using h:Lf f F<|N2 0)
def Cp(K:N):=(2*K+1:R)^2
lemma aP(K):0<Cp K:=by unfold Cp;bound
lemma bX(K){R}(r:0<R)(q):(#(Bx q<|K*R):O)<=Cp K*(R:O)^2:=by rw[Cx,Cp,<-mw];push_cast;apply Pw zB;grind[show(1:O)<=R by exact xF r]
end
lemma gu(n)(u v)(f:Ix->R):∑p∈FC n n,f (sn u p.1.toNat,sn v p.2.toNat)=Rg f u v n n*n*n:=by
 rw[NU];by_cases h:n=0;·simp[h]
 simp[Rg,ee,Cd,<-j5];field_simp
def qd(n)(z:dJ×dJ):=(FC n n).image<|λp=>(sn z.1 p.1.toNat,sn z.2 p.2.toNat)
lemma gV(n):Bx 0 n⊆jS.biUnion (qd<|n+1):=by
 intro p P;let a (i:ZZ)(hi:0-(n:ZZ)<=i/\i<=0+(n:ZZ)):∃s:dJ,0<=(i.natAbs:ZZ)/\(i.natAbs:ZZ)<↑(n+1:N)/\sn s i.natAbs=i:=by simp_all[sn];grind
 rw[BL] at P;let⟨u,hx,hx',hi⟩:=a p.1 P.1;let⟨v,hy,hy',hj⟩:=a p.2 P.2;exact j9.2 ⟨(u,v),j1 _,mG.2 ⟨((p.1.natAbs:ZZ),(p.2.natAbs:ZZ)),me.2 zG,zG⟩⟩
abbrev QS(n)(z)(f:Ix->R):=show∑p∈qd n z,f p=_*n*n by
 rw[qd,j2];·exact gu ..
 intro p P q Q e;simp[me] at P Q;grind[sn]
end
lemma uM{α β}[er α](S:FS α)(T:FS β)(g:β->FS α)(f:α->R)(F:∀i,0<=f i)(s:S⊆T.biUnion g):∑i∈S,f i<=∑j∈T,∑i∈g j,f i:=by
 apply Ln (b:=∑i∈S,∑j∈T,if i∈g j then f i else 0);·exact su<|λi H=>let⟨j,J,h⟩:=j9.1<|s H;Ln (b:=if i∈g j then f i else 0) (by rw[ip h])<|by grind[oS]
 simp_all[ka,su,Sl]
abbrev eU{f:Ix->O}(F){c ε}(H:RM f c)(hc:|c|<=ε)(e)(K):=(by let h (z:dJ×dJ):∀ᶠ R:N in aT,∑p∈qd ((K+1)*R) z,f p<=2*ε*((K+1:O)*R)^2:=let⟨m,M⟩:=H z.1 z.2 ε e;f1 (EG m) (λR Q=>let r:m<=(K+1)*R:=zG;let ht:=(dy.1<|M _ r _ r).2;by rw[QS,cM,CA,n8,mA,<-sq];exact mulR zG<|sN _);apply f2 (Ea.2 h)<|eG 0;intro R u Q;let hb:K*R+1<=(K+1)*R:=zG;apply(uM _ _ _ _ F<|show Bx 0 (K*R)⊆jS.biUnion (qd<|(K+1)*R) by intro p P;let⟨z,Z,P⟩:=j9.1<|gV _ P;obtain⟨q,U,rfl⟩:=mG.1 P;rw[me] at U;exact j9.2 ⟨z,Z,mG.2 ⟨q,me.2 zR,rfl⟩⟩).t;apply(su<|λz _=>u z).t;simp;grind:∀ᶠ R:N in aT,∑p∈Bx 0<|K*R,f p<=8*(K+1:O)^2*ε*(R:O)^2)
def Au(J)(f:N->N->Ix->O):=∀ε:O,0<ε->∀ᶠ T:N in aT,Uq λR=>∑q∈Bx 0<|J*R,|f T R q|<=ε*(R:O)^2
lemma Au.t{J}{f}(h:Au J f):Lf (λx:Τ=>f x.1 x.2.1 x.2.2) (Ty J)<|N2 0:=by
 apply nm.2;intro p H;refine Et.2 λe hε=>?_;apply f1<|h (p*e/2) zB;intro T t;apply f2 t<|(eG 0).fm UL;intro R r hR;apply ew _ H.le;rw[<-nsmul_eq_mul',<-sK];refine LL ?_<|r.tl ?_
 ·refine Ln (su (g:=λq=>|f T R q|) ?_) ?_;·simp
  exact Sl (fb ..) zF
 ·rw[<-mA];bound
def TH(g:N->Ix->R):Prop:=(∀ᶠ j in aT,∀p,0<=g j p)/\∀ᶠ j in aT,∃d:R,|d|<=dY j/\RM (g j) d
variable{F:cC ι}
section
variable{q:ι->Ix}{R:ι->N}
def aM(q)(R K)(u:Ix->O):=((∑p∈Bx q<|K*R,u p)/(R:O)^2:O)
structure Sca(F:cC ι)(q:ι->Ix)(R:ι->N):Prop where
 G:Lf R F aT
 t:∀g,TH g->∀b:N->N,∃j:N->N,Lf j aT aT/\Lf (λn=>(b<|j n:O)/n) aT (N2 0)/\∀K,Lf (λi=>aM (q i) (R i) K<|g<|j<|R i) F<|N2 0
lemma Ku{P:N->N->Prop}(p:∀ᶠ j in aT,∀ᶠ n in aT,P j n):∃j:N->N,Lf j aT aT/\∀ᶠ n in aT,P (j n) n:=by
 let⟨m,M⟩:=o1.1 p;use λn=>n5 (λk=>P k n) n,o0.2 ?_,?_;·exact λl=>f2 (M _ (lX ..)) (EG _) λn H h=>(Lx ..).t<|n9 h H
 exact f2 (M m LR) (EG m) λn H h=>n4 (P:=λk=>P k n) h H
lemma Kv(b:N->N)(j)(J:Lf j aT aT)(h:∀ᶠ n:N in aT,(b<|j n:O)/n<=dY (j n)):Lf (λn=>(b<|j n:O)/n) aT<|N2 0:=Sz (.fa λ_=>zB) h<|dZ.cp J
lemma Kt(b:N->N)(j):∀ᶠ n:N in aT,(b j:O)/n<=dY j:=by let h:=iN.cm (b j:O);rw[rx] at h;grind[f1<|h.ev<|gx<|dP j]
lemma KI:Sca aT (λ_:N=>0) id:=by use o2;exact λg h b=>let U (j n:N):=(b j:O)/n<=dY j/\∀K≤j,|aM 0 n K<|g j|<=8*(K+1:O)^2*dY j;let P:∀ᶠ j in aT,∀ᶠ n in aT,U j n:=f2 h.1 h.2<|λj J P=>let⟨d,D,m⟩:=P;(Kt b j).and<|(ef<|fI j).2<|λK _=>f2 (eG 0) (eU J m D (dP j) K) (λn q u=>let a:0<=aM 0 n K (g j):=dn (sum_nonneg λp _=>J p)<|sN _;by rw[Ao a];exact(Di (zB:0<(n:O)^2)).2 u);let⟨Q,H,G⟩:=Ku P;⟨Q,H,Kv b Q H<|G.m λ_ h=>h.1,λK=>tZ (8*(K+1:O)^2) λε e=>f3 G (H.ev<|EG K) (H.ev<|dZ.ev<|gx e) λn q k he=>(q.2 _ k).t zB⟩
lemma Mz(J){g}(h:TH g)(j)(H:Lf j aT aT):Au J<|λT _ p=>g (j T) p:=by intro ε e;let t:=(dZ.cp H).cm<|8*(J+1:O)^2;rw[rx] at t;exact f3 (H.ev h.1) (H.ev h.2) (t.ev<|gx e) λT n P E=>let⟨d,D,m⟩:=P;f1 ((eU n m D (dP<|j T) J).fm UL)<|λR r=>xS<|r.t<|mulR (lF E)<|sN _
end
def Px(q:Ix)(R:N)(p:Ix):Pt:=(R:O)⁻¹•iR (p-q)
lemma il{p q}{k:N}:‖iR<|p-q‖<=k↔p∈Bx q k:=by
 simp only[BL,iR,lZ,lP,lJ,ey,na,c1,Int.cast_sub];constructor
 ·intro h;suffices((q.1:R)-k<=p.1/\(p.1:R)<=q.1+(k:R))/\(q.2:R)-k<=p.2/\(p.2:R)<=q.2+(k:R) by exact xF this
  grind
 ·intro h;let hh:((q.1:R)-k<=p.1/\(p.1:R)<=q.1+(k:R))/\(q.2:R)-k<=p.2/\(p.2:R)<=q.2+(k:R):=xF h;grind
lemma PX{p q}{K R:N}(hR:0<R):‖Px q R p‖<=K↔p∈Bx q (K*R):=by rw[Px,nr,na,Ao zB,<-eC,Di zB,<-cM,il]
lemma HM(t q)(n)(f:Ix->R):∑p∈Bx q n,f (t+p)=∑p∈Bx (t+q) n,f p:=by
 refine sum_bij' (λp _=>t+p) (λp _=>p-t) ?_ ?_ ?_ ?_<|λ_ _=>rfl;·grind[BL,k8,l0]
 ·grind[BL,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub]
 ·simp
 ·simp
abbrev Frm:=Pt≃L[R] Pt
def ap(A:Frm)(M:R):N:=⌈‖A.symm.toContinuousLinearMap‖*M⌉₊+1
lemma AD(A){M}{x}(h:‖A x‖<=M):‖x‖<(ap A M:R):=by let L:=A.symm.toContinuousLinearMap;apply((show‖x‖<=‖L‖*‖A x‖by simpa[L] using L.a8<|A x).t<|mulL h<|Ng _).tl;rw[ap,CA,n8];grind[lt_add_of_le_of_pos,lC _]
variable{q:ι->Ix}{R:ι->N}{L a δ:O}{S:PH L a δ}{D:S.Data}{B:RD S}
lemma Sk{P:B.Ph D}{p q}{R:N}(r:0<R){M:O}(h:‖P.o q R p‖<=M):p∈Bx q (ap P.A M*R):=by rw[<-PX r];exact(AD P.A<|by rwa[Px,Mp]).le
abbrev rK{P:B.Ph D}{p q}{R K:N}(r)(h):=(by rw[show P.o q R p=P.A (Px q R p) by rw[Px,Mp];rfl];exact(P.A.toContinuousLinearMap.a8 _).t<|mulL ((PX r).2 h)<|Ng _:‖P.o q R p‖<=‖P.A.toContinuousLinearMap‖*K)
end Sw
section
open Ay
namespace RD.RT
variable{L a δ:O}{S:PH L a δ}{B:RD S}{D:S.Data}(R:B.RT)
lemma q{A:N0->Prop}{p}(P:0<p)(t:Lf (λk:N0=>𝔼 j∈jN k,GE (A j)) aT<|N2 p):∀N:N0,∃k≥N,A k:=by
 intro N;by_contra! h;let e (k:N0):𝔼 j∈jN k,GE (A j)<=(N:O)/k:=by rw[ee,Cd];apply dv _ zF;rw[gs];apply Cl.2;rw[<-Cd N];apply CL;grind
 exact P.neG<|LO t (NL.aB _) e
abbrev WX(h:B.GD D){i}(hl:B.lV D _):=q (lO (MP S.T zG)<|h.T hl)<|(h.y i).cp.t (R.d D i)<|h.K i
include R in
abbrev K(h){l}(hl:B.lV D l):=(let⟨k,_,K⟩:=R.WX h (by rwa[B.cR]) 0;⟨_,K,(R.p _ k).t<|B.cR l⟩:∃p:B.n,B.se D p/\B.o p (B.rol l)=l)
end RD.RT
def Wd(A:Ix->Prop)(q)(T C):=∀k:N,T<=k->∀z∈Bx q<|C*k,∃p∈Bx z<|2*k,A p
lemma VS(E T:FS Ix)(C)(h:∀p∈T,∃z:Ix,∃k:N,p∈Bx z (C*k)/\Bx z k⊆E):#T<=(C+2)^2*#E:=by induction E using ki generalizing T with |_ E ih=>
  rcases T.ai with H|H;·simp[H]
  choose! z k hmem hsub using h;let⟨p,P,m⟩:=T.a0 k H;let V:=Bx (z p)<|k p;let W:=Bx (z p)<|(C+2)*k p;let u:=hsub p P;let L:E\V⊂E:=⟨kh,(λhh=>let v:z p∈V:=cx ..;by grind)⟩;let s (q)(hq:q∈T\W):∃w:Ix,∃l:N,q∈Bx w (C*l)/\Bx w l⊆E\V:=by let⟨hq,Q⟩:=kg.1 hq;use z q,k q,hmem q hq;intro x X;refine kg.2 ⟨hsub q hq X,?_⟩;intro v;apply Q;apply bm _<|ma (hmem q hq)<|ma (mX.1 X) v;rw[AM];let U:=m q hq;let h2:=ml C U;omega
  apply(kd (t:=W)).t;apply(Aa (ih _ L _ s)<|show#W<=(C+2)^2*#V by rw[show W=Bx (z p) _ from rfl,show V=Bx (z p) (k p) from rfl,Cx,Cx,<-mw];grind).t;rw[<-MD,kc u]
def GZ(f:Ix->R)(c:R)(n:N):FS Ix:=(Bx (0,0) n).filter<|λp=>c<=f p
lemma VF(f)(F:∀p,0<=f p)(c)(n):(#(GZ f c n):R)*c<=∑p∈Bx (0,0) n,f p:=by
 rw[<-nE,<-sK];apply Ln;·exact su λp P=>(mf.1 P).2
 ·exact Sl (fb ..) zG
abbrev xZ{A:Ix->Prop}{p z}{s k}(hs:s<=k)(Q:p∈Bx z k)(H:∀q∈Bx z<|2*k,¬A q):=(by
   unfold rf Rg;simp only[sn,if_true,ee,Cd];let hh (i:N)(hi:i∈jN s)(j:N)(hj:j∈jN s):GE (A<|((i:ZZ),(j:ZZ))+p)=0:=by apply Go;apply H;rw[BL] at Q⊢;rw[kk] at hi hj;simp;omega
   rw[kj,zd];intro j hj;rw[kj zG,zd]:rf (λq=>GE<|A q) s p=0)
lemma IH{A}{C K T R s}{q}{c}(U:0<c)(hs:s<=T)(v:q∈Bx (0,0) (K*R))(h:¬Wd A q T C)(g:Wd A (0,0) R<|C+K):∃z:Ix,∃k:N,q∈Bx z (C*k)/\Bx z k⊆GZ (λp=>|rf (λq=>GE<|A q) s p-c|) c ((C+K+1)*R):=by
 unfold Wd at h;push d2 at h;let⟨k,hk,z,u,H⟩:=h;let e:=ma u v;let P:k<R:=by by_contra! h';let⟨p,Q,hA⟩:=g k h' z (by rw[AM];exact bm (nA (ml K h') _) e);grind
 use z,k,mX.1 u;intro p Q;apply mf.2;constructor
 ·apply bm _<|ma Q e;rw[AM,AM,om];have:=ml C P.le;omega
 ·dsimp only;rw[xZ (hs.t hk) Q H,eJ,eI,ao U]
lemma LJ{A:Ix->Prop}{c}(h:Hm (λp=>GE<|A p) c)(P:0<c)(L:N)(C:N){e:O}(B':0<e):∃s:N,∀ᶠ n in aT,((C:O)+2)^2*#(GZ (λp=>|rf (λq=>GE<|A q) s p-c|) c<|L*n)<e*(n:O)^2:=by let b:=e*c/(16*((C:O)+2)^2*((L:O)+1)^2);let B:0<b:=zL;let⟨s,_,d,v,m⟩:=h.2 _ B;use s;filter_upwards[Sw.eU (λ_=>An _) m v.le B L,eG 0] with R r k;apply eM _ P.le;rw[mA];apply LL<|mulL ((VF _ (λ_=>An _) c _).t r) zL;unfold b;field_simp;norm_num
lemma RM.W{A}{c}(h:Hm (λp=>GE<|A p) c)(P:0<c)(C):∀ᶠ T in aT,Wd A (0,0) T C:=by
 let⟨s,e⟩:=LJ h P (C+1) 0 d1;let⟨j,J⟩:=o1.1 e;filter_upwards[EG s,EG j] with T t u;intro k K z Z;by_contra! H;let r:=card_le_card (show Bx z k⊆GZ (λp=>|rf (λq=>GE<|A q) s p-c|) c ((C+1)*k) by
  intro p Q;apply mf.2;constructor;·simpa[AM,add_comm] using ma Q Z
  ·simp[xZ (t.t K) Q H,abs_of_pos P]);rw[Cx] at r;let E:=J _<|u.t K;let B:=(Nat.cast_le (α:=O)).2 r;push_cast at E B;nlinarith only[E,B,Nat.cast_nonneg (α:=O) k]
lemma Hm.Wi{A}{c}(h:Hm (λp=>GE<|A p) c)(P:0<c)(C K):∀ᶠ t in Ty K,Wd A t.2.2 t.1 C:=by apply Et.2;intro e hε;let⟨s,e'⟩:=LJ h P (C+K+1) C hε;apply f1<|EG s;intro T w;filter_upwards[(RM.W h P<|C+K).fm UL,e'.fm UL] with R W r;let E:=GZ (λp=>|rf (λq=>GE<|A q) s p-c|) c<|(C+K+1)*R;have D:(#((Bx 0<|K*R).filter<|λq=>¬Wd A q T C):O)<=((C:O)+2)^2*#E:=xF (by apply VS;exact λq Q=>let⟨Q,u⟩:=mf.1 Q;IH P w Q u W);exact D.tl r
abbrev Vc:=R×R
lemma nR(x:Vc):‖x‖<=l1 x:=eO (HC _)<|IB _
lemma HR(x:Vc):l1 x<=2*‖x‖:=by rw[lJ,na,na,eP];exact Aa (Lx ..) (lX ..)
lemma LZ:l1 0=0:=by simp[l1]
lemma JK(x:Vc):l1 (-x)=l1 x:=by simp[l1]
lemma MG{x:Vc}(h:x≠0):0<l1 x:=(norm_pos_iff.2 h).te<|nR _
lemma Gz(x y z:Vc):l1 (x-z)<=l1 (x-y)+l1 (y-z):=by simpa using Cu (x-y)<|y-z
lemma On:CT l1:=eV.abs.add eQ.abs
variable{ι:Type*}{F:cC ι}
section
include ι F
lemma tD{x y}{a b:Vc}(X:Lf x F<|N2 a)(Y:Lf y F<|N2 b):Lf (λn=>AH (x n)<|y n) F<|N2<|AH a b:=(X.aG.mul Y.aG).add<|X.a1.mul Y.a1
lemma EA{x}{a:Vc}(X:Lf x F<|N2 a):Lf (λn=>l1<|x n) F<|N2<|l1 a:=X.aG.abs.add X.a1.abs
lemma Gx{x:ι->Vc}{a:Vc}(h:∀ε:R,0<ε->∀ᶠ n in F,l1 (x n-a)<=ε):Lf x F<|N2 a:=by exact nm.2<|λε e=>f1 (h _<|Hp e)<|λn H=>((nR _).t H).tl<|Hl e
end
lemma vL{x:N->Vc}{K}(h:Uq λn=>l1 (x n)<=K):Lf x U<|N2<|Ax x:=by exact Lc (uK (a:=(-K,-K)) (b:=(K,K)))<|f1 h<|λn H=>let X:=c1.1<|(HC _).t H;let y:=c1.1<|(IB _).t H;⟨⟨X.1,y.1⟩,⟨X.2,y.2⟩⟩
lemma ib{p q}{k}(h:p∈Bx q k):l1 (iR p-iR q)<=2*k:=by
 rw[BL] at h;simp only[l1,iR,lZ,lP,eP];apply Aa
 ·rw[c1];constructor<;>exact_mod_cast(zR:_)
 ·rw[c1];constructor<;>exact_mod_cast(zR:_)
lemma bo{p q}{k:N}(h:l1 (iR<|p-q)<=k):p∈Bx q k:=by let H:=c1.1<|(HC _).t h;let P:=c1.1<|(IB _).t h;change-(k:R)<=((p.1-q.1:ZZ):R)/\((p.1-q.1:ZZ):R)<=k at H;change-(k:R)<=((p.2-q.2:ZZ):R)/\((p.2-q.2:ZZ):R)<=k at P;let hh:=xF H;let hv:=xF P;rw[BL];omega
def Oc(p:Vc):Ix:=(⌊p.1⌋,⌊p.2⌋)
lemma JI(p):l1 (iR (Oc p)-p)<=2:=let h (x:R):|(⌊x⌋:R)-x|<=1:=(by grind[abs_le,Int.lt_floor_add_one x,Int.floor_le x]);(Aa (h _)<|h _).t zW
namespace RD
variable{L a δ:O}{S:PH L a δ}(B:RD S)
def CP(p:B.n):Vc:=(MH L a)⁻¹•B.u p
def SL(q)(t:R)(p):=(t⁻¹•(B.CP p-iR q):Vc)
lemma eE(p):l1 (B.CP p-iR p)<=2:=by let h:=mP S;rw[show B.CP p-iR p=(MH L a)⁻¹•(B.u p-La _ p) by let u:La _ p=MH L a•iR p:=rfl;rw[u,Ss,iV h.bW];rfl,DP,ao zB,Ho,eW h,Mc];exact B.UC p
lemma OU(q){t}(T:0<t)(p):l1 (B.SL q t p-t⁻¹•iR (p.1-q))<=2/t:=by rw[SL,iS,<-Ss,uu,DP,ao zB,iq];exact dv (B.eE p) T.le
end RD
end
namespace Sw
open Ay
structure Vw where
 q:Ix
 R:N
 j:N
open RD
variable{ι:Type*}{F:cC ι}
section
variable{L a δ:O}{S:PH L a δ}{B:RD S}{D:S.Data}{G:SH D.t}{P:B.Ph D}{Y:ι->Vw}{d:N}{v:B.d d}
def Vw.y(w:Vw)(B:RD S)(K:N):FS B.n:=kl _<|Bx w.q<|K*w.R
def Vw.w(w:Vw)(P:B.Ph D)(p:B.n):Pt:=P.o w.q w.R p.1
def Vw.s(w:Vw)(P:B.Ph D)(p:B.n):Pt:=P.g w.q w.R p
def Vw.c(w:Vw)(P:B.Ph D)(l):=(P.k w.q w.R l:O)
def Vw.A(w:Vw)(G:SH D.t)(B:RD S)(K:N):FS B.W:=(((w.y B K).filter<|λp=>¬B.H G w.j p.1).biUnion λp=>jS.image<|B.o p).filter<|B.lV D
def Vw.t(w:Vw){B:RD S}(J)(l):=(w.y B J).filter<|B.x l
variable{w:Vw}{J K:N}
lemma Mn{p}:p∈w.y B J↔p.1∈Bx w.q (J*w.R):=km
abbrev Ju(w:Vw)(B:RD S)(J)(r):=(by apply Ln _<|bX J r w.q;exact Cl.2<|cI _ (λ_ p=>Mn.1 p) zF:(#(w.y B J):O)<=Cp J*(w.R:O)^2)
lemma Ns(w:Vw)(B:RD S)(K:N)(f):∑p∈w.y B K,f p=∑p∈Bx w.q<|K*w.R,B.BZ f p:=by rw[<-Sc (s₁:=w.y B K) (s₂:=w.y B K) (f:=λp=>B.BZ f p.1) (g:=f) rfl zF,Vw.y,sum_subtype_eq_sum_filter];exact j3 (fb ..) λp hp hn=>eX zG
lemma MA{l}:l∈w.A G B K↔B.lV D l/\∃i:B.i,B.r i=l/\i.1∈w.y B K/\¬B.H G w.j i.1.1:=by
 unfold Vw.A;simp only[mf,j9,mG,j1,true_and];constructor
 ·rintro⟨⟨p,⟨P,b⟩,r,h⟩,L⟩;use L,(p,r),h,P
 rintro⟨L,⟨p,r⟩,h,P,b⟩;use! p,P,b,r,h,L
lemma mh{l}{p}:p∈w.t J l↔p∈w.y B J/\B.x l p:=mf
lemma Vw.T(w:Vw)(P:B.Ph D){l}{p}(h:B.x l p):(w.s P p).2=B.SP l*(w.s P p).1+w.c P l:=by obtain⟨r,rfl⟩:=h;simp[Vw.s,Vw.c,Ph.g,Ph.k,l2,lj,sQ,lP,lZ,P.JU p r];ring
structure Sv(P:B.Ph D)(G:SH D.t)(F:cC ι)(Y:ι->Vw):Prop where
 e:P.Ge
 j:Sca F (λi=>(Y i).q)<|λi=>(Y i).R
 t:Lf (λi=>(Y i).j) F aT
 V:Lf (λi=>(G.s (Y i).j:O)/(Y i).R) F<|N2 0
 s:∀K,Lf (λi=>aM (Y i).q (Y i).R K λp=>GE<|B.H G (Y i).j p) F<|N2 0
 A:∀K:N,∀ε:O,0<ε->∀ᶠ i in F,P.AU (Y i).q (Y i).R K ε
def VB(P:B.Ph D):Prop:=∀K J:N,∀ε:R,0<ε->∀ᶠ x in Ty J,P.AU x.2.2 x.1 K ε
section
variable(h:B.RH G)(hg:P.Ge)
include h hg
lemma NH{q}{R}(s:Sca F q R)(a:∀K:N,∀ε:O,0<ε->∀ᶠ i in F,P.AU (q i) (R i) K ε):∃H:N->N,Sv P G F<|λi=>⟨q i,R i,H<|R i⟩:=let⟨H,n,b,m⟩:=s.t _ ⟨.fa λ_ _=>gA _,h.sparse.m λ_⟨c,hc,hc'⟩=>⟨c,hc,hc'.1⟩⟩ G.s;⟨H,hg,s,n.cp s.G,b.cp s.G,m,a⟩
lemma KE:∃n:N->N,Sv P G aT<|λi=>⟨(0,0),i,n i⟩:=NH h hg KI hg.Ae
abbrev Tj(ha:VB P)(J):=NH h hg ⟨TL _,λg h b=>let⟨H,n,B⟩:=Ku (.fa<|Kt b);⟨H,n,Kv b H n B,λK=>(let a:=λT x p=>g (H T) p;let d:=Mz (J+1) h H n;(by intro ε e;let c:=aP K;apply f2 (d _<|DV e c)<|eG 0;intro T t H;apply f2 t<|(EG<|K*T).fm UL;intro R r P;apply Ln _<|(mulL r c.le).tq (by rw[<-mA,dc _ c.bW]);let E (q:Ix):0<=(∑p∈Bx q<|K*T,|a T R p|)/(T:O)^2:=zL;simp[Ao<|E _];exact let a:Ix->O:=λp=>|a T R p|;(by
  let e (q:Ix)(hq:q∈(Bx 0<|J*R)):∑p∈Bx q<|K*T,a p=∑p∈Bx 0<|(J+1)*R,if p∈Bx q (K*T) then a p else 0:=by rw[<-sf];refine Sc ?_ λ_ _=>rfl;ext p;rw[mf];exact⟨λP=>⟨bm (zG:K*T+J*R<=(J+1)*R)<|ma P hq,P⟩,λd=>d.2⟩
  rw[<-j5,Di (zB:0<(T:O)^2),Sc rfl e,ka];rw[Mu,SM];apply su;intro p _;rw[<-sf,sK,nE,uL<|Cp K];apply mulR _<|(λ_=>An _) p;apply Ln _<|bX K H p;exact Cl.2<|CL λ_ d=>mX.1 (mf.1 d).2:∑q∈Bx 0<|J*R,(∑p∈Bx q<|K*T,a p)/(T:O)^2<=Cp K*∑p∈Bx 0<|(J+1)*R,a p):Au J<|λT R q=>(∑p∈Bx q<|K*T,|a T R p|)/(T:O)^2)).t.aw<|f1 ((TL J).ev<|n.ev h.1)<|λx X=>by simp[aM,Ao<|X _]⟩⟩<|λK=>ha K J
end
abbrev Sv.m{Q}(h:Sv P G F Y)(u):=(⟨h.e,⟨h.j.G.aU u,λf H b=>let⟨p,n,B,q⟩:=h.j.t f H b;⟨p,n,B,λK=>(q K).aU u⟩⟩,h.t.aU u,h.V.aU u,λK=>(h.s K).aU u,λK E e=>(h.A K E e).fm u⟩:Sv P G Q Y)
abbrev Sv.lG(h:Sv P G F Y):=h.j.G
lemma HY{n}{k}:k∈DG n↔|(k:R)|<=n:=by rw[DG,ko,c1];exact xF Iff.rfl
def EZ(L)(K J:N):=⌈L*(K+(J:R)+2)⌉₊
lemma tx(Z:B.RT){i}{k}(r:0<w.R)(P:i.1∈w.y B K)(q:Z.P i k∈w.y B J):k∈DG (EZ L K J*w.R):=by
 let h:|(k:O)|<=L*(‖iR<|(Z.P i k).1-i.1.1‖+2):=by
  let p:=Z.P i k;let m:=mP S;let h:=Z.r i 0 k;rw[bZ,zpow_zero,nW] at h;change _<=L*l1 (B.u p-B.u i.1) at h;let b:l1 (B.CP p-B.CP i.1)<=2*‖iR<|p.1-i.1.1‖+4:=by let t:=Gz (iR p) (iR i.1)<|B.CP i.1;rw[<-iS,<-ek (B.CP i.1)<|iR i.1,JK] at t;linarith[t,Gz (B.CP p) (iR p)<|B.CP i.1,B.eE p,B.eE i.1,HR<|iR<|p.1-i.1.1]
  rw[show l1 (B.u p-B.u i.1)=MH L a*l1 (B.CP p-B.CP i.1) by rw[CP,CP,<-Ss,DP,ao<|eZ.2 m,mul_inv_cancel_left₀ m.bW]] at h;apply lr _ (S.pH 0).j;exact h.t<|(mulL (mulL b m.le) ((S.pH 0).V).le).tq<|by unfold MH p;ring
 let hl:=il.2<|ma (Mn.1 q)<|mX.1<|Mn.1 P;rw[HY,cM];apply h.t;apply Ln _<|mulR (lC _)<|CN w.R;let t:(1:O)<=w.R:=xF r;rw[mA];apply mulL _ (S.pH 0).V.le;grind
lemma Ke(Z:B.RT){i}{p}(h:B.x (B.r i) p):∃k,Z.P i k=p:=let⟨r,H⟩:=h;let⟨k,K⟩:=Z.G (j:=(p,r)) H.s;⟨k,cA _ K⟩
lemma Tu(Z:B.RT){i}(r:0<w.R)(H:i.1∈w.y B K)(J:N):w.t J (B.r i)⊆(DG<|EZ L K J*w.R).image (Z.P i):=λp q=>let⟨P,h⟩:=mh.1 q;by grind[Ke Z h,tx]
lemma IK(Z:B.RT)(l:B.W)(H:0<w.R)(J):#(w.t J l)<=(2*EZ L J J+1)*w.R:=by
 rcases(w.t J l).ai with h|⟨p,hp⟩;·grind
 obtain⟨P,r,rfl⟩:=mh.1 hp;apply(CL<|Tu Z H P J).t;apply kq.t;rw[λn=>(by rw[DG,r8];omega:#(DG n)=2*n+1),AM,om,mA];omega
section
variable(h:B.GD D)(Z:B.RT){i:B.i}{k:ZZ}{j:N}(hb:¬B.H G j i.1.1)(hk:G.s j<=k.natAbs)
include h Z i k j hb hk
lemma JG:‖iR ((Z.P i k).1-i.1.1)-(k:R)•(MH L a)⁻¹•B.vl D (B.r i)‖<=4+(MH L a)⁻¹*(|(k:R)| *dY j):=by
 let p:=Z.P i k;let hh (q:B.n):‖B.CP q-iR q‖<=2:=(nR _).t<|B.eE q;let c:=(k:R)•(MH L a)⁻¹•B.vl D (B.r i);rw[iS];let s:iR p-iR i.1-c=B.CP i.1-iR i.1-(B.CP p-iR p)+(B.CP p-B.CP i.1-c):=by abel
 rw[s];exact(e5 ..).t (Aa ((e4 ..).t zG) (by unfold c CP;rw[smul_comm (k:R),<-Ss,<-Ss,nr,na,ao<|eZ.2<|mP S];exact mulL (by
   by_cases n:k=0;·simp[n,Z.z]
   let e:(k:R)•Z.A i k=B.u (Z.P i k)-B.u i.1:=by ext<;>simp only[RT.A,RT.t,lj,l2,lZ,lP,sQ]<;>field_simp
   rw[<-e,<-Ss,nr,na];exact mulL ((by
    let a:=B.Ae G h Z (i:=i) hb hk;rw[lJ,na,na];by_cases n:0<=k
    ·let e:(k.natAbs:ZZ)=k:=zR;simpa[e,lZ,vl] using eO a.y a.c
    simpa only[show-(k.natAbs:ZZ)=k by omega,lZ,lP,vl] using eO a.s a.q))<|An _:‖B.u (Z.P i k)-B.u i.1-(k:R)•B.vl D (B.r i)‖<=|(k:R)| *dY j)<|e3.2 (mP S).le))
end
def AN(w:Vw)(G:SH D.t)(K){B}(b):=B.lV D (B.r b)/\b.1∈w.y B K/\¬B.H G w.j b.1.1
lemma aH{l}:l∈w.A G B K↔∃b:B.i,B.r b=l/\AN w G K b:=by
 rw[MA];constructor
 ·rintro⟨L,b,rfl,H,h⟩;use b,rfl,L,H
 rintro⟨b,rfl,L,H,h⟩;grind
def rh(A:Frm)(K:N):R:=‖A.toContinuousLinearMap‖*K+1
lemma eH(A)(K):0<rh A K:=by unfold rh;positivity
lemma JA(p:Pt):|p.1|<=‖p‖:=by simp[lJ]
lemma Um(p:Pt):|p.2|<=‖p‖:=by simp[lJ]
namespace Sv
variable(s:Sv P G F Y)
include s
lemma q:∀ᶠ i in F,0<(Y i).R:=s.lG.ev<|eG 0
lemma T:Lf (λi=>((Y i).R:O)⁻¹) F<|N2 0:=iN.cp s.lG
abbrev scl:=(s.A 1 1 zo).m λ_ h=>h.e
abbrev c(K){ε}(e):=(f1 (s.A K ε e) λi h=>λp H=>by rw[de];exact(nR _).t<|h.m p (.inl<|Mn.1 H):∀ᶠ i in F,∀p∈(Y i).y B K,u4 ((Y i).s P p) ((Y i).w P p)<=ε)
lemma M(K):∀ᶠ i in F,∀p∈(Y i).y B K,‖(Y i).s P p‖<=rh P.A K:=f2 (s.c K zo) s.q λi hi r=>λp h=>let t:=nN ((Y i).s P p)<|(Y i).w P p;by rw[<-de] at t;let hu:‖(Y i).w P p‖<=‖P.A.toContinuousLinearMap‖*K:=rK r<|Mn.1 h;unfold rh;grind
lemma OB(K):∀ᶠ i in F,∀l∈(Y i).A G B K,|(Y i).c P l|<=(1+L)*rh P.A K:=by
 refine f1 (s.M K) λi h=>?_;intro l H;obtain⟨b,rfl,p⟩:=aH.1 H;let k:=h _ p.2.1;let e:=(Y i).T P<|B.iA b.1 b.2;change _=B.SP _*_+(Y i).c P (B.r b) at e;rw[<-sub_eq_iff_eq_add'.2 e,AM,om];apply(AS ..).t;rw[Am];exact Aa ((Um _).t k)
 <|MM (B.sB _) ((JA _).t k) (An _) (S.pH 0).V.le
end Sv
lemma Sv.XA(s:Sv P G F Y)(Z:B.RT)(K N:N0){ε}(e:0<ε):∀ᶠ i in F,∀b:B.i,AN (Y i) G K b->∀k∈DG<|N*(Y i).R,G.s (Y i).j<=sv k->‖(Y i).w P (Z.P b k)-(Y i).w P b.1-((k:O)/(Y i).R)•P.t (B.r b)‖<=ε:=by
 let Q:=((s.T.cm 4).add<|((dZ.cp s.t).cm (N:O)).cm (MH L a)⁻¹).cm ‖P.A.toContinuousLinearMap‖;simp at Q;filter_upwards[s.q,Q.ev<|gx e] with i r h;intro b u k v p;let V:‖(Y i).w P (Z.P b k)-(Y i).w P b.1-((k:O)/(Y i).R)•P.t (B.r b)‖<=‖P.A.toContinuousLinearMap‖*(4/((Y i).R:O)+(MH L a)⁻¹*(N*dY (Y i).j)):=by
  let w:=Y i;let r:0<(w.R:O):=by exact_mod_cast r
  let c:=(MH L a)⁻¹•B.vl D (B.r b);let z:=iR ((Z.P b k).1-b.1.1)-(k:O)•c;rw[show w.w P (Z.P b k)-w.w P b.1-((k:O)/w.R)•P.t (B.r b)=P.A ((w.R:O)⁻¹•z) by unfold z Vw.w Ph.o Ph.t c;rw[<-Ss,<-mS,<-iS,uu,Mp P.A (w.R:O)⁻¹,mS,Mp P.A (k:O),Ss,sS,eC]];apply(P.A.toContinuousLinearMap.a8 _).t;apply mulL _<|Ng _;rw[nr,na,ao<|eZ.2 r,<-eC,Di r];apply(JG P.y Z u.2.2 p).t;let H:=HY.1 v;rw[cM] at H;rw[AM,divC _ r.bW,mA,uL (N:O)];exact Aa LR<|mulL (mulR H (dP _).le)<|e3.2 (mP S).le
 rw[DQ (4:O)] at V;exact V.t h.le
def xd(_S:PH L a δ):N:=⌈5+(MH L a)⁻¹+(MH L a)⁻¹*(1/PH.thr L δ)⌉₊
lemma xT(h:B.GD D)(Z:B.RT){i}{k}{n j q}(p:0<n)(P:i.1.1∈Bx q n)(l:B.lV D<|B.r i)(b:¬B.H G j i.1.1)(E:dY j<=1)(K:k∈DG n)(t:G.s j<=k.natAbs):(Z.P i k).1∈Bx q (xd S*n):=by
 let m:=mP S;let hδ:=S.T;let hr:(1:R)<=n:=xF p;let c:=(k:R)•(MH L a)⁻¹•B.vl D (B.r i);let C:‖c‖<=n*((MH L a)⁻¹*(1/PH.thr L δ)):=by
  unfold c;rw[nr,nr,na,na,ao<|eZ.2 m];exact MM (HY.1 K) (mulL (by
  let hu:=h.g l;rw[lJ,na,na];exact eO (by unfold vl;grind)
  <|by unfold vl;grind) zL) zL zL
 let e:‖iR ((Z.P i k).1-i.1.1)-c‖<=4+(MH L a)⁻¹*n:=(JG h Z b t).t<|Aa LR<|mulL (Mo (An _) E |>.t (HY.1 K)) zL;rw[<-il,cM];let H:iR ((Z.P i k).1-q)=iR ((Z.P i k).1-i.1.1)-c+c+iR (i.1.1-q):=by rw[ub,<-KY,sub_add_sub_cancel]
 rw[H];apply(e5 _ _).t;apply(Aa ((e5 _ _).t<|Aa e C)<|il.2 P).t;apply Ln _<|mulR (lC _)<|CN _;grind
lemma Ov(W:FS B.n)(I:FS B.W):∑l∈I,(#(W.filter<|B.x l):O)<=4*#W:=by simpa[gs,nE,Mc] using(show∑l∈I,∑p∈W,GE (B.x l p)<=∑_p∈W,(4:O) by rw[ka];apply su;intro p _;rw[gs];exact_mod_cast (CL<|show I.filter (λl=>B.x l p)⊆jS.image (B.o p) from λl h=>let⟨r,H⟩:=(mf.1 h).2;mG.2 ⟨r,j1 _,H⟩).t<|kq.t<|by simp[cf])
def rl(B:RD S)(I:FS B.W)(r:F4):FS B.W:=I.filter λl=>B.rol l=r
lemma Mr{I}{l}{r}:l∈rl B I r↔l∈I/\B.rol l=r:=mf
lemma rU(I:FS B.W)(f:B.W->R):∑l∈I,f l=∑r:F4,∑l∈rl B I r,f l:=by simp[rl,sf,ka]
def tM(u:Ix->R):=limUnder aT λn:N=>Rg u tX tX n n
def GK(w:Vw)(G:SH D.t)(B)(K)(r):=rl B (w.A G B K) r
lemma ML{r}{l}:l∈GK w G B K r↔l∈w.A G B K/\B.rol l=r:=Mr
def Pf(A)(n):=#((jN n).filter A)
lemma Pq(A)(n):(Pf A n:R)=(𝔼 k∈jN n,GE (A k))*n:=by
 rw[ee,gs,Cd];by_cases h:n=0;·simp[h,Pf]
 rw[divC _ (zL:(n:R)≠0)];rfl
end
lemma pF{A}{p ε}{a b}(h:|𝔼 k∈jN a,GE (A k)-p|<=ε)(B:|𝔼 k∈jN b,GE (A k)-p|<=ε):p*((b:R)-a)-ε*((b:R)+a)<=#((Ico a b).filter A):=by apply Ln _ (show (Pf A b:R)-Pf A a<=#((Ico a b).filter A) by rw[e6,<-CA];apply Cl.2;apply Ln _ (j7 ..);apply CL;grind);rw[Pq,Pq];grind[mulR (c1.1 h).2<|CN a,mulR (c1.1 B).1<|CN b]
lemma UQ{T R N:N0}{u t p c e:O}(hR:0<R)(ht:0<t)(hT:(T:O)<=t/4*R)(hn:8<=t*R)(C:0<c)(U:c<=p)(E:0<=e)(s:e*(2*N)<=c*t/16)(hu:0<=u)(hN:u+t<=N)(A:N0->Prop) (h:∀k≥T,|𝔼 j∈jN k,GE (A j)-p|<=e):∃V:FS N0,c*t/8*R<=#V/\∀k∈V,T<=k/\u*R<=k/\(k:O)+1<=(u+t)*R/\A k:=by
 let a:=⌈(u+t/4)*R⌉₊;let b:=⌈(u+3*t/4)*R⌉₊;let ha:(u+t/4)*R<=a:=lC _;let hb:(u+3*t/4)*R<=b:=lC _;let ha':(a:O)<(u+t/4)*R+1:=zB;let hb':(b:O)<(u+3*t/4)*R+1:=zB;let H:T<=a:=Cl (α:=O)|>.mp ze;let q:(b:O)-a>=t/4*R:=zb;refine⟨(Ico a b).filter A,?_,?_⟩
 ·let v:(b:O)+a<=2*N*R:=ze;apply Ln _<|pF (h a H)<|h b<|H.t<|Cl (α:=O)|>.mp zb;linarith only[MM U q zL (C.te U).le,mulL v E,mulR s<|CN (α:=O) R,mN C.le<|show 0<=t*R by positivity]
 intro k K;let⟨K,Q⟩:=mf.1 K;let⟨P,B⟩:=mem_Ico.1 K;exact⟨H.t P,by linarith[Cl (α:=O)|>.mpr P],by linarith[show(k:O)+1<=b by exact_mod_cast B],Q⟩
section
variable{L a δ:O}{S:PH L a δ}{B:RD S}{D:S.Data}{G:SH D.t}{P:B.Ph D}{Y:ι->Vw}{d:N}{v:B.d d}{w:Vw}
section
variable{J K:N}
def Sx(u:R)(n:N):ZZ:=if 0<=u then n else-(n:ZZ)-1
lemma Jl(h:B.GD D)(Z:B.RT){i:B.i}(H:AN w G K i){N:N0}{u t:O}(r:0<w.R)(T:0<t)(U:|u|+t<=N)(P:8<=t*w.R)(q:(G.s w.j:O)<=t/4*w.R) (s:dY w.j*(2*N)<=PH.thr L δ*t/16):∃V:FS ZZ,PH.thr L δ*t/8*w.R<=#V/\∀k∈V,k∈DG (N*w.R)/\G.s w.j<=sv k/\|(k:O)/w.R-u|<=t/\B.se D (Z.P i k):=by
 let A (n:N0):=B.se D<|Z.P i<|Sx u n;let e (k:N0)(hk:G.s w.j<=k):|𝔼 j∈jN k,GE (A j)-B.rt D (B.r i)|<=dY w.j:=by
  let p:=B.Ae G h Z H.2.2 hk;by_cases h:0<=u;·simpa only[A,Sx,ip h,RT.H] using p.J
  simpa only[A,Sx,In h,RT.n] using p.F
 let⟨W,hw,m⟩:=UQ r T q P S.T (Ln (lR S.T.le zG)<|h.T H.1) (dP w.j).le s (An u) U A e;refine⟨W.image<|Sx u,by rwa[kr _<|λi j h=>by unfold Sx at h;omega],?_⟩;intro k hk;obtain⟨n,h,rfl⟩:=mG.1 hk;let⟨hk,a,b,hc⟩:=m n h;let⟨hd,hf,hg⟩:Sx u n∈DG (N*w.R)/\G.s w.j<=(Sx u n).natAbs/\|(Sx u n:O)/w.R-u|<=t:=(by
  let r:0<(w.R:O):=xF r;let hh:=by exact_mod_cast b.t<|mulR U r.le
  unfold Sx;rw[DG,ko,c1,le_sub_iff_add_le,e6,Li r,Di r];split_ifs with h
  ·rw[Ao h] at a b;refine⟨zR,zR,?_⟩;push_cast;grind
  rw[abs_of_neg<|ln h] at a b;refine⟨zR,zR,?_⟩;push_cast;grind);tauto
lemma Sv.y(s:Sv P G F Y)(Z:B.RT)(K):∃J:N,∃c:O,0<c/\∀t:O,0<t->t<=1->∀ᶠ i in F,∀l∈(Y i).A G B K,∀x:O,|x|<=5->∃V:FS B.n,V⊆(Y i).t J l/\c*t*(Y i).R<=#V/\∀p∈V,B.se D p/\B.x l p/\|((Y i).s P p).1-x|<=t:=by
 let⟨C,T,j⟩:=s.e.J;let⟨m,f,g⟩:=s.e.we;let M:=‖P.A.toContinuousLinearMap‖*K;let hM:0<=M:=zL;let⟨N,n⟩:=Eg<|(5+M)/m+1;let J:=xd S*N+K;let hθ:=S.T;refine⟨J,PH.thr L δ/(4*(C+1))/8,zL,?_⟩;intro t ht ht';let r:=t/(4*(C+1));let A:0<r:=zL;let hh:r*(4*(C+1))=t:=zG;let q:r*C<=t/4:=zb;let em:0<t/4:=zL;let nP:0<N:=by exact_mod_cast(lt_trans (show 0<(5+M)/m+1 by positivity) n)
 filter_upwards[s.q,s.c J em,s.XA Z K N em,show∀ᶠ i in F,∀b:B.i,AN (Y i) G K b->∀u:O,|u|+r<=N->∃V:FS ZZ,PH.thr L δ*r/8*(Y i).R<=#V/\∀k∈V,k∈DG (N*(Y i).R)/\G.s (Y i).j<=sv k/\|(k:O)/(Y i).R-u|<=r/\B.se D (Z.P b k) by let h:=(dZ.cp s.t).mc (2*N:O);rw[rq] at h;let W:=S.T;exact f4 s.q ((NL.cp s.lG).ev<|EG<|8/r) (s.V.ev<|gx (zL:0<r/4)) (h.ev<|gx (zL:0<PH.thr L δ*r/16)) λi r n H p=>λb q u U=>Jl P.y Z q r A U ((div_le_iff₀' A).1 n) ((Di (zL:0<((Y i).R:O))).1<|lF H)<|lF p] with i X y hp hs;intro l hl x hx;obtain⟨b,rfl,a⟩:=aH.1 hl;let w:=Y i;let g0:=w.w P b.1;let d:=P.d<|B.r b;let D:=s.e.q<|B.r b;let u:=(x-g0.1)/d;let⟨V,hcard,hV⟩:=hs b a u (by apply Ln _ n.le;apply Aa _ (by linarith[MP A T]);unfold u;rw[av,ao D];exact div_le_div₀ zL ((AS _ _).t<|Aa hx<|(JA _).t<|rK X<|Mn.1 a.2.1) f<|g _);let Jp(k)(h:k∈V):Z.P b k∈w.y B J:=by let⟨S,Q,_⟩:=hV k h;let W:=xT P.y Z (i:=b) (MP nP X) (q:=b.1.1) (by simp[BL];positivity) a.1 a.2.2 (dO _) S Q;apply Mn.2;rw[AM,mA];exact ma W<|Mn.1 a.2.1
 refine⟨V.image<|Z.P b,?_,?_,?_⟩;·intro p t0;obtain⟨k,h,rfl⟩:=mG.1 t0;exact mh.2 ⟨Jp k h,b.2,Z.p b k⟩
 ·rw[kr _<|show Ij<|Z.P b from Z.j b];apply Ln _ hcard;unfold r;exact le_of_eq<|by ring
 intro p t0;obtain⟨k,h,rfl⟩:=mG.1 t0;let⟨H,Q,U,v⟩:=hV k h;refine⟨v,⟨b.2,Z.p b k⟩,?_⟩;let w1:=w.w P<|Z.P b k;let Y:=(k:O)/w.R;let B1:|w1.1-g0.1-Y*d|<=t/4:=(JA _).t<|hp b a k H Q;let B2:=y _<|Jp k h;rw[de] at B2;let B3:|(w.s P<|Z.P b k).1-w1.1|<=t/4:=(JA _).t B2;let B4:|Y*d-(x-g0.1)|<=t/4:=by rw[<-divC (x-g0.1) D.bW,<-sub_mul,Am,ao D];exact(MM U (j _ a.1) D.le A.le).t q
 apply c1.2;constructor<;>linarith only[c1.1 B1,c1.1 B3,c1.1 B4,ht]
lemma Sv.el(s:Sv P G F Y)(Z:B.RT)(K):∃c:O,0<c/\∀t:O,0<t->t<=1->∀ᶠ i in F,∀l∈(Y i).A G B K,∀x:O,|x|<=5->∃V:FS B.n,c*t*(Y i).R<=#V/\∀p∈V,B.se D p/\B.x l p/\|((Y i).s P p).1-x|<=t:=by let⟨J,c,h,H⟩:=s.y Z K;exact⟨c,h,λt T W=>f1 (H t T W) λi u l p x a=>let⟨V,_,U⟩:=u l p x a;⟨V,U⟩⟩
lemma Sv.uN(s:Sv P G F Y)(Z:B.RT)(K):∃C:O,0<C/\∀ᶠ i in F,(#((Y i).A G B K):O)<=C*(Y i).R:=by
 let⟨J,c,h,H⟩:=s.y Z K;use 4*Cp J/c,DV (MP zW<|aP J) h;apply f2 (H 1 zo LR) s.q;intro i Q P;let w:=Y i;let g(l)(L:l∈w.A G B K):c*w.R<=(#(w.t J l):R):=by let⟨V,p,a,_⟩:=Q l L 0 zW;rw[mul_one] at a;exact a.t<|Cl.2<|CL p
 let D:(#(w.A G B K):R)*(c*w.R)<=4*(Cp J*(w.R:R)^2):=by rw[<-nE,<-sK];exact(su g).t<|(Ov (w.y B J) _).t<|mulL ((Cl.2<|cI _ (λ_ p=>Mn.1 p) zF).t<|bX J P w.q) zW
 apply lr _ (show 0<c*w.R by positivity);apply D.tq;change _=4*Cp J/c*w.R*(c*w.R);field_simp
def aR(N k:N0):=1+(k:R)/N
end
lemma AG{N:N0}(_hN:0<N){r:R}(hr:2*r<1/N)(x){k j:N0}(K:|x-aR N k|<=r)(J:|x-aR N j|<=r):j<=k:=by by_contra! h;let e:=dv (show (k:R)+1<=j by exact xF h)<|CN N;grind[aR]
end
lemma Km{α:Type*}(I:N0->FS α)(m:N0->α->O){B c C:O}(b:0<B)(H:0<c)(p:0<C)(i:Uq λR=>(#(I R):O)<=C*R):∃t Q:O,0<t/\t<=1/2/\0<B*t^2/\B*t^2<=1/\0<Q/\1<=Q^2/\Q^2<=2/\Uq λR=>(#((I R).filter λl=>|m R l-Q^2|<=B*t^2):O)<=c*t*R:=by
 let⟨t,N,P,T,n,h,r⟩:∃(t:R)(N:N0),0<t/\t<=1/2/\0<N/\C<N*(c*t)/\2*(B*t^2)<1/N:=(by
  let D:=2*B+2;let p:2<D:=zG;let d:0<D:=zb;let⟨k,h⟩:=Eg<|C*D/c;let K:=lt_trans zB h;let t:=1/(D*k);let T:0<t:=zB;refine⟨t,k^2,T,?_,xF<|sq_pos_of_pos K,?_,?_⟩
  ·unfold t;gcongr;exact p.le.t<|lR d.le<|by exact_mod_cast(xF K)
  ·apply eM _ d.le;exact((DI H).1 h).b1 zG
  ·unfold t;push_cast;field_simp;grind[sN B]);let K:∃k∈jN N,Uq λR=>(#((I R).filter λl=>|m R l-aR N k|<=B*t^2):O)<=c*t*R:=by by_contra! he;let a:Uq λR=>∀k∈jN N,¬(#((I R).filter λl=>|m R l-aR N k|<=B*t^2):O)<=c*t*R:=(ef zF).2 zG;let⟨R,q,hr',hh⟩:=(i.a4<|((eG 0).fm UL).a4 a).ah;let s:∑k∈jN N,c*t*(R:O)<=∑k∈jN N,(#((I R).filter λl=>|m R l-aR N k|<=B*t^2):O):=su zG;rw[sK,Cd,nE,<-mA] at s;rw[<-oa] at s;exact(e7 h (zB:0<(R:O))).neG<|s.t<|(Cl (α:=O)|>.mpr (let h:=n;by rw[<-kv<|λk _ j _ n=>kt.2 λl L J=>n<|let a:=(mf.1 L).2;let b:=(mf.1 J).2;ly (AG h r ((m R) l) b a)<|AG h r ((m R) l) a b];apply CL;grind)).t q
 let⟨k,K,hw⟩:=K;let⟨h1,h2⟩:=(show 1<=aR N k/\aR N k<=2 by rw[kk] at K;let hn:0<N:=zR;let h:(k:R)/N<1:=(div_lt_one (zL:0<(N:R))).2<|xF K;exact⟨AR zL,by unfold aR;linarith⟩);let A:0<aR N k:=zG;let hu:1/(N:O)<=1:=zB;refine⟨t,√(aR N k),P,T,zL,zb,Real.sqrt_pos.2 A,?_⟩;rw[qs A.le];tauto
def Bz(z:Pt):R:=z.1^2+z.2^2
def ru(m h:R):R:=h^2/(1+m^2)
def nT(m h:R):R:=-(m*h)/(1+m^2)
def Mg(L t:R):R:=16*(1+L^2)*t^2
lemma nq(z):‖z‖^2<=Bz z:=by
 rw[lJ,na,na,Bz];rcases la |z.1| |z.2|with h|h
 ·rw[e8 h,sa];exact aD<|sN _
 rw[mq h,sa];exact AR<|sN _
lemma Ll{z}{m h}(he:z.2=m*z.1+h):Bz z=ru m h+(1+m^2)*(z.1-nT m h)^2:=let hp:0<1+m^2:=zL;by unfold Bz ru nT;grind
abbrev DU{z}{m h}(e):=(by rw[Ll e];bound:ru m h<=Bz z)
lemma UF{m h}(hr:ru m h<=2):|nT m h|<=2:=let z:Pt:=(nT m h,m*nT m h+h);let e:=Ll (m:=m) rfl;let hh:nT m h^2<=Bz z:=AR<|sN _;c1.2 ⟨ze,ze⟩
variable{L a δ:O}{S:PH L a δ}{B:RD S}{D:S.Data}{G:SH D.t}{P:B.Ph D}{Y:ι->Vw}{d:N}{v:B.d d}{w:Vw}{J K:N}
def rD(A):=ap A 3
end Sw
open Ay
lemma Tp{u v:R×R}(h:Az u v=0):∃t:R,|t|<=1/\(u=t•v\/v=t•u):=by
 by_cases e:v=0;·exact⟨0,zF,.inr<|by simp[e]⟩
 let⟨t,t'⟩:∃t:R,u=t•v:=by
  by_cases p:v.1=0
  ·have n:v.2≠0:=λn=>e<|k7 p n;exact⟨u.2/v.2,k7 (by simp[p];grind[Az]) (divC _ n).s⟩
  ·exact⟨u.1/v.1,k7 (divC _ p).s<|by simp;field_simp;grind[Az]⟩
 rcases la |t| 1 with l|l;·exact⟨t,l,.inl t'⟩
 exact⟨t⁻¹,by simp;bound,.inr<|by rw[t',iV<|by grind]⟩
def jj(t:R)(s m b:N):ZZ:=⌊t*s⌋+(if⌊t*s⌋<0 then-2 else 1)*m+b
lemma jJ{t:R}{s m b:N}(T:|t|<=1)(H:b< m):m<=(jj t s m b).natAbs/\(jj t s m b).natAbs<=s+4*m/\|(jj t s m b:R)-t*s|<=4*m:=by
 have p:1<=(m:R):=by exact_mod_cast(by omega:1<=m)
 have q:(b:R)< m:=by exact_mod_cast H
 let K:|t*s|<=s:=by simpa[Am] using mulR T<|CN s
 have E:-(s:ZZ)<=⌊t*s⌋/\⌊t*s⌋<=s:=⟨Int.le_floor.2<|by simpa using(c1.1 K).1,by simpa using Int.floor_mono (c1.1 K).2⟩;constructor;·unfold jj;split<;>omega
 constructor;·unfold jj;split<;>omega
 simp[jj];grind[Int.floor_le<|t*s,Int.lt_floor_add_one<|t*s]
namespace RD.RT
variable{L a δ:O}{S:PH L a δ}{B:RD S}{D:S.Data}{G:SH D.t}(R:B.RT)
def Fy(L a δ:O):N:=⌈2*(4+(MH L a)⁻¹)+4*((MH L a)⁻¹*pd L δ)⌉₊
set_option maxHeartbeats 480000 in
lemma c(h:B.GD D){p:B.n}{d m k s b:N}(g:¬B.H G d p)(P:B.se D p){i j:F4}{t:O}(T:|t|<=1)(w:B.vl D (B.o p i)=t•B.vl D (B.o p j))(e:dY d*((k:O)+5)<=1)(W:G.s d<=m)(b0:m<=s)(A:s<=m+k*m)(H:b< m):(R.P (p,i) s).1∈Bx p (Fy L a δ*((k+5)*m))/\(R.P (p,j)<|jj t s m b).1-(R.P (p,i) s).1∈Bx 0 (Fy L a δ*m):=by
 let z:=jj t s m b;let⟨c,q,u⟩:=jJ (s:=s) T H;let U:=(MH L a)⁻¹;let M:=4+U;let v:=U•B.vl D (B.o p j);let J:=U*pd L δ;let B0:=eZ.2<|mP S;let d0:0<J:=MP B0<|sP S;let V:‖v‖<=J:=by unfold v;rw[nr,na,ao B0];exact mulL ((nR _).t<|KS h P _) B0.le
 let K:=((k+5)*m:N);let F (i:F4)(l:ZZ)(a:m<=l.natAbs)(b:l.natAbs<=K):‖iR ((R.P (p,i) l).1-p.1)-(l:O)•U•B.vl D (B.o p i)‖<=M*m:=by
  apply(Sw.JG h R (i:=(p,i)) g<|W.t a).t;have E:|(l:O)|<=((k:O)+5)*m:=by simpa[K] using (Cl (α:=O)).2 b
  let L:=mulR E (dP d).le;have p:(1:O)<=m:=by exact_mod_cast(show 1<=m by omega)
  change 4+U*_<=_;unfold M;linarith[mulL (show|(l:O)| *dY d<=m from by linarith[L,mulR e<|CN m]) B0.le]
 let sK:s+4*m<=K:=by unfold K;rw[AM];omega
 let sk:s<=K:=by omega
 let X:=F i s (by simpa) (by simpa);let Y:=F j z c<|q.t sK;rw[sh,w,smul_comm U,sS] at X;let G:2*M+4*J<=(Fy L a δ:O):=lC _;let Q:0<M:=e9 zW B0.le;constructor;·apply Sw.il.1;rw[cM];exact (by
   let y:‖((s:O)*t)•v‖<=K*J:=by rw[nr,na,Am,Ao<|CN _];apply MM _ V (Ng _)<|CN _;exact(Mo (CN s) T).t<|Cl.2 sk
   linarith only[y,mulR G<|CN K,mulL (Cl.2<|b0.t sk) Q.le,mN d0.le<|CN K,mN Q.le<|CN K,X,nN (iR<|(R.P (p,i) s).1-p.1)<|((s:O)*t)•v])
 apply Sw.il.1;rw[bZ,cM,iS,<-uu _ _<|iR p];let x:=iR<|(R.P (p,i) s).1-p.1;let y:=iR<|(R.P (p,j) z).1-p.1;rw[<-iS,<-iS,show y-x=y-(z:O)•v-(x-((s:O)*t)•v)+((z:O)-t*s)•v by rw[Mc t];module];apply(e5 ..).t;apply(Aa ((e4 ..).t<|Aa Y X)<|show‖((z:O)-t*s)•v‖<=4*m*J by rw[nr,na];exact MM u V (Ng _) zL).t;linarith only[mulR G<|CN m]
abbrev M(B:RD S):=B.n×N×N
set_option maxHeartbeats 470000 in
lemma Wz(h:B.GD D){T:FS B.n}{d m k n:N}(e:dY d*((k:O)+5)<=1)(W:G.s d<=m)(Nw:Fy L a δ*((k+5)*m)<=n) (J:∀p∈T,p.1∈Bx 0 n/\B.se D p/\¬B.H G d p) (H:∀p,B.se D p->∃i j,i≠j/\AI D p i j):#T*(k*m*m)<=32*((2*(2*n)+1)^2*(2*(Fy L a δ*m)+1)^2):=by
 choose! i j t U V C using show∀p,B.se D p->∃i j:F4,∃t:O,i≠j/\|t|<=1/\B.vl D (B.o p i)=t•B.vl D (B.o p j) from by
  intro p P;let⟨i,j,h,w⟩:=H p P;let⟨t,a,b⟩:=Tp w;rcases b with b|b;·exact⟨i,j,t,h,a,b⟩
  ·exact⟨j,i,t,h.symm,a,b⟩
 let⟨R⟩:=h.r;let x(u:M B):=R.P (u.1,i u.1) (m+u.2.1:N);let y(u:M B):=R.P (u.1,j u.1)<|jj (t u.1) (m+u.2.1) m u.2.2;let f(u:M B):=((i u.1,j u.1),(x u).1,(y u).1-(x u).1);let Z:=T×ˢjN (k*m)×ˢ jN m;let c:=Fy L a δ;let E:=(jS:FS<|F4×F4)×ˢBx 0 (2*n)×ˢ Bx 0 (c*m);suffices#Z<=2*#E by simp[Z,E,Cr,Cx,cf,rd] at this;grind
 apply Rm (f:=f)
 ·rintro⟨p,s,b⟩ q;let⟨P,S,U⟩:p∈T/\s<k*m/\b< m:=by simpa[Z,mm] using q
  let⟨p',a,g⟩:=J p P;let⟨X,Y⟩:=R.c h g a (V p a) (C p a) e W (zR:m<=m+s) zR U;exact mm.2 ⟨j1 _,mm.2 ⟨bm (by omega)<|ma X p',Y⟩⟩
 ·intro w _;let Q:=Z.filter λu=>f u=w;rcases Q.ai with a|⟨u,a⟩;·change#Q<=_;simp[a]
  let o:=U u.1 (J _ (mm.1 (mf.1 a).1).1).2.1;let G (z)(b:z∈Q):i z.1=i u.1/\j z.1=j u.1/\x z=x u/\y z=y u:=by have e:=(mf.1 b).2.t (mf.1 a).2.s;simp only[f,uU] at e;exact⟨e.1.1,e.1.2,pa e.2.1,pa<|fj.1<|e.2.1▸e.2.2⟩
  change#Q<=_;rw[<-j4 (f:=lg) (by intro a A b B e;let l:=(G a A).2.2;let r:=(G b B).2.2;have p:=l.1.t r.1.s;have t:=l.2.t r.2.s;unfold x at p;unfold y at t;rw[e] at p t;have N:=R.j (b.1,i b.1) p;have K:=R.j (b.1,j b.1) t;let P:=fc<|sx.1 N;rw[P] at K;exact k7 e<|k7 P<|sx.1<|fc K)];apply B.IC<|(B.Os u.1).ne o;intro p P;obtain⟨z,b,rfl⟩:=mG.1 P;let⟨e,h,V,T⟩:=G z b;let W(a):B.o (x a) (i a.1)=B.o a.1 (i a.1):=R.p ..;let Q(a):B.o (y a) (j a.1)=B.o a.1 (j a.1):=R.p ..;exact⟨⟨_,(W z).s.t<|by rw[V,e,W]⟩,⟨_,(Q z).s.t<|by rw[T,h,Q]⟩⟩
lemma T{G:SH D.t}(h:B.RH G):∃p:B.n,B.se D p/\∀i j:F4,i≠j->¬AI D p i j:=by
 let⟨c,C,P⟩:∃c:R,0<c/\∀ᶠ j in aT,∀ᶠ n:N in aT,∃T:FS B.n,c*(n:R)^2<=#T/\∀p∈T,p.1∈Bx (0,0) n/\B.se D p/\¬B.H G j p:=(by
  let⟨c,hc,m⟩:=h.d;let e:0<c/4:=zB;refine⟨c/4,e,?_⟩;apply f2 h.sparse<|(To.1 dZ).2 _ e;intro j J hj';let⟨d,hd,s⟩:=J;let A:=os S.pl B.root D.m;let E:=B.H G j;apply f2 (RM.v m.1 e)<|RM.v s.1 e;intro n q H;let V:=vs A n n\vs E n n;let v (p)(hp:p∈V):S.A<|S.V B.root p:=(MV.1 (kg.1 hp).1).2.m λ_ r=>r.1;refine⟨V.subtype _,?_,?_⟩
  ·rw[card_subtype,filter_true_of_mem v];let l:=(Cl (α:=R)).2<|show#(vs A n n)<=#V+#(vs E n n) from kd;rw[CA] at l;linarith only[l,q.1,H.2,mulR ((LA _).t<|hd.t hj'.le)<|sN (n:R)]
  ·intro p hp;let⟨u,t⟩:=kg.1<|km.1 hp;let⟨x,a⟩:=MV.1 u;exact⟨Rb n x,(B.oA D.se p).1 a,λw=>t<|MV.2 ⟨x,w⟩⟩);let b:=Fy L a δ;by_contra! h';let⟨k,K⟩:=Eg<|800*(2*b+1)^2/c;let x:0<1/((k:R)+5):=zB;let⟨d,q,H⟩:=(P.a4<|(To.1 dZ).2 _ x).ah;let m:=G.s d+1;let⟨n,⟨T,M,t⟩,J,v⟩:=(q.a4<|(EG<|b*((k+5)*m)).a4<|EG 1).ah;let a:=Wz h.y ((Li (zB:0<(k:R)+5)).1 H.le) (od _) J t h';let z:1<=(m:R):=by exact_mod_cast(SU _)
 let V:1<=(n:R):=by exact_mod_cast v
 let y:(#T:R)*(k*m*m)<=32*((2*(2*n)+1)^2*(2*(b*m)+1)^2):=by exact_mod_cast a
 apply (e7 ((DI C).1 K) (zL:0<(n:R)^2*(m:R)^2)).neG;linarith[mulR M (zL:0<=(k:R)*m*m),MM (Pw (zB:0<=2*(2*(n:R))+1) (zb:2*(2*(n:R))+1<=5*n) 2) (Pw zL (zb:2*((b:R)*m)+1<=(2*b+1)*m) 2) (sN _)<|sN _]
end RD.RT
variable{St LB:Type*}
def DT(u:F4->R):(F4->R)→ₗ[R]F4->R where
 toFun w r:=(u 1-u r)*w 0+(u r-u 0)*w 1+(u 0-u 1)*w r;map_add' _ _:=by funext r;simp;ring
 map_smul' _ _:=by funext r;simp;ring
lemma dE(u w)(r):DT u w r=(u 1-u r)*w 0+(u r-u 0)*w 1+(u 0-u 1)*w r:=rfl
lemma PV(u)(a b):DT u (λr=>a+b*u r)=0:=by funext r;rw[dE,qu];ring
lemma dj{u w}(h:DT u w=0)(hu:u 0≠u 1)(r):w r=w 0+(u r-u 0)/(u 1-u 0)*(w 1-w 0):=by let e:=CF h r;rw[dE,qu] at e;grind
variable(o:St->F4->LB)(X:St->O×O)(m h:LB->O)
def IQ(o:St->F4->LB)(m)(w:St->F4->R):=∀e,DT (m∘o e) (w e)=0
def rr(o:St->F4->LB)(m:LB->R):fG R<|LB->R where
 carrier:={f|∀e,DT (m∘o e) (f∘o e)=0};zero_mem':=λ_=>fA _;add_mem':=fun{_ _}hf hg e=>(fy ..).t ((fu (.+.) (hf e)<|hg e).t<|za _)
 smul_mem':=λr _ hf e=>(Mp _ r _).t<|(cA _<|hf e).t<|fp _
lemma rI{a:St->F4->LB}{u f}:f∈rr a u↔∀e,DT (u∘a e) (f∘a e)=0:=Iff.rfl
lemma RO:(1:LB->R)∈rr o m:=λe=>by funext r;simp[dE]
lemma dw:m∈rr o m:=λe=>by funext r;rw[dE,qu];ring
def CJ(o:St->F4->LB)(X:St->R×R)(m h:LB->R):Prop:=∀e r,(X e).2=m (o e r)*(X e).1+h (o e r)
lemma Rf(i:CJ o X m h):h∈rr o m:=λe=>by rw[show h∘o e=λr=>(X e).2+-(X e).1*(m∘o e) r by funext r;simp;grind[i e r],PV]
def Af(o)(X:St->R×R)(m f g:LB->R):=IQ o m λe r=>f (o e r)+g (o e r)*(X e).1
def GO(o)(X:St->R×R)(m h:LB->R):=∀f g,Af o X m f g->∃u∈rr o m,∃v∈rr o m,∃w∈rr o m,f=u+h*w/\g=v+m*w
end FL.FR
section
open MvPolynomial
namespace FL
variable{T U σ:Type*}
def EO(x:T->σ->R)(_D:N):fG R<|T->R:=qZ R<|qJ λj t=>x t j
lemma EC(x:T->σ->R)(i):(λt=>x t i)∈EO x 1:=q0 ⟨i,rfl⟩
end FL
end
namespace FL.FR.Slope
variable{St LB σ:Type*}
structure Frm(o:St->F4->LB)(m:LB->R) (v:LB->σ->R)(_D:N):Prop where
 u:∀i,∃e r,o e r=i
 T:∀e,Ij<|m∘o e
 w:∀j,(λi=>v i j)∈rr o m
end FL.FR.Slope
section
open MvPolynomial
namespace FL.FR.Mm
variable{σ:Type*}
abbrev t:=R×R
abbrev V:=b5 (b9 2) R
def va(p:V)(z:t):R:=eval ![z.1,z.2] p
def c(ρ):={z:t|0<ρ^2-z.1^2-z.2^2}
def wG(ρ:R)(z:t):R:=uP 0<|ρ^2-z.1^2-z.2^2
def M(m:R)(p:V):V:=rF 0 p+C m*rF 1 p
def S[fT σ](a:σ->R)(G:σ->V):V:=∑j,C (a j)*G j
lemma B{p q}(h:∀z,va p z=va q z):p=q:=MvPolynomial.funext<|λu=>show ![u 0,u 1]=u by funext i;fin_cases i<;>rfl▸(h (u 0,u 1))
lemma q[fT σ](a:σ->R)(G)(z:t):va (S a G) z=∑j,a j*va (G j) z:=by simp[S,va]
lemma P(m)(p q):M m (p+q)=M m p+M m q:=by simp[M];ring
lemma dM(m c)(p):M m (C c*p)=C c*M m p:=by simp[M];ring
def line(m h:R):V→+*RP:=eval₂Hom Polynomial.C ![Polynomial.X,Polynomial.C m*Polynomial.X+Polynomial.C h]
lemma K(m h)(p)(x):(line m h p).eval x=va p (x,m*x+h):=by
 suffices hh:(px x).comp _=eval _ from s5 hh p;apply ringHom_ext;·simp[line]
 ·simp[line]
lemma j(m h)(p):(line m h p).derivative=line m h (M m p):=by induction p using rG with
 |C a=>simp[λm c=>(by simp[M]:M m (C c)=0),fA,line] |add p q hp hq=>simp_all[P] |mul_X p i hp=>rw[fJ,pB,hp,λm p q=>(by simp[M];ring:M m (p*q)=M m p*q+p*M m q),fy,fJ,fJ];fin_cases i<;>simp[line,M]
lemma QM(m h)(p)(k):pC^[k] (line m h p)=line m h ((M m)^[k] p):=by induction k with
 |zero=>rfl |succ k ih=>rw[ia,ih,j,ia]
private lemma ud{p:RP}{d:N}(h:pC^[d+1] p=0):p.natDegree<=d:=by induction d generalizing p with |zero=>aesop |succ d ih=>rw[IS] at h;have hh:=ih h;simp_all
lemma Ld{m}{p}{d}(h:(M m)^[d+1] p=0)(t):(line m t p).natDegree<=d:=ud<|by rw[QM,h,fA]
end FL.FR.Mm
end
namespace FL.FR.Slope
variable{St LB σ:Type*}
section
variable{o:St->F4->LB}{m:LB->O}{v:LB->σ->O}{D:N}
lemma a(x:LB->σ->R)(V)(_h:1∈V)(X:∀j,(λi=>x i j)∈V):EO x 1<=V:=q1.2<|by rintro _⟨i,rfl⟩;exact X i
abbrev Frm.W(H:Frm o m v D):=a _ _ (RO _ _) H.w
end
end FL.FR.Slope
section
open MvPolynomial
namespace FL.FR.Mm
variable{σ:Type*}{LB St:Type*}[fT σ]{m h:LB->O}{v:LB->σ->O}{d D:N}
lemma VV(A B:V)(k:N)(s):∃p:RP,p.natDegree<=k+1/\∀t,p.eval t=rJ s ((M t)^[k]<|A+C t*B):=by induction k generalizing s with
 |zero=>exact⟨Polynomial.C (rJ s A)+Polynomial.X*Polynomial.C (rJ s B),by compute_degree!,by simp[rH];intro;ring⟩
 |succ k ih=>
  let w (j:b9 2):∃p:RP,p.natDegree<=k+1/\∀t,p.eval t=rJ s (rF j<|(M t)^[k]<|A+C t*B):=by let⟨q,h,e⟩:=ih<|s+Finsupp.single j 1;exact⟨Polynomial.C (s j+1:R)*q,(pK ..).t h,by simp[e,coeff_pderiv,Mc]⟩
  let⟨p,h,u⟩:=w 0;let⟨q,g,z⟩:=w 1;use p+Polynomial.X*q,(pI ..).t (eO zR ((pG ..).t (by rw[pD];omega)));simp[u,z,ia,M,rH]
lemma VY{a:St->F4->LB}(H:Slope.Frm a m v D)(hk:d<=1)(G:σ->V)(hd:∀i,(M<|m i)^[d+1] (S (v i) G)=0) (e):∃A B:V,(∀j,S (v<|a e j) G=A+C (m<|a e j)*B)/\∀t,(M t)^[d+1] (A+C t*B)=0:=by
 let w:=m∘a e;let y r:=S (v<|a e r) G;let B:=C (w 1-w 0)⁻¹*(y 1-y 0);let A:=y 0-C (w 0)*B;let q:∀j,y j=A+C (w j)*B:=by intro j;simp only[A,B,y,S,Mu,<-Sd,<-Sa];refine Sc rfl λk _=>?_;let E:=dj (rI.1 (H.w k) e) ((H.T e).ne zF) j;change v (a e j) k=v (a e 0) k+(w j-w 0)/(w 1-w 0)*(v (a e 1) k-v (a e 0) k) at E;rw[E];simp only[DQ,fy,fJ,mS];ring
 let he (t:R):(M t)^[d+1] (A+C t*B)=0:=by apply r0;intro s;let⟨p,dg,z⟩:=VV A B (d+1) s;let u:p=0:=pN _ (H.T e) (λj=>by change p.eval (w j)=0;rw[z,<-q];exact (cA _<|hd _).t<|rZ _) (by rw[cf];omega);rw[rZ,<-z,u,pM]
 exact⟨A,B,q,he⟩
end FL.FR.Mm
end
namespace FL.FR.Slope
open Mm Polynomial
variable{St LB σ:Type*}[fT σ]
def n(m h:LB->R)(v:LB->σ->R)(d _D:N)(trg:LB->R->R):=∃G:σ->V,(∀i,(M<|m i)^[d+1] (S (v i) G)=0)/\∀i x,trg i x=va (S (v i) G) (x,m i*x+h i)
def AF(o)(X:St->R×R)(m h)(v:LB->σ->R)(D):=∀f g,Af o X m f g->n m h v 1 D (λi x=>f i+g i*x)
def r(o:St->F4->LB)(m h)(v:LB->σ->R)(D):=∀f∈rr o m,n m h v 0 D<|λi _=>f i
variable{o:St->F4->LB}{m h:LB->O}{v:LB->σ->O}{D:N}
end FL.FR.Slope
section
open MvPolynomial
namespace FL.FR.Mm
variable{σ:Type*}
open MeasureTheory
lemma h(p):CT<|va p:=by apply p.continuous_eval.cp<|?_;fun_prop
lemma m(r):CT<|wG r:=by unfold wG;fun_prop
lemma v(r):fM<|c r:=fL Cc zg
end FL.FR.Mm
end
section
open MeasureTheory
namespace FL.FR
namespace TV
open Mm
open Sw (OF)
variable{C M a ρ ε:O}
def BD(C)(q:RP):=q.natDegree<=2/\∀j≤2,|q.coeff j|<=C
abbrev A(C):=↥(cB (0:b9 3->R) C)
def BD.p{q:RP}(hq:BD C q):A C:=⟨λj=>q.coeff j.1,by rw[mB,dz];exact (Pn<|(An _).t<|hq.2 0 zF).2<|λj=>hq.2 _<|nL j.2⟩
def PY(v:A C)(x:R):R:=∑j:b9 3,v.1 j*x^j.1
lemma BD.eval{q:RP}(Q:BD C q)(x):PY Q.p x=q.eval x:=by rw[pR<|Nat.lt_succ_iff.2 Q.1];tauto
lemma cv(C):CT<|λw:A C×R=>PY w.1 w.2:=continuous_finsetSum _ λj _=>((nY j).cp<|continuous_subtype_val.cp eV).mul zg
def FI(Ω:cN t)(M):=∀z∈Ω,‖z‖<M
lemma fD(r):FI (c r)<||r|+1:=λz Z=>let⟨h1,h2⟩:|z.1|<=|r|/\|z.2|<=|r|:=(by change 0<r^2-z.1^2-z.2^2 at Z;rw[<-fS,<-fS];constructor<;>nlinarith);by grind[lJ,na]
end TV
namespace Section
open Mm TV
variable{St LB σ:Type*}
def fo(m h:R):=-m*h/(1+m^2)
def F(m h:R):=h^2/(1+m^2)
def rn(L t:R):=16*(1+L^2)*t^2
def D(a:St->F4->LB)(i)(e):=∃r,a e r=i
structure GD[fT St][fT LB](a:St->F4->LB) (X:St->O×O)(m h:LB->O)(L sep ρ t c:O)(R:N):Prop where
 n:CJ a X m h
 p:0<R
 bD:∀e,(X e).1^2+(X e).2^2<=3
 b:∀i,|m i|<=L
 QK:∀e r s,r≠s->sep<=|m (a e r)-m (a e s)|
 H:∀i j,i≠j->#(jS.filter λe=>D a i e/\D a j e)<=2
 WJ:∀i,F (m i) (h i)<ρ^2
 w:∀i x,|x-fo (m i) (h i)|<=3*t->c*R<=(#(jS.filter λe=>D a i e/\|(X e).1-x|<=t):O)
 WK:(#(jS.filter λi=>ρ^2-rn L t<=F (m i) (h i)):O)<=c*R/10
end Section
namespace Sw
open Ay RD
variable{ι:Type*}{F:cC ι}{L a δ:O}{S:PH L a δ}{B:RD S}{D:S.Data}{G:SH D.t}{P:B.Ph D}{Y:ι->Vw}{d:N}{v:B.d d}{w:Vw}{J K:N}
structure Ct(P:B.Ph D)(G:SH D.t) where
 K:N
 PG:rD P.A<=K
 ρ:R
 t:R
 c:R
 Vk:0<ρ
 we:1<=ρ^2
 uR:ρ^2<=2
 A:0<t
 HO:t<=1/2
 Dy:0<c
 PL:Mg L t<=1
def ba(w:Vw)(G:SH D.t)(B)(K):=(w.y B K).filter<|λp=>B.H G w.j p.1
lemma mD{p}:p∈ba w G B K↔p∈w.y B K/\B.H G w.j p.1:=mf
lemma Sv.bL(s:Sv P G F Y)(K):Lf (λi=>(#(ba (Y i) G B K):O)/((Y i).R:O)^2) F<|N2 0:=Sz (.fa λ_=>zB) (.fa λ_=>dv (by rw[gs];exact Cl.2<|cI _ (λp h=>mf.2 ⟨Mn.1 (mD.1 h).1,(mD.1 h).2⟩) zF)<|sN _)<|s.s K
namespace Ct
variable(A:Ct P G)
section
variable(w:Vw)
def di(l):=ru (B.SP l)<|w.c P l
def Ba:=(w.A G B A.K).filter λl=>|di (P:=P) w l-A.ρ^2|<=Mg L A.t
def dm(l):=(ba w G B A.K).filter<|B.x l
def V:=(w.A G B A.K).filter λl=>A.c*w.R<#(A.dm w l)
def e:=(w.A G B A.K).filter λl=>di (P:=P) w l<A.ρ^2/\l∉A.V w
def ks:=(w.y B A.K).filter λp=>B.se D p/\Bz (w.s P p)<=A.ρ^2+Mg L A.t/\∀r,B.o p r∈A.e w
variable{w}
lemma Mb{l}:l∈A.Ba w↔l∈w.A G B A.K/\|di (P:=P) w l-A.ρ^2|<=Mg L A.t:=mf
lemma j{l}:l∈A.e w↔l∈w.A G B A.K/\di (P:=P) w l<A.ρ^2/\l∉A.V w:=mf
lemma mv{l}:l∈A.V w↔l∈w.A G B A.K/\A.c*w.R<#(A.dm w l):=mf
lemma T{p}:p∈A.ks w↔p∈w.y B A.K/\B.se D p/\Bz (w.s P p)<=A.ρ^2+Mg L A.t/\∀r,B.o p r∈A.e w:=mf
abbrev lV{l}(hl:l∈A.e w):=(MA.1 (A.j.1 hl).1).1
lemma vD(s:Sv P G F Y):Lf (λi=>(#(A.V<|Y i):O)/(Y i).R) F<|N2 0:=by
 let h:=((s.bL A.K).cm 4).div_const A.c;rw[rx,zd] at h;apply Sz (.fa λ_=>zB) _ h;apply f1 s.q;intro i H;let hc:=A.Dy;let w:=Y i;let q:(#(A.V w):O)*(A.c*w.R)<=4*(#(ba w G B A.K):O):=by rw[<-nE,<-sK];exact(su<|λl L=>(A.mv.1 L).2.le).t<|Ov (ba w G B A.K) _
 field_simp;nlinarith
end
def rol(w)(p:A.ks w)(r):=(⟨B.o p.1 r,(A.T.1 p.2).2.2.2 r⟩:A.e w)
def X(w)(p:A.ks w):=w.s P p.1
def m(w)(l:A.e w):=B.SP l.1
def h(w)(l:A.e w):=w.c P l.1
def Fe(w)(v:B.d d)(l:A.e w):=v l.1
lemma q(w):CJ (A.rol w) (A.X w) (A.m w)<|A.h w:=λp r=>w.T P<|B.iA p.1 r
lemma Cs{p}{l}:Section.D (A.rol w) l p↔B.x l.1 p.1:=by
 constructor
 ·rintro⟨r,rfl⟩;exact B.iA ..
 rintro⟨r,h⟩;use r,pa h
abbrev nD{p}(h:p∈A.ks w):=show Bz _<=3 from let⟨_,_,x,_⟩:=A.T.1 h;x.t<|by grind[A.uR,A.PL]
def gd(w)(l)(x):=jS.filter λp:A.ks w=>Section.D (A.rol w) l p/\|(A.X w p).1-x|<=A.t
lemma Ei{l}{x}(V:FS B.n)(v:∀p∈V,p∈w.y B A.K/\B.se D p/\B.x l.1 p/\|(w.s P p).1-x|<=A.t/\Bz (w.s P p)<=A.ρ^2+Mg L A.t):#V<=#(A.gd w l x)+#(A.dm w l.1)+(#(A.Ba w)+#(A.V w))*2:=by
 let T:=(A.Ba w∪A.V w)\A.e w;let H:=λj=>V.filter<|B.x j;let W:=(A.gd w l x).image po;let f:V⊆W∪A.dm w l.1∪T.biUnion H:=by
  intro p q;let⟨Q,U,u,k,K⟩:=v p q;by_cases h:p∈A.ks w;·exact mU _<|mU _<|mG.2 ⟨⟨p,h⟩,mf.2 ⟨j1 _,A.Cs.2 u,k⟩,rfl⟩
  by_cases b:B.H G w.j p.1;·exact mU _<|ur _<|mf.2 ⟨mD.2 ⟨Q,b⟩,u⟩
  let⟨r,hk,hm⟩:=((λf=>(by
   let⟨r,q⟩:=not_forall.1<|λh=>f<|A.T.2 ⟨Q,U,K,h⟩;refine⟨r,q,?_⟩;let a:=MA.2 ⟨P.y.c U _,(p,r),rfl,Q,b⟩;by_cases d:B.o p r∈A.V w;·exact ur _ d
   apply mU _<|A.Mb.2 ⟨a,?_⟩;rw[Ao<|cT.2<|lN λh=>q<|A.j.2 ⟨a,h,d⟩,e6,Ad];exact(DU<|w.T P<|B.iA p r).t K:∃r,B.o p r∉A.e w/\B.o p r∈A.Ba w∪A.V w)) h);exact ur _<|j9.2 ⟨_,zG,mf.2 ⟨q,B.iA p r⟩⟩
 apply(CL f).t;apply(j7 ..).t;refine aa zG ?_;let i (j)(hj:j∈T):#(H j)<=2:=let n:l.1≠j:=zG;B.IC n _ zG;apply kx.t;apply(su i).t;rw[sK,sQ];grind
def y(w):=Section.GD (A.rol w) (A.X w) (A.m w) (A.h w) L a A.ρ A.t A.c w.R
lemma VQ(w)(Z:0<w.R)(U:∀p:B.n,Bz (w.s P p)<=3->p∈w.y B (rD P.A))(H:(#(A.Ba w):O)<=A.c*w.R/10)(Q:(#(A.V w):O)<=A.c*w.R) (S:∀l∈w.A G B A.K,∀x:O,|x|<=5->∃V:FS B.n,10*A.c*w.R<=#V/\∀p∈V,B.se D p/\B.x l p/\|(w.s P p).1-x|<=A.t):A.y w:=by
 refine⟨A.q w,Z,λp=>A.nD p.2,λl=>B.sB _,λp r s h=>P.w.t p.1 p.1 h,?_,λi=>(A.j.1 i.2).2.1,?_,?_⟩
 ·intro l j h;let V:=jS.filter<|λp:A.ks w=>Section.D (A.rol w) l p/\Section.D (A.rol w) j p;let q:=B.IC (l:=l.1) (k:=j.1) (λe=>h<|pa e) (V.image po) (by intro p v;obtain⟨b,u,rfl⟩:=mG.1 v;exact⟨A.Cs.1 (mf.1 u).2.1,A.Cs.1 (mf.1 u).2.2⟩);rwa[kr _ pr] at q
 ·intro l x X;have T:|x-nT (B.SP l.1) (w.c P l.1)|<=3*A.t:=by simpa only[m,h,Section.fo,nT,neg_mul] using X
  obtain⟨W,d,_⟩:=A.j.1 l.2;let u:=UF<|d.le.t A.uR;obtain⟨V,c,C⟩:=S _ W x<|c1.2 (by constructor<;>linarith only[A.HO,c1.1 T,c1.1 u]);change A.c*w.R<=(#(A.gd w l x):O);let z:=Cl (α:=O)|>.mpr (by
   apply A.Ei;intro p v;obtain⟨K,t,J⟩:=C p v;let q:Bz (w.s P p)<=A.ρ^2+Mg L A.t:=(by rw[Ll<|w.T P t];apply Aa d.le<|(MM (Aa LR<|fS.2<|(B.sB _).t<|LA L) (fS.2<|((aL _ x _).t<|(Aa J T).tq zQ).t<|LA<|4*A.t) (sN _) zB).tq<|by unfold Mg;ring);let e:=U p<|q.t (by linarith only[A.uR,A.PL]);exact⟨Mn.2<|bm (NM _ A.PG)<|Mn.1 e,K,t,J,q⟩);push_cast at z;linarith only[z,c,by obtain⟨h,_,q⟩:=A.j.1 l.2;exact lN<|λf=>q<|A.mv.2 ⟨h,f⟩,H,Q,CN (α:=O) #(A.Ba w)]
 ·apply Ln _ H;apply Cl.2;apply cI po _ pr.injOn;intro l W;obtain⟨K,t,_⟩:=A.j.1 l.2;have e:A.ρ^2-Mg L A.t<=di (P:=P) w l.1:=(mf.1 W).2;exact A.Mb.2 ⟨K,c1.2 ⟨zb,zb⟩⟩
end Ct
lemma Sv.WB{Y}(s:Sv P G U Y)(Z:B.RT)(y:∀i,(Y i).R=i)(K)(k:rD P.A<=K):∃A:Ct P G,A.K=K/\Uq λi=>A.y<|Y i:=by
 let⟨C,Q,u⟩:=s.uN Z K;let⟨c,hc',S⟩:=s.el Z K;let⟨t,v,q,T,_,m,H,r,h,a⟩:=Km (λi=>(Y i).A G B K) (λi=>Ct.di (P:=P)<|Y i) (zL:0<16*(1+L^2)) (zL:0<c/100) Q (by simpa only[y] using u);let A:Ct P G:=⟨K,k,v,t,c*t/10,H,r,h,q,T,zL,m⟩;refine⟨A,rfl,?_⟩;filter_upwards[s.q,show Uq λi=>∀p:B.n,Bz ((Y i).s P p)<=3->p∈(Y i).y B (rD P.A) by refine f2 s.q (s.A 4 1 zo) λi r a=>?_;intro p hp;let hs:‖(Y i).s P p‖<=2:=LQ ((nq _).t zG) zW;let h:l1 ((Y i).s P p)<=(4:N):=(HR _).t zG;let H:‖(Y i).s P p-(Y i).w P p‖<=1:=(nR _).t<|a.m p (.inr h);rw[norm_sub_rev] at H;let q:‖(Y i).w P p‖<=3:=(e6.1<|nN _ _).t zb;exact Mn.2<|Sk r q,a,S t q zb,(A.vD s).ev<|gx A.Dy] with i V p w hV d;refine A.VQ _ V p ?_ ((Di (zL:0<((Y i).R:O))).1<|lF d) ?_
 ·change(#(A.Ba<|Y i):O)<=c*t/10*(Y i).R/10;rw[y];exact w.tq zQ
 ·grind
namespace Ct
variable(A:Ct P G)
def lT(w):=ba w G B A.K∪(A.V w).biUnion λl=>w.t A.K l
lemma OA(s:Sv P G F Y)(Z:B.RT):Lf (λi=>(#(A.lT<|Y i):O)/((Y i).R:O)^2) F<|N2 0:=by let h:=(s.bL A.K).add<|(A.vD s).mc ((2*EZ L A.K A.K+1:N):O);rw[rq,za] at h;apply Sz (.fa λ_=>zB) _ h;apply f1 s.q;intro i H;apply(dv (Cl|>.mpr ((j7 ..).t<|nA (kx.t<|by simpa using su<|λl _=>IK Z l H A.K) _:#(A.lT<|Y i)<=#(ba (Y i) G B A.K)+#(A.V<|Y i)*((2*EZ L A.K A.K+1)*(Y i).R))) zF).tq;grind
section
variable{p:B.n}(hn:p∈w.y B A.K)(hp:Bz (w.s P p)<A.ρ^2)(hh:p∉A.lT w)
include p hn hp hh
abbrev kp(r)(hl:B.lV D<|B.o p r):=A.j.2 ⟨MA.2 ⟨hl,(p,r),rfl,hn,λh=>hh<|mU _<|mD.2 ⟨hn,h⟩⟩,(DU<|w.T P<|B.iA p r).tl hp,λh=>hh (ur _ (j9.2 ⟨_,h,mh.2 ⟨hn,B.iA ..⟩⟩))⟩
abbrev mr(hc):=A.T.2 ⟨hn,hc,hp.le.t<|AR<|by unfold Mg;bound,λr=>A.kp hn hp hh r<|P.y.c hc _⟩
end
abbrev OC(w)(p:A.ks w):=(A.T.1 p.2).2.1
end Ct
def Bm{E}[fU E](z)(r)(x:E):=(uP 0<|r-u4 x z:R)
lemma bz{E}[fU E](z:E){r}(h:0<r):0<Bm z r z:=by simp[Bm,h]
lemma bU{E}[fU E]{z x:E}{r:R}:0<Bm z r x↔u4 x z<r:=by simp[Bm]
lemma cb{E}[fU E](z:E)(r:R):CT<|Bm z r:=by unfold Bm;fun_prop
lemma CB{f}{M}(hM:0<=M)(h:∀p,|f p|<=M)(p):|B.BZ f p|<=M:=by grind[BZ]
end Sw
section
open Ay
namespace RD
variable{L a δ:O}{S:PH L a δ}(B:RD S)(D:S.Data){d:N}(v:B.d d)
def rk(f:(F4->b9 d->R)->R):Ix->R:=B.BZ<|λp=>if B.se D p then f<|v∘B.o p else 0
structure ak:Prop where
 y:∃C:R,0<C/\∀l,∀j,|v l j|<=C
 ks:∀f:(F4->b9 d->R)->R,CT f->∃c:R,Hm (B.rk D v f) c/\((∀x,0<=f x)->∀p,B.se D p->0<f (v∘B.o p)->0<c)
def G:Prop:=∀p,B.se D p->∀j,DT (B.SP∘B.o p) (λr=>v (B.o p r) j)=0
def SN:Prop:=∀θ:b9 d->R,(∀l,B.lV D l->∑j,v l j*θ j=0)->θ=0
end RD
end
namespace Sw
open Ay RD
variable{ι:Type*}{F:cC ι}{L a δ:O}{S:PH L a δ}{B:RD S}{D:S.Data}{G:SH D.t}{P:B.Ph D}{Y:ι->Vw}{d:N}{v:B.d d}{w:Vw}{J K:N}
abbrev Lv(B:RD S)(D):={l:B.W//B.lV D l}
abbrev VL(B:RD S)(D):={p:B.n//B.se D p}
def VC(D)(v:B.d d)(l:Lv B D):=(v l.1:b9 d->R)
def SP(B:RD S)(D)(l:Lv B D):=B.SP l.1
def vR(P:B.Ph D)(p:VL B D)(r:F4):Lv B D:=⟨B.o p.1 r,P.y.c p.2 r⟩
def Vw.m(w:Vw)(G:SH D.t)(B:RD S)(K:N):FS<|Lv B D:=kl _<|w.A G B K
lemma ME{l}:l∈w.m G B K↔l.1∈w.A G B K:=km
end Sw
namespace Section
open Mm TV
section
variable{ρ m h:O}{p q:RP}{LB:Type*}[fT LB]
abbrev J(LB:Type*):=LB->RP
end
section
variable{St LB σ:Type*}
section
variable[fT σ]{m h:LB->O}{v:LB->σ->O}{a:St->F4->LB}{X:St->O×O}{d:N}
lemma g(b:σ->R):S b 0=0:=by simp[S]
lemma u(b:σ->R)(G H):S b (G+H)=S b G+S b H:=by simp[S,MD,Sa]
lemma pj(b:σ->R)(z:R)(G):S b (z•G)=MvPolynomial.C z*S b G:=by simp[S,<-r2,Mu];grind
lemma Vu(l)(n):(M l)^[n] 0=0:=by induction n with
 |zero=>rfl |succ n ih=>simp[M,ih]
lemma x(l)(n)(p q):(M l)^[n] (p+q)=(M l)^[n] p+(M l)^[n] q:=by induction n with |zero=>rfl |succ n ih=>simp[ia,ih,P]
def l(m h:LB->R)(v:LB->σ->R)(d:N):fG R<|J LB where
 carrier:={q|∃G:σ->V,(∀i,(M<|m i)^[d+1] (S (v i) G)=0)/\∀i,line (m i) (h i) (S (v i) G)=q i}
 zero_mem':=⟨0,by simp[g,Vu],by simp[g]⟩
 add_mem':=by
  intro p q⟨G,hd,he⟩⟨H,hu,hf⟩;refine⟨G+H,?_,?_⟩
  ·intro i;rw[u,x,hd i,hu i,cP]
  ·intro i;simp[u,fy,he,hf]
 smul_mem':=by
  intro z p⟨G,hd,he⟩;refine⟨z•G,?_,?_⟩
  ·intro i;rw[pj,λl n z p=>(by induction n with |zero=>rfl |succ n ih=>simp[ia,ih,dM]:(M l)^[n] (MvPolynomial.C z*p)=MvPolynomial.C z*(M l)^[n] p),hd i,rx]
  ·intro i;rw[pj,fJ,he];simp[line,pS,qw]
lemma iD{p}(P:p∈l m h v d)(i):(p i).natDegree<=d:=by let⟨G,D,e⟩:=P;rw[<-e];exact Ld (D i) _
def Vd(a)(X:St->R×R)(m)(q:J LB):=IQ a m λe r=>(q<|a e r).eval (X e).1
lemma LW{p}(P:p∈l m h v d)(_hd:d<=1):Slope.n m h v d 2<|λi x=>(p i).eval x:=by let⟨G,u,e⟩:=P;exact⟨G,u,λi x=>by dsimp only;rw[<-e,K]⟩
lemma Vd.b{p q}(P:Vd a X m p)(Q:Vd a X m q):Vd a X m<|p-q:=λe=>by dsimp only;rw[show (λr=>((p-q) _).eval _)=(λr=>(p<|a e r).eval (X e).1)-λr=>(q<|a e r).eval (X e).1 by funext r;simp,mS,P e,Q e,bZ]
def k(f g:R):RP:=Polynomial.C f+Polynomial.C g*Polynomial.X
lemma Ks(f g x):(k f g).eval x=f+g*x:=by simp[k]
variable[fT LB]{ρ:O}
def y(q:J LB):Prop:=∃i,∃j:b9 3,|(q i).coeff j.1|=1
lemma OZ{q:J LB}(d:∀i,(q i).natDegree<=2)(Q:q≠0):∃z:R,(∀i,BD 1<|(z•q) i)/\y (z•q):=by
 let⟨i,h⟩:=uY.1 Q;let f:LB×b9 3->R:=λw=>|(q w.1).coeff w.2.1|;let j:b9 3:=⟨(q i).natDegree,zG⟩;let p:0<f (i,j):=f0.2<|p3.2 h;let⟨w,_,W⟩:=(jS:FS _).a0 f ⟨(i,j),j1 _⟩;let s:=p.te<|W _<|j1 _;refine⟨(f w)⁻¹,?_,w.1,w.2,?_⟩;·exact λl=>⟨(pX ..).t<|d l,λk hk=>by rw[qw,pU,sQ,Am,ao<|eZ.2 s,eW s,mo];exact W (l,⟨k,zR⟩)<|j1 _⟩
 ·rw[qw,pU,sQ,Am,ao<|eZ.2 s];grind
end
def f(c:A 1):RP:=∑j:b9 3,Polynomial.C (c.1 j)*Polynomial.X^j.1
lemma a(c)(x):(f c).eval x=PY c x:=by simp[f,PY,p4]
def Rs(t b):=∀p:RP,p.natDegree<=1->∀j:b9 3,|p.coeff j.1|=1->∀x y:O,|x|<=2->|y|<=2->t<=y-x->b<=|p.eval x|∨b<=|p.eval y|
lemma T{t}(T:0<t):Rs t<|t/8:=by
 intro p d j c x y X Y e;by_contra! h;let w (a:R):p.eval a=p.coeff 0+p.coeff 1*a:=by rw[pR<|show p.natDegree<2 by omega];simp[jW]
 let B:|p.coeff 1| *t<t/4:=by apply (mulL e<|An<|p.coeff 1).tl;rw[<-ao<|T.te e,<-Am,show p.coeff 1*(y-x)=p.eval y-p.eval x by rw[w,w];ring];exact(AS ..).tl zb
 let q:|p.coeff 1|<1/4:=eM (by linarith) T.le;let m:|p.coeff 0|<1:=by rw[show p.coeff 0=p.eval x-p.coeff 1*x by rw[w];ring];apply (AS ..).tl;rw[Am];linarith[(c1.1 X).1,(c1.1 Y).2,mulR q.le<|An x]
 fin_cases j<;>simp[p5<|show p.natDegree<2 by omega] at c<;>linarith
lemma c(L){t}(ht:0<t):0<rn L t:=by unfold rn;positivity
end
section
variable{St LB:Type*}{a:St->F4->LB}{X:St->O×O}{m h:LB->O}{q:J LB}{L sep ρ t c b:O}{R:N}
def o(L sep b:O):=sep*b/(4*L)
section
variable(hL:0<L)(hs:0<sep)(hb:0<b)
include hL hs hb
lemma s{u v w x y z}(hu:sep<=|u|)(hv:|v|<=2*L)(hw:|w|<=2*L)(hx:b<=|x|)(he:u*x+v*y+w*z=0):o L sep b<=|y|\/o L sep b<=|z|:=by
 by_contra! hh;let hh'(l f:O)(hl:|l|<=2*L)(hf:|f|<o L sep b):|l*f|<sep*b/2:=by rw[Am];apply LL<|mulR hl<|An _;apply lt_of_lt_of_eq<|mul_lt_mul_of_pos_left hf zL;unfold o;field_simp;norm_num
 let hx':sep*b<=|u*x|:=by rw[Am];exact MM hu hx hb.le<|An _
 rw[show u*x=-(v*y+w*z) by linarith,eI] at hx';grind[hx'.t (aA ..),hh' v y hv hh.1,hh' w z hw hh.2]
lemma Wt{u w}(U:∀j,|u j|<=L)(g:∀i j,i≠j->sep<=|u i-u j|)(e:DT u w=0)(r)(H:b<=|w r|):∃j,r≠j/\o L sep b<=|w j|:=by
 obtain⟨i,j,A,C,D⟩:∃i j:F4,i≠j/\r≠i/\r≠j:=by fin_cases r<;>decide
 let d(i j:F4):|u i-u j|<=2*L:=(AS ..).t zG;let I:=SZ.1<|f0.1<|hs.te<|g 0 1 zF;rcases s hL hs hb (g i j A) (d j r) (d r i) (x:=w r) (y:=w i) (z:=w j) H (by rw[dj e I r,dj e I i,dj e I j];field_simp;ring) with h|h;·exact⟨i,C,h⟩
 ·exact⟨j,D,h⟩
end
def Cz(q:J LB)(b)(i):=∃x:O,|x|<=2/\b<=|(q i).eval x|
def G[fT St](a)(X:St->O×O)(q:J LB)(b)(i):=jS.filter λe=>D a i e/\b<=|(q i).eval (X e).1|
def AO[fT LB](q)(b)(i:LB):=jS.filter λj=>i≠j/\Cz q b j
variable[fT St][fT LB]
namespace GD
variable(H:GD a X m h L sep ρ t c R)
include H
lemma x(e):|(X e).1|<=2:=by grind[LQ,sa,H.bD e,sN (X e).2]
end GD
end
variable{St LB σ:Type*}[fT σ]{m h:LB->O}{v:LB->σ->O}{a:St->F4->LB}{X:St->O×O}{I:FS LB}{d R:N}{ρ ε:O}
def e(I:FS LB)(q:I->RP)(i):=if hi:i∈I then q ⟨i,hi⟩ else 0
lemma W(q)(i):e I q i.1=q i:=by simp[e]
end Section
namespace Sw
open Ay RD
section
variable{L a δ:O}{S:PH L a δ}{B:RD S}{D:S.Data}{G:SH D.t}{P:B.Ph D}{d:N}{v:B.d d}{w:Vw}{J K:N}
namespace Ct
variable(A:Ct P G){ε:O}{k:N}
def F(w)(p:A.ks w)(r):=(vR P ⟨p.1,A.OC w p⟩ r:Lv B D)
def Nv(w)(v:B.d d):=¬Slope.AF (A.rol w) (A.X w) (A.m w) (A.h w) (A.Fe w v) 2\/¬Slope.r (A.rol w) (A.m w) (A.h w) (A.Fe w v) 2
lemma fe(w:Vw)(V:B.G D v)(j:b9 d):(λl=>A.Fe w v l j)∈rr (A.rol w) (A.m w):=λp=>V p.1 (A.OC w p) j
end Ct
end
variable{ι:Type*}{F:cC ι}
section
variable{L a δ:O}{S:PH L a δ}{B:RD S}{D:S.Data}{G:SH D.t}{P:B.Ph D}{Y:ι->Vw}{d:N}{v:B.d d}{w:Vw}{J K:N}
def bV(ν:N->N)(n:N):Vw:=⟨0,n,ν n⟩
def OI(P:B.Ph D)(w:Vw)(h:0<P.scl w.q w.R)(ho:P.c w.q=0):Bl S B.o (w.s P) B.SP where
 scl n:=P.w.scl n*P.scl w.q w.R;e n:=MP (P.w.e n) h;A:=xS<|P.w.A.mc<|P.scl w.q w.R
 y:=P.w.y;Hz:=P.w.Hz;Vt:=P.w.Vt;z:=P.w.z;i:=P.w.i;c:=P.w.c;bE:=P.w.bE;j:=P.w.j;Spl:=P.w.Spl;T:=P.w.T;q p:=by rw[Vw.s,Ph.g,ho,bZ];exact ((P.w.q p).const_smul _).aw (.fa λn=>by ext<;>simp only[my,lj,l2,sQ,<-eC,div_div])
 SP:=P.w.SP
namespace Ct
variable(A:Ct P G)
def bw(w:Vw)(h:0<P.scl w.q w.R)(ho:P.c w.q=0):Bl S (A.rol w) (A.X w)<|A.m w:=(OI P w h ho).r (uO _) (uO _) (A.rol w)<|λ_ _=>rfl
end Ct
variable{α:Type*}
def GV:cC<|N×N:=(aT:cC N).curry U
def mV(ν:N->N)(x:Τ):Vw:=⟨x.2.2,x.1,ν x.1⟩
open Mm
lemma Wo{r}{z:Pt}(Z:z∉c r):wG r z=0:=mq<|lN Z
def sG(ρ)(q:RP)(z:Pt):=u5 (wG ρ z)*q.eval z.1
abbrev sO{r}{z}(q)(Z):=(by rw[sG,Wo Z,u6,rq]:sG r q z=0)
def PA(ρ)(b:TV.A 1)(z:Pt):=u5 (wG ρ z)*TV.PY b z.1
lemma pE(r){q:RP}(h:TV.BD 1 q):PA r h.p=sG r q:=by grind[PA,h.eval,sG]
lemma ck(r):CT<|uC<|PA r:=((m r).cp eQ).sqrt.mul<|(TV.cv 1).cp (f:=λz:TV.A 1×Pt=>(z.1,z.2.1)) zg
lemma LG(r)(b):OF (PA r b)<||r|+1:=λz Z=>λz Z=>by rw[PA,Wo Z,u6,rq] z λH=>((TV.fD r) z H).neG Z
lemma gB(r):∃C:R,0<C/\∀q:RP,TV.BD 1 q->∀z,|sG r q z|<=C:=by
 let⟨C,c⟩:=(f5|>.prod (iC (0:Pt)<||r|+1)).exists_bound_of_continuousOn (ck r).continuousOn;use uP 1 C,zF,λq h z=>?_;rw[<-pE _ h];rcases la ‖z‖<||r|+1 with Z|Z;·exact(c (h.p,z) ⟨MU _,by rwa[mB,dz]⟩).t (lX ..)
 simp[LG _ _ _ Z]
end
open Mm
lemma gC(r){ε}(e:0<ε):∃η:R,0<η/\∀q:RP,TV.BD 1 q->∀x y,u4 x y<=η->|sG r q x-sG r q y|<=ε:=by let⟨D,H,d⟩:=Metric.uniformContinuous_iff.1 (by apply HasCompactSupport.uniformContinuous_of_continuous _<|ck r;exact HasCompactSupport.of_support_subset_isCompact (f5 (X:=TV.A 1)|>.prod (iC (0:Pt)<||r|+1))<|λw W=>⟨MU _,by rw[mB,dz];exact lN λh=>W<|(LG r) _ _ h.le⟩:UniformContinuous<|uC<|PA r) ε e;use D/2,Hp H,λq h x y hxy=>?_;rw[<-pE _ h,<-Dq];exact(d (a:=(h.p,x)) (b:=(h.p,y))<|by rw[l3,f6];grind).le
end Sw
section
open Ay
namespace RD
variable{L a δ:O}{S:PH L a δ}(B:RD S)(D:S.Data){d:N}(v:B.d d)
def GN(z:B.n->F4->R)(q)(t)(ε):=(∀p:B.n,p.1∈Bx q t->B.se D p->‖DT (B.SP∘B.o p)<|z p‖<=ε)/\∀p u:B.n,p.1∈Bx q t->u.1∈Bx q t->∀r:F4,B.o p r=B.o u r->B.lV D (B.o p r)->|z p r-z u r|<=ε
def FN(C)(z:B.n->F4->R)(q)(t)(ε):=∃θ:b9 d->R,(∀j,|θ j|<=C)/\∀p:B.n,p.1∈Bx q t->∀r:F4,B.lV D (B.o p r)->|z p r-∑j,v (B.o p r) j*θ j|<=ε
def MC(J)(E:N->cN Ix)(P:N->Ix->Prop):=∀η:R,0<η->Uq λn=>(#((Bx (0,0)<|J*n).filter λq=>q∈E n/\¬P n q):R)<η*(n:R)^2
def RU:Prop:=∀K:R,0<K->∃C:R,0<C/\∀(J:N)(E:N->cN Ix)(z:N->B.n->F4->R),(Uq λn=>∀p r,|z n p r|<=K)->(∀t:N,∀ε:R,0<ε->MC J E (λn q=>B.GN D (z n) q t ε))->∀t:N,∀ε:R,0<ε->MC J E (λn q=>B.FN D v C (z n) q t ε)
end RD
end
namespace Sw
open Ay RD
variable{ι:Type*}{F:cC ι}
section
variable{L a δ:O}{S:PH L a δ}{B:RD S}{D:S.Data}{G:SH D.t}{P:B.Ph D}{Y:ι->Vw}{d:N}{v:B.d d}
section
variable{w:Vw}
section
variable{J K:N}
section
variable{ν η:N->N}{Q:N->Lv B D->RP}{ε C:O}{k:N}{θ:Τ->b9 d->O}
namespace Ct
variable(A:Ct P G)
def fld(ν)(Q:N->Lv B D->RP)(n)(p)(r):=(if h:B.lV D<|B.o p r then sG A.ρ (Q n ⟨_,h⟩)<|(bV ν n).s P p else 0:R)
abbrev Fb{n}{p}{r}(l:B.lV D _):=show A.fld ν Q n p r=_ from Dp l
end Ct
lemma nK(P:B.Ph D)(n:N){p q}{t}(h:p∈Bx q t):u4 (P.o 0 n p) (P.o 0 n q)<=‖P.A.toContinuousLinearMap‖*t/n:=by rw[de,Ph.o,Ph.o,<-Ss,<-mS,<-iS,uu,nr,na,Ao zB,<-eC];exact dv ((P.A.toContinuousLinearMap.a8 _).t<|mulL (il.2 h)<|Ng _)<|CN _
lemma nG:Lf k9 GV U:=o4.2 λ_ h=>o3.2 (.fa λ_=>h)
variable{α:Type*}{loc:α->Ix}{W:N->FS α}{V:Τ->FS α}{b:α->O}{c:O}{f:N->α->O}{m:Τ->O}
def vM(J)(u:Τ->R)(b:N×N):=aM 0 b.2 J λq=>u (b.1,b.2,q)
end
lemma eb{ε}(h:0<ε)(C):∃η:R,0<η/\C*η<=ε:=⟨ε/(|C|+1),zL,(mulR zG zB).tq<|dc _ zG⟩
end
def Ny(J)(u):=MC J (λ_=>qN) u
lemma ni{J}{u}:Ny J u↔∀ε:R,0<ε->Uq λn=>(#((Bx 0<|J*n).filter λq=>¬u n q):R)<ε*(n:R)^2:=by simp[Ny,MC,MU];rfl
end
lemma nI{J}{u w}(H:Ny J u)(h:Uq λn=>∀q∈Bx 0<|J*n,u n q->w n q):Ny J w:=ni.2 λe E=>f2 (ni.1 H e E) h λn p hw=>LL (Cl.2<|CL zG) p
abbrev Nt{J}{u:Τ->Prop}(h:∀t,Ny J<|λn q=>u (t,n,q)):=Et.2 λe E=>.fa λt=>ni.1 (h t) e E
variable{w:Vw}{J K:N}{ν η:N->N}{Q:N->Lv B D->RP}{ε C:O}{k:N}{θ:Τ->b9 d->O}
def vd(W:N->FS B.n)(t n)(q):=∀p:B.n,p.1∈Bx q t->p∉W n
lemma ay{W:N->FS B.n}(h:Lf (λn=>(#(W n):R)/(n:R)^2) U<|N2 0)(J t):Ny J<|vd W t:=by let H:=h.mc (((2*t+1)^2:N):R);rw[rq] at H;exact ni.2 λe E=>f2 (H.ev<|gx E) ((eG 0).fm UL)<|λn P hr=>by rw[Dd,<-cM,DI zB] at P;exact LL (Cl.2<|by apply(CL<|λq Q=>let u:=(mf.1 Q).2;by unfold vd at u;push d2 at u;let⟨p,v,h⟩:=u;exact j9.2 ⟨p,h,mX.1 v⟩).t;exact kx.t<|by simp[Cx,sQ]) P
lemma da{n t N}{p q}(hN:J+1<=N)(hn:t<=n)(Q:q∈Bx 0 (J*n))(P:p∈Bx q t):p∈Bx 0 (N*n):=by apply bm _<|ma P Q;nlinarith
end
lemma Ua{J}{E}[Zero E](S:E->Prop)(s:S 0)(R:Τ->E->O->Prop)(m:∀x a u w,u<=w->R x a u->R x a w)(h:∀e:O,0<e->∀ᶠ x in Ty J,∃a,S a/\R x a e):∃a:Τ->E,(∀x,S<|a x)/\∀e:O,0<e->∀ᶠ x in Ty J,R x (a x) e:=by
 let c (n:N):=1/((n:O)+1);let P (x:Τ)(n:N):=∃a,S a/\R x a (c n);let k (x:Τ):=n5 (P x) x.1;let a:=λx=>if ht:P x<|k x then ht.choose else 0;use a,λx=>?_,λe p=>?_
 ·unfold a;split;grind;grind
 let⟨n,q⟩:=c4 p;apply f2 (h (c n) zB)<|(TL J).ev<|EG n;intro x H X;let ht:=n4 (P:=P x) X H;rw[show a x=ht.choose from Dp ht];apply m x _ _ _ _ ht.bJ.2;exact Ln (one_div_le_one_div_of_le zB
 <|Aa (Cl.2<|n9 X H) LR) q.le
variable{L a δ:O}{S:PH L a δ}{B:RD S}{D:S.Data}{G:SH D.t}{P:B.Ph D}{Y:ι->Vw}{d:N}{v:B.d d}{w:Vw}{J K:N}{ν η:N->N}{Q:N->Lv B D->RP}{ε C:O}{k:N}{θ:Τ->b9 d->O}
namespace Ct
variable(A:Ct P G)
def Nk(ν)(Q)(v:B.d d)(K)(x:Τ)(a:b9 d->R)(e):=∀p:B.n,p.1∈Bx x.2.2 (K*x.1)->∀r:F4,B.lV D (B.o p r)->|A.fld ν Q x.2.1 p r-∑j,v (B.o p r) j*a j|<=e
end Ct
end Sw
section
open Ay
namespace RD
variable{L a δ:O}{S:PH L a δ}{D:S.Data}{G:SH D.t}{B:RD S}
structure AN(B:RD S){D:S.Data}(G:SH D.t) where
 A:B.RH G
 y:B.RT
 p:B.n
 el:B.se D p
 Tv:∀i j:F4,i≠j->¬RT.AI D p i j
 V:N->N
 Vg:∀j,j<=V j
 E:N->Ix->Prop
 ug:∀j,∃c:R,0<c/\Hm (λx=>GE<|E j x) c
 T:∀j x,E j x->∃q:B.n,q.1=x/\B.se D q/\¬B.H G (V j) x/\B.JT D q p (dY j)
namespace AN
variable(A:AN B G)
def w(i:F4):Vc:=(MH L a)⁻¹•B.vl D (B.o A.p i)
def m(i):=(B.SP<|B.o A.p i:R)
abbrev WD{i j}(h):=(by
 let p:=A.Tv i j h;let hu:=(mP S).bW;unfold RT.AI at p;let b:=(MH L a)⁻¹;let e (x y:Vc):Az (b•x) (b•y)=b*b*Az x y:=by simp[Az];ring
 rw[w,w,e];grind:Az (A.w i) (A.w j)≠0)
lemma e{i j}(h:i≠j):A.m i≠A.m j:=let e:a<=|A.m i-A.m j|:=B.g h;λH=>by rw[H,bf,aZ] at e;exact(S.pH 0).p.neG e
structure PR(q:N->Ix)(T:N->N):Prop where
 J:Lf T U aT
 c:∀j b C:N,Uq λn=>Wd (A.E j) (q n) (T n/(b+1)) C
def W(q)(T n):=n<=T/\∀j≤n,∀b≤n,∀C≤n,Wd (A.E j) q (T/(b+1)) C
lemma r{v}{F}(q:v->Ix)(T:v->N)(t:Lf T F aT)(w:∀j b C:N,∀ᶠ i in F,Wd (A.E j) (q i) (T i/(b+1)) C)(P:Ix->N->Prop) (H:∀q T,A.PR q T->Uq λn=>P (q n)<|T n):∀ᶠ i in F,P (q i)<|T i:=by
 let Q (n:N):∀ᶠ i in F,A.W (q i) (T i) n:=(t.ev<|EG n).a4<|(ef<|fI n).2 λj _=>(ef<|fI n).2 λb _=>(ef<|fI n).2 zB;by_contra e;choose u hu hu' using λn=>((not_eventually.1 e).a5<|Q n).exists;let p:A.PR (q∘u)<|T∘u:=by
  use o0.2 ?_,?_;·exact λk=>f1 ((EG k).fm UL) λn h=>h.t (hu' n).1
  ·exact λj b C=>f1 ((EG<|j+b+C).fm UL) λn h=>(hu' n).2 j zR b zR C zR
 grind[(H _ _ p).exists]
section
variable(P:Ix->N->Prop)(hp:∀q T,A.PR q T->Uq λn=>P (q n)<|T n)
include P hp
abbrev K(K):=show∀ᶠ t in Ty K,_ by apply A.r (λt:Τ=>t.2.2) (λt=>t.1) (TL K) _ P hp;intro j b C;let⟨_,c,m⟩:=A.ug j;apply Et.2;intro E e;exact(og zF).ev<|(Et.1<|Hm.Wi m c C K) E e
end
section
variable{A}{q:N->Ix}{T:N->N}{r:N->O}
lemma PR.o(h:A.PR q T)(H:Uq λn=>(T n:R)<=r n):Lf r U aT:=TA U H<|NL.cp h.J
end
def M(q)(t:R)(y):=(q+Oc (t•y):Ix)
lemma Uf(q){t:R}(T:0<t)(y:Vc)(b:N):M q t y∈Bx q (⌈((b:R)+1)*l1 y+2⌉₊*⌈t/(b+1)⌉₊):=by let k:=⌈t/(b+1)⌉₊;let C:=((b:R)+1)*l1 y+2;let B:(0:R)<(b:R)+1:=zG;let H:t<=k*((b:R)+1):=(Di B).1<|lC _;let K:(1:R)<=k:=let p:0<k:=zL;xF p;apply bo;rw[M,af,cM];let h:=Cu (iR (Oc<|t•y)-t•y)<|t•y;rw[ub,DP,ao T] at h;apply Ln _<|mulR (lC C)<|CN k;linarith[h,JI<|t•y,K,mulR H<|DS y]
variable{A}{q:N->Ix}{T:N->N}{r:N->O}
structure DW(A:AN B G)(q:N->Ix)(r:N->R)(y:Vc) where
 s:N->B.n
 c:N->N
 Gw:Lf c U aT
 P:Uq λn=>0<r n
 Ht:Uq λn=>A.E (c n)<|s n
 J:Uq λn=>((c n:R)+1)*((G.s<|A.V<|c n:R)+1)<=r n
 t:Lf (λn=>B.SL (q n) (r n)<|s n) U<|N2 y
lemma PR.s(h:A.PR q T)(u:Uq λn=>(T n:R)<=r n)(y):ct<|DW A q r y:=by let e:=λj n (p:B.n)=>A.E j p/\l1 (B.SL (q n) (r n) p-y)<=dY j;let t:=fun(j n:N)=>((j:R)+1)*((G.s<|A.V j:R)+1)<=r n/\∃p,e j n p;let w (j):Uq λn=>t j n:=((h.o u).ev<|EG _).a4 (by
  let e:=dP j;let⟨b,hb⟩:=c4 (show 0<dY j/8 by positivity);let l:=h.o u;filter_upwards[h.c j b<|⌈((b:R)+1)*l1 y+2⌉₊,u,l.ev<|eG 0,(To.1<|l.aB 8).2 _<|Hp e] with n u P H hsmall;let k:=⌈r n/(b+1)⌉₊;let⟨x,X,E⟩:=u k (by let v:(T n:R)<=k*((b:R)+1):=P.t<|(Di zL).1<|lC _;apply(Nat.div_le_iff_le_mul<|SU b).2;let h':=xF v;grind) _<|Uf (q n) H y b;let⟨p,V,_⟩:=A.T j x E;rw[<-V] at X E;use p,E,(let a:=q n;let c:=r n;let d:=H;(by
    let k:=⌈c/(b+1)⌉₊;let h:=ib X;rw[M,KY,cM,Nat.cast_ofNat] at h;let H:l1 (B.CP p-iR a-c•y)<=4*k+4:=by
     rw[f7];apply(Gz _ (iR p) _).t;apply(Aa (B.eE p)
     <|Gz _ _ _).t;rw[add_sub_add_left_eq_sub];apply(Aa LR<|Aa h<|JI _).t;grind
    rw[show B.SL a c p-y=c⁻¹•(B.CP p-iR a-c•y) by rw[Ss,iV d.bW,SL],DP,ao<|eZ.2 d,eW d];apply H.t;let hk:(k:R)<c/((b:R)+1)+1:=zB;grind:l1 (B.SL a c p-y)<=4/((b:R)+1)+8/c)).t ?_;grind);let⟨P,Q,v⟩:=sw t w;let p:=λn=>oK<|e (P n) n;let V:Uq λn=>e (P n) n<|p n:=v.m λn H=>oH (H (P n) LR).2;exact⟨⟨p,P,Q,(h.o u).ev<|eG 0,V.m<|λ_ H=>H.1,v.m<|λn H=>(H (P n) LR).1,Gx<|λU E=>f2 V ((To.1<|dZ.cp Q).2 _ E)<|λn H hn'=>by grind⟩⟩
variable{y:Vc}
lemma CR{x y e}{a:R}(Y:Lf y U<|N2 a)(E:Lf e U<|N2 0)(h:Uq λn=>|x n-y n|<=e n):Lf x U<|N2 a:=by
 let T:=Y.bn E;let t:=Y.add E;rw[bZ] at T;rw[cP] at t;apply tendsto_of_tendsto_of_tendsto_of_le_of_le' T t;·apply f1 h;grind
 ·apply f1 h;grind
namespace DW
variable(Z:DW A q r y)
lemma f:Uq λn=>¬B.H G (A.V<|Z.c n) (Z.s n)/\B.JT D (Z.s n) A.p (dY<|Z.c n):=f1 Z.Ht<|by grind[T]
abbrev o(i)(c):=show Lf _ U<|N2<|B.Ej D A.p i c from CR Tc (dZ.cp Z.Gw)
  (Z.f.m λ_ h=>(h.2 ..).le)
lemma l:Lf (λn=>dY<|A.V<|Z.c n) U<|N2 0:=dZ.cp<|TA U (.fa λ_=>A.Vg _) Z.Gw
lemma d:Lf (λn=>(G.s<|A.V<|Z.c n:R)/r n) U<|N2 0:=by
 refine Sz ?_ ?_<|(dx).cp Z.Gw;·apply f1 Z.P;bound
 ·apply f2 Z.P Z.J;intro n h hrn;rw[ca,DD h zL];linarith
include Z in
lemma k:Lf r U aT:=by apply TA U _<|NL.cp Z.Gw;apply f1 Z.J;intro n hn;change(Z.c n:R)<=r n;nlinarith
omit Z in
abbrev Fl(s)(h:Lf r U aT):=show Lf _ _ _ by apply CR Tc<|h.aB 1;apply f1<|h.ev<|eG 0;intro n H;rw[show(⌊s*r n⌋:R)/r n-s=((⌊s*r n⌋:R)-s*r n)/r n by field_simp,av,ao H];exact dv (c1.2 ⟨xS<|Int.lt_floor_add_one<|s*r n,xS<|Int.floor_le<|s*r n⟩) H.le
lemma e{s}(S:s≠0):Uq λn=>G.s (A.V<|Z.c n)<(⌊s*r n⌋).natAbs:=by let p:=(Fl s Z.k).abs;apply f2 (Z.d.eventually_lt p zG) Z.P;intro n H h;rw[av,ao h,div_lt_div_iff_of_pos_right h] at H;let p:=xF H;linarith
lemma n(i:F4){s}(S:s≠0):Uq λn=>let v:=A.y.A (Z.s n,i) ⌊s*r n⌋
   let l:=B.o (Z.s n) i
   |v.1-B.wx D l|<=dY (A.V<|Z.c n)/\|v.2-B.wy D l|<=dY (A.V<|Z.c n):=by
 apply f2 (Z.e S) Z.f;intro n p f;let e:=B.Ae G A.A.y A.y (i:=(Z.s n,i)) f.1 p.le;rcases la (0:ZZ) ⌊s*r n⌋with h|h;·exact(Int.natAbs_of_nonneg h)▸And.intro e.y e.c
 ·exact(show-(⌊s*r n⌋.natAbs:ZZ)=⌊s*r n⌋by omega)▸And.intro e.s e.q
def j(i)(s)(n):=(A.y.P (Z.s n,i) ⌊s*r n⌋:B.n)
lemma h(i)(s)(n):B.o (Z.j i s n) i=B.o (Z.s n) i:=A.y.p ..
lemma g(i)(s):Lf (λn=>B.SL (q n) (r n)<|Z.j i s n) U<|N2<|y+s•A.w i:=by
 by_cases h:s=0;·simp[h,j,RT.z,Z.t]
 apply(Z.t.add<|(Fl s Z.k).smul<|Tc.smul<|let X:=CR (Z.o i 1) Z.l<|(Z.n i h).m λ_ H=>H.1;let Y:=CR (Z.o i 2) Z.l<|(Z.n i h).m λ_ H=>H.2;X.a3 Y).aw;apply f2 (Z.e h) Z.P;intro n H hrn;have K:(⌊s*r n⌋:R)≠0:=by exact_mod_cast zR
 ext<;>simp[SL,CP,lj,l2,lZ,lP,k8,l0,sQ,j,RT.A,RT.t]<;>generalize (⌊s*r n⌋:R)=k at K⊢<;>field_simp<;>ring
end DW
end AN
end RD
lemma ds{x:Vc}(h:x≠0):0<AH x x:=by by_contra! h';apply h;unfold AH at h';ext<;>simp<;>nlinarith
lemma dL(s:R)(x y:Vc):AH (s•x) y=s*AH x y:=by simp[AH];ring
lemma dR(s:R)(x y:Vc):AH x (s•y)=s*AH x y:=by simp[AH];ring
def BY(x:Vc):R:=u5<|AH x x
lemma dN(x):0<=BY x:=Real.sqrt_nonneg _
lemma Rq(x):BY x^2=AH x x:=qs<|aN (mn _)<|mn _
lemma Lu(x:Vc):l1 x<=2*BY x:=by
 let e:|x.1|^2+|x.2|^2=BY x^2:=by grind[AH,Rq,sa]
 exact Aa (by nlinarith[e,dN x]:|x.1|<=BY x) (by nlinarith[e,dN x]:|x.2|<=BY x) |>.t zb
lemma KK(x):BY x<=l1 x:=by nlinarith[Rq x,(LA _).t<|DB x x,DS x]
lemma TD{i:Type*}{F}{x:i->Vc}{a}(X:Lf x F<|N2 a):Lf (λn=>BY<|x n) F<|N2<|BY a:=(tD X X).sqrt
lemma ea{α}(f:α->R)(h:∀t,{x|f x<=t}.Finite)(E:α->Prop)(e:∃x,E x):∃x,E x/\∀y,E y->f x<=f y:=by
 let⟨x,hx⟩:=e;let W:=(h<|f x).toFinset.filter E;let mem (y:α):y∈W↔f y<=f x/\E y:=by simp[W]
 grind[W.bY f zG]
namespace RD
variable{L a δ:O}{S:PH L a δ}
section
variable(B:RD S)
def DK(q)(p):=(BY<|B.CP p-iR q:R)
lemma ld(q){t}(T:0<t)(p):BY (B.SL q t p)=B.DK q p/t:=by rw[SL,λs x=>(by simp[BY,dL,dR,<-mA,<-sq,Real.sqrt_mul<|sN _,Real.sqrt_sq_eq_abs]:BY _=|s| *BY x),ao zB,iq];rfl
lemma dX{q}{t}{p}(h:B.DK q p<=t):p.1∈Bx q ⌈2*t+2⌉₊:=bo (by rw[iS];apply Ln (Gz _ (B.CP p) _)<|Ln _<|lC _;rw[<-ek ..,JK];unfold DK at h;linarith[B.eE p,Lu<|B.CP p-iR q])
lemma Fd(q)(t):{p|B.DK q p<=t}.Finite:=Set.Finite.of_injOn (λp P=>B.dX P) zF zF
end
section
variable{D:S.Data}{G:SH D.t}
section
variable{B:RD S}
namespace AN
variable(A:AN B G)
lemma iW{y w:Vc}(Y:BY y<=1)(W:AH y w≠0):∃t:R,BY (y+t•w)<1:=by
 let he (t:R):AH (y+t•w) (y+t•w)=AH y y+2*t*AH y w+t^2*AH w w:=by simp[AH];ring
 let t:=-AH y w/AH w w;let d:AH (y+t•w) (y+t•w)=AH y y-AH y w^2/AH w w:=zG;use t;nlinarith[dN y,Y,f8 (AH y y)<|DV (pz W)<|ds<|show w≠0 by intro rfl;simp[AH] at W,d,Rq y,Rq<|y+t•w]
lemma n:A.PR (λ_=>(0,0)) id:=⟨UL,λj b C=>let⟨_,c,m⟩:=A.ug j;((og zF).ev<|RM.W m c C).fm UL⟩
variable{A}{q:N->Ix}{T:N->N}{r:N->O}
lemma F{x:N->B.n}{u}(H:Uq λn=>0<r n)(X:Lf (λn=>B.SL (q n) (r n)<|x n) U<|N2 u)(p:BY u<1):Uq λn=>B.DK (q n) (x n)<r n:=f2 H ((TD X).ev<|gx p) λn h k=>by grind[ld,div_lt_one h]
lemma PR.i(h:A.PR q T)(W:Uq λn=>(T n:R)<=r n){y e:Vc}(Y:BY y<=1)(E:e≠0):∃z:Vc,0<AH (z-y) e/\∃x u v:N->B.n,Lf (λn=>B.SL (q n) (r n)<|x n) U (N2 z)/\Uq λn=>B.DK (q n) (u n)<r n/\B.DK (q n) (v n)<r n/\∃i j:F4,i≠j/\B.o (u n) i=B.o (x n) i/\B.o (v n) j=B.o (x n) j:=by
 let⟨z,k,i,j,H,t,s,P,S⟩:∃z:Vc,0<AH (z-y) e/\∃i j:F4,i≠j/\∃t u:R,BY (z+t•A.w i)<1/\BY (z+u•A.w j)<1:=by
  let⟨i,j,H,t,u,P,Q⟩:∃i j:F4,i≠j/\∃t u:R,BY (y+t•A.w i)<1/\BY (y+u•A.w j)<1:=by
   by_cases h:y=0;·exact⟨0,1,by decide,0,0,by simp[h,(by simp[BY,AH]:BY 0=0)]⟩
   let o{i j:F4}(e:i≠j)(hi:AH y (A.w i)=0):AH y (A.w j)≠0:=λJ=>h (by exact k7 ((f9.1<|by grind[Az,AH]).resolve_right<|WD A e)<|(f9.1<|by grind[Az,AH]).resolve_right<|WD A e);suffices∃i j:F4,i≠j/\AH y (A.w i)≠0/\AH y (A.w j)≠0 by grind[iW]
   by_cases w:AH y (A.w 0)=0;·exact⟨1,2,by decide,zG,o zF w⟩
   by_cases K:AH y (A.w 1)=0;·exact⟨0,2,by decide,w,o zF K⟩
   grind
  let V:Lf id (𝓝[>](0:R))<|N2 0:=tW o2;let p:∀ᶠ s in 𝓝[>](0:R),0<s:=dA;let l:Lf (λs:R=>y+s•e) (𝓝[>] 0)<|N2 y:=by simpa using(Tc (x:=y)).add<|V.smul<|Tc (x:=e)
  let⟨s,b,S,a⟩:=(p.a4
  <|((TD<|l.add_const<|t•A.w i).ev<|gx P).a4<|(TD<|l.add_const<|u•A.w j).ev<|gx Q).ah;refine⟨_,?_,i,j,H,t,u,S,a⟩;rw[af,dL];exact MP b<|ds E
 let⟨Z⟩:=h.s W z;exact⟨z,k,Z.s,Z.j i t,Z.j j s,Z.t,(f2 (F Z.P (Z.g i t) P) (F Z.P (Z.g j s) S) λn Q c=>⟨Q,c,i,j,H,Z.h ..,Z.h ..⟩)⟩
lemma i{p}{f}(F:Lf f U<|N2 1)(h:Uq λn=>BY (p n)<=f n):∃y,Lf p U (N2 y)/\BY y<=1:=by let H:Uq λn=>l1 (p n)<=4:=f2 h (F.ev<|gx<|show(1:R)<2 by simp) (by grind[Lu]);grind[vL H,lL (TD<|vL H) F h]
end AN
end
variable(B:RD S)
def rS(p)(n):=(l1<|B.raw p n-B.raw B.k n:R)
def rV(s:N->R)(p:B.n)(n:N):Vc:=my (B.raw B.k n) (s n)<|B.raw p n
lemma PP{p}(h:p≠B.k):Uq λn=>0<B.rS p n:=f1 (B.ID h) λn H=>MG<|λe=>H<|(S.pH n).q (B.zM _ n) (B.zM _ n)<|c8.1 e
lemma wc(n):B.rS B.k n=0:=by simp[rS,LZ]
lemma rW(s)(p)(n):B.rV s p n=(s n)⁻¹•(B.raw p n-B.raw B.k n):=by ext<;>simp[rV,my,iq]
lemma RN{s}(p){n}(h:0<s n):l1 (B.rV s p n)=B.rS p n/s n:=by rw[rW,DP,ao zB,iq];rfl
lemma PO{s}(h:Uq λn=>0<s n){p q}{u v}(H:Lf (B.rV s p) U<|N2 u)(V:Lf (B.rV s q) U<|N2 v):0<=AH (B.CP q-B.CP p) (v-u):=by rw[CP,CP,<-Ss,dL];exact mN (eZ.2<|mP S).le<|gf (tD (B.Ds p q)<|V.bn H)<|f1 h<|λn P=>by rw[rW,rW,<-Ss,uu,dR];apply mN (eZ.2 P).le;exact Ln (mN (S.pH n).J zB)<|(S.pH n).Tg _ _
def As{α:Type*}(p:α->B.n)(hp:Ij p)(s:N->R)(hs:∀n,0<s n)(ht:Lf s U<|N2 0)(X:α->Vc)(hX:∀i,Lf (B.rV s<|p i) U<|N2<|X i):Bl S (B.o∘p) X B.SP where
 scl:=s;e:=hs;A:=ht;y:=B.raw B.k;Hz n:=(S.pH n).H _<|B.zM _ n
 Vt n:=(S.pH n).lH<|B.zM _ n;z:=B.z∘p;i:=B.Lq;c i:=.fa λ_=>B.zM (p i) _;bE l:=.fa λ_=>B.BM l _;j _ _ h:=B.ID<|hp.ne h;Spl _ _ h:=B.lb h;T i r:=B.Lz (p i,r);q i:=hX i;SP i r:=let p:=p i;(B.Hy (p,r)).aw<|f1 (B.Lz (p,r)) λn h=>cA (λl=>(S.pH n).SP l (B.raw p n).1) h
abbrev PS{s}(S)(T){p q}{u v}(P:Lf (B.rV s p) U<|N2 u)(V:Lf (B.rV s q) U<|N2 v){i j}(H:B.o p i=B.o q j):=(by
 let X:=λx:B.n=>Ax<|B.rV s x;let e{x:B.n}{w:Vc}(h:Lf _ U<|N2 w):X x=w:=h.limUnder_eq;let Q (x:{x:B.n//x=p\/x=q}):Lf (B.rV s x.1) U<|N2<|X x.1:=zG;rw[<-e P,<-e V];exact(B.As _ zF s S T _ Q).G (s:=⟨p,.inl rfl⟩) (t:=⟨q,.inr rfl⟩) (r:=i) (q:=j) H:v.2-u.2=B.SP (B.o p i)*(v.1-u.1))
def RS(p)(n):=(if 0<B.rS p n then B.rS p n else 1:R)
lemma rP(p)(n):0<B.RS p n:=by grind[RS]
lemma rQ{p}(h:p≠B.k):Uq λn=>B.RS p n=B.rS p n:=(B.PP h).m λ_ H=>ip H
lemma rz{p}(h:p≠B.k):Lf (B.RS p) U<|N2 0:=(by apply Sq (λ_=>gN ..) _<|((B.JS B.k p).cm 2).div_atTop S.zS;intro n;rw[Li<|S.zs n,Mc];exact(S.pH n).WY _ _:Lf (λn=>Ga (B.raw B.k n)<|B.raw p n) U<|N2 0).aw<|(B.rQ h).m λ_ n=>n.s
def Hx(p):=(Ax<|B.rV (B.RS p) p:Vc)
section
variable{p:B.n}(hp:p≠B.k)
include p hp
abbrev dU:=show Uq λn=>l1 (_)=1 from f1 (B.rQ hp) λn h=>by rw[B.RN _<|B.rP p n,<-h,gj (B.rP p n).bW]
abbrev Dl:=show Lf _ U<|N2<|B.Hx p from vL<|(B.dU hp).m λ_ n=>n.le
abbrev Dn:=LU (EA<|B.Dl hp) Tc<|B.dU hp
lemma dt:B.Hx p≠0:=λh=>let H:=B.Dn hp;by grind[LZ]
end
def cn(q p):=∃C:R,0<C/\Uq λn=>B.rS p n<=C*B.rS q n
lemma IW(q):B.cn q B.k:=⟨1,oP,.fa λn=>by rw[B.wc,om];exact(DS _)⟩
lemma Nb{q p u}(Q:¬B.cn q p)(H:B.cn q u):Lf (B.rV (B.RS p) u) U<|N2 0:=let⟨C,c,h⟩:=H;Gx<|λε e=>f3 h (qo.2<|λE=>Q ⟨_,DV c e,E⟩) (B.rQ<|show p≠B.k by grind[B.IW q])<|λn H v E=>by rw[bZ,B.RN _<|B.rP p n,Di<|B.rP p n,E];apply Ln H;rw[<-mul_div_right_comm,not_le,DI e] at v;grind
abbrev Vo{q u v p}{i j}(h:i≠j)(H:B.o u i=B.o p i)(J:B.o v j=B.o p j)(U)(V):=(by
 by_contra P;let n:p≠B.k:=by intro rfl;exact P<|B.IW q
 let e:=B.Dl n;let x:=B.PS (B.rP p) (B.rz n) (B.Nb P U) e H;let y:=B.PS (B.rP p) (B.rz n) (B.Nb P V) e J;simp at x y;let hs:B.SP (B.o u i)≠B.SP (B.o v j):=let Q:=B.g (i:=(u,i)) (j:=(v,j)) h;SZ.1<|f0.1<|(S.pH 0).p.te Q;let z:(B.Hx p).1=0:=zG;apply B.dt n<|k7 z<|by rw[x,z,rx];rfl:B.cn q p)
end
section
variable(B:RD S)
lemma Oh(W:FS B.n){d}(D:d≠B.k):∃q,q≠B.k/\∀x∈W,B.cn q x:=by
 let V:=u7 d W;choose p hp hu using λn=>V.a0 (λx=>B.rS x n) ⟨d,ei ..⟩;let⟨q,Q⟩:=sT p (.fa hp);let e (x)(hx:x∈V):Uq λn=>B.rS x n<=B.rS q n:=f1 Q λn hh=>zG;use q,?_,λx hx=>⟨1,oP,?_⟩;·grind[((B.PP D).and (e d (ei ..))).exists,B.wc]
 ·grind
lemma Vr{p q z}(P:¬B.cn q p)(Z:B.cn q z):AH (B.CP z-B.CP p) (B.Hx p)<=0:=by
 let h:=B.PO (.fa<|B.rP p) (B.Dl<|by grind[B.IW q])
 <|B.Nb P Z;simp[AH,l4,gk] at h⊢;grind
variable{D:S.Data}{G:SH D.t}
lemma Va(A:AN B G):∃q,q≠B.k/\∀x,B.cn q x:=by
 by_contra h;choose p q hr hp hq using λn:N=>show∃p q,n<B.DK (0,0) p/\¬B.cn q p/\∀x,B.DK (0,0) x<B.DK (0,0) p->B.cn q x from let V:=(B.Fd (0,0) n).toFinset;let⟨q,hq,t⟩:=B.Oh V<|(A.y.j (B.k,0)).ne (show(1:ZZ)≠0 by simp)∘λe=>e.t zF;let⟨p,hp,hm⟩:=ea _ (B.Fd (0,0)) _<|not_forall.1<|λQ=>h ⟨q,hq,Q⟩;⟨p,q,ln λU=>hp<|t p<|by simpa[V] using U,hp,zG⟩;let r:=λn=>B.DK (0,0)<|p n;let Y:=λn=>B.SL (0,0) (r n)<|p n;let E:=λn=>B.Hx<|p n;let H (n):0<r n:=LL (CN _)<|hr n;let w (n):BY (Y n)<=1:=by unfold Y;rw[B.ld _<|H n];grind
 let W (n):p n≠B.k:=λe=>hp n<|e.s▸B.IW (q n);let e (n):l1 (E n)=1:=B.Dn<|W n;let⟨y,T,w⟩:=AN.i Tc (.fa w);let K:=vL (.fa<|λn=>(e n).le);let U:Ax E≠0:=let P:=LU (EA K) Tc (.fa e);λJ=>by rw[J,LZ] at P;exact zO P
 let⟨z,Z,x,u,v,b,e⟩:=A.n.i (r:=r) (.fa λn=>(hr n).le) w U;exact Z.neG<|Lt (tD (b.bn T) K)<|f1 e<|λn P=>let⟨W,a,i,j,k,c,C⟩:=P;by unfold Y SL;rw[<-Ss,uu,dL];exact mul_nonpos_of_nonneg_of_nonpos (eZ.2<|H n).le<|B.Vr (hp n)<|B.Vo k c C (hq n _ W)<|hq n _ a
structure Dw(B:RD S) where
 X:B.n->Vc
 T:Bl S B.o X B.SP
 ez:X B.k=0
 Nz:∃p,X p≠0
 WO:∀p q,0<=AH (B.CP q-B.CP p) (X q-X p)
namespace Dw
variable{B}(Y:B.Dw)
def e(i):=((Y.X (B.p i).1).2-B.SP i*(Y.X (B.p i).1).1:R)
lemma i(p)(i):(Y.X p).2=B.SP (B.o p i)*(Y.X p).1+Y.e (B.o p i):=by let he:=Y.T.G (s:=p) (r:=i) (t:=(B.p _).1) (B.cR _).s;grind[e]
end Dw
lemma OE(y:Vc):∃p,∀x,l1 (B.CP p-y)<=l1 (B.CP x-y):=by let f:=λx=>l1<|B.CP x-y;let e (t:R):{x|f x<=t}.Finite:=(B.Fd (0,0)<|t+l1 (y-iR (0,0))).subset<|λx hx=>(KK _).t<|(Gz _ y _).t zG;let⟨p,_,h⟩:=ea f e (λ_=>True) zF;tauto
def nT(y):=((B.OE y).choose:B.n)
lemma Om(y)(p):l1 (B.CP (B.nT y)-y)<=l1 (B.CP p-y):=(B.OE y).bJ p
def BN(q:Ix):B.n:=if q=(0,0) then B.k else B.nT<|iR q
lemma Vn:B.BN (0,0)=B.k:=ip rfl
lemma bl(q)(p):l1 (B.CP (B.BN q)-iR q)<=l1 (B.CP p-iR q)+2:=by
 unfold BN;split
 ·subst q;exact(B.eE _).t<|aD<|DS _
 ·exact(by grind[Om])
namespace Dw
variable{B}(Y:B.Dw)
def j(q):=Y.X<|B.BN q
def M(q)(p):=l1<|Y.X p-Y.j q
def A(q)(t):=(u7 0<|(B.Fd q t).toFinset.image<|Y.M q:FS R)
def xN(q)(t):=((Y.A q t).max' ⟨0,ei ..⟩:R)
lemma q(q)(t):0<=Y.xN q t:=kz _ _ (ei ..)
lemma H{q}{t}{p}(h:B.DK q p<=t):Y.M q p<=Y.xN q t:=kz _ _<|kA<|mi _ (xJ h:p∈(B.Fd q t).toFinset)
lemma n{q}{t}(h:0<Y.xN q t):∃p,B.DK q p<=t/\Y.M q p=Y.xN q t:=by let e:Y.xN q t∈Y.A q t:=Finset.max'_mem ..;rw[A,kB] at e;aesop
lemma xt(q):c6<|Y.xN q:=by
 intro t u h;by_cases H:0<Y.xN q t
 ·let⟨p,P,e⟩:=Y.n H;exact e.s.le.t<|Y.H<|P.t h
 ·grind[not_lt,q]
lemma g{u p}{q}{i}(h:B.o u i=B.o p i){t}(U:Y.M q u<=t):|(Y.X p-Y.j q).2-B.SP (B.o p i)*(Y.X p-Y.j q).1|<=L*t:=by
 let m:=B.SP<|B.o p i;rw[show(Y.X p-Y.j q).2-m*(Y.X p-Y.j q).1=(Y.X u-Y.j q).2-m*(Y.X u-Y.j q).1 by simp[lZ,Y.i p i,Y.i u i,h,m];ring];apply Ln (AS ..);rw[Am];apply Ln _<|mulL U (S.pH 0).V.le;unfold M l1;rw[MD,Ad];exact Aa (mulR (B.sB _)<|An _)
 <|lu (An _) (S.pH 0).g
def RF(L a:R):=L/sep L a
lemma oG{u v p}{q}{i j}(h:i≠j)(P:B.o u i=B.o p i)(J:B.o v j=B.o p j){t}(U:Y.M q u<=t)(V:Y.M q v<=t):Y.M q p<=RF L a*t:=by rw[RF,Dd,Li (S.pH 0).j,Mc];let e:=(S.pH 0).ss (B.g h) (B.sB _) (Y.g P U)<|Y.g J V;unfold M l1;apply e.t;have:=(An _).t<|Y.g P U;linarith
end Dw
end
variable{B:RD S}
namespace Dw
variable(Y:B.Dw)
def J(q)(s:R)(p):=s⁻¹•(Y.X p-Y.j q)
lemma k(q){s}(S:0<s)(p):l1 (Y.J q s p)=Y.M q p/s:=by rw[J,DP,ao zB,iq];rfl
lemma z(q){r s}(h:0<r)(S:0<s)(p z):0<=AH (B.SL q r z-B.SL q r p) (Y.J q s z-Y.J q s p):=by unfold J SL;rw[<-Ss,<-Ss,uu,uu,dL,dR];exact mN zB<|mN zB<|Y.WO p z
variable{D:S.Data}{G:SH D.t}{A:AN B G}{q:N->Ix}{T j:N->N}{r:N->O}
def Sr(q)(T j:N):=∀r:R,(T:R)<=r->Y.xN q ((1+1/((j:R)+1))*r)<=((j:R)+1)*Y.xN q r
lemma t(h:A.PR q T):∃j,Uq λn=>Y.Sr (q n) (T n) j:=by
 by_contra e;let Q (j):Uq λn=>¬Y.Sr (q n) (T n) j:=qo.2<|λP=>e ⟨j,P⟩;let⟨j,G,M⟩:=sw _ Q;let E:=λn (z:R×B.n)=>(T n:R)<=z.1/\B.DK (q n) z.2<=(1+1/((j n:R)+1))*z.1/\((j n:R)+1)*Y.xN (q n) z.1<Y.M (q n) z.2;let z:=λn=>oK<|E n;let W:Uq λn=>E n<|z n:=f1 M λn P=>let⟨r,p,K⟩:=(let I:=P (j n) LR;show∃r:R,∃p:B.n,(T n:R)<=r/\B.DK (q n) p<=(1+1/((j n:R)+1))*r/\((j n:R)+1)*Y.xN (q n) r<Y.M (q n) p by unfold Sr at I;push d2 at I;let⟨r,hr,H⟩:=I;grind[Y.n ((mN zB (Y.q ..)).tl H)]);oH (p:=E n) ⟨(r,p),K⟩;let f:=Eventually.mono W λx P=>P.1;let p:=λn=>(z n).2;let K:=Eventually.mono W λx P=>P.2;let s:=λn=>Y.M (q n)<|p n;let V:=λn=>Y.J (q n)<|s n;let H:=λn=>B.SL (q n)<|(λn=>(z n).1) n;let w:=(h.o f).ev<|eG 0;let J:=f1 K λn P=>(mN zL<|Y.q _ _).tl P.2;let e:Uq λn=>l1 (V n<|p n)=1:=f1 J (λn P=>by grind[show V n (p n)=Y.J (q n) (s n) (p n) from rfl,k]);let t:=vL<|e.m λ_ P=>P.le;let b:Ax (λn=>V n<|p n)≠0:=let Q:=LU (EA t) Tc e;λW=>by grind[LZ]
 let F:=(dx (𝕜:=R)).cp G;let g:Lf (λn=>1+1/((j n:R)+1)) U<|N2 1:=by simpa using F.const_add 1
 let Q:Uq λn=>BY (H n<|p n)<=1+1/((j n:R)+1):=f2 w K λn P c=>by unfold H;rw[B.ld _ P,Di P];grind
 let⟨y,C,X⟩:=AN.i g Q;let⟨z,W,x,u,v,hx,e⟩:=h.i f X b;let Z:Lf (λn=>V n<|x n) U<|N2 0:=by apply Gx;intro ε d;let l:=F.cm<|RF L a;rw[rx] at l;apply f4 e J K<|(To.1 l).2 _ d;intro n Q P g ht;let⟨hu,t,i,k,D,h1,h2⟩:=Q;let hc:=Y.oG D h1 h2 (Y.H hu.le)<|Y.H t.le;rw[bZ];unfold V;rw[Y.k _ P];apply Ln _ ht.le;rw[ca,mul_one_div,DD P zL];let hcf:0<=RF L a:=dn (S.pH 0).V.le (S.pH 0).j.le;nlinarith
 apply W.neG;let m:=gf (tD (hx.bn C)<|Z.bn t)
 <|show Uq λn=>0<=AH _ (V n (x n)-V n (p n)) from(w.a4 J).m λn P=>Y.z _ P.1 P.2 _ _;rw[eJ] at m;simp only[AH,l4,l5,gk] at m⊢;grind
variable{Y}
lemma Sr.i{q}{T j}(h:Y.Sr q T j)(k):Y.xN q ((1+1/((j:R)+1))^k*T)<=((j:R)+1)^k*Y.xN q T:=by induction k with
 |zero=>simp |succ k ih=>grind[pW,mA,(h _<|lu (CN _) zB).t<|mulL ih zB]
lemma Sr.n{q}{T j}(h:Y.Sr q T j)(ht:0<T):0<Y.xN q T:=by
 let⟨p,P⟩:∃p,Y.X p≠Y.j q:=by grind[Y.Nz,Y.ez]
 let H:1<1+1/((j:R)+1):=d7 _ zB;let⟨k,K⟩:=gq (B.DK q p/T) H;exact pg ((MG<|SZ.2 P).te<|(Y.H ((DI (zB:0<(T:R))).1 K).le).t<|h.i k) zB
variable(Y)
lemma p(h:A.PR q T):Uq λn=>0<Y.xN (q n) (T n):=by let⟨_,j⟩:=Y.t h;exact f2 j (h.J.ev<|eG 0) λn H t=>H.n t
end Dw
end RD
structure Pd(R:Vc->Vc->Prop)(w:F4->Vc)(m:F4->O):Prop where
 d:∀i j,i≠j->Az (w i) (w j)≠0
 D:∀i j,i≠j->m i≠m j
 f:∀x,∃u,R x u
 o:∀{x y u v},R x u->R y v->0<=AH (y-x) (v-u)
 q:∀K:O,∃C:O,0<C/\∀{x u},R x u->l1 x<=K->l1 u<=C
 g:R 0 0
 V:∃x u,R x u/\u≠0
 s:∀(x:Vc)(i:F4)(t:O),∃u v,R x u/\R (x+t•w i) v/\v.2-u.2=m i*(v.1-u.1)
namespace RD
variable{L a δ:O}{S:PH L a δ}{B:RD S}{D:S.Data}{G:SH D.t}{A:AN B G}{q:N->Ix}{T:N->N}
namespace AN.PR
lemma p(h:A.PR q T):Uq λn=>0<(T n:R):=(NL.cp h.J).ev<|eG 0
lemma P(h:A.PR q T)(y):ct<|A.DW q (λn=>(T n:R)) y:=h.s zF _
lemma e(h:A.PR q T):Lf (λn=>2/(T n:R)) U<|N2 0:=(NL.cp h.J:Lf (λn=>(T n:R)) U aT).aB _
lemma b(h:A.PR q T):Lf (λn=>B.SL (q n) (T n)<|B.BN<|q n) U<|N2 0:=by let⟨Z⟩:=h.P 0;let H:=(EA Z.t).add h.e;rw[LZ,za] at H;exact Gx (λE e=>f2 h.p ((To.1 H).2 E e) (λn p t=>by rw[bZ];apply Ln _ t.le;unfold SL;rw[DP,DP,ao<|eZ.2 p,iq,iq,<-eo];exact dv (B.bl ..) p.le))
end AN.PR
namespace Dw
variable(Y:B.Dw)
def td(q)(T:N)(p):=(Y.J q (Y.xN q T) p:Vc)
def r(q:N->Ix)(T:N->N)(x u):=∃p:N->B.n,Lf (λn=>B.SL (q n) (T n)<|p n) U (N2 x)/\Lf (λn=>Y.td (q n) (T n)<|p n) U (N2 u)
lemma o(h:A.PR q T)(K):∃C:R,0<C/\Uq λn=>∀p:B.n,BY (B.SL (q n) (T n) p)<=K->l1 (Y.td (q n) (T n) p)<=C:=by
 let⟨C,c,Q⟩:∃C:R,0<C/\Uq λn=>Y.xN (q n) (K*T n)<=C*Y.xN (q n) (T n):=by let⟨j,J⟩:=Y.t h;let u:1<1+1/((j:R)+1):=d7 _ zB;let⟨k,v⟩:=gq K u;exact⟨((j:R)+1)^k,zB,f1 J λn H=>(Y.xt _ zB).t<|H.i k⟩
 exact⟨C,c,f3 Q h.p (Y.p h) λn H t s=>λp P=>by rw[B.ld _ t,Di t] at P;rw[td,Y.k _ s,Di s];exact(Y.H P).t H⟩
lemma d(h:A.PR q T){p:N->B.n}{x}(X:Lf (λn=>B.SL (q n) (T n)<|p n) U<|N2 x):∃u,Lf (λn=>Y.td (q n) (T n)<|p n) U<|N2 u:=let⟨C,_,c⟩:=Y.o h<|BY x+1;⟨_,vL (K:=C)<|by grind[f2 c<|(To.1<|TD X).2 _<|d9 _]⟩
lemma v(q)(s){p z}{i j}(h:B.o p i=B.o z j):(Y.J q s z).2-(Y.J q s p).2=B.SP (B.o p i)*((Y.J q s z).1-(Y.J q s p).1):=by simp[J,lj,l2,lZ,lP,sQ,<-Ml,uu,Y.T.G h];ring
end Dw
end RD
structure Pb(R:Vc->Vc->Prop)(w:F4->Vc)(m:F4->O) (F:Vc->Vc):Prop where
 d:Pd R w m
 D:∃C:O,0<C/\∀x,l1 x<=1->l1 (F x)<=C
 P:∀{x u},R x u->∀y,0<=AH (y-x) (F y-u)
 s:∀x i (t:O),(F<|x+t•w i).2-(F x).2=m i*((F<|x+t•w i).1-(F x).1)
namespace Pd
lemma b{u v:Vc}{M}(U:l1 u<=M)(V:l1 v<=M):l1 (u-v)<=2*M:=by grind[sE,two_mul,Cu,Aa,JK]
variable{R:Vc->Vc->Prop}{w:F4->Vc}{m:F4->O}(H:Pd R w m)
include H in
lemma B(W:∀i,0<(w i).1+m i*(w i).2):∃F,Pb R w m F:=by
 obtain⟨t,t'⟩:=u8<|jS.image λi=>(w i).2/(w i).1;let u:Vc:=(1,t);choose g G using H.f;let r(x:Vc)(n):=x+dY n•u;let a(x:Vc):Lf (r x) U<|N2 x:=by simpa[r] using(Tc (x:=x)).add<|(dZ.aU UL).smul<|Tc (x:=u)
 let F(x):=Ax<|g∘r x;let b(x):Lf (g∘r x) U<|N2<|F x:=by let⟨C,_,q⟩:=H.q<|l1 x+1;exact vL<|f1 ((To.1<|EA<|a x).2 _<|d9 _) λn h=>q (G _) h.le
 refine⟨F,H,?_,?_,?_⟩
 ·let⟨C,c,k⟩:=H.q 2;exact⟨C,c,λx X=>Lt (EA<|b x)<|f1 ((To.1<|EA<|a x).2 2 zb) λn h=>k (G _) h.le⟩
 ·exact λ{_ _}U y=>gf (tD ((a y).sc _)<|(b y).sc _) (.fa λ_=>H.o U<|G _)
 ·intro x i s;let c:=(1+m i*t)/((w i).1+m i*(w i).2);let d:=u-c•w i;have E:d.1+m i*d.2=0:=by simp[d,u,c];field_simp[(W i).bW];ring
  have D:d.2≠0:=by intro e;apply t';simp[d,u] at e E;exact mG.2 ⟨i,zF,by apply(dQ<|by grind).2;grind⟩
  let p(x:Vc)(s:O):0<=AH d (F (x+s•w i)-F x):=by apply gf<|tD Tc<|(b _).sc _;apply Filter.Eventually.of_forall;intro j;apply gf<|tD Tc<|(b x).const_sub _;apply f1<|(To.1<|dZ.aU UL).2 _<|dP j;intro n hn;let z:=(dY j-dY n)/2;have Z:0<z:=Hp<|du.2 hn;let⟨l,v,L,V,e⟩:=H.s (r x n+z•d) i<|s+2*z*c;let a:=H.o (G<|r x n) L;let f:=H.o V<|G<|r (x+s•w i) j;rw[af,dL] at a;rw[show r (x+s•w i) j-(r x n+z•d+(s+2*z*c)•w i)=z•d by unfold r d z;module,dL] at f;apply nonneg_of_mul_nonneg_right _ Z;unfold AH at a f⊢;simp only[ca,lZ,lP] at a f⊢;linarith only[a,f,gr (·*(z*d.2)) e,gr (·*(z*(v.1-l.1))) E]
  let a:=p x s;let b:=p (x+s•w i)<|-s;simp[AH] at a b;apply ue D;linarith only[a,b,gr (·*((F<|x+s•w i).1-(F x).1)) E]
end Pd
namespace Pb
variable{R:Vc->Vc->Prop}{w:F4->Vc}{m:F4->O}{F:Vc->Vc}(H:Pb R w m F)
lemma S{u v:Vc}(h:Az u v≠0)(x):∃a b:O,x=a•u+b•v:=⟨Az x v/Az u v,Az u x/Az u v,by ext<;>simp<;>field_simp<;>unfold Az<;>ring⟩
lemma T{x:Vc}{a b}(h:a≠b)(X:x.2=a*x.1)(hy:x.2=b*x.1):x=0:=let e:x.1=0:=zG;k7 e<|by simp[X,e]
include H in
lemma p(x q:Vc)(i:F4)(a:O):let z:=F (x+q+a•w i)-F (x+q)-(F (x+a•w i)-F x)
  z.2=m i*z.1:=by simp[H.s,Ml]
include H in
abbrev g(x){i j:F4}(h:i≠j)(a b:O):=show _=F _-F x by apply c8.1;apply T (H.d.D i j h)<|H.p x _ i a;rw[λx p q (F:Vc->Vc)=>(by abel:F (x+q+p)-F (x+q)-(F (x+p)-F x)=F (x+p+q)-F (x+p)-(F (x+q)-F x))];exact H.p x _ j b
lemma o(i):∃j k:F4,i≠j/\i≠k/\j≠k:=by
 fin_cases i;·trivial
 ·trivial
 ·trivial
 ·trivial
include H in
abbrev f(x y)(i)(a):=(let⟨j,k,h,K,J⟩:=o i;by obtain⟨b,c,rfl⟩:=S (H.d.d _ _ J) y;rw[<-gv x,H.g _ K,H.g _ h]:F (x+y+a•w i)-F (x+y)=F (x+a•w i)-F x)
def i:Vc→+Vc where toFun x:=F x-F 0;map_zero':=bf _;map_add':=(λx y=>by
 let h:F (0+x+y)-F (0+x)=F (0+y)-F 0:=by obtain⟨b,c,rfl⟩:=S (H.d.d 0 1 zF) y;rw[<-gv<|0+x,<-gv 0 _,gy 0 x _];let e:=H.f 0 x 0 b;let hf:=H.f (0+b•w 0) x 1 c;rw[gy 0 x _] at e;grind
 rw[za,za] at h;grind)
lemma h:CT H.i:=by let⟨C,_,c⟩:=H.D;let e:{x:Vc|l1 x<=1}∈N2 0:=(On.aj 0).ev<|gz (by rw[LZ];simp);apply H.i.continuous_of_isBounded_nhds_zero e;exact (Metric.isBounded_iff_subset_closedBall 0).2<|⟨2*C,by rintro _⟨x,hx,rfl⟩;rw[mB,dz];exact(nR _).t (Pd.b (c x hx)
 <|c 0<|by rw[LZ];simp)⟩
include H in
lemma c:CT F:=by let h:CT<|λx=>F x-F 0:=H.h;simpa using h.add_const<|F 0
include H in
lemma uq{x u}(U:R x u):F x=u:=by
 let e:=u-F x;let i:Lf id (𝓝[>](0:O))<|N2 0:=tW o2;let p:=by apply gf<|tD (Tc (x:=e))
  <|((H.c.aj x).cp<|by simpa using(Tc (x:=x)).add<|i.smul<|Tc (x:=e)).sc u;apply f1 dA;intro t P;let m:=H.P U<|x+t•e;rw[af,dL] at m;exact nO m P
 by_contra h;let P:=ds<|show e≠0 from SZ.2<|Ne.symm h;rw[<-ek u<|F x] at p;change 0<=AH e (-e) at p;simp[AH,l4,gk] at p P;grind
def l:Vc→L[O] Vc:=H.i.toRealLinearMap H.h
lemma a(x):H.l x=F x:=by change F x-F 0=F x;rw[H.uq H.d.g,bZ]
end Pb
def FT(M:Vc→L[R] Vc)(w:F4->Vc)(m:F4->R):Prop:=∀i,(M<|w i).2=m i*(M<|w i).1
namespace FT
variable{M N:Vc→L[O] Vc}{w:F4->Vc}{m:F4->O}(hu:FT M w m)
include hu
lemma scl(s:R):FT (s•M) w m:=λi=>by simp[smul_apply,lj,sQ,hu i];ring
lemma s{i j}(h:Az (w i) (w j)≠0)(e:(M<|w i).1=0)(x):(M x).2=m j*(M x).1:=by obtain⟨s,t,rfl⟩:=Pb.S h x;simp[fy,Mp,lj,l2,k8,l0,sQ,hu i,hu j,e];ring
abbrev v(W:∀i j,i≠j->Az (w i) (w j)≠0)(h:∀i j,i≠j->m i≠m j){i}(e)(x):=(by let⟨j,k,H,K,J⟩:=Pb.o i;exact Pb.T (h _ _ J) (hu.s (W _ _ H) e x)<|hu.s (W _ _ K) e x:M x=0)
lemma a(v:FT N w m)(W:∀i j,i≠j->Az (w i) (w j)≠0)(h:∀i j,i≠j->m i≠m j){i}(e:(M<|w i).1=(N<|w i).1):M=N:=ContinuousLinearMap.ext<|λx=>c8.1<|(show FT (M-N) w m from λi=>by simp[sub_apply,hu i,v i,Ml]).v W h (c8.2 e) x
lemma d(hm:∀i j,i≠j->m i≠m j)(he:∀i,(M<|w i).1≠0):Bj M:=by
 let S:SJ M:=by intro x;obtain⟨s,t,hx⟩:=Pb.S (by rw[show Az _ (M<|w 1)=(M<|w 0).1*(M<|w 1).1*(m 1-m 0) by rw[Az,hu 0,hu 1];ring];grind) x;use s•w 0+t•w 1,zX
 use l6.2 S
end FT
namespace RD
variable{L a δ:O}{S:PH L a δ}(B:RD S)
def Gf(D:S.Data)(l:B.W):Vc:=(MH L a)⁻¹•B.vl D l
variable{B}{D:S.Data}{G:SH D.t}{A:AN B G}{q:N->Ix}{T:N->N}
namespace AN
lemma o(A:AN B G)(l):2<=(B.Gf D l).1+B.SP l*(B.Gf D l).2:=by simp only[Gf,vl,lj,l2,sQ];rw[Mf _,<-MD,le_inv_mul_iff₀<|mP S];unfold MH;grind[A.y.u A.A.y l]
def g(A:AN B G)(q)(T:N):=B.nT<|iR q+(T:R)•A.w 0
end AN
namespace Dw
variable(Y:B.Dw)
lemma l(h:A.PR q T):∃M:Vc→L[R] Vc,FT M A.w A.m/\(∀i,0<(M<|A.w i).1)/\∀{p:N->B.n}{x:Vc},Lf (λn=>B.SL (q n) (T n)<|p n) U (N2 x)->Lf (λn=>Y.td (q n) (T n)<|p n) U (N2<|M x):=by
 let d:Pd (Y.r q T) A.w A.m:=(by
  refine⟨λ_ _ V=>A.WD V,λ_ _ V=>A.e V,?_,?_,?_,?_,?_,?_⟩;·exact λx=>let⟨Z⟩:=h.P x;let⟨u,H⟩:=Y.d h Z.t;⟨u,Z.s,Z.t,H⟩
  ·intro x y u v⟨p,hp,H⟩⟨z,hz,hv⟩;apply gf (tD (hz.bn hp)<|hv.bn H)<|f2 h.p (Y.p h) λn P s=>Y.z _ P s _ _
  ·exact λK=>let⟨C,c,k⟩:=Y.o h<|K+1;⟨C,c,by intro x u⟨p,hp,H⟩ hx;apply Lt<|EA H;grind[f2 k<|(To.1<|TD hp).2 _<|((KK x).t hx).tl<|lt_add_one _]⟩
  ·refine⟨λn=>B.BN<|q n,h.b,?_⟩;simp[td,J,j]
  ·let Q:=λn p=>B.DK (q n) p<=(T n:R)/\Y.M (q n) p=Y.xN (q n) (T n);let p:=λn=>oK<|Q n;let w:Uq λn=>Q n<|p n:=(Y.p h).m λn P=>oH<|Y.n P;obtain⟨x,hx,_⟩:=AN.i Tc (f2 w h.p λn P W=>by rw[B.ld _ W,gH W];exact P.1);let⟨u,H⟩:=Y.d h hx;refine⟨x,u,⟨p,hx,H⟩,?_⟩;let o:=by apply LU (EA H) Tc;filter_upwards[w,Y.p h] with n P s;rw[td,Y.k _ s,P.2,gj s.bW]
   intro hz;rw[hz,LZ] at o;exact zO o
  ·intro x i t;let⟨Z⟩:=h.P x;let⟨u,H⟩:=Y.d h Z.t;let⟨v,hv⟩:=Y.d h<|Z.g i t;refine⟨u,v,⟨Z.s,Z.t,H⟩,⟨Z.j i t,Z.g i t,hv⟩,?_⟩;apply LU (hv.a1.bn H.a1) ((Z.o i 0).mul<|hv.aG.bn H.aG) (.fa λn=>Y.v _ _ (Z.h i t n).s));let⟨M,m,P⟩:∃M:Vc→L[O] Vc,FT M A.w A.m/\∀{x u},(Y.r q T) x u->M x=u:=let⟨F,f⟩:=d.B<|λi=>lO (zW:(0:R)<2)<|A.o<|B.o A.p i;⟨f.l,λi=>by simpa[gE,za,f.uq d.g,Prod.fst_zero,Prod.snd_zero,bZ,f.a] using(f.s 0 i 1),fun{_ _}hu=>(f.a _).t<|f.uq hu⟩;refine⟨M,m,?_,?_⟩
 ·intro i;let Q:(M<|A.w i).1≠0:=λe=>let⟨x,u,H,Q⟩:=d.V;Q<|(P H).s.t<|m.v d.d d.D e x;let⟨u,H⟩:=d.f<|A.w i;let v:=d.o d.g H;rw[<-P H,bZ,bZ,AH,m i,Mf ..,<-mA,<-AM] at v;exact d6 (nO v<|lO (zW:(0:R)<2)<|A.o<|B.o A.p i) Q.symm
 ·intro p x X;let⟨u,H⟩:=Y.d h X;rw[P<|show Y.r q T x u from⟨p,X,H⟩];exact H
structure Ch(A:AN B G) where
 m:Vc≃L[R] Vc
 c:FT m.toContinuousLinearMap A.w A.m
 y:(m<|A.w 0).1=1
lemma f(A:AN B G)(Y:B.Dw):ct<|Ch A:=let⟨M,m,p,_⟩:=Y.l A.n;let s:=(M<|A.w 0).1;let N:=s⁻¹•M;let H:FT N A.w A.m:=m.scl _;let P (i:F4):(N _).1=s⁻¹*(M<|A.w i).1:=rfl;let n (i:F4):(N<|A.w i).1≠0:=zG;⟨(LinearEquiv.ofBijective _<|H.d (λ_ _ h=>A.e h) n).toContinuousLinearEquiv,H,(P 0).t<|inv_mul_cancel₀ (p 0).ne'⟩
variable(C:Ch A)
def scl(Y:B.Dw)(A:AN B G)(q)(T):=((Y.X (A.g q T)-Y.j q).1:R)
def F(Y:B.Dw)(A:AN B G)(q)(T)(p):=(Y.J q (Y.scl A q T) p:Vc)
lemma b(h:A.PR q T):∃s:R,0<s/\Lf (λn=>Y.scl A (q n) (T n)/Y.xN (q n) (T n)) U (N2 s)/\∀{p:N->B.n}{x:Vc},Lf (λn=>B.SL (q n) (T n)<|p n) U (N2 x)->Lf (λn=>Y.td (q n) (T n)<|p n) U (N2<|s•C.m x):=by
 let⟨M,m,P,H⟩:=Y.l h;let s:=(M<|A.w 0).1;use s,P 0,?_,?_;·simpa[λ(A:AN B G) q (T:N)=>(by rw[td,J,lj,sQ,iq];rfl:(Y.td q T<|A.g q T).1=Y.scl A q T/Y.xN q T)] using(H (by
  let⟨Z⟩:=h.P<|A.w 0;apply Gx;intro P e;let H:=EA<|Z.t.sc<|A.w 0;rw[bf,LZ] at H;apply f2 h.p<|(To.1 H).2 P e;intro n hn k;apply Ln _ k.le;let t:=(T n:R);let y:=iR (q n)+t•A.w 0;let E (p:B.n):B.SL (q n) t p-A.w 0=t⁻¹•(B.CP p-y):=by unfold SL y;rw[<-f7,Ss _ _<|t•_,iV zG]
  rw[E,E,DP,DP];exact mulL (B.Om ..)<|An _:Lf (λn=>B.SL (q n) (T n)<|A.g (q n)<|T n) U<|N2<|A.w 0)).aG
 ·let hh:M=s•C.m.toContinuousLinearMap:=by apply m.a (C.c.scl s) (λ_ _ h=>A.WD h) (λ_ _ h=>A.e h) (i:=0);change s=s*(C.m _).1;rw[C.y,mo]
  simp_all
lemma u(h:A.PR q T):Uq λn=>0<Y.scl A (q n) (T n):=let⟨C⟩:=Y.f A;let⟨s,S,H,_⟩:=Y.b C h;f2 (Y.p h) ((To.1 H).1 0 S) λn hn hk=>zX
lemma W(h:A.PR q T){p:N->B.n}{x}(X:Lf (λn=>B.SL (q n) (T n)<|p n) U<|N2 x):Lf (λn=>Y.F A (q n) (T n)<|p n) U<|N2<|C.m x:=by let⟨s,S,H,m⟩:=Y.b C h;let e:=(H.inv₀ S.bW).smul<|m X;rw[iV S.bW] at e;exact e.aw<|f1 (Y.p h) λn P=>by unfold td J F;rw[inv_div,sS,DQ,uL,mZ P.bW,om];rfl
end Dw
end RD
namespace RD
variable{L a δ:O}{S:PH L a δ}{B:RD S}
namespace Dw
variable{D:S.Data}{G:SH D.t}{A:AN B G}{q:N->Ix}{T:N->N}(Y:B.Dw)(C:Ch A)
lemma fx(B:RD S)(p):Lf (λn:N=>B.SL (0,0) n p) U<|N2 0:=by simpa[zero_smul,SL] using((NL (R:=O)).aU UL).inv_tendsto_atTop.smul_const<|B.CP p-iR _
section
variable{Y}(Y){p:N->B.n}{y:Vc}
abbrev Uu(h:A.PR q T)(P:Lf (λn=>B.SL (q n) (T n)<|p n) U<|N2 y):=show Lf _ _ _ by let E:Lf (λn=>B.SL (q n) (T n) (p n)-(T n:R)⁻¹•iR ((p n).1-q n)) U<|N2 0:=Gx<|λε e=>f2 h.p ((To.1 h.e).2 _ e) (λn H t=>by rw[bZ];exact(B.OU _ H _).t t.le);simpa[CD,gJ,bZ,Mp] using(C.m.continuous.aj<|y-0).cp<|P.bn E
end
def P:B.Ph D where y:=A.A.y;A:=C.m;X:=Y.X;s:=Y.e;w:=Y.T;JU:=Y.i;c:=Y.j;scl:=Y.scl A
include C in
lemma bk(h:A.PR q T){p:N->B.n}{K}(w:Uq λn=>l1 (Y.F A (q n) (T n)<|p n)<=K):∃x,Lf (λn=>B.SL (q n) (T n)<|p n) U<|N2 x:=by
 let r:=λn=>B.SL (q n) (T n)<|p n;let X:=λn=>Y.F A (q n) (T n)<|p n;let H:Lf X U<|N2<|Ax X:=vL w;by_contra e;let J:Lf (λn=>l1<|r n) U aT:=o0.2 λb=>by by_contra v;exact e ⟨_,vL (K:=b)<|(qo.2 v).m λ_ h=>(lt_of_not_ge h).le⟩
 let d:=λn=>(l1<|r n)⁻¹;let u:=λn=>d n•r n;let b:=J.ev<|eG 0;let W:Uq λn=>l1 (u n)=1:=b.m λn z=>by unfold u d;rw[DP,ao<|eZ.2 z,gK z.bW]
 let t:=vL<|W.m λ_ v=>v.le;let⟨D⟩:=h.P<|C.m.symm<|Ax X+Ax u;let V:=(Y.W C h D.t).bn H;rw[uF,af] at V;let j:=gf (tD ((J.inv_tendsto_atTop.smul D.t).bn t) V)
   (f3 b h.p (Y.u h) λn s E R=>by unfold u d;rw[Pi.inv_apply,<-Ss,dL];exact mN (eZ.2 s).le<|Y.z _ E R _ _);rw[zero_smul,eJ] at j;let a:=LU (EA t) Tc W;let o:=ds (show Ax u≠0 from λb=>by rw[b,LZ] at a;exact zO a);simp only[AH,l4,l5,neg_mul] at j o;linarith
lemma eA(h:A.PR q T)(K){ε}(E:0<ε):Uq λn=>(Y.P C).AU (q n) (T n) K ε:=by filter_upwards[Y.u h,(show Uq λn=>∀p:B.n,p.1∈Bx (q n) (K*T n)\/l1 (Y.F A (q n) (T n) p)<=K->l1 (Y.F A (q n) (T n) p-(T n:R)⁻¹•C.m (iR<|p.1-q n))<=ε from by
  by_contra e;let Z:=λn (p:B.n)=>(p.1∈Bx (q n) (K*T n)\/l1 (Y.F A (q n) (T n) p)<=K)/\¬l1 (Y.F A (q n) (T n) p-(T n:R)⁻¹•C.m (iR<|p.1-q n))<=ε;let p:=λn=>oK<|Z n;let P:Uq λn=>Z n<|p n:=f1 (qo.2 e) λn H=>by grind[oH]
  let⟨x,H⟩:∃x,Lf (λn=>B.SL (q n) (T n)<|p n) U<|N2 x:=by
   rcases qn.1<|P.m λ_ H=>H.1 with k|k;·exact⟨_,vL (K:=2*K+1)<|f3 h.p k ((To.1 h.e).2 _ oP)<|λn t Q k=>let v:=(T n:R)⁻¹•iR ((p n).1-q n);let H:=Cu (B.SL (q n) (T n) (p n)-v) v;by rw[ub,Ad] at H;apply H.t<|Aa _<|(B.OU _ t _).t k.le;unfold v;rw[DP,ao<|eZ.2 t,iq,iS,Di t];simpa[cM,mA] using ib Q⟩
   ·exact Y.bk C h k
  let s:=EA<|(Y.W C h H).bn<|Uu C h H;rw[bf,LZ] at s;let⟨n,Q,k⟩:=(P.a4<|(To.1 s).2 _ E).ah;grind)] with n s e;exact⟨s,e⟩
abbrev x(K){ε}(e):=(by apply A.r (λ_=>(0,0)) id o2 _ (λq n=>(Y.P C).AU q n K ε)<|λ_ _ h=>Y.eA C h K e;exact λj b C=>let⟨_,c,m⟩:=A.ug j;(og zF).ev<|RM.W m c C:∀ᶠ n in aT,(Y.P C).AU (0,0) n K ε)
abbrev h(J K){ε}(e):=(A.K (λq n=>(Y.P C).AU q n K ε) (λ_ _ h=>Y.eA C h K e) J:∀ᶠ t in Ty J,(Y.P C).AU t.2.2 t.1 K ε)
lemma K(l):((Y.P C).t l).2=B.SP l*((Y.P C).t l).1:=by
 let i:=B.p l;let h:=A.n;let H:=(Y.W C h<|show Lf (λn:N=>B.SL (0,0) n<|A.y.P (B.p l) n) U _ from by let i:=B.p l;let H:=(A.y.l A.A.y<|B.p l).aU UL;rw[B.cR] at H;let u:=(fx B i.1).add<|H.const_smul (MH L a)⁻¹;rw[za] at u;apply u.aw;filter_upwards with n;ext<;>simp[SL,CP,i,RT.A,RT.t,lj,l2,lZ,lP,k8,l0,sQ,sh]<;>ring).bn<|Y.W C h<|fx B i.1;rw[fA,bZ] at H;apply LU H.a1<|H.aG.cm<|B.SP l;filter_upwards with n;let P:=(A.y.p i n).s;let e:=Y.v (0,0) (Y.scl A (0,0) n) (p:=i.1) (i:=i.2) P;let q:B.o i.1 i.2=l:=B.cR l;rwa[q] at e
lemma sP(l):0<(Y.P C).d l:=by
 let u:=B.Gf D l;let s:=(Y.P C).d l;let p:(C.m u).2=B.SP l*s:=Y.K C l;let v:0<=AH u (C.m u):=let h:=A.n;let⟨Z⟩:=h.P u;let e:=tD (Z.t.bn h.b)<|(Y.W C h Z.t).bn<|Y.W C h h.b;by rw[bZ,fA,bZ] at e;exact gf e<|f2 h.p (Y.u h) λn q H=>Y.z _ q H _ _
 rw[AH,p,show(C.m u).1=s from rfl,Mf _ _,<-mA,<-AM] at v;let P:2<=u.1+B.SP l*u.2:=A.o l;apply(nO v zG).lt_of_ne;intro e;rw[show u=0 by apply C.m.injective;rw[fA];exact k7 e.s<|by rw[p,<-e,rx];rfl] at P;norm_num at P
lemma V(F:Vc≃L[R] Vc):∃C:R,0<C/\∀x,l1 (F x)<=C*l1 x:=by let N:=‖F.toContinuousLinearMap‖;let hn:0<=N:=Ng _;use 2*(N+1),zB,λx=>?_;apply Ln<|HR _;rw[mA];apply mulL _ zF;exact(F.toContinuousLinearMap.a8 x).t<|MM (AR zl) (nR x) (Ng _) zL
lemma Gm:(Y.P C).Ge:=⟨(by rw[j,Vn,Y.ez]:Y.j (0,0)=0),Y.sP C,λl=>k7 rfl<|Y.K C l,(by
 let⟨M,m,H⟩:=V C.m.symm;let hL:=(S.pH 0).V;refine⟨2/((1+L)*(M*(1+L))),zL,λl=>?_⟩;let u:=B.Gf D l;let s:=(Y.P C).d l;let h:0<s:=Y.sP C l;let t:l1 (C.m u)<=(1+L)*s:=by let p:(C.m u).2=B.SP l*s:=Y.K C l;let x:(C.m u).1=s:=rfl;rw[l1,p,x,Am,ao h,AM,om];grind[add_le_add_right,mulR,sB,h.le]
 let U:2<=(1+L)*l1 u:=by apply Ln (show 2<=AH (1,B.SP l) u by simpa[AH,om] using A.o l) ((LA _).t ((DB ..).t _));apply mulR _<|DS _;rw[l1,abs_one];exact dd (B.sB l) _
 let i:=H<|C.m u;rw[uG] at i;rw[Di zB,Mc,mA,mA];exact U.t<|mulL (i.t<|mulL t m.le) zB),by let⟨M,m,h⟩:=V C.m;let e:=mP S;let hp:=S.T;refine⟨M*((MH L a)⁻¹*(1/PH.thr L δ)),zB,λl H=>?_⟩;apply Ln (LA _)<|(HC<|C.m<|B.Gf D l).t<|(h _).t _;apply mulL _ m.le;rw[Gf,DP,ao<|eZ.2 e];apply mulL _ (eZ.2 e).le;change|B.wx D l|+|B.wy D l|<=_;grind[A.A.y.g H],λK _ e=>Y.x C K e⟩
end Dw
abbrev RH.p{D}{G}(h:B.RH G):=(let⟨A⟩:Nonempty<|AN B G:=(by let⟨p,P,t⟩:=RT.T h;let⟨R⟩:=h.y.r;let H (j):=((EG j).a4<|h.s P<|dP j).ah;choose V hl hu using H;choose E c hc hc' he using hu;use!⟨h,R,p,P,t,V,hl,E,λj=>⟨_,hc j,hc' j⟩,he⟩);let⟨Y⟩:Nonempty B.Dw:=(by let⟨q,Q,h⟩:=B.Va A;let s:=B.RS q;let X:=λp=>Ax<|B.rV s p;let e (p:B.n):Lf (B.rV s p) U<|N2<|X p:=let⟨C,_,c⟩:=h p;vL (K:=C)<|f2 c (B.rQ Q) (λn H m=>by rw[B.RN _<|B.rP q n,Di<|B.rP q n,m];exact H);refine⟨X,B.As id uZ s (B.rP q) (B.rz Q) X e,?_,⟨q,B.dt Q⟩,λp u=>B.PO (.fa<|B.rP q) (e p)<|e u⟩;apply LU (e B.k) Tc (.fa λn=>by rw[B.rW,bf,fp]));let⟨C⟩:=Y.f A;⟨Y.P C,Y.Gm C,λJ K _ e=>Y.h C J K e⟩:∃P:B.Ph D,P.Ge/\∀J K:N,∀ε:R,0<ε->∀ᶠ t in Ty J,P.AU t.2.2 t.1 K ε)
end RD
open Average
section
open PH.Data
variable{L a δ:O}{S:PH L a δ}{D:S.Data}(G:SH D.t)
def Fw(j:N):Vl S.g:=λn x=>GE<|BS G j n x.1
def Ef(π:PE ..)(r:Ro ..):=∀ᶠ j in aT,∀k,Uq λn=>shf (π n) k (Fw G j n) (r n)<=dY j
lemma MQ(h):TY<|Ef G h:=by let A (j:N):Ai S.g:=λn x=>dY j<xi (h n) n (Fw G j n) x;let p (j):Uq λn=>Fq (A j n)<=4*dY j:=f1 (by
  apply f1<|G.r j;intro n H;apply Ln _<|mulL H zW;let f:=λx=>GE<|bF G j n x;change _<=4*𝔼 x,f x;rw[<-rU f];apply EE;intro x _;let F (i:F4)(_:i∈jS):0<=f (x.1,i):=gA _;change GE _<=_;by_cases h:BS G j n x.1
  ·rw[gO h];let⟨i,p⟩:=h;exact(gO p).ge.t<|oS F<|j1 i
  ·grind[Go h,sum_nonneg F]:Uq λn=>𝔼 x,Fw G j n x<=4*dY j^2) λn H=>(Jd (h n) n (dP j)<|λ_=>gA _).t (by rw[Di<|dP j,mA,<-sq];exact H);exact (TY.T zF p).m<|λr P=>f1 P λj J=>λk=>f2 J ((EG k).fm UL) λn H K=>(lx _ K _ _).t<|lN H
def Ce(r):=∀p:Ix,S.A (S.V r p)->∀i,let x:=S.oF i<|S.V r p
  Ef G S.s x/\Ef G (Cj S.s) x
end
namespace Ay
variable{Ω:N->Type*}[∀n,fT<|Ω n][∀n,ct<|Ω n](T:Pl Ω){P:Ro Ω->Prop}
structure Shl(T:Pl Ω)(P:Ro Ω->Prop)(r:Ro Ω):Prop where k:∃A:N->Ai Ω,(∀j s,¬os T s (A j) (0,0)->P s)/\∀ᶠ j in aT,∃c:R,|c|<=dY j/\Hm (λp=>GE<|os T r (A j) p) c
omit[∀n,fT<|Ω n][∀n,ct<|Ω n] in
lemma Kc(s)(A):os T s A (0,0)↔Uq λn=>A n<|s n:=by trivial
def Ly(T:Pl Ω)(P:Ro Ω->Prop):N->Ro Ω->Prop
 | 0=>P
 |n+1=>Shl T<|Ly T P n
def Pv(T)(P)(r:Ro Ω):=∀n:N,Ly T P n r
lemma TY.p(h:TY P):TY<|Pv T P:=by apply TY.t;intro n;induction n with
 |zero=>exact h
 |succ n ih=>exact(by choose A ha hs using λj=>ih _<|gM<|dP j;exact (Kr T A zl λj=>by simpa using ha j).m<|λr H=>⟨A,λj s p=>by rw[Kc] at p;aesop,H⟩)
omit[∀n,fT<|Ω n][∀n,ct<|Ω n] in
lemma Pv.B{T}{r}(h:Pv T P r):P r:=h 0
def Kx(T)(r)(A:N->N->Ai Ω):=∀k,∀ᶠ j in aT,∃c:R,|c|<=dY j/\Hm (λp=>GE<|os T r (A k j) p) c
omit[∀n,fT<|Ω n][∀n,ct<|Ω n] in
abbrev Pv.l{T}{r}(h:Pv T P r):=show∃A:_,Kx T r A/\∀s,(∀k,∃j,¬os T s (A k j) (0,0))->Pv T P s by choose A ha hs using λk=>(h<|k+1).k;exact⟨A,hs,λs u k=>let⟨j,hj⟩:=u k;by grind⟩
end Ay
namespace RD
open PH.Data
variable{L a δ:O}{S:PH L a δ}{D:S.Data}(G:SH D.t)
def JM(r):=Ce G r/\∀h:S.A r,let B:RD S:=⟨r,h⟩
  B.se D B.k->B.RH G
lemma VI:TY<|JM G:=by let t:=S.tY<|TY.T (C:=4) zF<|λj=>f1 (Nj G j) λn H=>H.t<|mulL (by simp[sq,dP,dO]) zF;let g:=S.tE D.TG;apply((S.tE<|(MQ G S.s).a<|MQ G<|Cj S.s).a<|g.a<|(LF S.pl D.m).a<|(TY.l<|λq:QA=>TY.t<|λk=>TY.t<|λj=>LF S.pl<|V G q k j).a<|t.a<|Kr S.pl (BC G) (zW:(0:R)<=4)<|PH.Data.Nj G).m;intro r⟨hv,hg',hm',hr',ht',hs'⟩;use hv;intro h B c;exact⟨⟨λi=>hg' i.1.1 i.1.2 i.2,c⟩,hm',hr',λp=>f1 (ht' p) λj J=>qo.1 J,hs'⟩
structure Admissible(B:RD S):Prop where
 s:B.se D B.k
 y:Pv S.pl (JM G) B.root
lemma Uk:∃B:RD S,Admissible G B:=by let⟨B,h,p⟩:∃B:RD S,B.GD D/\(Pv S.pl<|JM G) B.root:=let⟨r,⟨H,g⟩,a,hc⟩:=D.root<|(TY.p S.pl<|VI G).a<|S.tE D.TG;⟨⟨r,a⟩,⟨λi=>g _ i.1.2 i.2,by aesop⟩,H⟩;use B,h.s
namespace Admissible
variable{G}{B:RD S}(h:Admissible G B)
include h in
lemma r:B.RH G:=h.y.B.2 B.oc h.s
end Admissible
end RD
def rh(p:Ix):N:=p.1.natAbs+p.2.natAbs
lemma EH(p q):p+q∈Bx p (rh q):=by grind[k8,l0,CA,BL,rh]
lemma Jm(p){q}{k}(h:q∈Bx (0,0) k):p+q∈Bx p k:=by rw[BL] at h⊢;simp;omega
namespace Wn
variable(J:N)
def g(n):=(J+1)*n
abbrev F(n):=Tr<|g J n
def pl:Pl<|F J:=Ou _
def d(n):=tl<|g J n
def D(n:N)(x:F J n):Ix:=oK<|λq=>q∈Bx (0,0) (g J n)/\d J n q=x
lemma b(n):Bx (0,0) (J*n)⊆Bx (0,0) (g J n):=bm<|NM _ zG
abbrev m{n}{p}(h:p∈Bx _ _):=let H:D J n _∈Bx _ _/\d J n _=d J n p:=oH (p:=λq=>q∈Bx _ _/\d J n q=d J n p) ⟨p,h,rfl⟩;tJ _ H.1 h H.2
def o(r:Ro _)(n:N):=D J n<|r n
def y(r):=Uq λn=>o J r n∈Bx (0,0) (J*n)/\d J n (o J r n)=r n
lemma s{r}(h:y J r)(x:Ix):Uq λn=>D J n ((pl J).t x n<|r n)=o J r n+x:=f2 h ((EG<|rh x).fm UL)<|λn H hk=>by rw[show (pl J).t x n (r n)=d J n (o J r n+x) by rw[pl,oU,<-H.2,d,IA]];apply m;apply bm _<|ma (EH _ x) H.1;unfold g;grind
def VN(E:N->FS Ix):Ai<|F J:=λn x=>x∈(E n).image (d J n)
lemma k(E)(n):Fq (VN J E n)=(#((E n).image<|d J n):R)/(2*(g J n:R)+1)^2:=by rw[Fq,qC,gs,show jS.filter _=(E n).image (d J n) by ext x;simp[VN],QB];simp
structure Pp(E:N->FS Ix):Prop where
 i:Uq λn=>E n⊆Bx (0,0) (J*n)
 w:∃η:R,0<η/\∀ᶠ n:N in U,η*(n:R)^2<=#(E n)
section
variable{J}{E:N->FS Ix}
lemma Pp.S(h:Pp J E){P}(v:TY P):∃r:Ro<|F J,P r/\y J r/\Uq λn=>o J r n∈E n:=by
 let⟨q,H,f⟩:∃q:R,0<q/\Uq λn=>q<=Fq (VN J E n):=by let⟨q,H,u⟩:=h.w;use q/(2*((J:R)+1)+1)^2,zL;apply f3 u h.i<|(EG 1).fm UL;intro n Q V t;let i:qM (d J n) ↑(E n):=(tJ _).mono<|V.t<|b J n;rw[k,j4 i,DD zL zL];apply Ln _<|mulR Q<|sN _;rw[mA,<-mw];apply mulL _ H.le;apply Pw zL;let e:(1:R)<=n:=xF t;unfold g;grind
 let⟨r,w,e⟩:=v.e _ H f;let u:Uq λn=>o J r n∈E n/\d J n (o J r n)=r n:=f2 e h.i λn Q V=>let⟨p,v,W⟩:=mG.1 Q;by unfold o;rw[<-W,m _<|b _ _<|V v];grind
 use r,w,(u.a4 h.i).m zG,u.m λ_ Q=>Q.1
end
lemma t{P:N->Ix->Prop}(ε)(e:0<ε)(h:Uq λn=>(#((Bx 0<|J*n).filter<|P n):R)<=ε*(n:R)^2):∃B:Ai<|F J,(Uq λn=>Fq (B n)<=ε)/\∀r:Ro<|F J,y J r->(Uq λn=>¬B n (r n))->Uq λn=>¬P n (o J r n):=by
 use VN J<|λn=>(Bx 0<|J*n).filter<|P n,(by
  apply f1 h;intro n H;rw[k,Di zB];apply Ln (Cl.2 kq)<|H.t _;apply mulL _ e.le;apply Pw zF;let he:(n:R)<=g J n:=by exact_mod_cast np n<|SU J
  linarith);exact λr i p=>f2 p i λn H t=>λq=>H<|mG.2 ⟨_,mf.2 ⟨t.1,q⟩,t.2⟩
abbrev sparse{Ω}{T}{r:Ro Ω}{A}(h:Kx T r A):=by
 suffices TY<|λs:Ro<|F J=>∀k,y J s->∃j,Uq λn=>¬os T r (A k j) (o J s n) by exact this.m λ_ S i k=>S k i
 apply TY.t;intro k E e;let H:=dZ.cm<|8*((J:R)+1)^2;rw[rx] at H;let⟨j,⟨c,C,m⟩,hj⟩:=((h k).a4<|(To.1 H).2 _ e).ah;let⟨B,b,Q⟩:=t J (P:=λ_=>os T r<|A k j) E e (f1 ((Sw.eU (λ_=>gA _) m.1 C (dP j) J).fm UL) λn q=>by rw[gs] at q;nlinarith);use B,b,λs S i=>⟨j,Q s i S⟩
def V(f:Ix->R)(k)(p):=∀x∈Bx 0 k,¬0<f (p+x)
lemma G{f:Ix->R}{c}(h:Hm f c)(C:0<c){ε}(hε:0<ε):∃k:N,Uq λn=>(#((Bx 0<|J*n).filter<|V f k):R)<=ε*(n:R)^2:=by
 let T:0<ε*c/(8*((J:R)+1)^2):=zL;let⟨k,_,d,D,m⟩:=h.2 _ T;use k;apply f1<|(Sw.eU (λ_=>An _) m D.le T J).fm UL;intro n H;rw[dc _ zL,uL] at H;rw[<-gs,<-mul_le_mul_iff_left₀ C,SM];apply Ln _ H;apply su;intro p _;by_cases P:V f k p
 ·rw[gO P,om];exact(by linarith[show rf f k p<=0 from by unfold rf Rg;rw[ee];apply gR _<|CN _;apply kD;intro b B;rw[ee];apply gR _<|CN _;apply kD;intro a A;change f (((a:ZZ),(b:ZZ))+p)<=0;rw[Ad];exact dk.1<|P _<|Rb k<|me.2<|by simp at A B;omega]:c<=-(rf f k p-c)).t<|gQ _
 ·rw[Go P,rq];exact An _
lemma S{f:Ix->R}{c}(h:Hm f c)(C:0<c):TY<|λs:Ro<|F J=>y J s->∃x:Ix,Uq λn=>0<f (o J s n+x):=by
 intro Q e;let⟨k,K⟩:=G J h C e;let⟨B,b,u⟩:=t J Q e K;use B,b;intro s S i;let E:=λn x=>x∈Bx 0 k/\0<f (o J s n+x);let p:=λn=>oK<|E n;let q:Uq λn=>E n<|p n:=f1 (u s i S) λn H=>by unfold V at H;grind[Classical.epsilon_spec]
 let⟨x,X⟩:=sT p<|q.m λ_ H=>H.1;use x,(q.a4 X).m λ_ H=>H.2▸H.1.2
end Wn
namespace Ay
variable{Ω:N->Type*}[∀n,ct<|Ω n]
lemma eT(P:N->Prop):Uq λn=>P n↔Uq λm=>P m:=by
 by_cases h:Uq λn=>P n;·aesop
 ·grind[Ultrafilter.eventually_not]
lemma Kd{t:Type*}[dH t][ct t](T)(r)(A:t->Ai Ω)(q:N->Ix):∃s:Ro Ω,∀i x,os T s (A i) x↔Uq λn=>os T r (A i)<|q n+x:=by
 let P:=fun(i:t×Ix) n (s:Ω n)=>A i.1 n (T.t i.2 n s)↔(λi x=>Uq λn=>os T r (A i)<|q n+x) i.1 i.2;let H (F:FS<|t×Ix):Uq λn=>∃s,∀i∈F,P i n s:=by
  let⟨m,M⟩:=((ef F.a6).2 λi _=>eT<|λm=>os T r (A i.1)<|q m+i.2).ah;let u (i:t×Ix)(hi:i∈F):Uq λn=>P i n<|T.t (q m) n<|r n:=f1 (eT<|λn=>A i.1 n<|CM (T.t<|q m+i.2) r n) λn h=>by apply Iff.trans _<|M i hi;rw[CM,Ad<|q m,T.d,n1] at h;rwa[Ad<|q m]
  exact((ef F.a6).2 u).m λ_ h=>⟨_,h⟩
 let⟨s,S⟩:=(show∃r:Ro Ω,∀i,Uq λn=>P i n<|r n from by let⟨f,p⟩:=dG<|t×Ix;let V:=λj=>(jN<|j+1).image f;let⟨k,K,v⟩:=sw _<|λj=>H<|V j;refine⟨λn=>oK<|λx=>∀i∈V<|k n,P i n x,?_⟩;intro i;obtain⟨j,rfl⟩:=p i;exact f2 v (K.ev<|EG j) λn h ht=>oH (h (k n) LR) _ zG);use s;intro i x;constructor;·exact λh=>let⟨n,Q,w⟩:=((S (i,x)).a4 h).ah;Q.1 w
 ·exact λh=>(S (i,x)).m λ_ W=>W.2 h
end Ay
namespace PH.Data
variable{L a δ:O}{S:PH L a δ}(D:S.Data)
def B(i:F4):Ai S.c:=λn x=>D.e.m n (S.r n x,i)
def JL(S:PH L a δ)(d:Ix)(i:F4):Ai S.c:=λn x=>v (S.r n x,i)=v (S.r n<|S.pl.t d n x,i)
def lE(i:F4)(c:b9 3)(a:QQ):Ai S.c:=λn x=>D.j n (S.r n x) i c<(a:R)
abbrev QE:=dJ⊕F4⊕Ix×F4⊕F4×b9 3×QQ⊕N×N
def pb(A:N->N->Ai S.c):QE->Ai S.c
 | .inl t3=>S.w
 |.inl tX=>D.m
 |.inr (.inl r)=>D.B r
 |.inr (.inr (.inl (d,r)))=>JL S d r
 |.inr (.inr (.inr (.inl (r,c,t))))=>D.lE r c t
 |.inr (.inr (.inr (.inr (k,j))))=>A k j
end PH.Data
namespace RD
variable{L a δ:O}{S:PH L a δ}{B B':RD S}{D:S.Data}{G:SH D.t}{q:N->Ix}
open PH.Data
def lk(B:RD S)(B':RD S)(q:N->Ix)(M):=∀x:Ix,os S.pl B'.root M x↔Uq λn=>os S.pl B.root M<|q n+x
structure Transport(B B':RD S)(G:SH D.t)(q:N->Ix):Prop where
 uE:Admissible G B
 T:Admissible G B'
 aV:lk B B' q S.w
 mr:lk B B' q D.m
 lV:∀i,lk B B' q<|D.B i
 aE:∀d i,lk B B' q<|JL S d i
 lE:∀i c t,lk B B' q<|D.lE i c t
abbrev Admissible.T(h:Admissible G B)(J):=show TY<|λr:Ro<|Wn.F J=>Wn.y J r->(Uq λn=>os S.pl B.root D.m<|_)->∃b:RD S,Transport B b G<|Wn.o J r by let⟨A,a,P⟩:=h.y.l;apply(Wn.sparse J a).m;intro r q Q m;let⟨s,H⟩:=Kd S.pl B.root (D.pb A)<|Wn.o J r;let e:=(H (.inl tX) (0,0)).2<|f1 m (λn p=>by rw[show(0,0)=(0:Ix) from rfl,cP];exact p);let b:RD S:=⟨s,by exact e.m λ_ p=>p.1⟩;exact⟨b,h,by use ((b.oA D.se b.k).1 e),P s ?_;intro k;let⟨j,u⟩:=q Q k;refine⟨j,?_⟩;intro e;let⟨n,v,h2⟩:=(((H (.inr (.inr (.inr (.inr (k,j))))) (0,0)).1 e).a4 u).ah;rw[show(0,0)=(0:Ix) from rfl,cP] at v;trivial,H (.inl t3),H (.inl tX),λi=>H (.inr (.inl i)),λd i=>H (.inr (.inr (.inl (d,i)))),λi c t=>H (.inr (.inr (.inr (.inl (i,c,t)))))⟩
def b(B:RD S)(q:N->Ix)(x:Ix)(n:N):B.n:=if h:S.A _ then⟨q n+x,h⟩ else B.k
namespace Transport
variable(H:Transport B B' G q)
include H in
lemma c(p:B'.n):Uq λn=>(B.b q p n).1=q n+p:=by let h:Uq λn=>S.A<|S.V _ _:=(H.aV p).1 p.2;grind[b]
include H in
lemma Iv{x}(h:¬S.A (S.V B'.root x)):Uq λn=>¬S.A (S.V B.root<|q n+x):=qo.2<|mt (H.aV x).2 h
include H in
lemma M(p:B'.n){M}(h:lk B B' q M):os S.pl B'.root M p↔Uq λn=>os S.pl B.root M<|B.b q p n:=by rw[h p];exact o5<|(H.c p).m zG
include H in
lemma Oy(p):B'.se D p↔Uq λn=>B.se D<|B.b q p n:=by
 rw[se,<-B'.oA D.se p];exact(H.M p H.mr).trans
 <|o5 (.fa λ_=>B.oA D.se _)
include H in
lemma y(p)(i):B'.lV D (B'.o p i)↔Uq λn=>B.lV D<|B.o (B.b q p n) i:=by
 rw[o,H.T.r.y.v];exact(H.M p<|H.lV i).trans
 <|o5 (.fa λn=>(H.uE.r.y.v (B.b q p n,i)).symm)
lemma Pe{C:RD S}(p z:C.n)(i:F4){d}(D:d+p.1=z.1):os S.pl C.root (JL S d i) p↔C.o p i=C.o z i:=by
 rw[o,o,<-C.si];let e (n):S.pl.t d n (S.V C.root p n)=S.V C.root z n:=by unfold PH.V;rw[<-D,CM,CM,S.pl.d,n1]
 apply o5 (.fa λn=>by change v (F:=S.f n) _=v (F:=S.f n) (S.r n<|S.pl.t d n<|S.V C.root p n,i)↔_;rw[e];rfl)
include H in
lemma yc{p z}{i j}(h:B'.o p i=B'.o z j):Uq λn=>B.o (B.b q p n) i=B.o (B.b q z n) j:=by have he:i=j:=B'.SR (i:=(p,i)) (j:=(z,j)) h;subst j;exact(show B'.o p i=B'.o z i↔Uq λn=>B.o _ i=B.o _ i from by rw[<-Pe p z i<|ub _ _,H.M p<|H.aE (z.1-p.1) i];apply o5;grind[f2 (H.c p)<|H.c z,Pe]).1 h
variable{C:RD S}
section
variable(h:C.GD D){p:C.n}{i:F4}{c:b9 3}{t:QQ}
include C h p i c t
lemma OX(T:os S.pl C.root (D.lE i c t) p):C.Ej D p i c<=t:=Lt (h.G p i c)<|T.m λ_ n=>lF n
lemma Gl(T:¬os S.pl C.root (D.lE i c t) p):(t:R)<=C.Ej D p i c:=gf (h.G p i c)
 <|(qo.2 T).m λ_ n=>dk.1 n
end
include H in
abbrev py(p:B'.n)(i:F4)(c):=show Lf _ U<|N2<|B'.Ej D p i c by
 apply To.2;constructor
 ·intro a A;let⟨t,Q,T⟩:=gU A;let h:=mt (OX H.T.r.y) T.neG;rw[H.M p<|H.lE i c t] at h;exact f1 (qo.2 h) λn P=>Q.te<|Gl H.uE.r.y P
 ·intro a A;let⟨t,Q,T⟩:=gU A;let h:=by_contra λP=>Q.neG<|Gl H.T.r.y P;rw[H.M p<|H.lE i c t] at h;exact f1 h λn P=>LL (OX H.uE.r.y P) T
include H in
lemma Cy(p:B'.n)(i):Lf (λn=>B.SP<|B.o (B.b q p n) i) U
  <|N2<|B'.SP<|B'.o p i:=H.py p i 0
end Transport
end RD
namespace Ay
lemma Kb(a b:R):|a|<=|b|+|a-b|:=zG
def UE(f g:Ix->R)(ε):=∀p:Ix,|f p-g p|<=ε
def Kg(f:Ix->R)(c):=Hm f c/\∀k:N,0<k->∃d:R,RM (λp=>|rf f k p-c|) d
section
variable{f g:Ix->O}{a b ε:O}
lemma UE.r(h:UE f g ε)(u v)(i j):|Rg f u v i j-Rg g u v i j|<=ε:=by
 let e:=(An _).t<|h (0,0);rcases i.eq_zero_or_pos with rfl|hi;·simp[Rg,e]
 rcases j.eq_zero_or_pos with rfl|hj;·simp[Rg,e]
 unfold Rg;rw[<-Ed];apply(AE ..).t;apply jO zG;intro y _;rw[<-Ed];apply (AE ..).t<|jO zG λ_ _=>h _
lemma UE.D(h:UE f g ε)(k)(c:|a-b|<=ε):UE (λp=>|rf f k p-a|) (λp=>|rf g k p-b|)<|2*ε:=λp=>(abs_abs_sub_abs_le ..).t (by rw[c9,eP];exact(AS ..).t (Aa (UE.r (λq=>h _) ..) c))
abbrev RM.d(h:RM f a):=show Lf _ U<|N2 a by exact nm.2<|λt T=>let⟨m,hm⟩:=h tX tX t T;f1 ((EG m).fm UL)<|λn hn=>by tauto
lemma RM.l(h:RM f a)(k:RM g b)(F:∀p,f p<=g p):a<=b:=by exact LO h.d k.d<|λn=>EE λ_ _=>EE λ_ _=>F _
lemma UE.m(h:UE f g ε)(F:RM f a)(G:RM g b):|a-b|<=ε:=gX (F.d.bn G.d).abs λ_=>h.r ..
lemma Kz(h:∀ε:R,0<ε->∃g b,UE f g ε/\RM g b):∃a:R,RM f a:=by let v:=λn=>Rg f tX tX n n;let V:Lf v U<|N2<|Ax v:=let⟨g,b,e,G⟩:=h _ oP;lI (M:=|b|+2) (f1 (nm.1 G.d _ oP) (λn H=>by grind[Dq,(Kb ..),e.r true true n n,aL (Rg f true true n n) (Rg g true true n n) b]));exact⟨Ax v,(λu w t T=>let⟨g,b,e,G⟩:=h (t/4) zB;let c:=gX (V.bn G.d).abs λ_=>e.r ..;let⟨m,p⟩:=G u w (t/4) zB;⟨m,λi P j J=>by rw[aC] at c;apply LL<|aL _ b _;grind[e.r u w i j]⟩)⟩
lemma UV(h:∀ε:R,0<ε->∃g b,UE f g ε/\Kg g b):∃a:R,Hm f a:=by let⟨a,H⟩:=Kz λt T=>let⟨g,b,e,G⟩:=h t T;⟨g,b,e,G.1.1⟩;let A (k:N)(hk:0<k):∃d,RM (λp=>|rf f k p-a|) d:=Kz (λt T=>let⟨g,b,e,G⟩:=h _<|Hp T;by grind[G.2 k hk,e.D k<|e.m H G.1.1]);exact⟨a,H,λt T=>let⟨g,b,e,G⟩:=h (t/4) zG;let⟨k,hk,d,D,m⟩:=G.1.2 _<|Hp T;let⟨c,C⟩:=A k hk;⟨k,hk,c,LL (Kb _ d)<|xO D<|(e.D k<|e.m H G.1.1).m C m,C⟩⟩
end
open TopologicalSpace
variable{Ω:N->Type*}[∀n,fT<|Ω n][∀n,ct<|Ω n]{T:Pl Ω}
abbrev Pred.a{f g}{M}(h:Pred T f g M):=show TY<|λr=>Kg _ _ by
 choose D hD using λk=>Pc T<|h.D k;apply(h.H.a<|h.W.a<|TY.t<|λk=>(hD k).r).m;intro r⟨hr,hc,hs⟩;use hr;rintro(_|k) hk;·omega
 ·exact⟨_,by rw[<-gY<|h.d hc k];exact hs k⟩
def UU(f:Ix->R):Prop:=∃c:R,Hm f c/\∀p:Ix,0<f p->0<c
variable{K:Type*}[cF K][g1 K][cO K][gZ K](T)(A:Ai Ω)(v:∀n,Ω n->K)
def tv(A:Ai Ω)(v:∀n,Ω n->K)(f:K->R):Vl Ω:=λn x=>if A n x then f<|v n x else 0
omit[∀n,fT<|Ω n][∀n,ct<|Ω n][cO K][gZ K] in
lemma Tt(f:C(K,R)):BD (tv A v f) ‖f‖:=by
 intro n x;unfold tv;split;·exact f.norm_coe_le_norm _
 ·simp
omit[∀n,fT<|Ω n][∀n,ct<|Ω n][cO K][gZ K] in
lemma Te{f g:C(K,R)}{ε}(hε:0<=ε)(h:∀k,|f k-g k|<=ε) (r):UE (T.fld r<|tv A v f) (T.fld r<|tv A v g) ε:=λp=>let s:=CM (T.t p) r;Lt (((Tt A v f).s s).bn<|(Tt A v g).s s).abs<|by filter_upwards with n;grind[DH,tv]
def OT(f:C(K,R))(j:N):C(K,R):=⟨λx=>uP (f x-dY j) 0,(f.continuous.sub Cc).max Cc⟩
lemma Uo:TY<|λr=>∀f:C(K,R),∃c:R,Hm (T.fld r<|tv A v f) c/\((∀k,0<=f k)->∀p,0<T.fld r (tv A v f) p->0<c):=by
 let d:=denseSeq C(K,R);choose g hg using λi=>Pc T<|Tt A v<|d i;let H:=TY.t<|λi=>(hg i).a;apply(H.a (TY.t (λi=>TY.t (λj=>(show TY<|λr=>UU _ from by
  let⟨g,hg⟩:=Pc T<|Tt A v<|OT (d i) j;let H (n)(x:Ω n):0<=tv A v (OT (d i) j) n x:=by
   unfold tv;split;·exact lX ..
   ·exact LR
  exact(hg.p H).m λ_ P=>⟨_,P⟩))))).m;intro r⟨P,hs⟩ f;let U (ε:R)(hε:0<ε):∃i,∀k,|f k-d i k|<=ε:=let⟨i,h⟩:=(denseRange_denseSeq C(K,R)).exists_dist_lt f hε;⟨i,λk=>by rw[<-Dq];exact(ContinuousMap.dist_apply_le_dist _).t h.le⟩;let⟨c,m⟩:=UV (f:=T.fld r<|tv A v f) λε hε=>let⟨i,h⟩:=U ε hε;⟨_,_,Te T A v hε.le h r,P i⟩;use c,m;intro F p Q;let⟨j,hj⟩:=((To.1 dZ).2 _<|Hp Q).ah;let⟨i,h⟩:=U _<|dP j;let a:=OT (d i) j;let ha (k):a k<=f k:=eO zG<|F k;let e (k):|f k-a k|<=2*dY j:=by rw[Ao zG];let h':d i k-dY j<=a k:=Lx ..;grind
 let hw:=(c1.1<|Te T A v (by have:=dP j;positivity) e r p).2;let⟨b,u,B⟩:=hs i j;apply lO (B p ?_) (u.1.l m.1 λp=>by
  let s:=CM (T.t p) r;apply LO ((Tt A v a).s s)
  <|(Tt A v f).s s;intro n;unfold DH tv;grind);grind
def TF{V}[cF V](T:Pl Ω)(A)(v)(r):=∀f:V->R,CT f->∃c:R,Hm (T.fld r<|tv A v f) c/\((∀k,0<=f k)->∀p,0<T.fld r (tv A v f) p->0<c)
lemma bT{V}[NA V][ProperSpace V][gZ V](v:∀n,Ω n->V){M}(m:0<M)(h:∀n x,A n x->‖v n x‖<=M):TY<|TF T A v:=by
 let W:=cB (0:V) M;have:g1 W:=isCompact_iff_compactSpace.1 (iC ..);let u:=λn x=>if h':A n x then(⟨v n x,zD⟩:W) else⟨0,Metric.mem_closedBall.2<|(f6 _).le.t m.le⟩;apply(Uo T A u).m;intro r Q f hf;let g:C(W,R):=⟨f∘po,zg⟩;let⟨c,P,q⟩:=Q g;rw[(show tv A u g=tv A v f by
  funext n x;by_cases p:A n x
  ·simp[tv,u,p,Dp];rfl
  ·simp[tv,p])] at P q;exact⟨c,P,zB⟩
end Ay
namespace RD
variable{L a δ:O}{S:PH L a δ}
section
variable(B:RD S)
abbrev Kn:=Option<|F4
abbrev Bu(d):=F4->(b9 d->R)×(b9 3->R)
abbrev GB(d):=B.n->F4->b9 d->R
variable(D:S.Data){d:N}
def SS:Kn->B.n->Prop
 | none,p=>B.se D p
 |some i,p=>B.lV D<|B.o p i
def bu(v:B.GB d)(p:B.n):Bu d:=λi=>if B.lV D<|B.o p i then(v p i,B.Ej D p i) else 0
def rB(v:B.d d):=B.bu D<|λp i=>v<|B.o p i
def RV(v)(k)(f:Bu d->R):=(B.BZ λp=>if B.SS D k p then f<|B.rB D v p else 0:Ix->R)
structure Ms(v:B.d d):Prop where
 s:∃K:R,0<K/\∀l,∀j,|v l j|<=K
 y:∀k:Kn,∀f:Bu d->R,CT f->∃c:R,Hm (B.RV D v k f) c/\((∀x,0<=f x)->∀p,B.SS D k p->0<f (B.rB D v p)->0<c)
variable{B D}
namespace Ph
variable(P:B.Ph D)
def j{d:N}(x:(b9 d->R)×(b9 3->R)):CW d:=(x.1,x.2 0,(P.A<|(MH L a)⁻¹•(x.2 1,x.2 2)).1)
lemma r:CT<|P.j (d:=d):=by unfold j;fun_prop
lemma p{p}{r}(v:B.d d)(h:B.lV D<|B.o p r):P.j (B.rB D v p r)=P.f v (B.o p r):=by rw[rB,bu,ip h];rfl
lemma l(v:B.d d)(r:F4)(f):P.V v r f=B.RV D v (some r) (λx=>f<|P.j<|x r):=by
 unfold V RV;congr 1;funext p;rw[SS];split;·exact cA f (P.p v<|by trivial).s
 ·rfl
lemma z(v:B.d d)(f):P.F v f=B.RV D v none (λx=>f<|P.j∘x):=by
 unfold F RV;congr 1;funext p;rw[SS];split
 ·rename_i h;exact cA f<|gY λi=>(P.p v<|P.y.c h i).s
 ·rfl
lemma md{v:B.d d}(h:B.Ms D v):P.Gen v:=by
 use h.s
 ·intro r f F;let g:=λx:Bu d=>f<|P.j<|x r;let⟨c,C,e⟩:=h.y (some r) g<|F.cp<|P.r.cp<|nY r;use c,by rw[P.l];exact C,?_;intro n l Q hl H;let p:=(B.p l).1;let q:B.o p r=l:=Q▸(B.cR l);let a:B.lV D<|B.o p r:=by rwa[q]
  apply e (λx=>n _) p a;unfold g;rwa[P.p _ a,q]
 ·exact λf F=>let⟨c,C,e⟩:=h.y none (λx:Bu d=>f<|P.j∘x)<|F.cp<|continuous_pi λi=>P.r.cp<|nY i;⟨c,by rw[P.z];exact C,λn p H hv=>let q:P.j∘B.rB D v p=P.f v∘B.o p:=gY λi=>P.p v<|P.y.c H i;e (λx=>n _) p H<|by grind⟩
end Ph
end
variable{B B':RD S}{D:S.Data}{G:SH D.t}{q:N->Ix}
open PH.Data
section
variable{d J:N}{V:N->B.GB d}{v:B'.d d}
def ku(B:RD S)(x:Ix):B.n:=if h:S.A _ then⟨x,h⟩ else B.k
def wm(B:RD S)(D:S.Data)(J:N)(k:Kn):Ai<|Wn.F J:=λn x=>S.A (S.V B.root<|Wn.D J n x)/\B.SS D k (B.ku<|Wn.D J n x)
def wD(B:RD S)(D){d}(J)(V:N->B.GB d):=(λn x=>B.bu D (V n)<|B.ku<|Wn.D J n x:∀n,Wn.F J n->Bu d)
def Er(B:RD S)(D){d}(J)(V:N->B.GB d)(r):=∀k:Kn,TF (Wn.pl J) (B.wm D J k) (B.wD D J V) r
lemma GD.W(h:B.GD D)(J){K}(H:0<K)(v:∀n p i j,|V n p i j|<=K):TY<|B.Er D J V:=by
 apply TY.l;intro k;apply bT _ _ _ (M:=K+L+1/PH.thr L δ)
 ·have:=S.T;have:=(S.pH 0).V;positivity
 ·exact λn x _=>(let p:=B.ku<|Wn.D J n x;(by
   let c:=K+L+1/PH.thr L δ;let ht:=S.T;let hL:=(S.pH 0).V;let C:0<=c:=zB;apply(Pn C).2;intro i;rw[bu];split
   ·rename_i H;let hh:=h.g H;apply eO
    ·apply(Pn C).2;intro j;rw[na];grind
    ·apply(Pn C).2;intro j;rw[na];change|B.Ej D p i j|<=c;fin_cases j;·exact(B.sB _).t zG
     ·change|B.wx D _|<=c;grind
     ·change|B.wy D _|<=c;grind
   ·rwa[norm_zero]:‖B.bu D (V n) p‖<=K+L+1/PH.thr L δ))
def Nf(B B':RD S)(D){d}(q)(V:N->B.GB d)(v:B'.d d):=∀p:B'.n,∀i,B'.lV D (B'.o p i)->Lf (λn=>V n (B.b q p n) i) U (N2<|v<|B'.o p i)
namespace Transport
variable(H:Transport B B' G q)
include H in
lemma pY(k)(p:B'.n):Uq λn=>B.SS D k (B.b q p n)↔B'.SS D k p:=by
 rw[(show B'.SS D k p↔Uq λn=>B.SS D k<|B.b q p n by cases k with
  |none=>exact H.Oy _
  |some i=>exact H.y ..)];exact eT _
variable{r:Ro<|Wn.F J}
abbrev md(H:Transport B B' G<|Wn.o J r)(h:Nf ..)(i:Wn.y J r)(t:B.Er D J V r)(b):=(by use b;intro k f F;let⟨c,C,e⟩:=t k f F;rw[(show(Wn.pl J).fld r _=B'.RV D v k f from by
  funext x;let s:=CM ((Wn.pl J).t x) r;let g:=tv (B.wm D J k) (B.wD D J V) f;let e:Uq λn=>Wn.D J n (s n)=Wn.o J r n+x:=Wn.s J i x;suffices Lf (DH s g) U<|N2<|B'.RV D v k f x from this.limUnder_eq;by_cases X:S.A<|S.V B'.root x
  ·let p:B'.n:=⟨x,X⟩;let q:Uq λn=>S.A<|S.V B.root<|Wn.o J r n+x:=(H.aV x).1 X;let w:=H.pY k p;let C:B'.RV D v k f x=if B'.SS D k p then f<|B'.rB D v p else 0:=B'.ND _ p;rw[C];by_cases Q:B'.SS D k p
   ·rw[ip Q];apply((F.aj _).cp (by
     apply g2.2;intro i;let e:=H.pY (some i) p;unfold rB bu;by_cases P:B'.lV D<|B'.o p i
     ·rw[ip P];apply((h p i P).a3<|g2.2<|λc=>H.py p i c).aw;filter_upwards[e] with n Q;rw[ip<|show B.lV D _ from Q.2 P]
     ·rw[In P];apply Tc.aw;filter_upwards[e] with n Q;rw[In<|by tauto]:Lf (λn=>B.bu D (V n)<|B.b (Wn.o J r) p n) U
  <|N2<|B'.rB D v p)).aw;apply f3 e q w;intro n P a b;unfold DH g tv wm wD;rw[P,ip<|show S.A _/\B.SS D k (B.ku<|Wn.o J r n+x) from⟨a,b.2 Q⟩];rfl
   ·rw[In Q];exact Tc.aw<|f2 e w λn P b=>by unfold DH g tv wm;rw[P,In<|by tauto]
  ·let z:B'.RV D v k f x=0:=by rw[RV,BZ,eX X]
   rw[z];apply Tc.aw;apply f2 e<|H.Iv X;intro n P a;unfold DH g tv wm;grind)] at C e;use c,C;intro u p q hf';apply e u p;rwa[RV,B'.ND,ip q]:B'.Ms D v)
end Transport
end
structure LD(G:SH D.t)(B:RD S){d:N}(v:B.d d):Prop where
 root:Admissible G B
 md:B.Ms D v
 y:B.G D v
 Sn:B.SN D v
 c:∃j,∀l,B.lV D l->v l j=1
 SP:∃j,∀l,B.lV D l->v l j=B.SP l
def fP(B:RD S):B.d 2:=λl=>![1,B.SP l]
abbrev Og(B:RD S)(l)(j):=(by
 fin_cases j;·exact abs_one.le.t (S.pH 0).g
 ·exact B.sB _:|B.fP l j|<=L)
lemma KD(G:SH D.t):∃B:RD S,LD G B B.fP:=by let⟨B,h⟩:=Uk G;let V:N->B.GB 2:=λ_ p i=>B.fP<|B.o p i;let⟨E,e,m⟩:=(by
 let⟨c,C,m⟩:=h.r.d;refine⟨λn=>vs _ n n,⟨.fa λn=>?_,c/2,Hp C,?_⟩,λ_ _ P=>(MV.1 P).2⟩
 ·rw[om];exact λ_ P=>Rb _ (MV.1 P).1
 ·apply f1<|(RM.v m.1<|Hp C).fm UL;intro n hn;grind:∃E,Wn.Pp 1 E/\∀n,∀p∈E n,os S.pl B.root D.m p);let⟨r,⟨t,q⟩,P,Q⟩:=e.S ((h.T 1).a (h.r.y.W (V:=V) 1 (S.pH 0).V (λ_ _ _ _=>B.Og ..)));let⟨b,H⟩:=t P<|Q.m λn=>m n _;exact⟨b,H.T,H.md (by
  intro p i _;apply g2.2;intro j;fin_cases j;·exact Tc
  ·exact H.Cy p i) P q ⟨L,(S.pH 0).V,b.Og⟩,(by
   intro p _ j;fin_cases j;·exact rI.1 (RO b.o b.SP) p
   ·exact rI.1 (dw b.o b.SP) p),((λh=>by
    intro q H;let m:=λi=>b.SP<|b.o b.k i;let e (i):q 0+m i*q 1=0:=by simpa[fP,Fin.sum_univ_two,m] using(H _<|h.r.y.c h.s i)
    let hn:m 0≠m 1:=SZ.1<|f0.1<|(S.pH 0).p.te<|b.g (i:=(b.k,0)) (j:=(b.k,1)) zF;let z:q 1=0:=zG;funext i;fin_cases i;·simpa[z] using e 0
    ·exact z) H.T),⟨0,λ_ _=>rfl⟩,1,λ_ _=>rfl⟩
section
variable{d J t:N}{v:B.d d}{C ε:O}{E:N->cN Ix}{z:N->B.n->F4->O}
def Ti(E:N->cN Ix)(D)(v:B.d d)(C)(z:N->B.n->F4->R)(J t)(ε)(n):=(Bx (0,0)<|J*n).filter λq=>q∈E n/\¬B.FN D v C (z n) q t ε
def NY(B:RD S)(D:S.Data)(F:N->FS Ix)(k n):=(F n).biUnion λx=>(Bx x k).filter<|os S.pl B.root D.m
lemma Qp{F}(h:Wn.Pp J F)(k)(e:∀n,∀x∈F n,∃y∈Bx x k,os S.pl B.root D.m y):Wn.Pp (J+k)<|B.NY D F k:=by
 let⟨q,hη,H⟩:=h.w;use ?_,q/(2*(k:R)+1)^2,zL,?_
 ·refine f2 h.i ((EG 1).fm UL) λn p ht=>?_;intro y Y;let⟨x,X,P⟩:=j9.1 Y;apply bm _<|ma (mf.1 P).1<|p X;nlinarith
 ·apply f1 H;intro n p;let V:=B.NY D F k n;let c:#(F n)<=#V*(2*k+1)^2:=let H:F n⊆V.biUnion (λy=>Bx y k):=λx X=>let⟨y,Y,hz⟩:=e n x X;j9.2 ⟨y,j9.2 zG,mX.1 Y⟩;((CL H).t kx).t (by simp[Cx,sK]);rw[Dd,Di zL];exact p.t<|xF c
lemma Qo(h:B.RH G)(hg:∀s:N,∀b:O,0<b->MC J E (λn q=>B.GN D (z n) q s b))(hf:¬MC J E (λn q=>B.FN D v C (z n) q t ε)):∃J' t':N,∃F:N->FS Ix,Wn.Pp J' F/\(∀n,∀x∈F n,os S.pl B.root D.m x/\¬B.FN D v C (z n) x t' ε)/\∀m:N,∀b:O,0<b->Uq λn=>∀x∈F n,B.GN D (z n) x m b:=by
 let⟨k,s,u,X,hX,P⟩:∃k:N,∃s:N->N,Lf s U aT/\∃F:N->FS Ix,Wn.Pp J F/\∀n,∀x∈F n,¬B.FN D v C (z n) x t ε/\B.GN D (z n) x (s n) (dY<|s n)/\∃y∈Bx x k,os S.pl B.root D.m y:=by
  let⟨w,T,P⟩:∃η:R,0<η/\∀ᶠ n:N in U,η*(n:R)^2<=#(Ti E D v C z J t ε n):=(by unfold MC at hf;push d2 at hf;tauto);let f:=λx=>GE<|(os S.pl B.root D.m) x;let⟨c,hc,Z⟩:=h.d;let L:0<w/4:=zL;let⟨k,a⟩:=Wn.G J Z hc L;let W:=λn=>(Bx (0,0)<|J*n).filter<|Wn.V f k;let V:=λj n=>(Bx (0,0)<|J*n).filter λq=>q∈E n/\¬B.GN D (z n) q j (dY j);let e (j):Uq λn=>(#(V j n):O)<w/4*(n:O)^2:=hg j _ (dP j) _ L;let⟨s,u,hv⟩:=sw _ e;let R:=Ti E D v C z J t ε;let F:=λn=>R n\(V (s n) n∪W n);refine⟨k,s,u,F,⟨?_,w/2,Hp T,?_⟩,?_⟩;·exact .fa λ_ _ Q=>(mf.1 (kg.1 Q).1).1
  ·apply f3 P a hv;intro n K r A;let H:#(R n)<=#(F n)+(#(V (s n) n)+#(W n)):=zG;let l:=Cl (α:=O)|>.mpr H;push_cast at l;change(#(W n):O)<=_ at r;change w*(n:O)^2<=#(R n) at K;linarith only[l,r,K,A (s n) LR]
  ·intro n x p;let⟨p,hb⟩:=kg.1 p;let⟨hi,ha,d⟩:=mf.1 p;refine⟨d,?_,?_⟩;·grind
   ·let M:¬Wn.V f k x:=zG;unfold Wn.V at M;push d2 at M;let⟨y,Y,P⟩:=M;refine⟨x+y,Jm _ Y,?_⟩;by_contra e;exact P.bW<|Go e
 let F:=B.NY D X k;refine⟨J+k,t+k,F,Qp hX k zG,?_,?_⟩;·exact λn y Y=>let⟨x,p,Q⟩:=mem_biUnion.1 Y;let⟨g,Z⟩:=mf.1 Q;⟨Z,λe=>(P n _ p).1<|let⟨Q,q,H⟩:=e;⟨Q,q,λp P=>H p<|ma P<|mX.1 g⟩⟩
 ·exact λm b hb=>f2 (u.ev<|EG<|m+k) ((To.1<|dZ.cp u).2 _ hb) λn K a=>λy Y=>let⟨x,p,Q⟩:=mem_biUnion.1 Y;(λh A=>by let e:Bx y m⊆Bx x (s n):=λ_ P=>bm K<|ma P<|(mem_filter.mp Q).left;exact⟨λp P c=>(h.1 p (e P) c).t A,λp u P U i H l=>(h.2 p u (e P) (e U) i H l).t A⟩) (P n x p).right.left<|LT.lt.le a
end
variable{d:N}{v:B.d d}{w:B'.d d}
def Cvr(B B':RD S)(D){d}(v:B.d d)(w:B'.d d):=∀l,B.lV D l->∀j,∃L,B'.lV D L/\‖w L-v l‖<=dY j
lemma Cvr.bound(h:Cvr B B' D v w){K}{θ:b9 d->R}(b:∀p,B'.lV D p->|∑j,w p j*θ j|<=K):∀l,B.lV D l->|∑j,v l j*θ j|<=K:=by intro l L;choose u hu he using h l L;let H:Lf (λk=>w<|u k) aT<|N2<|v l:=nm.2<|λε e=>f1 ((To.1 dZ).2 _ e) (by grind[de]);let c:CT<|λx:b9 d->R=>|∑i,x i*θ i|:=zg;exact gX ((c.aj _).cp H) zB
lemma Cvr.Sn(h:Cvr B B' D v w)(s:B.SN D v):B'.SN D w:=λθ hθ=>s θ λl L=>g3.1<|((h.bound zG) l L).antisymm<|An _
def OQ(B:RD S)(D){d}(v:B.d d)(q:N->Ix):=∀l,B.lV D l->∀j,∃x:Ix,Uq λn=>∃p:B.n,p.1=q n+x/\B.lV D (B.o p<|B.rol l)/\‖v (B.o p<|B.rol l)-v l‖<dY j
lemma Ms.r(h:B.Ms D v)(J):TY<|λr:Ro<|Wn.F J=>Wn.y J r->B.OQ D v (Wn.o J r):=by
 let V (l:B.W)(hl:B.lV D l)(j:N):TY<|(fun(l:{l:B.W//B.lV D l})(j:N)(r:Ro<|Wn.F J)=>Wn.y J r->∃x:Ix,Uq λn=>∃p:B.n,p.1=Wn.o J r n+x/\B.lV D (B.o p<|B.rol l.1)/\‖v (B.o p<|B.rol l.1)-v l.1‖<dY j) ⟨l,hl⟩ j:=by
  let i:=B.rol l;let f:=λx:Bu d=>uP (dY j-‖(x i).1-v l‖) 0;let⟨c,C,e⟩:=h.y (some i) f (by fun_prop);let P:B.o (B.p l).1 i=l:=B.cR l;apply(Wn.S J C (e (λ_=>lX _ _) _ (by rwa[SS,P]) (by unfold f rB bu;rw[P,ip hl];simp_all[bf,norm_zero,bZ,lO (dP _) (Lx ..)]))).m;intro r q Q;let⟨x,X⟩:=q Q;use x;apply f1 X;intro n H;unfold RV BZ at H;split at H
  ·rename_i w;let p:B.n:=⟨Wn.o J r n+x,w⟩;change 0<(if B.SS D (some i) p then f<|B.rB D v p else 0) at H;rw[SS] at H;split at H
   ·rename_i u;use p,rfl,u;unfold f rB bu at H;rw[ip u,g4] at H;bound
   ·order
  ·order
 exact(TY.l<|λl:{l:B.W//B.lV D l}=>TY.t<|λj=>V l l.2 j).m λ_ q Q l hl j=>q ⟨l,hl⟩ j Q
lemma Transport.QJ(H:Transport B B' G q)(u:B.OQ D v q)(V:∀p:B'.n,∀i,B'.lV D (B'.o p i)->Lf (λn=>v<|B.o (B.b q p n) i) U (N2<|w<|B'.o p i)):Cvr B B' D v w:=λl L j=>let⟨x,X⟩:=u l L j;let p:B'.n:=⟨x,(H.aV x).2<|f1 X<|λn h=>by aesop⟩;let i:=B.rol l;let P:Uq λn=>B.lV D (B.o (B.b q p n) i)/\‖v (B.o (B.b q p n) i)-v l‖<dY j:=f2 X (H.c p) λn h hk=>zG;let e:=(H.y p i).2<|P.m λ_ h=>h.1;⟨_,e,Lt ((V p i e).sc<|v l).norm<|P.m λ_ h=>h.2.le⟩
variable{z:N->B.n->F4->O}{g:B'.W->O}
def Vi(B:RD S)(D)(q:N->Ix)(z:N->B.n->F4->R):=∀t:N,∀ε:R,0<ε->Uq λn=>B.GN D (z n) (q n) t ε
def Od(B B':RD S)(D)(q)(v:B.d d)(w:B'.d d):=∀p:B'.n,∀i,B'.lV D (B'.o p i)->Lf (λn=>v<|B.o (B.b q p n) i) U (N2<|w<|B'.o p i)
def NW(B B':RD S)(D)(q)(z:N->B.n->F4->R)(g:B'.W->R):=∀p:B'.n,∀i,B'.lV D (B'.o p i)->Lf (λn=>z n (B.b q p n) i) U (N2<|g<|B'.o p i)
namespace Transport
variable(H:Transport B B' G q)
include H in
lemma cy(p:B'.n){t}(T:rh p<=t):Uq λn=>(B.b q p n).1∈Bx (q n) t:=f1 (H.c p) λn h=>by grind[bm T (EH ..)]
include H in
lemma QG{K}(b:∀l,∀j,|v l j|<=K):∃w:B'.d d,Od B B' D q v w/\∀l,∀j,|w l j|<=K:=let f:=λl n=>v<|B.o (B.b q (B'.p l).1 n) (B'.p l).2;let w:=λl j=>Ax<|λn=>f l n j;let e (l)(j):Lf (λn=>f l n j) U _:=lI (.fa λ_=>b ..);⟨w,λp i _=>let l:=B'.o p i;(g2.2<|e l).aw<|(H.yc<|B'.cR l).m λ_ h=>cA v h,λl j=>gX (e l j).abs λ_=>b ..⟩
include H in
abbrev Vz(a:B.Vi D q z){p u}{i j} (l)(E:B'.o p i=B'.o u j):=(by
 have hh:i=j:=B'.SR (i:=(p,i)) (j:=(u,j)) E;subst j;apply nm.2;intro ε e;filter_upwards[a _ _<|Hp e,H.cy p<|Lx _<|rh u,H.cy u<|lX (rh p) _,H.yc E,(H.y p i).1 l] with n h P Q k v;rw[Dq,bZ];exact(h.2 _ _ P Q i k v).tl<|Hl e:Lf (λn=>z n (B.b q p n) i-z n (B.b q u n) j) U<|N2 0)
include H in
lemma WH{K}(b:∀n p i,|z n p i|<=K)(a:B.Vi D q z):∃g:B'.W->R,NW B B' D q z g/\∀l,|g l|<=K:=by let f:=λl n=>z n (B.b q (B'.p l).1 n) (B'.p l).2;let e (l):Lf (f l) U _:=lI (.fa λ_=>b ..);refine⟨λl=>Ax<|f l,?_,λl=>gX (e l).abs λ_=>b ..⟩;intro p i P;let l:=B'.o p i;let u:=(H.Vz a P<|(B'.cR l).s).add<|e l;rw[za] at u;apply u.aw (.fa λ_=>ub ..)
end Transport
lemma Kj{x y:N->F4->R}{m u}(X:∀i,Lf (λn=>x n i) U<|N2<|m i)(Y:∀i,Lf (λn=>y n i) U<|N2<|u i):Lf (λn=>DT (x n)<|y n) U<|N2<|DT m u:=g2.2 λr=>((((X 1).bn<|X r).mul<|Y 0).add<|((X r).bn<|X 0).mul<|Y 1).add<|((X 0).bn<|X 1).mul<|Y r
namespace Transport
variable(H:Transport B B' G q)
include H in
lemma Pu(h:Od B B' D q v w)(V:B.G D v):B'.G D w:=λp P j=>let s:=λn=>B.b q p n;let x:=λn=>B.SP∘B.o (s n);let y:=λn i=>v (B.o (s n) i) j;LU (Kj (x:=x) (y:=y) (H.Cy p)
  <|λi=>(g2.1<|h p i<|H.T.r.y.c P i) j) Tc
 <|((H.Oy p).1 P).m λ_ Q=>V _ Q j
include H in
abbrev Vy(h:NW B B' D q z g)(a:B.Vi D q z)(p) (P:B'.se D p):=show DT _ _=0 by
 let s:=λn=>B.b q p n;let x:=λn=>B.SP∘B.o (s n);let y:=λn=>z n<|s n;apply tu<|Kj (x:=x) (y:=y) (m:=B'.SP∘B'.o p) (u:=g∘B'.o p) (H.Cy p)
  <|λi=>h p i<|H.T.r.y.c P i;exact nm.2<|λε e=>f3 (a (rh p) _<|Hp e) (H.cy p LR) ((H.Oy p).1 P)<|λn Q M k=>by rw[dz];exact(Q.1 _ M k).tl<|Hl e
include H in
abbrev Pg(h:Od ..) (V:∃j,∀l,B.lV D l->v l j=1):=(by
 let⟨j,J⟩:=V;use j,λl L=>?_;let p:=(B'.p l).1;let i:=(B'.p l).2;let e:B'.o p i=l:=B'.cR l;let P:=e.s▸L;let W:=g2.1 (h p i P) j;rw[e] at W;exact LU W Tc
 <|((H.y p i).1 P).m λ_ n=>J _ n:∃j,∀l,B'.lV D l->w l j=1)
include H in
abbrev Pm(h:Od ..) (V:∃j,∀l,B.lV D l->v l j=B.SP l):=(by let⟨j,J⟩:=V;use j,λl L=>?_;let p:=(B'.p l).1;let i:=(B'.p l).2;let e:=B'.cR l;let P:=e.s▸L;rw[<-e];exact LU (g2.1 (h p i P) j) (H.Cy p i)<|((H.y p i).1 P).m λ_ n=>J _ n:∃j,∀l,B'.lV D l->w l j=B'.SP l)
end Transport
lemma Transport.IT(H:Transport B B' G q)(k:Od B B' D q v w)(K:NW B B' D q z g){θ:b9 d->R}(E:∀l,B'.lV D l->g l=∑j,w l j*θ j){C}(c:∀j,|θ j|<=C)(t){ε}(e:0<ε):Uq λn=>B.FN D v C (z n) (q n) t ε:=by
 let P:=fun(n:N)(x:Ix)(i:F4)=>∀p:B.n,p.1=q n+x->B.lV D (B.o p i)->|z n p i-∑j,v (B.o p i) j*θ j|<=ε;let h (x:Ix)(i:F4):Uq λn=>P n x i:=by
  by_cases X:S.A<|S.V B'.root x
  ·let u:B'.n:=⟨x,X⟩;by_cases L:B'.lV D<|B'.o u i
   ·let a:CT<|λv:b9 d->R=>∑j,v j*θ j:=zg;let W:=((K u i L).bn<|(a.aj _).cp<|k u i L).abs;rw[E _ L,bf,aZ] at W;apply f2 (H.c u)<|(To.1 W).2 _ e;intro n Q T;grind
   ·apply f2 (H.c u)<|Ultrafilter.eventually_not.2<|mt (H.y u i).2 L;intro n Q T;grind
  ·exact f1 (H.Iv X) λn Q=>by grind
 let V:Uq λn=>∀x∈Bx (0,0) t,∀i,P n x i:=(ef (Bx (0,0) t).a6).2 λx _=>Ea.2<|h x;apply f1 V;intro n Q;use θ,c;intro p J i L;let hm:p.1-q n∈Bx (0,0) t:=by rw[BL] at J⊢;simp;omega
 grind
def xT(w:B.d d)(g:B.W->R):B.d<|d+1:=λl=>u9 (g l)<|w l
lemma Jg(W:B'.SN D w)(e:¬∃θ:b9 d->R,∀l,B'.lV D l->g l=∑j,w l j*θ j):B'.SN D<|xT w g:=by
 intro θ hθ;let hs (l)(hl:B'.lV D l):g l*θ 0+∑j:b9 d,w l j*θ j.succ=0:=by simp_all[Fin.sum_univ_succ,xT,Fin.cons_zero]
 let z:θ 0=0:=by by_contra hn;exact e ⟨λj=>-θ j.succ/θ 0,λl hl=>by simp[<-Md,gk,<-j5];grind⟩
 funext i;exact vb z (λj=>CF (show (λj:b9 d=>θ j.succ)=0 by apply W;grind) j) i
def TK(v:B.d d)(z:N->B.n->F4->R):N->B.GB (d+1):=λn p i=>u9 (z n p i)<|v<|B.o p i
lemma SB{K M}(Z:∀n p i,|z n p i|<=K)(hv:∀l,∀j,|v l j|<=M):∀n p i j,|TK v z n p i j|<=uP K M:=by
 intro n p i j;refine vb ?_ (λu=>?_) j;·exact(Z ..).t (Lx ..)
 ·simp_all[TK,Fin.cons_succ]
lemma eB{K M}(G:∀l,|g l|<=K)(W:∀l,∀j,|w l j|<=M):∀l j,|xT w g l j|<=uP K M:=by
 intro l j;refine vb ?_ (λu=>?_) j;·exact(G _).t (Lx ..)
 ·simp_all[xT]
abbrev Jh(V:Od ..)(G:NW ..):=(by
 intro p i l;apply g2.2;intro j;refine vb ?_ (λu=>?_) j;·exact G _ _ l
 ·exact g2.1 (V p i l) u:Nf B B' D q (TK v z)<|xT w g)
lemma Jf(W:B'.G D w)(G:∀p:B'.n,B'.se D p->DT (B'.SP∘B'.o p)
   (g∘B'.o p)=0):B'.G D<|xT w g:=by
 intro p P j;refine vb ?_ (λu=>?_) j;·exact G _ P
 ·exact W p P u
lemma Ep{f:B'.W->R}(h:∃j,∀l,B'.lV D l->w l j=f l):∃j,∀l,B'.lV D l->xT w g l j=f l:=let⟨j,J⟩:=h;⟨j.succ,λl L=>by solve_by_elim⟩
end RD
namespace Sw.Dimension
section
variable{d:N}
abbrev Vc(d):=b9 d->R
abbrev t(d):=F4->Vc d
def e(x y:Vc d):R:=∑j,x j*y j
lemma i(x y z:Vc d):e x (y+z)=e x y+e x z:=by simp[e,MD,Sa]
lemma p(x y:Vc d)(c):e x (c•y)=c*e x y:=by simp[e,sQ,Mf _ c,Mu]
lemma y(x:Vc d):0<=e x x:=jX λ_ _=>mn _
def gT(x y)(w:t d):=∑r,e (w r) x*e (w r) y
lemma SG(x y:Vc d):CT<|gT x y:=by unfold gT e;fun_prop
lemma gTC(x y:Vc d)(w):gT x y w=gT y x w:=Sc rfl λ_ _=>Mc ..
lemma u(x y z:Vc d)(w):gT x (y+z) w=gT x y w+gT x z w:=by simp[gT,i,MD,Sa]
lemma j(x y:Vc d)(c:R)(w):gT x (c•y) w=c*gT x y w:=by simp[gT,p,Mf,Mu]
lemma SE(x:Vc d)(w):0<=gT x x w:=jX λ_ _=>mn _
lemma gp{x:Vc d}{w}{r:F4}(h:e (w r) x≠0):0<gT x x w:=sum_pos' (λ_ _=>mn _) ⟨r,j1 _,mul_self_pos.2 h⟩
variable{St:Type*}
def m(S:N->FS St)(w:St->t d)(x y)(n):=((∑p∈S n,gT x y (w p))/(n:R)^2:R)
variable{S:N->FS St}
section
variable{w:St->t d}{g:Vc d->Vc d->O}
def It(S:N->FS St)(w)(g:Vc d->Vc d->R):=∀x y,Lf (m S w x y) aT<|N2<|g x y
namespace It
variable(H:It S w g)
include H
lemma c(x y):g x y=g y x:=tu (H x y)<|(H y x).aw (.fa λn=>by simp[m,gTC y x])
abbrev a(x y z):=show _=_ by exact tu (H x<|y+z)<|((H x y).add<|H x z).aw (.fa λn=>by simp[m,u,Sa,eo])
lemma l(x y)(c):g x (c•y)=c*g x y:=tu (H x _)<|((H x y).cm c).aw (.fa λn=>by simp[m,j,<-Mu,Md])
def f:l8 R<|Vc d where
 toFun x:=
  {toFun:=g x
   map_add':=H.a x
   map_smul':=λc y=>H.l x y c}
 map_add':=λx y=>l7<|λz=>by change g _ z=g x z+g y z;rw[H.c,H.a,H.c z x,H.c z y]
 map_smul':=λc x=>l7<|λz=>by change g _ z=c*g x z;rw[H.c,H.l,H.c]
end It
def GS(T:b9 d->Vc d)(x:Vc d):Vc d:=λj=>e x<|T j
def Bv(w:t d):R:=∑r,e (w r) (w r)
lemma F(w:t d):0<=Bv w:=jX λ_ _=>y _
lemma f(w:t d):Bv w=∑j,∑r,w r j*w r j:=by unfold Bv e;rw[ka]
lemma TB(T)(C):∃M:R,0<=M/\∀w:t d,(∀r j,|w r j|<=C)->Bv (GS T∘w)<=M:=let c (j:b9 d):=∑k,C*|T j k|;⟨∑_r:F4,∑j,c j*c j,jX λ_ _=>jX λ_ _=>mn _,λw hw=>(su λr _=>su λj _=>(by rw[<-sq,<-sq];let a:=c1.1 (show|e (w r)<|T j|<=c j by apply(AB ..).t;apply su;intro k _;rw[Am];bound);exact sq_le_sq' a.1 a.2))⟩
abbrev V(T){w:t d}{m}(h:∀j,DT m (λr=>w r j)=0):=(by
 intro j;let he:(λr=>GS T (w r) j)=∑k,T j k•λr=>w r k:=by funext r;simp[GS,e,sY,sQ];grind
 simp_all:∀j,DT m (λr=>GS T (w r) j)=0)
def Ip(S:N->FS St)(w:St->t d):Prop:=∀i j,Lf (λn=>(∑p∈S n,∑r,w p r i*w p r j)/(n:R)^2) aT<|N2<|if i=j then(1:R) else 0
lemma OZ(H:It S w g)(P:∀x,x≠0->0<g x x):∃T:b9 d->Vc d,Ip S<|λp=>GS T∘w p:=by
 let⟨T,t⟩:∃T:Fin d->Vc d,∀i j,g (T i) (T j)=if i=j then 1 else 0:=by
  let s:l9 H.f:=⟨H.c⟩;let⟨e,E⟩:=LinearMap.BilinForm.exists_orthogonal_basis s;let b:=finCongr (show s6 R (Vc d)=d by simp[Vc]).s;let c (i:b9 d):=u5<|g (e<|b i)<|e<|b i;refine⟨λi=>(c i)⁻¹•e (b i),λi j=>?_⟩;rw[H.l,H.c,H.l];split;·grind[P _<|e.ne_zero<|b i]
  ·let hh:g _ _=0:=E<|b.injective.ne<|Ne.symm ‹_›;grind
 refine⟨T,λi j=>?_⟩;rw[<-t];exact H ..
lemma s{α β γ η}(s:FS α)(t:FS β)(u:FS γ)(v:FS η)(f:α->β->γ->η->R):∑a∈s,∑b∈t,∑i∈u,∑j∈v,f a b i j=∑i∈u,∑j∈v,∑a∈s,∑b∈t,f a b i j:=by rw[<-kE s t,ka];refine Sc rfl λi _=>?_;rw[ka];exact Sc rfl λj _=>kE s t<|λa b=>f a b i j
lemma D(x y:Vc d):e x y^2=∑i,∑j,x i*x j*(y i*y j):=by rw[e,sq,SM];refine Sc rfl λi _=>?_;rw[Mu];ring_nf
end
def c(w:t d)(i j):=(∑r,w r i*w r j:R)
def H(w z:t d):=∑r,∑s,e (w r) (z s)^2
def g(w:St->t d)(V:FS St):=∑p∈V,∑q∈V,H (w p) (w q)
lemma k(w z:t d):H w z=∑i,∑j,c w i j*c z i j:=by unfold H;simp_rw[D];rw[s];refine Sc rfl λi _=>Sc rfl λj _=>?_;simp[c,SM,Mu];exact ka
section
variable(w:St->t d)(V:FS St)
include w V
abbrev x:=show g w V=∑i,∑j,(∑p∈V,_)^2 by unfold g;simp_rw[k];rw[s];refine Sc rfl λi _=>Sc rfl λj _=>?_;simp[sq,SM,Mu];exact ka
end
variable{w:St->t d}
lemma Ip.trL(H:Ip S w):Lf (λn=>(∑p∈S n,Bv (w p))/(n:R)^2) aT<|N2 (d:R):=by let h:=tF jS λi _=>H i i;simp at h;refine h.aw (.fa λn=>?_);simp_rw[f];rw[ka,j5]
abbrev Ip.qL(H:Ip S w):=show Lf _ aT<|N2 (d:R) by let h:=tF jS λi _=>tF jS λj _=>(H i j).pow 2;simp at h;exact h.aw (.fa λn=>(by simp[x,div_pow];simp[j5]:g w (S n)/(↑n^2)^2=∑i,∑j,((∑p∈S n,c _ i j)/↑n^2)^2).s)
lemma Ip.enl(H:Ip S w){K}(k:0<K):Lf (λn=>g w (S<|K*n)/((n:R)^2)^2) aT<|N2<|(K:R)^4*d:=let t:Lf (λn:N=>K*n) aT aT:=o6 (λn=>np _ k) o2;((H.qL.cp t).cm _).aw (.fa λn=>by dsimp only[ca];rw[cM];field_simp)
lemma Ip.sbT[er St](H:Ip S w){V:N->FS St}(hv:∀n,V n⊆S n)(l:Lf (λn=>(#(S n\V n):R)/(n:R)^2) aT<|N2 0){M}(m:∀p,Bv (w p)<=M):Lf (λn=>(∑p∈V n,Bv (w p))/(n:R)^2) aT<|N2 (d:R):=by
 let h:Lf (λn=>(∑p∈S n\V n,Bv (w p))/(n:R)^2) aT<|N2 0:=let u:=l.mc M;by rw[rq] at u;apply Sq (λn=>dn (jX λ_ _=>F _)<|sN _) _ u;intro n;rw[Dd];apply dv _<|sN _;simpa using su<|λp _=>m p
 grind[H.trL.sub h,bZ,SD,sum_sdiff_eq_sub,sub_sub_cancel]
end
section
variable{St LB:Type*}
section
variable[er LB]{d:N}
lemma M(V T:FS St)(a b:St->LB)(f:LB->LB->O)(H:∀i j,0<=f i j){u:O}(U:0<=u)(A:∀p∈V,u<=(#(T.filter λx=>a x=a p):O))(B:∀p∈V,u<=(#(T.filter λx=>b x=b p):O)) (P:∀i j,#(V.filter λp=>a p=i/\b p=j)<=2):u^2*∑p∈V,f (a p) (b p)<=2*∑x∈T,∑y∈T,f (a x) (b y):=by
 let R (p:St)(w:St×St):=a p=a w.1/\b p=b w.2;let F (w:St×St):=f (a w.1)<|b w.2;let e (p:St)(h:p∈V):u^2*f (a p) (b p)<=∑w∈T×ˢ T,if R p w then F w else 0:=by rw[<-sf,show∑w∈(T×ˢ T).filter<|R p,F w=∑_w∈(T×ˢ T).filter<|R p,f (a p) (b p) by grind[Sc],sK,nE,show ((T×ˢ T).filter<|R p)=(T.filter λx=>a x=a p)×ˢ (T.filter λy=>b y=b p) by grind,Cr,cM,sq];grind[mulR,MM]
 rw[Mu];apply(su e).t;rw[ka,<-kE T T,Mu];refine su λw _=>?_;rw[<-sf,sK,nE];exact mulR (by exact_mod_cast P _<|b w.2) (H ..)
def gn(V T:FS St)(a:St->F4->LB)(u):=∀p∈V,∀r,u<=(#(T.filter λx=>a x r=a p r):R)
def Ir(V:FS St)(a:St->F4->LB):Prop:=∀r s,r≠s->∀i j,#(V.filter λp=>a p r=i/\a p s=j)<=2
def fld(a:St->F4->LB)(v:LB->Vc d)(p:St):t d:=v∘a p
variable{V T:FS St}{a:St->F4->LB}{u:O}
abbrev w(v:LB->Vc d)(U)(h:gn V T a u)(P:Ir V a){r s}(q):=(by
 apply (M V T (λp=>a p r) (λp=>a p s) (λi j=>e (v i) (v j)^2) (λ_ _=>sN _) U (λp H=>h p H r) (λp H=>h p H s)<|P r s q).t;apply mulL _ zF;exact su λx _=>su λy _=>(by
  apply Ln (b:=∑t,e _ ((fld a v y) t)^2);·exact oS (f:=λt=>e _ ((fld a v y) t)^2) (λ_ _=>sN _)<|j1 s
  ·exact oS (f:=λi=>∑t,e ((fld a v x) i) ((fld a v y) t)^2) (λ_ _=>zL)<|j1 r):u^2*∑p∈V,e (fld a v p r) (fld a v p s)^2<=2*g (fld a v) T)
end
variable{d:N}{a L:O}{w:t d}{m:F4->O}
lemma K(h:∀j,DT m (λr=>w r j)=0)(r)(x):(m 1-m r)*e (w 0) x+(m r-m 0)*e (w 1) x+(m 0-m 1)*e (w r) x=0:=by simp[e,Mu,<-Sa];apply kj;intro j _;let H:=CF (h j) r;rw[dE,qu] at H;grind
lemma S{u v t x y z}(U:a<=|u|)(hv:|v|<=2*L)(ht:|t|<=2*L)(X:0<=x)(he:u*x+v*y+t*z=0):a*x<=2*L*(|y|+|z|):=by calc _<=|u| *x:=mulR U X
  _=|v*y+t*z|:=by rw[<-Ao X,<-Am,show u*x=-(v*y+t*z) by grind,eI]
  _<=|v*y|+|t*z|:=aA ..
  _<=_:=by rw[Am,Am,MD];bound
structure Control(a L:R)(w:t d):Prop where b:∃m:F4->R,(∀r,|m r|<=L)/\(∀r s,r≠s->a<=|m r-m s|)/\∀j,DT m (λr=>w r j)=0
end
variable{d:N}{a L:O}{St LB:Type*}{V T:FS St}{o:St->F4->LB}{v:LB->Vc d}[er LB]
lemma SO(A:0<a)(C:∀p∈V,Control a L<|fld o v p){c n}(u:0<c)(H:0<n)(q:(#V:R)<=9*n^2)(h:gn V T o<|c*n)(P:Ir V o):c^2*a^2*((∑p∈V,Bv (fld o v p))/n^2)^2<=4608*L^2*(g (fld o v) T/(n^2)^2):=by
 let W:=fld o v;let D (i j)(p:St):=e (W p i)<|W p j;let f i:=∑p∈V,D i i p;let C' (i:F4):(c*n)^2*a^2*f i^2<=(#V:R)*(32*L^2*g W T):=by
  obtain⟨j,k,N,M,G⟩:∃j k:F4,j≠i/\k≠i/\∀p∈V,a*D i i p<=2*L*(|D j i p|+|D k i p|):=by
   by_cases r:i=0
   ·subst i;refine⟨1,2,zF,zF,λp hp=>?_⟩;let⟨m,b,s,h⟩:=(C p hp).b;exact S (s 1 2 zF) zG zG (y _)<|K h 2 _
   by_cases t:i=1
   ·subst i;refine⟨2,0,zF,zF,λp hp=>?_⟩;let⟨m,b,s,h⟩:=(C p hp).b;exact S (s 2 0 zF) (v:=m 0-m 1) (t:=m 1-m 2) zG zG (y _)<|by unfold D W;grind[K h 2<|fld o v p 1]
   refine⟨0,1,Ne.symm r,Ne.symm t,λp hp=>?_⟩;let⟨m,b,s,h⟩:=(C p hp).b;exact S (s 0 1 zF) (v:=m 1-m i) (t:=m i-m 0) zG zG (y _)<|by unfold D W;grind[K h i<|fld o v p i]
  unfold f;apply(mulL g5 (zL:0<=(c*n)^2*a^2)).t;rw[Mf,Mu];apply mulL _<|CN _;let Y:=w v (zL:0<=c*n) h P N;let Z:=w v (zL:0<=c*n) h P M;apply Ln (b:=(c*n)^2*(8*L^2)*∑p∈V,(D j i p^2+D k i p^2))
  ·rw[Mu];apply su;intro p hp;let X:0<=D i i p:=y _;have l:=Pw (mN A.le X) (G p hp) 2;rw[mul_assoc,mul_assoc,<-mw];apply mulL _<|sN _;apply l.t;rw[mw];grind[sq_abs,mulL (sN<||D j i p|-|D k i p|)<|sN L]
  rw[Sa];unfold D W;grind[mulL (Aa Y Z)<|sN L]
 let Z:0<=g W T:=by rw[x];positivity
 let Y:(c*n)^2*a^2*(∑i,f i)^2<=4*(4*((#V:R)*(32*L^2*g W T))):=by apply(mulL g5 (zL:0<=(c*n)^2*a^2)).t;rw[Mf,Mu,jZ,cf];apply mulL _ zL;simpa using su<|λi (_:i∈(jS:FS F4))=>C' i
 unfold Bv;rw[ka];change c^2*a^2*((∑i,f i)/n^2)^2<=_;field_simp;apply LM _<|gM H;unfold W at*;grind[mulR q (zL:0<=32*L^2*g (fld o v) T)]
end Sw.Dimension
end
namespace Sw
open Ay RD
variable{ι:Type*}
section
variable{F:cC ι}{L a δ:O}{S:PH L a δ}{B:RD S}{D:S.Data}{G:SH D.t}
section
variable{P:B.Ph D}{Y:ι->Vw}{d:N}{v:B.d d}{w:Vw}{J K:N}
def Bh(B:RD S)(D)(n):=((Vw.mk (0,0) n 0).y B 1).filter<|B.se D
lemma Mh{n}{p}:p∈Bh B D n↔p.1∈Bx 0 n/\B.se D p:=by simp only[Bh,mf,Mn,om];rfl
end
lemma bx{u:Ix->R}{M c}(hb:∀p,|u p|<=M)(h:RM u c):Lf (λn:N=>(∑p∈Bx 0 n,u p)/(n:R)^2) aT<|N2<|4*c:=by
 let H (z:dJ×dJ):Lf (λn:N=>(∑p∈qd (n+1) z,u p)/(n:R)^2) aT<|N2 c:=by let U:Lf (λn:N=>Rg u z.1 z.2 (n+1)<|n+1) aT<|N2 c:=nm.2 λP e=>(let⟨m,hm⟩:=h z.1 z.2 P e;f1 (EG m)<|λn q=>by rw[Dq];grind);let v:=U.mul<|(iN.const_add 1).pow 2;rw[cP,one_pow,mo] at v;apply v.aw;filter_upwards[eG 0] with n q;rw[QS];push_cast;field_simp
 let t:=tF jS<|λz _=>H z;simp only[sK,jZ,rd,qE,nE,<-j5] at t;let Z:=((iN.cm 4).add<|(iN.pow 2).cm 3).cm M;norm_num at Z;refine Ci t 1 λP E=>?_;apply f2 (Z.ev<|gx E)<|eG 0;intro n e q;rw[<-SD,av,Ao<|sN (n:R),om];apply Ln<|dv (show|∑p∈Bx 0 n,u p-∑z,∑p∈qd (n+1) z,u p|<=M*(4*n+3) from by
  let Q:=uM _ _ _ (λp=>M+u p) zG<|gV n;let V:=uM _ _ _ (λp=>M-u p) zG
  <|gV n;simp only[Sa,Sd,sK,nE,Cx,λn z=>by let H:=(QS n z<|λ_=>1).t (gu n z.1 z.2 _).s;rw[NU] at H;simpa[sq] using H,jZ,rd,qE] at Q V;grind)<|sN _;apply Ln _<|lF e;exact lq<|by field_simp
variable{P:B.Ph D}{Y:ι->Vw}{d:N}{v:B.d d}{w:Vw}{J K:N}
lemma SV(h:B.ak D v)(f)(F:CT f):∃μ:R,Lf (λn=>(∑p∈Bh B D n,f (v∘B.o p))/(n:R)^2) aT (N2 μ)/\((∀x,0<=f x)->(∃p,B.se D p/\0<f (v∘B.o p))->0<μ):=by
 let⟨C,P,q⟩:=h.y;let⟨c,H,hp⟩:=h.ks f F;let⟨M,m⟩:=(iC (0:F4->b9 d->R) C).exists_bound_of_continuousOn F.continuousOn;let b (p:Ix):|B.rk D v f p|<=uP 0 M:=by
  unfold rk BZ;split
  ·dsimp only;split
   ·apply Ln _<|lX _ M;rw[<-na];apply m;rw[mB,dz];exact(Pn P.le).2 λr=>(Pn P.le).2<|q _
   simp
  simp
 use 4*c,(bx b H.1).aw ?_,?_
 ·refine .fa λn=>?_;dsimp only[Bh];rw[sf,Ns,om];rfl
 grind
namespace Dimension
lemma bh{V:FS B.n}{n}(h:0<n)(v:V⊆Bh B D n):(#V:R)<=9*(n:R)^2:=by
 let h1:(1:R)<=n:=xF h;let h2:(#V:R)<=(2*(n:R)+1)^2:=by exact_mod_cast by rw[<-Cx 0];exact cI _ (λp P=>(Mh.1<|v P).1) zF
 nlinarith
lemma Dm(V):Ir V B.o:=by
 intro r s h i j;by_cases n:i=j
 ·subst j;let hh:V.filter λp=>B.o p r=i/\B.o p s=i=∅:=zG (by grind[Os]);grind
 ·apply B.IC n;intro p P;let⟨_,H,q⟩:=mf.1 P;tauto
lemma Jt(H:B.G D v)(T){p}(P:B.se D p):Control a L<|fld B.o (GS T∘v) p:=⟨B.SP∘B.o p,λr=>B.sB _,λr s h=>B.g h,by solve_by_elim[V]⟩
end Dimension
end
variable{L a δ:O}{S:PH L a δ}{B:RD S}{D:S.Data}{G:SH D.t}{P:B.Ph D}{d:N}{v:B.d d}{w:Vw}{J K:N}
namespace Dimension
abbrev W{c}(j)(J)(h:B.GD D)(k)(r)(s:B.SN D v){V:N->FS B.n}(H:∀n,V n⊆Bh B D n)(P) (z:∀ᶠ n in aT,gn (V n) (Bh B D<|K*n) B.o<|c*n):=(by
 obtain⟨T,t⟩:=by choose g hg hp using λx y:Vc d=>SV k (gT x y)<|SG x y;exact OZ hg<|λx X=>hp x x (SE x)<|let⟨Z⟩:=h.r;by by_contra! h';apply X;apply s;intro l q;let⟨p,b,e⟩:=Z.K h q;by_contra Q;exact(gp<|by rwa[ca,e]).neG<|h' p b
 let⟨C,_,A⟩:=k.y;let⟨M,_,m⟩:=TB T C;let E (p:B.n):Bv ((fld B.o<|GS T∘v) p)<=M:=m (v∘B.o p)<|λ_ _=>A _ _;let f:=(S.pH 0).p;let F:=((t.sbT H P E).pow 2).cm<|c^2*a^2;let e:=lL F ((t.enl j).cm<|4608*L^2)<|f2 z (eG 0) λn Q U=>SO f (λp hp=>Jt r T (Mh.1<|H n hp).2) J zL (bh U<|H n) Q<|Dm _;rw[Li (zL:0<c^2*a^2)];rcases n2 d with W|W
 ·rw[W,cz,rq];positivity
 ·apply LM _ (oh.2 W:0<(d:R));grind:(d:R)<=4608*L^2*(K:R)^4/(c^2*a^2))
end Dimension
lemma Ox(G:SH D.t):∃P:N0,∀{B:RD S}{d:N0},B.RH G->∀v:B.d d,B.ak D v->B.G D v->B.SN D v->d<=P:=by let⟨K,k,c,C,h⟩:∃K:N0,0<K/\∃c:R,0<c/\∀{B:RD S},B.RH G->∃V:N0->FS B.n,(∀n,V n⊆Bh B D n)/\Lf (λn=>(#(Bh B D n\V n):R)/(n:R)^2) aT (N2 0)/\∀ᶠ n in aT,∀p∈V n,∀r,c*n<=(#((Bh B D<|K*n).filter λb=>B.o b r=B.o p r):R):=(by
 let t:=S.T;refine⟨xd S,by let q:=mP S;exact oo.2 zL,PH.thr L δ*1/8,zL,?_⟩;intro B h;let⟨Z⟩:=h.y.r;have T:TH<|λj p=>GE<|B.H G j p:=⟨.fa λ_ _=>gA _,h.sparse.m λ_⟨c,t,hc'⟩=>⟨c,t,hc'.1⟩⟩;let⟨z,Q,J,m⟩:=KI.t _ T G.s;let V (n:N0):=(Bh B D n).filter<|λp=>¬B.H G (z n) p.1;refine⟨V,λ_=>fb _ _,?_,?_⟩
 ·apply Sz (.fa λ_=>zL) _<|m 1;refine .fa λn=>dv ?_<|sN _;rw[gs,om];apply Cl.2;apply cI po _ pr.injOn;intro p P;let⟨P,e⟩:=kg.1 P;exact mf.2 ⟨(Mh.1 P).1,oQ λq=>e<|mf.2 ⟨P,q⟩⟩
 let q:=(dZ.cp Q).mc (2*(1:N0):R);rw[rq] at q;filter_upwards[EG (8:N0),J.ev<|gx (zW:(0:R)<1/4),(dZ.cp Q).ev<|gx zo,q.ev<|gx (zL:0<PH.thr L δ*1/16)] with n a A e s;have U:0<n:=zR;intro p P r;let⟨P,v⟩:=mf.1 P;let⟨P,H⟩:=Mh.1 P;let l:=h.y.c H r;have d:AN (Vw.mk (0,0) n<|z n) G 1 (p,r):=⟨l,Mn.2<|by rw[om];exact P,v⟩;obtain⟨W,C,E⟩:=Jl h.y Z d (N:=1) (u:=0) U zo zW (by rw[om];exact_mod_cast a) ((Di (zL:0<(n:R))).1<|lF A)<|lF s;apply C.t;rw[<-kr W<|Z.j (p,r)];apply Cl.2;apply CL;intro b J;obtain⟨k,w,rfl⟩:=mG.1 J;obtain⟨w,T,_,H⟩:=E k w;rw[om] at w;exact mf.2 ⟨Mh.2 ⟨xT h.y Z (i:=(p,r)) U P l v (lF e) w T,H⟩,Z.p _ _⟩);let⟨N,n⟩:=Eg<|4608*L^2*(K:R)^4/(c^2*a^2);refine⟨N,?_⟩;intro B d b v H r s;let⟨V,p,l,u⟩:=h b;exact Cl.1<|(Dimension.W k C b.y H r s p l u).t n.le
end Sw
open Ay
namespace RD
variable{L a δ:O}{S:PH L a δ}{B B':RD S}{D:S.Data}{G:SH D.t}{q:N->Ix}
open PH.Data
variable{d:N}{v:B.d d}{w:B'.d d}
lemma MC.congr{J}{E}{P Q}(h:MC J E P)(H:Uq λn=>P n=Q n):MC J E Q:=λp e=>f2 (h p e) H λn q k=>by rwa[<-k]
lemma LD.M(h:LD G B v)(m:¬∃a:RD S,∃A:a.d<|d+1,LD G a A):B.RU D v:=by
 intro K k;obtain⟨C,W,c⟩:∃C:R,0<C/\∀θ:b9 d->R,(∀l,B.lV D l->|∑j,v l j*θ j|<=K)->∀j,|θ j|<=C:=by
  by_contra! he;choose θ hb j hj using λn:N=>he ((n:R)+1) zL;have Q (n:N):(n:R)+1<=‖θ n‖:=by exact(hj n).le.t<|g6 (θ n)<|j n
  have V (n):0<‖θ n‖:=zG;let f:=λn=>‖θ n‖⁻¹•θ n;have P (n):‖f n‖=1:=by rw[show f n=_ from rfl,nr,Real.norm_of_nonneg zF,gK (V n).bW]
  have L:Lf f U<|N2<|Ax f:=Lc (iC (0:Fin d->R) 1) (by aesop);have g:Lf (λn=>‖θ n‖) U aT:=TA U (.fa zG)
   <|NL.aU UL;have Z:Ax f=0:=by
   apply h.Sn;intro l w;have c:CT<|λx:b9 d->R=>|∑i,v l i*x i|:=zg;apply g3.1;apply ly _<|An _;apply LO ((c.aj _).cp L)<|g.aB K;intro n;have T:∑i,v l i*f n i=(∑i,v l i*θ n i)/‖θ n‖:=by rw[j5];apply Sc rfl;intro i _;simp[f,DQ];ring
   simp[ca,T,av];bound
  have heq:‖Ax f‖=1:=LU L.norm Tc (.fa P);aesop
 use C,W;intro J E z Z g t H e;let u:=λn=>if∀p r,|z n p r|<=K then z n else 0;have b (n)(p)(r):|u n p r|<=K:=by
  unfold u;split;·tauto
  ·exact xJ k.le
 have he:Uq λn=>z n=u n:=Z.m zG;have F:MC J E<|λn q=>B.FN D v C (u n) q t H:=by by_contra P;exact m ((let I:=u;let a':=k;let b':=c;let c':=b;let d':∀t:N,∀ε:R,0<ε->MC J E (λn q=>B.GN D (I n) q t ε):=λt H e=>(g t H e).congr<|he.m zG;let e':=P;by
  let⟨U,t',F,hF,Q,P⟩:=Qo h.root.r d' e';let⟨M,_,A⟩:=h.md.s;let c:0<uP K M:=zA;let⟨r,⟨hs,ht,hr⟩,k,x⟩:=hF.S<|(h.root.T U).a<|(h.root.r.y.W U c<|SB c' A).a<|h.md.r U;let⟨B',H⟩:=hs k<|x.m zG;let s:B.Vi D (Wn.o U r) I:=λm b c'=>(x.a4<|P m b c').m zG;let⟨w,W,T⟩:=H.QG A;let⟨g,L,Z⟩:=H.WH c' s;let X:=H.QJ (hr k) (w:=w) W;refine⟨B',xT w g,H.T,H.md (Jh W L) k ht ⟨_,c,eB Z T⟩,Jf (H.Pu W h.y)<|H.Vy L s,Jg (X.Sn h.Sn)<|by rintro⟨θ,a⟩;let⟨_,h1,h2⟩:=((x.m λn hn=>(Q n _ hn).2).a4<|H.IT W L a (b' θ<|X.bound zG) t' e).ah;trivial,?_,?_⟩;·exact Ep (f:=λ_=>1)<|H.Pg W h.c
  ·exact Ep<|H.Pm W h.SP))
 exact F.congr<|he.m λ_ Q=>by rw[Q]
lemma LD.K(h:LD G B v):B.ak D v:=let⟨P,_,_⟩:=h.root.r.p;let h:=Ph.md P h.md;⟨h.m,λf hf=>let⟨c,C,e⟩:=h.ks (λx:F4->CW d=>f<|λr=>(x r).1) zg;⟨c,C,λp=>e<|λx=>p _⟩⟩
end RD
namespace Slope
variable{St LB σ:Type*}[fT σ]
section
variable{a:St->F4->LB}
section
variable{m:LB->O}{v:LB->σ->O}
lemma c(U:∀i,∃e r,a e r=i)(T:∀e,Ij<|m∘a e)(P:∀j,(λi=>v i j)∈rr a m):Frm a m v 2:=⟨U,T,P⟩
end
open Mm MvPolynomial
variable{o:St->F4->LB}{m h:LB->O}{v:LB->σ->O}{D d:N}
variable{Y:St->O×O}
lemma Ve(v:LB->σ->R)(G)(z):(λi=>va (S (v i) G) z)∈EO v 1:=by rw[show(λi=>va (S (v i) G) z)=∑j,va (G j) z•λi=>v i j by funext i;rw[q,sY];simp[sQ,Mc]];solve_by_elim[q3,q2,EC]
lemma J(A B:V)(H:∀t:R,(M t)^[0+1] (A+C t*B)=0):(∀h:R,va B (0,h)=va B (0,0))/\∀h:R,va A (0,h)=va A (0,0)+h*(va A (0,1)-va A (0,0)):=by
 let a (x y:R):=va A (x,y);let b (x y:R):=va B (x,y);let z (x y t:R):a 0 y+t*b 0 y=a x (t*x+y)+t*b x (t*x+y):=by
  let p:=line t y<|A+C t*B;let e (x:R):p.eval x=p.coeff 0:=by simpa[p] using pR (nS<|Ld (H t) y) x
  have E:=(e 0).t (e x).s;unfold p at E;rw[K,K] at E;simpa[a,b,va] using E
 let u (h):a 0 h-h*b 0 h=a 1 0-h*b 1 0:=by simpa[sub_eq_add_neg] using z 1 h<|-h
 let r (h):a 0 h+(1-h)*b 0 h=a 1 1+(1-h)*b 1 1:=by simpa using z 1 h<|1-h
 let q (h:R):a 0 h+-h/2*b 0 h=a 2 0+-h/2*b 2 0:=by simpa only[show-h/2*2+h=0 by ring] using z 2 h<|-h/2
 have g:b 1 0=b 1 1:=by linarith only[u 0,u 1,u 2,r 1,r 2,q 0,q 1,q 2]
 have l (h):b 0 h=b 0 0:=by have v:=r h;have w:=r 0;rw[<-g] at v w;linarith only[w,v,u h,u 0]
 refine⟨l,λh=>?_⟩;change a 0 h=a 0 0+h*(a 0 1-a 0 0);let w:=u h;let t:=u 1;rw[l] at w t;linear_combination w-h*t+(h-1)*u 0
lemma Frm.z(H:Frm o m v D)(u:r o m h v D){f}(F:f∈rr o m):∃a b:LB->R,a∈EO v 1/\b∈EO v 1/\(∀e,∃t,∀j,b (o e j)=t)/\f=a+h*b:=by
 let⟨G,p,q⟩:=u f F;let a (y:R) i:=va (S (v i) G) (0,y);refine⟨a 0,a 1-a 0,Ve v G (0,0),q4 _ (Ve v G (0,1))<|Ve v G (0,0),?_⟩;have L (e):∃t,∀j,(a 1-a 0) (o e j)=t/\f (o e j)=a 0 (o e j)+h (o e j)*t:=by
  let⟨A,B,z,Z⟩:=VY H zF G p e;let⟨w,W⟩:=J _ _ Z;use va A (0,1)-va A (0,0);intro j;let T (y:R):a y (o e j)=va A (0,y)+m (o e j)*va B (0,0):=by unfold a;rw[z,<-w y];simp[va]
  have F:f (o e j)=a (h<|o e j) (o e j):=by simpa using q (o e j) 0
  rw[qz,T,T,F,T,W<|h _];constructor<;>ring
 refine⟨λe=>let⟨t,Z⟩:=L e;⟨t,λj=>(Z j).1⟩,?_⟩;funext i;obtain⟨e,j,rfl⟩:=H.u i;let⟨t,Z⟩:=L e;rw[qy,qx,(Z j).1,(Z j).2]
lemma Tn(A B:V)(H:∀t:R,(M t)^[1+1] (A+C t*B)=0)(x y r:R):∃a b c:R,∀t,va (A+C t*B) (r,y+t*(r-x))=a+b*t+c*t^2:=by
 let w (P:V):=va P (x,y);let D (i:b9 2)(P:V):=w<|rF i P;use w A+(r-x)*D 0 A,w B+(r-x)*(D 0 B+D 1 A),(r-x)*D 1 B;intro t;let P:=A+C t*B;let u:=y-t*x;let p:=line t u P;have l:p.natDegree<=1:=Ld (H t) _;have e:p.eval r=p.eval x+(r-x)*p.derivative.eval x:=by rw[p6 l];simp;ring
 unfold p at e;rw[j,K,K,K,show t*r+u=y+t*(r-x) by unfold u;ring,show t*x+u=y by unfold u;ring] at e;rw[e];simp[P,D,w,M,va];ring
lemma Tk{α:Type*}[g7 α](f:α->R):∃c,∀i,f i≠c:=by let⟨c,h⟩:=(Set.finite_range f).exists_notMem;exact⟨c,λi e=>h ⟨i,e⟩⟩
lemma Frm.G[g7 St][g7 LB](H:Frm o m v D)(U:CJ o Y m h)(p:AF o Y m h v D):GO o Y m h:=by
 intro f g F;let⟨G,P,Q⟩:=p f g F;dsimp only at Q;let⟨r,Rx⟩:=Tk λe=>(Y e).1;let⟨z,Z⟩:=Tk λi=>m i*r+h i;let a i:=va (S (v i) G) (r,z);let w i:=(f i+g i*r-a i)/(m i*r+h i-z);let b:=g-m*w;have M (i):f i=a i-z*w i-r*b i+h i*w i:=by let k:w i*(m i*r+h i-z)=f i+g i*r-a i:=divC _<|SZ.2<|Z i;simp only[b,qz,qx];linear_combination-k
 have A:a∈rr o m:=H.W<|Ve v G (r,z);have W:w∈rr o m:=by
  intro e;let x:=(Y e).1;let y:=(Y e).2;let t:=(z-y)/(r-x);have D:r-x≠0:=SZ.2 (Rx e).symm;have E:y+t*(r-x)=z:=by unfold t;rw[divC _ D];ring
  let⟨L,B,u,q⟩:=VY H zF G P e;let⟨l,s,c,T⟩:=Tn _ _ q x y r;have K:va L (r,z)+t*va B (r,z)=l+s*t+c*t^2:=by rw[<-T,E];simp[va]
  let d:=(s-va B (r,z)+c*t)/(r-x);rw[show w∘o e=λj=>d+c/(r-x)*(m∘o e) j from ?_,PV];funext j;let i:=o e j;change w i=d+c/(r-x)*m i;have I:y=m i*x+h i:=U e j;have J:m i*r+h i=y+m i*(r-x):=by rw[I];ring
  have LQ:f i+g i*r=l+s*m i+c*m i^2:=by rw[Q i r,u,J,T]
  have AQ:a i=va L (r,z)+m i*va B (r,z):=by unfold a;rw[u];simp[va,i]
  apply (dQ<|SZ.2<|Z i).2;rw[LQ,AQ,show m i*r+h i-z=(r-x)*(m i-t) by linear_combination J+E,<-mA,AM];unfold d;rw[divC _ D,uL,divC _ D];linear_combination-K
 have V:b∈rr o m:=by
  intro e;let y:=(Y e).2;let x:=(Y e).1;have FF:=F e;dsimp only at FF;have k:(λj=>f (o e j)+g (o e j)*x)=a∘o e+(y-z)•w∘o e+(x-r)•b∘o e:=by funext j;simp only[ca,qy,qw,sQ];have E:y=m (o e j)*x+h (o e j):=U e j;rw[M<|o e j,E];simp only[b,qz,qx];ring
  rw[k,fy,fy,Mp,Mp,A e,W e,fp,za,za,smul_eq_zero] at FF;exact FF.b2<|SZ.2<|Rx e
 exact⟨a-z•w-r•b,(rr o m).sub_mem ((rr o m).sub_mem A<|(rr o m).smul_mem _ W)<|(rr o m).smul_mem _ V,b,V,w,W,gY M,(sub_add_cancel ..).s⟩
end
end Slope
end FL.FR
namespace FL.FR
namespace Section
open Mm TV
section
variable{St LB σ:Type*}
section
variable[b7 σ]{m h:LB->O}{v:LB->σ->O}{a:St->F4->LB}{X:St->O×O}{d:N}
lemma iv(H:CJ a X m h)(V:∀j,(λi=>v i j)∈rr a m) {p:J LB}(P:p∈l m h v d):Vd a X m p:=by let⟨G,_,E⟩:=P;intro e;dsimp only;rw[(show (λr=>(p _).eval _)=(∑j,va _ _•λi=>v i j)∘a e by funext r;rw[<-E,K,<-H e r,uV,q,ca,sY];exact Sc rfl λj _=>Mc ..)];exact(rI.1<|q3 _ zB) e
lemma Vd.s{p:J LB}(P:Vd a X m p)(z:O):Vd a X m<|z•p:=λe=>by dsimp only;rw[show (λr=>((z•p) _).eval _)=z•λr=>(p<|a e r).eval (X e).1 by bound,Mp,P e,fp]
end
lemma d{m h L r:O}(M:|m|<=L)(H:F m h<r^2):|h|<=1+r^2*(1+L^2):=by
 let h₀:=sq_le_sq' zG (c1.1 M).2;let y:r^2*(1+m^2)<=r^2*(1+L^2):=by gcongr
 grind[abs_le,(DI (zL:0<1+m^2)).mp H,sN<|h-1,sN<|h+1,sN h]
end
variable{St LB:Type*}{a:St->F4->LB}{X:St->O×O}{m h:LB->O}{q:J LB}{L sep ρ t c b:O}{R:N}
lemma z(hL:0<L)(hs:0<sep)(hb:0<b):0<o L sep b:=by unfold o;bound
variable[b7 St][b7 LB]
namespace GD
variable(H:GD a X m h L sep ρ t c R)
include H
lemma g(l:0<L)(s:0<sep)(B:0<b)(T:0<t)(d:Rs t b)(Q:Vd a X m q)(v:∀i,(q i).natDegree<=1)(u:y q):∃S:b6 LB,2*c*R/5<=(S.card:O)/\∀i∈S,F (m i) (h i)<=ρ^2-rn L t/\Cz q (o L sep b) i:=by
 obtain⟨i,P⟩:∃i,c*R<=((G a X q b i).card:O):=by
  let⟨i,j,J⟩:=u;let f:=fo (m i)<|h i;use i;by_contra! hh;let l (x:O)(hx:|x-f|<=3*t):∃e,|(X e).1-x|<=t/\|(q i).eval (X e).1|<b:=by by_contra! hl;apply(H.w i x hx).not_gt;apply LL _ hh;exact_mod_cast CL<|show(jS.filter λe=>D a i e/\|(X e).1-x|<=t)⊆G a X q b i from λe E=>let⟨p,P,Q⟩:=mf.1 E;mf.2 ⟨p,P,hl e Q⟩
  let⟨x,hx,u⟩:=l (f-3*t) zG;let⟨z,Z,w⟩:=l (f+3*t) zG;exact(d _ (v i) j J _ _ (H.x x) (H.x z) zG).elim u.neG w.neG
 let A:=AO q (o L sep b) i;let E:=jS.filter λj=>ρ^2-rn L t<=F (m j) (h j);let e:=H.WK;let U:((G a X q b i).card:O)<=(A.card:O)*2:=by exact_mod_cast (by
  let A:=AO q (o L sep b) i;let T (j:LB):=jS.filter λe=>D a i e/\D a j e;let E:G a X q b i⊆A.biUnion T:=λe h=>let⟨j,J,hu⟩:∃j∈AO q (o L sep b) i,D a i e/\D a j e:=(by
   let g:=s;let E:=h;obtain⟨_,⟨r,rfl⟩,p⟩:=mf.1 E;let⟨s,h,v⟩:=Wt l g B (u:=m∘a e) (w:=λr=>(q _).eval _) (λj=>H.b _) (H.QK e) (Q e) r p;exact⟨a e s,mf.2 ⟨j1 _,λE=>let hh:=H.QK e r s h;by grind,(X e).1,H.x e,v⟩,⟨r,rfl⟩,s,rfl⟩);by grind
  apply(CL E).t;apply kx.t;calc _<=∑_j∈A,(2:N):=su λj J=>H.H i j (mf.1 J).2.1
   _=_:=by rw[sK,sQ])
 refine⟨A\E,?_,?_⟩
 ·let p:(A.card:O)<=((A\E).card:O)+E.card:=by exact_mod_cast zG
  linarith only[p,e,P,U]
 ·exact λj J=>let⟨J,n⟩:=kg.1 J;⟨(ln<|λh=>n<|mf.2 ⟨j1 _,h⟩).le,(mf.1 J).2.2⟩
end GD
end Section
namespace Sw
open Ay RD
variable{ι:Type*}{F:cC ι}{L a δ:O}{S:PH L a δ}{B:RD S}{D:S.Data}{G:SH D.t}{P:B.Ph D}{Y:ι->Vw}{d:N}{v:B.d d}{w:Vw}{J K:N}{ν η:N->N}{Q:N->Lv B D->b4 O}{ε C:O}{k:N}{θ:Τ->b9 d->O}
namespace Ct
variable(A:Ct P G)
lemma FZ{n:N}{p:B.n}(ho:(bV ν n).s P p∉Mm.c A.ρ):A.fld ν Q n p=0:=by funext r;simp_all[fld,sO]
end Ct
end Sw
end FL.FR
section
open Polynomial
open scoped fwdDiff
namespace QF
section
variable{E:Type*}
section
variable[NA E][g8 O E]{p a b:E}{r:N}
abbrev S(E:Type*):=E×O->O
def D(a:E)(F:S E):S E:=λx=>F (x.1+x.2•a,x.2)-F x
def Z(p)(F:S E):=∀ᶠ x in 𝓝 (p,(0:O)),F x=0
abbrev Z.tr{F}(h:Z p F)(a):=let c:b8<|λx:E×O=>(x.1+x.2•a,x.2):=zg;(show oX _ _ _ by simpa[dD] using c.aJ (x:=(p,(0:O)))).ev h
abbrev Z.up{F}(h)(a)(n):=(by induction n with
 |zero=>exact h
 |succ n ih=>rw[ia];exact((ih.tr a).a4 ih).m λx H=>c8.2<|H.1.t H.2.s:Z p<|(D a)^[n] F)
lemma M(a b:E):u1 (D a)<|D b:=λF=>by funext x;grind[D]
lemma bound(F:S E){m n:N}(h:Z p<|(D a)^[m] F)(k:Z p<|(D<|a+b)^[n] F):Z p<|(D b)^[m+n] F:=by induction m generalizing n F with
 |zero=>simpa using h.up b n
 |succ m ih=>induction n generalizing F with
  |zero=>exact k.up b _
  |succ n jh=>
   let l:=ih _ (by rwa[<-IS]) (by rw[((M _ _).a9 _ _:(D<|a+b)^[n+1] _=_)];exact k.up a 1);let t:=jh _ (by rw[((M _ _).a9 _ _:(D a)^[m+1] (D (a+b) F)=_)];exact h.up _ 1)
    (by rwa[<-IS]);rw[show m+n.succ=m.succ+n by omega,(M b a).a9 _ _] at l;rw[(M b<|a+b).a9 _ _] at t;rw[N.add_succ,ia];apply(t.a4<|l.tr b).m;intro x H;simp[D,g9,<-gv] at H⊢;grind
def Flat(r)(p a)(f:E->O):=Z p<|(D a)^[r]<|λx=>f x.1
lemma F{f g:E->O}(h:Flat r p a f)(k:Flat r p b g)(l:Flat r p (a+b)<|f+g):Flat (r+r+r) p b f:=by
 let F:S E:=λx=>f x.1;let G:S E:=λx=>g x.1;let A(d:E)(m:N)(u v:S E):(D d)^[m] (u+v)=(D d)^[m] u+(D d)^[m] v:=by induction m with
  |zero=>rfl |succ m ih=>simp only[ia,ih];funext x;simp[D];ring
 unfold Flat;rw[u2];exact bound _ (by rw[((M _ _).a9 r).iterate_right r F];exact Z.up h _ _) (by
  let z:Z p<|(D<|a+b)^[r]<|F+G:=l;rw[A] at z;rw[((M _ _).a9 r).iterate_right r F];let w:Z p<|(D b)^[r]<|(D<|a+b)^[r] G:=by rw[((M _ _).a9 r).iterate_right r G];exact Z.up k _ _
  let y:=z.up b r;rw[A] at y;exact(y.a4 w).m λx c=>by simpa[c.2,cP] using c.1)
abbrev K(a:E)(f)(r)(x):=(by induction r generalizing x with |zero=>rfl |succ r ih=>simp[ia,D,fwdDiff,ih]:(D a)^[r] (λy=>f y.1) x=Δ_[x.2•a] ^[r] f x.1)
lemma J(P:O[X])(h:P.natDegree<r)(s t:O):Δ_[t] ^[r] (λu=>P.eval u) s=0:=let Q:=P.comp<|C s+C t*X;let e:Q.natDegree<r:=(qa.t<|ml _<|by compute_degree!).tl<|xJ h;let k:=CF (p9 e) (0:O);by simp only[hJ,Q,eval_comp,eval_add,p8,p7,eval_X,za,nE,mo,qu,Mc t] at k⊢;grind
end
section
variable{r:N}{a b:O}{f:O->O}
lemma Gk{h:O}(q:0<h)(hr:0<r)(H:∀x:O,a<=x->x<=b->Δ_[h] ^[r] f x=0):∃P:O[X],P.degree<r/\∀j:N,a+j*h<=b->f (a+j*h)=P.eval (a+j*h):=by
 let v (i:N):=a+i*h;let I:qM v ↑(jN r):=λi _ j _ e=>N.cast_injective<|hY q.bW<|fc e;let P:=Lagrange.interpolate (jN r) v<|f∘v;let Q:P.degree<r:=by grind[Lagrange.degree_interpolate_lt]
 let V:P.natDegree<r:=by
  by_cases p:P=0;·grind
  exact(qb p).2 Q
 use P,Q;intro j;induction j using N.strong_induction_on with |h j ih=>
  intro W;rcases lt_or_ge j r with t|t;·exact(Lagrange.eval_interpolate_at_node (f∘v) I<|kk.2 t).s
  let i:=j-r;let K:i+r=j:=N.sub_add_cancel t;let B (k:N)(u:k<=j):v k<=b:=(dd (mulR (Cl.2 u) q.le) a).t W;let e:=(H (v i) (AR<|mN (CN _) q.le)
  <|B i zR).t (J P V (v i) h).s;let U (k:N):v i+k•h=v (i+k):=by grind
  rw[hJ,hJ,jW,jW] at e;simp only[U,K,tsub_self,c5,N.choose_self,N.cast_one,mo,gE] at e;refine fc ((cA (·+f (v j)) ?_).t e);refine Sc rfl λk hk=>?_;let w:i+k<j:=by have:=kk.1 hk;omega
  rw[ih _ w<|B _ w.le]
lemma B(ha:a<b)(w:0<r) (H:∀x:O,a<=x->x<=b->dD f x/\∀t:O,0<t->t<=b-a->Δ_[t] ^[r] f x=0):∃P:O[X],P.natDegree<r/\∀x:O,a<x->x<b->f x=P.eval x:=by
 let h:=(b-a)/r;let p:0<h:=zL;have he:a+r*h=b:=by unfold h;field_simp;ring
 let W:h<=b-a:=zB;let⟨P,z,A⟩:=Gk p w λx l u=>(H x l u).2 _ p W;refine⟨P,?_,?_⟩
 ·by_cases q:P=0;·simpa[q] using w
  exact(qb q).2 z
 intro x l u;let t:=(x-a)/h;let y (n:N):=a+⌊t*n⌋₊*(h/n);have L:oX y atTop<|𝓝 x:=by
  let e:=((tendsto_nat_floor_mul_div_atTop (by unfold t;positivity:0<=t)).cp<|tendsto_natCast_atTop_atTop (R:=O)).mc h;convert! e.const_add a using 2;·simp only[u3,y];ring
  ·unfold t;field_simp;ring
 apply tendsto_nhds_unique_of_eventuallyEq (((H x l.le u.le).1).tendsto.cp L)<|P.continuous.aJ.tendsto.cp L;filter_upwards[eventually_gt_atTop 0,L.ev<|h9 u] with n hn d;have q:0<(n:O):=zL;let j:=div_pos p q;let⟨Q,V,B⟩:=Gk j w λz Z D=>(H z Z D).2 _ j<|(div_le_self p.le<|by exact_mod_cast hn).t W;have G:P=Q:=by
  refine eq_of_degrees_lt_of_eval_index_eq (jN r) (v:=λi:N=>a+i*h) (λi _ k _ e=>Nat.cast_injective<|hY p.bW<|fc e) (by simpa) (by simpa) ?_;intro i e;have b':a+i*h<=b:=he▸dd (mul_le_mul_of_nonneg_right (by exact_mod_cast (kk.1 e).le) p.le) a;have c:a+↑(i*n)*(h/n)=a+i*h:=by push_cast;field_simp
  have o:=B (i*n)<|c.le.t b';rw[c] at o;exact(A i b').s.t o
 rw[G];exact B _ d.le
end
section
variable[NA E][g8 O E]{p a b:E}{r:N}{f g:E->O}
def Chord(r)(S:cN E)(a)(f:E->O):=∀x∈S,∃P:O[X],P.natDegree<r/\∀t:O,x+t•a∈S->f (x+t•a)=P.eval t
abbrev vi(f:E->O)(a x)(h t)(r):=(by induction r generalizing t with
 |zero=>rfl |succ r ih=>simp[ia,fwdDiff,ih,add_smul,gv]:Δ_[h] ^[r] (λu:O=>f<|x+u•a) t=Δ_[h•a] ^[r] f (x+t•a))
variable{S:cN E}
lemma Chord.F(u:Chord r S a f)(o:fM S)(P:p∈S):Flat r p a f:=by have H:∀ᶠ x in (𝓝 (p,(0:O))),∀i∈jN<|r+1,x.1+((i:O)*x.2)•a∈S:=(eF _).2<|λi _=>(show b8<|λx:E×O=>x.1+((i:O)*x.2)•a by fun_prop).aJ.ev<|o.mem_nhds (by simpa);apply H.m;intro x X;let⟨P,Q,W⟩:=u x.1 (by simpa using X 0<|by simp);rw[K,show x.1=x.1+(0:O)•a by simp,<-vi];refine vc ?_<|J P Q 0 x.2;rw[hJ,hJ];exact Sc rfl λi hi=>by simp only[za,nE,W _<|X i hi]
lemma Flat.c(U:0<r)(u:Flat r p a f)(c:∀ᶠ x in 𝓝 p,dD f x):∃P:O[X],∀ᶠ t:O in 𝓝 0,f (p+t•a)=P.eval t:=by
 let m:b8<|λt:O=>p+t•a:=zg;let H:oX (λt:O=>p+t•a) (𝓝 0)<|𝓝 p:=by simpa using m.aj 0
 let F:=H.cp<|eV.aj ((0,0):O×O);let T:=(F.a3<|eQ.aj _).ev u;let⟨d,D,h⟩:=nt.1<|T.a4<|F.ev c;let e:=d/3;let v:0<e:=zG;let J (s:O)(l:-e<=s)(w:s<=e)(t:O)(tc:0<=t)(td:t<=e- -e):Δ_[t] ^[r] (λy:O=>f<|p+y•a) s=0/\dD f (p+s•a):=by rw[vi];change Δ_[(p+s•a,t).2•a] ^[r] f (p+s•a,t).1=0/\_;rw[<-K];let q:=h (y:=(s,t)) (by simp only[l3,Dq,bZ,max_lt_iff,dy];grind);exact⟨q.1,q.2⟩
 let⟨P,_,W⟩:=B (zb:-e<e) U (f:=λy:O=>f<|p+y•a) λs l u=>⟨(J s l u 0 LR zb).2.tendsto.cp<|m.aj _,λt b T=>(J s l u t b.le T).1⟩;exact⟨P,f1 (Ioo_mem_nhds (zb:-e<0) v) λt h=>W t h.1 h.2⟩
end
abbrev Pt:=O×O
abbrev Bi:=b5 (b9 2) O
def V(p:Pt):Bi→ₐ[O] O:=r3 ![p.1,p.2]
abbrev Ub(p)(X)(P:O[X]):=(by rw[<-aeval_algHom_apply];rfl:V p (aeval X P)=P.eval (V p X))
def ar(a b:Pt):O:=a.1*b.2-a.2*b.1
def aQ(a b p:Pt):Bi:=MvPolynomial.C (ar a b)⁻¹*(MvPolynomial.C b.2*(MvPolynomial.X 0-MvPolynomial.C p.1)-MvPolynomial.C b.1*(MvPolynomial.X 1-MvPolynomial.C p.2))
lemma ax(p x a b:Pt):V x (aQ a b p)=(ar a b)⁻¹*ar (x-p) b:=by simp only[aQ,V,ar,fJ,mS,r5,r4];simp[Mc]
lemma Gq(p x a b:Pt)(h:ar a b≠0):p+V x (aQ b a p)•b+V x (aQ a b p)•a=x:=by rw[ax,ax,show ar b a=-ar a b by unfold ar;ring,inv_neg];unfold ar at*;ext<;>simp[k8,l0,lZ,lP,show∀(x:O)(b:Pt),(x•b).1=x*b.1 from λ_ _=>rfl,show∀(x:O)(b:Pt),(x•b).2=x*b.2 from λ_ _=>rfl]<;>field_simp<;>ring
lemma vx(a b p:Pt):oX (λx=>V x<|aQ a b p) (𝓝 p)<|𝓝 0:=by simp_rw[ax];simpa[ar] using (show b8<|λx=>(ar a b)⁻¹*ar (x-p) b by unfold ar;fun_prop).aj p
end
lemma v{f:Pt->O}{a b p:Pt}{r:N}{S}(I:ar a b≠0)(o:fM S)(P:p∈S)(u:Chord r S a f)(w:∀x∈S,∃P:O[X],∀ᶠ t:O in 𝓝 0,f (x+t•b)=P.eval t):∃P:Bi,∀ᶠ x in 𝓝 p,f x=V x P:=by
 let m (v p:Pt):oX (λt:O=>p+t•v) (𝓝 0)<|𝓝 p:=by simpa using(show b8<|λt:O=>p+t•v by fun_prop).aj (0:O)
 let⟨z,H,Z⟩:=(infinite_of_mem_nhds _<|(m a p).ev<|o.aS P).exists_subset_card_eq r;choose! Q L using λi (j:i∈z)=>w _<|H j;let A:=aQ a b p;let B:=aQ b a p;refine⟨∑i∈z,aeval B (Q i)*aeval A (Lagrange.basis z id i),?_⟩;let e:=((m b p).cp<|vx b a p).ev<|o.aS P;let Y:∀ᶠ x in 𝓝 p,∀i∈z,f (p+i•a+V x B•b)=(Q i).eval (V x B)/\p+i•a+V x B•b∈S:=(vx b a p).ev<|(eF _).2<|λi j=>(L i j).a4<|(m b _).ev<|o.aS<|H j;filter_upwards[e,o.aS P,Y] with x e X Y;let t:=V x B;let⟨P,H,J⟩:=u _ e;rw[u3] at J;let T:=J (V x A) (by rwa[Gq p x a b I]);rw[Gq p x a b I] at T;rw[T,ig];conv_lhs=>rw[Lagrange.eq_interpolate (s:=z) (f:=P) (Set.injOn_id _)<|by rw[Z];exact qc.tl<|xF H,Lagrange.interpolate_apply,p4]
 exact sum_congr rfl λi h=>by rw[fJ,Ub,Ub,p7,p8,id,<-J _<|by rw[gy];exact(Y i h).2,gy,(Y i h).1]
lemma PQ{P Q:Bi}{p:Pt}(h:∀ᶠ x in 𝓝 p,V x P=V x Q):P=Q:=by
 let⟨d,D,W⟩:=nt.1 h;let c:=![p.1,p.2];apply r7 (λi=>Set.Ioo _<|c i+d)<|λi=>qO zb;intro x X;let K (i:b9 2):|x i-c i|<d:=by grind
 let A:u4 (x 0,x 1) p<d:=iu (K 0)<|K 1;let w:=W A;unfold V at w;rw[r6,show ![(x 0,x 1).1,(x 0,x 1).2]=x by funext i;fin_cases i<;>rfl] at w;grind
abbrev w{f:Pt->O}{S}(h:iE S)(u:∀p∈S,∃P:Bi,∀ᶠ x in 𝓝 p,f x=V x P):=(by
 rcases S.eq_empty_or_nonempty with z|⟨z,Z⟩;·use 0,by simp[z]
 let:cF Bi:=⊥;let:DiscreteTopology Bi:=⟨rfl⟩;choose! P W using u;let H:iB P S:=by intro x X;apply (continuousWithinAt_const (b:=P x)).congr_of_eventuallyEq_of_mem _ X;filter_upwards[dA,(W x X).eventually_nhds.fm iy] with y Y e;exact PQ<|f2 (W y Y) e λ_ a b=>a.s.t b
 exact⟨P z,λx X=>by rw[h.constant H Z X];exact (W x X).self_of_nhds⟩:∃P:Bi,∀x∈S,f x=V x P)
lemma T{f g:Pt->O}{a b:Pt}{S:cN Pt}{r:N}(H:0<r)(I:ar a b≠0)(o:fM S)(d:iE S) (c:iB f S) (A:Chord r S a f)(B:Chord r S b g)(C:Chord r S (a+b)<|f+g):∃P:Bi,∀x∈S,f x=V x P:=w d λp hp=>v I o hp A λx X=>(F (A.F o X) (B.F o X)<|C.F o X).c zR<|(o.aS X).m λx h=>(c x h).continuousAt<|o.mem_nhds h
section
variable{X I L:Type*}
def AJ(x y:Pt):O:=|x.1-y.1|+|x.2-y.2|
lemma Fs(x y):AJ x y=AJ y x:=by simp[AJ,aC]
lemma nn(x y):0<=AJ x y:=by unfold AJ;bound
lemma Ti(x y z):AJ x z<=AJ x y+AJ y z:=by grind[AJ]
def EI (P:X->Pt) (K):=∀(c:Pt) (n:N),0<n->∀s:b6 X,(∀x∈s,AJ (P x) c<=50*n)->(#s:O)<=K*n^2
def Ys(P:X->Pt)(f g:X->L)(B:b6 X)(i j):=∃D⊆B,D.Nonempty/\∀x∈D,f x=i/\(∀y∈D,AJ (P x) (P y)<=6*#D)/\∀n:N,#D<=n->∃t:b6 X,#t=n/\∀y∈t,g y=j/\AJ (P y) (P x)<=43*n
variable{P:X->Pt}{K:O}{f g:X->L}{B:b6 X}
lemma Ko(k:0<=K)(h:EI P K){t r:I->L}(J:Ij λi=>(t i,r i)){s:b6 I}(c:∀i∈s,Ys P f g B (t i)<|r i):(#s:O)<=K*#B:=by induction s using ki generalizing B with |_ s ih=>
  rcases s.ai with z|w;·simp[z];positivity
  choose! D d u C using c;let⟨i,H,U⟩:=s.a0 λx=>#(D x) w;let m:=#(D i);let⟨a,A⟩:=u i H;let p j:=Disjoint (D i)<|D j;let e:=s.filter λj=>¬p j;let Q:=ih (s.filter p) zG (B:=B\D i) λj v=>let⟨V,Z⟩:=mf.1 v;⟨_,λx X=>kg.2 ⟨d j V X,λb=>kt.1 Z b X⟩,u j V,C j V⟩;let l(j)(v:j∈e):t j=f a/\∃q:b6 X,#q=m/\∀x∈q,g x=r j/\AJ (P x) (P a)<=50*m:=by let⟨n,Z⟩:=mf.1 v;let⟨b,y,z⟩:=not_disjoint_iff.1 Z;let⟨W,_,T⟩:=C j n b z;let⟨q,q',G⟩:=T m<|U j n;exact⟨W.s.t<|(C i H b y).1.t (C i H a A).1.s,q,q',λx X=>⟨(G x X).1,by linarith[Ti (P x) (P b)<|P a,(G x X).2,(C i H b y).2.1 a A]⟩⟩
  choose! F G W using λj v=>(l j v).2;let Z:(#e:O)<=K*m:=by let R:=h (P a) m (jY.2<|u i H) (e.biUnion F) λx X=>let⟨j,V,E⟩:=j9.1 X;(W j V x E).2;let I':(e:cN I).PairwiseDisjoint F:=λj y l' L ne=>kt.2 λx X Y=>ne<|J<|k7 ((l j y).1.t (l l' L).1.s)<|(W j y x X).1.s.t (W l' L x Y).1;rw[kv I',Sc rfl G,sK,nE] at R;push_cast at R;exact lr (by rw[mA,<-sq];grind) (by exact_mod_cast jY.2<|u i H:0<(m:O))
  rw[<-kG (s:=s) p,<-kc<|d i H,CA,CA,MD];exact Aa Q Z
end
section
variable{X L:Type*}{P:X->Pt}{s:N}{f g:X->L}{x y:X}{R:O}{a:Pt}{U W B:b6 X}
def Cm(P:X->Pt)(x):=(P x).swap
lemma HU(P:X->Pt)(x y:X):AJ (Cm P x) (Cm P y)=AJ (P x) (P y):=Ad ..
lemma Gu(P:X->Pt)(x:X)(a:Pt):AJ (Cm P x) a.swap=AJ (P x) a:=Ad ..
def BX(P:X->Pt)(a)(x y):=8*AJ (P x) (P y)+AJ (P x) a+AJ (P y) a
lemma wa(P:X->Pt)(a:Pt)(x y:X):BX (Cm P) a.swap y x=BX P a x y:=by grind[BX,HU,Gu,Fs]
def Gt (P:X->Pt) (s) (f:X->L) (x):=∀(n:N),s<=n->∀u:O,|(P x).1-u| >=8*n->∃t:b6 X,#t=n/\∀z∈t,f z=f x/\AJ (P z) (P x)<=3*n/\ |(P z).1-u|+|(P z).2-(P x).2|<=|(P x).1-u|-n/2
def RY(P)(s)(f:X->L)(U B:b6 X)(a)(R):=∀x∈U,Gt P s f x/\∀z,f z=f x->AJ (P z) a<=18*R->z∉U->z∈B
lemma Ka (u:RY P s f U B a R)(V:x∈U)(v:Gt (Cm P) s g y)(h:BX P a x y<=18*R) (t:∀z∈U,f z=f x->BX P a x y<=BX P a z y) (d:|(P x).2-(P y).2|<=|(P x).1-(P y).1|) (b:16*(s+1:O)<AJ (P x) (P y)):Ys P f g B (f x)<|g y:=by
 let m:=⌊|(P x).1-(P y).1|/8⌋₊;let E:=N0.floor_le (show 0<=|(P x).1-(P y).1|/8 by positivity);let F:=N0.lt_floor_add_one<||(P x).1-(P y).1|/8;let p:s< m:=xF (show (s:O)< m by unfold m;unfold AJ at b;linarith);let M:0<(m:O):=by exact_mod_cast N0.zero_lt_of_lt p
 let H:AJ (P x) (P y)<=32*m:=by
  let l:(1:O)<=m:=by exact_mod_cast N0.zero_lt_of_lt p
  unfold AJ;linarith
 let⟨D,k,Z⟩:=(u _ V).1 m p.le (P y).1 (by linarith);let Q (z)(w:z∈D):BX P a z y<BX P a x y:=by
  let⟨_,l,i⟩:=Z z w;let j:AJ (P z) (P y)<=AJ (P x) (P y)-m/2:=by unfold AJ;linarith[aL (P z).2 (P x).2 (P y).2]
  unfold BX;linarith[Ti (P z) (P x) a]
 refine⟨D,?_,jY.1 zR,λz r=>⟨(Z z r).1,?_,?_⟩⟩
 ·exact λz w=>let J:=Q z w;(u _ V).2 _ (Z z w).1 (by unfold BX at*;linarith[nn (P z)<|P y,nn (P y) a])
  <|λq=>J.neG<|t _ q (Z z w).1
 ·intro l K;rw[k];linarith[Ti (P z) (P x)<|P l,(Z z r).2.1,(Z l K).2.1,Fs (P l)<|P x]
 ·intro n N;rw[k] at N;let⟨T,A,W⟩:=v n zR ((Cm P y).1+8*n) (by rw[sub_add_cancel_left,eI,Ao zL]);refine⟨T,A,λl L=>⟨(W l L).1,?_⟩⟩;let o:=(W l L).2.1;rw[HU] at o;linarith[Ti (P l) (P y)<|P x,Ti (P l) (P x)<|P z,Fs (P y)<|P x,Fs (P z)<|P x,(Z z r).2.1,(Cl.2 N:(m:O)<=n)]
def Hd(P)(s:N)(f g:X->L)(U W:b6 X)(a)(R)(i j):=∃x∈U,∃y∈W,f x=i/\g y=j/\BX P a x y<=18*R/\AJ (P x) (P y)<=16*(s+1:O)
def Ap(P:X->Pt)(f:X->L)(U:b6 X)(a)(R)(i):=∃x∈U,f x=i/\AJ (P x) a<=R
lemma BF{i j:L}(u:RY P s f U B a R)(v:RY (Cm P) s g W B a.swap R) (I:Ap P f U a R i)(J:Ap P g W a R j) (H:¬Hd P s f g U W a R i j):Ys P f g B i j∨Ys (Cm P) g f B j i:=by
 let⟨p,L,F,Z⟩:=I;let⟨q,M,G,T⟩:=J;let S:=(U×ˢ W).filter λz=>f z.1=i/\g z.2=j;let E:(p,q)∈S:=mf.2 ⟨mm.2 ⟨L,M⟩,F,G⟩;let⟨(x,y),X,h⟩:=S.bY (λz=>BX P a z.1 z.2) ⟨_,E⟩;let⟨K,I,J⟩:=mf.1 X;let⟨A,D⟩:=mm.1 K;let c:BX P a x y<=18*R:=(h _ E).t (by unfold BX;grind[Ti (P p) a<|P q,Fs a<|P q]);let b:=ln λe=>H ⟨x,A,y,D,I,J,c,e⟩;rw[<-I,<-J];rcases la _ |(P x).1-(P y).1|with m|m
 ·left;exact Ka u A (v y D).1 c (λz z' e=>h (z,y)<|mf.2 ⟨mm.2 ⟨z',D⟩,e.t I,J⟩) m b
 ·right;refine Ka v D (by rw[λP=>(rfl:Cm (Cm P)=P)];exact(u x A).1) (by rwa[wa]) ?_ ?_ ?_
  ·intro z z' e;rw[wa,wa];exact h (x,z)<|mf.2 ⟨mm.2 ⟨A,z'⟩,I,e.t J⟩
  ·change|(P y).1-(P x).1|<=|(P y).2-(P x).2|;rwa[aC,aC (P y).2]
  ·rwa[HU,Fs]
lemma GA {K : O} (k : 0 <= K) (h : EI P K)(u : RY P s f U B a R) (v : RY (Cm P) s g W B a.swap R)
    (I J : b6 L) (H : ∀ i ∈ I, Ap P f U a R i) (Q : ∀ j ∈ J, Ap P g W a R j)
    (M : 2*K*(#B:O)<(#I:O)*#J) :
    ∃ i ∈ I, ∃ j ∈ J, Hd P s f g U W a R i j :=by
 by_contra! L';apply M.neG;rw [<- cM,<- Cr];apply (let b:=I ×ˢ J;λ(z:∀ p∈b,Ap P f U a R p.1/\Ap P g W a R p.2/\¬ Hd P s f g U W a R p.1 p.2)=>by
     let C (p : L × L) := Ys P f g B p.1 p.2;have e : EI _ K := λc n m X' H => h c.swap n m _ λl w =>(Gu P l c.swap).ge.t (H l w)
     have A : (#(b.filter C):O) <= K * #B :=Ko (f:=f) (g:=g) (t:=lg) (r:=k9) k h (λ_ _ w => w) λi I => (mf.1 I).2
     have T : (#(b.filter λp => ¬ C p):O) <= K * #B := Ko (f:=g) (g:=f) (t:=k9) (r:=lg) k e Prod.swap_injective (by grind[BF])
     let F := kG (s:=b) C;rw [<- F,CA];linarith);grind
lemma Fk(p:ℤ->X)(J:Ij p)(e:∀i,f (p i)=f x)(h:∀i:ℤ,s<=|(i:O)|->AJ (P<|p i) ((P x).1+i,(P x).2)<=|(i:O)|/8):Gt P s f x:=by
 intro n N u Q;let c (j:N0):ℤ:=if(P x).1<=u then↑j else-↑j;use (Ico n<|2*n).image<|p∘c,?_,?_
 ·rw[kr _<|J.comp<|λi j w=>zG,N0.card_Ico];omega
 intro z Z;obtain⟨j,A,rfl⟩:=mG.1 Z;let⟨l,r⟩:=mem_Ico.1 A;let L:(n:O)<=j:=xF l;let R':(j:O)<2*n:=xF r;let V:|(c j:O)|=j:=by unfold c;split<;>simp
 let H:=h (c j)<|((Cl.2 N).t L).t V.ge;rw[V] at H;let w:Pt:=((P x).1+(c j:O),(P x).2);let q:AJ w (u,(P x).2)=|(P x).1-u|-j:=by simp only[AJ,w,bf,aZ,cP];unfold c;split<;>push_cast<;>grind
 refine⟨e _,(Ti (P<|p<|c j) w<|P x).t ?_,(Ti (P<|p<|c j) w (u,(P x).2)).t ?_⟩;·rw[show AJ w (P x)=j by simp[AJ,w,V]];linarith
 ·rw[q];linarith
end
section
variable{X Y I:Type*}
section
variable[cF X][cF Y]{l:cC I}{ξ:I->X}{v:I->Y}{K:cN Y}{x:X}{a b:Y}
def Bq(l)(ξ:I->X)(x):=l⊓comap ξ (𝓝 x)
def uD(l)(ξ)(v:I->Y)(x:X):={z|MapClusterPt z (Bq l ξ x) v}
lemma BG{p:I->Prop}:(∃ᶠ i in Bq l ξ x,p i)↔∀U∈𝓝 x,∃ᶠ i in l,ξ i∈U/\p i:=by
 simp only[Bq,frequently_iff,mem_inf_iff,mem_comap];constructor
 ·intro h U H T t;let⟨i,⟨j,k⟩,w⟩:=h ⟨T,t,ξ⁻¹' U,⟨U,H,Set.Subset.rfl⟩,rfl⟩;use i,j,k
 ·rintro h T⟨s,S,t,⟨u,U,T'⟩,rfl⟩;grind[h u U S]
abbrev Eo{l:cC I}{x:X}{ξ:I->X}(h:iQ x l ξ):=(let⟨U,u,H⟩:=iF.1 h;o8.1 ⟨U,le_inf u<|o7.1 H⟩:(Bq l ξ x).NeBot)
lemma P[cO Y](h:cJ K)(m:∀ᶠ i in l,v i∈K):cJ<|uD l ξ v x:=by exact h.of_isClosed_subset isClosed_setOfPred_clusterPt λ_ H=>h.isClosed.mem_of_mapClusterPt H<|m.fm i0
def Mix(E:cN Y)(f g:Y->O):=∀a∈E,∀b∈E,∃z∈E,f z=f a/\g z=g b
lemma Mix.m{E:cN Y}{f g k:Y->O}{a b:O}(h:cJ E)(c:b8 g)(u:Mix E f g)(w:Mix E f k)(s:∀t,k t=a*f t+b*g t) (A:a≠0)(B:b≠0){y z}(m:y∈E)(n:z∈E):f y=f z:=by
 let⟨x,H,l⟩:=h.exists_isMaxOn ⟨y,m⟩ c.continuousOn;let t{p q}(P:p∈E)(Q:q∈E):a*(f p-f q)/b<=0:=by let⟨i,I,M,N⟩:=u p P x H;let⟨j,J,R,T⟩:=w q Q i I;rw[show a*(f p-f q)/b=g j-g x by grind];exact c7.2<|l J
 let D:=t n m;grind[ly]
lemma Ue[cO Y](h:cJ K)(m:∀ᶠ i in l,v i∈K){f g:Y->O}(c:b8 f)(d:b8 g){p q:O} (z:∀U∈𝓝 x,∀e:O,0<e->∃ᶠ i in l,ξ i∈U/\|f (v i)-p|<e/\|g (v i)-q|<e):∃a∈uD l ξ v x,f a=p/\g a=q:=by let r:iQ (p,q) (Bq l ξ x)<|λi=>(f<|v i,g<|v i):=Metric.nhds_basis_ball.mapClusterPt_iff_frequently.2 λe E=>BG.2 λU h=>(z U h e E).mono λ_ H=>⟨H.1,iu H.2.1 H.2.2⟩;let⟨U,u,t⟩:=iF.1 r;let⟨a,_,H⟩:=h.bB (U.map v)<|m.fm<|u.t i0;let w:oX v (U:cC I)<|𝓝 a:=H;exact⟨a,w.mapClusterPt.mono u,uQ<|tu ((c.prodMk d).aJ.tendsto.cp w) t⟩
end
variable{d r:N}{S:cN Pt}
abbrev c(d):=b9 d->O
def Aj(v y:c d):=∑j,v j*y j
lemma Cw(v:c d):b8<|Aj v:=by unfold Aj;fun_prop
def j(v)(F:Pt->c d)(k)(x):=k*Aj v (F x)
def EK(S:cN Pt)(r)(v:c d)(m)(F):=∀s k:O,Chord r S (s•(1,m))<|j v F k
structure Wb(v w z:c d)(m n o a b:O):Prop where
 na:a≠0
 g:b≠0
 t:a+b=1
 SP:a*m+b*n=o
 s:m≠n
 e:∀y,Aj z y=a*Aj v y+b*Aj w y
end
variable{d r:N}{S:cN Pt}{v w z:c d}{m n o a b:O}{F:Pt->c d}
lemma Wb.p(h:Wb v w z m n o a b)(q:0<r)(O:fM S)(D:iE S) (c:iB F S)(H:EK S r v m F)(J:EK S r w n F) (K:EK S r z o F):∃P:Bi,∀x∈S,Aj v (F x)=V x P:=by
 let Q:iB (j v F 1) S:=continuousOn_const.mul<|(Cw _).comp_continuousOn c;let⟨P,p⟩:=T q (by change a*1*(b*n)-a*m*(b*1)≠0;grind[mz (mz h.na h.g)<|SZ.2 h.s.symm]) O D Q (H _ 1) (J _<|b/a) (by let L:a•((1,m):Pt)+b•((1,n):Pt)=(1:R0)•(1,o):=k7 (by simp_all[h.t]) (by simp_all[h.SP]);rw[show j v F 1+j w F (b/a)=j z F a⁻¹ by funext y;simp only[qy,j,h.e];have:=h.na;field_simp,L];exact K _ _);use P,by simpa only[j,om] using p
variable{L I:Type*}{l:cC I}{ξ:I->Pt}{u:I->c d}{K:cN<|c d}{V':L->c d}{m':L->O}{distinguish:L->L->Prop}
structure Atlas(V:L->c d)(m:L->O)(P:L->L->Prop):Prop where
 s:∀a:c d,(∀i,Aj (V i) a=0)->a=0
 t:∀i,∃j k a b,P i j/\P i k/\Wb (V i) (V j) (V k) (m i) (m j) (m k) a b
lemma Atlas.g(A:Atlas V' m' distinguish)(h:cJ K)(m:∀ᶠ i in l,u i∈K)(L:∀x∈S,iQ x l ξ) (M:∀x∈S,∀i j,distinguish i j->Mix (uD l ξ u x) (Aj<|V' i) (Aj<|V' j)):∃G:Pt->c d,iB G S/\∀x∈S,oX u (Bq l ξ x)<|𝓝<|G x:=by
 choose! G g using λx (X:x∈S)=>(by let:(l⊓comap ξ (𝓝 x)).NeBot:=Eo<|L x X;obtain⟨z,_,Z⟩:=h.exists_mapClusterPt_of_frequently ((m.fm i0).frequently:∃ᶠ i in Bq l ξ x,u i∈K);exact⟨z,Z⟩:(uD l ξ u x).Nonempty);let C (x)(X:x∈S)(y)(Y:y∈uD l ξ u x):y=G x:=by refine c8.1<|A.s _ ?_;intro i;let⟨j,k,a,b,J,W,R⟩:=A.t i;simpa[Aj,Ml,Sd] using c8.2<|Mix.m (P h m) (Cw _) zG zG R.e R.na R.g Y<|g x X
 let R (x)(X:x∈S):oX u (Bq l ξ x)<|𝓝<|G x:=h.tendsto_nhds_of_unique_mapClusterPt (m.fm i0)<|λy _=>C x X y;refine⟨G,λx X=>o4.2 λU H=>?_,R⟩;let⟨V,Z,T⟩:=(hasBasis_nhds_closure _).mem_iff.1 H;let⟨W,w,_,⟨Q,q,M⟩,Y⟩:=eventually_inf.1<|(R x X).ev Z;filter_upwards[dA,(eventually_eventually_nhds.2 q).fm iy] with y A B;exact T<|isClosed_closure.mem_of_mapClusterPt (g y A)<|f2 (Filter.Eventually.fm i0 w) ((o7.2 i1).ev B) λ_ a b=>subset_closure<|Y _ ⟨a,M b⟩
lemma Atlas.p(A:Atlas V' m' distinguish)(h:0<r)(O:fM S)(D:iE S)(c:iB F S)(H:∀i,EK S r (V' i) (m' i) F):∃G:b9 d->Bi,∀x∈S,∀j,F x j=V x (G j):=by
 refine (λs (A:∀i,∃P:Bi,∀x∈S,Aj (V' i) (F x)=V x P)=>by
  let T:=mE λx:S=>(V x.1).toLinearMap;let f (j:b9 d):S->R0:=λx=>F x j;let H (j):f j∈mj T:=by by_contra e;let⟨b,B,E⟩:=q6 e i2;apply B;refine CF (s (b∘f) ?_) j;intro i;let⟨P,U⟩:=A i;let u:b (T P)∈(mj T).map b:=⟨T P,⟨P,rfl⟩,rfl⟩;rw[E,q5,<-show∑j,V' i j•f j=T P by funext x;simp only[sY,qw,sQ];exact U _ x.2,ig] at u;simpa only[Mp,sQ,Aj,ca] using u
  choose G g usingλj=>mb.1<|H j;use G,λx X j=>CF (g j).s ⟨x,X⟩) A.s<|λi=>?_;let⟨j,k,a,b,_,_,R⟩:=A.t i;exact R.p h O D c (H i) (H j)<|H k
end QF
end
section
open QF
namespace FL.FR.Sw
open Ay RD
variable{ι:Type*}{F:cC ι}{L a δ:O}{S:PH L a δ}{B:RD S}{D:S.Data}{G:SH D.t}{P:B.Ph D}{Y:ι->Vw}{d:N}{v:B.d d}{w:Vw}{J K:N}
namespace Air
lemma sg{u v:Pt}(h:ar u v≠0):∃T:Frm,T u=(1,0)/\T v=(0,1):=by
 let L:Pt≃ₗ[O] Pt:=
  {toFun:=λx=>x.1•u+x.2•v
   invFun:=λx=>((ar u v)⁻¹*ar x v,(ar v u)⁻¹*ar x u)
   left_inv:=by intro x;simp_all[ar];grind
   right_inv:=λx=>by simpa[ax,Ad] using Gq 0 x u v h
   map_add':=λx y=>by simp[add_smul];abel
   map_smul':=λc x=>by simp[tC]};let f:L.toContinuousLinearEquiv (0,1)=v:=by change(0:O)•u+(1:O)•v=v;simp
 exact⟨L.toContinuousLinearEquiv.symm,L.toContinuousLinearEquiv.symm_apply_eq.2 (show L.toContinuousLinearEquiv (1,0)=u by change(1:O)•u+(0:O)•v=u;simp).s,L.toContinuousLinearEquiv.symm_apply_eq.2 f.s⟩
lemma Fc(H:P.Ge){i j:B.W}(w:B.SP i≠B.SP j):∃T:Frm,T (P.t i)=(1,0)/\T (P.t j)=(0,1):=sg<|by rw[H.m,H.m];change P.d i*(B.SP j*P.d j)-B.SP i*P.d i*P.d j≠0;grind[mz (MP (H.q i)<|H.q j).bW _]
def AK(B:RD S)(M:Frm)(p:B.n):=M<|iR p.1
lemma xM(x y:Pt):‖x-y‖<=AJ x y/\AJ x y<=2*‖x-y‖:=by grind[AJ,lJ,lZ,lP,O.bd]
lemma CX(M:Frm)(D:O):∃k:N,∀{p q:Ix}{n:N},AJ (M<|iR p) (M<|iR q)<=D*n->p∈Bx q (k*n):=by let⟨k,h⟩:=Eg<|‖M.symm.toContinuousLinearMap‖*D;use k,λ{p q n}a=>il.1 ?_;let e:=(xM ..).1.t a;rw[<-mS,<-iS] at e;let g:‖M.symm<|M<|iR<|p-q‖<=‖M.symm.toContinuousLinearMap‖*‖M<|iR<|p-q‖:=M.symm.toContinuousLinearMap.a8 _;rw[M.symm_apply_apply] at g;rw[cM];exact g.t<|(mulL e<|Ng _).t<|by grind[mA,mulR,h.le]
abbrev JW(B:RD S)(M):=(by
 let⟨k,H⟩:=CX M 100;use Cp k,aP _,λc n N s e=>?_;rcases s.ai with w|⟨p,h⟩;·rw[w,kH,cz];exact mN (aP _).le<|sN _
 apply Ln _<|bX k N p.1;exact Cl.2<|cI _ λz Z=>H<|(Ti _ c _).t<|by rw[Fs c];change AJ (AK B M z) c+AJ (AK B M p) c<=_;grind[e z Z,e p h] pr.injOn:∃K:O,0<K/\EI (AK B M) K)
def vi(B:RD S)(r)(p):=B.o p r
def Aq(T:Frm)(P:B.Ph D)(i):=‖T (P.t i)-((1:O),0)‖<=1/32
lemma Gj(P:B.Ph D)(Z:B.RT)(G:SH D.t)(T:Frm):∃N:N0,∀ᶠ j in aT,∀s≥uP N<|G.s j,∀p:B.n,∀r,¬B.H G j p.1->Aq T P (B.o p r)->Gt (AK B<|P.A.trans T) s (vi B r) p:=by
 let M:=P.A.trans T;let C:=‖M.toContinuousLinearMap‖;let b:=(MH L a)⁻¹;let⟨N,H⟩:=Eg<|256*C;let q:0<=C:=Ng _;refine⟨N,?_⟩;filter_upwards[(show oX (λj=>C*b*dY j) aT<|𝓝 0 by grind[dZ.const_mul<|C*b]).ev<|gx<|show(0:O)<1/64 by norm_num] with j J;intro s h p r A E;let i:=(p,r);refine Fk (Z.P i) (Z.j i) (Z.p i) ?_;intro k Q;let K:(s:O)<=k.natAbs:=xJ Q;let w:=JG P.y Z (i:=i) A<|(lX _ _).t<|h.t<|xF K;let f:=iR<|(Z.P i k).1-p.1;let c:=b•B.vl D (B.o p r);let e:=((1:O),(0:O));let V:‖(k:O)•(M c-e)‖<=|(k:O)| *(1/32):=by rw[nr,O.bd];exact mulL E<|An _
 let l:‖M f-(k:O)•e‖<=|(k:O)|/16:=by rw[show M f-(k:O)•e=M (f-(k:O)•c)+(k:O)•(M c-e) by rw[mS,Mp,Ss];abel];apply(e5 _ _).t;apply(Aa ((M.toContinuousLinearMap.a8 _).t<|mulL w q) V).t;exact xO (H.le.trans<|(Cl.mpr<|(Lx _ _).trans h).trans Q)<|mulL J.le<|An (k:O)
 apply(xM _ _).2.t;rw[show((AK B M p).1+(k:O),(AK B M p).2)=AK B M p+(k:O)•e by ext<;>simp[e],<-f7,AK,AK,<-mS,<-iS];exact(mulL l (zW:(0:O)<=2)).t zb
def Ac(T:Frm):Frm:=T.trans<|uH O O O
def DC(P:B.Ph D)(n)(p):=P.o 0 n p
abbrev XS(T:Frm)(P:B.Ph D)(x){n}(h:0<n)(p):=(by rw[<-show (n:O)•T (DC P n p.1)=AK B (P.A.trans T) p by rw[DC,Ph.o,bZ,Mp,i3 (zL:(n:O)≠0)];rfl];simp[AJ,lj,sQ,<-Ml,Am,N.abs_cast,MD]:AJ (AK B (P.A.trans T) p) ((n:O)•T x)=(n:O)*AJ (T<|DC P n p.val) (T x))
lemma FX{F:Τ->Prop}(h:∃ᶠ i in Ty J,F i):∃c:O,0<c/\∃t:N,∀ᶠ n:N in U,c*(n:O)^2<=(#((Bx 0<|J*n).filter λp=>F (t,n,p)):O):=by change¬∀ᶠ i in Ty J,¬F i at h;rw[Et] at h;push d2 at h;let⟨c,C,H⟩:=h;let⟨t,W⟩:=H.exists;use c,C,t
abbrev Ig{f}{c}(h:Hm (B.BZ f) c) (C):=(by
  refine Et.2 λe E=>?_;let⟨k,K⟩:=Wn.G J h C<|Hp E;apply f1<|EG k;intro t T;apply f2 K<|(eG 0).fm UL;intro n H N;refine LL (b:=(#((Bx 0<|J*n).filter _):O)) ?_<|H.tl<|e7 (Hl E) zL;refine Cl.2<|CL<|j8 _ λq _ M x X F=>?_;unfold BZ at F;split at F;next b=>exact M ⟨⟨q+x,b⟩,bm T<|Jm q X,F⟩
  exact(lt_irrefl _) F:∀ᶠ i in Ty J,∃p:B.n,p.val∈Bx i.2.2 i.1/\0<f p)
def tk (B:RD S) (J) (u:N->B.n->Prop):=∃c:O,0<c/\∀ᶠ n:N in U,∃E:b6 B.n,c*(n:O)^2<=#E/\∀p∈E,p.1∈Bx 0 (J*n)/\u n p
lemma Iz{u:N->B.n->Prop}(h:∃ᶠ i in Ty J,∃p:B.n,p.1∈Bx i.2.2 i.1/\u i.2.1 p):tk B (J+1) u:=by
 let⟨c,C,t,H⟩:=FX h;use c/(((2*t+1)^2:N):O),zB;apply f2 H<|(EG t).fm UL;intro n A T;let E:=((bV id n).y B<|J+1).filter<|u n;let W (p:B.n):p∈E↔p.1∈Bx 0 ((J+1)*n)/\u n p:=by unfold E;rw[mf,Mn];rfl
 refine⟨E,?_,λp a=>(W p).1 a⟩;rw[Dd,Di zB,<-cM];apply A.t;apply Cl.2;apply Ln _ (by
  let H:(Bx 0<|J*n).filter (λq=>¬vd (λn=>E) t n q)⊆((λn=>E) n).biUnion λp=>Bx p.1 t:=by intro q Q;let u:=(mf.1 Q).2;unfold vd at u;push d2 at u;let⟨p,P,h⟩:=u;exact j9.2 ⟨p,h,mX.1 P⟩
  apply(CL H).t;exact kx.t<|by simp only[Cx,sK,sQ,i4]);exact CL<|λq w=>let⟨Q,p,P,R⟩:=mf.mp w;mf.mpr ⟨Q,λH=>H p P<|(W p).mpr ⟨da LR T Q P,R⟩⟩
lemma Kl{u:N->Ix->Prop}{c:O}(C:0<c)(h:∀ᶠ n:N in U,c*(n:O)^2<=(#((Bx 0<|J*n).filter<|u n):O)):∃ᶠ i in Ty J,u i.2.1 i.2.2:=λe=>let⟨t,T⟩:=(Et.1 e c C).ah;let⟨n,A,B⟩:=(h.a4 T).ah;by grind
abbrev HX{u}(h:tk B J u):=(by let⟨c,C,H⟩:=h;exact Kl (u:=λn q=>∃p:B.n,p.1=q/\u n p) C<|f1 H<|λn w=>let⟨E,A,T⟩:=w;A.t<|Cl.2 (cI _ (λp P=>mf.2 ⟨(T p P).1,p,rfl,(T p P).2⟩) pr.injOn):∃ᶠ i in Ty J,∃p:B.n,p.val=i.2.2/\u i.2.1 p)
section
variable{n:N}{o:Ix}{r:F4}{c:O}{M E:b6 B.n}
def Bp(L)(J)(c):=c/2/(2*EZ L J J+1:O)
lemma By(L:O)(J:N)(h:0<c):0<Bp L J c:=by unfold Bp;bound
lemma ug (Z:B.RT) (r:F4) (N:0<n)(w:∀p∈E,p.1∈Bx o (J*n)) (e:c*(n:O)^2<=#E) (s:(#M:O)<=c/2*n^2):Bp L J c*n<=#((E\M).image<|vi B r):=by let U:(#E:O)<=#(E\M)+(#M:O):=xF card_le_card_sdiff_add_card;let H:=let E:=E\M;let w:∀p∈E,p.1∈Bx o (J*n):=zG;(by let H (l) (_:l∈E.image (vi B r)):#(E.filter λp=>vi B r p=l)<=(2*EZ L J J+1)*n:=Ln (CL<|λp P=>by let⟨a,b⟩:=mf.1 P;rw[mh,Mn];use w p a,r,b)<|IK (w:=⟨o,n,0⟩) Z l N J;exact_mod_cast card_le_mul_card_image E _ H:(#E:O)<=(2*EZ L J J+1:O)*n*#(E.image<|vi B r));unfold Bp;rw[Dd,Di zL];apply lr _ (zL:0<(n:O));linarith
def y(B:RD S)(o:Ix)(J n:N)(M:b6 B.n)(r:F4)(h:B.W->Prop):=((Vw.mk o n 0).y B J\M).filter λp=>h<|vi B r p
abbrev aW{h}{p}:=(by rw[y,mf,kg,Mn]:p∈y B o J n M r h↔(p.val∈Bx o (J*n)/\p∉M)/\h (vi B r p))
abbrev uh{T}{x:Pt}{R}{s}{h}(l:∀z,AJ (AK B T z) x<=18*R->z.1∈Bx o (J*n)) (S:∀z∈y B o J n M r h,Gt (AK B T) s (vi B r) z) (D:∀p∈E,AJ (AK B T p) x<=R/\h (vi B r p)):=(by
 constructor;·exact λp a=>⟨S p a,λz e k d=>by by_contra v;exact d<|aW.2 ⟨⟨l z k,v⟩,e.s▸(aW.1 a).2⟩⟩
 intro i I;obtain⟨p,H,rfl⟩:=mG.1 I;let⟨P,Q⟩:=kg.1 H;let⟨u,v⟩:=D _ P;exact⟨p,aW.2 ⟨⟨l p<|by linarith[nn (AK B T p) x],Q⟩,v⟩,rfl,u⟩:RY (AK B T) s (vi B r) (y B o J n M r h) M x R/\∀i∈(E\M).image<|vi B r,Ap (AK B T) (vi B r) (y B o J n M r h) x R i)
end
lemma Iy (h:B.RH G) (J:N){e:O}(E:0<e):∀ᶠ j in aT,∀{w:Τ->Prop},(∀ᶠ i in Ty J,w i)->∀ᶠ t:N in aT,∀ᶠ n:N in U,∃M:b6 B.n,(#M:O)<=e*(n:O)^2/\ ∀p:B.n,p.1∈Bx 0 (J*n)->p∉M->¬B.H G j p.1/\w (t,n,p.1):=by
  let H:oX (λj=>8*((J:O)+1)^2*dY j) aT<|𝓝 0:=xS<|dZ.const_mul<|8*((J:O)+1)^2;apply f2 h.sparse<|H.ev<|gx<|Hp E;intro j A b;let⟨c,C,R⟩:=A;intro w W;apply f1<|Et.1 W _<|Hp E;intro t T;apply f2 T<|(eU (λ_=>gA _) R.1 C (dP _) J).fm UL;intro n Q Y;let V:=(Bx 0<|J*n).filter λp=>¬w (t,n,p);let X:=(Bx 0<|J*n).filter<|B.H G j;let M:=(X∪V).subtype λq=>S.A<|S.V B.root q;use M,?_,λp hp m=>?_
  · let u:(#M:O)<=(#X:O)+(#V:O):=by exact_mod_cast zG
    rw[gs] at Y;grind[Y.trans<|mulR b.le<|sN _]
  ·let P:=λa=>m<|km.2 a;use zG,zG
section
variable{T:Frm}{x:Pt}{R:O}{n s:N}{M E:b6 B.n}{r:F4}{h:B.W->Prop}
def FJ(B:RD S)(o)(J)(T)(x:Pt)(n s)(R)(M E)(r)(h):=RY (AK B T) s (vi B r) (y B o J n M r h) M x R/\∀i∈(E\M).image<|vi B r,Ap (AK B T) (vi B r) (y B o J n M r h) x R i
abbrev Jj{j:N0}{b:O}(N:0<n)(U:∀y,AJ (T y) (T x)<=18*b->‖y‖<=3)(J:N0)(A:rD P.A<=J) (S:∀p:B.n,p.1∈Bx 0 (J*n)->p∉M->¬B.H G j p.1) (q:∀(p:B.n) r,¬B.H G j p.1->Aq T P (B.o p r)->Gt (AK B<|P.A.trans T) s (vi B r) p) (H:∀p∈E,AJ (T<|DC P n p.1) (T x)<=b/\h (vi B r p)) (u:∀i,h i->Aq T P i):=show FJ B 0 J (P.A.trans T) _ n s (n*b) M E r h by
 apply uh
 ·intro p k;rw[XS T P x N p,Mf] at k;exact bm (NM n A)
  <|Sk N<|U _<|LM k (zB:0<(n:O))
 ·exact λp a=>let⟨⟨E,m⟩,Q⟩:=aW.1 a;q p r (S p E m)<|u _ Q
 intro p a;rw[XS T P x N p];use mulL (H _ a).1 zF,(H _ a).2
lemma If{o:Ix}{g:B.W->Prop}{W:b6 B.n}{u:F4}{v:O}{a b:O}(Z:B.RT) (N:0<n) (t:EI (AK B T) v) (H:0<v) (A:∀p∈E,p.1∈Bx o (K*n)) (e:a*(n:O)^2<=#E) (c:0<a) (D:∀p∈W,p.1∈Bx o (K*n)) (w:b*(n:O)^2<=#W) (C:0<b) (d:(#M:O)<=a/2*n^2) (F:(#M:O)<=b/2*n^2) (m:(#M:O)<=Bp L K a*Bp L K b/(4*v)*n^2) (l:FJ B o J T x n s R M E r h) (f:FJ B o J (Ac T) x.swap n s R M W u g):∃p∈y B o J n M r h,∃q∈y B o J n M u g,AJ (AK B T p) x<=18*R/\AJ (AK B T q) (AK B T p)<=16*(s+1:O):=by
  let P:=ug Z r N A e d;let Q:=ug Z u N D w F;let j:=By L K c;let k:=By L K C;let V:2*v*(#M:O)<Bp L K a*n*(Bp L K b*n):=by let z:=mulL m (zL:(0:O)<=4*v);rw[<-mA,dc _ (zL:4*v≠0)] at z;exact xO z<|show 0<Bp L K a*Bp L K b*(n:O)^2 by positivity
  let⟨_,_,_,_,p,A,q,D,_,_,U,Y⟩:=GA H.le t l.1 f.1 _ _ l.2 (λi a=>let⟨p,G,A,S⟩:=f.2 i a;⟨p,G,A,(Gu _ p x).ge.trans S⟩)
   <|V.te<|MM P Q zL zL;refine⟨p,A,q,D,?_,by rwa[QF.Fs]⟩;unfold BX at U;linarith[nn (AK B T p)<|AK B T q,nn (AK B T q) x]
def FM(P:B.Ph D)(i:Τ):=DC P i.2.1 i.2.2
end
def wu(P:B.Ph D)(J)(T)(x)(r)(h:N->B.W->Prop):=(∀n i,h n i->Aq T P i)/\∀b:O,0<b->tk B (J+1) λn p=>AJ (T<|DC P n p.1) (T x)<=b/\h n (vi B r p)
lemma jT(Z:B.RT)(H:B.RH G)(A:rD P.A<=J){T:Frm}{x:Pt}{r u:F4}{h g:N0->B.W->Prop} (X:‖x‖<3)(I:wu P J T x r h)(Y:wu P J (Ac T) x u g) {V:cN Pt}(v:V∈𝓝 x):∃ᶠ i in Ty J,FM P i∈V/\(∃p:B.n,p.1∈Bx i.2.2 i.1/\h i.2.1 (vi B r p))/\∃q:B.n,q.1∈Bx i.2.2 i.1/\g i.2.1 (vi B u q):=by
 let⟨b,hb,ab⟩:∃b:R0,0<b/\∀y,AJ (T y) (T x)<=18*b->y∈V/\‖y‖<=3:=(by let⟨d,D,W⟩:=nt.1
  <|(show oX T.symm (𝓝<|T x)<|𝓝 x by simpa using T.symm.continuous.aj<|T x).ev<|o9 v<|i5.aJ.ev<|gx X;refine⟨d/19,zL,λy A=>?_⟩;let F:=W (by rw[de];linarith[(xM (T y)<|T x).1]);rw[T.symm_apply_apply] at F;exact⟨F.1,F.2.le⟩);let⟨c,C,E⟩:=I.2 _ hb;let⟨d,D,W⟩:=Y.2 _ hb;let⟨L',hl,hp⟩:=JW B<|P.A.trans T;let e:=min (c/2)<|min (d/2)<|Bp L (J+1) c*Bp L (J+1) d/(4*L');let⟨m,Q⟩:=Gj P Z G T;let⟨k,U⟩:=Gj P Z G<|Ac T;let⟨j,K,R,S⟩:=((Iy H J<|show 0<e by have:=By L (J+1) C;have:=By L (J+1) D;bound).a4<|Q.a4 U).ah;let s:=uP (uP m<|G.s j)<|uP k<|G.s j;let⟨N,O⟩:=CX (P.A.trans T) 16;intro F;let⟨t,tm,MS⟩:=((EG<|N*(s+1)).a4<|K F).ah;let⟨n,⟨E',F',B'⟩,⟨W',U',D'⟩,⟨M,ma,M'⟩,n'⟩:=(E.a4<|W.a4
 <|MS.a4<|(eG 0).fm UL).ah;let l:=λp a b=>(M' p a b).1;let f (y):AJ ((Ac T) y) ((Ac T) x)=AJ (T y) (T x):=Ad _ _;let B₂:=Jj n' (λy z=>(ab y<|(f y).ge.t z).2) J A l (S s<|lX _ _) (λp a=>(D' p a).2)<|Y.1 n;let ms (a)(k:e<=a):=ma.t<|mulR k<|sN _;let⟨p,hp',q,hq',w,dist'⟩:=If Z n' hp hl (λp a=>(B' p a).1) F' C (λp a=>(D' p a).1) U' D (ms _<|mL _ _) (ms _<|(mH _ _).t<|mL _ _) (ms _<|(mH _ _).t<|mH _ _) (Jj n' (λy z=>(ab y z).2) J A l (R s<|Lx _ _) (λp a=>(B' p a).2)<|I.1 n) B₂;let⟨⟨P₁,P₂⟩,P₃⟩:=aW.1 hp';rw[XS T P x n' p,Mf] at w;refine(M' p P₁ P₂).2 ⟨(ab _<|LM w (zL:0<(n:R0))).1,⟨p,?_,P₃⟩,q,bm tm<|O ?_,(aW.1 hq').2⟩;·simp[BL]
 ·push_cast;exact dist'
abbrev BV(J)(P:B.Ph D)(x:Pt):=Bq (Ty J) (FM P) x
lemma IE{u:N0->N0}(s:Sv P G U<|bV u)(J:N0)(x:Pt){e:O}(h:0<e):∀ᶠ i in BV J P x,∀p:B.n,p.1∈Bx i.2.2 i.1->u4 ((bV u i.2.1).s P p) x<e/\u4 (DC P i.2.1 p.1) x<e:=by let E:0<e/3:=zL;let w:∀ᶠ i in Ty J,‖P.A.toContinuousLinearMap‖*i.1/i.2.1<e/3/\i.1<=i.2.1:=Et.2 λb C=>.of_forall λt=>(let Q:oX (λn:N0=>‖P.A.toContinuousLinearMap‖*(t:O)/n) U<|𝓝 0:=(NL.aB _).aU UL;f3 (Q.ev<|gx E) ((EG t).fm UL) ((eG 0).fm UL) λn A B N=>by simp only[A,B,and_self,not_true_eq_false,filter_false,kH,cz];positivity);refine f2 ((tendsto_iff_comap.mpr inf_le_right).eventually<|Metric.ball_mem_nhds _ E) (((yP J).and<|w.and<|(tG J).eventually<|s.c (J+1) E).filter_mono inf_le_left) λi a b=>?_;intro p v;let⟨q,⟨t,n⟩,m⟩:=b;let H:=(nK P i.2.1 v).tl t;let V:=m p (show p∈(bV u i.2.1).y B (J+1) by rw[Mn];exact da (J:=J) (N:=J+1) LR n q v);let X:=(Dt (DC P i.2.1 p.1) (FM P i) x).tl<|i6 H a;grind[(Dt _ (DC P i.2.1 p.val) _).trans_lt<|(add_lt_add_of_le_of_lt V X).trans_eq zQ]
abbrev Dj(H:P.Gen v){l}(L){e}(E):=(by
 obtain⟨c,u,W⟩:=H.e _ (Bm (P.f v l) e) (cb ..);apply f1<|Ig (J:=J) u<|W (λ_=>Lx _ _) l rfl L<|bz _ E;intro i a;let⟨p,h,t⟩:=a;split at t;next v=>use p,h,v,bU.1 t
 bound:∀ᶠ i in Ty J,∃p:B.n,p.val∈Bx i.2.2 i.1/\B.lV D (vi B (B.rol l) p)/\dist (P.f v<|vi B (B.rol l) p) (P.f v l)<e)
def Cf(J)(P:B.Ph D)(v:B.d d)(x)(u:Τ->QF.c d)(f:N->B.W->O):=∀e:O,0<e->∀ᶠ i in BV J P x,∀p:B.n,p.1∈Bx i.2.2 i.1->∀r,B.lV D (vi B r p)->|f i.2.1 (vi B r p)-Aj (v<|vi B r p) (u i)|<e
def AW(ρ)(Q:N->Lv B D->b4 O)(x)(n)(l):=if h:B.lV D l then sG ρ (Q n ⟨l,h⟩) x else 0
lemma Pc{h:N->N}{u:Τ->QF.c d}{A:Ct P G}{Q:N->Lv B D->b4 O}(s:Sv P G U<|bV h)(x:Pt) (b:∀ᶠ n in U,∀l,TV.BD 1<|Q n l) (w:∀e:O,0<e->∀ᶠ i in Ty J,A.Nk h Q v 1 i (u i) e):Cf J P v x u<|AW A.ρ Q x:=by intro e E;let V:0<e/3:=zB;let⟨y,Y,W⟩:=gC A.ρ V;filter_upwards[IE s J x Y,((w _ V).a4<|(tG J).ev b).fm i0] with i R C;intro p a r H;let⟨F,L⟩:=C;let q:=F p (xJ a) r H;rw[A.Fb H] at q;rw[AW,Dp H];apply LL (aL ..);apply(Aa (W _ (L ⟨_,H⟩) x _<|(i7 _ _).b3 (R p a).1.le) q).tl;linarith
section
variable{R:cN<|QF.c d}{u:Τ->QF.c d}{f:N->B.W->O}{x:Pt}{l:B.W}{T:Frm}{e:O}{ν:N->N}
lemma vI(V:cJ R)(g:P.Ge)(G:P.Gen v)(E:0<e)(l:B.W)(j:B.lV D l)(w:T (P.t l)=(1,0)):∀ᶠ i in Ty J,∃p:B.n,p.1∈Bx i.2.2 i.1/\let k:=vi B (B.rol l) p
   B.lV D k/\Aq T P k/\∀a∈R,|Aj (v k) a-Aj (v l) a|<e:=by
 let S:cN<|CW d×QF.c d:={y| |Aj y.1.1 y.2-Aj (v l) y.2|<e};let O:fM S:=fL (by unfold Aj;fun_prop) Cc;obtain⟨a,b,A,_,u,U,m⟩:=generalized_tube_lemma isCompact_singleton V O (by rintro⟨z,a⟩⟨(rfl:z=P.f v l),_⟩;change|Aj (v l) a-Aj (v l) a|<e;simpa);let t (z:CW d):=T (z.2.2,z.2.1*z.2.2);let W:b8 t:=by fun_prop
 let Q:u4 (t<|P.f v l) (1,0)<1/32:=by rw[show t (P.f v l)=T (P.t l) by rw[g.m];rfl,w,f6];norm_num
 let⟨δ,C,K⟩:=nt.1<|((W.dist Cc).aJ.ev<|gx Q).a4<|A.aS<|u rfl;exact f1 (Dj (J:=J) G j C) λi p=>let⟨p,h,b,w⟩:=p;let⟨r,s⟩:=K w;⟨p,h,b,by rw[Aq,g.m,<-de];exact lF r,λa A=>m (a:=(P.f v _,a)) ⟨s,U A⟩⟩
lemma We(V:cJ R)(j:∀i,u i∈R)(s:Sv P G U<|bV ν)(g:P.Gen v)(p:Cf J P v x u f) (L:B.lV D l)(w:T (P.t l)=(1,0)) {a}(c:a∈uD (Ty J) (FM P) u x)(E:0<e):∃h:N0->B.W->Prop,wu P J T x (B.rol l) h/\∀ᶠ i in BV J P x,(∃z:B.n,z.1∈Bx i.2.2 i.1/\h i.2.1 (vi B (B.rol l) z))->|Aj (v l) (u i)-Aj (v l) a|<e:=by
 have Q:0<e/6:=zL;let h (n:N0)(k:B.W):=B.lV D k/\Aq T P k/\(∀y∈R,|Aj (v k) y-Aj (v l) y|<e/6)/\|f n k-Aj (v l) a|<e/2;use! h,λ_ _ W=>W.2.1,λb hb=>Iz ?_,?_
 ·obtain⟨δ,C,D⟩:=nt.1<|((show b8<|λz=>AJ (T z)<|T x by unfold AJ;fun_prop).aj x).ev<|gx (by simpa[AJ]);have N:∃ᶠ i in BV J P x,|Aj (v l) (u i)-Aj (v l) a|<e/6:=by
   exact i8.1 c _
   <|(Cw<|v l).aJ.ev (ny _ Q)|>.mono λy h=>(Dq _ _).s▸h
  apply((N.a5<|(IE s J x C).a4<|(p _ Q).a4<|(vI V s.e g Q l L w).fm i0).filter_mono i0).mono;rintro i⟨q,m,r,z,t,y,K,n⟩;use z,t,(D (m z t).2).le,y,K,n;exact(aL _ _ _).tl<|(i6 (r z t (B.rol l) y)
  <|(aL _ _ _).tl<|i6 (n (u i)<|j i) q).b1 zQ
 apply f1<|p _ Q;intro i R;rintro⟨z,t,y,_,n,m⟩;let H:=R z t (B.rol l) y;let F:=n (u i)<|j i;rw[aC] at H F;exact(aL _ _ _).tl<|(i6 F<|(aL _ _ _).tl<|i6 H m).trans zb
lemma xg(V:cJ R)(j:∀i,u i∈R)(s:Sv P G U<|bV ν)(g:P.Gen v)(p:Cf J P v x u f) (Z:B.RT)(H:B.RH G)(A:rD P.A<=J) (X:‖x‖<3){k}(L:B.lV D l)(K:B.lV D k)(t:B.SP l≠B.SP k):Mix (uD (Ty J) (FM P) u x) (Aj<|v l)<|Aj<|v k:=λa c b d=>let⟨T,F,G⟩:=Fc s.e t;Ue V (.of_forall j) (Cw _) (Cw _)<|λW w e C=>let⟨h,Q,q⟩:=We V j s g p L F c C;let⟨z,R,r⟩:=We V j s g p K (show Ac T (P.t k)=(1,0) by change(T _).swap=_;rw[G];rfl) d C;let y:=(BG).2<|λ_ u=>jT Z H A X Q R u;BG.1 ((y.a5<|q.a4 r).mono λ_ i=>⟨i.2.1 i.1.1,i.2.2 i.1.2⟩) W w
end
lemma JE{x:Pt}(P:B.Ph D) (A:rD P.A<=J)(X:‖x‖<3):iQ x (Ty J)<|FM P:=by
  apply i8.2;intro V h;let y:=P.A.symm x;let E:∀ᶠ z in 𝓝 y,P.A z∈V/\‖P.A z‖<3:=(P.A.continuous.aj y).ev (by rw[show P.A y=x from P.A.apply_symm_apply x];exact o9 h<|i5.aJ.ev<|gx X);let⟨e,w,F⟩:=nt.1 E;let c:=e/2;let C:=Hp w;let H:=((NL (R:=O)).ev<|eG<|3/c).fm UL;apply Kl (u:=λn p=>DC P n p∈V)<|gM C;apply f2 H<|(eG 0).fm UL;intro n W N;let k:=⌊c*n⌋₊;let q:=Oc<|(n:O)•y;let iZ:=(div_lt_iff₀' C).1 W;let nk:(k:O)<=c*n:=N0.floor_le zL;let v:c^2*(n:O)^2<=(#(Bx q k):O):=by rw[Cx,<-mw];push_cast;apply Pw zL;linarith[show c*n<k+1 from N0.lt_floor_add_one<|c*n]
  apply v.t;refine Cl.2<|CL ?_;intro p h;let B:u4 (iR p) (iR q)<=k:=by rw[de,<-iS];exact il.2 h
  let H:u4 (iR q) ((n:O)•y)<=2:=by rw[de];exact (nR _).t<|JI _
  let M:u4 ((n:O)⁻¹•iR p) y<e:=by let Q:=(Dt _ _ _).t<|Aa B H;rw[de] at Q⊢;rw[<-iV (zL:(n:O)≠0) y,<-Ss,nr,O.bd,ao (zL:0<(n:O)⁻¹),<-eC,DI zL];unfold c at*;linarith
  let U:DC P n p∈V/\‖DC P n p‖<3:=by simpa only[DC,Ph.o,bZ,Mp] using F M
  exact mf.2 ⟨bm (NM n A)
   <|Sk (P:=P) N U.2.le,U.1⟩
lemma Dk(A:Ct P G){x:Pt}(X:x∈Mm.c A.ρ):‖x‖<3:=by let h:=nq x;change 0<A.ρ^2-x.1^2-x.2^2 at X;unfold Bz at h;nlinarith[A.uR]
abbrev GY(r):=by
 have h:Convex O<|Mm.c r:=by
  rintro⟨a,b⟩ A⟨c,d⟩ B u v U V W;change 0<r^2-a^2-b^2 at A;change 0<r^2-c^2-d^2 at B;change 0<r^2-(u*a+v*c)^2-(u*b+v*d)^2;have I:r^2-(u*a+v*c)^2-(u*b+v*d)^2=u*(r^2-a^2-b^2)+v*(r^2-c^2-d^2)+u*v*((a-c)^2+(b-d)^2):=zG;rw[I];exact e9 (by
   rcases U.eq_or_lt with X|X;·subst u;simp_all
   positivity) zL
 exact h.isPreconnected
lemma Hj(P:B.Ph D)(Z:B.RT)(H:B.SN D v)(R:B.G D v):Atlas (VC D v) (SP B D)<|λi j=>B.SP i.1≠B.SP j.1:=by
 refine⟨λa h=>H a<|λi hi=>h ⟨i,hi⟩,?_⟩;intro l;let⟨p,Q,A⟩:=Z.K P.y l.2;let m:=B.SP∘B.o p;let F (i):=v<|B.o p i;let r:=B.rol l.1;let E:vR P ⟨p,Q⟩ r=l:=pa A;let I:Ij m:=λi j e=>by by_contra q;exact(SZ.1<|f0.1<|(S.pH 0).p.te<|P.w.t p p q) e
 let⟨s,t,W,Y,U⟩:=(show∀i:F4,∃j k,i≠j/\i≠k/\j≠k by decide) r;let b:=(m t-m r)/(m s-m r);let D:=SZ.2<|I.ne W.symm;let N:=i9 (SZ.2<|I.ne Y.symm) D;let M:(1-b)*m r+b*m s=m t:=by unfold b;field_simp;ring
 rw[<-E];refine⟨vR P ⟨p,Q⟩ s,vR P ⟨p,Q⟩ t,1-b,b,I.ne W,I.ne Y,SZ.2 λw=>I.ne U<|by have:=(eq_div_iff D).1 w;linarith,N,ub ..,M,I.ne W,λy=>?_⟩;change Aj (F t) y=(1-b)*Aj (F r) y+b*Aj (F s) y;unfold Aj;rw[Mu,Mu,<-Sa];apply Sc rfl;intro j _;let f (i):F i j=F 0 j+(m i-m 0)/(m 1-m 0)*(F 1 j-F 0 j):=dj (R p Q j) (I.ne<|by decide) i;rw[f t,f r,f s,<-M];ring
lemma uq(A:Ct P G)(Z:B.RT)(S:B.RH G)(H:B.SN D v)(R:B.G D v)(V:P.Gen v) {n:N->N}(s:Sv P G U<|bV n)(h:rD P.A<=J) {u:Τ->QF.c d}{C:O}(c:0<C)(b:∀i j,|u i j|<=C) (F:∀x∈Mm.c A.ρ,∃f,Cf J P v x u f):∃Y:Pt->QF.c d,iB Y (Mm.c A.ρ)/\∀x∈Mm.c A.ρ,oX u (BV J P x)<|𝓝<|Y x:=by
 let K:=cB (0:QF.c d) C;let Q:∀i,u i∈K:=λi=>mB.2 (by simp_all[dz,Pn c.le]);let I:cJ K:=iC ..;apply(Hj P Z H R).g I (.of_forall Q)
  (by grind[JE,Dk]);exact λx X i j k=>let⟨f,g⟩:=F _ X;xg I Q s V g Z S h (Dk A X) i.2 j.2 k
section
variable{X:Type*}
def e(E:N->b6 X):cC<|N×X:=RB U E Prod.mk (λi=>i)<|f1 ((eG 0).fm UL) λn h=>zL
section
variable{E:N->b6 X}{p:N×X->Prop}
lemma s:(∀ᶠ i in e E,p i)↔∀c:O,0<c->∀ᶠ n:N in U,(#((E n).filter λl=>¬p (n,l)):O)<c*n:=Iff.rfl
lemma CK:(∃ᶠ i in e E,p i)↔∃c:O,0<c/\∀ᶠ n:N in U,∃V:b6 X,c*n<=(#V:O)/\∀l∈V,l∈E n/\p (n,l):=by
 change (¬∀ᶠ i in e E,¬p i)↔_;rw[s];push d2;constructor;·rintro⟨c,C,H⟩;use c,C,H.m λ_ V=>⟨_,V,λ_ h=>mf.1 h⟩
 rintro⟨c,C,H⟩;use c,C,H.m λ_ W=>let⟨_,h,j⟩:=W;h.t<|Cl.2<|CL λl a=>zG
lemma FB(h:∀ᶠ n in U,∀l∈E n,p (n,l)):∀ᶠ i in e E,p i:=by rw[s];intro c C;apply f2 h<|(eG 0).fm UL;intro n H N;rw[filter_eq_empty_iff.2<|λl a k=>k<|H l a,kH,cz];positivity
variable{ν:N->N}
abbrev t(B)(G:SH D.t)(K)(ν):=λn=>(bV ν n).m G B K
abbrev LN(B)(G:SH D.t)(K)(ν):=e<|t B G K ν
def FK(P:B.Ph D)(v:B.d d)(ν:N->N)(i:N×Lv B D):CW d:=(v i.2.1,B.SP i.2.1,(bV ν i.1).c P i.2.1)
def line(m)(x:Pt):=x.2-m*x.1
end
variable{ν:N->N}{u:N×Lv B D->Prop}{x:Pt}
end
section
variable{ν:N->N}
section
variable{u:N×Lv B D->Prop}{x:Pt}
lemma uy(s:Sv P G U<|bV ν)(Z:B.RT)(A:J+1<=K)(j:rD P.A<=J)(g:P.Gen v)(X:‖x‖<3) {l:B.W}(w:B.lV D l):iQ (v l,B.SP l,line (B.SP l) x) (LN B G K ν)<|FK P v ν:=by
 refine i8.2 λU h=>(by
  obtain⟨c,C,H⟩:=Iz (u:=λn p=>∃a:B.lV D<|vi B (B.rol l) p,(λa_1=>FK P v ν a_1∈U) (n,⟨_,a⟩))<|?_;refine CK.2 ⟨_,By L (J+1) C,?_⟩;filter_upwards[H,(s.bL K).ev<|gx<|Hp C,(eG 0).fm UL] with n q m N;obtain⟨E,e,W⟩:=q;let M:=ba (bV ν n) G B K;let V:=(t B G K ν n).filter<|λl=>(λa_1=>FK P v ν a_1∈U) (n,l);refine⟨V,?_,λl a=>mf.1 a⟩;change (#M:O)/(n:O)^2<c/2 at m;let b:=ug (M:=M) Z (B.rol l) N (λp a=>(W p a).1) e ((DI zL).1 m).le;apply b.t;apply Cl.2;apply Ln _<|kq (s:=V) (f:=po);apply CL;intro l L;obtain⟨p,v,rfl⟩:=mG.1 L;obtain⟨P,Q⟩:=kg.1 v;obtain⟨U,H,w⟩:=W p P;have I:p∈(bV ν n).y B K:=by rw[Mn];simp only[bV];exact bm (NM _ A) U
  exact mG.2 ⟨⟨_,H⟩,mf.2 ⟨ME.2<|MA.2 ⟨H,(p,B.rol l),rfl,I,λa=>Q<|mD.2 ⟨I,a⟩⟩,w⟩,rfl⟩);let f (z:CW d×Pt):=(z.1.1,z.1.2.1,line z.1.2.1 z.2);let⟨e,E,Q⟩:=nt.1<|((show b8 f by unfold f line;fun_prop).aj (P.f v l,x)).ev<|show∀ᶠ y in 𝓝<|f (P.f v l,x),y∈U from h;apply(((BG.2 λV H=>(i8.1 (JE P j X) V H).mono λ_ d=>⟨d,d3⟩).a5<|(IE s J x E).a4<|(Dj g w E).fm i0).filter_mono i0).mono;intro i⟨_,M,p,Y,H,F⟩;use p,Y,H;let k:=vi B (B.rol l) p;let y:=(bV ν i.2.1).s P p;let R:=Q (y:=(P.f v k,y)) (by rw[l3];exact iu F (M _ Y).1);change(v k,B.SP k,line (B.SP k) y)∈U at R;rw[show line (B.SP k) y=(bV ν i.2.1).c P k by unfold line y k vi;rw[Vw.T _ P<|B.iA p<|B.rol l];ring] at R;exact R
variable{b:CW d}
lemma JH (s:Sv P G U<|bV ν) (Z:B.RT) (A:rD P.A<=J)(X:‖x‖<2) (M:b.2.1*x.1+b.2.2=x.2) (H:∃ᶠ i in Bq (LN B G K ν) (FK P v ν) b,u i):∃ᶠ i in BV J P x,∃p:B.n,p.1=i.2.2/\∃l:Lv B D,B.x l.1 p/\u (i.2.1,l):=by
  refine BG.2 λW w=>?_;let⟨e,E,D'⟩:=nB.1<|o9 w<|i5.aJ.ev<|gx<|X.trans (by norm_num:(2:O)<3);let k (z:CW d×O):Pt:=(z.2,z.1.2.1*z.2+z.1.2.2);let C:b8 k:=by unfold k;fun_prop
  let B':k (b,x.1)=x:=k7 rfl M;let⟨δ,C',F⟩:=nt.1<|(C.aj (b,x.1)).ev (show∀ᶠ y in 𝓝<|k (b,x.1),u4 y x<e/2/\‖y‖<2 by
      rw[B'];exact o9 (ny _<|Hp E)
       <|i5.aJ.ev<|gx X);let⟨a,ha,U⟩:=CK.1<|BG.1 H _<|ny _ C';let⟨c,hc,Q⟩:=s.el Z K;let t:=min 1<|δ/2;let T:0<t:=zG;let Y:|x.1|<=5:=by exact (Lx _ _).t<|X.le.t zW
  let p n (z:B.n):=FM P (0,n,z.1)∈W/\∃l:Lv B D,B.x l.1 z/\u (n,l);let K':tk B J p:=by
    refine⟨a*(c*t)/4,zL,?_⟩;filter_upwards[U,Q t T<|mL _ _,s.A 4 (e/2)<|Hp E,s.q] with n I q f N;let⟨I,m,L⟩:=I;let q' (l) (i:l∈I):=q l.1 (ME.1 (L l i).1) x.1 Y;choose! V card goo using q';refine⟨I.biUnion V,?_,?_⟩
    ·let h:=(let a':=c*t*↑(bV ν n).R;let g:∀l∈I,∀p∈V l,B.x l.1 p:=λl i z a=>(goo l i z a).2.1;show (#I:O)*a'<=(#(I.biUnion V):O)*4 by
     let f (z:(l:Lv B D)×B.n):=(z.2,B.rol z.1.1);let A:#(I.sigma V)<=#(I.biUnion V×ˢ (jS:b6 F4)):=by
       refine cI f ?_ ?_
       ·intro⟨l,p⟩ P;exact mm.2 ⟨j9.2 ⟨l,kK.1 P⟩,j1 _⟩
       intro⟨l,p⟩ a⟨k,q⟩ e w;change (p,B.rol l.1)=(q,B.rol k.1) at w;let⟨rfl,H⟩:=uQ w;let⟨j,J⟩:=kK.1 a;let⟨i,Y⟩:=kK.1 e;let U:=B.ir<|g l j p J;rw[H,B.ir<|g k i p Y] at U;rw[pa U]
     rw[kJ,Cr,jZ,cf] at A;calc _=∑_∈I,a':=zF
       _<=∑l∈I,(#(V l):O):=su card
       _<=_:=by exact_mod_cast A);change (#I:O)*(c*t*n)<=_ at h;rw[Dd,Di (zW:(0:O)<4)];nlinarith only[h,mulR m (zL:0<=c*t*n)]
    intro z Z;let⟨l,i,j⟩:=j9.1 Z;let⟨_,h,hx⟩:=goo l i z j;let y:=(bV ν n).s P z;let S:=F (y:=(FK P v ν (n,l),y.1)) (by rw[l3,Dq];exact iu (L l i).2.1<|hx.tl<|(mH _ _).tl<|Hl C');let L':k (FK P v ν (n,l),y.1)=y:=k7 rfl ((bV ν n).T P h).s;rw[L'] at S;let r:l1 y<=(4:N0):=(HR _).t (by push_cast;linarith[S.2]);have g:u4 (DC P n z.1) y<=e/2:=by rw[i7,de];exact(nR _).t<|f.m z (.inr r)
    let P:=D'<|nj.2<|(Dt _ y _).tl<|(add_lt_add_of_le_of_lt g S.1).b1<|ja _;exact⟨bm (NM _ A)<|Sk N P.2.le,P.1,l,h,(L l i).2.2⟩
  apply (HX K').mono;rintro⟨t,n,q⟩ ⟨z,rfl,h,i⟩;exact⟨h,z,rfl,i⟩
end
section
variable{b:CW d}{Q:N->Lv B D->b4 O}{x:Pt}{u:Τ->QF.c d}{y:QF.c d}{f:N->B.W->O}
abbrev kn(P:B.Ph D)(G)(K)(ν)(v)(b:CW d):=Bq (LN B G K ν) (FK P v ν) b
def Law(A:Ct P G)(ν)(v)(Q:N->Lv B D->b4 O)(Y:Pt->QF.c d):=∀b:CW d,∀x∈Mm.c A.ρ,b.2.1*x.1+b.2.2=x.2->oX (λi:N×Lv B D=>(Q i.1 i.2).eval x.1) (kn P G A.K ν v b)
   (𝓝<|Aj b.1<|Y x)
lemma Rt(A:Ct P G)(h:rD P.A<=J)(s:Sv P G U<|bV ν)(Z:B.RT) (H:∀x∈Mm.c A.ρ,Cf J P v x u<|AW A.ρ Q x) {F:Pt->QF.c d}(L:iB F<|Mm.c A.ρ) (l:∀x∈Mm.c A.ρ,oX u (BV J P x)<|𝓝<|F x):∃Y,iB Y (Mm.c A.ρ)/\Law A ν v Q Y:=by
 let W (x):=O.sqrt<|Mm.wG A.ρ x;let p (x)(X:x∈Mm.c A.ρ):W x≠0:=(O.sqrt_pos.2 (lO X (lX ..))).bW;refine⟨λx=>(W x)⁻¹•F x,(((Mm.m _).sqrt).continuousOn.inv₀ p).smul L,?_⟩;intro b x X e;let E:oX (λi:N×Lv B D=>(AW A.ρ Q x) i.1 i.2.1) (kn P G A.K ν v b)<|𝓝<|Aj b.1<|F x:=(by
  let a:=F x;let j:=h;let m:‖x‖<2:=(by let h:=nq x;change 0<A.ρ^2-x.1^2-x.2^2 at X;unfold Bz at h;nlinarith[A.uR]);let n:=e;let o:=l x X;apply nm.2;intro e E;let t (r:CW d×QF.c d):=Aj r.1.1 r.2;let C:b8 t:=by unfold t Aj;fun_prop
  let⟨δ,c,W⟩:=nt.1<|(C.aj (b,a)).ev<|ny _<|Hp E;by_contra q;have h:∃ᶠ i in kn P G A.K ν v b,¬u4 ((AW A.ρ Q x) i.1 i.2.1) (Aj b.1 a)<e:=λr=>q<|xJ r;let U:=h.a5<|(o7.2 i1).ev<|ny _ c;let⟨i,⟨p,L,l,D,w,V⟩,F,k⟩:=((JH s Z j m n U).a5
  <|((H x X) _<|Hp E).a4<|o.ev<|ny _ c).exists;let g:=F p (by rw[L];simp[BL])<|B.rol l.1;rw[vi,B.ir D] at g;let r:=W (y:=(FK P v ν (i.2.1,l),u i)) (by rw[l3];exact iu V k);exact w ((Dt ..).tl
  <|(i6 (show u4 _ _<e/2 by rw[Dq];exact g l.2) r).b1<|ja _));rw[show Aj b.1 ((W x)⁻¹•F x)=(W x)⁻¹*Aj b.1 (F x) by unfold Aj;rw[Mu];apply Sc rfl;intro i _;rw[qw,sQ];ring];apply(E.cm _).congr;intro i;rw[AW,Dp _,sG];exact inv_mul_cancel_left₀ (p x X) _
end
open Polynomial
lemma Ft{T:Type*}{f:T->O}{a:T->O}{p:ι->O[X]}[F.NeBot]{k:N}(H:∀ᶠ i in F,(p i).natDegree<=k) (L:∀t,oX (λi=>(p i).eval<|a t) F<|𝓝<|f t):∃q:O[X],q.natDegree<=k/\∀t,q.eval (a t)=f t:=by
 let A:=mE λt:T=>(leval<|a t).comp (degreeLT O<|k+1).subtype;let C:=(mj A).a7;let y:=C.mem_of_tendsto (g2.2 L)<|H.m λi h=>let b:=qe.2<|qc.tl (by exact_mod_cast zG);⟨⟨p i,b⟩,rfl⟩;let⟨q,w⟩:=y;refine⟨q.1,?_,CF w⟩;by_cases e:q.1=0;·simp[e]
 exact nL<|(qb e).2<|qe.1 q.2
end
section
open Polynomial
variable{A:Ct P G}{ν:N->N}{u:Pt->QF.c d}{Q:N->Lv B D->O[X]}{k:N}{m:O}{y:QF.c d}
def OnLines(A:Ct P G)(k)(u:Pt->QF.c d)(y)(m):=∀x∈Mm.c A.ρ,∃q:O[X],q.natDegree<=k/\∀z∈Mm.c A.ρ,line m z=line m x->q.eval z.1=Aj y (u z)
lemma Law.s(H:Law A ν v Q u)(s:Sv P G U<|bV ν)(Z:B.RT)(h:J+1<=A.K)(j:rD P.A<=J)(g:P.Gen v) (K:∀ᶠ n in U,∀l,(Q n l).natDegree<=k)(l:Lv B D):OnLines A k u (VC D v l)<|SP B D l:=by
 intro x X;let b:=(v l.1,B.SP l.1,line (B.SP l.1) x);let N:(kn P G A.K ν v b).NeBot:=Eo<|uy s Z h j g (Dk A X) l.2;let T:={z:Pt//z∈Mm.c A.ρ/\line (B.SP l.1) z=line (B.SP l.1) x};let L (z:T):=H b z.1 z.2.1 (by change B.SP l.1*z.1.1+line (B.SP l.1) x=z.1.2;let w:=z.2.2;unfold line at w⊢;linarith);let⟨q,V,p⟩:=Ft (a:=λz:T=>z.1.1) (F:=kn P G A.K ν v b) ((FB<|K.m λ_ t l _=>t l).fm i0) L;use q,V,λz Y e=>p ⟨z,Y,e⟩
lemma OnLines.t(H:OnLines A k u y m):EK (Mm.c A.ρ) (k+1) y m u:=by
 intro s c z X;let v:Pt:=s•(1,m);let⟨p,B,L⟩:=H z X;refine⟨C c*p.comp (C z.1+C v.1*Polynomial.X),?_,λt T=>?_⟩
 ·apply pG.tl;rw[natDegree_C,za];refine qa.tl<|(ml _
  <|by compute_degree!).tl<|by simpa
 let l:line m (z+t•v)=line m z:=by change z.2+t*(s*m)-m*(z.1+t*(s*1))=z.2-m*z.1;ring
 rw[j,<-L _ T l,p7,p8,eval_comp,eval_add,p8,p7,p8,eval_X,Mc v.1];rfl
end
variable{A:Ct P G}{ν:N->N}{u:Pt->QF.c d}{Q:N->Lv B D->b4 O}{k:N}{m:O}{y:QF.c d}{W:b9 d->Bi}
def Dx(ρ m h):={t:O|(t,m*t+h)∈Mm.c ρ}
lemma Dz(r m h):fM<|Dx r m h:=(Mm.v _).preimage zg
lemma FE(E:∀x∈Mm.c A.ρ,∀j,u x j=V x (W j))(h t:O)(H:t∈Dx A.ρ m h):(Mm.line m h<|Mm.S y W).eval t=Aj y (u (t,m*t+h)):=by rw[Mm.K,Mm.q,Aj];refine Sc rfl λj _=>?_;rw[E _ H j,V,r6];rfl
abbrev Fn{p q:b4 O}{s}(o:fM s)(h:s.Nonempty)(e:∀t∈s,p.eval t=q.eval t):=(by let⟨x,X⟩:=h;let⟨d,D,W⟩:=nB.1<|o.mem_nhds X;rw[O.ball_eq_Ioo] at W;exact p.eq_of_infinite_eval_eq q<|(qO zb).mono λ_ w=>e _<|W w:p=q)
abbrev OnLines.s(H:OnLines A k u y m)(E):=(by refine PQ (p:=0)<|((Mm.v _).aS<|by have:=A.Vk;simpa[Mm.c] using gM this).m ?_;intro x X;let⟨q,h,f⟩:=H x X;let t (r:O):=(r,m*r+line m x);let L:t x.1=x:=k7 rfl (by change m*x.1+(x.2-m*x.1)=x.2;ring);let p:=Mm.S y W;let U:Mm.line m (line m x) p=q:=Fn (Dz _ _ _) ⟨x.1,show t x.1∈Mm.c A.ρ by rwa[L]⟩<|λz Z=>(FE E _ z Z).t (f (t z) Z<|by unfold t line;simp).s;let b:=qf<|nS h;rw[<-U,Mm.QM] at b;let z:=Mm.K m (line m x) ((Mm.M m)^[k+1] p) x.1;change _=Mm.va _ (t x.1) at z;rw[L,b,pM] at z;rw[fA,V,r6];exact z.s:(Mm.M m)^[k+1] (Mm.S y W)=0)
abbrev Law.exact(H:Law A ν v Q u)(s)(Z)(h:J+1<=A.K)(j)(g) (p) (C:iB u<|Mm.c A.ρ)(R)(b) :=(let F:=H.s s Z h j g p;let⟨W,U⟩:=(Hj P Z b R).p (SU k) (Mm.v _) (GY _) C<|λi=>(F i).t;let L (l):=(F l).s U;⟨W,L,U⟩:∃W:b9 d->Bi,(∀l:Lv B D,(Mm.M<|B.SP l.1)^[k+1] (Mm.S (v l.1) W)=0)/\∀x∈Mm.c A.ρ,∀j,u x j=V x (W j))
end Air
end FL.FR.Sw
end
namespace FL.FR.Section
open TV Mm
variable{E F:Type*}[jd E][jb O E][NA F][g8 O F][FD O F]
lemma nT(T:E→ₗ[O] F)(A:fG O E)(x:E):∃p∈A,∀z:O,∀y∈A,‖T<|z•(x-p)‖<=‖T<|z•(x-p)-y‖:=by
 let V:=A.map T;let⟨_,⟨p,P,rfl⟩,e⟩:=V.a7.exists_infDist_eq_dist ⟨0,V.zero_mem⟩<|T x;use p,P;intro z y Y;by_cases Z:z=0;·simp[Z]
 let h:=e.ge.t<|Metric.infDist_le_dist_of_mem (y:=T<|p+z⁻¹•y) ⟨_,A.add_mem P<|A.smul_mem _ Y,rfl⟩;rw[de,de,<-mS,<-mS] at h;rw[show z•(x-p)-y=z•(x-(p+z⁻¹•y)) by simp_all[sub_sub,Ss,smul_inv_smul₀ Z],Mp,Mp,nr,nr];exact zB
variable{St LB σ:Type*}[b7 σ][b7 LB]{m h:LB->O}{v:LB->σ->O}{a:St->F4->LB}{X:St->O×O}{d:N}
def r:J LB→ₗ[O]LB×b9 3->O where
 toFun p i:=(p i.1).coeff i.2.val;map_add' _ _:=by ext;simp
 map_smul' _ _:=by ext;simp
def Far(m h)(v:LB->σ->O)(d)(q):=∀p∈l m h v d,1<=‖r<|q-p‖
abbrev j(u)(w)(n:¬Slope.AF a X m h v 2∨¬Slope.r a m h v 2):=(by
 let⟨d,D,q,H,Q,U⟩:∃d∈({0,1}:FS N),∃q:J LB,Vd a X m q/\(∀i,(q i).natDegree<=d)/\q∉l m h v d:=(by
  rcases n with A|hq
  ·unfold Slope.AF at A;push d2 at A;let⟨f,g,s,u⟩:=A;refine⟨1,zF,λi=>k (f i)<|g i,?_,λ_=>((pI ..).t<|by grind),?_⟩;·simpa[Vd,Ks,Af] using s
   ·exact λe=>u<|by simpa[Ks] using LW e zF
  ·unfold Slope.r at hq;push d2 at hq;let⟨f,s,u⟩:=hq;refine⟨0,zF,λi=>Polynomial.C<|f i,?_,λ_=>zF,?_⟩;·simpa[Vd,IQ,rI,CD] using s
   ·exact λe=>u<|by simpa using LW e zF);let⟨p,P,h⟩:=nT r (l m h v d) q;let K (i):((q-p) i).natDegree<=d:=(qg ..).t<|eO (Q i)<|iD P i;let⟨z,B,i,j,V⟩:=OZ (λi=>(K i).t<|by simp at D;omega)
 <|SZ.2 λe=>U<|e▸P;exact⟨d,D,_,(H.b<|iv u w P).s z,λi=>(pX ..).t<|K i,B,λx W=>Ln (V.ge.t<|g6 (r<|z•(q-p)) (i,j))<|h z x W⟩:∃d∈({0,1}:Finset N0),∃q:J LB,Vd a X m q/\(∀i,(q i).natDegree<=d)/\(∀i,BD 1<|q i)/\Far m h v d q)
abbrev Far.f{q}(H:Far m h v d q)(D:∀i,(q i).natDegree<=d)(K:d<=2){p}(P):=(by
 let h:=H p P;let⟨z,B,U⟩:=OZ (q:=q-p) (λi=>(qg _ _).t<|(eO (D i)<|iD P i).t K)
  (λe=>by norm_num[e] at h);refine⟨z,?_,B,U⟩;let f:‖r<|z•(q-p)‖<=1:=(Pn zl).2 λi=>(B i.1).2 _ zR;rw[Mp,nr,O.bd] at f;exact(lR (An _) h).t f:∃z:O,|z|<=1/\(∀i,BD 1<|(z•(q-p)) i)/\y (z•(q-p)))
end FL.FR.Section
section
open QF
namespace FL.FR.Sw
open Ay RD
variable{ι:Type*}{F:cC ι}{L a δ:O}{S:PH L a δ}{B:RD S}{D:S.Data}{G:SH D.t}{P:B.Ph D}{Y:ι->Vw}{d:N}{v:B.d d}{w:Vw}{J K:N}
namespace Ct
variable(A:Ct P G)
def M(w:Vw)(i:A.e w):Lv B D:=⟨i.1,A.lV i.2⟩
def JN(w)(Q:Lv B D->b4 O)(i):=Q<|A.M w i
structure Bare(w:Vw)(v:B.d d)(k:N)(Q:Lv B D->b4 O):Prop where
 s:∀l,(Q l).natDegree<=k
 bD:∀l,TV.BD 1<|Q l
 Mw:IQ (A.F w) (SP B D) λe r=>(Q<|A.F w e r).eval (A.X w e).1
 Uw:Section.Far (A.m w) (A.h w) (A.Fe w v) k<|A.JN w Q
set_option maxHeartbeats 650000 in
lemma bq{Y:N->Vw}(V:B.G D v) (s:∀ᶠ i in U,A.y<|Y i)(p:∀ᶠ i in U,A.Nv (Y i) v):∃k∈({0,1}:b6 N),∃Q:N->Lv B D->b4 O,∀ᶠ i in U,A.Bare (Y i) v k<|Q i:=by
 let T (k i:N):=∃Q,A.Bare (Y i) v k Q;obtain⟨k,K,W⟩:=(qr (f:=qk (aT:cC N)) (P:=T)
 <|Finset.finite_toSet ({0,1}:b6 N)).1 (by
  apply f2 s p;intro i H n;let⟨k,K,q,u,D',b,F⟩:=Section.j H.n (A.fe _ V) n;let Q (l:Lv B D):=Section.e (A.e<|Y i) q l.1;refine⟨k,K,Q,?_,?_,?_,?_⟩;·grind[Section.e,h]
  ·intro l;by_cases h:l.1∈A.e (Y i);·grind[Section.e]
   simp[Q,Section.e,h,TV.BD]
  ·intro e;let w (r):Q (A.F (Y i) e r)=q (A.rol (Y i) e r):=Section.W q<|A.rol (Y i) e r;dsimp only;simp_rw[w];exact u e
  ·let h:A.JN (Y i) Q=q:=gY<|Section.W q;exact h.s▸F);let Q (i:N):=if h:T k i then h.choose else 0;refine⟨k,K,Q,?_⟩;apply f1 W;intro i H;rw[show Q i=H.choose from Dp H];exact H.bJ
variable{ν:N->N}{Q:N->Lv B D->b4 O}{k:N}
lemma Bb(q:∀ᶠ n in U,A.Bare (bV ν n) v k<|Q n):∃M:O,0<M/\∀ᶠ n in U,∀p r,|A.fld ν Q n p r|<=M:=by
 let⟨M,m,h⟩:=gB A.ρ;use M,m;refine f1 q λn H=>?_;intro p r;unfold fld;split;·exact h _ (H.bD _) _
 grind
abbrev BI{n}{e y}(h:A.Bare (bV ν n) v k<|Q n)(f:∀q:b4 O,TV.BD 1 q->∀x z,u4 x z<=y->|sG A.ρ q x-sG A.ρ q z|<=e) (p u)(H) (r)(E:B.o p r=B.o u r)(L:B.lV D<|B.o p r):=(by let l:=E▸L;let i:(⟨B.o p r,L⟩:Lv B D)=⟨_,l⟩:=pa E;rw[A.Fb L,A.Fb l,i];exact f _ (h.bD _) _ _ H:|A.fld ν Q n p r-A.fld ν Q n u r|<=e)
lemma Bg(s:Sv P G U<|bV ν)(Z:B.RT)(j:J+1<=A.K)(h:∀ᶠ n in U,A.Bare (bV ν n) v k<|Q n)(t:N){e:O}(E:0<e):Ny J<|λn q=>B.GN D (A.fld ν Q n) q t e:=by
 let⟨y,Y,F⟩:=gC A.ρ E;apply nI<|ay (W:=λn=>A.lT<|bV ν n) (A.OA s Z) J t;filter_upwards[h,(by
  let q:oX (λn:N=>‖P.A.toContinuousLinearMap‖*(↑(t+t):O)/n) U<|𝓝 0:=(NL.aB _).aU UL;let d:0<y/3:=zL;exact f2 (s.c A.K d) (q.ev<|gx d) λn H E=>λp Q u v x=>let w:=bV ν n;let h:=(nK P n x).t<|lF E;(Dt _ _ _).t<|(Aa (H p Q)
  <|(Dt _ _ _).t<|Aa h<|(i7 _ _).b3<|H u v).tq zQ:∀ᶠ n in U,∀p∈(bV ν n).y B A.K,∀u∈(bV ν n).y B A.K,p.val∈Bx u.val (t+t)->dist ((bV ν n).s P p) ((bV ν n).s P u)<=y),(EG t).fm UL] with n V f T;intro q h a;let H (p:B.n)(hp:p.1∈Bx q t):p∈(bV ν n).y B A.K:=by rw[Mn];simp[bV];exact da j T h hp
 constructor
 ·intro p hp c;rw[(by
   let w:=bV ν n;by_cases o:w.s P p∈Mm.c A.ρ
   ·let e:A.ks w:=⟨p,A.mr (H p hp) (by unfold Bz;change 0<A.ρ^2-(w.s P p).1^2-(w.s P p).2^2 at o;grind) (a p hp) c⟩;let c:=O.sqrt<|Mm.wG A.ρ<|w.s P p;let E:A.fld ν Q n p=c•λr=>(Q n<|A.F w e r).eval (A.X w e).1:=by funext r;rw[A.Fb _];rfl
    rw[E,Mp];exact(cA _<|V.Mw e).t<|fp _
   rw[A.FZ o,fA]:DT (B.SP∘B.o p) (A.fld ν Q n p)=0),norm_zero];grind
 exact λp u hp w=>A.BI V F p u<|f p (H p hp) u (H u w)<|ma hp<|mX.mp w
lemma Bc(s:Sv P G U<|bV ν)(Z:B.RT)(H:J+1<=A.K)(q:∀ᶠ n in U,A.Bare (bV ν n) v k<|Q n)(u:B.RU D v)(K:N):∃C:O,0<C/\∃θ:Τ->b9 d->O,(∀x j,|θ x j|<=C)/\∀e:O,0<e->∀ᶠ x in Ty J,A.Nk ν Q v K x (θ x) e:=by
 let⟨C,c,h⟩:=(λj=>(by let⟨M,m,H⟩:=A.Bb q;let⟨C,c,h⟩:=u M m;exact⟨C,c,λe he=>Nt
  <|λt=>(h J _ _ H
  <|λt _ he=>A.Bg s Z j q t he) (K*t) e he⟩:∃C:O,0<C/\∀e:O,0<e->∀ᶠ x in Ty J,B.FN D v C (A.fld ν Q x.2.1) x.2.2 (K*x.1) e)) H;use! C,c,Ua _ (λ_=>aZ.b3 c.le) _ zG h
end Ct
namespace Air
open TV
lemma Ek{X:Type*}[cF X]{K:cN X}{p:ι->X->Prop}(HK:cJ K)(h:∃ᶠ i in F,∃z∈K,p i z):∃z∈K,∃f:ι->X,∃l:cC ι,l.NeBot/\l<=F/\oX f l (𝓝 z)/\∀ᶠ i in l,p i<|f i:=by let⟨U,u⟩:=o8.2<|frequently_iff_neBot.1 h;let⟨_,x,_⟩:=h.exists;let:ct X:=⟨x⟩;choose! f g e using λi (a:∃z∈K,p i z)=>a;let H:∀ᶠ i in U,∃z∈K,p i z:=(eventually_mem_set.2<|by solve_by_elim).fm<|u.t i1;let⟨a,A,T⟩:=HK.bB (U.map f)<|H.m g;exact⟨a,A,f,U,i2,u.t i0,T,H.m e⟩
abbrev m(d):=CW d×A 1×O
def HW(W:b9 d->Bi)(b:CW d):=Mm.line b.2.1 b.2.2<|Mm.S b.1 W
def GI(W)(L C ρ t b):=(cB (0:QF.c d) C×ˢ cB (0:O) L×ˢ cB (0:O) (1+ρ^2*(1+L^2)))×ˢ qN×ˢ cB (0:O) 2∩ {z:m d|Section.F z.1.2.1 z.1.2.2<=ρ^2-Section.rn L t/\b<=|PY z.2.1 z.2.2-(HW W z.1).eval z.2.2|}
lemma IR{r m h:O}(H:Section.F m h<r^2):(Dx r m h).Nonempty:=by let z:Pt:=(nT m h,m*nT m h+h);let e:=Ll (z:=z) rfl;rw[bf,zero_pow (by decide:2≠0),rx,cP] at e;let K:=e.trans_lt H;use z.1;change 0<r^2-z.1^2-z.2^2;grind[Bz]
variable{A:Ct P G}{ν:N->N}{u:Pt->QF.c d}{Q:N->Lv B D->b4 O}{W:b9 d->Bi}{C b:O}
def Ji(_A:Ct P G)(ν)(v)(Q:N->Lv B D->b4 O)(i)(z:m d):=FK P v ν i=z.1/\∀t,(Q i.1 i.2).eval t=PY z.2.1 t
lemma Law.y(H:Law A ν v Q u)(E:∀x∈Mm.c A.ρ,∀j,u x j=V x (W j))(p:0<b):¬∃ᶠ i in LN B G A.K ν,∃z∈GI W L C A.ρ A.t b,Ji A ν v Q i z:=by intro N;let⟨z,Z,f,l,I,Y,F,J⟩:=Ek (by
  let h:b8<|λz:m d=>Section.F z.1.2.1 z.1.2.2:=by unfold Section.F;exact Continuous.div zg zg<|λ_=>zL
  let g:b8<|λz:m d=>PY z.2.1 z.2.2:=(cv 1).cp eQ;exact(((iC _ _).prod<|(iC _ _).prod<|iC _ _).prod<|f5.prod<|iC _ _).inter_right
  <|(je h Cc).inter<|je Cc (g.sub<|by unfold HW;simp only[Mm.K,Mm.q];exact continuous_finsetSum _ λi _=>Continuous.mul zg<|(Mm.h<|W i).comp zg).abs) N;let r:=Z.2.1.tl<|f8 _<|Section.c L A.A;let a:=le_inf Y<|o7.1<|F.aG.aw<|J.m λ_ h=>h.1.s;let g:Section.f z.2.1=HW W z.1:=Fn (Dz _ _ _) (IR r) (λt T=>by rw[Section.a,HW,FE E _ t T];let V:=(H z.1 (t,_) T rfl).aU a;let M:=((cv 1).aj (z.2.1,t)).cp<|F.a1.aG.a3 Tc;exact LU M V<|J.m λ_ h=>(h.2 t).s);let w:=Z.2.2;rw[<-g,Section.a,bf,aZ] at w;exact p.neG w
variable{k:N}
set_option maxHeartbeats 850000 in
lemma Hw(s:∀ᶠ n in U,A.y<|bV ν n) (F:∀ᶠ n in U,A.Bare (bV ν n) v k<|Q n)(K:k<=1) (R:B.G D v) (H:∀l:Lv B D,(Mm.M<|B.SP l.1)^[k+1] (Mm.S (v l.1) W)=0) (M:0<C)(X:∀l j,|v l j|<=C)(y:0<b)(Y:Section.Rs A.t b):∃ᶠ i in LN B G A.K ν,∃z∈GI W L C A.ρ A.t<|Section.o L a b,Ji A ν v Q i z:=by
 let hL:=zo.te (S.pH 0).g;let f:=A.Dy;refine CK.2 ⟨2*A.c/5,zL,?_⟩;filter_upwards[s,F] with n u J;let w:=bV ν n;let q:=A.JN w<|Q n;let p (i:A.e w):=HW W<|FK P v ν (n,A.M w i);have e:p∈Section.l (A.m w) (A.h w) (A.Fe w v) k:=⟨W,λi=>H<|A.M w i,λ_=>rfl⟩;have Z:Section.Vd (A.rol w) (A.X w) (A.m w) q:=J.Mw;obtain⟨z,hz,hB,hT⟩:=J.Uw.f (λi=>J.s<|A.M w i) zR e;let r:=(Z.b<|Section.iv u.n (A.fe w R) e).s z;obtain⟨V,hV,U'⟩:=u.g hL (S.pH 0).p y A.A Y r (λi=>(pX ..).t ((qg ..).t<|(eO (J.s<|A.M w i)<|Section.iD e i).t K)) hT;refine⟨V.image<|A.M w,?_,?_⟩
 ·have d:Ij<|A.M w:=λi j h=>pa<|cA (λl:Lv B D=>l.1) h;rw[kr _ d,Dd];exact hV
 intro l hl;obtain⟨i,hi,rfl⟩:=mG.1 hl;obtain⟨T,h₂,_⟩:=A.j.1 i.2;obtain⟨hr,x,hx,E⟩:=U' i hi;let m:=A.M w i;let c:=J.bD m;refine⟨ME.2 T,(FK P v ν (n,m),c.p,x),⟨⟨⟨?_,?_,?_⟩,MU _,?_⟩,hr,?_⟩,rfl,λt=>(c.eval t).s⟩
 ·rw[mB,dz,Pn M.le];exact λj=>X i.1 j
 ·rw[mB,dz,O.bd];exact u.b i
 ·rw[mB,dz,O.bd];exact Section.d (u.b i)<|u.WJ i
 ·rwa[mB,dz,O.bd]
 ·rw[c.eval];rw[qw,qz,qj,sQ,qi,Am] at E;exact E.t<|mO (An _) hz
lemma r(A:Ct P G)(s:Sv P G U<|bV ν)(u:B.RH G)(Z:B.RT)(w:P.Gen v)(z:B.SN D v)(p:B.G D v) (j:rD P.A<=J)(a:J+1<=A.K)(r:B.RU D v) (d:∀ᶠ n in U,A.y<|bV ν n):∀ᶠ n in U,¬A.Nv (bV ν n) v:=qo.2<|λl=>let⟨k,hk,Q,q⟩:=A.bq p d l;let⟨C,L,θ,t,f⟩:=A.Bc s Z a q r 1;let H (x):=Pc s x (q.m λ_ h=>h.bD) f;let⟨Y,y,T⟩:=uq A Z u z p w s j L t λx _=>⟨_,H x⟩;let⟨F,m,V⟩:=Rt A j s Z (λx _=>H x) y T;let K:k<=1:=zG;let⟨W,R,E⟩:=V.exact s Z a j w (q.m λ_ h=>h.s) m p z;let⟨c,X,D'⟩:=w.m;let hd:=Section.T A.A;let e:0<A.t/8:=(by have:=A.A;positivity);V.y E (Section.z (zo.te (S.pH 0).g) (S.pH 0).p e)<|Hw d q K p R X D' e hd
end Air
end FL.FR.Sw
end
namespace FL.FR
namespace Sw
open Ay
open RD
variable{ι:Type*}{F:cC ι}{L a δ:O}{S:PH L a δ}{B:RD S}{D:S.Data}{G:SH D.t}{P:B.Ph D}{Y:ι->Vw}{d:N}{v:B.d d}{w:Vw}{J K:N}{ν η:N->N}{Q:N->Lv B D->RP}{ε C:O}{k:N}{θ:Τ->b9 d->O}
namespace Air
open QF
lemma i{ν:ℕ->ℕ}(s:Sv P G U<|bV ν) (A:Ct P G) (Z:B.RT) (j:rD P.A<=J) (k:J+1<=A.K) {u:B.n->ℝ}{c:ℝ}(hc:0<c) (hu:Hm (B.BZ u) c) {z:Pt}(hz:Bz z<1){r:ℝ}(hr:0<r):∃γ:ℝ,0<γ/\∀ᶠ n:ℕ in U,∃V:b6 B.n,γ*(n:ℝ)^2<=V.card/\ ∀p∈V,p∈(bV ν n).y B A.K/\p∉A.lT (bV ν n)/\ Bz ((bV ν n).s P p)<A.ρ^2/\u4 ((bV ν n).s P p) z<r/\0<u p:=by
  let X:‖z‖<3:=lt_of_le_of_lt (le_of_sq_le_sq ((nq z).t<|hz.le.t zW) jf) zF;let⟨e,E,V⟩:=nt.1
   <|(show b8 Bz by unfold Bz;fun_prop).aJ.ev<|h9 hz;let C (n:ℕ) (p:B.n):=Bz ((bV ν n).s P p)<A.ρ^2/\ u4 ((bV ν n).s P p) z<r/\0<u p;let N:∃ᶠ _ in BV J P z,True:=BG.2 λW H=>(i8.1 (JE P j X) W H).mono λ_ d=>⟨d,d3⟩;let H:tk B (J+1) C:=by
    refine Iz<|((N.a5<|(IE s J z<|c3 E hr).a4
     <|(Ig hu hc).fm i0).filter_mono i0).mono ?_;grind[A.we]
  let⟨γ,hγ,hh⟩:=H;use γ/2,half_pos hγ;apply f3 hh ((A.OA s Z).ev<|h9<|half_pos hγ) s.q;intro n he lT q;let⟨F,L,f⟩:=he;let T:=A.lT<|bV ν n;refine⟨F\T,?_,?_⟩
  · let R:0<(n:ℝ)^2:=by positivity
    let ll:=(div_lt_iff₀ R).1 lT;let m:(#F:ℝ)<=#(F\T)+(#T:ℝ):=xF card_le_card_sdiff_add_card;linarith
  exact λp h=>let⟨b,t⟩:=mem_sdiff.mp h;⟨Mn.mpr<|bm (Nat.mul_le_mul_right _ k) (f p b).1,t,(f p b).2⟩
end Air
namespace Ct
variable(A:Ct P G)
abbrev EU(jj)(s:Sv P G U<|bV ν)(Z)(W:P.Gen v){p}(k){L}(K:fM L)(h:P.f v∘B.o p∈L):=(let⟨E,e,t⟩:=Metric.isOpen_iff.1 K _ h;let f:=Bm (P.f v∘B.o p) E;let u:=λb:B.n=>if B.se D b then f<|P.f v∘B.o b else 0;let⟨c,T,Q⟩:=W.ks f (cb ..);let⟨γ,g,j⟩:=Air.i s A Z le_rfl jj (u:=u) (Q (λ_=>Lx ..) p k<|bz _ e) T (by norm_num[Bz]:Bz 0<1) zo;⟨γ,g,f1 j<|λi J=>let⟨V,C,z⟩:=J;⟨V,C,λb U=>let⟨a,d,l,_,w⟩:=z b U;let q:B.se D b:=zG;by rw[show u b=_ from ip q] at w;exact⟨A.mr a l d q,t<|nj.2<|bU.1 w⟩⟩⟩:∃γ:O,0<γ/\∀ᶠ i in U,∃V:FS B.n,γ*((bV ν i).R:O)^2<=#V/\∀b∈V,b∈A.ks (bV ν i)/\P.f v∘B.o b∈L)
lemma ij(P:B.Ph D)(p):Ij<|B.SP∘B.o p:=by intro i j he;by_contra n;grind[SZ.2<|SZ.1<|abs_pos.1<|(S.pH 0).p.te<|P.w.t p p n]
abbrev VJ(h:LD G B v)(W:A.y w):=by
 refine Slope.c (λl=>by let q:=W.w l _ (by rw[bf,aZ];exact mN zF A.A.le);let hr:=W.p;let hc:=A.Dy;let H:=lO (zL:0<A.c*w.R) q;let⟨p,H⟩:=jY.1<|oh.1 H;use! p,(mf.1 H).2.1) (λe=>ij P e.1)
 <|A.fe _ h.y
structure Rigid(w:Vw)(v:B.d d):Prop where
 OV:A.y w
 s:Slope.Frm (A.rol w) (A.m w) (A.Fe w v) 2
 Hu:GO (A.rol w) (A.X w) (A.m w)<|A.h w
 VW:Slope.r (A.rol w) (A.m w) (A.h w) (A.Fe w v) 2
end Ct
structure Regular(A:Ct P G)(v:B.d d)(ν:N->N):Prop where
 s:LD G B v
 y:Sv P G aT<|bV ν
 V:Uq λn=>A.Rigid (bV ν n) v
 j:rD P.A+1<=A.K
abbrev Ol(h:LD G B v)(r):=(by let⟨P,H,E⟩:=h.root.r.p;let V:=P.md h.md;let⟨Z⟩:=P.y.r;let⟨ν,q⟩:=KE h.root.r H;let s:=q.m UL;let J:=rD P.A;let⟨A,hA,c⟩:=s.WB Z (λ_=>rfl) (uP (rD P.A)<|J+1) (Lx ..);let z:J+1<=A.K:=zG;refine⟨P,A,ν,h,q,?_,z⟩;apply f2 c<|Air.r A s h.root.r Z V h.Sn h.y (i4 J) z r c;intro n t T;let F:=A.VJ h t;exact⟨t,F,F.G (A.q _)<|oQ λe=>T (.inl e),oQ<|λe=>T (.inr e)⟩:∃(P:B.Ph D)(A:Ct P G)(ν:N->N),Regular A v ν)
abbrev KJ(S:PH L a δ):=show∃(D:S.Data)(G:SH D.t)(B:RD S)(d:N)(v:B.d d)(P:B.Ph D)(A:Ct P G)(ν:N->N),_ by let⟨D⟩:=S.Wr;let⟨G⟩:=D.Wh.S;let⟨d,B,v,h,r⟩:=(show∃d:N,∃B:RD S,∃v:B.d d,LD G B v/\B.RU D v by let⟨m,M⟩:=Sw.Ox G;let A:=λn=>∃B:RD S,∃v:B.d n,LD G B v;let hmax{n}(h:A n):n<=m:=let⟨_,v,H⟩:=h;M H.root.r v H.K H.y H.Sn;let⟨B,hB⟩:=KD G;let V:=(jN<|m+1).filter A;let p (n):n∈V↔A n:=zG;let d:=V.max'<|⟨2,zG⟩;let⟨B,v,h⟩:=(p d).1<|Finset.max'_mem _ _;use d,B,v,h,h.M<|λe=>(oq d).neG<|kz _ _<|(p _).2 e);exact⟨D,G,B,d,v,Ol h r⟩
end Sw
open Ay Sw RD
variable{L a δ:O}
end FL.FR
section
open scoped IntermediateField.algebraAdjoinAdjoin
namespace FL
variable{L:Type*}[Field L][CharZero L]
open TrivSqZeroExt in
private lemma WC (R:Subalgebra QQ L) [tI R L] (φ:R→ₐ[QQ] jg L L) (f:∀a:R,(φ a).fst=(a:L)):∃D:jk QQ L L,∀a:R,D a=(φ a).snd:=by
  let _:=φ.toRingHom.toAlgebra;let g:jg L L→ₐ[R] L:={(fstHom QQ L L).toRingHom with commutes':=f};have G:SJ g:=λx=>⟨inl x,rfl⟩;have k:IsNilpotent<|RingHom.ker g:=⟨2,kerIdeal_sq L L⟩;let F:=t6 (AlgHom.id R L) g G k;have h (x:L):(F x).fst=x:=t4 (AlgHom.id R L) g G k x;let d:=((sndHom L L).toAddMonoidHom.comp F.toRingHom.toAddMonoidHom).toRatLinearMap;have m (x y:L):d (x*y)=x•d y+y•d x:=by change (F<|x*y).snd=x•(F y).snd+y•(F x).snd;rw[fJ,snd_mul,h,h,op_smul_eq_smul]
  refine⟨⟨d,by change (F 1).snd=0;simp,m⟩,λa=>?_⟩;change (F<|algebraMap R L a).snd=(φ a).snd;rw[F.commutes];rfl
lemma eD{ι}{v}(hv:jl QQ v)(f:ι->L):∃D:jk QQ L L,∀i,D (v i)=f i:=by
 let R:=tQ QQ<|qJ v;have:tI R L:=(by let S:=qJ v;let R:=tQ QQ S;let K:=t9 QQ S;have:tI R K:=t8<|nonZeroDivisors R;have:tI K L:=let⟨B,b⟩:=exists_isTranscendenceBasis K L;let:=b.isAlgebraic_field;Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable b.1;exact t7 R K L);let M:ι->jg L L:=λi=>⟨v i,f i⟩;let H:b5 ι QQ→ₐ[QQ] jg L L:=r3 M;let φ:=H.comp hv.aevalEquiv.symm.toAlgHom;have hX (i:ι):H _=M i:=r4 M i;have hH:(TrivSqZeroExt.fstHom QQ L L).comp H=r3 v:=zD;have hφ (a:R):(φ a).fst=(a:L):=by obtain⟨p,rfl⟩:=hv.aevalEquiv.surjective a;change(H<|hv.aevalEquiv.symm<|hv.aevalEquiv p).fst=_;rw[AlgEquiv.symm_apply_apply,hv.aevalEquiv_apply_coe];exact s5 hH p
 let⟨D,hD⟩:=WC R φ hφ;refine⟨D,λi=>?_⟩;have hi:=hD<|hv.aevalEquiv<|MvPolynomial.X i;aesop
lemma aO{x}(h:∀D:jk QQ L L,D x=0):Ia QQ x:=by by_contra t;let a:jl QQ<|λ_:Unit=>x:=algebraicIndependent_unique_type_iff.2 t;let⟨D,d⟩:=eD a<|λ_=>1;grind[(h D).s.t<|d ()]
end FL
end
namespace FL
namespace FR
namespace Gauge
abbrev V:=jk QQ R R
variable{J:Type*}(w:V->J->O)
def o(i j):=∃q:R,q≠0/\∀D,D q=(w D i-w D j)*q
def l:Setoid J where
 r:=o w;iseqv:=by
  constructor;·exact λi=>⟨1,Oz,λD=>zF⟩
  ·intro i j⟨q,hq,h⟩;use q⁻¹,iz hq,λD=>?_;rw[D.leibniz_inv,sQ,h];field_simp;ring
  ·intro i j k⟨q,hq,h⟩⟨q',hq',h'⟩;refine⟨q*q',mz hq hq',λD=>?_⟩;rw[D.leibniz,sQ,sQ,h,h'];ring
end Gauge
open Gauge
variable{St LB:Type*}{a:St->F4->LB}{X:St->O×O}{m h:LB->O}
def wG(a:St->F4->LB)(m:LB->R)(e)(r):=(m (a e r)-m (a e 0))/(m (a e 1)-m (a e 0))
lemma VU(i:CJ a X m h)(g:GO a X m h)(D:V):∃w∈rr a m,D∘m-m*w∈rr a m:=by grind[g _ _ (show Af a X m (D∘h)<|D∘m by
  intro e;let d (r:F4):(D∘h) _+(D∘m) _*(X e).1=D (X e).2+-D (X e).1*(m∘a e) r:=by simp[ca,i e r,fy,sQ];ring
  dsimp only;simp_rw[d];exact PV ..)]
lemma wE(t:∀e,Ij<|m∘a e){z}(Z:z∈rr a m)(e)(r):z (a e r)=z (a e 0)+wG a m e r*(z (a e 1)-z (a e 0)):=dj (rI.1 Z e) ((t e).ne zF) r
lemma wM(t:∀e,Ij<|m∘a e)(e)(r):m (a e r)-m (a e 0)=wG a m e r*(m (a e 1)-m (a e 0)):=(divC _<|SZ.2<|(t e).ne zF).s
abbrev OK(t:∀e,Ij<|m∘a e){D:V}{w}(W:w∈rr a m)(u:D∘m-m*w∈rr a m)(e)(r):=(by let b:m (a e 1)-m (a e 0)≠0:=SZ.2<|(t e).ne zF;let E:=wE t u e r;let v:=wE t W e r;simp at E;let h:=cA D<|wM t e r;simp at h;let d:D (wG a m e r)=(w (a e r)-w (a e 1))*wG a m e r:=hY b (by linear_combination E-h+w (a e r)*wM t e r+m (a e 0)*v);use d;rw[mS,D.map_one_eq_zero,d];linear_combination-v:D (wG a m e r)=(w (a e r)-w (a e 1))*wG a m e r/\D (1-wG a m e r)=(w (a e r)-w (a e 0))*(1-wG a m e r))
abbrev KU(H)(g:GO a X m h)(t):=(by
 choose w hw hu using VU H g;let⟨s,S,h⟩:∃s:LB->O,(∀i,s i≠0)/\∀i j (q:O),(∀D,D q=(w D i-w D j)*q)->Ia QQ (q*s j/s i):=by
  let R:=l w;let c (i:LB):=ux<|uj R i;let e (i:LB):o w i<|c i:=uz (um<|uj R i).s;choose s hs hD using e;use s,hs;intro i j q h;by_cases Q:q=0
  ·apply aO;grind
  let C:c i=c j:=cA ux<|uw ⟨q,Q,h⟩;apply aO;intro D;rw[D.leibniz_div,D.leibniz,h,hD,hD,C];ring
 use s,S,λe r=>⟨h _ _ _<|λD=>(OK t (hw D) (hu D) e r).2,h _ _ _<|λD=>(OK t (hw D) (hu D) e r).1⟩:∃s:LB->R,(∀i,s i≠0)/\∀e r,Ia QQ ((1-wG a m e r)*s (a e 0)/s (a e r))/\Ia QQ (wG a m e r*s (a e 1)/s (a e r)))
end FR
namespace Correction
variable{E F G:Type*}[NA E][g8 O E][NA F][g8 O F][NA G][g8 O G]
lemma M(D:E→ₗ[O] F):∃R:F→ₗ[O] E,∀e,D (R<|D e)=D e:=let⟨A,a⟩:=D.rangeRestrict.exists_rightInverse_of_surjective zF;let⟨B,b⟩:=D.range.subtype.aq zF;⟨A.comp B,λe=>let c:=D.rangeRestrict;let h:B (D e)=c e:=mI b<|c e;by rw[mJ,h];exact cA po<|mI a<|c e⟩
variable[FD O E]{ι:Type*}{l:cC ι}
lemma o(A:ι->E→ₗ[R] E)(h:∀e,Lf (λn=>A n e) l<|N2 e):Lf (λn=>(A n).toContinuousLinearMap) l<|N2 (1:E→L[R] E):=by
 let b:=s7 R E;let H:(b9 _->E)→ₗ[R]E→L[R] E:=mR.toLinearMap.comp (b.constr R).toLinearMap;let P (f:E→ₗ[R] E):H (λi=>f<|b i)=f.toContinuousLinearMap:=by change mR (b.constr R _)=_;rw[b.constr_self]
 let p:H b=1:=P mQ;simpa[CD,P,p] using ((H.aY.aj b).cp<|g2.2 λi=>h<|b i)
lemma S(A:ι->E→ₗ[R] E)(h:∀e,Lf (λn=>A n e) l<|N2 e)(v)(u:E)(V:Lf v l<|N2 u):∃w:ι->E,Lf w l (N2 u)/\∀ᶠ n in l,A n (w n)=v n:=by
 let:jq E:=FD.complete R E;let B (n):=(A n).toContinuousLinearMap;let b:=o A h;let i:=by let c:=NormedRing.inverse_continuousAt (1:(E→L[R] E)ˣ);simpa[CD] using c.tendsto.cp b
 let a:CT<|λp:(E→L[R] E)×E=>p.1 p.2:=zg;refine⟨λn=>tU (B n)<|v n,(a.aj _).cp<|i.a3 V,?_⟩;apply f1<|b.ev<|Units.isOpen.aS jo;intro n hn;change(B n*tU (B n)) (v n)=v n;grind
variable[FD O G]
lemma k(D:E→ₗ[O] G)(J:F→ₗ[O] E)(h:D.ker<=J.range)(A:ι->E→ₗ[O] G)(B:ι->F→ₗ[O] E)(U:∀x,Lf (λn=>A n x) l<|N2<|D x)(V:∀x,Lf (λn=>B n x) l<|N2<|J x) (c:∀ᶠ n in l,∀z,A n (B n z)=0) (x:ι->E)(w:Lf x l<|N2 0)(k:∀ᶠ n in l,A n (x n)=0):∃z:ι->F,Lf z l (N2 0)/\∀ᶠ n in l,B n (z n)=x n:=by
 let⟨R,Q,r,T⟩:∃(R:G→ₗ[O] E)(Q:E→ₗ[O] F),(∀e,D (R<|D e)=D e)/\∀e,R (D e)+J (Q e)=e:=by let⟨R,r⟩:=M D;let⟨K,hK⟩:=M J;refine⟨R,K.comp<|mQ-R.comp D,r,λe=>?_⟩;let m:e-R (D e)∈D.ker:=m2.2 (by rw[mS,r,bf]);let⟨u,hu⟩:=h m;change R (D e)+J (K<|e-R (D e))=e;grind
 let W (n):=R.comp D+(B n).comp Q;let j (e):Lf (λn=>W n e) l<|N2 e:=by let t:=(Tc (x:=R<|D e)).add<|V<|Q e;rw[T] at t;exact t
 let⟨y,d,Y⟩:=S W j x 0 w;let Z (n):=mQ+(A n-D).comp R;let q (v:G):Lf (λn=>Z n v) l<|N2 v:=by let t:=(Tc (x:=v)).add<|(U<|R v).bn<|Tc (x:=D<|R v);rw[bf,cP] at t;exact t
 let f:Lf (λn=>Q<|y n) l<|N2 0:=by simpa only[fA,CD] using(Q.aY.aj _).cp d
 let i:∀ᶠ n in l,Ij<|Z n:=by let:jq G:=FD.complete O G;let t:=(o Z q).ev<|Units.isOpen.aS jo;filter_upwards[t] with n hn;intro a b H;let C:=(Z n).toContinuousLinearMap;let i:=cA (λg:G=>tU C g) H;change(tU C*C) a=(tU C*C) b at i;grind
 refine⟨λn=>Q<|y n,f,?_⟩;filter_upwards[i,Y,c,k] with n p H P X;have q:D (y n)=0:=by apply p;rw[fA,<-X,<-H];simp only[W,Z,mY,mJ,m1,m0,r,fy,P];abel
 simp_all[W,mY,mJ]
end Correction
namespace FR
section
variable{St LB:Type*}
namespace LineMotion
variable(a:St->F4->LB)(m:LB->O)
abbrev G:=↥(rr a m)×↥(rr a m)×↥(rr a m)
def tst(Y:St->R×R):(LB->R)×(LB->R)→ₗ[R]St->F4->R where
 toFun w e:=DT (m∘a e)<|λr=>w.1 (a e r)+w.2 (a e r)*(Y e).1;map_add' u v:=by funext e r;simp[dE,qy];ring
 map_smul' c w:=by funext e r;simp only[dE,lj,l2,qw,sQ,RingHom.id_apply];ring
def vy(u v:LB->R):G a m→ₗ[R](LB->R)×(LB->R) where
 toFun q:=(q.1.1+v*q.2.2.1,q.2.1.1+u*q.2.2.1);map_add' q r:=by simp_all;grind
 map_smul' c q:=by simp
lemma F{Y}{u v}(y:CJ a Y u v)(q):tst a m Y (vy a m u v q)=0:=by funext e;let h:q.1.1+(Y e).1•q.2.1.1+(Y e).2•q.2.2.1∈rr a m:=zB;refine vc ?_<|rI.1 h e;change DT _ (λr=>(q.1.1+v*q.2.2.1) _+(q.2.1.1+u*q.2.2.1) _*(Y e).1)=_;congr 1;funext r;simp[ca,qy,qx,sQ,y e r];ring
lemma d{X Y}{h u v}(i:CJ a X m h)(y:CJ a Y u v):tst a m Y (h-v,m-u)=0:=by funext e;let H:h+(Y e).1•m-(Y e).2•(1:LB->R)∈rr a m:=(by grind[Submodule.sub_mem,Submodule.add_mem,Rf,Submodule.smul_mem,dw,RO]);refine vc ?_<|rI.1 H e;change DT _ (λr=>(h-v) _+(m-u) _*(Y e).1)=_;congr 1;funext r;simp only[ca,qz,qy,qw,Pi.one_apply,sQ,y e r];ring
end LineMotion
variable{ι:Type*}{l:cC ι}
section
variable[fT St][fT LB]{o:St->F4->LB}{X:St->O×O}{m h:LB->O}
def Ib(o:St->F4->LB)(m u v):=∃b∈rr o m,(∀i,b i≠0)/\u*b∈rr o m/\v*b∈rr o m
open LineMotion in
set_option maxHeartbeats 800000 in
lemma ej (W:CJ o X m h) (g:GO o X m h) (Y:ι->St->O×O) (u v:ι->LB->O) (K:∀e,Lf (λn=>Y n e) l<|N2<|X e) (M:∀i,Lf (λn=>u n i) l<|N2<|m i) (k:∀i,Lf (λn=>v n i) l<|N2<|h i) (y:∀ᶠ n in l,CJ o (Y n) (u n)<|v n):∀ᶠ n in l,Ib o m (u n)<|v n:=by
  let A (n):=tst o m<|Y n;let B (n):=vy o m (u n)<|v n;let x (n):=(h-v n,m-u n);let H (e):=DT<|m∘o e;let t (w):Lf (λn=>A n w) l<|N2<|tst o m X w:=by apply g2.2;intro e;let f (z:O×O) (r):=w.1 (o e r)+w.2 (o e r)*z.1;let T:Lf (λn=>f<|Y n e) l<|N2<|f<|X e:=g2.2 λ_=>Tc.add<|Tc.mul (K e).aG;exact ((H e).aY.aj _).cp T
  let j (q):Lf (λn=>B n q) l<|N2<|vy o m m h q:=(Tc.add<|(g2.2 k).mul Tc).a3
     <|Tc.add<|(g2.2 M).mul Tc;let J:=let U:=(Tc (x:=m)).bn<|g2.2 M;let V:=(Tc (x:=h)).bn<|g2.2 k;by rw[bf] at U V;exact V.a3 U
  let⟨q,Z,Q⟩:=Correction.k _ _ (by intro w W;let⟨u,U,v,V,z,Z,H,p⟩:=g _ _<|λe=>CF (m2.1 W) e;exact⟨(⟨u,U⟩,⟨v,V⟩,⟨z,Z⟩),k7 H.s p.s⟩) A B t j (y.m λ_ p=>F _ _ p) x J
     <|y.m λ_ p=>d _ _ W p;let p:∀ᶠ n in l,∀i,1+(q n).2.2.1 i≠0:=by
    apply Ea.2;intro i;let C:CT<|λw:G o m=>1+w.2.2.1 i:=continuous_const.add<|(nY _).cp zg;exact ((C.aj 0).cp Z).ev
     <|isOpen_ne.mem_nhds zF
  apply f2 Q p;intro n E P;let a:=(q n).1.1;let c:=(q n).2.1.1;let b:=(q n).2.2.1;change (a+v n*b,c+u n*b)=(h-v n,m-u n) at E;let U:u n*(1+b)=m-c:=by grind
  let V:v n*(1+b)=h-a:=by grind
  refine⟨1+b,q7 _ (RO _ _) (q n).2.2.2,P,?_,?_⟩
  ·rw[U];exact q4 _ (dw _ _) (q n).2.1.2
  ·rw[V];exact q4 _ (Rf _ _ _ _ W) (q n).1.2
end
section
variable{a:St->F4->LB}{X:St->O×O}{m h u v:LB->O}
def cr(a)(m:LB->R)(e:St):=wG a m e 2*(1-wG a m e 3)/(wG a m e 3*(1-wG a m e 2))
def SW(a)(m s:LB->R)(e:St)(r):=wG a m e r*s (a e 1)/s (a e r)
def sV(a)(m s:LB->R)(e:St)(r):=(1-wG a m e r)*s (a e 0)/s (a e r)
lemma Lj(s)(hs:∀i,s i≠0)(e):cr a m e=SW a m s e 2*sV a m s e 3/(SW a m s e 3*sV a m s e 2):=by simp_all[SW,sV,cr];grind
abbrev KF(i)(g:GO a X m h)(t)(e):=(by let⟨s,S,H⟩:=KU i g t;rw[Lj s S e];exact((H e 2).2.mul (H e 3).1).mul<|IsAlgebraic.inv_iff.2<|(H e 3).2.mul (H e 2).1:Ia QQ<|cr a m e)
end
open Ay
variable{F:FA}{L a δ:O}{S:PH L a δ}
def Gh.K(P:Gh F L a):Prop:=∀i∈P.c,∀x:R,|x|<=1->P.SP i x=P.SP i 0/\P.G i x=P.SP i 0*x+P.G i 0
def Gh.y(P:Gh F L a)(z):=(cr (λy r=>DJ F r y) (λi=>P.SP i 0) z:R)
end
open Ay Sw RD
variable{F:FA}{L a δ:O}{S:PH L a δ}{St LB:Type*}[fT St][fT LB]{o:St->F4->LB}{X:St->O×O}{m h:LB->O}
namespace Bl
variable(B:Bl S o X m)
def D(B:Bl S o X m)(n)(e):=my (B.y n) (B.scl n)<|(S.pH n).loc<|B.z e n
def w(B:Bl S o X m)(n)(i):=(S.pH n).SP (B.i i n) 0
def J(B:Bl S o X m)(n)(i):=((S.pH n).G (B.i i n) 0+B.w n i*(B.y n).1-(B.y n).2)/B.scl n
omit[fT LB] in
lemma Rz(s:∀n,(S.pH n).K):Uq λn=>CJ o (B.D n) (B.w n)<|B.J n:=by apply Ea.2;intro e;apply Ea.2;intro r;apply f2 (B.c e)<|B.T e r;intro n E t;let⟨l,h⟩:=(S.pH n).u _ E r;rw[t] at l h;rw[(s n _ l _<|(S.pH n).H _ E).2] at h;grind[D,my,J,w]
omit[fT LB][fT St] in
lemma K(s:∀n,(S.pH n).K) (u:∀i,∃e r,o e r=i)(i):Lf (λn=>B.w n i) U<|N2<|m i:=by obtain⟨e,r,rfl⟩:=u i;exact (B.SP e r).aw<|f2 (B.c e) (B.bE _) λn E l=>(s n _ l _<|(S.pH n).H _ E).1
omit[fT LB] in
abbrev MO(s) (u:∀i,∃e r,o e r=i)(H:CJ o X m h)(i):=(by obtain⟨e,r,rfl⟩:=u i;rw[show h _=(X e).2-m _*(X e).1 by linarith[H e r]];exact ((B.g e).bn<|(B.K s u _).mul<|B.W e).aw<|f1 (B.Rz s)<|λn p=>by change(B.D n e).2-_*(B.D n e).1=_;rw[p e r,af]:Lf (λn=>B.J n i) U<|N2<|h i)
abbrev d(s)(u)(p:CJ o X m h)(g)(T:∀e,Ij<|m∘o e):=(by filter_upwards[(show Uq λn=>∀e,cr o _ e=cr o m e/\Ia QQ _ from by
  let M:=K B s u;let P:=MO B s u p;let u:Uq λn=>∀e,Ij<|B.w n∘o e:=by
   apply Ea.2;intro e;let H (r t:F4):Uq λn=>B.w n (o e r)=B.w n (o e t)->r=t:=by
    by_cases h:r=t;·exact .fa λ_ _=>h
    ·grind[((M<|o e r).bn<|M<|o e t).eventually_ne<|SZ.2<|(T e).ne h]
   apply f1<|Ea.2 λr=>Ea.2<|H r;intro n hn';tauto
  apply f2 (ej p g B.D B.w B.J B.q M P<|Rz B s) u;intro n l H e;rw[let u:=B.w n;λe=>(by
   let⟨b,h,B,g,_⟩:=l;let E (r:F4):wG o u e r=SW o m b e r:=by let z:=wE T g e r;simp at z;unfold SW;unfold wG;apply(div_eq_div_iff (SZ.2<|(H e).ne<|by decide)<|B _).2;change(u _-u _)*b _=wG o m e r*b _*(u _-u _);linear_combination z-u (o e 0)*wE T h e r
   let V (r:F4):1-wG o u e r=sV o m b e r:=by rw[E,SW,sV];field_simp[B];linarith[wE T h e r]
   rw[Lj b B (m:=m) e,cr,V,V,E,E]:cr o u e=cr o m e)];exact⟨rfl,KF p g T e⟩),Ea.2<|λe=>(f1 (Ea.2<|B.T e) λn h=>by simp[Gh.y,cr,wG,w,h]:Uq λn=>(S.pH n).y (B.z e n)=cr o (B.w n) e)] with n H he;grind:Uq λn=>∀e,(S.pH n).y (B.z e n)=cr o m e/\Ia QQ ((S.pH n).y<|B.z e n))
end Bl
lemma Gb:∃f:N->R,∀r:R,Ia QQ r↔∃k,f k=r:=by let V:={r:R|Ia QQ r};let i:Ij<|λp:b4 QQ=>(p.toFinsupp.coeff:N→₀ QQ):=λp q he=>zD;let:dH _:=i.countable;let⟨f,F⟩:=(show V.Countable by
  refine Set.Countable.mono (s₂:=⋃p:b4 QQ,{r:R|r∈p.aroots R}) ?_<|Set.countable_iUnion λp=>?_
  ·intro r⟨p,hp,h⟩;aesop
  ·exact(p.aroots R).finite_toSet.countable).exists_eq_range ⟨0,aO<|λ_=>zF⟩;use f,λr=>show r∈V↔r∈qJ f by rw[F]
abbrev No(L a)(D):=(by
 let⟨f,q⟩:=Gb;by_contra! h;let Q:N0->∀{F:FA},Gh F L a->Prop:=λt{F}P=>P.K/\∀z∈F.c,P.y z∉(jN t).image f;let E (t n):∃F:FA,∃P:Gh F L a,Q t P/\n<=#F.o/\δ*(#F.o:R)^2<=#F.c:=xS<|h n ((range t).image f) zG;choose T ht using λt=>Jz (Q t) D<|E t;choose g hg using λi=>((T i).S.ev<|EG i).ah;let S:PH L a δ:=⟨λi=>(T i).f<|g i,λi=>(T i).pH<|g i,λi=>(T i).D<|g i,λi=>(T i).u<|g i,D,o6 hg o2⟩;let s (i:N0):Q i _:=ht i<|g i;let⟨r,u,Z⟩:∃r:R,Ia QQ r/\Uq λn=>∃z∈(S.f n).c,(S.pH n).y z=r:=by let⟨D,G,B,d,v,P,A,q,h⟩:=KJ S;let⟨Z⟩:=P.y.r;let t:=h.y.m UL;let⟨c,C,H⟩:=A.EU h.j t Z (P.md h.s.md) (p:=B.k) P.y.s (by simp)<|MU _;let⟨n,U,b,⟨V,k,J⟩,Y⟩:=(h.V.a4<|t.scl.a4<|H.a4 t.q).ah;let⟨x,m⟩:=jY.1<|oh.1<|lO (by bound:0<c*((bV q n).R:R)^2) k;let e:A.ks<|bV q n:=⟨x,(J x m).1⟩;let W:=A.bw _ b t.e.e;exact⟨_,KF (A.q _) U.Hu U.s.T e,f2 (W.d (λi=>(s i).1) U.s.u (A.q _) U.Hu U.s.T) (W.c e) λi K E=>⟨_,E,(K e).1⟩⟩
 obtain⟨k,rfl⟩:=(q _).1 u;let⟨i,⟨z,hz',he'⟩,hi⟩:=(Z.a4<|(eG k).fm UL).ah;grind:∃N:N0,∃T:FS R,(∀r∈T,Ia QQ r)/\∀F:FA,∀P:Gh F L a,P.K->N<=#F.o->δ*(#F.o:R)^2<=#F.c->∃z∈F.c,P.y z∈T)
end FR
section
open FR
structure ng(F:FA) where
 m:E2->R
 h:E2->R
 X:E2->R×R
 J:qM (λi=>(m i,h i)) ↑F.o
 Mq:qM X ↑F.c
 Mj:∀e∈F.c,∀r,F.g e r∈F.o
 tH:∀e∈F.c,∀r,(X e).2=m (F.g e r)*(X e).1+h (F.g e r)
namespace ng
variable{F:FA}(A:ng F){L a δ:O}
def t(L a):=(∀i∈F.o,|A.m i|<=L)/\∀e∈F.c,∀E∈F.c,∀r s,r≠s->a<=|A.m (F.g e r)-A.m (F.g E s)|
def y(e):=(cr F.g A.m e:R)
def d:R:=1+∑e∈F.c,|(A.X e).1|+∑i∈F.o,|A.h i|
lemma r:0<A.d:=by unfold d;positivity
def k(hL:0<=L)(ha:0<a)(ht:A.t L a):Gh F (L+1)<|min a 1 where
 g:=aD hL;p:=c3 ha zo;JQ:=mH ..;c:=F.o;b:=uI;loc e:=((A.X e).1/A.d,(A.X e).2/A.d);q:=by
  intro e E z Z heq;refine A.Mq E Z<|k7 ?_ ?_;·exact(jr A.r.bW).1<|cA lg heq
  ·exact(jr A.r.bW).1<|cA k9 heq
 H _:=(λE=>by rw[av,ao A.r,gH A.r];exact(oS (f:=λz=>|(A.X z).1|) (λ_ _=>An _) E).t<|(aD zl).t<|AR zL);G i x:=A.m i*x+A.h i/A.d;SP i _:=A.m i
 HG i hi x hx:=(aA ..).t<|Aa (by rw[Am];exact(Mo (An _) hx).t<|ht.1 i hi) (by rw[av,ao A.r,gH A.r];exact(oS (f:=λz=>|A.h z|) (λ_ _=>An _) hi).t<|aD zL);sB i hi _ _:=(ht.1 i hi).t<|AR zl;D:=by intros;rfl
 P:=by intros;ring
 u:=λe E r=>⟨A.Mj e E r,by rw[DJ,A.tH e E,eo,Md]⟩
 Tv e E z Z r s hn:=(mL ..).t<|ht.2 e E z Z r s hn;JR:=by
  intro i hi j J hn T t;refine Ln (kM.2 ?_) zF;intro x hx y Y;let h:=(t x hx).2;by_contra E;let m:A.m i=A.m j:=by apply hY<|SZ.2 E;linear_combination h-(t y Y).2
  exact hn<|A.J hi J<|k7 m<|by rw[m] at h;exact(jr A.r.bW).1<|fc h
lemma S(l:0<=L)(h:0<a)(t):(A.k l h t).K:=λi hi x hx=>⟨rfl,by simp[k]⟩
end ng
end
namespace Bands
section
variable{α β:Type*}
section
variable{A B C D:α->β}{E R S T:FS α}{d g K r:O}
def Pai(A B:α->β)(E:FS α):Prop:=qM (λe=>(A e,B e)) (E:cN α)
def iZ(A:α->β)(E:FS α):O:=#(E.image A)
def wd(A B:α->β)(E):=(iZ A E+iZ B E:O)
def ar(A B C D:α->β)(E):=(wd A B E*wd C D E:O)
def BT(A B C D:α->β)(E:FS α)(d):=∀R⊆E,#R-d*ar A B C D R<=(#E:O)-d*ar A B C D E
def Bo(A B C D:α->β)(E:FS α)(d K):=∀R⊆E,(#R:O)<=d*ar A B C D R+K
lemma Pai.m(p:Pai A B E)(h:R⊆E):Pai A B R:=Set.InjOn.mono zG p
lemma Pai.s(hp:Pai A B E):Pai B A E:=λe he f hf h=>zD
lemma m(A:α->β)(h:R⊆E):iZ A R<=iZ A E:=Cl.2<|CL<|kN A h
lemma H(A:α->β)(E):0<=iZ A E:=CN _
lemma WM(A B:α->β)(h:R⊆E):wd A B R<=wd A B E:=Aa (m A h)<|m B h
lemma z(A B:α->β)(E):0<=wd A B E:=aN (H ..) (H ..)
lemma v(A B:α->β)(E):iZ B E<=wd A B E:=aD<|H A E
lemma a(A B C D:α->β)(E):0<=ar A B C D E:=mN (z ..) (z ..)
section
variable(hp:Pai A B E)
include hp
lemma Pai.u{U V:FS β}(hu:∀i∈E,A i∈U)(hv:∀i∈E,B i∈V):(#E:O)<=(#U:O)*#V:=by let c:#E<=#(U×ˢ V):=cI _ (λe he=>zG) hp;rw[Cr] at c;exact xF c
lemma Pai.bound:(#E:O)<=iZ A E*iZ B E:=hp.u zG zG
lemma Pai.q:(#E:O)<=wd A B E^2:=by rw[sq];exact hp.bound.t (MM (AR<|H B E) (v ..) (H ..) (z ..))
lemma Pai.W(m:d*ar A B C D E<#E):d*wd C D E<=wd A B E:=by let t:=m.te hp.q;rw[ar,Mf,sq] at t;exact((mul_lt_mul_iff_right₀<|d6 (z A B E)<|λh=>by rw[<-h,rq,rq] at t;order).1 t).le
end
def w(A:α->β)(E S:FS α):Prop:=∃e∈E,∀i∈E,A i=A e->i∈S
def Spt(A B C D:α->β)(E:FS α)(r):=∃S⊆E,∃T⊆E,(#E:O)<=#S+(#T:O)+r*wd C D E^2/\wd A B S+wd A B T<=wd A B E/\w A E S/\w A E T/\∃c f:β->O,(∀e∈S,c (C e)<f (D e))/\∀e∈T,f (D e)<c (C e)
def EW(A B:α->β)(E:FS α)(d:O):=∀R⊆E,#R-d*wd A B R<=(#E:O)-d*wd A B E
lemma OG(b:EW A B E d)(p:0<=d)(hp:Pai A B E){i}(I:i∈E){V:FS β}(f:∀j∈E,A j=A i->B j∈V):d<=#V:=by
 let R:=E.filter λj=>¬A j=A i;let q:R⊆E:=fb _ _;let x:iZ A R+1<=iZ A E:=by let u:u7 (A i) (R.image A)⊆E.image A:=zG;let h:=CL u;rw[card_insert_of_notMem zG] at h;unfold iZ;exact_mod_cast h
 let w:wd A B R+1<=wd A B E:=by unfold wd;linarith[x,m B q]
 let he:(#(E.filter λj=>A j=A i):O)+#R=#E:=by exact_mod_cast kG (s:=E)<|λj=>A j=A i
 apply Ln (b:=(#(E.filter λj=>A j=A i):O));·linarith[b R q,mulL w p]
 ·apply Cl.2;refine cI B ?_ ?_;·intro j J;exact f j (mf.1 J).1 (mf.1 J).2
  ·intro j J k K e;exact hp (mf.1 J).1 (mf.1 K).1<|k7 ((mf.1 J).2.t (mf.1 K).2.s) e
lemma P(q:Pai A B E)(s:S⊆E)(t:T⊆E)(b:EW A B S d)(p:0<=d){i}(I:i∈S) (L:∀j∈S,A j=A i->∀k∈T,B j≠B k):wd A B T+d<=wd A B E:=by
 let v:=OG b p (q.m s) I (V:=E.image B\T.image B) zG;let h:iZ B T+(#(E.image B\T.image B):O)=iZ B E:=by unfold iZ;rw[Ad];exact_mod_cast kc<|kN _ t
 unfold wd;linarith[m A t]
lemma VR(q:Pai A B E)(s:S⊆E)(t:T⊆E)(b:EW A B S d)(c:EW A B T d)(p:0<=d)(u:d<=wd A B E) (f g:β->O)(H:∀i∈S,f (A i)<g (B i))(G:∀i∈T,g (B i)<f (A i)):wd A B S+wd A B T+d<=2*wd A B E:=by
 rcases S.ai with rfl|a;·have:=WM A B t;simp[wd,iZ] at*;linarith
 rcases T.ai with rfl|l;·have:=WM A B s;simp[wd,iZ] at*;linarith
 let⟨i,I,J⟩:=kO S (λi=>g<|B i) a;let⟨j,K,L⟩:=kO T (λi=>f<|A i) l;rcases la (g<|B i)<|f<|A j with h|h
 ·let M:=P q.s s t (by simpa[EW,wd,Ad<|iZ B _] using b) p I zG;have:=WM A B s;unfold wd at*;linarith
 ·linarith[P q t s c p K zG,WM A B t]
def Lo(δ):=(δ^4/64:O)
def jm(δ):=(δ*Lo δ:O)
section
variable{δ:O}
lemma JP(h:0<δ):0<jm δ:=by unfold jm Lo;bound
lemma LY(A B:α->β)(S:FS α)(d:O):∃R⊆S,EW A B R d/\#S-d*wd A B S<=(#R:O)-d*wd A B R:=let⟨R,a,b⟩:=kR S.powerset (λs=>(#s:O)-d*wd A B s)<|kQ _;⟨R,kP.1 a,λT h=>zG,zG⟩
lemma OP(n:Bo A B C D E g K)(H:S⊆E)(u:2*d<=g*wd A B S)(p:0<=g)(p0:0<=d):∃R⊆S,EW C D R d/\#S+d*(wd C D E-wd C D R)<=g*wd A B S*wd C D E+K:=by let⟨R,s,T,b⟩:=LY C D S d;refine⟨R,s,T,?_⟩;let w:=n R<|s.t H;unfold ar at w;linarith[mulL (WM C D H) p0,b,mulL (mulR (WM A B s)<|z C D R) p,mulR u<|cT.2<|WM C D<|s.t H]
lemma Spt.e(H:0<δ)(P:δ<=d)(u:Pai A B E)(q:Pai C D E)(s:Spt A B C D E<|Lo δ)(U:BT A B C D E d)(Q:d*ar A B C D E<#E) (n:Bo A B C D E (d+jm δ) K):(#E:O)<=d*ar A B C D E+2*K:=by
 let x:=wd A B E;let y:=wd C D E;let Y:=z C D E;let posd:=H.le.t P;let J:0<=Lo δ:=by unfold Lo;bound
 let g:=d+jm δ;let G:=posd.t<|AR (JP H).le;let W:d*x<=y:=q.W (C:=A) (D:=B) (by rwa[ar,Mc<|wd C D E]);let a:=δ^2*y/2;let b:0<=a:=by unfold a;bound
 have V:d*y<=x:=u.W Q;have Z:EW A B E<|d*y:=by intro R r;let m:=U _ r;unfold ar at m;unfold y;linarith[mulL (mulL (WM C D r)<|z A B R) posd]
 have T (S:FS α)(s:S⊆E)(I:w A E S):2*a<=g*wd A B S:=by let⟨i,h,f⟩:=I;let W:d*y<=iZ B S:=OG Z (mN posd Y) u h zG;unfold g a;linarith[mulR (Pw H.le P 2) Y,mulL (W.t<|v A B S) posd,mN (JP H).le<|z A B S]
 let⟨R,r,S,s,m,h,l,t,f,k,X,L⟩:=s;let⟨R',r',b',M⟩:=OP n r (T R r l) G b;let⟨S',s',c',N⟩:=OP n s (T S s t) G b;let h':a<=y:=by unfold a;linarith[mulL V posd,mulR (Pw H.le P 2) Y]
 let Ls:=VR q (r'.t r) (s'.t s) b' c' b h' f k (λi I=>X i<|r' I)<|λi I=>L i<|s' I;let q':a^2=16*(Lo δ*y^2):=by unfold a Lo;ring
 let Q':jm δ*x*y<=Lo δ*y^2:=by unfold jm;linarith[mulL ((mulR P<|z A B E).t W)<|mN J Y]
 unfold ar;unfold x y at*;linarith[mulL Ls b,mulL (mulR h Y) G,mN J<|sN<|wd C D E]
def nc(A B C D:α->β)(E:FS α)(r):=∀R⊆E,1<#R->Spt A B C D R r\/Spt C D A B R r
lemma nc.G(p:0<δ)(P:δ<=d)(k:1<=K)(Q:Pai A B E)(v:Pai C D E)(V:nc A B C D E<|Lo δ)(n:Bo A B C D E (d+jm δ) K):Bo A B C D E d<|2*K:=by
 intro F f;let⟨R,q,b,m⟩:∃R⊆F,BT A B C D R d/\(#F:O)-d*ar A B C D F<=(#R:O)-d*ar A B C D R:=let⟨R,q,m⟩:=kR F.powerset (λs=>(#s:O)-d*ar A B C D s)<|kQ _;⟨R,kP.1 q,λs V=>zG,zG⟩;let H:=q.t f;let hn:=mN (p.le.t P)<|a A B C D R;suffices hh:(#R:O)<=d*ar A B C D R+2*K by grind
 by_cases hh:1<(#R:O)
 ·by_cases U:d*ar A B C D R<#R
  ·let r:Bo A B C D R (d+jm δ) K:=λT h=>n T<|h.t H;rcases V R H<|by exact_mod_cast hh with u|u;·exact u.e p P (Q.m H) (v.m H) b U r
   ·let e:ar C D A B R=ar A B C D R:=Mc _ _;rw[<-e] at U⊢;exact u.e p P (v.m H) (Q.m H) (λR h=>by simpa[ar,Mc (wd A B _)<|wd C D _] using b R h) U<|by intro R h;simpa[ar,Mc (wd A B _)<|wd C D _] using r R h
  ·grind
 ·grind
lemma nc.Stp(h:0<δ)(p:Pai A B E)(q:Pai C D E)(s:nc A B C D E<|Lo δ)(n:N)(H:δ<=d)(P:1<=d+n*jm δ):Bo A B C D E d<|2^n:=by induction n generalizing d with
 |zero=>simp at P;intro R e;linarith[mulR P<|a A B C D R,(by
  rcases la _<|wd C D R with h|h;·exact (p.m e).q.t (by rw[sq];exact mulL h (z ..))
  ·exact (q.m e).q.t (by rw[sq];exact mulR h (z ..)):(#R:O)<=ar A B C D R)] |succ n ih=>rw[pW];apply s.G h H zB p q;grind[ih<|H.t<|AR (JP h).le]
variable{X Y:α->O}{a b w ε:O}{N:N0}
def TH(A:α->β)(E:FS α)(X Y:α->O)(ε):=∀i∈E,∀j∈E,A i=A j->|Y i-Y j|<=ε*|X i-X j|
def OR(C D:α->β)(E:FS α)(Y:α->O):Prop:=∀t:O,∃c f:β->O,∀i∈E,(Y i<t->c (C i)<f (D i))/\(t<Y i->f (D i)<c (C i))
lemma TH.m(h:TH A E X Y ε)(s:S⊆E):TH A S X Y ε:=λi H j J=>h i (s H) j<|s J
lemma OR.m(h:OR C D E Y)(hs:S⊆E):OR C D S Y:=λt=>let⟨c,f,hf⟩:=h t;by tauto
lemma M(h:TH A E X Y ε)(p:0<=ε)(W:ε*(b-a)<w)(x:∀i∈E,∀j∈E,|X i-X j|<=b-a){i j}(H:i∈E)(J:j∈E)(e:A i=A j):Y i-Y j<w:=(LA _).tl<|(h i H j J e).tl<|(mulL (x i H j J) p).tl W
lemma KV(K:0<=r)(n:1<=(N:O)*r)(a:0<=ε)(he:ε*(N+(2:O))<1)(q:TH A E X Y ε)(b:TH B E X Y ε)(d:Pai C D E)(o:OR C D E Y) {i j}(v:i∈E)(J:j∈E)(Q:Y i<Y j) (x:∀s∈E,∀t∈E,|X s-X t|<=Y j-Y i):Spt A B C D E r:=by
 let w:=(Y j-Y i)/(N+(2:O));let W:0<w:=DV (du.2 Q) zL;let heq:Y j-Y i=(N+(2:O))*w:=(dc _ zL).s;let u:ε*(Y j-Y i)<w:=ze;let⟨l,L,U,g⟩:∃l:O,Y i+w<=l/\l+w<=Y j-w/\(#(E.filter λi=>l<Y i/\Y i<l+w):O)<=r*#E:=(by
  let L (n:N0):=Y i+(n+(1:O))*w;let U (n:N0):=E.filter λi=>L n<Y i/\Y i<L n+w;let hh{m n}(hmn:m<n):L m+w<=L n:=by
   let hl:(m:O)+1<=n:=by exact_mod_cast hmn
   nlinarith
  let d:∀{m n},m<n->Disjoint (U m) (U n):=by intro m n hm;apply kt.2;grind
  let D:(↑(jN N):cN N0).PairwiseDisjoint U:=by
   intro m _ n _ e;rcases lt_or_gt_of_ne e with h|h;·exact d h
   ·grind
  let t:∑i∈jN N,(#(U i):O)<=∑_∈jN N,r*#E:=by rw[sK,Cd,nE,<-mA];exact(show∑i∈jN N,(#(U i):O)<=#E by exact_mod_cast by rw[<-kv D];apply CL;grind).t<|lu (CN _) n
  let hn':0<N:=by by_contra! h;norm_num[Nat.eq_zero_of_le_zero h] at n
  let⟨i,p,h⟩:=kU zG t;let hi':(i:O)+1<=N:=by exact_mod_cast kk.1 p
  refine⟨L i,?_,?_,h⟩;·nlinarith
  ·grind);let S:=E.filter λs=>Y s<=l;let T:=E.filter λt=>l+w<=Y t;let H:S⊆E:=fb _ _;let p:T⊆E:=fb _ _;let G{P:α->β}(h:TH P E X Y ε):iZ P S+iZ P T<=iZ P E:=by apply (let y:=H;let I:=p;λ(hx:∀i∈S,∀j∈T,P i≠P j)=>by let c:=CL<|union_subset (kN P y)<|kN P I;rw[card_union_of_disjoint<|kt.2<|by grind] at c;unfold iZ;exact_mod_cast c);intro s V t k F;linarith only[M h a u x (p k) (H V) F.s,(mf.1 V).2,(mf.1 k).2]
 refine⟨S,H,T,p,?_,?_,⟨i,v,?_⟩,⟨j,J,?_⟩,?_⟩
 ·let e:(#E:O)<=#S+(#T:O)+#(E.filter λi=>l<Y i/\Y i<l+w):=by exact_mod_cast(CL zG).t<|(j7 _ _).t<|Na (j7 S T) _
  exact e.t<|by gcongr;exact g.t<|mulL d.q K
 ·unfold wd;linarith only[G q,G b]
 ·intro z Z h;exact mf.2 ⟨Z,by linarith only[L,M q a u x Z v h]⟩
 ·intro z Z h;exact mf.2 ⟨Z,by linarith only[U,M q a u x J Z h.s]⟩
 ·let⟨c,f,F⟩:=o<|l+w/2;exact⟨c,f,λs h=>(F s<|H h).1<|by linarith only[W,(mf.1 h).2],λt h=>(F t<|p h).2<|by linarith only[W,(mf.1 h).2]⟩
end
variable{X Y:α->O}{a b w ε δ:O}{N:N0}
abbrev xN(X:α->O)(n):=(let⟨i,H,h⟩:=E.bY X n;let⟨j,J,k⟩:=E.a0 X n;⟨i,H,j,J,zG⟩:∃i∈E,∃j∈E,∀s∈E,∀t∈E,|X s-X t|<=X j-X i)
lemma dI(h:1<#E)(H:qM (λi=>(X i,Y i)) ↑E)(hx:∀i∈E,∀j∈E,|X i-X j|<=b-a)(hy:∀i∈E,∀j∈E,|Y i-Y j|<=b-a):a<b:=by by_contra! h';exact h.neG<|kM.2<|λi p j P=>H p P zG
structure GR(A B C D:α->β)(E:FS α)(X Y:α->O)(ε:O):Prop where
 s:qM (λi=>(X i,Y i)) ↑E
 G:Pai A B E
 F:Pai C D E
 t:TH A E X Y ε
 h:TH B E X Y ε
 y:TH C E Y X ε
 o:TH D E Y X ε
 c:OR C D E Y
 k:OR A B E X
abbrev GR.n(p:GR A B C D E X Y ε)(Q)(u:1<=(N:O)*r)(a)(e):=(by
 intro R H h;let U:=p.s.mono<|coe_subset.2 H;let n:=jY.1<|Nat.zero_lt_of_lt h;let⟨i,P,j,J,v⟩:=xN X n;let⟨k,K,l,L,V⟩:=xN Y n;rcases la (X j-X i)<|Y l-Y k with q|q
 ·let x s S t T:=(v s S t T).t q;exact .inl<|KV Q u a e (p.t.m H) (p.h.m H) (p.F.m H) (p.c.m H) K L (dI h U x V) x
 ·let y s S t T:=(V s S t T).t q;exact .inr<|KV Q u a e (p.y.m H) (p.o.m H) (p.G.m H) (p.k.m H) P J (dI h U v y) y:nc A B C D E r)
def Fo(A:α->β)(E:FS α)(X Y:α->O)(u a:β->O)(ε):=∀i∈E,Y i=u (A i)*X i+a (A i)/\|u<|A i|<=ε
lemma Fo.t{u a}(h:Fo A E X Y u a ε):TH A E X Y ε:=λi H j J e=>by rw[(h i H).1,(h j J).1,<-e,add_sub_add_right_eq_sub,<-Ml,Am];exact mulR (h i H).2<|An _
lemma Fo.o{u a}(h:Fo A E X Y u a ε)(b:Fo B E X Y u a ε)(o:(∀i∈E,u (A i)<u (B i))\/∀i∈E,u (B i)<u (A i)):OR A B E X:=by
 intro t;let f (z:β):=u z*t+a z;let H (i)(hi:i∈E):f (B i)-f (A i)=(u (B i)-u (A i))*(t-X i):=by grind[(h i hi).1,(b i hi).1]
 rcases o with o|o
 ·refine⟨f,f,λi hi=>?_⟩;let U:=du.2<|o i hi;constructor;·exact λe=>du.1 zX
  ·exact λe=>ju.1<|by rw[H i hi];nlinarith
 ·refine⟨λz=>-f z,λz=>-f z,λi hi=>?_⟩;let U:=ju.2<|o i hi;constructor;·exact λe=>js<|ju.1<|by rw[H i hi];nlinarith
  ·exact λe=>js<|du.1<|by rw[H i hi];nlinarith
lemma Qj(d)(hδ:0<d):∃ε:O,0<ε/\∃N:N0,∀n:N0,N<=n->∀(A B C D:α->β)(E:FS α)(X Y:α->O),GR A B C D E X Y ε->iZ A E<=n->iZ B E<=n->iZ C E<=n->iZ D E<=n->(#E:O)<d*(n:O)^2:=by
 let⟨ε,e,K,k,g⟩:=(λd (h:0<d)=>(by
  let⟨K,k,P⟩:∃K:O,1<=K/\∀(A B C D:α->β)(E:FS α),Pai A B E->Pai C D E->nc A B C D E (Lo d)->Bo A B C D E d K:=let⟨n,H⟩:=Eg<|1/jm d;⟨2^n,zB,λ_ _ _ _ _ q Q s=>s.Stp h q Q n LR<|xO ((DI<|JP h).1 H) h⟩;let r:0<Lo d:=by unfold Lo;bound
  let⟨N,u⟩:=Eg<|1/Lo d;let ε:=1/(2*(N+(2:O)));let a:0<ε:=zB;exact⟨ε,a,K,k,λ_ _ _ _ E _ _ p=>P _ _ _ _ _ p.G p.F (p.n r.le ((DI r).1 u).le a.le zG) E uI⟩:∃ε:O,0<ε/\∃K:O,1<=K/\∀(A B C D:α->β)(E:FS α)(X Y:α->O),GR A B C D E X Y ε->(#E:O)<=d*ar A B C D E+K)) (d/8) zL;let⟨N,p⟩:=Eg<|K/(d/2);refine⟨ε,e,N,?_⟩;intro n P A B C D E X Y q Q u U v;let H:=(DI zL).1<|p.te<|Cl.2 P;let t:=jv (show(1:O)<=n by exact_mod_cast (Nat.succ_le_of_lt (by exact_mod_cast (pos_of_mul_pos_left ((d1.te k).trans H) zL)))) (show 2≠(0:N0) by decide);let x:ar A B C D E<=(n+(n:O))*(n+(n:O)):=MM (Aa Q u) (Aa U v) (z _ _ _) zL;grind[g A B C D E X Y q,mulR t zL,mulL x zL]
end
variable{A B C D:E2->E2}{E R S T:FS E2}{n:N}{d δ η ε p q t K:O}
structure Br where
 l:FS E2
 X:E2->O
 Y:E2->O
 m:E2->O
 h:E2->O
 G:qM (λi=>(m i,h i)) ↑l
namespace Br
variable{P:Br}
def LN(P:Br)(E:FS E2)(A:E2->E2):=∀i∈E,A i∈P.l/\P.Y i=P.m (A i)*P.X i+P.h (A i)
def Si(P:Br)(E:FS E2):Prop:=qM (λi=>(P.X i,P.Y i)) ↑E
def Bf(P:Br)(E:FS E2)(A B:E2->E2):=∀i∈E,P.m (A i)<P.m (B i)
structure Mk(P:Br)(E:FS E2)(A B C D:E2->E2):Prop where
 s:P.Si E
 a:P.LN E A
 b:P.LN E B
 c:P.LN E C
 d:P.LN E D
 g:P.Bf E A B
 o:P.Bf E B C
 y:P.Bf E C D
lemma LN.m(h:P.LN E A)(s:S⊆E):P.LN S A:=λi H=>h i<|s H
lemma Bf.m(h:P.Bf E A B)(s:S⊆E):P.Bf S A B:=λi H=>h i<|s H
lemma Bf.s(h:P.Bf E A B)(k:P.Bf E B C):P.Bf E A C:=λi H=>(h i H).trans<|k i H
abbrev Mk.m(h:P.Mk E A B C D)(s):=(⟨h.s.mono zG,h.a.m s,h.b.m s,h.c.m s,h.d.m s,h.g.m s,h.o.m s,h.y.m s⟩:P.Mk S A B C D)
end Br
end
section
variable{A B C D:E2->E2}{E R S T:FS E2}{n:N}{d δ η ε p q t K:O}
namespace Br
variable{P:Br}
lemma e{α β:Type*}{A}{E:FS α}{L:FS β}(h:∀i∈E,A i∈L):iZ A E<=#L:=Cl.2<|CL<|by grind
abbrev LN.bound(h:P.LN E A):=e<|λi H=>(h i H).1
lemma Si.a(s:P.Si E)(p:P.LN E A)(Q:P.LN E B)(h:P.Bf E A B):Pai A B E:=by intro i H j J u;let e:A i=A j:=cA lg u;let q:B i=B j:=cA k9 u;let a:=(p j J).2;let b:=(Q j J).2;rw[<-e] at a;rw[<-q] at b;let x:P.X i=P.X j:=ue (SZ.2 (h i H).ne) (by grind[(p i H).2,(Q i H).2]);exact s H J<|k7 x<|show P.Y i=P.Y j by rw[(p i H).2,x,<-a]
def f(P:Br):Br where l:=P.l;X i:=-P.X i;Y:=P.Y;m i:=-P.m i;h:=P.h;G:=λi H j J e=>P.G H J<|k7 (jw<|cA lg e)<|show P.h i=P.h j from cA k9 e
lemma LN.r(h:P.LN E A):P.f.LN E A:=λi H=>by simpa[Br.f,neg_mul_neg] using h i H
lemma Bf.r(h:P.Bf E A B):P.f.Bf E B A:=λi H=>js<|h i H
lemma Mk.r(h:P.Mk E A B C D):P.f.Mk E D C B A:=⟨λi H j J e=>h.s H J<|k7 (jw<|cA lg e)<|show P.Y i=P.Y j from cA k9 e,h.d.r,h.c.r,h.b.r,h.a.r,h.y.r,h.o.r,h.g.r⟩
def v(P:Br)(A B C D:E2->E2)(i):=(P.m (B i)-P.m (A i))*(P.m (D i)-P.m (C i))/((P.m (C i)-P.m (A i))*(P.m (D i)-P.m (B i)))
end Br
end
section
variable{α β:Type*}
section
variable{A B C D:α->β}{E R S T:FS α}{d g K r:O}
section
variable{f g:β->O}{n:N}{δ:O}
def MY(n:N)(δ)(E:FS α):=δ*(n:O)^2<=#E
def Es(δ):=((δ/4)^2:O)
lemma TM(hd:0<δ):0<Es δ:=by unfold Es;bound
variable(h:MY n δ E)
include h
abbrev MY.o(hd:0<δ)(hn:0<n):=let H:=lO zL h;jY.1<|xF H
lemma MY.v(d:0<δ)(q:0<n)(Q:Pai A B E)(a:iZ A E<=n)(b:iZ B E<=n)(o:∀i∈E,f (A i)<g (B i)):∃S⊆E,MY n (Es δ) S/\∃t:O,∀i∈S,f (A i)<=t/\t<g (B i):=by
 let k:=δ*n/4;let K:0<k:=zL;let⟨R,r,V,W⟩:=LY A B E k;have N:R.Nonempty:=by
  let G:wd A B E<=n+(n:O):=Aa a b;let U:=mulL G K.le;have Z:=mN K.le<|z A B R;have L:(0:O)<#R:=by unfold MY at h;unfold k at*;nlinarith
  exact jY.1<|by exact_mod_cast L
 let⟨i,I,J⟩:=kR R (λi=>f<|A i) N;let T:=R.filter<|λj=>g (B j)<=f (A i);let t:T⊆R:=fb _ _;let M:=P (Q.m r) uI t V K.le I (λj H e k L=>by have:=o j<|r H;grind);refine⟨R\T,zG,?_,f<|A i,?_⟩
 ·let E:(#(R\T):O)+#T=#R:=by exact_mod_cast kc t
  unfold MY Es;let L:=mulL M K.le;have H:=V T t;unfold k at*;linarith
 ·grind
lemma MY.e(p:α->Prop):∃S⊆E,MY n (δ/2) S/\((∀i∈S,p i)\/∀i∈S,¬p i):=by
 by_cases hh:MY n (δ/2)<|E.filter p;·grind
 use E.filter<|λi=>¬p i,fb ..;let he:(#(E.filter p):O)+#(E.filter λi=>¬p i)=#E:=by exact_mod_cast kG p
 grind[MY]
end
variable{n:N}{δ:O}{a b c f:β->O}
def Tw(δ):=Es<|Es δ
lemma tP(d:0<δ):0<Tw δ:=TM<|TM d
end
variable{A B C D:E2->E2}{E R S T:FS E2}{n:N}{d δ η ε p q t K:O}
namespace Br
variable{P:Br}
structure Pr(P:Br)(E:FS E2)(A B C D:E2->E2):Prop where
 s:P.Si E
 a:P.LN E A
 b:P.LN E B
 c:P.LN E C
 d:P.LN E D
 o:P.Bf E A B
 J:P.Bf E C D
 g:Pai A C E
 y:Pai B C E
abbrev Pr.m(h:P.Pr E A B C D)(s):=(⟨h.s.mono zG,h.a.m s,h.b.m s,h.c.m s,h.d.m s,h.o.m s,h.J.m s,h.g.m s,h.y.m s⟩:P.Pr S A B C D)
lemma Mk.u(h:P.Mk E A B C D):P.Pr E A B C D:=⟨h.s,h.a,h.b,h.c,h.d,h.g,h.y,h.s.a h.a h.c<|h.g.s h.o,h.s.a h.b h.c h.o⟩
lemma Mk.i(h:P.Mk E A B C D):P.Pr E B C A D:=⟨h.s,h.b,h.c,h.a,h.d,h.o,h.g.s<|h.o.s h.y,(h.s.a h.a h.b h.g).s,h.u.g.s⟩
def Y'(P:Br)(p t)(i):=(P.Y i-p*P.X i)/t
def u(P:Br)(p t)(i):=(P.m i-p)/t
def w(P:Br)(p t)(i):=t/(P.m i-p)
lemma LN.H(h:P.LN E A)(e:0<ε)(T:0<t)(hu:∀i∈E,|P.m (A i)-p|<=ε^2*t):Fo A E P.X (P.Y' p<|ε*t) (P.u p<|ε*t) (λl=>P.h l/(ε*t)) ε:=by
 intro i H;constructor
 ·rw[Y',(h i H).2,u];ring
 ·rw[u,av,ao<|MP e T,Di<|MP e T];grind
lemma LN.V(h:P.LN E A)(e:0<ε)(T:0<t)(u:∀i∈E,t< |P.m (A i)-p|):Fo A E (P.Y' p<|ε*t) P.X (P.w p<|ε*t) (λl=>-P.h l/(P.m l-p)) ε:=by
 intro i H;let q:=T.trans<|u i H;constructor
 ·let hn:=f0.1 q;rw[Y',(h i H).2,w];field_simp;ring
 ·rw[w,av,ao<|MP e T,Di q];exact mulL (u i H).le e.le
abbrev Pr.G(h:P.Pr E A B C D)(e)(T)(s:∀i∈E,|P.m (A i)-p|<=ε^2*t/\|P.m (B i)-p|<=ε^2*t/\t< |P.m (C i)-p|/\t< |P.m (D i)-p|)(o):=(by
 let a:=h.a.H e T<|λi H=>(s i H).1;let b:=h.b.H e T<|λi H=>(s i H).2.1;let c:=h.c.V e T<|λi H=>(s i H).2.2.1;let f:=h.d.V e T<|λi H=>(s i H).2.2.2;use ?_,h.s.a h.a h.b h.o,h.s.a h.c h.d h.J,a.t,b.t,c.t,f.t,c.o f o,a.o b (.inl ?_)
 ·intro i H j J q;let Q:P.X i=P.X j:=cA lg q;let u:P.Y' p (ε*t) i=P.Y' p (ε*t) j:=cA k9 q;rw[Y',Y',Q,jr (MP e T).bW] at u;exact h.s H J zG
 ·exact λi H=>div_lt_div_of_pos_right (xS<|h.o i H)<|MP e T:GR A B C D E P.X (P.Y' p<|ε*t) ε)
def Ga(P:Br)(A B:E2->E2)(i):=P.m (B i)-P.m (A i)
def W(P:Br)(A B C D)(η p t)(i):=p-t<=P.m (A i)/\P.m (C i)<=p+t/\η*t<=P.Ga A B i/\η*t<=P.Ga B C i/\η*t<=P.Ga C D i
def wt(δ):=Tw<|Es δ/2
lemma wp(d:0<δ):0<wt δ:=tP<|Hp<|TM d
def z(P:Br)(n:N)(ε δ:O):Prop:=∀(A B C D:E2->E2)(E:FS E2)(X Y:E2->O),GR A B C D E X Y ε->iZ A E<=n->iZ B E<=n->iZ C E<=n->iZ D E<=n->(#E:O)<δ*(n:O)^2
lemma k(h:P.Pr E A B C D)(d:0<δ)(n:0<#P.l)(m:MY #P.l δ E) (z:∀i∈E,∀p,P.m (A i)<=p->p<P.m (B i)->P.Ga A B i<=|P.m (C i)-p|/\|P.m (C i)-p|<=2*|P.m (D i)-p|) (e:0<ε)(u:0<η)(v:η<=1/2)(w:η<=ε^2/2)(L:P.z #P.l ε (wt δ/2)):∃S⊆E,MY #P.l (wt δ) S/\∃p t:R0,0<t/\∀i∈S,P.m (A i)<=p/\p<P.m (B i)/\η^2/2*t<=P.Ga A B i/\P.Ga A B i<=t/\|P.m (C i)-p|<=t:=by
 let⟨U,q,M,p,F⟩:=m.v (f:=P.m) d n (h.s.a h.a h.b h.o) h.a.bound h.b.bound h.o;let a:=λi=>|P.m i-p|;let r:=λi=>uP (a<|A i)<|a<|B i;have Z(i)(H:i∈U):0<r i/\r i<=P.Ga A B i/\P.Ga A B i<=2*r i/\P.Ga A B i<=a (C i)/\a (C i)<=2*a (D i):=by let⟨b,c⟩:=F i H;let J:=z i (q H) _ b c;unfold r a Ga at*;grind
 let⟨V,b,W,Y⟩:=M.e<|λi=>r i<η*a (C i);let⟨k,X,G⟩:∃k:R0,(∀i∈V,r i<k*a (C i))/\(k=η\/k=2/\∀i∈V,η*a (C i)<=r i):=by
  rcases Y with y|y;·exact⟨η,y,.inl rfl⟩
  ·exact⟨2,λi H=>by have:=Z i<|b H;grind,.inr ⟨rfl,λi H=>lN<|y i H⟩⟩
 let N:=h.m<|b.t q;let⟨U',b',M',x,c⟩:=W.v (f:=a) (g:=λi=>k*a i) (Hp<|TM d) n N.g N.a.bound N.c.bound (λi H=>(Lx ..).tl<|X i H);let j:=N.m b';let⟨S,s,J,y,C'⟩:=M'.v (f:=a) (g:=λi=>k*a i) (TM<|Hp<|TM d) n j.y j.b.bound j.c.bound (λi H=>(le_max_right ..).tl<|X i<|b' H);let l:=s.t b';let Q:=l.t b;let H:=Q.t q;let t:=uP x y;have T (i)(I:i∈S):r i<=t/\t<k*a (C i):=⟨max_le_max (c _<|s I).1 (C' _ I).1,iu (c _<|s I).2 (C' _ I).2⟩;let⟨i,I⟩:=J.o (wp d) n;let t0:=(Z i<|Q I).1.te (T i I).1;rcases G with rfl|⟨rfl,Y⟩
 ·let B':=t/(2*k);let P0:0<B':=zL;let⟨S',s',J',O⟩:=J.e<|λi=>P.w p (ε*B') (C i)<P.w p (ε*B') (D i);let R:=s'.t H;let a':=h.m R;have D':GR A B C D S' P.X (P.Y' p<|ε*B') ε:=by
   refine a'.G e P0 ?_ ?_
   ·intro i I;let⟨r,Cq⟩:=T i<|s' I;let Y:=(Z i<|Q<|s' I).2.2.2.2;have B0:t<=ε^2*B':=by unfold B';rw[<-Md,Li zL];grind[mulR w t0.le]
    have L':2*B'<a (C i):=by unfold B';rw[<-Md,DI zL];grind
    change a _<=_/\a _<=_/\_<a _/\_<a _;grind
   ·rcases O with o|o;·exact .inl o
    exact .inr<|λi I=>d6 (lN<|o i I)<|λx=>by rw[Br.w,Br.w,DQ,DQ] at x;exact(h.J i<|R I).ne<|fj.1<|jx<|ue (MP e P0).bW x.s
  exact False.elim<|(L _ _ _ _ _ _ _ D' a'.a.bound a'.b.bound a'.c.bound a'.d.bound).neG J'
 ·refine⟨S,H,J,p,t/η,zL,?_⟩;intro i I;let⟨x,y⟩:=F i<|Q I;let⟨r,Cq⟩:=T i I;let Y':=Y i<|l I;let N:=Z i<|Q I;rw[show η^2/2*(t/η)=η*t/2 by field_simp];exact⟨x,y,by grind[mulL Cq.le u.le],(Li u).2<|by grind[mulR v<|N.1.le.t N.2.1],(Li u).2<|by grind⟩
lemma UN(h:P.Mk E A B C D)(d:0<δ)(n:0<#P.l)(m:MY #P.l δ E) (z:∀i∈E,P.Ga A B i<=P.Ga C D i)(e:0<ε)(u:0<η)(v:η<=1/2)(w:η<=ε^2/2)(L:P.z #P.l ε (wt (δ/2)/2)):∃S⊆E,MY #P.l (wt<|δ/2) S/\∃p t:O,0<t/\∀i∈S,P.W A B C D (η^2/2) p t i:=by
 let⟨U,q,M,J⟩:=m.e<|λi=>P.Ga A B i<=P.Ga B C i;let H:=h.m q;rcases J with o|o
 ·let⟨S,s,V,p,t,T,Q⟩:=k H.u (Hp d) n M (by intro i I p a b;have:=o i I;have:=H.y i I;unfold Ga at*;grind) e u v w L;exact⟨S,s.t q,V,p,t,T,λi I=>by have:=z i<|q<|s I;have:=o i<|s I;have:=Q i I;unfold W Ga at*;grind⟩
 ·let⟨S,s,V,p,t,T,Q⟩:=k H.i (Hp d) n M (by intro i I p a b;have:=z i<|q I;have:=o i I;unfold Ga at*;grind) e u v w L;exact⟨S,s.t q,V,p,t,T,λi I=>by have:=z i<|q<|s I;have:=o i<|s I;have:=Q i I;unfold W Ga at*;grind⟩
def x(P:Br)(p:O){t:O}(ht:0<t):Br where
 l:=P.l.filter λi=>t<=P.m i-p;X i:=p*P.X i-P.Y i;Y i:=t*P.X i;m i:=-t/(P.m i-p);h i:=-t*P.h i/(P.m i-p);G:=by intro i q j J e;let q:=(mf.1 q).1;let⟨J,H⟩:=mf.1 J;let M:-t/(P.m i-p)=-t/(P.m j-p):=cA lg e;let heq:=fj.1<|jx<|ue (jy.2 ht.bW) M;let Q:-t*P.h i/(P.m i-p)=-t*P.h j/(P.m j-p):=cA k9 e;rw[heq,jr (ht.te H).bW] at Q;exact P.G q J<|k7 heq<|ue (jy.2 ht.bW) Q
lemma i(P:Br)(p)(T:0<t):#(P.x p T).l<=#P.l:=kV ..
lemma Si.c(h:P.Si E)(p)(T:0<t):(P.x p T).Si E:=λi hi j hj e=>have hy:p*P.X i-P.Y i=p*P.X j-P.Y j:=cA lg e;let hh:=ue T.bW<|cA k9 e;zD
lemma LN.c(h:P.LN E A)(T:0<t)(a:∀i∈E,t<=P.m (A i)-p):(P.x p T).LN E A:=λi H=>⟨mf.2 ⟨(h i H).1,a i H⟩,by simp[Br.x,(h i H).2];grind⟩
def F(η:O):=η/(3*(3+η))
lemma gP(e:0<η):0<F η:=by unfold F;bound
lemma gI{z w:O}(e:0<η)(ht:0<t)(hz:0<z)(hu:z<=3*t)(hw:z+η*t<=w):F η<=-t/w- -t/z:=by have:0<z+η*t:=zL;calc F η=η*t^2/(3*t*((3+η)*t)):=by unfold F;field_simp
      _<=η*t^2/(z*(z+η*t)):=by bound
      _=-t/(z+η*t)- -t/z:=by field_simp;ring
      _<=-t/w- -t/z:=by simp only[en];bound
structure Gp(P:Br)(E:FS E2)(A B C D:E2->E2)(d:O):Prop where
 b:∀i∈P.l,|P.m i|<=1
 o:∀i∈E,d<=P.Ga A B i
 c:∀i∈E,d<=P.Ga B C i
 g:∀i∈E,d<=P.Ga C D i
lemma Mk.change(h:P.Mk E A B C D)(e:0<η)(T:0<t)(U:∀i∈E,P.W A B C D η p t i):let Q:=P.x (p-2*t) T;Q.Mk E A B C D/\Q.Gp E A B C D (F η):=by
 let s:=p-2*t;have r(i)(I:i∈E):t<=P.m (A i)-s/\P.m (C i)-s<=3*t/\η*t<=P.Ga A B i/\η*t<=P.Ga B C i/\η*t<=P.Ga C D i:=by have:=U i I;unfold W at*;grind
 let a i I:=(r i I).1;let b i I:=a i I|>.t (jz (h.g i I).le s);let c i I:=b i I|>.t (jz (h.o i I).le s);let d i I:=c i I|>.t (jz (h.y i I).le s);have g:(P.x s T).Gp E A B C D<|F η:=by
  refine⟨λi h=>let H:=(mf.1 h).2;by simp[x,av,eI,ao<|T.te H,ao T];bound,?_,?_,?_⟩;·intro i I;let Z:=r i I;let V:=(h.g.s h.o) i I;apply gI e T (T.te<|a i I) zG;unfold Ga at Z;grind
  ·intro i I;let Z:=r i I;let V:=h.o i I;apply gI e T (T.te<|b i I) zG;unfold Ga at Z;grind
  ·intro i I;let Z:=r i I;apply gI e T (T.te<|c i I) Z.2.1;unfold Ga at Z;grind
 let m:=gP e;exact⟨⟨h.s.c _ T,h.a.c T a,h.b.c T b,h.c.c T c,h.d.c T d,λi hi=>du.1<|m.te<|g.o i hi,λi hi=>du.1<|m.te<|g.c i hi,λi hi=>du.1<|m.te<|g.g i hi⟩,g⟩
def Ar(P:Br)(E:FS E2)(A B:E2->E2)(d):=∀i∈E,∀j∈E,d<=P.m (B j)-P.m (A i)
section
variable(h:P.Ar E A B d)
include h
lemma Ar.m(s:S⊆E):P.Ar S A B d:=λi H j J=>h i (s H) j<|s J
lemma Ar.e(b:P.Bf E B C):P.Ar E A C d:=λi H j J=>by grind[h i H j J,b j J]
abbrev Ar.a{i j}(H)(J):=show d<=|_|from(h i H j J).t<|LA _
abbrev Ar.r{i j}(H)(J):=(by rw[aC];exact h.a H J:d<=|P.m (A i)-P.m (B j)|)
end
abbrev Si.s(h:P.Si E)(p:P.LN E A)(b:P.LN E B)(o:P.Bf E A B)(D:0<δ)(hg:0<d)(q:0<n)(c:#P.l<=n)(m:MY n δ E)(Q:∀i∈E,d<=P.Ga A B i):=show∃S⊆E,_/\P.Ar S A B (d/2) by
 let H (i)(hi:i∈E):P.m (A i)+d/2<P.m (B i):=by grind[Ga]
 let⟨S,s,u,x,hx⟩:=m.v (f:=λa=>P.m a+d/2) D q (h.a p b o) (p.bound.t<|Cl.2 c) (b.bound.t<|Cl.2 c) H;use S,s,u,λi hi j hj=>zG
abbrev Mk.G(h:P.Mk E A B C D)(H:0<δ)(g:0<d)(p:0<n)(c:#P.l<=n)(m:MY n δ E)(q:P.Gp E A B C D d):=show∃S⊆E,MY n _ S/\P.Ar S A B _/\P.Ar S B C _/\P.Ar S C D _ from let⟨U,Q,K,a⟩:=h.s.s h.a h.b h.g H g p c m q.o;let u:=h.m Q;let⟨V,w,t,b⟩:=u.s.s u.b u.c u.o (TM H) g p c K<|λi W=>q.c i<|Q W;let v:=u.m w;let⟨S,s,T,k⟩:=v.s.s v.c v.d v.y (tP H) g p c t<|λi W=>q.g i<|Q<|w W;⟨S,zA,T,a.m<|s.t w,b.m s,k⟩
def j(P:Br)(E:FS E2)(A B C D:E2->E2):FA where o:=P.l;c:=E;g i:=![A i,D i,B i,C i]
def Mk.V(h:P.Mk E A B C D):ng<|P.j E A B C D where
 m:=P.m;h:=P.h;X i:=(P.X i,P.Y i);J:=P.G;Mq:=h.s;Mj:=by
  intro i H j;fin_cases j;·exact(h.a i H).1
  ·exact(h.d i H).1
  ·exact(h.b i H).1
  ·exact(h.c i H).1
 tH:=by
  intro i H j;fin_cases j;·exact(h.a i H).2
  ·exact(h.d i H).2
  ·exact(h.b i H).2
  ·exact(h.c i H).2
abbrev Mk.M(h:P.Mk E A B C D)(Q:∀i∈P.l,|P.m i|<=1)(a:P.Ar ..)(b:P.Ar ..)(c:P.Ar E C D d):=(by
 use Q;let p:=a.e h.o;let had:=p.e h.y;let q:=b.e h.y;intro i H j J r s hr;fin_cases r<;>fin_cases s;·grind
 ·exact had.r H J
 ·exact a.r H J
 ·exact p.r H J
 ·exact had.a J H
 ·grind
 ·exact q.a J H
 ·exact c.a J H
 ·exact a.a J H
 ·exact q.r H J
 ·grind
 ·exact b.r H J
 ·exact p.a J H
 ·exact c.r H J
 ·exact b.a J H
 ·grind:h.V.t 1 d)
lemma rm{a b c d:O}(D:a<d):(b-a)/(d-a)*(1-(c-a)/(d-a))/((c-a)/(d-a)*(1-(b-a)/(d-a)))=(b-a)*(d-c)/((c-a)*(d-b)):=let hn:=(du.2 D).bW;let u (x:O):1-(x-a)/(d-a)=(d-x)/(d-a):=zG;by rw[u,u];field_simp
lemma Mk.e(h:P.Mk E A B C D){i}(H:i∈E):h.V.y i=P.v A B C D i:=rm<|(h.g.s<|h.o.s h.y) i H
lemma Mk.k(h:P.Mk E A B C D):(#E:O)<=(#P.l:O)^2:=by rw[sq];exact(h.s.a h.a h.b h.g).bound.t (MM h.a.bound h.b.bound (H ..)<|CN _)
end Br
end
end Bands
namespace Pl
open Bands
variable{P:FS E2}{L:jA O E2}{a b c d z:E2}{t u v:O}
def SP(t:R)(a:E2):R:=a 0+t*a 1
lemma n(x:a 0=b 0)(y:a 1=b 1):a=b:=by
 ext i;fin_cases i;·grind
 ·grind
abbrev y(h:SP t a=SP t b)(y):=(n (by rwa[SP,SP,y,add_left_inj] at h) y:a=b)
lemma e(P:FS E2):∃t:R,qM (SP t) ↑P:=by
 let⟨t,T⟩:=u8<|(P×ˢ P).image<|λz=>(z.2 0-z.1 0)/(z.1 1-z.2 1);use t;intro a A b B h;by_cases e:a 1=b 1;·exact y h e
 exact False.elim<|T<|mG.2 ⟨(a,b),kW.2 ⟨A,B⟩,(dQ<|SZ.2 e).2<|by unfold SP at h;linarith⟩
def K(P:FS E2)(t:R):Br where l:=P;X i:=i 0;Y i:=i 1;m:=SP t;h i:=i 1;G:=by exact λi _ j _ e=>y (cA lg e)<|cA k9 e
lemma r(h:IsLine L):Collinear R (L:cN E2):=collinear_iff_finrank_le_one.2<|lq h
abbrev q(h)(A:a∈L)(B:b∈L)(n):=(by
 apply ly;·exact λp P=>(r h).mem_affineSpan_of_mem_of_ne A B P n
 ·apply affineSpan_le.2;intro x X;rcases Set.mem_insert_iff.1 X with rfl|X;·exact A
  ·exact(Set.mem_singleton_iff.1 X).s▸B:L=line[R,a,b])
lemma f(n:a≠b):IsLine line[R,a,b]:=by rw[IsLine,direction_affineSpan,vectorSpan_pair];exact finrank_span_singleton<|vsub_ne_zero.2 n
lemma F(t u)(a b):SP t (tw a b u)=(1-u)*SP t a+u*SP t b:=by rw[s9];simp[SP];ring
lemma S(u:R)(a b:E2):tw a b u 1=(1-u)*a 1+u*b 1:=by simp[s9]
def o(t)(z a:E2):=z 1=SP t a*z 0+a 1
lemma D(A:o t z a)(B:o t z b)(u:R):o t z<|tw a b u:=by unfold o at*;rw[F,S];grind
lemma k(ha:o t z a)(hb:o t z b)(e:SP t a=SP t b):a=b:=by unfold o at*;apply y e;grind
def rN(t)(L:jA R E2)(z):=∀c,c∈L↔o t z c
abbrev rN.e(h)(A:a∈L)(B:b∈L)(n:_≠_):=(by
 let x:=(b 1-a 1)/(SP t a-SP t b);let z:E2:=WithLp.toLp 2 ![x,SP t a*x+a 1];let H:o t z a:=rfl;let p:o t z b:=by change SP t a*x+a 1=SP t b*x+b 1;let hh:x*(SP t a-SP t b)=b 1-a 1:=divC _<|SZ.2 n;linarith
 rw[q h A B zG];exact⟨z,λc=>(by
  rw[jB];constructor
  ·rintro⟨u,rfl⟩;exact D H p u
  intro C;let u:=(SP t c-SP t a)/(SP t b-SP t a);use u,k (D H p u) C ?_;rw[F];grind)⟩:∃z,rN t L z)
end Pl
namespace Count
def GQ(P:FS E2)(L:jA R E2):N:=#(P.filter (.∈L))
def IU(P):=({L:jA R E2|IsLine L/\3<GQ P L}.ncard:N)
def xC(P):=(sSup {m|∃L,IsLine L/\m<=GQ P L}:N)
abbrev xf(P)(m):=(by
 let B:c0<|{n|∃L,IsLine L/\n<=GQ P L}:=⟨#P,(by rintro n⟨L,-,hn⟩;exact hn.t (kV ..))⟩;constructor;·exact λM=>let⟨L,l,c⟩:=ou (by let⟨a,b,A⟩:=exists_pair_ne E2;exact⟨0,_,Pl.f A,nZ _⟩) B;⟨L,l,M.t c⟩
 ·exact λh=>cU B h:m<=xC P↔∃L,IsLine L/\m<=GQ P L)
end Count
namespace Pl
open Bands
variable{P:FS E2}{L:jA O E2}{a b c d z:E2}{t u v:O}
variable{E:FS E2}{F:FS<|jA O E2}{p:O->Prop}
def h(P:FS E2):=show FS _ from(P×ˢ P).image<|λx=>line[R,x.1,x.2]
end Pl
end FL
section
open FL.Count
namespace FL.Pl
open Bands
variable{P:FS E2}{L:jA O E2}{a b c d z:E2}{t u v:O}
def J(P):=({L|IsLine L/\3<GQ P L}:cN<|jA R E2)
abbrev g(P):=((h P).a6.subset λL l=>let⟨a,A,b,B,n⟩:=one_lt_card.1 (show 1<#(P.filter (.∈L)) from (by decide:1<3).trans l.2);let⟨H,Y⟩:=mf.1 A;let⟨Q,Z⟩:=mf.1 B;mG.2 ⟨(a,b),mm.2 ⟨H,Q⟩,(q l.1 Y Z n).s⟩:(J P).Finite)
lemma B(P:FS E2){t:R}(T:qM (SP t) ↑P):∃E:FS E2,#E=IU P/\∃A B C D,(K P t).Mk E A B C D:=by
 let W0:=λz=>∃a b c d,(a∈P/\o t z a)/\(b∈P/\o t z b)/\(c∈P/\o t z c)/\(d∈P/\o t z d)/\SP t a<SP t b/\SP t b<SP t c/\SP t c<SP t d;let Q (L)(h:L∈J P):∃z,rN t L z/\W0 z:=by
  let⟨a,b,c,d,A,B,C,D,q,Q,U⟩:∃a b c d,(a∈P/\a∈L)/\(b∈P/\b∈L)/\(c∈P/\c∈L)/\(d∈P/\d∈L)/\SP t a<SP t b/\SP t b<SP t c/\SP t c<SP t d:=by let S:=P.filter (.∈L);let V:=S.image<|SP t;let⟨W,w,e⟩:=kX (show 4<=#V by rw[show V=S.image (SP t) from rfl,j4<|T.mono zG];exact h.2);have k (i:F4):∃a,(a∈P/\a∈L)/\SP t a=(W.orderEmbOfFin e) i:=let⟨a,A,p⟩:=mG.1<|w<|orderEmbOfFin_mem W e i;⟨a,mf.1 A,p⟩;choose x hx using k;let s:d8<|λi=>SP t<|x i:=λi j hij=>zX;exact⟨x 0,x 1,x 2,x 3,(hx _).1,(hx _).1,(hx _).1,(hx _).1,s zF,s zF,s<|show(2:F4)<3 by simp⟩
  let⟨z,Z⟩:=rN.e h.1 A.2 B.2 q.ne;exact⟨z,Z,a,b,c,d,⟨A.1,(Z _).1 A.2⟩,⟨B.1,(Z _).1 B.2⟩,⟨C.1,(Z _).1 C.2⟩,⟨D.1,(Z _).1 D.2⟩,q,Q,U⟩
 let F:=(g P).toFinset;choose! f hf using Q;have U:qM f ↑F:=by intro L l M m e;let y:=(hf L<|(g P).bQ.1 l).1;rw[e] at y;exact AffineSubspace.ext λc=>(y c).trans<|((hf M<|(g P).bQ.1 m).1 c).symm
 refine⟨F.image f,(j4 U).t (qP _<|g P).s,?_⟩;let W:∀z∈F.image f,W0 z:=by intro i h;obtain⟨L,l,rfl⟩:=mG.1 h;exact(hf L<|(g P).bQ.1 l).2
 unfold W0 at W;choose! A B C D hg using W;exact⟨A,B,C,D,⟨λi _ j _ e=>n (cA lg e)<|cA k9 e,λi H=>(hg i H).1,λi H=>(hg i H).2.1,λi H=>(hg i H).2.2.1,λi H=>(hg i H).2.2.2.1,λi H=>(hg i H).2.2.2.2.1,λi H=>(hg i H).2.2.2.2.2.1,λi H=>(hg i H).2.2.2.2.2.2⟩⟩
def Sparse:Prop:=∀K:N,∀d:R,0<d->∀ᶠ n:N in aT,∀P:FS E2,#P=n->xC P<=K->(IU P:R)<d*(n:R)^2
end FL.Pl
end
section
open scoped Pointwise
namespace FL.Additive
variable{G:Type*}[jd G][er G]{X Y Z A B:FS G}{n k:N}{ε γ δ K:O}
def o(X Y Z:FS G):=(X×ˢ Y).filter λz=>z.1+z.2∈Z
def r(X Z:FS G)(y):=X.filter λx=>x+y∈Z
def c(Y Z:FS G)(x u):=Y.filter λy=>x+y∈Z/\u+y∈Z
def p(Y Z)(γ)(x u:G):=(#(c Y Z x u):R)<γ
def w(Y Z)(γ)(B:FS G):=(B×ˢ B).filter λz=>p Y Z γ z.1 z.2
lemma v(X Y Z:FS G)(H:0<=γ):∑y∈Y,(#(w Y Z γ<|r X Z y):R)<=γ*(#X:R)^2:=by
 let W (y:G):=(X×ˢ X).filter λz=>y∈c Y Z z.1 z.2/\p Y Z γ z.1 z.2;let hw (y)(hy:y∈Y):w Y Z γ (r X Z y)=W y:=by grind[w,r,c]
 have hs:∑y∈Y,#(W y)=∑z∈X×ˢ X,#(Y.filter λy=>y∈c Y Z z.1 z.2/\p Y Z γ z.1 z.2):=by unfold W;simp only[kY];exact ka
 rw[show∑y∈Y,(#(w Y Z γ<|r X Z y):R)=∑z∈X×ˢ X,(#(Y.filter λy=>y∈c Y Z z.1 z.2/\p Y Z γ z.1 z.2):R) by simp_rw[<-oa];aesop];refine Ln (su (g:=λ_=>γ) ?_) ?_
 ·intro z _;by_cases h:p Y Z γ z.1 z.2
  ·exact Ln (Cl.2<|CL zG)
   <|lF h
  ·simpa[h] using H
 ·rw[sK,nE,Cr,cM];grind
abbrev T{η}(hε:0<ε)(hη:0<η)(hγ:0<γ)(t:γ<ε*η)(p)(x:#X<=n)(P:#Y<=n)(d:2*ε*(n:R)^2<=#(o X Y Z)):=(by
 by_contra! h;let hn':0<(n:R):=xF p;let b (y:G)(_:y∈Y):η*n*(#(r X Z y):R)<=η*ε*(n:R)^2+(#(w Y Z (γ*n)<|r X Z y):R):=by
  let s:r X Z y⊆X:=fb _ _;rcases lt_or_ge (#(r X Z y):R)<|ε*n with l|l
  ·let q:=mulL l.le (show 0<=η*(n:R) by positivity);nlinarith
  ·let q:=mulL (show(#(r X Z y):R)<=n by exact_mod_cast(CL s).t x)
    (show 0<=η*(n:R) by positivity);linarith[h (r X Z y) s l,show 0<=η*ε*(n:R)^2 by positivity]
 let s:=su b;rw[<-Mu,λX Y Z=>(by exact_mod_cast(by unfold r o;simp only[kY,kZ];exact ka):∑y∈Y,(#(r X Z y):R)=#(o X Y Z)),Sa,sK,nE] at s;let ha:=mulL d (show 0<=η*(n:R) by positivity);let hc:=(v X Y Z<|show 0<=γ*n by positivity).t<|mulL (show (#X:R)^2<=(n:R)^2 by gcongr) zL;let he:=mulR (show(#Y:R)<=n by exact xF P)
  (show 0<=η*ε*(n:R)^2 by positivity);let hf:=e7 t (show 0<(n:R)^3 by positivity);linarith:∃B⊆X,ε*n<=#B/\(#(w Y Z (γ*n) B):R)<=η*(n:R)^2)
def M(Y Z)(γ)(B:FS G)(x):=B.filter<|p Y Z γ x
def W(Y Z)(γ)(B:FS G):=B.filter λx=>(#(M Y Z γ B x):R)<=#B/4
lemma j(hc:(#(w Y Z γ B):R)<=(#B:R)^2/16):(#B:R)/2<=#(W Y Z γ B):=by
 let H (x:G)(hx:x∈B):(#B:R)/4<=#(M Y Z γ B x)+if x∈W Y Z γ B then(#B:R)/4 else 0:=by grind[W]
 let s:=su H;let t:B.filter (.∈W Y Z γ B)=W Y Z γ B:=by ext;simp[W]
 rw[sK,nE,Sa,<-oa,show∑x∈B,#(M Y Z γ B x)=#(w Y Z γ B) by simp only[M,w,kY,kZ],<-sf,t,sK,nE] at s;nlinarith
def q(Y Z)(γ)(B:FS G)(x u):=B\(M Y Z γ B x∪M Y Z γ B u)
def m(Y Z)(γ)(B)(x u:G):=(q Y Z γ B x u).sigma<|λz=>c Y Z x z×ˢ c Y Z u z
def F(t:G×G×G×G):=t.1-t.2.1+t.2.2.1-t.2.2.2
def l(x u:G)(q:Σ _:G,G×G):G×G×G×G:=(x+q.2.1,q.1+q.2.1,q.1+q.2.2,u+q.2.2)
lemma D(G:0<=γ)(e:A=W Y Z γ B):(#(A-A):R)*((#B:R)/2*γ^2)<=(#Z:R)^4:=by
 let T:=Z×ˢ Z×ˢ Z×ˢ Z;let s:∑d∈A-A,#(T.filter λt=>F t=d)<=#T:=by rw[k1];grind
 rw[<-nE,<-sK];refine Ln (su (g:=λd=>(#(T.filter λt=>F t=d):R)) ?_) ?_
 ·intro d D;obtain⟨x,X,u,U,rfl⟩:=k0.1 D;rw[e] at X U;exact(show(#B:R)/2*γ^2<=#(m Y Z γ B x u) from by
   rw[m,kJ,oa];refine Ln (mulR (show (#B:R)/2<=#(q Y Z γ B x u) by
    let S:=M Y Z γ B x;let T:=M Y Z γ B u;let ht:(#B:R)<=#(q Y Z γ B x u)+((#(M Y Z γ B x):R)+#(M Y Z γ B u)):=by exact_mod_cast(by calc _<=#(B\(S∪T)∪(S∪T)):=CL zF
        _<=_:=(j7 _ _).t<|nA (j7 _ _) _)
    linarith[(mf.1 X).2,(mf.1 U).2])<|sN γ) ?_;rw[<-nE,<-sK];refine su λz H=>?_;let⟨b,p⟩:=kg.1 H;rw[Cr,cM,sq];exact MM (lN<|λh=>p<|j6.2<|Or.inl<|mf.2 ⟨b,h⟩) (lN<|λh=>p<|j6.2<|Or.inr<|mf.2 ⟨b,h⟩) G zL).t<|Cl.2<|cI (l x u) (by rintro⟨z,y,v⟩ h;let⟨_,p⟩:=kK.1 h;let⟨P,V⟩:=kW.1 p;let⟨a,b⟩:=(mf.1 P).2;let⟨c,D⟩:=(mf.1 V).2;exact mf.2 ⟨kW.2 ⟨a,kW.2 ⟨b,kW.2 ⟨D,c⟩⟩⟩,by simp only[F,l];abel⟩) (show Ij<|l x u from by rintro⟨z,y,v⟩⟨z',y',v'⟩ h;simp[l,uU,add_right_inj] at h;grind).injOn
 ·rw[<-oa];apply Ln<|Cl.2 s;unfold T;simp only[Cr,cM];grind
lemma V(r s)(hr:0<r)(hs:0<s)(h:0<n)(hz:#Z<=n)(ha:r*n<=(#A:R))(hb:r*n<=(#B:R)/2)(e:A=W Y Z (s*n) B):(#(A-A):R)<=1/(r^2*s^2)*(#A:R):=by apply lr _ (show 0<r*n*(s*n)^2 by bound);refine(Ln (by gcongr)<|(D zB e).t<|show (#Z:R)^4<=(n:R)^4 by gcongr).t ?_;calc _=1/(r^2*s^2)*(r*n)*(r*n*(s*n)^2):=by field_simp
  _<=_:=by gcongr
def e(δ:R):=uP 1<|1/((δ/4)^2*((δ/4)^3/4)^2)
abbrev S(a)(k:1<=K)(h:(#(A-A):R)<=K*#A)(l)(j:b9 l):=(by let n:(0:R)<#A:=zL;let p:=NNRat.cast_mono (K:=R)<|pluennecke_ruzsa_inequality_nsmul_sub a A<|j.1+1;push_cast at p;obtain⟨F,_,f,s⟩:=ruzsa_covering_add a<|p.t<|mulR ((Pw zB ((Di n).2 h) _).t<|jC k j.2) n.le;exact⟨F,Cl.1<|f.t<|lC _,λx=>let⟨t,T,u,H,U⟩:=k2.1<|s<|nsmul_mem_nsmul x.2;⟨⟨t,T⟩,by simp[<-U,af];exact H⟩⟩:∃F:FS G,#F<=⌈K^l⌉₊/\∀x:A,∃t:F,j.1•x.1-t.1∈A-A)
def J(A:FS G)(k):=∀x d:G,d≠0->∀S:FS N,(∀j∈S,x-j•d∈A)->#S<=k
lemma bD(a:A.Nonempty)(H:1<=K)(h:(#(A-A):R)<=K*#A)(t:J A k){l:N}(hl:(k:R)*K^5<l):#A<=⌈K^l⌉₊^l:=by
 by_contra! hsize;let⟨d,D,p⟩:∃d:G,d≠0/\∀j<l,j•d∈(2:N)•A-(2:N)•A:=by choose F hf t using S a H h l;choose f hmem using t;let⟨x,y,hne,e⟩:=qH (λx:A=>λj=>f j x) (by rw[qF,cD];simp_rw[cD];exact LL (let:=prod_le_prod' (s:=(univ:FS<|Fin l))<|λj _=>hf j;xJ this) hsize);refine⟨x.1-y.1,SZ.2 zG,?_⟩;intro i P;let j:b9 l:=⟨i,P⟩;let Y:=hmem j y;rw[<-CF e j] at Y;rw[Ss];let X:=hmem j x;let⟨a,h,b,B,X⟩:=k0.1 X;let⟨c,C,d,D,Y⟩:=k0.1 Y;rw[two_nsmul];refine k0.2 ⟨_,k2.2 ⟨_,h,_,D,rfl⟩,_,k2.2 ⟨_,C,_,B,rfl⟩,?_⟩;grind
 let n:(0:R)<#A:=zL;let hh:(#A:R)*l<=(k:R)*#((3:N)•A-(2:N)•A):=by exact_mod_cast (by
  have ht (t:G×N)(ht:t∈A×ˢ jN l):t.1+t.2•d∈(3:N)•A-(2:N)•A:=by let⟨t,hj⟩:=kW.1 ht;let⟨u,hu,v,hv,he⟩:=k0.1<|p _<|kk.1 hj;rw[show(3:N)•A=(2:N)•A+A from succ_nsmul A 2];exact k0.2 ⟨_,k2.2 ⟨_,hu,_,t,rfl⟩,_,hv,by rw[<-he];abel⟩
  have hh:=Rm ht k<|λx _=>(by
   let T:=(A×ˢ jN l).filter<|λt=>t.1+t.2•d=x;have he:qM k9 (T:cN<|G×N):=by rintro⟨a,j⟩ h⟨b,i⟩ h' (hij:j=i);grind
   change#T<=k;rw[<-j4 he];apply t x d D _;intro j hj;aesop);simp_all)
 let g:=NNRat.cast_mono (K:=R)
 <|pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub a A 3 2;push_cast at g;let hu:=g.t<|mulR (Pw zL ((Di n).2 h) 5) n.le;nlinarith
lemma Dh(k)(d:0<δ):∀ᶠ n:N0 in aT,∀{G:Type*}[jd G][er G](X Y Z:FS G),#X<=n->#Y<=n->#Z<=n->J X k->(#(o X Y Z):R)<δ*(n:R)^2:=by
 let⟨l,q⟩:=Eg<|(k:R)*e δ^5;let b:=⌈e δ^l⌉₊^l;let⟨N,Q⟩:=Eg<|(b:R)/(δ/4);refine o1.2 ⟨N+1,?_⟩;intro n hn G _ _ X Y Z x y z t;by_contra! h;let H:0<n:=zR;let⟨A,u,L,p⟩:∃A⊆X,δ/4*n<=(#A:R)/\(#(A-A):R)<=e δ*#A:=by
  let⟨B,U,a,v⟩:∃B⊆X,δ/4*n<=#(W Y Z ((δ/4)^3/4*n) B)/\δ/4*n<=(#B:R)/2:=(by
   let r:=δ/4;let⟨B,b,H,c⟩:=T (ε:=2*r) (η:=r^2/4) (γ:=r^3/4) zL zL zL (by nlinarith[show 0<r^3 by positivity]) H x y (zG:2*(2*r)*(n:R)^2<=(o X Y Z).card);grind[j,Pw zL H 2]);exact⟨_,(fb _ _).t U,a,(V (δ/4) _ zL zL H z a v rfl).t<|mulR (lX _ _) zF⟩
 let hn'':=H;let P:(N:R)<=n:=by exact_mod_cast zR
 let hc:=(DI zL).1<|Q.te P;linarith[show(#A:R)<=b by exact xF<|bD (card_pos.1<|Nat.cast_pos.1<|(show 0<δ/4*n by positivity).te L) (Lx _ _) p (λx d D S hs=>t x d D S zG) q]
end FL.Additive
end
section
open FL.Count
section
open scoped Pointwise
namespace FL.Hm
open FL.Additive
abbrev V:=R×E2
def pt(x:V):E2:=x.1⁻¹•x.2
def Rp(w:R)(p:E2):V:=(w,w•p)
section
variable{a b c d:V}
section
variable{s t:O}{P:FS E2}{X:FS V}{k:N}
lemma TP(S:s≠0)(p):pt (Rp s p)=p:=by simp[pt,Rp,S]
lemma Tz(ha:a.1≠0)(hb:b.1≠0)(hc:c.1≠0)(E:c=s•a+t•b):pt c∈line[R,pt a,pt b]:=by
 let he1:c.1=s*a.1+t*b.1:=by rw[E];rfl
 let e:c.2=s•a.2+t•b.2:=by rw[E];rfl
 refine jB.2 ⟨t*b.1/c.1,?_⟩;let h:(1-t*b.1/c.1)*a.1⁻¹=c.1⁻¹*s:=zG;let H:t*b.1/c.1*b.1⁻¹=c.1⁻¹*t:=by field_simp
 rw[s9,pt,pt,pt,e,g9];simp[sS,h,H]
structure Represents(P:FS E2)(X:FS V):Prop where
 u:∀x∈X,x.1≠0
 h:∀x∈X,pt x∈P
 i:qM pt ↑X
lemma JZ(t)(s)(p):t•Rp s p=Rp (t*s) p:=by simp[Rp,sS]
end
variable{ι:Type*}{x y z:ι->V}{E:FS ι}{t u:O}{k n:N}{δ:O}
def Rl(x y z:ι->V)(e)(q:R×R):=q.1≠0/\x e+q.1•y e=q.2•z e
end
variable{ι:Type*}{x y z:ι->V}{E:FS ι}{t u:O}{k n:N}{δ:O}
lemma Jo(k)(hδ:0<δ)(F:FS<|R×R):∀ᶠ n:N in aT,∀{ι:Type*}(E:FS ι)(P:FS E2)(x y z:ι->V),#(E.image x)<=n->#(E.image y)<=n->#(E.image z)<=n->Represents P (E.image x)->xC P<=k->qM (λe=>(x e,y e)) ↑E->(∀e∈E,∃q∈F,Rl x y z e q)->(#E:R)<δ*(n:R)^2:=by
 let h:=δ/(#F+1:R);let p:0<h:=by unfold h;positivity
 filter_upwards[Dh (k+1) p,eG 0] with n U Q;intro ι E P x y z X Y Z v K i w;let D (q:R×R):=E.filter<|λe=>Rl x y z e q;let d (q:R×R)(_:q∈F):(#(D q):R)<=h*(n:R)^2:=by
  let W:=(let a:=fb _ _;let A:∀e∈D q,Rl x y z e q:=λe H=>(mf.1 H).2;show#(D q)<=(o (E.image x) ((E.image y).image (q.1•.)) ((E.image z).image (q.2•.))).card by
   refine cI (λe=>(x e,q.1•y e)) ?_ ?_;·exact λe u=>let H:=a u;mf.2 ⟨zG,(A e u).2.s▸zG⟩
   ·exact λe u e' U heq=>let X:=cA lg heq;i (a u) (a U)<|k7 X<|smul_right_injective V (A _ u).1<|cA k9 heq);exact(Cl.2 W).t ((U (E.image x) _ _ X (kq.t Y) (kq.t Z) (by
   intro x d D S p;rcases le_or_gt #S 1 with m|m;·omega
   let⟨i,Q,j,J,q⟩:=one_lt_card.1 m;let f (l:N):V:=x-l•d;let g (l:N):=pt<|f l;let H:qM g ↑S:=λi Q j J e=>let U:=sub_right_inj.1<|v.i (p i Q) (p j J) e;by simp only[<-ox R,smul_left_inj D] at U;exact_mod_cast U
   let L:=line[R,g i,g j];let u:IsLine L:=Pl.f<|λe=>q<|H Q J e;let m:#S<=GQ P L:=by
    unfold GQ;refine cI g ?_ H;intro l u;let⟨s,t,e⟩:∃s t:R,x-l•d=s•(x-i•d)+t•(x-j•d):=by let t:=((l:R)-i)/((j:R)-i);let e:t*((j:R)-i)=(l:R)-i:=divC _<|SZ.2 (by exact_mod_cast q.symm);refine⟨1-t,t,?_⟩;let T:(l:R)=(1-t)*i+t*j:=zb;simp only[<-ox R];rw[T];module
    exact mf.2 ⟨v.h _<|p _ u,Tz (v.u _<|p _ Q) (v.u _<|p _ J) (v.u _<|p _ u) e⟩
   exact((xf _ _).2 ⟨L,u,m⟩).t<|K.t<|od _)).le)
 let H:E⊆F.biUnion D:=by intro e H;let⟨q,hq,hu⟩:=w _ H;aesop
 let c:(#E:R)<=∑q∈F,(#(D q):R):=by rw[<-oa];exact Cl.2<|(CL H).t kx
 let b:=c.t<|su d;rw[sK,nE] at b;let u:h*(#F+1:R)=δ:=divC _ zL;let hl:=cA (λr:R=>r*(n:R)^2) u;linarith[show 0<h*(n:R)^2 by positivity]
end FL.Hm
end
namespace FL
section
open Hm FR
def QC(L:FS E2)(m h:E2->R):=∃x y z:V,∀i∈L,∃t:R,t≠0/\Rp t i=x+m i•y+h i•z
variable{F:FA}{k:N}{a L δ:O}
structure FR.Gh.Real(P:Gh F L a)(k:N):Prop where
 l:P.K
 Cp:xC F.o<=k
 Pj:QC P.c (λi=>P.SP i 0)<|λi=>P.G i 0
def FR.PH.Real(S:PH L a δ)(k):=∀n:N,(S.pH n).Real k
abbrev cL{P R:FS E2}(h:R⊆P):=let⟨L,l,H⟩:=(xf R _).1<|i4 _;(xf P _).2 ⟨L,l,H.t<|CL<|ff _ h⟩
namespace Bands.Br
variable{P:Br}{p t:O}
structure Real(P:Br)(k:N):Prop where
 c:xC P.l<=k
 J:QC P.l P.m P.h
end Bands.Br
end
namespace Pl
open Bands
variable{P:FS E2}{L:jA O E2}{a b c d z:E2}{t u v:O}
open Asymptotics
variable{k n:N}
lemma x(K:4<=k):linesWithPointsFor k (P:cN E2)⊆J P:=λL h=>by obtain⟨⟨a,ha,b,hb,n,rfl⟩,H⟩:=h;use f n;rw[(show↑line[R,a,b]∩(P:cN E2)=(↑(P.filter (.∈line[R,a,b])):cN E2) by ext x;simp[and_comm]),qQ] at H;bound
lemma A(p:NonCollinearFor (k+1) (P:cN E2)):xC P<=k:=by by_contra! h;let⟨L,l,c⟩:=(xf P _).1 h;let⟨T,t,e⟩:=kX<|c;apply p T zG T.a6 ((qQ T).t e)<|(r l).subset<|λx X=>(mf.1<|t X).2
lemma p{S:cN N0}{u:R}(U:0<=u)(h:∀i∈S,(i:R)<=u):((sSup S:N0):R)<=u:=by
 rcases S.eq_empty_or_nonempty with s|s
 ·subst S;exact xJ U
 ·exact h _<|ou s<|let⟨N,n⟩:=Eg u;⟨N,λi H=>Cl.1<|(h i H).t n.le⟩
lemma Sparse.problem588(h:Sparse):type_of%@Erdos588.erdos_588:=by intro k K;apply isLittleO_iff.2;intro δ d;apply f1<|(by filter_upwards[h k δ d] with n H;intro S hs f hp;let t:=x (P:=f.toFinset) K;let l:=Set.ncard_le_ncard t<|g f.toFinset;rw[f.coe_toFinset] at l;exact(Cl.2 l).t (H _ (by rwa[<-qP S f])<|A<|by rwa[f.coe_toFinset]).le:∀ᶠ n:N in aT,∀S:Set E2,S.ncard=n->S.Finite->NonCollinearFor (k+1) S->((linesWithPointsFor k S).ncard:R)<=δ*(n:R)^2);intro n H;simp only[na,Ao<|CN (α:=R) _,Ao<|sN (n:R)];apply p zB;rintro _⟨S,hs,hf,hp,rfl⟩;exact H S hs hf hp
end Pl
open Hm FR
def Ec(k)(r):=∀{L a δ:R}(S:PH L a δ),S.Real k->(∀n,∀e∈(S.f n).c,(S.pH n).y e=r)->dF
def Ih{F:FA}{L a:R}(P:Gh F L a){E}(u:E⊆F.c):Gh {F with c:=E} L a:=⟨P.g,P.p,P.JQ,P.c,P.b,P.loc,P.q.mono u,λi h=>P.H i<|u h,P.G,P.SP,P.HG,P.sB,P.D,P.P,λi h=>P.u i<|u h,λi h j g=>P.Tv i (u h) j<|u g,P.JR⟩
abbrev Jb{k}(j:∀r,0<r->Ec k r)(L a){d:R}(W:0<d):=(by
 let⟨N,T,_,q⟩:=FR.No L a<|Hp W;let h:=d/2/((#T:R)+1);let H:0<h:=zL;let A (r:R):∃m:N0,∀F:FA,∀P:Gh F L a,P.Real k->0<r->(∀e∈F.c,P.y e=r)->m<=#F.o->h*(#F.o:R)^2<=#F.c->False:=by by_contra! h';let⟨S,s⟩:=Jz (L:=L) (a:=a) (fun{F}P=>P.Real k/\0<r/\∀e∈F.c,P.y e=r) H (λm=>by let⟨F,P,x,y,z,hu,hv⟩:=h' m;tauto);exact j r (s 0).2.1 S (λn=>(s n).1)<|λn=>(s n).2.2
 choose m B using A;refine⟨uP N<|T.sup m,λF P p u x y=>?_⟩;let b:=(#F.o:R)^2;let E:=λr=>F.c.filter<|λe=>P.y e=r;let V:=F.c.filter<|λe=>P.y e∉T;let v:(#V:R)<d/2*b:=by by_contra! a;let⟨e,g,z⟩:=q _ (Ih P (E:=V) (fb ..)) p.l ((Lx _ _).t x) a;exact (mf.1 g).2 z
 let U (r)(w:r∈T):(#(E r):R)<=h*b:=by by_contra! t;let⟨i,I⟩:=jY.1<|oh.1<|(mN H.le<|sN (#F.o:R)).tl t;exact B r _ (Ih P (E:=E r) (fb ..)) ⟨p.l,p.Cp,p.Pj⟩ ((u i (mf.1 I).1).b1 (mf.1 I).2) (λe g=>(mf.1 g).2) ((Finset.le_sup (f:=m) w).t<|(lX _ _).t x) t.le
 let D:F.c⊆V∪T.biUnion E:=by
  intro i w;by_cases g:P.y i∈T;·exact ur _<|j9.2 ⟨_,g,mf.2 ⟨w,rfl⟩⟩
  exact mU _<|mf.2 ⟨w,g⟩
 let Q:(#F.c:R)<=#V+∑r∈T,(#(E r):R):=by rw[<-oa];exact_mod_cast (CL D).t<|(j7 _ _).t<|nA kx _
 let J:=su U;rw[sK,nE] at J;linarith[cA (λx:R=>x*b)<|show h*((#T:R)+1)=d/2 from divC _ zL,mN H.le<|sN (#F.o:R)]:∃N:N0,∀F:FA,∀P:Gh F L a,P.Real k->(∀e∈F.c,0<P.y e)->N<=#F.o->d*(#F.o:R)^2<=#F.c->False)
section
variable{k n:N}{r L a δ:O}
namespace Bands.Br
variable{A B C D:E2->E2}{E R S T:FS E2}{d η ε:O}{P:Br}
def JV(n)(d δ)(k):=∀(P:Br),P.Real k->#P.l<=n->∀E A B C D,P.Mk E A B C D->P.Gp E A B C D d->MY n δ E->dF
lemma UW(j:∀r,0<r->Ec k r)(d p)(V:0<d)(W:0<p):∀ᶠ n:N0 in aT,JV n d p k:=by
 let q:=Es<|Tw p;let b:0<q:=TM<|tP W;let⟨N,H⟩:=Jb j (1+1) (min (d/2) 1) b;let⟨M,J⟩:=Eg<|(N:O)^2/q;refine f1 (EG<|M+1) λn U=>?_;intro P K c E A B C D h g m;let⟨S,s,t,f,F,l⟩:=h.G W V zR c m g;let u:=h.m s;let T:=u.M g.b f F l;let e:N<=#P.l:=by
  let L:(N:O)^2<=q*(n:O)^2:=by let Q:(M:O)<=n:=Cl.2 zR;linarith[(DI b).1 J,mulR (Q.t<|jv (by exact_mod_cast zR)<|show 2≠(0:N0) by simp) b.le]
  by_contra! hne;exact (L.t<|Ln t u.k).not_gt<|pow_lt_pow_left₀ (Nat.cast_lt.2 hne) (CN _) zF
 let v:=Ln (mulL (Pw (CN _) (Cl.2 c) 2) b.le) t;let G:=Hp V;exact H _ (u.V.k zl G T) (let⟨x,y,z,H⟩:=K.J;⟨u.V.S jf G T,K.c,x,y,u.V.d•z,λi Y=>let⟨w,hw,e⟩:=H _ Y;⟨w,hw,by change _=x+P.m i•y+(P.m i*0+P.h i/u.V.d)•u.V.d•z;rw[rx,za,sS,divC _ u.V.r.bW,e]⟩⟩) (by intro i I;change 0<u.V.y i;rw[u.e I];exact DV (MP (du.2<|u.g i I)<|du.2<|u.y i I)<|MP (du.2<|(u.g.s u.o) i I)<|du.2<|(u.o.s u.y) i I) e v
lemma Mk.w(h:P.Mk E A B C D)(q:P.Real k)(d:0<δ)(n:0<#P.l)(m:MY #P.l δ E) (o:∀i∈E,P.Ga A B i<=P.Ga C D i)(e:0<ε)(u:0<η)(v:η<=1/2)(w:η<=ε^2/2)(L:P.z #P.l ε (wt (δ/2)/2)) (U:JV #P.l (F<|η^2/2) (wt<|δ/2) k):False:=by let⟨S,s,M,p,t,T,g⟩:=UN h d n m o e u v w L;let⟨v,V⟩:=(h.m s).change zL T g;exact U _ (by let p:=p-2*t;let⟨x,y,z,Q⟩:=q.J;use (cL<|fb _ _).t q.c,-t•y,x+p•y,z;intro i U;let⟨H,v⟩:=mf.1 U;let⟨w,W,e⟩:=Q _ H;let u:=-t/(P.m i-p);use u*w,mz zG W;rw[<-JZ,e];let m:u*P.m i=-t+u*p:=zG;let q:(P.x p T).h i=u*P.h i:=(Dd ..).s;change _=_+u•_+_•_;rw[q,g9,g9,sS,sS,m];module) (P.i _ T) S _ _ _ _ v V M
abbrev q(W:∀d p:O,0<d->0<p->∀ᶠ n:N0 in aT,JV n d p k)(d:O)(u:0<d):=(by
 let b:=wp<|Hp<|Hp u;let⟨ε,e,N,g⟩:=Qj (α:=E2) (β:=E2) _<|Hp b;let η:=min (1/2:O)<|ε^2/2;let z:0<η:=zL;filter_upwards[W _ _ (gP (zL:0<η^2/2)) b,EG<|N+1] with n v hn;intro P Q hc E A B C D h m;subst n;let p:0<#P.l:=zR;let⟨S,s,w,t⟩:=m.e<|λi=>P.Ga A B i<=P.Ga C D i;rcases t with o|o;·exact(h.m s).w Q (Hp u) p w o e z (mL ..) (mH ..) (g #P.l zR) v
 ·exact(h.m s).r.w (let⟨x,y,z,U⟩:=Q.J;⟨Q.c,x,-y,z,by simp_all[Br.f,neg_smul,smul_neg]⟩) (Hp u) p w λi I=>by have:=o i I;simp[Ga,f] at*;grind e z (mL ..) (mH ..) (g #P.l zR) v:∀ᶠ n:N0 in aT,∀P:Br,P.Real k->#P.l=n->∀E A B C D,P.Mk E A B C D->MY n d E->False)
end Bands.Br
lemma FH(h:∀(k:N)(r:R),0<r->Ec k r):Pl.Sparse:=by
 intro k d H;filter_upwards[Bands.Br.q (Bands.Br.UW<|h k) d H] with n q;intro P Q K;by_contra! hm;let⟨t,T⟩:=Pl.e P;let⟨E,e,A,B,C,D,m⟩:=Pl.B P T;exact q _ ((by
  use K,(1,0),(0,uB 0 1),(0,uB 1 1-t•uB 0 1);intro i _;refine⟨1,Oz,k7 ?_ ?_⟩;·simp[Rp]
  apply Pl.n
  ·simp[Rp,Pl.K,Pl.SP];ring
  ·simp[Rp,Pl.K,Pl.SP])) Q E A B C D m<|by rwa[Bands.MY,e]
end
namespace FR
open Ay
variable{F:FA}{k:N}{a L δ:O}{S:PH L a δ}{St LB:Type*}{A:St->F4->LB}{X:St->O×O}{m h:LB->O}{R:LB->V}
structure Model(A:St->F4->LB)(m:LB->O)(k:N)(R:LB->V):Prop where
 u:∀i,(R i).1≠0
 iU:Ij<|pt∘R
 b:∃P:FS E2,xC P<=k/\∀i,pt (R i)∈P
 p:∀i j:F4,i≠j->Ij λe=>(A e i,A e j)
 n:∀e r,R (A e r)=(1-wG A m e r)•R (A e 0)+wG A m e r•R (A e 1)
lemma Gh.UP{P:Gh F L a}(p:P.K){e f}(E:e∈F.c)(h:f∈F.c){i j:F4}(q:i≠j)(u:DJ F i e=DJ F i f)(v:DJ F j e=DJ F j f):e=f:=by let H (z)(hz:z∈F.c)(i:F4):(P.loc z).2=P.SP (DJ F i z) 0*(P.loc z).1+P.G (DJ F i z) 0:=let⟨l,t⟩:=P.u z hz i;t.s.t (p _ l _<|P.H _ hz).2;let t:=P.p.te<|P.Tv f h f h i j q;rw[(p _ (P.u f h i).1 _<|P.H _ h).1,(p _ (P.u f h j).1 _<|P.H _ h).1] at t;let hx:(P.loc e).1=(P.loc f).1:=zG;exact P.q E h zG
lemma Bl.u(B:Bl S A X m)(s:∀n,(S.pH n).K){i j}(h:i≠j):Ij λe=>(A e i,A e j):=by intro e f heq;by_contra H;let⟨n,p,P,q,h3,h4,h5,h6⟩:=((B.j e f H).a4<|(B.c e).a4<|(B.c f).a4<|(B.T e i).a4<|(B.T e j).a4<|(B.T f i).a4<|B.T f j).ah;grind[Gh.UP]
abbrev RX(t)(x y z){u v w}(U:u∈rr A m)(V:v∈rr A m)(W:w∈rr A m)(h:∀i,R i=u i•x+v i•y+w i•z)(e)(r):=(by rw[h,h,h,wE t U,wE t V,wE t W];module:R (A e r)=(1-wG A m e r)•R (A e 0)+wG A m e r•R (A e 1))
abbrev Bl.f(B:Bl S A X m)(n)(h:Ib ..)(x y z)(f:LB->V) (F:∀l,f l=x+(S.pH n).SP (B.i l n) 0•y+(S.pH n).G (B.i l n) 0•z):=(let⟨u,U,H,M,p⟩:=h;⟨u,U,H,M,p,λl=>by rw[F,show(S.pH n).G (B.i l n) 0=B.J n l*B.scl n-B.w n l*(B.y n).1+(B.y n).2 by rw[J,divC _ (B.e _).bW,w];ring,qx,qx,show(S.pH n).SP _ 0=B.w n l from rfl];module⟩:∃b∈rr A m,(∀l,b l≠0)/\B.w n*b∈rr A m/\B.J n*b∈rr A m/\∀l,b l•f l=b l•(x+(B.y n).2•z)+(B.w n*b) l•(y-(B.y n).1•z)+(B.J n*b) l•B.scl n•z)
abbrev Bl.M[fT St][fT LB](B:Bl S A X m)(p:S.Real k)(u)(v)(g:GO A X m h)(T):=(by
 let s:=λn=>(p n).l;let l:=ej v g B.D B.w B.J B.q (B.K s u) (B.MO s u v)<|B.Rz s;let E:Uq λn=>Ij<|λi=>B.i i n:=by
  let P (i j):Uq λn=>B.i i n=B.i j n->i=j:=by
   by_cases h:i=j;·exact .fa λ_ _=>h
   ·exact(B.Spl i j h).m zG
  apply f1<|Ea.2 λi=>Ea.2<|P i;intro n w;trivial
 let⟨n,L,J,l⟩:=(l.a4<|E.a4<|Ea.2 B.bE).ah;let⟨x,y,z,P⟩:=(p n).Pj;choose t w E usingλi=>P _<|l i;let f (i:LB):=Rp (t i)<|B.i i n;let⟨b,W,q,M,Q,H⟩:=B.f n L x y z f E;let R (i:LB):=b i•f i;let K (i:LB):pt (R i)=B.i i n:=by unfold R f;rw[JZ,TP zG]
 use! R,λi=>mz (q _)<|w _,?_,(S.f n).o,(p n).Cp,?_,λ_ _ E=>B.u s E,RX T _ _ _ W M Q H
 ·intro i j h;apply J;grind
 ·intro i;rw[K];exact(S.pH n).b<|l i:∃R:LB->V,Model A m k R)
structure Sg(S:PH L a δ)(k:N)(r:O):Prop where
 P:S.Real k
 s:0<r
 y:∀n,∀e∈(S.f n).c,(S.pH n).y e=r
section
variable{r:O}
open Sw RD
variable{B:RD S}{D:S.Data}{G:SH D.t}{P:B.Ph D}{d:N}{v:B.d d}{T:Ct P G}{ν:N->N}
lemma Sg.M(H:Sg S k r)(g:Regular T v ν):Uq λn=>let w:=bV ν n
   (∃R:↥(T.e w)->V,Model (T.rol w) (T.m w) k R)/\∀e,cr (T.rol w) (T.m w) e=r:=by let s:=g.y.m UL;exact f2 g.V s.scl<|λn h p=>let a:=T.bw _ p s.e.e;⟨a.M H.P h.s.u (T.q _) h.Hu h.s.T,λe=>let⟨n,E,h⟩:=((a.c e).and<|a.d (λn=>(H.P n).l) h.s.u (T.q _) h.Hu h.s.T).exists;(h e).1.s.t<|H.y _ _ E⟩
def Fz:Prop:=∀{L a δ:O}{S:PH L a δ}{k:N}{r:O},Sg S k r->∀{B:RD S}{D:S.Data}{G:SH D.t}{P:B.Ph D}{d:N}{v:B.d d}{T:Ct P G}{ν:N->N},Regular T v ν->dF
end
namespace Infinity
section
variable{u v t x y z r:O}{a b c d:V}
section
variable(hv:v≠0)(hw:1-u≠0)(hx:x≠0)(hy:y≠0)(hz:z≠0)(hr:u*(1-v)/(v*(1-u))=r)
include hv hw hx hy hz hr
lemma g(he:(1-v)*x+v*y=0)(H:z=(1-u)*x+u*y)(h:c=(1-u)•a+u•b):x⁻¹•a+-r•y⁻¹•b=(1-r)•z⁻¹•c:=by
 let C:u*y=-r*((1-u)*x):=by grind[(dQ<|mz hv hw).1 hr]
 let p:(1-r)*z⁻¹*(1-u)=x⁻¹:=zG;let P:(1-r)*z⁻¹*u=-r*y⁻¹:=zG;rw[h,sS,sS,g9,sS,sS,p,P]
lemma first(he:y=u*x)(hh:z=v*x)(h:c=(1-u)•a+u•b)(q:d=(1-v)•a+v•b):z⁻¹•d+-r•y⁻¹•c=(1-r)•x⁻¹•b:=by
 let H:z⁻¹*(1-v)=r*y⁻¹*(1-u):=by grind[(dQ<|mz hv hw).1 hr]
 let p:z⁻¹*v=x⁻¹:=zG;let P:y⁻¹*u=x⁻¹:=zG;rw[h,q,g9,g9,sS,sS,sS,sS,H,p,P];module
end
def i:F4->F4:=![3,2,1,0]
def j:F4->F4:=![2,3,0,1]
def l:F4->F4:=![1,0,3,2]
lemma D(w):i w≠j w/\i w≠w/\j w≠w/\l w≠w:=by revert w;decide
def J(A:St->F4->LB)(y:LB->O)(w)(e):=y (A e w)=0/\∀j,j≠w->y (A e j)≠0
def SL(R:LB->V)(y:LB->O)(a):=(y a)⁻¹•R a
lemma UB(h:Model A m k R)(t:∀e,Ij<|m∘A e){y}(Y:y∈rr A m){w}{e}(P:cr A m e=r)(E:J A y w e):SL R y (A e<|i w)+-r•SL R y (A e<|j w)=(1-r)•SL R y (A e<|l w):=by
 let u:=wG A m e 2;let v:=wG A m e 3;let p:v≠0:=i9 (SZ.2<|(t e).ne (by decide:(3:F4)≠0))
  <|SZ.2<|(t e).ne (by decide:(1:F4)≠0);let W:1-u≠0:=by intro E;let U:=wM t e 2;rw[show wG A m e 2=1 from zG,om] at U;exact(t e).ne (by decide:(2:F4)≠1) zG
 let c:u*(1-v)/(v*(1-u))=r:=P;let D:(1-v)*(1-(1-u))/((1-u)*(1-(1-v)))=r:=zG;let q:y (A e 2)=(1-u)*y (A e 0)+u*y (A e 1):=by rw[wE t Y e 2];ring
 let h2:y (A e 3)=(1-v)*y (A e 0)+v*y (A e 1):=by rw[wE t Y e 3];unfold v;ring
 let d:R (A e 3)=(1-(1-v))•R (A e 1)+(1-v)•R (A e 0):=by rw[gJ,Ad];exact h.n e 3
 let V:1-(1-v)≠0:=zG;let⟨H,n⟩:=E;fin_cases w
 ·change y (A e 0)=0 at H;exact first (x:=y<|A e 1) (y:=y<|A e 2) (z:=y<|A e 3) (a:=R<|A e 0) p W zG zG zG c zG zG (h.n e 2)<|h.n e 3
 ·change y (A e 1)=0 at H;exact first (x:=y<|A e 0) (y:=y<|A e 3) (z:=y<|A e 2) (a:=R<|A e 1) W V zG (n 3 zF) (n 2 zF) D zG zG d<|by rw[gJ,Ad];exact h.n e 2
 ·change y (A e 2)=0 at H;exact g (x:=y<|A e 1) (y:=y<|A e 0) (z:=y<|A e 3) W V (n 1 zF) (n 0 zF) (n 3 zF) D zG zG d
 ·change y (A e 3)=0 at H;exact g (x:=y<|A e 0) (y:=y<|A e 1) (z:=y<|A e 2) p W (n 0 zF) (n 1 zF) (n 2 zF) c zG q<|h.n e 2
end
variable{E:FS St}{P:FS E2}{y:LB->O}{w:F4}{r:O}
lemma s{i}(Y:y i≠0):pt (SL R y i)=pt (R i):=by simp[pt,SL,sS,Y]
lemma sj(r:Model A m k R){i j}(h:y i≠0)(J:y j≠0)(e:SL R y i=SL R y j):i=j:=r.iU<|show pt _=pt _ by rw[<-s h,<-s J,e]
lemma Re(r:Model A m k R)(hp:∀i,pt (R i)∈P){f}(Y:∀e∈E,y (f e)≠0):Represents P<|E.image<|SL R y∘f:=by
 constructor
 ·intro x X;obtain⟨e,h,rfl⟩:=mG.1 X;exact mz (iz<|Y e h)<|r.u _
 ·simp_all[ca,s]
 ·intro x X z Z h;obtain⟨e,u,rfl⟩:=mG.1 X;obtain⟨g,v,rfl⟩:=mG.1 Z;simp[ca,s<|Y _ u,s<|Y _ v] at h;exact cA (SL R y)<|r.iU h
lemma n(k){r}(hr:0<r)(d:0<δ):∀ᶠ n:N in aT,∀{St LB:Type*}[fT LB](E:FS St)(A:St->F4->LB)(m:LB->O)(R:LB->V)(y:LB->O)(w:F4),qB LB<=n->Model A m k R->(∀e,Ij<|m∘A e)->y∈rr A m->(∀e,cr A m e=r)->(∀e∈E,J A y w e)->(#E:O)<δ*(n:O)^2:=by
 refine f1 (Jo k d {(-r,1-r)}) λn Q=>?_;intro St LB _ E A m R y w c h t Y G H;let⟨P,U,W⟩:=h.b;let f (z:F4)(e:St):=A e z;let b (z:F4):=(show(E.image<|SL R y∘f z).card<=qB LB from by rw[<-k3];exact kq.t<|card_le_univ _).t c;let⟨K,p,q,_⟩:=D w;refine Q E P _ _ _ (b<|i w) (b<|j w) (b<|l w) (Re h W<|λe u=>(H e u).2 _ p) U ?_ ?_;·exact λe u g v heq=>h.p _ _ K (k7 (sj h ((H _ u).2 _ p) ((H _ v).2 _ p) zG)<|sj h ((H _ u).2 _ q) ((H _ v).2 _ q)
  <|cA k9 heq)
 ·exact λe u=>⟨_,mem_singleton_self _,zG,UB h t Y (G e)<|H _ u⟩
end Infinity
end FR
end FL
end
namespace FL.FR
namespace Ay
variable{Ω:N->Type*}[∀n,fT<|Ω n][∀n,ct<|Ω n]{J:Type*}[g7 J]
lemma Jr(A:J->N->Ai Ω)(h:∀i j k,j<=k->∀n x,A i k n x->A i j n x)(Q:N->N->Prop)(u:∀j,Uq λn=>Q j n):∃w:N->N,Lf w U aT/\(Uq λn=>Q (w n) n)/\∀i,TY<|λr:Ro Ω=>(∀j,Uq λn=>A i j n<|r n)->Uq λn=>A i (w n) n<|r n:=by
 let c (i:J)(j:N):=Ax<|λn=>Fq<|A i j n;let C (i:J)(j:N):Lf (λn=>Fq<|A i j n) U<|N2<|c i j:=Im (λ_=>fN _)<|λ_=>fQ _;let m (i:J):=⨅j,c i j;let b (i:J):BddBelow<|qJ<|c i:=⟨0,by rintro _⟨j,rfl⟩;exact ge_of_tendsto' (C ..)<|λ_=>fN _⟩;let g (j:N):Uq λn=>Q j n/\∀i,m i-dY j<Fq (A i j n):=(u j).a4<|Ea.2 λi=>(C i j).ev<|lt_mem_nhds<|(f8 _<|dP j).te<|ciInf_le (b i) j;let⟨w,p,H⟩:=sw _ g;use w,p,H.m zG;intro i e he;let⟨j,v⟩:=exists_lt_of_ciInf_lt<|show⨅j,c i j< m i+e/3 from d7 _ zG;refine⟨λn x=>A i j n x/\¬A i (w n) n x,?_,?_⟩;·exact f4 H (p.ev<|EG j) ((C i j).ev<|gx v) ((dZ.cp p).ev<|gx<|show(0:R)<e/3 by bound) λn hn P ht hd=>by rw[(by unfold Fq;rw[<-Ed];grind[GE]:Fq (λx=>(A i j n) x/\¬(A i (w n) n) x)=Fq (A i j n)-Fq (A i (w n) n))];grind
 ·exact λr V q=>(V.a4<|q j).m zF
end Ay
open Ay RD Sw
variable{L a δ:O}{S:PH L a δ}{B B':RD S}{D:S.Data}{G:SH D.t}{P:B.Ph D}{d:N}{v:B.d d}{w:B'.d d}
section
variable{T:Ct P G}{ν:N->N}{k J:N}{r:O}
abbrev RW(d):=(b9 d->R)→ₗ[R] R
abbrev BB(d):=fG R<|b9 d->R
def Mx(G:SH D.t)(d):=¬∃C:RD S,∃u:C.d<|d+1,LD G C u
def BK(D)(v:B.d d)(f:RW d)(H:BB d):=(∀l,B.lV D l->f (v l)=0\/f (v l)=1)/\(∀p,B.se D p->∀i j,f (v<|B.o p i)=f (v<|B.o p j))/\(∃p,B.se D p/\f (v<|B.o p 0)=1)/\∀l,B.lV D l->f (v l)=1->v l∈H
structure MB(G:SH D.t)(v:B.d d)(f:RW d) (H:BB d):Prop where
 t:LD G B v
 q:Mx G d
 V:BK D v f H
 F:∀(C:RD S)(u:C.d d)(g:RW d)(W:BB d),LD G C u->BK D u g W->s6 R H<=s6 R W
lemma WR(h:B.G D v)(f:RW d)(p)(P:B.se D p):DT (B.SP∘B.o p) (f∘v∘B.o p)=0:=by let u:=B.SP∘B.o p;funext i;let H:=cA f (show(u 1-u i)•v _+(u i-u 0)•v _+(u 0-u 1)•v _=0 by funext j;exact CF (h p P j) i);rwa[fy,fy,Mp,Mp,Mp,fA] at H
lemma Sw.Ct.VX(T:Ct P G)(w)(h:B.G D v)(f:RW d):(λl:T.e w=>f<|v l.1)∈rr (T.rol w) (T.m w):=λe=>WR h f e.1 (T.T.1 e.2).2.1
def Bn(D)(g:B.W->R):=∀l,B.lV D l->g l=0\/g l=1
section
variable{g:B.W->O}
lemma br{x y:R}(hx:x=0\/x=1)(hy:y=0\/y=1)(h:|x-y|<1):x=y:=zD
abbrev Sw.Regular.t(h:Regular T v ν)(Q:B.Ms D<|RD.xT v g)(H:Bn D g){p}(q):=(by let O:cN<|F4->CW (d+1):={x|∀i,|(x i).1 0-g (B.o p i)|<1};let⟨Z⟩:=P.y.r;let⟨γ,G,w⟩:=T.EU h.j (h.y.m UL) Z (P.md Q) q (show fM O by unfold O;simp[Set.ofPred_forall];exact isOpen_iInter_of_finite λi=>fL zg Cc) (λi=>by change|g (B.o p i)-g (B.o p i)|<1;simp);exact⟨γ,G,f1 w<|λn W=>let⟨E,c,e⟩:=W;⟨E,c,λb u=>⟨(e b u).1,λi=>br (H _<|P.y.c (T.T.1 (e b u).1).2.1 i) (H _<|P.y.c q i)
 <|(e b u).2 i⟩⟩⟩:∃γ:R,0<γ/\∀ᶠ n:N in U,∃E:FS B.n,γ*(n:R)^2<=#E/\∀b∈E,b∈T.ks (bV ν n)/\∀i,g (B.o b i)=g (B.o p i))
lemma Sw.Regular.K(h:Regular T v ν):∃M:N,0<M/\Uq λn=>qB ↥(T.e<|bV ν n)<=M*n:=let⟨Z⟩:=P.y.r;let⟨C,c,H⟩:=(h.y.m UL).uN Z T.K;let⟨M,m⟩:=Eg C;⟨M,oh.1<|c.trans m,(f1 H (λn p=>by rw[cD];apply Ln (CL (fb ..));apply Cl (α:=R)|>.mp;rw[cM];exact p.t<|mulR m.le<|CN _))⟩
lemma SQ{γ}(hγ:0<γ){M}(hm:0<M):∃ε:R,0<ε/\∀n:N,ε*((M*n:N):R)^2=γ*(n:R)^2:=⟨γ/(M:R)^2,zB,λn=>by rw[cM,mw,<-mA,divC _ zL]⟩
lemma rC{u y}(T:Ij u)(Y:DT u y=0){i j}(hi:i≠j)(he:y i=y j)(b):y b=y i:=by let t (r:F4):=(u r-u 0)/(u 1-u 0);let hh (r):y r=y 0+t r*(y 1-y 0):=dj Y (T.ne zF) r;grind
abbrev Sw.Regular.A(h:Regular T v ν)(A:Sg S k r)(F)(W:Bn D g)(f:RW d)(q:∀p:B.n,B.se D p->∀i j,g (B.o p i)=1->(g (B.o p j)=1↔f (v<|B.o p j)=0)):=(by
 intro p K;let Q (i)(hi:g (B.o p i)=1)(j):g (B.o p j)=1:=by by_contra c;let V (b)(hch:B.se D b)(hh:∀i,g (B.o b i)=g (B.o p i)):f (v<|B.o b i)=0/\∀l,l≠i->f (v<|B.o b l)≠0:=let t:=q b hch i;let H:=(hh i).t hi;let C:=(t i H).1 H;⟨C,λl L z=>let heq:=rC (Ct.ij P b) (WR h.s.y f b hch) L (z.t C.s) j;by grind⟩;exact(by let⟨γ,G,q⟩:=h.t F W K;let⟨M,m,x⟩:=h.K;let⟨ε,Z,u⟩:=SQ G m;let⟨n,X,hh,c,⟨⟨R,y⟩,Y⟩,E,hE,U⟩:=((o6 (λn=>np n m)<|o2.aU UL).ev (Infinity.n k A.s Z)|>.and (x.a4<|h.V.a4<|(A.M h).a4 q)).ah;let w:=bV ν n;let a:=(jS:FS ↥(T.ks w)).filter<|λb=>b.1∈E;let ha:#E<=#a:=let s:E⊆a.image Subtype.val:=λe q=>mG.2 ⟨⟨e,(U _ q).1⟩,mf.2 ⟨mem_univ _,q⟩,rfl⟩;(CL s).t card_image_le;let V:=X a _ _ _ _ i hh y c.s.T (T.VX w h.s.y f) Y<|λb H=>V _ (T.T.1 b.2).2.1 (U _ (mf.1 H).2).2;rw[u] at V;exact V.neG<|hE.t<|Cl.2 ha)
 intro i j;rcases W _<|P.y.c K i with hi|hi
 ·rcases W _<|P.y.c K j with J|J;·exact hi.t J.s
  ·exact(Q j J i).t J.s
 ·exact hi.t (Q i hi j).s:∀p:B.n,B.se D p->∀i j,g (B.o p i)=g (B.o p j))
variable{f y:RW d}{H:BB d}
def CZ(v:B.d d)(f y:RW d)(l)(j):=f (v l)=1/\|y<|v l|<dY j
lemma Sf{l}{j b}(J:j<=b)(h:CZ v f y l b):CZ v f y l j:=⟨h.1,h.2.te<|pow_le_pow_of_le_one zF zW J⟩
def Tag(v:B.d d)(f y:RW d)(l):=GE<|f (v l)=1/\y (v l)=0
def Stp(v)(f y:RW d)(ν:N->N)(n)(p)(i):=GE<|CZ v f y (B.o p i)<|ν n
lemma Jx(v)(f y:RW d)(l:B.W):Tag v f y l=0\/Tag v f y l=1:=by grind[Tag,GE]
lemma Tq(v)(f y:RW d)(l:B.W):Tag v f y l=1↔f (v l)=1/\y (v l)=0:=by simp[Tag,GE]
lemma EB(v:B.d d)(f y:RW d)(h)(n:N)(p:B.n)(i:F4):|Stp v f y h n p i|<=1:=by grind[Stp,GE]
def Js(B:RD S)(v)(f y:RW d)(q:N->Ix)(ν:N->N):=∀(x:Ix)(i:F4),(∀j,Uq λn=>CZ v f y (B.o (B.ku<|q n+x) i) j)->Uq λn=>CZ v f y (B.o (B.ku<|q n+x) i)<|ν n
variable{q:N->Ix}
lemma RD.Transport.s(h:Transport B B' G q)(p:B'.n):Uq λn=>B.ku (q n+p)=B.b q p n:=by solve_by_elim[f1<|h.c p]
lemma wC(f:RW d):CT f:=zg
lemma Bt{u}{a:R}(h:Lf u U<|N2 a)(b:Uq λn=>u n=0\/u n=1):(a=0\/a=1)/\Uq λn=>u n=a:=by
 rcases qn.1 b with A|A
 ·let e:=tu h<|Tc.aw<|A.m λ_ h=>h.s;grind
 ·let e:=tu h<|Tc.aw<|A.m λ_ h=>h.s;grind
lemma RD.Transport.K(h:Transport B B' G q)(K:Lf ν U aT)(C:Js B v f y q ν)(W:Od B B' D q v w)(b:BK D v f H)(p)(i)(L:B'.lV D<|B'.o p i):Uq λn=>Stp v f y ν n (B.b q p n) i=Tag w f y (B'.o p i):=by
 let l:=B'.o p i;let T (n:N):=B.o (B.b q p n) i;let V:=(((wC y).aj _).cp<|W p i L).abs;let k:=(Bt (((wC f).aj _).cp<|W p i L)<|(h.y p i).1 L|>.m λn P=>b.1 _ P).2;by_cases t:f (w l)=1/\y (w l)=0;·exact f2 (C p i<|λj=>f3 (V.ev<|gx<|show|y<|w l|<dY j by rw[t.2,aZ];exact dP _) k (h.s p) λn P e u=>by use e.t t.1,P) (h.s p)<|λn P u=>(gO P).t (gO t).s
 ·let Q:Uq λn=>¬CZ v f y (T n) (ν n):=by
   by_cases e:f (w l)=1;·exact((dZ.cp K).eventually_lt V<|f0.2<|λh=>t ⟨e,h⟩).m λn P Q=>not_lt_of_ge P.le Q.2
   ·exact k.m λ_ P Q=>e<|P.s.t Q.1
  exact Q.m λ_ P=>(Go P).t (Go t).s
abbrev RD.LD.h(h:LD G B v)(J):=show TY<|λt:Ro _=>Wn.y J t->(Uq λn=>os S.pl B.root D.m<|_)->∃(B':RD S)(w:B'.d d),Transport B B' G _/\Od B B' D _ v w/\LD G B' w/\Cvr B B' D v w by let V:N->B.GB d:=λ_ p i=>v<|B.o p i;let⟨M,m,q⟩:=h.md.s;apply((h.root.T J).a<|(h.root.r.y.W (V:=V) J m zG).a<|h.md.r J).m;intro t⟨hs,ht,hr⟩ hi hp;let⟨B',H⟩:=hs hi hp;let⟨w,W,P⟩:=H.QG q;let c:=H.QJ (hr hi) W;use B',w,H,W,⟨H.T,H.md (V:=V) W hi ht ⟨_,m,P⟩,H.Pu W h.y,c.Sn h.Sn,H.Pg W h.c,H.Pm W h.SP⟩,c
abbrev RD.Transport.F(h:Transport B B' G q)(u:Od B B' D q v w)(b:BK D v f H):=show Bn D (f∘w)/\(∀p,B'.se D p->∀i j,f (w _)=f _)/\∀l,B'.lV D l->f (w l)=1->w l∈H by
 let T (p:B'.n)(i)(hl:B'.lV D _):=(wC f).aJ.tendsto.cp<|u p i hl;let e (l)(hl:B'.lV D l):(f (w l)=0\/f (w l)=1)/\(f (w l)=1->w l∈H):=by let p:=(B'.p l).1;let i:=(B'.p l).2;let Q:=B'.cR l;let P:=Q.s▸hl;let t:=(h.y p i).1 P;let⟨a,c⟩:=Bt (T p i P)<|t.m λ_ n=>b.1 _ n;rw[<-Q];exact⟨a,λF=>(H.a7).mem_of_tendsto (u p i P)
  <|(t.a4 c).m λ_ n=>b.2.2.2 _ n.1<|n.2.t F⟩
 exact⟨λl hl=>(e l hl).1,λp U i j=>let hl:=h.T.r.y.c U;LU (T p i<|hl i) (T p j<|hl j)
 <|((h.Oy p).1 U).m λ_ n=>b.2.1 _ n i j,zG⟩
abbrev RD.LD.F(h:LD G B v)(b:BK D v f H) (Q:N->N->Prop)(T)(y)(J):=(by let⟨z,u,P,c⟩:=(λu=>show∃z:N->N,Lf z U aT/\(Uq λn=>Q (z n) n)/\TY (λt:Ro<|Wn.F J=>Wn.y J t->Js B v f y (Wn.o J t) z) by let A (i:F4)(j:N):Ai<|Wn.F J:=λn a=>CZ v f y (B.o (B.ku<|Wn.D J n a) i) j;let⟨z,p,H,c⟩:=Jr A (λ_ _ _ h _ _=>Sf h) Q u;exact⟨z,p,H,(TY.l<|λx:Ix=>TY.l<|λi=>(c i).M<|(Wn.pl J).t x).m<|λt V q x i w=>f2 (V x i<|λj=>f2 (w j) (Wn.s J q x) λn P e=>by unfold A CM;grind) (Wn.s J q x) λn P e=>by unfold A CM at P;rwa[e] at P⟩) T;let⟨M,_,m⟩:=h.md.s;use z,P;apply((h.h J).a<|c.a<|h.root.r.y.W J zF<|SB (EB v f y z) m).m;exact λt⟨ha,hc',ht'⟩ hi he=>let⟨C,w,q,W,L,_⟩:=ha hi he;let V:=q.K u (hc' hi) W b;let⟨K,hK,Z⟩:=L.md.s;let a:0< max 1 K:=zF;⟨C,w,q,W,L,q.md (Jh W<|λp i hi=>Tc.congr'<|(V p i hi).m λ_ k=>k.s) hi ht' ⟨_,a,eB λl=>by rcases Jx w f y l with h|h<;>rw[h]<;>simp Z⟩,λi=>f2 (V C.k i<|L.root.r.y.c L.root.s i) (q.s C.k)<|λn k hq=>let h0:C.k.1=0:=rfl;by grind⟩:∃z:N->N,(Uq λn=>Q (z n) n)/\TY (λt:Ro<|Wn.F J=>Wn.y J t->(Uq λn=>os S.pl B.root D.m<|Wn.o J t n)->∃(B':RD S)(w:B'.d d),Transport B B' G (Wn.o J t)/\Od B B' D (Wn.o J t) v w/\LD G B' w/\B'.Ms D (RD.xT w<|Tag w f y)/\∀i,Uq λn=>Stp v f y z n (B.ku<|Wn.o J t n) i=Tag w f y (B'.o B'.k i)))
end
variable{f y:RW d}{H:BB d}{q:N->Ix}
lemma RD.Transport.VZ(C:Transport B B' G q)(s:Sg S k r)(V:Od B B' D q v w)(K:BK D v f H)(W:LD G B' w)(m:Mx G d)(g:B'.Ms D<|RD.xT w<|Tag w f y){i}(J:Tag w f y (B'.o B'.k i)=1):∃h:RW d,BK D w h<|H⊓m3 y:=by
 let⟨P,T,ν,z⟩:=Ol W<|W.M m;let⟨_,c,he⟩:=C.F V K;let t:Bn D _:=λl _=>Jx w f y l;let A:=z.A s g t y (λp Q a b U=>by grind[Tq]);let Z (p)(Q:B'.se D p):DT (B'.SP∘B'.o p) (Tag w f y∘B'.o p)=0:=by funext j;rw[dE,qu];grind
 let⟨h,u⟩:=(let n:=Tag w f y;show∃f:RW d,∀l,B'.lV D l->n l=f (w l) by
  let⟨θ,q⟩:=show∃θ:b9 d->R,∀l,B'.lV D l->n l=∑j,w l j*θ j by by_contra t;exact m ⟨B',xT w n,W.root,g,Jf W.y Z,Jg W.Sn t,Ep W.c,Ep W.SP⟩
  refine ⟨{ toFun:=λx=>∑j,x j*θ j
            map_add':=λx y=>by simp[AM,Sa]
            map_smul':=λr x=>by simp[Mu,mA]},q⟩);let e:=W.root.s;refine⟨h,?_,?_,⟨B'.k,e,?_⟩,?_⟩;·exact λl L=>u _ L▸(t _ L)
 ·intro p Q i j;rw[<-u _<|P.y.c Q i,<-u _<|P.y.c Q j,A _ Q i j]
 ·rw[<-u _<|P.y.c e 0,A _ e 0 i,J]
 ·intro l L U;let⟨h1,h2⟩:=(Tq w f y l).1 zG;tauto
def Ck(D:S.Data)(v:B.d d)(f y:RW d)(i:F4)(J j n:N):FS Ix:=(Bx (0,0)<|J*n).filter λx=>os S.pl B.root D.m x/\CZ v f y (B.o (B.ku x) i) j
open Average PH.Data
variable(Z:B.RT)(G)
lemma fw(i)(j)(t):Lf (λn=>Fw G j n<|S.s n^t<|B.f i n) U<|N2<|GE<|B.H G j (Z.P i t).1:=by apply(gL _).aw;filter_upwards[Z.x i t,(Z.P i t).2] with n h P;rw[<-h];exact cA GE<|propext<|and_iff_right P
def FW(i)(j)(t):=GE<|B.H G j (Z.P i t).1
end
section
variable{ν:N->N}{k J:N}{r:O}
open Average PH.Data
variable(Z:B.RT)(G)
lemma wg(c:Ce G B.root)(i):∀ᶠ j in aT,∀k:N,∑t∈DG k,FW G Z i j t<=2*dY j*(k+1):=by
 filter_upwards[(show∀ᶠ j in aT,∀k:N,∑t∈jN<|k+1,FW G Z i j (t:ZZ)<=dY j*(k+1)/\∑t∈jN<|k+1,FW G Z i j (-(t:ZZ))<=dY j*(k+1) from by
  let⟨p,m⟩:=c i.1.1 i.1.2 i.2;filter_upwards[p,m] with j h J;intro k;let e (f:N->R)(hh:𝔼 t∈jN<|k+1,f t<=dY j):∑t∈jN<|k+1,f t<=dY j*(k+1):=by rw[ee,Cd,n7,Di zL] at hh;exact hh
  constructor
  ·apply e;refine Lt (f:=λn=>shf (S.s n) (k+1) (Fw G j n)
   <|B.f i n) ?_<|h<|k+1;apply ta;intro t;simpa[FW] using fw G Z i j t
  ·apply e;refine Lt (f:=λn=>shf (S.s n)⁻¹ (k+1) (Fw G j n)
   <|B.f i n) ?_<|J<|k+1;apply ta;intro t;simpa[FW,zn,cQ] using fw G Z i j<|-(t:ZZ))] with j h;intro k;let f:=FW G Z i j;let X:=(jN<|k+1).image<|λt:N=>(t:ZZ);let Y:=(jN<|k+1).image<|λt:N=>-(t:ZZ);let H:DG k⊆X∪Y:=by
  intro t T;let⟨hl,hu⟩:=ko.1 T;rcases la 0 t with hh|hh;·apply mU;apply mG.2;exact⟨t.toNat,zG,zR⟩
  ·apply ur;apply mG.2;exact⟨(-t).toNat,zG,zR⟩
 let P (t):0<=f t:=gA _;apply(Sl H<|λt _ _=>P t).t;let e:∑t∈X∪Y,f t+∑t∈X∩Y,f t=∑t∈X,f t+∑t∈Y,f t:=sum_union_inter;let T:=jX (s:=X∩Y)<|λt _=>P t;let hx:∑t∈X,f t<=dY j*(k+1):=zD;let hy:∑t∈Y,f t<=dY j*(k+1):=zD;grind
end
variable{T:Ct P G}{ν:N->N}{k J:N}{r:O}
abbrev fX(H){K}(k)(p):=(f1 (EG<|rh p.1) λn h=>Mn.2<|bm (h.t<|np n k)<|by simpa[bV,za] using EH 0 p.1:∀ᶠ n in aT,p∈(bV H n).y B K)
lemma Ma(s:Sv P G aT<|bV ν)(p):∀ᶠ n in aT,Bz ((bV ν n).s P p)<1:=by apply f3 ((show Lf (λn:N=>P.o 0 n p.1) aT<|N2 0 by simpa[Ph.o,zero_smul,Pi.inv_apply] using(NL (R:=O)).inv_tendsto_atTop.smul_const<|P.A<|iR<|p.1-0).norm.ev<|gx<|show‖(0:Pt)‖<1/4 by simp) (fX ν (by decide:0<1) p)<|s.A 1 (1/4) zF;intro n H q a;let h:‖(bV ν n).s P p‖<=1/2:=(norm_le_norm_sub_add _ _).t<|(Aa ((nR _).t<|a.m p<|Or.inl<|Mn.1 q) H.le).t zW;rw[lJ,na,na,ey] at h;let x:=Pw (An _) h.1 2;let y:=Pw (An _) h.2 2;rw[sa] at x y;unfold Bz;linarith
lemma Sw.Ct.KP(T:Ct P G):0<T.K:=lO (SU _) T.PG
variable(h:Regular T v ν)
include h
lemma Sw.Regular.c(l):∀ᶠ n in aT,(#(T.dm (bV ν n) l):R)<=T.c*n:=by
 let⟨Z⟩:=P.y.r;let i:=B.p l;let M:=EZ L T.K T.K;filter_upwards[h.y.t.ev<|by let t:=(dZ.cm 2).mc<|(M:R)+1;rw[rx,rq] at t;exact t.ev<|gz T.Dy,h.y.t.ev
 <|wg G Z h.s.root.y.B.1 i,fX ν T.KP i.1,eG 0] with n H f q p;let d:=(λr h=>(by unfold FW;rw[gs];apply Cl.2;apply Ln _<|kq (f:=Z.P i);apply CL;intro p H;let⟨P,q⟩:=mf.1 H;let⟨n,b⟩:=mD.1 P;obtain⟨t,rfl⟩:=Ke Z q;exact mG.2 ⟨t,mf.2 ⟨tx Z r h n,b⟩,rfl⟩:(#(T.dm (bV ν n)<|B.r i):O)<=∑t∈DG<|EZ L T.K T.K*(bV ν n).R,FW G Z i (bV ν n).j t)) p q;rw[show B.r i=l from B.cR l] at d;apply(d.t<|f<|M*n).t;apply Ln _<|mulR H<|CN n;rw[cM,mA<|2*_,AM,om];exact mulL (by gcongr;exact xF p)
 <|mN zF (dP _).le
abbrev Sw.Regular.F{l}(L:B.lV D l):=show∀ᶠ n in aT,l∈_ by let i:=B.p l;exact f3 (let i:=B.p l;f2 (fX ν T.KP i.1) (h.y.t.ev<|h.s.root.r.T _) λn H p=>MA.2 ⟨L,i,B.cR l,H,p⟩) (h.c l) (Ma h.y i.1) λn a d H=>(T.j).2 ⟨a,(DU<|(bV ν n).T P ⟨i.2,B.cR l⟩).tl<|H.te T.we,λr=>d.not_gt (T.mv.1 r).2⟩
abbrev Sw.Regular.M{p}(H):=show∀ᶠ n in aT,p∈_ from f3 (fX ν T.KP p) (Ma h.y p) (Ea.2 λi=>h.F<|P.y.c H i) λn q Q a=>T.T.2 ⟨q,H,(Q.le.t T.we).t<|AR<|by unfold Sw.Mg;bound,a⟩
end FL.FR
end
namespace FL.FR
open Ay RD Sw
section
variable{L a δ:O}{S:PH L a δ}{B B':RD S}{D:S.Data}{G:SH D.t}{P:B.Ph D}{d:N}
section
variable{v:B.d d}{w:B'.d d}{T:Ct P G}{ν:N->N}{k J:N}{r:O}
open MeasureTheory
variable{ι:Type*}{F:cC ι}{Y:ι->Vw}{K:N}{u:Vw}{ε t b:O}
abbrev CQ(m):=b9 m->R
def RA(D)(v:B.d d)(i)(g:CQ d->R)(p):=if B.se D p then g<|v<|B.o p i else 0
def rM(D)(v:B.d d)(i)(g):=tM<|B.BZ<|RA D v i g
lemma wt(P:B.Ph D)(V:P.Gen v)(i:F4){g}(hg:CT g):Hm (B.BZ<|RA D v i g)<|rM D v i g:=by let⟨c,C,_⟩:=V.ks (λx=>g (x i).1) zg;rwa[rM,(by exact s4<|nm.2<|λE e=>let⟨m,hm⟩:=C.1 tX tX E e;by aesop:tM (B.BZ<|RA D v i g)=c)]
def UT{E}[cF E](g:E->R):=CT g/\∀x,0<=g x/\g x<=1
lemma JY(D:S.Data)(v:B.d d)(i:F4){g}(G:UT g)(p:B.n):0<=RA D v i g p:=by unfold RA;grind[(G.2 _).1]
abbrev Rd(D)(v)(i){g:CQ d->R}(G)(p):=(by
 apply CB zl _ p;intro a;rw[Ao<|JY D v i G a,RA];split;·exact(G.2 _).2
 ·grind:|B.BZ (RA D v i g) p|<=1)
section
variable{f y:RW d}{H:BB d}
def Lw(f y:RW d)(j)(x:CQ d):=uP 0<|min 1<|min (f x)<|2-2*|y x|/dY j
lemma lU(f y:RW d)(j):UT<|Lw f y j:=⟨let hf:=wC f;let hy:=wC y;by unfold Lw;fun_prop,λ_=>⟨Lx ..,eO zl (mL ..)⟩⟩
lemma TJ(h:MB G v f H)(i)(y)(j)(x):B.BZ (RA D v i<|Lw f y j) x<=GE (os S.pl B.root D.m x/\CZ v f y (B.o (B.ku x) i) j):=by
 by_cases a:S.A<|S.V B.root x
 ·let p:B.n:=⟨x,a⟩;let L:B.ku x=p:=Dp a;rw[L,show x=p.1 from rfl,B.ND,RA];split
  ·rename_i P;let l:=B.o p i;by_cases g:0<Lw f y j (v l)
   ·let⟨Q,u⟩:=c2.1 (c2.1<|(g4.1 g).b2<|lt_irrefl _).2;let Y:|y<|v l|<dY j:=by grind[(DI<|dP j).1<|sub_pos.1 u]
    erw[gO<|by solve_by_elim[And.intro,(B.oA D.se p).2 P,(h.V.1 l<|h.t.root.r.y.c P i).resolve_left Q.ne']];exact((lU f y j).2 _).2
   exact(lN g).t<|gA _
  ·exact gA _
 rw[BZ,eX a];exact gA _
abbrev Cg{α}(A)[DecidablePred A](X:FS α):=(by rw[gs];congr 2;ext x;simp:(#(X.filter A):R)=∑x∈X,GE (A x))
abbrev MB.M(h:MB G v f H)(s:Sg S k r)(P)(hy:¬H<=m3 y)(i)(e):=(by
 let⟨j,Z⟩:∃j:N,∀ᶠ n:N in U,(#(Ck D v f y i 1 j n):R)<ε*(n:R)^2:=by by_contra! hbad;let Q (j n:N):=ε*(n:R)^2<=(#(Ck D v f y i 1 j n):R);let W (j):Uq λn=>Q j n:=hbad j;let⟨b,u,a⟩:=h.t.F h.V Q W y 1;let E (n):=Ck D v f y i 1 (b n) n;let K:Wn.Pp 1 E:=⟨.fa λ_=>fb ..,ε,e,u⟩;let⟨t,T,A,x⟩:=K.S a;let⟨C,w,L,c,J,g,V⟩:=T A<|x.m λ_ q=>(mf.1 q).2.1;let⟨z,l⟩:=L.VZ s c h.V J h.q g<|let⟨n,q,F⟩:=(x.a4<|V i).ah;F.s.t<|gO (mf.1 q).2.2;exact(q8 zA).neG<|h.F C w z _ J l
 let g:=lU f y j;let T:=bx (Rd D v i g) (wt P (P.md h.t.md) i g.1).1;let W:4*rM D v i (Lw f y j)<=ε:=Lt (T.aU UL)<|f2 Z ((eG 0).fm UL) (λn q K=>by unfold Ck at q;rw[om,Cg] at q;rw[Di zB];exact(su<|λp _=>TJ h i y j p).t q.le);grind:∃j:N,rM D v i (Lw f y j)<=ε)
end
variable{E:Type*}
section
variable[NA E][g8 O E]{α:Type*}{X:FS α}{x:α->E}
def HS(X:FS α)(x:α->E)(M):=∀y:E→ₗ[R] R,y≠0->(#(X.filter λl=>y (x l)=0):R)<M
lemma HS.m{M N}(h:HS X x M){Z}(z:Z⊆X)(m:M<=N):HS Z x N:=λy Y=>LL (Cl.2<|CL<|ff _ z)
 <|(h y Y).te m
lemma HS.uq{M}(h:HS X x M){Z}(hz:Z⊆X)(m:M<=#Z){y:E→ₗ[R] R}(hy:∀l∈Z,y (x l)=0):y=0:=by by_contra n;exact(h y n).neG<|m.t<|Cl.2<|CL zG
variable[FD O E]
lemma Tm{Z:ι->FS α}{W:ι->α->E}{M:ι->R}(Q:∃C:R,0<C/\∀ᶠ i in F,∀l∈Z i,‖W i l‖<=C)(T:∀y:E→ₗ[R] R,y≠0->∃t:R,0<t/\∀ᶠ i in F,(#((Z i).filter λl=>|y<|W i l|<=t):R)<M i):∀ᶠ i in F,HS (Z i) (W i)<|M i:=by
 let⟨C,c,B⟩:=Q;let S:=nC (0:E→L[R] R) 1;let r (y:S):(y.1:E→ₗ[R] R)≠0:=by
  intro e;let p:y.1=0:=by ext x;exact s5 e x
  let P:=y.2;simp[S,p] at P
 choose t P p using λy:S=>T _<|r y;let A (y:S):=nQ y.1<|t y/C;let⟨I,u⟩:=(isCompact_sphere _ 1).elim_finite_subcover A (λ_=>nJ)<|λy q=>qK.2 ⟨⟨y,q⟩,nF<|DV (P _) c⟩;refine f2 B ((eF I).2<|λy _=>p y) λi U v=>?_;intro y q;let a:=mR y;let ha:a≠0:=λh=>q<|mR.map_eq_zero_iff.1 h;let b:=‖a‖⁻¹•a;let V:b∈S:=by rw[show S=nC 0 1 from rfl,Metric.mem_sphere,dz];rw[show b=‖a‖⁻¹•a from rfl,nr,na,ao zL,gK zL]
 let⟨Y,k⟩:=qK.1<|u V;let⟨m,K⟩:=qK.1 k;let e:‖b-Y.1‖*C<t Y:=(cj c).1 (by rwa[<-de]);apply LL _<|v Y m;apply Cl.2;apply CL;intro l j;let⟨H,J⟩:=mf.1 j;let z:b (W i l)=0:=by change‖a‖⁻¹*y (W i l)=0;rw[J,rx]
 let w:=(b-Y.1).a8<|W i l;rw[sub_apply,z,eJ,norm_neg,na] at w;exact mf.2 ⟨H,w.t<|(mulL (U l H)
 <|Ng _).t e.le⟩
end
abbrev LS(H:BB d):=H×R
def Ra(H:BB d):CQ d→ₗ[R] H:=(H.subtype.aq<|m4.2 H.injective_subtype).choose
lemma rO{H:BB d}(x):Ra H x.1=x:=s5 (H.subtype.aq<|m4.2 H.injective_subtype).bJ x
lemma AC{H}{x:CQ d}(X:x∈H):(Ra H x).1=x:=cA _<|rO ⟨x,X⟩
def oI(P:B.Ph D)(v:B.d d)(H:BB d)(u:Vw)(l:B.W):LS H:=(Ra H<|v l,u.c P l)
def Du(v:B.d d)(f:RW d)(X:FS ..):=X.filter λl=>f (v l)=1
variable{f:RW d}{H:BB d}
lemma KA(y:LS H→ₗ[R] R)(Y:y≠0):∃(z:RW d)(b:R),(b=0->¬H<=m3 z)/\∀(x:CQ d)(t:R),y (Ra H x,t)=z x+b*t:=by
 let z:=(y.comp<|m5 R H R).comp<|Ra H;let b:=y (0,1);let e (x:CQ d)(t:R):y (Ra H x,t)=z x+b*t:=by rw[show(Ra H x,t)=((Ra H x,0):LS H)+t•((0,1):LS H) by simp,fy,Mp,sQ,Mc t];rfl
 exact⟨z,b,λB u=>Y<|l7<|by rintro⟨x,t⟩;simpa[rO,m2.1<|u x.2,B,rq,za] using e x.1 t,e⟩
namespace Sw
open Average
lemma Wu(s:Sv P G F Y){g:Ix->R}{c a:R}(u:∀x,0<=g x)(Q:Hm g c)(A:0<a)(H:c<=a)(K n:N):∀ᶠ i in F,let w:=Y i;let r:=⌈dY n*w.R⌉₊;∀p∈Bx w.q<|K*w.R,∑x∈Bx p<|2*r,g x<=50*a*(r:O)^2:=by
 choose t h d b f using λj=>Q.2 _<|dP j;let⟨ν,_,m,q⟩:=s.j.t (λj x=>|rf g (t j) x-c|) ⟨.fa λ_ _=>An _,.fa λj=>⟨_,(b j).le,f j⟩⟩ t;let D:=dP n;filter_upwards[(m.cp s.lG).ev<|gx D,(q<|3+K).ev<|gx<|MP A<|pz D.bW,s.q] with i M U R;let w:=Y i;let r:=⌈dY n*w.R⌉₊;let k:=t<|ν w.R;let Hk:0<k:=h _;let m:dY n*w.R<=(r:O):=lC _;let l:k<=r:=by exact_mod_cast ((Di zL).1 M.le).t m
 let L:r<=w.R:=n6.2 (by simpa using mulR (dO n)<|CN w.R);intro _ _ p P;change p∈Bx w.q (K*w.R) at P;let W:=Bx p<|3*r;let T:=Bx p<|2*r;let E:∑x∈T,g x<=∑x∈W,rf g k x:=by let V:(jN k).Nonempty:=⟨0,kk.2 Hk⟩;simp only[rf,Rg,sn,if_true,<-expect_sum_comm];apply le_expect V;intro b B;apply le_expect V;intro a A;rw[HM];apply Sl _<|λ_ _ _=>u _;intro x X;simp only[T,BL,k8,l0,kk] at X A B⊢;omega
 apply E.t;let G:∑x∈W,|rf g k x-c|<=a*(r:O)^2:=(Sl (show W⊆Bx w.q ((3+K)*w.R) from λ_ v=>bm (by rw[AM];omega)<|ma v P)<|λ_ _ _=>An _).t<|((Di zL).1 U.le).t (by rw[mA,<-mw];exact mulL (Pw zL m _) A.le);let B:=bX 3 (Hk.te l) p;apply(su (s:=W)<|λx _=>sub_le_iff_le_add'.1<|LA<|rf g k x-c).t;rw[Sa,sK,nE];norm_num[Cp] at B;nlinarith only[G,mulR H<|CN (α:=O) #W,mulR B A.le]
end Sw
lemma SY{X:FS Ix}{R r J:N}{q:Ix}{a:O}(A:0<a)(L:0<r)(H:r<=R)(U:X⊆Bx q (J*R))(m:∀p∈X,(#(X∩Bx p (2*r)):O)<=a*(r:O)^2):(#X:O)<=Cp (J+1)*a*(R:O)^2:=by
 let W:=Bx q<|(J+1)*R;let F(z p:Ix):=GE<|p∈Bx z r;let f(p:Ix)(P:p∈X):(r:O)^2<=∑z∈W,F z p:=by simp only[F];have V:Bx p r⊆W.filter λz=>p∈Bx z r:=λz Q=>mf.2 ⟨bm (by rw[AM,om];omega)<|ma Q<|U P,mX.1 Q⟩;rw[<-Cg<|λz=>p∈Bx z r];apply Ln _<|Cl.2<|CL V;rw[Cx];push_cast;exact Pw zL (by linarith) _
 let g(z:Ix)(_h:z∈W):∑p∈X,F z p<=a*(r:O)^2:=by
  simp only[F];rw[<-Cg<|λp=>p∈Bx z r];let V:=X.filter λp=>p∈Bx z r;rcases V.ai with h|⟨p,h⟩;·change (#V:O)<=_;rw[h,kH,cz];positivity
  let⟨P,Q⟩:=mf.1 h;apply Ln _<|m p P;apply Cl.2;apply CL;intro x H;let⟨D,E⟩:=mf.1 H;exact mem_inter.2 ⟨D,bm (by omega)<|ma E<|mX.1 Q⟩
 let e:=su f;rw[sK,nE,ka] at e;apply lr _ (zL:0<(r:O)^2);apply(e.t<|su g).t;rw[sK,nE];nlinarith only[mulR (bX (J+1) (L.te H) q) (zL:0<=a*(r:O)^2)]
def Hv(f z:RW d)(i:b9 d)(b:R)(x:Pt):RW d:=z+b•(x.2•f-x.1•m6 i)
lemma MB.c(h:MB G v f H)(P:B.Ph D)(z:RW d)(w:b=0->¬H<=m3 z){i}(e:∀l,B.lV D l->v l i=B.SP l):∃t:R,|t|<=5/\∀x:Pt,|x.1-t|<=1->¬H<=m3 (Hv f z i b x):=by
 by_cases h0:b=0;·exact⟨0,zW,λx _=>by simpa[Hv,h0] using w h0⟩
 by_cases q:∃x:Pt,|x.1-3|<=1/\H<=m3 (Hv f z i b x)
 ·let⟨x,g,X⟩:=q;use-3,zW;intro y g' Y;let⟨p,hp,u⟩:=h.V.2.2.1;let T (j):x.2-y.2=(x.1-y.1)*B.SP (B.o p j):=by
   let K:=(h.V.2.1 p hp j 0).t u;let Q:=P.y.c hp j;let m:=h.V.2.2.2 _ Q K;let D (r)(A:H<=m3 (Hv f z i b r)):z (v<|B.o p j)+b*(r.2-r.1*B.SP (B.o p j))=0:=by let V:=m2.1<|A m;change z (v<|B.o p j)+b*(r.2*f (v<|B.o p j)-r.1*v (B.o p j) i)=0 at V;rwa[K,e _ Q,mo] at V
   let M:=ue h0<|fc<|(D x X).t (D y Y).s;linarith
  exact(Ct.ij P p).ne (by decide:(0:F4)≠1)<|ue (by linarith[c1.1 g,c1.1 g']:x.1-y.1≠0)<|(T 0).s.t<|T 1
 exact⟨3,zW,λx p A=>q ⟨x,p,A⟩⟩
lemma Sw.Sv.h(s:Sv P G F Y)(J n:N):∀ᶠ i in F,let w:=Y i;let r:=⌈dY n*w.R⌉₊;∀p∈w.y B J,∀q∈w.y B J,q.1∈Bx p.1 (2*r)->‖w.s P q-w.s P p‖<=(2+4*‖P.A.toContinuousLinearMap‖)*dY n:=by
 let m:=dP n;filter_upwards[s.q,s.c J m,(NL.cp s.lG).ev<|EG<|1/dY n] with i R D H;intro w r p u q v h;let L:0<(w.R:O):=by exact_mod_cast R
 let c:(r:O)<dY n*w.R+1:=Nat.ceil_lt_add_one zL;let e:u4 (w.w P q) (w.w P p)<=‖P.A.toContinuousLinearMap‖*(4*dY n):=by rw[de];unfold Vw.w Ph.o;rw[<-Ss,<-mS,<-iS,uu,<-Mp P.A];apply(P.A.toContinuousLinearMap.a8 _).t;apply mulL _<|Ng _;rw[nr,na,ao<|eZ.2 L,iq,Di L];apply(il.2 h).t;push_cast;change 1/dY n<=w.R at H;linarith[(Di m).1 H]
 rw[<-de];let t:=D _ u;rw[i7] at t;apply(Dt _ _ _).t;apply (Aa (D _ v)<|(Dt _ _ _).t<|Aa e t).t;exact lq zQ
section
variable(h:MB G v f H)(hS:Sg S k r)(s:Sv P G F Y)(Z:B.RT)
include h hS s Z
set_option maxHeartbeats 1000000 in
lemma MB.e(K)(i)(e:0<ε):∀ᶠ j in F,HS (Du v f<|GK (Y j) G B K i) (oI P v H<|Y j)<|ε*(Y j).R:=by
 let k:=P.md h.t.md;apply Tm
 ·let⟨C,a,c⟩:=k.m;let A:=(1+L)*Sw.rh P.A K;use uP C A,zA;exact f1 (s.OB K) λj J=>λl Q=>let⟨p,d⟩:=mf.1 Q;let q:=(ML.1 p).1;max_le_max (by change‖(Ra H<|v l).1‖<=C;rw[AC<|h.V.2.2.2 l (MA.1 q).1 d];exact(Pn a.le).2<|c l)<|(na _).trans_le<|J _ q
 intro y yN;let⟨z,b,W,U⟩:=KA y yN;let⟨j,hj⟩:=h.t.SP;let⟨t,t5,T⟩:=h.c P z W hj;let⟨J,c,C,q⟩:=s.y Z K;let u:=ε*c/(100*Cp (J+1));let a:0<u:=by unfold u Cp;positivity
 let Z:={x:Pt|x∈cB 0 (Sw.rh P.A J)/\|x.1-t|<=1};let com:cJ Z:=(iC _ _).inter_right<|je (show CT<|λx:Pt=>|x.1-t| from zg) Cc;let A:=2+4*‖P.A.toContinuousLinearMap‖;let B':=|b| *(1+L);let go:0<L:=(S.pH 0).V;let θ (x:Z):=Hv f z j b x.1;choose m M using λx:Z=>h.M hS P (T x.1 x.2.2) i a;let δ (x:Z):=dY (m x)/(2*(1+B'*(A+1)));let p (x:Z):0<δ x:=by have:=dP<|m x;unfold δ B' A;positivity
 let⟨I,X⟩:=com.elim_finite_subcover (λx:Z=>nQ x.1<|δ x) (λ_=>nJ)<|λx H=>qK.2 ⟨⟨x,H⟩,nF<|p _⟩;let⟨n,O⟩:=(show∀ᶠ n in aT,∀x∈I,dY n<δ x from (eF I).2 λx _=>dZ.ev<|gx<|p x).ah;let E:=dP n;use dY n,E;let w (x:Z):=Lw f (θ x)<|m x;let Q (x:Z):=Sw.Wu s (λp=>by rw[BZ];split;exact JY D v i (lU f (θ x)<|m x) _;exact LR) (wt P k i (lU f (θ x)<|m x).1) a (M x) J n;filter_upwards[s.q,s.M J,s.h J n,q 1 zo LR,(eF I).2<|λx _=>Q x] with l Hp uy N uq uu;let R:=Y l;let Fr:=(Du v f<|GK R G B K i).filter λx=>|y<|oI P v H R x|<=dY n;let V:=(R.y B J).filter λp=>B.se D p/\B.o p i∈Fr/\|(R.s P p).1-t|<=1;let lb:(#Fr:R0)*(c*R.R)<=#V:=by let h:qT (λp=>B.o p i) ↑V ↑Fr:=λ_ x=>(mf.1 x).2.2.1;rw[cq h,oa,<-nE,<-sK];apply su;intro x hx;let⟨E,M⟩:=ML.1 (mf.1 (mf.1 hx).1).1;let⟨W,N,U,T⟩:=uq x E t t5;rw[mo] at U;apply U.t;apply Cl.2;apply CL;intro p P;let⟨u,v,w⟩:=T p P;let m:B.o p i=x:=M▸B.ir v;exact mf.2 ⟨mf.2 ⟨(mf.1<|N P).1,u,m.s▸hx,w⟩,m⟩
 let r:=⌈dY n*R.R⌉₊;let g:0<(R.R:R0):=by exact_mod_cast Hp
 let U':V.image po⊆Bx R.q (J*R.R):=by intro b h;let⟨p,h,r⟩:=mG.1 h;exact r▸Mn.1 (mf.1 h).1
 let dn:=SY (zL:0<50*u) (show 0<r by exact oo.2 zL) (n6.2<|by simpa using mulR (dO n) g.le) U';suffices T:∀p∈V.image po,(#(V.image po∩Bx p (2*r)):R0)<=50*u*(r:R0)^2 by
  let W:=dn T;rw[kr _ pr] at W;let f:Cp (J+1)*(50*u)=ε*c/2:=by
   have hc:0<Cp (J+1):=by unfold Cp;positivity
   unfold u;field_simp;ring
  rw[f] at W;apply eM _ (zL:0<=c*R.R);apply LL<|lb.t W;nlinarith only[(zL:0<ε*c*(R.R:R0)^2)]
 intro p hp;obtain⟨p,pv,rfl⟩:=mG.1 hp;let Pp:=(mf.1 pv).1;let up:=(mf.1 pv).2.2.2;let⟨x,hx⟩:=qK.1<|X<|show R.s P p∈Z from⟨mB.2<|(dz _).b3<|uy _ Pp,up⟩;let⟨hi,v'⟩:=qK.1 hx;let v':=nj.1 v';let o:=O x hi;apply Ln _<|uu x hi _<|Mn.1 Pp;have V1:∀q∈V.image po∩Bx p.1 (2*r),B.BZ (RA D v i<|w x) q=1:=by
  intro q qh;let⟨qv,Q⟩:=mem_inter.1 qh;obtain⟨q,qV,rfl⟩:=mG.1 qv;let⟨Qq,Qv⟩:=mf.1 qV;let⟨sz,qm,_⟩:=Qv;let g:=B.o q i;let⟨hx,hh⟩:=mf.1 qm;let⟨_,u⟩:=mf.1 hx;let e:=R.T P<|B.iA q i;let J:=N p Pp q Qq Q;rw[<-de] at J;let k:‖R.s P q-x.1‖<=(A+1)*δ x:=by rw[<-de];exact(Dt _ _ _).t<|(Aa J v'.le).t<|by rw[AM A,om];exact Aa (mulL o.le zL) LR
  let w0:θ x (v g)=y (oI P v H R g)+b*(B.SP g*((R.s P q).1-x.1.1)-((R.s P q).2-x.1.2)):=by change z (v g)+b*(x.1.2*f (v g)-x.1.1*v g j)=_;rw[oI,U,u,hj _<|P.y.c sz i,e];ring
  have K:2*|θ x<|v g|/dY (m x)<=1:=by apply(gH<|dP _).2;rw[w0];apply(mulL (aA ..) (zL:0<=(2:R0))).t;rw[Am];apply(mulL (Aa hh (mulL ((AS ..).t (Aa ((Am ..).b3<|MM (B.sB g) ((JA _).t k) (An _) go.le)<|(Um _).t k))<|An _)) (zL:0<=(2:R0))).t;have e:δ x*(2*(1+B'*(A+1)))=dY (m x):=divC _ zL;unfold B' at e;linarith only[e,o]
  rw[B.ND,RA,ip sz];change Lw f (θ x) (m x) (v g)=1;have w1:f (v g)=1:=u;rw[Lw,w1,min_eq_left<|show 1<=2-2*|θ x<|v g|/dY (m x) by linarith only[K],min_self,e8 zl]
 have H:=Sl (inter_subset_right (s₁:=V.image po) (s₂:=Bx p.1<|2*r)) (λz _ _=>show 0<=B.BZ (RA D v i<|w x) z by rw[BZ];split;exact JY D v i (lU _ _ _) _;exact LR);rw[Sc rfl V1,sK,nE,mo] at H;exact H
lemma MB.y(K)(he:0<ε):∀ᶠ j in F,HS (Du v f<|(Y j).A G B K) (oI P v H<|Y j)<|ε*(Y j).R:=by
 filter_upwards[Ea.2<|λi=>h.e hS s Z K i<|show 0<ε/4 by bound] with j J;intro y p;let X:=(Du v f<|(Y j).A G B K).filter λl=>y (oI P v H (Y j) l)=0;let t (i:F4):(#(rl B X i):O)<ε/4*(Y j).R:=by apply LL _<|J i y p;exact Cl.2<|CL<|λl L=>let⟨q,Q⟩:=Mr.1 L;let⟨u,U⟩:=mf.1 q;let⟨V,w⟩:=mf.1 u;mf.2 ⟨mf.2 ⟨ML.2 ⟨V,Q⟩,w⟩,U⟩
 let W:=sum_lt_sum_of_nonempty jU<|λi _=>t i;let c:=Sw.rU X<|λ_=>(1:O);simp at W c;grind
end
def gb(P:B.Ph D)(v:B.d d)(H:BB d)(l:B.W):LS H:=(Ra H<|v l,P.s l)
def bH(H:BB d)(i j:b9 d)(a b c:R):LS H→ₗ[R] LS H where
 toFun x:=(x.1,x.2*c-x.1.1 i*a+x.1.1 j*b);map_add' x y:=by simp_all;grind
 map_smul' t x:=by simp_all;grind
end
variable{St LB:Type*}{A:St->F4->LB}{X:St->O×O}{m h:LB->O}{E:Type*}[jd E][jb O E]
structure Slice(A:St->F4->LB) where
 c:LB->Prop
 y:∀e i j,c (A e i)->c (A e j)
namespace Slice
variable(s:Slice A)
abbrev l:={l//s.c l}
abbrev M:={e//s.c<|A e 0}
def r(e:s.M)(i:F4):s.l:=⟨A e.1 i,s.y e.1 0 i e.2⟩
def x(g:s.l->R)(l):=if h:s.c l then g ⟨l,h⟩ else 0
lemma o(g)(l):s.x g l.1=g l:=Dp l.2
lemma W{g}(hg:g∈rr A m):(λl:s.l=>g l.1)∈rr s.r (λl=>m l.1):=by tauto
end Slice
end
variable{St LB:Type*}
section
variable{A:St->F4->LB}{X:St->O×O}{m h:LB->O}{E:Type*}[jd E][jb O E]
namespace Slice
variable(s:Slice A)
abbrev g(G:GO A X m h):=show GO s.r (λe=>X e.1) (λl=>m l.1) _ by
 intro f g F;obtain⟨a,H,b,B,c,C,p,P⟩:=G _ _ ((by
  intro e;by_cases h:s.c<|A e 0
  ·let z:s.M:=⟨e,h⟩;refine vc ?_<|F z;congr 1;funext i;exact fu (.+.) (s.o f<|s.r z i)
    (cA (.*(X e).1)<|s.o g<|s.r z i)
  let E (k:s.l->R)(i):s.x k _=0:=eX<|mt (s.y e i 0) h;simp[E];exact fA _));refine⟨_,s.W H,_,s.W B,_,s.W C,?_,?_⟩
 ·funext i;exact(s.o f i).s.t<|CF p i.1
 funext i;exact(s.o g i).s.t<|CF P i.1
end Slice
def eu(x:LB->E):(E→ₗ[R] R)→ₗ[R]LB->R where toFun y l:=y<|x l;map_add' _ _:=rfl;map_smul' _ _:=rfl
structure RZ(A:St->F4->LB)(m:LB->R)(x:LB->E):Prop where
 s:Ij<|eu x
 e:∀y,eu x y∈rr A m
def oE(A:St->F4->LB)(m)(x:LB->E):=rr A m<=(eu x).range
variable{d:N}{u:LB->CQ d}{i:b9 d}(hi:∀l,u l i=1)
include d u i hi
lemma EL:EO u 1<=(eu u).range:=by
 apply Slope.a;·use m6 i,gY hi
 ·exact λj=>⟨m6 j,rfl⟩
lemma lD{z}(Z:z∈EO u 1):∃y:RW d,∀l,y (u l)=z l:=let⟨y,Y⟩:=EL hi Z;⟨y,CF Y⟩
end
namespace Refit
variable{E F W:Type*}[NA E][g8 O E][NA F][g8 O F][jd W][jb O W]{ι:Type*}{l:cC ι}[FD O E][FD O W][FD O F]
lemma p(D:E→ₗ[O] F)(J:W→ₗ[O] E)(h:D.ker<=J.range)(A:ι->E→ₗ[O] F)(k:∀x,Lf (λn=>A n x) l<|N2<|D x)(B:ι->W→ₗ[O] E)(K:∀ᶠ n in l,Ij (B n)/\(B n).range<=(A n).ker) {x:E}(X:x∈D.ker):∃z:ι->E,Lf z l (N2 x)/\∀ᶠ n in l,z n∈(A n).ker:=by
 let⟨R,Q,t⟩:∃(R:F→ₗ[O] E)(Q:E→ₗ[O] W),∀e,R (D e)+J (Q e)=e:=let⟨R,hR⟩:=Correction.M D;let⟨A,j⟩:=J.rangeRestrict.exists_rightInverse_of_surjective zF;let H (e):((LinearMap.id:E→ₗ[O] E)-R.comp D) e∈J.range:=h<|LinearMap.mem_ker.2 zX;⟨R,A.comp<|((LinearMap.id:E→ₗ[O] E)-R.comp D).codRestrict J.range H,λe=>((cA (R (D e)+.)<|cA Subtype.val<|LinearMap.congr_fun j<|⟨_,H e⟩).t (add_sub_cancel ..))⟩;let T (n):=R.comp (A n)+J.comp Q;let v (e):Lf (λn=>T n e) l<|N2 e:=by let V:=((R.aY.aj _).cp<|k e).add_const<|J<|Q e;rw[t] at V;exact V
 let⟨z,Z,H⟩:=Correction.S T v (λ_=>x) x Tc;refine⟨z,Z,?_⟩;let⟨y,Y⟩:=h X;filter_upwards[K,H,show∀ᶠ n in l,Ij<|T n from by let:jq E:=FD.complete O E;filter_upwards[(Correction.o T v).ev<|Units.isOpen.aS jo] with n p;intro a b H;let C:=(T n).toContinuousLinearMap;let i:=cA (λg:E=>tU C g) H;change(tU C*C) a=(tU C*C) b at i;grind] with n p P i;let c (w):T n (B n w)=J (Q<|B n w):=by let d:=m2.1<|p.2 ⟨w,rfl⟩;simp[T,mY,d,fA,za]
 let q:Ij<|Q.comp<|B n:=λw f u=>p.1<|i<|(c w).t<|(cA J u).t (c f).s;let⟨w,u⟩:=l6.1 q y;let U:=i<|(c w).t<|(cA J u).t<|Y.t P.s;exact p.2 ⟨w,U⟩
end Refit
section
variable{A:St->F4->LB}{X:St->O×O}
section
variable{m h:LB->O}{E:Type*}[jd E][jb O E]
def HA(A:St->F4->LB)(m:LB->R):(LB->R)→ₗ[R]St->F4->R where toFun z e:=DT (m∘A e)<|z∘A e;map_add' _ _:=gY λ_=>fy ..;map_smul' t x:=gY λe=>Mp _ t<|x∘A e
lemma kC:(HA A m).ker=rr A m:=by ext f;rw[m2,funext_iff,rI];rfl
variable{ι:Type*}
section
variable{l:cC ι}
section
variable{u:ι->LB->O}{a:LB->O}
def wh(A:St->F4->LB)(m h:LB->R)(e):=(let x:=(h (A e 0)-h (A e 1))/(m (A e 1)-m (A e 0))
 (x,m (A e 0)*x+h (A e 0)):R×R)
lemma Uj(t:∀e,Ij<|m∘A e)(i:CJ A X m h)(e):wh A m h e=X e:=by let n:m (A e 1)-m (A e 0)≠0:=SZ.2<|(t e).ne zF;unfold wh;simp[show (h (A e 0)-h (A e 1))/(m (A e 1)-m (A e 0))=(X e).1 by grind[(dQ n).2,i e 1,i e 0]];grind[Prod.ext,i e 0]
variable[FD O E][fT St][fT LB]
lemma oE.t{x:LB->E}(c:oE A m x)(P:CJ A X m h)(g:GO A X m h)(t:∀e,Ij<|m∘A e)(U:∀i,Lf (λn=>u n i) l<|N2<|m i)(w:ι->LB->E) (W:∀ᶠ n in l,RZ A (u n)<|w n):∀ᶠ n in l,∃b∈rr A m,(∀i,b i≠0)/\u n*b∈rr A m:=by
 let a:=by exact (show∀ᶠ n in l,∀e i j,i≠j->u n (A e i)≠u n (A e j) by
   refine Ea.2 λe=>Ea.2 λi=>Ea.2 λj=>?_;by_cases J:i=j;·aesop
   apply f1<|((U<|A e i).bn<|U<|A e j).ev<|isOpen_ne.mem_nhds<|SZ.2<|show m (A e i)≠m (A e j) from(t e).ne J;intro n H;grind).m λ_ h e i j Q=>by_contra λH=>h e i j H Q
 let B:∀ᶠ n in l,Ij (eu<|w n)/\(eu<|w n).range<=(HA A<|u n).ker:=f1 W λn H=>by rw[kC];use H.s,λ_⟨z,hz⟩=>hz▸H.e z
 let⟨z,hz,Z⟩:=Refit.p (HA A m) (eu x) (by rwa[kC]) (λn=>HA A<|u n) (λg=>g2.2<|λe=>g2.2<|λr=>((((U _).bn<|U _).mc _).add<|((U _).bn<|U<|A e 0).mc<|g<|A e 1).add
  <|((U<|A e 0).bn<|U<|A e 1).mc<|g<|A e r) (λn=>eu<|w n) B (x:=h)
  (by grind[kC,Rf]);filter_upwards[ej P g _ u z (λe=>by let h:=g2.1 hz;let q:=((h<|A e 0).bn<|h<|A e 1).div ((U<|A e 1).bn<|U<|A e 0)<|SZ.2<|(t e).ne (by decide);rw[<-Uj t P e];exact q.a3<|((U<|A e 0).mul q).add<|h<|A e 0) U (g2.1 hz)<|f2 a Z λn T p=>by rw[kC] at p;exact (λe r=>let H:=wE T p e r;by grind[wG,wh]:CJ A (wh A (u n)<|z n) (u n)<|z n)] with n H;let⟨b,B,hb',hv,_⟩:=H;grind
end
variable{u b:LB->O}{x w:LB->E}
abbrev UR(U)(B)(h){g}(G:g∈rr A u):=(by
 apply rI.2;intro e;let r:=(g (A e 1)-g (A e 0))/(u (A e 1)-u (A e 0));rw[show (g*b)∘A e=((g (A e 0)-r*u (A e 0))•b+r•(u*b))∘A e by funext j;let c:=wE U G e j;unfold wG at c;simp;rw[c];ring];exact rI.1 (q7 _ (q2 _ _ B)
 <|q2 _ _ h) e:g*b∈rr A m)
def wR(w:LB->E)(b:LB->R):(E→ₗ[R] R)→ₗ[R]LB->R where
 toFun y:=eu w y*b;map_add' _ _:=by rw[fy,AM]
 map_smul' t y:=zF
end
section
variable{u b:LB->O}
section
variable{x w:LB->E}
lemma Up(W:Ij<|eu w)(B:∀l,b l≠0):Ij<|wR w b:=λy z e=>W<|by funext l;exact hY (B l)<|CF e l
section
variable[FD O E]
lemma UI(X:Ij<|eu x)(W:Ij<|eu w)(B:∀l,b l≠0)(H:(wR w b).range<=(eu x).range):∃T:E≃ₗ[O] E,∀i,T (x i)=b i•w i:=by
 let⟨L,p⟩:=(eu x).aq<|m4.2 X;let G:=L.comp<|wR w b;let g (y):eu x (G y)=wR w b y:=by let⟨z,Z⟩:=H<|show wR w b y∈(wR w b).range from⟨_,rfl⟩;change eu x (L<|wR w b y)=_;rw[<-Z,show L _=z from mI p z]
 let h:Ij G:=λy z he=>Up W B zG;let R:=LinearEquiv.ofBijective G ⟨h,l6.1 h⟩;let J:=Module.evalEquiv O E;refine⟨(J.trans R.dualMap).trans J.symm,λi=>J.injective ?_⟩;change J (J.symm<|R.dualMap<|J<|x i)=_;rw[J.apply_symm_apply];apply l7;intro y;change G y (x i)=y _;rw[Mp,sQ,Mc];exact CF (g y) i
end
open Module
lemma NX(D:Gauge.V){z}(Z:Ia QQ z):D z=0:=by let e:=D.map_aeval (minpoly QQ z) z;rw[minpoly.aeval,D.map_zero,sQ] at e;exact(f9.1 e.s).b2<|(minpoly.irreducible Z.isIntegral).separable.aeval_derivative_ne_zero zF
lemma Uz(t:∀e,Ij<|m∘A e){z}(Z:∀e r,z (A e r)=(1-wG A m e r)*z (A e 0)+wG A m e r*z (A e 1)):z∈rr A m:=rI.2<|λe=>by funext r;rw[dE,qu];let hn:m (A e 1)-m (A e 0)≠0:=SZ.2<|(t e).ne zF;grind[wG]
def bt(A:St->F4->LB)(m s):=(∀i,s i≠0)/\∀e r,Ia QQ (sV A m s e r)/\Ia QQ (SW A m s e r)
lemma bt.Drv{s}(S:bt A m s)(t:∀e,Ij<|m∘A e)(D:Gauge.V){g}(G:g∈rr A m):(λi=>s i*D (g i/s i))∈rr A m:=Uz t<|λe r=>let⟨l,h⟩:=S.2 e r;by rw[show g _/s _=sV A m s e r*(g (A e 0)/s (A e 0))+SW A m s e r*(g (A e 1)/s (A e 1)) by rw[wE t G e r,sV,SW];field_simp[S.1];ring,fy,D.leibniz,D.leibniz,NX D l,NX D h,fp,fp,cP,cP,sQ,sQ,sV,SW];field_simp[S.1]
end
open Module
section
variable{x:LB->E}{s:LB->O}
lemma bI[FD R E](X:Ij<|eu x):∃B:s8 (b9<|s6 R E) R E,∀i,∃l,B i=x l:=by
 let⟨T,t,H,h⟩:=exists_linearIndependent R<|qJ x;let s:⊤<=qZ R (qJ (po:T->E)):=by rw[ps,H,show qZ R _=⊤from by by_contra n;let⟨y,Y,z⟩:=q9 _<|lt_top_iff_ne_top.2 n;apply Y<|X<|gY λi=>m2.1<|z<|q0 zF]
 let B:=Basis.mk h s;let e:=B.indexEquiv<|s7 R E;use B.reindex e,λi=>?_;rw[Basis.reindex_apply];let⟨l,L⟩:=t (e.symm i).2;use l,(Basis.mk_apply h s _).t L.s
lemma KL(X:Ij<|eu x)(hs:∀i,s i≠0):Ij<|eu λi=>s i•x i:=λy z e=>X<|by funext i;have hh:y _=z _:=CF e i;aesop
abbrev Tb(E)[jd E][jb R E]:=b9 (s6 R E)->R
end
def US(U:FS R)(C:E≃ₗ[R] Tb E)(x):=∃t:R,t≠0/\∀i,C (t•x) i∈U
def HT(U)(x:LB->E)(Z:FS LB):=∃C:E≃ₗ[R] Tb E,∀l∈Z,US U C<|x l
end
open Module
lemma HT.M{U V}{x:LB->E}{Z Y}(h:HT U x Z)(u:U⊆V)(y:Y⊆Z):HT V x Y:=by let⟨C,c⟩:=h;exact⟨C,λl L=>let⟨t,T,e⟩:=c _<|y L;⟨t,T,λi=>u<|e i⟩⟩
def ag(n):=(jN n).image Gb.choose
lemma KB:c6 ag:=λ_ _ h=>kN _<|range_mono h
variable[FD O E][fT LB]{x:LB->E}
lemma oE.T(U:oE A m x)(q:RZ A m x)(v:CJ A X m h)(G:GO A X m h)(t:∀e,Ij<|m∘A e):∀ᶠ n in aT,HT (ag n) x univ:=by
 let⟨C,s,H,p⟩:∃(C:E≃ₗ[R]Fin (finrank R E)->R)(s:LB->R),(∀i,s i≠0)/\∀l i,Ia QQ<|C (s l•x l) i:=by
  let⟨s,H,p⟩:=KU v G t;let S (l):=iz<|H l;let c:bt A m s:=⟨H,p⟩;let⟨B,b⟩:=bI<|KL q.s S;refine⟨B.equivFun,_,S,λl i=>?_⟩;let g:=eu x<|B.coord i;let Q (j):B.equivFun ((s j)⁻¹•x j) i=g j/s j:=by rw[Mp,qw,sQ,eC];rfl
  apply aO;intro D;let⟨y,V⟩:=U<|c.Drv t D<|q.e<|B.coord i;have Y (j):y (x j)=s j*D (g j/s j):=CF V j;have hz:y=0:=B.ext (λj=>let⟨a,u⟩:=b j;by change y (B j)=0;rw[u,Mp,Y,<-Q,<-u,B.equivFun_self];split<;>simp);simp_all
 exact f1 (Ea.2<|λl=>Ea.2<|λi=>let⟨k,K⟩:=(Gb.choose_spec<|C (s l•x l) i).1<|p l i;f1 (eG k) λn P=>mG.2 ⟨k,mem_range.2 P,K⟩) λn P=>⟨C,λl _=>⟨s l,H l,P l⟩⟩
variable[fT St]
abbrev oE.M{D}{l}(c:oE A m x)(k:RZ A m x)(P)(g:GO A X m h)(q){u:D->LB->R} (U){w:D->LB->E} (K:∀ᶠ n in l,RZ A (u n)<|w n) (Q) {j:D->N}(J:Lf j l aT):=(f2 (show∀ᶠ n in l,∃(T:E≃ₗ[R] E)(b:LB->R),(∀i,b i≠0)/\∀i,T (x i)=b i•w n i from f3 (c.t P g q U w K) K Q<|λn v H J=>let⟨b,V,B,p⟩:=v;let⟨T,Z⟩:=UI k.s H.s B (by rintro _⟨y,rfl⟩;exact c<|UR J V p<|H.e y);⟨T,b,B,Z⟩) (J.ev<|c.T k P g q) λn v W=>let⟨T,b,V,a⟩:=v;let⟨C,d⟩:=W;⟨T.symm.trans C,λi P=>let⟨t,q,U⟩:=d i P;⟨t*b i,mz q<|V _,λj=>by rw[mul_smul,<-a i,<-Mp,LinearEquiv.trans_apply,T.symm_apply_apply];exact U j⟩⟩:∀ᶠ n in l,HT (ag<|j n) (w n) univ)
end
variable{L a δ:O}{S:PH L a δ}{B B':RD S}{D:S.Data}{G:SH D.t}{P:B.Ph D}{d:N}{v:B.d d}{w:B'.d d}{T:Ct P G}{ν:N->N}{k J:N}{r:O}
open MeasureTheory
variable{ι:Type*}{F:cC ι}{Y:ι->Vw}{K:N}{u:Vw}{ε t b:O}{f:RW d}{H:BB d}
def BK.s(h:BK D v f H)(T:Ct P G)(u:Vw):Slice<|T.rol u where c l:=f (v l.1)=1;y p i j hi:=(h.2.1 _ (T.T.1 p.2).2.1 j i).t hi
def Hi(T:Ct P G)(u)(h:BK D v f H)(l:(h.s T u).l):=oI P v H u l.1.1
def mW(T:Ct P G)(u)(v)(f:RW d)(H):=HS (Du v f<|u.A G B T.K) (oI P v H u)<|T.c/2*u.R
end
section
variable{L a δ:O}{S:PH L a δ}{B B':RD S}{D:S.Data}{G:SH D.t}{P:B.Ph D}{d:N}{v:B.d d}{w:B'.d d}{T:Ct P G}{ν:N->N}{k J:N}{r:O}
open MeasureTheory
variable{ι:Type*}{F:cC ι}{Y:ι->Vw}{K:N}{u:Vw}{ε t b:O}{f:RW d}
section
variable{H:BB d}
lemma Sw.Ct.Jk(h:T.Rigid u v)(S:mW T u v f H)(E:↥(T.e u)->Prop)(V:∀p i j,E (T.rol u p i)->E (T.rol u p j)){l:T.e u}(L:E l){y:LS H→ₗ[O] O}(Y:∀j,E j->f (v j.1)=1/\y (oI P v H u j.1)=0):y=0:=by
 by_contra n;apply(S y n).neG;apply((show T.c/2*u.R<=(#(jS.filter E):O) from by
  let A:=T.rol u;let F (i j):=jS.filter λp=>Section.D A i p/\Section.D A j p;let Z:=(jS.filter E).erase l;let Q:=jS.filter λp=>Section.D A l p;let hh:T.c*u.R<=(#Q:O):=by apply(h.OV.w l (Section.fo ..)<|by rw[bf,aZ];exact mN zF T.A.le).t;apply Cl.2;exact CL λ_ q=>mf.2 ⟨j1 _,(mf.1 q).2.1⟩
  let S:Q⊆Z.biUnion (F l):=by intro p q;let⟨r,U⟩:=(mf.1 q).2;let⟨s,S⟩:=exists_ne r;let n:A p s≠l:=λe=>S<|h.s.T p<|cA (T.m u)<|e.t U.s;exact j9.2 ⟨A p s,mem_erase.2 ⟨n,mf.2 ⟨j1 _,V _ r _<|(cA E U).mpr L⟩⟩,mf.2 ⟨j1 _,⟨r,U⟩,s,rfl⟩⟩
  let t:#Q<=#(jS.filter E)*2:=by apply(CL S).t;apply kx.t;let q:∑j∈Z,#(F l j)<=∑_j∈Z,2:=su λj J=>h.OV.H l j (mem_erase.1 J).1.symm;rw[sK,sQ] at q;grind
  let ht':=Cl (α:=O)|>.mpr t;grind)).t;apply Cl.2;apply cI po _ pr.injOn;intro j J;let⟨w,W⟩:=Y _ (mf.1 J).2;exact mf.2 ⟨mf.2 ⟨(T.j.1 j.2).1,w⟩,W⟩
def lW(H:BB d)(a:RW d)(t:R):LS H→ₗ[R] R:=(a.comp H.subtype).comp (m8 R H R)+t•m7 R H R
abbrev fY{l}(V:v l∈H)(u:Vw)(P:B.Ph D)(a:RW d)(t:R):=show lW H a t (oI P v H u l)=_ by change a (Ra H _).1+t*u.c P l=_;rw[AC V]
section
variable(h:T.Rigid u v)(hs:mW T u v f H)(hb:BK D v f H)
include h hs hb
lemma Sw.Ct.Of(d:LD G B v)(n:ct (hb.s T u).l):oE (hb.s T u).r (λl=>T.m u l.1)<|Hi T u hb:=by
 let s:=hb.s T u;intro g k;let⟨a,b,A,V,c,e⟩:=h.s.z h.VW (let A:=T.rol u;(by
  apply rI.2;intro e;by_cases h:s.c<|A e 0
  ·let z:s.M:=⟨e,h⟩;rw[show s.x g∘A e=g∘s.r z from gY<|λi=>s.o g<|s.r z i];exact rI.1 k z
  let E:s.x g∘A e=0:=gY λi=>eX<|mt (s.y e i 0) h;rw[E,fA]:s.x g∈rr A (T.m u)));let⟨i,q⟩:=d.c;let W (x:T.e u):T.Fe u v x i=1:=q _<|T.lV x.2;let⟨y,Y⟩:=lD W A;let⟨z,Z⟩:=lD W V;let w (p:T.ks u)(i j):z (v<|B.o p.1 i)=z (v<|B.o p.1 j):=let⟨t,Q⟩:=c p;(Z<|T.rol u p i).t<|(Q i).t<|(Q j).s.t (Z<|T.rol u p j).s;let⟨t,Q⟩:∃t:R,∀l:(hb.s T u).l,z (v l.1.1)=t:=by let⟨l⟩:=n;let t:=z<|v l.1.1;let E:=λx:T.e u=>f (v x.1)=1/\z (v x.1)=t;let e (p:T.ks u)(i j)(q:E<|T.rol u p i):E<|T.rol u p j:=⟨(hb.s T u).y p i j q.1,(w p j i).t q.2⟩;let y:=lW H (z-t•f) 0;let Y:y=0:=Jk h hs E e (l:=l.1) ⟨l.2,rfl⟩<|λx X=>⟨X.1,by rw[show y=_ from rfl,fY<|hb.2.2.2 _ (T.lV x.2) X.1,m0,m9,sQ,X.2,X.1,mo,bf,rq,cP]⟩;refine⟨t,λx=>?_⟩;let K:lW H (z-t•f) 0 (oI P v H u x.1.1)=0:=s5 Y _;rw[fY<|hb.2.2.2 _ (T.lV x.1.2) x.2,m0,m9,sQ,x.2,mo,rq,cP] at K;linarith
 refine⟨lW H y t,?_⟩;funext l;change lW H y t (oI P v H u l.1.1)=g l;rw[fY<|hb.2.2.2 _ (T.lV l.1.2) l.2,<-s.o g l,e,qy,qx,<-Y l.1,<-Z l.1,Mc<|T.h u l.1];exact cA (λb=>y (v l.1.1)+b*u.c P l.1.1) (Q l).s
end
lemma rL{s L:Type*}{A:s->F4->L}(h:B.G D v)(H:BB d)(P:L->B.W)(b:L->R)(q:b∈rr A (B.SP∘P))(f:∀e,∃p,B.se D p/\∀i,P (A e i)=B.o p i) (y:LS H→ₗ[R] R):eu (λl=>(Ra H<|v<|P l,b l)) y∈rr A (B.SP∘P):=by
 by_cases Z:y=0;·aesop
 let⟨z,t,_,E⟩:=KA y Z;rw[show eu (λl=>(Ra H _,b l)) y=(λl=>z _)+t•b from gY λ_=>E ..];exact q7 _ (rI.2<|λe=>let⟨p,Q,a⟩:=f e;by simp[CD,a];exact WR h z p Q)<|q2 _ _ q
abbrev Sw.Ct.lz(h:T.Rigid u v)(S:mW T u v f H)(p:BK D v f H)(d:LD G B v)(n:ct (p.s T u).l):=show RZ _ (λl=>T.m u l.1)<|Hi T u p by
 let s:=p.s T u;use let⟨l⟩:=n;λa b E=>sub_eq_zero.1<|Jk h S _ (p.s T u).y l.2<|λj J=>⟨J,sub_eq_zero.2<|CF E ⟨j,J⟩⟩,?_;let o:=s.W<|Rf _ _ _ _<|T.q u;exact rL d.y H _ _ o<|λe=>⟨e.1.1,(T.T.1 e.1.2).2.1,λ_=>rfl⟩
abbrev gW{s l}{A:s->F4->l}(h:B.G D v)(P:B.Ph D)(H)(q)(f) (y:LS H→ₗ[R] R):=(by apply rL h H q _ _ f y;apply rI.2;intro e;let⟨p,hp,a⟩:=f e;simp[CD,a];exact rI.1 (Rf _ _ _ _ P.JU) p:eu (gb P v H∘q) y∈rr A (B.SP∘q))
variable{q:N->Ix}
def nb(D)(v)(f:RW d)(p)(t):=Du v f<|(((⟨p,t,0⟩:Vw).y B 1).biUnion λz=>jS.image<|B.o z).filter<|B.lV D
lemma MN{p}{t}{l}:l∈nb D v f p t↔(∃z:B.n,z.1∈Bx p t/\B.x l z)/\B.lV D l/\f (v l)=1:=by simp[nb,Du,mf,j9,Mn,om,mG,j1,true_and,x,and_assoc]
lemma NS{p P}{t z}(h:Bx p t⊆Bx P z):nb D v f p t⊆nb D v f P z:=by grind[MN]
abbrev UH(u:Vw)(G:SH D.t)(K):=show Du v f (u.A G B K)⊆_ by exact λl h=>let⟨L,H⟩:=mf.1 h;let⟨a,i,p,x,_⟩:=MA.1 L;MN.2 ⟨⟨i.1,Mn.1 x,i.2,p⟩,a,H⟩
def oY(B:RD S)(B':RD S)(q)(n)(l):=B.o (B.b q (B'.p l).1 n) (B'.p l).2
namespace RD.Transport
variable(tr:Transport B B' G q)
include tr
lemma oy(p)(i):Uq λn=>oY B B' q n (B'.o p i)=B.o (B.b q p n) i:=tr.yc (p:=(B'.p _).1) (i:=(B'.p _).2)<|B'.cR _
variable(hu:Od B B' D q v w)
include hu
lemma NQ(b:BK D v f H)(p)(i)(l:B'.lV D<|B'.o p i):Uq λn=>f (v<|B.o (B.b q p n) i)=f (w<|B'.o p i):=(Bt (((wC f).aj _).cp<|hu p i l)
 <|((tr.y p i).1 l).m λ_ h=>b.1 _ h).2
end RD.Transport
variable{E:Type*}[jd E][jb O E]{α β:Type*}
def Sp(X:FS α)(x:α->E):=∀y:E→ₗ[R] R,(∀l∈X,y (x l)=0)->y=0
lemma Sp.m{X Z}{x:α->E}(h:Sp X x)(hx:X⊆Z):Sp Z x:=λy hy=>h y zG
end
section
variable{E:Type*}[jd E][jb O E]{α β:Type*}
lemma Sp.j{X}{x:α->E}(h:Sp X x){g:β->α}(u:∀i∈X,∃l,g l=i):Ij<|eu<|x∘g:=λa b e=>by apply c8.1;apply h;intro i H;obtain⟨l,rfl⟩:=u i H;exact c8.2<|CF e l
end
lemma HS.Sn{E:Type*}[NA E][g8 R E]{α:Type*}{X}{x:α->E}(h:HS X x t)(H:t<=#X):Sp X x:=λ_ z=>h.uq zG H z
variable{H:BB d}
section
variable{q:N->Ix}
lemma MB.A(h:MB G v f H)(Q:Sg S k r)(g:Regular T v ν)(t:N):∃n:N,let u:=bV ν n
   T.Rigid u v/\mW T u v f H/\ct (h.V.s T u).l/\∀l∈nb D v f 0 t,l∈T.e u:=by let⟨Z⟩:=P.y.r;let⟨p,U,F⟩:=h.V.2.2.1;let V:∀ᶠ n in aT,∀l∈nb D v f 0 t,l∈T.e _:=(eF _).2 λ_ L=>g.F (MN.1 L).2.1;let⟨n,w,s,L,q⟩:=(g.V.a4<|((h.y Q g.y Z T.K<|Hp T.Dy).a4<|(g.F<|P.y.c U 0).a4 V).fm UL).ah;use n,w,s,⟨⟨⟨_,L⟩,F⟩⟩,q
namespace RD.Transport
variable{P':B'.Ph D}{T':Ct P' G}(tr:Transport B B' G q){j:N->N}
def Iw(B)(q)(s:Slice<|T'.rol u)(n)(l:s.l):=oY B B' q n l.1.1
include tr
lemma h(s:Slice<|T'.rol u):Uq λn=>∀e:s.M,∃p,B.se D p/\∀i,Iw B q s n (s.r e i)=B.o p i:=by exact Ea.2<|λe=>let p:=e.1.1;f2 ((tr.Oy p).1<|(T'.T.1 e.1.2).2.1) (Ea.2<|tr.oy p) λn h H=>⟨_,h,H⟩
set_option maxHeartbeats 300000 in
lemma Uv(P:B.Ph D)(V:B.G D v)(W:MB G w f H) (r:T'.Rigid u w)(S:mW T' u w f H) (E:ct (W.V.s T' u).l) {Z:N->FS B.W}(z:Uq λn=>∀i∈Z n,∃l,Iw B q (W.V.s T' u) n l=i) (k:Uq λn=>Sp (Z n)<|gb P v H)(J:Lf j U aT):Uq λn=>HT (ag<|j n) (gb P v H)<|Z n:=by
 let s:=W.V.s T' u;let m:=λl:s.l=>T'.m u l.1;let g:=Iw B q s;let y (n):=gb P v H∘g n;let b (n):=B.SP∘g n;let t (e):Ij<|m∘s.r e:=r.s.T e.1;let K:FL.FR.CJ s.r (λe:s.M=>T'.X u e.1) m<|λl:s.l=>T'.h u l.1:=λe=>T'.q u e.1;let T:=s.g r.Hu;let L (l:s.l):Lf (λn=>b n l) U _:=by let l:=l.1.1;let e:B'.o (B'.p l).1 (B'.p l).2=l:=B'.cR _;let t:=tr.Cy (B'.p l).1 (B'.p l).2;rwa[e] at t
 let Y:Uq λn=>RZ s.r (b n)<|y n:=f3 z k (tr.h s) λn h c d=>⟨c.j (g:=g n) h,gW (A:=s.r) V P H (g n) d⟩;let x:=(Ct.Of r S W.V W.t E).M (Ct.lz r S W.V W.t E) K T t L Y (f1 (tr.h s) λn h=>λe=>let⟨p,_,F⟩:=h e;let M:b n∘s.r e=B.SP∘B.o p:=funext λi=>cA B.SP<|F i;M.symm▸(Ct.ij P p)) J;exact f2 x z λn h hsub=>let⟨C,hC⟩:=h;⟨C,λi hi=>by grind⟩
end RD.Transport
def MT(D:S.Data)(v:B.d d)(f:RW d)(x):=os S.pl B.root D.m x/\f (v<|B.o (B.ku x) 0)=1
def nf(P:B.Ph D)(v)(f:RW d)(H)(t j)(x):=Sp (nb D v f x t) (gb P v H)/\¬HT (ag j) (gb P v H) (nb D v f x t)
end
abbrev MB.h(h:MB G v f H)(g:Sg S k r)(P)(t J)(e):=(by
 by_contra! hfail;let E (j n:N):=(Bx 0<|J*n).filter λx=>MT D v f x/\nf P v f H t j x;let M (j):∀ᶠ n:N in U,ε*(n:R)^2<=#(E j n):=hfail j;let⟨u,V,y⟩:=sw _ M;let Y:Wn.Pp J<|λn=>E (u n) n:=⟨.fa λ_=>fb ..,ε,e,y.m λn p=>p (u n) LR⟩;let⟨s,W,hi,hs⟩:=Y.S<|h.t.h J;let q:=Wn.o J s;let Q:Uq λn=>MT D v f (q n)/\nf P v f H t (u n) (q n):=hs.m zG;let⟨K,w,a,T,A,_⟩:=W hi<|Q.m λ_ p=>p.1.1;let c:MB G w f H:=by let⟨h1,h2,h3⟩:=a.F T h.V;let⟨n,F,e,c⟩:=((Q.m λ_ p=>p.1.2).a4<|(a.NQ T h.V K.k 0<|a.T.r.y.c a.T.s 0).a4<|a.s K.k).ah;change B.ku (q n+0)=_ at c;rw[cP] at c;rw[c,e] at F;exact⟨A,h.q,⟨h1,h2,⟨K.k,a.T.s,F⟩,h3⟩,h.F⟩
 let⟨P',T',b,hR⟩:=Ol A<|A.M h.q;let⟨m,hr,L,C,hh⟩:=c.A g hR t;let⟨_,p,X⟩:=((a.Uv P h.t.y c hr L C (by filter_upwards[(let q:=Wn.o J s;(by
   filter_upwards[(eF<|Bx 0 t).2 (λx _=>Ea.2 (λi=>(show Uq λn=>∀z:B.n,z.1=q n+x->B.lV D (B.o z i)->f (v<|B.o z i)=1->∃p:K.n,p.1=x/\K.lV D (K.o p i)/\f (w<|K.o p i)=1/\oY B K q n (K.o p i)=B.o z i from by
    by_cases X:S.A<|S.V K.root x
    ·let p:K.n:=⟨x,X⟩;by_cases L:K.lV D<|K.o p i;·exact f3 (a.c p) (a.NQ T h.V p i L) (a.oy p i) λn h e hc=>by grind
     apply f2 (a.c p)<|qo.2<|mt (a.y p i).2 L;intro n h e;grind
    apply f1<|a.Iv X;intro n h;grind)))] with n h;intro l L;obtain⟨⟨z,Z,i,rfl⟩,P,F⟩:=MN.1 L;have X:z.1-q n∈Bx 0 t:=by rw[BL] at Z⊢;simp;omega
   let⟨p,Q,u,V,W⟩:=h _ X i z zF P F;exact mG.2 ⟨_,MN.2 ⟨⟨p,Q.s▸X,i,rfl⟩,u,V⟩,W⟩:Uq λn=>nb D v f (q n) t⊆(nb D w f 0 t).image (oY B K q n)))] with n p;intro l X;obtain⟨z,Z,rfl⟩:=mG.1<|p X;exact⟨⟨⟨z,hh z Z⟩,(MN.1 Z).2.2⟩,rfl⟩) (Q.m λ_ p=>p.2.1) V).a4 Q).ah;exact X.2.2 p:∃j:N,Uq λn=>(#((Bx 0<|J*n).filter λx=>MT D v f x/\nf P v f H t j x):R)<ε*(n:R)^2)
variable{η:N0->N0}{N:N0}
lemma Jw(D:S.Data)(v)(f:RW d)(p:B.n):MT D v f p.1↔B.se D p/\f (v<|B.o p 0)=1:=let h:B.ku p.1=p:=Dp p.2;and_congr (B.oA D.se p)<|by rw[h]
lemma mT{x}(h:MT D v f x):(B.ku x).1=x/\B.se D (B.ku x):=by obtain⟨p,rfl,hp⟩:=B.ov h.1;let H:B.ku p.1=p:=Dp p.2;rw[H];trivial
section
variable(h:MB G v f H)
def NB(P:B.Ph D)(v:B.d d)(f:RW d)(T:Sw.Frm):=∃p:B.n,B.se D p/\f (v<|B.o p 0)=1/\T (P.t<|B.o p 0)=(1,0)/\T (P.t<|B.o p 1)=(0,1)
abbrev NC(P:B.Ph D)(v:B.d d)(f:RW d):=oK<|NB P v f
def Ff(P:B.Ph D)(v:B.d d)(f:RW d)(z):=MT D v f z/\Air.Aq (NC P v f) P (B.o (B.ku z) 0)/\Air.Aq (Air.Ac<|NC P v f) P (B.o (B.ku z) 1)
lemma MB.s(h:MB G v f H)(s:P.Ge):∃c:R,0<c/\∃g:B.n->R,Hm (B.BZ g) c/\∀z,0<=B.BZ g z/\B.BZ g z<=GE (Ff P v f z):=by
 let T:=NC P v f;obtain⟨p,A,L',X,Y⟩:=oH (show∃T,NB P v f T from by let⟨p,U,R⟩:=h.V.2.2.1;let⟨T,F,G⟩:=Air.Fc s<|SZ.1<|f0.1<|(S.pH 0).p.te<|P.w.t p p (by decide:(0:F4)≠1);exact⟨T,p,U,R,F,G⟩);let Y':Air.Ac T (P.t<|B.o p 1)=(1,0):=by change(T _).swap=_;rw[Y];rfl
 let w (T:Sw.Frm)(a:CW d):=Bm ((1,0):R×R) (1/32)<|T (a.2.2,a.2.1*a.2.2);let F (a:F4->CW d):=uP 0<|min (f (a 0).1)<|min (w T<|a 0)<|w (Air.Ac T)<|a 1;let W (T l):w T (P.f v l)=Bm ((1,0):R×R) (1/32) (T<|P.t l):=by rw[s.m];rfl
 let⟨c,C,e⟩:=(P.md h.t.md).ks F (by unfold F w Bm;fun_prop);refine⟨c,e (λ_=>Lx ..) p A ?_,_,C,λz=>?_⟩;·simp only[F,ca,W,Y',show T (P.t<|B.o p 0)=(1,0) from X];norm_num[Bm,Ph.f,L']
 unfold BZ;split
 ·rename_i a;let p:B.n:=⟨z,a⟩;change 0<=(if B.se D p then F<|P.f v∘B.o p else 0)/\(if B.se D p then F<|P.f v∘B.o p else 0)<=_;split
  ·rename_i b;refine⟨Lx ..,?_⟩;let D':B.ku z=p:=Dp a;rcases h.V.1 _<|P.y.c b 0 with Q|Q;·exact (eO LR<|(mL _ _).t Q.le).t<|gA _
   by_cases J:Ff P v f z;·rw[gO J];exact eO zl<|(mL _ _).t Q.le
   rw[Go J];apply lN;intro Z;apply J;refine⟨(Jw D v f p).2 ⟨b,Q⟩,?_⟩;rw[D'];simp only[F,ca,g4,lt_self_iff_false,false_or,c2,W,bU,de] at Z;exact⟨Z.2.1.le,Z.2.2.le⟩
  exact⟨LR,gA _⟩
 exact⟨LR,gA _⟩
variable(hS:Sg S k r)
include h hS
lemma MB.m(s:Sv P G (Ty J)<|mV η)(K:N0):∃b:N0->N0,(∀ᶠ x in Ty J,let Z:=Du v f<|(mV η x).A G B K
   Sp Z (gb P v H)->HT (ag<|b x.1) (gb P v H) Z)/\∀ε:R,0<ε->∀ᶠ x in Ty J,HS (Du v f<|(mV η x).A G B K) (gb P v H)<|ε*x.1:=by let⟨b,p⟩:∃b:N0->N0,∀ᶠ x in Ty J,∀Z⊆nb D v f x.2.2<|K*x.1,Sp Z (gb P v H)->HT (ag<|b x.1) (gb P v H) Z:=(by
  let⟨b,hb⟩:∃b:N0->N0,∀ᶠ x in Ty J,∀p∈Bx x.2.2<|2*x.1,MT D v f p->¬nf P v f H ((K+2)*x.1) (b x.1) p:=by
   let c(t:N0):=(((2*(2*t)+1)^2:N0):R);let hc(t):0<c t:=zB;choose b hb using λt=>h.h hS P ((K+2)*t) (J+1)<|DV (dP t)<|hc t;refine⟨b,Et.2 λε he=>?_⟩;apply f1<|dZ.ev<|gx he;intro t ht;apply f2 (hb t)<|(EG<|2*t).fm UL;intro n hn hn';let X:=(Bx 0<|(J+1)*n).filter λp=>MT D v f p/\nf P v f H ((K+2)*t) (b t) p;apply LL (b:=(#X:R)*c t)
   ·unfold c;rw[<-cM];apply Cl.2;apply Ln _<|show(X.biUnion<|λp=>Bx p<|2*t).card<=#X*(2*(2*t)+1)^2 from kx.t
     (by simp[Cx,sK,sQ]);apply CL;intro q hq;simp only[mf] at hq;let⟨hq,hb'⟩:=hq;push d2 at hb';let⟨p,hp,h1,h2⟩:=hb';exact j9.2 ⟨p,mf.2 ⟨da LR hn' hq hp,h1,h2⟩,mX.1 hp⟩
   apply(e7 hn<|hc t).te;rw[uL,divC _ (hc t).bW];exact mulR ht.le<|sN _
  let⟨c,C,g,d,W⟩:=h.s s.e;refine⟨b,?_⟩;filter_upwards[hb,Air.Ig (J:=J) d C] with x hx hy;let⟨p,A,β⟩:=hy;let hp:p.1∈Bx x.2.2 (2*x.1):=bm zR A;let hp':MT D v f p.1:=by by_contra Z;let U:=(W p.1).2;rw[Go<|show¬Ff P v f p.1 from λa=>Z a.1,BZ,Dp p.2] at U;exact β.neG U
  intro Z hZ hs;let hh:Z⊆nb D v f p ((K+2)*x.1):=hZ.t<|NS (by rw[AM];exact λ_ hl=>ma hl<|mX.1 hp);exact (oQ λht=>hx p hp hp' ⟨hs.m hh,ht⟩).M (uJ _) hh);let⟨Z⟩:=P.y.r;exact⟨b,p.m λ_ X=>X _ (UH ..),λ_ e=>(by
  apply f2 (h.y hS s Z K e) s.scl;intro j q u;let⟨A,Q,a⟩:=(let d:=mV η j;show∃T:LS H→ₗ[O] LS H,SJ T/\∀l,B.lV D l->f (v l)=1->T (oI P v H d l)=gb P v H l by
   let⟨i,p⟩:=h.t.SP;let⟨j,J⟩:=h.t.c;let a:=(P.c d.q).1;let b:=(P.c d.q).2;let c:=P.scl d.q d.R;refine⟨bH H i j a b c,?_,?_⟩
   ·rintro⟨x,t⟩;refine⟨(x,(t+x.1 i*a-x.1 j*b)/c),k7 rfl ?_⟩;change(t+x.1 i*a-x.1 j*b)/c*c-x.1 i*a+x.1 j*b=t;grind
   exact λl L q=>k7 rfl<|by change(P.s l+B.SP l*a-b)/c*c-(Ra H<|v l).1 i*a+(Ra H<|v l).1 j*b=P.s l;rw[divC _ u.bW,AC<|h.V.2.2.2 l L q,p _ L,J _ L];ring);intro y Y;let n:y.comp A≠0:=by intro e;apply Y;apply l7;intro x;obtain⟨z,rfl⟩:=Q x;exact s5 e z
  apply LL _<|q _ n;apply Cl.2;apply CL;intro l U;let⟨L,V⟩:=mf.1 U;let⟨w,W⟩:=mf.1 L;exact mf.2 ⟨L,by rw[mJ,a l (MA.1 w).1 W,V]⟩)⟩
end
section
variable{α:Type*}{E:Type*}[NA E][g8 O E]
def Aw(M)(U)(x:α->E)(c:α->dJ):=∀(I:FS α)(t:R),0<t->(∀i∈I,x i≠0)->HT U x I->HS I x t->∃b:dJ,(#(I.filter λl=>c l≠b):R)<=M*t
abbrev Aw.M{M}{U}{x:α->E}{c}(h:Aw M U x c)(hM:1<=M){I}(hn)(hh:Sp I x->HT U x I)(ht)(hs):=by
 by_cases H:t<=#I;·exact h I t ht hn (hh<|hs.Sn H) hs
 use t3,(Cl.2 zG).t<|(le_of_not_ge H).t<|lu ht.le hM
lemma BK.M(h:BK D v f H)(P:B.Ph D){l}(L:B.lV D l)(F:f (v l)=1):gb P v H l≠0:=λe=>let z:(Ra H _).1=0:=cA (λx:LS H=>x.1.1) e;by rw[AC<|h.2.2.2 l L F] at z;aesop
variable{M:O}
def oO(M)(P:B.Ph D)(v)(H:BB d)(j):={c|Aw M (ag j) (gb P v H) c}
lemma MB.j(h:MB G v f H)(q:Sg S k r)(s:Sv P G (Ty J)<|mV η)(m:1<=M)(K):∃b:N0->N0,∀ε:R,0<ε->∀ᶠ x in Ty J,∀c∈oO M P v H<|b x.1,∃z:dJ,(#((Du v f<|(mV η x).A G B K).filter λl=>c l≠z):R)<=ε*x.1:=let⟨b,Q,u⟩:=h.m q s K;⟨b,λε e=>let p:=one_pos.te m;f3 Q (u _<|DV e p) s.q λx U X h₀=>λc C=>let⟨z,Z⟩:=Aw.M C m (λl V=>let⟨L,Z⟩:=mf.1 V;h.V.M P (MA.1 L).1 Z) U zB X;by rw[<-mA,dc _ p.bW] at Z;exact⟨z,Z⟩⟩
end
namespace Sw
variable{M C:O}{i j:F4}{c:B.W->dJ}
lemma UO(E T:FS Ix)(K:N0){g:Ix->R}(hg:∀p,0<=g p)(e:0<=ε)(h:∀p∈T,∃r:N0,0<r/\Bx p (K*r)⊆E/\ε*(r:R)^2<=∑z∈Bx p<|K*r,g z):(#T:R)*ε<=Cp (K+K)*∑z∈E,g z:=by induction E using ki generalizing T with |_ E ih=>
  let c:=(aP<|K+K).le;rcases T.ai with H|H;·simpa[H,cz,rq] using(mN c<|jX zG)
  choose! r hpos hsub hsum using h;let⟨p,P,m⟩:=T.a0 r H;let V:=Bx p<|K*r p;let W:=Bx p<|(K+K)*r p;let U:=hsub p P;let l:E\V⊂E:=⟨kh,(λQ=>let v:p∈V:=cx ..;by grind)⟩;let S (q)(hq:q∈T\W):∃n:N0,0<n/\Bx q (K*n)⊆E\V/\ε*(n:R)^2<=∑z∈Bx q<|K*n,g z:=by let⟨hq,u⟩:=kg.1 hq;use r q,hpos q hq,?_,hsum q hq;intro x X;refine kg.2 ⟨hsub q hq X,?_⟩;intro v;apply u;apply bm _<|ma (mX.1 X) v;rw[AM];exact aa (ml _<|m q hq) LR
  let Q:=Cl (α:=R)|>.mpr (kd (s:=T) (t:=W));rw[CA] at Q;apply(mulR Q e).t;rw[AM];apply(Aa (ih _ l _ S)<|show (#W:R)*ε<=Cp (K+K)*∑z∈V,g z by apply(mulR (bX _ (hpos p P) p) e).t;rw[mA,Mc _ ε];exact mulL (hsum p P) c).t;rw[<-MD,sum_sdiff U]
def Lh(J K)(g:Τ->R)(ε)(x:Τ):=∀r:N0,0<r->Bx x.2.2 (K*r)⊆Bx 0 (J*x.2.1)->∑z∈Bx x.2.2<|K*r,g (x.1,x.2.1,z)<=ε*(r:R)^2
lemma Tf{W:Τ->Prop}(J K N)(E:0<ε)(h:∀a:R,0<a->∃g:Τ->R,(∀x,0<=g x)/\(∀ᶠ b in GV,vM N g b<=a)/\∀ᶠ b in GV,∀q∈Bx 0<|J*b.2,Lh N K g ε (b.1,b.2,q)->W (b.1,b.2,q)):∀ᶠ x in Ty J,W x:=by refine Et.2 λe he'=>?_;suffices hh:∀ᶠ b in GV,(#((Bx 0<|J*b.2).filter<|λq=>¬W (b.1,b.2,q)):R)<e*(b.2:R)^2 from(by tauto);let c:=aP<|K+K;let a:=e*ε/2/Cp (K+K);let⟨g,G,m,w⟩:=h a zL;apply f3 m w<|nG.ev<|(eG 0).fm UL;intro b B u hn;let T:=(Bx 0<|J*b.2).filter<|λq=>¬W (b.1,b.2,q);change(#T:R)<e*(b.2:R)^2;let hh:=UO (Bx 0<|N*b.2) T K (λz=>G (b.1,b.2,z)) E.le (λq Q=>let⟨Q,H⟩:=mf.1 Q;let f:=mt (u q Q) H;by unfold Lh at f;grind);unfold vM aM at B;rw[Di (zL:0<(b.2:R)^2)] at B;let n:=mulL B c.le;rw[<-mA,show Cp (K+K)*a=e*ε/2 from dc _ c.bW] at n;apply eM _ E.le;apply LL<|hh.t n;let hp:0<e*ε*(b.2:R)^2:=zL;grind
abbrev LH{g}(hg)(hl:∀a:R,0<a->∀ᶠ b in GV,vM N g b<=a)(J K)(he:0<ε):=Tf J K N he<|λa A=>⟨g,hg,hl a A,.fa λ_ _ _ h=>h⟩
section
variable{q:Ix}{R m:N0}
lemma HI{g:Ix->O}(G:∀z,0<=g z)(hb:0<b)(M:0< m)(hr:m<=R)(hl:∑p∈Bx q R,|rf g m p-b|<=b/2*(R:O)^2):b/2*(R:O)^2<=∑z∈Bx q<|2*R,g z:=by
 let C:(R:O)^2<=(#(Bx q R):O):=by rw[Cx];push_cast;gcongr;linarith
 let H:=su (s:=Bx q R)<|λp _=>gQ<|rf g m p-b;rw[sum_neg_distrib,Sd,sK,nE] at H;apply Ln _ ((show∑p∈Bx q R,rf g m p<=∑z∈Bx q<|2*R,g z from by
  let c:=∑z∈Bx q<|2*R,g z;let C (i j:N0)(hi:i∈jN m)(hj:j∈jN m):∑p∈Bx q R,g _<=c:=let d:=((i:ZZ),(j:ZZ));by rw[<-j2 (f:=g) (show qM (d+.) _ from λ_ _ _ _ h=>fc h)];refine Sl ?_<|λ_ _ _=>G _;intro z Z;obtain⟨p,P,rfl⟩:=mG.1 Z;rw[BL] at P⊢;rw[kk] at hi hj;simp[d,k8];omega
  let P:(0:O)< m:=xF M;simp[rf,Rg,sn,ee,Cd];rw[<-j5,ka,Di P];change _<=c*m;let e:c*m=∑_∈jN m,c:=by simp[Mc]
  rw[e];apply su;intro j hj;rw[<-j5,ka,Di P,e];exact su zG));nlinarith
end
section
variable{q z:Ix}{R n:N0}
def DM(ν:N0->N0)(G:SH D.t)(v:B.d d)(f)(n)(z):=MT D v f z/\¬B.H G (ν n) z
def Po(g)(q)(R):=(Bx q<|2*R).filter g
lemma Me{g}:z∈Po g q R↔z∈Bx q (2*R)/\g z:=mf
lemma pL{g h:Ix->Prop}{C}(t:b*(R:O)^2<=∑z∈Bx q<|2*R,GE (g z))(f:∑z∈Bx q<|2*R,GE (h z)<=C*(R:O)^2):(b-C)*(R:O)^2<=(#(Po (λz=>g z/\¬h z) q R):O):=by
 rw[Po,<-gs,sM];apply(sub_le_sub t f).t;rw[<-Sd];apply su;intro z _;by_cases H:h z
 ·rw[gO H];grind[gl,gA]
 simp[H,Go]
def TQ(g)(b)(x:Τ):=∀R:N0,x.1<=R->R<=x.2.1->b*(R:O)^2<=(#(Po g x.2.2 R):O)
def EP(ν:N0->N0)(G:SH D.t)(P:B.Ph D)(v:B.d d)(f:RW d)(n)(z):=Ff P v f z/\¬B.H G (ν n) z
lemma Qw(h:MB G v f H)(s:Sv P G U<|bV ν)(J):∃b:O,0<b/\∀ᶠ x in Ty J,TQ (EP ν G P v f x.2.1) b x:=by let⟨c,C,g,p,W⟩:=h.s s.e;use c/2-c/4,zb;filter_upwards[(let g:=B.BZ g;(by
  refine Tf J 1 (J+1) (Hp C)<|λa A=>?_;let⟨e,E,hc⟩:=eb A<|8*((↑(J+1:N0):O)+1)^2;let⟨m,M,d,p,D⟩:=p.2 e E;refine⟨λx=>|rf g m x.2.2-c|,λ_=>An _,?_,?_⟩
  ·apply f2 (nG.ev<|(eU (λ_=>An _) D p.le E<|J+1).fm UL)<|nG.ev<|(eG 0).fm UL;intro u h1 U;unfold vM aM;rw[Di (zB:0<(u.2:O)^2)];nlinarith
  filter_upwards[(o4.2 λ_ h=>o3.2 zD:Lf lg GV aT).ev<|EG m] with u U;intro q Q h R P hR';let r:=U.t P;apply HI (λz=>(W z).1) C M r;simpa[om] using h R (M.te r)<|by intro z Z;refine bm ?_<|ma Z Q;grind:∀ᶠ x in Ty J,∀R:N0,x.1<=R->R<=x.2.1->c/2*(R:O)^2<=∑z∈Bx x.2.2<|2*R,g z)),yP J,(TL J).ev<|eG 0,(by refine LH (λ_=>gA _) (λa A=>?_) J 2 (zB:0<c/4);exact nG.ev<|((s.s<|J+2).ev<|gx A).m λ_ h=>h.le:∀ᶠ x in Ty J,Lh (J+2) 2 (λy=>GE<|B.H G (ν y.2.1) y.2.2) (c/4) x)] with x X q t u;intro R l r;apply pL<|(X R l r).t<|su λz _=>(W z).2;apply u R<|t.te l;intro z Z;apply bm _<|ma Z q;rw[AM];omega
def tO(B:RD S)(i)(z):=B.o (B.ku z) i
lemma Jv(h:BK D v f H)(Z:MT D v f z)(i):f (v<|tO B i z)=1:=(h.2.1 _ (mT Z).2 i 0).t Z.2
lemma Ta{w:Vw}(P:B.Ph D)(Z:MT D v f z)(b:¬B.H G w.j z)(q:z∈Bx w.q (K*w.R))(i):tO B i z∈w.A G B K:=let⟨e,p⟩:=mT Z;MA.2 ⟨P.y.c p _,(B.ku z,i),rfl,by grind[Mn],by rwa[e]⟩
end
variable{m n R:N0}{p q z:Ix}{X Y':FS Ix}{a₁:dJ}
def wd(L):=(((2*EZ L 2 2+1:N0):O):O)
lemma wP(L):0<wd L:=by unfold wd;grind
abbrev OH(Z)(r:0<R)(H:∀z∈X,z∈Bx q (2*R)/\MT D v f z)(i){I:FS ..}(Q:∀z∈X,tO B i z∈I):=(by let w:Vw:=⟨q,R,0⟩;unfold wd;exact_mod_cast(by
  refine Rm Q _ λl _=>?_;apply Ln _<|IK (w:=w) Z l r 2;apply cI B.ku;·exact λz p=>let⟨p,e⟩:=mf.1 p;let⟨U,P⟩:=H z p;mh.2 ⟨Mn.2<|by rwa[(mT P).1],i,e⟩
  intro x h y k e;let u:=cA po e;rwa[(mT (H x (mf.1 h).1).2).1,(mT (H y (mf.1 k).1).2).1] at u):(#X:O)<=wd L*R*#I)
def vs(B:RD S)(c:B.W->dJ)(X:FS Ix)(i)(a):=X.filter λz=>c (tO B i z)=a
lemma vT(B:RD S)(c)(X:FS Ix)(i:F4)(z:dJ):(#(vs B c X i z):O)+(#(vs B c X i<|!z):O)=#X:=by rw[<-CA,vs,vs,filter_congr<|λp _=>Iff.of_eq<|CF (show (λp=>c _=!z)=λp=>¬c (tO B i p)=z by funext p;cases z<;>simp) p];simp[kG]
def Twin(B:RD S)(c)(X)(t:O):=∀z:dJ,t<=#(vs B c X 0 z)->t<=#(vs B c X 1<|!z)->dF
def Ten(B:RD S)(c)(X)(z)(t):=(#(vs B c X 0<|!z):O)<=t
lemma Twin.y(h:Twin B c X t)(x:2*t<=#X):∃z,Ten B c X z t:=by
 let⟨z,Z⟩:∃z,t<=#(vs B c X 1 z):=by grind[vT B c X 1 t3]
 exact⟨z,lN λu=>h (!z) u.le<|by simpa⟩
abbrev Ten.A{a}(H:Ten B c X a₁ t)(p:Ten ..)(h:X⊆Y')(x:t+b<#X):=(by by_contra hn;linarith[show (#(vs B c X 0<|!a₁):O)<=t from H,x,show (#(vs B c X 0 a₁):O)<=b by rw[<-show (!a)=a₁ by cases a₁<;>cases a<;>simp_all];exact(Cl.2<|CL<|ff _ h).t p,vT B c X 0 a₁]:a₁=a)
variable{g:Ix->Prop}
section
variable{T₀:N0}
def Voy(B:RD S)(c)(g)(q)(T₀ m)(b):=∀R:N0,T₀<=R->R<=2*m->b*(R:O)^2<=#(Po g q R)/\Twin B c (Po g q R) (b/16*(R:O)^2)
abbrev Voy.s(h:Voy B c g q T₀ m b)(H:0<b)(l)(r):=(let⟨hx,p⟩:=h R l r;p.y<|let hnn:=mN H.le<|sN (R:O);by linarith:∃z,Ten B c (Po g q R) z<|b/16*(R:O)^2)
lemma ON(hb:0<b)(hr:0<R)(M:m<=2*R)(hx:b*(R:O)^2<=#X):b/16*(R:O)^2+b/16*(m:O)^2<#X:=by
 let hn:(m:O)^2<=(2*(R:O))^2:=by gcongr;exact_mod_cast M
 let hp:0<b*(R:O)^2:=zB;nlinarith
lemma Voy.e(h:Voy B c g q T₀ m b)(H:0<b)(ht:0<T₀)(d:Ten B c (Po g q T₀) a₁<|b/16*(T₀:O)^2)(l:T₀<=R)(r:R<=2*m):Ten B c (Po g q R) a₁<|b/16*(R:O)^2:=by induction R,l using n3 with
 |base=>grind |succ k hk ih=>
  let⟨z,Z⟩:=h.s H (zR:T₀<=k+1) r;let he:=(ih zR).A Z (λ_ Z=>Me.2 ⟨bm zF (Me.1 Z).1,(Me.1 Z).2⟩)
  <|ON H zR zR (h k hk zR).1;grind
abbrev Voy.A{p q}(h:Voy B c g q T₀ m b)(Q:q∈Bx 0 m)(u:p∈Bx 0 m)(H:0<b)(t:0<T₀)(M:T₀<=m) (d:Ten B c (Po g p<|2*m) a₁ _):=show Ten B c (Po g q T₀) a₁ _ from let⟨z,Z⟩:=h.s H (i4 _) zR;((h.e H t Z M zR).A d (λx X=>let⟨X,P⟩:=Me.1 X;Me.2 ⟨bm zR<|ma X<|ma Q<|mX.1 u,P⟩)
 <|ON H zR LR (h m M zR).1)▸Z
end
variable{T₀ U₀:N0}{j₀:N0->N0}
def Fa(ν)(G:SH D.t)(P:B.Ph D)(v)(f:RW d)(H)(U₀)(M b)(j₀:N0->N0)(x:Τ):=0<x.1/\x.1<=x.2.1/U₀/\b*(x.1:O)^2<=#(Po (EP ν G P v f x.2.1) x.2.2 x.1)/\(x.2.2∈Bx 0 (x.2.1/U₀)->∀c∈oO M P v H<|j₀ x.1,Voy B c (EP ν G P v f x.2.1) x.2.2 x.1 (x.2.1/U₀) b)
end Sw
end
namespace Atlas
open Module NumberField
variable{E:Type*}[NA E][g8 O E]{K:jD QQ O}{a b d t ε:O}{α:Type*}{x:α->E}{U V:FS O}{X Y:FS α}
abbrev Ch(E:Type*)[NA E][g8 R E]:=E≃ₗ[R] Tb E
abbrev J(E)[NA E][g8 R E]:=b9<|s6 R E
def RI(K:jD QQ R)(C:Ch E)(x):=∀i,C x i∈K
def Ray(K)(C)(x:E):=∃t:R,t≠0/\RI K C (t•x)
lemma Qn(j):∃K:jD QQ R,jE K/\∀u∈ag j,u∈K:=by let L:cN R:=↑(ag j);let K:=t9 QQ L;let:g7 L:=inferInstanceAs (g7 _);let:FD QQ K:=ui λu U=>(show Ia QQ u from by grind[mG.1 U]).isIntegral;solve_by_elim[qU,uf]
lemma D(K:jD QQ R):∃g:R→ₗ[K] K,∀u:K,g u=u:=by let⟨g,G⟩:=(tR K R).aq<|m4.2<|λx y h=>pa h;use g,λu=>s5 G u
def tK(K):=(D K).choose
@[simp] lemma w(x:K):tK K x=x:=(D K).bJ x
lemma cK{u}(U:u∈K):(tK K u:R)=u:=cA _<|w (⟨u,U⟩:K)
lemma KM{u}(U:u∈K)(v):tK K (u*v)=tK K u*tK K v:=let h:=Mp (tK K) _ v;h.t (cA (.*tK K v) (w (⟨u,U⟩:K)).s)
variable{C D A:Ch E}{u w:E}{s:α->O}
lemma rT(h:∀a∈U,a∈K)(H:∀i,C u i∈U):RI K C u:=λi=>h _<|H i
lemma RI.S(h:RI K C u)(A:a∈K):RI K C<|a•u:=λi=>by rw[Mp,qw,sQ];bound
lemma eY(C:Ch E)(U:u≠0):∃i,C u i≠0:=by by_contra! h;exact U<|C.injective<|by rw[fA];exact gY h
lemma RI.F(U:u≠0)(h:RI K C u)(A:RI K C<|a•u):a∈K:=by let⟨i,p⟩:=eY C U;simpa[jF _ p] using K.div_mem (A i)<|h i
lemma pJ{P}{z:P->E}{I:FS P}(h:∀i∈I,RI K C<|z i)(U:RI K C u){r:P->R}(e:u=∑i∈I,r i•z i):u=∑i∈I,(tK K<|r i:R)•z i:=by apply C.injective;funext j;let H:=cA (λx=>tK K<|C x j) e;simp at H⊢;rw[<-cK<|U j,H,show(↑(∑i∈I,tK K _):R)=∑i∈I,(tK K _:R) from ig K.val ..];apply Sc rfl;intro i p;rw[Mc<|r i,KM<|h i p j];change(tK K _:R)*(tK K<|r i:R)=_;rw[cK<|h i p j,Mc]
lemma RI.c{H}[fT H]{B:s8 H R E}(h:RI K C u)(b:∀i,RI K C<|B i)(i:H):B.equivFun u i∈K:=(CF (B.equivFun.eq_symm_apply.1<|show u=B.equivFun.symm (λj=>(tK K<|B.equivFun u j:R)) by rw[tz];exact(pJ (λj _=>b j) h zF)) i).s▸zF
section
variable{ι:Type*}
section
variable[fT ι]{B:s8 (J E) O E}
def P(W:ι->Tb E)(y):=(oK<|λv=>y=∑i,v i•W i:ι->R)
def M(ι:Type*)[fT ι](E:Type*)[NA E][g8 R E](U:FS R):FS R:=let Z:=qI<|λ_=>U
 let W:FS<|ι->Tb E:=qI<|λ_=>Z;W.biUnion λA=>Z.biUnion λy=>jS.image<|P A y
lemma LV{r}{y:ι->E}(h:∀i j,C (y i) j∈U)(hu:∀j,C u j∈U)(H:u=∑i,r i•y i)(P:∀a:ι->R,u=∑i,a i•y i->a=r)(i:ι):r i∈M ι E U:=by
 let W:=λi=>C<|y i;let e (a:ι->R):C u=∑i,a i•W i↔u=∑i,a i•y i:=by rw[<-C.injective.eq_iff];simp[Mp,W]
 exact j9.2 ⟨W,zG,j9.2 ⟨C u,zG,mG.2 ⟨i,j1 _,CF (P _<|(e _).1<|oH (p:=λv:ι->R=>C u=∑i,v i•W i) ⟨r,(e r).2 H⟩) i⟩⟩⟩
def m(E)[NA E][g8 R E](U):=let V:=u7 (0:R)<|u7 1 U
 V∪M (J E) E V∪M dJ E V
lemma Em(h:a∈U)(E)[NA E][g8 R E]:a∈m E U:=mU _ zG
lemma bC(h:∀i j,C (B i) j∈U)(H:∀j,C u j∈u7 0 (u7 1 U))(i):B.equivFun u i∈m E U:=mU _<|ur _<|LV zG H (B.bR u).s (λa ha=>(B.equivFun.eq_symm_apply.1 zX).s) i
end
section
variable{v:jG K O}{M N:O}
section
variable{B:s8 (J E) O E}
def sA(v:jG K R)(x:R):R:=v<|tK K x
lemma zt(v:jG K R)(a):0<=sA v a:=v.nonneg _
@[simp] lemma h(v:jG K R):sA v 0=0:=by simp[sA]
lemma KN(A:a∈K)(n:a≠0):tK K a≠0:=λe=>n<|by rw[<-cK A,e];rfl
lemma zP(v:jG K R)(A:a∈K)(n:a≠0):0<sA v a:=v.pos<|KN A n
lemma zT(v:jG K R)(A:a∈K)(b):sA v (a*b)=sA v a*sA v b:=by simp[sA,KM A]
structure Ce(E:Type*)[NA E][g8 R E] (U:FS R)(v:jG K R)(M:R):Prop where
 Vh:1<=M
 q:∀a∈m E U,a∈K->sA v a<=M
 Bw:∀a∈m E U,a∈K->a≠0->1<=M*sA v a
 Vj:∀(f:J E->K)(b:R),0<=b->(∀i,v (f i)<=b)->v (∑i,f i)<=M*b
lemma Ce.P(h:Ce E U v M):0<M:=one_pos.te h.Vh
lemma eg(v:jG K R)(U)(E:Type*)[NA E][g8 R E]:∀ᶠ M:R in aT,Ce E U v M:=by
 filter_upwards[(eF _).2 λa _=>(EG _).a4<|EG _,EG _,EG _] with M m h e;use h,λa A _=>(m a A).1
 ·intro a A k n;rw[<-Di<|zP v k n,one_div];exact(m a A).2
 intro f b B F;apply(v.sum_le ..).t;apply(su<|λi _=>F i).t;simpa using(mulR e B)
section
variable[jE K]
abbrev Ql(K:jD QQ R)[jE K](U)(E)[NA E][g8 R E]:=(by
 let s:=eventually_cofinite.1 (show∀ᶠ v:qW K in cofinite,∀a∈m E U,a∈K->a≠0->sA v.1 a=1 by
  refine(eF _).2 λa _=>?_;by_cases h:a∈K/\a≠0
  ·let e:∀ᶠ v:qW K in cofinite,v (tK K a)=1:=FinitePlace.hasFiniteMulSupport<|KN h.1 h.2;exact e.m λ_ V _ _=>V
  aesop);refine⟨s.toFinset,λv V=>?_⟩;let hh':=oQ λh=>V<|s.bQ.2 h;refine⟨LR,?_,zG,?_⟩
 ·intro a ha hk;by_cases p:a=0;·simp[p]
  grind
 intro f b hb F;rw[om];let n:IsNonarchimedean v.1:=v.add_le;rcases(jS:FS<|J E).ai with e|e;·grind
 exact(n.apply_sum_le_sup e).t<|sup'_le e _ λi _=>F i:∃S:FS<|FinitePlace K,∀v:FinitePlace K,v∉S->Ce E U v.1 1)
end
def bg(E)[NA E][g8 R E]:=((s6 R E:R)+1:R)
lemma oN(E)[NA E][g8 R E]:1<=bg E:=by simp[bg]
end
lemma bO[FD R E](h:Sp X x)(hs:∀i∈X,s i≠0):∃B:s8 (J E) R E,∀j,∃l∈X,B j=s l•x l:=by let⟨B,hB⟩:=bI<|KL (h.j (g:=(po:X->α)) zF) (s:=λl=>s l.1) zG;aesop
lemma FO[FD R E](p:HS X x t)(P:0<t)(c:bg E*t<#X)(S:∀i∈X,s i≠0):∃B:s8 (J E) R E,(∀j,∃l∈X,B j=s l•x l)/\∃l∈X,∀j,B.equivFun (s l•x l) j≠0:=by
 let H:=p.Sn<|(lu P.le<|oN E).t c.le;let⟨B,b⟩:=bO H S;let⟨l,L,h⟩:∃l∈X,∀i,B.equivFun (x l) i≠0:=by
  by_contra! h;let T (i:J E):=X.filter λl=>B.coord i (x l)=0;let e:X⊆jS.biUnion T:=λl L=>zD;let q (i:J E):(#(T i):R)<=t:=by
   let H:B.coord i≠0:=by intro z;have H:B.equivFun (B i) i=0:=s5 z<|B i;simp_all
   exact(p _ H).le
  let L:=(Cl (α:=R)).2<|(CL e).t kx;rw[oa] at L;let Q:=L.t<|su<|λi _=>q i;simp at Q;unfold bg at c;linarith
 use B,b,l,L,λj=>zX
def LI(U:FS R)(C:Ch E)(x:α->E)(X:FS α)(s:α->R):=(∀i∈X,s i≠0)/\∀l∈X,∀i,C (s l•x l) i∈U
lemma Ik(h:HT U x X):∃(C:Ch E)(s:α->R),LI U C x X s:=by let⟨C,h⟩:=h;choose! s hs h1 using h;tauto
lemma LI.c(h:LI U C x X s)(u:∀a∈U,a∈K):∀i∈X,Ray K C<|x i:=λi H=>⟨s i,h.1 _ H,rT u<|h.2 _ H⟩
end
variable{B:s8 (J E) O E}
def ft(B:s8 _ R E){r:J E->R}(hr:∀i,r i≠0):=B.unitsSMul λi=>Units.mk0 _<|hr i
abbrev sy(B){r:J E->R}(h:∀i,r i≠0)(i):=(by simp[ft,Basis.unitsSMul_apply]:ft B h i=r i•B i)
abbrev hO(B){r:J E->R}(h:∀i,r i≠0)(u:E)(a:R)(i:J E):=show(ft B h).equivFun _ i=_ by
 exact CF ((ft B h).equivFun.eq_symm_apply.1<|show a•u=(ft B h).equivFun.symm (λi=>a*B.equivFun u i/r i) by rw[tz];calc _=∑i,a•B.equivFun u i•B i:=by rw[<-k4,B.bR]
   _=_:=Sc rfl λj _=>by rw[sy,sS,sS,divC _<|h j]) i
lemma MJ(b:∀i,RI K C<|B i):RI K C u↔∀i,B.equivFun u i∈K:=by
 use λh=>h.c b,λh=>?_;let H:RI K C<|∑i∈jS,(λi=>B.equivFun u i•B i) i:=λj=>by rw[ig,sY];exact K.sum_mem λi p=>(λi x=>RI.S (b i)<|h i) i p j
 rwa[B.bR] at H
def Mtc(K)(C D:Ch E)(a:R):=a≠0/\∀u,RI K C u↔RI K D (a•u)
lemma Mtc.S(h:Mtc K C D a):Mtc K D C a⁻¹:=⟨iz h.1,λv=>by rw[h.2,i3 h.1]⟩
lemma Mtc.y(h:Mtc K C D a)(U:Ray K C u):Ray K D u:=let⟨t,T,U⟩:=U;⟨a*t,mz h.1 T,by grind[mul_smul,h.2 _]⟩
lemma Ray.S(h:Ray K C u)(A:a≠0):Ray K C<|a•u:=let⟨t,T,U⟩:=h;⟨t/a,zG,by rwa[sS,divC _ A]⟩
lemma KW(c:∀i,RI K C<|B i)(d:∀i,Ray K D<|B i)(H:RI K C u)(n:∀i,B.equivFun u i≠0)(v:Ray K D u):∃a:R,Mtc K C D a:=by
 choose r hr h using d;let⟨a,A,U⟩:=v;refine⟨a,let h:∀i,RI K D<|a•B i:=?_;by
  let d:∀i,RI K D<|ft B (λ_=>A) i:=λi=>by rw[sy];exact h i
  use A,λv=>?_;simp_all[MJ c,MJ d,hO,Dc]⟩;let p:∀i,RI K D<|ft B hr i:=λi=>by rw[sy];exact h i
 intro i;let e:=U.c p i;rw[hO] at e;let z:=(h i).S (by have:=K.div_mem e<|H.c c i;rwa[div_right_comm,jF _<|n i] at this);grind[sS,divC,hr i]
end
section
variable{v:jG K O}{M N:O}{B:s8 (J E) O E}
def T{ι}[fT ι](g:ι->R):=(u7 (0:R)<|jS.image g).max' (insert_nonempty ..)
lemma pk{i}[fT i](g:i->R):0<=T g:=kz _ _ (ei ..)
lemma LK{h:Type*}[fT h](g)(i:h):g i<=T g:=kz _ _ zF
lemma Pk{H}[fT H]{g:H->R}(hb:0<=b)(h:∀i,g i<=b):T g<=b:=by apply max'_le;grind
def F(v:jG K R)(C:Ch E)(u):=T λi=>sA v<|C u i
lemma y(v:jG K R)(C)(u:E):0<=F v C u:=pk _
lemma EY(v:jG K R)(C)(u:E)(i:J E):sA v (C u i)<=F v C u:=LK (λi=>sA v<|C u i) i
lemma j(v:jG K R)(C)(A:a∈K)(u:E):F v C (a•u)=sA v a*F v C u:=by
 simp[F,Mp,sQ,zT v A];let g:=λi=>sA v<|C u i;let A:=zt v a;apply ly<|Pk (mN A<|pk g)
 <|λi=>mulL (LK _ i) A;let e:T g∈u7 (0:R) _:=max'_mem ..;rcases kB.1 e with e|e;·simp_all[mul_zero,pk _]
 let⟨i,_,h⟩:=mG.1 e;rw[<-h];exact LK (λi=>sA v a*g i) i
lemma Ce.T(h:Ce E U v 1)(k:RI K C u)(p:u≠0)(H:∀i,C u i∈U):F v C u=1:=ly (Pk zl λi=>h.q _ (Em (H i) E)<|k i) (let⟨i,P⟩:=eY C p;(ly (h.q _ (Em (H i) E)<|k i)<|xS<|h.Bw _ (Em (H i) E) (k i) P).s.le.t (EY ..))
lemma Ce.h(h:Ce E U v M){y:J E->E}{r:J E->R}(B:0<=b)(H:∀i,r i∈K) (c:∀i,sA v (r i)*F v C (y i)<=b):F v C (∑i,r i•y i)<=M*b:=Pk (mN h.P.le B) (λj=>(by simp[ig,sY,Mp,sQ,sA];apply h.Vj _ _ B;intro i;rw[KM<|H i,fJ];exact(mulL (EY v C _ j) (zt ..)).t<|c i))
abbrev Ce.e(h:Ce E U v M)(d:∀i j,D (B i) j∈U)(H)(p:∀i,RI K C<|a•B i)(x:RI K C<|a•u)(A)(P:0<=b)(q:∀i,F v C (a•B i)<=b):=(by
 let c:∀i,RI K C<|ft B (λ_=>A) i:=λi=>by rw[sy];exact p i
 let r (i):B.equivFun u i∈K:=by have:=x.c c i;rwa[hO,Dc _ A] at this
 rw[(show a•u=∑i,B.equivFun u i•a•B i by
  conv=>lhs;rhs;rw[<-B.bR u]
  rw[k4];exact Sc rfl λ_ _=>smul_comm ..),sq,mA];exact h.h (mN h.P.le P) r λi=>MM (h.q _ (bC d H i)<|r i) (q i) (y ..) h.P.le:F v C (a•u)<=M^2*b)
def tV(C:Ch E)(i:J E):=tA C i
lemma Mt(C:Ch E)(i j:J E):C (tV C i) j=if i=j then 1 else 0:=by let h:=(tA C).equivFun_self i j;tauto
def AP(v:jG K R)(D C:Ch E)(a:R):=T λi=>F v C<|a•tV D i
lemma S(v:jG K R)(D C:Ch E)(a):0<=AP v D C a:=pk _
abbrev Ce.bound(h:Ce E U v 1)(hu:RI K D u):=by calc _=_:=cA (F v C) (show a•u=∑i,D u i•a•tV D i by let H:=(tA D).bR u;rw[tB] at H;calc _=a•∑i,D u i•tV D i:=by unfold tV;rw[H]
   _=_:=by rw[k4];exact Sc rfl λ_ _=>smul_comm ..)
  _<=1*(AP v D C a*F v D u):=by
   apply h.h (mN (S ..) (y ..)) hu;intro i;rw[Mc];exact MM (LK (λi=>F v C<|a•tV D i) i) (EY ..) (zt ..) (S ..)
  _=_:=om _
lemma Ce.Bs(V:Ce E U v 1)(u:∀a∈U,a∈K)(m:Mtc K D C a)(h:∀i j,D (B i) j∈U)(H:0<=b)(p:∀i,F v C (a•B i)<=b):AP v D C a<=b:=by apply Pk H;intro j;let hc:=V.e h (show∀i,D (tV D j) i∈u7 (0:R) _ by grind[Mt]) (λi=>(m.2 _).1<|rT u<|h i) ((m.2 _).1<|λj=>by rw[Mt];split<;>simp) m.1 H p;grind
lemma LI.T[FD R E](h:LI U D x X s)(V:Ce E U v 1)(u:∀a∈U,a∈K)(m:Mtc K D C a)(H:HS X x t)(ht:0<t)(n:∀l∈X,x l≠0):(#(X.filter λl=>F v C (a•s l•x l)≠AP v D C a):R)<t:=by
 let g (l):=F v C<|a•s l•x l;let Y:=X.filter λl=>g l≠AP v D C a;by_contra! hsmall;let S:Y⊆X:=fb ..;let⟨l,L,hmax⟩:=Y.a0 g<|jY.1<|oh.1 zA;let⟨B,b⟩:=bO ((H.m S LR).Sn hsmall)
 <|λi q=>h.1 i<|S q;apply(mf.1 L).2;refine ly (by let r:=rT u<|h.2 l<|S L;let e:=V.bound (C:=C) (a:=a) r;rwa[V.T r (jH (h.1 l<|S L)<|n l<|S L)<|h.2 l<|S L,mo] at e)
  (V.Bs (B:=B) u m ?_ (y ..) ?_)
 ·intro j k;let⟨p,P,e⟩:=b j;rw[e];exact h.2 _ (S P) _
 intro j;let⟨p,P,e⟩:=b j;grind
def qt(E)[NA E][g8 R E]:=(2*bg E:R)
lemma qG(E)[NA E][g8 R E]:2<=qt E:=by simp[qt,oN]
end
section
variable[FD O E]
lemma Jq(p:HS X x t)(T:0<t)(P:bg E*t<#X)(c:∀i∈X,Ray K C<|x i)(d:∀i∈X,Ray K D<|x i):∃a:R,Mtc K C D a:=by
 let⟨s,S,q⟩:∃s:α->R,(∀i∈X,s i≠0)/\∀i∈X,RI K C<|s i•x i:=by choose! s S hs' using c;use s,S
 let⟨B,H,l,L,b⟩:=FO p T P S;refine KW ?_ ?_ (q _ L) b<|(d _ L).S<|S _ L
 ·intro j;grind[H j]
 intro j;let⟨i,h,e⟩:=H j;grind[(d _ h).S<|S _ h]
lemma KG{c}(u:∀a∈U,a∈K)(h:∀i,c i=tX->Ray K C (x i))(H:∀(I:FS α)(t:R),0<t->(∀i∈I,x i≠0)->∀(D:Ch E)(s:α->R),LI U D x I s->HS I x t->∀a:R,Mtc K D C a->∃z,(#(I.filter<|λi=>c i≠z):R)<=qt E*t):Aw (qt E) U x c:=by
 intro I t T n P X;let⟨D,s,d⟩:=Ik P;let Y:=I.filter λi=>c i≠t3;by_cases y:(#Y:R)<=qt E*t;·use t3
 let⟨a,A⟩:=Jq (X.m (fb ..) LR) T (LL (mulR (by unfold qt;grind[oN E]) T.le)<|ln y) (λi p=>d.c u _ (mf.1 p).1)
 <|λi p=>h i (by simpa using(mf.1 p).2);exact H I t T n D s d X a A
def fE(K)(C)(x:α->E)(i):=(decide<|Ray K C<|x i:dJ)
def Jn(U)(x:α->E)(t)(X Y:FS α):=∀c,Aw (qt E) U x c->∃z:dJ,bg E*t<(#(X.filter λi=>c i=z):R)/\bg E*t<(#(Y.filter λi=>c i=z):R)
end
variable{v:jG K O}{M N:O}{B:s8 (J E) O E}
def xA(v:jG K R)(C D)(a)(u:E):=F v D (a•u)=AP v C D a*F v C u
def tst(v:jG K R)(C D)(a)(x:α->E)(l):=(decide<|∃t:R,t≠0/\RI K C (t•x l)/\xA v C D a (t•x l):dJ)
lemma ti{l}(n:x l≠0)(hb:b≠0)(u:RI K C<|b•x l):tst v C D a x l=tX↔xA v C D a (b•x l):=by
 rw[tst,decide_eq_true_iff];use ?_,zG;rintro⟨t,T,r,E⟩;let e:=((λB=>(by unfold xA at E⊢;rw[smul_comm a<|b/t,j v D B,j v C B,E,Mf]:xA v C D a _))<|r.F (jH T n)
 <|by rwa[sS,divC _ T]);rwa[sS,divC _ T] at e
section
variable[FD O E]{s':α->O}
abbrev LI.J(h:LI U D x X s)(V:Ce E U v 1)(u)(m:Mtc K D C a)(H)(T)(n) (hy:Y⊆X)(c:bg E*t<#Y):=(by by_contra! hne;exact(h.T V u m H T n).neG<|((lu T.le<|oN E).t c.le).t<|Cl.2<|CL zG:∃l∈Y,F v C (a•s l•x l)=AP v D C a)
variable(h:Jn U x t X Y)(hv:Ce E U v 1)(hu:∀a∈U,a∈K)(hm:Mtc K D C a)(ht:0<t)(hc:LI U C x X s)(hd:LI U D x Y s')(hx:HS X x t)(hy:HS Y x t)(hx':∀l∈X,x l≠0)(hy':∀l∈Y,x l≠0)
include h hv hu hm ht hc hd hx hy hx' hy'
lemma Jn.m(r:RI K D u):F v C (a•u)=AP v D C a*F v D u:=by apply ly<|hv.bound r;let p:=hv.bound (C:=D) (a:=a⁻¹)<|(hm.2 _).1 r;rw[iV hm.1] at p;let Q:=mulL p<|S v D C a;rwa[<-mA,<-(show 1=AP v D C a*AP v C D a⁻¹ from by
  let⟨z,X,y⟩:=h _ (by
   refine KG hu (C:=D) ?_ ?_;·exact λl L=>let⟨t,T,r,_⟩:=jI L;⟨t,T,r⟩
   intro I t T n A s L X b B;let d:=AP v A C<|a*b;use (decide<|d=AP v D C a*AP v A D b);apply(Cl.2<|(CL (by intro l h;let⟨i,c⟩:=mf.1 h;by_contra e;apply c;apply Bool.eq_iff_iff.2;rw[ti (n l i) (mz B.1<|L.1 l i) (by rw[tC];exact(B.2 _).1<|rT hu<|L.2 _ i),xA,tC,<-tC a b,oQ λH=>e<|mU _<|mf.2 ⟨i,H⟩,oQ λH=>e<|ur _<|mf.2 ⟨i,H⟩];grind)).t<|j7 (I.filter λl=>F v D (b•s l•x l)≠AP v A D b)<|I.filter λl=>F v C ((a*b)•s l•x l)≠d).t;rw[CA];linarith[L.T hv hu B X T n,L.T hv hu ⟨mz hm.1 B.1,λv=>by rw[B.2,hm.2,tC]⟩ X T n,mulR (qG E) T.le]:Aw (qt E) U x<|tst v D C a x);let⟨l,L,e⟩:=hd.J hv hu hm hy ht hy' (fb ..) y;let⟨L,p⟩:=mf.1 L;let r:=rT hu<|hd.2 l L;let⟨j,J,P⟩:=hc.J hv hu hm.S hx ht hx' (fb ..) X;let⟨J,q⟩:=mf.1 J;let H:=rT hu<|hc.2 j J;let g:=(ti (hx' j J) (mz hm.S.1<|hc.1 j J)<|by rw[tC];exact(hm.S.2 _).1 H).1<|q.t (by rw[<-p,ti (hy' l L) (hd.1 l L) r,xA,e,hv.T r (jH (hd.1 l L)<|hy' l L)<|hd.2 l L,mo]);rwa[xA,tC,i3 hm.1,P,hv.T H (jH (hc.1 j J)<|hx' j J)<|hc.2 j J] at g),om] at Q
end
def c(U:FS R):=(U×ˢ U).image<|λp=>p.1/p.2
lemma Kf(ha:a∈U)(hb:b∈U):a/b∈c U:=mG.2 ⟨(a,b),zG,rfl⟩
def HV(E)[NA E][g8 R E](U):=c<|c<|m E U
lemma Ray.F(h:Ray K C u)(n:u≠0)(H:∀i,C u i∈U):∃r:R,r≠0/\RI K C (r•u)/\∀i,C (r•u) i∈c U:=by
 let⟨j,J⟩:=eY C n;use (C u j)⁻¹,iz J,λi=>?_,λi=>?_
 ·rw[Mp,qw,sQ,<-eC];exact(let⟨a,A,p⟩:=h;by simpa[Mp,sQ,mul_div_mul_left _ _ A] using (K.div_mem (p i)<|p j))
 rw[Mp,qw,sQ,<-eC];exact Kf (H i)<|H j
lemma UJ(b:∀i j,D (B i) j∈U)(l:∀i,Ray K C<|B i)(h:Ray K C u)(hU:∀i,D u i∈U)(n:∀i,B.equivFun u i≠0):∃(B':s8 (J E) R E)(a:R),Mtc K B'.equivFun C a/\∀y,(∀i,D y i∈U)->∀i,B'.equivFun y i∈c (m E U):=by
 let B':=ft B n;let e (y:E)(i:J E):B'.equivFun y i=B.equivFun y i/B.equivFun u i:=by grind[one_smul,om,hO B n y 1 i]
 let⟨a,A⟩:∃a:R,Mtc K B'.equivFun C a:=by
  refine KW ?_ (λi=>by rw[show B' i=_ from sy B n i];exact(l i).S<|n i) ?_ ?_ h
  ·intro j k;rw[Basis.equivFun_self];split<;>simp
  ·intro j;simp[λi=>(e _ i).t<|gj<|n i]
  grind
 use B',a,A,λy hy i=>?_;rw[e];exact Kf (bC b zG i)
 <|bC b zG i
lemma UK[FD R E](Q:HS X x t)(T:0<t)(p:bg E*t<#X)(h:HT U x X)(n:∀i∈X,x i≠0)(r:∀i∈X,Ray K C<|x i):∃(D:Ch E)(s:α->R),LI (HV E U) D x X s/\∀i∈X,RI K C<|s i•x i:=by
 let⟨D,s,d⟩:=Ik h;let⟨B,b,i,P,u⟩:=FO Q T p d.1;let h1 (j:J E):(∀k,D (B j) k∈U)/\Ray K C (B j):=by let⟨l,L,e⟩:=b j;grind[d.2 l L,(r l L).S<|d.1 l L]
 let⟨v,a,H,V⟩:=UJ zG zG ((r i P).S<|d.1 i P) (d.2 _ P) u;let A:=(ft v<|λ_=>H.1).equivFun;let f (l)(L:l∈X):∃c:R,c≠0/\(∀j,A (c•x l) j∈HV E U)/\RI K C (c•x l):=by
  let m:=d.1 _ L;let⟨c,p,q,f⟩:=(H.S.y<|(r _ L).S m).F (jH m<|n _ L)<|V _<|d.2 _ L;refine⟨a*(c*s l),mz H.1<|mz p m,λj=>?_,?_⟩;·rw[tC,tC,hO,Dc _ H.1];exact f j
  rw[tC,tC];exact(H.2 _).1 q
 choose! g hg hg' hg'' using f;exact⟨A,g,⟨hg,hg'⟩,hg''⟩
end Atlas
end FL.FR
section
open FL.Count
open scoped Pointwise
namespace FL.Hm
open FL.Additive
section
variable{ι J L:Type*}[er J][er L]{a:ι->J}{b:ι->L}{E:FS ι}{n:N}{δ:O}
lemma Wy(hδ:0<δ)(p:0<n)(A:#(E.image a)<=n)(B:#(E.image b)<=n)(P:qM (λe=>(a e,b e)) ↑E)(he:δ*(n:R)^2<=#E):∃i:J,∃D⊆E,δ^2*(n:R)^2<=#D/\∀e∈D,∃f∈E,a f=i/\b f=b e:=by
 let s (j:L):=(#(E.filter λe=>b e=j):O);let y:qT b ↑E ↑(E.image b):=λ_ h=>mi _ h;let ta:qT a ↑E ↑(E.image a):=λ_ h=>mi _ h;let V:0<(n:O):=by exact_mod_cast p
 let W:(#E:O)^2<=n*∑e∈E,s (b e):=by
  let u:=g5 (s:=E.image b) (f:=s);have w:∑j∈E.image b,s j=#E:=by unfold s;rw[<-oa,cq y]
  rw[<-w];apply u.t;apply MM (Cl.2 B) _ zL zL;rw[<-k5 y];apply su;intro j _;rw[sq];apply lq;calc _=∑_e∈E.filter λe=>b e=j,s j:=by rw[sK,nE]
               _=_:=Sc rfl λ_ h=>by rw[(mf.1 h).2]
 let⟨i,_,u⟩:∃i∈E.image a,δ^2*(n:O)^2<=∑e∈E.filter<|λe=>a e=i,s (b e):=by apply kU<|(jY.1<|oh.1<|(zL:0<δ*(n:O)^2).te he).image a;rw[sK,nE,k5 ta];apply(mulR (Cl.2 A) zL).t;apply LM _ V;exact(lq<|show (n:O)*(n*(δ^2*n^2))=(δ*(n:O)^2)^2 from zQ).t<|(Pw zL he _).t W
 let U:=E.filter λe=>a e=i;let q:qM b ↑U:=λe h f Q hq=>P (mf.1 h).1 (mf.1 Q).1 zG;use i,E.filter<|λe=>b e∈U.image b,fb ..,?_,zG;rw[<-k1,oa,j2 q];exact u
end
section
open NumberField Height
variable{F:Type*}[Field F][jE F]{C:O}{S:FS<|qW F}
def K(S:FS ..)(C)(x):=(∀v:qX F,v x<=C)/\∀v:qW F,v x<=if v∈S then C else 1
lemma H(S)(hC:1<=C):{x:F|K S C x}.Finite:=by
 let B:=(∏v:qX F,C^v.mult)*∏_v∈S,C;apply(finite_setOfPred_mulHeight₁_le F B).subset;intro x X;let⟨hi,f⟩:=X;change mulHeight₁ x<=B;rw[qY,finprod_eq_prod_of_mulSupport_subset _<|λv V=>by by_contra t;let u:=f v;change v∉S at t;rw[In t] at u;exact V zG];apply MM
 ·exact k6 zF zB
 ·apply k6 zF;grind
 ·positivity
 ·positivity
end
variable{F:Type*}[Field F]{v:jG F O}{a b c d C:O}{p q:F}
structure Step(v:jG F R)(C:R)(p:F)(a b:R):Prop where
 s:0<a
 f:0<b
 n:p≠0
 A:v p*a<=C*b
 B:b<=C*(v p*a)
lemma Step.i(h:Step v C p a b):Step v C p⁻¹ b a:=by
 let W:=v.pos h.n;use h.f,h.s,iz h.n;·rw[jK,iq,Di W];linarith only[h.B]
 rw[jK,iq,<-Md,Li W];linarith only[h.A]
lemma Step.g(h:Step v C p a b):0<=C:=nonneg_of_mul_nonneg_left (h.f.le.t h.B)<|MP (v.pos h.n) h.s
lemma Step.x{D:O}(h:Step v C p a b)(g:Step v D q b c):Step v (C*D) (q*p) a c:=by
 let P:=h.g;let Q:=g.g;use h.s,g.f,mz g.n h.n;·rw[fJ,mA];apply(mulL h.A<|v.nonneg _).t;rw[Mf,mA];exact mulL g.A P
 rw[fJ];apply g.B.t;apply(mulL (mulL h.B<|v.nonneg _) Q).tq;ring
end FL.Hm
end
namespace FL.FR
open Ay RD Sw
variable{L a δ:O}{S:PH L a δ}{B B':RD S}{D:S.Data}{G:SH D.t}{P:B.Ph D}{d:N}{v:B.d d}{w:B'.d d}{T:Ct P G}{ν:N->N}{k J:N}{r:O}
open MeasureTheory
variable{ι:Type*}{F:cC ι}{Y:ι->Vw}{K:N0}{u:Vw}{ε t b:O}{f:RW d}{H:BB d}{η:N0->N0}{N:N0}
namespace Sw
variable{M C:O}{i j:F4}{c:B.W->dJ}{q z:Ix}{R n:N0}
end Sw
end FL.FR
section
open QF
namespace FL.FR.Sw
open Ay RD
variable{ι:Type*}{F:cC ι}{L a δ:O}{S:PH L a δ}{B:RD S}{D:S.Data}{G:SH D.t}{P:B.Ph D}{Y:ι->Vw}{d:N}{v:B.d d}{w:Vw}{J K:N}
namespace Air
section
variable{f:RW d}{H:BB d}{c:B.W->dJ}{η ν:N->N}{M e b:O}{o:Ix}{j n t r:N}
def UD(w:Vw)(G:SH D.t)(v:B.d d)(f:RW d)(c:B.W->dJ)(z)(X:b6 ..):=∀p∈w.y B 2,p∉X->¬B.H G w.j p.1/\∀i,B.lV D (B.o p i)->f (v<|B.o p i)=1->c (B.o p i)=z
def BE (w) (G:SH D.t) (v) (f:RW d)(c) (e):=∃(z:dJ) (X:b6 B.n),UD w G v f c z X/\(#X:O)<=e*(w.R:O)^2
lemma Rh (Z:B.RT) (N:0<w.R)(A:aM w.q w.R 2 (λp=>GE<|B.H G w.j p)<=e/2) {z:dJ}(T:(#((Du v f<|w.A G B 2).filter λl=>c l≠z):O)<=e/2/wd L*w.R):BE w G v f c e:=by
  let I:=(Du v f<|w.A G B 2).filter λl=>c l≠z;let X:=(w.y B 2).filter λp=>B.H G w.j p.1;let Y:=I.biUnion<|w.t 2;refine⟨z,X∪Y,λp a b=>?_,?_⟩
  ·let h:=λd=>b<|mU _<|mf.2 ⟨a,d⟩;refine⟨h,λi u f'=>?_⟩;by_contra V;exact b<|ur _<|j9.2 ⟨B.o p i,mf.2 ⟨mf.2 ⟨MA.2 ⟨u,⟨p,i⟩,rfl,a,h⟩,f'⟩,V⟩,mh.2 ⟨a,i,rfl⟩⟩
  · unfold aM at A;rw[gs,Di zL] at A;let X':(#X:O)<=e/2*(w.R:O)^2:=Ln (Cl.2<|cI po (λp a=>let⟨h,k⟩:=mf.mp a;mf.mpr ⟨Mn.mp h,k⟩) pr.injOn) A;let y:(#Y:O)<=(#I:O)*(wd L*w.R):=by unfold wd;exact_mod_cast kx.t<|(su<|λl _=>IK Z l N 2).t zF
    let j:=wP L;let U:=y.t<|mulR T zL;rw[Dd,Dd,Li j] at U;let H:(#(X∪Y):O)<=(#X:O)+#Y:=by exact_mod_cast j7 X Y
    let Q:(#Y:O)<=e/2*(w.R:O)^2:=lr (xK U) j;linarith
abbrev VT{A:Τ->Prop}(W:∀ᶠ i in Ty J,A i)(K)(E):=(by refine LH (λ_=>gA _) (λa ha=>?_) J K E;apply o3.2;apply f1<|Et.1 W a ha;intro m T;apply f1 T;intro n H;unfold vM aM;rw[gs];apply div_le_of_le_mul₀ (sN _) ha.le;grind:∀ᶠ i in Ty J,Lh J K (λy=>GE<|¬A y) e i)
lemma ot{α:Type*}[er α] (I:b6 α) (Y:b6 Ix) (X:Ix->b6 α)(N:0<t) (H:∑z∈Y,(#(X z):O)<=e*(r:O)^2*t^2):∃V:b6 α,(#V:O)<=e*(r:O)^2/\∀p∈I,p∉V->(#(Y.filter λz=>p∈X z):O)<(t:O)^2:=let V:=I.filter λp=>(t:O)^2<=(#(Y.filter λz=>p∈X z):O);by use V,?_,zG;apply lr _ (zL:0<(t:O)^2);apply Ln _ H;calc _=∑_p∈V,(t:O)^2:=by rw[sK,nE]
    _<=∑p∈V,∑z∈Y,GE (p∈X z):=by grind[gs,su]
    _<=_:=by rw[ka];apply su;intro z _;rw[gs];apply Cl.2;apply CL;grind
def Ye(G:SH D.t)(j)(v:B.d d)(f:RW d)(c:B.W->dJ)(p)(z):=¬B.H G j p.1/\∀i,B.lV D (B.o p i)->f (v<|B.o p i)=1->c (B.o p i)=z
def Wl (G:SH D.t) (v) (f:RW d)(c) (j K t r:N) (o) (e):=∃V:b6 B.n,(#V:O)<=e*(r:O)^2/\∀p:B.n,p.1∈Bx o (K*r)->p∉V->∀q:B.n,q.1∈Bx o (K*r)->q∉V->q.1∈Bx p.1 t->∃z,Ye G j v f c p z/\Ye G j v f c q z
lemma wW{X:Ix->b6 B.n}{p q:B.n}{Y:b6 Ix}(T:Bx p.1 t⊆Y) (P:(#(Y.filter λz=>p∈X z):O)<(t:O)^2) (Q:(#(Y.filter λz=>q∈X z):O)<(t:O)^2):∃z∈Bx p.1 t,p∉X z/\q∉X z:=by by_contra! h;let H:Bx p.1 t⊆(Y.filter λz=>p∈X z)∪Y.filter λz=>q∈X z:=zG;have:=Cl (α:=O)|>.mpr ((CL H).t<|j7 _ _);rw[Cx] at this;push_cast at this;linarith[sN (t:O),CN (α:=O) t]
set_option maxHeartbeats 600000 in
lemma WE{A:Ix->Prop}(N:0<t) (T:t<=r) (E:0<e) (a:∀z,A z->BE ⟨z,t,j⟩ G v f c (e/2/Cp (K+1))) (H:∑z∈Bx o<|(K+1)*r,GE (¬A z)<=e/2/Cp 2*(r:O)^2):Wl G v f c j K t r o e:=by
  let s (z):∃b X,UD ⟨z,t,j⟩ G v f c b X/\ (#X:O)<=(e/2/Cp (K+1)+Cp 2*GE (¬A z))*(t:O)^2:=by
    by_cases U:A z
    ·rw[Go<|not_not.2 U,rx,cP];exact a z U
    rw[gO U,mo];have:=aP<|K+1;exact⟨t3,(Vw.mk z t j).y B 2,λ_ y m=>(m y).elim,(Ju ⟨z,t,j⟩ B 2 N).t
     <|mulR (aD zL)<|sN _⟩
  choose b X F W using s;let⟨V,Z,Q⟩:=ot ((Vw.mk o r j).y B K) _ X N
   <|(by apply (su<|λz _=>W z).t;rw[<-SM,Sa,<-Mu,sK,nE];let C:=aP<|K+1;let D:=aP 2;let h:=mulR (bX (K+1) (N.te T) o) (zL:0<=e/2/Cp (K+1));let f:=mulL H D.le;apply mulR _<|sN _;rw[Mc<|Cp (K+1)*_,<-mA,divC _ C.bW] at h;rw[<-mA,dc _ D.bW] at f;linarith:∑z∈Bx o<|(K+1)*r,(#(X z):O)<=e*(r:O)^2*t^2);refine⟨V,Z,λp a u q d h k=>?_⟩;let⟨z,P,m,l⟩:=wW (λz hz=>bm (by rw[AM];omega)<|ma hz a) (Q p (Mn.2 a) u)<|Q q (Mn.2 d) h;let L:=mX.1 P;exact⟨b z,F z _ (Mn.2<|bm (show t<=2*t by omega) L) m,F z _ (Mn.2<|bm (show t+t<=2*t by omega)<|ma k L) l⟩
def tag(P:B.Ph D)(v:B.d d)(f:RW d)(c:B.W->dJ)(z)(T)(l):=Aq T P l/\B.lV D l/\f (v l)=1/\c l=z
def DZ (B:RD S) (o) (r:N) (b) (i) (h:B.W->Prop):=∃E:b6 B.n,b*(r:O)^2<=#E/\∀p∈E,p.1∈Bx o (2*r)/\h (vi B i p)
variable{j₀:N->N}
def SK(P:B.Ph D)(v)(f:RW d)(H) (J K)(M b)(j₀:N->N)(T)(x:Τ):=∀c∈oO M P v H<|j₀ x.1,∀r≥x.1,Bx x.2.2 (K*r)⊆Bx 0 (J*x.2.1)->∀z:dJ,DZ B x.2.2 r b 0 (tag P v f c z T)->DZ B x.2.2 r b 1 (tag P v f c !z<|Ac T)->dF
set_option maxHeartbeats 600000 in
lemma Rc(u:Sv P G (Ty J)<|mV η)(T:Frm)(h:0<b) (A:∀e:R0,0<e->∀ᶠ i in Ty J,∀c∈oO M P v H<|j₀ i.1,BE (mV η i) G v f c e):∃k,∀ᶠ x in Ty J,SK P v f H J k M b j₀ T x:=by
 let⟨Z⟩:=P.y.r;let W:=P.A.trans T;let⟨d,U⟩:∃d:R0,∀{p o:Ix}{r:N0},p∈Bx o (2*r)->AJ (W<|iR p) (W<|iR o)<=d*r:=by refine⟨4*‖W.toContinuousLinearMap‖,λ{p o r}h=>?_⟩;apply(xM _ _).2.t;rw[<-mS,<-iS];let H:=W.toContinuousLinearMap.a8<|iR<|p-o;let V:=il.2 h;push_cast at V;change‖W _‖<=_ at H;linarith[mulL V<|Ng W.toContinuousLinearMap]
 let⟨K,L₀⟩:=CX W<|18*d;let⟨N,O⟩:=CX W 16;let⟨l,H',Y⟩:=JW B W;let e:=min (b/2)<|Bp L 2 b*Bp L 2 b/(4*l);let E:0<e:=by have:=By L 2 h;bound
 have:=aP<|K+1;have:=aP 2;let⟨m,X⟩:=Gj P Z G T;let⟨n,Q⟩:=Gj P Z G<|Ac T;refine⟨K+1,?_⟩;filter_upwards[u.q,u.t.ev X,u.t.ev Q,(let m:=uP m n;(by
  filter_upwards[u.q,(TL J).ev<|EG<|2*N*(m+1),u.V.ev<|gx<|show(0:R0)<1/(2*N+1) by positivity] with x n A B;change 0<x.1 at n;change(G.s _:R0)/x.1<1/(2*N+1) at B;rw[div_lt_div_iff₀ zL zL,om] at B;let H:G.s (η x.1)*(2*N+1)<x.1:=by exact_mod_cast B
  rcases la m _ with t|t
  ·rw[e8 t];nlinarith
  rw[mq t];nlinarith:∀ᶠ x in Ty J,N*(max m (G.s<|η x.1)+1)<=x.1)),VT (A (e/2/Cp (K+1)) zL) (K+1) (zL:0<e/2/Cp 2)] with x a g w S H;intro c C r F R d' I D;let i:F4:=0;let j:F4:=1;let P₀:0<r:=(show 0<x.1 from a).te F;let s:=uP (uP m n)<|G.s<|η x.1;let o:=x.2.2;let y:=W<|iR o;let⟨V,Z',Q'⟩:=WE (j:=η x.1) (t:=x.1) (c:=c) (o:=o) (K:=K) (v:=v) (f:=f) (G:=G) a F E (λ_ z=>z c C)<|H r P₀ R;let safe (p:B.n)(a:p.1∈Bx o (K*r))(b:p∉V):=(Q' p a b p a b<|by simp[BL]).bJ.1.1;let⟨E₁,t₁,a₁⟩:=I;let⟨E₂,t₂,a₂⟩:=D;let u₁:FJ B o K W y r s (d*r) V E₁ i<|tag P v f c d' T:=by
  refine uh (λz k=>L₀<|by rw[mA];exact k) ?_
  <|λp a=>⟨U (a₁ _ a).1,(a₁ _ a).2⟩;exact λz b=>let⟨⟨a,t⟩,h,_⟩:=aW.1 b;g s (by change uP m (G.s<|η x.1)<=s;unfold s;omega) z i (safe z a t) h
 let B' (a)(k:e<=a):=Z'.t<|mulR k<|sN _;obtain⟨p,hp,q,hq,_,D⟩:=If Z P₀ Y H' (λp a=>(a₁ _ a).1) t₁ h (λp a=>(a₂ _ a).1) t₂ h (B' _<|mL _ _) (B' _<|mL _ _) (B' _<|mH _ _) u₁ (by
  refine uh (λz k=>L₀<|by rw[mA];exact(Gu (AK B W) z y).ge.t k) ?_
  <|λp a=>⟨(Gu (AK B W) p y).le.t<|U (a₂ _ a).1,(a₂ _ a).2⟩;intro z b;let⟨⟨a,t⟩,h,_⟩:=aW.1 b;exact w s (by change uP n (G.s<|η x.1)<=s;unfold s;omega) z j (safe z a t) h);let⟨⟨a,t⟩,_,p₁,p₂,p₃⟩:=aW.1 hp;let⟨⟨b,v⟩,_,q₁,q₂,q₃⟩:=aW.1 hq;let⟨z,⟨_,I⟩,_,L'⟩:=Q' p a t q b v<|bm S<|O (by rw[CA,N0.cast_one];exact D);exact(show d'≠!d' by cases d'<;>decide)<|p₃.s.t<|(I 0 p₁ p₂).t<|(L' 1 q₁ q₂).s.t q₃
end
variable{f:RW d}{H:BB d}{c:B.W->dJ}{η ν:N->N}{M e b:O}{o:Ix}{j n t r:N}{j₀:N->N}
abbrev Hc(h:BK D v f H){i y T}(u:∀p,Ff P v f p->Aq T P (tO B i p)) (L:e*(r:O)^2<=#(vs B c (Po (EP ν G P v f n) o r) i y)):=(by
 let Z:=vs B c (Po (EP ν G P v f n) o r) i y;let U (p)(a:p∈Z):=Me.1 (mf.1 a).1;use Z.image B.ku,?_,?_
 ·rw[j4];·exact L
  exact λx h z w k=>(mT (U x h).2.1.1).1.s.t<|(cA _ k).t (mT (U z w).2.1.1).1
 intro p a;obtain⟨q,j,rfl⟩:=mG.1 a;let⟨a,b⟩:=U q j;let m:=mT b.1.1;exact⟨by rw[m.1];exact a,u q b.1,P.y.c m.2 _,Jv h b.1.1 i,(mf.1 j).2⟩:DZ B o r e i<|tag P v f c y T)
lemma g (h:MB G v f H){k:N0}{r:O}(B:Sg S k r)(s:Sv P G U<|bV ν) (u:Sv P G (Ty J)<|mV η) (d:1<=M) (D:1<=J):∃b:O,0<b/\∃U₀:N0,1<=U₀/\∃j₀:N0->N0,∀ᶠ x in Ty J,Fa ν G P v f H U₀ M b j₀ x:=by let⟨b,e,F⟩:=Qw h s J;let⟨j₀,A⟩:∃j:N0->N0,∀e:O,0<e->∀ᶠ i in Ty J,∀c∈oO M P v H<|j i.1,BE (mV η i) G v f c e:=let⟨j,W⟩:=h.j B u d 2;let⟨Z⟩:=P.y.r;⟨j,λe E=>let:=wP L;f3 (W (e/2/wd L) zL) u.q ((u.s 2).eventually<|gx<|Hp E) λi A N Q=>λc C=>let⟨z,H⟩:=A c C;Rh Z N Q.le H⟩;let⟨m,E⟩:=Rc u (NC P v f) (zL:0<b/16) A;let U₀:=2*m+2;let g:∀ᶠ t in GV,t.1<=t.2/U₀:=o3.2 (.of_forall λt=>(EG t).fm<|(N0.tendsto_div_const_atTop<|by omega).aU UL);refine⟨b,e,U₀,by unfold U₀;omega,j₀,?_⟩;filter_upwards[F,E,(Et.2 λε he=>f1 (by tauto)<|λt T=>f2 T ((eG 0).fm UL)<|λn hn hn'=>by simp_all:∀ᶠ x in Ty J,(λb=>b.1<=b.2/U₀) (x.1,x.2.1)),(TL J).ev<|eG 0] with x X a w j;refine⟨j,w,X _ LR<|w.t<|N0.div_le_self _ _,?_⟩;intro Z c C R Q p;let k:=N0.mul_div_le x.2.1 U₀;unfold U₀ at k p Z;exact⟨X R Q ze,λz l h'=>a c C R Q (λz l=>bm (Ln (by nlinarith)<|np _ D)<|ma l Z) z (Hc h.V (λ_ g=>g.2.1) l)<|Hc h.V (λ_ g=>g.2.2) h'⟩
end Air
end FL.FR.Sw
end
namespace FL.FR
namespace Atlas
open Module NumberField
variable{E:Type*}[NA E][g8 O E]{K:jD QQ O}{a b d t ε:O}{α:Type*}{x:α->E}{U V:FS O}{X Y:FS α}{C D A:Ch E}{u w:E}{s:α->O}{v:jG K O}{M N:O}{B:s8 (J E) O E}{z:E}{r p q:O}
open FL.Hm
structure CE(u w z:E)(a b:R):Prop where
 l:a≠0
 g:b≠0
 e:z=a•u+b•w
 k:∀c d:R,z=c•u+d•w->c=a/\d=b
lemma CE.S(h:CE u w z a b)(P:p≠0)(Q:q≠0)(H:r≠0):CE (p•u) (q•w) (r•z) (r*a/p)<|r*b/q:=by
 use i9 (mz H h.l) P,i9 (mz H h.g) Q;·grind[h.e,smul_add,sS,divC _ P,divC _ Q]
 intro c d e;let U:=cA (r⁻¹•.) e;rw[iV H,g9,sS,sS,sS,sS] at U;grind[h.k _ _ U]
lemma CE.T(h:CE u w z a b)(hu:RI K C u)(hw:RI K C w)(Z:RI K C z):a∈K/\b∈K:=by let p:=pJ (I:=jS) (z:=λs:dJ=>if s then u else w) (r:=λs:dJ=>if s then a else b) zG Z<|xJ h.e;simp at p;grind[h.k _ _ p]
lemma CE.y(h:CE u w z a b)(hu:∀i,C u i∈U)(hw:∀i,C w i∈U)(hz:∀i,C z i∈U):a∈m E U/\b∈m E U:=by
   let r:=λs:dJ=>if s then a else b;let y:=λs:dJ=>if s then u else w;let H (i:dJ):r i∈m E U:=by
    refine ur _<|LV (C:=C) (u:=z) (y:=y) ?_ ?_ ?_ ?_ i;·grind
    ·grind
    ·grind[Fintype.sum_bool,h.e]
    grind[Fintype.sum_bool,k]
   use H tX,H t3
def ep(v)(C)(M)(u w z:E)(a b):=Step v M (tK K a) (F v C u) (F v C z)/\Step v M (tK K b) (F v C w) (F v C z)
lemma HP(A:a∈K)(Q:p∈K)(P:p≠0)(H:r∈K)(U:r≠0)(h:Step v M (tK K<|r*a/p) (F v C<|p•u)<|F v C<|r•z):Step v M (tK K a) (F v C u)<|F v C z:=by
 let V:=zP v H U;let e:v (tK K<|r*a/p)*F v C (p•u)=sA v r*(v (tK K a)*F v C u):=by change sA v (r*a/p)*_=_;rw[j v C Q,<-mA,<-zT v zB,divC _ P,zT v H,mA];rfl
 let s:=h.s;let f:=h.f;rw[j v C Q] at s;rw[j v C H] at f;use pg s (zP v Q P).le,pg f V.le,KN A<|λq=>h.n<|by simp[q]
 ·apply LM _ V;rw[<-e,Mf<|sA v r,<-j v C H];exact h.A
 apply LM _ V;rw[Mf (sA v r) M,<-e,<-j v C H];exact h.B
def aF(v:jG K R)(C)(M)(u w z:E):=∀p q r:R,p≠0->q≠0->r≠0->RI K C (p•u)->RI K C (q•w)->RI K C (r•z)->∀a b,CE (p•u) (q•w) (r•z) a b->ep v C M (p•u) (q•w) (r•z) a b
def Std(K)(C)(u:E)(p:R):=u≠0/\p≠0/\RI K C (p•u)
lemma Std.change(h:Std K C u p)(P:r≠0)(H:RI K C<|r•u):p/r∈K:=H.F (jH P h.1)
<|by rw[sS,divC _ P];exact h.2.2
lemma UM(W:Std K C u p)(t:Std K C w q)(Z:Std K C z r)(h:∀a b,CE (p•u) (q•w) (r•z) a b->ep v C M (p•u) (q•w) (r•z) a b):aF v C M u w z:=by
 intro i j k Q J H U V P a b E;let⟨A,c⟩:=E.T U V P;let e:=E.S (i9 W.2.1 Q) (i9 t.2.1 J)
 <|i9 Z.2.1 H;rw[sS,sS,sS,divC _ Q,divC _ J,divC _ H] at e;let T:=h _ _ e;let B:(r/k)•k•z=r•z:=by rw[sS,divC _ H]
 exact⟨HP A (W.change Q U) (i9 W.2.1 Q) (Z.change H P) (i9 Z.2.1 H)<|by grind[sS,divC _ Q,T.1],HP c (t.change J V) (i9 t.2.1 J) (Z.change H P) (i9 Z.2.1 H)<|by grind[sS,divC _ J,T.2]⟩
def lM(v:jG K R)(C)(x:α->E)(X:FS α)(M):=∀i∈X,∀j∈X,∀k∈X,aF v C M (x i) (x j)<|x k
abbrev Ce.j(h:Ce E U v M)(c:a∈m E U)(A)(n)(P)(Q)(l:p<=M^2*q)(r:q<=M^2*p):=(by
 use P,Q,KN A n;·exact(MM (h.q _ c A) l P.le h.P.le).tq zQ
 calc _<=M^2*p:=r
  _<=M*v _*(M^2*p):=lu zG<|h.Bw _ c A n
  _=_:=zQ:Step v (M^3) (tK K a) p q)
lemma Ce.c(h:Ce E U v M)(l:LI U D x X s)(n:∀i∈X,x i≠0)(r:∀i∈X,RI K C<|s i•x i)(m:∀i∈X,∀j∈X,F v C (s i•x i)<=M^2*F v C (s j•x j)):lM v C x X<|M^3:=by let S (i)(hi:i∈X):Std K C (x i)<|s i:=⟨n _ hi,l.1 _ hi,r _ hi⟩;let p (i)(hi:i∈X):=(λh U=>let⟨i,H⟩:=eY C U;(zP v (h i) H).te (EY ..)) (r i hi)<|jH (l.1 i hi)<|n i hi;exact λi hi j J k H=>UM (S _ hi) (S _ J) (S _ H)<|λa b e=>let⟨P,q⟩:=e.T (r _ hi) (r _ J)<|r _ H;let⟨A,B⟩:=e.y (l.2 _ hi) (l.2 _ J)<|l.2 _ H;⟨h.j A P e.l (p _ hi) (p _ H) (m i hi k H)<|m k H i hi,h.j B q e.g (p _ J) (p _ H) (m j J k H)<|m k H j J⟩
abbrev Jn.c[FD R E]{S}(h:Jn U x t X Y)(V)(u:∀a∈U,a∈K)(m:Mtc K D C a)(T)(c:LI U C x X s)(d:LI U D x Y S)(q)(Q) (H)(y):=(by
 let⟨P,p⟩:∃P:Ch E,LI U P x Y<|λl=>a*S l:=⟨(ft (tA D)<|λ_=>m.1).equivFun,λl L=>mz m.1<|d.1 _ L,λl L i=>by rw[tC,hO,tB,Dc _ m.1];exact d.2 _ L _⟩;let r (l)(L:l∈Y):=rT u<|d.2 l L;let he (l)(L:l∈Y):F v C ((a*S l)•x l)=AP v D C a:=by rw[tC,h.m V u m T c d q Q H y<|r l L,V.T (r l L) (jH (d.1 l L)<|y l L)<|d.2 l L,mo]
 simpa using (show lM v C x Y<|1^3 by
  apply V.c p y
  ·intro l L;rw[tC];exact(m.2 _).1<|r l L
  grind):lM v C x Y 1)
def dr(v:jG K R)(C)(x:α->E)(X:FS α)(s:α->R)(M):=X.filter λj=>∃i∈X,M^2*F v C (s j•x j)<F v C (s i•x i)
section
variable[FD O E]{W:FS<|jG K O}
lemma TU(T:∀v∈W,Ce E U v M)(L:LI U D x X s)(hn:∀i∈X,x i≠0)(r:∀i∈X,RI K C<|s i•x i)(J:HS X x t)(ht:0<t):∃Z:FS α,(#Z:R)<=#W*t/\∀v∈W,lM v C x (X\Z)<|M^3:=by
 let Z:=W.biUnion λv=>dr v C x X s M;use Z,?_,λv V=>?_
 ·let P (v)(V:v∈W):=(show(#(dr v C x X s M):R)<t from by
  let g (l):=F v C<|s l•x l;let Y:=dr v C x X s M;by_contra! hsmall;let S:Y⊆X:=fb ..;let⟨l,q,m⟩:=Y.a0 g<|jY.1<|oh.1 zA;let⟨B,b⟩:=bO ((J.m S LR).Sn hsmall)
  <|λi H=>L.1 i<|S H;let⟨_,i,H,Q⟩:=mf.1 q;apply Q.neG;let e (j):(∀k,D (B j) k∈U)/\RI K C (B j)/\F v C (B j)<=g l:=by let⟨p,u,w⟩:=b j;grind[L.2 _<|S u,r _<|S u,m _ u]
  let P:=(T _ V).e (λj=>(e j).1) (λj=>kA<|kA<|L.2 _ H j) (λj=>by rw[gE];exact(e j).2.1) (by rw[gE];exact r _ H) Oz (y ..)
   (λj=>by rw[gE];exact(e j).2.2);rwa[gE] at P);apply(Cl.2 (kx:#Z<=_)).t;rw[oa];exact(su<|λi H=>(P _ H).le).tq zF
 let S:X\Z⊆X:=kh;apply(T _ V).c (D:=D) (s:=s) ⟨λi H=>L.1 i<|S H,λi H=>L.2 i<|S H⟩ zG zG;exact λi H j z=>lN λh=>(kg.1 z).2<|j9.2 ⟨v,V,mf.2 zG⟩
end
section
variable[jE K]{S:FS<|qW K}
def xr(S:FS<|qW K):=show FS _ from(jS.image<|λv:qX K=>v.1)∪(S.image<|λv=>v.1)
structure Py(S:FS<|qW K)(C:Ch E)(u w z:E):Prop where
 l:Ray K C u
 g:Ray K C w
 k:Ray K C z
 f:∀v:qW K,v∉S->aF v.1 C 1 u w z
structure RY(S:FS<|qW K)(C:Ch E)(M:R)(u w z:E):Prop where
 e:Py S C u w z
 g:∀v∈xr S,aF v C M u w z
lemma RY.f(h:RY S C M u w z)(v):aF v.1 C (if v∈S then M else 1) u w z:=by
 split
 ·rename_i V;exact h.g v.1<|ur _<|mi _ V
 exact h.e.f v<|by trivial
abbrev RY.h(h:RY S C M u w z)(v:qX K):=h.g v.1<|mU _ zG
lemma Qm[FD R E]{B}(h:Jn U x t X Y)(u:∀a∈U,a∈K)(T:0<t)(c:LI U C x X s)(d:LI U D x Y B)(p:HS X x t)(Q:HS Y x t) (P:∀l∈X,x l≠0)(y:∀l∈Y,x l≠0) (w:∀v:qW K,v∉S->Ce E U v.1 1):∀i∈Y,∀j∈Y,∀k∈Y,Py S C (x i) (x j)<|x k:=by
 let⟨a,A⟩:∃a:R,Mtc K D C a:=by let⟨z,p,Z⟩:=h _ (show Aw (qt E) U x<|fE K C x from by refine KG u (λ_ H=>jI H) ?_;intro I t T _ D s d _ a A;let e:I.filter λi=>fE K C x i≠tX=∅:=filter_false_of_mem λi H W=>W<|jL<|A.y<|d.c u i H;use tX,?_;rw[e,kH,cz];grind[mN,qG E,T.le]);let⟨l,L⟩:=jY.1<|oh.1<|(MP (d1.te<|oN E) T).trans p;let⟨L,e⟩:=mf.1 L;exact Jq (Q.m (fb ..) LR) T Z (λi H=>(d.c u) _ (mf.1 H).1)
  <|λi H=>jI<|(mf.1 H).2.t<|e.s.t<|jL<|(c.c u) l L
 let e (l)(L:l∈Y):=A.y<|d.c u _ L;exact λi H j J k V=>⟨e _ H,e _ J,e _ V,λv g=>h.c (w _ g) u A T c d p Q P y i H j J k V⟩
lemma Qk(S:FS<|qW K)(U)(E:Type*)[NA E][g8 R E]:∀ᶠ M:R in aT,∀v∈xr S,Ce E (HV E U) v M:=(eF _).2 λ_ _=>eg ..
abbrev RJ[FD R E](V:∀v∈xr S,Ce E (HV E U) v M)(T:0<t)(H:Sp X x->HT U x X)(P:HS X x t)(n:∀i∈X,x i≠0)(C):=show∃Z:FS α,(#Z:R)<=_*t/\∀i∈X\Z,∀j∈X\Z,∀k∈X\Z,Py S C (x i) (x j) (x k)->RY S C (M^3) (x i) (x j) (x k) by
 let Y:=X.filter λi=>Ray K C<|x i;let⟨Z,z,e⟩:∃Z:FS α,(#Z:R)<=(bg E+#(xr S))*t/\∀v∈xr S,lM v C x (Y\Z)<|M^3:=let y:=fb ..;by
  by_cases c:bg E*t<#Y
  ·let S:=P.m y LR;let⟨D,s,p,P⟩:=UK S T c ((H<|(S.Sn<|(lu T.le<|oN E).t c.le).m y).M (uJ _) y) zG<|λ_ h=>(mf.1 h).2;let⟨Z,z,e⟩:=TU V p zG P S T;use Z,z.t<|mulR (aD<|zl.t<|oN E) T.le
  use Y,(lN c).t zB;simp[lM]
 let y (i)(h:i∈X\Z)(hr:Ray K C<|x i):i∈Y\Z:=zG;exact⟨Z,z,λi h j J k q p=>⟨p,λv w=>e v w _ (y _ h p.l) _ (y _ J p.g) _<|y _ q p.k⟩⟩
end
section
def BA(K)(C)(x:E):=(if h:Ray K C x then h.choose else 1:O)
abbrev iK(K)(C)(x:E):=(by grind[BA]:BA K C x≠0)
abbrev Ray.P(h):=(by rw[BA,Dp h];grind:RI K C<|BA K C u•u)
variable[jE K]{S:FS<|qW K}
abbrev RY.W(h:RY S C M u w z)(he:CE _ _ (BA K C z•z) a b)(hv:aF v C N u w z):=hv _ _ _ (iK K C u) (iK K C w) (iK K C z) h.e.l.P h.e.g.P h.e.k.P _ _ he
variable{n m:N0}
def MZ(S:FS<|qW K)(M:O)(v:jG K O)(d:O):=v∈xr S/\d=M∨∃p:qW K,p∉S/\v=p.1/\d=1
structure Drv(S:FS<|qW K)(C:Ch E)(M:O)(n:N0)(u w:E)(p:O):Prop where
 e:p∈K
 g:p≠0
 k:∀v d,MZ S M v d->Step v (d^n) (tK K p) (F v C u) (F v C w)
lemma Drv.i(h:Drv S C M n u w p):Drv S C M n w u p⁻¹:=by use K.inv_mem h.e,iz h.g,λv d e=>?_;rw[show tK K p⁻¹=(tK K p)⁻¹ by apply pa;change↑(tK K _)=(↑(tK K p):O)⁻¹;rw[cK<|K.inv_mem h.e,cK h.e]];exact(h.k v d e).i
lemma Drv.o(h:Drv S C M n u w p)(g:Drv S C M m w z q):Drv S C M (n+m) u z<|q*p:=⟨K.mul_mem g.e h.e,mz g.g h.g,λv d e=>by rw[KM g.e,cS];exact(h.k v d e).x<|g.k v d e⟩
def rate(S:FS<|qW K)(q:1<=M):=(H S<|jM (n:=8) q).toFinset.image<|λx:K=>(x:O)
lemma Drv.y(h:Drv S C M n u w p)(g:Drv S C M n u w a)(q:1<=M)(k:n<=4):p/a∈rate S q:=by
 let W:=g.i.o h;let d (v t)(e:MZ S M v t):v (tK K<|p*a⁻¹)<=t^8:=by let c:=W.k v t e;exact(lr c.A c.f).t<|jC (by rcases e with⟨_,rfl⟩|⟨_,_,_,rfl⟩<;>first|assumption|exact LR)<|show n+n<=8 from zR
 refine mG.2 ⟨_,?_,(cK W.e).t (DQ p a).s⟩;simp only[Set.Finite.mem_toFinset,Set.mem_ofPred_eq];use λv=>d v.1 M (.inl ⟨mU _ zG,rfl⟩);intro v;split;·exact d v.1 M (.inl ⟨ur _<|mi _<|by assumption,rfl⟩)
 simpa[FinitePlace.coe_apply] using d v.1 1 (.inr ⟨v,by assumption,rfl,rfl⟩)
lemma TC{I L:Type*}{T:FS I}(l:I->L)(y:L->E)(b:I->O)(h:∀e∈T,Drv S C M n (y<|l e) w<|b e)(q:1<=M)(k:n<=4):∃r:L->O,∀e∈T,r (l e)≠0/\b e/r (l e)∈rate S q:=by
 let V:∀i∈T.image l,∃r:O,r≠0/\∀e∈T,l e=i->b e/r∈rate S q:=by intro i x;obtain⟨f,H,rfl⟩:=mG.1 x;use b f,(h f H).g;intro e A E;let W:=h e A;rw[E] at W;exact W.y (h _ H) q k
 choose! r p P using V;exact⟨r,λe t=>⟨p _<|mi _ t,P _ (mi _ t) _ t rfl⟩⟩
abbrev RY.G(h:RY S C M u w z)(R:CE (BA K C u•u) (BA K C w•w) (BA K C z•z) a b):=(by
 let W (v d)(x:MZ S M v d):=h.W R (show aF v C d u w z by
  rcases x with⟨H,rfl⟩|⟨p,H,rfl,rfl⟩;·exact h.g _ H
  exact h.e.f _ H);let⟨p,q⟩:=R.T h.e.l.P h.e.g.P h.e.k.P;exact⟨⟨p,R.l,λv d e=>by rw[pow_one];exact(W v d e).1⟩,q,R.g,λv d e=>by rw[pow_one];exact(W v d e).2⟩:Drv S C M 1 (BA K C u•u) (BA K C z•z) a/\Drv S C M 1 (BA K C w•w) (BA K C z•z) b)
end
open Infinity
variable{I L:Type*}{R:L->Hm.V}{A':I->F4->L}{m:L->O}{k:N0}[jE K]{S:FS<|qW K}
def Fh(A')(m)(x:L->E)(i:I):=CE (x<|A' i 0) (x<|A' i 1) (x<|A' i 2) (1-wG A' m i 2)<|wG A' m i 2
set_option maxHeartbeats 600000 in
lemma RQ(S:FS<|qW K)(E:Type*)[NA E][g8 O E](q:1<=M)(k:N0)(e:0<ε):∀ᶠ n:N0 in aT,∀(C:Ch E){I L:Type*}(T:FS I)(A':I->F4->L) (m:L->O)(R:L->Hm.V)(x:L->E),Model A' m k R->(∀j,#(T.image<|λi=>A' i j)<=n)->(∀i∈T,Fh A' m x i)->(∀i∈T,RY S C M (x<|A' i 0) (x<|A' i 1)<|x<|A' i 2)->(#T:O)<ε*(n:O)^2:=by
 let V:=rate S q;filter_upwards[Jo k (pz e.bW)<|(V×ˢV).image λp=>(p.1⁻¹,p.1⁻¹*p.2),eG 0] with n u p;intro C I L T A' m R x r t U s;let⟨P,v,Q⟩:=r.b;let g (j:F4) i:=A' i j;let f (l:L):=BA K C<|x l;let F (l):f l≠0:=iK _ _ _;let y (l):=f l•x l;let a i:=f (g 2 i)*(1-wG A' m i 2)/f (g 0 i);let b i:=f (g 2 i)*wG A' m i 2/f (g 1 i);let D (i)(h:i∈T):Drv S C M 1 (y<|g 0 i) (y<|g 2 i) (a i)/\Drv S C M 1 (y<|g 1 i) (y<|g 2 i) (b i):=(s _ h).G<|(U _ h).S (F _) (F _)<|F _;by_contra! h;let⟨l,H,d,T',X⟩:=Wy e p (t 0) (t 1) (r.p 0 1 zF).injOn h;have h0:0<(n:O):=by exact_mod_cast p
 let _:ct I:=(jY.1<|oh.1<|(zL:0<ε^2*(n:O)^2).te T').to_subtype.map po;let W (b)(h:b∈H.image (g 1)):∃j∈T,g 0 j=l/\g 1 j=b:=by obtain⟨i,t,rfl⟩:=mG.1 h;exact X _ t
 choose! k kT kb using W;let B (b'):=(a<|k b')⁻¹*b (k b');let Z (i):=B (g 1 i)*(b i)⁻¹;let A (i):=Z i*a i;let wb (i)(t:i∈H):Drv S C M 2 (y<|g 1 i) (y l)<|B<|g 1 i:=by let i':=mi (g 1) t;let⟨j,J⟩:=D _<|kT _ i';let E:=J.o j.i;rw[(kb _ i').1,(kb _ i').2] at E;exact E
 let wz (i)(t:i∈H):Drv S C M 3 (y<|g 2 i) (y l)<|Z i:=(D _<|d t).2.i.o<|wb i t;let wa (i)(t:i∈H):Drv S C M 4 (y<|g 0 i) (y l)<|A i:=(D _<|d t).1.o<|wz i t;let⟨X,PX⟩:=TC (g 0) y A wa q LR;let⟨Y,PY⟩:=TC (g 2) y Z wz q zR;let η (s:L->O) l:=(s l*f l)⁻¹;let χ s:=SL R<|η s;let hh (s)(j:F4):#(H.image<|χ s∘g j)<=n:=by rw[<-k3];exact kq.t<|(CL<|image_subset_image d).t<|t j
 let ha (i)(h:i∈H):η X (g 0 i)≠0:=iz<|mz (PX i h).1<|F _;let hb (i)(h:i∈H):η B (g 1 i)≠0:=iz<|mz (wb i h).g<|F _;apply T'.not_gt;apply u H P _ _ _ (hh X 0) (hh B 1) (hh Y 2) (Re r Q ha) v;·intro i hi j hj H;apply r.p 0 1 zF;exact k7 (sj r (ha i hi) (ha j hj)<|cA lg H)<|sj r (hb i hi) (hb j hj)<|cA k9 H
 intro i h;let x:=A i/X (g 0 i);let z:=Z i/Y (g 2 i);let J:=i9 (wa i h).g (PX i h).1;refine⟨_,mG.2 ⟨(x,z),mm.2 ⟨(PX i h).2,(PY i h).2⟩,rfl⟩,iz J,?_⟩;change χ X _+x⁻¹•χ B _=(x⁻¹*z)•χ Y _;rw[tC,<-iV J<|χ X<|g 0 i,<-g9];apply cA (x⁻¹•.);have c (t)(l):χ t l=(t l*f l)•R l:=by simp[χ,SL,η]
 rw[c,c,c,sS,sS,<-mA,divC _ (PX i h).1,<-mA,divC _ (PY i h).1];have e:Z i*b i=B (g 1 i):=by unfold Z;rw[mA,gK (D _<|d h).2.g,mo]
 have q:A i*f (g 0 i)=Z i*f (g 2 i)*(1-wG A' m i 2):=by unfold A a;rw[mA,divC _<|F _,<-mA]
 rw[q,<-e,show Z i*b i*f (g 1 i)=Z i*f (g 2 i)*wG A' m i 2 by unfold b;rw[mA,divC _<|F _,<-mA],r.n i 2,g9,sS,sS]
end Atlas
open Ay RD Sw
section
variable{L a δ:O}{S:PH L a δ}{B B':RD S}{D:S.Data}{G:SH D.t}{P:B.Ph D}{d:N}{v:B.d d}{w:B'.d d}{T:Ct P G}{ν:N->N}{k J:N}{r:O}
open MeasureTheory
variable{ι:Type*}{F:cC ι}{Y:ι->Vw}{K:N0}{u:Vw}{ε t b:O}{f:RW d}{H:BB d}{η:N0->N0}{N:N0}
namespace Sw
variable{M C:O}{i j:F4}{c:B.W->dJ}{m n R:N0}{p q z:Ix}{X Y':FS Ix}{a₁:dJ}
section
open Atlas NumberField
variable{F₀:jD QQ O}[jE F₀]{places:FS<|qW F₀}{W:Atlas.Ch<|LS H}{P':B.Ph D}{T':Ct P' G}
def tp(P:B.Ph D)(v)(H:BB d)(z)(i):=gb P v H<|tO B i z
def PI(P:B.Ph D)(v)(H:BB d)(places:FS<|qW F₀)(W)(M)(z:Ix):=RY places W M (tp P v H z 0) (tp P v H z 1)<|tp P v H z 2
def wT(P:B.Ph D)(v)(H:BB d)(places:FS<|qW F₀)(W)(z:Ix):=Py places W (tp P v H z 0) (tp P v H z 1)<|tp P v H z 2
lemma mF{I L:Type*}{A}{m:L->O}{E:Type*}[NA E][g8 O E][FD O E]{x:L->E}(T:∀i,Ij<|m∘A i)(r:∀y,eu x y∈rr A m) (i:I)(c:∀a b:O,x (A i 2)=a•x (A i 0)+b•x (A i 1)->a+b=1/\a*m (A i 0)+b*m (A i 1)=m (A i 2)):Fh A m x i:=by
 let t:=wG A m i 2;let e:x (A i 2)=(1-t)•x (A i 0)+t•x (A i 1):=let B:=s7 O E;B.ext_elem (λj=>let h:=wE T (r<|B.coord j) i 2;by change B.coord j (x<|A i 2)=B.coord j (x<|A i 0)+t*(B.coord j (x<|A i 1)-B.coord j (x<|A i 0)) at h;change B.coord j _=B.coord j _;rw[fy,Mp,Mp,sQ,sQ,h];ring);let h2:m (A i 2)≠m (A i 0):=(T i).ne zF;let h3:m (A i 2)≠m (A i 1):=(T i).ne zF;let h4:=(c _ _ e).2;change CE _ _ _ (1-t) t;use ?_;·grind
 ·grind
 grind
lemma Se(h:MB G v f H)(P:B.Ph D)(t:∀e,Ij<|T'.m u∘T'.rol u e)(e)(E:MT D v f e.1.1):Fh (T'.rol u) (T'.m u) (gb P v H∘po) e:=by
 apply mF t<|gW h.t.y P H po<|λg=>⟨g.1,(T'.T.1 g.2).2.1,λ_=>rfl⟩;let⟨p,q⟩:=h.t.SP;let⟨j,J⟩:=h.t.c;let⟨c,E⟩:=(Jw ..).1 E;let l (i):=P.y.c c i;let m (i):=h.V.2.2.2 _ (l i)<|(h.V.2.1 _ c i 0).t E;intro a b A;let V (k:b9 d):v (B.o e.1 2) k=a*v (B.o e.1 0) k+b*v (B.o e.1 1) k:=let heq:=cA (λx:LS H=>x.1.1 k) A;by simp only[ca,gb,Ct.rol,k8,lj,ro,rj,qy,qw,sQ,AC<|m 2,AC<|m 1,AC<|m 0] at heq;grind
 let Q:=V j;let U:=V p;rw[J _<|l 2,J _<|l 0,J _<|l 1,mo,mo] at Q;rw[q _<|l 2,q _<|l 0,q _<|l 1] at U;tauto
def Eb(ν)(G:SH D.t)(P:B.Ph D)(v)(f:RW d)(H)(n)(places:FS<|qW F₀)(W)(M):=(Bx 0<|3*n).filter λz=>DM ν G v f n z/\PI P v H places W M z
lemma DO(h:MB G v f H)(K:Sg S k r)(s:Sv P G U<|bV ν)(a:FS<|qW F₀)(m:1<=M)(E:0<ε):Uq λn=>∀W:Atlas.Ch<|LS H,(#(Eb ν G P v f H n a W M):O)<ε*(n:O)^2:=by
 let⟨c,u,t⟩:=(show∃c:N0,1<=c/\Uq λn=>∀X:FS Ix,(∀z∈X,z∈Bx 0 (3*n)/\DM ν G v f n z)->∀j,#(X.image<|tO B j)<=c*n from by let⟨Z⟩:=P.y.r;let⟨C,T,u⟩:=s.uN Z 3;let⟨c,p⟩:=Eg C;refine⟨c,oh.1<|T.trans p,?_⟩;filter_upwards[u] with n V;intro X x j;apply(CL<|λl L=>by obtain⟨z,q,rfl⟩:=mG.1 L;obtain⟨J,g,b⟩:=x z q;exact Ta (w:=bV ν n) P g b J j).t;apply Cl (α:=O)|>.mp;rw[cM];exact V.t<|mulR p.le<|CN _);let p:=u;filter_upwards[t,(TA U (.fa λn=>np n u) UL).ev ((let e:=DV E (zB:0<(c:O)^2);by
  let⟨P',t,V,g⟩:=Ol h.t<|h.t.M h.q;filter_upwards[RQ a (LS H) m k e] with n T;intro W X J u;let⟨m,b,A,q⟩:=((((eF _).2 λx U=>g.M (mT (u x U).1).2).fm UL).a4<|g.V.a4<|K.M g).ah;let w:=bV V m;let Z:FS ↥(t.ks w):=jS.filter<|λp=>p.1.1∈X;have e:X⊆Z.image λp=>p.1.1:=by intro x U;let L:=(mT (u x U).1).1;refine mG.2 ⟨⟨B.ku x,b x U⟩,mf.2 ⟨j1 _,?_⟩,L⟩;grind
  let⟨R,c⟩:=q.1;apply LL<|Cl.2<|(CL e).t kq;apply T W Z (t.rol w) (t.m w) R (gb P v H∘po) c
  ·intro j;apply Ln _<|J j;apply cI po _ zF;intro l L;obtain⟨p,Q,rfl⟩:=(@mG _ _ (oR _) ..).1 L;refine mG.2 ⟨p.1.1,(mf.1 Q).2,?_⟩;change B.o (B.ku p.1.1) j=B.o p.1 j;rw[show B.ku p.1.1=p.1 from Dp p.1.2]
  ·intro p Q;exact Se h P A.s.T p (u _ (mf.1 Q).2).1
  intro p Q;let a:=(u _ (mf.1 Q).2).2;unfold PI tp tO at a;rw[show B.ku p.1.1=p.1 from Dp p.1.2] at a;exact a:∀ᶠ n:N0 in aT,∀(W:Atlas.Ch<|LS H)(X:FS Ix),(∀j,#(X.image<|tO B j)<=n)->(∀z∈X,MT D v f z/\PI P v H a W M z)->(#X:O)<ε/↑c^2*(n:O)^2))] with n V e;intro W;let X:=Eb ν G P v f H n a W M;let Q (z)(q:z∈X):=mf.1 q;apply(e W X zG
 <|λz q=>⟨(Q z q).2.1.1,(Q z q).2.2⟩).te;rw[cM,mw,<-mA,divC _ zL]
def oC(η)(G:SH D.t)(v)(f:RW d)(x):=Du v f<|(mV η x).A G B 2
def Df(η:N0->N0)(G:SH D.t)(B:RD S)(x:Τ):=(Bx x.2.2<|2*x.1).filter<|B.H G<|η x.1
def IF(η)(G:SH D.t)(P:B.Ph D)(v)(f:RW d)(H)(j)(ε t)(x):=0<x.1/\(#(Df η G B x):O)<=ε*(x.1:O)^2/\HS (oC η G v f x) (gb P v H) (t*x.1)/\(Sp (oC η G v f x) (gb P v H)->HT (ag j) (gb P v H) (oC η G v f x))
section
variable(h:MB G v f H)
include h
lemma OS(Q:Sg S k r)(s:Sv P G (Ty J)<|mV η)(e:0<ε)(T:0<t)(b:N0->N0):∃j:N0->N0,(∀m,b m<=j m)/\∀ᶠ x in Ty J,IF η G P v f H (j x.1) ε t x:=let⟨j,u,p⟩:=h.m Q s 2;⟨λm=>uP (b m)<|j m,λ_=>Lx ..,(f4 u (p t T) ((s.s 2).ev<|gx e) s.q (λx X y q U=>⟨U,by change(∑z∈Bx x.2.2 _,GE _)/(x.1:O)^2<ε at q;rw[gs,DI (zB:0<(x.1:O)^2)] at q;exact q.le,y,λV=>(X V).M (KB (lX ..))<|uJ _⟩))⟩
lemma oL(P:B.Ph D){x}(Z:z∈Bx x.2.2 (2*x.1))(g:MT D v f z)(d:z∉Df η G B x)(i):tO B i z∈oC η G v f x:=mf.2 ⟨Ta (w:=mV η x) P g (λb=>d<|mf.2 ⟨Z,b⟩) Z i,Jv h.V g i⟩
abbrev ie(P)(η)(x):=(by exact λl L=>let⟨a,F⟩:=mf.1 L;h.V.M P (MA.1 a).1 F:∀l∈oC η G v f x,gb P v H l≠0)
end
lemma cu{Z:FS B.W}(H:B.RT)(M:0< m)(x:∀z∈X,z∈Bx q (2*m)/\MT D v f z):(#(X.filter λz=>∃j,tO B j z∈Z):O)<=4*(wd L*m*#Z):=let T (j:F4):=X.filter λz=>tO B j z∈Z;let p (j):(#(T j):O)<=wd L*m*#Z:=OH H M (λz h=>x z (mf.1 h).1) j zF;(Cl.2<|(CL<|by exact λz h=>let⟨h,j,J⟩:=mf.1 h;mem_biUnion.2 ⟨j,mem_univ _,mf.2 ⟨h,J⟩⟩).t kx).t<|by rw[oa];exact(su<|λj _=>p j).tq zF
variable{u₀:N0}{j₀ j₁:N0->N0}{x:Τ}
def Seek(ν η)(G)(P:B.Ph D)(v)(f:RW d)(H)(u₀)(j₀ j₁:N0->N0)(b t)(x):=Fa ν G P v f H u₀ (qt<|LS H) b j₀ x/\IF η G P v f H (j₁ x.1) (b/4) t x
lemma Seek.e(h:Seek ν η G P v f H u₀ j₀ j₁ b t x)(q:0<b):b/2*(x.1:O)^2<=(#(Po (EP ν G P v f x.2.1) x.2.2 x.1\Df η G B x):O):=by
 let p:=Cl (α:=O)|>.mpr (kd (s:=Po (EP ν G P v f x.2.1) x.2.2 x.1) (t:=Df η G B x));rw[CA] at p;let n:=mN q.le<|sN (x.1:O);linarith[h.1.2.2.1,h.2.2.1,n]
section
variable(h:Seek ν η G P v f H u₀ j₀ j₁ b t x)(hh:MB G v f H)(hb:0<b)(ht:wd L*bg (LS H)*t<=b/4)
include h hh hb ht
lemma Seek.s(C:Ten B c (Po (EP ν G P v f x.2.1) x.2.2 x.1) a₁<|b/16*(x.1:O)^2):bg (LS H)*(t*x.1)<(#((oC η G v f x).filter<|λl=>c l=a₁):O):=by
 let V:=Po (EP ν G P v f x.2.1) x.2.2 x.1;let X:=vs B c V 0 a₁;let I:=(oC η G v f x).filter<|λl=>c l=a₁;let Y:=X\Df η G B x;let Q:b/2*(x.1:O)^2<=(#Y:O):=let u:=Cl (α:=O)|>.mpr (kd (s:=X) (t:=Df η G B x));by rw[CA] at u;dsimp only[Y,X,V] at u⊢;linarith[h.1.2.2.1,h.2.2.1,u,show (#(vs B c V 0<|!a₁):O)<=b/16*(x.1:O)^2 from C,vT B c V 0 a₁]
 let y(z)(hz:z∈Y):(z∈Bx x.2.2 (2*x.1)/\MT D v f z)/\tO B 0 z∈I:=let⟨p,d⟩:=kg.1 hz;let⟨p,e⟩:=mf.1 p;let⟨q,⟨g,_⟩,_⟩:=Me.1 p;⟨⟨q,g⟩,mf.2 ⟨oL hh P q g d 0,e⟩⟩;let⟨Z⟩:=P.y.r;let hw:=wP L;let hx:=h.1.1;apply ew _ (zL:0<=wd L*x.1);let n:0<b*(x.1:O)^2:=zL;linarith[OH Z h.1.1 (λz hz=>(y z hz).1) 0<|λz hz=>(y z hz).2,Q,mulR ht<|sN (x.1:O),n]
abbrev Seek.V(ht':0<t):=by
 let c:Ten B (λ_=>tX) (Po (EP ν G P v f x.2.1) x.2.2 x.1) tX<|b/16*(x.1:O)^2:=by simp[Ten,vs];positivity
 exact h.2.2.2.2<|h.2.2.2.1.Sn<|(lu zL<|oN _).t<|(h.s hh hb ht c).le.t<|Cl.2 zF
end
abbrev Sm(h:MB G v f H)(u)(T:wd L*bg (LS H)*t<=b/4)(j:j₀ m<=j₁ m)(U:p∈Bx 0 (n/u₀))(V:q∈Bx 0 (n/u₀))(w:Seek ν η G P v f H u₀ j₀ j₁ b t (m,n,p)) (W:Seek ν η G P v f H u₀ j₀ j₁ b t (m,n,q)):=(by
 intro c k;let C:c∈oO (qt<|LS H) P v H (j₀ m):=λI t T K Q=>k I t T K<|Q.M (KB j)<|uJ _;let⟨z,Z⟩:∃z,∀q∈Bx 0<|n/u₀,Fa ν G P v f H u₀ (qt<|LS H) b j₀ (m,n,q)->Ten B c (Po (EP ν G P v f n) q m) z (b/16*(m:O)^2):=by
  by_cases Q:∃q∈Bx 0<|n/u₀,Fa ν G P v f H u₀ (qt<|LS H) b j₀ (m,n,q)
  ·let⟨p,U,T,M,_,Q⟩:=Q;change m<=n/u₀ at M;let⟨z,Z⟩:=(Q U c C).s u (show m<=2*(n/u₀) by omega) LR;exact⟨z,λq V h=>(h.2.2.2 V c C).A V U u T M Z⟩
  aesop
 exact⟨z,w.s h u T<|Z p U w.1,W.s h u T<|Z q V W.1⟩:Jn (ag<|j₁ m) (gb P v H) (t*m) (oC η G v f (m,n,p))<|oC η G v f (m,n,q))
end
def ix(X:FS Ix)(q)(m):=X.filter λz=>z∈Bx q (2*m)
lemma iw(X Y:FS Ix)(m):∑q∈X,(#(ix Y q m):O)=∑z∈Y,(#(ix X z m):O):=by
 let e (S:FS Ix)(q:Ix):(#(ix S q m):O)=∑z∈S,GE _:=by rw[gs,show ix S q m=@Finset.filter Ix (λz=>z∈Bx q (2*m)) (λ_=>oV _) S by ext;simp[ix]]
 simp[e];rw[ka];exact Sc rfl<|λz _=>Sc rfl λq _=>cA GE<|propext mX
lemma IL(X)(q)(M:0< m):(#(ix X q m):O)<=Cp 2*(m:O)^2:=Ln (Cl.2<|CL<|λ_ z=>(mf.1 z).2)
 <|bX 2 M q
lemma Dg(hb:0<b)(M:0< m)(x:C*(n:O)^2<=#X)(y:∀q∈X,b*(m:O)^2<=#(ix Y' q m)):C*b/Cp 2*(n:O)^2<=#Y':=by let h:=su y;rw[sK,nE,iw] at h;let c:=(mulR x zB).t<|h.t<|su<|λz _=>IL X z M;rw[sK,nE] at c;rw[Dd,Di<|aP _];apply lr _ (zB:0<(m:O)^2);grind
lemma Qr(j:4<=J)(M:0< m)(hm':2*m<=n)(x:X⊆Bx 0 (3*n))(hb:0<b){ok:Ix->Prop}(o:(#((Bx 0<|J*n).filter λq=>¬ok q):O)<=b*(n:O)^2) (hy:∀q∈Bx 0<|J*n,ok q->(#(ix X q m):O)<=b*(m:O)^2):(#X:O)<=(Cp J+Cp 2)*b*(n:O)^2:=by
 let p:0<n:=zR;let H:=su λz Z=>(show(m:O)^2<=(#(ix (Bx 0<|J*n) z m):O) from by apply Ln _<|Cl.2<|CL<|λq Q=>mf.2 ⟨bm ((show 2*m+3*n<=4*n by omega).t<|NM _ j)<|ma Q<|x Z,Q⟩;rw[Cx];push_cast;gcongr;linarith);rw[sK,nE,iw] at H;let S (q)(Q:q∈Bx 0 (J*n)):(#(ix X q m):O)<=b*(m:O)^2+if¬ok q then Cp 2*(m:O)^2 else 0:=by
  by_cases h:ok q;·grind
  rw[ip h];exact(IL X q M).t<|aD zL
 let u:=H.t<|su S;rw[Sa,<-sf,sK,sK,nE,nE] at u;apply lr _ (zL:0<(m:O)^2);grind[u,mulR (bX J p 0) (zL:0<=b*(m:O)^2),mulR o<|mN (aP 2).le<|sN (m:O)]
section
variable{u₀:N0}{ok:Τ->Prop}
def Fj(u₀:N0):=1/(u₀:O)^2/2
lemma IP(hu:1<=u₀):0<Fj u₀:=by unfold Fj;bound
lemma Qs(u:1<=u₀)(j:1<=J)(o:∀ᶠ x in Ty J,ok x):∀ᶠ m:N0 in aT,∀ᶠ n:N0 in U,Fj u₀*(n:O)^2<=(#((Bx 0<|n/u₀).filter<|λq=>ok (m,n,q)):O):=by
 apply f1<|Et.1 o (Fj u₀)<|IP u;intro m M;apply f1 M;intro n H;let e:Bx 0 (n/u₀)⊆Bx 0 (J*n):=bm<|(oz _ _).t<|np _ j;let S:=LL (Cl.2<|CL<|ff _ e) H;let h:=cA (Nat.cast:N0->O)
 <|kG (s:=Bx 0<|n/u₀)<|λq=>ok (m,n,q);rw[CA] at h;unfold Fj at S⊢;linarith[S,h,(by
  let hh:n<u₀*(n/u₀+1):=by rw[MD,mo];have:=Nat.mod_add_div n u₀;have:=Nat.mod_lt n u;omega
  let hp:=u;rw[Cx,Dd,om,Di (zL:0<(u₀:O)^2),Mc,Nat.cast_pow,<-mw];exact_mod_cast Nat.pow_le_pow_left zG 2:1/(u₀:O)^2*(n:O)^2<=(#(Bx 0<|n/u₀):O))]
end
open Atlas NumberField
variable{F₀:jD QQ O}[jE F₀]{places:FS<|qW F₀}{W:Atlas.Ch<|LS H}{P':B.Ph D}{T':Ct P' G}{u₀:N0}{j₀ j₁:N0->N0}{x:Τ}
def Raw(ν)(G:SH D.t)(P:B.Ph D)(v)(f:RW d)(H)(n)(places:FS<|qW F₀)(W):=(Bx 0<|3*n).filter λz=>DM ν G v f n z/\wT P v H places W z
lemma Qu(h:MB G v f H)(ht:0<t)(T:4*wd L*(bg (LS H)+#(xr places))*t<=b/2)(w:IF η G P v f H N (b/2) t x)(V:∀v∈xr places,Atlas.Ce (LS H) (HV (LS H)
  <|ag N) v M)(p:∀z∈X,z∈Bx x.2.2 (2*x.1)/\MT D v f z/\wT P v H places W z/\¬PI P v H places W (M^3) z):(#X:O)<=b*(x.1:O)^2:=by
 let m:=w.1;let⟨Z,k,e⟩:=RJ V zB w.2.2.2 w.2.2.1 (ie h P η x) W;let Y:=X.filter λz=>∃j,tO B j z∈Z;let s:X⊆Df η G B x∪Y:=by
  intro z q;let⟨K,g,r,Q⟩:=p z q;by_cases d:z∈Df η G B x;·exact mU _ d
  apply ur;refine mf.2 ⟨q,?_⟩;by_contra! h2;unfold PI tp at Q;apply Q;refine e (tO B 0 z) ?_ (tO B 1 z) ?_ (tO B 2 z) ?_ r;all_goals exact(@kg _ (oR _) _ _ _).2 ⟨oL h P K g d _,h2 _⟩
 let⟨J⟩:=P.y.r;let y:(#Y:O)<=4*(wd L*x.1*#Z):=cu J m λz u=>⟨(p z u).1,(p z u).2.1⟩;let U:=Cl (α:=O)|>.mpr ((CL s).t<|j7 _ _);rw[CA] at U;have:=wP L;let a:=mulL k (zL:0<=wd L*x.1);linarith only[U,w.2.1,y,a,mulR T<|sN (x.1:O)]
lemma WS(h:MB G v f H)(c:Sg S k r)(s:Sv P G U<|bV ν)(u:Sv P G (Ty J)<|mV η)(d:4<=J)(places:FS<|qW F₀)(e:0<ε):Uq λn=>∀W:Atlas.Ch<|LS H,(#(Raw ν G P v f H n places W):O)<ε*(n:O)^2:=by
 let⟨b,B,p⟩:=eb (Hp e)<|Cp J+Cp 2;let⟨t,C,T⟩:=eb (Hp B)
 <|4*wd L*(bg (LS H)+#(xr places));let⟨j,_,Q⟩:=OS h c u (Hp B) C<|λ_=>0;let⟨m,D,E⟩:=((eG 0).a4<|Et.1 Q b B).ah;let⟨M,F,l⟩:=((EG (1:O)).a4<|Qk places (ag<|j m)<|LS H).ah;filter_upwards[E,DO h c s places (jM (n:=3) F)<|Hp e,(EG<|2*m).fm UL] with n x y w;intro W;let Z:=Raw ν G P v f H n places W;let V:=Eb ν G P v f H n places W<|M^3;let X:=Z\V;let Y:(#X:O)<=(Cp J+Cp 2)*b*(n:O)^2:=Qr d D w ((sdiff_subset.t (fb ..))) B x.le<|λq _ hw=>Qu (W:=W) h C T hw l<|λz K=>let⟨K,hq⟩:=mf.1 K;let⟨a,e⟩:=mem_sdiff.1 K;let⟨a,g,A⟩:=mf.1 a;⟨hq,g.1,A,λha=>e<|mf.2 ⟨a,g,ha⟩⟩;let Q:(#Z:O)<=(#X:O)+#V:=by rw[<-CA];exact Cl.2 kd
 change(#Z:O)<_;linarith[Y,Q,y W,mulR p<|sN (n:O)]
lemma TT(h:MB G v f H)(g:Sg S k r)(s:Sv P G U<|bV ν)(u:Sv P G (Ty J)<|mV η)(Y:4<=J)(d:1<=u₀)(A:0<b)(hc:∀ᶠ x in Ty J,Fa ν G P v f H u₀ (qt<|LS H) b j₀ x):False:=by
 let⟨t,c,T⟩:=eb (zL:0<b/4)
 <|wd L*bg (LS H);let⟨Q,D,hf⟩:=OS h g u (zL:0<b/4) c j₀;let hs:∀ᶠ x in Ty J,Seek ν η G P v f H u₀ j₀ Q b t x:=hc.a4 hf;let⟨m,hm,e⟩:=((eG 0).a4<|Qs d (zR:1<=J) hs).ah;let⟨K,hK,hU⟩:=Qn<|Q m;let:jE K:=hK;let⟨places,hv⟩:=Ql K (ag<|Q m)<|LS H;have:=IP d;have:=aP 2;let⟨n,hn,X,hy⟩:=(((eG 0).fm UL).a4<|e.a4<|WS h g s u Y places (zL:0<Fj u₀*(b/2)/Cp 2)).ah;let⟨W,hW⟩:∃W:Atlas.Ch<|LS H,Fj u₀*(b/2)/Cp 2*(n:O)^2<=#(Raw ν G P v f H n places W):=by let C:=IP d;let⟨p,C⟩:=jY.1<|oh.1<|lO (zL:0<Fj u₀*(n:O)^2) X;let⟨C,Z⟩:=(λq w=>mf.1 w) p C;let⟨W,a,ha⟩:=Ik<|Z.V h A T c;refine⟨W,Dg (Hp A) hm X ?_⟩;intro q w;let⟨w,V⟩:=(λq w=>mf.1 w) q w;let⟨W',a',E⟩:=Ik<|V.V h A T c;let F:=Sm h A T (D m) C w Z V;let e:=Qm F hU (MP c zL) ha E Z.2.2.2.1 V.2.2.2.1 (ie h P η _) (ie h P η _) (S:=places) hv;let M:m<=n:=V.1.2.1.t<|oz _ _;apply(V.e A).t;apply Cl.2;apply CL;intro z B;let⟨B,hd⟩:=kg.1 B;let⟨B,y⟩:=Me.1 B;let l (j):=oL (x:=(m,n,q)) h P B y.1.1 hd j;exact mf.2 ⟨mf.2 ⟨by have:=oz n u₀;exact bm zR<|ma B w,⟨y.1.1,y.2⟩,e _ (l 0) _ (l 1) _<|l 2⟩,B⟩
 exact(hy W).neG hW
end Sw
end
lemma GF:Fz:=by intro L a δ S k r q _ D G _ _ _ _ _ _;let⟨d,B,v,f,H,h⟩:=(show∃d:N,∃B:RD S,∃v:B.d d,∃f:RW d,∃H:BB d,MB G v f H by let⟨d,B,v,h,m⟩:∃d:N,∃B:RD S,∃v:B.d d,LD G B v/\Mx G d:=(let⟨m,M⟩:=Sw.Ox G;let A:=λn=>∃B:RD S,∃v:B.d n,LD G B v;let hmax{n}(h:A n):n<=m:=let⟨_,v,H⟩:=h;M H.root.r v H.K H.y H.Sn;let⟨B,hB⟩:=KD G;let V:=(jN<|m+1).filter A;let p (n):n∈V↔A n:=zG;let d:=V.max'<|⟨2,zG⟩;let⟨B,v,h⟩:=(p d).1 (Finset.max'_mem ..);⟨d,B,v,h,λe=>(oq d).neG<|kz _ _<|(p _).2 e⟩);let R (b:N):=∃(C:RD S)(u:C.d d)(g:RW d)(W:BB d),LD G C u/\BK D u g W/\s6 O W=b;let r:∃b,R b:=let⟨j,J⟩:=h.c;let f:=m6 j;let hu (p)(hp:B.se D p)(i):f (v<|B.o p i)=1:=J _<|h.root.r.y.c hp _;let h0:=h.root.s;⟨_,B,v,f,⊤,h,⟨λl L=>Or.inr<|J _ L,zG,zG,zF⟩,rfl⟩;let⟨C,u,g,W,c,P,hw⟩:=Nat.find_spec r;refine⟨d,C,u,g,W,c,m,P,?_⟩;aesop);let i:=h.t.root.r;let⟨P,g,Q⟩:=i.p;let⟨ν,n⟩:=KE i g;let s:=n.m UL;let⟨η,u⟩:=Tj i g (λK J=>Q J K) 4;let E:1<=Atlas.qt (LS H):=Ln zF<|Atlas.qG _;let⟨b,U,u0,V,j0,c⟩:=Air.g h q s u E zF;exact TT h q s u le_rfl V U c
abbrev sparse:=FH<|λk r b _ _ _ S s h=>let⟨_,_,_,_,_,_,_,_,g⟩:=KJ S;GF (show Sg S k r from⟨s,b,h⟩) g
end FL.FR
end
theorem OMA.solution:type_of%@Erdos588.erdos_588:=FL.FR.sparse.problem588
end
