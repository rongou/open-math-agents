import OMAStatements.S_mo_89604
import Mathlib
open _root_ renaming Real->E,Nat->T,continuous_subtype_val->J,continuous_const->Q,Complex->z4,Int->z5,continuous_snd->z6,continuous_fst->z7,continuous_norm->z8,continuous_id->z9,continuous_abs->za,continuous_pi_iff->zb,continuous_induced_rng->zc,continuous_quot_lift->zd,continuousOn_iff_continuous_domRestrict->ze,continuous_iff_continuousAt->zf,contractible_iff_id_nullhomotopic->zg,Continuous->zh,ContinuousOn->zi,EuclideanSpace->zj,EuclideanHalfSpace->zk,TopologicalSpace->zl,SecondCountableTopology->zm,OpenPartialHomeomorph->zn,CompactSpace->zo,ContractibleSpace->zp,ChartedSpace->zq,ConnectedSpace->zr,T2Space->zs,NormalSpace->zt,mem_sphere_zero_iff_norm->zu,mem_closedBall_zero_iff->zv,mem_ball_zero_iff->zw,mem_of_mem_nhds->zx,isOpen_iff_mem_nhds->zy,isClosed_le->zz,congrArg->zA,isOpen_lt->zB,isOpen_univ->zC,IsOpen->zD,IsClosed->zE,IsCompact->zF,IsOpenMap->zG,abs_le->zH,abs_mul->zI,le_antisymm->zJ,le_trans->zK,lt_of_le_of_lt->zL,lt_of_lt_of_le->zM,lt_of_le_of_ne->zN,lt_trans->zO,zero_le_one->zP,le_rfl->zQ,min_eq_right->zR,max_eq_right->zS,min_eq_left->zT,max_eq_left->zU,min_le_left->zV,min_le_right->zW,if_pos->zX,if_neg->zY,beq_iff_eq->zZ,beq_false_of_ne->q3,beq_self_eq_true->q4,decide_eq_true_eq->q5,decide_eq_true->q6,decide_eq_false->q7,dist_zero_right->q8,norm_smul->q9,norm_mul->qa,one_smul->qb,mul_inv_cancel₀->qc,inv_mul_cancel₀->qd,sub_zero->qe,add_zero->qf,zero_add->qg,zero_smul->qh,mul_zero->qi,zero_mul->qj,sub_self->qk,sub_sub_cancel->ql,add_sub_cancel_left->qm,sq_abs->qn,norm_nonneg->qo,norm_ne_zero_iff->qp,norm_pos_iff->qq,abs_nonneg->qr,le_of_not_gt->qt,lt_of_not_ge->qu,le_of_eq->qv,not_lt->qw,not_le->qz,mul_nonneg->qA,div_nonneg->qB,abs_lt->qC,lt_abs->qD,abs_of_nonneg->qE,abs_of_pos->qF,abs_of_neg->qG,abs_of_nonpos->qH,isCompact_univ->qI,isOpen_induced_iff->qJ,isClosed_Icc->qK,continuousOn_univ->qL,zero_lt_one->qM,absurd->qN,inferInstance->qO,isOpen_compl_iff->qP,le_of_lt->qQ,sub_nonneg->qR,mul_ne_zero->qS,le_max_left->qT,le_max_right->qU,max_lt->qV,isOpen_discrete->qW,isCompact_range->qX,isCompact_iff_compactSpace->qY,convex_closedBall->qZ,add_comm->j0,eq_comm->j1,div_pow->j2,norm_sub_le->j3,Continuous.subtype_mk->j4,Continuous.prodMk->j5,JoinedIn->j6,IsPathConnected->j7
open Subtype renaming ext->j8,val->j9,val_injective->ja
open Prod renaming ext->jb,fst->jc,snd->jd
open Prod.mk renaming injEq->je
open Metric renaming mem_closedBall->jf,mem_closedBall_self->jg,mem_ball->jh,closedBall->ji,ball->jj,sphere->jk,isOpen_iff->jl,mem_ball_self->kw,isOpen_ball->kx
open Matrix renaming cons_val_zero->jm,cons_val_one->jn,cons_val_two->jo,head_cons->jp,tail_cons->jq
open Complex renaming norm_real->jr,norm_ofNat->js,continuous_re->jt,continuous_im->ju,continuous_ofReal->jv,ofReal_ne_zero->jw,abs_re_le_norm->jx,equivRealProdCLM->jy,ext->jz
open Real renaming norm_of_nonneg->jA,norm_eq_abs->jB,sqrt_sq_eq_abs->jC,sq_sqrt->jD,dist_eq->jE,sqrt_nonneg->jF,sqrt_one->jG,sqrt_le_sqrt->jH,sqrt->jI,sqrt_sq->xZ,sqrt_mul->k4
open EuclideanSpace renaming proj->jJ,equiv->jK,norm_eq->jL,norm_sq_eq->jM
open Circle renaming norm_coe->jN,coe_ne_zero->jO
open PiLp renaming norm_apply_le->jP,toLp_apply->jQ,add_apply->kz
open WithLp renaming toLp->jR
open QuotientAddGroup renaming continuous_mk->jS,mk_surjective->jT,eq->k5,isOpenMap_coe->k6,induction_on->k7
open Quotient renaming mk_surjective->jU,lift->kC
open Bool renaming and_eq_true->jV,or_eq_true->jW,false_eq_true->jX,true_and->jY,and_false->jZ,and_true->x4,noConfusion->xS,not_true->xT,not_false->xU
open List renaming all_eq_true->x5,any_eq_true->x6,any_eq_false->x7,mem_map->x8,mem_range->x9,mem_append->xa,mem_cons->xb,mem_cons_self->xc,mem_cons_of_mem->xe,mem_of_getElem?->xf,range->kk
open Nat renaming mod_lt->xg,add_sub_cancel->xh,sub_add_cancel->xi,div_add_mod->xj,cast_nonneg->xk,le_succ->kl,cast_sub->km,cast_ofNat->kn,cast_mul->ko,cast_add->kp
open Int renaming floor_le->xl,lt_floor_add_one->xm,cast_zero->xn,cast_one->xo,floor_nonneg->xp,toNat_of_nonneg->xV,cast_neg->xW,emod_eq_of_lt->xX
open Fin renaming sum_univ_three->xq,ext->kj
open Function renaming Injective->xr,Surjective->xs,Bijective->kt
open Equiv renaming Perm->xu,ofBijective->xv
open Set renaming univ->xw,mem_univ->xx,range->xz,mem_image->xA,mem_preimage->xB,mem_ofPred_eq->xC,mem_setOf_eq->xD,mem_singleton_iff->xE,mem_union->xF,mem_iUnion->xG,disjoint_left->xH,image_univ->xI,Icc->xJ,Ioo->xK
open Set.Icc renaming coe_one->xL,coe_zero->xM
open Or renaming inl->xO,inr->xP
open PathConnectedSpace renaming joined->xQ
open Topology.IsInducing renaming subtypeVal->xR
open Sum renaming elim->xY
open ContinuousMap renaming Homotopy->k8,id_apply->k9,uncurry->kd
open Topology renaming IsQuotientMap->ke
open Filter renaming mem_of_superset->kf,inter_mem->kg
open Continuous renaming if_le->kh
open HasEquiv renaming Equiv->ki
open Path renaming Homotopy->kq,trans_apply->kr
open TopologicalSpace renaming exists_countable_basis->ks
open Homeomorph renaming prodSumDistrib->kv
open Classical renaming arbitrary->ky
open ContinuousOn renaming union_of_isClosed->kA
open Module renaming finrank->kB
open OpenPartialHomeomorph renaming transHomeomorph_source->kD
abbrev kE {X Y}[zl X][zl Y]{q:Y->Prop}{f:X->Subtype q}(h:zh f):=J.comp h
abbrev kF {X Y Z}[zl X][zl Y][zl Z]{f:X->Y×Z}(h:zh f):=z6.comp h
abbrev kG {X Y Z}[zl X][zl Y][zl Z]{f:X->Y×Z}(h:zh f):=z7.comp h
noncomputable section
namespace P
open Set Topology
open scoped unitInterval
section FlatCocycleTheory
variable {F:Type} [Group F]
structure kN (F:Type) [Group F] (X:Type) [zl X] where
 ι:Type
 U:ι->Set X
 Zd:∀i,zD (U i)
 cover:∀x:X,∃i,x∈U i
 g:ι->ι->F
 Ze:∀i,g i i=1
 cocycle:∀i j k,(U i ∩ U j ∩ U k).Nonempty->g i j*g j k=g i k
namespace kN
variable {X:Type} [zl X] (C:kN F X)
lemma g_inv {i j:C.ι}(h:(C.U i ∩ C.U j).Nonempty):C.g i j*C.g j i=1:=by rcases h with⟨x,b,c⟩;rw[C.cocycle i j i ⟨x,⟨b,c⟩,b⟩,C.Ze]
structure Lift (γ:C(I,X)) where
 val:∀(s:I) (i:C.ι),γ s∈C.U i->F
 equiv:∀(s:I) (i j:C.ι) (hi:γ s∈C.U i) (hj:γ s∈C.U j),val s j hj=val s i hi*C.g i j
 Zf:∀s:I,∃(V:Set I) (_:V∈𝓝 s) (i:C.ι) (hV:∀t∈V,γ t∈C.U i),∀t (ht:t∈V),val t i (hV t ht)=val s i (hV s (zx ‹_›))
lemma lift_unique {S:C(I,X)}(e v:C.Lift S){i₀:C.ι}(M:S 0∈C.U i₀)(h9:e.val 0 i₀ M=v.val 0 i₀ M):∀(s:I) (i:C.ι) (L:S s∈C.U i),e.val s i L=v.val s i L:=by
 let A:Set I:={s:I | ∀(i:C.ι) (L:S s∈C.U i),e.val s i L=v.val s i L};have ha:(0:I)∈A:=fun i L=>by{rw[e.equiv 0 i₀ i M L,v.equiv 0 i₀ i M L,h9]}
 have h3:zD A:=by
  rw[zy];intro s hs;obtain⟨h6,w,i₁,k,O⟩:=e.Zf s;obtain⟨h5,h,b,c,N⟩:=v.Zf s;filter_upwards [w,h] with t ht₁ ht₂;intro j D;have h1:e.val t j D=e.val s i₁ (k s (zx w))*C.g i₁ j:=by{rw[e.equiv t i₁ j (k t ht₁) D,O t ht₁]};have h2:v.val t j D=v.val s b (c s (zx h))*C.g b j:=by{rw[v.equiv t b j (c t ht₂) D,N t ht₂]}
  have h4:e.val s i₁ (k s (zx w))*C.g i₁ b=
   v.val s b (c s (zx h)):=by
   rw[<-e.equiv s i₁ b (k s (zx w)) (c s (zx h))];exact hs b (c s (zx h))
  rw[h1,h2,<-h4,mul_assoc];congr 1;exact (C.cocycle i₁ b j ⟨S t,⟨k t ht₁,c t ht₂⟩,D⟩).symm
 have W:zE A:=by
  rw[<-qP,zy];intro s hs;obtain⟨h6,w,i₁,k,O⟩:=e.Zf s;obtain⟨h5,h,b,c,N⟩:=v.Zf s;filter_upwards [w,h] with t ht₁ ht₂;intro h8;apply hs;intro j D
  have h7:e.val s i₁ (k s (zx w))*C.g i₁ b=
   v.val s b (c s (zx h)):=by
   have R:=h8 b (c t ht₂);rw[e.equiv t i₁ b (k t ht₁) (c t ht₂),O t ht₁,N t ht₂] at R;exact R
  have h1:e.val s j D=e.val s i₁ (k s (zx w))*C.g i₁ j:=e.equiv s i₁ j (k s (zx w)) D;have h2:v.val s j D=v.val s b (c s (zx h))*C.g b j:=v.equiv s b j (c s (zx h)) D;rw[h1,h2,<-h7,mul_assoc];congr 1;exact (C.cocycle i₁ b j ⟨S s,⟨k s (zx w),c s (zx h)⟩,D⟩).symm
 have h0:A=xw:=IsClopen.eq_univ ⟨W,h3⟩ ⟨0,ha⟩;intro s i L
 have:s∈A:=h0 ▸ xx s
 exact this i L
def Lift.constMul {C:kN F X}{b:C(I,X)}(c:F)(L:C.Lift b):C.Lift b where
 val s i hi:=c*L.val s i hi
 equiv s i j hi hj:=by rw[L.equiv s i j hi hj,mul_assoc]
 Zf s:=by{obtain⟨V,k,i,v,h⟩:=L.Zf s;exact⟨V,k,i,v,fun t e=>by rw[h t e]⟩}
lemma vC {M:C(I,X)}(t:T->I)(h8:t 0=0)(w:Monotone t)(m:T)(hm:t m=1)(idx:T->C.ι)(h3:∀k,∀s∈Icc (t k) (t (k+1)),M s∈C.U (idx k))(i₀:C.ι)(h9:M 0∈C.U i₀)(h7:F):∃L:C.Lift M,L.val 0 i₀ h9=h7/\∀k≤ m,∀(j:C.ι) (N:M (t k)∈C.U j),L.val (t k) j N=(Nat.recOn k (h7*C.g i₀ (idx 0)) (fun r ha=>ha*C.g (idx r) (idx (r+1)))) *C.g (idx k) j:=by
 let v:T->F:=fun k=>
  Nat.recOn k (h7*C.g i₀ (idx 0)) (fun r ha=>ha*C.g (idx r) (idx (r+1)))
 have he:∀k,v (k+1)=v k*C.g (idx k) (idx (k+1)):=fun _=>rfl;have h0:0 < m:=by{by_contra h;have hB:m=0:=by{omega};rw[hB,h8] at hm;exact zero_ne_one hm}
 have b:∀s:I,∃k < m,t k<=s/\s<=t (k+1):=by
  intro s
  classical
  have hb:∃n,s<=t n:=⟨m,hm ▸ unitInterval.le_one s⟩;let n:=Nat.find hb;have hp:s<=t n:=Nat.find_spec hb;have hF:n<=m:=Nat.find_min' hb (hm ▸ unitInterval.le_one s);by_cases hA:n=0;{refine⟨0,h0,?_,?_⟩;{rw[h8];exact unitInterval.nonneg s};{exact (hA ▸ hp).trans (w (Nat.zero_le 1))}};{refine⟨n-1,by omega,?_,?_⟩;{have hv:¬(s<=t (n-1)):=Nat.find_min hb (by omega);exact le_of_not_ge hv};{rwa[xi (by omega)]}}
 have R:∀(k:T) (s:I),s=t (k+1)->∀(j:C.ι) (N:M s∈C.U j),
  v k*C.g (idx k) j=v (k+1)*C.g (idx (k+1)) j:=by
  intro k s hs j N;rw[he,mul_assoc];congr 1;have h1:M s∈C.U (idx k):=h3 k s ⟨hs ▸ w (kl k),hs ▸ zQ⟩;have h2:M s∈C.U (idx (k+1)):=h3 (k+1) s ⟨hs ▸ zQ,hs ▸ w (kl (k+1))⟩;exact (C.cocycle (idx k) (idx (k+1)) j ⟨M s,⟨h1,h2⟩,N⟩).symm
 have D:∀e c (s:I),t e<=s->s<=t (e+1)->t c<=s->s<=t (c+1)->∀(j:C.ι) (N:M s∈C.U j),
  v e*C.g (idx e) j=v c*C.g (idx c) j:=by
  suffices hle:∀e c (s:I),e<=c->t e<=s->s<=t (e+1)->t c<=s->s<=t (c+1)->∀(j:C.ι) (N:M s∈C.U j),
   v e*C.g (idx e) j=v c*C.g (idx c) j by
   intro e c s hl hd hc hh j N;rcases le_total e c with h | h;{exact hle e c s h hl hd hc hh j N};{exact (hle c e s h hc hh hl hd j N).symm}
  intro e c s hE hl hd hc hh j N
  induction hE with
  | refl=>rfl
  | @step k hk ih=>have S:s=t (k+1):=zJ (hd.trans (w (Nat.succ_le_succ hk))) hc;have hx:s<=t (k+1):=S ▸ zQ;have hq:t k<=s:=(w (kl k)).trans (S ▸ zQ);rw[ih hq hx];exact R k s S j N
 let L:C.Lift M:=
  {val:=fun s j _=>let k:=(b s).choose
    v k*C.g (idx k) j
   equiv:=fun s i j hi N=>by{dsimp only;let k:=(b s).choose;have hk:=(b s).choose_spec;have hy:M s∈C.U (idx k):=h3 k s hk.2;rw[mul_assoc];congr 1;exact (C.cocycle (idx k) i j ⟨M s,⟨hy,hi⟩,N⟩).symm}
   Zf:=fun s=>by
    obtain⟨O,hC,h6,h5⟩:=b s;let i:=idx O;have hf:M s∈C.U i:=h3 O s ⟨h6,h5⟩
    let W:Set I:=(M ⁻¹' C.U i) ∩
     ⋂ (k:Fin m) (_:s∉Icc (t k.1) (t (k.1+1))),(Icc (t k.1) (t (k.1+1)))ᶜ
    have hg:zD W:=by{refine ((C.Zd i).preimage M.continuous).inter ?_;refine isOpen_iInter_of_finite fun k=>isOpen_iInter_of_finite fun _=>?_;exact qK.isOpen_compl};have hz:s∈W:=⟨hf,mem_iInter.mpr fun k=>mem_iInter.mpr fun hk=>hk⟩;refine⟨W,hg.mem_nhds hz,i,fun u hu=>hu.1,fun u hu=>?_⟩;dsimp only;let ku:=(b u).choose;have hw:=(b u).choose_spec;have h4:s∈Icc (t ku) (t (ku+1)):=by{by_contra hnot;have:=mem_iInter.mp (mem_iInter.mp hu.2 ⟨ku,hw.1⟩) hnot;exact this hw.2};have hn:v ku*C.g (idx ku) i=v O*C.g (idx O) i:=D ku O s h4.1 h4.2 h6 h5 i hf;have S:v (b s).choose*C.g (idx (b s).choose) i=v O*C.g (idx O) i:=D (b s).choose O s (b s).choose_spec.2.1 (b s).choose_spec.2.2 h6 h5 i hf
    rw[hn,S]}
 refine⟨L,?_,?_⟩;{have ht:L.val 0 i₀ h9=v 0*C.g (idx 0) i₀:=D (b 0).choose 0 0 (b 0).choose_spec.2.1 (b 0).choose_spec.2.2 (h8 ▸ zQ) (h8 ▸ w (Nat.zero_le 1)) i₀ h9;rw[ht];change (h7*C.g i₀ (idx 0))*C.g (idx 0) i₀=h7;have hr:M 0∈C.U (idx 0):=h3 0 0 ⟨h8 ▸ zQ,h8 ▸ w (Nat.zero_le 1)⟩;rw[mul_assoc,C.g_inv ⟨M 0,h9,hr⟩,mul_one]}
 . intro k hk j N;rcases eq_or_lt_of_le hk with hD | hv;{subst hD;have h1:L.val (t k) j N=v (k-1)*C.g (idx (k-1)) j:=by{refine D (b (t k)).choose (k-1) (t k) (b (t k)).choose_spec.2.1 (b (t k)).choose_spec.2.2 (w (Nat.sub_le k 1)) ?_ j N;rw[xi h0]};rw[h1];have ho:=R (k-1) (t k) (by rw[xi h0]) j N;rwa[xi h0] at ho}
   . exact D (b (t k)).choose k (t k) (b (t k)).choose_spec.2.1 (b (t k)).choose_spec.2.2
      zQ (w (kl k)) j N
lemma vB (b:C(I,X)){i₀:C.ι}(c:b 0∈C.U i₀)(j:F):∃L:C.Lift b,L.val 0 i₀ c=j:=by have w:∀i:C.ι,zD (b ⁻¹' C.U i):=fun i=>(C.Zd i).preimage b.continuous;have v:(univ:Set I)⊆⋃ i,b ⁻¹' C.U i:=fun s _=>by{obtain⟨i,R⟩:=C.cover (b s);exact xG.mpr ⟨i,R⟩};obtain⟨t,D,e,⟨m,O⟩,h⟩:=exists_monotone_Icc_subset_open_cover_unitInterval w v;obtain⟨L,M,_⟩:=C.vC t D e m (O m zQ) (fun k=>(h k).choose) (fun k s N=>(h k).choose_spec N) i₀ c j;exact⟨L,M⟩
def vG {x y:X}(e:Path x y){i₀ i₁:C.ι}(c:x∈C.U i₀)(b:y∈C.U i₁):F:=
 (C.vB e.toContinuousMap (by simpa using c) 1).choose.val 1 i₁ (by simpa using b)
lemma vE {x y:X}(h:Path x y)(L:C.Lift h.toContinuousMap){i₀ i₁:C.ι}(b:x∈C.U i₀)(c:y∈C.U i₁):L.val 1 i₁ (by simpa using c)=
 L.val 0 i₀ (by simpa using b)*C.vG h b c:=by
 let e:=(C.vB h.toContinuousMap (by simpa using b) 1).choose
 have j:e.val 0 i₀ (by simpa using b)=1:=
  (C.vB h.toContinuousMap (by simpa using b) 1).choose_spec
 let L':=e.constMul (L.val 0 i₀ (by simpa using b));have i:L.val 0 i₀ (by simpa using b)=L'.val 0 i₀ (by simpa using b):=by{simp[L',Lift.constMul,j]};exact C.lift_unique L L' (by simpa using b) i 1 i₁ (by simpa using c)
lemma monodromy_refl {x:X}{i₀ i₁:C.ι}(b:x∈C.U i₀)(c:x∈C.U i₁):C.vG (Path.refl x) b c=C.g i₀ i₁:=by
 let L:C.Lift (Path.refl x).toContinuousMap:=
  {val:=fun _ j _=>C.g i₀ j,equiv:=fun _ i j k e=>(C.cocycle i₀ i j ⟨x,⟨b,k⟩,e⟩).symm,Zf:=fun _=>⟨xw,Filter.univ_mem,i₀,fun _ _=>b,fun _ _=>rfl⟩}
 have h:=C.vE (Path.refl x) L b c;simpa[L,C.Ze] using h.symm
lemma monodromy_of_subset {x y:X}(c:Path x y){k:C.ι}(v:∀s:I,c s∈C.U k){i₀ i₁:C.ι}(b:x∈C.U i₀)(e:y∈C.U i₁):C.vG c b e=C.g i₀ k*C.g k i₁:=by
 let L:C.Lift c.toContinuousMap:=
  {val:=fun _ j _=>C.g i₀ k*C.g k j
   equiv:=fun s i j D w=>by{rw[mul_assoc];congr 1;exact (C.cocycle k i j ⟨c s,⟨v s,D⟩,w⟩).symm}
   Zf:=fun _=>⟨xw,Filter.univ_mem,k,fun s _=>v s,fun _ _=>rfl⟩}
 have h:=C.vE c L b e;have t:L.val 0 i₀ (by simpa using b)=1:=by{change C.g i₀ k*C.g k i₀=1;exact C.g_inv ⟨x,b,by simpa using v 0⟩};rw[t,one_mul] at h;exact h.symm
lemma vD {x y z:X}(c:Path x y)(b:Path y z){i₀ i₁ hd:C.ι}(R:x∈C.U i₀)(O:y∈C.U i₁)(h5:z∈C.U hd):C.vG (c.trans b) R h5=C.vG c R O*C.vG b O h5:=by
 obtain⟨v,hl⟩:=C.vB c.toContinuousMap (by simpa using R) 1
 obtain⟨D,hk⟩:=C.vB b.toContinuousMap (by simpa using O)
  (v.val 1 i₁ (by simpa using O))
 have hD:∀(j:C.ι) (hj:y∈C.U j),
  v.val 1 j (by simpa using hj)=D.val 0 j (by simpa using hj):=by
  intro j hj
  rw[v.equiv 1 i₁ j (by simpa using O) (by simpa using hj),
   D.equiv 0 i₁ j (by simpa using O) (by simpa using hj),hk]
 let e:I->I:=fun s=>Set.projIcc 0 1 zP (2*(s:E));let h:I->I:=fun s=>Set.projIcc 0 1 zP (2*(s:E)-1);have h4:zh e:=continuous_projIcc.comp (Q.mul J);have h3:zh h:=continuous_projIcc.comp ((Q.mul J).sub Q);have w:∀s:I,(s:E)<=1/2->(c.trans b) s=c (e s):=by{intro s hs;simp only[kr,hs,↓reduceDIte,e];congr 1;have h0:0<=2*(s:E):=by{linarith[unitInterval.nonneg s]};have h1:2*(s:E)<=1:=by{linarith};exact (Set.projIcc_of_mem zP ⟨h0,h1⟩).symm};have S:∀s:I,1/2<=(s:E)->(c.trans b) s=b (h s):=by{intro s hs;rcases eq_or_lt_of_le hs with ho | hO;{have hL:(s:E)<=1/2:=qv ho.symm;rw[w s hL];have hN:e s=1:=by{apply j8;simp[e,<-ho]};have hM:h s=0:=by{apply j8;simp[h,<-ho]};rw[hN,hM,c.target,b.source]};{have hC:¬(s:E)<=1/2:=qz.mpr hO;simp only[kr,hC,↓reduceDIte,h];congr 1;have h0:0<=2*(s:E)-1:=by{linarith};have h1:2*(s:E)-1<=1:=by{linarith[unitInterval.le_one s]};exact (Set.projIcc_of_mem zP ⟨h0,h1⟩).symm}}
 let L:C.Lift (c.trans b).toContinuousMap:=
  {val:=fun s j hj=>if hs:(s:E)<=1/2 then
    v.val (e s) j (by change c (e s)∈C.U j;rw[<-w s hs];exact hj)
    else
     D.val (h s) j (by change b (h s)∈C.U j;rw[<-S s (le_of_not_ge hs)];exact hj)
   equiv:=fun s i j hi hj=>by{split_ifs with hs;{exact v.equiv (e s) i j _ _};{exact D.equiv (h s) i j _ _}}
   Zf:=fun s=>by
    rcases lt_trichotomy (s:E) (1/2) with hu | hf | hv;{obtain⟨V,hV,i,hU,hc⟩:=v.Zf (e s);let W:=e ⁻¹' V ∩ {t:I | (t:E)<1/2};have hW:W∈𝓝 s:=kg (h4.continuousAt.preimage_mem_nhds hV) ((zB J Q).mem_nhds hu);refine⟨W,hW,i,fun t N=>?_,fun t N=>?_⟩;{change (c.trans b) t∈C.U i;have he:(t:E)<1/2:=N.2;rw[w t (qQ he)];exact hU (e t) N.1};{have he:(t:E)<1/2:=N.2;simp only[qQ he,qQ hu,↓reduceDIte];exact hc (e t) N.1}}
    . have h7:e s=1:=by{apply j8;simp[e,hf]};have hE:h s=0:=by{apply j8;simp[h,hf]};obtain⟨hK,M,k,h6,h9⟩:=v.Zf 1;obtain⟨hJ,hg,h8,hh,hp⟩:=D.Zf 0;let W:=(e ⁻¹' hK) ∩ (h ⁻¹' hJ) ∩ ((c.trans b) ⁻¹' C.U k);have ha:(c.trans b) s∈C.U k:=by{rw[w s (qv hf),h7];exact h6 1 (zx M)}
      have hW:W∈𝓝 s:=kg
       (kg (h4.continuousAt.preimage_mem_nhds (h7 ▸ M)) (h3.continuousAt.preimage_mem_nhds (hE ▸ hg)))
       (((C.Zd k).preimage (c.trans b).continuous).mem_nhds ha)
      refine⟨W,hW,k,fun t N=>N.2,fun t N=>?_⟩;have hB:(s:E)<=1/2:=qv hf;simp only[hB,↓reduceDIte];split_ifs with hx;{have h1:=h9 (e t) N.1.1;have h2:=h9 (e s) (h7 ▸ zx M);exact h1.trans h2.symm}
      . have hA:1/2<=(t:E):=le_of_not_ge hx;have hy:b.toContinuousMap (h t)∈C.U h8:=hh (h t) N.1.2;have hH:b.toContinuousMap 0∈C.U h8:=hh 0 (zx hg);have hI:b.toContinuousMap 0∈C.U k:=by{change b 0∈C.U k;rw[b.source,<-c.target];exact h6 1 (zx M)};have hz:b.toContinuousMap (h t)∈C.U k:=by{change b (h t)∈C.U k;rw[<-S t hA];exact N.2}
        have hn:v.val (e s) k (by change c (e s)∈C.U k;rw[h7];exact h6 1 (zx M))=
         v.val 1 k (h6 1 (zx M)):=by
         have:=h9 (e s) (h7 ▸ zx M);exact this
        rw[D.equiv (h t) h8 k hy hz,hp (h t) N.1.2,
         <-D.equiv 0 h8 k hH hI,<-hD k (by rwa[<-b.source])]
        exact hn.symm
    . obtain⟨V,hV,i,hU,hc⟩:=D.Zf (h s);let W:=h ⁻¹' V ∩ {t:I | 1/2<(t:E)};have hW:W∈𝓝 s:=kg (h3.continuousAt.preimage_mem_nhds hV) ((zB Q J).mem_nhds hv);refine⟨W,hW,i,fun t N=>?_,fun t N=>?_⟩;{change (c.trans b) t∈C.U i;rw[S t (qQ N.2)];exact hU (h t) N.1}
      . have h1:¬(t:E)<=1/2:=qz.mpr N.2;have h2:¬(s:E)<=1/2:=qz.mpr hv;simp only[h1,h2,↓reduceDIte]
        exact hc (h t) N.1}
 have hb:=C.vE (c.trans b) L R h5
 have hQ:L.val 0 i₀ (by simpa using R)=1:=by
  have hG:((0:I):E)<=1/2:=by{norm_num};have hF:e 0=0:=by{apply j8;simp[e]};change (if hs:((0:I):E)<=1/2 then _ else _)=1;simp only[hG,↓reduceDIte]
  have:v.val (e 0) i₀ (by change c (e 0)∈C.U i₀;rw[hF,c.source];exact R)=
   v.val 0 i₀ (by simpa using R):=by congr 1
  rw[this];exact hl
 have hP:L.val 1 hd (by simpa using h5)=D.val 1 hd (by simpa using h5):=by{have hr:¬((1:I):E)<=1/2:=by{norm_num};have hR:h 1=1:=by{apply j8;change (Set.projIcc 0 1 zP (2*((1:I):E)-1):E)=1;have hw:2*((1:I):E)-1=1:=by{norm_num};rw[hw,Set.projIcc_right]};change (if hs:((1:I):E)<=1/2 then _ else _)=_;simp only[hr,↓reduceDIte];congr 1};rw[hQ,one_mul,hP] at hb;rw[<-hb];have hq:=C.vE b D O h5;have hm:=C.vE c v R O;rw[hl,one_mul] at hm;rw[hq,hk,hm]
lemma monodromy_homotopy {x y:X}{j v:Path x y}(H:kq j v){i₀ i₁:C.ι}(h:x∈C.U i₀)(c:y∈C.U i₁):C.vG j h c=C.vG v h c:=by
 have hb:∀i:C.ι,zD (H.toContinuousMap ⁻¹' C.U i):=fun i=>(C.Zd i).preimage H.continuous;have ha:(univ:Set (I×I))⊆⋃ i,H.toContinuousMap ⁻¹' C.U i:=fun p _=>by{obtain⟨i,hi⟩:=C.cover (H p);exact xG.mpr ⟨i,hi⟩};obtain⟨t,W,k,⟨m,hm⟩,h1⟩:=exists_monotone_Icc_subset_open_cover_unitInterval_prod_self hb ha;let idx:T->T->C.ι:=fun a b=>(h1 a b).choose;have h2:∀a b M L,M∈Icc (t a) (t (a+1))->L∈Icc (t b) (t (b+1))->H (M,L)∈C.U (idx a b):=fun a b M L h7 h6=>(h1 a b).choose_spec ⟨h7,h6⟩
 let e:T->Path x y:=fun a=>
  {toFun:=fun s=>H (t a,s),continuous_toFun:=H.continuous.comp (Q.prodMk z9),source':=(H.prop' (t a) 0 (xO rfl)).trans j.source,target':=(H.prop' (t a) 1 (xP rfl)).trans j.target}
 have D:∀a,C.vG (e a) h c=C.vG (e (a+1)) h c:=by
  intro a;have h0:∀b,∀s∈Icc (t b) (t (b+1)),(e a) s∈C.U (idx a b):=fun b s hs=>h2 a b (t a) s ⟨zQ,k (kl a)⟩ hs;have R:∀b,∀s∈Icc (t b) (t (b+1)),(e (a+1)) s∈C.U (idx a b):=fun b s hs=>h2 a b (t (a+1)) s ⟨k (kl a),zQ⟩ hs
  obtain⟨La,hf,S⟩:=C.vC t W k m (hm m zQ)
   (fun b=>idx a b) h0 i₀ (by simpa using h) 1
  obtain⟨h5,hc,O⟩:=C.vC t W k m (hm m zQ)
   (fun b=>idx a b) R i₀ (by simpa using h) 1
  have he:=C.vE (e a) La h c;have h4:=C.vE (e (a+1)) h5 h c;rw[hf,one_mul] at he;rw[hc,one_mul] at h4;have w:t m=1:=hm m zQ;have h9:=S m zQ i₁ (by change (e a) (t m)∈C.U i₁;rw[w,(e a).target];exact c);have h3:=O m zQ i₁ (by change (e (a+1)) (t m)∈C.U i₁;rw[w,(e (a+1)).target];exact c)
  have hh:La.val 1 i₁ (by simpa using c)=
   La.val (t m) i₁ (by change (e a) (t m)∈C.U i₁;rw[w,(e a).target];exact c):=by
   congr 1;exact w.symm
  have hg:h5.val 1 i₁ (by simpa using c)=
   h5.val (t m) i₁ (by change (e (a+1)) (t m)∈C.U i₁;rw[w,(e (a+1)).target];exact c):=by
   congr 1;exact w.symm
  rw[<-he,<-h4,hh,hg,h9,h3]
 have N:∀a,C.vG (e 0) h c=C.vG (e a) h c:=by
  intro a
  induction a with
  | zero=>rfl
  | succ a ih=>exact ih.trans (D a)
 have hd:e 0=j:=by{ext s;change H (t 0,s)=j s;rw[W];exact H.toHomotopy.map_zero_left s};have h8:e m=v:=by{ext s;change H (t m,s)=v s;rw[hm m zQ];exact H.toHomotopy.map_one_left s};rw[<-hd,<-h8];exact N m
lemma monodromy_symm {x y:X}(e:Path x y){i₀ i₁:C.ι}(b:x∈C.U i₀)(c:y∈C.U i₁):C.vG e.symm c b=(C.vG e b c)⁻¹:=by have h:=C.vD e e.symm b c b;rw[C.monodromy_homotopy (Path.Homotopy.reflTransSymm e).symm b b,C.monodromy_refl b b,C.Ze] at h;exact eq_inv_of_mul_eq_one_right h.symm
lemma monodromy_conj {x y:X}(α:Path x y)(e:Path y y){i₀ i₁:C.ι}(c:x∈C.U i₀)(b:y∈C.U i₁):C.vG (α.trans (e.trans α.symm)) c c=C.vG α c b*C.vG e b b*(C.vG α c b)⁻¹:=by rw[C.vD α (e.trans α.symm) c b c,C.vD e α.symm b b c,C.monodromy_symm α c b,mul_assoc]
def vF (b:X)(c:Path b b):F:=
 C.vG c (C.cover b).choose_spec (C.cover b).choose_spec
lemma loopMonodromy_homotopy (b:X){e c:Path b b}(H:kq e c):C.vF b e=C.vF b c:=
 C.monodromy_homotopy H _ _
lemma loopMonodromy_refl (b:X):C.vF b (Path.refl b)=1:=by unfold vF;rw[C.monodromy_refl,C.Ze]
end kN
def wU (a b s:I):I:=
 ⟨(1-(s:E))*(a:E)+(s:E)*(b:E),
  ⟨by have:=unitInterval.nonneg a;have:=unitInterval.nonneg b;have:=unitInterval.nonneg s;have:=unitInterval.one_minus_nonneg s;nlinarith,
   by have:=unitInterval.le_one a;have:=unitInterval.le_one b;have:=unitInterval.nonneg s;have:=unitInterval.one_minus_nonneg s;nlinarith⟩⟩
def QQ {X:Type}[zl X]{x y:X}(c:Path x y){a b:I}(_:a<=b):Path (c a) (c b) where
 toFun s:=c (wU a b s)
 continuous_toFun:=by{refine c.continuous.comp (j4 ?_ _);exact ((Q.sub J).mul Q).add (J.mul Q)}
 source':=by congr 1;apply j8;simp[wU]
 target':=by congr 1;apply j8;simp[wU]
lemma Y9 {a b:I}(c:a<=b)(s:I):wU a b s∈Icc a b:=by have h:=unitInterval.nonneg s;have e:=unitInterval.one_minus_nonneg s;have hab':(a:E)<=(b:E):=c;refine⟨?_,?_⟩;{change (a:E)<=(1-(s:E))*(a:E)+(s:E)*(b:E);nlinarith};{change (1-(s:E))*(a:E)+(s:E)*(b:E)<=(b:E);nlinarith}
lemma Vo {X:Type}[zl X]{x y:X}(i:Path x y){a b c:I}(v:a<=b)(k:b<=c):Nonempty (kq ((QQ i v).trans (QQ i k)) (QQ i (v.trans k))):=by
 let h:I->I:=fun s=>
  if M:(s:E)<=1/2 then
   wU a b ⟨2*(s:E),⟨by linarith[unitInterval.nonneg s],by linarith⟩⟩
  else
   wU b c ⟨2*(s:E)-1,⟨by linarith,by linarith[unitInterval.le_one s]⟩⟩
 let j:I->I:=fun s=>wU a c s
 have e:∀s:I,(h s:E)=
  if (s:E)<=1/2 then (1-2*(s:E))*(a:E)+(2*(s:E))*(b:E)
  else (2-2*(s:E))*(b:E)+(2*(s:E)-1)*(c:E):=by
  intro s;dsimp only[h,wU];split_ifs <;> ring
 have D:zh (fun s:I=>(h s:E)):=by
  have W:(fun s:I=>(h s:E))=fun s:I=>
   max (1-2*(s:E)) 0*(a:E) +
   (1-|2*(s:E)-1|)*(b:E) +
   max (2*(s:E)-1) 0*(c:E):=by
   funext s
   rw[e s];split_ifs with M;{rw[zU (by linarith),zS (by linarith),qH (by linarith)];ring};{rw[zS (by linarith),zU (by linarith),qF (by linarith)];ring}
  rw[W]
  continuity
 have w:zh (fun s:I=>(j s:E)):=by
  change zh (fun s:I=>(1-(s:E))*(a:E)+(s:E)*(c:E))
  continuity
 let φ:I×I->I:=fun p=>wU (h p.2) (j p.2) p.1
 have L:zh φ:=j4
  (((Q.sub (kE z7)).mul (D.comp z6)).add ((kE z7).mul (w.comp z6))) _
 refine⟨
  {toFun:=fun p=>i (φ p),continuous_toFun:=i.continuous.comp L
   map_zero_left:=fun s=>by{change i (φ (0,s))=((QQ i v).trans (QQ i k)) s;have O:φ (0,s)=h s:=by{apply j8;simp[φ,wU]};rw[O];simp only[kr,QQ,Path.coe_mk_mk,h];split_ifs with M;{congr 1};{congr 1}}
   map_one_left:=fun s=>by{change i (φ (1,s))=QQ i (v.trans k) s;have N:φ (1,s)=j s:=by{apply j8;simp[φ,wU]};rw[N];rfl}
   prop':=fun t s M=>by
    rcases M with rfl | rfl
    . have h0:φ (t,0)=a:=by
       apply j8;simp only[φ,wU,e,j,xM,Subtype.coe_mk];have S:(0:E)<=1/2:=by{norm_num};simp[S];ring
      change i (φ (t,0))=((QQ i v).trans (QQ i k)) 0;rw[h0,Path.source]
    . have h1:φ (t,1)=c:=by
       apply j8;change (1-(t:E))*(h 1:E)+(t:E)*(j 1:E)=(c:E);rw[e 1];have R:¬((1:E)<=1/2):=by{norm_num};simp only[xL,R,↓reduceIte,j,wU,Subtype.coe_mk];ring
      change i (φ (t,1))=((QQ i v).trans (QQ i k)) 1;rw[h1,Path.target]
 }⟩
lemma K7 (m:T)(S:Type)[zl S][zs S][zm S][zo S][zr S][zq (zj E (Fin m)) S](v:S):∃(N:T) (Γ:Fin N->Path v v),∀(F:Type) [Group F] (hf he:kN F S),(∀k:Fin N,hf.vF v (Γ k)=he.vF v (Γ k))->∀O:Path v v,hf.vF v O=he.vF v O:=by
 haveI:T3Space S:=qO
 letI:MetricSpace S:=TopologicalSpace.metrizableSpaceMetric S
 have hc:∀x:S,∃(U:Set S),zD U/\x∈U/\∀(a b:S) (L D:Path a b),(∀s,L s∈U)->(∀s,D s∈U)->
  Nonempty (kq L D):=by
  intro x;let e:=chartAt (zj E (Fin m)) x;have l1:e x∈e.target:=mem_chart_target _ x;obtain⟨r,hr,hj⟩:=jl.mp e.open_target (e x) l1;let B:=jj (e x) r;let U:=e.source ∩ e ⁻¹' B;have l6:zD U:=e.continuousOn_toFun.isOpen_inter_preimage e.open_source kx;have ly:x∈U:=⟨mem_chart_source _ x,kw hr⟩;refine⟨U,l6,ly,fun a b L D h8 hg=>?_⟩;have li:Convex E B:=convex_ball (e x) r;have lA:∀s:I,e (L s)∈B:=fun s=>(h8 s).2;have lz:∀s:I,e (D s)∈B:=fun s=>(hg s).2
  let hD:I×I->S:=fun p=>
   e.symm ((1-(p.1:E))•e (L p.2)+(p.1:E)•e (D p.2))
  have ld:∀p:I×I,(1-(p.1:E))•e (L p.2)+(p.1:E)•e (D p.2)∈e.target:=
   fun p=>hj (li (lA p.2) (lz p.2) (unitInterval.one_minus_nonneg p.1)
    (unitInterval.nonneg p.1) (by ring))
  have hX:zh (fun s:I=>e (L s)):=e.continuousOn_toFun.comp_continuous L.continuous (fun s=>(h8 s).1);have hW:zh (fun s:I=>e (D s)):=e.continuousOn_toFun.comp_continuous D.continuous (fun s=>(hg s).1)
  have hN:zh (fun p:I×I=>(1-(p.1:E))•e (L p.2)+(p.1:E)•e (D p.2)):=
   ((Q.sub (kE z7)).smul (hX.comp z6)).add
   ((kE z7).smul (hW.comp z6))
  refine⟨
   {toFun:=hD,continuous_toFun:=e.continuousOn_invFun.comp_continuous hN ld
    map_zero_left:=fun s=>by simp[hD,e.left_inv (h8 s).1]
    map_one_left:=fun s=>by simp[hD,e.left_inv (hg s).1]
    prop':=fun t s hs=>by{rcases hs with rfl | rfl;{simp[hD,L.source,D.source,<-add_smul,e.left_inv (by simpa using (h8 0).1)]};{simp[hD,L.target,D.target,<-add_smul,e.left_inv (by simpa using (h8 1).1)]}}
  }⟩
 obtain⟨δ,ls,lq⟩:=lebesgue_number_lemma_of_metric (qI (X:=S)) (fun x:S=>(hc x).choose_spec.1) (fun x _=>xG.mpr ⟨x,(hc x).choose_spec.2.1⟩)
 have R:∀x:S,∃(W:Set S),zD W/\x∈W/\W⊆jj x (δ/4)/\
  j7 W:=by
  intro x;let e:=chartAt (zj E (Fin m)) x;have l1:e x∈e.target:=mem_chart_target _ x;have lo:zD (e.target ∩ e.symm ⁻¹' jj x (δ/4)):=e.continuousOn_invFun.isOpen_inter_preimage e.open_target kx
  have la:e x∈e.target ∩ e.symm ⁻¹' jj x (δ/4):=
   ⟨l1,by simp[e.left_inv (mem_chart_source _ x),show (0:E)<δ/4 by linarith]⟩
  obtain⟨r,hr,hj⟩:=jl.mp lo (e x) la;let B:=jj (e x) r;let W:=e.symm '' B;have lk:W=e.source ∩ e ⁻¹' B:=by{ext y;constructor;{rintro⟨z,hz,rfl⟩;refine⟨e.map_target (hj hz).1,?_⟩;change e (e.symm z)∈B;rwa[e.right_inv (hj hz).1]};{rintro⟨lt,lv⟩;exact⟨e y,lv,e.left_inv lt⟩}};have hh:zD W:=by{rw[lk];exact e.continuousOn_toFun.isOpen_inter_preimage e.open_source kx};have lx:x∈W:=⟨e x,kw hr,e.left_inv (mem_chart_source _ x)⟩;have lj:W⊆jj x (δ/4):=by{rintro _ ⟨z,hz,rfl⟩;exact (hj hz).2};have ha:j7 W:=((convex_ball (e x) r).isPathConnected ⟨e x,kw hr⟩).image' (e.continuousOn_invFun.mono (fun z hz=>(hj hz).1));exact⟨W,hh,lx,lj,ha⟩
 obtain⟨l7,lf⟩:=qI.elim_finite_subcover (fun x:S=>(R x).choose) (fun x=>(R x).choose_spec.1) (fun x _=>xG.mpr ⟨x,(R x).choose_spec.2.1⟩)
 let l8:=l7.equivFin
 let M:=l7.card;let p:Fin M->S:=fun i=>(l8.symm i).1;let W:Fin M->Set S:=fun i=>(R (p i)).choose;have hh:∀i,zD (W i):=fun i=>(R (p i)).choose_spec.1;have hG:∀i,p i∈W i:=fun i=>(R (p i)).choose_spec.2.1;have ht:∀i,W i⊆jj (p i) (δ/4):=fun i=>(R (p i)).choose_spec.2.2.1;have ha:∀i,j7 (W i):=fun i=>(R (p i)).choose_spec.2.2.2;have hw:∀x:S,∃i:Fin M,x∈W i:=by{intro x;have hx:=lf (xx x);simp only[xG,exists_prop] at hx;rcases hx with⟨y,hy,lw⟩;exact⟨l8 ⟨y,hy⟩,by simpa[W,p] using lw⟩}
 have hd:∀(i j:Fin M),(W i ∩ W j).Nonempty->∀(a b:S) (L D:Path a b),(∀s,L s∈W i ∪ W j)->(∀s,D s∈W i ∪ W j)->
  Nonempty (kq L D):=by
  rintro i j ⟨q,l3,l2⟩ a b L D ln lm;obtain⟨z,hz⟩:=lq q (xx q)
  have hC:W i ∪ W j⊆(hc z).choose:=fun y hy=>hz <| by
   rw[jh];rcases hy with hB | lu
   . calc dist y q<=dist y (p i)+dist (p i) q:=dist_triangle _ _ _
      _ = dist y (p i)+dist q (p i):=by rw[dist_comm (p i) q]
      _<δ/4+δ/4:=add_lt_add (jh.mp (ht i hB)) (jh.mp (ht i l3))
      _<δ:=by linarith
   . calc dist y q<=dist y (p j)+dist (p j) q:=dist_triangle _ _ _
      _ = dist y (p j)+dist q (p j):=by rw[dist_comm (p j) q]
      _<δ/4+δ/4:=add_lt_add (jh.mp (ht j lu)) (jh.mp (ht j l2))
      _<δ:=by linarith
  exact (hc z).choose_spec.2.2 a b L D (fun s=>hC (ln s)) (fun s=>hC (lm s))
 have hV:∀y:S,Joined v y:=by
  let A:Set S:={y:S | Joined v y};have lc:zD A:=by{rw[zy];intro y hy;obtain⟨i,hB⟩:=hw y;filter_upwards [(hh i).mem_nhds hB] with z hz;exact hy.trans ((ha i).joinedIn y hB z hz).joined};have hY:zE A:=by{rw[<-qP,zy];intro y hy;obtain⟨i,hB⟩:=hw y;filter_upwards [(hh i).mem_nhds hB] with z hz hzx;exact hy (hzx.trans ((ha i).joinedIn z hz y hB).joined)};have lb:A=xw:=IsClopen.eq_univ ⟨hY,lc⟩ ⟨v,Joined.refl v⟩;intro y
  have:y∈A:=lb ▸ xx y
  exact this
 classical
 let α:∀i:Fin M,Path v (p i):=fun i=>
  if h:v∈W i then ((ha i).joinedIn v h (p i) (hG i)).somePath else (hV (p i)).somePath
 have hJ:∀(i:Fin M) (h:v∈W i) (s:I),α i s∈W i:=fun i h s=>by{simp only[α,h,↓reduceDIte];exact ((ha i).joinedIn v h (p i) (hG i)).somePath_mem s}
 have hm:∀i j:Fin M,(W i ∩ W j).Nonempty->
  ∃β:Path (p i) (p j),∀s:I,β s∈W i ∪ W j:=by
  rintro i j ⟨q,l3,l2⟩;obtain⟨L,h8⟩:=(ha i).joinedIn (p i) (hG i) q l3;obtain⟨D,hg⟩:=(ha j).joinedIn q l2 (p j) (hG j);refine⟨L.trans D,fun s=>?_⟩;simp only[kr];split_ifs;{exact xO (h8 _)};{exact xP (hg _)}
 let h5:Fin M×Fin M->Path v v:=fun ij=>
  if h:(W ij.1 ∩ W ij.2).Nonempty then (α ij.1).trans ((hm ij.1 ij.2 h).choose.trans (α ij.2).symm) else Path.refl v
 let hI:=(finProdFinEquiv (m:=M) (n:=M));refine⟨M*M,fun k=>h5 (hI.symm k),?_⟩;intro F _ hf he l5 O
 have hE:∀i j:Fin M,hf.vF v (h5 (i,j))=
  he.vF v (h5 (i,j)):=fun i j=>by
  have:=l5 (hI (i,j));simpa[hI] using this
 have lh:∀i:Fin M,zD (O ⁻¹' W i):=fun i=>(hh i).preimage O.continuous;have lg:(univ:Set I)⊆⋃ i,O ⁻¹' W i:=fun s _=>by{obtain⟨i,hi⟩:=hw (O s);exact xG.mpr ⟨i,hi⟩};obtain⟨t,hM,h9,⟨K,hK⟩,hC⟩:=exists_monotone_Icc_subset_open_cover_unitInterval lh lg;let idx:T->Fin M:=fun r=>(hC r).choose;have hR:∀r,∀s∈Icc (t r) (t (r+1)),O s∈W (idx r):=fun r s hs=>(hC r).choose_spec hs;have hn:∀r,O (t r)∈W (idx r):=fun r=>hR r (t r) ⟨zQ,h9 (kl r)⟩
 let h0:∀r,Path (O (t r)) (p (idx r)):=fun r=>
  ((ha (idx r)).joinedIn (O (t r)) (hn r) (p (idx r)) (hG (idx r))).somePath
 have hb:∀r s,h0 r s∈W (idx r):=fun r s=>
  ((ha (idx r)).joinedIn (O (t r)) (hn r) (p (idx r)) (hG (idx r))).somePath_mem s
 let w:∀k,Path v (O (t k)):=fun k=>
  (QQ O (h9 (Nat.zero_le k))).cast (by rw[hM,O.source]) rfl
 let ψ:T->Path v v:=fun k=>(w k).trans ((h0 k).trans (α (idx k)).symm)
 have hZ:∀k:T,hf.vF v (ψ k)=he.vF v (ψ k):=by
  intro k
  induction k with
  | zero=>have ho:v∈W (idx 0):=by{have:=hn 0;rwa[hM,O.source] at this};have h1:∀s:I,((w 0).trans (h0 0)) s∈W (idx 0) ∪ W (idx 0):=fun s=>by{simp only[kr];split_ifs;{refine xO ?_;change O (wU (t 0) (t 0) _)∈W (idx 0);have lp:∀u:I,wU (t 0) (t 0) u=0:=fun u=>by{apply j8;simp[wU,hM]};rw[lp,O.source];exact ho};{exact xO (hb 0 _)}};have h2:∀s:I,α (idx 0) s∈W (idx 0) ∪ W (idx 0):=fun s=>xO (hJ (idx 0) ho s);obtain⟨H⟩:=hd (idx 0) (idx 0) ⟨v,ho,ho⟩ v (p (idx 0)) ((w 0).trans (h0 0)) (α (idx 0)) h1 h2;have hA:kq (ψ 0) (Path.refl v):=(Path.Homotopy.transAssoc (w 0) (h0 0) (α (idx 0)).symm).symm.trans ((H.hcomp (Path.Homotopy.refl (α (idx 0)).symm)).trans (Path.Homotopy.reflTransSymm (α (idx 0))).symm);rw[hf.loopMonodromy_homotopy v hA,he.loopMonodromy_homotopy v hA,hf.loopMonodromy_refl,he.loopMonodromy_refl]
  | succ k ih=>
   have hp:(W (idx k) ∩ W (idx (k+1))).Nonempty:=⟨O (t (k+1)),hR k (t (k+1)) ⟨h9 (kl k),zQ⟩,hn (k+1)⟩;let hl:Path (O (t k)) (O (t (k+1))):=QQ O (h9 (kl k))
   have hP:∀s:I,hl s∈W (idx k):=fun s=>
    hR k _ (Y9 (h9 (kl k)) s)
   let β:=(hm (idx k) (idx (k+1)) hp).choose;have hU:∀s:I,β s∈W (idx k) ∪ W (idx (k+1)):=(hm (idx k) (idx (k+1)) hp).choose_spec;have hH:∀s:I,((h0 k).symm.trans (hl.trans (h0 (k+1)))) s∈W (idx k) ∪ W (idx (k+1)):=by{intro s;simp only[kr];split_ifs;{exact xO (hb k _)};{exact xO (hP _)};{exact xP (hb (k+1) _)}};obtain⟨lr⟩:=hd (idx k) (idx (k+1)) hp (p (idx k)) (p (idx (k+1))) ((h0 k).symm.trans (hl.trans (h0 (k+1)))) β hH hU;obtain⟨hk⟩:=Vo O (h9 (Nat.zero_le k)) (h9 (kl k))
   have hHpref':Nonempty (kq ((w k).trans hl) (w (k+1))):=by
    let H':kq ((w k).trans hl) (w (k+1)):=
     {toFun:=hk.toFun,continuous_toFun:=hk.continuous_toFun,map_zero_left:=fun s=>hk.toHomotopy.map_zero_left s,map_one_left:=fun s=>hk.toHomotopy.map_one_left s
      prop':=fun u s hs=>by
       rcases hs with rfl | rfl;{exact (hk.prop' u 0 (xO rfl)).trans (by simp[w,Path.source,hM])}
       . exact (hk.prop' u 1 (xP rfl)).trans (by simp[w,Path.target])}
    exact⟨H'⟩
   obtain⟨l9⟩:=hHpref';have l4:h5 (idx k,idx (k+1))=(α (idx k)).trans (β.trans (α (idx (k+1))).symm):=by{simp[h5,hp,β]}
   have hT:∀(C:kN F S),C.vF v (ψ (k+1))=
    C.vF v (ψ k)*C.vF v (h5 (idx k,idx (k+1))):=by
    intro C;let i₀:=(C.cover v).choose;have c:v∈C.U i₀:=(C.cover v).choose_spec;let lD:=(C.cover (O (t k))).choose;have h6:=(C.cover (O (t k))).choose_spec;let lB:=(C.cover (O (t (k+1)))).choose;have h3:=(C.cover (O (t (k+1)))).choose_spec;let lE:=(C.cover (p (idx k))).choose;have h7:=(C.cover (p (idx k))).choose_spec;let lC:=(C.cover (p (idx (k+1)))).choose;have h4:=(C.cover (p (idx (k+1)))).choose_spec
    have l0:C.vG β h7 h4=(C.vG (h0 k) h6 h7)⁻¹ *
     (C.vG hl h6 h3*C.vG (h0 (k+1)) h3 h4):=by
     rw[<-C.monodromy_homotopy lr h7 h4,C.vD (h0 k).symm (hl.trans (h0 (k+1))) h7 h6 h4,C.monodromy_symm (h0 k) h6 h7,C.vD hl (h0 (k+1)) h6 h3 h4]
    have hQ:C.vG (w (k+1)) c h3=
     C.vG (w k) c h6*C.vG hl h6 h3:=by
     rw[<-C.monodromy_homotopy l9 c h3,C.vD (w k) hl c h6 h3]
    unfold kN.vF;rw[l4];change C.vG (ψ (k+1)) c c=C.vG (ψ k) c c*C.vG ((α (idx k)).trans (β.trans (α (idx (k+1))).symm)) c c;simp only[ψ];rw[C.vD (w (k+1)) _ c h3 c,C.vD (h0 (k+1)) _ h3 h4 c,C.monodromy_symm (α (idx (k+1))) c h4,C.vD (w k) _ c h6 c,C.vD (h0 k) _ h6 h7 c,C.monodromy_symm (α (idx k)) c h7,C.vD (α (idx k)) _ c h7 c,C.vD β _ h7 h4 c,C.monodromy_symm (α (idx (k+1))) c h4,hQ,l0];group
   rw[hT hf,hT he,ih,hE (idx k) (idx (k+1))]
 have hu:t K=1:=hK K zQ;have hv:v∈W (idx K):=by{have:=hn K;rwa[hu,O.target] at this}
 have hL:Nonempty (kq ((h0 K).cast (by rw[hu,O.target]) rfl) (α (idx K))):=hd (idx K) (idx K) ⟨v,hv,hv⟩ v (p (idx K))
  ((h0 K).cast (by rw[hu,O.target]) rfl) (α (idx K))
  (fun s=>xO (hb K s)) (fun s=>xO (hJ (idx K) hv s))
 obtain⟨ll⟩:=hL;have hO:(w K).cast rfl (by rw[hu,O.target])=O:=by{ext s;change O (wU (t 0) (t K) s)=O s;congr 1;apply j8;simp[wU,hM,hu]}
 have hF:∀(C:kN F S),C.vF v (ψ K)=C.vF v O:=by
  intro C;let i₀:=(C.cover v).choose;have c:v∈C.U i₀:=(C.cover v).choose_spec;let lF:=(C.cover (p (idx K))).choose;have hq:=(C.cover (p (idx K))).choose_spec
  have h1:C.vG (ψ K) c c=
   C.vG ((w K).cast rfl (by rw[hu,O.target])) c c *
   (C.vG ((h0 K).cast (by rw[hu,O.target]) rfl) c hq *
    (C.vG (α (idx K)) c hq)⁻¹):=by
   have hS:ψ K=((w K).cast rfl (by rw[hu,O.target])).trans
    (((h0 K).cast (by rw[hu,O.target]) rfl).trans (α (idx K)).symm):=by
    ext s;simp[ψ,kr]
   rw[hS,C.vD _ _ c c c,C.vD _ _ c hq c,C.monodromy_symm (α (idx K)) c hq]
  unfold kN.vF;change C.vG (ψ K) c c=C.vG O c c;rw[h1,hO,C.monodromy_homotopy ll c hq,mul_inv_cancel,mul_one]
 rw[<-hF hf,<-hF he];exact hZ K
structure kM (F:Type) [Group F] (B:Type) [zl B] where
 V:Set B
 Za:zD V
 K:Set B
 Zb:zF K
 Zc:K⊆V
 cocycle:kN F V
 Zg:cocycle.ι
 Z7:∀x:V,x.1∉K->x∈cocycle.U Zg
 base:B
 Z8:base∈V
 Z9:base∉K
 loop:Path (⟨base,Z8⟩:V) (⟨base,Z8⟩:V)
 Z6 :cocycle.vG loop (Z7 ⟨base,Z8⟩ Z9) (Z7 ⟨base,Z8⟩ Z9)≠1
lemma KJ (m:T)(F:Type)[Group F][Fintype F](B:Type)[zl B](v:T->kM F B)(hX:Pairwise fun a b=>Disjoint (v a).V (v b).V)(S:Type)[zl S][zs S][zm S][zo S][zr S][zq (zj E (Fin m)) S](U:Set S)(l7:zD U)(e:B≃ₜU):False:=by
 let hd:B->S:=fun x=>(e x).1;have h6:xr hd:=ja.comp e.injective;have hB:zG hd:=l7.isOpenMap_subtype_val.comp e.isOpenMap;have hC:zh hd:=kE e.continuous;obtain⟨h5⟩:=(qO:Nonempty S);obtain⟨N,Γ,lr⟩:=K7 m S h5
 have lf:∃M:T,(Fintype.card F)^N<2^M:=
  ⟨(Fintype.card F)^N+1,Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _))⟩
 obtain⟨M,hM⟩:=lf
 have lh:∀y:S,Joined h5 y:=by
  let A:Set S:={y:S | Joined h5 y}
  have l3:∀y:S,∃W:Set S,zD W/\y∈W/\j7 W:=fun y=>by
   let c:=chartAt (zj E (Fin m)) y;obtain⟨r,hr,hK⟩:=jl.mp c.open_target (c y) (mem_chart_target _ y);refine⟨c.symm '' jj (c y) r,?_,⟨c y,kw hr,c.left_inv (mem_chart_source _ y)⟩,?_⟩
   . have hQ:c.symm '' jj (c y) r=c.source ∩ c ⁻¹' jj (c y) r:=by
      ext z;constructor;{rintro⟨w,hw,rfl⟩;refine⟨c.map_target (hK hw),?_⟩;change c (c.symm w)∈jj (c y) r;rwa[c.right_inv (hK hw)]};{rintro⟨lu,lw⟩;exact⟨c z,lw,c.left_inv lu⟩}
     rw[hQ];exact c.continuousOn_toFun.isOpen_inter_preimage c.open_source kx
   {exact ((convex_ball (c y) r).isPathConnected ⟨c y,kw hr⟩).image' (c.continuousOn_invFun.mono hK)}
  have ld:zD A:=by{rw[zy];intro y hy;obtain⟨W,l6,hO,hT⟩:=l3 y;filter_upwards [l6.mem_nhds hO] with z hz;exact hy.trans (hT.joinedIn y hO z hz).joined};have hY:zE A:=by{rw[<-qP,zy];intro y hy;obtain⟨W,l6,hO,hT⟩:=l3 y;filter_upwards [l6.mem_nhds hO] with z hz hZ;exact hy (hZ.trans (hT.joinedIn z hz y hO).joined)};have lc:A=xw:=IsClopen.eq_univ ⟨hY,ld⟩ ⟨h5,Joined.refl h5⟩;intro y
  have:y∈A:=lc ▸ xx y
  exact this
 let hv:Set S:=(⋃ k:Fin M,hd '' (v k).K)ᶜ;have hL:zD hv:=by{have lB:zE (⋃ k:Fin M,hd '' (v k).K):=isClosed_iUnion_of_finite fun k=>((v k).Zb.image hC).isClosed;exact lB.isOpen_compl}
 let D (R:Fin M->Bool):kN F S:=
  {ι:=Option (Σ k:Fin M,if R k then (v k).cocycle.ι else Unit),U:=fun idx=>match idx with
    | none=>hv
    | some ⟨k,i⟩=>
     if h:R k=true then
      hd '' (j9 '' (v k).cocycle.U (cast (by simp[h]) i))
     else hd '' (v k).V
   Zd:=fun idx=>match idx with
    | none=>hL
    | some ⟨k,i⟩=>by{dsimp only;split_ifs with h;{exact hB _ ((v k).Za.isOpenMap_subtype_val _ ((v k).cocycle.Zd _))};{exact hB _ (v k).Za}}
   cover:=fun s=>by{by_cases hs:s∈hv;{exact⟨none,hs⟩};{simp only[hv,mem_compl_iff,not_not,xG,xA] at hs;rcases hs with⟨k,x,hI,rfl⟩;have hH:x∈(v k).V:=(v k).Zc hI;by_cases hk:R k=true;{obtain⟨i,hi⟩:=(v k).cocycle.cover ⟨x,hH⟩;refine⟨some ⟨k,cast (by simp[hk]) i⟩,?_⟩;simp only[hk,↓reduceDIte,cast_cast,cast_eq];exact⟨x,⟨⟨x,hH⟩,hi,rfl⟩,rfl⟩};{refine⟨some ⟨k,cast (by simp[hk]) ()⟩,?_⟩;simp only[hk,↓reduceDIte];exact⟨x,hH,rfl⟩}}}
   g:=fun a b=>match a,b with
    | none,none=>1
    | none,some ⟨k,j⟩=>
     if h:R k=true then
      (v k).cocycle.g (v k).Zg (cast (by simp[h]) j)
     else 1
    | some ⟨k,i⟩,none=>
     if h:R k=true then
      (v k).cocycle.g (cast (by simp[h]) i) (v k).Zg
     else 1
    | some ⟨L,i⟩,some ⟨h3,j⟩=>
     if hk:L=h3 then
      if h:R L=true then
       (v L).cocycle.g (cast (by simp[h]) i) (cast (by subst hk;simp[h]) j)
      else 1
     else 1
   Ze:=fun a=>match a with
    | none=>rfl
    | some ⟨k,i⟩=>by{dsimp only;split_ifs with h1 h2;{exact (v k).cocycle.Ze _};{rfl};{exact qN rfl h1}}
   cocycle:=fun a b c ⟨s,⟨hsa,hsb⟩,hsc⟩=>by
    have hg:∀(k:Fin M) (i:if R k then (v k).cocycle.ι else Unit),
     (if h:R k=true then
      hd '' (j9 '' (v k).cocycle.U (cast (by simp[h]) i))
     else hd '' (v k).V)⊆hd '' (v k).V:=by
     intro k i y hy;split_ifs at hy with h;{rcases hy with⟨x,⟨⟨x',ha⟩,_,rfl⟩,rfl⟩;exact⟨x',ha,rfl⟩};{exact hy}
    have hn:∀(L h3:Fin M) (he:B) (_:he∈(v L).V) (hm:B) (_:hm∈(v h3).V),
     hd he=hd hm->L=h3:=by
     intro L h3 he lb hm la hQ;have hx:he=hm:=h6 hQ;subst hx;by_contra lz;have hne':(L:T)≠(h3:T):=fun h=>lz (kj h);exact xH.mp (hX hne') lb la
    have hl:∀(k:Fin M) (x:B) (hH:x∈(v k).V),
     hd x∈hv->⟨x,hH⟩∈(v k).cocycle.U (v k).Zg:=by
     intro k x hH hV;apply (v k).Z7 ⟨x,hH⟩;intro hI;apply hV;exact xG.mpr ⟨k,x,hI,rfl⟩
    cases a with
    | none=>
     cases b with
     | none=>
      cases c with
      | none=>simp
      | some kc=>simp
     | some kb=>
      rcases kb with⟨h3,j⟩
      cases c with
      | none=>dsimp only at hsb ⊢;by_cases h:R h3=true;{simp only[h,↓reduceDIte] at hsb ⊢;rcases hsb with⟨x,⟨⟨x',ha⟩,hG,rfl⟩,rfl⟩;have hf:=hl h3 x' ha hsa;exact (v h3).cocycle.g_inv ⟨⟨x',ha⟩,hf,hG⟩};{simp[h]}
      | some kc=>rcases kc with⟨h9,l⟩;have ⟨hm,hx₂V,hx₂eq⟩:=hg h3 j hsb;have ⟨x₃,hx₃V,hx₃eq⟩:=hg h9 l hsc;have lo:h3=h9:=hn h3 h9 hm hx₂V x₃ hx₃V (hx₂eq.trans hx₃eq.symm);subst lo;dsimp only at hsb hsc ⊢;by_cases h:R h3=true;{simp only[h,↓reduceDIte] at hsb hsc ⊢;rcases hsb with⟨x,⟨⟨x',ha⟩,hG,rfl⟩,rfl⟩;rcases hsc with⟨y,⟨⟨y',l1⟩,l0,rfl⟩,hE⟩;have hF:x'=y':=h6 hE.symm;subst hF;have hf:=hl h3 x' ha hsa;exact (v h3).cocycle.cocycle _ _ _ ⟨⟨x',ha⟩,⟨hf,hG⟩,l0⟩};{simp[h]}
    | some ka=>
     rcases ka with⟨L,i⟩
     cases b with
     | none=>
      cases c with
      | none=>simp
      | some kc=>rcases kc with⟨h9,l⟩;have ⟨he,hx₁V,hx₁eq⟩:=hg L i hsa;have ⟨x₃,hx₃V,hx₃eq⟩:=hg h9 l hsc;have hS:L=h9:=hn L h9 he hx₁V x₃ hx₃V (hx₁eq.trans hx₃eq.symm);subst hS;dsimp only at hsa hsc ⊢;by_cases h:R L=true;{simp only[h,↓reduceDIte] at hsa hsc ⊢;rcases hsa with⟨x,⟨⟨x',ha⟩,hP,rfl⟩,rfl⟩;rcases hsc with⟨y,⟨⟨y',l1⟩,l0,rfl⟩,hE⟩;have hF:x'=y':=h6 hE.symm;subst hF;have hf:=hl L x' ha hsb;exact (v L).cocycle.cocycle _ _ _ ⟨⟨x',ha⟩,⟨hP,hf⟩,l0⟩};{simp[h]}
     | some kb=>
      rcases kb with⟨h3,j⟩;have ⟨he,hx₁V,hx₁eq⟩:=hg L i hsa;have ⟨hm,hx₂V,hx₂eq⟩:=hg h3 j hsb;have lp:L=h3:=hn L h3 he hx₁V hm hx₂V (hx₁eq.trans hx₂eq.symm);subst lp
      cases c with
      | none=>dsimp only at hsa hsb ⊢;by_cases h:R L=true;{simp only[h,↓reduceDIte] at hsa hsb ⊢;rcases hsa with⟨x,⟨⟨x',ha⟩,hP,rfl⟩,rfl⟩;rcases hsb with⟨y,⟨⟨y',l1⟩,hG,rfl⟩,hE⟩;have hF:x'=y':=h6 hE.symm;subst hF;have hf:=hl L x' ha hsc;exact (v L).cocycle.cocycle _ _ _ ⟨⟨x',ha⟩,⟨hP,hG⟩,hf⟩};{simp[h]}
      | some kc=>
       rcases kc with⟨h9,l⟩;have ⟨x₃,hx₃V,hx₃eq⟩:=hg h9 l hsc;have hS:L=h9:=hn L h9 he hx₁V x₃ hx₃V (hx₁eq.trans hx₃eq.symm);subst hS;dsimp only at hsa hsb hsc ⊢;by_cases h:R L=true;{simp only[h,↓reduceDIte] at hsa hsb hsc ⊢;rcases hsa with⟨x,⟨⟨x',ha⟩,hP,rfl⟩,rfl⟩;rcases hsb with⟨y,⟨⟨y',l1⟩,hG,rfl⟩,hE⟩;rcases hsc with⟨z,⟨⟨z',lC⟩,lv,rfl⟩,hZ⟩;have hF:x'=y':=h6 hE.symm;have lx:x'=z':=h6 hZ.symm;subst hF;subst lx;exact (v L).cocycle.cocycle _ _ _ ⟨⟨x',ha⟩,⟨hP,hG⟩,lv⟩}
       . simp[h]}
 have lq:xr (fun (R:Fin M->Bool) (r:Fin N)=>(D R).vF h5 (Γ r)):=by
  intro hp ho hQ
  funext k
  let bk:S:=hd (v k).base;have hJ:bk∈hv:=by{intro l2;simp only[xG,xA] at l2;rcases l2 with⟨k',x,hI,ll⟩;have ly:x=(v k).base:=h6 ll;subst ly;by_cases li:(k':T)=(k:T);{have ln:k'=k:=kj li;rw[ln] at hI;exact (v k).Z9 hI};{exact xH.mp (hX li) ((v k').Zc hI) (v k).Z8}};let hN:Path h5 bk:=(lh bk).somePath;let lk:Path bk bk:=(v k).loop.map (hC.comp J);let hD:Path h5 h5:=hN.trans (lk.trans hN.symm);have h8:(D hp).vF h5 hD=(D ho).vF h5 hD:=lr F (D hp) (D ho) (fun r=>congrFun hQ r) hD;have hq:∀(R:Fin M->Bool),R k=false->(D R).vF h5 hD=1:=by{intro R hk;have h0:bk∈(D R).U none:=hJ;have l4:∀s:I,lk s∈(D R).U (some ⟨k,cast (by simp[hk]) ()⟩):=fun s=>by{dsimp only[D];simp only[hk,jX,↓reduceDIte];exact⟨((v k).loop s).1,((v k).loop s).2,rfl⟩};have hu:(D R).vG lk h0 h0=1:=by{rw[(D R).monodromy_of_subset lk l4 h0 h0];dsimp only[D];simp[hk]};let i₀:=((D R).cover h5).choose;have hb:=((D R).cover h5).choose_spec;unfold kN.vF;change (D R).vG hD hb hb=1;rw[(D R).monodromy_conj hN lk hb h0,hu,mul_one,mul_inv_cancel]}
  have hA:∀(R:Fin M->Bool),R k=true->(D R).vF h5 hD≠1:=by
   intro R hk;have h0:bk∈(D R).U none:=hJ
   have hu:(D R).vG lk h0 h0=(v k).cocycle.vG (v k).loop ((v k).Z7 ⟨(v k).base,(v k).Z8⟩ (v k).Z9)
    ((v k).Z7 ⟨(v k).base,(v k).Z8⟩ (v k).Z9):=by
    let Ck:=(v k).cocycle;let ik:=(v k).Zg;have hh:(⟨(v k).base,(v k).Z8⟩:(v k).V)∈Ck.U ik:=(v k).Z7 ⟨(v k).base,(v k).Z8⟩ (v k).Z9;obtain⟨h4,lj⟩:=(D R).vB lk.toContinuousMap (by simpa using h0) 1;let O:Ck.ι->(D R).ι:=fun i=>some ⟨k,cast (by simp[hk,Ck]) i⟩
    have h7:∀(s:I) (i:Ck.ι),(v k).loop s∈Ck.U i->
     lk s∈(D R).U (O i):=fun s i hi=>by
     dsimp only[D,O];simp only[hk,↓reduceDIte,cast_cast,cast_eq];exact⟨((v k).loop s).1,⟨(v k).loop s,hi,rfl⟩,rfl⟩
    have l5:∀(i j:Ck.ι),(D R).g (O i) (O j)=Ck.g i j:=fun i j=>by{dsimp only[D,O];simp only[↓reduceDIte,hk,cast_cast,cast_eq];rfl}
    let Lk:Ck.Lift (v k).loop.toContinuousMap:=
     {val:=fun s i hi=>h4.val s (O i) (h7 s i hi)
      equiv:=fun s i j hi hj=>by{rw[h4.equiv s (O i) (O j) (h7 s i hi) (h7 s j hj),l5]}
      Zf:=fun s=>by
       obtain⟨W,hW,j,hU,hc⟩:=h4.Zf s;obtain⟨i,hi⟩:=Ck.cover ((v k).loop s);let W':=W ∩ ((v k).loop ⁻¹' Ck.U i);have hW':W'∈𝓝 s:=kg hW (((Ck.Zd i).preimage (v k).loop.continuous).mem_nhds hi);refine⟨W',hW',i,fun t ht=>ht.2,fun t ht=>?_⟩;have h1:=h4.equiv t j (O i) (hU t ht.1) (h7 t i ht.2);have h2:=h4.equiv s j (O i) (hU s (zx hW)) (h7 s i hi)
       rw[h1,h2,hc t ht.1]}
    have ls:Lk.val 0 ik (by simpa using hh)=1:=by{change h4.val 0 (O ik) _=1;rw[h4.equiv 0 none (O ik) (by simpa using h0) _,lj,one_mul];dsimp only[D,O];simp only[hk,↓reduceDIte,cast_cast,cast_eq];exact Ck.Ze ik};have l8:=Ck.vE (v k).loop Lk hh hh;rw[ls,one_mul] at l8;have l9:=(D R).vE lk h4 h0 h0;rw[lj,one_mul] at l9
    have lt:h4.val 1 (O ik) (h7 1 ik (by simpa using hh))=
     h4.val 1 none (by simpa using h0):=by
     rw[h4.equiv 1 none (O ik) (by simpa using h0) _];dsimp only[D,O];simp only[hk,↓reduceDIte,cast_cast,cast_eq];rw[(v k).cocycle.Ze (v k).Zg,mul_one]
    rw[<-l9,<-lt];exact l8
   let i₀:=((D R).cover h5).choose;have hb:=((D R).cover h5).choose_spec;unfold kN.vF;change (D R).vG hD hb hb≠1;rw[(D R).monodromy_conj hN lk hb h0,hu];intro lg
   have lm:(v k).cocycle.vG (v k).loop ((v k).Z7 ⟨(v k).base,(v k).Z8⟩ (v k).Z9)
    ((v k).Z7 ⟨(v k).base,(v k).Z8⟩ (v k).Z9)=1:=by
    let a:=(D R).vG hN hb h0
    let hR:=(v k).cocycle.vG (v k).loop
     ((v k).Z7 ⟨(v k).base,(v k).Z8⟩ (v k).Z9)
     ((v k).Z7 ⟨(v k).base,(v k).Z8⟩ (v k).Z9)
    have h1:a*hR*a⁻¹=1:=lg
    calc hR=a⁻¹*(a*hR*a⁻¹)*a:=by group
     _ = a⁻¹*1*a:=by rw[h1]
     _ = 1:=by group
   exact (v k).Z6 lm
  cases h1:hp k <;> cases h2:ho k;{rfl};{rw[hq hp h1] at h8;exact qN h8.symm (hA ho h2)};{rw[hq ho h2] at h8;exact qN h8 (hA hp h1)};{rfl}
 have lA:=Fintype.card_le_of_injective _ lq;simp only[Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at lA;omega
end FlatCocycleTheory
end P
namespace P
open Set Topology
open scoped Manifold unitInterval
lemma Jg {X:Type*}[zl X]{ι:Type*}[Countable ι](U:ι->Set X)(j:∀i,zD (U i))(w:∀x:X,∃i,x∈U i)(N:∀i,zm (U i)):zm X:=by
 let B:∀i:ι,Set (Set (U i)):=fun i=>(ks (U i)).choose
 have h:∀i,(B i).Countable:=fun i=>
  (ks (U i)).choose_spec.1
 have c:∀i,TopologicalSpace.IsTopologicalBasis (B i):=fun i=>
  (ks (U i)).choose_spec.2.2
 let G:Set (Set X):=⋃ i:ι,(fun s:Set (U i)=>(j9 '' s:Set X)) '' (B i);refine⟨⟨G,Set.countable_iUnion fun i=>(h i).image _,?_⟩⟩;refine (TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_).eq_generateFrom;{intro u t;rcases xG.mp t with⟨i,s,e,rfl⟩;exact (j i).isOpenMap_subtype_val _ ((c i).isOpen e)};{intro x u D t;obtain⟨i,k⟩:=w x;have b:zD ((j9:U i->X) ⁻¹' u):=t.preimage J;obtain⟨s,e,L,v⟩:=(c i).isOpen_iff.mp b ⟨x,k⟩ D;refine⟨j9 '' s,xG.mpr ⟨i,s,e,rfl⟩,⟨⟨x,k⟩,L,rfl⟩,?_⟩;rintro _ ⟨z,M,rfl⟩;exact v M}
def Qv {X Y:Type*}[zl X][zl Y][Nonempty X][Nonempty Y]{U:Set X}{V:Set Y}(j:zD U)(i:zD V)(e:U≃ₜV):zn X Y:=by
 classical
 refine
  {toFun:=fun x=>if c:x∈U then (e ⟨x,c⟩).1 else ky Y,invFun:=fun y=>if b:y∈V then (e.symm ⟨y,b⟩).1 else ky X,source:=U,target:=V
   map_source':=fun x c=>by simp[c]
   map_target':=fun y b=>by simp[b]
   left_inv':=fun x c=>by simp[c]
   right_inv':=fun y b=>by simp[b]
   open_source:=j
   open_target:=i
   continuousOn_toFun:=by
    rw[ze]
    have h:U.domRestrict (fun x=>if c:x∈U then (e ⟨x,c⟩).1 else ky Y)=
     j9 ∘ e:=by
     funext ⟨x,c⟩;simp[Set.domRestrict,c]
    rw[h];exact kE e.continuous
   continuousOn_invFun:=by
    rw[ze]
    have h:V.domRestrict (fun y=>if b:y∈V then (e.symm ⟨y,b⟩).1 else ky X)=
     j9 ∘ e.symm:=by
     funext ⟨y,b⟩;simp[Set.domRestrict,b]
    rw[h]
    exact kE e.symm.continuous}
lemma Kn {X Y:Type*}[zl X][zl Y][Nonempty X][Nonempty Y]{U:Set X}{V:Set Y}(h:zD U)(c:zD V)(e:U≃ₜV){x:X}(b:x∈U):Qv h c e x=(e ⟨x,b⟩).1:=by change (by classical exact if b:x∈U then (e ⟨x,b⟩).1 else ky Y)=_;simp[b]
def Jv {X:Type*}[zl X][Nonempty X](P:X->Prop)(b:∀x:X,∃(U:Set X) (V:Set (zk 4)) (_:zD U) (_:zD V) (c:x∈U) (e:U≃ₜV),∀u:U,(e u).1.1.ofLp 0=0↔P u.1):zq (zk 4) X where
 atlas:=xz fun x:X=>
  Qv (b x).choose_spec.choose_spec.choose (b x).choose_spec.choose_spec.choose_spec.choose (b x).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
 chartAt x:=Qv (b x).choose_spec.choose_spec.choose (b x).choose_spec.choose_spec.choose_spec.choose (b x).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
 mem_chart_source x:=(b x).choose_spec.choose_spec.choose_spec.choose_spec.choose
 chart_mem_atlas x:=⟨x,rfl⟩
lemma Xx {X:Type*}[zl X][Nonempty X](P:X->Prop)(b:∀x:X,∃(U:Set X) (V:Set (zk 4)) (_:zD U) (_:zD V) (h:x∈U) (e:U≃ₜV),∀u:U,(e u).1.1.ofLp 0=0↔P u.1)(x:X):let _:zq (zk 4) X:=Jv P b
 x∈(𝓡∂ 4).boundary X↔P x:=by
 let _:zq (zk 4) X:=Jv P b;change (𝓡∂ 4).IsBoundaryPoint x↔P x;rw[ModelWithCorners.isBoundaryPoint_iff,frontier_range_modelWithCornersEuclideanHalfSpace]
 have c:(extChartAt (𝓡∂ 4) x x).ofLp 0=
  ((b x).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
   ⟨x,(b x).choose_spec.choose_spec.choose_spec.choose_spec.choose⟩).1.1.ofLp 0:=by
  change ((Qv (b x).choose_spec.choose_spec.choose (b x).choose_spec.choose_spec.choose_spec.choose (b x).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose) x).1.ofLp 0=_;rw[Kn]
 change 0=(extChartAt (𝓡∂ 4) x x).ofLp 0↔P x;rw[c,j1];exact (b x).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec ⟨x,(b x).choose_spec.choose_spec.choose_spec.choose_spec.choose⟩
def Q5:{p:E×E // ¬(0<p.1/\0<p.2)}≃ₜ{p:E×E // 0<=p.1} where
 toFun p:=⟨(-min p.1.1 p.1.2,p.1.1-p.1.2),by
  have h:=p.2;simp only[not_and_or,qw] at h;rcases h with e | c;{linarith[zV p.1.1 p.1.2]}
  . linarith[zW p.1.1 p.1.2]⟩
 invFun q:=⟨(max q.1.2 0-q.1.1,max (-q.1.2) 0-q.1.1),by
  have i:0<=q.1.1:=q.2;rcases le_total 0 q.1.2 with b | b;{intro ⟨_,c⟩;rw[zS (by linarith:-q.1.2<=0)] at c;linarith}
  . intro ⟨e,_⟩;rw[zS b] at e;linarith⟩
 left_inv p:=by{apply j8;apply jb <;> dsimp only;{rcases le_total p.1.1 p.1.2 with h | h;{rw[zT h,zS (by linarith)];ring};{rw[zR h,zU (by linarith)];ring}};{rcases le_total p.1.1 p.1.2 with h | h;{rw[zT h,zU (by linarith)];ring};{rw[zR h,zS (by linarith)];ring}}}
 right_inv q:=by{apply j8;apply jb <;> dsimp only;{rcases le_total 0 q.1.2 with b | b;{rw[zU b,zS (by linarith),zR (by linarith)];ring};{rw[zS b,zU (by linarith),zT (by linarith)];ring}};{rcases le_total 0 q.1.2 with b | b;{rw[zU b,zS (by linarith)];ring};{rw[zS b,zU (by linarith)];ring}}}
 continuous_toFun:=by{refine j4 (j5 ?_ ?_) _;{exact ((kG J).min (kF J)).neg};{exact (kG J).sub (kF J)}}
 continuous_invFun:=by{refine j4 (j5 ?_ ?_) _;{exact ((kF J).max Q).sub (kG J)};{exact (((kF J).neg).max Q).sub (kG J)}}
lemma wh (p:{p:E×E // ¬(0<p.1/\0<p.2)}):(Q5 p).1.1=0↔(p.1.1=0/\0<=p.1.2)\/(p.1.2=0/\0<=p.1.1):=by change -min p.1.1 p.1.2=0↔_;rw[neg_eq_zero];rcases le_total p.1.1 p.1.2 with h | h;{rw[zT h];exact⟨fun b=>xO ⟨b,by linarith⟩,by rintro (⟨b,_⟩ | ⟨b,c⟩);exact b;linarith⟩};{rw[zR h];exact⟨fun b=>xP ⟨b,by linarith⟩,by rintro (⟨b,c⟩ | ⟨b,_⟩);linarith;exact b⟩}
def Km {A B:Type*}{C:Set B}(φ:C->A):A ⊕ B->A ⊕ B->Prop
 | Sum.inl a₁,Sum.inl a₂=>a₁=a₂
 | Sum.inr b₁,Sum.inr b₂=>b₁=b₂
 | Sum.inr b,Sum.inl a=>∃h:b∈C,φ ⟨b,h⟩=a
 | Sum.inl a,Sum.inr b=>∃h:b∈C,φ ⟨b,h⟩=a
lemma VK {A B:Type*}{C:Set B}{φ:C->A}(hφ:xr φ):Equivalence (Km φ) where
 refl x:=by cases x <;> rfl
 symm {x y} h:=by{cases x <;> cases y <;> simp only[Km] at h ⊢;{exact h.symm};{exact h};{exact h};{exact h.symm}}
 trans {x y z} h₁ h₂:=by{cases x <;> cases y <;> cases z <;> simp only[Km] at h₁ h₂ ⊢;{exact h₁.trans h₂};{rcases h₂ with⟨h,rfl⟩;exact⟨h,h₁.symm⟩};{rcases h₁ with⟨e,rfl⟩;rcases h₂ with⟨i,b⟩;exact b};{rcases h₁ with⟨e,c⟩;subst h₂;exact⟨e,c⟩};{rcases h₁ with⟨e,rfl⟩;exact⟨e,h₂⟩};{rcases h₁ with⟨e,c⟩;rcases h₂ with⟨i,b⟩;exact zA j9 (hφ (c.trans b.symm))};{subst h₁;exact h₂};{exact h₁.trans h₂}}
abbrev kH {A B:Type*}[zl A][zl B]{C:Set B}(φ:C->A)(hφ:xr φ):Type _:=
 Quotient ⟨Km φ,VK hφ⟩
namespace kH
variable {A B:Type*} [zl A] [zl B]
 {C:Set B} {φ:C->A} {hφ:xr φ}
def mk:A ⊕ B->kH φ hφ:=Quotient.mk ⟨Km φ,VK hφ⟩
def inl (a:A):kH φ hφ:=mk (Sum.inl a)
def inr (b:B):kH φ hφ:=mk (Sum.inr b)
lemma isQuotientMap_mk:ke (mk (φ:=φ) (hφ:=hφ)):=
 isQuotientMap_quotient_mk'
lemma continuous_mk:zh (mk (φ:=φ) (hφ:=hφ)):=isQuotientMap_mk.continuous
lemma kW:zh (inl (φ:=φ) (hφ:=hφ)):=continuous_mk.comp _root_.continuous_inl
lemma kX:zh (inr (φ:=φ) (hφ:=hφ)):=continuous_mk.comp _root_.continuous_inr
lemma v9 (c:C):inr (φ:=φ) (hφ:=hφ) c.1=inl (φ c):=Quotient.sound ⟨c.2,rfl⟩
lemma kU:xr (inl (φ:=φ) (hφ:=hφ)):=fun _ _ h=>Quotient.exact h
lemma kV:xr (inr (φ:=φ) (hφ:=hφ)):=fun _ _ h=>Quotient.exact h
lemma kT (b:B)(a:A):inr (φ:=φ) (hφ:=hφ) b=inl a↔∃h:b∈C,φ ⟨b,h⟩=a:=⟨fun h=>Quotient.exact h,fun h=>Quotient.sound h⟩
lemma isOpen_iff {U:Set (kH φ hφ)}:zD U↔zD (inl ⁻¹' U)/\zD (inr ⁻¹' U):=by rw[<-isQuotientMap_mk.isOpen_preimage,isOpen_sum_iff];rfl
lemma kY {e:Set A}(v:zD e)(h:∀c:C,φ c∉e):zD (inl (φ:=φ) (hφ:=hφ) '' e):=by
 rw[isOpen_iff];constructor;{rwa[kU.preimage_image]}
 . have i:inr (φ:=φ) (hφ:=hφ) ⁻¹' (inl '' e)=∅:=by
    ext b;simp only[xB,xA,mem_empty_iff_false,iff_false];rintro⟨a,t,j⟩;obtain⟨k,rfl⟩:=(kT b a).mp j.symm;exact h ⟨b,k⟩ t
   rw[i];exact isOpen_empty
def v6 {X Y:Type*}[zl X][zl Y](f:X->Y)(e:zh f)(b:kt f)(c:zG f):X≃ₜY where
 toEquiv:=xv f b
 continuous_toFun:=e
 continuous_invFun:=by{rw[continuous_def];intro U k;have i:(xv f b).symm ⁻¹' U=f '' U:=by{ext y;simp only[xB,xA];constructor;{intro h;exact⟨(xv f b).symm y,h,(xv f b).apply_symm_apply y⟩};{rintro⟨x,j,rfl⟩;simpa using j}};change zD ((xv f b).symm ⁻¹' U);rw[i];exact c U k}
def v4 {b:Set A}(M:zD b)(L:∀c:C,φ c∉b):b≃ₜ(inl (φ:=φ) (hφ:=hφ) '' b):=
 let f:b->(inl (φ:=φ) (hφ:=hφ) '' b):=fun a=>⟨inl a.1,⟨a.1,a.2,rfl⟩⟩;have v:zh f:=(kW.comp J).subtype_mk _;have w:kt f:=by{refine⟨fun h1 h0 h=>j8 (kU (zA j9 h)),?_⟩;rintro⟨_,a,ha,rfl⟩;exact⟨⟨a,ha⟩,rfl⟩};have t:zG f:=by{intro W hW;obtain⟨O,k,rfl⟩:=qJ.mp hW;have R:zD (O ∩ b):=k.inter M;have hdisj':∀c:C,φ c∉O ∩ b:=fun c S=>L c S.2;have e:=kY (φ:=φ) (hφ:=hφ) R hdisj';rw[qJ];refine⟨inl '' (O ∩ b),e,?_⟩;ext ⟨_,a,haU,rfl⟩;simp only[xB,xA,f];constructor;{rintro⟨N,⟨i,j⟩,D⟩;obtain rfl:=kU D;exact⟨⟨N,j⟩,i,rfl⟩};{rintro⟨⟨N,j⟩,i,D⟩;obtain rfl:=kU (zA j9 D);exact⟨N,⟨i,j⟩,rfl⟩}}
 v6 f v w t
lemma kZ {c:Set B}(t:zD c)(e:∀b∈c,b∉C):zD (inr (φ:=φ) (hφ:=hφ) '' c):=by
 rw[isOpen_iff];constructor
 . have h:inl (φ:=φ) (hφ:=hφ) ⁻¹' (inr '' c)=∅:=by
    ext a;simp only[xB,xA,mem_empty_iff_false,iff_false];rintro⟨b,j,i⟩;obtain⟨k,_⟩:=(kT b a).mp i;exact e b j k
   rw[h];exact isOpen_empty
 {rwa[kV.preimage_image]}
def v5 {c:Set B}(M:zD c)(L:∀b∈c,b∉C):c≃ₜ(inr (φ:=φ) (hφ:=hφ) '' c):=
 let f:c->(inr (φ:=φ) (hφ:=hφ) '' c):=fun b=>⟨inr b.1,⟨b.1,b.2,rfl⟩⟩;have v:zh f:=(kX.comp J).subtype_mk _;have w:kt f:=by{refine⟨fun h1 h0 h=>j8 (kV (zA j9 h)),?_⟩;rintro⟨_,b,N,rfl⟩;exact⟨⟨b,N⟩,rfl⟩};have t:zG f:=by{intro W hW;obtain⟨S,k,rfl⟩:=qJ.mp hW;have R:zD (S ∩ c):=k.inter M;have e:=kZ (φ:=φ) (hφ:=hφ) R (fun b N=>L b N.2);rw[qJ];refine⟨inr '' (S ∩ c),e,?_⟩;ext ⟨_,b,hbV,rfl⟩;simp only[xB,xA,f];constructor;{rintro⟨O,⟨i,j⟩,D⟩;obtain rfl:=kV D;exact⟨⟨O,j⟩,i,rfl⟩};{rintro⟨⟨O,j⟩,i,D⟩;obtain rfl:=kV (zA j9 D);exact⟨O,⟨i,j⟩,rfl⟩}}
 v6 f v w t
lemma continuous_on_open_subset {Z:Type*} [zl Z] {U:Set (kH φ hφ)} (D:zD U) (f:U->Z) (t:zh (fun a:(inl (φ:=φ) (hφ:=hφ) ⁻¹' U)=>f ⟨inl a.1,a.2⟩)) (hfB:zh (fun b:(inr (φ:=φ) (hφ:=hφ) ⁻¹' U)=>f ⟨inr b.1,b.2⟩)) :
 zh f:=by
 rw[continuous_def];intro W v;rw[qJ];refine⟨j9 '' (f ⁻¹' W),?_,?_⟩
 . rw[isOpen_iff];constructor
   . have M:zD (inl (φ:=φ) (hφ:=hφ) ⁻¹' U):=(isOpen_iff.mp D).1;have e:=(v.preimage t);have h:=M.isOpenMap_subtype_val _ e
     convert h using 1
     ext a;simp only[xB,xA,Subtype.exists];constructor;{rintro⟨_,i,c,rfl⟩;exact⟨a,i,c,rfl⟩};{rintro⟨O,k,c,rfl⟩;exact⟨inl O,k,c,rfl⟩}
   . have L:zD (inr (φ:=φ) (hφ:=hφ) ⁻¹' U):=(isOpen_iff.mp D).2;have e:=(v.preimage hfB);have h:=L.isOpenMap_subtype_val _ e
     convert h using 1
     ext b;simp only[xB,xA,Subtype.exists];constructor;{rintro⟨_,i,c,rfl⟩;exact⟨b,i,c,rfl⟩};{rintro⟨N,j,c,rfl⟩;exact⟨inr N,j,c,rfl⟩}
 {ext ⟨w,hw⟩;simp}
end kH
def Qb (p:E×E):z4:=
 if p=(0,0) then 0 else ((max |p.1| |p.2|/‖(⟨p.1,p.2⟩:z4)‖:E):z4)*⟨p.1,p.2⟩
def Q7 (z:z4):E×E:=
 if z=0 then (0,0) else let r:=‖z‖/max |z.re| |z.im|;(r*z.re,r*z.im)
lemma wq {p:E×E}(b:p≠(0,0)):‖(⟨p.1,p.2⟩:z4)‖≠0:=by intro h;rw[norm_eq_zero] at h;exact b (jb (zA Complex.re h) (zA Complex.im h))
lemma Kg {z:z4}(b:z≠0):0 < max |z.re| |z.im|:=by by_contra h;push Not at h;have e:|z.re|<=0:=(qT _ _).trans h;have c:|z.im|<=0:=(qU _ _).trans h;exact b (jz (abs_nonpos_iff.mp e) (abs_nonpos_iff.mp c))
lemma Jw (p:E×E):‖Qb p‖=max |p.1| |p.2|:=by
 by_cases c:p=(0,0);{subst c;simp[Qb]}
 . simp only[Qb,c,↓reduceIte,qa,jr]
   have b:0<‖(⟨p.1,p.2⟩:z4)‖:=qq.mpr (by
    intro h;exact c (jb (zA Complex.re h) (zA Complex.im h)))
   have e:0<=max |p.1| |p.2|:=zK (qr p.1) (qT _ _);rw[jA (qB e b.le),div_mul_cancel₀ _ b.ne']
lemma KU (z:z4):max |(Q7 z).1| |(Q7 z).2|=‖z‖:=by by_cases c:z=0;{subst c;simp[Q7]};{simp only[Q7,c,↓reduceIte];have b:0 < max |z.re| |z.im|:=Kg c;have e:0<=‖z‖/max |z.re| |z.im|:=qB (qo z) b.le;rw[zI,zI,qE e,<-mul_max_of_nonneg _ _ e,div_mul_cancel₀ _ b.ne']}
lemma Vk (p:E×E):Q7 (Qb p)=p:=by
 by_cases i:p=(0,0);{subst i;simp[Qb,Q7]}
 . have e:=Jw p
   have c:0 < max |p.1| |p.2|:=by
    have:(⟨p.1,p.2⟩:z4)≠0:=by{intro h;exact i (jb (zA Complex.re h) (zA Complex.im h))}
    exact Kg this
   have t:Qb p≠0:=by{intro h;rw[h,norm_zero] at e;linarith}
   have j:0<‖(⟨p.1,p.2⟩:z4)‖:=qq.mpr (by
    intro h;exact i (jb (zA Complex.re h) (zA Complex.im h)))
   set s:=max |p.1| |p.2|/‖(⟨p.1,p.2⟩:z4)‖;have b:0<s:=div_pos c j;have v:(Qb p).re=s*p.1:=by{simp[Qb,i,s]};have w:(Qb p).im=s*p.2:=by{simp[Qb,i,s]};have k:max |s*p.1| |s*p.2|=s*max |p.1| |p.2|:=by{rw[zI,zI,qF b,<-mul_max_of_nonneg _ _ b.le]};simp only[Q7,t,↓reduceIte,e,v,w,k];apply jb <;> field_simp[b.ne',c.ne']
lemma Vi (z:z4):Qb (Q7 z)=z:=by
 by_cases j:z=0;{subst j;simp[Qb,Q7]}
 . have i:0 < max |z.re| |z.im|:=Kg j;have c:0<‖z‖:=qq.mpr j;have e:=KU z;have t:Q7 z≠(0,0):=by{intro h;rw[h] at e;simp at e;linarith}
   set r:=‖z‖/max |z.re| |z.im|
   have b:0<r:=div_pos c i;have k:(⟨(Q7 z).1,(Q7 z).2⟩:z4)=(r:z4)*z:=by{apply jz <;> simp[Q7,j,r]};have v:‖(⟨(Q7 z).1,(Q7 z).2⟩:z4)‖=r*‖z‖:=by{rw[k,qa,jr,jA b.le]};simp only[Qb,t,↓reduceIte,e,k];rw[qa,jr,jA b.le];have w:(‖z‖/(r*‖z‖):E)=r⁻¹:=by{field_simp[b.ne',c.ne']};rw[w,Complex.ofReal_inv,<-mul_assoc,qd (jw.mpr b.ne'),one_mul]
def Zy:(E×E)≃ₜz4 where
 toFun:=Qb
 invFun:=Q7
 left_inv:=Vk
 right_inv:=Vi
 continuous_toFun:=by
  rw[zf];intro p;by_cases M:p=(0,0);{subst M;rw[Metric.continuousAt_iff];intro k c;refine⟨k,c,fun q h=>?_⟩;have v:Qb (0,0)=0:=by{simp[Qb]};rw[v,q8,Jw];simpa[Prod.dist_eq,jE] using h}
  . have b:zD {q:E×E | q≠(0,0)}:=isOpen_ne
    have j:zh (fun q:E×E=>(⟨q.1,q.2⟩:z4)):=by
     have N:(fun q:E×E=>(⟨q.1,q.2⟩:z4))=jy.symm:=by
      funext ⟨x,y⟩;apply jz <;> simp
     rw[N];exact jy.symm.continuous
    have t:zi (fun q:E×E=>
     ((max |q.1| |q.2|/‖(⟨q.1,q.2⟩:z4)‖:E):z4)*⟨q.1,q.2⟩) {q:E×E | q≠(0,0)}:=by
     refine (ContinuousOn.comp jv.continuousOn ?_ (mapsTo_univ _ _)).mul j.continuousOn;exact ((za.comp z7).max (za.comp z6)).continuousOn.div (z8.comp j).continuousOn (fun q h=>wq h)
    have hc':zi Qb {q:E×E | q≠(0,0)}:=
     t.congr (fun q h=>by simp only[Qb,zY (show q≠(0,0) from h)])
    exact hc'.continuousAt (b.mem_nhds M)
 continuous_invFun:=by
  rw[zf];intro z;by_cases D:z=0;{subst D;rw[Metric.continuousAt_iff];intro k c;refine⟨k,c,fun w e=>?_⟩;have v:Q7 0=(0,0):=by{simp[Q7]};rw[v];have i:dist (Q7 w) (0,0)=max |(Q7 w).1| |(Q7 w).2|:=by{simp[Prod.dist_eq]};rw[i,KU];simpa[q8] using e}
  . have b:zD {w:z4 | w≠0}:=isOpen_ne;have L:zi (fun w:z4=>‖w‖/max |w.re| |w.im|) {w:z4 | w≠0}:=z8.continuousOn.div ((za.comp jt).max (za.comp ju)).continuousOn (fun w e=>(Kg e).ne');have t:zi (fun w:z4=>((‖w‖/max |w.re| |w.im|)*w.re,(‖w‖/max |w.re| |w.im|)*w.im)) {w:z4 | w≠0}:=(L.mul jt.continuousOn).prodMk (L.mul ju.continuousOn)
    have hc':zi Q7 {w:z4 | w≠0}:=
     t.congr (fun w e=>by simp only[Q7,zY (show w≠0 from e)])
    exact hc'.continuousAt (b.mem_nhds D)
abbrev ZB:Type:=AddCircle (64:E)
abbrev D2:Type:=ji (0:z4) 1
abbrev QZ:Type:=zj E (Fin 3)
abbrev D3:Type:=ji (0:QZ) 1
abbrev S2:Type:=jk (0:QZ) 1
def Vg:Set (E×E):={p | |p.1|<=1/4/\|p.2|<=1/4}
def gm:Set (E×E):={p | |p.1|<3/8/\|p.2|<3/8}
def Qz:Set (E×E):={p | |p.1|<1/4/\|p.2|<1/4}
def JM:Set (E×E):={p | max |p.1| |p.2|=1/4}
abbrev Q2:Type:=Vg
abbrev Q6:Type:=gm
lemma QN (p:E×E):p∈Vg↔‖Zy p‖<=1/4:=by change (|p.1|<=1/4/\|p.2|<=1/4)↔‖Qb p‖<=1/4;rw[Jw,max_le_iff]
lemma w9 (p:E×E):p∈gm↔‖Zy p‖<3/8:=by change (|p.1|<3/8/\|p.2|<3/8)↔‖Qb p‖<3/8;rw[Jw,max_lt_iff]
lemma Q9 (p:E×E):p∈Qz↔‖Zy p‖<1/4:=by change (|p.1|<1/4/\|p.2|<1/4)↔‖Qb p‖<1/4;rw[Jw,max_lt_iff]
lemma ZT (p:E×E):p∈JM↔‖Zy p‖=1/4:=by change max |p.1| |p.2|=1/4↔‖Qb p‖=1/4;rw[Jw]
lemma wg:Vg⊆gm:=fun _ ⟨h1,h2⟩=>⟨by linarith,by linarith⟩
def ZM (q:Q2):Q6:=⟨q.1,wg q.2⟩
lemma QV:zh ZM:=J.subtype_mk _
lemma gP:zF Vg:=by have b:Vg=Icc (-(1/4:E)) (1/4)×ˢIcc (-(1/4:E)) (1/4):=by{ext ⟨x,y⟩;simp only[Vg,xC,mem_prod,mem_Icc,zH]};rw[b];exact isCompact_Icc.prod isCompact_Icc
instance:zo Q2:=qY.mp gP
def Qa:ZB≃ₜCircle:=
 AddCircle.homeomorphCircle (show (64:E)≠0 by norm_num)
def ZC (z:z4):Circle:=
 if hz:z≠0 then
  ⟨(‖z‖:z4)⁻¹*z,by
   change (‖z‖:z4)⁻¹*z∈jk (0:z4) 1;rw[zu,qa,norm_inv,jr,jA (qo z)]
   exact qd (qp.mpr hz)⟩
 else 1
lemma Q1 {z:z4}(b:z≠0):(ZC z).1=(‖z‖:z4)⁻¹*z:=by simp[ZC,b]
lemma Q8 {z:z4}(b:‖z‖=1):(ZC z).1=z:=by have c:z≠0:=by{intro h;rw[h,norm_zero] at b;norm_num at b};rw[Q1 c,b];simp
lemma yn:zi ZC {z:z4 | z≠0}:=by
 have b:zi (fun z:z4=>(ZC z).1) {z:z4 | z≠0}:=by
  have e:zi (fun z:z4=>(‖z‖:z4)⁻¹*z) {z:z4 | z≠0}:=
   (ContinuousOn.inv₀ (jv.comp z8).continuousOn (fun z c=>jw.mpr (qp.mpr c))).mul continuousOn_id
  exact e.congr fun z c=>Q1 c
 rw[ze] at b ⊢;exact b.subtype_mk _
lemma ZY {X:Type*}[zl X]{f:X->z4}{s:Set X}(e:zi f s)(b:∀x∈s,0<‖f x‖):zi (fun x=>ZC (f x)) s:=
 yn.comp e (fun x c=>qq.mp (b x c))
def Yd:S2:=
 ⟨jR 2 ![1,0,0],by
  rw[zu,jL]
  simp[xq]⟩
def ZP (v:QZ):S2:=
 if hv:v≠0 then
  ⟨‖v‖⁻¹•v,by
   rw[zu,q9,jA (inv_nonneg.mpr (qo v))]
   exact qd (qp.mpr hv)⟩
 else Yd
lemma QP {v:QZ}(b:v≠0):(ZP v).1=‖v‖⁻¹•v:=by simp[ZP,b]
lemma ZW {r:E}(b:0<r)(u:S2):ZP (r•u.1)=u:=by have c:‖u.1‖=1:=zu.mp u.2;have e:r•u.1≠0:=by{intro h;have:=zA norm h;rw[q9,norm_zero,jA b.le,c,mul_one] at this;linarith};apply j8;rw[QP e,q9,jA b.le,c,mul_one,smul_smul,qd b.ne',qb]
lemma wZ:zi ZP {v:QZ | v≠0}:=by have b:zi (fun v:QZ=>(ZP v).1) {v:QZ | v≠0}:=by{have e:zi (fun v:QZ=>‖v‖⁻¹•v) {v:QZ | v≠0}:=(ContinuousOn.inv₀ z8.continuousOn (fun v c=>qp.mpr c)).smul continuousOn_id;exact e.congr fun v c=>QP c};rw[ze] at b ⊢;exact b.subtype_mk _
lemma Qk {X:Type*}[zl X]{f:X->QZ}{s:Set X}(e:zi f s)(b:∀x∈s,0<‖f x‖):zi (fun x=>ZP (f x)) s:=
 wZ.comp e (fun x c=>qq.mp (b x c))
def JW (b:Circle):zn Circle E:=
 let h:‖-b.1‖=1:=by{simp[jN]};let j:=stereographic h
 have c:kB E (E ∙ (-b.1))ᗮ=1:=by
  have v:=Submodule.finrank_add_finrank_orthogonal (E ∙ (-b.1))
  have t:kB E (E ∙ (-b.1))=1:=
   finrank_span_singleton (by intro e;rw[e,norm_zero] at h;norm_num at h)
  have k:kB E z4=2:=Complex.finrank_real_complex;omega
 let i:(E ∙ (-b.1))ᗮ≃ₜE:=
  (ContinuousLinearEquiv.ofFinrankEq (by rw[c,Module.finrank_self])).toHomeomorph
 j.transHomeomorph i
lemma Jl (b:Circle):b∈(JW b).source:=by
 simp only[JW,kD,stereographic_source];intro h;have e:b.1=-b.1:=zA j9 h
 have c:b.1=0:=by
  have:(2:z4)*b.1=0:=by
   rw[two_mul];conv_lhs=>arg 1;rw[e]
   exact neg_add_cancel _
  exact (mul_eq_zero.mp this).resolve_left (by norm_num)
 exact jO b c
lemma Qp (b:Circle):(JW b).target=xw:=by simp[JW,stereographic_target]
def Kv (t:ZB):zn ZB E:=
 Qa.toOpenPartialHomeomorph.trans (JW (Qa t))
lemma KT (t:ZB):t∈(Kv t).source:=by simp[Kv,Jl]
lemma JJ (t:ZB):(Kv t).target=xw:=by simp[Kv,Qp]
def VR (u:S2):zn S2 (E×E):=
 let h:‖-u.1‖=1:=by{simp[zu.mp u.2]};let i:=stereographic h
 have b:kB E (E ∙ (-u.1))ᗮ=2:=by
  have t:=Submodule.finrank_add_finrank_orthogonal (E ∙ (-u.1))
  have k:kB E (E ∙ (-u.1))=1:=
   finrank_span_singleton (by intro c;rw[c,norm_zero] at h;norm_num at h)
  have j:kB E QZ=3:=by{simp};omega
 let e:(E ∙ (-u.1))ᗮ≃ₜ(E×E):=
  (ContinuousLinearEquiv.ofFinrankEq (by rw[b];simp)).toHomeomorph
 i.transHomeomorph e
lemma Vz (u:S2):u∈(VR u).source:=by
 simp only[VR,kD,stereographic_source,mem_compl_iff,xE];intro h;have e:u.1=-u.1:=zA j9 h
 have c:u.1=0:=by
  have i:(2:E)•u.1=0:=by
   rw[two_smul];conv_lhs=>arg 1;rw[e]
   exact neg_add_cancel u.1
  exact (smul_eq_zero.mp i).resolve_left (by norm_num)
 have b:‖u.1‖=1:=zu.mp u.2;rw[c,norm_zero] at b;norm_num at b
lemma Xj (u:S2):(VR u).target=xw:=by simp[VR,stereographic_target]
def Wq:E×E×E×E≃ₜzj E (Fin 4):=
 let f:(E×E×E×E) ≃ₗ[E] (Fin 4->E):=
  {toFun:=fun p=>![p.1,p.2.1,p.2.2.1,p.2.2.2],invFun:=fun v=>(v 0,v 1,v 2,v 3),left_inv:=fun⟨_,_,_,_⟩=>rfl
   right_inv:=fun v=>by funext i;fin_cases i <;> rfl
   map_add':=fun _ _=>by funext i;fin_cases i <;> rfl
   map_smul':=fun _ _=>by funext i;fin_cases i <;> rfl}
 (f.toContinuousLinearEquiv.toHomeomorph).trans (jK (Fin 4) E).symm.toHomeomorph
def KN:{x:E // 0<=x}×E×E×E≃ₜzk 4 where
 toFun p:=⟨Wq (p.1.1,p.2.1,p.2.2.1,p.2.2.2),p.1.2⟩
 invFun q:=(⟨q.1.ofLp 0,q.2⟩,q.1.ofLp 1,q.1.ofLp 2,q.1.ofLp 3)
 left_inv:=fun⟨⟨_,_⟩,_,_,_⟩=>rfl
 right_inv q:=by{apply j8;apply PiLp.ext;intro i;fin_cases i <;> rfl}
 continuous_toFun:=
  (Wq.continuous.comp ((kE z7).prodMk z6)).subtype_mk _
 continuous_invFun:=by{have h:zh (fun q:zk 4=>q.1.ofLp 0):=(continuous_apply 0).comp ((jK (Fin 4) E).continuous.comp J);have e:zh (fun q:zk 4=>q.1.ofLp 1):=(continuous_apply 1).comp ((jK (Fin 4) E).continuous.comp J);have c:zh (fun q:zk 4=>q.1.ofLp 2):=(continuous_apply 2).comp ((jK (Fin 4) E).continuous.comp J);have b:zh (fun q:zk 4=>q.1.ofLp 3):=(continuous_apply 3).comp ((jK (Fin 4) E).continuous.comp J);exact (h.subtype_mk _).prodMk (e.prodMk (c.prodMk b))}
namespace kI
def Vh:Set (D2×Q2):={p | ‖p.1.1‖=1}
def Q4 (u:S2):D3:=
 ⟨u.1,by simp[jf,q8,zu.mp u.2]⟩
def ZR (o:Circle×Q6->ZB×S2)(p:Vh):ZB×D3:=
 let y:=o (ZC p.1.1.1,ZM p.1.2)
 (y.1,Q4 y.2)
lemma ZA {o:Circle×Q6->ZB×S2}(vO:xr o):xr (ZR o):=by rintro⟨⟨c,i⟩,t⟩ ⟨⟨b,e⟩,k⟩ h;have L:(o (ZC c.1,ZM i)).1=(o (ZC b.1,ZM e)).1:=zA (fun p:ZB×D3=>p.1) h;have D:(o (ZC c.1,ZM i)).2=(o (ZC b.1,ZM e)).2:=j8 (zA (fun p:ZB×D3=>p.2.1) h);have j:=vO (jb L D);have v:c=b:=by{apply j8;rw[<-Q8 t,<-Q8 k];exact zA (fun x=>x.1.1) j};have w:i=e:=j8 (zA (fun x=>x.2.1) j);exact j8 (jb v w)
abbrev kJ (o:Circle×Q6->ZB×S2)(vO:xr o):Type:=
 kH (ZR o) (ZA vO)
lemma kJ.vA {o:Circle×Q6->ZB×S2}{vO:xr o}(z:D2)(q:Q2)(b:‖z.1‖=1):kH.inr (φ:=ZR o) (hφ:=ZA vO) (z,q)=
 kH.inl ((o (ZC z.1,ZM q)).1,Q4 (o (ZC z.1,ZM q)).2):=
 kH.v9 ⟨(z,q),b⟩
def Qn (o:Circle×Q6->ZB×S2)(vO:xr o)(w:kJ o vO):Prop:=
 (∃(t:ZB) (u:S2),w=kH.inl (t,Q4 u)/\(t,u)∉o '' (univ×ˢ{q:Q6 | q.1∈Qz}))\/
 (∃(z:D2) (q:Q2),w=kH.inr (z,q)/\q.1∈JM)
def VX {X Y:Type*}[zl X][zl Y](e:X≃ₜY)(S:Set X):S≃ₜ(e '' S) where
 toFun x:=⟨e x.1,⟨x.1,x.2,rfl⟩⟩
 invFun y:=⟨e.symm y.1,by rcases y.2 with⟨x,c,b⟩;rw[<-b,e.symm_apply_apply];exact c⟩
 left_inv x:=j8 (e.symm_apply_apply x.1)
 right_inv y:=j8 (e.apply_symm_apply y.1)
 continuous_toFun:=(e.continuous.comp J).subtype_mk _
 continuous_invFun:=(e.symm.continuous.comp J).subtype_mk _
lemma XO {X:Type*}[zl X]{P:X->Prop}{w:X}{U:Set X}{b:Set ({x:E // 0<=x}×E×E×E)}(t:zD U)(h:zD b)(k:w∈U)(e:U≃ₜb)(c:∀u:U,(e u).1.1.1=0↔P u.1):∃(i:Set X) (j:Set (zk 4)) (_:zD i) (_:zD j) (D:w∈i) (v:i≃ₜj),∀u:i,(v u).1.1.ofLp 0=0↔P u.1:=
 ⟨U,KN '' b,t,KN.isOpenMap _ h,k,
  e.trans (VX KN b),fun u=>by
  change (KN (e u).1).1.ofLp 0=0↔P u.1
  exact c u⟩
def JI (o:Circle×Q6->ZB×S2)(vO:xr o)(b:Set Circle)(c:Set Q6):Set (kJ o vO):=(kH.inl '' {p:ZB×D3 | 1/2<‖p.2.1‖/\(p.1,ZP p.2.1)∈o '' (b×ˢc)}) ∪ (kH.inr '' {p:D2×Q2 | 1/2<‖p.1.1‖/\ZC p.1.1∈b/\ZM p.2∈c})
def Qi (b:Set Circle)(c:Set Q6):Set (E×Circle×Q6):=
 {p | -(1/2:E)<p.1/\p.1<1/2/\p.2.1∈b/\p.2.2∈c/\(0<p.1->p.2.2.1∈Vg)}
lemma Kh {o:Circle×Q6->ZB×S2}{vO:xr o}(D:zG o){b:Set Circle}{c:Set Q6}(R:zD b)(h0:zD c):zD (JI o vO b c):=by
 rw[kH.isOpen_iff];have L:zD (o '' (b×ˢc)):=D _ (R.prod h0);constructor
 . have W:kH.inl (φ:=ZR o) (hφ:=ZA vO) ⁻¹'
    JI o vO b c=
    {p:ZB×D3 | 1/2<‖p.2.1‖/\(p.1,ZP p.2.1)∈o '' (b×ˢc)}:=by
    ext ⟨t,v⟩;simp only[xB,JI,xF,xA,xC];constructor;{rintro (⟨p,N,M⟩ | ⟨⟨z,q⟩,⟨hz,hd,hq⟩,h9⟩);{obtain rfl:=kH.kU M;exact N};{obtain⟨h6,i⟩:=(kH.kT (z,q) (t,v)).mp h9;have ht:(o (ZC z.1,ZM q)).1=t:=zA jc i;have hv:Q4 (o (ZC z.1,ZM q)).2=v:=zA jd i;have hb:‖v.1‖=1:=by{rw[<-hv];exact zu.mp (o _).2.2};have e:ZP v.1=(o (ZC z.1,ZM q)).2:=by{have:=ZW qM (o (ZC z.1,ZM q)).2;rw[qb] at this;rw[<-hv];exact this};refine⟨by linarith,?_⟩;rw[<-ht,e];exact⟨(ZC z.1,ZM q),⟨hd,hq⟩,rfl⟩}};{intro h;exact xO ⟨(t,v),h,rfl⟩}
   rw[W];have j:zD {p:ZB×D3 | (1/2:E)<‖p.2.1‖}:=zB Q (z8.comp (kE z6))
   have k:zi (fun p:ZB×D3=>(p.1,ZP p.2.1))
    {p:ZB×D3 | (1/2:E)<‖p.2.1‖}:=
    z7.continuousOn.prodMk
     (Qk (kE z6).continuousOn
      (fun p N=>zO (by norm_num) N))
   exact k.isOpen_inter_preimage j L
 . have W:kH.inr (φ:=ZR o) (hφ:=ZA vO) ⁻¹'
    JI o vO b c=
    {p:D2×Q2 | 1/2<‖p.1.1‖/\ZC p.1.1∈b/\ZM p.2∈c}:=by
    ext ⟨z,q⟩;simp only[xB,JI,xF,xA,xC];constructor;{rintro (⟨⟨t,v⟩,⟨hv,h7⟩,ha⟩ | ⟨p,N,M⟩);{obtain⟨h6,i⟩:=(kH.kT (z,q) (t,v)).mp ha.symm;change ‖z.1‖=1 at h6;have ht:(o (ZC z.1,ZM q)).1=t:=zA jc i;have h4:Q4 (o (ZC z.1,ZM q)).2=v:=zA jd i;have e:ZP v.1=(o (ZC z.1,ZM q)).2:=by{have:=ZW qM (o (ZC z.1,ZM q)).2;rw[qb] at this;rw[<-h4];exact this};rw[<-ht,e] at h7;rcases h7 with⟨⟨hc,q'⟩,⟨h8,he⟩,h3⟩;have O:=vO h3;have S:ZC z.1=hc:=(zA jc O).symm;have h5:ZM q=q':=(zA jd O).symm;exact⟨by linarith,S ▸ h8,h5 ▸ he⟩};{obtain rfl:=kH.kV M;exact N}};{intro h;exact xP ⟨(z,q),h,rfl⟩}
   rw[W];have j:zD {p:D2×Q2 | (1/2:E)<‖p.1.1‖}:=zB Q (z8.comp (kE z7))
   have w:zi (fun p:D2×Q2=>ZC p.1.1) {p:D2×Q2 | (1/2:E)<‖p.1.1‖}:=ZY (kE z7).continuousOn
    (fun p N=>zO (by norm_num) N)
   have h1:=w.isOpen_inter_preimage j R;have h2:zD {p:D2×Q2 | ZM p.2∈c}:=h0.preimage (QV.comp z6)
   convert h1.inter h2 using 1
   ext ⟨z,q⟩;simp[and_assoc]
def Jd (z:z4):D2:=
 ⟨((max 1 ‖z‖:E):z4)⁻¹*z,by
  rw[jf,q8,qa,norm_inv,jr,jA (zK zP (qT _ _))];have b:0 < max (1:E) ‖z‖:=zM qM (qT _ _)
  rw[inv_mul_le_iff₀ b,mul_one];exact qU _ _⟩
lemma Jt:zh Jd:=by refine j4 ?_ _;refine (Continuous.inv₀ (jv.comp (Q.max z8)) (fun z=>jw.mpr (ne_of_gt (zM qM (qT _ _))))).mul z9
lemma Q0 {z:z4}(b:‖z‖<=1):(Jd z).1=z:=by change ((max 1 ‖z‖:E):z4)⁻¹*z=z;rw[zU b];simp
def JV (v:QZ):D3:=
 ⟨(max (1:E) ‖v‖)⁻¹•v,by
  rw[jf,q8,q9,jA (inv_nonneg.mpr (zK qM.le (qT _ _)))];have b:0 < max (1:E) ‖v‖:=zM qM (qT _ _)
  rw[inv_mul_le_iff₀ b,mul_one];exact qU _ _⟩
lemma Xq:zh JV:=by refine j4 ?_ _;refine (Continuous.inv₀ (Q.max z8) (fun v=>ne_of_gt (zM qM (qT _ _)))).smul z9
lemma QS {v:QZ}(b:‖v‖<=1):(JV v).1=v:=by change (max (1:E) ‖v‖)⁻¹•v=v;rw[zU b];simp
def J3 (p:E×E):Q2:=
 ⟨(max (-(1/4:E)) (min (1/4) p.1),max (-(1/4:E)) (min (1/4) p.2)),by
  refine⟨zH.mpr ⟨qT _ _,max_le (by norm_num) (zV _ _)⟩,
   zH.mpr ⟨qT _ _,max_le (by norm_num) (zV _ _)⟩⟩⟩
lemma Xp:zh J3:=
 ((Q.max (Q.min z7)).prodMk (Q.max (Q.min z6))).subtype_mk _
lemma J6 {p:E×E}(b:p∈Vg):(J3 p).1=p:=by have e:=zH.mp b.1;have c:=zH.mp b.2;apply jb <;> dsimp[J3];{rw[zR e.2,zS e.1]};{rw[zR c.2,zS c.1]}
def Wl {o:Circle×Q6->ZB×S2}(c:zh o)(vO:xr o)(b:zG o):(Circle×Q6)≃ₜxz o:=
 let f:Circle×Q6->xz o:=fun p=>⟨o p,⟨p,rfl⟩⟩;have i:zh f:=c.subtype_mk _;have k:kt f:=⟨fun _ _ h=>vO (zA j9 h),fun⟨_,p,hp⟩=>⟨p,j8 hp⟩⟩;have e:zG f:=by{intro W w;rw[qJ];refine⟨o '' W,b W w,?_⟩;ext ⟨_,p,rfl⟩;simp only[xB,xA,f];constructor;{rintro⟨v,j,t⟩;obtain rfl:=vO t;exact⟨v,j,rfl⟩};{rintro⟨v,j,t⟩;obtain rfl:=vO (zA j9 t);exact⟨v,j,rfl⟩}}
 kH.v6 f i k e
def Js {o:Circle×Q6->ZB×S2}(hj:zh o)(vO:xr o)(hi:zG o){c:Set Circle}{e:Set Q6}(hW:zD c)(l6:zD e):JI o vO c e≃ₜQi c e:=by
 classical
 have hV:=Kh (o:=o) (vO:=vO) hi hW l6;let L:=Wl hj vO hi
 let j:Qi c e->kJ o vO:=fun p=>
  if p.1.1<=0 then
   let y:=o (p.1.2.1,p.1.2.2)
   kH.inl (y.1,JV ((p.1.1+1)•y.2.1))
  else kH.inr (Jd (((1-p.1.1:E):z4)*p.1.2.1.1),J3 p.1.2.2.1)
 have k:∀p:Qi c e,p.1.1<=0->
  j p=kH.inl ((o (p.1.2.1,p.1.2.2)).1,JV ((p.1.1+1)•(o (p.1.2.1,p.1.2.2)).2.1)):=by
  intro p hp;simp[j,hp]
 have D:∀p:Qi c e,0<=p.1.1->p.1.2.2.1∈Vg->
  j p=kH.inr (Jd (((1-p.1.1:E):z4)*p.1.2.1.1),J3 p.1.2.2.1):=by
  intro p hp hq;by_cases h4:p.1.1<=0
  . have lb:p.1.1=0:=zJ h4 hp;simp only[j,lb,le_refl,↓reduceIte,qg,qb,qe,Complex.ofReal_one,one_mul];have hS:ZM (J3 p.1.2.2.1)=p.1.2.2:=j8 (J6 hq)
    have lc:=kJ.vA (o:=o) (vO:=vO)
     (Jd p.1.2.1.1) (J3 p.1.2.2.1) (by rw[Q0 (qv (jN _))];exact jN _)
    rw[lc,Q0 (qv (jN _)),hS];have hu:ZC p.1.2.1.1=p.1.2.1:=j8 (Q8 (jN _));rw[hu];congr 1;apply jb;rfl;apply j8;exact QS (qv (zu.mp (o _).2.2))
  {simp[j,h4]}
 have h8:∀p:Qi c e,j p∈JI o vO c e:=by{intro p;by_cases h4:p.1.1<=0;{rw[k p h4];have i:‖(p.1.1+1)•(o (p.1.2.1,p.1.2.2)).2.1‖=p.1.1+1:=by{rw[q9,jA (by linarith[p.2.1]),zu.mp (o _).2.2,mul_one]};refine xO ⟨_,⟨?_,?_⟩,rfl⟩;{rw[QS (by linarith),i];linarith[p.2.1]};{rw[QS (by linarith),ZW (by linarith[p.2.1])];exact⟨(p.1.2.1,p.1.2.2),⟨p.2.2.2.1,p.2.2.2.2.1⟩,rfl⟩}};{have h7:0<p.1.1:=qu h4;have hq:p.1.2.2.1∈Vg:=p.2.2.2.2.2 h7;rw[D p h7.le hq];have S:0<1-p.1.1:=by{linarith[p.2.2.1]};have i:‖((1-p.1.1:E):z4)*p.1.2.1.1‖=1-p.1.1:=by{rw[qa,jr,jA S.le,jN,mul_one]};refine xP ⟨_,⟨?_,?_,?_⟩,rfl⟩;{rw[Q0 (by linarith),i];linarith[p.2.2.1]};{rw[Q0 (by linarith)];have hd:p.1.2.1.1≠0:=jO p.1.2.1;have hu:ZC (((1-p.1.1:E):z4)*p.1.2.1.1)=p.1.2.1:=by{apply j8;rw[Q1 (qS (jw.mpr S.ne') hd),i,<-mul_assoc,qd (jw.mpr S.ne'),one_mul]};rw[hu];exact p.2.2.2.1};{have hS:ZM (J3 p.1.2.2.1)=p.1.2.2:=j8 (J6 hq);rw[hS];exact p.2.2.2.2.1}}};let inv:Qi c e->JI o vO c e:=fun p=>⟨j p,h8 p⟩
 have hD:zh inv:=by
  refine j4 ?_ _;rw[<-qL];let hJ:Set (Qi c e):={p | p.1.1<=0};let hI:Set (Qi c e):={p | 0<=p.1.1/\p.1.2.2.1∈Vg};have hY:zE hJ:=zz (kG J) Q
  have hX:zE hI:=(zz Q (kG J)).inter
   ((zz (za.comp (kG (J.comp (kF (kF J))))) Q).inter (zz (za.comp (kF (J.comp (kF (kF J))))) Q))
  have hO:hJ ∪ hI=xw:=by{ext p;simp only[hJ,hI,xF,xC,xx,iff_true];by_cases h:p.1.1<=0;{exact xO h};{exact xP ⟨le_of_not_ge h,p.2.2.2.2.2 (qu h)⟩}};rw[<-hO];refine kA ?_ ?_ hY hX
  . have hP:zh (fun p:Qi c e=>o (p.1.2.1,p.1.2.2)):=hj.comp (kF J)
    have hL:zh (fun p:Qi c e=>kH.inl (φ:=ZR o) (hφ:=ZA vO) ((o (p.1.2.1,p.1.2.2)).1,JV ((p.1.1+1)•(o (p.1.2.1,p.1.2.2)).2.1))):=
     kH.kW.comp ((kG hP).prodMk (Xq.comp (((kG J).add Q).smul (kE (kF hP)))))
    exact hL.continuousOn.congr (fun p hp=>k p hp)
  . have h1:zh (fun p:Qi c e=>Jd (((1-p.1.1:E):z4)*p.1.2.1.1)):=
     Jt.comp ((jv.comp (Q.sub (kG J))).mul (kE (kG (kF J))))
    have h2:zh (fun p:Qi c e=>J3 p.1.2.2.1):=Xp.comp (kE (kF (kF J)));have hR:zh (fun p:Qi c e=>kH.inr (φ:=ZR o) (hφ:=ZA vO) (Jd (((1-p.1.1:E):z4)*p.1.2.1.1),J3 p.1.2.2.1)):=kH.kX.comp (h1.prodMk h2);exact hR.continuousOn.congr (fun p hp=>D p hp.1 hp.2)
 let M:Set (ZB×D3):=kH.inl (φ:=ZR o) (hφ:=ZA vO) ⁻¹' JI o vO c e;let N:Set (D2×Q2):=kH.inr (φ:=ZR o) (hφ:=ZA vO) ⁻¹' JI o vO c e;have he:∀a:M,1/2<‖a.1.2.1‖/\(a.1.1,ZP a.1.2.1)∈o '' (c×ˢe):=by{rintro⟨⟨t,v⟩,ha⟩;rcases ha with⟨p,hp,hH⟩ | ⟨⟨z,q⟩,⟨hz,l8,hq⟩,l3⟩;{obtain rfl:=kH.kU hH;exact hp};{obtain⟨hK,h3⟩:=(kH.kT (z,q) (t,v)).mp l3;have ht:(o (ZC z.1,ZM q)).1=t:=zA jc h3;have hv:Q4 (o (ZC z.1,ZM q)).2=v:=zA jd h3;have hN:‖v.1‖=1:=by{rw[<-hv];exact zu.mp (o _).2.2};have W:ZP v.1=(o (ZC z.1,ZM q)).2:=by{have:=ZW qM (o (ZC z.1,ZM q)).2;rw[qb] at this;rw[<-hv];exact this};refine⟨by dsimp only;linarith,?_⟩;change (t,ZP v.1)∈_;rw[<-ht,W];exact⟨(ZC z.1,ZM q),⟨l8,hq⟩,rfl⟩}}
 have ho:∀b:N,1/2<‖b.1.1.1‖/\ZC b.1.1.1∈c/\ZM b.1.2∈e:=by
  rintro⟨⟨z,q⟩,hb⟩;rcases hb with⟨⟨t,v⟩,⟨hv,l1⟩,l5⟩ | ⟨p,hp,hH⟩
  . obtain⟨hK,h3⟩:=(kH.kT (z,q) (t,v)).mp l5.symm;change ‖z.1‖=1 at hK;have ht:(o (ZC z.1,ZM q)).1=t:=zA jc h3;have hU:Q4 (o (ZC z.1,ZM q)).2=v:=zA jd h3;have W:ZP v.1=(o (ZC z.1,ZM q)).2:=by{have:=ZW qM (o (ZC z.1,ZM q)).2;rw[qb] at this;rw[<-hU];exact this};rw[<-ht,W] at l1;rcases l1 with⟨⟨l7,q'⟩,⟨l2,la⟩,hT⟩;have hM:=vO hT;have h1:ZC z.1=l7:=(zA jc hM).symm;have h2:ZM q=q':=(zA jd hM).symm
    exact⟨by dsimp only;linarith,by change ZC z.1∈c;rw[h1];exact l2,
     by change ZM q∈e;rw[h2];exact la⟩
  {obtain rfl:=kH.kV hH;exact hp}
 let R:M->Qi c e:=fun a=>
  let ha:=he a;let pr:=L.symm ⟨(a.1.1,ZP a.1.2.1),by rcases ha.2 with⟨x,_,hx⟩;exact⟨x,hx⟩⟩
  ⟨(‖a.1.2.1‖-1,pr.1,pr.2),by
   have h0:‖a.1.2.1‖<=1:=zv.mp a.1.2.2;have hl:pr∈c×ˢe:=by{rcases ha.2 with⟨x,hx,l4⟩;have lg:pr=x:=by{apply L.injective;rw[L.apply_symm_apply];exact j8 l4.symm};rw[lg];exact hx}
   exact⟨by linarith[ha.1],by linarith,hl.1,hl.2,fun h7=>by linarith⟩⟩
 let O:N->Qi c e:=fun b=>
  let hb:=ho b
  ⟨(1-‖b.1.1.1‖,ZC b.1.1.1,ZM b.1.2),by
   have h0:‖b.1.1.1‖<=1:=zv.mp b.1.1.2
   exact⟨by linarith,by linarith[hb.1],hb.2.1,hb.2.2,fun _=>b.1.2.2⟩⟩
 have hk:∀(a:M) (b:N),kH.inl (φ:=ZR o) (hφ:=ZA vO) a.1=
  kH.inr (φ:=ZR o) (hφ:=ZA vO) b.1->R a=O b:=by
  intro a b lf;obtain⟨hK,h3⟩:=(kH.kT b.1 a.1).mp lf.symm;change ‖b.1.1.1‖=1 at hK;have ht:(o (ZC b.1.1.1,ZM b.1.2)).1=a.1.1:=zA jc h3;have hv:Q4 (o (ZC b.1.1.1,ZM b.1.2)).2=a.1.2:=zA jd h3;have hN:‖a.1.2.1‖=1:=by{rw[<-hv];exact zu.mp (o _).2.2};have W:ZP a.1.2.1=(o (ZC b.1.1.1,ZM b.1.2)).2:=by{have:=ZW qM (o (ZC b.1.1.1,ZM b.1.2)).2;rw[qb] at this;rw[<-hv];exact this}
  have hm:L.symm ⟨(a.1.1,ZP a.1.2.1),by rcases (he a).2 with⟨x,_,hx⟩;exact⟨x,hx⟩⟩=
   (ZC b.1.1.1,ZM b.1.2):=by
   apply L.injective;rw[L.apply_symm_apply];apply j8;exact jb ht.symm W
  apply j8;apply jb;{dsimp[R,O];linarith};{dsimp[R,O];rw[hm]}
 let hh:JI o vO c e->Qi c e:=fun w=>
  if hA:∃a:ZB×D3,kH.inl (φ:=ZR o) (hφ:=ZA vO) a=w.1 then
   R ⟨hA.choose,by simp only[M,xB];rw[hA.choose_spec];exact w.2⟩
  else
   have hB:∃b:D2×Q2,kH.inr (φ:=ZR o) (hφ:=ZA vO) b=w.1:=by
    obtain⟨x,hx⟩:=jU w.1
    cases x with
    | inl a=>exact qN ⟨a,hx⟩ hA
    | inr b=>exact⟨b,hx⟩
   O ⟨hB.choose,by simp only[N,xB];rw[hB.choose_spec];exact w.2⟩
 have hc:∀a:M,hh ⟨kH.inl a.1,a.2⟩=R a:=by{intro a;have hA:∃a':ZB×D3,kH.inl (φ:=ZR o) (hφ:=ZA vO) a'=kH.inl a.1:=⟨a.1,rfl⟩;simp only[hh,hA,↓reduceDIte];have hQ:hA.choose=a.1:=kH.kU hA.choose_spec;congr 1;exact j8 hQ};have h9:∀b:N,hh ⟨kH.inr b.1,b.2⟩=O b:=by{intro b;by_cases hA:∃a:ZB×D3,kH.inl (φ:=ZR o) (hφ:=ZA vO) a=kH.inr b.1;{simp only[hh,hA,↓reduceDIte];exact hk ⟨hA.choose,by simp only[M,xB];rw[hA.choose_spec];exact b.2⟩ b hA.choose_spec};{simp only[hh,hA,↓reduceDIte];have hB:∃b':D2×Q2,kH.inr (φ:=ZR o) (hφ:=ZA vO) b'=kH.inr b.1:=⟨b.1,rfl⟩;have hQ:hB.choose=b.1:=kH.kV hB.choose_spec;congr 1;exact j8 hQ}}
 have hs:zh R:=by
  refine j4 ?_ _;have i:zh (fun a:M=>‖a.1.2.1‖-1):=(z8.comp (kE (kF J))).sub Q
  have hg:zh (fun a:M=>ZP a.1.2.1):=
   qL.mp (Qk (kE (kF J)).continuousOn
    (fun a _=>zO (by norm_num) (he a).1))
  have hm:zh (fun a:M=>
   L.symm ⟨(a.1.1,ZP a.1.2.1),by rcases (he a).2 with⟨x,_,hx⟩;exact⟨x,hx⟩⟩):=
   L.symm.continuous.comp (((kG J).prodMk hg).subtype_mk _)
  exact i.prodMk ((kG hm).prodMk (kF hm))
 have hr:zh O:=by
  refine j4 ?_ _;have i:zh (fun b:N=>1-‖b.1.1.1‖):=Q.sub (z8.comp (kE (kG J)))
  have hg:zh (fun b:N=>ZC b.1.1.1):=
   qL.mp (ZY (kE (kG J)).continuousOn
    (fun b _=>zO (by norm_num) (ho b).1))
  exact i.prodMk (hg.prodMk (QV.comp (kF J)))
 have hE:zh hh:=kH.continuous_on_open_subset hV hh (hs.congr (fun a=>(hc a).symm)) (hr.congr (fun b=>(h9 b).symm))
 refine
  {toFun:=hh,invFun:=inv,continuous_toFun:=hE,continuous_invFun:=hD
   left_inv:=fun w=>by
    obtain⟨x,hx⟩:=jU w.1
    cases x with
    | inl a=>have l0:kH.inl (φ:=ZR o) (hφ:=ZA vO) a=w.1:=hx;have h6:a∈M:=by{simp only[M,xB];rw[l0];exact w.2};have hw:w=⟨kH.inl a,h6⟩:=j8 l0.symm;rw[hw,hc ⟨a,h6⟩];apply j8;have ha:=he ⟨a,h6⟩;have h0:‖a.2.1‖<=1:=zv.mp a.2.2;have h4:(R ⟨a,h6⟩).1.1<=0:=by{dsimp[R];linarith};change j (R ⟨a,h6⟩)=kH.inl a;rw[k _ h4];dsimp[R];have hn:o (L.symm ⟨(a.1,ZP a.2.1),by rcases ha.2 with⟨x,_,l9⟩;exact⟨x,l9⟩⟩)=(a.1,ZP a.2.1):=zA j9 (L.apply_symm_apply _);have h1:(o _).1=a.1:=zA jc hn;have h2:(o _).2=ZP a.2.1:=zA jd hn;congr 1;apply jb;{exact h1};{apply j8;rw[h2,sub_add_cancel];have hd:a.2.1≠0:=qq.mp (zO (by norm_num) ha.1);have hG:‖a.2.1‖•(ZP a.2.1).1=a.2.1:=by{rw[QP hd,smul_smul,qc (qp.mpr hd),qb]};rw[hG];exact QS h0}
    | inr b=>have hZ:kH.inr (φ:=ZR o) (hφ:=ZA vO) b=w.1:=hx;have h5:b∈N:=by{simp only[N,xB];rw[hZ];exact w.2};have hw:w=⟨kH.inr b,h5⟩:=j8 hZ.symm;rw[hw,h9 ⟨b,h5⟩];apply j8;have hb:=ho ⟨b,h5⟩;have h0:‖b.1.1‖<=1:=zv.mp b.1.2;have ld:0<=(O ⟨b,h5⟩).1.1:=by{dsimp[O];linarith};change j (O ⟨b,h5⟩)=kH.inr b;rw[D _ ld b.2.2];dsimp[O];congr 1;apply jb;{apply j8;have hd:b.1.1≠0:=qq.mp (zO (by norm_num) hb.1);have hG:((1-(1-‖b.1.1‖):E):z4)*(ZC b.1.1).1=b.1.1:=by{rw[ql,Q1 hd,<-mul_assoc,qc (jw.mpr (qp.mpr hd)),one_mul]};rw[hG];exact Q0 h0};{exact j8 (J6 b.2.2)}
   right_inv:=fun p=>by
    by_cases h4:p.1.1<=0
    . let hC:M:=⟨((o (p.1.2.1,p.1.2.2)).1,JV ((p.1.1+1)•(o (p.1.2.1,p.1.2.2)).2.1)),
       by simp only[M,xB];rw[<-k p h4];exact h8 p⟩
      have hf:inv p=⟨kH.inl hC.1,hC.2⟩:=j8 (k p h4);rw[hf,hc hC];apply j8;dsimp[R,hC];have i:‖(p.1.1+1)•(o (p.1.2.1,p.1.2.2)).2.1‖=p.1.1+1:=by{rw[q9,jA (by linarith[p.2.1]),zu.mp (o _).2.2,mul_one]}
      have hF:(JV ((p.1.1+1)•(o (p.1.2.1,p.1.2.2)).2.1)).1=
       (p.1.1+1)•(o (p.1.2.1,p.1.2.2)).2.1:=QS (by linarith)
      have hg:ZP (JV ((p.1.1+1)•(o (p.1.2.1,p.1.2.2)).2.1)).1=(o (p.1.2.1,p.1.2.2)).2:=by{rw[hF];exact ZW (by linarith[p.2.1]) _}
      have hm:L.symm ⟨((o (p.1.2.1,p.1.2.2)).1,ZP (JV ((p.1.1+1)•(o (p.1.2.1,p.1.2.2)).2.1)).1),
       by rw[hg];exact⟨(p.1.2.1,p.1.2.2),rfl⟩⟩=(p.1.2.1,p.1.2.2):=by
       apply L.injective;rw[L.apply_symm_apply];apply j8;exact jb rfl hg
      apply jb;{change ‖(JV ((p.1.1+1)•(o (p.1.2.1,p.1.2.2)).2.1)).1‖-1=p.1.1;rw[hF,i];ring};{change (L.symm ⟨((o (p.1.2.1,p.1.2.2)).1,ZP (JV ((p.1.1+1)•(o (p.1.2.1,p.1.2.2)).2.1)).1),_⟩)=(p.1.2.1,p.1.2.2);exact hm}
    . have h7:0<p.1.1:=qu h4;have hq:p.1.2.2.1∈Vg:=p.2.2.2.2.2 h7
      let hy:N:=⟨(Jd (((1-p.1.1:E):z4)*p.1.2.1.1),J3 p.1.2.2.1),
       by simp only[N,xB];rw[<-D p h7.le hq];exact h8 p⟩
      have hf:inv p=⟨kH.inr hy.1,hy.2⟩:=j8 (D p h7.le hq);rw[hf,h9 hy];apply j8;dsimp[O,hy];have S:0<1-p.1.1:=by{linarith[p.2.2.1]};have i:‖((1-p.1.1:E):z4)*p.1.2.1.1‖=1-p.1.1:=by{rw[qa,jr,jA S.le,jN,mul_one]}
      have hF:(Jd (((1-p.1.1:E):z4)*p.1.2.1.1)).1=
       ((1-p.1.1:E):z4)*p.1.2.1.1:=Q0 (by linarith)
      have hd:p.1.2.1.1≠0:=jO p.1.2.1;have hu:ZC (((1-p.1.1:E):z4)*p.1.2.1.1)=p.1.2.1:=by{apply j8;rw[Q1 (qS (jw.mpr S.ne') hd),i,<-mul_assoc,qd (jw.mpr S.ne'),one_mul]};apply jb;{rw[hF,i];ring}
      . apply jb;{rw[hF,hu]}
        . exact j8 (J6 hq)}
lemma Ki {o:Circle×Q6->ZB×S2}(e:zh o)(vO:xr o)(c:zG o){h2:Set Circle}{h9:Set Q6}(w:zD h2)(L:zD h9)(p:Qi h2 h9):Qn o vO ((Js e vO c w L).symm p).1↔(p.1.1=0/\1/4<=‖Zy p.1.2.2.1‖)\/(0<=p.1.1/\‖Zy p.1.2.2.1‖=1/4):=by
 let y:=o (p.1.2.1,p.1.2.2);by_cases O:p.1.1<=0
 . have D:((Js e vO c w L).symm p).1=
    kH.inl (y.1,JV ((p.1.1+1)•y.2.1)):=by
    dsimp[Js];rw[zX O]
   rw[D];by_cases hg:p.1.1<0
   . have hc:‖(JV ((p.1.1+1)•y.2.1)).1‖<1:=by
      have hb:0<=p.1.1+1:=by{linarith[p.2.1]};have h1:‖(p.1.1+1)•y.2.1‖=p.1.1+1:=by{rw[q9,jA hb,zu.mp y.2.2,mul_one]};rw[QS (by linarith),h1];linarith
     constructor;{rintro (⟨t',S,b,_⟩ | ⟨R,i,b,_⟩);{have hv:=zA (fun x:ZB×D3=>x.2.1) (kH.kU b);have h1:‖(JV ((p.1.1+1)•y.2.1)).1‖=1:=by{rw[hv];exact zu.mp S.2};linarith};{obtain⟨_,v⟩:=(kH.kT (R,i) _).mp b.symm;have hv:=zA (fun x:ZB×D3=>x.2.1) v;have h1:‖(JV ((p.1.1+1)•y.2.1)).1‖=1:=by{rw[<-hv];exact zu.mp (o _).2.2};linarith}};{rintro (⟨h0,_⟩ | ⟨h7,_⟩) <;> linarith}
   {have h0:p.1.1=0:=zJ O (qw.mp hg);have W:JV ((p.1.1+1)•y.2.1)=Q4 y.2:=by{apply j8;rw[h0,qg,qb];exact QS (qv (zu.mp y.2.2))};rw[W,h0];constructor;{rintro (⟨t',S,b,h4⟩ | ⟨R,i,b,M⟩);{have N:=kH.kU b;have h3:y=(t',S):=jb (zA (jc:ZB×D3->ZB) N) (j8 (zA (fun x:ZB×D3=>x.2.1) N));have h5:p.1.2.2.1∉Qz:=fun hi=>h4 ⟨(p.1.2.1,p.1.2.2),⟨xx _,hi⟩,h3⟩;rw[Q9] at h5;exact xO ⟨rfl,qw.mp h5⟩};{obtain⟨_,v⟩:=(kH.kT (R,i) _).mp b.symm;have t:o (ZC R.1,ZM i)=y:=jb (zA (jc:ZB×D3->ZB) v) (j8 (zA (fun x:ZB×D3=>x.2.1) v));have k:ZM i=p.1.2.2:=zA jd (vO t);have j:=(ZT i.1).mp M;have ha:i.1=p.1.2.2.1:=zA j9 k;rw[ha] at j;exact xP ⟨zQ,j⟩}};{intro h;have h7:1/4<=‖Zy p.1.2.2.1‖:=by{rcases h with⟨_,h7⟩ | ⟨_,b⟩ <;> linarith};refine xO ⟨y.1,y.2,rfl,fun⟨⟨θ',i⟩,⟨_,hqi⟩,t⟩=>?_⟩;have k:i=p.1.2.2:=zA jd (vO t);change i.1∈Qz at hqi;rw[k,Q9] at hqi;linarith}}
 . have h6:0<p.1.1:=qu O
   have D:((Js e vO c w L).symm p).1=
    kH.inr (Jd (((1-p.1.1:E):z4)*p.1.2.1.1),J3 p.1.2.2.1):=by
    dsimp[Js];rw[zY O]
   rw[D];have hf:p.1.2.2.1∈Vg:=p.2.2.2.2.2 h6;have h8:(J3 p.1.2.2.1).1=p.1.2.2.1:=J6 hf;have hd:‖(Jd (((1-p.1.1:E):z4)*p.1.2.1.1)).1‖<1:=by{have h1:‖((1-p.1.1:E):z4)*p.1.2.1.1‖=1-p.1.1:=by{rw[qa,jr,jA (by linarith[p.2.2.1]),jN,mul_one]};rw[Q0 (by linarith),h1];linarith};constructor;{rintro (⟨t',S,b,_⟩ | ⟨R,i,b,M⟩);{obtain⟨he,_⟩:=(kH.kT _ (t',Q4 S)).mp b;change ‖(Jd (((1-p.1.1:E):z4)*p.1.2.1.1)).1‖=1 at he;linarith};{have k:J3 p.1.2.2.1=i:=zA jd (kH.kV b);rw[<-k,h8,ZT] at M;exact xP ⟨h6.le,M⟩}};{rintro (⟨h0,_⟩ | ⟨_,j⟩);{linarith};{exact xP ⟨_,J3 p.1.2.2.1,rfl,by rw[h8,ZT];exact j⟩}}
lemma yi {o:Circle×Q6->ZB×S2}(w:zh o)(vO:xr o)(j:zG o)(z:D2)(q:Q2)(hz:‖z.1‖=1)(hq:q.1∈Qz):∃(U:Set (kJ o vO)) (V:Set (zk 4)) (_:zD U) (_:zD V) (hw:kH.inr (φ:=ZR o) (hφ:=ZA vO) (z,q)∈U)
 (e:U≃ₜV),∀u:U,(e u).1.1.ofLp 0=0↔Qn o vO u.1:=by
 have h5:¬Qn o vO (kH.inr (z,q)):=by{intro h;rcases h with⟨t,u,L,N⟩ | ⟨z',q',L,h7⟩;{obtain⟨_,O⟩:=(kH.kT (z,q) (t,Q4 u)).mp L;have ht:(o (ZC z.1,ZM q)).1=t:=zA jc O;have hu:(o (ZC z.1,ZM q)).2=u:=j8 (zA (fun p:ZB×D3=>p.2.1) O);exact N ⟨(ZC z.1,ZM q),⟨xx _,hq⟩,jb ht hu⟩};{have h6:q=q':=zA jd (kH.kV L);subst h6;rw[Q9] at hq;rw[ZT] at h7;linarith}};let D:Circle:=ZC z.1;let c:=JW D;let i:Set Circle:=c.source;let v:Set Q6:={p:Q6 | p.1∈Qz};have M:zD i:=c.open_source
 have R:zD v:=
  ((zB (za.comp z7) Q).inter (zB (za.comp z6) Q)).preimage J
 let U:=JI o vO i v;have hU:zD U:=Kh j M R
 have hw:kH.inr (φ:=ZR o) (hφ:=ZA vO) (z,q)∈U:=
  xP ⟨(z,q),⟨by linarith,Jl D,hq⟩,rfl⟩
 let b:=Js w vO j M R;let k:Set ({x:E // 0<=x}×E×E×E):={p | 1/2<p.1.1/\p.1.1<3/2/\(p.2.2.1,p.2.2.2)∈Qz}
 have W:zD k:=(zB Q (kE z7)).inter
  ((zB (kE z7) Q).inter (((zB (za.comp z7) Q).inter (zB (za.comp z6) Q)).preimage ((kG (kF z6)).prodMk (kF (kF z6)))))
 let S:Qi i v≃ₜk:=
  {toFun:=fun p=>⟨(⟨p.1.1+1,by linarith[p.2.1]⟩,c p.1.2.1,p.1.2.2.1.1,p.1.2.2.1.2),
    ⟨by linarith[p.2.1],by linarith[p.2.2.1],p.2.2.2.2.1⟩⟩
   invFun:=fun p=>⟨(p.1.1.1-1,c.symm p.1.2.1,⟨(p.1.2.2.1,p.1.2.2.2),wg ⟨p.2.2.2.1.le,p.2.2.2.2.le⟩⟩),
    ⟨by linarith[p.2.1],by linarith[p.2.2.1],
     c.map_target (by rw[Qp];exact xx _),p.2.2.2,
     fun _=>⟨p.2.2.2.1.le,p.2.2.2.2.le⟩⟩⟩
   left_inv:=fun p=>by{apply j8;apply jb;{ring};{apply jb;{exact c.left_inv p.2.2.2.1};{exact j8 rfl}}}
   right_inv:=fun p=>by{apply j8;apply jb;{apply j8;ring};{apply jb;{exact c.right_inv (by rw[Qp];exact xx _)};{rfl}}}
   continuous_toFun:=by{refine j4 ?_ _;have h1:zh (fun p:Qi i v=>(⟨p.1.1+1,by linarith[p.2.1]⟩:{x:E // 0<=x})):=((kG J).add Q).subtype_mk _;have h2:zh (fun p:Qi i v=>c p.1.2.1):=c.continuousOn.comp_continuous (kG (kF J)) (fun p=>p.2.2.2.1);have h3:zh (fun p:Qi i v=>p.1.2.2.1.1):=kG (kE (kF (kF J)));have h4:zh (fun p:Qi i v=>p.1.2.2.1.2):=kF (kE (kF (kF J)));exact h1.prodMk (h2.prodMk (h3.prodMk h4))}
   continuous_invFun:=by
    refine j4 ?_ _;have h1:zh (fun p:k=>p.1.1.1-1):=(kE (kG J)).sub Q
    have h2:zh (fun p:k=>c.symm p.1.2.1):=c.continuousOn_symm.comp_continuous (kG (kF J))
     (fun _=>by rw[Qp];exact xx _)
    have h3:zh (fun p:k=>(⟨(p.1.2.2.1,p.1.2.2.2),wg ⟨p.2.2.2.1.le,p.2.2.2.2.le⟩⟩:Q6)):=
     ((kG (kF (kF J))).prodMk (kF (kF (kF J)))).subtype_mk _
    exact h1.prodMk (h2.prodMk h3)}
 refine XO hU W hw (b.trans S) (fun u=>?_);have h9:0<((b.trans S) u).1.1.1:=by{have ha:=(b u).2.1;change (b u).1.1+1>0;linarith};have h8:¬Qn o vO u.1:=by{have hu:u.1=(b.symm (b u)).1:=zA j9 (b.symm_apply_apply u).symm;rw[hu,Ki];have hc:=(Q9 (b u).1.2.2.1).mp (b u).2.2.2.2.1;rintro (⟨_,hd⟩ | ⟨_,L⟩) <;> linarith};exact⟨fun h0=>qN h0 h9.ne',fun hb=>qN hb h8⟩
lemma yh {o:Circle×Q6->ZB×S2}(h5:zh o)(vO:xr o)(N:zG o)(z:D2)(q:Q2)(hz:‖z.1‖=1)(hq:q.1∈JM):∃(U:Set (kJ o vO)) (V:Set (zk 4)) (_:zD U) (_:zD V) (hw:kH.inr (φ:=ZR o) (hφ:=ZA vO) (z,q)∈U)
 (e:U≃ₜV),∀u:U,(e u).1.1.ofLp 0=0↔Qn o vO u.1:=by
 have hl:‖Zy q.1‖=1/4:=(ZT q.1).mp hq;let h6:Circle:=ZC z.1;let h7:Circle:=ZC (Zy q.1);let t:=JW h6;let i:=JW h7;let k:Set Circle:=t.source;let hk:Set Circle:=i.source;let v:Set Q6:={p:Q6 | 1/8<‖Zy p.1‖/\ZC (Zy p.1)∈hk};have h8:zD k:=t.open_source
 have hb:zD v:=by
  have w:zD {p:Q6 | (1/8:E)<‖Zy p.1‖}:=zB Q (z8.comp (Zy.continuous.comp J))
  have R:zi (fun p:Q6=>ZC (Zy p.1)) {p:Q6 | (1/8:E)<‖Zy p.1‖}:=ZY (Zy.continuous.comp J).continuousOn
   (fun p hp=>zO (by norm_num) hp)
  exact R.isOpen_inter_preimage w i.open_source
 let U:=JI o vO k v;have hU:zD U:=Kh N h8 hb
 have hw:kH.inr (φ:=ZR o) (hφ:=ZA vO) (z,q)∈U:=
  xP ⟨(z,q),⟨by linarith,Jl h6,
   ⟨by change 1/8<‖Zy q.1‖;linarith,Jl h7⟩⟩,rfl⟩
 let S:=Js h5 vO N h8 hb
 let D:Set ({x:E // 0<=x}×E×E×E):=
  {p | let j:=(Q5.symm ⟨(p.1.1,p.2.1),p.1.2⟩).1;-(1/2:E)<j.1/\j.1<1/2/\-(1/8:E)<j.2/\j.2<1/8}
 have he:zD D:=by
  have O:zh (fun p:{x:E // 0<=x}×E×E×E=>(Q5.symm ⟨(p.1.1,p.2.1),p.1.2⟩).1):=
   kE (Q5.symm.continuous.comp (((kE z7).prodMk (kG z6)).subtype_mk _))
  exact (zB Q (kG O)).inter
   ((zB (kG O) Q).inter ((zB Q (kF O)).inter (zB (kF O) Q)))
 let b (p:Qi k v):{q:E×E // ¬(0<q.1/\0<q.2)}:=
  ⟨(p.1.1,‖Zy p.1.2.2.1‖-1/4),fun⟨w,L⟩=>by
   have ho:=(QN p.1.2.2.1).mp (p.2.2.2.2.2 w);linarith⟩
 have W:zh b:=
  ((kG J).prodMk ((z8.comp (Zy.continuous.comp (kE (kF (kF J))))).sub Q)).subtype_mk _
 let hj:Qi k v≃ₜD:=
  {toFun:=fun p=>let uv:=Q5 (b p)
    ⟨(⟨uv.1.1,uv.2⟩,uv.1.2,t p.1.2.1,i (ZC (Zy p.1.2.2.1))),by
     change -(1/2:E)<(Q5.symm uv).1.1/\(Q5.symm uv).1.1<1/2/\-(1/8:E)<(Q5.symm uv).1.2/\(Q5.symm uv).1.2<1/8;rw[Q5.symm_apply_apply];have hr:‖Zy p.1.2.2.1‖<3/8:=(w9 p.1.2.2.1).mp p.1.2.2.2;have hs:1/8<‖Zy p.1.2.2.1‖:=p.2.2.2.2.1.1
     exact⟨p.2.1,p.2.2.1,by dsimp only[b];linarith,by dsimp only[b];linarith⟩⟩
   invFun:=fun p=>
    let j:=Q5.symm ⟨(p.1.1.1,p.1.2.1),p.1.1.2⟩;let r:E:=j.1.2+1/4;let α:Circle:=i.symm p.1.2.2.2
    let q':Q6:=⟨Zy.symm (((r:E):z4)*α.1),by
     have hg:-(1/8:E)<j.1.2:=p.2.2.2.1;have ht:j.1.2<1/8:=p.2.2.2.2
     rw[w9,Zy.apply_symm_apply,qa,jr,
      jA (by dsimp only[r];linarith),jN,mul_one]
     dsimp only[r];linarith⟩
    ⟨(j.1.1,t.symm p.1.2.2.1,q'),by
     have hg:-(1/8:E)<j.1.2:=p.2.2.2.1;have c:0<r:=by{dsimp only[r];linarith};have hnorm_q':‖Zy q'.1‖=r:=by{change ‖Zy (Zy.symm (((r:E):z4)*α.1))‖=r;rw[Zy.apply_symm_apply,qa,jr,jA c.le,jN,mul_one]};have hdir_q':ZC (Zy q'.1)=α:=by{change ZC (Zy (Zy.symm (((r:E):z4)*α.1)))=α;rw[Zy.apply_symm_apply];apply j8;rw[Q1 (qS (jw.mpr c.ne') (jO α)),qa,jr,jA c.le,jN,mul_one,<-mul_assoc,qd (jw.mpr c.ne'),one_mul]}
     refine⟨p.2.1,p.2.2.1,t.map_target (by rw[Qp];exact xx _),
      ⟨by rw[hnorm_q'];dsimp only[r];linarith,
       by rw[hdir_q'];exact i.map_target (by rw[Qp];exact xx _)⟩,
      fun hx=>?_⟩
     rw[QN,hnorm_q'];have hh:=j.2;have hy:j.1.2<=0:=by by_contra h;exact hh ⟨hx,qu h⟩
     dsimp only[r];linarith⟩
   left_inv:=fun p=>by
    apply j8;have ha:Q5.symm (Q5 (b p))=b p:=Q5.symm_apply_apply (b p)
    have hd:(Q5.symm ⟨((Q5 (b p)).1.1,(Q5 (b p)).1.2),(Q5 (b p)).2⟩).1.1=p.1.1:=by
     convert zA (fun x=>x.1.1) ha using 2
    have hc:(Q5.symm ⟨((Q5 (b p)).1.1,(Q5 (b p)).1.2),(Q5 (b p)).2⟩).1.2=
     ‖Zy p.1.2.2.1‖-1/4:=by
     convert zA (fun x=>x.1.2) ha using 2
    apply jb;{exact hd}
    . apply jb;{exact t.left_inv p.2.2.2.1}
      . apply j8;change Zy.symm (((_+1/4:E):z4)*(i.symm (i (ZC (Zy p.1.2.2.1)))).1)=p.1.2.2.1;rw[hc,sub_add_cancel,i.left_inv p.2.2.2.2.1.2];have hf:Zy p.1.2.2.1≠0:=qq.mp (zO (by norm_num) p.2.2.2.2.1.1)
        have hi:((‖Zy p.1.2.2.1‖:E):z4)*(ZC (Zy p.1.2.2.1)).1=
         Zy p.1.2.2.1:=by
         rw[Q1 hf,<-mul_assoc,qc (jw.mpr (qp.mpr hf)),one_mul]
        rw[hi,Zy.symm_apply_apply]
   right_inv:=fun p=>by
    apply j8;set j:=Q5.symm ⟨(p.1.1.1,p.1.2.1),p.1.1.2⟩;set r:E:=j.1.2+1/4;set α:Circle:=i.symm p.1.2.2.2;have hg:-(1/8:E)<j.1.2:=p.2.2.2.1;have c:0<r:=by{dsimp only[r];linarith};have M:‖((r:E):z4)*α.1‖=r:=by{rw[qa,jr,jA c.le,jN,mul_one]};have R:ZC (((r:E):z4)*α.1)=α:=by{apply j8;rw[Q1 (qS (jw.mpr c.ne') (jO α)),M,<-mul_assoc,qd (jw.mpr c.ne'),one_mul]}
    have h9:(⟨(j.1.1,‖Zy (Zy.symm (((r:E):z4)*α.1))‖-1/4),fun⟨w,L⟩=>by
     rw[Zy.apply_symm_apply,M] at L
     exact j.2 ⟨w,by dsimp only[r] at L;linarith⟩⟩ :
     {q:E×E // ¬(0<q.1/\0<q.2)})=j:=by
     apply j8;apply jb;rfl;change ‖Zy (Zy.symm (((r:E):z4)*α.1))‖-1/4=j.1.2;rw[Zy.apply_symm_apply,M];dsimp only[r];ring
    have h0:Q5 (⟨(j.1.1,‖Zy (Zy.symm (((r:E):z4)*α.1))‖-1/4),fun⟨w,L⟩=>by
     rw[Zy.apply_symm_apply,M] at L
     exact j.2 ⟨w,by dsimp only[r] at L;linarith⟩⟩ :
     {q:E×E // ¬(0<q.1/\0<q.2)})=⟨(p.1.1.1,p.1.2.1),p.1.1.2⟩:=by
     rw[h9,Q5.apply_symm_apply]
    apply jb;{apply j8;exact zA (fun x=>x.1.1) h0};{apply jb;{exact zA (fun x=>x.1.2) h0};{apply jb;{exact t.right_inv (by rw[Qp];exact xx _)};{change i (ZC (Zy (Zy.symm (((r:E):z4)*α.1))))=p.1.2.2.2;rw[Zy.apply_symm_apply,R];exact i.right_inv (by rw[Qp];exact xx _)}}}
   continuous_toFun:=by
    refine j4 ?_ _;have h0:zh (fun p:Qi k v=>Q5 (b p)):=Q5.continuous.comp W;have w:zh (fun p:Qi k v=>(⟨(Q5 (b p)).1.1,(Q5 (b p)).2⟩:{x:E // 0<=x})):=(kG (kE h0)).subtype_mk _;have L:zh (fun p:Qi k v=>(Q5 (b p)).1.2):=kF (kE h0);have h3:zh (fun p:Qi k v=>t p.1.2.1):=t.continuousOn.comp_continuous (kG (kF J)) (fun p=>p.2.2.2.1)
    have R:zh (fun p:Qi k v=>ZC (Zy p.1.2.2.1)):=
     qL.mp (ZY (Zy.continuous.comp (kE (kF (kF J)))).continuousOn
      (fun p _=>zO (by norm_num) p.2.2.2.2.1.1))
    have h4:zh (fun p:Qi k v=>i (ZC (Zy p.1.2.2.1))):=i.continuousOn.comp_continuous R (fun p=>p.2.2.2.2.1.2);exact w.prodMk (L.prodMk (h3.prodMk h4))
   continuous_invFun:=by
    refine j4 ?_ _
    have O:zh (fun p:D=>(Q5.symm ⟨(p.1.1.1,p.1.2.1),p.1.1.2⟩).1):=
     kE (Q5.symm.continuous.comp (((kE (kG J)).prodMk (kG (kF J))).subtype_mk _))
    have hm:zh (fun p:D=>t.symm p.1.2.2.1):=t.continuousOn_symm.comp_continuous (kG (kF (kF J)))
     (fun _=>by rw[Qp];exact xx _)
    have hn:zh (fun p:D=>i.symm p.1.2.2.2):=i.continuousOn_symm.comp_continuous (kF (kF (kF J)))
     (fun _=>by rw[Qp];exact xx _)
    have hq':zh (fun p:D=>Zy.symm ((((Q5.symm ⟨(p.1.1.1,p.1.2.1),p.1.1.2⟩).1.2+1/4:E):z4)*(i.symm p.1.2.2.2).1)):=Zy.symm.continuous.comp
     ((jv.comp ((kF O).add Q)).mul (kE hn))
    exact (kG O).prodMk (hm.prodMk (hq'.subtype_mk _))}
 refine XO hU he hw (S.trans hj) (fun u=>?_);have hu:u.1=(S.symm (S u)).1:=zA j9 (S.symm_apply_apply u).symm;rw[hu,Ki];change (Q5 (b (S u))).1.1=0↔_;rw[wh];dsimp only[b];constructor;{rintro (⟨w,L⟩ | ⟨w,L⟩);{exact xO ⟨w,by linarith⟩};{exact xP ⟨by linarith,by linarith⟩}};{rintro (⟨w,L⟩ | ⟨w,L⟩);{exact xO ⟨w,by linarith⟩};{exact xP ⟨by linarith,by linarith⟩}}
lemma yA {o:Circle×Q6->ZB×S2}(vO:xr o)(z:D2)(q:Q2)(O:‖z.1‖<1)(M:q.1∈JM):∃(U:Set (kJ o vO)) (V:Set (zk 4)) (_:zD U) (_:zD V) (hw:kH.inr (φ:=ZR o) (hφ:=ZA vO) (z,q)∈U)
 (e:U≃ₜV),∀u:U,(e u).1.1.ofLp 0=0↔Qn o vO u.1:=by
 have hb:‖Zy q.1‖=1/4:=(ZT q.1).mp M;let w:Circle:=ZC (Zy q.1);let h:=JW w;let c:Set (D2×Q2):={p:D2×Q2 | ‖p.1.1‖<1/\0<‖Zy p.2.1‖/\ZC (Zy p.2.1)∈h.source};have j:zD c:=by{have W:zD {p:D2×Q2 | ‖p.1.1‖<1}:=zB (z8.comp (kE z7)) Q;have S:zD {p:D2×Q2 | (0:E)<‖Zy p.2.1‖}:=zB Q (z8.comp (Zy.continuous.comp (kE z6)));have i:zi (fun p:D2×Q2=>ZC (Zy p.2.1)) {p | (0:E)<‖Zy p.2.1‖}:=ZY (Zy.continuous.comp (kE z6)).continuousOn (fun _ hp=>hp);exact W.inter (i.isOpen_inter_preimage S h.open_source)};have L:∀p∈c,p∉Vh:=fun p hp hc=>by{have W:‖p.1.1‖=1:=hc;have S:‖p.1.1‖<1:=hp.1;linarith};let U:=kH.inr (φ:=ZR o) (hφ:=ZA vO) '' c;have hU:zD U:=kH.kZ j L
 have hw:kH.inr (φ:=ZR o) (hφ:=ZA vO) (z,q)∈U:=
  ⟨(z,q),⟨O,by linarith,Jl w⟩,rfl⟩
 let v:=(kH.v5 (φ:=ZR o) (hφ:=ZA vO) j L).symm;let k:Set ({x:E // 0<=x}×E×E×E):={p | p.1.1<1/4/\‖(⟨p.2.1,p.2.2.1⟩:z4)‖<1}
 have h7:zh (fun p:{x:E // 0<=x}×E×E×E=>(⟨p.2.1,p.2.2.1⟩:z4)):=by
  have t:(fun p:{x:E // 0<=x}×E×E×E=>(⟨p.2.1,p.2.2.1⟩:z4))=
   fun p=>jy.symm (p.2.1,p.2.2.1):=by
   funext p;apply jz <;> simp
  rw[t];exact jy.symm.continuous.comp ((kG z6).prodMk (kG (kF z6)))
 have R:zD k:=(zB (kE z7) Q).inter (zB (z8.comp h7) Q)
 let ha:c≃ₜk:=
  {toFun:=fun p=>
    ⟨(⟨1/4-‖Zy p.1.2.1‖,by linarith[(QN p.1.2.1).mp p.1.2.2]⟩,p.1.1.1.re,p.1.1.1.im,h (ZC (Zy p.1.2.1))),
     ⟨by linarith[p.2.2.1],by
      change ‖(⟨p.1.1.1.re,p.1.1.1.im⟩:z4)‖<1;have hc:(⟨p.1.1.1.re,p.1.1.1.im⟩:z4)=p.1.1.1:=by apply jz <;> simp
      rw[hc];exact p.2.1⟩⟩
   invFun:=fun p=>
    let r:E:=1/4-p.1.1.1;let α:Circle:=h.symm p.1.2.2.2
    let N:Q2:=⟨Zy.symm (((r:E):z4)*α.1),by
     have h5:p.1.1.1<1/4:=p.2.1
     rw[QN,Zy.apply_symm_apply,qa,jr,
      jA (by dsimp only[r];linarith),jN,mul_one]
     dsimp only[r];linarith[p.1.1.2]⟩
    ⟨(⟨⟨p.1.2.1,p.1.2.2.1⟩,by simp[jf,q8,p.2.2.le]⟩,N),by
     have h5:p.1.1.1<1/4:=p.2.1;have b:0<r:=by{dsimp only[r];linarith};have hnorm_q':‖Zy N.1‖=r:=by{change ‖Zy (Zy.symm (((r:E):z4)*α.1))‖=r;rw[Zy.apply_symm_apply,qa,jr,jA b.le,jN,mul_one]};have hdir_q':ZC (Zy N.1)=α:=by{change ZC (Zy (Zy.symm (((r:E):z4)*α.1)))=α;rw[Zy.apply_symm_apply];apply j8;rw[Q1 (qS (jw.mpr b.ne') (jO α)),qa,jr,jA b.le,jN,mul_one,<-mul_assoc,qd (jw.mpr b.ne'),one_mul]}
     exact⟨p.2.2,by rw[hnorm_q'];exact b,
      by rw[hdir_q'];exact h.map_target (by rw[Qp];exact xx _)⟩⟩
   left_inv:=fun p=>by
    apply j8;apply jb;{apply j8;apply jz <;> simp}
    . apply j8;dsimp only;rw[ql,h.left_inv p.2.2.2];have h6:Zy p.1.2.1≠0:=qq.mp p.2.2.1
      have h9:((‖Zy p.1.2.1‖:E):z4)*(ZC (Zy p.1.2.1)).1=
       Zy p.1.2.1:=by
       rw[Q1 h6,<-mul_assoc,qc (jw.mpr (qp.mpr h6)),one_mul]
      rw[h9,Zy.symm_apply_apply]
   right_inv:=fun p=>by{apply j8;let r:E:=1/4-p.1.1.1;let α:Circle:=h.symm p.1.2.2.2;have h5:p.1.1.1<1/4:=p.2.1;have b:0<r:=by{dsimp only[r];linarith};have D:‖((r:E):z4)*α.1‖=r:=by{rw[qa,jr,jA b.le,jN,mul_one]};have i:ZC (((r:E):z4)*α.1)=α:=by{apply j8;rw[Q1 (qS (jw.mpr b.ne') (jO α)),D,<-mul_assoc,qd (jw.mpr b.ne'),one_mul]};apply jb;{apply j8;change 1/4-‖Zy (Zy.symm (((r:E):z4)*α.1))‖=p.1.1.1;rw[Zy.apply_symm_apply,D];dsimp only[r];ring};{apply jb;{rfl};{apply jb;{rfl};{change h (ZC (Zy (Zy.symm (((r:E):z4)*α.1))))=p.1.2.2.2;rw[Zy.apply_symm_apply,i];exact h.right_inv (by rw[Qp];exact xx _)}}}}
   continuous_toFun:=by
    refine j4 ?_ _
    have W:zh (fun p:c=>(⟨1/4-‖Zy p.1.2.1‖,by linarith[(QN p.1.2.1).mp p.1.2.2]⟩:{x:E // 0<=x})):=
     (Q.sub (z8.comp (Zy.continuous.comp (kE (kF J))))).subtype_mk _
    have S:zh (fun p:c=>p.1.1.1.re):=jt.comp (kE (kG J));have h3:zh (fun p:c=>p.1.1.1.im):=ju.comp (kE (kG J))
    have i:zh (fun p:c=>ZC (Zy p.1.2.1)):=
     qL.mp (ZY (Zy.continuous.comp (kE (kF J))).continuousOn (fun p _=>p.2.2.1))
    have h4:zh (fun p:c=>h (ZC (Zy p.1.2.1))):=h.continuousOn.comp_continuous i (fun p=>p.2.2.2);exact W.prodMk (S.prodMk (h3.prodMk h4))
   continuous_invFun:=by
    refine j4 ?_ _
    have hd:zh (fun p:k=>h.symm p.1.2.2.2):=h.continuousOn_symm.comp_continuous (kF (kF (kF J)))
     (fun _=>by rw[Qp];exact xx _)
    have hq':zh (fun p:k=>Zy.symm (((1/4-p.1.1.1:E):z4)*(h.symm p.1.2.2.2).1)):=Zy.symm.continuous.comp
     ((jv.comp (Q.sub (kE (kG J)))).mul (kE hd))
    exact ((h7.comp J).subtype_mk _).prodMk (hq'.subtype_mk _)}
 refine XO hU R hw (v.trans ha) (fun u=>?_);set p:=v u;have hu:u.1=kH.inr p.1:=by{have:=zA j9 (v.symm_apply_apply u);exact this.symm};change 1/4-‖Zy p.1.2.1‖=0↔Qn o vO u.1;rw[hu];constructor;{intro h0;exact xP ⟨p.1.1,p.1.2,rfl,(ZT p.1.2.1).mpr (by linarith)⟩};{rintro (⟨t',u',t,_⟩ | ⟨z',N,t,hf⟩);{obtain⟨he,_⟩:=(kH.kT p.1 (t',Q4 u')).mp t;change ‖p.1.1.1‖=1 at he;linarith[p.2.1]};{have h8:p.1.2=N:=zA jd (kH.kV t);rw[<-h8,ZT] at hf;linarith}}
lemma XH {o:Circle×Q6->ZB×S2}(h6:zh o)(vO:xr o)(hh:zG o)(w:kJ o vO):∃(U:Set (kJ o vO)) (V:Set (zk 4)) (_:zD U) (_:zD V) (hw:w∈U) (e:U≃ₜV),∀u:U,(e u).1.1.ofLp 0=0↔Qn o vO u.1:=by
 classical
 have N:∀(t:ZB) (v:D3),‖v.1‖<1->
  ¬Qn o vO (kH.inl (t,v)):=by
  intro t v hv h;rcases h with⟨t',u,S,_⟩ | ⟨z,q,S,_⟩;{have hp:=kH.kU S;have hf:v=Q4 u:=zA jd hp;have h1:‖v.1‖=1:=by{rw[hf];exact zu.mp u.2};linarith};{obtain⟨_,hA⟩:=(kH.kT (z,q) (t,v)).mp S.symm;have hf:Q4 (o (ZC z.1,ZM q)).2=v:=zA jd hA;have h1:‖v.1‖=1:=by{rw[<-hf];exact zu.mp (o _).2.2};linarith}
 have h5:∀(z:D2) (q:Q2),q.1∈Qz->
  ¬Qn o vO (kH.inr (z,q)):=by
  intro z q hq h;rcases h with⟨t,u,S,hJ⟩ | ⟨z',q',S,l2⟩;{obtain⟨_,hA⟩:=(kH.kT (z,q) (t,Q4 u)).mp S;have ht:(o (ZC z.1,ZM q)).1=t:=zA jc hA;have hu:(o (ZC z.1,ZM q)).2=u:=j8 (zA (fun p:ZB×D3=>p.2.1) hA);exact hJ ⟨(ZC z.1,ZM q),⟨xx _,hq⟩,jb ht hu⟩};{have hD:q=q':=zA jd (kH.kV S);subst hD;rw[Q9] at hq;rw[ZT] at l2;linarith}
 have hn:=fun z q hz hq=>yi h6 vO hh z q hz hq;have hl:=fun z q hz hq=>yh h6 vO hh z q hz hq;obtain⟨x,rfl⟩:=jU w
 cases x with
 | inl a=>
  rcases a with⟨t,v⟩;change ∃(U:Set (kJ o vO)) (V:Set (zk 4)) (_:zD U) (_:zD V) (hw:kH.inl (φ:=ZR o) (hφ:=ZA vO) (t,v)∈U) (e:U≃ₜV),∀u:U,(e u).1.1.ofLp 0=0↔Qn o vO u.1;have hR:‖v.1‖<=1:=zv.mp v.2;by_cases hG:‖v.1‖<1
  .
   let D:=Kv t;let j:Set (ZB×D3):=D.source×ˢ{p:D3 | ‖p.1‖<1};have ha:zD j:=D.open_source.prod (zB (z8.comp J) Q);have R:∀c:Vh,ZR o c∉j:=by{intro c hc;have h1:‖(ZR o c).2.1‖=1:=zu.mp (o _).2.2;have h2:‖(ZR o c).2.1‖<1:=hc.2;linarith};let U:=kH.inl (φ:=ZR o) (hφ:=ZA vO) '' j;have hU:zD U:=kH.kY ha R;have hw:kH.inl (φ:=ZR o) (hφ:=ZA vO) (t,v)∈U:=⟨(t,v),⟨KT t,hG⟩,rfl⟩;let h8:=(kH.v4 (φ:=ZR o) (hφ:=ZA vO) ha R).symm
   let k:{x:E // 0<=x}×E×E×E->QZ:=fun p=>
    jR 2 ![p.1.1-2,p.2.1,p.2.2.1]
   have hk:zh k:=by{refine (jK (Fin 3) E).symm.continuous.comp (continuous_pi fun i=>?_);fin_cases i;{exact (kE z7).sub Q};{exact kG z6};{exact kG (kF z6)}};let M:Set ({x:E // 0<=x}×E×E×E):={p | ‖k p‖<1};have h9:zD M:=zB (z8.comp hk) Q;have he:∀x:QZ,‖x‖<1->0<=x.ofLp 0+2:=fun x hx=>by{have h0:|x.ofLp 0|<=‖x‖:=by{simpa[jB] using jP x 0};linarith[(zH.mp (h0.trans hx.le)).1]}
   let h7:j≃ₜM:=
    {toFun:=fun p=>
      ⟨(⟨p.1.2.1.ofLp 0+2,he p.1.2.1 p.2.2⟩,p.1.2.1.ofLp 1,p.1.2.1.ofLp 2,D p.1.1),by
       change ‖k _‖<1;have S:k (⟨p.1.2.1.ofLp 0+2,he p.1.2.1 p.2.2⟩,p.1.2.1.ofLp 1,p.1.2.1.ofLp 2,D p.1.1)=p.1.2.1:=by{apply PiLp.ext;intro i;fin_cases i <;> simp[k]}
       rw[S];exact p.2.2⟩
     invFun:=fun p=>
      ⟨(D.symm p.1.2.2.2,⟨k p.1,by simp[jf,q8,(show ‖k p.1‖<1 from p.2).le]⟩),
       ⟨D.map_target (by rw[JJ];exact xx _),p.2⟩⟩
     left_inv:=fun p=>by{apply j8;apply jb;{exact D.left_inv p.2.1};{apply j8;apply PiLp.ext;intro i;fin_cases i <;> simp[k]}}
     right_inv:=fun p=>by{apply j8;apply jb;{apply j8;simp[k]};{apply jb;{simp[k]};{apply jb;{simp[k]};{exact D.right_inv (by rw[JJ];exact xx _)}}}}
     continuous_toFun:=by{refine j4 ?_ _;have hC:zh (fun p:j=>p.1.2.1):=kE (kF J);have l8:zh (fun p:j=>p.1.2.1.ofLp 0):=(continuous_apply 0).comp ((jK (Fin 3) E).continuous.comp hC);have l7:zh (fun p:j=>p.1.2.1.ofLp 1):=(continuous_apply 1).comp ((jK (Fin 3) E).continuous.comp hC);have l6:zh (fun p:j=>p.1.2.1.ofLp 2):=(continuous_apply 2).comp ((jK (Fin 3) E).continuous.comp hC);have hP:zh (fun p:j=>D p.1.1):=D.continuousOn.comp_continuous (kG J) (fun p=>p.2.1);exact ((l8.add Q).subtype_mk _).prodMk (l7.prodMk (l6.prodMk hP))}
     continuous_invFun:=by
      refine j4 ?_ _
      have h1:zh (fun p:M=>D.symm p.1.2.2.2):=D.continuousOn_symm.comp_continuous (kF (kF (kF J)))
       (fun _=>by rw[JJ];exact xx _)
      exact h1.prodMk ((hk.comp J).subtype_mk _)}
   refine XO hU h9 hw (h8.trans h7) (fun u=>?_);set p:=h8 u;have hu:u.1=kH.inl p.1:=(zA j9 (h8.symm_apply_apply u)).symm;have hM:0<(h7 p).1.1.1:=by{change 0<p.1.2.1.ofLp 0+2;have h0:|p.1.2.1.ofLp 0|<=‖p.1.2.1‖:=by{simpa[jB] using jP p.1.2.1 0};linarith[(zH.mp (h0.trans p.2.2.le)).1]};exact⟨fun h0=>qN h0 hM.ne',fun hb=>qN (hu ▸ hb) (N p.1.1 p.1.2 p.2.2)⟩
  .
   have l1:‖v.1‖=1:=zJ hR (qt hG);let u:S2:=⟨v.1,zu.mpr l1⟩;have hf:v=Q4 u:=rfl;by_cases hL:(t,u)∈o '' (univ×ˢ{q:Q6 | q.1∈Vg})
   .
    rcases hL with⟨⟨θ,q⟩,⟨_,l3⟩,hs⟩;let z:D2:=⟨θ.1,by simp[jf,q8,jN]⟩;let q':Q2:=⟨q.1,l3⟩;have hi:‖z.1‖=1:=jN θ
    have l5:kH.inr (φ:=ZR o) (hφ:=ZA vO) (z,q')=
     kH.inl (t,v):=by
     rw[kJ.vA (o:=o) (vO:=vO) z q' hi];have hu:ZC z.1=θ:=j8 (Q8 hi);have hD:ZM q'=q:=j8 rfl;rw[hu,hD,hs];rfl
    rw[<-l5];by_cases hH:q'.1∈Qz;{exact hn z q' hi hH}
    . have l0:q'.1∈JM:=by
       rw[ZT];have hZ:‖Zy q'.1‖<=1/4:=(QN q'.1).mp q'.2;have hE:¬(‖Zy q'.1‖<1/4):=fun h=>hH ((Q9 q'.1).mpr h);linarith
      exact hl z q' hi l0
   .
    let hg:Set (ZB×S2):=o '' (univ×ˢ{q:Q6 | q.1∈Vg});have hW:zE hg:=by{have S:hg=(fun p:Circle×Q2=>o (p.1,ZM p.2)) '' xw:=by{ext y;simp only[hg,xA,mem_prod,xx,true_and,xC,Prod.exists];constructor;{rintro⟨θ,q,hq,rfl⟩;exact⟨θ,⟨q.1,hq⟩,rfl⟩};{rintro⟨θ,q,rfl⟩;exact⟨θ,ZM q,q.2,rfl⟩}};rw[S];exact (qI.image (h6.comp (z7.prodMk (QV.comp z6)))).isClosed};let D:=Kv t;let cu:=VR u;let O:Set (ZB×S2):=hgᶜ ∩ (D.source×ˢcu.source);have hO:zD O:=hW.isOpen_compl.inter (D.open_source.prod cu.open_source);let j:Set (ZB×D3):={p:ZB×D3 | 1/2<‖p.2.1‖/\(p.1,ZP p.2.1)∈O}
    have ha:zD j:=by
     have h1:zD {p:ZB×D3 | (1/2:E)<‖p.2.1‖}:=zB Q (z8.comp (kE z6))
     have hm:zi (fun p:ZB×D3=>(p.1,ZP p.2.1)) {p | (1/2:E)<‖p.2.1‖}:=
      z7.continuousOn.prodMk (Qk
       (kE z6).continuousOn (fun p hp=>zO (by norm_num) hp))
     exact hm.isOpen_inter_preimage h1 hO
    have R:∀c:Vh,ZR o c∉j:=by{rintro⟨⟨z,q⟩,hz⟩ ⟨_,hT⟩;have hj:ZP (Q4 (o (ZC z.1,ZM q)).2).1=(o (ZC z.1,ZM q)).2:=by{have:=ZW qM (o (ZC z.1,ZM q)).2;rw[qb] at this;exact this};have hK:(ZR o ⟨(z,q),hz⟩).1=(o (ZC z.1,ZM q)).1:=rfl;have hV:((ZR o ⟨(z,q),hz⟩).1,ZP (ZR o ⟨(z,q),hz⟩).2.1)∈hg:=by{rw[hK,show (ZR o ⟨(z,q),hz⟩).2=Q4 (o (ZC z.1,ZM q)).2 from rfl,hj];exact⟨(ZC z.1,ZM q),⟨xx _,q.2⟩,rfl⟩};exact hT.1 hV};let U:=kH.inl (φ:=ZR o) (hφ:=ZA vO) '' j;have hU:zD U:=kH.kY ha R;have hN:ZP v.1=u:=by{have:=ZW qM u;rw[qb] at this;exact this}
    have hw:kH.inl (φ:=ZR o) (hφ:=ZA vO) (t,v)∈U:=
     ⟨(t,v),⟨by linarith,by rw[hN];exact⟨hL,KT t,Vz u⟩⟩,rfl⟩
    let h8:=(kH.v4 (φ:=ZR o) (hφ:=ZA vO) ha R).symm;let M:Set ({x:E // 0<=x}×E×E×E):={p | p.1.1<1/2/\(D.symm p.2.1,cu.symm (p.2.2.1,p.2.2.2))∈O}
    have h9:zD M:=by
     have h1:zD {p:{x:E // 0<=x}×E×E×E | p.1.1<1/2}:=zB (kE z7) Q
     have hP:zh (fun p:{x:E // 0<=x}×E×E×E=>D.symm p.2.1):=D.continuousOn_symm.comp_continuous (kG z6)
      (fun _=>by rw[JJ];exact xx _)
     have hI:zh (fun p:{x:E // 0<=x}×E×E×E=>cu.symm (p.2.2.1,p.2.2.2)):=cu.continuousOn_symm.comp_continuous (kF z6)
      (fun _=>by rw[Xj];exact xx _)
     exact h1.inter (hO.preimage (hP.prodMk hI))
    let h7:j≃ₜM:=
     {toFun:=fun p=>
       ⟨(⟨1-‖p.1.2.1‖,by linarith[zv.mp p.1.2.2]⟩,D p.1.1,(cu (ZP p.1.2.1)).1,(cu (ZP p.1.2.1)).2),
        ⟨by linarith[p.2.1],by
         rw[D.left_inv p.2.2.2.1,Prod.mk.eta,cu.left_inv p.2.2.2.2];exact p.2.2⟩⟩
      invFun:=fun p=>
       let u':=cu.symm (p.1.2.2.1,p.1.2.2.2)
       ⟨(D.symm p.1.2.1,⟨(1-p.1.1.1)•u'.1,by
        rw[jf,q8,q9,
         jA (by linarith[p.2.1]),zu.mp u'.2,mul_one]
        linarith[p.1.1.2]⟩),
        ⟨by rw[q9,jA (by linarith[p.2.1]),zu.mp u'.2,mul_one];linarith[p.2.1],
         by rw[ZW (by linarith[p.2.1])];exact p.2.2⟩⟩
      left_inv:=fun p=>by{apply j8;apply jb;{exact D.left_inv p.2.2.2.1};{apply j8;dsimp only;rw[Prod.mk.eta,cu.left_inv p.2.2.2.2,ql];have hX:p.1.2.1≠0:=qq.mp (zO (by norm_num) p.2.1);rw[QP hX,smul_smul,qc (qp.mpr hX),qb]}}
      right_inv:=fun p=>by{apply j8;set u':=cu.symm (p.1.2.2.1,p.1.2.2.2);have hS:‖(1-p.1.1.1)•u'.1‖=1-p.1.1.1:=by{rw[q9,jA (by linarith[p.2.1]),zu.mp u'.2,mul_one]};have hj:ZP ((1-p.1.1.1)•u'.1)=u':=ZW (by linarith[p.2.1]) u';apply jb;{apply j8;dsimp only;rw[hS];ring};{apply jb;{exact D.right_inv (by rw[JJ];exact xx _)};{dsimp only;rw[hj];have hr:=cu.right_inv (by rw[Xj];exact xx (p.1.2.2.1,p.1.2.2.2));exact jb (zA jc hr) (zA jd hr)}}}
      continuous_toFun:=by
       refine j4 ?_ _;have h1:zh (fun p:j=>(⟨1-‖p.1.2.1‖,by linarith[zv.mp p.1.2.2]⟩:{x:E // 0<=x})):=(Q.sub (z8.comp (kE (kF J)))).subtype_mk _;have h2:zh (fun p:j=>D p.1.1):=D.continuousOn.comp_continuous (kG J) (fun p=>p.2.2.2.1)
       have hj:zh (fun p:j=>ZP p.1.2.1):=
        qL.mp (Qk (kE (kF J)).continuousOn
         (fun p _=>zO (by norm_num) p.2.1))
       have hI:zh (fun p:j=>cu (ZP p.1.2.1)):=cu.continuousOn.comp_continuous hj (fun p=>p.2.2.2.2);exact h1.prodMk (h2.prodMk ((kG hI).prodMk (kF hI)))
      continuous_invFun:=by
       refine j4 ?_ _
       have h1:zh (fun p:M=>D.symm p.1.2.1):=D.continuousOn_symm.comp_continuous (kG (kF J))
        (fun _=>by rw[JJ];exact xx _)
       have h2:zh (fun p:M=>cu.symm (p.1.2.2.1,p.1.2.2.2)):=cu.continuousOn_symm.comp_continuous (kF (kF J))
        (fun _=>by rw[Xj];exact xx _)
       have h3:zh (fun p:M=>(1-p.1.1.1)•(cu.symm (p.1.2.2.1,p.1.2.2.2)).1):=(Q.sub (kE (kG J))).smul (kE h2)
       exact h1.prodMk (h3.subtype_mk _)}
    refine XO hU h9 hw (h8.trans h7) (fun u=>?_);set p:=h8 u;have hu:u.1=kH.inl p.1:=(zA j9 (h8.symm_apply_apply u)).symm;change 1-‖p.1.2.1‖=0↔Qn o vO u.1;rw[hu];constructor;{intro h0;have hv1':‖p.1.2.1‖=1:=by{linarith};let u':S2:=⟨p.1.2.1,zu.mpr hv1'⟩;have hdir':ZP p.1.2.1=u':=by{have:=ZW qM u';rw[qb] at this;exact this};refine xO ⟨p.1.1,u',rfl,fun⟨⟨θ',q'⟩,⟨_,hqi⟩,hs⟩=>p.2.2.1 ?_⟩;rw[hdir'];exact⟨(θ',q'),⟨xx _,⟨hqi.1.le,hqi.2.le⟩⟩,hs⟩};{intro hb;have hle':‖p.1.2.1‖<=1:=zv.mp p.1.2.2;have hE:¬‖p.1.2.1‖<1:=fun l4=>N p.1.1 p.1.2 l4 hb;linarith}
 | inr b=>
  rcases b with⟨z,q⟩;change ∃(U:Set (kJ o vO)) (V:Set (zk 4)) (_:zD U) (_:zD V) (hw:kH.inr (φ:=ZR o) (hφ:=ZA vO) (z,q)∈U) (e:U≃ₜV),∀u:U,(e u).1.1.ofLp 0=0↔Qn o vO u.1;have hQ:‖z.1‖<=1:=zv.mp z.2;by_cases hy:‖z.1‖<1
  . by_cases W:q.1∈Qz
    .
     let L:Set (D2×Q2):={p:D2 | ‖p.1‖<1}×ˢ{p:Q2 | p.1∈Qz}
     have ho:zD L:=(zB (z8.comp J) Q).prod
      (((zB (za.comp z7) Q).inter (zB (za.comp z6) Q)).preimage J)
     have R:∀p∈L,p∉Vh:=fun p hp hc=>by{have h1:‖p.1.1‖=1:=hc;have h2:‖p.1.1‖<1:=hp.1;linarith};let U:=kH.inr (φ:=ZR o) (hφ:=ZA vO) '' L;have hU:zD U:=kH.kZ ho R;have hw:kH.inr (φ:=ZR o) (hφ:=ZA vO) (z,q)∈U:=⟨(z,q),⟨hy,W⟩,rfl⟩;let hF:=(kH.v5 (φ:=ZR o) (hφ:=ZA vO) ho R).symm;let M:Set ({x:E // 0<=x}×E×E×E):={p | ‖(⟨p.1.1-2,p.2.1⟩:z4)‖<1/\(p.2.2.1,p.2.2.2)∈Qz}
     have hY:zh (fun p:{x:E // 0<=x}×E×E×E=>(⟨p.1.1-2,p.2.1⟩:z4)):=by
      have S:(fun p:{x:E // 0<=x}×E×E×E=>(⟨p.1.1-2,p.2.1⟩:z4))=
       fun p=>jy.symm (p.1.1-2,p.2.1):=by
       funext p;apply jz <;> simp
      rw[S];exact jy.symm.continuous.comp (((kE z7).sub Q).prodMk (kG z6))
     have h9:zD M:=(zB (z8.comp hY) Q).inter
      (((zB (za.comp z7) Q).inter (zB (za.comp z6) Q)).preimage ((kG (kF z6)).prodMk (kF (kF z6))))
     have hB:∀w:z4,‖w‖<1->0<=w.re+2:=fun w hw=>by{have h1:|w.re|<=‖w‖:=jx w;linarith[(zH.mp (h1.trans hw.le)).1]}
     let h7:L≃ₜM:=
      {toFun:=fun p=>⟨(⟨p.1.1.1.re+2,hB p.1.1.1 p.2.1⟩,p.1.1.1.im,p.1.2.1.1,p.1.2.1.2),
        ⟨by
         change ‖(⟨p.1.1.1.re+2-2,p.1.1.1.im⟩:z4)‖<1;have hc:(⟨p.1.1.1.re+2-2,p.1.1.1.im⟩:z4)=p.1.1.1:=by apply jz <;> simp
         rw[hc];exact p.2.1,p.2.2⟩⟩
       invFun:=fun p=>
        ⟨(⟨⟨p.1.1.1-2,p.1.2.1⟩,by simp[jf,q8,p.2.1.le]⟩,⟨(p.1.2.2.1,p.1.2.2.2),⟨p.2.2.1.le,p.2.2.2.le⟩⟩),⟨p.2.1,p.2.2⟩⟩
       left_inv:=fun p=>by{apply j8;apply jb;{apply j8;apply jz <;> simp};{apply j8;rfl}}
       right_inv:=fun p=>by{apply j8;apply jb;{apply j8;simp};{rfl}}
       continuous_toFun:=by{refine j4 ?_ _;have h1:zh (fun p:L=>(⟨p.1.1.1.re+2,hB p.1.1.1 p.2.1⟩:{x:E // 0<=x})):=((jt.comp (kE (kG J))).add Q).subtype_mk _;have h2:zh (fun p:L=>p.1.1.1.im):=ju.comp (kE (kG J));have h3:zh (fun p:L=>p.1.2.1.1):=kG (kE (kF J));have h4:zh (fun p:L=>p.1.2.1.2):=kF (kE (kF J));exact h1.prodMk (h2.prodMk (h3.prodMk h4))}
       continuous_invFun:=by
        refine j4 ?_ _
        exact ((hY.comp J).subtype_mk _).prodMk
         (((kG (kF (kF J))).prodMk (kF (kF (kF J)))).subtype_mk _)}
     refine XO hU h9 hw (hF.trans h7) (fun u=>?_);set p:=hF u;have hu:u.1=kH.inr p.1:=(zA j9 (hF.symm_apply_apply u)).symm;have hM:0<(h7 p).1.1.1:=by{change 0<p.1.1.1.re+2;linarith[(zH.mp ((jx p.1.1.1).trans p.2.1.le)).1]};exact⟨fun h0=>qN h0 hM.ne',fun hb=>qN (hu ▸ hb) (h5 p.1.1 p.1.2 p.2.2)⟩
    .
     have hd:q.1∈JM:=by{rw[ZT];have hZ:‖Zy q.1‖<=1/4:=(QN q.1).mp q.2;have hE:¬(‖Zy q.1‖<1/4):=fun h=>W ((Q9 q.1).mpr h);linarith};exact yA vO z q hy hd
  .
   have hi:‖z.1‖=1:=zJ hQ (qt hy);by_cases W:q.1∈Qz;{exact hn z q hi W}
   . have hd:q.1∈JM:=by
      rw[ZT];have hZ:‖Zy q.1‖<=1/4:=(QN q.1).mp q.2;have hE:¬(‖Zy q.1‖<1/4):=fun h=>W ((Q9 q.1).mpr h);linarith
     exact hl z q hi hd
end kI
end P
namespace P
namespace kH
open Set Topology
section
variable {A B:Type*} [zl A] [zl B]
 {C:Set B} {φ:C->A} {hφ:xr φ}
lemma isClosed_iff {K:Set (kH φ hφ)}:zE K↔zE (inl ⁻¹' K)/\zE (inr ⁻¹' K):=by rw[<-qP,isOpen_iff];simp[qP]
instance [zo A] [zo B]:zo (kH φ hφ):=
 ⟨by
  have b:xs (mk (φ:=φ) (hφ:=hφ)):=jU;rw[<-b.range_eq]
  exact qX continuous_mk⟩
lemma v8 [zs A][zs B][zt A][zt B](h0:zE C)(h4:zh φ)(R:∀K:Set B,zE K->zE (φ '' (j9 ⁻¹' K))):zs (kH φ hφ):=by
 have k:IsClosedMap (mk (φ:=φ) (hφ:=hφ)):=by
  intro K hK;rw[isClosed_iff];have hI:zE (Sum.inl ⁻¹' K):=hK.preimage _root_.continuous_inl;have hH:zE (Sum.inr ⁻¹' K):=hK.preimage _root_.continuous_inr;constructor
  .
   have i:inl (φ:=φ) (hφ:=hφ) ⁻¹' (mk '' K)=
    (Sum.inl ⁻¹' K) ∪ (φ '' (j9 ⁻¹' (Sum.inr ⁻¹' K))):=by
    ext a;constructor
    . rintro⟨x,h9,O⟩
      cases x with
      | inl a'=>
       have:a'=a:=kU O
       subst this;exact xO h9
      | inr b=>obtain⟨W,h3⟩:=(kT b a).mp O;exact xP ⟨⟨b,W⟩,h9,h3⟩
    {rintro (ha | ⟨⟨b,W⟩,hN,rfl⟩);{exact⟨Sum.inl a,ha,rfl⟩};{exact⟨Sum.inr b,hN,v9 ⟨b,W⟩⟩}}
   rw[i];exact hI.union (R _ hH)
  .
   have i:inr (φ:=φ) (hφ:=hφ) ⁻¹' (mk '' K)=
    (Sum.inr ⁻¹' K) ∪ (j9 '' (φ ⁻¹' (Sum.inl ⁻¹' K))):=by
    ext b;constructor
    . rintro⟨x,h9,O⟩
      cases x with
      | inr b'=>
       have:b'=b:=kV O
       subst this;exact xO h9
      | inl a=>obtain⟨W,h3⟩:=(kT b a).mp O.symm;exact xP ⟨⟨b,W⟩,by rwa[xB,h3],rfl⟩
    {rintro (S | ⟨⟨b',hs⟩,hO,rfl⟩);{exact⟨Sum.inr b,S,rfl⟩};{exact⟨Sum.inl (φ ⟨b',hs⟩),hO,(v9 ⟨b',hs⟩).symm⟩}}
   rw[i];exact hH.union (h0.isClosedEmbedding_subtypeVal.isClosedMap _ (hI.preimage h4))
 have e:∀w:kH φ hφ,zE (mk ⁻¹' {w}):=by
  intro w;obtain⟨x,rfl⟩:=jU w
  cases x with
  | inl a=>
   rw[isClosed_sum_iff];constructor
   . have i:Sum.inl ⁻¹' (mk (φ:=φ) (hφ:=hφ) ⁻¹' {inl a})={a}:=by
      ext a';change inl (φ:=φ) (hφ:=hφ) a'=inl a↔a'=a;exact kU.eq_iff
     change zE (Sum.inl ⁻¹' (mk (φ:=φ) (hφ:=hφ) ⁻¹' {inl a}));rw[i];exact isClosed_singleton
   . by_cases ha:∃c:C,φ c=a;{rcases ha with⟨c,rfl⟩;have i:Sum.inr ⁻¹' (mk (φ:=φ) (hφ:=hφ) ⁻¹' {inl (φ c)})={c.1}:=by{ext b;simp only[xB,xE];change inr (φ:=φ) (hφ:=hφ) b=inl (φ c)↔b=c.1;rw[kT];constructor;{rintro⟨S,h⟩;exact zA j9 (hφ h)};{rintro rfl;exact⟨c.2,rfl⟩}};change zE (Sum.inr ⁻¹' (mk (φ:=φ) (hφ:=hφ) ⁻¹' {inl (φ c)}));rw[i];exact isClosed_singleton}
     . have i:Sum.inr ⁻¹' (mk (φ:=φ) (hφ:=hφ) ⁻¹' {inl a})=∅:=by
        ext b;simp only[xB,xE,mem_empty_iff_false,iff_false];change ¬(inr (φ:=φ) (hφ:=hφ) b=inl a);rw[kT];rintro⟨S,h⟩;exact ha ⟨⟨b,S⟩,h⟩
       change zE (Sum.inr ⁻¹' (mk (φ:=φ) (hφ:=hφ) ⁻¹' {inl a}));rw[i];exact isClosed_empty
  | inr b=>
   rw[isClosed_sum_iff];constructor
   . by_cases S:b∈C
     . have i:Sum.inl ⁻¹' (mk (φ:=φ) (hφ:=hφ) ⁻¹' {inr b})={φ ⟨b,S⟩}:=by
        ext a;simp only[xB,xE];change inl (φ:=φ) (hφ:=hφ) a=inr b↔a=φ ⟨b,S⟩;rw[j1,kT];exact⟨fun⟨_,h⟩=>h.symm,fun h=>⟨S,h.symm⟩⟩
       change zE (Sum.inl ⁻¹' (mk (φ:=φ) (hφ:=hφ) ⁻¹' {inr b}));rw[i];exact isClosed_singleton
     . have i:Sum.inl ⁻¹' (mk (φ:=φ) (hφ:=hφ) ⁻¹' {inr b})=∅:=by
        ext a;simp only[xB,xE,mem_empty_iff_false,iff_false];change ¬(inl (φ:=φ) (hφ:=hφ) a=inr b);rw[j1,kT];rintro⟨h,_⟩;exact S h
       change zE (Sum.inl ⁻¹' (mk (φ:=φ) (hφ:=hφ) ⁻¹' {inr b}));rw[i];exact isClosed_empty
   . have i:Sum.inr ⁻¹' (mk (φ:=φ) (hφ:=hφ) ⁻¹' {inr b})={b}:=by
      ext b';change inr (φ:=φ) (hφ:=hφ) b'=inr b↔b'=b;exact kV.eq_iff
     change zE (Sum.inr ⁻¹' (mk (φ:=φ) (hφ:=hφ) ⁻¹' {inr b}));rw[i];exact isClosed_singleton
 refine⟨fun v t hM=>?_⟩;have hc:Disjoint (mk (φ:=φ) (hφ:=hφ) ⁻¹' {v}) (mk ⁻¹' {t}):=xH.mpr fun x h1 h2=>hM (h1.symm.trans h2);have hr:Disjoint (Sum.inl ⁻¹' (mk (φ:=φ) (hφ:=hφ) ⁻¹' {v})) (Sum.inl ⁻¹' (mk (φ:=φ) (hφ:=hφ) ⁻¹' {t})):=xH.mpr fun a h1 h2=>xH.mp hc h1 h2;have hq:Disjoint (Sum.inr ⁻¹' (mk (φ:=φ) (hφ:=hφ) ⁻¹' {v})) (Sum.inr ⁻¹' (mk (φ:=φ) (hφ:=hφ) ⁻¹' {t})):=xH.mpr fun b h1 h2=>xH.mp hc h1 h2;obtain⟨hh,hg,hy,hw,h8,h7,hn⟩:=normal_separation ((e v).preimage _root_.continuous_inl) ((e t).preimage _root_.continuous_inl) hr;obtain⟨hf,hd,hv,hu,h6,h5,hm⟩:=normal_separation ((e v).preimage _root_.continuous_inr) ((e t).preimage _root_.continuous_inr) hq;let L:Set (A ⊕ B):=(Sum.inl '' hh) ∪ (Sum.inr '' hf);let D:Set (A ⊕ B):=(Sum.inl '' hg) ∪ (Sum.inr '' hd)
 have hG:zD L:=by
  rw[isOpen_sum_iff];refine⟨?_,?_⟩
  . convert hy using 1;ext a;simp[L]
  . convert hv using 1;ext b;simp[L]
 have hF:zD D:=by
  rw[isOpen_sum_iff];refine⟨?_,?_⟩
  . convert hw using 1;ext a;simp[D]
  . convert hu using 1;ext b;simp[D]
 have hl:mk (φ:=φ) (hφ:=hφ) ⁻¹' {v}⊆L:=fun x hx=>by
  cases x with
  | inl a=>exact xO ⟨a,h8 hx,rfl⟩
  | inr b=>exact xP ⟨b,h6 hx,rfl⟩
 have hk:mk (φ:=φ) (hφ:=hφ) ⁻¹' {t}⊆D:=fun x hx=>by
  cases x with
  | inl a=>exact xO ⟨a,h7 hx,rfl⟩
  | inr b=>exact xP ⟨b,h5 hx,rfl⟩
 have ht:Disjoint L D:=xH.mpr fun x N M=>by
  cases x with
  | inl a=>have hE:a∈hh:=by{rcases N with⟨_,h,j⟩ | ⟨_,_,j⟩;exact Sum.inl.inj j ▸ h;cases j};have hD:a∈hg:=by{rcases M with⟨_,h,j⟩ | ⟨_,_,j⟩;exact Sum.inl.inj j ▸ h;cases j};exact xH.mp hn hE hD
  | inr b=>have hC:b∈hf:=by{rcases N with⟨_,_,j⟩ | ⟨_,h,j⟩;cases j;exact Sum.inr.inj j ▸ h};have hB:b∈hd:=by{rcases M with⟨_,_,j⟩ | ⟨_,h,j⟩;cases j;exact Sum.inr.inj j ▸ h};exact xH.mp hm hC hB
 let hL:Set (kH φ hφ):=(mk '' Lᶜ)ᶜ;let hJ:Set (kH φ hφ):=(mk '' Dᶜ)ᶜ;refine⟨hL,hJ,(k _ hG.isClosed_compl).isOpen_compl,(k _ hF.isClosed_compl).isOpen_compl,?_,?_,?_⟩;{rintro⟨x,hj,hp⟩;exact hj (hl hp)};{rintro⟨x,hi,ho⟩;exact hi (hk ho)};{refine xH.mpr fun w hA hz=>?_;obtain⟨x,rfl⟩:=jU w;have N:x∈L:=by{by_contra h;exact hA ⟨x,h,rfl⟩};have M:x∈D:=by{by_contra h;exact hz ⟨x,h,rfl⟩};exact xH.mp ht N M}
end
end kH
end P
namespace P
open Set Topology kI
open scoped unitInterval
abbrev Jo:Type:=AddCircle (400:E)
def Xk:Q6:=⟨(0,0),by simp[gm]⟩
def ZG:Jo≃ₜCircle:=
 AddCircle.homeomorphCircle (show (400:E)≠0 by norm_num)
inductive kQ
 | px | nx | py | ny | pz | nz
 deriving DecidableEq,Repr
namespace kQ
def vec:kQ->z5×z5×z5
 | px=>(1,0,0) | nx=>(-1,0,0)
 | py=>(0,1,0) | ny=>(0,-1,0)
 | pz=>(0,0,1) | nz=>(0,0,-1)
def vl (d:kQ):E×E×E:=((d.vec.1:E),(d.vec.2.1:E),(d.vec.2.2:E))
def neg:kQ->kQ
 | px=>nx | nx=>px | py=>ny | ny=>py | pz=>nz | nz=>pz
def dot (a b:kQ):z5:=
 a.vec.1*b.vec.1+a.vec.2.1*b.vec.2.1+a.vec.2.2*b.vec.2.2
def transport (c b n:kQ):kQ:=
 if c==b then n else if n==b then c.neg else if n==c.neg then n else if n==b.neg then c else n
def stepNat (d:kQ)(vt vy vz:T):T×T×T:=
 match d with
 | .px=>(vt+1,vy,vz)
 | .nx=>(vt-1,vy,vz)
 | .py=>(vt,vy+1,vz)
 | .ny=>(vt,vy-1,vz)
 | .pz=>(vt,vy,vz+1)
 | .nz=>(vt,vy,vz-1)
def nonNegDot (a b:kQ):Bool:=a != b.neg
def ortho (a b:kQ):Bool:=a != b&&a != b.neg
def vg (b:Fin 3)(d:kQ):T:=
 match b,d with
 | 0,.px=>1 | 0,.nx=>2
 | 1,.py=>1 | 1,.ny=>2
 | 2,.pz=>1 | 2,.nz=>2
 | _,_=>0
def vm (d:kQ)(v:E×E×E):E:=(d.vec.1:E)*v.1+(d.vec.2.1:E)*v.2.1+(d.vec.2.2:E)*v.2.2
def vk (c:E)(d:kQ):E×E×E:=(c*(d.vec.1:E),c*(d.vec.2.1:E),c*(d.vec.2.2:E))
def vn (b:Fin 3)(v:E×E×E):E:=
 match b with
 | 0=>v.1
 | 1=>v.2.1
 | 2=>v.2.2
end kQ
def WR:List (kQ×T×Fin 5):=[(.px,10,0),(.ny,2,0),(.px,2,0),(.px,2,1),(.ny,2,1),(.px,2,1),(.pz,2,1),(.px,4,1),(.py,4,1),(.px,4,1),(.nz,2,1),(.px,18,1),(.py,2,1),(.px,2,1),(.px,2,2),(.py,2,2),(.px,2,2),(.pz,2,2),(.px,4,2)]
def WQ:List (kQ×T×Fin 5):=[(.ny,4,2),(.px,4,2),(.nz,2,2),(.px,2,2),(.py,8,2),(.px,8,2),(.pz,2,2),(.px,2,2),(.py,2,2),(.nz,2,2),(.px,2,2),(.ny,2,2),(.px,28,2),(.ny,2,2),(.px,2,2)]
def WP:List (kQ×T×Fin 5):=[(.px,2,3),(.ny,2,3),(.px,2,3),(.pz,2,3),(.px,4,3),(.ny,4,3),(.px,4,3),(.nz,2,3),(.px,2,3),(.py,2,3),(.px,2,3),(.px,2,1),(.py,2,1),(.px,2,1),(.py,4,1),(.nx,16,1),(.pz,2,1),(.nx,4,1),(.ny,4,1),(.nx,4,1),(.nz,2,1)]
def WO:List (kQ×T×Fin 5):=[(.nx,36,1),(.ny,8,1)]
def WN:List (kQ×T×Fin 5):=[(.nx,30,1),(.ny,2,1),(.nx,2,1),(.nx,2,4),(.ny,2,4),(.nx,18,4),(.py,4,4),(.pz,2,4),(.px,4,4),(.py,4,4)]
def WM:List (kQ×T×Fin 5):=[(.px,4,4),(.nz,2,4),(.px,2,4),(.ny,2,4),(.px,2,4),(.px,2,0),(.ny,2,0),(.px,2,0),(.pz,2,0),(.px,4,0),(.ny,4,0),(.px,4,0),(.nz,2,0),(.px,30,0),(.py,8,0),(.px,2,0)]
structure kO where
 idx:T
 vt:T
 vy:T
 vz:T
 vI:kQ
 vH:kQ
 vJ:kQ
 vK:kQ
 vL:kQ
 vM:kQ
 gen:Fin 5
 deriving DecidableEq,Repr
structure kP where
 idx:T
 vt:T
 vy:T
 vz:T
 d:kQ
 n1:kQ
 n2:kQ
 deriving DecidableEq,Repr
def kP.beq (a b:kP):Bool:=(a.idx==b.idx)&&(a.vt==b.vt)&&(a.vy==b.vy)&&(a.vz==b.vz) && (a.d==b.d)&&(a.n1==b.n1)&&(a.n2==b.n2)
lemma kP.vw {a b:kP}(h:a.beq b=true):a=b:=by cases a;cases b;simp only[kP.beq,jV,zZ] at h;rcases h with⟨⟨⟨⟨⟨⟨v,t⟩,k⟩,j⟩,i⟩,e⟩,c⟩;subst v;subst t;subst k;subst j;subst i;subst e;subst c;rfl
def WZ (vH:kQ)(b:kP):kP:=
 let vL:=kQ.transport b.d vH b.n1;let vM:=kQ.transport b.d vH b.n2;let (vt',vy',vz'):=kQ.stepNat vH b.vt b.vy b.vz
 ⟨b.idx+1,vt',vy',vz',vH,vL,vM⟩
def Yb (vH:kQ)(g:Fin 5)(b:kP):kO:=
 ⟨b.idx,b.vt,b.vy,b.vz,b.d,vH,b.n1,b.n2,kQ.transport b.d vH b.n1,kQ.transport b.d vH b.n2,g⟩
def yp (vH:kQ)(g:Fin 5):T->kP->List kO×kP
 | 0,st=>([],st)
 | n+1,st=>
  let b:=Yb vH g st;let (tail,final):=yp vH g n (WZ vH st)
  (b :: tail,final)
def XW:List (kQ×T×Fin 5)->kP->List kO×kP
 | [],st=>([],st)
 | (vH,n,g) :: rest,st=>
  let (blks,st1):=yp vH g n st;let (tail,st2):=XW rest st1
  (blks ++ tail,st2)
def K1:kP:=⟨0,0,12,4,.px,.py,.pz⟩
def yU:kP:=⟨70,52,16,6,.px,.py,.pz⟩
def yT:kP:=⟨142,100,18,4,.px,.nz,.py⟩
def yS:kP:=⟨212,96,16,4,.nz,.px,.ny⟩
def yR:kP:=⟨256,60,8,4,.ny,.nz,.px⟩
def yQ:kP:=⟨326,12,12,6,.py,.nx,.pz⟩
def XC:kP:=⟨400,64,12,4,.px,.py,.pz⟩
def Xe:List kO:=(XW WR K1).1
def Xd:List kO:=(XW WQ yU).1
def Xc:List kO:=(XW WP yT).1
def K2:List kO:=(XW WO yS).1
def Xb:List kO:=(XW WN yR).1
def Xa:List kO:=(XW WM yQ).1
lemma WX:Xe.length=70:=by decide
lemma WW:Xd.length=72:=by decide
lemma WV:Xc.length=70:=by decide
lemma WU:K2.length=44:=by decide
lemma WT:Xb.length=70:=by decide
lemma WS:Xa.length=74:=by decide
def ZZ:List kO:=
 Xe ++ Xd ++ Xc ++ K2 ++ Xb ++ Xa
lemma QX:ZZ.length=400:=by simp[ZZ,WX,WW,WV,WU,WT,WS]
def Zw (i:Fin 400):kO:=
 ZZ[i.1]'(by rw[QX];exact i.2)
def Qh (b:kO):Bool:=
 kQ.nonNegDot b.vI b.vH &&
 kQ.ortho b.vI b.vJ&&kQ.ortho b.vI b.vK&&kQ.ortho b.vJ b.vK &&
 (b.vL==kQ.transport b.vI b.vH b.vJ) &&
 (b.vM==kQ.transport b.vI b.vH b.vK) &&
 kQ.ortho b.vH b.vL&&kQ.ortho b.vH b.vM&&kQ.ortho b.vL b.vM &&
 (1<=b.vt||b.vH != .nx) &&
 (4<=b.vy)&&(b.vy<=22)&&(4<=b.vz)&&(b.vz<=6)
def JH (b:kO):kP:=⟨b.idx,b.vt,b.vy,b.vz,b.vI,b.vJ,b.vK⟩
def QT (b:kO):kP:=
 let (vt',vy',vz'):=kQ.stepNat b.vH b.vt b.vy b.vz
 ⟨b.idx+1,vt',vy',vz',b.vH,b.vL,b.vM⟩
def QB (e c:kP):List kO->Bool
 | []=>e.beq c
 | b :: rest=>
  Qh b&&(JH b).beq e&&QB (QT b) c rest
lemma Y5:QB K1 yU Xe=true:=by decide
lemma Y4:QB yU yT Xd=true:=by decide
lemma Y3:QB yT yS Xc=true:=by decide
lemma Y2:QB yS yR K2=true:=by decide
lemma Y1:QB yR yQ Xb=true:=by decide
lemma Y0:QB yQ XC Xa=true:=by decide
lemma Xz {c i h:kP}{j k:List kO}(e:QB c i j=true)(t:QB i h k=true):QB c h (j ++ k)=true:=by
 induction j generalizing c with
 | nil=>simp only[QB] at e;rw[kP.vw e];exact t
 | cons b rest ih=>simp only[List.cons_append,QB,jV] at e ⊢;exact⟨e.1,ih e.2⟩
lemma Xy:QB K1 XC ZZ=true:=by
 unfold ZZ
 exact Xz
  (Xz (Xz (Xz (Xz Y5 Y4) Y3) Y2) Y1)
  Y0
lemma wO {e c:kP}{L:List kO}(h:QB e c L=true):∀b∈L,Qh b=true:=by
 induction L generalizing e with
 | nil=>intro b k;cases k
 | cons b rest ih=>simp only[QB,jV] at h;intro x j;rcases xb.mp j with rfl | i;{exact h.1.1};{exact ih h.2 x i}
lemma W5 {c i:kP}{L:List kO}(h:QB c i L=true)(k:T)(t:k<L.length):(L[k]'t).idx=c.idx+k:=by
 induction L generalizing c k with
 | nil=>cases t
 | cons b rest ih=>
  simp only[QB,jV] at h;have v:JH b=c:=kP.vw h.1.2;have e:b.idx=c.idx:=zA kP.idx v
  cases k with
  | zero=>simpa using e
  | succ k'=>have hk':k'<rest.length:=Nat.lt_of_succ_lt_succ t;have j:=ih h.2 k' hk';simp only[List.getElem_cons_succ,QT,e] at j ⊢;omega
lemma W6 {i e:kP}{L:List kO}(h:QB i e L=true)(k:T)(c:k+1<L.length):JH (L[k+1]'c)=QT (L[k]'(Nat.lt_of_succ_lt c)):=by
 induction L generalizing i k with
 | nil=>cases c
 | cons b rest ih=>
  simp only[QB,jV] at h
  cases k with
  | zero=>
   cases rest with
   | nil=>simp at c
   | cons b2 rest2=>simp only[QB,jV] at h;exact kP.vw h.2.1.2
  | succ k'=>exact ih h.2 k' (Nat.lt_of_succ_lt_succ c)
lemma gS {i e:kP}{L:List kO}(h:QB i e L=true)(c:0<L.length):JH (L[0]'c)=i:=by
 cases L with
 | nil=>cases c
 | cons b rest=>simp only[QB,jV] at h;exact kP.vw h.1.2
lemma gR {i c:kP}{L:List kO}(h:QB i c L=true)(e:0<L.length):QT (L[L.length-1]'(Nat.sub_lt e Nat.one_pos))=c:=by
 induction L generalizing i with
 | nil=>cases e
 | cons b rest ih=>
  simp only[QB,jV] at h
  cases rest with
  | nil=>simp only[QB] at h;exact kP.vw h.2
  | cons b2 rest2=>simpa using ih h.2 (by simp)
lemma ZU (i:Fin 400):Qh (Zw i)=true:=
 wO Xy (Zw i) (List.getElem_mem _)
lemma yG (i:Fin 400):(Zw i).idx=i.1:=by have h:=W5 Xy i.1 (by rw[QX];exact i.2);simpa[Zw,K1] using h
lemma Vu (i:Fin 400)(b:i.1+1<400):JH (Zw ⟨i.1+1,b⟩)=QT (Zw i):=
 W6 Xy i.1 (by rw[QX];exact b)
lemma V4:JH (Zw 0)=K1:=
 gS Xy (by rw[QX];decide)
lemma V5:QT (Zw ⟨399,by omega⟩)=XC:=by have h:=gR Xy (by rw[QX];decide);have b:ZZ.length-1=399:=by{rw[QX]};simpa[Zw,b] using h
def ZI (b:kO)(c:Fin 3)(v:T):T×T:=
 let base:=8*v+8
 if b.vI==b.vH then
  if kQ.vg c b.vI != 0 then (base-4,base+4) else (base-3,base+3)
 else
  match kQ.vg c b.vI,kQ.vg c b.vH with
  | 1,_=>(base-4,base+3)
  | 2,_=>(base-3,base+4)
  | _,1=>(base-3,base+4)
  | _,2=>(base-4,base+3)
  | _,_=>(base-3,base+3)
def Kz (c b:kO):Bool:=
 let (y1L,y1H):=ZI c 1 c.vy;let (y2L,y2H):=ZI b 1 b.vy
 if y1H+1<=y2L||y2H+1<=y1L then true
 else
  let (z1L,z1H):=ZI c 2 c.vz;let (z2L,z2H):=ZI b 2 b.vz
  if z1H+1<=z2L||z2H+1<=z1L then true
  else
   let (t1L,t1H):=ZI c 0 (c.vt % 64);let (t2L,t2H):=ZI b 0 (b.vt % 64)
   (t1H+1<=t2L||t2H+1<=t1L) &&
   (t1H+1<=t2L+512||t2H+513<=t1L) &&
   (t1H+513<=t2L||t2H+1<=t1L+512)
def wK (i j:T):T:=
 let d:=if i<=j then j-i else i-j
 min d (400-d)
def XD (t:T):List kO:=(Xe.filter fun b=>b.vt % 64==t) ++(Xd.filter fun b=>b.vt % 64==t) ++(Xc.filter fun b=>b.vt % 64==t) ++(K2.filter fun b=>b.vt % 64==t) ++(Xb.filter fun b=>b.vt % 64==t) ++(Xa.filter fun b=>b.vt % 64==t)
def XN (t:T):Bool:=
 let b:=XD ((t+63) % 64) ++ XD t ++ XD ((t+1) % 64)
 (XD t).all fun e=>
  b.all fun c=>
   if wK e.idx c.idx>=2 then Kz e c else true
lemma gd:(kk 16).all (fun k=>XN k)=true:=by decide
lemma gc:(kk 16).all (fun k=>XN (k+16))=true:=by decide
lemma gb:(kk 16).all (fun k=>XN (k+32))=true:=by decide
lemma ga:(kk 16).all (fun k=>XN (k+48))=true:=by decide
lemma yZ (t:T)(c:t<64):XN t=true:=by by_cases b:t<16;{have h:=x5.mp gd t (x9.mpr b);exact h};{by_cases i:t<32;{have h:=x5.mp gc (t-16) (x9.mpr (by omega));rwa[xi (by omega)] at h};{by_cases e:t<48;{have h:=x5.mp gb (t-32) (x9.mpr (by omega));rwa[xi (by omega)] at h};{have h:=x5.mp ga (t-48) (x9.mpr (by omega));rwa[xi (by omega)] at h}}}
lemma XZ (b:kO)(t:T):b∈XD t↔b∈ZZ/\b.vt % 64=t:=by
 simp only[XD,ZZ,xa,List.mem_filter,zZ]
 tauto
lemma Ql (b:kO)(c:Fin 3)(v:T):8*v+4<=(ZI b c v).1/\(ZI b c v).2<=8*v+12:=by
 unfold ZI;dsimp only;split_ifs;{dsimp only;omega};{dsimp only;omega}
 . split <;> dsimp only <;> omega
lemma yf (i j:Fin 400)(h:wK i.1 j.1>=2):Kz (Zw i) (Zw j)=true:=by
 set k:=Zw i;set c:=Zw j;have O:k∈ZZ:=List.getElem_mem _;have t:c∈ZZ:=List.getElem_mem _;set b:=k.vt % 64;set v:=c.vt % 64;have N:b<64:=xg _ (by omega);have W:v<64:=xg _ (by omega);by_cases w:v=(b+63) % 64\/v=b\/v=(b+1) % 64;{have D:=yZ b N;unfold XN at D;have M:k∈XD b:=(XZ k b).mpr ⟨O,rfl⟩;have L:c∈XD ((b+63) % 64) ++ XD b ++ XD ((b+1) % 64):=by{rcases w with e | e | e;{exact List.mem_append_left _ (List.mem_append_left _ ((XZ c _).mpr ⟨t,e⟩))};{exact List.mem_append_left _ (List.mem_append_right _ ((XZ c _).mpr ⟨t,e⟩))};{exact List.mem_append_right _ ((XZ c _).mpr ⟨t,e⟩)}};have S:=x5.mp D k M;have R:=x5.mp S c L;rw[yG i,yG j] at R;simpa[h] using R}
 .
  unfold Kz;dsimp only;split_ifs with hy hz;{rfl};{rfl};{have h3:=Ql k 0 (k.vt % 64);have h0:=Ql c 0 (c.vt % 64);simp only[jV,jW,q5];refine⟨⟨?_,?_⟩,?_⟩ <;> omega}
def Jp (p:E×E):QZ:=
 let b:=p.1^2+p.2^2
 jR 2 ![2*p.1/(b+1),2*p.2/(b+1),(b-1)/(b+1)]
lemma g5 (p:E×E):‖Jp p‖=1:=by have c:p.1^2+p.2^2+1≠0:=by{positivity};rw[jL];have b:∑ i:Fin 3,‖(Jp p).ofLp i‖^2=1:=by{rw[xq];simp only[Jp,jB,qn,jm,jn,jo,jp,jq];field_simp;ring};rw[b,jG]
lemma Kd (p:E×E):(Jp p).ofLp 2<1:=by have b:0<p.1^2+p.2^2+1:=by{positivity};simp only[Jp,jo,jq,jp];rw[div_lt_one b];linarith
def wn:E×E≃ₜ{u:S2 | u.1.ofLp 2<1} where
 toFun p:=⟨⟨Jp p,zu.mpr (g5 p)⟩,Kd p⟩
 invFun u:=(u.1.1.ofLp 0/(1-u.1.1.ofLp 2),u.1.1.ofLp 1/(1-u.1.1.ofLp 2))
 left_inv p:=by{have h:p.1^2+p.2^2+1≠0:=by{positivity};ext <;> simp only[Jp,jm,jn,jo,jq,jp] <;> field_simp <;> ring}
 right_inv u:=by
  have t:1-u.1.1.ofLp 2≠0:=sub_ne_zero.mpr (ne_of_gt u.2);have e:(u.1.1.ofLp 0)^2+(u.1.1.ofLp 1)^2+(u.1.1.ofLp 2)^2=1:=by{have D:‖u.1.1‖=1:=zu.mp u.1.2;have k:‖u.1.1‖^2=1:=by{rw[D];norm_num};rw[jM,xq] at k;simpa only [jB,qn] using k}
  have c:(u.1.1.ofLp 0/(1-u.1.1.ofLp 2))^2 +
   (u.1.1.ofLp 1/(1-u.1.1.ofLp 2))^2+1=2/(1-u.1.1.ofLp 2):=by
   field_simp;nlinarith[e]
  ext i;fin_cases i;{change 2*(u.1.1.ofLp 0/(1-u.1.1.ofLp 2))/_=u.1.1.ofLp 0;rw[c];field_simp};{change 2*(u.1.1.ofLp 1/(1-u.1.1.ofLp 2))/_=u.1.1.ofLp 1;rw[c];field_simp}
  . change ((u.1.1.ofLp 0/(1-u.1.1.ofLp 2))^2 +(u.1.1.ofLp 1/(1-u.1.1.ofLp 2))^2-1)/_=u.1.1.ofLp 2
    have v:(u.1.1.ofLp 0/(1-u.1.1.ofLp 2))^2 +(u.1.1.ofLp 1/(1-u.1.1.ofLp 2))^2-1=
     2*u.1.1.ofLp 2/(1-u.1.1.ofLp 2):=by
     field_simp;nlinarith[e]
    rw[c,v];field_simp
 continuous_toFun:=by
  refine j4 (j4 ?_ _) _
  have w:zh (fun p:E×E=>![2*p.1/(p.1^2+p.2^2+1),2*p.2/(p.1^2+p.2^2+1),
   (p.1^2+p.2^2-1)/(p.1^2+p.2^2+1)]):=by
   rw[zb];intro i;have h:∀p:E×E,p.1^2+p.2^2+1≠0:=fun p=>by positivity
   fin_cases i;{change zh (fun p:E×E=>2*p.1/(p.1^2+p.2^2+1));exact (Q.mul z7).div (by fun_prop) h};{change zh (fun p:E×E=>2*p.2/(p.1^2+p.2^2+1));exact (Q.mul z6).div (by fun_prop) h};{change zh (fun p:E×E=>(p.1^2+p.2^2-1)/(p.1^2+p.2^2+1));exact (by fun_prop:zh fun p:E×E=>p.1^2+p.2^2-1).div (by fun_prop) h}
  exact (jK (Fin 3) E).symm.continuous.comp w
 continuous_invFun:=by{have t:∀u:{u:S2 | u.1.ofLp 2<1},1-u.1.1.ofLp 2≠0:=fun u=>sub_ne_zero.mpr (ne_of_gt u.2);have b:∀j:Fin 3,zh (fun u:{u:S2 | u.1.ofLp 2<1}=>u.1.1.ofLp j):=fun j=>(jJ j).continuous.comp (kE J);exact j5 ((b 0).div (Q.sub (b 2)) t) ((b 1).div (Q.sub (b 2)) t)}
def ZH (p:E×E):S2:=(wn p).1
lemma ZD:Topology.IsOpenEmbedding ZH:=by have b:zD {u:S2 | u.1.ofLp 2<1}:=zB ((jJ (2:Fin 3)).continuous.comp J) Q;exact b.isOpenEmbedding_subtypeVal.comp wn.isOpenEmbedding
abbrev R3:Type:=E×E×E
def Q3 (a b:R3):R3:=(a.1+b.1,a.2.1+b.2.1,a.2.2+b.2.2)
def Qe (a b:R3):R3:=(a.1-b.1,a.2.1-b.2.1,a.2.2-b.2.2)
def K5:List kQ:=[.px,.nx,.py,.ny,.pz,.nz]
lemma Jx (d:kQ):d∈K5:=by cases d <;> simp[K5]
lemma kQ.turn_cases {j i n1 n2:kQ}(v:j.nonNegDot i=true)(w:j≠i)(M:j.ortho n1=true)(L:j.ortho n2=true)(D:n1.ortho n2=true):i=n1\/i=n1.neg\/i=n2\/i=n2.neg:=by
 have t:K5.all (fun a=>K5.all (fun b=>K5.all (fun c=>K5.all (fun e=>!(a.nonNegDot b&&(a != b)&&a.ortho c&&a.ortho e&&c.ortho e) ||
  (b==c||b==c.neg||b==e||b==e.neg)))))=true:=by decide
 have h:=x5.mp (x5.mp (x5.mp (x5.mp t j (Jx j)) i (Jx i)) n1 (Jx n1)) n2 (Jx n2);have k:(j != i)=true:=bne_iff_ne.mpr w;simp only[v,k,M,L,D,x4,xT,Bool.false_or,jW,zZ] at h
 tauto
lemma kQ.dot_self (a:kQ):a.dot a=1:=by cases a <;> rfl
lemma kQ.dot_neg (a:kQ):a.dot a.neg=-1:=by cases a <;> rfl
lemma kQ.vj {a b:kQ}(h:a.ortho b=true):a.dot b=0:=by cases a <;> cases b <;> simp_all [kQ.ortho,kQ.neg,kQ.dot,kQ.vec]
lemma kQ.vh {a b:kQ}(h:a.ortho b=true):b.ortho a=true:=by cases a <;> cases b <;> simp_all [kQ.ortho,kQ.neg]
lemma kQ.vi {a b:kQ}(h:a.ortho b=true):a.ortho b.neg=true:=by cases a <;> cases b <;> simp_all [kQ.ortho,kQ.neg]
lemma kQ.vb (a:kQ):a.vm a.vl=1:=by cases a <;> simp[kQ.vm,kQ.vl,kQ.vec]
lemma kQ.va {a b:kQ}(h:a.ortho b=true):a.vm b.vl=0:=by cases a <;> cases b <;> simp_all [kQ.ortho,kQ.neg,kQ.vm,kQ.vl,kQ.vec]
lemma kQ.vc (a b:kQ)(c:E):a.vm (kQ.vk c b)=c*a.vm b.vl:=by simp only[kQ.vm,kQ.vk,kQ.vl];ring
lemma kQ.vd (a:kQ)(x y:R3):a.vm (Q3 x y)=a.vm x+a.vm y:=by simp only[kQ.vm,Q3];ring
lemma kQ.rsmul_neg_dir (c:E)(a:kQ):kQ.vk c a.neg=kQ.vk (-c) a:=by cases a <;> simp[kQ.vk,kQ.neg,kQ.vec]
lemma kQ.ve (b:Fin 3)(c:E)(d:kQ):kQ.vn b (kQ.vk c d)=match kQ.vg b d with | 1=>c | 2=>-c | _=>0:=by fin_cases b <;> cases d <;> simp[kQ.vn,kQ.vk,kQ.vg,kQ.vec]
lemma kQ.rcomp_r3Add (b:Fin 3)(x y:R3):kQ.vn b (Q3 x y)=kQ.vn b x+kQ.vn b y:=by fin_cases b <;> rfl
lemma kQ.vf {c:Fin 3}{a b:kQ}(h:a.ortho b=true)(e:kQ.vg c a≠0):kQ.vg c b=0:=by fin_cases c <;> cases a <;> cases b <;> simp_all [kQ.ortho,kQ.neg,kQ.vg]
lemma kQ.basis_decomp {e n1 n2:kQ}(S:e.ortho n1=true)(R:e.ortho n2=true)(O:n1.ortho n2=true)(x:R3):x=Q3 (kQ.vk (e.vm x) e) (Q3 (kQ.vk (n1.vm x) n1) (kQ.vk (n2.vm x) n2)):=by
 have t:K5.all (fun a=>K5.all (fun b=>K5.all (fun c=>!(a.ortho b&&a.ortho c&&b.ortho c) || (a.vec.1*a.vec.1+b.vec.1*b.vec.1+c.vec.1*c.vec.1==1 && a.vec.2.1*a.vec.2.1+b.vec.2.1*b.vec.2.1+c.vec.2.1*c.vec.2.1==1 && a.vec.2.2*a.vec.2.2+b.vec.2.2*b.vec.2.2+c.vec.2.2*c.vec.2.2==1 && a.vec.1*a.vec.2.1+b.vec.1*b.vec.2.1+c.vec.1*c.vec.2.1==0 && a.vec.1*a.vec.2.2+b.vec.1*b.vec.2.2+c.vec.1*c.vec.2.2==0 &&
  a.vec.2.1*a.vec.2.2+b.vec.2.1*b.vec.2.2+c.vec.2.1*c.vec.2.2==0))))=true:=by
  decide
 have h:=x5.mp (x5.mp (x5.mp t e (Jx e)) n1 (Jx n1)) n2 (Jx n2);simp only[S,R,O,x4,xT,Bool.false_or,jV,zZ] at h;rcases h with⟨⟨⟨⟨⟨N,D⟩,v⟩,M⟩,L⟩,w⟩;have h11':(e.vec.1:E)*e.vec.1+n1.vec.1*n1.vec.1+n2.vec.1*n2.vec.1=1:=by{exact_mod_cast N};have h22':(e.vec.2.1:E)*e.vec.2.1+n1.vec.2.1*n1.vec.2.1+n2.vec.2.1*n2.vec.2.1=1:=by{exact_mod_cast D};have h33':(e.vec.2.2:E)*e.vec.2.2+n1.vec.2.2*n1.vec.2.2+n2.vec.2.2*n2.vec.2.2=1:=by{exact_mod_cast v};have h12':(e.vec.1:E)*e.vec.2.1+n1.vec.1*n1.vec.2.1+n2.vec.1*n2.vec.2.1=0:=by{exact_mod_cast M};have h13':(e.vec.1:E)*e.vec.2.2+n1.vec.1*n1.vec.2.2+n2.vec.1*n2.vec.2.2=0:=by{exact_mod_cast L};have h23':(e.vec.2.1:E)*e.vec.2.2+n1.vec.2.1*n1.vec.2.2+n2.vec.2.1*n2.vec.2.2=0:=by{exact_mod_cast w};rcases x with⟨k,j,i⟩;simp only[Q3,kQ.vk,kQ.vm,je];refine⟨?_,?_,?_⟩
 . linear_combination -k*h11'-j*h12'-i*h13'
 . linear_combination -k*h12'-j*h22'-i*h23'
 . linear_combination -k*h13'-j*h23'-i*h33'
lemma kQ.stepNat_cast {d:kQ}{vt vy vz:T}(b:1<=vt\/d≠.nx)(e:4<=vy)(c:4<=vz):let (vt',vy',vz'):=kQ.stepNat d vt vy vz
 ((vt':E),(vy':E),(vz':E))=Q3 ((vt:E),(vy:E),(vz:E)) d.vl:=by
 cases d <;> simp only[kQ.stepNat,Q3,kQ.vl,kQ.vec,je];{norm_num};{rcases b with h | h;{refine⟨?_,by norm_num,by norm_num⟩;rw[km h];norm_num;ring};{exact qN rfl h}};{norm_num};{refine⟨by norm_num,?_,by norm_num⟩;rw[km (by omega)];norm_num;ring};{norm_num};{refine⟨by norm_num,by norm_num,?_⟩;rw[km (by omega)];norm_num;ring}
def kO.vN (b:kO):R3:=((b.vt:E),(b.vy:E),(b.vz:E))
def ZJ (b:kO)(s α β:E):R3:=
 if b.vI=b.vH then Q3 b.vN
  (Q3 (kQ.vk s b.vI) (Q3 (kQ.vk α b.vJ) (kQ.vk β b.vK)))
 else
  let a1:E:=(b.vJ.dot b.vH:E);let a2:E:=(b.vK.dot b.vH:E);let c:E:=a1*α+a2*β;let e:E:=-a2*α+a1*β;let i:E:=if s<=0 then -1/2+(2*s+1)*(1/2-c) else -c
  let h:E:=if s<=0 then c else c+(2*s)*(1/2-c)
  Q3 b.vN
   (Q3 (kQ.vk i b.vI) (Q3 (kQ.vk h b.vH) (Q3 (kQ.vk (-a2*e) b.vJ) (kQ.vk (a1*e) b.vK))))
lemma yB (b:kO):zh (fun x:E×E×E=>ZJ b x.1 x.2.1 x.2.2):=by
 unfold ZJ;split_ifs with h
 . simp only[Q3,kQ.vk]
   fun_prop
 . have i:zh (fun x:E×E×E=>let c:E:=(b.vJ.dot b.vH:E)*x.2.1+(b.vK.dot b.vH:E)*x.2.2
    if x.1<=0 then -1/2+(2*x.1+1)*(1/2-c) else -c):=by
    refine kh ?_ ?_ z7 Q ?_
    . fun_prop
    . fun_prop
    {intro x j;rw[j];ring}
   have e:zh (fun x:E×E×E=>let c:E:=(b.vJ.dot b.vH:E)*x.2.1+(b.vK.dot b.vH:E)*x.2.2
    if x.1<=0 then c else c+(2*x.1)*(1/2-c)):=by
    refine kh ?_ ?_ z7 Q ?_
    . fun_prop
    . fun_prop
    {intro x j;rw[j];ring}
   simp only[Q3,kQ.vk]
   exact j5
    (Q.add ((i.mul Q).add
     ((e.mul Q).add (by fun_prop))))
    (j5 (Q.add ((i.mul Q).add
     ((e.mul Q).add (by fun_prop))))
     (Q.add ((i.mul Q).add
      ((e.mul Q).add (by fun_prop)))))
lemma ZS {b:kO}(c:Qh b=true):b.vI.nonNegDot b.vH=true/\b.vI.ortho b.vJ=true/\b.vI.ortho b.vK=true/\b.vJ.ortho b.vK=true/\b.vL=kQ.transport b.vI b.vH b.vJ/\b.vM=kQ.transport b.vI b.vH b.vK/\b.vH.ortho b.vL=true/\b.vH.ortho b.vM=true/\b.vL.ortho b.vM=true/\(1<=b.vt\/b.vH≠.nx)/\(4<=b.vy/\b.vy<=22/\4<=b.vz/\b.vz<=6):=by simp only[Qh,jV,jW,q5,zZ,bne_iff_ne,ne_eq] at c;rcases c with⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨R,O⟩,N⟩,M⟩,L⟩,D⟩,w⟩,v⟩,t⟩,k⟩,j⟩,i⟩,h⟩,e⟩;exact⟨R,O,N,M,L,D,w,v,t,k,j,i,h,e⟩
lemma XP {b:kO}(w:Qh b=true){s α β:E}(v:s<=0):let i:E:=(b.vJ.dot b.vH:E)*α+(b.vK.dot b.vH:E)*β
 let D:E:=if b.vI=b.vH then s else -1/2+(2*s+1)*(1/2-i)
 ZJ b s α β=
  Q3 b.vN (Q3 (kQ.vk D b.vI)
   (Q3 (kQ.vk α b.vJ) (kQ.vk β b.vK))):=by
 obtain⟨t,k,j,c,_,_,_,_,_,_,_⟩:=ZS w;unfold ZJ;by_cases e:b.vI=b.vH;{simp[e]};{simp only[e,↓reduceIte,v];rcases kQ.turn_cases t e k j c with h | h | h | h;{rw[h,kQ.dot_self,kQ.vj (kQ.vh c)];simp[Q3,kQ.vk]};{rw[h,kQ.dot_neg,kQ.vj (kQ.vi (kQ.vh c)),kQ.rsmul_neg_dir];simp[Q3,kQ.vk]};{rw[h,kQ.vj c,kQ.dot_self];simp[Q3,kQ.vk];refine⟨by ring,by ring,by ring⟩};{rw[h,kQ.vj (kQ.vi c),kQ.dot_neg,kQ.rsmul_neg_dir];simp[Q3,kQ.vk];refine⟨by ring,by ring,by ring⟩}}
lemma kQ.transport_turn_1 {e n1 n2:kQ}(t:e.ortho n1=true)(k:e.ortho n2=true)(j:n1.ortho n2=true):kQ.transport e n1 n1=e.neg/\kQ.transport e n1 n2=n2:=by
 have i:K5.all (fun a=>K5.all (fun b=>K5.all (fun c=>!(a.ortho b&&a.ortho c&&b.ortho c) ||
  (kQ.transport a b b==a.neg&&kQ.transport a b c==c))))=true:=by decide
 have h:=x5.mp (x5.mp (x5.mp i e (Jx e)) n1 (Jx n1)) n2 (Jx n2);simp only[t,k,j,x4,xT,Bool.false_or,jV,zZ] at h;exact h
lemma kQ.transport_turn_2 {e n1 n2:kQ}(t:e.ortho n1=true)(k:e.ortho n2=true)(j:n1.ortho n2=true):kQ.transport e n1.neg n1=e/\kQ.transport e n1.neg n2=n2:=by
 have i:K5.all (fun a=>K5.all (fun b=>K5.all (fun c=>!(a.ortho b&&a.ortho c&&b.ortho c) ||
  (kQ.transport a b.neg b==a&&kQ.transport a b.neg c==c))))=true:=by decide
 have h:=x5.mp (x5.mp (x5.mp i e (Jx e)) n1 (Jx n1)) n2 (Jx n2);simp only[t,k,j,x4,xT,Bool.false_or,jV,zZ] at h;exact h
lemma KA {b:kO}(S:Qh b=true){s α β:E}(O:0<=s):let L:E:=(b.vJ.dot b.vH:E)*α+(b.vK.dot b.vH:E)*β
 let W:E:=if b.vI=b.vH then s else L+(2*s)*(1/2-L)
 ZJ b s α β=
  Q3 b.vN (Q3 (kQ.vk W b.vH)
   (Q3 (kQ.vk α b.vL) (kQ.vk β b.vM))):=by
 obtain⟨R,j,i,c,v,t,_,_,_,_,_⟩:=ZS S;unfold ZJ;by_cases D:b.vI=b.vH;{simp only[D,↓reduceIte,v,t,kQ.transport,q4]}
 . simp only[D,↓reduceIte]
   have N:(if s<=0 then -1/2+(2*s+1)*(1/2-((b.vJ.dot b.vH:E)*α+(b.vK.dot b.vH:E)*β)) else -((b.vJ.dot b.vH:E)*α+(b.vK.dot b.vH:E)*β))=
    -((b.vJ.dot b.vH:E)*α+(b.vK.dot b.vH:E)*β):=by
    split_ifs with w;{have k:s=0:=zJ w O;rw[k];ring};{rfl}
   have M:(if s<=0 then (b.vJ.dot b.vH:E)*α+(b.vK.dot b.vH:E)*β else (b.vJ.dot b.vH:E)*α+(b.vK.dot b.vH:E)*β +(2*s)*(1/2-((b.vJ.dot b.vH:E)*α+(b.vK.dot b.vH:E)*β)))=(b.vJ.dot b.vH:E)*α+(b.vK.dot b.vH:E)*β +
    (2*s)*(1/2-((b.vJ.dot b.vH:E)*α+(b.vK.dot b.vH:E)*β)):=by
    split_ifs with w;{have k:s=0:=zJ w O;rw[k];ring};{rfl}
   rw[N,M,v,t];rcases kQ.turn_cases R D j i c with h | h | h | h;{have e:=kQ.transport_turn_1 j i c;rw[h,e.1,e.2,kQ.dot_self,kQ.vj (kQ.vh c),kQ.rsmul_neg_dir];simp[Q3,kQ.vk];refine⟨by ring,by ring,by ring⟩};{have e:=kQ.transport_turn_2 j i c;rw[h,e.1,e.2,kQ.dot_neg,kQ.vj (kQ.vi (kQ.vh c))];simp[Q3,kQ.vk];refine⟨by ring,by ring,by ring⟩};{have e:=kQ.transport_turn_1 i j (kQ.vh c);rw[h,e.1,e.2,kQ.vj c,kQ.dot_self,kQ.rsmul_neg_dir];simp[Q3,kQ.vk];refine⟨by ring,by ring,by ring⟩};{have e:=kQ.transport_turn_2 i j (kQ.vh c);rw[h,e.1,e.2,kQ.vj (kQ.vi c),kQ.dot_neg];simp[Q3,kQ.vk];refine⟨by ring,by ring,by ring⟩}
lemma Kk {b:kO}(c:Qh b=true)(α β:E):ZJ b (-1/2) α β=Q3 b.vN (Q3 (kQ.vk (-1/2) b.vI) (Q3 (kQ.vk α b.vJ) (kQ.vk β b.vK))):=by have h:=XP c (s:=-1/2) (α:=α) (β:=β) (by norm_num);dsimp only at h;rw[h];split_ifs;{rfl};{congr 2;congr 1;ring}
lemma Ve {b:kO}(c:Qh b=true)(α β:E):ZJ b (1/2) α β=Q3 b.vN (Q3 (kQ.vk (1/2) b.vH) (Q3 (kQ.vk α b.vL) (kQ.vk β b.vM))):=by have h:=KA c (s:=1/2) (α:=α) (β:=β) (by norm_num);dsimp only at h;rw[h];split_ifs;{rfl};{congr 2;congr 1;ring}
lemma QE {b:kO}(w:Qh b=true)(v:b.vI≠b.vH){α β:E}(i:|α|<3/8)(e:|β|<3/8):|(b.vJ.dot b.vH:E)*α+(b.vK.dot b.vH:E)*β|<3/8:=by obtain⟨t,k,j,c,_,_,_,_,_,_,_⟩:=ZS w;rcases kQ.turn_cases t v k j c with h | h | h | h;{rw[h,kQ.dot_self,kQ.vj (kQ.vh c)];simpa using i};{rw[h,kQ.dot_neg,kQ.vj (kQ.vi (kQ.vh c))];simpa using i};{rw[h,kQ.vj c,kQ.dot_self];simpa using e};{rw[h,kQ.vj (kQ.vi c),kQ.dot_neg];simpa using e}
lemma kQ.axisSign_le_two (b:Fin 3)(d:kQ):kQ.vg b d<=2:=by fin_cases b <;> cases d <;> decide
lemma kQ.abs_rcomp_rsmul_le (b:Fin 3)(c:E)(d:kQ):|kQ.vn b (kQ.vk c d)|<=|c|:=by
 rw[kQ.ve]
 split
 {exact zQ};{rw[abs_neg]};{simp}
lemma VQ {b:kO}(hb:Qh b=true)(j:b.vI=b.vH){s α β:E}(hs:-1/2<=s/\s<=1/2)(M:|α|<3/8)(L:|β|<3/8)(c:Fin 3)(v:T):let t:=kQ.vn c (ZJ b s α β)-kQ.vn c b.vN
 let (lo,hi):=ZI b c v
 ((lo:E)<=8*((v:E)+t+1)/\8*((v:E)+t+1)<=(hi:E)):=by
 obtain⟨_,R,O,N,_,_,_,_,_,_,_⟩:=ZS hb;unfold ZJ ZI;simp only[j,↓reduceIte,q4,bne_iff_ne,ne_eq];simp only[kQ.rcomp_r3Add,qm];by_cases e:kQ.vg c b.vH=0;{simp only[e,not_true_eq_false,↓reduceIte];have S:kQ.vn c (kQ.vk s b.vH)=0:=by{rw[kQ.ve,e];rfl};rw[S,qg];have w:|kQ.vn c (kQ.vk α b.vJ)+kQ.vn c (kQ.vk β b.vK)|<=3/8:=by{by_cases k:kQ.vg c b.vJ=0;{have i:kQ.vn c (kQ.vk α b.vJ)=0:=by{rw[kQ.ve,k];rfl};rw[i,qg];exact (kQ.abs_rcomp_rsmul_le c β b.vK).trans (qQ L)};{have D:kQ.vg c b.vK=0:=kQ.vf N k;have h:kQ.vn c (kQ.vk β b.vK)=0:=by{rw[kQ.ve,D];rfl};rw[h,qf];exact (kQ.abs_rcomp_rsmul_le c α b.vJ).trans (qQ M)}};have W:=zH.mp w;simp only[km (show 3<=8*v+8 by omega),kp,ko,kn];constructor <;> linarith}
 . simp only[e,not_false_eq_true,↓reduceIte];have k:=kQ.vf (j ▸ R) e;have D:=kQ.vf (j ▸ O) e;have i:kQ.vn c (kQ.vk α b.vJ)=0:=by{rw[kQ.ve,k];rfl};have h:kQ.vn c (kQ.vk β b.vK)=0:=by{rw[kQ.ve,D];rfl};rw[i,h,qf,qf]
   have W:=zH.mp ((kQ.abs_rcomp_rsmul_le c s b.vH).trans
    (show |s|<=1/2 from zH.mpr ⟨by linarith,by linarith⟩))
   simp only[km (show 4<=8*v+8 by omega),kp,ko,kn];constructor <;> linarith
lemma wC {b:kO}(hb:Qh b=true)(W:b.vI≠b.vH){s α β:E}(hs:-1/2<=s/\s<=1/2)(h3:|α|<3/8)(h2:|β|<3/8)(c:Fin 3)(v:T):let h7:=kQ.vn c (ZJ b s α β)-kQ.vn c b.vN
 let (lo,hi):=ZI b c v
 ((lo:E)<=8*((v:E)+h7+1)/\8*((v:E)+h7+1)<=(hi:E)):=by
 obtain⟨h4,O,N,j,_,_,_,_,_,_,_⟩:=ZS hb;unfold ZJ ZI;simp only[W,↓reduceIte,q3 W,jX];set a1:E:=(b.vJ.dot b.vH:E);set a2:E:=(b.vK.dot b.vH:E);set h0:E:=a1*α+a2*β;set e:E:=-a2*α+a1*β;set c1:E:=if s<=0 then -1/2+(2*s+1)*(1/2-h0) else -h0
 set c2:E:=if s<=0 then h0 else h0+(2*s)*(1/2-h0)
 have huIn':=qC.mp (QE hb W h3 h2);have hd:-1/2<=c1/\c1<=3/8:=by{dsimp only[c1];split_ifs <;> [exact⟨by nlinarith,by nlinarith⟩;exact⟨by linarith,by linarith⟩]};have hc:-3/8<=c2/\c2<=1/2:=by{dsimp only[c2];split_ifs <;> [exact⟨by linarith,by linarith⟩;exact⟨by nlinarith,by nlinarith⟩]};have L:|-a2*e|<3/8/\|a1*e|<3/8/\(a1=0\/a2=0):=by{rcases kQ.turn_cases h4 W O N j with h | h | h | h;{have w:a1=1:=by{simp[a1,h,kQ.dot_self]};have t:a2=0:=by{simp[a2,h,kQ.vj (kQ.vh j)]};simp[e,w,t,h2]};{have w:a1=-1:=by{simp[a1,h,kQ.dot_neg]};have t:a2=0:=by{simp[a2,h,kQ.vj (kQ.vi (kQ.vh j))]};simp[e,w,t,h2]};{have w:a1=0:=by{simp[a1,h,kQ.vj j]};have t:a2=1:=by{simp[a2,h,kQ.dot_self]};simp[e,w,t,h3]};{have w:a1=0:=by{simp[a1,h,kQ.vj (kQ.vi j)]};have t:a2=-1:=by{simp[a2,h,kQ.dot_neg]};simp[e,w,t,h3]}};have k:b.vI.ortho b.vH=true:=by{rcases kQ.turn_cases h4 W O N j with h | h | h | h;{exact h ▸ O};{exact h ▸ kQ.vi O};{exact h ▸ N};{exact h ▸ kQ.vi N}}
 have i:kQ.vg c b.vH≠0->kQ.vn c (kQ.vk (-a2*e) b.vJ) +
  kQ.vn c (kQ.vk (a1*e) b.vK)=0:=by
  intro h1;rcases kQ.turn_cases h4 W O N j with h | h | h | h;{have t:a2=0:=by{simp[a2,h,kQ.vj (kQ.vh j)]};have R:kQ.vg c b.vK=0:=kQ.vf (h ▸ j) h1;simp only[kQ.ve,t,R,neg_zero,qj,qf];split <;> simp}
  . have t:a2=0:=by simp[a2,h,kQ.vj (kQ.vi (kQ.vh j))]
    have R:kQ.vg c b.vK=0:=
     kQ.vf (by rw[h];exact kQ.vh (kQ.vi (kQ.vh j))) h1
    simp only[kQ.ve,t,R,neg_zero,qj,qf];split <;> simp
  {have w:a1=0:=by{simp[a1,h,kQ.vj j]};have S:kQ.vg c b.vJ=0:=kQ.vf (h ▸ kQ.vh j) h1;simp only[kQ.ve,w,S,qj,qg];split <;> simp}
  . have w:a1=0:=by simp[a1,h,kQ.vj (kQ.vi j)]
    have S:kQ.vg c b.vJ=0:=
     kQ.vf (by rw[h];exact kQ.vh (kQ.vi j)) h1
    simp only[kQ.ve,w,S,qj,qg];split <;> simp
 simp only[kQ.rcomp_r3Add,qm];have h6:kQ.vg c b.vI=0\/kQ.vg c b.vI=1\/kQ.vg c b.vI=2:=by{have:=kQ.axisSign_le_two c b.vI;omega};have h5:kQ.vg c b.vH=0\/kQ.vg c b.vH=1\/kQ.vg c b.vH=2:=by{have:=kQ.axisSign_le_two c b.vH;omega};rcases h6 with M | M | M
 . rcases h5 with D | D | D
   . have ha:kQ.vn c (kQ.vk c1 b.vI)=0:=by{rw[kQ.ve,M];rfl};have h9:kQ.vn c (kQ.vk c2 b.vH)=0:=by{rw[kQ.ve,D];rfl};simp only[M,D,ha,h9,qg]
     have h8:|kQ.vn c (kQ.vk (-a2*e) b.vJ) +
      kQ.vn c (kQ.vk (a1*e) b.vK)|<=3/8:=by
      rcases L.2.2 with w | t
      . have hz:kQ.vn c (kQ.vk (a1*e) b.vK)=0:=by
         rw[w,qj,kQ.ve];split <;> simp
        rw[hz,qf];exact (kQ.abs_rcomp_rsmul_le c _ b.vJ).trans (qQ L.1)
      . have hz:kQ.vn c (kQ.vk (-a2*e) b.vJ)=0:=by
         rw[t,neg_zero,qj,kQ.ve];split <;> simp
        rw[hz,qg];exact (kQ.abs_rcomp_rsmul_le c _ b.vK).trans (qQ L.2.1)
     have he:=zH.mp h8;simp only[km (show 3<=8*v+8 by omega),kp,ko,kn];constructor <;> linarith
   {rw[i (by omega),qf];simp only[M,D,kQ.ve,qg];simp only[km (show 3<=8*v+8 by omega),kp,ko,kn];constructor <;> linarith};{rw[i (by omega),qf];simp only[M,D,kQ.ve,qg];simp only[km (show 4<=8*v+8 by omega),kp,ko,kn];constructor <;> linarith}
 {have D:kQ.vg c b.vH=0:=kQ.vf k (by omega);have S:kQ.vg c b.vJ=0:=kQ.vf O (by omega);have R:kQ.vg c b.vK=0:=kQ.vf N (by omega);simp only[M,D,S,R,kQ.ve,qf];simp only[km (show 4<=8*v+8 by omega),kp,ko,kn];constructor <;> linarith};{have D:kQ.vg c b.vH=0:=kQ.vf k (by omega);have S:kQ.vg c b.vJ=0:=kQ.vf O (by omega);have R:kQ.vg c b.vK=0:=kQ.vf N (by omega);simp only[M,D,S,R,kQ.ve,qf];simp only[km (show 3<=8*v+8 by omega),kp,ko,kn];constructor <;> linarith}
lemma Qf {b:kO}(t:Qh b=true){s α β:E}(k:-1/2<=s/\s<=1/2)(i:|α|<3/8)(h:|β|<3/8)(c:Fin 3)(v:T):let e:=kQ.vn c (ZJ b s α β)-kQ.vn c b.vN
 let (lo,hi):=ZI b c v
 ((lo:E)<=8*((v:E)+e+1)/\8*((v:E)+e+1)<=(hi:E)):=by
 by_cases j:b.vI=b.vH;{exact VQ t j k i h c v};{exact wC t j k i h c v}
def J2 (k:z5)(c:E)(p:Q6):R3:=
 let q:z5:=k/400;let i:Fin 400:=⟨(k % 400).toNat,by omega⟩;let s:E:=(c-(k:E))-1/2;let b:=ZJ (Zw i) s p.1.1 p.1.2
 (64*(q:E)+b.1,b.2.1,b.2.2)
def Qr (b:E)(p:Q6):R3:=
 J2 ⌊b⌋ b p
lemma V3 (n:z5)(b:E)(p:Q6):Qr (b+(n:E)*400) p=(64*(n:E)+(Qr b p).1,(Qr b p).2.1,(Qr b p).2.2):=by
 unfold Qr
 have i:⌊b+(n:E)*400⌋=⌊b⌋+n*400:=by
  have:(n:E)*400=((n*400:z5):E):=by push_cast;ring
  rw[this,Int.floor_add_intCast]
 rw[i];unfold J2;have h:(⌊b⌋+n*400)/400=⌊b⌋/400+n:=by{omega};have c:(⌊b⌋+n*400) % 400=⌊b⌋ % 400:=by omega
 have j:(b+(n:E)*400-((⌊b⌋+n*400:z5):E))-1/2=
  (b-(⌊b⌋:E))-1/2:=by push_cast;ring
 have e:(⟨((⌊b⌋+n*400) % 400).toNat,by omega⟩:Fin 400)=
  ⟨(⌊b⌋ % 400).toNat,by omega⟩:=kj (by simp[c])
 rw[h,e,j];refine jb ?_ (jb rfl rfl);push_cast;ring
lemma QU (k:z5){τ:E}(h6:τ∈xJ (k:E) ((k:E)+1))(p:Q6):Qr τ p=J2 k τ p:=by
 rcases h6 with⟨hc,he⟩;rcases lt_or_eq_of_le he with L | rfl;{have h2:⌊τ⌋=k:=Int.floor_eq_iff.mpr ⟨hc,L⟩;simp[Qr,h2]}
 . have h2:⌊(k:E)+1⌋=k+1:=by
    have:(1:E)=((1:z5):E):=by norm_num
    rw[this,<-Int.cast_add,Int.floor_intCast]
   unfold Qr;rw[h2];unfold J2;set i:Fin 400:=⟨(k % 400).toNat,by omega⟩;have j:=ZU i;have R:((k:E)+1-(k:E))-1/2=1/2:=by{ring};have S:((k:E)+1-((k+1:z5):E))-1/2=-1/2:=by{push_cast;ring};dsimp only;rw[R,S];by_cases v:i.1=399
   .
    have h4:k % 400=399:=by{have h0:0<=k % 400:=Int.emod_nonneg k (by norm_num);have h1:(k % 400).toNat=399:=v;omega};have O:(k+1)/400=k/400+1:=by{omega};have M:(k+1) % 400=0:=by{omega};have w:i=⟨399,by omega⟩:=kj v;have b:=V5;have h:=V4;have h5:=ZU 0;have c:=ZS j
    have e:=kQ.stepNat_cast c.2.2.2.2.2.2.2.2.2.1
     c.2.2.2.2.2.2.2.2.2.2.1 c.2.2.2.2.2.2.2.2.2.2.2.2.1
    have N:(⟨((k+1) % 400).toNat,by omega⟩:Fin 400)=0:=kj (by simp[M]);rw[O,N,w];rw[Kk h5,Ve (w ▸ j)]
    have t:(Zw 0).vt=0/\(Zw 0).vy=12/\(Zw 0).vz=4/\
     (Zw 0).vI=.px/\(Zw 0).vJ=.py/\(Zw 0).vK=.pz:=by
     simp[JH,K1] at h;exact⟨h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2⟩
    have D:(kQ.stepNat (Zw ⟨399,by omega⟩).vH (Zw ⟨399,by omega⟩).vt
     (Zw ⟨399,by omega⟩).vy (Zw ⟨399,by omega⟩).vz)=(64,12,4)/\
     (Zw ⟨399,by omega⟩).vH=.px/\
     (Zw ⟨399,by omega⟩).vL=.py/\
     (Zw ⟨399,by omega⟩).vM=.pz:=by
     simp[QT,XC] at b;refine⟨jb b.2.1 (jb b.2.2.1 b.2.2.2.1),b.2.2.2.2.1,b.2.2.2.2.2.1,b.2.2.2.2.2.2⟩
    rw[w] at e;rw[D.1] at e;simp only[kO.vN,Q3,kQ.vk,kQ.vl,je] at e ⊢;rw[t.1,t.2.1,t.2.2.1,t.2.2.2.1,t.2.2.2.2.1,t.2.2.2.2.2,D.2.1,D.2.2.1,D.2.2.2];rw[D.2.1] at e;simp only[kQ.vec,xo,xn,Nat.cast_zero,kn,Int.cast_add,xo,mul_one,qi,qf,qg] at e ⊢;rcases e with⟨ht,hy,hz⟩;refine⟨by linarith,by linarith,by linarith⟩
   .
    have h4:k % 400<399:=by{have h0:0<=k % 400:=Int.emod_nonneg k (by norm_num);have hf:k % 400<400:=Int.emod_lt_of_pos k (by norm_num);have hg:(k % 400).toNat≠399:=v;omega};have L:i.1+1<400:=by{omega};have O:(k+1)/400=k/400:=by omega
    have M:((k+1) % 400).toNat=i.1+1:=by
     have h0:0<=k % 400:=Int.emod_nonneg k (by norm_num)
     have:(k+1) % 400=k % 400+1:=by omega
     change ((k+1) % 400).toNat=(k % 400).toNat+1;omega
    have N:(⟨((k+1) % 400).toNat,by omega⟩:Fin 400)=⟨i.1+1,L⟩:=kj M;rw[O,N];have h3:=Vu i L;have W:=ZU ⟨i.1+1,L⟩;have c:=ZS j
    have e:=kQ.stepNat_cast c.2.2.2.2.2.2.2.2.2.1
     c.2.2.2.2.2.2.2.2.2.2.1 c.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw[Kk W,Ve j];simp only[JH,QT,kP.mk.injEq] at h3;rcases h3 with⟨_,h9,h8,h7,hd,hb,ha⟩;simp only[kO.vN,Q3,kQ.vk,kQ.vl,je] at e ⊢;rw[h9,h8,h7,hd,hb,ha];rcases e with⟨ht,hy,hz⟩;refine⟨by linarith,by linarith,by linarith⟩
lemma XJ:zh (fun x:E×Q6=>Qr x.1 x.2):=by
 rw[zf];rintro⟨b,w⟩;set k:z5:=⌊b⌋;have L:(b,w)∈xK ((k:E)-1) ((k:E)+1)×ˢ(xw:Set Q6):=by{refine⟨⟨?_,?_⟩,trivial⟩;{linarith[xl b]};{exact xm b}};have t:zD (xK ((k:E)-1) ((k:E)+1)×ˢ(xw:Set Q6)):=isOpen_Ioo.prod zC
 have c:∀m:z5,zi (fun x:E×Q6=>Qr x.1 x.2)
  (xJ (m:E) ((m:E)+1)×ˢ(xw:Set Q6)):=by
  intro m;set q:z5:=m/400;set i:Fin 400:=⟨(m % 400).toNat,by omega⟩
  have v:zh (fun x:E×Q6=>let e:=ZJ (Zw i) ((x.1-(m:E))-1/2) x.2.1.1 x.2.1.2
   (64*(q:E)+e.1,e.2.1,e.2.2)):=by
   have j:zh (fun x:E×Q6=>ZJ (Zw i) ((x.1-(m:E))-1/2) x.2.1.1 x.2.1.2):=(yB (Zw i)).comp
    (j5 ((z7.sub Q).sub Q) (j5 (kG (kE z6)) (kF (kE z6))))
   exact j5 (Q.add (kG j))
    (j5 (kG (kF j)) (kF (kF j)))
  refine v.continuousOn.congr fun x N=>?_;exact QU m N.1 x.2
 have h:zi (fun x:E×Q6=>Qr x.1 x.2)
  ((xJ ((k-1:z5):E) (((k-1:z5):E)+1)×ˢ(xw:Set Q6)) ∪ (xJ (k:E) ((k:E)+1)×ˢ(xw:Set Q6))):=
  (c (k-1)).union_of_isClosed (c k) (qK.prod isClosed_univ) (qK.prod isClosed_univ)
 have D:xK ((k:E)-1) ((k:E)+1)×ˢ(xw:Set Q6)⊆ (xJ ((k-1:z5):E) (((k-1:z5):E)+1)×ˢ(xw:Set Q6)) ∪
  (xJ (k:E) ((k:E)+1)×ˢ(xw:Set Q6)):=by
  rintro⟨M,p⟩ ⟨⟨S,R⟩,_⟩;push_cast;by_cases O:M<=(k:E);{exact xO ⟨⟨by linarith,by linarith⟩,trivial⟩};{exact xP ⟨⟨by linarith,by linarith⟩,trivial⟩}
 exact (h.mono D).continuousAt (t.mem_nhds L)
def Jf (x:Jo×Q6):ZB×(E×E):=
 Quotient.liftOn' x.1 (fun τ:E=>(((Qr τ x.2).1:ZB),((Qr τ x.2).2.1,(Qr τ x.2).2.2)))
  (fun a b c=>by
   rw[QuotientAddGroup.leftRel_apply] at c;rcases c with⟨n,e⟩;have h:b=a+(n:E)*400:=by{simp only[zsmul_eq_mul] at e;linarith};rw[h,V3];refine jb ?_ rfl;rw[k5];refine⟨n,?_⟩;simp only[zsmul_eq_mul]
   ring)
lemma Xi (b:E)(p:Q6):Jf ((b:Jo),p)=(((Qr b p).1:ZB),((Qr b p).2.1,(Qr b p).2.2)):=rfl
lemma wd:zh Jf:=by
 have e:ke (fun x:E×Q6=>((x.1:Jo),x.2)):=by{have c:ke ((↑):E->Jo):=QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (400:E));have b:zG ((↑):E->Jo):=k6;exact (b.prodMap IsOpenMap.id).isQuotientMap (c.continuous.prodMap z9) (c.surjective.prodMap Function.surjective_id)};rw[e.continuous_iff];change zh (fun x:E×Q6=>(((Qr x.1 x.2).1:ZB),((Qr x.1 x.2).2.1,(Qr x.1 x.2).2.2)))
 exact j5 ((jS).comp (kG XJ))
  (j5 (kG (kF XJ)) (kF (kF XJ)))
def o (x:Circle×Q6):ZB×S2:=
 let r:=Jf (ZG.symm x.1,x.2)
 (r.1,ZH r.2)
lemma JG:zh o:=by have b:zh (fun x:Circle×Q6=>Jf (ZG.symm x.1,x.2)):=wd.comp ((ZG.symm.continuous.comp z7).prodMk z6);exact (kG b).prodMk (ZD.continuous.comp (kF b))
lemma wf (x:Jo×Q6):(Jf x).2.1∈xJ (3:E) 23/\(Jf x).2.2∈xJ (3:E) 7:=by
 rcases x with⟨v,p⟩
 induction v using k7 with
 | H τ=>rw[Xi];unfold Qr J2;dsimp only;set k:z5:=⌊τ⌋;set i:Fin 400:=⟨(k % 400).toNat,by omega⟩;set b:=Zw i;have j:=ZU i;have c:=ZS j;have t:-1/2<=(τ-(k:E))-1/2/\(τ-(k:E))-1/2<=1/2:=by{have h1:=xl τ;have h2:=xm τ;constructor <;> linarith};have D:=Qf j t p.2.1 p.2.2 1 b.vy;have w:=Qf j t p.2.1 p.2.2 2 b.vz;have h:=Ql b 1 b.vy;have e:=Ql b 2 b.vz;simp only[kQ.vn,kO.vN] at D w;have O:(4:E)<=(b.vy:E):=by{exact_mod_cast c.2.2.2.2.2.2.2.2.2.2.1};have N:(b.vy:E)<=22:=by{exact_mod_cast c.2.2.2.2.2.2.2.2.2.2.2.1};have M:(4:E)<=(b.vz:E):=by{exact_mod_cast c.2.2.2.2.2.2.2.2.2.2.2.2.1};have L:(b.vz:E)<=6:=by{exact_mod_cast c.2.2.2.2.2.2.2.2.2.2.2.2.2};have W:(8*b.vy+4:E)<=((ZI b 1 b.vy).1:E):=by{exact_mod_cast h.1};have h0:((ZI b 1 b.vy).2:E)<=(8*b.vy+12:E):=by{exact_mod_cast h.2};have R:(8*b.vz+4:E)<=((ZI b 2 b.vz).1:E):=by{exact_mod_cast e.1};have S:((ZI b 2 b.vz).2:E)<=(8*b.vz+12:E):=by{exact_mod_cast e.2};constructor <;> constructor <;> linarith
def yg:k8 (⟨fun h:Circle=>(o (h,Xk)).1,kG (JG.comp (z9.prodMk Q))⟩:C(Circle,ZB)) (⟨fun h:Circle=>Qa.symm h,Qa.symm.continuous⟩:C(Circle,ZB)):=by
 let c:I×E->E:=fun x=>
  (1-(x.1:E))*(Qr x.2 Xk).1+(x.1:E)*((64/400:E)*x.2)
 have t:zh c:=by{have O:zh (fun e:E=>(Qr e Xk).1):=kG (XJ.comp (z9.prodMk Q));exact ((Q.sub (kE z7)).mul (O.comp z6)).add ((kE z7).mul (Q.mul z6))};have v:∀(r:I) (n:z5) (e:E),c (r,e+(n:E)*400)=c (r,e)+64*(n:E):=by{intro r n e;simp only[c,V3];ring}
 let j:I×Jo->ZB:=fun x=>
  Quotient.liftOn' x.2 (fun e:E=>(c (x.1,e):ZB)) (fun a b w=>by
   rw[QuotientAddGroup.leftRel_apply] at w;rcases w with⟨n,N⟩;have R:b=a+(n:E)*400:=by{simp only[zsmul_eq_mul] at N;linarith};rw[R,v,k5];refine⟨n,?_⟩
   simp only[zsmul_eq_mul];ring)
 have i:zh j:=by{have M:ke (fun x:I×E=>(x.1,(x.2:Jo))):=(IsOpenMap.id.prodMap k6).isQuotientMap (z9.prodMap jS) (Function.surjective_id.prodMap jT);rw[M.continuous_iff];exact jS.comp t}
 refine
  {toFun:=fun x=>j (x.1,ZG.symm x.2),continuous_toFun:=i.comp (z7.prodMk (ZG.symm.continuous.comp z6))
   map_zero_left:=fun h=>by{obtain⟨e,k⟩:=jT (ZG.symm h);change j (0,ZG.symm h)=(o (h,Xk)).1;rw[o,<-k,Xi];change (c (0,e):ZB)=((Qr e Xk).1:ZB);simp[c]}
   map_one_left:=fun h=>by
    obtain⟨e,k⟩:=jT (ZG.symm h);change j (1,ZG.symm h)=Qa.symm h;rw[<-k];change (c (1,e):ZB)=Qa.symm h;have L:c (1,e)=(64/400:E)*e:=by{simp[c]};rw[L];apply Qa.injective;rw[Qa.apply_symm_apply];have D:h=ZG (e:Jo):=by{rw[k,ZG.apply_symm_apply]};rw[D];simp only[Qa,ZG,AddCircle.homeomorphCircle,Homeomorph.trans_apply,AddCircle.homeomorphAddCircle_apply_mk]
    congr 2;ring}
def JQ (b:kO)(x:R3):R3:=
 let c:=Qe x b.vN
 if b.vI=b.vH then (b.vI.vm c,b.vJ.vm c,b.vK.vm c)
 else
  let j:=b.vI.vm c;let i:=b.vH.vm c;let a1:E:=(b.vJ.dot b.vH:E);let a2:E:=(b.vK.dot b.vH:E);let h:=min (-j) i;let s:=(j+i)/(2*(1/2-h));let e:=-a2*b.vJ.vm c+a1*b.vK.vm c
  (s,a1*h-a2*e,a2*h+a1*e)
def Jz (b:kO):Set R3:=
 {x:R3 | let c:=Qe x b.vN
  if b.vI=b.vH then |b.vI.vm c|<1/2/\|b.vJ.vm c|<3/8/\|b.vK.vm c|<3/8
  else
   let j:=b.vI.vm c;let i:=b.vH.vm c;let a1:E:=(b.vJ.dot b.vH:E);let a2:E:=(b.vK.dot b.vH:E);let e:=min (-j) i;let h:=-a2*b.vJ.vm c+a1*b.vK.vm c
   |e|<3/8/\-(1/2-e)<j+i/\j+i<1/2-e/\|h|<3/8}
lemma gC (b:kO):zD (Jz b):=by
 have c:∀d:kQ,zh (fun x:R3=>d.vm (Qe x b.vN)):=fun d=>by{simp only[kQ.vm,Qe];fun_prop};by_cases t:b.vI=b.vH
 . have h:Jz b={x:R3 | |b.vI.vm (Qe x b.vN)|<1/2} ∩
    ({x:R3 | |b.vJ.vm (Qe x b.vN)|<3/8} ∩
     {x:R3 | |b.vK.vm (Qe x b.vN)|<3/8}):=by
    ext x;simp[Jz,t]
   rw[h]
   exact (zB (c b.vI).abs Q).inter
    ((zB (c b.vJ).abs Q).inter (zB (c b.vK).abs Q))
 . have k:=c b.vI;have j:=c b.vH;have e:zh (fun x:R3=>min (-(b.vI.vm (Qe x b.vN))) (b.vH.vm (Qe x b.vN))):=k.neg.min j;have i:zh (fun x:R3=>-(b.vK.dot b.vH:E)*b.vJ.vm (Qe x b.vN) +(b.vJ.dot b.vH:E)*b.vK.vm (Qe x b.vN)):=(Q.mul (c b.vJ)).add (Q.mul (c b.vK))
   have h:Jz b={x:R3 | |min (-(b.vI.vm (Qe x b.vN))) (b.vH.vm (Qe x b.vN))|<3/8} ∩
    ({x:R3 | -(1/2-min (-(b.vI.vm (Qe x b.vN))) (b.vH.vm (Qe x b.vN))) <b.vI.vm (Qe x b.vN)+b.vH.vm (Qe x b.vN)} ∩ ({x:R3 | b.vI.vm (Qe x b.vN)+b.vH.vm (Qe x b.vN) <1/2-min (-(b.vI.vm (Qe x b.vN))) (b.vH.vm (Qe x b.vN))} ∩ {x:R3 | |-(b.vK.dot b.vH:E)*b.vJ.vm (Qe x b.vN) +
     (b.vJ.dot b.vH:E)*b.vK.vm (Qe x b.vN)|<3/8})):=by
    ext x;simp[Jz,t]
   rw[h]
   exact (zB e.abs Q).inter
    ((zB (Q.sub e).neg (k.add j)).inter ((zB (k.add j) (Q.sub e)).inter (zB i.abs Q)))
lemma wk (b:kO):zi (JQ b) (Jz b):=by
 have c:∀d:kQ,zh (fun x:R3=>d.vm (Qe x b.vN)):=fun d=>by{simp only[kQ.vm,Qe];fun_prop};unfold JQ;split_ifs with t;{exact ((c b.vI).prodMk ((c b.vJ).prodMk (c b.vK))).continuousOn}
 . have j:=c b.vI;have i:=c b.vH;have h:zh (fun x:R3=>min (-(b.vI.vm (Qe x b.vN))) (b.vH.vm (Qe x b.vN))):=j.neg.min i;have e:zh (fun x:R3=>-(b.vK.dot b.vH:E)*b.vJ.vm (Qe x b.vN) +(b.vJ.dot b.vH:E)*b.vK.vm (Qe x b.vN)):=(Q.mul (c b.vJ)).add (Q.mul (c b.vK))
   have v:zi (fun x:R3=>(b.vI.vm (Qe x b.vN)+b.vH.vm (Qe x b.vN)) /(2*(1/2-min (-(b.vI.vm (Qe x b.vN))) (b.vH.vm (Qe x b.vN)))))
    (Jz b):=by
    refine (j.add i).continuousOn.div (Q.mul (Q.sub h)).continuousOn ?_;intro x k;unfold Jz at k;simp only[t,↓reduceIte,xC] at k;have w:=(qC.mp k.1).2;linarith
   exact v.prodMk (((Q.mul h).sub (Q.mul e)).prodMk ((Q.mul h).add (Q.mul e))).continuousOn
lemma QJ (a b:R3):Qe (Q3 a b) a=b:=by rcases a with⟨a1,a2,a3⟩;rcases b with⟨h,e,c⟩;simp[Qe,Q3]
lemma kQ.rdot_neg_rvec (a:kQ):a.neg.vm a.vl=-1:=by cases a <;> simp[kQ.neg,kQ.vm,kQ.vl,kQ.vec]
lemma kQ.rdot_rvec_neg (a:kQ):a.vm a.neg.vl=-1:=by cases a <;> simp[kQ.neg,kQ.vm,kQ.vl,kQ.vec]
lemma kQ.rdot_neg_left (a:kQ)(x:R3):a.neg.vm x=-(a.vm x):=by cases a <;> simp[kQ.neg,kQ.vm,kQ.vec]
lemma gn {b:kO}(L:Qh b=true)(t:b.vI≠b.vH)(D w j:E):let a1:E:=(b.vJ.dot b.vH:E)
 let a2:E:=(b.vK.dot b.vH:E)
 let v:=Q3 (kQ.vk D b.vI)
  (Q3 (kQ.vk w b.vH) (Q3 (kQ.vk (-a2*j) b.vJ) (kQ.vk (a1*j) b.vK)))
 b.vI.vm v=D/\b.vH.vm v=w/\
 -a2*b.vJ.vm v+a1*b.vK.vm v=j:=by
 obtain⟨k,i,e,c,_,_,_,_,_,_,_⟩:=ZS L;rcases kQ.turn_cases k t i e c with h | h | h | h;{rw[h,kQ.dot_self,kQ.vj (kQ.vh c)];simp only[xo,xn,kQ.vd,kQ.vc,kQ.vb,kQ.va i,kQ.va e,kQ.va c,kQ.va (kQ.vh i),kQ.va (kQ.vh e),kQ.va (kQ.vh c)];exact⟨by ring,by ring,by ring⟩};{rw[h,kQ.dot_neg,kQ.vj (kQ.vi (kQ.vh c))];simp only[xW,xo,xn,kQ.vd,kQ.vc,kQ.vb,kQ.rdot_neg_rvec,kQ.rdot_rvec_neg,kQ.va i,kQ.va e,kQ.va c,kQ.va (kQ.vh i),kQ.va (kQ.vh e),kQ.va (kQ.vh c),kQ.va (kQ.vi i),kQ.va (kQ.vh (kQ.vi i)),kQ.va (kQ.vi (kQ.vh c)),kQ.va (kQ.vh (kQ.vi (kQ.vh c)))];exact⟨by ring,by ring,by ring⟩};{rw[h,kQ.vj c,kQ.dot_self];simp only[xo,xn,kQ.vd,kQ.vc,kQ.vb,kQ.va i,kQ.va e,kQ.va c,kQ.va (kQ.vh i),kQ.va (kQ.vh e),kQ.va (kQ.vh c)];exact⟨by ring,by ring,by ring⟩};{rw[h,kQ.vj (kQ.vi c),kQ.dot_neg];simp only[xW,xo,xn,kQ.vd,kQ.vc,kQ.vb,kQ.rdot_neg_rvec,kQ.rdot_rvec_neg,kQ.va i,kQ.va e,kQ.va c,kQ.va (kQ.vh i),kQ.va (kQ.vh e),kQ.va (kQ.vh c),kQ.va (kQ.vi e),kQ.va (kQ.vh (kQ.vi e)),kQ.va (kQ.vi c),kQ.va (kQ.vh (kQ.vi c))];exact⟨by ring,by ring,by ring⟩}
lemma XX {b:kO}(t:Qh b=true)(k:b.vI≠b.vH):((b.vJ.dot b.vH:E)^2+(b.vK.dot b.vH:E)^2=1)/\((b.vJ.dot b.vH:E)=0\/(b.vK.dot b.vH:E)=0):=by obtain⟨j,i,e,c,_,_,_,_,_,_,_⟩:=ZS t;rcases kQ.turn_cases j k i e c with h | h | h | h;{rw[h,kQ.dot_self,kQ.vj (kQ.vh c)];norm_num};{rw[h,kQ.dot_neg,kQ.vj (kQ.vi (kQ.vh c))];norm_num};{rw[h,kQ.vj c,kQ.dot_self];norm_num};{rw[h,kQ.vj (kQ.vi c),kQ.dot_neg];norm_num}
lemma wD {b:kO}(v:Qh b=true){s α β:E}(h1:-1/2<=s/\s<=1/2)(S:|α|<3/8)(R:|β|<3/8):JQ b (ZJ b s α β)=(s,α,β):=by
 obtain⟨_,M,L,D,_,_,_,_,_,_,_⟩:=ZS v;unfold JQ ZJ;by_cases e:b.vI=b.vH;{simp only[e,↓reduceIte,QJ,kQ.vd,kQ.vc,kQ.vb,kQ.va (e ▸ M),kQ.va (e ▸ L),kQ.va D,kQ.va (kQ.vh (e ▸ M)),kQ.va (kQ.vh (e ▸ L)),kQ.va (kQ.vh D)];exact jb (by ring) (jb (by ring) (by ring))}
 . simp only[e,↓reduceIte,QJ];set a1:E:=(b.vJ.dot b.vH:E);set a2:E:=(b.vK.dot b.vH:E);set c:E:=a1*α+a2*β;set i:E:=-a2*α+a1*β;set k:E:=if s<=0 then -1/2+(2*s+1)*(1/2-c) else -c
   set j:E:=if s<=0 then c else c+(2*s)*(1/2-c)
   have huIn':=qC.mp (QE v e S R);have W:2*(1/2-c)≠0:=by{linarith};have O:min (-k) j=c:=by{dsimp only[k,j];split_ifs;{exact zR (by nlinarith)};{rw[neg_neg];exact zT (by nlinarith)}};have N:k+j=2*s*(1/2-c):=by{dsimp only[k,j];split_ifs <;> ring};have t:(k+j)/(2*(1/2-c))=s:=by{rw[N];have h0:1-2*c≠0:=by{linarith};field_simp};have h:=gn v e k j i;have w:a1^2+a2^2=1:=(XX v e).1;dsimp only at h ⊢;rw[h.1,h.2.1,h.2.2,O,t];refine jb rfl (jb ?_ ?_);{dsimp only[c,i];linear_combination α*w};{dsimp only[c,i];linear_combination β*w}
lemma wP {b:kO}(M:Qh b=true){s α β:E}(hs:-1/2<s/\s<1/2)(t:|α|<3/8)(k:|β|<3/8):ZJ b s α β∈Jz b:=by
 obtain⟨_,R,O,N,_,_,_,_,_,_,_⟩:=ZS M;unfold Jz ZJ;by_cases e:b.vI=b.vH;{simp only[e,↓reduceIte,xC,QJ,kQ.vd,kQ.vc,kQ.vb,kQ.va (e ▸ R),kQ.va (e ▸ O),kQ.va N,kQ.va (kQ.vh (e ▸ R)),kQ.va (kQ.vh (e ▸ O)),kQ.va (kQ.vh N),mul_one,qi,qf,qg];exact⟨qC.mpr ⟨by linarith,by linarith⟩,t,k⟩}
 . simp only[e,↓reduceIte,xC,QJ];set a1:E:=(b.vJ.dot b.vH:E);set a2:E:=(b.vK.dot b.vH:E);set h:E:=a1*α+a2*β;set c:E:=-a2*α+a1*β;set L:E:=if s<=0 then -1/2+(2*s+1)*(1/2-h) else -h
   set D:E:=if s<=0 then h else h+(2*s)*(1/2-h)
   have v:|h|<3/8:=QE M e t k;have huIn':=qC.mp v;have h0:min (-L) D=h:=by{dsimp only[L,D];split_ifs;{exact zR (by nlinarith)};{rw[neg_neg];exact zT (by nlinarith)}};have W:L+D=2*s*(1/2-h):=by{dsimp only[L,D];split_ifs <;> ring};have j:|c|<3/8:=by{have w:a1^2+a2^2=1/\(a1=0\/a2=0):=XX M e;rcases w.2 with h4 | h3;{have h2:a2^2=1:=by{nlinarith[w.1]};have h5:|a2|=1:=by{nlinarith[qn a2,qr a2]};have S:c=-a2*α:=by{dsimp only[c];rw[h4];ring};rw[S,zI,abs_neg,h5,one_mul];exact t};{have h1:a1^2=1:=by{nlinarith[w.1]};have h6:|a1|=1:=by{nlinarith[qn a1,qr a1]};have S:c=a1*β:=by{dsimp only[c];rw[h3];ring};rw[S,zI,h6,one_mul];exact k}};have i:=gn M e L D c;dsimp only at i ⊢;rw[i.1,i.2.1,i.2.2,h0,W];exact⟨v,by nlinarith,by nlinarith,j⟩
lemma Vf {b:kO}(hb:Qh b=true){x:R3}(R:x∈Jz b):let r:=JQ b x
 (-1/2<r.1/\r.1<1/2)/\|r.2.1|<3/8/\|r.2.2|<3/8/\
 ZJ b r.1 r.2.1 r.2.2=x:=by
 obtain⟨hc,h2,h1,N,_,_,_,_,_,_,_⟩:=ZS hb;unfold Jz at R;unfold JQ ZJ;by_cases O:b.vI=b.vH;{simp only[O,↓reduceIte,xC] at R ⊢;have hd:=qC.mp R.1;refine⟨⟨by linarith,by linarith⟩,R.2.1,R.2.2,?_⟩;have W:=kQ.basis_decomp (O ▸ h2) (O ▸ h1) N (Qe x b.vN);rw[<-W];rcases x with⟨x1,x2,x3⟩;simp[Q3,Qe,kO.vN]}
 . simp only[O,↓reduceIte,xC] at R ⊢;set dx:=Qe x b.vN;set t:=b.vI.vm dx;set w:=b.vH.vm dx;set a1:E:=(b.vJ.dot b.vH:E);set a2:E:=(b.vK.dot b.vH:E);set e:=min (-t) w;set s:=(t+w)/(2*(1/2-e));set c:=-a2*b.vJ.vm dx+a1*b.vK.vm dx;rcases R with⟨D,hf,hg,L⟩;have h8:0<1/2-e:=by{linarith[(qC.mp D).2]};have k:0<2*(1/2-e):=by{linarith};have h7:-1/2<s/\s<1/2:=by{dsimp only[s];constructor;{rw[lt_div_iff₀ k];linarith};{rw[div_lt_iff₀ k];linarith}};have M:a1^2+a2^2=1/\(a1=0\/a2=0):=XX hb O
   have v:|a1*e-a2*c|<3/8/\|a2*e+a1*c|<3/8/\a1*(a1*e-a2*c)+a2*(a2*e+a1*c)=e/\
    -a2*(a1*e-a2*c)+a1*(a2*e+a1*c)=c:=by
    refine⟨?_,?_,by linear_combination e*M.1,by linear_combination c*M.1⟩;{rcases M.2 with j | i;{have h5:|a2|=1:=by{nlinarith[M.1,qn a2,qr a2]};rw[j,qj,zero_sub,abs_neg,zI,h5,one_mul];exact L};{have h6:|a1|=1:=by{nlinarith[M.1,qn a1,qr a1]};rw[i,qj,qe,zI,h6,one_mul];exact D}};{rcases M.2 with j | i;{have h5:|a2|=1:=by{nlinarith[M.1,qn a2,qr a2]};rw[j,qj,qf,zI,h5,one_mul];exact D};{have h6:|a1|=1:=by{nlinarith[M.1,qn a1,qr a1]};rw[i,qj,qg,zI,h6,one_mul];exact L}}
   refine⟨h7,v.1,v.2.1,?_⟩;rw[v.2.2.1,v.2.2.2];have hh:2*s*(1/2-e)=t+w:=by{dsimp only[s];have he:1-2*e≠0:=by{linarith};field_simp};have h4:(if s<=0 then -1/2+(2*s+1)*(1/2-e) else -e)=t:=by{split_ifs with S;{have h9:t+w<=0:=by{nlinarith};have hu:e=w:=zR (by linarith);linarith};{push Not at S;have ha:0<t+w:=by{nlinarith};have hu:e=-t:=zT (by linarith);linarith}};have h3:(if s<=0 then e else e+2*s*(1/2-e))=w:=by{split_ifs with S;{have h9:t+w<=0:=by{nlinarith};exact zR (by linarith)};{push Not at S;have ha:0<t+w:=by{nlinarith};have hu:e=-t:=zT (by linarith);linarith}};rw[h4,h3];have W:=kQ.basis_decomp h2 h1 N dx
   have h0:Q3 (kQ.vk t b.vI)
    (Q3 (kQ.vk w b.vH)
     (Q3 (kQ.vk (-a2*c) b.vJ) (kQ.vk (a1*c) b.vK)))=dx:=by
    conv_rhs=>rw[W]
    rcases kQ.turn_cases hc O h2 h1 N with h | h | h | h;{have j:a1=1:=by{simp[a1,h,kQ.dot_self]};have i:a2=0:=by{simp[a2,h,kQ.vj (kQ.vh N)]};dsimp only[t,w,c];rw[h,j,i];simp only[Q3,kQ.vk,je];exact⟨by ring,by ring,by ring⟩};{have j:a1=-1:=by{simp[a1,h,kQ.dot_neg]};have i:a2=0:=by{simp[a2,h,kQ.vj (kQ.vi (kQ.vh N))]};dsimp only[t,w,c];rw[h,j,i,kQ.rdot_neg_left,kQ.rsmul_neg_dir];simp only[Q3,kQ.vk,je];exact⟨by ring,by ring,by ring⟩};{have j:a1=0:=by{simp[a1,h,kQ.vj N]};have i:a2=1:=by{simp[a2,h,kQ.dot_self]};dsimp only[t,w,c];rw[h,j,i];simp only[Q3,kQ.vk,je];exact⟨by ring,by ring,by ring⟩};{have j:a1=0:=by{simp[a1,h,kQ.vj (kQ.vi N)]};have i:a2=-1:=by{simp[a2,h,kQ.dot_neg]};dsimp only[t,w,c];rw[h,j,i,kQ.rdot_neg_left,kQ.rsmul_neg_dir];simp only[Q3,kQ.vk,je];exact⟨by ring,by ring,by ring⟩}
   rw[h0];rcases x with⟨x1,x2,x3⟩;simp[dx,Q3,Qe,kO.vN]
lemma y6 {b:kO}(w:Qh b=true){s α β:E}(O:-1/2<=s/\s<1/2)(t:|α|<3/8)(k:|β|<3/8):b.vH.vm (Qe (ZJ b s α β) b.vN)<1/2:=by obtain⟨M,j,i,c,_,_,L,D,_,_,_⟩:=ZS w;by_cases v:s<=0;{rw[XP w v,QJ];simp only[kQ.vd,kQ.vc];by_cases e:b.vI=b.vH;{rw[<-e,kQ.vb,kQ.va j,kQ.va i];simp only[e,↓reduceIte];linarith};{rcases kQ.turn_cases M e j i c with h | h | h | h;{rw[h,kQ.va (kQ.vh j),kQ.vb,kQ.va c];linarith[(qC.mp t).2]};{rw[h,kQ.va (kQ.vh (kQ.vi j)),kQ.rdot_neg_rvec,kQ.va (kQ.vh (kQ.vi (kQ.vh c)))];linarith[(qC.mp t).1]};{rw[h,kQ.va (kQ.vh i),kQ.va (kQ.vh c),kQ.vb];linarith[(qC.mp k).2]};{rw[h,kQ.va (kQ.vh (kQ.vi i)),kQ.va (kQ.vh (kQ.vi c)),kQ.rdot_neg_rvec];linarith[(qC.mp k).1]}}};{push Not at v;rw[KA w (qQ v),QJ];simp only[kQ.vd,kQ.vc,kQ.vb,kQ.va L,kQ.va D,mul_one,qi,qf];split_ifs with e;{exact O.2};{have N:=qC.mp (QE w e t k);nlinarith}}
lemma wm {b:kO}(t:Qh b=true){s α β:E}(N:-1/2<=s/\s<=1/2)(w:|α|<3/8)(v:|β|<3/8):-1/2<=b.vI.vm (Qe (ZJ b s α β) b.vN):=by
 obtain⟨M,i,e,L,_,_,_,_,_,_,_⟩:=ZS t;by_cases k:s<=0;{rw[XP t k,QJ];simp only[kQ.vd,kQ.vc,kQ.vb,kQ.va i,kQ.va e,mul_one,qi,qf];split_ifs with c;{exact N.1};{have D:=qC.mp (QE t c w v);nlinarith}}
 . push Not at k;unfold ZJ;by_cases c:b.vI=b.vH;{simp only[c,↓reduceIte,QJ,kQ.vd,kQ.vc,kQ.vb,kQ.va (c ▸ i),kQ.va (c ▸ e),mul_one,qi,qf];linarith}
   . have j:b.vI.ortho b.vH=true:=by
      rcases kQ.turn_cases M c i e L with h | h | h | h;{exact h ▸ i};{exact h ▸ kQ.vi i};{exact h ▸ e};{exact h ▸ kQ.vi e}
     simp only[c,↓reduceIte,qz.mpr k,QJ,kQ.vd,kQ.vc,kQ.vb,kQ.va j,kQ.va i,kQ.va e,mul_one,qi,qf];have D:=qC.mp (QE t c w v);linarith
lemma K3 {m:z5}{x:E}(h:x=(m:E)*64)(i:-64<x)(j:x<64):x=0:=by have e:(-1:E)<(m:E):=by{linarith};have c:(m:E)<1:=by{linarith};have h1':(-1:z5) < m:=by{exact_mod_cast e};have h2':m<1:=by{exact_mod_cast c};have b:m=0:=by{omega};rw[b] at h;simpa using h
lemma V2 {b i:Fin 400}(hi:(b.1+1) % 400=i.1){v t:E}(S:-1/2<=v/\v<1/2)(R:-1/2<=t/\t<1/2){e c:Q6}(ht:((ZJ (Zw b) v e.1.1 e.1.2).1:ZB)=((ZJ (Zw i) t c.1.1 c.1.2).1:ZB))(hy:(ZJ (Zw b) v e.1.1 e.1.2).2.1=(ZJ (Zw i) t c.1.1 c.1.2).2.1)(hz:(ZJ (Zw b) v e.1.1 e.1.2).2.2=(ZJ (Zw i) t c.1.1 c.1.2).2.2):False:=by
 have h3:=ZU b;have h7:=ZU i;have h9:=y6 h3 S e.2.1 e.2.2;have h2:=wm h7 ⟨R.1,qQ R.2⟩ c.2.1 c.2.2
 have h8:(Zw b).vH=(Zw i).vI/\∃w:z5,(w=0\/w=1)/\
  ((Zw i).vN.1+(w:E)*64=(Zw b).vN.1+(Zw b).vH.vl.1/\(Zw i).vN.2.1=(Zw b).vN.2.1+(Zw b).vH.vl.2.1/\
   (Zw i).vN.2.2=(Zw b).vN.2.2+(Zw b).vH.vl.2.2):=by
  have D:=ZS h3
  have j:=kQ.stepNat_cast D.2.2.2.2.2.2.2.2.2.1
   D.2.2.2.2.2.2.2.2.2.2.1 D.2.2.2.2.2.2.2.2.2.2.2.2.1
  by_cases h4:b.1=399
  . have hg:b=⟨399,by omega⟩:=kj h4;have h1:i=0:=kj (by omega);have h:=V5;have k:=V4;rw[<-hg] at h;rw[<-h1] at k;simp only[JH,K1,kP.mk.injEq] at k;simp only[QT,XC,kP.mk.injEq] at h;have O:kQ.stepNat (Zw b).vH (Zw b).vt (Zw b).vy (Zw b).vz=(64,12,4):=jb h.2.1 (jb h.2.2.1 h.2.2.2.1);rw[O] at j;simp only[Q3,je] at j;refine⟨by rw[h.2.2.2.2.1,k.2.2.2.2.1],1,xP rfl,?_⟩;simp only[kO.vN,k.2.1,k.2.2.1,k.2.2.2.1,xo]
    exact⟨by push_cast at j ⊢;linarith,by push_cast at j ⊢;linarith,
     by push_cast at j ⊢;linarith⟩
  {have h6:b.1+1<400:=by{have:=b.2;omega};have h1:i=⟨b.1+1,h6⟩:=kj (show i.1=b.1+1 by have:=b.2;have:=i.2;omega);have L:=Vu b h6;simp only[JH,QT,kP.mk.injEq] at L;rw[h1];simp only[Q3,je] at j;refine⟨L.2.2.2.2.1.symm,0,xO rfl,?_⟩;simp only[kO.vN,L.2.1,L.2.2.1,L.2.2.2.1,xn,qj,qf];exact⟨by linarith,by linarith,by linarith⟩}
 rcases h8 with⟨h5,w,hw,hf,he,hd⟩;rw[<-h5] at h2;rw[k5] at ht;rcases ht with⟨m,hm⟩
 have hm':(ZJ (Zw i) t c.1.1 c.1.2).1 -
  (ZJ (Zw b) v e.1.1 e.1.2).1=(m:E)*64:=by
  have:(m:E)*64=-(ZJ (Zw b) v e.1.1 e.1.2).1 +
   (ZJ (Zw i) t c.1.1 c.1.2).1:=by
   simpa[zsmul_eq_mul] using hm
  linarith
 have hb:=Qf h3 ⟨S.1,qQ S.2⟩ e.2.1 e.2.2 0 0;have ha:=Qf h7 ⟨R.1,qQ R.2⟩ c.2.1 c.2.2 0 0;have h0:=Ql (Zw b) 0 0;have W:=Ql (Zw i) 0 0;simp only[kQ.vn,Nat.cast_zero,qg] at hb ha;have N:|(ZJ (Zw b) v e.1.1 e.1.2).1-(Zw b).vN.1|<=1/2:=by{have hl:(4:E)<=((ZI (Zw b) 0 0).1:E):=by{exact_mod_cast h0.1};have hh:((ZI (Zw b) 0 0).2:E)<=12:=by{exact_mod_cast h0.2};exact zH.mpr ⟨by linarith,by linarith⟩};have M:|(ZJ (Zw i) t c.1.1 c.1.2).1-(Zw i).vN.1|<=1/2:=by{have hl:(4:E)<=((ZI (Zw i) 0 0).1:E):=by{exact_mod_cast W.1};have hh:((ZI (Zw i) 0 0).2:E)<=12:=by{exact_mod_cast W.2};exact zH.mpr ⟨by linarith,by linarith⟩}
 cases hdir:(Zw b).vH <;>
  simp only[hdir,kQ.vm,kQ.vl,kQ.vec,Qe,xo,xW,xn,one_mul,neg_mul,qj,qf,qg] at h9 h2 hf he hd
 . have hj:0<((ZJ (Zw i) t c.1.1 c.1.2).1+(w:E)*64) -
    (ZJ (Zw b) v e.1.1 e.1.2).1:=by linarith
   have hn:((ZJ (Zw i) t c.1.1 c.1.2).1+(w:E)*64) -
    (ZJ (Zw b) v e.1.1 e.1.2).1<=2:=by
    have:=zH.mp N;have:=zH.mp M;linarith
   have hc:=K3 (m:=m+w)
    (x:=((ZJ (Zw i) t c.1.1 c.1.2).1+(w:E)*64) - (ZJ (Zw b) v e.1.1 e.1.2).1)
    (by push_cast;linarith) (by linarith) (by linarith)
   linarith
 . have hk:((ZJ (Zw i) t c.1.1 c.1.2).1+(w:E)*64) -
    (ZJ (Zw b) v e.1.1 e.1.2).1<0:=by linarith
   have hge2':-2<=((ZJ (Zw i) t c.1.1 c.1.2).1+(w:E)*64) -
    (ZJ (Zw b) v e.1.1 e.1.2).1:=by
    have:=zH.mp N;have:=zH.mp M;linarith
   have hc:=K3 (m:=m+w)
    (x:=((ZJ (Zw i) t c.1.1 c.1.2).1+(w:E)*64) - (ZJ (Zw b) v e.1.1 e.1.2).1)
    (by push_cast;linarith) (by linarith) (by linarith)
   linarith
 {linarith};{linarith};{linarith};{linarith}
lemma wu:xr Jf:=by
 rintro⟨x1,j⟩ ⟨x2,i⟩ hF;have h3:∀x:Jo,∃τ:E,0<=τ/\τ<400/\(τ:Jo)=x:=by{intro x;obtain⟨t,rfl⟩:=jT x;let n:z5:=⌊t/400⌋;have h1:(n:E)<=t/400:=xl (t/400);have h2:t/400<(n:E)+1:=xm (t/400);refine⟨t-(n:E)*400,by linarith,by linarith,?_⟩;rw[k5];refine⟨n,?_⟩;simp only[zsmul_eq_mul];ring};obtain⟨v,ho,h6,rfl⟩:=h3 x1;obtain⟨k,hn,h5,rfl⟩:=h3 x2;rw[Xi,Xi,je,je] at hF;rcases hF with⟨ht,hy,hz⟩;have hi:0<=⌊v⌋:=xp.mpr ho;have hj:⌊v⌋<400:=Int.floor_lt.mpr (by norm_num;exact h6);have hf:0<=⌊k⌋:=xp.mpr hn;have hg:⌊k⌋<400:=Int.floor_lt.mpr (by norm_num;exact h5);set N:Fin 400:=⟨⌊v⌋.toNat,by omega⟩;set S:Fin 400:=⟨⌊k⌋.toNat,by omega⟩;set s1:E:=(v-(⌊v⌋:E))-1/2;set W:E:=(k-(⌊k⌋:E))-1/2;have D:-1/2<=s1/\s1<1/2:=by{dsimp only[s1];exact⟨by linarith[xl v],by linarith[xm v]⟩};have w:-1/2<=W/\W<1/2:=by{dsimp only[W];exact⟨by linarith[xl k],by linarith[xm k]⟩};have hH:Qr v j=ZJ (Zw N) s1 j.1.1 j.1.2:=by{unfold Qr J2;have h9:⌊v⌋/400=0:=by{omega};have h7:⌊v⌋ % 400=⌊v⌋:=xX hi hj;have h8:(⟨(⌊v⌋ % 400).toNat,by omega⟩:Fin 400)=N:=kj (by simp[N,h7]);rw[h9,h8];simp[s1]};have hG:Qr k i=ZJ (Zw S) W i.1.1 i.1.2:=by{unfold Qr J2;have h9:⌊k⌋/400=0:=by{omega};have h7:⌊k⌋ % 400=⌊k⌋:=xX hf hg;have h8:(⟨(⌊k⌋ % 400).toNat,by omega⟩:Fin 400)=S:=kj (by simp[S,h7]);rw[h9,h8];simp[W]};rw[hH,hG] at ht hy hz;by_cases he:wK N.1 S.1>=2
 . exfalso;have h0:=yf N S he;set e:=Zw N;set c:=Zw S;have hu:=ZU N;have hs:=ZU S;have hP:=Qf hu ⟨D.1,qQ D.2⟩ j.2.1 j.2.2 1 e.vy;have hO:=Qf hs ⟨w.1,qQ w.2⟩ i.2.1 i.2.2 1 c.vy;have hN:=Qf hu ⟨D.1,qQ D.2⟩ j.2.1 j.2.2 2 e.vz;have hL:=Qf hs ⟨w.1,qQ w.2⟩ i.2.1 i.2.2 2 c.vz;have R:=Qf hu ⟨D.1,qQ D.2⟩ j.2.1 j.2.2 0 (e.vt % 64);have O:=Qf hs ⟨w.1,qQ w.2⟩ i.2.1 i.2.2 0 (c.vt % 64);simp only[kQ.vn,kO.vN] at hP hO hN hL R O;unfold Kz at h0;dsimp only at h0;split_ifs at h0 with hgy hgz;{simp only[jW,q5] at hgy;rcases hgy with h | h;{have h':((ZI e 1 e.vy).2:E)+1<=((ZI c 1 c.vy).1:E):=by{exact_mod_cast h};linarith};{have h':((ZI c 1 c.vy).2:E)+1<=((ZI e 1 e.vy).1:E):=by{exact_mod_cast h};linarith}};{simp only[jW,q5] at hgz;rcases hgz with h | h;{have h':((ZI e 2 e.vz).2:E)+1<=((ZI c 2 c.vz).1:E):=by{exact_mod_cast h};linarith};{have h':((ZI c 2 c.vz).2:E)+1<=((ZI e 2 e.vz).1:E):=by{exact_mod_cast h};linarith}}
   . simp only[jV,jW,q5] at h0;rcases h0 with⟨⟨hX,hW⟩,hI⟩;rw[k5] at ht;rcases ht with⟨m,hm⟩
     have hm':(ZJ c W i.1.1 i.1.2).1-(ZJ e s1 j.1.1 j.1.2).1=(m:E)*64:=by
      have:(m:E)*64=-(ZJ e s1 j.1.1 j.1.2).1+(ZJ c W i.1.1 i.1.2).1:=by{simpa[zsmul_eq_mul] using hm}
      linarith
     let r1:E:=8*(((e.vt % 64:T):E)+((ZJ e s1 j.1.1 j.1.2).1-(e.vt:E))+1);let r2:E:=8*(((c.vt % 64:T):E)+((ZJ c W i.1.1 i.1.2).1-(c.vt:E))+1);let M:z5:=m+(e.vt/64:T)-(c.vt/64:T);have hM:r2-r1=512*(M:E):=by{have hC:(e.vt:E)=64*((e.vt/64:T):E)+((e.vt % 64:T):E):=by{exact_mod_cast (xj e.vt 64).symm};have hB:(c.vt:E)=64*((c.vt/64:T):E)+((c.vt % 64:T):E):=by{exact_mod_cast (xj c.vt 64).symm};dsimp only[r1,r2,M];simp only[Int.cast_sub,Int.cast_add,Int.cast_natCast];linarith[hm',hC,hB]};have l0:=Ql e 0 (e.vt % 64);have hZ:=Ql c 0 (c.vt % 64);have hR:e.vt % 64<64:=xg _ (by omega);have hQ:c.vt % 64<64:=xg _ (by omega)
     have hU:(4:E)<=r1:=by
      have:(4:E)<=((ZI e 0 (e.vt % 64)).1:E):=by exact_mod_cast (show 4<=_ by omega)
      linarith[R.1]
     have hV:r1<=516:=by
      have:((ZI e 0 (e.vt % 64)).2:E)<=516:=by exact_mod_cast (show _<=516 by omega)
      linarith[R.2]
     have hS:(4:E)<=r2:=by
      have:(4:E)<=((ZI c 0 (c.vt % 64)).1:E):=by exact_mod_cast (show 4<=_ by omega)
      linarith[O.1]
     have hT:r2<=516:=by
      have:((ZI c 0 (c.vt % 64)).2:E)<=516:=by exact_mod_cast (show _<=516 by omega)
      linarith[O.2]
     have l3:(-1:z5)<=M:=by
      have:(-2:E)<(M:E):=by linarith
      have:(-2:z5)<M:=by exact_mod_cast this
      omega
     have l4:M<=1:=by
      have:(M:E)<2:=by linarith
      have:M<2:=by exact_mod_cast this
      omega
     have ha:M=-1\/M=0\/M=1:=by{omega};rcases ha with h4 | h4 | h4
     . rw[h4] at hM;push_cast at hM;rcases hW with h | h
       . have h':((ZI e 0 (e.vt % 64)).2:E)+1<=
          ((ZI c 0 (c.vt % 64)).1:E)+512:=by exact_mod_cast h
         linarith[R.2,O.1]
       . have h':((ZI c 0 (c.vt % 64)).2:E)+513<=
          ((ZI e 0 (e.vt % 64)).1:E):=by exact_mod_cast h
         linarith[R.1,O.2]
     . rw[h4] at hM;push_cast at hM;rcases hX with h | h
       . have h':((ZI e 0 (e.vt % 64)).2:E)+1<=
          ((ZI c 0 (c.vt % 64)).1:E):=by exact_mod_cast h
         linarith[R.2,O.1]
       . have h':((ZI c 0 (c.vt % 64)).2:E)+1<=
          ((ZI e 0 (e.vt % 64)).1:E):=by exact_mod_cast h
         linarith[R.1,O.2]
     . rw[h4] at hM;push_cast at hM;rcases hI with h | h
       . have h':((ZI e 0 (e.vt % 64)).2:E)+513<=
          ((ZI c 0 (c.vt % 64)).1:E):=by exact_mod_cast h
         linarith[R.2,O.1]
       . have h':((ZI c 0 (c.vt % 64)).2:E)+1<=
          ((ZI e 0 (e.vt % 64)).1:E)+512:=by exact_mod_cast h
         linarith[R.1,O.2]
 . have hq:N=S\/(N.1+1) % 400=S.1\/(S.1+1) % 400=N.1:=by
    unfold wK at he;dsimp only at he;by_cases hE:N=S;{exact xO hE}
    . right
      have l5:N.1≠S.1:=fun h=>hE (kj h);have h1:=N.2;have h2:=S.2;split_ifs at he <;> omega
   rcases hq with hd | l2 | l1
   . have hp:⌊v⌋=⌊k⌋:=by
      have hv:⌊v⌋.toNat=⌊k⌋.toNat:=zA Fin.val hd;omega
     rw[<-hd] at ht hy hz;set b:=Zw N;have hb:=ZU N;have hK:=Qf hb ⟨D.1,qQ D.2⟩ j.2.1 j.2.2 0 0;have hJ:=Qf hb ⟨w.1,qQ w.2⟩ i.2.1 i.2.2 0 0;have hD:=Ql b 0 0;simp only[kQ.vn,Nat.cast_zero,qg] at hK hJ;have hl:(4:E)<=((ZI b 0 0).1:E):=by{exact_mod_cast hD.1};have hh:((ZI b 0 0).2:E)<=12:=by{exact_mod_cast hD.2};rw[k5] at ht;rcases ht with⟨m,hm⟩
     have hm':(ZJ b W i.1.1 i.1.2).1-(ZJ b s1 j.1.1 j.1.2).1=(m:E)*64:=by
      have:(m:E)*64=-(ZJ b s1 j.1.1 j.1.2).1+(ZJ b W i.1.1 i.1.2).1:=by{simpa[zsmul_eq_mul] using hm}
      linarith
     have hY:=K3 hm' (by linarith) (by linarith)
     have hr:ZJ b s1 j.1.1 j.1.2=ZJ b W i.1.1 i.1.2:=
      jb (by linarith) (jb hy hz)
     have hc:=wD hb ⟨D.1,qQ D.2⟩ j.2.1 j.2.2;have hA:=wD hb ⟨w.1,qQ w.2⟩ i.2.1 i.2.2;rw[hr] at hc;have L:(s1,j.1.1,j.1.2)=(W,i.1.1,i.1.2):=hc.symm.trans hA;simp only[je] at L;have hx:j=i:=j8 (jb L.2.1 L.2.2);have hk:v=k:=by{have hw:(v-(⌊v⌋:E))-1/2=(k-(⌊k⌋:E))-1/2:=L.1;rw[hp] at hw;linarith};exact jb (zA ((↑):E->Jo) hk) hx
   {exact qN (V2 l2 D w ht hy hz) id};{exact qN (V2 l1 w D ht.symm hy.symm hz.symm) id}
lemma ZQ:xr o:=by intro x y h;unfold o at h;simp only[je] at h;have e:=ZD.injective h.2;have c:Jf (ZG.symm x.1,x.2)=Jf (ZG.symm y.1,y.2):=jb h.1 e;have b:=wu c;simp only[je] at b;exact jb (ZG.symm.injective b.1) b.2
lemma VG {X Y:Type*}[zl X][zl Y]{f:X->Y}(O:xr f)(N:∀b:X,∃W:Set Y,zD W/\f b∈W/\∃g:W->X,zh g/\∀y:W,f (g y)=y.1):zG f:=by intro U hU;rw[zy];rintro h1 ⟨b,h0,rfl⟩;obtain⟨W,h,v,g,e,L⟩:=N b;have t:g ⟨f b,v⟩=b:=O (L ⟨f b,v⟩);let V:Set Y:={y | ∃c:y∈W,g ⟨y,c⟩∈U};have i:zD V:=by{have M:zD (g ⁻¹' U):=hU.preimage e;have D:V=j9 '' (g ⁻¹' U):=by{ext y;constructor;{rintro⟨c,k⟩;exact⟨⟨y,c⟩,k,rfl⟩};{rintro⟨⟨y',S⟩,R,rfl⟩;exact⟨S,R⟩}};rw[D];exact h.isOpenEmbedding_subtypeVal.isOpenMap _ M};have j:f b∈V:=⟨v,by rwa[t]⟩;have w:V⊆f '' U:=by{rintro y ⟨c,k⟩;exact⟨g ⟨y,c⟩,k,L ⟨y,c⟩⟩};exact kf (i.mem_nhds j) w
lemma Ko (i:E):∃(U:Set ZB) (h5:zD U) (h2:(i:ZB)∈U) (S:U->E),zh S/\S ⟨(i:ZB),h2⟩=i/\(∀u:U,(S u:ZB)=u.1):=by
 let R:Set E:=xK (i-16) (i+16);have j:zD R:=isOpen_Ioo;have k:zG ((↑):E->ZB):=k6;have L:zh ((↑):E->ZB):=jS;let U:Set ZB:=((↑):E->ZB) '' R;have O:zD U:=k R j;have t:(i:ZB)∈U:=⟨i,⟨by linarith,by linarith⟩,rfl⟩
 have h4:Set.InjOn ((↑):E->ZB) R:=by
  intro a w b hb D;rw[k5] at D;rcases D with⟨m,hm⟩
  have hm':b-a=(m:E)*64:=by
   have:(m:E)*64=-a+b:=by simpa[zsmul_eq_mul] using hm
   linarith
  have h0:=K3 hm' (by linarith[w.1,w.2,hb.1,hb.2])
   (by linarith[w.1,w.2,hb.1,hb.2])
  linarith
 let f:R->U:=fun a=>⟨(a.1:ZB),⟨a.1,a.2,rfl⟩⟩;have N:zh f:=j4 (L.comp J) _;have c:kt f:=by{refine⟨fun a b D=>j8 (h4 a.2 b.2 (zA j9 D)),?_⟩;rintro⟨u,a,w,rfl⟩;exact⟨⟨a,w⟩,rfl⟩};have M:zG f:=by{intro V hV;rw[qJ];refine⟨((↑):E->ZB) '' (j9 '' V),k _ (j.isOpenEmbedding_subtypeVal.isOpenMap V hV),?_⟩;ext ⟨u,hu⟩;constructor;{rintro⟨a,⟨⟨a',W⟩,v,rfl⟩,h1⟩;exact⟨⟨a',W⟩,v,j8 h1⟩};{rintro⟨⟨a',W⟩,v,h1⟩;exact⟨a',⟨⟨a',W⟩,v,rfl⟩,zA j9 h1⟩}}
 let e:R≃ₜU:=
  {toEquiv:=xv f c,continuous_toFun:=N
   continuous_invFun:=by
    rw[continuous_def];intro V hV;have h3:(xv f c).symm ⁻¹' V=f '' V:=by{ext u;constructor;{intro h;exact⟨(xv f c).symm u,h,(xv f c).apply_symm_apply u⟩};{rintro⟨a,w,rfl⟩;change (xv f c).symm ((xv f c) a)∈V;rwa[Equiv.symm_apply_apply]}};change zD ((xv f c).symm ⁻¹' V)
    rw[h3];exact M V hV}
 refine⟨U,O,t,fun u=>(e.symm u).1,kE e.symm.continuous,?_,?_⟩
 . have:e.symm ⟨(i:ZB),t⟩=⟨i,⟨by linarith,by linarith⟩⟩:=
    e.injective (by rw[e.apply_symm_apply];rfl)
   exact zA j9 this
 {intro u;exact zA j9 (e.apply_symm_apply u)}
lemma w6 (e:E)(t:Q6)(hi:(⌊e⌋:E)<e):∃W:Set (ZB×(E×E)),zD W/\Jf ((e:Jo),t)∈W/\∃g:W->Jo×Q6,zh g/\∀y:W,Jf (g y)=y.1:=by
 let h:=Qr e t;obtain⟨Ut,h2,O,L,M,R,h1⟩:=Ko h.1;let k:z5:=⌊e⌋;let q:z5:=k/400;let i:Fin 400:=⟨(k % 400).toNat,by omega⟩;let b:=Zw i;have hb:=ZU i;let N:E:=(e-(k:E))-1/2;have hc:-1/2<N/\N<1/2:=by{dsimp only[N,k];exact⟨by linarith,by linarith[xm e]⟩};let c:R3->R3:=fun v=>(v.1-64*(q:E),v.2.1,v.2.2);have j:zh c:=(z7.sub Q).prodMk ((kG z6).prodMk (kF z6));let W:Set (ZB×(E×E)):={z | ∃hz:z.1∈Ut,c (L ⟨z.1,hz⟩,z.2.1,z.2.2)∈Jz b}
 have h7:zD W:=by
  let h4:Set (ZB×(E×E)):=Ut×ˢxw;have h3:zD h4:=h2.prod zC;let h8:h4->R3:=fun w=>c (L ⟨w.1.1,w.2.1⟩,w.1.2.1,w.1.2.2)
  have h0:zh h8:=j.comp
   ((M.comp (j4 (kG J) _)).prodMk ((kG (kF J)).prodMk (kF (kF J))))
  have he:W=j9 '' (h8 ⁻¹' Jz b):=by{ext z;constructor;{rintro⟨hz,ha⟩;exact⟨⟨z,hz,trivial⟩,ha,rfl⟩};{rintro⟨⟨z',hf,_⟩,ha,rfl⟩;exact⟨hf,ha⟩}};rw[he];exact h3.isOpenEmbedding_subtypeVal.isOpenMap _ ((gC b).preimage h0)
 have h9:Jf ((e:Jo),t)∈W:=by{rw[Xi];refine⟨O,?_⟩;change c (L ⟨h.1,O⟩,h.2.1,h.2.2)∈Jz b;rw[R];have hg:c h=ZJ b N t.1.1 t.1.2:=by{simp[c,h,Qr,J2,k,q,i,b,N]};rw[hg];exact wP hb hc t.2.1 t.2.2}
 let g:W->Jo×Q6:=fun w=>
  let v:=c (L ⟨w.1.1,w.2.1⟩,w.1.2.1,w.1.2.2);let r:=JQ b v;have S:=Vf hb w.2.2
  ((((k:E)+(r.1+1/2):E):Jo),⟨(r.2.1,r.2.2),⟨S.2.1,S.2.2.1⟩⟩)
 refine⟨W,h7,h9,g,?_,?_⟩
 . have h6:zh (fun w:W=>c (L ⟨w.1.1,w.2.1⟩,w.1.2.1,w.1.2.2)):=j.comp
    ((M.comp (j4 (kG J) _)).prodMk ((kG (kF J)).prodMk (kF (kF J))))
   have D:zh (fun w:W=>JQ b (c (L ⟨w.1.1,w.2.1⟩,w.1.2.1,w.1.2.2))):=(wk b).comp_continuous h6 (fun w=>w.2.2)
   exact (jS.comp (Q.add ((kG D).add Q))).prodMk
    (j4 ((kG (kF D)).prodMk (kF (kF D))) _)
 . intro w;dsimp only[g];rw[Xi];have S:=Vf hb w.2.2;let v:=c (L ⟨w.1.1,w.2.1⟩,w.1.2.1,w.1.2.2);let r:=JQ b v
   have h5:(k:E)+(r.1+1/2)∈xJ (k:E) ((k:E)+1):=
    ⟨by linarith[S.1.1],by linarith[S.1.2]⟩
   rw[QU k h5];have hd:((k:E)+(r.1+1/2)-(k:E))-1/2=r.1:=by ring
   have hh:J2 k ((k:E)+(r.1+1/2))
    ⟨(r.2.1,r.2.2),⟨S.2.1,S.2.2.1⟩⟩=(L ⟨w.1.1,w.2.1⟩,w.1.2.1,w.1.2.2):=by
    unfold J2;dsimp only;rw[hd];change (64*(q:E)+(ZJ b r.1 r.2.1 r.2.2).1,(ZJ b r.1 r.2.1 r.2.2).2.1,(ZJ b r.1 r.2.1 r.2.2).2.2)=_;rw[S.2.2.2];simp[c]
   rw[hh];exact jb (h1 ⟨w.1.1,w.2.1⟩) rfl
lemma wX (h2:E)(i:Q6)(hh:h2=(⌊h2⌋:E)):∃W:Set (ZB×(E×E)),zD W/\Jf ((h2:Jo),i)∈W/\∃g:W->Jo×Q6,zh g/\∀y:W,Jf (g y)=y.1:=by
 let S:=Qr h2 i;obtain⟨Ut,hu,hi,O,hb,hk,hc⟩:=Ko S.1;let k:z5:=⌊h2⌋;let q2:z5:=k/400;let i2:Fin 400:=⟨(k % 400).toNat,by omega⟩;let t:=Zw i2;have ho:=ZU i2;let q1:z5:=(k-1)/400;let i1:Fin 400:=⟨((k-1) % 400).toNat,by omega⟩;let j:=Zw i1;have hP:=ZU i1;let d:=t.vI;let n1:=t.vJ;let n2:=t.vK;let m:R3:=(64*(q2:E)+(Q3 t.vN (kQ.vk (-1/2) d)).1,(Q3 t.vN (kQ.vk (-1/2) d)).2.1,(Q3 t.vN (kQ.vk (-1/2) d)).2.2)
 have R:j.vH=d/\j.vL=n1/\j.vM=n2/\
  (64*(q1:E)+(Q3 j.vN (kQ.vk (1/2) j.vH)).1,(Q3 j.vN (kQ.vk (1/2) j.vH)).2.1,
   (Q3 j.vN (kQ.vk (1/2) j.vH)).2.2)=m:=by
  have hr:=QU (k-1)
   (show (k:E)∈xJ ((k-1:z5):E) (((k-1:z5):E)+1) by push_cast;constructor <;> linarith)
   Xk
  have hT:=QU k
   (show (k:E)∈xJ (k:E) ((k:E)+1) by constructor <;> linarith)
   Xk
  have h1:=hr.symm.trans hT;unfold J2 at h1;have ld:((k:E)-((k-1:z5):E))-1/2=1/2:=by{push_cast;ring};have hF:((k:E)-(k:E))-1/2=-1/2:=by{ring};dsimp only at h1;rw[ld,hF] at h1
  change (64*(q1:E)+(ZJ j (1/2) 0 0).1,(ZJ j (1/2) 0 0).2.1,(ZJ j (1/2) 0 0).2.2)=
   (64*(q2:E)+(ZJ t (-1/2) 0 0).1,(ZJ t (-1/2) 0 0).2.1,(ZJ t (-1/2) 0 0).2.2) at h1
  rw[Ve hP,Kk ho] at h1;have hd:∀hq:kQ,kQ.vk (0:E) hq=(0,0,0):=fun hq=>by{simp[kQ.vk]};simp only[hd,Q3,qf] at h1;have ha:j.vH=d/\j.vL=n1/\j.vM=n2:=by{by_cases h0:k % 400=0;{have hU:i2=0:=kj (by simp[i2,h0]);have lf:(k-1) % 400=399:=by{omega};have hB:i1=⟨399,by omega⟩:=kj (by simp[i1,lf]);have hl:=V5;have hx:=V4;simp only[QT,XC,kP.mk.injEq] at hl;simp only[JH,K1,kP.mk.injEq] at hx;dsimp only[d,n1,n2,j,t];rw[hB,hU,hl.2.2.2.2.1,hl.2.2.2.2.2.1,hl.2.2.2.2.2.2,hx.2.2.2.2.1,hx.2.2.2.2.2.1,hx.2.2.2.2.2.2];exact⟨rfl,rfl,rfl⟩};{have l9:0<=(k-1) % 400:=Int.emod_nonneg (k-1) (by norm_num);have lh:0<=k % 400:=Int.emod_nonneg k (by norm_num);have lj:k % 400<400:=Int.emod_lt_of_pos k (by norm_num);have hj:i1.1+1<400:=by{dsimp[i1];omega};have hJ:i2=⟨i1.1+1,hj⟩:=kj (by dsimp[i1,i2];omega);have hg:=Vu i1 hj;simp only[JH,QT,kP.mk.injEq] at hg;dsimp only[d,n1,n2,j,t];rw[hJ,hg.2.2.2.2.1,hg.2.2.2.2.2.1,hg.2.2.2.2.2.2];exact⟨rfl,rfl,rfl⟩}};refine⟨ha.1,ha.2.1,ha.2.2,?_⟩;simpa[m,Q3] using h1
 let N:Set R3:={v:R3 | |d.vm (Qe v m)|<1/8} ∩
  ({v:R3 | |n1.vm (Qe v m)|<3/8} ∩ {v:R3 | |n2.vm (Qe v m)|<3/8})
 have M:∀hq:kQ,zh (fun v:R3=>hq.vm (Qe v m)):=fun hq=>by{simp only[kQ.vm,Qe];fun_prop}
 have hp:zD N:=(zB (M d).abs Q).inter
  ((zB (M n1).abs Q).inter (zB (M n2).abs Q))
 let c:E->E->E:=fun α β=>
  if j.vI=j.vH then 1 else 2*(1/2-((j.vJ.dot j.vH:E)*α+(j.vK.dot j.vH:E)*β))
 let b:E->E->E:=fun α β=>
  if t.vI=t.vH then 1 else 2*(1/2-((t.vJ.dot t.vH:E)*α+(t.vK.dot t.vH:E)*β))
 have h4:∀{α β:E},|α|<3/8->|β|<3/8->1/4<c α β:=by{intro α β hE hD;dsimp only[c];split_ifs with h;{norm_num};{have:=(qC.mp (QE hP h hE hD)).2;linarith}};have h3:∀{α β:E},|α|<3/8->|β|<3/8->1/4<b α β:=by{intro α β hE hD;dsimp only[b];split_ifs with h;{norm_num};{have:=(qC.mp (QE ho h hE hD)).2;linarith}};let W:Set (ZB×(E×E)):={z | ∃hz:z.1∈Ut,(O ⟨z.1,hz⟩,z.2.1,z.2.2)∈N}
 have hC:zD W:=by
  let hA:Set (ZB×(E×E)):=Ut×ˢxw;have hv:zD hA:=hu.prod zC;let hI:hA->R3:=fun w=>(O ⟨w.1.1,w.2.1⟩,w.1.2.1,w.1.2.2)
  have hm:zh hI:=(hb.comp (j4 (kG J) _)).prodMk
   ((kG (kF J)).prodMk (kF (kF J)))
  have hX:W=j9 '' (hI ⁻¹' N):=by{ext z;constructor;{rintro⟨hz,hN⟩;exact⟨⟨z,hz,trivial⟩,hN,rfl⟩};{rintro⟨⟨z',la,_⟩,hN,rfl⟩;exact⟨la,hN⟩}};rw[hX];exact hv.isOpenEmbedding_subtypeVal.isOpenMap _ (hp.preimage hm)
 obtain⟨_,l2,l1,hG,_,_,_,_,_,_,_⟩:=ZS ho
 have hK:Jf ((h2:Jo),i)∈W:=by
  rw[Xi];refine⟨hi,?_⟩;change (O ⟨S.1,hi⟩,S.2.1,S.2.2)∈N;rw[hk];have lg:S=Qr (k:E) i:=by{dsimp[S,k];rw[<-hh]};rw[lg,QU k (show (k:E)∈xJ (k:E) ((k:E)+1) by constructor <;> linarith)];unfold J2;have hF:((k:E)-(k:E))-1/2=-1/2:=by{ring};dsimp only;rw[hF];change (64*(q2:E)+(ZJ t (-1/2) i.1.1 i.1.2).1,(ZJ t (-1/2) i.1.1 i.1.2).2.1,(ZJ t (-1/2) i.1.1 i.1.2).2.2)∈N;rw[Kk ho]
  have l5:Qe
   (64*(q2:E)+(Q3 t.vN (Q3 (kQ.vk (-1/2) d) (Q3 (kQ.vk i.1.1 n1) (kQ.vk i.1.2 n2)))).1,(Q3 t.vN (Q3 (kQ.vk (-1/2) d) (Q3 (kQ.vk i.1.1 n1) (kQ.vk i.1.2 n2)))).2.1,(Q3 t.vN (Q3 (kQ.vk (-1/2) d) (Q3 (kQ.vk i.1.1 n1) (kQ.vk i.1.2 n2)))).2.2) m=
   Q3 (kQ.vk i.1.1 n1) (kQ.vk i.1.2 n2):=by
   simp[m,Qe,Q3]
  change |d.vm _|<1/8/\|n1.vm _|<3/8/\|n2.vm _|<3/8;rw[l5];dsimp only[d,n1,n2,t];simp only[kQ.vd,kQ.vc,kQ.vb,kQ.va l2,kQ.va l1,kQ.va hG,kQ.va (kQ.vh hG),mul_one,qi,qf,qg];exact⟨by norm_num,i.2.1,i.2.2⟩
 let g:W->Jo×Q6:=fun w=>
  let v:R3:=(O ⟨w.1.1,w.2.1⟩,w.1.2.1,w.1.2.2);let dv:=Qe v m;let e:=d.vm dv;let α:=n1.vm dv;let β:=n2.vm dv;let τ:E:=(k:E)+if e<=0 then e/c α β else e/b α β
  ((τ:Jo),⟨(α,β),⟨w.2.2.2.1,w.2.2.2.2⟩⟩)
 refine⟨W,hC,hK,g,?_,?_⟩
 . have h9:zh (fun w:W=>(O ⟨w.1.1,w.2.1⟩,w.1.2.1,w.1.2.2)):=(hb.comp (j4 (kG J) _)).prodMk
    ((kG (kF J)).prodMk (kF (kF J)))
   have h7:zh (fun w:W=>d.vm (Qe (O ⟨w.1.1,w.2.1⟩,w.1.2.1,w.1.2.2) m)):=(M d).comp h9;have h6:zh (fun w:W=>n1.vm (Qe (O ⟨w.1.1,w.2.1⟩,w.1.2.1,w.1.2.2) m)):=(M n1).comp h9;have h5:zh (fun w:W=>n2.vm (Qe (O ⟨w.1.1,w.2.1⟩,w.1.2.1,w.1.2.2) m)):=(M n2).comp h9
   have ht:zh (fun w:W=>c (n1.vm (Qe (O ⟨w.1.1,w.2.1⟩,w.1.2.1,w.1.2.2) m))
    (n2.vm (Qe (O ⟨w.1.1,w.2.1⟩,w.1.2.1,w.1.2.2) m))):=by
    dsimp only[c];split_ifs;{exact Q};{exact Q.mul (Q.sub ((Q.mul h6).add (Q.mul h5)))}
   have hs:zh (fun w:W=>b (n1.vm (Qe (O ⟨w.1.1,w.2.1⟩,w.1.2.1,w.1.2.2) m))
    (n2.vm (Qe (O ⟨w.1.1,w.2.1⟩,w.1.2.1,w.1.2.2) m))):=by
    dsimp only[b];split_ifs;{exact Q};{exact Q.mul (Q.sub ((Q.mul h6).add (Q.mul h5)))}
   have hW:=h7.div ht fun w=>ne_of_gt (by linarith[h4 w.2.2.2.1 w.2.2.2.2]);have hV:=h7.div hs fun w=>ne_of_gt (by linarith[h3 w.2.2.2.1 w.2.2.2.2])
   have li:=kh hW hV h7 Q (fun w hw=>by
    have lc:d.vm (Qe (O ⟨w.1.1,w.2.1⟩,w.1.2.1,w.1.2.2) m)=0:=hw
    simp[lc])
   exact (jS.comp (Q.add li)).prodMk (j4 (h6.prodMk h5) _)
 . intro w;dsimp only[g];rw[Xi];let v:R3:=(O ⟨w.1.1,w.2.1⟩,w.1.2.1,w.1.2.2);let dv:=Qe v m;let e:=d.vm dv;let α:=n1.vm dv;let β:=n2.vm dv;have lb:=qC.mp (show |e|<1/8 from w.2.2.1);have L:|α|<3/8:=w.2.2.2.1;have D:|β|<3/8:=w.2.2.2.2;have l8:=kQ.basis_decomp l2 l1 hG dv
   have hy:v=Q3 m (Q3 (kQ.vk e d)
    (Q3 (kQ.vk α n1) (kQ.vk β n2))):=by
    rw[<-l8];simp[dv,Q3,Qe]
   by_cases hn:e<=0
   . change (((Qr ((k:E)+if e<=0 then e/c α β else e/b α β) ⟨(α,β),⟨L,D⟩⟩).1:ZB),((Qr ((k:E)+if e<=0 then e/c α β else e/b α β) ⟨(α,β),⟨L,D⟩⟩).2.1,(Qr ((k:E)+if e<=0 then e/c α β else e/b α β) ⟨(α,β),⟨L,D⟩⟩).2.2))=w.1;rw[zX hn];have l4:=h4 L D;have l0:-1/2<e/c α β:=by{rw[lt_div_iff₀ (by linarith)];linarith};have hZ:e/c α β<=0:=div_nonpos_of_nonpos_of_nonneg hn (by linarith)
     have h8:(k:E)+e/c α β∈
      xJ ((k-1:z5):E) (((k-1:z5):E)+1):=by
      push_cast;constructor <;> linarith
     rw[QU (k-1) h8];let s:E:=((k:E)+e/c α β-((k-1:z5):E))-1/2;have he:s=1/2+e/c α β:=by{dsimp only[s];push_cast;ring};have hQ:0<=s:=by{linarith};have hO:=KA hP (α:=α) (β:=β) hQ
     have hL:(if j.vI=j.vH then s else ((j.vJ.dot j.vH:E)*α+(j.vK.dot j.vH:E)*β) +(2*s)*(1/2-((j.vJ.dot j.vH:E)*α+(j.vK.dot j.vH:E)*β)))=
      1/2+e:=by
      rw[he];dsimp only[c] at l4 ⊢;split_ifs with l7;{ring}
      . rw[zY l7] at l4;set u:E:=(j.vJ.dot j.vH:E)*α+(j.vK.dot j.vH:E)*β;have hH:2*(1/2-u)≠0:=by linarith
        calc u+2*(1/2+e/(2*(1/2-u)))*(1/2-u)
         _ = u+(1/2-u)+(e/(2*(1/2-u)))*(2*(1/2-u)):=by ring
         _ = 1/2+e:=by rw[div_mul_cancel₀ _ hH];ring
     have hf:J2 (k-1) ((k:E)+e/c α β)
      ⟨(α,β),⟨L,D⟩⟩=v:=by
      change (64*(q1:E)+(ZJ j s α β).1,(ZJ j s α β).2.1,(ZJ j s α β).2.2)=v;rw[hO,hL,hy,<-R.2.2.2,R.1,R.2.1,R.2.2.1];simp only[Q3,kQ.vk,je];exact⟨by ring,by ring,by ring⟩
     rw[hf];exact jb (hc ⟨w.1.1,w.2.1⟩) rfl
   . push Not at hn;change (((Qr ((k:E)+if e<=0 then e/c α β else e/b α β) ⟨(α,β),⟨L,D⟩⟩).1:ZB),((Qr ((k:E)+if e<=0 then e/c α β else e/b α β) ⟨(α,β),⟨L,D⟩⟩).2.1,(Qr ((k:E)+if e<=0 then e/c α β else e/b α β) ⟨(α,β),⟨L,D⟩⟩).2.2))=w.1;rw[zY (qz.mpr hn)];have l3:=h3 L D;have hY:e/b α β<1/2:=by{rw[div_lt_iff₀ (by linarith)];linarith};have hS:0<e/b α β:=div_pos hn (by linarith)
     have h8:(k:E)+e/b α β∈xJ (k:E) ((k:E)+1):=
      ⟨by linarith,by linarith⟩
     rw[QU k h8];let s:E:=((k:E)+e/b α β-(k:E))-1/2;have he:s=-1/2+e/b α β:=by{dsimp only[s];ring};have hR:s<=0:=by{linarith};have hO:=XP ho (α:=α) (β:=β) hR
     have hM:(if t.vI=t.vH then s else -1/2+(2*s+1)*(1/2-((t.vJ.dot t.vH:E)*α+(t.vK.dot t.vH:E)*β)))=
      -1/2+e:=by
      rw[he];dsimp only[b] at l3 ⊢;split_ifs with l6;{ring}
      . rw[zY l6] at l3;set u:E:=(t.vJ.dot t.vH:E)*α+(t.vK.dot t.vH:E)*β;have hH:2*(1/2-u)≠0:=by linarith
        calc -1/2+(2*(-1/2+e/(2*(1/2-u)))+1)*(1/2-u)
         _ = -1/2+(e/(2*(1/2-u)))*(2*(1/2-u)):=by ring
         _ = -1/2+e:=by rw[div_mul_cancel₀ _ hH]
     have hf:J2 k ((k:E)+e/b α β)
      ⟨(α,β),⟨L,D⟩⟩=v:=by
      change (64*(q2:E)+(ZJ t s α β).1,(ZJ t s α β).2.1,(ZJ t s α β).2.2)=v;rw[hO,hM,hy];simp only[m,d,n1,n2,Q3,kQ.vk,je];exact⟨by ring,by ring,by ring⟩
     rw[hf];exact jb (hc ⟨w.1.1,w.2.1⟩) rfl
lemma gH:zG Jf:=by refine VG wu ?_;rintro⟨h,c⟩;obtain⟨b,rfl⟩:=jT h;by_cases e:(⌊b⌋:E)<b;{exact w6 b c e};{exact wX b c (zJ (qw.mp e) (xl b))}
lemma Xm:zG o:=by have b:o=(Prod.map id ZH) ∘ Jf ∘ (Prod.map ZG.symm id):=by{ext ⟨θ,p⟩ <;> rfl};rw[b];exact ((IsOpenMap.id.prodMap ZD.isOpenMap).comp gH).comp (ZG.symm.isOpenMap.prodMap IsOpenMap.id)
end P
namespace P
section FlatCube
variable {G:Type*} [Group G]
def W4 (e:Bool->Bool->G)(c:Bool->Bool->G)(b:Bool->Bool->G)(u v:Bool×Bool×Bool):G:=
 let j:G:=if u.1=v.1 then 1 else if u.1=false then e u.2.1 u.2.2 else (e u.2.1 u.2.2)⁻¹
 let i:G:=if u.2.1=v.2.1 then 1 else if u.2.1=false then c v.1 u.2.2 else (c v.1 u.2.2)⁻¹
 let h:G:=if u.2.2=v.2.2 then 1 else if u.2.2=false then b v.1 v.2.1 else (b v.1 v.2.1)⁻¹
 j*i*h
def XY (e:Bool->Bool->G)(c:Bool->Bool->G)(b:Bool->Bool->G)(u:Bool×Bool×Bool):G:=(if u.1 then e false false else 1) *(if u.2.1 then c u.1 false else 1) *(if u.2.2 then b u.1 u.2.1 else 1)
lemma XE (h e i:Bool->Bool->G)(ht:∀a:Bool,e a false*i a true=i a false*e a true)(hy:∀b:Bool,h b false*i true b=i false b*h b true)(W:∀c:Bool,h false c*e true c=e false c*h true c)(u v:Bool×Bool×Bool):W4 h e i u v=(XY h e i u)⁻¹*XY h e i v:=by
 have t:∀(a1 a2 b c:Bool),(if a1=a2 then (1:G) else if a1=false then h b c else (h b c)⁻¹)=
  (XY h e i (a1,b,c))⁻¹*XY h e i (a2,b,c):=by
  suffices h01:∀(b c:Bool),
   XY h e i (false,b,c)*h b c=XY h e i (true,b,c) by
   intro a1 a2 b c;cases a1 <;> cases a2;{simp};{simp only[jX,↓reduceIte,eq_inv_mul_iff_mul_eq];exact h01 b c};{simp only[Bool.true_eq_false,↓reduceIte,eq_inv_mul_iff_mul_eq];rw[<-h01 b c];group};{simp}
  intro b c;cases b <;> cases c <;> simp only[XY,jX,↓reduceIte,one_mul,mul_one];{exact (hy false).symm};{exact (W false).symm}
  . calc e false false*i false true*h true true
     _ = e false false*(i false true*h true true):=by group
     _ = e false false*(h true false*i true true):=by rw[<-hy true]
     _ = (e false false*h true false)*i true true:=by group
     _ = (h false false*e true false)*i true true:=by rw[W false]
 have k:∀(a D M c:Bool),(if D=M then (1:G) else if D=false then e a c else (e a c)⁻¹)=
  (XY h e i (a,D,c))⁻¹*XY h e i (a,M,c):=by
  suffices h01:∀(a c:Bool),
   XY h e i (a,false,c)*e a c=XY h e i (a,true,c) by
   intro a D M c;cases D <;> cases M;{simp};{simp only[jX,↓reduceIte,eq_inv_mul_iff_mul_eq];exact h01 a c};{simp only[Bool.true_eq_false,↓reduceIte,eq_inv_mul_iff_mul_eq];rw[<-h01 a c];group};{simp}
  intro a c;cases a <;> cases c <;> simp only[XY,jX,↓reduceIte,one_mul,mul_one];{exact (ht false).symm};{rw[mul_assoc,<-ht true,<-mul_assoc]}
 have j:∀(a b w L:Bool),(if w=L then (1:G) else if w=false then i a b else (i a b)⁻¹)=
  (XY h e i (a,b,w))⁻¹*XY h e i (a,b,L):=by
  intro a b w L;cases a <;> cases b <;> cases w <;> cases L <;> simp[XY] <;> group
 rcases u with⟨u1,S,O⟩;rcases v with⟨N,R,v3⟩;unfold W4;dsimp only;rw[t u1 N S O,k N S R O,j N R O v3];group
lemma Wm (i h e:Bool->Bool->G)(t:∀a:Bool,h a false*e a true=e a false*h a true)(k:∀b:Bool,i b false*e true b=e false b*i b true)(j:∀c:Bool,i false c*h true c=h false c*i true c)(u v w:Bool×Bool×Bool):W4 i h e u v*W4 i h e v w=W4 i h e u w:=by rw[XE i h e t k j u v,XE i h e t k j v w,XE i h e t k j u w];group
end FlatCube
end P
namespace P
open Set Topology
def Zx:E:=1/32
def Xu (c:T×T×T):Set (ZB×(E×E)):=
 {p | (∃r:E,(r:ZB)=p.1/\(c.1:E)-Zx<r/\r<(c.1:E)+1+Zx)/\(c.2.1:E)-Zx<p.2.1/\p.2.1<(c.2.1:E)+1+Zx/\(c.2.2:E)-Zx<p.2.2/\p.2.2<(c.2.2:E)+1+Zx}
lemma W2 (c:T×T×T):zD (Xu c):=by
 have h:zD {t:ZB | ∃r:E,(r:ZB)=t/\
  (c.1:E)-Zx<r/\r<(c.1:E)+1+Zx}:=by
  have j:{t:ZB | ∃r:E,(r:ZB)=t/\(c.1:E)-Zx<r/\r<(c.1:E)+1+Zx}=
   ((↑):E->ZB) '' xK ((c.1:E)-Zx) ((c.1:E)+1+Zx):=by
   ext t;simp only[xC,xA,mem_Ioo];constructor;{rintro⟨r,h,e,b⟩;exact⟨r,⟨e,b⟩,h⟩};{rintro⟨r,⟨e,b⟩,h⟩;exact⟨r,h,e,b⟩}
  rw[j];exact k6 _ isOpen_Ioo
 have e:zD (xK ((c.2.1:E)-Zx) ((c.2.1:E)+1+Zx)):=isOpen_Ioo;have b:zD (xK ((c.2.2:E)-Zx) ((c.2.2:E)+1+Zx)):=isOpen_Ioo
 have i:=(h.preimage z7).inter
  ((e.preimage (kG z6)).inter (b.preimage (kF z6)))
 convert i using 1
 ext p;simp only[Xu,xC,mem_inter_iff,xB,Function.comp_apply,mem_Ioo]
 tauto
lemma JN {a b:T}{x:E}(k:(a:E)-Zx<x/\x<(a:E)+1+Zx)(j:(b:E)-Zx<x/\x<(b:E)+1+Zx):a=b\/(a+1=b/\|x-(b:E)|<Zx)\/(b+1=a/\|x-(a:E)|<Zx):=by
 unfold Zx at k j ⊢;by_cases i:a=b;{exact xO i}
 . by_cases t:a<b
   . have e:b<=a+1:=by
      by_contra h;have h2':(a:E)+2<=(b:E):=by{exact_mod_cast (show a+2<=b by omega)};linarith
     have c:a+1=b:=by{omega};refine xP (xO ⟨c,qC.mpr ⟨?_,?_⟩⟩);{linarith}
     . have:(b:E)=(a:E)+1:=by exact_mod_cast c.symm
       linarith
   . have e:a<=b+1:=by
      by_contra h;have h2':(b:E)+2<=(a:E):=by{exact_mod_cast (show b+2<=a by omega)};linarith
     have c:b+1=a:=by{omega};refine xP (xP ⟨c,qC.mpr ⟨?_,?_⟩⟩);{linarith}
     . have:(a:E)=(b:E)+1:=by exact_mod_cast c.symm
       linarith
lemma JC {c b:E}:(c:ZB)=(b:ZB)↔∃k:z5,b=c+(k:E)*64:=by rw[k5,AddSubgroup.mem_zmultiples_iff];constructor;{rintro⟨k,e⟩;refine⟨k,?_⟩;simp only[zsmul_eq_mul] at e;linarith};{rintro⟨k,e⟩;refine⟨k,?_⟩;simp only[zsmul_eq_mul];linarith}
lemma XL {a b:T}(ha:a<64)(hb:b<64){t:ZB}(h1:∃w:E,(w:ZB)=t/\(a:E)-Zx<w/\w<(a:E)+1+Zx)(h2:∃i:E,(i:ZB)=t/\(b:E)-Zx < i/\i<(b:E)+1+Zx):a=b\/((a+1) % 64=b/\∃r:E,(r:ZB)=t/\|r-(b:E)|<Zx)\/((b+1) % 64=a/\∃r:E,(r:ZB)=t/\|r-(a:E)|<Zx):=by
 rcases h1 with⟨w,L,M,h⟩;rcases h2 with⟨i,c,D,e⟩;obtain⟨k,j⟩:=JC.mp (L.trans c.symm);have ha':(a:E)<=63:=by{exact_mod_cast (show a<=63 by omega)};have hb':(b:E)<=63:=by{exact_mod_cast (show b<=63 by omega)};have h5:(0:E)<=(a:E):=xk a;have h4:(0:E)<=(b:E):=xk b;unfold Zx at M h D e ⊢;have S:(-2:E)<(k:E):=by{linarith};have W:(k:E)<2:=by{linarith};have N:k=-1\/k=0\/k=1:=by{have h1':-2<k:=by{exact_mod_cast S};have h2':k<2:=by{exact_mod_cast W};omega};rcases N with rfl | rfl | rfl
 . have h3:a=63:=by
    by_contra hne
    have:(a:E)<=62:=by exact_mod_cast (show a<=62 by omega)
    push_cast at j;linarith
   have hb0':b=0:=by
    by_contra hne
    have:(1:E)<=(b:E):=by exact_mod_cast (show 1<=b by omega)
    push_cast at j;linarith
   refine xP (xO ⟨by omega,i,c,?_⟩);rw[hb0'];push_cast at j ⊢;rw[h3] at h;push_cast at h;exact qC.mpr ⟨by linarith,by linarith⟩
 {have R:i=w:=by{push_cast at j;linarith};subst R;rcases JN ⟨M,h⟩ ⟨D,e⟩ with rfl | ⟨O,v⟩ | ⟨O,v⟩;{exact xO rfl};{exact xP (xO ⟨by omega,i,c,v⟩)};{exact xP (xP ⟨by omega,i,c,v⟩)}}
 . have h0:b=63:=by
    by_contra hne
    have:(b:E)<=62:=by exact_mod_cast (show b<=62 by omega)
    push_cast at j;linarith
   have ha0':a=0:=by
    by_contra hne
    have:(1:E)<=(a:E):=by exact_mod_cast (show 1<=a by omega)
    push_cast at j;linarith
   refine xP (xP ⟨by omega,w,L,?_⟩);rw[ha0'];push_cast at j ⊢;rw[h0] at e;push_cast at e;exact qC.mpr ⟨by linarith,by linarith⟩
lemma wp {a b c:T}{x:E}(w:(a:E)-Zx<x/\x<(a:E)+1+Zx)(hb:(b:E)-Zx<x/\x<(b:E)+1+Zx)(W:(c:E)-Zx<x/\x<(c:E)+1+Zx):∃(base:T) (k:Bool) (R O N:Bool),a=(if R then base+1 else base)/\b=(if O then base+1 else base)/\c=(if N then base+1 else base)/\(k=false->R=false/\O=false/\N=false/\(base:E)-Zx<x/\x<(base:E)+1+Zx)/\(k=true->|x-((base+1:T):E)|<Zx):=by
 have M:=JN w hb;have L:=JN w W;have h0:=JN hb W;by_cases D:a=b/\a=c;{rcases D with⟨rfl,rfl⟩;exact⟨a,false,false,false,false,rfl,rfl,rfl,fun _=>⟨rfl,rfl,rfl,w.1,w.2⟩,fun h=>xS h⟩}
 . let m:=min a (min b c);have h9:m<=a:=zV _ _;have h8:m<=b:=(zW _ _).trans (zV _ _);have h7:m<=c:=(zW _ _).trans (zW _ _);have t:m=a\/m=b\/m=c:=by{rcases min_choice a (min b c) with i | i;{exact xO i};{rcases min_choice b c with j | j;{exact xP (xO (i.trans j))};{exact xP (xP (i.trans j))}}}
   have h6:a<=m+1/\b<=m+1/\c<=m+1:=by
    rcases t with S | S | S <;>
    rcases M with i | ⟨i,_⟩ | ⟨i,_⟩ <;>
    rcases L with j | ⟨j,_⟩ | ⟨j,_⟩ <;>
    rcases h0 with h3 | ⟨h3,_⟩ | ⟨h3,_⟩ <;> omega
   have v:|x-((m+1:T):E)|<Zx:=by
    rcases M with i | ⟨i,h5⟩ | ⟨i,h5⟩
    . rcases L with j | ⟨j,h4⟩ | ⟨j,h4⟩;{exact qN ⟨i,j⟩ D}
      . have:m+1=c:=by omega
        rwa[this]
      . have:m+1=a:=by omega
        rwa[this]
    . have:m+1=b:=by omega
      rwa[this]
    . have:m+1=a:=by omega
      rwa[this]
   refine⟨m,true,decide (a=m+1),decide (b=m+1),decide (c=m+1),?_,?_,?_,fun h=>xS h,fun _=>v⟩
   . split_ifs with h;{exact q5.mp h}
     . have:a≠m+1:=fun e=>h (q6 e);omega
   . split_ifs with h;{exact q5.mp h}
     . have:b≠m+1:=fun e=>h (q6 e);omega
   . split_ifs with h;{exact q5.mp h}
     . have:c≠m+1:=fun e=>h (q6 e);omega
lemma g9 {a b c:T}(v:a<64)(N:b<64)(hc:c<64){t:ZB}(h1:∃r:E,(r:ZB)=t/\(a:E)-Zx<r/\r<(a:E)+1+Zx)(h2:∃r:E,(r:ZB)=t/\(b:E)-Zx<r/\r<(b:E)+1+Zx)(h3:∃r:E,(r:ZB)=t/\(c:E)-Zx<r/\r<(c:E)+1+Zx):∃(base:T) (k:Bool) (ua ub uc:Bool),base<64/\a=(if ua then (base+1) % 64 else base)/\b=(if ub then (base+1) % 64 else base)/\c=(if uc then (base+1) % 64 else base)/\(k=false->ua=false/\ub=false/\uc=false/\∃r:E,(r:ZB)=t/\(base:E)-Zx<r/\r<(base:E)+1+Zx)/\(k=true->∃r:E,(r:ZB)=t/\|r-(((base+1) % 64:T):E)|<Zx):=by
 have h0:=XL v N h1 h2;have L:=XL v hc h1 h3;have R:=XL N hc h2 h3;by_cases O:a=b/\a=c;{rcases O with⟨rfl,rfl⟩;exact⟨a,false,false,false,false,v,rfl,rfl,rfl,fun _=>⟨rfl,rfl,rfl,h1⟩,fun h=>xS h⟩}
 . rcases h0 with e | ⟨e,W⟩ | ⟨e,W⟩
   . rcases L with i | ⟨i,S⟩ | ⟨i,S⟩;{exact qN ⟨e,i⟩ O}
     . exact⟨a,true,false,false,true,v,rfl,e.symm,i.symm,
        fun h=>xS h,fun _=>by rwa[i]⟩
     . exact⟨c,true,true,true,false,hc,i.symm,e ▸ i.symm,rfl,
        fun h=>xS h,fun _=>by rwa[i]⟩
   . have j:c=a\/c=b:=by
      rcases L with h | ⟨h,_⟩ | ⟨h,_⟩ <;> rcases R with M | ⟨M,_⟩ | ⟨M,_⟩ <;> omega
     rcases j with D | w
     . exact⟨a,true,false,true,false,v,rfl,e.symm,D,
        fun h=>xS h,fun _=>by rwa[e]⟩
     . exact⟨a,true,false,true,true,v,rfl,e.symm,w.trans e.symm,
        fun h=>xS h,fun _=>by rwa[e]⟩
   . have j:c=a\/c=b:=by
      rcases L with h | ⟨h,_⟩ | ⟨h,_⟩ <;> rcases R with M | ⟨M,_⟩ | ⟨M,_⟩ <;> omega
     rcases j with D | w
     . exact⟨b,true,true,false,true,N,e.symm,rfl,D.trans e.symm,
        fun h=>xS h,fun _=>by rwa[e]⟩
     . exact⟨b,true,true,false,false,N,e.symm,rfl,w,
        fun h=>xS h,fun _=>by rwa[e]⟩
lemma X3 (b:kO):b∈ZZ↔∃i:Fin 400,Zw i=b:=by constructor;{intro h;obtain⟨idx,e,c⟩:=List.mem_iff_getElem.mp h;refine⟨⟨idx,QX ▸ e⟩,?_⟩;exact c};{rintro⟨i,rfl⟩;unfold Zw;exact List.getElem_mem (l:=ZZ) (n:=i.1) (by rw[QX];exact i.2)}
lemma Qs {x:R3}{b:E}(h:|x.1|<b)(e:|x.2.1|<b)(c:|x.2.2|<b)(d:kQ):|d.vm x|<b:=by cases d <;> simp only[kQ.vm,kQ.vec,xo,xW,xn,one_mul,neg_one_mul,qj,qf,qg,abs_neg];{exact h};{exact h};{exact e};{exact e};{exact c};{exact c}
lemma JD (i:Fin 400){p:ZB×(E×E)}{r:E}(hr:(r:ZB)=p.1)(ht:|r-((Zw i).vt:E)|<Zx)(hy:|p.2.1-((Zw i).vy:E)|<Zx)(hz:|p.2.2-((Zw i).vz:E)|<Zx):∃(θ:Jo) (q:Q6),q.1∈Qz/\Jf (θ,q)=p:=by
 set b:=Zw i;have hb:=ZU i;set x:R3:=(r,p.2.1,p.2.2);set c:R3:=Qe x b.vN;have j:|c.1|<1/32:=ht;have h:|c.2.1|<1/32:=hy;have e:|c.2.2|<1/32:=hz
 have h8:x∈Jz b:=by
  unfold Jz;by_cases D:b.vI=b.vH
  . simp only[D,↓reduceIte,xC]
    refine⟨zO (Qs j h e _) (by norm_num),
     zO (Qs j h e _) (by norm_num),
     zO (Qs j h e _) (by norm_num)⟩
  . simp only[D,↓reduceIte,xC];have hc:=qC.mp (Qs j h e b.vI);have h0:=qC.mp (Qs j h e b.vH)
    have w:|min (-b.vI.vm c) (b.vH.vm c)|<1/32:=
     qC.mpr ⟨lt_min (by linarith) (by linarith),(zW _ _).trans_lt h0.2⟩
    have huIn':=qC.mp w;have t:=XX hb D
    have v:|-(b.vK.dot b.vH:E)*b.vJ.vm c+(b.vJ.dot b.vH:E)*b.vK.vm c|<1/32:=by
     rcases t.2 with R | O
     . have L:|(b.vK.dot b.vH:E)|=1:=by
        nlinarith[t.1,qn (b.vK.dot b.vH:E),qr (b.vK.dot b.vH:E)]
       rw[R,qj,qf,zI,abs_neg,L,one_mul];exact Qs j h e b.vJ
     . have M:|(b.vJ.dot b.vH:E)|=1:=by
        nlinarith[t.1,qn (b.vJ.dot b.vH:E),qr (b.vJ.dot b.vH:E)]
       rw[O,neg_zero,qj,qg,zI,M,one_mul];exact Qs j h e b.vK
    refine⟨zO w (by norm_num),by linarith,by linarith,zO v (by norm_num)⟩
 obtain⟨hs,h4,h3,hd⟩:=Vf hb h8;set k:=JQ b x
 have h6:(k.2.1,k.2.2)∈Qz:=by
  have N:k=JQ b x:=rfl;rw[N];unfold JQ;by_cases D:b.vI=b.vH
  . simp only[D,↓reduceIte]
    exact⟨zO (Qs j h e _) (by norm_num),
     zO (Qs j h e _) (by norm_num)⟩
  . simp only[D,↓reduceIte];have hc:=qC.mp (Qs j h e b.vI);have h0:=qC.mp (Qs j h e b.vH)
    have w:|min (-b.vI.vm c) (b.vH.vm c)|<1/32:=
     qC.mpr ⟨lt_min (by linarith) (by linarith),(zW _ _).trans_lt h0.2⟩
    have t:=XX hb D
    have v:|-(b.vK.dot b.vH:E)*b.vJ.vm c+(b.vJ.dot b.vH:E)*b.vK.vm c|<1/32:=by
     rcases t.2 with R | O
     . have L:|(b.vK.dot b.vH:E)|=1:=by
        nlinarith[t.1,qn (b.vK.dot b.vH:E),qr (b.vK.dot b.vH:E)]
       rw[R,qj,qf,zI,abs_neg,L,one_mul];exact Qs j h e b.vJ
     . have M:|(b.vJ.dot b.vH:E)|=1:=by
        nlinarith[t.1,qn (b.vJ.dot b.vH:E),qr (b.vJ.dot b.vH:E)]
       rw[O,neg_zero,qj,qg,zI,M,one_mul];exact Qs j h e b.vK
    rcases t.2 with R | O
    . have L:|(b.vK.dot b.vH:E)|=1:=by
       nlinarith[t.1,qn (b.vK.dot b.vH:E),qr (b.vK.dot b.vH:E)]
      have hα':|(b.vJ.dot b.vH:E)*min (-b.vI.vm c) (b.vH.vm c) -
       (b.vK.dot b.vH:E)*(-(b.vK.dot b.vH:E)*b.vJ.vm c+(b.vJ.dot b.vH:E)*b.vK.vm c)|<1/32:=by
       have hP:|-(b.vK.dot b.vH:E)*b.vJ.vm c+0*b.vK.vm c|<1/32:=by{rwa[R] at v};rw[R,qj,zero_sub,abs_neg,zI,L,one_mul];exact hP
      have hβ':|(b.vK.dot b.vH:E)*min (-b.vI.vm c) (b.vH.vm c) +
       (b.vJ.dot b.vH:E)*(-(b.vK.dot b.vH:E)*b.vJ.vm c+(b.vJ.dot b.vH:E)*b.vK.vm c)|<1/32:=by
       rw[R,qj,qf,zI,L,one_mul];exact w
      exact⟨zO hα' (by norm_num),zO hβ' (by norm_num)⟩
    . have M:|(b.vJ.dot b.vH:E)|=1:=by
       nlinarith[t.1,qn (b.vJ.dot b.vH:E),qr (b.vJ.dot b.vH:E)]
      have hα':|(b.vJ.dot b.vH:E)*min (-b.vI.vm c) (b.vH.vm c) -
       (b.vK.dot b.vH:E)*(-(b.vK.dot b.vH:E)*b.vJ.vm c+(b.vJ.dot b.vH:E)*b.vK.vm c)|<1/32:=by
       rw[O,qj,qe,zI,M,one_mul];exact w
      have hβ':|(b.vK.dot b.vH:E)*min (-b.vI.vm c) (b.vH.vm c) +
       (b.vJ.dot b.vH:E)*(-(b.vK.dot b.vH:E)*b.vJ.vm c+(b.vJ.dot b.vH:E)*b.vK.vm c)|<1/32:=by
       have hP:|-0*b.vJ.vm c+(b.vJ.dot b.vH:E)*b.vK.vm c|<1/32:=by{rwa[O] at v};rw[O,qj,qg,zI,M,one_mul];exact hP
      exact⟨zO hα' (by norm_num),zO hβ' (by norm_num)⟩
 let W:E:=(i.1:E)+(k.1+1/2);set q:Q6:=⟨(k.2.1,k.2.2),⟨h4,h3⟩⟩;refine⟨(W:Jo),q,h6,?_⟩;rw[Xi];have S:W∈xJ ((i.1:z5):E) (((i.1:z5):E)+1):=by{dsimp only[W];push_cast;constructor <;> linarith[hs.1,hs.2]};rw[QU (i.1:z5) S];unfold J2;have ha:((i.1:z5)/400)=0:=Int.ediv_eq_zero_of_lt (by omega) (by omega)
 have h7:(((i.1:z5) % 400).toNat)=i.1:=by
  have:(i.1:z5) % 400=(i.1:z5):=xX (by omega) (by omega)
  omega
 have h9:(⟨(((i.1:z5) % 400).toNat),by omega⟩:Fin 400)=i:=kj h7;have h5:(W-((i.1:z5):E))-1/2=k.1:=by{dsimp only[W];push_cast;ring};dsimp only;rw[ha,h9,h5];change (((64*((0:z5):E)+(ZJ b k.1 k.2.1 k.2.2).1:E):ZB),((ZJ b k.1 k.2.1 k.2.2).2.1,(ZJ b k.1 k.2.1 k.2.2).2.2))=p;rw[hd];simp only[xn,qi,qg,x,hr]
lemma Vl {d n1 n2:kQ}(M:d.ortho n1=true)(L:d.ortho n2=true)(D:n1.ortho n2=true){c α β j:E}(O:|c|<j)(w:|α|<j)(v:|β|<j)(b:Fin 3):|kQ.vn b (Q3 (kQ.vk c d) (Q3 (kQ.vk α n1) (kQ.vk β n2)))|<j:=by rw[kQ.rcomp_r3Add,kQ.rcomp_r3Add];by_cases k:kQ.vg b d≠0;{have i:=kQ.vf M k;have t:=kQ.vf L k;have h:kQ.vn b (kQ.vk α n1)=0:=by{rw[kQ.ve,i];rfl};have e:kQ.vn b (kQ.vk β n2)=0:=by{rw[kQ.ve,t];rfl};rw[h,e,qf,qf];exact (kQ.abs_rcomp_rsmul_le b c d).trans_lt O};{push Not at k;have N:kQ.vn b (kQ.vk c d)=0:=by{rw[kQ.ve,k];rfl};rw[N,qg];by_cases i:kQ.vg b n1≠0;{have t:=kQ.vf D i;have e:kQ.vn b (kQ.vk β n2)=0:=by{rw[kQ.ve,t];rfl};rw[e,qf];exact (kQ.abs_rcomp_rsmul_le b α n1).trans_lt w};{push Not at i;have h:kQ.vn b (kQ.vk α n1)=0:=by{rw[kQ.ve,i];rfl};rw[h,qg];exact (kQ.abs_rcomp_rsmul_le b β n2).trans_lt v}}
lemma QK (i:Fin 400){p:ZB×(E×E)}{r:E}(hr:(r:ZB)=p.1)(hd:-Zx<(Zw i).vH.vm (Qe (r,p.2.1,p.2.2) (Zw i).vN)/\(Zw i).vH.vm (Qe (r,p.2.1,p.2.2) (Zw i).vN)<1+Zx)(hn:|(Zw i).vL.vm (Qe (r,p.2.1,p.2.2) (Zw i).vN)|<Zx)(hm:|(Zw i).vM.vm (Qe (r,p.2.1,p.2.2) (Zw i).vN)|<Zx):∃(θ:Jo) (q:Q6),q.1∈Qz/\Jf (θ,q)=p:=by
 set b:=Zw i;have hb:=ZU i;obtain⟨_,_,_,_,_,_,hh,hg,hf,hp,hF,_,hE,_⟩:=ZS hb;set x:R3:=(r,p.2.1,p.2.2);set dx:R3:=Qe x b.vN;set c:=b.vH.vm dx;set α:=b.vL.vm dx;set β:=b.vM.vm dx;have w:dx=Q3 (kQ.vk c b.vH) (Q3 (kQ.vk α b.vL) (kQ.vk β b.vM)):=kQ.basis_decomp hh hg hf dx
 have hI:x=Q3 b.vN (Q3 (kQ.vk c b.vH)
  (Q3 (kQ.vk α b.vL) (kQ.vk β b.vM))):=by
  rw[<-w];simp only[dx,x,Q3,Qe,kO.vN,je];exact⟨by ring,by ring,by ring⟩
 by_cases hj:c<Zx
 . have L:∀ax:Fin 3,|kQ.vn ax dx|<Zx:=fun ax=>by
    rw[w];exact Vl hh hg hf (qC.mpr ⟨hd.1,hj⟩) hn hm ax
   exact JD i hr (L 0) (L 1) (L 2)
 . by_cases hG:c<=1/2
   . have k:|α|<1/32:=hn;have j:|β|<1/32:=hm;have R:|α|<3/8:=zO k (by norm_num);have O:|β|<3/8:=zO j (by norm_num);set h:E:=(b.vJ.dot b.vH:E)*α+(b.vK.dot b.vH:E)*β;set s:E:=if b.vI=b.vH then c else (c-h)/(2*(1/2-h))
     have M:0<=s/\s<=1/2:=by
      dsimp only[s];split_ifs with h8;{unfold Zx at hj;exact⟨by linarith,hG⟩}
      . have he:|h|<1/32:=by
         have h6:=XX hb h8;rcases h6.2 with h1 | h2
         . have hx:|(b.vK.dot b.vH:E)|=1:=by
            nlinarith[h6.1,qn (b.vK.dot b.vH:E),qr (b.vK.dot b.vH:E)]
           dsimp only[h];rw[h1,qj,qg,zI,hx,one_mul];exact j
         . have hy:|(b.vJ.dot b.vH:E)|=1:=by
            nlinarith[h6.1,qn (b.vJ.dot b.vH:E),qr (b.vJ.dot b.vH:E)]
           dsimp only[h];rw[h2,qj,qf,zI,hy,one_mul];exact k
        have hu':=qC.mp he;unfold Zx at hj;have h7:0<2*(1/2-h):=by{linarith};constructor;{exact qB (by linarith) h7.le};{rw[div_le_iff₀ h7];linarith}
     have hc:=KA hb (α:=α) (β:=β) M.1
     have hv:(if b.vI=b.vH then s else h+2*s*(1/2-h))=c:=by
      dsimp only[s];split_ifs with h8;{rfl}
      . have he:|h|<3/8:=QE hb h8 R O;have hs:2*(1/2-h)≠0:=by linarith[(qC.mp he).2]
        calc h+2*((c-h)/(2*(1/2-h)))*(1/2-h)
         _ = h+((c-h)/(2*(1/2-h)))*(2*(1/2-h)):=by ring
         _ = c:=by rw[div_mul_cancel₀ _ hs];ring
     have hC:ZJ b s α β=x:=by{dsimp only at hc;rw[hc,hv,<-hI]};let τ:E:=(i.1:E)+(s+1/2);set q:Q6:=⟨(α,β),⟨R,O⟩⟩;refine⟨(τ:Jo),q,⟨zO k (by norm_num),zO j (by norm_num)⟩,?_⟩;rw[Xi];have h0:τ∈xJ ((i.1:z5):E) (((i.1:z5):E)+1):=by{dsimp only[τ];push_cast;constructor <;> linarith[M.1,M.2]};rw[QU (i.1:z5) h0];unfold J2;have hl:((i.1:z5)/400)=0:=Int.ediv_eq_zero_of_lt (by omega) (by omega)
     have hi:(((i.1:z5) % 400).toNat)=i.1:=by
      have:(i.1:z5) % 400=(i.1:z5):=xX (by omega) (by omega)
      omega
     have hk:(⟨(((i.1:z5) % 400).toNat),by omega⟩:Fin 400)=i:=kj hi;have S:(τ-((i.1:z5):E))-1/2=s:=by{dsimp only[τ];push_cast;ring};dsimp only;rw[hl,hk,S];change (((64*((0:z5):E)+(ZJ b s α β).1:E):ZB),((ZJ b s α β).2.1,(ZJ b s α β).2.2))=p;rw[hC];simp only[xn,qi,qg,x,hr]
   . set i':Fin 400:=⟨(i.1+1) % 400,xg _ (by omega)⟩;set b':=Zw i';have hb':=ZU i';have ha:=kQ.stepNat_cast hp hF hE
     have hz:∃(h5:z5),b'.vN=Q3 (Q3 b.vN b.vH.vl) (64*(h5:E),0,0)/\
      b'.vI=b.vH/\b'.vJ=b.vL/\b'.vK=b.vM:=by
      by_cases ho:i.1=399;{have hA:i=⟨399,by omega⟩:=kj ho;have hH:i'=0:=kj (by simp[i',ho]);have e:=V5;rw[<-hA] at e;have t:=V4;rw[<-hH] at t;simp only[QT,XC,kP.mk.injEq] at e;simp only[JH,K1,kP.mk.injEq] at t;refine⟨-1,?_,?_,?_,?_⟩;{have S:kQ.stepNat (Zw i).vH (Zw i).vt (Zw i).vy (Zw i).vz=(64,12,4):=jb e.2.1 (jb e.2.2.1 e.2.2.2.1);have hstep':=ha;rw[S] at hstep';dsimp only[b',b];simp only[kO.vN,Q3,je] at hstep' ⊢;rw[t.2.1,t.2.2.1,t.2.2.2.1];rcases hstep' with⟨h1,h2,h3⟩;push_cast at h1 h2 h3 ⊢;refine⟨by linarith,by linarith,by linarith⟩};{exact t.2.2.2.2.1.trans e.2.2.2.2.1.symm};{exact t.2.2.2.2.2.1.trans e.2.2.2.2.2.1.symm};{exact t.2.2.2.2.2.2.trans e.2.2.2.2.2.2.symm}};{have L:i.1+1<400:=by{omega};have W:i'=⟨i.1+1,L⟩:=kj (Nat.mod_eq_of_lt L);have N:=Vu i L;simp only[JH,QT,kP.mk.injEq] at N;refine⟨0,?_,?_,?_,?_⟩;{dsimp only[b'];rw[W];simp only[kO.vN,Q3,je] at ha ⊢;rw[N.2.1,N.2.2.1,N.2.2.2.1];rcases ha with⟨h1,h2,h3⟩;refine⟨by push_cast;linarith,by linarith,by linarith⟩};{dsimp only[b'];rw[W];exact N.2.2.2.2.1};{dsimp only[b'];rw[W];exact N.2.2.2.2.2.1};{dsimp only[b'];rw[W];exact N.2.2.2.2.2.2}}
     rcases hz with⟨h5,hq,hB,hu,ht⟩;set r':E:=r+64*(h5:E);have hr':(r':ZB)=p.1:=by{rw[<-hr];exact (JC.mpr ⟨h5,by dsimp only[r'];ring⟩).symm};set x':R3:=(r',p.2.1,p.2.2);set dx':R3:=Qe x' b'.vN
     have h9:dx'=Q3 (kQ.vk (c-1) b.vH)
      (Q3 (kQ.vk α b.vL) (kQ.vk β b.vM)):=by
      have h1:=zA jc w;have h2:=zA (fun v=>v.2.1) w;have h3:=zA (fun v=>v.2.2) w;simp only[dx',x',r',hq,dx,Qe,Q3,kQ.vk,kQ.vl,je] at h1 h2 h3 ⊢;exact⟨by linarith,by linarith,by linarith⟩
     have hdec':x'=Q3 b'.vN (Q3 (kQ.vk (c-1) b'.vI)
      (Q3 (kQ.vk α b'.vJ) (kQ.vk β b'.vK))):=by
      rw[hB,hu,ht,<-h9];simp only[dx',x',Q3,Qe,kO.vN,je];exact⟨by ring,by ring,by ring⟩
     by_cases hD:1-Zx<c
     . have L:∀ax:Fin 3,|kQ.vn ax dx'|<Zx:=fun ax=>by
        rw[h9];exact Vl hh hg hf (qC.mpr ⟨by linarith,by linarith[hd.2]⟩) hn hm ax
       exact JD i' hr' (L 0) (L 1) (L 2)
     . have k:|α|<1/32:=hn;have j:|β|<1/32:=hm;have R:|α|<3/8:=zO k (by norm_num);have O:|β|<3/8:=zO j (by norm_num);set uIn':E:=(b'.vJ.dot b'.vH:E)*α+(b'.vK.dot b'.vH:E)*β;set h4:E:=c-1
       set s':E:=if b'.vI=b'.vH then h4
        else ((h4+1/2)/(1/2-uIn')-1)/2
       have D:-1/2<=s'/\s'<=0:=by
        dsimp only[s',h4];split_ifs with h8;{unfold Zx at hD;exact⟨by linarith,by linarith⟩}
        . have huIn':|uIn'|<1/32:=by
           have h6:=XX hb' h8;rcases h6.2 with h1 | h2
           . have hx:|(b'.vK.dot b'.vH:E)|=1:=by
              nlinarith[h6.1,qn (b'.vK.dot b'.vH:E),qr (b'.vK.dot b'.vH:E)]
             dsimp only[uIn'];rw[h1,qj,qg,zI,hx,one_mul];exact j
           . have hy:|(b'.vJ.dot b'.vH:E)|=1:=by
              nlinarith[h6.1,qn (b'.vJ.dot b'.vH:E),qr (b'.vJ.dot b'.vH:E)]
             dsimp only[uIn'];rw[h2,qj,qf,zI,hy,one_mul];exact k
          have hu':=qC.mp huIn';unfold Zx at hD;have h7:0<1/2-uIn':=by{linarith};constructor
          . have:0<=(c-1+1/2)/(1/2-uIn'):=
             qB (by linarith) h7.le
            linarith
          . have:(c-1+1/2)/(1/2-uIn')<=1:=by
             rw[div_le_one h7];linarith
            linarith
       have hc:=XP hb' (α:=α) (β:=β) D.2
       have hw:(if b'.vI=b'.vH then s'
        else -1/2+(2*s'+1)*(1/2-uIn'))=h4:=by
        dsimp only[s'];split_ifs with h8;{rfl}
        . have huIn':|uIn'|<3/8:=QE hb' h8 R O;have hs:1/2-uIn'≠0:=by linarith[(qC.mp huIn').2]
          have h1:2*(((h4+1/2)/(1/2-uIn')-1)/2)+1=
           (h4+1/2)/(1/2-uIn'):=by ring
          rw[h1,div_mul_cancel₀ _ hs];ring
       have hbm_x':ZJ b' s' α β=x':=by{dsimp only at hc;rw[hc,hw,<-hdec']};let τ:E:=(i'.1:E)+(s'+1/2);set q:Q6:=⟨(α,β),⟨R,O⟩⟩;refine⟨(τ:Jo),q,⟨zO k (by norm_num),zO j (by norm_num)⟩,?_⟩;rw[Xi];have h0:τ∈xJ ((i'.1:z5):E) (((i'.1:z5):E)+1):=by{dsimp only[τ];push_cast;constructor <;> linarith[D.1,D.2]};rw[QU (i'.1:z5) h0];unfold J2;have hl:((i'.1:z5)/400)=0:=Int.ediv_eq_zero_of_lt (by omega) (by omega)
       have hi:(((i'.1:z5) % 400).toNat)=i'.1:=by
        have:(i'.1:z5) % 400=(i'.1:z5):=xX (by omega) (by omega)
        omega
       have hk:(⟨(((i'.1:z5) % 400).toNat),by omega⟩:Fin 400)=i':=kj hi;have S:(τ-((i'.1:z5):E))-1/2=s':=by{dsimp only[τ];push_cast;ring};dsimp only;rw[hl,hk,S];change (((64*((0:z5):E)+(ZJ b' s' α β).1:E):ZB),((ZJ b' s' α β).2.1,(ZJ b' s' α β).2.2))=p;rw[hbm_x'];simp only[xn,qi,qg,x',hr']
lemma QM {d n:kQ}(h:d.ortho n=true)(v:R3):(d=.px\/d=.nx->|v.2.1|<Zx->|v.2.2|<Zx->|n.vm v|<Zx)/\(d=.py\/d=.ny->|v.1|<Zx->|v.2.2|<Zx->|n.vm v|<Zx)/\(d=.pz\/d=.nz->|v.1|<Zx->|v.2.1|<Zx->|n.vm v|<Zx):=by
 refine⟨fun b e c=>?_,fun b i c=>?_,fun b i e=>?_⟩ <;>
 (rcases b with rfl | rfl <;> cases n <;>
  simp_all [kQ.ortho,kQ.neg,kQ.vm,kQ.vec])
lemma X1 (b:E)(q:T):((b+64*(q:E):E):ZB)=(b:ZB):=
 (JC.mpr ⟨(q:z5),by push_cast;ring⟩).symm
lemma yb {t y z:T}{i:Fin 400}{p:ZB×(E×E)}(k:((Zw i).vH==.px&&(Zw i).vt % 64==t&&(Zw i).vy-1==y-1&&(Zw i).vz==z) || ((Zw i).vH==.nx&&((Zw i).vt-1) % 64==t&&(Zw i).vy-1==y-1&&(Zw i).vz==z)=true)(h8:1<=y)(h3:∃r:E,(r:ZB)=p.1/\(t:E)-Zx<r/\r<(t:E)+1+Zx)(W:|p.2.1-(y:E)|<Zx)(S:|p.2.2-(z:E)|<Zx):∃(θ:Jo) (q:Q6),q.1∈Qz/\Jf (θ,q)=p:=by
 have hb:=ZU i;obtain⟨_,_,_,_,_,_,O,N,_,w,h4,_,_,_⟩:=ZS hb;rcases h3 with⟨R,h0,h7,h6⟩;simp only[jW,jV,zZ,q5] at k;rcases k with⟨⟨⟨v,M⟩,h2⟩,L⟩ | ⟨⟨⟨v,M⟩,h2⟩,L⟩
 . have b:(Zw i).vy=y:=by{omega};set r:E:=R+64*(((Zw i).vt/64:T):E);have hr:(r:ZB)=p.1:=(X1 R ((Zw i).vt/64)).trans h0
   have j:((Zw i).vt:E)=(t:E)+64*(((Zw i).vt/64:T):E):=by
    have:=xj (Zw i).vt 64;rw[M] at this
    have:((Zw i).vt:E)=((64*((Zw i).vt/64)+t:T):E):=by exact_mod_cast this.symm
    push_cast at this;linarith
   have D:-Zx<r-((Zw i).vt:E)/\r-((Zw i).vt:E)<1+Zx:=by{dsimp only[r];constructor <;> linarith};have e:|p.2.1-((Zw i).vy:E)|<Zx:=b ▸ W;have c:|p.2.2-((Zw i).vz:E)|<Zx:=L ▸ S;apply QK i hr;{simp only[Qe,kO.vN,v,kQ.vm,kQ.vec,xo,xn,one_mul,qj,qf];exact D};{exact (QM O _).1 (xO v) e c};{exact (QM N _).1 (xO v) e c}
 . have h5:1<=(Zw i).vt:=by{rcases w with h | h;exact h;exact qN v h};have b:(Zw i).vy=y:=by{omega};set r:E:=R+64*((((Zw i).vt-1)/64:T):E);have hr:(r:ZB)=p.1:=(X1 R (((Zw i).vt-1)/64)).trans h0
   have j:((Zw i).vt:E)-1=(t:E)+64*((((Zw i).vt-1)/64:T):E):=by
    have:=xj ((Zw i).vt-1) 64;rw[M] at this;have h1:(Zw i).vt=64*(((Zw i).vt-1)/64)+t+1:=by omega
    have:((Zw i).vt:E)=((64*(((Zw i).vt-1)/64)+t+1:T):E):=by exact_mod_cast h1
    push_cast at this;linarith
   have D:-Zx < -(r-((Zw i).vt:E))/\-(r-((Zw i).vt:E))<1+Zx:=by{dsimp only[r];constructor <;> linarith};have e:|p.2.1-((Zw i).vy:E)|<Zx:=b ▸ W;have c:|p.2.2-((Zw i).vz:E)|<Zx:=L ▸ S;apply QK i hr;{simp only[Qe,kO.vN,v,kQ.vm,kQ.vec,xW,xo,xn,neg_one_mul,qj,qf];exact D};{exact (QM O _).1 (xP v) e c};{exact (QM N _).1 (xP v) e c}
lemma yc {t y z:T}(ht:t<64){i:Fin 400}{p:ZB×(E×E)}(h:((Zw i).vH==.py&&(Zw i).vt % 64==(((t+63) % 64)+1) % 64&&(Zw i).vy==y&&(Zw i).vz==z) || ((Zw i).vH==.ny&&(Zw i).vt % 64==(((t+63) % 64)+1) % 64&&(Zw i).vy-1==y&&(Zw i).vz==z)=true)(h0:∃r:E,(r:ZB)=p.1/\|r-(t:E)|<Zx)(k:(y:E)-Zx<p.2.1/\p.2.1<(y:E)+1+Zx)(S:|p.2.2-(z:E)|<Zx):∃(θ:Jo) (q:Q6),q.1∈Qz/\Jf (θ,q)=p:=by
 have hb:=ZU i;obtain⟨_,_,_,_,_,_,O,N,_,_,h2,_,_,_⟩:=ZS hb;rcases h0 with⟨R,h1,M⟩;have L:((t+63) % 64+1) % 64=t:=by{omega};simp only[L,jW,jV,zZ,q5] at h;set r:E:=R+64*(((Zw i).vt/64:T):E);have hr:(r:ZB)=p.1:=(X1 R ((Zw i).vt/64)).trans h1;rcases h with⟨⟨⟨j,D⟩,W⟩,v⟩ | ⟨⟨⟨j,D⟩,W⟩,v⟩
 . have e:((Zw i).vt:E)=(t:E)+64*(((Zw i).vt/64:T):E):=by
    have:=xj (Zw i).vt 64;rw[D] at this
    have:((Zw i).vt:E)=((64*((Zw i).vt/64)+t:T):E):=by exact_mod_cast this.symm
    push_cast at this;linarith
   have c:|r-((Zw i).vt:E)|<Zx:=by
    have:r-((Zw i).vt:E)=R-(t:E):=by dsimp only[r];linarith
    rw[this];exact M
   have b:|p.2.2-((Zw i).vz:E)|<Zx:=v ▸ S;apply QK i hr;{simp only[Qe,kO.vN,j,kQ.vm,kQ.vec,xo,xn,one_mul,qj,qf,qg,W];exact⟨by linarith[k.1],by linarith[k.2]⟩};{exact (QM O _).2.1 (xO j) c b};{exact (QM N _).2.1 (xO j) c b}
 . have e:((Zw i).vt:E)=(t:E)+64*(((Zw i).vt/64:T):E):=by
    have:=xj (Zw i).vt 64;rw[D] at this
    have:((Zw i).vt:E)=((64*((Zw i).vt/64)+t:T):E):=by exact_mod_cast this.symm
    push_cast at this;linarith
   have c:|r-((Zw i).vt:E)|<Zx:=by
    have:r-((Zw i).vt:E)=R-(t:E):=by dsimp only[r];linarith
    rw[this];exact M
   have w:((Zw i).vy:E)=(y:E)+1:=by{exact_mod_cast (show (Zw i).vy=y+1 by omega)};have b:|p.2.2-((Zw i).vz:E)|<Zx:=v ▸ S;apply QK i hr;{simp only[Qe,kO.vN,j,kQ.vm,kQ.vec,xW,xo,xn,neg_one_mul,qj,qf,qg,w];exact⟨by linarith[k.2],by linarith[k.1]⟩};{exact (QM O _).2.1 (xP j) c b};{exact (QM N _).2.1 (xP j) c b}
lemma ya {t y z:T}{i:Fin 400}{p:ZB×(E×E)}(h:((Zw i).vH==.pz&&(Zw i).vt % 64==t&&(Zw i).vy==y&&(Zw i).vz==z) || ((Zw i).vH==.nz&&(Zw i).vt % 64==t&&(Zw i).vy==y&&(Zw i).vz-1==z)=true)(W:∃r:E,(r:ZB)=p.1/\|r-(t:E)|<Zx)(R:|p.2.1-(y:E)|<Zx)(k:(z:E)-Zx<p.2.2/\p.2.2<(z:E)+1+Zx):∃(θ:Jo) (q:Q6),q.1∈Qz/\Jf (θ,q)=p:=by
 have hb:=ZU i;obtain⟨_,_,_,_,_,_,N,M,_,_,_,_,h1,_⟩:=ZS hb;rcases W with⟨O,h0,L⟩;simp only[jW,jV,zZ,q5] at h;set r:E:=O+64*(((Zw i).vt/64:T):E);have hr:(r:ZB)=p.1:=(X1 O ((Zw i).vt/64)).trans h0;rcases h with⟨⟨⟨j,D⟩,w⟩,S⟩ | ⟨⟨⟨j,D⟩,w⟩,S⟩
 . have e:((Zw i).vt:E)=(t:E)+64*(((Zw i).vt/64:T):E):=by
    have:=xj (Zw i).vt 64;rw[D] at this
    have:((Zw i).vt:E)=((64*((Zw i).vt/64)+t:T):E):=by exact_mod_cast this.symm
    push_cast at this;linarith
   have c:|r-((Zw i).vt:E)|<Zx:=by
    have:r-((Zw i).vt:E)=O-(t:E):=by dsimp only[r];linarith
    rw[this];exact L
   have b:|p.2.1-((Zw i).vy:E)|<Zx:=w ▸ R;apply QK i hr;{simp only[Qe,kO.vN,j,kQ.vm,kQ.vec,xo,xn,one_mul,qj,qf,qg,S];exact⟨by linarith[k.1],by linarith[k.2]⟩};{exact (QM N _).2.2 (xO j) c b};{exact (QM M _).2.2 (xO j) c b}
 . have e:((Zw i).vt:E)=(t:E)+64*(((Zw i).vt/64:T):E):=by
    have:=xj (Zw i).vt 64;rw[D] at this
    have:((Zw i).vt:E)=((64*((Zw i).vt/64)+t:T):E):=by exact_mod_cast this.symm
    push_cast at this;linarith
   have c:|r-((Zw i).vt:E)|<Zx:=by
    have:r-((Zw i).vt:E)=O-(t:E):=by dsimp only[r];linarith
    rw[this];exact L
   have b:|p.2.1-((Zw i).vy:E)|<Zx:=w ▸ R;have v:((Zw i).vz:E)=(z:E)+1:=by{exact_mod_cast (show (Zw i).vz=z+1 by omega)};apply QK i hr;{simp only[Qe,kO.vN,j,kQ.vm,kQ.vec,xW,xo,xn,neg_one_mul,qj,qf,qg,v];exact⟨by linarith[k.2],by linarith[k.1]⟩};{exact (QM N _).2.2 (xP j) c b};{exact (QM M _).2.2 (xP j) c b}
def ZX:Fin 4->Bool×Bool
 | 0=>(true,true) | 1=>(false,true) | 2=>(false,false) | 3=>(true,false)
def WY (d:kQ)(b:Bool):kQ:=if b then d else d.neg
def XB (d:kQ)(b:Bool)(c:T×T×T):T×T×T:=
 let (t,y,z):=c
 match WY d b with
 | .px=>(t % 64,y,z) | .nx=>((t+63) % 64,y,z)
 | .py=>(t,y,z) | .ny=>(t,y-1,z)
 | .pz=>(t,y,z) | .nz=>(t,y,z-1)
def Qg (b:kO)(k j i:kQ)(h e c:Bool):T×T×T:=
 XB i c (XB j e (XB k h (b.vt % 64,b.vy,b.vz)))
def QY (b:kO)(a:Fin 4):Bool×Bool×kQ:=
 let (s1,s2):=ZX a
 if b.vH==b.vJ then (s1,s2,b.vK) else if b.vH==b.vJ.neg then (!s1,!s2,b.vK.neg) else if b.vH==b.vK then (s2,!s1,b.vJ.neg) else (!s2,s1,b.vJ)
def QA (b:kO)(a:Fin 4):List (T×T×T):=
 let (s1,s2):=ZX a
 if b.vI==b.vH then
  [Qg b b.vI b.vJ b.vK false s1 s2,Qg b b.vI b.vJ b.vK true s1 s2,Qg b b.vI b.vJ b.vK false (!s1) s2,Qg b b.vI b.vJ b.vK false s1 (!s2),Qg b b.vI b.vJ b.vK true (!s1) s2,Qg b b.vI b.vJ b.vK true s1 (!s2)]
 else
  let (su,sp,np):=QY b a
  if su then
   [Qg b b.vI b.vH np false true sp,Qg b b.vI b.vH np false false sp,Qg b b.vI b.vH np true true sp,Qg b b.vI b.vH np true false sp,Qg b b.vI b.vH np false true (!sp)]
  else
   [Qg b b.vI b.vH np false false sp,Qg b b.vI b.vH np false true sp,Qg b b.vI b.vH np true false sp,Qg b b.vI b.vH np true true sp,Qg b b.vI b.vH np false false (!sp),Qg b b.vI b.vH np true false (!sp),Qg b b.vI b.vH np true true (!sp)]
def KS (a:Fin 4):Set Q6:=
 {q | (if (ZX a).1 then q.1.1 else -q.1.1)>-1/16/\(if (ZX a).2 then q.1.2 else -q.1.2)>-1/16/\|q.1.1|<1/4+1/32/\|q.1.2|<1/4+1/32}
lemma yH (a:Fin 4):zD (KS a):=by have c:zh (fun q:Q6=>q.1.1):=kG J;have b:zh (fun q:Q6=>q.1.2):=kF J;have h:zD {q:Q6 | (if (ZX a).1 then q.1.1 else -q.1.1)>-1/16}:=by{cases (ZX a).1 <;> [exact zB Q c.neg;exact zB Q c]};have e:zD {q:Q6 | (if (ZX a).2 then q.1.2 else -q.1.2)>-1/16}:=by{cases (ZX a).2 <;> [exact zB Q b.neg;exact zB Q b]};exact h.inter (e.inter ((zB c.abs Q).inter (zB b.abs Q)))
lemma XG {b:kO}(t:Qh b=true){s α β:E}(k:-1/2<=s/\s<=1/2)(e:|α|<3/8)(c:|β|<3/8):|(ZJ b s α β).1-(b.vt:E)|<=1/2/\|(ZJ b s α β).2.1-(b.vy:E)|<=1/2/\|(ZJ b s α β).2.2-(b.vz:E)|<=1/2:=by
 have D:=Qf t k e c 0 b.vt;have w:=Qf t k e c 1 b.vy;have v:=Qf t k e c 2 b.vz;have j:=Ql b 0 b.vt;have i:=Ql b 1 b.vy;have h:=Ql b 2 b.vz;simp only[kQ.vn,kO.vN] at D w v;have S:(8*b.vt+4:E)<=((ZI b 0 b.vt).1:E):=by{exact_mod_cast j.1};have N:((ZI b 0 b.vt).2:E)<=(8*b.vt+12:E):=by{exact_mod_cast j.2};have R:(8*b.vy+4:E)<=((ZI b 1 b.vy).1:E):=by{exact_mod_cast i.1};have M:((ZI b 1 b.vy).2:E)<=(8*b.vy+12:E):=by{exact_mod_cast i.2};have O:(8*b.vz+4:E)<=((ZI b 2 b.vz).1:E):=by{exact_mod_cast h.1};have L:((ZI b 2 b.vz).2:E)<=(8*b.vz+12:E):=by exact_mod_cast h.2
 exact⟨zH.mpr ⟨by linarith,by linarith⟩,
  zH.mpr ⟨by linarith,by linarith⟩,
  zH.mpr ⟨by linarith,by linarith⟩⟩
lemma KW {v c:T}{x:E}(w:1<=v)(i:|x-(v:E)|<=1/2)(e:(c:E)-Zx<x/\x<(c:E)+1+Zx):(c=v/\-Zx<x-(v:E))\/(c=v-1/\x-(v:E)<Zx):=by
 have hx':=zH.mp i;unfold Zx at e ⊢;by_cases t:v<=c
 . have k:c<=v:=by
    by_contra h
    have:(v:E)+1<=(c:E):=by exact_mod_cast (show v+1<=c by omega)
    linarith
   have b:c=v:=by{omega};subst b;exact xO ⟨rfl,by linarith⟩
 . have hge':v-1<=c:=by
    by_contra h
    have:(c:E)+2<=(v:E):=by exact_mod_cast (show c+2<=v by omega)
    linarith
   have b:c=v-1:=by{omega};have j:(c:E)+1=(v:E):=by{exact_mod_cast (show c+1=v by omega)};exact xP ⟨b,by linarith⟩
lemma VS {vt c:T}(hc:c<64){x:E}(hx:|x-(vt:E)|<=1/2)(h0:∃r:E,(r:ZB)=(x:ZB)/\(c:E)-Zx<r/\r<(c:E)+1+Zx):(c=vt % 64/\-Zx<x-(vt:E))\/(c=(vt+63) % 64/\x-(vt:E)<Zx):=by
 rcases h0 with⟨r,hr,W,j⟩;set e:E:=x-64*((vt/64:T):E)
 have h1:(vt:E)=((vt % 64:T):E)+64*((vt/64:T):E):=by
  have:=xj vt 64
  have:(vt:E)=((64*(vt/64)+vt % 64:T):E):=by exact_mod_cast this.symm
  push_cast at this;linarith
 have b:e-((vt % 64:T):E)=x-(vt:E):=by{dsimp only[e];linarith};have i:(e:ZB)=(x:ZB):=by{have S:e+64*((vt/64:T):E)=x:=by{dsimp only[e];ring};rw[<-S];exact (X1 e (vt/64)).symm};obtain⟨k,O⟩:=JC.mp (hr.trans i.symm);have h4:=zH.mp hx;have D:((vt % 64:T):E)<=63:=by{exact_mod_cast (show vt % 64<=63 by omega)};have h2:(c:E)<=63:=by{exact_mod_cast (show c<=63 by omega)};have h8:(0:E)<=(c:E):=xk c;have h3:(0:E)<=((vt % 64:T):E):=xk _;unfold Zx at W j ⊢;have M:(-2:E)<(k:E):=by{linarith};have N:(k:E)<2:=by{linarith};have t:k=-1\/k=0\/k=1:=by{have h1':-2<k:=by{exact_mod_cast M};have h2':k<2:=by{exact_mod_cast N};omega};rcases t with rfl | rfl | rfl
 . push_cast at O
   have w:vt % 64=0:=by
    by_contra hne
    have:(1:E)<=((vt % 64:T):E):=by exact_mod_cast (show 1<=vt % 64 by omega)
    linarith
   have R:c=63:=by
    by_contra hne
    have:(c:E)<=62:=by exact_mod_cast (show c<=62 by omega)
    linarith
   refine xP ⟨by omega,?_⟩;rw[w] at b;rw[R] at j;push_cast at b j;linarith
 . push_cast at O;have L:r=e:=by{linarith};subst L;by_cases h7:vt % 64<=c
   . have h6:c<=vt % 64:=by
      by_contra h
      have:((vt % 64:T):E)+1<=(c:E):=by exact_mod_cast (show vt % 64+1<=c by omega)
      linarith
     have v:c=vt % 64:=by{omega};exact xO ⟨v,by rw[<-b,<-v];linarith⟩
   . have hge':vt % 64-1<=c:=by
      by_contra h
      have:(c:E)+2<=((vt % 64:T):E):=by exact_mod_cast (show c+2<=vt % 64 by omega)
      linarith
     have v:c=vt % 64-1:=by{omega};have h5:(c:E)+1=((vt % 64:T):E):=by{exact_mod_cast (show c+1=vt % 64 by omega)};exact xP ⟨by omega,by linarith⟩
 {push_cast at O;linarith}
def XA:kQ->Fin 3
 | .px | .nx=>0
 | .py | .ny=>1
 | .pz | .nz=>2
lemma JK {a b:kQ}(h:a.ortho b=true):XA a≠XA b:=by cases a <;> cases b <;> simp_all [kQ.ortho,kQ.neg,XA]
lemma X4 {c b:kQ}(h:c.ortho b=true):(c==b)=false:=by cases c <;> cases b <;> simp_all [kQ.ortho,kQ.neg]
lemma gN (d:kQ):d.neg≠d:=by cases d <;> decide
lemma w3 (d:kQ)(v:R3):d.neg.vm v=-d.vm v:=by cases d <;> simp[kQ.neg,kQ.vm,kQ.vec]
lemma Kt (d:kQ)(h b e:Bool)(c:T×T×T):let i:kQ->Bool
 | .px=>h | .nx=>!h | .py=>b | .ny=>!b | .pz=>e | .nz=>!e
 XB d (i d) c=
  match XA d with
  | 0=>if h then (c.1 % 64,c.2.1,c.2.2) else ((c.1+63) % 64,c.2.1,c.2.2)
  | 1=>if b then (c.1,c.2.1,c.2.2) else (c.1,c.2.1-1,c.2.2)
  | 2=>if e then (c.1,c.2.1,c.2.2) else (c.1,c.2.1,c.2.2-1):=by
 rcases c with⟨t,k,j⟩;cases d <;> cases h <;> cases b <;> cases e <;> rfl
lemma K8 {b:kO}(hb:Qh b=true){M L D:kQ}(hi:M.ortho L=true)(hh:M.ortho D=true)(hg:L.ortho D=true){x:R3}(hf:|x.1-(b.vt:E)|<=1/2)(he:|x.2.1-(b.vy:E)|<=1/2)(hd:|x.2.2-(b.vz:E)|<=1/2){c:T×T×T}(h8:c.1<64)(i:(((x.1:ZB),(x.2.1,x.2.2)):ZB×(E×E))∈Xu c):∃p1 p2 p3:Bool,c=Qg b M L D p1 p2 p3/\(if p1 then -Zx<M.vm (Qe x b.vN) else M.vm (Qe x b.vN)<Zx)/\(if p2 then -Zx<L.vm (Qe x b.vN) else L.vm (Qe x b.vN)<Zx)/\(if p3 then -Zx<D.vm (Qe x b.vN) else D.vm (Qe x b.vN)<Zx):=by
 have ⟨_,_,_,_,_,_,_,_,_,_,hvy4,_,hvz4,_⟩:=ZS hb;have hc:=VS h8 hf i.1;have ha:=KW (by omega) he ⟨i.2.1,i.2.2.1⟩;have h9:=KW (by omega) hd ⟨i.2.2.2.1,i.2.2.2.2⟩;rcases c with⟨ct,cy,cz⟩;dsimp only at h8 hc ha h9
 obtain⟨v,h5,h0⟩:∃v:Bool,ct=(if v then b.vt % 64 else (b.vt+63) % 64)/\
  (if v then -Zx<x.1-(b.vt:E) else x.1-(b.vt:E)<Zx):=by
  rcases hc with⟨k,j⟩ | ⟨k,j⟩;{exact⟨true,by simpa using k,by simpa using j⟩};{exact⟨false,by simpa using k,by simpa using j⟩}
 obtain⟨h,h4,W⟩:∃h:Bool,cy=(if h then b.vy else b.vy-1)/\
  (if h then -Zx<x.2.1-(b.vy:E) else x.2.1-(b.vy:E)<Zx):=by
  rcases ha with⟨k,j⟩ | ⟨k,j⟩;{exact⟨true,by simpa using k,by simpa using j⟩};{exact⟨false,by simpa using k,by simpa using j⟩}
 obtain⟨t,h3,S⟩:∃t:Bool,cz=(if t then b.vz else b.vz-1)/\
  (if t then -Zx<x.2.2-(b.vz:E) else x.2.2-(b.vz:E)<Zx):=by
  rcases h9 with⟨k,j⟩ | ⟨k,j⟩;{exact⟨true,by simpa using k,by simpa using j⟩};{exact⟨false,by simpa using k,by simpa using j⟩}
 let e:kQ->Bool
  | .px=>v | .nx=>!v | .py=>h | .ny=>!h | .pz=>t | .nz=>!t
 have w:∀d:kQ,
  if e d then -Zx<d.vm (Qe x b.vN) else d.vm (Qe x b.vN)<Zx:=by
  intro d;cases d;{simpa[e,kQ.vm,kQ.vec,Qe,kO.vN] using h0};{cases v <;> simp only[e,xU,xT,jX,↓reduceIte,kQ.vm,kQ.vec,Qe,kO.vN,xW,xo,xn,neg_one_mul,qj,qf] at h0 ⊢ <;> linarith};{simpa[e,kQ.vm,kQ.vec,Qe,kO.vN] using W};{cases h <;> simp only[e,xU,xT,jX,↓reduceIte,kQ.vm,kQ.vec,Qe,kO.vN,xW,xo,xn,neg_one_mul,qj,qf,qg] at W ⊢ <;> linarith};{simpa[e,kQ.vm,kQ.vec,Qe,kO.vN] using S};{cases t <;> simp only[e,xU,xT,jX,↓reduceIte,kQ.vm,kQ.vec,Qe,kO.vN,xW,xo,xn,neg_one_mul,qj,qf,qg] at S ⊢ <;> linarith}
 refine⟨e M,e L,e D,?_,w M,w L,w D⟩;rw[h5,h4,h3];unfold Qg;rw[Kt M v h t,Kt L v h t,Kt D v h t];have R:=JK hi;have O:=JK hh;have N:=JK hg;have h7:(b.vt % 64) % 64=b.vt % 64:=Nat.mod_mod _ _;have h6:(b.vt % 64+63) % 64=(b.vt+63) % 64:=by omega
 generalize XA M=a1 at R O ⊢
 generalize XA L=a2 at R N ⊢
 generalize XA D=a3 at O N ⊢
 fin_cases a1 <;> fin_cases a2 <;> fin_cases a3 <;>
  try exact qN rfl R
 all_goals try exact qN rfl O
 all_goals try exact qN rfl N
 all_goals (cases v <;> cases h <;> cases t <;> simp[h7,h6])
lemma wQ {b:kO}(hb:Qh b=true)(S:b.vI≠b.vH)(a:Fin 4){s α β:E}(O:(if (ZX a).1 then α else -α)>-1/16)(N:(if (ZX a).2 then β else -β)>-1/16):let R:=QY b a
 let a1:E:=(b.vJ.dot b.vH:E);let a2:E:=(b.vK.dot b.vH:E);let j:E:=a1*α+a2*β;let i:E:=-a2*α+a1*β
 b.vI.ortho b.vH=true/\b.vI.ortho R.2.2=true/\b.vH.ortho R.2.2=true/\
 R.2.2.vm (Qe (ZJ b s α β) b.vN)=i/\
 (if R.1 then j else -j)>-1/16/\
 (if R.2.1 then i else -i)>-1/16/\
 max |j| |i|=max |α| |β|:=by
 obtain⟨W,M,L,k,_,_,_,_,_,_,_,_,_,_⟩:=ZS hb;dsimp only;set a1:E:=(b.vJ.dot b.vH:E);set a2:E:=(b.vK.dot b.vH:E);set j:E:=a1*α+a2*β;set i:E:=-a2*α+a1*β;set c1:E:=if s<=0 then -1/2+(2*s+1)*(1/2-j) else -j
 set c2:E:=if s<=0 then j else j+(2*s)*(1/2-j)
 have w:Qe (ZJ b s α β) b.vN=
  Q3 (kQ.vk c1 b.vI) (Q3 (kQ.vk c2 b.vH)
   (Q3 (kQ.vk (-a2*i) b.vJ) (kQ.vk (a1*i) b.vK))):=by
  unfold ZJ;simp only[S,↓reduceIte,QJ];rfl
 rcases kQ.turn_cases W S M L k with h | h | h | h
 . have D:QY b a=((ZX a).1,(ZX a).2,b.vK):=by
    simp[QY,h]
   have v:a1=1:=by{simp[a1,h,kQ.dot_self]};have t:a2=0:=by{simp[a2,h,kQ.vj (kQ.vh k)]};have e:j=α:=by{dsimp only[j];rw[v,t];ring};have c:i=β:=by{dsimp only[i];rw[v,t];ring};rw[D];refine⟨h ▸ M,L,h ▸ k,?_,?_,?_,by rw[e,c]⟩;{rw[w,h,v,t];simp[kQ.vd,kQ.vc,kQ.vb,kQ.va (kQ.vh L),kQ.va (kQ.vh k)]};{rwa[e]};{rwa[c]}
 . have D:QY b a=(!(ZX a).1,!(ZX a).2,b.vK.neg):=by
    simp[QY,h,gN]
   have v:a1=-1:=by{simp[a1,h,kQ.dot_neg]};have t:a2=0:=by{simp[a2,h,kQ.vj (kQ.vi (kQ.vh k))]};have e:j=-α:=by{dsimp only[j];rw[v,t];ring};have c:i=-β:=by{dsimp only[i];rw[v,t];ring};rw[D]
   refine⟨h ▸ kQ.vi M,kQ.vi L,h ▸ kQ.vi (kQ.vh (kQ.vi (kQ.vh k))),
    ?_,?_,?_,by rw[e,c,abs_neg,abs_neg]⟩
   {rw[w,h,v,t,w3];simp[kQ.vd,kQ.vc,kQ.vb,kQ.va (kQ.vh L),kQ.va (kQ.vi (kQ.vh k))]};{rw[e];cases hc1:(ZX a).1 <;> rw[hc1] at O <;> simpa using O};{rw[c];cases hc2:(ZX a).2 <;> rw[hc2] at N <;> simpa using N}
 . have D:QY b a=((ZX a).2,!(ZX a).1,b.vJ.neg):=by
    simp[QY,h,X4 (kQ.vh k),X4 (kQ.vi (kQ.vh k))]
   have v:a1=0:=by{simp[a1,h,kQ.vj k]};have t:a2=1:=by{simp[a2,h,kQ.dot_self]};have e:j=β:=by{dsimp only[j];rw[v,t];ring};have c:i=-α:=by{dsimp only[i];rw[v,t];ring};rw[D]
   refine⟨h ▸ L,kQ.vi M,h ▸ kQ.vi (kQ.vh k),
    ?_,?_,?_,by rw[e,c,abs_neg,max_comm]⟩
   {rw[w,h,v,t,w3];simp[kQ.vd,kQ.vc,kQ.vb,kQ.va (kQ.vh M),kQ.va k]};{rwa[e]};{rw[c];cases hc1:(ZX a).1 <;> rw[hc1] at O <;> simpa using O}
 . have D:QY b a=(!(ZX a).2,(ZX a).1,b.vJ):=by
    simp[QY,h,gN,X4 (kQ.vh (kQ.vi k)),X4 (kQ.vi (kQ.vh (kQ.vi k)))]
   have v:a1=0:=by{simp[a1,h,kQ.vj (kQ.vi k)]};have t:a2=-1:=by{simp[a2,h,kQ.dot_neg]};have e:j=-β:=by{dsimp only[j];rw[v,t];ring};have c:i=α:=by{dsimp only[i];rw[v,t];ring};rw[D]
   refine⟨h ▸ kQ.vi L,M,h ▸ kQ.vh (kQ.vi k),
    ?_,?_,?_,by rw[e,c,abs_neg,max_comm]⟩
   {rw[w,h,v,t];simp[kQ.vd,kQ.vc,kQ.vb,kQ.va (kQ.vh M),kQ.va (kQ.vi k)]};{rw[e];cases hc2:(ZX a).2 <;> rw[hc2] at N <;> simpa using N};{rwa[c]}
lemma ye {α:Type}(f:Bool->Bool->Bool->α)(c b j i e:Bool)(h:¬(i=!c/\e=!b)):f j i e∈[f false c b,f true c b,f false (!c) b,f false c (!b),f true (!c) b,f true c (!b)]:=by cases j <;> cases i <;> cases e <;> cases c <;> cases b <;> simp_all
lemma wV {α:Type}(f:Bool->Bool->Bool->α)(b i e c:Bool)(h:¬(i=false/\e=true/\c=!b)):f i e c∈[f false false b,f false true b,f true false b,f true true b,f false false (!b),f true false (!b),f true true (!b)]:=by cases i <;> cases e <;> cases c <;> cases b <;> simp_all
lemma gA {α:Type}(f:Bool->Bool->Bool->α)(b i e c:Bool)(h:c=!b->i=false/\e=true):f i e c∈[f false true b,f false false b,f true true b,f true false b,f false true (!b)]:=by cases i <;> cases e <;> cases c <;> cases b <;> simp_all
lemma Ks {b:kO}(hb:Qh b=true)(h:b.vI=b.vH)(a:Fin 4){s:E}(hs:-1/2<=s/\s<=1/2){q:Q6}(h3:q∈KS a)(h5:1/4 < max |q.1.1| |q.1.2|){c:T×T×T}(h4:c.1<64)(W:(((ZJ b s q.1.1 q.1.2).1:ZB),((ZJ b s q.1.1 q.1.2).2.1,(ZJ b s q.1.1 q.1.2).2.2))∈Xu c):c∈QA b a:=by
 obtain⟨_,O,N,w,_,_,_,_,_,_,_,_,_,_⟩:=ZS hb;set α:=q.1.1;set β:=q.1.2;have i:=XG hb hs q.2.1 q.2.2;rcases h3 with⟨S,R,_,_⟩;unfold QA;have h0:(b.vI==b.vH)=true:=zZ.mpr h;simp only[h0,↓reduceIte];obtain⟨p1,p2,p3,M,_,k,j⟩:=K8 hb O N w i.1 i.2.1 i.2.2 h4 W;have L:b.vJ.vm (Qe (ZJ b s α β) b.vN)=α:=by{unfold ZJ;simp only[h,↓reduceIte,QJ,kQ.vd,kQ.vc,kQ.vb,kQ.va (kQ.vh (h ▸ O)),kQ.va w];ring};have D:b.vK.vm (Qe (ZJ b s α β) b.vN)=β:=by{unfold ZJ;simp only[h,↓reduceIte,QJ,kQ.vd,kQ.vc,kQ.vb,kQ.va (kQ.vh (h ▸ N)),kQ.va (kQ.vh w)];ring};rw[L] at k;rw[D] at j;rw[M]
 have e:¬(p2=!(ZX a).1/\p3=!(ZX a).2):=by
  rintro⟨rfl,rfl⟩;unfold Zx at k j
  have v:|α|<1/16:=by
   cases h1:(ZX a).1 <;> rw[h1] at S k <;>
    simp only[xU,xT,jX,↓reduceIte] at S k <;>
    exact qC.mpr ⟨by linarith,by linarith⟩
  have t:|β|<1/16:=by
   cases h2:(ZX a).2 <;> rw[h2] at R j <;>
    simp only[xU,xT,jX,↓reduceIte] at R j <;>
    exact qC.mpr ⟨by linarith,by linarith⟩
  linarith[qV v t]
 exact ye (Qg b b.vI b.vJ b.vK) _ _ p1 p2 p3 e
lemma KQ {b:kO}(hb:Qh b=true)(O:b.vI≠b.vH)(a:Fin 4){s:E}(hs:-1/2<=s/\s<=1/2){q:Q6}(hh:q∈KS a)(h4:1/4 < max |q.1.1| |q.1.2|){c:T×T×T}(hn:c.1<64)(hd:(((ZJ b s q.1.1 q.1.2).1:ZB),((ZJ b s q.1.1 q.1.2).2.1,(ZJ b s q.1.1 q.1.2).2.2))∈Xu c):c∈QA b a:=by
 set α:=q.1.1;set β:=q.1.2;have R:=XG hb hs q.2.1 q.2.2;rcases hh with⟨hj,hi,_,_⟩;unfold QA;have hf:(b.vI==b.vH)=false:=q3 O;simp only[hf,jX,↓reduceIte];have h6:=wQ hb O a (s:=s) hj hi;dsimp only at h6;rcases h6 with⟨hl,he,hc,W,k,M,h0⟩;set a1:E:=(b.vJ.dot b.vH:E);set a2:E:=(b.vK.dot b.vH:E);set e:E:=a1*α+a2*β;set h:E:=-a2*α+a1*β;set c1:E:=if s<=0 then -1/2+(2*s+1)*(1/2-e) else -e
 set c2:E:=if s<=0 then e else e+(2*s)*(1/2-e)
 obtain⟨p1,p2,p3,h5,v,t,N⟩:=K8 hb hl he hc R.1 R.2.1 R.2.2 hn hd;have w:=gn hb O c1 c2 h
 have h1:Qe (ZJ b s α β) b.vN=
  Q3 (kQ.vk c1 b.vI) (Q3 (kQ.vk c2 b.vH)
   (Q3 (kQ.vk (-a2*h) b.vJ) (kQ.vk (a1*h) b.vK))):=by
  unfold ZJ;simp only[O,↓reduceIte,QJ];rfl
 rw[h1] at v t;dsimp only at w;rw[w.1] at v;rw[w.2.1] at t;rw[W] at N;rw[h5];have hg:=qC.mp (QE hb O q.2.1 q.2.2)
 have L:p3=!(QY b a).2.1->|h|<1/16:=fun i=>by
  rw[i] at N;unfold Zx at N
  cases hsp_v:(QY b a).2.1 <;> rw[hsp_v] at M N <;>
   simp only[xU,xT,jX,↓reduceIte] at M N <;>
   exact qC.mpr ⟨by linarith,by linarith⟩
 have j:|h|<1/16->1/4 < |e|:=fun hq=>by
  have:1/4 < max |e| |h|:=h0 ▸ h4
  rcases le_or_gt |e| |h| with hk | hm;{rw[zS hk] at this;linarith};{rwa[zU hm.le] at this}
 cases hsu_val:(QY b a).1;{simp only[jX,↓reduceIte];have D:¬(p1=false/\p2=true/\p3=!(QY b a).2.1):=by{rintro⟨rfl,rfl,i⟩;unfold Zx at v t;have S:=j (L i);rw[hsu_val] at k;simp only[jX,↓reduceIte] at k;have h9:e < -1/4:=by{rcases abs_cases e with⟨ha,_⟩ | ⟨ha,_⟩ <;> linarith};by_cases h7:s<=0;{have h2:c2=e:=by{simp[c2,h7]};simp only[↓reduceIte,h2] at t;linarith};{have h3:c1=-e:=by{simp[c1,h7]};simp only[jX,↓reduceIte,h3] at v;linarith}};exact wV (Qg b b.vI b.vH (QY b a).2.2) _ p1 p2 p3 D};{simp only[↓reduceIte];have D:p3=!(QY b a).2.1->p1=false/\p2=true:=fun i=>by{unfold Zx at v t;have S:=j (L i);rw[hsu_val] at k;simp only[↓reduceIte] at k;have h8:1/4<e:=by{rcases abs_cases e with⟨ha,_⟩ | ⟨ha,_⟩ <;> linarith};have hp:c1<=-e:=by{dsimp only[c1];split_ifs <;> nlinarith};have ho:e<=c2:=by{dsimp only[c2];split_ifs <;> nlinarith};constructor;{cases p1;rfl;simp only[↓reduceIte] at v;linarith};{cases p2;simp only[jX,↓reduceIte] at t;linarith;rfl}};exact gA (Qg b b.vI b.vH (QY b a).2.2) _ p1 p2 p3 D}
lemma JZ {b:kO}(v:Qh b=true)(a:Fin 4){s:E}(t:-1/2<=s/\s<=1/2){q:Q6}(i:q∈KS a)(e:1/4 < max |q.1.1| |q.1.2|){c:T×T×T}(k:c.1<64)(h:(((ZJ b s q.1.1 q.1.2).1:ZB),((ZJ b s q.1.1 q.1.2).2.1,(ZJ b s q.1.1 q.1.2).2.2))∈Xu c):c∈QA b a:=by by_cases j:b.vI=b.vH;{exact Ks v j a t i e k h};{exact KQ v j a t i e k h}
lemma XQ (d:kQ)(b:Bool)(t y z vt vy vz:T):let r:=XB d b (t,y,z)
 (XA d≠0->r.1=t)/\
 (XA d≠1->r.2.1=y)/\
 (XA d≠2->r.2.2=z)/\
 (XA d=0->t=vt % 64->r.1=vt % 64\/r.1=(vt+63) % 64)/\
 (XA d=1->y=vy->r.2.1=vy\/r.2.1=vy-1)/\
 (XA d=2->z=vz->r.2.2=vz\/r.2.2=vz-1):=by
 cases d <;> cases b <;>
  simp[XB,WY,kQ.neg,XA] <;>
  (intro h;rw[h];omega)
lemma WH (a b c:Fin 3)(i:a≠b)(h:a≠c)(e:b≠c):(a=0\/b=0\/c=0)/\(a=1\/b=1\/c=1)/\(a=2\/b=2\/c=2):=by fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
lemma Xf {b:kO}{w v D:kQ}(h2:w.ortho v=true)(h1:w.ortho D=true)(S:v.ortho D=true)(O N R:Bool):let r:=Qg b w v D O N R
 (r.1=b.vt % 64\/r.1=(b.vt+63) % 64)/\
 (r.2.1=b.vy\/r.2.1=b.vy-1)/\
 (r.2.2=b.vz\/r.2.2=b.vz-1):=by
 have i:=JK h2;have h:=JK h1;have c:=JK S;obtain⟨h0,h3,W⟩:=WH (XA w) (XA v) (XA D) i h c;dsimp only[Qg];set L:=XB w O (b.vt % 64,b.vy,b.vz);set M:=XB v N L;have t:=XQ w O (b.vt % 64) b.vy b.vz b.vt b.vy b.vz;have k:=XQ v N L.1 L.2.1 L.2.2 b.vt b.vy b.vz;have j:=XQ D R M.1 M.2.1 M.2.2 b.vt b.vy b.vz;refine⟨?_,?_,?_⟩;{rcases h0 with e | e | e;{rw[j.1 (e ▸ h.symm),k.1 (e ▸ i.symm)];exact t.2.2.2.1 e rfl};{rw[j.1 (e ▸ c.symm)];exact k.2.2.2.1 e (t.1 (e ▸ i))};{exact j.2.2.2.1 e ((k.1 (e ▸ c)).trans (t.1 (e ▸ h)))}};{rcases h3 with e | e | e;{rw[j.2.1 (e ▸ h.symm),k.2.1 (e ▸ i.symm)];exact t.2.2.2.2.1 e rfl};{rw[j.2.1 (e ▸ c.symm)];exact k.2.2.2.2.1 e (t.2.1 (e ▸ i))};{exact j.2.2.2.2.1 e ((k.2.1 (e ▸ c)).trans (t.2.1 (e ▸ h)))}};{rcases W with e | e | e;{rw[j.2.2.1 (e ▸ h.symm),k.2.2.1 (e ▸ i.symm)];exact t.2.2.2.2.2 e rfl};{rw[j.2.2.1 (e ▸ c.symm)];exact k.2.2.2.2.2 e (t.2.2.1 (e ▸ i))};{exact j.2.2.2.2.2 e ((k.2.2.1 (e ▸ c)).trans (t.2.2.1 (e ▸ h)))}}
lemma Kl {b:kO}(M:Qh b=true)(a:Fin 4){c:T×T×T}(e:c∈QA b a):(c.1=b.vt % 64\/c.1=(b.vt+63) % 64)/\(c.2.1=b.vy\/c.2.1=b.vy-1)/\(c.2.2=b.vz\/c.2.2=b.vz-1):=by
 obtain⟨_,L,D,w,_,_,_,_,_,_,_,_,_,_⟩:=ZS M;unfold QA at e;by_cases k:b.vI=b.vH
 . have h:(b.vI==b.vH)=true:=zZ.mpr k;simp only[h,↓reduceIte,xb,List.not_mem_nil,or_false] at e
   rcases e with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact Xf L D w _ _ _
 . have h:(b.vI==b.vH)=false:=q3 k;simp only[h,jX,↓reduceIte] at e
   have t:=wQ M k a (s:=0) (α:=0) (β:=0)
    (by cases (ZX a).1 <;> norm_num) (by cases (ZX a).2 <;> norm_num)
   dsimp only at t;rcases t with⟨v,j,i,_,_,_,_⟩;cases hsu:(QY b a).1
   . rw[hsu] at e;simp only[jX,↓reduceIte,xb,List.not_mem_nil,or_false] at e
     rcases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact Xf v j i _ _ _
   . rw[hsu] at e;simp only[↓reduceIte,xb,List.not_mem_nil,or_false] at e
     rcases e with rfl | rfl | rfl | rfl | rfl <;>
      exact Xf v j i _ _ _
def Jk (b:kO):Bool:=
 let c:=b.vt % 64
 if c==0||c==1 then (b.vy==12&&b.vz==4&&b.vI==.px&&b.vH==.px)||b.vy==16||b.vy==20 else true
lemma gx:Xe.all Jk=true:=by decide
lemma gw:Xd.all Jk=true:=by decide
lemma gv:Xc.all Jk=true:=by decide
lemma gu:K2.all Jk=true:=by decide
lemma gs:Xb.all Jk=true:=by decide
lemma gr:Xa.all Jk=true:=by decide
lemma y5 (i:Fin 400):Jk (Zw i)=true:=by have b:Zw i∈ZZ:=(X3 _).mpr ⟨i,rfl⟩;unfold ZZ at b;simp only[xa] at b;rcases b with ((((h | h) | h) | h) | h) | h;{exact x5.mp gx _ h};{exact x5.mp gw _ h};{exact x5.mp gv _ h};{exact x5.mp gu _ h};{exact x5.mp gs _ h};{exact x5.mp gr _ h}
lemma wr {y z:E}(h9:y<=13)(S:1/2<=|y-12|\/1/2<=|z-4|):(((1/2:E):ZB),(y,z))∉xz Jf:=by
 rintro⟨⟨θ,q⟩,t⟩
 induction θ using k7 with
 | H τ=>
  rw[Xi] at t;unfold Qr J2 at t;dsimp only at t;set k:z5:=⌊τ⌋;set i:Fin 400:=⟨(k % 400).toNat,by omega⟩;set b:=Zw i;have hb:=ZU i
  have hs:-1/2<=(τ-(k:E))-1/2/\(τ-(k:E))-1/2<=1/2:=
   ⟨by linarith[xl τ],by linarith[xm τ]⟩
  have L:=XG hb hs q.2.1 q.2.2;have h1:=zA jc t;have h2:=zA (fun v=>v.2.1) t;have h3:=zA (fun v=>v.2.2) t;dsimp only at h1 h2 h3;obtain⟨m,hm⟩:=JC.mp h1;set n:z5:=-(m+k/400)
  have j:|(b.vt:E)-(1/2+64*(n:E))|<=1/2:=by
   have:(ZJ b ((τ-(k:E))-1/2) q.1.1 q.1.2).1-(b.vt:E)=
    -((b.vt:E)-(1/2+64*(n:E))):=by
    dsimp only[n];push_cast;linarith
   rw[<-abs_neg,<-this];exact L.1
  have M:b.vt % 64=0\/b.vt % 64=1:=by{have h6:(64*(n:E))<=(b.vt:E):=by{linarith[(zH.mp j).1]};have h7:(b.vt:E)<=64*(n:E)+1:=by{linarith[(zH.mp j).2]};have hc:64*n<=(b.vt:z5):=by{exact_mod_cast h6};have hd:(b.vt:z5)<=64*n+1:=by{exact_mod_cast h7};omega};have c:=y5 i;unfold Jk at c;dsimp only at c;have h0:((b.vt % 64==0)||(b.vt % 64==1))=true:=by{rcases M with h | h <;> simp[h]};rw[h0] at c;simp only[↓reduceIte,jW,jV,zZ] at c;have e:=zH.mp (h2 ▸ L.2.1);have h8:=zH.mp (h3 ▸ L.2.2);rcases c with (⟨⟨⟨R,h4⟩,h5⟩,W⟩ | O) | N;{have D:=Qf hb hs q.2.1 q.2.2 1 b.vy;have w:=Qf hb hs q.2.1 q.2.2 2 b.vz;simp only[kQ.vn,kO.vN,ZI,h5,W,q4,↓reduceIte,kQ.vg,bne_self_eq_false,jX] at D w;rw[h2] at D;rw[h3] at w;rw[R] at D;rw[h4] at w;push_cast at D w;rcases S with hf | he;{rcases abs_cases (y-12) with⟨ha,_⟩ | ⟨ha,_⟩ <;> linarith};{rcases abs_cases (z-4) with⟨ha,_⟩ | ⟨ha,_⟩ <;> linarith}};{rw[O] at e;push_cast at e;linarith};{rw[N] at e;push_cast at e;linarith}
end P
namespace P
open Set Topology kI
open scoped Manifold unitInterval
structure kL where
 Ft:T->T->T->xu (Fin 5)
 Fy:T->T->T->xu (Fin 5)
 Fz:T->T->T->xu (Fin 5)
 gCC:T×T×T->T×T×T->xu (Fin 5)
 gWC:Fin 4->T×T×T->xu (Fin 5)
 gWW:Fin 4->Fin 4->xu (Fin 5)
 Zh:T->T->T->Bool
 Zi:T->T->T->Bool
 Zj:T->T->T->Bool
 Zk:∀c1 c2:T×T×T,gCC c1 c2=
  let (t1,y1,z1):=c1;let (t2,y2,z2):=c2
  let (gt,t'):=
   if t1==t2 then ((1:xu (Fin 5)),t1) else if (t1+1) % 64==t2 then (Ft t1 y1 z1,t2) else if (t2+1) % 64==t1 then ((Ft t2 y1 z1)⁻¹,t2) else (1,t1)
  let (gy,y'):=
   if y1==y2 then ((1:xu (Fin 5)),y1) else if y1+1==y2 then (Fy t' y1 z1,y2) else if y2+1==y1 then ((Fy t' y2 z1)⁻¹,y2) else (1,y1)
  let gz:=
   if z1==z2 then (1:xu (Fin 5)) else if z1+1==z2 then Fz t' y' z1 else if z2+1==z1 then (Fz t' y' z2)⁻¹ else 1
  gt*gy*gz
 Zl:∀a:Fin 4,gWW a a=1
 Zm:∀a b:Fin 4,gWW a b*gWW b a=1
 Zn:∀{t y z:T},t<64->1<=y->y<=23->Zj t y z=false->Ft ((t+63) % 64) (y-1) z*Fy t (y-1) z=Fy ((t+63) % 64) (y-1) z*Ft ((t+63) % 64) y z
 Zo:∀{t y z:T},t<64->1<=y->y<=23->1<=z->Zh t y z=false->Fy t (y-1) (z-1)*Fz t y (z-1)=Fz t (y-1) (z-1)*Fy t (y-1) z
 Zp:∀{t y z:T},t<64->y<=23->1<=z->Zi t y z=false->Ft ((t+63) % 64) y (z-1)*Fz t y (z-1)=Fz ((t+63) % 64) y (z-1)*Ft ((t+63) % 64) y z
 Zq:∀{c1 c2:T×T×T},c1.1<64->c1.2.1<24->c1.2.2<8->c2.1<64->c2.2.1<24->c2.2.2<8->(c1.2.1=0\/c1.2.1=23\/c1.2.2=0\/c1.2.2=7)->(c2.2.1=0\/c2.2.1=23\/c2.2.2=0\/c2.2.2=7)->(c1.1=c2.1\/(c1.1+1) % 64=c2.1\/(c2.1+1) % 64=c1.1)->(c1.2.1=c2.2.1\/c1.2.1+1=c2.2.1\/c2.2.1+1=c1.2.1)->(c1.2.2=c2.2.2\/c1.2.2+1=c2.2.2\/c2.2.2+1=c1.2.2)->gCC c1 c2=1
 wc_ww:∀{b:kO},b∈ZZ->∀{a a':Fin 4},(a,a')∈([(0,1),(1,0),(1,2),(2,1),(2,3),(3,2),(3,0),(0,3)]:List (Fin 4×Fin 4))->∀{c:T×T×T},c∈QA b a->c∈QA b a'->gWW a a'*gWC a' c=gWC a c
 wc_cc:∀{b:kO},b∈ZZ->∀(a:Fin 4) {c1 c2:T×T×T},c1∈QA b a->c2∈QA b a->
  (let (t1,y1,z1):=c1;let (t2,y2,z2):=c2
   let dt:=if t1==t2 then 0 else if (t1+1) % 64==t2||(t2+1) % 64==t1 then 1 else 2
   let dy:=if y1==y2 then 0 else if y1+1==y2||y2+1==y1 then 1 else 2
   let dz:=if z1==z2 then 0 else if z1+1==z2||z2+1==z1 then 1 else 2
   let l1:=dt+dy+dz
   (if l1<=1 then false else if l1>=3 then true else if dt==0 then Zh t1 (max y1 y2) (max z1 z2) else if dy==0 then Zi (if (t1+1) % 64==t2 then t2 else t1) y1 (max z1 z2) else Zj (if (t1+1) % 64==t2 then t2 else t1) (max y1 y2) z1)=false)->
  gWC a c1*gCC c1 c2=gWC a c2
 Zr:∀{t y z:T},t<64->Zh t y z=true->∃b∈ZZ,
  ((b.vH==.px&&b.vt % 64==t&&b.vy-1==y-1&&b.vz==z) || (b.vH==.nx&&(b.vt-1) % 64==t&&b.vy-1==y-1&&b.vz==z))=true
 Zs:∀{t y z:T},t<64->Zi t y z=true->∃b∈ZZ,
  ((b.vH==.py&&b.vt % 64==(((t+63) % 64)+1) % 64&&b.vy==y&&b.vz==z) || (b.vH==.ny&&b.vt % 64==(((t+63) % 64)+1) % 64&&b.vy-1==y&&b.vz==z))=true
 Zt:∀{t y z:T},t<64->Zj t y z=true->∃b∈ZZ,
  ((b.vH==.pz&&b.vt % 64==t&&b.vy==y&&b.vz==z) || (b.vH==.nz&&b.vt % 64==t&&b.vy==y&&b.vz-1==z))=true
 Zu:∀{t y z:T},1<=z->Fz t y z=1
 Zv :gCC (0,12,4) (0,11,4)*gCC (0,11,4) (0,11,3) *gCC (0,11,3) (0,12,3)*gCC (0,12,3) (0,12,4)≠1
abbrev Jr:Type:=kJ o ZQ
abbrev J7:Type:={w:Jr // Qn o ZQ w}
abbrev Jy:Type:=Fin 64×Fin 24×Fin 8
abbrev Vs:Type:=Option (Fin 4 ⊕ Jy)
abbrev KV:ZB×D3->Jr:=
 kH.inl (φ:=ZR o) (hφ:=ZA ZQ)
abbrev wR:D2×Q2->Jr:=
 kH.inr (φ:=ZR o) (hφ:=ZA ZQ)
def ZL (c:Jy):T×T×T:=(c.1.1,c.2.1.1,c.2.2.1)
lemma Jb:zh Q4:=
 J.subtype_mk _
lemma wo:xr Q4:=
 fun a b h=>j8 (zA (j9:D3->QZ) h)
lemma QR {i e:ZB}{c b:S2}(h:(i,Q4 c)=(e,Q4 b)):(i,c)=(e,b):=
 jb (zA (jc:ZB×D3->ZB) h) (wo (zA (jd:ZB×D3->D3) h))
lemma J5 (u:S2):ZP (Q4 u).1=u:=by change ZP u.1=u;have:=ZW qM u;simpa only [qb] using this
lemma VE:zo Jr:=
 have:Fact (0<(64:E)):=⟨by norm_num⟩
 Quotient.compactSpace
lemma yO:zs Jr:=by
 have:Fact (0<(64:E)):=⟨by norm_num⟩
 have c:zE (Vh:Set (D2×Q2)):=isClosed_eq (z8.comp (kE z7)) Q;have e:zo Vh:=qY.mp c.isCompact
 have b:zh (ZR o):=by
  refine (kG (JG.comp ?_)).prodMk (Jb.comp (kF (JG.comp ?_)))
  all_goals
   refine (j5 ?_ (QV.comp (kF J)))
   exact (ZY (kE (kG J)).continuousOn
    (fun p _=>by
     dsimp only[Function.comp_apply];have j:‖p.1.1.1‖=1:=p.2
     linarith)).comp_continuous z9 (fun _=>trivial)
 exact kH.v8 (hφ:=ZA ZQ) c b fun K i=>by{have h:zF (j9 ⁻¹' K:Set Vh):=(i.preimage J).isCompact;exact (h.image b).isClosed}
lemma KL:zE {w:Jr | Qn o ZQ w}:=by
 rw[<-qP,kH.isOpen_iff (hφ:=ZA ZQ)];have j:zD {q:Q6 | q.1∈Qz}:=(zB (kG J).abs Q).inter (zB (kF J).abs Q);have i:zD (o '' (xw×ˢ{q:Q6 | q.1∈Qz})):=Xm _ (zC.prod j);constructor
 . have b:KV ⁻¹' {w:Jr | Qn o ZQ w}ᶜ={p:ZB×D3 | ‖p.2.1‖<1} ∪
    ({p:ZB×D3 | (1/2:E)<‖p.2.1‖} ∩ (fun p:ZB×D3=>(p.1,ZP p.2.1)) ⁻¹'
     (o '' (xw×ˢ{q:Q6 | q.1∈Qz}))):=by
    ext ⟨t,v⟩;simp only[xB,mem_compl_iff,xD,xF,mem_inter_iff];have h3:‖v.1‖<=1:=zv.mp v.2;constructor;{intro S;by_cases W:‖v.1‖<1;{exact xO W};{have h6:‖v.1‖=1:=zJ h3 (qw.mp W);refine xP ⟨by linarith,?_⟩;let u:S2:=⟨v.1,zu.mpr h6⟩;have h5:ZP v.1=u:=by{have:=ZW qM u;simpa only [qb] using this};rw[h5];by_contra e;exact S (xO ⟨t,u,rfl,e⟩)}};{rintro (W | ⟨h9,L⟩) hb;{rcases hb with⟨t',u',b,_⟩ | ⟨z,q,b,_⟩;{have D:v=Q4 u':=zA jd (kH.kU b);have h1:‖v.1‖=1:=by{rw[D];exact zu.mp u'.2};linarith};{obtain⟨_,c⟩:=(kH.kT (z,q) (t,v)).mp b.symm;have D:Q4 (o (ZC z.1,ZM q)).2=v:=zA jd c;have h1:‖v.1‖=1:=by{rw[<-D];exact zu.mp (o _).2.2};linarith}};{rcases hb with⟨t',u',b,e⟩ | ⟨z,q,b,k⟩;{have R:=kH.kU b;have ht':t=t':=zA jc R;have hv':v=Q4 u':=zA jd R;rw[ht',hv',J5] at L;exact e L};{obtain⟨_,c⟩:=(kH.kT (z,q) (t,v)).mp b.symm;have ht':(o (ZC z.1,ZM q)).1=t:=zA jc c;have hv':Q4 (o (ZC z.1,ZM q)).2=v:=zA jd c;rw[<-ht',<-hv',J5] at L;rcases L with⟨⟨hc,q'⟩,⟨_,M⟩,h0⟩;have N:q'=ZM q:=zA jd (ZQ h0);rw[N] at M;have h8:=(Q9 q.1).mp M;have h7:=(ZT q.1).mp k;linarith}}}
   rw[b];refine (zB (z8.comp (kE z6)) Q).union ?_;have h4:zD {p:ZB×D3 | (1/2:E)<‖p.2.1‖}:=zB Q (z8.comp (kE z6))
   have c:zi (fun p:ZB×D3=>(p.1,ZP p.2.1))
    {p:ZB×D3 | (1/2:E)<‖p.2.1‖}:=
    z7.continuousOn.prodMk
     (Qk (kE z6).continuousOn
      (fun p hp=>zO (by norm_num) hp))
   exact c.isOpen_inter_preimage h4 i
 . have b:wR ⁻¹' {w:Jr | Qn o ZQ w}ᶜ=
    {p:D2×Q2 | p.2.1∈Qz}:=by
    ext ⟨z,q⟩;simp only[xB,mem_compl_iff,xD];constructor;{intro S;by_contra hni;have k:q.1∈JM:=by{rw[ZT];have hd:‖Zy q.1‖<=1/4:=(QN q.1).mp q.2;have ha:¬(‖Zy q.1‖<1/4):=fun h=>hni ((Q9 q.1).mpr h);linarith};exact S (xP ⟨z,q,rfl,k⟩)};{intro O hb;rcases hb with⟨t,u,b,e⟩ | ⟨z',q',b,k⟩;{obtain⟨_,c⟩:=(kH.kT (z,q) (t,Q4 u)).mp b;apply e;refine⟨(ZC z.1,ZM q),⟨trivial,O⟩,QR c⟩};{have N:q=q':=zA jd (kH.kV b);rw[<-N] at k;have h1:=(Q9 q.1).mp O;have h2:=(ZT q.1).mp k;linarith}}
   rw[b];exact (zB (kG (kE z6)).abs Q).inter (zB (kF (kE z6)).abs Q)
def Wt:Set (ZB×S2):=
 xw×ˢ(ZH '' (xJ (1-Zx) (23+Zx)×ˢxJ (1-Zx) (7+Zx)))
def Qj:Set (ZB×S2):=
 o '' (xw×ˢ(ZM '' xw))
lemma gQ:zF Wt:=
 haveI:Fact (0<(64:E)):=⟨by norm_num⟩
 qI.prod ((isCompact_Icc.prod isCompact_Icc).image ZD.continuous)
lemma wY:zF Qj:=(qI.prod (qI.image QV)).image JG
lemma VA:zE Qj:=
 wY.isClosed
lemma Vn (x:Circle×Q6):o x∈Wt:=by have b:=wf (ZG.symm x.1,x.2);refine⟨trivial,(Jf (ZG.symm x.1,x.2)).2,⟨?_,?_⟩,rfl⟩;{unfold Zx;constructor <;> linarith[b.1.1,b.1.2]};{unfold Zx;constructor <;> linarith[b.2.1,b.2.2]}
def Yf:Set Jr:=
 (kH.inl (φ:=ZR o) (hφ:=ZA ZQ) '' ((fun p:ZB×S2=>(p.1,Q4 p.2)) '' Wt)) ∪
 (kH.inr (φ:=ZR o) (hφ:=ZA ZQ) '' xw)
lemma yJ:zE Yf:=by
 haveI:zs Jr:=yO
 have c:zF (kH.inl (φ:=ZR o) (hφ:=ZA ZQ) '' ((fun p:ZB×S2=>(p.1,Q4 p.2)) '' Wt)):=(gQ.image (z7.prodMk (Jb.comp z6))).image
  kH.kW
 have b:zF (kH.inr (φ:=ZR o) (hφ:=ZA ZQ) '' (xw:Set (D2×Q2))):=qI.image kH.kX;exact (c.union b).isClosed
def X9:Set J7:=j9 ⁻¹' Yfᶜ
lemma gO:zD X9:=
 yJ.isOpen_compl.preimage J
def Ya (c:Jy):Set (ZB×S2):=(Prod.map id ZH) '' Xu (ZL c)
lemma WF (c:Jy):zD (Ya c):=(IsOpenMap.id.prodMap ZD.isOpenMap) _ (W2 (ZL c))
def Ws (c:Jy):Set Jr:=
 kH.inl (φ:=ZR o) (hφ:=ZA ZQ) ''
  {p:ZB×D3 | (1/2:E)<‖p.2.1‖/\(p.1,ZP p.2.1)∈Ya c \ Qj}
lemma gF (c:Jy):zD (Ws c):=by
 have b:zD {p:ZB×D3 | (1/2:E)<‖p.2.1‖}:=zB Q (z8.comp (kE z6))
 have h:zi (fun p:ZB×D3=>(p.1,ZP p.2.1))
  {p:ZB×D3 | (1/2:E)<‖p.2.1‖}:=
  z7.continuousOn.prodMk
   (Qk (kE z6).continuousOn
    (fun p k=>zO (by norm_num) k))
 have j:zD {p:ZB×D3 | (1/2:E)<‖p.2.1‖/\(p.1,ZP p.2.1)∈Ya c \ Qj}:=h.isOpen_inter_preimage b ((WF c).sdiff VA);refine kH.kY j ?_;rintro⟨⟨z,q⟩,t⟩ ⟨_,e⟩;apply e.2
 have i:ZP (Q4 (o (ZC z.1,ZM q)).2).1=
  (o (ZC z.1,ZM q)).2:=by
  have:=ZW qM (o (ZC z.1,ZM q)).2;rwa[qb] at this
 change ((o (ZC z.1,ZM q)).1,ZP (Q4 (o (ZC z.1,ZM q)).2).1)∈Qj;rw[i];exact⟨(ZC z.1,ZM q),⟨trivial,⟨q,trivial,rfl⟩⟩,rfl⟩
def Xn (c:Jy):Set J7:=j9 ⁻¹' Ws c
lemma gG (c:Jy):zD (Xn c):=(gF c).preimage J
def Wr (a:Fin 4):Set Jr:=
 JI o ZQ xw (KS a) ∪
 kH.inr (φ:=ZR o) (hφ:=ZA ZQ) ''
  {p:D2×Q2 | ‖p.1.1‖<1/\ZM p.2∈KS a}
lemma gD (a:Fin 4):zD (Wr a):=by
 refine (Kh Xm zC (yH a)).union ?_;rw[kH.isOpen_iff];constructor
 . have b:kH.inl (φ:=ZR o) (hφ:=ZA ZQ) ⁻¹'
    (kH.inr '' {p:D2×Q2 | ‖p.1.1‖<1/\ZM p.2∈KS a})=∅:=by
    ext a';simp only[xB,xA,mem_empty_iff_false,iff_false];rintro⟨⟨z,q⟩,⟨h,_⟩,e⟩;obtain⟨c,_⟩:=(kH.kT (z,q) a').mp e;change ‖z.1‖=1 at c;linarith
   rw[b];exact isOpen_empty
 {rw[kH.kV.preimage_image];exact (zB (z8.comp (kE z7)) Q).inter ((yH a).preimage (QV.comp z6))}
def JL (a:Fin 4):Set J7:=j9 ⁻¹' Wr a
lemma gE (a:Fin 4):zD (JL a):=(gD a).preimage J
lemma Qx {c:Jy}{w:J7}:w∈Xn c↔∃p:ZB×(E×E),p∈Xu (ZL c)/\(p.1,ZH p.2)∉Qj/\w.1=KV (p.1,Q4 (ZH p.2)):=by constructor;{rintro⟨⟨t,v⟩,⟨h0,i,h⟩,e⟩;have h1:‖v.1‖=1:=by{rcases w.2 with⟨t',u',M,_⟩ | ⟨z,q,M,_⟩;{have:=kH.kU (e.trans M);have W:v=Q4 u':=zA jd this;rw[W];exact zu.mp u'.2};{obtain⟨h2,L⟩:=(kH.kT (z,q) (t,v)).mp (M.symm.trans e.symm);have N:Q4 (o (ZC z.1,ZM q)).2=v:=zA jd L;have O:(o (ZC z.1,ZM q)).1=t:=zA jc L;have j:ZP v.1=(o (ZC z.1,ZM q)).2:=by{rw[<-N];exact J5 _};exfalso;apply h;rw[<-O,j];exact⟨(ZC z.1,ZM q),⟨trivial,⟨q,trivial,rfl⟩⟩,rfl⟩}};let u:S2:=⟨v.1,zu.mpr h1⟩;have j:ZP v.1=u:=by{have:=ZW qM u;simpa only [qb] using this};rw[j] at i h;rcases i with⟨p,b,D⟩;have S:p.1=t:=zA jc D;have R:ZH p.2=u:=zA jd D;refine⟨p,b,?_,?_⟩;{rwa[S,R]};{rw[<-e,S];congr 1;exact jb rfl (by rw[R];rfl)}};{rintro⟨p,b,k,e⟩;refine⟨(p.1,Q4 (ZH p.2)),⟨?_,?_,?_⟩,e.symm⟩;{change (1/2:E)<‖(ZH p.2).1‖;rw[zu.mp (ZH p.2).2];norm_num};{rw[J5];exact⟨p,b,rfl⟩};{rw[J5];exact k}}
lemma y7 (a:Fin 4):X9 ∩ JL a=∅:=by
 ext w;simp only[mem_inter_iff,mem_empty_iff_false,iff_false];rintro⟨j,M⟩;apply j;rcases M with (⟨⟨t,v⟩,⟨D,hφ⟩,b⟩ | ⟨p,_,b⟩) | ⟨p,_,b⟩
 .
  have N:‖v.1‖=1:=by{rcases w.2 with⟨O,L,e,_⟩ | ⟨z,q,e,_⟩;{have c:v=Q4 L:=zA jd (kH.kU (b.trans e));rw[c];exact zu.mp L.2};{obtain⟨_,i⟩:=(kH.kT (z,q) (t,v)).mp (e.symm.trans b.symm);have c:Q4 (o (ZC z.1,ZM q)).2=v:=zA jd i;rw[<-c];exact zu.mp (o (ZC z.1,ZM q)).2.2}};let u:S2:=⟨v.1,zu.mpr N⟩;have k:ZP v.1=u:=by{have:=ZW qM u;simpa only [qb] using this};rw[k] at hφ;rcases hφ with⟨x,_,h⟩;refine xO ⟨(t,v),⟨(t,u),h ▸ Vn x,rfl⟩,b⟩
 {exact xP ⟨p,trivial,b⟩};{exact xP ⟨p,trivial,b⟩}
lemma KX {c:Jy}{w:J7}(L:w∈X9)(hc:w∈Xn c):c.2.1.1=0\/c.2.1.1=23\/c.2.2.1=0\/c.2.2.1=7:=by
 obtain⟨p,b,_,D⟩:=Qx.mp hc;have i:(p.1,ZH p.2)∉Wt:=by{intro hK;apply L;exact xO ⟨(p.1,Q4 (ZH p.2)),⟨(p.1,ZH p.2),hK,rfl⟩,D.symm⟩}
 have e:¬(p.2.1∈xJ (1-Zx) (23+Zx)/\p.2.2∈xJ (1-Zx) (7+Zx)):=fun h=>
  i ⟨trivial,p.2,h,rfl⟩
 have v:=b.2.1;have t:=b.2.2.1;have k:=b.2.2.2.1;have j:=b.2.2.2.2;have N:=c.2.1.2;have M:=c.2.2.2;by_contra h;push Not at h;rcases h with⟨h3,h0,h2,h1⟩;have S:(1:E)<=(c.2.1.1:E):=by{exact_mod_cast (show 1<=c.2.1.1 by omega)};have W:(c.2.1.1:E)+1<=23:=by{exact_mod_cast (show c.2.1.1+1<=23 by omega)};have O:(1:E)<=(c.2.2.1:E):=by{exact_mod_cast (show 1<=c.2.2.1 by omega)};have R:(c.2.2.1:E)+1<=7:=by{exact_mod_cast (show c.2.2.1+1<=7 by omega)};dsimp only[ZL] at v t k j;unfold Zx at v t k j e;exact e ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
lemma KC {a b:Fin 4}{q:Q6}(k:q∈KS a)(j:q∈KS b)(w:1/4<=max |q.1.1| |q.1.2|):a=b\/(a,b)∈([(0,1),(1,0),(1,2),(2,1),(2,3),(3,2),(3,0),(0,3)]:List (Fin 4×Fin 4)):=by
 rcases k with⟨i,h,_,_⟩;rcases j with⟨e,c,_,_⟩
 fin_cases a <;> fin_cases b <;>
  simp[ZX] at i h e c ⊢
 all_goals
  have v:|q.1.1|<1/16:=qC.mpr ⟨by linarith,by linarith⟩;have t:|q.1.2|<1/16:=qC.mpr ⟨by linarith,by linarith⟩;linarith[qV v t]
lemma XS {a:Fin 4}{w:J7}(hw:w∈JL a):(∃(z:D2) (q:Q2),q.1∈JM/\ZM q∈KS a/\w.1=wR (z,q))\/(∃(j:Circle) (q:Q6),q∈KS a/\1/4 < max |q.1.1| |q.1.2|/\w.1=KV ((o (j,q)).1,Q4 (o (j,q)).2)):=by
 rcases w.2 with⟨t,u,b,k⟩ | ⟨z,q,b,R⟩
 .
  rcases hw with (⟨⟨t',O⟩,⟨_,hφ⟩,i⟩ | ⟨⟨z,q⟩,⟨_,_,e⟩,i⟩) | ⟨⟨z,q⟩,⟨h6,e⟩,i⟩
  . have M:=kH.kU (i.trans b);have ht':t'=t:=zA jc M;have hv':O=Q4 u:=zA jd M;have L:ZP O.1=u:=by{rw[hv'];exact J5 u};rw[ht',L] at hφ;rcases hφ with⟨⟨j,q⟩,⟨_,e⟩,c⟩;dsimp only at c;by_cases v:q.1∈Vg
    . have W:q.1∈JM:=by
       rw[ZT];have h5:‖Zy q.1‖<=1/4:=(QN q.1).mp v
       have h2:¬(‖Zy q.1‖<1/4):=fun h=>
        k ⟨(j,q),⟨trivial,(Q9 q.1).mpr h⟩,c⟩
       linarith
      refine xO ⟨⟨j.1,by simp[jf,q8,jN]⟩,⟨q.1,v⟩,W,e,?_⟩;rw[b]
      have N:=kJ.vA (o:=o) (vO:=ZQ)
       ⟨j.1,by simp[jf,q8,jN]⟩ ⟨q.1,v⟩
       (jN j)
      have h3:ZC j.1=j:=j8 (Q8 (jN j));have h4:ZM ⟨q.1,v⟩=q:=j8 rfl;rw[h3,h4,c] at N;exact N.symm
    {refine xP ⟨j,q,e,?_,by rw[b,c]⟩;simp only[Vg,xC,not_and_or,qz] at v;rcases v with h | h;{exact zM h (qT _ _)};{exact zM h (qU _ _)}}
  {obtain⟨S,D⟩:=(kH.kT (z,q) (t,Q4 u)).mp (i.trans b);have W:q.1∈JM:=by{rw[ZT];have h5:‖Zy q.1‖<=1/4:=(QN q.1).mp q.2;have h2:¬(‖Zy q.1‖<1/4):=fun h=>by{apply k;exact⟨(ZC z.1,ZM q),⟨trivial,(Q9 q.1).mpr h⟩,QR D⟩};linarith};exact xO ⟨z,q,W,e,i.symm⟩};{obtain⟨S,_⟩:=(kH.kT (z,q) (t,Q4 u)).mp (i.trans b);change ‖z.1‖=1 at S;linarith}
 .
  refine xO ⟨z,q,R,?_,b⟩;rcases hw with (⟨⟨t',O⟩,⟨_,hφ⟩,i⟩ | ⟨p,⟨_,_,e⟩,i⟩) | ⟨p,⟨_,e⟩,i⟩;{obtain⟨S,D⟩:=(kH.kT (z,q) (t',O)).mp (b.symm.trans i.symm);have ht':(o (ZC z.1,ZM q)).1=t':=zA jc D;have hv':Q4 (o (ZC z.1,ZM q)).2=O:=zA jd D;have L:ZP O.1=(o (ZC z.1,ZM q)).2:=by{rw[<-hv'];exact J5 _};rw[<-ht',L] at hφ;rcases hφ with⟨⟨h8,q'⟩,⟨_,h7⟩,c⟩;have h0:ZM q=q':=(zA jd (ZQ c)).symm;rwa[h0]};{have hp:p=(z,q):=kH.kV (i.trans b);rwa[hp] at e};{have hp:p=(z,q):=kH.kV (i.trans b);rwa[hp] at e}
lemma KB {a b:Fin 4}{w:J7}(ha:w∈JL a)(hb:w∈JL b):a=b\/(a,b)∈([(0,1),(1,0),(1,2),(2,1),(2,3),(3,2),(3,0),(0,3)]:List (Fin 4×Fin 4)):=by
 rcases XS ha with⟨z1,i,W,k,O⟩ | ⟨R,i,k,D,O⟩
 . have t:1/4<=max |i.1.1| |i.1.2|:=by
    have h3:max |i.1.1| |i.1.2|=1/4:=W;linarith
   rcases XS hb with⟨S,j,_,c,M⟩ | ⟨N,j,c,h0,M⟩;{have v:=kH.kV (O.symm.trans M);have e:i=j:=zA jd v;rw[<-e] at c;exact KC k c t};{obtain⟨_,L⟩:=(kH.kT (z1,i) _).mp (O.symm.trans M);have h:o (ZC z1.1,ZM i)=o (N,j):=QR L;have e:ZM i=j:=zA jd (ZQ h);rw[<-e] at c;exact KC k c t}
 {rcases XS hb with⟨S,j,_,c,M⟩ | ⟨N,j,c,_,M⟩;{obtain⟨_,L⟩:=(kH.kT (S,j) _).mp (M.symm.trans O);have h:o (ZC S.1,ZM j)=o (R,i):=QR L;have e:ZM j=i:=zA jd (ZQ h);rw[e] at c;exact KC k c D.le};{have v:=kH.kU (O.symm.trans M);have h:o (R,i)=o (N,j):=QR v;have e:i=j:=zA jd (ZQ h);rw[<-e] at c;exact KC k c D.le}}
lemma KG {a:Fin 4}{w:J7}(hw:w∈JL a){c:Jy}(hc:w∈Xn c):∃(D:Circle) (q:Q6) (i:Fin 400),q∈KS a/\1/4 < max |q.1.1| |q.1.2|/\w.1=KV ((o (D,q)).1,Q4 (o (D,q)).2)/\ZL c∈QA (Zw i) a/\(∀a':Fin 4,w∈JL a'->ZL c∈QA (Zw i) a')/\(∀L:Jy,w∈Xn L->ZL L∈QA (Zw i) a):=by
 obtain⟨p,ha,v,R⟩:=Qx.mp hc;rcases XS hw with⟨z,q,_,_,he⟩ | ⟨D,q,W,h,O⟩;{exfalso;obtain⟨_,M⟩:=(kH.kT (z,q) _).mp (he.symm.trans R);apply v;exact⟨(ZC z.1,ZM q),⟨trivial,⟨q,trivial,rfl⟩⟩,QR M⟩}
 .
  obtain⟨t,hd⟩:=jT (ZG.symm D);set k:z5:=⌊t⌋;set i:Fin 400:=⟨(k % 400).toNat,by omega⟩
  have hs:-1/2<=(t-(k:E))-1/2/\(t-(k:E))-1/2<=1/2:=
   ⟨by linarith[xl t],by linarith[xm t]⟩
  have b:∀L:Jy,w∈Xn L->
   (((ZJ (Zw i) ((t-(k:E))-1/2) q.1.1 q.1.2).1:ZB),((ZJ (Zw i) ((t-(k:E))-1/2) q.1.1 q.1.2).2.1,(ZJ (Zw i) ((t-(k:E))-1/2) q.1.1 q.1.2).2.2))∈
   Xu (ZL L):=by
   intro L h0;obtain⟨p',h9,_,h2⟩:=Qx.mp h0;have j:=kH.kU (O.symm.trans h2);have h4:(o (D,q)).1=p'.1:=zA jc j;have h3:(o (D,q)).2=ZH p'.2:=wo (zA jd j);have e:Jf (ZG.symm D,q)=p':=by{apply jb h4;exact ZD.injective h3};rw[<-hd,Xi] at e;unfold Qr J2 at e;dsimp only at e
   have hf:(((64*((k/400:z5):E)+(ZJ (Zw i) ((t-(k:E))-1/2) q.1.1 q.1.2).1:E):ZB))=((ZJ (Zw i) ((t-(k:E))-1/2) q.1.1 q.1.2).1:ZB):=
    (JC.mpr ⟨k/400,by ring⟩).symm
   rw[hf] at e;rwa[e]
  refine⟨D,q,i,W,h,O,JZ (ZU i) a hs W h c.1.2 (b c hc),?_,?_⟩;{intro a' h7;have S:q∈KS a':=by{rcases XS h7 with⟨z',N,_,_,h5⟩ | ⟨hb,N,S,_,h6⟩;{exfalso;obtain⟨_,M⟩:=(kH.kT (z',N) _).mp (h5.symm.trans R);apply v;refine⟨(ZC z'.1,ZM N),⟨trivial,⟨N,trivial,rfl⟩⟩,?_⟩;exact QR M};{have j:=kH.kU (O.symm.trans h6);have h1:o (D,q)=o (hb,N):=QR j;have h8:q=N:=zA jd (ZQ h1);rwa[h8]}};exact JZ (ZU i) a' hs S h c.1.2 (b c hc)};{intro L h0;exact JZ (ZU i) a hs W h L.1.2 (b L h0)}
lemma JE {p:ZB×(E×E)}(c:(p.1,ZH p.2)∉Qj):¬∃(e:Jo) (q:Q6),q.1∈Qz/\Jf (e,q)=p:=by rintro⟨e,q,b,hφ⟩;apply c;have h:q.1∈Vg:=⟨b.1.le,b.2.le⟩;refine⟨(ZG e,q),⟨trivial,⟨⟨q.1,h⟩,trivial,j8 rfl⟩⟩,?_⟩;unfold o;rw[ZG.symm_apply_apply,hφ]
lemma KF (D:kL){t y z:T}(M:t<64)(w:1<=y){p:ZB×(E×E)}(j:(p.1,ZH p.2)∉Qj)(L:∃r:E,(r:ZB)=p.1/\(t:E)-Zx<r/\r<(t:E)+1+Zx)(v:|p.2.1-(y:E)|<Zx)(k:|p.2.2-(z:E)|<Zx):D.Zh t y z=false:=by
 cases h:D.Zh t y z;{rfl}
 . exfalso;obtain⟨b,e,c⟩:=D.Zr M h;obtain⟨i,rfl⟩:=(X3 b).mp e
   exact JE j
    (yb (by rw[jW] at c ⊢;exact c.imp id q6) w L v k)
lemma KE (D:kL){t y z:T}(L:t<64){p:ZB×(E×E)}(j:(p.1,ZH p.2)∉Qj)(w:∃r:E,(r:ZB)=p.1/\|r-(t:E)|<Zx)(v:(y:E)-Zx<p.2.1/\p.2.1<(y:E)+1+Zx)(k:|p.2.2-(z:E)|<Zx):D.Zi t y z=false:=by
 cases h:D.Zi t y z;{rfl}
 . exfalso;obtain⟨b,e,c⟩:=D.Zs L h;obtain⟨i,rfl⟩:=(X3 b).mp e
   exact JE j
    (yc L (by rw[jW] at c ⊢;exact c.imp id q6) w v k)
lemma KD (D:kL){t y z:T}(L:t<64){p:ZB×(E×E)}(j:(p.1,ZH p.2)∉Qj)(w:∃r:E,(r:ZB)=p.1/\|r-(t:E)|<Zx)(v:|p.2.1-(y:E)|<Zx)(k:(z:E)-Zx<p.2.2/\p.2.2<(z:E)+1+Zx):D.Zj t y z=false:=by
 cases h:D.Zj t y z;{rfl}
 . exfalso;obtain⟨b,e,c⟩:=D.Zt L h;obtain⟨i,rfl⟩:=(X3 b).mp e
   exact JE j
    (ya (by rw[jW] at c ⊢;exact c.imp id q6) w v k)
lemma VM (D:kL){i:Fin 400}{a:Fin 4}{c1 c2:Jy}{p:ZB×(E×E)}(ho:ZL c1∈QA (Zw i) a)(hn:ZL c2∈QA (Zw i) a)(N:p∈Xu (ZL c1))(h6:p∈Xu (ZL c2))(h3:(p.1,ZH p.2)∉Qj):(let (c,w,L):=ZL c1;let (e,M,R):=ZL c2
 let dt:=if c==e then 0 else if (c+1) % 64==e||(e+1) % 64==c then 1 else 2
 let dy:=if w==M then 0 else if w+1==M||M+1==w then 1 else 2
 let dz:=if L==R then 0 else if L+1==R||R+1==L then 1 else 2
 let l1:=dt+dy+dz
 (if l1<=1 then false else if l1>=3 then true else if dt==0 then D.Zh c (max w M) (max L R) else if dy==0 then D.Zi (if (c+1) % 64==e then e else c) w (max L R)
  else D.Zj (if (c+1) % 64==e then e else c) (max w M) L))=false:=by
 rcases c1 with⟨⟨c,hf⟩,⟨w,hB⟩,⟨L,hz⟩⟩;rcases c2 with⟨⟨e,hk⟩,⟨M,hA⟩,⟨R,hy⟩⟩;dsimp only[ZL,Xu,xC] at ho hn N h6 ⊢;have ha:=XL hf hk N.1 h6.1;have h8:=JN ⟨N.2.1,N.2.2.1⟩ ⟨h6.2.1,h6.2.2.1⟩;have h7:=JN ⟨N.2.2.2.1,N.2.2.2.2⟩ ⟨h6.2.2.2.1,h6.2.2.2.2⟩
 have hw:(if c==e then 0 else if (c+1) % 64==e||(e+1) % 64==c then 1 else 2)=
  if c=e then 0 else 1:=by
  rcases ha with h | ⟨h,_⟩ | ⟨h,_⟩;{simp[h]};{have O:c≠e:=by{omega};simp[O,h]};{have O:c≠e:=by{omega};simp[O,h]}
 have hv:(if w==M then 0 else if w+1==M||M+1==w then 1 else 2)=
  if w=M then 0 else 1:=by
  rcases h8 with h | ⟨h,_⟩ | ⟨h,_⟩;{simp[h]};{have O:w≠M:=by{omega};simp[O,h]};{have O:w≠M:=by{omega};simp[O,h]}
 have hu:(if L==R then 0 else if L+1==R||R+1==L then 1 else 2)=
  if L=R then 0 else 1:=by
  rcases h7 with h | ⟨h,_⟩ | ⟨h,_⟩;{simp[h]};{have O:L≠R:=by{omega};simp[O,h]};{have O:L≠R:=by{omega};simp[O,h]}
 rw[hw,hv,hu];by_cases t:c=e <;> by_cases k:w=M <;> by_cases j:L=R;{simp[t,k,j]};{simp[t,k,j]};{simp[t,k,j]}
 .
  subst t
  simp only[k,j,↓reduceIte,Nat.zero_add,
   show ¬(1+1<=1) by omega,show ¬(1+1>=3) by omega,q4]
  have hd:|p.2.1-((max w M:T):E)|<Zx/\1<=max w M:=by{rcases h8 with h | ⟨h,v⟩ | ⟨h,v⟩;{exact qN h k};{rw[zS (by omega)];exact⟨v,by omega⟩};{rw[zU (by omega)];exact⟨v,by omega⟩}};have hg:|p.2.2-((max L R:T):E)|<Zx:=by{rcases h7 with h | ⟨h,v⟩ | ⟨h,v⟩;{exact qN h j};{rw[zS (by omega)];exact v};{rw[zU (by omega)];exact v}};exact KF D hf hd.2 h3 N.1 hd.1 hg
 {simp[t,k,j]}
 .
  subst k
  simp only[t,j,↓reduceIte,Nat.add_zero,
   show ¬(1+1<=1) by omega,show ¬(1+1>=3) by omega,
   show ((1:T)==0)=false from rfl,jX,q4]
  have hh:∃r:E,(r:ZB)=p.1/\|r-((if (c+1) % 64==e then e else c:T):E)|<Zx/\
   (if (c+1) % 64==e then e else c)<64:=by
   rcases ha with h | ⟨h,r,S,b⟩ | ⟨h,r,S,b⟩;{exact qN h t};{simp only[h,q4,↓reduceIte];exact⟨r,S,b,hk⟩};{have hc:((c+1) % 64==e)=false:=q3 (by omega);simp only[hc,jX,↓reduceIte];exact⟨r,S,b,hf⟩}
  rcases hh with⟨r,S,b,h9⟩;have hg:|p.2.2-((max L R:T):E)|<Zx:=by{rcases h7 with h | ⟨h,v⟩ | ⟨h,v⟩;{exact qN h j};{rw[zS (by omega)];exact v};{rw[zU (by omega)];exact v}};exact KE D h9 h3 ⟨r,S,b⟩ ⟨N.2.1,N.2.2.1⟩ hg
 .
  subst j
  simp only[t,k,↓reduceIte,Nat.add_zero,
   show ¬(1+1<=1) by omega,show ¬(1+1>=3) by omega,
   show ((1:T)==0)=false from rfl,jX]
  have hh:∃r:E,(r:ZB)=p.1/\|r-((if (c+1) % 64==e then e else c:T):E)|<Zx/\
   (if (c+1) % 64==e then e else c)<64:=by
   rcases ha with h | ⟨h,r,S,b⟩ | ⟨h,r,S,b⟩;{exact qN h t};{simp only[h,q4,↓reduceIte];exact⟨r,S,b,hk⟩};{have hc:((c+1) % 64==e)=false:=q3 (by omega);simp only[hc,jX,↓reduceIte];exact⟨r,S,b,hf⟩}
  rcases hh with⟨r,S,b,h9⟩;have hd:|p.2.1-((max w M:T):E)|<Zx:=by{rcases h8 with h | ⟨h,v⟩ | ⟨h,v⟩;{exact qN h k};{rw[zS (by omega)];exact v};{rw[zU (by omega)];exact v}};exact KD D h9 h3 ⟨r,S,b⟩ hd ⟨N.2.2.2.1,N.2.2.2.2⟩
 .
  exfalso;have h5:=Kl (ZU i) a ho;have h4:=Kl (ZU i) a hn;dsimp only[ZL] at h5 h4;have ⟨_,_,_,_,_,_,_,_,_,_,hvy4,_,hvz4,_⟩:=ZS (ZU i)
  have ht:∃r:E,(r:ZB)=p.1/\|r-((Zw i).vt:E)|<Zx:=by
   have hi:∃r0:E,(r0:ZB)=p.1/\|r0-(((Zw i).vt % 64:T):E)|<Zx:=by
    have he:((Zw i).vt+63) % 64=(((Zw i).vt % 64)+63) % 64:=by{omega};have h0:=h5.1;rw[he] at h0;have W:=h4.1;rw[he] at W;set m:=(Zw i).vt % 64;have hm:m<64:=xg _ (by omega);change c=m\/c=(m+63) % 64 at h0;change e=m\/e=(m+63) % 64 at W;rcases ha with h | ⟨h,r0,hb,b⟩ | ⟨h,r0,hb,b⟩;{exact qN h t}
    . have hj:e=m:=by
       rcases h0 with h1 | h1 <;> rcases W with h2 | h2 <;> omega
      exact⟨r0,hb,hj ▸ b⟩
    . have hl:c=m:=by
       rcases h0 with h1 | h1 <;> rcases W with h2 | h2 <;> omega
      exact⟨r0,hb,hl ▸ b⟩
   rcases hi with⟨r0,hb,b⟩;set r:=r0+64*(((Zw i).vt/64:T):E);refine⟨r,(X1 r0 ((Zw i).vt/64)).trans hb,?_⟩
   have hx:((Zw i).vt:E)=(((Zw i).vt % 64:T):E) +
    64*(((Zw i).vt/64:T):E):=by
    have:=xj (Zw i).vt 64
    have:((Zw i).vt:E)=((64*((Zw i).vt/64)+(Zw i).vt % 64:T):E):=by{exact_mod_cast this.symm}
    push_cast at this;linarith
   have:r-((Zw i).vt:E)=r0-(((Zw i).vt % 64:T):E):=by dsimp only[r];linarith
   rwa[this]
  have hs:|p.2.1-((Zw i).vy:E)|<Zx:=by
   rcases h8 with h | ⟨h,v⟩ | ⟨h,v⟩;{exact qN h k}
   . have:M=(Zw i).vy:=by rcases h5.2.1 with h1 | h1 <;> rcases h4.2.1 with h2 | h2 <;> omega
     rwa[<-this]
   . have:w=(Zw i).vy:=by rcases h5.2.1 with h1 | h1 <;> rcases h4.2.1 with h2 | h2 <;> omega
     rwa[<-this]
  have hq:|p.2.2-((Zw i).vz:E)|<Zx:=by
   rcases h7 with h | ⟨h,v⟩ | ⟨h,v⟩;{exact qN h j}
   . have:R=(Zw i).vz:=by rcases h5.2.2 with h1 | h1 <;> rcases h4.2.2 with h2 | h2 <;> omega
     rwa[<-this]
   . have:L=(Zw i).vz:=by rcases h5.2.2 with h1 | h1 <;> rcases h4.2.2 with h2 | h2 <;> omega
     rwa[<-this]
  rcases ht with⟨r,S,hp⟩;exact JE h3 (JD i S hp hs hq)
lemma Wo (D:kL){c1 c2 c3:Jy}{p:ZB×(E×E)}(N:p∈Xu (ZL c1))(hi:p∈Xu (ZL c2))(hh:p∈Xu (ZL c3))(hm:(p.1,ZH p.2)∉Qj):D.gCC (ZL c1) (ZL c2)*D.gCC (ZL c2) (ZL c3)=D.gCC (ZL c1) (ZL c3):=by
 rcases c1 with⟨⟨t1,hK⟩,⟨y1,la⟩,⟨z1,l6⟩⟩;rcases c2 with⟨⟨t2,hJ⟩,⟨y2,l9⟩,⟨z2,l5⟩⟩;rcases c3 with⟨⟨t3,hI⟩,⟨y3,l8⟩,⟨z3,l4⟩⟩;dsimp only[ZL] at N hi hh ⊢;obtain⟨k,l2,hc,hb,ha,lg,hs,lf,ld,hH,hG⟩:=g9 hK hJ hI N.1 hi.1 hh.1;obtain⟨e,l1,h3,h9,h8,hd,hB,hA,hF,hE⟩:=wp ⟨N.2.1,N.2.2.1⟩ ⟨hi.2.1,hi.2.2.1⟩ ⟨hh.2.1,hh.2.2.1⟩;obtain⟨j,l0,h7,h6,h5,hf,hy,hx,hD,hC⟩:=wp ⟨N.2.2.2.1,N.2.2.2.2⟩ ⟨hi.2.2.2.1,hi.2.2.2.2⟩ ⟨hh.2.2.2.1,hh.2.2.2.2⟩;let vt:Bool:=hc||hb||ha;let vy:Bool:=h3||h9||h8;let vz:Bool:=h7||h6||h5
 have L:vt=false->hc=false/\hb=false/\ha=false/\
  ∃r:E,(r:ZB)=p.1/\(k:E)-Zx<r/\r<(k:E)+1+Zx:=fun h=>by
  have h':hc=false/\hb=false/\ha=false:=by{dsimp only[vt] at h;simp only[Bool.or_eq_false_iff] at h;exact⟨h.1.1,h.1.2,h.2⟩};refine⟨h'.1,h'.2.1,h'.2.2,?_⟩;rw[h'.1] at hs;simp only[jX,↓reduceIte] at hs;rw[<-hs];exact N.1
 have hl:vt=true->∃r:E,(r:ZB)=p.1/\|r-(((k+1) % 64:T):E)|<Zx:=fun h=>by{apply hG;cases h0:l2;{obtain⟨e1,e2,e3,_⟩:=hH h0;simp[vt,e1,e2,e3] at h};{rfl}}
 have w:vy=false->h3=false/\h9=false/\h8=false/\
  (e:E)-Zx<p.2.1/\p.2.1<(e:E)+1+Zx:=fun h=>by
  have h':h3=false/\h9=false/\h8=false:=by{dsimp only[vy] at h;simp only[Bool.or_eq_false_iff] at h;exact⟨h.1.1,h.1.2,h.2⟩};refine⟨h'.1,h'.2.1,h'.2.2,?_⟩;rw[h'.1] at hd;simp only[jX,↓reduceIte] at hd;rw[<-hd];exact⟨N.2.1,N.2.2.1⟩
 have h4:vy=true->|p.2.1-((e+1:T):E)|<Zx/\e+1<=23:=fun h=>by{have h1:|p.2.1-((e+1:T):E)|<Zx:=by{apply hE;cases h0:l1;{obtain⟨e1,e2,e3,_⟩:=hF h0;simp[vy,e1,e2,e3] at h};{rfl}};have h2:e+1<=23:=by{dsimp only[vy] at h;simp only[jW] at h;rcases h with (h | h) | h;{rw[h] at hd;simp only[↓reduceIte] at hd;omega};{rw[h] at hB;simp only[↓reduceIte] at hB;omega};{rw[h] at hA;simp only[↓reduceIte] at hA;omega}};exact⟨h1,h2⟩}
 have v:vz=false->h7=false/\h6=false/\h5=false/\
  (j:E)-Zx<p.2.2/\p.2.2<(j:E)+1+Zx:=fun h=>by
  have h':h7=false/\h6=false/\h5=false:=by{dsimp only[vz] at h;simp only[Bool.or_eq_false_iff] at h;exact⟨h.1.1,h.1.2,h.2⟩};refine⟨h'.1,h'.2.1,h'.2.2,?_⟩;rw[h'.1] at hf;simp only[jX,↓reduceIte] at hf;rw[<-hf];exact⟨N.2.2.2.1,N.2.2.2.2⟩
 have hk:vz=true->|p.2.2-((j+1:T):E)|<Zx/\j+1<=7:=fun h=>by{have h1:|p.2.2-((j+1:T):E)|<Zx:=by{apply hC;cases h0:l0;{obtain⟨e1,e2,e3,_⟩:=hD h0;simp[vz,e1,e2,e3] at h};{rfl}};have h2:j+1<=7:=by{dsimp only[vz] at h;simp only[jW] at h;rcases h with (h | h) | h;{rw[h] at hf;simp only[↓reduceIte] at hf;omega};{rw[h] at hy;simp only[↓reduceIte] at hy;omega};{rw[h] at hx;simp only[↓reduceIte] at hx;omega}};exact⟨h1,h2⟩};have hp:e<=23:=by{cases h3 <;> simp only[↓reduceIte,jX] at hd <;> omega};let i:=(k+1) % 64;have R:i<64:=xg _ (by omega);have hg:(i+63) % 64=k:=by dsimp only[i];omega
 let et:Bool->Bool->xu (Fin 5):=fun hU bz=>
  if vt then D.Ft k (if vy&&hU then e+1 else e) (if vz&&bz then j+1 else j) else 1
 let ey:Bool->Bool->xu (Fin 5):=fun bt bz=>
  if vy then D.Fy (if vt&&bt then i else k) e (if vz&&bz then j+1 else j) else 1
 let ez:Bool->Bool->xu (Fin 5):=fun bt hU=>
  if vz then D.Fz (if vt&&bt then i else k) (if vy&&hU then e+1 else e) j else 1
 have S:∀(ua ub:Bool×Bool×Bool),(vt=false->ua.1=false/\ub.1=false)->(vy=false->ua.2.1=false/\ub.2.1=false)->(vz=false->ua.2.2=false/\ub.2.2=false)->D.gCC (if ua.1 then i else k,if ua.2.1 then e+1 else e,if ua.2.2 then j+1 else j) (if ub.1 then i else k,if ub.2.1 then e+1 else e,if ub.2.2 then j+1 else j)=
  W4 et ey ez ua ub:=by
  rintro⟨a1,a2,a3⟩ ⟨M,W,b3⟩ hN hM hL;have lm:(vt&&a1)=a1:=by{cases h:vt;exact (hN h).1.symm;simp};have lj:(vt&&M)=M:=by{cases h:vt;exact (hN h).2.symm;simp};have ll:(vy&&a2)=a2:=by{cases h:vy;exact (hM h).1.symm;simp};have li:(vy&&W)=W:=by{cases h:vy;exact (hM h).2.symm;simp};have lk:(vz&&a3)=a3:=by{cases h:vz;exact (hL h).1.symm;simp};have lh:(vz&&b3)=b3:=by{cases h:vz;exact (hL h).2.symm;simp};rw[D.Zk];unfold W4;dsimp only[et,ey,ez];simp only[lm,lj,ll,li,lk,lh]
  have hQ :
   (if (if a1 then i else k)==(if M then i else k) then ((1:xu (Fin 5)),if a1 then i else k) else if ((if a1 then i else k)+1) % 64==(if M then i else k) then (D.Ft (if a1 then i else k) (if a2 then e+1 else e) (if a3 then j+1 else j),if M then i else k) else if ((if M then i else k)+1) % 64==(if a1 then i else k) then ((D.Ft (if M then i else k) (if a2 then e+1 else e) (if a3 then j+1 else j))⁻¹,if M then i else k) else (1,if a1 then i else k))=
   (if a1=M then 1 else if a1=false then (if vt=true then D.Ft k (if a2 then e+1 else e) (if a3 then j+1 else j) else 1) else (if vt=true then D.Ft k (if a2 then e+1 else e) (if a3 then j+1 else j) else 1)⁻¹,
    if M then i else k):=by
   cases hvt:vt;{obtain⟨rfl,rfl⟩:=hN hvt;simp};{cases a1 <;> cases M;{simp};{have O:(k==i)=false:=q3 (by dsimp only[i];omega);simp[O,i]};{have O:(i==k)=false:=q3 (by dsimp only[i];omega);have he:((i+1) % 64==k)=false:=q3 (by dsimp only[i];omega);have hZ:((k+1) % 64==i)=true:=zZ.mpr rfl;simp[O,he,hZ]};{simp}}
  rw[hQ];dsimp only
  have hP :
   (if (if a2 then e+1 else e)==(if W then e+1 else e) then ((1:xu (Fin 5)),if a2 then e+1 else e) else if (if a2 then e+1 else e)+1==(if W then e+1 else e) then (D.Fy (if M then i else k) (if a2 then e+1 else e) (if a3 then j+1 else j),if W then e+1 else e) else if (if W then e+1 else e)+1==(if a2 then e+1 else e) then ((D.Fy (if M then i else k) (if W then e+1 else e) (if a3 then j+1 else j))⁻¹,if W then e+1 else e) else (1,if a2 then e+1 else e))=
   (if a2=W then 1 else if a2=false then (if vy=true then D.Fy (if M then i else k) e (if a3 then j+1 else j) else 1) else (if vy=true then D.Fy (if M then i else k) e (if a3 then j+1 else j) else 1)⁻¹,
    if W then e+1 else e):=by
   cases hvy:vy;{obtain⟨rfl,rfl⟩:=hM hvy;simp};{cases a2 <;> cases W;{simp};{have O:(e==e+1)=false:=q3 (by omega);simp[O]};{have O:(e+1==e)=false:=q3 (by omega);have he:(e+1+1==e)=false:=q3 (by omega);simp[O,he]};{simp}}
  rw[hP];dsimp only
  have hO :
   (if (if a3 then j+1 else j)==(if b3 then j+1 else j) then (1:xu (Fin 5)) else if (if a3 then j+1 else j)+1==(if b3 then j+1 else j) then D.Fz (if M then i else k) (if W then e+1 else e) (if a3 then j+1 else j) else if (if b3 then j+1 else j)+1==(if a3 then j+1 else j) then (D.Fz (if M then i else k) (if W then e+1 else e) (if b3 then j+1 else j))⁻¹ else 1)=
   (if a3=b3 then 1 else if a3=false then (if vz=true then D.Fz (if M then i else k) (if W then e+1 else e) j else 1)
    else (if vz=true then D.Fz (if M then i else k) (if W then e+1 else e) j else 1)⁻¹):=by
   cases hvz:vz;{obtain⟨rfl,rfl⟩:=hL hvz;simp};{cases a3 <;> cases b3;{simp};{have O:(j==j+1)=false:=q3 (by omega);simp[O]};{have O:(j+1==j)=false:=q3 (by omega);have he:(j+1+1==j)=false:=q3 (by omega);simp[O,he]};{simp}}
  rw[hO]
 have hw:∀a:Bool,ey a false*ez a true=ez a false*ey a true:=fun a=>by
  dsimp only[ey,ez];cases hvy:vy <;> cases hvz:vz;{simp};{simp};{simp}
  . simp only[↓reduceIte,jY,jZ,x4,jX];obtain⟨ho,hj⟩:=h4 hvy;obtain⟨hn,_⟩:=hk hvz;have hX:(if vt&&a then i else k)<64:=by cases vt <;> cases a <;> assumption
    have lb:∃r:E,(r:ZB)=p.1/\((if vt&&a then i else k:T):E)-Zx<r/\
     r<((if vt&&a then i else k:T):E)+1+Zx:=by
     cases hvt:vt;{obtain⟨_,_,_,r,hr,h1,h2⟩:=L hvt;simpa using ⟨r,hr,h1,h2⟩};{obtain⟨r,hr,t⟩:=hl hvt;cases a;{simp only[jZ,jX,↓reduceIte];by_cases hY:k=63;{refine⟨r+64,(JC.mpr ⟨1,by ring⟩).symm.trans hr,?_,?_⟩;{rw[hY] at t ⊢;norm_num at t ⊢;have:=qC.mp t;unfold Zx at this ⊢;linarith};{rw[hY] at t ⊢;norm_num at t ⊢;have:=qC.mp t;unfold Zx at this ⊢;linarith}};{refine⟨r,hr,?_,?_⟩;{have ht:(i:E)=(k:E)+1:=by{exact_mod_cast (show i=k+1 by dsimp only[i];omega)};have:=qC.mp t;unfold Zx at this ⊢;linarith};{have ht:(i:E)=(k:E)+1:=by{exact_mod_cast (show i=k+1 by dsimp only[i];omega)};have:=qC.mp t;unfold Zx at this ⊢;linarith}}};{simp only[x4,↓reduceIte];refine⟨r,hr,?_,?_⟩;{have:=qC.mp t;unfold Zx at this ⊢;linarith};{have:=qC.mp t;unfold Zx at this ⊢;linarith}}}
    have hq:=KF D hX (by omega) hm lb ho hn;have lc:=D.Zo hX (y:=e+1) (z:=j+1) (by omega) hj (by omega) hq;simpa only [xh] using lc
 have hv:∀b:Bool,et b false*ez true b=ez false b*et b true:=fun b=>by
  dsimp only[et,ez];cases hvt:vt <;> cases hvz:vz;{simp};{simp};{simp}
  . simp only[↓reduceIte,jY,jZ,x4,jX];obtain⟨r,hr,t⟩:=hl hvt;obtain⟨hn,_⟩:=hk hvz;have hz:(if vy&&b then e+1 else e)<=23:=by{cases hvy:vy;{simp[hp]};{cases b;{simp[hp]};{simp[(h4 hvy).2]}}}
    have ho:((if vy&&b then e+1 else e:T):E)-Zx<p.2.1/\
     p.2.1<((if vy&&b then e+1 else e:T):E)+1+Zx:=by
     cases hvy:vy;{obtain⟨_,_,_,h1,h2⟩:=w hvy;simpa using ⟨h1,h2⟩};{obtain⟨hW,_⟩:=h4 hvy;have hy':=qC.mp hW;cases b;{simp only[jZ,jX,↓reduceIte];push_cast at hy';unfold Zx at hy' ⊢;exact⟨by linarith,by linarith⟩};{simp only[x4,↓reduceIte];unfold Zx at hy' ⊢;exact⟨by linarith,by linarith⟩}}
    have hq:=KE D R hm ⟨r,hr,t⟩ ho hn;have l7:=D.Zp R hz (z:=j+1) (by omega) hq;simpa only [hg,xh] using l7
 have hu:∀c:Bool,et false c*ey true c=ey false c*et true c:=fun c=>by
  dsimp only[et,ey];cases hvt:vt <;> cases hvy:vy;{simp};{simp};{simp}
  . simp only[↓reduceIte,jY,jZ,x4,jX];obtain⟨r,hr,t⟩:=hl hvt;obtain⟨ho,hj⟩:=h4 hvy
    have hn:((if vz&&c then j+1 else j:T):E)-Zx<p.2.2/\
     p.2.2<((if vz&&c then j+1 else j:T):E)+1+Zx:=by
     cases hvz:vz;{obtain⟨_,_,_,h1,h2⟩:=v hvz;simpa using ⟨h1,h2⟩};{obtain⟨hV,_⟩:=hk hvz;have hz':=qC.mp hV;cases c;{simp only[jZ,jX,↓reduceIte];push_cast at hz';unfold Zx at hz' ⊢;exact⟨by linarith,by linarith⟩};{simp only[x4,↓reduceIte];unfold Zx at hz' ⊢;exact⟨by linarith,by linarith⟩}}
    have hq:=KD D R hm ⟨r,hr,t⟩ ho hn;have l3:=D.Zn R (y:=e+1) (z:=if vz&&c then j+1 else j) (by omega) hj hq;simpa only [hg,xh] using l3
 have hT:(t1,y1,z1)=(if hc then i else k,if h3 then e+1 else e,if h7 then j+1 else j):=jb hs (jb hd hf);have hS:(t2,y2,z2)=(if hb then i else k,if h9 then e+1 else e,if h6 then j+1 else j):=jb lf (jb hB hy);have hR:(t3,y3,z3)=(if ha then i else k,if h8 then e+1 else e,if h5 then j+1 else j):=jb ld (jb hA hx);rw[hT,hS,hR];rw[S (hc,h3,h7) (hb,h9,h6) (fun h=>⟨(L h).1,(L h).2.1⟩) (fun h=>⟨(w h).1,(w h).2.1⟩) (fun h=>⟨(v h).1,(v h).2.1⟩),S (hb,h9,h6) (ha,h8,h5) (fun h=>⟨(L h).2.1,(L h).2.2.1⟩) (fun h=>⟨(w h).2.1,(w h).2.2.1⟩) (fun h=>⟨(v h).2.1,(v h).2.2.1⟩),S (hc,h3,h7) (ha,h8,h5) (fun h=>⟨(L h).1,(L h).2.2.1⟩) (fun h=>⟨(w h).1,(w h).2.2.1⟩) (fun h=>⟨(v h).1,(v h).2.2.1⟩)];exact Wm et ey ez hw hv hu (hc,h3,h7) (hb,h9,h6) (ha,h8,h5)
def yP:Vs->Set J7
 | none=>X9
 | some (.inl a)=>JL a
 | some (.inr c)=>Xn c
def W1 (D:kL):Vs->Vs->xu (Fin 5)
 | none,_=>1
 | _,none=>1
 | some (.inl a),some (.inl b)=>D.gWW a b
 | some (.inl a),some (.inr c)=>D.gWC a (ZL c)
 | some (.inr c),some (.inl a)=>(D.gWC a (ZL c))⁻¹
 | some (.inr c1),some (.inr c2)=>D.gCC (ZL c1) (ZL c2)
lemma wv (D:kL)(c:T×T×T):D.gCC c c=1:=by rw[D.Zk];simp
lemma gB (w:J7):∃i:Vs,w∈yP i:=by
 by_cases h3:w∈X9;{exact⟨none,h3⟩}
 .
  have hK:w.1∈Yf:=by{simpa[X9] using h3};rcases hK with⟨_,⟨⟨t,u⟩,⟨_,⟨⟨y,z⟩,⟨h,e⟩,rfl⟩⟩,rfl⟩,k⟩ | ⟨⟨z,q⟩,_,k⟩
  .
   by_cases h6:(t,ZH (y,z))∈Qj
   . rcases h6 with⟨⟨θ,q⟩,⟨_,⟨j,_,S⟩⟩,h9⟩;dsimp only at S
     let a:Fin 4:=
      if 0<=j.1.1 then (if 0<=j.1.2 then 0 else 3) else (if 0<=j.1.2 then 1 else 2)
     have R:q∈KS a:=by
      rw[<-S];have hd:=zH.mp j.2.1;have hc:=zH.mp j.2.2;refine⟨?_,?_,zL j.2.1 (by norm_num),zL j.2.2 (by norm_num)⟩
      . by_cases O:0<=j.1.1 <;> by_cases N:0<=j.1.2 <;>
         (dsimp only[a,ZM];simp only[O,N,↓reduceIte];dsimp only[ZX];simp only[↓reduceIte,jX];linarith)
      . by_cases O:0<=j.1.1 <;> by_cases N:0<=j.1.2 <;>
         (dsimp only[a,ZM];simp only[O,N,↓reduceIte];dsimp only[ZX];simp only[↓reduceIte,jX];linarith)
     refine⟨some (.inl a),xO (xO ⟨(t,Q4 (ZH (y,z))),⟨?_,?_⟩,k⟩)⟩;{change (1/2:E)<‖(ZH (y,z)).1‖;rw[zu.mp (ZH (y,z)).2];norm_num};{rw[J5];exact⟨(θ,q),⟨trivial,R⟩,h9⟩}
   .
    obtain⟨r0,hb⟩:=jT t;set r:=r0-64*(⌊r0/64⌋:E);have ha:(r:ZB)=t:=by{rw[<-hb];exact (JC.mpr ⟨-⌊r0/64⌋,by dsimp only[r];push_cast;ring⟩).symm};have v:0<=r/\r<64:=by{have O:=xl (r0/64);have N:=xm (r0/64);dsimp only[r];constructor <;> linarith};set ct:T:=min 63 ⌊r⌋.toNat;set cy:T:=min 23 ⌊y⌋.toNat;set W:T:=min 7 ⌊z⌋.toNat;let c:Jy:=(⟨ct,by omega⟩,⟨cy,by omega⟩,⟨W,by omega⟩);refine⟨some (.inr c),Qx.mpr ⟨(t,(y,z)),?_,h6,k.symm⟩⟩;have hj:=xl r;have hi:=xm r;have hh:=xl y;have hg:=xm y;have hf:=xl z;have he:=xm z;have b:ct=⌊r⌋.toNat/\0<=⌊r⌋:=by{have h0:0<=⌊r⌋:=xp.mpr v.1;have hk:⌊r⌋<64:=Int.floor_lt.mpr (by push_cast;exact v.2);exact⟨zR (by omega),h0⟩}
    have M:(cy:E)-Zx<y/\y<(cy:E)+1+Zx:=by
     have h0:0<=⌊y⌋:=xp.mpr (by unfold Zx at h;linarith[h.1]);by_cases hm:⌊y⌋<=23;{have h5:cy=⌊y⌋.toNat:=zR (by omega);have D:(cy:E)=(⌊y⌋:E):=by{rw[h5];exact_mod_cast xV h0};unfold Zx;constructor <;> linarith}
     . have h5:cy=23:=zT (by omega)
       have hl:(24:E)<=y:=by
        have:(24:z5)<=⌊y⌋:=by omega
        have:(24:E)<=(⌊y⌋:E):=by exact_mod_cast this
        linarith
       rw[h5];push_cast;unfold Zx at h ⊢;constructor <;> linarith[h.2]
    have L:(W:E)-Zx<z/\z<(W:E)+1+Zx:=by
     have h0:0<=⌊z⌋:=xp.mpr (by unfold Zx at e;linarith[e.1]);by_cases h7:⌊z⌋<=7;{have h4:W=⌊z⌋.toNat:=zR (by omega);have D:(W:E)=(⌊z⌋:E):=by{rw[h4];exact_mod_cast xV h0};unfold Zx;constructor <;> linarith}
     . have h4:W=7:=zT (by omega)
       have h8:(8:E)<=z:=by
        have:(8:z5)<=⌊z⌋:=by omega
        have:(8:E)<=(⌊z⌋:E):=by exact_mod_cast this
        linarith
       rw[h4];push_cast;unfold Zx at e ⊢;constructor <;> linarith[e.2]
    refine⟨⟨r,ha,?_,?_⟩,M.1,M.2,L.1,L.2⟩;{have D:(ct:E)=(⌊r⌋:E):=by{rw[b.1];exact_mod_cast xV b.2};change (ct:E)-Zx<r;unfold Zx;linarith};{have D:(ct:E)=(⌊r⌋:E):=by{rw[b.1];exact_mod_cast xV b.2};change r<(ct:E)+1+Zx;unfold Zx;linarith}
  .
   let a:Fin 4:=
    if 0<=q.1.1 then (if 0<=q.1.2 then 0 else 3) else (if 0<=q.1.2 then 1 else 2)
   have R:ZM q∈KS a:=by
    have hd:=zH.mp q.2.1;have hc:=zH.mp q.2.2;refine⟨?_,?_,zL q.2.1 (by norm_num),zL q.2.2 (by norm_num)⟩
    . by_cases O:0<=q.1.1 <;> by_cases N:0<=q.1.2 <;>
       (dsimp only[a,ZM];simp only[O,N,↓reduceIte];dsimp only[ZX];simp only[↓reduceIte,jX];linarith)
    . by_cases O:0<=q.1.1 <;> by_cases N:0<=q.1.2 <;>
       (dsimp only[a,ZM];simp only[O,N,↓reduceIte];dsimp only[ZX];simp only[↓reduceIte,jX];linarith)
   refine⟨some (.inl a),?_⟩;by_cases hz:‖z.1‖<1;{exact xP ⟨(z,q),⟨hz,R⟩,k⟩};{exact xO (xP ⟨(z,q),⟨by linarith,trivial,R⟩,k⟩)}
def QF (D:kL):kN (xu (Fin 5)) J7 where
 ι:=Vs
 U:=yP
 Zd:=fun i=>match i with
  | none=>gO
  | some (.inl a)=>gE a
  | some (.inr c)=>gG c
 cover:=gB
 g:=W1 D
 Ze:=fun i=>match i with
  | none=>rfl
  | some (.inl a)=>D.Zl a
  | some (.inr c)=>wv D (ZL c)
 cocycle:=fun i j k ⟨w,⟨hwi,hwj⟩,hwk⟩=>by
  have M:∀(t L:Jy),w∈X9->w∈Xn t->w∈Xn L->
   D.gCC (ZL t) (ZL L)=1:=fun t L h9 h5 W=>by
   obtain⟨p1,R,_,N⟩:=Qx.mp h5;obtain⟨p2,O,_,h2⟩:=Qx.mp W;have h4:p1=p2:=by{have v:=QR (kH.kU (N.symm.trans h2));exact jb (zA (jc:ZB×S2->ZB) v) (ZD.injective (zA (jd:ZB×S2->S2) v))};subst h4;have hi:=XL t.1.2 L.1.2 R.1 O.1;have hh:=JN ⟨R.2.1,R.2.2.1⟩ ⟨O.2.1,O.2.2.1⟩;have hg:=JN ⟨R.2.2.2.1,R.2.2.2.2⟩ ⟨O.2.2.2.1,O.2.2.2.2⟩
   exact D.Zq t.1.2 t.2.1.2 t.2.2.2 L.1.2 L.2.1.2 L.2.2.2 (KX h9 h5) (KX h9 W)
    (by rcases hi with h | ⟨h,_⟩ | ⟨h,_⟩ <;> tauto)
    (by rcases hh with h | ⟨h,_⟩ | ⟨h,_⟩ <;> tauto)
    (by rcases hg with h | ⟨h,_⟩ | ⟨h,_⟩ <;> tauto)
  have h0:∀(a b c:Fin 4),w∈JL a->w∈JL b->w∈JL c->
   D.gWW a b*D.gWW b c=D.gWW a c:=fun a b c ha hb hc=>by
   have hq:=KB ha hb;have ho:=KB hb hc;have hp:=KB ha hc
   have hf:a=b\/b=c\/a=c:=by
    revert hq ho hp
    fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
   rcases hf with rfl | rfl | rfl;{rw[D.Zl,one_mul]};{rw[D.Zl,mul_one]};{rw[D.Zm,D.Zl]}
  have h7:∀(a b:Fin 4) (c:Jy),w∈JL a->w∈JL b->w∈Xn c->
   D.gWW a b*D.gWC b (ZL c)=D.gWC a (ZL c):=fun a b c ha hb hc=>by
   rcases KB ha hb with rfl | hl;{rw[D.Zl,one_mul]};{obtain⟨_,_,i,_,_,_,hn,he,_⟩:=KG ha hc;exact D.wc_ww ((X3 _).mpr ⟨i,rfl⟩) hl hn (he b hb)}
  have h8:∀(a:Fin 4) (t L:Jy),w∈JL a->w∈Xn t->w∈Xn L->D.gWC a (ZL t)*D.gCC (ZL t) (ZL L)=D.gWC a (ZL L):=
   fun a t L ha h5 W=>by
   obtain⟨_,_,i,_,_,_,hd,_,h6⟩:=KG ha h5;obtain⟨p1,R,S,N⟩:=Qx.mp h5;obtain⟨p2,O,_,h2⟩:=Qx.mp W;have h4:p1=p2:=by{have v:=QR (kH.kU (N.symm.trans h2));exact jb (zA (jc:ZB×S2->ZB) v) (ZD.injective (zA (jd:ZB×S2->S2) v))};subst h4;exact D.wc_cc ((X3 _).mpr ⟨i,rfl⟩) a hd (h6 L W) (VM D hd (h6 L W) R O S)
  have e:∀a:Fin 4,w∈X9->w∈JL a->False:=fun a N h2=>by
   have:w∈X9 ∩ JL a:=⟨N,h2⟩
   rw[y7 a] at this;exact this
  rcases i with _ | (a | t) <;> rcases j with _ | (b | L) <;> rcases k with _ | (d | c3) <;>
   dsimp only[W1,yP] at hwi hwj hwk ⊢
  {simp};{exact qN hwk (fun h=>e d hwi h)};{simp};{exact qN hwj (fun h=>e b hwi h)};{exact qN hwj (fun h=>e b hwi h)};{exact qN hwj (fun h=>e b hwi h)};{simp};{exact qN hwk (fun h=>e d hwi h)};{rw[one_mul];exact M L c3 hwi hwj hwk};{exact qN hwj (fun h=>e a h hwi)};{exact qN hwj (fun h=>e a h hwi)};{exact qN hwj (fun h=>e a h hwi)};{exact qN hwk (fun h=>e a h hwi)};{exact h0 a b d hwi hwj hwk};{exact h7 a b c3 hwi hwj hwk};{exact qN hwk (fun h=>e a h hwi)}
  . have N:=h7 d a L hwk hwi hwj;have h2:=D.Zm a d
    calc D.gWC a (ZL L)*(D.gWC d (ZL L))⁻¹
     _ = D.gWC a (ZL L)*(D.gWW d a*D.gWC a (ZL L))⁻¹:=by rw[N]
     _ = (D.gWW d a)⁻¹:=by group
     _ = D.gWW a d:=(eq_inv_of_mul_eq_one_left h2).symm
  {exact h8 a L c3 hwi hwj hwk};{simp};{exact qN hwk (fun h=>e d hwj h)};{rw[one_mul];exact (M t c3 hwj hwi hwk).symm};{exact qN hwk (fun h=>e b h hwj)}
  . have N:=h7 b d t hwj hwk hwi
    calc (D.gWC b (ZL t))⁻¹*D.gWW b d
     _ = (D.gWW b d*D.gWC d (ZL t))⁻¹*D.gWW b d:=by rw[N]
     _ = (D.gWC d (ZL t))⁻¹:=by group
  . have N:=h8 b t c3 hwj hwi hwk
    calc (D.gWC b (ZL t))⁻¹*D.gWC b (ZL c3)
     _ = (D.gWC b (ZL t))⁻¹*(D.gWC b (ZL t)*D.gCC (ZL t) (ZL c3)):=by rw[N]
     _ = D.gCC (ZL t) (ZL c3):=by group
  {rw[mul_one];exact M t L hwk hwi hwj}
  . have N:=h8 d t L hwk hwi hwj
    calc D.gCC (ZL t) (ZL L)*(D.gWC d (ZL L))⁻¹
     _ = D.gCC (ZL t) (ZL L)*(D.gWC d (ZL t)*D.gCC (ZL t) (ZL L))⁻¹:=by rw[N]
     _ = (D.gWC d (ZL t))⁻¹:=by group
  {obtain⟨p1,R,S,N⟩:=Qx.mp hwi;obtain⟨p2,O,_,h2⟩:=Qx.mp hwj;obtain⟨p3,hm,_,h3⟩:=Qx.mp hwk;have hk:p1=p2:=by{have v:=QR (kH.kU (N.symm.trans h2));exact jb (zA (jc:ZB×S2->ZB) v) (ZD.injective (zA (jd:ZB×S2->S2) v))};have hj:p1=p3:=by{have v:=QR (kH.kU (N.symm.trans h3));exact jb (zA (jc:ZB×S2->ZB) v) (ZD.injective (zA (jd:ZB×S2->S2) v))};subst hk;subst hj;exact Wo D R O hm S}
abbrev Vr:Type:=jj (0:QZ) (3/2)×{r:E // 0<=r/\r<1/2}
def QD (p:Vr):Jr:=
 kH.inl (φ:=ZR o) (hφ:=ZA ZQ)
  ((((p.1.1.ofLp 0/4:E):ZB)),
   ⟨(1-p.2.1)•(ZH (-2+p.1.1.ofLp 1/2,-2+p.1.1.ofLp 2/2)).1,by
    rw[jf,q8,q9,
     jA (by linarith[p.2.2.2]),
     zu.mp (ZH _).2,mul_one]
    linarith[p.2.2.1]⟩)
lemma gl (x:jj (0:QZ) (3/2)):-2+x.1.ofLp 1/2 < -5/4:=by have c:‖x.1‖<3/2:=zw.mp x.2;have b:|x.1.ofLp 1|<=‖x.1‖:=by{simpa[jB] using jP x.1 (1:Fin 3)};linarith[(zH.mp b).2]
lemma Kf (x:jj (0:QZ) (3/2)):(((x.1.ofLp 0/4:E):ZB),ZH (-2+x.1.ofLp 1/2,-2+x.1.ofLp 2/2))∉Wt:=by rintro⟨_,i,⟨⟨c,_⟩,_⟩,e⟩;have b:=ZD.injective e;have h:i.1=-2+x.1.ofLp 1/2:=zA jc b;have j:=gl x;unfold Zx at c;linarith
lemma Ji (x:jj (0:QZ) (3/2)):(((x.1.ofLp 0/4:E):ZB),ZH (-2+x.1.ofLp 1/2,-2+x.1.ofLp 2/2))∉Qj:=by rintro⟨a,_,b⟩;exact Kf x (b ▸ Vn a)
def VC:Set Jr:=xz QD
lemma yV:zD VC:=by
 let h4:Set (ZB×(E×E)×E):=
  {q | ∃x:jj (0:QZ) (3/2),∃r:{r:E // 0<=r/\r<1/2},q=(((x.1.ofLp 0/4:E):ZB),(-2+x.1.ofLp 1/2,-2+x.1.ofLp 2/2),1-r.1)}
 let S:Set (ZB×D3):=
  {p | (1/2:E)<‖p.2.1‖/\∃x:jj (0:QZ) (3/2),p.1=((x.1.ofLp 0/4:E):ZB)/\ZP p.2.1=ZH (-2+x.1.ofLp 1/2,-2+x.1.ofLp 2/2)}
 have R:VC=
  kH.inl (φ:=ZR o) (hφ:=ZA ZQ) '' S:=by
  ext w;constructor;{rintro⟨⟨x,r⟩,rfl⟩;refine⟨_,⟨?_,x,rfl,?_⟩,rfl⟩;{change (1/2:E)<‖(1-r.1)•(ZH _).1‖;rw[q9,jA (by linarith[r.2.2]),zu.mp (ZH _).2,mul_one];linarith[r.2.2]};{exact ZW (by linarith[r.2.2]) (ZH _)}};{rintro⟨⟨t,v⟩,⟨h2,x,rfl,e⟩,rfl⟩;have h3:‖v.1‖<=1:=zv.mp v.2;refine⟨⟨x,⟨1-‖v.1‖,by linarith,by linarith⟩⟩,?_⟩;unfold QD;congr 1;refine jb rfl (j8 ?_);dsimp only;have M:v.1≠0:=qp.mp (by linarith);rw[<-e,QP M,smul_smul];have h1:1-(1-‖v.1‖)=‖v.1‖:=by{ring};rw[h1,qc (by linarith),qb]}
 rw[R]
 let h:jj (0:QZ) (3/2)->ZB×S2:=fun x=>
  (((x.1.ofLp 0/4:E):ZB),ZH (-2+x.1.ofLp 1/2,-2+x.1.ofLp 2/2))
 have k:zD (xz h):=by
  let f:QZ->ZB×S2:=fun x=>
   (((x.ofLp 0/4:E):ZB),ZH (-2+x.ofLp 1/2,-2+x.ofLp 2/2))
  have D:xz h=f '' jj (0:QZ) (3/2):=by{ext p;simp[h,f]};rw[D]
  let W:QZ≃ₜE×(E×E):=
   {toFun:=fun x=>(x.ofLp 0/4,(-2+x.ofLp 1/2,-2+x.ofLp 2/2)),invFun:=fun p=>jR 2 ![4*p.1,2*(p.2.1+2),2*(p.2.2+2)]
    left_inv:=fun x=>by ext i;fin_cases i <;> simp <;> ring
    right_inv:=fun⟨a,b,c⟩=>
     jb (by simp) (jb (by simp) (by simp))
    continuous_toFun:=by{have hc:∀j:Fin 3,zh (fun x:QZ=>x.ofLp j):=fun j=>(jJ j).continuous;exact ((hc 0).div_const 4).prodMk ((Q.add ((hc 1).div_const 2)).prodMk (Q.add ((hc 2).div_const 2)))}
    continuous_invFun:=by
     refine (jK (Fin 3) E).symm.continuous.comp ?_;rw[zb];intro i;fin_cases i;{exact Q.mul z7};{exact Q.mul ((kG z6).add Q)}
     . exact Q.mul ((kF z6).add Q)}
  have O:f=(Prod.map ((↑):E->ZB) ZH) ∘ W:=rfl;rw[O,Set.image_comp];exact (k6.prodMap ZD.isOpenMap) _ (W.isOpenMap _ kx)
 have L:zD S:=by
  have N:zD {p:ZB×D3 | (1/2:E)<‖p.2.1‖}:=zB Q (z8.comp (kE z6))
  have h0:zi (fun p:ZB×D3=>(p.1,ZP p.2.1))
   {p:ZB×D3 | (1/2:E)<‖p.2.1‖}:=
   z7.continuousOn.prodMk
    (Qk (kE z6).continuousOn
     (fun p hp=>zO (by norm_num) hp))
  have heq':S={p:ZB×D3 | (1/2:E)<‖p.2.1‖} ∩
   (fun p:ZB×D3=>(p.1,ZP p.2.1)) ⁻¹' xz h:=by
   ext ⟨t,v⟩;simp only[S,h,xC,mem_inter_iff,xB,mem_range,je]
   tauto
  rw[heq'];exact h0.isOpen_inter_preimage N k
 refine kH.kY L ?_;rintro⟨⟨z,q⟩,_⟩ ⟨_,x,ht,e⟩;apply Ji x;dsimp only[ZR] at ht e;rw[J5] at e;exact⟨(ZC z.1,ZM q),⟨trivial,⟨q,trivial,rfl⟩⟩,jb ht e⟩
lemma y4:xr QD:=by
 rintro⟨c,j⟩ ⟨b,O⟩ h;have e:=kH.kU h;have ht:=zA jc e;have w:=zA j9 (zA jd e);dsimp only at ht w
 have M:1-j.1=1-O.1:=by
  have hn:=zA norm w
  rw[q9,q9,jA (by linarith[j.2.2]),
   jA (by linarith[O.2.2]),
   zu.mp (ZH _).2,
   zu.mp (ZH _).2,mul_one,mul_one] at hn
  exact hn
 have L:j=O:=j8 (by linarith)
 have D:ZH (-2+c.1.ofLp 1/2,-2+c.1.ofLp 2/2)=
  ZH (-2+b.1.ofLp 1/2,-2+b.1.ofLp 2/2):=by
  apply j8;have R:(1-j.1:E)≠0:=by{linarith[j.2.2]};rw[<-M] at w;exact smul_right_injective QZ R w
 have N:=ZD.injective D
 have v:|c.1.ofLp 0|<3/2:=
  (by simpa[jB] using jP c.1 (0:Fin 3):|c.1.ofLp 0|<=‖c.1‖).trans_lt (zw.mp c.2)
 have t:|b.1.ofLp 0|<3/2:=
  (by simpa[jB] using jP b.1 (0:Fin 3):|b.1.ofLp 0|<=‖b.1‖).trans_lt (zw.mp b.2)
 obtain⟨k,hk⟩:=JC.mp ht;have h4:k=0:=by{have h1:=qC.mp v;have h2:=qC.mp t;have h3:(-1:E)<(k:E):=by{linarith};have h5:(k:E)<1:=by{linarith};have h6:-1<k:=by{exact_mod_cast h3};have h7:k<1:=by{exact_mod_cast h5};omega};have h0:c.1.ofLp 0=b.1.ofLp 0:=by{rw[h4] at hk;push_cast at hk;linarith};have W:c.1.ofLp 1=b.1.ofLp 1:=by{have:=zA jc N;linarith};have S:c.1.ofLp 2=b.1.ofLp 2:=by{have:=zA jd N;linarith};exact jb (j8 (by ext i;fin_cases i;exact h0;exact W;exact S)) L
lemma Vb:zh QD:=by
 have b:∀j:Fin 3,zh (fun p:Vr=>p.1.1.ofLp j):=fun j=>(jJ j).continuous.comp (kE z7);refine kH.kW.comp (j5 ?_ ?_);{exact jS.comp ((b 0).div_const 4)}
 . refine j4 ?_ _
   exact (Q.sub (kE z6)).smul
    (kE (ZD.continuous.comp ((Q.add ((b 1).div_const 2)).prodMk (Q.add ((b 2).div_const 2)))))
def Y7:Vr≃ₜVC:=by
 let invFun:VC->Vr:=fun w=>
  (Classical.choose w.2)
 let f:Vr->VC:=fun p=>⟨QD p,⟨p,rfl⟩⟩;have h5:kt f:=⟨fun a b h=>y4 (zA j9 h),fun⟨_,p,rfl⟩=>⟨p,rfl⟩⟩
 have h1:zG f:=by
  intro W hW;rw[qJ];refine⟨QD '' W,?_,?_⟩
  .
   let e:Vr->ZB×D3:=fun p=>
    (((p.1.1.ofLp 0/4:E):ZB),
     ⟨(1-p.2.1)•(ZH (-2+p.1.1.ofLp 1/2,-2+p.1.1.ofLp 2/2)).1,by
      rw[jf,q8,q9,
       jA (by linarith[p.2.2.2]),
       zu.mp (ZH _).2,mul_one];linarith[p.2.2.1]⟩)
   have hd:QD '' W=
    kH.inl (φ:=ZR o) (hφ:=ZA ZQ) '' (e '' W):=by
    ext w;constructor;{rintro⟨p,hp,rfl⟩;exact⟨e p,⟨p,hp,rfl⟩,rfl⟩};{rintro⟨_,⟨p,hp,rfl⟩,rfl⟩;exact⟨p,hp,rfl⟩}
   rw[hd]
   have h8:∀c:Vh,ZR o c∉e '' W:=by
    rintro⟨⟨z,q⟩,_⟩ ⟨⟨x,r⟩,_,h4⟩;apply Ji x;have ht:=zA jc h4;have hv:=zA j9 (zA jd h4)
    have hf:ZP ((1-r.1)•(ZH (-2+x.1.ofLp 1/2,-2+x.1.ofLp 2/2)).1)=ZH (-2+x.1.ofLp 1/2,-2+x.1.ofLp 2/2):=
     ZW (by linarith[r.2.2]) _
    have h9:ZP (Q4 (o (ZC z.1,ZM q)).2).1=(o (ZC z.1,ZM q)).2:=J5 _;have hv':(1-r.1)•(ZH (-2+x.1.ofLp 1/2,-2+x.1.ofLp 2/2)).1=(Q4 (o (ZC z.1,ZM q)).2).1:=hv
    have h7:ZH (-2+x.1.ofLp 1/2,-2+x.1.ofLp 2/2)=
     (o (ZC z.1,ZM q)).2:=by
     rw[<-hf,hv',h9]
    exact⟨(ZC z.1,ZM q),⟨trivial,⟨q,trivial,rfl⟩⟩,jb ht.symm h7.symm⟩
   have k:zD (e '' W):=by
    let D:(ZB×S2)×{s:E // 1/2<s/\s<=1}->ZB×D3:=fun p=>
     (p.1.1,⟨p.2.1•p.1.2.1,by
      rw[jf,q8,q9,
       jA (by linarith[p.2.2.1]),
       zu.mp p.1.2.2,mul_one];exact p.2.2.2⟩)
    have L:zG D:=by
     let S:Set (ZB×D3):={p | (1/2:E)<‖p.2.1‖};have N:zD S:=zB Q (z8.comp (kE z6))
     let ha:((ZB×S2)×{s:E // 1/2<s/\s<=1})≃ₜS:=
      {toFun:=fun p=>⟨D p,by
        change (1/2:E)<‖p.2.1•p.1.2.1‖
        rw[q9,jA (by linarith[p.2.2.1]),zu.mp p.1.2.2,mul_one];exact p.2.2.1⟩
       invFun:=fun q=>((q.1.1,ZP q.1.2.1),⟨‖q.1.2.1‖,q.2,zv.mp q.1.2.2⟩)
       left_inv:=fun⟨⟨t,u⟩,⟨s,hs1,hs2⟩⟩=>by{apply jb;{exact jb rfl (ZW (by linarith) u)};{apply j8;change ‖s•u.1‖=s;rw[q9,jA (by linarith),zu.mp u.2,mul_one]}}
       right_inv:=fun⟨⟨t,v⟩,hv⟩=>by{apply j8;refine jb rfl (j8 ?_);have hv':(1/2:E)<‖v.1‖:=hv;have hg:v.1≠0:=qp.mp (by linarith);change ‖v.1‖•(ZP v.1).1=v.1;rw[QP hg,smul_smul,qc (by linarith),qb]}
       continuous_toFun:=by
        refine j4 ?_ _
        exact (kG z7).prodMk
         (((kE z6).smul (kE (kF z7))).subtype_mk _)
       continuous_invFun:=by
        have h6:zh (fun q:S=>ZP q.1.2.1):=
         (Qk (kE (kF J)).continuousOn
          (fun q _=>zO (by norm_num) q.2)).comp_continuous z9 (fun _=>trivial)
        exact ((kG J).prodMk h6).prodMk
         ((z8.comp (kE (kF J))).subtype_mk _)}
     have h2:D=j9 ∘ ha:=rfl;rw[h2];exact N.isOpenMap_subtype_val.comp ha.isOpenMap
    let h0:{r:E // 0<=r/\r<1/2}≃ₜ{s:E // 1/2<s/\s<=1}:=
     {toFun:=fun r=>⟨1-r.1,by linarith[r.2.2],by linarith[r.2.1]⟩
      invFun:=fun s=>⟨1-s.1,by linarith[s.2.2],by linarith[s.2.1]⟩
      left_inv:=fun r=>j8 (by ring)
      right_inv:=fun s=>j8 (by ring)
      continuous_toFun:=(Q.sub J).subtype_mk _
      continuous_invFun:=(Q.sub J).subtype_mk _}
    let R:jj (0:QZ) (3/2)->ZB×S2:=fun x=>
     (((x.1.ofLp 0/4:E):ZB),ZH (-2+x.1.ofLp 1/2,-2+x.1.ofLp 2/2))
    have M:zG R:=by
     let hb:QZ≃ₜE×(E×E):=
      {toFun:=fun x=>(x.ofLp 0/4,(-2+x.ofLp 1/2,-2+x.ofLp 2/2)),invFun:=fun p=>jR 2 ![4*p.1,2*(p.2.1+2),2*(p.2.2+2)]
       left_inv:=fun x=>by ext i;fin_cases i <;> simp <;> ring
       right_inv:=fun⟨a,b,c⟩=>
        jb (by simp) (jb (by simp) (by simp))
       continuous_toFun:=by{have hc:∀j:Fin 3,zh (fun x:QZ=>x.ofLp j):=fun j=>(jJ j).continuous;exact ((hc 0).div_const 4).prodMk ((Q.add ((hc 1).div_const 2)).prodMk (Q.add ((hc 2).div_const 2)))}
       continuous_invFun:=by
        refine (jK (Fin 3) E).symm.continuous.comp ?_;rw[zb];intro i;fin_cases i;{exact Q.mul z7};{exact Q.mul ((kG z6).add Q)}
        . exact Q.mul ((kF z6).add Q)}
     have he:R=(Prod.map ((↑):E->ZB) ZH) ∘ hb ∘ j9:=rfl;rw[he];exact ((k6.prodMap ZD.isOpenMap).comp hb.isOpenMap).comp kx.isOpenMap_subtype_val
    have hcomp:e=D ∘ Prod.map R h0:=rfl;rw[hcomp,Set.image_comp];exact L _ ((M.prodMap h0.isOpenMap) W hW)
   exact kH.kY k h8
  {ext ⟨w,hw⟩;simp only[xB,xA,f];constructor;{rintro⟨p,h3,O⟩;exact⟨p,h3,j8 O⟩};{rintro⟨p,h3,O⟩;exact⟨p,h3,zA j9 O⟩}}
 exact kH.v6 f (Vb.subtype_mk _) h5 h1
lemma yo (p:Vr):Qn o ZQ (QD p)↔p.2.1=0:=by
 constructor
 . intro L;rcases L with⟨t,u,c,_⟩ | ⟨z,q,c,_⟩;{have e:=kH.kU c;have i:=zA j9 (zA jd e);have j:=zA norm i;dsimp only at j;change ‖(1-p.2.1)•(ZH _).1‖=‖u.1‖ at j;rw[q9,jA (by linarith[p.2.2.2]),zu.mp (ZH _).2,mul_one,zu.mp u.2] at j;linarith}
   . exfalso;obtain⟨_,b⟩:=(kH.kT (z,q) _).mp c.symm;apply Ji p.1;have D:=zA jc b;have i:=zA j9 (zA jd b)
     have k:ZP ((1-p.2.1)•(ZH (-2+p.1.1.ofLp 1/2,-2+p.1.1.ofLp 2/2)).1)=ZH (-2+p.1.1.ofLp 1/2,-2+p.1.1.ofLp 2/2):=
      ZW (by linarith[p.2.2.2]) _
     have h:ZP (Q4 (o (ZC z.1,ZM q)).2).1=(o (ZC z.1,ZM q)).2:=J5 _;have hv':(Q4 (o (ZC z.1,ZM q)).2).1=(1-p.2.1)•(ZH (-2+p.1.1.ofLp 1/2,-2+p.1.1.ofLp 2/2)).1:=i
     exact⟨(ZC z.1,ZM q),⟨trivial,⟨q,trivial,rfl⟩⟩,
      jb D (by rw[<-h,hv',k])⟩
 {intro w;refine xO ⟨((p.1.1.ofLp 0/4:E):ZB),ZH (-2+p.1.1.ofLp 1/2,-2+p.1.1.ofLp 2/2),?_,?_⟩;{unfold QD;congr 1;exact jb rfl (j8 (by simp[w,Q4]))};{rintro⟨a,_,v⟩;exact Kf p.1 (v ▸ Vn a)}}
def vP:Set Jr:=
 (fun x:ji (0:QZ) 1=>
  QD (⟨x.1,zw.mpr (zL (zv.mp x.2) (by norm_num:(1:E)<3/2))⟩,
   ⟨0,zQ,by norm_num⟩)) '' xw
def yx:Set J7:=j9 ⁻¹' vP
lemma yW:zE yx:=by
 haveI:zs Jr:=yO
 have b:zF vP:=by{refine qI.image (Vb.comp ?_);exact (J.subtype_mk _).prodMk Q};exact b.isClosed.preimage J
lemma yF:yx⊆X9:=by
 intro w v L;rcases v with⟨x,_,h⟩
 set x':jj (0:QZ) (3/2):=
  ⟨x.1,zw.mpr (zL (zv.mp x.2) (by norm_num:(1:E)<3/2))⟩
 rcases L with⟨_,⟨⟨t,u⟩,e,rfl⟩,k⟩ | ⟨⟨z,q⟩,_,k⟩;{have c:=kH.kU (k.trans h.symm);have i:=zA jc c;have b:=zA j9 (zA jd c);dsimp only[QD,Q4] at i b;simp only[qe,qb] at b;have D:u=ZH (-2+x'.1.ofLp 1/2,-2+x'.1.ofLp 2/2):=j8 b;rw[i,D] at e;exact Kf x' e};{obtain⟨_,j⟩:=(kH.kT (z,q) _).mp (k.trans h.symm);have i:=zA jc j;have b:=zA j9 (zA jd j);dsimp only[QD,Q4] at i b;simp only[qe,qb] at b;apply Ji x';exact⟨(ZC z.1,ZM q),⟨trivial,⟨q,trivial,rfl⟩⟩,jb i (j8 b)⟩}
def JA (i:Fin 16):E×E:=
 match i.1 with
 | 0=>(12.5,7.5)
 | 1=>(12.5,7.0)
 | 2=>(12.5,6.0)
 | 3=>(12.5,5.0)
 | 4=>(12.5,4.5)
 | 5=>(12.0,4.5)
 | 6=>(11.5,4.5)
 | 7=>(11.5,4.0)
 | 8=>(11.5,3.5)
 | 9=>(12.0,3.5)
 | 10=>(12.5,3.5)
 | 11=>(12.5,4.0)
 | 12=>(12.5,5.0)
 | 13=>(12.5,6.0)
 | 14=>(12.5,7.0)
 | _=>(12.5,7.5)
def Kx:T->Jy
 | 0=>(0,12,7)
 | 1=>(0,12,6)
 | 2=>(0,12,5)
 | 3=>(0,12,4)
 | 4=>(0,12,4)
 | 5=>(0,11,4)
 | 6=>(0,11,4)
 | 7=>(0,11,3)
 | 8=>(0,11,3)
 | 9=>(0,12,3)
 | 10=>(0,12,3)
 | 11=>(0,12,4)
 | 12=>(0,12,5)
 | 13=>(0,12,6)
 | _=>(0,12,7)
def Vt:∀(n:T),(Fin (n+1)->E×E)->E->E×E
 | 0,v,_=>v 0
 | n+1,v,u=>
  if u<=(n:E) then Vt n (fun i=>v i.castSucc) u
  else
   let t:=u-(n:E)
   ((1-t)*(v ⟨n,by omega⟩).1+t*(v ⟨n+1,by omega⟩).1,
    (1-t)*(v ⟨n,by omega⟩).2+t*(v ⟨n+1,by omega⟩).2)
lemma VT:∀(n:T) (v:Fin (n+1)->E×E),Vt n v (n:E)=v ⟨n,by omega⟩
 | 0,v=>rfl
 | n+1,v=>by{unfold Vt;rw[zY (by push_cast;linarith)];have b:((n+1:T):E)-(n:E)=1:=by{push_cast;ring};simp only[b,qk,qj,one_mul,qg]}
lemma w4:∀(n:T) (v:Fin (n+1)->E×E),zh (Vt n v)
 | 0,_=>Q
 | n+1,v=>by
  change zh (fun u:E=>if u<=(n:E) then Vt n (fun i=>v i.castSucc) u else let t:=u-(n:E)
   ((1-t)*(v ⟨n,by omega⟩).1+t*(v ⟨n+1,by omega⟩).1,
    (1-t)*(v ⟨n,by omega⟩).2+t*(v ⟨n+1,by omega⟩).2))
  refine kh (w4 n _) ?_ z9 Q ?_
  . exact (((Q.sub (z9.sub Q)).mul Q).add ((z9.sub Q).mul Q)).prodMk
     (((Q.sub (z9.sub Q)).mul Q).add ((z9.sub Q).mul Q))
  {intro u b;rw[b,VT n (fun i=>v i.castSucc)];simp}
lemma y9:∀(n:T) (v:Fin (n+1)->E×E) (k:T) (j:k<n) {u:E},(k:E)<=u->u<=((k+1:T):E)->Vt n v u=((1-(u-(k:E)))*(v ⟨k,by omega⟩).1+(u-(k:E))*(v ⟨k+1,by omega⟩).1,
 (1-(u-(k:E)))*(v ⟨k,by omega⟩).2+(u-(k:E))*(v ⟨k+1,by omega⟩).2)
 | 0,_,_,j,_,_,_=>qN j (Nat.not_lt_zero _)
 | n+1,v,k,j,u,hlo,hhi=>by{unfold Vt;by_cases c:k<n;{have b:u<=(n:E):=hhi.trans (by exact_mod_cast c);rw[zX b];exact y9 n (fun i=>v i.castSucc) k c hlo hhi};{have h:k=n:=by{omega};subst h;by_cases b:u<=(k:E);{have e:u=(k:E):=zJ b hlo;rw[zX b,e,VT k (fun i=>v i.castSucc)];simp};{rw[zY b]}}}
def VW (s:I):E×E:=Vt 15 JA (15*(s:E))
lemma gK:zh VW:=(w4 15 JA).comp (Q.mul J)
lemma yN:VW 0=(12.5,7.5):=by have h:=y9 15 JA 0 (by omega) (u:=0) (by norm_num) (by norm_num);have b:JA ⟨0,by omega⟩=(12.5,7.5):=rfl;change Vt 15 JA (15*(0:E))=(12.5,7.5);rw[qi,h,b];norm_num
lemma Wp:VW 1=(12.5,7.5):=by have h:=VT 15 JA;have b:JA ⟨15,by omega⟩=(12.5,7.5):=rfl;change Vt 15 JA (15*(1:E))=(12.5,7.5);rw[mul_one,show (15:E)=((15:T):E) by norm_num,h,b]
lemma WJ {t w z0 v z1:E}{cy cz:T}(h0:0<=t)(W:t<=1)(hc:(cy:E)-1/32<w)(hd:w<(cy:E)+1+1/32)(h8:(cy:E)-1/32<v)(h9:v<(cy:E)+1+1/32)(h6:(cz:E)-1/32<z0)(h7:z0<(cz:E)+1+1/32)(h4:(cz:E)-1/32<z1)(h5:z1<(cz:E)+1+1/32)(R:w<=13/\v<=13)(S:10<w/\10<v)(he:(12.5<=w/\12.5<=v)\/(w<=11.5/\v<=11.5)\/(4.5<=z0/\4.5<=z1)\/(z0<=3.5/\z1<=3.5)):((((1/2:E):ZB),((1-t)*w+t*v,(1-t)*z0+t*z1))∈Xu (0,cy,cz))/\((1-t)*w+t*v)<=13/\(1/2<=|((1-t)*w+t*v)-12|\/1/2<=|((1-t)*z0+t*z1)-4|)/\10<((1-t)*w+t*v):=by
 have e:∀{a b c:E},c<a->c<b->c<(1-t)*a+t*b:=fun N O=>by{rcases eq_or_lt_of_le h0 with rfl | M;{simpa using N};{have k:=qA (qR.mpr W) (sub_pos.mpr N).le;have j:=mul_pos M (sub_pos.mpr O);linarith}};have D:∀{a b c:E},a<c->b<c->(1-t)*a+t*b<c:=fun N O=>by{rcases eq_or_lt_of_le h0 with rfl | M;{simpa using N};{have k:=qA (qR.mpr W) (sub_pos.mpr N).le;have j:=mul_pos M (sub_pos.mpr O);linarith}};have i:∀{a b c:E},a<=c->b<=c->(1-t)*a+t*b<=c:=fun N O=>by{have k:=qA (qR.mpr W) (qR.mpr N);have j:=qA h0 (qR.mpr O);linarith};have L:∀{a b c:E},c<=a->c<=b->c<=(1-t)*a+t*b:=fun N O=>by{have k:=qA (qR.mpr W) (qR.mpr N);have j:=qA h0 (qR.mpr O);linarith}
 have h3:∃r:E,(r:ZB)=((1/2:E):ZB)/\((0:T):E)-Zx<r/\r<((0:T):E)+1+Zx:=
  ⟨1/2,rfl,by unfold Zx;norm_num,by unfold Zx;norm_num⟩
 refine⟨⟨h3,e hc h8,D hd h9,e h6 h4,D h7 h5⟩,i R.1 R.2,?_,e S.1 S.2⟩;rcases he with⟨k,j⟩ | ⟨k,j⟩ | ⟨k,j⟩ | ⟨k,j⟩
 . left;have h:=L k j;rw[qE (by linarith)];linarith
 . left;have h:=i k j;rw[qH (by linarith)];linarith
 . right;have h:=L k j;rw[qE (by linarith)];linarith
 . right;have h:=i k j;rw[qH (by linarith)];linarith
lemma V1 (k:T)(v:k<15){s:I}(w:(k:E)/15<=(s:E))(b:(s:E)<=((k+1:T):E)/15):((((1/2:E):ZB),VW s)∈Xu (ZL (Kx k)))/\(VW s).1<=13/\(1/2<=|(VW s).1-12|\/1/2<=|(VW s).2-4|)/\10<(VW s).1:=by
 have c:=y9 15 JA k v (u:=15*(s:E))
  (by linarith) (by push_cast at b ⊢;linarith)
 set t:E:=15*(s:E)-(k:E);have j:0<=t:=by{dsimp only[t];linarith};have i:t<=1:=by dsimp only[t];push_cast at b;linarith
 have e:VW s=((1-t)*(JA ⟨k,by omega⟩).1+t*(JA ⟨k+1,by omega⟩).1,
  (1-t)*(JA ⟨k,by omega⟩).2+t*(JA ⟨k+1,by omega⟩).2):=c
 have h:k=0\/k=1\/k=2\/k=3\/k=4\/k=5\/k=6\/k=7\/
  k=8\/k=9\/k=10\/k=11\/k=12\/k=13\/k=14:=by omega
 rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
  rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  (rw[e];exact WJ j i
    (by norm_num [JA,Kx,ZL]) (by norm_num [JA,Kx,ZL])
    (by norm_num [JA,Kx,ZL]) (by norm_num [JA,Kx,ZL])
    (by norm_num [JA,Kx,ZL]) (by norm_num [JA,Kx,ZL])
    (by norm_num [JA,Kx,ZL]) (by norm_num [JA,Kx,ZL])
    (by norm_num [JA]) (by norm_num [JA])
    (by norm_num [JA]))
lemma X8 (s:I):(((1/2:E):ZB),ZH (VW s))∉Qj:=by have N:(0:E)<=(s:E):=s.2.1;have M:(s:E)<=1:=s.2.2;set k:T:=min 14 ⌊15*(s:E)⌋.toNat;have i:k<15:=by{omega};have j:(k:E)/15<=(s:E):=by{have v:=xl (15*(s:E));have h:0<=⌊15*(s:E)⌋:=xp.mpr (by linarith);have L:(k:E)<=(⌊15*(s:E)⌋:E):=by{have S:(k:E)<=(⌊15*(s:E)⌋.toNat:E):=by{exact_mod_cast (zW 14 _)};have R:(⌊15*(s:E)⌋.toNat:E)=(⌊15*(s:E)⌋:E):=by{exact_mod_cast xV h};linarith};linarith};have t:(s:E)<=((k+1:T):E)/15:=by{have v:=xm (15*(s:E));have h:0<=⌊15*(s:E)⌋:=xp.mpr (by linarith);by_cases O:⌊15*(s:E)⌋<=14;{have b:k=⌊15*(s:E)⌋.toNat:=zR (by omega);have w:(k:E)=(⌊15*(s:E)⌋:E):=by{rw[b];exact_mod_cast xV h};push_cast;linarith};{have b:k=14:=zT (by omega);rw[b];push_cast;linarith}};have e:=V1 k i j t;rintro⟨⟨D,q⟩,_,c⟩;apply wr e.2.1 e.2.2.1;refine⟨(ZG.symm D,q),?_⟩;exact jb (zA (jc:ZB×S2->ZB) c) (ZD.injective (zA (jd:ZB×S2->S2) c))
def X2:J7:=
 ⟨KV (((1/2:E):ZB),Q4 (ZH (12.5,7.5))),
  xO ⟨((1/2:E):ZB),ZH (12.5,7.5),rfl,fun⟨⟨θ,q⟩,⟨_,hqint⟩,hφeq⟩=>by
   have h:=X8 0;rw[yN] at h
   exact h ⟨(θ,q),⟨trivial,⟨⟨q.1,⟨hqint.1.le,hqint.2.le⟩⟩,trivial,j8 rfl⟩⟩,hφeq⟩⟩⟩
lemma Qt:X2∈X9:=by rintro (⟨_,⟨⟨t,u⟩,⟨_,⟨⟨y,z⟩,⟨_,b⟩,rfl⟩⟩,rfl⟩,c⟩ | ⟨⟨z,q⟩,_,c⟩);{have e:=QR (kH.kU c);have j:z=7.5:=zA jd (ZD.injective (zA jd e));unfold Zx at b;linarith[b.2]};{obtain⟨_,i⟩:=(kH.kT (z,q) _).mp c;have h:=X8 0;rw[yN] at h;exact h ⟨(ZC z.1,ZM q),⟨trivial,⟨q,trivial,rfl⟩⟩,QR i⟩}
lemma Xw:X2∉yx:=by rintro⟨x,_,c⟩;have b:=kH.kU c;have e:=zA j9 (zA jd b);dsimp only[QD,Q4] at e;simp only[qe,qb] at e;have h:-2+x.1.ofLp 1/2=12.5:=zA jc (ZD.injective (j8 e));have j:‖x.1‖<=1:=zv.mp x.2;have i:|x.1.ofLp 1|<=‖x.1‖:=by{simpa[jB] using jP x.1 (1:Fin 3)};linarith[(zH.mp i).2]
def J1:Path X2 X2 where
 toFun:=fun s=>
  ⟨KV (((1/2:E):ZB),Q4 (ZH (VW s))),xO ⟨((1/2:E):ZB),ZH (VW s),rfl,fun⟨⟨θ,q⟩,⟨_,hqint⟩,hφeq⟩=>X8 s ⟨(θ,q),⟨trivial,⟨⟨q.1,⟨hqint.1.le,hqint.2.le⟩⟩,trivial,j8 rfl⟩⟩,hφeq⟩⟩⟩
 continuous_toFun:=
  (kH.kW.comp (Q.prodMk (Jb.comp (ZD.continuous.comp gK)))).subtype_mk _
 source':=by apply j8;dsimp only[X2];rw[yN]
 target':=by apply j8;dsimp only[X2];rw[Wp]
lemma yd (s:I):J1 s∉yx:=by rintro⟨x,_,h⟩;have e:=kH.kU h;have i:=zA j9 (zA jd e);dsimp only[QD,Q4] at i;simp only[qe,qb] at i;have D:-2+x.1.ofLp 1/2=(VW s).1:=zA jc (ZD.injective (j8 i));have O:‖x.1‖<=1:=zv.mp x.2;have w:|x.1.ofLp 1|<=‖x.1‖:=by{simpa[jB] using jP x.1 (1:Fin 3)};set k:T:=min 14 ⌊15*(s:E)⌋.toNat;have j:(k:E)/15<=(s:E):=by{have v:=xl (15*(s:E));have c:0<=⌊15*(s:E)⌋:=xp.mpr (by linarith[s.2.1]);have w:(k:E)<=(⌊15*(s:E)⌋.toNat:E):=by{exact_mod_cast (zW 14 _)};have R:(⌊15*(s:E)⌋.toNat:E)=(⌊15*(s:E)⌋:E):=by{exact_mod_cast xV c};linarith};have t:(s:E)<=((k+1:T):E)/15:=by{have v:=xm (15*(s:E));have c:0<=⌊15*(s:E)⌋:=xp.mpr (by linarith[s.2.1]);by_cases N:⌊15*(s:E)⌋<=14;{have b:k=⌊15*(s:E)⌋.toNat:=zR (by omega);have L:(k:E)=(⌊15*(s:E)⌋:E):=by{rw[b];exact_mod_cast xV c};push_cast;linarith};{have b:k=14:=zT (by omega);rw[b];push_cast;linarith[s.2.2]}};have M:=(V1 k (by omega) j t).2.2.2;linarith[(zH.mp w).2]
lemma VF (D:kL):(QF D).vG J1 (i₀:=none) Qt (i₁:=none) Qt≠1:=by
 let c:T->I:=fun k=>
  ⟨min 1 ((k:E)/15),le_min zP (by positivity),zV _ _⟩
 have hb:c 0=0:=by{apply j8;dsimp only[c];norm_num};have w:c 15=1:=by{apply j8;dsimp only[c];norm_num};have O:Monotone c:=fun a b hf=>by{change min 1 ((a:E)/15)<=min 1 ((b:E)/15);exact min_le_min_left 1 (div_le_div_of_nonneg_right (by exact_mod_cast hf) (by norm_num))};let idx:T->Vs:=fun k=>some (.inr (Kx k))
 have h6:∀k,∀s∈xJ (c k) (c (k+1)),
  J1.toContinuousMap s∈(QF D).U (idx k):=fun k s ⟨h4,hd⟩=>by
  by_cases hk:k<15
  . have hlo':(k:E)/15<=(s:E):=by
     have:min 1 ((k:E)/15)=(k:E)/15:=zR (by
      have:(k:E)<=15:=by exact_mod_cast (show k<=15 by omega)
      linarith)
     exact this ▸ h4
    have hhi':(s:E)<=((k+1:T):E)/15:=by
     have:min 1 (((k+1:T):E)/15)=((k+1:T):E)/15:=zR (by
      have:((k+1:T):E)<=15:=by exact_mod_cast (show k+1<=15 by omega)
      linarith)
     exact this ▸ hd
    exact Qx.mpr ⟨(((1/2:E):ZB),VW s),(V1 k hk hlo' hhi').1,X8 s,rfl⟩
  .
   have ha:(1:E)<=(s:E):=by
    have:min 1 ((k:E)/15)=1:=zT (by
     have:(15:E)<=(k:E):=by exact_mod_cast (show 15<=k by omega)
     linarith)
    exact this ▸ h4
   have hc:s=1:=j8 (zJ s.2.2 ha)
   have h3:Kx k=(0,12,7):=by
    unfold Kx;have M:∀m<14,k≠m:=fun m hm=>by omega
    cases k with
    | zero=>omega
    | succ k1=>
     match k1 with
     | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12=>omega
     | _+13=>rfl
   rw[hc];change J1 1∈Xn (Kx k);rw[h3];refine Qx.mpr ⟨(((1/2:E):ZB),VW 1),?_,X8 1,rfl⟩;rw[Wp];dsimp only[ZL,Xu,xC];unfold Zx;exact⟨⟨1/2,rfl,by norm_num,by norm_num⟩,by norm_num,by norm_num,by norm_num,by norm_num⟩
 have W:J1.toContinuousMap 0∈(QF D).U none:=by{change J1 0∈X9;rw[J1.source];exact Qt};have v:J1.toContinuousMap 1∈(QF D).U none:=by{change J1 1∈X9;rw[J1.target];exact Qt};have t:J1.toContinuousMap (c 15)∈(QF D).U none:=by{rw[w];exact v}
 obtain⟨L,hg,S⟩:=(QF D).vC c hb O 15 w idx h6
  none W 1
 have R:=(QF D).vE J1 L (i₀:=none) Qt (i₁:=none) Qt;rw[hg,one_mul] at R;have hh:=S 15 zQ none t;have N:L.val 1 none v=L.val (c 15) none t:=by{congr 1;exact w.symm};rw[<-R,N,hh]
 have j:∀(i e:T),1<=i->1<=e->(i+1=e\/e+1=i)->
  D.gCC (0,12,i) (0,12,e)=1:=fun i e h9 h8 he=>by
  rw[D.Zk];rcases he with h | h;{have M:(i==e)=false:=q3 (by omega);have h1:(i+1==e)=true:=zZ.mpr h;simp[M,h1,D.Zu h9]};{have M:(i==e)=false:=q3 (by omega);have h7:(i+1==e)=false:=q3 (by omega);have h2:(e+1==i)=true:=zZ.mpr h;simp[M,h7,h2,D.Zu h8]}
 have h0 :
  (Nat.recOn 15 ((1:xu (Fin 5))*(QF D).g none (idx 0)) (fun r h5=>h5*(QF D).g (idx r) (idx (r+1)))) *(QF D).g (idx 15) none=
  D.gCC (0,12,4) (0,11,4)*D.gCC (0,11,4) (0,11,3) *
  D.gCC (0,11,3) (0,12,3)*D.gCC (0,12,3) (0,12,4):=by
  change (((((((((((((((((1:xu (Fin 5))*1) *D.gCC (0,12,7) (0,12,6))*D.gCC (0,12,6) (0,12,5)) *D.gCC (0,12,5) (0,12,4))*D.gCC (0,12,4) (0,12,4)) *D.gCC (0,12,4) (0,11,4))*D.gCC (0,11,4) (0,11,4)) *D.gCC (0,11,4) (0,11,3))*D.gCC (0,11,3) (0,11,3)) *D.gCC (0,11,3) (0,12,3))*D.gCC (0,12,3) (0,12,3)) *D.gCC (0,12,3) (0,12,4))*D.gCC (0,12,4) (0,12,5)) *D.gCC (0,12,5) (0,12,6))*D.gCC (0,12,6) (0,12,7)) *D.gCC (0,12,7) (0,12,7))*1=_;rw[wv D (0,12,4),wv D (0,11,4),wv D (0,11,3),wv D (0,12,3),wv D (0,12,7)]
  rw[j 7 6 (by omega) (by omega) (xP rfl),
   j 6 5 (by omega) (by omega) (xP rfl),
   j 5 4 (by omega) (by omega) (xP rfl),
   j 4 5 (by omega) (by omega) (xO rfl),
   j 5 6 (by omega) (by omega) (xO rfl),
   j 6 7 (by omega) (by omega) (xO rfl)]
  simp only[one_mul,mul_one]
 rw[h0];exact D.Zv
end P
namespace P
open Set Topology kI
open scoped unitInterval
namespace kH
variable {A B:Type*} [zl A] [zl B]
 {C:Set B} {φ:C->A} {hφ:xr φ}
def lift {Z:Type*}(j:A->Z)(i:B->Z)(b:∀c:C,i c.1=j (φ c)):kH φ hφ->Z:=
 kC (xY j i) (fun x y h=>by
  cases x <;> cases y;{exact zA j h};{rcases h with⟨e,rfl⟩;exact (b ⟨_,e⟩).symm};{rcases h with⟨e,rfl⟩;exact b ⟨_,e⟩}
  . exact zA i h)
lemma v7 {Z:Type*}[zl Z](h:A->Z)(e:B->Z)(j:zh h)(i:zh e)(b:∀c:C,e c.1=h (φ c)):zh (lift (φ:=φ) (hφ:=hφ) h e b):=
 zd _ (j.sumElim i)
end kH
lemma Kj {K X Y Z:Type*}[zl K][LocallyCompactSpace K][zl X][zl Y][zl Z]{q:X->Y}(e:ke q)(f:K×Y->Z)(b:zh (fun p:K×X=>f (p.1,q p.2))):zh f:=by
 let g:X->C(K,Z):=fun x=>⟨fun t=>f (t,q x),b.comp (z9.prodMk Q)⟩
 have h:zh g:=ContinuousMap.continuous_of_continuous_uncurry g
  (by convert b.comp continuous_swap using 1;funext ⟨x,t⟩;rfl)
 let g':Y->C(K,Z):=fun y=>⟨fun t=>f (t,y),by
  obtain⟨x,rfl⟩:=e.surjective y
  exact b.comp (z9.prodMk Q)⟩
 have hg':zh g':=e.continuous_iff.mpr (by
  have hcomp:g' ∘ q=g:=by funext x;ext t;rfl
  rw[hcomp];exact h)
 have c:zh (kd ⟨g',hg'⟩):=(kd ⟨g',hg'⟩).continuous;exact c.comp continuous_swap
lemma Qy {X Y:Type*}[zl X][zl Y](a b:X->E)(D:zh a)(w:zh b){e c:X->Y}(k:zi e {x | a x<=b x})(j:zi c {x | b x<=a x})(v:∀x,a x=b x->e x=c x):zh (fun x=>if a x<=b x then e x else c x):=by
 rw[<-qL];have i:{x | a x<=b x} ∪ {x | b x<=a x}=(xw:Set X):=by{ext x;simp[le_total]};rw[<-i];refine kA ?_ ?_ (zz D w) (zz w D);{exact k.congr (fun x t=>by rw[zX (show a x<=b x from t)])}
 . exact j.congr (fun x t=>by
    by_cases h:a x<=b x;{simp[h,v x (zJ h t)]}
    . simp[h])
lemma X5 {X Y:Type*}[zl X][zl Y](p:C(X,Y))(i:C(Y,X))(h:Nonempty ((ContinuousMap.id X).Homotopy (i.comp p)))[zp Y]:zp X:=by
 rw[zg];obtain⟨e⟩:=h;obtain⟨c,⟨b⟩⟩:=(zg Y).mp qO;refine⟨i c,⟨e.trans ?_⟩⟩
 refine
  {toFun:=fun t=>i (b (t.1,p t.2)),continuous_toFun:=i.continuous.comp (b.continuous.comp (z7.prodMk (p.continuous.comp z6)))
   map_zero_left:=fun x=>by simp
   map_one_left:=fun x=>by simp}
def yM:Q2:=⟨(0,0),by simp[Vg]⟩
def Kr (x:E):I:=⟨max 0 (min 1 x),qT _ _,max_le zP (zV _ _)⟩
lemma Vc:zh Kr:=(Q.max (Q.min z9)).subtype_mk _
lemma yL {x:E}(c:0<=x)(b:x<=1):(Kr x:E)=x:=by change max 0 (min 1 x)=x;rw[zR b,zS c]
lemma we:Kr 0=0:=by apply j8;exact yL zQ zP
lemma yY:Kr 1=1:=by apply j8;exact yL zP zQ
lemma JS {c:E}(b:0<c){z:z4}(e:z≠0):ZC ((c:z4)*z)=ZC z:=by
 apply j8;have h:(c:z4)*z≠0:=qS (jw.mpr b.ne') e;rw[Q1 h,Q1 e,qa,jr,jA b.le,Complex.ofReal_mul,mul_inv];have hc':(c:z4)≠0:=jw.mpr b.ne'
 calc (c:z4)⁻¹*(‖z‖:z4)⁻¹*((c:z4)*z)
  _ = ((c:z4)⁻¹*(c:z4))*((‖z‖:z4)⁻¹*z):=by ring
  _ = (‖z‖:z4)⁻¹*z:=by rw[qd hc',one_mul]
def Ju (b:Circle):D2:=
 ⟨b.1,by simp[jf,q8,jN]⟩
lemma Vm:zh Ju:=
 J.subtype_mk _
instance:zp D2:=(qZ (0:z4) 1).contractibleSpace ⟨0,jg zP⟩
section Cone2Contractible
inductive ConeRel (ψ:Circle->ZB):ZB ⊕ D2->ZB ⊕ D2->Prop
 | attach (θ:Circle):ConeRel ψ (Sum.inr (Ju θ)) (Sum.inl (ψ θ))
abbrev kS (b:Circle->ZB):Type:=Quot (ConeRel b)
instance (b:Circle->ZB):zl (kS b):=instTopologicalSpaceQuot
def kS.inl (b:Circle->ZB)(t:ZB):kS b:=Quot.mk (ConeRel b) (Sum.inl t)
def kS.inr (b:Circle->ZB)(z:D2):kS b:=Quot.mk (ConeRel b) (Sum.inr z)
lemma kS.continuous_inl (b:Circle->ZB):zh (kS.inl b):=
 continuous_quot_mk.comp _root_.continuous_inl
lemma kS.continuous_inr (b:Circle->ZB):zh (kS.inr b):=
 continuous_quot_mk.comp _root_.continuous_inr
lemma kS.glue (b:Circle->ZB)(c:Circle):kS.inr b (Ju c)=kS.inl b (b c):=
 Quot.sound (ConeRel.attach c)
lemma kS.vA (b:Circle->ZB)(z:D2)(c:‖z.1‖=1):kS.inr b z=kS.inl b (b (ZC z.1)):=by
 have e:Ju (ZC z.1)=z:=by{apply j8;exact Q8 c}
 conv_lhs=>rw[<-e]
 exact kS.glue b (ZC z.1)
lemma wy (j:Circle->ZB)(hn:zh j)(hH:Nonempty (k8 ⟨j,hn⟩ ⟨Qa.symm,Qa.symm.continuous⟩)):zp (kS j):=by
 obtain⟨H⟩:=hH;let e:Circle≃ₜZB:=Qa.symm;have h6:∀k:Circle,H (0,k)=j k:=fun k=>H.map_zero_left k;have he:∀k:Circle,H (1,k)=e k:=fun k=>H.map_one_left k;let aL:ZB->D2:=fun t=>Ju (e.symm t)
 let aR:D2->D2:=fun z=>
  if ‖z.1‖<=1/2 then Jd ((2:z4)*z.1) else Ju (e.symm (H (Kr (2-2*‖z.1‖),ZC z.1)))
 have h4:zh aL:=Vm.comp e.symm.continuous
 have h3:zh aR:=by
  refine Qy (fun z:D2=>‖z.1‖) (fun _=>1/2) (z8.comp J) Q (Jt.comp (Q.mul J)).continuousOn ?_ ?_
  . have M:zi (fun z:D2=>ZC z.1) {z:D2 | (1:E)/2<=‖z.1‖}:=ZY J.continuousOn
     (fun z D=>zM (by norm_num) D)
    have ht:zi (fun z:D2=>Kr (2-2*‖z.1‖)) {z:D2 | (1:E)/2<=‖z.1‖}:=(Vc.comp (Q.sub (Q.mul (z8.comp J)))).continuousOn;exact (Vm.comp e.symm.continuous).comp_continuousOn (H.continuous.comp_continuousOn (ht.prodMk M))
  {intro z D;have v:‖(2:z4)*z.1‖=1:=by{rw[qa,js,D];norm_num};have R:z.1≠0:=by{intro h;rw[h,norm_zero] at D;norm_num at D};apply j8;rw[Q0 v.le];have hc:Kr (2-2*‖z.1‖)=1:=by{rw[D];norm_num;exact yY};change (2:z4)*z.1=(e.symm (H (Kr (2-2*‖z.1‖),ZC z.1))).1;rw[hc,he,e.symm_apply_apply,Q1 R,D];norm_num}
 have h0:∀x y,ConeRel j x y->xY aL aR x=xY aL aR y:=by{rintro _ _ ⟨k⟩;dsimp[xY,aL,aR,Ju];have i:‖k.1‖=1:=jN k;have hi:¬(‖k.1‖<=1/2):=by{linarith};rw[zY hi];have hc:Kr (2-2*‖k.1‖)=0:=by{rw[i];norm_num;exact we};have hu:ZC k.1=k:=j8 (Q8 i);rw[hc,hu,h6]};let a:C(kS j,D2):=⟨Quot.lift (xY aL aR) h0,zd _ (h4.sumElim h3)⟩
 let O:D2->kS j:=fun z=>
  if ‖z.1‖<=1/2 then kS.inr j (Jd ((2:z4)*z.1)) else kS.inl j (H (Kr (2*‖z.1‖-1),ZC z.1))
 have h7:zh O:=by
  refine Qy (fun z:D2=>‖z.1‖) (fun _=>1/2) (z8.comp J) Q ((kS.continuous_inr j).comp (Jt.comp (Q.mul J))).continuousOn ?_ ?_
  . have M:zi (fun z:D2=>ZC z.1) {z:D2 | (1:E)/2<=‖z.1‖}:=ZY J.continuousOn
     (fun z D=>zM (by norm_num) D)
    have ht:zi (fun z:D2=>Kr (2*‖z.1‖-1)) {z:D2 | (1:E)/2<=‖z.1‖}:=(Vc.comp ((Q.mul (z8.comp J)).sub Q)).continuousOn;exact (kS.continuous_inl j).comp_continuousOn (H.continuous.comp_continuousOn (ht.prodMk M))
  {intro z D;have v:‖(2:z4)*z.1‖=1:=by{rw[qa,js,D];norm_num};have R:z.1≠0:=by{intro h;rw[h,norm_zero] at D;norm_num at D};have hc:Kr (2*‖z.1‖-1)=0:=by{rw[D];norm_num;exact we};rw[hc,h6];have ha:=kS.vA j (Jd ((2:z4)*z.1)) (by rw[Q0 v.le];exact v);rw[ha,Q0 v.le,show (2:z4)=((2:E):z4) by norm_num,JS (by norm_num) R]}
 let b:C(D2,kS j):=⟨O,h7⟩;let c:I->E:=fun s=>1-3*(s:E)/4;have S:∀s:I,1/4<=c s:=fun s=>by have:=s.2.2;dsimp[c];linarith
 have W:∀s:I,c s<=1:=fun s=>by have:=s.2.1;dsimp[c];linarith
 have N:zh c:=Q.sub ((Q.mul J).div_const 4)
 let KR:I×D2->kS j:=fun p=>
  if ‖p.2.1‖<=c p.1 then kS.inr j (Jd (((1/c p.1:E):z4)*p.2.1))
  else kS.inl j (H (Kr (min (4*(‖p.2.1‖-c p.1)) (2-2*‖p.2.1‖)),ZC p.2.1))
 have h5:zh KR:=by
  refine Qy (fun p:I×D2=>‖p.2.1‖) (fun p:I×D2=>c p.1) (z8.comp (kE z6)) (N.comp z7) ?_ ?_ ?_
  . have hl:zh (fun p:I×D2=>((1/c p.1:E):z4)*p.2.1):=
     (jv.comp (Q.div (N.comp z7)
      (fun p=>ne_of_gt (zM (by norm_num) (S p.1))))).mul
      (kE z6)
    exact ((kS.continuous_inr j).comp (Jt.comp hl)).continuousOn
  . have M:zi (fun p:I×D2=>ZC p.2.1) {p:I×D2 | c p.1<=‖p.2.1‖}:=ZY (kE z6).continuousOn
     (fun p hp=>zM (by norm_num) ((S p.1).trans hp))
    have ht:zi (fun p:I×D2=>Kr (min (4*(‖p.2.1‖-c p.1)) (2-2*‖p.2.1‖)))
     {p:I×D2 | c p.1<=‖p.2.1‖}:=
     (Vc.comp ((Q.mul ((z8.comp (kE z6)).sub (N.comp z7))).min (Q.sub (Q.mul (z8.comp (kE z6)))))).continuousOn
    exact (kS.continuous_inl j).comp_continuousOn (H.continuous.comp_continuousOn (ht.prodMk M))
  . intro p hp;have hs:0<c p.1:=zM (by norm_num) (S p.1);have R:p.2.1≠0:=by{intro h;rw[h,norm_zero] at hp;linarith};have i:‖((1/c p.1:E):z4)*p.2.1‖=1:=by{rw[qa,jr,jA (by positivity),hp];field_simp[hs.ne']};have L:min (4*(‖p.2.1‖-c p.1)) (2-2*‖p.2.1‖)=0:=by{rw[hp,qk,qi,zT (by linarith[W p.1])]};rw[L,we,h6]
    have ha:=kS.vA j (Jd (((1/c p.1:E):z4)*p.2.1))
     (by rw[Q0 i.le];exact i)
    rw[ha,Q0 i.le,JS (by positivity) R]
 have h2:∀(s:I) x y,ConeRel j x y->xY (fun t=>kS.inl j t) (fun z=>KR (s,z)) x=
  xY (fun t=>kS.inl j t) (fun z=>KR (s,z)) y:=by
  rintro s _ _ ⟨k⟩;dsimp[xY,KR,Ju];have i:‖k.1‖=1:=jN k;have hu:ZC k.1=k:=j8 (Q8 i);by_cases h9:‖k.1‖<=c s;{rw[zX h9];have hr:c s=1:=zJ (W s) (i ▸ h9);rw[hr];simp only[div_one,Complex.ofReal_one,one_mul];have hb:Jd k.1=Ju k:=j8 (Q0 i.le);rw[hb,kS.glue]};{rw[zY h9];have L:min (4*(‖k.1‖-c s)) (2-2*‖k.1‖)=0:=by{rw[i];norm_num;linarith[W s]};rw[L,we,hu,h6]}
 let K:I×kS j->kS j:=fun p=>
  Quot.lift (xY (fun t=>kS.inl j t) (fun z=>KR (p.1,z))) (h2 p.1) p.2
 have h8:zh K:=
  Kj isQuotientMap_quot_mk K (by
   have ho:(fun p:I×(ZB ⊕ D2)=>K (p.1,Quot.mk (ConeRel j) p.2))=(xY (fun p:I×ZB=>kS.inl j p.2) KR) ∘
    (kv (X:=I) (Y:=ZB) (Z:=D2)):=by
    funext ⟨s,x⟩;cases x <;> rfl
   rw[ho]
   exact (((kS.continuous_inl j).comp z6).sumElim h5).comp
    (kv (X:=I) (Y:=ZB) (Z:=D2)).continuous)
 refine X5 a b ⟨?_⟩
 refine
  {toFun:=K,continuous_toFun:=h8
   map_zero_left:=fun w=>by
    obtain⟨x,rfl⟩:=Quot.mk_surjective w
    cases x with
    | inl t=>rfl
    | inr z=>change KR (0,z)=kS.inr j z;dsimp[KR,c];have D:‖z.1‖<=1:=zv.mp z.2;rw[zX (by norm_num;exact D)];have h1:((1/(1-3*(0:E)/4):E):z4)*z.1=z.1:=by{norm_num};rw[h1];congr 1;exact j8 (Q0 D)
   map_one_left:=fun w=>by
    obtain⟨x,rfl⟩:=Quot.mk_surjective w
    cases x with
    | inl t=>change kS.inl j t=O (aL t);dsimp[O,aL,Ju];have i:‖(e.symm t).1‖=1:=jN (e.symm t);rw[zY (by linarith)];have hd:Kr (2*‖(e.symm t).1‖-1)=1:=by{rw[i];norm_num;exact yY};have hu:ZC (e.symm t).1=e.symm t:=j8 (Q8 i);rw[hd,hu,he,e.apply_symm_apply]
    | inr z=>
     change KR (1,z)=O (aR z);dsimp[KR,c,O,aR];have hv:‖z.1‖<=1:=zv.mp z.2;by_cases hq:‖z.1‖<=1/4;{have hh:‖z.1‖<=1/2:=by{linarith};rw[zX (by norm_num;linarith),zX hh];have v:‖(2:z4)*z.1‖<=1/2:=by{rw[qa,js];linarith};rw[Q0 (by linarith),zX v];congr 1;apply j8;have hf:‖(4:z4)*z.1‖<=1:=by{rw[qa,js];linarith};have hk:((1/(1-3*(1:E)/4):E):z4)*z.1=(4:z4)*z.1:=by{norm_num};have hj:(2:z4)*((2:z4)*z.1)=(4:z4)*z.1:=by{ring};rw[hk,hj,Q0 hf]}
     . push Not at hq;have R:z.1≠0:=by{intro h;rw[h,norm_zero] at hq;linarith};rw[zY (by norm_num;linarith)];by_cases hh:‖z.1‖<=1/2;{rw[zX hh];have hg:‖(2:z4)*z.1‖<=1:=by{rw[qa,js];linarith};rw[Q0 hg];have hm:¬(‖(2:z4)*z.1‖<=1/2):=by{rw[qa,js];linarith};rw[zY hm];have L:min (4*(‖z.1‖-(1-3*(1:E)/4))) (2-2*‖z.1‖)=2*‖(2:z4)*z.1‖-1:=by{rw[qa,js,zT (by linarith)];ring};rw[L,show (2:z4)=((2:E):z4) by norm_num,JS (by norm_num) R]}
       . push Not at hh;rw[zY (qz.mpr hh)];set θ':Circle:=e.symm (H (Kr (2-2*‖z.1‖),ZC z.1));have hnorm':‖(Ju θ').1‖=1:=jN θ';rw[zY (show ¬(‖(Ju θ').1‖<=1/2) by linarith)];have hd:Kr (2*‖(Ju θ').1‖-1)=1:=by{rw[hnorm'];norm_num;exact yY};have hu':ZC (Ju θ').1=θ':=j8 (Q8 hnorm');rw[hd,hu',he,e.apply_symm_apply]
         have L:min (4*(‖z.1‖-(1-3*(1:E)/4))) (2-2*‖z.1‖)=2-2*‖z.1‖:=
          zR (by linarith)
         rw[L]}
end Cone2Contractible
section Handle4Contractible
lemma w7 (o:Circle×Q6->ZB×S2)(j:zh o)(vO:xr o)(hH:Nonempty (k8 ⟨fun θ=>(o (θ,Xk)).1,kG (j.comp (z9.prodMk Q))⟩ ⟨Qa.symm,Qa.symm.continuous⟩)):zp (kJ o vO):=by
 let N:Circle->ZB:=fun θ=>(o (θ,Xk)).1;have hV:zh N:=kG (j.comp (z9.prodMk Q))
 have:zp (kS N):=wy N hV hH
 let pL:ZB×D3->kS N:=fun x=>kS.inl N x.1
 let pR:D2×Q2->kS N:=fun y=>
  if ‖y.1.1‖<=1/2 then kS.inr N (Jd ((2:z4)*y.1.1))
  else kS.inl N (o (ZC y.1.1,ZM (J3 ((2*‖y.1.1‖-1)*y.2.1.1,(2*‖y.1.1‖-1)*y.2.1.2)))).1
 have hg:zh pR:=by
  refine Qy (fun y:D2×Q2=>‖y.1.1‖) (fun _=>1/2) (z8.comp (kE z7)) Q
   ((kS.continuous_inr N).comp (Jt.comp (Q.mul (kE z7)))).continuousOn ?_ ?_
  . have h6:zi (fun y:D2×Q2=>ZC y.1.1) {y:D2×Q2 | (1:E)/2<=‖y.1.1‖}:=ZY (kE z7).continuousOn
     (fun y hy=>zM (by norm_num) hy)
    have ht:zh (fun y:D2×Q2=>
     ZM (J3 ((2*‖y.1.1‖-1)*y.2.1.1,(2*‖y.1.1‖-1)*y.2.1.2))):=by
     have hc:zh (fun y:D2×Q2=>2*‖y.1.1‖-1):=(Q.mul (z8.comp (kE z7))).sub Q;exact QV.comp (Xp.comp ((hc.mul (kG (kE z6))).prodMk (hc.mul (kF (kE z6)))))
    exact ((kS.continuous_inl N).comp z7).comp_continuousOn (j.comp_continuousOn (h6.prodMk ht.continuousOn))
  . intro y hy;have e:‖(2:z4)*y.1.1‖=1:=by{rw[qa,js,hy];norm_num};have h0:y.1.1≠0:=by intro h;rw[h,norm_zero] at hy;norm_num at hy
    have hd:=kS.vA N (Jd ((2:z4)*y.1.1))
     (by rw[Q0 e.le];exact e)
    rw[hd,Q0 e.le,show (2:z4)=((2:E):z4) by norm_num,
     JS (by norm_num) h0]
    have hG:J3 ((2*‖y.1.1‖-1)*y.2.1.1,(2*‖y.1.1‖-1)*y.2.1.2)=yM:=by{rw[hy];apply j8;norm_num;exact J6 yM.2};rw[hG];rfl
 have W:∀c:Vh,pR c.1=pL (ZR o c):=by{rintro⟨⟨z,q⟩,D⟩;change ‖z.1‖=1 at D;dsimp[pR,pL,ZR];rw[zY (by linarith)];have hq:J3 ((2*‖z.1‖-1)*q.1.1,(2*‖z.1‖-1)*q.1.2)=q:=by{rw[D];apply j8;norm_num;exact J6 q.2};rw[hq]}
 let p:C(kJ o vO,kS N):=
  ⟨kH.lift pL pR W,kH.v7 pL pR ((kS.continuous_inl N).comp z7) hg W⟩
 let hF:D3:=⟨0,jg zP⟩;let iL:ZB->kJ o vO:=fun t=>kH.inl (t,hF)
 let iR:D2->kJ o vO:=fun z=>
  if ‖z.1‖<=1/2 then kH.inr (Jd ((2:z4)*z.1),yM)
  else kH.inl ((o (ZC z.1,Xk)).1,JV ((2-2*‖z.1‖)•(o (ZC z.1,Xk)).2.1))
 have hi:zh iR:=by
  refine Qy (fun z:D2=>‖z.1‖) (fun _=>1/2) (z8.comp J) Q
   (kH.kX.comp ((Jt.comp (Q.mul J)).prodMk Q)).continuousOn ?_ ?_
  . have h6:zi (fun z:D2=>ZC z.1) {z:D2 | (1:E)/2<=‖z.1‖}:=ZY J.continuousOn
     (fun z D=>zM (by norm_num) D)
    have hw:zi (fun z:D2=>o (ZC z.1,Xk)) {z:D2 | (1:E)/2<=‖z.1‖}:=j.comp_continuousOn (h6.prodMk continuousOn_const);have hv:zi (fun z:D2=>2-2*‖z.1‖) {z:D2 | (1:E)/2<=‖z.1‖}:=(Q.sub (Q.mul (z8.comp J))).continuousOn
    exact kH.kW.comp_continuousOn
     ((z7.comp_continuousOn hw).prodMk (Xq.comp_continuousOn (hv.smul (J.comp_continuousOn (z6.comp_continuousOn hw)))))
  . intro z D;have e:‖(2:z4)*z.1‖=1:=by{rw[qa,js,D];norm_num};have h0:z.1≠0:=by intro h;rw[h,norm_zero] at D;norm_num at D
    have hd:=kJ.vA (o:=o) (vO:=vO)
     (Jd ((2:z4)*z.1)) yM (by rw[Q0 e.le];exact e)
    rw[hd,Q0 e.le,show (2:z4)=((2:E):z4) by norm_num,
     JS (by norm_num) h0]
    congr 1;apply jb;{rfl};{apply j8;have h1:(2-2*‖z.1‖)=1:=by{linarith};rw[h1,qb];exact (QS (qv (zu.mp (o (ZC z.1,Xk)).2.2))).symm}
 have hb:∀x y,ConeRel N x y->xY iL iR x=xY iL iR y:=by{rintro _ _ ⟨θ⟩;dsimp[xY,iL,iR,Ju];have M:‖θ.1‖=1:=jN θ;rw[zY (by linarith)];have hu:ZC θ.1=θ:=j8 (Q8 M);rw[hu,M];norm_num;congr 1;apply jb;{rfl};{apply j8;exact QS (by simp)}}
 let i:C(kS N,kJ o vO):=
  ⟨Quot.lift (xY iL iR) hb,zd _ ((kH.kW.comp (z9.prodMk Q)).sumElim hi)⟩
 let k:I->E:=fun s=>1-3*(s:E)/4;let O:I->E:=fun s=>1-(s:E)/2;have h3:∀s:I,1/4<=k s:=fun s=>by have:=s.2.2;dsimp[k];linarith
 have hr:∀s:I,k s<=O s:=fun s=>by have:=s.2.1;dsimp[k,O];linarith
 have hU:∀s:I,O s<=1:=fun s=>by have:=s.2.1;dsimp[O];linarith
 have L:zh k:=Q.sub ((Q.mul J).div_const 4);have h5:zh O:=Q.sub (J.div_const 2)
 let v:I×(ZB×D3)->kJ o vO:=fun x=>
  kH.inl (x.2.1,JV ((1-(x.1:E))•x.2.2.1))
 have hm:zh v:=by
  have h1:zh (fun x:I×(ZB×D3)=>x.2.1):=kG z6
  have h2:zh (fun x:I×(ZB×D3)=>JV ((1-(x.1:E))•x.2.2.1)):=Xq.comp
   ((Q.sub (kE z7)).smul (kE (kF z6)))
  exact (kH.kW (φ:=ZR o) (hφ:=ZA vO)).comp (h1.prodMk h2)
 let R:I×(D2×Q2)->kJ o vO:=fun x=>
  if ‖x.2.1.1‖<=O x.1 then
   let q':=ZM (J3 ((1-(x.1:E))*x.2.2.1.1,(1-(x.1:E))*x.2.2.1.2));let y:=o (ZC x.2.1.1,q')
   kH.inl (y.1,JV ((1-4*(‖x.2.1.1‖-k x.1))•y.2.1))
  else
   let q':=ZM (J3 ((2*‖x.2.1.1‖-1)*x.2.2.1.1,(2*‖x.2.1.1‖-1)*x.2.2.1.2));let y:=o (ZC x.2.1.1,q')
   kH.inl (y.1,JV ((1-(x.1:E))•y.2.1))
 let GR:I×(D2×Q2)->kJ o vO:=fun x=>
  if ‖x.2.1.1‖<=k x.1 then
   kH.inr (Jd (((1/k x.1:E):z4)*x.2.1.1),J3 ((1-(x.1:E))*x.2.2.1.1,(1-(x.1:E))*x.2.2.1.2))
  else R x
 have hl:zh GR:=by
  refine Qy (fun x:I×(D2×Q2)=>‖x.2.1.1‖) (fun x:I×(D2×Q2)=>k x.1) (z8.comp (kE (kG z6))) (L.comp z7) ?_ ?_ ?_
  . have D:zh (fun x:I×(D2×Q2)=>Jd (((1/k x.1:E):z4)*x.2.1.1)):=Jt.comp
     ((jv.comp (Q.div (L.comp z7)
      (fun x=>ne_of_gt (zM (by norm_num) (h3 x.1))))).mul
      (kE (kG z6)))
    have hq:zh (fun x:I×(D2×Q2)=>
     J3 ((1-(x.1:E))*x.2.2.1.1,(1-(x.1:E))*x.2.2.1.2)):=by
     have hf:zh (fun x:I×(D2×Q2)=>1-(x.1:E)):=Q.sub (kE z7)
     exact Xp.comp
      ((hf.mul (kG (kE (kF z6)))).prodMk (hf.mul (kF (kE (kF z6)))))
    exact (kH.kX.comp (D.prodMk hq)).continuousOn
  .
   set S:Set (I×(D2×Q2)):={x | k x.1<=‖x.2.1.1‖};set h8:Set (I×(D2×Q2)):={x | k x.1<=‖x.2.1.1‖/\‖x.2.1.1‖<=O x.1};set h7:Set (I×(D2×Q2)):={x | k x.1<=‖x.2.1.1‖/\O x.1<=‖x.2.1.1‖};have hJ:S=h8 ∪ h7:=by{ext x;simp only[S,h8,h7,xF,xC];constructor;{intro h;rcases le_total ‖x.2.1.1‖ (O x.1) with ha | hZ;{exact xO ⟨h,ha⟩};{exact xP ⟨h,hZ⟩}};{rintro (⟨h,_⟩ | ⟨h,_⟩) <;> exact h}}
   have hk:zE h8:=
    (zz (L.comp z7) (z8.comp (kE (kG z6)))).inter
    (zz (z8.comp (kE (kG z6))) (h5.comp z7))
   have hj:zE h7:=
    (zz (L.comp z7) (z8.comp (kE (kG z6)))).inter
    (zz (h5.comp z7) (z8.comp (kE (kG z6))))
   have h9:zi (fun x:I×(D2×Q2)=>ZC x.2.1.1) S:=ZY (kE (kG z6)).continuousOn
    (fun x hx=>zM (by norm_num) ((h3 x.1).trans hx))
   rw[hJ];refine kA ?_ ?_ hk hj
   .
    have hX:zh (fun x:I×(D2×Q2)=>
     ZM (J3 ((1-(x.1:E))*x.2.2.1.1,(1-(x.1:E))*x.2.2.1.2))):=by
     have hf:zh (fun x:I×(D2×Q2)=>1-(x.1:E)):=Q.sub (kE z7);exact QV.comp (Xp.comp ((hf.mul (kG (kE (kF z6)))).prodMk (hf.mul (kF (kE (kF z6))))))
    have ho:zi (fun x:I×(D2×Q2)=>o (ZC x.2.1.1,ZM (J3 ((1-(x.1:E))*x.2.2.1.1,(1-(x.1:E))*x.2.2.1.2)))) h8:=j.comp_continuousOn ((h9.mono (fun _ h=>h.1)).prodMk hX.continuousOn)
    have hQ:zh (fun x:I×(D2×Q2)=>1-4*(‖x.2.1.1‖-k x.1)):=
     Q.sub (Q.mul ((z8.comp (kE (kG z6))).sub (L.comp z7)))
    have hD:=(kH.kW (φ:=ZR o) (hφ:=ZA vO)).comp_continuousOn
     ((z7.comp_continuousOn ho).prodMk (Xq.comp_continuousOn (hQ.continuousOn.smul (J.comp_continuousOn (z6.comp_continuousOn ho)))))
    exact hD.congr (fun x hx=>by dsimp[R];rw[zX hx.2])
   .
    have hW:zh (fun x:I×(D2×Q2)=>
     ZM (J3 ((2*‖x.2.1.1‖-1)*x.2.2.1.1,(2*‖x.2.1.1‖-1)*x.2.2.1.2))):=by
     have hM:zh (fun x:I×(D2×Q2)=>2*‖x.2.1.1‖-1):=(Q.mul (z8.comp (kE (kG z6)))).sub Q;exact QV.comp (Xp.comp ((hM.mul (kG (kE (kF z6)))).prodMk (hM.mul (kF (kE (kF z6))))))
    have hn:zi (fun x:I×(D2×Q2)=>o (ZC x.2.1.1,ZM (J3 ((2*‖x.2.1.1‖-1)*x.2.2.1.1,(2*‖x.2.1.1‖-1)*x.2.2.1.2)))) h7:=j.comp_continuousOn ((h9.mono (fun _ h=>h.1)).prodMk hW.continuousOn);have hP:zh (fun x:I×(D2×Q2)=>1-(x.1:E)):=Q.sub (kE z7)
    have hC:=(kH.kW (φ:=ZR o) (hφ:=ZA vO)).comp_continuousOn
     ((z7.comp_continuousOn hn).prodMk (Xq.comp_continuousOn (hP.continuousOn.smul (J.comp_continuousOn (z6.comp_continuousOn hn)))))
    exact hC.congr (fun x hx=>by
     dsimp[R];by_cases ha:‖x.2.1.1‖<=O x.1;{rw[zX ha];have hN:‖x.2.1.1‖=O x.1:=zJ ha hx.2;have hA:1-4*(‖x.2.1.1‖-k x.1)=1-(x.1:E):=by{rw[hN];dsimp[k,O];ring};have hI:2*‖x.2.1.1‖-1=1-(x.1:E):=by{rw[hN];dsimp[O];ring};rw[hA,hI]}
     . rw[zY ha])
  .
   intro x hx;dsimp[R];rw[zX (hx.symm ▸ hr x.1)];have l2:0<k x.1:=zM (by norm_num) (h3 x.1);have h0:x.2.1.1≠0:=by{intro h;rw[h,norm_zero] at hx;linarith};have M:‖((1/k x.1:E):z4)*x.2.1.1‖=1:=by{rw[qa,jr,jA (by positivity),hx];field_simp[l2.ne']}
   have hd:=kJ.vA (o:=o) (vO:=vO) (Jd (((1/k x.1:E):z4)*x.2.1.1)) (J3 ((1-(x.1:E))*x.2.2.1.1,(1-(x.1:E))*x.2.2.1.2))
    (by rw[Q0 M.le];exact M)
   rw[hd,Q0 M.le,JS (by positivity) h0,hx,qk,qi,qe,qb];congr 1;apply jb;{rfl};{apply j8;exact (QS (qv (zu.mp (o _).2.2))).symm}
 have he:∀(s:I) (c:Vh),GR (s,c.1)=v (s,ZR o c):=by{rintro s ⟨⟨z,q⟩,D⟩;change ‖z.1‖=1 at D;dsimp[GR,R,v,ZR];by_cases hp:‖z.1‖<=k s;{rw[zX hp];have hL:(s:E)=0:=by{have h1:1<=1-3*(s:E)/4:=by{have:=hp;rw[D] at this;exact this};linarith[s.2.1]};have h4:k s=1:=by{dsimp[k];linarith};rw[h4,hL];simp only[div_one,Complex.ofReal_one,one_mul,qe,qb];have l1:Jd z.1=z:=j8 (Q0 D.le);have hB:J3 (q.1.1,q.1.2)=q:=j8 (J6 q.2);rw[l1,hB,kJ.vA (o:=o) (vO:=vO) z q D];congr 1;apply jb;{rfl};{apply j8;exact (QS (qv (zu.mp (o _).2.2))).symm}};{rw[zY hp];by_cases hO:‖z.1‖<=O s;{exfalso;have hL:(s:E)=0:=by{have h1:1<=1-(s:E)/2:=by{have:=hO;rw[D] at this;exact this};linarith[s.2.1]};have h4:k s=1:=by{dsimp[k];linarith};exact hp (by rw[D,h4])};{rw[zY hO];have l3:2*‖z.1‖-1=1:=by{rw[D];norm_num};rw[l3,one_mul,one_mul];have hB:J3 (q.1.1,q.1.2)=q:=j8 (J6 q.2);rw[hB];rfl}}}
 let G:I×kJ o vO->kJ o vO:=fun x=>
  kH.lift (fun a=>v (x.1,a)) (fun b=>GR (x.1,b)) (he x.1) x.2
 have hs:zh G:=
  Kj kH.isQuotientMap_mk G (by
   have l0:(fun p:I×((ZB×D3) ⊕ (D2×Q2))=>G (p.1,kH.mk p.2))=
    (xY v GR) ∘ (kv (X:=I) (Y:=ZB×D3) (Z:=D2×Q2)):=by
    funext ⟨s,x⟩;cases x <;> rfl
   rw[l0]
   exact (hm.sumElim hl).comp
    (kv (X:=I) (Y:=ZB×D3) (Z:=D2×Q2)).continuous)
 refine X5 p i ⟨?_⟩
 refine
  {toFun:=G,continuous_toFun:=hs
   map_zero_left:=fun w=>by
    obtain⟨x,rfl⟩:=jU w
    cases x with
    | inl a=>change v (0,a)=kH.inl a;dsimp[v];congr 1;apply jb;{rfl};{apply j8;simp only[qe,qb];exact QS (zv.mp a.2.2)}
    | inr b=>change GR (0,b)=kH.inr b;dsimp[GR,k];have D:‖b.1.1‖<=1:=zv.mp b.1.2;rw[zX (by norm_num;exact D)];congr 1;apply jb;{apply j8;have h1:((1/(1-3*(0:E)/4):E):z4)*b.1.1=b.1.1:=by{norm_num};rw[h1];exact Q0 D};{apply j8;simp only[qe,one_mul];exact J6 b.2.2}
   map_one_left:=fun w=>by
    obtain⟨x,rfl⟩:=jU w
    cases x with
    | inl a=>change v (1,a)=iL a.1;dsimp[v,iL];congr 1;apply jb;{rfl};{apply j8;simp only[qk,qh];exact QS (by simp)}
    | inr b=>
     change GR (1,b)=i (pR b);dsimp[GR,R,k,O,pR];by_cases hq:‖b.1.1‖<=1/4;{rw[zX (by norm_num;linarith),zX (by linarith)];change _=iR (Jd ((2:z4)*b.1.1));dsimp[iR];have e:‖(2:z4)*b.1.1‖<=1/2:=by{rw[qa,js];linarith};rw[Q0 (by linarith),zX e];congr 1;apply jb;{apply j8;have hE:‖(4:z4)*b.1.1‖<=1:=by{rw[qa,js];linarith};have hS:((1/(1-3*(1:E)/4):E):z4)*b.1.1=(4:z4)*b.1.1:=by{norm_num};have hR:(2:z4)*((2:z4)*b.1.1)=(4:z4)*b.1.1:=by{ring};rw[hS,hR,Q0 hE]};{apply j8;simp only[qk,qj];exact J6 yM.2}}
     . push Not at hq;have h0:b.1.1≠0:=by{intro h;rw[h,norm_zero] at hq;linarith};rw[zY (by norm_num;linarith)];by_cases hh:‖b.1.1‖<=1/2;{rw[zX (by norm_num;linarith),zX hh];change _=iR (Jd ((2:z4)*b.1.1));dsimp[iR];have hK:‖(2:z4)*b.1.1‖<=1:=by{rw[qa,js];linarith};rw[Q0 hK];have hT:¬(‖(2:z4)*b.1.1‖<=1/2):=by{rw[qa,js];linarith};rw[zY hT];have hY:J3 ((1-(1:E))*b.2.1.1,(1-(1:E))*b.2.1.2)=yM:=by{apply j8;norm_num;exact J6 yM.2};have hv:1-4*(‖b.1.1‖-(1-3*(1:E)/4))=2-2*‖(2:z4)*b.1.1‖:=by{rw[qa,js];ring};rw[hY,hv,show (2:z4)=((2:E):z4) by norm_num,JS (by norm_num) h0];rfl}
       . push Not at hh;rw[zY (by norm_num;linarith),zY (qz.mpr hh)];change _=iL _;dsimp[iL];congr 1;apply jb;{rfl}
         . apply j8;simp only[qk,qh]
           exact QS (by simp)}
end Handle4Contractible
end P
namespace P
open Set Topology kI
open scoped Manifold unitInterval
section InfiniteSum
structure kK where
 W0:Type
 [Z1:zl W0]
 [Z2:zs W0]
 [Z3:zm W0]
 [Z4:zo W0]
 [Z5:zp W0]
 Z0:W0->Prop
 vY:zE {w:W0 | Z0 w}
 vX:∀w:W0,∃(U:Set W0) (V:Set (zk 4)) (_:zD U) (_:zD V) (hw:w∈U) (e:U≃ₜV),∀u:U,(e u).1.1.ofLp 0=0↔Z0 u.1
 vQ:jj (0:QZ) (3/2)×{r:E // 0<=r/\r<1/2}->W0
 vU:zD (xz vQ)
 vR:(jj (0:QZ) (3/2)×{r:E // 0<=r/\r<1/2})≃ₜxz vQ
 vS:∀p,(vR p).1=vQ p
 vT:∀p,Z0 (vQ p)↔p.2.1=0
 vP:Set W0
 vV:vP=
  (fun x:ji (0:QZ) 1=>
   vQ (⟨x.1,zw.mpr (zL (zv.mp x.2) (by norm_num:(1:E)<3/2))⟩,
    ⟨0,zQ,by norm_num⟩)) '' xw
 vW :j7 {w:{w:W0 // Z0 w} | w.1∉vP}
 piece:kM (xu (Fin 5)) {w:W0 // Z0 w}
 vZ:piece.V⊆{w:{w:W0 // Z0 w} | w.1∉vP}
instance (D:kK):zl D.W0:=D.Z1
instance (D:kK):zs D.W0:=D.Z2
instance (D:kK):zm D.W0:=D.Z3
instance (D:kK):zo D.W0:=D.Z4
instance (D:kK):zp D.W0:=D.Z5
abbrev QI:Type:=E×{r:E // 0<=r}
def wF:Set QI:={p | p.1<=0/\p.2.1=0}
abbrev WI:Type:=kH (φ:=(j9:wF->QI)) (hφ:=ja)
def QC (p:QI):QI:=
 let R:=jI (p.1^2+p.2.1^2)
 (jI ((R+p.1)/2),⟨jI ((R-p.1)/2),jF _⟩)
def Qw (p:QI):QI:=
 let R:=jI (p.1^2+p.2.1^2)
 (-jI ((R+p.1)/2),⟨jI ((R-p.1)/2),jF _⟩)
lemma Ja (s r:E):|s|<=jI (s^2+r^2):=by rw[<-jC];exact jH (by nlinarith)
lemma JB (a:E){b:E}(c:0<=b):0<=2*|a| * b:=
 qA (qA (by norm_num) (qr a)) c
lemma KM (c:wF):Qw c.1=QC c.1:=by have b:c.1.1<=0:=c.2.1;have e:c.1.2.1=0:=c.2.2;have h:jI (c.1.1^2+c.1.2.1^2)=-c.1.1:=by{rw[e,zero_pow two_ne_zero,qf,jC,qH b]};apply jb;{dsimp only[Qw,QC];rw[h];have i:(-c.1.1+c.1.1)/2=0:=by{ring};rw[i,Real.sqrt_zero,neg_zero]};{apply j8;rfl}
def wb:WI->QI:=
 kC (xY QC Qw) (fun x y h=>by
  cases x <;> cases y <;> dsimp only[ki,Setoid.r,Km] at h;{exact zA QC h};{rcases h with⟨b,rfl⟩;exact (KM ⟨_,b⟩).symm};{rcases h with⟨b,rfl⟩;exact KM ⟨_,b⟩}
  . exact zA Qw h)
lemma wN:zh wb:=by refine zd _ (Continuous.sumElim ?_ ?_);{have b:zh (fun p:QI=>jI (p.1^2+p.2.1^2)):=((z7.pow 2).add ((kE z6).pow 2)).sqrt;exact (((b.add z7).div_const 2).sqrt).prodMk ((((b.sub z7).div_const 2).sqrt).subtype_mk _)};{have b:zh (fun p:QI=>jI (p.1^2+p.2.1^2)):=((z7.pow 2).add ((kE z6).pow 2)).sqrt;exact ((((b.add z7).div_const 2).sqrt).neg).prodMk ((((b.sub z7).div_const 2).sqrt).subtype_mk _)}
def Xg (q:QI):WI:=
 if 0<=q.1 then kH.inl (q.1^2-q.2.1^2,⟨2*|q.1| * q.2.1,JB q.1 q.2.2⟩)
 else kH.inr (q.1^2-q.2.1^2,⟨2*|q.1| * q.2.1,JB q.1 q.2.2⟩)
lemma wM:zh Xg:=by unfold Xg;have b:zh (fun q:QI=>((q.1^2-q.2.1^2,⟨2*|q.1| * q.2.1,JB q.1 q.2.2⟩):QI)):=((z7.pow 2).sub ((kE z6).pow 2)).prodMk (((Q.mul z7.abs).mul (kE z6)).subtype_mk _);refine kh (kH.kW.comp b) (kH.kX.comp b) Q z7 ?_;intro q h;have c:q.1=0:=h.symm;have e:((q.1^2-q.2.1^2,⟨2*|q.1| * q.2.1,JB q.1 q.2.2⟩):QI)∈wF:=by{refine⟨?_,?_⟩;{rw[c];nlinarith};{simp[c]}};exact (kH.v9 (φ:=(j9:wF->QI)) (hφ:=ja) ⟨_,e⟩).symm
lemma gf (q:QI):wb (Xg q)=q:=by
 rcases q with⟨u,⟨v,i⟩⟩
 have c:jI ((u^2-v^2)^2+(2*|u| * v)^2)=u^2+v^2:=by
  have j:(u^2-v^2)^2+(2*|u| * v)^2=(u^2+v^2)^2:=by
   have k:|u|^2=u^2:=qn u
   calc (u^2-v^2)^2+(2*|u| * v)^2
    _ = (u^2-v^2)^2+4*|u|^2*v^2:=by ring
    _ = (u^2-v^2)^2+4*u^2*v^2:=by rw[k]
    _ = (u^2+v^2)^2:=by ring
  rw[j,xZ (by nlinarith)]
 unfold Xg;by_cases b:0<=u;{rw[zX b];change QC _=_;apply jb;{dsimp only[QC];rw[c];have h:(u^2+v^2+(u^2-v^2))/2=u^2:=by{ring};rw[h,xZ b]};{apply j8;dsimp only[QC];rw[c];have e:(u^2+v^2-(u^2-v^2))/2=v^2:=by{ring};rw[e,xZ i]}};{rw[zY b];change Qw _=_;have hu':u<=0:=le_of_not_ge b;apply jb;{dsimp only[Qw];rw[c];have h:(u^2+v^2+(u^2-v^2))/2=u^2:=by{ring};rw[h,jC,qH hu',neg_neg]};{apply j8;dsimp only[Qw];rw[c];have e:(u^2+v^2-(u^2-v^2))/2=v^2:=by{ring};rw[e,xZ i]}}
lemma g6 (x:WI):Xg (wb x)=x:=by
 obtain⟨y,rfl⟩:=jU x
 cases y with
 | inl p=>
  rcases p with⟨s,⟨r,e⟩⟩;change Xg (QC (s,⟨r,e⟩))=kH.inl (s,⟨r,e⟩);set R:=jI (s^2+r^2);have w:|s|<=R:=Ja s r;have c:0<=(R+s)/2:=by{linarith[(zH.mp (le_refl |s|)).1,neg_abs_le s]};have i:0<=(R-s)/2:=by{linarith[le_abs_self s]};have v:R^2=s^2+r^2:=jD (by nlinarith);unfold Xg QC;dsimp only;rw[zX (jF _)];congr 1;apply jb;{rw[jD c,jD i];ring}
  . apply j8;dsimp only;rw[qE (jF _)]
    have t:jI ((R+s)/2)*jI ((R-s)/2)=r/2:=by
     rw[<-k4 c]
     have h:(R+s)/2*((R-s)/2)=(r/2)^2:=by
      have:(R+s)*(R-s)=R^2-s^2:=by ring
      nlinarith
     rw[h,xZ (by linarith)]
    linarith
 | inr p=>
  rcases p with⟨s,⟨r,e⟩⟩;change Xg (Qw (s,⟨r,e⟩))=kH.inr (s,⟨r,e⟩);set R:=jI (s^2+r^2);have w:|s|<=R:=Ja s r;have c:0<=(R+s)/2:=by{linarith[neg_abs_le s]};have i:0<=(R-s)/2:=by{linarith[le_abs_self s]};have v:R^2=s^2+r^2:=jD (by nlinarith)
  have b :
   (((-jI ((R+s)/2))^2-jI ((R-s)/2)^2,
    ⟨2*|-jI ((R+s)/2)| * jI ((R-s)/2),by positivity⟩):QI)=
   (s,⟨r,e⟩):=by
   apply jb;{rw[neg_sq,jD c,jD i];ring};{apply j8;dsimp only;rw[abs_neg,qE (jF _)];have t:jI ((R+s)/2)*jI ((R-s)/2)=r/2:=by{rw[<-k4 c];have h:(R+s)/2*((R-s)/2)=(r/2)^2:=by{nlinarith};rw[h,xZ (by linarith)]};linarith}
  unfold Xg Qw;dsimp only;by_cases L:0<=-jI ((R+s)/2);{rw[zX L,b];have k:jI ((R+s)/2)=0:=zJ (by linarith) (jF _);have M:(R+s)/2=0:=(Real.sqrt_eq_zero c).mp k;have N:R=-s:=by{linarith};have j:s<=0:=by{have:=jF (s^2+r^2);linarith};have D:r=0:=by{nlinarith};exact (kH.v9 (φ:=(j9:wF->QI)) (hφ:=ja) ⟨(s,⟨r,e⟩),⟨j,D⟩⟩).symm};{rw[zY L,b]}
def w8:WI≃ₜQI where
 toFun:=wb
 invFun:=Xg
 left_inv:=g6
 right_inv:=gf
 continuous_toFun:=wN
 continuous_invFun:=wM
lemma KI (p:QI):(w8 (kH.inl p)).2.1=0↔(0<=p.1/\p.2.1=0):=by change jI ((jI (p.1^2+p.2.1^2)-p.1)/2)=0↔_;have c:0<=(jI (p.1^2+p.2.1^2)-p.1)/2:=by{have:=Ja p.1 p.2.1;linarith[le_abs_self p.1]};rw[Real.sqrt_eq_zero c];constructor;{intro h;have e:jI (p.1^2+p.2.1^2)=p.1:=by{linarith};have b:0<=p.1:=e ▸ jF _;have j:p.1^2+p.2.1^2=p.1^2:=by{have:=jD (by nlinarith:0<=p.1^2+p.2.1^2);rw[e] at this;exact this.symm};exact⟨b,by nlinarith⟩};{rintro⟨b,i⟩;rw[i,zero_pow two_ne_zero,qf,xZ b];ring}
lemma VD (p:QI):(w8 (kH.inr p)).2.1=0↔(0<=p.1/\p.2.1=0):=
 KI p
abbrev Qd:Type:=QZ×{r:E // 0<=r}
def Zz (k:T):QZ:=
 jR 2 ![(4*(k:E)),0,0]
lemma KK (a:E):‖jR (p:=2) ![a,0,0]‖=|a|:=by rw[jL];simp[xq,jC]
lemma KZ (k:T):‖Zz k‖=4*(k:E):=by rw[Zz,KK,qE (by positivity)]
lemma Jq {c b:T}(i:c≠b):(4:E)<=‖Zz c-Zz b‖:=by
 have k:|(Zz c-Zz b).ofLp 0|<=‖Zz c-Zz b‖:=by{simpa[jB] using jP (Zz c-Zz b) (0:Fin 3)};have e:(Zz c-Zz b).ofLp 0=4*((c:E)-(b:E)):=by{simp[Zz];ring};rw[e] at k
 have j:(1:E)<=|(c:E)-(b:E)|:=by
  rcases lt_or_gt_of_ne i with h | h
  . have:(c:E)+1<=(b:E):=by exact_mod_cast h
    rw[qG (by linarith)];linarith
  . have:(b:E)+1<=(c:E):=by exact_mod_cast h
    rw[qF (by linarith)];linarith
 have t:|4*((c:E)-(b:E))|=4*|(c:E)-(b:E)|:=by{rw[zI,qF (by norm_num:(0:E)<4)]};linarith
lemma yD (D:kK):xr D.vQ:=by intro a b h;apply D.vR.injective;apply j8;rw[D.vS,D.vS,h]
lemma ZF (D:kK):D.vP⊆xz D.vQ:=by rw[D.vV];rintro _ ⟨x,_,rfl⟩;exact⟨_,rfl⟩
lemma yz (D:kK):zF D.vP:=by
 rw[D.vV]
 have b:zh D.vQ:=by
  have:D.vQ=j9 ∘ D.vR:=funext fun p=>(D.vS p).symm
  rw[this];exact kE D.vR.continuous
 exact qI.image (b.comp ((J.subtype_mk _).prodMk Q))
lemma Xo (D:kK):zE D.vP:=(yz D).isClosed
def wG (D:kK):Set (T×D.W0):=
 {p | p.2∈D.vP}
def ZO (D:kK)(p:wG D):Qd:=
 let q:=D.vR.symm ⟨p.1.2,ZF D p.2⟩
 (Zz p.1.1+q.1.1,⟨0,zQ⟩)
lemma ZK (D:kK)(p:wG D):‖(D.vR.symm ⟨p.1.2,ZF D p.2⟩).1.1‖<=1/\(D.vR.symm ⟨p.1.2,ZF D p.2⟩).2.1=0:=by
 have b:p.1.2∈D.vP:=p.2;rw[D.vV] at b;rcases b with⟨x,_,e⟩
 set x':jj (0:QZ) (3/2):=
  ⟨x.1,zw.mpr (zL (zv.mp x.2) (by norm_num:(1:E)<3/2))⟩
 have c:D.vR.symm ⟨p.1.2,ZF D p.2⟩=(x',⟨0,zQ,by norm_num⟩):=by{apply D.vR.injective;rw[D.vR.apply_symm_apply];apply j8;rw[D.vS];exact e.symm};rw[c];exact⟨zv.mp x.2,rfl⟩
lemma yE (D:kK)(k:T)(x:ji (0:QZ) 1):let c:jj (0:QZ) (3/2):=
 ⟨x.1,zw.mpr (zL (zv.mp x.2) (by norm_num:(1:E)<3/2))⟩
 have b:(k,D.vQ (c,⟨0,zQ,by norm_num⟩))∈wG D:=by{change D.vQ _∈D.vP;rw[D.vV];exact⟨x,trivial,rfl⟩}
 ZO D ⟨(k,D.vQ (c,⟨0,zQ,by norm_num⟩)),b⟩=
  (Zz k+x.1,⟨0,zQ⟩):=by
 intro c b;unfold ZO
 have e:D.vR.symm ⟨D.vQ (c,⟨0,zQ,by norm_num⟩),ZF D b⟩=
  (c,⟨0,zQ,by norm_num⟩):=by
  apply D.vR.injective;rw[D.vR.apply_symm_apply];apply j8;rw[D.vS]
 rw[e]
lemma Qu (D:kK):xr (ZO D):=by
 rintro⟨⟨e,c⟩,j⟩ ⟨⟨k,b⟩,h⟩ N;have w:=zA jc N;dsimp only[ZO] at w;have h0:=(ZK D ⟨(e,c),j⟩).1;have W:=(ZK D ⟨(k,b),h⟩).1
 have S:e=k:=by
  by_contra hne;have h4:=Jq hne
  have t:Zz e-Zz k=(D.vR.symm ⟨b,ZF D h⟩).1.1 -
   (D.vR.symm ⟨c,ZF D j⟩).1.1:=by
   ext i;have:=zA (fun v:QZ=>v.ofLp i) w;simp only[kz,PiLp.sub_apply] at this ⊢;linarith
  have h3:‖Zz e-Zz k‖<=2:=by{rw[t];exact (j3 _ _).trans (by linarith)};linarith
 subst S;have M:(D.vR.symm ⟨c,ZF D j⟩).1.1=(D.vR.symm ⟨b,ZF D h⟩).1.1:=add_left_cancel w
 have L:(D.vR.symm ⟨c,ZF D j⟩).2.1=
  (D.vR.symm ⟨b,ZF D h⟩).2.1:=by
  rw[(ZK D ⟨(e,c),j⟩).2,(ZK D ⟨(e,b),h⟩).2]
 have R:D.vR.symm ⟨c,ZF D j⟩=D.vR.symm ⟨b,ZF D h⟩:=jb (j8 M) (j8 L);have O:c=b:=zA j9 (D.vR.symm.injective R);exact j8 (jb rfl O)
abbrev X0 (D:kK):Type:=
 kH (φ:=ZO D) (hφ:=Qu D)
abbrev ZV (D:kK):Qd->X0 D:=
 kH.inl (φ:=ZO D) (hφ:=Qu D)
abbrev Qc (D:kK):T×D.W0->X0 D:=
 kH.inr (φ:=ZO D) (hφ:=Qu D)
lemma JT (D:kK)(k:T)(x:ji (0:QZ) 1):let b:jj (0:QZ) (3/2):=
 ⟨x.1,zw.mpr (zL (zv.mp x.2) (by norm_num:(1:E)<3/2))⟩
 Qc D (k,D.vQ (b,⟨0,zQ,by norm_num⟩))=
 ZV D (Zz k+x.1,⟨0,zQ⟩):=by
 intro b;have c:(k,D.vQ (b,⟨0,zQ,by norm_num⟩))∈wG D:=by{change D.vQ _∈D.vP;rw[D.vV];exact⟨x,trivial,rfl⟩};exact (kH.v9 (φ:=ZO D) (hφ:=Qu D) ⟨_,c⟩).trans (zA (ZV D) (yE D k x))
abbrev ZE:Type:=jj (0:QZ) (3/2)×{r:E // 0<=r/\r<1/2}
def Jc:Set ZE:={p | ‖p.1.1‖<=1/\p.2.1=0}
abbrev Jh:Type:=kH (φ:=(j9:Jc->ZE)) (hφ:=ja)
def Qq (D:kK)(k:T):Jh->X0 D:=
 kC
  (xY (fun p:ZE=>ZV D (Zz k+p.1.1,⟨p.2.1,p.2.2.1⟩)) (fun p:ZE=>Qc D (k,D.vQ p)))
  (fun x y h=>by
   cases x with
   | inl p1=>
    cases y with
    | inl p2=>dsimp only[ki,Setoid.r,Km] at h;exact zA (fun p:ZE=>ZV D (Zz k+p.1.1,⟨p.2.1,p.2.2.1⟩)) h
    | inr p2=>
     dsimp only[ki,Setoid.r,Km] at h;rcases h with⟨⟨b,c⟩,rfl⟩;have j:=JT D k ⟨p2.1.1,zv.mpr b⟩
     have i:(⟨p2.1.1,zw.mpr (zL b (by norm_num:(1:E)<3/2))⟩,
      ⟨0,zQ,by norm_num⟩)=p2:=
      jb (j8 rfl) (j8 c.symm)
     have e:(⟨p2.2.1,p2.2.2.1⟩:{r:E // 0<=r})=⟨0,zQ⟩:=j8 c;change ZV D (Zz k+p2.1.1,⟨p2.2.1,p2.2.2.1⟩)=Qc D (k,D.vQ p2);rw[e,<-i];exact j.symm
   | inr p1=>
    cases y with
    | inl p2=>
     dsimp only[ki,Setoid.r,Km] at h;rcases h with⟨⟨b,c⟩,rfl⟩;have j:=JT D k ⟨p1.1.1,zv.mpr b⟩
     have i:(⟨p1.1.1,zw.mpr (zL b (by norm_num:(1:E)<3/2))⟩,
      ⟨0,zQ,by norm_num⟩)=p1:=
      jb (j8 rfl) (j8 c.symm)
     have e:(⟨p1.2.1,p1.2.2.1⟩:{r:E // 0<=r})=⟨0,zQ⟩:=j8 c;change Qc D (k,D.vQ p1)=ZV D (Zz k+p1.1.1,⟨p1.2.1,p1.2.2.1⟩);rw[e,<-i];exact j
    | inr p2=>
     dsimp only[ki,Setoid.r,Km] at h
     exact zA (fun p:ZE=>Qc D (k,D.vQ p)) h)
lemma KP (D:kK)(k:T):zh (Qq D k):=by
 have b:zh D.vQ:=by
  have:D.vQ=j9 ∘ D.vR:=funext fun p=>(D.vS p).symm
  rw[this];exact kE D.vR.continuous
 refine zd _ (Continuous.sumElim ?_ ?_)
 . exact kH.kW.comp
    ((Q.add (kE z7)).prodMk ((kE z6).subtype_mk _))
 {exact kH.kX.comp (Q.prodMk b)}
lemma g8 (D:kK)(k:T):xr (Qq D k):=by
 intro a b w;obtain⟨x,rfl⟩:=jU a;obtain⟨y,rfl⟩:=jU b
 cases x with
 | inl p1=>
  cases y with
  | inl p2=>have i:=kH.kU w;have L:p1.1=p2.1:=j8 (add_left_cancel (zA (jc:Qd->QZ) i));have M:p1.2=p2.2:=j8 (zA (j9:{r:E // 0<=r}->E) (zA (jd:Qd->{r:E // 0<=r}) i));exact zA kH.inl (jb L M)
  | inr p2=>obtain⟨t,v⟩:=(kH.kT (k,D.vQ p2) _).mp w.symm;have c:=ZK D ⟨(k,D.vQ p2),t⟩;have h:D.vR.symm ⟨D.vQ p2,ZF D t⟩=p2:=by{apply D.vR.injective;rw[D.vR.apply_symm_apply];apply j8;rw[D.vS]};rw[h] at c;have L:p2.1=p1.1:=by{have e:=zA jc v;dsimp only[ZO] at e;rw[h] at e;exact j8 (add_left_cancel e)};have M:p2.2=p1.2:=by{have j:=zA j9 (zA jd v);dsimp only[ZO] at j;exact j8 (c.2.trans j)};have N:p2=p1:=jb L M;subst N;exact (kH.v9 (φ:=(j9:Jc->ZE)) (hφ:=ja) ⟨p2,c⟩).symm
 | inr p1=>
  cases y with
  | inl p2=>obtain⟨t,v⟩:=(kH.kT (k,D.vQ p1) _).mp w;have c:=ZK D ⟨(k,D.vQ p1),t⟩;have h:D.vR.symm ⟨D.vQ p1,ZF D t⟩=p1:=by{apply D.vR.injective;rw[D.vR.apply_symm_apply];apply j8;rw[D.vS]};rw[h] at c;have L:p1.1=p2.1:=by{have e:=zA jc v;dsimp only[ZO] at e;rw[h] at e;exact j8 (add_left_cancel e)};have M:p1.2=p2.2:=by{have j:=zA j9 (zA jd v);dsimp only[ZO] at j;exact j8 (c.2.trans j)};have N:p1=p2:=jb L M;subst N;exact kH.v9 (φ:=(j9:Jc->ZE)) (hφ:=ja) ⟨p1,c⟩
  | inr p2=>have i:=kH.kV w;have N:p1=p2:=yD D (zA jd i);exact zA kH.inr N
lemma J0 (D:kK)(k:T):zG (Qq D k):=by
 intro U hU;rw[kH.isOpen_iff] at hU ⊢;rcases hU with⟨he,hd⟩;constructor
 .
  let f1:ZE->Qd:=fun p=>(Zz k+p.1.1,⟨p.2.1,p.2.2.1⟩)
  have O:ZV D ⁻¹' (Qq D k '' U)=f1 '' (kH.inl ⁻¹' U):=by
   ext ⟨x,r⟩;simp only[xB,xA];constructor
   . rintro⟨s,h1,L⟩;obtain⟨y,rfl⟩:=jU s
     cases y with
     | inl p=>have j:=kH.kU L;exact⟨p,h1,j⟩
     | inr p=>obtain⟨c,h⟩:=(kH.kT (k,D.vQ p) (x,r)).mp L;have e:=ZK D ⟨(k,D.vQ p),c⟩;have S:D.vR.symm ⟨D.vQ p,ZF D c⟩=p:=by{apply D.vR.injective;rw[D.vR.apply_symm_apply];apply j8;rw[D.vS]};rw[S] at e;have h5:kH.inr (φ:=(j9:Jc->ZE)) (hφ:=ja) p=kH.inl p:=kH.v9 (φ:=(j9:Jc->ZE)) (hφ:=ja) ⟨p,e⟩;refine⟨p,?_,?_⟩;{change kH.inl p∈U;rwa[<-h5]};{apply jb;{have b:=zA jc h;dsimp only[ZO] at b;rw[S] at b;exact b};{apply j8;have t:=zA j9 (zA jd h);dsimp only[ZO] at t;exact e.2.trans t}}
   {rintro⟨p,h4,h9⟩;exact⟨kH.inl p,h4,zA (ZV D) h9⟩}
  rw[O]
  have R:zG f1:=by
   let hf:jj (0:QZ) (3/2)->QZ:=fun x=>Zz k+x.1;let h8:{r:E // 0<=r/\r<1/2}->{r:E // 0<=r}:=fun r=>⟨r.1,r.2.1⟩;have ha:zG hf:=(Homeomorph.addLeft (Zz k)).isOpenMap.comp kx.isOpenMap_subtype_val
   have hb:zG h8:=by
    intro V hV;rw[qJ] at hV ⊢;rcases hV with⟨W,hW,rfl⟩;refine⟨W ∩ Set.Iio (1/2:E),hW.inter isOpen_Iio,?_⟩;ext ⟨r,hr0⟩;simp only[xB,mem_inter_iff,mem_Iio,xA,h8];constructor;{rintro⟨h2,N⟩;exact⟨⟨r,hr0,N⟩,h2,rfl⟩}
    . rintro⟨⟨r',_,N⟩,h2,hc⟩
      have:r'=r:=zA j9 hc;subst this;exact⟨h2,N⟩
   exact ha.prodMap hb
  exact R _ he
 .
  have O:Qc D ⁻¹' (Qq D k '' U)=({k}:Set T)×ˢ(D.vQ '' (kH.inr ⁻¹' U)):=by
   ext ⟨k',w⟩;simp only[xB,xA,mem_prod,xE];constructor
   . rintro⟨s,h1,L⟩;obtain⟨y,rfl⟩:=jU s
     cases y with
     | inl p=>obtain⟨c,h⟩:=(kH.kT (k',w) _).mp L.symm;have e:=ZK D ⟨(k',w),c⟩;have hk':k'=k:=by{by_contra hne;have hi:=Jq hne;have b:=zA jc h;dsimp only[ZO] at b;have h7:Zz k'-Zz k=p.1.1-(D.vR.symm ⟨w,ZF D c⟩).1.1:=by{ext i;have:=zA (fun v:QZ=>v.ofLp i) b;simp only[kz,PiLp.sub_apply] at this ⊢;linarith};have hg:‖p.1.1‖<3/2:=zw.mp p.1.2;have hh:‖Zz k'-Zz k‖<5/2:=by{rw[h7];exact (j3 _ _).trans_lt (by linarith)};linarith};subst hk';have b:=zA jc h;dsimp only[ZO] at b;have hx:(D.vR.symm ⟨w,ZF D c⟩).1=p.1:=j8 (add_left_cancel b);have hr:(D.vR.symm ⟨w,ZF D c⟩).2=p.2:=by{have t:=zA j9 (zA jd h);dsimp only[ZO] at t;exact j8 (e.2.trans t)};have h0:D.vR.symm ⟨w,ZF D c⟩=p:=jb hx hr;have h6:D.vQ p=w:=by{rw[<-h0,<-D.vS,D.vR.apply_symm_apply]};have h3:p∈Jc:=by{rw[<-h0];exact e};have h5:kH.inr (φ:=(j9:Jc->ZE)) (hφ:=ja) p=kH.inl p:=kH.v9 (φ:=(j9:Jc->ZE)) (hφ:=ja) ⟨p,h3⟩;exact⟨rfl,p,by change kH.inr p∈U;rwa[h5],h6⟩
     | inr p=>have j:=kH.kV L;exact⟨(zA jc j).symm,p,h1,zA jd j⟩
   {rintro⟨rfl,p,h4,rfl⟩;exact⟨kH.inr p,h4,rfl⟩}
  rw[O]
  have M:zG D.vQ:=by
   have:D.vQ=j9 ∘ D.vR:=funext fun p=>(D.vS p).symm
   rw[this];exact D.vU.isOpenMap_subtype_val.comp D.vR.isOpenMap
  exact (qW _).prod (M _ hd)
def Xv (D:kK)(k:T):Jh≃ₜxz (Qq D k):=
 kH.v6 (fun s=>⟨Qq D k s,⟨s,rfl⟩⟩) ((KP D k).subtype_mk _) ⟨fun _ _ h=>g8 D k (zA j9 h),fun⟨_,s,rfl⟩=>⟨s,rfl⟩⟩
  (fun U e=>by
   rw[qJ];refine⟨Qq D k '' U,J0 D k U e,?_⟩;ext ⟨w,hw⟩;simp only[xB,xA];constructor;{rintro⟨s,c,b⟩;exact⟨s,c,j8 b⟩}
   . rintro⟨s,c,b⟩;exact⟨s,c,zA j9 b⟩)
lemma Je (D:kK)(k:T):zD (xz (Qq D k)):=by rw[<-xI];exact J0 D k _ zC
def X6:Set Jh:=(kH.inl '' {p:ZE | ‖p.1.1‖<1}) ∪ (kH.inr '' {p:ZE | ‖p.1.1‖<1})
def QH:Set Jh:=(kH.inl '' {p:ZE | (1/2:E)<‖p.1.1‖}) ∪ (kH.inr '' {p:ZE | (1/2:E)<‖p.1.1‖})
lemma wt:zD X6:=by
 rw[kH.isOpen_iff];have h:zD {p:ZE | ‖p.1.1‖<1}:=zB (z8.comp (kE z7)) Q;constructor
 . have:kH.inl ⁻¹' X6={p:ZE | ‖p.1.1‖<1}:=by
    ext p;simp only[X6,xB,xF,xA,xC];constructor;{rintro (⟨q,c,b⟩ | ⟨q,c,b⟩);{rw[<-kH.kU b];exact c};{obtain⟨_,rfl⟩:=(kH.kT q p).mp b;exact c}};{intro e;exact xO ⟨p,e,rfl⟩}
   rw[this];exact h
 . have:kH.inr ⁻¹' X6={p:ZE | ‖p.1.1‖<1}:=by
    ext p;simp only[X6,xB,xF,xA,xC];constructor;{rintro (⟨q,c,b⟩ | ⟨q,c,b⟩);{obtain⟨_,rfl⟩:=(kH.kT p q).mp b.symm;exact c};{rw[<-kH.kV b];exact c}};{intro e;exact xP ⟨p,e,rfl⟩}
   rw[this];exact h
lemma V6:zD QH:=by
 rw[kH.isOpen_iff];have h:zD {p:ZE | (1/2:E)<‖p.1.1‖}:=zB Q (z8.comp (kE z7));constructor
 . have:kH.inl ⁻¹' QH={p:ZE | (1/2:E)<‖p.1.1‖}:=by
    ext p;simp only[QH,xB,xF,xA,xC];constructor;{rintro (⟨q,c,b⟩ | ⟨q,c,b⟩);{rw[<-kH.kU b];exact c};{obtain⟨_,rfl⟩:=(kH.kT q p).mp b;exact c}};{intro e;exact xO ⟨p,e,rfl⟩}
   rw[this];exact h
 . have:kH.inr ⁻¹' QH={p:ZE | (1/2:E)<‖p.1.1‖}:=by
    ext p;simp only[QH,xB,xF,xA,xC];constructor;{rintro (⟨q,c,b⟩ | ⟨q,c,b⟩);{obtain⟨_,rfl⟩:=(kH.kT p q).mp b.symm;exact c};{rw[<-kH.kV b];exact c}};{intro e;exact xP ⟨p,e,rfl⟩}
   rw[this];exact h
def Kq:Jh->QZ×E:=
 kC (xY (fun p:ZE=>(p.1.1,p.2.1)) (fun p:ZE=>(p.1.1,-p.2.1)))
  (fun x y h=>by
   cases x <;> cases y <;> dsimp only[ki,Setoid.r,Km] at h;{exact zA (fun p:ZE=>(p.1.1,p.2.1)) h};{rcases h with⟨⟨_,b⟩,rfl⟩;simp[b]};{rcases h with⟨⟨_,b⟩,rfl⟩;simp[b]}
   . exact zA (fun p:ZE=>(p.1.1,-p.2.1)) h)
lemma Va:zh Kq:=
 zd _
  (((kE z7).prodMk (kE z6)).sumElim ((kE z7).prodMk (kE z6).neg))
def JP (q:jj (0:QZ) 1×xK (-1/2:E) (1/2)):ZE:=
 (⟨q.1.1,zw.mpr (zO (zw.mp q.1.2) (by norm_num))⟩,
  ⟨|q.2.1|,qr _,qC.mpr ⟨by linarith[q.2.2.1],q.2.2.2⟩⟩)
def JF:(jj (0:QZ) 1×xK (-1/2:E) (1/2))->Jh:=fun q=>
 if 0<=q.2.1 then kH.inl (JP q) else kH.inr (JP q)
lemma wA:zh JF:=by
 unfold JF;have e:zh JP:=((kE z7).subtype_mk _).prodMk (((kE z6).abs).subtype_mk _)
 refine kh (kH.kW.comp e) (kH.kX.comp e)
  Q (kE z6) ?_
 intro q h;have c:q.2.1=0:=h.symm
 have b:JP q∈Jc:=
  ⟨(zw.mp q.1.2).le,by change |q.2.1|=0;simp[c]⟩
 exact (kH.v9 (φ:=(j9:Jc->ZE)) (hφ:=ja) ⟨JP q,b⟩).symm
lemma VJ (p:ZE):Kq (kH.inl p)=(p.1.1,p.2.1):=rfl
lemma VI (p:ZE):Kq (kH.inr p)=(p.1.1,-p.2.1):=rfl
def Ka (s:X6):jj (0:QZ) 1×xK (-1/2:E) (1/2):=
 ⟨⟨(Kq s.1).1,by
  rcases s.2 with⟨p,c,b⟩ | ⟨p,c,b⟩;{rw[<-b,VJ];exact zw.mpr c}
  . rw[<-b,VI];exact zw.mpr c⟩,
  ⟨(Kq s.1).2,by
   rcases s.2 with⟨p,_,b⟩ | ⟨p,_,b⟩;{rw[<-b,VJ];exact⟨by linarith[p.2.2.1],p.2.2.2⟩}
   . rw[<-b,VI];exact⟨by linarith[p.2.2.2],by linarith[p.2.2.1]⟩⟩⟩
lemma gk (p:ZE)(c:‖p.1.1‖<1)(b:kH.inl p∈X6):Ka ⟨kH.inl p,b⟩=(⟨p.1.1,zw.mpr c⟩,⟨p.2.1,⟨by linarith[p.2.2.1],p.2.2.2⟩⟩):=
 jb (j8 rfl) (j8 rfl)
lemma gj (p:ZE)(c:‖p.1.1‖<1)(b:kH.inr p∈X6):Ka ⟨kH.inr p,b⟩=(⟨p.1.1,zw.mpr c⟩,⟨-p.2.1,⟨by linarith[p.2.2.2],by linarith[p.2.2.1]⟩⟩):=
 jb (j8 rfl) (j8 rfl)
def gU:X6≃ₜ(jj (0:QZ) 1×xK (-1/2:E) (1/2)) where
 toFun:=Ka
 invFun q:=⟨JF q,by
  unfold JF;split_ifs;{exact xO ⟨JP q,zw.mp q.1.2,rfl⟩}
  . exact xP ⟨JP q,zw.mp q.1.2,rfl⟩⟩
 left_inv:=fun s=>by
  apply j8;change JF (Ka s)=s.1;rcases s.2 with⟨p,c,b⟩ | ⟨p,c,b⟩;{have hs':s=⟨kH.inl p,b ▸ s.2⟩:=j8 b.symm;have j:Ka s=(⟨p.1.1,zw.mpr c⟩,⟨p.2.1,⟨by linarith[p.2.2.1],p.2.2.2⟩⟩):=by{rw[hs'];exact gk p c _};rw[j,<-b];unfold JF;dsimp only;rw[zX p.2.2.1];congr 1;exact jb (j8 rfl) (j8 (qE p.2.2.1))}
  . have hs':s=⟨kH.inr p,b ▸ s.2⟩:=j8 b.symm;have j:Ka s=(⟨p.1.1,zw.mpr c⟩,⟨-p.2.1,⟨by linarith[p.2.2.2],by linarith[p.2.2.1]⟩⟩):=by{rw[hs'];exact gj p c _};rw[j,<-b];unfold JF;dsimp only;by_cases i:0<=-p.2.1
    . rw[zX i];have e:p.2.1=0:=zJ (by linarith) p.2.2.1
      have h:JP (⟨p.1.1,zw.mpr c⟩,
       ⟨-p.2.1,⟨by linarith[p.2.2.2],by linarith[p.2.2.1]⟩⟩)=p:=
       jb (j8 rfl) (j8 (by change |-p.2.1|=p.2.1;simp[e]))
      rw[h];exact (kH.v9 (φ:=(j9:Jc->ZE)) (hφ:=ja) ⟨p,⟨c.le,e⟩⟩).symm
    {rw[zY i];congr 1;exact jb (j8 rfl) (j8 (by change |-p.2.1|=p.2.1;rw[abs_neg,qE p.2.2.1]))}
 right_inv:=fun⟨⟨x,hx⟩,⟨r,hr1,hr2⟩⟩=>by{apply jb;{apply j8;change (Kq (JF _)).1=x;unfold JF;dsimp only;split_ifs <;> rfl};{apply j8;change (Kq (JF _)).2=r;unfold JF;dsimp only;by_cases e:0<=r;{rw[zX e,VJ];exact qE e};{rw[zY e,VI];change -|r|=r;rw[qG (qu e),neg_neg]}}}
 continuous_toFun:=((kG (Va.comp J)).subtype_mk _).prodMk ((kF (Va.comp J)).subtype_mk _)
 continuous_invFun:=zc.mpr wA
def J4:Set QI:=
 {q | |q.1^2-q.2.1^2|<1/2/\2*|q.1| * q.2.1<1/2}
def Jn:Jh->S2:=
 kC (xY (fun p:ZE=>ZP p.1.1) (fun p:ZE=>ZP p.1.1))
  (fun x y h=>by
   cases x <;> cases y <;> dsimp only[ki,Setoid.r,Km] at h;{exact zA (fun p:ZE=>ZP p.1.1) h};{rcases h with⟨_,rfl⟩;rfl};{rcases h with⟨_,rfl⟩;rfl}
   . exact zA (fun p:ZE=>ZP p.1.1) h)
def JU:Jh->QI:=
 kC
  (xY (fun p:ZE=>QC (‖p.1.1‖-1,⟨p.2.1,p.2.2.1⟩)) (fun p:ZE=>Qw (‖p.1.1‖-1,⟨p.2.1,p.2.2.1⟩)))
  (fun x y h=>by
   cases x <;> cases y <;> dsimp only[ki,Setoid.r,Km] at h;{exact zA (fun p:ZE=>QC (‖p.1.1‖-1,⟨p.2.1,p.2.2.1⟩)) h};{rcases h with⟨⟨c,b⟩,rfl⟩;exact (KM ⟨(‖_‖-1,⟨_,_⟩),⟨by linarith,b⟩⟩).symm};{rcases h with⟨⟨c,b⟩,rfl⟩;exact KM ⟨(‖_‖-1,⟨_,_⟩),⟨by linarith,b⟩⟩}
   . exact zA (fun p:ZE=>Qw (‖p.1.1‖-1,⟨p.2.1,p.2.2.1⟩)) h)
lemma gh (p:ZE):Jn (kH.inl p)=ZP p.1.1:=rfl
lemma gg (p:ZE):Jn (kH.inr p)=ZP p.1.1:=rfl
lemma wx (p:ZE):JU (kH.inl p)=QC (‖p.1.1‖-1,⟨p.2.1,p.2.2.1⟩):=rfl
lemma ww (p:ZE):JU (kH.inr p)=Qw (‖p.1.1‖-1,⟨p.2.1,p.2.2.1⟩):=rfl
lemma wi:zh (fun s:QH=>Jn s.1):=by
 have w:zi (fun p:ZE=>ZP p.1.1) {p:ZE | (1/2:E)<‖p.1.1‖}:=Qk (kE z7).continuousOn
  (fun p j=>zO (by norm_num) j)
 have i:zh (fun x:(kH.mk (φ:=(j9:Jc->ZE))
  (hφ:=ja) ⁻¹' QH)=>Jn (kH.mk x.1)):=by
  have t:(fun x:(kH.mk (φ:=(j9:Jc->ZE)) (hφ:=ja) ⁻¹' QH)=>Jn (kH.mk x.1))=
   (xY (fun p':ZE=>ZP p'.1.1) (fun p':ZE=>ZP p'.1.1)) ∘ j9:=by
   funext ⟨x,_⟩;cases x <;> rfl
  rw[t,zf];rintro⟨x,v⟩
  cases x with
  | inl p=>have j:(1/2:E)<‖p.1.1‖:=by{rcases v with⟨q,h,b⟩ | ⟨q,h,b⟩;{rw[<-kH.kU b];exact h};{obtain⟨_,rfl⟩:=(kH.kT q p).mp b;exact h}};have e:ContinuousAt (fun p':ZE=>ZP p'.1.1) p:=w.continuousAt ((zB Q (z8.comp (kE z7))).mem_nhds j);have c:ContinuousAt (xY (fun p':ZE=>ZP p'.1.1) (fun p':ZE=>ZP p'.1.1)) (Sum.inl p):=by{rw[ContinuousAt,nhds_inl,Filter.tendsto_map'_iff];exact e};exact ContinuousAt.comp (g:=xY (fun p':ZE=>ZP p'.1.1) (fun p':ZE=>ZP p'.1.1)) (f:=j9) c J.continuousAt
  | inr p=>have j:(1/2:E)<‖p.1.1‖:=by{rcases v with⟨q,h,b⟩ | ⟨q,h,b⟩;{obtain⟨_,rfl⟩:=(kH.kT p q).mp b.symm;exact h};{rw[<-kH.kV b];exact h}};have e:ContinuousAt (fun p':ZE=>ZP p'.1.1) p:=w.continuousAt ((zB Q (z8.comp (kE z7))).mem_nhds j);have c:ContinuousAt (xY (fun p':ZE=>ZP p'.1.1) (fun p':ZE=>ZP p'.1.1)) (Sum.inr p):=by{rw[ContinuousAt,nhds_inr,Filter.tendsto_map'_iff];exact e};exact ContinuousAt.comp (g:=xY (fun p':ZE=>ZP p'.1.1) (fun p':ZE=>ZP p'.1.1)) (f:=j9) c J.continuousAt
 have k:ke (fun x:(kH.mk (φ:=(j9:Jc->ZE)) (hφ:=ja) ⁻¹' QH)=>(⟨kH.mk x.1,x.2⟩:QH)):=kH.isQuotientMap_mk.restrictPreimage_isOpen V6;exact k.continuous_iff.mpr i
lemma wz:zh JU:=by have b:zh (fun p:ZE=>((‖p.1.1‖-1,⟨p.2.1,p.2.2.1⟩):QI)):=((z8.comp (kE z7)).sub Q).prodMk ((kE z6).subtype_mk _);have c:zh (fun p:QI=>jI (p.1^2+p.2.1^2)):=((z7.pow 2).add ((kE z6).pow 2)).sqrt;have e:zh QC:=(((c.add z7).div_const 2).sqrt).prodMk ((((c.sub z7).div_const 2).sqrt).subtype_mk _);have h:zh Qw:=((((c.add z7).div_const 2).sqrt).neg).prodMk ((((c.sub z7).div_const 2).sqrt).subtype_mk _);exact zd _ ((e.comp b).sumElim (h.comp b))
lemma Vp (s:QH):JU s.1∈J4:=by
 rcases s with⟨s,w⟩;rcases w with⟨p,j,rfl⟩ | ⟨p,j,rfl⟩
 . change QC (‖p.1.1‖-1,⟨p.2.1,p.2.2.1⟩)∈J4;have i:(1/2:E)<‖p.1.1‖:=j;have h:‖p.1.1‖<3/2:=zw.mp p.1.2;set a:=‖p.1.1‖-1;set r:=p.2.1;have v:|a|<1/2:=qC.mpr ⟨by linarith,by linarith⟩;have L:r<1/2:=p.2.2.2;have D:=jD (by nlinarith:0<=a^2+r^2);have t:=Ja a r;have b:0<=(jI (a^2+r^2)+a)/2:=by{linarith[neg_abs_le a]};have e:0<=(jI (a^2+r^2)-a)/2:=by linarith[le_abs_self a]
   change |jI ((jI (a^2+r^2)+a)/2)^2 -
    jI ((jI (a^2+r^2)-a)/2)^2|<1/2/\
    2*|jI ((jI (a^2+r^2)+a)/2)| *jI ((jI (a^2+r^2)-a)/2)<1/2
   rw[jD b,jD e,qE (jF _)];have c:(jI (a^2+r^2)+a)/2-(jI (a^2+r^2)-a)/2=a:=by ring
   have k:jI ((jI (a^2+r^2)+a)/2)*jI ((jI (a^2+r^2)-a)/2)=r/2:=by
    rw[<-k4 b]
    have:(jI (a^2+r^2)+a)/2*((jI (a^2+r^2)-a)/2)=(r/2)^2:=by nlinarith
    rw[this,xZ (by linarith[p.2.2.1])]
   exact⟨by rw[c];exact v,by linarith⟩
 . change Qw (‖p.1.1‖-1,⟨p.2.1,p.2.2.1⟩)∈J4;have i:(1/2:E)<‖p.1.1‖:=j;have h:‖p.1.1‖<3/2:=zw.mp p.1.2;set a:=‖p.1.1‖-1;set r:=p.2.1;have v:|a|<1/2:=qC.mpr ⟨by linarith,by linarith⟩;have L:r<1/2:=p.2.2.2;have D:=jD (by nlinarith:0<=a^2+r^2);have t:=Ja a r;have b:0<=(jI (a^2+r^2)+a)/2:=by{linarith[neg_abs_le a]};have e:0<=(jI (a^2+r^2)-a)/2:=by linarith[le_abs_self a]
   change |(-jI ((jI (a^2+r^2)+a)/2))^2 -
    jI ((jI (a^2+r^2)-a)/2)^2|<1/2/\
    2*|-jI ((jI (a^2+r^2)+a)/2)| *jI ((jI (a^2+r^2)-a)/2)<1/2
   rw[neg_sq,jD b,jD e,abs_neg,qE (jF _)];have c:(jI (a^2+r^2)+a)/2-(jI (a^2+r^2)-a)/2=a:=by ring
   have k:jI ((jI (a^2+r^2)+a)/2)*jI ((jI (a^2+r^2)-a)/2)=r/2:=by
    rw[<-k4 b]
    have:(jI (a^2+r^2)+a)/2*((jI (a^2+r^2)-a)/2)=(r/2)^2:=by nlinarith
    rw[this,xZ (by linarith[p.2.2.1])]
   exact⟨by rw[c];exact v,by linarith⟩
def QL (p:S2×J4):ZE:=
 let b:E:=1+(p.2.1.1^2-p.2.1.2.1^2)
 (⟨b•p.1.1,by
  have e:(1/2:E)<b:=by{have:=(qC.mp p.2.2.1).1;dsimp only[b];linarith};have c:b<3/2:=by have:=(qC.mp p.2.2.1).2;dsimp only[b];linarith
  rw[zw,q9,jA (by linarith),zu.mp p.1.2,mul_one];exact c⟩,
  ⟨2*|p.2.1.1| * p.2.1.2.1,JB p.2.1.1 p.2.1.2.2,p.2.2.2⟩)
def J9 (p:S2×J4):Jh:=
 if 0<=p.2.1.1 then kH.inl (QL p) else kH.inr (QL p)
lemma wj:zh J9:=by
 unfold J9
 have e:zh (fun p:S2×J4=>1+(p.2.1.1^2-p.2.1.2.1^2)):=
  Q.add (((kG (kE z6)).pow 2).sub ((kE (kF (kE z6))).pow 2))
 have b:zh QL:=((e.smul (kE z7)).subtype_mk _).prodMk
  (((Q.mul (kG (kE z6)).abs).mul (kE (kF (kE z6)))).subtype_mk _)
 refine kh (kH.kW.comp b) (kH.kX.comp b)
  Q (kG (kE z6)) ?_
 intro ⟨u,q⟩ hq;have c:q.1.1=0:=hq.symm;have h:QL (u,q)∈Jc:=by{refine⟨?_,?_⟩;{change ‖(1+(q.1.1^2-q.1.2.1^2))•u.1‖<=1;rw[q9,jA (by have:=(qC.mp q.2.1).1;linarith),zu.mp u.2,mul_one,c];nlinarith};{change 2*|q.1.1| * q.1.2.1=0;simp[c]}};exact (kH.v9 (φ:=(j9:Jc->ZE)) (hφ:=ja) ⟨QL (u,q),h⟩).symm
lemma wc (p:S2×J4):J9 p∈QH:=by rcases p with⟨u,q⟩;have b:(1/2:E)<1+(q.1.1^2-q.1.2.1^2):=by{have:=(qC.mp q.2.1).1;linarith};have c:‖(QL (u,q)).1.1‖=1+(q.1.1^2-q.1.2.1^2):=by{change ‖(1+(q.1.1^2-q.1.2.1^2))•u.1‖=_;rw[q9,jA (by linarith),zu.mp u.2,mul_one]};unfold J9;split_ifs;{exact xO ⟨QL (u,q),by change (1/2:E)<‖_‖;rw[c];exact b,rfl⟩};{exact xP ⟨QL (u,q),by change (1/2:E)<‖_‖;rw[c];exact b,rfl⟩}
def QW:QH≃ₜ(S2×J4) where
 toFun s:=(Jn s.1,⟨JU s.1,Vp s⟩)
 invFun p:=⟨J9 p,wc p⟩
 left_inv:=fun⟨s,hs⟩=>by
  apply j8;rcases hs with⟨p,v,rfl⟩ | ⟨p,v,rfl⟩
  . have D:(1/2:E)<‖p.1.1‖:=v;change J9 (Jn (kH.inl p),⟨JU (kH.inl p),_⟩)=kH.inl p;have e:∀hq1 b,(Jn (kH.inl p),(⟨JU (kH.inl p),hq1⟩:J4))=(ZP p.1.1,⟨QC (‖p.1.1‖-1,⟨p.2.1,p.2.2.1⟩),b⟩):=fun _ _=>jb (gh p) (j8 (wx p));have b:QC (‖p.1.1‖-1,⟨p.2.1,p.2.2.1⟩)∈J4:=by{rw[<-wx];exact Vp ⟨kH.inl p,xO ⟨p,v,rfl⟩⟩};rw[e _ b];dsimp only[J9,QC];set a:=‖p.1.1‖-1;set r:=p.2.1;set R:=jI (a^2+r^2);have W:=Ja a r;have i:0<=(R+a)/2:=by{linarith[neg_abs_le a]};have w:0<=(R-a)/2:=by{linarith[le_abs_self a]};have S:R^2=a^2+r^2:=jD (by nlinarith);rw[zX (jF _)];congr 1;apply jb
    . apply j8;change (1+(jI ((R+a)/2)^2-jI ((R-a)/2)^2))•(ZP p.1.1).1=p.1.1;rw[jD i,jD w];have j:1+((R+a)/2-(R-a)/2)=‖p.1.1‖:=by dsimp only[a];ring
      rw[j,QP (qp.mp (by linarith)),smul_smul,
       qc (by linarith),qb]
    . apply j8;change 2*|jI ((R+a)/2)| * jI ((R-a)/2)=r;rw[qE (jF _)]
      have O:jI ((R+a)/2)*jI ((R-a)/2)=r/2:=by
       rw[<-k4 i]
       have:(R+a)/2*((R-a)/2)=(r/2)^2:=by nlinarith
       rw[this,xZ (by linarith[p.2.2.1])]
      linarith
  . have D:(1/2:E)<‖p.1.1‖:=v;change J9 (Jn (kH.inr p),⟨JU (kH.inr p),_⟩)=kH.inr p;have e:∀hq1 b,(Jn (kH.inr p),(⟨JU (kH.inr p),hq1⟩:J4))=(ZP p.1.1,⟨Qw (‖p.1.1‖-1,⟨p.2.1,p.2.2.1⟩),b⟩):=fun _ _=>jb (gg p) (j8 (ww p));have b:Qw (‖p.1.1‖-1,⟨p.2.1,p.2.2.1⟩)∈J4:=by{rw[<-ww];exact Vp ⟨kH.inr p,xP ⟨p,v,rfl⟩⟩};rw[e _ b];dsimp only[J9];set a:=‖p.1.1‖-1;set r:=p.2.1;set R:=jI (a^2+r^2);have W:=Ja a r;have i:0<=(R+a)/2:=by{linarith[neg_abs_le a]};have w:0<=(R-a)/2:=by{linarith[le_abs_self a]};have S:R^2=a^2+r^2:=jD (by nlinarith)
    have t:QL (ZP p.1.1,⟨Qw (a,⟨r,p.2.2.1⟩),b⟩)=p:=by
     apply jb
     . apply j8;change (1+((-jI ((R+a)/2))^2-jI ((R-a)/2)^2))•(ZP p.1.1).1=p.1.1;rw[neg_sq,jD i,jD w];have j:1+((R+a)/2-(R-a)/2)=‖p.1.1‖:=by dsimp only[a];ring
       rw[j,QP (qp.mp (by linarith)),smul_smul,
        qc (by linarith),qb]
     . apply j8;change 2*|-jI ((R+a)/2)| * jI ((R-a)/2)=r;rw[abs_neg,qE (jF _)]
       have O:jI ((R+a)/2)*jI ((R-a)/2)=r/2:=by
        rw[<-k4 i]
        have:(R+a)/2*((R-a)/2)=(r/2)^2:=by nlinarith
        rw[this,xZ (by linarith[p.2.2.1])]
       linarith
    by_cases h0:0<=(Qw (a,⟨r,p.2.2.1⟩)).1
    . rw[zX h0,t];change 0<=-jI ((R+a)/2) at h0;have N:jI ((R+a)/2)=0:=zJ (by linarith) (jF _);have h5:(R+a)/2=0:=(Real.sqrt_eq_zero i).mp N;have h7:R=-a:=by{linarith};have L:a<=0:=by{have:=jF (a^2+r^2);linarith};have h4:r=0:=by nlinarith
      exact (kH.v9 (φ:=(j9:Jc->ZE)) (hφ:=ja)
       ⟨p,⟨by dsimp only[a] at L;linarith,h4⟩⟩).symm
    {rw[zY h0,t]}
 right_inv:=fun⟨u,⟨⟨u0,⟨v0,hv0⟩⟩,hq1,b⟩⟩=>by{have c:0<1+(u0^2-v0^2):=by{have:=(qC.mp hq1).1;linarith};have h:‖(1+(u0^2-v0^2))•u.1‖-1=u0^2-v0^2:=by{rw[q9,jA c.le,zu.mp u.2,mul_one];ring};have M:jI ((u0^2-v0^2)^2+(2*|u0| * v0)^2)=u0^2+v0^2:=by{have h6:|u0|^2=u0^2:=qn u0;have h3:(u0^2-v0^2)^2+(2*|u0| * v0)^2=(u0^2+v0^2)^2:=by{nlinarith};rw[h3,xZ (by nlinarith)]};apply jb;{change Jn (J9 (u,⟨(u0,⟨v0,hv0⟩),hq1,b⟩))=u;dsimp only[J9];split_ifs;{exact ZW c u};{exact ZW c u}};{apply j8;change JU (J9 (u,⟨(u0,⟨v0,hv0⟩),hq1,b⟩))=(u0,⟨v0,hv0⟩);dsimp only[J9];by_cases k:0<=u0;{rw[zX k];change QC _=_;apply jb;{dsimp only[QC,QL];rw[h,M];have j:(u0^2+v0^2+(u0^2-v0^2))/2=u0^2:=by{ring};rw[j,xZ k]};{apply j8;dsimp only[QC,QL];rw[h,M];have h2:(u0^2+v0^2-(u0^2-v0^2))/2=v0^2:=by{ring};rw[h2,xZ hv0]}};{rw[zY k];change Qw _=_;have hu0':u0<=0:=le_of_not_ge k;apply jb;{dsimp only[Qw,QL];rw[h,M];have j:(u0^2+v0^2+(u0^2-v0^2))/2=u0^2:=by{ring};rw[j,jC,qH hu0',neg_neg]};{apply j8;dsimp only[Qw,QL];rw[h,M];have h2:(u0^2+v0^2-(u0^2-v0^2))/2=v0^2:=by{ring};rw[h2,xZ hv0]}}}}
 continuous_toFun:=wi.prodMk ((wz.comp J).subtype_mk _)
 continuous_invFun:=wj.subtype_mk wc
lemma gJ (p:ZE)(h:kH.inl p∈QH):(QW ⟨kH.inl p,h⟩).1=ZP p.1.1:=rfl
lemma yl (p:ZE)(h:kH.inl p∈QH):(QW ⟨kH.inl p,h⟩).2.1=QC (‖p.1.1‖-1,⟨p.2.1,p.2.2.1⟩):=rfl
lemma yk (p:ZE)(h:kH.inr p∈QH):(QW ⟨kH.inr p,h⟩).2.1=Qw (‖p.1.1‖-1,⟨p.2.1,p.2.2.1⟩):=rfl
lemma g3:zs Jh:=by
 have b:zE Jc:=(zz (z8.comp (kE z7)) Q).inter (isClosed_eq (kE z6) Q)
 exact kH.v8 b J fun K c=>by
  have:j9 '' (j9 ⁻¹' K:Set Jc)=K ∩ Jc:=by{ext x;simp[and_comm]}
  rw[this];exact c.inter b
lemma w5:zm Jh:=by
 have e:∀s:Jh,s∈X6\/s∈QH:=fun s=>by
  obtain⟨x,rfl⟩:=jU s
  cases x with
  | inl p=>by_cases h:‖p.1.1‖<1;{exact xO (xO ⟨p,h,rfl⟩)};{exact xP (xO ⟨p,by change (1/2:E)<‖p.1.1‖;linarith[qw.mp h],rfl⟩)}
  | inr p=>by_cases h:‖p.1.1‖<1;{exact xO (xP ⟨p,h,rfl⟩)};{exact xP (xP ⟨p,by change (1/2:E)<‖p.1.1‖;linarith[qw.mp h],rfl⟩)}
 have c:zm X6:=gU.isInducing.secondCountableTopology;have b:zm QH:=QW.isInducing.secondCountableTopology;let f:Fin 2->Set Jh:=![X6,QH]
 refine Jg f
  (fun i=>by fin_cases i;exact wt;exact V6)
  (fun s=>by rcases e s with h | h;exact⟨0,h⟩;exact⟨1,h⟩)
  (fun i=>by fin_cases i;exact c;exact b)
def K9 (D:kK)(w:X0 D):Prop:=(∃p:Qd,w=ZV D p/\p.2.1=0/\∀k:T,1<=‖p.1-Zz k‖)\/(∃(k:T) (w0:D.W0),w=Qc D (k,w0)/\D.Z0 w0/\w0∉D.vP)
lemma Xr:zD {p:Qd | ∀k:T,1<‖p.1-Zz k‖\/0<p.2.1}:=by
 rw[zy];intro ⟨x,r⟩ h;by_cases D:0<r.1;{exact kf ((zB Q (kE z6)).mem_nhds D) (fun _ j _=>xP j)}
 . have v:∀k:T,1<‖x-Zz k‖:=fun k=>(h k).resolve_right D;by_cases c:∃b:T,‖x-Zz b‖<2
   . rcases c with⟨b,e⟩;have w:zD {p:Qd | 1<‖p.1-Zz b‖/\‖p.1-Zz b‖<2}:=(zB Q ((z7.sub Q).norm)).inter (zB ((z7.sub Q).norm) Q);refine kf (w.mem_nhds ⟨v b,e⟩) ?_;intro ⟨y,ry⟩ ⟨h1,h2⟩ k
     left
     by_cases i:k=b;{rwa[i]}
     . have L:=Jq i
       have t:‖Zz k-Zz b‖<=‖y-Zz k‖+‖y-Zz b‖:=by
        have:Zz k-Zz b=(y-Zz b)-(y-Zz k):=by abel
        rw[this];exact (j3 _ _).trans (by rw[j0])
       linarith
   . push Not at c;have w:zD {p:Qd | ‖p.1-x‖<1/2}:=zB ((z7.sub Q).norm) Q;refine kf (w.mem_nhds (by simp)) ?_;intro ⟨y,ry⟩ j k;change ‖y-x‖<1/2 at j
     left
     have L:=c k
     have t:‖x-Zz k‖<=‖y-Zz k‖+‖y-x‖:=by
      have:x-Zz k=(y-Zz k)-(y-x):=by abel
      rw[this];exact (j3 _ _).trans (by rw[j0])
     linarith
def XT (D:kK):Set (X0 D):=
 ZV D '' {p:Qd | ∀k:T,1<‖p.1-Zz k‖\/0<p.2.1}
def KY (D:kK)(k:T):Set (X0 D):=
 Qc D '' (({k}:Set T)×ˢD.vPᶜ)
lemma XM (D:kK):zD (XT D):=by refine kH.kY Xr ?_;rintro⟨⟨k,w⟩,h⟩ e;have i:=e k;rcases i with b | c;{have j:=(ZK D ⟨(k,w),h⟩).1;dsimp only[ZO] at b;rw[qm] at b;linarith};{exact lt_irrefl (0:E) c}
lemma Xl (D:kK)(k:T):zD (KY D k):=by refine kH.kZ ((qW _).prod (Xo D).isOpen_compl) ?_;rintro⟨e,w⟩ ⟨_,c⟩ b;exact c b
lemma Kc {X Y:Type*}[zl X][zl Y][zs Y](e:X≃ₜY):zs X:=
 ⟨fun _ _ h=>by
  obtain⟨u,v,j,i,c,b,k⟩:=t2_separation (e.injective.ne h)
  exact⟨e ⁻¹' u,e ⁻¹' v,j.preimage e.continuous,i.preimage e.continuous,c,b,k.preimage e⟩⟩
lemma g4 (D:kK):zs (X0 D):=by
 refine⟨fun x y hL=>?_⟩
 have L:∀{U:Set (X0 D)},zD U->zs U->x∈U->y∈U->
  ∃u v:Set (X0 D),zD u/\zD v/\x∈u/\y∈v/\Disjoint u v:=by
  intro U hU hR hx hy;have hi:(⟨x,hx⟩:U)≠⟨y,hy⟩:=fun h=>hL (zA j9 h);obtain⟨u0,v0,hN,hM,hI,hH,hC⟩:=@t2_separation U _ hR ⟨x,hx⟩ ⟨y,hy⟩ hi;refine⟨j9 '' u0,j9 '' v0,hU.isOpenMap_subtype_val _ hN,hU.isOpenMap_subtype_val _ hM,⟨⟨x,hx⟩,hI,rfl⟩,⟨⟨y,hy⟩,hH,rfl⟩,?_⟩;rw[xH];rintro _ ⟨a,ha,rfl⟩ ⟨b,hb,hQ⟩;exact xH.mp hC ha (j8 hQ ▸ hb)
 have hz:zs (XT D):=by
  let e:=kH.v4 (φ:=ZO D) (hφ:=Qu D)
   Xr (fun⟨⟨k,w⟩,hw⟩ h4=>by
    rcases h4 k with hF | hJ;{have hP:=(ZK D ⟨(k,w),hw⟩).1;dsimp only[ZO] at hF;rw[qm] at hF;linarith}
    . exact lt_irrefl (0:E) hJ)
  exact Kc e.symm
 have hv:∀k,zs (KY D k):=fun k=>by
  let e:=kH.v5 (φ:=ZO D) (hφ:=Qu D)
   ((qW ({k}:Set T)).prod (Xo D).isOpen_compl)
   (fun _ h1 h2=>h1.2 h2)
  exact Kc e.symm
 have W:∀k,zs (xz (Qq D k)):=fun k=>by
  haveI:zs Jh:=g3
  exact Kc (Xv D k).symm
 let c:Set Jh:=(kH.inl '' {p:ZE | ‖p.1.1‖<5/4/\p.2.1<1/4}) ∪
  (kH.inr '' {p:ZE | ‖p.1.1‖<5/4/\p.2.1<1/4})
 have j:zD c:=by
  rw[kH.isOpen_iff];have hO:zD {p:ZE | ‖p.1.1‖<5/4/\p.2.1<1/4}:=(zB (z8.comp (kE z7)) Q).inter (zB (kE z6) Q);constructor
  . have:kH.inl ⁻¹' c={p:ZE | ‖p.1.1‖<5/4/\p.2.1<1/4}:=by
     ext p;simp only[c,xB,xF,xA,xC];constructor;{rintro (⟨q,hq,h3⟩ | ⟨q,hq,h3⟩);{rw[<-kH.kU h3];exact hq};{obtain⟨_,rfl⟩:=(kH.kT q p).mp h3;exact hq}};{intro t;exact xO ⟨p,t,rfl⟩}
    rw[this];exact hO
  . have:kH.inr ⁻¹' c={p:ZE | ‖p.1.1‖<5/4/\p.2.1<1/4}:=by
     ext p;simp only[c,xB,xF,xA,xC];constructor;{rintro (⟨q,hq,h3⟩ | ⟨q,hq,h3⟩);{obtain⟨_,rfl⟩:=(kH.kT p q).mp h3.symm;exact hq};{rw[<-kH.kV h3];exact hq}};{intro t;exact xP ⟨p,t,rfl⟩}
    rw[this];exact hO
 have R:∀k:T,zE (Qq D k '' ((kH.inl '' {p:ZE | ‖p.1.1‖<=5/4/\p.2.1<=1/4}) ∪
  (kH.inr '' {p:ZE | ‖p.1.1‖<=5/4/\p.2.1<=1/4}))):=fun k=>by
  let K:Set Jh:=(kH.inl '' {p:ZE | ‖p.1.1‖<=5/4/\p.2.1<=1/4}) ∪
   (kH.inr '' {p:ZE | ‖p.1.1‖<=5/4/\p.2.1<=1/4})
  rw[kH.isClosed_iff];constructor
  .
   have hk:ZV D ⁻¹' (Qq D k '' K)={p:Qd | ‖p.1-Zz k‖<=5/4/\p.2.1<=1/4}:=by
    ext ⟨v,r⟩;simp only[xB,xA,xC];constructor;{rintro⟨s,(⟨p,t,rfl⟩ | ⟨p,t,rfl⟩),he⟩;{have h7:=kH.kU he;have h1:=zA jc h7;dsimp only at h1;have h2:=zA j9 (zA jd h7);dsimp only at h2;rw[<-h1,qm,<-h2];exact t};{obtain⟨h4,h8⟩:=(kH.kT (k,D.vQ p) (v,r)).mp he;have hB:D.vR.symm ⟨D.vQ p,ZF D h4⟩=p:=by{apply D.vR.injective;rw[D.vR.apply_symm_apply];apply j8;rw[D.vS]};have h1:=zA jc h8;dsimp only[ZO] at h1;rw[hB] at h1;have h2:=zA j9 (zA jd h8);dsimp only[ZO] at h2;rw[<-h1,qm,<-h2];exact⟨t.1,by norm_num⟩}}
    . rintro⟨h1,h2⟩
      let p:ZE:=(⟨v-Zz k,zw.mpr (zL h1 (by norm_num))⟩,
       ⟨r.1,r.2,zL h2 (by norm_num)⟩)
      refine⟨kH.inl p,xO ⟨p,⟨h1,h2⟩,rfl⟩,?_⟩;change ZV D (Zz k+(v-Zz k),⟨r.1,r.2⟩)=ZV D (v,r);congr 1;exact jb (by simp) rfl
   rw[hk];exact (zz ((z7.sub Q).norm) Q).inter (zz (kE z6) Q)
  .
   let K0:Set ZE:={p:ZE | ‖p.1.1‖<=5/4/\p.2.1<=1/4}
   have hl:zF K0:=by
    let hG:ji (0:QZ) (5/4)×xJ (0:E) (1/4)->ZE:=fun q=>
     (⟨q.1.1,zw.mpr (zL (zv.mp q.1.2) (by norm_num))⟩,
      ⟨q.2.1,q.2.2.1,zL q.2.2.2 (by norm_num)⟩)
    have hA:K0=xz hG:=by{ext ⟨x,r⟩;simp only[K0,xC,mem_range,hG];constructor;{rintro⟨hx,hr⟩;exact⟨(⟨x.1,zv.mpr hx⟩,⟨r.1,r.2.1,hr⟩),jb (j8 rfl) (j8 rfl)⟩};{rintro⟨⟨x',r'⟩,h3⟩;have h1:=zA (fun p:ZE=>p.1.1) h3;have h2:=zA (fun p:ZE=>p.2.1) h3;exact⟨h1 ▸ zv.mp x'.2,h2 ▸ r'.2.2⟩}};rw[hA];exact qX (((kE z7).subtype_mk _).prodMk ((kE z6).subtype_mk _))
   have hu:zh D.vQ:=by
    have:D.vQ=j9 ∘ D.vR:=funext fun p=>(D.vS p).symm
    rw[this];exact kE D.vR.continuous
   have hk:Qc D ⁻¹' (Qq D k '' K)=({k}:Set T)×ˢ(D.vQ '' K0):=by{ext ⟨O,w⟩;simp only[xB,xA,mem_prod,xE];constructor;{rintro⟨s,(⟨p,t,rfl⟩ | ⟨p,t,rfl⟩),he⟩;{obtain⟨h4,h8⟩:=(kH.kT (O,w) _).mp he.symm;have h0:=ZK D ⟨(O,w),h4⟩;have ht:O=k:=by{by_contra hi;have hS:=Jq hi;have hf:=zA jc h8;dsimp only[ZO] at hf;have hD:Zz O-Zz k=p.1.1-(D.vR.symm ⟨w,ZF D h4⟩).1.1:=by{ext i;have:=zA (fun v:QZ=>v.ofLp i) hf;simp only[kz,PiLp.sub_apply] at this ⊢;linarith};have hP:‖Zz O-Zz k‖<=9/4:=by{rw[hD];exact (j3 _ _).trans (by linarith[t.1])};linarith};subst ht;have hf:=zA jc h8;dsimp only[ZO] at hf;have ho:=zA j9 (zA jd h8);dsimp only[ZO] at ho;have hK:D.vR.symm ⟨w,ZF D h4⟩=p:=jb (j8 (add_left_cancel hf)) (j8 (h0.2.trans ho));exact⟨rfl,p,t,by rw[<-hK,<-D.vS,D.vR.apply_symm_apply]⟩};{have h7:=kH.kV he;exact⟨(zA jc h7).symm,p,t,zA jd h7⟩}};{rintro⟨rfl,p,t,rfl⟩;exact⟨kH.inr p,xP ⟨p,t,rfl⟩,rfl⟩}};rw[hk];exact (isClosed_discrete _).prod (hl.image hu).isClosed
 by_cases hm:x∈XT D
 . by_cases hg:y∈XT D;{exact L (XM D) hz hm hg}
   .
    obtain⟨qy,rfl⟩:=jU y
    cases qy with
    | inl py=>
     have h5:¬(∀k:T,1<‖py.1-Zz k‖\/0<py.2.1):=fun h=>hg ⟨py,h,rfl⟩;push Not at h5;rcases h5 with⟨k,hc,hj⟩;have hh:py.2.1=0:=zJ hj py.2.2
     have M:ZV D py∈Qq D k '' c:=by
      let p:ZE:=(⟨py.1-Zz k,zw.mpr (zL hc (by norm_num))⟩,
       ⟨0,zQ,by norm_num⟩)
      refine⟨kH.inl p,xO ⟨p,⟨zL hc (by norm_num),by norm_num⟩,rfl⟩,?_⟩;change ZV D (Zz k+(py.1-Zz k),⟨0,zQ⟩)=ZV D py;congr 1;exact jb (by simp) (j8 hh.symm)
     by_cases N:x∈xz (Qq D k)
     . exact L (Je D k) (W k) N
        (by rcases M with⟨s,_,S⟩;exact⟨s,S⟩)
     . refine⟨(Qq D k '' ((kH.inl '' {p:ZE | ‖p.1.1‖<=5/4/\p.2.1<=1/4}) ∪ (kH.inr '' {p:ZE | ‖p.1.1‖<=5/4/\p.2.1<=1/4})))ᶜ,Qq D k '' c,(R k).isOpen_compl,J0 D k _ j,
        fun h=>N (by rcases h with⟨s,_,S⟩;exact⟨s,S⟩),M,?_⟩
       rw[xH];rintro w hd ⟨s,S,rfl⟩;apply hd;refine⟨s,?_,rfl⟩;rcases S with⟨p,t,rfl⟩ | ⟨p,t,rfl⟩;{exact xO ⟨p,⟨t.1.le,t.2.le⟩,rfl⟩};{exact xP ⟨p,⟨t.1.le,t.2.le⟩,rfl⟩}
    | inr py=>
     rcases py with⟨k,w0⟩;by_cases h6:w0∈D.vP
     . have M:Qc D (k,w0)∈Qq D k '' c:=by
        let p:=D.vR.symm ⟨w0,ZF D h6⟩;have h0:=ZK D ⟨(k,w0),h6⟩;refine⟨kH.inr p,xP ⟨p,⟨zL h0.1 (by norm_num),by linarith[h0.2]⟩,rfl⟩,?_⟩;change Qc D (k,D.vQ p)=Qc D (k,w0);congr 1;refine jb rfl ?_;rw[<-D.vS,D.vR.apply_symm_apply]
       by_cases N:x∈xz (Qq D k)
       . exact L (Je D k) (W k) N
          (by rcases M with⟨s,_,S⟩;exact⟨s,S⟩)
       . refine⟨(Qq D k '' ((kH.inl '' {p:ZE | ‖p.1.1‖<=5/4/\p.2.1<=1/4}) ∪ (kH.inr '' {p:ZE | ‖p.1.1‖<=5/4/\p.2.1<=1/4})))ᶜ,Qq D k '' c,(R k).isOpen_compl,J0 D k _ j,
          fun h=>N (by rcases h with⟨s,_,S⟩;exact⟨s,S⟩),M,?_⟩
         rw[xH];rintro w hd ⟨s,S,rfl⟩;apply hd;refine⟨s,?_,rfl⟩;rcases S with⟨p,t,rfl⟩ | ⟨p,t,rfl⟩;{exact xO ⟨p,⟨t.1.le,t.2.le⟩,rfl⟩};{exact xP ⟨p,⟨t.1.le,t.2.le⟩,rfl⟩}
     .
      refine⟨XT D,KY D k,XM D,Xl D k,hm,⟨(k,w0),⟨rfl,h6⟩,rfl⟩,?_⟩;rw[xH];rintro _ ⟨p,t,rfl⟩ ⟨⟨O,w'⟩,⟨ht,h9⟩,h3⟩;obtain⟨h4,_⟩:=(kH.kT (O,w') p).mp h3;exact h9 h4
 .
  obtain⟨qx,rfl⟩:=jU x
  cases qx with
  | inl px=>
   have h5:¬(∀k:T,1<‖px.1-Zz k‖\/0<px.2.1):=fun h=>hm ⟨px,h,rfl⟩;push Not at h5;rcases h5 with⟨k,hc,hj⟩;have hh:px.2.1=0:=zJ hj px.2.2
   have N:ZV D px∈Qq D k '' c:=by
    let p:ZE:=(⟨px.1-Zz k,zw.mpr (zL hc (by norm_num))⟩,
     ⟨0,zQ,by norm_num⟩)
    refine⟨kH.inl p,xO ⟨p,⟨zL hc (by norm_num),by norm_num⟩,rfl⟩,?_⟩;change ZV D (Zz k+(px.1-Zz k),⟨0,zQ⟩)=ZV D px;congr 1;exact jb (by simp) (j8 hh.symm)
   by_cases M:y∈xz (Qq D k)
   . exact L (Je D k) (W k)
      (by rcases N with⟨s,_,S⟩;exact⟨s,S⟩) M
   . refine⟨Qq D k '' c,(Qq D k '' ((kH.inl '' {p:ZE | ‖p.1.1‖<=5/4/\p.2.1<=1/4}) ∪ (kH.inr '' {p:ZE | ‖p.1.1‖<=5/4/\p.2.1<=1/4})))ᶜ,J0 D k _ j,(R k).isOpen_compl,
      N,fun h=>M (by rcases h with⟨s,_,S⟩;exact⟨s,S⟩),?_⟩
     rw[xH];rintro w ⟨s,S,rfl⟩ hn;apply hn;refine⟨s,?_,rfl⟩;rcases S with⟨p,t,rfl⟩ | ⟨p,t,rfl⟩;{exact xO ⟨p,⟨t.1.le,t.2.le⟩,rfl⟩};{exact xP ⟨p,⟨t.1.le,t.2.le⟩,rfl⟩}
  | inr px=>
   rcases px with⟨k,w0⟩;by_cases h6:w0∈D.vP
   . have N:Qc D (k,w0)∈Qq D k '' c:=by
      let p:=D.vR.symm ⟨w0,ZF D h6⟩;have h0:=ZK D ⟨(k,w0),h6⟩;refine⟨kH.inr p,xP ⟨p,⟨zL h0.1 (by norm_num),by linarith[h0.2]⟩,rfl⟩,?_⟩;change Qc D (k,D.vQ p)=Qc D (k,w0);congr 1;refine jb rfl ?_;rw[<-D.vS,D.vR.apply_symm_apply]
     by_cases M:y∈xz (Qq D k)
     . exact L (Je D k) (W k)
        (by rcases N with⟨s,_,S⟩;exact⟨s,S⟩) M
     . refine⟨Qq D k '' c,(Qq D k '' ((kH.inl '' {p:ZE | ‖p.1.1‖<=5/4/\p.2.1<=1/4}) ∪ (kH.inr '' {p:ZE | ‖p.1.1‖<=5/4/\p.2.1<=1/4})))ᶜ,J0 D k _ j,(R k).isOpen_compl,
        N,fun h=>M (by rcases h with⟨s,_,S⟩;exact⟨s,S⟩),?_⟩
       rw[xH];rintro w ⟨s,S,rfl⟩ hn;apply hn;refine⟨s,?_,rfl⟩;rcases S with⟨p,t,rfl⟩ | ⟨p,t,rfl⟩;{exact xO ⟨p,⟨t.1.le,t.2.le⟩,rfl⟩};{exact xP ⟨p,⟨t.1.le,t.2.le⟩,rfl⟩}
   .
    by_cases hE:y∈KY D k;{exact L (Xl D k) (hv k) ⟨(k,w0),⟨rfl,h6⟩,rfl⟩ hE}
    . by_cases hg:y∈XT D;{refine⟨KY D k,XT D,Xl D k,XM D,⟨(k,w0),⟨rfl,h6⟩,rfl⟩,hg,?_⟩;rw[xH];rintro _ ⟨⟨O,w'⟩,⟨ht,h9⟩,rfl⟩ ⟨p,_,h3⟩;obtain⟨h4,_⟩:=(kH.kT (O,w') p).mp h3.symm;exact h9 h4}
      . obtain⟨qy,rfl⟩:=jU y
        cases qy with
        | inl py=>
         have h5:¬(∀O:T,1<‖py.1-Zz O‖\/0<py.2.1):=fun h=>hg ⟨py,h,rfl⟩;push Not at h5;rcases h5 with⟨O,hc,hj⟩;have hh:py.2.1=0:=zJ hj py.2.2
         have M:ZV D py∈Qq D O '' c:=by
          let p:ZE:=(⟨py.1-Zz O,zw.mpr (zL hc (by norm_num))⟩,
           ⟨0,zQ,by norm_num⟩)
          refine⟨kH.inl p,xO ⟨p,⟨zL hc (by norm_num),by norm_num⟩,rfl⟩,?_⟩;change ZV D (Zz O+(py.1-Zz O),⟨0,zQ⟩)=ZV D py;congr 1;exact jb (by simp) (j8 hh.symm)
         by_cases N:Qc D (k,w0)∈xz (Qq D O)
         . exact L (Je D O) (W O) N
            (by rcases M with⟨s,_,S⟩;exact⟨s,S⟩)
         . refine⟨(Qq D O '' ((kH.inl '' {p:ZE | ‖p.1.1‖<=5/4/\p.2.1<=1/4}) ∪ (kH.inr '' {p:ZE | ‖p.1.1‖<=5/4/\p.2.1<=1/4})))ᶜ,Qq D O '' c,(R O).isOpen_compl,J0 D O _ j,
            fun h=>N (by rcases h with⟨s,_,S⟩;exact⟨s,S⟩),M,?_⟩
           rw[xH];rintro w hd ⟨s,S,rfl⟩;apply hd;refine⟨s,?_,rfl⟩;rcases S with⟨p,t,rfl⟩ | ⟨p,t,rfl⟩;{exact xO ⟨p,⟨t.1.le,t.2.le⟩,rfl⟩};{exact xP ⟨p,⟨t.1.le,t.2.le⟩,rfl⟩}
        | inr py=>
         rcases py with⟨O,w'⟩;by_cases h9:w'∈D.vP
         . have M:Qc D (O,w')∈Qq D O '' c:=by
            let p:=D.vR.symm ⟨w',ZF D h9⟩;have h0:=ZK D ⟨(O,w'),h9⟩;refine⟨kH.inr p,xP ⟨p,⟨zL h0.1 (by norm_num),by linarith[h0.2]⟩,rfl⟩,?_⟩;change Qc D (O,D.vQ p)=Qc D (O,w');congr 1;refine jb rfl ?_;rw[<-D.vS,D.vR.apply_symm_apply]
           by_cases N:Qc D (k,w0)∈xz (Qq D O)
           . exact L (Je D O) (W O) N
              (by rcases M with⟨s,_,S⟩;exact⟨s,S⟩)
           . refine⟨(Qq D O '' ((kH.inl '' {p:ZE | ‖p.1.1‖<=5/4/\p.2.1<=1/4}) ∪ (kH.inr '' {p:ZE | ‖p.1.1‖<=5/4/\p.2.1<=1/4})))ᶜ,Qq D O '' c,(R O).isOpen_compl,J0 D O _ j,
              fun h=>N (by rcases h with⟨s,_,S⟩;exact⟨s,S⟩),M,?_⟩
             rw[xH];rintro w hd ⟨s,S,rfl⟩;apply hd;refine⟨s,?_,rfl⟩;rcases S with⟨p,t,rfl⟩ | ⟨p,t,rfl⟩;{exact xO ⟨p,⟨t.1.le,t.2.le⟩,rfl⟩};{exact xP ⟨p,⟨t.1.le,t.2.le⟩,rfl⟩}
         .
          have hi:k≠O:=fun h=>hE ⟨(O,w'),⟨h.symm,h9⟩,rfl⟩;refine⟨KY D k,KY D O,Xl D k,Xl D O,⟨(k,w0),⟨rfl,h6⟩,rfl⟩,⟨(O,w'),⟨rfl,h9⟩,rfl⟩,?_⟩;rw[xH];rintro _ ⟨⟨_,a⟩,⟨rfl,_⟩,rfl⟩ ⟨⟨_,b⟩,⟨rfl,_⟩,h3⟩;exact hi (zA jc (kH.kV h3)).symm
lemma Vy (D:kK):zm (X0 D):=by
 let U:Option (T ⊕ T)->Set (X0 D)
  | none=>XT D
  | some (.inl k)=>KY D k
  | some (.inr k)=>xz (Qq D k)
 have t:∀i,zD (U i):=fun i=>match i with
  | none=>XM D
  | some (.inl k)=>Xl D k
  | some (.inr k)=>Je D k
 have N:∀i,zm (U i):=fun i=>match i with
  | none=>
   let e:=kH.v4 (φ:=ZO D) (hφ:=Qu D)
    Xr (fun⟨⟨k,w⟩,hw⟩ hmem=>by
     rcases hmem k with v | L;{have h0:=(ZK D ⟨(k,w),hw⟩).1;dsimp only[ZO] at v;rw[qm] at v;linarith}
     . exact lt_irrefl (0:E) L)
   e.symm.isInducing.secondCountableTopology
  | some (.inl k)=>
   let e:=kH.v5 (φ:=ZO D) (hφ:=Qu D)
    ((qW ({k}:Set T)).prod (Xo D).isOpen_compl)
    (fun _ h1 h2=>h1.2 h2)
   e.symm.isInducing.secondCountableTopology
  | some (.inr k)=>
   haveI:zm Jh:=w5
   (Xv D k).symm.isInducing.secondCountableTopology
 have M:∀w:X0 D,∃i,w∈U i:=fun w=>by
  by_cases W:w∈XT D;{exact⟨none,W⟩}
  . obtain⟨x,rfl⟩:=jU w
    cases x with
    | inl p=>have j:¬(∀k:T,1<‖p.1-Zz k‖\/0<p.2.1):=fun h=>W ⟨p,h,rfl⟩;push Not at j;rcases j with⟨k,S,R⟩;have O:p.2.1=0:=zJ R p.2.2;refine⟨some (.inr k),kH.inl (⟨p.1-Zz k,zw.mpr (zL S (by norm_num))⟩,⟨0,zQ,by norm_num⟩),?_⟩;change ZV D (Zz k+(p.1-Zz k),⟨0,zQ⟩)=ZV D p;congr 1;exact jb (by simp) (j8 O.symm)
    | inr p=>rcases p with⟨k,b⟩;by_cases c:b∈D.vP;{refine⟨some (.inr k),kH.inr (D.vR.symm ⟨b,ZF D c⟩),?_⟩;change Qc D (k,D.vQ (D.vR.symm ⟨b,ZF D c⟩))=Qc D (k,b);congr 1;exact jb rfl (by rw[<-D.vS,D.vR.apply_symm_apply])};{exact⟨some (.inl k),⟨(k,b),⟨rfl,c⟩,rfl⟩⟩}
 exact Jg U t M N
lemma gp (D:kK):¬zo (X0 D):=by
 intro hcomp
 let O:T->Set (X0 D):=fun n=>
  (ZV D '' {p:Qd | ‖p.1‖<4*(n:E)+2}) ∪
  (Qc D '' {p:T×D.W0 | p.1<=n})
 have L:∀n,zD (O n):=fun n=>by
  rw[kH.isOpen_iff];constructor
  . have v:ZV D ⁻¹' O n={p:Qd | ‖p.1‖<4*(n:E)+2}:=by
     ext p;simp only[O,xB,xF,xA,xC];constructor;{rintro (⟨q,j,c⟩ | ⟨⟨k,w⟩,R,c⟩);{rw[<-kH.kU c];exact j};{obtain⟨b,e⟩:=(kH.kT (k,w) p).mp c;have h5:=(ZK D ⟨(k,w),b⟩).1;have h:=zA jc e;dsimp only[ZO] at h;rw[<-h];have h6:‖Zz k‖=4*(k:E):=KZ k;have hd:(k:E)<=(n:E):=by{exact_mod_cast R};exact (norm_add_le _ _).trans_lt (by linarith)}};{intro hp;exact xO ⟨p,hp,rfl⟩}
    rw[v];exact zB (z8.comp z7) Q
  . have v:Qc D ⁻¹' O n={p:T×D.W0 | p.1<=n}:=by
     ext ⟨k,w⟩;simp only[O,xB,xF,xA,xC];constructor
     . rintro (⟨q,j,c⟩ | ⟨⟨k',w'⟩,he,c⟩)
       . obtain⟨b,e⟩:=(kH.kT (k,w) q).mp c.symm;have h5:=(ZK D ⟨(k,w),b⟩).1;have h:=zA jc e;dsimp only[ZO] at h;rw[<-h] at j;have h6:‖Zz k‖=4*(k:E):=KZ k
         have h9:‖Zz k‖-‖(D.vR.symm ⟨w,ZF D b⟩).1.1‖<=
          ‖Zz k+(D.vR.symm ⟨w,ZF D b⟩).1.1‖:=by
          have h1:=norm_add_le (Zz k+(D.vR.symm ⟨w,ZF D b⟩).1.1) (-(D.vR.symm ⟨w,ZF D b⟩).1.1);simp only[add_neg_cancel_right,norm_neg] at h1;linarith
         have h0:(k:E)<(n:E)+1:=by{linarith};have ha:k<n+1:=by{exact_mod_cast h0};omega
       {have R:k'=k:=zA jc (kH.kV c);omega}
     {intro R;exact xP ⟨(k,w),R,rfl⟩}
    rw[v];exact (qW {k:T | k<=n}).preimage (z7:zh (jc:T×D.W0->T))
 have h2:xw⊆⋃ n,O n:=fun w _=>by
  obtain⟨x,rfl⟩:=jU w
  cases x with
  | inl p=>refine xG.mpr ⟨⌊‖p.1‖⌋.toNat+1,xO ⟨p,?_,rfl⟩⟩;change ‖p.1‖<4*((⌊‖p.1‖⌋.toNat+1:T):E)+2;have hf:=xm ‖p.1‖;have h4:0<=⌊‖p.1‖⌋:=xp.mpr (qo _);have h8:(⌊‖p.1‖⌋.toNat:E)=(⌊‖p.1‖⌋:E):=by{exact_mod_cast xV h4};push_cast;linarith
  | inr p=>exact xG.mpr ⟨p.1,xP ⟨p,show p.1<=p.1 from zQ,rfl⟩⟩
 obtain⟨t,ht⟩:=qI.elim_finite_subcover O L h2;let N:=t.sup id+1;have b:ZV D (Zz N,⟨1,zP⟩)∈⋃ i∈t,O i:=ht (xx _);simp only[xG] at b;rcases b with⟨n,h3,h7⟩;have hc:n<=t.sup id:=Finset.le_sup (f:=id) h3;rcases h7 with⟨q,j,c⟩ | ⟨⟨k,w⟩,_,c⟩;{have W:=kH.kU c;rw[W] at j;change ‖Zz N‖<4*(n:E)+2 at j;rw[KZ N] at j;have hb:(n:E)+1<=(N:E):=by{exact_mod_cast (show n+1<=N by omega)};linarith};{have S:=(kH.kT (k,w) ((Zz N,⟨1,zP⟩):Qd)).mp c;obtain⟨_,e⟩:=S;have M:=zA (j9:{r:E // 0<=r}->E) (zA (jd:Qd->{r:E // 0<=r}) e);dsimp only[ZO] at M;norm_num at M}
lemma X7 (D:kK)(w:X0 D):∃(U:Set (X0 D)) (V:Set (zk 4)) (_:zD U) (_:zD V) (hw:w∈U) (e:U≃ₜV),∀u:U,(e u).1.1.ofLp 0=0↔K9 D u.1:=by
 classical
 have h5:∀(k:T) (s:Jh),K9 D (Qq D k s)↔(∃p:ZE,s=kH.inl p/\1<=‖p.1.1‖/\p.2.1=0)\/
  (∃p:ZE,s=kH.inr p/\1<=‖p.1.1‖/\p.2.1=0):=by
  intro k s;constructor
  . rintro (⟨q,t,N,hM⟩ | ⟨k',w0,t,hA,he⟩)
    . obtain⟨y,rfl⟩:=jU s
      cases y with
      | inl p=>have h9:=kH.kU t;have hx:=zA jc h9;dsimp only at hx;have hr:=zA j9 (zA jd h9);dsimp only at hr;have hk:=hM k;rw[<-hx,qm] at hk;exact xO ⟨p,rfl,hk,hr.trans N⟩
      | inr p=>obtain⟨L,hZ⟩:=(kH.kT (k,D.vQ p) q).mp t;have R:=ZK D ⟨(k,D.vQ p),L⟩;have h8:D.vR.symm ⟨D.vQ p,ZF D L⟩=p:=by{apply D.vR.injective;rw[D.vR.apply_symm_apply];apply j8;rw[D.vS]};rw[h8] at R;have hx:=zA jc hZ;dsimp only[ZO] at hx;rw[h8] at hx;have hk:=hM k;rw[<-hx,qm] at hk;exact xP ⟨p,rfl,hk,R.2⟩
    . obtain⟨y,rfl⟩:=jU s
      cases y with
      | inl p=>obtain⟨L,_⟩:=(kH.kT (k',w0) _).mp t.symm;exact qN L he
      | inr p=>have h9:=kH.kV t;have h6:D.vQ p=w0:=zA jd h9;have N:p.2.1=0:=(D.vT p).mp (h6.symm ▸ hA);have hn:1<‖p.1.1‖:=by{by_contra hj;push Not at hj;apply he;rw[<-h6,D.vV];refine⟨⟨p.1.1,zv.mpr hj⟩,trivial,?_⟩;dsimp only;congr 1;exact jb (j8 rfl) (j8 N.symm)};exact xP ⟨p,rfl,hn.le,N⟩
  . rintro (⟨p,rfl,c,N⟩ | ⟨p,rfl,c,N⟩)
    . refine xO ⟨(Zz k+p.1.1,⟨p.2.1,p.2.2.1⟩),rfl,N,fun k'=>?_⟩;by_cases hl:k'=k;{rw[hl,qm];exact c}
      . have hR:=Jq hl;have l7:‖p.1.1‖<3/2:=zw.mp p.1.2
        have hY:‖Zz k'-Zz k‖<=‖Zz k+p.1.1-Zz k'‖+‖p.1.1‖:=by
         have:Zz k'-Zz k=p.1.1-(Zz k+p.1.1-Zz k'):=by abel
         rw[this];exact (j3 _ _).trans (by rw[j0])
        linarith
    . by_cases h1:‖p.1.1‖=1
      . have h7:=JT D k ⟨p.1.1,zv.mpr h1.le⟩
        have hy:(⟨p.1.1,zw.mpr (zL (zv.mp (zv.mpr h1.le)) (by norm_num:(1:E)<3/2))⟩,
         ⟨0,zQ,by norm_num⟩)=p:=jb (j8 rfl) (j8 N.symm)
        dsimp only at h7;rw[hy] at h7;refine xO ⟨(Zz k+p.1.1,⟨0,zQ⟩),h7,rfl,fun k'=>?_⟩;by_cases hl:k'=k;{rw[hl,qm];exact c}
        . have hR:=Jq hl
          have hY:‖Zz k'-Zz k‖<=‖Zz k+p.1.1-Zz k'‖+‖p.1.1‖:=by
           have:Zz k'-Zz k=p.1.1-(Zz k+p.1.1-Zz k'):=by abel
           rw[this];exact (j3 _ _).trans (by rw[j0])
          linarith
      {have hn:1<‖p.1.1‖:=zN c (Ne.symm h1);refine xP ⟨k,D.vQ p,rfl,(D.vT p).mpr N,?_⟩;intro L;have hj:=(ZK D ⟨(k,D.vQ p),L⟩).1;have h8:D.vR.symm ⟨D.vQ p,ZF D L⟩=p:=by{apply D.vR.injective;rw[D.vR.apply_symm_apply];apply j8;rw[D.vS]};rw[h8] at hj;linarith}
 by_cases hT:w∈XT D
 . let hD:=(kH.v4 (φ:=ZO D) (hφ:=Qu D)
    Xr (fun⟨⟨k,w0⟩,h6⟩ L=>by
     rcases L k with hn | ht;{have hj:=(ZK D ⟨(k,w0),h6⟩).1;dsimp only[ZO] at hn;rw[qm] at hn;linarith}
     . exact lt_irrefl (0:E) ht)).symm
   let ho:Qd≃ₜzk 4:=
    {toFun:=fun p=>⟨jR 2 ![p.2.1,p.1.ofLp 0,p.1.ofLp 1,p.1.ofLp 2],by simp[p.2.2]⟩
     invFun:=fun v=>(jR 2 ![v.1.ofLp 1,v.1.ofLp 2,v.1.ofLp 3],⟨v.1.ofLp 0,v.2⟩)
     left_inv:=fun⟨x,r⟩=>jb (by ext i;fin_cases i <;> simp) (j8 (by simp))
     right_inv:=fun⟨v,hv⟩=>j8 (by ext i;fin_cases i <;> simp)
     continuous_toFun:=by{refine j4 ((jK (Fin 4) E).symm.continuous.comp ?_) _;rw[zb];intro i;fin_cases i;{exact kE z6};{exact (jJ (0:Fin 3)).continuous.comp z7};{exact (jJ (1:Fin 3)).continuous.comp z7};{exact (jJ (2:Fin 3)).continuous.comp z7}}
     continuous_invFun:=by
      refine j5 ((jK (Fin 3) E).symm.continuous.comp ?_) (((jJ (0:Fin 4)).continuous.comp J).subtype_mk _);rw[zb];intro i;fin_cases i;{exact (jJ (1:Fin 4)).continuous.comp J};{exact (jJ (2:Fin 4)).continuous.comp J}
      . exact (jJ (3:Fin 4)).continuous.comp J}
   let V:=ho '' {p:Qd | ∀k:T,1<‖p.1-Zz k‖\/0<p.2.1};have hV:zD V:=ho.isOpenMap _ Xr;refine⟨XT D,V,XM D,hV,hT,hD.trans (VX ho _),fun u=>?_⟩;set b:=hD u;have hu:u.1=ZV D b.1:=(zA j9 (hD.symm_apply_apply u)).symm;change b.1.2.1=0↔K9 D u.1;rw[hu];constructor;{intro N;refine xO ⟨b.1,rfl,N,fun k=>?_⟩;exact ((b.2 k).resolve_right (by linarith)).le};{rintro (⟨q,t,N,_⟩ | ⟨k,w0,t,_,he⟩);{rw[kH.kU t];exact N};{obtain⟨L,_⟩:=(kH.kT (k,w0) b.1).mp t.symm;exact qN L he}}
 .
  have h4:∀(k:T) (p:Qd),‖p.1-Zz k‖<=1->p.2.1=0->∃(U:Set (X0 D)) (V:Set (zk 4)) (_:zD U) (_:zD V) (_:ZV D p∈U) (e:U≃ₜV),
   ∀u:U,(e u).1.1.ofLp 0=0↔K9 D u.1:=fun k p hF N=>by
   let pS:ZE:=(⟨p.1-Zz k,zw.mpr (zL hF (by norm_num))⟩,⟨0,zQ,by norm_num⟩);have hI:Qq D k (kH.inl pS)=ZV D p:=by{change ZV D (Zz k+(p.1-Zz k),⟨0,zQ⟩)=ZV D p;congr 1;exact jb (by simp) (j8 N.symm)};by_cases hL:‖p.1-Zz k‖<1
   .
    let U:=Qq D k '' X6;have hU:zD U:=J0 D k _ wt;have hi:ZV D p∈U:=⟨kH.inl pS,xO ⟨pS,hL,rfl⟩,hI⟩
    let e1:U≃ₜX6:=
     {toFun:=fun u=>⟨(Xv D k).symm ⟨u.1,by rcases u.2 with⟨s,_,hs⟩;exact⟨s,hs⟩⟩,by
       rcases u.2 with⟨s,hs,O⟩
       have:(Xv D k).symm ⟨u.1,⟨s,O⟩⟩=s:=by{apply (Xv D k).injective;rw[(Xv D k).apply_symm_apply];exact j8 O.symm}
       rwa[this]⟩
      invFun:=fun s=>⟨Qq D k s.1,⟨s.1,s.2,rfl⟩⟩
      left_inv:=fun u=>j8 (by
       change Qq D k ((Xv D k).symm ⟨u.1,_⟩)=u.1
       exact zA j9 ((Xv D k).apply_symm_apply ⟨u.1,by rcases u.2 with⟨s,_,hs⟩;exact⟨s,hs⟩⟩))
      right_inv:=fun s=>j8 (by
       apply (Xv D k).injective;rw[(Xv D k).apply_symm_apply];rfl)
      continuous_toFun:=zc.mpr ((Xv D k).symm.continuous.comp (zc.mpr J))
      continuous_invFun:=((KP D k).comp J).subtype_mk _}
    let V:Set (zk 4):=
     {v | 1/2<v.1.ofLp 0/\v.1.ofLp 0<3/2/\‖jR (p:=2) ![v.1.ofLp 1,v.1.ofLp 2,v.1.ofLp 3]‖<1}
    have hV:zD V:=(zB Q ((jJ (0:Fin 4)).continuous.comp J)).inter
     ((zB ((jJ (0:Fin 4)).continuous.comp J) Q).inter
     (zB (z8.comp ((jK (Fin 3) E).symm.continuous.comp (by
      rw[zb];intro i;fin_cases i;{exact (jJ (1:Fin 4)).continuous.comp J};{exact (jJ (2:Fin 4)).continuous.comp J}
      . exact (jJ (3:Fin 4)).continuous.comp J))) Q))
    let e2:(jj (0:QZ) 1×xK (-1/2:E) (1/2))≃ₜV:=
     {toFun:=fun q=>⟨⟨jR 2 ![q.2.1+1,q.1.1.ofLp 0,q.1.1.ofLp 1,q.1.1.ofLp 2],
       by simp;linarith[q.2.2.1]⟩,
       ⟨by simp;linarith[q.2.2.1],by simp;linarith[q.2.2.2],by
        have M:jR (p:=2) ![q.1.1.ofLp 0,q.1.1.ofLp 1,q.1.1.ofLp 2]=q.1.1:=by{ext i;fin_cases i <;> simp}
        simpa[M] using zw.mp q.1.2⟩⟩
      invFun:=fun v=>
       (⟨jR 2 ![v.1.1.ofLp 1,v.1.1.ofLp 2,v.1.1.ofLp 3],zw.mpr v.2.2.2⟩,
        ⟨v.1.1.ofLp 0-1,by linarith[v.2.1],by linarith[v.2.2.1]⟩)
      left_inv:=fun⟨x,r⟩=>jb (j8 (by ext i;fin_cases i <;> simp)) (j8 (by simp))
      right_inv:=fun⟨⟨v,_⟩,_⟩=>j8 (j8 (by ext i;fin_cases i <;> simp))
      continuous_toFun:=by{refine j4 (j4 ((jK (Fin 4) E).symm.continuous.comp ?_) _) _;rw[zb];intro i;fin_cases i;{exact (kE z6).add Q};{exact (jJ (0:Fin 3)).continuous.comp (kE z7)};{exact (jJ (1:Fin 3)).continuous.comp (kE z7)};{exact (jJ (2:Fin 3)).continuous.comp (kE z7)}}
      continuous_invFun:=by
       refine j5 (j4 ((jK (Fin 3) E).symm.continuous.comp ?_) _) ((((jJ (0:Fin 4)).continuous.comp (kE J)).sub Q).subtype_mk _);rw[zb];intro i;fin_cases i;{exact (jJ (1:Fin 4)).continuous.comp (kE J)};{exact (jJ (2:Fin 4)).continuous.comp (kE J)}
       . exact (jJ (3:Fin 4)).continuous.comp (kE J)}
    refine⟨U,V,hU,hV,hi,(e1.trans gU).trans e2,fun u=>?_⟩;have ht:0<(((e1.trans gU).trans e2) u).1.1.ofLp 0:=by{have:=(((e1.trans gU).trans e2) u).2.1;linarith};have he:¬K9 D u.1:=by{rcases u.2 with⟨s,hs,O⟩;rw[<-O,h5];rcases hs with⟨b,hc,rfl⟩ | ⟨b,hc,rfl⟩;{change ‖b.1.1‖<1 at hc;rintro (⟨q,t,c,_⟩ | ⟨q,t,c,_⟩);{rw[<-kH.kU t] at c;linarith};{obtain⟨_,M⟩:=(kH.kT q b).mp t.symm;change q=b at M;rw[M] at c;linarith}};{change ‖b.1.1‖<1 at hc;rintro (⟨q,t,c,_⟩ | ⟨q,t,c,_⟩);{obtain⟨_,M⟩:=(kH.kT b q).mp t;change b=q at M;rw[<-M] at c;linarith};{rw[<-kH.kV t] at c;linarith}}};exact⟨fun h0=>qN h0 ht.ne',fun hb=>qN hb he⟩
   .
    have l1:‖p.1-Zz k‖=1:=zJ hF (qw.mp hL);have hz:(1/2:E)<‖pS.1.1‖:=by{change (1/2:E)<‖p.1-Zz k‖;linarith};let u0:S2:=ZP pS.1.1;let W:=VR u0;let hh:Set Jh:=j9 '' (QW ⁻¹' (W.source×ˢxw));have hN:zD hh:=V6.isOpenMap_subtype_val _ ((W.open_source.prod zC).preimage QW.continuous);let U:=Qq D k '' hh;have hU:zD U:=J0 D k _ hN;have hG:kH.inl pS∈QH:=xO ⟨pS,hz,rfl⟩
    have hQ:kH.inl pS∈hh:=
     ⟨⟨kH.inl pS,hG⟩,⟨by rw[gJ];exact Vz u0,trivial⟩,rfl⟩
    have hi:ZV D p∈U:=⟨kH.inl pS,hQ,hI⟩
    let e1:U≃ₜ(W.source×ˢ(xw:Set J4)):=
     {toFun:=fun u=>⟨QW ⟨(Xv D k).symm ⟨u.1,by rcases u.2 with⟨s,_,hs⟩;exact⟨s,hs⟩⟩,by
       rcases u.2 with⟨s,⟨⟨s',hd⟩,_,h3⟩,O⟩;have M:(Xv D k).symm ⟨u.1,⟨s,O⟩⟩=s:=by{apply (Xv D k).injective;rw[(Xv D k).apply_symm_apply];exact j8 O.symm}
       rw[M,<-h3];exact hd⟩,by
       rcases u.2 with⟨s,⟨⟨s',hd⟩,hm,h3⟩,O⟩;have M:(Xv D k).symm ⟨u.1,⟨s,O⟩⟩=s:=by{apply (Xv D k).injective;rw[(Xv D k).apply_symm_apply];exact j8 O.symm};have hJ:∀h1 h2,(⟨(Xv D k).symm ⟨u.1,h1⟩,h2⟩:QH)=⟨s',hd⟩:=fun _ _=>j8 (M.trans h3.symm)
       rw[hJ];exact hm⟩
      invFun:=fun q=>⟨Qq D k (QW.symm q.1).1,
       ⟨(QW.symm q.1).1,⟨QW.symm q.1,by simp[q.2],rfl⟩,rfl⟩⟩
      left_inv:=fun u=>j8 (by
       change Qq D k (QW.symm (QW ⟨(Xv D k).symm ⟨u.1,_⟩,_⟩)).1=u.1;rw[QW.symm_apply_apply]
       exact zA j9 ((Xv D k).apply_symm_apply ⟨u.1,by rcases u.2 with⟨s,_,hs⟩;exact⟨s,hs⟩⟩))
      right_inv:=fun q=>j8 (by
       change QW ⟨(Xv D k).symm ⟨Qq D k (QW.symm q.1).1,_⟩,_⟩=q.1;have h1:∀h,(Xv D k).symm ⟨Qq D k (QW.symm q.1).1,h⟩=(QW.symm q.1).1:=fun _=>by{apply (Xv D k).injective;rw[(Xv D k).apply_symm_apply];rfl};have h2:∀hO h2',(⟨(Xv D k).symm ⟨Qq D k (QW.symm q.1).1,hO⟩,h2'⟩:QH)=QW.symm q.1:=fun hO _=>j8 (h1 hO)
       rw[h2,QW.apply_symm_apply])
      continuous_toFun:=
       zc.mpr (QW.continuous.comp (zc.mpr ((Xv D k).symm.continuous.comp (zc.mpr J))))
      continuous_invFun:=((KP D k).comp (kE (QW.symm.continuous.comp J))).subtype_mk _}
    let V:Set (zk 4):={v | |(v.1.ofLp 1)^2-(v.1.ofLp 0)^2|<1/2/\2*|v.1.ofLp 1| * (v.1.ofLp 0)<1/2}
    have hV:zD V:=
     (zB ((((jJ (1:Fin 4)).continuous.comp J).pow 2).sub (((jJ (0:Fin 4)).continuous.comp J).pow 2)).abs Q).inter
     (zB ((Q.mul ((jJ (1:Fin 4)).continuous.comp J).abs).mul ((jJ (0:Fin 4)).continuous.comp J)) Q)
    let e2:(W.source×ˢ(xw:Set J4))≃ₜV:=
     {toFun:=fun p=>⟨⟨jR 2 ![p.1.2.1.2.1,p.1.2.1.1,(W p.1.1).1,(W p.1.1).2],
       by rw[jQ,jm];exact p.1.2.1.2.2⟩,
       ⟨by change |p.1.2.1.1^2-p.1.2.1.2.1^2|<1/2;exact p.1.2.2.1,
        by change 2*|p.1.2.1.1| * p.1.2.1.2.1<1/2;exact p.1.2.2.2⟩⟩
      invFun:=fun v=>
       ⟨(W.symm (v.1.1.ofLp 2,v.1.1.ofLp 3),⟨(v.1.1.ofLp 1,⟨v.1.1.ofLp 0,v.1.2⟩),v.2.1,v.2.2⟩),
        ⟨W.map_target (by rw[Xj];trivial),trivial⟩⟩
      left_inv:=fun⟨⟨u,q⟩,hu,_⟩=>j8 (jb (W.left_inv hu) (j8 (jb (by simp) (j8 (by simp)))))
      right_inv:=fun⟨⟨v,hv⟩,_⟩=>j8 (j8 (by
       have hW:W (W.symm (v.ofLp 2,v.ofLp 3))=(v.ofLp 2,v.ofLp 3):=
        W.right_inv (by rw[Xj];trivial)
       ext i;fin_cases i;{simp};{simp};{simpa using zA jc hW}
       . simpa using zA jd hW))
      continuous_toFun:=by{have hX:zh (fun p:(W.source×ˢ(xw:Set J4))=>W p.1.1):=W.continuousOn_toFun.comp_continuous (kG J) (fun p=>p.2.1);refine j4 (j4 ((jK (Fin 4) E).symm.continuous.comp ?_) _) _;rw[zb];intro i;fin_cases i;{exact kE (kF (kE (kF J)))};{exact kG (kE (kF J))};{exact kG hX};{exact kF hX}}
      continuous_invFun:=by
       have l0:zh (fun v:V=>W.symm (v.1.1.ofLp 2,v.1.1.ofLp 3)):=W.continuousOn_symm.comp_continuous
        (((jJ (2:Fin 4)).continuous.comp (kE J)).prodMk ((jJ (3:Fin 4)).continuous.comp (kE J)))
        (fun _=>by rw[Xj];trivial)
       exact (l0.prodMk ((((jJ (1:Fin 4)).continuous.comp (kE J)).prodMk (((jJ (0:Fin 4)).continuous.comp (kE J)).subtype_mk _)).subtype_mk _)).subtype_mk _}
    refine⟨U,V,hU,hV,hi,e1.trans e2,fun u=>?_⟩;rcases u.2 with⟨s,⟨⟨s',hd⟩,_,h3⟩,O⟩;have l3:(e1 u).1=QW ⟨s',hd⟩:=by{have hp:(Xv D k).symm ⟨u.1,⟨s,O⟩⟩=s:=by{apply (Xv D k).injective;rw[(Xv D k).apply_symm_apply];exact j8 O.symm};exact zA QW (j8 (hp.trans h3.symm))};change (e1 u).1.2.1.2.1=0↔K9 D u.1;rw[l3,<-O,<-h3,h5];rcases hd with⟨b,hc,rfl⟩ | ⟨b,hc,rfl⟩;{have ha:kH.inl b∈QH:=xO ⟨b,hc,rfl⟩;have hv:(QW ⟨kH.inl b,ha⟩).2.1=QC (‖b.1.1‖-1,⟨b.2.1,b.2.2.1⟩):=yl b ha;change (QW ⟨kH.inl b,ha⟩).2.1.2.1=0↔_;rw[hv];change (w8 (kH.inl (‖b.1.1‖-1,⟨b.2.1,b.2.2.1⟩))).2.1=0↔_;rw[KI];constructor;{rintro⟨c,j⟩;exact xO ⟨b,rfl,by linarith,j⟩};{rintro (⟨q,t,c,j⟩ | ⟨q,t,c,j⟩);{rw[<-kH.kU t] at c j;exact⟨by linarith,j⟩};{obtain⟨_,M⟩:=(kH.kT q b).mp t.symm;change q=b at M;rw[M] at c j;exact⟨by linarith,j⟩}}};{have ha:kH.inr b∈QH:=xP ⟨b,hc,rfl⟩;have hv:(QW ⟨kH.inr b,ha⟩).2.1=Qw (‖b.1.1‖-1,⟨b.2.1,b.2.2.1⟩):=yk b ha;change (QW ⟨kH.inr b,ha⟩).2.1.2.1=0↔_;rw[hv];change (w8 (kH.inr (‖b.1.1‖-1,⟨b.2.1,b.2.2.1⟩))).2.1=0↔_;rw[VD];constructor;{rintro⟨c,j⟩;exact xP ⟨b,rfl,by linarith,j⟩};{rintro (⟨q,t,c,j⟩ | ⟨q,t,c,j⟩);{obtain⟨_,M⟩:=(kH.kT b q).mp t;change b=q at M;rw[<-M] at c j;exact⟨by linarith,j⟩};{rw[<-kH.kV t] at c j;exact⟨by linarith,j⟩}}}
  obtain⟨x,rfl⟩:=jU w
  cases x with
  | inl p=>have hK:¬(∀k:T,1<‖p.1-Zz k‖\/0<p.2.1):=fun h=>hT ⟨p,h,rfl⟩;push Not at hK;rcases hK with⟨k,hF,l2⟩;exact h4 k p hF (zJ l2 p.2.2)
  | inr p=>
   rcases p with⟨k,w0⟩;by_cases h6:w0∈D.vP
   . let pS:=D.vR.symm ⟨w0,ZF D h6⟩;have R:=ZK D ⟨(k,w0),h6⟩;have h7:=JT D k ⟨pS.1.1,zv.mpr R.1⟩
     have hy:(⟨pS.1.1,zw.mpr (zL (zv.mp (zv.mpr R.1)) (by norm_num:(1:E)<3/2))⟩,
      ⟨0,zQ,by norm_num⟩)=pS:=jb (j8 rfl) (j8 R.2.symm)
     dsimp only at h7;rw[hy] at h7;have hH:D.vQ pS=w0:=by{rw[<-D.vS,D.vR.apply_symm_apply]};rw[hH] at h7;change ∃(U:Set (X0 D)) (V:Set (zk 4)) (_:zD U) (_:zD V) (_:Qc D (k,w0)∈U) (e:U≃ₜV),∀u:U,(e u).1.1.ofLp 0=0↔K9 D u.1;rw[h7];exact h4 k (Zz k+pS.1.1,⟨0,zQ⟩) (by simpa using R.1) rfl
   .
    obtain⟨U0,V0,l6,l5,hP,S,hA⟩:=D.vX w0;let U0':=U0 \ D.vP;have hU0':zD U0':=l6.sdiff (Xo D);have hw0U0':w0∈U0':=⟨hP,h6⟩;let U:=Qc D '' (({k}:Set T)×ˢU0');have hU:zD U:=kH.kZ ((qW _).prod hU0') (fun _ h1 h2=>h1.2.2 h2);have hi:Qc D (k,w0)∈U:=⟨(k,w0),⟨rfl,hw0U0'⟩,rfl⟩
    let hC:=(kH.v5 (φ:=ZO D) (hφ:=Qu D)
     ((qW ({k}:Set T)).prod hU0') (fun _ h1 h2=>h1.2.2 h2)).symm
    let hf:Set U0:=j9 ⁻¹' U0';have hB:zD hf:=hU0'.preimage J;let V:=j9 '' (S '' hf);have hV:zD V:=l5.isOpenMap_subtype_val _ (S.isOpenMap _ hB);have hE:∀v:V,v.1∈V0:=fun v=>by{rcases v.2 with⟨v',_,hg⟩;rw[<-hg];exact v'.2}
    let hS:(({k}:Set T)×ˢU0')≃ₜV:=
     {toFun:=fun p=>⟨(S ⟨p.1.2,p.2.2.1⟩).1,⟨S ⟨p.1.2,p.2.2.1⟩,⟨⟨p.1.2,p.2.2.1⟩,p.2.2,rfl⟩,rfl⟩⟩,invFun:=fun v=>⟨(k,(S.symm ⟨v.1,hE v⟩).1),
       ⟨rfl,by
        rcases v.2 with⟨v',⟨x,hx,rfl⟩,hg⟩;have hp:∀hv,S.symm ⟨v.1,hv⟩=x:=fun _=>by{apply S.injective;rw[S.apply_symm_apply];exact j8 hg.symm};change (S.symm ⟨v.1,_⟩).1∈U0'
        rw[hp];exact hx⟩⟩
      left_inv:=fun⟨⟨k',x⟩,hk',hx⟩=>j8 (jb hk'.symm (by
       have:S.symm (S ⟨x,hx.1⟩)=⟨x,hx.1⟩:=S.symm_apply_apply _
       exact zA j9 this))
      right_inv:=fun v=>j8 (by
       change (S (S.symm ⟨v.1,hE v⟩)).1=v.1
       exact zA j9 (S.apply_symm_apply ⟨v.1,hE v⟩))
      continuous_toFun:=(kE (S.continuous.comp ((kF J).subtype_mk _))).subtype_mk _
      continuous_invFun:=
       (Q.prodMk (kE (S.symm.continuous.comp (J.subtype_mk hE)))).subtype_mk _}
    refine⟨U,V,hU,hV,hi,hC.trans hS,fun u=>?_⟩;set p:=hC u;have hu:u.1=Qc D p.1:=(zA j9 (hC.symm_apply_apply u)).symm;change (S ⟨p.1.2,p.2.2.1⟩).1.1.ofLp 0=0↔K9 D u.1;rw[hA ⟨p.1.2,p.2.2.1⟩,hu];constructor;{intro hb;exact xP ⟨p.1.1,p.1.2,rfl,hb,p.2.2.2⟩};{rintro (⟨q,t,_,_⟩ | ⟨k',w',t,l4,_⟩);{obtain⟨L,_⟩:=(kH.kT p.1 q).mp t;exact qN L p.2.2.2};{have hw':p.1.2=w':=zA jd (kH.kV t);exact hw' ▸ l4}}
def Vq (D:kK):zq (zk 4) (X0 D):=
 have:Nonempty (X0 D):=⟨ZV D (0,⟨0,zQ⟩)⟩
 Jv (K9 D) (X7 D)
lemma wW (D:kK)(w:X0 D):let _:zq (zk 4) (X0 D):=Vq D
 w∈(𝓡∂ 4).boundary (X0 D)↔K9 D w:=by
 have:Nonempty (X0 D):=⟨ZV D (0,⟨0,zQ⟩)⟩
 exact Xx (K9 D) (X7 D) w
lemma V9 {K X Y Z:Type*}[zl K][LocallyCompactSpace K][zl X][zl Y][zl Z]{q:X->Y}(e:ke q)(f:K×Y->Z)(b:zh (fun p:K×X=>f (p.1,q p.2))):zh f:=by
 let g:X->C(K,Z):=fun x=>⟨fun t=>f (t,q x),b.comp (z9.prodMk Q)⟩
 have h:zh g:=ContinuousMap.continuous_of_continuous_uncurry g
  (by convert b.comp continuous_swap using 1;funext ⟨x,t⟩;rfl)
 let g':Y->C(K,Z):=fun y=>⟨fun t=>f (t,y),by
  obtain⟨x,rfl⟩:=e.surjective y
  exact b.comp (z9.prodMk Q)⟩
 have hg':zh g':=e.continuous_iff.mpr (by
  have hcomp:g' ∘ q=g:=by funext x;ext t;rfl
  rw[hcomp];exact h)
 have c:zh (kd ⟨g',hg'⟩):=(kd ⟨g',hg'⟩).continuous;exact c.comp continuous_swap
def Qo (k:T):Set Qd:=
 {p | ‖p.1-Zz k‖<3/2/\p.2.1<1/2}
lemma wa (k:T):zD (Qo k):=(zB ((z7.sub Q).norm) Q).inter (zB (kE z6) Q)
lemma XI {c b:T}(e:c≠b):Disjoint (Qo c) (Qo b):=by
 rw[xH];intro p j i;have k:=Jq e
 have h:‖Zz c-Zz b‖<=‖p.1-Zz c‖+‖p.1-Zz b‖:=by
  have:Zz c-Zz b=(p.1-Zz b)-(p.1-Zz c):=by abel
  rw[this];exact (j3 _ _).trans (by rw[j0])
 linarith[j.1,i.1]
def W7:Set Qd:=
 {p | ∃k:T,‖p.1-Zz k‖<=11/8/\p.2.1<=11/24}
lemma yI:zE W7:=by
 rw[<-qP,zy];intro ⟨x,r⟩ hx;simp only[W7,mem_compl_iff,xC,not_exists,not_and_or,qz] at hx;by_cases e:11/24<r.1
 . exact kf ((zB Q (kE z6)).mem_nhds e)
    (fun p v ⟨k,_,hle⟩=>by change 11/24<p.2.1 at v;linarith)
 . have w:∀k:T,11/8<‖x-Zz k‖:=fun k=>(hx k).resolve_right e;by_cases c:∃b:T,‖x-Zz b‖<2
   . rcases c with⟨b,h⟩;have L:zD {p:Qd | 11/8<‖p.1-Zz b‖/\‖p.1-Zz b‖<2}:=(zB Q ((z7.sub Q).norm)).inter (zB ((z7.sub Q).norm) Q);refine kf (L.mem_nhds ⟨w b,h⟩) ?_;rintro p ⟨N,M⟩ ⟨k,j,_⟩;by_cases i:k=b;{rw[i] at j;linarith}
     . have D:=Jq i
       have t:‖Zz k-Zz b‖<=‖p.1-Zz k‖+‖p.1-Zz b‖:=by
        have:Zz k-Zz b=(p.1-Zz b)-(p.1-Zz k):=by abel
        rw[this];exact (j3 _ _).trans (by rw[j0])
       linarith
   . push Not at c
     refine kf
      ((zB ((z7.sub Q).norm) Q).mem_nhds (show ‖x-x‖<1/2 by simp)) ?_
     rintro p v ⟨k,j,_⟩;change ‖p.1-x‖<1/2 at v;have D:=c k
     have t:‖x-Zz k‖<=‖p.1-Zz k‖+‖p.1-x‖:=by
      have:x-Zz k=(p.1-Zz k)-(p.1-x):=by abel
      rw[this];exact (j3 _ _).trans (by rw[j0])
     linarith
lemma Kw (D:kK)(M:I×Qd->X0 D)(L:I×(T×D.W0)->X0 D)(h3:zh M)(h0:zh L)(i:∀(s:I) (c:wG D),L (s,c.1)=M (s,ZO D c)):∃F:I×X0 D->X0 D,zh F/\(∀s p,F (s,ZV D p)=M (s,p))/\(∀s q,F (s,Qc D q)=L (s,q)):=by
 let F:I×X0 D->X0 D:=fun⟨s,w⟩=>
  Quotient.liftOn w (xY (fun p=>M (s,p)) (fun q=>L (s,q))) (fun x y h=>by
   cases x <;> cases y <;> dsimp only[ki,Setoid.r,Km] at h;{exact zA (fun p=>M (s,p)) h};{rcases h with⟨S,rfl⟩;exact (i s ⟨_,S⟩).symm};{rcases h with⟨S,rfl⟩;exact i s ⟨_,S⟩}
   . exact zA (fun q=>L (s,q)) h)
 have j:zh F:=by
  refine V9 kH.isQuotientMap_mk F ?_
  let N:I×(Qd ⊕ T×D.W0)->(I×Qd) ⊕ (I×(T×D.W0)):=fun p=>
   match p.2 with | Sum.inl a=>Sum.inl (p.1,a) | Sum.inr b=>Sum.inr (p.1,b)
  have e:zh N:=by
   rw[continuous_def];intro U hU;have h1:zD (Sum.inl ⁻¹' U:Set (I×Qd)):=hU.preimage continuous_inl;have h2:zD (Sum.inr ⁻¹' U:Set (I×(T×D.W0))):=hU.preimage continuous_inr;rw[isOpen_iff_forall_mem_open];rintro⟨s,x⟩ W
   cases x with
   | inl a=>obtain⟨u,v,R,O,t,h5,k⟩:=isOpen_prod_iff.mp h1 s a W;exact⟨u×ˢ(Sum.inl '' v),fun⟨s',x'⟩ ⟨hs',⟨a',ha',hx'⟩⟩=>by subst hx';exact k ⟨hs',ha'⟩,R.prod (isOpenMap_inl _ O),⟨t,⟨a,h5,rfl⟩⟩⟩
   | inr b=>obtain⟨u,v,R,O,t,h4,k⟩:=isOpen_prod_iff.mp h2 s b W;exact⟨u×ˢ(Sum.inr '' v),fun⟨s',x'⟩ ⟨hs',⟨b',hb',hx'⟩⟩=>by subst hx';exact k ⟨hs',hb'⟩,R.prod (isOpenMap_inr _ O),⟨t,⟨b,h4,rfl⟩⟩⟩
  convert (h3.sumElim h0).comp e using 1
  funext ⟨s,x⟩;cases x <;> rfl
 exact⟨F,j,fun _ _=>rfl,fun _ _=>rfl⟩
open Classical in
def XV (D:kK)(g:T->I×Qd->X0 D)(q:I×Qd):X0 D:=
 if h:∃k:T,q.2∈Qo k then g h.choose q else ZV D q.2
lemma VV (D:kK)(g:T->I×Qd->X0 D)(M:∀k,zi (g k) (xw×ˢQo k))(S:∀k s p,p∈Qo k->p∉W7->g k (s,p)=ZV D p):∃fA:I×Qd->X0 D,zh fA/\(∀k s p,p∈Qo k->fA (s,p)=g k (s,p))/\(∀s p,p∉W7->fA (s,p)=ZV D p):=by
 classical
 have e:∀k s p,p∈Qo k->XV D g (s,p)=g k (s,p):=fun k s p L=>by{unfold XV;rw[dif_pos ⟨k,L⟩];have N:(⟨k,L⟩:∃k,p∈Qo k).choose=k:=by{by_contra hne;exact xH.mp (XI hne) (⟨k,L⟩:∃k,p∈Qo k).choose_spec L};rw[N]};have b:∀s p,p∉W7->XV D g (s,p)=ZV D p:=fun s p L=>by{unfold XV;split_ifs with h;{exact S h.choose s p h.choose_spec L};{rfl}}
 have t:zh (XV D g):=by
  rw[continuous_def];intro U hU;rw[isOpen_iff_forall_mem_open];rintro⟨s,p⟩ W;by_cases h0:∃k:T,p∈Qo k;{rcases h0 with⟨k,N⟩;have c:zD (xw×ˢQo k:Set (I×Qd)):=zC.prod (wa k);obtain⟨V,hV,O⟩:=(continuousOn_iff'.mp (M k)) U hU;refine⟨V ∩ (xw×ˢQo k),?_,hV.inter c,?_⟩;{rintro⟨i,j⟩ ⟨R,_,v⟩;have h1:(i,j)∈g k ⁻¹' U:=((Set.ext_iff.mp O (i,j)).mpr ⟨R,trivial,v⟩).1;change XV D g (i,j)∈U;rw[e k i j v];exact h1};{have h2:(s,p)∈g k ⁻¹' U:=by{change g k (s,p)∈U;rw[<-e k s p N];exact W};exact⟨((Set.ext_iff.mp O (s,p)).mp ⟨h2,trivial,N⟩).1,trivial,N⟩}}
  . have w:p∉W7:=fun⟨k,hk1,hk2⟩=>
     h0 ⟨k,zL hk1 (by norm_num),zL hk2 (by norm_num)⟩
    have c:zD (xw×ˢW7ᶜ:Set (I×Qd)):=zC.prod yI.isOpen_compl;have hV:zD ((fun q:I×Qd=>ZV D q.2) ⁻¹' U):=hU.preimage (kH.kW.comp z6);refine⟨((fun q:I×Qd=>ZV D q.2) ⁻¹' U) ∩ (xw×ˢW7ᶜ),?_,hV.inter c,?_⟩;{rintro⟨i,j⟩ ⟨R,_,v⟩;change XV D g (i,j)∈U;rw[b i j v];exact R};{exact⟨by change ZV D p∈U;rw[<-b s p w];exact W,trivial,w⟩}
 exact⟨XV D g,t,e,b⟩
lemma wL (D:kK):zp (X0 D):=by
 classical
 rw[zg];obtain⟨lr,⟨O⟩⟩:=(zg D.W0).mp D.Z5;let p0:D.W0:=D.vQ (⟨0,zw.mpr (by norm_num)⟩,⟨0,zQ,by norm_num⟩);have ln:p0∈D.vP:=by{rw[D.vV];exact⟨⟨0,zv.mpr (by norm_num)⟩,trivial,by congr 1⟩};have he:∀k:T,Qc D (k,p0)=ZV D (Zz k,⟨0,zQ⟩):=fun k=>by{have h:=JT D k ⟨0,zv.mpr (by norm_num)⟩;simpa[p0] using h};let b:QZ×E->E:=fun q=>max ((2/3:E)*‖q.1‖) (2*q.2);let j:E->E->E:=fun s d=>1-s*min 1 (max 0 (6*(11/12-d)));let L:E->E:=fun d=>min 1 (max 0 (12*(3/4-d)));have hl:∀s∈xJ (0:E) 1,∀d:E,0<=j s d/\j s d<=1:=by{intro s ⟨hs0,hs1⟩ d;dsimp only[j];have lB:0<=min (1:E) (max 0 (6*(11/12-d))):=le_min zP (qT _ _);have lA:min (1:E) (max 0 (6*(11/12-d)))<=1:=zV _ _;constructor <;> nlinarith};have M:∀{d:E},d<=3/4->j 1 d=0:=by{intro d hd;dsimp only[j];have h1:1<=6*(11/12-d):=by{linarith};rw[zS (by linarith),zT h1];ring};have R:∀(s:E) {d:E},11/12<=d->j s d=1:=by{intro s d hd;dsimp only[j];have h0:6*(11/12-d)<=0:=by{linarith};rw[zU h0,zR zP];ring};have hV:∀(s:E) {d:E},d<=3/4->j s d=1-s:=by{intro s d hd;dsimp only[j];have h1:1<=6*(11/12-d):=by{linarith};rw[zS (by linarith),zT h1];ring}
 have i:∀d:E,0<=L d/\L d<=1:=fun d=>
  ⟨le_min zP (qT _ _),zV _ _⟩
 have hc:∀{d:E},d<=2/3->L d=1:=by{intro d hd;dsimp only[L];have h1:1<=12*(3/4-d):=by{linarith};rw[zS (by linarith),zT h1]};have hb:∀{d:E},3/4<=d->L d=0:=by{intro d hd;dsimp only[L];have h0:12*(3/4-d)<=0:=by{linarith};rw[zU h0,zR zP]}
 let c:I×ZE->ZE:=fun⟨s,x,r⟩=>
  let sc:=j s.1 (b (x.1,r.1));have h6:=hl s.1 s.2 (b (x.1,r.1))
  (⟨sc•x.1,by
   rw[zw,q9,jA h6.1]
   exact (mul_le_of_le_one_left (qo _) h6.2).trans_lt (zw.mp x.2)⟩,
   ⟨sc*r.1,qA h6.1 r.2.1,(mul_le_of_le_one_left r.2.1 h6.2).trans_lt r.2.2⟩)
 have hf:zh c:=by
  have hd:zh (fun q:I×ZE=>b (q.2.1.1,q.2.2.1)):=(Q.mul (z8.comp (kE (kG z6)))).max (Q.mul (kE (kF z6)))
  have h6:zh (fun q:I×ZE=>j q.1.1 (b (q.2.1.1,q.2.2.1))):=
   Q.sub ((kE z7).mul (Q.min (Q.max (Q.mul (Q.sub hd)))))
  exact ((h6.smul (kE (kG z6))).subtype_mk _).prodMk ((h6.mul (kE (kF z6))).subtype_mk _)
 let v:I×D.W0->D.W0:=fun⟨s,w⟩=>
  if S:w∈xz D.vQ then D.vQ (c (s,D.vR.symm ⟨w,S⟩)) else w
 have l1:zh D.vQ:=by
  have:D.vQ=j9 ∘ D.vR:=funext fun p=>(D.vS p).symm
  rw[this];exact kE D.vR.continuous
 have h9:zh v:=by
  let hg:Set ZE:={p:ZE | ‖p.1.1‖<=11/8/\p.2.1<=11/24}
  have hU:zF hg:=by
   let lm:ji (0:QZ) (11/8)×xJ (0:E) (11/24)->ZE:=fun q=>
    (⟨q.1.1,zw.mpr (zL (zv.mp q.1.2) (by norm_num))⟩,
     ⟨q.2.1,q.2.2.1,zL q.2.2.2 (by norm_num)⟩)
   have ll:hg=xz lm:=by{ext ⟨x,r⟩;simp only[hg,xC,mem_range,lm];constructor;{rintro⟨hx,hr⟩;exact⟨(⟨x.1,zv.mpr hx⟩,⟨r.1,r.2.1,hr⟩),jb (j8 rfl) (j8 rfl)⟩};{rintro⟨⟨x',r'⟩,lc⟩;exact⟨zA (fun p:ZE=>p.1.1) lc ▸ zv.mp x'.2,zA (fun p:ZE=>p.2.1) lc ▸ r'.2.2⟩}};rw[ll];exact qX (((kE z7).subtype_mk _).prodMk ((kE z6).subtype_mk _))
  have l2:zE (D.vQ '' hg):=(hU.image l1).isClosed;rw[zf];intro ⟨s,w⟩;by_cases S:w∈xz D.vQ
  . have hS:zD (xw×ˢxz D.vQ:Set (I×D.W0)):=zC.prod D.vU
    have l9:zi v (xw×ˢxz D.vQ):=by
     rw[ze]
     have lc:(xw×ˢxz D.vQ).domRestrict v=
      fun q=>D.vQ (c (q.1.1,D.vR.symm ⟨q.1.2,q.2.2⟩)):=by
      funext ⟨⟨s',w'⟩,_,hw'⟩;exact dif_pos hw'
     rw[lc];exact l1.comp (hf.comp ((kG J).prodMk (D.vR.symm.continuous.comp ((kF J).subtype_mk _))))
    exact l9.continuousAt (hS.mem_nhds ⟨trivial,S⟩)
  {have lh:w∉D.vQ '' hg:=fun⟨p,_,hp⟩=>S ⟨p,hp⟩;have hS:zD (xw×ˢ(D.vQ '' hg)ᶜ:Set (I×D.W0)):=zC.prod l2.isOpen_compl;have l0:v=ᶠ[𝓝 (s,w)] jd:=by{filter_upwards [hS.mem_nhds ⟨trivial,lh⟩] with⟨s',w'⟩ ⟨_,hw'⟩;dsimp only[v];split_ifs with lo;{let p:=D.vR.symm ⟨w',lo⟩;have hW:p∉hg:=fun h2=>hw' ⟨p,h2,by rw[<-D.vS,D.vR.apply_symm_apply]⟩;have h5:11/12<=b (p.1.1,p.2.1):=by{simp only[hg,xC,not_and_or,qz] at hW;rcases hW with h | h;{exact zK (by linarith) (qT _ _)};{exact zK (by linarith) (qU _ _)}};have W:j s'.1 (b (p.1.1,p.2.1))=1:=R s'.1 h5;have l8:c (s',p)=p:=by{apply jb <;> apply j8 <;> simp[c,W]};rw[l8,<-D.vS,D.vR.apply_symm_apply]};{rfl}};exact (z6.continuousAt).congr l0.symm}
 let e (k:T) (q:I×Qd):Qd:=
  let sc:=j q.1.1 (b (q.2.1-Zz k,q.2.2.1));have h6:=hl q.1.1 q.1.2 (b (q.2.1-Zz k,q.2.2.1))
  (Zz k+sc•(q.2.1-Zz k),⟨sc*q.2.2.1,qA h6.1 q.2.2.2⟩)
 have h3:∀k,zh (e k):=fun k=>by
  have hd:zh (fun q:I×Qd=>b (q.2.1-Zz k,q.2.2.1)):=(Q.mul ((kG z6).sub Q).norm).max (Q.mul (kE (kF z6)))
  have h6:zh (fun q:I×Qd=>j q.1.1 (b (q.2.1-Zz k,q.2.2.1))):=
   Q.sub ((kE z7).mul (Q.min (Q.max (Q.mul (Q.sub hd)))))
  exact (Q.add (h6.smul ((kG z6).sub Q))).prodMk ((h6.mul (kE (kF z6))).subtype_mk _)
 obtain⟨ly,hZ,hC,hB⟩:=VV D (fun k q=>ZV D (e k q)) (fun k=>(kH.kW.comp (h3 k)).continuousOn)
  (fun k s p hp N=>by
   have h5:11/12<=b (p.1-Zz k,p.2.1):=by{have h7:¬(‖p.1-Zz k‖<=11/8/\p.2.1<=11/24):=fun h=>N ⟨k,h⟩;rw[not_and_or,qz,qz] at h7;rcases h7 with h | h;{exact zK (by linarith) (qT _ _)};{exact zK (by linarith) (qU _ _)}};have W:=R s.1 h5;congr 1;apply jb;{dsimp only[e];rw[W,qb];abel}
   . apply j8;dsimp only[e];rw[W,one_mul])
 obtain⟨F1,hF,hO,hN⟩:=Kw D ly (fun q=>Qc D (q.2.1,v (q.1,q.2.2))) hZ
  (kH.kX.comp ((kG z6).prodMk (h9.comp (z7.prodMk (kF z6)))))
  (fun s ⟨⟨k,w⟩,S⟩=>by
   let q:=D.vR.symm ⟨w,ZF D S⟩;have h4:=ZK D ⟨(k,w),S⟩;have hn:‖q.1.1‖<=1:=h4.1;have hG:q.2.1=0:=h4.2;have h2:ZO D ⟨(k,w),S⟩∈Qo k:=by{refine⟨?_,by change (0:E)<1/2;norm_num⟩;dsimp only[ZO];rw[qm];exact zL hn (by norm_num)};rw[hC k s _ h2];have li:b (q.1.1,q.2.1)<=3/4:=by{dsimp only[b];rw[hG];exact max_le (by linarith) (by norm_num)};have h6:j s.1 (b (q.1.1,q.2.1))=1-s.1:=hV s.1 li;have lf:v (s,w)=D.vQ (c (s,q)):=dif_pos (ZF D S);rw[lf];have lb:‖(1-s.1)•q.1.1‖<=1:=by{rw[q9,jA (by linarith[s.2.2])];exact mul_le_of_le_one_left (qo _) (by linarith[s.2.1]) |>.trans hn};have ls:=JT D k ⟨(1-s.1)•q.1.1,zv.mpr lb⟩;have hsc':j s.1 (b (q.1.1,0))=1-s.1:=by rwa[hG] at h6
   have ld:c (s,q)=
    (⟨(1-s.1)•q.1.1,zw.mpr (zL lb (by norm_num))⟩,
     ⟨0,zQ,by norm_num⟩):=by
    apply jb <;> apply j8 <;> simp[c,hG,hsc']
   rw[ld,ls];congr 1;apply jb;{dsimp only[e,ZO];rw[qm];have lj:b (q.1.1,(0:E))=b (q.1.1,q.2.1):=by{rw[hG]};rw[lj,h6]}
   . apply j8;dsimp only[e,ZO];simp)
 let hi (k:T) (q:I×Qd):X0 D:=
  let d:=b (q.2.1-Zz k,q.2.2.1)
  if d<=3/4 then
   Qc D (k,O (⟨q.1.1*L d,qA q.1.2.1 (i d).1,mul_le_one₀ q.1.2.2 (i d).1 (i d).2⟩,p0))
  else ZV D (e k (1,q.2))
 have hR:∀k,zh (hi k):=fun k=>by
  unfold hi;have hd:zh (fun q:I×Qd=>b (q.2.1-Zz k,q.2.2.1)):=(Q.mul ((kG z6).sub Q).norm).max (Q.mul (kE (kF z6)));have lg:zh (fun q:I×Qd=>L (b (q.2.1-Zz k,q.2.2.1))):=Q.min (Q.max (Q.mul (Q.sub hd)))
  have hT:zh (fun q:I×Qd=>Qc D (k,O (⟨q.1.1*L (b (q.2.1-Zz k,q.2.2.1)),qA q.1.2.1 (i _).1,mul_le_one₀ q.1.2.2 (i _).1 (i _).2⟩,p0))):=
   kH.kX.comp (Q.prodMk (O.continuous.comp ((((kE z7).mul lg).subtype_mk _).prodMk Q)))
  have hs:zh (fun q:I×Qd=>ZV D (e k (1,q.2))):=kH.kW.comp ((h3 k).comp (Q.prodMk z6));refine kh hT hs hd Q ?_;intro q hq;have l7:L (b (q.2.1-Zz k,q.2.2.1))=0:=hb hq.ge;have ho:j 1 (b (q.2.1-Zz k,q.2.2.1))=0:=M hq.le;refine (zA (fun t=>Qc D (k,O (t,p0))) (j8 (by simp[l7]):(⟨_,_⟩:I)=0)).trans ?_;rw[O.apply_zero,k9,he k];congr 1;apply jb;{dsimp only[e];rw[xL,ho,qh,qf]};{apply j8;dsimp only[e];rw[xL,ho,qj]}
 obtain⟨lx,hY,hA,hz⟩:=VV D hi (fun k=>(hR k).continuousOn)
  (fun k s p hp N=>by
   have h5:11/12<=b (p.1-Zz k,p.2.1):=by{have h7:¬(‖p.1-Zz k‖<=11/8/\p.2.1<=11/24):=fun h=>N ⟨k,h⟩;rw[not_and_or,qz,qz] at h7;rcases h7 with h | h;{exact zK (by linarith) (qT _ _)};{exact zK (by linarith) (qU _ _)}};dsimp only[hi];rw[zY (by linarith)];have W:=R 1 h5;congr 1;apply jb;{dsimp only[e];rw[xL,W,qb];abel}
   . apply j8;dsimp only[e];rw[xL,W,one_mul])
 obtain⟨F2,hE,hM,hL⟩:=Kw D lx (fun q=>Qc D (q.2.1,O (q.1,v (1,q.2.2)))) hY
  (kH.kX.comp ((kG z6).prodMk (O.continuous.comp (z7.prodMk (h9.comp (Q.prodMk (kF z6)))))))
  (fun s ⟨⟨k,w⟩,S⟩=>by
   let q:=D.vR.symm ⟨w,ZF D S⟩;have h4:=ZK D ⟨(k,w),S⟩;have hn:‖q.1.1‖<=1:=h4.1;have hG:q.2.1=0:=h4.2;have h2:ZO D ⟨(k,w),S⟩∈Qo k:=by{refine⟨?_,by change (0:E)<1/2;norm_num⟩;dsimp only[ZO];rw[qm];exact zL hn (by norm_num)};rw[hA k s _ h2];have hm:b (q.1.1,(0:E))<=2/3:=by{dsimp only[b];exact max_le (by linarith) (by norm_num)};have lk:v (1,w)=p0:=by{dsimp only[v];rw[dif_pos (ZF D S)];have ha:j 1 (b (q.1.1,q.2.1))=0:=M (by rw[hG];linarith);change D.vQ (c (1,q))=D.vQ _;congr 1;apply jb <;> apply j8 <;> simp[c,xL,ha]};rw[lk];dsimp only[hi,ZO];rw[qm,zX (by linarith)];have l6:L (b (q.1.1,(0:E)))=1:=hc hm
   exact zA (fun t=>Qc D (k,O (t,p0)))
    (j8 (by change s.1=s.1*L (b (q.1.1,0));rw[l6,mul_one])))
 let hh (k:T) (q:I×Qd):X0 D:=
  let d:=b (q.2.1-Zz k,q.2.2.1)
  if d<=3/4 then
   Qc D (k,O (⟨(1-q.1.1)*L d,qA (by linarith[q.1.2.2]) (i d).1,
    mul_le_one₀ (by linarith[q.1.2.1]) (i d).1 (i d).2⟩,p0))
  else ZV D (e k (1,q.2))
 have hQ:∀k,zh (hh k):=fun k=>by
  unfold hh;have hd:zh (fun q:I×Qd=>b (q.2.1-Zz k,q.2.2.1)):=(Q.mul ((kG z6).sub Q).norm).max (Q.mul (kE (kF z6)));have lg:zh (fun q:I×Qd=>L (b (q.2.1-Zz k,q.2.2.1))):=Q.min (Q.max (Q.mul (Q.sub hd)))
  have hT:zh (fun q:I×Qd=>Qc D (k,O (⟨(1-q.1.1)*L (b (q.2.1-Zz k,q.2.2.1)),
   qA (by linarith[q.1.2.2]) (i _).1,
   mul_le_one₀ (by linarith[q.1.2.1]) (i _).1 (i _).2⟩,p0))):=
   kH.kX.comp (Q.prodMk (O.continuous.comp ((((Q.sub (kE z7)).mul lg).subtype_mk _).prodMk Q)))
  have hs:zh (fun q:I×Qd=>ZV D (e k (1,q.2))):=kH.kW.comp ((h3 k).comp (Q.prodMk z6));refine kh hT hs hd Q ?_;intro q hq;have l7:L (b (q.2.1-Zz k,q.2.2.1))=0:=hb hq.ge;have ho:j 1 (b (q.2.1-Zz k,q.2.2.1))=0:=M hq.le;refine (zA (fun t=>Qc D (k,O (t,p0))) (j8 (by simp[l7]):(⟨_,_⟩:I)=0)).trans ?_;rw[O.apply_zero,k9,he k];congr 1;apply jb;{dsimp only[e];rw[xL,ho,qh,qf]};{apply j8;dsimp only[e];rw[xL,ho,qj]}
 obtain⟨lw,hX,hy,hv⟩:=VV D hh (fun k=>(hQ k).continuousOn)
  (fun k s p hp N=>by
   have h5:11/12<=b (p.1-Zz k,p.2.1):=by{have h7:¬(‖p.1-Zz k‖<=11/8/\p.2.1<=11/24):=fun h=>N ⟨k,h⟩;rw[not_and_or,qz,qz] at h7;rcases h7 with h | h;{exact zK (by linarith) (qT _ _)};{exact zK (by linarith) (qU _ _)}};dsimp only[hh];rw[zY (by linarith)];have W:=R 1 h5;congr 1;apply jb;{dsimp only[e];rw[xL,W,qb];abel}
   . apply j8;dsimp only[e];rw[xL,W,one_mul])
 obtain⟨F3,hD,hK,hJ⟩:=Kw D lw
  (fun q=>Qc D (q.2.1,O (⟨1-q.1.1,by linarith[q.1.2.2],by linarith[q.1.2.1]⟩,p0))) hX
  (kH.kX.comp ((kG z6).prodMk (O.continuous.comp (((Q.sub (kE z7)).subtype_mk _).prodMk Q))))
  (fun s ⟨⟨k,w⟩,S⟩=>by
   let q:=D.vR.symm ⟨w,ZF D S⟩;have h4:=ZK D ⟨(k,w),S⟩;have hn:‖q.1.1‖<=1:=h4.1;have h2:ZO D ⟨(k,w),S⟩∈Qo k:=by{refine⟨?_,by change (0:E)<1/2;norm_num⟩;dsimp only[ZO];rw[qm];exact zL hn (by norm_num)};rw[hy k s _ h2];have hm:b (q.1.1,(0:E))<=2/3:=by{dsimp only[b];exact max_le (by linarith) (by norm_num)};dsimp only[hh,ZO];rw[qm,zX (by linarith)];have l6:L (b (q.1.1,(0:E)))=1:=hc hm
   exact zA (fun t=>Qc D (k,O (t,p0)))
    (j8 (by change 1-s.1=(1-s.1)*L (b (q.1.1,0));rw[l6,mul_one])))
 let lz (k:T) (q:I×Qd):X0 D:=
  let p1:=e k (1,q.2)
  ZV D ((1-q.1.1)•p1.1,⟨(1-q.1.1)*p1.2.1,qA (by linarith[q.1.2.2]) p1.2.2⟩)
 have hP:zh (fun q:I×Qd=>let p1:Qd:=if h:∃k:T,q.2∈Qo k then e h.choose (1,q.2) else q.2
  ZV D ((1-q.1.1)•p1.1,⟨(1-q.1.1)*p1.2.1,qA (by linarith[q.1.2.2]) p1.2.2⟩)):=by
  let hj:Qd->Qd:=fun p=>
   if h:∃k:T,p∈Qo k then e h.choose (1,p) else p
  have ht:zh hj:=by
   rw[zf];intro p;by_cases h8:∃k:T,p∈Qo k;{rcases h8 with⟨k,hk⟩;have l0:hj=ᶠ[𝓝 p] fun p'=>e k (1,p'):=by{filter_upwards [(wa k).mem_nhds hk] with p' hp';dsimp only[hj];rw[dif_pos ⟨k,hp'⟩];have hu:(⟨k,hp'⟩:∃k,p'∈Qo k).choose=k:=by{by_contra hne;exact xH.mp (XI hne) (⟨k,hp'⟩:∃k,p'∈Qo k).choose_spec hp'};rw[hu]};exact ((h3 k).comp (Q.prodMk z9)).continuousAt.congr l0.symm}
   . have N:p∉W7:=fun⟨k,hk1,hk2⟩=>
      h8 ⟨k,zL hk1 (by norm_num),zL hk2 (by norm_num)⟩
     have l0:hj=ᶠ[𝓝 p] id:=by
      filter_upwards [yI.isOpen_compl.mem_nhds N] with p' hp';dsimp only[hj];split_ifs with h
      . have h5:11/12<=b (p'.1-Zz h.choose,p'.2.1):=by
         have h7:¬(‖p'.1-Zz h.choose‖<=11/8/\p'.2.1<=11/24):=fun h'=>hp' ⟨h.choose,h'⟩;rw[not_and_or,qz,qz] at h7;rcases h7 with h1 | h1;{exact zK (by linarith) (qT _ _)};{exact zK (by linarith) (qU _ _)}
        have W:=R 1 h5;apply jb;{dsimp only[e];rw[xL,W,qb];abel};{apply j8;dsimp only[e];rw[xL,W,one_mul];rfl}
      {rfl}
     exact z9.continuousAt.congr l0.symm
  exact kH.kW.comp
   (((Q.sub (kE z7)).smul (kG (ht.comp z6))).prodMk (((Q.sub (kE z7)).mul (kE (kF (ht.comp z6)))).subtype_mk _))
 obtain⟨F4,la,hI,hH⟩:=Kw D
  (fun q=>let p1:Qd:=if h:∃k:T,q.2∈Qo k then e h.choose (1,q.2) else q.2
   ZV D ((1-q.1.1)•p1.1,⟨(1-q.1.1)*p1.2.1,qA (by linarith[q.1.2.2]) p1.2.2⟩))
  (fun q=>ZV D ((1-q.1.1)•Zz q.2.1,⟨0,zQ⟩))
  hP
  (kH.kW.comp (((Q.sub (kE z7)).smul ((continuous_of_discreteTopology (f:=Zz)).comp (kG z6))).prodMk Q))
  (fun s ⟨⟨k,w⟩,S⟩=>by
   let q:=D.vR.symm ⟨w,ZF D S⟩;have h4:=ZK D ⟨(k,w),S⟩;have hn:‖q.1.1‖<=1:=h4.1;have h2:ZO D ⟨(k,w),S⟩∈Qo k:=by{refine⟨?_,by change (0:E)<1/2;norm_num⟩;dsimp only[ZO];rw[qm];exact zL hn (by norm_num)};dsimp only;rw[dif_pos ⟨k,h2⟩];have hu:(⟨k,h2⟩:∃k',ZO D ⟨(k,w),S⟩∈Qo k').choose=k:=by{by_contra hne;exact xH.mp (XI hne) (⟨k,h2⟩:∃k',ZO D ⟨(k,w),S⟩∈Qo k').choose_spec h2};rw[hu];have ha:j 1 (b ((ZO D ⟨(k,w),S⟩).1-Zz k,(ZO D ⟨(k,w),S⟩).2.1))=0:=by{apply M;dsimp only[ZO,b];rw[qm];exact max_le (by linarith) (by norm_num)};congr 1;apply jb;{dsimp only[e];rw[xL,ha,qh,qf]}
   . apply j8;dsimp only[e];rw[xL,ha,qj,qi])
 have lq:∀w,F1 (0,w)=w:=fun w=>by
  obtain⟨x,rfl⟩:=jU w
  cases x with
  | inl p=>
   change F1 (0,ZV D p)=ZV D p;rw[hO];by_cases h8:∃k,p∈Qo k;{rcases h8 with⟨k,hk⟩;rw[hC k 0 p hk];congr 1;apply jb;{dsimp only[e,j];simp};{apply j8;dsimp only[e,j];simp}}
   . have N:p∉W7:=fun⟨k,hk1,hk2⟩=>
      h8 ⟨k,zL hk1 (by norm_num),zL hk2 (by norm_num)⟩
     exact hB 0 p N
  | inr q=>
   rcases q with⟨k,w0⟩;change F1 (0,Qc D (k,w0))=Qc D (k,w0);rw[hN];congr 1;refine jb rfl ?_;dsimp only[v];split_ifs with S
   . have l8:c (0,D.vR.symm ⟨w0,S⟩)=D.vR.symm ⟨w0,S⟩:=by
      apply jb <;> apply j8 <;> simp[c,j]
     rw[l8,<-D.vS,D.vR.apply_symm_apply]
   {rfl}
 have lv:∀w,F1 (1,w)=F2 (0,w):=fun w=>by
  obtain⟨x,rfl⟩:=jU w
  cases x with
  | inl p=>
   change F1 (1,ZV D p)=F2 (0,ZV D p);rw[hO,hM];by_cases h8:∃k,p∈Qo k;{rcases h8 with⟨k,hk⟩;rw[hC k 1 p hk,hA k 0 p hk];dsimp only[hi];split_ifs with hd;{refine ((zA (fun t=>Qc D (k,O (t,p0))) (j8 (by simp):(⟨_,_⟩:I)=0)).trans ?_).symm;rw[O.apply_zero,k9,he k];have ha:=M hd;congr 1;apply jb;{dsimp only[e];rw[xL,ha,qh,qf]};{apply j8;dsimp only[e];rw[xL,ha,qj]}};{rfl}}
   . have N:p∉W7:=fun⟨k,hk1,hk2⟩=>
      h8 ⟨k,zL hk1 (by norm_num),zL hk2 (by norm_num)⟩
     rw[hB 1 p N,hz 0 p N]
  | inr q=>rcases q with⟨k,w0⟩;change F1 (1,Qc D (k,w0))=F2 (0,Qc D (k,w0));rw[hN,hL,O.apply_zero,k9]
 have lu:∀w,F2 (1,w)=F3 (0,w):=fun w=>by
  obtain⟨x,rfl⟩:=jU w
  cases x with
  | inl p=>
   change F2 (1,ZV D p)=F3 (0,ZV D p);rw[hM,hK];by_cases h8:∃k,p∈Qo k;{rcases h8 with⟨k,hk⟩;rw[hA k 1 p hk,hy k 0 p hk];dsimp only[hi,hh];split_ifs with hd;{congr 1;exact jb rfl (zA (fun t=>O (t,p0)) (j8 (by simp)))};{rfl}}
   . have N:p∉W7:=fun⟨k,hk1,hk2⟩=>
      h8 ⟨k,zL hk1 (by norm_num),zL hk2 (by norm_num)⟩
     rw[hz 1 p N,hv 0 p N]
  | inr q=>
   rcases q with⟨k,w0⟩;change F2 (1,Qc D (k,w0))=F3 (0,Qc D (k,w0));rw[hL,hJ];refine (zA (fun w=>Qc D (k,w)) (O.apply_one _)).trans ?_
   exact (zA (fun t=>Qc D (k,O (t,p0))) (j8 (by simp):(⟨_,_⟩:I)=1) |>.trans
    (zA (fun w=>Qc D (k,w)) (O.apply_one _))).symm
 have lt:∀w,F3 (1,w)=F4 (0,w):=fun w=>by
  obtain⟨x,rfl⟩:=jU w
  cases x with
  | inl p=>
   change F3 (1,ZV D p)=F4 (0,ZV D p);rw[hK,hI];by_cases h8:∃k,p∈Qo k;{rcases h8 with⟨k,hk⟩;dsimp only;rw[hy k 1 p hk,dif_pos ⟨k,hk⟩];have hu:(⟨k,hk⟩:∃k,p∈Qo k).choose=k:=by{by_contra hne;exact xH.mp (XI hne) (⟨k,hk⟩:∃k,p∈Qo k).choose_spec hk};rw[hu];dsimp only[hh];split_ifs with hd;{refine (zA (fun t=>Qc D (k,O (t,p0))) (j8 (by simp):(⟨_,_⟩:I)=0)).trans ?_;rw[O.apply_zero,k9,he k];have ha:=M hd;congr 1;apply jb;{dsimp only[e];rw[xL,xM,ha,qh,qf,qe,qb]};{apply j8;dsimp only[e];rw[xL,xM,ha,qj,qi]}};{congr 1;apply jb <;> simp}}
   . have N:p∉W7:=fun⟨k,hk1,hk2⟩=>
      h8 ⟨k,zL hk1 (by norm_num),zL hk2 (by norm_num)⟩
     dsimp only;rw[hv 1 p N,dif_neg h8];congr 1;apply jb <;> simp
  | inr q=>rcases q with⟨k,w0⟩;change F3 (1,Qc D (k,w0))=F4 (0,Qc D (k,w0));rw[hJ,hH];dsimp only;refine (zA (fun t=>Qc D (k,O (t,p0))) (j8 (by simp):(⟨_,_⟩:I)=0)).trans ?_;rw[O.apply_zero,k9,he k];simp
 have lp:∀w,F4 (1,w)=ZV D (0,⟨0,zQ⟩):=fun w=>by
  obtain⟨x,rfl⟩:=jU w
  cases x with
  | inl p=>change F4 (1,ZV D p)=_;rw[hI];dsimp only;congr 1;apply jb <;> simp
  | inr q=>rcases q with⟨k,w0⟩;change F4 (1,Qc D (k,w0))=_;rw[hH];dsimp only;congr 1;apply jb <;> simp
 let l5:C(X0 D,X0 D):=⟨fun w=>F1 (1,w),hF.comp (Q.prodMk z9)⟩;let l4:C(X0 D,X0 D):=⟨fun w=>F2 (1,w),hE.comp (Q.prodMk z9)⟩;let l3:C(X0 D,X0 D):=⟨fun w=>F3 (1,w),hD.comp (Q.prodMk z9)⟩;let H1:k8 (ContinuousMap.id (X0 D)) l5:={toFun:=F1,continuous_toFun:=hF,map_zero_left:=lq,map_one_left:=fun _=>rfl};let H2:k8 l5 l4:={toFun:=F2,continuous_toFun:=hE,map_zero_left:=fun w=>(lv w).symm,map_one_left:=fun _=>rfl};let H3:k8 l4 l3:={toFun:=F3,continuous_toFun:=hD,map_zero_left:=fun w=>(lu w).symm,map_one_left:=fun _=>rfl};let H4:k8 l3 (ContinuousMap.const (X0 D) (ZV D (0,⟨0,zQ⟩))):={toFun:=F4,continuous_toFun:=la,map_zero_left:=fun w=>(lt w).symm,map_one_left:=lp};exact⟨ZV D (0,⟨0,zQ⟩),⟨(H1.trans H2).trans (H3.trans H4)⟩⟩
abbrev Ku (D:kK):Type:={w:X0 D // K9 D w}
lemma WA (D:kK):zs (Ku D):=
 haveI:zs (X0 D):=g4 D
 qO
lemma y8 (D:kK):zm (Ku D):=by
 have:zm (X0 D):=Vy D
 exact xR.secondCountableTopology
def wl {X:Type*}[zl X][Nonempty X](b:∀x:X,∃(U:Set X) (V:Set (zj E (Fin 3))) (_:zD U) (_:zD V) (c:x∈U),Nonempty (U≃ₜV)):zq (zj E (Fin 3)) X where
 atlas:=xz fun x:X=>
  Qv (b x).choose_spec.choose_spec.choose (b x).choose_spec.choose_spec.choose_spec.choose (b x).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.some
 chartAt x:=Qv (b x).choose_spec.choose_spec.choose (b x).choose_spec.choose_spec.choose_spec.choose (b x).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.some
 mem_chart_source x:=(b x).choose_spec.choose_spec.choose_spec.choose_spec.choose
 chart_mem_atlas x:=⟨x,rfl⟩
lemma Ky {X:Type*}[zl X]{P:X->Prop}(M:∀x:X,∃(U:Set X) (V:Set (zk 4)) (_:zD U) (_:zD V) (hx:x∈U) (e:U≃ₜV),∀u:U,(e u).1.1.ofLp 0=0↔P u.1)(b:{x:X // P x}):∃(U:Set {x:X // P x}) (V:Set (zj E (Fin 3))) (_:zD U) (_:zD V) (hb:b∈U),Nonempty (U≃ₜV):=by
 obtain⟨U0,N,W,S,O,j,w⟩:=M b.1
 let c:zj E (Fin 3)->zk 4:=
  fun x=>⟨jR 2 ![0,x.ofLp 0,x.ofLp 1,x.ofLp 2],by simp⟩
 have t:zh c:=by{refine j4 ((jK (Fin 4) E).symm.continuous.comp ?_) _;rw[zb];intro i;fin_cases i;{exact Q};{exact (jJ (0:Fin 3)).continuous};{exact (jJ (1:Fin 3)).continuous};{exact (jJ (2:Fin 3)).continuous}};let h:zk 4->zj E (Fin 3):=fun y=>jR 2 ![y.1.ofLp 1,y.1.ofLp 2,y.1.ofLp 3];have D:zh h:=by{refine (jK (Fin 3) E).symm.continuous.comp ?_;rw[zb];intro i;fin_cases i;{exact (jJ (1:Fin 4)).continuous.comp J};{exact (jJ (2:Fin 4)).continuous.comp J};{exact (jJ (3:Fin 4)).continuous.comp J}};have k:∀y:zk 4,y.1.ofLp 0=0->c (h y)=y:=fun y R=>by{apply j8;ext i;fin_cases i;{simp[c,R]};{simp[c,h]};{simp[c,h]};{simp[c,h]}};have L:∀x:zj E (Fin 3),h (c x)=x:=fun x=>by{ext i;fin_cases i <;> simp[c,h]};let U:Set {x:X // P x}:=j9 ⁻¹' U0;have hU:zD U:=W.preimage J;let V:Set (zj E (Fin 3)):=c ⁻¹' N;have hV:zD V:=S.preimage t
 let e:U≃ₜV:=
  {toFun:=fun u=>⟨h (j ⟨u.1.1,u.2⟩).1,by
    change c (h (j ⟨u.1.1,u.2⟩).1)∈N;rw[k _ ((w ⟨u.1.1,u.2⟩).mpr u.1.2)]
    exact (j ⟨u.1.1,u.2⟩).2⟩
   invFun:=fun v=>⟨⟨(j.symm ⟨c v.1,v.2⟩).1,
    (w (j.symm ⟨c v.1,v.2⟩)).mp (by rw[j.apply_symm_apply];simp[c])⟩,
    (j.symm ⟨c v.1,v.2⟩).2⟩
   left_inv:=fun u=>j8 (j8 (by
    have h1:(⟨c (h (j ⟨u.1.1,u.2⟩).1),by
     change c (h (j ⟨u.1.1,u.2⟩).1)∈N
     rw[k _ ((w ⟨u.1.1,u.2⟩).mpr u.1.2)];exact (j ⟨u.1.1,u.2⟩).2⟩:N)=j ⟨u.1.1,u.2⟩:=
     j8 (k _ ((w ⟨u.1.1,u.2⟩).mpr u.1.2))
    change (j.symm ⟨c (h (j ⟨u.1.1,u.2⟩).1),_⟩).1=u.1.1
    rw[h1,j.symm_apply_apply]))
   right_inv:=fun v=>j8 (by
    change h (j (j.symm ⟨c v.1,v.2⟩)).1=v.1
    rw[j.apply_symm_apply];exact L v.1)
   continuous_toFun:=
    zc.mpr (D.comp (J.comp (j.continuous.comp ((kE J).subtype_mk (fun u:U=>u.2)))))
   continuous_invFun:=((kE (j.symm.continuous.comp ((t.comp J).subtype_mk (fun v:V=>v.2)))).subtype_mk _).subtype_mk _}
 exact⟨U,V,hU,hV,O,⟨e⟩⟩
lemma wI (D:kK)(b:Ku D):∃(U:Set (Ku D)) (V:Set (zj E (Fin 3))) (_:zD U) (_:zD V) (c:b∈U),Nonempty (U≃ₜV):=
 Ky (X7 D) b
def gM (D:kK):zq (zj E (Fin 3)) (Ku D):=
 have:Nonempty (Ku D):=
  ⟨⟨ZV D (jR 2 ![2,0,0],⟨0,zQ⟩),
   xO ⟨(jR 2 ![2,0,0],⟨0,zQ⟩),rfl,rfl,fun k=>by
    let b:QZ:=jR 2 ![2,0,0];have c:|(b-Zz k).ofLp 0|<=‖b-Zz k‖:=by{simpa[jB] using jP (b-Zz k) (0:Fin 3)};have h:(b-Zz k).ofLp 0=2-4*(k:E):=by{simp[b,Zz]};rw[h] at c;rcases k with _ | e;{simp at c;linarith}
    . have hk':(0:E)<=(e:E):=xk e
      rw[qG (by push_cast;linarith)] at c;push_cast at c;linarith⟩⟩⟩
 wl (wI D)
lemma yC (D:kK):zr (Ku D):=by
 let h:QZ:=jR 2 ![2,0,0];have W:∀k:T,1<=‖h-Zz k‖:=fun k=>by{have h0:|(h-Zz k).ofLp 0|<=‖h-Zz k‖:=by{simpa[jB] using jP (h-Zz k) (0:Fin 3)};have hv:(h-Zz k).ofLp 0=2-4*(k:E):=by{simp[h,Zz]};rw[hv] at h0;rcases k with _ | k';{simp at h0;linarith};{rw[qG (by push_cast;linarith)] at h0;push_cast at h0;linarith}};let h6:Ku D:=⟨ZV D (h,⟨0,zQ⟩),xO ⟨(h,⟨0,zQ⟩),rfl,rfl,W⟩⟩
 have c:∀(x y:QZ) (hx:∀k,1<=‖x-Zz k‖) (hy:∀k,1<=‖y-Zz k‖),(∀t:I,∀k:T,1<=‖((1-t.1)•x+t.1•y)-Zz k‖)->Joined (⟨ZV D (x,⟨0,zQ⟩),xO ⟨(x,⟨0,zQ⟩),rfl,rfl,hx⟩⟩:Ku D)
  ⟨ZV D (y,⟨0,zQ⟩),xO ⟨(y,⟨0,zQ⟩),rfl,rfl,hy⟩⟩:=fun x y hx hy hC=>by
  refine⟨
   {toFun:=fun t=>⟨ZV D ((1-t.1)•x+t.1•y,⟨0,zQ⟩),xO ⟨((1-t.1)•x+t.1•y,⟨0,zQ⟩),rfl,rfl,hC t⟩⟩,continuous_toFun:=(kH.kW.comp ((((Q.sub J).smul Q).add (J.smul Q)).prodMk Q)).subtype_mk _
    source':=by apply j8;simp
    target':=by apply j8;simp}⟩
 have h5:∀(x:QZ) (hx:∀k,1<=‖x-Zz k‖),
  Joined (⟨ZV D (x,⟨0,zQ⟩),xO ⟨(x,⟨0,zQ⟩),rfl,rfl,hx⟩⟩:Ku D) h6:=fun x hx=>by
  have h3:∀(v:QZ),2<=|v.ofLp 1|->∀k:T,1<=‖v-Zz k‖:=fun v hv k=>by{have h1:|(v-Zz k).ofLp 1|<=‖v-Zz k‖:=by{simpa[jB] using jP (v-Zz k) (1:Fin 3)};have ho:(v-Zz k).ofLp 1=v.ofLp 1:=by{simp[Zz]};rw[ho] at h1;linarith};have R:∀(v:QZ),v.ofLp 0=2->∀k:T,1<=‖v-Zz k‖:=fun v hv k=>by{have h0:|(v-Zz k).ofLp 0|<=‖v-Zz k‖:=by{simpa[jB] using jP (v-Zz k) (0:Fin 3)};have ho:(v-Zz k).ofLp 0=2-4*(k:E):=by{simp[Zz,hv]};rw[ho] at h0;rcases k with _ | k';{simp at h0;linarith};{rw[qG (by push_cast;linarith)] at h0;push_cast at h0;linarith}};let O:QZ:=jR 2 ![2,2,0];have hh:∀k,1<=‖O-Zz k‖:=R O (by simp[O])
  have hj:Joined (⟨ZV D (O,⟨0,zQ⟩),xO ⟨(O,⟨0,zQ⟩),rfl,rfl,hh⟩⟩:Ku D) h6:=
   c O h hh W (fun t=>R _ (by simp[O,h];ring))
  by_cases hz:0<=x.ofLp 1
  . let M:QZ:=jR 2 ![x.ofLp 0,max 2 (x.ofLp 1),x.ofLp 2];have hf:M.ofLp 1=max 2 (x.ofLp 1):=by simp[M]
    have hg:∀k,1<=‖M-Zz k‖:=h3 M (by
     rw[hf,qE (zK (by norm_num) (qT _ _))];exact qT _ _)
    have hn:Joined (⟨ZV D (x,⟨0,zQ⟩),xO ⟨(x,⟨0,zQ⟩),rfl,rfl,hx⟩⟩:Ku D) ⟨ZV D (M,⟨0,zQ⟩),xO ⟨(M,⟨0,zQ⟩),rfl,rfl,hg⟩⟩:=
     c x M hx hg (fun t k=>by
      have hb:‖x-Zz k‖<=‖((1-t.1)•x+t.1•M)-Zz k‖:=by{rw[jL,jL];apply jH;simp only[xq,jB,qn];have h0:(((1-t.1)•x+t.1•M)-Zz k).ofLp 0=(x-Zz k).ofLp 0:=by{simp[M,Zz];ring};have h2:(((1-t.1)•x+t.1•M)-Zz k).ofLp 2=(x-Zz k).ofLp 2:=by{simp[M,Zz];ring};have h1:(x-Zz k).ofLp 1<=(((1-t.1)•x+t.1•M)-Zz k).ofLp 1:=by{simp only[PiLp.sub_apply,kz,PiLp.smul_apply,smul_eq_mul];rw[hf];simp only[Zz,jQ,jn,jm,qe];nlinarith[t.2.1,qU (2:E) (x.ofLp 1)]};have hO:0<=(x-Zz k).ofLp 1:=by{simp[Zz,hz]};rw[h0,h2];nlinarith}
      exact (hx k).trans hb)
    have hm:Joined (⟨ZV D (M,⟨0,zQ⟩),xO ⟨(M,⟨0,zQ⟩),rfl,rfl,hg⟩⟩:Ku D) ⟨ZV D (O,⟨0,zQ⟩),xO ⟨(O,⟨0,zQ⟩),rfl,rfl,hh⟩⟩:=
     c M O hg hh (fun t=>h3 _ (by
      have hE:2<=((1-t.1)•M+t.1•O).ofLp 1:=by{simp only[kz,PiLp.smul_apply,smul_eq_mul];rw[hf];have hr:O.ofLp 1=2:=by{simp[O]};rw[hr];nlinarith[t.2.1,t.2.2,qT (2:E) (x.ofLp 1)]}
      rw[qE (by linarith)];exact hE))
    exact (hn.trans hm).trans hj
  .
   have hq:x.ofLp 1<=0:=(qz.mp hz).le;let L:QZ:=jR 2 ![x.ofLp 0,min (-2) (x.ofLp 1),x.ofLp 2];let j:QZ:=jR 2 ![2,-2,0];have hd:L.ofLp 1=min (-2) (x.ofLp 1):=by simp[L]
   have he:∀k,1<=‖L-Zz k‖:=h3 L (by
    rw[hd,qH (zK (zV _ _) (by norm_num))]
    linarith[zV (-2:E) (x.ofLp 1)])
   have h9:∀k,1<=‖j-Zz k‖:=R j (by simp[j])
   have hn:Joined (⟨ZV D (x,⟨0,zQ⟩),xO ⟨(x,⟨0,zQ⟩),rfl,rfl,hx⟩⟩:Ku D) ⟨ZV D (L,⟨0,zQ⟩),xO ⟨(L,⟨0,zQ⟩),rfl,rfl,he⟩⟩:=
    c x L hx he (fun t k=>by
     have hb:‖x-Zz k‖<=‖((1-t.1)•x+t.1•L)-Zz k‖:=by{rw[jL,jL];apply jH;simp only[xq,jB,qn];have h0:(((1-t.1)•x+t.1•L)-Zz k).ofLp 0=(x-Zz k).ofLp 0:=by{simp[L,Zz];ring};have h2:(((1-t.1)•x+t.1•L)-Zz k).ofLp 2=(x-Zz k).ofLp 2:=by{simp[L,Zz];ring};have h1:(((1-t.1)•x+t.1•L)-Zz k).ofLp 1<=(x-Zz k).ofLp 1:=by{simp only[PiLp.sub_apply,kz,PiLp.smul_apply,smul_eq_mul];rw[hd];simp only[Zz,jQ,jn,jm,qe];nlinarith[t.2.1,zW (-2:E) (x.ofLp 1)]};have hN:(x-Zz k).ofLp 1<=0:=by{simp[Zz,hq]};rw[h0,h2];nlinarith}
     exact (hx k).trans hb)
   have hm:Joined (⟨ZV D (L,⟨0,zQ⟩),xO ⟨(L,⟨0,zQ⟩),rfl,rfl,he⟩⟩:Ku D) ⟨ZV D (j,⟨0,zQ⟩),xO ⟨(j,⟨0,zQ⟩),rfl,rfl,h9⟩⟩:=
    c L j he h9 (fun t=>h3 _ (by
     have hM:((1-t.1)•L+t.1•j).ofLp 1<=-2:=by{simp only[kz,PiLp.smul_apply,smul_eq_mul];rw[hd];have hp:j.ofLp 1=-2:=by{simp[j]};rw[hp];nlinarith[t.2.1,t.2.2,zV (-2:E) (x.ofLp 1)]}
     rw[qH (by linarith)];linarith))
   have hI:Joined (⟨ZV D (j,⟨0,zQ⟩),xO ⟨(j,⟨0,zQ⟩),rfl,rfl,h9⟩⟩:Ku D) h6:=
    c j h h9 W (fun t=>R _ (by simp[j,h];ring))
   exact (hn.trans hm).trans hI
 haveI:PathConnectedSpace (Ku D):=
  {nonempty:=⟨h6⟩
   joined:=fun x y=>by
    suffices hk:∀b:Ku D,Joined b h6 from (hk x).trans (hk y).symm
    intro b;rcases b with⟨w,(⟨⟨px,pr⟩,rfl,hH,hk⟩ | ⟨k,w0,rfl,hu,hl⟩)⟩;{have hD:pr=⟨0,zQ⟩:=j8 hH;subst hD;exact h5 px hk}
    .
     let hc:jj (0:QZ) (3/2):=⟨jR 2 ![5/4,0,0],by
      rw[zw,KK,qE (by norm_num)];norm_num⟩
     let h4:D.W0:=D.vQ (hc,⟨0,zQ,by norm_num⟩);have h8:D.Z0 h4:=(D.vT _).mpr rfl;have h7:h4∉D.vP:=by{intro ha;have hb:=(ZK D ⟨(k,h4),ha⟩).1;have hi:D.vR.symm ⟨h4,ZF D ha⟩=(hc,⟨0,zQ,by norm_num⟩):=by{apply D.vR.injective;rw[D.vR.apply_symm_apply];apply j8;rw[D.vS]};rw[hi] at hb;have hQ:‖hc.1‖=5/4:=by{dsimp only[hc];rw[KK,qE (by norm_num)]};linarith};have hw:=D.vW.joinedIn ⟨w0,hu⟩ hl ⟨h4,h8⟩ h7;rcases hw with⟨γ,hF⟩
     have hn:Joined (⟨Qc D (k,w0),xP ⟨k,w0,rfl,hu,hl⟩⟩:Ku D) ⟨Qc D (k,h4),xP ⟨k,h4,rfl,h8,h7⟩⟩:=
      ⟨
       {toFun:=fun t=>⟨Qc D (k,(γ t).1),xP ⟨k,(γ t).1,rfl,(γ t).2,hF t⟩⟩,continuous_toFun:=(kH.kX.comp (Q.prodMk (kE γ.continuous))).subtype_mk _
        source':=by apply j8;simp
        target':=by apply j8;simp}⟩
     have ht:zh D.vQ:=by
      have:D.vQ=j9 ∘ D.vR:=funext fun p=>(D.vS p).symm
      rw[this];exact kE D.vR.continuous
     let e:QZ:=jR 2 ![1,0,0];have N:‖e‖=1:=by dsimp only[e];rw[KK,qE (by norm_num)]
     have S:∀k':T,1<=‖(Zz k+e)-Zz k'‖:=fun k'=>by
      by_cases hB:k'=k;{rw[hB,qm,N]}
      . have hK:=Jq hB
        have hL:‖Zz k'-Zz k‖<=‖(Zz k+e)-Zz k'‖+‖e‖:=by
         have:Zz k'-Zz k=e-((Zz k+e)-Zz k'):=by abel
         rw[this];exact (j3 _ _).trans (by rw[j0])
        linarith
     have hs:Qc D (k,D.vQ (⟨e,zw.mpr (by linarith)⟩,⟨0,zQ,by norm_num⟩))=ZV D (Zz k+e,⟨0,zQ⟩):=JT D k ⟨e,zv.mpr N.le⟩
     have hm:Joined (⟨Qc D (k,h4),xP ⟨k,h4,rfl,h8,h7⟩⟩:Ku D)
      ⟨ZV D (Zz k+e,⟨0,zQ⟩),xO ⟨(Zz k+e,⟨0,zQ⟩),rfl,rfl,S⟩⟩:=by
      refine⟨
       {toFun:=fun t=>
         let xt:jj (0:QZ) (3/2):=⟨((5/4:E)-t.1/4)•e,by
          rw[zw,q9,jA (by linarith[t.2.2]),N,mul_one]
          linarith[t.2.1]⟩
         ⟨Qc D (k,D.vQ (xt,⟨0,zQ,by norm_num⟩)),by
          by_cases hA:t.1=1
          . have hG:xt=⟨e,zw.mpr (by linarith)⟩:=
             j8 (by dsimp only[xt];rw[hA];norm_num)
            rw[hG,hs];exact xO ⟨(Zz k+e,⟨0,zQ⟩),rfl,rfl,S⟩
          . refine xP ⟨k,D.vQ (xt,⟨0,zQ,by norm_num⟩),rfl,(D.vT _).mpr rfl,?_⟩;intro ha;have hb:=(ZK D ⟨(k,D.vQ (xt,⟨0,zQ,by norm_num⟩)),ha⟩).1
            have hi:D.vR.symm ⟨D.vQ (xt,⟨0,zQ,by norm_num⟩),ZF D ha⟩=
             (xt,⟨0,zQ,by norm_num⟩):=by
             apply D.vR.injective;rw[D.vR.apply_symm_apply];apply j8;rw[D.vS]
            rw[hi] at hb;have hP:‖xt.1‖=(5/4:E)-t.1/4:=by{dsimp only[xt];rw[q9,jA (by linarith[t.2.2]),N,mul_one]};have hJ:t.1<1:=zN t.2.2 hA
            linarith⟩
        continuous_toFun:=
         (kH.kX.comp (Q.prodMk (ht.comp ((((Q.sub (J.div_const (4:E))).smul Q).subtype_mk _).prodMk Q)))).subtype_mk _
        source':=by{apply j8;change Qc D (k,D.vQ _)=Qc D (k,D.vQ (hc,⟨0,zQ,by norm_num⟩));congr 1;exact jb rfl (zA D.vQ (jb (j8 (by ext i;fin_cases i <;> simp[e,hc])) rfl))}
        target':=by
         apply j8;change Qc D (k,D.vQ (⟨((5/4:E)-(1:E)/4)•e,_⟩,⟨0,zQ,by norm_num⟩))=ZV D (Zz k+e,⟨0,zQ⟩);have h1:(((5/4:E)-(1:E)/4)•e)=e:=by norm_num
         convert hs using 2;exact jb rfl (zA D.vQ (jb (j8 h1) rfl))}⟩
     exact (hn.trans hm).trans (h5 (Zz k+e) S)}
 exact qO
lemma gq (D:kK):¬zo (Ku D):=by
 intro hcomp
 let O:T->Set (Ku D):=fun n=>
  j9 ⁻¹' ((ZV D '' {p:Qd | ‖p.1‖<4*(n:E)+2}) ∪ (Qc D '' {p:T×D.W0 | p.1<=n}))
 have h2:∀n,zD (O n):=fun n=>by
  refine IsOpen.preimage J ?_;rw[kH.isOpen_iff];constructor
  . have W:ZV D ⁻¹' ((ZV D '' {p:Qd | ‖p.1‖<4*(n:E)+2}) ∪
     (Qc D '' {p:T×D.W0 | p.1<=n}))={p:Qd | ‖p.1‖<4*(n:E)+2}:=by
     ext p;simp only[xB,xF,xA,xC];constructor;{rintro (⟨q,S,j⟩ | ⟨⟨k,w⟩,M,j⟩);{rw[<-kH.kU j];exact S};{obtain⟨h,v⟩:=(kH.kT (k,w) p).mp j;have h5:=(ZK D ⟨(k,w),h⟩).1;have c:=zA jc v;dsimp only[ZO] at c;rw[<-c];have hd:‖Zz k‖=4*(k:E):=KZ k;have hj:(k:E)<=(n:E):=by{exact_mod_cast M};exact (norm_add_le _ _).trans_lt (by linarith)}};{intro hp;exact xO ⟨p,hp,rfl⟩}
    rw[W];exact zB (z8.comp z7) Q
  . have W:Qc D ⁻¹' ((ZV D '' {p:Qd | ‖p.1‖<4*(n:E)+2}) ∪
     (Qc D '' {p:T×D.W0 | p.1<=n}))={p:T×D.W0 | p.1<=n}:=by
     ext ⟨k,w⟩;simp only[xB,xF,xA,xC];constructor;{rintro (⟨q,S,j⟩ | ⟨⟨k',w'⟩,hl,j⟩);{obtain⟨h,v⟩:=(kH.kT (k,w) q).mp j.symm;have h5:=(ZK D ⟨(k,w),h⟩).1;have c:=zA jc v;dsimp only[ZO] at c;rw[<-c] at S;have hd:‖Zz k‖=4*(k:E):=KZ k;have h1:=norm_add_le (Zz k+(D.vR.symm ⟨w,ZF D h⟩).1.1) (-(D.vR.symm ⟨w,ZF D h⟩).1.1);simp only[add_neg_cancel_right,norm_neg] at h1;have h7:(k:E)<(n:E)+1:=by{linarith};have hg:k<n+1:=by{exact_mod_cast h7};omega};{have M:k'=k:=zA jc (kH.kV j);omega}};{intro M;exact xP ⟨(k,w),M,rfl⟩}
    rw[W];exact (qW {k:T | k<=n}).preimage (z7:zh (jc:T×D.W0->T))
 have h9:xw⊆⋃ n,O n:=fun b _=>by
  obtain⟨x,hx⟩:=jU b.1
  cases x with
  | inl p=>refine xG.mpr ⟨⌊‖p.1‖⌋.toNat+1,xO ⟨p,?_,hx⟩⟩;change ‖p.1‖<4*((⌊‖p.1‖⌋.toNat+1:T):E)+2;have hm:=xm ‖p.1‖;have hb:0<=⌊‖p.1‖⌋:=xp.mpr (qo _);have hf:(⌊‖p.1‖⌋.toNat:E)=(⌊‖p.1‖⌋:E):=by{exact_mod_cast xV hb};push_cast;linarith
  | inr p=>exact xG.mpr ⟨p.1,xP ⟨p,show p.1<=p.1 from zQ,hx⟩⟩
 obtain⟨t,ht⟩:=qI.elim_finite_subcover O h2 h9;let N:=t.sup id+1;let e:QZ:=jR 2 ![4*(N:E)+2,0,0]
 have L:∀k:T,1<=‖e-Zz k‖:=fun k=>by
  have h0:|(e-Zz k).ofLp 0|<=‖e-Zz k‖:=by{simpa[jB] using jP (e-Zz k) (0:Fin 3)};have hv:(e-Zz k).ofLp 0=4*((N:E)-(k:E))+2:=by{simp[e,Zz];ring};rw[hv] at h0;by_cases M:k<=N
  . have:(k:E)<=(N:E):=by exact_mod_cast M
    rw[qE (by linarith)] at h0;linarith
  . have:(N:E)+1<=(k:E):=by exact_mod_cast (show N+1<=k by omega)
    rw[qG (by linarith)] at h0;linarith
 let bN:Ku D:=⟨ZV D (e,⟨0,zQ⟩),xO ⟨(e,⟨0,zQ⟩),rfl,rfl,L⟩⟩;have h:bN∈⋃ i∈t,O i:=ht (xx _);simp only[xG] at h;rcases h with⟨n,ha,he⟩;have hi:n<=t.sup id:=Finset.le_sup (f:=id) ha;rcases he with⟨q,S,j⟩ | ⟨⟨k,w⟩,_,j⟩;{have h6:=kH.kU j;rw[h6] at S;change ‖e‖<4*(n:E)+2 at S;have R:‖e‖=4*(N:E)+2:=by{dsimp only[e];rw[KK,qE (by positivity)]};rw[R] at S;have hh:(n:E)+1<=(N:E):=by{exact_mod_cast (show n+1<=N by omega)};linarith}
 . have h4:=(kH.kT (k,w) ((e,⟨0,zQ⟩):Qd)).mp j;obtain⟨h3,v⟩:=h4;have h5:=(ZK D ⟨(k,w),h3⟩).1;have c:=zA jc v;dsimp only[ZO] at c;have hc:=L k;rw[<-c,qm] at hc;have h0:|(e-Zz k).ofLp 0|<=‖e-Zz k‖:=by{simpa[jB] using jP (e-Zz k) (0:Fin 3)};have hv:(e-Zz k).ofLp 0=4*((N:E)-(k:E))+2:=by{simp[e,Zz];ring};rw[hv] at h0
   have h8:2<=‖e-Zz k‖:=by
    by_cases M:k<=N
    . have:(k:E)<=(N:E):=by exact_mod_cast M
      rw[qE (by linarith)] at h0;linarith
    . have:(N:E)+1<=(k:E):=by exact_mod_cast (show N+1<=k by omega)
      rw[qG (by linarith)] at h0;linarith
   rw[<-c,qm] at h8;linarith
def gZ (D:kK)(k:T):kM (xu (Fin 5)) (Ku D):=by
 let P:=D.piece
 let v:P.V->Ku D:=fun w=>
  ⟨Qc D (k,w.1.1),xP ⟨k,w.1.1,rfl,w.1.2,D.vZ w.2⟩⟩
 have R:zh v:=
  (kH.kX.comp (Q.prodMk (kE J))).subtype_mk _
 have h0:xr v:=fun a b h=>
  j8 (j8 (zA jd (kH.kV (zA j9 h))))
 have N:∀S:Set P.V,zD S->zD (v '' S):=fun S hS=>by
  have hs:zD (j9 '' S:Set {w:D.W0 // D.Z0 w}):=P.Za.isOpenMap_subtype_val _ hS;obtain⟨he,hh,hd⟩:=qJ.mp hs;let O:Set D.W0:=he \ D.vP;have hO:zD O:=hh.sdiff (Xo D);have hf:zD (Qc D '' (({k}:Set T)×ˢO)):=kH.kZ ((qW _).prod hO) (fun _ h1 h2=>h1.2.2 h2)
  have hp:v '' S=j9 ⁻¹' (Qc D '' (({k}:Set T)×ˢO)):=by
   ext b;simp only[xA,xB,mem_prod,xE,v];constructor
   . rintro⟨w,hg,rfl⟩
     have ha:w.1.1∈O:=by
      refine⟨?_,D.vZ w.2⟩
      have:w.1∈j9 ⁻¹' he:=hd.symm ▸ ⟨w,hg,rfl⟩
      exact this
     exact⟨(k,w.1.1),⟨rfl,ha⟩,rfl⟩
   . rintro⟨⟨k',w0⟩,⟨rfl,ha⟩,M⟩
     have hr:D.Z0 w0:=by
      rcases b.2 with⟨q,hq,_,_⟩ | ⟨hC,hu,hq,hB,_⟩;{obtain⟨ho,_⟩:=(kH.kT (k',w0) q).mp (M.trans hq);exact qN ho ha.2}
      . have:w0=hu:=zA jd (kH.kV (M.trans hq))
        rwa[this]
     have hm:(⟨w0,hr⟩:{w:D.W0 // D.Z0 w})∈j9 '' S:=hd ▸ ha.1;rcases hm with⟨w,hg,h6⟩;refine⟨w,hg,j8 ?_⟩;have hz:w.1.1=w0:=zA j9 h6;change Qc D (k',w.1.1)=b.1;rw[hz];exact M
  rw[hp];exact hf.preimage J
 let V':Set (Ku D):=xz v;have h8:zD V':=by dsimp only[V'];rw[<-xI];exact N _ zC
 let e:P.V≃ₜV':=kH.v6
  (fun w=>⟨v w,⟨w,rfl⟩⟩) (R.subtype_mk _)
  ⟨fun _ _ h=>h0 (zA j9 h),fun⟨_,w,rfl⟩=>⟨w,rfl⟩⟩
  (fun S hS=>by
   rw[qJ];refine⟨v '' S,N S hS,?_⟩;ext ⟨b,hb⟩;simp only[xB,xA]
   exact⟨fun⟨w,hw,M⟩=>⟨w,hw,j8 M⟩,fun⟨w,hw,M⟩=>⟨w,hw,zA j9 M⟩⟩)
 let cocycle':kN (xu (Fin 5)) V':=
  {ι:=P.cocycle.ι,U:=fun i=>e.symm ⁻¹' P.cocycle.U i,Zd:=fun i=>(P.cocycle.Zd i).preimage e.symm.continuous,cover:=fun x=>P.cocycle.cover (e.symm x),g:=P.cocycle.g,Ze:=P.cocycle.Ze,cocycle:=fun i j l ⟨x,hx⟩=>P.cocycle.cocycle i j l ⟨e.symm x,hx⟩}
 let K':Set (Ku D):=v '' (j9 ⁻¹' P.K)
 have h9:zF K':=by
  have h4:zF (j9 ⁻¹' P.K:Set P.V):=by
   have:P.K=j9 '' (j9 ⁻¹' P.K:Set P.V):=by{ext x;simp only[xA,xB];exact⟨fun hx=>⟨⟨x,P.Zc hx⟩,hx,rfl⟩,fun⟨y,hy,hyeq⟩=>hyeq ▸ hy⟩}
   rw[xR.isCompact_iff,<-this];exact P.Zb
  exact h4.image R
 let base':Ku D:=v ⟨P.base,P.Z8⟩;have c:base'∈V':=⟨⟨P.base,P.Z8⟩,rfl⟩
 have h3:base'∉K':=by
  rintro⟨w,hv,M⟩;have:=h0 M
  have:w.1=P.base:=zA j9 this
  exact P.Z9 (this ▸ hv)
 let loop':Path (⟨base',c⟩:V') ⟨base',c⟩:=
  {toFun:=fun t=>e (P.loop t),continuous_toFun:=e.continuous.comp P.loop.continuous
   source':=by apply j8;change v (P.loop 0)=base';rw[P.loop.source]
   target':=by apply j8;change v (P.loop 1)=base';rw[P.loop.target]}
 refine
  {V:=V',Za:=h8,K:=K',Zb:=h9,Zc:=fun _ ⟨w,_,h6⟩=>⟨w,h6⟩,cocycle:=cocycle',Zg:=P.Zg
   Z7:=fun x hx=>by{change e.symm x∈P.cocycle.U P.Zg;apply P.Z7;intro hK;apply hx;refine⟨e.symm x,hK,?_⟩;exact zA j9 (e.apply_symm_apply x)}
   base:=base'
   Z8:=c
   Z9:=h3
   loop:=loop'
   Z6:=by
    intro h1;apply P.Z6;have h7:e.symm ⟨base',c⟩=⟨P.base,P.Z8⟩:=e.symm_apply_apply _;have h5:(⟨base',c⟩:V')∈cocycle'.U P.Zg:=by{change e.symm ⟨base',c⟩∈P.cocycle.U P.Zg;rw[h7];exact P.Z7 _ P.Z9}
    obtain⟨L',hl⟩:=cocycle'.vB loop'.toContinuousMap
     (show loop'.toContinuousMap 0∈cocycle'.U P.Zg by
      change e.symm (e (P.loop 0))∈P.cocycle.U P.Zg
      rw[e.symm_apply_apply,P.loop.source];exact P.Z7 _ P.Z9) 1
    let L:P.cocycle.Lift P.loop.toContinuousMap:=
     {val:=fun s i hi=>L'.val s i (by change e.symm (e (P.loop s))∈P.cocycle.U i;rwa[e.symm_apply_apply])
      equiv:=fun s i j hi hj=>L'.equiv s i j _ _
      Zf:=fun s=>by
       obtain⟨W,hW,j,hU,hc⟩:=L'.Zf s
       exact⟨W,hW,j,fun t ht=>by have:=hU t ht;change e.symm (e (P.loop t))∈P.cocycle.U j at this;rwa[e.symm_apply_apply] at this,hc⟩}
    have hA:L.val 0 P.Zg (by simpa using P.Z7 ⟨P.base,P.Z8⟩ P.Z9)=1:=hl;have hn:=P.cocycle.vE P.loop L (P.Z7 _ P.Z9) (P.Z7 _ P.Z9);have hk:=cocycle'.vE loop' L' h5 h5;rw[hA,one_mul] at hn;rw[hl,one_mul,h1] at hk
    exact hn.symm.trans hk}
lemma VU (D:kK):Pairwise fun h e=>Disjoint (gZ D h).V (gZ D e).V:=by intro h e i;rw[xH];rintro b ⟨t,rfl⟩ ⟨k,j⟩;have c:=kH.kV (zA j9 j);exact i (zA jc c).symm
lemma refutes_characterization_of_handlePieceData (D:kK):¬(∀(m:T) (_:1<=m) (B:Type) [zl B] [zs B] [zm B] [zr B] [zq (zj E (Fin m)) B],¬zo B->((∃(W:Type) (_:zl W) (_:zs W) (_:zm W) (_:zq (zk (m+1)) W),¬zo W/\zp W/\Nonempty (B≃ₜ(𝓡∂ (m+1)).boundary W))↔(∃(S:Type) (_:zl S) (_:zs S) (_:zm S) (_:zo S) (_:zr S) (_:zq (zj E (Fin m)) S),(∀k:T,Nonempty (((CategoryTheory.Functor.obj (AlgebraicTopology.singularHomologyFunctor AddCommGrpCat.{0} k) (AddCommGrpCat.of z5)).obj (TopCat.of S)) ≅ ((CategoryTheory.Functor.obj (AlgebraicTopology.singularHomologyFunctor AddCommGrpCat.{0} k) (AddCommGrpCat.of z5)).obj (TopCat.of (jk (0:zj E (Fin (m+1))) 1)))))/\∃U:Set S,zD U/\Nonempty (B≃ₜU)))):=by
 intro i
 haveI:zs (X0 D):=g4 D
 haveI:zm (X0 D):=Vy D
 letI:zq (zk 4) (X0 D):=Vq D
 haveI:zs (Ku D):=WA D
 haveI:zm (Ku D):=y8 D
 haveI:zr (Ku D):=yC D
 letI:zq (zj E (Fin 3)) (Ku D):=gM D
 have c:∃(W:Type) (_:zl W) (_:zs W) (_:zm W) (_:zq (zk 4) W),¬zo W/\zp W/\Nonempty (Ku D≃ₜ(𝓡∂ 4).boundary W):=
  ⟨X0 D,qO,qO,qO,Vq D,gp D,wL D,⟨Homeomorph.setCongr (Set.ext fun w=>(wW D w).symm)⟩⟩
 have b:=(i 3 (by omega) (Ku D) (gq D)).mp c;rcases b with⟨S,_,_,_,_,_,_,_,U,h,⟨e⟩⟩;exact KJ 3 (xu (Fin 5)) (Ku D) (gZ D) (VU D) S U h e
end InfiniteSum
end P
namespace P
open Set Topology kI
open scoped Manifold unitInterval
lemma ws:zm Jr:=by
 haveI:zo Jr:=VE
 let j:=fun w:Jr=>
  XH JG ZQ Xm w
 let U:Jr->Set Jr:=fun w=>(j w).choose;have b:∀w,zD (U w):=fun w=>(j w).choose_spec.choose_spec.choose;have h:∀w,w∈U w:=fun w=>(j w).choose_spec.choose_spec.choose_spec.choose_spec.choose
 have v:∀w,zm (U w):=fun w=>by
  have:zm (zk 4):=xR.secondCountableTopology
  have:zm ((j w).choose_spec.choose):=xR.secondCountableTopology
  exact (j w).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose.isInducing.secondCountableTopology
 obtain⟨t,O⟩:=qI.elim_finite_subcover U b (fun w _=>xG.mpr ⟨w,h w⟩);let f:t->Set Jr:=fun w=>U w.1;have c:∀i:t,zD (f i):=fun i=>b i.1;have k:∀i:t,zm (f i):=fun i=>v i.1;have e:∀w:Jr,∃i:t,w∈f i:=fun w=>by{have M:=O (xx w);simp only[xG] at M;rcases M with⟨N,D,L⟩;exact⟨⟨N,D⟩,L⟩};exact Jg f c e k
lemma ZN (t:ZB)(y z:E)(h:y<3\/23<y\/z<3\/7<z):(t,ZH (y,z))∉Qj:=by rintro⟨⟨i,q⟩,_,c⟩;have e:=ZD.injective (zA (jd:ZB×S2->S2) c);have b:=wf (ZG.symm i,q);have k:(Jf (ZG.symm i,q)).2.1=y:=zA jc e;have j:(Jf (ZG.symm i,q)).2.2=z:=zA jd e;rw[k] at b;rw[j] at b;rcases h with h | h | h | h <;> linarith[b.1.1,b.1.2,b.2.1,b.2.2]
lemma J8 (t:ZB)(y z:E)(h:y < -5/2\/ -3/2<y\/z < -5/2\/ -3/2<z):KV (t,Q4 (ZH (y,z)))∉vP:=by rintro⟨x,_,c⟩;have e:=zA (j9:D3->QZ) (zA (jd:ZB×D3->D3) (kH.kU c));dsimp only[QD,Q4] at e;simp only[qe,qb] at e;have b:=ZD.injective (j8 e);have i:‖x.1‖<=1:=zv.mp x.2;have k:|x.1.ofLp 1|<=1:=zK (by simpa[jB] using jP x.1 (1:Fin 3)) i;have j:|x.1.ofLp 2|<=1:=zK (by simpa[jB] using jP x.1 (2:Fin 3)) i;have w:-2+x.1.ofLp 1/2=y:=zA jc b;have v:-2+x.1.ofLp 2/2=z:=zA jd b;rcases h with h | h | h | h <;> linarith[(zH.mp k).1,(zH.mp k).2,(zH.mp j).1,(zH.mp j).2]
lemma Vj:j7 {w:J7 | w.1∉vP}:=by
 classical
 refine⟨X2,Xw,fun w hw=>?_⟩
 let e (t:ZB) (y z:E) (h:(t,ZH (y,z))∉Qj):J7:=
  ⟨KV (t,Q4 (ZH (y,z))),xO ⟨t,ZH (y,z),rfl,fun⟨⟨θ,q⟩,⟨_,hc⟩,j⟩=>h ⟨(θ,q),⟨trivial,⟨⟨q.1,⟨hc.1.le,hc.2.le⟩⟩,trivial,j8 rfl⟩⟩,j⟩⟩⟩
 have c:∀(t:ZB) (y:E),j6 {w:J7 | w.1∉vP}
  (e t y 7.5 (ZN t y 7.5 (xP (xP (xP (by norm_num))))))
  X2:=fun t y=>by
  induction t using k7 with
  | H r=>
   refine⟨
    {toFun:=fun s=>e (((1-s.1)*r+s.1*(1/2:E):E):ZB) ((1-s.1)*y+s.1*12.5) 7.5
      (ZN _ _ 7.5 (xP (xP (xP (by norm_num)))))
     continuous_toFun:=
      (kH.kW.comp ((jS.comp (((Q.sub J).mul Q).add (J.mul Q))).prodMk (Jb.comp (ZD.continuous.comp ((((Q.sub J).mul Q).add (J.mul Q)).prodMk Q))))).subtype_mk _
     source':=by apply j8;dsimp only[e];simp
     target':=by apply j8;dsimp only[e,X2];simp},
     fun s=>J8 _ _ 7.5 (xP (xP (xP (by norm_num))))⟩
 have R:∀(t:ZB) (y1 z1 y2 z2:E) (h1:(t,ZH (y1,z1))∉Qj) (h2:(t,ZH (y2,z2))∉Qj) (hJ:∀s:I,(t,ZH ((1-s.1)*y1+s.1*y2,(1-s.1)*z1+s.1*z2))∉Qj) (hQ:∀s:I,KV (t,Q4 (ZH ((1-s.1)*y1+s.1*y2,(1-s.1)*z1+s.1*z2)))∉vP),j6 {w:J7 | w.1∉vP} (e t y1 z1 h1) (e t y2 z2 h2):=fun t y1 z1 y2 z2 h1 h2 hJ hQ=>
  ⟨
   {toFun:=fun s=>e t ((1-s.1)*y1+s.1*y2) ((1-s.1)*z1+s.1*z2) (hJ s),continuous_toFun:=(kH.kW.comp (Q.prodMk (Jb.comp (ZD.continuous.comp ((((Q.sub J).mul Q).add (J.mul Q)).prodMk (((Q.sub J).mul Q).add (J.mul Q))))))).subtype_mk _
    source':=by apply j8;dsimp only[e];simp
    target':=by apply j8;dsimp only[e];simp},hQ⟩
 have hi:∀(M:D2) (q0:Q2) (hy:q0.1∈JM),
  j6 {w:J7 | w.1∉vP} ⟨wR (M,q0),xP ⟨M,q0,rfl,hy⟩⟩ X2:=by
  let hF:Circle×Q2->E:=fun p=>(Jf (ZG.symm p.1,ZM p.2)).2.2
  have hT:zh hF:=
   kF (kF (wd.comp ((ZG.symm.continuous.comp z7).prodMk (QV.comp z6))))
  have lH:(xw:Set (Circle×Q2)).Nonempty:=
   ⟨(1,⟨(0,0),by norm_num,by norm_num⟩),trivial⟩
  obtain⟨⟨hf,L⟩,_,lI⟩:=qI.exists_isMaxOn lH hT.continuousOn;set hr:ZB:=(Jf (ZG.symm hf,ZM L)).1;set hq:E:=(Jf (ZG.symm hf,ZM L)).2.1;set hj:E:=(Jf (ZG.symm hf,ZM L)).2.2;have l7:=wf (ZG.symm hf,ZM L)
  have hx:L.1∈JM:=by
   rw[ZT];have hA:‖Zy L.1‖<=1/4:=(QN L.1).mp L.2;by_contra l6;have lq:‖Zy L.1‖<1/4:=zN hA l6
   have hO:zD (o '' (xw×ˢ{q:Q6 | q.1∈Qz})):=
    Xm _ (zC.prod (by
     have:{q:Q6 | q.1∈Qz}={q:Q6 | ‖Zy q.1‖<1/4}:=by{ext q;exact Q9 q.1}
     rw[this];exact zB (z8.comp (Zy.continuous.comp J)) Q))
   have lc:zD ((fun z':E=>(hr,ZH (hq,z'))) ⁻¹' (o '' (xw×ˢ{q:Q6 | q.1∈Qz}))):=hO.preimage (Q.prodMk (ZD.continuous.comp (Q.prodMk z9)));have lV:hj∈(fun z':E=>(hr,ZH (hq,z'))) ⁻¹' (o '' (xw×ˢ{q:Q6 | q.1∈Qz})):=⟨(hf,ZM L),⟨trivial,(Q9 L.1).mpr lq⟩,rfl⟩;obtain⟨ε,hX,hW⟩:=jl.mp lc hj lV;have lU:hj+ε/2∈jj hj ε:=by{rw[jh,jE];simp[qF (half_pos hX)];linarith};obtain⟨⟨hl,q'⟩,⟨_,l4⟩,j⟩:=hW lU;let hG:Q2:=⟨q'.1,⟨l4.1.le,l4.2.le⟩⟩;have lw:hF (hl,hG)<=hj:=lI (xx (hl,hG));have hH:hF (hl,hG)=hj+ε/2:=zA jd (ZD.injective (zA (jd:ZB×S2->S2) j));linarith
  let h8:D2:=⟨hf.1,zv.mpr (qv (jN hf))⟩;have lY:wR (h8,L)=KV (hr,Q4 (ZH (hq,hj))):=by{have hB:=kJ.vA (o:=o) (vO:=ZQ) h8 L (jN hf);have hZ:ZC h8.1=hf:=j8 (Q8 (jN hf));rw[hZ] at hB;exact hB}
  have lS:j6 {w:J7 | w.1∉vP} ⟨wR (h8,L),xP ⟨h8,L,rfl,hx⟩⟩
   (e hr hq 7.5 (ZN hr hq 7.5 (xP (xP (xP (by norm_num)))))):=by
   have lg:∀s:I,(hr,ZH (hq,(1-s.1)*hj+s.1*7.5))∉
    o '' (xw×ˢ{q:Q6 | q.1∈Qz}):=fun s ⟨⟨hl,q'⟩,⟨_,hc⟩,j⟩=>by
    let hG:Q2:=⟨q'.1,⟨hc.1.le,hc.2.le⟩⟩;have lw:hF (hl,hG)<=hj:=lI (xx (hl,hG));have hH:hF (hl,hG)=(1-s.1)*hj+s.1*7.5:=zA jd (ZD.injective (zA (jd:ZB×S2->S2) j));have me:hj<=7:=l7.2.2;by_cases hm:s.1=0;{rw[hm] at hH;simp only[qe,one_mul,qj,qf] at hH;have hC:o (hl,q')=o (hf,ZM L):=by{rw[j];refine jb rfl ?_;dsimp only[o];congr 1;exact jb rfl (by simp[hm];rfl)};have m9:q'=ZM L:=zA jd (ZQ hC);rw[m9] at hc;have h1:=(Q9 L.1).mp hc;have h2:=(ZT L.1).mp hx;linarith};{have mn:0<s.1:=zN s.2.1 (Ne.symm hm);nlinarith}
   refine⟨
    {toFun:=fun s=>⟨KV (hr,Q4 (ZH (hq,(1-s.1)*hj+s.1*7.5))),xO ⟨hr,ZH (hq,(1-s.1)*hj+s.1*7.5),rfl,lg s⟩⟩,continuous_toFun:=(kH.kW.comp (Q.prodMk (Jb.comp (ZD.continuous.comp (Q.prodMk (((Q.sub J).mul Q).add (J.mul Q))))))).subtype_mk _
     source':=by apply j8;dsimp only;simp[lY]
     target':=by apply j8;dsimp only[e];simp},
     fun s=>J8 hr hq _ (xP (xO (by linarith[l7.1.1])))⟩
  intro M q0 hy;have hL:∀(z:D2) (q:Q2),wR (z,q)∉vP:=fun z q ⟨x,_,h5⟩=>by{obtain⟨_,lJ⟩:=(kH.kT (z,q) _).mp h5.symm;apply Ji ⟨x.1,zw.mpr (zL (zv.mp x.2) (by norm_num))⟩;have ht:=zA (jc:ZB×D3->ZB) lJ;have hv:=zA (j9:D3->QZ) (zA (jd:ZB×D3->D3) lJ);dsimp only[ZR,QD,Q4] at ht hv;simp only[qe,qb] at hv;exact⟨(ZC z.1,ZM q),⟨trivial,⟨q,trivial,rfl⟩⟩,jb ht (j8 hv)⟩};have lE:Joined M h8:=by{obtain⟨γ,m1⟩:=((qZ (0:z4) 1).isPathConnected ⟨0,jg zP⟩).joinedIn M.1 M.2 h8.1 h8.2;exact⟨{toFun:=fun s=>⟨γ s,m1 s⟩,continuous_toFun:=γ.continuous.subtype_mk m1,source':=j8 γ.source,target':=j8 γ.target}⟩};have lu:Joined (ZC (Zy q0.1)) (ZC (Zy L.1)):=xQ _ _;rcases lE with⟨hN⟩;rcases lu with⟨hS⟩
  have li:j6 {w:J7 | w.1∉vP} ⟨wR (M,q0),xP ⟨M,q0,rfl,hy⟩⟩
   ⟨wR (h8,L),xP ⟨h8,L,rfl,hx⟩⟩:=by
   let hd:I->Q2:=fun s=>
    ⟨Zy.symm (((1/4:E):z4)*(hS s).1),by
     rw[QN,Zy.apply_symm_apply,qa,jr,
      jA (by norm_num),jN,mul_one]⟩
   have l3:∀s:I,(hd s).1∈JM:=fun s=>by
    rw[ZT];dsimp only[hd]
    rw[Zy.apply_symm_apply,qa,jr,
     jA (by norm_num),jN,mul_one]
   have lb:hd 0=q0:=by
    apply j8;dsimp only[hd];rw[hS.source];have lG:‖Zy q0.1‖=1/4:=(ZT q0.1).mp hy;have l6:Zy q0.1≠0:=qp.mp (by linarith)
    have lh:((1/4:E):z4)*(ZC (Zy q0.1)).1=Zy q0.1:=by
     rw[Q1 l6,lG,<-mul_assoc,
      show ((1/4:E):z4)*((1/4:E):z4)⁻¹=1 by norm_num,one_mul]
    rw[lh,Zy.symm_apply_apply]
   have la:hd 1=L:=by
    apply j8;dsimp only[hd];rw[hS.target];have lF:‖Zy L.1‖=1/4:=(ZT L.1).mp hx;have l6:Zy L.1≠0:=qp.mp (by linarith)
    have lh:((1/4:E):z4)*(ZC (Zy L.1)).1=Zy L.1:=by
     rw[Q1 l6,lF,<-mul_assoc,
      show ((1/4:E):z4)*((1/4:E):z4)⁻¹=1 by norm_num,one_mul]
    rw[lh,Zy.symm_apply_apply]
   refine⟨
    {toFun:=fun s=>⟨wR (hN s,hd s),xP ⟨hN s,hd s,rfl,l3 s⟩⟩,continuous_toFun:=(kH.kX.comp (hN.continuous.prodMk ((Zy.symm.continuous.comp (Q.mul (kE hS.continuous))).subtype_mk _))).subtype_mk _
     source':=by apply j8;dsimp only;rw[hN.source,lb]
     target':=by apply j8;dsimp only;rw[hN.target,la]},
     fun s=>hL (hN s) (hd s)⟩
  exact (li.trans lS).trans (c hr hq)
 rcases w with⟨mq,(⟨N,u0,rfl,hE⟩ | ⟨M,q0,rfl,hy⟩)⟩
 .
  by_cases lN:(N,u0)∈Qj
  .
   rcases lN with⟨⟨θ,q⟩,⟨_,⟨q0,_,hU⟩⟩,j⟩;dsimp only at hU
   have m5:q0.1∈JM:=by
    rw[ZT];have hA:‖Zy q0.1‖<=1/4:=(QN q0.1).mp q0.2
    have ma:¬(‖Zy q0.1‖<1/4):=fun h=>
     hE ⟨(θ,q),⟨trivial,hU ▸ (Q9 q0.1).mpr h⟩,j⟩
    linarith
   let M:D2:=⟨θ.1,zv.mpr (qv (jN θ))⟩;have hB:=kJ.vA (o:=o) (vO:=ZQ) M q0 (jN θ);have hZ:ZC M.1=θ:=j8 (Q8 (jN θ));rw[hZ,hU,j] at hB;have h5:(⟨KV (N,Q4 u0),xO ⟨N,u0,rfl,hE⟩⟩:J7)=⟨wR (M,q0),xP ⟨M,q0,rfl,m5⟩⟩:=j8 hB.symm;rw[h5];exact (hi M q0 m5).symm
  .
   by_cases lp:u0.1.ofLp 2<1
   . set O:=(wn.symm ⟨u0,lp⟩).1;set M:=(wn.symm ⟨u0,lp⟩).2;have hI:u0=ZH (O,M):=by{have:=zA j9 (wn.apply_symm_apply ⟨u0,lp⟩);exact this.symm};have hp:(N,ZH (O,M))∉Qj:=hI ▸ lN
     have h5:(⟨KV (N,Q4 u0),xO ⟨N,u0,rfl,hE⟩⟩:J7)=e N O M hp:=
      j8 (by dsimp only[e];rw[hI])
     rw[h5];apply JoinedIn.symm;by_cases ly:0<O
     .
      by_cases ll:∃s:I,(N,ZH (O,(1-s.1)*M+s.1*7.5))∈Qj
      .
       let S:Set E:={s:E | s∈xJ (0:E) 1/\(N,ZH (O,(1-s)*M+s*7.5))∈Qj};have lZ:S.Nonempty:=by{rcases ll with⟨s,hs⟩;exact⟨s.1,s.2,hs⟩};have hK:BddBelow S:=⟨0,fun _ hs=>hs.1.1⟩
       have m0:zE S:=
        qK.inter (VA.preimage (Q.prodMk (ZD.continuous.comp (Q.prodMk (((Q.sub z9).mul Q).add (z9.mul Q))))))
       let s0:E:=sInf S;have h6:s0∈S:=m0.csInf_mem lZ hK;have lt:0<s0:=zN h6.1.1 (fun h0=>hp (by simpa[<-h0] using h6.2))
       have hu:(N,ZH (O,(1-s0)*M+s0*7.5))∉
        o '' (xw×ˢ{q:Q6 | q.1∈Qz}):=by
        intro lk
        have hO:zD (o '' (xw×ˢ{q:Q6 | q.1∈Qz})):=
         Xm _ (zC.prod (by
          have:{q:Q6 | q.1∈Qz}={q:Q6 | ‖Zy q.1‖<1/4}:=by{ext q;exact Q9 q.1}
          rw[this];exact zB (z8.comp (Zy.continuous.comp J)) Q))
        have lc:zD ((fun s:E=>(N,ZH (O,(1-s)*M+s*7.5))) ⁻¹' (o '' (xw×ˢ{q:Q6 | q.1∈Qz}))):=
         hO.preimage (Q.prodMk (ZD.continuous.comp (Q.prodMk (((Q.sub z9).mul Q).add (z9.mul Q)))))
        obtain⟨ε,hX,hW⟩:=jl.mp lc s0 lk;let s':E:=max 0 (s0-ε/2);have lB:s'<s0:=qV lt (by linarith);have l8:s'∈jj s0 ε:=by{rw[jh,jE,qC];exact⟨by linarith[qU (0:E) (s0-ε/2)],by linarith⟩};have lC:s'∈S:=by{refine⟨⟨qT _ _,zK lB.le h6.1.2⟩,?_⟩;rcases hW l8 with⟨⟨hl,q'⟩,⟨_,hc⟩,j⟩;exact⟨(hl,q'),⟨trivial,⟨⟨q'.1,⟨hc.1.le,hc.2.le⟩⟩,trivial,j8 rfl⟩⟩,j⟩};have:=csInf_le hK lC;linarith
       rcases h6.2 with⟨⟨hM,qs⟩,⟨_,⟨hn,_,l9⟩⟩,lx⟩;dsimp only at l9
       have lD:hn.1∈JM:=by
        rw[ZT];have hA:‖Zy hn.1‖<=1/4:=(QN hn.1).mp hn.2
        have ma:¬(‖Zy hn.1‖<1/4):=fun h=>
         hu ⟨(hM,qs),⟨trivial,l9 ▸ (Q9 hn.1).mpr h⟩,lx⟩
        linarith
       let hP:D2:=⟨hM.1,zv.mpr (qv (jN hM))⟩;have lX:wR (hP,hn)=KV (N,Q4 (ZH (O,(1-s0)*M+s0*7.5))):=by{have hB:=kJ.vA (o:=o) (vO:=ZQ) hP hn (jN hM);have hZ:ZC hP.1=hM:=j8 (Q8 (jN hM));rw[hZ,l9,lx] at hB;exact hB}
       have lj:j6 {w:J7 | w.1∉vP}
        (e N O M hp) ⟨wR (hP,hn),xP ⟨hP,hn,rfl,lD⟩⟩:=by
        have l0:∀u:I,(N,ZH (O,(1-u.1*s0)*M+(u.1*s0)*7.5))∉
         o '' (xw×ˢ{q:Q6 | q.1∈Qz}):=fun u=>by
         by_cases m3:u.1=1;{rw[m3,one_mul];exact hu};{have lq:u.1*s0<s0:=by{nlinarith[zN u.2.2 m3]};intro lk;have lT:u.1*s0∈S:=by{refine⟨⟨qA u.2.1 h6.1.1,mul_le_one₀ u.2.2 h6.1.1 h6.1.2⟩,?_⟩;rcases lk with⟨⟨hl,q'⟩,⟨_,hc⟩,j⟩;exact⟨(hl,q'),⟨trivial,⟨⟨q'.1,⟨hc.1.le,hc.2.le⟩⟩,trivial,j8 rfl⟩⟩,j⟩};have:=csInf_le hK lT;linarith}
        refine⟨
         {toFun:=fun u=>⟨KV (N,Q4 (ZH (O,(1-u.1*s0)*M+(u.1*s0)*7.5))),xO ⟨N,ZH (O,(1-u.1*s0)*M+(u.1*s0)*7.5),rfl,l0 u⟩⟩,continuous_toFun:=(kH.kW.comp (Q.prodMk (Jb.comp (ZD.continuous.comp (Q.prodMk (((Q.sub (J.mul Q)).mul Q).add ((J.mul Q).mul Q))))))).subtype_mk _
          source':=by apply j8;dsimp only[e];simp
          target':=by apply j8;dsimp only;simp[lX]},
          fun u=>J8 N O _ (xP (xO (by linarith)))⟩
       exact lj.trans (hi hP hn lD)
      .
       push Not at ll
       exact (R N O M O 7.5 hp
        (ZN N O 7.5 (xP (xP (xP (by norm_num)))))
        (fun s=>by simpa[show (1-s.1)*O+s.1*O=O by ring] using ll s)
        (fun s=>J8 N _ _ (xP (xO (by nlinarith[s.2.1,s.2.2]))))).trans
        (c N O)
     .
      have lz:O<=0:=qt ly
      have h9:∀(W:ZB) (y1 z1:E) (mi:y1<=0) (h7:y1 < -5/2\/ -3/2<y1\/ -3/2<z1\/z1 < -5/2),j6 {w:J7 | w.1∉vP}
       (e W y1 z1 (ZN W y1 z1 (xO (by linarith)))) X2:=fun W y1 z1 mi h7=>by
       have lr:(W,ZH (y1,z1))∉Qj:=
        ZN W y1 z1 (xO (by linarith))
       have lO:(W,ZH (y1,7.5))∉Qj:=
        ZN W y1 7.5 (xP (xP (xP (by norm_num))))
       rcases h7 with h | h | h | h
       . exact (R W y1 z1 y1 7.5 lr lO
          (fun s=>ZN W _ _ (xO (by nlinarith[s.2.1,s.2.2])))
          (fun s=>J8 W _ _ (xO (by nlinarith[s.2.1,s.2.2])))).trans (c W y1)
       . exact (R W y1 z1 y1 7.5 lr lO
          (fun s=>ZN W _ _ (xO (by nlinarith[s.2.1,s.2.2])))
          (fun s=>J8 W _ _ (xP (xO (by nlinarith[s.2.1,s.2.2]))))).trans (c W y1)
       . exact (R W y1 z1 y1 7.5 lr lO
          (fun s=>ZN W _ _ (xO (by nlinarith[s.2.1,s.2.2])))
          (fun s=>J8 W _ _ (xP (xP (xP (by
           by_cases hm:s.1=0;{rw[hm];linarith}
           . have mr:0<s.1:=zN s.2.1 (Ne.symm hm)
             nlinarith[s.2.2])))))).trans (c W y1)
       .
        have m6:(W,ZH (-3,z1))∉Qj:=
         ZN W (-3) z1 (xO (by norm_num))
        have md:(W,ZH (-3,7.5))∉Qj:=
         ZN W (-3) 7.5 (xP (xP (xP (by norm_num))))
        exact ((R W y1 z1 (-3) z1 lr m6
         (fun s=>ZN W _ _ (xO (by nlinarith[s.2.1,s.2.2])))
         (fun s=>J8 W _ _ (xP (xP (xO (by nlinarith[s.2.1,s.2.2])))))).trans
         (R W (-3) z1 (-3) 7.5 m6 md
          (fun s=>ZN W _ _ (xO (by nlinarith[s.2.1,s.2.2])))
          (fun s=>J8 W _ _ (xO (by nlinarith[s.2.1,s.2.2]))))).trans (c W (-3))
      by_cases h7:O < -5/2\/ -3/2<O\/ -3/2<M\/M < -5/2;{exact h9 N O M lz h7}
      .
       push Not at h7;by_cases lo:∃r0:E,(r0:ZB)=N/\|r0|<=1/4
       . rcases lo with⟨r0,l2,l1⟩;let v0:QZ:=jR 2 ![4*r0,2*(O+2),2*(M+2)];have mf:1<‖v0‖:=by{by_contra hA;push Not at hA;have hR:KV (N,Q4 (ZH (O,M)))∈vP:=by{refine⟨⟨v0,zv.mpr hA⟩,trivial,?_⟩;dsimp only[QD,Q4];congr 1;apply jb;{simp only[v0,jQ,jm];rw[show 4*r0/4=r0 by ring,l2]};{apply j8;simp only[qe,qb];congr 2;exact jb (by simp[v0]) (by simp[v0])}};exact hw (by rw[<-hI] at hR;exact hR)}
         have hh:j6 {w:J7 | w.1∉vP} (e N O M hp)
          (e (((3*r0:E):ZB)) (-2+3*(O+2)) (-2+3*(M+2))
           (ZN _ _ _ (xO (by linarith[h7.1,h7.2.1])))):=by
          have l5:∀s:I,KV (((1+2*s.1)*r0:E),Q4 (ZH (-2+(1+2*s.1)*(O+2),-2+(1+2*s.1)*(M+2))))∉
           vP:=fun s ⟨x,_,h5⟩=>by
           have hC:=kH.kU h5;have hg:=zA (jc:ZB×D3->ZB) hC;have hv:=zA (j9:D3->QZ) (zA (jd:ZB×D3->D3) hC);dsimp only[QD,Q4] at hg hv;simp only[qe,qb] at hv;have m2:=ZD.injective (j8 hv);have lm:‖x.1‖<=1:=zv.mp x.2;have lA:|x.1.ofLp 0|<=1:=zK (by simpa[jB] using jP x.1 (0:Fin 3)) lm;obtain⟨k,hk⟩:=JC.mp hg;have lL:k=0:=by{have h1:=zH.mp lA;have h2:=zH.mp l1;have lK:(-1:E)<(k:E):=by{nlinarith[s.2.1,s.2.2]};have lM:(k:E)<1:=by{nlinarith[s.2.1,s.2.2]};have mb:-1<k:=by{exact_mod_cast lK};have mc:k<1:=by{exact_mod_cast lM};omega};have hY:x.1.ofLp 0=(1+2*s.1)*(4*r0):=by{rw[lL] at hk;push_cast at hk;linarith};have ml:x.1.ofLp 1=(1+2*s.1)*(2*(O+2)):=by{have:=zA jc m2;linarith};have mj:x.1.ofLp 2=(1+2*s.1)*(2*(M+2)):=by{have:=zA jd m2;linarith};have lR:x.1=(1+2*s.1)•v0:=by{ext i;fin_cases i;{simp[v0,hY]};{simp[v0,ml]};{simp[v0,mj]}};rw[lR,q9,jA (by linarith[s.2.1])] at lm;nlinarith[s.2.1]
          refine⟨
           {toFun:=fun s=>e (((1+2*s.1)*r0:E):ZB) (-2+(1+2*s.1)*(O+2)) (-2+(1+2*s.1)*(M+2))
             (ZN _ _ _ (xO (by nlinarith[s.2.1,s.2.2,h7.1,h7.2.1])))
            continuous_toFun:=
             (kH.kW.comp ((jS.comp ((Q.add (Q.mul J)).mul Q)).prodMk (Jb.comp (ZD.continuous.comp ((Q.add ((Q.add (Q.mul J)).mul Q)).prodMk (Q.add ((Q.add (Q.mul J)).mul Q))))))).subtype_mk _
            source':=by apply j8;dsimp only[e];simp[l2]
            target':=by apply j8;dsimp only[e];norm_num},l5⟩
         have lQ:(|3*(2*(O+2))| > 1\/|3*(2*(M+2))| > 1)\/|3*r0| > 1/4:=by{by_contra h;push Not at h;have m4:‖v0‖^2<=1/3:=by{rw[jM,xq];simp only[v0,jQ,jm,jn,jo,jp,jq,jB,qn];have h1:=zH.mp h.1.1;have h2:=zH.mp h.1.2;have h3:=zH.mp h.2;nlinarith};nlinarith[qo v0]};rcases lQ with (mh | mg) | mm;{refine hh.trans (h9 _ _ _ (by linarith[h7.2.1]) ?_);rcases qD.mp mh with h | h;{exact xP (xO (by linarith))};{exact xO (by linarith)}};{refine hh.trans (h9 _ _ _ (by linarith[h7.2.1]) ?_);rcases qD.mp mg with h | h;{exact xP (xP (xO (by linarith)))};{exact xP (xP (xP (by linarith)))}}
         .
          refine hh.trans ((R _ _ _ (-2+3*(O+2)) 7.5
           (ZN _ _ _ (xO (by linarith[h7.2.1])))
           (ZN _ _ 7.5 (xP (xP (xP (by norm_num)))))
           (fun s=>ZN _ _ _ (xO (by nlinarith[s.2.1,s.2.2,h7.2.1])))
           (fun s ⟨x,_,h5⟩=>by
            have hg:=zA (jc:ZB×D3->ZB) (kH.kU h5);dsimp only[QD] at hg;have hY:|x.1.ofLp 0|<=1:=zK (by simpa[jB] using jP x.1 (0:Fin 3)) (zv.mp x.2);obtain⟨k,hk⟩:=JC.mp hg;have lL:k=0:=by{have h1:=zH.mp hY;have h2:=zH.mp l1;have lK:(-1:E)<(k:E):=by{linarith};have lM:(k:E)<1:=by{linarith};have mb:-1<k:=by{exact_mod_cast lK};have mc:k<1:=by{exact_mod_cast lM};omega};rw[lL] at hk;push_cast at hk;have h1:=zH.mp hY
            rcases qD.mp mm with h | h <;> linarith)).trans (c _ _))
       .
        refine (R N O M O 7.5 hp
         (ZN N O 7.5 (xP (xP (xP (by norm_num)))))
         (fun s=>ZN N _ _ (xO (by nlinarith[s.2.1,s.2.2])))
         (fun s ⟨x,_,h5⟩=>by
          have hg:=zA (jc:ZB×D3->ZB) (kH.kU h5);dsimp only[QD] at hg;have hY:|x.1.ofLp 0|<=1:=zK (by simpa[jB] using jP x.1 (0:Fin 3)) (zv.mp x.2)
          exact lo ⟨x.1.ofLp 0/4,hg,by rw[abs_div,qF (by norm_num:(0:E)<4)];linarith⟩)).trans
         (c N O)
   .
    have ln:u0.1.ofLp 2=1:=by{have hA:|u0.1.ofLp 2|<=1:=by{have:=jP u0.1 (2:Fin 3);rw[jB,zu.mp u0.2] at this;exact this};linarith[(zH.mp hA).2,qw.mp lp]};have ls:u0.1=jR 2 ![0,0,1]:=by{have m4:(u0.1.ofLp 0)^2+(u0.1.ofLp 1)^2+(u0.1.ofLp 2)^2=1:=by{have h1:‖u0.1‖^2=1:=by{rw[zu.mp u0.2];norm_num};rw[jM,xq] at h1;simpa only [jB,qn] using h1};rw[ln] at m4;have h0:u0.1.ofLp 0=0:=by{nlinarith};have h1:u0.1.ofLp 1=0:=by{nlinarith};ext i;fin_cases i;{simp[h0]};{simp[h1]};{simp[ln]}}
    let he:I->QZ:=fun s=>
     let a:=12.5*s.1;let b:=7.5*s.1+(1-s.1);let D:=a^2+b^2+s.1^2
     jR 2 ![2*a*s.1/D,2*b*s.1/D,(a^2+b^2-s.1^2)/D]
    have ho:∀s:I,0<(12.5*s.1)^2+(7.5*s.1+(1-s.1))^2+s.1^2:=fun s=>by
     by_cases h0:s.1=0;{rw[h0];norm_num}
     . have:0<s.1^2:=sq_pos_of_ne_zero h0;nlinarith[sq_nonneg (12.5*s.1),sq_nonneg (7.5*s.1+(1-s.1))]
    have ld:∀s:I,‖he s‖=1:=fun s=>by{have hD:=(ho s).ne';rw[jL];have m7:∑ i:Fin 3,‖(he s).ofLp i‖^2=1:=by{rw[xq];dsimp only[he];simp only[jm,jn,jo,jp,jq,jB,qn];set D:=(12.5*s.1)^2+(7.5*s.1+(1-s.1))^2+s.1^2;have lP:D^2≠0:=pow_ne_zero 2 hD;rw[j2,j2,j2,<-add_div,<-add_div,div_eq_one_iff_eq lP];dsimp only[D];ring};rw[m7,jG]};let h4:I->S2:=fun s=>⟨he s,zu.mpr (ld s)⟩;have hV:zh h4:=by{have ha:zh (fun s:I=>(12.5:E)*s.1):=Q.mul J;have hb:zh (fun s:I=>(7.5:E)*s.1+(1-s.1)):=(Q.mul J).add (Q.sub J);have hD:zh (fun s:I=>((12.5:E)*s.1)^2+((7.5:E)*s.1+(1-s.1))^2+s.1^2):=((ha.pow 2).add (hb.pow 2)).add (J.pow 2);refine j4 ((jK (Fin 3) E).symm.continuous.comp ?_) _;rw[zb];intro i;fin_cases i;{exact ((Q.mul ha).mul J).div hD (fun s=>(ho s).ne')};{exact ((Q.mul hb).mul J).div hD (fun s=>(ho s).ne')};{exact (((ha.pow 2).add (hb.pow 2)).sub (J.pow 2)).div hD (fun s=>(ho s).ne')}}
    have hz:∀s:I,0<s.1->h4 s=ZH (12.5,7.5+(1-s.1)/s.1):=fun s hs=>by
     apply j8;ext i;have mo:=(ho s).ne';have lP:(12.5:E)^2+(7.5+(1-s.1)/s.1)^2+1≠0:=by{positivity};have m8:s.1≠0:=hs.ne';change (he s).ofLp i=(Jp (12.5,7.5+(1-s.1)/s.1)).ofLp i;dsimp only[he,Jp]
     fin_cases i <;>
      (dsimp;rw[div_eq_div_iff mo lP];field_simp[m8])
    have lf:∀s:I,(N,h4 s)∉Qj:=fun s=>by
     by_cases hm:s.1=0;{rintro⟨⟨θ,q⟩,_,j⟩;have h2:=zA (fun v:QZ=>v.ofLp 2) (zA (j9:S2->QZ) (zA (jd:ZB×S2->S2) j));change (Jp (Jf (ZG.symm θ,q)).2).ofLp 2=(h4 s).1.ofLp 2 at h2;have lq:(Jp (Jf (ZG.symm θ,q)).2).ofLp 2<1:=Kd _;have h1:(h4 s).1.ofLp 2=1:=by{simp[h4,he,hm]};linarith}
     . rw[hz s (zN s.2.1 (Ne.symm hm))]
       exact ZN N 12.5 _ (xP (xP (xP (by
        have:0<=(1-s.1)/s.1:=qB (by linarith[s.2.2]) s.2.1;linarith))))
    have lv:∀s:I,KV (N,Q4 (h4 s))∉vP:=fun s=>by{by_cases hm:s.1=0;{rintro⟨x,_,h5⟩;have hv:=zA (j9:D3->QZ) (zA (jd:ZB×D3->D3) (kH.kU h5));dsimp only[QD,Q4] at hv;simp only[qe,qb] at hv;have h2:=zA (fun v:QZ=>v.ofLp 2) hv;change (Jp (-2+x.1.ofLp 1/2,-2+x.1.ofLp 2/2)).ofLp 2=(h4 s).1.ofLp 2 at h2;have lq:=Kd (-2+x.1.ofLp 1/2,-2+x.1.ofLp 2/2);have h1:(h4 s).1.ofLp 2=1:=by{simp[h4,he,hm]};linarith};{rw[hz s (zN s.2.1 (Ne.symm hm))];exact J8 N 12.5 _ (xP (xO (by norm_num)))}}
    have lW:j6 {w:J7 | w.1∉vP} ⟨KV (N,Q4 u0),xO ⟨N,u0,rfl,hE⟩⟩
     (e N 12.5 7.5 (ZN N 12.5 7.5 (xP (xP (xP (by norm_num)))))):=
     ⟨
      {toFun:=fun s=>⟨KV (N,Q4 (h4 s)),xO ⟨N,h4 s,rfl,fun⟨⟨θ,q⟩,⟨_,hc⟩,j⟩=>lf s ⟨(θ,q),⟨trivial,⟨⟨q.1,⟨hc.1.le,hc.2.le⟩⟩,trivial,j8 rfl⟩⟩,j⟩⟩⟩,continuous_toFun:=(kH.kW.comp (Q.prodMk (Jb.comp hV))).subtype_mk _
       source':=by{apply j8;dsimp only;congr 1;refine jb rfl ?_;apply j8;dsimp only[Q4,h4];rw[ls];ext i;fin_cases i <;> simp[he]}
       target':=by
        apply j8;dsimp only[e];congr 1;refine jb rfl ?_
        exact zA Q4 (by simpa using hz 1 qM)},
      lv⟩
    exact (lW.trans (c N 12.5)).symm
 .
  exact (hi M q0 hy).symm
def WL (D:kL):kM (xu (Fin 5)) J7:=by
 let V:Set J7:=yxᶜ;have e:zD V:=yW.isOpen_compl;let K:Set J7:=j9 ⁻¹' Yf
 have h:zF K:=by
  haveI:zo Jr:=VE
  have W:zE K:=yJ.preimage J
  haveI:zo J7:=qY.mp (KL.isCompact)
  exact W.isCompact
 have L:K⊆V:=fun x k h0=>by{have O:x∈X9:=yF h0;exact O k}
 let c:kN (xu (Fin 5)) V:=
  {ι:=(QF D).ι,U:=fun i=>j9 ⁻¹' (QF D).U i,Zd:=fun i=>((QF D).Zd i).preimage J,cover:=fun x=>(QF D).cover x.1,g:=(QF D).g,Ze:=(QF D).Ze,cocycle:=fun i j l ⟨x,k⟩=>(QF D).cocycle i j l ⟨x.1,k⟩}
 let b:Path (⟨X2,Xw⟩:V) (⟨X2,Xw⟩:V):=
  {toFun:=fun s=>⟨J1 s,yd s⟩,continuous_toFun:=J1.continuous.subtype_mk _,source':=j8 J1.source,target':=j8 J1.target}
 refine
  {V:=V,Za:=e,K:=K,Zb:=h,Zc:=L,cocycle:=c,Zg:=none,Z7:=fun x k=>k,base:=X2,Z8:=Xw,Z9:=Qt,loop:=b
   Z6:=by
    intro h1;apply VF D;have M:b.toContinuousMap 0∈c.U none:=by{change J1 0∈X9;rw[J1.source];exact Qt};obtain⟨N,v⟩:=c.vB b.toContinuousMap M 1
    let LB:(QF D).Lift J1.toContinuousMap:=
     {val:=fun s i R=>N.val s i R,equiv:=fun s i j R hj=>N.equiv s i j R hj,Zf:=fun s=>N.Zf s}
    have w:=(QF D).vE J1 LB (i₀:=none) Qt (i₁:=none) Qt;have t:=c.vE b N (i₀:=none) Qt (i₁:=none) Qt;rw[v,one_mul,h1] at t;have S:LB.val 0 none (by change J1 0∈X9;rw[J1.source];exact Qt)=1:=v;rw[S,one_mul] at w
    exact w.symm.trans t}
def mazurHandlePieceData (D:kL):kK where
 W0:=Jr
 Z1:=qO
 Z2:=yO
 Z3:=ws
 Z4:=VE
 Z5:=w7 o JG ZQ ⟨yg⟩
 Z0:=Qn o ZQ
 vY:=KL
 vX:=XH JG ZQ Xm
 vQ:=QD
 vU:=yV
 vR:=Y7
 vS:=fun _=>rfl
 vT:=yo
 vP:=vP
 vV:=rfl
 vW:=Vj
 piece:=WL D
 vZ:=fun _ h=>h
end P
namespace P
structure kR where
 a0:Fin 5
 a1:Fin 5
 a2:Fin 5
 a3:Fin 5
 a4:Fin 5
 deriving DecidableEq,Repr
namespace kR
def eval (p:kR):Fin 5->Fin 5
 | ⟨0,_⟩=>p.a0
 | ⟨1,_⟩=>p.a1
 | ⟨2,_⟩=>p.a2
 | ⟨3,_⟩=>p.a3
 | ⟨4,_⟩=>p.a4
def one:kR:=⟨0,1,2,3,4⟩
def mul (p q:kR):kR:=⟨p.eval q.a0,p.eval q.a1,p.eval q.a2,p.eval q.a3,p.eval q.a4⟩
def findPre (p:kR)(y:Fin 5):Fin 5:=
 if p.a0==y then 0 else if p.a1==y then 1 else if p.a2==y then 2 else if p.a3==y then 3 else 4
def inv (p:kR):kR:=⟨p.findPre 0,p.findPre 1,p.findPre 2,p.findPre 3,p.findPre 4⟩
def isValid (p:kR):Bool:=(p.mul p.inv==one)&&(p.inv.mul p==one)
def beq (p q:kR):Bool:=(p.a0==q.a0)&&(p.a1==q.a1)&&(p.a2==q.a2)&&(p.a3==q.a3)&&(p.a4==q.a4)
lemma vw {p q:kR}(h:p.beq q=true):p=q:=by cases p;cases q;simp only[kR.beq,jV,zZ] at h;rcases h with⟨⟨⟨⟨j,i⟩,e⟩,c⟩,b⟩;subst j;subst i;subst e;subst c;subst b;rfl
lemma Kp (p q:kR)(i:Fin 5):(p.mul q).eval i=p.eval (q.eval i):=by fin_cases i <;> rfl
lemma V8 (i:Fin 5):one.eval i=i:=by fin_cases i <;> rfl
lemma vx {p q:kR}(h:∀i:Fin 5,p.eval i=q.eval i):p=q:=by cases p;cases q;have k:=h 0;have j:=h 1;have e:=h 2;have c:=h 3;have b:=h 4;dsimp[eval] at k j e c b;subst k;subst j;subst e;subst c;subst b;rfl
lemma mul_assoc (p q r:kR):(p.mul q).mul r=p.mul (q.mul r):=
 vx fun i=>by simp[Kp]
lemma one_mul (p:kR):one.mul p=p:=
 vx fun i=>by simp[Kp,V8]
lemma mul_one (p:kR):p.mul one=p:=
 vx fun i=>by simp[Kp,V8]
def toEquiv (p:kR):xu (Fin 5):=
 if h:p.isValid=true then
  {toFun:=p.eval,invFun:=p.inv.eval
   left_inv:=fun i=>by{simp only[isValid,jV,zZ] at h;have:=zA (fun x=>x.eval i) h.2;simpa[Kp,V8] using this}
   right_inv:=fun i=>by
    simp only[isValid,jV,zZ] at h;have:=zA (fun x=>x.eval i) h.1
    simpa[Kp,V8] using this}
 else 1
lemma vv:one.isValid=true:=by decide
lemma wJ (p:kR)(y:Fin 5)(h:∃k:Fin 5,p.eval k=y):p.eval (p.findPre y)=y:=by rcases h with⟨k,b⟩;unfold findPre;split_ifs with j i e c;{exact zZ.mp j};{exact zZ.mp i};{exact zZ.mp e};{exact zZ.mp c};{fin_cases k;{exact qN (zZ.mpr b) j};{exact qN (zZ.mpr b) i};{exact qN (zZ.mpr b) e};{exact qN (zZ.mpr b) c};{exact b}}
lemma VZ (p:kR)(y:Fin 5)(h:∃k:Fin 5,p.eval k=y):p.eval (p.inv.eval y)=y:=by have b:p.inv.eval y=p.findPre y:=by{fin_cases y <;> rfl};rw[b];exact wJ p y h
lemma vs {p q:kR}(D:p.isValid=true)(w:q.isValid=true):(p.mul q).isValid=true:=by have hp':=D;have hq':=w;simp only[isValid,jV,zZ] at hp' hq';have k:(p.mul q).mul (q.inv.mul p.inv)=one:=by{rw[mul_assoc,<-mul_assoc q,hq'.1,one_mul,hp'.1]};have h:(q.inv.mul p.inv).mul (p.mul q)=one:=by{rw[mul_assoc,<-mul_assoc p.inv,hp'.2,one_mul,hq'.2]};have c:(p.mul q).inv=q.inv.mul p.inv:=by{apply vx;intro y;have j:(p.mul q).eval ((q.inv.mul p.inv).eval y)=y:=by{have:=zA (fun x=>x.eval y) k;simpa[Kp,V8] using this};have i:xr (p.mul q).eval:=by{intro a b e;have v:=zA (fun x=>x.eval a) h;have t:=zA (fun x=>x.eval b) h;simp only[Kp,V8] at v t;simp only[Kp] at e;rw[<-v,<-t,e]};apply i;rw[j];exact VZ (p.mul q) y ⟨(q.inv.mul p.inv).eval y,j⟩};simp only[isValid,jV,zZ,c];exact⟨k,h⟩
lemma vu {p:kR}(t:p.isValid=true):p.inv.isValid=true:=by have hp':=t;simp only[isValid,jV,zZ] at hp';have c:p.inv.inv=p:=by{apply vx;intro y;have h:p.inv.eval (p.eval y)=y:=by{have:=zA (fun x=>x.eval y) hp'.2;simpa[Kp,V8] using this};have e:xr p.inv.eval:=by{intro a b j;have k:=zA (fun x=>x.eval a) hp'.1;have i:=zA (fun x=>x.eval b) hp'.1;simp only[Kp,V8] at k i;rw[<-k,<-i,j]};apply e;rw[h];exact VZ p.inv y ⟨p.eval y,h⟩};simp only[isValid,jV,zZ,c];exact⟨hp'.2,hp'.1⟩
lemma vq:one.toEquiv=1:=by ext i;simp[toEquiv,vv,V8]
lemma vo {p q:kR}(c:p.isValid=true)(b:q.isValid=true):(p.mul q).toEquiv=p.toEquiv*q.toEquiv:=by ext i;simp[toEquiv,c,b,vs c b,Kp]
lemma vp {p:kR}(b:p.isValid=true):p.inv.toEquiv=p.toEquiv⁻¹:=by apply mul_left_cancel (a:=p.toEquiv);rw[mul_inv_cancel,<-vo b (vu b)];have hp':=b;simp only[isValid,jV,zZ] at hp';rw[hp'.1,vq]
def gen:Fin 5->kR
 | 0=>⟨1,2,3,4,0⟩
 | 1=>⟨3,0,4,2,1⟩
 | 2=>⟨1,3,0,4,2⟩
 | 3=>⟨2,4,3,1,0⟩
 | 4=>⟨2,4,1,0,3⟩
lemma gen_isValid (g:Fin 5):(gen g).isValid=true:=by fin_cases g <;> decide
end kR
def Vx:Fin 15->kR
 | 0=>⟨0,1,2,3,4⟩
 | 1=>⟨0,1,4,2,3⟩
 | 2=>⟨0,4,2,1,3⟩
 | 3=>⟨1,2,0,3,4⟩
 | 4=>⟨1,2,3,4,0⟩
 | 5=>⟨1,4,2,3,0⟩
 | 6=>⟨2,0,3,4,1⟩
 | 7=>⟨2,1,4,3,0⟩
 | 8=>⟨2,4,3,1,0⟩
 | 9=>⟨3,0,4,2,1⟩
 | 10=>⟨3,2,0,4,1⟩
 | 11=>⟨4,0,1,2,3⟩
 | 12=>⟨4,0,3,1,2⟩
 | 13=>⟨4,1,0,3,2⟩
 | 14=>⟨4,3,1,0,2⟩
lemma yy (k:Fin 15):(Vx k).isValid=true:=by fin_cases k <;> decide
def Y8 (n:T):T×T×Fin 5×Bool×T:=
 (n/32000,(n/4000) % 8,⟨(n/800) % 5,xg _ (by decide)⟩,(n/400) % 2==1,n % 400)
def Vw (t:T):List (T×T×Fin 5×Bool×T):=
 List.map Y8 <| match t % 64 with
 | 3=>[666102,698103]
 | 5=>[689708,657709]
 | 7=>[147912,179913,211914,243915]
 | 9=>[368010,336011]
 | 11=>[283922,315923,347924,379925]
 | 13=>[304816,272817]
 | 17=>[371534,339535]
 | 19=>[281226,313227,345228,377229]
 | 21=>[304340,272341]
 | 25=>[179492,147493]
 | 27=>[248350,216351,184352,152353]
 | 29=>[241086,209087]
 | 33=>[625738,593739]
 | 35=>[633002,601003,569004,537005]
 | 37=>[562544,530545]
 | 41=>[401254,433255]
 | 43=>[506554,474555,442556,410557]
 | 45=>[466060,498061]
 | 49=>[402966,434967]
 | 51=>[505670,473671,441672,409673]
 | 53=>[465372,497373]
 | 55=>[529376,561377,593378,625379]
 | 57=>[402082,434083,466084,498085,530086,562087,594088,626089]
 | 59=>[497048,465049,433050,401051,369052,337053,305054,273055]
 | 61=>[144790,176791,208792,240793,272794,304795,336796,368797]
 | _=>[]
def Vv (t:T):List (T×T×Fin 5×Bool×T):=
 List.map Y8 <| match t % 64 with
 | 0=>[368000,625696,497443]
 | 1=>[368001,625697,497442]
 | 2=>[368002,633700,497441]
 | 3=>[368003,633701,497440]
 | 4=>[368004,689706,497439]
 | 5=>[368005,689707,497438]
 | 6=>[368006,625710,497437]
 | 7=>[368007,625711,497436]
 | 8=>[368008,625712,497435,115911,251518]
 | 9=>[368009,625713,497434,115910,251519]
 | 10=>[304012,625714,497433,115909,251520]
 | 11=>[304013,625715,497432,115908,251521]
 | 12=>[304814,625716,497431,115907,379526]
 | 13=>[304815,625717,497430,115906,379527]
 | 14=>[240818,625718,497429,115905,379528]
 | 15=>[240819,625719,497428,115904,379529]
 | 16=>[248822,625720,497427,115903,371532]
 | 17=>[248823,625721,497426,115902,371533]
 | 18=>[248824,625722,497425,115901,307536]
 | 19=>[248825,625723,497424,115900,307537]
 | 20=>[376830,625724,497423,115899,304338]
 | 21=>[376831,625725,497422,115898,304339]
 | 22=>[376832,625726,497421,115897,240342]
 | 23=>[376833,625727,497420,115896,240343]
 | 24=>[368836,625728,497419,115895,248346]
 | 25=>[368837,625729,497418,115894,248347]
 | 26=>[368838,625730,497417,179891,248348]
 | 27=>[368839,625731,497416,179890,248349]
 | 28=>[368840,625732,497415,177489,120354]
 | 29=>[368841,625733,497414,177488,120355]
 | 30=>[368842,625734,497413,241485,120356]
 | 31=>[368843,625735,497412,241484,120357]
 | 32=>[368844,625736,505409,241483,112360]
 | 33=>[368845,625737,505408,241482,112361]
 | 34=>[368846,561740,505407,241481,112362]
 | 35=>[368847,561741,505406,241480,112363]
 | 36=>[368848,562542,633401,241479,112364]
 | 37=>[368849,562543,633400,241478,112365]
 | 38=>[368850,498546,633399,241477,112366]
 | 39=>[368851,498547,633398,241476,112367]
 | 40=>[368852,506550,625395,241475,112368]
 | 41=>[368853,506551,625394,241474,112369]
 | 42=>[432856,506552,625393,241473,112370]
 | 43=>[432857,506553,625392,241472,112371]
 | 44=>[433658,378558,625391,241471,112372]
 | 45=>[433659,378559,625390,241470,112373]
 | 46=>[497662,378560,625389,241469,112374]
 | 47=>[497663,378561,625388,241468,112375]
 | 48=>[505666,370564,625387,241467,112376]
 | 49=>[505667,370565,625386,241466,112377]
 | 50=>[505668,434568,625385,241465,112378]
 | 51=>[505669,434569,625384,241464,112379]
 | 52=>[377674,432970,625383,241463,112380]
 | 53=>[377675,432971,625382,241462,112381]
 | 54=>[377676,496974,625381,241461,112382]
 | 55=>[377677,496975,625380,241460,112383]
 | 56=>[369680,241459,112384]
 | 57=>[369681,241458,112385]
 | 58=>[625690,241457,112386]
 | 59=>[625691,241456,112387]
 | 60=>[625692,497447,112388]
 | 61=>[625693,497446,112389]
 | 62=>[625694,497445,368398]
 | 63=>[625695,497444,368399]
 | _=>[]
def gT (t:T):List (T×T×T):=
 match t % 64 with
 | 2=>[(20,4,98),(20,5,99)]
 | 4=>[(22,5,104),(22,4,105)]
 | 8=>[(8,4,316),(8,5,317)]
 | 16=>[(8,4,20),(8,5,21),(12,5,330),(12,4,331)]
 | 24=>[(12,5,34),(12,4,35),(8,4,344),(8,5,345)]
 | 32=>[(16,5,210),(16,4,211),(4,5,358),(4,4,359)]
 | 40=>[(16,4,148),(16,5,149),(20,4,196),(20,5,197)]
 | 48=>[(16,4,64),(16,5,65),(12,5,162),(12,4,163)]
 | 56=>[(12,5,78),(12,4,79)]
 | _=>[]
def Yc (n:T):T×T×Fin 15×Fin 15×Fin 15×Fin 15:=
 (n/354375,(n/50625) % 7,⟨(n/3375) % 15,xg _ (by decide)⟩,⟨(n/225) % 15,xg _ (by decide)⟩,⟨(n/15) % 15,xg _ (by decide)⟩,⟨n % 15,xg _ (by decide)⟩)
def WK (t:T):List (T×T×Fin 15×Fin 15×Fin 15×Fin 15):=
 List.map Yc <|
 let i:=4050011;let be:=5474702;let bf:=5869169;let bg:=6935877;let bh:=4052407;let bi:=7286669;let bj:=7242796;let bk:=2816910;let bl:=3391875;let bm:=2820525;let bn:=1366875;let bo:=1721250;let W:=5626605;let S:=4203320;let R:=4205490;let O:=4588659;let N:=4592260;let M:=7391744;let L:=5995440;let D:=5977351;let w:=2632511;let v:=5825296;let k:=2733761;let c1:=1215011;let c2:=1569435;let c3:=1620000;let c4:=2639702;let c5:=2690355;let c6:=3034169;let c7:=3037994;let c8:=5525355;let c9:=5872994;let ca:=6925527;let cb:=7242976;let cc:=7293615;let cd:=4136775;let ce:=4438345;let cf:=6892202;let cg:=7290494;let ch:=6885252;let ci:=6939240;let cj:=7293601;let ck:=2735918;let cl:=3171159;let cm:=3341261;let cn:=2736157;let co:=3174760;let cp:=1316261;let cq:=5575952;let cr:=5974244;let cs:=4168220;let ct:=4577940;let cu:=4151502;let cv:=4559851;let cw:=2784375;let cx:=3138750;let cy:=3746250;let cz:=4234410;let d0:=4536204;let d1:=4238025;let d2:=4539595;let d3:=7044105;let d4:=7387919;let d5:=5620820;let d6:=5944731;let d7:=5622990;let d8:=5926546;let d9:=2683125;let da:=3037500;let db:=5876101;let dc:=2986935;let dd:=5467752;let de:=7394851;let df:=3020845;let dg:=4052168;let dh:=6584865;let di:=5843481;let dj:=4425981;let dk:=4407796;let a0:=[c1,1265625,c2,c3,c4,c5,c6,c7];let a1:=[be,c8,bf,c9,ca,bg,cb,cc];let a2:=[1247409,1298160,1596518,1622168];let a3:=[bh,cd,ce,4491010];let a4:=[i,4100625,4404435,4455000,be,c8,bf,c9];let b:=[cf,6942855,bi,cg];let c:=[ch,ci,bj,cj];let h:=[4100625,4404435,4455000];let a8:=[ck,bk,3118704,cl,cm,bl];let a9:=[cn,bm,3122095,co,3343418,3424410];let aa:=[cp,bn,1670685,bo,1930952,1981605];let ab:=[cq,W,5970419,cr,6216777,6227127];let ac:=[cs,S,4527231,ct,4759002,4812990];let ad:=[cu,R,4509046,cv,4806044,4809869];let ae:=[cw,3088185,cx];let e:=[3695685,cy];let ag:=[4153418,cz,d0,O];let ah:=[4153657,d1,d2,N];let ai:=[c4,c5,c6,c7];let aj:=[ca,bg,cb,cc];let ak:=[6993452,d3,d4,M];let al:=[5585720,d5,d6,L];let am:=[5569002,d7,d8,D];let j:=[bf,c9];let ao:=[1247409,1298160,1601784,1652535,1956159,2006910];let ap:=[w,d9,2986886,da,cm,bl];let aq:=[5116546,5167351,5470921,5521726,v,db];let ar:=[d9,dc,da,3341310,bl];let au:=[2305268,2330918];let av:=[be,c8];let aw:=[c1,1265625];let ax:=[5514794,5518619];let ay:=[5113377,5167365,dd,5521740];let az:=[6986502,7040490];let b0:=[7951726,8002365];let b1:=[3729595,3782260];let b2:=[2634907,2719275];let b3:=[4434954,4487409];let b4:=[c2,c3];let b5:=[6552231,6602940];let b6:=[5484470,5519570];let b7:=[5147095,5199760];let b8:=[4066970,4102070];let b9:=[5134731,5185440];let ba:=[5120327,5170980];let bb:=[5829077,5879730];let bc:=[4050252,4104240]
 match t % 64 with
 | 0=>a4++c
 | 1=>a4++[ch,ci,6989865,7040490,bj,cj,7344226,de]
 | 2=>a4++[ch,bg]++az++[bj,7293421,7344046,de]
 | 3=>a4++az++[7344046,de,7597171,7647796,7698421,7749226,7951726,8002351,8052976,8103601]
 | 4=>a4++az++[7340877,7394865,7634277,7644627,7695252,7749240]++b0++[8052990,8103615]
 | 5=>a4++[ca,bg,7279902,7290252,7634277,7644627]++b0
 | 6=>[i]++h++a1++[7597351,7647990]++b0
 | 7=>ao++[2310534,2361285,2664909,2715660,2766285,bk,3019284,3069909,3120534,cl,i]++h++a1
 | 8=>a2++[1950893,1976543]++au++[2659643,2685293,ck,bk,3017454,3068079,3118704,cl,i]++h++a1
 | 9=>a2++a8++[3695636,cy,i]++h++a1
 | 10=>a2++a8++e++[4050060]++h++a1
 | 11=>a2++a8++[3473079,3525534]++e++[3827454,3879909,4181829,4234284,d0,O]++a1
 | 12=>a2++[ck,bk,3090293,3171285,3343657,3428025,3444668,3525660]++b1++[3799043,3880035]++ag++a1
 | 13=>a2++b2++[2989282,3073650,3343657,3428025]++b1++ag++a1
 | 14=>a2++b2++[df,3073510,3375220,3427885]++b1++ag++a1
 | 15=>a2++b2++[2769900,bm,df,3073510,3124135,co,dg,4102793,4153418,cz,4434954,4485579,d0,O]++a1
 | 16=>a2++[2634907,2685532,cn,bm,df,3071470,3122095,co,dg,4133160,4183785,cz]++b3++[4538034,O]++a1
 | 17=>a2++a9++[3697793,3778785,dg,4133160]++b3++a1
 | 18=>a2++a9++[3726204,3778659,4080579,4133034]++b3++a1
 | 19=>a2++a9++[3476470,3529135,3726204,3778659,3830845,3883510,4185220,4237885,d2,N]++a1
 | 20=>a2++[cn,bm,3090532,3174900,cm,bl,3444907,3529275]++e++[3799282,3883650]++ah++a1
 | 21=>a2++ap++e++ah++a1
 | 22=>a2++[w]++ar++e++ah++a1
 | 23=>a2++[w,d9,2733750,cw,dc,da,3088125,cx,bh,4103032,4153657,d1,ce,4488970,d2,N]++a1
 | 24=>a2++[w,2683136,k,cw,dc,3037560,3088185,cx,bh,cd,4187400,d1,ce,4491010,4541635,N]++a1
 | 25=>a2++[1950893,1976543]++au++[k]++ae++a3++a1
 | 26=>ao++au++[k]++ae++a3++a1
 | 27=>[cp,bn,1670636,bo,1956159,2006910,2025011,2075625]++au++[2379386,2430000,k]++ae++a3++a1
 | 28=>aa++[2025060,2075625,2325419,2329244,2379435,2430000,2733810]++ae++a3++a1
 | 29=>aa++[2325419,2329244,2679794,2683619,c6,c7]++a3++a1
 | 30=>aa++[2285327,2335980]++ai++a3++a1
 | 31=>[c1,1265636,cp,bn,c2,1620060,1670685,bo]++ai++a3++av++[5575980,W]++j++[5923619,cr]++aj
 | 32=>aw++[1316250,bn]++b4++[1670625,bo]++ai++a3++[be,5525327,cq,W,bf,5919794,5970419,cr]++aj
 | 33=>a0++a3++ab++[6571152,6581502]++aj
 | 34=>a0++a3++ab++[6534226,dh,6888601,ci,cb,cc]
 | 35=>a0++a3++ab++[6324794,6328619,6534226,dh,6679169,6682994,7033544,7037369,d4,M]
 | 36=>a0++a3++[cq,W,5930327,5980980,6193220,6228320,6284702,6335355]++b5++[6639077,6689730]++ak
 | 37=>a0++a3++b6++[5838845,5873945,6193220,6228320]++b5++ak
 | 38=>a0++a3++b6++[di,5894190,6197856,6248565]++b5++ak
 | 39=>a0++a3++b6++[5570195,d5,di,5894190,5944815,L,cf,6942827,6993452,d3,bi,7337294,d4,M]
 | 40=>a0++a3++[5484470,5535095,5585720,d5,di,5894106,d6,L,cf,6942855,6993480,d3,bi,cg,7341119,M]
 | 41=>a0++a3++[4792720,4845385]++b7++al++b
 | 42=>a0++[bh,cd,4406782,4491150,4761157,4845525]++b7++al++b
 | 43=>a0++[cs,S,4522595,4557695,4761157,4845525,4876970,4912070]++b7++[5231345,5266445]++al++b
 | 44=>a0++ac++[4881606,4932315,5116546,5167351,5235981,5286690,5590356,5641065,d6,L]++b
 | 45=>a0++ac++aq++b
 | 46=>a0++ac++ay++[v,db]++b
 | 47=>a0++[4066970,4117595,cs,S,dj,4476606,4527231,ct,dd,5521740,5572365,d7,v,db,5926726,D]++b
 | 48=>a0++b8++[4152695,S,dj,4476690,4527315,ct,dd,5518377,5569002,d7,v,5875921,d8,D]++b
 | 49=>a0++b8++[dj,4476690,4780356,4831065]++b9++am++b
 | 50=>a0++b8++[4421345,4456445,4775720,4810820]++b9++am++b
 | 51=>a0++[cu,R,4505877,4559865,4775720,4810820,4860252,4914240]++b9++[5214627,5268615]++am++b
 | 52=>a0++ad++[4863421,4914226]++ba++[5217796,5268601,5572171,5622976,d8,D]++b
 | 53=>a0++ad++ba++av++bb++b
 | 54=>a0++ad++[5160419,5164244]++ax++bb++b
 | 55=>a0++[4050252,4100877,cu,R,dk,4458421,4509046,cv]++ax++bb++[6183452,6234105,6537827,6588480]++b
 | 56=>a0++bc++[4154865,R,dk,4458601,4509226,cv]++ax++j++[6223544,6227369,6577919,6581744,6932294,6936119,bi,cg]
 | 57=>a0++bc++[dk,4458601,4762171,4812976]++aq++[6179671,6230476,6534046,6584851,6888421,6939226,bj,cj]
 | 58=>a0++bc++[4404627,4458615,4759002,4812990]++ay++[5822127,5876115,6176502,6230490,6530877,dh]++c
 | 59=>a0++[3388544,3392369,3742919,3746744,4097294,4101119,4451669,4455494,4806044,4809869,5160419,5164244]++ax++j++c
 | 60=>aw++b4++[c4,c5,2994077,3044730,3348452,3399105,3702827,3753480,4057202,4107855,4411577,4462230,4765952,4816605]++ba++av++j++c
 | 61=>aw++b4++[1923810,1974375,2278185,2328750,2632560]++ar++e++[4050060]++h++av++j++c
 | 62=>aw++[1569386,c3,1923761,1974375,2278136,2328750]++ap++[3695636,cy]++a4++c
 | 63=>a4++c
 | _=>[]
def wS (t y z:T):kR:=
 match (Vw t).find? fun e=>e.1==y&&z<e.2.1 with
 | none=>kR.one
 | some (_,_,gi,isInv,_)=>if isInv then (kR.gen gi).inv else kR.gen gi
def VL (t y z:T):kR:=
 match (Vv t).find? fun e=>e.1==y&&z<e.2.1 with
 | none=>kR.one
 | some (_,_,gi,isInv,_)=>if isInv then (kR.gen gi).inv else kR.gen gi
def KO (t:T):T->kR
 | 0=>kR.one
 | y+1=>(KO t y).mul (VL t y 0)
def Ft (t y z:T):kR:=if z==0 then kR.one else wS t y z
def Fy (t y z:T):kR:=if z==0 then kR.one else VL t y z
def Fz (t y z:T):kR:=if z==0 then KO t y else kR.one
lemma Wn (t y z:T):(wS t y z).isValid=true:=by
 unfold wS
 generalize (Vw t).find? (fun e=>e.1==y&&decide (z<e.2.1))=r
 cases r with
 | none=>exact kR.vv
 | some e=>rcases e with⟨_,_,b,c,_⟩;dsimp only;split_ifs;{exact kR.vu (kR.gen_isValid b)};{exact kR.gen_isValid b}
lemma yK (t y z:T):(VL t y z).isValid=true:=by
 unfold VL
 generalize (Vv t).find? (fun e=>e.1==y&&decide (z<e.2.1))=r
 cases r with
 | none=>exact kR.vv
 | some e=>rcases e with⟨_,_,b,c,_⟩;dsimp only;split_ifs;{exact kR.vu (kR.gen_isValid b)};{exact kR.gen_isValid b}
lemma W3 (t y:T):(KO t y).isValid=true:=by
 induction y with
 | zero=>exact kR.vv
 | succ y ih=>exact kR.vs ih (yK t y 0)
lemma Xt (t y z:T):(Ft t y z).isValid=true:=by unfold Ft;split_ifs;{exact kR.vv};{exact Wn t y z}
lemma Xs (t y z:T):(Fy t y z).isValid=true:=by unfold Fy;split_ifs;{exact kR.vv};{exact yK t y z}
lemma K6 (t y z:T):(Fz t y z).isValid=true:=by unfold Fz;split_ifs;{exact W3 t y};{exact kR.vv}
def Zh (t y z:T):Bool:=(Vv t).any fun e=>e.1+1==y&&e.2.1==z
def Zi (t y z:T):Bool:=(Vw ((t+63) % 64)).any fun e=>e.1==y&&e.2.1==z
def Zj (t y z:T):Bool:=(gT t).any fun e=>e.1==y&&e.2.1==z
def XF (t z:T):Bool:=
 let b:=(t+63) % 64
 (kk 23).all fun e=>
  let y:=e+1
  if Zj t y z then true
  else
   let c:=(((Ft b (y-1) z).mul (Fy t (y-1) z)).mul
    ((Ft b y z).inv)).mul ((Fy b (y-1) z).inv)
   c.beq kR.one
def Kb (t:T):Bool:=(KO t 23).beq kR.one &&
 XF t 1&&XF t 4&&XF t 5 &&
 (Vw t).all (fun e=>4<=e.1&&e.1<=21&&4<=e.2.1&&e.2.1<=6) &&
 (Vv t).all (fun e=>3<=e.1&&e.1<=21&&4<=e.2.1&&e.2.1<=6) &&
 (gT t).all (fun e=>4<=e.1&&e.1<=22&&4<=e.2.1&&e.2.1<=5)
lemma WE:(kk 16).all (fun k=>Kb k)=true:=by decide
lemma WD:(kk 16).all (fun k=>Kb (k+16))=true:=by decide
lemma WC:(kk 16).all (fun k=>Kb (k+32))=true:=by decide
lemma WB:(kk 16).all (fun k=>Kb (k+48))=true:=by decide
def VH (e c:T×T×T):kR:=
 let (t1,y1,z1):=e;let (t2,y2,z2):=c
 let (gt,t'):=
  if t1==t2 then (kR.one,t1) else if (t1+1) % 64==t2 then (Ft t1 y1 z1,t2) else if (t2+1) % 64==t1 then ((Ft t2 y1 z1).inv,t2) else (kR.one,t1)
 let (gy,y'):=
  if y1==y2 then (kR.one,y1) else if y1+1==y2 then (Fy t' y1 z1,y2) else if y2+1==y1 then ((Fy t' y2 z1).inv,y2) else (kR.one,y1)
 let b:=
  if z1==z2 then kR.one else if z1+1==z2 then Fz t' y' z1 else if z2+1==z1 then (Fz t' y' z2).inv else kR.one
 (gt.mul gy).mul b
lemma Jm (t k:T×T×T):(VH t k).isValid=true:=by
 unfold VH;rcases t with⟨i,b,c⟩;rcases k with⟨h,e,j⟩;dsimp only
 have D:(if i==h then (kR.one,i) else if (i+1) % 64==h then (Ft i b c,h) else if (h+1) % 64==i then ((Ft h b c).inv,h)
  else (kR.one,i)).1.isValid=true:=by
  split_ifs;{exact kR.vv};{exact Xt i b c};{exact kR.vu (Xt h b c)};{exact kR.vv}
 set t':=(if i==h then (kR.one,i) else if (i+1) % 64==h then (Ft i b c,h) else if (h+1) % 64==i then ((Ft h b c).inv,h) else (kR.one,i)).2
 have w:(if b==e then (kR.one,b) else if b+1==e then (Fy t' b c,e) else if e+1==b then ((Fy t' e c).inv,e)
  else (kR.one,b)).1.isValid=true:=by
  split_ifs;{exact kR.vv};{exact Xs t' b c};{exact kR.vu (Xs t' e c)};{exact kR.vv}
 set y':=(if b==e then (kR.one,b) else if b+1==e then (Fy t' b c,e) else if e+1==b then ((Fy t' e c).inv,e) else (kR.one,b)).2
 have v:(if c==j then kR.one else if c+1==j then Fz t' y' c else if j+1==c then (Fz t' y' j).inv
  else kR.one).isValid=true:=by
  split_ifs;{exact kR.vv};{exact K6 t' y' c};{exact kR.vu (K6 t' y' j)};{exact kR.vv}
 exact kR.vs (kR.vs D w) v
def Jj (a:Fin 4)(c:T×T×T):kR:=
 match (WK c.1).find? fun e=>e.1==c.2.1&&e.2.1==c.2.2 with
 | none=>kR.one
 | some (_,_,k0,k1,k2,k3)=>
  match a with
  | 0=>Vx k0
  | 1=>Vx k1
  | 2=>Vx k2
  | 3=>Vx k3
lemma yj (a:Fin 4)(c:T×T×T):(Jj a c).isValid=true:=by
 unfold Jj
 generalize (WK c.1).find? (fun e=>e.1==c.2.1&&e.2.1==c.2.2)=r
 cases r with
 | none=>exact kR.vv
 | some e=>rcases e with⟨_,_,j,i,h,b⟩;fin_cases a <;> exact yy _
def WG:Fin 4->Fin 4->kR
 | 2,3=>kR.gen 0
 | 3,2=>(kR.gen 0).inv
 | _,_=>kR.one
lemma VY (a b:Fin 4):(WG a b).isValid=true:=by fin_cases a <;> fin_cases b <;> decide
def ym:Fin 4->Bool×Bool
 | 0=>(true,true) | 1=>(false,true) | 2=>(false,false) | 3=>(true,false)
def Ye (d:kQ)(b:Bool):kQ:=if b then d else d.neg
def yt (d:kQ)(b:Bool)(c:T×T×T):T×T×T:=
 let (t,y,z):=c
 match Ye d b with
 | .px=>(t % 64,y,z) | .nx=>((t+63) % 64,y,z)
 | .py=>(t,y,z) | .ny=>(t,y-1,z)
 | .pz=>(t,y,z) | .nz=>(t,y,z-1)
def QO (b:kO)(k j i:kQ)(h e c:Bool):T×T×T:=
 yt i c (yt j e (yt k h (b.vt % 64,b.vy,b.vz)))
def go (b:kO)(a:Fin 4):Bool×Bool×kQ:=
 let (s1,s2):=ym a
 if b.vH==b.vJ then (s1,s2,b.vK) else if b.vH==b.vJ.neg then (!s1,!s2,b.vK.neg) else if b.vH==b.vK then (s2,!s1,b.vJ.neg) else (!s2,s1,b.vJ)
def Qm (b:kO)(a:Fin 4):List (T×T×T):=
 let (s1,s2):=ym a
 if b.vI==b.vH then
  [QO b b.vI b.vJ b.vK false s1 s2,QO b b.vI b.vJ b.vK true s1 s2,QO b b.vI b.vJ b.vK false (!s1) s2,QO b b.vI b.vJ b.vK false s1 (!s2),QO b b.vI b.vJ b.vK true (!s1) s2,QO b b.vI b.vJ b.vK true s1 (!s2)]
 else
  let (su,sp,np):=go b a
  if su then
   [QO b b.vI b.vH np false true sp,QO b b.vI b.vH np false false sp,QO b b.vI b.vH np true true sp,QO b b.vI b.vH np true false sp,QO b b.vI b.vH np false true (!sp)]
  else
   [QO b b.vI b.vH np false false sp,QO b b.vI b.vH np false true sp,QO b b.vI b.vH np true false sp,QO b b.vI b.vH np true true sp,QO b b.vI b.vH np false false (!sp),QO b b.vI b.vH np true false (!sp),QO b b.vI b.vH np true true (!sp)]
def g7 (k j:T×T×T):Bool:=
 let (t1,y1,z1):=k;let (t2,y2,z2):=j;let h:=if t1==t2 then 0 else if (t1+1) % 64==t2||(t2+1) % 64==t1 then 1 else 2
 let e:=if y1==y2 then 0 else if y1+1==y2||y2+1==y1 then 1 else 2
 let i:=if z1==z2 then 0 else if z1+1==z2||z2+1==z1 then 1 else 2
 let c:=h+e+i
 if c<=1 then false else if c>=3 then true else if h==0 then Zh t1 (max y1 y2) (max z1 z2) else if e==0 then
  let b:=if (t1+1) % 64==t2 then t2 else t1
  Zi b y1 (max z1 z2)
 else
  let b:=if (t1+1) % 64==t2 then t2 else t1
  Zj b (max y1 y2) z1
def QG (b:kO):Bool:=
 let L:List (Fin 4):=[0,1,2,3];let h:List (Fin 4×Fin 4):=[(0,1),(1,0),(1,2),(2,1),(2,3),(3,2),(3,0),(0,3)];let t:=(Qm b 0).map fun c=>(c,Jj 0 c);let k:=(Qm b 1).map fun c=>(c,Jj 1 c);let j:=(Qm b 2).map fun c=>(c,Jj 2 c);let i:=(Qm b 3).map fun c=>(c,Jj 3 c)
 let e:Fin 4->List ((T×T×T)×kR)
  | 0=>t | 1=>k | 2=>j | 3=>i
 let w:=h.all fun (a,a')=>
  let N:=e a;let M:=e a'
  N.all fun (c,g1)=>
   match M.find? fun p=>p.1==c with
   | none=>true
   | some (_,g2)=>((WG a a').mul g2).beq g1
 let D:=L.all fun a=>
  let v:=e a
  v.all fun (c1,g1)=>
   v.all fun (c2,g2)=>
    if g7 c1 c2 then true else (g1.mul (VH c1 c2)).beq g2
 w&&D
lemma Wi:(Xe.take 35).all QG=true:=by decide
lemma Wh:(Xe.drop 35).all QG=true:=by decide
lemma Wg:(Xd.take 36).all QG=true:=by decide
lemma Wf:(Xd.drop 36).all QG=true:=by decide
lemma We:(Xc.take 35).all QG=true:=by decide
lemma Wd:(Xc.drop 35).all QG=true:=by decide
lemma Ww:K2.all QG=true:=by decide
lemma Wc:(Xb.take 35).all QG=true:=by decide
lemma Wb:(Xb.drop 35).all QG=true:=by decide
lemma Wa:(Xa.take 37).all QG=true:=by decide
lemma W9:(Xa.drop 37).all QG=true:=by decide
lemma XR {α:Type}(l:List α)(n:T)(p:α->Bool)(c:(l.take n).all p=true)(b:(l.drop n).all p=true):l.all p=true:=by rw[<-List.take_append_drop n l,List.all_append,c,b];rfl
lemma Wz:Xe.all QG=true:=
 XR _ 35 _ Wi Wh
lemma Wy:Xd.all QG=true:=
 XR _ 36 _ Wg Wf
lemma Wx:Xc.all QG=true:=
 XR _ 35 _ We Wd
lemma Wv:Xb.all QG=true:=
 XR _ 35 _ Wc Wb
lemma Wu:Xa.all QG=true:=
 XR _ 37 _ Wa W9
def ys (t y vz:T)(b:kO):Bool:=(b.vH==.py&&b.vt % 64==(t+1) % 64&&b.vy==y&&b.vz==vz) ||
 (b.vH==.ny&&b.vt % 64==(t+1) % 64&&b.vy-1==y&&b.vz==vz)
def yr (t y vz:T)(b:kO):Bool:=(b.vH==.px&&b.vt % 64==t&&b.vy-1==y&&b.vz==vz) ||
 (b.vH==.nx&&(b.vt-1) % 64==t&&b.vy-1==y&&b.vz==vz)
def yq (t y z:T)(b:kO):Bool:=(b.vH==.pz&&b.vt % 64==t&&b.vy==y&&b.vz==z) ||
 (b.vH==.nz&&b.vt % 64==t&&b.vy==y&&b.vz-1==z)
def JO (i:T):Option kO:=
 if i<70 then Xe[i]? else if i<142 then Xd[i-70]? else if i<212 then Xc[i-142]? else if i<256 then K2[i-212]? else if i<326 then Xb[i-256]? else Xa[i-326]?
def JY (t:T):Bool:=
 (Vw t).all (fun (y,vz,_,_,idx)=>match JO idx with | some b=>ys t y vz b | none=>false) &&
 (Vv t).all (fun (y,vz,_,_,idx)=>match JO idx with | some b=>yr t y vz b | none=>false) &&
 (gT t).all (fun (y,z,idx)=>match JO idx with | some b=>yq t y z b | none=>false)
lemma gY:(kk 16).all (fun k=>JY k)=true:=by decide
lemma gX:(kk 16).all (fun k=>JY (k+16))=true:=by decide
lemma gW:(kk 16).all (fun k=>JY (k+32))=true:=by decide
lemma gV:(kk 16).all (fun k=>JY (k+48))=true:=by decide
lemma wH:(((VH (0,12,4) (0,11,4)).mul (VH (0,11,4) (0,11,3))).mul (VH (0,11,3) (0,12,3))).mul (VH (0,12,3) (0,12,4))=kR.gen 0:=by decide
lemma kR.vr {p q:kR}(c:p.isValid=true)(b:q.isValid=true)(h:p.toEquiv=q.toEquiv):p=q:=by apply kR.vx;intro i;have e:=Equiv.ext_iff.mp h i;simpa[kR.toEquiv,c,b] using e
lemma gL {t:T}(c:t<64):Kb t=true:=by by_cases b:t<16;{exact x5.mp WE t (x9.mpr b)};{by_cases h:t<32;{have:=x5.mp WD (t-16) (x9.mpr (by omega));rwa[xi (by omega)] at this};{by_cases e:t<48;{have:=x5.mp WC (t-32) (x9.mpr (by omega));rwa[xi (by omega)] at this};{have:=x5.mp WB (t-48) (x9.mpr (by omega));rwa[xi (by omega)] at this}}}
lemma Xh {t:T}(D:t<64):KO t 23=kR.one/\XF t 1=true/\XF t 4=true/\XF t 5=true/\(∀e∈Vw t,4<=e.1/\e.1<=21/\4<=e.2.1/\e.2.1<=6)/\(∀e∈Vv t,3<=e.1/\e.1<=21/\4<=e.2.1/\e.2.1<=6)/\(∀e∈gT t,4<=e.1/\e.1<=22/\4<=e.2.1/\e.2.1<=5):=by have h:=gL D;unfold Kb at h;simp only[jV] at h;rcases h with⟨⟨⟨⟨⟨⟨L,k⟩,j⟩,i⟩,w⟩,v⟩,c⟩;refine⟨kR.vw L,k,j,i,?_,?_,?_⟩;{intro e b;have:=x5.mp w e b;simp only[jV,q5] at this;exact⟨this.1.1.1,this.1.1.2,this.1.2,this.2⟩};{intro e b;have:=x5.mp v e b;simp only[jV,q5] at this;exact⟨this.1.1.1,this.1.1.2,this.1.2,this.2⟩};{intro e b;have:=x5.mp c e b;simp only[jV,q5] at this;exact⟨this.1.1.1,this.1.1.2,this.1.2,this.2⟩}
lemma list_find?_congr {α:Type}(l:List α){p q:α->Bool}(h:∀x∈l,p x=q x):l.find? p=l.find? q:=by
 induction l with
 | nil=>rfl
 | cons a tl ih=>simp only[List.find?];rw[h a xc];cases q a;{exact ih fun x b=>h x (xe a b)};{rfl}
lemma list_find?_eq_none_of {α:Type}(l:List α){p:α->Bool}(h:∀x∈l,p x=false):l.find? p=none:=by
 induction l with
 | nil=>rfl
 | cons a tl ih=>simp only[List.find?,h a xc];exact ih fun x b=>h x (xe a b)
lemma VB {t y z:T}(c:t<64)(k:z<=3):wS t y z=wS t y 1:=by
 have b:=(Xh c).2.2.2.2.1;unfold wS
 rw[list_find?_congr (Vw t) (q:=fun e=>e.1==y&&decide (1<e.2.1)) fun e h=>by
  have ⟨_,_,hlo,_⟩:=b e h;have j:decide (z<e.2.1)=true:=q6 (by omega);have i:decide (1<e.2.1)=true:=q6 (by omega)
  rw[j,i]]
lemma JX {t y z:T}(c:t<64)(k:z<=3):VL t y z=VL t y 1:=by
 have b:=(Xh c).2.2.2.2.2.1;unfold VL
 rw[list_find?_congr (Vv t) (q:=fun e=>e.1==y&&decide (1<e.2.1)) fun e h=>by
  have ⟨_,_,hlo,_⟩:=b e h;have j:decide (z<e.2.1)=true:=q6 (by omega);have i:decide (1<e.2.1)=true:=q6 (by omega)
  rw[j,i]]
lemma V7 {t y z:T}(c:t<64)(i:6<=z):wS t y z=kR.one:=by
 have b:=(Xh c).2.2.2.2.1;unfold wS
 rw[list_find?_eq_none_of (Vw t) fun e h=>by
  have ⟨_,_,_,hhi⟩:=b e h
  have:decide (z<e.2.1)=false:=q7 (by omega)
  simp[this]]
lemma K4 {t y z:T}(c:t<64)(i:6<=z):VL t y z=kR.one:=by
 have b:=(Xh c).2.2.2.2.2.1;unfold VL
 rw[list_find?_eq_none_of (Vv t) fun e h=>by
  have ⟨_,_,_,hhi⟩:=b e h
  have:decide (z<e.2.1)=false:=q7 (by omega)
  simp[this]]
lemma Ke {t y z:T}(c:t<64)(i:y<=3\/22<=y):wS t y z=kR.one:=by
 have b:=(Xh c).2.2.2.2.1;unfold wS
 rw[list_find?_eq_none_of (Vw t) fun e h=>by
  have ⟨hlo,hhi,_,_⟩:=b e h
  have:(e.1==y)=false:=q3 (by omega)
  simp[this]]
lemma JR {t y z:T}(c:t<64)(i:y<=2\/22<=y):VL t y z=kR.one:=by
 have b:=(Xh c).2.2.2.2.2.1;unfold VL
 rw[list_find?_eq_none_of (Vv t) fun e h=>by
  have ⟨hlo,hhi,_,_⟩:=b e h
  have:(e.1==y)=false:=q3 (by omega)
  simp[this]]
lemma XU {t y z:T}(c:t<64)(i:z<=3):Zj t y z=false:=by
 have b:=(Xh c).2.2.2.2.2.2;unfold Zj;rw[x7];intro e h;have ⟨_,_,hlo,_⟩:=b e h
 have:(e.2.1==z)=false:=q3 (by omega)
 simp[this]
lemma XK {t y z:T}(w:XF t z=true)(N:1<=y)(M:y<=23)(L:Zj t y z=false):let b:=(t+63) % 64
 (Ft b (y-1) z).mul (Fy t (y-1) z)=(Fy b (y-1) z).mul (Ft b y z):=by
 dsimp only;have h:=x5.mp w (y-1) (x9.mpr (by omega));have j:y-1+1=y:=by{omega};dsimp only at h;rw[j,L] at h;simp only[jX,↓reduceIte] at h;have D:=kR.vw h;have i:=Xt ((t+63) % 64) (y-1) z;have e:=Xs t (y-1) z;have c:=Xt ((t+63) % 64) y z;have v:=Xs ((t+63) % 64) (y-1) z;apply kR.vr (kR.vs i e) (kR.vs v c)
 have hol':((((Ft ((t+63) % 64) (y-1) z).mul (Fy t (y-1) z)).mul
  (Ft ((t+63) % 64) y z).inv).mul (Fy ((t+63) % 64) (y-1) z).inv).toEquiv=1:=by
  rw[D,kR.vq]
 rw[kR.vo (kR.vs (kR.vs i e) (kR.vu c)) (kR.vu v),kR.vo (kR.vs i e) (kR.vu c),kR.vo i e,kR.vp c,kR.vp v] at hol';rw[kR.vo i e,kR.vo v c];have k:(Ft ((t+63) % 64) (y-1) z).toEquiv*(Fy t (y-1) z).toEquiv *(Ft ((t+63) % 64) y z).toEquiv⁻¹=(Fy ((t+63) % 64) (y-1) z).toEquiv:=eq_of_mul_inv_eq_one hol'
 calc (Ft ((t+63) % 64) (y-1) z).toEquiv*(Fy t (y-1) z).toEquiv
  _ = (Ft ((t+63) % 64) (y-1) z).toEquiv*(Fy t (y-1) z).toEquiv *
   (Ft ((t+63) % 64) y z).toEquiv⁻¹*(Ft ((t+63) % 64) y z).toEquiv:=by group
  _ = (Fy ((t+63) % 64) (y-1) z).toEquiv*(Ft ((t+63) % 64) y z).toEquiv:=by rw[k]
lemma Zn {t y z:T}(D:t<64)(k:1<=y)(j:y<=23)(L:Zj t y z=false):let e:=(t+63) % 64
 (Ft e (y-1) z).mul (Fy t (y-1) z)=(Fy e (y-1) z).mul (Ft e y z):=by
 have b:(t+63) % 64<64:=xg _ (by omega);have v:=Xh D;by_cases i:z=0;{subst i;simp[Ft,Fy,kR.one_mul]};{by_cases c:z<=3;{have M:=XK v.2.1 k j (XU D (by omega));dsimp only at M ⊢;have w:(z==0)=false:=q3 i;simp only[Ft,Fy,w,jX,↓reduceIte,show ((1:T)==0)=false from rfl] at M ⊢;rw[VB b c,JX D c,JX b c,VB b c];exact M};{by_cases O:z=4;{subst O;exact XK v.2.2.1 k j L};{by_cases N:z=5;{subst N;exact XK v.2.2.2.1 k j L};{have h:6<=z:=by{omega};dsimp only;have w:(z==0)=false:=q3 i;simp only[Ft,Fy,w,jX,↓reduceIte,V7 b h,K4 D h,K4 b h,kR.one_mul]}}}}
lemma Zo {t y z:T}(N:t<64)(h0:1<=y)(S:y<=23)(W:1<=z)(b:Zh t y z=false):(Fy t (y-1) (z-1)).mul (Fz t y (z-1))=(Fz t (y-1) (z-1)).mul (Fy t (y-1) z):=by
 by_cases k:z=1
 . subst k;simp only[Nat.sub_self,Fy,Fz,q4,↓reduceIte,show ((1:T)==0)=false from rfl,jX,kR.one_mul];have i:y=(y-1)+1:=by omega
   conv_lhs=>rw[i]
   simp only[KO];rw[JX N (by omega)]
 . have D:(z-1==0)=false:=q3 (by omega);have w:(z==0)=false:=q3 (by omega);simp only[Fy,Fz,D,w,jX,↓reduceIte,kR.mul_one,kR.one_mul];unfold VL;unfold Zh at b;rw[x7] at b
   rw[list_find?_congr (Vv t) (q:=fun e=>e.1==y-1&&decide (z<e.2.1)) fun e R=>by
    by_cases h:(e.1==y-1)=true;{have h1:e.1=y-1:=zZ.mp h;have M:e.2.1≠z:=by{intro L;have c:=b e R;have j:(e.1+1==y&&e.2.1==z)=true:=by{simp only[jV,zZ];exact⟨by omega,L⟩};exact qN j c};have v:(z-1<e.2.1)↔(z<e.2.1):=by{omega};simp only[h,jY,decide_eq_decide.mpr v]}
    . have O:(e.1==y-1)=false:=Bool.eq_false_iff.mpr h
      simp[O]]
lemma gI {t y:T}(h:t<64)(j:y<=23):let e:=(t+63) % 64
 (KO e y).mul (wS e y 1)=KO t y:=by
 have c:(t+63) % 64<64:=xg _ (by omega)
 induction y with
 | zero=>dsimp only;rw[KO,KO,Ke c (xO (by omega)),kR.one_mul]
 | succ y ih=>
  dsimp only at ih ⊢;have i:=ih (by omega)
  have b:=Zn h (y:=y+1) (z:=1) (by omega) j
   (XU h (by omega))
  dsimp only at b;simp only[Ft,Fy,show ((1:T)==0)=false from rfl,jX,↓reduceIte,xh] at b;simp only[KO]
  rw[<-i,kR.mul_assoc,kR.mul_assoc,
   JX c (by omega),JX h (by omega),b]
lemma Zp {t y z:T}(S:t<64)(O:y<=23)(h0:1<=z)(c:Zi t y z=false):let b:=(t+63) % 64
 (Ft b y (z-1)).mul (Fz t y (z-1))=(Fz b y (z-1)).mul (Ft b y z):=by
 have R:(t+63) % 64<64:=xg _ (by omega);by_cases k:z=1;{subst k;dsimp only;simp only[Nat.sub_self,Ft,Fz,q4,↓reduceIte,show ((1:T)==0)=false from rfl,jX,kR.one_mul];exact (gI S O).symm}
 . dsimp only;have D:(z-1==0)=false:=q3 (by omega);have w:(z==0)=false:=q3 (by omega);simp only[Ft,Fz,D,w,jX,↓reduceIte,kR.mul_one,kR.one_mul];unfold wS;unfold Zi at c;rw[x7] at c
   rw[list_find?_congr (Vw ((t+63) % 64)) (q:=fun e=>e.1==y&&decide (z<e.2.1)) fun e he=>by
    by_cases i:(e.1==y)=true;{have M:e.1=y:=zZ.mp i;have N:e.2.1≠z:=by{intro L;have h:=c e he;have j:(e.1==y&&e.2.1==z)=true:=by{simp only[jV,zZ];exact⟨M,L⟩};exact qN j h};have v:(z-1<e.2.1)↔(z<e.2.1):=by{omega};simp only[i,jY,decide_eq_decide.mpr v]}
    . have W:(e.1==y)=false:=Bool.eq_false_iff.mpr i
      simp[W]]
def yX (c:T×T×T):Prop:=
 c.2.1=0\/c.2.1=23\/c.2.2=0\/c.2.2=7
lemma yw {t y z:T}(b:t<64)(h:y=0\/y=23\/z=0\/z=7):Ft t y z=kR.one:=by unfold Ft;rcases h with rfl | rfl | rfl | rfl;{split_ifs <;> [rfl;exact Ke b (xO (by omega))]};{split_ifs <;> [rfl;exact Ke b (xP (by omega))]};{simp};{split_ifs <;> [rfl;exact V7 b (by omega)]}
lemma yv {t y z:T}(b:t<64)(h:y=0\/y=22\/y=23\/z=0\/z=7):Fy t y z=kR.one:=by unfold Fy;rcases h with rfl | rfl | rfl | rfl | rfl;{split_ifs <;> [rfl;exact JR b (xO (by omega))]};{split_ifs <;> [rfl;exact JR b (xP (by omega))]};{split_ifs <;> [rfl;exact JR b (xP (by omega))]};{simp};{split_ifs <;> [rfl;exact K4 b (by omega)]}
lemma yu {t y z:T}(c:t<64)(h:y=0\/y=1\/y=22\/y=23\/1<=z):Fz t y z=kR.one:=by
 unfold Fz;rcases h with rfl | rfl | rfl | rfl | j;{split_ifs <;> [rfl;rfl]};{split_ifs;{have i:VL t 0 0=kR.one:=JR c (xO (by omega));change (KO t 0).mul (VL t 0 0)=kR.one;rw[KO,i,kR.one_mul]};{rfl}};{split_ifs;{have b:KO t 23=kR.one:=(Xh c).1;have e:VL t 22 0=kR.one:=JR c (xP (by omega));change (KO t 22).mul (VL t 22 0)=kR.one at b;rw[e,kR.mul_one] at b;exact b};{rfl}};{split_ifs;{exact (Xh c).1};{rfl}}
 . have:(z==0)=false:=q3 (by omega)
   simp[this]
lemma g0 {k j:T×T×T}(h0:k.1<64)(he:k.2.1<24)(hb:k.2.2<8)(L:j.1<64)(hd:j.2.1<24)(ha:j.2.2<8)(M:yX k)(h5:yX j)(h4:k.1=j.1\/(k.1+1) % 64=j.1\/(j.1+1) % 64=k.1)(O:k.2.1=j.2.1\/k.2.1+1=j.2.1\/j.2.1+1=k.2.1)(h3:k.2.2=j.2.2\/k.2.2+1=j.2.2\/j.2.2+1=k.2.2):VH k j=kR.one:=by
 rcases k with⟨v,t,c⟩;rcases j with⟨b,e,w⟩;dsimp only[yX] at h0 he hb L hd ha M h5 h4 O h3
 have hh:(if v==b then (kR.one,v) else if (v+1) % 64==b then (Ft v t c,b) else if (b+1) % 64==v then ((Ft b t c).inv,b)
  else (kR.one,v))=(kR.one,b):=by
  rcases h4 with rfl | S | R;{simp};{by_cases N:v=b;{subst N;simp};{have i:(v==b)=false:=q3 N;have h1':((v+1) % 64==b)=true:=zZ.mpr S;simp only[i,h1',jX,↓reduceIte,yw h0 M]}};{by_cases N:v=b;{subst N;simp};{have i:(v==b)=false:=q3 N;have D:((v+1) % 64==b)=false:=q3 (by omega);have h2':((b+1) % 64==v)=true:=zZ.mpr R;simp only[i,D,h2',jX,↓reduceIte,yw L M];rfl}}
 have hg:(if t==e then (kR.one,t) else if t+1==e then (Fy b t c,e) else if e+1==t then ((Fy b e c).inv,e)
  else (kR.one,t))=(kR.one,e):=by
  rcases O with rfl | S | R;{simp};{have i:(t==e)=false:=q3 (by omega);have h1':(t+1==e)=true:=zZ.mpr S;have h9:Fy b t c=kR.one:=by{apply yv L;rcases M with rfl | rfl | rfl | rfl;{exact xO rfl};{omega};{exact xP (xP (xP (xO rfl)))};{exact xP (xP (xP (xP rfl)))}};simp only[i,h1',jX,↓reduceIte,h9]};{have i:(t==e)=false:=q3 (by omega);have D:(t+1==e)=false:=q3 (by omega);have h2':(e+1==t)=true:=zZ.mpr R;have h8:Fy b e c=kR.one:=by{apply yv L;rcases M with rfl | rfl | rfl | rfl;{omega};{exact xP (xO (by omega))};{exact xP (xP (xP (xO rfl)))};{exact xP (xP (xP (xP rfl)))}};simp only[i,D,h2',jX,↓reduceIte,h8];rfl}
 have hf:(if c==w then kR.one else if c+1==w then Fz b e c else if w+1==c then (Fz b e w).inv
  else kR.one)=kR.one:=by
  rcases h3 with rfl | S | R;{simp};{have i:(c==w)=false:=q3 (by omega);have h1':(c+1==w)=true:=zZ.mpr S;have h7:Fz b e c=kR.one:=by{apply yu L;by_cases hc:c=0;{rcases h5 with h | h | h | h;{exact xO h};{exact xP (xP (xP (xO h)))};{omega};{omega}};{exact xP (xP (xP (xP (by omega))))}};simp only[i,h1',jX,↓reduceIte,h7]};{have i:(c==w)=false:=q3 (by omega);have D:(c+1==w)=false:=q3 (by omega);have h2':(w+1==c)=true:=zZ.mpr R;have h6:Fz b e w=kR.one:=by{apply yu L;by_cases hc:w=0;{rcases M with h | h | h | h;{rcases O with W | W | W;{exact xO (by omega)};{exact xP (xO (by omega))};{omega}};{rcases O with W | W | W;{exact xP (xP (xP (xO (by omega))))};{omega};{exact xP (xP (xO (by omega)))}};{omega};{omega}};{exact xP (xP (xP (xP (by omega))))}};simp only[i,D,h2',jX,↓reduceIte,h6];rfl}
 unfold VH;dsimp only;rw[hh];dsimp only;rw[hg];dsimp only;rw[hf];rfl
lemma find?_map_pair {α β:Type}[BEq α][LawfulBEq α](f:α->β):∀(l:List α) {c:α},c∈l->(l.map fun x=>(x,f x)).find? (fun p=>p.1==c)=some (c,f c)
 | [],_,hc=>by cases hc
 | a :: tl,c,hc=>by{simp only[List.map_cons,List.find?];by_cases h:a=c;{subst h;simp};{have e:(a==c)=false:=q3 h;simp only[e];exact find?_map_pair f tl (by rcases xb.mp hc with rfl | b;exact qN rfl h;exact b)}}
lemma wB {b:kO}(c:b∈ZZ):QG b=true:=by unfold ZZ at c;simp only[xa] at c;rcases c with ((((h | h) | h) | h) | h) | h;{exact x5.mp Wz b h};{exact x5.mp Wy b h};{exact x5.mp Wx b h};{exact x5.mp Ww b h};{exact x5.mp Wv b h};{exact x5.mp Wu b h}
def Y6 (a b:Fin 4):Prop:=(a,b)∈([(0,1),(1,0),(1,2),(2,1),(2,3),(3,2),(3,0),(0,3)]:List (Fin 4×Fin 4))
lemma W8 {b:kO}(N:b∈ZZ){a e:Fin 4}(w:Y6 a e){c:T×T×T}(M:c∈Qm b a)(L:c∈Qm b e):(WG a e).toEquiv*(Jj e c).toEquiv=(Jj a c).toEquiv:=by
 have i:=wB N;unfold QG at i;simp only[jV] at i;have j:=x5.mp i.1 (a,e) w;have v:(c,Jj a c)∈(Qm b a).map (fun x=>(x,Jj a x)):=x8.mpr ⟨c,M,rfl⟩;have t:((Qm b e).map fun x=>(x,Jj e x)).find? (fun p=>p.1==c)=some (c,Jj e c):=find?_map_pair (Jj e) (Qm b e) L
 have k:∀x:Fin 4,(match x with
  | 0=>(Qm b 0).map fun c=>(c,Jj 0 c)
  | 1=>(Qm b 1).map fun c=>(c,Jj 1 c)
  | 2=>(Qm b 2).map fun c=>(c,Jj 2 c)
  | 3=>(Qm b 3).map fun c=>(c,Jj 3 c))=
  (Qm b x).map fun c=>(c,Jj x c):=fun x=>by fin_cases x <;> rfl
 dsimp only at j;rw[k a,k e] at j;have h:=x5.mp j (c,Jj a c) v;dsimp only at h;rw[t] at h;have D:=kR.vw h;rw[<-kR.vo (VY a e) (yj e c),D]
lemma Wj {b:kO}(R:b∈ZZ)(a:Fin 4){e h:T×T×T}(O:e∈Qm b a)(N:h∈Qm b a)(L:g7 e h=false):(Jj a e).toEquiv*(VH e h).toEquiv=(Jj a h).toEquiv:=by
 have j:=wB R;unfold QG at j;simp only[jV] at j;have k:a∈([0,1,2,3]:List (Fin 4)):=by{fin_cases a <;> simp};have w:=x5.mp j.2 a k
 have D:∀x:Fin 4,(match x with
  | 0=>(Qm b 0).map fun c=>(c,Jj 0 c)
  | 1=>(Qm b 1).map fun c=>(c,Jj 1 c)
  | 2=>(Qm b 2).map fun c=>(c,Jj 2 c)
  | 3=>(Qm b 3).map fun c=>(c,Jj 3 c))=
  (Qm b x).map fun c=>(c,Jj x c):=fun x=>by fin_cases x <;> rfl
 rw[D a] at w;have v:(e,Jj a e)∈(Qm b a).map (fun x=>(x,Jj a x)):=x8.mpr ⟨e,O,rfl⟩;have t:(h,Jj a h)∈(Qm b a).map (fun x=>(x,Jj a x)):=x8.mpr ⟨h,N,rfl⟩;have i:=x5.mp (x5.mp w (e,Jj a e) v) (h,Jj a h) t;rw[L] at i;simp only[jX,↓reduceIte] at i;have M:=kR.vw i;rw[<-kR.vo (yj a e) (Jm e h),M]
lemma Vd {t:T}(c:t<64):JY t=true:=by by_cases b:t<16;{exact x5.mp gY t (x9.mpr b)};{by_cases h:t<32;{have:=x5.mp gX (t-16) (x9.mpr (by omega));rwa[xi (by omega)] at this};{by_cases e:t<48;{have:=x5.mp gW (t-32) (x9.mpr (by omega));rwa[xi (by omega)] at this};{have:=x5.mp gV (t-48) (x9.mpr (by omega));rwa[xi (by omega)] at this}}}
lemma KH {i:T}{b:kO}(h:JO i=some b):b∈ZZ:=by unfold JO at h;unfold ZZ;simp only[xa];split_ifs at h with h0 h1 h2 h3 h4;{exact xO (xO (xO (xO (xO (xf h)))))};{exact xO (xO (xO (xO (xP (xf h)))))};{exact xO (xO (xO (xP (xf h))))};{exact xO (xO (xP (xf h)))};{exact xO (xP (xf h))};{exact xP (xf h)}
lemma VP {t y z:T}(w:t<64)(h:Zh t y z=true):∃b∈ZZ,yr t (y-1) z b=true:=by
 unfold Zh at h;obtain⟨e,D,i⟩:=x6.mp h;simp only[jV,zZ] at i;have j:=Vd w;unfold JY at j;simp only[jV] at j;have c:=x5.mp j.1.2 e D;rcases e with⟨L,M,N,v,idx⟩;dsimp only at i c
 cases hget:JO idx with
 | none=>rw[hget] at c;exact xS c
 | some b=>rw[hget] at c;have k:L=y-1:=by{omega};rw[k,i.2] at c;exact⟨b,KH hget,c⟩
lemma VO {t y z:T}(L:t<64)(h:Zi t y z=true):∃b∈ZZ,ys ((t+63) % 64) y z b=true:=by
 unfold Zi at h;obtain⟨e,w,i⟩:=x6.mp h;simp only[jV,zZ] at i;have k:(t+63) % 64<64:=xg _ (by omega);have j:=Vd k;unfold JY at j;simp only[jV] at j;have c:=x5.mp j.1.1 e w;rcases e with⟨N,D,M,v,idx⟩;dsimp only at i c
 cases hget:JO idx with
 | none=>rw[hget] at c;exact xS c
 | some b=>rw[hget] at c;rw[i.1,i.2] at c;exact⟨b,KH hget,c⟩
lemma VN {t y z:T}(k:t<64)(h:Zj t y z=true):∃b∈ZZ,yq t y z b=true:=by
 unfold Zj at h;obtain⟨e,v,i⟩:=x6.mp h;simp only[jV,zZ] at i;have j:=Vd k;unfold JY at j;simp only[jV] at j;have c:=x5.mp j.2 e v;rcases e with⟨D,w,idx⟩;dsimp only at i c
 cases hget:JO idx with
 | none=>rw[hget] at c;exact xS c
 | some b=>rw[hget] at c;rw[i.1,i.2] at c;exact⟨b,KH hget,c⟩
end P
namespace P
lemma wT (a:Fin 4):ZX a=ym a:=by fin_cases a <;> rfl
lemma Wk (b:kO)(a:Fin 4):QY b a=go b a:=by unfold QY go;rw[wT]
lemma wE (b:kO)(a:Fin 4):QA b a=Qm b a:=by unfold QA Qm;rw[wT,Wk];rfl
def combCocycleData:kL where
 Ft t y z:=(Ft t y z).toEquiv
 Fy t y z:=(Fy t y z).toEquiv
 Fz t y z:=(Fz t y z).toEquiv
 gCC c1 c2:=(VH c1 c2).toEquiv
 gWC a c:=(Jj a c).toEquiv
 gWW a b:=(WG a b).toEquiv
 Zh:=Zh
 Zi:=Zi
 Zj:=Zj
 Zk:=fun c1 c2=>by
  rcases c1 with⟨w,i,e⟩;rcases c2 with⟨v,k,N⟩;unfold VH;dsimp only
  set j:=if w==v then (kR.one,w)
   else if (w+1) % 64==v then (Ft w i e,v) else if (v+1) % 64==w then ((Ft v i e).inv,v) else (kR.one,w)
  have h3:j.1.isValid=true:=by{dsimp only[j];split_ifs;{exact kR.vv};{exact Xt w i e};{exact kR.vu (Xt v i e)};{exact kR.vv}}
  have h0:(j.1.toEquiv,j.2)=
   (if w==v then ((1:xu (Fin 5)),w) else if (w+1) % 64==v then ((Ft w i e).toEquiv,v) else if (v+1) % 64==w then ((Ft v i e).toEquiv⁻¹,v)
    else (1,w)):=by
   dsimp only[j];split_ifs;{exact jb kR.vq rfl};{rfl};{exact jb (kR.vp (Xt v i e)) rfl};{exact jb kR.vq rfl}
  set D:=if i==k then (kR.one,i)
   else if i+1==k then (Fy j.2 i e,k) else if k+1==i then ((Fy j.2 k e).inv,k) else (kR.one,i)
  have h2:D.1.isValid=true:=by{dsimp only[D];split_ifs;{exact kR.vv};{exact Xs j.2 i e};{exact kR.vu (Xs j.2 k e)};{exact kR.vv}}
  have W:(D.1.toEquiv,D.2)=
   (if i==k then ((1:xu (Fin 5)),i) else if i+1==k then ((Fy j.2 i e).toEquiv,k) else if k+1==i then ((Fy j.2 k e).toEquiv⁻¹,k)
    else (1,i)):=by
   dsimp only[D];split_ifs;{exact jb kR.vq rfl};{rfl};{exact jb (kR.vp (Xs j.2 k e)) rfl};{exact jb kR.vq rfl}
  set gz:=if e==N then kR.one
   else if e+1==N then Fz j.2 D.2 e else if N+1==e then (Fz j.2 D.2 N).inv else kR.one
  have h7:gz.isValid=true:=by{dsimp only[gz];split_ifs;{exact kR.vv};{exact K6 j.2 D.2 e};{exact kR.vu (K6 j.2 D.2 N)};{exact kR.vv}}
  have h1:gz.toEquiv=
   (if e==N then (1:xu (Fin 5)) else if e+1==N then (Fz j.2 D.2 e).toEquiv else if N+1==e then (Fz j.2 D.2 N).toEquiv⁻¹
    else 1):=by
   dsimp only[gz];split_ifs;{exact kR.vq};{rfl};{exact kR.vp (K6 j.2 D.2 N)};{exact kR.vq}
  rw[kR.vo (kR.vs h3 h2) h7,kR.vo h3 h2,<-h0,<-W,<-h1]
 Zl:=fun a=>by fin_cases a <;> exact kR.vq
 Zm:=fun a b=>by
  fin_cases a <;> fin_cases b <;>
   (rw[<-kR.vo (VY _ _) (VY _ _)]
    exact (zA kR.toEquiv (by decide)).trans kR.vq)
 Zn:=fun L S R M=>by{rw[<-kR.vo (Xt _ _ _) (Xs _ _ _),<-kR.vo (Xs _ _ _) (Xt _ _ _),Zn L S R M]}
 Zo:=fun L S R O M=>by{rw[<-kR.vo (Xs _ _ _) (K6 _ _ _),<-kR.vo (K6 _ _ _) (Xs _ _ _),Zo L S R O M]}
 Zp:=fun L hy O M=>by{rw[<-kR.vo (Xt _ _ _) (K6 _ _ _),<-kR.vo (K6 _ _ _) (Xt _ _ _),Zp L hy O M]}
 Zq:=fun h6 S O h5 R h4 he hd hc ha h9=>by{rw[g0 h6 S O h5 R h4 he hd hc ha h9,kR.vq]}
 wc_ww:=fun {_} hb {_ _} hadj {_} hc1 hc2=>by{rw[wE] at hc1 hc2;exact W8 hb hadj hc1 hc2}
 wc_cc:=fun {_} hb a {_ _} hc1 hc2 M=>by{rw[wE] at hc1 hc2;exact Wj hb a hc1 hc2 M}
 Zr:=fun {_ _ _} L h=>VP L h
 Zs:=fun {_ _ _} L h=>VO L h
 Zt:=fun {_ _ _} L h=>VN L h
 Zu:=fun {_ _ z} hz=>by
  unfold Fz
  have:(z==0)=false:=q3 (by omega)
  rw[this];exact kR.vq
 Zv:=by{intro h;rw[<-kR.vo (Jm _ _) (Jm _ _),<-kR.vo (kR.vs (Jm _ _) (Jm _ _)) (Jm _ _),<-kR.vo (kR.vs (kR.vs (Jm _ _) (Jm _ _)) (Jm _ _)) (Jm _ _),wH] at h;have h8:=kR.vr (by decide:(kR.gen 0).isValid=true) kR.vv (h.trans kR.vq.symm);exact qN h8 (by decide)}
end P
theorem OMA.disproof:¬(type_of% @OMA.S_mo_89604.main):=
 P.refutes_characterization_of_handlePieceData (P.mazurHandlePieceData P.combCocycleData)
