import OMAReductions.R_opg_acyclic_edge_coloring_R1
open SimpleGraph Finset
namespace SimpleGraph
abbrev aK:=@mem_neighborFinset
abbrev aC:=@Reachable
abbrev _C:=@ConnectedComponent
abbrev _a:=@ne_of_adj
abbrev _l:=@degree_le_maxDegree
abbrev A:=@Adj
abbrev e:=@deleteEdges
abbrev Adj.s:=@Adj.symm
abbrev Reachable.s:=@Reachable.symm
abbrev Reachable.t:=@Reachable.trans
abbrev Walk.IsPath.N:=@Walk.IsPath.support_nodup
abbrev Walk.IsCycle.N:=@Walk.IsCycle.support_nodup
end SimpleGraph
abbrev Quot.r:=@Quot.exists_rep
abbrev And.s:=@And.symm
abbrev Or.e:=@Or.elim
abbrev Iff.l:=@Iff.mp
abbrev Iff.r:=@Iff.mpr
abbrev Iff.s:=@Iff.symm
abbrev Iff.t:=@Iff.trans
abbrev Eq.l:=@Eq.mp
abbrev Eq.r:=@Eq.mpr
abbrev Eq.s:=@Eq.symm
abbrev Eq.t:=@Eq.trans
abbrev Ne.s:=@Ne.symm
abbrev Or.s:=@Or.symm
abbrev Nat.le.t:=@Nat.le_trans
abbrev LE.le.t:=@le_trans
abbrev Equiv.i:=@Equiv.injective
abbrev Equiv.s:=@Equiv.symm
abbrev Equiv.t:=@Equiv.trans
lemma D{p:Prop}[Decidable p](h:p:=by decide):p:=h
lemma aE{p:Prop}(h:p:=by omega):p:=h
lemma bM{p:Prop}(h:p:=by assumption):p:=h
lemma dM{p:Prop}(h:p:=by simp):p:=h
abbrev B:=Fin 6
abbrev aN:=Fin 4
abbrev dD:=Fin 15
abbrev dH:=Fin 5
abbrev fB:=Fin 3
abbrev jq:=Fin 13
abbrev iV:=Fin 14
abbrev I:=@Or.inr
abbrev O:=@Or.inl
abbrev P:=@absurd
abbrev Y:=@Sym2
abbrev Z:=@SimpleGraph
abbrev aA:=@Finset
abbrev aB:=@DecidableRel
abbrev aJ:=@Sym2.eq_swap
abbrev aM:=@Equiv.swap
abbrev aO:=@Finset.mem_singleton
abbrev aQ:=@Nat.beq
abbrev aR:=@card_neighborFinset_eq_degree
abbrev aT:=@Fin.ext
abbrev aU:=@congrArg
abbrev aV:=@Finset.mem_insert
abbrev bF:=@le_trans
abbrev bG:=@Finset.mem_erase
abbrev bH:=@List
abbrev bL:=@Bool.and_eq_true
abbrev bN:=@Equiv.Perm
abbrev bW:=@DecidableEq
abbrev bY:=@Sym2.eq_iff
abbrev bZ:=@Finset.mem_sdiff
abbrev cF:=@dif_pos
abbrev cK:=@Bool
abbrev cL:=@Fintype
abbrev cP:=@Finset.mem_filter
abbrev cR:=@Finset.card_le_card
abbrev cU:=@Finset.eq_of_subset_of_card_le
abbrev cZ:=@Bool.or_eq_true
abbrev dC:=@if_neg
abbrev dE:=@Finset.mem_image
abbrev dF:=@Finset.card_pos
abbrev dK:=@Finset.mem_univ
abbrev dL:=@beq_iff_eq
abbrev dP:=@List.all_eq_true
abbrev dQ:=@if_pos
abbrev dT:=@SimpleGraph.mem_neighborFinset
abbrev dW:=@List.mem_cons
abbrev dX:=@ConnectedComponent.sound
abbrev eD:=@Finset.card_pair
abbrev eI:=@Walk.support_cons
abbrev eP:=@Finset.pair_comm
abbrev eQ:=@Walk.edges_cons
abbrev eZ:=@List.nodup_cons
abbrev fA:=@List.mem_filter
abbrev fG:=@Finset.mem_inter
abbrev fH:=@or_false
abbrev fT:=@List.mem_toFinset
abbrev fU:=@List.not_mem_nil
abbrev fV:=@Sum.inl.inj
abbrev gA:=@Finset.mem_union_right
abbrev gB:=@Nat.eq_of_beq_eq_true
abbrev gO:=@Bool.false_eq_true
abbrev gS:=@List.mem_cons_of_mem
abbrev gT:=@Function.Injective
abbrev gX:=@Finset.card_insert_of_notMem
abbrev gY:=@List.any_eq_true
abbrev gZ:=@Fin.mk.inj
abbrev hT:=@List.mem_map
abbrev hW:=@ConnectedComponent.exact
abbrev hZ:=@not_or
abbrev iI:=@Walk.edges_subset_edgeSet
abbrev iJ:=@Finset.mem_union_left
abbrev iK:=@Finset.card_univ
abbrev iS:=@Walk.fst_mem_support_of_mem_edges
abbrev iT:=@List.mem_range
abbrev iU:=@Sym2.map_mk
abbrev jb:=@Nat.mod_lt
abbrev jc:=@False.elim
abbrev jl:=@Finset.card_le_two
abbrev jm:=@Sym2.ind
abbrev jn:=@Finset.subset_univ
abbrev jo:=@List.range
abbrev jp:=@Finset.card_insert_le
abbrev jC:=@Finset.card_eq_two
abbrev jD:=@List.finRange
abbrev jO:=@SimpleGraph.deleteEdges_adj
abbrev jP:=@Finset.card_union_le
abbrev jQ:=@Finset.card_eq_one
abbrev jR:=@Nat.add
abbrev jS:=@Fintype.card_fin
abbrev jT:=@Bool.not_eq_true'
abbrev jU:=@Finset.card_erase_of_mem
abbrev kc:=@SimpleGraph.card_neighborFinset_eq_degree
abbrev kd:=@List.mem_cons_self
abbrev ke:=@Finset.mem_union
abbrev kD:=@Walk.start_mem_support
abbrev kE:=@Nat.le_of_ble_eq_true
abbrev kF:=@Finset.disjoint_left
abbrev kG:=@Subtype.ext
abbrev kH:=@Fin.elim0
abbrev kI:=@List.map_cons
abbrev kV:=@List.mem_singleton
abbrev kW:=@Finset.notMem_empty
abbrev kX:=@And.left
abbrev kY:=@List.mem_finRange
abbrev kZ:=@List.mem_filterMap
abbrev l0:=@Sum.inl_ne_inr
abbrev lh:=@SimpleGraph.mem_edgeFinset
abbrev li:=@Finset.card_eq_zero
abbrev lj:=@SimpleGraph.mem_edgeSet
abbrev lk:=@Finset.inter_eq_left
abbrev ll:=@Nat.ble_eq_true_of_le
abbrev lm:=@Finset.eq_empty_iff_forall_notMem
abbrev ln:=@Finset.image
abbrev lo:=@Subtype.mk.inj
abbrev lq:=@Nat.succ_le_succ
abbrev m6:=@Finset.card_erase_add_one
abbrev m7:=@SimpleGraph.edgeSet_deleteEdges
abbrev m8:=@List.mem_reverse
abbrev m9:=@Set.mem_singleton_iff
abbrev ma:=@Finset.card_sdiff
abbrev mb:=@Sum.inr.inj
abbrev mH:=@Set.mem_sdiff
abbrev mI:=@Finset.inter_subset_right
abbrev mJ:=@Walk.edges_reverse
abbrev mK:=@Finset.inter_subset_left
abbrev mL:=@Finset.insert_erase
abbrev mM:=@Nat.mod
abbrev mN:=@Nat.div
abbrev mO:=@Finset.card_sdiff_of_subset
abbrev mP:=@List.range'
abbrev mQ:=@Finset.card_sdiff_add_card_inter
abbrev mR:=@Finset.mem_compl
abbrev mS:=@Nat.not_lt
abbrev mT:=@Nat.add_left_cancel
abbrev mU:=@Nat.mod_eq_of_lt
abbrev mV:=@dif_neg
abbrev nA:=@Finset.card_image_le
abbrev nC:=@Finset.card_singleton
abbrev nD:=@Finset.card_union_add_card_inter
abbrev nE:=@List.tail_cons
abbrev nF:=@List.nodup_append
abbrev nG:=@Option.some.injEq
abbrev nH:=@Finset.sum_eq_zero_iff
abbrev nJ:=@Walk.edges_map
abbrev nK:=@Nat.add_eq
abbrev nL:=@Finset.card_image_of_injective
abbrev nM:=@List.contains_iff_mem
abbrev nO:=@Equiv.swap_apply_left
abbrev nP:=@Finset.image_insert
abbrev nQ:=@Finset.image_singleton
abbrev nR:=@Sym2.map.injective
abbrev nS:=@List.map_map
abbrev nT:=@Function.comp_def
abbrev nU:=@Sum.inr_ne_inl
abbrev nV:=@Classical.choose_spec
abbrev oD:=@Finset.card_image_of_injOn
abbrev oE:=@Walk.IsPath.of_cons
abbrev oF:=@Walk.support_nil
abbrev oG:=@Nat.strong_induction_on
abbrev oH:=@Walk.support_reverse
abbrev oI:=@Walk.take_spec
abbrev oJ:=@Finset.one_lt_card
abbrev oK:=@Walk.snd_mem_support_of_mem_edges
abbrev oL:=@Finset.mem_range
abbrev oM:=@Walk.isCycle_def
abbrev oN:=@Finset.card_union_of_disjoint
abbrev oO:=@Finset.union_sdiff_of_subset
abbrev oP:=@Finset.inter_comm
abbrev oQ:=@Finset.sdiff_union_inter
abbrev oR:=@List.toFinset_card_of_nodup
abbrev oS:=@List.find?_eq_none
abbrev oT:=@List.getElem_of_mem
abbrev oU:=@Option.some.inj
abbrev oV:=@Nat.lt_of_succ_lt_succ
abbrev oW:=@List.mem_flatMap
abbrev oX:=@Equiv.apply_symm_apply
abbrev oY:=@List.Nodup.of_map
abbrev qx:=@Finset.nonempty_iff_ne_empty
abbrev qy:=@List.map_congr_left
abbrev qz:=@Set.mem_insert_iff
abbrev qC:=@Walk.support_append
abbrev qE:=@Walk.length_reverse
abbrev qF:=@Nat.pos_of_ne_zero
abbrev qG:=@Finset.sum_congr
abbrev qH:=@Finset.card_empty
abbrev qI:=@Finset.card_bij
abbrev qJ:=@Finset.card_filter
abbrev qK:=@Finset.sum_insert
abbrev qL:=@Finset.mem_powersetCard
abbrev qM:=@Function.Surjective
abbrev qN:=@Bool.eq_false_iff
abbrev qO:=@List.mem_append
abbrev qP:=@Nat.add_sub_cancel_left
abbrev qQ:=@List.filterMap_cons
abbrev qR:=@Nat.add_sub_of_le
abbrev qS:=@of_decide_eq_true
abbrev sr:=@Finset.card_sdiff_add_card_eq_card
abbrev su:=@Walk.eq_of_length_eq_zero
abbrev sv:=@Finset.image_subset_image
abbrev sx:=@List.mem_singleton_self
abbrev sy:=@List.getElem?_eq_getElem
abbrev sz:=@Fintype.card_subtype_lt
namespace H1Proof
open SimpleGraph
def aD{a:Type}{K:ℕ}(G:Z a)(c:Y a->Fin K):Prop:=∀u v w:a,G.A u v->G.A u w->v≠w->c s(u,v)≠c s(u,w)
def bA{a:Type}{K:ℕ}(G:Z a)(c:Y a->Fin K):Prop:=∀(x:a)(p:G.Walk x x),p.IsCycle->3<=(p.edges.map c).toFinset.card
def bR{a:Type}{K:ℕ}(G:Z a)(c:Y a->Fin K):Prop:=aD G c/\bA G c
def F{a:Type}[cL a][bW a]{K:ℕ}(G:Z a)[aB G.A](c:Y a->Fin K)(u:a):aA (Fin K):=(G.neighborFinset u).image (λ w=>c s(u,w))
lemma aF{a:Type}[cL a][bW a]{K:ℕ}{G:Z a}[aB G.A]{c:Y a->Fin K}{u:a}{α:Fin K}:α∈F G c u↔∃w,G.A u w/\c s(u,w)=α:=by simp[F,dT]
lemma jN{a:Type}[cL a][bW a]{K:ℕ}(G:Z a)[aB G.A](c:Y a->Fin K)(u:a):(F G c u).card<=G.degree u:=by rw[<-kc];exact nA
lemma hO{a:Type}[cL a][bW a]{K:ℕ}{G:Z a}[aB G.A]{c:Y a->Fin K}(g:aD G c)(u:a):(F G c u).card=G.degree u:=by
 rw[<-kc,F];apply oD;intro x i y f b;by_contra d;exact g u x y ((dT G u x).l i) ((dT G u y).l f) d b
lemma gR{a:Type}{K:ℕ}{G:Z a}{c:Y a->Fin K}(i:aD G c){u x y:a}(b:G.A u x)(d:G.A u y)(f:c s(u,x)=c s(u,y)):x=y:=by by_contra g;exact i u x y b d g f
def bQ{a:Type}[bW a]{K:ℕ}(c:Y a->Fin K)(e:Y a)(α:Fin K):Y a->Fin K:=λ b=>if b=e then α else c b
lemma eF{a:Type}[bW a]{K:ℕ}(c:Y a->Fin K)(e:Y a)(α:Fin K):bQ c e α e=α:=dQ rfl
lemma cC{a:Type}[bW a]{K:ℕ}(c:Y a->Fin K){e b:Y a}(α:Fin K)(h:b≠e):bQ c e α b=c b:=dC h
def bP{a:Type}{K:ℕ}(b:bN (Fin K))(c:Y a->Fin K):Y a->Fin K:=λ e=>b (c e)
lemma cE{c:Type}{G:Z c}{u v a b:c}:(G.e {s(u,v)}).A a b↔G.A a b/\s(a,b)≠s(u,v):=by simp[jO]
lemma qn{a:Type}[cL a][bW a]{G:Z a}[aB G.A]{u v w:a}:(G.e {s(u,v)}).degree w<=G.degree w:=by simp only[<-kc];apply cR;intro x b;simp only[dT,cE]at b ⊢;exact b.1
lemma maxDegree_le_of_forall_degree_le{a:Type}[cL a](G:Z a)[aB G.A](d:ℕ)(h:∀w:a,G.degree w<=d):G.maxDegree<=d:=by by_cases c:(Finset.univ:aA a).Nonempty;{have f:(Finset.univ.image (λ w=>G.degree w)).Nonempty:=c.image _;obtain⟨m,g⟩:=Finset.max_of_nonempty f;have b:m∈Finset.univ.image (λ w=>G.degree w):=Finset.mem_of_max g;obtain⟨w,_,i⟩:=dE.l b;rw[SimpleGraph.maxDegree,g];simpa[i] using h w};{rw[Finset.not_nonempty_iff_eq_empty]at c;simp[SimpleGraph.maxDegree,c]}
lemma lg{a:Type}[cL a][bW a]{G:Z a}[aB G.A]{u v:a}:(G.e {s(u,v)}).maxDegree<=G.maxDegree:=
 maxDegree_le_of_forall_degree_le _ _ λ w=>
  bF qn (G._l w)
lemma oB{a:Type}[cL a][bW a]{G:Z a}[aB G.A]{u v:a}(aP:G.A u v):(G.e {s(u,v)}).degree u+1=G.degree u:=by
 simp only[<-kc];have d:(G.e {s(u,v)}).neighborFinset u=(G.neighborFinset u).erase v:=by
  ext x;simp only[dT,cE,bG,ne_eq];constructor;{rintro⟨b,c⟩;exact⟨λ h=>c (by subst h;rfl),b⟩};{
   rintro⟨c,b⟩;refine⟨b,λ h=>?_⟩;rw[bY]at h;rcases h with⟨_,rfl⟩|⟨rfl,_⟩;{exact c rfl};{exact aP.ne rfl}}
 rw[d];exact m6 ((dT G u v).r aP)
lemma mA{a:Type}[cL a][bW a]{G:Z a}[aB G.A]{u v:a}(aP:G.A u v):(G.e {s(u,v)}).degree v+1=G.degree v:=by rw[aJ];exact oB aP.symm
lemma qc{a:Type}[cL a][bW a]{G:Z a}[aB G.A]{u v:a}(aP:G.A u v):(G.e {s(u,v)}).edgeFinset.card<G.edgeFinset.card:=by apply Finset.card_lt_card;rw[Finset.ssubset_iff_of_subset];{refine⟨s(u,v),lh.r aP,?_⟩;simp[lh,m7]};{intro e b;simp only[lh,m7,mH]at b ⊢;exact b.1}
def X{V:Type}{K:ℕ}(G:Z V)(c:Y V->Fin K)(α β:Fin K):Z V where
 Adj u v:=G.A u v/\(c s(u,v)=α\/c s(u,v)=β)
 symm:=⟨λ _ _ ⟨h,hc⟩=>⟨h.s,by rwa[aJ]⟩⟩
 loopless:=⟨λ _ ⟨h,_⟩=>h.ne rfl⟩
instance bichromGraph_decidableRel{V:Type}{K:ℕ}(G:Z V)[aB G.A](c:Y V->Fin K)(α β:Fin K):aB (X G c α β).Adj:=λ u v=>inferInstanceAs (Decidable (G.A u v/\(c s(u,v)=α\/c s(u,v)=β)))
lemma rH{a:Type}{K:ℕ}(G:Z a)(c:Y a->Fin K)(α b:Fin K):X G c α b<=G:=λ _ _ h=>h.1
lemma gN{a:Type}[cL a][bW a]{K:ℕ}{G:Z a}[aB G.A]{c:Y a->Fin K}(g:aD G c)(α d:Fin K)(u:a):(X G c α d).degree u=(F G c u∩{α,d}).card:=by
 rw[<-kc];have b:Set.InjOn (λ w=>c s(u,w)) ((X G c α d).neighborFinset u:Set a):=λ x i y f=>
  gR g ((dT _ u x).l i).1 ((dT _ u y).l f).1
 rw[<-oD b];congr 1;ext k;simp only[dE,dT,fG,aF,aV,aO];exact⟨λ⟨w,⟨huw,hk⟩,h⟩=>⟨⟨w,huw,h⟩,h▸hk⟩,λ⟨⟨w,huw,h⟩,hk⟩=>⟨w,⟨huw,h.s▸hk⟩,h⟩⟩
lemma fE{a:Type}[cL a][bW a]{K:ℕ}{G:Z a}[aB G.A]{c:Y a->Fin K}(b:aD G c)(α d:Fin K)(u:a):(X G c α d).degree u<=2:=by rw[gN b];exact bF (cR mI) jl
lemma lP{a:Type}[cL a][bW a]{K:ℕ}{G:Z a}[aB G.A]{c:Y a->Fin K}(d:aD G c){α b:Fin K}{u:a}(h1:α∈F G c u)(h2:b∉F G c u):(X G c α b).degree u=1:=by
 rw[gN d,
  show F G c u∩{α,b}={α} by ext k;simp only[fG,aV,aO];grind,
  nC]
lemma iH{a:Type}[cL a][bW a]{K:ℕ}{G:Z a}[aB G.A]{c:Y a->Fin K}(b:aD G c){α d:Fin K}{u:a}(h1:α∉F G c u)(h2:d∈F G c u):(X G c α d).degree u=1:=by rw[gN b,eP,<-gN b];exact lP b h2 h1
lemma pF{d:Type}[cL d][bW d]{H:Z d}[aB H.A](eA:∀x,H.degree x<=2){u v:d}(p:H.Walk u v)(hp:p.IsPath)(hu:H.degree u=1)(hv:H.degree v=1)(aP:u≠v):∀x∈p.support,∀y,H.A x y->y∈p.support:=by
 intro x hx y ag;have af:∀z∈p.support,
    ((H.neighborFinset z).filter (·∈p.support)).card>=(if z=u\/z=v then 1 else 2):=by
  intro z hz;have ab:∀{a b:d}(q:H.Walk a b),q.IsPath->a≠b->∀w∈q.support,(w=a/\∃r∈q.support,H.A w r)\/(w=b/\∃r∈q.support,H.A w r)\/
     (∃f∈q.support,∃g∈q.support,f≠g/\H.A w f/\H.A w g):=by
    intro a b q;induction q with
    | nil=>intro _ k;exact P rfl k
    | @cons a c b a7 q' ih=>
     intro hq aj w hw;have ac:=hq.N;simp only[eI,eZ]at ac;have ad:q'.IsPath:=oE hq;simp only[eI,dW]at hw;rcases hw with rfl|a8;{exact O ⟨rfl,c,gS _ q'.start_mem_support,a7⟩};{
      by_cases ae:c=b
      {
       subst ae;have aa:q'=Walk.nil:=by
        cases q' with
        | nil=>rfl
        | cons h1 ah=>
         exfalso;have m:=ad.N;simp only[eI,eZ]at m;exact m.1 ah.end_mem_support
       subst aa;simp only[oF,kV]at a8;subst a8;exact I (O ⟨rfl,a,kd ..,a7.s⟩)};{
       rcases ih ad ae w a8 with⟨rfl,r,o,a6⟩|⟨rfl,r,o,a6⟩|⟨f,i,g,j,k,h1,h2⟩;{refine I (I ⟨a,kd ..,r,gS _ o,?_,a7.s,a6⟩);intro a5;subst a5;exact ac.1 o};{exact I (O ⟨rfl,r,gS _ o,a6⟩)};{exact I (I ⟨f,gS _ i,g,gS _ j,k,h1,h2⟩)}}}
  rcases ab p hp aP z hz with⟨rfl,r,o,a4⟩|⟨rfl,r,o,a4⟩|⟨f,i,g,j,k,h1,h2⟩;{simp only[true_or,↓reduceIte];exact dF.r ⟨r,cP.r ⟨(dT ..).r a4,o⟩⟩};{simp only[or_true,↓reduceIte];exact dF.r ⟨r,cP.r ⟨(dT ..).r a4,o⟩⟩};{
   split_ifs;{exact dF.r ⟨f,cP.r ⟨(dT ..).r h1,i⟩⟩};{
    have a9:({f,g}:aA d)⊆(H.neighborFinset z).filter (·∈p.support):=(by intro t ht;simp only[aV,aO]at ht;rcases ht with rfl|rfl;{exact cP.r ⟨(dT ..).r h1,i⟩};{exact cP.r ⟨(dT ..).r h2,j⟩});calc 2=({f,g}:aA d).card:=(eD k).s
     _<=((H.neighborFinset z).filter (·∈p.support)).card:=cR a9}}
 have ai:=af x hx;have s:(H.neighborFinset x).card<=(if x=u\/x=v then 1 else 2):=by rw[kc];split_ifs with h;{rcases h with rfl|rfl<;>omega};{exact eA x}
 have a5:(H.neighborFinset x).filter (·∈p.support)=H.neighborFinset x:=cU (Finset.filter_subset _ _) (bF s ai)
 have l:y∈(H.neighborFinset x).filter (·∈p.support):=by rw[a5];exact(dT H x y).r ag
 exact(cP.l l).2
lemma j9{f:Type}[cL f][bW f]{H:Z f}[aB H.A](eA:∀x,H.degree x<=2){u l g:f}(hu:H.degree u=1)(y:H.degree l=1)(an:H.degree g=1)(m:u≠l)(o:u≠g)(a5:H.aC u l)(a7:H.aC u g):l=g:=by
 obtain⟨ah⟩:=a5;let p:=ah.toPath;have k:=pF eA p.1 p.2 hu y m;have i:∀z,H.aC u z->z∈p.1.support:=by
  intro z ⟨q⟩;have aa:∀{a b:f}(r:H.Walk a b),a∈p.1.support->b∈p.1.support:=by
   intro a b r;induction r with
   | nil=>exact id
   | cons ab r' ih=>intro ha;exact ih (k _ ha _ ab)
  exact aa q p.1.start_mem_support
 have j:g∈p.1.support:=i g a7;have ae:∀{a b:f}(q:H.Walk a b),q.IsPath->a≠b->∀w∈q.support,
   w≠a->w≠b->2<=H.degree w:=by
  intro a b q;induction q with
  | nil=>intro _ a4;exact P rfl a4
  | @cons a c b am q' ih=>
   intro hq ab w hw al ad;have ag:=hq.N;simp only[eI,eZ]at ag;have af:q'.IsPath:=oE hq;simp only[eI,dW]at hw;rcases hw with rfl|a9;{exact P rfl al};{
    by_cases a8:w=c
    {
     subst a8;cases q' with
     | nil=>exact P rfl ad
     | @cons _ d _ ak a6=>
       have ao:d≠a:=λ h=>ag.1 (h▸gS _ a6.start_mem_support);rw[<-kc];have aj:({a,d}:aA f)⊆H.neighborFinset w:=(by intro t ht;simp only[aV,aO]at ht;rcases ht with rfl|rfl;{exact(dT H w _).r am.s};{exact(dT H w _).r ak});calc 2=({a,d}:aA f).card:=(eD ao.s).s
         _<=(H.neighborFinset w).card:=cR aj};{
     by_cases ai:c=b
     {
      subst ai;have ac:q'=Walk.nil:=by
        cases q' with
        | nil=>rfl
        | cons _ a6=>
          exfalso;have s:=af.N;simp only[eI,eZ]at s;exact s.1 a6.end_mem_support
      subst ac;simp only[oF,kV]at a9;exact P a9 a8}
     {exact ih af ai w a9 a8 ad}}}
 by_contra a4;have h2:=ae p.1 p.2 m g j o.s (Ne.s a4);omega
lemma s0{f:Type}[cL f][bW f](G:Z f)[aB G.A](av:G.maxDegree<=4):∃c:Y f->B,aD G c:=by
 have ae:∀{H:Z f}[aB H.A]{c:Y f->B}{p q:f}{α:B},
   aD (H.e {s(p,q)}) c->α∉F (H.e {s(p,q)}) c p->
   α∉F (H.e {s(p,q)}) c q->aD H (bQ c s(p,q) α):=by
  intro H _ c p q α hc hαp hαq;have h1:∀{a b d},H.A a b->H.A a d->b≠d->s(a,b)=s(p,q)->
    bQ c s(p,q) α s(a,b)≠bQ c s(p,q) α s(a,d):=by
   intro a b d a5 aa ah he;have ag:s(a,d)≠s(p,q):=(by intro h;rw[<-he,bY]at h;rcases h with⟨_,rfl⟩|⟨rfl,_⟩;exact ah rfl;exact a5.ne rfl);rw[he,eF,cC _ _ ag];intro h;rw[bY]at he;rcases he with⟨rfl,rfl⟩|⟨rfl,rfl⟩;{exact hαp (aF.r ⟨d,cE.r ⟨aa,ag⟩,h.s⟩)};{exact hαq (aF.r ⟨d,cE.r ⟨aa,ag⟩,h.s⟩)}
  intro a b d a5 aa ah;by_cases e1:s(a,b)=s(p,q);· exact h1 a5 aa ah e1
  by_cases e2:s(a,d)=s(p,q);· exact(h1 aa a5 ah.s e2).s
  rw[cC _ _ e1,cC _ _ e2];exact hc a b d (cE.r ⟨a5,e1⟩) (cE.r ⟨aa,e2⟩) ah
 have ar:∀{H:Z f}[aB H.A]{c:Y f->B}{p q:f}{α:B},
   aD H c->α∉F H c p->α∉F H c q->aD H (bQ c s(p,q) α):=
  λ hc hp hq=>ae (λ a b d h1 h2=>hc a b d (cE.l h1).1 (cE.l h2).1) (λ hm=>by obtain⟨w,hw,i⟩:=aF.l hm;exact hp (aF.r ⟨w,(cE.l hw).1,i⟩)) (λ hm=>by obtain⟨w,hw,i⟩:=aF.l hm;exact hq (aF.r ⟨w,(cE.l hw).1,i⟩))
 suffices ∀(m:ℕ)(G:Z f)[aB G.A],
   G.edgeFinset.card=m->G.maxDegree<=4->∃c:Y f->B,aD G c from this G.edgeFinset.card G rfl av
 intro m;induction m using oG with|h m ih=>
  intro G _ hcard av;by_cases ak:G.edgeFinset=∅;{exact⟨λ _=>0,λ u v _ aP _ _=>P (ak▸(lh.r aP:s(u,v)∈G.edgeFinset)) (kW _)⟩};obtain⟨e,he⟩:=qx.r ak;induction e using jm with|_ u v=>
   have aP:G.A u v:=lh.l he;set t:=G.e {s(u,v)};have ax:t.maxDegree<=4:=bF lg av;obtain⟨c,hc⟩:=ih t.edgeFinset.card (hcard▸qc aP) t rfl ax;have bl:t.degree u<=3:=(by have:t.degree u+1=G.degree u:=oB aP;have:=G._l u;omega);have bk:t.degree v<=3:=(by have:t.degree v+1=G.degree v:=mA aP;have:=G._l v;omega);set U:=F t c u;set W:=F t c v;by_cases ai:∃α:B,α∉U/\α∉W;{obtain⟨α,bf,bb⟩:=ai;exact⟨_,ae hc bf bb⟩};push Not at ai;have bn:U.card<=3:=bF (jN t c u) bl;have bm:W.card<=3:=bF (jN t c v) bk;have bq:(U∪W).card=6:=(by rw[show U∪W=Finset.univ by ext k;simp only[ke,dK,iff_true];by_cases hk:k∈U;exact O hk;exact I (ai k hk)];simp);have:=nD U W;have bp:U.card=3:=aE;have bo:W.card=3:=aE;have ac:U∩W=∅:=li.l aE;obtain⟨α,au⟩:=dF.l (by omega:0<U.card);obtain⟨x,am,bh⟩:=aF.l au;set Cx:=F t c x;have bj:Cx.card<=4:=bF (jN t c x) (bF (t._l x) ax);have b5:α∈Cx:=aF.r ⟨u,am.s,by rwa[aJ]⟩
   have al:α∉W:=λ h=>kW α (ac▸fG.r ⟨au,h⟩);have a6:∀{j:Y f->B}{β:B},aD t j->β≠α->(∀w,t.A u w->j s(u,w)=c s(u,w))->(∀w,t.A v w->j s(v,w)=c s(v,w))->
      β∉F t j u->β∉F t j x->∃bi:Y f->B,aD G bi:=by
    intro j β a4 ba be bc bd bg;refine⟨_,ae (α:=α) (ar a4 bd bg) (λ hm=>?_) (λ hm=>?_)⟩
    {
     obtain⟨w,b0,i⟩:=aF.l hm;by_cases b7:w=x;· subst b7;rw[eF]at i;exact ba i
     rw[cC _ _ (by intro h;rw[bY]at h;rcases h with⟨_,rfl⟩|⟨rfl,_⟩;exact b7 rfl;exact am.ne rfl),be w b0]at i;exact b7 (gR hc b0 am (i.t bh.s))};{
     obtain⟨w,az,i⟩:=aF.l hm;have ag:s(v,w)≠s(u,x):=(by intro h;rw[bY]at h;rcases h with⟨h1,_⟩|⟨h1,_⟩;exact aP.ne.s h1;subst h1;exact(cE.l am).2 (by rw[aJ]));rw[cC _ _ ag,bc w az]at i;exact al (aF.r ⟨w,az,i⟩)}
   by_cases o:∃β∈W,β∉Cx;{obtain⟨β,y,b9⟩:=o;have a8:β∉U:=λ h=>kW β (ac▸fG.r ⟨h,y⟩);exact a6 hc (λ h=>al (h▸y)) (λ _ _=>rfl) (λ _ _=>rfl) a8 b9};push Not at o;have ay:Cx=insert α W:=(cU
    (λ k hk=>(aV.l hk).e (·▸b5) (o k)) (by rw[gX al,bo];omega)).s
   obtain⟨γ,aw⟩:=dF.l (by have:=m6 au;omega:0<(U.erase α).card);obtain⟨b6,b4⟩:=bG.l aw;have ad:γ∉W:=λ h=>kW γ (ac▸fG.r ⟨b4,h⟩);have aq:γ∉Cx:=(by rw[ay,aV];push Not;exact⟨b6,ad⟩);obtain⟨β,y⟩:=dF.l (by omega:0<W.card);have a8:β∉U:=λ h=>kW β (ac▸fG.r ⟨h,y⟩);have ab:γ≠β:=λ h=>ad (h▸y);let H:=X t c γ β;let sw:B->B:=λ k=>if k=γ then β else if k=β then γ else k
   let j:Y f->B:=Sym2.lift ⟨λ a b=>if H.aC x a/\H.aC x b then sw (c s(a,b)) else c s(a,b),
    λ a b=>by dsimp only;simp only[aJ (a:=a) (b:=b),and_comm]⟩
   have g:∀a b,t.A a b->j s(a,b)=if H.aC x a then sw (c s(a,b)) else c s(a,b):=λ a b a5=>by
    change (if H.aC x a/\H.aC x b then _ else _)=_
    have b8:(c s(a,b)=γ\/c s(a,b)=β)->(H.aC x a↔H.aC x b):=λ a9=>
      ⟨λ hr=>hr.t ⟨Walk.cons ⟨a5,a9⟩ Walk.nil⟩,λ hr=>hr.t ⟨Walk.cons ⟨a5.s,by rwa[aJ]⟩ Walk.nil⟩⟩
    by_cases a9:c s(a,b)=γ\/c s(a,b)=β
    {
     by_cases a7:H.aC x a;· rw[dQ ⟨a7,(b8 a9).l a7⟩,dQ a7]
     {rw[dC (λ h=>a7 h.1),dC a7]}}
    {push Not at a9;simp[sw,a9.1,a9.2]}
   have a4:aD t j:=λ a b d a5 aa ah ao=>by rw[g a b a5,g a d aa]at ao;have ag:=hc a b d a5 aa ah;by_cases a7:H.aC x a;{rw[dQ a7,dQ a7]at ao;dsimp only[sw]at ao;split_ifs at ao<;>simp_all [ab,ab.s]};{rw[dC a7,dC a7]at ao;exact ag ao}
   have af:¬ (H.aC x u/\H.aC x v):=λ⟨aj,b3⟩=>aP.ne (j9 (fE hc γ β) (iH hc aq (o β y)) (lP hc b4 a8) (iH hc ad y)
    am.ne.s (λ h=>(cE.l am).2 (by subst h;rfl)) aj b3)
   have r:∀{z:f}{k1 k2:B},(k1=γ/\k2=β\/k1=β/\k2=γ)->
      H.aC x z->k2∉F t c z->k1∉F t j z:=λ{z k1 k2} hk hrz hk2 hm=>by
    obtain⟨w,an,i⟩:=aF.l hm;rw[g z w an,dQ hrz]at i;dsimp only[sw]at i;rcases hk with⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>split_ifs at i with h1 h2
    {exact ab i.s};{exact hk2 (aF.r ⟨w,an,h2⟩)};{exact h1 i};{exact hk2 (aF.r ⟨w,an,h1⟩)};{exact ab i};{exact h2 i}
   have l:∀{z:f}{k:B},¬ H.aC x z->k∉F t c z->k∉F t j z:=λ{z _} hrz hk hm=>by obtain⟨w,an,i⟩:=aF.l hm;rw[g z w an,dC hrz]at i;exact hk (aF.r ⟨w,an,i⟩)
   by_cases aj:H.aC x u;{exact⟨_,ae a4 (r (O ⟨rfl,rfl⟩) aj a8) (l (λ h=>af ⟨aj,h⟩) ad)⟩};by_cases b3:H.aC x v;{exact⟨_,ae a4 (l aj a8) (r (I ⟨rfl,rfl⟩) b3 ad)⟩};exact a6 a4 (λ h=>al (h▸y)) (λ w b0=>by rw[g u w b0,dC aj]) (λ w az=>by rw[g v w az,dC b3]) (l aj a8) (r (I ⟨rfl,rfl⟩) (Reachable.refl x) aq)
end H1Proof
namespace H1Proof
open SimpleGraph
lemma sa{a:Type}{G:Z a}{u w v x:a}(d:G.A u w)(f:G.Walk w v)(b:(Walk.cons d f).support.Nodup)(c:s(u,x)∈(Walk.cons d f).edges):w=x:=by
 simp only[eI,eZ]at b;simp only[eQ,dW]at c;rcases c with g|i
 {
  rw[bY]at g;rcases g with⟨_,rfl⟩|⟨rfl,_⟩;{rfl};{exact P rfl d.ne}}
 {exact P (iS f i) b.1}
lemma mB{c:Type}[bW c]{G:Z c}{z a b:c}(p:G.Walk z z)(hp:p.IsCycle)(a4:s(a,b)∈p.edges):∃(h:G.A a b)(q:G.Walk b a),(Walk.cons h q).IsCycle/\(∀e,e∈(Walk.cons h q).edges↔e∈p.edges):=by
 have ha:a∈p.support:=iS p a4;let r:G.Walk a a:=p.rotate a ha;have i:r.IsCycle:=hp.rotate ha;have f:∀e,e∈r.edges↔e∈p.edges:=λ e=>(Walk.rotate_edges p a ha).mem_iff;have o:s(a,b)∈r.edges:=(f _).r a4;cases hr:r with
 | nil=>exact P hr i.ne_nil
 | @cons _ w _ t y=>
  by_cases a5:w=b;{subst a5;refine⟨t,y,hr▸i,?_⟩;intro e;rw[<-hr];exact f e};{
   have u:s(a,b)∈y.edges:=by
    rw[hr,eQ,dW]at o;rcases o with h1|h2
    {
     rw[bY]at h1;rcases h1 with⟨_,rfl⟩|⟨rfl,_⟩;{exact P rfl a5};{exact P rfl t.ne}}
    {exact h2}
   have k:y.support.Nodup:=(by have a7:=i.N;rw[hr,eI,nE]at a7;exact a7);have g:y.reverse.support.Nodup:=(by rw[oH];exact List.nodup_reverse.r k);have d:s(a,b)∈y.reverse.edges:=(by rw[mJ,m8];exact u);cases hrr':y.reverse with
   | nil=>
    rw[hrr']at d;simp at d
   | @cons _ w' _ m x=>
    rw[hrr']at g d;have a6:w'=b:=sa m x g d;subst a6;have l:r.reverse=Walk.cons m (x.append (Walk.cons t.s Walk.nil)):=(by rw[hr,Walk.reverse_cons,hrr',Walk.cons_append]);have j:r.reverse.IsCycle:=i.reverse;refine⟨m,x.append (Walk.cons t.s Walk.nil),l▸j,?_⟩;intro e;rw[<-l,mJ,m8];exact f e}
lemma nk{d:Type}{K:ℕ}{G:Z d}{c:Y d->Fin K}(hc:aD G c){a b:d}(g:G.A a b)(q:G.Walk b a)(a6:(Walk.cons g q).IsCycle)(a9:((Walk.cons g q).edges.map c).toFinset.card<3):∃u:Fin K,u≠c s(a,b)/\(∀e∈(Walk.cons g q).edges,c e=c s(a,b)\/c e=u)/\(∃y:d,G.A b y/\s(b,y)∈(Walk.cons g q).edges/\s(b,y)≠s(a,b)/\c s(b,y)=u/\∃r:d,G.A y r/\s(y,r)≠s(a,b)/\c s(y,r)=c s(a,b)):=by
 set α:=c s(a,b);cases q with
 | nil=>exact P rfl g.ne
 | @cons _ y _ o q'=>
  have f:=a6.edges_nodup;simp only[eQ,eZ,dW]at f;have l:s(b,y)≠s(a,b):=λ h=>f.1 (O h.s);have a7:y≠a:=λ h=>l (by subst h;exact aJ);set u:=c s(b,y);have z:u≠α:=by have:=hc b y a o g.s a7;rw[aJ (a:=b) (b:=a)]at this;exact this
  have a4:∀e∈(Walk.cons g (Walk.cons o q')).edges,c e=α\/c e=u:=by
   intro e he;set S:=((Walk.cons g (Walk.cons o q')).edges.map c).toFinset;have ac:α∈S:=(by simp only[S,fT,hT,eQ];exact⟨s(a,b),kd ..,rfl⟩);have ab:u∈S:=(by simp only[S,fT,hT,eQ];exact⟨s(b,y),gS _ (kd ..),rfl⟩);have ad:c e∈S:=(by simp only[S,fT,hT];exact⟨e,he,rfl⟩);by_contra w;push Not at w;have a8:({α,u,c e}:aA (Fin K))⊆S:=(by intro x hx;simp only[aV,aO]at hx;rcases hx with rfl|rfl|rfl<;>assumption);have h3:({α,u,c e}:aA (Fin K)).card=3:=(by rw[gX,gX,nC];{simp[w.2.s]};{simp[z.s,w.1.s]});have:=cR a8;omega
  cases q' with
  | nil=>exact P rfl a7
  | @cons _ r _ t aa=>
   have j:s(y,r)≠s(b,y):=(by have:=f.2.1;intro h;exact this (by rw[<-h];exact kd ..));have a5:r≠b:=λ h=>j (by subst h;exact aJ);have i:c s(y,r)≠u:=(by have:=hc y r b t o.s a5;rw[aJ (a:=y) (b:=b)]at this;exact this);have m:s(y,r)∈(Walk.cons g (Walk.cons o (Walk.cons t aa))).edges:=(by simp[eQ]);have p:c s(y,r)=α:=(a4 _ m).resolve_right i;have k:s(y,r)≠s(a,b):=(by intro h;exact f.1 (I (by rw[<-h];exact kd ..)));exact⟨u,z,a4,y,o,by simp[eQ],l,rfl,r,t,k,p⟩
lemma eN{c:Type}{a b d u v:c}(h1:s(a,b)=s(u,v))(f:a≠b)(g:b≠d):s(a,d)≠s(u,v):=by intro h;rw[<-h1,bY]at h;rcases h with⟨_,rfl⟩|⟨rfl,_⟩;{exact g rfl};{exact f rfl}
lemma kt{f:Type}[cL f][bW f]{K:ℕ}{G:Z f}[aB G.A]{u v:f}{c:Y f->Fin K}{α:Fin K}(t:aD (G.e {s(u,v)}) c)(r:α∉F (G.e {s(u,v)}) c u)(q:α∉F (G.e {s(u,v)}) c v):aD G (bQ c s(u,v) α):=by
 intro a b d m p o;by_cases i:s(a,b)=s(u,v)
 {
  have l:s(a,d)≠s(u,v):=eN i m.ne o;rw[bQ,dQ i,bQ,dC l];intro g;have j:(G.e {s(u,v)}).A a d:=cE.r ⟨p,l⟩;rw[bY]at i;rcases i with⟨rfl,rfl⟩|⟨rfl,rfl⟩;{exact r (aF.r ⟨d,j,g.s⟩)};{exact q (aF.r ⟨d,j,g.s⟩)}};{
  by_cases l:s(a,d)=s(u,v)
  {
   rw[bQ,dC i,bQ,dQ l];intro g;have k:(G.e {s(u,v)}).A a b:=cE.r ⟨m,i⟩;rw[bY]at l;rcases l with⟨rfl,rfl⟩|⟨rfl,rfl⟩;{exact r (aF.r ⟨b,k,g⟩)};{exact q (aF.r ⟨b,k,g⟩)}};{
   rw[cC _ _ i,cC _ _ l];exact t a b d (cE.r ⟨m,i⟩) (cE.r ⟨p,l⟩) o}}
lemma kB{d:Type}[cL d][bW d]{K:ℕ}{G:Z d}[aB G.A]{u v:d}{c:Y d->Fin K}{α:Fin K}(hc:bR (G.e {s(u,v)}) c)(hu:α∉F (G.e {s(u,v)}) c u)(hv:α∉F (G.e {s(u,v)}) c v)(m:¬ bA G (bQ c s(u,v) α)):∃l:Fin K,l∈F (G.e {s(u,v)}) c u/\l∈F (G.e {s(u,v)}) c v/\l≠α/\(X (G.e {s(u,v)}) c α l).aC u v:=by
 set G':=G.e {s(u,v)};set c':=bQ c s(u,v) α;have af:aD G c':=kt hc.1 hu hv;simp only[bA]at m;push Not at m;obtain⟨z,p,hp,ad⟩:=m;have w:s(u,v)∈p.edges:=by
  by_contra aa;have ae:∀e∈p.edges,e∈G'.edgeSet:=by intro e he;simp only[G',m7,mH,m9];exact⟨iI p he,λ h=>aa (h▸he)⟩
  have h3:=hc.2 z (p.transfer G' ae) (hp.transfer ae);have t:(p.transfer G' ae).edges.map c=p.edges.map c':=by rw[Walk.edges_transfer];apply qy;intro e he;have g:e≠s(u,v):=λ h=>aa (h▸he);exact(cC c α g).s
  rw[t]at h3;omega
 obtain⟨h1,q,a7,am⟩:=mB p hp w;have a4:((Walk.cons h1 q).edges.map c').toFinset.card<3:=by
  have ai:((Walk.cons h1 q).edges.map c').toFinset=(p.edges.map c').toFinset:=by ext k;simp only[fT,hT,am]
  rw[ai];exact ad
 obtain⟨l,i,a9,y,an,_,a8,o,_⟩:=nk af h1 q a7 a4
 dsimp only[c']at i o;rw[eF]at i;rw[cC _ _ a8]at o;have aj:l∈F G' c v:=aF.r ⟨y,cE.r ⟨an,a8⟩,o⟩;have f:s(u,v)∉q.edges:=by have ah:=a7.edges_nodup;rw[eQ,eZ]at ah;exact ah.1
 have ac:∀e∈q.edges,e∈(X G' c α l).edgeSet:=by
  intro e he;have g:e≠s(u,v):=λ h=>f (h▸he);have ag:e∈G.edgeSet:=iI q he;have r:c e=α\/c e=l:=by have h:=a9 e (by rw[eQ];exact gS _ he);dsimp only[c']at h;rwa[eF,cC _ _ g]at h
  induction e using jm with
  | _ a b=>
   simp only[lj]at ag ⊢;exact⟨cE.r ⟨ag,g⟩,r⟩
 have a5:(X G' c α l).aC u v:=⟨(q.transfer (X G' c α l) ac).reverse⟩;have ak:l∈F G' c u:=by
  cases hqr:q.reverse with
  | nil=>exact P rfl h1.ne
  | @cons _ x _ al q'=>
   have j:s(u,x)∈q.edges:=(by rw[<-m8,<-mJ,hqr,eQ];exact kd ..);have g:s(u,x)≠s(u,v):=λ h=>f (h▸j);have r:c s(u,x)=α\/c s(u,x)=l:=(by have h:=a9 s(u,x) (by rw[eQ];exact gS _ j);dsimp only[c']at h;rw[eF,cC _ _ g]at h;exact h);have a6:G'.A u x:=cE.r ⟨al,g⟩;have ab:c s(u,x)≠α:=λ h=>hu (aF.r ⟨x,a6,h⟩);exact aF.r ⟨x,a6,r.resolve_left ab⟩
 exact⟨l,ak,aj,i,a5⟩
lemma nt{a:Type}[cL a][bW a]{K:ℕ}{G:Z a}[aB G.A]{u v:a}{c:Y a->Fin K}{α:Fin K}(l:bR (G.e {s(u,v)}) c)(k:α∉F (G.e {s(u,v)}) c u)(j:α∉F (G.e {s(u,v)}) c v)(g:∀i∈F (G.e {s(u,v)}) c u∩F (G.e {s(u,v)}) c v,¬ (X (G.e {s(u,v)}) c α i).aC u v):bR G (bQ c s(u,v) α):=by refine⟨kt l.1 k j,?_⟩;by_contra b;obtain⟨i,f,d,_,m⟩:=kB l k j b;exact g i (fG.r ⟨f,d⟩) m
lemma gW{a:Type}[cL a][bW a]{K:ℕ}{G:Z a}[aB G.A]{c:Y a->Fin K}(hc:aD G c){α m:Fin K}{u v x:a}(a4:α≠m)(aP:u≠v)(l:α∉F G c u)(k:G.A u x)(b:c s(u,x)=m)(hr:(X G c α m).aC u v)(o:x≠v):α∈F G c x:=by
 obtain⟨w⟩:=hr;let p:=w.toPath;cases hp:p.1 with
 | nil=>exact P rfl aP
 | @cons _ y _ j q=>
  have a5:y=x:=by rcases j.2 with g|i;{exact P (aF.r ⟨y,j.1,g⟩) l};{exact gR hc j.1 k (i.t b.s)}
  subst a5;cases hq:q with
  | nil=>exact P rfl o
  | @cons _ z _ d q'=>
   have f:=p.2.N;rw[hp,hq,eI,eI]at f;have t:z≠u:=(by simp only[eZ,dW]at f;intro r;subst r;exact f.1 (I q'.start_mem_support));rcases d.2 with g|i;{exact aF.r ⟨z,d.1,g⟩};{
    exfalso;have h1:c s(y,u)=m:=(by rw[aJ];exact b);exact hc y z u d.1 k.s t (i.t h1.s)}
lemma oA{f:Type}[cL f][bW f]{K:ℕ}{G:Z f}[aB G.A]{c:Y f->Fin K}(hc:bR G c){u x:f}(a8:G.A u x){t:Fin K}(y:t∉F G c u)(a5:t∉F G c x)(ag:∀r,r≠c s(u,x)->r∈F G c u->r∈F G c x->¬ (X (G.e {s(u,x)}) c t r).aC u x):bR G (bQ c s(u,x) t):=by
 set G':=G.e {s(u,x)};have af:bR G' c:=by
  refine⟨λ a b d a9 ai ad=>hc.1 a b d (cE.l a9).1 (cE.l ai).1 ad,?_⟩;intro z p hp;have a6:∀e∈p.edges,e∈G.edgeSet:=λ e he=>by have h:=iI p he;simp only[G',m7,mH]at h;exact h.1
  have h3:=hc.2 z (p.transfer G a6) (hp.transfer a6);rwa[Walk.edges_transfer]at h3
 have k:t∉F G' c u:=λ h=>by obtain⟨w,ab,m⟩:=aF.l h;exact y (aF.r ⟨w,(cE.l ab).1,m⟩)
 have q:t∉F G' c x:=λ h=>by obtain⟨w,ah,m⟩:=aF.l h;exact a5 (aF.r ⟨w,(cE.l ah).1,m⟩)
 apply nt af k q;intro r aa;obtain⟨o,l⟩:=fG.l aa;obtain⟨a,g,j⟩:=aF.l o;obtain⟨b,a4,a7⟩:=aF.l l;have i:r≠c s(u,x):=by intro ac;have ae:a≠x:=λ h=>(cE.l g).2 (by subst h;rfl);exact hc.1 u a x (cE.l g).1 a8 ae (j.t ac)
 exact ag r i (aF.r ⟨a,(cE.l g).1,j⟩) (aF.r ⟨b,(cE.l a4).1,a7⟩)
def eV{a:Type}[bW a]{K:ℕ}(c:Y a->Fin K)(u i j:a):Y a->Fin K:=bQ (bQ c s(u,i) (c s(u,j))) s(u,j) (c s(u,i))
lemma iG{a:Type}[bW a]{K:ℕ}(c:Y a->Fin K){u i j:a}(d:i≠j)(b:u≠i):eV c u i j s(u,i)=c s(u,j):=by have f:s(u,i)≠s(u,j):=(eN rfl b d).s;simp only[eV,cC _ _ f,eF]
lemma iN{a:Type}[bW a]{K:ℕ}(c:Y a->Fin K)(u i j:a):eV c u i j s(u,j)=c s(u,i):=eF ..
lemma eC{a:Type}[bW a]{K:ℕ}(c:Y a->Fin K){u i j:a}{e:Y a}(h1:e≠s(u,i))(h2:e≠s(u,j)):eV c u i j e=c e:=by simp only[eV,cC _ _ h2,cC _ _ h1]
lemma o8{f:Type}[cL f][bW f]{K:ℕ}{G:Z f}[aB G.A]{c:Y f->Fin K}(z:aD G c){u i j:f}(q:G.A u i)(y:G.A u j)(w:i≠j)(h1:c s(u,j)∉F G c i)(h2:c s(u,i)∉F G c j):aD G (eV c u i j):=by
 set α:=c s(u,i);set β:=c s(u,j);have r:α≠β:=z u i j q y w;intro a b d o t x;by_cases p:s(a,b)=s(u,i)
 {
  have l:s(a,d)≠s(u,i):=eN p o.ne x;rw[p,iG c w q.ne];by_cases k:s(a,d)=s(u,j);{rw[k,iN];exact r.s};{
   rw[eC c l k];intro g;rw[bY]at p;rcases p with⟨rfl,rfl⟩|⟨rfl,rfl⟩;{have a5:d≠j:=λ h=>k (by subst h;rfl);exact z a d j t y a5 g.s};{exact h1 (aF.r ⟨d,t,g.s⟩)}}};{
  by_cases l:s(a,b)=s(u,j)
  {
   have k:s(a,d)≠s(u,j):=eN l o.ne x;rw[l,iN];by_cases m:s(a,d)=s(u,i);{rw[m,iG c w q.ne];exact r};{
    rw[eC c m k];intro g;rw[bY]at l;rcases l with⟨rfl,rfl⟩|⟨rfl,rfl⟩;{have a7:d≠i:=λ h=>m (by subst h;rfl);exact z a d i t q a7 g.s};{exact h2 (aF.r ⟨d,t,g.s⟩)}}};{
   rw[eC c p l];by_cases m:s(a,d)=s(u,i)
   {
    rw[m,iG c w q.ne];intro g;rw[bY]at m;rcases m with⟨rfl,rfl⟩|⟨rfl,rfl⟩;{have a6:b≠j:=λ h=>l (by subst h;rfl);exact z a b j o y a6 g};{exact h1 (aF.r ⟨b,o,g⟩)}};{
    by_cases k:s(a,d)=s(u,j)
    {
     rw[k,iN];intro g;rw[bY]at k;rcases k with⟨rfl,rfl⟩|⟨rfl,rfl⟩;{have a4:b≠i:=λ h=>p (by subst h;rfl);exact z a b i o q a4 g};{exact h2 (aF.r ⟨b,o,g⟩)}};{
     rw[eC c m k];exact z a b d o t x}}}}
lemma rV{d:Type}[cL d][bW d]{K:ℕ}{G:Z d}[aB G.A]{c:Y d->Fin K}(hc:bR G c){u i j:d}(ae:G.A u i)(au:G.A u j)(ak:i≠j)(h1:c s(u,j)∉F G c i)(h2:c s(u,i)∉F G c j)(ao:∀h,G.A u h->h≠i->h≠j->(c s(u,h)∉F G c i/\c s(u,h)∉F G c j)\/(c s(u,j)∉F G c h/\c s(u,i)∉F G c h)):bR G (eV c u i j):=by
 set c':=eV c u i j;have a8:aD G c':=o8 hc.1 ae au ak h1 h2;refine⟨a8,?_⟩;intro z p hp;by_contra av;push Not at av;have an:s(u,i)∈p.edges\/s(u,j)∈p.edges:=by
  by_contra al;push Not at al;have h3:=hc.2 z p hp;have m:p.edges.map c'=p.edges.map c:=by apply qy;intro e he;exact eC c (λ h=>al.1 (h▸he)) (λ h=>al.2 (h▸he))
  rw[m]at av;omega
 have aj:∀(a b:d),(a=i/\b=j\/a=j/\b=i)->
    s(u,a)∈p.edges->False:=by
  intro a b f bk;have bm:a≠b:=by rcases f with⟨rfl,rfl⟩|⟨rfl,rfl⟩;exact ak;exact ak.s
  have b5:G.A u a:=by rcases f with⟨rfl,rfl⟩|⟨rfl,rfl⟩;exact ae;exact au
  have bq:G.A u b:=by rcases f with⟨rfl,rfl⟩|⟨rfl,rfl⟩;exact au;exact ae
  have b0:c' s(u,a)=c s(u,b):=by rcases f with⟨rfl,rfl⟩|⟨rfl,rfl⟩;{exact iG c ak ae.ne};{exact iN c u b a}
  have b4:c' s(u,b)=c s(u,a):=by rcases f with⟨rfl,rfl⟩|⟨rfl,rfl⟩;{exact iN c u a b};{exact iG c ak ae.ne}
  have b3:c s(u,b)∉F G c a:=by rcases f with⟨rfl,rfl⟩|⟨rfl,rfl⟩;exact h1;exact h2
  obtain⟨aa,q1,bd,ay⟩:=mB p hp bk;have aq:((Walk.cons aa q1).edges.map c').toFinset.card<3:=by
    have ai:((Walk.cons aa q1).edges.map c').toFinset=(p.edges.map c').toFinset:=(by ext k;simp only[fT,hT,ay]);rw[ai];exact av
  obtain⟨β,bp,b9,y,be,_,bg,w,_⟩:=nk a8 aa q1 bd aq
  have af:s(a,u)∈p.edges:=by rwa[aJ]
  obtain⟨ah,q2,az,aw⟩:=mB p hp af;have ar:((Walk.cons ah q2).edges.map c').toFinset.card<3:=by
    have ai:((Walk.cons ah q2).edges.map c').toFinset=(p.edges.map c').toFinset:=(by ext k;simp only[fT,hT,aw]);rw[ai];exact av
  obtain⟨b6,t,_,h,ba,ab,bj,g,h',bl,bo,l⟩:=nk a8 ah q2 az ar
  have am:b6=β:=by have hm:s(u,h)∈(Walk.cons aa q1).edges:=(ay _).r ((aw _).l ab);have hd:=b9 s(u,h) hm;rw[g]at hd;rw[aJ]at t;exact hd.resolve_left t
  subst am;have bc:y≠u:=λ h=>bg (by subst h;exact aJ);have a4:s(a,y)≠s(u,i):=by intro m;rw[bY]at m;rcases m with⟨a5,_⟩|⟨_,a6⟩;{exact b5.ne.s a5};{exact bc a6}
  have x:s(a,y)≠s(u,j):=by intro m;rw[bY]at m;rcases m with⟨a5,_⟩|⟨_,a6⟩;{exact b5.ne.s a5};{exact bc a6}
  dsimp only[c']at w g l;rw[eC c a4 x]at w;have r:b6∈F G c a:=aF.r ⟨y,be,w⟩;have bf:h≠a:=λ m=>bj (by subst m;exact aJ);by_cases b8:h=b
  {
   subst b8;change c' s(u,h)=b6 at g;rw[b4]at g;have bn:c s(a,y)=c s(a,u):=(by rw[aJ (a:=a) (b:=u)];exact w.t g.s);exact hc.1 a y u be b5.s bc bn};{
   have bh:h≠i:=(by rcases f with⟨rfl,rfl⟩|⟨rfl,rfl⟩;exact bf;exact b8);have bi:h≠j:=(by rcases f with⟨rfl,rfl⟩|⟨rfl,rfl⟩;exact b8;exact bf);have q:s(u,h)≠s(u,i):=eN rfl ae.ne bh.s;have o:s(u,h)≠s(u,j):=eN rfl au.ne bi.s;rw[eC c q o]at g;rcases ao h ba bh bi with⟨b7,bb⟩|⟨bb,b7⟩
   {
    rcases f with⟨rfl,rfl⟩|⟨rfl,rfl⟩;{exact b7 (g▸r)};{exact bb (g▸r)}};{
    have ax:h'≠u:=(by intro m;subst m;rw[aJ (a:=h) (b:=h'),eC c q o]at l;exact t (g.s.t l));have ad:s(h,h')≠s(u,i):=(by intro m;rw[bY]at m;rcases m with⟨ag,_⟩|⟨_,a7⟩;{exact ba.ne.s ag};{exact ax a7});have ac:s(h,h')≠s(u,j):=(by intro m;rw[bY]at m;rcases m with⟨ag,_⟩|⟨_,a7⟩;{exact ba.ne.s ag};{exact ax a7});rw[eC c ad ac,aJ (a:=a) (b:=u)]at l;change c s(h,h')=c' s(u,a) at l;rw[b0]at l;have a9:c s(u,b)∈F G c h:=aF.r ⟨h',bl,l⟩;rcases f with⟨rfl,rfl⟩|⟨rfl,rfl⟩;{exact bb a9};{exact b7 a9}}}
 rcases an with hm|hm;{exact aj i j (O ⟨rfl,rfl⟩) hm};{exact aj j i (I ⟨rfl,rfl⟩) hm}
lemma lS{d:Type}[cL d][bW d]{K:ℕ}{G:Z d}[aB G.A]{c:Y d->Fin K}(hc:aD G c){u i j x y:d}{α k:Fin K}(al:α≠k)(b5:x≠y)(o:G.A u i)(b9:G.A u j)(ar:i≠j)(h1:c s(u,j)∉F G c i)(h2:c s(u,i)∉F G c j)(a6:c s(u,i)=α\/c s(u,i)=k)(ba:i≠x)(b6:i≠y)(c9:j≠x)(ca:j≠y)(c6:α∉F G c x)(bz:k∈F G c x)(c7:α∉F G c y)(bx:k∈F G c y)(a9:(X G c α k).aC x y)(ab:(X G c α k).aC x u):¬ (X G (eV c u i j) α k).aC x y:=by
 set c':=eV c u i j;have a4:aD G c':=o8 hc o b9 ar h1 h2;have af:∀z,(X G c α k).degree z<=2:=fE hc α k;have bg:(X G c α k).degree x=1:=iH hc c6 bz;have bk:(X G c α k).degree y=1:=iH hc c7 bx;have a8:(X G c α k).degree i≠1:=by
   intro bp;have bh:(X G c α k).aC x i:=ab.t ⟨Walk.cons ⟨o,a6⟩ Walk.nil⟩
   exact b6 (j9 af bg bp bk ba.s b5 bh a9)
 have f:c s(u,j)≠α/\c s(u,j)≠k:=by
   have aa:c s(u,i)≠c s(u,j):=hc u i j o b9 ar;have av:c s(u,i)∈F G c i:=aF.r ⟨u,o.s,by rw[aJ]⟩
   constructor
   {
    intro bd;rcases a6 with ae|ad;{exact aa (ae.t bd.s)};{exact a8 (iH hc (bd▸h1) (ad▸av))}};{
    intro bf;rcases a6 with ae|ad;{exact a8 (lP hc (ae▸av) (bf▸h1))};{exact aa (ad.t bf.s)}}
 obtain⟨w⟩:=a9;let p:=w.toPath;have an:=pF af p.1 p.2 bg bk b5;have bb:∀z,(X G c α k).aC x z->z∈p.1.support:=by
   intro z ⟨q⟩;have bm:∀{a b:d}(r:(X G c α k).Walk a b),a∈p.1.support->b∈p.1.support:=by
     intro a b r;induction r with
     | nil=>exact id
     | cons h r' ih=>intro ha;exact ih (an _ ha _ h)
   exact bm q p.1.start_mem_support
 have a5:i∈p.1.support:=bb i (ab.t ⟨Walk.cons ⟨o,a6⟩ Walk.nil⟩);have ac:(X G c' α k).degree i=1:=by
   have c8:(X G c α k).degree i<=2:=af i;have bs:0<(X G c α k).degree i:=(by rw[<-kc];exact dF.r ⟨u,(dT ..).r ⟨o.s,by rwa[aJ]⟩⟩);have bv:(X G c α k).degree i=2:=aE;rw[gN hc]at bv;have bj:({α,k}:aA (Fin K))⊆F G c i:=by
     have au:F G c i∩{α,k}={α,k}:=cU mI (by rw[eD al];omega)
     rw[<-au];exact mK
   have a7:c s(u,i)∉F G c' i:=by
     intro hm;obtain⟨w,bn,g⟩:=aF.l hm;dsimp only[c']at g;by_cases ay:w=u;{subst ay;rw[aJ,iG c ar o.ne]at g;exact hc w i j o b9 ar g.s};{
      have aj:s(i,w)≠s(u,i):=(by rw[aJ (a:=u) (b:=i)];exact eN rfl o.ne.s (Ne.s ay));have ak:s(i,w)≠s(u,j):=(by intro au;rw[bY]at au;rcases au with⟨b3,_⟩|⟨aw,_⟩;{exact o.ne.s b3};{exact ar aw});rw[eC c aj ak]at g;exact hc i w u bn o.s ay (g.t (by rw[aJ]))}
   have l:∀γ,γ∈({α,k}:aA (Fin K))->γ≠c s(u,i)->γ∈F G c' i:=by
     intro γ ag cc;obtain⟨w,bn,g⟩:=aF.l (bj ag);have ay:w≠u:=λ h=>cc (by subst h;rw[aJ]at g;exact g.s);have aj:s(i,w)≠s(u,i):=(by rw[aJ (a:=u) (b:=i)];exact eN rfl o.ne.s (Ne.s ay));have ak:s(i,w)≠s(u,j):=(by intro au;rw[bY]at au;rcases au with⟨b3,_⟩|⟨aw,_⟩;{exact o.ne.s b3};{exact ar aw});exact aF.r ⟨w,bn,by dsimp only[c'];rw[eC c aj ak];exact g⟩
   rcases a6 with ae|ad
   {
    exact iH a4 (ae▸a7)
      (l k dM (ae▸al.s))};{
    exact lP a4
      (l α dM (ad▸al)) (ad▸a7)}
 have m:∀z,z≠i->z≠j->
     (X G c' α k).degree z=(X G c α k).degree z:=by
   intro z bt bw;rw[gN a4,gN hc];congr 1;ext γ;simp only[fG,aF,aV,aO];constructor
   {
    rintro⟨⟨w,bi,g⟩,ag⟩;dsimp only[c']at g;by_cases am:s(z,w)=s(u,i)
    {
     rw[bY]at am;rcases am with⟨rfl,rfl⟩|⟨b0,_⟩
     {
      rw[iG c ar o.ne]at g;rcases ag with rfl|rfl;{exact P g f.1};{exact P g f.2}}
     {exact P b0 bt}};{
     by_cases ao:s(z,w)=s(u,j)
     {
      rw[bY]at ao;rcases ao with⟨rfl,rfl⟩|⟨az,_⟩;{rw[iN]at g;exact⟨⟨i,o,g⟩,ag⟩};{exact P az bw}};{
      rw[eC c am ao]at g;exact⟨⟨w,bi,g⟩,ag⟩}}};{
    rintro⟨⟨w,bi,g⟩,ag⟩;by_cases am:s(z,w)=s(u,i)
    {
     rw[bY]at am;rcases am with⟨rfl,rfl⟩|⟨b0,_⟩;{exact⟨⟨j,b9,by dsimp only[c'];rw[iN];exact g⟩,ag⟩};{exact P b0 bt}};{
     by_cases ao:s(z,w)=s(u,j)
     {
      rw[bY]at ao;rcases ao with⟨rfl,rfl⟩|⟨az,_⟩
      {
       rcases ag with rfl|rfl;{exact P g f.1};{exact P g f.2}}
      {exact P az bw}}
     {exact⟨⟨w,bi,by dsimp only[c'];rw[eC c am ao];exact g⟩,ag⟩}}}
 have bc:(X G c' α k).degree x=1:=by rw[m x ba.s c9.s];exact bg
 have be:(X G c' α k).degree y=1:=by rw[m y b6.s ca.s];exact bk
 have b8:s(u,i)∉(p.1.takeUntil i a5).edges\/s(u,i)∉(p.1.dropUntil i a5).edges:=by by_contra aq;push Not at aq;have bq:=p.2.edges_nodup;have br:=oI p.1 a5;rw[<-br,Walk.edges_append,nF]at bq;exact bq.2.2 s(u,i) aq.1 s(u,i) aq.2 rfl
 have ah:∀{a b:d}(q:(X G c α k).Walk a b),s(u,i)∉q.edges->
     (X G c' α k).aC a b:=by
   intro a b q b4;refine⟨q.transfer (X G c' α k) ?_⟩;intro e he;have aj:e≠s(u,i):=λ h=>b4 (h▸he);have b7:=iI q he;induction e using jm with
   | _ s t=>
     simp only[lj]at b7 ⊢;have ak:s(s,t)≠s(u,j):=(by intro h;have ax:c s(s,t)=α\/c s(s,t)=k:=b7.2;rw[h]at ax;rcases ax with cb|cd;{exact f.1 cb};{exact f.2 cd});exact⟨b7.1,by dsimp only[c'];rw[eC c aj ak];exact b7.2⟩
 intro ai;rcases b8 with bo|bu
 {
  have bl:(X G c' α k).aC x i:=ah (p.1.takeUntil i a5) bo;exact b6 (j9 (fE a4 α k)
    bc ac be ba.s b5 bl ai)};{
  have bl:(X G c' α k).aC y i:=(ah (p.1.dropUntil i a5) bu).s;exact ba (j9 (fE a4 α k)
    be ac bc b6.s b5.s bl ai.s)}
end H1Proof
namespace H1Proof
open SimpleGraph
variable {V:Type} [cL V] [bW V]
lemma fO{u v x y:V}(h1:u≠x)(h2:u≠y):s(u,v)≠s(x,y):=by grind [Sym2.eq_iff]
lemma iP{K:ℕ}{G:Z V}[aB G.A]{c:Y V->Fin K}(b:G.maxDegree<=4){u a:V}(d:G.A u a):((F G c a).erase (c s(u,a))).card<=3:=by
 have f:c s(u,a)∈F G c a:=aF.r ⟨u,d.s,by rw[aJ]⟩
 have:=bF (jN G c a) (bF (G._l a) b);have:=m6 f;omega
lemma lR(S:aA B):(Finset.univ \ S).card+S.card=6:=by simpa using sr (jn S)
lemma l8{α:Type*}[bW α]{s:aA α}{e x y z:α}(b:(s.erase e).card<=3)(a:x≠y)(c:x≠z)(d:y≠z)(i:x∈s.erase e)(f:y∈s.erase e)(g:z∈s.erase e):s.erase e={x,y,z}:=
 (cU (by grind:({x,y,z}:aA α)⊆s.erase e)
  (by have:({x,y,z}:aA α).card=3:=(by grind);omega)).s
lemma rG{α:Type*}[bW α]{s t:aA α}{a:α}(d:s.card<=3)(f:a∈s)(b:a∉t)(c:t.card=3):∃x∈t,x∉s:=by by_contra h;push Not at h;have:=cR (by grind:insert a t⊆s);rw[gX b,c]at this;omega
lemma oo{K:ℕ}{G:Z V}[aB G.A]{c:Y V->Fin K}(l:aD G c){x a:V}{g:Fin K}(f:g∉F G c x)(i:g∉F G c a):aD G (bQ c s(x,a) g):=by
 have k:∀{u v w},G.A u v->G.A u w->v≠w->s(u,v)=s(x,a)->
   bQ c s(x,a) g s(u,v)≠bQ c s(x,a) g s(u,w):=by
  intro u v w aP b d j;rw[j,eF,cC _ _ (eN j aP.ne d)];intro h;rw[bY]at j;rcases j with⟨rfl,rfl⟩|⟨rfl,rfl⟩;{exact f (aF.r ⟨w,b,h.s⟩)};{exact i (aF.r ⟨w,b,h.s⟩)}
 intro u v w aP b d;by_cases e1:s(u,v)=s(x,a);· exact k aP b d e1
 by_cases e2:s(u,w)=s(x,a);· exact(k b aP d.s e2).s
 rw[cC _ _ e1,cC _ _ e2];exact l u v w aP b d
lemma oy{K:ℕ}{G:Z V}[aB G.A]{c:Y V->Fin K}(l:aD G c){x a:V}{j:Fin K}(f:G.A x a)(i:j≠c s(x,a)):c s(x,a)∉F G (bQ c s(x,a) j) a:=by intro k;obtain⟨w,g,b⟩:=aF.l k;by_cases d:w=x;{subst d;rw[aJ,eF]at b;exact i (b.t (by rw[aJ]))};{rw[cC _ _ (by rw[aJ (a:=x)];exact eN rfl f.ne.s (Ne.s d))]at b;exact l a w x g f.s d (b.t (by rw[aJ]))}
lemma pE{K:ℕ}{G:Z V}[aB G.A]{c:Y V->Fin K}{x a:V}{g l:Fin K}(f:G.A x a)(k:g≠c s(x,a))(j:g∈F G c a):g∈F G (bQ c s(x,a) l) a:=by
 obtain⟨w,i,b⟩:=aF.l j;have d:w≠x:=λ h=>k (b.s.t (by subst h;rw[aJ]));exact aF.r ⟨w,i,by
  rw[cC _ _ (by rw[aJ (a:=x)];exact eN rfl f.ne.s (Ne.s d))];exact b⟩
lemma mo{K:ℕ}{G:Z V}{c:Y V->Fin K}{e:Y V}{α a:Fin K}{u v:V}(d:(X (G.e {e}) c α a).aC u v):(X G c α a).aC u v:=
 let b:X (G.e {e}) c α a<=X G c α a:=λ _ _ h=>⟨(jO.l h.1).1,h.2⟩
 let ⟨w⟩:=d;⟨w.mapLe b⟩
lemma n8{K:ℕ}(G:Z V)(c:Y V->Fin K)(e:Y V)(f α d:Fin K)(h1:c e≠α)(h2:c e≠d)(h3:f≠α)(h4:f≠d):X G (bQ c e f) α d=X G c α d:=by ext a b;simp only[X];by_cases h:s(a,b)=e;{subst h;simp[eF,h1,h2,h3,h4]};{simp[cC _ _ h]}
lemma rE{K:ℕ}(G:Z V)(c:Y V->Fin K)(e:Y V)(g α i:Fin K)(h3:g≠α)(h4:g≠i):X G (bQ c e g) α i<=X G c α i:=by intro a b f;refine⟨f.1,?_⟩;have d:=f.2;by_cases h:s(a,b)=e;{rw[h,eF]at d;exact d.e (P · h3) (P · h4)};{rwa[cC _ _ h]at d}
lemma rW{K:ℕ}(G:Z V)(c:Y V->Fin K)(u i j:V)(k:i≠j)(l:u≠i)(α g:Fin K)(h1:c s(u,i)≠α)(h2:c s(u,i)≠g)(h3:c s(u,j)≠α)(h4:c s(u,j)≠g):X G (eV c u i j) α g=X G c α g:=by
 ext a b;simp only[X];by_cases d:s(a,b)=s(u,i);· rw[d,iG c k l];simp[h1,h2,h3,h4]
 by_cases f:s(a,b)=s(u,j);· rw[f,iN];simp[h1,h2,h3,h4]
 rw[eC c d f]
lemma dJ{K:ℕ}(G:Z V)[aB G.A](c:Y V->Fin K){u a z:V}(f:Fin K)(d:z≠u)(b:z≠a):F G (bQ c s(u,a) f) z=F G c z:=by ext k;simp only[aF,cC _ _ (fO d b)]
lemma mG{K:ℕ}(G:Z V)[aB G.A](c:Y V->Fin K){u i j:V}(b:G.A u i)(o:G.A u j)(g:i≠j):F G (eV c u i j) u=F G c u:=by
 have f:∀m:Y V->Fin K,F G (eV m u i j) u⊆F G m u:=by
  intro m k r;obtain⟨w,q,a⟩:=aF.l r;by_cases l:w=i;· subst l;rw[iG m g b.ne]at a;exact aF.r ⟨j,o,a⟩
  by_cases d:w=j;· subst d;rw[iN]at a;exact aF.r ⟨i,b,a⟩
  rw[eC m (eN rfl b.ne (Ne.s l)) (eN rfl o.ne (Ne.s d))]at a;exact aF.r ⟨w,q,a⟩
 have p:eV (eV c u i j) u i j=c:=by
  funext e;by_cases l:e=s(u,i)
  {rw[l,iG _ g b.ne,iN]};{
   by_cases d:e=s(u,j);{rw[d,iN,iG _ g b.ne]};{rw[eC _ l d,eC _ l d]}}
 have d:=f (eV c u i j);rw[p]at d;exact Finset.Subset.antisymm (f c) d
lemma ka{K:ℕ}(G:Z V)[aB G.A](c:Y V->Fin K){u i j z:V}(a:z≠u)(b:z≠i)(d:z≠j):F G (eV c u i j) z=F G c z:=by ext k;simp only[aF,eC c (fO a b) (fO a d)]
lemma rU{K:ℕ}(c:Y V->Fin K){u i j:V}(a:i≠j)(b:u≠i)(f:u≠j):eV c u i j=eV c u j i:=by
 funext e;by_cases d:e=s(u,i);· rw[d,iG c a b,iN]
 by_cases g:e=s(u,j);· rw[g,iN,iG c a.s f]
 rw[eC c d g,eC c g d]
lemma hQ{K:ℕ}{G:Z V}[aB G.A]{c:Y V->Fin K}(z:aD G c){x a b:V}{f d y:Fin K}(i:G.A x a)(t:G.A x b)(l:c s(x,a)=f)(j:c s(x,b)=d)(o:f≠d)(r:F G c x={f,d}):F G (bQ c s(x,a) y) x={y,d}:=by
 ext k;simp only[aF,aV,aO];constructor
 {
  rintro⟨w,p,g⟩;by_cases m:w=a;· subst m;rw[eF]at g;exact O g.s
  rw[cC _ _ (eN rfl i.ne (Ne.s m))]at g;have u:k∈({f,d}:aA (Fin K)):=r▸aF.r ⟨w,p,g⟩;simp only[aV,aO]at u;exact u.e (λ h=>P (gR z p i (g.t (h.t l.s))) m) I};{
  rintro(rfl|rfl);· exact⟨a,i,eF ..⟩
  have q:b≠a:=λ h=>o (l.s.t (h▸j));exact⟨b,t,by rw[cC _ _ (eN rfl i.ne (Ne.s q))];exact j⟩}
lemma nf{K:ℕ}{G:Z V}[aB G.A]{c:Y V->Fin K}(z:aD G c){x y a k:V}{α β:Fin K}(a4:x≠y)(a5:a≠y)(a8:k≠y)(l:α∉F G c x)(t:G.A x a)(j:c s(x,a)=β)(o:G.A a k)(i:c s(a,k)=α)(hr:(X G c α β).aC x y):β∈F G c k:=by
 obtain⟨w⟩:=hr;let p:=w.toPath;cases hp:p.1 with
 | nil=>exact P rfl a4
 | @cons _ q _ d q1=>
  have a6:q=a:=d.2.e (λ h=>P (aF.r ⟨q,d.1,h⟩) l) (λ h=>gR z d.1 t (h.t j.s))
  subst a6;cases hq1:q1 with
  | nil=>exact P rfl a5
  | @cons _ u _ g q2=>
   have b:=p.2.N;rw[hp,hq1,eI,eI]at b;have r:u≠x:=(by simp only[eZ,dW]at b;intro h;subst h;exact b.1 (I q2.start_mem_support));have a7:u=k:=g.2.e (λ h=>gR z g.1 o (h.t i.s)) (λ h=>P (h.t (by rw[aJ];exact j.s)) (z q u x g.1 t.s r))
   subst a7;cases hq2:q2 with
   | nil=>exact P rfl a8
   | @cons _ w3 _ f q3=>
    rw[hq2,eI]at b;have m:w3≠q:=(by simp only[eZ,dW]at b;intro h;subst h;exact b.2.1 (I q3.start_mem_support));exact f.2.e (λ h=>P (h.t (by rw[aJ];exact i.s)) (z u w3 q f.1 o.s m)) (λ h=>aF.r ⟨w3,f.1,h⟩)
lemma ks{K:ℕ}{d:Z V}[aB d.A]{c:Y V->Fin K}(t:bR d c){x a:V}{f b o:Fin K}(q:d.A x a)(j:c s(x,a)=f)(r:F d c x={f,b})(i:o∉F d c x)(m:o∉F d c a)(p:b∉F d c a\/¬ (X (d.e {s(x,a)}) c o b).aC x a):bR d (bQ c s(x,a) o):=by apply oA t q i m;intro w l g k u;rw[j]at l;rw[r,aV,aO]at g;obtain rfl:=g.resolve_left l;exact p.e (· k) (· u)
lemma ng{K:ℕ}{d:Z V}[aB d.A]{c:Y V->Fin K}(w:bR d c){x y a:V}{k b α:Fin K}(z:x≠y)(u:d.A x a)(r:c s(x,a)=k)(o:F d c x={k,b})(i:α∉F d c x)(j:α∉F d c a)(p:α∉F d c y)(f:b∈F d c y)(a4:a≠y)(g:(X d c α b).aC x y):bR d (bQ c s(x,a) α):=by
 apply oA w u i j;intro δ q l t m;rw[r]at q;rw[o,aV,aO]at l;obtain rfl:=l.resolve_left q;exact a4 (j9 (fE w.1 α δ) (iH w.1 i (by rw[o];simp)) (iH w.1 j t)
  (iH w.1 p f) u.ne z (mo m) g)
lemma kT{G:Z V}[aB G.A]{x y:V}{c:Y V->B}(p:bR (G.e {s(x,y)}) c){α a b:B}(j:F (G.e {s(x,y)}) c x={a,b})(l:α≠a)(m:α≠b)(g:α∉F (G.e {s(x,y)}) c y)(i:a∉F (G.e {s(x,y)}) c y\/¬ (X (G.e {s(x,y)}) c α a).aC x y):(∃r:Y V->B,bR G r)\/(X (G.e {s(x,y)}) c α b).aC x y:=by
 have f:α∉F (G.e {s(x,y)}) c x:=by rw[j];simp[l,m]
 by_cases o:bA G (bQ c s(x,y) α);{exact O ⟨_,kt p.1 f g,o⟩};{
  right;obtain⟨t,d,k,_,q⟩:=kB p f g o;rw[j,aV,aO]at d;rcases d with rfl|rfl;· exact P k (i.e id λ h=>P q h)
  {exact q}}
lemma l9{G:Z V}[aB G.A]{x y:V}{c:Y V->B}(o:bR (G.e {s(x,y)}) c){α b a:B}(g:F (G.e {s(x,y)}) c x={b,a})(j:α≠b)(i:α≠a)(k:α∉F (G.e {s(x,y)}) c y)(h1:b∉F (G.e {s(x,y)}) c y\/¬ (X (G.e {s(x,y)}) c α b).aC x y)(h2:a∉F (G.e {s(x,y)}) c y\/¬ (X (G.e {s(x,y)}) c α a).aC x y):∃l:Y V->B,bR G l:=
 ⟨_,nt o (by rw[g];simp[j,i]) k λ t m=>by
  obtain⟨d,f⟩:=fG.l m;rw[g,aV,aO]at d
  rcases d with rfl|rfl;exact h1.e (P f) id;exact h2.e (P f) id⟩
lemma mn{K:ℕ}{f:Z V}[aB f.A]{c:Y V->Fin K}(t:aD f c)(i:f.maxDegree<=4){u v w:V}{k:Fin K}{a:aA (Fin K)}(o:u≠w)(p:v≠w)(aP:f.A u v)(b:c s(u,v)=k)(r:a.card=3)(l:∀g∈a,g∉F f c u)(q:∀g∈a,(X f c g k).aC u w):(F f c v).erase k=a:=by
 have m:a⊆(F f c v).erase k:=λ g j=>by have d:g≠k:=λ h=>l g j (h▸aF.r ⟨v,aP,b⟩);exact bG.r ⟨d,gW t d o (l g j) aP b (q g j) p⟩
 have:((F f c v).erase k).card<=3:=b▸iP i aP;exact(cU m aE).s
lemma lY{K:ℕ}{b:Z V}[aB b.A]{c:Y V->Fin K}(y:bR b c){u i j:V}{T:aA (Fin K)}(f:b.A u i)(k:b.A u j)(o:i≠j)(r:(F b c i).erase (c s(u,i))=T)(t:(F b c j).erase (c s(u,j))=T)(z:c s(u,i)∉T)(a4:c s(u,j)∉T)(q:∀h,b.A u h->h≠i->h≠j->c s(u,h)∉T\/(c s(u,j)∉F b c h/\c s(u,i)∉F b c h)):bR b (eV c u i j):=by
 have x:c s(u,i)≠c s(u,j):=y.1 u i j f k o;apply rV y f k o (λ g=>a4 (r▸bG.r ⟨x.s,g⟩)) (λ g=>z (t▸bG.r ⟨x,g⟩))
 intro h m p w;rcases q h m p w with a|d
 {
  left;exact⟨λ g=>a (r▸bG.r ⟨λ l=>p (gR y.1 m f l),g⟩),
   λ g=>a (t▸bG.r ⟨λ l=>w (gR y.1 m k l),g⟩)⟩}
 {exact I d}
lemma qs{G:Z V}[aB G.A]{x y:V}(k:G.A x y)(f:(G.e {s(x,y)}).degree x<=2)(g:(G.e {s(x,y)}).degree y<=3){c:Y V->B}(m:bR (G.e {s(x,y)}) c)(b:F (G.e {s(x,y)}) c x∩F (G.e {s(x,y)}) c y=∅):∃l:Y V->B,bR G l:=by
 set d:=G.e {s(x,y)};set U:=F d c x;set W:=F d c y;have:U.card<=2:=bF (jN d c x) f;have:W.card<=3:=bF (jN d c y) g;have:=jP U W;have:=lR (U∪W);obtain⟨p,i⟩:=dF.l (by omega:0<(Finset.univ \ (U∪W)).card);have a:=(bZ.l i).2;exact⟨_,nt m (λ h=>a (iJ _ h))
  (λ h=>a (gA _ h)) λ o j=>P (b▸j) (kW _)⟩
lemma s8{G:Z V}[aB G.A]{x y:V}(a7:G.A x y)(bl:G.maxDegree<=4)(br:(G.e {s(x,y)}).degree x<=1){c:Y V->B}(hc:bR (G.e {s(x,y)}) c):∃c':Y V->B,bR G c':=by
 set q:=G.e {s(x,y)};have aj:q.maxDegree<=4:=bF lg bl;have bg:q.degree y<=3:=by have:q.degree y+1=G.degree y:=mA a7;have:=G._l y;omega
 set U:=F q c x;set W:=F q c y;set d:aA B:=Finset.univ \ (U∪W);by_cases ar:U∩W=∅;· exact qs a7 aE bg hc ar
 by_cases b5:∃j∈d,bA G (bQ c s(x,y) j);{obtain⟨j,f,bb⟩:=b5;have ab:=(bZ.l f).2;exact⟨_,kt hc.1 (λ h=>ab (iJ _ h)) (λ h=>ab (gA _ h)),bb⟩};push Not at b5;obtain⟨β,bn⟩:=qx.r ar;obtain⟨ax,b3⟩:=fG.l bn;have a9:U={β}:=(cU (Finset.singleton_subset_iff.r ax) (by have:U.card<=1:=bF (jN q c x) br;simp;omega)).s;have b7:U∪W=W:=Finset.union_eq_right.r (by rw[a9];simpa);obtain⟨a,al,af⟩:=aF.l ax;obtain⟨a',u,ai⟩:=aF.l b3;have b8:a≠y:=λ h=>(cE.l al).2 (by subst h;rfl);have au:a'≠x:=λ h=>(cE.l u).2 (by subst h;exact aJ);have z:∀j∈d,(X q c j β).aC x y:=λ j f=>by have ab:=(bZ.l f).2;obtain⟨bi,an,_,_,hr⟩:=kB hc (λ h=>ab (iJ _ h)) (λ h=>ab (gA _ h)) (b5 j f);change bi∈U at an;rw[a9,aO]at an;rwa[an]at hr
 have a8:d⊆(F q c a).erase β:=λ j f=>by have ba:j∉U:=λ h=>(bZ.l f).2 (iJ _ h);have aw:j≠β:=λ h=>ba (h▸ax);exact bG.r ⟨aw,gW hc.1 aw a7.ne ba al af (z j f) b8⟩
 have bq:W.card<=3:=bF (jN q c y) bg;have bt:d.card+W.card=6:=by have h1:d.card+(U∪W).card=6:=lR (U∪W);rwa[b7]at h1
 have bj:d.card=3:=by have:=cR a8;have:((F q c a).erase β).card<=3:=af▸iP aj al;omega
 have b9:(F q c a).erase β=d:=(cU a8 (by have:((F q c a).erase β).card<=3:=af▸iP aj al;omega)).s;have b4:(F q c a').erase β=d:=mn hc.1 aj a7.ne.s au u ai bj (λ j ao h=>(bZ.l ao).2 (gA _ h)) (λ j ao=>(z j ao).s)
 obtain⟨γ,az⟩:=dF.l (by have:=m6 b3;omega:0<(W.erase β).card);obtain⟨ac,ae⟩:=bG.l az;have r:γ∉d:=λ h=>(bZ.l h).2 (gA _ ae);have bk:γ∉U:=by rw[a9,aO];exact ac
 have bd:γ∉F q c a:=λ h=>r (b9▸bG.r ⟨ac,h⟩);set g:=bQ c s(x,a) γ;have aa:bR q g:=by apply oA hc al bk bd;intro δ bf ay _;rw[af]at bf;change δ∈U at ay;rw[a9,aO]at ay;exact P ay bf
 have t:F q g x={γ}:=by ext k;simp only[aF,aO];constructor;{rintro⟨w,bm,bp⟩;have h1:c s(x,w)∈U:=aF.r ⟨w,bm,rfl⟩;rw[a9,aO]at h1;obtain rfl:=gR hc.1 bm al (h1.t af.s);rw[<-bp];exact eF ..};{rintro rfl;exact⟨a,al,eF ..⟩}
 have m:F q g y=W:=dJ q c γ a7.ne.s b8.s;by_cases a5:∃j∈d,bA G (bQ g s(x,y) j);{obtain⟨j,f,bb⟩:=a5;have p:j∉W:=λ h=>(bZ.l f).2 (gA _ h);exact⟨_,kt aa.1 (by rw[t];simp;exact λ h=>p (h▸ae)) (m▸p),bb⟩};push Not at a5;obtain⟨b',a6,b0⟩:=aF.l ae;have b6:b'≠x:=λ h=>(cE.l a6).2 (by subst h;exact aJ);have ah:a'≠b':=λ h=>ac (ai.s.t (h▸b0)).s;have i:g s(y,b')=γ:=by dsimp[g];rw[cC _ _ (fO a7.ne.s b8.s)];exact b0
 have l:g s(y,a')=β:=by dsimp[g];rw[cC _ _ (fO a7.ne.s b8.s)];exact ai
 have o:∀j∈d,(X q g j γ).aC x y:=λ j f=>by have p:j∉W:=λ h=>(bZ.l f).2 (gA _ h);obtain⟨bi,ad,_,_,hr⟩:=kB aa (by rw[t];simp;exact λ h=>p (h▸ae)) (m▸p) (a5 j f);rw[t,aO]at ad;rwa[ad]at hr
 have ak:(F q g b').erase γ=d:=mn aa.1 aj a7.ne.s b6 a6 i bj (λ j ao h=>(bZ.l ao).2 (gA _ (m▸h))) (λ j ao=>(o j ao).s)
 have bh:a'≠a:=λ h=>hc.1 a x y al.s (h▸u.s) a7.ne (by rw[aJ,aJ (a:=a),af,<-h,ai]);have a4:(F q g a').erase β=d:=by rw[dJ q c γ au bh];exact b4
 have ag:β∉d:=λ h=>(bZ.l h).2 (gA _ b3);set am:=eV g y a' b';have bc:bR q am:=
  lY aa u a6 ah (l.s▸a4) (i.s▸ak) (l.s▸ag) (i.s▸r)
   λ h hyh _ _=>O λ hm=>(bZ.l hm).2 (gA _ (m▸aF.r ⟨h,hyh,rfl⟩))
 obtain⟨j,f⟩:=dF.l (by omega:0<d.card);have p:j∉W:=λ h=>(bZ.l f).2 (gA _ h);have aq:j≠γ:=λ h=>p (h▸ae);have bs:¬ (X q am j γ).aC x y:=by
  rw[show am=eV g y b' a' from rU g ah u.ne a6.ne];exact lS aa.1 aq a7.ne a6 u ah.s (l.s▸λ h=>ag (ak▸bG.r ⟨ac.s,h⟩)) (i.s▸λ h=>r (a4▸bG.r ⟨ac,h⟩)) (I i) b6 a6.ne.s au u.ne.s (by rw[t,aO];exact aq) (by rw[t];simp) (m▸p) (m▸ae) (o j f) (o j f)
 have av:F q am x={γ}:=by rw[ka q g a7.ne au.s b6.s];exact t
 have be:F q am y=W:=by rw[mG q g u a6 ah];exact m
 exact⟨_,nt bc (by rw[av,aO];exact aq) (be▸p) λ ξ bo=>by
  have:=(fG.l bo).1;rw[av,aO]at this;subst this;exact bs⟩
lemma rM{H:Z V}[aB H.A]{s t v:V}(q:H.Walk s t)(p:q.IsPath)(g:v∈q.support)(b:v≠s)(a:v≠t):2<=H.degree v:=by
 induction q with
 | nil=>simp at g;exact P g b
 | @cons s u t k r w=>
  have f:=p.N;simp only[eI,eZ]at f;simp only[eI,dW]at g;rcases g with rfl|j;· exact P rfl b
  by_cases c:v=u
  {
   subst c;cases r with
   | nil=>exact P rfl a
   | @cons _ d _ i m=>
    have l:d≠s:=λ h=>f.1 (h▸gS _ m.start_mem_support);rw[<-kc];have:=cR (λ z o=>by
     simp only[aV,aO,dT]at o ⊢;exact o.e (·▸k.s) (·▸i):({s,d}:aA V)⊆H.neighborFinset v)
    rwa[eD l.s]at this}
  {exact w (oE p) j c a}
lemma pT{G:Z V}[aB G.A]{x y a b:V}(bf:G.A x y)(cv:G.maxDegree<=4){c:Y V->B}(hc:bR (G.e {s(x,y)}) c){f i g l a4:B}(a5:(G.e {s(x,y)}).A x a)(be:(G.e {s(x,y)}).A x b)(a8:c s(x,a)=f)(am:c s(x,b)=i)(ad:f≠i)(bn:f≠g)(eM:i≠g)(bv:F (G.e {s(x,y)}) c x={f,i})(cg:F (G.e {s(x,y)}) c y={f,i,g})(c7:(F (G.e {s(x,y)}) c a).erase f=Finset.univ \ {f,i,g})(cu:(F (G.e {s(x,y)}) c b).erase i=Finset.univ \ {f,i,g})(b4:l∈Finset.univ \ ({f,i,g}:aA B))(b6:a4∈Finset.univ \ ({f,i,g}:aA B))(bk:l≠a4)(bx:(X (G.e {s(x,y)}) c l f).aC x y)(bz:(X (G.e {s(x,y)}) c a4 f).aC x y):∃c':Y V->B,bR G c':=by
 set G':=G.e {s(x,y)};have cn:G'.maxDegree<=4:=bF lg cv;set d:aA B:=Finset.univ \ {f,i,g};have bl:a≠b:=λ h=>ad (a8.s.t (h▸am));have az:a≠y:=λ h=>(cE.l a5).2 (by subst h;rfl);have cq:b≠y:=λ h=>(cE.l be).2 (by subst h;rfl);have j:=(bZ.l b4).2;have u:=(bZ.l b6).2;have af:l≠f:=(by grind);have bb:l≠i:=(by grind);have aa:l≠g:=by grind
 have bc:a4≠f:=(by grind);have b3:a4≠i:=(by grind);have ba:a4≠g:=by grind
 have av:i∉F G' c a:=λ h=>(by simp[d]:i∉d) (c7▸bG.r ⟨ad.s,h⟩);have ab:f∉F G' c b:=λ h=>(by simp[d]:f∉d) (cu▸bG.r ⟨ad,h⟩);set z:=eV c x a b;have al:bR G' z:=
  lY hc a5 be bl (a8.s▸c7) (am.s▸cu) (by rw[a8];simp[d]) (by rw[am];simp[d])
    λ h cl d1 d4=>by
      exfalso;have hm:c s(x,h)∈({f,i}:aA B):=bv▸aF.r ⟨h,cl,rfl⟩;simp only[aV,aO]at hm;exact hm.e (λ h1=>d1 (gR hc.1 cl a5 (h1.t a8.s))) (λ h2=>d4 (gR hc.1 cl be (h2.t am.s)))
 have an:F G' z x={f,i}:=(mG G' c a5 be bl).t bv;have c6:F G' z y={f,i,g}:=(ka G' c bf.ne.s az.s cq.s).t cg;have bw:∀α∈({l,a4}:aA B),(X G' c α f).aC x y->¬ (X G' z α f).aC x y:=λ α d9 hr=>
  lS hc.1 (by grind) bf.ne a5 be bl (am.s▸av) (a8.s▸ab) (I a8) a5.ne.s az be.ne.s cq (by rw[bv];grind) (by rw[bv];simp) (by rw[cg];grind) (by rw[cg];simp) hr (.refl x)
 have au:=bw l dM bx;have ao:=bw a4 dM bz;rcases kT al an af bb (c6▸j) (I au) with h|bt;· exact h
 rcases kT al an bc b3 (c6▸u) (I ao) with h|bs;· exact h
 have o:z s(x,a)=i:=by dsimp[z];rw[iG c bl a5.ne,am]
 have ca:z s(x,b)=f:=by dsimp[z];rw[iN,a8]
 have q:∀k,k≠x->s(a,k)≠s(x,a):=λ k bi=>by rw[aJ (a:=x)];exact eN rfl a5.ne.s (Ne.s bi)
 have aw:(F G' z a).erase i=d:=by
  ext k;simp only[bG,aF];have hp:=Finset.ext_iff.l c7 k;simp only[bG,aF]at hp;rw[<-hp];constructor;{rintro⟨d3,w,bd,a7⟩;have bg:w≠x:=λ h=>d3 (by subst h;rw[aJ]at a7;exact a7.s.t o);dsimp[z]at a7;rw[eC c (q w bg) (fO a5.ne.s bl)]at a7;exact⟨λ h=>bg (gR hc.1 bd a5.s (a7.t (h.t (by rw[aJ];exact a8.s)))),w,bd,a7⟩};{
   rintro⟨cw,w,bd,a7⟩;have bg:w≠x:=λ h=>cw (by subst h;rw[aJ]at a7;exact a7.s.t a8);exact⟨λ h=>(by simp[d]:i∉d) (h▸(c7▸bG.r ⟨cw,aF.r ⟨w,bd,a7⟩⟩)),
     w,bd,by dsimp[z];rw[eC c (q w bg) (fO a5.ne.s bl)];exact a7⟩}
 have aj:g∉F G' z a:=λ h=>(by simp[d]:g∉d) (aw▸bG.r ⟨eM.symm,h⟩);have a9:f∉F G' z a:=λ h=>(by simp[d]:f∉d) (aw▸bG.r ⟨ad,h⟩);set a6:=bQ z s(x,a) g;have b8:bR G' a6:=ks al a5 o (by rw[an,eP]) (by rw[an];grind) aj (O a9);have ah:F G' a6 x={g,f}:=hQ al.1 a5 be o ca ad.s (by rw[an,eP]);have b5:F G' a6 y={f,i,g}:=(dJ G' z g bf.ne.s az.s).t c6;have ac:¬ (X G' a6 l f).aC x y:=by rwa[n8 G' z s(x,a) g l f (o▸bb.s) (o▸ad.s) aa.s bn.s]
 have ay:¬ (X G' a6 a4 f).aC x y:=by rwa[n8 G' z s(x,a) g a4 f (o▸b3.s) (o▸ad.s) ba.s bn.s]
 rcases kT b8 (by rw[ah,eP]) af aa (b5▸j) (I ac) with h|ag;· exact h
 rcases kT b8 (by rw[ah,eP]) bc ba (b5▸u) (I ay) with h|bj;· exact h
 have bu:∀{α:B},α∈d->(X G' c α f).aC x y->(X G' z α i).aC x y->
    (X G' a6 α g).aC x y->∃k,G'.A a k/\c s(a,k)=α/\a6 s(a,k)=α/\k≠x/\k≠y/\(F G' a6 k).erase α={f,i,g}:=by
  intro α ci d2 d5 cz;have ck:=(bZ.l ci).2;obtain⟨k,b0,ak⟩:=aF.l (bG.l (c7.s▸ci)).2;have bi:k≠x:=λ h=>by subst h;rw[aJ]at ak;exact ck (by simp[<-ak,a8])
  have ce:k≠y:=λ h=>ck (cg▸aF.r ⟨a,h▸b0.s,by rw[<-h,aJ];exact ak⟩);have cb:z s(a,k)=α:=by dsimp[z];rw[eC c (q k bi) (fO a5.ne.s bl)];exact ak
  have bh:a6 s(a,k)=α:=by dsimp[a6];rw[cC _ _ (q k bi)];exact cb
  have cj:=nf hc.1 bf.ne az ce (by rw[bv];grind) a5 a8 b0 ak d2;have d8:k≠b:=λ h=>ab (h▸cj);have cp:F G' a6 k=F G' z k:=dJ G' z g bi b0.ne.s;refine⟨k,b0,ak,bh,bi,ce,l8 (bh▸iP cn b0) ad bn eM (bG.r ⟨by grind,by rw[cp,ka G' c bi b0.ne.s d8];exact cj⟩) (bG.r ⟨by grind,by rw[cp];exact nf al.1 bf.ne az ce (by rw[an];grind) a5 o b0 cb d5⟩)
    (bG.r ⟨by grind,nf b8.1 bf.ne az ce (by rw[ah];grind) a5 (eF ..) b0 bh cz⟩)⟩
 obtain⟨cc,aq,_,m,bp,br,ai⟩:=bu b4 bx bt ag;obtain⟨c8,ar,_,r,bq,bm,ae⟩:=bu b6 bz bs bj;have c9:cc≠c8:=λ h=>bk (m.s.t (h▸r));set ax:=eV a6 a cc c8;have ch:bR G' ax:=
  lY b8 aq ar c9 (m.s▸ai) (r.s▸ae)
    (m.s▸j) (r.s▸u) λ h hah _ _=>by
      by_cases cm:h=x;{subst cm;right;rw[r,m,ah];grind};{
       left;have h1:a6 s(a,h)=z s(a,h):=(by dsimp[a6];exact cC _ _ (q h cm));have hm:a6 s(a,h)∈d:=(by rw[h1,<-aw];exact bG.r ⟨λ d7=>cm (gR al.1 hah a5.s (d7.t (by rw[aJ];exact o.s))),aF.r ⟨h,hah,rfl⟩⟩);exact(bZ.l hm).2}
 have cr:F G' ax x={g,f}:=(ka G' a6 a5.ne bp.s bq.s).t ah;have ct:F G' ax y={f,i,g}:=(ka G' a6 az.s br.s bm.s).t b5;have b7:¬ (X G' ax l g).aC x y:=
  lS b8.1 aa bf.ne aq ar c9 (r.s▸λ h=>u (ai▸bG.r ⟨bk.s,h⟩)) (m.s▸λ h=>j (ae▸bG.r ⟨bk,h⟩)) (O m) bp br bq bm (by rw[ah];grind) (by rw[ah];simp) (by rw[b5];exact j) (by rw[b5];simp) ag ⟨Walk.cons ⟨a5,I (eF ..)⟩ Walk.nil⟩
 have b9:¬ (X G' ax l f).aC x y:=λ d6=>by
  have cd:f∉F G' ax a:=by
    rw[mG G' a6 aq ar c9];intro hm;obtain⟨w,bd,a7⟩:=aF.l hm;by_cases bg:w=x;· subst bg;dsimp[a6]at a7;rw[aJ,eF]at a7;exact bn a7.s
    dsimp[a6]at a7;rw[cC _ _ (q w bg)]at a7;exact a9 (aF.r ⟨w,bd,a7⟩)
  obtain⟨w⟩:=d6;let p:=w.toPath;have bo:a∉p.1.support:=λ cf=>by
    have h1:(X G' ax l f).degree a<=1:=(by rw[gN ch.1];exact bF (cR (by intro t ht;grind:F G' ax a∩{l,f}⊆{l})) dM);have:=rM p.1 p.2 cf a5.ne.s az;omega
  exact ac ⟨p.1.transfer _ λ e he=>by
    have cx:e≠s(a,cc):=λ h=>bo (iS p.1 (h▸he));have cy:e≠s(a,c8):=λ h=>bo (iS p.1 (h▸he));have co:=iI p.1 he;induction e using jm with|_ s t=>
      simp only[lj]at co ⊢;exact⟨co.1,by have h:=co.2;dsimp[ax]at h;rwa[eC a6 cx cy]at h⟩⟩
 exact l9 ch cr aa af (ct▸j) (I b7) (I b9)
lemma qh{G:Z V}[aB G.A]{x y a b:V}(ac:G.A x y){c:Y V->B}(hc:bR (G.e {s(x,y)}) c){p j f:B}(aa:(G.e {s(x,y)}).A x a)(am:(G.e {s(x,y)}).A x b)(a6:c s(x,a)=p)(aj:c s(x,b)=j)(ag:p≠j)(a9:F (G.e {s(x,y)}) c x={p,j})(g:({p,j}:aA B)⊆F (G.e {s(x,y)}) c y)(ah:∀α∈Finset.univ \ F (G.e {s(x,y)}) c y,¬ bA G (bQ c s(x,y) α))(m:f∈Finset.univ \ F (G.e {s(x,y)}) c y)(k:f∉F (G.e {s(x,y)}) c a):(∃c':Y V->B,bR G c')\/(bR (G.e {s(x,y)}) (bQ c s(x,a) f)/\F (G.e {s(x,y)}) (bQ c s(x,a) f) x={f,j}/\F (G.e {s(x,y)}) (bQ c s(x,a) f) y=F (G.e {s(x,y)}) c y/\∀α∈Finset.univ \ F (G.e {s(x,y)}) c y,(X (G.e {s(x,y)}) c α j).aC x y):=by
 set G':=G.e {s(x,y)};set W:=F G' c y;set d:aA B:=Finset.univ \ W;have ad:a≠y:=λ h=>(cE.l aa).2 (by subst h;rfl);have i:=(bZ.l m).2;have l:f∉F G' c x:=by rw[a9];exact λ h=>i (g h)
 have a8:f≠p:=λ h=>i (g (by simp[h]));have a4:f≠j:=λ h=>i (g (by simp[h]));have a7:(X G' c f j).aC x y:=by obtain⟨β,o,_,_,hr⟩:=kB hc l i (ah f m);rw[a9,aV,aO]at o;rcases o with rfl|rfl;exact P (gW hc.1 a8 ac.ne l aa a6 hr ad) k;exact hr
 set ae:=bQ c s(x,a) f;have a5:=ng hc ac.ne aa a6 a9 l k i (g dM) ad a7;have z:F G' ae x={f,j}:=hQ hc.1 aa am a6 aj ag a9;have u:F G' ae y=W:=dJ G' c f ac.ne.s ad.s;by_cases r:∃α∈d.erase f,bA G (bQ ae s(x,y) α);{obtain⟨α,af,ak⟩:=r;obtain⟨ai,t⟩:=bG.l af;have q:=(bZ.l t).2;exact O ⟨_,kt a5.1 (by rw[z];simp[ai,show α≠j from λ h=>q (g (by simp[h]))]) (u▸q),ak⟩};push Not at r;refine I ⟨a5,z,u,λ α t=>?_⟩;by_cases h0:α=f;· exact h0▸a7
 have q:=(bZ.l t).2;obtain⟨β,o,ab,_,al⟩:=kB a5 (by rw[z];simp[h0,show α≠j from λ h=>q (g (by simp[h]))]) (u▸q) (r α (bG.r ⟨h0,t⟩));rw[z,aV,aO]at o;rcases o with rfl|rfl;{rw[u]at ab;exact P ab i};{obtain⟨w⟩:=al;exact⟨w.mapLe (rE G' c s(x,a) f α β (Ne.s h0) a4)⟩}
lemma qr{G:Z V}[aB G.A]{x y a b:V}(ab:G.A x y)(cc:G.maxDegree<=4){c:Y V->B}(hc:bR (G.e {s(x,y)}) c){g j i k:B}(aa:(G.e {s(x,y)}).A x a)(aq:(G.e {s(x,y)}).A x b)(ac:c s(x,a)=g)(af:c s(x,b)=j)(au:g≠j)(bq:g≠i)(eM:j≠i)(b4:F (G.e {s(x,y)}) c x={g,j})(bb:F (G.e {s(x,y)}) c y={g,j,i})(cd:∀α∈Finset.univ \ ({g,j,i}:aA B),¬ bA G (bQ c s(x,y) α))(z:k∈Finset.univ \ ({g,j,i}:aA B))(a7:k∉F (G.e {s(x,y)}) c a):∃c':Y V->B,bR G c':=by
 set r:=G.e {s(x,y)};have bc:r.maxDegree<=4:=bF lg cc;set f:aA B:=Finset.univ \ {g,j,i};have c7:f.card=3:=by have:f.card+({g,j,i}:aA B).card=6:=lR {g,j,i};have:({g,j,i}:aA B).card=3:=(by grind);omega
 have bk:a≠b:=λ h=>au (ac.s.t (h▸af));have bt:a≠y:=λ h=>(cE.l aa).2 (by subst h;rfl);have bn:b≠y:=λ h=>(cE.l aq).2 (by subst h;rfl);have o:=(bZ.l z).2;have al:k≠g:=(by grind);have b9:k≠j:=(by grind);have an:k≠i:=by grind
 set b3:=bQ c s(x,a) k;rcases qh ab hc aa aq ac af au b4 (by rw[bb];grind) (bb.s▸cd) (bb.s▸z) a7 with h|⟨hc_1,hUx1,hWy1,hr_all_c₂⟩;{exact h};rw[bb]at hWy1 hr_all_c₂;obtain⟨b',ah,ba⟩:=aF.l (show j∈F r c y by rw[bb];simp);have bg:b'≠x:=λ h=>(cE.l ah).2 (by subst h;exact aJ);have ca:b≠b':=λ h=>hc.1 b x y aq.s (h▸ah.s) ab.ne (by rw[aJ,aJ (a:=b),af,h,ba]);have bf:(F r c b).erase j=f:=mn hc.1 bc ab.ne bn aq af c7 (λ α ay=>by have:=(bZ.l ay).2;rw[b4];grind) hr_all_c₂
 have bm:(F r c b').erase j=f:=mn hc.1 bc ab.ne.s bg ah ba c7 (λ α ay=>by rw[bb];exact(bZ.l ay).2) (λ α ay=>(hr_all_c₂ α ay).s)
 have ae:g∉F r c b:=λ h=>(by simp[f]:g∉f) (bf▸bG.r ⟨au,h⟩);have ax:i∉F r c b:=λ h=>(by simp[f]:i∉f) (bf▸bG.r ⟨eM.symm,h⟩);by_cases ai:∃α∈f,(X r c α g).aC x y
 {
  obtain⟨α,a6,a9⟩:=ai;have ao:=(bZ.l a6).2;have bd:α≠g:=(by grind);have ch:α≠j:=by grind
  have cb:α≠k:=λ h=>a7 (h▸gW hc.1 bd ab.ne (by rw[b4];grind) aa ac a9 bt);have ar:g∉F r b3 b:=by rw[dJ r c k aq.ne.s bk.s];exact ae
  have a8:g∉F r b3 a:=ac▸oy hc.1 aa (ac.s▸al);have b6:b3 s(x,b)=j:=by dsimp[b3];rw[cC _ _ (eN rfl aa.ne bk)];exact af
  set bh:=bQ b3 s(x,b) g;have b8:bR r bh:=ks hc_1 aq b6 (by rw[hUx1,eP]) (by rw[hUx1];grind) ar (I λ bu=>a8 (gW hc_1.1 al.s aq.ne (by rw[hUx1];grind) aa (eF ..) (mo bu) bk))
  have bj:F r bh x={g,k}:=hQ hc_1.1 aq aa b6 (eF ..) b9.s (by rw[hUx1,eP]);have be:F r bh y={g,j,i}:=(dJ r b3 g ab.ne.s bn.s).t hWy1;have bs:¬ (X r bh α g).aC x y:=λ cg=>by
   have c8:=gW hc.1 bd ab.ne (by rw[b4];grind) aa ac a9 bt;obtain⟨w⟩:=a9;let p:=w.toPath;cases hp:p.1 with
   | nil=>exact P rfl ab.ne
   | @cons _ w1 _ bl q=>
    have ce:w1=a:=bl.2.e (λ h=>P (aF.r ⟨w1,bl.1,h⟩) (by rw[b4];grind)) (λ h=>gR hc.1 bl.1 aa (h.t ac.s))
    subst ce;have bw:=p.2.N;rw[hp,eI,eZ]at bw;have bv:∀e∈q.edges,e∈(X r bh α g).edgeSet:=λ e he=>by
     have bo:e≠s(x,w1):=λ h=>bw.1 (iS q (h▸he));have bp:e≠s(x,b):=λ h=>bw.1 (iS q (h▸he));have c6:=iI q he;induction e using jm with|_ s t=>
      simp only[lj]at c6 ⊢;exact⟨c6.1,by dsimp[bh,b3];rw[cC _ _ bp,cC _ _ bo];exact c6.2⟩
    exact aa.ne (j9 (fE b8.1 α g) (iH b8.1 (be▸ao) (by rw[be];simp)) (iH b8.1 (by rw[bj];grind) (by rw[bj];simp))
     (lP b8.1 (by rw[dJ r b3 g aa.ne.s bk];exact pE aa (ac.s▸bd) c8)
      (by rw[dJ r b3 g aa.ne.s bk];exact a8))
     ab.ne.s bt.s cg.s ⟨(q.transfer _ bv).reverse⟩)
  exact l9 b8 bj bd cb (be▸ao) (I bs) (O (be▸o))};{
  push Not at ai;set l:=bQ c s(x,b) i;have aj:bR r l:=ks hc aq af (by rw[b4,eP]) (by rw[b4];grind) ax (O ae);have ag:F r l x={i,g}:=hQ hc.1 aq aa af ac au.s (by rw[b4,eP]);have a4:F r l y={g,j,i}:=(dJ r c i ab.ne.s bn.s).t bb;have ad:∀α∈f,¬ (X r l α g).aC x y:=λ α a6=>by have ao:=(bZ.l a6).2;rw[n8 r c s(x,b) i α g (af▸by grind) (af▸au.s) (by grind) bq.s];exact ai α a6
  by_cases av:∃α∈f,bA G (bQ l s(x,y) α);{obtain⟨α,a6,cf⟩:=av;have ao:=(bZ.l a6).2;exact⟨_,kt aj.1 (by rw[ag];grind) (a4▸ao),cf⟩};push Not at av;have m:∀α∈f,(X r l α i).aC x y:=λ α a6=>by have ao:=(bZ.l a6).2;obtain⟨β,br,_,_,hr⟩:=kB aj (by rw[ag];grind) (a4▸ao) (av α a6);rw[ag,aV,aO]at br;rcases br with rfl|rfl;exact hr;exact P hr (ad α a6)
  obtain⟨d',am,u⟩:=aF.l (show i∈F r l y by rw[a4];simp);have bi:d'≠x:=λ h=>(cE.l am).2 (by subst h;exact aJ);have a5:l s(y,b')=j:=by dsimp[l];rw[cC _ _ (fO ab.ne.s bn.s)];exact ba
  have b0:b'≠d':=λ h=>eM (a5.s.t (h▸u));have b7:(F r l d').erase i=f:=mn aj.1 bc ab.ne.s bi am u c7 (λ α ay=>by rw[a4];exact(bZ.l ay).2) (λ α ay=>(m α ay).s)
  have ak:(F r l b').erase j=f:=by rw[dJ r c i bg ca.s];exact bm
  set b5:=eV l y d' b';have c9:bR r b5:=
   lY (T:=f) aj am ah b0.s (u.s▸b7) (a5.s▸ak) (by rw[u];simp[f]) (by rw[a5];simp[f])
    λ h hyh _ _=>O λ hm=>(bZ.l hm).2 (a4▸aF.r ⟨h,hyh,rfl⟩)
  have bz:F r b5 x={i,g}:=(ka r l ab.ne bi.s bg.s).t ag;have bx:F r b5 y={g,j,i}:=(mG r l am ah b0.s).t a4;have az:¬ (X r b5 k i).aC x y:=
   lS aj.1 an ab.ne am ah b0.s (a5.s▸(λ h=>(by simp[f]:j∉f) (b7▸bG.r ⟨eM,h⟩):j∉F r l d')) (u.s▸(λ h=>(by simp[f]:i∉f) (ak▸bG.r ⟨eM.symm,h⟩):i∉F r l b')) (I u) bi am.ne.s bg ah.ne.s (by rw[ag];grind) (by rw[ag];simp) (a4▸o) (by rw[a4];simp) (m k z) (m k z)
  have aw:¬ (X r b5 k g).aC x y:=by rw[rW r l y d' b' b0.s am.ne k g (u▸an.s) (u▸bq.s) (a5▸b9.s) (a5▸au.s)];exact ad k z
  exact l9 c9 bz an al (bx▸o) (I az) (I aw)}
lemma ok{G:Z V}[aB G.A]{x y:V}(ad:G.A x y)(ab:G.maxDegree<=4)(b8:(G.e {s(x,y)}).degree x=2){c:Y V->B}(hc:bR (G.e {s(x,y)}) c)(b7:(F (G.e {s(x,y)}) c x∩F (G.e {s(x,y)}) c y).card=2):∃c':Y V->B,bR G c':=by
 set G':=G.e {s(x,y)};have a7:G'.maxDegree<=4:=bF lg ab;have ba:G'.degree y<=3:=by have:G'.degree y+1=G.degree y:=mA ad;have:=G._l y;omega
 set U:=F G' c x;set W:=F G' c y;have b4:U.card=2:=(hO hc.1 x).t b8;have i:U⊆W:=by rw[<-cU mK (by omega:U.card<=(U∩W).card)];exact mI
 obtain⟨g,f,a9,t⟩:=jC.l b4;have a6:g∈U:=by rw[t];simp
 have a5:f∈U:=by rw[t];simp
 obtain⟨a,ac,w⟩:=aF.l a6;obtain⟨b,a8,p⟩:=aF.l a5;have bh:a≠y:=λ h=>(cE.l ac).2 (by subst h;rfl);have bb:b≠y:=λ h=>(cE.l a8).2 (by subst h;rfl);set d:aA B:=Finset.univ \ W;by_cases ag:∃r∈d,bA G (bQ c s(x,y) r);{obtain⟨r,u,bc⟩:=ag;have z:=(bZ.l u).2;exact⟨_,kt hc.1 (λ h=>z (i h)) z,bc⟩};push Not at ag;have bf:W.card<=3:=bF (jN G' c y) ba;have be:2<=W.card:=b4▸cR i;by_cases bl:W.card=2
 {
  have bj:d.card=4:=by have:d.card+W.card=6:=lR W;omega
  obtain⟨l,ak,al⟩:∃l∈d,l∉F G' c a:=by by_contra av;push Not at av;have:=cR (λ r u=>bG.r ⟨λ h=>(bZ.l u).2 (h▸i a6),av r u⟩:d⊆(F G' c a).erase g);have:((F G' c a).erase g).card<=3:=w▸iP a7 ac;omega
  rcases qh ad hc ac a8 w p a9 t (t▸i) ag ak al with h|⟨_,_,_,ao⟩;{exact h};exfalso;have aq:d⊆(F G' c b).erase f:=λ r u=>by have z:=(bZ.l u).2;have au:r∉U:=λ h=>z (i h);have ar:r≠f:=λ h=>au (h▸a5);exact bG.r ⟨ar,gW hc.1 ar ad.ne au a8 p (ao r u) bb⟩
  have:((F G' c b).erase f).card<=3:=p▸iP a7 a8;have:=cR aq;omega};{
  obtain⟨j,an⟩:=jQ.l (by have:=sr i;omega:(W \ U).card=1);obtain⟨b6,ai⟩:=bZ.l (show j∈W \ U by rw[an];simp);have ah:g≠j:=λ h=>ai (h▸a6);have eM:f≠j:=λ h=>ai (h▸a5);have aj:W={g,f,j}:=by rw[<-Finset.sdiff_union_of_subset i,an,t];ext k;simp;tauto
  have ae:∀r∈Finset.univ \ ({g,f,j}:aA B),¬ bA G (bQ c s(x,y) r):=λ r q=>ag r (by simpa[d,aj] using q);have aa:({g,f,j}:aA B)={f,g,j}:=by ext k;simp[or_left_comm]
  by_cases az:∃l∈Finset.univ \ ({g,f,j}:aA B),l∉F G' c a;{obtain⟨l,a4,bd⟩:=az;exact qr ad ab hc ac a8 w p a9 ah eM t aj ae a4 bd};by_cases ay:∃l∈Finset.univ \ ({g,f,j}:aA B),l∉F G' c b;{obtain⟨l,a4,b9⟩:=ay;exact qr ad ab hc a8 ac p w a9.s eM ah (t.t (eP g f)) (aj.t aa) (aa▸ae) (aa▸a4) b9};push Not at az ay;have bk:(Finset.univ \ ({g,f,j}:aA B)).card=3:=by have:=lR {g,f,j};have:({g,f,j}:aA B).card=3:=(by grind);omega
  have b0:(F G' c a).erase g=Finset.univ \ {g,f,j}:=
    (cU (λ r q=>bG.r ⟨λ h=>(bZ.l q).2 (by simp[h]),az r q⟩)
      (by have:((F G' c a).erase g).card<=3:=w▸iP a7 ac;omega)).s
  have b3:(F G' c b).erase f=Finset.univ \ {g,f,j}:=
    (cU (λ r q=>bG.r ⟨λ h=>(bZ.l q).2 (by simp[h]),ay r q⟩)
      (by have:((F G' c b).erase f).card<=3:=p▸iP a7 a8;omega)).s
  let A1:=(Finset.univ \ ({g,f,j}:aA B)).filter λ r=>(X G' c r g).aC x y;let A2:=(Finset.univ \ ({g,f,j}:aA B)).filter λ r=>(X G' c r f).aC x y;have b5:Finset.univ \ ({g,f,j}:aA B)⊆A1∪A2:=λ r q=>by have z:=(bZ.l q).2;obtain⟨β,am,_,_,hr⟩:=kB hc (show r∉U by rw[t];grind) (show r∉W by rw[aj];exact z) (ae r q);change β∈U at am;rw[t,aV,aO]at am;rcases am with rfl|rfl;exact iJ _ (cP.r ⟨q,hr⟩);exact gA _ (cP.r ⟨q,hr⟩)
  have bg:3<=A1.card+A2.card:=by have:=cR b5;have:=jP A1 A2;omega
  by_cases bi:2<=A1.card
  {
   obtain⟨aw,m,ax,o,af⟩:=oJ.l (by omega:1<A1.card);exact pT ad ab hc ac a8 w p a9 ah eM t aj b0 b3
     (cP.l m).1 (cP.l o).1 af (cP.l m).2 (cP.l o).2};{
   obtain⟨aw,m,ax,o,af⟩:=oJ.l (by omega:1<A2.card);exact pT ad ab hc a8 ac p w a9.s eM ah (t.t (eP g f)) (aj.t aa) (aa▸b3) (aa▸b0) (aa▸(cP.l m).1) (aa▸(cP.l o).1) af
     (cP.l m).2 (cP.l o).2}}
end H1Proof
namespace H1Proof
open SimpleGraph
variable {V:Type} [cL V] [bW V]
lemma qv{K:ℕ}{d:Z V}[aB d.A]{c:Y V->Fin K}(r:aD d c){x v b:V}{α k:Fin K}(j:x≠v)(g:α∉F d c x)(m:d.A x b)(f:c s(x,b)=k)(t:(X d c α k).aC x v):∃q:(X d c α k).Walk b v,q.IsPath/\x∉q.support:=by
 obtain⟨w⟩:=t;let p:=w.toPath;cases hp:p.1 with
 | nil=>exact P rfl j
 | @cons _ o _ a q=>
  have l:o=b:=a.2.e (λ h=>P (aF.r ⟨o,a.1,h⟩) g) (λ h=>gR r a.1 m (h.t f.s))
  subst l;have i:=p.2.N;rw[hp,eI,eZ]at i;exact⟨q,oE (hp▸p.2),i.1⟩
lemma ql{K:ℕ}{G':Z V}[aB G'.A]{c:Y V->Fin K}(hc:bR G' c){x a b:V}{a6 a5 γ α:Fin K}(aw:G'.A x a)(b4:G'.A x b)(ai:c s(x,a)=a6)(al:c s(x,b)=a5)(aq:a6≠a5)(az:F G' c x={a6,a5})(m:γ≠α)(ar:γ∉F G' c a)(au:α∉F G' c b)(b3:¬ (X (G'.e {s(x,a),s(x,b)}) c γ α).aC a b):bR G' (bQ (bQ c s(x,a) γ) s(x,b) α):=by
 have b0:a≠b:=λ h=>aq (ai.s.t (h▸al));have av:s(x,a)≠s(x,b):=(eN rfl aw.ne b0).s;set c':=bQ (bQ c s(x,a) γ) s(x,b) α;have i:c' s(x,a)=γ:=by dsimp[c'];rw[cC _ _ av,eF]
 have j:c' s(x,b)=α:=eF ..;have f:∀e,e≠s(x,a)->e≠s(x,b)->c' e=c e:=λ e h1 h2=>by dsimp[c'];rw[cC _ _ h2,cC _ _ h1]
 have g:∀w,G'.A x w->w=a\/w=b:=λ w y=>by
  have hm:c s(x,w)∈({a6,a5}:aA (Fin K)):=az▸aF.r ⟨w,y,rfl⟩;simp only[aV,aO]at hm;exact hm.e (λ h=>O (gR hc.1 y aw (h.t ai.s))) (λ h=>I (gR hc.1 y b4 (h.t al.s)))
 have ab:aD G' c':=by
  have h1:∀u v w,G'.A u v->G'.A u w->v≠w->s(u,v)=s(x,a)\/s(u,v)=s(x,b)->c' s(u,v)≠c' s(u,w):=λ u v w aP a7 o am=>by
   by_cases ao:u=x
   {
    subst ao;rcases g v aP with rfl|rfl<;>rcases g w a7 with rfl|rfl<;>
      first | exact P rfl o | (rw[i,j];exact m) | (rw[j,i];exact m.s)};{
    have ae:∀t,s(u,t)=s(x,a)\/s(u,t)=s(x,b)->t=x:=λ t h=>by rcases h with h|h<;>grind [Sym2.eq_iff]
    rw[f _ (λ h=>o ((ae v am).t (ae w (O h)).s)) (λ h=>o ((ae v am).t (ae w (I h)).s))];have a8:∀{d:V}{k:Fin K},s(u,v)=s(x,d)->c' s(x,d)=k->k∉F G' c d->c' s(u,v)≠c s(u,w):=λ{d k} h hck hkd heq=>by rw[h,hck]at heq;rw[bY]at h;rcases h with⟨h',_⟩|⟨rfl,rfl⟩;exact P h' ao;exact hkd (aF.r ⟨w,a7,heq.s⟩)
    exact am.e (λ h=>a8 h i ar) (λ h=>a8 h j au)}
  intro u v w aP a7 o;by_cases hA:s(u,v)=s(x,a)\/s(u,v)=s(x,b);· exact h1 u v w aP a7 o hA
  by_cases hB:s(u,w)=s(x,a)\/s(u,w)=s(x,b);· exact(h1 u w v a7 aP o.s hB).s
  push Not at hA hB;rw[f _ hA.1 hA.2,f _ hB.1 hB.2];exact hc.1 u v w aP a7 o
 refine⟨ab,λ z p hp=>?_⟩;by_contra ax;push Not at ax;have ac:s(x,a)∈p.edges\/s(x,b)∈p.edges:=by by_contra hn;push Not at hn;have:=hc.2 z p hp;have:p.edges.map c'=p.edges.map c:=qy λ e he=>f e (λ h=>hn.1 (h▸he)) (λ h=>hn.2 (h▸he));rw[this]at ax;omega
 have aa:s(x,a)∈p.edges:=ac.e id λ hm=>by
  obtain⟨h1,q,a4,an⟩:=mB p hp (by rwa[aJ]:s(b,x)∈p.edges);cases q with
  | nil=>exact P rfl h1.ne
  | @cons _ w _ y q'=>
   have r:=a4.edges_nodup;simp only[eQ,eZ]at r;obtain rfl:=(g w y).resolve_right (λ h=>r.1 (by subst h;simp[aJ]));exact(an s(x,w)).l (by simp[eQ])
 obtain⟨h1,q,a4,an⟩:=mB p hp aa;have ad:((Walk.cons h1 q).edges.map c').toFinset.card<3:=by rwa[show((Walk.cons h1 q).edges.map c').toFinset=(p.edges.map c').toFinset by ext k;simp only[fT,hT,an]]
 obtain⟨β,_,ak,_⟩:=nk ab h1 q a4 ad;cases hqr:q.reverse with
 | nil=>exact P rfl h1.ne
 | @cons _ w _ y q'=>
  have l:∀e,e∈q.edges↔e=s(x,w)\/e∈q'.edges:=λ e=>by rw[<-m8,<-mJ,hqr,eQ,dW]
  have r:=a4.edges_nodup;rw[eQ,eZ]at r;obtain rfl:=(g w y).resolve_left (λ h=>r.1 (h▸(l _).r (O rfl)));have af:=ak s(x,w) (by rw[eQ];exact gS _ ((l _).r (O rfl)));rw[i,j]at af;obtain rfl:=(af.resolve_left m.s).s;have a9:q.reverse.edges.Nodup:=by rw[mJ];exact List.nodup_reverse.r r.2
  rw[hqr,eQ,eZ]at a9;exact b3 ⟨(q'.transfer _ λ e he=>by
   have ag:e≠s(x,a):=λ h=>r.1 ((l _).r (I (h▸he)));have ah:e≠s(x,w):=λ h=>a9.1 (h▸he);have ay:=ak e (by rw[eQ];exact gS _ ((l e).r (I he)));rw[i,f e ag ah]at ay;have aj:=iI q' he;induction e using jm with|_ s t=>
     simp only[lj,X,jO,qz,m9,hZ]at aj ⊢;exact⟨⟨aj,ag,ah⟩,ay⟩).reverse⟩
lemma rr{G:Z V}[aB G.A]{x y:V}(ai:G.A x y)(g1:G.maxDegree<=4)(hi:(G.e {s(x,y)}).degree x=2){c:Y V->B}(hc:bR (G.e {s(x,y)}) c)(gc:(F (G.e {s(x,y)}) c x∩F (G.e {s(x,y)}) c y).card=1):∃c':Y V->B,bR G c':=by
 set k:=G.e {s(x,y)};have ck:k.maxDegree<=4:=bF lg g1;have ip:k.degree y<=3:=by have:k.degree y+1=G.degree y:=mA ai;have:=G._l y;omega
 set U:=F k c x;set W:=F k c y;set f:aA B:=Finset.univ \ (U∪W);have j4:U.card=2:=(hO hc.1 x).t hi;have ic:W.card<=3:=bF (jN k c y) ip;obtain⟨i,d4⟩:=jQ.l gc;obtain⟨bc,be⟩:=fG.l (show i∈U∩W by rw[d4];simp);obtain⟨j,fp⟩:=jQ.l (by have:=m6 bc;omega:(U.erase i).card=1);obtain⟨bk,au⟩:=bG.l (show j∈U.erase i by rw[fp];simp);have ay:i≠j:=bk.s;have aj:j∉W:=λ h=>bk (aO.l (d4▸fG.r ⟨au,h⟩));have cf:U={i,j}:=by rw[<-mL bc,fp]
 obtain⟨a,aa,ar⟩:=aF.l bc;obtain⟨b,a7,a8⟩:=aF.l au;obtain⟨a',bt,cn⟩:=aF.l be;have b9:a≠b:=λ h=>ay (ar.s.t (h▸a8));have dy:a≠y:=λ h=>(cE.l aa).2 (h▸rfl);have cm:b≠y:=λ h=>(cE.l a7).2 (h▸rfl);have cp:a'≠x:=λ h=>(cE.l bt).2 (h▸aJ);have gs:a≠a':=λ h=>hc.1 a x y aa.s (h▸bt.s) ai.ne (by rw[aJ,aJ (a:=a),ar,h,cn]);have bf:∀{S:aA B}{u p q r t:B},S.erase u={p,q,r}->t≠u->t≠p->t≠q->t≠r->t∉S:=λ{S u p q r t} fr h1 h2 h3 h4 hm=>by have:t∈({p,q,r}:aA B):=fr▸bG.r ⟨h1,hm⟩;simp[h2,h3,h4]at this
 by_cases fl:∃α∈f,bA G (bQ c s(x,y) α);{obtain⟨α,cg,ir⟩:=fl;have dg:=(bZ.l cg).2;exact⟨_,kt hc.1 (λ h=>dg (iJ _ h)) (λ h=>dg (gA _ h)),ir⟩};push Not at fl;have f5:∀α∈f,(X k c α i).aC x y:=λ α cg=>by have dg:=(bZ.l cg).2;obtain⟨β,fo,ff,_,hr⟩:=kB hc (λ h=>dg (iJ _ h)) (λ h=>dg (gA _ h)) (fl α cg);have ig:β=i:=aO.l (d4▸fG.r ⟨fo,ff⟩);rwa[ig]at hr
 have ad:f⊆(F k c a).erase i:=λ α cg=>
   let gy:α∉U:=λ h=>(bZ.l cg).2 (iJ _ h);let ek:α≠i:=λ h=>gy (h▸bc);bG.r ⟨ek,gW hc.1 ek ai.ne gy aa ar (f5 α cg) dy⟩
 have c7:f⊆(F k c a').erase i:=λ α cg=>
   let em:α∉W:=λ h=>(bZ.l cg).2 (gA _ h);let ek:α≠i:=λ h=>em (h▸be);bG.r ⟨ek,gW hc.1 ek ai.ne.s em bt cn (f5 α cg).s cp⟩
 have ec:((F k c a).erase i).card<=3:=ar▸iP ck aa;have ij:(U∪W).card+1=U.card+W.card:=by have:=nD U W;omega
 have iz:f.card+(U∪W).card=6:=lR (U∪W);have i7:f.card<=3:=bF (cR ad) ec;by_cases j2:W.card=2
 {
  have j3:f.card=3:=aE;have f8:(F k c a).erase i=f:=(cU ad aE).s;have fg:(F k c a').erase i=f:=(cU c7 (by have:((F k c a').erase i).card<=3:=cn▸iP ck bt;omega)).s
  obtain⟨m,d1⟩:=jQ.l (by have:=m6 be;omega:(W.erase i).card=1);obtain⟨bw,ak⟩:=bG.l (show m∈W.erase i by rw[d1];simp);have am:m∉U:=λ h=>bw (aO.l (d4▸fG.r ⟨h,ak⟩));have d8:m∉f:=λ h=>(bZ.l h).2 (gA _ ak);have d5:j∉f:=λ h=>(bZ.l h).2 (iJ _ au);have a9:m∉F k c a:=λ h=>d8 (f8▸bG.r ⟨bw,h⟩);have ed:j∉F k c a:=λ h=>d5 (f8▸bG.r ⟨bk,h⟩);set an:=bQ c s(x,a) m;have b3:bR k an:=ks hc aa ar cf am a9 (O ed);have bv:F k an x={m,j}:=hQ hc.1 aa a7 ar a8 ay cf;have av:F k an y=W:=dJ k c m ai.ne.s dy.s;have fi:W={i,m}:=by rw[<-mL be,d1]
  have g5:(F k an a').erase i=f:=by rw[dJ k c m cp gs.s];exact fg
  have du:an s(y,a')=i:=by dsimp[an];rw[cC _ _ (fO ai.ne.s dy.s)];exact cn
  set ac:=bQ an s(y,a') j;have b8:bR k ac:=ks b3 bt du (av.t fi) (av▸aj) (λ h=>d5 (g5▸bG.r ⟨bk,h⟩)) (O λ h=>d8 (g5▸bG.r ⟨bw,h⟩))
  have bj:F k ac x={m,j}:=(dJ k an j ai.ne cp.s).t bv;have b7:F k ac y={j,m}:=by obtain⟨d',hs,h0⟩:=aF.l (show m∈F k an y by rw[av];exact ak);exact hQ b3.1 bt hs du h0 bw.s (av.t fi)
  exact ok ai g1 hi b8 (by rw[bj,b7,eP j m,Finset.inter_self,eD (show m≠j from λ h=>am (h▸au))])}
 have j1:W.card=3:=aE;have ie:f.card=2:=aE;obtain⟨m,ah,dv,d1⟩:=jC.l (by have:=m6 be;omega:(W.erase i).card=2);obtain⟨g,o,bx,es⟩:=jC.l ie;obtain⟨bw,ak⟩:=bG.l (show m∈W.erase i by rw[d1];simp);obtain⟨en,ba⟩:=bG.l (show ah∈W.erase i by rw[d1];simp);have f0:i≠m:=bw.s;have gq:i≠ah:=en.s;have am:m∉U:=λ h=>bw (aO.l (d4▸fG.r ⟨h,ak⟩));have bd:ah∉U:=λ h=>en (aO.l (d4▸fG.r ⟨h,ba⟩));have eM:j≠m:=λ h=>am (h▸au);have cr:j≠ah:=λ h=>bd (h▸au);have iw:W={i,m,ah}:=by rw[<-mL be,d1]
 have az:g∈f:=by rw[es];simp
 have bg:o∈f:=by rw[es];simp
 have co:g∉U:=λ h=>(bZ.l az).2 (iJ _ h);have a6:g∉W:=λ h=>(bZ.l az).2 (gA _ h);have dn:o∉U:=λ h=>(bZ.l bg).2 (iJ _ h);have ag:o∉W:=λ h=>(bZ.l bg).2 (gA _ h);have bi:g≠i:=λ h=>co (h▸bc);have a5:g≠j:=λ h=>co (h▸au);have ae:g≠m:=λ h=>a6 (h▸ak);have b4:g≠ah:=λ h=>a6 (h▸ba);have bq:o≠i:=λ h=>dn (h▸bc);have af:o≠j:=λ h=>dn (h▸au);have b5:o≠m:=λ h=>ag (h▸ak);have bh:o≠ah:=λ h=>ag (h▸ba);have g6:=f5 g az;have h8:=f5 o bg;have ey:∀{c':Y V->B}{t:B},bR k c'->t≠i->t∈W->
     F k c' x={t,i}->F k c' y=W->∃il:Y V->B,bR G il:=by
   intro c' t i9 ix iq ih ik;exact ok ai g1 hi i9 (by
     have fr:F k c' x∩F k c' y={t,i}:=(by rw[ih,ik];exact lk.r λ z hz=>by simp only[aV,aO]at hz;rcases hz with rfl|rfl;exact iq;exact be);rw[fr,eD ix])
 have e7:∀γ δ:B,γ∈W->δ∈W->γ∉U->δ∉U->γ≠δ->γ∉F k c b->∃c':Y V->B,bR G c':=by
   intro γ δ bu fz b6 f3 ha fa;have dp:γ≠i:=λ h=>b6 (h▸bc);have f7:δ≠i:=λ h=>f3 (h▸bc);have bl:γ≠j:=λ h=>b6 (h▸au);have hk:δ≠j:=λ h=>f3 (h▸au);have cq:γ≠g:=λ h=>a6 (h▸bu);have ch:γ≠o:=λ h=>ag (h▸bu);have ho:δ≠g:=λ h=>a6 (h▸fz);have i3:δ≠o:=λ h=>ag (h▸fz);by_cases ez:(X (k.e {s(x,b)}) c γ i).aC x b
   {
    have cv:(F k c a).erase i={γ,g,o}:=
      l8 ec cq ch bx (bG.r ⟨dp,gW hc.1 dp a7.ne b6 aa ar (mo ez) b9⟩) (ad az) (ad bg)
    have ct:i∈F k c b:=by
      obtain⟨w⟩:=ez;cases hw:w.reverse with
      | nil=>exact P rfl a7.ne.s
      | @cons _ z _ hb _=>
        exact hb.2.e (λ h=>P (aF.r ⟨z,(cE.l hb.1).1,h⟩) fa) (λ h=>aF.r ⟨z,(cE.l hb.1).1,h⟩)
    obtain⟨ξ,fw,g3⟩:=rG (a8▸iP ck a7) (bG.r ⟨ay,ct⟩) (by simp[f7.s,bi.s,bq.s]:i∉({δ,g,o}:aA B)) (by grind)
    simp only[aV,aO]at fw;have fv:ξ∉F k c b:=λ h=>g3 (bG.r ⟨by rcases fw with rfl|rfl|rfl;exact hk;exact a5;exact af,h⟩);rcases fw with hh|f6
    {
     rw[hh]at fv;have ev:δ∉F k c a:=λ h=>by have:δ∈({γ,g,o}:aA B):=cv▸bG.r ⟨f7,h⟩;simp[ha.s,ho,i3]at this
     have b3:=ks hc a7 a8 (by change U=_;rw[cf,eP]) f3 fv (I λ h6=>ev (gW hc.1 f7 a7.ne f3 aa ar (mo h6) b9))
     exact ey b3 f7 fz (hQ hc.1 a7 aa a8 ar ay.s (by change U=_;rw[cf,eP]))
       (dJ k c δ ai.ne.s cm.s)};{
     have hn:ξ∉U:=f6.e (·▸co) (·▸dn)
     have gr:ξ∉W:=f6.e (·▸a6) (·▸ag)
     have gz:ξ≠j:=f6.e (·▸a5) (·▸af)
     set an:=bQ c s(x,b) ξ;have b3:bR k an:=ng hc ai.ne a7 a8 (by change U=_;rw[cf,eP]) hn fv gr be cm (f6.e (·▸g6) (·▸h8))
     have bv:F k an x={ξ,i}:=hQ hc.1 a7 aa a8 ar ay.s (by change U=_;rw[cf,eP]);have av:F k an y=W:=dJ k c ξ ai.ne.s cm.s;have dz:j∉F k an a:=(by rw[dJ k c ξ aa.ne.s b9];intro h;have:j∈({γ,g,o}:aA B):=cv▸bG.r ⟨bk,h⟩;simp[bl.s,a5.s,af.s]at this);have fy:an s(x,a)=i:=(by dsimp[an];rw[cC _ _ (eN rfl a7.ne b9.s)];exact ar);exact l9 b3 bv gz.s bk (av▸aj) (O (av▸gr))
       (I λ hr=>dz (gW b3.1 bk ai.ne (by rw[bv];simp[gz.s,bk]) aa fy hr dy))}};{
    have b3:=ks hc a7 a8 (by change U=_;rw[cf,eP]) b6 fa (I ez);exact ey b3 dp bu (hQ hc.1 a7 aa a8 ar ay.s (by change U=_;rw[cf,eP]))
      (dJ k c γ ai.ne.s cm.s)}
 by_cases bs:m∉F k c b;· exact e7 m ah ak ba am bd dv bs
 by_cases cb:ah∉F k c b;· exact e7 ah m ba ak bd am dv.s cb
 push Not at bs cb;by_cases ct:i∉F k c b
 {
  obtain⟨β,dx,g9⟩:∃β∈({m,ah}:aA B),β∉F k c a:=by
    by_contra g4;push Not at g4;have hp:({m,ah,g,o}:aA B)⊆(F k c a).erase i:=λ t ht=>by simp only[aV,aO]at ht;rcases ht with ht|ht|ht|ht;{rw[ht];exact bG.r ⟨bw,g4 m dM⟩};{rw[ht];exact bG.r ⟨en,g4 ah dM⟩};{rw[ht];exact ad az};{rw[ht];exact ad bg}
    have:({m,ah,g,o}:aA B).card=4:=(by grind);have:=cR hp;omega
  simp only[aV,aO]at dx;have gx:β≠i:=dx.e (·▸bw) (·▸en)
  have i4:β≠j:=dx.e (·▸eM.symm) (·▸cr.s)
  have fo:β∉U:=dx.e (·▸am) (·▸bd)
  have ff:β∈W:=dx.e (·▸ak) (·▸ba)
  set an:=bQ (bQ c s(x,a) β) s(x,b) i;have b3:bR k an:=ql hc aa a7 ar a8 ay cf gx g9 ct λ⟨w⟩=>by
    cases w with
    | nil=>exact P rfl b9
    | @cons _ z _ gb _=>
      have io:z≠x:=λ h=>(jO.l gb.1).2 (by subst h;left;exact aJ);exact gb.2.e (λ h=>g9 (aF.r ⟨z,(jO.l gb.1).1,h⟩)) (λ h=>hc.1 a z x (jO.l gb.1).1 aa.s io (h.t (by rw[aJ];exact ar.s)))
  have bv:F k an x={i,β}:=
    hQ (oo hc.1 fo g9) a7 aa (by rw[cC _ _ (eN rfl aa.ne b9)];exact a8) (eF ..) i4.s (by rw[hQ hc.1 aa a7 ar a8 ay cf,eP])
  have av:F k an y=W:=by rw[dJ k _ i ai.ne.s cm.s,dJ k c β ai.ne.s dy.s]
  exact ey b3 gx ff (bv.t (eP i β)) av}
 push Not at ct;have ee:(F k c b).erase j={i,m,ah}:=
   l8 (a8▸iP ck a7) f0 gq dv (bG.r ⟨ay,ct⟩) (bG.r ⟨eM.symm,bs⟩) (bG.r ⟨cr.s,cb⟩)
 have aq:g∉F k c b:=bf ee a5 bi ae b4;have bm:o∉F k c b:=bf ee af bq b5 bh;set a4:=bQ c s(x,b) g;have bn:bR k a4:=ng hc ai.ne a7 a8 (by change U=_;rw[cf,eP]) co aq a6 be cm g6;have d2:F k a4 x={g,i}:=hQ hc.1 a7 aa a8 ar ay.s (by change U=_;rw[cf,eP]);have e9:F k a4 y=W:=dJ k c g ai.ne.s cm.s;rcases kT bn d2 a5.s bk (e9▸aj) (O (e9▸a6)) with h|gu;· exact h
 have d9:a4 s(x,a)=i:=by dsimp[a4];rw[cC _ _ (eN rfl a7.ne b9.s)];exact ar
 have eh:a4 s(y,a')=i:=by dsimp[a4];rw[cC _ _ (fO ai.ne.s cm.s)];exact cn
 have gm:j∈F k c a:=by have h1:=gW bn.1 bk ai.ne (by rw[d2];simp[a5.s,bk]) aa d9 gu dy;rwa[dJ k c g aa.ne.s b9]at h1
 have g7:j∈F k c a':=by
   have h1:=gW bn.1 bk ai.ne.s (e9▸aj) bt eh gu.s cp;have fs:b≠a':=λ h=>by subst h;exact(a8▸oy hc.1 a7 (a8.s▸a5)) h1
   rwa[dJ k c g cp fs.s]at h1
 have cv:(F k c a).erase i={j,g,o}:=l8 ec a5.s af.s bx (bG.r ⟨bk,gm⟩) (ad az) (ad bg)
 have ep:(F k c a').erase i={j,g,o}:=l8 (cn▸iP ck bt) a5.s af.s bx (bG.r ⟨bk,g7⟩) (c7 az) (c7 bg)
 have fs:b≠a':=λ h=>bf ep bw eM.symm ae.s b5.s (h▸bs);have a9:m∉F k c a:=bf cv bw eM.symm ae.s b5.s;have bb:ah∉F k c a:=bf cv en cr.s b4.s bh.s;have e6:∀γ:B,γ∈W->γ∉U->γ∉F k c a->
     ¬ (X (k.e {s(x,a)}) c γ j).aC x a->∃c':Y V->B,bR G c':=by
   intro γ bu b6 el gk;have dp:γ≠i:=λ h=>b6 (h▸bc);have bl:γ≠j:=λ h=>b6 (h▸au);have cq:γ≠g:=λ h=>a6 (h▸bu);have ch:γ≠o:=λ h=>ag (h▸bu);set an:=bQ c s(x,a) γ;have b3:bR k an:=ks hc aa ar cf b6 el (I gk);have bv:F k an x={γ,j}:=hQ hc.1 aa a7 ar a8 ay cf;have av:F k an y=W:=dJ k c γ ai.ne.s dy.s;rcases kT b3 (by rw[bv,eP]) a5 cq.s (av▸a6) (O (av▸aj)) with h|go;· exact h
   rcases kT b3 (by rw[bv,eP]) af ch.s (av▸ag) (O (av▸aj)) with h|j0;· exact h
   have cw:an s(x,b)=j:=(by dsimp[an];rw[cC _ _ (eN rfl aa.ne b9)];exact a8);have di:g∉F k an b:=(by rw[dJ k c γ a7.ne.s b9.s];exact aq);set ac:=bQ an s(x,b) g;have b8:bR k ac:=ng b3 ai.ne a7 cw (by rw[bv,eP]) (by rw[bv];simp[cq.s,a5]) di (av▸a6) (av▸bu) cm go;have bj:F k ac x={g,γ}:=hQ b3.1 a7 aa cw (eF ..) bl.s (by rw[bv,eP]);have b7:F k ac y=W:=(dJ k an g ai.ne.s cm.s).t av;rcases kT b8 bj a5.s bl.s (b7▸aj) (O (b7▸a6)) with h|hv;· exact h
   have ft:(X k ac o γ).aC x y:=(by rwa[n8 k an s(x,b) g o γ (cw▸af.s) (cw▸bl.s) bx cq.s]);obtain⟨e5,br,aw⟩:=aF.l (show γ∈F k ac y by rw[b7];exact bu);have ca:e5≠x:=λ h=>(cE.l br).2 (by subst h;exact aJ);have cc:ac s(y,a')=i:=(by dsimp[ac,an];rw[cC _ _ (fO ai.ne.s cm.s),cC _ _ (fO ai.ne.s dy.s)];exact cn);have df:e5≠a':=λ h=>dp (aw.s.t (h▸cc));have dj:(F k ac e5).erase γ={j,g,o}:=
     l8 (aw▸iP ck br) a5.s af.s bx (bG.r ⟨bl.s,gW b8.1 bl.s ai.ne.s (b7▸aj) br aw hv.s ca⟩)
       (bG.r ⟨cq.s,by
         by_cases i0:e5=b;· subst i0;exact aF.r ⟨x,a7.s,by rw[aJ];exact eF ..⟩
         rw[dJ k an g ca i0];have hj:an s(y,e5)=γ:=(by dsimp[ac]at aw;rwa[cC _ _ (fO ai.ne.s cm.s)]at aw);exact gW b3.1 cq.s ai.ne.s (av▸a6) br hj go.s ca⟩)
       (bG.r ⟨ch.s,gW b8.1 ch.s ai.ne.s (b7▸ag) br aw ft.s ca⟩)
   have e8:(F k ac a').erase i={j,g,o}:=(by rw[dJ k an g cp fs.s,dJ k c γ cp gs.s];exact ep);set cy:=eV ac y e5 a';have ds:bR k cy:=
     lY b8 br bt df (aw.s▸dj) (cc.s▸e8) (by rw[aw];simp[bl,cq,ch]) (by rw[cc];simp[ay,bi.s,bq.s]) λ h hyh _ _=>by left;have hm:ac s(y,h)∈({i,m,ah}:aA B):=(b7.t iw)▸aF.r ⟨h,hyh,rfl⟩;simp only[aV,aO]at hm ⊢;rcases hm with h|h|h<;>rw[h]<;>simp[ay,bi.s,bq.s,eM.symm,ae.s,b5.s,cr.s,b4.s,bh.s]
   have eo:F k cy x={g,γ}:=(ka k ac ai.ne ca.s cp.s).t bj;have dw:F k cy y=W:=(mG k ac br bt df).t b7;have gl:=lS b8.1 ch.s ai.ne br bt df (cc.s▸λ h=>by have:i∈({j,g,o}:aA B):=dj▸bG.r ⟨dp.s,h⟩;simp[ay,bi.s,bq.s]at this) (aw.s▸λ h=>by have:γ∈({j,g,o}:aA B):=e8▸bG.r ⟨dp,h⟩;simp[bl,cq,ch]at this) (I aw) ca br.ne.s cp bt.ne.s (by rw[bj];simp[bx.s,ch.s]) (by rw[bj];simp) (b7▸ag) (b7▸bu) ft ft
   exact l9 ds eo bx.s ch.s (dw▸ag) (O (dw▸a6)) (I gl)
 by_cases cj:¬ (X (k.e {s(x,a)}) c m j).aC x a;· exact e6 m ak am a9 cj
 by_cases d3:¬ (X (k.e {s(x,a)}) c ah j).aC x a;· exact e6 ah ba bd bb d3
 push Not at cj d3;have dt:(k.e {s(x,a)}).A x b:=cE.r ⟨a7,eN rfl aa.ne b9⟩;have cl:aD (k.e {s(x,a)}) c:=λ u v w aP hg h7=>hc.1 u v w (cE.l aP).1 (cE.l hg).1 h7;have cd:∀γ α:B,γ∈W->γ∉U->γ∉F k c a->γ∈F k c b->
     α∉W->α≠j->α∉F k c b->(X (k.e {s(x,a)}) c γ j).aC x a->
     ¬ (X (k.e {s(x,a),s(x,b)}) c γ α).aC a b->∃c':Y V->B,bR G c':=by
   intro γ α bu b6 el fa em fu fe g0 gn;have et:γ≠α:=λ h=>em (h▸bu);have bl:γ≠j:=λ h=>b6 (h▸au);set ac:=bQ (bQ c s(x,a) γ) s(x,b) α;have b8:bR k ac:=ql hc aa a7 ar a8 ay cf et el fe gn;have bj:F k ac x={α,γ}:=
     hQ (oo hc.1 b6 el) a7 aa (by rw[cC _ _ (eN rfl aa.ne b9)];exact a8) (eF ..) bl.s (by rw[hQ hc.1 aa a7 ar a8 ay cf,eP])
   have b7:F k ac y=W:=(by rw[dJ k _ α ai.ne.s cm.s,dJ k c γ ai.ne.s dy.s]);have fb:γ∉F (k.e {s(x,a)}) c x:=λ hm=>by obtain⟨w,fh,ef⟩:=aF.l hm;exact b6 (aF.r ⟨w,(cE.l fh).1,ef⟩)
   obtain⟨q,_,bp⟩:=qv cl aa.ne fb dt a8 g0;have h9:∀e∈q.edges,e∈(X k ac j γ).edgeSet:=λ e he=>by
     have hy:e≠s(x,a):=λ h=>bp (iS q (h▸he));have hu:e≠s(x,b):=λ h=>bp (iS q (h▸he));have db:=iI q he;induction e using jm with|_ s t=>
       simp only[lj]at db ⊢;exact⟨(cE.l db.1).1,by dsimp[ac];rw[cC _ _ hu,cC _ _ hy];exact db.2.s⟩
   have cx:ac s(x,a)=γ:=(by dsimp[ac];rw[cC _ _ (eN rfl aa.ne b9).s,eF]);have ej:bQ c s(x,a) γ s(x,b)=j:=(by rw[cC _ _ (eN rfl aa.ne b9)];exact a8);have fx:¬ (X k ac j γ).aC x y:=λ hr=>cm (j9 (fE b8.1 j γ) (iH b8.1 (by rw[bj];simp[fu.s,bl.s]) (by rw[bj];simp))
     (iH b8.1 (ej▸oy (oo hc.1 b6 el) a7 (ej.s▸fu))
       (pE a7 (ej.s▸bl) (by rw[dJ k c γ a7.ne.s b9.s];exact fa)))
     (iH b8.1 (b7▸aj) (b7▸bu))
     a7.ne ai.ne ⟨Walk.cons ⟨aa,I cx⟩ (q.transfer _ h9).reverse⟩ hr)
   exact l9 b8 bj fu.s bl.s (b7▸aj) (O (b7▸em)) (I fx)
 by_cases dc:¬ (X (k.e {s(x,a),s(x,b)}) c m g).aC a b;· exact cd m g ak am a9 bs a6 a5 aq cj dc
 by_cases eb:¬ (X (k.e {s(x,a),s(x,b)}) c m o).aC a b;· exact cd m o ak am a9 bs ag af bm cj eb
 by_cases eg:¬ (X (k.e {s(x,a),s(x,b)}) c ah g).aC a b;· exact cd ah g ba bd bb cb a6 a5 aq d3 eg
 by_cases ea:¬ (X (k.e {s(x,a),s(x,b)}) c ah o).aC a b;· exact cd ah o ba bd bb cb ag af bm d3 ea
 push Not at dc eb eg ea;obtain⟨de,ao,b0⟩:=aF.l bs;obtain⟨dh,cu,bo⟩:=aF.l cb;have er:de≠dh:=λ h=>dv (b0.s.t (h▸bo));have ax:de≠x:=λ h=>eM.symm (b0.s.t (by subst h;rw[aJ];exact a8));have c9:dh≠x:=λ h=>cr.s (bo.s.t (by subst h;rw[aJ];exact a8));have ce:de≠a:=λ h=>a9 (h▸aF.r ⟨b,ao.s,by rw[aJ];exact b0⟩);have dd:dh≠a:=λ h=>bb (h▸aF.r ⟨b,cu.s,by rw[aJ];exact bo⟩);have e4:∀{γ α:B}{l:V},γ≠α->α∉F k c b->k.A b l->c s(b,l)=γ->l≠x->l≠a->
     (X (k.e {s(x,a),s(x,b)}) c γ α).aC a b->α∈F k c l:=by
   intro γ α l et fe ei d6 eu ew hr;have h5:(k.e {s(x,a),s(x,b)}).A b l:=jO.r ⟨ei,by simp only[qz,m9,hZ];exact⟨fO a7.ne.s b9.s,λ h=>by rw[bY]at h;rcases h with⟨h1,_⟩|⟨_,h2⟩;exact a7.ne.s h1;exact eu h2⟩⟩
   have i1:aD (k.e {s(x,a),s(x,b)}) c:=λ u v w aP hg h7=>hc.1 u v w (jO.l aP).1 (jO.l hg).1 h7;have gf:α∉F (k.e {s(x,a),s(x,b)}) c b:=λ hm=>by obtain⟨w,iy,ef⟩:=aF.l hm;exact fe (aF.r ⟨w,(jO.l iy).1,ef⟩)
   have iv:X (k.e {s(x,a),s(x,b)}) c γ α<=X (k.e {s(x,a),s(x,b)}) c α γ:=λ _ _ h=>⟨h.1,h.2.s⟩;obtain⟨w⟩:=hr.s;obtain⟨u,ib,iu⟩:=aF.l (gW i1 et.s b9.s gf h5 d6 ⟨w.mapLe iv⟩ ew);exact aF.r ⟨u,(jO.l ib).1,iu⟩
 have cz:∀{γ:B}{l:V},γ∉U->k.A b l->c s(b,l)=γ->l≠a->
     (X (k.e {s(x,a)}) c γ j).aC x a->j∈F k c l:=by
   intro γ l b6 ei d6 ew hr;have gg:γ∉F (k.e {s(x,a)}) c x:=λ hm=>by obtain⟨w,fh,ef⟩:=aF.l hm;exact b6 (aF.r ⟨w,(cE.l fh).1,ef⟩)
   obtain⟨w,ia,ef⟩:=aF.l (nf cl aa.ne b9.s ew gg dt a8 (cE.r ⟨ei,fO a7.ne.s b9.s⟩) d6 hr);exact aF.r ⟨w,(cE.l ia).1,ef⟩
 have f9:∀{γ:B}{l:V},γ∉U->k.A b l->c s(b,l)=γ->l≠x->l≠a->
     j≠γ->g≠γ->o≠γ->(X (k.e {s(x,a)}) c γ j).aC x a->
     (X (k.e {s(x,a),s(x,b)}) c γ g).aC a b->
     (X (k.e {s(x,a),s(x,b)}) c γ o).aC a b->
     (F k a4 l).erase γ={j,g,o}:=λ b6 ei d6 eu ew hl gv gp g0 ii im=>by
   rw[dJ k c g eu ei.ne.s];exact l8 (d6▸iP ck ei) a5.s af.s bx (bG.r ⟨hl,cz b6 ei d6 ew g0⟩) (bG.r ⟨gv,e4 gv.s aq ei d6 eu ew ii⟩) (bG.r ⟨gp,e4 gp.s bm ei d6 eu ew im⟩)
 have c8:=cz am ao b0 ce cj;have d7:=cz bd cu bo dd d3;have dq:=f9 am ao b0 ax ce eM ae b5 cj dc eb;have dk:=f9 bd cu bo c9 dd cr b4 bh d3 eg ea;have c6:∀{l:V},l≠x->a4 s(b,l)=c s(b,l):=λ eu=>by dsimp[a4];exact cC _ _ (by rw[aJ (a:=x)];exact eN rfl a7.ne.s eu.s)
 have ab:a4 s(b,de)=m:=(c6 ax).t b0;have al:a4 s(b,dh)=ah:=(c6 c9).t bo;set ac:=eV a4 b de dh;have b8:bR k ac:=
   lY bn ao cu er (ab.s▸dq) (al.s▸dk)
     (by rw[ab];simp[eM.symm,ae.s,b5.s]) (by rw[al];simp[cr.s,b4.s,bh.s]) λ h i2 i5 i6=>by
       by_cases hd:h=x;{subst hd;right;rw[al,ab,d2];exact⟨by simp[b4.s,gq.s],by simp[ae.s,f0.s]⟩};{
        left;have gw:c s(b,h)∈({i,m,ah}:aA B):=ee▸bG.r ⟨λ fr=>hd (gR hc.1 i2 a7.s (fr.t (by rw[aJ];exact a8.s))),aF.r ⟨h,i2,rfl⟩⟩
        rw[c6 hd];simp only[aV,aO]at gw ⊢;rcases gw with h|h|h<;>rw[h]<;>simp[ay,bi.s,bq.s,eM.symm,ae.s,b5.s,cr.s,b4.s,bh.s]}
 have g2:(X k a4 m g).aC x a:=by
   obtain⟨w⟩:=dc;exact⟨Walk.cons ⟨a7,I (eF ..)⟩ (w.transfer _ λ e he=>by
     have db:=iI w he;induction e using jm with|_ s t=>
       simp only[lj,X,jO,qz,m9,hZ]at db ⊢;exact⟨db.1.1,by dsimp[a4];rw[cC _ _ db.1.2.2];exact db.2⟩).reverse⟩
 have fd:¬ (X k ac m g).aC x a:=
   lS bn.1 ae.s aa.ne ao cu er (al.s▸bf dq dv.s cr.s b4.s bh.s) (ab.s▸bf dk dv eM.symm ae.s b5.s) (O ab) ax ce c9 dd (by rw[d2];simp[ae.s,f0.s]) (by rw[d2];simp) (by rw[dJ k c g aa.ne.s b9];exact a9) (by rw[dJ k c g aa.ne.s b9];exact(bG.l (ad az)).2)
     g2 ⟨Walk.cons ⟨a7,I (eF ..)⟩ Walk.nil⟩
 have bj:F k ac x={g,i}:=(ka k a4 a7.ne ax.s c9.s).t d2;have hx:F k ac a=F k c a:=by rw[ka k a4 b9 ce.s dd.s,dJ k c g aa.ne.s b9]
 have cx:ac s(x,a)=i:=by dsimp[ac];rw[eC a4 (fO a7.ne ax.s) (fO a7.ne c9.s)];exact d9
 have fj:ac s(x,b)=g:=by dsimp[ac];rw[eC a4 (fO a7.ne ax.s) (fO a7.ne c9.s)];exact eF ..
 set cy:=bQ ac s(x,a) m;have ds:bR k cy:=ks b8 aa cx (by rw[bj,eP]) (by rw[bj];simp[ae.s,f0.s]) (hx▸a9) (I λ h6=>fd (mo h6));have eo:F k cy x={m,g}:=hQ b8.1 aa a7 cx fj bi.s (by rw[bj,eP]);have f4:de≠y:=λ h=>by rw[h]at c8;exact aj c8
 have ga:dh≠y:=λ h=>by rw[h]at d7;exact aj d7
 have dw:F k cy y=W:=by rw[dJ k ac m ai.ne.s dy.s,ka k a4 cm.s f4.s ga.s];exact e9
 have fc:m∉F (k.e {s(x,a)}) c x:=λ hm=>by obtain⟨w,fh,ef⟩:=aF.l hm;exact am (aF.r ⟨w,(cE.l fh).1,ef⟩)
 obtain⟨q,fq,bp⟩:=qv cl aa.ne fc dt a8 cj;cases hq:q with
 | nil=>exact P rfl b9.s
 | @cons _ w1 _ fm q'=>
   have i8:w1=de:=by
     have it:w1≠x:=λ h=>bp (by rw[hq,eI];exact gS _ (h▸q'.start_mem_support));exact fm.2.e (λ h=>gR hc.1 (cE.l fm.1).1 ao (h.t b0.s)) (λ h=>P (h.t (by rw[aJ];exact a8.s)) (hc.1 b w1 x (cE.l fm.1).1 a7.s it))
   subst i8;have ex:=fq.N;rw[hq,eI,eZ]at ex;have dr:x∉q'.support:=λ h=>bp (by rw[hq,eI];exact gS _ h);have gd:∀e∈q'.edges,e∈(X k cy j m).edgeSet:=λ e he=>by
     have gh:e≠s(x,a):=λ h=>dr (iS q' (h▸he));have gj:e≠s(x,b):=λ h=>dr (iS q' (h▸he));have bz:e≠s(b,w1):=λ h=>ex.1 (iS q' (h▸he));have fk:e≠s(b,dh):=λ h=>ex.1 (iS q' (h▸he));have db:=iI q' he;induction e using jm with|_ s t=>
       simp only[lj]at db ⊢;exact⟨(cE.l db.1).1,by dsimp[cy,ac,a4];rw[cC _ _ gh,eC _ bz fk,cC _ _ gj];exact db.2.s⟩
   have dl:j∈F k cy w1:=by
     obtain⟨z,hf,ci⟩:=aF.l c8;have g8:z≠b:=λ h=>eM (ci.s.t (by subst h;rw[aJ];exact b0));have bz:s(w1,z)≠s(b,w1):=(by rw[aJ (a:=b)];exact eN rfl ao.ne.s g8.s);exact aF.r ⟨z,hf,by dsimp[cy,ac,a4];rw[cC _ _ (fO ax ce),eC _ bz (fO ao.ne.s er),cC _ _ (fO ax ao.ne.s)];exact ci⟩
   have da:m∉F k cy w1:=λ hm=>by
     obtain⟨z,hf,ci⟩:=aF.l hm;dsimp[cy]at ci;rw[cC _ _ (fO ax ce)]at ci;dsimp[ac]at ci;by_cases g8:z=b;{subst g8;rw[aJ,iG a4 er ao.ne,al]at ci;exact dv.s ci};{
      have bz:s(w1,z)≠s(b,w1):=(by rw[aJ (a:=b)];exact eN rfl ao.ne.s (Ne.s g8));rw[eC a4 bz (fO ao.ne.s er)]at ci;exact bn.1 w1 z b hf ao.s g8 (ci.t (by rw[aJ];exact ab.s))}
   have gi:¬ (X k cy j m).aC x y:=λ hr=>f4 (j9 (fE ds.1 j m) (iH ds.1 (by rw[eo];simp[eM,a5.s]) (by rw[eo];simp)) (lP ds.1 dl da) (iH ds.1 (dw▸aj) (dw▸ak))
     ax.s ai.ne ⟨Walk.cons ⟨aa,I (eF ..)⟩ (q'.transfer _ gd).reverse⟩ hr)
   exact l9 ds eo eM a5.s (dw▸aj) (I gi) (O (dw▸a6))
lemma pS(G:Z V)[aB G.A](f:G.maxDegree<=4)(b:∀v:V,∃w:V,G.aC v w/\G.degree w<=3):∃c:Y V->B,bR G c:=by
 suffices ∀(m:ℕ)(G:Z V)[aB G.A],G.edgeFinset.card=m->G.maxDegree<=4->(∀v:V,∃w:V,G.aC v w/\G.degree w<=3)->∃c:Y V->B,bR G c from
  this G.edgeFinset.card G rfl f b
 intro m;induction m using oG with|h m ih=>
  intro G _ hcard f b;by_cases g:G.edgeFinset=∅
  {
   refine⟨λ _=>0,λ u v _ aP _ _=>P (g▸(lh.r aP:s(u,v)∈G.edgeFinset)) (kW _),
     λ x p hp=>by cases p with | nil=>exact P rfl hp.ne_nil | @cons _ v _ aj _=>exact P (g▸(lh.r aj:s(x,v)∈G.edgeFinset)) (kW _)⟩}
  obtain⟨e,he⟩:=qx.r g;induction e using jm with|_ ae ag=>
    obtain⟨x,l,ad⟩:=b ae;have a7:0<G.degree x:=by
      obtain⟨w⟩:=l;rw[<-kc];cases hw:w.reverse with
      | nil=>exact dF.r ⟨ag,(dT ..).r (lh.l he)⟩
      | @cons _ z _ ai _=>exact dF.r ⟨z,(dT ..).r ai⟩
    obtain⟨y,a6⟩:=dF.l ((kc G x).s▸a7);have i:=(dT G x y).l a6;set d:=G.e {s(x,y)};have ac:d.degree x<=2:=(by have:d.degree x+1=G.degree x:=oB i;omega);have aa:d.degree y<=3:=(by have:d.degree y+1=G.degree y:=mA i;have:=G._l y;omega);have o:∀v:V,∃w:V,d.aC v w/\d.degree w<=3:=λ v=>by
      by_cases a8:G.aC v x
      {
       obtain⟨p⟩:=a8;let q:=p.toPath;by_cases k:s(x,y)∈q.1.edges
       {
        have a:=oK q.1 k;let q1:=q.1.takeUntil y a;have a5:x∉q1.support:=λ ak=>by
         have af:=q.2.N;rw[<-oI q.1 a,qC,nF]at af;have a4:x∈(q.1.dropUntil y a).support.tail:=(by cases hd:q.1.dropUntil y a with | nil=>exact P rfl i.ne.s | cons _ r=>rw[eI,nE];exact r.end_mem_support);exact af.2.2 x ak x a4 rfl
        exact⟨y,⟨q1.transfer d λ e' j=>by simp only[d,m7,mH,m9];exact⟨iI q1 j,λ t=>a5 (iS q1 (t▸j))⟩⟩,aa⟩}
       {exact⟨x,⟨q.1.transfer d λ e' j=>by simp only[d,m7,mH,m9];exact⟨iI q.1 j,λ t=>k (t▸j)⟩⟩,aE⟩}}
      {obtain⟨w,⟨p⟩,hdw⟩:=b v;exact⟨w,⟨p.transfer d λ e' j=>by simp only[d,m7,mH,m9];exact⟨iI p j,λ t=>a8 ⟨p.takeUntil x (iS p (t▸j))⟩⟩⟩,bF qn hdw⟩}
    obtain⟨c,hc⟩:=ih d.edgeFinset.card (hcard▸qc i) d rfl (bF lg f) o;by_cases ah:d.degree x<=1;· exact s8 i f ah hc
    have a9:d.degree x=2:=aE;have ab:(F d c x∩F d c y).card<=2:=bF (cR mK) (bF (jN d c x) ac)
    by_cases h0:(F d c x∩F d c y).card=0;· exact qs i ac aa hc (li.l h0)
    by_cases h1:(F d c x∩F d c y).card=1;· exact rr i f a9 hc h1
    exact ok i f a9 hc (show(F d c x∩F d c y).card=2 by omega)
end H1Proof
namespace DTreeFast
inductive cM where
  | unk | yes | no
 def cM.isYes:cM->cK|.yes=>true|_=>false
 def cM.isNo:cM->cK|.no=>true|_=>false
 def cM.isUnk:cM->cK|.unk=>true|_=>false
structure bI where
 c0:cM
 c1:cM
 c2:cM
 c3:cM
 c4:cM
 c5:cM
structure fR where
 t0:bI
 t1:bI
 t2:bI
 t3:bI
 t4:bI
 t5:bI
def bI.get(r:bI):Nat->cM
 | 0=>r.c0 | 1=>r.c1 | 2=>r.c2 | 3=>r.c3 | 4=>r.c4 | _=>r.c5
def bI.set(r:bI)(c:Nat)(v:cM):bI:=
 match c with
 | 0=>⟨v,r.c1,r.c2,r.c3,r.c4,r.c5⟩
 | 1=>⟨r.c0,v,r.c2,r.c3,r.c4,r.c5⟩
 | 2=>⟨r.c0,r.c1,v,r.c3,r.c4,r.c5⟩
 | 3=>⟨r.c0,r.c1,r.c2,v,r.c4,r.c5⟩
 | 4=>⟨r.c0,r.c1,r.c2,r.c3,v,r.c5⟩
 | _=>⟨r.c0,r.c1,r.c2,r.c3,r.c4,v⟩
def bI.lC(r:bI):Nat:=
 (match r.c0 with | .yes=>1 | _=>0)+(match r.c1 with | .yes=>1 | _=>0) +
 (match r.c2 with | .yes=>1 | _=>0)+(match r.c3 with | .yes=>1 | _=>0) +
 (match r.c4 with | .yes=>1 | _=>0)+(match r.c5 with | .yes=>1 | _=>0)
def bI.lD(r:bI):Nat:=
 (match r.c0 with | .no=>1 | _=>0)+(match r.c1 with | .no=>1 | _=>0) +
 (match r.c2 with | .no=>1 | _=>0)+(match r.c3 with | .no=>1 | _=>0) +
 (match r.c4 with | .no=>1 | _=>0)+(match r.c5 with | .no=>1 | _=>0)
def bI.kQ(r:bI)(v:cM):bI:=
 ⟨match r.c0 with | .unk=>v | x=>x,
  match r.c1 with | .unk=>v | x=>x,
  match r.c2 with | .unk=>v | x=>x,
  match r.c3 with | .unk=>v | x=>x,
  match r.c4 with | .unk=>v | x=>x,
  match r.c5 with | .unk=>v | x=>x⟩
def fR.bO(s:fR):Nat->bI
 | 0=>s.t0 | 1=>s.t1 | 2=>s.t2 | 3=>s.t3 | 4=>s.t4 | _=>s.t5
def fR.hC(s:fR)(t:Nat)(r:bI):fR:=
 match t with
 | 0=>⟨r,s.t1,s.t2,s.t3,s.t4,s.t5⟩
 | 1=>⟨s.t0,r,s.t2,s.t3,s.t4,s.t5⟩
 | 2=>⟨s.t0,s.t1,r,s.t3,s.t4,s.t5⟩
 | 3=>⟨s.t0,s.t1,s.t2,r,s.t4,s.t5⟩
 | 4=>⟨s.t0,s.t1,s.t2,s.t3,r,s.t5⟩
 | _=>⟨s.t0,s.t1,s.t2,s.t3,s.t4,r⟩
def fR.get(s:fR)(t c:Nat):cM:=(s.bO t).get c
def fR.set(s:fR)(t c:Nat)(v:cM):fR:=s.hC t ((s.bO t).set c v)
inductive gL where
 | nil
 | cons (pi x y:Nat) (tail:gL)
structure eB where
 ss:fR
 eT:gL
 k5:gL
def dU:Nat->Nat
 | 0 | 1 | 2 | 3 | 4=>0
 | 5 | 6 | 7 | 8=>1
 | 9 | 10 | 11=>2
 | 12 | 13=>3
 | _=>4
def dV:Nat->Nat
 | 0=>1 | 1=>2 | 2=>3 | 3=>4 | 4=>5
 | 5=>2 | 6=>3 | 7=>4 | 8=>5
 | 9=>3 | 10=>4 | 11=>5
 | 12=>4 | 13=>5
 | _=>5
def kR(pi a b:Nat):gL->cK
 | .nil=>false
 | .cons p x y t=>
  if aQ p pi then
   if aQ x a then if aQ y b then true else kR pi a b t
   else kR pi a b t
  else kR pi a b t
def fK(l:gL)(pi x y:Nat):cK:=if Nat.ble x y then kR pi x y l else kR pi y x l
def lM(pi x y:Nat):gL->cK
 | .nil=>false
 | .cons p a b t=>
  if aQ p pi then
   if(aQ a x&&!(aQ b y))||(aQ b x&&!(aQ a y)) ||
    (aQ a y&&!(aQ b x))||(aQ b y&&!(aQ a x)) then true
   else lM pi x y t
  else lM pi x y t
def ja(st:eB)(pi x y:Nat):cK:=
 if aQ x y then true
 else if fK st.k5 pi x y then true
 else if lM pi x y st.eT then true
 else
  let a:=dU pi;let b:=dV pi
  let d:=st.ss.bO x
  match d.get a,d.get b with
  | .yes,.yes=>true
  | .no,.no=>true
  | _,_=>
   let c:=st.ss.bO y
   match c.get a,c.get b with
   | .yes,.yes=>true
   | .no,.no=>true
   | _,_=>false
structure cS where
 uv:Nat
 u0:Nat
 u1:Nat
 u2:Nat
 v0:Nat
 v1:Nat
 v2:Nat
def q4(a:Nat):cS:=
 let v2:=mM a 6;let q:=mN a 6
 let v1:=mM q 6;let q:=mN q 6
 let v0:=mM q 6;let q:=mN q 6
 let u2:=mM q 6;let q:=mN q 6
 let u1:=mM q 6;let q:=mN q 6
 let u0:=mM q 6;let uv:=mN q 6
 ⟨uv,u0,u1,u2,v0,v1,v2⟩
def cS.jt(f:cS):cK:=
 Nat.ble f.uv 5&&Nat.ble f.u0 5&&Nat.ble f.u1 5&&Nat.ble f.u2 5&&
 Nat.ble f.v0 5&&Nat.ble f.v1 5&&Nat.ble f.v2 5&&
 !(aQ f.uv f.u0)&&!(aQ f.uv f.u1)&&!(aQ f.uv f.u2)&&
 !(aQ f.u0 f.u1)&&!(aQ f.u0 f.u2)&&!(aQ f.u1 f.u2)&&
 !(aQ f.uv f.v0)&&!(aQ f.uv f.v1)&&!(aQ f.uv f.v2)&&
 !(aQ f.v0 f.v1)&&!(aQ f.v0 f.v2)&&!(aQ f.v1 f.v2)
inductive gD where
 | zero
 | one (x y:Nat)
 | two (x1 y1 x2 y2:Nat)
def gD.beq:gD->gD->cK
 | .zero,.zero=>true
 | .one x y,.one a b=>aQ x a&&aQ y b
 | .two x1 y1 x2 y2,.two a1 b1 a2 b2=>
  aQ x1 a1&&aQ y1 b1&&aQ x2 a2&&aQ y2 b2
 | _,_=>false
def fM(f:cS)(pi:Nat):gD:=
 let a:=dU pi;let b:=dV pi
 let d:=aQ f.u0 a||aQ f.u0 b
 let j:=aQ f.u1 a||aQ f.u1 b
 let g:=aQ f.u2 a||aQ f.u2 b
 let m:=aQ f.v0 a||aQ f.v0 b
 let i:=aQ f.v1 a||aQ f.v1 b
 let k:=aQ f.v2 a||aQ f.v2 b
 if aQ f.uv a||aQ f.uv b then
  let p:=match d,j,g with
   | true,false,false=>0 | false,true,false=>1 | false,false,true=>2 | _,_,_=>9
  let o:=match m,i,k with
   | true,false,false=>3 | false,true,false=>4 | false,false,true=>5 | _,_,_=>9
  if Nat.ble p 5&&Nat.ble o 5 then .one p o else .zero
 else
  let c:=match d,j,g with
   | true,true,false=>(0,1) | true,false,true=>(0,2) | false,true,true=>(1,2) | _,_,_=>(9,9)
  let l:=match m,i,k with
   | true,true,false=>(3,4) | true,false,true=>(3,5) | false,true,true=>(4,5) | _,_,_=>(9,9)
  match Nat.ble c.1 5,Nat.ble l.1 5 with
  | true,true=>.two c.1 c.2 l.1 l.2
  | true,false=>.one c.1 c.2
  | false,true=>.one l.1 l.2
  | false,false=>.zero
def mq(st:eB)(pi:Nat):gD->cK
 | .zero=>true
 | .one x y=>ja st pi x y
 | .two x1 y1 x2 y2=>
  ja st pi x1 y1&&ja st pi x2 y2&&
  (ja st pi x1 x2||ja st pi y1 y2)&&
  (ja st pi x1 y2||ja st pi y1 x2)
def lO(st:eB)(pi:Nat):gD->Nat
 | .zero=>0
 | .one x y=>if fK st.eT pi x y then 1 else 0
 | .two x1 y1 x2 y2=>
  let c1:=if fK st.eT pi x1 y1 then 1 else 0
  let c2:=if fK st.eT pi x2 y2 then 1 else 0
  let s:=jR c1 c2
  if Nat.ble 1 s then s
  else if(fK st.eT pi x1 x2&&fK st.eT pi y1 y2) ||
   (fK st.eT pi x1 y2&&fK st.eT pi y1 x2) then 1 else 0
def ob(st:eB)(pi:Nat)(a:gD):Nat:=
 if mq st pi a then 0
 else match a with
 | .zero=>0
 | .one _ _=>1
 | .two f b c d=>
  let u:=jR (if ja st pi f b then 0 else 1) (if ja st pi c d then 0 else 1)
  if aQ u 0 then 1 else u
def lN(st:eB)(pi:Nat)(c p0:gD):Nat × Nat:=
 if c.beq p0 then(0,0)
 else match c with
 | .one x y=>
  let d:=match p0 with
   | .one a b=>aQ x a&&aQ y b
   | .two a1 b1 a2 b2=>(aQ x a1&&aQ y b1)||(aQ x a2&&aQ y b2)
   | .zero=>false
  if d then(0,0)
  else(if ja st pi x y then 0 else 1,lO st pi p0)
 | _=>(ob st pi c,lO st pi p0)
def mC(st:eB)(f a:cS):Nat->Nat->Nat->cK
 | 0,ub,lb=>Nat.ble (jR ub 1) lb
 | pi+1,ub,lb=>
  let (u,l):=lN st pi (fM f pi) (fM a pi)
  mC st f a pi (jR ub u) (jR lb l)
def pJ(st:eB)(b:cS)(a:Nat):cK:=
 let f:=q4 a
 (st.ss.t0.get f.u0).isNo&&(st.ss.t1.get f.u1).isNo&&(st.ss.t2.get f.u2).isNo&&
 (st.ss.t3.get f.v0).isNo&&(st.ss.t4.get f.v1).isNo&&(st.ss.t5.get f.v2).isNo&&
 f.jt&&
 mC st f b 15 0 0
def o9(st:eB):cK:=
 let a:=
  st.ss.t1.c0.isYes&&st.ss.t1.c2.isYes&&st.ss.t1.c5.isYes&&
  st.ss.t0.c4.isYes&&st.ss.t2.c1.isYes&&
  (st.ss.t0.c0.isYes||st.ss.t2.c0.isYes)&&
  (st.ss.t0.c2.isYes||st.ss.t2.c2.isYes)&&
  (st.ss.t0.c3.isYes||st.ss.t2.c3.isYes)&&
  (st.ss.t0.c5.isYes||st.ss.t2.c5.isYes)
 let b:=
  st.ss.t4.c0.isYes&&st.ss.t4.c1.isYes&&st.ss.t4.c4.isYes&&
  st.ss.t3.c5.isYes&&st.ss.t5.c2.isYes&&
  (st.ss.t3.c0.isYes||st.ss.t5.c0.isYes)&&
  (st.ss.t3.c1.isYes||st.ss.t5.c1.isYes)&&
  (st.ss.t3.c3.isYes||st.ss.t5.c3.isYes)&&
  (st.ss.t3.c4.isYes||st.ss.t5.c4.isYes)
 a||b
inductive fC where
 | leaf (code:Nat)
 | c112
 | xOver (t c:Nat)
 | xCnt (t:Nat)
 | xMOut (pi x y:Nat)
 | xMDeg (pi x y v:Nat)
 | xMMat (pi x y x2 y2:Nat)
 | cs (t:Nat) (k:fC)
 | dm (pi x y v c:Nat) (isYes:cK) (k:fC)
 | splitS (t c:Nat) (yes no:fC)
 | splitM (pi x y:Nat) (yes no:fC)
def eH(f:cS)(st:eB):fC->cK
 | .leaf code=>pJ st f code
 | .c112=>o9 st
 | .xOver _ _=>false
 | .xCnt t=>
  let r:=st.ss.bO t
  Nat.ble 4 r.lC||Nat.ble 4 r.lD
 | .xMOut d x y=>fK st.eT d x y&&fK st.k5 d x y
 | .xMDeg d x y v=>
  if fK st.eT d x y&&(aQ v x||aQ v y) then
   let g:=st.ss.bO v
   match g.get (dU d),g.get (dV d) with
   | .yes,.yes=>true | .no,.no=>true | _,_=>false
  else false
 | .xMMat d x y j l=>
  let p:=if Nat.ble x y then x else y
  let q:=if Nat.ble x y then y else x
  let u:=if Nat.ble j l then j else l
  let s:=if Nat.ble j l then l else j
  fK st.eT d x y&&fK st.eT d j l&&
  !(aQ p u&&aQ q s)&&
  (aQ x j||aQ x l||aQ y j||aQ y l)
 | .cs t k=>
  let r:=st.ss.bO t
  if aQ r.lC 3 then eH f {st with ss:=st.ss.hC t (r.kQ .no)} k
  else if aQ r.lD 3 then eH f {st with ss:=st.ss.hC t (r.kQ .yes)} k
  else false
 | .dm d x y v c isYes k=>
  if fK st.eT d x y&&(aQ v x||aQ v y) then
   let a:=dU d;let b:=dV d
   let g:=st.ss.bO v
   let i:=
    if aQ c a then(if isYes then(g.get b).isNo else(g.get b).isYes)
    else if aQ c b then(if isYes then(g.get a).isNo else(g.get a).isYes)
    else false
   if i then
    match g.get c,isYes with
    | .no,true=>true
    | .yes,false=>true
    | _,true=>eH f {st with ss:=st.ss.hC v (g.set c .yes)} k
    | _,false=>eH f {st with ss:=st.ss.hC v (g.set c .no)} k
   else false
  else false
 | .splitS t c o m=>
  let rt:=st.ss.bO t
  match rt.get c with
  | .no=>eH f st m
  | .yes=>eH f st o
  | .unk=>
   eH f {st with ss:=st.ss.hC t (rt.set c .yes)} o&&
   eH f {st with ss:=st.ss.hC t (rt.set c .no)} m
 | .splitM d x y o m=>
  let a:=if Nat.ble x y then x else y
  let b:=if Nat.ble x y then y else x
  eH f {st with eT:=.cons d a b st.eT} o&&
  eH f {st with k5:=.cons d a b st.k5} m
end DTreeFast
namespace H1Proof
open SimpleGraph Finset DTreeFast
section CycleCount
variable {V:Type} [cL V] [bW V]
def cG(H:Z V)[aB H.A](K:H._C):Prop:=∀v:V,H.connectedComponentMk v=K->H.degree v=2
noncomputable def gC(H:Z V)[aB H.A]:ℕ:=
 letI:cL H._C:=Fintype.ofFinite _
 letI:DecidablePred (cG H):=Classical.decPred _
 (Finset.univ.filter (cG H)).card
omit [bW V] in
lemma rL{b a:Z V}[aB b.A][aB a.A](h:b=a):gC b=gC a:=by subst h;unfold gC;convert rfl
omit [bW V] in
lemma oC{H:Z V}[aB H.A]{K:H._C}(a:cG H K):0<gC H:=by unfold gC;let _:cL H._C:=Fintype.ofFinite _;let _:DecidablePred (cG H):=Classical.decPred _;exact dF.r ⟨K,cP.r ⟨dK _,a⟩⟩
lemma pK{H:Z V}[aB H.A]{x:V}{p:H.Walk x x}(hp:p.IsCycle){v:V}(hv:v∈p.support):∃b c:V,b≠c/\H.A v b/\H.A v c/\b∈p.support/\c∈p.support:=by
 have w:=hp.rotate hv;set q:=p.rotate v hv;have g:q.IsCycle:=w;have k:3<=q.length:=g.three_le_length;have d:∀z,z∈q.support↔z∈p.support:=λ z=>Walk.mem_support_rotate_iff p v hv;cases hq:q with
 | nil=>rw[hq]at k;simp at k
 | @cons _ b _ r f=>
  have a5:q.reverse.IsCycle:=g.reverse;cases hqr:q.reverse with
  | nil=>
   have:=aU Walk.length hqr;simp only[qE,Walk.length_nil]at this;omega
  | @cons _ c _ t a8=>
   have i:b∈p.support:=(d b).l (by rw[hq];simp[kD]);have j:c∈p.support:=(d c).l (by
    rw[<-m8,<-oH,hqr];simp[kD])
   have y:b≠c:=by
    intro a6;subst a6;have a4:q.edges.Nodup:=g.edges_nodup;have a7:2<=f.length:=(by have:=aU Walk.length hq;simp only[Walk.length_cons]at this;omega);have m:s(v,b)∈f.edges:=by
     have a:q.reverse.edges.head?=some s(v,b):=(by rw[hqr];rfl);have l:q.reverse.edges=f.edges.reverse++[s(v,b)]:=(by rw[mJ,hq,eQ,List.reverse_cons]);rw[l]at a;have o:f.edges.reverse≠[]:=(by intro u;have:=aU List.length u;rw[List.length_reverse,Walk.length_edges,List.length_nil]at this;omega);cases hrevl:f.edges.reverse with
     | nil=>exact P hrevl o
     | cons e es=>
      rw[hrevl,List.cons_append]at a;simp only[List.head?_cons,nG]at a;have:e∈f.edges.reverse:=(by rw[hrevl];exact kd ..);rwa[m8,a]at this
    rw[hq,eQ,eZ]at a4;exact a4.1 m
   exact⟨b,c,y,r,t,i,j⟩
lemma pN{H:Z V}[aB H.A](eA:∀v,H.degree v<=2):gC H=0↔∀x(p:H.Walk x x),¬ p.IsCycle:=by
 constructor
 {
  intro h0 x p hp;have hK:cG H (H.connectedComponentMk x):=by
   have l:∀v∈p.support,H.degree v=2:=by
    intro v hv;obtain⟨f,g,ag,al,an,_,_⟩:=pK hp hv;have ai:({f,g}:aA V)⊆H.neighborFinset v:=(by intro z hz;simp only[aV,aO]at hz;rcases hz with rfl|rfl<;>exact(H.aK v _).r ‹_›);have b9:=cR ai;rw[eD ag,aR]at b9;have:=eA v;omega
   have af:∀v∈p.support,∀w,H.A v w->w∈p.support:=by
    intro v hv w bb;obtain⟨f,g,ag,al,an,bc,bj⟩:=pK hp hv;have ai:({f,g}:aA V)⊆H.neighborFinset v:=(by intro z hz;simp only[aV,aO]at hz;rcases hz with rfl|rfl<;>exact(H.aK v _).r ‹_›);have ab:({f,g}:aA V)=H.neighborFinset v:=cU ai (by rw[eD ag,aR,l v hv])
    have a9:w∈({f,g}:aA V):=ab▸(H.aK v w).r bb;simp only[aV,aO]at a9;rcases a9 with rfl|rfl<;>assumption
   intro v hv;have hr:H.aC x v:=hW hv.s;obtain⟨q⟩:=hr;have ah:v∈p.support:=by
    have b3:∀{a b:V}(w:H.Walk a b),a∈p.support->b∈p.support:=by
      intro a b w;induction w with
      | nil=>exact id
      | cons ba _ ih=>intro ha;exact ih (af _ ha _ ba)
    exact b3 q p.start_mem_support
   exact l v ah
  have:=oC hK;omega};{
  intro bk;by_contra bd;have ar:0<gC H:=qF bd;unfold gC at ar;let _:cL H._C:=Fintype.ofFinite _;let _:DecidablePred (cG H):=Classical.decPred _;obtain⟨K,bf⟩:=dF.l ar;have hK:cG H K:=(cP.l bf).2;obtain⟨x,hx⟩:=K.r;have ae:∃n:ℕ,(∃(y:V)(p:H.Walk x y),p.IsPath/\p.length=n)/\
    ∀m>n,¬ ∃(y:V)(p:H.Walk x y),p.IsPath/\p.length=m:=by
   have bh:∀(y:V)(p:H.Walk x y),p.IsPath->p.length<=Fintype.card V:=(by intro y p hp;have aa:=hp.N.length_le_card;rw[Walk.length_support]at aa;omega);classical
   let S:aA ℕ:=(Finset.range (Fintype.card V+1)).filter (λ n=>∃(y:V)(p:H.Walk x y),p.IsPath/\p.length=n)
   have aq:S.Nonempty:=⟨0,cP.r ⟨oL.r (Nat.succ_pos _),
    ⟨x,Walk.nil,Walk.IsPath.nil,rfl⟩⟩⟩
   refine⟨S.max' aq,(cP.l (Finset.max'_mem S aq)).2,?_⟩;intro m hm ⟨y,p,hp,aa⟩;have b8:m<=Fintype.card V:=aa▸bh y p hp;have aj:m∈S:=cP.r ⟨oL.r aE,⟨y,p,hp,aa⟩⟩;have:=Finset.le_max' S m aj;omega
  obtain⟨n,⟨y,p,hp,a6⟩,hmax⟩:=ae;have be:H.degree y=2:=hK y (by rw[<-hx];exact dX ⟨p.reverse⟩);rw[<-aR]at be;obtain⟨f,a4,g,a5,ag⟩:=oJ.l (by omega:1<(H.neighborFinset y).card);have s:H.A y f:=(H.aK y f).l a4;have ao:H.A y g:=(H.aK y g).l a5;have am:0<n:=by
   by_contra h0;push Not at h0;have jg:n=0:=aE;cases p with
   | nil=>
    exact hmax 1 aE ⟨f,Walk.cons s Walk.nil,
      Walk.IsPath.cons Walk.IsPath.nil (by simp[s.ne]),rfl⟩
   | cons _ _=>simp[jg]at a6
  have t:0<p.reverse.length:=by rw[qE,a6];exact am
  cases hpr:p.reverse with
  | nil=>rw[hpr]at t;simp at t
  | @cons _ au _ b5 q=>
   have aw:∃z,H.A y z/\z≠au:=(by by_cases h1:f≠au;{exact⟨f,s,h1⟩};{push Not at h1;exact⟨g,ao,λ h2=>ag (h1.t h2.s)⟩});obtain⟨z,a7,ak⟩:=aw;have j:z∈p.support:=by
    by_contra b4;have a8:(p.append (Walk.cons a7 Walk.nil)).IsPath:=(by rw[Walk.isPath_def,qC];simp only[eI,oF,nE,nF];refine⟨hp.N,List.nodup_singleton z,?_⟩;intro a ha b hb;simp only[kV]at hb;subst hb;exact λ ab=>b4 (ab▸ha));have ad:(p.append (Walk.cons a7 Walk.nil)).length=n+1:=(by rw[Walk.length_append,a6];rfl);exact hmax (n+1) aE ⟨z,p.append (Walk.cons a7 Walk.nil),a8,ad⟩
   set r:=p.dropUntil z j;have i:r.IsPath:=hp.dropUntil j;have k:2<=r.length:=by
    have b7:r.length≠0:=λ h0=>a7.ne (su h0).s;have b6:r.length≠1:=by
      intro h1;have ay:=oI p j;have d:p.reverse=r.reverse.append (p.takeUntil z j).reverse:=by
        conv_lhs=>rw[<-ay]
        exact Walk.reverse_append ..
      cases c:r with
      | nil=>rw[c]at h1;simp at h1
      | @cons _ u _ bg r'=>
        cases hr'_eq:r' with
        | cons _ _=>rw[c,hr'_eq]at h1;simp at h1
        | nil=>
          rw[c,hr'_eq]at d;simp only[Walk.reverse_cons,Walk.reverse_nil,Walk.nil_append,Walk.cons_append]at d;rw[hpr]at d;have o:=aU (λ w=>w.support.tail.head?) d;simp only[eI,nE]at o;rw[<-Walk.cons_tail_support q,<-Walk.cons_tail_support (p.takeUntil z j).reverse]at o;simp only[List.head?_cons,nG]at o;exact ak o.s
    omega
   have b0:(Walk.cons a7 r).IsCycle:=by
    rw[oM];refine⟨?_,by simp,?_⟩
    {
     rw[Walk.isTrail_def,eQ,eZ];refine⟨?_,i.edges_nodup⟩;intro av;cases c:r with
     | nil=>rw[c]at k;simp at k
     | @cons _ u _ bg r'=>
       rw[c,eQ,dW]at av;rcases av with ab|ax
       {
        rw[bY]at ab;rcases ab with⟨h1,_⟩|⟨h1,_⟩;{exact a7.ne h1};{
         subst h1;have ac:=i.N;rw[c,eI,eZ]at ac;cases hr'_eq:r' with
         | nil=>rw[c,hr'_eq]at k;simp at k
         | cons _ bi=>
           rw[hr'_eq,eI,eZ]at ac;exact ac.2.1 (Walk.end_mem_support bi)}};{
        have az:z∈r'.support:=oK r' ax;have ac:=i.N;rw[c,eI,eZ]at ac;exact ac.1 az}}
    {simp only[eI,nE];exact i.N}
   exact bk y (Walk.cons a7 r) b0}
def aW(pi:dD):B × B:=
 match pi.1 with
 | 0=>(0,1) | 1=>(0,2) | 2=>(0,3) | 3=>(0,4) | 4=>(0,5)
 | 5=>(1,2) | 6=>(1,3) | 7=>(1,4) | 8=>(1,5)
 | 9=>(2,3) | 10=>(2,4) | 11=>(2,5)
 | 12=>(3,4) | 13=>(3,5)
 | _=>(4,5)
lemma jL(pi:dD):(aW pi).1<(aW pi).2:=by fin_cases pi<;>decide
lemma nd(pi:dD):(aW pi).1.val=dU pi.1/\(aW pi).2.val=dV pi.1:=by fin_cases pi<;>exact⟨rfl,rfl⟩
lemma lW{a b:B}(c:a<b):∃pi:dD,aW pi=(a,b):=by
 fin_cases a<;>fin_cases b<;>simp_all<;>first
  | exact⟨0,rfl⟩ | exact⟨1,rfl⟩ | exact⟨2,rfl⟩ | exact⟨3,rfl⟩ | exact⟨4,rfl⟩
  | exact⟨5,rfl⟩ | exact⟨6,rfl⟩ | exact⟨7,rfl⟩ | exact⟨8,rfl⟩
  | exact⟨9,rfl⟩ | exact⟨10,rfl⟩ | exact⟨11,rfl⟩
  | exact⟨12,rfl⟩ | exact⟨13,rfl⟩ | exact⟨14,rfl⟩
lemma ro:gT aW:=by intro i j h;fin_cases i<;>fin_cases j<;>simp[aW]at h ⊢
noncomputable def bT(G:Z V)[aB G.A](c:Y V->B):ℕ:=∑ pi:dD,gC (X G c (aW pi).1 (aW pi).2)
lemma ko{G:Z V}[aB G.A]{c:Y V->B}(hc:aD G c):bT G c=0↔bA G c:=by
 unfold bT;rw[nH];constructor
 {
  intro h0 x p m;by_contra am;push Not at am;have ag:(p.edges.map c).toFinset.card<=2:=aE;have ae:(p.edges.map c).toFinset.Nonempty:=by
   cases hp_eq:p with
   | nil=>exact P hp_eq m.ne_nil
   | @cons _ y _ t _=>exact⟨c s(x,y),fT.r (by rw[eQ];simp)⟩
  have a4:∃b f:B,b<f/\∀e∈p.edges,c e=b\/c e=f:=by
   have a:(p.edges.map c).toFinset.card=1\/(p.edges.map c).toFinset.card=2:=(by have:=dF.r ae;omega);rcases a with h1|h2
   {
    obtain⟨b,a8⟩:=jQ.l h1;cases hp_eq:p with
    | nil=>exact P hp_eq m.ne_nil
    | @cons _ y _ t p1=>
      cases hp1_eq:p1 with
      | nil=>
       have:=m.three_le_length;rw[hp_eq,hp1_eq]at this;simp at this
      | @cons _ z _ ah p2=>
       have ac:x≠z:=(by intro h;subst h;have a6:=m.edges_nodup;rw[hp_eq,hp1_eq,eQ,eQ,eZ]at a6;exact a6.1 (by simp[aJ]));have aj:c s(x,y)=b:=aO.l (a8▸fT.r (by rw[hp_eq];simp));have af:c s(y,z)=b:=aO.l (a8▸fT.r (by rw[hp_eq,hp1_eq];simp));exact P (by rw[aJ];exact aj.t af.s) (hc y x z t.s ah ac)};{
    obtain⟨b,f,q,g⟩:=jC.l h2;rcases lt_or_gt_of_ne q with d|w;{refine⟨b,f,d,λ e k=>?_⟩;have hm:c e∈({b,f}:aA B):=g▸fT.r (hT.r ⟨e,k,rfl⟩);simpa using hm};{
     refine⟨f,b,w,λ e k=>?_⟩;have hm:c e∈({b,f}:aA B):=g▸fT.r (hT.r ⟨e,k,rfl⟩);simpa[or_comm] using hm}}
  obtain⟨b,f,d,o⟩:=a4;obtain⟨j,ad⟩:=lW d;have l:=h0 j (dK j);rw[ad]at l;have ak:=(pN (fE hc b f)).l l;have a5:∀e∈p.edges,e∈(X G c b f).edgeSet:=by
   intro e k;have hg:=iI p k;have aa:=o e k;induction e using jm with
   | _ u v=>exact⟨hg,aa⟩
  exact ak x (p.transfer (X G c b f) a5) (m.transfer a5)};{
  intro r j _;rw[pN (fE hc (aW j).1 (aW j).2)];intro x p m;have i:X G c (aW j).1 (aW j).2<=G:=rH G c _ _;have ai:(p.mapLe i).IsCycle:=m.mapLe i;have h3:=r x (p.mapLe i) ai;have ab:((p.mapLe i).edges.map c).toFinset⊆{(aW j).1,(aW j).2}:=by
   intro γ a9;rw[fT,hT]at a9;obtain⟨e,k,rfl⟩:=a9;simp only[Walk.mapLe,nJ,hT]at k;obtain⟨e',al,rfl⟩:=k;have a7:=iI p al;induction e' using jm with
   | _ u v=>
     simp only[aV,aO];exact a7.2
  have an:=(cR ab).t (jl);omega}
omit [bW V] in
lemma n9(G:Z V)[aB G.A](c:Y V->B)(g:bN B):bT G (bP g c)=bT G c:=by
 let d:dD->dD:=λ k=>
   let a:=g (aW k).1;let b:=g (aW k).2;if h:a<b then(lW h).choose
   else(lW (lt_of_le_of_ne (not_lt.l h) (λ u=>(jL k).ne (g.i u.s)))).choose
 have f:∀k:dD,({(aW (d k)).1,(aW (d k)).2}:aA B) =
     {g (aW k).1,g (aW k).2}:=by
   intro k;dsimp only[d];split_ifs with h;{have l:=(lW h).choose_spec;rw[l]};{
    have z:g (aW k).2<g (aW k).1:=lt_of_le_of_ne (not_lt.l h) (λ u=>(jL k).ne (g.i u.s))
    have l:=(lW z).choose_spec;rw[l,eP]}
 have m:gT d:=by
   intro i j a6;have h1:({g (aW i).1,g (aW i).2}:aA B)={g (aW j).1,g (aW j).2}:=(by rw[<-f i,<-f j,a6]);have h2:({(aW i).1,(aW i).2}:aA B)={(aW j).1,(aW j).2}:=by
     ext x;constructor<;>intro hx
     {
      have:g x∈({g (aW j).1,g (aW j).2}:aA B):=(by rw[<-h1];simp only[aV,aO]at hx ⊢;rcases hx with rfl|rfl<;>simp);simp only[aV,aO]at this ⊢;rcases this with h|h<;>[left;right]<;>exact g.i h};{
      have:g x∈({g (aW i).1,g (aW i).2}:aA B):=(by rw[h1];simp only[aV,aO]at hx ⊢;rcases hx with rfl|rfl<;>simp);simp only[aV,aO]at this ⊢;rcases this with h|h<;>[left;right]<;>exact g.i h}
   have hi:=jL i;have hj:=jL j;have q:(aW i).1∈({(aW j).1,(aW j).2}:aA B):=(by rw[<-h2];simp);have r:(aW i).2∈({(aW j).1,(aW j).2}:aA B):=(by rw[<-h2];simp);simp only[aV,aO]at q r;apply ro;rcases q with o|o<;>rcases r with p|p
   {exfalso;exact hi.ne (o.t p.s)};{exact Prod.ext o p};{exfalso;rw[o,p]at hi;exact lt_asymm hi hj};{exfalso;exact hi.ne (o.t p.s)}
 let a4:bN (dD):=Equiv.ofBijective d ((Finite.injective_iff_bijective).l m);unfold bT;rw[<-Equiv.sum_comp a4];apply qG rfl;intro k _;apply rL;ext x y;simp only[X,bP];constructor<;>rintro⟨a5,t⟩<;>refine⟨a5,?_⟩
 {
  have hm:g (c s(x,y))∈({g (aW k).1,g (aW k).2}:aA B):=by rw[<-f k];simp only[aV,aO];exact t
  simp only[aV,aO]at hm;rcases hm with h|h<;>[left;right]<;>exact g.i h};{
  have hm:g (c s(x,y))∈({(aW (d k)).1,(aW (d k)).2}:aA B):=by rw[f k];simp only[aV,aO];rcases t with h|h<;>[left;right]<;>exact aU g h
  have w:a4 k=d k:=rfl;rw[w];simpa only[aV,aO] using hm}
end CycleCount
end H1Proof
namespace DTreeFast
open SimpleGraph Finset H1Proof
structure gK where
 S:B->aA B
 M:dD->B->B->Prop
 jh:∀t,(S t).card=3
 pf:∀pi x,¬ M pi x x
 jJ:∀pi x y,M pi x y->M pi y x
 n7:∀pi x y z,M pi x y->M pi x z->y=z
 n3:∀pi x y,M pi x y->((aW pi).1∈S x↔(aW pi).2∉S x)/\((aW pi).1∈S y↔(aW pi).2∉S y)
def iQ(m:gK)(p a b:Nat):Prop:=∃(c:p<15)(ha:a<6)(hb:b<6),m.M ⟨p,c⟩ ⟨a,ha⟩ ⟨b,hb⟩
lemma nv{m:gK}{p a b:Nat}(h:iQ m p a b):iQ m p b a:=let ⟨d,f,g,c⟩:=h;⟨d,g,f,m.jJ _ _ _ c⟩
lemma qi(m:gK)(pi:dD)(x y:B):iQ m pi.1 x.1 y.1↔m.M pi x y:=⟨λ⟨_,_,_,a⟩=>a,λ a=>⟨pi.2,x.2,y.2,a⟩⟩
def cM.hJ(p:Prop):cM->Prop
 | .unk=>True | .yes=>p | .no=>¬ p
def bI.dY(R:aA B)(r:bI):Prop:=∀c:B,(r.get c.1).hJ (c∈R)
def gL.kl(q:Nat->Nat->Nat->Prop):gL->Prop
 | .nil=>True | .cons p a b t=>q p a b/\t.kl q
def eB.dY(m:gK)(st:eB):Prop:=(∀t:B,(st.ss.bO t.1).dY (m.S t))/\st.eT.kl (iQ m)/\st.k5.kl (λ p a b=>¬ iQ m p a b)
def fC.wf:fC->cK
 | .xCnt t=>Nat.ble t 5
 | .cs t k=>Nat.ble t 5&&k.wf
 | .dm _ _ _ _ _ _ k=>k.wf
 | .splitS t c ky kn=>Nat.ble t 5&&Nat.ble c 5&&ky.wf&&kn.wf
 | .splitM _ _ _ ky kn=>ky.wf&&kn.wf
 | _=>true
lemma bI.ph(r:bI):r.lC=(Finset.univ.filter λ c:B=>(r.get c.1).isYes=true).card:=by rcases r with⟨c0,c1,c2,c3,c4,c5⟩;cases c0<;>cases c1<;>cases c2<;>cases c3<;>cases c4<;>cases c5<;>rfl
lemma bI.po(r:bI):r.lD=(Finset.univ.filter λ c:B=>(r.get c.1).isNo=true).card:=by rcases r with⟨c0,c1,c2,c3,c4,c5⟩;cases c0<;>cases c1<;>cases c2<;>cases c3<;>cases c4<;>cases c5<;>rfl
private lemma bI.py{R:aA B}{r:bI}(a:r.dY R):(Finset.univ.filter λ c:B=>(r.get c.1).isYes=true)⊆R:=λ c b=>by have f:=(cP.l b).2;have d:=a c;cases h:r.get c.1<;>simp_all [cM.isYes,cM.hJ]
private lemma bI.pb{R:aA B}{r:bI}(a:r.dY R):(Finset.univ.filter λ c:B=>(r.get c.1).isNo=true)⊆Finset.univ \ R:=λ c b=>by
 have f:=(cP.l b).2;have d:=a c;refine bZ.r ⟨dK _,?_⟩
 cases h:r.get c.1<;>simp_all [cM.isNo,cM.hJ]
lemma bI.qX{R:aA B}{r:bI}(b:r.dY R)(a:R.card=3):r.lC<=3:=by rw[r.ph,<-a];exact cR (bI.py b)
lemma bI.rg{R:aA B}{r:bI}(b:r.dY R)(a:R.card=3):r.lD<=3:=by rw[r.po];have:=cR (bI.pb b);rw[mO (jn R),iK,jS,a]at this;exact this
lemma bI.qZ{R:aA B}{r:bI}(f:r.dY R)(a:R.card=3)(h3:r.lC=3):(r.kQ .no).dY R:=λ c=>by
 have d:=cU (bI.py f) (by rw[<-r.ph,h3,a])
 rw[show(r.kQ .no).get c.1=match r.get c.1 with | .unk=>.no | x=>x by fin_cases c<;>rfl]
 have g:=f c;cases h:r.get c.1<;>try simpa[h,cM.hJ] using g
 exact λ b=>by rw[<-d,cP]at b;simp[h,cM.isYes]at b
lemma bI.r9{R:aA B}{r:bI}(g:r.dY R)(a:R.card=3)(h3:r.lD=3):(r.kQ .yes).dY R:=λ c=>by
 have d:=cU (bI.pb g) (by rw[<-r.po,h3,mO (jn R),iK,jS,a])
 rw[show(r.kQ .yes).get c.1=match r.get c.1 with | .unk=>.yes | x=>x by fin_cases c<;>rfl]
 have i:=g c;cases h:r.get c.1<;>try simpa[h,cM.hJ] using i
 by_contra b;have f:c∈Finset.univ \ R:=bZ.r ⟨dK _,b⟩
 rw[<-d,cP]at f;simp[h,cM.isNo]at f
lemma bI.nZ{R:aA B}{r:bI}{c:Nat}{v:cM}(i:r.dY R)(b:c<6)(g:v.hJ (⟨c,b⟩∈R)):(r.set c v).dY R:=λ d=>by
 by_cases a:d.1=c
 {
  have f:d=⟨c,b⟩:=aT a
  rw[show(r.set c v).get d.1=v by rw[<-a];fin_cases d<;>rfl,f];exact g};{
  rw[show(r.set c v).get d.1=r.get d.1 by rcases(by omega:c=0\/c=1\/c=2\/c=3\/c=4\/c=5) with rfl|rfl|rfl|rfl|rfl|rfl<;>fin_cases d<;>simp_all [bI.set,bI.get]]
  exact i d}
lemma fR.md{m:gK}{s:fR}{t:Nat}{r:bI}(f:∀u:B,(s.bO u.1).dY (m.S u))(b:t<6)(d:r.dY (m.S ⟨t,b⟩)):∀u:B,((s.hC t r).bO u.1).dY (m.S u):=λ u=>by
 by_cases a:u.1=t
 {
  have c:u=⟨t,b⟩:=aT a
  rw[show(s.hC t r).bO u.1=r by rw[<-a];fin_cases u<;>rfl,c];exact d};{
  rw[show(s.hC t r).bO u.1=s.bO u.1 by rcases(by omega:t=0\/t=1\/t=2\/t=3\/t=4\/t=5) with rfl|rfl|rfl|rfl|rfl|rfl<;>fin_cases u<;>simp_all [fR.hC,fR.bO]]
  exact f u}
lemma nw{c:Nat->Nat->Nat->Prop}{l:gL}{pi a b:Nat}(d:l.kl c)(h:kR pi a b l=true):c pi a b:=by
 induction l with
 | nil=>simp[kR]at h
 | cons p x y t f=>
  simp only[kR]at h;split_ifs at h with h1 h2 h3;{rw[<-gB h1,<-gB h2,<-gB h3];exact d.1}
  all_goals exact f d.2 h
lemma j7{m:gK}{l:gL}{pi x y:Nat}(a:l.kl (iQ m))(h:fK l pi x y=true):iQ m pi x y:=by simp only[fK]at h;split_ifs at h;exact nw a h;exact nv (nw a h)
lemma pM{m:gK}{l:gL}{pi x y:Nat}(c:l.kl (λ p a b=>¬ iQ m p a b))(h:fK l pi x y=true):¬ iQ m pi x y:=by simp only[fK]at h;split_ifs at h;exact nw c h;exact λ d=>nw c h (nv d)
lemma rK{m:gK}{l:gL}{pi x y:Nat}(q:l.kl (iQ m))(h:lM pi x y l=true):¬ iQ m pi x y:=by
 induction l with
 | nil=>simp[lM]at h
 | cons p a b t z=>
  simp only[lM]at h;split_ifs at h with hp hc
  {
   have j:=gB hp;subst j;rintro⟨_,r,s,c⟩;rcases q.1 with⟨d,w,u,f⟩;have k:∀{u1 u2 v1 v2:B},m.M ⟨p,d⟩ u1 u2->m.M ⟨p,d⟩ v1 v2->aQ u1.1 v1.1=true->aQ u2.1 v2.1=false->False:=λ{u1 u2 v1 v2} g i heq hne=>by have o:u1=v1:=aT (gB heq);have:=aU Fin.val (m.n7 ⟨p,d⟩ v1 u2 v2 (o▸g) i);rw[this]at hne;simp at hne
   simp only[cZ,bL,jT]at hc;rcases hc with(((⟨g,i⟩|⟨g,i⟩)|⟨g,i⟩)|⟨g,i⟩);{exact k f c g i};{exact k (m.jJ _ _ _ f) c g i};{exact k f (m.jJ _ _ _ c) g i};{exact k (m.jJ _ _ _ f) (m.jJ _ _ _ c) g i}}
  all_goals exact z q.2 h
lemma jy{m:gK}{st:eB}{pi:dD}{x y:B}(a:st.dY m)(h:ja st pi.1 x.1 y.1=true):¬ m.M pi x y:=by
 simp only[ja]at h;split_ifs at h with hxy hout hconf;{rw[aT (gB hxy)];exact m.pf pi y};{exact λ g=>pM a.2.2 hout ((qi m pi x y).r g)};{exact λ g=>rK a.2.1 hconf ((qi m pi x y).r g)};{
  intro g;have eA:=m.n3 pi x y g;obtain⟨i,j⟩:=nd pi;have b:=a.1 x (aW pi).1;have f:=a.1 x (aW pi).2;have c:=a.1 y (aW pi).1;have d:=a.1 y (aW pi).2;rw[i]at b c;rw[j]at f d;cases h1:(st.ss.bO x.1).get (dU pi.1)<;>cases h2:(st.ss.bO x.1).get (dV pi.1)<;>
  simp only[h1,h2]at h b f
  all_goals try (exact P f (eA.1.l b))
  all_goals try (exact b (eA.1.r f))
  all_goals (
   cases h3:(st.ss.bO y.1).get (dU pi.1)<;>cases h4:(st.ss.bO y.1).get (dV pi.1)<;>
   simp only[h3,h4]at h c d
   all_goals try contradiction
   all_goals try (exact P d (eA.2.l c))
   all_goals try (exact c (eA.2.r d)))}
def gD.lz:gD->Prop
 | .zero=>True | .one x y=>x<6/\y<6 | .two x1 y1 x2 y2=>x1<6/\y1<6/\x2<6/\y2<6
lemma pR(f:cS)(pi:Nat):(fM f pi).lz:=by
 unfold fM;dsimp only;split_ifs with h1 h2
 {
  exact⟨by have:=kE (bL _ _ |>.l h2).1;omega,
   by have:=kE (bL _ _ |>.l h2).2;omega⟩}
 {trivial};{
  cases (aQ f.u0 (dU pi)||aQ f.u0 (dV pi))<;>
  cases (aQ f.u1 (dU pi)||aQ f.u1 (dV pi))<;>
  cases (aQ f.u2 (dU pi)||aQ f.u2 (dV pi))<;>
  cases (aQ f.v0 (dU pi)||aQ f.v0 (dV pi))<;>
  cases (aQ f.v1 (dU pi)||aQ f.v1 (dV pi))<;>
  cases (aQ f.v2 (dU pi)||aQ f.v2 (dV pi))<;>simp[gD.lz]}
open Classical in
noncomputable def cJ(g:gD)(a:B->B->Prop):ℕ:=
 match g with
 | .zero=>0
 | .one x y=>if hx:x<6 then if hy:y<6 then if a ⟨x,hx⟩ ⟨y,hy⟩ then 1 else 0 else 0 else 0
 | .two f b c d=>
  if h1:f<6 then if h2:b<6 then if h3:c<6 then if h4:d<6 then
   let a1:B:=⟨f,h1⟩;let b1:B:=⟨b,h2⟩;let a2:B:=⟨c,h3⟩;let b2:B:=⟨d,h4⟩
   if a a1 b1/\a a2 b2 then 2 else if a a1 b1\/a a2 b2\/(a a1 a2/\a b1 b2)\/(a a1 b2/\a b1 a2) then 1 else 0
  else 0 else 0 else 0 else 0
lemma sj{m:gK}{st:eB}{pi:dD}{c:gD}(a:st.dY m)(h:mq st pi.1 c=true):cJ c (m.M pi)=0:=by
 cases c with
 | zero=>rfl
 | one x y=>simp only[cJ];split_ifs with hx hy hm;exact P hm (jy a (by simpa[mq] using h));all_goals rfl
 | two r o p q=>
  simp only[cJ];split_ifs with h1 h2 h3 h4 hboth hany;{simp only[mq,bL]at h;exact P hboth.1 (jy a h.1.1.1)};{
   simp only[mq,bL,cZ]at h;rcases hany with l|g|⟨d,k⟩|⟨f,i⟩;{exact P l (jy a h.1.1.1)};{exact P g (jy a h.1.1.2)};{exact h.1.2.e (λ b=>P d (jy a b)) (λ j=>P k (jy a j))};{exact h.2.e (λ b=>P f (jy a b)) (λ j=>P i (jy a j))}}
  all_goals rfl
lemma sf{m:gK}{st:eB}{pi:dD}{o:gD}(a:st.dY m)(k:o.lz):lO st pi.1 o<=cJ o (m.M pi):=by
 cases o with
 | zero=>simp[lO,cJ]
 | one x y=>
  rcases k with⟨u,t⟩;simp only[lO,cJ,u,t,↓reduceDIte];split_ifs with hm hM;exact le_rfl;exact P (j7 a.2.1 hm).2.2.2 hM;all_goals omega
 | two j f g i=>
  rcases k with⟨q,r,l,p⟩;simp only[lO,cJ,q,r,l,p,↓reduceDIte];by_cases d:fK st.eT pi.1 j f=true<;>by_cases c:fK st.eT pi.1 g i=true
  {simp[d,c,(j7 a.2.1 d).2.2.2,(j7 a.2.1 c).2.2.2]};{have:=(j7 a.2.1 d).2.2.2;simp only[d,c,↓reduceIte,gO];split_ifs<;>simp_all};{have:=(j7 a.2.1 c).2.2.2;simp only[d,c,↓reduceIte,gO];split_ifs<;>simp_all};{
   simp only[d,c,gO,↓reduceIte,show Nat.ble 1 (jR 0 0)=false from rfl];by_cases b:((fK st.eT pi.1 j g&&fK st.eT pi.1 f i)||(fK st.eT pi.1 j i&&fK st.eT pi.1 f g))=true
   {
    rw[dQ b];simp only[cZ,bL]at b;have s:m.M pi ⟨j,q⟩ ⟨f,r⟩\/m.M pi ⟨g,l⟩ ⟨i,p⟩\/(m.M pi ⟨j,q⟩ ⟨g,l⟩/\m.M pi ⟨f,r⟩ ⟨i,p⟩)\/(m.M pi ⟨j,q⟩ ⟨i,p⟩/\m.M pi ⟨f,r⟩ ⟨g,l⟩):=
     b.e (λ⟨ha,hb⟩=>I (I (O ⟨(j7 a.2.1 ha).2.2.2,(j7 a.2.1 hb).2.2.2⟩))) (λ⟨ha,hb⟩=>I (I (I ⟨(j7 a.2.1 ha).2.2.2,(j7 a.2.1 hb).2.2.2⟩)))
    split_ifs<;>simp_all}
   {rw[dC b];exact Nat.zero_le _}}
lemma ru{m:gK}{st:eB}{pi:dD}{f:gD}(a:st.dY m)(j:f.lz):cJ f (m.M pi)<=ob st pi.1 f:=by
 unfold ob;split_ifs with ha;· rw[sj a ha]
 cases f with
 | zero=>simp[cJ]
 | one x y=>simp only[cJ];split_ifs<;>omega
 | two l g r s=>
  rcases j with⟨i,o,p,q⟩;simp only[cJ,i,o,p,q,↓reduceDIte];by_cases b:ja st pi.1 l g=true<;>by_cases c:ja st pi.1 r s=true
  {have d:=jy a (x:=⟨l,i⟩) (y:=⟨g,o⟩) b;simp only[b,c,↓reduceIte,d,false_and,show aQ (jR 0 0) 0=true from rfl];split_ifs<;>omega};{have d:=jy a (x:=⟨l,i⟩) (y:=⟨g,o⟩) b;simp only[b,c,↓reduceIte,gO,d,false_and,show aQ (jR 0 1) 0=false from rfl,nK];split_ifs<;>omega};{have k:=jy a (x:=⟨r,p⟩) (y:=⟨s,q⟩) c;simp only[b,c,↓reduceIte,gO,k,and_false,show aQ (jR 1 0) 0=false from rfl,nK];split_ifs<;>omega};{simp only[b,c,gO,↓reduceIte,show aQ (jR 1 1) 0=false from rfl,nK];split_ifs<;>omega}
lemma gD.qU{a b:gD}(h:a.beq b=true):a=b:=by
 cases a<;>cases b<;>simp only[gD.beq,bL]at h<;>try exact P h D
 {rfl};{exact congrArg₂ gD.one (gB h.1) (gB h.2)};{congr 1;exact gB h.1.1.1;exact gB h.1.1.2;exact gB h.1.2;exact gB h.2}
lemma ri{m:gK}{st:eB}{pi:dD}{i p0:gD}(c:st.dY m)(f:i.lz)(d:p0.lz):cJ i (m.M pi)+(lN st pi.1 i p0).2<=cJ p0 (m.M pi)+(lN st pi.1 i p0).1:=by
 unfold lN;split_ifs with heq;· rw[gD.qU heq]
 have q:=sf c d (pi:=pi);cases i with
 | zero=>dsimp only;rw[show cJ .zero (m.M pi)=0 from rfl];omega
 | one x y=>
  dsimp only;rcases f with⟨j,g⟩;split_ifs with hsub ha
  {
   cases p0 with
   | zero=>simp at hsub
   | one a b=>simp only[bL]at hsub;rw[gB hsub.1,gB hsub.2]
   | two a1 b1 a2 b2=>
    rcases d with⟨p,r,u,s⟩;simp only[cZ,bL]at hsub;simp only[cJ,j,g,p,r,u,s,↓reduceDIte,add_zero];rcases hsub with⟨l,o⟩|⟨l,o⟩<;>(have e1:=gB l;have e2:=gB o;subst e1;subst e2;by_cases t:m.M pi ⟨x,j⟩ ⟨y,g⟩<;>simp[t];split_ifs<;>omega)}
  {have k:=jy c (pi:=pi) (x:=⟨x,j⟩) (y:=⟨y,g⟩) ha;rw[show cJ (.one x y) (m.M pi)=0 by simp[cJ,j,g,k]];dsimp only;omega};{
   have:cJ (.one x y) (m.M pi)<=1:=(by simp only[cJ,j,g,↓reduceDIte];split_ifs<;>omega);dsimp only;omega}
 | two x1 z x2 w=>dsimp only;have:=ru c f (pi:=pi);omega
lemma rY{m:gK}{st:eB}{f j:cS}(o:st.dY m):∀(k l p:Nat),k<=15->mC st f j k l p=true->(∑ pi:dD,if pi.1<k then cJ (fM f pi.1) (m.M pi) else 0)+l<(∑ pi:dD,if pi.1<k then cJ (fM j pi.1) (m.M pi) else 0)+p:=by
 intro k;induction k with
 | zero=>intro l p _ b;simp only[mC]at b;have:=kE b;simp only[nK]at this;simp only[Nat.not_lt_zero,↓reduceIte,Finset.sum_const_zero,zero_add];omega
 | succ k s=>
  intro l p t b;simp only[mC]at b;have r:=s (jR l (lN st k (fM f k) (fM j k)).1) (jR p (lN st k (fM f k) (fM j k)).2) aE b;have a:k<15:=aE;have q:=ri o (pi:=⟨k,a⟩) (pR f k) (pR j k);have c:∀g:dD->ℕ,(∑ pi:dD,if pi.1<k+1 then g pi else 0)=(∑ pi:dD,if pi.1<k then g pi else 0)+g ⟨k,a⟩:=λ g=>by
   simp_rw [show ∀pi:dD,(if pi.1<k+1 then g pi else 0)=(if pi.1<k then g pi else 0)+(if pi=⟨k,a⟩ then g pi else 0) from λ pi=>by
    by_cases d:pi.1<k;simp[d,show pi≠⟨k,a⟩ from λ h=>by rw[h]at d;simp at d,show pi.1<k+1 by omega]
    by_cases i:pi=⟨k,a⟩;subst i;simp;simp[d,i,show ¬ pi.1<k+1 from λ h=>i (aT (by dsimp;omega))]]
   rw[Finset.sum_add_distrib,Finset.sum_ite_eq'];simp
  rw[c (λ pi=>cJ (fM f pi.1) (m.M pi)),c (λ pi=>cJ (fM j pi.1) (m.M pi))];dsimp only at q ⊢;simp only[nK]at r;omega
def mu(m:gK):Prop:=
 (({0,2,5}:aA B)⊆m.S 1/\(4:B)∈m.S 0/\(1:B)∈m.S 2/\({0,2,3,5}:aA B)⊆m.S 0∪m.S 2)\/
 (({0,1,4}:aA B)⊆m.S 4/\(5:B)∈m.S 3/\(2:B)∈m.S 5/\({0,1,3,4}:aA B)⊆m.S 3∪m.S 5)
def cS.fW(f:cS)(t:Nat):Nat:=match t with | 0=>f.u0 | 1=>f.u1 | 2=>f.u2 | 3=>f.v0 | 4=>f.v1 | _=>f.v2
lemma rR{m:gK}{st:eB}(j:st.dY m)(h:o9 st=true):mu m:=by
 have g:∀(t c:B),((st.ss.bO t.1).get c.1).isYes=true->c∈m.S t:=λ t c hc=>by have hv:=j.1 t c;cases hget:(st.ss.bO t.1).get c.1<;>simp_all [cM.isYes,cM.hJ]
 have i:∀{t0 t1 t2 a b c d e f:B},((st.ss.bO t1.1).get a.1).isYes=true->((st.ss.bO t1.1).get b.1).isYes=true->((st.ss.bO t1.1).get c.1).isYes=true->((st.ss.bO t0.1).get e.1).isYes=true->((st.ss.bO t2.1).get f.1).isYes=true->(((st.ss.bO t0.1).get a.1).isYes=true\/((st.ss.bO t2.1).get a.1).isYes=true)->(((st.ss.bO t0.1).get b.1).isYes=true\/((st.ss.bO t2.1).get b.1).isYes=true)->(((st.ss.bO t0.1).get d.1).isYes=true\/((st.ss.bO t2.1).get d.1).isYes=true)->(((st.ss.bO t0.1).get c.1).isYes=true\/((st.ss.bO t2.1).get c.1).isYes=true)->
   ({a,b,c}:aA B)⊆m.S t1/\e∈m.S t0/\f∈m.S t2/\({a,b,d,c}:aA B)⊆m.S t0∪m.S t2:=
  λ a7 s o a5 w ha hb hd hc=>⟨λ x k=>by simp at k;rcases k with rfl|rfl|rfl;exact g _ _ a7;exact g _ _ s;exact g _ _ o,
   g _ _ a5,g _ _ w,λ x k=>by simp only[aV,aO,ke]at k ⊢;rcases k with rfl|rfl|rfl|rfl;exact ha.imp (g _ _) (g _ _);exact hb.imp (g _ _) (g _ _);exact hd.imp (g _ _) (g _ _);exact hc.imp (g _ _) (g _ _)⟩
 unfold o9 at h;simp only[cZ,bL]at h;rcases h with⟨⟨⟨⟨⟨⟨⟨⟨r,u⟩,y⟩,a6⟩,a8⟩,h0⟩,h2⟩,h3⟩,h5⟩|⟨⟨⟨⟨⟨⟨⟨⟨q,a4⟩,z⟩,p⟩,l⟩,h0⟩,h1⟩,h3⟩,h4⟩;{exact O (i r u y a6 a8 h0 h2 h3 h5)};{exact I (i q a4 z p l h0 h1 h3 h4)}
def iR:fC->cK
 | .c112=>false | .cs _ k | .dm _ _ _ _ _ _ k=>iR k | .splitS _ _ ky kn | .splitM _ _ _ ky kn=>iR ky&&iR kn | _=>true
lemma qu{m:gK}{f0:cS}{st:eB}{t:fC}(d:st.dY m)(o:t.wf=true)(g:eH f0 st t=true):(∃f:cS,f.jt=true/\(∀i:B,∀hi:f.fW i.1<6,⟨f.fW i.1,hi⟩∉m.S i)/\(∑ pi:dD,cJ (fM f pi.1) (m.M pi))<(∑ pi:dD,cJ (fM f0 pi.1) (m.M pi)))\/(iR t=false/\mu m):=by
 induction t generalizing st with
 | leaf ay=>
  left;simp only[eH,pJ,bL]at g;rcases g with⟨⟨⟨⟨⟨⟨⟨h0,z⟩,h2⟩,h3⟩,h4⟩,h5⟩,ar⟩,b4⟩;refine⟨q4 ay,ar,λ i hi=>?_,by simpa[Fin.is_lt] using rY d 15 0 0 le_rfl b4⟩
  have aa:∀(j c:B),((st.ss.bO j.1).get c.1).isNo=true->c∉m.S j:=λ j c hc=>by have hv:=d.1 j c;cases hget:(st.ss.bO j.1).get c.1<;>simp_all [cM.isNo,cM.hJ]
  fin_cases i;exact aa 0 ⟨_,hi⟩ h0;exact aa 1 ⟨_,hi⟩ z;exact aa 2 ⟨_,hi⟩ h2;exact aa 3 ⟨_,hi⟩ h3;exact aa 4 ⟨_,hi⟩ h4;exact aa 5 ⟨_,hi⟩ h5
 | c112=>exact I ⟨rfl,rR d (by simpa[eH] using g)⟩
 | xOver _ _=>unfold eH at g;exact P g D
 | xCnt u=>
  exfalso;simp only[fC.wf]at o;have r:u<6:=by have:=kE o;omega
  simp only[eH,cZ]at g;have bd:(st.ss.bO u).lC<=3:=bI.qX (d.1 ⟨u,r⟩) (m.jh ⟨u,r⟩);have av:(st.ss.bO u).lD<=3:=bI.rg (d.1 ⟨u,r⟩) (m.jh ⟨u,r⟩);rcases g with z|h2<;>(have:=kE ‹_›;omega)
 | xMOut pi x y=>exfalso;simp only[eH,bL]at g;exact pM d.2.2 g.2 (j7 d.2.1 g.1)
 | xMDeg pi x y v=>
  exfalso;simp only[eH]at g;split_ifs at g with z;simp only[bL,cZ]at z;obtain⟨l,a7,a9,ac⟩:=j7 d.2.1 z.1;have eA:=m.n3 ⟨pi,l⟩ ⟨x,a7⟩ ⟨y,a9⟩ ac;obtain⟨ha,hb⟩:=nd ⟨pi,l⟩;have au:∀(w:B),w.1=v->((aW ⟨pi,l⟩).1∈m.S w↔(aW ⟨pi,l⟩).2∉m.S w)->False:=λ w hw a6=>by
    have ah:=d.1 w (aW ⟨pi,l⟩).1;have ag:=d.1 w (aW ⟨pi,l⟩).2;rw[hw,ha]at ah;rw[hw,hb]at ag;cases hga:(st.ss.bO v).get (dU pi)<;>cases hgb:(st.ss.bO v).get (dV pi)<;>
    simp only[hga,hgb]at g ah ag
    all_goals try contradiction
    {exact P ag (a6.l ah)};{exact ah (a6.r ag)}
  exact z.2.e (λ h=>au ⟨x,a7⟩ (gB h).s eA.1) (λ h=>au ⟨y,a9⟩ (gB h).s eA.2)
 | xMMat pi x y x2 y2=>
  exfalso;simp only[eH,bL,jT,cZ]at g;rcases g with⟨⟨⟨b3,b6⟩,a8⟩,b5⟩;obtain⟨l,a7,a9,af⟩:=j7 d.2.1 b3;obtain⟨_,ba,bc,al⟩:=j7 d.2.1 b6;have p:¬ ((x=x2/\y=y2)\/(x=y2/\y=x2)):=by
    rintro(⟨rfl,rfl⟩|⟨rfl,rfl⟩);simp at a8;by_cases az:x<=y
    {
     have aw:=ll az;by_cases an:x=y;subst an;simp at a8
     rw[aw,show Nat.ble y x=false from by cases h:Nat.ble y x;rfl;have:=kE h;omega]at a8;simp at a8}
    {rw[ll (by omega:y<=x),show Nat.ble x y=false from by cases h:Nat.ble x y;rfl;have:=kE h;omega]at a8;simp at a8}
  have hu:∀{u1 u2 v1 v2:B},m.M ⟨pi,l⟩ u1 u2->m.M ⟨pi,l⟩ v1 v2->aQ u1.1 v1.1=true->u1.1=v1.1/\u2.1=v2.1:=λ{u1 u2 v1 v2} z h2 an=>
    let e1:=gB an;⟨e1,aU Fin.val (m.n7 ⟨pi,l⟩ v1 u2 v2 (aT e1▸z) h2)⟩
  rcases b5 with((z|h2)|h3)|h4;{exact p (O (hu af al z))};{exact p (I (hu af (m.jJ _ _ _ al) h2))};{exact p (I (hu (m.jJ _ _ _ af) al h3).s)};{exact p (O (hu (m.jJ _ _ _ af) (m.jJ _ _ _ al) h4).s)}
 | cs u k ih=>
  simp only[fC.wf,bL]at o;have r:u<6:=by have:=kE o.1;omega
  simp only[eH]at g;split_ifs at g with h3y h3n;{exact ih (st:={st with ss:=st.ss.hC u ((st.ss.bO u).kQ .no)}) ⟨fR.md d.1 r (bI.qZ (d.1 ⟨u,r⟩) (m.jh _) (gB h3y)),d.2.1,d.2.2⟩ o.2 g};{exact ih (st:={st with ss:=st.ss.hC u ((st.ss.bO u).kQ .yes)}) ⟨fR.md d.1 r (bI.r9 (d.1 ⟨u,r⟩) (m.jh _) (gB h3n)),d.2.1,d.2.2⟩ o.2 g}
 | dm pi x y v c isYes k ih=>
  simp only[fC.wf]at o;dsimp only[eH]at g;by_cases z:(fK st.eT pi x y&&(aQ v x||aQ v y))=true
  {
   rw[dQ z]at g;set ad:cK:=
     if aQ c (dU pi) then(if isYes then((st.ss.bO v).get (dV pi)).isNo else((st.ss.bO v).get (dV pi)).isYes)
     else if aQ c (dV pi) then(if isYes then((st.ss.bO v).get (dU pi)).isNo else((st.ss.bO v).get (dU pi)).isYes) else false
   by_cases q:ad=true
   {
    rw[dQ q]at g;simp only[bL,cZ]at z;obtain⟨l,a7,a9,ac⟩:=j7 d.2.1 z.1;have eA:=m.n3 ⟨pi,l⟩ ⟨x,a7⟩ ⟨y,a9⟩ ac;obtain⟨ha,hb⟩:=nd ⟨pi,l⟩;obtain⟨a4,a6⟩:∃(a4:v<6),((aW ⟨pi,l⟩).1∈m.S ⟨v,a4⟩↔(aW ⟨pi,l⟩).2∉m.S ⟨v,a4⟩):=z.2.e (λ h=>by have:=gB h;subst this;exact⟨a7,eA.1⟩) (λ h=>by have:=gB h;subst this;exact⟨a9,eA.2⟩)
    have ab:∀(c1 c2:B)(n1 n2:Nat),c1.1=n1->c2.1=n2->(c1∈m.S ⟨v,a4⟩↔c2∉m.S ⟨v,a4⟩)->
        aQ c n1=true->(if isYes then((st.ss.bO v).get n2).isNo else((st.ss.bO v).get n2).isYes)=true->
        ∃s:c<6,(if isYes then cM.yes else cM.no).hJ (⟨c,s⟩∈m.S ⟨v,a4⟩):=λ c1 c2 n1 n2 eL fS hi av b9=>by
      have ax:c=c1.1:=(gB av).t eL.symm;have s:c<6:=ax▸c1.2;have bb:(⟨c,s⟩:B)=c1:=aT ax;have b0:=d.1 ⟨v,a4⟩ c2;rw[fS]at b0;refine⟨s,?_⟩;cases isYes<;>simp only[gO,↓reduceIte]at b9 ⊢<;>
        (cases hgb:(st.ss.bO v).get n2<;>simp_all [cM.isYes,cM.isNo,cM.hJ])
    obtain⟨s,a5⟩:∃s:c<6,(if isYes then cM.yes else cM.no).hJ (⟨c,s⟩∈m.S ⟨v,a4⟩):=by
      dsimp only[ad]at q;by_cases ao:aQ c (dU pi)=true;{rw[dQ ao]at q;exact ab _ _ _ _ ha hb a6 ao q};{
       rw[dC ao]at q;by_cases aq:aQ c (dV pi)=true;{rw[dQ aq]at q;exact ab _ _ _ _ hb ha (by tauto) aq q};{rw[dC aq]at q;exact P q D}}
    have ae:=d.1 ⟨v,a4⟩ ⟨c,s⟩;have aj:∀(tv:cM),tv.hJ (⟨c,s⟩∈m.S ⟨v,a4⟩)->eH f0 {st with ss:=st.ss.hC v ((st.ss.bO v).set c tv)} k=true->_:=λ tv b8 b7=>
      ih (st:={st with ss:=st.ss.hC v ((st.ss.bO v).set c tv)}) ⟨fR.md d.1 a4 (bI.nZ (v:=tv) (d.1 ⟨v,a4⟩) s b8),d.2.1,d.2.2⟩ o b7
    cases hgc:(st.ss.bO v).get c<;>cases isYes<;>simp only[hgc,↓reduceIte,gO]at g ae a5
    {exact aj .no a5 g};{exact aj .yes a5 g};{exact P ae a5};{exact aj .yes a5 g};{exact aj .no a5 g};{exact P a5 ae}}
   {rw[dC q]at g;exact P g D}}
  {rw[dC z]at g;exact P g D}
 | splitS u c ky kn ak ai=>
  simp only[fC.wf,bL]at o;have r:u<6:=by have:=kE o.1.1.1;omega
  have s:c<6:=by have:=kE o.1.1.2;omega
  simp only[eH]at g;cases hget:(st.ss.bO u).get c<;>simp only[hget]at g
  {
   simp only[bL]at g;by_cases am:(⟨c,s⟩:B)∈m.S ⟨u,r⟩;{exact(ak (st:={st with ss:=st.ss.hC u ((st.ss.bO u).set c .yes)}) ⟨fR.md d.1 r (bI.nZ (v:=.yes) (d.1 ⟨u,r⟩) s am),d.2.1,d.2.2⟩ o.1.2 g.1).imp_right λ⟨z,h2⟩=>⟨by simp[iR,z],h2⟩};{exact(ai (st:={st with ss:=st.ss.hC u ((st.ss.bO u).set c .no)}) ⟨fR.md d.1 r (bI.nZ (v:=.no) (d.1 ⟨u,r⟩) s am),d.2.1,d.2.2⟩ o.2 g.2).imp_right λ⟨z,h2⟩=>⟨by simp[iR,z],h2⟩}}
  {exact(ak d o.1.2 g).imp_right λ⟨z,h2⟩=>⟨by simp[iR,z],h2⟩};{exact(ai d o.2 g).imp_right λ⟨z,h2⟩=>⟨by simp[iR,z],h2⟩}
 | splitM pi x y ky kn ak ai=>
  simp only[fC.wf,bL]at o;simp only[eH,bL]at g;let a:=if Nat.ble x y then x else y;let b:=if Nat.ble x y then y else x
  by_cases hM:iQ m pi x y;{exact(ak (st:={st with eT:=.cons pi a b st.eT}) ⟨d.1,⟨by dsimp only[a,b];split_ifs<;>[exact hM;exact nv hM],d.2.1⟩,d.2.2⟩ o.1 g.1).imp_right λ⟨z,h2⟩=>⟨by simp[iR,z],h2⟩};{exact(ai (st:={st with k5:=.cons pi a b st.k5}) ⟨d.1,d.2.1,⟨by dsimp only[a,b];split_ifs;exact hM;exact λ h=>hM (nv h),d.2.2⟩⟩ o.2 g.2).imp_right λ⟨z,h2⟩=>⟨by simp[iR,z],h2⟩}
lemma rz{m:gK}{d:cS}{st:eB}{t:fC}(a:st.dY m)(c:t.wf=true)(b:eH d st t=true):(∃f:cS,f.jt=true/\(∀i:B,∀g:f.fW i.1<6,⟨f.fW i.1,g⟩∉m.S i)/\(∑ pi:dD,cJ (fM f pi.1) (m.M pi))<(∑ pi:dD,cJ (fM d pi.1) (m.M pi)))\/mu m:=(qu a c b).imp_right And.right
lemma rN{m:gK}{g:cS}{st:eB}{t:fC}(a:st.dY m)(d:t.wf=true)(c:iR t=true)(b:eH g st t=true):∃f:cS,f.jt=true/\(∀i:B,∀j:f.fW i.1<6,⟨f.fW i.1,j⟩∉m.S i)/\(∑ pi:dD,cJ (fM f pi.1) (m.M pi))<(∑ pi:dD,cJ (fM g pi.1) (m.M pi)):=(qu a d b).resolve_right (λ⟨hf,_⟩=>by rw[c]at hf;exact Bool.noConfusion hf)
end DTreeFast
namespace DTreeDAG
open DTreeFast
inductive BT|e|n (v:fC) (l r:BT)
def BT.get:Nat->BT->Nat->fC
 | 0,_,_ | _,.e,_=>.c112
 | d+1,.n v l r,i=>if i==0 then v else if i % 2==1 then l.get d ((i - 1) / 2) else r.get d ((i - 1) / 2)
def BT.set:Nat->BT->Nat->fC->BT
 | 0,t,_,_=>t
 | _,.e,_,x=>.n x .e .e
 | d+1,.n v l r,i,x=>if i==0 then .n x l r else if i % 2==1 then .n v (l.set d ((i - 1) / 2) x) r else .n v l (r.set d ((i - 1) / 2) x)
structure BS where
 cur:Nat
 rem:Nat
 rest:bH Nat
def rb{α}(k:Nat)(s:BS)(f:Nat->BS->α):α:=
 let m:=2 ^ k
 if s.rem<k then
  match s.rest with
  | h :: t=>let c:=s.cur+h*(2 ^ s.rem);f (c % m) ⟨c / m,s.rem+1024 - k,t⟩
  | []=>f (s.cur % m) ⟨s.cur / m,s.rem+1024 - k,[]⟩
 else f (s.cur % m) ⟨s.cur / m,s.rem - k,s.rest⟩
def pX:Nat->Nat|0|1|2|3|4=>0|5|6|7|8=>1|9|10|11=>2|12|13=>3|_=>4
def pY:Nat->Nat|0=>1|1=>2|2=>3|3=>4|4=>5|5=>2|6=>3|7=>4|8=>5|9=>3|10=>4|11=>5|12=>4|13=>5|_=>5
def kr(tb:BT)(p x y:Nat):Nat->BS->fC × BS
 | 0,s=>(.c112,s)
 | f+1,s=>
  rb 2 s λ t2 s=>
  if t2==0 then
   rb 1 s λ b s=>
   if b==0 then rb 6 s λ i s=>(tb.get 12 i,s)
   else rb 9 s λ j s=>(tb.get 12 (64+j),s)
  else if t2==1 then
   rb 4 s λ pi s=>rb 4 s λ q s=>
   let a:=pX q;let b:=pY q
   match kr tb pi a b f s with
   | (k1,s)=>match kr tb pi a b f s with | (k2,s)=>(.splitM pi a b k1 k2,s)
  else if t2==2 then
   rb 1 s λ b s=>
   if b==0 then
    rb 3 s λ v s=>rb 3 s λ c s=>rb 1 s λ iy s=>
    match kr tb p x y f s with | (k,s)=>(.dm p x y v c (iy==1) k,s)
   else
    rb 3 s λ t s=>match kr tb p x y f s with | (k,s)=>(.cs t k,s)
  else
   rb 1 s λ b s=>
   if b==0 then
    rb 3 s λ t s=>rb 3 s λ c s=>
    match kr tb p x y f s with
    | (k1,s)=>match kr tb p x y f s with | (k2,s)=>(.splitS t c k1 k2,s)
   else
    rb 1 s λ b s=>
    if b==0 then rb 19 s λ c s=>(.leaf c,s)
    else
     rb 1 s λ b s=>
     if b==0 then
      rb 4 s λ pi s=>rb 4 s λ q s=>rb 3 s λ v s=>rb 3 s λ c s=>rb 1 s λ iy s=>
      match kr tb p x y f s with | (k,s)=>(.dm pi (pX q) (pY q) v c (iy==1) k,s)
     else(.c112,s)
def ox:Nat->Nat->Nat->BT->BS->BT × BS
 | 0,i,lim,tb,s=>if i<lim then match kr tb 0 0 0 64 s with | (t,s)=>(tb.set 12 i t,s) else(tb,s)
 | d+1,i,lim,tb,s=>
  if i<lim then
   match ox d i lim tb s with | (tb,s)=>ox d (i+2 ^ d) lim tb s
  else(tb,s)
def pO(tb:BT):Nat->BS->bH fC
 | 0,_=>[]
 | n+1,s=>match kr tb 0 0 0 64 s with | (t,s)=>t :: pO tb n s
def rawBits:List Nat:=[0x46706e6ee0ed29d7651b873d3706316e678d9d74b3b83179706412e0d61dc3c05bbc08b70e12ee5843dc1da43834af7062aeef01a1cced8bb0b037062ceef0111c3c17b8356370587ee69f2dc82f7bbc08e76113ee676adde045399d8771925ee6785dc18a1b83125760ddeec2c9dde033383155760d96e0c4c5c1da5b83b6f7,0x7205cf55db7ebdb79dc1b705836ec2b7dccef1383135778086e2501dcd3d3b8315371415ee0ad9dc3839bb296372fe96e0c4d1cbfa8b9f56b7062c8e08046c24fd3dc1d39b8348b720b4ee0c505c347fbbc0d27062fce677e5c1897b831ad742e56e0c569c1679b831917076d6e0c6fdc1ddbbbc06a733bcee166adccec6bbc0,0xbb8aab17074e4e0b45dc1897384f9172051ee1163dccefd3aea1b764c06ef0351c18b6b901e05f02e325ddc1db73bdeca73c916e773cdc38b7b831b170a46ee0c5f1c29e1b8312373506ee0c6b1d9295b83713725cdee418ddc18bb3ec2e0640ee2564dc189b38868770cceee497fdcc4b5b831b3774414e0c5edd843db83a97,0x1373712976e6074dccec339a7c671a69ee18fbdccf1bb8399b70847b40f662ec85c80b8f0b0c0617576a305851704021296042e9723c10080ba7412dde049b99a51733b06e201edde025b961577062b2e32565d2f11b8314270a0d2e0e9c1c5771b91f3f70aae6e677edccf16b99e12705686e678a9c5705706b081901c184ad,0x5efeef0291d2f08bbc0a9706340e1d69dc17d2b8559772c57ee6762dcf5a5b83251742e62e9f1c5c38a5bbc0607062d2e13425c413019086e5d60ba017362e303c507830b042ebbdaf082c08045d356b5b0831a170c436e0c8b5c18923bc0a2770096e18f2dc18df395daf71991ee1484dc16543a5e35715c16e0e6fdc4f7fbb,0x7bb853e7730706e205ddccec7b82c1a7062a2e1673dcf6e9be81332e7b2ad6b790820a0d296042ea023c2823cd048308336d6c08e3d554b5aa88e1ac0716d8682cdc00d585a40f42065c3ca05810089ab5ad8418cbb8780a7102a6e0ef61c4694b97cc3733b22ec4e5dd470651c5974a1bb01df747f62e2135dc4331b9cceb70,0x1ada6ed07eecab797b01746231b0bc066c7de96b55602cb0791088b6b253c1e2dac94d17162c033cb03122ebbdaf207ee9ab61040a06d0821b810089ab61000d6019e13e8dd7a9bb8ae2f720c32e0c6d1ccf05bbc0b6733b64e5831dd751fb99daa730a66e4289dc1679399e3f72b7fee0c819c1db0bbdec6714116e3359dc50,0xfcd4b93f977297eee2bc1dcced7ba18db708926e0ef69cceff3832027586942efc02ef78072e2276dd6d4bcf5d98eec1b15cced338320375a50bbd2f4f38ab087074ece2ab91c1bbfbb110f7703f6e5d14dcc011bab6cd71926aeab832322c768b1ba2c3a8b0c62c298f14029171084b88007973d356b5b081e3435ac8761f7b,0xac88e4dd078a5bf70b4db4170172dac967138174910096b1580002c2065e0f0babb5743406d0821483a35ad8590a01744080c6b29387ee9ab61305bc97943f7655bc921eb792f080406c085d0e7eee678f5ccd27b8c41f778102ebd44dde037b8623f77440ce8084dca1c3b92e27760d4eef02b1c1d3bbb136e711026e46f7dc,0xda1c274213f9810bae89649aa9ad540103111f2d25946c081da14b80bb4384e8411729d080411725d3751731dd8102e7aaac6b6943c958427f05d414942ef2c1de09a728169b6900471e9ab5ad84cd0b75830c074933c0a02c2a4e36040eada94f33486e11a3d5bd80de635b48806931aca5b02f973d554b5aa8ae06e3d355b5,0x1981ac2066a180d0821b0582d25c630c07b1ac7601f7a5ad560100b0819781654771e5d0d0d0821700e06a08552036081203620220580c0d85e05a3841402bba5c6c081da356d4ab948242e9ab61407dec6b694025e3a7ec4b08d39c1ec6b691002c877bb2aee6970604022e9ab6104021ed6b6133b24ef0101e92ba68500105,0x5908002f16d4979183061770b4db5f1e80522e228981402916b49717adacd66ad0423011186063a10e420f822b15d62982e00161a52b08595002a0d8103b080545ad2c08712001e5d356c29003c7b5ad840f1a190a400f361a80020bbf0f85840cfc04173d555b5b2f23902eee0817576bb0d042566d7e4de5c6b246625ac560,0xd6b2db85628b43dad1425d81b041620da1042602c4ba2ad6b512ac042e255810ed703162442447adac642508f1e6d88611640c830832e7aaad6b6dd0102e7b2ad6b791bc8db206d06c085d640da6042e8c20c22b15c661b605f1e96b5515c0631ef73d355b5ac8a053183ac3c0460e82085009e2cd31b42085b02386b104c06b,0x482b7a37957520c89583c8356974641b0207453115156418c5d1132ade4eb10f15698203bb7e7ba6ad8740879956f28782386b9348161580839da9fa0c0417576b155a3203acbb2aee4eb1ddbf3dd7574a28364287806795b1a432c9583612330f4b58add555b5b29963acc50c1126682ec040c0217a370d68ad810201ec6b29,0x60df9dae6200db80ca02178448d98340d6948591434e142d388e9909f6342752886741a58f18f3615f40b4db530005c4d08215a925a46f16b1e2d96250e0ac0d410aab14e12c084d1c00a0f62ce524348d0394841702ce0d295042aace24c26033cc594483cdbce4491ead92330f4b58adcab602b66c348524a99e62663c5f86,0x551e96b559c41bc3342dd9a80c23368978e9ee359124ce4238858498c6ddd1542278944c9550308d41b42186118bc42c6dfa1501781f831607030d1de270057c5d91a07a1042b6a4bcd24b4c4225e3a7ba6a887010982e9423da54c010311e92d25941d7a4498123963c606eebab6578c6db9e5cec86b6f479d70b67070c064,0xd36e35c55ad6a30597584ecde57e5d2b182a1f0381841a02105629da5810e20f8449568b34ca638174943827d01d5ad2564293142984c681b0ea60094c98103b480e404cb80b230e280208b98e83b428a01768709d16449194691b44d1456524a998160d8d83d2d6ab72ae2ad6b51344c080239356c2f56eaad16790561b0036,0xd88c03ea569a089559a69b55a4e875bb5d4e63b85190c85a52177021a40d039020a980d5a5d6a9d1a368408d534083604268400728d180683e14642be4a42ee04348fe5c35b3420b68d0e4cccd0811cac280e25d956f2f56c4000c5c8471aca6a335adb6d0084842e1924ae2d845ec6b0d2ecd6b512ec0da6cc1869602347b1a,0x78109a33808486020705d8b6111b021a56910603b9d6c31584db6ab49bcb31d5d974820980ee6a1805e5811a1282054fb1a129ac57451811a11692fe94ec0866929c15ba5605684e4285f309f452550841534d9cef5b58cac132142147adac6700208ac8ac975d5d8e437c842300d0666929d810fb0bfa539f56a73c90cf75d5,0x1b421b46558a7810d3a4a9e15a226360419874456e368410e5396dd2bc371103450c083a20f7a42be54ee9ab59a346d0811aa5d115bdc1a971af1d2747a4d4875a42cd31b02137490056220b54e11a8cdb4601a0de33c42f00800337655b8bc1bd9501021021019bb2adc5e4dd6c350672e91cd2521746918115081c17611190,0x7410000131131df25636c2394c5ba10c2b14dd9c74ed05902701d04000264a42261964ac511b611ca62d1b421846558a7810d386e22f7a8deeb02006707f1210131ed2a7a105b46ebbb4e9b71aced0590132911f80681c85818000cb0352e35c2230bb316e3b60b420041449b6ed3a8e9b736041981804394e5b74ac4d12451,0x408cba5746bc9b8b56a986e11c833204f9575d409f2ce41969c751800885c84742185629bb3aec6ee9ab592feaaeba81a832669d471809b8368430ac537675d8ddd356b20813c114aeeb54e11180683aa68d2a42d4b400129060c8884a06c081dc756a9e93a1043a8a2604204203374af0d7b1aca72d53c2b41fcfc325df709c,0x82f6b5b68a060e98f6b5b68862324a1ec6b1d1a06b54e6ad07420861ad1450977b5ded6b4228410f06c5118080825c809969b8dd2ba356a9bd35435a0e8410a6d8708180c63e319d6b6d054054c6580f06d36b5a5810e2329198c4d3dee9aa218b4271669d0060108c0312a7ba6ad868d7b5adb630f26d6b4b421d4651f01010,0x6041987bd46e368410e5396bd5bb8572b94841c6b1d808450c1660d8d6044e842a07b821865915422b6a428caf1ac74694a0210430a18f0d8d6044e840601860102080c6f5ee95c55088d2940420bd8d63a9b41b0e114009c6171ce108c4626ad868d7ab61bd08755ad2c087134000d90550a93c0809c49b8e9bb2dd956f3356,0x471ac77205c8e2960b4200400d89496f9449ace93b2edbb4ea3a6dcef92b15bd1bade2261e56e022a02782ec2230dc2b4dbac691b4755a52104451a80b040318d63ab54c641e0438da5010922883f85989182c87b84e8ae9bf82b1d4511956d4879948411b021a43033950a80ba3604348a1a71e1b5ad08a13247a6a86b41c83,0xa6e0d6103374ac0683aa612a34330332c206467097027edb8d61033810d21984b8f02d5d69252c085d455015a4b08194180eebab5add45615908194100e28030c5c187421d5694841c6b298c4a004e4662ea641e8ddd3544230e843aad29083478f06d3716c55088a2060b331a276800983f9700b354e118679ad64374ae2a8,0x3398e8d43808453b4b80260da105b81052b04c301c836044e842a18e8c0345c0846041361a375d58268369edbb4ee374d5a0e8af762e040a342086e95bc9bd6b7561dd50d69320e835e02624268436ad2953a5394850cd08515a52a77b0198ac950586b4b021c501a80cc3baeac6b7108c0cc33c25c803cba89b4543680eb59,0x2b1244558a7a2bcc89fc175e4d8d2368d4805469cfcf20ad090a2320f421d41516a9eb5bada5810e320e85c1913b0098f3953c6b71ba6ad07420b6393b01a8538928a98368430ad2953baee35b8dd35682818300d0754c25469a050d39a1143d840080007e8a052cc081d5aa7a10430951a218038288b6e604c6a1c0c5108b02,0x61a375ddc74dd16e8ab517820c86001e6c354d1af06d669eb5ba84eead9520c2e41f3101af83ae9d071b02075609d4f42085331608085685e96807409c0865a51ab54f42086a9e24d4427a4ee37455a2e55b4bd5b6dcd54d6aac31e484481251684a8da00265c0d0f28288159d840080305984ee9251268220edbb4ee370665d,0xf1adc6e72c1e44cc33c3cf7028479ca9e841687247214e2a62d2953ba08da10224580341e9bb4bc081424a2814b3020756a9e83a1042f46f490ddd2baa68d8dc58583b168074fc04e2ca49537646d0821aa40737306a1ea3b8e9b7455a2bd0a970f200e2921425c2570691b56298d43d26e95bc1b8184e2c2c1d845c084600f3,0x28da10eab4a420ecb756b5baa433106d0821a047ab6db8084918c18cb6b19582735535aada5810e2ed82d9202f47961d8b0060b3302276d00e84fc35c6d0821aa4070203398e8d43d4407a6ee37455a2bd1bd6b7590743b1c18b0b00ce35e02644a0da10dab4a54eebb50b3cd74641e9ba2bc90104602be54f5d1b42085e0d80,0x68439bf83c89b800041741090076aaf987b5ac862d846e95e358e8ac491d56d486d1a06ab8484564601f90df1a52d00e8ef95545b86bb20780ed55ee55bc1b8aa11d486d95e358e8c036db0e52a085519476c0ac900b6060b31ec689da00a202676161601fc0b354f8eda2893511a74dd15ec6b71bae0e585d81b1a6e958da2,0xcbd01e4641be1ce0c848218b04c6a1ea4b6bd8d63adc8340e1ad245b2d121516160b400e3203531d1a87a8e9ba2bd8d6e374d5aad35b292e12e03372ac57756b5ba8ee3b62c00d1201c86f8218b6a4b6822368410bd8d63b698360426c55a2df23c1b9aa9ad55901a9238cc971acd0e88adee15bd5b95e358e8c7384e91f8ae8,0x6b29b44624661924d510882f6358697606d36288da304030ac8118679ad64374ac41c6b1d1a8624ad53aaa2d8aa11745a64d54d6aaae87814dd60ac2cc59e42e4382a405f205c865834820480466c3b6ed371ade8dd6c1150080bb08dceb1b479144410c59a02023330f6b590c2374ac41c6b1d1256a98ad5636043880db7690,0xe8aa11185e4dcaeaa8b71ac77205c8b0b9c52c16884200400d89496f9489ace93b2edbb48e3a8e9b73be4ac56ab7a375b840ca2b25d5545b15422ed9888ab2e403c4804e043356aaf46f0f2b7011669088c370ad569b1c5d6268ea28ad0908a342065280c83c914e118679ad64374af1ac746d0875582b0e721b0403488892bc,0x1c85d8b0ec582d1689489aaea3a6ee370665d2b8ab457a36268ea28ad0908a33a2cf26ad54601e0438d35b2c2079299077281480340e4000c0218b5ec6b1d2ec347610020d24a44d076dda771b8332e95e8af46c4d144755a121146a1c35a4e043892e5c2b55dd5ad6ea3b948a001a07206a160600032c8aa11185d960020232,0xd6531ac772a4e52d2745820b298d63ab34f52144681cc0933c010506206c081da356d4a799a5012e042c668410dcebcab4d7ab7205dcb9ebab5add7b0208208b0d296042edcf5d58d6e2118ba9ad6429b835840cdd2ba34a0678e9c2302306b0819ba5734bcdb1584d56930d80e9aa08951b40c4c6b1d47ce80b60ca0ee52280,0x41178f6b5baaee3cdbb36e758ac26930d80eaaeb69aa089598e201c29ac56638e00892037403c680b674b90802040c0c197455a8bd8d63a0ed2280368428ac935594eead6b753740040821a6358e83b48a00da10a2b24ca6db84b02134c1086e41ad2c08716e41987156b5a8d1601e3405b2eae95ed6b2102c42796e7b8b3c85,0x38e0400443033e30e2d78808063f8e10dceb698da10a3ac9538ab5ad459f187169ac0040c447c5941d59e9126eb698da10a3ac9530dc258109a60dd4bc4dc0cc3042d268410dceb49c55ad6a34580581590d8180547b1a2756d4851b48491a060813c400c6eb54c6d0821234b818b63dcdd92b75bd5b9cc3ec3ec58694b02176,0x4315304693bdd957730886a5ceb1246a1a0d694ac216420358068a381a8c0606b5b0dd356baacd531b8c462e9ab5ad86d1f809c06254f75d5daa0ea9aec642001f2251ed6b6db80c60da105a318320e07b4d5208c0302e9ab5dd082179371b0dda203a3580278081141141ac206742086d1c6b02276e95acd31584d56937966,0xed2a7ad6a25094806254f75d5dada2b29254c369b0b46d0811aa590909548c03a34e1170e68a49536d8da10437655dcb0f0207413198e9bdc3f1128f7b3deecabb90dc2235223f2e1f84847bd9ef7655dc86e110342fe9ef7655dc843917655dca805d13469124511a0632e84368ce5d7576a4e8218340488832027baeaed587,0x9a11c26ac83a0539885a4d082178104ba65c6d08217a3603aa68df0041415058cd0821c081da356d4a797b5add6ebab490478320358b1803a36ecab4dd082179b735435a0a0d36a005452c18c1d41821504dcb9e9ab1ad768d384ba56320e9a954070d482b4228108a0e76ab14c20068a19702c18029759492a7ad6dbf828459,0xad0437a105a2c8a0640a0d906d6b42285eb099291808288da10dab14ee9aa1ad072aee41d26495c1acc40a180ad8f6b5b0dd35435a0842268204f1800c6ddeebabb507421c6c7ab71bcabb91b421b5694859b0865641da3e14e786a41cabb959a7810d228041b219d7b7bc462a0b54eebab7578364acd510eb5a11421287c94a,0x1d029c6bc07582e928b0d295842ca4a2cd34180ea9a36d73872ff02118046c346acd341b0f75d2769b9d6f46e6ad075adb4507c88074c0828191800544641987aed538103b46ad53da6ebab497ab03041ced702074c72a72e95bdad6daa005452c61e040ead536dcd5a0e8410c35a2dc3f0c881283f9ad946dd75692258f36e6,0x3d355b5acd6dbb1d76940424862230694a0210720e883dc1da7b8c037ab6080c0da104373ae36c34da0f2aee4d000364154f05ae03632616a03a9b75b52ae6023068d10c01c7b4284b84ae0d236ac531a87030846011b0d1ab34f6561e9b7655bcbcc981287c8b19a11c3411ab0118370d204a19df473e401cd08e1aa6823564,0xe19132013e3ddeaddd356821bd082d040a38174d50d6823684108b253258432ac4c81598d9f0b9e9aa1ad04491b421b5669d6f021a571902424027c7b8420d810d3a1043b6bd5b6ddc2b948418dc0422d66641e34060cfadbbd8d6044e860052231e8305eef46f6d9484122c8180e1ad16b771ac2b321c8e42c34a5810ba5697,0x8714a42b442df2e5fc65c6a1ea55cd537f9881ac1b4208577020e9946ac13de5a7a4b0eecab697b5ad45071568a9014c0c0e61e630b847500ea0d8103ab54e8dcab6909c0460e8410bc1b6dcd5aaa6cbd0510302582c9b48358432ac4c815931988843015b35ad8471086e35892368436acd3c0869948410c19f5b7c089db87,0x87a1d67b9b80ba24ed23a8dab5a4388c458c3d26e958d3031165280841c40963fa323352ecabb9075eb2a7810d3a1042399c39b4dd956f2137b5ad441d0271a175d5daa003f727e0eeb14c6473b82a2d0909a340ea7a10420eed1c731130ad21084835a5810e20c621c661e9374af529e742086100a818a00d01082b14ed2c,0x83ba68daf5953d2741d0821c0869c40d61b20aa7801d6e3ada94f334e8203934507c9e07f49c30171daf4236040ee9b6c8b54f49d074208506f56eecabb90986eead9561f833af6e9033d12e1397655dc9da0b24620d610cab14ea7a1043d0e0434860510202597655dc8c3f82597655dca262524209928039815810e44e010c,0x1e832940420e8410bc08bbcd08217a377655dcc83a0538d7867b45d5f0694b421854031836040ead534180ea9a34651e52d2c08711ac034e0caa6ecab79a04c084d8dc483a3611a06106454e55346acd301b0ded6b75040a05308f0976b38d411ab01183a0e8410bc2582a828094264f03fa3d60b24e180b8ed7a11ac2195629,0x105dad89a3ac5adb846e15aad684845d486d198703cabb994a82156af2af009139259342386023056160b47e01d0cf32baee042d928d582753d082141d525e80681c81a8539999baebba1023548959975042021da83a458c381ba62cd301c2546ea3a6dd1568af17a620302888c12c164581931b89e30021da83bd0acd31a468,0x4d6ab5bb8d6d315c6d1f0771d0d00846b0550731e319f01931b89e64603bd08a35bda4211375723735535aad2281c0114874004174618419d797f80d66233502113765783638dd355b5acd6c751441028086e75aad6848451a8d103010901145ac716a9c5b08dc2b558c03b486539c1dca3440c042e1204e85fd3df200ed3dc0,0xe8d033ec86e27991968f22e7a6ad6b6156415063370228c0b9e9aadad652d754759cb208d0359a62b09aad261b01d354112a3680081898103b957737b85051dcdf0e7062816ef06759c8f0d01297555a2bd5b9ab410dd0f525b5402190e91b974d56d6b308895907b9d7610b2b48e41a25783366ef36eb6cc906761e0cefbbd,0x572aea4a01814c3cc040160da10437655d4cd5caca420dda5dae970a648e2be0d296042e98374ac56139a5e6ddd5d281628020180ac24c8ee08e45d15422f46ce51072aee41d5a81311c881c176e8aa110419245508bd1bcabb9698d03bb49d4a946ecbab49cab4d7ab6a0dc1f9a374b5d51d6b0d295842ca82104e908a0e76a,0xaad64994e12c084d3061a4b61b609235216136725d2ce350f52ae612a35ec6b4dbaeae96c1202b4155cceb1943d4ab984a8d7b1ad36e559ae2ad6b51a2c96c1246a4504020d8103ab6a55cc254681227228030f2813698da11c260cc1e0c01611640e52106750cefa3d4a34b088476af2835a5810e2458c3d274d09bd5bba6ae,0xb4c6d0821234bb752751bb32ad3526eb7ab73982f9800635cef0191ccf173f5366f6297a45c694b02175012826a1560d61033494d2f56ee758ac261b01d354112b5575b31c70044374004081403111f0639c1986b5a4b2c6f2aee41d67c500408128010babb5ea72aee41d1b421469148babb55004280839dae55dc83a368428,0x669bd5b9cc66cc02c34a5a10c382953b9d62b0986c075575b492d34d5044acc7100e14d62b31c40380221ba6fa0be0217306d0821454159ac8d1708d88d835840ceeb88287816a4a691b42086e35badead86ca70960426efa0160564364d60215b2e7a6ad6b610425e9174d47ab708dc2b75ea428da4248d03042804f00116a9,0x4d46a2e9ab6159a6350f052a7156b5a8dc235a22a4ac5740846828041222da92f2368450dceb95bd5b0dc258109a600c0166e08175d5da8d61063290831489f8b54c274b981818080ae5d95772f6344eacd3a98d038ab5ad4430059628358418ca420cd660a35a5023d5b2fc95b4dd6340ee109113f161a52b0859d46a26ad85,0x571b5672aee5684b02134c058858835840cb41d0849a92f2368450bc23cca882834a5a10c2829537a3775d5d2de2e33a179e11e6ddcab35c55ad6a2188a4d46a1e9ab5ad84681ad29082cd8c17cdef0f4d5ad6c32b5827789812a0ab2d71ac2065a1719d2dceb15cd5d0bd1b0d80da7492d34d5044acc71c02908008860a64c1,0xc3050142360da11437655bcbe2b54dd6f56c3705f0cf173ea161a52c085d406e7591a3c25ceb7ab62b0d80da7492d34d5044ad55d6cc71c02909113f0110870a02930dc872eaed63795772b424268d0394ac216411020a893860be6f357424092d8049a8d43dad6c374d5caa1a36eeae97a9d408a5d155a3a8d43dad6c371ad,0xb31c403805212227e02258a2d0909a340e52b085904454415cdc0dc0303365d156a2f56c6a1cd56d6b260d45d156b5a8ea0107d8cd9385848df63d48da1043745568ea01643bbdad6c371ac36eb565684b02134c05882aa95c6b0819dc2da0da96043c8ae4200b16d49797adad646a1dc6b8ab5ad44504793568246974525324,0x7549ab5ad86111ac20c5813d42dc642c351706254f73d356b5b0d534d32ac08d035b525e5061b01d1ab8bc02120228708b0d2968430c5b08bc0b575aa7411ab01182081148f4606042ead2968430c23c800c3848f433cd6b422871ac089d8468d5aa6dbbb2aee4561355a4de598e0a4385040acc70521c282056638290e14102,0x2120508908c88c0ba360434e8436c5b08ab62c246ee9ab5ad85629a06400690e9120b8d85ed6b6dc6b69b8d6a991806254f73d356b5b08d61063185c5cf4d5ad6c2340ea10b973d35635aeae2f0c84845a03abd7b262daa4d5306e95ad53a84260bbc007766e0c80dd61a52c085d306e95bcdb4dc22ab822725c4accb8a8297,0x39ab4161ada92f30d68aae87a8d39f9e1a6055722b21a604852ef0456006721ed6b61ba6ad061ad365610214074f2e869ad6c3aed1b70ea29620e571b81b0d6d49794dd1e01a22b71750c40cd08115a52576a946486408404c7bcd086db8d7610cab14c212d0977b5d89a7bada92f35480e0060066c2b6a4bceb5a8dc6b418ea,0xd6909338040862da92f374d5d08cc394a021043066b7df91c8b49717ab608140c8e77786d6b42287525e6e75e044ef017108974d5d0bd5b0400600676ab6a4bcdceb49c3dce417e3d355b5acada90a25f8eb654661ca5010831bcabb94da0cd0ae85b869bb9d57020c8214074f2e287b5ad871ad76a9a36e00c00cd6b61ba570,0xad08a1c04ba6ad043778914c64105b770aca71bcabb9808450c040b05d4ade01f08e47adad96e35ca4aeeb5b6e55dce358113a18080e200289147a1ad06e35eb5b6e55dc8d8d6044ec013d3e048044965d15423d0a4091b0eb5b6db5b2c965ceb5ad21252706619ae52104065e818672d6f885849c0320371b02175b7745508a,0x4b0661ed3a6ad2940420bd5bbb2aee4b717b14b206c3582743bab6514c0c313f47582701182f36f525e437356aa9b1442f40c096044ff74142eec59382acba6ae855dc458e5d154223c8a2358432e0434ad885849c4e302175b7745508acd39484179c14022191ef2c21956d4979d6b422845008342224825c6bd156d49797b5,0x9b54dceb6d8ea4320a23de40422d8432ac5355c42469bee1752b759a6340d0743d49798ab45483a1ed6b610247fc4e40c5e1e1b1ac089d62758eb04ce1a1c04608a0f90b0bb3bde063c5ad25c603341020189c3de60e40fa180841ee569495dda74d7ab7a4e8372460e620a5a4b8bc585e1de8dd5370ae8f2ef1e0c7807313d0,0x30a0d610b3d0ad290820327c58266bd6b42287525e5d0d027c74410e25641c601ad295842c84081030a383a8300dec6b02277a9cabb959a7ad68450ea4bcac2591ff12310b7d3960cd721c3d41b41186b42546ea3a6d5375d5b2bcd29019088c58558b4a4ae90e0060066c2b42546ef3a4ed2f6b5a8dc91885be9c55963bd8d6,0x8369b8dea4bca0615e40fb6786981141fe1ee3f204a34dab71565ae18f83164e1e1849b6f42aeeca20bd5b125b6368a2b5a432dd35435a08d03d4979bc12a0212022869f3dc6d08618b61159f90f7245271381b02174cf236208a2b43a0060d810bab04c6d833bee350ea75b6ddc2b55e55dc80e52a085574341110b0382413e,0x65c2b1ac20c48d9aba186981680628770c4063c627a20d7779c209ab713e8ee0482809433c0cf838085c74dd2741baead95e2fc694c24d46e15bcdb1b451e855d126b7b4882b5a432cd54d6aa340da103ee1c6d6b4228560578d03fc6947fc7b5ad456b4865ba6ad54681c55a2b40532f0585e1d0917b16098d43e84c19ab557,0xaf42aee20552e8aa111e4d624ada90da360426b0c90e86813e3825842ceb5a1142b6a4bccd5d0ba1a04f857835842cbdad68450ada92f3ab9356aa9b342227c380f5b5b2dc6b86b45040a38173d35435a0ada92f228041fe0c578330d6d4979d08a17ab69b5c63236ee15aae37957730908b7c9468578d582039dca0a3b97e15,0x3b01807bbd355b5acbce3220456b7341065677936aedd35682e868221ed6b42287525e6e1594d4907701806bc01ead9a184833bc9bb8d70908a531434184833bd4d6ab74d5a0b42e158c0341bac378d6044ee55dc8ee5ee0628771542ecdee34e5df6904d146aa8b56b4865186b03116b497113e8eeb834de6318b270558839d,0xbcd1a018b0d296042ec4a60dc109c54300b6a4bc98346c260bb73adeb6b35e012a5e011184dc58694b42186117814ceb54fa178a1ae934b9a34de6dc4a60dc6b1148f458694b421841118c02c34a5a10c308dceb214e42e01d6db98346dd2b5aa6f56c561355a4c3603a6a822546d0311842bb8422763965b5acdc6b8ab5ad45,0xcdd957533572b29082081544bd18f02974d5cacd315422507542dc41a16e330e5734ada92f21379b77574a100c24e4a420e55dc8a08f030ce5add6d2d212652105eadcd5a084021290ba228b3bd0f78b45a52106a774ac56340c100180197576ab6a4bcb7210a5d15916974d5a0cad6a9bd5b34ce012a031bd707766e708b6a4,0xc0bad292aa96c2546ee1cd2f0d58f36ea696dd957722b1986abb4965743409f1091a6f0dad68450ea4bc9021020d296042eb2a3c06e758694b421860116a9c2546812272060b717b169495d098da11c260cc1e0c24e0a13d16d2d2127411a07290820385b8bd8330d6d497909bd5bba6ae572aea43029879808282e64d2b6a4b,0x6340f2aea56d496d94955baba5dc6e2eaed46619a21a23d356b5b08399a762536f73d35635ae8399f7ba57154227f8cec6dc5178254ba6ae8456f634ceb0205830a08f0301285c975d5a4882f56e6ad04b92f04a8f36eecabb9158d035a52557525b4505786f810dc061270414b6ecabb95b525b6525566ad0420918a8d05d5b,0xd03ec86eb0162c53786d6b42287525e4ff19d8db97e5e031553dd357422b7b1a675814b8bce68868973d356b5b0a5c61762536f78786c6b02277b9ba2a8472aea48108106c085d02c19390501293078309e84987a8b8a13cb75c76ab8dc00e0f3ba8218f02050042e3dcababcf4228e9a24882f56f49d06e9ab95281417179b,0xb652554205786f8b4a4aac25468cc3b4965746e0f503100b16b49659495d1a87a92f374add0d03d427c5a525746d08a1d497936c36cb497112480465458694ac216612a35771951684a8d69bd8d69b75d5d299d797bc42274312bd88b020a5a4b8ea4bcbcdbb9569335c55ad6a23681889d869930b8d6eb786c6b022772aee5d,0x311709d930b9d735742f6344ee55dcba00901dcb3d2a5d957533572a2a8f36eeae95f51f52eaed410087a6ad6b610733efc0b9e9aadad641ccd3dceb8aa111b4214556b5a4b2ba1f7087370e8ed72aee46b0849baba57dc2dc5c1a6eaed4a310e5201175d5dae55dc8cc355ac930d94e12c084d301620da1fe07661792c5b525,0xd820d117316d5b525e710505b525e5eaddc6b29c258109a2f869866aadc17edbb561a22c34a5810bb692ca08dc0ca0d43844e116a9a4c26f5b59add15202085ccd4979b8d69a8039e0f05a4b8ea4bcdc6b7ab6030dbae9aa0895aabad98e380222a2180b106d1d08589d8f46d6d4979bb2aee56d2d25956d1266b8ab5ad446d0,0x1c09113f0111f50817576ab424268d0394ac2164570370c06d8148b8dd156a2f56e6ab6b590445445a12c084dc2c17c34c6acd42c34a5810baf5b59add15202d69305cc7adacd7a9b8d68d8b84d4dd6e8a901784b8d6f56c360375b4e9aa0895aabada496998e201c0570370c15c97455a8bd5b9aadad670b01115105f11b1ea,0xd859496b55b9d7c6bcbd06c06600019cb6ebab757ab6c3a9d550d68ba1043d016cbaead6b7500182d00e9907b312f901202f56eeaaa2dc35e58144bc6ef72ade0dc22301347c2d6960438ca0b0778360426ad692b31088416463c1e3251a06b14e21108b4a42cb805d1e86a4559a6300d8753d08216d8ac272bc6b2998e0a420,0x1194a9d7646068b74543e16b48711a0755435a2be63e068194bfd71341a06b14c575301e8410c2546a007120124001a1b0198db80ce5af435a2e8410dcabbab5add4f3320006c1a1e96b55d0821b9d6ab3401e2c1b06060cd472dbaeae97216c662bd3420872db9562b7ab6db94a021040068182a1f0b5a5810e33033c78e648,0x82b55dc6a084561acb8109ab5a4ac9e1a3061066cc88160d7045653dd35442ec8b2343e29a6da0b23a8d031258622d042aac538829a09a0da10438103a787843e6be0eaec8d410aab4a5610b2787c0ad577700ba48a350d86b2acd301d4e11098ac36db75cc7080e90b0f886b830540c448325e1e0416d64b0d48a340d86b54c,0x498a14c681d4d87a1042308349249b4d81629f1d9b36e35ad690ea3160d73614f966dd35442ecaaa36360f4b5aadcab2008e4d5b0bd5b1b021358628c922aa09a312bf71b021c6e55927af73c09a08d1d7ba6a884551a82195eadad690eb1a910674d7c1945959c0784b40b4db565915669bb2330c072968430ca0b0787c0c77,0xaf420862ad6b51001a2608e9349a0bd5baab45d08211c00a2de3b200540761820c22d53126d21c46d08214ac87c5345bc1646b087558610f01d8b78248aa328ce03c221b102d36d76565074661acd3d48510ec184922de0ea30ac308b54ed21246a1c230394a0210400a87c18214ed2c08711803e1122c53174944fa2d692b21,0xad95a90802f901102f36ee758ae37957721b98e2a40dc300014f377349d08218ab510631ee67885de067be730949a50fdd54970af79cab7178375baaadad947105b000868681e4ddcd27450de8410f621522f292ba612b3501f7aa91e0ded38d6e370ad57ad6ea60002c060a87c4e22c53b4b021c6c1499d88de635a6b0ea772,0x9220401b6161f112f2f5282155694a9d766dd1f0978b14c68180f4dc6b6984a8db9d75355e8410c55ad6a2203a42c3e21ae6421e1a32f5045a08555aa608ca54ebb3908f9852ff5d629be0c50a6340ea603d082184a8d28000d158181fa5d7576b8103b30454474b9d6f5b59a96a5c8e973adeadd4eaad1742084b51151eaaad,0x4b58adcab95e359486e1130c7c441c906c081d58a62e80f8f985012c7972aee5c0b441649c6e118688570441c705986a4558a6330ea7a10422b0184e638c000581fa0c2ecabb97807eea87c0801b10b200f46f65bb2aee5629da5810e20f84482006cab4d96ecabb959a6531c0ba4a1c13e80ead692b21498a14c26340d876d6,0x72816ee308d88b5a4328d039485541fe18912d161745aa63584328ba2cd3c08693a4b4201650a534d1e96b156ddd2bc371aca4a534d25ac56ecabb941a4eaa8b5e53a42d4294cc1425f1e5405e96b15baaab6b65cc1225f25ac5501b9d79577280814e83c9079b79c8923527412175d5baea55cd1af56ca5330b8005840ca02f,0x32b0dc55089a277167038e03ab54eaa86b4530c59c716a98ac6d0821b0849004ee68410caa41a37e76a778485e8bef74d5d0cb52acc27c01b0600002407479b7088c38d6532d62b71ac6a0845d0851958ad66994f021340068ac1860d8103af8882a1517576a36040eac53174702c53198753aaa1ad17420840060074fc30857,0x2080cb1287c0d2a82006cc81823f72438a4d5d0bd1badd556d6ca485fc96b1571435bafb9241ba4d5d0892122018a803e0b8901821de2d53ee7a1c546d0821b8d6ab3035eef36cb78d6532b61da4acb1a000c00e8786c418efef608228da35042aac6143dff0c48969bc8368ca348da10a2b24eaa8b5e59bc1062a7739b98d65,0xc06130dcc716070028003003a0762212d07d3790451b56a4869192b0610f0d89608368aa32ada90a2320ed2127f0968b3120fa2565820a2228cab54e921a4661d5516bca20c54cabb91a4cdc95e359486e2a8443b0d13b8b381c901d5aa755435a2cc20fa0fa5b592d60600c539eebabb50756a4845358aed21246d082181ca4,0x2ab0deebabb5c081d4bd18e8a8ab280e25d956f2f56ea7d0d60469dbc6a18e5d5daf43290c28867459f0b34e921a468186e2012f4a3f6373aca03897655bcbd5ba9d0cb66b844c301f15b5db9010031bdd5575a24fe5cc71eaaadad9500f0209f6339dec6e7596e6ae8611881e06b085958a6887c2d490d2340ea7a1042608a,0x6482c103512aaeb40068ac69e03b30d014018c7bdc638ebcc7ad7adacd4a00c63deecab797ab753aab45d0821e041596f021366ae840068ac220c32921a46c081d07c704406a085558a6881745a921a4681d4eaad174208491959658638f5556d6ca80d8cec6e75d6e6ae8400528e84003b4370dc7adad671ada6e5594a561e,0x8c1401b60316c779e01fbaa0e0486d41c2d490d2340460ec3690e24820160e00006612137ade84661e92f36f4dc6b69b8d703a9aaf420862ad6b512c0e090028403836e0335575a004ace04d48518aa11440fa3122c1d9f0e03d555b5b2802b0302476a0e84280d00e23d1bec6e15bac4959a622d24348d432dc0e6ae8652104,0x2084eb18233baaa1100f71b42085694ac2165830bbacd3a49693c1362aa32e2da92f235a5810e2cb8330df10cdc0e1e261d629bc15514d16d4979764661a4e82056f333b101b9576a8d85acb8d640bd5b845850980c561b6dbae638c000585634f3020741f0051c0503fde8215560994c90da87078701346dd60996e921a4680,0x166e51669d24b487a7a1501a75dc2d36d8456a4969004ce422b0d696043894de0a08cb8169b68521f9b58148026721159a653764661d040a8002f08927b0681ad295842ccf62cd3d49794c4540767f70b4db56d4979cfc586b4b021c4a6880ae8ee169b684fb7720bf4f73d554b5aaec17d017d53ada92f366dc6b29bb2330f4,0x5855409a08e4d510c223867eeeea28d3a9ddfb17908070440c02833a240d078c902f46d5158545555f15b525e6925a470bc840386f663240bd1b7c565e4201c071bd8f8e3240bd1b29e04388e17908105975836044e902f46df1014440ce88830c56f1d9443c16a48699e4764681ca420b0da69805c0fc005fa422340d694ac2,0x8f40cf0dac76466182b4105244800540d9f8330c21d083901489c3349699576465e420416102f46d8708b0a0b8c119dc8038c9c7c4817b1a6a5850bc26c534134bb2a8e5698446a081544261e0001f43c43acd835a3d8d6d372af409997655bcbd5b1444584479614693808e3d356b5b099a16dd91ac216606b7a09b0cd25a65,0x8d6f8bb219b81c3b083ad492aad8d83d2d6ab72ac80239356c2f56c4d84585f42a09b34058c9c7664d7a5a65611614f09818001a320d0eb2f32e55daa3d5b14445844616145528102e7b2ad6b791bc8dbe238ac5318b0ee9a0192e2fb043c95ad294bb26bc5b76651898acd063e278180d410ab7d8f8ac53c084d61b4c261f89,0xd08615a52166925a42f0519bb85a6db08ac5878000f1418f8c22b6a43c89aee9a02862666326bc5b764a635040ac0d86b981dc6f31a6a4b0ee9a0284a16192e2e8c385c60979c5f421856a4969974a798c9af16dd9945f63e2b50614f02136c2125850f44c0c1312fd2117c5695a92555310013d8bcada92c258944da0c93a7b,0xc2cbdd0b25ad55f1dbc948616c2d63d2d6ab9d880d4e86130186ee15aaf5add4c0b0a4c1bcc6b4db957156b5a89a261a39349a0bd5baab452c0e2791f1764173d01e8b2a034ebb85a6db08ac53a496905462c07e262431dd34050314942c304bce2e30ac5349e6326bc5b014150a5d919300b972800442e6077db4125d98446,0x690f4d843c49e3d298f46df10012b0f71b42085649da5810e253001ca0e26dba58387ec75c6f4784a63b2300de8daa2f8acd349ea4bc961bd1e50407c90c35c9449e3e20880a1c852498499692e3fbb2ad34a6f16dd91b42085874102ba4e8a1bfbcd8b0c7a5ad5761558f635b4801e030a747c5d9845e14e8ecede6043cd4c6,0xbb2c2a23291d9c94c0869499e1843ab98e4d5b0be3929290aa405acba6ad850f16b2e35902934184c062b78375baaadad947105b10d0d03c89805c0fc444a63d278f16dd9003662da92f2320e07295842c80171070a28eb88e9fba6ad05e8da8af8ad53d08211c28a3ae37a412262c2067f74d5a080de8da8af8ada92f2d3a49,0xf4b5a0c0c0774ad457c56d497969d24b487a6c21e0cd3ef46eead4ba56f88009587b8da1042b24ed2c087129800e50a936dd2c1c3f63b23067de96b41ba56a8be2b34d27a92f25873cb94101f2430d7251508f88220287214d727dec6b4d29dc6b7646d082161d040ae93156a3fb88161974d5b0e82ab2ecab794c220f1948f8,0xb52d25c6ecabb93c63a4a42a892741992ecabb9a34c12d25c52680405a4b8dcab7b1aca5066b96b1561456130d80e638a90370c0a789805c0fc440de7de2ddd50971add9003662da92f2320e07295842c80171070a28ec8e78be8549b6aa064180ee95a8af8ad53d08211c28a3b239e28203e00a56a3b2b0aaa108981ac2067e,0x6043c8500d72541a92c0869e009a4823c0827b9eaaadad97525e4c1190720813ebdc6b08197ab74340202d25c6e7596e6ae86b31100b21ddeb6b2544221eb6b2549e0aeeee0deecabb9c74058d2e0b2a9e8db956f46f021a526204bc49e0af290aa7484b9d5c6d0821280e65cf655ad6f3d026c65c198754bd1b5aa693a34b50,0x45d5daa23a92f222acdce0d0400322675ad25c6ebaba513483c5e6e55cd5ad6c30034c282a16b49717adacd49b09e63bb0b1b759a6b4bd5baab550f046f078bc88d3b7113b6eb54e113596d26350d06609c0e161032f00003bcd73509ae268780590eef5b592ad690e235046a982c980edcdc692e07768f74ae8d305eadc23a9,0xde8260cd5b0b6e0325010126000fd06d08210753ae1e8368410ad53d368dcab79002d692e2f16d274102b5baab454c07e07e5b592cca000830832aad6b6d84561a52b0859819862cd3a496971c504f47a2dac94697419861487a07a5b5928d03d94d94babb5004ba422330d629a4e8205490da893bcde92c086929415586ef02,0x3c02f130b0d295842c9ca2cd3a1ea4bc8c131131e8f464a35040aac534c0574775a925a4661d4f42086dacd530886d47adac94a020056dae0058694ac21668dcab79b6c7a36005c41b42085669a0e925a4f0978f5b5929c09104978094b9cf42a03d16d49795a46a1e9375d5babc498005ad25c6e7151078bc8d43bb2ad35e6,0x29b0831241c02906b0819780019304173d555b5b2c23a90f3648350c405185182ebd8d65373acb7357435e8884c0fa13644e5362e31f3a17a3624ad690e231e2082ebabb5a6cc7c7a36b6a4288cc311585a4869103d6d64af0001e2080691ec6b29024076e6ef36ee958a308ea43c882ebabb519066b96b15818ae52104d1300,0xcabb998120206499577335742f5b59a92021f0f80337655dccd5d0bd5b8dd8418cc000f0d49794c2fa02e02e64ab6a4bcd24b48d43b6b354c2224d3250002e49a64ab6a4bc8c83a4969004ba6a4bc8d4102b5b81d55a280a080a00d848b9eaaadad957f2e75c6f2aee500248485c2e0197a5ac56e55920812e9aba179b72bc6b,0x41d24b4801e0df9daea4bc8d4102aab81ca420ac13088b6c20c59a683a49693c07a003d01f8b48da1042b14c0028cddd6d4979198693a0815baba54c39207e4a264a009945b525e46818017106d082159a683a4969d9c0005e05e5d7576ab6a4bc87a4a264aa83f4baeaed56298da104293a08155584e2ad6b511c1a00504050,0xd880a30a305d7b1aca6e7596e6ae8600e180c8801b01b16b4971bb2aee4091c3019904816b4971b956f635949ae5ac54a62b0dc258109a601c00a4aa2c090bf8248f63594cb58add7574a485fc5c2e0197b1aca65ac56e55caec20c5609844524b480052dfb82e05e05e76a0aad492d3a92f2320eeae9530e48009945b525e46,0x1b42086820556b49594c1ca7a3d1928da10434102ab14ea76d66b28241c26ae844138f80360362e38add3574395772f16ed25673d0f12699280150a8babb51b42085649d040a94eb75568b28241c2c90a32e7596e6ae8600048205c703a17b1aca6e5588018c43dd95772f36cd72d62b692b248d44e038603220b2cbb2aee5ea,0x5a5a39733c3ef7655bcbd5b094851a86bada2b24c56130d80d86d36dbae638b060944c22c040518048f4b58ae3594dd7574a2028c5c48240b8f42f4b58ae3594dcab35da4acac13078a0815001067a150a8ed5691a8205742085649dd5d2e7a6ce00150df9da8da1042b24e8205556538ab5ad44d130000c34208650983944c4,0x6a0915e64cd25ad042772ae2ad6b511c00a0323816d48791f420f3eec6cbdc290956729211456340e52104d130824d1cc66693417ab75568ae03c0f60323c16701a8c399e3a742c33b6cef46fb1b95695ec5ccf0fbdd956f2f56d6a986a888c8359645ac0325a2b0d295042ad60600c83d88806f40e6987078cf0fbbc5be66e5,0x6b758830a1618d3710498484dfac3d8609490d20c8629a90f2112ddd9d18edbb85242982524328ac361318070394ac2164d51f0e08380ecdc41244101fc6703a25042ad61103684308c2127af76767eef4b52ac8ae89410ca2b0d80d60994f021c4b12868c3bc5c03ef2d4aab28320d4108ab14e12c084d302c2710211830190,0x39c8c369e93156a22b83833b6aef018df2109c04409c3f718e0af619ab5978375baaadad947105b10d0d03c9106142c31a6aa0930909a3d80c9f5b521e6921a4601c0e52b08593547c3820e03b35504910406e0ac7c6d0861a0855582653c0871ce461b4f49d14361983825c4d4a091509c0480c03ef21606f5596b59b856abd,0x138c3c43c4bab62ed51138c3c4444bab62ed511aab5adb4362b124411c45588e4f701aa0e23b23b2a2b6b25104711562393dc06a9978388ab11c9e1d911c9ee088e4f1c4472795206e1814f220c2858634d4c126121347b0193eb6a43cd24348c0381ca5610b26a8f87041c0766a60922080dc158f8da10c3410aab04ca7810e,0x8865e0b311c9f101ec20f3ee348b311c9f101c03209fd77345d5b176a3cd625625d5b176a2b1045988e4f880e07b0225bb982a2b6b251a7433432a2b6b250d8822cc4727c422393c7111c9ee03541c0760321c61c6555ad6da3c9823b0af8bb95f1779aead8bb5196a2794190e30e32aadb479d6b5]
def mD:bH fC:=match ox 10 0 517 .e ⟨0,0,rawBits⟩ with | (tb,s)=>pO tb 36 s
def my:bH (cS × eB × cK)->bH fC->cK
 | [],_=>true
 | (v,st,n1) :: ss,t :: ts=>eH v st t&&t.wf&&(!n1||iR t)&&my ss ts
 | _ :: _,[]=>false
def d0:cS × eB × cK:=let u:bI:=⟨.unk,.unk,.unk,.unk,.unk,.unk⟩;(⟨0,0,0,0,0,0,0⟩,⟨⟨u,u,u,u,u,u⟩,.nil,.nil⟩,false)
lemma nz:∀(ss:bH (cS × eB × cK))(ts:bH fC)(i:Nat),
  my ss ts=true->i<ss.length->
  eH (ss.getD i d0).1 (ss.getD i d0).2.1 (ts.getD i .c112)=true/\(ts.getD i .c112).wf=true/\
  ((ss.getD i d0).2.2=true->iR (ts.getD i .c112)=true)
 | [],_,_,_,h=>nomatch h
 | _ :: _,[],_,h,_=>nomatch h
 | (v,st,n1) :: ss,t :: ts,0,h,_=>by
  simp only[my,bL,cZ,jT]at h
  exact⟨h.1.1.1,h.1.1.2,λ hn=>h.1.2.resolve_left (by simp at hn;simp[hn])⟩
 | _ :: ss,_ :: ts,i+1,h,hi=>by
  simp only[my,bL]at h
  exact nz ss ts i h.2 (oV hi)
abbrev U:=cM.unk
abbrev tY:=cM.yes
abbrev N:=cM.no
abbrev K:=gL.cons
abbrev E:=gL.nil
abbrev v3:cS:=⟨0,1,3,4,1,3,5⟩
abbrev v2:cS:=⟨0,1,3,4,2,3,5⟩
abbrev r0:bI:=⟨U,N,U,U,U,U⟩
abbrev r2:bI:=⟨U,U,U,U,N,U⟩
abbrev r3:bI:=⟨U,U,N,U,U,U⟩
abbrev r4:bI:=⟨U,U,U,N,U,U⟩
abbrev r5:bI:=⟨U,U,U,U,U,N⟩
abbrev s1:bI:=⟨tY,tY,tY,N,U,U⟩
abbrev s2:bI:=⟨tY,tY,U,N,tY,U⟩
abbrev s3:bI:=⟨tY,tY,U,N,U,tY⟩
abbrev s4:bI:=⟨tY,U,tY,N,U,tY⟩
abbrev s5:bI:=⟨tY,U,U,N,tY,tY⟩
abbrev s6:bI:=⟨tY,U,tY,N,tY,U⟩
abbrev p0:bI:=⟨tY,N,tY,N,tY,N⟩
abbrev p1:bI:=⟨tY,N,tY,N,N,tY⟩
abbrev p2:bI:=⟨N,tY,N,tY,N,tY⟩
abbrev q0:bI:=⟨tY,N,N,tY,tY,N⟩
abbrev q2:bI:=⟨N,tY,tY,N,N,tY⟩
abbrev m0:gL:=K 2 1 4 E
abbrev m3(a b:bI):cS×eB×cK:=(v3,⟨⟨r0,a,r2,r0,b,r5⟩,m0,E⟩,true)
abbrev m2(a b:bI):cS×eB×cK:=(v2,⟨⟨r0,a,r2,r3,b,r5⟩,m0,E⟩,false)
abbrev b1(o:gL):cS×eB×cK:=(v2,⟨⟨p0,p1,p2,r3,r4,r5⟩,m0,o⟩,true)
abbrev b2(o:gL):cS×eB×cK:=(v2,⟨⟨q0,p1,q2,r3,r4,r5⟩,m0,o⟩,true)
def fL:bH (cS×eB×cK):=[
 (⟨0,1,3,4,1,3,4⟩,⟨⟨r0,s2,r2,r0,s2,r2⟩,m0,E⟩,true),
 m3 s1 s1,m3 s1 s2,m3 s1 s3,m3 s1 s4,m3 s1 s5,
 m3 s2 s2,m3 s2 s3,m3 s2 s4,m3 s2 s5,
 m3 s3 s2,m3 s3 s4,m3 s3 s5,m3 s6 s4,m3 s6 s5,m3 s5 s5,
 m2 s1 s1,m2 s1 s2,m2 s1 s3,m2 s1 s4,m2 s1 s5,m2 s2 s2,m2 s2 s4,m2 s4 s2,
 b1 (K 0 0 2 E),b1 (K 5 0 2 E),b1 (K 2 0 1 (K 2 0 2 (K 2 0 4 E))),
 b1 (K 4 0 1 (K 4 0 2 (K 4 0 5 E))),b1 (K 9 0 1 (K 9 0 2 (K 9 0 3 (K 9 0 4 E)))),
 b1 (K 11 0 1 (K 11 0 2 (K 11 0 3 (K 11 0 5 E)))),
 b2 (K 0 0 2 E),b2 (K 6 0 2 E),b2 (K 9 0 1 (K 9 0 2 (K 9 0 3 (K 9 0 4 E)))),
 b2 (K 13 0 1 (K 13 0 2 (K 13 0 4 (K 13 0 5 E)))),
 b2 (K 1 0 1 (K 1 0 2 (K 1 0 3 E))),b2 (K 4 0 1 (K 4 0 2 (K 4 0 5 E)))]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
theorem ou:my fL mD=true:=rfl
abbrev rt(i:Nat):fC:=mD.getD i .c112
lemma ot(i:Nat)(h:i<36:=by decide):eH (fL.getD i d0).1 (fL.getD i d0).2.1 (rt i)=true:=(nz fL mD i ou h).1
lemma op(i:Nat)(h:i<36:=by decide):(rt i).wf=true:=(nz fL mD i ou h).2.1
lemma qb(i:Nat)(h:i<36:=by decide)(hn:(fL.getD i d0).2.2=true:=by rfl):iR (rt i)=true:=(nz fL mD i ou h).2.2 hn
end DTreeDAG
namespace H1Proof
open SimpleGraph Finset DTreeFast
section LocalBridge
variable {V:Type} [cL V] [bW V]
structure dA (G:SimpleGraph V) [DecidableRel G.Adj] (u v:V) where
 aP:G.A u v
 T:B->V
 dG:∀i:fB,G.A u (T ⟨i.1,aE⟩)
 eG:∀i:fB,G.A v (T ⟨i.1+3,aE⟩)
 iX:G.neighborFinset u={v,T 0,T 1,T 2}
 ji:G.neighborFinset v={u,T 3,T 4,T 5}
 cW:gT T
 fD:∀t,T t≠u
 eR:∀t,T t≠v
namespace dA
variable {G:Z V} [aB G.A]{u v:V} (j:dA G u v)
def Q:Z V where
 Adj a b:=let _:=j;G.A a b/\a≠u/\b≠u/\a≠v/\b≠v
 symm:=⟨λ _ _ h=>⟨h.1.s,h.2.2.1,h.2.1,h.2.2.2.2,h.2.2.2.1⟩⟩
 loopless:=⟨λ _ h=>G.loopless.irrefl _ h.1⟩
instance:aB j.Q.Adj:=λ a b=>inferInstanceAs (Decidable (G.A a b/\a≠u/\b≠u/\a≠v/\b≠v))
lemma p9:j.Q.degree u=0:=by rw[<-aR,li,lm];exact λ w a=>((j.Q.aK u w).l a).2.1 rfl
lemma p7:j.Q.degree v=0:=by rw[<-aR,li,lm];exact λ w a=>((j.Q.aK v w).l a).2.2.2.1 rfl
lemma l5(t:B):¬ G.A (if t.1<3 then v else u) (j.T t):=by
 split_ifs with ht<;>intro h
 {have a:=j.ji▸(G.aK v _).r h;simp only[aV,aO]at a;rcases a with h|h|h|h;exact j.fD t h;all_goals (have:=aU Fin.val (j.cW h);omega)};{have a:=j.iX▸(G.aK u _).r h;simp only[aV,aO]at a;rcases a with h|h|h|h;exact j.eR t h;all_goals (have:=aU Fin.val (j.cW h);omega)}
lemma qV(t:B):G.A (if t.1<3 then u else v) (j.T t):=by split_ifs with h;{exact j.dG ⟨t.1,h⟩};{have a:(⟨(⟨t.1 - 3,aE⟩:fB).val+3,aE⟩:B)=t:=aT (by dsimp;omega);rw[<-a];exact j.eG ⟨t.1 - 3,aE⟩}
lemma rh(J:∀w,G.degree w=4)(t:B):j.Q.degree (j.T t)=3:=by
 rw[<-aR];let c:=if t.1<3 then u else v
 have b:j.Q.neighborFinset (j.T t)=(G.neighborFinset (j.T t)).erase c:=by ext z;rw[dT,bG,dT];have a:=j.l5 t;dsimp only[c];split_ifs at a ⊢;{exact⟨λ h=>⟨h.2.2.1,h.1⟩,λ⟨hz,h⟩=>⟨h,j.fD t,hz,j.eR t,λ r=>a (r▸h.s)⟩⟩};{exact⟨λ h=>⟨h.2.2.2.2,h.1⟩,λ⟨hz,h⟩=>⟨h,j.fD t,λ r=>a (r▸h.s),j.eR t,hz⟩⟩}
 rw[b,jU ((G.aK _ _).r (j.qV t).s),aR,J]
def aY(J:∀w,G.degree w=4)(c:Y V->B)(hc:aD G c):gK where
 S t:=F j.Q c (j.T t)
 M pi x y:=
  let H:=X j.Q c (aW pi).1 (aW pi).2
  x≠y/\H.degree (j.T x)=1/\H.degree (j.T y)=1/\H.aC (j.T x) (j.T y)
 jh t:=by rw[hO (λ a b d (h1:j.Q.A a b) (h2:j.Q.A a d)=>hc a b d h1.1 h2.1),j.rh J t]
 pf _ _ h:=h.1 rfl
 jJ _ _ _ h:=⟨h.1.s,h.2.2.1,h.2.1,h.2.2.2.s⟩
 n7 pi x y z hxy hxz:=j.cW (j9 (fE (λ a b d (h1:j.Q.A a b) (h2:j.Q.A a d)=>hc a b d h1.1 h2.1) _ _)
  hxy.2.1 hxy.2.2.1 hxz.2.2.1 (λ h=>hxy.1 (j.cW h)) (λ h=>hxz.1 (j.cW h)) hxy.2.2.2 hxz.2.2.2)
 n3 pi x y h:=by
  have hc_ext:aD j.Q c:=λ a b d h1 h2=>hc a b d h1.1 h2.1;have hlt:=jL pi;have hd:∀t:B,(X j.Q c (aW pi).1 (aW pi).2).degree (j.T t)=1->
     ((aW pi).1∈F j.Q c (j.T t)↔(aW pi).2∉F j.Q c (j.T t)):=λ t ht=>by
   rw[gN hc_ext]at ht;by_cases h1:(aW pi).1∈F j.Q c (j.T t)<;>
   by_cases h2:(aW pi).2∈F j.Q c (j.T t)<;>simp[h1,h2]
   {
    have hsub:({(aW pi).1,(aW pi).2}:aA B)⊆F j.Q c (j.T t)∩{(aW pi).1,(aW pi).2}:=λ z hz=>fG.r ⟨by simp at hz;rcases hz with rfl|rfl<;>assumption,hz⟩
    have:=cR hsub;rw[eD hlt.ne]at this;omega};{
    have hemp:F j.Q c (j.T t)∩{(aW pi).1,(aW pi).2}=∅:=
      lm.r λ z hz=>by rcases fG.l hz with⟨ha,hb⟩;simp at hb;rcases hb with rfl|rfl<;>contradiction
    rw[hemp,qH]at ht;omega}
  exact⟨hd x h.2.1,hd y h.2.2.1⟩
def eU(a:Y V->B)(f:cS):Prop:=
 (a s(u,v)).1=f.uv/\
 (a s(u,j.T 0)).1=f.u0/\(a s(u,j.T 1)).1=f.u1/\(a s(u,j.T 2)).1=f.u2/\
 (a s(v,j.T 3)).1=f.v0/\(a s(v,j.T 4)).1=f.v1/\(a s(v,j.T 5)).1=f.v2
def jx(c:Y V->B)(f:cS)(b:f.jt=true):Y V->B:=
 have a:f.uv<6/\f.u0<6/\f.u1<6/\f.u2<6/\f.v0<6/\f.v1<6/\f.v2<6:=by simp only[cS.jt,bL,Nat.ble_eq]at b;omega
 λ e=>
  if e=s(u,v) then⟨f.uv,a.1⟩
  else if e=s(u,j.T 0) then⟨f.u0,a.2.1⟩
  else if e=s(u,j.T 1) then⟨f.u1,a.2.2.1⟩
  else if e=s(u,j.T 2) then⟨f.u2,a.2.2.2.1⟩
  else if e=s(v,j.T 3) then⟨f.v0,a.2.2.2.2.1⟩
  else if e=s(v,j.T 4) then⟨f.v1,a.2.2.2.2.2.1⟩
  else if e=s(v,j.T 5) then⟨f.v2,a.2.2.2.2.2.2⟩
  else c e
lemma pm(c:Y V->B)(f:cS)(g:f.jt=true):j.eU (j.jx c f g) f:=by have d:=j.fD;have b:=j.eR;have aP:=j.aP.ne;have a:=j.cW;refine⟨?_,?_,?_,?_,?_,?_,?_⟩<;>simp[jx,bY,aP,aP.symm,d,b,λ t=>(d t).s,λ t=>(b t).s,a.eq_iff]
lemma pl(c:Y V->B)(f:cS)(g:f.jt=true){a b:V}(d:j.Q.A a b):j.jx c f g s(a,b)=c s(a,b):=by simp[jx,bY,d.2.1,d.2.2.1,d.2.2.2.1,d.2.2.2.2]
lemma r8(c:Y V->B)(hc:aD G c)(f:cS)(hf:f.jt=true)(hS:∀i:B,∀hi:f.fW i.1<6,⟨f.fW i.1,hi⟩∉F j.Q c (j.T i)):aD G (j.jx c f hf):=by
 set c':=j.jx c f hf;have t:=j.pm c f hf;have a9:∀a b,j.Q.A a b->c' s(a,b)=c s(a,b):=λ a b=>j.pl c f hf;have d:f.uv≠f.u0/\f.uv≠f.u1/\f.uv≠f.u2/\f.u0≠f.u1/\f.u0≠f.u2/\f.u1≠f.u2/\
      f.uv≠f.v0/\f.uv≠f.v1/\f.uv≠f.v2/\f.v0≠f.v1/\f.v0≠f.v2/\f.v1≠f.v2:=by
   simp only[cS.jt,bL,jT]at hf;refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩<;>intro h<;>simp[h]at hf
 have r:∀i:B,(c' s(if i.1<3 then u else v,j.T i)).1=f.fW i.1:=λ i=>by fin_cases i<;>first | exact t.2.1 | exact t.2.2.1 | exact t.2.2.2.1 | exact t.2.2.2.2.1 | exact t.2.2.2.2.2.1 | exact t.2.2.2.2.2.2
 intro x y z m p aa;have a6:∀{w o a0 a1 a2:V}{c0 c1 c2 c3:Nat},x=w->G.neighborFinset w={o,a0,a1,a2}->(c' s(w,o)).1=c0->(c' s(w,a0)).1=c1->(c' s(w,a1)).1=c2->(c' s(w,a2)).1=c3->
    c0≠c1/\c0≠c2/\c0≠c3/\c1≠c2/\c1≠c3/\c2≠c3->c' s(x,y)≠c' s(x,z):=λ{w o a0 a1 a2 c0 c1 c2 c3} a8 hnf h0 h1 h2 h3 hne a7=>by
   subst a8;have hy:=hnf▸(G.aK x y).r m;have hz:=hnf▸(G.aK x z).r p;simp only[aV,aO]at hy hz;have ab:=aU Fin.val a7;rcases hy with hy|hy|hy|hy<;>rcases hz with hz|hz|hz|hz<;>
    first | exact aa (hy.t hz.s) | (rw[hy,hz]at ab;simp only[h0,h1,h2,h3]at ab;simp_all)
 by_cases a4:x=u;· exact a6 a4 j.iX t.1 t.2.1 t.2.2.1 t.2.2.2.1 ⟨d.1,d.2.1,d.2.2.1,d.2.2.2.1,d.2.2.2.2.1,d.2.2.2.2.2.1⟩
 by_cases q:x=v;· exact a6 q j.ji (aJ▸t.1) t.2.2.2.2.1 t.2.2.2.2.2.1 t.2.2.2.2.2.2 d.2.2.2.2.2.2
 have k:¬ ((y=u\/y=v)/\(z=u\/z=v)):=by
   rintro⟨hy,hz⟩;have ah:G.A u x:=(by rcases hy with rfl|rfl;exact m.s;rcases hz with rfl|rfl;exact p.s;exact P rfl aa);have ad:G.A v x:=(by rcases hy with rfl|rfl;rcases hz with rfl|rfl;exact P rfl aa;exact p.s;exact m.s);have ae:=j.iX▸(G.aK u x).r ah;simp only[aV,aO]at ae;rcases ae with rfl|rfl|rfl|rfl;{exact q rfl};{exact j.l5 0 ad};{exact j.l5 1 ad};{exact j.l5 2 ad}
 have g:∀w:V,(w=u\/w=v)->G.A x w->c' s(x,w)∉F j.Q c x:=λ w hw a8 ac=>by
   have ai:∃i:B,x=j.T i/\w=if i.1<3 then u else v:=by
    rcases hw with hw|hw<;>rw[hw]at a8
    {have h:=j.iX▸(G.aK u x).r a8.s;simp only[aV,aO]at h;rcases h with rfl|rfl|rfl|rfl;exact P rfl q;exact⟨0,rfl,hw⟩;exact⟨1,rfl,hw⟩;exact⟨2,rfl,hw⟩};{have h:=j.ji▸(G.aK v x).r a8.s;simp only[aV,aO]at h;rcases h with rfl|rfl|rfl|rfl;exact P rfl a4;exact⟨3,rfl,hw⟩;exact⟨4,rfl,hw⟩;exact⟨5,rfl,hw⟩}
   obtain⟨i,rfl,rfl⟩:=ai;have hi:f.fW i.1<6:=(by rw[<-r i];exact(c' _).isLt);exact hS i hi ((aT (by rw[aJ];exact r i):c' s(j.T i,_)=⟨f.fW i.1,hi⟩)▸ac)
 by_cases l:y=u\/y=v;{have ag:j.Q.A x z:=⟨p,a4,λ h=>k ⟨l,O h⟩,q,λ h=>k ⟨l,I h⟩⟩;rw[a9 x z ag];intro a7;exact g y l m (aF.r ⟨z,ag,a7.s⟩)};by_cases a5:z=u\/z=v;{have af:j.Q.A x y:=⟨m,a4,λ h=>l (O h),q,λ h=>l (I h)⟩;rw[a9 x y af];intro a7;exact g z a5 p (aF.r ⟨y,af,a7⟩)};{
  rw[a9 x y ⟨m,a4,λ h=>l (O h),q,λ h=>l (I h)⟩,
     a9 x z ⟨p,a4,λ h=>a5 (O h),q,λ h=>a5 (I h)⟩]
  exact hc x y z m p aa}
noncomputable def n4(c:Y V->B)(pi:dD):ℕ:=
 let a:=X j.Q c (aW pi).1 (aW pi).2
 letI:cL a._C:=Fintype.ofFinite _
 letI:DecidablePred (λ K:a._C=>
  cG a K/\a.connectedComponentMk u≠K/\a.connectedComponentMk v≠K):=Classical.decPred _
 (Finset.univ.filter λ K:a._C=>
  cG a K/\a.connectedComponentMk u≠K/\a.connectedComponentMk v≠K).card
omit [bW V] in
lemma mX{H:Z V}[aB H.A]{S:Set V}{w:V}(l:w∈S)(eA:∀z∈S,H.degree z=2)(c:∀z∈S,∀g,H.A z g->g∈S):cG H (H.connectedComponentMk w)/\∀z,H.aC w z->z∈S:=by
 have i:∀z,H.aC w z->z∈S:=λ z ⟨p⟩=>by
  have d:∀{a b:V},H.Walk a b->a∈S->b∈S:=λ q=>by induction q with|nil=>exact id|cons f _ o=>exact λ k=>o (c _ k _ f)
  exact d p l
 exact⟨λ z m=>eA z (i z (hW m.s)),i⟩
lemma mf{H:Z V}[aB H.A](eA:∀w,H.degree w<=2){x:V}(t:H.degree x=1):∃z,z≠x/\H.degree z=1/\H.aC x z:=by
 let C:aA V:=Finset.univ.filter (λ w=>H.aC x w);have r:x∈C:=cP.r ⟨dK _,Reachable.refl x⟩;have c:Even (∑ w∈C,H.degree w):=by
  let i:Z V:={Adj a b:=H.A a b/\a∈C/\b∈C,symm:=⟨λ _ _ h=>⟨h.1.s,h.2.2,h.2.1⟩⟩,loopless:=⟨λ _ h=>H.loopless.irrefl _ h.1⟩};have _:aB i.Adj:=λ a b=>inferInstanceAs (Decidable (H.A a b/\a∈C/\b∈C));have f:∑ w∈C,H.degree w=∑ w:V,i.degree w:=by
   rw[<-Finset.sum_subset (jn C) (λ w _ o=>by
    rw[<-aR,li,lm];exact λ y hy=>o ((i.aK w y).l hy).2.1)]
   refine qG rfl λ w o=>?_;rw[<-aR,<-aR];congr 1;ext y;simp only[dT,i];exact⟨λ m=>⟨m,o,cP.r ⟨dK _,(cP.l o).2.t ⟨Walk.cons m Walk.nil⟩⟩⟩,kX⟩
  rw[f,SimpleGraph.sum_degrees_eq_twice_card_edges];exact even_two_mul _
 have g:∃z∈C.erase x,¬ Even (H.degree z):=by by_contra l;push Not at l;have q:=Finset.even_sum _ l;rw[<-Finset.add_sum_erase C _ r,t]at c;rcases c with⟨a,ha⟩;rcases q with⟨b,hb⟩;omega
 obtain⟨z,k,d⟩:=g;obtain⟨p,s⟩:=bG.l k;have:=eA z;refine⟨z,p,?_,(cP.l s).2⟩;by_contra a4;rcases(by omega:H.degree z=0\/H.degree z=2) with h0|h2;{exact d (h0▸⟨0,rfl⟩)};{exact d (h2▸⟨1,rfl⟩)}
lemma pp(J:∀w,G.degree w=4)(c c':Y V->B)(hc:aD G c)(f0:aD G c')(en:∀a b,j.Q.A a b->c' s(a,b)=c s(a,b))(f:cS)(hm:j.eU c' f)(pi:dD):gC (X G c' (aW pi).1 (aW pi).2)=j.n4 c pi+cJ (fM f pi.1) ((j.aY J c hc).M pi):=by
  set a:=(aW pi).1;set b:=(aW pi).2;set g:=X G c' a b;set d:=X j.Q c a b;have dc:aD j.Q c:=λ x y z h1 h2=>hc x y z h1.1 h2.1;have ba:∀w,g.degree w<=2:=fE f0 a b;have b9:∀w,d.degree w<=2:=fE dc a b;have bs:d<=g:=λ x y h=>⟨h.1.1,by rw[en x y h.1];exact h.2⟩
  have bp:∀w,(w=u\/w=v)->d.degree w=0:=λ w hw=>by
    have:d.degree w<=j.Q.degree w:=(by rw[<-aR,<-aR];exact cR λ z hz=>(j.Q.aK w z).r ((d.aK w z).l hz).1);rcases hw with rfl|rfl;{rw[j.p9]at this;omega};{rw[j.p7]at this;omega}
  have es:=bp u (O rfl);have er:=bp v (I rfl);have ai:∀w,d.degree w=2->g.degree w=2/\∀z,g.A w z↔d.A w z:=λ w eg=>by have bk:d.neighborFinset w⊆g.neighborFinset w:=λ z hz=>(g.aK w z).r (bs ((d.aK w z).l hz));have d5:=cU bk (by rw[aR,aR,eg];exact ba w);exact⟨by rw[<-aR,<-d5,aR,eg],λ z=>by simp only[<-g.mem_neighborFinset,<-d.mem_neighborFinset,d5]⟩
  have ar:∀x y,g.A x y->¬ d.A x y->(x=u\/x=v\/y=u\/y=v):=λ x y h' ez=>by by_contra c8;push Not at c8;have dg:j.Q.A x y:=⟨h'.1,c8.1,c8.2.2.1,c8.2.1,c8.2.2.2⟩;exact ez ⟨dg,by rw[<-en x y dg];exact h'.2⟩
  have b5:∀{w:V},(∀z,g.A w z↔d.A w z)->g.degree w=d.degree w:=λ b8=>by rw[<-aR,<-aR];congr 1;ext z;simp only[dT,b8]
  have au:∀t:B,
      (g.A u (j.T t)\/g.A v (j.T t)->
        g.degree (j.T t)=d.degree (j.T t)+1/\
        ∀z,g.A (j.T t) z↔d.A (j.T t) z\/(z=u/\g.A u (j.T t))\/(z=v/\g.A v (j.T t)))/\
      (¬ g.A u (j.T t)/\¬ g.A v (j.T t)->
        g.degree (j.T t)=d.degree (j.T t)/\∀z,g.A (j.T t) z↔d.A (j.T t) z):=λ t=>by
    have aj:∀z,g.A (j.T t) z↔d.A (j.T t) z\/(z=u/\g.A u (j.T t))\/(z=v/\g.A v (j.T t)):=λ z=>
      ⟨λ h'=>if he:d.A (j.T t) z then O he else by
        rcases ar _ _ h' he with h1|h1|rfl|rfl;{exact P h1 (j.fD t)};{exact P h1 (j.eR t)};{exact I (O ⟨rfl,h'.s⟩)}
        · exact I (I ⟨rfl,h'.s⟩),
       by rintro(he|⟨rfl,h⟩|⟨rfl,h⟩);exact bs he;exact h.s;exact h.s⟩
    have bn:¬ (g.A u (j.T t)/\g.A v (j.T t)):=λ⟨hu,hv⟩=>by have e5:=j.l5 t;split_ifs at e5;exact e5 hv.1;exact e5 hu.1
    refine⟨λ dl=>⟨?_,aj⟩,λ⟨dv,dn⟩=>?_⟩
    {
     have dk:∀w,(∀z,g.A (j.T t) z↔z=w\/d.A (j.T t) z)->¬ d.A (j.T t) w->g.degree (j.T t)=d.degree (j.T t)+1:=λ w f4 dq=>by
       rw[<-aR,<-aR,
         show g.neighborFinset (j.T t)=insert w (d.neighborFinset (j.T t)) from by ext z;simp only[dT,aV,f4 z],
         gX λ hm=>dq ((d.aK _ _).l hm)]
     rcases dl with cl|cn;{exact dk u (λ z=>by rw[aj z];exact⟨by rintro(he|⟨rfl,_⟩|⟨_,h⟩);exact I he;exact O rfl;exact P ⟨cl,h⟩ bn,by rintro(rfl|he);exact I (O ⟨rfl,cl⟩);exact O he⟩) λ h=>h.1.2.2.1 rfl}
     {exact dk v (λ z=>by rw[aj z];exact⟨by rintro(he|⟨_,h⟩|⟨rfl,_⟩);exact I he;exact P ⟨h,cn⟩ bn;exact O rfl,by rintro(rfl|he);exact I (I ⟨rfl,cn⟩);exact O he⟩) λ h=>h.1.2.2.2.2 rfl}};{
     have b8:∀z,g.A (j.T t) z↔d.A (j.T t) z:=λ z=>by rw[aj z];simp[dv,dn]
     exact⟨b5 b8,b8⟩}
  have cc:∀z,z≠u->z≠v->(∀t:B,z≠j.T t)->g.degree z=d.degree z/\∀w,g.A z w↔d.A z w:=λ z ef et cq=>by
    have b8:∀w,g.A z w↔d.A z w:=λ w=>
      ⟨λ h'=>if he:d.A z w then he else by
        rcases ar z w h' he with h1|h1|h1|h1;{exact P h1 ef};{exact P h1 et};{have hm:=j.iX▸(G.aK u z).r (h1▸h').1.s;simp only[aV,aO]at hm;rcases hm with rfl|rfl|rfl|rfl;exact P rfl et;exact P rfl (cq 0);exact P rfl (cq 1);exact P rfl (cq 2)}
        · have hm:=j.ji▸(G.aK v z).r (h1▸h').1.s;simp only[aV,aO]at hm
          rcases hm with rfl|rfl|rfl|rfl;exact P rfl ef;exact P rfl (cq 3);exact P rfl (cq 4);exact P rfl (cq 5),
       λ h=>bs h⟩
    exact⟨b5 b8,b8⟩
  classical
  let:cL g._C:=Fintype.ofFinite _;let:cL d._C:=Fintype.ofFinite _;let bb:=Finset.univ.filter λ K:g._C=>cG g K/\g.connectedComponentMk u≠K/\g.connectedComponentMk v≠K;let ao:=Finset.univ.filter λ K:g._C=>cG g K/\(g.connectedComponentMk u=K\/g.connectedComponentMk v=K);have db:gC g=bb.card+ao.card:=by
    have hc:gC g=(Finset.univ.filter (cG g)).card:=(by unfold gC;convert rfl);rw[hc,<-oN (kF.r λ K h1 h2=>by simp only[bb,ao,cP,dK,true_and]at h1 h2;tauto)]
    congr 1;ext K;simp only[bb,ao,ke,cP,dK,true_and];tauto
  rw[db];have d8:bb.card=j.n4 c pi:=by
    let bv:=Finset.univ.filter λ K:d._C=>cG d K/\d.connectedComponentMk u≠K/\d.connectedComponentMk v≠K;rw[show j.n4 c pi=bv.card by unfold n4;convert rfl];symm
    have cw:∀K,cG d K->∀w,d.connectedComponentMk w=K->
        cG g (g.connectedComponentMk w)/\∀z,g.aC w z->d.connectedComponentMk z=K:=λ K hK w hw=>
      mX (S:={z|d.connectedComponentMk z=K}) hw (λ z hz=>(ai z (hK z hz)).1) (λ z hz z' a7=>(dX ⟨Walk.cons ((ai z (hK z hz)).2 z' |>.l a7) Walk.nil⟩).s.t hz)
    refine qI (λ K _=>K.map (Hom.ofLE bs)) ?_ ?_ ?_
    {
     intro K hK;simp only[bv,cP,dK,true_and]at hK;obtain⟨w,hw⟩:=K.r;have bt:=cw K hK.1 w hw;simp only[bb,cP,dK,true_and,show K.map (Hom.ofLE bs)=g.connectedComponentMk w by rw[<-hw];rfl]
     exact⟨bt.1,λ hu=>hK.2.1 (bt.2 u (hW hu.s)),λ hv=>hK.2.2 (bt.2 v (hW hv.s))⟩}
    {intro dj cu e9 f7 df;simp only[bv,cP,dK,true_and]at cu;obtain⟨eh,cz⟩:=dj.r;obtain⟨e7,cv⟩:=e9.r;rw[<-cz,<-cv]at df;exact(cv.s.t ((cw dj cu.1 eh cz).2 e7 (hW df))).s};{
     intro K' cp;simp only[bb,cP,dK,true_and]at cp;obtain⟨w,hw⟩:=K'.r;refine⟨d.connectedComponentMk w,?_,by rw[<-hw];rfl⟩
     simp only[bv,cP,dK,true_and];have dy:∀z,d.aC w z->d.degree z=2:=λ z a8=>by
       have c7:g.connectedComponentMk z=K':=(dX (let ⟨p⟩:=a8;⟨p.mapLe bs⟩)).s.t hw;have b8:∀y,g.A z y↔d.A z y:=λ y=>
         ⟨λ h'=>if he:d.A z y then he else by
           rcases ar z y h' he with rfl|rfl|rfl|rfl;{exact P c7 cp.2.1};{exact P c7 cp.2.2};{exact P ((dX ⟨Walk.cons h' Walk.nil⟩).s.t c7) cp.2.1}
           · exact P ((dX ⟨Walk.cons h' Walk.nil⟩).s.t c7) cp.2.2,
          λ h=>bs h⟩
       rw[<-cp.1 z c7,<-aR,<-aR];congr 1;ext y;simp only[dT,b8]
     exact⟨λ z hz=>dy z (hW hz.s),λ hu=>by have:=dy u (hW hu.s);omega,λ hv=>by have:=dy v (hW hv.s);omega⟩}
  rw[d8];congr 1;have m:ao.card =
      if g.aC u v then if cG g (g.connectedComponentMk u) then 1 else 0
      else(if cG g (g.connectedComponentMk u) then 1 else 0)+(if cG g (g.connectedComponentMk v) then 1 else 0):=by
    have bk:ao=({g.connectedComponentMk u,g.connectedComponentMk v}:aA g._C).filter (cG g):=(by ext K;simp only[ao,cP,dK,true_and,aV,aO];exact⟨λ⟨h1,h2⟩=>⟨h2.imp Eq.s Eq.s,h1⟩,λ⟨h1,h2⟩=>⟨h2,h1.imp Eq.s Eq.s⟩⟩);rw[bk];by_cases hr:g.aC u v;{rw[dQ hr,<-dX hr,Finset.pair_eq_singleton,qJ,Finset.sum_singleton]};{rw[dC hr,qJ,Finset.sum_pair (λ h=>hr (hW h))]}
  set M:=(j.aY J c hc).M pi;have i:=(j.aY J c hc).jJ pi;have ac:=(j.aY J c hc).n7 pi;have a9:∀x y:B,M x y->∀z,d.aC (j.T x) z->z≠j.T x->z≠j.T y->d.degree z=2:=λ x y hM z ⟨p⟩ bl ck=>by
    have fd:0<d.degree z:=by
      cases hp:p.reverse with
      | nil=>exact P (su (by rw[<-qE,hp];rfl)).s bl
      | @cons _ w _ f6 _=>rw[<-aR];exact dF.r ⟨w,(d.aK z w).r f6⟩
    have:=b9 z;by_contra cf;have e8:d.degree z=1:=aE;exact ck (j9 b9 hM.2.1 hM.2.2.1 e8 (λ h=>hM.1 (j.cW h)) bl.s hM.2.2.2 ⟨p⟩).s
  have ax:∀{x y:B}{wx wy:V},M x y->(wx=u\/wx=v)->(wy=u\/wy=v)->g.A wx (j.T x)->g.A wy (j.T y)->(∀z,d.aC (j.T x) z->g.degree z=2)/\
      (∀z,d.aC (j.T x) z->∀z',g.A z z'->z'=wx\/z'=wy\/d.aC (j.T x) z'):=λ{x y wx wy} hM bq hwy hax hay=>by
    have bx:∀(t:B)(w:V),(w=u\/w=v)->g.A w (j.T t)->g.A u (j.T t)\/g.A v (j.T t):=(by rintro t w (rfl|rfl) h;exact O h;exact I h);have c6:∀(t:B)(w w':V),(w=u\/w=v)->(w'=u\/w'=v)->g.A w (j.T t)->g.A w' (j.T t)->w'=w:=(by rintro t w w' (rfl|rfl) (rfl|rfl) h1 h2;rfl;{exfalso;have h:=j.l5 t;split_ifs at h;exact h h2.1;exact h h1.1};{exfalso;have h:=j.l5 t;split_ifs at h;exact h h1.1;exact h h2.1};{rfl});have di:∀(t:B)(wt:V),(wt=u\/wt=v)->g.A wt (j.T t)->d.aC (j.T x) (j.T t)->
        ∀z',g.A (j.T t) z'->z'=wt\/d.aC (j.T x) z':=λ t wt e4 dt f9 z' cy=>by
      rcases((au t).1 (bx t wt e4 dt) |>.2 z').l cy with he|⟨cy,hu⟩|⟨cy,hv⟩;{exact I (f9.t ⟨Walk.cons he Walk.nil⟩)};{exact O (cy.t (c6 t wt u e4 (O rfl) dt hu))};{exact O (cy.t (c6 t wt v e4 (I rfl) dt hv))}
    refine⟨λ z a8=>?_,λ z a8 z' a7=>?_⟩
    {
     by_cases bl:z=j.T x;· rw[bl,(au x).1 (bx x wx bq hax) |>.1,hM.2.1]
     by_cases ck:z=j.T y;· rw[ck,(au y).1 (bx y wy hwy hay) |>.1,hM.2.2.1]
     exact(ai z (a9 x y hM z a8 bl ck)).1};{
     by_cases bl:z=j.T x;{rcases di x wx bq hax (Reachable.refl _) z' (bl▸a7) with h|h;exact O h;exact I (I h)};by_cases ck:z=j.T y;{rcases di y wy hwy hay hM.2.2.2 z' (ck▸a7) with h|h;exact I (O h);exact I (I h)};exact I (I (a8.t ⟨Walk.cons ((ai z (a9 x y hM z a8 bl ck)).2 z' |>.l a7) Walk.nil⟩))}
  have am:∀(w:V)(x:B),(w=u\/w=v)->g.A w (j.T x)->
      (∀y:B,M x y->(g.A u (j.T y)->¬ cG g (g.connectedComponentMk u))/\
                             (g.A v (j.T y)->¬ cG g (g.connectedComponentMk v)))->
      ¬ cG g (g.connectedComponentMk w):=λ w x hw bq ce cm=>by
    have da:g.A u (j.T x)\/g.A v (j.T x):=(by rcases hw with rfl|rfl;exact O bq;exact I bq);have eu:=(au x).1 da |>.1;have ff:g.degree (j.T x)=2:=cm (j.T x) (dX ⟨Walk.cons bq.s Walk.nil⟩);have dh:d.degree (j.T x)=1:=aE;obtain⟨z,bl,ed,a8⟩:=mf b9 dh;have d4:g.aC w z:=⟨Walk.cons bq (a8.some.mapLe bs)⟩;have fc:g.degree z=2:=cm z (dX d4.s);by_cases cx:∃y:B,z=j.T y
    {
     obtain⟨y,rfl⟩:=cx;have a5:M x y:=⟨λ h=>bl (aU j.T h.s),dh,ed,a8⟩;by_cases hu:g.A u (j.T y);{exact(ce y a5).1 hu (by rw[<-dX (d4.t ⟨Walk.cons hu.s Walk.nil⟩)];exact cm)};by_cases hv:g.A v (j.T y);{exact(ce y a5).2 hv (by rw[<-dX (d4.t ⟨Walk.cons hv.s Walk.nil⟩)];exact cm)};have:=(au y).2 ⟨hu,hv⟩ |>.1;omega}
    {push Not at cx;have:=(cc z (λ h=>by subst h;omega) (λ h=>by subst h;omega) cx).1;omega}
  have a6:∀(w:V)(x:B),(w=u\/w=v)->g.A w (j.T x)->(∀y:B,M x y->¬ g.A u (j.T y)/\¬ g.A v (j.T y))->
      ¬ cG g (g.connectedComponentMk w):=λ w x hw bq ce=>
    am w x hw bq λ y hM=>⟨λ h _=>(ce y hM).1 h,λ h _=>(ce y hM).2 h⟩
  obtain⟨d7,dd⟩:=nd pi;have ab:∀{p q:V}{k:Nat},G.A p q->(c' s(p,q)).1=k->
      (g.A p q↔(aQ k (dU pi.1)||aQ k (dV pi.1))=true):=λ hG hk=>by
    change (G.A _ _/\(c' s(_,_)=a\/c' s(_,_)=b))↔_;rw[and_iff_right hG];simp only[cZ,Nat.beq_eq,<-d7,<-dd,Fin.ext_iff,hk];rfl
  have r:=ab j.aP hm.1;have av:=ab (q:=j.T 0) (j.dG 0) hm.2.1;have b4:=ab (q:=j.T 1) (j.dG 1) hm.2.2.1;have b7:=ab (q:=j.T 2) (j.dG 2) hm.2.2.2.1;have ay:=ab (q:=j.T 3) (j.eG 0) hm.2.2.2.2.1;have az:=ab (q:=j.T 4) (j.eG 1) hm.2.2.2.2.2.1;have b6:=ab (q:=j.T 5) (j.eG 2) hm.2.2.2.2.2.2;have bc:∀z,g.A u z↔(z=v/\g.A u v)\/(z=j.T 0/\g.A u (j.T 0))\/(z=j.T 1/\g.A u (j.T 1))\/(z=j.T 2/\g.A u (j.T 2)):=λ z=>
    ⟨λ h'=>by have hz:=j.iX▸(G.aK u z).r h'.1;simp only[aV,aO]at hz;rcases hz with rfl|rfl|rfl|rfl<;>simp[h'],
     by rintro(⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩)<;>exact h⟩
  have bd:∀z,g.A v z↔(z=u/\g.A u v)\/(z=j.T 3/\g.A v (j.T 3))\/(z=j.T 4/\g.A v (j.T 4))\/(z=j.T 5/\g.A v (j.T 5)):=λ z=>
    ⟨λ h'=>by have hz:=j.ji▸(G.aK v z).r h'.1;simp only[aV,aO]at hz;rcases hz with rfl|rfl|rfl|rfl<;>simp[h',h'.s],
     by rintro(⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩);exact h.s;all_goals exact h⟩
  have bi:∀(w a0 a1 a2 a3:V),G.neighborFinset w={a0,a1,a2,a3}->
      a0≠a1->a0≠a2->a0≠a3->a1≠a2->a1≠a3->a2≠a3->
      g.degree w=(if g.A w a0 then 1 else 0)+(if g.A w a1 then 1 else 0)+(if g.A w a2 then 1 else 0)+(if g.A w a3 then 1 else 0):=λ w a0 a1 a2 a3 fb dr du f8 ds fa ey=>by
    rw[<-aR,show g.neighborFinset w=({a0,a1,a2,a3}:aA V).filter (g.A w) from by
      ext z;rw[dT,cP];exact⟨λ h=>⟨fb▸(G.aK w z).r h.1,h⟩,And.right⟩,
      qJ,qK (by simp[dr,du,f8]),qK (by simp[ds,fa]),qK (by simp[ey]),Finset.sum_singleton];omega
  have d9:=bi u v (j.T 0) (j.T 1) (j.T 2) j.iX (j.eR 0).s (j.eR 1).s (j.eR 2).s (λ h=>P (j.cW h) D) (λ h=>P (j.cW h) D) (λ h=>P (j.cW h) D);have d6:g.degree v=(if g.A u v then 1 else 0)+(if g.A v (j.T 3) then 1 else 0)+(if g.A v (j.T 4) then 1 else 0)+(if g.A v (j.T 5) then 1 else 0):=by have:=bi v u (j.T 3) (j.T 4) (j.T 5) j.ji (j.fD 3).s (j.fD 4).s (j.fD 5).s (λ h=>P (j.cW h) D) (λ h=>P (j.cW h) D) (λ h=>P (j.cW h) D);simpa only[show g.A v u↔g.A u v from ⟨SimpleGraph.Adj.s,SimpleGraph.Adj.s⟩] using this
  have bw:∀(x y:B),g.A u v->g.degree u=2->g.degree v=2->
      (∀z,g.A u z↔z=v\/z=j.T x)->(∀z,g.A v z↔z=u\/z=j.T y)->ao.card=if M x y then 1 else 0:=λ x y ag aq an a4 aa=>by
    rw[m,dQ ⟨Walk.cons ag Walk.nil⟩];by_cases a5:M x y
    {
     obtain⟨hd,hs⟩:=ax a5 (O rfl) (I rfl) ((a4 _).r (I rfl)) ((aa _).r (I rfl));rw[dQ a5,dQ (mX (H:=g) (S:={z|z=u\/z=v\/d.aC (j.T x) z}) (O rfl) (by rintro z (rfl|rfl|a8);exact aq;exact an;exact hd z a8)
       (by rintro z (rfl|rfl|a8) z' a7
           {rcases(a4 z').l a7 with rfl|rfl;exact I (O rfl);exact I (I (Reachable.refl _))};{rcases(aa z').l a7 with rfl|rfl;exact O rfl;exact I (I a5.2.2.2)}
           · exact hs z a8 z' a7)).1]};{
     rw[dC a5,dC];exact a6 u x (O rfl) ((a4 _).r (I rfl)) λ t bh=>
       ⟨λ cl=>by rcases(a4 _).l cl with h1|h2;exact j.eR t h1;exact bh.1 (j.cW h2).s,
        λ cn=>by rcases(aa _).l cn with h1|h2;exact j.fD t h1;exact a5 (j.cW h2▸bh)⟩}
  have l:∀{w w':V}{x y:B},(w=u/\w'=v\/w=v/\w'=u)->
      g.degree w=2->(∀z,g.A w z↔z=j.T x\/z=j.T y)->M x y->
      cG g (g.connectedComponentMk w)/\¬ g.aC w w':=λ{w w' x y} aw d2 ad a5=>by
    obtain⟨hd,hs⟩:=ax a5 (aw.imp kX kX) (aw.imp kX kX) ((ad _).r (O rfl)) ((ad _).r (I rfl));have bt:=mX (H:=g) (S:={z|z=w\/d.aC (j.T x) z}) (O rfl) (by rintro z (rfl|a8);exact d2;exact hd z a8)
      (by rintro z (rfl|a8) z' a7
          {rcases(ad z').l a7 with rfl|rfl;exact I (Reachable.refl _);exact I a5.2.2.2}
          · rcases hs z a8 z' a7 with h|h|h;exact O h;exact O h;exact I h)
    refine⟨bt.1,λ hr=>?_⟩;rcases bt.2 w' hr with d5|ek<;>rcases aw with⟨rfl,rfl⟩|⟨rfl,rfl⟩
    {exact j.aP.ne.s d5};{exact j.aP.ne d5};{have:=a9 x y a5 w' ek (j.eR x).s (j.eR y).s;omega};{have:=a9 x y a5 w' ek (j.fD x).s (j.fD y).s;omega}
  have b3:∀(w w':V)(x y:B),(w=u/\w'=v\/w=v/\w'=u)->
      g.degree w=2->g.degree w'<2->(∀z,g.A w z↔z=j.T x\/z=j.T y)->ao.card=if M x y then 1 else 0:=λ w w' x y aw d2 fe ad=>by
    have ci:¬ cG g (g.connectedComponentMk w'):=λ hc=>by have:=hc w' rfl;omega
    by_cases a5:M x y
    {
     obtain⟨bt,cg⟩:=l aw d2 ad a5;rw[dQ a5,m];rcases aw with⟨rfl,rfl⟩|⟨rfl,rfl⟩;{rw[dC cg,dQ bt,dC ci]};{rw[dC (λ h=>cg h.s),dC ci,dQ bt]}};{
     have dq:¬ cG g (g.connectedComponentMk w):=
       am w x (aw.imp kX kX) ((ad _).r (O rfl)) λ t bh=>by
         rcases aw with⟨rfl,rfl⟩|⟨rfl,rfl⟩;{exact⟨λ h _=>by rcases(ad _).l h with h2|h2;exact bh.1 (j.cW h2).s;exact a5 (j.cW h2▸bh),λ _=>ci⟩}
         {exact⟨λ _=>ci,λ h _=>by rcases(ad _).l h with h2|h2;exact bh.1 (j.cW h2).s;exact a5 (j.cW h2▸bh)⟩}
     rw[dC a5,m];rcases aw with⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>simp only[dq,ci,↓reduceIte,ite_self]}
  have cr:∀(x1 y1 x2 y2:B),x1.1<3->y1.1<3->3<=x2.1->3<=y2.1->x1≠y1->x2≠y2->
      g.degree u=2->g.degree v=2->(∀z,g.A u z↔z=j.T x1\/z=j.T y1)->(∀z,g.A v z↔z=j.T x2\/z=j.T y2)->
      ao.card=if M x1 y1/\M x2 y2 then 2 else if M x1 y1\/M x2 y2\/(M x1 x2/\M y1 y2)\/(M x1 y2/\M y1 x2) then 1 else 0:=λ x1 y1 x2 y2 eo eb ee el co cf aq an a4 aa=>by
    have ah:∀(a2 b2:B),(a2=x2/\b2=y2\/a2=y2/\b2=x2)->M x1 a2->M y1 b2->g.aC u v/\cG g (g.connectedComponentMk u):=λ a2 b2 de dz em=>by
      have bu:∀z,g.A v z↔z=j.T a2\/z=j.T b2:=λ z=>by rw[aa z];rcases de with⟨rfl,rfl⟩|⟨rfl,rfl⟩;rfl;exact or_comm
      obtain⟨f3,ex⟩:=ax dz (O rfl) (I rfl) ((a4 _).r (O rfl)) ((bu _).r (O rfl));obtain⟨f5,ew⟩:=ax em (O rfl) (I rfl) ((a4 _).r (I rfl)) ((bu _).r (I rfl));refine⟨Reachable.t ⟨Walk.cons ((a4 _).r (O rfl)) Walk.nil⟩ (Reachable.t (let ⟨p⟩:=dz.2.2.2;⟨p.mapLe bs⟩) ⟨Walk.cons ((bu _).r (O rfl)).s Walk.nil⟩),
        (mX (H:=g) (S:={z|z=u\/z=v\/d.aC (j.T x1) z\/d.aC (j.T y1) z}) (O rfl) (by rintro z (rfl|rfl|a8|a8);exact aq;exact an;exact f3 z a8;exact f5 z a8)
          (by rintro z (rfl|rfl|a8|a8) z' a7
              {rcases(a4 z').l a7 with rfl|rfl;exact I (I (O (Reachable.refl _)));exact I (I (I (Reachable.refl _)))};{rcases(bu z').l a7 with rfl|rfl;exact I (I (O dz.2.2.2));exact I (I (I em.2.2.2))};{rcases ex z a8 z' a7 with h|h|h;exact O h;exact I (O h);exact I (I (O h))}
              · rcases ew z a8 z' a7 with h|h|h;exact O h;exact I (O h);exact I (I (I h)))).1⟩
    have bf:∀t:B,g.A u (j.T t)\/g.A v (j.T t)->t=x1\/t=y1\/t=x2\/t=y2:=(by rintro t (hu|hv);{rcases(a4 _).l hu with h|h;exact O (j.cW h);exact I (O (j.cW h))};{rcases(aa _).l hv with h|h;exact I (I (O (j.cW h)));exact I (I (I (j.cW h)))});have ak:∀{w:V}{a1 b1 a2 b2:B},(w=u\/w=v)->a1≠b1->(∀z,g.A w z↔z=j.T a1\/z=j.T b1)->(∀t,g.A u (j.T t)\/g.A v (j.T t)->t=a1\/t=b1\/t=a2\/t=b2)->
        ¬ M a1 b1->¬ (M a1 a2/\M b1 b2)->¬ (M a1 b2/\M b1 a2)->¬ cG g (g.connectedComponentMk w):=λ{w a1 b1 a2 b2} hw de ad bx hMab ch ca=>by
      have bk:∀s:B,g.A w (j.T s)->(∀t,M s t->t=a1\/t=b1\/t=a2\/t=b2->False)->¬ cG g (g.connectedComponentMk w):=λ s hs ej=>
        a6 w s hw hs λ t al=>by by_contra h;exact ej t al (bx t (by by_cases hu:g.A u (j.T t);exact O hu;by_cases hv:g.A v (j.T t);exact I hv;exact P ⟨hu,hv⟩ h))
      by_cases h1:M a1 a2
      {
       exact bk b1 ((ad _).r (I rfl)) λ t al ht=>by
         rcases ht with rfl|rfl|rfl|rfl;exact hMab (i _ _ al);exact al.1 rfl;exact de (ac t a1 b1 (i _ _ h1) (i _ _ al));exact ch ⟨h1,al⟩};{
       by_cases h2:M a1 b2
       {
        exact bk b1 ((ad _).r (I rfl)) λ t al ht=>by
          rcases ht with rfl|rfl|rfl|rfl;exact hMab (i _ _ al);exact al.1 rfl;exact ca ⟨h2,al⟩;exact de (ac t a1 b1 (i _ _ h2) (i _ _ al))};{
        exact bk a1 ((ad _).r (O rfl)) λ t al ht=>by
          rcases ht with rfl|rfl|rfl|rfl;exact al.1 rfl;exact hMab al;exact h1 al;exact h2 al}}
    rw[m];by_cases be:M x1 y1<;>by_cases bm:M x2 y2
    {obtain⟨cj,cg⟩:=l (O ⟨rfl,rfl⟩) aq a4 be;obtain⟨dw,_⟩:=l (I ⟨rfl,rfl⟩) an aa bm;simp only[be,bm,cg,cj,dw,and_self,↓reduceIte]};{
     obtain⟨cj,cg⟩:=l (O ⟨rfl,rfl⟩) aq a4 be;have ct:=ak (I rfl) cf aa (λ t ht=>by rcases bf t ht with h|h|h|h;exact I (I (O h));exact I (I (I h));exact O h;exact I (O h)) bm (λ h=>by have:=aU Fin.val (ac x1 y1 x2 be (i _ _ h.1));omega) (λ h=>by have:=aU Fin.val (ac y1 x1 x2 (i _ _ be) (i _ _ h.1));omega)
     simp only[be,bm,cg,cj,ct,and_false,true_or,↓reduceIte,add_zero]};{
     obtain⟨dw,cg⟩:=l (I ⟨rfl,rfl⟩) an aa bm;have d1:=ak (O rfl) co a4 bf be (λ h=>by have:=aU Fin.val (ac x2 y2 x1 bm (i _ _ h.1));omega) (λ h=>by have:=aU Fin.val (ac y2 x2 x1 (i _ _ bm) (i _ _ h.1));omega)
     simp only[be,bm,show ¬ g.aC u v from λ h=>cg h.s,d1,dw,false_and,false_or,true_or,↓reduceIte,zero_add]};{
     by_cases ch:M x1 x2/\M y1 y2;{obtain⟨hr,cj⟩:=ah x2 y2 (O ⟨rfl,rfl⟩) ch.1 ch.2;rw[dQ hr,dQ cj,dC (λ h=>be h.1),dQ (I (I (O ch)))]};{
      by_cases ca:M x1 y2/\M y1 x2;{obtain⟨hr,cj⟩:=ah y2 x2 (I ⟨rfl,rfl⟩) ca.1 ca.2;rw[dQ hr,dQ cj,dC (λ h=>be h.1),dQ (I (I (I ca)))]};{
       have d1:=ak (O rfl) co a4 bf be ch ca;have ct:=ak (I rfl) cf aa (λ t ht=>by rcases bf t ht with h|h|h|h;exact I (I (O h));exact I (I (I h));exact O h;exact I (O h)) bm (λ⟨a,b⟩=>ch ⟨i _ _ a,i _ _ b⟩) (λ⟨a,b⟩=>ca ⟨i _ _ b,i _ _ a⟩)
       simp only[be,bm,ch,ca,d1,ct,false_and,false_or,↓reduceIte,ite_self,add_zero]}}}
  have bz:=ba u;have cd:=ba v;let p3 (i0 i1 i2:Nat):cK->cK->cK->Nat × Nat
    | true,true,false=>(i0,i1) | true,false,true=>(i0,i2) | false,true,true=>(i1,i2) | _,_,_=>(9,9)
  let x3 (i0 i1 i2:Nat):cK->cK->cK->Nat
    | true,false,false=>i0 | false,true,false=>i1 | false,false,true=>i2 | _,_,_=>9
  have af:g.degree u=(if(aQ f.uv (dU pi.1)||aQ f.uv (dV pi.1))=true then 1 else 0)+(if(aQ f.u0 (dU pi.1)||aQ f.u0 (dV pi.1))=true then 1 else 0)+(if(aQ f.u1 (dU pi.1)||aQ f.u1 (dV pi.1))=true then 1 else 0)+(if(aQ f.u2 (dU pi.1)||aQ f.u2 (dV pi.1))=true then 1 else 0):=by simp only[d9,r,av,b4,b7]
  have ae:g.degree v=(if(aQ f.uv (dU pi.1)||aQ f.uv (dV pi.1))=true then 1 else 0)+(if(aQ f.v0 (dU pi.1)||aQ f.v0 (dV pi.1))=true then 1 else 0)+(if(aQ f.v1 (dU pi.1)||aQ f.v1 (dV pi.1))=true then 1 else 0)+(if(aQ f.v2 (dU pi.1)||aQ f.v2 (dV pi.1))=true then 1 else 0):=by simp only[d6,r,ay,az,b6]
  generalize hbuv:(aQ f.uv (dU pi.1)||aQ f.uv (dV pi.1))=buv at r af ae;generalize hbu0:(aQ f.u0 (dU pi.1)||aQ f.u0 (dV pi.1))=bu0 at av af;generalize hbu1:(aQ f.u1 (dU pi.1)||aQ f.u1 (dV pi.1))=bu1 at b4 af;generalize hbu2:(aQ f.u2 (dU pi.1)||aQ f.u2 (dV pi.1))=bu2 at b7 af;generalize hbv0:(aQ f.v0 (dU pi.1)||aQ f.v0 (dV pi.1))=bv0 at ay ae;generalize hbv1:(aQ f.v1 (dU pi.1)||aQ f.v1 (dV pi.1))=bv1 at az ae;generalize hbv2:(aQ f.v2 (dU pi.1)||aQ f.v2 (dV pi.1))=bv2 at b6 ae;let pu:=p3 (0:B).1 (1:B).1 (2:B).1 bu0 bu1 bu2;let pv:=p3 (3:B).1 (4:B).1 (5:B).1 bv0 bv1 bv2;let xu:=x3 (0:B).1 (1:B).1 (2:B).1 bu0 bu1 bu2;let xv:=x3 (3:B).1 (4:B).1 (5:B).1 bv0 bv1 bv2;have d3:fM f pi.1 =
      if buv=true then if(Nat.ble xu 5&&Nat.ble xv 5)=true then .one xu xv else .zero
      else match Nat.ble pu.1 5,Nat.ble pv.1 5 with
        | true,true=>.two pu.1 pu.2 pv.1 pv.2 | true,false=>.one pu.1 pu.2 | false,true=>.one pv.1 pv.2 | false,false=>.zero:=by
    unfold fM;dsimp only[pu,pv,xu,xv];rw[hbuv,hbu0,hbu1,hbu2,hbv0,hbv1,hbv2];rfl
  rw[d3];have cb:∀(w o:V)(i0 i1 i2:B)(b0 b1 b2:cK),i0≠i1->i0≠i2->i1≠i2->
      ¬ g.A u v->g.degree w<=2->
      g.degree w=0+(if b0=true then 1 else 0)+(if b1=true then 1 else 0)+(if b2=true then 1 else 0)->
      (∀z,g.A w z↔(z=o/\g.A u v)\/(z=j.T i0/\g.A w (j.T i0))\/(z=j.T i1/\g.A w (j.T i1))\/(z=j.T i2/\g.A w (j.T i2)))->
      (g.A w (j.T i0)↔b0=true)->(g.A w (j.T i1)↔b1=true)->(g.A w (j.T i2)↔b2=true)->
      (g.degree w<2/\p3 i0.1 i1.1 i2.1 b0 b1 b2=(9,9))\/
      (∃x y:B,(x=i0\/x=i1\/x=i2)/\(y=i0\/y=i1\/y=i2)/\x≠y/\g.degree w=2/\
        (∀z,g.A w z↔z=j.T x\/z=j.T y)/\p3 i0.1 i1.1 i2.1 b0 b1 b2=(x.1,y.1)):=by
    intro w o i0 i1 i2 b0 b1 b2 dr du ds bo ep dp bj h0 h1 h2;cases b0<;>cases b1<;>cases b2<;>simp only[p3,gO,↓reduceIte]at dp ⊢<;>
      first | omega | exact O ⟨aE,trivial⟩
            | exact I ⟨i1,i2,I (O rfl),I (I rfl),ds,aE,λ z=>by rw[bj];simp only[bo,h0,h1,h2,gO,and_true,and_false,false_or],rfl⟩
            | exact I ⟨i0,i2,O rfl,I (I rfl),du,aE,λ z=>by rw[bj];simp only[bo,h0,h1,h2,gO,and_true,and_false,false_or],rfl⟩
            | exact I ⟨i0,i1,O rfl,I (O rfl),dr,aE,λ z=>by rw[bj];simp only[bo,h0,h1,h2,gO,and_true,and_false,fH,false_or],rfl⟩
  have c9:∀(w o:V)(i0 i1 i2:B)(b0 b1 b2:cK),
      g.A u v->g.degree w<=2->
      g.degree w=1+(if b0=true then 1 else 0)+(if b1=true then 1 else 0)+(if b2=true then 1 else 0)->
      (∀z,g.A w z↔(z=o/\g.A u v)\/(z=j.T i0/\g.A w (j.T i0))\/(z=j.T i1/\g.A w (j.T i1))\/(z=j.T i2/\g.A w (j.T i2)))->
      (g.A w (j.T i0)↔b0=true)->(g.A w (j.T i1)↔b1=true)->(g.A w (j.T i2)↔b2=true)->
      (g.degree w<2/\x3 i0.1 i1.1 i2.1 b0 b1 b2=9)\/
      (∃x:B,g.degree w=2/\(∀z,g.A w z↔z=o\/z=j.T x)/\x3 i0.1 i1.1 i2.1 b0 b1 b2=x.1):=by
    intro w o i0 i1 i2 b0 b1 b2 ag ep dp bj h0 h1 h2;cases b0<;>cases b1<;>cases b2<;>simp only[x3,gO,↓reduceIte]at dp ⊢<;>
      first | omega | exact O ⟨aE,trivial⟩
            | exact I ⟨i2,aE,λ z=>by rw[bj];simp only[ag,h0,h1,h2,gO,and_true,and_false,false_or],rfl⟩
            | exact I ⟨i1,aE,λ z=>by rw[bj];simp only[ag,h0,h1,h2,gO,and_true,and_false,fH,false_or],rfl⟩
            | exact I ⟨i0,aE,λ z=>by rw[bj];simp only[ag,h0,h1,h2,gO,and_true,and_false,fH],rfl⟩
  cases buv
  {
   have bo:¬ g.A u v:=(by simp[r]);simp only[gO,↓reduceIte]at af ae ⊢;rcases cb u v 0 1 2 bu0 bu1 bu2 D D D bo bz af bc av b4 b7 with⟨bg,ec⟩|⟨x1,y1,eo,eb,co,aq,a4,ec⟩<;>
   rcases cb v u 3 4 5 bv0 bv1 bv2 D D D bo cd ae bd ay az b6 with⟨br,ea⟩|⟨x2,y2,ee,el,cf,an,aa,ea⟩<;>
   dsimp only[pu,pv]<;>rw[ec,ea]
   {
    rw[m];have dv:¬ cG g (g.connectedComponentMk u):=λ h=>by have:=h u rfl;omega
    have dn:¬ cG g (g.connectedComponentMk v):=λ h=>by have:=h v rfl;omega
    simp only[dv,dn,↓reduceIte,ite_self];rfl}
   {simp only[show Nat.ble 9 5=false from rfl,ll (show x2.1<=5 by omega),cJ,x2.isLt,y2.isLt,↓reduceDIte];exact b3 v u x2 y2 (I ⟨rfl,rfl⟩) an bg aa};{simp only[ll (show x1.1<=5 by omega),show Nat.ble 9 5=false from rfl,cJ,x1.isLt,y1.isLt,↓reduceDIte];exact b3 u v x1 y1 (O ⟨rfl,rfl⟩) aq br a4};{
    simp only[ll (show x1.1<=5 by omega),ll (show x2.1<=5 by omega),cJ,x1.isLt,y1.isLt,x2.isLt,y2.isLt,↓reduceDIte];exact cr x1 y1 x2 y2 (by rcases eo with rfl|rfl|rfl<;>decide) (by rcases eb with rfl|rfl|rfl<;>decide) (by rcases ee with rfl|rfl|rfl<;>decide) (by rcases el with rfl|rfl|rfl<;>decide) co cf aq an a4 aa}};{
   have ag:g.A u v:=(by simp[r]);simp only[↓reduceIte]at af ae ⊢;have dx:(g.degree u<2\/g.degree v<2)->ao.card=0:=λ ev=>by rw[m,dQ ⟨Walk.cons ag Walk.nil⟩,dC λ h=>by rcases ev with h1|h2;exact P (h u rfl) aE;exact P (h v (dX ⟨Walk.cons ag.s Walk.nil⟩)) aE]
   rcases c9 u v 0 1 2 bu0 bu1 bu2 ag bz af bc av b4 b7 with⟨bg,e6⟩|⟨x,aq,a4,e6⟩<;>
   rcases c9 v u 3 4 5 bv0 bv1 bv2 ag cd ae bd ay az b6 with⟨br,ei⟩|⟨y,an,aa,ei⟩<;>
   simp only[xu,xv,e6,ei];{exact dx (O bg)};{exact dx (O bg)};{simp only[show Nat.ble 9 5=false from rfl,Bool.and_false,gO,↓reduceIte];exact dx (I br)};{
    simp only[ll (show x.1<=5 by omega),ll (show y.1<=5 by omega),Bool.and_self,↓reduceIte,cJ,x.isLt,y.isLt,↓reduceDIte];exact bw x y ag aq an a4 aa}}
lemma o1(J:∀w,G.degree w=4)(c:Y V->B)(d:aD G c)(l f:cS)(m:j.eU c l)(g:f.jt=true)(o:∀i:B,∀p:f.fW i.1<6,⟨f.fW i.1,p⟩∉(j.aY J c d).S i)(q:∑ pi:dD,cJ (fM f pi.1) ((j.aY J c d).M pi)<∑ pi:dD,cJ (fM l pi.1) ((j.aY J c d).M pi)):aD G (j.jx c f g)/\bT G (j.jx c f g)<bT G c:=by
 have k:=j.r8 c d f g o;refine⟨k,?_⟩;unfold bT;simp_rw [λ pi=>j.pp J c (j.jx c f g) d k (λ a b=>j.pl c f g) f (j.pm c f g) pi,
  λ pi=>j.pp J c c d d (λ _ _ _=>rfl) l m pi,Finset.sum_add_distrib]
 omega
end dA
end LocalBridge
end H1Proof
namespace H1Proof
open SimpleGraph Finset DTreeFast DTreeDAG
section TriFreeC112
variable {V:Type} [cL V] [bW V]
lemma pI{G:Z V}[aB G.A]{u v:V}(b:dA G u v)(J:∀w,G.degree w=4){c:Y V->B}(p:aD G c){j:cS}(m:b.eU c j){st:eB}{t:fC}(d:st.dY (b.aY J c p))(k:t.wf=true)(i:iR t=true)(g:eH j st t=true):∃o:Y V->B,aD G o/\bT G o<bT G c:=by obtain⟨f,a,q,l⟩:=rN d k i g;exact⟨b.jx c f a,b.o1 J c p j f m a q l⟩
lemma rk{G:Z V}[aB G.A]{u v:V}(a:dA G u v)(J:∀w,G.degree w=4){c:Y V->B}(j:aD G c){g:cS}(k:a.eU c g){st:eB}{t:fC}(b:st.dY (a.aY J c j))(i:t.wf=true)(d:eH g st t=true):(∃l:Y V->B,aD G l/\bT G l<bT G c)\/mu (a.aY J c j):=
 (rz b i d).imp (λ⟨f,hprop,hS,hlt⟩=>⟨a.jx c f hprop,a.o1 J c j g f k hprop hS hlt⟩) id
def dA.iM{G:Z V}[aB G.A]{u v:V}(cfg:dA G u v):dA G v u where
 aP:=cfg.aP.symm
 T t:=cfg.T (match t.1 with | 0=>3 | 1=>4 | 2=>5 | 3=>0 | 4=>1 | _=>2)
 dG i:=by fin_cases i<;>[exact cfg.eG 0;exact cfg.eG 1;exact cfg.eG 2]
 eG i:=by fin_cases i<;>[exact cfg.dG 0;exact cfg.dG 1;exact cfg.dG 2]
 iX:=cfg.ji
 ji:=cfg.iX
 cW i j h:=by have:=cfg.cW h;fin_cases i<;>fin_cases j<;>simp_all
 fD _:=cfg.eR _
 eR _:=cfg.fD _
def dA.l7{G:Z V}[aB G.A]{u v:V}(cfg:dA G u v):dA G u v where
 aP:=cfg.aP
 T t:=cfg.T (match t.1 with | 0=>2 | 1=>1 | 2=>0 | 3=>3 | 4=>4 | _=>5)
 dG i:=by fin_cases i<;>[exact cfg.dG 2;exact cfg.dG 1;exact cfg.dG 0]
 eG i:=by fin_cases i<;>[exact cfg.eG 0;exact cfg.eG 1;exact cfg.eG 2]
 iX:=by rw[cfg.iX];ext z;simp only[aV,aO];tauto
 ji:=cfg.ji
 cW i j h:=by have:=cfg.cW h;fin_cases i<;>fin_cases j<;>simp_all
 fD _:=cfg.fD _
 eR _:=cfg.eR _
def dA.mh{G:Z V}[aB G.A]{u v:V}(cfg:dA G u v):dA G u v where
 aP:=cfg.aP
 T t:=cfg.T (match t.1 with | 0=>0 | 1=>1 | 2=>2 | 3=>5 | 4=>4 | _=>3)
 dG i:=by fin_cases i<;>[exact cfg.dG 0;exact cfg.dG 1;exact cfg.dG 2]
 eG i:=by fin_cases i<;>[exact cfg.eG 2;exact cfg.eG 1;exact cfg.eG 0]
 iX:=cfg.iX
 ji:=by rw[cfg.ji];ext z;simp only[aV,aO];tauto
 cW i j h:=by have:=cfg.cW h;fin_cases i<;>fin_cases j<;>simp_all
 fD _:=cfg.fD _
 eR _:=cfg.eR _
lemma cT{G:Z V}{c:Y V->B}(g:bN B)(j:aD G c):aD G (bP g c):=λ a b d i k f h=>j a b d i k f (g.i h)
lemma k7{G:Z V}[aB G.A](c:Y V->B)(b:bN B)(h:∃a,aD G a/\bT G a<bT G (bP b c)):∃a,aD G a/\bT G a<bT G c:=by obtain⟨a,f,d⟩:=h;exact⟨bP b.s a,cT b.s f,by rw[n9 G a b.s,<-n9 G c b];exact d⟩
lemma gG{H:Z V}[aB H.A](c:Y V->B)(a:bN B)(w:V):F H (bP a c) w=(F H c w).image a:=by ext col;simp only[aF,dE,bP];exact⟨λ⟨z,hz,h⟩=>⟨c s(w,z),⟨z,hz,rfl⟩,h⟩,λ⟨_,⟨z,hz,rfl⟩,h⟩=>⟨z,hz,h⟩⟩
lemma jA{b a:Z V}[aB b.A][aB a.A](h:b=a)(w:V):b.degree w=a.degree w:=by subst h;simp only[<-aR];congr 1;ext z;simp
lemma od{b a:Z V}[aB b.A][aB a.A](h:b=a)(c:Y V->B)(w:V):F b c w=F a c w:=by ext col;simp only[aF,h]
lemma mw{H:Z V}[aB H.A](c:Y V->B)(d:bN B){a b:B}(f:d a=a)(g:d b=b):X H (bP d c) a b=X H c a b:=by
 ext x y;simp only[X,bP];exact⟨λ⟨hxy,hc⟩=>⟨hxy,hc.imp (λ h=>d.i (h.t f.s)) (λ h=>d.i (h.t g.s))⟩,
  λ⟨hxy,hc⟩=>⟨hxy,hc.imp (λ h=>by rw[h,f]) (λ h=>by rw[h,g])⟩⟩
lemma gF{c:Y V->B}{b:bN B}{e:Y V}{a d:Nat}(h:(c e).1=a)(h1:a<6:=by decide)(hs:(b ⟨a,h1⟩).1=d:=by decide) :
  (bP b c e).1=d:=by
 simp only[bP];rw[show c e=⟨a,h1⟩ from aT h];exact hs
lemma nb{H:Z V}[aB H.A]{c:Y V->B}{f:bN B}{w:V}{a b:aA B}(g:F H c w=a)(d:a.image f=b:=by decide) :
 F H (bP f c) w=b:=by rw[gG,g,d]
omit [bW V] in
lemma qg{f g:Z V}[aB f.A][aB g.A](m:∀w,f.degree w<=2)(i:∀w,g.degree w<=2)(j:Set V)(l:∀w∈j,¬ cG f (f.connectedComponentMk w))(s:∀w∈j,¬ cG g (g.connectedComponentMk w))(u:∀a b,a∉j->b∉j->(f.A a b↔g.A a b)):gC f=gC g:=by
 have y:∀{c d:Z V}[aB c.A][aB d.A],(∀w,d.degree w<=2)->(∀w∈j,¬ cG c (c.connectedComponentMk w))->(∀a b,a∉j->b∉j->(c.A a b↔d.A a b))->
   ∀(K:c._C),cG c K->∀w,c.connectedComponentMk w=K->
    (∀z,d.aC w z↔c.aC w z)/\cG d (d.connectedComponentMk w):=λ{c d} _ _ hd₂ hb₁ hagree K hK w hw=>by
  have a4:∀x,c.connectedComponentMk x=K->d.degree x=2/\∀z,c.A x z↔d.A x z:=λ x hx=>by
   have a7:c.neighborFinset x⊆d.neighborFinset x:=λ z hz=>by have a6:=(c.aK x z).l hz;exact(d.aK x z).r ((hagree x z (λ h=>hb₁ x h (hx.s▸hK)) (λ h=>hb₁ z h (((dX ⟨Walk.cons a6.s Walk.nil⟩).t hx).s▸hK))).l a6)
   have r:=cU a7 (by rw[aR,aR,hK x hx];exact hd₂ x);exact⟨by rw[<-aR,<-r,aR,hK x hx],λ z=>by simp only[<-c.mem_neighborFinset,<-d.mem_neighborFinset,r]⟩
  have o:∀{Ga Gb:Z V}(hstep:∀a b,c.connectedComponentMk a=K->Ga.A a b->Gb.A a b/\c.A a b)
    {a b:V} (q:Ga.Walk a b),c.connectedComponentMk a=K->Gb.aC a b:=λ{Ga Gb} hstep=>by
   intro a b q;induction q with
   | nil=>exact λ _=>Reachable.refl _
   | cons a9 _ ih=>intro t;have ⟨hb,h1⟩:=hstep _ _ t a9;exact Reachable.t ⟨Walk.cons hb Walk.nil⟩ (ih ((dX ⟨Walk.cons h1.s Walk.nil⟩).t t))
  have aa:∀z,c.aC w z->d.aC w z:=λ z ⟨p⟩=>o (λ _ _ t h=>⟨((a4 _ t).2 _).l h,h⟩) p hw;have a8:∀z,d.aC w z->c.aC w z:=λ z ⟨p⟩=>o (λ _ _ t h=>let h1:=((a4 _ t).2 _).r h;⟨h1,h1⟩) p hw;exact⟨λ z=>⟨a8 z,aa z⟩,λ z hz=>(a4 z ((dX (a8 z (hW hz.s)).s).t hw)).1⟩
 classical
 unfold gC;let:cL f._C:=Fintype.ofFinite _;let:cL g._C:=Fintype.ofFinite _;let:DecidablePred (cG f):=Classical.decPred _;let:DecidablePred (cG g):=Classical.decPred _;refine qI (λ K _=>g.connectedComponentMk K.r.choose) (λ K hK=>cP.r ⟨dK _,(y i l u K (cP.l hK).2 _ K.r.choose_spec).2⟩) (λ K₁ hK₁ k _ r=>K₁.r.choose_spec.s.t ((dX ((y i l u K₁ (cP.l hK₁).2 _ K₁.r.choose_spec).1 _ |>.l (hW r))).t k.r.choose_spec))
  (λ k a5=>by
   obtain⟨w,hw⟩:=k.r;have hs:=y m s (λ a b t hb=>(u a b t hb).s) k (cP.l a5).2 w hw;exact⟨f.connectedComponentMk w,cP.r ⟨dK _,hs.2⟩,
    (dX ((hs.1 _).l (hW (f.connectedComponentMk w).r.choose_spec.s)).s).t hw⟩)
lemma pH{g i:Z V}[aB g.A][aB i.A](d:Set V)(k:∀w∈d,g.degree w<=1)(l:∀w∈d,i.degree w<=1)(a5:∀a b,a∉d->b∉d->(g.A a b↔i.A a b)){x y:V}(hx:x∉d)(hy:y∉d):g.aC x y↔i.aC x y:=by
 have o:∀{c f:Z V}[aB c.A][aB f.A],
   (∀w∈d,c.degree w<=1)->(∀a b,a∉d->b∉d->(c.A a b↔f.A a b))->c.aC x y->f.aC x y:=λ{c f} _ _ hb₁ hagree ⟨p⟩=>by
  set q:=p.toPath;have u:∀z∈q.1.support,z∉d:=λ z hz r=>by
   by_cases a4:z=x;· exact hx (a4▸r)
   by_cases a8:z=y;· exact hy (a8▸r)
   have s:=oI q.1 hz;cases hq1r:(q.1.takeUntil z hz).reverse with
   | nil=>exact a4 rfl
   | @cons _ j _ a9 _=>
    cases hq2:q.1.dropUntil z hz with
    | nil=>exact a8 rfl
    | @cons _ m _ aa _=>
     have a6:j≠m:=λ ac=>by
      subst ac;have a7:=q.2.N;rw[<-s,qC,nF]at a7;exact a7.2.2 j (by rw[<-m8,<-oH,hq1r];simp[kD])
       j (by rw[hq2];simp[kD]) rfl
     have ab:=cR (show({j,m}:aA V)⊆c.neighborFinset z from λ t ht=>by
      simp only[aV,aO]at ht;rcases ht with rfl|rfl<;>exact(c.aK z _).r ‹_›)
     rw[eD a6,aR]at ab;have:=hb₁ z r;omega
  exact⟨q.1.transfer f λ e he=>by
   have ad:=iI q.1 he;induction e using jm with|_ a b=>exact(hagree a b (u a (iS q.1 he)) (u b (oK q.1 he))).l ad⟩
 exact⟨o k a5,o l λ a b ha hb=>(a5 a b ha hb).s⟩
lemma j8{H:Z V}[aB H.A]{c:Y V->B}(l:aD H c)(x:V){a b:B}(f:a≠b)(j:a∉F H c x\/b∉F H c x):(X H c a b).degree x<=1:=by
 rw[gN l];have g:∀k∈({a,b}:aA B),k∉F H c x->(F H c x∩{a,b}).card<=1:=λ k m d=>by
  have:=cR (show F H c x∩{a,b}⊆({a,b}:aA B).erase k from
   λ z i=>bG.r ⟨λ h=>d (h▸(fG.l i).1),(fG.l i).2⟩)
  rw[jU m,eD f]at this;omega
 rcases j with h|h;exact g a dM h;exact g b dM h
set_option maxHeartbeats 400000 in
lemma rp{G:Z V}[aB G.A]{u v:V}(f:dA G u v)(J:∀w,G.degree w=4)(bj:∀a b d,G.A a b->G.A b d->¬ G.A a d)(c:Y V->B)(hc:aD G c)(aq:f.eU c ⟨0,1,3,4,2,3,5⟩)(cr:(f.aY J c hc).S 1={0,2,5})(ba:(0:B)∉(f.aY J c hc).S 2)(ax:(f.aY J c hc).M 2 1 4)(bi:(f.aY J c hc).M 0 0 2)(α:B)(b5:α=2\/α=3)(c9:(f.aY J c hc).S 0={0,α,4})(m g:V)(ak:f.Q.A (f.T 0) m)(b7:c s(f.T 0,m)=0)(ah:f.Q.A (f.T 0) g)(bc:c s(f.T 0,g)=α)(cc:F G c m=(Finset.univ.erase α).erase 4)(ce:F G c g=(Finset.univ.erase 0).erase 4):∃c':Y V->B,aD G c'/\bT G c'<bT G c:=by
  have bw:α≠0:=by rcases b5 with rfl|rfl<;>decide
  have c7:α≠4:=by rcases b5 with rfl|rfl<;>decide
  have cd:m≠g:=λ h=>bw (bc.s.t (h▸b7));have ai:α∉F G c m:=by rw[cc];simp
  have al:(0:B)∉F G c g:=by rw[ce];simp
  have bg:(4:B)∉F G c m:=by rw[cc];simp
  have bn:(4:B)∉F G c g:=by rw[ce];simp
  set l:=eV c (f.T 0) m g;have a4:aD G l:=o8 hc ak.1 ah.1 cd (bc.s▸ai) (b7.s▸al);have aa:l s(f.T 0,m)=α:=by dsimp only[l];rw[iG c cd ak.1.ne,bc]
  have a8:l s(f.T 0,g)=0:=by dsimp only[l];rw[iN c (f.T 0) m g,b7]
  have a6:aD f.Q c:=λ a b d h1 h2=>hc a b d h1.1 h2.1;have y:aD f.Q l:=λ a b d h1 h2=>a4 a b d h1.1 h2.1;have bp:∀{p q:V},(p≠f.T 0/\q≠f.T 0)\/(p≠m/\q≠m/\p≠g/\q≠g)\/(p≠f.T 0/\p≠m/\p≠g)->l s(p,q)=c s(p,q):=λ{p q} h=>
    eC c (λ he=>by rw[bY]at he;rcases h with⟨h1,h2⟩|⟨h1,h2,_,_⟩|⟨h1,h2,_⟩<;>rcases he with⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>contradiction) (λ he=>by rw[bY]at he;rcases h with⟨h1,h2⟩|⟨_,_,h1,h2⟩|⟨h1,_,h2⟩<;>rcases he with⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>contradiction)
  have h7:∀a b,(a=u\/a=v)->l s(a,b)=c s(a,b):=λ a b av=>
    bp (I (I (by rcases av with rfl|rfl;exact⟨(f.fD 0).s,ak.2.2.1.s,ah.2.2.1.s⟩;exact⟨(f.eR 0).s,ak.2.2.2.2.s,ah.2.2.2.2.s⟩)))
  have af:f.eU l ⟨0,1,3,4,2,3,5⟩:=
    ⟨by rw[h7 _ _ (O rfl)];exact aq.1,by rw[h7 _ _ (O rfl)];exact aq.2.1,by rw[h7 _ _ (O rfl)];exact aq.2.2.1,
     by rw[h7 _ _ (O rfl)];exact aq.2.2.2.1,by rw[h7 _ _ (I rfl)];exact aq.2.2.2.2.1,
     by rw[h7 _ _ (I rfl)];exact aq.2.2.2.2.2.1,by rw[h7 _ _ (I rfl)];exact aq.2.2.2.2.2.2⟩
  have ag:F f.Q l (f.T 0)={0,α,4}:=by
    rw[show F f.Q l (f.T 0)=F f.Q c (f.T 0) from by
      ext au;simp only[aF];have ho:∀w,w≠m->w≠g->l s(f.T 0,w)=c s(f.T 0,w):=λ w h1 h2=>bp (I (O ⟨ak.1.ne,h1,ah.1.ne,h2⟩));constructor<;>rintro⟨w,hw,rfl⟩
      {
       by_cases h1:w=m;exact⟨g,ah,bc.t (h1▸aa).s⟩
       by_cases h2:w=g;exact⟨m,ak,b7.t (h2▸a8).s⟩
       exact⟨w,hw,(ho w h1 h2).s⟩}
      · by_cases h1:w=m;exact⟨g,ah,a8.t (h1▸b7).s⟩
        by_cases h2:w=g;exact⟨m,ak,aa.t (h2▸bc).s⟩
        exact⟨w,hw,ho w h1 h2⟩]
    exact c9
  have ab:∀t:B,t≠0->f.T t≠m->f.T t≠g->F f.Q l (f.T t)=F f.Q c (f.T t):=λ t df co cn=>by ext au;simp only[aF,bp (I (I ⟨λ h=>df (f.cW h),co,cn⟩))]
  have a9:∀{x:V},f.Q.A (f.T 0) x->x≠f.T 1/\x≠f.T 2:=λ hx=>
    ⟨λ h=>bj u (f.T 0) (f.T 1) (f.dG 0) (h▸hx.1) (f.dG 1),
     λ h=>bj u (f.T 0) (f.T 2) (f.dG 0) (h▸hx.1) (f.dG 2)⟩
  have ao:(f.aY J l a4).S 1={0,2,5}:=by change F f.Q l (f.T 1)=_;rw[ab 1 D (a9 ak).1.s (a9 ah).1.s];exact cr
  have b9:(0:B)∉(f.aY J l a4).S 2:=by change (0:B)∉F f.Q l (f.T 2);rw[ab 2 D (a9 ak).2.s (a9 ah).2.s];exact ba
  have am:∀{z:V}{k k0:B},f.Q.A (f.T 0) z->l s(f.T 0,z)=k0->k0≠k->
      (∀w,G.A z w->w≠f.T 0->c s(z,w)≠k)->k∉F G l z:=λ{z k k0} hz hcz hk0 hoth hm=>by
    obtain⟨w,de,o⟩:=aF.l hm;by_cases hw:w=f.T 0;{subst hw;rw[aJ,hcz]at o;exact hk0 o};{exact hoth w de hw ((bp (O ⟨hz.1.ne.s,hw⟩)).s.t o)}
  have ar:=am ak aa bw λ w bd hw o=>hc m w (f.T 0) bd ak.1.s hw (o.t (by rw[aJ];exact b7.s));have an:=am ah a8 bw.s λ w bd hw o=>hc g w (f.T 0) bd ah.1.s hw (o.t (by rw[aJ];exact bc.s));have bb:=am ak aa c7 λ w bd _ o=>bg (aF.r ⟨w,bd,o⟩);have be:=am ah a8 D λ w bd _ o=>bn (aF.r ⟨w,bd,o⟩);have b6:∀(cf:Y V->B),cf s(u,f.T 0)=1->F f.Q cf (f.T 0)={0,α,4}->F G cf (f.T 0)={0,α,4,1}:=λ cf cq hS=>by
    ext au;simp only[aF,aV,aO];refine⟨λ⟨w,hw,o⟩=>by
      by_cases bu:w=u;{exact I (I (I (by rw[bu,aJ,cq]at o;exact o.s)))}
      · have hm:au∈({0,α,4}:aA B):=hS▸aF.r ⟨w,⟨hw,f.fD 0,bu,f.eR 0,λ h=>bj u v (f.T 0) f.aP (h▸hw.s) (f.dG 0)⟩,o⟩
        simp only[aV,aO]at hm;rcases hm with h|h|h<;>[left;(right;left);(right;right;left)]<;>exact h,λ bz=>?_⟩
    rcases bz with h|h|h|h<;>rw[h]
    {obtain⟨w,hw,o⟩:=aF.l (hS.symm▸(by simp:(0:B)∈({0,α,4}:aA B)));exact⟨w,hw.1,o⟩};{obtain⟨w,hw,o⟩:=aF.l (hS.symm▸(by simp:α∈({0,α,4}:aA B)));exact⟨w,hw.1,o⟩};{obtain⟨w,hw,o⟩:=aF.l (hS.symm▸(by simp:(4:B)∈({0,α,4}:aA B)));exact⟨w,hw.1,o⟩};{exact⟨u,(f.dG 0).s,by rw[aJ];exact cq⟩}
  have az:∀{H:Z V}{a b:B}{p q:V},p∉({f.T 0}:Set V)->q∉({f.T 0}:Set V)->
      ((X H l a b).A p q↔(X H c a b).A p q):=λ hp hq=>
    and_congr Iff.rfl (by rw[bp (O ⟨hp,hq⟩)])
  have b0:∀{H:Z V}{a b:B}{p q:V},p∉({m,g}:Set V)->q∉({m,g}:Set V)->
      ((X H l a b).A p q↔(X H c a b).A p q):=λ hp hq=>
    and_congr Iff.rfl (by rw[bp (I (O ⟨λ h=>hp (O h),λ h=>hq (O h),λ h=>hp (I h),λ h=>hq (I h)⟩))])
  have bs:bT G l=bT G c:=by
    unfold bT;refine qG rfl λ pi _=>?_;have av:=(jL pi).ne;have br:=jL pi;generalize (aW pi).1=a at av br ⊢;generalize (aW pi).2=b at av br ⊢;have ad:∀{H:Z V}[aB H.A]{w z:V},H.aC w z->H.degree z<=1->¬ cG H (H.connectedComponentMk w):=λ hr hd cv=>by have:=cv _ (dX hr.s);omega
    by_cases ac:a≠0/\b≠0/\a≠α/\b≠α
    {
     have dj:X G l a b=X G c a b:=by
       ext p q;simp only[X];by_cases h1:s(p,q)=s(f.T 0,m);· rw[h1,aa,b7];simp[ac.1.s,ac.2.1.s,ac.2.2.1.s,ac.2.2.2.s]
       by_cases h2:s(p,q)=s(f.T 0,g);· rw[h2,a8,bc];simp[ac.1.s,ac.2.1.s,ac.2.2.1.s,ac.2.2.2.s]
       dsimp only[l];rw[eC c h1 h2]
     simp_rw [dj]};{
     by_cases h3:a∈({0,α,4}:aA B)/\b∈({0,α,4}:aA B)
     {
      have c8:∀(cf:Y V->B)(x:V)(m1 m2:B),m1∉F G cf x->m2∉F G cf x->
          m1∈({0,α,4}:aA B)->m2∈({0,α,4}:aA B)->m1≠m2->a∉F G cf x\/b∉F G cf x:=λ cf x m1 m2 eL fS d2 d7 bt=>by
        by_contra bv;push Not at bv;have d9:=cR (Finset.union_subset (show({a,b}:aA B)⊆{0,α,4} by intro z hz;simp at hz;rcases hz with rfl|rfl;exact h3.1;exact h3.2)
          (show({m1,m2}:aA B)⊆{0,α,4} by intro z hz;simp at hz;rcases hz with rfl|rfl;exact d2;exact d7))
        rw[oN (kF.r λ z h1 h2=>by simp at h1 h2;rcases h1 with rfl | rfl<;>rcases h2 with rfl | rfl<;>first | exact eL bv.1 | exact fS bv.1 | exact eL bv.2 | exact fS bv.2),eD av,eD bt]at d9
        have dn:({0,α,4}:aA B).card<=3:=Finset.card_le_three;omega
      exact qg (fE a4 a b) (fE hc a b) {m,g}
        (by rintro w (hw|hw)<;>rw[hw];exact ad (Reachable.refl _) (j8 a4 m av (c8 l m 0 4 ar bb dM dM D))
            exact ad (Reachable.refl _) (j8 a4 g av (c8 l g α 4 an be dM dM c7)))
        (by rintro w (hw|hw)<;>rw[hw];exact ad (Reachable.refl _) (j8 hc m av (c8 c m α 4 ai bg dM dM c7))
            exact ad (Reachable.refl _) (j8 hc g av (c8 c g 0 4 al bn dM dM D)))
        λ _ _=>b0};{
      have bk:∀(cf:Y V->B)(hp:aD G cf),f.eU cf ⟨0,1,3,4,2,3,5⟩->
          F G cf (f.T 0)={0,α,4,1}->F f.Q cf (f.T 1)={0,2,5}->
          ¬ cG (X G cf a b) ((X G cf a b).connectedComponentMk (f.T 0)):=λ cf hp hm cw cy=>by
        by_cases h4:a∉({0,α,4,1}:aA B)\/b∉({0,α,4,1}:aA B);{exact ad (Reachable.refl _) (j8 hp (f.T 0) av (cw▸h4))};{
         push Not at h4;have ck:(a=0/\b=1)\/(a=1/\b=α):=(by rcases b5 with rfl|rfl<;>revert br ac h3 h4<;>fin_cases a<;>fin_cases b<;>decide);rcases ck with⟨rfl,rfl⟩|⟨rfl,rfl⟩
         {
          exact ad ⟨Walk.cons ⟨(f.dG 0).s,I (by rw[aJ];exact aT hm.2.1)⟩ (Walk.cons ⟨f.aP,O (aT hm.1)⟩ Walk.nil)⟩
            (j8 hp v av (I λ b8=>by
              obtain⟨w,da,o⟩:=aF.l b8;have hw:=f.ji▸(G.aK v w).r da;simp only[aV,aO]at hw;rcases hw with rfl|rfl|rfl|rfl;{rw[aJ]at o;exact P (aU Fin.val o) (by simp[hm.1])};{exact P (aU Fin.val o) (by simp[hm.2.2.2.2.1])};{exact P (aU Fin.val o) (by simp[hm.2.2.2.2.2.1])}
              · exact P (aU Fin.val o) (by simp[hm.2.2.2.2.2.2])))};{
          rcases b5 with rfl|rfl
          {
           exact ad ⟨Walk.cons ⟨(f.dG 0).s,O (by rw[aJ];exact aT hm.2.1)⟩ Walk.nil⟩
             (j8 hp u D (I λ b8=>by
               obtain⟨w,db,o⟩:=aF.l b8;have hw:=f.iX▸(G.aK u w).r db;simp only[aV,aO]at hw;rcases hw with rfl|rfl|rfl|rfl<;>exact P (aU Fin.val o) (by simp[hm.1,hm.2.1,hm.2.2.1,hm.2.2.2.1])))};{
           exact ad ⟨Walk.cons ⟨(f.dG 0).s,O (by rw[aJ];exact aT hm.2.1)⟩ (Walk.cons ⟨f.dG 1,I (aT hm.2.2.1)⟩ Walk.nil)⟩
             (j8 hp (f.T 1) D (O λ b8=>by
               obtain⟨w,hw,o⟩:=aF.l b8;by_cases bu:w=u;{subst bu;rw[aJ]at o;exact P (aU Fin.val o) (by simp[hm.2.2.1])}
               · have h1:(1:B)∈F f.Q cf (f.T 1):=aF.r ⟨w,⟨hw,f.fD 1,bu,f.eR 1,λ h=>bj u v (f.T 1) f.aP (h▸hw.s) (f.dG 1)⟩,o⟩
                 rw[cy]at h1;simp at h1))}}}
      exact qg (fE a4 a b) (fE hc a b) {f.T 0} (by rintro w rfl;exact bk l a4 af (b6 l (aT af.2.1) ag) ao)
        (by rintro w rfl;exact bk c hc aq (b6 c (aT aq.2.1) c9) cr) λ _ _=>az}}
  set a5:=(f.aY J l a4).M;have a7:∀(cf:Y V->B)(x:V)(au:B),au∉F G cf x->au∉F f.Q cf x:=λ cf x au d6 hm=>by obtain⟨w,hw,o⟩:=aF.l hm;exact d6 (aF.r ⟨w,hw.1,o⟩)
  have aj:a5 2 1 4:=by
    have ci:(0:B)∈F f.Q c (f.T 4):=by
      have hd:(X f.Q c 0 3).degree (f.T 4)=1:=ax.2.2.1;rw[gN a6]at hd;have d3:(3:B)∉F f.Q c (f.T 4):=λ hm=>by obtain⟨w,hw,o⟩:=aF.l hm;exact hc (f.T 4) w v hw.1 (f.eG 1).s hw.2.2.2.2 (o.t (by rw[aJ];exact(aT aq.2.2.2.2.2.1).s))
      by_contra dl;have ct:F f.Q c (f.T 4)∩{0,3}=∅:=lm.r λ z hz=>by rcases fG.l hz with⟨h1,h2⟩;simp at h2;rcases h2 with rfl|rfl;exact dl h1;exact d3 h1
      rw[ct,qH]at hd;omega
    have bh:g≠f.T 4:=λ h=>a7 c (f.T 4) 0 (h▸al) ci;have bf:m≠f.T 4:=λ h=>by
      subst h;rcases b5 with cp|cm
      {
       have d8:(X f.Q c 0 3).degree (f.T 0)=1:=(by rw[gN a6,show F f.Q c (f.T 0)={0,α,4} from c9,cp];decide);exact P (f.cW (j9 (fE a6 0 3) ax.2.2.1 ax.2.1 d8 (λ h=>P (f.cW h) D) (λ h=>P (f.cW h) D) ax.2.2.2.s ⟨Walk.cons ⟨ak.s,O (by rw[aJ];exact b7)⟩ Walk.nil⟩)) D}
      {exact(cm▸ai) (aF.r ⟨v,(f.eG 1).s,by rw[aJ];exact aT aq.2.2.2.2.2.1⟩)}
    refine⟨D,by rw[gN y,show F f.Q l (f.T 1)={0,2,5} from ao];decide,
      by rw[gN y,ab 4 D bf.s bh.s,<-gN a6];exact ax.2.2.1,?_⟩
    change (X f.Q l 0 3).aC (f.T 1) (f.T 4);have bl:(X f.Q c 0 3).aC (f.T 1) (f.T 4):=ax.2.2.2;rcases b5 with rfl|rfl
    {
     exact(pH {f.T 0} (by rintro w rfl;rw[gN y,ag];decide) (by rintro w rfl;rw[gN a6,show F f.Q c (f.T 0)={0,2,4} from c9];decide)
       (λ _ _=>az) (λ h=>P (f.cW h) D) (λ h=>P (f.cW h) D)).r bl};{
     exact(pH {m,g} (by rintro w (hw|hw)<;>rw[hw];exact j8 y m D (O (a7 l m 0 ar));exact j8 y g D (I (a7 l g 3 an))) (by rintro w (hw|hw)<;>rw[hw];exact j8 a6 m D (I (a7 c m 3 ai));exact j8 a6 g D (O (a7 c g 0 al))) (λ _ _=>b0) (by rintro(h|h);exact(a9 ak).1 h.s;exact(a9 ah).1 h.s)
       (by rintro(h|h);exact bf h.s;exact bh h.s)).r bl}
  have ae:¬ a5 2 1 2:=λ cu=>
    P (f.cW (j9 (fE y 0 3) aj.2.1 aj.2.2.1 cu.2.2.1 (λ h=>P (f.cW h) D) (λ h=>P (f.cW h) D) aj.2.2.2 cu.2.2.2)) D
  have b4:¬ a5 0 0 2:=λ dd=>by
    set bx:=X f.Q l 0 1;set H:=X f.Q c 0 1;obtain⟨p⟩:=dd.2.2.2;have ch:∀{s t:V}(p:bx.Walk s t),s≠t->∃w,bx.A s w/\∃q':bx.Walk w t,s∉q'.support:=λ{s t} p bt=>by
      rcases p.toPath with⟨qw,dg⟩;cases qw with
      | nil=>exact P rfl bt
      | @cons _ w _ d4 q'=>exact⟨w,d4,q',(eZ.l (eI _ _▸dg.N)).1⟩
    obtain⟨w,cj,q',bm⟩:=ch p (λ h=>P (f.cW h) D);have cg:w=g:=(by rcases cj.2 with dh|cx;{by_contra bt;exact y (f.T 0) w g cj.1 ah bt (dh.t a8.s)};{have hm:(1:B)∈F f.Q l (f.T 0):=aF.r ⟨w,cj.1,cx⟩;rw[ag]at hm;rcases b5 with rfl|rfl<;>simp at hm});have bo:H.aC g (f.T 2):=cg▸⟨q'.transfer H λ e he=>by
      have dk:=iI q' he;induction e using jm with
      | _ p1 p2=>exact(az (λ h=>bm (h▸iS q' he)) (λ h=>bm (h▸oK q' he))).l dk⟩
    have bq:H.aC (f.T 0) g:=bi.2.2.2.t bo.s;have d1:H.degree g<=1:=j8 a6 g D (O (a7 c g 0 al));have cz:0<H.degree g:=by
      obtain⟨r⟩:=bq.s;cases r with
      | nil=>exact P rfl ah.1.ne.s
      | @cons _ z _ d5 _=>rw[<-aR];exact dF.r ⟨z,(H.aK g z).r d5⟩
    have ca:H.degree g=1:=aE;exact(a9 ah).2 (j9 (fE a6 0 1) bi.2.1 bi.2.2.1 ca (λ h=>P (f.cW h) D) ah.1.ne bi.2.2.2 bq).s
  have b3:¬ a5 12 1 4:=λ di=>by have ca:=di.2.1;rw[gN y,show F f.Q l (f.T 1)={0,2,5} from ao]at ca;exact P ca D
  set f0:cS:=⟨0,1,3,4,2,3,5⟩;set ay:cS:=⟨4,1,3,0,2,3,5⟩;have aw:ay.jt=true:=rfl;have c6:∀(j:fB)(au:B),(l s(v,f.T ⟨j.1+3,aE⟩)).1=au.1->au∉F f.Q l (f.T ⟨j.1+3,aE⟩):=λ j au bz hm=>by obtain⟨w,hw,o⟩:=aF.l hm;exact a4 _ w v hw.1 (f.eG j).s hw.2.2.2.2 (o.t (by rw[aJ];exact(aT bz).s))
  have cl:∀i:B,∀hi:ay.fW i.1<6,⟨ay.fW i.1,hi⟩∉(f.aY J l a4).S i:=λ i _=>by
    fin_cases i
    {change (1:B)∉F f.Q l (f.T 0);rw[ag];rcases b5 with rfl|rfl<;>decide};{change (3:B)∉(f.aY J l a4).S 1;rw[ao];decide};{exact b9};{exact c6 0 2 af.2.2.2.2.1};{exact c6 1 3 af.2.2.2.2.2.1};{exact c6 2 5 af.2.2.2.2.2.2}
  have cb:∑ pi:dD,cJ (fM ay pi.1) (a5 pi)<∑ pi:dD,cJ (fM f0 pi.1) (a5 pi):=
    Finset.sum_lt_sum (λ pi _=>by
      fin_cases pi<;>try exact le_rfl
      {change cJ (.one 0 2) (a5 0)<=cJ .zero (a5 0);simp[cJ,b4]};{change cJ (.one 1 2) (a5 2)<=cJ (.one 1 4) (a5 2);simp[cJ,ae,aj]};{change cJ .zero (a5 7)<=cJ (.one 0 2) (a5 7);simp[cJ]}
      · change cJ (.one 1 4) (a5 12)<=cJ (.one 1 2) (a5 12);simp[cJ,b3])
      ⟨2,dK 2,by change cJ (.one 1 2) (a5 2)<cJ (.one 1 4) (a5 2);simp[cJ,ae,aj]⟩
  obtain⟨dc,br⟩:=f.o1 J l a4 f0 ay af aw cl cb;exact⟨f.jx l ay aw,dc,bs▸br⟩
lemma ol{G:Z V}[aB G.A]{u v:V}(d:dA G u v)(J:∀w,G.degree w=4)(c:Y V->B)(hc:aD G c)(pi:dD)(a b:B)(i:aW pi=(a,b)\/aW pi=(b,a))(x:V)(hx:d.Q.A (d.T 0) x)(a4:c s(d.T 0,x)=a)(a5:b∉F G c x)(t:B)(z:t≠0)(a6:x≠d.T t):¬ (d.aY J c hc).M pi 0 t:=λ hM=>by
 have f:aD d.Q c:=λ p q r h1 h2=>hc p q r h1.1 h2.1
 set H:=X d.Q c (aW pi).1 (aW pi).2
 have j:H.A (d.T 0) x:=⟨hx,by rcases i with l|l<;>simp[l,a4]⟩
 have g:b∉F d.Q c x:=λ hm=>by obtain⟨w,hw,y⟩:=aF.l hm;exact a5 (aF.r ⟨w,hw.1,y⟩)
 have k:H.degree x<=1:=j8 f x (jL pi).ne (by rcases i with l|l<;>simp[l,g])
 have m:0<H.degree x:=by rw[<-aR];exact dF.r ⟨d.T 0,(H.aK x (d.T 0)).r j.s⟩
 have o:H.degree x=1:=aE;exact a6 (j9 (fE f _ _) hM.2.1 hM.2.2.1 o (λ h=>z (d.cW h).s) hx.1.ne hM.2.2.2 ⟨Walk.cons j Walk.nil⟩).s
lemma qd {G:Z V} [aB G.A]{u v:V} (f:dA G u v) (J:∀w,G.degree w=4) (av:∀a b d,G.A a b->G.A b d->¬ G.A a d) (c:Y V->B) (hc:aD G c) (ad:f.eU c ⟨0,1,3,4,2,3,5⟩) (az:(f.aY J c hc).M 2 1 4) (α β:B) (ae ab o a9:dD) (aj ai:B) (ax:(f.aY J c hc).S 0={0,α,4}) (b4:(f.aY J c hc).S 1={0,2,5}) (b5:(f.aY J c hc).S 2={1,β,5}) (a8:fR) (i1 i2 i3 i4 i5 i6:Nat) (l:(α=2/\β=3)\/(α=3/\β=2):=by decide)
    (hp1α:aW ae=(1,α):=by rfl) (hp0β:aW ab=(0,β):=by rfl)
    (hpαβ:aW o=(α,β)\/aW o=(β,α):=by decide) (hpα5:aW a9=(α,5):=by rfl)
    (htα:aj.1=(if α=2 then 3 else 4):=by decide) (htβ:ai.1=(if α=2 then 4 else 3):=by decide)
    (hssB_0:(a8.bO 0).dY {0,α,4}:=by intro a5;fin_cases a5<;>simp[cM.hJ,fR.bO,bI.get])
    (hssB_1:(a8.bO 1).dY {0,2,5}:=by intro a5;fin_cases a5<;>simp[cM.hJ,fR.bO,bI.get])
    (hssB_2:(a8.bO 2).dY {1,β,5}:=by intro a5;fin_cases a5<;>simp[cM.hJ,fR.bO,bI.get])
    (hssB_3:a8.bO 3=⟨.unk,.unk,.no,.unk,.unk,.unk⟩:=by rfl)
    (hssB_4:a8.bO 4=⟨.unk,.unk,.unk,.no,.unk,.unk⟩:=by rfl)
    (hssB_5:a8.bO 5=⟨.unk,.unk,.unk,.unk,.unk,.no⟩:=by rfl)
    (hi1:i1<36:=by decide) (hi2:i2<36:=by decide) (hi3:i3<36:=by decide)
    (hi4:i4<36:=by decide) (hi5:i5<36:=by decide) (hi6:i6<36:=by decide)
    (hs1:fL.getD i1 d0=(⟨0,1,3,4,2,3,5⟩,⟨a8,.cons 2 1 4 .nil,.cons 0 0 2 .nil⟩,true):=by rfl)
    (hs2:fL.getD i2 d0=(⟨0,1,3,4,2,3,5⟩,⟨a8,.cons 2 1 4 .nil,.cons ae.1 0 2 .nil⟩,true):=by rfl)
    (hs3:fL.getD i3 d0=(⟨0,1,3,4,2,3,5⟩,⟨a8,.cons 2 1 4 .nil,.cons ab.1 0 1 (.cons ab.1 0 2 (.cons ab.1 0 ai.1 .nil))⟩,true):=by rfl)
    (hs4:fL.getD i4 d0=(⟨0,1,3,4,2,3,5⟩,⟨a8,.cons 2 1 4 .nil,.cons 4 0 1 (.cons 4 0 2 (.cons 4 0 5 .nil))⟩,true):=by rfl)
    (hs5:fL.getD i5 d0=(⟨0,1,3,4,2,3,5⟩,⟨a8,.cons 2 1 4 .nil,.cons o.1 0 1 (.cons o.1 0 2 (.cons o.1 0 3 (.cons o.1 0 4 .nil)))⟩,true):=by rfl)
    (hs6:fL.getD i6 d0=(⟨0,1,3,4,2,3,5⟩,⟨a8,.cons 2 1 4 .nil,.cons a9.1 0 1 (.cons a9.1 0 2 (.cons a9.1 0 aj.1 (.cons a9.1 0 5 .nil)))⟩,true):=by rfl) :
    ∃c':Y V->B,aD G c'/\bT G c'<bT G c:=by
  set m:=f.aY J c hc;have ah:∀(j:fB)(a5:B),(c s(v,f.T ⟨j.1+3,aE⟩)).1=a5.1->a5∉m.S ⟨j.1+3,aE⟩:=λ j a5 b6 hm=>by obtain⟨w,hw,bg⟩:=aF.l hm;exact hc _ w v hw.1 (f.eG j).s hw.2.2.2.2 (bg.t (by rw[aJ];exact(aT b6).s))
  have b7:∀t:B,(a8.bO t.1).dY (m.S t):=λ t=>by
    fin_cases t
    {exact ax▸hssB_0};{exact b4▸hssB_1};{exact b5▸hssB_2};{intro a5;dsimp;rw[hssB_3];fin_cases a5<;>first | trivial | exact ah 0 2 ad.2.2.2.2.1};{intro a5;dsimp;rw[hssB_4];fin_cases a5<;>first | trivial | exact ah 1 3 ad.2.2.2.2.2.1};{intro a5;dsimp;rw[hssB_5];fin_cases a5<;>first | trivial | exact ah 2 5 ad.2.2.2.2.2.2}
  have b9:gL.kl (λ pi x y=>iQ m pi x y) (.cons 2 1 4 .nil):=⟨⟨D,D,D,az⟩,trivial⟩;have an:∀(i:Nat)(hi:i<36)(om:gL),fL.getD i d0=(⟨0,1,3,4,2,3,5⟩,⟨a8,.cons 2 1 4 .nil,om⟩,true)->
      gL.kl (λ pi x y=>¬ iQ m pi x y) om->∃c',aD G c'/\bT G c'<bT G c:=λ i hi om bb bh=>by
    have h1:=ot i hi;have h3:=qb i hi (by rw[bb]);rw[bb]at h1;exact pI f J hc ad ⟨b7,b9,bh⟩ (op i hi) h3 h1
  by_cases ao:m.M 0 0 2
  {
   by_cases aw:m.M ae 0 2
   {
    obtain⟨a7,ac,au⟩:=aF.l (show(0:B)∈m.S 0 by rw[ax];simp);obtain⟨r,a6,ag⟩:=aF.l (show α∈m.S 0 by rw[ax];simp);have k:∀{x:V},f.Q.A (f.T 0) x->x≠f.T 1/\x≠f.T 2:=λ hx=>
      ⟨λ h=>av u (f.T 0) (f.T 1) (f.dG 0) (h▸hx.1) (f.dG 1),
       λ h=>av u (f.T 0) (f.T 2) (f.dG 0) (h▸hx.1) (f.dG 2)⟩
    have a4:r≠f.T aj:=λ h=>by subst h;rcases l with⟨rfl,rfl⟩|⟨rfl,rfl⟩;{rw[show aj=3 from aT (by simpa using htα)]at ag a6;exact hc (f.T 3) (f.T 0) v a6.1.s (f.eG 0).s (f.eR 0) (by rw[aJ,ag,aJ];exact(aT ad.2.2.2.2.1).s)};{rw[show aj=4 from aT (by simpa using htα)]at ag a6;exact hc (f.T 4) (f.T 0) v a6.1.s (f.eG 1).s (f.eR 0) (by rw[aJ,ag,aJ];exact(aT ad.2.2.2.2.2.1).s)}
    have aa:∀{x:V},β∉F G c x->x≠f.T ai:=λ be h=>be (h▸by
      rcases l with⟨rfl,rfl⟩|⟨rfl,rfl⟩;{rw[show ai=4 from aT (by simpa using htβ)];exact aF.r ⟨v,(f.eG 1).s,by rw[aJ];exact aT ad.2.2.2.2.2.1⟩}
      · rw[show ai=3 from aT (by simpa using htβ)];exact aF.r ⟨v,(f.eG 0).s,by rw[aJ];exact aT ad.2.2.2.2.1⟩)
    have am:∀{x:V},(5:B)∉F G c x->x≠f.T 5:=λ bi h=>bi (h▸aF.r ⟨v,(f.eG 2).s,by rw[aJ];exact aT ad.2.2.2.2.2.2⟩);have ay:∀(pi:dD)(a b:B),(aW pi=(a,b)\/aW pi=(b,a))->(x:V)->f.Q.A (f.T 0) x->c s(f.T 0,x)=a->b∉F G c x->(t:B)->x≠f.T t->t≠0->¬ iQ m pi.1 0 t.1:=λ pi a b hp x hx hcx hbx t hxt ht0 ⟨_,_,_,hm⟩=>ol f J c hc pi a b hp x hx hcx hbx t ht0 hxt hm
    by_cases ak:β∈F G c a7
    {
     by_cases ar:(5:B)∈F G c a7
     {
      by_cases af:β∈F G c r
      {
       by_cases aq:(5:B)∈F G c r
       {
        have bc:(0:B)∈F G c a7:=aF.r ⟨f.T 0,ac.1.s,by rw[aJ];exact au⟩
        have ba:(1:B)∈F G c a7:=(by by_contra h;exact ol f J c hc 0 0 1 (O rfl) a7 ac au h 2 D (k ac).2 ao);have b3:α∈F G c r:=aF.r ⟨f.T 0,a6.1.s,by rw[aJ];exact ag⟩
        have b8:(1:B)∈F G c r:=(by by_contra h;exact ol f J c hc ae α 1 (I hp1α) r a6 ag h 2 D (k a6).2 aw);have b0:∀(x:V)(p q:B),p≠q->(Finset.univ.erase p).erase q⊆F G c x->F G c x=(Finset.univ.erase p).erase q:=λ x p q bf bd=>
          (cU bd (by rw[hO hc,J x,jU (bG.r ⟨bf.s,dK q⟩),jU (dK p),iK,jS])).s
        exact rp f J av c hc ad b4 (by rw[b5];rcases l with⟨rfl,rfl⟩ | ⟨rfl,rfl⟩<;>decide) az ao α (l.imp kX kX) ax a7 r ac au a6 ag (b0 a7 α 4 (by rcases l with⟨rfl,rfl⟩ | ⟨rfl,rfl⟩<;>decide) λ z hz=>by rcases l with⟨rfl,rfl⟩ | ⟨rfl,rfl⟩<;>fin_cases z<;>simp only[bG,dK,and_true]at hz<;>first | exact bc | exact ba | exact ak | exact ar | exact P rfl hz.1 | exact P rfl hz.2)
          (b0 r 0 4 D λ z hz=>by rcases l with⟨rfl,rfl⟩ | ⟨rfl,rfl⟩<;>fin_cases z<;>simp only[bG,dK,and_true]at hz<;>first | exact b3 | exact b8 | exact af | exact aq | exact P rfl hz.1 | exact P rfl hz.2)};{
        let g:=ay a9 α 5 (O hpα5) r a6 ag aq;exact an i6 hi6 _ hs6 ⟨g 1 (k a6).1 D,g 2 (k a6).2 D,g aj a4 (by rcases l with⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>intro h<;>rw[h]at htα<;>simp at htα),g 5 (am aq) D,trivial⟩}};{
       have al:r≠f.T 3/\r≠f.T 4:=(by rcases l with⟨rfl,rfl⟩|⟨rfl,rfl⟩;{exact⟨(show aj=3 from aT (by simpa using htα))▸a4,(show ai=4 from aT (by simpa using htβ))▸aa af⟩};{exact⟨(show ai=3 from aT (by simpa using htβ))▸aa af,(show aj=4 from aT (by simpa using htα))▸a4⟩});let g:=ay o α β hpαβ r a6 ag af;exact an i5 hi5 _ hs5 ⟨g 1 (k a6).1 D,g 2 (k a6).2 D,g 3 al.1 D,g 4 al.2 D,trivial⟩}};{
      let g:=ay 4 0 5 (O rfl) a7 ac au ar;exact an i4 hi4 _ hs4 ⟨g 1 (k ac).1 D,g 2 (k ac).2 D,g 5 (am ar) D,trivial⟩}};{
     let g:=ay ab 0 β (O hp0β) a7 ac au ak;exact an i3 hi3 _ hs3 ⟨g 1 (k ac).1 D,g 2 (k ac).2 D,g ai (aa ak) (by rcases l with⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>intro h<;>rw[h]at htβ<;>simp at htβ),trivial⟩}}
   {exact an i2 hi2 _ hs2 ⟨λ⟨_,_,_,hm⟩=>aw hm,trivial⟩}}
  {exact an i1 hi1 _ hs1 ⟨λ⟨_,_,_,hm⟩=>ao hm,trivial⟩}
lemma pV{G:Z V}[aB G.A]{u v:V}(g:dA G u v)(J:∀w,G.degree w=4)(a7:∀a b d,G.A a b->G.A b d->¬ G.A a d)(c:Y V->B)(t:aD G c)(q:g.eU c ⟨0,1,3,4,2,3,5⟩)(x:(g.aY J c t).M 2 1 4)(a5:({0,2,5}:aA B)⊆(g.aY J c t).S 1)(a8:(4:B)∈(g.aY J c t).S 0)(a9:(1:B)∈(g.aY J c t).S 2)(hU:({0,2,3,5}:aA B)⊆(g.aY J c t).S 0∪(g.aY J c t).S 2):∃k:Y V->B,aD G k/\bT G k<bT G c:=by
 set m:=g.aY J c t;have a6:m.S 1={0,2,5}:=(cU a5 (by rw[m.jh 1];decide)).s;have ag:(1:B)∉m.S 0:=λ hm=>by obtain⟨w,hw,ac⟩:=aF.l hm;exact t (g.T 0) w u hw.1 (g.dG 0).s hw.2.2.1 (ac.t (by rw[aJ];exact(aT q.2.1).s))
 have ae:(4:B)∉m.S 2:=λ hm=>by obtain⟨w,hw,ac⟩:=aF.l hm;exact t (g.T 2) w u hw.1 (g.dG 2).s hw.2.2.1 (ac.t (by rw[aJ];exact(aT q.2.2.2.1).s))
 have ak:∀(f:dA G u v)(k:Y V->B)(j:aD G k),f.eU k ⟨0,1,3,4,2,3,5⟩->(f.aY J k j).M 2 1 4->(f.aY J k j).S 0={0,2,4}->(f.aY J k j).S 1={0,2,5}->(f.aY J k j).S 2={1,3,5}->
    ∃y,aD G y/\bT G y<bT G k:=λ f k j r a4 h0 h1 h2=>
  qd f J a7 k j r a4 2 3 5 2 9 11 3 4 h0 h1 h2 ⟨⟨.yes,.no,.yes,.no,.yes,.no⟩,⟨.yes,.no,.yes,.no,.no,.yes⟩,⟨.no,.yes,.no,.yes,.no,.yes⟩,⟨.unk,.unk,.no,.unk,.unk,.unk⟩,⟨.unk,.unk,.unk,.no,.unk,.unk⟩,⟨.unk,.unk,.unk,.unk,.unk,.no⟩⟩ 24 25 26 27 28 29
 have s:∀(p i:dA G u v)(c0:Y V->B)(ah:aD G c0)(o:bN B),
    i.Q=p.Q->i.T 1=p.T 1->i.T 4=p.T 4->o 0=0->o 3=3->
    (p.aY J c0 ah).M 2 1 4->(i.aY J (bP o c0) (cT o ah)).M 2 1 4:=λ p i c0 ah o hG ai aj h0 h3 hM=>by
  have ad:X i.Q (bP o c0) 0 3=X p.Q c0 0 3:=by rw[hG];exact mw c0 o h0 h3
  exact⟨D,by change (X i.Q (bP o c0) 0 3).degree (i.T 1)=1;rw[ai,jA ad (p.T 1)];exact hM.2.1,
    by change (X i.Q (bP o c0) 0 3).degree (i.T 4)=1;rw[aj,jA ad (p.T 4)];exact hM.2.2.1,
    by change (X i.Q (bP o c0) 0 3).aC (i.T 1) (i.T 4);rw[ai,aj,ad];exact hM.2.2.2⟩
 have l:∀(f:dA G u v)(k:Y V->B)(j:aD G k),
    f.eU k ⟨0,1,3,4,2,3,5⟩->(f.aY J k j).M 2 1 4->(f.aY J k j).S 1={0,2,5}->
    (((f.aY J k j).S 0={0,2,4}/\(f.aY J k j).S 2={1,3,5})\/((f.aY J k j).S 0={0,3,4}/\(f.aY J k j).S 2={1,2,5})\/
     ((f.aY J k j).S 0={0,5,4}/\(f.aY J k j).S 2={1,2,3}))->
    ∃y,aD G y/\bT G y<bT G k:=λ f k j r a4 h1 am=>by
  rcases am with⟨h0,h2⟩|⟨h0,h2⟩|⟨h0,h2⟩;{exact ak f k j r a4 h0 h1 h2};{
   exact qd f J a7 k j r a4 3 2 6 1 9 13 4 3 h0 h1 h2
     ⟨⟨.yes,.no,.no,.yes,.yes,.no⟩,⟨.yes,.no,.yes,.no,.no,.yes⟩,⟨.no,.yes,.yes,.no,.no,.yes⟩,⟨.unk,.unk,.no,.unk,.unk,.unk⟩,⟨.unk,.unk,.unk,.no,.unk,.unk⟩,⟨.unk,.unk,.unk,.unk,.unk,.no⟩⟩ 30 31 34 35 32 33};{
   let o:bN B:=aM 2 5;apply k7 k o;exact ak f.mh (bP o k) (cT o j) ⟨gF r.1,gF r.2.1,gF r.2.2.1,gF r.2.2.2.1,gF r.2.2.2.2.2.2,gF r.2.2.2.2.2.1,gF r.2.2.2.2.1⟩ (s f f.mh k j o rfl rfl rfl D D a4)
     (nb h0) (nb h1) (nb h2)}
 have aa:(m.S 0).erase 4∈({0,2,3,5}:aA B).powersetCard 2:=qL.r ⟨λ z hz=>by have h1:=(bG.l hz).1;have h2:z≠1:=λ h=>ag (h▸(bG.l hz).2);fin_cases z<;>simp_all,by rw[jU a8,m.jh 0]⟩
 have ab:(m.S 2).erase 1∈({0,2,3,5}:aA B).powersetCard 2:=qL.r ⟨λ z hz=>by have h1:=(bG.l hz).1;have h2:z≠4:=λ h=>ae (h▸(bG.l hz).2);fin_cases z<;>simp_all,by rw[jU a9,m.jh 2]⟩
 have hP:({0,2,3,5}:aA B).powersetCard 2={{0,2},{0,3},{0,5},{2,3},{2,5},{3,5}}:=D;rw[hP]at aa ab;simp only[aV,aO]at aa ab;have af:(m.S 0={0,2,4}/\m.S 2={1,3,5})\/(m.S 0={0,3,4}/\m.S 2={1,2,5})\/(m.S 0={0,5,4}/\m.S 2={1,2,3})\/
    (m.S 0={2,3,4}/\m.S 2={0,1,5})\/(m.S 0={2,5,4}/\m.S 2={0,1,3})\/(m.S 0={3,5,4}/\m.S 2={0,1,2}):=by
  rw[<-mL a8,<-mL a9]at hU ⊢;rcases aa with hA|hA|hA|hA|hA|hA<;>rcases ab with hB|hB|hB|hB|hB|hB<;>rw[hA,hB]at hU ⊢<;>
    first | exact P hU D | decide
 rcases af with h|h|h|h|h|h;{exact l g c t q x a6 (O h)};{exact l g c t q x a6 (I (O h))};{exact l g c t q x a6 (I (I h))}
 all_goals
  let o:bN B:=aM 1 4;apply k7 c o;apply l g.l7 (bP o c) (cT o t) ⟨gF q.1,gF q.2.2.2.1,gF q.2.2.1,gF q.2.1,gF q.2.2.2.2.1,gF q.2.2.2.2.2.1,gF q.2.2.2.2.2.2⟩ (s g g.l7 c t o rfl rfl rfl D D x) (nb a6)
  have al:(g.l7.aY J (bP o c) (cT o t)).S 0=(m.S 2).image o:=by change F g.Q _ (g.T 2)=_;rw[gG];rfl
  have an:(g.l7.aY J (bP o c) (cT o t)).S 2=(m.S 0).image o:=by change F g.Q _ (g.T 0)=_;rw[gG];rfl
  rw[al,an,h.1,h.2];decide
lemma rj{G:Z V}[aB G.A]{u v:V}(f:dA G u v)(J:∀w,G.degree w=4)(l:∀a b d,G.A a b->G.A b d->¬ G.A a d)(c:Y V->B)(o:aD G c)(i:f.eU c ⟨0,1,3,4,2,3,5⟩)(j:(f.aY J c o).M 2 1 4)(s:mu (f.aY J c o)):∃c':Y V->B,aD G c'/\bT G c'<bT G c:=by
 rcases s with⟨a4,x,y,hU⟩|⟨z,p,q,hV⟩;{exact pV f J l c o i j a4 x y hU};{
  let k:bN B:=aM 1 2*aM 4 5;apply k7 c k;have r:f.iM.Q=f.Q:=by ext a b;simp only[dA.Q];tauto
  have m:X f.iM.Q (bP k c) 0 3=X f.Q c 0 3:=by rw[r];exact mw c k D D
  have g:∀(t t':B),f.iM.T t=f.T t'->
    (f.iM.aY J (bP k c) (cT k o)).S t=((f.aY J c o).S t').image k:=λ t t' ht=>by
   change F f.iM.Q _ (f.iM.T t)=_;rw[od r,ht,gG];rfl
  exact pV f.iM J l (bP k c) (cT k o) ⟨gF (aJ▸i.1),gF i.2.2.2.2.1,gF i.2.2.2.2.2.1,gF i.2.2.2.2.2.2,gF i.2.1,gF i.2.2.1,gF i.2.2.2.1⟩ ⟨D,(jA m (f.T 4)).t j.2.2.1,(jA m (f.T 1)).t j.2.1,by change (X _ _ 0 3).aC _ _;rw[m];exact j.2.2.2.s⟩ (by rw[g 1 4 rfl,show({0,2,5}:aA B)=({0,1,4}:aA B).image k by decide];exact sv z) (by rw[g 0 3 rfl];exact dE.r ⟨5,p,D⟩) (by rw[g 2 5 rfl];exact dE.r ⟨2,q,D⟩)
   (by rw[g 0 3 rfl,g 2 5 rfl,<-Finset.image_union,show({0,2,3,5}:aA B)=({0,1,3,4}:aA B).image k by decide];exact sv hV)}
end TriFreeC112
end H1Proof
namespace H1Proof
open SimpleGraph Finset DTreeFast DTreeDAG
section TriFreeMain
variable {V:Type} [cL V] [bW V]
lemma na(S:aA B)(f:S.card=3)(h0:(0:B)∈S)(h3:(3:B)∉S):S={0,1,2}\/S={0,1,4}\/S={0,1,5}\/S={0,2,4}\/S={0,2,5}\/S={0,4,5}:=by
 have a:S.erase 0∈({1,2,4,5}:aA B).powersetCard 2:=qL.r
  ⟨λ z b=>by have d:=(bG.l b).1;have c:z≠3:=λ h=>h3 (h▸(bG.l b).2);fin_cases z<;>simp_all,
   by rw[jU h0,f]⟩
 rw[show({1,2,4,5}:aA B).powersetCard 2={{1,2},{1,4},{1,5},{2,4},{2,5},{4,5}} by decide]at a
 rw[<-mL h0];simp only[aV,aO]at a;rcases a with h|h|h|h|h|h<;>rw[h]<;>decide
def oz(r:bI)(R:aA B):cK:=(jD 6).all λ c=>match r.get c.1 with | .yes=>decide (c∈R) | .no=>decide (c∉R) | .unk=>true
lemma qf{r:bI}{R:aA B}(h:oz r R=true):r.dY R:=λ c=>by
 have a:=(dP.l h) c (kY c)
 cases hrg:r.get c.1<;>simp[hrg,cM.hJ]at a ⊢<;>exact a
def kS(i:Nat)(v:cS)(j:cK)(a b:aA B):cK:=
 let g:=fL.getD i d0
 let d:=g.1;let f:=g.2.1
 decide (i<36)&&(!j||g.2.2)&&
 (d.uv==v.uv&&d.u0==v.u0&&d.u1==v.u1&&d.u2==v.u2&&d.v0==v.v0&&d.v1==v.v1&&d.v2==v.v2)&&
 (match f.eT,f.k5 with | .cons 2 1 4 .nil,.nil=>true | _,_=>false)&&
 ((jD 6).all λ t=>
  if t.1==1||t.1==4 then true
  else(jD 6).all λ c=>
   let r:=(f.ss.bO t.1).get c.1
   if c.1==v.fW t.1 then r.isNo else r.isUnk)&&
 oz (f.ss.bO 1) a&&oz (f.ss.bO 4) b
lemma mv{G:Z V}[aB G.A]{u v:V}(a:dA G u v)(J:∀w,G.degree w=4){c:Y V->B}(l:aD G c){p:cS}(b:a.eU c p):∀(t:B)(h:p.fW t.1<6),(⟨p.fW t.1,h⟩:B)∉(a.aY J c l).S t:=by
 have o:∀(i:fB)(k:Nat)(j:k<6),(c s(u,a.T ⟨i.1,aE⟩)).1=k->(⟨k,j⟩:B)∉(a.aY J c l).S ⟨i.1,aE⟩:=λ i k j d q=>by obtain⟨w,g,f⟩:=aF.l q;exact l _ w u g.1 (a.dG i).s g.2.2.1 (f.t (by rw[aJ];exact(aT d).s))
 have m:∀(i:fB)(k:Nat)(j:k<6),(c s(v,a.T ⟨i.1+3,aE⟩)).1=k->(⟨k,j⟩:B)∉(a.aY J c l).S ⟨i.1+3,aE⟩:=λ i k j d q=>by obtain⟨w,g,f⟩:=aF.l q;exact l _ w v g.1 (a.eG i).s g.2.2.2.2 (f.t (by rw[aJ];exact(aT d).s))
 intro t h;fin_cases t
 {exact o 0 _ h b.2.1};{exact o 1 _ h b.2.2.1};{exact o 2 _ h b.2.2.2.1};{exact m 0 _ h b.2.2.2.2.1};{exact m 1 _ h b.2.2.2.2.2.1};{exact m 2 _ h b.2.2.2.2.2.2}
lemma q6{G:Z V}[aB G.A]{u v:V}(f:dA G u v)(J:∀w,G.degree w=4){c:Y V->B}(q:aD G c){k:cS}(s:f.eU c k)(m:(f.aY J c q).M 2 1 4){i:Nat}{y:cK}{b a:aA B}(h1:(f.aY J c q).S 1=b)(h4:(f.aY J c q).S 4=a)(r:kS i k y b a=true):i<36/\(fL.getD i d0).1=k/\(y=true->(fL.getD i d0).2.2=true)/\eB.dY (f.aY J c q) (fL.getD i d0).2.1:=by
 simp only[kS,bL,cZ,jT,decide_eq_true_eq,dL]at r;obtain⟨⟨⟨⟨⟨⟨hi,eL⟩,⟨⟨⟨⟨⟨⟨aP,hu0⟩,hu1⟩,hu2⟩,hv0⟩,hv1⟩,hv2⟩⟩,hmn⟩,hrows⟩,hs1⟩,hs4⟩:=r;have p:(fL.getD i d0).1=k:=by cases hv:(fL.getD i d0).1;cases k;rw[hv]at aP hu0 hu1 hu2 hv0 hv1 hv2;simp_all
 have j:(fL.getD i d0).2.1.eT=.cons 2 1 4 .nil/\(fL.getD i d0).2.1.k5=.nil:=by
   change (match (fL.getD i d0).2.1.eT,(fL.getD i d0).2.1.k5 with | .cons 2 1 4 .nil,.nil=>true | _,_=>false)=true at hmn
   split at hmn
   {exact⟨by assumption,by assumption⟩};{exact P hmn D}
 refine⟨hi,p,λ z=>eL.resolve_left (by simp[z]),?_,?_,?_⟩
 {
  intro t;by_cases l:t=1;· rw[l,h1];exact qf hs1
  by_cases o:t=4;· rw[o,h4];exact qf hs4
  intro d;have x:=(dP.l hrows) t (kY t);rw[dC (by rintro(h | h);exact l (aT h);exact o (aT h))]at x;have g:=(dP.l x) d (kY d);split_ifs at g with h<;>(generalize ((fL.getD i d0).2.1.ss.bO t.1).get d.1=tr at g ⊢;cases tr<;>simp[cM.isNo,cM.isUnk,cM.hJ]at g ⊢)
  exact(aT h.s:(⟨k.fW t.1,h▸d.2⟩:B)=d)▸mv f J q s t (h▸d.2)}
 {rw[j.1];exact⟨⟨D,D,D,m⟩,trivial⟩};{rw[j.2];trivial}
lemma oq{G:Z V}[aB G.A]{u v:V}(d:dA G u v)(J:∀w,G.degree w=4)(c:Y V->B)(k:aD G c){q:cS}(m:d.eU c q)(j:(d.aY J c k).M 2 1 4){a b:aA B}(h1:(d.aY J c k).S 1=a)(h4:(d.aY J c k).S 4=b){is:bH Nat}(o:is.any (λ i=>kS i q true a b)=true):∃p:Y V->B,aD G p/\bT G p<bT G c:=by obtain⟨i,_,r⟩:=gY.l o;obtain⟨f,g,eL,l⟩:=q6 d J k m j h1 h4 r;exact pI d J k (g.s▸m) l (op i f) (qb i f (eL rfl)) (ot i f)
lemma pG{G:Z V}[aB G.A]{u v:V}(j:dA G u v)(J:∀w,G.degree w=4)(r:∀a b d,G.A a b->G.A b d->¬ G.A a d)(c:Y V->B)(m:aD G c)(l:j.eU c ⟨0,1,3,4,2,3,5⟩)(k:(j.aY J c m).M 2 1 4){f g:aA B}(h1:(j.aY J c m).S 1=f)(h4:(j.aY J c m).S 4=g)(s:(mP 16 8).any (λ i=>kS i ⟨0,1,3,4,2,3,5⟩ false f g)=true):∃t:Y V->B,aD G t/\bT G t<bT G c:=by obtain⟨i,_,x⟩:=gY.l s;obtain⟨p,o,_,q⟩:=q6 j J m l k h1 h4 x;exact(rk j J m (o.s▸l) q (op i p) (ot i p)).e id (rj j J r c m l k)
lemma qo{G:Z V}[aB G.A]{u v:V}(f:dA G u v)(J:∀w,G.degree w=4){c:Y V->B}(l:aD G c){k:cS}(a5:f.eU c k)(a4:k.u1=3)(x:k.v1=3)(i:(f.aY J c l).M 2 1 4):(0:B)∈(f.aY J c l).S 1/\(0:B)∈(f.aY J c l).S 4:=by
 have g:aD f.Q c:=λ a b d q r=>l a b d q.1 r.1;have ht:=mv f J l a5;have j:∀(t:B),(3:B)∉(f.aY J c l).S t->(X f.Q c 0 3).degree (f.T t)=1->(0:B)∈(f.aY J c l).S t:=λ t s hd=>by
  rw[gN g]at hd;by_contra y;have o:F f.Q c (f.T t)∩{0,3}=∅:=lm.r λ z hz=>by rcases fG.l hz with⟨q,r⟩;simp at r;rcases r with rfl|rfl;exact y q;exact s q
  rw[o,qH]at hd;omega
 have m:k.fW (1:B).val=3:=a4;have p:k.fW (4:B).val=3:=x;exact⟨j 1 ((aT m:(⟨k.fW (1:B).val,aE⟩:B)=3)▸ht 1 aE) i.2.1,
   j 4 ((aT p:(⟨k.fW (4:B).val,aE⟩:B)=3)▸ht 4 aE) i.2.2.1⟩
lemma gE{c:bN B}(a b:B){x:B}(d:x.1=a.1)(f:c a=b:=by decide):(c x).1=b.1:=by rw[aT d,f]
lemma pQ {G:Z V} [aB G.A]{x y:V} (k:dA G x y) (J:∀w,G.degree w=4) (c:Y V->B) (j:aD G c) {a0 a2 b0 b2:B} (i:k.eU c ⟨0,a0.1,3,a2.1,b0.1,3,b2.1⟩) (l:(k.aY J c j).M 2 1 4) (d:bN B) (h0:d 0=0:=by decide) (h3:d 3=3:=by decide)
  (e1:d b0=a0:=by decide) (e2:d b2=a2:=by decide) (e3:d a0=b0:=by decide) (e4:d a2=b2:=by decide) :
  k.iM.eU (bP d c) ⟨0,a0.1,3,a2.1,b0.1,3,b2.1⟩/\
  (k.iM.aY J (bP d c) (cT d j)).M 2 1 4/\
  (k.iM.aY J (bP d c) (cT d j)).S 1=((k.aY J c j).S 4).image d/\
  (k.iM.aY J (bP d c) (cT d j)).S 4=((k.aY J c j).S 1).image d:=by
 have f:k.iM.Q=k.Q:=by ext a b;simp only[dA.Q];tauto
 have g:X k.iM.Q (bP d c) 0 3=X k.Q c 0 3:=by rw[f];exact mw c d h0 h3
 exact⟨⟨by change (d (c s(y,x))).1=0;rw[aJ];exact gE 0 0 i.1 h0,
   gE b0 a0 i.2.2.2.2.1 e1,gE 3 3 i.2.2.2.2.2.1 h3,gE b2 a2 i.2.2.2.2.2.2 e2,
   gE a0 b0 i.2.1 e3,gE 3 3 i.2.2.1 h3,gE a2 b2 i.2.2.2.1 e4⟩,
  ⟨D,(jA g (k.T 4)).t l.2.2.1,(jA g (k.T 1)).t l.2.1,by change (X _ _ 0 3).aC _ _;rw[g];exact l.2.2.2.s⟩,
  by change F k.iM.Q _ (k.T 4)=_;rw[od f,gG];rfl,
  by change F k.iM.Q _ (k.T 1)=_;rw[od f,gG];rfl⟩
lemma s9{G:Z V}[aB G.A]{u v:V}(q:dA G u v)(J:∀w,G.degree w=4)(a7:∀a b d,G.A a b->G.A b d->¬ G.A a d)(c:Y V->B)(hc:aD G c)(a6:q.eU c ⟨0,1,3,4,2,3,5⟩)(a4:(q.aY J c hc).M 2 1 4):∃c':Y V->B,aD G c'/\bT G c'<bT G c:=by
 let p:bN B:=aM 1 4;let l:bN B:=aM 2 5;let j:bN B:=aM 1 2*aM 4 5;have o:∀(a5:cK){x y:V}(k:dA G x y)(col:Y V->B)(hp:aD G col),
    k.eU col ⟨0,1,3,4,2,3,5⟩->(k.aY J col hp).M 2 1 4->
    let k':=if a5 then k.l7 else k.mh
    let σ:=if a5 then p else l
    k'.eU (bP σ col) ⟨0,1,3,4,2,3,5⟩/\
    (k'.aY J (bP σ col) (cT σ hp)).M 2 1 4/\
    (k'.aY J (bP σ col) (cT σ hp)).S 1=((k.aY J col hp).S 1).image σ/\
    (k'.aY J (bP σ col) (cT σ hp)).S 4=((k.aY J col hp).S 4).image σ:=λ a5 {x y} k col hp hm hM=>by
  cases a5<;>dsimp only
  {
   have t:X k.mh.Q (bP l col) 0 3=X k.Q col 0 3:=mw col l D D;exact⟨⟨gE 0 0 hm.1,gE 1 1 hm.2.1,gE 3 3 hm.2.2.1,gE 4 4 hm.2.2.2.1,
        gE 5 2 hm.2.2.2.2.2.2,gE 3 3 hm.2.2.2.2.2.1,gE 2 5 hm.2.2.2.2.1⟩,
     ⟨D,(jA t (k.T 1)).t hM.2.1,(jA t (k.T 4)).t hM.2.2.1,by change (X k.mh.Q (bP l col) 0 3).aC _ _;rw[t];exact hM.2.2.2⟩,
     gG col l (k.T 1),gG col l (k.T 4)⟩};{
   have t:X k.l7.Q (bP p col) 0 3=X k.Q col 0 3:=mw col p D D;exact⟨⟨gE 0 0 hm.1,gE 4 1 hm.2.2.2.1,gE 3 3 hm.2.2.1,gE 1 4 hm.2.1,
        gE 2 2 hm.2.2.2.2.1,gE 3 3 hm.2.2.2.2.2.1,gE 5 5 hm.2.2.2.2.2.2⟩,
     ⟨D,(jA t (k.T 1)).t hM.2.1,(jA t (k.T 4)).t hM.2.2.1,by change (X k.l7.Q (bP p col) 0 3).aC _ _;rw[t];exact hM.2.2.2⟩,
     gG col p (k.T 1),gG col p (k.T 4)⟩}
 have m:∀(bU bV r:cK){g f:aA B},(q.aY J c hc).S 1=g->(q.aY J c hc).S 4=f->
    (mP 16 8).any (λ i=>
      let A1:=if bU then g.image p else g;let B1:=if bU then f.image p else f
      let A2:=if bV then A1.image l else A1;let B2:=if bV then B1.image l else B1
      kS i ⟨0,1,3,4,2,3,5⟩ false (if r then B2.image j else A2) (if r then A2.image j else B2))=true->
    ∃c',aD G c'/\bT G c'<bT G c:=by
  intro bU bV r g f hA hB a9;have a8:∀{x y:V}(k:dA G x y)(col:Y V->B)(hp:aD G col){x1 y1:aA B},
      k.eU col ⟨0,1,3,4,2,3,5⟩->(k.aY J col hp).M 2 1 4->
      (k.aY J col hp).S 1=x1->(k.aY J col hp).S 4=y1->
      (mP 16 8).any (λ i=>kS i ⟨0,1,3,4,2,3,5⟩ false (if r then y1.image j else x1) (if r then x1.image j else y1))=true->
      ∃c',aD G c'/\bT G c'<bT G col:=λ{x y} k col hp {x1 y1} hm hM hX hY ho=>by
    cases r
    {exact pG k J a7 col hp hm hM hX hY ho};{have s:=pQ k J col hp (a0:=1) (a2:=4) (b0:=2) (b2:=5) hm hM j;exact k7 col j (pG _ J a7 _ _ s.1 s.2.1 (s.2.2.1.t (aU (ln j) hY)) (s.2.2.2.t (aU (ln j) hX)) ho)}
  have aa:∀{x y:V}(k:dA G x y)(col:Y V->B)(hp:aD G col){x1 y1:aA B},
      k.eU col ⟨0,1,3,4,2,3,5⟩->(k.aY J col hp).M 2 1 4->
      (k.aY J col hp).S 1=x1->(k.aY J col hp).S 4=y1->
      (mP 16 8).any (λ i=>kS i ⟨0,1,3,4,2,3,5⟩ false (if r then(if bV then y1.image l else y1).image j else(if bV then x1.image l else x1))
       (if r then(if bV then x1.image l else x1).image j else(if bV then y1.image l else y1)))=true->
      ∃c',aD G c'/\bT G c'<bT G col:=λ{x y} k col hp {x1 y1} hm hM hX hY ho=>by
    cases bV
    {exact a8 k col hp hm hM hX hY ho};{have s:=o false k col hp hm hM;exact k7 col l (a8 _ _ _ s.1 s.2.1 (s.2.2.1.t (aU (ln l) hX)) (s.2.2.2.t (aU (ln l) hY)) ho)}
  cases bU
  {exact aa q c hc a6 a4 hA hB a9};{have s:=o true q c hc a6 a4;exact k7 c p (aa _ _ _ s.1 s.2.1 (s.2.2.1.t (aU (ln p) hA)) (s.2.2.2.t (aU (ln p) hB)) a9)}
 obtain⟨ab,ac⟩:=qo q J hc a6 rfl rfl a4;have ht:=mv q J hc a6;rcases na _ ((q.aY J c hc).jh 1) ab (ht 1 D) with z|z|z|z|z|z<;>
 rcases na _ ((q.aY J c hc).jh 4) ac (ht 4 D) with h4|h4|h4|h4|h4|h4
 all_goals first
  | exact m false false false z h4 D
  | exact m true false false z h4 D
  | exact m false true false z h4 D
  | exact m false false true z h4 D
  | exact m true true false z h4 D
  | exact m true false true z h4 D
  | exact m false true true z h4 D
  | exact m true true true z h4 D
lemma rT{G:Z V}[aB G.A]{u v:V}(f:dA G u v)(J:∀w,G.degree w=4){c:Y V->B}(hc:aD G c){f0:cS}(ac:f.eU c f0)(ad:f0.uv=0)(aq:f0.u1=3)(an:f0.v1=3)(p:cG (X G c 0 3) ((X G c 0 3).connectedComponentMk u)):(f.aY J c hc).M 2 1 4:=by
 have a9:aD f.Q c:=λ a b d h1 h2=>hc a b d h1.1 h2.1;set H:=X G c 0 3;set g:=X f.Q c 0 3;have m:H.A u v:=⟨f.aP,O (aT (ac.1.t ad))⟩;have k:H.A u (f.T 1):=⟨f.dG 1,I (aT (ac.2.2.1.t aq))⟩;have r:H.A v (f.T 4):=⟨f.eG 1,I (aT (ac.2.2.2.2.2.1.t an))⟩;have a7:g<=H:=λ a b a8=>⟨a8.1.1,a8.2⟩;have ah:H.degree u=2:=p u rfl;have ae:H.degree v=2:=p v (dX ⟨Walk.cons m.s Walk.nil⟩);have ag:H.degree (f.T 1)=2:=p (f.T 1) (dX ⟨Walk.cons k.s Walk.nil⟩);have aj:H.degree (f.T 4)=2:=p (f.T 4) (dX (Reachable.t ⟨Walk.cons r.s Walk.nil⟩ ⟨Walk.cons m.s Walk.nil⟩));have a6:∀{x a b:V},H.degree x=2->a≠b->H.A x a->H.A x b->H.neighborFinset x={a,b}:=λ hd a8 ha hb=>
  (cU (λ z q=>by simp at q;rcases q with rfl|rfl<;>exact(H.aK _ _).r ‹_›) (by rw[aR,hd,eD a8])).s
 have a4:=a6 ah (f.eR 1).s m k;have y:=a6 ae (f.fD 4).s m.s r;have a5:∀{t:B}{w o:V},(w=u/\o=v/\t=1\/w=v/\o=u/\t=4)->H.degree (f.T t)=2->H.A w (f.T t)->g.degree (f.T t)=1:=λ{t w o} hwo hd hadj=>by
  have am:g.neighborFinset (f.T t)=(H.neighborFinset (f.T t)).erase w:=by
   ext z;simp only[dT,bG];rcases hwo with⟨hw,ho,rfl⟩|⟨hw,ho,rfl⟩<;>rw[hw]
   {refine⟨λ q=>⟨q.1.2.2.1,a7 q⟩,λ⟨hzu,j⟩=>⟨⟨j.1,f.fD 1,hzu,f.eR 1,λ h=>?_⟩,j.2⟩⟩;have hm:=y▸(H.aK v _).r (h▸j).s;simp at hm;rcases hm with h1|h4;exact f.fD 1 h1;exact P (f.cW h4) D};{refine⟨λ q=>⟨q.1.2.2.2.2,a7 q⟩,λ⟨hzv,j⟩=>⟨⟨j.1,f.fD 4,λ h=>?_,f.eR 4,hzv⟩,j.2⟩⟩;have hm:=a4▸(H.aK u _).r (h▸j).s;simp at hm;rcases hm with h4|h4;exact f.eR 4 h4;exact P (f.cW h4) D}
  rw[<-aR,am,jU ((H.aK _ _).r hadj.s),aR,hd]
 have af:=a5 (O ⟨rfl,rfl,rfl⟩) ag k;have ao:=a5 (I ⟨rfl,rfl,rfl⟩) aj r;refine⟨D,af,ao,?_⟩;obtain⟨w,al,s,hr⟩:=dA.mf (fE a9 0 3) af;have ai:H.degree w=2:=p w (dX (Reachable.t ⟨Walk.cons k Walk.nil⟩ (hr.mono a7)).s);have i:∀x,(x=u\/x=v)->w≠x:=λ x hx h=>by
  have:g.degree x<=f.Q.degree x:=by rw[<-aR,<-aR];exact cR λ z q=>(f.Q.aK x z).r ((g.aK x z).l q).1
  rw[h]at s;change g.degree x=1 at s;rcases hx with hx|hx<;>rw[hx]at this s;rw[f.p9]at this;omega;rw[f.p7]at this;omega
 have ak:g.neighborFinset w⊆H.neighborFinset w:=λ z q=>(H.aK w z).r (a7 ((g.aK w z).l q));obtain⟨z,j,ar⟩:=Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.r ⟨ak,λ h=>by have:=aU Finset.card h;rw[aR,aR,s,ai]at this;omega⟩)
 have l:=(H.aK w z).l j;have aa:z=u\/z=v:=by by_contra h;push Not at h;exact ar ((g.aK w z).r ⟨⟨l.1,i u (O rfl),h.1,i v (I rfl),h.2⟩,l.2⟩)
 have ab:w=f.T 4:=by rcases aa with q|q;{have hm:=a4▸(H.aK u w).r (q▸l).s;simp at hm;rcases hm with h1|h1;exact P h1 (i v (I rfl));exact P h1 al};{have hm:=y▸(H.aK v w).r (q▸l).s;simp at hm;rcases hm with h1|h1;exact P h1 (i u (O rfl));exact h1}
 exact ab▸hr
lemma oe(c0 c1 c2 c3 c4 c5:B)(d:({c0,c1,c2,c3,c4,c5}:aA B)=Finset.univ):∃b:bN B,b c0=0/\b c1=1/\b c2=2/\b c3=3/\b c4=4/\b c5=5:=by
 let f:B->B:=![c0,c1,c2,c3,c4,c5];have a:qM f:=λ y=>by have c:y∈({c0,c1,c2,c3,c4,c5}:aA B):=d▸dK y;simp only[aV,aO]at c;rcases c with rfl|rfl|rfl|rfl|rfl|rfl;exact⟨0,rfl⟩;exact⟨1,rfl⟩;exact⟨2,rfl⟩;exact⟨3,rfl⟩;exact⟨4,rfl⟩;exact⟨5,rfl⟩
 let e:bN B:=(Equiv.ofBijective f ⟨Finite.injective_iff_surjective.r a,a⟩).s;exact⟨e,e.apply_symm_apply 0,e.apply_symm_apply 1,e.apply_symm_apply 2,e.apply_symm_apply 3,e.apply_symm_apply 4,e.apply_symm_apply 5⟩
lemma oi {G:Z V} [aB G.A]{u v:V} (J:∀w,G.degree w=4) (b5:∀a b d,G.A a b->G.A b d->¬ G.A a d) (c:Y V->B) (hc:aD G c) (aP:G.A u v) (a b:B) (aj:c s(u,v)=a) (ag:cG (X G c a b) ((X G c a b).connectedComponentMk u)) (σ:bN B) (aa:σ a=0) (af:σ b=3) (a0 a2 b0 b2:B) (a9:F G (bP σ c) u={0,a0,3,a2}) (ab:F G (bP σ c) v={0,b0,3,b2}) (bb:a0≠0:=by decide) (ha2:a2≠0:=by decide) (ha03:a0≠3:=by decide) (ha23:a2≠3:=by decide) (ha02:a0≠a2:=by decide)
  (hb0:b0≠0:=by decide) (hb2:b2≠0:=by decide) (hb03:b0≠3:=by decide) (hb23:b2≠3:=by decide) (hb02:b0≠b2:=by decide) :
  ∃a8:dA G u v,a8.eU (bP σ c) ⟨0,a0.1,3,a2.1,b0.1,3,b2.1⟩/\
   X G (bP σ c) 0 3=X G c a b/\
   (a8.aY J (bP σ c) (cT σ hc)).M 2 1 4:=by
 set l:=bP σ c;have ba:=cT σ hc;have g:l s(u,v)=0:=by simp[l,bP,aj,aa]
 have m:l s(v,u)=0:=by rw[aJ];exact g
 obtain⟨u0,ay,a4⟩:=aF.l (show a0∈F G l u by rw[a9];simp);obtain⟨u1,b7,r⟩:=aF.l (show(3:B)∈F G l u by rw[a9];simp);obtain⟨u2,aq,a7⟩:=aF.l (show a2∈F G l u by rw[a9];simp);obtain⟨v0,b4,a6⟩:=aF.l (show b0∈F G l v by rw[ab];simp);obtain⟨v1,au,o⟩:=aF.l (show(3:B)∈F G l v by rw[ab];simp);obtain⟨v2,ak,a5⟩:=aF.l (show b2∈F G l v by rw[ab];simp);have f:∀{x y z:V}{p q:B},l s(x,y)=p->l s(x,z)=q->p≠q->y≠z:=λ hp hq b9 h=>b9 (hp.s.t (h▸hq));have b3:=f a4 g bb;have ai:=f r g D;have ao:=f a7 g ha2;have an:=f a6 m hb0;have ar:=f o m D;have aw:=f a5 m hb2;have ax:=f a4 r ha03;have al:=f a4 a7 ha02;have am:=f r a7 ha23.s;have b6:=f a6 o hb03;have av:=f a6 a5 hb02;have az:=f o a5 hb23.s;have ac:∀x y,G.A u x->G.A v y->x≠y:=λ x y hx hy h=>b5 u v x aP (h▸hy) hx;have ae:∀{w w0 w1 w2 w3:V},G.A w w0->G.A w w1->G.A w w2->G.A w w3->
   w0≠w1->w0≠w2->w0≠w3->w1≠w2->w1≠w3->w2≠w3->G.neighborFinset w={w0,w1,w2,w3}:=λ{w w0 w1 w2 w3} h0 h1 h2 h3 n01 n02 n03 n12 mZ n23=>
  (cU (λ z hz=>by simp at hz;rcases hz with rfl|rfl|rfl|rfl<;>exact(G.aK _ _).r ‹_›)
   (by rw[aR,J];have:({w0,w1,w2,w3}:aA V).card=4:=(by grind);omega)).s
 let a8:dA G u v:=⟨aP,![u0,u1,u2,v0,v1,v2],λ i=>by fin_cases i<;>assumption,λ i=>by fin_cases i<;>assumption,
  ae aP ay b7 aq b3.s ai.s ao.s ax al am,
  ae aP.symm b4 au ak an.s ar.s aw.s b6 av az,
  λ i j ad=>by fin_cases i<;>fin_cases j<;>dsimp at ad<;>first | rfl | exact P ad ‹_› | exact P ad.s ‹_› | exact P ad (ac _ _ ‹_› ‹_›) | exact P ad.s (ac _ _ ‹_› ‹_›),
  λ t=>by fin_cases t<;>first | exact ay.ne.s | exact b7.ne.s | exact aq.ne.s | assumption,
  λ t=>by fin_cases t<;>first | exact b4.ne.s | exact au.ne.s | exact ak.ne.s | assumption⟩
 have b8:a8.eU l ⟨0,a0.1,3,a2.1,b0.1,3,b2.1⟩:=⟨aU Fin.val g,aU Fin.val a4,aU Fin.val r,aU Fin.val a7,aU Fin.val a6,aU Fin.val o,aU Fin.val a5⟩
 have k:X G l 0 3=X G c a b:=by
  ext p q;simp only[X,l,bP];exact⟨λ⟨h,hc⟩=>⟨h,hc.imp (λ h=>σ.injective (h.t aa.s)) (λ h=>σ.injective (h.t af.s))⟩,
    λ⟨h,hc⟩=>⟨h,hc.imp (λ h=>by rw[h,aa]) (λ h=>by rw[h,af])⟩⟩
 have ah:cG (X G l 0 3) ((X G l 0 3).connectedComponentMk u):=λ w hw=>by rw[jA k w];exact ag w (dX (by rw[<-k];exact hW hw))
 exact⟨a8,b8,k,rT a8 J ba b8 rfl rfl rfl ah⟩
lemma sd{G:Z V}[aB G.A]{u v:V}(J:∀w,G.degree w=4)(aj:∀a b d,G.A a b->G.A b d->¬ G.A a d)(c:Y V->B)(hc:aD G c)(aP:G.A u v)(a b:B)(an:a≠b)(a9:c s(u,v)=a)(av:a∈F G c u)(au:b∈F G c u)(ae:cG (X G c a b) ((X G c a b).connectedComponentMk u))(m:∀x y,(X G c a b).A x y->(X G c a b).aC u x->4<=(F G c x∩F G c y).card)(aw:(F G c u∩F G c v).card=4):∃c':Y V->B,aD G c'/\bT G c'<bT G c:=by
 set Cu:=F G c u;set Cv:=F G c v;have q:Cu.card=4:=by rw[hO hc,J u]
 have aq:Cv.card=4:=by rw[hO hc,J v]
 have l:Cu=Cv:=(cU mK aE).s.t (cU mI aE);have j:({a,b}:aA B)⊆Cu:=λ z hz=>by simp at hz;rcases hz with rfl|rfl<;>assumption
 obtain⟨c1,c4,_,k⟩:=jC.l (show(Cu \ {a,b}).card=2 by rw[mO j,q,eD an]);obtain⟨c2,c5,_,g⟩:=jC.l (show(Finset.univ \ Cu).card=2 by rw[mO (jn _),iK,jS,q]);have i:Cu={a,c1,b,c4}:=by rw[<-oO j,k];ext z;simp;tauto
 obtain⟨σ,r,ad,_,p,ac,_⟩:=oe a c1 c2 b c4 c5 (by
  rw[<-oO (jn Cu),g,i];ext z;simp;tauto)
 apply k7 c σ;set c':=bP σ c;have a5:=cT σ hc;have a8:F G c' u={0,1,3,4}:=by rw[gG];change Cu.image σ=_;rw[i];simp[r,ad,p,ac]
 have ab:F G c' v={0,1,3,4}:=by rw[gG];change Cv.image σ=_;rw[<-l,i];simp[r,ad,p,ac]
 obtain⟨f,a7,o,af⟩:=oi J aj c hc aP a b a9 ae σ r p 1 4 1 4 a8 ab;have a4:∀(t:B)(w:V),(X G c a b).A w (f.T t)->(X G c a b).aC u w->
   F G c' w={0,1,3,4}->(3:B)∉(f.aY J c' a5).S t->(f.aY J c' a5).S t={0,1,4}:=λ t w ak hr ag am=>by
  have h4:=m w (f.T t) ak hr;have ao:(F G c w).card=4:=by rw[hO hc,J w]
  have al:(F G c (f.T t)).card=4:=by rw[hO hc,J]
  have a6:F G c (f.T t)=F G c w:=(cU mI aE).s.t (cU mK aE)
  have ah:F G c' (f.T t)={0,1,3,4}:=by rw[gG,a6,<-gG];exact ag
  exact cU (λ ai aa=>by
   have hm:ai∈({0,1,3,4}:aA B):=ah▸(by obtain⟨z,hz,ar⟩:=aF.l aa;exact aF.r ⟨z,hz.1,ar⟩);have ax:ai≠3:=λ h=>am (h▸aa);simp at hm ⊢;tauto) (by rw[(f.aY J c' a5).jh t];decide)
 have ht:=mv f J a5 a7;exact oq f J c' a5 a7 af (a4 1 u (by rw[<-o];exact⟨f.dG 1,I (aT a7.2.2.1)⟩) (Reachable.refl _) a8 (ht 1 D)) (a4 4 v (by rw[<-o];exact⟨f.eG 1,I (aT a7.2.2.2.2.2.1)⟩) ⟨Walk.cons ⟨aP,O a9⟩ Walk.nil⟩ ab (ht 4 D)) (is:=[0]) D
lemma sc{G:Z V}[aB G.A]{u v:V}(J:∀w,G.degree w=4)(ae:∀a b d,G.A a b->G.A b d->¬ G.A a d)(c:Y V->B)(hc:aD G c)(aP:G.A u v)(a b:B)(ba:a≠b)(am:c s(u,v)=a)(bk:a∈F G c u)(bm:a∈F G c v)(bi:b∈F G c u)(bl:b∈F G c v)(au:cG (X G c a b) ((X G c a b).connectedComponentMk u))(q:∀x y,(X G c a b).A x y->(X G c a b).aC u x->3<=(F G c x∩F G c y).card)(bd:(F G c u∩F G c v).card=3):∃l:Y V->B,aD G l/\bT G l<bT G c:=by
 set p:=F G c u;set r:=F G c v;have bb:p.card=4:=by rw[hO hc,J u]
 have be:r.card=4:=by rw[hO hc,J v]
 have ab:({a,b}:aA B)⊆p∩r:=λ z hz=>by simp at hz;rcases hz with rfl|rfl<;>exact fG.r ⟨‹_›,‹_›⟩
 obtain⟨c1,ak⟩:=jQ.l (show((p∩r) \ {a,b}).card=1 by rw[mO ab,bd,eD ba]);obtain⟨c4,aj⟩:=jQ.l (show(p \ r).card=1 by have:=mQ p r;omega);obtain⟨c5,ag⟩:=jQ.l (show(r \ p).card=1 by have:=mQ r p;rw[oP]at this;omega);obtain⟨c2,ai⟩:=jQ.l (show(Finset.univ \ (p∪r)).card=1 by have:=nD p r;rw[mO (jn _),iK,jS];omega);have aa:p∩r={a,b,c1}:=by rw[<-oO ab,ak];ext z;simp
 have a6:p={a,c1,b,c4}:=by rw[<-oQ p r,aj,aa];ext z;simp;tauto
 have a5:r={a,c1,b,c5}:=by rw[<-oQ r p,ag,oP,aa];ext z;simp;tauto
 obtain⟨σ,a9,ao,_,a8,b9,az⟩:=oe a c1 c2 b c4 c5 (by
  rw[<-oO (jn (p∪r)),ai,a6,a5];ext z;simp;tauto)
 apply k7 c σ;set l:=bP σ c;have k:=cT σ hc;have al:F G l u={0,1,3,4}:=by rw[gG];change p.image σ=_;rw[a6];simp[a9,ao,a8,b9]
 have an:F G l v={0,1,3,5}:=by rw[gG];change r.image σ=_;rw[a5];simp[a9,ao,a8,az]
 obtain⟨j,m,a4,ac⟩:=oi J ae c hc aP a b am au σ a9 a8 1 4 1 5 al an;have ad:∀(t:B)(w o:V)(k1 k2:B),(w=u/\o=v/\t=1\/w=v/\o=u/\t=4)->(X G c a b).A w (j.T t)->(X G c a b).aC u w->l s(w,j.T t)=3->
   F G l w={0,1,3,k1}->({0,1,3,k1}∩{0,2,3,k2}:aA B).card=2->
   (j.aY J l k).S t≠{0,2,k2}:=λ t w o k1 k2 b7 b8 hr bh b5 aq aw=>by
  have bj:=q w (j.T t) b8 hr;have ay:(F G l w∩F G l (j.T t)).card=(F G c w∩F G c (j.T t)).card:=by rw[gG,gG,<-Finset.image_inter _ _ σ.injective,nL _ σ.injective]
  have b6:F G l (j.T t)={0,2,3,k2}:=cU (λ bn ax=>by
   obtain⟨z,hz,rfl⟩:=aF.l ax;by_cases ar:z=w;· rw[ar,aJ,bh];simp
   have b4:z≠o:=λ h=>by rcases b7 with⟨hw,ho,rfl⟩|⟨hw,ho,rfl⟩;exact ae u v (j.T 1) aP ((h.t ho)▸hz.s) (j.dG 1);exact ae u v (j.T 4) aP (j.eG 1) ((h.t ho)▸hz.s)
   have bg:j.Q.A (j.T t) z:=(by rcases b7 with⟨hw,ho,rfl⟩|⟨hw,ho,rfl⟩;exact⟨hz,j.fD 1,hw▸ar,j.eR 1,ho▸b4⟩;exact⟨hz,j.fD 4,ho▸b4,j.eR 4,hw▸ar⟩);have hm:l s(j.T t,z)∈({0,2,k2}:aA B):=aw▸aF.r ⟨z,bg,rfl⟩;simp at hm ⊢;rcases hm with h|h|h<;>simp[h]) (by rw[hO k,J];exact Finset.card_le_four)
  rw[b5,b6,aq]at ay;omega
 have af:=ad 1 u v 4 5 (O ⟨rfl,rfl,rfl⟩) (by rw[<-a4];exact⟨j.dG 1,I (aT m.2.2.1)⟩) (Reachable.refl _) (aT m.2.2.1) al D;have ah:=ad 4 v u 5 4 (I ⟨rfl,rfl,rfl⟩) (by rw[<-a4];exact⟨j.eG 1,I (aT m.2.2.2.2.2.1)⟩) ⟨Walk.cons ⟨aP,O am⟩ Walk.nil⟩ (aT m.2.2.2.2.2.1) an D;obtain⟨bc,bf⟩:=qo j J k m rfl rfl ac;have ht:=mv j J k m;let a7:bN B:=aM 4 5;have b3:∀{g f:aA B},(j.aY J l k).S 1=g->(j.aY J l k).S 4=f->(mP 1 15).any (λ i=>kS i ⟨0,1,3,4,1,3,5⟩ true (f.image a7) (g.image a7))=true->
   ∃av,aD G av/\bT G av<bT G l:=λ hA hB ho=>by
  have s:=pQ j J l k (a0:=1) (a2:=4) (b0:=1) (b2:=5) m ac a7;exact k7 l a7 (oq _ J _ _ s.1 s.2.1 (s.2.2.1.t (aU (ln a7) hB)) (s.2.2.2.t (aU (ln a7) hA)) ho)
 rcases na _ ((j.aY J l k).jh 1) bc (ht 1 D) with h1|h1|h1|h1|h1|h1<;>
 rcases na _ ((j.aY J l k).jh 4) bf (ht 4 D) with h4|h4|h4|h4|h4|h4
 all_goals first
  | exact P h1 af
  | exact P h4 ah
  | exact oq j J l k m ac h1 h4 (is:=mP 1 15) D
  | exact b3 h1 h4 D
lemma sh{G:Z V}[aB G.A]{u v:V}(J:∀w,G.degree w=4)(r:∀a b d,G.A a b->G.A b d->¬ G.A a d)(c:Y V->B)(hc:aD G c)(aP:G.A u v)(a b:B)(ac:a≠b)(a6:c s(u,v)=a)(ak:a∈F G c u)(am:a∈F G c v)(aj:b∈F G c u)(al:b∈F G c v)(t:cG (X G c a b) ((X G c a b).connectedComponentMk u))(af:(F G c u∩F G c v).card=2):∃y:Y V->B,aD G y/\bT G y<bT G c:=by
 set i:=F G c u;set j:=F G c v;have ad:i.card=4:=by rw[hO hc,J u]
 have ag:j.card=4:=by rw[hO hc,J v]
 obtain⟨c1,c4,_,p⟩:=jC.l (show(i \ j).card=2 by have:=mQ i j;omega);obtain⟨c2,c5,_,o⟩:=jC.l (show(j \ i).card=2 by have:=mQ j i;rw[oP]at this;omega);have m:i∩j={a,b}:=(cU (λ z hz=>by simp at hz;rcases hz with rfl|rfl<;>exact fG.r ⟨‹_›,‹_›⟩) (by rw[eD ac,af])).s
 have g:i={a,c1,b,c4}:=by rw[<-oQ i j,p,m];ext z;simp;tauto
 have f:j={a,c2,b,c5}:=by rw[<-oQ j i,o,oP,m];ext z;simp;tauto
 have q:i∪j=Finset.univ:=cU (jn _) (by have:=nD i j;rw[iK,jS];omega);obtain⟨x,l,ab,a5,k,aa,a8⟩:=oe a c1 c2 b c4 c5 (by
  rw[<-q,g,f];ext z;simp;tauto)
 apply k7 c x;set y:=bP x c;have ae:=cT x hc;have a4:F G y u={0,1,3,4}:=by rw[gG];change i.image x=_;rw[g];simp[l,ab,k,aa]
 have a9:F G y v={0,2,3,5}:=by rw[gG];change j.image x=_;rw[f];simp[l,a5,k,a8]
 obtain⟨ah,ai,_,a7⟩:=oi J r c hc aP a b a6 t x l k 1 4 2 5 a4 a9;exact s9 ah J r y ae ai a7
lemma rD{G:Z V}[aB G.A](J:∀w,G.degree w=4)(t:∀a b d,G.A a b->G.A b d->¬ G.A a d):∃c:Y V->B,bR G c:=by
 obtain⟨a6,ac⟩:=s0 G (SimpleGraph.maxDegree_le_of_forall_degree_le _ _ λ w=>(J w).le);have aa:∀n:ℕ,∀c:Y V->B,aD G c->bT G c=n->∃c':Y V->B,bR G c':=λ n=>by
  induction n using oG with|h n ih=>
   intro c hc ai;by_cases h0:n=0;· subst h0;exact⟨c,hc,(ko hc).l ai⟩
   classical
   let o:aA (V × V × dD):=Finset.univ.filter λ x=>let H:=X G c (aW x.2.2).1 (aW x.2.2).2;H.A x.1 x.2.1/\cG H (H.connectedComponentMk x.1);have am:o.Nonempty:=by
    have ⟨k,ae⟩:∃k:dD,0<gC (X G c (aW k).1 (aW k).2):=(by by_contra a7;push Not at a7;have:bT G c=0:=Finset.sum_eq_zero λ k _=>Nat.eq_zero_of_le_zero (a7 k);omega);unfold gC at ae;set H:=X G c (aW k).1 (aW k).2;let:cL H._C:=Fintype.ofFinite _;obtain⟨K,hK⟩:=dF.l ae;have al:=(cP.l hK).2;obtain⟨u,hu⟩:=K.r;have an:H.degree u=2:=al u hu;rw[<-aR]at an;obtain⟨v,hv⟩:=dF.l (by omega:0<(H.neighborFinset u).card);exact⟨(u,v,k),cP.r ⟨dK _,(H.aK u v).l hv,by dsimp only;rwa[show H.connectedComponentMk u=K from hu]⟩⟩
   obtain⟨⟨u,v,k⟩,hmem,hmin⟩:=o.exists_min_image (λ x=>(F G c x.1∩F G c x.2.1).card) am;have i:=(cP.l hmem).2;dsimp only at i;set H0:=X G c (aW k).1 (aW k).2;obtain⟨a,b,a5,j,g⟩:∃a b:B,a≠b/\c s(u,v)=a/\X G c a b=H0:=by rcases i.1.2 with h|h;{exact⟨(aW k).1,(aW k).2,(jL k).ne,h,rfl⟩};{exact⟨(aW k).2,(aW k).1,(jL k).ne.s,h,by ext p q;exact⟨λ⟨hpq,hc⟩=>⟨hpq,hc.s⟩,λ⟨hpq,hc⟩=>⟨hpq,hc.s⟩⟩⟩}
   have f:cG (X G c a b) ((X G c a b).connectedComponentMk u):=λ w hw=>by rw[jA g w];exact i.2 w (dX (by change H0.aC w u;rw[<-g];exact hW hw))
   have aP:=i.1.1;have r:a∈F G c u:=aF.r ⟨v,aP,j⟩;have a9:a∈F G c v:=aF.r ⟨u,aP.symm,by rw[aJ];exact j⟩
   have a4:∀w,(X G c a b).degree w=2->b∈F G c w:=λ w av=>by
    rw[gN hc]at av;by_contra aj;have:=cR (show F G c w∩{a,b}⊆{a} from λ z hz=>by simp at hz ⊢;rcases hz.2 with rfl|rfl;rfl;exact P hz.1 aj)
    rw[nC]at this;omega
   have m:=a4 u (f u rfl);have a8:=a4 v (f v (dX ⟨Walk.cons ⟨aP.symm,O (by rw[aJ];exact j)⟩ Walk.nil⟩));have ak:2<=(F G c u∩F G c v).card:=by
    have:=cR (show({a,b}:aA B)⊆F G c u∩F G c v from λ z hz=>by simp at hz;rcases hz with rfl|rfl<;>exact fG.r ⟨‹_›,‹_›⟩)
    rwa[eD a5]at this
   have ao:(F G c u∩F G c v).card<=4:=(by have:=cR (mK (s₁:=F G c u) (s₂:=F G c v));rwa[hO hc,J u]at this);have l:∀x y,(X G c a b).A x y->(X G c a b).aC u x->(F G c u∩F G c v).card<=(F G c x∩F G c y).card:=λ x y ah aq=>
    hmin (x,y,k) (cP.r ⟨dK _,by dsimp only;change H0.A x y;rw[<-g];exact ah,by dsimp only;have ag:H0.aC u x:=(by rw[<-g];exact aq);exact(dX ag.s).s▸i.2⟩)
   have ab:∃c':Y V->B,aD G c'/\bT G c'<bT G c:=(by rcases(by omega:(F G c u∩F G c v).card=4\/(F G c u∩F G c v).card=3\/(F G c u∩F G c v).card=2) with ad|af|au;{exact sd J t c hc aP a b a5 j r m f (λ x y h1 h2=>ad▸l x y h1 h2) ad};{exact sc J t c hc aP a b a5 j r a9 m a8 f (λ x y h1 h2=>af▸l x y h1 h2) af};{exact sh J t c hc aP a b a5 j r a9 m a8 f au});obtain⟨c',ar,aw⟩:=ab;exact ih (bT G c') aE c' ar rfl
 exact aa (bT G a6) a6 ac rfl
end TriFreeMain
end H1Proof
namespace H1Proof
section GadgetEngine
variable {V W:Type} [cL V] [bW V] [cL W] [bW W]
lemma qp{c:Z V}{u v:V}(p:c.Walk u v)(hp:p.IsPath):∀w∈p.support,w≠u->w≠v->∃a b:V,a≠b/\a∈p.support/\b∈p.support/\c.A w a/\c.A w b:=by
 induction p with
 | nil=>intro w j s _;simp only[oF,kV]at j;exact P j s
 | @cons x y z d q ih=>
  intro w j k f;have i:w∈q.support:=(dW.l (eI _ _▸j)).resolve_left k;by_cases g:w=y
  {
   subst g;cases q with
   | nil=>exact P rfl f
   | @cons _ t _ l r=>
    exact⟨x,t,λ h=>((Walk.cons_isPath_iff d _).l hp).2 (by rw[h];exact gS w (kD r)),
     kD _,by simp[kD],d.s,l⟩}
  {obtain⟨a,b,o,ha,hb,m,a4⟩:=ih hp.of_cons w i g f;exact⟨a,b,o,gS x ha,gS x hb,m,a4⟩}
lemma pP{c:Z V}[aB c.A](eA:∀w,c.degree w<=2){x y:V}(hx:c.degree x=1)(hy:c.degree y=1)(o:x≠y)(hr:c.aC x y):∀z,c.aC x z->z≠x->z≠y->c.degree z=2:=by
 obtain⟨p,hp⟩:=hr.exists_isPath;have d:∀{w t:V},c.degree w=1->c.A w t->∀i,c.A w i->i=t:=λ{w t} hd l i f=>by
  have m:=(cU (show({t}:aA V)⊆c.neighborFinset w from λ a ha=>by rw[aO.l ha];exact(c.aK w t).r l) (by rw[aR,hd,nC])).s
  exact aO.l (m▸(c.aK w i).r f)
 have k:∀w∈p.support,∀i,c.A w i->i∈p.support:=λ w hw i f=>by
  by_cases s:w=x
  {
   subst s;cases p with
   | nil=>exact P rfl o
   | @cons _ t _ a8 q=>rw[d hx a8 i f];exact gS w (kD _)};{
   by_cases a4:w=y
   {
    subst a4;cases hpr:p.reverse with
    | nil=>exact P rfl o
    | @cons _ t _ l q=>
     rw[d hy l i f];have:t∈p.reverse.support:=(by rw[hpr];simp[kD]);simpa[oH] using this};{
    obtain⟨a,b,j,ha,hb,aa,a9⟩:=qp p hp w hw s a4;have m:=(cU (show({a,b}:aA V)⊆c.neighborFinset w from λ t ht=>by simp at ht;rcases ht with rfl|rfl<;>exact(c.aK w _).r ‹_›) (by rw[aR,eD j];exact eA w)).s
    have hm:i∈({a,b}:aA V):=m▸(c.aK w i).r f;simp at hm;rcases hm with rfl|rfl<;>assumption}}
 have g:∀z,c.aC x z->z∈p.support:=λ z ⟨q⟩=>by
  have u:∀{a b:V}(r:c.Walk a b),a∈p.support->b∈p.support:=λ r=>by induction r with|nil=>exact id|cons j _ ih=>exact λ ha=>ih (k _ ha _ j)
  exact u q (kD p)
 intro z a6 a5 a7;obtain⟨a,b,j,_,_,ad,ab⟩:=qp p hp z (g z a6) a5 a7;have ac:2<=c.degree z:=by rw[<-aR,<-eD j];exact cR λ t ht=>by simp at ht;rcases ht with rfl|rfl<;>exact(c.aK z _).r ‹_›
 have:=eA z;omega
lemma sg{a:Z V}[aB a.A](eA:∀w,a.degree w<=2){x y z:V}(i:a.degree x=1)(g:a.degree y=1)(k:a.degree z=1)(b:x≠y)(f:x≠z)(c:y≠z)(j:a.aC x y):¬ a.aC x z:=λ d=>by have:=pP eA i g b j z d f.s c.s;omega
lemma iZ{G b a:Z V}[aB G.A][aB b.A][aB a.A](d:∀u v,G.A u v↔b.A u v\/a.A u v)(f:∀u v,¬ (b.A u v/\a.A u v))(x:V):G.degree x=b.degree x+a.degree x:=by
 rw[<-aR,<-aR,<-aR,
  show G.neighborFinset x=b.neighborFinset x∪a.neighborFinset x from by ext y;simp only[dT,ke];exact d x y,
  oN (kF.r λ y c g=>f x y ⟨(b.aK x y).l c,(a.aK x y).l g⟩)]
abbrev nc(Q aX:Z V)[aB Q.A][aB aX.A](bB:Z W)[aB bB.A](ι:V->W)(c_G:Y V->B)(c_H:Y W->B)(a b:B):Prop:=
 (∀v:V,¬ cG (X aX c_G a b) ((X aX c_G a b).connectedComponentMk v))/\
 (∀x y:V,x≠y->(X aX c_G a b).degree x=1->(X aX c_G a b).degree y=1->(X aX c_G a b).aC x y->(X Q c_G a b).degree x=1->(X Q c_G a b).degree y=1->(X bB c_H a b).aC (ι x) (ι y)\/
  (¬ (X Q c_G a b).aC x y/\
   ∀z:V,(X aX c_G a b).degree z=1->(X Q c_G a b).degree z=1->(∃z':V,z'≠z/\(X aX c_G a b).degree z'=1/\(X Q c_G a b).degree z'=1/\(X aX c_G a b).aC z z')->
    z=x\/z=y))
lemma qt{G Q aX:Z V}[aB G.A][aB Q.A][aB aX.A]{H bB:Z W}[aB H.A][aB bB.A]{P_ext:V->Prop}{ι:V->W}(fJ:∀u v,G.A u v↔Q.A u v\/aX.A u v)(gJ:∀u v,¬ (Q.A u v/\aX.A u v))(an:∀u v,Q.A u v->P_ext u/\P_ext v)(ai:∀u v,P_ext u->P_ext v->ι u=ι v->u=v)(iC:∀u v,Q.A u v->H.A (ι u) (ι v))(dB:bB<=H)(dI:∀u v,Q.A u v->¬ bB.A (ι u) (ι v)){b0:Y V->B}{c_H:Y W->B}(ce:aD G b0)(bE:aD H c_H)(bo:bA H c_H)(b7:∀u v,Q.A u v->b0 s(u,v)=c_H s(ι u,ι v))(bi:∀a b:B,a<b->nc Q aX bB ι b0 c_H a b):bA G b0:=by
 have am:=λ a b ay=>(bi a b ay).1;have c9:=λ a b ay=>(bi a b ay).2;rw[<-ko ce];unfold bT;rw[nH];intro pi _;set a:=(aW pi).1;set b:=(aW pi).2;have ay:a<b:=jL pi;set d:=X G b0 a b;set f:=X Q b0 a b;set i:=X aX b0 a b;set j:=X H c_H a b;set g:=X bB c_H a b;have b9:∀u v,d.A u v↔f.A u v\/i.A u v:=λ u v=>by simp only[d,f,i,X,fJ];tauto
 have a7:∀x,d.degree x=f.degree x+i.degree x:=iZ b9 λ u v ⟨h1,h2⟩=>gJ u v ⟨h1.1,h2.1⟩;have a9:f<=d:=λ _ _ h=>(b9 _ _).r (O h);have af:i<=d:=λ _ _ h=>(b9 _ _).r (I h);have b3:∀w,d.degree w<=2:=fE ce a b;have au:∀w,f.degree w<=2:=λ w=>by have:=a7 w;have:=b3 w;omega
 have ac:∀w,i.degree w<=2:=λ w=>by have:=a7 w;have:=b3 w;omega
 have ab:∀w,j.degree w<=2:=fE bE a b;have a8:g<=j:=λ _ _ h=>⟨dB h.1,h.2⟩;have av:∀w,g.degree w<=2:=λ w=>by
   have:g.degree w<=j.degree w:=(by rw[<-aR,<-aR];exact cR λ y hy=>(j.aK w y).r (a8 ((g.aK w y).l hy)));have:=ab w;omega
 have aw:∀K:j._C,¬ cG j K:=λ K hK=>by have h0:gC j=0:=(nH.l ((ko bE).r bo)) pi (dK pi);have:=oC hK;omega
 have a4:∀x,(f.neighborFinset x).image ι⊆j.neighborFinset (ι x):=λ x y hy=>by obtain⟨z,hz,rfl⟩:=dE.l hy;have h:=(f.aK x z).l hz;exact(j.aK _ _).r ⟨iC x z h.1,b7 x z h.1▸h.2⟩
 have l:∀x,((f.neighborFinset x).image ι).card=f.degree x:=λ x=>by rw[oD λ bl bw ba c7 ar=>ai bl ba (an x bl ((f.aK x bl).l bw).1).2 (an x ba ((f.aK x ba).l c7).1).2 ar,aR]
 have ad:∀x,Disjoint ((f.neighborFinset x).image ι) (g.neighborFinset (ι x)):=λ x=>
   kF.r λ y bm d2=>by obtain⟨z,hz,rfl⟩:=dE.l bm;exact dI x z ((f.aK x z).l hz).1 ((g.aK _ _).l d2).1
 have ak:∀v,f.degree v=2->j.degree (ι v)=2/\j.neighborFinset (ι v)=(f.neighborFinset v).image ι:=λ v bc=>by
   have cg:2<=j.degree (ι v):=(by rw[<-aR,<-bc,<-l v];exact cR (a4 v));have:=ab (ι v);exact⟨aE,(cU (a4 v) (by rw[aR,l v];omega)).s⟩
 have a5:∀(U:Set W)(b4:W),b4∈U->(∀w∈U,j.degree w=2/\∀w',j.A w w'->w'∈U)->False:=λ U b4 c6 cf=>by
   have b6:∀w,j.aC b4 w->w∈U:=λ w ⟨q⟩=>by
     have cj:∀{bp br:W}(r:j.Walk bp br),bp∈U->br∈U:=λ r=>by induction r with|nil=>exact id|cons ay _ ih=>exact λ ha=>ih ((cf _ ha).2 _ ay)
     exact cj q c6
   exact aw (j.connectedComponentMk b4) λ w hw=>(cf w (b6 w (hW hw.s))).1
 by_contra bq;unfold gC at bq;obtain⟨K,bv⟩:=dF.l (qF bq);have hK:cG d K:=by classical exact(cP.l bv).2
 obtain⟨al,rfl⟩:=K.r;by_cases ah:∃u:V,d.aC al u/\1<=i.degree u
 {
  obtain⟨bd,bg,bb⟩:=ah;have ⟨m,be,b8⟩:∃m:V,d.aC al m/\i.degree m=1:=by
    have bf:=am a b ay bd;unfold cG at bf;push Not at bf;obtain⟨m,bj,az⟩:=bf;have b5:i.aC bd m:=hW bj.s;have cx:1<=i.degree m:=by
      by_cases cd:bd=m;exact cd▸bb
      obtain⟨p⟩:=b5;cases p.reverse with
      | nil=>exact P rfl cd
      | @cons _ t _ cc _=>rw[<-aR];exact dF.r ⟨t,(i.aK m t).r cc⟩
    have:=ac m;change i.degree m≠2 at az;exact⟨m,bg.t (b5.mono af),aE⟩
  let c:V->Prop:=λ x=>d.aC al x/\i.degree x=1;have k:∀x,c x->f.degree x=1:=λ x ⟨hr,h1⟩=>by have:=hK x (dX hr.s);have:=a7 x;omega
  have aa:∀x,c x->P_ext x:=λ x hx=>by obtain⟨t,ht⟩:=dF.l (by rw[aR,k x hx];omega:0<(f.neighborFinset x).card);exact(an x t ((f.aK x t).l ht).1).1
  have o:∀x,c x->∃y,c y/\y≠x/\i.aC x y:=λ x hx=>by obtain⟨y,ao,bm,bh⟩:=dA.mf ac hx.2;exact⟨y,⟨hx.1.t (bh.mono af),bm⟩,ao,bh⟩
  have aq:∀x,c x->∃y,c y/\y≠x/\f.aC x y:=λ x hx=>by obtain⟨y,ao,bm,bh⟩:=dA.mf au (k x hx);have cm:=hx.1.t (bh.mono a9);have:=hK y (dX cm.s);have:=a7 y;exact⟨y,⟨cm,aE⟩,ao,bh⟩
  by_cases a6:∀x y,c x->c y->x≠y->i.aC x y->g.aC (ι x) (ι y)
  {
   let U:Set W:={w|(∃x v,c x/\f.aC x v/\w=ι v)\/(∃x,c x/\g.aC (ι x) w)};have ag:∀x,c x->g.degree (ι x)=1/\j.degree (ι x)=2/\∀w',j.A (ι x) w'->w'∈U:=λ x hx=>by
     obtain⟨y,hy,ao,aj⟩:=o x hx;have bn:ι x≠ι y:=λ h=>ao (ai y x (aa y hy) (aa x hx) h.s);have bs:1<=g.degree (ι x):=by
       obtain⟨p⟩:=a6 x y hx hy ao.s aj;have cu:∀{w1 w2:W},g.Walk w1 w2->w1≠w2->1<=g.degree w1:=λ q cy=>by
         cases q with
         | nil=>exact P rfl cy
         | @cons _ t _ cc _=>rw[<-aR];exact dF.r ⟨t,(g.aK _ t).r cc⟩
       exact cu p bn
     have ax:(f.neighborFinset x).image ι∪g.neighborFinset (ι x)⊆j.neighborFinset (ι x):=Finset.union_subset (a4 x) λ z hz=>(j.aK _ z).r (a8 ((g.aK _ z).l hz))
     have ci:((f.neighborFinset x).image ι∪g.neighborFinset (ι x)).card=f.degree x+g.degree (ι x):=(by rw[oN (ad x),l x,aR]);have d1:=cR ax;rw[aR,ci]at d1;have:=k x hx;have:=ab (ι x);have ar:=(cU ax (by rw[aR,ci];omega)).s;refine⟨aE,aE,λ w' ae=>?_⟩;rcases ke.l (ar▸(j.aK _ w').r ae) with h1|h2;{obtain⟨z,hz,rfl⟩:=dE.l h1;exact O ⟨x,z,hx,⟨Walk.cons ((f.aK x z).l hz) Walk.nil⟩,rfl⟩};{exact I ⟨x,hx,⟨Walk.cons ((g.aK _ w').l h2) Walk.nil⟩⟩}
   exact a5 U (ι m) (O ⟨m,m,⟨be,b8⟩,Reachable.refl _,rfl⟩) λ w hw=>by
     rcases hw with⟨x,v,hx,ca,rfl⟩|⟨x,hx,cl⟩
     {
      by_cases bz:c v;exact(ag v bz).2
      have ck:=hx.1.t (ca.mono a9);have cq:i.degree v≠1:=λ h=>bz ⟨ck,h⟩;have cr:1<=f.degree v:=by
        obtain⟨p⟩:=ca;cases p.reverse with
        | nil=>exact P (bz hx) id
        | @cons _ t _ cw _=>rw[<-aR];exact dF.r ⟨t,(f.aK v t).r cw⟩
      have bc:f.degree v=2:=(by have:=hK v (dX ck.s);have:=a7 v;omega);obtain⟨bk,ar⟩:=ak v bc;exact⟨bk,λ w' ae=>by obtain⟨z,hz,rfl⟩:=dE.l (ar▸(j.aK _ w').r ae);exact O ⟨x,z,hx,ca.t ⟨Walk.cons ((f.aK v z).l hz) Walk.nil⟩,rfl⟩⟩};{
      obtain⟨y,hy,ao,aj⟩:=o x hx;by_cases ch:w=ι x;exact ch▸(ag x hx).2
      by_cases cp:w=ι y;exact cp▸(ag y hy).2
      have cz:=pP av (ag x hx).1 (ag y hy).1 (λ h=>ao (ai y x (aa y hy) (aa x hx) h.s)) (a6 x y hx hy ao.s aj) w cl ch cp;have ax:g.neighborFinset w⊆j.neighborFinset w:=λ z hz=>(j.aK w z).r (a8 ((g.aK w z).l hz));have cg:=cR ax;rw[aR,aR,cz]at cg;have:=ab w;have ar:=(cU ax (by rw[aR,aR];omega)).s;exact⟨aE,λ w' ae=>I ⟨x,hx,cl.t ⟨Walk.cons ((g.aK w w').l (ar▸(j.aK w w').r ae)) Walk.nil⟩⟩⟩}};{
   push Not at a6;obtain⟨x,y,hx,hy,cv,aj,bx⟩:=a6;rcases c9 a b ay x y cv hx.2 hy.2 aj (k x hx) (k y hy) with hH|⟨bt,bu⟩
   {exact bx hH};{
    obtain⟨z,hz,ct,c8⟩:=aq x hx;obtain⟨z',cn,cb,co⟩:=o z hz;rcases bu z hz.2 (k z hz) ⟨z',cb,cn.2,k z' cn,co⟩ with rfl|rfl;exact ct rfl;exact bt c8}}};{
  push Not at ah;exact a5 {w|∃v,d.aC al v/\w=ι v} (ι al) ⟨al,Reachable.refl _,rfl⟩ λ w hw=>by
    obtain⟨v,hv,rfl⟩:=hw;have bc:f.degree v=2:=(by have:=ah v hv;have:=hK v (dX hv.s);have:=a7 v;omega);obtain⟨bk,ar⟩:=ak v bc;exact⟨bk,λ w' ae=>by obtain⟨z,hz,rfl⟩:=dE.l (ar▸(j.aK _ w').r ae);exact⟨z,hv.t ⟨Walk.cons (a9 ((f.aK v z).l hz)) Walk.nil⟩,rfl⟩⟩}
structure bJ where
 nI:Nat
 nB:Nat
 nN:Nat
 bK:bH (Nat × Nat × B)
 jI:bH (Nat × Nat × B)
 lx:bH (Nat × B)
 cV:bH (B × B × Nat × Nat)
 deriving DecidableEq
namespace bJ
def bC(s:bJ):Nat:=s.nI+s.nB
def fX(s:bJ):Nat:=s.nI+s.nB+s.nN
def dR(e:Nat × Nat × B)(x:Nat):cK:=e.1==x||e.2.1==x
def iA(e:Nat × Nat × B)(x y:Nat):cK:=(e.1==x&&e.2.1==y)||(e.1==y&&e.2.1==x)
def gU(edges:bH (Nat × Nat × B))(x:Nat):bH B:=edges.filterMap λ e=>if dR e x then some e.2.2 else none
def mg{α:Type}[BEq α]:bH α->cK|[]=>true|a :: t=>!t.contains a&&mg t
def lw(a b:B)(e:Nat × Nat × B):cK:=e.2.2==a||e.2.2==b
def fP(edges:bH (Nat × Nat × B))(a b:B)(x y:Nat):cK:=edges.any λ e=>lw a b e&&iA e x y
def k3(edges:bH (Nat × Nat × B))(a b:B)(n:Nat)(x:Nat):Nat:=((jo n).filter λ y=>fP edges a b x y).length
def jX(edges:bH (Nat × Nat × B))(a b:B)(n:Nat):Nat->bH Nat->bH Nat
 | 0,vis=>vis
 | k+1,vis=>
  let next:=(jo n).filter λ y=>!vis.contains y&&vis.any λ x=>fP edges a b x y
  if next.isEmpty then vis else jX edges a b n k (vis++next)
def iW(edges:bH (Nat × Nat × B))(a b:B)(n:Nat)(x y:Nat):cK:=(jX edges a b n n [x]).contains y
def lE(s:bJ)(x:Nat)(a:B):cK:=s.nI<=x&&x<s.bC&&!(gU s.jI x).contains a&&!s.lx.contains (x - s.nI,a)
def ly(s:bJ)(a b:B)(x:Nat):B:=match (gU s.bK x).filter λ c=>c==a||c==b with | [c]=>if c==a then b else a | _=>a
def kO(s:bJ)(a b:B)(x:Nat):cK:=s.nI<=x&&x<s.bC&&k3 s.bK a b s.bC x==1&&s.lE x (s.ly a b x)
def pt(s:bJ)(a b:B)(x y:Nat):cK:=
 let d:=x - s.nI;let c:=y - s.nI
 s.cV.any λ(fa,fb,u,v)=>((fa==a&&fb==b)||(fa==b&&fb==a))&&((u==d&&v==c)||(u==c&&v==d))
def lF(s:bJ)(a b:B):cK:=
 let g:=(jo s.bC).all λ x=>k3 s.bK a b s.bC x !=2||(jo s.bC).any λ y=>k3 s.bK a b s.bC y==1&&iW s.bK a b s.bC x y
 let d:=(jo s.bC).filter (s.kO a b)
 let c:=d.filter λ x=>d.any λ y=>x !=y&&iW s.bK a b s.bC x y
 let f:=c.all λ x=>c.all λ y=>!(x<y&&iW s.bK a b s.bC x y)||iW s.jI a b s.fX x y||(c.length<=2&&s.pt a b x y)
 g&&f
def check(s:bJ):cK:=
 let f:=s.bK.all (λ e=>e.1<s.bC&&e.2.1<s.bC&&e.1 !=e.2.1&&(e.1<s.nI||e.2.1<s.nI))&&(jo s.bK.length).all λ i=>(jo s.bK.length).all λ j=>!(i<j)||match s.bK[i]?,s.bK[j]? with | some e1,some e2=>!iA e1 e2.1 e2.2.1 | _,_=>true
 let d:=s.jI.all (λ e=>s.nI<=e.1&&e.1<s.fX&&s.nI<=e.2.1&&e.2.1<s.fX&&e.1 !=e.2.1)
 let b:=(jo s.bC).all λ x=>mg (gU s.bK x)
 let c:=(jo s.nB).all λ k=>(gU s.bK (s.nI+k)).all λ g=>!s.lE (s.nI+k) g
 let a:=(jD 15).all λ l=>s.lF (aW l).1 (aW l).2
 f&&d&&b&&c&&a
lemma me{α:Type}[BEq α][LawfulBEq α](l:bH α)(a:α):l.contains a=false↔a∉l:=by rw[qN,ne_eq,nM]
lemma o5{α:Type}[bW α]:∀l:bH α,mg l=true↔l.Nodup
 | []=>by simp[mg]
 | a :: t=>by simp only[mg,bL,jT,me,eZ,o5 t]
lemma pa{edges:bH (Nat × Nat × B)}{a b:B}{n x y:Nat}(hx:x<n)(t:iW edges a b n x y=true):Relation.ReflTransGen (λ u v=>u<n/\v<n/\fP edges a b u v=true) x y:=by
 have m:∀k(c:bH Nat),(∀w∈c,w<n)->∀z∈jX edges a b n k c,
   ∃w∈c,Relation.ReflTransGen (λ u v=>u<n/\v<n/\fP edges a b u v=true) w z:=λ k=>by
  induction k with
  | zero=>exact λ c _ z g=>⟨z,g,.refl⟩
  | succ k s=>
   intro c f z g;unfold jX at g;dsimp only at g;split at g;{exact⟨z,g,.refl⟩};{
    obtain⟨u,q,l⟩:=s _ (λ w d=>(qO.l d).e (f w) (λ h=>iT.l (fA.l h).1)) z g;rcases qO.l q with r|p;{exact⟨u,r,l⟩};{
     simp only[fA,iT,bL,gY]at p;obtain⟨i,_,w,d,j⟩:=p;exact⟨w,d,.head ⟨f w d,i,j⟩ l⟩}}
 obtain⟨w,d,o⟩:=m n [x] (λ w d=>(kV.l d)▸hx) y (by simpa[iW,nM] using t);exact(kV.l d)▸o
lemma re{edges:bH (Nat × Nat × B)}{a b:B}{n x y:Nat}(hx:x<n)(hr:Relation.ReflTransGen (λ u v=>u<n/\v<n/\fP edges a b u v=true) x y):iW edges a b n x y=true:=by
 have a4:∀k(c:bH Nat),c.Nodup->(∀w∈c,w<n)->n - c.length<=k->
   ∀u∈jX edges a b n k c,∀v<n,fP edges a b u v=true->v∈jX edges a b n k c:=λ k=>by
  induction k with
  | zero=>
   intro c m j t _ _ v s _;have g:c.toFinset⊆Finset.range n:=λ w l=>oL.r (j w (fT.l l));have h1:=oR m;have h2:=cR g;rw[Finset.card_range]at h2;exact fT.l ((cU g (by rw[Finset.card_range];omega))▸oL.r s)
  | succ k q=>
   intro c m j t u o v s aP;unfold jX at o ⊢;dsimp only at o ⊢;set d:=(jo n).filter λ y=>!c.contains y&&c.any λ x=>fP edges a b x y;by_cases f:d.isEmpty=true
   {
    simp only[f,↓reduceIte]at o ⊢;by_contra a5;have hm:v∈d:=(by simp only[d,fA,iT,bL,jT,me,gY];exact⟨s,a5,u,o,aP⟩);cases hnx:d with | nil=>exact fU (hnx▸hm) | cons _ _=>rw[hnx]at f;simp at f};{
    simp only[f,gO,↓reduceIte]at o ⊢;have a6:0<d.length:=(by cases hnx:d with | nil=>exact P (by rw[hnx];rfl) f | cons _ _=>simp);exact q (c++d) (nF.r ⟨m,List.nodup_range.filter _,λ a ha b hb z=>by
     have:=(fA.l (z▸hb)).2;simp only[bL,jT,me]at this;exact this.1 ha⟩)
     (λ w l=>(qO.l l).e (j w) (λ h=>iT.l (fA.l h).1)) (by rw[List.length_append];omega) u o v s aP}
 have g:∀k c,∀w∈c,w∈jX edges a b n k c:=λ k=>by induction k with|zero=>exact λ _ _ h=>h|succ k q=>intro c w l;unfold jX;dsimp only;split;exact l;exact q _ w (List.mem_append_left _ l)
 have i:=a4 n [x] (List.nodup_singleton x) (λ w l=>(kV.l l)▸hx) dM;have r:y∈jX edges a b n n [x]:=by induction hr with|refl=>exact g n [x] x (sx x)|tail _ p q=>exact i _ q _ p.2.1 p.2.2
 simpa[iW,nM] using r
noncomputable def l1(s:bJ)(L:Fin s.bC->V)(ι:V->W)(c_H:Y W->B)(e:Y V):B:=
 match s.bK.find? (λ a=>if h1:a.1<s.bC then if h2:a.2.1<s.bC then decide (e=s(L ⟨a.1,h1⟩,L ⟨a.2.1,h2⟩)) else false else false) with
 | some a=>a.2.2
 | none=>e.lift ⟨λ x y=>c_H s(ι x,ι y),λ _ _=>by dsimp only;rw[aJ]⟩
lemma p5(s:bJ)(L:Fin s.bC->V)(l:gT L)(ι:V->W)(c_H:Y W->B)(d:s.check=true){q:Nat × Nat × B}(w:q∈s.bK)(h1:q.1<s.bC)(h2:q.2.1<s.bC):s.l1 L ι c_H s(L ⟨q.1,h1⟩,L ⟨q.2.1,h2⟩)=q.2.2:=by
 unfold l1;unfold check at d;simp only[bL]at d;have u:=d.1.1.1.1.1;have r:=d.1.1.1.1.2;simp only[dP,iT]at r;set p:(Nat × Nat × B)->cK:=λ e=>if h1':e.1<s.bC then if h2':e.2.1<s.bC then decide (s(L ⟨q.1,h1⟩,L ⟨q.2.1,h2⟩)=s(L ⟨e.1,h1'⟩,L ⟨e.2.1,h2'⟩)) else false else false
 cases hfind:s.bK.find? p with
 | none=>exact P (oS.l hfind q w) (by simp[p,h1,h2])
 | some a6=>
  have g:=List.mem_of_find?_eq_some hfind;have k:=List.find?_some hfind;obtain⟨i,hi,rfl⟩:=oT w;obtain⟨j,hj,rfl⟩:=oT g;by_cases x:i=j;· subst x;rfl
  {
   exfalso;have t:=dP.l u _ g;simp only[bL,decide_eq_true_eq]at t;simp only[p,t.1.1.1,t.1.1.2,↓reduceDIte,decide_eq_true_eq,bY]at k;have c:iA s.bK[i] s.bK[j].1 s.bK[j].2.1=true:=(by rcases k with⟨m,o⟩|⟨m,o⟩<;>simp[iA,gZ (l m),gZ (l o)]);have y:∀a b(m:a<s.bK.length)(o:b<s.bK.length),a<b->iA s.bK[a] s.bK[b].1 s.bK[b].2.1=false:=λ a b m o a5=>by have h':=r a m b o;simp only[cZ,jT,decide_eq_false_iff_not,not_lt,sy m,sy o]at h';exact h'.resolve_left aE
   rcases Nat.lt_or_gt_of_ne x with z|a4;{rw[y i j hi hj z]at c;exact Bool.noConfusion c};{
    have f:iA s.bK[j] s.bK[i].1 s.bK[i].2.1=true:=(by simp only[iA,cZ,bL,dL]at c ⊢;rcases c with⟨m,o⟩|⟨m,o⟩;exact O ⟨m.s,o.s⟩;exact I ⟨o.s,m.s⟩);rw[y j i hj hi a4]at f;exact Bool.noConfusion f}}
lemma qW(s:bJ)(L:Fin s.bC->V)(ι:V->W)(c_H:Y W->B)(a:s.check=true){x y:V}(j:∀i:Fin s.nI,x≠L ⟨i.1,by unfold bC;omega⟩)(g:∀i:Fin s.nI,y≠L ⟨i.1,by unfold bC;omega⟩):s.l1 L ι c_H s(x,y)=c_H s(ι x,ι y):=by
 unfold l1;unfold check at a;simp only[bL]at a;have d:s.bK.find? (λ b=>if h1:b.1<s.bC then if h2:b.2.1<s.bC then decide (s(x,y)=s(L ⟨b.1,h1⟩,L ⟨b.2.1,h2⟩)) else false else false)=none:=by
  rw[oS];intro b f;have c:=dP.l a.1.1.1.1.1 b f;simp only[bL,cZ,decide_eq_true_eq]at c;simp only[c.1.1.1,c.1.1.2,↓reduceDIte,decide_eq_true_eq,bY];rintro(⟨rfl,rfl⟩|⟨rfl,rfl⟩)<;>rcases c.2 with h|h
  {exact j ⟨b.1,h⟩ rfl};{exact g ⟨b.2.1,h⟩ rfl};{exact g ⟨b.1,h⟩ rfl};{exact j ⟨b.2.1,h⟩ rfl}
 rw[d];rfl
lemma nW{edges:bH (Nat × Nat × B)}{a b:B}{n:Nat}{d:Z V}[aB d.A]{L:Fin n->V}{isAct:Fin n->Prop}(i:∀j l,isAct j->isAct l->L j=L l->j=l)(c:∀x y,fP edges a b x y=true->∃(hx:x<n)(m:y<n),isAct ⟨x,hx⟩/\isAct ⟨y,m⟩)(g:∀j l,isAct j->isAct l->(fP edges a b j.1 l.1=true↔d.A (L j) (L l)))(f:∀u w,d.A u w->∃j l,isAct j/\isAct l/\u=L j/\w=L l/\fP edges a b j.1 l.1=true)(k:Fin n)(hk:isAct k):d.degree (L k)=k3 edges a b n k.1:=by
 rw[<-aR];unfold k3;rw[<-oR (List.nodup_range.filter _)];symm;refine qI (λ y m=>L ⟨y,iT.l (fA.l (fT.l m)).1⟩) (λ y m=>by have hm:=fA.l (fT.l m);obtain⟨_,s,_,p⟩:=c k.1 y hm.2;exact(d.aK _ _).r ((g k ⟨y,s⟩ hk p).l hm.2)) (λ y1 a4 y2 q t=>aU Fin.val (i _ _ (c k.1 y1 (fA.l (fT.l a4)).2).2.2.2 (c k.1 y2 (fA.l (fT.l q)).2).2.2.2 t)) (λ w hw=>by obtain⟨j1,j2,r,_,a5,z,o⟩:=f _ _ ((d.aK _ _).l hw);have:=i k j1 hk r a5;subst this;exact⟨j2.1,fT.r (fA.r ⟨iT.r j2.2,o⟩),z.s⟩)
lemma pg(s:bJ){a b:B}(bb:s.lF a b=true){Q aX:Z V}[aB Q.A][aB aX.A]{bB:Z W}[aB bB.A]{ac:Y V->B}{c_H:Y W->B}{ι:V->W}{L:Fin s.bC->V}{vH:Fin s.fX->W}{isAct:Fin s.bC->Prop}(a6:∀g m,isAct g->isAct m->L g=L m->g=m)(o:∀x y,fP s.bK a b x y=true->∃(hx:x<s.bC)(hy:y<s.bC),isAct ⟨x,hx⟩/\isAct ⟨y,hy⟩)(t:∀g m,isAct g->isAct m->(fP s.bK a b g.1 m.1=true↔(X aX ac a b).A (L g) (L m)))(r:∀u w,(X aX ac a b).A u w->∃g m,isAct g/\isAct m/\u=L g/\w=L m/\fP s.bK a b g.1 m.1=true)(f:∀z:V,(X aX ac a b).degree z=1->(X Q ac a b).degree z=1->∃(zi:Fin s.bC),isAct zi/\s.nI<=zi.1/\z=L zi/\s.kO a b zi.1=true)(aa:∀(k:Fin s.bC),s.nI<=k.1->vH ⟨k.1,by unfold fX;unfold bC at *;omega⟩=ι (L k))(b4:∀ed∈s.jI,ed.2.2=a\/ed.2.2=b->∃(h1:ed.1<s.fX)(h2:ed.2.1<s.fX),(X bB c_H a b).A (vH ⟨ed.1,h1⟩) (vH ⟨ed.2.1,h2⟩))(av:∀q∈s.cV,(q.1=a/\q.2.1=b\/q.1=b/\q.2.1=a)->∀(h1:q.2.2.1<s.nB)(h2:q.2.2.2<s.nB),¬ (X Q ac a b).aC (L ⟨s.nI+q.2.2.1,by unfold bC;omega⟩) (L ⟨s.nI+q.2.2.2,by unfold bC;omega⟩)):nc Q aX bB ι ac c_H a b:=by
 let d:=X aX ac a b;let ae:=X Q ac a b;let a9:=X bB c_H a b;have ad:∀k:Fin s.bC,isAct k->d.degree (L k)=k3 s.bK a b s.bC k.1:=nW a6 o t r
 have l:∀{u w:V},d.aC u w->∀(g m:Fin s.bC),isAct g->isAct m->u=L g->w=L m->iW s.bK a b s.bC g.1 m.1=true:=λ⟨p⟩ g m h1 h2 hu hw=>by
   have ab:∀{x y:V}(q:d.Walk x y)(kx ky:Fin s.bC),isAct kx->isAct ky->x=L kx->y=L ky->Relation.ReflTransGen (λ i j=>i<s.bC/\j<s.bC/\fP s.bK a b i j=true) kx.1 ky.1:=λ q=>by
     induction q with
     | nil=>intro kx ky bi bh hx hy;have:=a6 kx ky bi bh (hx.s.t hy);subst this;exact .refl
     | cons bf _ ih=>intro kx ky bi bh hx hy;obtain⟨j1,j2,bx,c7,co,ce,br⟩:=r _ _ bf;have:=a6 kx j1 bi bx (hx.s.t co);subst this;exact .head ⟨kx.2,j2.2,br⟩ (ih j2 ky c7 bh ce hy)
   exact re g.2 (ab p g m h1 h2 hu hw)
 have a5:∀(g m:Fin s.bC),iW s.bK a b s.bC g.1 m.1=true->d.aC (L g) (L m):=λ g m ca=>by
   have ab:∀{x y:Nat},Relation.ReflTransGen (λ i j=>i<s.bC/\j<s.bC/\fP s.bK a b i j=true) x y->∀(hx:x<s.bC)(hy:y<s.bC),d.aC (L ⟨x,hx⟩) (L ⟨y,hy⟩):=λ hr=>by induction hr with|refl=>exact λ _ _=>.refl _|tail _ ak ih=>intro hx _;obtain⟨ck,_,cj,cd⟩:=o _ _ ak.2.2;exact(ih hx ck).t ⟨Walk.cons ((t _ _ cj cd).l ak.2.2) Walk.nil⟩
   exact ab (pa g.2 ca) g.2 m.2
 have a8:∀(g m:Fin s.bC),s.nI<=g.1->s.nI<=m.1->iW s.jI a b s.fX g.1 m.1=true->a9.aC (ι (L g)) (ι (L m)):=λ g m ch cc hr=>by
   rw[<-aa g ch,<-aa m cc];have ab:∀{x y:Nat},Relation.ReflTransGen (λ i j=>i<s.fX/\j<s.fX/\fP s.jI a b i j=true) x y->∀(hx:x<s.fX)(hy:y<s.fX),a9.aC (vH ⟨x,hx⟩) (vH ⟨y,hy⟩):=λ h=>by
     induction h with
     | refl=>exact λ _ _=>.refl _
     | tail _ ak ih=>
       intro hx hz;obtain⟨ed,bz,bj⟩:=gY.l ak.2.2;obtain⟨aq,ag⟩:=bL _ _ |>.l bj;simp only[lw,cZ,dL]at aq;obtain⟨e1,e2,bp⟩:=b4 ed bz aq;simp only[iA,cZ,bL,dL]at ag;exact(ih hx ak.1).t ⟨Walk.cons (by rcases ag with⟨r1,r2⟩|⟨r1,r2⟩;convert bp using 1<;>exact aU vH (aT bM).s;convert bp.s using 1<;>exact aU vH (aT bM).s) Walk.nil⟩
   have bs:g.1<s.fX:=(by unfold fX;have:=g.2;unfold bC at this;omega);have cf:m.1<s.fX:=(by unfold fX;have:=m.2;unfold bC at this;omega);exact ab (pa bs hr) bs cf
 unfold lF at bb;simp only[bL]at bb;obtain⟨b6,b0⟩:=bb;refine⟨λ v b8=>?_,λ x y bf cl aw bq cn bw=>?_⟩
 {
  have bt:d.degree v=2:=b8 v rfl;obtain⟨w,hw⟩:=dF.l (by rw[aR,bt];decide:0<(d.neighborFinset v).card);obtain⟨kv,_,cg,_,rfl,_,_⟩:=r _ _ ((d.aK _ _).l hw);have h1:=dP.l b6 kv.1 (iT.r kv.2);simp only[(ad kv cg).s.t bt,bne_self_eq_false,Bool.false_or,gY,iT,bL,dL]at h1;obtain⟨y,aw,a7,cp⟩:=h1;obtain⟨z,hz⟩:=List.exists_mem_of_ne_nil ((jo s.bC).filter (fP s.bK a b y)) (λ h=>by unfold k3 at a7;rw[h]at a7;simp at a7)
  have cq:=(ad ⟨y,aw⟩ (o y z (fA.l hz).2).2.2.1).t a7;have cr:d.degree (L ⟨y,aw⟩)=2:=b8 _ (dX (a5 kv ⟨y,aw⟩ cp).s);omega};{
  obtain⟨kx,ay,b7,rfl,am⟩:=f x cl cn;obtain⟨ky,az,b9,rfl,al⟩:=f y aw bw;have ah:kx.1≠ky.1:=λ h=>bf (aU L (aT h));have aj:=l bq kx ky ay az rfl rfl;have ao:=l bq.s ky kx az ay rfl rfl;set a4:=(jo s.bC).filter (s.kO a b);set c:=a4.filter λ u=>a4.any λ w=>u !=w&&iW s.bK a b s.bC u w;have an:∀(g m:Fin s.bC),s.kO a b g.1=true->s.kO a b m.1=true->g.1≠m.1->iW s.bK a b s.bC g.1 m.1=true->g.1∈c:=λ g m h1 h2 cb hr=>
    fA.r ⟨fA.r ⟨iT.r g.isLt,h1⟩,gY.r ⟨m.1,fA.r ⟨iT.r m.isLt,h2⟩,by simp[cb,hr]⟩⟩
  have ar:=an kx ky am al ah aj;have au:=an ky kx al am ah.s ao;have ba:∀(u w:Fin s.bC),s.nI<=u.1->s.nI<=w.1->u.1∈c->w.1∈c->u.1<w.1->iW s.bK a b s.bC u.1 w.1=true->
      a9.aC (ι (L u)) (ι (L w))\/(¬ ae.aC (L u) (L w)/\c.length<=2):=λ u w bv c9 c6 ci bd bu=>by
    have h1:=dP.l (dP.l b0 u.1 c6) w.1 ci;simp only[bd,bu,decide_true,Bool.and_self,Bool.not_true,Bool.false_or,cZ,bL,decide_eq_true_eq]at h1;rcases h1 with hH|⟨af,bk⟩;exact O (a8 u w bv c9 hH);refine I ⟨λ ai=>?_,af⟩;unfold pt at bk;simp only[gY,bL,cZ,dL]at bk;obtain⟨⟨fa,fb,q1,q2⟩,hqm,hqc,hquv⟩:=bk;dsimp only at hqc hquv;have:=u.2;have:=w.2;unfold bC at *
    rcases hquv with⟨h1,h2⟩|⟨h1,h2⟩;{have bc:L ⟨s.nI+q1,aE⟩=L u:=aU L (aT (by dsimp only;omega));have bl:L ⟨s.nI+q2,aE⟩=L w:=aU L (aT (by dsimp only;omega));exact av (fa,fb,q1,q2) hqm hqc (show q1<s.nB by omega) (show q2<s.nB by omega) (bc.s▸bl.s▸ai)};{have bc:L ⟨s.nI+q1,aE⟩=L w:=aU L (aT (by dsimp only;omega));have bl:L ⟨s.nI+q2,aE⟩=L u:=aU L (aT (by dsimp only;omega));exact av (fa,fb,q1,q2) hqm hqc (show q1<s.nB by omega) (show q2<s.nB by omega) (bc.s▸bl.s▸ai.s)}
  have ax:c.length<=2->∀z:V,d.degree z=1->ae.degree z=1->(∃z':V,z'≠z/\d.degree z'=1/\ae.degree z'=1/\d.aC z z')->z=L kx\/z=L ky:=λ af z hzL hzE ⟨z',hzz',hz'L,hz'E,hrzz'⟩=>by
    obtain⟨kz,bn,_,rfl,be⟩:=f z hzL hzE;obtain⟨bo,b5,_,rfl,b3⟩:=f z' hz'L hz'E;have cm:=(cU (show({kx.1,ky.1}:aA Nat)⊆c.toFinset from λ u hu=>by simp at hu;rcases hu with rfl|rfl<;>exact fT.r ‹_›) (by rw[oR ((List.nodup_range.filter _).filter _),eD ah];exact af)).s
    have hm:kz.1∈({kx.1,ky.1}:aA Nat):=cm▸fT.r (an kz bo be b3 (λ h=>hzz' (aU L (aT h)).s) (l hrzz' kz bo bn b5 rfl rfl));simp at hm;rcases hm with h|h<;>[left;right]<;>exact aU L (aT h)
  rcases Nat.lt_or_gt_of_ne ah with bd|c8;{rcases ba kx ky b7 b9 ar au bd aj with hH|⟨bm,bg⟩;exact O hH;exact I ⟨bm,ax bg⟩};{rcases ba ky kx b9 b7 au ar c8 ao with hH|⟨bm,bg⟩;exact O hH.symm;exact I ⟨λ h=>bm h.s,ax bg⟩}}
lemma pz(s:bJ)(aq:s.check=true){G Q aX:Z V}[aB G.A][aB Q.A][aB aX.A]{H bB:Z W}[aB H.A][aB bB.A]{L:Fin s.bC->V}(o:gT L){ι:V->W}{vH:Fin s.fX->W}(au:∀bi:Fin s.nB,vH ⟨s.nI+bi.1,by unfold fX;omega⟩=ι (L ⟨s.nI+bi.1,by unfold bC;omega⟩))(fJ:∀u v,G.A u v↔Q.A u v\/aX.A u v)(gJ:∀u v,¬ (Q.A u v/\aX.A u v))(jF:∀u v,Q.A u v->(∀i:Fin s.nI,u≠L ⟨i.1,by unfold bC;omega⟩)/\(∀i:Fin s.nI,v≠L ⟨i.1,by unfold bC;omega⟩))(b7:∀u v,(∀i:Fin s.nI,u≠L ⟨i.1,by unfold bC;omega⟩)->(∀i:Fin s.nI,v≠L ⟨i.1,by unfold bC;omega⟩)->ι u=ι v->u=v)(d:∀u v,aX.A u v↔∃f∈s.bK,∃(h1:f.1<s.bC)(h2:f.2.1<s.bC),(u=L ⟨f.1,h1⟩/\v=L ⟨f.2.1,h2⟩)\/(u=L ⟨f.2.1,h2⟩/\v=L ⟨f.1,h1⟩))(iC:∀u v,Q.A u v->H.A (ι u) (ι v))(dB:bB<=H)(dI:∀u v,Q.A u v->¬ bB.A (ι u) (ι v)){c_H:Y W->B}(bE:aD H c_H)(ce:bA H c_H)(ai:∀f∈s.jI,∀(h1:f.1<s.fX)(h2:f.2.1<s.fX),bB.A (vH ⟨f.1,h1⟩) (vH ⟨f.2.1,h2⟩)/\c_H s(vH ⟨f.1,h1⟩,vH ⟨f.2.1,h2⟩)=f.2.2)(bv:∀p∈s.lx,∀(hp:p.1<s.nB),p.2∉F Q (λ e=>e.lift ⟨λ x y=>c_H s(ι x,ι y),λ _ _=>by dsimp only;rw[aJ]⟩) (L ⟨s.nI+p.1,by unfold bC;omega⟩))(cy:∀q∈s.cV,∀(h1:q.2.2.1<s.nB)(h2:q.2.2.2<s.nB),¬ (X Q (λ e=>e.lift ⟨λ x y=>c_H s(ι x,ι y),λ _ _=>by dsimp only;rw[aJ]⟩) q.1 q.2.1).aC (L ⟨s.nI+q.2.2.1,by unfold bC;omega⟩) (L ⟨s.nI+q.2.2.2,by unfold bC;omega⟩)):aD G (s.l1 L ι c_H)/\bA G (s.l1 L ι c_H):=by
 set a7:=s.l1 L ι c_H;set bd:Y V->B:=λ e=>e.lift ⟨λ x y=>c_H s(ι x,ι y),λ _ _=>by dsimp only;rw[aJ]⟩
 have aw:=aq;unfold check at aw;simp only[bL]at aw;obtain⟨⟨⟨⟨⟨ah,_⟩,hwfHAdd⟩,hlocProp⟩,hbndProp⟩,hallPairs⟩:=aw;have m:∀u v,Q.A u v->a7 s(u,v)=c_H s(ι u,ι v):=λ u v aP=>qW s L ι c_H aq (jF u v aP).1 (jF u v aP).2;have a8:∀(bi:Fin s.nB)(b8:B),b8∈F Q a7 (L ⟨s.nI+bi.1,by unfold bC;omega⟩)->s.lE (s.nI+bi.1) b8=true:=λ bi b8 df=>by
  obtain⟨z,a6,dc⟩:=aF.l df;simp only[lE,bL,jT,decide_eq_true_eq,me,qP];refine⟨⟨⟨aE,by unfold bC;omega⟩,λ bf=>?_⟩,λ d5=>bv (bi.1,b8) d5 bi.isLt (aF.r ⟨z,a6,by dsimp only;exact(m _ z a6).s.t dc⟩)⟩;rw[gU,kZ]at bf;obtain⟨f,a5,ag⟩:=bf;split at ag
  {
   rename_i bq;have b6:=oU ag
   have r:=dP.l hwfHAdd f a5;simp only[bL,decide_eq_true_eq]at r;obtain⟨aj,ar⟩:=ai f a5 r.1.1.1.2 r.1.2;simp only[dR,cZ,dL]at bq;have cf:c_H s(ι (L ⟨s.nI+bi.1,by unfold bC;omega⟩),ι z)=b8:=(m _ z a6).s.t dc;rcases bq with h1|h2
   {
    have bl:vH ⟨f.1,r.1.1.1.2⟩=ι (L ⟨s.nI+bi.1,by unfold bC;omega⟩):=by rw[<-au bi];exact aU vH (aT h1)
    exact bE _ (vH ⟨f.2.1,r.1.2⟩) (ι z) (bl▸dB aj) (iC _ z a6) (λ b4=>dI _ z a6 (bl▸b4▸aj)) (by rw[cf,<-bl,ar,b6])};{
    have bj:vH ⟨f.2.1,r.1.2⟩=ι (L ⟨s.nI+bi.1,by unfold bC;omega⟩):=by rw[<-au bi];exact aU vH (aT h2)
    exact bE _ (vH ⟨f.1,r.1.1.1.2⟩) (ι z) (bj▸dB aj.s) (iC _ z a6) (λ b4=>dI _ z a6 (bj▸b4▸aj.s)) (by rw[cf,<-bj,aJ,ar,b6])}}
  {simp at ag}
 have j:∀{u w:V}{f:Nat × Nat × B}(a5:f∈s.bK)(h1:f.1<s.bC)(h2:f.2.1<s.bC),
    (u=L ⟨f.1,h1⟩/\w=L ⟨f.2.1,h2⟩)\/(u=L ⟨f.2.1,h2⟩/\w=L ⟨f.1,h1⟩)->a7 s(u,w)=f.2.2:=λ a5 h1 h2 hc=>by
  rcases hc with⟨rfl,rfl⟩|⟨rfl,rfl⟩;exact p5 s L o ι c_H aq a5 h1 h2;rw[aJ];exact p5 s L o ι c_H aq a5 h1 h2
 have az:aD aX a7:=λ u v w aP bc bt=>by
  obtain⟨e1,cz,de,d8,cx⟩:=(d u v).l aP;obtain⟨e2,d9,di,dj,cc⟩:=(d u w).l bc;obtain⟨x,bb,ci,cw,cm⟩:∃(x:Nat)(hx:x<s.bC),u=L ⟨x,hx⟩/\dR e1 x=true/\dR e2 x=true:=by rcases cx with⟨rfl,_⟩|⟨rfl,_⟩;{exact⟨e1.1,de,rfl,by simp[dR],by rcases cc with⟨h,_⟩|⟨h,_⟩<;>simp[dR,gZ (o h)]⟩};{exact⟨e1.2.1,d8,rfl,by simp[dR],by rcases cc with⟨h,_⟩|⟨h,_⟩<;>simp[dR,gZ (o h)]⟩}
  obtain⟨i1,dl,rfl⟩:=oT cz;obtain⟨i2,dk,rfl⟩:=oT d9;have ck:i1≠i2:=λ b4=>by
    subst b4;have cn:=(bL _ _ |>.l (bL _ _ |>.l (dP.l ah _ cz)).1).2;simp only[bne_iff_ne]at cn;rcases cx with⟨co,rfl⟩|⟨co,rfl⟩<;>rcases cc with⟨cl,rfl⟩|⟨cl,rfl⟩
    {exact bt rfl};{exact cn (gZ (o (co.s.t cl)))};{exact cn (gZ (o (cl.s.t co)))};{exact bt rfl}
  rw[j cz de d8 cx,j d9 di dj cc];have av:∀(l:bH (Nat × Nat × B)),(gU l x).Nodup->∀a b(ha:a<l.length)(hb:b<l.length),a≠b->dR l[a] x=true->dR l[b] x=true->l[a].2.2≠l[b].2.2:=λ l=>by
    induction l with
    | nil=>intro _ a _ ha;simp at ha
    | cons hd tl ih=>
     have d7:∀(a4:(gU (hd :: tl) x).Nodup)(k:Nat)(hk:k<tl.length),dR hd x=true->dR tl[k] x=true->hd.2.2≠tl[k].2.2:=λ a4 k hk h0 h1 b4=>by unfold gU at a4;rw[qQ,dQ h0,eZ]at a4;exact a4.1 (kZ.r ⟨tl[k],List.getElem_mem hk,by simp[h1,b4]⟩)
     intro a4 a b ha hb c7 cu d1;cases a with
     | zero=>cases b with | zero=>exact P rfl c7 | succ b'=>exact d7 a4 b' (oV hb) cu d1
     | succ a'=>cases b with
       | zero=>exact(d7 a4 a' (oV ha) d1 cu).s
       | succ b'=>
        have cb:(gU tl x).Nodup:=(by unfold gU at a4 ⊢;rw[qQ]at a4;by_cases h:dR hd x=true;rw[dQ h,eZ]at a4;exact a4.2;rwa[dC h]at a4);exact ih cb a' b' (oV ha) (oV hb) (λ h=>c7 (aU Nat.succ h)) cu d1
  exact av s.bK ((o5 _).l (dP.l hlocProp x (iT.r bb))) i1 i2 dl dk ck cw cm
 have ab:∀u v w,Q.A u v->aX.A u w->a7 s(u,v)≠a7 s(u,w):=λ u v w ax bh b4=>by
  obtain⟨f,a5,h1,h2,a9⟩:=(d u w).l bh;obtain⟨x,bb,ci,bf⟩:∃(x:Nat)(hx:x<s.bC),u=L ⟨x,hx⟩/\dR f x=true:=by rcases a9 with⟨rfl,_⟩|⟨rfl,_⟩;exact⟨f.1,h1,rfl,by simp[dR]⟩;exact⟨f.2.1,h2,rfl,by simp[dR]⟩
  have cp:s.nI<=x:=by by_contra bo;push Not at bo;exact(jF u v ax).1 ⟨x,bo⟩ ci
  let bi:Fin s.nB:=⟨x - s.nI,by unfold bC at bb;omega⟩;have c8:s.nI+bi.1=x:=qR cp
  have bw:u=L ⟨s.nI+bi.1,by unfold bC;omega⟩:=ci.t (aU L (aT c8.s));have bx:=a8 bi f.2.2 (aF.r ⟨v,bw▸ax,by rw[<-bw,b4,j a5 h1 h2 a9]⟩);have db:=dP.l (dP.l hbndProp bi.1 (iT.r bi.isLt)) f.2.2 (by rw[gU,kZ];exact⟨f,a5,by simp[c8,bf]⟩);rw[bx]at db;exact Bool.noConfusion db
 have d4:aD G a7:=λ u v w aP bc bt=>by
  rcases(fJ u v).l aP with ax|cg<;>rcases(fJ u w).l bc with bg|bh
  {rw[m u v ax,m u w bg];exact bE _ _ _ (iC u v ax) (iC u w bg) (λ h=>bt (b7 v w (jF u v ax).2 (jF u w bg).2 h))};{exact ab u v w ax bh};{exact(ab u w v bg cg).s};{exact az u v w cg bh bt}
 have g:∀a b:B,∀x y(hx:x<s.bC)(hy:y<s.bC),(X aX a7 a b).A (L ⟨x,hx⟩) (L ⟨y,hy⟩)↔fP s.bK a b x y=true:=λ a b x y hx hy=>by
  simp only[X,fP,gY,bL];constructor;{rintro⟨bs,am⟩;obtain⟨f,a5,h1,h2,a9⟩:=(d _ _).l bs;exact⟨f,a5,by rw[j a5 h1 h2 a9]at am;simp only[lw,cZ,dL];exact am,by rcases a9 with⟨ha,hb⟩|⟨ha,hb⟩<;>simp[iA,gZ (o ha),gZ (o hb)]⟩};{
   rintro⟨f,a5,am,be⟩;have r:=dP.l ah f a5;simp only[bL,decide_eq_true_eq]at r;simp only[iA,cZ,bL,dL]at be;simp only[lw,cZ,dL]at am;have dd:(L ⟨x,hx⟩=L ⟨f.1,r.1.1.1⟩/\L ⟨y,hy⟩=L ⟨f.2.1,r.1.1.2⟩)\/(L ⟨x,hx⟩=L ⟨f.2.1,r.1.1.2⟩/\L ⟨y,hy⟩=L ⟨f.1,r.1.1.1⟩):=(by rcases be with⟨rfl,rfl⟩|⟨rfl,rfl⟩;exact O ⟨rfl,rfl⟩;exact I ⟨rfl,rfl⟩);exact⟨(d _ _).r ⟨f,a5,r.1.1.1,r.1.1.2,dd⟩,(j a5 r.1.1.1 r.1.1.2 dd).s▸am⟩}
 have cv:∀a b:B,a<b->nc Q aX bB ι a7 c_H a b:=λ a b c7=>by
  obtain⟨pi,dg⟩:=lW c7;have dh:s.lF a b=true:=by have:=dP.l hallPairs pi (kY pi);rwa[dg]at this
  have an:∀x y,fP s.bK a b x y=true->∃(hx:x<s.bC)(hy:y<s.bC),True/\True:=λ x y bs=>by obtain⟨f,a5,cr⟩:=gY.l bs;have r:=dP.l ah f a5;simp only[bL,decide_eq_true_eq]at r;have hm:=(bL _ _ |>.l cr).2;simp only[iA,cZ,bL,dL]at hm;rcases hm with⟨r1,r2⟩|⟨r1,r2⟩<;>exact⟨aE,aE,trivial,trivial⟩
  have ao:∀u w,(X aX a7 a b).A u w->∃k1 k2,True/\True/\u=L k1/\w=L k2/\fP s.bK a b k1.1 k2.1=true:=λ u w bc=>by obtain⟨f,_,h1,h2,a9⟩:=(d u w).l bc.1;rcases a9 with⟨rfl,rfl⟩|⟨rfl,rfl⟩;{exact⟨⟨f.1,h1⟩,⟨f.2.1,h2⟩,trivial,trivial,rfl,rfl,(g a b _ _ h1 h2).l bc⟩};{exact⟨⟨f.2.1,h2⟩,⟨f.1,h1⟩,trivial,trivial,rfl,rfl,(g a b _ _ h2 h1).l bc⟩}
  refine s.pg dh (isAct:=λ _=>True) (L:=L) (vH:=vH) (λ _ _ _ _ h=>o h)
    an (λ k1 k2 _ _=>(g a b k1.1 k2.1 k1.2 k2.2).s) ao
    (λ z b0 a6=>by
     obtain⟨ak,ay⟩:=dF.l (by rw[aR,b0];omega:0<((X aX a7 a b).neighborFinset z).card);have af:=((X aX a7 a b).aK z ak).l ay;obtain⟨f,a5,h1,h2,a9⟩:=(d z ak).l af.1;obtain⟨zi,ac,rfl,bp⟩:∃(zi:Nat)(ac:zi<s.bC),z=L ⟨zi,ac⟩/\dR f zi=true:=by rcases a9 with⟨rfl,_⟩|⟨rfl,_⟩;exact⟨f.1,h1,rfl,by simp[dR]⟩;exact⟨f.2.1,h2,rfl,by simp[dR]⟩
     obtain⟨al,bm⟩:=dF.l (by rw[aR,a6];omega:0<((X Q a7 a b).neighborFinset _).card);have ae:=((X Q a7 a b).aK _ _).l bm;have b3:s.nI<=zi:=(by by_contra bo;push Not at bo;exact(jF _ al ae.1).1 ⟨zi,bo⟩ rfl);have ad:a7 s(L ⟨zi,ac⟩,ak)=f.2.2:=j a5 h1 h2 a9;have bk:(gU s.bK zi).filter (λ c=>c==a||c==b)=[f.2.2]:=by
       set fl:=(gU s.bK zi).filter (λ c=>c==a||c==b);have d3:fl.Nodup:=((o5 _).l (dP.l hlocProp zi (iT.r ac))).filter _;have bn:f.2.2∈fl:=fA.r ⟨by rw[gU,kZ];exact⟨f,a5,by simp[bp]⟩,by simp only[cZ,dL];exact ad▸af.2⟩
       have bz:∀b8∈fl,b8=f.2.2:=λ b8 am=>by
        rw[fA,gU,kZ]at am;obtain⟨⟨ba,b5,ag⟩,hcab⟩:=am;split at ag
        {
         rename_i b9;have cq:=oU ag;have aa:=dP.l ah ba b5;simp only[bL,decide_eq_true_eq]at aa
         simp only[dR,cZ,dL]at b9;obtain⟨w',d2,cj⟩:∃w',(X aX a7 a b).A (L ⟨zi,ac⟩) w'/\a7 s(L ⟨zi,ac⟩,w')=ba.2.2:=by rcases b9 with h|h;{have bl:L ⟨zi,ac⟩=L ⟨ba.1,aa.1.1.1⟩:=aU L (aT h.s);have br:=j b5 aa.1.1.1 aa.1.1.2 (O ⟨bl,rfl⟩);exact⟨L ⟨ba.2.1,aa.1.1.2⟩,⟨(d _ _).r ⟨ba,b5,aa.1.1.1,aa.1.1.2,O ⟨bl,rfl⟩⟩,by rw[br,cq];simpa[cZ,dL] using hcab⟩,br⟩};{have bj:L ⟨zi,ac⟩=L ⟨ba.2.1,aa.1.1.2⟩:=aU L (aT h.s);have br:=j b5 aa.1.1.1 aa.1.1.2 (I ⟨bj,rfl⟩);exact⟨L ⟨ba.1,aa.1.1.1⟩,⟨(d _ _).r ⟨ba,b5,aa.1.1.1,aa.1.1.2,I ⟨bj,rfl⟩⟩,by rw[br,cq];simpa[cZ,dL] using hcab⟩,br⟩}
         have cd:w'=ak:=aO.l ((cU (show({ak}:aA V)⊆(X aX a7 a b).neighborFinset (L ⟨zi,ac⟩) from λ t ht=>(aO.l ht)▸ay) (by rw[aR,b0,nC])).s▸((X aX a7 a b).aK _ w').r d2);rw[<-cq,<-cj,cd,ad]}
        {simp at ag}
       cases hfl:fl with
       | nil=>exact nomatch (hfl▸bn)
       | cons c1 tl=>cases cb:tl with | nil=>rw[bz c1 (by rw[hfl];simp)] | cons c2 _=>rw[hfl,cb]at d3;exact P (by simp[bz c1 (by rw[hfl];simp),bz c2 (by rw[hfl,cb];simp)]) (eZ.l d3).1
     have av:a7 s(L ⟨zi,ac⟩,al)≠f.2.2:=(by rw[<-ad];exact ab _ al ak ae.1 af.1);have c9:s.ly a b zi=a7 s(L ⟨zi,ac⟩,al):=by
       unfold ly;rw[bk];rcases ad▸af.2 with h|h<;>rcases ae.2 with he|he<;>
        first | exact P (he.t h.s) av | simp[h,he] | simp[h,he,(ne_of_lt c7).s]
     let bi:Fin s.nB:=⟨zi - s.nI,by unfold bC at ac;omega⟩;have c8:s.nI+bi.1=zi:=qR b3
     have bx:s.lE zi (s.ly a b zi)=true:=(by rw[c9];have d6:L ⟨s.nI+bi.1,by unfold bC;omega⟩=L ⟨zi,ac⟩:=aU L (aT c8);have h1:=a8 bi (a7 s(L ⟨zi,ac⟩,al)) (by rw[aF,d6];exact⟨al,ae.1,rfl⟩);rwa[c8]at h1);have c6:k3 s.bK a b s.bC zi=1:=(nW (λ _ _ _ _ h=>o h) an (λ k1 k2 _ _=>(g a b k1.1 k2.1 k1.2 k2.2).s) ao ⟨zi,ac⟩ trivial).s.t b0
     exact⟨⟨zi,ac⟩,trivial,b3,rfl,by simp only[kO,bL,decide_eq_true_eq,dL];exact⟨⟨⟨b3,ac⟩,c6⟩,bx⟩⟩)
    (λ k hk=>by
     let bu:Fin s.nB:=⟨k.1 - s.nI,by have:=k.2;unfold bC at this;omega⟩;have ch:s.nI+bu.1=k.1:=qR hk
     rw[show vH ⟨k.1,by unfold fX;have:=k.isLt;unfold bC at this;omega⟩=vH ⟨s.nI+bu.1,by unfold fX;omega⟩ from aU vH (aT ch.s),au bu];exact aU (λ x=>ι (L x)) (aT ch))
    (λ f a5 ct=>by have r:=dP.l hwfHAdd f a5;simp only[bL,decide_eq_true_eq]at r;obtain⟨aj,ar⟩:=ai f a5 r.1.1.1.2 r.1.2;exact⟨r.1.1.1.2,r.1.2,aj,ar▸ct⟩)
    (λ q hq da h1 h2 ca=>cy q hq h1 h2 ((show X Q a7 a b=X Q bd q.1 q.2.1 from by
     ext p1 p2;simp only[X];constructor<;>rintro⟨h,hc⟩<;>refine⟨h,?_⟩
     {simp only[bd,Sym2.lift_mk];rw[<-m p1 p2 h];rcases da with⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>tauto}
     · simp only[bd,Sym2.lift_mk]at hc;rw[m p1 p2 h];rcases da with⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>tauto)▸ca))
 exact⟨d4,qt fJ gJ jF b7 iC dB dI d4 bE ce m cv⟩
end bJ
end GadgetEngine
end H1Proof
namespace H1Proof
section TriangleBase
variable {V:Type} [cL V] [bW V]
lemma k8{c:bN B}{a b x y:B}(g:c a=x)(f:a≠b)(d:x≠y):(aM (c b) y*c) a=x:=by change aM (c b) y (c a)=x;rw[g,Equiv.swap_apply_of_ne_of_ne (Ne.s λ h=>f (c.i (g.t h.s))) d]
lemma ov{a b x y:B}(f:a≠b)(d:x≠y):∃c:bN B,c a=x/\c b=y:=
 let c:=aM a x
 ⟨aM (c b) y*c,k8 (nO a x) f d,nO _ y⟩
lemma sm{a b c x y z:B}(j:a≠b)(g:a≠c)(i:b≠c)(f:x≠y)(l:x≠z)(k:y≠z):∃d:bN B,d a=x/\d b=y/\d c=z:=by obtain⟨d,m,o⟩:=ov j f;exact⟨aM (d c) z*d,k8 m g l,k8 o i k,nO _ z⟩
lemma j6{a b c d x y z w:B}(m:a≠b)(k:a≠c)(p:a≠d)(l:b≠c)(o:b≠d)(i:c≠d)(g:x≠y)(t:x≠z)(j:x≠w)(q:y≠z)(s:y≠w)(r:z≠w):∃f:bN B,f a=x/\f b=y/\f c=z/\f d=w:=by obtain⟨f,u,hb,hc⟩:=sm m k l g t q;exact⟨aM (f d) w*f,k8 u p j,k8 hb o s,k8 hc i r,nO _ w⟩
lemma qj{a b c d e x y z w u:B}(k:a≠b)(a4:a≠c)(a9:a≠d)(j:a≠e)(a7:b≠c)(s:b≠d)(i:b≠e)(m:c≠d)(t:c≠e)(a5:d≠e)(g:x≠y)(l:x≠z)(a6:x≠w)(a8:x≠u)(o:y≠z)(ab:y≠w)(aa:y≠u)(q:z≠w)(p:z≠u)(r:w≠u):∃f:bN B,f a=x/\f b=y/\f c=z/\f d=w/\f e=u:=by obtain⟨f,ha,hb,hc,hd⟩:=j6 k a4 a9 a7 s m g l a6 o ab q;exact⟨aM (f e) u*f,k8 ha j a8,k8 hb i aa,k8 hc t p,k8 hd a5 r,nO _ u⟩
lemma ry(c a:aA B)(l:c.card+a.card<=6):∃q:bN B,Disjoint c (a.image q):=by
 obtain⟨T,m,d⟩:=Finset.exists_subset_card_eq (by rw[Finset.card_compl,jS];omega:a.card<=cᶜ.card);let e1:{x:B // x∈a} ≃ {x:B // x∈T}:=Fintype.equivOfCardEq (by simp[d]);let e2:{x:B // x∈aᶜ} ≃ {x:B // x∈Tᶜ}:=Fintype.equivOfCardEq (by simp[d]);let f:B->B:=λ x=>if j:x∈a then(e1 ⟨x,j⟩).1 else(e2 ⟨x,mR.r j⟩).1
 have i:gT f:=λ x y g=>by
  by_cases j:x∈a<;>by_cases k:y∈a<;>simp only[f,j,k,↓reduceDIte]at g
  {exact aU Subtype.val (e1.i (kG g))};{exact P (g▸(e1 ⟨x,j⟩).2) (mR.l (e2 ⟨y,mR.r k⟩).2)};{exact P (g.s▸(e1 ⟨y,k⟩).2) (mR.l (e2 ⟨x,mR.r j⟩).2)};{exact aU Subtype.val (e2.i (kG g))}
 refine⟨Equiv.ofBijective f (Finite.injective_iff_bijective.l i),kF.r λ x p o=>?_⟩;obtain⟨b,r,rfl⟩:=dE.l o;exact mR.l (m (by change f b∈T;simp[f,r])) p
lemma so{G:Z V}[aB G.A]{c:Y V->B}(q:aD G c){a b:B}{x:V}(g:a∉F G c x\/b∉F G c x):(X G c a b).degree x<=1:=by
 rw[<-aR];by_contra j;push Not at j;obtain⟨y,o,z,p,m⟩:=oJ.l j;have d:=((X G c a b).aK x y).l o;have f:=((X G c a b).aK x z).l p;have l:=q x y z d.1 f.1 m;rcases d.2 with i|i<;>rcases f.2 with k|k
 {exact l (i.t k.s)};{exact g.e (λ h=>h (aF.r ⟨y,d.1,i⟩)) (λ h=>h (aF.r ⟨z,f.1,k⟩))};{exact g.e (λ h=>h (aF.r ⟨z,f.1,k⟩)) (λ h=>h (aF.r ⟨y,d.1,i⟩))};{exact l (i.t k.s)}
lemma pZ{G:Z V}[aB G.A]{c:Y V->B}(o:aD G c){a b:B}{x y z:V}(g:x≠y)(j:x≠z)(l:y≠z)(r:a∉F G c x\/b∉F G c x)(q:a∉F G c y\/b∉F G c y)(s:a∉F G c z\/b∉F G c z)(m:(X G c a b).aC x y):¬ (X G c a b).aC x z:=λ i=>by
 set d:=X G c a b
 have f:∀{u v:V},d.aC u v->u≠v->(a∉F G c u\/b∉F G c u)->d.degree u=1:=λ{u v} ⟨p⟩ hne hu=>by
  have w:1<=d.degree u:=by
   cases p with
   | nil=>exact P rfl hne
   | @cons _ t _ k _=>rw[<-aR];exact dF.r ⟨t,(d.aK u t).r k⟩
  have:d.degree u<=1:=so o hu;omega
 exact sg (fE o a b) (f m g r) (f m.s g.s q) (f i.s j.s s) g j l m i
lemma iD{G:Z V}[aB G.A]{u a b c:V}(eA:G.degree u=4)(r:G.A u a)(s:G.A u b)(t:G.A u c)(l:a≠b)(k:a≠c)(m:b≠c):∃d:V,d≠a/\d≠b/\d≠c/\G.A u d/\G.neighborFinset u={a,b,c,d}:=by
 have i:({a,b,c}:aA V)⊆G.neighborFinset u:=λ x j=>by simp only[aV,aO]at j;rcases j with rfl|rfl|rfl<;>exact(G.aK u _).r bM
 have o:({a,b,c}:aA V).card=3:=by rw[gX (by simp[l,k]),eD m]
 obtain⟨d,p⟩:=jQ.l (by rw[ma,lk.r i,aR,eA,o]:(G.neighborFinset u \ {a,b,c}).card=1);obtain⟨g,f⟩:=bZ.l (by rw[p];simp:d∈G.neighborFinset u \ {a,b,c});simp only[aV,aO,hZ]at f;refine⟨d,f.1,f.2.1,f.2.2,(G.aK u d).l g,?_⟩;ext x;simp only[aV,aO];exact⟨λ j=>by by_cases q:x∈({a,b,c}:aA V);simp only[aV,aO]at q;tauto;exact I (I (I (aO.l (p▸bZ.r ⟨j,q⟩)))),
  λ h=>by rcases h with rfl | rfl | rfl | rfl<;>first | exact g | exact(G.aK u _).r bM⟩
lemma ms{G:Z V}[aB G.A]{u a b:V}(eA:G.degree u=4)(r:G.A u a)(s:G.A u b)(p:a≠b):∃c d:V,c≠a/\c≠b/\d≠a/\d≠b/\c≠d/\G.A u c/\G.A u d/\G.neighborFinset u={a,b,c,d}:=by
 have l:({a,b}:aA V)⊆G.neighborFinset u:=λ x m=>by simp only[aV,aO]at m;rcases m with rfl|rfl<;>exact(G.aK u _).r bM
 obtain⟨c,d,o,k⟩:=jC.l (by rw[ma,lk.r l,aR,eA,eD p]:(G.neighborFinset u \ {a,b}).card=2);obtain⟨i,f⟩:=bZ.l (by rw[k];simp:c∈G.neighborFinset u \ {a,b});obtain⟨j,g⟩:=bZ.l (by rw[k];simp:d∈G.neighborFinset u \ {a,b});simp only[aV,aO,hZ]at f g;refine⟨c,d,f.1,f.2,g.1,g.2,o,(G.aK u c).l i,(G.aK u d).l j,?_⟩;ext x;simp only[aV,aO];exact⟨λ m=>by by_cases q:x∈({a,b}:aA V);simp only[aV,aO]at q;tauto;have h:=k▸bZ.r ⟨m,q⟩;simp only[aV,aO]at h;tauto,
  λ h=>by rcases h with rfl | rfl | rfl | rfl<;>first | exact i | exact j | exact(G.aK u _).r bM⟩
lemma qe(s:bJ)(b:s.check=true)(r:s.nB=0)(o:s.nN=0){G:Z V}[aB G.A](L:Fin s.bC->V)(a:gT L)(d:qM L)(l:∀i j:Fin s.bC,G.A (L i) (L j)↔∃k∈s.bK,(i.1=k.1/\j.1=k.2.1)\/(i.1=k.2.1/\j.1=k.1)):∃c:Y V->B,aD G c/\bA G c:=by
 have h:=bJ.pz s b (G:=G) (Q:=⊥) (aX:=G) (H:=(⊥:Z Unit)) (bB:=⊥) (L:=L) a (ι:=λ _=>()) (vH:=λ _=>()) (c_H:=λ _=>0) (λ q=>by exfalso;have:=q.isLt;omega) (λ _ _=>by simp) (λ _ _ h=>h.1) (λ _ _ h=>jc h) (λ u _ hu _ _=>by exfalso;obtain⟨i,rfl⟩:=d u;exact hu ⟨i.1,by have:=i.2;unfold bJ.bC at this;omega⟩ (aU L (aT rfl)))
  (λ u v=>by
   obtain⟨i,rfl⟩:=d u;obtain⟨j,rfl⟩:=d v;rw[l i j];exact⟨λ⟨k,hed,h⟩=>⟨k,hed,by rcases h with⟨f,g⟩|⟨f,g⟩<;>omega,by rcases h with⟨f,g⟩|⟨f,g⟩<;>omega,by rcases h with⟨f,g⟩|⟨f,g⟩;exact O ⟨aU L (aT f),aU L (aT g)⟩;exact I ⟨aU L (aT f),aU L (aT g)⟩⟩,
    λ⟨k,hed,_,_,h⟩=>⟨k,hed,by rcases h with⟨f,g⟩|⟨f,g⟩;exact O ⟨gZ (a f),gZ (a g)⟩;exact I ⟨gZ (a f),gZ (a g)⟩⟩⟩)
  (λ _ _ h=>jc h) (λ _ _ h=>jc h) (λ _ _ h=>jc h)
  (λ _ _ _ h=>jc h) (λ _ p hp=>by cases p with | nil=>exact P rfl hp.ne_nil | cons h _=>exact jc h)
  (λ k hed _ _=>by unfold bJ.check at b;simp only[bL]at b;have m:=dP.l b.1.1.1.2 k hed;simp only[bL,decide_eq_true_eq]at m;unfold bJ.fX at m;omega)
  (λ _ _ hp=>by omega) (λ _ _ f _=>by omega)
 exact⟨_,h.1,h.2⟩
lemma rF{G:Z V}[aB G.A](J:∀w,G.degree w=4)(a:Fintype.card V=5):∃c:Y V->B,aD G c/\bA G c:=by
 let e:dH ≃ V:=(Fintype.equivFinOfCardEq a).s;let k:bJ:=⟨5,0,0,[(0,1,0),(2,3,0),(0,2,1),(3,4,1),(0,3,2),(1,4,2),(0,4,3),(1,2,3),(1,3,4),(2,4,5)],[],[],[]⟩;refine qe k D rfl rfl e e.i e.surjective λ i j=>?_;have b:G.A (e i) (e j)↔i≠j:=
  ⟨λ h=>e.i.ne_iff.l (G._a h),λ f=>by
   have g:=cU (λ w l=>bG.r ⟨(G._a ((G.aK (e i) w).l l)).s,dK _⟩) (by rw[aR,J _,jU (dK _),iK,a])
   exact(G.aK _ _).l (g▸bG.r ⟨(e.i.ne f).s,dK _⟩)⟩
 rw[b];exact(by decide:∀i j:dH,i≠j↔∃d∈k.bK,(i.1=d.1/\j.1=d.2.1)\/(i.1=d.2.1/\j.1=d.1)) i j
lemma rQ{G:Z V}[aB G.A](J:∀w,G.degree w=4)(d:Fintype.card V=6):∃c:Y V->B,aD G c/\bA G c:=by
 have s:∀u:V,∃! w:V,w≠u/\¬ G.A u w:=λ u=>by
  let S:=(Finset.univ.erase u) \ G.neighborFinset u;have x:G.neighborFinset u⊆Finset.univ.erase u:=λ w z=>bG.r ⟨(G._a ((G.aK u w).l z)).s,dK _⟩;obtain⟨w,z⟩:=jQ.l (by rw[ma,lk.r x,jU (dK u),iK,d,aR,J u]:S.card=1);obtain⟨h1,h2⟩:=bZ.l (by rw[z];simp:w∈S);exact⟨w,⟨(bG.l h1).1,λ h=>h2 ((G.aK u w).r h)⟩,
    λ y ⟨hyu,hny⟩=>aO.l (z▸bZ.r ⟨bG.r ⟨hyu,dK _⟩,λ h=>hny ((G.aK u y).l h)⟩)⟩
 choose opp hopp_spec hopp_uniq using s
 have b:∀u,opp u≠u:=λ u=>(hopp_spec u).1;have a:∀u,opp (opp u)=u:=λ u=>(hopp_uniq (opp u) u ⟨(b u).s,λ h=>(hopp_spec u).2 h.s⟩).s;have p:∀u v:V,G.A u v↔v≠u/\v≠opp u:=λ u v=>
  ⟨λ aP=>⟨(G._a aP).s,λ h=>(hopp_spec u).2 (h▸aP)⟩,λ⟨hvu,hvopp⟩=>by by_contra h;exact hvopp (hopp_uniq u v ⟨hvu,h⟩)⟩
 obtain⟨a0,_⟩:=dF.l (by rw[iK,d];omega:0<(Finset.univ:aA V).card);obtain⟨a2,k⟩:=dF.l (by rw[ma,lk.r (jn _),iK,d,eD (b a0).s];omega:0<(Finset.univ \ ({a0,opp a0}:aA V)).card);simp only[bZ,dK,true_and,aV,aO,hZ]at k;have m:opp a2≠a0/\opp a2≠opp a0:=⟨λ h=>k.2 (by rw[<-a a2,h]),λ h=>k.1 (by rw[<-a a2,h,a])⟩;have a5:({a0,opp a0,a2,opp a2}:aA V).card=4:=by rw[gX (by simp[(b a0).s,Ne.s k.1,Ne.s m.1]),gX (by simp[Ne.s k.2,Ne.s m.2]),eD (b a2).s]
 obtain⟨r,f⟩:=dF.l (by rw[ma,lk.r (jn _),iK,d,a5];omega:0<(Finset.univ \ ({a0,opp a0,a2,opp a2}:aA V)).card);simp only[bZ,dK,true_and,aV,aO,hZ]at f;have o:opp r≠a0/\opp r≠opp a0/\opp r≠a2/\opp r≠opp a2:=
  ⟨λ h=>f.2.1 (by rw[<-a r,h]),λ h=>f.1 (by rw[<-a r,h,a]),
   λ h=>f.2.2.2 (by rw[<-a r,h]),λ h=>f.2.2.1 (by rw[<-a r,h,a])⟩
 let L:B->V | 0=>a0 | 1=>opp a0 | 2=>a2 | 3=>opp a2 | 4=>r | 5=>opp r;have g:gT L:=λ i j t=>by have:=b a0;have:=b a2;have:=b r;have:=k.1;have:=k.2;have:=m.1;have:=m.2;have:=f.1;have:=f.2.1;have:=f.2.2.1;have:=f.2.2.2;have:=o.1;have:=o.2.1;have:=o.2.2.1;have:=o.2.2.2;fin_cases i<;>fin_cases j<;>simp only[L]at t<;>first | rfl | exact P t bM | exact P t.s bM
 have q:qM L:=((Fintype.bijective_iff_injective_and_card L).r ⟨g,by rw[jS,d]⟩).2;have l:∀i:B,opp (L i)=L ⟨if i.1 % 2=0 then i.1+1 else i.1 - 1,by have:=i.isLt;split<;>omega⟩:=λ i=>by fin_cases i<;>simp[L,a]
 let sp:bJ:=⟨6,0,0,[(0,2,0),(0,3,1),(0,4,2),(0,5,3),(1,2,1),(1,3,2),(1,4,0),(1,5,4),(2,4,3),(2,5,5),(3,4,5),(3,5,0)],[],[],[]⟩;refine qe sp D rfl rfl L g q λ i j=>?_;change B at i j;rw[p,l i,show(L j≠L i/\L j≠L ⟨if i.1 % 2=0 then i.1+1 else i.1 - 1,by have:=i.isLt;split<;>omega⟩)↔(j≠i/\j.1≠(if i.1 % 2=0 then i.1+1 else i.1 - 1)) by simp[g.eq_iff,Fin.ext_iff]]
 exact(by decide:∀i j:B,(j≠i/\j.1≠(if i.1 % 2=0 then i.1+1 else i.1 - 1))↔∃ed∈sp.bK,(i.1=ed.1/\j.1=ed.2.1)\/(i.1=ed.2.1/\j.1=ed.1)) i j
lemma sk{G:Z V}[aB G.A](b8:G.Connected)(J:∀w,G.degree w=4)(w:V)(f:aA V)(ba:w∉f)(c8:f.Nonempty)(c9:∃b:V,b≠w/\b∉f)(a7:∀a∈f,∀b:V,b≠w->b∉f->¬ G.A a b):∃c:Y V->B,aD G c/\bA G c:=by
 let S2:aA V:=(Finset.univ.erase w) \ f;have j:∀x,x∈S2↔x≠w/\x∉f:=λ x=>by simp[S2]
 have bu:w∉S2:=λ h=>(j w).l h |>.1 rfl;have bh:S2.Nonempty:=let ⟨b,h1,h2⟩:=c9;⟨b,(j b).r ⟨h1,h2⟩⟩;have am:∀a∈S2,∀b:V,b≠w->b∉S2->¬ G.A a b:=λ a ha b cu hb cq=>
  a7 b (by by_contra h;exact hb ((j b).r ⟨cu,h⟩)) a ((j a).l ha).1 ((j a).l ha).2 cq.s
 let g (S:aA V):Z V:=⟨λ u v=>G.A u v/\(u∈S\/u=w)/\(v∈S\/v=w),⟨λ _ _ h=>⟨h.1.s,h.2.2,h.2.1⟩⟩,⟨λ _ h=>G.loopless.irrefl _ h.1⟩⟩;let i:=g f;let o:=g S2;have:aB i.Adj:=λ u v=>inferInstanceAs (Decidable (G.A u v/\(u∈f\/u=w)/\(v∈f\/v=w)));have:aB o.Adj:=λ u v=>inferInstanceAs (Decidable (G.A u v/\(u∈S2\/u=w)/\(v∈S2\/v=w)));have m:∀x,(x∈S2\/x=w)↔x∉f:=λ x=>⟨λ h=>h.e (λ hx=>((j x).l hx).2) (λ hx=>hx▸ba),λ h=>if hxw:x=w then I hxw else O ((j x).r ⟨hxw,h⟩)⟩
 have hU:∀u v,G.A u v↔i.A u v\/o.A u v:=λ u v=>
  ⟨λ aP=>by
    by_cases hu:u∈f;exact O ⟨aP,O hu,by by_contra h;push Not at h;exact a7 u hu v h.2 h.1 aP⟩
    by_cases hv:v∈f;exact O ⟨aP,by by_contra h;push Not at h;exact a7 v hv u h.2 h.1 aP.symm,O hv⟩
    exact I ⟨aP,(m u).r hu,(m v).r hv⟩,λ h=>h.e (·.1) (·.1)⟩
 have hD:∀u v,¬ (i.A u v/\o.A u v):=λ u v h=>
  h.1.2.1.e ((m u).l h.2.2.1) λ hu=>h.1.2.2.e ((m v).l h.2.2.2) λ hv=>G._a h.1.1 (hu.t hv.s)
 have l:=iZ hU hD;have ac:∀(S:aA V)[aB (g S).A],w∉S->S.Nonempty->(∀a∈S,∀b,b≠w->b∉S->¬ G.A a b)->1<=(g S).degree w:=λ S _ hwS ⟨a₀,ha₀⟩ hs=>by
  obtain⟨p⟩:=b8.preconnected a₀ w;have cn:∀{u v:V}(q:G.Walk u v),v=w->u∈S->∃a∈S,G.A a w:=λ q=>by
    induction q with
    | nil=>exact λ hv h=>P (hv▸h) hwS
    | @cons x y _ ag _ ih=>exact λ hz hx=>if be:y=w then⟨x,hx,be▸ag⟩ else ih hz (by by_contra h;exact hs x hx y be h ag)
  obtain⟨a,cm,cf⟩:=cn p rfl ha₀;rw[<-aR];exact dF.r ⟨a,((g S).aK w a).r ⟨cf.s,I rfl,O cm⟩⟩
 have ab:∀(S:aA V)[aB (g S).A],(∀x,(g S).degree x<=4)->(g S).degree w<=3->(∀a∈S,∀b,b≠w->b∉S->¬ G.A a b)->∃c:Y V->B,aD (g S) c/\bA (g S) c:=λ S _ hle4 hw3 hs=>
  pS (g S) (maxDegree_le_of_forall_degree_le _ 4 hle4) λ u=>by
    by_cases hu:u∈S\/u=w
    {
     refine⟨w,?_,hw3⟩;obtain⟨p⟩:=b8.preconnected u w;have aa:∀{x y:V}(q:G.Walk x y),y=w->(x∈S\/x=w)->(g S).aC x w:=λ q=>by
       induction q with
       | nil=>exact λ hv _=>hv▸.refl _
       | @cons x y _ ag _ ih=>
        intro hz hx;rcases hx with bz|rfl
        {
         by_cases be:y=w;{subst be;exact⟨Walk.cons ⟨ag,O bz,I rfl⟩ Walk.nil⟩};{
          have cc:y∈S:=(by by_contra h;exact hs x bz y be h ag);exact Reachable.t ⟨Walk.cons ⟨ag,O bz,O cc⟩ Walk.nil⟩ (ih hz (O cc))}}
        {exact .refl _}
     exact aa p rfl hu}
    {exact⟨u,.refl _,by have h0:(g S).degree u=0:=(by rw[<-aR,li,lm];exact λ z hz=>hu (((g S).aK u z).l hz).2.1);omega⟩}
 have cy:1<=i.degree w:=ac f ba c8 a7;have cw:1<=o.degree w:=ac S2 bu bh am;obtain⟨aq,au,c6⟩:=ab f (λ x=>show i.degree x<=4 by have:=l x;have:=J x;omega) (show i.degree w<=3 by have:=l w;have:=J w;omega) a7;obtain⟨bs,ax,c7⟩:=ab S2 (λ x=>show o.degree x<=4 by have:=l x;have:=J x;omega) (show o.degree w<=3 by have:=l w;have:=J w;omega) am;obtain⟨σ,b6⟩:=ry (F i aq w) (F o bs w) (by rw[hO au,hO ax];change i.degree w+o.degree w<=6;have:=l w;have:=J w;omega);set ai:=bP σ bs;have af:=cT σ ax;have bi:=(ko af).l (by rw[n9];exact(ko ax).r c7);let c:Y V->B:=λ e=>e.lift ⟨λ u v=>if i.A u v then aq s(u,v) else ai s(u,v),λ _ _=>by dsimp only;simp only[i.adj_comm,aJ]⟩
 have a4:∀u v,i.A u v->c s(u,v)=aq s(u,v):=λ u v h=>by simp[c,h]
 have a6:∀u v,o.A u v->c s(u,v)=ai s(u,v):=λ u v h=>by simp[c,show ¬ i.A u v from λ h1=>hD u v ⟨h1,h⟩]
 have ak:∀u x y,i.A u x->o.A u y->aq s(u,x)≠ai s(u,y):=λ u x y aw av ay=>by have ck:u=w:=aw.2.1.e (λ h=>P h ((m u).l av.2.1)) id;subst ck;exact kF.l b6 (aF.r ⟨x,aw,rfl⟩) (by rw[<-gG];exact aF.r ⟨y,av,ay.s⟩)
 have bt:aD G c:=λ u x y ce co ag=>by
  rcases(hU u x).l ce with aw|bj<;>rcases(hU u y).l co with bg|av
  {rw[a4 u x aw,a4 u y bg];exact au u x y aw bg ag};{rw[a4 u x aw,a6 u y av];exact ak u x y aw av};{rw[a6 u x bj,a4 u y bg];exact(ak u y x bg bj).s};{rw[a6 u x bj,a6 u y av];exact af u x y bj av ag}
 have cg:bA G c:=by
  rw[<-ko bt];unfold bT;rw[nH];intro pi _;set a:=(aW pi).1;set b:=(aW pi).2;set d:=X G c a b;set al:=X i aq a b;set bb:=X o ai a b;have b9:∀{Gx:Z V}[aB Gx.A]{cx:Y V->B},aD Gx cx->bA Gx cx->∀K:(X Gx cx a b)._C,¬ cG (X Gx cx a b) K:=λ cj cl K hK=>by have h0:gC (X _ _ a b)=0:=(nH.l ((ko cj).r cl)) pi (dK pi);have:=oC hK;omega
  by_contra bp;unfold gC at bp;obtain⟨K,bv⟩:=dF.l (qF bp);have hK:cG d K:=by classical exact(cP.l bv).2
  obtain⟨ae,rfl⟩:=K.r;have ar:d.aC ae w->∀k∈f,d.A w k->∀an,d.A w an->an∈f:=λ bw k a8 a5 an bf=>by
    let Bw:Z V:=⟨λ u v=>d.A u v/\u≠w/\v≠w,⟨λ _ _ h=>⟨h.1.s,h.2.2,h.2.1⟩⟩,⟨λ _ h=>d.loopless.irrefl _ h.1⟩⟩;have:aB Bw.Adj:=λ u v=>inferInstanceAs (Decidable (d.A u v/\u≠w/\v≠w));have bl:Bw<=d:=λ _ _ h=>h.1;have bc:∀z,Bw.degree z<=2:=λ z=>by
      have:Bw.degree z<=d.degree z:=(by rw[<-aR,<-aR];exact cR λ t ht=>(d.aK z t).r ((Bw.aK z t).l ht).1);have:d.degree z<=2:=fE bt a b z;omega
    have bm:k≠w:=λ h=>ba (h▸a8);have az:Bw.degree k=1:=by
      have ay:Bw.neighborFinset k=(d.neighborFinset k).erase w:=(by ext t;simp only[dT,bG,Bw];exact⟨λ⟨h,_,ht⟩=>⟨ht,h⟩,λ⟨ht,h⟩=>⟨h,bm,ht⟩⟩);rw[<-aR,ay,jU ((d.aK k w).r a5.s),aR,hK k (dX (bw.t ⟨Walk.cons a5 Walk.nil⟩).s)]
    obtain⟨z,bn,cp,ad⟩:=dA.mf bc az;have bk:z∈f:=by
      obtain⟨q⟩:=ad;have aa:∀{u v:V}(r:Bw.Walk u v),u∈f->v∈f:=λ r=>by induction r with|nil=>exact id|@cons p1 p2 _ ah _ ih=>exact λ b5=>ih (by by_contra cv;exact a7 p1 b5 p2 ah.2.2 cv ah.1.1)
      exact aa q a8
    have ci:d.degree z=2:=hK z (dX ((bw.t ⟨Walk.cons a5 Walk.nil⟩).t (ad.mono bl)).s);have bx:z≠w:=λ h=>ba (h▸bk);have ch:d.A w z:=(by by_contra cb;have:=aU Finset.card (show Bw.neighborFinset z=d.neighborFinset z by ext t;simp only[dT,Bw];exact⟨λ h=>h.1,λ h=>⟨h,bx,λ cr=>cb (cr▸h.s)⟩⟩);rw[aR,aR,cp,ci]at this;omega);have ct:=(cU (show({k,z}:aA V)⊆d.neighborFinset w from λ t ht=>by simp only[aV,aO]at ht;rcases ht with h|h<;>rw[h];exact(d.aK w k).r a5;exact(d.aK w z).r ch)
      (by rw[aR,hK w (dX bw.s),eD bn.s])).s
    have hm:an∈({k,z}:aA V):=ct▸(d.aK w an).r bf;simp only[aV,aO]at hm;rcases hm with rfl|rfl<;>assumption
  by_cases aj:∃u:V,d.aC ae u/\u∈f
  {
   obtain⟨bo,ao,b0⟩:=aj;let S:Set V:={z:V|d.aC ae z/\(z∈f\/z=w)};have a9:∀z∈S,∀z',d.A z z'->z'∈S/\al.A z z':=λ z ⟨ad,hzAw⟩ z' hzz'=>by
     have br:d.aC ae z':=ad.t ⟨Walk.cons hzz' Walk.nil⟩;rcases hzAw with bk|bx
     {
      have bd:z'∈f\/z'=w:=(by by_contra h;push Not at h;exact a7 z bk z' h.2 h.1 hzz'.1);have b7:i.A z z':=⟨hzz'.1,O bk,bd⟩;exact⟨⟨br,bd⟩,⟨b7,by rw[<-a4 z z' b7];exact hzz'.2⟩⟩};{
      subst bx;obtain⟨q⟩:=ao.s.t ad;have aa:∀{x y:V}(r:d.Walk x y),y=z->x∈f->∃k∈f,d.A z k:=λ r=>by induction r with|nil=>exact λ hy hx=>P (hy▸hx) ba|@cons p1 p2 _ ah _ ih=>exact λ hy b5=>if hp2w:p2=z then⟨p1,b5,hp2w▸ah.s⟩ else ih hy (by by_contra h;exact a7 p1 b5 p2 hp2w h ah.1)
      obtain⟨k,a8,a5⟩:=aa q rfl b0;have bq:=ar ad k a8 a5 z' hzz';have b7:i.A z z':=⟨hzz'.1,I rfl,O bq⟩;exact⟨⟨br,O bq⟩,⟨b7,by rw[<-a4 z z' b7];exact hzz'.2⟩⟩}
   have b4:∀z,al.aC bo z->z∈S:=λ z ⟨q⟩=>by
     have aa:∀{x y:V}(r:al.Walk x y),x∈S->y∈S:=λ r=>by induction r with|nil=>exact id|@cons p1 p2 _ ah _ ih=>exact λ b5=>ih (a9 p1 b5 p2 ⟨(hU p1 p2).r (O ah.1),by rw[a4 p1 p2 ah.1];exact ah.2⟩).1
     exact aa q ⟨ao,O b0⟩
   exact b9 au c6 (al.connectedComponentMk bo) λ z hz=>by
     have ca:=b4 z (hW hz.s);have ay:al.neighborFinset z=d.neighborFinset z:=(by ext t;simp only[dT];exact⟨λ h=>⟨(hU z t).r (O h.1),by rw[a4 z t h.1];exact h.2⟩,λ h=>(a9 z ca t h).2⟩);rw[<-aR,ay,aR];exact hK z (dX ca.1.s)};{
   push Not at aj;have b3:bb<=d:=λ _ _ h=>⟨(hU _ _).r (I h.1),by rw[a6 _ _ h.1];exact h.2⟩
   exact b9 af bi (bb.connectedComponentMk ae) λ z hz=>by
     have ad:d.aC ae z:=(hW hz.s).mono b3;have ay:bb.neighborFinset z=d.neighborFinset z:=(by ext t;simp only[dT];exact⟨λ h=>b3 h,λ h=>let cd:o.A z t:=⟨h.1,(m z).r (aj z ad),(m t).r (aj t (ad.t ⟨Walk.cons h Walk.nil⟩))⟩;⟨cd,by rw[<-a6 z t cd];exact h.2⟩⟩);rw[<-aR,ay,aR];exact hK z (dX ad.s)}
 exact⟨c,bt,cg⟩
def gV(n:Nat):Prop:=
 ∀(W:Type)[cL W][bW W](H:Z W)[aB H.A],
  Fintype.card W<n->H.maxDegree<=4->∃c:Y W->B,aD H c/\bA H c
structure aL (G:SimpleGraph V) [DecidableRel G.Adj] (nI nB nN:Nat) where
 aG:Fin nI->V
 aH:Fin nB->V
 eS:gT aG
 hF:gT aH
 hN:∀(i:Fin nI)(j:Fin nB),aG i≠aH j
 kP:0<nB
 lr:nN<nI
 gH:bH (Nat × Nat)
 kJ:∀p∈gH,nI<=p.1/\p.1<nI+nB+nN/\nI<=p.2/\p.2<nI+nB+nN/\p.1≠p.2
namespace aL
variable {G:Z V} [aB G.A]{nI nB nN:Nat} (R:aL G nI nB nN)
abbrev W:={v:V // ∀i:Fin nI,v≠R.aG i} ⊕ Fin nN
def L:Fin (nI+nB)->V:=λ k=>
 if h:k.1<nI then R.aG ⟨k.1,h⟩ else R.aH ⟨k.1 - nI,aE⟩
lemma ps:gT R.L:=λ a b c=>by
 unfold L at c;by_cases d:a.1<nI<;>by_cases f:b.1<nI<;>simp only[d,f,↓reduceDIte]at c
 {exact aT (gZ (R.eS c))}
 {exact P c (R.hN _ _)}
 {exact P c.s (R.hN _ _)}
 {have:=gZ (R.hF c);exact aT aE}
def eE(j:Fin nB):R.W:=Sum.inl ⟨R.aH j,λ i=>(R.hN i j).s⟩
def ι (v:V):R.W:=if h:∀i:Fin nI,v≠R.aG i then Sum.inl ⟨v,h⟩ else R.eE ⟨0,R.kP⟩
def vH:Fin (nI+nB+nN)->R.W:=λ k=>
 if h1:k.1<nI then R.eE ⟨0,R.kP⟩ else if h2:k.1<nI+nB then R.eE ⟨k.1 - nI,aE⟩ else Sum.inr ⟨k.1 - (nI+nB),aE⟩
abbrev v(k:Nat)(hk:k<nI+nB+nN:=by decide):R.W:=R.vH ⟨k,hk⟩
lemma o0{a b:Nat}(j:a<nI+nB+nN)(k:b<nI+nB+nN)(d:nI<=a)(f:nI<=b)(c:R.vH ⟨a,j⟩=R.vH ⟨b,k⟩):a=b:=by
 simp only[vH,mS.r d,mS.r f,↓reduceDIte]at c;by_cases g:a<nI+nB<;>by_cases i:b<nI+nB<;>simp only[g,i,↓reduceDIte,eE]at c
 {have:=gZ (R.hF (lo (fV c)));omega};{cases c};{cases c};{have:=gZ (mb c);omega}
lemma qT(a:Fin nB):R.vH ⟨nI+a.1,aE⟩=R.ι (R.L ⟨nI+a.1,aE⟩):=by
 simp only[vH,show ¬ nI+a.1<nI by omega,show nI+a.1<nI+nB by omega,↓reduceDIte,L,ι]
 rw[cF (λ i=>(R.hN i _).s)];rfl
def Q:Z V:=⟨λ u v=>G.A u v/\(∀i:Fin nI,u≠R.aG i)/\(∀i:Fin nI,v≠R.aG i),⟨λ _ _ h=>⟨h.1.s,h.2.2,h.2.1⟩⟩,⟨λ _ h=>G.loopless.irrefl _ h.1⟩⟩
def aX:Z V:=⟨λ u v=>G.A u v/\((∃i:Fin nI,u=R.aG i)\/(∃i:Fin nI,v=R.aG i)),⟨λ _ _ h=>⟨h.1.s,h.2.s⟩⟩,⟨λ _ h=>G.loopless.irrefl _ h.1⟩⟩
instance:aB R.Q.Adj:=λ u v=>inferInstanceAs (Decidable (G.A u v/\(∀i:Fin nI,u≠R.aG i)/\(∀i:Fin nI,v≠R.aG i)))
instance:aB R.aX.Adj:=λ u v=>inferInstanceAs (Decidable (G.A u v/\((∃i:Fin nI,u=R.aG i)\/(∃i:Fin nI,v=R.aG i))))
def bB:Z R.W where
 Adj x y:=∃p∈R.gH,∃(h1:p.1<nI+nB+nN)(h2:p.2<nI+nB+nN),(x=R.vH ⟨p.1,h1⟩/\y=R.vH ⟨p.2,h2⟩)\/(x=R.vH ⟨p.2,h2⟩/\y=R.vH ⟨p.1,h1⟩)
 symm:=⟨λ _ _ ⟨p,hp,h1,h2,h⟩=>⟨p,hp,h1,h2,h.e (λ⟨hx,hy⟩=>I ⟨hy,hx⟩) (λ⟨hx,hy⟩=>O ⟨hy,hx⟩)⟩⟩
 loopless:=⟨λ _ ⟨p,hp,h1,h2,h⟩=>let hwf:=R.kJ p hp;hwf.2.2.2.2 (R.o0 h1 h2 hwf.1 hwf.2.2.1 (h.e (λ⟨a,b⟩=>a.s.t b) (λ⟨a,b⟩=>b.s.t a)))⟩
def H:Z R.W where
 Adj x y:=(match x,y with | Sum.inl a,Sum.inl b=>R.Q.A a.1 b.1 | _,_=>False)\/R.bB.A x y
 symm:=⟨λ x y h=>h.e (λ h1=>O (by cases x<;>cases y<;>simp_all [R.Q.adj_comm])) (λ h2=>I h2.s)⟩
 loopless:=⟨λ x h=>h.e (λ h1=>by cases x<;>simp_all [R.Q.loopless.irrefl]) (R.bB.loopless.irrefl x)⟩
noncomputable instance:aB R.bB.Adj:=Classical.decRel _
noncomputable instance:aB R.H.Adj:=Classical.decRel _
lemma jr:Fintype.card R.W<Fintype.card V:=by
 have c:(Finset.univ.filter λ v:V=>∀i:Fin nI,v≠R.aG i)=Finset.univ \ (Finset.univ.image R.aG):=by ext v;simp only[cP,dK,true_and,bZ,dE];exact⟨λ h ⟨i,d⟩=>h i d.s,λ h i d=>h ⟨i,d.s⟩⟩
 have b:(Finset.univ.image R.aG).card=nI:=by rw[nL _ R.eS,iK,jS]
 have a:Fintype.card {v:V // ∀i:Fin nI,v≠R.aG i}=Fintype.card V - nI:=by rw[Fintype.card_subtype,c,ma,lk.r (jn _),iK,b]
 have f:nI<=Fintype.card V:=b▸cR (jn _);rw[Fintype.card_sum,jS,a];have:=R.lr;omega
lemma fJ:∀u v,G.A u v↔R.Q.A u v\/R.aX.A u v:=λ u v=>
 ⟨λ h=>if hu:∀i,u≠R.aG i then if hv:∀i,v≠R.aG i then O ⟨h,hu,hv⟩
   else I ⟨h,I (by push Not at hv;exact hv)⟩ else I ⟨h,O (by push Not at hu;exact hu)⟩,
  λ h=>h.e (·.1) (·.1)⟩
lemma gJ:∀u v,¬ (R.Q.A u v/\R.aX.A u v):=λ _ _ ⟨⟨_,hu,hv⟩,⟨_,h⟩⟩=>
 h.e (λ⟨i,hi⟩=>hu i hi) (λ⟨i,hi⟩=>hv i hi)
lemma jF:∀u v,R.Q.A u v->(∀i:Fin nI,u≠R.L ⟨i.1,aE⟩)/\(∀i:Fin nI,v≠R.L ⟨i.1,aE⟩):=λ _ _ ⟨_,hu,hv⟩=>⟨λ i=>by simp[L,i.isLt,hu i],λ i=>by simp[L,i.isLt,hv i]⟩
lemma hι_inj:∀u v,(∀i:Fin nI,u≠R.L ⟨i.1,aE⟩)->(∀i:Fin nI,v≠R.L ⟨i.1,aE⟩)->R.ι u=R.ι v->u=v:=λ u v c b a=>by
 rw[ι,cF (λ i=>by simpa[L,i.isLt] using c i),ι,cF (λ i=>by simpa[L,i.isLt] using b i)]at a
 exact lo (fV a)
lemma iC:∀u v,R.Q.A u v->R.H.A (R.ι u) (R.ι v):=λ u v aP=>by rw[ι,cF aP.2.1,ι,cF aP.2.2];exact O aP
lemma dB:R.bB<=R.H:=λ _ _ h=>I h
lemma je(s:bJ)(r:s.nI=nI)(w:s.nB=nB)(t:s.nN=nN)(i:s.check=true)(dI:∀u v,R.Q.A u v->¬ R.bB.A (R.ι u) (R.ι v)){c_H:Y R.W->B}(bE:aD R.H c_H)(k:bA R.H c_H)(f:∀u v,R.aX.A u v↔∃d∈s.bK,∃(h1:d.1<nI+nB)(h2:d.2.1<nI+nB),(u=R.L ⟨d.1,h1⟩/\v=R.L ⟨d.2.1,h2⟩)\/(u=R.L ⟨d.2.1,h2⟩/\v=R.L ⟨d.1,h1⟩))(b:∀d∈s.jI,∀(h1:d.1<nI+nB+nN)(h2:d.2.1<nI+nB+nN),R.bB.A (R.vH ⟨d.1,h1⟩) (R.vH ⟨d.2.1,h2⟩)/\c_H s(R.vH ⟨d.1,h1⟩,R.vH ⟨d.2.1,h2⟩)=d.2.2)(g:∀p∈s.lx,∀(z:p.1<nB),p.2∉F R.Q (λ e=>e.lift ⟨λ x y=>c_H s(R.ι x,R.ι y),λ _ _=>by dsimp only;rw[aJ]⟩) (R.aH ⟨p.1,z⟩))(m:∀q∈s.cV,∀(h1:q.2.2.1<nB)(h2:q.2.2.2<nB),¬ (X R.Q (λ e=>e.lift ⟨λ x y=>c_H s(R.ι x,R.ι y),λ _ _=>by dsimp only;rw[aJ]⟩) q.1 q.2.1).aC (R.aH ⟨q.2.2.1,h1⟩) (R.aH ⟨q.2.2.2,h2⟩)):∃c:Y V->B,aD G c/\bA G c:=by
 subst r;subst w;subst t;have a:∀(j:Nat)(hj:j<s.nB)(l:s.nI+j<s.bC),R.L ⟨s.nI+j,l⟩=R.aH ⟨j,hj⟩:=λ j _ _=>by simp[L]
 have h:=bJ.pz s i (G:=G) (Q:=R.Q) (aX:=R.aX) (H:=R.H) (bB:=R.bB) (L:=R.L) R.ps (ι:=R.ι) (vH:=R.vH) R.qT R.fJ R.gJ R.jF R.hι_inj f R.iC R.dB dI bE k b (λ p z l o=>g p z l (a p.1 l (by unfold bJ.bC;omega)▸o)) (λ q hq h1 h2 hr=>m q hq h1 h2 (a q.2.2.1 h1 (by unfold bJ.bC;omega)▸a q.2.2.2 h2 (by unfold bJ.bC;omega)▸hr))
 exact⟨_,h.1,h.2⟩
lemma jv(J:∀v,G.degree v=4)(g:∀q:Fin nB,R.bB.degree (R.eE q)<=R.aX.degree (R.aH q))(c:∀k:Fin nN,R.bB.degree (Sum.inr k)<=4):R.H.maxDegree<=4:=by
 refine maxDegree_le_of_forall_degree_le R.H 4 λ x=>?_;have j:=iZ R.fJ R.gJ;cases x with
 | inr k=>
  have i:R.H.neighborFinset (Sum.inr k)=R.bB.neighborFinset (Sum.inr k):=by ext y;simp only[dT];change False\/R.bB.A (Sum.inr k) y↔R.bB.A (Sum.inr k) y;simp
  rw[<-aR,i,aR];exact c k
 | inl a=>
  have d:R.H.degree (Sum.inl a)<=R.Q.degree a.1+R.bB.degree (Sum.inl a):=by
    have z:R.H.neighborFinset (Sum.inl a)⊆(R.Q.neighborFinset a.1).image R.ι∪R.bB.neighborFinset (Sum.inl a):=λ y hy=>by rcases(R.H.aK (Sum.inl a) y).l hy with h1 | u;{cases y with | inr _=>exact jc h1 | inl b=>exact iJ _ (dE.r ⟨b.1,(R.Q.aK a.1 b.1).r h1,by rw[ι,cF b.2]⟩)};{exact gA _ ((R.bB.aK _ y).r u)}
    have:=bF (cR z) (jP _ _);have:=nA (f:=R.ι) (s:=R.Q.neighborFinset a.1);rw[<-aR,<-aR,<-aR];omega
  have:=j a.1;have:=J a.1;by_cases m:∃q:Fin nB,a.1=R.aH q
  {
   obtain⟨q,t⟩:=m;have o:Sum.inl a=R.eE q:=(by unfold eE;congr 1;exact kG t);have u:=g q;rw[o]at d ⊢;rw[<-t]at u;omega};{
   have h0:R.bB.degree (Sum.inl a)=0:=by
     rw[<-aR,li,lm];intro y hy;obtain⟨p,hp,h1,u,r⟩:=(R.bB.aK (Sum.inl a) y).l hy;have w:=R.kJ p hp;have l:∀(k:Nat)(hk:k<nI+nB+nN),nI<=k->Sum.inl a=R.vH ⟨k,hk⟩->False:=λ k hk a6 i=>by simp only[vH,mS.r a6,↓reduceDIte]at i;split_ifs at i with hk2;exact m ⟨⟨k - nI,aE⟩,aU Subtype.val (fV i)⟩
     rcases r with⟨a5,_⟩|⟨a4,_⟩;exact l p.1 h1 w.1 a5;exact l p.2 u w.2.2.1 a4
   omega}
lemma p4(k:Nat)(l:k<nI+nB+nN)(i:nI<=k):R.bB.degree (R.vH ⟨k,l⟩)<=(R.gH.filter λ p=>p.1==k||p.2==k).length:=by
 let a:=R.gH.filter λ p=>p.1==k||p.2==k;let f:Nat × Nat->R.W:=λ p=>let o:=if p.1==k then p.2 else p.1;if h:o<nI+nB+nN then R.vH ⟨o,h⟩ else R.eE ⟨0,R.kP⟩
 have j:R.bB.neighborFinset (R.vH ⟨k,l⟩)⊆(a.map f).toFinset:=λ y u=>by obtain⟨p,r,s,t,c⟩:=(R.bB.aK _ y).l u;have b:=R.kJ p r;rw[fT,hT];rcases c with⟨m,q⟩|⟨m,q⟩;{have d:=R.o0 l s i b.1 m;exact⟨p,fA.r ⟨r,by simp[d]⟩,by simp[f,d,t,q]⟩};{have g:=R.o0 l t i b.2.2.1 m;exact⟨p,fA.r ⟨r,by simp[g]⟩,by simp[f,g▸b.2.2.2.2,s,q]⟩}
 rw[<-aR];exact bF (cR j) (bF (List.toFinset_card_le _) (by rw[List.length_map]))
end aL
lemma lK{G:Z V}[aB G.A]{v a b c d:V}(p:G.degree v=4)(i:a≠b)(g:a≠c)(l:a≠d)(m:b≠c)(k:b≠d)(f:c≠d)(r:G.A v a)(s:G.A v b)(t:G.A v c)(q:G.A v d):G.neighborFinset v={a,b,c,d}:=by
 have j:({a,b,c,d}:aA V).card=4:=by rw[gX (by simp[i,g,l]),gX (by simp[m,k]),eD f]
 exact(cU (λ x o=>by simp only[aV,aO]at o;rcases o with rfl|rfl|rfl|rfl<;>exact(G.aK v _).r bM)
  (by rw[aR,p,j])).s
lemma fF{α:Type*}[bW α](b:bN α){S:aA α}{x y:α}(a:b y=x)(f:y∉S):x∉S.image b:=λ g=>by obtain⟨t,d,c⟩:=dE.l g;exact f (by rwa[b.i (c.t a.s)]at d)
lemma fN{W:Type}[cL W][bW W]{G:Z W}[aB G.A](a:bN B){c:Y W->B}(b:aD G c)(d:bA G c):bA G (bP a c):=(ko (cT a b)).l (by rw[n9];exact(ko b).r d)
end TriangleBase
end H1Proof
namespace H1Proof
section Cases12
variable {V:Type} [cL V] [bW V]
lemma ld{S:aA B}(a:S.card<=5):∃c:B,c∉S:=
 let ⟨c,_,b⟩:=Finset.exists_mem_notMem_of_card_lt_card (by rw[iK,jS];omega:S.card<(Finset.univ:aA B).card)
 ⟨c,b⟩
lemma nh{a b c d:V}(h4:({a,b,c,d}:aA V).card=4):d∉({a,b,c}:aA V):=λ f=>by
 have g:({a,b,c,d}:aA V)=insert d {a,b,c}:=by ext x;simp;tauto
 rw[g,Finset.insert_eq_of_mem f]at h4;have:=jp a ({b,c}:aA V);have:=jl (a:=b) (b:=c);omega
lemma lZ{S:aA B}{a b:B}(f:S.card<=2)(g:a∈S)(i:b∈S)(c:a≠b:=by decide):S={a,b}:=(cU (λ x d=>by simp at d;rcases d with rfl|rfl<;>assumption) (by rw[eD c];exact f)).s
lemma fZ{S:aA B}{a b c:B}(i:S.card<=3)(j:a∈S)(k:b∈S)(g:c∈S)(d:a≠b:=by decide)(hac:a≠c:=by decide)(hbc:b≠c:=by decide):S={a,b,c}:=
 (cU (λ x f=>by simp at f;rcases f with rfl|rfl|rfl<;>assumption)
  (by rw[gX (by simp[d,hac]),eD hbc];exact i)).s
lemma pU{G:Z V}[aB G.A](g:G.Connected){c:aA V}(l:c.Nonempty)(d:∀a∈c,∀b,G.A a b->b∈c):Fintype.card V=c.card:=by
 obtain⟨j,f⟩:=l;have k:c=Finset.univ:=Finset.eq_univ_iff_forall.r λ x=>by
  obtain⟨p⟩:=g.preconnected j x;have i:∀{u v:V}(q:G.Walk u v),u∈c->v∈c:=λ q=>by
   induction q with
   | nil=>exact id
   | cons aP _ o=>exact λ m=>o (d _ m _ aP)
  exact i p f
 rw[k,iK]
abbrev cQ{G:Z V}[aB G.A]{nI nB nN:Nat}(R:aL G nI nB nN)(cH:Y R.W->B):Y V->B:=λ e=>e.lift ⟨λ x y=>cH s(R.ι x,R.ι y),λ _ _=>by dsimp only;rw[aJ]⟩
lemma jj{G:Z V}[aB G.A]{nI nB nN:Nat}(R:aL G nI nB nN){c_H:Y R.W->B}(bE:aD R.H c_H)(b:Fin nB):(F R.Q (cQ R c_H) (R.aH b)).card=R.Q.degree (R.aH b):=
 hO (λ u v w aP a c=>
  bE (R.ι u) (R.ι v) (R.ι w) (R.iC u v aP) (R.iC u w a)
   (λ h=>c (R.hι_inj v w (R.jF u v aP).2 (R.jF u w a).2 h))) (R.aH b)
lemma lJ{G:Z V}[aB G.A]{nI nB nN:Nat}(R:aL G nI nB nN)(dI:∀u v,R.Q.A u v->¬ R.bB.A (R.ι u) (R.ι v)){c_H:Y R.W->B}(bE:aD R.H c_H)(c:Fin nB){y:R.W}(j:R.bB.A (R.eE c) y):c_H s(R.eE c,y)∉F R.Q (cQ R c_H) (R.aH c):=by
 intro f;obtain⟨z,b,g⟩:=aF.l f;have a:R.ι (R.aH c)=R.eE c:=by rw[aL.ι,cF (λ i=>(R.hN i c).s)];rfl
 exact bE (R.eE c) y (R.ι z) (R.dB j) (a▸R.iC (R.aH c) z b) (λ h=>dI (R.aH c) z b (a.s▸h▸j)) (by have d:c_H s(R.ι (R.aH c),R.ι z)=c_H s(R.eE c,y):=g;rw[a]at d;exact d.s)
lemma eX{G:Z V}[aB G.A]{nI nB nN:Nat}(R:aL G nI nB nN){x:V}(i:Fin nI)(h:G.A x (R.aG i)):1<=R.aX.degree x:=by rw[<-aR];exact dF.r ⟨R.aG i,(R.aX.aK x _).r ⟨h,I ⟨i,rfl⟩⟩⟩
lemma gM{G:Z V}[aB G.A]{nI nB nN:Nat}(R:aL G nI nB nN){x:V}{i j:Fin nI}(a:i≠j)(c:G.A x (R.aG i))(d:G.A x (R.aG j)):2<=R.aX.degree x:=by rw[<-aR,<-eD (λ h=>a (R.eS h))];exact cR λ t b=>by simp only[aV,aO]at b;rcases b with rfl|rfl<;>exact(R.aX.aK x _).r ⟨by assumption,I ⟨_,rfl⟩⟩
lemma rS{G:Z V}[aB G.A]{nI nB nN:Nat}(R:aL G nI nB nN){x:V}{i j k:Fin nI}(b:i≠j)(a:i≠k)(c:j≠k)(g:G.A x (R.aG i))(l:G.A x (R.aG j))(m:G.A x (R.aG k)):3<=R.aX.degree x:=by
 have d:({R.aG i,R.aG j,R.aG k}:aA V).card=3:=by rw[gX (by simp[R.eS.eq_iff,b,a]),eD (λ h=>c (R.eS h))]
 rw[<-aR,<-d];exact cR λ t f=>by simp only[aV,aO]at f;rcases f with rfl|rfl|rfl<;>exact(R.aX.aK x _).r ⟨by assumption,I ⟨_,rfl⟩⟩
lemma lc{G:Z V}[aB G.A]{nI nB nN:Nat}(R:aL G nI nB nN)(g:∀p∈R.gH,nI+nB<=p.1\/nI+nB<=p.2):∀u v,R.Q.A u v->¬ R.bB.A (R.ι u) (R.ι v):=by
 intro u v aP ⟨p,hp,h1,h2,hcase⟩;have d:R.ι u=Sum.inl ⟨u,aP.2.1⟩:=by rw[aL.ι,cF aP.2.1]
 have f:R.ι v=Sum.inl ⟨v,aP.2.2⟩:=by rw[aL.ι,cF aP.2.2]
 have b:∀(k:Nat)(m:k<nI+nB+nN),nI+nB<=k->∀a,R.vH ⟨k,m⟩≠Sum.inl a:=λ k m c a i=>by simp only[aL.vH,show ¬ k<nI by omega,show ¬ k<nI+nB by omega,↓reduceDIte]at i;cases i
 rcases g p hp with c|c<;>rcases hcase with⟨j,l⟩|⟨j,l⟩
 {exact b p.1 h1 c _ (j.s.t d)};{exact b p.1 h1 c _ (l.s.t f)};{exact b p.2 h2 c _ (l.s.t f)};{exact b p.2 h2 c _ (j.s.t d)}
lemma eY{G:Z V}[aB G.A]{nI nB nN:Nat}(R:aL G nI nB nN){a b:Nat}(f:(a,b)∈R.gH)(c:a<nI+nB+nN)(d:b<nI+nB+nN):R.bB.A (R.vH ⟨a,c⟩) (R.vH ⟨b,d⟩):=⟨(a,b),f,c,d,O ⟨rfl,rfl⟩⟩
lemma q7{a b c d:V}:({a,b,c,d}:aA V)={a,c,b,d}:=by ext x;simp only[aV,aO];tauto
lemma iF{G:Z V}[aB G.A]{nI nB nN:Nat}(R:aL G nI nB nN){i j:Fin (nI+nB+nN)}(b:nI<=i.1)(c:nI<=j.1)(a:i.1≠j.1):R.vH i≠R.vH j:=by intro h;simp only[aL.vH,mS.r b,mS.r c,↓reduceDIte]at h;split_ifs at h;{have:=gZ (R.hF (lo (fV h)));exact a aE};{cases h};{cases h};{have:=gZ (mb h);exact a aE}
lemma eO{G:Z V}[aB G.A]{nI nB nN:Nat}(R:aL G nI nB nN)(a:Fin nB){d:Nat}(c:(R.gH.filter λ p=>p.1==nI+a.1||p.2==nI+a.1).length<=d):R.bB.degree (R.eE a)<=d:=by
 have b:=R.p4 (nI+a.1) aE (Nat.le_add_right _ _);have f:R.vH ⟨nI+a.1,aE⟩=R.eE a:=by simp only[aL.vH,mS.r (Nat.le_add_right _ _),↓reduceDIte,show nI+a.1<nI+nB by omega,qP]
 rw[f]at b;exact bF b c
lemma kA{G:Z V}[aB G.A]{nI nB nN:Nat}(R:aL G nI nB nN)(k:Fin nN){d:Nat}(b:(R.gH.filter λ p=>p.1==nI+nB+k.1||p.2==nI+nB+k.1).length<=d):R.bB.degree (Sum.inr k)<=d:=by
 have a:=R.p4 (nI+nB+k.1) aE aE;have c:R.vH ⟨nI+nB+k.1,aE⟩=Sum.inr k:=by simp only[aL.vH,show ¬(nI+nB+k.1<nI) by omega,show ¬(nI+nB+k.1<nI+nB) by omega,↓reduceDIte,qP]
 rw[c]at a;exact bF a b
lemma iE{G:Z V}[aB G.A]{nI nB nN:Nat}(R:aL G nI nB nN)(a:bN B)(c_H:Y R.W->B)(x:V):F R.Q (cQ R (bP a c_H)) x=(F R.Q (cQ R c_H) x).image a:=by
 ext col;simp only[aF,dE];exact⟨λ⟨y,hy,hcol⟩=>⟨c_H s(R.ι x,R.ι y),⟨y,hy,rfl⟩,hcol⟩,
  λ⟨col0,⟨y,hy,hcol0⟩,hc⟩=>⟨y,hy,by change a (c_H s(R.ι x,R.ι y))=col;rw[<-hc];exact aU a hcol0⟩⟩
def jz(e1:bH (Nat × Nat))(e2:bH (Nat × Nat × B)):cK:=
 e1.all (λ p=>e2.any λ a=>(a.1==p.1&&a.2.1==p.2)||(a.1==p.2&&a.2.1==p.1))&&
 e2.all (λ a=>e1.any λ p=>(a.1==p.1&&a.2.1==p.2)||(a.1==p.2&&a.2.1==p.1))
lemma k6{G:Z V}[aB G.A]{nI nB nN:Nat}{R:aL G nI nB nN}{E:bH (Nat × Nat)}{s:bJ}(r:∀u v,R.aX.A u v↔∃p∈E,∃(h1:p.1<nI+nB)(h2:p.2<nI+nB),(u=R.L ⟨p.1,h1⟩/\v=R.L ⟨p.2,h2⟩)\/(u=R.L ⟨p.2,h2⟩/\v=R.L ⟨p.1,h1⟩))(f:jz E s.bK=true):∀u v,R.aX.A u v↔∃g∈s.bK,∃(h1:g.1<nI+nB)(h2:g.2.1<nI+nB),(u=R.L ⟨g.1,h1⟩/\v=R.L ⟨g.2.1,h2⟩)\/(u=R.L ⟨g.2.1,h2⟩/\v=R.L ⟨g.1,h1⟩):=by
 unfold jz at f;simp only[bL,dP,gY,cZ,dL]at f;have q:∀{u v:V}{a b c d:Nat}(k:a<nI+nB)(m:b<nI+nB),((c=a/\d=b)\/(c=b/\d=a))->((u=R.L ⟨a,k⟩/\v=R.L ⟨b,m⟩)\/(u=R.L ⟨b,m⟩/\v=R.L ⟨a,k⟩))->
   ∃(i:c<nI+nB)(hd:d<nI+nB),
    (u=R.L ⟨c,i⟩/\v=R.L ⟨d,hd⟩)\/(u=R.L ⟨d,hd⟩/\v=R.L ⟨c,i⟩):=λ k m l i=>by
  rcases l with⟨rfl,rfl⟩|⟨rfl,rfl⟩;exact⟨k,m,i⟩;exact⟨m,k,i.s⟩
 intro u v;rw[r u v];constructor;{rintro⟨p,o,h1,h2,i⟩;obtain⟨g,j,l⟩:=f.1 p o;exact⟨g,j,q h1 h2 l i⟩};{rintro⟨g,j,h1,h2,i⟩;obtain⟨p,o,l⟩:=f.2 g j;exact⟨p,o,q h1 h2 (l.imp (λ⟨a,b⟩=>⟨a.s,b.s⟩) (λ⟨a,b⟩=>⟨b.s,a.s⟩)) i⟩}
lemma rJ{G:Z V}[aB G.A]{nI nB nN:Nat}(R:aL G nI nB nN)(E:bH (Nat × Nat))(f:∀p∈E,p.1<nI+nB/\p.2<nI+nB/\(p.1<nI\/p.2<nI))(hE_adj:∀p∈E,∀(h1:p.1<nI+nB)(h2:p.2<nI+nB),G.A (R.L ⟨p.1,h1⟩) (R.L ⟨p.2,h2⟩))(c:∀i:Fin nI,∀w,G.A (R.aG i) w->∃p∈E,∃(h1:p.1<nI+nB)(h2:p.2<nI+nB),(R.aG i=R.L ⟨p.1,h1⟩/\w=R.L ⟨p.2,h2⟩)\/(R.aG i=R.L ⟨p.2,h2⟩/\w=R.L ⟨p.1,h1⟩)):∀u v,R.aX.A u v↔∃p∈E,∃(h1:p.1<nI+nB)(h2:p.2<nI+nB),(u=R.L ⟨p.1,h1⟩/\v=R.L ⟨p.2,h2⟩)\/(u=R.L ⟨p.2,h2⟩/\v=R.L ⟨p.1,h1⟩):=by
 intro u v;constructor
 {
  rintro⟨aP,(⟨i,rfl⟩|⟨i,rfl⟩)⟩;{exact c i v aP};{
   obtain⟨p,j,h1,h2,h⟩:=c i u aP.symm;exact⟨p,j,h1,h2,h.e (λ⟨ha,hb⟩=>I ⟨hb,ha⟩) (λ⟨ha,hb⟩=>O ⟨hb,ha⟩)⟩}};{
  rintro⟨p,j,h1,h2,g⟩;have b:=hE_adj p j h1 h2;have d:=(f p j).2.2;rcases g with⟨rfl,rfl⟩|⟨rfl,rfl⟩;{refine⟨b,?_⟩;rcases d with a|a;exact O ⟨⟨p.1,a⟩,by simp[aL.L,a]⟩;exact I ⟨⟨p.2,a⟩,by simp[aL.L,a]⟩};{refine⟨b.s,?_⟩;rcases d with a|a;exact I ⟨⟨p.1,a⟩,by simp[aL.L,a]⟩;exact O ⟨⟨p.2,a⟩,by simp[aL.L,a]⟩}}
lemma kp {G:Z V} [aB G.A]{nI nB nN:Nat} (R:aL G nI nB nN) (J:∀w,G.degree w=4) (E:bH (Nat × Nat)) (c:∀p∈E,p.1<nI+nB/\p.2<nI+nB/\(p.1<nI\/p.2<nI):=by decide)
  (hdeg4:∀i:Fin nI,
   let N:=E.filterMap λ p=>if p.1==i.1 then some p.2 else if p.2==i.1 then some p.1 else none
   N.Nodup/\N.length=4:=by decide)
  (hE_adj:∀p∈E,∀(j:p.1<nI+nB)(l:p.2<nI+nB),G.A (R.L ⟨p.1,j⟩) (R.L ⟨p.2,l⟩)) :
  ∀u v,R.aX.A u v↔∃p∈E,∃(j:p.1<nI+nB)(l:p.2<nI+nB),
     (u=R.L ⟨p.1,j⟩/\v=R.L ⟨p.2,l⟩)\/(u=R.L ⟨p.2,l⟩/\v=R.L ⟨p.1,j⟩):=
 rJ R E c hE_adj λ i w a6=>by
  let N:=E.filterMap λ p=>if p.1==i.1 then some p.2 else if p.2==i.1 then some p.1 else none
  have d:∀k∈N,∃p∈E,(p.1=i.1/\p.2=k)\/(p.2=i.1/\p.1=k):=λ k s=>by
   rw[kZ]at s;obtain⟨p,g,m⟩:=s;by_cases j:p.1==i.1;{simp only[j,↓reduceIte,nG]at m;exact⟨p,g,O ⟨beq_iff_eq.l j,m⟩⟩};{
    simp only[j,gO,↓reduceIte]at m;by_cases l:p.2==i.1;{simp only[l,↓reduceIte,nG]at m;exact⟨p,g,I ⟨beq_iff_eq.l l,m⟩⟩};{simp only[l,gO,↓reduceIte]at m;cases m}}
  have t:∀k∈N,k<nI+nB:=λ k s=>by obtain⟨p,g,h|h⟩:=d k s;exact h.2▸(c p g).2.1;exact h.2▸(c p g).1
  let f:{k:Nat // k∈N}->V:=λ x=>R.L ⟨x.1,t x.1 x.2⟩;have q:gT f:=λ a b a5=>kG (gZ (R.ps a5));let S:aA V:=(N.attach.map f).toFinset;have r:S⊆G.neighborFinset (R.aG i):=λ z hz=>by rw[fT,hT]at hz;obtain⟨⟨k,s⟩,_,rfl⟩:=hz;obtain⟨p,g,⟨j,l⟩|⟨j,l⟩⟩:=d k s;{have ha:=hE_adj p g (c p g).1 (c p g).2.1;rw[G.mem_neighborFinset];convert ha using 1<;>simp[aL.L,i.2,j,l,f]};{have ha:=(hE_adj p g (c p g).1 (c p g).2.1).s;rw[G.mem_neighborFinset];convert ha using 1<;>simp[aL.L,i.2,j,l,f]}
  have o:S.card=4:=by rw[oR ((List.nodup_attach.r (hdeg4 i).1).map q),List.length_map,List.length_attach];exact(hdeg4 i).2
  have y:S=G.neighborFinset (R.aG i):=cU r (by rw[aR,J,o]);have a4:w∈S:=y▸(G.aK _ w).r a6;rw[fT,hT]at a4;obtain⟨⟨k,s⟩,_,rfl⟩:=a4;obtain⟨p,g,⟨j,l⟩|⟨j,l⟩⟩:=d k s;{exact⟨p,g,(c p g).1,(c p g).2.1,O ⟨by simp[aL.L,i.2,j],by simp[f,l]⟩⟩};{exact⟨p,g,(c p g).1,(c p g).2.1,I ⟨by simp[aL.L,i.2,j],by simp[f,l]⟩⟩}
def jk(E:bH (Nat × Nat))(cs:bH B):bH (Nat × Nat × B):=(E.zip cs).map λ((a,b),c)=>(a,b,c)
def kC(a:bH Nat):bH (Nat × B):=
 (jD a.length).flatMap λ i=>
  (jD 6).filterMap λ c=>if(a.get i >>> c.1)&&&1==0 then some (i.1,c) else none
lemma nq{nB:Nat}(f:bH Nat)(a:f.length=nB){C:Fin nB->aA B}(h:∀(i:Fin nB)(c:B),(f.get ⟨i.1,a▸i.2⟩ >>> c.1)&&&1==0->c∉C i):∀q∈kC f,(b:q.1<nB)->q.2∉C ⟨q.1,b⟩:=by intro q b g;simp only[kC,oW,kZ,kY,true_and]at b;obtain⟨i,c,d⟩:=b;split at d;{simp only[nG]at d;subst d;exact h ⟨i.1,g⟩ c bM};{cases d}
lemma bS{S T:aA B}{m:Nat}(b:S=T)(a:∀c:B,(m >>> c.1)&&&1==0->c∉T:=by decide) :
 ∀c:B,(m >>> c.1)&&&1==0->c∉S:=b▸a
lemma cI{S:aA B}{a:B}{m:Nat}(d:a∉S)(b:∀c:B,(m >>> c.1)&&&1==0->c=a:=by decide) :
 ∀c:B,(m >>> c.1)&&&1==0->c∉S:=λ c f=>b c f▸d
lemma k9{S:aA B}{a b:B}{m:Nat}(f:a∉S)(i:b∉S)(d:∀c:B,(m >>> c.1)&&&1==0->c=a\/c=b:=by decide) :
 ∀c:B,(m >>> c.1)&&&1==0->c∉S:=λ c g=>(d c g).e (·▸f) (·▸i)
lemma hR{S:aA B}:∀c:B,(63 >>> c.1)&&&1==0->c∉S:=λ c a=>P a (by fin_cases c<;>decide)
def nl(G:Z V)(v:V):Prop:=
 ∃v0 v1 v2 v3:V,v0≠v1/\v0≠v2/\v0≠v3/\v1≠v2/\v1≠v3/\v2≠v3/\
  G.A v v0/\G.A v v1/\G.A v v2/\G.A v v3/\G.A v0 v1/\G.A v1 v2/\G.A v2 v3/\G.A v3 v0
def lQ(G:Z V)(v:V):Prop:=
 ∃v0 v1 v2 v3:V,v0≠v1/\v0≠v2/\v0≠v3/\v1≠v2/\v1≠v3/\v2≠v3/\
  G.A v v0/\G.A v v1/\G.A v v2/\G.A v v3/\G.A v0 v1/\G.A v1 v2/\G.A v2 v3
def lT(G:Z V)(v:V):Prop:=
 ∃v0 v1 v2 v3:V,v0≠v1/\v0≠v2/\v0≠v3/\v1≠v2/\v1≠v3/\v2≠v3/\
  G.A v v0/\G.A v v1/\G.A v v2/\G.A v v3/\G.A v1 v2/\G.A v2 v3
def q9(G:Z V)(v:V):Prop:=
 ∃v0 v1 v2 v3:V,v0≠v1/\v0≠v2/\v0≠v3/\v1≠v2/\v1≠v3/\v2≠v3/\
  G.A v v0/\G.A v v1/\G.A v v2/\G.A v v3/\G.A v1 v2/\G.A v3 v0
lemma q8{G:Z V}[aB G.A](ar:G.Connected)(J:∀w,G.degree w=4)(bd:7<=Fintype.card V)(ih:gV (Fintype.card V)){v v0 v1 v2 v3:V}(b0:v0≠v1)(am:v0≠v2)(av:v0≠v3)(b3:v1≠v2)(al:v1≠v3)(ax:v2≠v3)(aq:G.A v v0)(ao:G.A v v1)(ak:G.A v v2)(aj:G.A v v3)(a5:G.A v0 v1)(ac:G.A v1 v2)(af:G.A v2 v3)(a8:G.A v3 v0)(ah:G.A v1 v3)(a6:¬ G.A v2 v0):∃c:Y V->B,aD G c/\bA G c:=by
 have u:=G._a aq;have o:=G._a ao;have t:=G._a ak;have m:=G._a aj;obtain⟨q,a7,ag,ae,s,jg⟩:=iD (J v0) aq.s a5 a8.s o m al;obtain⟨an,b6,az,b8,r,fS⟩:=iD (J v2) ak.s ac.s af o m al;have ab:=(G._a s).s;have aa:q≠v2:=λ h=>a6 (h▸s).s;have b9:=(G._a r).s;have aw:an≠v0:=λ h=>a6 (h▸r);have be:=lK (J v) b0 am av b3 al ax aq ao ak aj;have eL:=lK (J v1) u t m am av ax ao.s a5.s ac ah;have jf:=lK (J v3) u o t b0 am b3 aj.s a8 ah.s af.s;by_cases x:q=an
 {
  let f:aA V:={v,v0,v1,v2,v3};have ay:q∉f:=by simp[f,a7,ab,ag,aa,ae]
  have bb:f.card<=5:=bF (jp _ _) (lq (bF (jp _ _) (lq (bF (jp _ _) (lq (jl))))));have b7:∃b:V,b≠q/\b∉f:=by obtain⟨b,hb⟩:=dF.l (by rw[ma,lk.r (jn _),iK,gX ay];omega:0<(Finset.univ \ insert q f).card);have z:=(bZ.l hb).2;simp only[aV,hZ]at z;exact⟨b,z.1,z.2⟩
  refine sk ar J q f ay ⟨v,by simp[f]⟩ b7 λ a ha b b5 y bc=>?_
  have l:=(G.aK a b).r bc;simp only[f,aV,aO]at ha;rcases ha with rfl | rfl | rfl | rfl | rfl;{rw[be]at l;simp only[aV,aO]at l;exact y (by simp only[f,aV,aO];tauto)};{rw[jg]at l;simp only[aV,aO]at l;rcases l with h | h | h | h<;>first | exact b5 h | exact y (by rw[h];simp[f])};{rw[eL]at l;simp only[aV,aO]at l;exact y (by simp only[f,aV,aO];tauto)};{rw[fS]at l;simp only[aV,aO]at l;rcases l with h | h | h | h<;>first | exact b5 (h.t x.s) | exact y (by rw[h];simp[f])};{rw[jf]at l;simp only[aV,aO]at l;exact y (by simp only[f,aV,aO];tauto)}};{
  let aG:dH->V|0=>v|1=>v0|2=>v1|3=>v2|4=>v3;let aH:Fin 2->V|0=>an|1=>q;let R:aL G 5 2 1:={
   aG:=aG,aH:=aH,
   eS:=λ i j g=>by fin_cases i<;>fin_cases j<;>simp[aG]at g<;>first | rfl | exact P g bM | exact P g.s bM,
   hF:=λ i j g=>by fin_cases i<;>fin_cases j<;>simp[aH]at g<;>first | rfl | exact P g (Ne.s x) | exact P g x,
   hN:=λ i j g=>by fin_cases i<;>fin_cases j<;>simp[aG,aH]at g<;>first | exact b6 g.s | exact aw g.s | exact az g.s | exact b9 g.s | exact b8 g.s | exact a7 g.s | exact ab g.s | exact ag g.s | exact aa g.s | exact ae g.s,
   kP:=by decide,lr:=by decide,gH:=[(7,5),(7,6)],kJ:=by decide}
  have ai:R.H.maxDegree<=4:=R.jv J (λ bi=>by fin_cases bi;exact bF (eO R 0 (d:=1) (by dsimp[R];decide)) (eX R 3 r.s);exact bF (eO R 1 (d:=1) (by dsimp[R];decide)) (eX R 1 s.s)) (λ k=>by fin_cases k;exact kA R 0 (d:=4) (by dsimp[R];decide))
  obtain⟨bf,a4,b4⟩:=ih R.W R.H R.jr ai;have ad:R.bB.A (R.v 7) (R.v 5):=eY R (by dsimp[R];decide) _ _;have a9:R.bB.A (R.v 7) (R.v 6):=eY R (by dsimp[R];decide) _ _;obtain⟨σ,ba,au⟩:=ov (a4 _ _ _ (R.dB ad) (R.dB a9) (iF R D D D)) (by decide:(0:B)≠1);let E:bH (Nat × Nat):=[(2,4),(0,1),(0,4),(2,1),(3,4),(4,1),(0,3),(0,2),(2,3),(3,5),(1,6)];have fI:=kp R J E (hE_adj:=λ p hp _ _=>by
   simp only[E,dW,fU,fH]at hp;rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl<;>
    simp only[aL.L,R,aG,aH]<;>
    first | assumption | exact a5.s)
  let sp:bJ:=⟨5,2,1,[(2,4,0),(0,1,0),(0,4,1),(2,1,4),(3,4,4),(4,1,5),(0,3,5),(0,2,2),(2,3,3),(3,5,0),(1,6,1)],[(7,5,0),(7,6,1)],[],[]⟩;exact R.je sp rfl rfl rfl D (lc R (by dsimp[R];decide)) (cT σ a4) (fN σ a4 b4) (k6 fI rfl) (λ ed hed _ _=>by simp only[sp,dW,fU,fH]at hed;rcases hed with rfl|rfl;exact⟨ad,ba⟩;exact⟨a9,au⟩)
   (λ _ h=>nomatch h) (λ _ h=>nomatch h)}
abbrev lV:bH (Nat × Nat × B):=[(0,3,4),(2,1,4),(0,1,5),(3,4,5),(4,1,0),(0,4,1),(2,3,2),(0,2,3)]
structure cO (G:Z V) [aB G.A] where
 v:V
 a0:V
 a1:V
 a2:V
 a3:V
 p0:V
 p1:V
 p2:V
 p3:V
 J:∀w,G.degree w=4
 pj:a0≠a1
 pc:a0≠a2
 pd:a0≠a3
 px:a1≠a2
 pr:a1≠a3
 pq:a2≠a3
 e0:G.A v a0
 e1:G.A v a1
 e2:G.A v a2
 e3:G.A v a3
 jG:G.A a0 a1
 n5:G.A a1 a2
 jZ:G.A a2 a3
 p6:G.A a3 a0
 mZ:¬ G.A a1 a3
 nX:¬ G.A a2 a0
 kM:G.A a0 p0
 kk:G.A a1 p1
 eJ:G.A a2 p2
 kj:G.A a3 p3
 pC:G.neighborFinset a0={v,a1,a3,p0}
 pk:G.neighborFinset a1={v,a0,a2,p1}
 pe:G.neighborFinset a2={v,a1,a3,p2}
 oZ:G.neighborFinset a3={v,a2,a0,p3}
private def cO.iY{G:Z V}[aB G.A](C:cO G):cO G:=
 ⟨C.v,C.a1,C.a2,C.a3,C.a0,C.p1,C.p2,C.p3,C.p0,C.J,
  C.px,C.pr,C.pj.s,C.pq,C.pc.s,C.pd.s,
  C.e1,C.e2,C.e3,C.e0,C.n5,C.jZ,C.p6,C.jG,
  C.nX,λ h=>C.mZ h.s,C.kk,C.eJ,C.kj,C.kM,
  C.pk.t q7,C.pe,C.oZ,C.pC.trans q7⟩
private def cO.aG{G:Z V}[aB G.A](C:cO G):dH->V
 | 0=>C.v | 1=>C.a0 | 2=>C.a1 | 3=>C.a2 | 4=>C.a3
private lemma cO.eS{G:Z V}[aB G.A](C:cO G):gT C.aG:=by have:=G._a C.e0;have:=G._a C.e1;have:=G._a C.e2;have:=G._a C.e3;have:=C.pj;have:=C.pc;have:=C.pd;have:=C.px;have:=C.pr;have:=C.pq;intro i j a;fin_cases i<;>fin_cases j<;>simp[cO.aG]at a<;>first | rfl | exact P a bM | exact P a.s bM
private lemma cO.n0{G:Z V}[aB G.A](C:cO G){q x y z w:V}(c:G.A x q)(b:¬ G.A x w)(d:G.neighborFinset x={C.v,y,z,q}):q≠C.v/\q≠x/\q≠y/\q≠z/\q≠w:=by have a:=nh (by rw[<-d,aR,C.J x]);simp only[aV,aO,hZ]at a;exact⟨a.1,(G._a c).s,a.2.1,a.2.2,λ h=>b (h▸c)⟩
private lemma cO.k4{G:Z V}[aB G.A](C:cO G):(∀i:dH,C.aG i≠C.p0)/\(∀i:dH,C.aG i≠C.p1)/\(∀i:dH,C.aG i≠C.p2)/\(∀i:dH,C.aG i≠C.p3):=by
 have a:=C.n0 C.kM (λ h=>C.nX h.s) C.pC;have c:=C.n0 C.kk C.mZ C.pk;have b:=C.n0 C.eJ C.nX C.pe;have d:=C.n0 C.kj (λ h=>C.mZ h.s) C.oZ;have f:∀{q},q≠C.v/\q≠C.a0/\q≠C.a1/\q≠C.a2/\q≠C.a3->∀i:dH,C.aG i≠q:=λ h i g=>by fin_cases i<;>simp[cO.aG]at g<;>grind
 exact⟨f ⟨a.1,a.2.1,a.2.2.1,a.2.2.2.2,a.2.2.2.1⟩,f ⟨c.1,c.2.2.1,c.2.1,c.2.2.2.1,c.2.2.2.2⟩,
  f ⟨b.1,b.2.2.2.2,b.2.2.1,b.2.1,b.2.2.2.1⟩,f ⟨d.1,d.2.2.2.1,d.2.2.2.2,d.2.2.1,d.2.1⟩⟩
private lemma cO.lB{G:Z V}[aB G.A](C:cO G){nB nN:Nat}(R:aL G 5 nB nN)(s:bJ)(b1 b2 k b0:Nat)(o:5+b1<5+nB)(r:5+b2<5+nB)(l:5+k<5+nB)(q:5+b0<5+nB)(m:R.aG=C.aG)(f:R.L ⟨5+b1,o⟩=C.p1)(d:R.L ⟨5+b2,r⟩=C.p2)(c:R.L ⟨5+k,l⟩=C.p3)(g:R.L ⟨5+b0,q⟩=C.p0)(a:jz [(0,1),(0,2),(0,3),(0,4),(1,2),(2,3),(3,4),(4,1),(2,5+b1),(3,5+b2),(4,5+k),(1,5+b0)] s.bK=true):∀u v,R.aX.A u v↔∃b∈s.bK,∃(h1:b.1<5+nB)(h2:b.2.1<5+nB),(u=R.L ⟨b.1,h1⟩/\v=R.L ⟨b.2.1,h2⟩)\/(u=R.L ⟨b.2.1,h2⟩/\v=R.L ⟨b.1,h1⟩):=by
 let E:bH (Nat × Nat):=[(0,1),(0,2),(0,3),(0,4),(1,2),(2,3),(3,4),(4,1),(2,5+b1),(3,5+b2),(4,5+k),(1,5+b0)];refine k6 (kp R C.J E (λ p j=>by simp only[E,dW,fU,fH]at j;rcases j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl<;>exact⟨aE,aE,aE⟩) (λ i=>by fin_cases i<;>simp[E]<;>grind)
  (λ p j _ _=>by
   simp only[E,dW,fU,fH]at j;rcases j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl<;>
     (dsimp only;(try rw[f]);(try rw[d]);(try rw[c]);(try rw[g]);
      simp only[aL.L,m,cO.aG,show(0:Nat)<5 by decide,show(1:Nat)<5 by decide,show(2:Nat)<5 by decide,show(3:Nat)<5 by decide,show(4:Nat)<5 by decide,↓reduceDIte])
   {exact C.e0};{exact C.e1};{exact C.e2};{exact C.e3};{exact C.jG};{exact C.n5};{exact C.jZ};{exact C.p6};{exact C.kk};{exact C.eJ};{exact C.kj}
   · exact C.kM)) a
private def cO.gP{G:Z V}[aB G.A](C:cO G)(a:C.p0≠C.p1):aL G 5 2 1:=
 {aG:=C.aG,aH:=λ | 0=>C.p1 | 1=>C.p0,eS:=C.eS,
  hF:=λ i j b=>by fin_cases i<;>fin_cases j<;>simp at b<;>first | rfl | exact P b a | exact P b.s a,
  hN:=λ i j=>by fin_cases j;exact C.k4.2.1 i;exact C.k4.1 i,
  kP:=by decide,lr:=by decide,gH:=[(7,5),(7,6)],kJ:=by decide}
lemma oc {G:Z V} [aB G.A] (ih:gV (Fintype.card V)) (C:cO G) (s:bJ) (i b2 b3:Fin 2) (f:C.p0≠C.p1) (ab:(if i=0 then 3 else 2)<=(C.gP f).aX.degree C.p1) (aa:(if i=0 then 1 else 2)<=(C.gP f).aX.degree C.p0) (a6:(C.gP f).L ⟨5+b2.1,aE⟩=C.p2) (a5:(C.gP f).L ⟨5+b3.1,aE⟩=C.p3) (cA cB cX cY:B) (hs:s.check=true:=by decide) (hsI:s.nI=5:=by rfl) (hsB:s.nB=2:=by rfl) (hsN:s.nN=1:=by rfl)
  (hsame:jz [(0,1),(0,2),(0,3),(0,4),(1,2),(2,3),(3,4),(4,1),(2,5),(3,5+b2.1),(4,5+b3.1),(1,6)] s.bK=true:=by rfl)
  (hAB:cA≠cB:=by decide) (hAX:cA≠cX:=by decide) (hAY:cA≠cY:=by decide) (hBX:cB≠cX:=by decide) (hBY:cB≠cY:=by decide) (hXY:cX≠cY:=by decide)
  (hadd:s.jI=[(7,5,cA),(7,6,cB)]:=by rfl) (habs:s.lx=[(0,cX),(i.1,cY)]:=by rfl) (hforb:s.cV=[]:=by rfl) :
  ∃c:Y V->B,aD G c/\bA G c:=by
 let R:=C.gP f;have l:(if i=0 then 3 else 2)<=R.aX.degree (R.aH 0):=ab
 have r:(if i=0 then 1 else 2)<=R.aX.degree (R.aH 1):=aa
 have u:R.H.maxDegree<=4:=R.jv C.J (λ bi=>by fin_cases bi;exact bF (eO R 0 (d:=1) (by dsimp[R,cO.gP];decide)) (show 1<=R.aX.degree (R.aH 0) by split_ifs at l<;>omega);exact bF (eO R 1 (d:=1) (by dsimp[R,cO.gP];decide)) (show 1<=R.aX.degree (R.aH 1) by split_ifs at r<;>omega)) (λ k=>by fin_cases k;exact kA R 0 (d:=4) (by dsimp[R,cO.gP];decide))
 obtain⟨o,g,a7⟩:=ih R.W R.H R.jr u;have t:R.bB.A (R.v 7) (R.v 5):=eY R (by dsimp[R,cO.gP];decide) _ _;have p:R.bB.A (R.v 7) (R.v 6):=eY R (by dsimp[R,cO.gP];decide) _ _;have a8:=g _ _ _ (R.dB t) (R.dB p) (iF R D D D);set a:=o s(R.v 7,R.v 5);set b:=o s(R.v 7,R.v 6);set a4:=F R.Q (cQ R o) (R.aH 0);set w:=F R.Q (cQ R o) (R.aH i);have ad:a4.card<=2:=by rw[jj R g 0];have:=iZ R.fJ R.gJ (R.aH 0);have:=C.J (R.aH 0);split_ifs at l<;>omega
 have ac:w.card<=2:=by
  rw[jj R g i];fin_cases i
  {have:=iZ R.fJ R.gJ (R.aH 0);have:=C.J (R.aH 0);simp at l;change R.Q.degree (R.aH 0)<=2;omega};{have:=iZ R.fJ R.gJ (R.aH 1);have:=C.J (R.aH 1);simp at r;change R.Q.degree (R.aH 1)<=2;omega}
 obtain⟨c1,m⟩:=ld (bF (jP a4 {a,b}) (by have:=jl (a:=a) (b:=b);omega));obtain⟨c2,j⟩:=ld (bF (jp c1 (w∪{a,b})) (by have:=jP w {a,b};have:=jl (a:=a) (b:=b);omega));simp only[aV,ke,aO,hZ]at m j;obtain⟨σ,z,x,a9,y⟩:=j6 a8 (Ne.s m.2.1) (Ne.s j.2.2.1) (Ne.s m.2.2) (Ne.s j.2.2.2) (Ne.s j.1) hAB hAX hAY hBX hBY hXY;refine R.je s hsI hsB hsN hs (lc R (by dsimp[R,cO.gP];decide)) (cT σ g) (fN σ g a7) (C.lB R s 0 b2.1 b3.1 1 D aE aE D rfl (by simp[aL.L,R,cO.gP]) a6 a5 (by simp[aL.L,R,cO.gP]) hsame) (λ ed hed _ _=>by rw[hadd]at hed;simp only[dW,fU,fH]at hed;rcases hed with rfl|rfl;exact⟨t,z⟩;exact⟨p,x⟩) (λ q hq _=>by rw[habs]at hq;simp only[dW,fU,fH]at hq;rw[iE];rcases hq with rfl|rfl;exact fF σ a9 m.1;exact fF σ y j.2.1) (λ _ h=>by rw[hforb]at h;exact nomatch h)
private def cO.hL{G:Z V}[aB G.A](C:cO G)(f:V)(g:∀i:dH,C.aG i≠f)(b:f≠C.p1)(c:C.p0≠C.p1)(d:C.p0≠f):aL G 5 3 1:=
 {aG:=C.aG,aH:=λ | 0=>C.p1 | 1=>f | 2=>C.p0,eS:=C.eS,
  hF:=λ i j a=>by fin_cases i<;>fin_cases j<;>simp at a<;>first | rfl | exact P a b | exact P a.s b | exact P a c | exact P a.s c | exact P a d | exact P a.s d,
  hN:=λ i j=>by fin_cases j;exact C.k4.2.1 i;exact g i;exact C.k4.1 i,
  kP:=by decide,lr:=by decide,gH:=[(8,5),(8,6),(8,7)],kJ:=by decide}
lemma qq {G:Z V} [aB G.A] (ih:gV (Fintype.card V)) (C:cO G) (s:bJ) (t:V) (p:∀i:dH,C.aG i≠t) (f:t≠C.p1) (g:C.p0≠C.p1) (o:C.p0≠t) (b2 b3:fB) (aa:2<=(C.hL t p f g o).aX.degree C.p1) (ab:1<=(C.hL t p f g o).aX.degree t) (a5:(C.hL t p f g o).L ⟨5+b2.1,aE⟩=C.p2) (a4:(C.hL t p f g o).L ⟨5+b3.1,aE⟩=C.p3) (cA cB cD cX:B) (hs:s.check=true:=by decide) (hsI:s.nI=5:=by rfl) (hsB:s.nB=3:=by rfl) (hsN:s.nN=1:=by rfl)
  (hsame:jz [(0,1),(0,2),(0,3),(0,4),(1,2),(2,3),(3,4),(4,1),(2,5),(3,5+b2.1),(4,5+b3.1),(1,7)] s.bK=true:=by rfl)
  (hAB:cA≠cB:=by decide) (hAD:cA≠cD:=by decide) (hAX:cA≠cX:=by decide) (hBD:cB≠cD:=by decide) (hBX:cB≠cX:=by decide) (hDX:cD≠cX:=by decide)
  (hadd:s.jI=[(8,5,cA),(8,6,cB),(8,7,cD)]:=by rfl) (habs:s.lx=[(0,cX)]:=by rfl) (hforb:s.cV=[]:=by rfl) :
  ∃c:Y V->B,aD G c/\bA G c:=by
 let R:=C.hL t p f g o;have u:R.H.maxDegree<=4:=R.jv C.J (λ bi=>by fin_cases bi;exact bF (eO R 0 (d:=1) (by dsimp[R,cO.hL];decide)) (bF (by decide:1<=2) aa);exact bF (eO R 1 (d:=1) (by dsimp[R,cO.hL];decide)) ab;exact bF (eO R 2 (d:=1) (by dsimp[R,cO.hL];decide)) (eX R 1 C.kM.symm)) (λ k=>by fin_cases k;exact kA R 0 (d:=4) (by dsimp[R,cO.hL];decide))
 obtain⟨m,l,a6⟩:=ih R.W R.H R.jr u;have he:∀i:fB,R.bB.A (R.v 8) (R.vH ⟨5+i.1,aE⟩):=λ i=>eY R (by dsimp[R,cO.hL];fin_cases i<;>decide) _ _
 have w:∀i j:fB,(a7:i≠j:=by decide)->m s(R.v 8,R.vH ⟨5+i.1,aE⟩)≠m s(R.v 8,R.vH ⟨5+j.1,aE⟩):=λ i j a7=>l _ _ _ (R.dB (he i)) (R.dB (he j)) (iF R (by dsimp;omega) (by dsimp;omega) (λ h=>a7 (aT (mT h))))
 set a:=m s(R.v 8,R.v 5);set b:=m s(R.v 8,R.v 6);set d:=m s(R.v 8,R.v 7);set z:=F R.Q (cQ R m) (R.aH 0);have ac:z.card<=2:=by rw[jj R l 0];have:=iZ R.fJ R.gJ (R.aH 0);have:=C.J (R.aH 0);change 2<=R.aX.degree (R.aH 0) at aa;omega
 obtain⟨c1,r⟩:=ld (bF (jP z {a,b,d}) (by have:({a,b,d}:aA B).card<=3:=bF (jp _ _) (lq jl);omega));simp only[ke,aV,aO,hZ]at r;obtain⟨σ,y,x,a8,a9⟩:=j6 (w 0 1) (w 0 2) (Ne.s r.2.1) (w 1 2) (Ne.s r.2.2.1) (Ne.s r.2.2.2) hAB hAD hAX hBD hBX hDX;refine R.je s hsI hsB hsN hs (lc R (by dsimp[R,cO.hL];decide)) (cT σ l) (fN σ l a6) (C.lB R s 0 b2.1 b3.1 2 D aE aE D rfl (by simp[aL.L,R,cO.hL]) a5 a4 (by simp[aL.L,R,cO.hL]) hsame) (λ ed hed _ _=>by rw[hadd]at hed;simp only[dW,fU,fH]at hed;rcases hed with rfl|rfl|rfl;exact⟨he 0,y⟩;exact⟨he 1,x⟩;exact⟨he 2,a8⟩) (λ q hq _=>by rw[habs]at hq;simp only[dW,fU,fH]at hq;subst hq;rw[iE];exact fF σ a9 r.1) (λ _ h=>by rw[hforb]at h;exact nomatch h)
lemma j5{G:Z V}[aB G.A](t:gV (Fintype.card V))(C:cO G)(aa:(C.p1=C.p2/\C.p2=C.p3/\C.p0≠C.p1)\/(C.p1=C.p2/\C.p0=C.p3/\C.p0≠C.p1)\/(C.p1=C.p2/\C.p3≠C.p1/\C.p0≠C.p1/\C.p0≠C.p3)\/(C.p1=C.p3/\C.p0=C.p2/\C.p0≠C.p1)\/(C.p1=C.p3/\C.p2≠C.p1/\C.p0≠C.p1/\C.p0≠C.p2)\/(C.p0≠C.p1/\C.p0≠C.p2/\C.p0≠C.p3/\C.p1≠C.p2/\C.p1≠C.p3/\C.p2≠C.p3)):∃c:Y V->B,aD G c/\bA G c:=by
 rcases aa with⟨a,r,b⟩|⟨a,m,b⟩|⟨a,ab,b,m⟩|⟨g,o,b⟩|⟨g,ac,b,o⟩|⟨b,o,m,a,g,r⟩
 {
  exact oc t C ⟨5,2,1,lV++[(2,5,0),(3,5,1),(4,5,2),(1,6,3)],[(7,5,0),(7,6,3)],[(0,1),(0,2)],[]⟩ 0 0 0 b (rS _ (i:=2) (j:=3) (k:=4) D D D C.kk.s (by change G.A C.p1 (C.aG 3);rw[a];exact C.eJ.symm) (by change G.A C.p1 (C.aG 4);rw[a,r];exact C.kj.s))
   (eX _ 1 C.kM.symm) (by simp[aL.L,cO.gP,a]) (by simp[aL.L,cO.gP,a,r]) 0 3 1 2};{
  exact oc t C ⟨5,2,1,lV++[(2,5,0),(3,5,1),(4,6,2),(1,6,3)],[(7,5,0),(7,6,3)],[(0,1),(1,2)],[]⟩ 1 0 1 b (gM _ (i:=2) (j:=3) D C.kk.s (by change G.A C.p1 (C.aG 3);rw[a];exact C.eJ.symm)) (gM _ (i:=1) (j:=4) D C.kM.symm (by change G.A C.p0 (C.aG 4);rw[m];exact C.kj.s))
   (by simp[aL.L,cO.gP,a]) (by simp[aL.L,cO.gP,m]) 0 3 1 2};{
  exact qq t C ⟨5,3,1,lV++[(2,5,0),(3,5,1),(4,6,2),(1,7,3)],[(8,5,0),(8,6,2),(8,7,3)],[(0,1)],[]⟩ C.p3 C.k4.2.2.2 ab b m 0 1 (gM _ (i:=2) (j:=3) D C.kk.s (by change G.A C.p1 (C.aG 3);rw[a];exact C.eJ.symm))
   (eX _ 4 C.kj.s) (by simp[aL.L,cO.hL,a]) (by simp[aL.L,cO.hL]) 0 2 3 1};{
  exact oc t C ⟨5,2,1,lV++[(2,5,0),(3,6,1),(4,5,2),(1,6,3)],[(7,5,0),(7,6,1)],[(0,2),(1,3)],[]⟩ 1 1 0 b (gM _ (i:=2) (j:=4) D C.kk.s (by change G.A C.p1 (C.aG 4);rw[g];exact C.kj.s)) (gM _ (i:=1) (j:=3) D C.kM.symm (by change G.A C.p0 (C.aG 3);rw[o];exact C.eJ.symm))
   (by simp[aL.L,cO.gP,o]) (by simp[aL.L,cO.gP,g]) 0 1 2 3};{
  exact qq t C ⟨5,3,1,lV++[(2,5,0),(3,6,1),(4,5,2),(1,7,3)],[(8,5,0),(8,6,1),(8,7,3)],[(0,2)],[]⟩ C.p2 C.k4.2.2.1 ac b o 1 0 (gM _ (i:=2) (j:=4) D C.kk.s (by change G.A C.p1 (C.aG 4);rw[g];exact C.kj.s))
   (eX _ 3 C.eJ.symm) (by simp[aL.L,cO.hL]) (by simp[aL.L,cO.hL,g]) 0 1 3 2};{
  let R:aL G 5 4 1:={aG:=C.aG,aH:=λ | 0=>C.p1 | 1=>C.p2 | 2=>C.p3 | 3=>C.p0,eS:=C.eS,hF:=λ i j l=>by fin_cases i<;>fin_cases j<;>simp at l<;>first | rfl | exact P l bM | exact P l.s bM,hN:=λ i j=>by fin_cases j;exact C.k4.2.1 i;exact C.k4.2.2.1 i;exact C.k4.2.2.2 i;exact C.k4.1 i,kP:=by decide,lr:=by decide,gH:=[(9,5),(9,6),(9,7),(9,8)],kJ:=by decide}
  have q:R.H.maxDegree<=4:=R.jv C.J (λ bi=>by fin_cases bi<;>exact bF (eO R _ (d:=1) (by dsimp[R];decide)) (by first | exact eX R 2 C.kk.s | exact eX R 3 C.eJ.symm | exact eX R 4 C.kj.s | exact eX R 1 C.kM.symm)) (λ k=>by fin_cases k;exact kA R 0 (d:=4) (by dsimp[R];decide))
  obtain⟨a8,p,a7⟩:=t R.W R.H R.jr q;have u:∀i:aN,R.bB.A (R.v 9) (R.vH ⟨5+i.1,aE⟩):=λ i=>eY R (by dsimp[R];fin_cases i<;>decide) _ _
  have f:∀i j:aN,(l:i≠j:=by decide)->a8 s(R.v 9,R.vH ⟨5+i.1,aE⟩)≠a8 s(R.v 9,R.vH ⟨5+j.1,aE⟩):=λ i j l=>p _ _ _ (R.dB (u i)) (R.dB (u j)) (iF R (by dsimp;omega) (by dsimp;omega) (λ h=>l (aT (mT h))))
  obtain⟨σ,a5,a4,a6,a9⟩:=j6 (f 0 1) (f 0 2) (f 0 3) (f 1 2) (f 1 3) (f 2 3) (x:=0) (y:=1) (z:=2) (w:=3) D D D D D D;let sp:bJ:=⟨5,4,1,lV++[(2,5,0),(3,6,1),(4,7,2),(1,8,3)],[(9,5,0),(9,6,1),(9,7,2),(9,8,3)],[],[]⟩;exact R.je sp rfl rfl rfl D (lc R (by dsimp[R];decide)) (cT σ p) (fN σ p a7) (C.lB R sp 0 1 2 3 D D D D rfl (by simp[aL.L,R]) (by simp[aL.L,R]) (by simp[aL.L,R]) (by simp[aL.L,R]) rfl) (λ ed hed _ _=>by simp only[sp,dW,fU,fH]at hed;rcases hed with rfl|rfl|rfl|rfl;exact⟨u 0,a5⟩;exact⟨u 1,a4⟩;exact⟨u 2,a6⟩;exact⟨u 3,a9⟩)
   (λ _ h=>nomatch h) (λ _ h=>nomatch h)}
lemma rl{G:Z V}[aB G.A](ao:G.Connected)(J:∀w,G.degree w=4)(av:7<=Fintype.card V)(q:gV (Fintype.card V)){v v0 v1 v2 v3:V}(am:v0≠v1)(aa:v0≠v2)(ak:v0≠v3)(an:v1≠v2)(a7:v1≠v3)(al:v2≠v3)(ah:G.A v v0)(ag:G.A v v1)(ae:G.A v v2)(af:G.A v v3)(ad:G.A v0 v1)(a9:G.A v1 v2)(ab:G.A v2 v3)(a5:G.A v3 v0)(ar:¬ G.A v1 v3)(aq:¬ G.A v2 v0):∃c:Y V->B,aD G c/\bA G c:=by
 have u:=G._a ah;have t:=G._a ag;have x:=G._a ae;have r:=G._a af;obtain⟨k,_,_,_,a8,jg⟩:=iD (J v0) ah.s ad a5.s t r a7;obtain⟨o,_,_,_,a4,eL⟩:=iD (J v1) ag.s ad.s a9 u x aa;obtain⟨z,_,_,_,a6,fS⟩:=iD (J v2) ae.s a9.s ab t r a7;obtain⟨p,_,_,_,ac,jf⟩:=iD (J v3) af.s ab.s a5 x u aa.s;let C:cO G:=⟨v,v0,v1,v2,v3,k,o,z,p,J,am,aa,ak,an,a7,al,ah,ag,ae,af,ad,a9,ab,a5,ar,aq,a8,a4,a6,ac,jg,eL,fS,jf⟩;by_cases g:o=z
 {
  by_cases i:z=p
  {
   by_cases f:k=o
   {
    exfalso;have y:=lK (J k) am aa ak an a7 al a8.s (f▸a4.s) ((f.t g)▸a6.s) ((f.t (g.t i))▸ac.s);have aw:=lK (J v) am aa ak an a7 al ah ag ae af;let d:aA V:={v,v0,v1,v2,v3,k};have ax:=pU ao ⟨v,(by simp[d]:v∈d)⟩ λ a ha b au=>by have j:=(G.aK a b).r au;simp only[d,aV,aO]at ha ⊢;rcases ha with rfl|rfl|rfl|rfl|rfl|rfl;{rw[aw]at j;simp only[aV,aO]at j;tauto};{rw[jg]at j;simp only[aV,aO]at j;tauto};{rw[eL]at j;simp only[aV,aO]at j;rw[<-f]at j;tauto};{rw[fS]at j;simp only[aV,aO]at j;rw[<-g,<-f]at j;tauto};{rw[jf]at j;simp only[aV,aO]at j;rw[<-i,<-g,<-f]at j;tauto};{rw[y]at j;simp only[aV,aO]at j;tauto}
    have ay:d.card<=6:=bF (jp _ _) (lq (bF (jp _ _) (lq (bF (jp _ _) (lq (bF (jp _ _) (lq jl)))))));omega}
   {exact j5 q C (O ⟨g,i,f⟩)}};{
   by_cases f:k=o;{exact j5 q C.iY.iY.iY (O ⟨f,g,λ h=>i (g.s.t (f.s.t h.s))⟩)};{
    by_cases aj:k=p;{exact j5 q C (I (O ⟨g,aj,f⟩))};{exact j5 q C (I (I (O ⟨g,λ h=>i (g.s.t h.s),f,aj⟩)))}}}};{
  by_cases i:z=p
  {
   by_cases l:p=k;{exact j5 q C.iY (O ⟨i,l,g⟩)};{
    by_cases ai:o=k;{exact j5 q C.iY (I (O ⟨i,ai,g⟩))};{exact j5 q C.iY (I (I (O ⟨i,λ h=>l (i.s.t h.s),g,ai⟩)))}}};{
   by_cases l:p=k
   {
    by_cases f:k=o;{exact j5 q C.iY.iY (O ⟨l,f,i⟩)};{exact j5 q C.iY.iY (I (I (O ⟨l,λ h=>f (l.s.t h.s),i,λ h=>g h.s⟩)))}};{
    by_cases f:k=o;{exact j5 q C.iY.iY.iY (I (I (O ⟨f,λ h=>g (f.s.t h.s),l,Ne.s i⟩)))};{
     by_cases s:o=p
     {
      by_cases m:k=z;{exact j5 q C (I (I (I (O ⟨s,m,f⟩))))};{exact j5 q C (I (I (I (I (O ⟨s,Ne.s g,f,m⟩)))))}};{
      by_cases m:k=z;{exact j5 q C.iY (I (I (I (I (O ⟨m.s,Ne.s i,g,s⟩)))))};{exact j5 q C (I (I (I (I (I ⟨f,m,λ h=>l h.s,g,s,i⟩)))))}}}}}}
lemma rq{G:Z V}[aB G.A](f:G.Connected)(J:∀w,G.degree w=4)(i:7<=Fintype.card V)(ih:gV (Fintype.card V)){v:V}(ab:nl G v):∃c:Y V->B,aD G c/\bA G c:=by
 obtain⟨v0,v1,v2,v3,y,a5,u,z,a4,x,t,s,q,r,m,k,l,j⟩:=ab;by_cases o:G.A v1 v3
 {
  by_cases g:G.A v2 v0
  {
   exfalso;let d:aA V:={v,v0,v1,v2,v3};have a7:d.card=5:=(by rw[gX (by simp[G._a t,G._a s,G._a q,G._a r]),gX (by simp[y,a5,u]),gX (by simp[z,a4]),eD x]);have p:∀a∈d,G.neighborFinset a=d.erase a:=λ a ha=>
    (cU (λ b hb=>by
     obtain⟨a9,a6⟩:=bG.l hb;simp only[d,aV,aO]at ha a6;rw[G.mem_neighborFinset];rcases ha with rfl|rfl|rfl|rfl|rfl<;>rcases a6 with rfl|rfl|rfl|rfl|rfl<;>
      first | exact P rfl a9 | assumption | exact t.s | exact s.s | exact q.s | exact r.s | exact m.s | exact k.s | exact l.s | exact j.s | exact o.s | exact g.s)
     (by rw[aR,J a,jU ha,a7])).s
   have a8:=pU f ⟨v,Finset.mem_insert_self v _⟩ λ a ha b aa=>(bG.l (p a ha▸(G.aK a b).r aa)).2;rw[a7]at a8;omega}
  {exact q8 f J i ih y a5 u z a4 x t s q r m k l j o g}};{
  by_cases g:G.A v2 v0;{exact q8 f J i ih z a4 y.s x a5.s u.s s q r t k l j m g (λ h=>o h.s)};{exact rl f J i ih y a5 u z a4 x t s q r m k l j o g}}
end Cases12
end H1Proof
namespace H1Proof
section Case2
variable {V:Type} [cL V] [bW V]
lemma kq{G:Z V}[aB G.A]{nI nB nN:Nat}(R:aL G nI nB nN)(J:∀w,G.degree w=4){cH:Y R.W->B}(bE:aD R.H cH)(a:Fin nB)(b:2<=R.aX.degree (R.aH a)):(F R.Q (cQ R cH) (R.aH a)).card<=2:=by rw[jj R bE a];have:=iZ R.fJ R.gJ (R.aH a);have:=J (R.aH a);omega
lemma rC{G:Z V}[aB G.A](J:∀w,G.degree w=4)(ih:gV (Fintype.card V)){v v0 v1 v2 v3:V}(bs:v0≠v1)(bt:v0≠v2)(bp:v0≠v3)(b7:v1≠v2)(b8:v1≠v3)(br:v2≠v3)(aj:G.A v v0)(bb:G.A v v1)(an:G.A v v2)(am:G.A v v3)(ab:G.A v0 v1)(au:G.A v1 v2)(ag:G.A v2 v3)(b4:G.A v1 v3)(ak:¬ G.A v2 v0)(av:¬ G.A v3 v0):∃c:Y V->B,aD G c/\bA G c:=by
 have bq:=aj.ne;have ax:=bb.ne;have ba:=an.ne;have b9:=am.ne;obtain⟨a5,bk,bf,bl,r,_⟩:=iD (J v2) an.s au.s ag ax b9 b8;obtain⟨ac,bn,bo,bj,t,_⟩:=iD (J v3) am.s b4.s ag.s ax ba b7;have bm:=r.ne.s;have af:a5≠v0:=λ h=>ak (h▸r);have bg:=t.ne.s;have bh:ac≠v0:=λ h=>av (h▸t);let aG:aN->V | 0=>v | 1=>v1 | 2=>v2 | 3=>v3;have eS:gT aG:=λ i j f=>by fin_cases i<;>fin_cases j<;>simp[aG]at f<;>first | rfl | exact P f bM | exact P f.s bM
 have lB:∀{nB:Nat}(R:aL G 4 nB 1)(s:bJ)(b2 b3:Nat)(al:4<4+nB)(b0:4+b2<4+nB)(ao:4+b3<4+nB),
     R.aG=aG->R.L ⟨4,al⟩=v0->R.L ⟨4+b2,b0⟩=a5->R.L ⟨4+b3,ao⟩=ac->
     jz [(0,1),(0,2),(0,3),(1,2),(2,3),(1,3),(0,4),(1,4),(2,4+b2),(3,4+b3)] s.bK=true->
     ∀u w,R.aX.A u w↔∃ed∈s.bK,∃(h1:ed.1<4+nB)(h2:ed.2.1<4+nB),
      (u=R.L ⟨ed.1,h1⟩/\w=R.L ⟨ed.2.1,h2⟩)\/(u=R.L ⟨ed.2.1,h2⟩/\w=R.L ⟨ed.1,h1⟩):=by
   intro nB R s b2 b3 al b0 ao b5 bc bd b6 ai;refine k6 (kp R J [(0,1),(0,2),(0,3),(1,2),(2,3),(1,3),(0,4),(1,4),(2,4+b2),(3,4+b3)] (λ p hp=>by simp at hp;rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl<;>exact⟨aE,aE,aE⟩) (λ i=>by fin_cases i<;>simp<;>grind)
     (λ p hp _ _=>by simp at hp;rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl<;>
      (dsimp only;(try rw[bc]);(try rw[bd]);(try rw[b6]);simp[aL.L,b5,aG];first | assumption | exact ab.s))) ai
 by_cases ae:a5=ac
 {
  let aH:Fin 2->V|0=>v0|1=>a5;let R:aL G 4 2 1:=⟨aG,aH,eS,
    by intro i j f;fin_cases i<;>fin_cases j<;>simp[aH]at f<;>first | rfl | exact P f.s af | exact P f af,
    by intro i j f;fin_cases i<;>fin_cases j<;>simp[aG,aH]at f<;>first | exact P f bM | exact P f.s bM,D,D,[(6,5),(6,4)],D⟩
  have m:2<=R.aX.degree (R.aH 0):=gM R (i:=0) (j:=1) D aj.s ab;have a9:2<=R.aX.degree (R.aH 1):=gM R (i:=2) (j:=3) D r.s (by change G.A a5 v3;rw[ae];exact t.s);have a4:R.H.maxDegree<=4:=R.jv J (λ bi=>by fin_cases bi<;>exact bF (eO R _ (d:=1) (by dsimp[R];decide)) (by first | exact bF (by decide:1<=2) m | exact bF (by decide:1<=2) a9)) (λ k=>by fin_cases k;exact kA R 0 (d:=4) (by dsimp[R];decide))
  obtain⟨o,g,aa⟩:=ih R.W R.H R.jr a4;have aq:=eY R (a:=6) (b:=5) (by dsimp[R];decide) D D;have ay:=eY R (a:=6) (b:=4) (by dsimp[R];decide) D D;have aw:=g _ _ _ (R.dB aq) (R.dB ay) (iF R D D D);set a:=o s(R.v 6,R.v 5);set b:=o s(R.v 6,R.v 4);set C0:=F R.Q (cQ R o) (R.aH 0);set C5:=F R.Q (cQ R o) (R.aH 1);have be:C0.card<=2:=kq R J g 0 m;have bu:C5.card<=2:=kq R J g 1 a9;obtain⟨c5,ad⟩:=ld (bF (jP C5 {a,b}) (by have:({a,b}:aA B).card<=2:=jl;omega));obtain⟨c6,l⟩:=ld (bF (jp c5 (C0∪{a,b})) (by have:=jP C0 {a,b};have:({a,b}:aA B).card<=2:=jl;omega));simp only[aV,ke,aO,hZ]at ad l;obtain⟨σ,a8,a7,ar,a6⟩:=j6 aw (Ne.s ad.2.1) (Ne.s l.2.2.1) (Ne.s ad.2.2) (Ne.s l.2.2.2) (Ne.s l.1) (x:=0) (y:=1) (z:=4) (w:=5) D D D D D D
  refine R.je ⟨4,2,1,[(1,2,0),(2,3,1),(0,3,4),(0,1,3),(0,2,2),(1,3,5),(3,5,0),(1,4,1),(2,5,4),(0,4,5)],[(6,5,0),(6,4,1)],[(1,4),(0,5)],[]⟩
    rfl rfl rfl rfl (lc R (by dsimp[R];decide)) (cT σ g) (fN σ g aa)
    (lB R _ 1 1 D D D rfl (by simp[aL.L,R,aH]) (by simp[aL.L,R,aH]) (by simp[aL.L,R,aH,ae]) rfl)
    (λ ed hed _ _=>by simp at hed;rcases hed with rfl|rfl;exact⟨aq,a8⟩;exact⟨ay,a7⟩)
    (λ q hq _=>by simp at hq;rw[iE];rcases hq with rfl|rfl;exact fF σ ar ad.1;exact fF σ a6 l.2.1)
    (λ _ h=>nomatch h)};{
  let aH:fB->V|0=>v0|1=>a5|2=>ac;let R:aL G 4 3 1:=⟨aG,aH,eS,
    by intro i j f;fin_cases i<;>fin_cases j<;>simp[aH]at f<;>first | rfl | exact P f bM | exact P f.s bM,
    by intro i j f;fin_cases i<;>fin_cases j<;>simp[aG,aH]at f<;>first | exact P f bM | exact P f.s bM,D,D,[(7,4),(7,5),(7,6)],D⟩
  have m:2<=R.aX.degree (R.aH 0):=gM R (i:=0) (j:=1) D aj.s ab;have a4:R.H.maxDegree<=4:=R.jv J (λ bi=>by fin_cases bi;exact bF (eO R 0 (d:=1) (by dsimp[R];decide)) (bF (by decide:1<=2) m);exact bF (eO R 1 (d:=1) (by dsimp[R];decide)) (eX R 2 r.s);exact bF (eO R 2 (d:=1) (by dsimp[R];decide)) (eX R 3 t.s)) (λ k=>by fin_cases k;exact kA R 0 (d:=4) (by dsimp[R];decide))
  obtain⟨o,g,aa⟩:=ih R.W R.H R.jr a4;have he:∀i:fB,R.bB.A (R.v 7) (R.vH ⟨4+i.1,aE⟩):=λ i=>eY R (by dsimp[R];fin_cases i<;>decide) _ _
  have ah:∀i j:fB,(f:i≠j:=by decide)->o s(R.v 7,R.vH ⟨4+i.1,aE⟩)≠o s(R.v 7,R.vH ⟨4+j.1,aE⟩):=λ i j f=>g _ _ _ (R.dB (he i)) (R.dB (he j)) (iF R (by dsimp;omega) (by dsimp;omega) (λ h=>f (aT (mT h))))
  set a:=o s(R.v 7,R.v 4);set b:=o s(R.v 7,R.v 5);set d:=o s(R.v 7,R.v 6);set C0:=F R.Q (cQ R o) (R.aH 0);have be:C0.card<=2:=kq R J g 0 m;obtain⟨c6,l⟩:=ld (bF (jP C0 {a,b,d}) (by
    have:=jp a ({b,d}:aA B);have:({b,d}:aA B).card<=2:=jl;omega))
  simp only[ke,aV,aO,hZ]at l;obtain⟨σ,a8,a7,az,a6⟩:=j6 (ah 0 1) (ah 0 2) (Ne.s l.2.1) (ah 1 2) (Ne.s l.2.2.1) (Ne.s l.2.2.2) (x:=1) (y:=4) (z:=0) (w:=5) D D D D D D
  refine R.je ⟨4,3,1,[(1,2,0),(2,3,1),(0,3,4),(0,1,3),(0,2,2),(1,3,5),(3,6,0),(1,4,1),(2,5,4),(0,4,5)],[(7,4,1),(7,5,4),(7,6,0)],[(0,5)],[]⟩
    rfl rfl rfl rfl (lc R (by dsimp[R];decide)) (cT σ g) (fN σ g aa)
    (lB R _ 1 2 D D D rfl (by simp[aL.L,R,aH]) (by simp[aL.L,R,aH]) (by simp[aL.L,R,aH]) rfl)
    (λ ed hed _ _=>by simp at hed;rcases hed with rfl|rfl|rfl;exact⟨he 0,a8⟩;exact⟨he 1,a7⟩;exact⟨he 2,az⟩)
    (λ q hq _=>by simp at hq;subst hq;rw[iE];exact fF σ a6 l.1)
    (λ _ h=>nomatch h)}
lemma s7{G:Z V}[aB G.A](J:∀w,G.degree w=4)(ih:gV (Fintype.card V))(ar:∀w,¬ nl G w){v v0 v1 v2 v3 v5:V}(ch:v0≠v1)(c8:v0≠v2)(cj:v0≠v3)(ci:v1≠v2)(cc:v1≠v3)(cg:v2≠v3)(bh:G.A v v0)(bj:G.A v v1)(bf:G.A v v2)(bd:G.A v v3)(b4:G.A v0 v1)(bb:G.A v1 v2)(bc:G.A v2 v3)(bp:¬ G.A v1 v3)(ce:¬ G.A v2 v0)(t:G.A v1 v5)(a5:G.A v2 v5)(eL:G.neighborFinset v1={v,v0,v2,v5})(fS:G.neighborFinset v2={v,v1,v3,v5}):∃c:Y V->B,aD G c/\bA G c:=by
 have c6:=bh.ne;have bx:=bj.ne;have c9:=bf.ne;have c7:=bd.ne;have ai:=nh (by rw[<-eL,aR,J v1]);simp only[aV,aO,hZ]at ai;have bn:=ai.1;have cb:=ai.2.1;have bv:=t.ne.s;have bz:=a5.ne.s;have bu:v5≠v3:=λ h=>bp (h▸t);have b7:¬ G.A v5 v3:=λ h=>ar v2 ⟨v,v1,v5,v3,bx,Ne.s bn,c7,bv.s,cc,bu,bf.s,bb.s,a5,bc,bj,t,h,bd.s⟩;have b9:¬ G.A v5 v0:=λ h=>ar v1 ⟨v,v0,v5,v2,c6,Ne.s bn,c9,Ne.s cb,c8,bz,bj.s,b4.s,t,bb,bh,h.s,a5.s,bf.s⟩;let aG:fB->V|0=>v|1=>v1|2=>v2;let aH:fB->V|0=>v0|1=>v3|2=>v5;let R:aL G 3 3 0:=⟨aG,aH,
   by intro i j m;fin_cases i<;>fin_cases j<;>simp[aG]at m<;>first | rfl | exact P m bM | exact P m.s bM,
   by intro i j m;fin_cases i<;>fin_cases j<;>simp[aH]at m<;>first | rfl | exact P m bM | exact P m.s bM,
   by intro i j m;fin_cases i<;>fin_cases j<;>simp[aG,aH]at m<;>first | exact P m bM | exact P m.s bM,D,D,[(5,4),(5,3)],D⟩
 have al:2<=R.aX.degree (R.aH 0):=gM R (i:=0) (j:=1) D bh.s b4;have az:2<=R.aX.degree (R.aH 1):=gM R (i:=0) (j:=2) D bd.s bc.s;have bg:2<=R.aX.degree (R.aH 2):=gM R (i:=1) (j:=2) D t.s a5.s;have bk:R.H.maxDegree<=4:=R.jv J (λ bi=>by fin_cases bi;exact bF (eO R 0 (d:=1) (by dsimp[R];decide)) (bF (by decide:1<=2) al);exact bF (eO R 1 (d:=1) (by dsimp[R];decide)) (bF (by decide:1<=2) az);exact bF (eO R 2 (d:=2) (by dsimp[R];decide)) bg) (λ k=>kH k)
 have dI:∀u w,R.Q.A u w->¬ R.bB.A (R.ι u) (R.ι w):=λ u w huw ⟨p,hp,_,_,hc⟩=>by
   have bm:R.ι u=Sum.inl ⟨u,huw.2.1⟩:=(by rw[aL.ι,cF huw.2.1]);have bs:R.ι w=Sum.inl ⟨w,huw.2.2⟩:=(by rw[aL.ι,cF huw.2.2]);simp only[R,dW,fU,fH]at hp;rcases hp with rfl|rfl<;>rcases hc with⟨ha,hb⟩|⟨ha,hb⟩<;>simp[aL.vH,aL.eE,R,aH]at ha hb<;>
     (have h1:=aU Subtype.val (fV (bm.s.t ha));have h2:=aU Subtype.val (fV (bs.s.t hb));dsimp only at h1 h2;
      first | exact b7 (h1▸h2▸huw.1) | exact b7 (h2▸h1▸huw.1.s) | exact b9 (h1▸h2▸huw.1) | exact b9 (h2▸h1▸huw.1.s))
 have fI:=kp R J [(0,1),(0,2),(1,2),(0,3),(0,4),(1,3),(1,5),(2,4),(2,5)] (hE_adj:=
   λ p hp _ _=>by simp at hp;rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl<;>simp only[aL.L,R,aG,aH]<;>first | assumption | exact b4.s)
 obtain⟨cd,ay,bq⟩:=ih R.W R.H R.jr bk;have aj:=eY R (a:=5) (b:=4) (by dsimp[R];decide) D D;have aq:=eY R (a:=5) (b:=3) (by dsimp[R];decide) D D;obtain⟨a4,ae,a7⟩:=ov (ay _ _ _ (R.dB aq) (R.dB aj) (iF R D D D)) (by decide:(0:B)≠1);let bt:=bP a4 cd;have o:=cT a4 ay;have ba:=fN a4 ay bq;set C0:=F R.Q (cQ R bt) (R.aH 0);set C3:=F R.Q (cQ R bt) (R.aH 1);have ck:C0.card<=2:=kq R J o 0 al;have cl:C3.card<=2:=kq R J o 1 az;by_cases ab:∃c3∈({2,3,4,5}:aA B),c3∉C0∪C3
 {
  obtain⟨c3,ad,l⟩:=ab;simp only[ke,hZ]at l;have ax:c3≠0:=λ h=>by subst h;simp at ad
  have av:c3≠1:=λ h=>by subst h;simp at ad
  obtain⟨c4,ca⟩:=dF.l (by
    have:=cR (mI (s₁:=({2,3,4,5}:aA B)) (s₂:=insert c3 C0));have:=jp c3 C0;have:({2,3,4,5}:aA B).card=4:=D;have:=mQ ({2,3,4,5}:aA B) (insert c3 C0);omega:0<(({2,3,4,5}:aA B) \ insert c3 C0).card)
  obtain⟨a8,g⟩:=bZ.l ca;simp only[aV,hZ]at g;have ah:c4≠0:=λ h=>by subst h;simp at a8
  have au:c4≠1:=λ h=>by subst h;simp at a8
  obtain⟨f,ag,a9,b8,br⟩:=j6 (by decide:(0:B)≠1) ax.s ah.s av.s au.s (Ne.s g.1) (x:=0) (y:=1) (z:=2) (w:=3) D D D D D D
  refine R.je ⟨3,3,0,[(1,2,3),(0,1,4),(0,2,5),(1,5,0),(0,3,0),(2,5,1),(0,4,1),(1,3,2),(2,4,2)],[(5,4,1),(5,3,0)],[(0,2),(1,2),(0,3)],[]⟩
    rfl rfl rfl rfl dI (cT f o) (fN f o ba) (k6 fI rfl)
    (λ ed hed _ _=>by simp at hed;rcases hed with rfl|rfl;exact⟨aj,by change f (a4 _)=1;rw[a7,a9]⟩;exact⟨aq,by change f (a4 _)=0;rw[ae,ag]⟩)
    (λ q hq _=>by simp at hq;rw[iE];rcases hq with rfl|rfl|rfl;exact fF f b8 l.1;exact fF f b8 l.2;exact fF f br g.2)
    (λ _ h=>nomatch h)};{
  push Not at ab;have cf:4<=(C0∪C3).card:=bF (by decide:4<=({2,3,4,5}:aA B).card) (cR ab);have hu:=jP C0 C3;have hi:=nD C0 C3;have bw:C0∪C3={2,3,4,5}:=(cU ab (by have:({2,3,4,5}:aA B).card=4:=D;omega)).s;have r:Disjoint C0 C3:=by rw[Finset.disjoint_iff_inter_eq_empty,<-li];omega
  obtain⟨a0,b0,bo,aw⟩:=jC.l (by omega:C0.card=2);obtain⟨a3,b3,bl,an⟩:=jC.l (by omega:C3.card=2);have s:∀x∈C0∪C3,x≠0/\x≠1:=λ x hx=>by rw[bw]at hx;exact⟨λ h=>by subst h;simp at hx,λ h=>by subst h;simp at hx⟩
  have a6:a0∈C0:=by rw[aw];simp
  have ac:b0∈C0:=by rw[aw];simp
  have af:a3∈C3:=by rw[an];simp
  have aa:b3∈C3:=by rw[an];simp
  obtain⟨f,ag,a9,am,ao,ak⟩:=qj (by decide:(0:B)≠1) (s a0 (iJ _ a6)).1.s (s b0 (iJ _ ac)).1.s (s a3 (gA _ af)).1.s (s a0 (iJ _ a6)).2.s (s b0 (iJ _ ac)).2.s (s a3 (gA _ af)).2.s
    bo (λ h=>kF.l r a6 (h▸af)) (λ h=>kF.l r ac (h▸af))
    (x:=0) (y:=1) (z:=2) (w:=3) (u:=4) D D D D D D D D D D
  have be:f b3=5:=by have h0:f b3≠0:=λ h=>(s b3 (gA _ aa)).1 (f.i (h.t ag.s));have h1:f b3≠1:=λ h=>(s b3 (gA _ aa)).2 (f.i (h.t a9.s));have h2:f b3≠2:=λ h=>kF.l r a6 (f.i (am.t h.s)▸aa);have h3:f b3≠3:=λ h=>kF.l r ac (f.i (ao.t h.s)▸aa);have h4:f b3≠4:=λ h=>bl (f.i (ak.t h.s));generalize f b3=z at h0 h1 h2 h3 h4;fin_cases z<;>first | rfl | exact P rfl h0 | exact P rfl h1 | exact P rfl h2 | exact P rfl h3 | exact P rfl h4
  have b6:C0.image f={2,3}:=by rw[aw,nP,nQ,am,ao]
  have b5:C3.image f={4,5}:=by rw[an,nP,nQ,ak,be]
  refine R.je ⟨3,3,0,[(0,2,5),(1,2,2),(0,1,4),(1,5,0),(0,3,0),(2,5,1),(0,4,1),(1,3,5),(2,4,3)],[(5,4,1),(5,3,0)],[(0,1),(0,4),(0,5),(1,0),(1,2),(1,3)],[]⟩
    rfl rfl rfl rfl dI (cT f o) (fN f o ba) (k6 fI rfl)
    (λ ed hed _ _=>by simp at hed;rcases hed with rfl|rfl;exact⟨aj,by change f (a4 _)=1;rw[a7,a9]⟩;exact⟨aq,by change f (a4 _)=0;rw[ae,ag]⟩)
    (λ q hq _=>by simp at hq;rw[iE];rcases hq with rfl | rfl | rfl | rfl | rfl | rfl<;>first | (rw[b6];decide) | (rw[b5];decide))
    (λ _ h=>nomatch h)}
abbrev kb:bH (Nat × Nat):=[(0,1),(0,2),(1,2),(0,3),(0,4),(1,3),(1,5),(2,4),(2,6)]
set_option maxHeartbeats 600000 in
lemma lU{G:Z V}[aB G.A](J:∀w,G.degree w=4)(R:aL G 3 4 1)(f:R.gH=[(7,3),(7,4),(4,3),(7,5),(7,6)])(dI:∀u w,R.Q.A u w->¬ R.bB.A (R.ι u) (R.ι w))(fI:∀u w,R.aX.A u w↔∃p∈kb,∃(h1:p.1<7)(h2:p.2<7),(u=R.L ⟨p.1,h1⟩/\w=R.L ⟨p.2,h2⟩)\/(u=R.L ⟨p.2,h2⟩/\w=R.L ⟨p.1,h1⟩))(aa:2<=R.aX.degree (R.aH 0))(ac:2<=R.aX.degree (R.aH 1))(cH:Y R.W->B)(bE:aD R.H cH)(dO:bA R.H cH)(a8:cH s(R.v 7,R.v 3)=0)(a4:cH s(R.v 7,R.v 4)=1)(ab:cH s(R.v 4,R.v 3)=2)(m:(cH s(R.v 7,R.v 5)=2/\cH s(R.v 7,R.v 6)=3)\/(cH s(R.v 7,R.v 5)=3/\cH s(R.v 7,R.v 6)=4/\((3:B)∉F R.Q (cQ R cH) (R.aH 0)\/(3:B)∉F R.Q (cQ R cH) (R.aH 1)\/(F R.Q (cQ R cH) (R.aH 0)={3,4}/\F R.Q (cQ R cH) (R.aH 1)={3,4})))):∃c:Y V->B,aD G c/\bA G c:=by
 have ag:=eY R (a:=7) (b:=3) (by rw[f];decide) D D;have al:=eY R (a:=7) (b:=4) (by rw[f];decide) D D;have ai:=eY R (a:=4) (b:=3) (by rw[f];decide) D D;have ak:=eY R (a:=7) (b:=5) (by rw[f];decide) D D;have ah:=eY R (a:=7) (b:=6) (by rw[f];decide) D D;have ap:∀(c0:Y R.W->B),aD R.H c0->bA R.H c0->
     ∀(a5 a6:B),c0 s(R.v 7,R.v 3)=0->c0 s(R.v 7,R.v 4)=1->
     c0 s(R.v 4,R.v 3)=2->c0 s(R.v 7,R.v 5)=a5->c0 s(R.v 7,R.v 6)=a6->
     ∀(cs:bH B)(m0 t:Nat),
     (⟨3,4,1,jk kb cs,[(7,3,0),(7,4,1),(4,3,2),(7,5,a5),(7,6,a6)],kC [m0,t,63,63],[]⟩:bJ).check=true->
     jz kb (jk kb cs)=true->
     (∀c:B,(m0 >>> c.1)&&&1==0->c∉F R.Q (cQ R c0) (R.aH 0))->
     (∀c:B,(t >>> c.1)&&&1==0->c∉F R.Q (cQ R c0) (R.aH 1))->
     ∃c:Y V->B,aD G c/\bA G c:=λ c0 ax ao a5 a6 av aw aq an au cs m0 t ae hs ad z=>
   R.je _ rfl rfl rfl ae dI ax ao (k6 fI hs) (λ ed hed _ _=>by simp at hed;rcases hed with rfl|rfl|rfl|rfl|rfl;exact⟨ag,av⟩;exact⟨al,aw⟩;exact⟨ai,aq⟩;exact⟨ak,an⟩;exact⟨ah,au⟩) (nq [m0,t,63,63] rfl (C:=λ j=>F R.Q (cQ R c0) (R.aH j)) λ i=>by fin_cases i;exact ad;exact z;exact hR;exact hR) (λ _ h=>nomatch h)
 set C0:=F R.Q (cQ R cH) (R.aH 0);set C3:=F R.Q (cQ R cH) (R.aH 1);have ay:C0.card<=2:=kq R J bE 0 aa;have az:C3.card<=2:=kq R J bE 1 ac;rcases m with⟨r,x⟩|⟨r,x,a9⟩
 {
  have af:=ap cH bE dO 2 3 a8 a4 ab r x;have y:∀(cs:bH B)(m0 t:Nat),(⟨3,4,1,jk kb cs,[(7,3,0),(7,4,1),(4,3,2),(7,5,2),(7,6,3)],kC [m0,t,63,63],[]⟩:bJ).check=true->
      jz kb (jk kb cs)=true->
      (∀c:B,(m0 >>> c.1)&&&1==0->c∉C0.image (aM (4:B) 5))->
      (∀c:B,(t >>> c.1)&&&1==0->c∉C3.image (aM (4:B) 5))->
      ∃c:Y V->B,aD G c/\bA G c:=λ cs m0 t ae hs ad z=>
    ap (bP (aM 4 5) cH) (cT _ bE) (fN _ bE dO) 2 3 (by change aM (4:B) 5 _=0;rw[a8];decide) (by change aM (4:B) 5 _=1;rw[a4];decide) (by change aM (4:B) 5 _=2;rw[ab];decide) (by change aM (4:B) 5 _=2;rw[r];decide) (by change aM (4:B) 5 _=3;rw[x];decide) cs m0 t ae hs (λ c hc=>by rw[iE];exact ad c hc) (λ c hc=>by rw[iE];exact z c hc)
  by_cases k:(4:B)∉C3;{exact af [1,0,5,2,4,0,2,1,3] 63 47 rfl rfl hR (cI k)};by_cases o:(5:B)∉C3;{exact y [1,0,5,2,4,0,2,1,3] 63 47 rfl rfl hR (cI (a:=4) (fF (aM (4:B) 5) D o))};push Not at k o;have d:C3={4,5}:=lZ az k o;by_cases l:(3:B)∉C0;{exact af [4,5,0,0,1,3,2,2,3] 55 48 rfl rfl (cI l) (bS d)};by_cases g:(4:B)∉C0;{exact af [3,5,0,0,1,4,2,2,3] 47 48 rfl rfl (cI g) (bS d)};push Not at l g;have aj:(5:B)∉C0:=by rw[lZ ay l g];decide
  exact y [3,5,0,0,1,4,2,2,3] 47 48 rfl rfl (cI (a:=4) (fF (aM (4:B) 5) D aj)) (bS (show C3.image (aM (4:B) 5)={4,5} by rw[d];decide))};{
  have a7:=ap cH bE dO 3 4 a8 a4 ab r x;rcases a9 with ar|am|⟨q,d⟩;{exact a7 [5,3,0,0,2,2,3,1,4] 55 63 rfl rfl (cI ar) hR};{exact a7 [1,0,5,2,3,0,3,1,4] 63 55 rfl rfl hR (cI am)};{exact a7 [1,5,2,2,0,0,3,1,4] 24 24 rfl rfl (bS q) (bS d)}}
set_option maxHeartbeats 600000 in
lemma sn{G:Z V}[aB G.A](J:∀w,G.degree w=4)(ih:gV (Fintype.card V)){v v0 v1 v2 v3 v5 bb:V}(d7:v0≠v1)(da:v0≠v2)(dd:v0≠v3)(d8:v1≠v2)(de:v1≠v3)(d2:v2≠v3)(c6:G.A v v0)(ca:G.A v v1)(bx:G.A v v2)(b6:G.A v v3)(bw:G.A v0 v1)(bs:G.A v1 v2)(bv:G.A v2 v3)(ch:¬ G.A v1 v3)(cf:¬ G.A v2 v0)(bt:¬ G.A v3 v0)(al:G.A v1 v5)(ac:G.A v2 bb)(cv:v5≠bb)(eL:G.neighborFinset v1={v,v0,v2,v5})(fS:G.neighborFinset v2={v,v1,v3,bb}):∃c:Y V->B,aD G c/\bA G c:=by
 have d6:=c6.ne;have d4:=ca.ne;have db:=bx.ne;have d9:=b6.ne;have ao:=nh (by rw[<-eL,aR,J v1]);have av:=nh (by rw[<-fS,aR,J v2]);simp only[aV,aO,hZ]at ao av;have d3:=ao.1;have dc:=ao.2.1;have d1:=al.ne.s;have d5:=ao.2.2;have cz:v5≠v3:=λ h=>ch (h▸al);have ct:=av.1;have cx:bb≠v0:=λ h=>cf (h▸ac);have cy:=av.2.1;have cu:=ac.ne.s;have cw:=av.2.2;have bu:∀{a0 a1 a2 a3 a5 cd:V}(e0:G.A v a0)(e1:G.A v a1)(e2:G.A v a2)(e3:G.A v a3)(jG:G.A a0 a1)(n5:G.A a1 a2)(jZ:G.A a2 a3)(c7:¬ G.A a3 a0)(co:G.A a1 a5)(ck:G.A a2 cd)(R:aL G 3 4 1),
     R.aG=(λ | 0=>v | 1=>a1 | 2=>a2)->R.aH=(λ | 0=>a0 | 1=>a3 | 2=>a5 | 3=>cd)->
     R.gH=[(7,3),(7,4),(4,3),(7,5),(7,6)]->
     (∀u w,R.Q.A u w->¬ R.bB.A (R.ι u) (R.ι w))/\
     (∀u w,R.aX.A u w↔∃p∈kb,
       ∃(h1:p.1<7)(h2:p.2<7),(u=R.L ⟨p.1,h1⟩/\w=R.L ⟨p.2,h2⟩)\/(u=R.L ⟨p.2,h2⟩/\w=R.L ⟨p.1,h1⟩))/\
     2<=R.aX.degree (R.aH 0)/\2<=R.aX.degree (R.aH 1):=by
   intro a0 a1 a2 a3 a5 cd e0 e1 e2 e3 jG n5 jZ c7 co ck R bh an cm;refine⟨λ u w huw ⟨p,hp,_,_,hc⟩=>by
     have be:R.ι u=Sum.inl ⟨u,huw.2.1⟩:=(by rw[aL.ι,cF huw.2.1]);have bl:R.ι w=Sum.inl ⟨w,huw.2.2⟩:=(by rw[aL.ι,cF huw.2.2]);rw[cm]at hp;simp at hp;have cg:R.vH ⟨7,D⟩=Sum.inr 0:=(by simp[aL.vH]);have b6:R.vH ⟨3,D⟩=Sum.inl ⟨a0,λ i=>by have:=(R.hN i 0).s;rw[an]at this;exact this⟩:=by simp[aL.vH,aL.eE,an]
     have ci:R.vH ⟨4,D⟩=Sum.inl ⟨a3,λ i=>by have:=(R.hN i 1).s;rw[an]at this;exact this⟩:=by simp[aL.vH,aL.eE,an]
     rcases hp with rfl|rfl|rfl|rfl|rfl<;>rcases hc with⟨ha,hb⟩|⟨ha,hb⟩<;>dsimp only at ha hb<;>first
       | (rw[cg]at ha;exact l0 (be.s.t ha))
       | (rw[cg]at hb;exact l0 (bl.s.t hb))
       | (rw[ci]at ha;rw[b6]at hb;have h1:u=a3:=aU Subtype.val (fV (be.s.t ha));have h2:w=a0:=aU Subtype.val (fV (bl.s.t hb));exact c7 (h1▸h2▸huw.1))
       | (rw[b6]at ha;rw[ci]at hb;have h1:w=a3:=aU Subtype.val (fV (bl.s.t hb));have h2:u=a0:=aU Subtype.val (fV (be.s.t ha));exact c7 (h1▸h2▸huw.1.s)),
     kp R J kb (hE_adj:=λ p hp _ _=>by simp only[kb,dW,fU,fH]at hp;rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl<;>simp only[aL.L,bh,an]<;>first | assumption | exact jG.symm),
     by rw[an];exact gM R (i:=0) (j:=1) D (by rw[bh];exact e0.s) (by rw[bh];exact jG),
     by rw[an];exact gM R (i:=0) (j:=2) D (by rw[bh];exact e3.s) (by rw[bh];exact jZ.symm)⟩
 let aG:fB->V|0=>v|1=>v1|2=>v2;let aH:aN->V|0=>v0|1=>v3|2=>v5|3=>bb;let R:aL G 3 4 1:=⟨aG,aH,
   by intro i j l;fin_cases i<;>fin_cases j<;>simp[aG]at l<;>first | rfl | exact P l bM | exact P l.s bM,
   by intro i j l;fin_cases i<;>fin_cases j<;>simp[aH]at l<;>first | rfl | exact P l bM | exact P l.s bM,
   by intro i j l;fin_cases i<;>fin_cases j<;>simp[aG,aH]at l<;>first | exact P l bM | exact P l.s bM,D,D,[(7,3),(7,4),(4,3),(7,5),(7,6)],D⟩
 obtain⟨dI,fI,a4,a6⟩:=bu c6 ca bx b6 bw bs bv bt al ac R rfl rfl rfl;have cb:R.H.maxDegree<=4:=R.jv J (λ bi=>by fin_cases bi;exact bF (eO R 0 (d:=2) (by dsimp[R];decide)) a4;exact bF (eO R 1 (d:=2) (by dsimp[R];decide)) a6;exact bF (eO R 2 (d:=1) (by dsimp[R];decide)) (eX R 1 al.s);exact bF (eO R 3 (d:=1) (by dsimp[R];decide)) (eX R 2 ac.s)) (λ k=>by fin_cases k;exact kA R 0 (d:=4) (by dsimp[R];decide))
 obtain⟨m,aa,bk⟩:=ih R.W R.H R.jr cb;have bq:∀i:aN,R.bB.A (R.v 7) (R.vH ⟨3+i.1,aE⟩):=λ i=>eY R (by dsimp[R];fin_cases i<;>decide) _ _
 have br:=eY R (a:=4) (b:=3) (by dsimp[R];decide) D D;have ad:∀i j:aN,(l:i≠j:=by decide)->m s(R.v 7,R.vH ⟨3+i.1,aE⟩)≠m s(R.v 7,R.vH ⟨3+j.1,aE⟩):=λ i j l=>aa _ _ _ (R.dB (bq i)) (R.dB (bq j)) (iF R (by dsimp;omega) (by dsimp;omega) (λ h=>l (aT (mT h))))
 set bg:=m s(R.v 7,R.v 3);set bo:=m s(R.v 7,R.v 4);set bn:=m s(R.v 4,R.v 3);set b7:=m s(R.v 7,R.v 5);set b9:=m s(R.v 7,R.v 6);have aj:bg≠bo:=ad 0 1;have au:bg≠b7:=ad 0 2;have aq:bg≠b9:=ad 0 3;have ar:bo≠b7:=ad 1 2;have az:bo≠b9:=ad 1 3;have ag:b7≠b9:=ad 2 3;have ai:bg≠bn:=λ h=>aa _ _ _ (R.dB (bq 0).s) (R.dB br.s) (iF R D D D) (by rw[aJ];exact h.t (by rw[aJ];rfl));have ah:bo≠bn:=λ h=>aa _ _ _ (R.dB (bq 1).s) (R.dB br) (iF R D D D) (by rw[aJ];exact h);let ay:fB->V|0=>v|1=>v2|2=>v1;let b4:aN->V|0=>v3|1=>v0|2=>bb|3=>v5;let t:aL G 3 4 1:=⟨ay,b4,
   by intro i j l;fin_cases i<;>fin_cases j<;>simp[ay]at l<;>first | rfl | exact P l bM | exact P l.s bM,
   by intro i j l;fin_cases i<;>fin_cases j<;>simp[b4]at l<;>first | rfl | exact P l bM | exact P l.s bM,
   by intro i j l;fin_cases i<;>fin_cases j<;>simp[ay,b4]at l<;>first | exact P l bM | exact P l.s bM,D,D,[(7,3),(7,4),(4,3),(7,5),(7,6)],D⟩
 obtain⟨ae,ak,b5,ax⟩:=bu b6 bx ca c6 bv.s bs.s bw.s (λ h=>bt h.s) ac al t rfl rfl rfl;have q:∀x:V,(∀i:fB,x≠ay i)↔(∀i:fB,x≠aG i):=λ x=>
   ⟨λ h i=>by fin_cases i;exact h 0;exact h 2;exact h 1,λ h i=>by fin_cases i;exact h 0;exact h 2;exact h 1⟩
 let o:t.W ≃ R.W:=⟨λ | .inl ⟨x,hx⟩=>.inl ⟨x,(q x).l hx⟩ | .inr k=>.inr k,
   λ | .inl ⟨x,hx⟩=>.inl ⟨x,(q x).r hx⟩ | .inr k=>.inr k,
   λ x=>by cases x<;>rfl,λ x=>by cases x<;>rfl⟩
 have f:o (t.v 7)=R.v 7/\o (t.v 3)=R.v 4/\
     o (t.v 4)=R.v 3/\o (t.v 5)=R.v 6/\
     o (t.v 6)=R.v 5:=by
   refine⟨?_,?_,?_,?_,?_⟩<;>simp[o,aL.vH,aL.eE,t,R,b4,aH]
 have ab:∀x y:t.W,t.H.A x y↔R.H.A (o x) (o y):=λ x y=>by
   have bc:∀(R0:aL G 3 4 1),R0.gH=[(7,3),(7,4),(4,3),(7,5),(7,6)]->∀a b:R0.W,R0.bB.A a b↔
       s(a,b)=s(R0.v 7,R0.v 3)\/s(a,b)=s(R0.v 7,R0.v 4)\/
       s(a,b)=s(R0.v 4,R0.v 3)\/s(a,b)=s(R0.v 7,R0.v 5)\/
       s(a,b)=s(R0.v 7,R0.v 6):=λ R0 b8 a b=>by
     constructor
     {
      rintro⟨p,hp,h1,h2,hc⟩;rw[b8]at hp;simp at hp;have hs:s(a,b)=s(R0.vH ⟨p.1,h1⟩,R0.vH ⟨p.2,h2⟩):=bY.r hc;rcases hp with rfl|rfl|rfl|rfl|rfl;{exact O hs};{exact I (O hs)};{exact I (I (O hs))};{exact I (I (I (O hs)))};{exact I (I (I (I hs)))}};{
      rintro(h|h|h|h|h)<;>rw[bY]at h
      {exact⟨(7,3),by rw[b8];simp,D,D,h⟩};{exact⟨(7,4),by rw[b8];simp,D,D,h⟩};{exact⟨(4,3),by rw[b8];simp,D,D,h⟩};{exact⟨(7,5),by rw[b8];simp,D,D,h⟩};{exact⟨(7,6),by rw[b8];simp,D,D,h⟩}}
   have ba:t.bB.A x y↔R.bB.A (o x) (o y):=by
     rw[bc t rfl,bc R rfl];have inj:=nR o.i;have:=λ u v=>show s(x,y)=s(u,v)↔s(o x,o y)=s(o u,o v) from by rw[<-inj.eq_iff,iU,iU]
     simp only[this,f.1,f.2.1,f.2.2.1,f.2.2.2.1,f.2.2.2.2,aJ (a:=R.v 3)];tauto
   cases x<;>cases y<;>exact or_congr (by simp[o,aL.Q,t,R,q]) ba
 let am:Y t.W->B:=λ e=>m (e.map o);have af:aD t.H am:=λ a b d cr cl cn=>aa _ _ _ ((ab a b).l cr) ((ab a d).l cl) (λ h=>cn (o.i h));have bm:bA t.H am:=λ x p hp=>by
   let c9:t.H ≃g R.H:=⟨o,(ab _ _).s⟩;have:p.edges.map am=(p.map c9.toHom).edges.map m:=(by simp[nJ,nS,am,c9,nT]);rw[this];exact bk _ _ (hp.map c9.i)
 by_cases bj:b7=bn
 {
  obtain⟨σ,a9,a8,r,a7⟩:=j6 aj ai aq ah az (bj▸ag) (x:=0) (y:=1) (z:=2) (w:=3) D D D D D D
  exact lU J R rfl dI fI a4 a6 _ (cT σ aa) (fN σ aa bk)
    a9 a8 r (O ⟨by change σ b7=2;rw[bj,r],a7⟩)}
 by_cases bf:b9=bn
 {
  obtain⟨σ,a9,a8,r,a7⟩:=j6 aj.s ah ar ai au (bf▸ag.s) (x:=0) (y:=1) (z:=2) (w:=3) D D D D D D
  exact lU J t rfl ae ak b5 ax _ (cT σ af) (fN σ af bm) (by change σ (m s(o _,o _))=0;rw[f.1,f.2.1];exact a9) (by change σ (m s(o _,o _))=1;rw[f.1,f.2.2.1];exact a8) (by change σ (m s(o _,o _))=2;rw[f.2.2.1,f.2.1,aJ];exact r)
    (O ⟨by change σ (m s(o _,o _))=2;rw[f.1,f.2.2.2.1];change σ b9=2;rw[bf,r],
        by change σ (m s(o _,o _))=3;rw[f.1,f.2.2.2.2];exact a7⟩)}
 obtain⟨σ,a9,a8,r,a7,b0⟩:=qj aj ai au aq ah ar az (Ne.s bj) (Ne.s bf) ag (x:=0) (y:=1) (z:=2) (w:=3) (u:=4) D D D D D D D D D D
 let cH:=bP σ m;have bE:=cT σ aa;have dO:=fN σ aa bk;set C0:=F R.Q (cQ R cH) (R.aH 0);set C3:=F R.Q (cQ R cH) (R.aH 1);by_cases c8:(3:B)∉C0;{exact lU J R rfl dI fI a4 a6 cH bE dO a9 a8 r (I ⟨a7,b0,O c8⟩)};by_cases ce:(3:B)∉C3;{exact lU J R rfl dI fI a4 a6 cH bE dO a9 a8 r (I ⟨a7,b0,I (O ce)⟩)};push Not at c8 ce;let τ:bN B:=aM (0:B) 1*aM (3:B) 4;let bp:=bP (τ*σ) am;have aw:∀w:V,(4:B)∉F R.Q (cQ R cH) w->(3:B)∉F t.Q (cQ t bp) w:=by
   intro w cp hm;obtain⟨z,hz,cq⟩:=aF.l hm;have bz:R.Q.A w z:=⟨hz.1,(q w).l hz.2.1,(q z).l hz.2.2⟩;refine cp (aF.r ⟨z,bz,?_⟩);have cj:s(o (t.ι w),o (t.ι z))=s(R.ι w,R.ι z):=(by rw[aL.ι,cF hz.2.1,aL.ι,cF hz.2.2,aL.ι,cF bz.2.1,aL.ι,cF bz.2.2];rfl);exact τ.injective ((show τ (σ (m s(R.ι w,R.ι z)))=3 from by rw[<-cj];exact cq).t (by decide:(3:B)=τ 4))
 have b3:((3:B)∉F t.Q (cQ t bp) (t.aH 0)\/(3:B)∉F t.Q (cQ t bp) (t.aH 1))->∃c:Y V->B,aD G c/\bA G c:=λ h3=>
   lU J t rfl ae ak b5 ax bp (cT _ af) (fN _ af bm) (by change τ (σ (m s(o _,o _)))=0;rw[f.1,f.2.1];change τ (σ bo)=0;rw[a8];decide) (by change τ (σ (m s(o _,o _)))=1;rw[f.1,f.2.2.1];change τ (σ bg)=1;rw[a9];decide) (by change τ (σ (m s(o _,o _)))=2;rw[f.2.2.1,f.2.1,aJ];change τ (σ bn)=2;rw[r];decide)
     (I ⟨by change τ (σ (m s(o _,o _)))=3;rw[f.1,f.2.2.2.1];change τ (σ b9)=3;rw[b0];decide,
         by change τ (σ (m s(o _,o _)))=4;rw[f.1,f.2.2.2.2];change τ (σ b7)=4;rw[a7];decide,h3.e O (I ∘ O)⟩)
 by_cases cc:(4:B)∉C0;· exact b3 (I (aw v0 cc))
 by_cases bd:(4:B)∉C3;· exact b3 (O (aw v3 bd))
 push Not at cc bd;exact lU J R rfl dI fI a4 a6 cH bE dO a9 a8 r
   (I ⟨a7,b0,I (I ⟨lZ (kq R J bE 0 a4) c8 cc,
     lZ (kq R J bE 1 a6) ce bd⟩)⟩)
lemma sb{G:Z V}[aB G.A](J:∀w,G.degree w=4)(ih:gV (Fintype.card V))(s:∀w,¬ nl G w){v:V}(a6:lQ G v):∃c:Y V->B,aD G c/\bA G c:=by
 have x:∀{a0 a1 a2 a3:V},a0≠a1->a0≠a2->a0≠a3->a1≠a2->a1≠a3->a2≠a3->
     G.A v a0->G.A v a1->G.A v a2->G.A v a3->G.A a0 a1->G.A a1 a2->G.A a2 a3->
     ¬ G.A a2 a0->¬ G.A a3 a0->∃c:Y V->B,aD G c/\bA G c:=by
   intro a0 a1 a2 a3 p k m q j o l g f i d a b t r;by_cases y:G.A a1 a3;{exact rC J ih p k m q j o l g f i d a b y t r};{
    obtain⟨v5,_,_,_,a4,eL⟩:=iD (J a1) g.s d.s a l.ne f.ne k;obtain⟨a7,_,_,_,u,fS⟩:=iD (J a2) f.s a.s b g.ne i.ne j;by_cases a5:v5=a7;{subst a5;exact s7 J ih s p k m q j o l g f i d a b y t a4 u eL fS};{exact sn J ih p k m q j o l g f i d a b y t r a4 u a5 eL fS}}
 obtain⟨v0,v1,v2,v3,p,k,m,q,j,o,l,g,f,i,d,a,b⟩:=a6;have r:¬ G.A v3 v0:=λ h=>s v ⟨v0,v1,v2,v3,p,k,m,q,j,o,l,g,f,i,d,a,b,h⟩;by_cases z:G.A v2 v0
 {
  exact x o.s j.s m.s q.s k.s p.s i f g l b.s a.s d.s
    (λ h=>s v ⟨v1,v0,v2,v3,p.s,q,j,k,m,o,g,l,f,i,d.s,z.s,b,h.s⟩) (λ h=>r h.s)}
 {exact x p k m q j o l g f i d a b z r}
end Case2
end H1Proof
namespace H1Proof
section Case3
variable {V:Type} [cL V] [bW V]
abbrev kU:bH (Nat × Nat):=[(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4)]
abbrev la:bH (Nat × Nat):=[(0,1),(0,2),(0,3),(0,4),(1,2),(1,4),(1,5)]
lemma rO{G:Z V}[aB G.A](J:∀w,G.degree w=4)(ih:gV (Fintype.card V))(m:∀w,¬ lQ G w){v v0 v1 v2 v3:V}(az:v0≠v1)(b5:v0≠v2)(ax:v0≠v3)(aq:v1≠v2)(af:v1≠v3)(a9:v2≠v3)(al:G.A v v0)(a4:G.A v v1)(a6:G.A v v2)(t:G.A v v3)(f:G.A v1 v2)(o:G.A v2 v3)(q:G.A v1 v3)(an:¬ G.A v1 v0)(ac:¬ G.A v2 v0)(aj:¬ G.A v3 v0):∃c:Y V->B,aD G c/\bA G c:=by
 have ay:=al.ne;have aa:=a4.ne;have a7:=a6.ne;have u:=t.ne;obtain⟨v5,ah,ab,ae,l,_⟩:=iD (J v1) a4.s f q a7 u a9;obtain⟨v6,au,ar,av,b,_⟩:=iD (J v2) a6.s f.s o aa u af;obtain⟨v7,b9,b4,b8,g,_⟩:=iD (J v3) t.s q.s o.s aa a7 aq;have ba:=l.ne.s;have b0:=b.ne.s;have b7:=g.ne.s;have bb:v5≠v0:=λ h=>an (h▸l);have b6:v6≠v0:=λ h=>ac (h▸b);have aw:v7≠v0:=λ h=>aj (h▸g);have b3:v5≠v6:=λ h=>m v1 ⟨v,v3,v2,v5,u,a7,ah.s,a9.s,ae.s,ab.s,a4.s,q,f,l,t,o.s,h▸b⟩;have bc:v5≠v7:=λ h=>m v1 ⟨v2,v,v3,v5,a7.s,a9,ab.s,u,ah.s,ae.s,f,a4.s,q,l,a6.s,t,h▸g⟩;have bd:v6≠v7:=λ h=>m v2 ⟨v1,v,v3,v6,aa.s,af,ar.s,u,au.s,av.s,f.s,a6.s,o,b,a4.s,t,h▸g⟩;let aG:aN->V|0=>v|1=>v1|2=>v2|3=>v3;let aH:aN->V|0=>v0|1=>v5|2=>v6|3=>v7;let R:aL G 4 4 1:=⟨aG,aH,
  by intro i j a;fin_cases i<;>fin_cases j<;>simp[aG]at a<;>first | rfl | exact P a bM | exact P a.s bM,
  by intro i j a;fin_cases i<;>fin_cases j<;>simp[aH]at a<;>first | rfl | exact P a bM | exact P a.s bM,
  by intro i j a;fin_cases i<;>fin_cases j<;>simp[aG,aH]at a<;>first | exact P a bM | exact P a.s bM,D,D,[(8,5),(8,6),(8,7),(8,4)],D⟩
 have a8:R.H.maxDegree<=4:=R.jv J (λ bi=>by fin_cases bi;exact bF (eO R 0 (d:=1) (by dsimp[R];decide)) (eX R 0 al.s);exact bF (eO R 1 (d:=1) (by dsimp[R];decide)) (eX R 1 l.s);exact bF (eO R 2 (d:=1) (by dsimp[R];decide)) (eX R 2 b.s);exact bF (eO R 3 (d:=1) (by dsimp[R];decide)) (eX R 3 g.s)) (λ k=>by fin_cases k;exact kA R 0 (d:=4) (by dsimp[R];decide))
 obtain⟨am,a5,ak⟩:=ih R.W R.H R.jr a8;have he:∀i:aN,R.bB.A (R.v 8) (R.vH ⟨4+i.1,aE⟩):=λ i=>
  eY R (by dsimp[R];fin_cases i<;>decide) _ _
 have r:∀i j:aN,i≠j->am s(R.v 8,R.vH ⟨4+i.1,aE⟩)≠am s(R.v 8,R.vH ⟨4+j.1,aE⟩):=
  λ i j a=>a5 _ _ _ (R.dB (he i)) (R.dB (he j)) (iF R (by dsimp;omega) (by dsimp;omega) (λ h=>a (aT (mT h))))
 obtain⟨σ,ag,ad,ai,ao⟩:=j6 (r 1 2 D) (r 1 3 D) (r 1 0 D) (r 2 3 D) (r 2 0 D) (r 3 0 D) (x:=0) (y:=1) (z:=2) (w:=3) D D D D D D
 have fI:=kp R J [(0,1),(0,2),(0,3),(1,2),(2,3),(1,3),(0,4),(1,5),(2,6),(3,7)] (hE_adj:=
  λ p hp _ _=>by simp at hp;rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl<;>simp only[aL.L,R,aG,aH]<;>assumption)
 exact R.je ⟨4,4,1,[(1,5,0),(2,3,0),(0,3,1),(2,6,1),(0,1,2),(3,7,2),(0,2,4),(1,3,4),(0,4,3),(1,2,5)],[(8,5,0),(8,6,1),(8,7,2),(8,4,3)],[],[]⟩
  rfl rfl rfl rfl (lc R (by dsimp[R];decide)) (cT σ a5) (fN σ a5 ak)
  (k6 fI rfl)
  (λ ed hed _ _=>by simp at hed;rcases hed with rfl|rfl|rfl|rfl;exact⟨he 1,ag⟩;exact⟨he 2,ad⟩;exact⟨he 3,ai⟩;exact⟨he 0,ao⟩)
  (λ _ h=>nomatch h) (λ _ h=>nomatch h)
set_option maxHeartbeats 600000 in
lemma rs{G:Z V}[aB G.A](J:∀w,G.degree w=4)(ih:gV (Fintype.card V)){v v0 v1 v2 v3:V}(bk:v0≠v1)(bo:v0≠v2)(bg:v0≠v3)(bl:v1≠v2)(bm:v1≠v3)(bj:v2≠v3)(b3:G.A v v0)(ay:G.A v v1)(b9:G.A v v2)(av:G.A v v3)(ac:G.A v1 v2)(b4:G.A v2 v3)(aw:G.A v2 v0)(af:¬ G.A v1 v0)(ad:¬ G.A v3 v0)(ag:¬ G.A v1 v3):∃c:Y V->B,aD G c/\bA G c:=by
 have bh:=b3.ne;have bp:=ay.ne;have ax:=b9.ne;have bn:=av.ne;let aG:Fin 2->V|0=>v|1=>v2;let aH:fB->V|0=>v1|1=>v0|2=>v3;let R:aL G 2 3 0:=⟨aG,aH,
  by intro i j f;fin_cases i<;>fin_cases j<;>simp[aG]at f<;>first | rfl | exact P f ax | exact P f.s ax,
  by intro i j f;fin_cases i<;>fin_cases j<;>simp[aH]at f<;>first | rfl | exact P f bM | exact P f.s bM,
  by intro i j f;fin_cases i<;>fin_cases j<;>simp[aG,aH]at f<;>first | exact P f bM | exact P f.s bM,D,D,[(2,3),(3,4),(4,2)],D⟩
 have ae:∀q:fB,2<=R.aX.degree (R.aH q):=λ q=>by
  fin_cases q
  {exact gM R (i:=0) (j:=1) D ay.s ac};{exact gM R (i:=0) (j:=1) D b3.s aw.s};{exact gM R (i:=0) (j:=1) D av.s b4.s}
 have ai:R.H.maxDegree<=4:=R.jv J (λ q=>bF (eO R q (d:=2) (by dsimp[R];fin_cases q<;>decide)) (ae q)) (λ k=>kH k)
 have dI:∀u w,R.Q.A u w->¬ R.bB.A (R.ι u) (R.ι w):=λ u w huw ⟨p,hp,_,_,hc⟩=>by
  have b5:R.ι u=Sum.inl ⟨u,huw.2.1⟩:=by rw[aL.ι,cF huw.2.1]
  have b7:R.ι w=Sum.inl ⟨w,huw.2.2⟩:=by rw[aL.ι,cF huw.2.2]
  simp only[R,dW,fU,fH]at hp;rcases hp with rfl|rfl|rfl<;>rcases hc with⟨ha,hb⟩|⟨ha,hb⟩<;>simp[aL.vH,aL.eE,R,aH]at ha hb<;>
   (have h1:=aU Subtype.val (fV (b5.s.t ha));have h2:=aU Subtype.val (fV (b7.s.t hb));dsimp only at h1 h2;
    first | exact af (h1▸h2▸huw.1) | exact af (h2▸h1▸huw.1.s) | exact ad (h1▸h2▸huw.1) | exact ad (h2▸h1▸huw.1.s) | exact ag (h1▸h2▸huw.1) | exact ag (h2▸h1▸huw.1.s))
 have fI:=kp R J kU (hE_adj:=
  λ p hp _ _=>by simp only[kU,dW,fU,fH]at hp;rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl<;>simp only[aL.L,R,aG,aH]<;>first | assumption | exact ac.s)
 obtain⟨a6,g,az⟩:=ih R.W R.H R.jr ai;have jY:=eY R (a:=2) (b:=3) (by dsimp[R];decide) D D;have t:=eY R (a:=3) (b:=4) (by dsimp[R];decide) D D;have a5:=eY R (a:=4) (b:=2) (by dsimp[R];decide) D D;set a:=a6 s(R.v 2,R.v 3);set b:=a6 s(R.v 3,R.v 4);set d:=a6 s(R.v 4,R.v 2);have b8:a≠b:=λ h=>g _ _ _ (R.dB jY.symm) (R.dB t) (iF R D D D) (by rw[aJ];exact h);have bb:a≠d:=λ h=>g _ _ _ (R.dB jY) (R.dB a5.s) (iF R D D D) (by rw[aJ (a:=R.v 2) (b:=R.v 4)];exact h);have ba:b≠d:=λ h=>g _ _ _ (R.dB t.s) (R.dB a5) (iF R D D D) (by rw[aJ];exact h);have l:∀{r:Y R.W->B},aD R.H r->∀q:fB,(F R.Q (cQ R r) (R.aH q)).card<=2:=λ an q=>by rw[jj R an q];have:=iZ R.fJ R.gJ (R.aH q);have:=J (R.aH q);have:=ae q;omega
 set b0:=F R.Q (cQ R a6) (R.aH 0);have bf:b0.card<=2:=l g 0;obtain⟨c4,a4⟩:=ld (bF (jP b0 {a,b,d}) (by
  have:=jp a ({b,d}:aA B);have:({b,d}:aA B).card<=2:=jl;omega))
 simp only[ke,aV,aO,hZ]at a4;obtain⟨σ,a9,aa,ah,b6⟩:=j6 b8 bb (Ne.s a4.2.1) ba (Ne.s a4.2.2.1) (Ne.s a4.2.2.2) (x:=0) (y:=1) (z:=2) (w:=3) D D D D D D
 let cH:=bP σ a6;have bE:=cT σ g;have dO:=fN σ g az;have ab:(3:B)∉F R.Q (cQ R cH) (R.aH 0):=by rw[iE];exact fF σ b6 a4.1
 set C0:=F R.Q (cQ R cH) (R.aH 1);set C3:=F R.Q (cQ R cH) (R.aH 2);have bd:C0.card<=2:=l bE 1;have be:C3.card<=2:=l bE 2;have ap:∀(r:Y R.W->B),aD R.H r->bA R.H r->
   r s(R.v 2,R.v 3)=0->r s(R.v 3,R.v 4)=1->r s(R.v 4,R.v 2)=2->
   (3:B)∉F R.Q (cQ R r) (R.aH 0)->
   ∀(cs:bH B)(m1 m2:Nat),
   (⟨2,3,0,jk kU cs,[(2,3,0),(3,4,1),(4,2,2)],kC [55,m1,m2],[]⟩:bJ).check=true->
   jz kU (jk kU cs)=true->
   (∀c:B,(m1 >>> c.1)&&&1==0->c∉F R.Q (cQ R r) (R.aH 1))->
   (∀c:B,(m2 >>> c.1)&&&1==0->c∉F R.Q (cQ R r) (R.aH 2))->
   ∃c:Y V->B,aD G c/\bA G c:=λ r an bc h0 h1 h2 h3 cs m1 m2 au hs al ao=>
  R.je _ rfl rfl rfl au dI an bc (k6 fI hs) (λ ed hed _ _=>by simp at hed;rcases hed with rfl|rfl|rfl;exact⟨jY,h0⟩;exact⟨t,h1⟩;exact⟨a5,h2⟩) (nq [55,m1,m2] rfl (C:=λ j=>F R.Q (cQ R r) (R.aH j)) λ i=>by fin_cases i;exact cI (m:=55) h3;exact al;exact ao) (λ _ h=>nomatch h)
 have am:=ap cH bE dO a9 aa ah ab;have a8:∀(cs:bH B)(m1 m2:Nat),(⟨2,3,0,jk kU cs,[(2,3,0),(3,4,1),(4,2,2)],kC [55,m1,m2],[]⟩:bJ).check=true->
   jz kU (jk kU cs)=true->
   (∀c:B,(m1 >>> c.1)&&&1==0->c∉C0.image (aM (4:B) 5))->
   (∀c:B,(m2 >>> c.1)&&&1==0->c∉C3.image (aM (4:B) 5))->
   ∃c:Y V->B,aD G c/\bA G c:=λ cs m1 m2 au hs al ao=>
  ap (bP (aM 4 5) cH) (cT _ bE) (fN _ bE dO) (by change aM (4:B) 5 (σ a)=0;rw[a9];decide) (by change aM (4:B) 5 (σ b)=1;rw[aa];decide) (by change aM (4:B) 5 (σ d)=2;rw[ah];decide) (by rw[iE];exact fF _ D ab)
   cs m1 m2 au hs (λ c hc=>by rw[iE];exact al c hc) (λ c hc=>by rw[iE];exact ao c hc)
 by_cases aq:(4:B)∉C3;· exact am [5,3,0,2,2,1,4] 63 47 rfl rfl hR (cI aq)
 by_cases ak:(5:B)∉C3;· exact a8 [5,3,0,2,2,1,4] 63 47 rfl rfl hR (cI (a:=4) (fF _ D ak))
 push Not at aq ak;have o:C3={4,5}:=lZ be aq ak;by_cases aj:(4:B)∉C0;· exact am [4,3,0,2,2,1,0] 47 48 rfl rfl (cI aj) (bS o)
 by_cases ar:(5:B)∉C0;· exact a8 [4,3,0,2,2,1,0] 47 48 rfl rfl (cI (a:=4) (fF _ D ar)) (bS (show C3.image _={4,5} by rw[o];decide))
 push Not at aj ar;have a7:C0={4,5}:=lZ bd aj ar;exact am [1,3,0,2,2,3,0] 48 48 rfl rfl (bS a7) (bS o)
structure cN (G:Z V) [aB G.A] where
 R:aL G 2 4 0
 dI:∀u w,R.Q.A u w->¬ R.bB.A (R.ι u) (R.ι w)
 fI:∀u w,R.aX.A u w↔∃p∈la,∃(h1:p.1<6)(h2:p.2<6),(u=R.L ⟨p.1,h1⟩/\w=R.L ⟨p.2,h2⟩)\/(u=R.L ⟨p.2,h2⟩/\w=R.L ⟨p.1,h1⟩)
 l2:R.bB.A (R.v 2) (R.v 5)
 jY:R.bB.A (R.v 2) (R.v 3)
 lH:R.Q.degree (R.aH 1)<=3
 lu:R.Q.degree (R.aH 3)<=3
 cH:Y R.W->B
 bE:aD R.H cH
 dO:bA R.H cH
 o4:cH s(R.v 2,R.v 5)=0
 eM:cH s(R.v 2,R.v 3)=1
 lA:F R.Q (cQ R cH) (R.aH 0)={2,3}
private def cN.aI{G:Z V}[aB G.A](S:cN G)(a:aN):aA B:=F S.R.Q (cQ S.R S.cH) (S.R.aH a)
private lemma cN.ap {G:Z V} [aB G.A] (S:cN G) (cs:bH B) (m1 m2 m3:Nat) (h1:∀c:B,(m1 >>> c.1)&&&1==0->c∉S.aI 1:=by exact hR)
  (h2:∀c:B,(m2 >>> c.1)&&&1==0->c∉S.aI 2:=by exact hR)
  (h3:∀c:B,(m3 >>> c.1)&&&1==0->c∉S.aI 3:=by exact hR)
  (cV:bH (B × B × Nat × Nat):=[])
  (hforb:∀f∈cV,(h1:f.2.2.1<4)->(h2:f.2.2.2<4)->¬ (X S.R.Q (cQ S.R S.cH) f.1 f.2.1).aC (S.R.aH ⟨f.2.2.1,h1⟩) (S.R.aH ⟨f.2.2.2,h2⟩):=by intro _ h _ _;nomatch h)
  (hok:(⟨2,4,0,jk la cs,[(2,5,0),(2,3,1)],kC [12,m1,m2,m3],cV⟩:bJ).check=true:=by rfl)
  (hs:jz la (jk la cs)=true:=by rfl) :
  ∃c:Y V->B,aD G c/\bA G c:=
 S.R.je _ rfl rfl rfl hok S.dI S.bE S.dO (k6 S.fI hs) (λ ed hed _ _=>by simp at hed;rcases hed with rfl|rfl;exact⟨S.l2,S.o4⟩;exact⟨S.jY,S.eM⟩) (nq [12,m1,m2,m3] rfl (C:=S.aI) λ i=>by fin_cases i;exact bS (m:=12) S.lA;exact h1;exact h2;exact h3) hforb
private def cN.iL{G:Z V}[aB G.A](S:cN G)(a:bN B)(h0:a 0=0:=by decide)(h1:a 1=1:=by decide)(h23:({2,3}:aA B).image a={2,3}:=by decide):cN G:=
 ⟨S.R,S.dI,S.fI,S.l2,S.jY,S.lH,S.lu,bP a S.cH,
  cT a S.bE,fN a S.bE S.dO,
  by change a (S.cH _)=0;rw[S.o4,h0],by change a (S.cH _)=1;rw[S.eM,h1],
  by rw[iE,S.lA,h23]⟩
private lemma cN.fQ{G:Z V}[aB G.A](S:cN G)(a:bN B){h0:a 0=0}{h1:a 1=1}{b:({2,3}:aA B).image a={2,3}}(c:aN):(S.iL a h0 h1 b).aI c=(S.aI c).image a:=by unfold cN.aI cN.iL;dsimp only;rw[iE]
lemma np{G:Z V}[aB G.A](S:cN G)(d:S.aI 2={0,1})(b:(5:B)∉S.aI 3):∃c:Y V->B,aD G c/\bA G c:=by
 by_cases g:(4:B)∉S.aI 1;· exact S.ap [3,0,1,4,1,5,0] 47 3 31 (cI g) (bS d) (cI b)
 by_cases f:(2:B)∉S.aI 1;· exact S.ap [3,4,1,2,1,5,0] 59 3 31 (cI f) (bS d) (cI b)
 by_cases i:(3:B)∉S.aI 1
 {
  exact(S.iL (aM 2 3)).ap [3,4,1,2,1,5,0] 59 3 31 (cI (a:=2) (by rw[cN.fQ];exact fF _ D i)) (bS (by rw[cN.fQ,d];decide:_=({0,1}:aA B)))
   (cI (a:=5) (by rw[cN.fQ];exact fF _ D b))}
 push Not at g f i;have j:S.aI 1={2,3,4}:=fZ (by rw[cN.aI,jj S.R S.bE 1];exact S.lH) f i g;exact S.ap [3,0,5,4,1,5,0] 28 3 31 (bS j) (bS d) (cI b)
lemma qm{G:Z V}[aB G.A](S:cN G)(d:S.aI 2={0,1})(b:S.aI 1={3,4,5})(g:(4:B)∈S.aI 3)(i:(5:B)∈S.aI 3):∃c:Y V->B,aD G c/\bA G c:=by
 by_cases a:(2:B)∉S.aI 3;· exact S.ap [1,0,2,4,5,2,0] 56 3 59 (bS b) (bS d) (cI a)
 push Not at a;have f:(3:B)∉S.aI 3:=by rw[fZ (by rw[cN.aI,jj S.R S.bE 3];exact S.lu) a g i];decide
 exact S.ap [1,0,2,4,5,3,0] 56 3 55 (bS b) (bS d) (cI f)
lemma ni{G:Z V}[aB G.A](S:cN G)(g:S.aI 2={0,2}):∃c:Y V->B,aD G c/\bA G c:=by
 by_cases l:(5:B)∉S.aI 3;· exact S.ap [4,5,1,3,1,5,0] 63 5 31 (h2:=bS g) (h3:=cI l)
 by_cases o:(4:B)∉S.aI 3
 {
  exact(S.iL (aM 4 5)).ap [4,5,1,3,1,5,0] 63 5 31 (h2:=bS (by rw[cN.fQ,g];decide:_=({0,2}:aA B)))
   (h3:=cI (a:=5) (by rw[cN.fQ];exact fF _ D o))}
 push Not at l o;by_cases b:(X S.R.Q (cQ S.R S.cH) 0 3).aC (S.R.aH 2) (S.R.aH 3)
 {
  have j:(0:B)∉S.aI 3:=by
   have h2:S.R.v 5=S.R.eE 3:=(by simp[aL.vH]);have a6:=lJ S.R S.dI S.bE 3 (h2▸S.l2.s);rwa[show S.cH s(S.R.eE 3,S.R.v 2)=0 by rw[<-h2,aJ];exact S.o4]at a6
  have w:(3:B)∈S.aI 3:=by
   obtain⟨p⟩:=b.s;generalize hu:S.R.aH 3=u at p;generalize hv:S.R.aH 2=v at p;cases p with
   | nil=>exact P (S.R.hF (hu.t hv.s)) D
   | cons k _=>rw[<-hu]at k;rcases k with⟨t,a8 | a9⟩;exact P (aF.r ⟨_,t,a8⟩) j;exact aF.r ⟨_,t,a9⟩
  have a5:S.aI 3={3,4,5}:=fZ (by rw[cN.aI,jj S.R S.bE 3];exact S.lu) w o l;have d:aD S.R.Q (cQ S.R S.cH):=λ x y z q a4 a7=>
   S.bE _ _ _ (S.R.iC x y q) (S.R.iC x z a4) (λ h=>a7 (S.R.hι_inj y z (λ i=>by simpa[aL.L,i.2] using q.2.2 i) (λ i=>by simpa[aL.L,i.2] using a4.2.2 i) h))
  have m:¬ (X S.R.Q (cQ S.R S.cH) 0 3).aC (S.R.aH 0) (S.R.aH 2):=λ r=>
   pZ d (λ h=>P (S.R.hF h) D) (λ h=>P (S.R.hF h) D) (λ h=>P (S.R.hF h) D) (I (by change (3:B)∉S.aI 2;rw[g];decide)) (O j) (O (by rw[S.lA];decide)) b r.s
  exact S.ap [5,0,1,3,4,1,0] 63 5 56 (h2:=bS g) (h3:=bS a5) (cV:=[(0,3,0,2)]) (hforb:=λ f hf _ _=>by simp at hf;subst hf;exact m)}
 exact S.ap [2,0,1,4,5,3,0] 63 5 63 (h2:=bS g) (cV:=[(0,3,2,3)]) (hforb:=λ f hf _ _=>by simp at hf;subst hf;exact b)
lemma nj{G:Z V}[aB G.A](S:cN G)(b:S.aI 2={0,4}):∃c:Y V->B,aD G c/\bA G c:=by
 by_cases g:(5:B)∉S.aI 3;· exact S.ap [4,5,1,2,1,5,0] 63 17 31 (h2:=bS b) (h3:=cI g)
 by_cases d:(2:B)∉S.aI 3;· exact S.ap [4,5,1,3,1,2,0] 63 17 59 (h2:=bS b) (h3:=cI d)
 by_cases f:(3:B)∉S.aI 3
 {
  exact(S.iL (aM 2 3)).ap [4,5,1,3,1,2,0] 63 17 59 (h2:=bS (by rw[cN.fQ,b];decide:_=({0,4}:aA B)))
   (h3:=cI (a:=2) (by rw[cN.fQ];exact fF _ D f))}
 push Not at g d f;have i:S.aI 3={2,3,5}:=fZ (by rw[cN.aI,jj S.R S.bE 3];exact S.lu) d f g;exact S.ap [3,5,1,2,4,1,0] 63 17 44 (h2:=bS b) (h3:=bS i)
lemma lL{G:Z V}[aB G.A](S:cN G)(a:S.aI 2={4,5}\/S.aI 2={2,4}\/S.aI 2={2,3}):∃c:Y V->B,aD G c/\bA G c:=by rcases a with h|h|h;{exact S.ap [3,0,1,2,4,1,0] 63 48 63 (h2:=bS h)};{exact S.ap [3,5,1,0,4,5,0] 63 20 63 (h2:=bS h)};{exact S.ap [5,4,1,0,1,4,0] 63 12 63 (h2:=bS h)}
lemma q5{G:Z V}[aB G.A](J:∀w,G.degree w=4){v1 v3 a b p q:V}(t:G.A a b)(z:G.A a v1)(k:G.A a p)(a4:G.A a v3)(x:G.A b v1)(y:G.A b v3)(l:G.A b q)(d:¬ G.A v1 p)(f:¬ G.A v1 q)(R:aL G 2 4 0)(j:R.aG=λ | 0=>a | 1=>b)(c:R.aH=λ | 0=>v1 | 1=>p | 2=>v3 | 3=>q)(i:R.gH=[(2,5),(2,3)]):(∀u w,R.Q.A u w->¬ R.bB.A (R.ι u) (R.ι w))/\(∀u w,R.aX.A u w↔∃g∈la,∃(h1:g.1<6)(h2:g.2<6),(u=R.L ⟨g.1,h1⟩/\w=R.L ⟨g.2,h2⟩)\/(u=R.L ⟨g.2,h2⟩/\w=R.L ⟨g.1,h1⟩))/\R.bB.A (R.v 2) (R.v 5)/\R.bB.A (R.v 2) (R.v 3)/\R.Q.degree (R.aH 1)<=3/\R.Q.degree (R.aH 3)<=3:=
 ⟨λ u w huw ⟨g,hp,_,_,hc⟩=>by
   have m:R.ι u=Sum.inl ⟨u,huw.2.1⟩:=(by rw[aL.ι,cF huw.2.1]);have o:R.ι w=Sum.inl ⟨w,huw.2.2⟩:=(by rw[aL.ι,cF huw.2.2]);rw[i]at hp;simp at hp;rcases hp with rfl|rfl<;>rcases hc with⟨r,s⟩|⟨r,s⟩<;>dsimp only at r s<;>simp[aL.vH,aL.eE,c]at r s<;>
    (have h1:=aU Subtype.val (fV (m.s.t r));have h2:=aU Subtype.val (fV (o.s.t s));dsimp only at h1 h2;
     first | exact f (h1▸h2▸huw.1) | exact f (h2▸h1▸huw.1.s) | exact d (h1▸h2▸huw.1) | exact d (h2▸h1▸huw.1.s)),
  kp R J la (hE_adj:=λ g hp _ _=>by simp only[la,dW,fU,fH]at hp;rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl<;>simp only[aL.L,j,c]<;>assumption),
  eY R (a:=2) (b:=5) (by rw[i];decide) D D,
  eY R (a:=2) (b:=3) (by rw[i];decide) D D,
  by rw[c];dsimp only;have:=iZ R.fJ R.gJ p;have:=eX R 0 (by rw[j];exact k.s);have:=J p;omega,
  by rw[c];dsimp only;have:=iZ R.fJ R.gJ q;have:=eX R 1 (by rw[j];exact l.s);have:=J q;omega⟩
set_option maxHeartbeats 800000 in
lemma rn{G:Z V}[aB G.A](J:∀w,G.degree w=4)(ih:gV (Fintype.card V))(bk:∀w,¬ lQ G w){v v0 v1 v2 v3:V}(cv:v0≠v1)(cx:v0≠v2)(cz:v0≠v3)(cw:v1≠v2)(cc:v1≠v3)(bu:v2≠v3)(b5:G.A v v0)(aj:G.A v v1)(aq:G.A v v2)(am:G.A v v3)(aa:G.A v1 v2)(ae:G.A v2 v3)(be:¬ G.A v1 v0)(cp:¬ G.A v3 v0)(co:¬ G.A v1 v3)(bt:¬ G.A v2 v0):∃c:Y V->B,aD G c/\bA G c:=by
 have cu:=b5.ne;have bz:=aj.ne;have b7:=aq.ne;have c8:=am.ne;obtain⟨v5,cj,b4,b0,a9,_⟩:=iD (J v2) aq.s aa.s ae bz c8 cc;have cr:=a9.ne.s;have cy:v5≠v0:=λ h=>bt (h▸a9);have bd:¬ G.A v1 v5:=λ h=>bk v2 ⟨v5,v1,v,v3,b4,cj,b0,bz.s,cc,c8,a9,aa.s,aq.s,ae,h.s,aj.s,am⟩;let aG:Fin 2->V|0=>v|1=>v2;let aH:aN->V|0=>v1|1=>v0|2=>v3|3=>v5;let R:aL G 2 4 0:=⟨aG,aH,
  by intro i j o;fin_cases i<;>fin_cases j<;>simp[aG]at o<;>first | rfl | exact P o b7 | exact P o.s b7,
  by intro i j o;fin_cases i<;>fin_cases j<;>simp[aH]at o<;>first | rfl | exact P o bM | exact P o.s bM,
  by intro i j o;fin_cases i<;>fin_cases j<;>simp[aG,aH]at o<;>first | exact P o bM | exact P o.s bM,D,D,[(2,5),(2,3)],D⟩
 obtain⟨dI,fI,l2,jY,lH,lu⟩:=q5 J aq aj b5 am aa.s ae a9 be bd R rfl rfl rfl;let ar:Fin 2->V|0=>v2|1=>v;let ay:aN->V|0=>v1|1=>v5|2=>v3|3=>v0;let RF:aL G 2 4 0:=⟨ar,ay,
  by intro i j o;fin_cases i<;>fin_cases j<;>simp[ar]at o<;>first | rfl | exact P o b7.s | exact P o.s b7.s,
  by intro i j o;fin_cases i<;>fin_cases j<;>simp[ay]at o<;>first | rfl | exact P o bM | exact P o.s bM,
  by intro i j o;fin_cases i<;>fin_cases j<;>simp[ar,ay]at o<;>first | exact P o bM | exact P o.s bM,D,D,[(2,5),(2,3)],D⟩
 obtain⟨ai,ao,bo,br,bb,b3⟩:=q5 J aq.s aa.s a9 ae aj am b5 bd be RF rfl rfl rfl;have bp:R.H.maxDegree<=4:=R.jv J (λ bi=>by fin_cases bi;exact bF (eO R 0 (d:=2) (by dsimp[R];decide)) (gM R (i:=0) (j:=1) D aj.s aa);exact bF (eO R 1 (d:=1) (by dsimp[R];decide)) (eX R 0 b5.s);exact bF (eO R 2 (d:=0) (by dsimp[R];decide)) (Nat.zero_le _);exact bF (eO R 3 (d:=1) (by dsimp[R];decide)) (eX R 1 a9.s)) (λ k=>kH k)
 obtain⟨az,ac,c9⟩:=ih R.W R.H R.jr bp;have a8:∀(bi:aN),(∀i,R.aH bi≠R.aG i)->2<=R.aX.degree (R.aH bi)->∀{c':Y R.W->B},aD R.H c'->
    (F R.Q (cQ R c') (R.aH bi)).card=2:=λ bi hnd hge {c'} hc'=>by
  rw[jj R hc' bi];have cq:=iZ R.fJ R.gJ (R.aH bi);have ct:R.aX.degree (R.aH bi)<=2:=by rw[<-aR];refine bF (cR (t:={v,v2}) λ w hw=>?_) jl;rcases((R.aX.aK _ _).l hw).2 with⟨i,h⟩|⟨i,h⟩;{exact P h (hnd i)};{fin_cases i<;>simp[R,aG,h]}
  have:=J (R.aH bi);omega
 have ca:=ac _ _ _ (R.dB l2) (R.dB jY) (iF R D D D);obtain⟨c3,c4,bx,a4⟩:=jC.l (a8 0 (λ i=>(R.hN i 0).s) (gM R (i:=0) (j:=1) D aj.s aa) ac);set c1:=az s(R.v 2,R.v 5);set c2:=az s(R.v 2,R.v 3);have b8:R.v 2=R.eE 0:=by simp[aL.vH]
 have bc:c1∉F R.Q (cQ R az) (R.aH 0):=by have:=lJ R dI ac 0 (b8▸l2);rwa[<-b8]at this
 have bh:c2∉F R.Q (cQ R az) (R.aH 0):=by have:=lJ R dI ac 0 (b8▸jY);rwa[<-b8]at this
 obtain⟨aw,bf,bg,bv,cb⟩:=j6 ca (λ h=>bc (by rw[a4,h];simp)) (λ h=>bc (by rw[a4,h];simp)) (λ h=>bh (by rw[a4,h];simp)) (λ h=>bh (by rw[a4,h];simp)) bx (x:=0) (y:=1) (z:=2) (w:=3) D D D D D D
 let cH:=bP aw az;have bE:=cT aw ac;have dO:=fN aw ac c9;have lA:F R.Q (cQ R cH) (R.aH 0)={2,3}:=by rw[iE,a4,nP,nQ,bv,cb]
 let S:cN G:=⟨R,dI,fI,l2,jY,lH,lu,cH,bE,dO,bf,bg,lA⟩;have l:∀x:V,(∀i:Fin 2,x≠RF.aG i)↔(∀i:Fin 2,x≠R.aG i):=λ x=>
  ⟨λ h i=>by fin_cases i;exact h 1;exact h 0,λ h i=>by fin_cases i;exact h 1;exact h 0⟩
 let eW:RF.W ≃ R.W:=⟨λ | .inl ⟨x,hx⟩=>.inl ⟨x,(l x).l hx⟩ | .inr k=>kH k,
  λ | .inl ⟨x,hx⟩=>.inl ⟨x,(l x).r hx⟩ | .inr k=>kH k,
  λ x=>by rcases x with⟨_,_⟩|k;rfl;exact kH k,λ x=>by rcases x with⟨_,_⟩|k;rfl;exact kH k⟩
 have a6:∀x y:RF.W,RF.H.A x y↔R.H.A (eW x) (eW y):=λ x y=>by
  have ak:RF.bB.A x y↔R.bB.A (eW x) (eW y):=by
    have bw:∀(R0:aL G 2 4 0),R0.gH=[(2,5),(2,3)]->∀a b:R0.W,
        R0.bB.A a b↔s(a,b)=s(R0.v 2,R0.v 5)\/s(a,b)=s(R0.v 2,R0.v 3):=λ R0 hp a b=>by
      constructor;{rintro⟨p,bl,h1,h2,hc⟩;rw[hp]at bl;simp at bl;have hs:s(a,b)=s(R0.vH ⟨p.1,h1⟩,R0.vH ⟨p.2,h2⟩):=bY.r hc;rcases bl with rfl|rfl;exact O hs;exact I hs};{
       rintro(h|h)<;>rw[bY]at h
       {exact⟨(2,5),by rw[hp];simp,D,D,h⟩};{exact⟨(2,3),by rw[hp];simp,D,D,h⟩}}
    rw[bw RF rfl,bw R rfl];have cm:=nR eW.injective;have hm:=λ u v=>show s(x,y)=s(u,v)↔s(eW x,eW y)=s(eW u,eW v) from by rw[<-cm.eq_iff,iU,iU]
    simp only[hm];change _↔_;tauto
  rcases x with⟨a,_⟩|k<;>rcases y with⟨b,_⟩|k2
  {exact or_congr ⟨λ h=>⟨h.1,(l a).l h.2.1,(l b).l h.2.2⟩,λ h=>⟨h.1,(l a).r h.2.1,(l b).r h.2.2⟩⟩ ak};{exact kH k2};{exact kH k};{exact kH k}
 let q:Y RF.W->B:=λ e=>cH (e.map eW);have ah:aD RF.H q:=λ a b d cn ch ck=>bE _ _ _ ((a6 a b).l cn) ((a6 a d).l ch) (λ h=>ck (eW.injective h));have ba:bA RF.H q:=λ x p hp=>by
  let bm:RF.H ≃g R.H:=⟨eW,(a6 _ _).s⟩;have:p.edges.map q=(p.map bm.toHom).edges.map cH:=by simp[nJ,nS,q,bm,nT]
  rw[this];exact dO _ _ (hp.map bm.i)
 let bs:=bP (aM (0:B) 1) q;have ad:∀(bi bj:aN),RF.aH bi=R.aH bj->F RF.Q (cQ RF bs) (RF.aH bi)=(S.aI bj).image (aM 0 1):=by
  intro bi bj ab;rw[iE];congr 1;ext col;simp only[cN.aI,aF];constructor
  {
   rintro⟨z,hz,bn⟩;have af:R.Q.A (R.aH bj) z:=⟨ab▸hz.1,(l _).l (ab▸hz.2.1),(l _).l hz.2.2⟩;refine⟨z,af,?_⟩;have bq:s(eW (RF.ι (RF.aH bi)),eW (RF.ι z))=s(R.ι (R.aH bj),R.ι z):=(by rw[aL.ι,cF hz.2.1,aL.ι,cF hz.2.2,aL.ι,cF af.2.1,aL.ι,cF af.2.2];simp[eW,ab]);change cH s(R.ι (R.aH bj),R.ι z)=col;rw[<-bq];exact bn};{
   rintro⟨z,hz,bn⟩;have af:RF.Q.A (RF.aH bi) z:=⟨ab.s▸hz.1,(l _).r (ab.s▸hz.2.1),(l _).r hz.2.2⟩;refine⟨z,af,?_⟩;have bq:s(eW (RF.ι (RF.aH bi)),eW (RF.ι z))=s(R.ι (R.aH bj),R.ι z):=(by rw[aL.ι,cF af.2.1,aL.ι,cF af.2.2,aL.ι,cF hz.2.1,aL.ι,cF hz.2.2];simp[eW,ab]);change cH s(eW (RF.ι (RF.aH bi)),eW (RF.ι z))=col;rw[bq];exact bn}
 let SF:cN G:=⟨RF,ai,ao,bo,br,bb,b3,bs,
  cT _ ah,fN _ ah ba,
  by change aM (0:B) 1 (aw c2)=0;rw[bg];decide,
  by change aM (0:B) 1 (aw c1)=1;rw[bf];decide,
  by rw[ad 0 0 rfl,show S.aI 0={2,3} from S.lA];decide⟩
 have m:∀(bi bj:aN),RF.aH bi=R.aH bj->SF.aI bi=(S.aI bj).image (aM 0 1):=ad;have al:(S.aI 2).card=2:=a8 2 (λ i=>(R.hN i 2).s) (gM R (i:=0) (j:=1) D am.s ae.s) bE;obtain⟨x,y,ci,f⟩:=jC.l al;have an:S.aI 2={0,1}->∃c:Y V->B,aD G c/\bA G c:=λ r=>by
  by_cases au:(5:B)∉S.aI 3;· exact np S r au
  by_cases av:(4:B)∉S.aI 3;{exact np (S.iL (aM 4 5)) (by rw[cN.fQ,r];decide) (by rw[cN.fQ];exact fF _ D av)};by_cases a5:(5:B)∉S.aI 1;{exact np SF (by rw[m 2 2 rfl,r];decide) (by rw[m 3 1 rfl];exact fF _ D a5)};by_cases a7:(4:B)∉S.aI 1
  {
   exact np (SF.iL (aM 4 5)) (by rw[cN.fQ,m 2 2 rfl,r];decide)
     (by rw[cN.fQ,m 3 1 rfl];exact fF _ (show(aM (4:B) 5) 4=5 by decide) (fF _ (show(aM (0:B) 1) 4=4 by decide) a7))}
  push Not at au av a5 a7;have ax:∀(T:cN G),T.aI 2={0,1}->(4:B)∈T.aI 1->(5:B)∈T.aI 1->(4:B)∈T.aI 3->(5:B)∈T.aI 3->
      ((3:B)∈T.aI 1\/(2:B)∈T.aI 1)->∃c:Y V->B,aD G c/\bA G c:=λ T ce cd b4 cf b0 bu=>by
    rcases bu with cl|cg;{exact qm T ce (fZ (by rw[cN.aI,jj T.R T.bE 1];exact T.lH) cl cd b4) cf b0};{
     let T':=T.iL (aM 2 3);exact qm T' (by rw[cN.fQ,ce];decide)
       (fZ (by rw[cN.aI,jj T'.R T'.bE 1];exact T'.lH)
         (by rw[cN.fQ];exact dE.r ⟨2,cg,D⟩) (by rw[cN.fQ];exact dE.r ⟨4,cd,D⟩) (by rw[cN.fQ];exact dE.r ⟨5,b4,D⟩))
       (by rw[cN.fQ];exact dE.r ⟨4,cf,D⟩) (by rw[cN.fQ];exact dE.r ⟨5,b0,D⟩)}
  have ag:((3:B)∈S.aI 3\/(2:B)∈S.aI 3)->∃c:Y V->B,aD G c/\bA G c:=λ h=>
    ax SF (by rw[m 2 2 rfl,r];decide) (by rw[m 1 3 rfl];exact dE.r ⟨4,av,D⟩) (by rw[m 1 3 rfl];exact dE.r ⟨5,au,D⟩) (by rw[m 3 1 rfl];exact dE.r ⟨4,a7,D⟩) (by rw[m 3 1 rfl];exact dE.r ⟨5,a5,D⟩) (h.imp (λ b9=>by rw[m 1 3 rfl];exact dE.r ⟨3,b9,D⟩) (λ b6=>by rw[m 1 3 rfl];exact dE.r ⟨2,b6,D⟩))
  by_cases c6:(3:B)∈S.aI 1;· exact ax S r a7 a5 av au (O c6)
  by_cases c7:(2:B)∈S.aI 1;· exact ax S r a7 a5 av au (I c7)
  by_cases b9:(3:B)∈S.aI 3;· exact ag (O b9)
  by_cases b6:(2:B)∈S.aI 3;· exact ag (I b6)
  exact S.ap [5,4,1,3,0,4,2] 51 3 51 (k9 c7 c6) (bS r) (k9 b6 b9)
 fin_cases x<;>fin_cases y
 all_goals first
  | exact P rfl ci
  | exact an (by rw[f];decide)
  | exact ni S (by rw[f];decide)
  | exact ni (S.iL (aM 2 3)) (by rw[cN.fQ,f];decide)
  | exact ni SF (by rw[m 2 2 rfl,f];decide)
  | exact ni (SF.iL (aM 2 3)) (by rw[cN.fQ,m 2 2 rfl,f];decide)
  | exact nj S (by rw[f];decide)
  | exact nj (S.iL (aM 4 5)) (by rw[cN.fQ,f];decide)
  | exact nj SF (by rw[m 2 2 rfl,f];decide)
  | exact nj (SF.iL (aM 4 5)) (by rw[cN.fQ,m 2 2 rfl,f];decide)
  | exact lL S (O (by rw[f];decide))
  | exact lL S (I (O (by rw[f];decide)))
  | exact lL S (I (I (by rw[f];decide)))
  | exact lL (S.iL (aM 2 3)) (I (O (by rw[cN.fQ,f];decide)))
  | exact lL (S.iL (aM 4 5)) (I (O (by rw[cN.fQ,f];decide)))
  | exact lL (S.iL (aM 2 3*aM 4 5)) (I (O (by rw[cN.fQ,f];decide)))
lemma se{G:Z V}[aB G.A](J:∀w,G.degree w=4)(x:gV (Fintype.card V))(a:∀w,¬ lQ G w){v:V}(y:lT G v):∃c:Y V->B,aD G c/\bA G c:=by
 obtain⟨v0,v1,v2,v3,m,q,i,o,p,j,s,r,k,l,f,b⟩:=y;have u:¬ G.A v1 v0:=λ h=>a v ⟨v0,v1,v2,v3,m,q,i,o,p,j,s,r,k,l,h.s,f,b⟩;have t:¬ G.A v3 v0:=λ h=>a v ⟨v1,v2,v3,v0,o,p,m.s,j,q.s,i.s,r,k,l,s,f,b,h⟩;by_cases g:G.A v1 v3
 {
  by_cases d:G.A v2 v0;{exact P ⟨v1,v3,v2,v0,p,o,m.s,j.s,i.s,q.s,r,l,k,s,g,b.s,d⟩ (a v)};{exact rO J x a m q i o p j s r k l f b g u d t}};{
  by_cases d:G.A v2 v0;{exact rs J x m q i o p j s r k l f b d u t g};{exact rn J x a m q i o p j s r k l f b u t g d}}
end Case3
end H1Proof
namespace H1Proof
section Case4
variable {V:Type} [cL V] [bW V]
def aS:iV->jq × jq
 | 0=>(0,1) | 1=>(0,2) | 2=>(0,3) | 3=>(0,4)
 | 4=>(1,2) | 5=>(4,3) | 6=>(1,5) | 7=>(1,6)
 | 8=>(2,7) | 9=>(2,8) | 10=>(3,9) | 11=>(3,10)
 | 12=>(4,11) | 13=>(4,12)
abbrev mm:=bH (Option Nat)
structure bX where
 eK:bH B
 r7:bH B
 rf:bH (Nat × B)
 jH:bH (Nat × B)
 l6:cK
def bX.kh(t:bX)(i:Nat):B:=
 match t.rf.find? λ p=>p.1==i with
 | some (_,c)=>c
 | none=>⟨i % 6,jb _ D⟩
def bX.gI(t:bX)(k:iV):B:=
 if k.1<6 then t.r7.getD k.1 0
 else if k.1<10 then t.kh (k.1 - 6)
 else t.eK.getD (k.1 - 10) 0
def bX.kf(t:bX)(a b:B)(i:Nat):cK:=
 let d:B:=⟨i % 6,jb _ D⟩
 let c:=t.kh i
 d==a||d==b||c==a||c==b
def bX.ju(t:bX)(a b:B)(j:Nat):cK:=
 let c:=t.eK.getD j 0
 c==a||c==b
def bX.o3(t:bX)(a b:B):bH mm:=
 let d:bH (Option Nat):=none :: (([0,1,2,3]:bH Nat).filter (t.kf a b)).map some
 let c (j:Nat):bH (Option Nat):=
  if t.ju a b j then
   let u:=t.eK.getD j 0
   d.filter λ o=>match o with
    | none=>true
    | some i=>
     let y:B:=⟨i % 6,jb _ D⟩
     u !=y&&!(t.jH.any λ p=>p.1==i&&p.2==u)&&!(t.l6&&j==0&&i==2)
  else [none]
 (c 0).flatMap λ m=>
 (c 1).flatMap λ g=>
  if g.isSome&&g==m then [] else
  (c 2).flatMap λ l=>
   if l.isSome&&(l==m||l==g) then [] else
   (c 3).filterMap λ k=>
    if k.isSome&&(k==m||k==g||k==l) then none
    else
     let f:=[m,g,l,k]
     let s:=([0,1,2,3]:bH Nat).all λ r=>
      ([0,1,2,3]:bH Nat).all λ q=>
       if r<q then
        match f.getD r none,f.getD q none with
        | some w,some x=>
         let u1:B:=⟨w % 6,jb _ D⟩
         let u2:B:=⟨x % 6,jb _ D⟩
         !(u1==t.eK.getD q 0&&u2==t.eK.getD r 0)
        | _,_=>true
       else true
     if s then some f else none
def bX.km(a:mm)(j:Nat):Nat:=match a.getD j none with | some i=>i | none=>4+j
def bX.ki(t:bX)(a b:B)(c:mm):bJ:=
 let f:=(jD 14).map λ k=>
   ((aS k).1.1,if(aS k).2.1<9 then(aS k).2.1 else 5+bX.km c ((aS k).2.1 - 9),t.gI k)
 let d:bH (Nat × Nat × B):=
   [(13,5,0),(13,6,1),(13,7,2),(13,8,3),(14,5+bX.km c 0,t.eK.getD 0 0),(14,5+bX.km c 1,t.eK.getD 1 0),
    (14,5+bX.km c 2,t.eK.getD 2 0),(14,5+bX.km c 3,t.eK.getD 3 0)]
 ⟨5,8,2,f.filter λ e=>e.2.2==a||e.2.2==b,d.filter λ e=>e.2.2==a||e.2.2==b,
  t.jH,if t.l6 then [(0,2,2,bX.km c 0)] else []⟩
def bX.kL(t:bX):cK:=
 let a:=(jD 14).all λ f=>(jD 14).all λ g=>
  if f==g then true else
  if(aS f).1==(aS g).1||(aS f).1==(aS g).2||(aS f).2==(aS g).1||(aS f).2==(aS g).2
  then t.gI f !=t.gI g else true
 let c:=([0,1,2,3]:bH Nat).all λ i=>
  t.kh i==⟨i % 6,jb _ D⟩||t.jH.contains (i,t.kh i)
 let d:=t.jH.all λ p=>p.1<4
 let b:=(jo 6).all λ o=>(jo 6).all λ m=>
  if o < m then
   let k:B:=⟨o % 6,jb _ D⟩
   let l:B:=⟨m % 6,jb _ D⟩
   (t.o3 k l).all λ j=>(t.ki k l j).lF k l
  else true
 a&&c&&d&&b
def lf:bX:=⟨[0,2,1,3],[3,0,4,2,4,5],[],[(0,4)],false⟩
def mr:bX:=⟨[0,2,1,3],[3,1,4,0,4,5],[],[(0,3)],false⟩
def mx:bX:=⟨[0,2,1,3],[4,1,5,0,0,4],[(0,2)],[(0,0),(0,1),(0,2),(1,0),(1,1),(1,3)],false⟩
def mz:bX:=⟨[0,1,2,3],[5,0,2,4,4,5],[],[],true⟩
def ml:bX:=⟨[0,1,2,3],[3,4,2,5,5,4],[],[(2,4),(3,5)],false⟩
def mF:bX:=⟨[0,1,2,3],[4,3,2,5,5,4],[(3,4)],[(2,4),(3,2),(3,3),(3,4)],false⟩
def ow:bX:=⟨[0,1,4,5],[2,0,5,3,4,2],[],[],false⟩
def og:bX:=⟨[0,2,4,5],[5,0,1,2,4,3],[],[],false⟩
def oh:bX:=⟨[0,4,1,5],[5,0,1,3,4,2],[],[],false⟩
def on:bX:=⟨[0,4,2,5],[5,0,1,4,4,3],[],[],false⟩
def oj:bX:=⟨[0,1,2,4],[2,0,4,3,5,5],[],[],false⟩
def os:bX:=⟨[0,2,1,4],[4,0,1,3,5,5],[],[],false⟩
set_option maxHeartbeats 1600000 in
lemma rZ:[lf,mr,mx,mz,ml,mF,ow,og,oh,on,oj,os].all bX.kL=true:=rfl
structure hE (G:SimpleGraph V) [DecidableRel G.Adj] where
 aG:dH->V
 U:aN->V
 W:aN->V
 J:∀x,G.degree x=4
 eS:gT aG
 kg:gT U
 jE:gT W
 jK:∀i j,aG i≠U j
 jW:∀i j,aG i≠W j
 jg:G.neighborFinset (aG 0)={aG 1,aG 2,aG 3,aG 4}
 eL:G.neighborFinset (aG 1)={aG 0,aG 2,U 0,U 1}
 fS:G.neighborFinset (aG 2)={aG 0,aG 1,U 2,U 3}
 jf:G.neighborFinset (aG 3)={aG 0,aG 4,W 0,W 1}
 lv:G.neighborFinset (aG 4)={aG 0,aG 3,W 2,W 3}
abbrev lX(πD:bN (dH))(a b:dH)(π:bN (aN)):Prop:=
 (πD a=a/\πD b=b/\({π 0,π 1}:aA (aN))={0,1}/\({π 2,π 3}:aA (aN))={2,3})\/
 (πD a=b/\πD b=a/\({π 0,π 1}:aA (aN))={2,3}/\({π 2,π 3}:aA (aN))={0,1})
namespace hE
variable {G:Z V} [aB G.A] (C:hE G)
def aZ(k:jq):V:=
 if h1:k.1<5 then C.aG ⟨k.1,h1⟩
 else if h2:k.1<9 then C.U ⟨k.1 - 5,aE⟩
 else C.W ⟨k.1 - 9,aE⟩
abbrev W4:={x:V // ∀i:dH,x≠C.aG i} ⊕ Fin 2
def uW(i:aN):C.W4:=Sum.inl ⟨C.U i,λ k=>(C.jK k i).s⟩
def wW(j:aN):C.W4:=Sum.inl ⟨C.W j,λ k=>(C.jW k j).s⟩
def ι (x:V):C.W4:=if h:∀i:dH,x≠C.aG i then Sum.inl ⟨x,h⟩ else Sum.inr 0
def Q:Z V where
 Adj u w:=G.A u w/\(∀i:dH,u≠C.aG i)/\(∀i:dH,w≠C.aG i)
 symm:=⟨λ _ _ h=>⟨h.1.s,h.2.2,h.2.1⟩⟩
 loopless:=⟨λ _ h=>G.loopless.irrefl _ h.1⟩
def aX:Z V where
 Adj u w:=G.A u w/\((∃i:dH,u=C.aG i)\/(∃i:dH,w=C.aG i))
 symm:=⟨λ _ _ h=>⟨h.1.s,h.2.s⟩⟩
 loopless:=⟨λ _ h=>G.loopless.irrefl _ h.1⟩
def bB:Z C.W4 where
 Adj x y:=(∃i:aN,s(x,y)=s(Sum.inr 0,C.uW i))\/(∃j:aN,s(x,y)=s(Sum.inr 1,C.wW j))
 symm:=⟨λ _ _ h=>by rwa[aJ]⟩
 loopless:=⟨λ x h=>by
  rcases h with⟨i,h⟩|⟨j,h⟩<;>rw[bY]at h<;>rcases h with⟨h1,h2⟩|⟨h1,h2⟩<;>
   first | exact nU (h1.s.t h2) | exact l0 (h1.s.t h2)⟩
def H4:Z C.W4 where
 Adj x y:=(match x,y with | Sum.inl a,Sum.inl b=>C.Q.A a.1 b.1 | _,_=>False)\/C.bB.A x y
 symm:=⟨λ x y h=>h.e (λ h=>O (by cases x<;>cases y<;>first | exact h.s | exact jc h)) (λ h=>I h.s)⟩
 loopless:=⟨λ x h=>h.e (λ h=>by cases x;exact C.Q.loopless.irrefl _ h;exact h) (C.bB.loopless.irrefl _)⟩
instance:aB C.Q.Adj:=λ _ _=>by unfold Q;infer_instance
instance:aB C.aX.Adj:=λ _ _=>by unfold aX;infer_instance
instance:aB C.bB.Adj:=λ _ _=>by unfold bB;infer_instance
instance:aB C.H4.Adj:=λ x y=>by cases x<;>cases y<;>dsimp[H4]<;>infer_instance
lemma ra:Fintype.card C.W4<Fintype.card V:=by
 rw[Fintype.card_sum,jS,Fintype.card_subtype];have a:(Finset.univ.filter λ x:V=>∀i:dH,x≠C.aG i)=Finset.univ \ Finset.univ.image C.aG:=by ext x;simp only[cP,dK,true_and,bZ,dE,not_exists,not_and];exact⟨λ h i=>Ne.s (h i),λ h i=>Ne.s (h i)⟩
 have b:=mQ (Finset.univ:aA V) (Finset.univ.image C.aG);rw[Finset.univ_inter,iK,nL _ C.eS,Finset.card_fin]at b;rw[a];omega
lemma fJ:∀u w,G.A u w↔C.Q.A u w\/C.aX.A u w:=λ u w=>
 ⟨λ h=>by
   by_cases b:∀i:dH,u≠C.aG i
   {
    by_cases a:∀i:dH,w≠C.aG i
    {exact O ⟨h,b,a⟩}
    {push Not at a;exact I ⟨h,I a⟩}}
   · push Not at b;exact I ⟨h,O b⟩,
  λ h=>h.e (·.1) (·.1)⟩
lemma gJ:∀u w,¬ (C.Q.A u w/\C.aX.A u w):=by rintro u w ⟨⟨_,hu,hw⟩,⟨_,⟨i,rfl⟩|⟨i,rfl⟩⟩⟩;exact hu i rfl;exact hw i rfl
lemma lG:∀u w,C.aX.A u w↔∃k:iV,s(u,w)=s(C.aZ (aS k).1,C.aZ (aS k).2):=by
 have g:∀(i:dH)(w:V),G.A (C.aG i) w->∃k:iV,s(C.aG i,w)=s(C.aZ (aS k).1,C.aZ (aS k).2):=by
   intro i w b;have a:=(G.aK _ _).r b;have mk:∀k:iV,(C.aG i=C.aZ (aS k).1/\w=C.aZ (aS k).2)\/(C.aG i=C.aZ (aS k).2/\w=C.aZ (aS k).1)->
    ∃k:iV,s(C.aG i,w)=s(C.aZ (aS k).1,C.aZ (aS k).2):=λ k h=>⟨k,bY.r h⟩
   fin_cases i
   {erw [C.jg]at a;simp at a;rcases a with rfl | rfl | rfl | rfl<;>first | exact mk 0 (O ⟨rfl,rfl⟩) | exact mk 1 (O ⟨rfl,rfl⟩) | exact mk 2 (O ⟨rfl,rfl⟩) | exact mk 3 (O ⟨rfl,rfl⟩)};{erw [C.eL]at a;simp at a;rcases a with rfl | rfl | rfl | rfl<;>first | exact mk 0 (I ⟨rfl,rfl⟩) | exact mk 4 (O ⟨rfl,rfl⟩) | exact mk 6 (O ⟨rfl,rfl⟩) | exact mk 7 (O ⟨rfl,rfl⟩)};{erw [C.fS]at a;simp at a;rcases a with rfl | rfl | rfl | rfl<;>first | exact mk 1 (I ⟨rfl,rfl⟩) | exact mk 4 (I ⟨rfl,rfl⟩) | exact mk 8 (O ⟨rfl,rfl⟩) | exact mk 9 (O ⟨rfl,rfl⟩)};{erw [C.jf]at a;simp at a;rcases a with rfl | rfl | rfl | rfl<;>first | exact mk 2 (I ⟨rfl,rfl⟩) | exact mk 5 (I ⟨rfl,rfl⟩) | exact mk 10 (O ⟨rfl,rfl⟩) | exact mk 11 (O ⟨rfl,rfl⟩)};{erw [C.lv]at a;simp at a;rcases a with rfl | rfl | rfl | rfl<;>first | exact mk 3 (I ⟨rfl,rfl⟩) | exact mk 5 (O ⟨rfl,rfl⟩) | exact mk 12 (O ⟨rfl,rfl⟩) | exact mk 13 (O ⟨rfl,rfl⟩)}
 intro u w;constructor;{rintro⟨b,⟨i,rfl⟩|⟨i,rfl⟩⟩;exact g i w b;obtain⟨k,j⟩:=g i u b.s;exact⟨k,by rwa[aJ]⟩};{
  rintro⟨k,j⟩;have f:G.A (C.aZ (aS k).1) (C.aZ (aS k).2):=by fin_cases k<;>(simp[aS,aZ];simp only[<-G.mem_neighborFinset];first | (rw[C.jg];simp) | (rw[C.eL];simp) | (rw[C.fS];simp) | (rw[C.jf];simp) | (rw[C.lv];simp))
  have c:(aS k).1.1<5:=by fin_cases k<;>decide
  have d:C.aZ (aS k).1=C.aG ⟨(aS k).1.1,c⟩:=by simp[aZ,c]
  rw[bY]at j;rcases j with⟨rfl,rfl⟩|⟨rfl,rfl⟩;exact⟨f,O ⟨_,d⟩⟩;exact⟨f.s,I ⟨_,d⟩⟩}
lemma p8:C.H4.maxDegree<=4:=by
 apply maxDegree_le_of_forall_degree_le;intro x;rcases x with⟨v,r⟩|k
 {
  have a4:C.H4.degree (Sum.inl ⟨v,r⟩)<=C.Q.degree v+C.bB.degree (Sum.inl ⟨v,r⟩):=by rw[<-aR,<-aR,<-aR];refine bF (cR (t:=(C.Q.neighborFinset v).image C.ι∪C.bB.neighborFinset (Sum.inl ⟨v,r⟩)) λ y l=>?_) (bF (jP _ _) (Nat.add_le_add_right nA _));rcases(C.H4.aK _ _).l l with b|c;{rcases y with⟨w,hw⟩|_;exact iJ _ (dE.r ⟨w,(C.Q.aK v w).r b,by rw[ι,cF hw]⟩);exact jc b};{exact gA _ ((C.bB.aK _ _).r c)}
  have p:C.bB.degree (Sum.inl ⟨v,r⟩)<=C.aX.degree v:=by
   rw[<-aR,<-aR];have a:∀y∈C.bB.neighborFinset (Sum.inl ⟨v,r⟩),
      ∃d:dH,(y=Sum.inr 0/\(d=1\/d=2)\/y=Sum.inr 1/\(d=3\/d=4))/\C.aX.A v (C.aG d):=λ y l=>by
    have mk:∀(d:dH)(k:iV),s(C.aG d,v)=s(C.aZ (aS k).1,C.aZ (aS k).2)->C.aX.A v (C.aG d):=λ d k h=>((C.lG _ _).r ⟨k,h⟩).s
    rcases(C.bB.aK _ _).l l with⟨i,h⟩|⟨j,h⟩<;>rw[bY]at h<;>rcases h with⟨b,_⟩|⟨b,c⟩
    {exact P b dM};{
     have a7:v=C.U i:=aU Subtype.val (fV b);subst a7;fin_cases i
     {exact⟨1,O ⟨c,O rfl⟩,mk 1 6 (by simp[aS,aZ])⟩};{exact⟨1,O ⟨c,O rfl⟩,mk 1 7 (by simp[aS,aZ])⟩};{exact⟨2,O ⟨c,I rfl⟩,mk 2 8 (by simp[aS,aZ])⟩};{exact⟨2,O ⟨c,I rfl⟩,mk 2 9 (by simp[aS,aZ])⟩}}
    {exact P b dM};{
     have a8:v=C.W j:=aU Subtype.val (fV b);subst a8;fin_cases j
     {exact⟨3,I ⟨c,O rfl⟩,mk 3 10 (by simp[aS,aZ])⟩};{exact⟨3,I ⟨c,O rfl⟩,mk 3 11 (by simp[aS,aZ])⟩};{exact⟨4,I ⟨c,I rfl⟩,mk 4 12 (by simp[aS,aZ])⟩};{exact⟨4,I ⟨c,I rfl⟩,mk 4 13 (by simp[aS,aZ])⟩}}
   classical
   let f:C.W4->V:=λ y=>if h:∃d:dH,(y=Sum.inr 0/\(d=1\/d=2)\/y=Sum.inr 1/\(d=3\/d=4))/\C.aX.A v (C.aG d) then C.aG (Classical.choose h) else v
   have q:(C.bB.neighborFinset (Sum.inl ⟨v,r⟩)).card<=((C.bB.neighborFinset (Sum.inl ⟨v,r⟩)).image f).card:=by
    rw[oD];intro y1 a6 y2 a5 m;have b:=a y1 a6;have c:=a y2 a5;dsimp only[f]at m;rw[cF b,cF c]at m;have hd:=C.eS m;rcases(nV b).1 with⟨rfl,g⟩|⟨rfl,g⟩<;>rcases(nV c).1 with⟨rfl,o⟩|⟨rfl,o⟩<;>
      first | rfl | (rw[hd]at g;rcases g with g | g<;>rcases o with o | o<;>exact P (g.s.t o) D)
   refine bF q (cR λ z hz=>?_);obtain⟨y,l,rfl⟩:=dE.l hz;dsimp only[f];rw[cF (a y l)];exact(C.aX.aK _ _).r (nV (a y l)).2
  have a9:=iZ C.fJ C.gJ v;have:=C.J v;omega};{
  rw[<-aR];have u:∀(t:aN->C.W4),(∀y,C.H4.A (Sum.inr k) y->∃i,y=t i)->(C.H4.neighborFinset (Sum.inr k)).card<=4:=λ t ht=>
   bF (cR (t:=Finset.univ.image t) λ y l=>let ⟨i,hi⟩:=ht y ((C.H4.aK _ _).l l);dE.r ⟨i,dK _,hi.s⟩) (bF nA dM)
  fin_cases k
  {exact u C.uW λ y l=>by rcases l with h|(⟨i,h⟩|⟨j,h⟩);exact jc h;(rw[bY]at h;rcases h with⟨_,rfl⟩|⟨b,_⟩;exact⟨i,rfl⟩;exact jc (nU b));(rw[bY]at h;rcases h with⟨b,_⟩|⟨b,_⟩;exact P (mb b) D;exact jc (nU b))}
  {exact u C.wW λ y l=>by rcases l with h|(⟨i,h⟩|⟨j,h⟩);exact jc h;(rw[bY]at h;rcases h with⟨b,_⟩|⟨b,_⟩;exact P (mb b) D;exact jc (nU b));(rw[bY]at h;rcases h with⟨_,rfl⟩|⟨b,_⟩;exact⟨j,rfl⟩;exact jc (nU b))}}
def dZ(cH:Y C.W4->B):Y V->B:=λ e=>e.lift ⟨λ x y=>cH s(C.ι x,C.ι y),λ _ _=>by dsimp only;rw[aJ]⟩
def aI(cH:Y C.W4->B)(x:V):aA B:=F C.Q (C.dZ cH) x
def dS(cH:Y C.W4->B)(i:aN):aA B:=F C.H4 cH (C.uW i)
lemma ι_U (i:aN):C.ι (C.U i)=C.uW i:=by rw[ι,cF (λ k=>(C.jK k i).s)];rfl
lemma ι_W (j:aN):C.ι (C.W j)=C.wW j:=by rw[ι,cF (λ k=>(C.jW k j).s)];rfl
lemma lI(cH:Y C.W4->B){u w:V}(h:C.Q.A u w):C.dZ cH s(u,w)=cH s(Sum.inl ⟨u,h.2.1⟩,Sum.inl ⟨w,h.2.2⟩):=by change cH s(C.ι u,C.ι w)=_;rw[ι,cF h.2.1,ι,cF h.2.2]
lemma mW(cH:Y C.W4->B)(i:aN):(C.dS cH i).card<=4:=by
 have a:(C.dS cH i).card<=C.H4.degree (C.uW i):=by rw[dS,F,<-aR];exact nA
 have:=C.H4._l (C.uW i);have:=C.p8;omega
lemma mi{cH:Y C.W4->B}{i:aN}{a:B}(h:a∉C.dS cH i):a∉C.aI cH (C.U i)/\∀j:aN,C.W j=C.U i->cH s(Sum.inr 1,C.wW j)≠a:=by
 refine⟨λ k=>h ?_,λ j g d=>h ?_⟩;{obtain⟨z,f,b⟩:=aF.l k;exact aF.r ⟨Sum.inl ⟨z,f.2.2⟩,O f,by rw[C.lI cH f]at b;exact b⟩};{
  have c:C.wW j=C.uW i:=by unfold wW uW;congr 1;exact kG g
  exact aF.r ⟨Sum.inr 1,I (I ⟨j,by rw[aJ,c]⟩),by rw[aJ,<-c];exact d⟩}
lemma mY{cH:Y C.W4->B}(i:aN):cH s(Sum.inr 0,C.uW i)∈C.dS cH i:=aF.r ⟨Sum.inr 0,I (O ⟨i,aJ⟩),aU cH aJ⟩
lemma kN{cH:Y C.W4->B}(bE:aD C.H4 cH){i:aN}{S:aA B}(m:C.dS cH i=S){b:B}(c:b∉S\/b=cH s(Sum.inr 0,C.uW i)):b∉C.aI cH (C.U i)/\∀j:aN,C.W j=C.U i->cH s(Sum.inr 1,C.wW j)≠b:=by
 rcases c with f|rfl;{exact C.mi (m▸f)};{
  refine⟨λ p=>?_,λ j o k=>?_⟩;{obtain⟨z,l,d⟩:=aF.l p;rw[C.lI cH l,aJ (a:=Sum.inr 0)]at d;exact bE _ _ _ (O l) (I (O ⟨i,aJ⟩)) dM d};{
   have g:C.wW j=C.uW i:=(by unfold wW uW;congr 1;exact kG o);exact bE _ _ _ (I (I ⟨j,by rw[aJ,g]⟩)) (I (O ⟨i,aJ⟩)) (λ h=>P (mb h) D)
    (Eq.t (show cH s(C.uW i,Sum.inr 1)=cH s(Sum.inr 1,C.wW j) by rw[<-g,aJ]) (k.t (aU cH aJ)))}}
lemma qY(f g:iV)(a:s(C.aZ (aS f).1,C.aZ (aS f).2)=s(C.aZ (aS g).1,C.aZ (aS g).2)):f=g:=by
 have c:∀(x y:jq),x≠y->(x.1<5\/y.1<5\/(x.1<9/\y.1<9)\/(9<=x.1/\9<=y.1))->C.aZ x≠C.aZ y:=by intro x y b p a;unfold aZ at a;split_ifs at a;{have:=aU Fin.val (C.eS a);exact b (aT this)};{exact C.jK _ _ a};{exact C.jW _ _ a};{exact C.jK _ _ a.s};{have:=aU Fin.val (C.kg a);dsimp at this;exact b (aT aE)};{omega};{exact C.jW _ _ a.s};{omega};{have:=aU Fin.val (C.jE a);dsimp at this;exact b (aT aE)}
 have d:∀k:iV,(aS k).1.1<5/\((aS k).2.1<5\/((aS k).1.1∈([1,2]:bH Nat)/\5<=(aS k).2.1/\(aS k).2.1<9)\/((aS k).1.1∈([3,4]:bH Nat)/\9<=(aS k).2.1)):=λ k=>by fin_cases k<;>decide
 have j:=d f;have t:=d g;rw[bY]at a;have i:(aS f).1=(aS g).1/\(aS f).2=(aS g).2\/(aS f).1=(aS g).2/\(aS f).2=(aS g).1:=by
  rcases a with⟨m,o⟩|⟨m,o⟩
  {
   have r:(aS f).1=(aS g).1:=(by by_contra b;exact c _ _ b (O j.1) m);refine O ⟨r,by by_contra b;refine c _ _ b ?_ o;rw[r]at j;rcases j.2 with h|⟨l,_,_⟩|⟨l,_⟩<;>rcases t.2 with u|⟨q,_,_⟩|⟨q,_⟩<;>(simp at *;omega)⟩}
  {exact I ⟨by by_contra b;exact c _ _ b (O j.1) m,by by_contra b;exact c _ _ b (I (O t.1)) o⟩}
 fin_cases f<;>fin_cases g<;>simp[aS]at i ⊢
def jd(t:bX)(cH:Y C.W4->B)(e:Y V):B:=
 match (jD 14).find? λ k=>decide (e=s(C.aZ (aS k).1,C.aZ (aS k).2)) with
 | some k=>t.gI k
 | none=>C.dZ cH e
lemma kK(t:bX)(cH:Y C.W4->B){u w:V}(c:C.Q.A u w):C.jd t cH s(u,w)=C.dZ cH s(u,w):=by
 unfold jd;have b:((jD 14).find? λ k=>decide (s(u,w)=s(C.aZ (aS k).1,C.aZ (aS k).2)))=none:=by
  rw[oS];intro k _ htr;have d:=qS htr;have a:(aS k).1.1<5:=by fin_cases k<;>decide
  rw[bY]at d;rcases d with⟨rfl,_⟩|⟨_,rfl⟩;{exact c.2.1 ⟨(aS k).1.1,a⟩ (by simp[aZ,a])};{exact c.2.2 ⟨(aS k).1.1,a⟩ (by simp[aZ,a])}
 rw[b]
lemma mc(t:bX)(cH:Y C.W4->B)(k:iV):C.jd t cH s(C.aZ (aS k).1,C.aZ (aS k).2)=t.gI k:=by
 unfold jd;cases hf:(jD 14).find? λ a=>decide (s(C.aZ (aS k).1,C.aZ (aS k).2)=s(C.aZ (aS a).1,C.aZ (aS a).2)) with
 | none=>exfalso;have:=(oS.l hf) k (kY k);simp at this
 | some a=>
  have b:=List.find?_some hf;simp only[decide_eq_true_eq]at b;exact aU t.gI (C.qY k a b).s
lemma r6(t:bX)(ao:t.kL=true)(cH:Y C.W4->B)(bE:aD C.H4 cH)(hu:∀i:aN,cH s(Sum.inr 0,C.uW i)=⟨i.1,aE⟩)(hw:∀j:aN,cH s(Sum.inr 1,C.wW j)=t.eK.getD j.1 0)(ah:∀p∈t.jH,(hp:p.1<4)->p.2∉C.aI cH (C.U ⟨p.1,hp⟩)/\∀j:aN,C.W j=C.U ⟨p.1,hp⟩->t.eK.getD j.1 0≠p.2):aD G (C.jd t cH):=by
 unfold bX.kL at ao;simp only[bL]at ao;obtain⟨⟨⟨aa,ab⟩,_⟩,_⟩:=ao;have q:∀u w,(∀d:dH,u≠C.aG d)->C.aX.A u w->(∃i:aN,u=C.U i/\(w=C.aG 1\/w=C.aG 2)/\C.jd t cH s(u,w)=t.kh i.1)\/
     (∃j:aN,u=C.W j/\(w=C.aG 3\/w=C.aG 4)/\C.jd t cH s(u,w)=t.eK.getD j.1 0):=by
   intro u w a5 ay;obtain⟨k,hk⟩:=(C.lG u w).l ay;have c:C.jd t cH s(u,w)=t.gI k:=hk▸C.mc t cH k;rw[bY]at hk;fin_cases k<;>rcases hk with⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>simp only[aS,aZ,↓reduceDIte]at *<;>first
     | exact P rfl (a5 0) | exact P rfl (a5 1) | exact P rfl (a5 2) | exact P rfl (a5 3) | exact P rfl (a5 4)
     | exact O ⟨0,rfl,O rfl,c⟩ | exact O ⟨1,rfl,O rfl,c⟩
     | exact O ⟨2,rfl,I rfl,c⟩ | exact O ⟨3,rfl,I rfl,c⟩
     | exact I ⟨0,rfl,O rfl,c⟩ | exact I ⟨1,rfl,O rfl,c⟩
     | exact I ⟨2,rfl,I rfl,c⟩ | exact I ⟨3,rfl,I rfl,c⟩
 have o:∀i:aN,t.kh i.1∉C.aI cH (C.U i)/\∀j:aN,C.W j=C.U i->t.eK.getD j.1 0≠t.kh i.1:=by
   intro i;have hr:=dP.l ab i.1 (by fin_cases i<;>decide)
   simp only[cZ,dL,nM]at hr;rcases hr with b7|b0
   {
    have b6:(⟨i.1 % 6,jb _ D⟩:B)=cH s(Sum.inr 0,C.uW i):=(by rw[hu i];exact aT (mU aE));rw[b7,b6];have ax:=C.kN bE (S:=C.dS cH i) rfl (I rfl);exact⟨ax.1,λ j hj=>by rw[<-hw j];exact ax.2 j hj⟩}
   {exact ah (i.1,t.kh i.1) b0 i.2}
 have a9:∀j:aN,t.eK.getD j.1 0∉C.aI cH (C.W j):=λ j hm=>by obtain⟨z,hz,az⟩:=aF.l hm;rw[C.lI cH hz]at az;have a6:cH s(C.wW j,Sum.inl ⟨z,hz.2.2⟩)=t.eK.getD j.1 0:=az;exact bE (C.wW j) (Sum.inl ⟨z,hz.2.2⟩) (Sum.inr 1) (O hz) (I (I ⟨j,aJ⟩)) l0 (by rw[a6,aJ,hw j])
 have a8:∀u v w,C.Q.A u v->C.aX.A u w->C.jd t cH s(u,v)=C.jd t cH s(u,w)->False:=λ u v w g l c=>by rw[C.kK t cH g]at c;rcases q u w g.2.1 l with⟨i,rfl,_,a6⟩|⟨j,rfl,_,a6⟩;{exact(o i).1 (aF.r ⟨v,g,c.t a6⟩)};{exact a9 j (aF.r ⟨v,g,c.t a6⟩)}
 intro u v w aP b5 ae c;rcases(C.fJ u v).l aP with g|m<;>rcases(C.fJ u w).l b5 with r|l
 {rw[C.kK t cH g,C.kK t cH r,C.lI cH g,C.lI cH r]at c;exact bE _ _ _ (O g) (O r) (λ h=>ae (lo (fV h))) c};{exact a8 u v w g l c};{exact a8 u w v r m c.s};{
  by_cases a4:∃d:dH,u=C.aG d
  {
   obtain⟨d,rfl⟩:=a4;obtain⟨k1,an⟩:=(C.lG _ _).l m;obtain⟨k2,ak⟩:=(C.lG _ _).l l;have au:k1≠k2:=λ h=>by subst h;have he:=ak.t an.s;rw[bY]at he;rcases he with⟨_,ar⟩|⟨h1,_⟩;{exact ae ar.s};{exact G.loopless.irrefl (C.aG d) (h1▸m.1)}
   have ag:∀k:iV,∀x:V,s(C.aG d,x)=s(C.aZ (aS k).1,C.aZ (aS k).2)->
      (aS k).1=⟨d.1,aE⟩\/(aS k).2=⟨d.1,aE⟩:=by
     intro k x hk;rw[bY]at hk;have aw:∀p:jq,C.aG d=C.aZ p->p=⟨d.1,aE⟩:=λ p hp=>by unfold aZ at hp;split_ifs at hp;{have:=aU Fin.val (C.eS hp).s;exact aT this};{exact P hp (C.jK d _)};{exact P hp (C.jW d _)}
     rcases hk with⟨hA,_⟩|⟨hA,_⟩;exact O (aw _ hA);exact I (aw _ hA)
   have b8:((aS k1).1==(aS k2).1||(aS k1).1==(aS k2).2||(aS k1).2==(aS k2).1||(aS k1).2==(aS k2).2)=true:=(by simp only[cZ,dL];rcases ag k1 v an with h1|h1<;>rcases ag k2 w ak with h2|h2<;>simp[h1,h2]);have a7:=dP.l (dP.l aa k1 (kY _)) k2 (kY _);rw[dC (by simp[au]),dQ b8,bne_iff_ne]at a7;exact a7 (by rw[<-C.mc t cH k1,<-an,<-C.mc t cH k2,<-ak,c])};{
   push Not at a4;have af:∀(f:aN->V)(hf:gT f)(hd:∀a b,C.aG a≠f b)(a b:dH),G.neighborFinset (C.aG a)={C.aG 0,C.aG b,f 0,f 1}->
      G.neighborFinset (C.aG b)={C.aG 0,C.aG a,f 2,f 3}->
      ∀{i:aN}{x y:V},x≠y->(x=C.aG a\/x=C.aG b)->(y=C.aG a\/y=C.aG b)->
      G.A (f i) x->G.A (f i) y->False:=by
     intro f hf hd a b b9 b4 i x y b3 hx hy av aq;have ac:G.A (f i) (C.aG a)/\G.A (f i) (C.aG b):=(by rcases hx with rfl | rfl<;>rcases hy with rfl | rfl<;>first | exact P rfl b3 | exact⟨av,aq⟩ | exact⟨aq,av⟩);have h1:=(G.aK _ _).r ac.1.s;rw[b9]at h1;have h2:=(G.aK _ _).r ac.2.s;rw[b4]at h2;simp only[aV,aO]at h1 h2;rcases h1 with h1 | h1 | h1 | h1<;>rcases h2 with h2 | h2 | h2 | h2<;>first
      | exact hd _ _ h1.s | exact hd _ _ h2.s
      | exact P (hf (h1.s.t h2)) D
   rcases q u v a4 m with⟨i1,ad,al,am⟩|⟨j1,ad,al,am⟩<;>
   rcases q u w a4 l with⟨i2,aj,ai,a6⟩|⟨j2,aj,ai,a6⟩;{subst ad;exact af C.U C.kg C.jK 1 2 C.eL C.fS ae al ai m.1 l.1};{exact(o i1).2 j2 (aj.s.t ad) (by rw[<-a6,<-c,am])};{exact(o i2).2 j1 (ad.s.t aj) (by rw[<-am,c,a6])};{subst ad;exact af C.W C.jE C.jW 3 4 C.jf C.lv ae al ai m.1 l.1}}}
lemma rc(t:bX)(cH:Y C.W4->B)(bE:aD C.H4 cH)(dO:bA C.H4 cH)(hu:∀i:aN,cH s(Sum.inr 0,C.uW i)=⟨i.1,aE⟩)(hw:∀j:aN,cH s(Sum.inr 1,C.wW j)=t.eK.getD j.1 0)(ag:∀p∈t.jH,(hp:p.1<4)->p.2∉C.aI cH (C.U ⟨p.1,hp⟩)/\∀j:aN,C.W j=C.U ⟨p.1,hp⟩->t.eK.getD j.1 0≠p.2)(hforb:t.l6=true->¬ (X C.Q (C.dZ cH) 0 2).aC (C.U 2) (C.W 0))(a b:B):∃inj:mm,inj∈t.o3 a b/\∀j:aN,(∀i:Nat,inj.getD j.1 none=some i->∃hi:i<4,t.ju a b j.1=true/\t.kf a b i=true/\C.W j=C.U ⟨i,hi⟩)/\(inj.getD j.1 none=none->t.ju a b j.1=true->∀i:aN,t.kf a b i.1=true->C.W j≠C.U i):=by
 classical
 let o:aN->Option Nat:=λ j=>
  if t.ju a b j.1 then if h:∃i:aN,t.kf a b i.1=true/\C.W j=C.U i then some (Classical.choose h).1 else none else none
 let inj:mm:=[o 0,o 1,o 2,o 3];have a6:∀j:aN,inj.getD j.1 none=o j:=λ j=>by fin_cases j<;>rfl
 have c:∀(j:aN)(i:Nat),o j=some i->∃hi:i<4,t.ju a b j.1=true/\t.kf a b i=true/\C.W j=C.U ⟨i,hi⟩:=by intro j i ho;dsimp only[o]at ho;split_ifs at ho with m hex;have hi:=oU ho;subst hi;exact⟨(Classical.choose hex).2,m,(nV hex).1,(nV hex).2⟩
 have a9:∀j:aN,o j=none->t.ju a b j.1=true->∀i:aN,t.kf a b i.1=true->C.W j≠C.U i:=λ j ho m i ai a8=>by dsimp only[o]at ho;rw[dQ m,cF ⟨i,ai,a8⟩]at ho;exact P ho dM
 have d:∀q r:aN,(o q).isSome->o q=o r->q=r:=λ q r h1 a8=>by
  cases h:o q with | none=>simp[h]at h1 | some i=>
    exact C.jE ((c q i h).2.2.2.t (c r i (a8.s.t h)).2.2.2.s)
 have a7:∀j:aN,o j∈(if t.ju a b j.1 then
    let wc:=t.eK.getD j.1 0;(none :: (([0,1,2,3]:bH Nat).filter (t.kf a b)).map some).filter λ ar=>match ar with
      | none=>true
      | some i=>
        let uc:B:=⟨i % 6,jb _ D⟩;wc !=uc&&!(t.jH.any λ p=>p.1==i&&p.2==wc)&&!(t.l6&&j.1==0&&i==2)
    else [none]):=by
  intro j;by_cases m:t.ju a b j.1=true
  {
   rw[dQ m,fA];cases h:o j with
   | none=>exact⟨by simp,by simp⟩
   | some i=>
     obtain⟨hi,_,ai,ab⟩:=c j i h;refine⟨gS _ (hT.r ⟨i,fA.r ⟨by simp;omega,ai⟩,rfl⟩),?_⟩;simp only[bL,bne_iff_ne,jT,qN];refine⟨⟨λ a8=>?_,λ h=>?_⟩,λ h=>?_⟩
     {
      have al:C.wW j=C.uW ⟨i,hi⟩:=(by unfold wW uW;congr 1;exact kG ab);exact bE _ _ _ (I (I ⟨j,by rw[aJ,al]⟩)) (I (O ⟨⟨i,hi⟩,aJ⟩)) (λ h=>P (mb h) D)
        (Eq.t (show cH s(C.uW ⟨i,hi⟩,Sum.inr 1)=⟨i % 6,jb _ D⟩ by rw[<-al,aJ,hw j,a8])
         (by rw[aJ,hu ⟨i,hi⟩];exact aT (mU aE)))}
     {obtain⟨p,hp,a5⟩:=gY.l h;simp only[bL,dL]at a5;exact(ag p hp (a5.1▸hi)).2 j (by rw[ab];congr 1;exact aT a5.1.s) a5.2.s};{
      simp only[bL,dL]at h;rcases h with⟨⟨hf,aw⟩,l⟩;have ah:j=0:=aT aw;subst ah;rw[show(⟨i,hi⟩:aN)=2 from aT l]at ab;exact hforb hf (by rw[<-ab])}}
  {rw[dC m];dsimp only[o];rw[dC m];simp}
 have am:([0,1,2,3]:bH Nat).all (λ q=>([0,1,2,3]:bH Nat).all λ r=>
    if q<r then match inj.getD q none,inj.getD r none with
      | some i1,some i2=>!((⟨i1 % 6,jb _ D⟩:B)==t.eK.getD r 0&&(⟨i2 % 6,jb _ D⟩:B)==t.eK.getD q 0)
      | _,_=>true
    else true)=true:=by
  rw[dP];intro q ao;rw[dP];intro r au;split_ifs with hlt
  {
   have g:q<4:=(by simp at ao;omega);have f:r<4:=(by simp at au;omega);rw[a6 ⟨q,g⟩,a6 ⟨r,f⟩];cases h1:o ⟨q,g⟩ with | none=>rfl | some i1=>cases h2:o ⟨r,f⟩ with | none=>rfl | some i2=>
     rw[jT,qN];intro h;simp only[bL,dL]at h;rcases h with⟨av,aq⟩;obtain⟨u,_,_,ae⟩:=c ⟨q,g⟩ i1 h1;obtain⟨l,_,_,af⟩:=c ⟨r,f⟩ i2 h2;have aj:(⟨i1,u⟩:aN)≠⟨i2,l⟩:=λ h=>by have:=aU Fin.val (C.jE (ae.t (by rw[h];exact af.s)));dsimp at this;omega
     have ad:C.wW ⟨q,g⟩=C.uW ⟨i1,u⟩:=(by unfold wW uW;congr 1;exact kG ae);have ac:C.wW ⟨r,f⟩=C.uW ⟨i2,l⟩:=(by unfold wW uW;congr 1;exact kG af);have e1:C.H4.A (Sum.inr 0) (C.uW ⟨i1,u⟩):=I (O ⟨⟨i1,u⟩,rfl⟩);have e2:C.H4.A (C.uW ⟨i1,u⟩) (Sum.inr 1):=I (I ⟨⟨q,g⟩,by rw[aJ,ad]⟩);have e3:C.H4.A (Sum.inr 1) (C.uW ⟨i2,l⟩):=I (I ⟨⟨r,f⟩,by rw[ac]⟩);have e4:C.H4.A (C.uW ⟨i2,l⟩) (Sum.inr 0):=I (O ⟨⟨i2,l⟩,aJ⟩);let w:C.H4.Walk (Sum.inr 0) (Sum.inr 0):=Walk.cons e1 (Walk.cons e2 (Walk.cons e3 (Walk.cons e4 Walk.nil)));have ak:w.IsCycle:=by
       have aa:(Sum.inr 0:C.W4)≠Sum.inr 1:=λ h=>P (mb h) D;have y:∀(k:aN)(x:Fin 2),C.uW k≠Sum.inr x:=λ _ _ h=>l0 h;have a4:∀(k:aN)(x:Fin 2),Sum.inr x≠C.uW k:=λ k x h=>y k x h.s;have z:C.uW ⟨i1,u⟩≠C.uW ⟨i2,l⟩:=λ h=>aj (C.kg (lo (fV h)));rw[oM];exact⟨Walk.IsTrail.mk (by simp[w,bY,aa,aa.s,y,a4,z,z.s]),by simp[w],
          by simp[w,aa,aa.s,y,a4,z,z.s]⟩
     have h3:=dO (Sum.inr 0) w ak;have an:(w.edges.map cH).toFinset⊆{⟨i1,aE⟩,⟨i2,aE⟩}:=(by intro x hx;simp only[w,eQ,Walk.edges_nil,kI,List.map_nil,List.toFinset_cons,List.toFinset_nil,aV,kW,fH,aO]at hx ⊢;rcases hx with rfl|rfl|rfl|rfl;{exact O (hu ⟨i1,u⟩)};{exact I (by rw[aJ,<-ad,hw ⟨q,g⟩,<-aq];exact aT (mU aE))};{exact O (by rw[<-ac,hw ⟨r,f⟩,<-av];exact aT (mU aE))};{exact I (by rw[aJ];exact hu ⟨i2,l⟩)});have:=bF (cR an) jl;omega}
  {rfl}
 refine⟨inj,?_,λ j=>⟨λ i hi=>c j i (a6 j▸hi),λ hn m=>a9 j (a6 j▸hn) m⟩⟩;unfold bX.o3;rw[oW];refine⟨o 0,a7 0,?_⟩;rw[oW];refine⟨o 1,a7 1,?_⟩;rw[dC (by simp only[bL,dL];rintro⟨hs,h⟩;exact P (d 1 0 hs h) D),oW];refine⟨o 2,a7 2,?_⟩;rw[dC (by simp only[bL,cZ,dL];rintro⟨hs,h|h⟩;exact P (d 2 0 hs h) D;exact P (d 2 1 hs h) D),kZ];refine⟨o 3,a7 3,?_⟩;rw[dC (by simp only[bL,cZ,dL];rintro⟨hs,(h|h)|h⟩;exact P (d 3 0 hs h) D;exact P (d 3 1 hs h) D;exact P (d 3 2 hs h) D)];dsimp only;rw[dQ am]
set_option maxHeartbeats 800000 in
lemma l4(t:bX)(cu:t.kL=true)(cH:Y C.W4->B)(bE:aD C.H4 cH)(dO:bA C.H4 cH)(hu:∀i:aN,cH s(Sum.inr 0,C.uW i)=⟨i.1,aE⟩)(hw:∀j:aN,cH s(Sum.inr 1,C.wW j)=t.eK.getD j.1 0)(b5:∀p∈t.jH,(hp:p.1<4)->p.2∉C.aI cH (C.U ⟨p.1,hp⟩)/\∀j:aN,C.W j=C.U ⟨p.1,hp⟩->t.eK.getD j.1 0≠p.2)(hforb:t.l6=true->¬ (X C.Q (C.dZ cH) 0 2).aC (C.U 2) (C.W 0)):∃c:Y V->B,aD G c/\bA G c:=by
  have cb:=C.r6 t cu cH bE hu hw b5;have bp:=cu;unfold bX.kL at bp;simp only[bL]at bp;obtain⟨⟨⟨_,_⟩,hmiss_lt⟩,hpairsOk⟩:=bp;have ch:∀(a b:B),a<b->nc C.Q C.aX C.bB C.ι (C.jd t cH) cH a b:=λ a b d1=>by
    obtain⟨inj,bh,ad⟩:=C.rc t cH bE dO hu hw b5 hforb a b;have d6:(t.ki a b inj).lF a b=true:=by
      have h2:=dP.l (dP.l hpairsOk a.1 (iT.r a.2)) b.1 (iT.r b.2);rw[dQ (Fin.lt_def.l d1),show(⟨a.1 % 6,jb _ D⟩:B)=a from aT (mU a.isLt),
          show(⟨b.1 % 6,jb _ D⟩:B)=b from aT (mU b.2)]at h2
      exact dP.l h2 inj bh
    let s:=t.ki a b inj;let ag:=C.jd t cH;let a8:=X C.aX ag a b;let al:=X C.Q ag a b;let ay:=X C.bB cH a b;let isAct (k:jq):Prop:=if k.1<5 then True else if k.1<9 then t.kf a b (k.1 - 5)=true else t.ju a b (k.1 - 9)=true/\inj.getD (k.1 - 9) none=none
    have a7:∀k1 k2:jq,isAct k1->isAct k2->C.aZ k1=C.aZ k2->k1=k2:=λ k1 k2 ab ak ac=>by dsimp only[isAct,aZ]at ab ak ac;split_ifs at ab ak ac;{exact aT (by have:=aU Fin.val (C.eS ac);exact this)};{exact P ac (C.jK _ _)};{exact P ac (C.jW _ _)};{exact P ac.s (C.jK _ _)};{have:=aU Fin.val (C.kg ac);dsimp at this;exact aT aE};{exact P ac.s ((ad ⟨k2.1 - 9,aE⟩).2 ak.2 ak.1 ⟨k1.1 - 5,aE⟩ ab)};{exact P ac.s (C.jW _ _)};{exact P ac ((ad ⟨k1.1 - 9,aE⟩).2 ab.2 ab.1 ⟨k2.1 - 5,aE⟩ ak)};{have:=aU Fin.val (C.jE ac);dsimp at this;exact aT aE}
    let pW:=bX.km inj;have ae:∀j:aN,∃av:5+pW j.1<13,C.aZ ⟨5+pW j.1,av⟩=C.W j/\(t.ju a b j.1=true->isAct ⟨5+pW j.1,av⟩):=λ j=>by
      cases h:inj.getD j.1 none with
      | none=>
        have hp:pW j.1=4+j.1:=(by dsimp[pW,bX.km];rw[h]);refine⟨aE,by unfold aZ;dsimp;rw[mV aE,mV aE];congr 1;exact aT (by dsimp;omega),
                λ ce=>by dsimp only[isAct];rw[dC aE,dC aE,show 5+pW j.1 - 9=j.1 by omega];exact⟨ce,h⟩⟩
      | some i=>
        obtain⟨hi,_,di,de⟩:=(ad j).1 i h;have hp:pW j.1=i:=(by dsimp[pW,bX.km];rw[h]);refine⟨aE,by unfold aZ;dsimp;rw[mV aE,cF aE];rw[show(⟨5+pW j.1 - 5,aE⟩:aN)=⟨i,hi⟩ from aT (by dsimp;omega)];exact de.s,
                λ _=>by dsimp only[isAct];rw[dC aE,dQ aE,show 5+pW j.1 - 5=i by omega];exact di⟩
    have b3:∀j1 j2:aN,pW j1.1=pW j2.1->j1=j2:=λ j1 j2 ds=>by obtain⟨_,bw,_⟩:=ae j1;obtain⟨_,aw,_⟩:=ae j2;exact C.jE (by rw[<-bw,<-aw];congr 1;exact aT (by dsimp;omega))
    let eJ (k:iV):Nat:=if(aS k).2.1<9 then(aS k).2.1 else 5+pW ((aS k).2.1 - 9)
    have bx:∀k:iV,∃h2:eJ k<13,C.aZ ⟨eJ k,h2⟩=C.aZ (aS k).2/\
        ((t.gI k=a\/t.gI k=b)->isAct (aS k).1/\isAct ⟨eJ k,h2⟩):=λ k=>by
      have ab:isAct (aS k).1:=(by have:(aS k).1.1<5:=(by fin_cases k<;>decide);simp[isAct,this]);by_cases h9:(aS k).2.1<9
      {
       refine⟨by dsimp[eJ];rw[dQ h9];exact(aS k).2.isLt,by simp[eJ,h9],λ a5=>⟨ab,?_⟩⟩
       by_cases h5:(aS k).2.1<5;· simp[eJ,h9,isAct,h5]
       have hk:t.gI k=t.kh ((aS k).2.1 - 5):=(by fin_cases k<;>simp[aS,bX.gI]at h5 h9 ⊢);dsimp only[isAct,eJ];simp only[h9,↓reduceIte,h5];unfold bX.kf;rw[<-hk];rcases a5 with h|h<;>simp[h]};{
       obtain⟨av,cd,cn⟩:=ae ⟨(aS k).2.1 - 9,aE⟩;refine⟨by dsimp[eJ];rw[dC h9];exact av,?_,λ a5=>⟨ab,?_⟩⟩
       {simp only[eJ,h9,↓reduceIte];rw[cd];unfold aZ;rw[mV aE,mV h9]};{
        have hk:t.gI k=t.eK.getD ((aS k).2.1 - 9) 0:=(by fin_cases k<;>simp[aS,bX.gI]at h9 ⊢);have ce:t.ju a b ((aS k).2.1 - 9)=true:=(by simp only[bX.ju,cZ,dL];rw[<-hk];exact a5);simpa only[eJ,h9,↓reduceIte] using cn ce}}
    have a6:∀ed∈s.bK,∃(h1:ed.1<13)(h2:ed.2.1<13),
        isAct ⟨ed.1,h1⟩/\isAct ⟨ed.2.1,h2⟩/\a8.A (C.aZ ⟨ed.1,h1⟩) (C.aZ ⟨ed.2.1,h2⟩)/\
        ag s(C.aZ ⟨ed.1,h1⟩,C.aZ ⟨ed.2.1,h2⟩)=ed.2.2/\(ed.2.2=a\/ed.2.2=b):=λ ed ah=>by
      simp only[s,bX.ki,fA,hT,cZ,dL]at ah;obtain⟨⟨k,_,rfl⟩,a5⟩:=ah;obtain⟨h2,aw,aq⟩:=bx k;have c7:ag s(C.aZ (aS k).1,C.aZ ⟨eJ k,h2⟩)=t.gI k:=(by rw[aw];exact C.mc t cH k);exact⟨(aS k).1.isLt,h2,(aq a5).1,(aq a5).2,⟨(C.lG _ _).r ⟨k,by rw[aw]⟩,c7▸a5⟩,c7,a5⟩
    have g:∀u w,a8.A u w->
        ∃k1 k2:jq,isAct k1/\isAct k2/\u=C.aZ k1/\w=C.aZ k2/\bJ.fP s.bK a b k1.1 k2.1=true:=λ u w ⟨hloc,a4⟩=>by
      obtain⟨k,hk⟩:=(C.lG u w).l hloc;have a5:t.gI k=a\/t.gI k=b:=(hk▸C.mc t cH k)▸a4;obtain⟨h2,aw,aq⟩:=bx k;have bs:((aS k).1.1,eJ k,t.gI k)∈s.bK:=(by simp only[s,bX.ki,fA,hT,cZ,dL];exact⟨⟨k,kY k,rfl⟩,a5⟩);rw[bY]at hk;rcases hk with⟨rfl,rfl⟩|⟨rfl,rfl⟩;{exact⟨(aS k).1,⟨eJ k,h2⟩,(aq a5).1,(aq a5).2,rfl,aw.s,gY.r ⟨_,bs,by simp[bJ.lw,bJ.iA,a5]⟩⟩};{exact⟨⟨eJ k,h2⟩,(aS k).1,(aq a5).2,(aq a5).1,aw.s,rfl,gY.r ⟨_,bs,by simp[bJ.lw,bJ.iA,a5]⟩⟩}
    have ai:∀x y:Nat,bJ.fP s.bK a b x y=true->∃(hx:x<13)(hy:y<13),isAct ⟨x,hx⟩/\isAct ⟨y,hy⟩:=λ x y ao=>by obtain⟨ed,ah,ar⟩:=gY.l ao;obtain⟨h1,h2,ab,ak,_,_,_⟩:=a6 ed ah;have hm:=(bL _ _ |>.l ar).2;simp only[bJ.iA,cZ,bL,dL]at hm;rcases hm with⟨r1,r2⟩|⟨r1,r2⟩;{exact⟨r1▸h1,r2▸h2,by subst r1;exact ab,by subst r2;exact ak⟩};{exact⟨r2▸h2,r1▸h1,by subst r2;exact ak,by subst r1;exact ab⟩}
    have aj:∀k1 k2:jq,isAct k1->isAct k2->(bJ.fP s.bK a b k1.1 k2.1=true↔a8.A (C.aZ k1) (C.aZ k2)):=λ k1 k2 ab ak=>
      ⟨λ ao=>by
        obtain⟨ed,ah,ar⟩:=gY.l ao;obtain⟨h1,h2,_,_,bf,_,_⟩:=a6 ed ah;have hm:=(bL _ _ |>.l ar).2;simp only[bJ.iA,cZ,bL,dL]at hm;rcases hm with⟨r1,r2⟩|⟨r1,r2⟩;{convert bf using 1<;>exact aU C.aZ (aT bM).s}
        · convert bf.s using 1<;>exact aU C.aZ (aT bM).s,
       λ bf=>by
        obtain⟨j1,j2,ca,d7,br,cg,ao⟩:=g _ _ bf;rw[a7 k1 j1 ab ca br,a7 k2 j2 ak d7 cg];exact ao⟩
    have bu:∀k:jq,isAct k->a8.degree (C.aZ k)=bJ.k3 s.bK a b 13 k.1:=bJ.nW a7 ai aj g
    let m (k:dD):C.W4:=
      if h1:k.1<5 then Sum.inr 0 else if h2:k.1<9 then C.uW ⟨k.1 - 5,aE⟩
      else if h3:k.1<13 then C.wW ⟨k.1 - 9,aE⟩ else if k.1=13 then Sum.inr 0 else Sum.inr 1
    have aa:∀(k:jq),5<=k.1->m ⟨k.1,aE⟩=C.ι (C.aZ k):=λ k hk=>by unfold m aZ;by_cases h9:k.1<9;{simp only[show ¬(k.1<5) by omega,h9,↓reduceDIte];exact(C.ι_U _).s};{simp only[show ¬(k.1<5) by omega,h9,k.isLt,↓reduceDIte];exact(C.ι_W _).s}
    have a9:∀ed∈s.jI,∃(h1:ed.1<15)(h2:ed.2.1<15),
        ay.A (m ⟨ed.1,h1⟩) (m ⟨ed.2.1,h2⟩)/\cH s(m ⟨ed.1,h1⟩,m ⟨ed.2.1,h2⟩)=ed.2.2:=λ ed ah=>by
      simp only[s,bX.ki,fA,dW,fU,fH,cZ,dL]at ah;obtain⟨bt,a4⟩:=ah;have b8:∀i:aN,((⟨i.1,aE⟩:B)=a\/(⟨i.1,aE⟩:B)=b)->
          ∃(h1:13<15)(h2:5+i.1<15),ay.A (m ⟨13,h1⟩) (m ⟨5+i.1,h2⟩)/\cH s(m ⟨13,h1⟩,m ⟨5+i.1,h2⟩)=⟨i.1,aE⟩:=λ i a5=>by
        have bz:m ⟨13,D⟩=Sum.inr 0:=(by simp[m]);have d2:m ⟨5+i.1,aE⟩=C.uW i:=(by unfold m;dsimp;rw[mV aE,cF aE];congr 1;exact aT (by dsimp;omega));exact⟨D,aE,by rw[bz,d2];exact⟨O ⟨i,rfl⟩,by rw[hu i];exact a5⟩,by rw[bz,d2];exact hu i⟩
      have bb:∀j:aN,(t.eK.getD j.1 0=a\/t.eK.getD j.1 0=b)->
          ∃(h1:14<15)(h2:5+pW j.1<15),ay.A (m ⟨14,h1⟩) (m ⟨5+pW j.1,h2⟩)/\cH s(m ⟨14,h1⟩,m ⟨5+pW j.1,h2⟩)=t.eK.getD j.1 0:=λ j a5=>by
        obtain⟨av,cd,_⟩:=ae j;have c8:m ⟨14,D⟩=Sum.inr 1:=(by simp[m]);have bq:m ⟨5+pW j.1,aE⟩=C.wW j:=(by rw[aa ⟨5+pW j.1,av⟩ (by dsimp;omega),cd];exact C.ι_W j);exact⟨D,aE,by rw[c8,bq];exact⟨I ⟨j,rfl⟩,by rw[hw j];exact a5⟩,by rw[c8,bq];exact hw j⟩
      rcases bt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl<;>
        first | exact b8 0 a4 | exact b8 1 a4 | exact b8 2 a4 | exact b8 3 a4
              | exact bb 0 a4 | exact bb 1 a4 | exact bb 2 a4 | exact bb 3 a4
    have b4:∀x:V,a8.degree x=1->al.degree x=1->
        ∃k:jq,isAct k/\5<=k.1/\x=C.aZ k/\s.kO a b k.1=true:=λ x ci dl=>by
      obtain⟨wL,cv⟩:=dF.l (by rw[aR,ci];decide:0<(a8.neighborFinset x).card);obtain⟨wE,d8⟩:=dF.l (by rw[aR,dl];decide:0<(al.neighborFinset x).card);have af:=(a8.aK x wL).l cv;have o:=(al.aK x wE).l d8;obtain⟨kx,_,cc,_,rfl,_,_⟩:=g _ _ af;have bn:5<=kx.1:=(by by_contra av;push Not at av;exact o.1.2.1 ⟨kx.1,av⟩ (by simp[aZ,av]));refine⟨kx,cc,bn,rfl,?_⟩;unfold bJ.kO;have df:bJ.k3 s.bK a b 13 kx.1=1:=(bu kx cc).s.t ci;have an:∀z,a8.A (C.aZ kx) z->z=wL:=λ z hz=>by obtain⟨u,hu⟩:=jQ.l (by rw[aR,ci]:(a8.neighborFinset (C.aZ kx)).card=1);exact(aO.l (hu▸(a8.aK _ _).r hz)).t (aO.l (hu▸cv)).s
      have bk:∃e0,(s.bK.filter λ e=>bJ.dR e kx.1)=[e0]:=by
        have cp:((s.bK.filter λ e=>bJ.dR e kx.1).map λ e=>e.1).Nodup:=by
          let f:iV->Nat × Nat × B:=λ k=>((aS k).1.1,eJ k,t.gI k);let d:iV->cK:=λ k=>(t.gI k==a||t.gI k==b)&&bJ.dR (f k) kx.1;rw[show(s.bK.filter λ e=>bJ.dR e kx.1).map (λ e=>e.1)=((jD 14).filter d).map λ k=>(aS k).1.1 by
                simp only[s,bX.ki,List.filter_filter,List.filter_map,nS,nT,f,d,eJ,pW,Bool.and_comm],
              List.nodup_map_iff_inj_on (List.nodup_finRange 14 |>.filter _)]
          intro k1 dj k2 dd dh;have d3:=(bL _ _ |>.l (fA.l dj).2).2;have d4:=(bL _ _ |>.l (fA.l dd).2).2;have dp:(aS k1).1.1<5:=(by fin_cases k1<;>decide);have dq:(aS k2).1.1<5:=(by fin_cases k2<;>decide);simp only[bJ.dR,f,cZ,dL]at d3 d4;have br:eJ k1=kx.1:=d3.resolve_left aE;have cg:eJ k2=kx.1:=d4.resolve_left aE;have dn:pW 0≠pW 1:=λ h=>P (b3 0 1 h) D;have dr:pW 2≠pW 3:=λ h=>P (b3 2 3 h) D;fin_cases k1<;>fin_cases k2<;>simp[aS,eJ]at dh br cg ⊢<;>first | rfl | omega
        have bd:∀e1 e2,e1∈(s.bK.filter λ e=>bJ.dR e kx.1)->e2∈(s.bK.filter λ e=>bJ.dR e kx.1)->e1.1=e2.1:=λ e1 e2 d5 dg=>by
          have hv:∀e,e∈(s.bK.filter λ e=>bJ.dR e kx.1)->∃h1:e.1<13,isAct ⟨e.1,h1⟩/\C.aZ ⟨e.1,h1⟩=wL:=λ e he=>by
            obtain⟨bj,b9⟩:=fA.l he;obtain⟨h1,h2,ab,_,bf,_,_⟩:=a6 e bj;have dt:e.1<5:=(by simp only[s,bX.ki,fA,hT]at bj;obtain⟨⟨k,_,rfl⟩,_⟩:=bj;dsimp only;fin_cases k<;>decide);simp only[bJ.dR,cZ,dL]at b9;have hx:(⟨e.2.1,h2⟩:jq)=kx:=aT (b9.resolve_left aE);exact⟨h1,ab,an _ ((aU C.aZ hx).s▸bf.s)⟩
          obtain⟨h1,ab,cz⟩:=hv e1 d5;obtain⟨h2,ak,cr⟩:=hv e2 dg;exact aU Fin.val (a7 ⟨e1.1,h1⟩ ⟨e2.1,h2⟩ ab ak (cz.t cr.s))
        cases hl:s.bK.filter λ e=>bJ.dR e kx.1 with
        | nil=>
          exfalso;obtain⟨j1,_,ca,_,br,_,ao⟩:=g _ _ af;rw[a7 kx j1 cc ca br]at hl;obtain⟨e,bj,ar⟩:=gY.l ao;have hm:=(bL _ _ |>.l ar).2;simp only[bJ.iA,cZ,bL,dL]at hm;exact fU (hl▸fA.r ⟨bj,by simp only[bJ.dR,cZ,dL];rcases hm with⟨r1,_⟩|⟨_,r2⟩;exact O r1;exact I r2⟩)
        | cons e0 tl=>
          cases tl with
          | nil=>exact⟨e0,rfl⟩
          | cons e1 _=>exfalso;rw[hl,kI,kI,eZ]at cp;exact cp.1 (kd .. |> λ h=>(bd e0 e1 (hl▸kd ..) (hl▸gS _ (kd ..)))▸h)
      obtain⟨e0,ba⟩:=bk;have au:=fA.l (ba▸sx e0);obtain⟨h1,h2,_,_,bc,ax,bi⟩:=a6 e0 au.1;have co:e0.2.2=ag s(C.aZ kx,wL):=(by simp only[bJ.dR,cZ,dL]at au;rcases au.2 with r1 | r2;{have dk:C.aZ ⟨e0.1,h1⟩=C.aZ kx:=aU C.aZ (aT r1);rw[dk]at bc ax;rw[<-ax,an _ bc]};{have da:C.aZ ⟨e0.2.1,h2⟩=C.aZ kx:=aU C.aZ (aT r2);rw[da]at bc ax;rw[<-ax,aJ,an _ bc.s]});have d9:∀l:bH (Nat × Nat × B),bJ.gU l kx.1=(l.filter λ e=>bJ.dR e kx.1).map (λ e=>e.2.2):=λ l=>by induction l with | nil=>rfl | cons hd tl ih=>unfold bJ.gU at ih ⊢;rw[qQ,List.filter_cons];cases h:bJ.dR hd kx.1<;>simp[h,ih]
      have be:((bJ.gU s.bK kx.1).filter λ c=>c==a||c==b)=[ag s(C.aZ kx,wL)]:=(by rw[d9,ba];simp only[kI,List.map_nil,List.filter_cons,List.filter_nil];rw[show(e0.2.2==a||e0.2.2==b)=true from by rcases bi with h|h<;>simp[h],dQ rfl,co]);have b7:s.ly a b kx.1=ag s(C.aZ kx,wE):=by
        unfold bJ.ly;rw[be];have az:ag s(C.aZ kx,wL)≠ag s(C.aZ kx,wE):=cb _ _ _ ((C.fJ _ _).r (I af.1)) ((C.fJ _ _).r (O o.1)) (λ ac=>C.gJ _ _ ⟨ac▸o.1,af.1⟩)
        rcases af.2 with cq|cm<;>rcases o.2 with cy|cl<;>
          first | exact P (cq.t cy.s) az | exact P (cm.t cl.s) az | simp[cq,cl] | simp[cm,(ne_of_lt d1).s,cy]
      unfold bJ.lE bJ.bC;rw[show s.nI=5 from rfl,show s.nB=8 from rfl,show s.lx=t.jH from rfl,b7];simp only[Nat.reduceAdd,bL,decide_eq_true_eq,dL,jT,
        bJ.me,bn,kx.2,df,true_and,and_true]
      have bo:ag s(C.aZ kx,wE)∈C.aI cH (C.aZ kx):=aF.r ⟨wE,o.1,(C.kK t cH o.1).s⟩;refine⟨λ b9=>?_,λ bm=>(b5 _ bm (qS (dP.l hmiss_lt _ bm))).1
        (by simpa[aZ,show ¬(kx.1<5) by omega,show kx.1<9 by have:=qS (dP.l hmiss_lt _ bm);omega] using bo)⟩
      obtain⟨ed,ah,b6⟩:=kZ.l b9;split at b6
      {
       rename_i bl;have b0:=oU b6;obtain⟨e1,e2,bv,cx⟩:=a9 ed ah
       have h1:C.ι (C.aZ kx)=m ⟨kx.1,aE⟩:=(aa kx bn).s;have am:m ⟨kx.1,aE⟩=Sum.inl ⟨C.aZ kx,o.1.2.1⟩:=(by rw[<-h1,ι,cF o.1.2.1]);have ck:cH s(m ⟨kx.1,aE⟩,Sum.inl ⟨wE,o.1.2.2⟩)=ag s(C.aZ kx,wE):=(by rw[am,<-C.lI cH o.1];exact(C.kK t cH o.1).s);have cj:¬ C.bB.A (m ⟨kx.1,aE⟩) (Sum.inl ⟨wE,o.1.2.2⟩):=(by rw[am];rintro(⟨_,h⟩|⟨_,h⟩)<;>rw[bY]at h<;>rcases h with⟨h',_⟩|⟨_,h'⟩<;>exact l0 h');simp only[bJ.dR,cZ,dL]at bl;have c6:∀(y:C.W4),C.bB.A (m ⟨kx.1,aE⟩) y->cH s(m ⟨kx.1,aE⟩,y)=ag s(C.aZ kx,wE)->False:=λ y ct dc=>
         bE _ _ _ (I ct) (am.s▸O o.1) (λ h=>cj (by rw[<-h];exact ct)) (dc.t ck.s)
       rcases bl with r1|r2;{have bw:m ⟨ed.1,e1⟩=m ⟨kx.1,aE⟩:=aU m (aT r1);exact c6 _ (bw▸bv.1) (by rw[<-bw,cx,b0])};{have aw:m ⟨ed.2.1,e2⟩=m ⟨kx.1,aE⟩:=aU m (aT r2);exact c6 _ (aw▸bv.1.s) (by rw[aJ,<-aw,cx,b0])}}
      {simp at b6}
    exact s.pg d6 (L:=C.aZ) (vH:=m) (isAct:=isAct)
      a7 ai aj g b4 aa
      (λ ed ah _=>let ⟨e1,e2,bv,_⟩:=a9 ed ah;⟨e1,e2,bv⟩)
      (λ q hq hq_col _ _ hr_ext=>by
        simp only[s,bX.ki]at hq;split_ifs at hq with hf02
        {
         simp only[kV]at hq;subst hq;dsimp only at hq_col;have bg:al=X C.Q (C.dZ cH) 0 2:=by
           ext p r;simp only[al,X,ag];constructor<;>rintro⟨cf,hc⟩<;>refine⟨cf,?_⟩
           {rw[C.kK t cH cf]at hc;rcases hq_col with⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>tauto};{rw[C.kK t cH cf];rcases hq_col with⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>tauto}
         obtain⟨db,cw,_⟩:=ae 0;change (X C.Q ag a b).aC (C.aZ ⟨5+2,D⟩) (C.aZ ⟨5+pW (0:aN).1,db⟩) at hr_ext;rw[show C.aZ ⟨5+2,D⟩=C.U 2 by simp[aZ],cw]at hr_ext;exact hforb hf02 (bg▸hr_ext)}
        · exact nomatch hq)
  exact⟨C.jd t cH,cb,qt C.fJ C.gJ (P_ext:=λ x=>∀i:dH,x≠C.aG i) (ι:=C.ι) (λ _ _ h=>⟨h.2.1,h.2.2⟩) (λ u v hu hv ac=>by rw[ι,cF hu,ι,cF hv]at ac;exact lo (fV ac)) (λ u v aP=>by rw[ι,cF aP.2.1,ι,cF aP.2.2];exact O aP) (λ _ _ h=>I h) (λ u v aP c9=>by rw[ι,cF aP.2.1,ι,cF aP.2.2]at c9;rcases c9 with⟨_,h⟩|⟨_,h⟩<;>rw[bY]at h<;>rcases h with⟨h,_⟩|⟨_,h⟩<;>exact l0 h)
    cb bE dO (λ _ _ aP=>C.kK t cH aP) ch⟩
set_option maxHeartbeats 600000 in
lemma o2(a8:bN (dH))(r a5:bN (aN))(τ:bN B)(ac:a8 0=0)(ab:lX a8 1 2 r)(ad:lX a8 3 4 a5){cH:Y C.W4->B}(bE:aD C.H4 cH)(dO:bA C.H4 cH):∃(m:hE G)(a7:Y m.W4->B),aD m.H4 a7/\bA m.H4 a7/\(∀i:aN,a7 s(Sum.inr 0,m.uW i)=τ (cH s(Sum.inr 0,C.uW (r i))))/\(∀j:aN,a7 s(Sum.inr 1,m.wW j)=τ (cH s(Sum.inr 1,C.wW (a5 j))))/\(∀i:aN,m.dS a7 i=(C.dS cH (r i)).image τ)/\(∀a b i j,(X m.Q (m.dZ a7) (τ a) (τ b)).aC (m.U i) (m.W j)↔(X C.Q (C.dZ cH) a b).aC (C.U (r i)) (C.W (a5 j))):=by
 have a4:∀(f:aN->V)(π:bN (aN))(a b c d:aN),({π a,π b}:aA (aN))={c,d}->
     ∀x y:V,({x,y,f (π a),f (π b)}:aA V)={x,y,f c,f d}:=λ f π a b c d h x y=>by
   have hp:({f (π a),f (π b)}:aA V)={f c,f d}:=(by rw[<-nQ,<-nP,h,nP,nQ]);ext z;simp only[aV,aO];have az:z=f (π a)\/z=f (π b)↔z=f c\/z=f d:=(by simpa only[aV,aO] using Finset.ext_iff.l hp z);tauto
 let m:hE G:={
   aG:=λ i=>C.aG (a8 i),U:=λ i=>C.U (r i),W:=λ j=>C.W (a5 j),J:=C.J
   eS:=λ _ _ h=>a8.i (C.eS h),kg:=λ _ _ h=>r.i (C.kg h),jE:=λ _ _ h=>a5.i (C.jE h)
   jK:=λ i j=>C.jK (a8 i) (r j),jW:=λ i j=>C.jW (a8 i) (a5 j)
   jg:=by rw[ac,C.jg];rcases ab with⟨h1,h2,_,_⟩|⟨h1,h2,_,_⟩<;>rcases ad with⟨h3,h4,_,_⟩|⟨h3,h4,_,_⟩<;>(rw[h1,h2,h3,h4];try (ext z;simp only[aV,aO];tauto))
   eL:=by rcases ab with⟨h1,h2,aj,_⟩|⟨h1,h2,aj,_⟩<;>rw[ac,h1,h2,a4 C.U r 0 1 _ _ aj];exact C.eL;exact C.fS
   fS:=by rcases ab with⟨h1,h2,_,ak⟩|⟨h1,h2,_,ak⟩<;>rw[ac,h1,h2,a4 C.U r 2 3 _ _ ak];exact C.fS;exact C.eL
   jf:=by rcases ad with⟨h3,h4,ai,_⟩|⟨h3,h4,ai,_⟩<;>rw[ac,h3,h4,a4 C.W a5 0 1 _ _ ai];exact C.jf;exact C.lv
   lv:=by rcases ad with⟨h3,h4,_,am⟩|⟨h3,h4,_,am⟩<;>rw[ac,h3,h4,a4 C.W a5 2 3 _ _ am];exact C.lv;exact C.jf}
 have q:∀x:V,(∀i:dH,x≠m.aG i)↔(∀i:dH,x≠C.aG i):=λ x=>
   ⟨λ h i=>by simpa[m] using h (a8.s i),λ h i=>h (a8 i)⟩
 have l:m.Q=C.Q:=by ext u w;simp only[hE.Q,q]
 let t:m.W4 ≃ C.W4:=⟨λ | .inl ⟨x,hx⟩=>.inl ⟨x,(q x).l hx⟩ | .inr k=>.inr k,
   λ | .inl ⟨x,hx⟩=>.inl ⟨x,(q x).r hx⟩ | .inr k=>.inr k,λ x=>by cases x<;>rfl,λ x=>by cases x<;>rfl⟩
 have a9:∀i:aN,t (m.uW i)=C.uW (r i):=λ _=>rfl;have ag:∀j:aN,t (m.wW j)=C.wW (a5 j):=λ _=>rfl;have a6:∀x y:m.W4,m.H4.A x y↔C.H4.A (t x) (t y):=λ x y=>by
   have ar:m.bB.A x y↔C.bB.A (t x) (t y):=by
     have au:=nR t.i;have hm:∀u v:m.W4,s(x,y)=s(u,v)↔s(t x,t y)=s(t u,t v):=λ u v=>by rw[<-au.eq_iff,iU,iU]
     constructor;{rintro(⟨i,h⟩|⟨j,h⟩);exact O ⟨r i,(hm _ _).l h⟩;exact I ⟨a5 j,(hm _ _).l h⟩};{
      rintro(⟨i,h⟩|⟨j,h⟩);{exact O ⟨r.s i,(hm _ _).r (by rw[show t (Sum.inr 0)=Sum.inr 0 from rfl,a9,oX];exact h)⟩};{exact I ⟨a5.s j,(hm _ _).r (by rw[show t (Sum.inr 1)=Sum.inr 1 from rfl,ag,oX];exact h)⟩}}
   cases x<;>cases y<;>exact or_congr (by simp[t,l]) ar
 let o:Y m.W4->B:=λ e=>cH (e.map t);have aa:aD m.H4 o:=λ a b d av ay aw=>bE _ _ _ ((a6 a b).l av) ((a6 a d).l ay) (λ h=>aw (t.i h));have af:bA m.H4 o:=λ x p hp=>by
   let ao:m.H4 ≃g C.H4:=⟨t,(a6 _ _).s⟩;have:p.edges.map o=(p.map ao.toHom).edges.map cH:=(by simp[nJ,nS,o,ao,nT]);rw[this];exact dO _ _ (hp.map ao.i)
 let a7:=bP τ o;refine⟨m,a7,cT τ aa,fN τ aa af,λ _=>rfl,λ _=>rfl,?_,?_⟩
 {
  intro i;ext col;simp only[dS,dE,aF];constructor;{rintro⟨z,hz,ax⟩;exact⟨cH s(C.uW (r i),t z),⟨t z,(a6 _ _).l hz,rfl⟩,ax⟩};{
   rintro⟨_,⟨z,hz,rfl⟩,rfl⟩;exact⟨t.s z,(a6 _ _).r (by simpa[a9] using hz),by change τ (cH s(t (m.uW i),t (t.s z)))=_;simp[a9]⟩}};{
  intro a b i j;have aq:X m.Q (m.dZ a7) (τ a) (τ b)=X C.Q (C.dZ cH) a b:=by
    ext u w;simp only[X];have ah:∀(ae:m.Q.A u w),m.dZ a7 s(u,w)=τ (C.dZ cH s(u,w)):=λ ae=>by
      have al:C.Q.A u w:=l▸ae;have h1:t (m.ι u)=C.ι u:=(by rw[ι,cF ae.2.1,ι,cF al.2.1];rfl);have h2:t (m.ι w)=C.ι w:=(by rw[ι,cF ae.2.2,ι,cF al.2.2];rfl);change τ (cH s(t (m.ι u),t (m.ι w)))=τ (cH s(C.ι u,C.ι w));rw[h1,h2]
    constructor<;>rintro⟨h1,h2⟩
    {exact⟨l▸h1,h2.imp (λ h=>τ.injective ((ah h1).s.t h)) (λ h=>τ.injective ((ah h1).s.t h))⟩};{have an:m.Q.A u w:=l.s▸h1;exact⟨an,h2.imp (λ h=>(ah an).t (aU τ h)) (λ h=>(ah an).t (aU τ h))⟩}
  rw[aq]}
end hE
lemma nn {S:aA B} (g:S.card<=4) {a b c d:B} (m:a∈S) (o:b∈S) (p:c∈S) (l:d∈S) (i:a≠b:=by decide) (hac:a≠c:=by decide) (had:a≠d:=by decide)
  (hbc:b≠c:=by decide) (hbd:b≠d:=by decide) (hcd:c≠d:=by decide):S={a,b,c,d}:=by
 have f:({a,b,c,d}:aA B)⊆S:=λ x j=>by simp at j;rcases j with rfl|rfl|rfl|rfl<;>assumption
 have k:({a,b,c,d}:aA B).card=4:=by rw[gX (by simp[i,hac,had]),gX (by simp[hbc,hbd]),eD hcd]
 exact(cU f aE).s
lemma nx{G:Z V}[aB G.A](C:hE G){cH:Y C.W4->B}(bE:aD C.H4 cH)(q:∀i:aN,cH s(Sum.inr 0,C.uW i)=⟨i.1,aE⟩){i j:aN}{a:B}(o:cH s(Sum.inr 1,C.wW j)=a)(t:(X C.Q (C.dZ cH) a ⟨i.1,aE⟩).aC (C.U i) (C.W j)):a∈C.dS cH i:=by
 by_cases g:C.U i=C.W j
 {
  have l:C.wW j=C.uW i:=by unfold hE.wW hE.uW;congr 1;exact kG g.s
  exact aF.r ⟨Sum.inr 1,I (I ⟨j,by rw[aJ,l]⟩),by rw[aJ,<-l];exact o⟩};{
  obtain⟨p⟩:=t;generalize hx:C.U i=x at p;generalize hy:C.W j=y at p;cases p with
  | nil=>exact P (hx.t hy.s) g
  | @cons _ z _ c _=>
   rw[<-hx]at c;rcases c with⟨b,f|m⟩
   {
    refine aF.r ⟨Sum.inl ⟨z,b.2.2⟩,O b,?_⟩;have r:C.ι (C.U i)=C.uW i:=(by rw[hE.ι,cF (λ k=>(C.jK k i).s)];rfl);have u:C.ι z=Sum.inl ⟨z,b.2.2⟩:=(by rw[hE.ι,cF b.2.2]);change cH s(C.ι (C.U i),C.ι z)=a at f;rwa[r,u]at f};{
    exfalso;have d:=(C.kN bE (S:=C.dS cH i) rfl (I rfl)).1;rw[q i]at d;exact d (aF.r ⟨z,b,m⟩)}}
lemma mE{G:Z V}[aB G.A](C:hE G){cH:Y C.W4->B}{b:bH B}(c:∀j:aN,cH s(Sum.inr 1,C.wW j)=b.getD j.1 0){i:aN}{a:B}(h:a∉C.aI cH (C.U i)/\∀j:aN,C.W j=C.U i->cH s(Sum.inr 1,C.wW j)≠a):a∉C.aI cH (C.U i)/\∀j:aN,C.W j=C.U i->b.getD j.1 0≠a:=⟨h.1,λ j d=>by rw[<-c j];exact h.2 j d⟩
lemma jB{t:bX}(a:t∈[lf,mr,mx,mz,ml,mF,ow,og,oh,on,oj,os]):t.kL=true:=dP.l rZ t a
lemma rI{G:Z V}[aB G.A](C:hE G){cH:Y C.W4->B}(bE:aD C.H4 cH)(dO:bA C.H4 cH)(hu:∀i:aN,cH s(Sum.inr 0,C.uW i)=⟨i.1,aE⟩)(hw:∀j:aN,cH s(Sum.inr 1,C.wW j)=([0,2,1,3]:bH B).getD j.1 0):∃c:Y V->B,aD G c/\bA G c:=by
 have h1:∀(t:bX)(c0 c1:B)(u0:aN)(f:bN (dH))(b k:bN (aN))(τ:bN B),
   c0∉C.dS cH u0->
   (ag:t.kL=true)->(hm:t.jH=[(0,c1)]:=by rfl)->(ae:t.eK=[0,2,1,3]:=by rfl)->(hf:t.l6=false:=by rfl)->
   (h0:f 0=0:=by decide)->(a9:lX f 1 2 b:=by decide)->(aa:lX f 3 4 k:=by decide)->
   (o:∀i:aN,τ ⟨(b i).1,aE⟩=⟨i.1,aE⟩:=by decide)->
   (u:∀j:aN,τ (([0,2,1,3]:bH B).getD (k j).1 0)=([0,2,1,3]:bH B).getD j.1 0:=by decide)->
   (ac:b 0=u0:=by decide)->(w:τ c0=c1:=by decide)->∃c:Y V->B,aD G c/\bA G c:=by
  intro t c0 c1 u0 f b k τ af ag hm ae hf h0 a9 aa o u ac w;obtain⟨C',a6,ah,ak,ai,aj,m,_⟩:=C.o2 f b k τ h0 a9 aa bE dO;have r:∀j:aN,a6 s(Sum.inr 1,C'.wW j)=t.eK.getD j.1 0:=λ j=>by rw[aj j,hw (k j),ae,u j]
  exact C'.l4 t ag a6 ah ak (λ i=>by rw[ai i,hu (b i),o i]) r (λ p hp _=>by rw[hm]at hp;simp only[kV]at hp;subst hp;exact mE C' r (C'.mi (by change c1∉C'.dS a6 0;rw[m 0,ac];exact fF τ w af))) (λ h=>by rw[hf]at h;exact Bool.noConfusion h)
 let l:bN (dH):=aM 3 4;let d:bN (aN):=aM 0 1*aM 2 3;let g:bN (aN):=aM 0 2*aM 1 3;let y:bN B:=aM 0 1*aM 2 3;have a:=jB (t:=lf) dM;have q:=jB (t:=mr) dM;by_cases x:(4:B)∉C.dS cH 0;· exact h1 lf 4 4 0 1 1 1 1 x a
 by_cases a7:(5:B)∉C.dS cH 0;· exact h1 lf 5 4 0 1 1 1 (aM 4 5) a7 a
 by_cases a8:(3:B)∉C.dS cH 0;· exact h1 mr 3 3 0 1 1 1 1 a8 q
 push Not at x a7 a8;have ad:C.dS cH 0={0,3,4,5}:=nn (C.mW cH 0) (by simpa[hu 0] using C.mY (cH:=cH) 0) a8 x a7;by_cases z:(4:B)∉C.dS cH 1;· exact h1 lf 4 4 1 l d g y z a
 by_cases a4:(5:B)∉C.dS cH 1;· exact h1 lf 5 4 1 l d g (aM 4 5*y) a4 a
 by_cases a5:(2:B)∉C.dS cH 1;· exact h1 mr 2 3 1 l d g y a5 q
 push Not at z a4 a5;have ab:C.dS cH 1={1,2,4,5}:=nn (C.mW cH 1) (by simpa[hu 1] using C.mY (cH:=cH) 1) a5 z a4;exact C.l4 mx (jB dM) cH bE dO hu hw
  (λ p hp _=>by
   simp only[mx,dW,fU,fH]at hp;rcases hp with rfl | rfl | rfl | rfl | rfl | rfl<;>exact mE C hw (by first | exact C.kN bE ad (I (hu 0).s) | exact C.kN bE ad (O D) | exact C.kN bE ab (I (hu 1).s) | exact C.kN bE ab (O D)))
  (λ h=>by simp[mx]at h)
lemma rX{G:Z V}[aB G.A](C:hE G){cH:Y C.W4->B}(bE:aD C.H4 cH)(dO:bA C.H4 cH)(hu:∀i:aN,cH s(Sum.inr 0,C.uW i)=⟨i.1,aE⟩)(hw:∀j:aN,cH s(Sum.inr 1,C.wW j)=([0,1,2,3]:bH B).getD j.1 0):∃c:Y V->B,aD G c/\bA G c:=by
 have a7:=jB (t:=mz) dM;have ak:∀(m:bN (aN))(k:bN B)(a b:B),
     ¬ (X C.Q (C.dZ cH) a b).aC (C.U (m 2)) (C.W (m 0))->
     (ah:({m 0,m 1}:aA (aN))={0,1}:=by decide)->(ag:({m 2,m 3}:aA (aN))={2,3}:=by decide)->
     (a6:∀i:aN,k ⟨(m i).1,aE⟩=⟨i.1,aE⟩:=by decide)->
     (ad:∀j:aN,k (([0,1,2,3]:bH B).getD (m j).1 0)=([0,1,2,3]:bH B).getD j.1 0:=by decide)->
     (a8:k a=0:=by decide)->(ac:k b=2:=by decide)->
     ∃c:Y V->B,aD G c/\bA G c:=λ m k a b ar ah ag a6 ad a8 ac=>by
   obtain⟨C',au,o,a5,a4,g,_,u⟩:=C.o2 1 m m k rfl (O ⟨rfl,rfl,ah,ag⟩) (O ⟨rfl,rfl,ah,ag⟩) bE dO;exact C'.l4 mz a7 au o a5 (λ i=>by rw[a4 i,hu (m i),a6 i]) (λ j=>by rw[g j,hw (m j),ad j];rfl) (λ _ h=>nomatch h) (λ _ hr=>ar ((u a b 2 0).l (by rwa[a8,ac])))
 by_cases aa:(X C.Q (C.dZ cH) 0 2).aC (C.U 2) (C.W 0)
 {
  by_cases ae:(X C.Q (C.dZ cH) 1 2).aC (C.U 2) (C.W 1)
  {
   by_cases ab:(X C.Q (C.dZ cH) 0 3).aC (C.U 3) (C.W 0)
   {
    by_cases a9:(X C.Q (C.dZ cH) 1 3).aC (C.U 3) (C.W 1)
    {
     have ai:=nx C bE hu (i:=2) (j:=0) (show cH s(Sum.inr 1,C.wW 0)=0 from hw 0) aa;have aj:=nx C bE hu (i:=2) (j:=1) (show cH s(Sum.inr 1,C.wW 1)=1 from hw 1) ae;have af:(2:B)∈C.dS cH 2:=(by simpa[hu 2] using C.mY (cH:=cH) 2);have x:=nx C bE hu (i:=3) (j:=0) (show cH s(Sum.inr 1,C.wW 0)=0 from hw 0) ab;have q:=nx C bE hu (i:=3) (j:=1) (show cH s(Sum.inr 1,C.wW 1)=1 from hw 1) a9;have r:(3:B)∈C.dS cH 3:=(by simpa[hu 3] using C.mY (cH:=cH) 3);have y:∀(l:Y C.W4->B),aD C.H4 l->bA C.H4 l->(∀i:aN,l s(Sum.inr 0,C.uW i)=⟨i.1,aE⟩)->(∀j:aN,l s(Sum.inr 1,C.wW j)=([0,1,2,3]:bH B).getD j.1 0)->(4:B)∉C.dS l 2->(0:B)∈C.dS l 3->(1:B)∈C.dS l 3->(3:B)∈C.dS l 3->
        ∃c:Y V->B,aD G c/\bA G c:=λ l o a5 a4 g f an aq ao=>by
      by_cases w:(5:B)∉C.dS l 3
      {
       exact C.l4 ml (jB dM) l o a5 a4 g (λ p hp _=>by simp only[ml,dW,fU,fH]at hp;rcases hp with rfl|rfl;exact mE C g (C.mi f);exact mE C g (C.mi w))
         (λ h=>by simp[ml]at h)};{
       push Not at w;have al:C.dS l 3={0,1,3,5}:=nn (C.mW l 3) an aq ao w;exact C.l4 mF (jB dM) l o a5 a4 g
         (λ p hp _=>by
          simp only[mF,dW,fU,fH]at hp;rcases hp with rfl|rfl|rfl|rfl<;>exact mE C g
           (by first | exact C.mi f | exact C.kN o al (I (a4 3).s) | exact C.kN o al (O D)))
         (λ h=>by simp[mF]at h)}
     by_cases f:(4:B)∉C.dS cH 2;· exact y cH bE dO hu hw f x q r
     push Not at f;have am:(5:B)∉C.dS cH 2:=(by rw[nn (C.mW cH 2) ai aj af f];decide);let k:bN B:=aM 4 5;have d:∀i:aN,C.dS (bP k cH) i=(C.dS cH i).image k:=λ i=>by ext col;simp only[hE.dS,dE,aF];exact⟨λ⟨z,hz,hcz⟩=>⟨cH s(C.uW i,z),⟨z,hz,rfl⟩,hcz⟩,λ⟨_,⟨z,hz,rfl⟩,hcz⟩=>⟨z,hz,hcz⟩⟩
     exact y (bP k cH) (cT k bE) (fN k bE dO) (λ i=>by change k (cH _)=_;rw[hu i];fin_cases i<;>decide) (λ j=>by change k (cH _)=_;rw[hw j];fin_cases j<;>decide) (by rw[d 2];exact fF k D am) (by rw[d 3];exact dE.r ⟨0,x,D⟩) (by rw[d 3];exact dE.r ⟨1,q,D⟩)
      (by rw[d 3];exact dE.r ⟨3,r,D⟩)}
    {exact ak (aM 0 1*aM 2 3) (aM 0 1*aM 2 3) 1 3 a9}}
   {exact ak (aM 2 3) (aM 2 3) 0 3 ab}}
  {exact ak (aM 0 1) (aM 0 1) 1 2 ae}}
 {exact C.l4 mz a7 cH bE dO hu hw (λ _ h=>nomatch h) (λ _=>aa)}
def iO(k j:Nat):Nat:=([[0,1,2,3],[1,0,2,3],[0,1,3,2],[1,0,3,2],[2,3,0,1],[3,2,0,1],[2,3,1,0],[3,2,1,0]].getD k []).getD j 0
def jM(k:Nat)(a:cK)(c:Nat):Nat:=
 if c==4 then if a then 5 else 4 else if c==5 then if a then 4 else 5
 else([[0,1,2,3],[1,0,2,3],[0,1,3,2],[1,0,3,2],[2,3,0,1],[2,3,1,0],[3,2,0,1],[3,2,1,0]].getD k []).getD c 0
def qa:bH (bH Nat):=[[0,2,1,3],[0,1,2,3],[0,1,4,5],[0,2,4,5],[0,4,1,5],[0,4,2,5],[0,1,2,4],[0,2,1,4]]
def qk:Nat->bH Nat|0=>[0,2]|1=>[1,3]|2=>[4,6]|3=>[5,7]|_=>[]
def pL(a c b d:Nat):cK:=
 if a==4 then false else if a==5 then true else if c==4 then false else if c==5 then true
 else if b==4 then false else if b==5 then true else if d==4 then false else d==5
lemma sl:([0,1,2,3,4,5]:bH Nat).all (λ x0=>([0,1,2,3,4,5]:bH Nat).all λ x1=>if x0==x1 then true else([0,1,2,3,4,5]:bH Nat).all λ x2=>if x0==x2||x1==x2 then true else([0,1,2,3,4,5]:bH Nat).all λ x3=>if x0==x3||x1==x3||x2==x3 then true else let xs:Nat->Nat|0=>x0|1=>x1|2=>x2|_=>x3;([0,1,2,3,4,5,6,7]:bH Nat).any λ kw=>let y0:=xs (iO kw 0);let c:=xs (iO kw 1);let d:=xs (iO kw 2);let f:=xs (iO kw 3);let a:=pL y0 c d f;(qk y0).any λ b=>
 qa.contains [jM b a y0,jM b a c,jM b a d,jM b a f])=true:=rfl
lemma rv{G:Z V}[aB G.A](C:hE G){cH:Y C.W4->B}(bE:aD C.H4 cH)(dO:bA C.H4 cH)(hu:∀i:aN,cH s(Sum.inr 0,C.uW i)=⟨i.1,aE⟩):∃c:Y V->B,aD G c/\bA G c:=by
 let ad:bN (aN):=aM 0 1;let ag:bN (aN):=aM 2 3;let ac:bN (aN):=aM 0 2*aM 1 3;let m:Fin 8->bN (aN)
  | 0=>1 | 1=>ad | 2=>ag | 3=>ad*ag
  | 4=>ac | 5=>ac*ad | 6=>ac*ag | 7=>ac*(ad*ag)
 let jG:bN B:=aM 0 1;let jZ:bN B:=aM 2 3;let ae:bN B:=aM 0 2*aM 1 3;let y:Fin 8->bN B
  | 0=>1 | 1=>jG | 2=>jZ | 3=>jG*jZ
  | 4=>ae | 5=>jG*ae | 6=>jZ*ae | 7=>(jG*jZ)*ae
 have a7:∀(k:Fin 8)(j:aN),(m k j).1=iO k.1 j.1:=D;have a6:∀(k:Fin 8)(l:cK)(c:B),((if l then aM (4:B) 5*y k else y k) c).1=jM k.1 l c.1:=D
 have z:∀j1 j2:aN,j1≠j2->cH s(Sum.inr 1,C.wW j1)≠cH s(Sum.inr 1,C.wW j2):=λ j1 j2 h=>
  bE _ _ _ (I (I ⟨j1,rfl⟩)) (I (I ⟨j2,rfl⟩)) (λ av=>h (C.jE (lo (fV av))))
 have ah:∀x:B,x.1∈([0,1,2,3,4,5]:bH Nat):=λ x=>by fin_cases x<;>decide
 set a:=cH s(Sum.inr 1,C.wW 0);set b:=cH s(Sum.inr 1,C.wW 1);set c:=cH s(Sum.inr 1,C.wW 2);set d:=cH s(Sum.inr 1,C.wW 3);have h1:=dP.l sl a.1 (ah a);have h2:=dP.l h1 b.1 (ah b);rw[dC (by simp[Fin.val_inj];exact z 0 1 D)]at h2;have h3:=dP.l h2 c.1 (ah c);rw[dC (by simp[Fin.val_inj];exact⟨z 0 2 D,z 1 2 D⟩)]at h3;have h4:=dP.l h3 d.1 (ah d);rw[dC (by simp[Fin.val_inj];exact⟨⟨z 0 3 D,z 1 3 D⟩,z 2 3 D⟩)]at h4;obtain⟨f,al,ar⟩:=gY.l h4;have aa:f<8:=by simp at al;omega
 obtain⟨g,p,aq⟩:=gY.l ar;have a9:g<8:=by unfold qk at p;split at p<;>simp at p<;>omega
 let ku:Fin 8:=⟨g,a9⟩;let kw:Fin 8:=⟨f,aa⟩;let xs:Nat->Nat|0=>a.1|1=>b.1|2=>c.1|_=>d.1;let l:=pL (xs (iO f 0)) (xs (iO f 1)) (xs (iO f 2)) (xs (iO f 3));let ab:Fin 8->Fin 8->bN (dH):=λ u w=>(if u.1<4 then 1 else aM 1 2)*(if w.1<4 then 1 else aM 3 4)
 let ao:=ab ku kw;let am:=m ku;let af:=m kw;let τ:bN B:=if l then aM (4:B) 5*y ku else y ku
 have q:∀u w:Fin 8,ab u w 0=0/\lX (ab u w) 1 2 (m u)/\lX (ab u w) 3 4 (m w):=D;have an:∀i:aN,τ ⟨(am i).1,aE⟩=⟨i.1,aE⟩:=λ i=>
  aT (by rw[a6,a7];exact(by decide:∀(u:Fin 8)(s:cK)(i:aN),jM u.1 s (iO u.1 i.1)=i.1) ku l i)
 obtain⟨C1,c1,ak,aj,az,au,_,_⟩:=C.o2 ao am af τ (q ku kw).1 (q ku kw).2.1 (q ku kw).2.2 bE dO;have a5:∀i:aN,c1 s(Sum.inr 0,C1.uW i)=⟨i.1,aE⟩:=λ i=>by rw[az i,hu (am i),an i]
 have aw:∀j:aN,(c1 s(Sum.inr 1,C1.wW j)).1=jM g l (xs (iO f j.1)):=λ j=>by
  rw[au j,a6];congr 1;have ay:(cH s(Sum.inr 1,C.wW (af j))).1=xs (af j).1:=by generalize af j=r;fin_cases r<;>rfl
  rw[ay,a7]
 have ai:=nM.l aq;simp only[qa,dW,fU,fH]at ai;let ys:=[jM g l (xs (iO f 0)),jM g l (xs (iO f 1)),
    jM g l (xs (iO f 2)),jM g l (xs (iO f 3))]
 have a8:∀(c0 o c2 c3:B),ys=[c0.1,o.1,c2.1,c3.1]->
   ∀j:aN,c1 s(Sum.inr 1,C1.wW j)=([c0,o,c2,c3]:bH B).getD j.1 0:=λ c0 o c2 c3 hl j=>by
  simp only[ys,List.cons.injEq,and_true]at hl;apply aT;rw[aw j];fin_cases j<;>simp[hl]
 have a4:∀(t:bX)(c0 o c2 c3:B),t.kL=true->t.eK=[c0,o,c2,c3]->t.jH=[]->t.l6=false->
   ys=[c0.1,o.1,c2.1,c3.1]->∃c:Y V->B,aD G c/\bA G c:=λ t c0 o c2 c3 b0 ax hm hf hl=>
  C1.l4 t b0 c1 ak aj a5 (ax▸a8 c0 o c2 c3 hl) (λ _ h=>by rw[hm]at h;exact nomatch h) (λ h=>by rw[hf]at h;exact Bool.noConfusion h)
 rcases ai with h|h|h|h|h|h|h|h;{exact rI C1 ak aj a5 (a8 0 2 1 3 h)};{exact rX C1 ak aj a5 (a8 0 1 2 3 h)};{exact a4 ow 0 1 4 5 (jB dM) rfl rfl rfl h};{exact a4 og 0 2 4 5 (jB dM) rfl rfl rfl h};{exact a4 oh 0 4 1 5 (jB dM) rfl rfl rfl h};{exact a4 on 0 4 2 5 (jB dM) rfl rfl rfl h};{exact a4 oj 0 1 2 4 (jB dM) rfl rfl rfl h};{exact a4 os 0 2 1 4 (jB dM) rfl rfl rfl h}
lemma rP{G:Z V}[aB G.A](J:∀w,G.degree w=4)(d:∀w,¬ lT G w){a b c x:V}(j:G.A a b)(i:G.A a c)(f:G.A b c)(k:x≠c)(l:G.A a x)(g:G.A b x):False:=by obtain⟨y,o,q,p,m,_⟩:=iD (J a) j i l f.ne g.ne k.s;exact d a ⟨y,c,b,x,q,o,p,f.ne.s,k.s,g.ne,m,i,j,l,f.s,g⟩
lemma rm{G:Z V}[aB G.A](J:∀w,G.degree w=4)(ih:gV (Fintype.card V))(a5:∀w,¬ lT G w){v:V}(b8:q9 G v):∃c:Y V->B,aD G c/\bA G c:=by
 obtain⟨v0,v1,v2,v3,a9,ae,a7,u,a4,t,q,p,o,m,l,aw⟩:=b8;have hn:∀{a b c d:V},a≠b->a≠c->a≠d->b≠c->b≠d->c≠d->G.A v a->G.A v b->G.A v c->G.A v d->G.A b c->¬ G.A c d:=λ{a b c d} a6 hac had hbc hbd hcd aa af hvc hvd hbc' hcd'=>a5 v ⟨a,b,c,d,a6,hac,had,hbc,hbd,hcd,aa,af,hvc,hvd,hbc',hcd'⟩
 have ao:=hn t.s a4.s a7.s u.s ae.s a9.s m o p q l.s;have aq:=hn ae a9 a7 u.s t a4 q o p m l.s;have aj:=hn a4.s t.s a7.s u a9.s ae.s m p o q l;have am:=hn a9 ae a7 u a4 t q p o m l;let aG:dH->V | 0=>v | 1=>v1 | 2=>v2 | 3=>v0 | 4=>v3;have eS:gT aG:=λ i j r=>by have:=q.ne;have:=p.ne;have:=o.ne;have:=m.ne;fin_cases i<;>fin_cases j<;>simp[aG]at r<;>first | rfl | exact P r bM | exact P r.s bM
 have ab:∀(a b c d:V),G.A v a->G.A v b->G.A a b->¬ G.A a c->¬ G.A a d->¬ G.A b c->¬ G.A b d->
   ∃f:aN->V,gT f/\(∀k:aN,f k≠v/\f k≠a/\f k≠b/\f k≠c/\f k≠d)/\
    G.neighborFinset a={v,b,f 0,f 1}/\G.neighborFinset b={v,a,f 2,f 3}:=λ a b c d aa af a6 ar an al ak=>by
  obtain⟨a1,a2,az,bg,ax,bm,u,ac,a8,b9⟩:=ms (J a) aa.s a6 af.ne;obtain⟨b1,b2,bj,bi,bl,be,bh,ad,ah,b3⟩:=ms (J b) af.s a6.s aa.ne;let f:aN->V | 0=>a1 | 1=>a2 | 2=>b1 | 3=>b2;have ai:∀{x y:V},x≠v->G.A a x->G.A b y->x≠y:=λ b4 b7 b6 h=>rP J a5 a6 aa.s af.s b4 b7 (h▸b6);have a4:=ai az ac ad;have bf:=ai az ac ah;have t:=ai ax a8 ad;have bk:=ai ax a8 ah;refine⟨f,λ i j r=>by fin_cases i<;>fin_cases j<;>simp[f]at r<;>first | rfl | exact P r bM | exact P r.s bM,
   λ k=>by fin_cases k<;>simp only[f]<;>refine⟨by assumption,?_,?_,?_,?_⟩<;>first | assumption | exact ac.ne.s | exact a8.ne.s | exact ad.ne.s | exact ah.ne.s | (intro h;subst h;first | exact ar ac | exact an ac | exact ar a8 | exact an a8 | exact al ad | exact ak ad | exact al ah | exact ak ah),
   b9,b3⟩
 obtain⟨U,kg,av,eL,fS⟩:=ab v1 v2 v0 v3 p o l ao aq aj am;obtain⟨W,jE,au,jg,jf⟩:=ab v0 v3 v1 v2 q m aw.s (λ h=>ao h.s) (λ h=>aj h.s) (λ h=>aq h.s) (λ h=>am h.s);let C:hE G:=⟨aG,U,W,J,eS,kg,jE,
  λ i j=>by have:=av j;fin_cases i<;>simp only[aG]<;>first | exact this.1.s | exact this.2.1.s | exact this.2.2.1.s | exact this.2.2.2.1.s | exact this.2.2.2.2.s,
  λ i j=>by have:=au j;fin_cases i<;>simp only[aG]<;>first | exact this.1.s | exact this.2.2.2.1.s | exact this.2.2.2.2.s | exact this.2.1.s | exact this.2.2.1.s,
  lK (J v) u a9.s a4 ae.s t a7 p o q m,eL,fS,jg,jf⟩
 obtain⟨b0,ag,ay⟩:=ih C.W4 C.H4 C.ra C.p8;have g:∀i1 i2:aN,i1≠i2->b0 s(Sum.inr 0,C.uW i1)≠b0 s(Sum.inr 0,C.uW i2):=λ i1 i2 h=>
  ag _ _ _ (I (O ⟨i1,rfl⟩)) (I (O ⟨i2,rfl⟩)) (λ b5=>h (C.kg (lo (fV b5))))
 obtain⟨σ,bc,bd,ba,bb⟩:=j6 (g 0 1 D) (g 0 2 D) (g 0 3 D) (g 1 2 D) (g 1 3 D) (g 2 3 D) (x:=0) (y:=1) (z:=2) (w:=3) D D D D D D
 exact rv C (cT σ ag) (fN σ ag ay) (λ i=>by fin_cases i<;>assumption)
end Case4
end H1Proof
namespace H1Proof
section Case5
variable {V:Type} [cL V] [bW V]
lemma ns{G:Z V}[aB G.A](J:∀w,G.degree w=4)(d:∀w,¬ lT G w){a b c x:V}(j:G.A a b)(i:G.A a c)(f:G.A b c)(k:x≠c)(l:G.A a x):¬ G.A b x:=λ g=>by
 obtain⟨y,o,q,p,m,_⟩:=iD (J a) j i l f.ne g.ne k.s
 exact d a ⟨y,c,b,x,q,o,p,f.ne.s,k.s,g.ne,m,i,j,l,f.s,g⟩
abbrev E5:bH (Nat × Nat):=[(0,1),(0,2),(1,2),(1,3),(1,4),(2,5),(2,6),(0,7),(0,8)]
def oa(c78:B)(b:bH (Nat × Nat × B))(a:bH (Nat × B))(cV:bH (B × B × Nat × Nat)):bJ:=⟨3,6,1,b,[(9,3,0),(9,4,1),(9,5,2),(9,6,3),(7,8,c78)],a,cV⟩
structure o7 (G:SimpleGraph V) [DecidableRel G.Adj] where
 R:aL G 3 6 1
 nY:R.gH=[(9,3),(9,4),(9,5),(9,6),(7,8)]
 dI:∀u w,R.Q.A u w->¬ R.bB.A (R.ι u) (R.ι w)
 fI:∀u w,R.aX.A u w↔
  ∃p∈E5,∃(h1:p.1<9)(h2:p.2<9),(u=R.L ⟨p.1,h1⟩/\w=R.L ⟨p.2,h2⟩)\/(u=R.L ⟨p.2,h2⟩/\w=R.L ⟨p.1,h1⟩)
 eA:∀bi:B,R.Q.degree (R.aH bi)<=3
structure bD (G:SimpleGraph V) [DecidableRel G.Adj] (c78:Fin 6) where
 C:o7 G
 cH:Y C.R.W->B
 bE:aD C.R.H cH
 dO:bA C.R.H cH
 ls:∀i:aN,cH s(C.R.v 9,C.R.vH ⟨3+i.1,aE⟩)=⟨i.1,aE⟩
 n6:cH s(C.R.v 7,C.R.v 8)=c78
namespace bD
variable {G:Z V} [aB G.A]{c78:B}
abbrev dZ(S:bD G c78):Y V->B:=cQ S.C.R S.cH
def aI(S:bD G c78)(a:B):aA B:=F S.C.R.Q S.dZ (S.C.R.aH a)
def dN(S:bD G c78)(a b d c:B):Prop:=(X S.C.R.Q S.dZ a b).aC (S.C.R.aH d) (S.C.R.aH c)
lemma mj(S:bD G c78)(i:aN):S.C.R.bB.A (S.C.R.v 9) (S.C.R.vH ⟨3+i.1,aE⟩):=eY S.C.R (by rw[S.C.nY];fin_cases i<;>decide) _ _
lemma o6(S:bD G c78):S.C.R.bB.A (S.C.R.v 7) (S.C.R.v 8):=eY S.C.R (by rw[S.C.nY];decide) _ _
lemma hI(S:bD G c78)(a:B):(S.aI a).card<=3:=by unfold aI dZ;rw[jj S.C.R S.bE a];exact S.C.eA a
lemma rd(S:bD G c78):aD S.C.R.Q S.dZ:=λ x y z a b c=>
 S.bE _ _ _ (S.C.R.iC x y a) (S.C.R.iC x z b) (λ h=>c (S.C.R.hι_inj y z (λ i=>by simpa[aL.L,i.2] using a.2.2 i)
  (λ i=>by simpa[aL.L,i.2] using b.2.2 i) h))
lemma gQ(S:bD G c78){a b d g:B}(j:a∉S.aI d)(k:S.dN a b d g)(i:d≠g:=by decide) :
  b∈S.aI d:=by
 obtain⟨p⟩:=k;have f:S.C.R.aH d≠S.C.R.aH g:=λ h=>i (S.C.R.hF h);generalize hu:S.C.R.aH d=u at p;generalize hv:S.C.R.aH g=v at p;cases p with
 | nil=>exact P (hu.t hv.s) f
 | cons c _=>
  subst hu;exact c.2.e (λ h=>P (aF.r ⟨_,c.1,h⟩) j) (λ h=>aF.r ⟨_,c.1,h⟩)
lemma pw(S:bD G c78){a b d c:B}(h:S.dN a b d c):S.dN b a d c:=by
 have:X S.C.R.Q S.dZ a b=X S.C.R.Q S.dZ b a:=by ext u w;simp only[X];exact⟨λ⟨h1,h2⟩=>⟨h1,h2.s⟩,λ⟨h1,h2⟩=>⟨h1,h2.s⟩⟩
 rw[dN,<-this];exact h
lemma nr(S:bD G c78){a b c d f:B}(h1:a∉S.aI c\/b∉S.aI c)(h2:a∉S.aI d\/b∉S.aI d)(h3:a∉S.aI f\/b∉S.aI f)(i:S.dN a b c d)(g:c≠d:=by decide)(hik:c≠f:=by decide)(hjk:d≠f:=by decide):¬ S.dN a b c f:=
 pZ S.rd (λ h=>g (S.C.R.hF h)) (λ h=>hik (S.C.R.hF h)) (λ h=>hjk (S.C.R.hF h)) h1 h2 h3 i
lemma fY(S:bD G c78)(i:aN):(⟨i.1,aE⟩:B)∉S.aI ⟨i.1,aE⟩:=by
 have a:S.C.R.eE ⟨i.1,aE⟩=S.C.R.vH ⟨3+i.1,aE⟩:=by simp[aL.vH,show ¬(3+i.1<3) by omega,show 3+i.1<9 by omega]
 have h:=lJ S.C.R S.C.dI S.bE ⟨i.1,aE⟩ (a.s▸(S.mj i).s);rw[a,aJ,S.ls i]at h;exact h
lemma pn(S:bD G c78):c78∉S.aI 4:=by
 have a:S.C.R.eE 4=S.C.R.v 7:=by simp[aL.vH]
 have h:=lJ S.C.R S.C.dI S.bE 4 (a.s▸S.o6);rw[a,S.n6]at h;exact h
lemma l3(S:bD G c78):c78∉S.aI 5:=by
 have a:S.C.R.eE 5=S.C.R.v 8:=by simp[aL.vH]
 have h:=lJ S.C.R S.C.dI S.bE 5 (a.s▸S.o6.s);rw[a,aJ,S.n6]at h;exact h
lemma f1{S:bD G c78}{a b:B}{i j:Nat}{c:i<6}{d:j<6}(h:¬ S.dN a b ⟨i,c⟩ ⟨j,d⟩):∀f∈[(a,b,i,j)],(h1:f.2.2.1<6)->(h2:f.2.2.2<6)->¬ S.dN f.1 f.2.1 ⟨f.2.2.1,h1⟩ ⟨f.2.2.2,h2⟩:=λ _ hf _ _=>by simp at hf;subst hf;exact h
lemma f2{S:bD G c78}{a1 b1 a2 b2:B}{c i g a:Nat}{k:c<6}{j:i<6}{b:g<6}{d:a<6}(h1:¬ S.dN a1 b1 ⟨c,k⟩ ⟨i,j⟩)(h2:¬ S.dN a2 b2 ⟨g,b⟩ ⟨a,d⟩):∀f∈[(a1,b1,c,i),(a2,b2,g,a)],(p1:f.2.2.1<6)->(p2:f.2.2.2<6)->¬ S.dN f.1 f.2.1 ⟨f.2.2.1,p1⟩ ⟨f.2.2.2,p2⟩:=λ _ hf _ _=>by simp at hf;rcases hf with rfl|rfl;exact h1;exact h2
lemma ap (S:bD G c78) (cs:bH B) (m0:Nat:=63) (m1:Nat:=63) (m2:Nat:=63) (m4:Nat:=63) (m5:Nat:=63)
  (h0:∀c:B,(m0 >>> c.1)&&&1==0->c∉S.aI 0:=by exact hR)
  (h1:∀c:B,(m1 >>> c.1)&&&1==0->c∉S.aI 1:=by exact hR)
  (h2:∀c:B,(m2 >>> c.1)&&&1==0->c∉S.aI 2:=by exact hR)
  (h4:∀c:B,(m4 >>> c.1)&&&1==0->c∉S.aI 4:=by exact hR)
  (h5:∀c:B,(m5 >>> c.1)&&&1==0->c∉S.aI 5:=by exact hR)
  (cV:bH (B × B × Nat × Nat):=[])
  (hforb:∀f∈cV,(p1:f.2.2.1<6)->(p2:f.2.2.2<6)->¬ S.dN f.1 f.2.1 ⟨f.2.2.1,p1⟩ ⟨f.2.2.2,p2⟩:=by intro _ h _ _;nomatch h)
  (hok:(oa c78 (jk E5 cs) (kC [m0,m1,m2,63,m4,m5]) cV).check=true:=by rfl)
  (hsame:jz E5 (jk E5 cs)=true:=by rfl) :
  ∃c:Y V->B,aD G c/\bA G c:=
 S.C.R.je (oa c78 (jk E5 cs) (kC [m0,m1,m2,63,m4,m5]) cV) rfl rfl rfl hok S.C.dI S.bE S.dO (k6 S.C.fI hsame)
  (λ ed hed _ _=>by
   simp only[oa,dW,fU,fH]at hed;rcases hed with rfl|rfl|rfl|rfl|rfl;{exact⟨S.mj 0,S.ls 0⟩};{exact⟨S.mj 1,S.ls 1⟩};{exact⟨S.mj 2,S.ls 2⟩};{exact⟨S.mj 3,S.ls 3⟩}
   · exact⟨S.o6,S.n6⟩)
  (nq [m0,m1,m2,63,m4,m5] rfl (C:=S.aI) λ i=>by fin_cases i;exact h0;exact h1;exact h2;exact hR;exact h4;exact h5)
  hforb
def iB(a:bN (fB))(b:bN B)(k:Nat):Nat:=if h1:k<3 then(a ⟨k,h1⟩).1 else if h2:k<9 then 3+(b ⟨k - 3,aE⟩).1 else k
lemma tr (S:bD G c78) (o:bN (fB)) (c:bN B) (τ:bN B) (ak:∀p∈E5,(iB o c p.1,iB o c p.2)∈E5\/(iB o c p.2,iB o c p.1)∈E5:=by decide)
   (hloc_s:∀p∈E5,(iB o.s c.s p.1,iB o.s c.s p.2)∈E5\/(iB o.s c.s p.2,iB o.s c.s p.1)∈E5:=by decide)
   (hadd:∀q:B,(q.1<4↔(c q).1<4)/\(q=4\/q=5↔c q=4\/c q=5):=by intro q;fin_cases q<;>decide)
   (hτ:∀i:aN,τ (c ⟨i.1,aE⟩)=⟨i.1,aE⟩:=by intro i;fin_cases i<;>decide) :
   ∃S':bD G (τ c78),(∀q:B,S'.aI q=(S.aI (c q)).image τ)/\
     (∀a b q bj,S'.dN (τ a) (τ b) q bj↔S.dN a b (c q) (c bj)):=by
 let f:aL G 3 6 1:={
   aG:=λ i=>S.C.R.aG (o i),aH:=λ j=>S.C.R.aH (c j)
   eS:=λ _ _ h=>o.i (S.C.R.eS h)
   hF:=λ _ _ h=>c.i (S.C.R.hF h)
   hN:=λ i j=>S.C.R.hN (o i) (c j)
   kP:=by decide,lr:=D
   gH:=[(9,3),(9,4),(9,5),(9,6),(7,8)],kJ:=by decide}
 have l:∀x:V,(∀i:fB,x≠f.aG i)↔(∀i:fB,x≠S.C.R.aG i):=λ x=>
   ⟨λ h i=>by simpa[f] using h (o.s i),λ h i=>h (o i)⟩
 have a6:f.Q=S.C.R.Q:=by ext u w;simp only[aL.Q,l]
 have an:f.aX=S.C.R.aX:=by
   ext u w;simp only[aL.aX];exact⟨λ⟨h1,h2⟩=>⟨h1,h2.imp (λ⟨i,hi⟩=>⟨o i,hi⟩) (λ⟨i,hi⟩=>⟨o i,hi⟩)⟩,
        λ⟨h1,h2⟩=>⟨h1,h2.imp (λ⟨i,hi⟩=>⟨o.s i,by simpa[f] using hi⟩) (λ⟨i,hi⟩=>⟨o.s i,by simpa[f] using hi⟩)⟩⟩
 let eW:f.W ≃ S.C.R.W:=⟨λ | .inl ⟨x,hx⟩=>.inl ⟨x,(l x).l hx⟩ | .inr k=>.inr k,
   λ | .inl ⟨x,hx⟩=>.inl ⟨x,(l x).r hx⟩ | .inr k=>.inr k,
   λ x=>by cases x<;>rfl,λ x=>by cases x<;>rfl⟩
 have a7:∀q:B,eW (f.vH ⟨3+q.1,aE⟩)=S.C.R.vH ⟨3+(c q).1,aE⟩:=λ q=>by
   have h1:f.vH ⟨3+q.1,aE⟩=f.eE q:=(by simp[aL.vH,show ¬(3+q.1<3) by omega,show 3+q.1<9 by omega]);have h2:S.C.R.vH ⟨3+(c q).1,aE⟩=S.C.R.eE (c q):=(by simp[aL.vH,show ¬(3+(c q).1<3) by omega,show 3+(c q).1<9 by omega]);rw[h1,h2];rfl
 have ao:(c 4=4/\c 5=5)\/(c 4=5/\c 5=4):=by have h4:=(hadd 4).2.l (O rfl);have h5:=(hadd 5).2.l (I rfl);have am:c 4≠c 5:=λ h=>P (c.i h) D;rcases h4 with h4 | h4<;>rcases h5 with h5 | h5<;>first | exact P (h4.t h5.s) am | exact O ⟨h4,h5⟩ | exact I ⟨h4,h5⟩
 have t:∀(R0:aL G 3 6 1),R0.gH=[(9,3),(9,4),(9,5),(9,6),(7,8)]->
     ∀a b:R0.W,R0.bB.A a b↔(∃i:aN,s(a,b)=s(R0.v 9,R0.vH ⟨3+i.1,aE⟩))\/
       s(a,b)=s(R0.v 7,R0.v 8):=λ R0 ai a b=>by
   constructor
   {
    rintro⟨p,hp,h1,h2,hc⟩;rw[ai]at hp;simp only[dW,fU,fH]at hp;have hs:s(a,b)=s(R0.vH ⟨p.1,h1⟩,R0.vH ⟨p.2,h2⟩):=bY.r hc;rcases hp with rfl|rfl|rfl|rfl|rfl;{exact O ⟨0,hs⟩};{exact O ⟨1,hs⟩};{exact O ⟨2,hs⟩};{exact O ⟨3,hs⟩};{exact I hs}};{
    rintro(⟨i,hs⟩|hs);{rw[bY]at hs;exact⟨(9,3+i.1),by rw[ai];fin_cases i<;>decide,aE,aE,hs⟩};{rw[bY]at hs;exact⟨(7,8),by rw[ai];simp,D,D,hs⟩}}
 have a9:s(eW (f.v 7),eW (f.v 8))=s(S.C.R.v 7,S.C.R.v 8):=by
   have h7:=a7 4;have h8:=a7 5;rcases ao with⟨h4,h5⟩|⟨h4,h5⟩<;>simp only[h4,h5]at h7 h8
   {exact congrArg₂ (λ x y=>s(x,y)) h7 h8};{exact(congrArg₂ (λ x y=>s(x,y)) h7 h8).t aJ}
 have aa:eW (f.v 9)=S.C.R.v 9:=rfl;have a5:∀x y:f.W,f.bB.A x y↔S.C.R.bB.A (eW x) (eW y):=λ x y=>by
   rw[t f rfl,t S.C.R S.C.nY];constructor
   {
    rintro(⟨i,hs⟩|hs);{refine O ⟨⟨(c ⟨i.1,aE⟩).1,(hadd ⟨i.1,aE⟩).1.l i.2⟩,?_⟩;have h1:=aU (Sym2.map eW) hs;rwa[iU,iU,aa,a7 ⟨i.1,aE⟩]at h1};{refine I ?_;have h1:=aU (Sym2.map eW) hs;rwa[iU,iU,a9]at h1}};{
    rintro(⟨i,hs⟩|hs)
    {
     have hj:(c.s ⟨i.1,aE⟩).1<4:=(by have h1:=(hadd (c.s ⟨i.1,aE⟩)).1;rw[oX]at h1;exact h1.r i.2);have hb:=a7 (c.s ⟨i.1,aE⟩);simp only[oX]at hb;refine O ⟨⟨(c.s ⟨i.1,aE⟩).1,hj⟩,nR eW.injective ?_⟩;rw[iU,iU,aa,hb];exact hs}
    {refine I (nR eW.injective ?_);rw[iU,iU,a9];exact hs}}
 have ab:∀x y:f.W,f.H.A x y↔S.C.R.H.A (eW x) (eW y):=λ x y=>by cases x<;>cases y<;>exact or_congr (by simp[eW,aL.Q,l]) (a5 _ _)
 have a4:∀u(hu:∀i,u≠f.aG i),eW (f.ι u)=S.C.R.ι u:=λ u hu=>by rw[aL.ι,cF hu,aL.ι,cF ((l u).l hu)];rfl
 have ad:∀u w,f.Q.A u w->¬ f.bB.A (f.ι u) (f.ι w):=λ u w r ha=>
   S.C.dI u w (a6▸r) (by rw[<-a4 u r.2.1,<-a4 w r.2.2];exact(a5 _ _).l ha)
 have a8:∀(qD:bN (fB))(qB:bN B)(Ra Rb:aL G 3 6 1),(∀i,Ra.aG i=Rb.aG (qD i))->(∀j,Ra.aH j=Rb.aH (qB j))->(∀p∈E5,(iB qD qB p.1,iB qD qB p.2)∈E5\/(iB qD qB p.2,iB qD qB p.1)∈E5)->
     ∀u w,(∃p∈E5,∃(h1:p.1<9)(h2:p.2<9),(u=Ra.L ⟨p.1,h1⟩/\w=Ra.L ⟨p.2,h2⟩)\/(u=Ra.L ⟨p.2,h2⟩/\w=Ra.L ⟨p.1,h1⟩))->
       (∃p∈E5,∃(h1:p.1<9)(h2:p.2<9),(u=Rb.L ⟨p.1,h1⟩/\w=Rb.L ⟨p.2,h2⟩)\/(u=Rb.L ⟨p.2,h2⟩/\w=Rb.L ⟨p.1,h1⟩)):=by
   intro qD qB Ra Rb hD hB hl u w ⟨p,hp,h1,h2,hc⟩;have hm:∀(k:Nat)(hk:k<9),iB qD qB k<9/\Ra.L ⟨k,hk⟩=Rb.L ⟨iB qD qB k,by unfold iB;split_ifs<;>omega⟩:=λ k hk=>by
     unfold iB;split_ifs with a1 a2;{exact⟨aE,by simp[aL.L,a1,hD]⟩};{
      refine⟨aE,?_⟩;simp only[aL.L,a1,↓reduceDIte,show ¬(3+(qB ⟨k - 3,aE⟩).1<3) by omega,hB]
      exact aU Rb.aH (aT dM)}
   have ae:=hm p.1 h1;have af:=hm p.2 h2;rcases hl p hp with hq|hq;{exact⟨_,hq,ae.1,af.1,hc.imp (λ⟨hu,hw⟩=>⟨hu.t ae.2,hw.t af.2⟩) (λ⟨hu,hw⟩=>⟨hu.t af.2,hw.t ae.2⟩)⟩};{exact⟨_,hq,af.1,ae.1,hc.e (λ⟨hu,hw⟩=>I ⟨hu.t ae.2,hw.t af.2⟩) (λ⟨hu,hw⟩=>O ⟨hu.t af.2,hw.t ae.2⟩)⟩}
 have ag:∀u w,f.aX.A u w↔∃p∈E5,∃(h1:p.1<9)(h2:p.2<9),
     (u=f.L ⟨p.1,h1⟩/\w=f.L ⟨p.2,h2⟩)\/(u=f.L ⟨p.2,h2⟩/\w=f.L ⟨p.1,h1⟩):=λ u w=>by
   rw[an,S.C.fI];exact⟨a8 o.s c.s S.C.R f (λ i=>by simp[f]) (λ j=>by simp[f]) hloc_s u w,
        a8 o c f S.C.R (λ _=>rfl) (λ _=>rfl) ak u w⟩
 let C':o7 G:=⟨f,rfl,ad,ag,λ q=>by
   have:f.Q.degree (f.aH q)=S.C.R.Q.degree (S.C.R.aH (c q)):=(by rw[<-aR,<-aR];congr 1;ext w;simp[a6];rfl);rw[this];exact S.C.eA (c q)⟩
 let av:Y f.W->B:=bP τ (λ e=>S.cH (e.map eW));have ac:aD f.H (λ e=>S.cH (e.map eW)):=λ a b d al au aq=>
   S.bE _ _ _ ((ab a b).l al) ((ab a d).l au) (λ h=>aq (eW.injective h))
 have ah:bA f.H (λ e=>S.cH (e.map eW)):=λ x p hp=>by
   let aj:f.H ≃g S.C.R.H:=⟨eW,(ab _ _).s⟩;have:p.edges.map (λ e=>S.cH (e.map eW))=(p.map aj.toHom).edges.map S.cH:=(by simp[nJ,nS,aj,nT]);rw[this];exact S.dO _ _ (hp.map aj.i)
 let S':bD G (τ c78):=⟨C',av,cT τ ac,fN τ ac ah,
   λ i=>by change τ (S.cH s(eW _,eW _))=_;rw[aa,a7 ⟨i.1,aE⟩];rw[S.ls ⟨(c ⟨i.1,aE⟩).1,(hadd ⟨i.1,aE⟩).1.l i.2⟩];exact hτ i,
   by change τ (S.cH (Sym2.map eW _))=_;rw[Sym2.map_pair_eq,a9,S.n6]⟩
 have m:∀u w,f.Q.A u w->S'.dZ s(u,w)=τ (S.dZ s(u,w)):=λ u w r=>by change τ (S.cH s(eW (f.ι u),eW (f.ι w)))=τ (S.cH s(S.C.R.ι u,S.C.R.ι w));rw[a4 u r.2.1,a4 w r.2.2]
 refine⟨S',λ q=>?_,λ a b q bj=>?_⟩
 {
  ext col;simp only[aI,dE,aF];constructor;{rintro⟨z,hz,ar⟩;exact⟨S.dZ s(S.C.R.aH (c q),z),⟨z,a6▸hz,rfl⟩,(m _ _ hz).s.t ar⟩};{rintro⟨_,⟨z,hz,rfl⟩,rfl⟩;exact⟨z,a6.s▸hz,m _ _ (a6.s▸hz)⟩}};{
  have hB:X f.Q S'.dZ (τ a) (τ b)=X S.C.R.Q S.dZ a b:=by
    ext u w;simp only[X];constructor
    {
     rintro⟨r,hc|hc⟩<;>rw[m _ _ r]at hc
     {exact⟨a6▸r,O (τ.injective hc)⟩};{exact⟨a6▸r,I (τ.injective hc)⟩}};{
     rintro⟨r,hc|hc⟩;{exact⟨a6.s▸r,O ((m _ _ (a6.s▸r)).t (aU τ hc))⟩};{exact⟨a6.s▸r,I ((m _ _ (a6.s▸r)).t (aU τ hc))⟩}}
  change (X f.Q S'.dZ (τ a) (τ b)).aC (S.C.R.aH (c q)) (S.C.R.aH (c bj))↔_;rw[hB];rfl}
lemma jw{i:B}{S:bD G c78}{g:bD G i}{d f:bN B}(b:∀a,g.aI a=(S.aI (d a)).image f){a x:B}(j:x∉S.aI (d a)):f x∉g.aI a:=λ h=>by rw[b a]at h;exact fF f rfl j h
lemma js{j:B}{S:bD G c78}{i:bD G j}{d g:bN B}(b:∀a,i.aI a=(S.aI (d a)).image g){a:B}{x y:B}(k:x∉S.aI (d a))(f:g x=y:=by decide):y∉i.aI a:=f▸jw b k
lemma jV{j:B}{S:bD G c78}{i:bD G j}{d g:bN B}(b:∀a,i.aI a=(S.aI (d a)).image g){a:B}{x y:B}(k:x∈S.aI (d a))(f:g x=y:=by decide):y∈i.aI a:=by rw[b a];exact dE.r ⟨x,k,f⟩
end bD
lemma pD{G:Z V}[aB G.A](S:bD G 0)(j:(1:B)∉S.aI 4):∃c:Y V->B,aD G c/\bA G c:=by
 have ai:∀(a:bD G 0),(1:B)∉a.aI 4->(2:B)∈a.aI 4->(2:B)∉a.aI 5->a.dN 1 2 1 4->
     ∃c:Y V->B,aD G c/\bA G c:=λ a f ab o af=>by
   have m:=a.nr (O f) (O (a.fY 1)) (I o) af.s;by_cases l:(3:B)∉a.aI 4;{exact a.ap [3,0,4,0,1,2,3,1,2] (m4:=53) (m5:=59) (h4:=k9 f l) (h5:=cI o) (cV:=[(1,2,4,5)]) (hforb:=bD.f1 m)};by_cases i:(4:B)∉a.aI 4;{exact a.ap [4,0,5,0,1,2,3,1,2] (m4:=45) (m5:=59) (h4:=k9 f i) (h5:=cI o) (cV:=[(1,2,4,5)]) (hforb:=bD.f1 m)};push Not at l i;have a8:(5:B)∉a.aI 4:=(by rw[fZ (a.hI 4) ab l i];decide);obtain⟨S',b,r⟩:=a.tr 1 1 (aM 4 5);exact S'.ap [4,0,5,0,1,2,3,1,2] (m4:=45) (m5:=59) (h4:=k9 (bD.jw b f) (bD.jw b a8)) (h5:=cI (bD.jw b o)) (cV:=[(1,2,4,5)]) (hforb:=bD.f1 λ h=>m ((r 1 2 4 5).l h))
 have ah:∀(a:bD G 0),(1:B)∉a.aI 4->(2:B)∉a.aI 4->(2:B)∈a.aI 5->
     ∃c:Y V->B,aD G c/\bA G c:=λ a f p d=>by
   by_cases l:(3:B)∉a.aI 5;{exact a.ap [3,1,4,0,1,2,3,2,0] (m4:=57) (m5:=55) (h4:=k9 f p) (h5:=cI l)};by_cases i:(4:B)∉a.aI 5;{exact a.ap [4,1,5,0,1,2,3,2,0] (m4:=57) (m5:=47) (h4:=k9 f p) (h5:=cI i)};push Not at l i;have a8:(5:B)∉a.aI 5:=(by rw[fZ (a.hI 5) d l i];decide);obtain⟨S',b,_⟩:=a.tr 1 1 (aM 4 5);exact S'.ap [4,1,5,0,1,2,3,2,0] (m4:=57) (m5:=47) (h4:=k9 (bD.jw b f) (bD.jw b p)) (h5:=cI (bD.jw b a8))
 have k:∀(a:bD G 0),(1:B)∉a.aI 4->
     ((2:B)∈a.aI 4/\(2:B)∈a.aI 5)\/∃c:Y V->B,aD G c/\bA G c:=λ a f=>by
   by_cases a6:a.dN 1 2 1 4
   {
    have g:=a.gQ f a6.s;by_cases d:(2:B)∈a.aI 5;· exact O ⟨g,d⟩
    exact I (ai a f g d a6)}
   by_cases ad:a.dN 0 2 0 5
   {
    have d:=a.gQ a.l3 ad.s;by_cases g:(2:B)∈a.aI 4;· exact O ⟨g,d⟩
    exact I (ah a f g d)}
   exact I (a.ap [2,5,4,0,1,2,3,1,0] (m4:=61) (h4:=cI f) (cV:=[(1,2,1,4),(0,2,0,5)]) (hforb:=bD.f2 a6 ad))
 rcases k S j with⟨g,d⟩|x
 {
  obtain⟨S2,u,_⟩:=S.tr 1 (aM 2 3) (aM 2 3);rcases k S2 (bD.js u j) with⟨a4,z⟩|x
  {
   have q:∀bi:B,aM (2:B) 3 bi=bi->(2:B)∈S2.aI bi->(3:B)∈S.aI bi:=λ bi ag hm=>by obtain⟨t,ht,h⟩:=dE.l (by rw[<-ag,<-u bi];exact hm:(2:B)∈(S.aI bi).image (aM 2 3));rwa[(aM (2:B) 3).i (h.t (by decide:(2:B)=aM 2 3 3))]at ht
   have a5:=q 4 rfl a4;have y:=q 5 rfl z;have aa:∀(a:bD G 0),(1:B)∉a.aI 4->(4:B)∉a.aI 4->(2:B)∈a.aI 5->(3:B)∈a.aI 5->
      ∃c:Y V->B,aD G c/\bA G c:=λ a f i ae ac=>by
     by_cases s:a.dN 0 5 0 5;{have aj:a.aI 5={2,3,5}:=fZ (a.hI 5) ae ac (a.gQ a.l3 s.s);have a7:=a.nr (O (a.fY 0)) (O a.l3) (O a.pn) s;exact a.ap [5,1,4,0,1,2,3,0,4] (m4:=45) (m5:=44) (h4:=k9 f i) (h5:=bS aj) (cV:=[(0,5,0,4)]) (hforb:=bD.f1 a7)};{exact a.ap [5,1,4,0,1,2,3,4,0] (m4:=45) (h4:=k9 f i) (cV:=[(0,5,0,5)]) (hforb:=bD.f1 s)}
   by_cases w:(4:B)∉S.aI 4;· exact aa S j w d y
   push Not at w;have a9:(5:B)∉S.aI 4:=(by rw[fZ (S.hI 4) g a5 w];decide);obtain⟨S',b,_⟩:=S.tr 1 1 (aM 4 5);exact aa S' (bD.js b j) (bD.js b a9) (bD.jV b d) (bD.jV b y)}
  {exact x}}
 {exact x}
lemma nm{G:Z V}[aB G.A](S:bD G 0)(s:(1:B)∈S.aI 4)(m:(1:B)∈S.aI 5)(d:(2:B)∉S.aI 4):∃c:Y V->B,aD G c/\bA G c:=by
 by_cases f:S.dN 0 3 0 5
 {
  have q:=S.gQ S.l3 f.s;have j:=S.nr (O (S.fY 0)) (O S.l3) (O S.pn) f;by_cases g:(4:B)∉S.aI 5;{exact S.ap [3,1,5,0,1,2,3,0,4] (m4:=59) (m5:=47) (h4:=cI d) (h5:=cI g) (cV:=[(0,3,0,4)]) (hforb:=bD.f1 j)};push Not at g;have i:(5:B)∉S.aI 5:=by rw[fZ (S.hI 5) m q g];decide
  obtain⟨t,b,a⟩:=S.tr 1 1 (aM 4 5);exact t.ap [3,1,5,0,1,2,3,0,4] (m4:=59) (m5:=47) (h4:=cI (bD.jw b d))
    (h5:=cI (bD.jw b i)) (cV:=[(0,3,0,4)]) (hforb:=bD.f1 λ h=>j ((a 0 3 0 4).l h))}
 by_cases o:S.dN 1 2 2 4
 {
  by_cases k:S.dN 2 4 2 4
  {
   by_cases l:S.dN 2 5 2 4
   {
    have p:S.aI 2={1,4,5}:=fZ (S.hI 2) (S.gQ (S.fY 2) (S.pw o)) (S.gQ (S.fY 2) k) (S.gQ (S.fY 2) l)
    have r:S.aI 4={1,4,5}:=fZ (S.hI 4)
      s (S.gQ d k.s) (S.gQ d l.s)
    by_cases g:(4:B)∉S.aI 5;{exact S.ap [3,4,2,0,1,0,3,2,0] (m2:=50) (m4:=50) (m5:=47) (h2:=bS p) (h4:=bS r) (h5:=cI g) (cV:=[(0,3,0,5)]) (hforb:=bD.f1 f)};by_cases i:(5:B)∉S.aI 5
    {
     obtain⟨t,b,a⟩:=S.tr 1 1 (aM 4 5);exact t.ap [3,4,2,0,1,0,3,2,0] (m2:=50) (m4:=50) (m5:=47) (h2:=bS (by rw[b 2,show(1:bN B) 2=2 from rfl,p];decide:_=({1,4,5}:aA B))) (h4:=bS (by rw[b 4,show(1:bN B) 4=4 from rfl,r];decide:_=({1,4,5}:aA B)))
       (h5:=cI (bD.jw b i)) (cV:=[(0,3,0,5)]) (hforb:=bD.f1 λ h=>f ((a 0 3 0 5).l h))}
    push Not at g i;have u:S.aI 5={1,4,5}:=fZ (S.hI 5) m g i;exact S.ap [5,0,4,0,1,2,3,2,3] (m2:=50) (m4:=50) (m5:=50) (h2:=bS p) (h4:=bS r) (h5:=bS u)};{
    obtain⟨t,b,a⟩:=S.tr 1 1 (aM 4 5);exact t.ap [3,4,5,0,1,2,3,2,0] (m4:=59) (h4:=cI (bD.jw b d))
      (cV:=[(0,3,0,5),(2,4,2,4)]) (hforb:=bD.f2 (λ h=>f ((a 0 3 0 5).l h)) (λ h=>l ((a 2 5 2 4).l h)))}}
  {exact S.ap [3,4,5,0,1,2,3,2,0] (m4:=59) (h4:=cI d) (cV:=[(0,3,0,5),(2,4,2,4)]) (hforb:=bD.f2 f k)}}
 {exact S.ap [3,1,4,0,1,2,3,2,0] (m4:=59) (h4:=cI d) (cV:=[(0,3,0,5),(1,2,2,4)]) (hforb:=bD.f2 f o)}
lemma ny{G:Z V}[aB G.A](S:bD G 0):∃c:Y V->B,aD G c/\bA G c:=by
 by_cases b:(1:B)∉S.aI 4;· exact pD S b
 by_cases d:(1:B)∉S.aI 5;{obtain⟨o,a,_⟩:=S.tr 1 (aM 4 5) 1;exact pD o (bD.js a d)};push Not at b d;by_cases j:(2:B)∉S.aI 4;· exact nm S b d j
 by_cases g:(3:B)∉S.aI 4;{obtain⟨o,a,_⟩:=S.tr 1 (aM 2 3) (aM 2 3);exact nm o (bD.jV a b) (bD.jV a d) (bD.js a g)};by_cases i:(2:B)∉S.aI 5;{obtain⟨o,a,_⟩:=S.tr 1 (aM 4 5) 1;exact nm o (bD.jV a d) (bD.jV a b) (bD.js a i)};by_cases l:(3:B)∉S.aI 5;{obtain⟨o,a,_⟩:=S.tr 1 (aM 4 5*aM 2 3) (aM 2 3);exact nm o (bD.jV a d) (bD.jV a b) (bD.js a l)};push Not at j g i l;have k:S.aI 4={1,2,3}:=fZ (S.hI 4) b j g;have m:S.aI 5={1,2,3}:=fZ (S.hI 5) d i l;by_cases f:S.dN 1 4 1 5
 {
  have p:=S.nr (O (S.fY 1)) (I (show(4:B)∉S.aI 5 by rw[m];decide)) (I (show(4:B)∉S.aI 4 by rw[k];decide)) f
  exact S.ap [5,1,4,0,1,2,3,4,0] (m4:=14) (m5:=14) (h4:=bS k) (h5:=bS m) (cV:=[(1,4,1,4)]) (hforb:=bD.f1 p)}
 {exact S.ap [5,1,4,0,1,2,3,0,4] (m4:=14) (m5:=14) (h4:=bS k) (h5:=bS m) (cV:=[(1,4,1,5)]) (hforb:=bD.f1 f)}
lemma nu{G:Z V}[aB G.A](S:bD G 4)(b:(0:B)∉S.aI 4):∃c:Y V->B,aD G c/\bA G c:=by
 by_cases l:S.dN 0 2 0 4
 {
  by_cases m:S.dN 0 3 0 4
  {
   have u:=S.gQ (S.fY 0) l;have w:=S.gQ (S.fY 0) m;have a9:=S.gQ b l.s;have aa:=S.gQ b m.s;by_cases i:(0:B)∉S.aI 5;{have ad:=S.nr (O (S.fY 0)) (O b) (O i) l;exact S.ap [2,1,5,0,1,2,3,4,0] (m4:=62) (m5:=62) (h4:=cI b) (h5:=cI i) (cV:=[(0,2,0,5)]) (hforb:=bD.f1 ad)};push Not at i;by_cases k:S.dN 1 4 1 5
   {
    have ab:=S.gQ S.l3 (S.pw k.s);have a5:∀(g:bD G 4),(0:B)∉g.aI 4->(2:B)∉g.aI 5->(2:B)∈g.aI 0->(3:B)∈g.aI 0->
        g.dN 0 2 0 4->g.dN 0 3 0 4->g.dN 1 4 1 5->∃c:Y V->B,aD G c/\bA G c:=λ g x j af ag ai aj ah=>by
      by_cases o:(4:B)∉g.aI 0;{have ac:¬ g.dN 1 4 0 1:=λ h=>(g.nr (O (g.fY 1)) (I g.l3) (I o) ah) h.s;exact g.ap [2,1,5,4,1,2,3,0,4] (m0:=47) (m4:=62) (m5:=59) (h0:=cI o) (h4:=cI x) (h5:=cI j) (cV:=[(1,4,0,1)]) (hforb:=bD.f1 ac)};push Not at o;have f:g.aI 0={2,3,4}:=fZ (g.hI 0) af ag o;have t:=g.nr (O x) (O (g.fY 0)) (I j) ai.s;have s:¬ g.dN 0 3 3 4:=λ h=>(g.nr (O x) (O (g.fY 0)) (I (g.fY 3)) aj.s) h.s;exact g.ap [3,4,0,5,1,2,3,0,2] (m0:=28) (m4:=62) (m5:=59) (h0:=bS f) (h4:=cI x) (h5:=cI j) (cV:=[(0,2,4,5),(0,3,3,4)]) (hforb:=bD.f2 t s)
    by_cases j:(2:B)∉S.aI 5;· exact a5 S b j u w l m k
    push Not at j;have ae:(3:B)∉S.aI 5:=(by rw[fZ (S.hI 5) i ab j];decide);obtain⟨S',d,a⟩:=S.tr 1 (aM 2 3) (aM 2 3);exact a5 S' (bD.js d b) (bD.js d ae) (bD.jV d w) (bD.jV d u)
      ((a 0 3 0 4).r m) ((a 0 2 0 4).r l) ((a 1 4 1 5).r k)};{
    by_cases y:S.dN 0 5 0 4
    {
     have f:S.aI 0={2,3,5}:=fZ (S.hI 0) u w (S.gQ (S.fY 0) y);have q:S.aI 4={2,3,5}:=fZ (S.hI 4) a9 aa (S.gQ b y.s);by_cases a7:S.dN 1 2 1 4
     {
      by_cases a8:S.dN 1 3 1 4
      {
       by_cases a4:S.dN 1 5 1 4
       {
        have a6:S.aI 1={2,3,5}:=fZ (S.hI 1) (S.gQ (S.fY 1) a7) (S.gQ (S.fY 1) a8) (S.gQ (S.fY 1) a4)
        by_cases z:(1:B)∉S.aI 5;{have r:=S.nr (O (S.fY 1)) (O (by rw[q];decide)) (O z) a7;exact S.ap [2,0,5,0,1,2,3,4,1] (m0:=44) (m1:=44) (m4:=44) (m5:=61) (h0:=bS f) (h1:=bS a6) (h4:=bS q) (h5:=cI z) (cV:=[(1,2,1,5)]) (hforb:=bD.f1 r)};by_cases p:(5:B)∉S.aI 5;{have t:=S.nr (O b) (O (S.fY 0)) (I p) y.s;have r:=S.nr (O (S.fY 1)) (O (by rw[q];decide)) (I p) a4;exact S.ap [4,1,5,0,1,2,3,0,5] (m0:=44) (m1:=44) (m4:=44) (m5:=31) (h0:=bS f) (h1:=bS a6) (h4:=bS q) (h5:=cI p) (cV:=[(0,5,4,5),(1,5,1,5)]) (hforb:=bD.f2 t r)};push Not at z p;have ak:S.aI 5={0,1,5}:=fZ (S.hI 5) i z p;have s:¬ S.dN 0 3 3 4:=λ h=>(S.nr (O b) (O (S.fY 0)) (I (S.fY 3)) m.s) h.s;exact S.ap [3,5,0,4,1,2,3,0,4] (m0:=44) (m1:=44) (m4:=44) (m5:=35) (h0:=bS f) (h1:=bS a6) (h4:=bS q) (h5:=bS ak) (cV:=[(0,3,3,4)]) (hforb:=bD.f1 s)}
       {exact S.ap [5,0,4,0,1,2,3,1,4] (m0:=44) (m4:=44) (h0:=bS f) (h4:=bS q) (cV:=[(1,4,1,5),(1,5,1,4)]) (hforb:=bD.f2 k a4)}};{
       obtain⟨S',d,a⟩:=S.tr 1 (aM 2 3) (aM 2 3);exact S'.ap [2,0,5,0,1,2,3,1,4] (m0:=44) (m4:=44) (h0:=bS (by rw[d 0,show aM (2:B) 3 0=0 from rfl,f];decide:_=({2,3,5}:aA B))) (h4:=bS (by rw[d 4,show aM (2:B) 3 4=4 from rfl,q];decide:_=({2,3,5}:aA B)))
         (cV:=[(1,4,1,5),(1,2,1,4)]) (hforb:=bD.f2 (λ h=>k ((a 1 4 1 5).l h)) (λ h=>a8 ((a 1 3 1 4).l h)))}}
     {exact S.ap [2,0,5,0,1,2,3,1,4] (m0:=44) (m4:=44) (h0:=bS f) (h4:=bS q) (cV:=[(1,4,1,5),(1,2,1,4)]) (hforb:=bD.f2 k a7)}}
    {exact S.ap [5,1,4,0,1,2,3,0,4] (m4:=62) (h4:=cI b) (cV:=[(1,4,1,5),(0,5,0,4)]) (hforb:=bD.f2 k y)}}};{
   obtain⟨S',d,a⟩:=S.tr 1 (aM 2 3) (aM 2 3);exact S'.ap [2,1,5,0,1,2,3,0,4] (m4:=62) (h4:=cI (bD.jw d b)) (cV:=[(0,2,0,4)]) (hforb:=bD.f1 λ h=>m ((a 0 3 0 4).l h))}}
 {exact S.ap [2,1,5,0,1,2,3,0,4] (m4:=62) (h4:=cI b) (cV:=[(0,2,0,4)]) (hforb:=bD.f1 l)}
set_option maxHeartbeats 800000 in
lemma si{G:Z V}[aB G.A](J:∀w,G.degree w=4)(ih:gV (Fintype.card V))(b9:∀w,¬ lQ G w)(r:∀w,¬ lT G w){v v0 v1 v2 v3:V}(bz:v0≠v1)(c8:v0≠v2)(c9:v0≠v3)(c6:v1≠v2)(ca:v1≠v3)(bw:v2≠v3)(ao:G.A v v0)(a5:G.A v v1)(t:G.A v v2)(am:G.A v v3)(q:G.A v1 v2)(af:¬ G.A v0 v1)(ah:¬ G.A v2 v3)(ai:¬ G.A v3 v0)(ag:¬ G.A v1 v3)(ae:¬ G.A v2 v0):∃c:Y V->B,aD G c/\bA G c:=by
 have bx:=ao.ne;have bb:=a5.ne;have bc:=t.ne;have c7:=am.ne;obtain⟨ab,a8,ad,bl,aj,bv,bg,b,f,_⟩:=ms (J v1) a5.s q bc;obtain⟨a6,aa,bn,bo,bu,bq,b4,l,a,_⟩:=ms (J v2) t.s q.s bb;have bs:=b.ne.s;have bh:=f.ne.s;have bm:=l.ne.s;have bk:=a.ne.s;have be:ab≠v0:=λ h=>af (h▸b.s);have b0:a8≠v0:=λ h=>af (h▸f.s);have bf:ab≠v3:=λ h=>ag (h▸b);have b7:a8≠v3:=λ h=>ag (h▸f);have bd:a6≠v0:=λ h=>ae (h▸l);have b5:aa≠v0:=λ h=>ae (h▸a);have b3:a6≠v3:=λ h=>ah (h▸l);have b6:aa≠v3:=λ h=>ah (h▸a);have ay:ab≠a6:=λ h=>ns J r q a5.s t.s ad b (h▸l);have aw:ab≠aa:=λ h=>ns J r q a5.s t.s ad b (h▸a);have ax:a8≠a6:=λ h=>ns J r q a5.s t.s aj f (h▸l);have az:a8≠aa:=λ h=>ns J r q a5.s t.s aj f (h▸a);let aG:fB->V|0=>v|1=>v1|2=>v2;let aH:B->V|0=>ab|1=>a8|2=>a6|3=>aa|4=>v3|5=>v0;let R:aL G 3 6 1:=⟨aG,aH,
  by intro i j g;fin_cases i<;>fin_cases j<;>simp[aG]at g<;>first | rfl | exact P g bM | exact P g.s bM,
  by intro i j g;fin_cases i<;>fin_cases j<;>simp[aH]at g<;>first | rfl | exact P g bM | exact P g.s bM,
  by intro i j g;fin_cases i<;>fin_cases j<;>simp[aG,aH]at g<;>first | exact P g bM | exact P g.s bM,D,D,[(9,3),(9,4),(9,5),(9,6),(7,8)],D⟩
 have o:∀bi:B,1<=R.aX.degree (R.aH bi):=λ bi=>by
  fin_cases bi
  {exact eX R 1 b.s};{exact eX R 1 f.s};{exact eX R 2 l.s};{exact eX R 2 a.s};{exact eX R 0 am.s};{exact eX R 0 ao.s}
 have ak:R.H.maxDegree<=4:=R.jv J (λ bi=>bF (eO R bi (d:=1) (by fin_cases bi<;>dsimp[R]<;>decide)) (o bi)) (λ k=>by fin_cases k;exact kA R 0 (d:=4) (by dsimp[R];decide))
 have dI:∀u w,R.Q.A u w->¬ R.bB.A (R.ι u) (R.ι w):=λ u w huw ⟨p,hp,_,_,hc⟩=>by
  have a7:R.ι u=Sum.inl ⟨u,huw.2.1⟩:=by rw[aL.ι,cF huw.2.1]
  have a9:R.ι w=Sum.inl ⟨w,huw.2.2⟩:=by rw[aL.ι,cF huw.2.2]
  simp only[R,dW,fU,fH]at hp;have av:R.vH ⟨9,D⟩=Sum.inr 0:=by simp[aL.vH]
  have an:R.vH ⟨7,D⟩=Sum.inl ⟨v3,λ i=>(R.hN i 4).s⟩:=by simp[aL.vH,aL.eE,R,aH]
  have au:R.vH ⟨8,D⟩=Sum.inl ⟨v0,λ i=>(R.hN i 5).s⟩:=by simp[aL.vH,aL.eE,R,aH]
  rcases hp with rfl|rfl|rfl|rfl|rfl<;>rcases hc with⟨ha,hb⟩|⟨ha,hb⟩<;>dsimp only at ha hb<;>first
   | (rw[av]at ha;exact l0 (a7.s.t ha))
   | (rw[av]at hb;exact l0 (a9.s.t hb))
   | (rw[an]at ha;rw[au]at hb;have h1:u=v3:=aU Subtype.val (fV (a7.s.t ha));have h2:w=v0:=aU Subtype.val (fV (a9.s.t hb));exact ai (h1▸h2▸huw.1))
   | (rw[au]at ha;rw[an]at hb;have h1:u=v0:=aU Subtype.val (fV (a7.s.t ha));have h2:w=v3:=aU Subtype.val (fV (a9.s.t hb));exact ai (h2▸h1▸huw.1.s))
 have fI:=kp R J E5 (hE_adj:=
  λ p hp _ _=>by simp only[E5,dW,fU,fH]at hp;rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl<;>simp only[aL.L,R,aG,aH]<;>assumption)
 let C:o7 G:=⟨R,rfl,dI,fI,λ bi=>by
  have:=o bi;have:=iZ R.fJ R.gJ (R.aH bi);have:=J (R.aH bi);omega⟩
 obtain⟨al,ac,ar⟩:=ih R.W R.H R.jr ak;have a4:∀i j:aN,i≠j->al s(R.v 9,R.vH ⟨3+i.1,aE⟩)≠al s(R.v 9,R.vH ⟨3+j.1,aE⟩):=
  λ i j g=>ac _ _ _ (R.dB (eY R (by dsimp[R];fin_cases i<;>decide) _ _)) (R.dB (eY R (by dsimp[R];fin_cases j<;>decide) _ _)) (iF R (by dsimp;omega) (by dsimp;omega) (λ h=>g (aT (mT h))))
 obtain⟨σ,bt,bp,br,bj⟩:=j6 (a4 0 1 D) (a4 0 2 D) (a4 0 3 D) (a4 1 2 D) (a4 1 3 D) (a4 2 3 D) (x:=0) (y:=1) (z:=2) (w:=3)
  D D D D D D
 have aq:∀S:bD G 4,∃c:Y V->B,aD G c/\bA G c:=λ S=>by
  by_cases h0:(0:B)∉S.aI 4;· exact nu S h0
  by_cases h1:(1:B)∉S.aI 4;{obtain⟨S',m,_⟩:=S.tr 1 (aM 0 1) (aM 0 1);exact nu S' (bD.js m h1)};by_cases h2:(2:B)∉S.aI 4;{obtain⟨S',m,_⟩:=S.tr (aM 1 2) (aM 0 2*aM 1 3) (aM 0 2*aM 1 3);exact nu S' (bD.js m h2)};push Not at h0 h1 h2;have b8:(3:B)∉S.aI 4:=by rw[fZ (S.hI 4) h0 h1 h2];decide
  obtain⟨S',m,_⟩:=S.tr (aM 1 2) (aM 0 3*aM 1 2) (aM 0 3*aM 1 2);exact nu S' (bD.js m b8)
 have ba:∀(c78:B)(S0:bD G c78),∃c:Y V->B,aD G c/\bA G c:=λ c78 S0=>by
  fin_cases c78
  {exact ny S0};{obtain⟨S',_,_⟩:=S0.tr 1 (aM 0 1) (aM 0 1);exact ny S'};{obtain⟨S',_,_⟩:=S0.tr (aM 1 2) (aM 0 2*aM 1 3) (aM 0 2*aM 1 3);exact ny S'};{obtain⟨S',_,_⟩:=S0.tr (aM 1 2) (aM 0 3*aM 1 2) (aM 0 3*aM 1 2);exact ny S'};{exact aq S0};{obtain⟨S',_,_⟩:=S0.tr 1 1 (aM 4 5);exact aq S'}
 exact ba _ ⟨C,bP σ al,cT σ ac,fN σ ac ar,λ i=>by fin_cases i<;>assumption,rfl⟩
end Case5
end H1Proof
namespace H1Proof
section MasterTheorem
lemma rx{f:Type}[cL f][bW f]{G:Z f}[aB G.A](y:G.Connected)(J:∀w:f,G.degree w=4)(ih:gV (Fintype.card f)):∃c:Y f->B,aD G c/\bA G c:=by
 have a4:5<=Fintype.card f:=by
   obtain⟨i⟩:=y.nonempty;have h4:(G.neighborFinset i).card=4:=(by rw[aR,J i]);have a9:i∉G.neighborFinset i:=(by simp);have h5:(insert i (G.neighborFinset i)).card=5:=(by rw[gX a9,h4]);rw[<-h5];exact Finset.card_le_univ _
 by_cases ac:Fintype.card f=5;{exact rF J ac};{
  by_cases ab:Fintype.card f=6;{exact rQ J ab};{
   have l:7<=Fintype.card f:=aE;by_cases h1:∃v:f,nl G v;{obtain⟨v,hv⟩:=h1;exact rq y J l ih hv};{
    push Not at h1;by_cases h2:∃v:f,lQ G v
    {obtain⟨v,hv⟩:=h2;exact sb J ih h1 hv};{
     push Not at h2;by_cases z:∃v:f,lT G v
     {obtain⟨v,hv⟩:=z;exact se J ih h2 hv};{
      push Not at z;by_cases h4:∃v:f,q9 G v
      {obtain⟨v,hv⟩:=h4;exact rm J ih z hv};{
       push Not at h4;by_cases x:∃a b d:f,G.A a b/\G.A b d/\G.A a d
       {
        obtain⟨v,v1,v2,k,g,j⟩:=x;obtain⟨v0,v3,q,t,s,p,m,u,o,_⟩:=ms (J v) k j (G._a g)
        have r:=G._a g;have a8:¬ G.A v0 v1:=λ h=>z v ⟨v3,v0,v1,v2,m.s,s,p,q,t,r,o,u,k,j,h,g⟩;have a6:¬ G.A v2 v3:=λ h=>z v ⟨v0,v1,v2,v3,q,t,m,r,s.s,p.s,u,k,j,o,g,h⟩;have a7:¬ G.A v3 v0:=λ h=>h4 v ⟨v0,v1,v2,v3,q,t,m,r,s.s,p.s,u,k,j,o,g,h⟩;have aa:¬ G.A v1 v3:=λ h=>z v ⟨v0,v2,v1,v3,t,q,m,r.s,p.s,s.s,u,j,k,o,g.s,h⟩;have a5:¬ G.A v2 v0:=λ h=>z v ⟨v3,v1,v2,v0,s,p,m.s,r,q.s,t.s,o,k,j,u,g,h⟩;exact si J ih h2 z q t m r s.s p.s u k j o g a8 a6 a7 aa a5};{
        push Not at x;exact rD J x}}}}}}}
lemma acyclic_six_coloring_of_maxDegree_le_four{a:Type}[cL a][bW a](G:Z a)[aB G.A](au:G.maxDegree<=4):∃c:Y a->B,aD G c/\bA G c:=by
  suffices hmain:∀n:Nat,∀(W:Type)[cL W][bW W](H:Z W)[aB H.A],
      Fintype.card W=n->H.maxDegree<=4->∃c:Y W->B,aD H c/\bA H c from
    hmain (Fintype.card a) a G rfl au
  intro n;induction n using oG with
  | h n ih=>
    intro W _ _ H _ hcard hmaxH;by_cases j:∀v:W,∃w:W,H.aC v w/\H.degree w<=3;{exact pS H hmaxH j};{
     push Not at j;obtain⟨f,al⟩:=j;have a5:∀w:W,H.aC f w->H.degree w=4:=λ w hw=>by have b0:=al w hw;have ad:=bF (H._l w) hmaxH;omega
     by_cases o:∀w:W,H.aC f w;{have:Nonempty W:=⟨f⟩;have am:H.Connected:=⟨λ u w=>(o u).s.t (o w)⟩;have ay:gV (Fintype.card W):=λ U _ _ K _ hlt hK=>ih (Fintype.card U) (hcard▸hlt) U K rfl hK;exact rx am (λ w=>a5 w (o w)) ay}
     ·
       classical
       push Not at o;obtain⟨ar,aj⟩:=o;let d:={w:W // H.aC f w};let b:={w:W // ¬ H.aC f w};let HA:Z d:=H.induce {w:W|H.aC f w};let HB:Z b:=H.induce {w:W|¬ H.aC f w};have ae:Fintype.card d<n:=(by rw[<-hcard];exact sz (x:=ar) aj);have ag:Fintype.card b<n:=(by rw[<-hcard];exact sz (x:=f) (not_not.r (Reachable.refl f)));have ai:HA.maxDegree<=4:=by
         apply maxDegree_le_of_forall_degree_le;intro x;have ad:HA.degree x<=H.degree x.1:=by
           rw[<-aR,<-aR];have ac:(HA.neighborFinset x).image Subtype.val⊆H.neighborFinset x.1:=(by intro y i;obtain⟨z,hz,rfl⟩:=dE.l i;exact(H.aK _ _).r ((HA.aK _ _).l hz));rw[<-nL _ Subtype.val_injective];exact cR ac
         exact bF ad (bF (H._l x.1) hmaxH)
       have an:HB.maxDegree<=4:=by
         apply maxDegree_le_of_forall_degree_le;intro x;have ad:HB.degree x<=H.degree x.1:=by
           rw[<-aR,<-aR];have ac:(HB.neighborFinset x).image Subtype.val⊆H.neighborFinset x.1:=(by intro y i;obtain⟨z,hz,rfl⟩:=dE.l i;exact(H.aK _ _).r ((HB.aK _ _).l hz));rw[<-nL _ Subtype.val_injective];exact cR ac
         exact bF ad (bF (H._l x.1) hmaxH)
       obtain⟨cA,az,ax⟩:=ih (Fintype.card d) ae d HA rfl ai;obtain⟨cB,av,aw⟩:=ih (Fintype.card b) ag b HB rfl an;let c:Y W->B:=λ e=>e.lift ⟨λ x y=>
         if k:H.aC f x then
           if i:H.aC f y then cA s(⟨x,k⟩,⟨y,i⟩) else 0
         else
           if i:H.aC f y then 0 else cB s(⟨x,k⟩,⟨y,i⟩),
         λ x y=>by
           dsimp only;by_cases k:H.aC f x<;>by_cases i:H.aC f y<;>
             simp[k,i,aJ]⟩
       have g:∀x y:W,H.A x y->(H.aC f x↔H.aC f y):=λ x y t=>
         ⟨λ h=>h.t ⟨Walk.cons t Walk.nil⟩,λ h=>h.t ⟨Walk.cons t.s Walk.nil⟩⟩
       refine⟨c,?_,?_⟩
       {
        intro x y z t af aq;by_cases k:H.aC f x
        {
         have i:=(g x y t).l k;have hz:=(g x z af).l k;change (if h1:_ then if h2:_ then _ else _ else _)≠(if h1:_ then if h2:_ then _ else _ else _)
         simp only[k,i,hz,↓reduceDIte];exact az ⟨x,k⟩ ⟨y,i⟩ ⟨z,hz⟩ t af (λ h=>aq (aU Subtype.val h))};{
         have i:¬ H.aC f y:=λ h=>k ((g x y t).r h);have hz:¬ H.aC f z:=λ h=>k ((g x z af).r h);change (if h1:_ then if h2:_ then _ else _ else _)≠(if h1:_ then if h2:_ then _ else _ else _)
         simp only[k,i,hz,↓reduceDIte];exact av ⟨x,k⟩ ⟨y,i⟩ ⟨z,hz⟩ t af (λ h=>aq (aU Subtype.val h))}};{
        intro x p hp;have ab:∀{u w:W}(q:H.Walk u w),
            (∀hu:H.aC f u,∀hw:H.aC f w,
              ∃qA:HA.Walk ⟨u,hu⟩ ⟨w,hw⟩,q.edges.map c=qA.edges.map cA/\
                qA.support.map Subtype.val=q.support/\qA.edges.map (Sym2.map Subtype.val)=q.edges)/\
            (∀hu:¬ H.aC f u,∀hw:¬ H.aC f w,
              ∃qB:HB.Walk ⟨u,hu⟩ ⟨w,hw⟩,q.edges.map c=qB.edges.map cB/\
                qB.support.map Subtype.val=q.support/\qB.edges.map (Sym2.map Subtype.val)=q.edges):=by
          intro u w q;induction q with
          | nil=>
            exact⟨λ hu hw=>⟨Walk.nil,rfl,rfl,rfl⟩,λ hu hw=>⟨Walk.nil,rfl,rfl,rfl⟩⟩
          | @cons u y w ah r ao=>
            constructor
            {
             intro hu hw;have i:=(g u y ah).l hu;obtain⟨rA,a4,l,m⟩:=ao.1 i hw;refine⟨Walk.cons (show HA.A ⟨u,hu⟩ ⟨y,i⟩ from ah) rA,?_,?_,?_⟩;{simp only[eQ,kI,a4];congr 1;change (if h1:_ then if h2:_ then _ else _ else _)=_;simp[hu,i]};{simp only[eI,kI,l]};{simp only[eQ,kI,iU,m]}};{
             intro hu hw;have i:¬ H.aC f y:=λ h=>hu ((g u y ah).r h);obtain⟨rB,a4,l,m⟩:=ao.2 i hw;refine⟨Walk.cons (show HB.A ⟨u,hu⟩ ⟨y,i⟩ from ah) rB,?_,?_,?_⟩;{simp only[eQ,kI,a4];congr 1;change (if h1:_ then if h2:_ then _ else _ else _)=_;simp[hu,i]};{simp only[eI,kI,l]};{simp only[eQ,kI,iU,m]}}
        by_cases k:H.aC f x
        {
         obtain⟨pA,ak,a6,a7⟩:=(ab p).1 k k;have aa:pA.IsCycle:=(by rw[oM];refine⟨Walk.IsTrail.mk (oY _ (a7▸hp.edges_nodup)),?_,?_⟩;{intro a8;rw[a8]at a6;exact hp.ne_nil (by cases p with | nil=>rfl | cons _ _=>simp at a6)};{exact oY Subtype.val (by rw[List.map_tail,a6];exact hp.N)});rw[ak];exact ax ⟨x,k⟩ pA aa};{
         obtain⟨pB,ak,a6,a7⟩:=(ab p).2 k k;have a9:pB.IsCycle:=(by rw[oM];refine⟨Walk.IsTrail.mk (oY _ (a7▸hp.edges_nodup)),?_,?_⟩;{intro a8;rw[a8]at a6;exact hp.ne_nil (by cases p with | nil=>rfl | cons _ _=>simp at a6)};{exact oY Subtype.val (by rw[List.map_tail,a6];exact hp.N)});rw[ak];exact aw ⟨x,k⟩ pB a9}}}
end MasterTheorem
end H1Proof
theorem OMA.solution:OMA.R_opg_acyclic_edge_coloring_R1.H1:=by
 intro V _ G _ _ hmax
 classical
 exact H1Proof.acyclic_six_coloring_of_maxDegree_le_four G hmax.le
