import OMAStatements.S_arxiv_2611_07856
namespace ù
open OMA.S_arxiv_2611_07856 Finset
abbrev Ο{α}(s:Finset α):=s.Nonempty
abbrev ὀ{α}[DecidableEq α](s:Finset α)(x:α):=s.erase x
abbrev 𝕛{α β}[DecidableEq β](s:Finset α)(f:α→β):=s.image f
abbrev 𝕝{α}(s:Finset α)(p:α→Prop)[DecidablePred p]:=s.filter p
abbrev 𝕞{α β}[DecidableEq β](s:Finset α)(f:α→Finset β):=s.biUnion f
abbrev 𝕟{α}[Fintype α](p:α→Prop)[DecidablePred p]:=univ.filter p
abbrev 𝕠{α β}[Fintype α][DecidableEq β](f:α→Finset β):=univ.biUnion f
abbrev 𝕡{α β}[Fintype α][DecidableEq β](f:α→β):=univ.image f
abbrev 𝕢{α}[DecidableEq α](a:α)(s:Finset α):=insert a s
abbrev 𝕚{α}{a b:α}(h:a=b):=h.symm
abbrev 𝕜{p q:Prop}(h:p∨q):=h.resolve_left
abbrev 𝕓 {a b c d e f g i j k l:Prop} (h:a∧b∧c∧d∧e∧f∧g∧i∧j∧k∧l):=h.2.2.2.2.2.2.2.2.2.2
abbrev 𝕔 {a b c d e f g i j k l:Prop} (h:a∧b∧c∧d∧e∧f∧g∧i∧j∧k∧l):=h.2.2.2.2.2.2.2.2.2.1
abbrev 𝕕 {a b c d e f g i j:Prop} (h:a∧b∧c∧d∧e∧f∧g∧i∧j):=h.2.2.2.2.2.2.2.1
abbrev 𝕖 {a b c d e f g i:Prop} (h:a∧b∧c∧d∧e∧f∧g∧i):=h.2.2.2.2.2.2.1
abbrev 𝕗 {a b c d e f g:Prop} (h:a∧b∧c∧d∧e∧f∧g):=h.2.2.2.2.2.1
abbrev 𝕘:=OMA.S_arxiv_2611_07856.Hypergraph.edge_sub
abbrev 𝕙:=OMA.S_arxiv_2611_07856.Hypergraph.edge_card
abbrev ū:=OMA.S_arxiv_2611_07856.Hypergraph
abbrev Ŭ:=HypergraphIso
abbrev ŭ:=IsProperColoring
abbrev Ů:=IsColorable
abbrev ů:=IsSubhypergraph
abbrev Ű:=IsProperSubhypergraph
abbrev ű:=IsCritical
abbrev Ų:=MaxLocalEdgeConnLe
abbrev ų:=InC2
abbrev Ŵ:=Splits
abbrev ŵ:=IsOddCycle
abbrev Ŷ:=IsLabeledTreeHypergraph
abbrev ŷ:=IsStartingHypergraph
abbrev Ÿ:=IsToftSplitK
abbrev Ź:=IsAdmissibleSplit
abbrev ź:=IsAdmissibleToftSplit
abbrev Ż:=IsHyperwheel
abbrev ż:=IsHajosJoin
abbrev Ž:=@InH2.iso
abbrev ž:=@InH2.hajos
abbrev Α:=InH2
abbrev Β:=obstructionQ
abbrev Ε:=Finset (Finset ℕ)
abbrev Ζ:=Finset ℕ
abbrev Η:=Finset
abbrev Ι:=@SimpleGraph.mem_edgeFinset
abbrev Κ:=@SimpleGraph.card_neighborFinset_eq_degree
abbrev Μ:=@SimpleGraph.dist_eq_one_iff_adj
abbrev Ν:=@SimpleGraph.dist_le
abbrev Ρ:=@SimpleGraph.comap_adj
abbrev Τ:=@SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable
abbrev Υ:=SimpleGraph
abbrev Φ:=@Nat.mod_eq_of_lt
abbrev Χ:=@Nat.mod_self
abbrev Ψ:=@Nat.add_mod_right
abbrev δ:=@Nat.mod_add_mod
abbrev ζ:=@Nat.mod_lt
abbrev η:=@Bool.and_eq_true
abbrev κ:=@Bool.or_eq_true
abbrev ο:=@Bool.not_eq_true'
abbrev ς:=@Bool.false_ne_true
abbrev ἀ:=@Bool.false_eq_true
abbrev ἁ:=@List.all_eq_true
abbrev ἂ:=@List.any_eq_true
abbrev ἃ:=@List.mem_toFinset
abbrev ἄ:=@List.idxOf_lt_length_iff
abbrev ἅ:=@List.getElem_idxOf
abbrev ἆ:=@List.getElem_mem
abbrev ἇ:=@List.mem_cons
abbrev Ἀ:=@List.nodup_cons
abbrev Ἁ:=@List.not_mem_nil
abbrev Ἂ:=@List.nodup_nil
abbrev Ἃ:=@List.toFinset_cons
abbrev Ἄ:=@List.toFinset_nil
abbrev Ἅ:=@Function.comp_apply
abbrev Ἆ:=@Function.Injective
abbrev Ἇ:=@Equiv.swap
abbrev ἐ:=@Equiv.Perm
abbrev ἑ:=@Set.InjOn
abbrev ἒ:=@Sym2.eq_swap
abbrev ἓ:=@Sym2.mem_iff
abbrev ἔ:=@Sym2.ind
abbrev ἕ:=@Sym2.mem_mk_left
abbrev Ἐ:=@Sym2.mem_mk_right
abbrev Ἑ:=@Or.inl
abbrev Ἒ:=@Or.inr
abbrev Ἓ:=@congrArg
abbrev Ἔ:=@le_trans
abbrev Ἕ:=@le_of_eq
abbrev ἠ:=@le_rfl
abbrev ἡ:=@Ne.symm
abbrev ἢ:=@absurd
abbrev ἣ:=@Fin.ext
abbrev ἤ:=@Fin.sum_univ_one
abbrev ἥ:=@Classical.choose_spec
abbrev ἦ:=@not_false_eq_true
abbrev ἧ:=@Finset.mem_filter
abbrev Ἠ:=@Finset.mem_image_of_mem
abbrev Ἡ:=@Finset.mem_image
abbrev Ἢ:=@Finset.mem_of_mem_erase
abbrev Ἣ:=@Finset.mem_insert_of_mem
abbrev Ἤ:=@Finset.mem_insert_self
abbrev Ἥ:=@Finset.mem_insert
abbrev Ἦ:=@Finset.mem_inter
abbrev Ἧ:=@Finset.mem_singleton_self
abbrev ἰ:=@Finset.mem_singleton
abbrev ἱ:=@Finset.mem_erase
abbrev ἲ:=@Finset.mem_union_left
abbrev ἳ:=@Finset.mem_union_right
abbrev ἴ:=@Finset.mem_union
abbrev ἵ:=@Finset.mem_sdiff
abbrev ἶ:=@Finset.mem_biUnion
abbrev ἷ:=@Finset.mem_univ
abbrev Ἰ:=@Finset.mem_powerset
abbrev Ἱ:=@Finset.notMem_empty
abbrev Ἲ:=@Finset.notMem_erase
abbrev Ἳ:=@Finset.disjoint_left
abbrev Ἴ:=@Finset.disjoint_right
abbrev Ἵ:=@Finset.inter_subset_right
abbrev Ἶ:=@Finset.erase_subset_erase
abbrev Ἷ:=@Finset.sdiff_sdiff_eq_self
abbrev ὁ:=@Finset.card_insert_of_notMem
abbrev ὂ:=@Finset.card_erase_add_one
abbrev ὃ:=@Finset.card_erase_of_mem
abbrev ὄ:=@Finset.card_union_of_disjoint
abbrev ὅ:=@Finset.card_union_add_card_inter
abbrev Ὀ:=@Finset.card_le_card
abbrev Ὁ:=@Finset.card_pair
abbrev Ὂ:=@Finset.card_eq_one
abbrev Ὃ:=@Finset.card_eq_two
abbrev Ὄ:=@Finset.card_image_of_injOn
abbrev Ὅ:=@Finset.card_image_of_injective
abbrev ὐ:=@Finset.card_filter_le
abbrev ὑ:=@Finset.card_filter_add_card_filter_not
abbrev ὒ:=@Finset.image_subset_image
abbrev ὓ:=@Finset.image_image
abbrev ὔ:=@Finset.image_congr
abbrev ὕ:=@Finset.erase_insert
abbrev ὖ:=@Finset.erase_subset
abbrev ὗ:=@Finset.sdiff_subset
abbrev Ὑ:=@Finset.union_subset
abbrev Ὓ:=@Finset.filter_subset
abbrev Ὕ:=@Finset.exists_of_ssubset
abbrev Ὗ:=@Finset.exists_mem_ne
abbrev ὠ:=@Finset.not_subset
abbrev ὡ:=@Finset.ssubset_iff_subset_ne
abbrev ὢ:=@Finset.eq_of_subset_of_card_le
abbrev ὣ:=@Finset.Subset.antisymm
abbrev ὤ:=@Finset.Subset.refl
abbrev ὥ:=@Finset.sum_le_sum
abbrev ὦ:=@Finset.union_comm
abbrev ὧ:=@Finset.card_le_two
abbrev Ὠ:=@Finset.singleton_nonempty
abbrev Ὡ:=@Finset.erase_eq_of_notMem
abbrev Ὢ {α} [DecidableEq α] {a b:α}:=mem_insert_of_mem (b:=b) (mem_singleton_self a)
abbrev Ὣ {α} [DecidableEq α] {a:α} {s:Finset α}:=mem_insert_self a s
abbrev Ὤ {α} {a:α}:=mem_singleton_self a
abbrev Ὥ {α} {s:Finset α} {p:α→Prop} [DecidablePred p] {a} (h:a∈s.filter p):=mem_filter.mp h
abbrev Ὦ {α} {s:Finset α} {p:α→Prop} [DecidablePred p] {a} (h:a∈s∧p a):=mem_filter.mpr h
abbrev Ὧ {α β} [DecidableEq β] {s:Finset α} {f:α→β} {b} (h:b∈s.image f):=mem_image.mp h
abbrev ὰ {α β} [DecidableEq β] {s:Finset α} {f:α→β} {b} (h:∃ a∈s,f a=b):=mem_image.mpr h
abbrev ά {α} [DecidableEq α] {a b} {s:Finset α} (h:a∈insert b s):=mem_insert.mp h
abbrev ὲ {α} [DecidableEq α] {a} {s t:Finset α} (h:a∈s∩t):=mem_inter.mp h
abbrev έ {α} [DecidableEq α] {a} {s t:Finset α} (h:a∈s∧a∈t):=mem_inter.mpr h
abbrev ὴ {α} [DecidableEq α] {a b} {s:Finset α} (h:a∈s.erase b):=mem_erase.mp h
abbrev ή {α} [DecidableEq α] {a b} {s:Finset α} (h:a≠b∧a∈s):=mem_erase.mpr h
abbrev ὶ {α} [DecidableEq α] {a} {s t:Finset α} (h:a∈s∪t):=mem_union.mp h
abbrev ί {α} [DecidableEq α] {a} {s t:Finset α} (h:a∈s\t):=mem_sdiff.mp h
abbrev ὸ {α} [DecidableEq α] {a} {s t:Finset α} (h:a∈s∧a∉t):=mem_sdiff.mpr h
abbrev ό {α β} [DecidableEq β] {s:Finset α} {t:α→Finset β} {b} (h:b∈s.biUnion t):=mem_biUnion.mp h
abbrev ὺ {α β} [DecidableEq β] {s:Finset α} {t:α→Finset β} {b} (h:∃ a∈s,b∈t a):=mem_biUnion.mpr h
abbrev ύ {α} {s t:Finset α} (h:Disjoint s t):=disjoint_left.mp h
abbrev ὼ {α} {s:Finset α} (h:0<s.card):=card_pos.mp h
abbrev ώ {α} {s:Finset α} (h:s.Nonempty):=card_pos.mpr h
lemma À {H G : ū} (a : ů H G)
    {k : ℕ} {c : ℕ → Fin k} (b : ŭ G k c) :
    ŭ H k c :=
  λ e d=>b e (a.2 d)
lemma Á {H G : ū} (a : ů H G) {k : ℕ}
    (b : Ů G k) : Ů H k :=
  let ⟨c,h⟩:=b;⟨c,À a h⟩
lemma Â {G : ū} {k : ℕ} (σ : ἐ (Fin k))
    {c : ℕ → Fin k} :
    ŭ G k (σ ∘ c)↔ŭ G k c:=by
  constructor <;> intro h e g
  · have ⟨x,d,y,f,a⟩:=h e g
    exact ⟨x,d,y,f,λ b=>a (by simp [b])⟩
  · have ⟨x,d,y,f,a⟩:=h e g
    exact ⟨x,d,y,f,λ b=>a (σ.injective b)⟩
lemma Ã {G : ū} {e : Ζ} (a : e∈G.edges) :
    Ű (delEdge G e) G:=by
  refine ⟨⟨ὤ _,ὖ e G.edges⟩,Ἒ ?_⟩
  intro h;have : e∈(delEdge G e).edges:=𝕚 h▸a;exact (Ἲ e G.edges) this
lemma Ä {G : ū} {k : ℕ} (a : ű G k)
    {e : Ζ} (b : e∈G.edges) : Ů (delEdge G e) k :=
  a.2 (delEdge G e) (Ã b)
lemma Å {G : ū} {k : ℕ} (c : ¬ Ů G k)
    (b : ∀ v ∈ G.verts, ∃ e ∈ G.edges, v ∈ e)
    (d : ∀ e ∈ G.edges, Ů (delEdge G e) k) : ű G k := by
  refine ⟨c, λ H ⟨⟨hHV, hHE⟩, hne⟩ => ?_⟩
  by_cases a : H.edges = G.edges
  · exfalso; apply hne.resolve_right (not_not.mpr a)
    exact ὣ hHV λ v l => let ⟨e, he, hve⟩ := b v l; 𝕘 H e (𝕚 a ▸ he) hve
  · have ⟨e, i, g⟩:=Ὕ (ὡ.mpr ⟨hHE, a⟩)
    exact Á (G := delEdge G e) ⟨hHV, λ f j => ή ⟨λ h => g (h ▸ j), hHE j⟩⟩ (d e i)
lemma Æ {G : ū} {k : ℕ} (f : ű G k)
    {v : ℕ} (l : v∈G.verts) : ∃ e∈G.edges,v∈e:=by
  by_contra h
  push Not at h
  let H : ū :=
    { verts:=G.verts.erase v
      edges:=G.edges
      edge_sub:=λ e i x g=>ή ⟨λ d=>h e i (d▸g),𝕘 G e i g⟩
      edge_card:=𝕙 G }
  have a : Ű H G:=by
    refine ⟨⟨ὖ _ _,ὤ _⟩,Ἑ ?_⟩
    intro b;have : v∈H.verts:=𝕚 b▸l;exact (Ἲ v G.verts) this
  have ⟨c,j⟩:=f.2 H a;exact f.1 ⟨c,j⟩
lemma Ç {G : ū} {k : ℕ} (c : 1 ≤ k) (b : ű G k) :
    G.edges.Nonempty:=by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp;exact b.1 ⟨λ _=>⟨0,by omega⟩,λ e a=>by rw [hemp] at a;exact (Ἱ e a).elim⟩
lemma È {G : ū} {k : ℕ} (f : 1 ≤ k) (c : ű G k) :
    G.verts.Nonempty:=by
  have ⟨e,b⟩:=Ç f c;have a:=𝕙 G e b;have ⟨x,d⟩:=ὼ (by omega : 0 < #e)
  exact ⟨x,𝕘 G e b d⟩
lemma É {G : ū} {k : ℕ} (t : 1 ≤ k) (o : ű G k) :
    k+1 ≤ #G.verts:=by
  by_contra hlt
  push Not at hlt
  have m : #G.verts ≤ k:=by omega
  let e:=Finset.equivFin G.verts
  let c : ℕ → Fin k:=λ x =>
    if i : x∈G.verts then ⟨(e ⟨x,i⟩).1,lt_of_lt_of_le (e ⟨x,i⟩).2 m⟩
    else ⟨0,by
      have : 0 < #G.verts:=by
        by_contra r
        have h0' : G.verts = ∅ := card_eq_zero.mp (by omega)
        have q : G.edges = ∅ := by
          ext f;simp only [Ἱ,iff_false]
          intro d;have:=𝕙 G f d;have b:=Ὀ (𝕘 G f d);rw [h0',card_empty] at b;omega
        exact o.1 ⟨λ _=>⟨0,by omega⟩,λ f d=>by rw [q] at d;exact (Ἱ f d).elim⟩
      omega⟩
  apply o.1
  refine ⟨c,λ f d => ?_⟩
  have s:=𝕙 G f d;have ⟨x,i,y,p,n⟩:=one_lt_card.mp (by omega : 1 < #f)
  refine ⟨x,i,y,p,?_⟩
  have g:=𝕘 G f d i;have h:=𝕘 G f d p;intro j
  have l : (e ⟨x,g⟩).1=(e ⟨y,h⟩).1:=by
    have:=Ἓ Fin.val j;simpa [c,g,h] using this
  exact n (Ἓ Subtype.val (e.injective (ἣ l)))
lemma Ê {G : ū} {k : ℕ} (R : 1 ≤ k) (K : ű G k)
    {U : Ζ} (z : U⊆G.verts) (N : U.Nonempty) (J : (G.verts \ U).Nonempty) :
    k ≤ #(edgeCut G U):=by
  by_contra hlt
  push Not at hlt
  let GU : ū :=
    { verts:=U
      edges:=G.edges.filter (λ e=>e⊆U)
      edge_sub:=λ e f=>(Ὥ f).2
      edge_card:=λ e f=>𝕙 G e (Ὥ f).1 }
  let GV : ū :=
    { verts:=G.verts \ U
      edges:=G.edges.filter (λ e=>e⊆G.verts \ U)
      edge_sub:=λ e f=>(Ὥ f).2
      edge_card:=λ e f=>𝕙 G e (Ὥ f).1 }
  have i : Ű GU G:=by
    refine ⟨⟨z,Ὓ _ _⟩,Ἑ ?_⟩
    intro m;have ⟨y,b⟩:=J;rw [ἵ,← m] at b;exact b.2 b.1
  have h : Ű GV G:=by
    refine ⟨⟨ὗ,Ὓ _ _⟩,Ἑ ?_⟩
    intro m;have ⟨x,d⟩:=N;have o:=z d;rw [← m,ἵ] at o;exact o.2 d
  have ⟨C,E⟩:=K.2 GU i;have ⟨D,I⟩:=K.2 GV h;have : NeZero k:=⟨by omega⟩
  let a : Η (Fin k):=(edgeCut G U).biUnion (λ e =>
      𝕟 (λ s : Fin k =>
        ∀ x∈e∩U,∀ y∈e∩(G.verts \ U),C x=D y+s))
  have q : #a ≤ #(edgeCut G U):=by
    refine Ἔ Finset.card_biUnion_le ?_
    calc ∑ e∈edgeCut G U,(𝕟 (λ s : Fin k =>
            ∀ x∈e∩U,∀ y∈e∩(G.verts \ U),C x=D y+s)).card
        ≤ ∑ _e∈edgeCut G U,1:=by
          apply ὥ;intro e f
          have l:=(Ὥ f).2;have ⟨L,A⟩:=l.1;have ⟨M,B⟩:=l.2;rw [Finset.card_le_one];intro P H Q F;exact add_left_cancel (((Ὥ H).2 L A M B).symm.trans ((Ὥ F).2 L A M B))
      _=#(edgeCut G U):=by simp
  have g : #a < #(univ : Η (Fin k)):=by
    simp [Finset.card_univ,Fintype.card_fin];omega
  have ⟨s,_,O⟩:=Finset.exists_mem_notMem_of_card_lt_card g;let c : ℕ → Fin k:=λ x=>if x∈U then C x else D x+s;apply K.1;refine ⟨c,λ e f => ?_⟩;by_cases r : e⊆U
  · have ⟨x,d,y,b,j⟩:=E e (Ὦ ⟨f,r⟩)
    exact ⟨x,d,y,b,by simp [c,r d,r b,j]⟩
  · by_cases t : e⊆G.verts \ U
    · have ⟨x,d,y,b,j⟩:=I e (Ὦ ⟨f,t⟩)
      have u:=(ί (t d)).2;have n:=(ί (t b)).2;refine ⟨x,d,y,b,?_⟩;simp only [c,u,n,↓reduceIte];intro m;exact j (add_right_cancel m)
    · have p : e∈edgeCut G U:=by
        rw [edgeCut,ἧ];refine ⟨f,?_,?_⟩
        · rw [ὠ] at t
          have ⟨x,d,v⟩:=t;have o:=𝕘 G e f d
          have u : x∈U:=by
            by_contra hxU';exact v (ὸ ⟨o,hxU'⟩)
          exact ⟨x,έ ⟨d,u⟩⟩
        · rw [ὠ] at r
          have ⟨y,b,n⟩:=r;exact ⟨y,έ ⟨b,ὸ ⟨𝕘 G e f b,n⟩⟩⟩
      have hs' : ¬ (∀ x∈e∩U,∀ y∈e∩(G.verts \ U),C x=D y+s):=by
        intro w;apply O;exact ὺ ⟨e,p,Ὦ ⟨ἷ s,w⟩⟩
      push Not at hs'
      have ⟨x,d,y,b,j⟩:=hs';rw [Ἦ] at d b;have n:=(ί b.2).2;exact ⟨x,d.1,y,b.1,by simp [c,d.2,n,j]⟩
lemma Ë {G : ū} {k : ℕ} (o : 1 ≤ k) (m : ű G k)
    {v : ℕ} (p : v∈G.verts) : k ≤ vertexDeg G v:=by
  have g:=É (by omega) m
  have i : (G.verts \ {v}).Nonempty:=by
    rw [nonempty_iff_ne_empty];intro h;have : G.verts⊆{v}:=Finset.sdiff_eq_empty_iff_subset.mp h;have j:=Ὀ this;simp at j;omega
  have f : edgeCut G {v}=G.edges.filter (λ e=>v∈e):=by
    ext e
    simp only [edgeCut,ἧ];constructor
    · rintro ⟨b,⟨x,d⟩,_⟩
      rw [Ἦ,ἰ] at d;exact ⟨b,d.2▸d.1⟩
    · rintro ⟨b,l⟩
      refine ⟨b,⟨v,έ ⟨l,Ἧ v⟩⟩,?_⟩
      have q:=𝕙 G e b;have ⟨w,n,c⟩:=Ὗ (by omega : 1 < #e) v
      exact ⟨w,έ ⟨n,ὸ ⟨𝕘 G e b n,by simp [c]⟩⟩⟩
  rw [vertexDeg,← f];exact (Ê o m (singleton_subset_iff.mpr p) (Ὠ v) i)
lemma Ì (G : ū) {U : Ζ} (a : U⊆G.verts) :
    edgeCut G (G.verts \ U)=edgeCut G U:=by
  ext e
  simp only [edgeCut,ἧ,Ἷ a];tauto
lemma Í (G : ū) {A B : Ζ}
    (_hA : A⊆G.verts) (_hB : B⊆G.verts) :
    #(edgeCut G (A∩B))+#(edgeCut G (A∪B)) ≤
      #(edgeCut G A)+#(edgeCut G B):=by
  have p : ∀ e∈G.edges,(if e∈edgeCut G (A∩B) then 1 else 0)+(if e∈edgeCut G (A∪B) then 1 else 0) ≤
      (if e∈edgeCut G A then 1 else 0)+(if e∈edgeCut G B then 1 else 0):=by
    intro e m;by_cases i : e∈edgeCut G (A∩B) <;> by_cases j : e∈edgeCut G (A∪B)
    ·
      have ⟨x,f⟩:=(Ὥ i).2.1;have ⟨y,c⟩:=(Ὥ j).2.2;rw [Ἦ,Ἦ] at f;rw [Ἦ,ἵ,ἴ] at c
      have b : e∈edgeCut G A:=Ὦ
        ⟨m,⟨x,έ ⟨f.1,f.2.1⟩⟩,⟨y,έ ⟨c.1,ὸ ⟨c.2.1,λ g=>c.2.2 (Ἑ g)⟩⟩⟩⟩
      have a : e∈edgeCut G B:=Ὦ
        ⟨m,⟨x,έ ⟨f.1,f.2.2⟩⟩,⟨y,έ ⟨c.1,ὸ ⟨c.2.1,λ h=>c.2.2 (Ἒ h)⟩⟩⟩⟩
      simp [i,j,b,a]
    ·
      have ⟨x,f⟩:=(Ὥ i).2.1;have ⟨y,c⟩:=(Ὥ i).2.2;rw [Ἦ,Ἦ] at f;rw [Ἦ,ἵ,Ἦ] at c
      have l : e∈edgeCut G A∨e∈edgeCut G B:=by
        by_cases g : y∈A
        · right
          exact Ὦ ⟨m,⟨x,έ ⟨f.1,f.2.2⟩⟩,⟨y,έ ⟨c.1,ὸ ⟨c.2.1,λ h=>c.2.2 ⟨g,h⟩⟩⟩⟩⟩
        · left
          exact Ὦ ⟨m,⟨x,έ ⟨f.1,f.2.1⟩⟩,⟨y,έ ⟨c.1,ὸ ⟨c.2.1,g⟩⟩⟩⟩
      rcases l with b | a
      · simp [i,j,b]
      · simp [i,j,a]
    ·
      have ⟨x,f⟩:=(Ὥ j).2.1;have ⟨y,c⟩:=(Ὥ j).2.2;rw [Ἦ,ἴ] at f;rw [Ἦ,ἵ,ἴ] at c
      have l : e∈edgeCut G A∨e∈edgeCut G B:=by
        rcases f.2 with o | n
        · left
          exact Ὦ ⟨m,⟨x,έ ⟨f.1,o⟩⟩,⟨y,έ ⟨c.1,ὸ ⟨c.2.1,λ g=>c.2.2 (Ἑ g)⟩⟩⟩⟩
        · right
          exact Ὦ ⟨m,⟨x,έ ⟨f.1,n⟩⟩,⟨y,έ ⟨c.1,ὸ ⟨c.2.1,λ h=>c.2.2 (Ἒ h)⟩⟩⟩⟩
      rcases l with b | a
      · simp [i,j,b]
      · simp [i,j,a]
    · simp [i,j]
  have k:=ὥ p;rw [sum_add_distrib,sum_add_distrib] at k
  have d : ∀ S : Ζ,#(edgeCut G S)=∑ e∈G.edges,if e∈edgeCut G S then 1 else 0:=by
    intro S;rw [Finset.sum_boole,Nat.cast_id];congr 1;ext e;simp only [ἧ,edgeCut];tauto
  rwa [← d (A∩B),← d (A∪B),← d A,← d B] at k
lemma Î {G : ū} {X : Ζ}
    (k : X⊆G.verts) (t : X.Nonempty) (_hXc : (G.verts \ X).Nonempty)
    (j : ∀ W⊆G.verts,W.Nonempty → (G.verts \ W).Nonempty → #(edgeCut G X) ≤ #(edgeCut G W))
    {U Z : Ζ} (_hUX : U⊆X) (d : Z⊆G.verts) (e : Z∩X=U) :
    min #(edgeCut G U) #(edgeCut G (U∪(G.verts \ X))) ≤ #(edgeCut G Z):=by
  by_cases s : (Z∩(G.verts \ X)).Nonempty
  · by_cases o : ((G.verts \ X) \ Z).Nonempty
    ·
      have c : Z∪X⊆G.verts:=Ὑ d k;have f : (Z∪X).Nonempty:=t.mono subset_union_right
      have g : (G.verts \ (Z∪X)).Nonempty:=by
        have ⟨y,n⟩:=o;rw [ἵ,ἵ] at n
        exact ⟨y,ὸ ⟨n.1.1,λ h=>by
          rcases ὶ h with q | r
          · exact n.2 q
          · exact n.1.2 r⟩⟩
      have m:=Í G d k;have u:=j (Z∪X) c f g;rw [e] at m;exact Ἔ (min_le_left _ _) (by omega)
    ·
      rw [Finset.not_nonempty_iff_eq_empty,Finset.sdiff_eq_empty_iff_subset] at o
      have b : Z=U∪(G.verts \ X):=by
        ext x
        simp only [ἴ,ἵ];constructor
        · intro i
          by_cases a : x∈X
          · left;rw [← e];exact έ ⟨i,a⟩
          · right;exact ⟨d i,a⟩
        · rintro (l | ⟨p,a⟩)
          · rw [← e] at l;exact (ὲ l).1
          · exact o (ὸ ⟨p,a⟩)
      rw [← b];exact min_le_right _ _
  ·
    rw [Finset.not_nonempty_iff_eq_empty] at s
    have b : Z=U:=by
      rw [← e];ext x;simp only [Ἦ,iff_self_and];intro i;by_contra a;have : x∈Z∩(G.verts \ X):=έ ⟨i,ὸ ⟨d i,a⟩⟩;rw [s] at this;exact Ἱ x this
    rw [← b];exact min_le_left _ _
lemma Ï {k : ℕ} (γ : Fin k → Fin k)
    (t : ∃ a b : Fin k,γ a ≠ γ b) :
    ∃ τ : ἐ (Fin k),∀ i : Fin k,τ i ≠ γ i:=by
  let c (τ : ἐ (Fin k)) : Η (Fin k):=𝕟 (λ i => τ i = γ i)
  suffices ∀ n : ℕ,∀ τ : ἐ (Fin k),#(c τ) ≤ n → ∃ σ : ἐ (Fin k),∀ i : Fin k,σ i ≠ γ i by
    exact this #(c (Equiv.refl _)) (Equiv.refl _) ἠ
  intro n;induction n with
  | zero =>
    intro τ w;refine ⟨τ,λ i l => ?_⟩;have e : i∈c τ := Ὦ ⟨ἷ i,l⟩;have z : 0 < #(c τ):=ώ ⟨i,e⟩;omega
  | succ n B =>
    intro τ w;by_cases f : (c τ).Nonempty
    · have ⟨i,l⟩:=f
      have o:=(Ὥ l).2
      obtain ⟨j,g⟩ : ∃ j : Fin k,γ j ≠ γ i:=by
        have ⟨a,b,s⟩:=t;by_cases y : γ a = γ i
        · exact ⟨b,by rw [← y];exact s.symm⟩
        · exact ⟨a,y⟩
      have u : i≠j:=λ h=>g (h▸rfl);let τ':=(Ἇ i j).trans τ
      have p : c τ'⊆(c τ).erase i:=by
        intro x A;have d:=(Ὥ A).2
        have m : x≠i:=by
          intro h;subst h;have q : τ' x = τ j:=by simp [τ']
          rw [q] at d;have : τ j = τ x:=d.trans o.symm;exact u (τ.injective this).symm
        have r : x≠j:=by
          intro h;subst h;have q : τ' x = τ i:=by simp [τ']
          rw [q,o] at d;exact g d.symm
        have v : τ x = γ x:=by
          have : τ' x = τ x:=by simp [τ',Equiv.swap_apply_of_ne_of_ne m r]
          rwa [← this]
        exact ή ⟨m,Ὦ ⟨ἷ x,v⟩⟩
      have hcard' : #(c τ') ≤ n:=by
        have q:=Ὀ p;have C:=ὃ l;omega
      exact B τ' hcard'
    · rw [Finset.not_nonempty_iff_eq_empty] at f
      refine ⟨τ,λ i l => ?_⟩
      have e : i∈c τ := Ὦ ⟨ἷ i,l⟩;rw [f] at e;exact Ἱ i e
lemma Ð {k : ℕ} {l c G : ū} {e : Ζ} {v : ℕ}
    {A S : Fin k → Ζ} (j : Ÿ k l c G e v A S) (i : Fin k) :
    A i⊆c.verts.erase v:=by
  have d : 𝕢 v (A i)∈c.edges.filter (λ f=>v∈f):=by
    rw [(𝕖 j)];exact ὰ ⟨i,ἷ i,rfl⟩
  intro a h;exact ή ⟨λ g=>((𝕗 j) i).1 (g▸h),𝕘 c _ ((Ὥ d).1) (Ἣ h)⟩
lemma Ñ {k : ℕ} {a c G : ū} {e : Ζ} {v : ℕ}
    {A S : Fin k → Ζ} (b : Ÿ k a c G e v A S) (i : Fin k) :
    S i⊆a.verts :=
  ((𝕕 b) i).2.trans (𝕘 a e b.2.2.1)
lemma Ò {k : ℕ} {q n G : ū} {e : Ζ} {v : ℕ}
    {A S : Fin k → Ζ} (d : Ÿ k q n G e v A S) :
    Ἆ (λ i : Fin k=>S i∪A i):=by
  intro i j c;dsimp at c;apply d.2.2.2.2.1;have b:=d.2.1;have o:=(Ð d i).trans (ὖ _ _);have p:=(Ð d j).trans (ὖ _ _);have l:=Ñ d i;have h:=Ñ d j;ext a;constructor
  · intro f
    have : a∈S j∪A j:=c▸ἳ _ f;rcases ὶ this with g | m
    · exact ἢ (o f) (ύ b (h g))
    · exact m
  · intro f
    have : a∈S i∪A i:=𝕚 c▸ἳ _ f;rcases ὶ this with g | m
    · exact ἢ (p f) (ύ b (l g))
    · exact m
lemma Ó {k : ℕ} {g h G : ū} {e : Ζ} {v : ℕ}
    {A S : Fin k → Ζ} (j : Ÿ k g h G e v A S) :
    Disjoint (g.edges.erase e) (h.edges.filter (λ f=>v∉f)) ∧
    Disjoint (g.edges.erase e) (univ.image (λ i : Fin k=>S i∪A i)) ∧
    Disjoint (h.edges.filter (λ f=>v∉f)) (univ.image (λ i : Fin k=>S i∪A i)):=by
  have b:=j.2.1;refine ⟨?_,?_,?_⟩
  · rw [Ἳ]
    intro f c d;have m:=𝕙 g f (Ἢ c);have ⟨x,r⟩:=ὼ (by omega : 0 < #f)
    exact ύ b (𝕘 g f (Ἢ c) r)
      (𝕘 h f (Ὥ d).1 r)
  · rw [Ἳ]
    intro f c d;rcases Ὧ d with ⟨i,-,rfl⟩;have ⟨a,q⟩:=((𝕗 j) i).2;exact ύ b (𝕘 g _ (Ἢ c) (ἳ _ q)) ((ὖ _ _) (Ð j i q))
  · rw [Ἳ]
    intro f c d;rcases Ὧ d with ⟨i,-,rfl⟩;have ⟨s,t⟩:=((𝕕 j) i).1;exact ύ b (Ñ j i t) (𝕘 h _ (Ὥ c).1 (ἲ _ t))
lemma Ô {k : ℕ} {h g G : ū} {e : Ζ} {v : ℕ}
    {A S : Fin k → Ζ} (f : Ÿ k h g G e v A S) :
    G.verts \ h.verts=g.verts.erase v:=by
  rw [(𝕔 f)];ext x;simp only [ἵ,ἴ,ἱ];constructor
  · rintro ⟨c | ⟨a,b⟩,d⟩
    · exact ἢ c d
    · exact ⟨a,b⟩
  · rintro ⟨a,b⟩
    exact ⟨Ἒ ⟨a,b⟩,λ c=>ύ f.2.1 c b⟩
lemma Õ {k : ℕ} {l n G : ū} {e : Ζ} {v : ℕ}
    {A S : Fin k → Ζ} (b : Ÿ k l n G e v A S) :
    edgeCut G l.verts=univ.image (λ i : Fin k=>S i∪A i):=by
  have c:=Ô b;ext f;simp only [edgeCut,ἧ,c];constructor
  · rintro ⟨d,⟨x,g⟩,⟨y,j⟩⟩
    rw [(𝕓 b)] at d;rcases ὶ d with h | p
    · rcases ὶ h with q | r
      · rw [Ἦ,ἱ] at j
        exact ἢ (𝕘 l f (Ἢ q) j.1)
          (Ἴ.mp b.2.1 j.2.2)
      · rw [Ἦ] at g
        exact ἢ (𝕘 n f (Ὥ r).1 g.1)
          (ύ b.2.1 g.2)
    · exact p
  · intro d
    rcases Ὧ d with ⟨i,-,rfl⟩;refine ⟨?_,?_,?_⟩
    · rw [(𝕓 b)]
      exact ἳ _ (ὰ ⟨i,ἷ i,rfl⟩)
    · have ⟨s,o⟩:=((𝕕 b) i).1
      exact ⟨s,έ ⟨ἲ _ o,Ñ b i o⟩⟩
    · have ⟨a,m⟩:=((𝕗 b) i).2
      exact ⟨a,έ ⟨ἳ _ m,Ð b i m⟩⟩
lemma Ö {k : ℕ} {a c G : ū} {e : Ζ} {v : ℕ}
    {A S : Fin k → Ζ} (b : Ÿ k a c G e v A S) :
    #(edgeCut G a.verts)=k:=by
  rw [Õ b,Ὅ _ (Ò b)];simp
lemma Ø {k : ℕ} {g b G : ū} {e : Ζ} {v : ℕ}
    {A S : Fin k → Ζ} (a : Ÿ k g b G e v A S) :
    #G.verts+1=#g.verts+#b.verts ∧
    #G.edges+1=#g.edges+#b.edges:=by
  have r : #G.verts+1=#g.verts+#b.verts:=by
    rw [(𝕔 a)];have d : Disjoint g.verts (b.verts.erase v):=a.2.1.mono_right (ὖ _ _);rw [ὄ d];have y:=ὂ a.2.2.2.1;omega
  have t : #G.edges+1=#g.edges+#b.edges:=by
    have ⟨h,n,l⟩:=Ó a;rw [(𝕓 a)]
    have c : Disjoint ((g.edges.erase e)∪(b.edges.filter (λ f=>v∉f)))
        (𝕡 (λ i : Fin k=>S i∪A i)) :=
      Finset.disjoint_union_left.mpr ⟨n,l⟩
    rw [ὄ c,ὄ h];rw [Ὅ _ (Ò a),Finset.card_univ,Fintype.card_fin];have u:=ὂ a.2.2.1;have x : #(b.edges.filter (λ f=>v∈f))+#(b.edges.filter (λ f=>v∉f))=#b.edges:=ὑ (λ f=>v∈f)
    have w : #(b.edges.filter (λ f=>v∈f))=k:=by
      rw [(𝕖 a)]
      have m : Ἆ (λ i : Fin k=>𝕢 v (A i)):=by
        intro i j o;apply a.2.2.2.2.1;have p:=((𝕗 a) i).1;have q:=((𝕗 a) j).1;have h':=Ἓ (λ s=>Finset.erase s v) o;simpa [ὕ p,ὕ q] using h'
      rw [Ὅ _ m,Finset.card_univ,Fintype.card_fin]
    omega
  exact ⟨r,t⟩
lemma Ù {k : ℕ} {K J G : ū} {e : Ζ} {v : ℕ}
    {A S : Fin k → Ζ}
    (ᾂ : ű K k) (ᾍ : ű J k) (d : Ÿ k K J G e v A S) :
    ű G k:=by
  have ῥ : 2 ≤ k:=d.1;have ῢ : 1 ≤ k:=by omega
  have : NeZero k:=⟨by omega⟩
  have ᾑ : ¬ Ů G k:=by
    rintro ⟨c,Ὴ⟩
    by_cases D : ∃ x∈e,∃ y∈e,c x≠c y
    · apply ᾂ.1
      refine ⟨c,λ f X => ?_⟩
      by_cases ᾄ : f=e
      · exact ᾄ▸D
      · exact Ὴ f (by
          rw [(𝕓 d)];exact ἲ _ (ἲ _ (ή ⟨ᾄ,X⟩)))
    · push Not at D
      have ᾦ : Ο e:=ὼ (by have:=𝕙 K e d.2.2.1;omega)
      have ⟨ᾱ,ᾙ⟩:=ᾦ;let α:=c ᾱ;let E : ℕ → Fin k:=λ x=>if x=v then α else c x;apply ᾍ.1;refine ⟨E,λ f X => ?_⟩;by_cases L : v∈f
      · have o : f∈J.edges.filter (λ g=>v∈g):=Ὦ ⟨X,L⟩
        rw [(𝕖 d)] at o;rcases Ὧ o with ⟨i,-,rfl⟩
        have Ὲ : S i∪A i∈G.edges:=by
          rw [(𝕓 d)];exact ἳ _ (ὰ ⟨i,ἷ i,rfl⟩)
        have ⟨x,n,y,z,l⟩:=Ὴ (S i∪A i) Ὲ;have W : ¬ (c x = α ∧ c y = α):=λ h=>l (h.1.trans h.2.symm)
        obtain ⟨a,p,ῄ⟩ : ∃ a∈A i,c a ≠ α := by
          by_cases N : c x = α
          · have ᾎ : c y ≠ α := λ h=>W ⟨N,h⟩
            have ᾭ : y∈A i:=by
              rcases ὶ z with ῇ | ᾭ
              · exact ἢ (D y (((𝕕 d) i).2 ῇ) ᾱ ᾙ) ᾎ
              · exact ᾭ
            exact ⟨y,ᾭ,ᾎ⟩
          · have ᾫ : x∈A i:=by
              rcases ὶ n with ῖ | ᾫ
              · exact ἢ (D x (((𝕕 d) i).2 ῖ) ᾱ ᾙ) N
              · exact ᾫ
            exact ⟨x,ᾫ,N⟩
        have ᾬ : a≠v:=λ h=>((𝕗 d) i).1 (h▸p);refine ⟨v,Ἤ v _,a,Ἣ p,?_⟩;simp [E,ᾬ,ῄ.symm]
      · have ΐ : f∈G.edges:=by
          rw [(𝕓 d)];exact ἲ _ (ἳ _ (Ὦ ⟨X,L⟩))
        have ⟨x,n,y,z,l⟩:=Ὴ f ΐ;have M : x≠v:=λ h=>L (h▸n);have ᾥ : y≠v:=λ h=>L (h▸z);exact ⟨x,n,y,z,by simp [E,M,ᾥ,l]⟩
  have U : ∀ f∈G.edges,Ů (delEdge G f) k:=by
    have t : ∀ Ά ᾼ:Ζ, ᾼ ∈ J.edges →
        (∀ g ∈ J.edges.filter (λ g => v ∉ g), g ≠ Ά → g ≠ ᾼ) →
        (∀ i : Fin k, S i ∪ A i ≠ Ά → 𝕢 v (A i) ≠ ᾼ) → Ů (delEdge G Ά) k := by
      intro Ά ᾼ Ὶ ᾔ ᾪ
      have ⟨E, ᾆ⟩:=Ä ᾍ Ὶ; have ⟨ᾏ, ᾟ⟩:=Ä ᾂ d.2.2.1
      have Y : ∀ x ∈ e, ∀ y ∈ e, ᾏ x = ᾏ y := by
        by_contra h; push Not at h; apply ᾂ.1; refine ⟨ᾏ, λ g I => ?_⟩
        by_cases ᾳ : g = e <;> [exact ᾳ ▸ h; exact ᾟ g (ή ⟨ᾳ, I⟩)]
      have ⟨ᾱ, ᾙ⟩:=ὼ (by have := 𝕙 K e d.2.2.1; omega : 0 < #e)
      let σ : ἐ (Fin k) := Ἇ (ᾏ ᾱ) (E v); let B : ℕ → Fin k := σ ∘ ᾏ
      have ᾓ : ŭ (delEdge K e) k B := (Â σ).mpr ᾟ
      have ᾮ : ∀ x ∈ e, B x = E v := λ x n => by simp [B, σ, Y x n ᾱ ᾙ]
      let c : ℕ → Fin k := λ x => if x ∈ K.verts then B x else E x
      refine ⟨c, λ g I => ?_⟩
      have ᾀ := Ἢ I; have V := (ὴ I).1; rw [(𝕓 d)] at ᾀ
      rcases ὶ ᾀ with ᾅ | ᾢ
      · rcases ὶ ᾅ with O | F
        · have ⟨x, n, y, z, l⟩:=ᾓ g O
          exact ⟨x, n, y, z, by simp [c, 𝕘 K g (Ἢ O) n, 𝕘 K g (Ἢ O) z, l]⟩
        · have ⟨x, n, y, z, l⟩:=ᾆ g (ή ⟨ᾔ g F V, (Ὥ F).1⟩)
          exact ⟨x, n, y, z, by simp [c, Ἴ.mp d.2.1 (𝕘 J g (Ὥ F).1 n), Ἴ.mp d.2.1 (𝕘 J g (Ὥ F).1 z), l]⟩
      · rcases Ὧ ᾢ with ⟨i, -, rfl⟩
        have ᾊ := (Ὥ (d.2.2.2.2.2.2.1.symm ▸ ὰ ⟨i, ἷ i, rfl⟩)).1
        have ⟨x, n, y, z, l⟩:=ᾆ (𝕢 v (A i)) (ή ⟨ᾪ i V, ᾊ⟩)
        obtain ⟨a, p, ᾌ⟩ : ∃ a ∈ A i, E a ≠ E v := by
          by_cases N : E x = E v
          · have ᾎ : E y ≠ E v := λ h => l (N.trans h.symm)
            exact ⟨y, (ά z).resolve_left (λ h => ᾎ (h ▸ rfl)), ᾎ⟩
          · exact ⟨x, (ά n).resolve_left (λ h => N (h ▸ rfl)), N⟩
        have ⟨s, ᾇ⟩:=((𝕕 d) i).1
        exact ⟨s, ἲ _ ᾇ, a, ἳ _ p,
          by simp [c, Ñ d i ᾇ, Ἴ.mp d.2.1 ((ὖ _ _) (Ð d i p)), ᾮ s (((𝕕 d) i).2 ᾇ), ᾌ.symm]⟩
    intro f X;rw [(𝕓 d)] at X;rcases ὶ X with ῒ | ῦ
    · rcases ὶ ῒ with ᾰ | ῃ
      ·
        have ⟨B,ᾓ⟩:=Ä ᾂ (Ἢ ᾰ)
        let G₂mv : ū :=
          { verts:=J.verts.erase v
            edges:=J.edges.filter (λ g=>v∉g)
            edge_sub:=λ g I x n =>
              ή ⟨λ M=>(Ὥ I).2 (M▸n),𝕘 J g (Ὥ I).1 n⟩
            edge_card:=λ g I=>𝕙 J g (Ὥ I).1 }
        have H : Ű G₂mv J:=by
          refine ⟨⟨ὖ _ _,Ὓ _ _⟩,Ἑ ?_⟩
          intro r;have : v∈G₂mv.verts:=𝕚 r▸d.2.2.2.1;exact Ἲ v J.verts this
        have ⟨E,ᾆ⟩:=ᾍ.2 G₂mv H
        have Q : ∀ γ : Fin k,∃ i : Fin k,∀ a∈A i,E a = γ := by
          intro γ;by_contra hnone;push Not at hnone;let c₂' : ℕ → Fin k:=λ x=>if x=v then γ else E x;apply ᾍ.1;refine ⟨c₂',λ g I => ?_⟩;by_cases ᾛ : v∈g
          · have T : g∈J.edges.filter (λ h=>v∈h):=Ὦ ⟨I,ᾛ⟩
            rw [(𝕖 d)] at T;rcases Ὧ T with ⟨i,-,rfl⟩;have ⟨a,p,ᾌ⟩:=hnone i;have ᾬ : a≠v:=λ h=>((𝕗 d) i).1 (h▸p)
            exact ⟨v,Ἤ v _,a,Ἣ p,
              by simp [c₂',ᾬ,ᾌ.symm]⟩
          · have ⟨x,n,y,z,l⟩:=ᾆ g (Ὦ ⟨I,ᾛ⟩)
            have M : x≠v:=λ h=>ᾛ (h▸n);have ᾥ : y≠v:=λ h=>ᾛ (h▸z);exact ⟨x,n,y,z,by simp [c₂',M,ᾥ,l]⟩
        choose idx hidx using Q
        have C : Ἆ idx:=by
          intro Ί ῤ r;have ⟨a,ῂ⟩:=((𝕗 d) (idx Ί)).2;exact (hidx Ί a ῂ).symm.trans (hidx ῤ a (r▸ῂ))
        let q:=(Equiv.ofBijective idx (Finite.injective_iff_bijective.mp C)).symm
        have ᾉ : ∀ i : Fin k,∀ a∈A i,E a = q i:=by
          intro i a ῂ;have ᾃ:=hidx (q i) a;have ᾈ : idx (q i)=i:=(Equiv.ofBijective idx (Finite.injective_iff_bijective.mp C)).apply_symm_apply i;rw [ᾈ] at ᾃ;exact ᾃ ῂ
        have ⟨Ή,Ῐ,ῆ,ῌ,Ὰ⟩:=ᾓ e (ή ⟨(ὴ ᾰ).1.symm,d.2.2.1⟩)
        have R : ∃ γ : Fin k → Fin k,(∃ a b : Fin k,γ a ≠ γ b)∧∀ i : Fin k,(∃ ᾯ∈S i,∃ ᾣ∈S i,B ᾯ≠B ᾣ)∨(∀ s∈S i,B s = γ i):=by
          by_cases m : ∃ P : Fin k,∃ ᾯ∈S P,∃ ᾣ∈S P,B ᾯ≠B ᾣ
          · have ⟨P,ᾯ,ᾗ,ᾣ,ᾜ,ᾠ⟩:=m
            have ᾞ : ∃ ᾒ : Fin k,ᾒ≠P:=by
              by_cases ῡ : P=⟨0,by omega⟩
              · exact ⟨⟨1,by omega⟩,by rw [ῡ];intro h;have:=Ἓ Fin.val h;simp at this⟩
              · exact ⟨⟨0,by omega⟩,ἡ ῡ⟩
            have ⟨ᾒ,ᾩ⟩:=ᾞ;have Z : ∀ i : Fin k,∃ s,s∈S i:=λ i=>((𝕕 d) i).1;choose rep hrep_mem using Z;let γ : Fin k → Fin k:=λ i=>if i=P then B (rep ᾒ)+1 else B (rep i);refine ⟨γ,⟨P,ᾒ,?_⟩,λ i => ?_⟩
            · simp only [γ,↓reduceIte,ᾩ]
              intro h;have ᾶ:=Ἓ Fin.val (add_left_cancel (h.trans (add_zero _).symm));simp at ᾶ;have : 1 % k=1:=Φ (by omega)
              omega
            · by_cases ῠ : i=P
              · subst ῠ;exact Ἑ ⟨ᾯ,ᾗ,ᾣ,ᾜ,ᾠ⟩
              · by_cases ᾤ : ∃ u∈S i,∃ w∈S i,B u≠B w
                · exact Ἑ ᾤ
                · push Not at ᾤ
                  exact Ἒ (λ s ᾇ=>by simp [γ,ῠ,↓reduceIte];exact ᾤ s ᾇ (rep i) (hrep_mem i))
          · push Not at m
            have Z : ∀ i : Fin k,∃ s,s∈S i:=λ i=>((𝕕 d) i).1;choose rep hrep_mem using Z;let γ : Fin k → Fin k:=λ i=>B (rep i);have ⟨ᾒ,_,ᾴ⟩:=ό (d.2.2.2.2.2.2.2.2.1.symm▸Ῐ);have ⟨ᾷ,_,Ᾰ⟩:=ό (d.2.2.2.2.2.2.2.2.1.symm▸ῌ);refine ⟨γ,⟨ᾒ,ᾷ,?_⟩,λ i=>Ἒ (λ s ᾇ=>m i s ᾇ (rep i) (hrep_mem i))⟩;intro r;apply Ὰ
            calc B Ή=B (rep ᾒ):=m ᾒ Ή ᾴ (rep ᾒ) (hrep_mem ᾒ)
              _=B (rep ᾷ):=r
              _=B ῆ:=(m ᾷ ῆ Ᾰ (rep ᾷ) (hrep_mem ᾷ)).symm
        have ⟨γ,ᾧ,ᾐ⟩:=R;have ⟨τ,ΰ⟩:=Ï γ ᾧ;let σ:=q.symm.trans τ;let c : ℕ → Fin k:=λ x=>if x∈K.verts then B x else σ (E x);refine ⟨c,λ g I => ?_⟩;have ᾀ:=Ἢ I;have V:=(ὴ I).1;rw [(𝕓 d)] at ᾀ;rcases ὶ ᾀ with ᾅ | ᾢ
        · rcases ὶ ᾅ with O | F
          · have ᾚ:=ή ⟨V,Ἢ O⟩
            have ⟨x,n,y,z,l⟩:=ᾓ g ᾚ
            exact ⟨x,n,y,z,by
              simp [c,𝕘 K g (Ἢ O) n,𝕘 K g (Ἢ O) z,l]⟩
          · have ⟨x,n,y,z,l⟩:=ᾆ g F
            have ᾨ:=Ἴ.mp d.2.1 (𝕘 J g (Ὥ F).1 n);have ῐ:=Ἴ.mp d.2.1 (𝕘 J g (Ὥ F).1 z);exact ⟨x,n,y,z,by simp [c,ᾨ,ῐ];exact l⟩
        · rcases Ὧ ᾢ with ⟨i,-,rfl⟩
          have ⟨a,p⟩:=((𝕗 d) i).2;have Έ:=Ἴ.mp d.2.1 ((ὖ _ _) (Ð d i p))
          have ῗ : c a = τ i:=by
            simp [c,Έ,↓reduceIte,σ,Equiv.trans_apply,ᾉ i a p,Equiv.symm_apply_apply]
          rcases ᾐ i with ⟨ᾯ,ᾗ,ᾣ,ᾜ,ᾲ⟩ | ᾖ
          · exact ⟨ᾯ,ἲ _ ᾗ,ᾣ,ἲ _ ᾜ,
              by simp [c,Ñ d i ᾗ,Ñ d i ᾜ,ᾲ]⟩
          · have ⟨s,ᾇ⟩:=((𝕕 d) i).1
            exact ⟨s,ἲ _ ᾇ,a,ἳ _ p,
              by simp [c,Ñ d i ᾇ,ῗ,ᾖ s ᾇ,(ΰ i).symm]⟩
      · exact t f f (Ὥ ῃ).1 (λ _ _ h => h) (λ i _ r => (Ὥ ῃ).2 (r ▸ Ἤ v _))
    · rcases Ὧ ῦ with ⟨P, -, rfl⟩
      exact t (S P ∪ A P) (𝕢 v (A P)) (Ὥ (d.2.2.2.2.2.2.1.symm ▸ ὰ ⟨P, ἷ P, rfl⟩)).1
        (λ g I _ r => (Ὥ I).2 (r ▸ Ἤ v _))
        (λ i V r => V (Ἓ (λ j => S j ∪ A j) (d.2.2.2.2.1 (by simpa [ὕ ((𝕗 d) i).1, ὕ ((𝕗 d) P).1] using Ἓ (λ s => ὀ s v) r))))
  have ᾋ : ∀ x∈G.verts,∃ f∈G.edges,x∈f:=by
    intro x n;rw [(𝕔 d)] at n;rcases ὶ n with ᾨ | Ῑ
    · have ⟨f,X,ᾁ⟩:=Æ ᾂ ᾨ
      by_cases ᾄ : f=e
      · subst ᾄ
        have ⟨i,_,ῑ⟩:=ό (d.2.2.2.2.2.2.2.2.1.symm▸ᾁ)
        exact ⟨S i∪A i,by rw [(𝕓 d)];exact ἳ _ (ὰ ⟨i,ἷ i,rfl⟩), ἲ _ ῑ⟩
      · exact ⟨f,by rw [(𝕓 d)];exact ἲ _ (ἲ _ (ή ⟨ᾄ,X⟩)),ᾁ⟩
    · have ⟨M,Ᾱ⟩:=ὴ Ῑ
      have ⟨f,X,ᾁ⟩:=Æ ᾍ Ᾱ;by_cases L : v∈f
      · have o : f∈J.edges.filter (λ g=>v∈g):=Ὦ ⟨X,L⟩
        rw [(𝕖 d)] at o;rcases Ὧ o with ⟨i,-,rfl⟩
        exact ⟨S i∪A i,by rw [(𝕓 d)];exact ἳ _ (ὰ ⟨i,ἷ i,rfl⟩), ἳ _ ((ά ᾁ).resolve_left M)⟩
      · exact ⟨f,by rw [(𝕓 d)];exact ἲ _ (ἳ _ (Ὦ ⟨X,L⟩)),ᾁ⟩
  exact Å ᾑ ᾋ U
lemma Ú {k : ℕ} {j F G : ū} {e : Ζ} {v : ℕ}
    {A S : Fin k → Ζ} (c : Ÿ k j F G e v A S)
    {U : Ζ} (t : U⊆j.verts) :
    #(edgeCut G U) =
      #(edgeCut (delEdge j e) U) +
        (k - #(univ.filter (λ i : Fin k=>S i⊆j.verts \ U))):=by
  have I : U⊆G.verts:=t.trans (by rw [(𝕔 c)];exact subset_union_left)
  have d : edgeCut G U =
      edgeCut (delEdge j e) U ∪
        (𝕟 (λ i : Fin k=>¬ (S i⊆j.verts \ U))).image (λ i=>S i∪A i):=by
    ext f
    simp only [edgeCut,ἴ,ἧ,Ἡ];constructor
    · rintro ⟨q,⟨x,g⟩,⟨y,l⟩⟩
      rw [(𝕓 c)] at q;rcases ὶ q with C | J
      · rcases ὶ C with u | K
        · left
          refine ⟨u,⟨x,g⟩,?_⟩
          rw [Ἦ,ἵ] at l
          exact ⟨y,έ ⟨l.1,ὸ
            ⟨𝕘 j f (Ἢ u) l.1,l.2.2⟩⟩⟩
        · rw [Ἦ] at g
          exact ἢ (𝕘 F f (Ὥ K).1 g.1)
            (ύ c.2.1 (t g.2))
      · rcases Ὧ J with ⟨i,-,rfl⟩
        right
        refine ⟨i,⟨ἷ i,?_⟩,rfl⟩
        intro r;rw [Ἦ] at g;rcases ὶ g.1 with w | D
        · exact (ί (r w)).2 g.2
        · exact ύ c.2.1 (t g.2)
            ((ὖ _ _) (Ð c i D))
    · rintro (⟨u,⟨x,g⟩,⟨y,l⟩⟩ | ⟨i,⟨-,n⟩,rfl⟩)
      · refine ⟨by rw [(𝕓 c)];exact ἲ _ (ἲ _ u),⟨x,g⟩,?_⟩
        rw [Ἦ,ἵ] at l
        exact ⟨y,έ ⟨l.1,ὸ
          ⟨by rw [(𝕔 c)];exact ἲ _ l.2.1,l.2.2⟩⟩⟩
      · refine ⟨by rw [(𝕓 c)];exact ἳ _ (ὰ ⟨i,ἷ i,rfl⟩),?_,?_⟩
        · rw [ὠ] at n
          have ⟨s,H,p⟩:=n
          have z : s∈U:=by
            by_contra hsU';exact p (ὸ ⟨Ñ c i H,hsU'⟩)
          exact ⟨s,έ ⟨ἲ _ H,z⟩⟩
        · have ⟨a,o⟩:=((𝕗 c) i).2
          have E : a∈G.verts:=by
            rw [(𝕔 c)];exact ἳ _ (Ð c i o)
          have B : a∉U:=λ h =>
            ύ c.2.1 (t h) ((ὖ _ _) (Ð c i o))
          exact ⟨a,έ ⟨ἳ _ o,ὸ ⟨E,B⟩⟩⟩
  have b : Disjoint (edgeCut (delEdge j e) U)
      ((univ.filter (λ i : Fin k=>¬ (S i⊆j.verts \ U))).image (λ i=>S i∪A i)):=by
    exact ((Ó c).2.1).mono (Ὓ _ _) (ὒ (Ὓ _ _))
  rw [d,ὄ b,Ὅ _ (Ò c)]
  have m:=card_filter_add_card_filter_not
    (s:=(univ : Η (Fin k))) (λ i : Fin k=>S i⊆j.verts \ U)
  simp [Finset.card_univ,Fintype.card_fin] at m;omega
lemma Û {k : ℕ} {b L G : ū} {e : Ζ} {v : ℕ}
    {A S : Fin k → Ζ}
    (w : ű b k) (y : ű L k) (r : Ÿ k b L G e v A S)
    {U : Ζ} (n : U⊆b.verts) :
    let p:=#(univ.filter (λ i : Fin k=>S i⊆U))
    let q:=#(univ.filter (λ i : Fin k=>S i⊆b.verts \ U))
    let val:=#(edgeCut (delEdge b e) U)+k - max p q
    (∀ Z⊆G.verts,Z∩b.verts=U → val ≤ #(edgeCut G Z)) ∧
    (∃ Z⊆G.verts,Z∩b.verts=U∧#(edgeCut G Z)=val):=by
  intro p q val;have M:=r.1;have u : 1 ≤ k:=by omega
  have a : b.verts⊆G.verts:=by
    rw [(𝕔 r)];exact subset_union_left
  have o:=È u w
  have t : (G.verts \ b.verts).Nonempty:=by
    rw [Ô r];have E:=É (by omega) y
    have Q:=ὂ r.2.2.2.1;exact ὼ (by omega)
  have z : ∀ W⊆G.verts,Ο W → (G.verts \ W).Nonempty → #(edgeCut G b.verts) ≤ #(edgeCut G W):=by
    intro W K O H;rw [Ö r];exact Ê u (Ù w y r) K O H
  have g:=Ú r n
  have d : #(edgeCut G (U∪(G.verts \ b.verts)))=#(edgeCut (delEdge b e) U)+(k - p):=by
    have l : U∪(G.verts \ b.verts)⊆G.verts:=Ὑ (n.trans a) ὗ
    have s : G.verts \ (U∪(G.verts \ b.verts))=b.verts \ U:=by
      ext x
      simp only [ἵ,ἴ];constructor
      · rintro ⟨I,m⟩
        refine ⟨?_,λ c=>m (Ἑ c)⟩
        by_contra f
        exact m (Ἒ ⟨I,f⟩)
      · rintro ⟨f,c⟩
        refine ⟨a f,?_⟩
        rintro (h | ⟨_,h⟩)
        · exact c h
        · exact h f
    rw [← Ì G l,s,Ú r ὗ,Ἷ n,Ì (delEdge b e) n]
  have F : p ≤ k:=by
    have:=ὐ (univ : Η (Fin k)) (λ i=>S i⊆U);simpa using this
  have J : q ≤ k:=by
    have:=ὐ (univ : Η (Fin k)) (λ i=>S i⊆b.verts \ U);simpa using this
  have j : min #(edgeCut G U) #(edgeCut G (U∪(G.verts \ b.verts)))=val:=by
    rw [g,d];dsimp [val];omega
  constructor
  · intro Z D C
    rw [← j];exact Î a o t z n D C
  · by_cases N : p ≤ q
    · refine ⟨U,n.trans a,Finset.inter_eq_left.mpr n,?_⟩
      rw [g];dsimp [val];omega
    · refine ⟨U∪(G.verts \ b.verts),Ὑ (n.trans a) ὗ,?_,?_⟩
      · ext x
        simp only [Ἦ,ἴ,ἵ];constructor
        · rintro ⟨c | ⟨_,f⟩,B⟩
          · exact c
          · exact ἢ B f
        · intro c;exact ⟨Ἑ c,n c⟩
      · rw [d];dsimp [val];omega
lemma Ü (a : ū) {e U : Ζ} (l : e∈a.edges) :
    #(edgeCut a U) =
      #(edgeCut (delEdge a e) U)+(if Ŵ a.verts U e then 1 else 0):=by
  by_cases i : Ŵ a.verts U e
  · have g:=Ὦ ⟨l,i⟩
    have c : edgeCut (delEdge a e) U=(edgeCut a U).erase e:=by
      ext f
      simp only [edgeCut,ἧ,ἱ];tauto
    rw [c,if_pos i,ὂ g]
  · have d : e∉edgeCut a U:=λ h=>i (Ὥ h).2
    have c : edgeCut (delEdge a e) U=edgeCut a U:=by
      ext f
      simp only [edgeCut,ἧ,ἱ];constructor
      · rintro ⟨⟨_,k⟩,b⟩;exact ⟨k,b⟩
      · rintro ⟨k,b⟩
        exact ⟨⟨λ j=>d (Ὦ ⟨l,j▸b⟩),k⟩,b⟩
    rw [c,if_neg i,add_zero]
lemma Ý {V U S : Ζ} (d : S⊆V) :
    ¬ Ŵ V U S↔S⊆U∨S⊆V \ U:=by
  constructor
  · intro h
    by_cases c : S⊆U
    · exact Ἑ c
    · right
      intro x a;refine ὸ ⟨d a,λ e=>h ⟨⟨x,έ ⟨a,e⟩⟩,?_⟩⟩;rw [ὠ] at c;have ⟨y,b,f⟩:=c;exact ⟨y,έ ⟨b,ὸ ⟨d b,f⟩⟩⟩
  · rintro (c | g) ⟨⟨x,a⟩,⟨y,b⟩⟩
    · rw [Ἦ,ἵ] at b
      exact b.2.2 (c b.1)
    · rw [Ἦ] at a
      exact (ί (g a.1)).2 a.2
lemma Þ {k : ℕ} {T l G : ū} {e : Ζ} {v : ℕ}
    {A S : Fin k → Ζ} (c : Ÿ k T l G e v A S)
    {W : Ζ} (R : W⊆l.verts.erase v) :
    #(edgeCut G W)=#(edgeCut l W):=by
  have C : v∉W:=λ h=>(ὴ (R h)).1 rfl;have p:=R.trans (ὖ _ _)
  have r : l.verts.erase v⊆G.verts:=by
    rw [(𝕔 c)];exact subset_union_right
  have q : edgeCut G W =
      (l.edges.filter (λ f=>v∉f∧(f∩W).Nonempty∧(f∩(l.verts \ W)).Nonempty)) ∪
      (𝕟 (λ i : Fin k=>(A i∩W).Nonempty)).image (λ i=>S i∪A i):=by
    ext f
    simp only [edgeCut,ἴ,ἧ,Ἡ];constructor
    · rintro ⟨B,⟨x,d⟩,⟨y,n⟩⟩
      rw [(𝕓 c)] at B;rcases ὶ B with K | U
      · rcases ὶ K with V | X
        · rw [Ἦ] at d
          exact ἢ (𝕘 T f (Ἢ V) d.1)
            (Ἴ.mp c.2.1 (p d.2))
        · left
          have ⟨b,m⟩:=Ὥ X;rw [Ἦ,ἵ] at n
          exact ⟨b,m,⟨x,d⟩,⟨y,έ ⟨n.1,ὸ
            ⟨𝕘 l f b n.1,n.2.2⟩⟩⟩⟩
      · rcases Ὧ U with ⟨i,-,rfl⟩
        right
        refine ⟨i,⟨ἷ i,?_⟩,rfl⟩
        rw [Ἦ] at d;rcases ὶ d.1 with D | L
        · exact ἢ (Ñ c i D) (Ἴ.mp c.2.1 (p d.2))
        · exact ⟨x,έ ⟨L,d.2⟩⟩
    · rintro (⟨b,m,⟨x,d⟩,⟨y,n⟩⟩ | ⟨i,⟨-,⟨a,w⟩⟩,rfl⟩)
      · refine ⟨by rw [(𝕓 c)];exact ἲ _ (ἳ _ (Ὦ ⟨b,m⟩)),⟨x,d⟩,?_⟩
        rw [Ἦ,ἵ] at n;have F : y≠v:=λ h=>m (h▸n.1)
        exact ⟨y,έ ⟨n.1,ὸ
          ⟨r (ή ⟨F,n.2.1⟩),n.2.2⟩⟩⟩
      · rw [Ἦ] at w
        have ⟨s,N⟩:=((𝕕 c) i).1
        have O : s∈G.verts:=by
          rw [(𝕔 c)];exact ἲ _ (Ñ c i N)
        have H : s∉W:=λ h=>ύ c.2.1 (Ñ c i N) (p h);exact ⟨by rw [(𝕓 c)];exact ἳ _ (ὰ ⟨i,ἷ i,rfl⟩),⟨a,έ ⟨ἳ _ w.1,w.2⟩⟩,⟨s,έ ⟨ἲ _ N,ὸ ⟨O,H⟩⟩⟩⟩
  have o : edgeCut l W =
      (l.edges.filter (λ f=>v∉f∧(f∩W).Nonempty∧(f∩(l.verts \ W)).Nonempty)) ∪
      (𝕟 (λ i : Fin k=>(A i∩W).Nonempty)).image (λ i=>𝕢 v (A i)):=by
    ext f
    simp only [edgeCut,ἴ,ἧ,Ἡ];constructor
    · rintro ⟨b,⟨x,d⟩,⟨y,n⟩⟩
      by_cases m : v∈f
      · right
        have u : f∈l.edges.filter (λ g=>v∈g):=Ὦ ⟨b,m⟩;rw [(𝕖 c)] at u;rcases Ὧ u with ⟨i,-,rfl⟩;refine ⟨i,⟨ἷ i,?_⟩,rfl⟩;rw [Ἦ] at d;have P : x≠v:=λ h=>C (h▸d.2);exact ⟨x,έ ⟨(ά d.1).resolve_left P,d.2⟩⟩
      · left;exact ⟨b,m,⟨x,d⟩,⟨y,n⟩⟩
    · rintro (⟨b,_,d,n⟩ | ⟨i,⟨-,⟨a,w⟩⟩,rfl⟩)
      · exact ⟨b,d,n⟩
      · rw [Ἦ] at w
        have t:=(Ὥ (c.2.2.2.2.2.2.1.symm▸ὰ ⟨i,ἷ i,rfl⟩)).1;exact ⟨t,⟨a,έ ⟨Ἣ w.1,w.2⟩⟩,⟨v,έ ⟨Ἤ v _,ὸ ⟨c.2.2.2.1,C⟩⟩⟩⟩
  have J : Disjoint (l.edges.filter (λ f=>v∉f∧(f∩W).Nonempty∧(f∩(l.verts \ W)).Nonempty))
      ((𝕟 (λ i : Fin k=>(A i∩W).Nonempty)).image (λ i=>S i∪A i)):=by
    exact ((Ó c).2.2).mono (λ f Q=>Ὦ ⟨(Ὥ Q).1,(Ὥ Q).2.1⟩)
      (ὒ (Ὓ _ _))
  have M : Disjoint (l.edges.filter (λ f=>v∉f∧(f∩W).Nonempty∧(f∩(l.verts \ W)).Nonempty))
      ((𝕟 (λ i : Fin k=>(A i∩W).Nonempty)).image (λ i=>𝕢 v (A i))):=by
    rw [Ἳ];intro f E b;rcases Ὧ b with ⟨i,-,rfl⟩;exact (Ὥ E).2.1 (Ἤ v _)
  have z : Ἆ (λ i : Fin k=>𝕢 v (A i)):=by
    intro i j I;apply c.2.2.2.2.1;have h':=Ἓ (λ s=>Finset.erase s v) I;simpa [ὕ ((𝕗 c) i).1,ὕ ((𝕗 c) j).1] using h'
  rw [q,o,ὄ J,ὄ M,Ὅ _ (Ò c),Ὅ _ z]
lemma ß {b V G : ū} {e : Ζ} {v : ℕ}
    {A S : Fin 2 → Ζ}
    (E : ų b) (F : ų V) (c : Ÿ 2 b V G e v A S) :
    ų G↔Ź b (S 0) (S 1):=by
  have J:=Ù E.1 F.1 c;have d:=Ñ c 0;have g:=Ñ c 1
  have C : S 0∪S 1=e:=by
    simpa [Fin.univ_succ] using (c.2.2.2.2.2.2.2.2.1)
  constructor
  · intro ᾥ x ᾉ y ᾎ M
    have ᾚ : x∈G.verts:=by rw [(𝕔 c)];exact ἲ _ ᾉ
    have ᾓ : y∈G.verts:=by rw [(𝕔 c)];exact ἲ _ ᾎ
    have ⟨Z,R,ᾕ,ᾀ,u⟩:=ᾥ.2 x ᾚ y ᾓ M;let U : Ζ := Z∩b.verts;have ᾆ : U⊆b.verts:=Ἵ;have K : x∈U:=έ ⟨ᾕ,ᾉ⟩;have I : y∉U:=λ h=>ᾀ (ὲ h).1;have ᾅ : 2 ≤ #(edgeCut b U):=Ê (by omega) E.1 ᾆ (⟨x,K⟩) (⟨y,ὸ ⟨ᾎ,I⟩⟩)
    have ᾦ:=(Û E.1 F.1 c ᾆ).1 Z R rfl;set p:=#(univ.filter (λ i : Fin 2=>S i⊆U));set q:=#(univ.filter (λ i : Fin 2=>S i⊆b.verts \ U));have k:=Ü b (U:=U) c.2.2.1;refine ⟨U,ᾆ,K,I,?_,?_⟩
    · by_cases o : Ŵ b.verts U e
      · rw [if_pos o] at k
        have ᾘ : p < 2:=by
          by_contra hge
          have l : #(univ.filter (λ i : Fin 2=>S i⊆U)) =
              #(univ : Η (Fin 2)):=by
            have:=ὐ (univ : Η (Fin 2)) (λ i=>S i⊆U);simp at this ⊢;omega
          have m:=ὢ (Ὓ _ _) (Ἕ l.symm);have X:=𝕚 m▸ἷ 0;have Y:=𝕚 m▸ἷ 1;have ᾈ:=(Ὥ X).2;have ᾍ:=(Ὥ Y).2;have T:=C▸Ὑ ᾈ ᾍ;exact (Ý (𝕘 b e c.2.2.1)).mpr (Ἑ T) o
        have ᾟ : q < 2:=by
          by_contra hge
          have l : #(univ.filter (λ i : Fin 2=>S i⊆b.verts \ U)) =
              #(univ : Η (Fin 2)):=by
            have:=ὐ (univ : Η (Fin 2)) (λ i=>S i⊆b.verts \ U);simp at this ⊢;omega
          have m:=ὢ (Ὓ _ _) (Ἕ l.symm);have X:=𝕚 m▸ἷ 0;have Y:=𝕚 m▸ἷ 1;have ᾈ:=(Ὥ X).2;have ᾍ:=(Ὥ Y).2;have B:=C▸Ὑ ᾈ ᾍ;exact (Ý (𝕘 b e c.2.2.1)).mpr (Ἒ B) o
        omega
      · rw [if_neg o,add_zero] at k
        have ᾗ : p ≤ 2:=by
          have:=ὐ (univ : Η (Fin 2)) (λ i=>S i⊆U);simpa using this
        have ᾝ : q ≤ 2:=by
          have:=ὐ (univ : Η (Fin 2)) (λ i=>S i⊆b.verts \ U);simpa using this
        omega
    · rintro ⟨r,N⟩
      have ᾂ : Ŵ b.verts U e:=⟨r.1.mono (inter_subset_inter ((𝕕 c) 0).2 Subset.rfl),r.2.mono (inter_subset_inter ((𝕕 c) 0).2 Subset.rfl)⟩;rw [if_pos ᾂ] at k
      have ᾡ : p=0:=by
        rw [card_eq_zero,Finset.filter_eq_empty_iff];intro i _ ᾌ;fin_cases i
        · exact (Ý d).mpr (Ἑ ᾌ) r
        · exact (Ý g).mpr (Ἑ ᾌ) N
      have ᾣ : q=0:=by
        rw [card_eq_zero,Finset.filter_eq_empty_iff];intro i _ ᾌ;fin_cases i
        · exact (Ý d).mpr (Ἒ ᾌ) r
        · exact (Ý g).mpr (Ἒ ᾌ) N
      omega
  · intro ᾇ
    refine ⟨J,λ x ᾉ y ᾎ M => ?_⟩
    rw [(𝕔 c)] at ᾉ ᾎ;have n : b.verts⊆G.verts:=by rw [(𝕔 c)];exact subset_union_left
    rcases ὶ ᾉ with D | H <;> rcases ὶ ᾎ with w | Q
    ·
      have ⟨U,ᾆ,K,I,ᾖ,ᾄ⟩:=ᾇ x D y w M;have ⟨Z,R,O,u⟩:=(Û E.1 F.1 c ᾆ).2;refine ⟨Z,R,(ὲ (𝕚 O▸K)).1,λ ᾀ=>I (O▸έ ⟨ᾀ,w⟩),?_⟩;rw [u];have k:=Ü b (U:=U) c.2.2.1;set p:=#(𝕟 (λ i : Fin 2=>S i⊆U));set q:=#(𝕟 (λ i : Fin 2=>S i⊆b.verts \ U));by_cases o : Ŵ b.verts U e
      · rw [if_pos o] at k
        have ᾒ : 1 ≤ max p q:=by
          have ᾛ : ¬ Ŵ b.verts U (S 0)∨¬ Ŵ b.verts U (S 1):=by tauto
          rcases ᾛ with ᾈ | ᾍ
          · rcases (Ý d).mp ᾈ with j | j
            · have ᾠ : 1 ≤ p:=ώ ⟨0,Ὦ ⟨ἷ _,j⟩⟩
              omega
            · have ᾞ : 1 ≤ q:=ώ ⟨0,Ὦ ⟨ἷ _,j⟩⟩
              omega
          · rcases (Ý g).mp ᾍ with j | j
            · have ᾠ : 1 ≤ p:=ώ ⟨1,Ὦ ⟨ἷ _,j⟩⟩
              omega
            · have ᾞ : 1 ≤ q:=ώ ⟨1,Ὦ ⟨ἷ _,j⟩⟩
              omega
        omega
      · rw [if_neg o,add_zero] at k
        rcases (Ý (𝕘 b e c.2.2.1)).mp o with T | B
        · have ᾢ : p=2:=by
            have : 𝕟 (λ i : Fin 2=>S i⊆U)=univ:=by
              ext i;simp [((𝕕 c) i).2.trans T]
            simp [p,this]
          omega
        · have ᾤ : q=2:=by
            have : 𝕟 (λ i : Fin 2=>S i⊆b.verts \ U)=univ:=by
              ext i;simp [((𝕕 c) i).2.trans B]
            simp [q,this]
          omega
    ·
      exact ⟨b.verts,n,D,λ w=>ύ c.2.1 w (Ἢ Q),Ἕ (Ö c)⟩
    ·
      refine ⟨G.verts \ b.verts,ὗ,ὸ ⟨by rw [(𝕔 c)];exact ἳ _ H,λ D=>ύ c.2.1 D (Ἢ H)⟩,λ P=>(ί P).2 w,?_⟩
      rw [Ì G n,Ö c]
    ·
      rcases F.2 x (Ἢ H) y (Ἢ Q) M with
        ⟨W,ᾋ,ᾏ,ᾐ,z⟩
      have f : V.verts.erase v⊆G.verts:=by
        rw [(𝕔 c)];exact subset_union_right
      by_cases ᾊ : v∈W
      · let W' : Ζ := V.verts \ W
        have s : W'⊆V.verts.erase v:=by
          intro a ᾑ;have ⟨ᾙ,ᾜ⟩:=ί ᾑ;exact ή ⟨λ ᾃ=>ᾜ (ᾃ▸ᾊ),ᾙ⟩
        refine ⟨G.verts \ W',ὗ,ὸ ⟨f H,λ ᾔ=>(ί ᾔ).2 ᾏ⟩,λ P=>(ί P).2 (ὸ ⟨Ἢ Q,ᾐ⟩),?_⟩
        rw [Ì G (s.trans f),Þ c s,Ì V ᾋ];exact z
      · have t : W⊆V.verts.erase v:=by
          intro a ᾑ;exact ή ⟨λ ᾃ=>ᾊ (ᾃ▸ᾑ),ᾋ ᾑ⟩
        refine ⟨W,t.trans f,ᾏ,ᾐ,?_⟩
        rw [Þ c t];exact z
lemma à {G H K : ū} (o : Ŭ G H) (p : Ŭ H K) :
    Ŭ G K:=by
  have ⟨f,a,b,l⟩:=o;have ⟨g,c,h,k⟩:=p;refine ⟨g ∘ f,?_,?_,?_⟩
  · intro x m y n d
    exact a m n (c (b▸Ἠ f m) (b▸Ἠ f n) d)
  · rw [← h,← b,ὓ]
  · rw [← k,← l,ὓ]
    congr 1;funext e;exact (ὓ).symm
lemma á {G H : ū} (h : Ŭ G H) : Ŭ H G:=by
  classical
  have ⟨f,m,c,t⟩:=h
  let g : ℕ → ℕ := λ y =>
    if k : y∈H.verts then
      Classical.choose (Ὧ (𝕚 c▸k))
    else 0
  have i : ∀ x∈G.verts,g (f x)=x:=by
    intro x o;have r:=c▸Ἠ f o;simp [g,r,↓reduceDIte];have d:=ἥ (Ὧ (𝕚 c▸r));exact m d.1 o d.2
  have p : ∀ y∈H.verts,f (g y)=y:=by
    intro y k;simp [g,k,↓reduceDIte];exact (ἥ (Ὧ (𝕚 c▸k))).2
  have j : ∀ y∈H.verts,g y∈G.verts:=by
    intro y k;simp [g,k,↓reduceDIte];exact (ἥ (Ὧ (𝕚 c▸k))).1
  refine ⟨g,?_,?_,?_⟩
  · intro C v B z l
    rw [← p C v,← p B z,l]
  · ext x
    simp only [Ἡ];constructor
    · rintro ⟨y,k,rfl⟩;exact j y k
    · intro o;exact ⟨f x,c▸Ἠ f o,i x o⟩
  · ext e
    simp only [Ἡ];constructor
    · rintro ⟨D,s,rfl⟩
      rw [← t] at s;rcases Ὧ s with ⟨u,q,rfl⟩
      have l : (𝕛 u f).image g=u:=by
        rw [ὓ];ext a;simp only [Ἡ,Ἅ];constructor
        · rintro ⟨b,w,rfl⟩;rwa [i b (𝕘 G u q w)]
        · intro n;exact ⟨a,n,i a (𝕘 G u q n)⟩
      rwa [l]
    · intro A
      refine ⟨𝕛 e f,t▸Ἠ _ A,?_⟩
      rw [ὓ];ext a;simp only [Ἡ,Ἅ];constructor
      · rintro ⟨b,w,rfl⟩;rwa [i b (𝕘 G e A w)]
      · intro n;exact ⟨a,n,i a (𝕘 G e A n)⟩
lemma â {G H : ū} (h : Ŭ G H) :
    #G.verts=#H.verts∧#G.edges=#H.edges:=by
  have ⟨f,a,n,o⟩:=h;constructor
  · rw [← n,Ὄ a]
  · rw [← o,Ὄ]
    intro m g l j c;dsimp at c;ext x;constructor
    · intro i
      have ⟨y,k,b⟩:=Ὧ (c▸Ἠ f i);have e:=a (𝕘 G m g i) (𝕘 G l j k) b.symm;exact e▸k
    · intro i
      have ⟨y,k,b⟩:=Ὧ (𝕚 c▸Ἠ f i);have e:=a (𝕘 G l j i) (𝕘 G m g k) b.symm;exact e▸k
lemma ã {G H : ū} (h : Ŭ G H) (k : ℕ) :
    Ů G k↔Ů H k:=by
  have a : ∀ {A B : ū},Ŭ A B → Ů B k → Ů A k:=by
    intro A B ⟨f,_,_,i⟩ ⟨c,n⟩;refine ⟨c ∘ f,λ e m => ?_⟩;have ⟨o,g,p,d,b⟩:=n (𝕛 e f) (i▸Ἠ _ m);rcases Ὧ g with ⟨x,j,rfl⟩;rcases Ὧ d with ⟨y,l,rfl⟩;exact ⟨x,j,y,l,b⟩
  exact ⟨a (á h),a h⟩
lemma ä {G H : ū} (h : Ŭ G H) {k : ℕ}
    (F : ű G k) : ű H k:=by
  have ⟨g,a,t,A⟩:=á h;refine ⟨λ C=>F.1 ((ã h k).mpr C),λ j b => ?_⟩
  let G' : ū :=
    { verts:=j.verts.image g
      edges:=j.edges.image (λ e=>𝕛 e g)
      edge_sub:=λ e s=>by
        rcases Ὧ s with ⟨n,c,rfl⟩;exact ὒ (𝕘 j n c)
      edge_card:=λ e s=>by
        rcases Ὧ s with ⟨n,c,rfl⟩;rw [Ὄ (a.mono (λ x D=>b.1.1 (𝕘 j n c D)))];exact (𝕙 j) n c }
  have l : Ŭ j G':=⟨g,a.mono (λ x D=>b.1.1 D),rfl,rfl⟩;have m : ů G' G:=⟨t▸ὒ b.1.1,A▸ὒ b.1.2⟩
  have i : Ű G' G:=by
    refine ⟨m,?_⟩
    rcases b.2 with I | J
    · left
      intro r;apply I;apply ὣ b.1.1;intro y o;have d : g y∈j.verts.image g:=by change g y∈G'.verts;rw [r,← t];exact Ἠ g o
      have ⟨K,u,B⟩:=Ὧ d;have : K=y:=a (b.1.1 u) o B;exact this▸u
    · right
      intro r;apply J;apply ὣ b.1.2;intro e s
      have E : e.image g∈j.edges.image (λ f=>f.image g):=by
        change e.image g∈G'.edges;rw [r,← A];exact Ἠ _ s
      have ⟨n,c,p⟩:=Ὧ E
      have w : n=e:=by
        ext y
        constructor
        · intro o
          have ⟨z,v,q⟩:=Ὧ (p▸Ἠ g o);have : z=y:=a (𝕘 H e s v) (b.1.1 (𝕘 j n c o)) q;exact this▸v
        · intro o
          have ⟨z,v,q⟩:=Ὧ (𝕚 p▸Ἠ g o);have : z=y:=a (b.1.1 (𝕘 j n c v)) (𝕘 H e s o) q;exact this▸v
      exact w▸c
  exact (ã l k).mpr (F.2 G' i)
lemma å {G H : ū} (h : Ŭ G H) {k : ℕ}
    (Q : Ų G k) : Ų H k:=by
  have ⟨f,c,n,A⟩:=h;intro x M y N L;rw [← n] at M N;rcases Ὧ M with ⟨a,P,rfl⟩;rcases Ὧ N with ⟨b,O,rfl⟩;have C : a≠b:=λ J=>L (Ἓ f J);have ⟨U,g,E,F,j⟩:=Q a P b O C;refine ⟨𝕛 U f,n▸ὒ g,Ἠ f E,?_,?_⟩
  · intro B
    have ⟨u,t,l⟩:=Ὧ B;exact F (c (g t) O l▸t)
  · have d : edgeCut H (𝕛 U f)=(edgeCut G U).image (λ e=>𝕛 e f):=by
      ext e'
      simp only [edgeCut,ἧ,Ἡ];constructor
      · rintro ⟨s,⟨S,m⟩,⟨T,o⟩⟩
        rw [← A] at s;rcases Ὧ s with ⟨e,z,rfl⟩;refine ⟨e,⟨z,?_,?_⟩,rfl⟩
        · rw [Ἦ] at m
          rcases Ὧ m.1 with ⟨u,p,rfl⟩;have ⟨R,r,l⟩:=Ὧ m.2;have : u=R:=c (𝕘 G e z p) (g r) l.symm;exact ⟨u,έ ⟨p,this▸r⟩⟩
        · rw [Ἦ,ἵ] at o
          rcases Ὧ o.1 with ⟨v,i,rfl⟩
          refine ⟨v,έ ⟨i,ὸ ⟨𝕘 G e z i,λ D =>
            o.2.2 (Ἠ f D)⟩⟩⟩
      · rintro ⟨e,⟨z,⟨u,p⟩,⟨v,i⟩⟩,rfl⟩
        rw [Ἦ] at p;rw [Ἦ,ἵ] at i
        refine ⟨A▸Ἠ _ z,⟨f u,έ ⟨Ἠ f p.1,Ἠ f p.2⟩⟩,⟨f v,έ ⟨Ἠ f i.1,ὸ
            ⟨n▸Ἠ f i.2.1,λ K=>by
              have ⟨w,q,I⟩:=Ὧ K;exact i.2.2 (c (g q) i.2.1 I▸q)⟩⟩⟩⟩
    rw [d];exact Ἔ card_image_le j
lemma æ {G H : ū} (h : Ŭ G H) (a : ų G) : ų H:=⟨ä h a.1,å h a.2⟩
lemma ç {V : Type*} [Fintype V] [DecidableEq V]
    {T : Υ V} (N : T.IsTree) (r : V) :
    (∀ u w : V,T.Adj u w → T.dist r u≠T.dist r w) ∧
    (∀ t : V,t≠r → ∃! u : V,T.Adj u t∧T.dist r u < T.dist r t):=by
  have i:=N.connected
  have q : ∀ u w : V,T.Adj u w → T.dist r u≠T.dist r w:=by
    intro u w A W;have ⟨m,b⟩:=i.exists_walk_length_eq_dist r u;have ⟨K,c⟩:=i.exists_walk_length_eq_dist r w;have f:=m.isPath_of_length_eq_dist b;have e:=K.isPath_of_length_eq_dist c;have l:=N.existsUnique_path r w;by_cases z : w∈m.support
    · have j:=f.takeUntil z
      have g:=l.unique e j
      have x : (m.takeUntil w z).length < m.length:=by
        have R : (m.takeUntil w z).length+(m.dropUntil w z).length=m.length:=by rw [← SimpleGraph.Walk.length_append,SimpleGraph.Walk.take_spec]
        have F : 0 < (m.dropUntil w z).length:=by
          cases O : m.dropUntil w z with
          | nil=>exact ἢ rfl (A.ne.symm)
          | cons _ _=>simp
        omega
      rw [← g,c,b] at x;omega
    · have a:=f.concat z A
      have g:=l.unique e a;have D : K.length=m.length+1:=by rw [g,SimpleGraph.Walk.length_concat]
      rw [c,b] at D;omega
  refine ⟨q,λ t Q => ?_⟩
  have ⟨G,y⟩:=i.exists_walk_length_eq_dist r t;have v:=G.isPath_of_length_eq_dist y;have M:=Q;cases E : G.reverse with
  | nil=>exact ἢ rfl M
  | cons J o =>
    rename_i u
    have H:=J.symm
    have B : G=o.reverse.concat H:=by
      have:=Ἓ SimpleGraph.Walk.reverse E;simp [SimpleGraph.Walk.reverse_reverse,SimpleGraph.Walk.reverse_cons] at this;exact this
    have P : T.dist r u < T.dist r t:=by
      have X:=Ν o.reverse
      have D : G.length=o.reverse.length+1:=by
        rw [B,SimpleGraph.Walk.length_concat]
      omega
    refine ⟨u,⟨H,P⟩,λ u' ⟨hu't,hdu'⟩ => ?_⟩
    have ⟨d,s⟩:=i.exists_walk_length_eq_dist r u';have n:=d.isPath_of_length_eq_dist s
    have C : t∉d.support:=by
      intro h;have S : T.dist r t ≤ (d.takeUntil t h).length:=Ν _
      have U : (d.takeUntil t h).length ≤ d.length:=by
        have : (d.takeUntil t h).length+(d.dropUntil t h).length=d.length:=by rw [← SimpleGraph.Walk.length_append,SimpleGraph.Walk.take_spec]
        omega
      omega
    have k:=Ἓ SimpleGraph.Walk.reverse ((N.existsUnique_path r t).unique (n.concat C hu't) v);rw [SimpleGraph.Walk.reverse_concat,E] at k;have L:=Ἓ (λ p : T.Walk t r=>p.snd) k;simpa using L
lemma è {V : Type*} [Fintype V] [DecidableEq V]
    {T : Υ V} (K : T.IsTree) {s t : V} (q : T.Adj s t) :
    (∀ u : V,T.dist s u≠T.dist t u) ∧
    (T.dist s s < T.dist t s) ∧
    ¬ (T.dist s t < T.dist t t) ∧
    (∀ a b : V,T.Adj a b → T.dist s a < T.dist t a → ¬ (T.dist s b < T.dist t b) → a=s∧b=t):=by
  have c:=K.connected
  have d : ∀ x y z : V,T.dist x z ≤ T.dist x y+T.dist y z:=λ x y z=>by
    have ⟨A,W⟩:=c.exists_walk_length_eq_dist x y;have ⟨E,R⟩:=c.exists_walk_length_eq_dist y z;have F:=Ν (A.append E);rw [SimpleGraph.Walk.length_append,W,R] at F;exact F
  have m : ∀ u : V,T.dist s u≠T.dist t u:=by
    intro u;rw [SimpleGraph.dist_comm (u:=s) (v:=u),SimpleGraph.dist_comm (u:=t) (v:=u)];exact (ç K u).1 s t q
  have Q : T.dist s s < T.dist t s:=by
    have ᾁ : T.dist s s=0:=SimpleGraph.dist_self;have P:=m s;omega
  have M : ¬ (T.dist s t < T.dist t t):=by
    have ᾁ : T.dist t t=0:=SimpleGraph.dist_self;omega
  refine ⟨m,Q,M,λ a b p ᾈ ᾉ => ?_⟩
  have ᾂ : T.dist t b < T.dist s b:=by have:=m b;omega
  have U : T.dist s b ≤ T.dist s a+1:=Ἔ (d s a b) (by have : T.dist a b=1:=Μ.mpr p;omega)
  have S : T.dist t a ≤ T.dist t b+1:=Ἔ (d t b a) (by have : T.dist b a=1:=Μ.mpr p.symm;omega)
  have Y : T.dist t a ≤ T.dist s a+1:=Ἔ (d t s a) (by have : T.dist t s=1:=Μ.mpr q.symm;omega)
  have O : T.dist s b ≤ T.dist t b+1:=Ἔ (d s t b) (by have : T.dist s t=1:=Μ.mpr q;omega)
  have ᾅ : T.dist t a=T.dist s a+1:=by omega
  have ᾄ : T.dist s b=T.dist t b+1:=by omega
  have Z : T.dist s a=T.dist t b:=by omega
  have ⟨o,f⟩:=c.exists_walk_length_eq_dist s a;have ⟨n,e⟩:=c.exists_walk_length_eq_dist t b;have j : o.IsPath:=o.isPath_of_length_eq_dist f;have i : n.IsPath:=n.isPath_of_length_eq_dist e
  have h : ∀ x∈o.support,T.dist s x < T.dist t x:=by
    intro x G;by_contra hnot;have ᾆ : T.dist t x < T.dist s x:=by have:=m x;omega
    have P : T.dist t a ≤ T.dist t x+(o.dropUntil x G).length:=Ἔ (d t x a) (Nat.add_le_add_left (Ν _) _);have ᾀ : T.dist s x ≤ (o.takeUntil x G).length:=Ν _
    have ᾃ : (o.takeUntil x G).length+(o.dropUntil x G).length=o.length:=by
      rw [← SimpleGraph.Walk.length_append,SimpleGraph.Walk.take_spec]
    omega
  have k : ∀ y∈n.support,T.dist t y < T.dist s y:=by
    intro y H;by_contra hnot;have ᾇ : T.dist s y < T.dist t y:=by have:=m y;omega
    have P : T.dist s b ≤ T.dist s y+(n.dropUntil y H).length:=Ἔ (d s y b) (Nat.add_le_add_left (Ν _) _);have ᾀ : T.dist t y ≤ (n.takeUntil y H).length:=Ν _
    have ᾃ : (n.takeUntil y H).length+(n.dropUntil y H).length=n.length:=by
      rw [← SimpleGraph.Walk.length_append,SimpleGraph.Walk.take_spec]
    omega
  have w : ∀ x∈o.support,x∉n.support:=λ x r L=>by
    have P:=h x r;have ᾀ:=k x L;omega
  let A:=o.reverse.append (SimpleGraph.Walk.cons q n)
  have l : A.IsPath:=by
    rw [SimpleGraph.Walk.isPath_def]
    have C : A.support=o.reverse.support ++ n.support:=by
      simp [A,SimpleGraph.Walk.support_append]
    rw [C,List.nodup_append];refine ⟨j.reverse.support_nodup,i.support_nodup,λ x r y I X => ?_⟩;subst X;rw [SimpleGraph.Walk.support_reverse,List.mem_reverse] at r;exact w x r I
  let E:=SimpleGraph.Walk.cons p SimpleGraph.Walk.nil
  have g : E.IsPath:=SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [p.ne])
  have B:=Ἓ SimpleGraph.Walk.length ((K.existsUnique_path a b).unique l g);simp [A,E,SimpleGraph.Walk.length_append,SimpleGraph.Walk.length_reverse,SimpleGraph.Walk.length_cons,SimpleGraph.Walk.length_nil,f,e] at B;have J : T.dist s a=0:=by omega
  have N : T.dist t b=0:=by omega
  exact ⟨(Τ.mp J).resolve_right (by simp [c s a]) |>.symm,(Τ.mp N).resolve_right (by simp [c t b]) |>.symm⟩
lemma é {G : ū} (Z : Ż G) :
    ų G ∧ #G.edges = #G.verts := by
  have ⟨u, _, R, i, ᾀ, B, o⟩:=Z
  have w : R ∉ 𝕛 R (λ r => {u, r}) := λ h => by
    have ⟨r, n, p⟩:=Ὧ h; exact i (p ▸ Ἤ u {r})
  have l : ἑ (λ r : ℕ => ({u, r} : Ζ)) (R : Set ℕ) := λ a k b U p => by
    dsimp at p
    have q:=p ▸ Ἣ (Ἧ a)
    simp only [Ἥ, ἰ] at q; exact q.resolve_left (λ h => i (h ▸ k))
  have v : #G.edges = #G.verts := by
    rw [o, B, ὁ w, ὁ i, Ὄ l]
  refine ⟨⟨⟨?_, λ H ⟨⟨hHV, hHE⟩, hne⟩ => ?_⟩, λ x P y Q m => ?_⟩, v⟩
  · rintro ⟨c, Y⟩
    have M : ∀ r ∈ R, c r ≠ c u := λ r n => by
      have ⟨a, k, b, U, s⟩:=Y {u, r} (o ▸ Ἣ (Ἠ _ n))
      simp only [Ἥ, ἰ] at k U
      rcases k with rfl | rfl <;> rcases U with rfl | rfl <;> first | exact (s rfl).elim | exact s | exact s.symm
    have ⟨x, P, y, Q, m⟩:=Y R (o ▸ Ὣ)
    exact m ((by decide : ∀ a b d : Fin 2, a ≠ d → b ≠ d → a = b) _ _ _ (M x P) (M y Q))
  · have E : H.edges ≠ G.edges := λ t => by
      apply hne.resolve_right (not_not.mpr t)
      apply ὣ hHV; intro a k; rw [B] at k
      rcases ά k with rfl | W
      · have ⟨r, n⟩:=ὼ (by omega : 0 < #R)
        exact (𝕘 H) {a, r} (𝕚 t ▸ o ▸ Ἣ (Ἠ _ n)) (Ὣ)
      · exact (𝕘 H) R (𝕚 t ▸ o ▸ Ὣ) W
    have ⟨f, K, J⟩:=Ὕ (ὡ.mpr ⟨hHE, E⟩)
    rw [o] at K; rcases ά K with rfl | T
    · refine ⟨λ x => if x = u then 0 else 1, λ e z => ?_⟩
      have g := hHE z; rw [o] at g
      rcases (ά g).resolve_left (λ h => J (h ▸ z)) |> Ὧ with ⟨r, n, rfl⟩
      exact ⟨u, Ὣ, r, Ὢ, by simp [show r ≠ u from λ h => i (h ▸ n)]⟩
    · rcases Ὧ T with ⟨S, V, rfl⟩
      refine ⟨λ x => if x = u ∨ x = S then 0 else 1, λ e z => ?_⟩
      have g := hHE z; rw [o] at g
      rcases ά g with rfl | A
      · have ⟨X, O, L⟩:=Ὗ (by omega : 1 < #e) S
        exact ⟨S, V, X, O, by simp [show X ≠ u from λ h => i (h ▸ O), L]⟩
      · rcases Ὧ A with ⟨r, n, rfl⟩
        have N : r ≠ S := λ h => J (by rw [← h]; exact z)
        exact ⟨u, Ὣ, r, Ὢ, by simp [show r ≠ u from λ h => i (h ▸ n), N]⟩
  · have j : ∀ r ∈ R, #(edgeCut G {r}) ≤ 2 := λ r n => by
      have F : edgeCut G {r} ⊆ {R, {u, r}} := λ e z => by
        have ⟨g, ⟨a, k⟩, _⟩:=Ὥ z
        rw [Ἦ, ἰ] at k; have C:=k.2 ▸ k.1
        rw [o] at g; rcases ά g with rfl | A
        · exact Ὣ
        · rcases Ὧ A with ⟨ᾂ, ᾁ, rfl⟩
          simp only [Ἥ, ἰ] at C
          rw [𝕜 C (λ h => i (h ▸ n))]; exact Ὢ
      exact Ἔ (Ὀ F) ὧ
    rw [B] at P Q; rcases ά P with rfl | I
    · have D := (ά Q).resolve_left m.symm
      refine ⟨G.verts \ {y}, ὗ, ὸ ⟨B ▸ Ὣ, by simp [m]⟩,
        λ h => (ί h).2 (Ὤ), ?_⟩
      rw [Ì G (singleton_subset_iff.mpr (B ▸ Ἣ D))]; exact j y D
    · exact ⟨{x}, singleton_subset_iff.mpr (B ▸ Ἣ I), Ὤ, by simp [ἡ m], j x I⟩
def ê (v z : ℕ) (f : Ζ) : Ζ := if v ∈ f then insert z (f.erase v) else f
lemma ë (v z : ℕ) (f : Ζ) :
    ê v z f = f.image (λ x => if x = v then z else x) := by
  ext a; simp only [ê, Ἡ]; by_cases c : v ∈ f
  · simp only [c, ↓reduceIte, Ἥ, ἱ]; constructor
    · rintro (rfl | ⟨d, e⟩)
      · exact ⟨v, c, by simp⟩
      · exact ⟨a, e, by simp [d]⟩
    · rintro ⟨x, b, rfl⟩; by_cases i : x = v <;> [left; right] <;> simp [i, b]
  · simp [c, ↓reduceIte]; constructor
    · intro g; exact ⟨a, g, by simp [show a ≠ v from λ h => c (h ▸ g)]⟩
    · rintro ⟨x, b, rfl⟩; simp [show x ≠ v from λ h => c (h ▸ b), b]
lemma ì {ᾁ ᾛ G : ū}
    (K : ų ᾁ) (W : ų ᾛ) (𝒮 : ż ᾁ ᾛ G) : ų G := by
  classical
  have ⟨w, J, Y, P, Z, z, I, M, N, S, V, ᾟ, ᾣ, ᾤ, ῲ⟩:=𝒮
  let i : Ζ := if I then 𝕢 z ((ὀ J P) ∪ (ὀ Y Z)) else (ὀ J P) ∪ (ὀ Y Z)
  have hE' : G.edges = 𝕢 i ((ᾁ.edges.erase J).image (ê P z) ∪ (ᾛ.edges.erase Y).image (ê Z z)) := ῲ
  have Ί := 𝕘 ᾁ J M S; have 𝒥 := 𝕘 ᾛ Y N V
  have ᾖ : ∀ (A : ū) (k : Ζ) (d : ℕ), ű A 2 → k ∈ A.edges → d ∈ k →
      (∀ f ∈ A.edges.erase k, ê d z f ∈ G.edges) →
      ∀ c:ℕ → Fin 2, ŭ G 2 c → ∀ x ∈ k, (if x = d then c z else c x) = c z := by
    intro A k d ᾧ R ᾆ L c Ὲ
    by_contra h; push Not at h; have ⟨x, ᾂ, Ὺ⟩:=h
    apply ᾧ.1; refine ⟨λ u => if u = d then c z else c u, λ f ᾅ => ?_⟩
    by_cases ῌ : f = k
    · subst ῌ; exact ⟨x, ᾂ, d, ᾆ, by simp [Ὺ]⟩
    · have ⟨a, j, b, Q, E⟩:=Ὲ _ (L f (ή ⟨ῌ, ᾅ⟩))
      rw [ë] at j Q
      rcases Ὧ j with ⟨𝒪, Ώ, rfl⟩; rcases Ὧ Q with ⟨𝒩, ῳ, rfl⟩
      exact ⟨𝒪, Ώ, 𝒩, ῳ, by dsimp; rw [← apply_ite c, ← apply_ite c]; exact E⟩
  have ᾞ : ¬ Ů G 2 := by
    rintro ⟨c, Ὲ⟩
    have ᾫ := ᾖ ᾁ J P K.1 M S (λ f ᾅ => hE' ▸ Ἣ (ἲ _ (Ἠ _ ᾅ))) c Ὲ
    have ᾳ := ᾖ ᾛ Y Z W.1 N V (λ f ᾅ => hE' ▸ Ἣ (ἳ _ (Ἠ _ ᾅ))) c Ὲ
    have r : ∀ a ∈ i, c a = c z := λ a j => by
      have ha' : a = z ∨ a ∈ (ὀ J P) ∪ (ὀ Y Z) := by
        dsimp [i] at j; cases I <;> simp at j ⊢ <;> [exact Ἒ j; exact j]
      rcases ha' with rfl | ῼ
      · rfl
      · rcases ὶ ῼ with h | h <;> rcases ὴ h with ⟨ῗ, ῠ⟩
        · simpa [ῗ] using ᾫ a ῠ
        · simpa [ῗ] using ᾳ a ῠ
    have ⟨a, j, b, Q, E⟩:=Ὲ i (ῲ ▸ Ὣ)
    exact E ((r a j).trans (r b Q).symm)
  have ᾝ : ∀ (A B : ū) (k s : Ζ) (d o : ℕ) (F T : ℕ → Fin 2),
      Disjoint A.verts B.verts → k ∈ A.edges → s ∈ B.edges → d ∈ k → o ∈ s →
      z ∉ A.verts.erase d → z ∉ B.verts.erase o → F d = T o →
      ∃ c : ℕ → Fin 2, (∀ x ∈ A.verts.erase d, c x = F x) ∧ (∀ y ∈ B.verts.erase o, c y = T y) ∧ c z = F d ∧
        (∀ g ∈ A.edges, (∃ x ∈ g, ∃ y ∈ g, F x ≠ F y) → ∃ a ∈ ê d z g, ∃ b ∈ ê d z g, c a ≠ c b) ∧
        (∀ g ∈ B.edges, (∃ x ∈ g, ∃ y ∈ g, T x ≠ T y) → ∃ a ∈ ê o z g, ∃ b ∈ ê o z g, c a ≠ c b) := by
    intro A B k s d o F T Ᾰ _ _ _ _ ᾎ ᾪ Ῐ
    let c : ℕ → Fin 2 := λ a => if a = z then F d else if a ∈ A.verts.erase d then F a else T a
    have ᾰ : c z = F d := by simp [c]
    have ᾌ : ∀ x ∈ A.verts.erase d, c x = F x := λ x ᾂ => by
      have 𝒜 : x ≠ z := λ h => ᾎ (h ▸ ᾂ); simp only [c, 𝒜, ↓reduceIte, ᾂ]
    have ᾕ : ∀ y ∈ B.verts.erase o, c y = T y := λ y ᾜ => by
      have ῥ : y ≠ z := λ h => ᾪ (h ▸ ᾜ)
      have ᾙ : y ∉ A.verts.erase d := λ h => ύ Ᾰ (Ἢ h) (Ἢ ᾜ)
      simp only [c, ῥ, ↓reduceIte, ᾙ]
    refine ⟨c, ᾌ, ᾕ, ᾰ, λ g n ⟨x, ᾂ, y, ᾜ, ᾚ⟩ => ?_, λ g n ⟨x, ᾂ, y, ᾜ, ᾚ⟩ => ?_⟩
    · have Ή : ∀ u ∈ g, c (if u = d then z else u) = F u := λ u O => by
        by_cases h : u = d <;> [subst h; skip]
        · simp [ᾰ]
        · simp [h, ↓reduceIte]; exact ᾌ u (ή ⟨h, 𝕘 A g n O⟩)
      rw [ë]; exact ⟨_, Ἠ _ ᾂ, _, Ἠ _ ᾜ, by rw [Ή x ᾂ, Ή y ᾜ]; exact ᾚ⟩
    · have Ή : ∀ u ∈ g, c (if u = o then z else u) = T u := λ u O => by
        by_cases h : u = o <;> [subst h; skip]
        · simp [ᾰ, Ῐ]
        · simp [h, ↓reduceIte]; exact ᾕ u (ή ⟨h, 𝕘 B g n O⟩)
      rw [ë]; exact ⟨_, Ἠ _ ᾂ, _, Ἠ _ ᾜ, by rw [Ή x ᾂ, Ή y ᾜ]; exact ᾚ⟩
  have t : ∀ (A B : ū) (k s : Ζ) (d o : ℕ),
      ų A → ų B → Disjoint A.verts B.verts → k ∈ A.edges → s ∈ B.edges → d ∈ k → o ∈ s →
      z ∉ A.verts.erase d → z ∉ B.verts.erase o →
      G.edges = 𝕢 i ((A.edges.erase k).image (ê d z) ∪ (B.edges.erase s).image (ê o z)) →
      (ὀ k d ∪ ὀ s o) ⊆ i →
      ∀ g ∈ A.edges.erase k, Ů (delEdge G (ê d z g)) 2 := by
    intro A B k s d o ᾧ 𝒦 Ᾰ R ᾊ ᾆ ᾭ ᾎ ᾪ ᾨ H g n
    have ⟨F, ᾌ⟩:=Ä ᾧ.1 (Ἢ n)
    have ⟨ῒ, Ὴ⟩:=Ä 𝒦.1 ᾊ
    let σ:=Ἇ (ῒ o) (F d)
    let T := σ ∘ ῒ
    have ᾕ:=(Â σ).mpr Ὴ
    have ᾦ : F d = T o := by simp [T, σ]
    have ⟨a, j, b, Q, E⟩:=ᾌ k (ή ⟨(ὴ n).1.symm, R⟩)
    obtain ⟨𝒢, ΐ, ᾱ⟩ : ∃ x ∈ ὀ k d, F x ≠ F d := by
      by_cases ᾲ : F a = F d
      · have ῡ : F b ≠ F d := λ h => E (ᾲ.trans h.symm)
        exact ⟨b, ή ⟨λ h => ῡ (h ▸ rfl), Q⟩, ῡ⟩
      · exact ⟨a, ή ⟨λ h => ᾲ (h ▸ rfl), j⟩, ᾲ⟩
    have ᾇ : ∀ y ∈ s, T y = F d := by
      by_contra h; push Not at h; have ⟨y, ᾜ, 𝒬⟩:=h
      apply 𝒦.1.1; refine ⟨T, λ e ῢ => ?_⟩
      by_cases Ᾱ : e = s
      · exact Ᾱ ▸ ⟨y, ᾜ, o, ᾭ, by rwa [← ᾦ]⟩
      · exact ᾕ e (ή ⟨Ᾱ, ῢ⟩)
    obtain ⟨Ῠ, ᾶ⟩ : (s.erase o).Nonempty := by
      have := 𝕙 B s ᾊ; have := ὂ ᾭ; exact ὼ (by omega)
    have ⟨c, ῄ, Ὰ, _, ῧ, ῦ⟩:=ᾝ A B k s d o F T Ᾰ R ᾊ ᾆ ᾭ ᾎ ᾪ ᾦ
    refine ⟨c, λ e ῢ => ?_⟩
    have ῴ := (ὴ ῢ).1; have ῐ := Ἢ ῢ; rw [ᾨ] at ῐ
    rcases ά ῐ with rfl | Ά
    · refine ⟨𝒢, H (ἲ _ ΐ), Ῠ, H (ἳ _ ᾶ), ?_⟩
      rw [ῄ 𝒢 (Ἶ d (𝕘 A k R) ΐ),
          Ὰ Ῠ (Ἶ o (𝕘 B s ᾊ) ᾶ),
          ᾇ Ῠ (Ἢ ᾶ)]; exact ᾱ
    · rcases ὶ Ά with ᾫ | ᾳ
      · rcases Ὧ ᾫ with ⟨ῖ, ᾍ, rfl⟩
        exact ῧ ῖ (Ἢ ᾍ) (ᾌ ῖ (ή ⟨λ h => ῴ (h ▸ rfl), Ἢ ᾍ⟩))
      · rcases Ὧ ᾳ with ⟨ῖ, ᾍ, rfl⟩
        exact ῦ ῖ (Ἢ ᾍ) (ᾕ ῖ ᾍ)
  have m : (ὀ J P ∪ ὀ Y Z) ⊆ i := by
    intro a j; dsimp [i]; cases I <;> [exact j; exact Ἣ j]
  have ᾄ : ∀ f ∈ G.edges, Ů (delEdge G f) 2 := by
    intro f ᾅ; rw [hE'] at ᾅ; rcases ά ᾅ with rfl | ᾐ
    · have ⟨𝒟, ῤ⟩:=Ä K.1 M; have ⟨Ῑ, Ὶ⟩:=Ä W.1 N
      let σ:=Ἇ (Ῑ Z) (𝒟 P)
      have ⟨c, _, _, _, ῷ, Ῥ⟩:=ᾝ ᾁ ᾛ J Y P Z 𝒟 (σ ∘ Ῑ) w M N S V ᾟ ᾣ (by simp [σ])
      refine ⟨c, λ f ᾅ => ?_⟩
      have ᾘ := Ἢ ᾅ; rw [hE'] at ᾘ
      rcases ὶ ((ά ᾘ).resolve_left (ὴ ᾅ).1) with ᾫ | ᾳ
      · rcases Ὧ ᾫ with ⟨g, n, rfl⟩; exact ῷ g (Ἢ n) (ῤ g n)
      · rcases Ὧ ᾳ with ⟨g, n, rfl⟩; exact Ῥ g (Ἢ n) (((Â σ).mpr Ὶ) g n)
    · rcases ὶ ᾐ with ᾯ | ᾷ
      · rcases Ὧ ᾯ with ⟨g, n, rfl⟩
        exact t ᾁ ᾛ J Y P Z K W w M N S V ᾟ ᾣ hE' m g n
      · rcases Ὧ ᾷ with ⟨g, n, rfl⟩
        exact t ᾛ ᾁ Y J Z P W K w.symm N M V S ᾣ ᾟ
          (by rw [hE', ὦ ((ᾁ.edges.erase J).image _)]) (by rw [ὦ]; exact m) g n
  have l : ∀ (A : ū) (k : Ζ) (d : ℕ), ű A 2 →
      (∀ g ∈ A.edges.erase k, ê d z g ∈ G.edges) → ὀ k d ⊆ i →
      ∀ a ∈ A.verts.erase d, ∃ f ∈ G.edges, a ∈ f := by
    intro A k d ᾧ L H a j
    have ⟨g, n, ῆ⟩:=Æ ᾧ (Ἢ j)
    by_cases ᾡ : g = k
    · subst ᾡ; exact ⟨i, ῲ ▸ Ὣ, H (ή ⟨(ὴ j).1, ῆ⟩)⟩
    · exact ⟨ê d z g, L g (ή ⟨ᾡ, n⟩),
        by rw [ë]; exact ὰ ⟨a, ῆ, by simp [(ὴ j).1]⟩⟩
  have ᾮ : ű G 2 := Å ᾞ (λ a j => by
    rw [ᾤ] at j; rcases ά j with rfl | ᾑ
    · have Έ := Ë (by omega) K.1 Ί
      have ⟨g, n, ῇ⟩:=Ὗ (by rw [vertexDeg] at Έ; omega : 1 < #(ᾁ.edges.filter (λ f => P ∈ f))) J
      have ⟨Ύ, ῂ⟩:=Ὥ n
      exact ⟨ê P a g, hE' ▸ Ἣ (ἲ _ (ὰ ⟨g, ή ⟨ῇ, Ύ⟩, rfl⟩)), by simp [ê, ῂ]⟩
    · rcases ὶ ᾑ with ᾬ | ᾴ
      · exact l ᾁ J P K.1 (λ g n => hE' ▸ Ἣ (ἲ _ (Ἠ _ n))) (subset_union_left.trans m) a ᾬ
      · exact l ᾛ Y Z W.1 (λ g n => hE' ▸ Ἣ (ἳ _ (Ἠ _ n))) (subset_union_right.trans m) a ᾴ) ᾄ
  have D : ∀ (A B : ū) (k s : Ζ) (d o : ℕ),
      ų A → ų B → Disjoint A.verts B.verts → k ∈ A.edges → s ∈ B.edges → d ∈ k → o ∈ s →
      z ∉ A.verts.erase d →
      A.verts.erase d ⊆ G.verts →
      G.edges = 𝕢 i ((A.edges.erase k).image (ê d z) ∪ (B.edges.erase s).image (ê o z)) →
      (∀ a ∈ i, a = z ∨ a ∈ ὀ k d ∨ a ∈ ὀ s o) →
      ∀ x ∈ A.verts.erase d, ∀ y ∈ G.verts, x ≠ y → ∃ U ⊆ G.verts, x ∈ U ∧ y ∉ U ∧ #(edgeCut G U) ≤ 2 := by
    intro A B k s d o ᾧ _ Ᾰ R ᾊ ᾆ _ ᾎ ᾢ ᾨ Ὼ
    have ᾒ := 𝕘 A k R ᾆ
    have X : ∀ U : Ζ, U ⊆ A.verts.erase d → #(edgeCut G U) ≤ #(edgeCut A U) := by
      intro U ΰ
      have C : d ∉ U := λ h => (ὴ (ΰ h)).1 rfl
      have ᾋ : z ∉ U := λ h => ᾎ (ΰ h)
      have L : edgeCut G U ⊆ (edgeCut A U).image (λ g => if g = k then i else ê d z g) := by
        intro f ᾅ; have ⟨ᾘ, ⟨a, j⟩, ⟨b, Q⟩⟩:=Ὥ ᾅ
        rw [Ἦ] at j; rw [Ἦ, ἵ] at Q; rw [ᾨ] at ᾘ
        rcases ά ᾘ with rfl | ᾐ
        · refine ὰ ⟨k, Ὦ ⟨R, ⟨a, έ ⟨?_, j.2⟩⟩, ⟨d, έ ⟨ᾆ, ὸ ⟨ᾒ, C⟩⟩⟩⟩, by simp⟩
          rcases Ὼ a j.1 with rfl | ᾫ | ᾳ
          · exact (ᾋ j.2).elim
          · exact Ἢ ᾫ
          · exact (ύ Ᾰ (Ἢ (ΰ j.2)) (𝕘 B s ᾊ (Ἢ ᾳ))).elim
        · rcases ὶ ᾐ with ᾯ | ᾷ
          · rcases Ὧ ᾯ with ⟨g, n, rfl⟩
            have ᾡ := (ὴ n).1; have ᾼ := Ἢ n
            refine ὰ ⟨g, Ὦ ⟨ᾼ, ?_, ?_⟩, by simp [ᾡ]⟩
            · rw [ë] at j; have ⟨x, Ὸ, ᾀ⟩:=Ὧ j.1
              have ᾩ : x ≠ d := λ h => ᾋ (by rw [h, if_pos rfl] at ᾀ; exact ᾀ ▸ j.2)
              simp [ᾩ, ↓reduceIte] at ᾀ; exact ⟨x, έ ⟨Ὸ, ᾀ ▸ j.2⟩⟩
            · rw [ë] at Q; have ⟨y, ᾔ, v⟩:=Ὧ Q.1
              by_cases ᾈ : y = d
              · exact ⟨y, έ ⟨ᾔ, ὸ ⟨ᾈ ▸ ᾒ, ᾈ ▸ C⟩⟩⟩
              · simp [ᾈ, ↓reduceIte] at v; exact ⟨y, έ ⟨ᾔ, ὸ ⟨𝕘 A g ᾼ ᾔ, v ▸ Q.2.2⟩⟩⟩
          · rcases Ὧ ᾷ with ⟨g, n, rfl⟩
            rw [ë] at j; have ⟨y, ᾔ, v⟩:=Ὧ j.1
            by_cases ᾈ : y = o
            · subst ᾈ; simp [↓reduceIte] at v; exact (ᾋ (v ▸ j.2)).elim
            · simp [ᾈ, ↓reduceIte] at v
              exact (ύ Ᾰ (Ἢ (ΰ j.2)) (𝕘 B g (Ἢ n) (v ▸ ᾔ))).elim
      exact Ἔ (Ὀ L) card_image_le
    intro x ᾂ y ᾜ ᾚ
    have ῑ := Ἢ ᾂ; have ᾩ := (ὴ ᾂ).1
    by_cases ᾙ : y ∈ A.verts.erase d
    · have ⟨U, ᾉ, ᾠ, ᾥ, q⟩:=ᾧ.2 x ῑ y (Ἢ ᾙ) ᾚ
      by_cases C : d ∈ U
      · let U' := A.verts \ U
        have ᾃ : U' ⊆ A.verts.erase d := λ u O => ή ⟨λ h => (ί O).2 (h ▸ C), (ί O).1⟩
        refine ⟨G.verts \ U', ὗ, ὸ ⟨ᾢ ᾂ, λ h => (ί h).2 ᾠ⟩,
          λ h => (ί h).2 (ὸ ⟨Ἢ ᾙ, ᾥ⟩), ?_⟩
        rw [Ì G (ᾃ.trans ᾢ)]; exact Ἔ (X U' ᾃ) (by rw [Ì A ᾉ]; exact q)
      · have p : U ⊆ A.verts.erase d := λ u O => ή ⟨λ h => C (h ▸ O), ᾉ O⟩
        exact ⟨U, p.trans ᾢ, ᾠ, ᾥ, Ἔ (X U p) q⟩
    · have ⟨U, ᾉ, ᾠ, C, q⟩:=ᾧ.2 x ῑ d ᾒ ᾩ
      have p : U ⊆ A.verts.erase d := λ u O => ή ⟨λ h => C (h ▸ O), ᾉ O⟩
      exact ⟨U, p.trans ᾢ, ᾠ, λ ᾥ => ᾙ (p ᾥ), Ἔ (X U p) q⟩
  have ᾗ : ∀ a ∈ i, a = z ∨ a ∈ ὀ J P ∨ a ∈ ὀ Y Z := λ a j => by
    dsimp [i] at j; cases I <;> simp at j ⊢
    · exact Ἒ j
    · exact j
  have ᾓ := D ᾁ ᾛ J Y P Z K W w M N S V ᾟ
    (λ u O => ᾤ ▸ Ἣ (ἲ _ O)) hE' ᾗ
  have ᾏ := D ᾛ ᾁ Y J Z P W K w.symm N M V S ᾣ
    (λ u O => ᾤ ▸ Ἣ (ἳ _ O))
    (by rw [hE', ὦ ((ᾁ.edges.erase J).image _)]) (λ a j => by rcases ᾗ a j with h | h | h <;> tauto)
  refine ⟨ᾮ, λ a j b Q E => ?_⟩
  rw [ᾤ] at j Q
  rcases ά j with rfl | ᾑ
  · rcases ά Q with rfl | ῃ
    · exact (E rfl).elim
    · have Ό : ∃ U ⊆ G.verts, b ∈ U ∧ a ∉ U ∧ #(edgeCut G U) ≤ 2 := by
        rcases ὶ ῃ with ῶ | 𝒞
        · exact ᾓ b ῶ a (ᾤ ▸ Ὣ) E.symm
        · exact ᾏ b 𝒞 a (ᾤ ▸ Ὣ) E.symm
      have ⟨U, ᾉ, Ῡ, ᾋ, q⟩:=Ό
      exact ⟨G.verts \ U, ὗ, ὸ ⟨ᾤ ▸ Ὣ, ᾋ⟩, λ h => (ί h).2 Ῡ, by rw [Ì G ᾉ]; exact q⟩
  · rcases ὶ ᾑ with ᾬ | ᾴ
    · exact ᾓ a ᾬ b (ᾤ ▸ Q) E
    · exact ᾏ a ᾴ b (ᾤ ▸ Q) E
lemma í {e i G : ū}
    (ᾗ : #e.edges = #e.verts) (ᾘ : #i.edges = #i.verts)
    (ᾖ : ż e i G) : #G.edges = #G.verts := by
  classical
  have ⟨c, s, r, n, q, z, w, o, p, W, R, C, N, ᾓ, ᾕ⟩:=ᾖ
  let j := if w then 𝕢 z ((ὀ s n) ∪ (ὀ r q)) else (ὀ s n) ∪ (ὀ r q)
  have F := 𝕘 e s o W; have I := 𝕘 i r p R
  have X : (s.erase n).Nonempty := ὼ (by have := 𝕙 e s o; have := ὂ W; omega)
  have T : (r.erase q).Nonempty := ὼ (by have := 𝕙 i r p; have := ὂ R; omega)
  have u : ὀ s n ∪ ὀ r q ⊆ j := λ a m => by dsimp [j]; cases w <;> [exact m; exact Ἣ m]
  have k : ∀ (A : ū) (v : ℕ), z ∉ A.verts.erase v →
      ἑ (ê v z) (A.edges : Set (Ζ)) := by
    intro A v ᾑ f Z g ᾔ d
    have J : ∀ h ∈ A.edges, (if z ∈ ê v z h then 𝕢 v ((ê v z h).erase z) else h) = h := by
      intro h ᾐ; dsimp [ê]
      by_cases D : v ∈ h
      · simp only [D, ↓reduceIte, Ἤ, ὕ (λ ᾉ => ᾑ (Ἶ v (𝕘 A h ᾐ) ᾉ)), insert_erase D]
      · simp [D, ↓reduceIte]
        by_cases K : z ∈ h
        · exact (ᾑ (ή ⟨λ ᾊ => D (ᾊ ▸ K), 𝕘 A h ᾐ K⟩)).elim
        · simp [K]
    have m := J f Z; have ᾒ := J g ᾔ
    rw [d] at m
    by_cases L : z ∈ ê v z g
    · simp [L, ↓reduceIte] at m ᾒ; exact m.symm.trans ᾒ
    · have t : v ∉ f := λ h => L (d ▸ by simp [ê, h])
      have ᾄ : v ∉ g := λ h => L (by simp [ê, h])
      simpa [ê, t, ᾄ] using d
  have b : ∀ (A : ū) (v : ℕ) (f : Ζ), f ∈ A.edges →
      ê v z f ⊆ 𝕢 z (A.verts.erase v) := by
    intro A v f Z a m; dsimp [ê] at m
    by_cases t : v ∈ f
    · simp only [t, ↓reduceIte, Ἥ, ἱ] at m
      rcases m with rfl | ⟨ᾎ, ᾋ⟩
      · exact Ὣ
      · exact Ἣ (ή ⟨ᾎ, 𝕘 A f Z ᾋ⟩)
    · simp [t, ↓reduceIte] at m
      exact Ἣ (ή ⟨λ h => t (h ▸ m), 𝕘 A f Z m⟩)
  have E : Disjoint ((e.edges.erase s).image (ê n z)) ((i.edges.erase r).image (ê q z)) := by
    rw [Ἳ]; intro f ᾃ ᾏ
    rcases Ὧ ᾃ with ⟨P, O, rfl⟩; have ⟨ᾀ, M, d⟩:=Ὧ ᾏ
    have Q := Ἢ O; have ᾂ := Ἢ M
    have ⟨x, l, H⟩:=Ὗ (by have := 𝕙 e P Q; omega : 1 < #P) n
    have ᾇ : x ∈ ê n z P := by dsimp [ê]; split_ifs <;> [exact Ἣ (ή ⟨H, l⟩); exact l]
    rcases ά (b i q ᾀ ᾂ (d ▸ ᾇ)) with rfl | S
    · exact C (ή ⟨H, 𝕘 e P Q l⟩)
    · exact ύ c (𝕘 e P Q l) (Ἢ S)
  have B : j ∉ (e.edges.erase s).image (ê n z) ∪ (i.edges.erase r).image (ê q z) := by
    intro Y; rcases ὶ Y with ᾍ | ᾅ
    · have ⟨P, O, d⟩:=Ὧ ᾍ; have ⟨y, ᾈ⟩:=T
      rcases ά (b e n P (Ἢ O) (𝕚 d ▸ u (ἳ _ ᾈ))) with rfl | ᾆ
      · exact N (Ἶ q (𝕘 i r p) ᾈ)
      · exact ύ c (Ἢ ᾆ) (𝕘 i r p (Ἢ ᾈ))
    · have ⟨ᾀ, M, d⟩:=Ὧ ᾅ; have ⟨x, ᾁ⟩:=X
      rcases ά (b i q ᾀ (Ἢ M) (𝕚 d ▸ u (ἲ _ ᾁ))) with rfl | ᾌ
      · exact C (Ἶ n (𝕘 e s o) ᾁ)
      · exact ύ c (𝕘 e s o (Ἢ ᾁ)) (Ἢ ᾌ)
  have V : #G.verts = #e.verts + #i.verts - 1 := by
    rw [ᾓ, ὁ (by simp [C, N]),
      ὄ (c.mono (ὖ _ _) (ὖ _ _)),
      ὃ F, ὃ I]
    have := ώ ⟨n, F⟩; have := ώ ⟨q, I⟩; omega
  have U : #G.edges = #e.edges + #i.edges - 1 := by
    have hE' : G.edges = 𝕢 j ((e.edges.erase s).image (ê n z) ∪ (i.edges.erase r).image (ê q z)) := ᾕ
    rw [hE', ὁ B, ὄ E,
      Ὄ ((k e n C).mono (ὖ _ _)),
      Ὄ ((k i q N).mono (ὖ _ _)),
      ὃ o, ὃ p]
    have := ώ ⟨s, o⟩; have := ώ ⟨r, p⟩; omega
  omega
lemma î {G : ū} (a : Α G) : ų G ∧ #G.edges = #G.verts := by
  induction a with
  | wheel G b => exact é b
  | iso _ hIso ih => exact ⟨æ hIso ih.1, by have := â hIso; omega⟩
  | hajos _ _ hJ ih₁ ih₂ => exact ⟨ì ih₁.1 ih₂.1 hJ, í ih₁.2 ih₂.2 hJ⟩
lemma ï (G : ū) (a : Α G) : ų G := (î a).1
def ð (G : ū) (v k : ℕ) (j : k∉G.verts) : ū where
  verts:=G.verts.image (λ x=>if x=v then k else x)
  edges:=G.edges.image (λ e=>e.image (λ x=>if x=v then k else x))
  edge_sub:=λ e l=>by
    rcases Ὧ l with ⟨h,d,rfl⟩;exact ὒ (𝕘 G h d)
  edge_card:=λ e l=>by
    rcases Ὧ l with ⟨h,d,rfl⟩
    have i : ἑ (λ x=>if x=v then k else x) (h : Set ℕ):=by
      intro a m b n c;by_cases f : a=v <;> by_cases g : b=v
      · exact f.trans g.symm
      · simp [f,g,↓reduceIte] at c;exact ἢ (c▸𝕘 G h d n) j
      · simp [f,g,↓reduceIte] at c;exact ἢ (c.symm▸𝕘 G h d m) j
      · simp [f,g,↓reduceIte] at c;exact c
    rw [Ὄ i];exact (𝕙 G) h d
lemma ñ (G : ū) (v g : ℕ) (f : g∉G.verts) :
    Ŭ G (ð G v g f):=by
  refine ⟨λ x=>if x=v then g else x,?_,rfl,rfl⟩
  intro a h b i c;by_cases d : a=v <;> by_cases e : b=v
  · exact d.trans e.symm
  · simp [d,e,↓reduceIte] at c;exact ἢ (c▸i) f
  · simp [d,e,↓reduceIte] at c;exact ἢ (𝕚 c▸h) f
  · simp [d,e,↓reduceIte] at c;exact c
def ò (r : ℕ) (f : 1 ≤ r) : ū where
  verts:=Finset.range (2*r+1)
  edges:=(univ : Η (Fin (2*r+1))).image (λ i =>
    ({i.1,(i.1+1) % (2*r+1)} : Ζ))
  edge_sub:=λ e b=>by
    rcases Ὧ b with ⟨i,-,rfl⟩;intro x d;simp only [Ἥ,ἰ] at d;rcases d with rfl | rfl
    · exact mem_range.mpr i.2
    · exact mem_range.mpr (ζ _ (by omega))
  edge_card:=λ e b=>by
    rcases Ὧ b with ⟨i,-,rfl⟩
    have a : i.1≠(i.1+1) % (2*r+1):=by
      have c:=i.2;by_cases h : i.1+1 < 2*r+1
      · rw [Φ h];omega
      · rw [show i.1+1=2*r+1 by omega,Χ];omega
    rw [Ὁ a]
lemma ó {G : ū} (m : ŵ G) :
    ∃ (r : ℕ) (l : 1 ≤ r),Ŭ (ò r l) G:=by
  have ⟨r,f,l,d,o,q⟩:=m;refine ⟨r,l,λ x=>if k : x < 2*r+1 then f ⟨x,k⟩ else 0,?_,?_,?_⟩
  · intro a n b p h
    have g:=mem_range.mp n;have j:=mem_range.mp p;simp [g,j,↓reduceDIte] at h;exact Ἓ Fin.val (d h)
  · rw [o];ext y
    simp only [ò,Ἡ,mem_range,ἷ,true_and];constructor
    · rintro ⟨x,k,rfl⟩;exact ⟨⟨x,k⟩,by simp [k]⟩
    · rintro ⟨i,rfl⟩;exact ⟨i.1,i.2,by simp [i.2]⟩
  · rw [q];ext e
    simp only [ò,Ἡ,ἷ,true_and];constructor
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩
      refine ⟨i,?_⟩
      have c : (i.1+1) % (2*r+1) < 2*r+1:=ζ _ (by omega)
      ext y;simp only [Ἡ,Ἥ,ἰ]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨i.1,Ἑ rfl,by simp [i.2,↓reduceDIte]⟩
        · exact ⟨(i.1+1) % (2*r+1),Ἒ rfl,by simp [c,↓reduceDIte]⟩
      · rintro ⟨x,rfl | rfl,rfl⟩
        · left;simp only [i.2,↓reduceDIte]
        · right;simp [c,↓reduceDIte]
    · rintro ⟨i,rfl⟩
      have c : (i.1+1) % (2*r+1) < 2*r+1:=ζ _ (by omega)
      refine ⟨{i.1,(i.1+1) % (2*r+1)},⟨i,rfl⟩,?_⟩
      ext y;simp only [Ἡ,Ἥ,ἰ]
      constructor
      · rintro ⟨x,rfl | rfl,rfl⟩
        · left;simp [i.2,↓reduceDIte]
        · right;simp [c,↓reduceDIte]
      · rintro (rfl | rfl)
        · exact ⟨i.1,Ἑ rfl,by simp [i.2,↓reduceDIte]⟩
        · exact ⟨(i.1+1) % (2*r+1),Ἒ rfl,by simp [c,↓reduceDIte]⟩
lemma ô {G : ū} (L : ŵ G) : Α G:=by
  have p : ∀ (r : ℕ) (w : 1 ≤ r),Α (ò r w):=by
    intro r;induction r with
    | zero=>intro h;omega
    | succ r K =>
      intro w;by_cases F : r=0
      · subst F
        change Α (ò 1 (le_refl 1));apply InH2.wheel;refine ⟨0,by decide,{1,2},by decide,by decide,by decide,by decide⟩
      · have t : 1 ≤ r:=by omega
        have E:=K t;let m:=2*r+1
        let j : ū :=
          { verts:={m,m+1,m+2}
            edges:={{m,m+1},{m+1,m+2},{m+2,m}}
            edge_sub:=λ e u=>by
              simp only [Ἥ,ἰ] at u;rcases u with rfl | rfl | rfl <;> (intro x I;simp at I ⊢;omega)
            edge_card:=λ e u=>by
              simp only [Ἥ,ἰ] at u;rcases u with rfl | rfl | rfl <;> rw [Ὁ (by omega)] }
        have B : Α j:=by
          apply InH2.wheel
          refine ⟨m,Ὣ,{m+1,m+2},by simp only [Ἥ,ἰ,not_or];omega,
            by rw [Ὁ (by omega)],rfl,?_⟩
          ext e;simp only [j,Ἥ,ἰ,Ἡ]
          constructor
          · rintro (rfl | rfl | rfl)
            · right;exact ⟨m+1,Ἑ rfl,rfl⟩
            · left;rfl
            · right;exact ⟨m+2,Ἒ rfl,Finset.pair_comm _ _⟩
          · rintro (rfl | ⟨x,rfl | rfl,rfl⟩)
            · exact Ἒ (Ἑ rfl)
            · exact Ἑ rfl
            · exact Ἒ (Ἒ (Finset.pair_comm _ _))
        apply ž E B
        refine ⟨?_,{m - 1,0},{m+2,m},0,m+2,0,false,?_,?_,Ὢ,Ὣ,Ἲ _ _,by simp [j],?_,?_⟩
        · rw [Ἳ];intro x y A
          simp only [ò,mem_range] at y;simp only [j,Ἥ,ἰ] at A;omega
        · simp only [ò,Ἡ,ἷ,true_and]
          refine ⟨⟨m - 1,by omega⟩,?_⟩
          have : (m - 1+1) % (2*r+1)=0:=by rw [show m - 1+1=2*r+1 by omega,Χ]
          exact Ἓ (λ k=>({m - 1,k} : Ζ)) this
        · simp [j]
        ·
          ext x
          simp only [ò,j,mem_range,Ἥ,ἴ,ἱ,ἰ];omega
        ·
          ext e
          simp only [ò,j,Ἡ,ἷ,true_and,Ἥ,ἴ,ἱ,ἰ,ἀ,↓reduceIte]
          have o : ({m - 1,0} : Ζ).erase 0={m - 1}:=by
            ext a;simp only [ἱ,Ἥ,ἰ];omega
          have q : ({m+2,m} : Ζ).erase (m+2)={m}:=by
            ext a;simp only [ἱ,Ἥ,ἰ];omega
          rw [o,q];constructor
          · rintro ⟨i,rfl⟩
            have n:=i.2;by_cases M : i.1 < m - 1
            · right;left
              refine ⟨{i.1,(i.1+1) % m},⟨?_,⟨⟨i.1,by omega⟩,rfl⟩⟩,?_⟩
              · intro l
                have d : 0∈({i.1,(i.1+1) % m} : Ζ):=l▸Ὢ;simp only [Ἥ,ἰ,Φ (by omega : i.1+1 < m)] at d
                have J : m - 1∈({i.1,i.1+1} : Ζ):=by
                  rw [Φ (by omega : i.1+1 < m)] at l
                  exact l▸Ὣ
                simp only [Ἥ,ἰ] at J;omega
              · have v : (0 : ℕ)∉({i.1,(i.1+1) % m} : Ζ)∨i.1=0:=by
                  by_cases d : i.1=0
                  · exact Ἒ d
                  · left;simp [Φ (by omega : i.1+1 < m)];omega
                rw [Φ (by omega : i.1+1 < m),Φ (by omega : i.1+1 < 2*(r+1)+1)]
                split_ifs with d
                · exact insert_erase d
                · rfl
            · by_cases C : i.1=m - 1
              · left;rw [C,Φ (by omega : m - 1+1 < 2*(r+1)+1),show m - 1+1=m by omega]
                ext a;simp
              · by_cases D : i.1=m
                · right;right
                  refine ⟨{m,m+1},⟨by intro h;have : m+2∈({m,m+1} : Ζ):=h▸Ὣ;simp at this,Ἑ rfl⟩,?_⟩
                  have b : m+2∉({m,m+1} : Ζ):=by simp
                  rw [if_neg b,D,Φ (by omega : m+1 < 2*(r+1)+1)]
                · have z : i.1=m+1:=by omega
                  right;right
                  refine ⟨{m+1,m+2},⟨by intro h;have : m∈({m+1,m+2} : Ζ):=h▸Ὢ;simp at this,Ἒ (Ἑ rfl)⟩,?_⟩
                  have f : m+2∈({m+1,m+2} : Ζ):=Ὢ;rw [if_pos f,z,show m+1+1=2*(r+1)+1 by omega,Χ]
                  ext a;simp only [Ἥ,ἱ,ἰ];omega
          · rintro (rfl | ⟨g,⟨c,⟨i,rfl⟩⟩,rfl⟩ | ⟨g,⟨c,rfl | rfl | rfl⟩,rfl⟩)
            · refine ⟨⟨m - 1,by omega⟩,?_⟩
              rw [Φ (by omega : m - 1+1 < 2*(r+1)+1),show m - 1+1=m by omega]
              ext a;simp
            · have n:=i.2
              have H : i.1≠m - 1:=by
                intro h;apply c;have : (m - 1+1) % (2*r+1)=0:=by rw [show m - 1+1=2*r+1 by omega,Χ]
                rw [h,this]
              refine ⟨⟨i.1,by omega⟩,?_⟩
              rw [Φ (by omega : i.1+1 < m),Φ (by omega : i.1+1 < 2*(r+1)+1)]
              split_ifs with d
              · exact (insert_erase d).symm
              · rfl
            · refine ⟨⟨m,by omega⟩,?_⟩
              have b : m+2∉({m,m+1} : Ζ):=by simp
              rw [if_neg b,Φ (by omega : m+1 < 2*(r+1)+1)]
            · refine ⟨⟨m+1,by omega⟩,?_⟩
              have f : m+2∈({m+1,m+2} : Ζ):=Ὢ;rw [if_pos f,show m+1+1=2*(r+1)+1 by omega,Χ]
              ext a;simp only [Ἥ,ἱ,ἰ];omega
            · exact (c rfl).elim
  have ⟨r,w,s⟩:=ó L;exact Ž (p r w) s
lemma õ {n m : ℕ} {T : Υ (Fin (n + 1))} (D : T.IsTree)
    {S : Η (Fin (n + 1))} (e : Fin (m + 1) ≃ S)
    {r : Fin (n + 1)} (o : r ∈ S)
    (c : ∀ u ∈ S, u ≠ r → ∃ w ∈ S, T.Adj u w ∧ T.dist r w < T.dist r u) :
    (SimpleGraph.comap (λ i => (e i).1) T).IsTree := by
  let T' := SimpleGraph.comap (λ i => (e i).1) T
  have j:=Subtype.val_injective.comp e.injective
  refine ⟨⟨λ a b => ?_⟩, λ u p I => ?_⟩
  · suffices ∀ d (u : Fin (m + 1)), T.dist r (e u).1 ≤ d → T'.Reachable (e.symm ⟨r, o⟩) u by
      exact (this _ a ἠ).symm.trans (this _ b ἠ)
    intro d; induction d with
    | zero =>
      intro u F
      have H : T.dist r (e u).1 = 0 := by omega
      have q:=(Τ.mp H).resolve_right (not_not.mpr (D.connected r (e u).1))
      have : u = e.symm ⟨r, o⟩ := by apply e.injective; apply Subtype.ext; simp [q]
      rw [this]
    | succ d J =>
      intro u F
      by_cases k : (e u).1 = r
      · have : u = e.symm ⟨r, o⟩ := by apply e.injective; apply Subtype.ext; simp [k]
        rw [this]
      · have ⟨w, E, x, C⟩:=c (e u).1 (e u).2 k
        have z := J (e.symm ⟨w, E⟩) (by simpa using Nat.lt_succ_iff.mp (lt_of_lt_of_le C F))
        exact z.trans (SimpleGraph.Adj.reachable (show T.Adj (e (e.symm ⟨w, E⟩)).1 (e u).1 by simpa using x.symm))
  · let f : T' ↪g T := ⟨⟨λ i => (e i).1, j⟩, Iff.rfl⟩
    exact D.isAcyclic (p.map f.toHom) (I.map f.injective)
abbrev ö (n : ℕ) (G : ū) : Prop :=
  ∃ (T : Υ (Fin (n + 1))) (_ : DecidableRel T.Adj) (v : ℕ)
    (pEdge : Sym2 (Fin (n + 1)) → ℕ) (P : Fin (n + 1) → Ζ)
    (M : Η (Fin (n + 1))) (σ : Fin (n + 1) → Bool),
    T.IsTree ∧
    (∀ h l : Fin (n + 1), T.Adj h l → σ h ≠ σ l) ∧
    (∀ t ∈ M, σ t = false) ∧
    (∀ t : Fin (n + 1), (P t).Nonempty → σ t = true) ∧
    (∀ A y : Sym2 (Fin (n + 1)), A ∈ T.edgeSet → y ∈ T.edgeSet → pEdge A = pEdge y → A = y) ∧
    (∀ e : Sym2 (Fin (n + 1)), e ∈ T.edgeSet → pEdge e ≠ v) ∧
    (∀ t : Fin (n + 1), v ∉ P t) ∧
    (∀ h l : Fin (n + 1), h ≠ l → Disjoint (P h) (P l)) ∧
    (∀ e : Sym2 (Fin (n + 1)), e ∈ T.edgeSet → ∀ t : Fin (n + 1), pEdge e ∉ P t) ∧
    let B : Fin (n + 1) → Ζ := λ t =>
      P t ∪ ((𝕟 (λ s : Fin (n + 1) => T.Adj t s)).image (λ s => pEdge s(t, s)))
    (∀ t : Fin (n + 1), 2 ≤ #(B t)) ∧
    G.verts = 𝕢 v (𝕠 B) ∧
    G.edges =
      (𝕡 (λ t : Fin (n + 1) => if t ∈ M then 𝕢 v (B t) else B t)) ∪
      ((𝕠 P).image (λ p => {v, p}))
lemma ø : ∀ m n, n ≤ m → ∀ H : ū, ö n H → Α H := by
  intro m; induction m with
  | zero =>
    intro n 𝓭 H ῥ
    have 𝓖 : n = 0 := by omega
    subst 𝓖; classical
    have ⟨T, _, v, d, P, M, σ, _, _, ᾡ, ᾣ, _, _, G, _, _, ᾌ, 𝓡, 𝓂⟩:=ῥ
    let B : Fin 1 → Ζ := λ t => P t ∪ ((univ.filter (λ s : Fin 1 => T.Adj t s)).image (λ s => d s(t, s)))
    have Ὺ : B 0 = P 0 := by
      ext x; simp only [B, ἴ, Ἡ, ἧ, ἷ, true_and]; constructor
      · rintro (h | ⟨s, E, _⟩); exact h; fin_cases s; exact (E.ne rfl).elim
      · exact Ἑ
    have ᾶ : 2 ≤ #(P 0) := Ὺ ▸ ᾌ 0
    have 𝓅 : (0 : Fin 1) ∉ M := λ h => by
      have ᾝ := ᾡ 0 h; have Ά := ᾣ 0 (ὼ (by omega)); rw [ᾝ] at Ά; exact ς Ά
    have hV' : H.verts = insert v (univ.biUnion B) := by convert 𝓡
    have hE' : H.edges = (univ.image (λ t : Fin 1 => if t ∈ M then insert v (B t) else B t)) ∪ ((univ.biUnion P).image (λ p => {v, p})) := by convert 𝓂
    refine InH2.wheel H ⟨v, hV' ▸ Ὣ, P 0, G 0, ᾶ, ?_, ?_⟩
    · rw [hV']; congr 1; ext x; simp [Ὺ]
    · rw [hE']; ext f; simp only [ἴ, Ἡ, ἷ, true_and, ἶ, Ἥ]; constructor
      · rintro (⟨t, rfl⟩ | ⟨a, ⟨t, ῧ⟩, rfl⟩)
        · have ῃ : t = 0 := ἣ (by omega); subst ῃ; left; simp [𝓅, Ὺ]
        · have ῃ : t = 0 := ἣ (by omega); subst ῃ; right; exact ⟨a, ῧ, rfl⟩
      · rintro (rfl | ⟨a, ῧ, rfl⟩)
        · left; exact ⟨0, by simp [𝓅, Ὺ]⟩
        · right; exact ⟨a, ⟨0, ῧ⟩, rfl⟩
  | succ m 𝓦 =>
    intro n 𝓭 H ῥ
    by_cases 𝓕 : n ≤ m
    · exact 𝓦 n 𝓕 H ῥ
    · have 𝓶 : 1 ≤ n := by omega
      classical
      have ⟨T, 𝓉, v, d, P, M, σ, ᾋ, ᾅ, ᾡ, ᾣ, W, C, G, Q, r, ᾌ, 𝓡, 𝓂⟩:=ῥ
      let B : Fin (n + 1) → Ζ := λ t => P t ∪ ((univ.filter (λ s : Fin (n + 1) => T.Adj t s)).image (λ s => d s(t, s)))
      let c : Fin (n + 1) → Ζ := λ t => if t ∈ M then insert v (B t) else B t
      have hV' : H.verts = insert v (univ.biUnion B) := by convert 𝓡
      have hE' : H.edges = (univ.image c) ∪ ((univ.biUnion P).image (λ p => {v, p})) := by convert 𝓂
      have hB_card' : ∀ t, 2 ≤ #(B t) := λ t => by convert ᾌ t
      obtain ⟨l, ᾱ⟩ : ∃ l : Fin (n + 1), σ l = false := by
        cases 𝓬 : σ 0 with
        | false => exact ⟨0, 𝓬⟩
        | true =>
          have ⟨p, _⟩:=ᾋ.connected.exists_walk_length_eq_dist 0 ⟨1, by omega⟩
          cases p with
          | @cons _ s _ hadj _ =>
            have ᾟ := ᾅ 0 s hadj; rw [𝓬] at ᾟ
            cases E : σ s <;> [exact ⟨s, E⟩; exact ἢ E.symm ᾟ]
      have ᾯ : P l = ∅ := eq_empty_iff_forall_notMem.mpr λ p ῲ => by have := ᾣ l ⟨p, ῲ⟩; rw [ᾱ] at this; exact ς this
      let ᾀ := univ.filter (λ s : Fin (n + 1) => T.Adj l s)
      have Ὴ : B l = ᾀ.image (λ s => d s(l, s)) := by simp [B, ᾀ, ᾯ]
      have 𝒵 : 2 ≤ #ᾀ := Ἔ (Ὴ ▸ hB_card' l) card_image_le
      have ⟨ᾗ, ᾨ⟩:=ὼ (by omega : 0 < #ᾀ)
      have K : T.Adj ᾗ l := (Ὥ ᾨ).2.symm
      let Ὼ : Η (Fin (n + 1)) := {ᾗ}; let ᾛ := ᾀ.erase ᾗ
      have ᾊ : ᾛ.Nonempty := ὼ (by have := ὂ ᾨ; change #ᾛ + 1 = #ᾀ at this; omega)
      let ᾉ (s : Fin (n + 1)) := univ.filter (λ u : Fin (n + 1) => T.dist s u < T.dist l u)
      let ᾮ := ᾉ ᾗ; let ᾑ := ᾛ.biUnion ᾉ
      have ᾲ : ∀ ῡ ∈ ᾀ, ∀ ᾳ ∈ ᾀ, ῡ ≠ ᾳ → Disjoint (ᾉ ῡ) (ᾉ ᾳ) := λ ῡ ᾩ ᾳ Ῠ ᾟ => by
        rw [Ἳ]; intro u ᾕ ᾔ
        have ᾝ := (Ὥ ᾕ).2; have Ά := (Ὥ ᾔ).2
        have F : u ≠ l := λ h => by subst h; simp at ᾝ
        have ⟨w, _, 𝓃⟩:=(ç ᾋ u).2 l F.symm
        have 𝓱 := 𝓃 ῡ ⟨(Ὥ ᾩ).2.symm, by rwa [SimpleGraph.dist_comm (u:=u) (v:=ῡ), SimpleGraph.dist_comm (u:=u) (v:=l)]⟩
        have 𝓷 := 𝓃 ᾳ ⟨(Ὥ Ῠ).2.symm, by rwa [SimpleGraph.dist_comm (u:=u) (v:=ᾳ), SimpleGraph.dist_comm (u:=u) (v:=l)]⟩
        exact ᾟ (𝓱.trans 𝓷.symm)
      have ᾂ : Disjoint ᾮ ᾑ := by
        rw [Ἳ]; intro u ᾕ ᾔ; have ⟨s, E, ᾢ⟩:=ό ᾔ
        exact ύ (ᾲ ᾗ ᾨ s (Ἢ E) (ὴ E).1.symm) ᾕ ᾢ
      have ᾇ : ∀ u : Fin (n + 1), u ≠ l → u ∈ ᾮ ∨ u ∈ ᾑ := λ u F => by
        have ⟨s, ⟨𝓪, 𝓳⟩, _⟩:=(ç ᾋ u).2 l F.symm
        have Ύ:=Ὦ ⟨ἷ s, 𝓪.symm⟩
        have ῇ : u ∈ ᾉ s := Ὦ ⟨ἷ u, by rwa [SimpleGraph.dist_comm (u:=s) (v:=u), SimpleGraph.dist_comm (u:=l) (v:=u)]⟩
        by_cases 𝓋 : s = ᾗ
        · exact Ἑ (by change u ∈ ᾉ ᾗ; rw [← 𝓋]; exact ῇ)
        · exact Ἒ (ὺ ⟨s, ή ⟨𝓋, Ύ⟩, ῇ⟩)
      have A : ∀ s ∈ ᾀ, l ∉ ᾉ s := λ s E h => (è ᾋ (Ὥ E).2.symm).2.2.1 (Ὥ h).2
      have Y : l ∉ ᾑ := λ h => by rcases ό h with ⟨s, E, X⟩; exact A s (Ἢ E) X
      have R : ∀ t, v ∉ B t := λ t h => by
        rcases ὶ h with 𝓓 | 𝓂
        · exact G t 𝓓
        · have ⟨s, E, 𝒰⟩:=Ὧ 𝓂; exact C s(t, s) (Ὥ E).2 𝒰
      have ᾧ : ∀ t, (c t).erase v = B t := λ t => by
        dsimp [c]; split_ifs <;> [exact ὕ (R t); exact Ὡ (R t)]
      let o (I : Η (Fin (n + 1))) (𝒸 : I ⊆ ᾀ) (hIne : I.Nonempty) : ū :=
        { verts := insert v ((I.biUnion ᾉ).biUnion B)
          edges := insert (insert v (I.image (λ s => d s(l, s))))
            (((I.biUnion ᾉ).image c) ∪ (((I.biUnion ᾉ).biUnion P).image (λ p => {v, p})))
          edge_sub := λ f 𝒷 => by
            rcases ά 𝒷 with rfl | Ή
            · intro x ᾐ; rcases ά ᾐ with rfl | 𝓟
              · exact Ὣ
              · rcases Ὧ 𝓟 with ⟨s, E, rfl⟩
                have ῧ := (Ὥ (𝒸 E)).2.symm
                exact Ἣ (ὺ ⟨s, ὺ ⟨s, E, Ὦ ⟨ἷ s, (è ᾋ ῧ).2.1⟩⟩,
                  ἳ _ (ὰ ⟨l, Ὦ ⟨ἷ l, ῧ⟩, by rw [ἒ]⟩)⟩)
            · rcases ὶ Ή with 𝒪 | 𝒬
              · rcases Ὧ 𝒪 with ⟨u, X, rfl⟩; intro x ᾐ; dsimp [c] at ᾐ; split_ifs at ᾐ
                · rcases ά ᾐ with rfl | 𝓣
                  · exact Ὣ
                  · exact Ἣ (ὺ ⟨u, X, 𝓣⟩)
                · exact Ἣ (ὺ ⟨u, X, ᾐ⟩)
              · rcases Ὧ 𝒬 with ⟨p, ῲ, rfl⟩; have ⟨u, X, N⟩:=ό ῲ
                intro x ᾐ; simp only [Ἥ, ἰ] at ᾐ; rcases ᾐ with rfl | rfl
                · exact Ὣ
                · exact Ἣ (ὺ ⟨u, X, ἲ _ N⟩)
          edge_card := λ f 𝒷 => by
            rcases ά 𝒷 with rfl | Ή
            · have 𝓠 : v ∉ I.image (λ s => d s(l, s)) := λ h => by
                have ⟨s, E, 𝒰⟩:=Ὧ h; exact C s(l, s) (Ὥ (𝒸 E)).2 𝒰
              rw [ὁ 𝓠]; have ⟨s, E⟩:=hIne
              have := ώ ⟨d s(l, s), Ἠ (λ s => d s(l, s)) E⟩; omega
            · rcases ὶ Ή with 𝒪 | 𝒬
              · rcases Ὧ 𝒪 with ⟨u, _, rfl⟩
                exact (𝕙 H) _ (hE' ▸ ἲ _ (ὰ ⟨u, ἷ u, rfl⟩))
              · rcases Ὧ 𝒬 with ⟨p, ῲ, rfl⟩; have ⟨u, _, N⟩:=ό ῲ
                exact (𝕙 H) _ (hE' ▸ ἳ _ (ὰ ⟨p, ὺ ⟨u, ἷ u, N⟩, rfl⟩)) }
      have ᾜ : ∀ s (E : s ∈ ᾀ), Α (o {s} (singleton_subset_iff.mpr E) (Ὠ s)) := by
        intro s E
        have z : T.Adj s l := (Ὥ E).2.symm
        have ᾍ : s ∈ ᾉ s := Ὦ ⟨ἷ s, (è ᾋ z).2.1⟩
        have 𝒲 : #(ᾉ s) ≤ n := by
          have ῗ : ᾉ s ⊆ univ.erase l := λ u X => ή ⟨λ h => A s E (h ▸ X), ἷ u⟩
          have := Ὀ ῗ; rw [ὃ (ἷ l), card_univ, Fintype.card_fin] at this; omega
        have 𝓁 : 0 < #(ᾉ s) := ώ ⟨s, ᾍ⟩
        let k := #(ᾉ s) - 1
        have 𝓨 : #(ᾉ s) = k + 1 := by omega
        let e : Fin (k + 1) ≃ ᾉ s := (Finset.equivFinOfCardEq 𝓨).symm
        let T' := SimpleGraph.comap (λ i : Fin (k + 1) => (e i).1) T
        have hT' : T'.IsTree := õ ᾋ e ᾍ λ u X ᾢ => by
          have ⟨w, ⟨ῖ, 𝒟⟩, _⟩:=(ç ᾋ s).2 u ᾢ
          have 𝒱 : w ∈ ᾉ s := by
            by_contra hwn
            exact ᾢ ((è ᾋ z).2.2.2 u w ῖ.symm (Ὥ X).2 (λ h => hwn (Ὦ ⟨ἷ w, h⟩))).1
          exact ⟨w, 𝒱, ῖ.symm, 𝒟⟩
        let pE' : Sym2 (Fin (k + 1)) → ℕ := λ q => d (Sym2.map (λ i => (e i).1) q)
        let P' : Fin (k + 1) → Ζ := λ i => if (e i).1 = s then insert (d s(l, s)) (P s) else P (e i).1
        let M' : Η (Fin (k + 1)) := univ.filter (λ i => (e i).1 ∈ M)
        let σ' : Fin (k + 1) → Bool := λ i => σ (e i).1
        have 𝓚 : σ s = true := by
          cases h : σ s <;> [exact ἢ (ᾱ.trans h.symm) (ᾅ l s z.symm); rfl]
        have ᾙ:=Subtype.val_injective.comp e.injective
        have Z : ∀ i : Fin (k + 1), P' i ∪ ((univ.filter (λ j => T'.Adj i j)).image (λ j => pE' s(i, j))) = B (e i).1 := by
          intro i; ext x; simp only [P', pE', B, T', Ρ, ἴ, Ἡ, ἧ, ἷ, true_and]
          by_cases ᾖ : (e i).1 = s
          · simp only [ᾖ, ↓reduceIte, Ἥ]; constructor
            · rintro ((rfl | ᾈ) | ⟨j, 𝒞, rfl⟩)
              · exact Ἒ ⟨l, z, Ἓ d ἒ⟩
              · exact Ἑ ᾈ
              · exact Ἒ ⟨(e j).1, 𝒞, by simp [ᾖ]⟩
            · rintro (ᾈ | ⟨w, ῄ, rfl⟩)
              · exact Ἑ (Ἒ ᾈ)
              · by_cases 𝒿 : w = l
                · subst 𝒿; exact Ἑ (Ἑ (Ἓ d ἒ))
                · have ᾦ : w ∈ ᾉ s := by
                    by_contra hwn
                    exact 𝒿 ((è ᾋ z).2.2.2 s w ῄ (Ὥ ᾍ).2 (λ h => hwn (Ὦ ⟨ἷ w, h⟩))).2
                  exact Ἒ ⟨e.symm ⟨w, ᾦ⟩, by simpa [ᾖ] using ῄ, by simp [ᾖ]⟩
          · simp only [ᾖ, ↓reduceIte]; constructor
            · rintro (ᾈ | ⟨j, 𝒞, rfl⟩)
              · exact Ἑ ᾈ
              · exact Ἒ ⟨(e j).1, 𝒞, rfl⟩
            · rintro (ᾈ | ⟨w, ῄ, rfl⟩)
              · exact Ἑ ᾈ
              · have ᾦ : w ∈ ᾉ s := by
                  by_contra hwn
                  exact ᾖ ((è ᾋ z).2.2.2 (e i).1 w ῄ (Ὥ (e i).2).2 (λ h => hwn (Ὦ ⟨ἷ w, h⟩))).1
                exact Ἒ ⟨e.symm ⟨w, ᾦ⟩, by simpa using ῄ, by simp⟩
        apply 𝓦 k (by omega) _
        refine ⟨T', inferInstance, v, pE', P', M', σ', hT',
          λ 𝒴 𝒥 h => ᾅ _ _ h,
          λ t ῃ => ᾡ _ (Ὥ ῃ).2,
          λ t ⟨x, ᾐ⟩ => by dsimp [P', σ'] at ᾐ ⊢; split_ifs at ᾐ with ῃ; rw [ῃ, 𝓚]; exact ᾣ _ ⟨x, ᾐ⟩,
          λ 𝓛 𝓔 𝓗 𝓜 O => Sym2.map.injective ᾙ (W _ _ (by induction 𝓛 using ἔ with | _ a b => exact 𝓗) (by induction 𝓔 using ἔ with | _ a b => exact 𝓜) O),
          λ q ῳ => C _ (by induction q using ἔ with | _ a b => exact ῳ),
          λ t 𝓐 => by dsimp [P'] at 𝓐; split_ifs at 𝓐 with ῃ; rcases ά 𝓐 with h | h; exact C _ z.symm h.symm; exact G _ h; exact G _ 𝓐,
          λ 𝒴 𝒥 ᾟ => by
            rw [Ἳ]; intro x ᾆ ᾁ; dsimp [P'] at ᾆ ᾁ
            have ᾬ : (e 𝒴).1 ≠ (e 𝒥).1 := λ h => ᾟ (ᾙ h)
            by_cases ᾝ : (e 𝒴).1 = s
            · have Ά : (e 𝒥).1 ≠ s := λ h => ᾬ (ᾝ.trans h.symm)
              simp only [ᾝ, Ά, ↓reduceIte, Ἥ] at ᾆ ᾁ
              rcases ᾆ with rfl | ᾆ
              · exact r _ z.symm _ ᾁ
              · exact ύ (Q s (e 𝒥).1 (λ h => ᾬ (ᾝ.trans h))) ᾆ ᾁ
            · by_cases Ά : (e 𝒥).1 = s
              · simp only [ᾝ, Ά, ↓reduceIte, Ἥ] at ᾆ ᾁ
                rcases ᾁ with rfl | ᾁ
                · exact r _ z.symm _ ᾆ
                · exact ύ (Q (e 𝒴).1 s (λ h => ᾬ (h.trans Ά.symm))) ᾆ ᾁ
              · simp [ᾝ, Ά, ↓reduceIte] at ᾆ ᾁ; exact ύ (Q _ _ ᾬ) ᾆ ᾁ,
          λ q ῳ t ᾐ => by
            induction q using ἔ with
            | _ a b =>
              dsimp only [pE', P'] at ᾐ; simp only [Sym2.map_mk] at ᾐ
              split_ifs at ᾐ with ῃ
              · rcases ά ᾐ with O | ᾈ
                · have ᾘ := W _ _ ῳ z.symm O
                  rcases ἓ.mp (𝕚 ᾘ ▸ ἕ _ _) with h | h <;> [exact A s E (h ▸ (e a).2); exact A s E (h ▸ (e b).2)]
                · exact r _ ῳ _ ᾈ
              · exact r _ ῳ _ ᾐ,
          λ t => by dsimp; convert hB_card' (e t) using 2; exact Z t, ?_, ?_⟩
        · dsimp only [o]; simp only [singleton_biUnion]; congr 1; ext x; simp only [ἶ, ἷ, true_and, Z]
          constructor
          · rintro ⟨u, X, ᾏ⟩; exact ⟨e.symm ⟨u, X⟩, by simpa using ᾏ⟩
          · rintro ⟨i, ῑ⟩; exact ⟨(e i).1, (e i).2, ῑ⟩
        · dsimp [o]; simp [singleton_biUnion, image_singleton]
          ext f; simp only [Ἥ, ἴ, Ἡ, ἷ, true_and, ἶ, Z, M', ἧ, c]
          constructor
          · rintro (rfl | (⟨u, X, rfl⟩ | ⟨p, ⟨u, X, N⟩, rfl⟩))
            · exact Ἒ ⟨d s(l, s), ⟨e.symm ⟨s, ᾍ⟩, by simp [P']⟩, rfl⟩
            · exact Ἑ ⟨e.symm ⟨u, X⟩, by simp⟩
            · exact Ἒ ⟨p, ⟨e.symm ⟨u, X⟩, by dsimp [P']; rw [Equiv.apply_symm_apply]; split_ifs with h <;> [exact Ἣ (h ▸ N); exact N]⟩, rfl⟩
          · rintro (⟨i, rfl⟩ | ⟨p, ⟨i, ᾚ⟩, rfl⟩)
            · exact Ἒ (Ἑ ⟨(e i).1, (e i).2, rfl⟩)
            · dsimp [P'] at ᾚ; split_ifs at ᾚ with ᾖ
              · rcases ά ᾚ with rfl | ῲ
                · exact Ἑ rfl
                · exact Ἒ (Ἒ ⟨p, ⟨s, ᾍ, ῲ⟩, rfl⟩)
              · exact Ἒ (Ἒ ⟨p, ⟨(e i).1, (e i).2, ᾚ⟩, rfl⟩)
      have ῤ : 2 ≤ #ᾛ → Α (o ᾛ (ὖ _ _) ᾊ) := by
        intro Έ
        let S := insert l ᾑ
        have 𝓢 : #S ≤ n := by
          have Ὰ : ᾗ ∉ S := λ h => by
            rcases ά h with ᾝ | Ά
            · exact K.ne ᾝ
            · exact ύ ᾂ (Ὦ ⟨ἷ ᾗ, (è ᾋ K).2.1⟩) Ά
          have ῗ : S ⊆ univ.erase ᾗ := λ u X => ή ⟨λ h => Ὰ (h ▸ X), ἷ u⟩
          have := Ὀ ῗ; rw [ὃ (ἷ ᾗ), card_univ, Fintype.card_fin] at this; omega
        have 𝓁 : 0 < #S := ώ ⟨l, Ὣ⟩
        let k := #S - 1
        have 𝓨 : #S = k + 1 := by omega
        let e : Fin (k + 1) ≃ S := (Finset.equivFinOfCardEq 𝓨).symm
        let T' := SimpleGraph.comap (λ i : Fin (k + 1) => (e i).1) T
        have hT' : T'.IsTree := õ ᾋ e (Ὣ) λ u X F => by
          have ⟨w, ⟨ῖ, 𝒟⟩, _⟩:=(ç ᾋ l).2 u F
          have ⟨s, E, ᾢ⟩:=ό ((ά X).resolve_left F)
          have z := (Ὥ (Ἢ E)).2.symm
          have ᾦ : w ∈ S := by
            by_cases Ὲ : w ∈ ᾉ s
            · exact Ἣ (ὺ ⟨s, E, Ὲ⟩)
            · rw [(è ᾋ z).2.2.2 u w ῖ.symm (Ὥ ᾢ).2 (λ h => Ὲ (Ὦ ⟨ἷ w, h⟩)) |>.2]
              exact Ὣ
          exact ⟨w, ᾦ, ῖ.symm, 𝒟⟩
        let pE' : Sym2 (Fin (k + 1)) → ℕ := λ q => d (Sym2.map (λ i => (e i).1) q)
        let P' : Fin (k + 1) → Ζ := λ i => P (e i).1
        let M' : Η (Fin (k + 1)) := univ.filter (λ i => (e i).1 = l ∨ (e i).1 ∈ M)
        let σ' : Fin (k + 1) → Bool := λ i => σ (e i).1
        have ᾙ:=Subtype.val_injective.comp e.injective
        have Z : ∀ i : Fin (k + 1), P' i ∪ ((univ.filter (λ j => T'.Adj i j)).image (λ j => pE' s(i, j))) =
            if (e i).1 = l then ᾛ.image (λ s => d s(l, s)) else B (e i).1 := by
          intro i; ext x; by_cases ᾄ : (e i).1 = l
          · simp only [ᾄ, ↓reduceIte, P', pE', T', Ρ, ᾯ, empty_union, Ἡ, ἧ, ἷ, true_and]; constructor
            · rintro ⟨j, 𝒞, rfl⟩
              have ⟨s, E, 𝓩⟩:=ό ((ά (e j).2).resolve_left (𝒞.ne.symm))
              have ῦ : (e j).1 = s := by
                have z := (Ὥ (Ἢ E)).2.symm
                exact ((è ᾋ z).2.2.2 (e j).1 l 𝒞.symm (Ὥ 𝓩).2 (è ᾋ z).2.2.1).1
              exact ⟨s, E, by simp [ᾄ, ῦ]⟩
            · rintro ⟨s, E, rfl⟩
              have z := (Ὥ (Ἢ E)).2.symm
              have 𝓙 : s ∈ S := Ἣ (ὺ ⟨s, E, Ὦ ⟨ἷ s, (è ᾋ z).2.1⟩⟩)
              exact ⟨e.symm ⟨s, 𝓙⟩, by simpa [ᾄ] using z.symm, by simp [ᾄ]⟩
          · simp only [ᾄ, ↓reduceIte, P', pE', B, T', Ρ, ἴ, Ἡ, ἧ, ἷ, true_and]
            have ⟨s, E, ᾖ⟩:=ό ((ά (e i).2).resolve_left ᾄ)
            have z := (Ὥ (Ἢ E)).2.symm
            constructor
            · rintro (ᾈ | ⟨j, 𝒞, rfl⟩)
              · exact Ἑ ᾈ
              · exact Ἒ ⟨(e j).1, 𝒞, rfl⟩
            · rintro (ᾈ | ⟨w, ῄ, rfl⟩)
              · exact Ἑ ᾈ
              · have 𝓝 : w ∈ S := by
                  by_cases Ὲ : w ∈ ᾉ s
                  · exact Ἣ (ὺ ⟨s, E, Ὲ⟩)
                  · rw [(è ᾋ z).2.2.2 (e i).1 w ῄ (Ὥ ᾖ).2 (λ h => Ὲ (Ὦ ⟨ἷ w, h⟩)) |>.2]
                    exact Ὣ
                exact Ἒ ⟨e.symm ⟨w, 𝓝⟩, by simpa using ῄ, by simp⟩
        apply 𝓦 k (by omega) _
        refine ⟨T', inferInstance, v, pE', P', M', σ', hT',
          λ 𝒴 𝒥 h => ᾅ _ _ h,
          λ t ῃ => by rcases (Ὥ ῃ).2 with h | h <;> [exact (by dsimp [σ']; rw [h, ᾱ]); exact ᾡ _ h],
          λ t h => ᾣ _ h,
          λ 𝓛 𝓔 𝓗 𝓜 O => Sym2.map.injective ᾙ (W _ _ (by induction 𝓛 using ἔ with | _ a b => exact 𝓗) (by induction 𝓔 using ἔ with | _ a b => exact 𝓜) O),
          λ q ῳ => C _ (by induction q using ἔ with | _ a b => exact ῳ),
          λ t => G _,
          λ 𝒴 𝒥 ᾟ => Q _ _ (λ h => ᾟ (ᾙ h)),
          λ q ῳ t => r _ (by induction q using ἔ with | _ a b => exact ῳ) _,
          λ t => by
            have 𝓲 := Z t; dsimp; convert (show 2 ≤ #(if (e t).1 = l then ᾛ.image (λ s => d s(l, s)) else B (e t).1) by
              split_ifs with ῃ
              · rw [Ὄ]
                · exact Έ
                · intro a ῧ b 𝓰 O
                  rcases ἓ.mp ((W _ _ (Ὥ (Ἢ ῧ)).2 (Ὥ (Ἢ 𝓰)).2 O) ▸ Ἐ l a) with h | h
                  · exact ((Ὥ (Ἢ ῧ)).2.ne h.symm).elim
                  · exact h
              · exact hB_card' _) using 2, ?_, ?_⟩
        · dsimp only [o]; change insert v (ᾑ.biUnion B) = _; congr 1; ext x; simp only [ἶ, ἷ, true_and, Z]
          constructor
          · rintro ⟨u, X, ᾏ⟩; exact ⟨e.symm ⟨u, Ἣ X⟩, by simp [show u ≠ l from λ h => Y (h ▸ X), ᾏ]⟩
          · rintro ⟨i, ῑ⟩; split_ifs at ῑ with ᾄ
            · rcases Ὧ ῑ with ⟨s, E, rfl⟩
              have z := (Ὥ (Ἢ E)).2.symm
              exact ⟨s, ὺ ⟨s, E, Ὦ ⟨ἷ s, (è ᾋ z).2.1⟩⟩,
                ἳ _ (ὰ ⟨l, Ὦ ⟨ἷ l, z⟩, Ἓ d ἒ⟩)⟩
            · exact ⟨(e i).1, (ά (e i).2).resolve_left ᾄ, ῑ⟩
        · dsimp [o]; change insert (insert v (ᾛ.image (λ s => d s(l, s)))) ((ᾑ.image c) ∪ ((ᾑ.biUnion P).image (λ p => {v, p}))) = _
          ext f; simp only [Ἥ, ἴ, Ἡ, ἷ, true_and, ἶ, Z, M', ἧ, c, P']
          constructor
          · rintro (rfl | (⟨u, X, rfl⟩ | ⟨p, ⟨u, X, N⟩, rfl⟩))
            · exact Ἑ ⟨e.symm ⟨l, Ὣ⟩, by simp⟩
            · exact Ἑ ⟨e.symm ⟨u, Ἣ X⟩, by simp [show u ≠ l from λ h => Y (h ▸ X)]⟩
            · exact Ἒ ⟨p, ⟨e.symm ⟨u, Ἣ X⟩, by simpa using N⟩, rfl⟩
          · rintro (⟨i, rfl⟩ | ⟨p, ⟨i, ᾚ⟩, rfl⟩)
            · by_cases ᾄ : (e i).1 = l
              · exact Ἑ (by simp [ᾄ])
              · exact Ἒ (Ἑ ⟨(e i).1, (ά (e i).2).resolve_left ᾄ, by simp [ᾄ]⟩)
            · have ᾄ : (e i).1 ≠ l := λ h => by rw [h, ᾯ] at ᾚ; exact Ἱ _ ᾚ
              exact Ἒ (Ἒ ⟨p, ⟨(e i).1, (ά (e i).2).resolve_left ᾄ, ᾚ⟩, rfl⟩)
      let 𝒳 := o Ὼ (singleton_subset_iff.mpr ᾨ) (Ὠ ᾗ)
      let ῠ := o ᾛ (ὖ _ _) ᾊ
      have ᾼ:=ᾜ ᾗ ᾨ
      have ᾴ : Α ῠ := by
        by_cases ᾝ : #ᾛ = 1
        · have ⟨ῡ, ῌ⟩:=Ὂ.mp ᾝ
          have ᾩ : ῡ ∈ ᾀ := Ἢ (𝕚 ῌ ▸ Ὤ)
          have 𝓑 : ῠ = o {ῡ} (singleton_subset_iff.mpr ᾩ) (Ὠ ῡ) := by
            dsimp [ῠ, o]; congr 1 <;> simp [ῌ]
          rw [𝓑]; exact ᾜ ῡ ᾩ
        · exact ῤ (by have := ώ ᾊ; omega)
      have ᾒ : Ὼ ∪ ᾛ = ᾀ := by simp [Ὼ, ᾛ, singleton_union]; exact insert_erase ᾨ
      let Ῡ : Ζ := {v, d s(l, ᾗ)}
      let 𝒹 : Ζ := insert v (ᾛ.image (λ s => d s(l, s)))
      have ῼ : 𝒳.verts = insert v (ᾮ.biUnion B) := by simp [𝒳, o, Ὼ, ᾮ]
      have 𝒜 : 𝒳.edges = insert Ῡ ((ᾮ.image c) ∪ ((ᾮ.biUnion P).image (λ p => {v, p}))) := by simp [𝒳, o, Ὼ, ᾮ, Ῡ]
      let ᾎ : ℕ := H.verts.sup id + 1
      have V : ᾎ ∉ H.verts := λ h => by have := le_sup (f := id) h; dsimp [id, ᾎ] at this ⊢; omega
      have L : ᾎ ∉ ῠ.verts := λ h => V (by
        rw [hV']; rcases ά h with rfl | 𝓵
        · exact Ὣ
        · have ⟨u, _, ᾏ⟩:=ό 𝓵; exact Ἣ (ὺ ⟨u, ἷ u, ᾏ⟩))
      let H₂' := ð ῠ v ᾎ L
      have ᾪ:=Ž ᾴ (ñ ῠ v ᾎ L)
      have ᾷ : Disjoint (ᾮ.biUnion B) (ᾑ.biUnion B) := by
        rw [Ἳ]; intro x ᾆ ᾁ; have ⟨𝒯, 𝓆, 𝒶⟩:=ό ᾆ; have ⟨Ώ, 𝒢, Ό⟩:=ό ᾁ
        have Ὸ : 𝒯 ≠ Ώ := λ h => ύ ᾂ 𝓆 (h ▸ 𝒢)
        rcases ὶ 𝒶 with ῶ | 𝒽
        · rcases ὶ Ό with ῒ | ΐ
          · exact ύ (Q 𝒯 Ώ Ὸ) ῶ ῒ
          · rcases Ὧ ΐ with ⟨w, ῄ, rfl⟩; exact r s(Ώ, w) (Ὥ ῄ).2 𝒯 ῶ
        · rcases Ὧ 𝒽 with ⟨𝓫, 𝒩, rfl⟩; rcases ὶ Ό with ῒ | ΐ
          · exact r s(𝒯, 𝓫) (Ὥ 𝒩).2 Ώ ῒ
          · have ⟨𝓴, 𝓧, ᾤ⟩:=Ὧ ΐ
            have Ᾱ : T.Adj 𝒯 Ώ := by
              rcases ἓ.mp ((W s(Ώ, 𝓴) s(𝒯, 𝓫) (Ὥ 𝓧).2 (Ὥ 𝒩).2 ᾤ) ▸ ἕ _ _) with rfl | rfl
              · exact (Ὸ rfl).elim
              · exact (Ὥ 𝒩).2
            exact Y ((è ᾋ K).2.2.2 𝒯 Ώ Ᾱ (Ὥ 𝓆).2
              (λ h => ύ ᾂ (Ὦ ⟨ἷ Ώ, h⟩) 𝒢) |>.2 ▸ 𝒢)
      have ᾠ : v ∉ ᾮ.biUnion B := λ h => by rcases ό h with ⟨u, -, X⟩; exact R u X
      have U : v ∉ ᾑ.biUnion B := λ h => by rcases ό h with ⟨u, -, X⟩; exact R u X
      have ᾃ : ᾎ ∉ ᾑ.biUnion B := λ h => L (Ἣ h)
      have ᾓ : H₂'.verts = insert ᾎ (ᾑ.biUnion B) := by
        dsimp [H₂', ð, ῠ, o]; rw [image_insert, if_pos rfl]; congr 1
        exact (ὔ λ y 𝓤 => if_neg λ (h : y = v) => U (h ▸ 𝓤)).trans image_id
      let D₂' := 𝒹.image (λ x => if x = v then ᾎ else x)
      have ᾥ : D₂' = insert ᾎ (ᾛ.image (λ s => d s(l, s))) := by
        dsimp [D₂', 𝒹]; rw [image_insert, if_pos rfl]; congr 1
        exact (ὔ λ y 𝓤 => by rcases Ὧ 𝓤 with ⟨s, E, rfl⟩; exact if_neg (C _ (Ὥ (Ἢ E)).2)).trans image_id
      apply ž ᾼ ᾪ
      refine ⟨?_, Ῡ, D₂', v, ᾎ, v, decide (l ∈ M), 𝒜 ▸ Ὣ, Ἠ _ (Ὣ),
        Ὣ, ᾥ ▸ Ὣ, Ἲ _ _, ?_, ?_, ?_⟩
      · rw [ῼ, ᾓ, Ἳ]; intro x ᾆ ᾁ
        rcases ά ᾆ with rfl | ῷ
        · rcases ά ᾁ with 𝒾 | Ῑ
          · exact V (𝒾 ▸ (hV' ▸ Ὣ))
          · exact U Ῑ
        · rcases ά ᾁ with rfl | Ῑ
          · apply V; rw [hV']; have ⟨u, _, ᾏ⟩:=ό ῷ; exact Ἣ (ὺ ⟨u, ἷ u, ᾏ⟩)
          · exact ύ ᾷ ῷ Ῑ
      · rw [ᾓ, ὕ ᾃ]; exact U
      · rw [ῼ, ᾓ, ὕ ᾠ, ὕ ᾃ, hV']; congr 1; ext x
        simp only [ἶ, ἷ, true_and, ἴ]; constructor
        · rintro ⟨u, ᾰ⟩
          by_cases F : u = l
          · subst F; rw [Ὴ] at ᾰ; rcases Ὧ ᾰ with ⟨s, Ῐ, rfl⟩
            rw [← ᾒ] at Ῐ; rcases ὶ Ῐ with ᾩ | Ῠ
            · rw [ἰ] at ᾩ; subst ᾩ
              exact Ἑ ⟨s, Ὦ ⟨ἷ s, (è ᾋ K).2.1⟩,
                ἳ _ (ὰ ⟨u, Ὦ ⟨ἷ u, K⟩, Ἓ d ἒ⟩)⟩
            · have z := (Ὥ (Ἢ Ῠ)).2.symm
              exact Ἒ ⟨s, ὺ ⟨s, Ῠ, Ὦ ⟨ἷ s, (è ᾋ z).2.1⟩⟩,
                ἳ _ (ὰ ⟨u, Ὦ ⟨ἷ u, z⟩, Ἓ d ἒ⟩)⟩
          · rcases ᾇ u F with ᾕ | ᾔ <;> [exact Ἑ ⟨u, ᾕ, ᾰ⟩; exact Ἒ ⟨u, ᾔ, ᾰ⟩]
        · rintro (⟨u, _, ᾏ⟩ | ⟨u, _, ᾏ⟩) <;> exact ⟨u, ᾏ⟩
      · have ᾭ : ∀ (I : Η (Fin (n + 1))), I ⊆ ᾀ → I.Nonempty →
            insert v (I.image (λ s => d s(l, s))) ∉ ((I.biUnion ᾉ).image c) ∪ (((I.biUnion ᾉ).biUnion P).image (λ p => {v, p})) := by
          intro I 𝒸 ⟨ᾳ, 𝓊⟩ 𝓇
          have J:=(Ὥ (𝒸 𝓊)).2
          have ᾞ : d s(l, ᾳ) ∈ insert v (I.image (λ s => d s(l, s))) := Ἣ (Ἠ _ 𝓊)
          rcases ὶ 𝓇 with 𝓯 | 𝓮
          · have ⟨u, 𝓞, O⟩:=Ὧ 𝓯
            have 𝓥 : u ∈ M := by by_contra hnot; dsimp [c] at O; rw [if_neg hnot] at O; exact R u (𝕚 O ▸ Ὣ)
            rcases ὶ (ᾧ u ▸ ή ⟨C _ J, O ▸ ᾞ⟩) with 𝓓 | 𝒻
            · exact r s(l, ᾳ) J u 𝓓
            · have ⟨w, ῄ, ᾤ⟩:=Ὧ 𝒻
              rcases ἓ.mp (W s(u, w) s(l, ᾳ) (Ὥ ῄ).2 J ᾤ ▸ ἕ _ _) with rfl | rfl
              · have ⟨s, E, ᾢ⟩:=ό 𝓞; exact A s (𝒸 E) ᾢ
              · exact ᾅ l u J (ᾱ.trans (ᾡ u 𝓥).symm)
          · have ⟨p, ῲ, O⟩:=Ὧ 𝓮; have ⟨u, _, N⟩:=ό ῲ
            have hmem' : d s(l, ᾳ) ∈ {v, p} := O ▸ ᾞ
            simp only [Ἥ, ἰ] at hmem'
            exact r s(l, ᾳ) J u (hmem'.resolve_left (C _ J) ▸ N)
        have Ὶ : Ῡ ∉ (ᾮ.image c) ∪ ((ᾮ.biUnion P).image (λ p => {v, p})) := by
          simpa [Ῡ, ᾮ, Ὼ] using ᾭ Ὼ (singleton_subset_iff.mpr ᾨ) (Ὠ ᾗ)
        have ῐ:=ᾭ ᾛ (ὖ _ _) ᾊ
        have ᾫ : ∀ f : Ζ, (if v ∈ f then insert v (f.erase v) else f) = f := λ f => by split_ifs with h <;> [exact insert_erase h; rfl]
        have D : ∀ f ∈ ῠ.edges, (let 𝓏 := f.image (λ x => if x = v then ᾎ else x);
            if ᾎ ∈ 𝓏 then insert v (𝓏.erase ᾎ) else 𝓏) = f := λ f 𝒷 => by
          change ê ᾎ v (f.image (λ x => if x = v then ᾎ else x)) = f
          rw [ë, ὓ]
          exact (ὔ λ x ᾐ => by by_cases ᾝ : x = v <;> simp [ᾝ, show x ≠ ᾎ from λ h => L (𝕘 ῠ f 𝒷 (h ▸ ᾐ))]).trans image_id
        have ῴ : Ῡ.erase v = {d s(l, ᾗ)} := ὕ (by simp [(C s(l, ᾗ) K.symm).symm])
        have Ί : D₂'.erase ᾎ = ᾛ.image (λ s => d s(l, s)) := by
          rw [ᾥ]; apply ὕ; intro h; have ⟨s, E, ᾤ⟩:=Ὧ h
          exact V (hV' ▸ ᾤ ▸ Ἣ (ὺ ⟨l, ἷ l, ἳ _ (ὰ ⟨s, Ἢ E, rfl⟩)⟩))
        have ῂ : (if decide (l ∈ M) then insert v (Ῡ.erase v ∪ D₂'.erase ᾎ) else Ῡ.erase v ∪ D₂'.erase ᾎ) = c l := by
          rw [ῴ, Ί]
          have 𝒦 : ({d s(l, ᾗ)} : Ζ) ∪ ᾛ.image (λ s => d s(l, s)) = B l := by rw [Ὴ, ← ᾒ, image_union]; simp [Ὼ]
          rw [𝒦]; dsimp [c]; by_cases 𝓘 : l ∈ M <;> simp [𝓘]
        have ῢ : 𝒳.edges.erase Ῡ = (𝕛 ᾮ c) ∪ ((𝕞 ᾮ P).image (λ p => {v, p})) := by rw [𝒜]; exact ὕ Ὶ
        have ῆ : (H₂'.edges.erase D₂').image (λ f => if ᾎ ∈ f then 𝕢 v (ὀ f ᾎ) else f) =
            (𝕛 ᾑ c) ∪ ((𝕞 ᾑ P).image (λ p => {v, p})) := by
          have Ῥ:=ὕ ῐ
          rw [← Ῥ]; ext f; simp only [H₂', ð, Ἡ, ἱ]; constructor
          · rintro ⟨𝓏, ⟨𝒮, ⟨g, Ᾰ, rfl⟩⟩, rfl⟩; rw [D g Ᾰ]; exact ⟨λ h => 𝒮 (h ▸ rfl), Ᾰ⟩
          · rintro ⟨𝓍, Ᾰ⟩; refine ⟨f.image (λ x => if x = v then ᾎ else x), ⟨λ O => 𝓍 ?_, ⟨f, Ᾰ, rfl⟩⟩, D f Ᾰ⟩
            have ᾝ := D f Ᾰ; have Ά := D 𝒹 (Ὣ); dsimp only [D₂'] at O; rw [← ᾝ, O, Ά]
        rw [ῂ, ῢ, ῆ]; simp_rw [ᾫ]; rw [image_id', hE']; ext f
        simp only [ἴ, Ἥ, Ἡ, ἷ, true_and, ἶ]; constructor
        · rintro (⟨u, rfl⟩ | ⟨p, ⟨u, N⟩, rfl⟩)
          · by_cases F : u = l
            · subst F; exact Ἑ rfl
            · rcases ᾇ u F with ᾕ | ᾔ <;> [exact Ἒ (Ἑ (Ἑ ⟨u, ᾕ, rfl⟩)); exact Ἒ (Ἒ (Ἑ ⟨u, ᾔ, rfl⟩))]
          · have F : u ≠ l := λ h => by subst h; rw [ᾯ] at N; exact Ἱ p N
            rcases ᾇ u F with ᾕ | ᾔ <;> [exact Ἒ (Ἑ (Ἒ ⟨p, ⟨u, ᾕ, N⟩, rfl⟩)); exact Ἒ (Ἒ (Ἒ ⟨p, ⟨u, ᾔ, N⟩, rfl⟩))]
        · rintro (rfl | ((⟨u, _, rfl⟩ | ⟨p, ⟨u, _, N⟩, rfl⟩) | (⟨u, _, rfl⟩ | ⟨p, ⟨u, _, N⟩, rfl⟩)))
          · exact Ἑ ⟨l, rfl⟩
          · exact Ἑ ⟨u, rfl⟩
          · exact Ἒ ⟨p, ⟨u, N⟩, rfl⟩
          · exact Ἑ ⟨u, rfl⟩
          · exact Ἒ ⟨p, ⟨u, N⟩, rfl⟩
lemma ú {G : ū} (r : ŷ G) : Α G := by
  rcases r with q | o
  · exact ô q
  · have ⟨n, T, d, v, p, P, M, σ, a, b, c, e, f, g, h, i, j, k, _, l, m⟩:=o
    exact ø n n ἠ G ⟨T, d, v, p, P, M, σ, a, b, c, e, f, g, h, i, j, k, l, m⟩
lemma û {G : ū} (a : ŷ G) :
    ų G ∧ #G.edges = #G.verts :=
  î (ú a)
lemma ü {G : ū} (h : InRecC2 G) :
    ų G∧#G.edges=#G.verts:=by
  induction h with
  | base G i=>exact û i
  | iso h b m =>
    exact ⟨æ b m.1,by
      have k:=â b;omega⟩
  | split j l g d f =>
    have ⟨e,v,A,S,a,c⟩:=g;refine ⟨(ß d.1 f.1 a).mpr c,?_⟩;have k:=Ø a;omega
lemma ý {G : ū} (ᾁ : ű G 2)
    {x : ℕ} (ᾆ : x∈G.verts) {U W : Ζ}
    (ᾊ : U.Nonempty) (ᾋ : W.Nonempty)
    (d : U⊆G.verts.erase x) (g : W⊆G.verts.erase x)
    (f : Disjoint U W) (m : U∪W=G.verts.erase x)
    (S : ∀ e∈G.edges,¬ ((e∩U).Nonempty∧(e∩W).Nonempty)) : False:=by
  let ᾈ : ū :=
    { verts:=𝕢 x U
      edges:=G.edges.filter (λ e=>e⊆𝕢 x U)
      edge_sub:=λ e k=>(Ὥ k).2
      edge_card:=λ e k=>𝕙 G e (Ὥ k).1 }
  let O : ū :=
    { verts:=𝕢 x W
      edges:=G.edges.filter (λ e=>e⊆𝕢 x W)
      edge_sub:=λ e k=>(Ὥ k).2
      edge_card:=λ e k=>𝕙 G e (Ὥ k).1 }
  have j : Ű ᾈ G:=by
    refine ⟨⟨Finset.insert_subset ᾆ (d.trans (ὖ _ _)),Ὓ _ _⟩,Ἑ ?_⟩
    intro q;have ⟨w,X⟩:=ᾋ;have B:=(ὖ _ _) (g X);rw [← q] at B;rcases ά B with rfl | P
    · exact (ὴ (g X)).1 rfl
    · exact ύ f P X
  have i : Ű O G:=by
    refine ⟨⟨Finset.insert_subset ᾆ (g.trans (ὖ _ _)),Ὓ _ _⟩,Ἑ ?_⟩
    intro q;have ⟨u,N⟩:=ᾊ;have C:=(ὖ _ _) (d N);rw [← q] at C;rcases ά C with rfl | ᾂ
    · exact (ὴ (d N)).1 rfl
    · exact ύ f N ᾂ
  have ⟨t,Q⟩:=ᾁ.2 ᾈ j;have ⟨I,J⟩:=ᾁ.2 O i;let σ : ἐ (Fin 2):=Ἇ (I x) (t x);let K : ℕ → Fin 2 := σ ∘ I;have V : ŭ O 2 K:=(Â σ).mpr J;have F : K x=t x:=by simp [K,σ]
  let c : ℕ → Fin 2:=λ y=>if y∈U then t y else K y
  apply ᾁ.1
  refine ⟨c,λ e k => ?_⟩
  by_cases v : e⊆𝕢 x U
  · have ⟨a,s,b,D,n⟩:=Q e (Ὦ ⟨k,v⟩)
    have M : c a=t a:=by
      rcases ά (v s) with rfl | o
      · have r : a∉U:=λ h=>(ὴ (d h)).1 rfl
        simp [c,r,F]
      · simp [c,o]
    have Y : c b=t b:=by
      rcases ά (v D) with rfl | p
      · have r : b∉U:=λ h=>(ὴ (d h)).1 rfl
        simp [c,r,F]
      · simp [c,p]
    exact ⟨a,s,b,D,by rw [M,Y];exact n⟩
  · have T : e⊆𝕢 x W:=by
      intro y ᾉ;by_cases E : y=x
      · exact E▸Ὣ
      · have A:=m▸ή ⟨E,𝕘 G e k ᾉ⟩
        rcases ὶ A with ᾀ | ᾄ
        ·
          rw [ὠ] at v;have ⟨z,ᾇ,l⟩:=v;have Z : z≠x:=λ h=>l (h▸Ὣ);have L : z∉U:=λ h=>l (Ἣ h);have R : z∈W:=(ὶ (m▸ή ⟨Z,𝕘 G e k ᾇ⟩)).resolve_left L;exact (S e k ⟨⟨y,έ ⟨ᾉ,ᾀ⟩⟩,⟨z,έ ⟨ᾇ,R⟩⟩⟩).elim
        · exact Ἣ ᾄ
    have ⟨a,s,b,D,n⟩:=V e (Ὦ ⟨k,T⟩)
    have o : a∉U:=by
      rcases ά (T s) with rfl | ᾃ
      · exact λ h=>(ὴ (d h)).1 rfl
      · exact λ h=>ύ f h ᾃ
    have p : b∉U:=by
      rcases ά (T D) with rfl | ᾅ
      · exact λ h=>(ὴ (d h)).1 rfl
      · exact λ h=>ύ f h ᾅ
    exact ⟨a,s,b,D,by simp [c,o,p,n]⟩
def þ (G : ū) (U : Ζ) : ū where
  verts := U
  edges := G.edges.filter (· ⊆ U)
  edge_sub _ he := (Ὥ he).2
  edge_card e he := 𝕙 G e (Ὥ he).1
lemma ÿ {G : ū} {U : Ζ} (d : U ⊆ G.verts) (b : (G.verts \ U).Nonempty) :
    Ű (þ G U) G := by
  refine ⟨⟨d, Ὓ _ _⟩, Ἑ λ a => ?_⟩
  have ⟨y, c⟩:=b; rw [ἵ, ← a] at c; exact c.2 c.1
lemma Ā {G : ū} (Ᾱ : ų G)
    {X : Ζ} (Ὴ : X ⊆ G.verts) (𝓑 : 2 ≤ #X) (𝓧 : 2 ≤ #(G.verts \ X))
    (𝓆 : #(edgeCut G X) = 2) :
    ∃ ᾈ R:ū, ų ᾈ ∧ ų R ∧ #ᾈ.verts < #G.verts ∧
      #R.verts < #G.verts ∧ ź ᾈ R G := by
  classical
  have ⟨I, M, 𝓨, J⟩:=Ὃ.mp 𝓆
  have L : I ∈ edgeCut G X := 𝕚 J ▸ Ὣ
  have H : M ∈ edgeCut G X := 𝕚 J ▸ Ὢ
  have ᾣ := (Ὥ L).1; have ᾱ := (Ὥ H).1
  let Y := G.verts \ X
  have ῳ : Ů (þ G X) 2 := Ᾱ.1.2 _ (ÿ Ὴ (ὼ (by omega)))
  have Ὺ : Ů (þ G Y) 2 := Ᾱ.1.2 _ (ÿ ὗ (by rw [Ἷ Ὴ]; exact ὼ (by omega)))
  have o : ∀ U e:Ζ, U ⊆ G.verts → e ∈ G.edges → ¬ e ⊆ U → ¬ e ⊆ G.verts \ U → e ∈ edgeCut G U := by
    intro U e _ ᾅ ᾠ ῴ; rw [edgeCut, ἧ]; refine ⟨ᾅ, ?_, ?_⟩
    · have ⟨a, l, ᾭ⟩:=ὠ.mp ῴ
      exact ⟨a, έ ⟨l, by by_contra h; exact ᾭ (ὸ ⟨𝕘 G e ᾅ l, h⟩)⟩⟩
    · have ⟨b, ᾀ, 𝔀⟩:=ὠ.mp ᾠ
      exact ⟨b, έ ⟨ᾀ, ὸ ⟨𝕘 G e ᾅ ᾀ, 𝔀⟩⟩⟩
  have r : ∀ C E:ℕ → Fin 2, ŭ (þ G X) 2 C → ŭ (þ G Y) 2 E →
      ¬ ((∃ x ∈ I, ∃ y ∈ I, (if x ∈ X then C x else E x) ≠ (if y ∈ X then C y else E y)) ∧
         (∃ x ∈ M, ∃ y ∈ M, (if x ∈ X then C x else E x) ≠ (if y ∈ X then C y else E y))) := by
    intro C E ᾂ ᾄ ⟨𝓿, 𝓻⟩; apply Ᾱ.1.1; refine ⟨λ z => if z ∈ X then C z else E z, λ e ᾅ => ?_⟩
    by_cases ᾠ : e ⊆ X
    · have ⟨a, l, b, ᾀ, ᾑ⟩:=ᾂ e (Ὦ ⟨ᾅ, ᾠ⟩); exact ⟨a, l, b, ᾀ, by simp [ᾠ l, ᾠ ᾀ, ᾑ]⟩
    · by_cases ῴ : e ⊆ Y
      · have ⟨a, l, b, ᾀ, ᾑ⟩:=ᾄ e (Ὦ ⟨ᾅ, ῴ⟩)
        exact ⟨a, l, b, ᾀ, by simp [(ί (ῴ l)).2, (ί (ῴ ᾀ)).2, ᾑ]⟩
      · have ᾎ := o X e Ὴ ᾅ ᾠ ῴ; rw [J, Ἥ, ἰ] at ᾎ
        rcases ᾎ with rfl | rfl <;> [exact 𝓿; exact 𝓻]
  have ᾯ : ∀ U:Ζ, U ⊆ G.verts → 2 ≤ #U → 2 ≤ #(G.verts \ U) → edgeCut G U = {I, M} → 2 ≤ #((I ∩ U) ∪ (M ∩ U)) := by
    intro U Ῑ 𝔍 𝔅 ῠ
    have ᾶ : ((I ∩ U) ∪ (M ∩ U)).Nonempty := (Ὥ (𝕚 ῠ ▸ Ὣ)).2.1.mono subset_union_left
    by_contra hlt; have ⟨x, ῧ⟩:=Ὂ.mp (show #((I ∩ U) ∪ (M ∩ U)) = 1 by have := ώ ᾶ; omega)
    have 𝒜 : x ∈ U := by rcases ὶ (𝕚 ῧ ▸ Ἧ x) with h | h <;> exact (ὲ h).2
    apply ý Ᾱ.1 (Ῑ 𝒜) (U := U.erase x) (W := G.verts \ U)
      (ὼ (by have := ὂ 𝒜; omega)) (ὼ (by omega))
      (λ a l => ή ⟨(ὴ l).1, Ῑ (Ἢ l)⟩)
      (λ a l => ή ⟨λ h => (ί l).2 (h ▸ 𝒜), (ί l).1⟩)
      (Ἳ.mpr λ a n 𝓎 => (ί 𝓎).2 (Ἢ n))
    · ext a; simp only [ἴ, ἱ, ἵ]; constructor
      · rintro (⟨𝓁, Έ⟩ | ⟨𝓃, Έ⟩) <;> [exact ⟨𝓁, Ῑ Έ⟩; exact ⟨λ h => Έ (h ▸ 𝒜), 𝓃⟩]
      · rintro ⟨𝓁, 𝓃⟩; by_cases Έ : a ∈ U <;> [exact Ἑ ⟨𝓁, Έ⟩; exact Ἒ ⟨𝓃, Έ⟩]
    · intro e ᾅ ⟨⟨a, l⟩, ⟨b, ᾀ⟩⟩
      rw [Ἦ, ἱ] at l; rw [Ἦ] at ᾀ
      have ᾎ : e ∈ edgeCut G U := Ὦ ⟨ᾅ, ⟨a, έ ⟨l.1, l.2.2⟩⟩, ⟨b, έ ᾀ⟩⟩
      rw [ῠ, Ἥ, ἰ] at ᾎ
      have ῡ : a ∈ (I ∩ U) ∪ (M ∩ U) := by
        rcases ᾎ with rfl | rfl <;> [exact ἲ _ (έ ⟨l.1, l.2.2⟩); exact ἳ _ (έ ⟨l.1, l.2.2⟩)]
      rw [ῧ, ἰ] at ῡ; exact l.2.1 ῡ
  have ᾼ : ∀ s:Ζ, s ⊆ G.verts → 2 ≤ #s → 2 ≤ #(G.verts \ s) → edgeCut G s = {I, M} →
      (∀ c : ℕ → Fin 2, ŭ (þ G s) 2 c → ∀ a ∈ (I ∩ s) ∪ (M ∩ s), ∀ b ∈ (I ∩ s) ∪ (M ∩ s), c a = c b) →
      (∀ c : ℕ → Fin 2, ŭ (þ G (G.verts \ s)) 2 c →
        (∀ a ∈ I ∩ (G.verts \ s), ∀ b ∈ I ∩ (G.verts \ s), c a = c b) ∧
        (∀ a ∈ M ∩ (G.verts \ s), ∀ b ∈ M ∩ (G.verts \ s), c a = c b) ∧
        (∀ a ∈ I ∩ (G.verts \ s), ∀ b ∈ M ∩ (G.verts \ s), c a ≠ c b)) →
      ∃ ᾈ R:ū, ų ᾈ ∧ ų R ∧ #ᾈ.verts < #G.verts ∧ #R.verts < #G.verts ∧ ź ᾈ R G := by
    intro s q 𝓕 𝓙 u ᾞ ᾏ
    let Y' := G.verts \ s; let 𝓔 := I ∩ s; let 𝓤 := M ∩ s; let Ὲ := I ∩ Y'; let ῌ := M ∩ Y'; let t := 𝓔 ∪ 𝓤
    have ᾛ : 𝓔.Nonempty := (Ὥ (𝕚 u ▸ Ὣ)).2.1
    have Ὰ : 𝓤.Nonempty := (Ὥ (𝕚 u ▸ Ὢ)).2.1
    have P : Ὲ.Nonempty := (Ὥ (𝕚 u ▸ Ὣ)).2.2
    have ᾁ : ῌ.Nonempty := (Ὥ (𝕚 u ▸ Ὢ)).2.2
    have ᾥ := ᾯ s q 𝓕 𝓙 u
    have V : t ⊆ s := Ὑ Ἵ Ἵ
    have ᾚ : Ů (þ G s) 2 := Ᾱ.1.2 _ (ÿ q (ὼ (by omega)))
    have ᾊ : Ů (þ G Y') 2 := Ᾱ.1.2 _ (ÿ ὗ (by rw [Ἷ q]; exact ὼ (by omega)))
    have ᾐ : t ∉ G.edges.filter (· ⊆ s) := λ 𝓣 => by
      have ⟨c, ᾆ⟩:=ᾚ; have ⟨a, l, b, ᾀ, ᾑ⟩:=ᾆ t 𝓣; exact ᾑ (ᾞ c ᾆ a l b ᾀ)
    have ῗ : Disjoint Ὲ ῌ := by
      have ⟨c, ᾆ⟩:=ᾊ; rw [Ἳ]; intro a w n; exact (ᾏ c ᾆ).2.2 a w a n rfl
    have ῖ : Ὲ ≠ ῌ := λ ᾇ => by rcases P with ⟨a, l⟩; exact ύ ῗ l (ᾇ ▸ l)
    let v := G.verts.sup id + 1
    have ᾪ : v ∉ G.verts := λ 𝔇 => by have := le_sup (f := id) 𝔇; dsimp [id, v] at this ⊢; omega
    have hv_notY' : v ∉ Y' := λ h => ᾪ (ὗ h)
    have N : v ∉ Ὲ := λ h => hv_notY' (Ἵ h)
    have O : v ∉ ῌ := λ h => hv_notY' (Ἵ h)
    let ᾈ : ū := ⟨s, insert t (G.edges.filter (· ⊆ s)),
      λ e ᾅ => by rcases ά ᾅ with rfl | 𝒻 <;> [exact V; exact (Ὥ 𝒻).2],
      λ e ᾅ => by rcases ά ᾅ with rfl | 𝒻 <;> [exact ᾥ; exact (𝕙 G) e (Ὥ 𝒻).1]⟩
    let R : ū := ⟨insert v Y', insert (insert v Ὲ) (insert (insert v ῌ) (G.edges.filter (· ⊆ Y'))),
      λ e ᾅ => by
        rcases ά ᾅ with rfl | 𝓂
        · exact insert_subset_insert v Ἵ
        · rcases ά 𝓂 with rfl | 𝒽
          · exact insert_subset_insert v Ἵ
          · exact (Ὥ 𝒽).2.trans (subset_insert v Y'),
      λ e ᾅ => by
        rcases ά ᾅ with rfl | 𝓂
        · rw [ὁ N]; have := ώ P; omega
        · rcases ά 𝓂 with rfl | 𝒽
          · rw [ὁ O]; have := ώ ᾁ; omega
          · exact (𝕙 G) e (Ὥ 𝒽).1⟩
    let ᾒ : Fin 2 → Ζ := λ i => if i = 0 then Ὲ else ῌ
    let m : Fin 2 → Ζ := λ i => if i = 0 then 𝓔 else 𝓤
    have ᾋ : ∀ f ∈ G.edges, (f ∩ s) ∪ (f ∩ Y') = f := λ f 𝓯 => by
      ext a; simp only [Y', ἴ, Ἦ, ἵ]; constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro l; by_cases 𝓦 : a ∈ s <;> [exact Ἑ ⟨l, 𝓦⟩; exact Ἒ ⟨l, 𝕘 G f 𝓯 l, 𝓦⟩]
    have ᾍ : Ÿ 2 ᾈ R G t v ᾒ m := by
      refine ⟨ἠ, Ἳ.mpr λ a n 𝓎 => by rcases ά 𝓎 with rfl | ᾭ <;> [exact ᾪ (q n); exact (ί ᾭ).2 n],
        Ὣ, Ὣ,
        λ i j 𝓉 => by fin_cases i <;> fin_cases j <;> simp [ᾒ] at 𝓉 ⊢ <;> [exact (ῖ 𝓉).elim; exact (ῖ 𝓉.symm).elim],
        λ i => by fin_cases i <;> simp [ᾒ, N, O, P, ᾁ], ?_,
        λ i => by fin_cases i <;> simp [m, t, ᾛ, Ὰ, subset_union_left, subset_union_right],
        by simp [Fin.univ_succ, m, t],
        by simp [ᾈ, R, ὕ hv_notY']; exact (union_sdiff_of_subset q).symm, ?_⟩
      · ext f; simp only [R, ἧ, Ἥ, Ἡ, ἷ, true_and]; constructor
        · rintro ⟨rfl | rfl | D, ῇ⟩ <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ἢ (D.2 ῇ) hv_notY']
        · rintro ⟨i, rfl⟩; fin_cases i <;> [exact ⟨Ἑ rfl, Ὣ⟩; exact ⟨Ἒ (Ἑ rfl), Ὣ⟩]
      · have 𝓀:=ὕ ᾐ
        have 𝒾 : R.edges.filter (λ f => v ∉ f) = G.edges.filter (· ⊆ Y') := by
          ext f; simp only [R, ἧ, Ἥ]; constructor
          · rintro ⟨rfl | rfl | D, ῇ⟩ <;> [exact (ῇ (Ὣ)).elim; exact (ῇ (Ὣ)).elim; exact D]
          · intro D; exact ⟨Ἒ (Ἒ D), λ ῇ => hv_notY' (D.2 ῇ)⟩
        rw [𝓀, 𝒾]; ext f; simp only [ἴ, ἧ, Ἡ, ἷ, true_and]; constructor
        · intro F; by_cases ᾠ : f ⊆ s
          · exact Ἑ (Ἑ ⟨F, ᾠ⟩)
          · by_cases ῴ : f ⊆ Y'
            · exact Ἑ (Ἒ ⟨F, ῴ⟩)
            · right; have K := o s f q F ᾠ ῴ; rw [u, Ἥ, ἰ] at K
              rcases K with rfl | rfl <;> [exact ⟨0, by simp [m, ᾒ, 𝓔, Ὲ, ᾋ f F]⟩; exact ⟨1, by simp [m, ᾒ, 𝓤, ῌ, ᾋ f F]⟩]
        · rintro ((⟨F, _⟩ | ⟨F, _⟩) | ⟨i, rfl⟩)
          · exact F
          · exact F
          · fin_cases i <;> [change 𝓔 ∪ Ὲ ∈ G.edges; change 𝓤 ∪ ῌ ∈ G.edges] <;> [rw [ᾋ I ᾣ]; rw [ᾋ M ᾱ]] <;> assumption
    have ᾧ : ¬ Ů ᾈ 2 := by
      rintro ⟨c, ᾆ⟩; have ⟨a, l, b, ᾀ, ᾑ⟩:=ᾆ t (Ὣ)
      exact ᾑ (ᾞ c (λ e ᾅ => ᾆ e (Ἣ ᾅ)) a l b ᾀ)
    have ᾮ : ¬ Ů R 2 := by
      rintro ⟨c, ᾆ⟩
      have ⟨S, T, Ῥ⟩:=ᾏ c (λ e ᾅ => ᾆ e (Ἣ (Ἣ ᾅ)))
      have ῥ : ∀ A:Ζ, (∀ a ∈ A, ∀ b ∈ A, c a = c b) → insert v A ∈ R.edges → ∃ a ∈ A, c a ≠ c v := λ A 𝔏 𝔎 => by
        have ⟨x, ᾃ, y, ᾰ, Q⟩:=ᾆ _ 𝔎
        rcases ά ᾃ with rfl | 𝓒 <;> rcases ά ᾰ with rfl | 𝓝
        · exact (Q rfl).elim
        · exact ⟨y, 𝓝, Q.symm⟩
        · exact ⟨x, 𝓒, Q⟩
        · exact (Q (𝔏 x 𝓒 y 𝓝)).elim
      have ⟨ῐ, w, 𝓜⟩:=ῥ Ὲ S (Ὣ)
      have ⟨ῑ, n, 𝓓⟩:=ῥ ῌ T (Ἣ (Ὣ))
      exact Ῥ ῐ w ῑ n ((by decide : ∀ a b d : Fin 2, a ≠ d → b ≠ d → a = b) _ _ _ 𝓜 𝓓)
    have ᾦ : ∀ x ∈ ᾈ.verts, ∃ f ∈ ᾈ.edges, x ∈ f := λ x ᾃ => by
      have ⟨f, F, Ό⟩:=Æ Ᾱ.1 (q ᾃ)
      by_cases ᾨ : f ⊆ s
      · exact ⟨f, Ἣ (Ὦ ⟨F, ᾨ⟩), Ό⟩
      · have K:=o s f q F ᾨ λ h => (ί (h Ό)).2 ᾃ
        rw [u, Ἥ, ἰ] at K; refine ⟨t, Ὣ, ?_⟩
        rcases K with rfl | rfl <;> [exact ἲ _ (έ ⟨Ό, ᾃ⟩); exact ἳ _ (έ ⟨Ό, ᾃ⟩)]
    have ᾤ : ∀ y ∈ R.verts, ∃ f ∈ R.edges, y ∈ f := λ y ᾰ => by
      rcases ά ᾰ with rfl | ᾴ
      · exact ⟨insert v Ὲ, Ὣ, Ὣ⟩
      · have ⟨f, F, Ὼ⟩:=Æ Ᾱ.1 (ὗ ᾴ)
        by_cases D : f ⊆ Y'
        · exact ⟨f, Ἣ (Ἣ (Ὦ ⟨F, D⟩)), Ὼ⟩
        · have K:=o s f q F (λ h => (ί ᾴ).2 (h Ὼ)) D
          rw [u, Ἥ, ἰ] at K
          rcases K with rfl | rfl
          · exact ⟨insert v Ὲ, Ὣ, Ἣ (έ ⟨Ὼ, ᾴ⟩)⟩
          · exact ⟨insert v ῌ, Ἣ (Ὣ), Ἣ (έ ⟨Ὼ, ᾴ⟩)⟩
    have ᾌ : ∀ (c : ℕ → Fin 2) (f : Ζ) (ᾲ : ℕ), f ∈ G.edges → (∀ x ∈ f ∩ s, c x = c ᾲ) →
        (∃ x ∈ f, ∃ y ∈ f, c x ≠ c y) → ∃ a ∈ f ∩ Y', c a ≠ c ᾲ := by
      intro c f ᾲ F ᾉ ⟨x, ᾃ, y, ᾰ, Q⟩
      by_cases 𝓅 : c x = c ᾲ
      · have 𝓥 : c y ≠ c ᾲ := λ h => Q (𝓅.trans h.symm)
        exact ⟨y, έ ⟨ᾰ, ὸ ⟨𝕘 G f F ᾰ, λ 𝓹 => 𝓥 (ᾉ y (έ ⟨ᾰ, 𝓹⟩))⟩⟩, 𝓥⟩
      · exact ⟨x, έ ⟨ᾃ, ὸ ⟨𝕘 G f F ᾃ, λ 𝓽 => 𝓅 (ᾉ x (έ ⟨ᾃ, 𝓽⟩))⟩⟩, 𝓅⟩
    have ᾔ : ∀ {e f : Ζ}, e ∈ G.edges → e ⊆ s → f ⊆ Y' → e ≠ f := λ {e} _ heG heX D ᾇ => by
      subst ᾇ; have ⟨z, 𝓐⟩:=ὼ (by have := 𝕙 G e heG; omega : 0 < #e)
      exact (ί (D 𝓐)).2 (heX 𝓐)
    have ᾖ : ű ᾈ 2 := Å ᾧ ᾦ λ f 𝓞 => by
      rcases ά 𝓞 with rfl | ᾨ
      · have ⟨c, ᾆ⟩:=ᾚ; exact ⟨c, λ g ᾡ => ᾆ g (by simpa [þ, delEdge, ᾈ, ὕ ᾐ] using ᾡ)⟩
      · have ⟨c, ᾆ⟩:=Ä Ᾱ.1 (Ὥ ᾨ).1
        refine ⟨c, λ g ᾡ => ?_⟩; have 𝓋 := (ὴ ᾡ).1; have 𝓷 := Ἢ ᾡ
        rcases ά 𝓷 with rfl | 𝓴
        · by_contra ᾉ; push Not at ᾉ
          have ᾄ : ŭ (þ G Y') 2 c := λ e ᾅ =>
            ᾆ e (ή ⟨(ᾔ (Ὥ ᾨ).1 (Ὥ ᾨ).2 (Ὥ ᾅ).2).symm, (Ὥ ᾅ).1⟩)
          have ⟨_, _, Ῥ⟩:=ᾏ c ᾄ; have ⟨ᾲ, ᾳ⟩:=ᾛ
          have ᾝ : I ≠ f := λ ᾇ => by rcases P with ⟨a, l⟩; exact (ί (ὲ l).2).2 ((Ὥ ᾨ).2 (ᾇ ▸ (ὲ l).1))
          have ᾟ : M ≠ f := λ ᾇ => by rcases ᾁ with ⟨a, l⟩; exact (ί (ὲ l).2).2 ((Ὥ ᾨ).2 (ᾇ ▸ (ὲ l).1))
          have ⟨ῐ, w, ῶ⟩:=ᾌ c I ᾲ ᾣ (λ x ᾃ => ᾉ x (ἲ _ ᾃ) ᾲ (ἲ _ ᾳ)) (ᾆ I (ή ⟨ᾝ, ᾣ⟩))
          have ⟨ῑ, n, Ῡ⟩:=ᾌ c M ᾲ ᾱ (λ x ᾃ => ᾉ x (ἳ _ ᾃ) ᾲ (ἲ _ ᾳ)) (ᾆ M (ή ⟨ᾟ, ᾱ⟩))
          exact Ῥ ῐ w ῑ n ((by decide : ∀ a b d : Fin 2, a ≠ d → b ≠ d → a = b) _ _ _ ῶ Ῡ)
        · exact ᾆ g (ή ⟨𝓋, (Ὥ 𝓴).1⟩)
    have ᾗ : ű R 2 := Å ᾮ ᾤ λ f 𝓟 => by
      have ῄ : ∀ (𝒱 : ℕ → Fin 2) (A B : Ζ) (a : ℕ), ŭ (þ G Y') 2 𝒱 →
          a ∈ B → v ∉ B → (∀ g ∈ R.edges.erase (insert v A), g = insert v B ∨ g ∈ G.edges.filter (· ⊆ Y')) →
          ∀ 𝓰 : Fin 2, 𝒱 a ≠ 𝓰 → Ů (delEdge R (insert v A)) 2 := by
        intro 𝔉 A B a 𝓮 𝓛 𝓸 Ώ 𝓰 ᾶ
        refine ⟨λ z => if z = v then 𝓰 else 𝔉 z, λ g ᾡ => ?_⟩
        rcases Ώ g ᾡ with rfl | Ᾰ
        · exact ⟨v, Ὣ, a, Ἣ 𝓛, by simp [show a ≠ v from λ h => 𝓸 (h ▸ 𝓛), ᾶ.symm]⟩
        · have ⟨x, ᾃ, y, ᾰ, Q⟩:=𝓮 g Ᾰ
          exact ⟨x, ᾃ, y, ᾰ, by simp [show x ≠ v from λ h => hv_notY' (h ▸ (Ὥ Ᾰ).2 ᾃ), show y ≠ v from λ h => hv_notY' (h ▸ (Ὥ Ᾰ).2 ᾰ), Q]⟩
      rcases ά 𝓟 with rfl | Ὶ
      · have ⟨c, ᾆ⟩:=ᾊ; have ⟨ῐ, w⟩:=P; have ⟨ῑ, n⟩:=ᾁ
        exact ῄ c Ὲ ῌ ῑ ᾆ n O (λ g ᾡ => by
          rcases ά (Ἢ ᾡ) with rfl | 𝓌
          · exact ((ὴ ᾡ).1 rfl).elim
          · exact ά 𝓌) (c ῐ) ((ᾏ c ᾆ).2.2 ῐ w ῑ n).symm
      · rcases ά Ὶ with rfl | D
        · have ⟨c, ᾆ⟩:=ᾊ; have ⟨ῐ, w⟩:=P; have ⟨ῑ, n⟩:=ᾁ
          exact ῄ c ῌ Ὲ ῐ ᾆ w N (λ g ᾡ => by
            rcases ά (Ἢ ᾡ) with rfl | 𝓌
            · exact Ἑ rfl
            · rcases ά 𝓌 with rfl | 𝔊
              · exact ((ὴ ᾡ).1 rfl).elim
              · exact Ἒ 𝔊) (c ῑ) ((ᾏ c ᾆ).2.2 ῐ w ῑ n)
        · have ⟨c, ᾆ⟩:=Ä Ᾱ.1 (Ὥ D).1
          have ᾂ : ŭ (þ G s) 2 c := λ e ᾅ =>
            ᾆ e (ή ⟨ᾔ (Ὥ ᾅ).1 (Ὥ ᾅ).2 (Ὥ D).2, (Ὥ ᾅ).1⟩)
          have ⟨ᾲ, ᾳ⟩:=ᾛ; refine ⟨λ z => if z = v then c ᾲ else c z, λ g ᾡ => ?_⟩
          have 𝓋 := (ὴ ᾡ).1; have 𝓺 := Ἢ ᾡ
          rcases ά 𝓺 with rfl | 𝓠
          · have ᾝ : I ≠ f := λ ᾇ => (ί ((Ὥ D).2 (ᾇ ▸ (ὲ ᾳ).1))).2 (ὲ ᾳ).2
            have ⟨ῐ, w, ῶ⟩:=ᾌ c I ᾲ ᾣ (λ x ᾃ => ᾞ c ᾂ x (ἲ _ ᾃ) ᾲ (ἲ _ ᾳ)) (ᾆ I (ή ⟨ᾝ, ᾣ⟩))
            exact ⟨v, Ὣ, ῐ, Ἣ w, by simp [show ῐ ≠ v from λ h => N (h ▸ w), ῶ.symm]⟩
          · rcases ά 𝓠 with rfl | Ᾰ
            · have ᾟ : M ≠ f := λ ᾇ => by rcases Ὰ with ⟨𝔐, 𝓢⟩; exact (ί ((Ὥ D).2 (ᾇ ▸ (ὲ 𝓢).1))).2 (ὲ 𝓢).2
              have ⟨ῑ, n, Ῡ⟩:=ᾌ c M ᾲ ᾱ (λ x ᾃ => ᾞ c ᾂ x (ἳ _ ᾃ) ᾲ (ἲ _ ᾳ)) (ᾆ M (ή ⟨ᾟ, ᾱ⟩))
              exact ⟨v, Ὣ, ῑ, Ἣ n, by simp [show ῑ ≠ v from λ h => O (h ▸ n), Ῡ.symm]⟩
            · have ⟨x, ᾃ, y, ᾰ, Q⟩:=ᾆ g (ή ⟨𝓋, (Ὥ Ᾰ).1⟩)
              exact ⟨x, ᾃ, y, ᾰ, by simp [show x ≠ v from λ h => hv_notY' (h ▸ (Ὥ Ᾰ).2 ᾃ), show y ≠ v from λ h => hv_notY' (h ▸ (Ὥ Ᾰ).2 ᾰ), Q]⟩
    have ΐ : Ų ᾈ 2 := λ x ᾃ y ᾰ Q => by
      have ⟨Z, 𝓈, 𝒢, 𝒥, ῲ⟩:=Ᾱ.2 x (q ᾃ) y (q ᾰ) Q
      let U := Z ∩ s; have 𝓬 : U ⊆ ᾈ.verts := Ἵ
      have 𝔈 := (Û ᾖ ᾗ ᾍ 𝓬).1 Z 𝓈 rfl
      have 𝒸 := Ü ᾈ (U := U) (Ὣ)
      have 𝒯 : ∀ W:Ζ, #(univ.filter (λ i : Fin 2 => m i ⊆ W)) ≤ 2 :=
        λ W => by have := ὐ (univ : Η (Fin 2)) (λ i => m i ⊆ W); simpa using this
      have ᾘ : ∀ W:Ζ, 2 ≤ #(univ.filter (λ i : Fin 2 => m i ⊆ W)) → t ⊆ W := λ W 𝓇 => by
        have 𝒳 := ὢ (Ὓ (λ i : Fin 2 => m i ⊆ W) univ) (by simpa using 𝓇)
        have 𝒷 : (0 : Fin 2) ∈ univ.filter (λ i : Fin 2 => m i ⊆ W) := 𝕚 𝒳 ▸ ἷ (0 : Fin 2)
        have ᾠ : (1 : Fin 2) ∈ univ.filter (λ i : Fin 2 => m i ⊆ W) := 𝕚 𝒳 ▸ ἷ (1 : Fin 2)
        exact Ὑ (by simpa [m] using (Ὥ 𝒷).2) (by simpa [m] using (Ὥ ᾠ).2)
      have Ή : #(edgeCut ᾈ U) ≤ 2 := by
        have 𝓵 := 𝒯 U; have 𝓾 := 𝒯 (ᾈ.verts \ U)
        by_cases ῼ : Ŵ ᾈ.verts U t
        · rw [if_pos ῼ] at 𝒸
          have 𝓶 : #(univ.filter (λ i : Fin 2 => m i ⊆ U)) < 2 := by
            by_contra 𝓇; exact (Ý V).mpr (Ἑ (ᾘ U (by omega))) ῼ
          have 𝓳 : #(univ.filter (λ i : Fin 2 => m i ⊆ ᾈ.verts \ U)) < 2 := by
            by_contra 𝓇; exact (Ý V).mpr (Ἒ (ᾘ (ᾈ.verts \ U) (by omega))) ῼ
          omega
        · rw [if_neg ῼ, add_zero] at 𝒸; omega
      exact ⟨U, 𝓬, έ ⟨𝒢, ᾃ⟩, λ 𝔂 => 𝒥 (ὲ 𝔂).1, Ή⟩
    have ῢ : Ų R 2 := by
      have ῂ : #(edgeCut R {v}) ≤ 2 := Ἔ (Ὀ λ f 𝓯 => by
        have ⟨𝔁, ⟨z, 𝓐⟩, _⟩:=Ὥ 𝓯; rw [Ἦ, ἰ] at 𝓐
        rcases ά 𝔁 with rfl | Ὶ
        · exact Ὣ
        · rcases ά Ὶ with rfl | D
          · exact Ὢ
          · exact ἢ ((Ὥ D).2 (𝓐.2 ▸ 𝓐.1)) hv_notY') ὧ
      intro x ᾃ y ᾰ Q; rcases ά ᾃ with rfl | Ῠ
      · exact ⟨{v}, singleton_subset_iff.mpr (Ὣ), Ἧ v, by simp [ἡ Q], ῂ⟩
      · rcases ά ᾰ with rfl | ᾴ
        · refine ⟨R.verts \ {v}, ὗ, ὸ ⟨Ἣ Ῠ, by simp [Q]⟩, λ h => (ί h).2 (Ἧ v), ?_⟩
          rw [Ì R (singleton_subset_iff.mpr (Ὣ))]; exact ῂ
        · have ⟨Z, 𝓈, 𝒢, 𝒥, ῲ⟩:=Ᾱ.2 x (ὗ Ῠ) y (ὗ ᾴ) Q
          let W := Z ∩ Y'; have 𝒬 : W ⊆ Y' := Ἵ
          have 𝓊 : W ⊆ R.verts.erase v := by simpa [R, ὕ hv_notY'] using 𝒬
          have 𝓡 : ∀ U ⊆ G.verts, Ο U → (G.verts \ U).Nonempty → #(edgeCut G Y') ≤ #(edgeCut G U) := λ U Ῑ 𝓬 𝓼 => by
            rw [Ì G q, u, Ὁ 𝓨]; exact Ê (by omega) Ᾱ.1 Ῑ 𝓬 𝓼
          have 𝒮 := Î ὗ (ὼ (by dsimp [Y']; omega : 0 < Y'.card))
            (by rw [Ἷ q]; exact ὼ (by omega : 0 < #s)) 𝓡 𝒬 𝓈 rfl
          rcases min_le_iff.mp (Ἔ 𝒮 ῲ) with ᾠ | ῴ
          · refine ⟨W, 𝒬.trans (subset_insert v Y'), έ ⟨𝒢, Ῠ⟩, λ 𝓍 => 𝒥 (ὲ 𝓍).1, ?_⟩
            rw [← Þ ᾍ 𝓊]; exact ᾠ
          · let 𝓪 := Y' \ W
            have ῆ : 𝓪 ⊆ R.verts.erase v := by rw [show R.verts.erase v = Y' from ὕ hv_notY']; exact ὗ
            have 𝒿 : G.verts \ (W ∪ (G.verts \ Y')) = 𝓪 := by
              ext a; simp only [𝓪, ἵ, ἴ]; constructor
              · rintro ⟨𝓲, 𝒹⟩; exact ⟨by by_contra ᾭ; exact 𝒹 (Ἒ ⟨𝓲, ᾭ⟩), λ 𝓏 => 𝒹 (Ἑ 𝓏)⟩
              · rintro ⟨ᾭ, 𝓏⟩; exact ⟨ὗ ᾭ, by rintro (h | ⟨_, h⟩) <;> [exact 𝓏 h; exact h ᾭ]⟩
            refine ⟨R.verts \ 𝓪, ὗ, ὸ ⟨Ἣ Ῠ, λ h => (ί h).2 (έ ⟨𝒢, Ῠ⟩)⟩,
              λ h => (ί h).2 (ὸ ⟨ᾴ, λ 𝓍 => 𝒥 (ὲ 𝓍).1⟩), ?_⟩
            rw [Ì R (ῆ.trans (ὖ _ _)), ← Þ ᾍ ῆ, ← 𝒿,
              Ì G (Ὑ (𝒬.trans ὗ) ὗ)]; exact ῴ
    have ᾩ : ų ᾈ := ⟨ᾖ, ΐ⟩; have ᾢ : ų R := ⟨ᾗ, ῢ⟩
    have 𝓫 := card_sdiff_add_card_eq_card q
    exact ⟨ᾈ, R, ᾩ, ᾢ, by dsimp [ᾈ]; omega,
      by dsimp [R]; rw [ὁ hv_notY']; dsimp [Y']; omega,
      t, v, ᾒ, m, ᾍ, (ß ᾩ ᾢ ᾍ).mp Ᾱ⟩
  have ᾷ : ∀ a b : Fin 2, ∃ σ : ἐ (Fin 2), σ a ≠ b := λ a b =>
    ⟨if a = b then Ἇ 0 1 else Equiv.refl _, by split_ifs with h <;> [rw [h]; exact h]; fin_cases b <;> decide⟩
  have ᾜ : ∀ C E:ℕ → Fin 2, ŭ (þ G X) 2 C → ŭ (þ G Y) 2 E →
      (∀ a ∈ I ∩ X, ∀ b ∈ I ∩ X, C a = C b) ∧ (∀ a ∈ M ∩ X, ∀ b ∈ M ∩ X, C a = C b) ∧
      (∀ a ∈ I ∩ Y, ∀ b ∈ I ∩ Y, E a = E b) ∧ (∀ a ∈ M ∩ Y, ∀ b ∈ M ∩ Y, E a = E b) := by
    intro C E ᾂ ᾄ
    have ᾠ : ∀ f g:Ζ, ({f, g} : Ε) = {I, M} → f ∈ edgeCut G X → g ∈ edgeCut G X →
        (∀ a ∈ f ∩ X, ∀ b ∈ f ∩ X, C a = C b) ∧ (∀ a ∈ f ∩ Y, ∀ b ∈ f ∩ Y, E a = E b) := by
      intro f g 𝒞 _ ᾡ
      have ⟨𝓭, 𝒩⟩:=(Ὥ ᾡ).2.1; have ⟨𝓩, 𝒟⟩:=(Ὥ ᾡ).2.2
      have 𝒰 : ∀ 𝒵 𝒶:ℕ → Fin 2, ŭ (þ G X) 2 𝒵 → ŭ (þ G Y) 2 𝒶 →
          (∃ a ∈ f, ∃ b ∈ f, (if a ∈ X then 𝒵 a else 𝒶 a) ≠ (if b ∈ X then 𝒵 b else 𝒶 b)) →
          (∃ a ∈ g, ∃ b ∈ g, (if a ∈ X then 𝒵 a else 𝒶 a) ≠ (if b ∈ X then 𝒵 b else 𝒶 b)) → False := λ 𝒵 𝒶 𝓚 𝓖 𝓘 𝓗 => by
        have Ῥ : f = I ∧ g = M ∨ f = M ∧ g = I := by
          have hf' : f ∈ {I, M} := 𝒞 ▸ Ὣ
          have hg' : g ∈ {I, M} := 𝒞 ▸ Ὢ
          have hf0' : I ∈ {f, g} := 𝕚 𝒞 ▸ Ὣ
          have hf1' : M ∈ {f, g} := 𝕚 𝒞 ▸ Ὢ
          simp only [Ἥ, ἰ] at hf' hg' hf0' hf1'
          rcases hf' with rfl | rfl <;> rcases hg' with rfl | rfl <;> tauto
        rcases Ῥ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact r 𝒵 𝒶 𝓚 𝓖 ⟨𝓘, 𝓗⟩; exact r 𝒵 𝒶 𝓚 𝓖 ⟨𝓗, 𝓘⟩]
      constructor
      · by_contra h; push Not at h; have ⟨a, l, b, ᾀ, ᾑ⟩:=h
        have ⟨σ, 𝓱⟩:=ᾷ (E 𝓩) (C 𝓭)
        exact 𝒰 C (σ ∘ E) ᾂ ((Â σ).mpr ᾄ)
          ⟨a, (ὲ l).1, b, (ὲ ᾀ).1, by simp [(ὲ l).2, (ὲ ᾀ).2, ᾑ]⟩
          ⟨𝓭, (ὲ 𝒩).1, 𝓩, (ὲ 𝒟).1, by simp [(ὲ 𝒩).2, (ί (ὲ 𝒟).2).2, 𝓱.symm]⟩
      · by_contra h; push Not at h; have ⟨a, l, b, ᾀ, ᾑ⟩:=h
        have ⟨σ, 𝓱⟩:=ᾷ (C 𝓭) (E 𝓩)
        exact 𝒰 (σ ∘ C) E ((Â σ).mpr ᾂ) ᾄ
          ⟨a, (ὲ l).1, b, (ὲ ᾀ).1, by simp [(ί (ὲ l).2).2, (ί (ὲ ᾀ).2).2, ᾑ]⟩
          ⟨𝓭, (ὲ 𝒩).1, 𝓩, (ὲ 𝒟).1, by simp [(ὲ 𝒩).2, (ί (ὲ 𝒟).2).2, 𝓱]⟩
    have 𝔃 := ᾠ I M rfl L H
    have 𝔄 := ᾠ M I (by ext x; simp [or_comm]) H L
    exact ⟨𝔃.1, 𝔄.1, 𝔃.2, 𝔄.2⟩
  have ⟨𝒪, Ὸ⟩:=(Ὥ L).2.1; have ⟨𝒲, ΰ⟩:=(Ὥ H).2.1
  have ⟨𝒦, ῒ⟩:=(Ὥ L).2.2; have ⟨𝒴, ῤ⟩:=(Ὥ H).2.2
  have k : ∀ C E : ℕ → Fin 2, ŭ (þ G X) 2 C → ŭ (þ G Y) 2 E → (C 𝒪 = C 𝒲 ↔ E 𝒦 ≠ E 𝒴) := by
    intro C E ᾂ ᾄ
    have ῷ : ∀ (σ : ἐ (Fin 2)), σ (E 𝒦) ≠ C 𝒪 → σ (E 𝒴) ≠ C 𝒲 → False := λ σ 𝒷 ᾠ =>
      r C (σ ∘ E) ᾂ ((Â σ).mpr ᾄ)
        ⟨⟨𝒪, (ὲ Ὸ).1, 𝒦, (ὲ ῒ).1, by simp [(ὲ Ὸ).2, (ί (ὲ ῒ).2).2, 𝒷.symm]⟩,
         ⟨𝒲, (ὲ ΰ).1, 𝒴, (ὲ ῤ).1, by simp [(ὲ ΰ).2, (ί (ὲ ῤ).2).2, ᾠ.symm]⟩⟩
    have ⟨σ, 𝒷⟩:=ᾷ (E 𝒦) (C 𝒪)
    constructor
    · intro Ά ᾕ; exact ῷ σ 𝒷 (by rw [← ᾕ, ← Ά]; exact 𝒷)
    · intro Ῐ; by_contra Ύ
      exact ῷ σ 𝒷 ((by decide : ∀ a b c d : Fin 2, a ≠ b → c ≠ d → a ≠ c → b ≠ d) _ _ _ _ (λ h => Ῐ (σ.injective h)) Ύ 𝒷)
  have ⟨ᾬ, ᾓ⟩:=ῳ; have ⟨ᾫ, ᾙ⟩:=Ὺ
  by_cases ῃ : ᾬ 𝒪 = ᾬ 𝒲
  · apply ᾼ X Ὴ 𝓑 𝓧 J
    · intro C ᾂ a l b ᾀ
      have ⟨S, T, _, _⟩:=ᾜ C ᾫ ᾂ ᾙ
      have Ά := (k C ᾫ ᾂ ᾙ).mpr ((k ᾬ ᾫ ᾓ ᾙ).mp ῃ)
      rcases ὶ l with w | n <;> rcases ὶ ᾀ with Ί | ῦ
      · exact S a w b Ί
      · exact (S a w 𝒪 Ὸ).trans (Ά.trans (T 𝒲 ΰ b ῦ))
      · exact (T a n 𝒲 ΰ).trans (Ά.symm.trans (S 𝒪 Ὸ b Ί))
      · exact T a n b ῦ
    · intro E ᾄ
      have ⟨_, _, S, T⟩:=ᾜ ᾬ E ᾓ ᾄ
      have Ῐ := (k ᾬ E ᾓ ᾄ).mp ῃ
      exact ⟨S, T, λ a l b ᾀ => by rw [S a l 𝒦 ῒ, T b ᾀ 𝒴 ῤ]; exact Ῐ⟩
  · have p : G.verts \ Y = X := Ἷ Ὴ
    apply ᾼ Y ὗ 𝓧 (by rw [p]; exact 𝓑) (by rw [Ì G Ὴ]; exact J)
    · intro E ᾄ a l b ᾀ
      have ⟨_, _, S, T⟩:=ᾜ ᾬ E ᾓ ᾄ
      have ᾕ : E 𝒦 = E 𝒴 := by by_contra ᾶ; exact ῃ ((k ᾬ E ᾓ ᾄ).mpr ᾶ)
      rcases ὶ l with w | n <;> rcases ὶ ᾀ with Ί | ῦ
      · exact S a w b Ί
      · exact (S a w 𝒦 ῒ).trans (ᾕ.trans (T 𝒴 ῤ b ῦ))
      · exact (T a n 𝒴 ῤ).trans (ᾕ.symm.trans (S 𝒦 ῒ b Ί))
      · exact T a n b ῦ
    · intro C ᾂ
      have hcX' : ŭ (þ G X) 2 C := by simpa only [p] using ᾂ
      have ⟨S, T, _, _⟩:=ᾜ C ᾫ hcX' ᾙ
      have ᾕ : ᾫ 𝒦 = ᾫ 𝒴 := by by_contra ᾶ; exact ῃ ((k ᾬ ᾫ ᾓ ᾙ).mpr ᾶ)
      have Ύ : C 𝒪 ≠ C 𝒲 := λ ᾇ => (k C ᾫ hcX' ᾙ).mp ᾇ ᾕ
      exact ⟨by simpa only [p] using S, by simpa only [p] using T,
        λ a l b ᾀ => by rw [p] at l ᾀ; rw [S a l 𝒪 Ὸ, T b ᾀ 𝒲 ΰ]; exact Ύ⟩
lemma ā {G : ū} (ᾡ : ű G 2)
    {l : ℕ} (ᾶ : 2 ≤ l) (d : Fin l → Ζ) (p : Fin l → ℕ)
    (n : ∀ i : Fin l,d i∈G.edges)
    (u : Ἆ d)
    (F : Ἆ p)
    (Y : ∀ i : Fin l,vertexDeg G (p i)=2)
    (s : ∀ i : Fin l,p i∈d i∧p i∈d ⟨(i.1+1) % l,ζ _ (by omega)⟩) :
    ŵ G:=by
  classical
  let o : Fin l → Fin l:=λ i=>⟨(i.1+1) % l,ζ _ (by omega)⟩
  let g : Fin l → Fin l:=λ i=>⟨(i.1+l - 1) % l,ζ _ (by omega)⟩
  have t : ∀ i : Fin l,o (g i)=i:=by
    intro i;apply ἣ;dsimp [o,g];have B:=i.2;rw [δ];have Z : i.1+l - 1+1=i.1+l:=by omega
    rw [Z,Ψ,Φ B]
  have w : ∀ i : Fin l,g (o i)=i:=by
    intro i;apply ἣ;dsimp [o,g];have B:=i.2;by_cases h : i.1+1 < l
    · rw [Φ h]
      have : i.1+1+l - 1=i.1+l:=by omega
      rw [this,Ψ,Φ B]
    · have ᾙ : i.1=l - 1:=by omega
      rw [show i.1+1=l by omega,Χ,zero_add,Φ (by omega)];exact ᾙ.symm
  have Q : ∀ i : Fin l,o i≠i:=by
    intro i D;have h:=Ἓ Fin.val D;dsimp [o] at h;have B:=i.2;by_cases ᾂ : i.1+1 < l
    · rw [Φ ᾂ] at h;omega
    · rw [show i.1+1=l by omega,Χ] at h;omega
  have K : ∀ i : Fin l,∀ e∈G.edges,p i∈e → e=d i∨e=d (o i):=by
    intro i e I ᾐ
    have ᾜ : ({d i,d (o i)} : Ε)⊆G.edges.filter (λ f=>p i∈f):=by
      intro f ᾮ;simp only [Ἥ,ἰ] at ᾮ;rcases ᾮ with rfl | rfl
      · exact Ὦ ⟨n i,(s i).1⟩
      · exact Ὦ ⟨n (o i),(s i).2⟩
    have ᾀ : d i≠d (o i):=λ h=>Q i (u h).symm
    have P : #({d i,d (o i)} : Ε) =
        #(G.edges.filter (λ f=>p i∈f)):=by
      rw [Ὁ ᾀ];exact (Y i).symm
    have D:=ὢ ᾜ (Ἕ P.symm);have ᾝ:=D▸Ὦ ⟨I,ᾐ⟩;simpa [Ἥ,ἰ] using ᾝ
  let E : Ε:=𝕡 d
  let H : ū :=
    { verts:=G.verts
      edges:=G.edges \ E
      edge_sub:=λ e I=>𝕘 G e (ί I).1
      edge_card:=λ e I=>𝕙 G e (ί I).1 }
  have W : Ű H G:=by
    refine ⟨⟨ὤ _,ὗ⟩,Ἒ ?_⟩
    intro D;have ᾱ:=𝕚 D▸n ⟨0,by omega⟩
    exact (ί ᾱ).2 (Ἠ d (ἷ _))
  have ⟨ᾒ,ᾠ⟩:=ᾡ.2 H W
  have v : ∀ i : Fin l,∀ e∈H.edges,p i∉e:=by
    intro i e I ᾐ;have ⟨ᾨ,J⟩:=ί I;rcases K i e ᾨ ᾐ with rfl | rfl
    · exact J (Ἠ d (ἷ i))
    · exact J (Ἠ d (ἷ (o i)))
  have ᾢ : l % 2=1:=by
    by_contra hnot
    have ᾟ : l % 2=0:=by omega
    let c : ℕ → Fin 2:=λ x =>
      if T : ∃ i : Fin l,p i=x then ⟨(Classical.choose T).1 % 2,ζ _ (by omega)⟩
      else ᾒ x
    have R : ∀ i : Fin l,c (p i)=⟨i.1 % 2,ζ _ (by omega)⟩:=by
      intro i;have N : ∃ j : Fin l,p j=p i:=⟨i,rfl⟩;simp [c,N,↓reduceDIte];have ᾊ:=F (ἥ N);rw [ᾊ]
    apply ᾡ.1
    refine ⟨c,λ e I => ?_⟩
    by_cases J : e∈E
    · rcases Ὧ J with ⟨i,-,rfl⟩
      have ᾎ : p (g i)∈d i:=by have h:=(s (g i)).2;change p (g i)∈d (o (g i)) at h;rwa [t i] at h
      refine ⟨p (g i),ᾎ,p i,((s i).1),?_⟩;rw [R (g i),R i];intro D;have X : (g i).1 % 2=i.1 % 2:=by simpa [Fin.ext_iff] using D
      dsimp [g] at X;have B:=i.2;by_cases ᾦ : i.1=0
      · rw [ᾦ,zero_add,Φ (by omega : l - 1 < l)] at X;omega
      · have ᾏ : (i.1+l - 1) % l=i.1 - 1:=by
          have : i.1+l - 1=(i.1 - 1)+l:=by omega
          rw [this,Ψ,Φ (by omega)]
        rw [ᾏ] at X;omega
    · have O:=ὸ ⟨I,J⟩
      have ⟨x,T,y,ᾣ,ᾩ⟩:=ᾠ e O;have A : ¬ ∃ i : Fin l,p i=x:=λ ⟨i,ᾙ⟩=>v i e O (ᾙ▸T);have ᾈ : ¬ ∃ i : Fin l,p i=y:=λ ⟨i,ᾙ⟩=>v i e O (ᾙ▸ᾣ);exact ⟨x,T,y,ᾣ,by simp [c,A,ᾈ,ᾩ]⟩
  have S : ∀ i : Fin l,d i={p (g i),p i}:=by
    intro z;apply ὣ
    · intro x T
      by_contra A
      simp only [Ἥ,ἰ,not_or] at A
      have ᾁ : ¬ ∃ j : Fin l,p j=x:=by
        rintro ⟨j,rfl⟩
        rcases K j (d z) (n z) T with Z | ᾃ
        · exact A.2 (Ἓ p (u Z).symm)
        · have : j=g z:=by rw [← w j,← u ᾃ]
          exact A.1 (Ἓ p this)
      let m : Fin l → ℕ := λ j=>(j.1+l - z.1) % l
      let α:=ᾒ x
      let β : Fin 2:=1 - α
      have ᾉ : β ≠ α := by change (1 : Fin 2) - ᾒ x≠ᾒ x;generalize ᾒ x=a;fin_cases a <;> decide
      let c : ℕ → Fin 2:=λ y =>
        if ᾣ : ∃ j : Fin l,p j=y then
          if m (Classical.choose ᾣ) % 2=0 then β else α
        else ᾒ y
      have R : ∀ j : Fin l,c (p j)=if m j % 2=0 then β else α := by
        intro j;have N : ∃ k : Fin l,p k=p j:=⟨j,rfl⟩;simp [c,N,↓reduceDIte];have ᾊ:=F (ἥ N);rw [ᾊ]
      apply ᾡ.1
      refine ⟨c,λ e I => ?_⟩
      by_cases J : e∈E
      · rcases Ὧ J with ⟨j,-,rfl⟩
        by_cases ᾔ : j=z
        · subst ᾔ
          have ᾥ : m j=0:=by
            dsimp [m];have : j.1+l - j.1=l:=by omega
            rw [this,Χ]
          exact ⟨p j,(s j).1,x,T,by simp [R j,ᾥ,Nat.zero_mod,↓reduceIte,c,ᾁ,↓reduceDIte];exact ᾉ⟩
        · have ᾎ : p (g j)∈d j:=by have h:=(s (g j)).2;change p (g j)∈d (o (g j)) at h;rwa [t j] at h
          refine ⟨p (g j),ᾎ,p j,((s j).1),?_⟩;rw [R (g j),R j]
          have ᾆ : m j=m (g j)+1:=by
            have ᾰ:=j.2;have ᾤ:=z.2;have ᾚ : j.1≠z.1:=λ h=>ᾔ (ἣ h)
            have ᾓ : 0 < m j:=by
              dsimp [m];by_contra ᾱ;have ᾫ : (j.1+l - z.1) % l=0:=by omega
              have ⟨q,ᾴ⟩:=Nat.dvd_of_mod_eq_zero ᾫ;rcases Nat.lt_or_ge q 2 with ᾘ | ᾘ
              · interval_cases q <;> simp at ᾴ <;> omega
              · have : l*2 ≤ l*q:=Nat.mul_le_mul_left l ᾘ;omega
            have ᾑ : m (g j)=m j - 1:=by
              dsimp [m,g];by_cases ᾬ : j.1=0
              · have Z : (0+l - 1) % l=l - 1:=by rw [zero_add,Φ (by omega)]
                have ᾃ : (0+l - z.1) % l=l - z.1:=by rw [zero_add,Φ (by omega)]
                rw [ᾬ,Z,ᾃ];have ᾳ : l - 1+l - z.1=(l - z.1 - 1)+l:=by omega
                rw [ᾳ,Ψ,Φ (by omega)]
              · have ᾏ : (j.1+l - 1) % l=j.1 - 1:=by
                  have : j.1+l - 1=(j.1 - 1)+l:=by omega
                  rw [this,Ψ,Φ (by omega)]
                rw [ᾏ];by_cases ᾂ : j.1 < z.1
                · have Z : j.1 - 1+l - z.1 < l:=by omega
                  have ᾃ : j.1+l - z.1 < l:=by omega
                  rw [Φ Z,Φ ᾃ];omega
                · have ᾲ : z.1 < j.1:=by omega
                  have Z : j.1 - 1+l - z.1=(j.1 - 1 - z.1)+l:=by omega
                  have ᾃ : j.1+l - z.1=(j.1 - z.1)+l:=by omega
                  rw [Z,ᾃ,Ψ,Ψ,Φ (by omega),Φ (by omega)];omega
            omega
          rw [ᾆ];by_cases ᾞ : m (g j) % 2=0
          · have ᾛ : (m (g j)+1) % 2≠0:=by omega
            simp [ᾞ,ᾛ,ᾉ]
          · have ᾕ : (m (g j)+1) % 2=0:=by omega
            simp [ᾞ,ᾕ,ᾉ.symm]
      · have O:=ὸ ⟨I,J⟩
        have ⟨a,ᾗ,b,ᾯ,ᾪ⟩:=ᾠ e O;have ᾋ : ¬ ∃ j : Fin l,p j=a:=λ ⟨j,hj⟩=>v j e O (hj▸ᾗ);have ᾌ : ¬ ∃ j : Fin l,p j=b:=λ ⟨j,hj⟩=>v j e O (hj▸ᾯ);exact ⟨a,ᾗ,b,ᾯ,by simp [c,ᾋ,ᾌ,ᾪ]⟩
    · intro x T
      simp only [Ἥ,ἰ] at T;rcases T with rfl | rfl
      · have h:=(s (g z)).2;change p (g z)∈d (o (g z)) at h;rwa [t z] at h
      · exact (s z).1
  let r : ℕ := l / 2
  have ᾭ : 2*r+1=l:=by omega
  have ᾖ : 1 ≤ r:=by omega
  let f : Fin (2*r+1) → ℕ := λ i=>p ⟨i.1,by omega⟩
  have M : Ἆ f:=λ i j ᾧ=>ἣ (by have:=Ἓ Fin.val (F ᾧ);exact this)
  let C : ū :=
    { verts:=𝕡 f
      edges:=𝕡 (λ i : Fin (2*r+1) =>
        ({f i,f ⟨(i.1+1) % (2*r+1),ζ _ (by omega)⟩} : Ζ))
      edge_sub:=λ e I=>by
        rcases Ὧ I with ⟨i,-,rfl⟩;intro a ᾗ;simp only [Ἥ,ἰ] at ᾗ;rcases ᾗ with rfl | rfl <;> exact Ἠ f (ἷ _)
      edge_card:=λ e I=>by
        rcases Ὧ I with ⟨i,-,rfl⟩
        have ᾀ : f i≠f ⟨(i.1+1) % (2*r+1),ζ _ (by omega)⟩:=by
          intro h;have:=M h;have V:=Ἓ Fin.val this;dsimp at V;have B:=i.2;by_cases ᾂ : i.1+1 < 2*r+1
          · rw [Φ ᾂ] at V;omega
          · rw [show i.1+1=2*r+1 by omega,Χ] at V;omega
        rw [Ὁ ᾀ] }
  have L : ¬ Ů C 2:=(î (ô (⟨r,f,ᾖ,M,rfl,rfl⟩))).1.1.1
  have ᾅ : ů C G:=by
    constructor
    · intro x T
      rcases Ὧ T with ⟨i,-,rfl⟩;exact (𝕘 G) (d ⟨i.1,by omega⟩) (n _) (s _).1
    · intro e I
      rcases Ὧ I with ⟨i,-,rfl⟩;let i' : Fin l:=⟨(i.1+1) % l,ζ _ (by omega)⟩
      have hprev_i' : g i'=⟨i.1,by omega⟩:=by
        have : i'=o ⟨i.1,by omega⟩:=rfl
        rw [this,w]
      have D : ({f i,f ⟨(i.1+1) % (2*r+1),ζ _ (by omega)⟩} : Ζ)=d i':=by
        have ᾃ : f ⟨(i.1+1) % (2*r+1),ζ _ (by omega)⟩=p i':=by
          dsimp [f];apply Ἓ p;apply ἣ;simp [i',ᾭ]
        rw [S i',hprev_i',← ᾃ]
      rw [D];exact n i'
  have U : C.verts=G.verts∧C.edges=G.edges:=by
    by_contra ᾀ
    have ᾍ : Ű C G:=⟨ᾅ,by tauto⟩
    exact L (ᾡ.2 C ᾍ)
  exact ⟨r,f,ᾖ,M,U.1.symm,U.2.symm⟩
lemma Ă {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (T : Υ V) [DecidableRel T.Adj]
    (B : ∀ v : V,2 ≤ #(univ.filter (λ w=>T.Adj v w))) :
    ¬ T.IsAcyclic:=by
  classical
  intro E
  have g : ∀ (u w : V) (p : T.Walk u w),p.IsPath → p.length < Fintype.card V:=by
    intro u w p P;have ᾈ : p.support.length ≤ Fintype.card V:=List.Nodup.length_le_card (P.support_nodup);have ᾄ : p.support.length=p.length+1:=SimpleGraph.Walk.length_support p;omega
  let S : Ζ := (Finset.range (Fintype.card V)).filter (λ k =>
    ∃ (u w : V) (p : T.Walk u w),p.IsPath∧p.length=k)
  have j : Ο S:=by
    have ⟨ᾃ⟩:=‹Nonempty V›;exact ⟨0,Ὦ ⟨mem_range.mpr (Fintype.card_pos),ᾃ,ᾃ,SimpleGraph.Walk.nil,SimpleGraph.Walk.IsPath.nil,rfl⟩⟩
  let m:=S.max' j
  have t : m∈S:=Finset.max'_mem S j;have ⟨u,w,p,P,n⟩:=(Ὥ t).2;cases D : p.reverse with
  | nil =>
    have ⟨z,W⟩:=ὼ (by have:=B u;omega : 0 < #(univ.filter (λ x=>T.Adj u x)))
    have e : T.Adj u z:=(Ὥ W).2;let Q : T.Walk u z:=SimpleGraph.Walk.cons e SimpleGraph.Walk.nil;have O : Q.IsPath:=SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [e.ne])
    have A : 1∈S:=Ὦ
      ⟨mem_range.mpr (by have:=g u z Q O;simpa [Q] using this),u,z,Q,O,rfl⟩
    have Z : 1 ≤ m:=Finset.le_max' S 1 A
    have ᾇ : m=0:=by
      have:=Ἓ SimpleGraph.Walk.length D;simp [n] at this;exact this
    omega
  | cons J ᾆ =>
    rename_i y
    have ᾂ : T.Adj w y:=J;have Y : y∈univ.filter (λ x=>T.Adj w x):=Ὦ ⟨ἷ y,ᾂ⟩;have ⟨z,W,ᾁ⟩:=Ὗ (by have:=B w;omega : 1 < #(univ.filter (λ x=>T.Adj w x))) y
    have e : T.Adj w z:=(Ὥ W).2;by_cases d : z∈p.support
    ·
      let q : T.Walk z w:=p.dropUntil z d
      have f : q.IsPath:=P.dropUntil d
      have a : q.length ≥ 2:=by
        by_contra hlt
        have N : q.length=1:=by
          cases F : q with
          | nil=>exact ἢ rfl e.ne
          | cons _ r=>cases r with | nil=>rfl | cons _ _=>rw [F] at hlt;simp at hlt
        have I:=(SimpleGraph.Walk.take_spec p d).symm
        have b : p.reverse=q.reverse.append (p.takeUntil z d).reverse:=by
          conv_lhs=>rw [I]
          exact SimpleGraph.Walk.reverse_append _ _
        cases F : q with
        | nil=>exact ἢ rfl e.ne
        | cons ᾅ r =>
          cases r with
          | nil =>
            rw [F] at b;simp [SimpleGraph.Walk.reverse_cons,SimpleGraph.Walk.reverse_nil,SimpleGraph.Walk.nil_append,SimpleGraph.Walk.cons_append] at b;rw [D] at b;have C:=Ἓ SimpleGraph.Walk.snd b;simp at C;exact ᾁ C.symm
          | cons _ _=>rw [F] at N;simp at N
      let K : T.Walk w w:=SimpleGraph.Walk.cons e q
      have G : K.IsCycle:=by
        rw [SimpleGraph.Walk.cons_isCycle_iff];refine ⟨f,?_⟩;intro o;have c:=f.support_nodup;cases F : q with
        | nil=>exact ἢ rfl e.ne
        | cons M r =>
          rename_i X
          rw [F] at o c a;simp only [SimpleGraph.Walk.edges_cons,ἇ] at o;rcases o with ᾀ | R
          · have L : X=w:=by
              have : X∈s(w,z):=ᾀ▸Ἐ z X;rcases ἓ.mp this with rfl | rfl
              · rfl
              · exact (M.ne rfl).elim
            subst L;cases r with
            | nil=>simp at a
            | cons _ _ =>
              simp only [SimpleGraph.Walk.support_cons,Ἀ] at c;exact c.2.1 (SimpleGraph.Walk.end_mem_support _)
          · have h : z∈r.support:=SimpleGraph.Walk.fst_mem_support_of_mem_edges r (by
              have : s(z,w)∈r.edges:=by rwa [ἒ]
              exact this)
            simp only [SimpleGraph.Walk.support_cons,Ἀ] at c;exact c.1 h
      exact E K G
    ·
      let p':=p.concat e
      have hp' : p'.IsPath:=P.concat d e;have l : p'.length=m+1:=by simp [p',n]
      have i : m+1∈S:=Ὦ
        ⟨mem_range.mpr (by have:=g u z p' hp';omega),u,z,p',hp',l⟩
      have U : m+1 ≤ m:=Finset.le_max' S (m+1) i;omega
lemma ă {V : Type*} (T : Υ V) (q : ¬ T.IsAcyclic) :
    ∃ (l : ℕ) (f : Fin l → V),3 ≤ l∧Ἆ f∧∀ i : Fin l,T.Adj (f i) (f ⟨(i.1+1) % l,ζ _ i.pos⟩):=by
  unfold SimpleGraph.IsAcyclic at q
  push Not at q
  have ⟨v,c,K⟩:=q;let l:=c.length;have H:=K.three_le_length;let f : Fin l → V:=λ i=>c.getVert i.1;have y:=K.support_nodup
  have w : Ἆ f:=by
    intro i j B
    have g : ∀ k : Fin l,c.support.tail.get ⟨(k.1+l - 1) % l,by
        have m : c.support.tail.length=l:=by
          have F:=SimpleGraph.Walk.length_support c;rw [List.length_tail,F];omega
        rw [m];exact ζ _ (by omega)⟩=f k:=by
      intro k;have J:=k.2;have n:=SimpleGraph.Walk.length_support c
      have e : ∀ (d : ℕ) (g : d < c.support.tail.length),c.support.tail.get ⟨d,g⟩=c.getVert (d+1):=by
        intro d b;have r : d+1 ≤ c.length:=by rw [List.length_tail,n] at b;omega
        have u : c.support.get ⟨d+1,by rw [n];omega⟩=c.support.tail.get ⟨d,b⟩:=by
          cases c with
          | nil=>simp at b
          | cons _ _=>rfl
        rw [← u];exact (SimpleGraph.Walk.getVert_eq_support_getElem c r).symm
      rw [e];by_cases C : k.1=0
      · have o : (k.1+l - 1) % l=l - 1:=by rw [C,zero_add,Φ (by omega)]
        rw [o,show l - 1+1=l by omega]
        dsimp [f];rw [C,SimpleGraph.Walk.getVert_zero,SimpleGraph.Walk.getVert_length]
      · have o : (k.1+l - 1) % l=k.1 - 1:=by
          have : k.1+l - 1=(k.1 - 1)+l:=by omega
          rw [this,Ψ,Φ (by omega)]
        rw [o,show k.1 - 1+1=k.1 by omega]
    have m : c.support.tail.length=l:=by
      have F:=SimpleGraph.Walk.length_support c;rw [List.length_tail,F];omega
    have t:=g i;have x:=g j;rw [← t,← x] at B
    have a : ((i.1+l - 1) % l)=((j.1+l - 1) % l):=by
      exact Ἓ Fin.val ((List.nodup_iff_injective_get.mp y) B)
    have s:=i.2;have I:=j.2;apply ἣ;by_cases D : i.1=0 <;> by_cases E : j.1=0
    · omega
    · have u : (i.1+l - 1) % l=l - 1:=by rw [D,zero_add,Φ (by omega)]
      have A : (j.1+l - 1) % l=j.1 - 1:=by
        rw [show j.1+l - 1=(j.1 - 1)+l by omega,Ψ,Φ (by omega)]
      rw [u,A] at a;omega
    · have u : (i.1+l - 1) % l=i.1 - 1:=by
        rw [show i.1+l - 1=(i.1 - 1)+l by omega,Ψ,Φ (by omega)]
      have A : (j.1+l - 1) % l=l - 1:=by rw [E,zero_add,Φ (by omega)]
      rw [u,A] at a;omega
    · have u : (i.1+l - 1) % l=i.1 - 1:=by
        rw [show i.1+l - 1=(i.1 - 1)+l by omega,Ψ,Φ (by omega)]
      have A : (j.1+l - 1) % l=j.1 - 1:=by
        rw [show j.1+l - 1=(j.1 - 1)+l by omega,Ψ,Φ (by omega)]
      rw [u,A] at a;omega
  refine ⟨l,f,H,w,λ i => ?_⟩
  have z:=SimpleGraph.Walk.adj_getVert_succ c (i.2);dsimp [f];by_cases G : i.1+1 < l
  · rwa [Φ G]
  · have p : i.1+1=l:=by omega
    rw [p,Χ,SimpleGraph.Walk.getVert_zero];rwa [p,SimpleGraph.Walk.getVert_length] at z
lemma Ą {G : ū} (ᾉ : ű G 2)
    (ᾀ : ∀ x∈G.verts,vertexDeg G x ≤ 2) : ŵ G:=by
  classical
  have v : ∀ x∈G.verts,vertexDeg G x=2:=λ x z =>
    le_antisymm (ᾀ x z) (Ë (by omega) ᾉ z)
  have U : G.edges.Nonempty:=Ç (by omega) ᾉ
  let m:=#G.edges
  have O : 0 < m:=ώ U;let t:=Finset.equivFin G.edges;let c : Fin m → Ζ := λ i=>(t.symm i).1;have d : ∀ i : Fin m,c i∈G.edges:=λ i=>(t.symm i).2;have e : Ἆ c:=λ i j M=>t.symm.injective (Subtype.ext M);by_cases I : ∃ (i j : Fin m) (Z Y : ℕ),i≠j∧Z≠Y∧Z∈c i∧Z∈c j∧Y∈c i∧Y∈c j
  · have ⟨i,j,Z,Y,M,R,P,ᾁ,Q,ᾄ⟩:=I
    let ᾈ : Fin 2 → Ζ := λ k=>if k=0 then c i else c j
    let ᾊ : Fin 2 → ℕ := λ k=>if k=0 then Z else Y
    apply ā ᾉ (l:=2) ἠ ᾈ ᾊ
    · intro k;fin_cases k <;> simp [ᾈ,d]
    · intro a b w;fin_cases a <;> fin_cases b <;> simp [ᾈ] at w ⊢
      · exact (M (e w)).elim
      · exact (M (e w.symm)).elim
    · intro a b w;fin_cases a <;> fin_cases b <;> simp [ᾊ] at w ⊢
      · exact (R w).elim
      · exact (R w.symm).elim
    · intro k;fin_cases k <;> simp [ᾊ]
      · exact v Z (𝕘 G _ (d i) P)
      · exact v Y (𝕘 G _ (d i) Q)
    · intro k;fin_cases k <;> simp [ᾈ,ᾊ,P,ᾁ,Q,ᾄ]
  · push Not at I
    let T : Υ (Fin m) :=
      { Adj:=λ i j=>i≠j∧∃ x∈G.verts,x∈c i∧x∈c j
        symm:=⟨λ i j ⟨hne,x,z,S,W⟩=>⟨hne.symm,x,z,W,S⟩⟩
        loopless:=⟨λ i ⟨hne,_⟩=>hne rfl⟩ }
    have : Nonempty (Fin m):=⟨⟨0,O⟩⟩
    have L : ∀ i : Fin m,2 ≤ #(𝕟 (λ j=>T.Adj i j)):=by
      intro i
      have n : ∀ x∈c i,∃ j : Fin m,j≠i∧x∈c j:=by
        intro x z;have ᾒ : #(G.edges.filter (λ f=>x∈f))=2:=v x (𝕘 G _ (d i) z);have ⟨f,ᾇ,ᾌ⟩:=Ὗ (by omega : 1 < #(G.edges.filter (λ g=>x∈g))) (c i)
        have ⟨ᾎ,ᾑ⟩:=Ὥ ᾇ;let j : Fin m:=t ⟨f,ᾎ⟩;have ᾃ : c j=f:=by simp [c,j]
        exact ⟨j,λ h=>ᾌ (by rw [← ᾃ,h]),𝕚 ᾃ▸ᾑ⟩
      let r : ℕ → Fin m:=λ x =>
        if z : x∈c i then Classical.choose (n x z) else i
      have D : ∀ x∈c i,T.Adj i (r x):=by
        intro x z;simp [r,z,↓reduceDIte];have J:=ἥ (n x z);exact ⟨J.1.symm,x,𝕘 G _ (d i) z,z,J.2⟩
      have C : ἑ r (c i : Set ℕ):=by
        intro x z y ᾋ X;by_contra hne;dsimp [r] at X;have hx' : x∈c i:=z;have hy' : y∈c i:=ᾋ;rw [dif_pos hx',dif_pos hy'] at X;have ᾆ:=ἥ (n x z);have ᾏ:=ἥ (n y ᾋ);exact I i (Classical.choose (n x z)) x y ᾆ.1.symm hne z ᾆ.2 ᾋ (𝕚 X▸ᾏ.2)
      have K : (c i).image r⊆𝕟 (λ j=>T.Adj i j):=by
        intro j ᾔ;rcases Ὧ ᾔ with ⟨x,z,rfl⟩;exact Ὦ ⟨ἷ _,D x z⟩
      calc 2 ≤ #(c i):=𝕙 G _ (d i)
        _=#((c i).image r):=(Ὄ C).symm
        _ ≤ #(𝕟 (λ j=>T.Adj i j)):=Ὀ K
    have ⟨l,q,ᾕ,o,u⟩:=ă T (Ă T L);choose p hpV hp1 hp2 using λ k : Fin l=>(u k).2
    have N : Ἆ p:=by
      intro a b w;by_contra hne;let s : Fin l → Fin l:=λ k=>⟨(k.1+1) % l,ζ _ (by omega)⟩
      have K : ({c (q a),c (q (s a))} : Ε) ⊆
          G.edges.filter (λ f=>p a∈f):=by
        intro f ᾇ;simp only [Ἥ,ἰ] at ᾇ;rcases ᾇ with rfl | rfl
        · exact Ὦ ⟨d _,hp1 a⟩
        · exact Ὦ ⟨d _,hp2 a⟩
      have F : c (q a)≠c (q (s a)):=λ h =>
        (u a).1 (e h)
      have B : ({c (q a),c (q (s a))} : Ε) =
          G.edges.filter (λ f=>p a∈f) :=
        ὢ K (by rw [Ὁ F];exact Ἕ (v (p a) (hpV a)))
      have ᾂ : c (q b)∈({c (q a),c (q (s a))} : Ε):=B▸Ὦ ⟨d _,w▸hp1 b⟩;have ᾅ : c (q (s b))∈({c (q a),c (q (s a))} : Ε):=B▸Ὦ ⟨d _,w▸hp2 b⟩;simp only [Ἥ,ἰ] at ᾂ ᾅ;have ᾐ : b≠a:=λ h=>hne h.symm
      have A : b=s a:=by
        rcases ᾂ with S | W
        · exact (ᾐ (o (e S))).elim
        · exact o (e W)
      have V : s b=a:=by
        rcases ᾅ with S | W
        · exact o (e S)
        · exact ((u b).1 (Ἓ q (A.trans (o (e W)).symm))).elim
      have H : (a.1+2) % l=a.1:=by
        have S : b.1=(a.1+1) % l:=Ἓ Fin.val A;have W : (b.1+1) % l=a.1:=Ἓ Fin.val V
        calc (a.1+2) % l=((a.1+1) % l+1) % l:=by rw [δ]
          _=(b.1+1) % l:=by rw [← S]
          _=a.1:=W
      have ᾓ:=a.2;by_cases ᾍ : a.1+2 < l
      · rw [Φ ᾍ] at H;omega
      · rw [Nat.mod_eq_sub_mod (by omega),Φ (by omega)] at H;omega
    exact ā ᾉ (by omega) (λ k=>c (q k)) p
      (λ k=>d (q k)) (e.comp o) N
      (λ k=>v (p k) (hpV k)) (λ k=>⟨hp1 k,hp2 k⟩)
lemma ą {G : ū} (A : ŵ G) {x : ℕ} (u : x∈G.verts) :
    vertexDeg G x ≤ 2:=by
  have ⟨r,f,C,d,v,w⟩:=A;let m:=2*r+1;let g : Fin m → Fin m:=λ i=>⟨(i.1+1) % m,ζ _ (by omega)⟩
  let b : Fin m → Ζ := λ i=>{f i,f (g i)}
  rw [v] at u;rcases Ὧ u with ⟨i,-,rfl⟩;let a : Fin m:=⟨(i.1+m - 1) % m,ζ _ (by omega)⟩
  have o : G.edges.filter (λ e=>f i∈e)⊆{b i,b a}:=by
    intro e B;have ⟨n,l⟩:=Ὥ B;rw [w] at n;rcases Ὧ n with ⟨j,-,rfl⟩;simp only [Ἥ,ἰ] at l ⊢;rcases l with y | z
    · left;rw [d y]
    · right
      have h : j=a:=by
        apply ἣ
        have c : (j.1+1) % m=i.1:=Ἓ Fin.val (d z.symm);have k:=j.2;have t:=i.2;dsimp [a];by_cases q : j.1+1 < m
        · rw [Φ q] at c
          have : i.1+m - 1=j.1+m:=by omega
          rw [this,Ψ,Φ k]
        · have s : j.1=m - 1:=by omega
          rw [show j.1+1=m by omega,Χ] at c
          rw [← c,zero_add,Φ (by omega)];exact s
      rw [h]
  exact Ἔ (Ὀ o) ὧ
lemma Ć {G : ū} (𝓝 : ű G 2)
    {v : ℕ} (𝔐 : v∈G.verts) (𝔅 : 3 ≤ vertexDeg G v)
    (V : ∀ x∈G.verts,x≠v → vertexDeg G x=2) :
    Ŷ G:=by
  classical
  let L : Ε:=G.edges.filter (λ e=>¬ (#e=2∧v∈e))
  have ᾅ : ∀ {e : Ζ} {x : ℕ}, #e = 2 → v ∈ e → x ∈ e → x ≠ v → e = {v, x} := λ {e x} 𝔽 hve 𝓒 D =>
    (ὢ (λ a ᾪ => by rcases ά ᾪ with rfl | 𝔤; exact hve; exact ἰ.mp 𝔤 ▸ 𝓒) (by rw [Ὁ D.symm]; omega)).symm
  have Ὰ : ∀ x ∈ G.verts, x ≠ v → ∃ e ∈ L, x ∈ e := λ x ᾋ D => by
    have ⟨𝒢, 𝓀, 𝓡, ᾜ⟩:=Ὃ.mp (V x ᾋ D)
    have 𝓇 := Ὥ (𝕚 ᾜ ▸ Ὣ); have 𝓃 := Ὥ (𝕚 ᾜ ▸ Ὢ)
    by_cases ᾢ : #𝒢 = 2 ∧ v ∈ 𝒢
    · exact ⟨𝓀, Ὦ ⟨𝓃.1, λ ᾦ => 𝓡 ((ᾅ ᾢ.1 ᾢ.2 𝓇.2 D).trans (ᾅ ᾦ.1 ᾦ.2 𝓃.2 D).symm)⟩, 𝓃.2⟩
    · exact ⟨𝒢, Ὦ ⟨𝓇.1, ᾢ⟩, 𝓇.2⟩
  have ᾡ : Ο L := by
    have 𝔙 := É (by omega) 𝓝
    have ⟨x, ᾋ, D⟩:=Ὗ (by omega : 1 < #G.verts) v
    have ⟨e, ῤ, _⟩:=Ὰ x ᾋ D; exact ⟨e, ῤ⟩
  let n : ℕ := #L - 1
  have 𝔱 : #L=n+1:=by have:=ώ ᾡ;omega
  let J:=Finset.equivFinOfCardEq 𝔱
  let d : Fin (n+1) → Ζ := λ t=>(J.symm t).1
  have ᾈ : ∀ t : Fin (n+1),d t∈L:=λ t=>(J.symm t).2;have g : ∀ t : Fin (n+1),d t∈G.edges:=λ t=>(Ὥ (ᾈ t)).1;have E : ∀ t : Fin (n+1),¬ (#(d t)=2∧v∈d t):=λ t=>(Ὥ (ᾈ t)).2;have m : Ἆ d:=λ s t q=>J.symm.injective (Subtype.ext q);have ᾧ : ¬ ŵ G:=λ 𝕄=>by have:=ą 𝕄 𝔐;omega
  let T : Υ (Fin (n+1)) :=
    { Adj:=λ s t=>s≠t∧∃ x∈G.verts,x≠v∧x∈d s∧x∈d t
      symm:=⟨λ s t ⟨X,x,ᾋ,D,ᾢ,ᾦ⟩=>⟨X.symm,x,ᾋ,D,ᾦ,ᾢ⟩⟩
      loopless:=⟨λ s ⟨X,_⟩=>X rfl⟩ }
  have ᾝ : ∀ s t : Fin (n+1),s≠t → ∀ x y : ℕ,x≠v → y≠v → x∈d s → x∈d t → y∈d s → y∈d t → x=y:=by
    intro s t q x y D 𝔔 ῴ ᾏ 𝓴 𝔬;by_contra 𝒬;let 𝔁 : Fin 2 → Ζ := λ k=>if k=0 then d s else d t;let 𝔄 : Fin 2 → ℕ := λ k=>if k=0 then x else y;apply ᾧ;apply ā 𝓝 (l:=2) ἠ 𝔁 𝔄
    · intro k;fin_cases k <;> simp [𝔁,g]
    · intro a b N;fin_cases a <;> fin_cases b <;> simp [𝔁] at N ⊢
      · exact (q (m N)).elim
      · exact (q (m N.symm)).elim
    · intro a b N;fin_cases a <;> fin_cases b <;> simp [𝔄] at N ⊢
      · exact (𝒬 N).elim
      · exact (𝒬 N.symm).elim
    · intro k;fin_cases k <;> simp [𝔄]
      · exact V x (𝕘 G _ (g s) ῴ) D
      · exact V y (𝕘 G _ (g s) 𝓴) 𝔔
    · intro k;fin_cases k <;> simp [𝔁,𝔄,ῴ,ᾏ,𝓴,𝔬]
  have Ὺ : T.IsAcyclic:=by
    by_contra Y
    have ⟨l,ᾊ,𝕒,ᾁ,ᾟ⟩:=ă T Y;choose p hpV ῆ hp1 hp2 using λ k : Fin l=>(ᾟ k).2
    have ᾴ : Ἆ p:=by
      intro a b N;by_contra X;let ᾖ : Fin l → Fin l:=λ k=>⟨(k.1+1) % l,ζ _ (by omega)⟩
      have Ὸ : ({d (ᾊ a),d (ᾊ (ᾖ a))} : Ε) ⊆
          G.edges.filter (λ f=>p a∈f):=by
        intro f ᾔ;simp only [Ἥ,ἰ] at ᾔ;rcases ᾔ with rfl | rfl
        · exact Ὦ ⟨g _,hp1 a⟩
        · exact Ὦ ⟨g _,hp2 a⟩
      have ῢ : d (ᾊ a)≠d (ᾊ (ᾖ a)):=λ h=>(ᾟ a).1 (m h)
      have ᾀ : ({d (ᾊ a),d (ᾊ (ᾖ a))} : Ε) =
          G.edges.filter (λ f=>p a∈f) :=
        ὢ Ὸ (by rw [Ὁ ῢ];exact Ἕ (V (p a) (hpV a) (ῆ a)))
      have 𝓯 : d (ᾊ b)∈({d (ᾊ a),d (ᾊ (ᾖ a))} : Ε):=ᾀ▸Ὦ ⟨g _,N▸hp1 b⟩;have 𝓥 : d (ᾊ (ᾖ b))∈({d (ᾊ a),d (ᾊ (ᾖ a))} : Ε):=ᾀ▸Ὦ ⟨g _,N▸hp2 b⟩;simp only [Ἥ,ἰ] at 𝓯 𝓥
      have ῂ : b=ᾖ a:=by
        rcases 𝓯 with ᾢ | ᾦ
        · exact (X (ᾁ (m ᾢ)).symm).elim
        · exact ᾁ (m ᾦ)
      have 𝒸 : ᾖ b=a:=by
        rcases 𝓥 with ᾢ | ᾦ
        · exact ᾁ (m ᾢ)
        · exact ((ᾟ b).1 (Ἓ ᾊ (ῂ.trans (ᾁ (m ᾦ)).symm))).elim
      have ῳ : (a.1+2) % l=a.1:=by
        have ᾢ : b.1=(a.1+1) % l:=Ἓ Fin.val ῂ;have ᾦ : (b.1+1) % l=a.1:=Ἓ Fin.val 𝒸
        calc (a.1+2) % l=((a.1+1) % l+1) % l:=by rw [δ]
          _=(b.1+1) % l:=by rw [← ᾢ]
          _=a.1:=ᾦ
      have 𝔾:=a.2;by_cases 𝔵 : a.1+2 < l
      · rw [Φ 𝔵] at ῳ;omega
      · rw [Nat.mod_eq_sub_mod (by omega),Φ (by omega)] at ῳ;omega
    exact ᾧ (ā 𝓝 (by omega) (λ k=>d (ᾊ k)) p
      (λ k=>g (ᾊ k)) (m.comp ᾁ) ᾴ
      (λ k=>V (p k) (hpV k) (ῆ k)) (λ k=>⟨hp1 k,hp2 k⟩))
  have R : ∀ x ∈ G.verts, x ≠ v → ∃ t : Fin (n + 1), x ∈ d t := λ x ᾋ D => by
    have ⟨e, ῤ, 𝓒⟩:=Ὰ x ᾋ D; exact ⟨J ⟨e, ῤ⟩, by simpa [d] using 𝓒⟩
  have ᾬ : ∀ u : Fin (n + 1), 2 ≤ #((d u).erase v) := λ u => by
    have 𝔽 := 𝕙 G _ (g u)
    by_cases 𝓗 : v ∈ d u
    · have 𝔼 : #(d u) ≠ 2 := λ h => E u ⟨h, 𝓗⟩; have := ὂ 𝓗; omega
    · rw [Ὡ 𝓗]; exact 𝔽
  have Ό : T.Connected:=by
    refine ⟨λ a b => ?_⟩
    suffices ∀ t : Fin (n+1),T.Reachable 0 t by exact (this a).symm.trans (this b)
    intro t;by_contra Y;let C : Η (Fin (n+1)):=𝕟 (λ u=>T.Reachable 0 u);let U : Ζ := (𝕞 C (λ u=>(d u).erase v));let W : Ζ := ((univ \ C).biUnion (λ u=>(d u).erase v));have 𝔰 : (0 : Fin (n+1))∈C:=Ὦ ⟨ἷ _,SimpleGraph.Reachable.refl _⟩;have 𝔥 : t∉C:=λ h=>Y (Ὥ h).2
    have 𝓘 : Ο U:=by obtain ⟨x,ᾋ⟩:=ὼ (by have:=ᾬ 0;omega : 0 < #((d 0).erase v)); exact ⟨x,ὺ ⟨0,𝔰,ᾋ⟩⟩
    have 𝓏 : Ο W:=by obtain ⟨x,ᾋ⟩:=ὼ (by have:=ᾬ t;omega : 0 < #((d t).erase v)); exact ⟨x,ὺ ⟨t,ὸ ⟨ἷ t,𝔥⟩,ᾋ⟩⟩
    have ῇ : ∀ S : Η (Fin (n+1)), 𝕞 S (λ u => (d u).erase v) ⊆ G.verts.erase v := λ S x ᾋ => by
      have ⟨u,_,ᾇ⟩:=ό ᾋ; exact ή ⟨(ὴ ᾇ).1,𝕘 G _ (g u) (Ἢ ᾇ)⟩
    have ᾚ:=ῇ C; have ᾛ:=ῇ (univ \ C)
    have ᾯ : Disjoint U W:=by
      rw [Ἳ];intro x ᾭ 𝔯;have ⟨𝔡,𝒴,ᾓ⟩:=ό ᾭ;have ⟨𝔷,𝓶,Ῐ⟩:=ό 𝔯;have Ὶ:=(ί 𝓶).2;have 𝒷 : 𝔡≠𝔷:=λ h=>Ὶ (h▸𝒴);have ᾘ : T.Adj 𝔡 𝔷:=⟨𝒷,x,𝕘 G _ (g 𝔡) (Ἢ ᾓ),(ὴ ᾓ).1,Ἢ ᾓ,Ἢ Ῐ⟩;exact Ὶ (Ὦ ⟨ἷ _,(Ὥ 𝒴).2.trans ᾘ.reachable⟩)
    have 𝓽 : U∪W=G.verts.erase v:=by
      apply ὣ (Ὑ ᾚ ᾛ)
      intro x ᾋ;have ⟨D,𝒯⟩:=ὴ ᾋ;have ⟨u,ᾇ⟩:=R x 𝒯 D;by_cases ῼ : u∈C
      · exact ἲ _ (ὺ ⟨u,ῼ,ή ⟨D,ᾇ⟩⟩)
      · exact ἳ _ (ὺ ⟨u,ὸ ⟨ἷ u,ῼ⟩,ή ⟨D,ᾇ⟩⟩)
    apply ý 𝓝 𝔐 𝓘 𝓏 ᾚ ᾛ ᾯ 𝓽
    intro e ῤ ⟨⟨a,ᾪ⟩,⟨b,Έ⟩⟩;rw [Ἦ] at ᾪ Έ;by_cases I : #e=2∧v∈e
    · have 𝔮:=(ὴ (ᾚ ᾪ.2)).1;have 𝔸:=(ὴ (ᾛ Έ.2)).1;have N : a≠b:=λ h=>ύ ᾯ ᾪ.2 (h▸Έ.2)
      have 𝔲 : {v,a,b}⊆e:=λ z 𝕍 => by rcases ά 𝕍 with rfl | 𝔏; exact I.2; rcases ά 𝔏 with rfl | 𝓩; exact ᾪ.1; exact ἰ.mp 𝓩 ▸ Έ.1
      have 𝔣:=Ὀ 𝔲;rw [ὁ (by simp [𝔮.symm,𝔸.symm]),Ὁ N] at 𝔣; omega
    · let u:=J ⟨e,Ὦ ⟨ῤ,I⟩⟩; have 𝓺 : d u=e:=by simp [d,u]
      have 𝓑:=ή ⟨(ὴ (ᾚ ᾪ.2)).1,𝕚 𝓺▸ᾪ.1⟩;have 𝓌:=ή ⟨(ὴ (ᾛ Έ.2)).1,𝕚 𝓺▸Έ.1⟩;by_cases ῼ : u∈C
      · exact ύ ᾯ (ὺ ⟨u,ῼ,𝓌⟩) Έ.2
      · exact ύ ᾯ ᾪ.2 (ὺ ⟨u,ὸ ⟨ἷ u,ῼ⟩,𝓑⟩)
  have A : T.IsTree:=⟨Ό,Ὺ⟩
  let o : Sym2 (Fin (n+1)) → ℕ := Sym2.lift ⟨λ s t=>if h : T.Adj s t then Classical.choose h.2 else 0,λ s t=>by
        by_cases h : T.Adj s t
        · have 𝒻:=h.symm
          simp [h,𝒻,↓reduceDIte];have ῥ:=ἥ h.2;have 𝔍:=ἥ 𝒻.2;exact ᾝ s t h.1 _ _ ῥ.2.1 𝔍.2.1 ῥ.2.2.1 ῥ.2.2.2 𝔍.2.2.2 𝔍.2.2.1
        · have 𝒻 : ¬ T.Adj t s:=λ ῥ=>h ῥ.symm
          simp [h,𝒻,↓reduceDIte]⟩
  have j : ∀ s t : Fin (n+1),T.Adj s t → o s(s,t)∈G.verts∧o s(s,t)≠v∧o s(s,t)∈d s∧o s(s,t)∈d t:=by
    intro s t q;simp [o,Sym2.lift_mk,q,↓reduceDIte];have ῥ:=ἥ q.2;exact ⟨ῥ.1,ῥ.2.1,ῥ.2.2.1,ῥ.2.2.2⟩
  let P : Fin (n+1) → Ζ := λ t => (d t).filter (λ x=>x≠v∧{v,x}∈G.edges)
  let M : Η (Fin (n+1)):=𝕟 (λ t=>v∈d t)
  let B : Fin (n+1) → Ζ := λ t => P t∪((𝕟 (λ s : Fin (n+1)=>T.Adj t s)).image (λ s=>o s(t,s)))
  have F : ∀ t : Fin (n+1),B t=(d t).erase v:=by
    intro t;ext x;simp only [B,P,ἴ,ἧ,Ἡ,ἷ,true_and,ἱ];constructor
    · rintro (⟨ᾏ,D,_⟩ | ⟨s,Ύ,rfl⟩)
      · exact ⟨D,ᾏ⟩
      · exact ⟨(j t s Ύ).2.1,(j t s Ύ).2.2.1⟩
    · rintro ⟨D,ᾏ⟩
      have 𝒯:=𝕘 G _ (g t) ᾏ
      have ⟨𝔃,𝔑,𝓊⟩:=Ὗ
        (by have:=V x 𝒯 D;unfold vertexDeg at this;omega : 1 < #(G.edges.filter (λ f=>x∈f))) (d t)
      have ⟨𝒲,Ῡ⟩:=Ὥ 𝔑;by_cases I : #𝔃=2∧v∈𝔃
      · exact Ἑ ⟨ᾏ, D, ᾅ I.1 I.2 Ῡ D ▸ 𝒲⟩
      · right; let s:=J ⟨𝔃,Ὦ ⟨𝒲,I⟩⟩; have 𝓅 : d s=𝔃:=by simp [d,s]
        have ῗ : t≠s:=λ h=>𝓊 (by rw [← 𝓅,← h])
        have Ύ : T.Adj t s:=⟨ῗ,x,𝒯,D,ᾏ,𝕚 𝓅▸Ῡ⟩;refine ⟨s,Ύ,?_⟩;have hsp':=j t s Ύ;exact ᾝ t s ῗ _ _ hsp'.2.1 D hsp'.2.2.1 hsp'.2.2.2 ᾏ (𝕚 𝓅▸Ῡ)
  have ᾴ : ∀ 𝒢 𝓀 : Sym2 (Fin (n+1)),𝒢∈T.edgeSet → 𝓀∈T.edgeSet → o 𝒢=o 𝓀 → 𝒢=𝓀:=by
    intro 𝒢 𝓀 𝓿 𝓛 𝒵;induction 𝒢 using ἔ with
    | _ Z ᾐ =>
      induction 𝓀 using ἔ with
      | _ ᾩ Ᾰ =>
        have ᾣ:=j Z ᾐ 𝓿;have ᾷ:=j ᾩ Ᾰ 𝓛
        have Ὸ : {d Z,d ᾐ}⊆G.edges.filter (λ f=>o s(Z,ᾐ)∈f):=λ f ᾔ => by
          rcases ά ᾔ with rfl | 𝔚
          · exact Ὦ ⟨g Z,ᾣ.2.2.1⟩
          · rcases ἰ.mp 𝔚 with rfl; exact Ὦ ⟨g ᾐ,ᾣ.2.2.2⟩
        have 𝓰 : d Z≠d ᾐ:=λ h=>𝓿.1 (m h);have ᾀ:=ὢ Ὸ (by rw [Ὁ 𝓰];exact Ἕ (V _ ᾣ.1 ᾣ.2.1))
        have 𝓳:=ᾀ▸Ὦ ⟨g ᾩ,𝒵▸ᾷ.2.2.1⟩;have 𝓬:=ᾀ▸Ὦ ⟨g Ᾰ,𝒵▸ᾷ.2.2.2⟩;simp only [Ἥ,ἰ] at 𝓳 𝓬;rcases 𝓳 with ᾢ | ᾢ <;> rcases 𝓬 with ᾦ | ᾦ
        · exact (𝓛.1 ((m ᾢ).trans (m ᾦ).symm)).elim
        · rw [m ᾢ,m ᾦ]
        · rw [m ᾢ,m ᾦ,ἒ]
        · exact (𝓛.1 ((m ᾢ).trans (m ᾦ).symm)).elim
  have 𝒟 : ∀ e : Sym2 (Fin (n+1)),e∈T.edgeSet → o e≠v:=λ e ῤ => by induction e using ἔ with | _ s t=>exact (j s t ῤ).2.1
  have ῲ : ∀ t : Fin (n+1),v∉P t:=λ t 𝔫=>(Ὥ 𝔫).2.1 rfl
  have K : ∀ {x : ℕ} {ᾐ Ᾰ : Fin (n + 1)}, ᾐ ≠ Ᾰ → x ≠ v → {v, x} ∈ G.edges → x ∈ d ᾐ → x ∈ d Ᾰ → False :=
    λ {x ᾐ Ᾰ} X D I Ά 𝒜 => by
      have ῒ : ∀ t, {v, x} ≠ d t := λ t h => E t ⟨by rw [← h, Ὁ D.symm], h ▸ Ὣ⟩
      have 𝔲 : ({{v, x}, d ᾐ, d Ᾰ} : Ε) ⊆ G.edges.filter (λ f => x ∈ f) := λ f ᾔ => by
        rcases ά ᾔ with rfl | 𝔀
        · exact Ὦ ⟨I, Ὢ⟩
        · rcases ά 𝔀 with rfl | 𝓜
          · exact Ὦ ⟨g ᾐ, Ά⟩
          · rcases ἰ.mp 𝓜 with rfl; exact Ὦ ⟨g Ᾰ, 𝒜⟩
      have 𝓓 := Ὀ 𝔲; rw [ὁ (by simp [ῒ ᾐ, ῒ Ᾰ]), Ὁ (λ h => X (m h))] at 𝓓
      change 3 ≤ vertexDeg G x at 𝓓; rw [V x (𝕘 G _ (g ᾐ) Ά) D] at 𝓓; omega
  have ᾞ : ∀ ᾐ Ᾰ : Fin (n+1),ᾐ≠Ᾰ → Disjoint (P ᾐ) (P Ᾰ):=λ ᾐ Ᾰ X =>
    Ἳ.mpr λ x Ά 𝒜 => K X (Ὥ Ά).2.1 (Ὥ Ά).2.2 (Ὥ Ά).1 (Ὥ 𝒜).1
  have ᾶ : ∀ e : Sym2 (Fin (n+1)),e∈T.edgeSet → ∀ t : Fin (n+1),o e∉P t:=λ e ῤ t 𝕊 => by
    induction e using ἔ with | _ Z ᾐ =>
      exact K ῤ.1 (j Z ᾐ ῤ).2.1 (Ὥ 𝕊).2.2 (j Z ᾐ ῤ).2.2.1 (j Z ᾐ ῤ).2.2.2
  have ᾠ : ∀ t : Fin (n+1),2 ≤ #(B t) := λ t => F t ▸ ᾬ t
  have ῦ : G.verts=𝕢 v (𝕠 B):=by
    ext x; simp only [Ἥ,ἶ,ἷ,true_and,F,ἱ];constructor
    · intro ᾋ; by_cases D : x=v; exact Ἑ D; have ⟨t,ᾏ⟩:=R x ᾋ D; exact Ἒ ⟨t,D,ᾏ⟩
    · rintro (rfl | ⟨t,_,ᾏ⟩); exact 𝔐; exact (𝕘 G) _ (g t) ᾏ
  have ᾌ : ∀ f ∈ G.edges, #f = 2 ∧ v ∈ f → ∃ x, ∃ t : Fin (n + 1), x ∈ P t ∧ {v, x} = f := λ f ᾔ I => by
    have ⟨x, 𝓤, D⟩:=Ὗ (by omega : 1 < #f) v
    have O := ᾅ I.1 I.2 𝓤 D
    have ⟨t, ᾏ⟩:=R x (𝕘 G f ᾔ 𝓤) D
    exact ⟨x, t, Ὦ ⟨ᾏ, D, O ▸ ᾔ⟩, 𝕚 O⟩
  have 𝓚 : G.edges =
      (𝕡 (λ t : Fin (n+1)=>if t∈M then 𝕢 v (B t) else B t)) ∪
      ((𝕠 P).image (λ p=>{v,p})):=by
    have ᾲ : ∀ t : Fin (n+1),(if t∈M then 𝕢 v (B t) else B t)=d t:=λ t => by
      rw [F t]; by_cases 𝔶 : v∈d t <;> simp [M, 𝔶, insert_erase]
    simp_rw [ᾲ]; ext f; simp only [ἴ,Ἡ,ἷ,true_and,ἶ];constructor
    · intro ᾔ; by_cases I : #f=2∧v∈f
      · have ⟨x, t, ῠ, O⟩:=ᾌ f ᾔ I; exact Ἒ ⟨x, ⟨t, ῠ⟩, O⟩
      · exact Ἑ ⟨J ⟨f, Ὦ ⟨ᾔ, I⟩⟩, by simp [d]⟩
    · rintro (⟨t,rfl⟩ | ⟨p,⟨t,𝓉⟩,rfl⟩); exact g t; exact (Ὥ 𝓉).2.2
  have 𝓞 : #M+∑ t : Fin (n+1),#(P t)=vertexDeg G v:=by
    have 𝒪 : G.edges.filter (λ f=>v∈f) = (𝕛 M d)∪((𝕠 P).image (λ p=>{v,p})):=by
      ext f; simp only [ἧ,ἴ,Ἡ,ἶ,ἷ,true_and];constructor
      · rintro ⟨ᾔ,𝔊⟩; by_cases I : #f=2∧v∈f
        · have ⟨x, t, ῠ, O⟩:=ᾌ f ᾔ I; exact Ἒ ⟨x, ⟨t, ῠ⟩, O⟩
        · exact Ἑ ⟨J ⟨f, Ὦ ⟨ᾔ, I⟩⟩, Ὦ ⟨ἷ _, by simpa [d] using 𝔊⟩, by simp [d]⟩
      · rintro (⟨t,Ῥ,rfl⟩ | ⟨p,⟨t,𝓉⟩,rfl⟩); exact ⟨g t,(Ὥ Ῥ).2⟩; exact ⟨(Ὥ 𝓉).2.2,Ὣ⟩
    have Ί : Disjoint (𝕛 M d) ((𝕠 P).image (λ p=>{v,p})):=by
      rw [Ἳ];intro f 𝔦 𝓜;rcases Ὧ 𝔦 with ⟨t,_,rfl⟩;have ⟨p,ῄ,O⟩:=Ὧ 𝓜;have ⟨s,_,𝓋⟩:=ό ῄ;have ῆ:=(Ὥ 𝓋).2.1;exact E t ⟨by rw [← O,Ὁ ῆ.symm],O▸Ὣ⟩
    have ῷ : ἑ (λ p : ℕ => ({v,p} : Ζ)) (𝕠 P : Set ℕ):=by
      intro 𝔻 𝔨 𝕀 𝕏 ᾜ;have ⟨s,_,𝓋⟩:=ό 𝔨;dsimp only at ᾜ;have Ῑ:=ᾜ▸Ὢ;simp only [Ἥ,ἰ] at Ῑ;exact Ῑ.resolve_left ((Ὥ 𝓋).2.1)
    rw [vertexDeg,𝒪,ὄ Ί,Ὅ _ m,Ὄ ῷ,card_biUnion (λ a _ b _ N=>ᾞ a b N)]
  let i (s t : Fin (n+1)) : Η (Fin (n+1)):=𝕟 (λ u=>T.dist s u < T.dist t u)
  let r (s t : Fin (n+1)) : ū :=
    { verts:=𝕢 v ((i s t).biUnion B)
      edges:=((i s t).image d) ∪
        (((i s t).biUnion P).image (λ p=>{v,p}))
      edge_sub:=λ f ᾔ=>by
        rcases ὶ ᾔ with ᾮ | ᾰ
        · rcases Ὧ ᾮ with ⟨u,ΰ,rfl⟩
          intro x ᾋ;by_cases D : x=v
          · exact D▸Ὣ
          · exact Ἣ (ὺ ⟨u,ΰ,F u▸ή ⟨D,ᾋ⟩⟩)
        · rcases Ὧ ᾰ with ⟨p,ῄ,rfl⟩
          have ⟨u,ΰ,ῑ⟩:=ό ῄ;intro x ᾋ;simp only [Ἥ,ἰ] at ᾋ;rcases ᾋ with rfl | rfl
          · exact Ὣ
          · exact Ἣ (ὺ ⟨u,ΰ,ἲ _ ῑ⟩)
      edge_card:=λ f ᾔ=>by
        rcases ὶ ᾔ with ᾮ | ᾰ
        · rcases Ὧ ᾮ with ⟨u,_,rfl⟩;exact (𝕙 G) _ (g u)
        · rcases Ὧ ᾰ with ⟨p,ῄ,rfl⟩
          have ⟨u,_,ῑ⟩:=ό ῄ;exact (𝕙 G) _ (Ὥ ῑ).2.2 }
  have ᾤ : ∀ s t : Fin (n+1),T.Adj s t → Ű (r s t) G:=by
    intro s t q;refine ⟨⟨?_,?_⟩,Ἒ ?_⟩
    · intro x ᾋ
      rw [ῦ];rcases ά ᾋ with rfl | ᾭ
      · exact Ὣ
      · have ⟨u,_,ᾇ⟩:=ό ᾭ
        exact Ἣ (ὺ ⟨u,ἷ u,ᾇ⟩)
    · intro f ᾔ
      rcases ὶ ᾔ with ᾮ | ᾰ
      · rcases Ὧ ᾮ with ⟨u,_,rfl⟩;exact g u
      · rcases Ὧ ᾰ with ⟨p,ῄ,rfl⟩
        have ⟨u,_,ῑ⟩:=ό ῄ;exact (Ὥ ῑ).2.2
    · intro 𝓦
      rcases ὶ (𝕚 𝓦▸g t) with ᾮ | ᾰ
      · have ⟨u,ΰ,ᾜ⟩:=Ὧ ᾮ
        have ᾙ:=m ᾜ;subst ᾙ;exact (è A q).2.2.1 (Ὥ ΰ).2
      · have ⟨p,ῄ,O⟩:=Ὧ ᾰ
        have ⟨u,_,ῑ⟩:=ό ῄ;have ῆ:=(Ὥ ῑ).2.1;exact E t ⟨by rw [← O,Ὁ ῆ.symm],O▸Ὣ⟩
  let H (s t : Fin (n+1)) (α : Fin 2) : Prop:=∃ c : ℕ → Fin 2,ŭ (r s t) 2 c∧c v=0∧c (o s(s,t)) = α
  have ᾄ : ∀ s t : Fin (n+1),T.Adj s t → ∃ α : Fin 2,H s t α := by
    intro s t q;have ⟨𝔎,𝔹⟩:=𝓝.2 (r s t) (ᾤ s t q);let σ:=Ἇ (𝔎 v) 0;exact ⟨σ (𝔎 (o s(s,t))),σ ∘ 𝔎,(Â σ).mpr 𝔹,by simp [σ],rfl⟩
  have ᾉ : ∀ (t Z ᾩ : Fin (n+1)),T.Adj Z t → T.Adj ᾩ t → Z≠ᾩ → Disjoint (i Z t) (i ᾩ t):=by
    intro t Z ᾩ ᾣ ᾷ X;rw [Ἳ];intro u 𝔢 𝔛;have ᾢ:=(Ὥ 𝔢).2;have ᾦ:=(Ὥ 𝔛).2;have 𝒮 : u≠t:=λ h=>by subst h;simp at ᾢ
    have ⟨w,⟨𝕆,𝕁⟩,ᾼ⟩:=(ç A u).2 t 𝒮.symm;have 𝓆 : Z=w:=ᾼ Z ⟨ᾣ,by rwa [SimpleGraph.dist_comm (u:=u) (v:=Z),SimpleGraph.dist_comm (u:=u) (v:=t)]⟩
    have 𝓍 : ᾩ=w:=ᾼ ᾩ ⟨ᾷ,by rwa [SimpleGraph.dist_comm (u:=u) (v:=ᾩ),SimpleGraph.dist_comm (u:=u) (v:=t)]⟩
    exact X (𝓆.trans 𝓍.symm)
  have ᾃ : ∀ (t u : Fin (n+1)),u≠t → ∃ s : Fin (n+1),T.Adj s t∧u∈i s t:=by
    intro t u ᾙ;have ⟨s,⟨q,𝕃⟩,_⟩:=(ç A u).2 t ᾙ.symm;refine ⟨s,q,Ὦ ⟨ἷ u,?_⟩⟩;rwa [SimpleGraph.dist_comm (u:=s) (v:=u),SimpleGraph.dist_comm (u:=t) (v:=u)]
  have ᾆ : ∀ (t Z ᾩ : Fin (n+1)),T.Adj Z t → T.Adj ᾩ t → Z≠ᾩ → Disjoint ((i Z t).biUnion B) ((i ᾩ t).biUnion B):=by
    intro t Z ᾩ ᾣ ᾷ X;rw [Ἳ];intro x Ά 𝒜;have ⟨𝓸,𝓵,ᾓ⟩:=ό Ά;have ⟨𝓾,𝓂,Ῐ⟩:=ό 𝒜;have 𝓭 : 𝓸≠𝓾:=λ h=>ύ (ᾉ t Z ᾩ ᾣ ᾷ X) 𝓵 (h▸𝓂);rw [F 𝓸,ἱ] at ᾓ;rw [F 𝓾,ἱ] at Ῐ;have ᾘ : T.Adj 𝓸 𝓾:=⟨𝓭,x,𝕘 G _ (g 𝓸) ᾓ.2,ᾓ.1,ᾓ.2,Ῐ.2⟩;have Y : 𝓾∉i Z t:=λ h=>ύ (ᾉ t Z ᾩ ᾣ ᾷ X) h 𝓂;have ᾳ:=(è A ᾣ).2.2.2 𝓸 𝓾 ᾘ (Ὥ 𝓵).2 (λ h=>Y (Ὦ ⟨ἷ _,h⟩));have Ή:=ᾳ.2▸𝓂;exact (è A ᾷ).2.2.1 (Ὥ Ή).2
  have ᾑ : ∀ (t s : Fin (n+1)),T.Adj s t → Disjoint ((i s t).biUnion B) (P t):=by
    intro t s q;rw [Ἳ];intro x 𝓔 𝒳;have ⟨u,ΰ,ᾇ⟩:=ό 𝓔;have ᾙ : u≠t:=λ h=>(è A q).2.2.1 (by subst h;exact (Ὥ ΰ).2)
    rcases ὶ ᾇ with ῖ | 𝓲
    · exact ύ (ᾞ u t ᾙ) ῖ 𝒳
    · rcases Ὧ 𝓲 with ⟨w,𝒩,rfl⟩
      exact ᾶ s(u,w) (Ὥ 𝒩).2 t 𝒳
  have ᾒ : ∀ (t s : Fin (n+1)),T.Adj s t → ∀ x∈B t,x∈(i s t).biUnion B↔x=o s(s,t):=by
    intro t s q x ᾨ;constructor
    · intro ᾭ
      have ⟨u,ΰ,ᾇ⟩:=ό ᾭ;have ᾙ : u≠t:=λ h=>(è A q).2.2.1 (by subst h;exact (Ὥ ΰ).2)
      rw [F u,ἱ] at ᾇ;rw [F t,ἱ] at ᾨ;have ᾘ : T.Adj u t:=⟨ᾙ,x,𝕘 G _ (g t) ᾨ.2,ᾨ.1,ᾇ.2,ᾨ.2⟩;have 𝔗:=((è A q).2.2.2 u t ᾘ (Ὥ ΰ).2 (è A q).2.2.1).1;rw [𝔗] at ᾘ ᾇ;have I:=j s t q;exact ᾝ s t q.1 x (o s(s,t)) ᾨ.1 I.2.1 ᾇ.2 ᾨ.2 I.2.2.1 I.2.2.2
    · rintro rfl
      exact ὺ ⟨s,Ὦ ⟨ἷ s,(è A q).2.1⟩,F s▸ή ⟨(j s t q).2.1,(j s t q).2.2.1⟩⟩
  have ᾗ : ∀ (t : Fin (n+1)) (α : Fin (n+1) → Fin 2),(∀ s : Fin (n+1),T.Adj s t → H s t (α s)) → ∃ ᾥ : Fin 2,(∀ s : Fin (n+1),T.Adj s t → α s=ᾥ)∧(t∈M → ᾥ=0)∧((P t).Nonempty → ᾥ=1):=by
    intro t α 𝕌;choose cb hcb_prop hcb_v hcb_p using λ s (h : T.Adj s t)=>𝕌 s h
    let c : ℕ → Fin 2:=λ x =>
      if x=v then 0
      else if ᾋ : ∃ s : Fin (n+1),T.Adj s t∧x∈(i s t).biUnion B then
        cb (Classical.choose ᾋ) (ἥ ᾋ).1 x
      else 1
    have ᾫ : c v=0:=by simp [c]
    have Q : ∀ (s : Fin (n+1)) (q : T.Adj s t) (x : ℕ),x∈(r s t).verts → c x=cb s q x:=by
      intro s q x ᾋ;rcases ά ᾋ with rfl | ᾭ
      · rw [ᾫ,hcb_v s q]
      · have D : x≠v:=by
          have ⟨u,_,ᾇ⟩:=ό ᾭ;exact (ὴ (F u▸ᾇ)).1
        have 𝓖 : ∃ 𝓎 : Fin (n+1),T.Adj 𝓎 t∧x∈(i 𝓎 t).biUnion B:=⟨s,q,ᾭ⟩;simp only [c,D,↓reduceIte,𝓖,↓reduceDIte];have ῶ:=ἥ 𝓖
        have 𝓹 : Classical.choose 𝓖=s:=by
          by_contra X
          exact ύ (ᾆ t _ s ῶ.1 q X) ῶ.2 ᾭ
        have 𝒥 : ∀ (𝓎 : Fin (n+1)) (𝒻 : T.Adj 𝓎 t),𝓎=s → cb 𝓎 𝒻 x=cb s q x:=λ 𝓎 𝒻 ᾜ=>by subst ᾜ;rfl
        exact 𝒥 _ _ 𝓹
    have ῧ : ∀ p∈P t,c p=1:=by
      intro p ῄ;have ῆ:=(Ὥ ῄ).2.1
      have Y : ¬ ∃ s : Fin (n+1),T.Adj s t∧p∈(i s t).biUnion B:=by
        rintro ⟨s,q,Ῑ⟩
        exact ύ (ᾑ t s q) Ῑ ῄ
      simp only [c,ῆ,↓reduceIte,Y,↓reduceDIte]
    have Ὴ : ∀ x∈d t,∀ y∈d t,c x=c y:=by
      by_contra Y
      push Not at Y
      apply 𝓝.1
      refine ⟨c,λ f ᾔ => ?_⟩
      by_cases 𝓢 : f=d t
      · exact 𝓢▸Y
      · by_cases I : #f=2∧v∈f
        · have ⟨x, u, ῖ, O⟩:=ᾌ f ᾔ I; by_cases ᾙ : u=t
          · subst ᾙ; exact ⟨v, I.2, x, O ▸ Ὢ, by rw [ᾫ, ῧ x ῖ]; decide⟩
          · have ⟨s,q,ῡ⟩:=ᾃ t u ᾙ
            have ᾎ : f∈(r s t).edges:=ἳ _ (ὰ ⟨x,ὺ ⟨u,ῡ,ῖ⟩,O⟩);have ⟨a,ᾪ,b,Έ,N⟩:=hcb_prop s q f ᾎ
            exact ⟨a,ᾪ,b,Έ,by rw [Q s q a ((r s t).edge_sub f ᾎ ᾪ),Q s q b ((r s t).edge_sub f ᾎ Έ)];exact N⟩
        · let u:=J ⟨f,Ὦ ⟨ᾔ,I⟩⟩; have 𝓨 : d u=f:=by simp [d,u]
          have ⟨s,q,ῡ⟩:=ᾃ t u (λ h=>𝓢 (by rw [← 𝓨,h]));have ῌ : f∈(r s t).edges:=ἲ _ (ὰ ⟨u,ῡ,𝓨⟩);have ⟨a,ᾪ,b,Έ,N⟩:=hcb_prop s q f ῌ
          exact ⟨a,ᾪ,b,Έ,by rw [Q s q a ((r s t).edge_sub f ῌ ᾪ),Q s q b ((r s t).edge_sub f ῌ Έ)];exact N⟩
    have ⟨𝓷,𝔭⟩:=ὼ (by have:=ᾠ t;omega : 0 < #(B t))
    have ᾱ : 𝓷∈d t:=Ἢ (F t▸𝔭);refine ⟨c 𝓷,λ s q => ?_,λ Ῥ => ?_,λ ⟨p,ῄ⟩ => ?_⟩
    · have Ώ:=(j s t q).2.2.2
      have 𝓈 : o s(s,t)∈(r s t).verts:=Ἣ ((ᾒ t s q _ (F t▸ή ⟨(j s t q).2.1,Ώ⟩)).mpr rfl);rw [← hcb_p s q,← Q s q _ 𝓈];exact Ὴ _ Ώ 𝓷 ᾱ
    · rw [← ᾫ];exact (Ὴ v (Ὥ Ῥ).2 𝓷 ᾱ).symm
    · rw [← ῧ p ῄ];exact (Ὴ p (Ὥ ῄ).1 𝓷 ᾱ).symm
  have ῐ : ∀ t : Fin (n+1),∃ ᾥ : Fin 2,(∀ s : Fin (n+1),T.Adj s t → ∀ γ : Fin 2,H s t γ → γ = ᾥ)∧(t∈M → ᾥ=0)∧((P t).Nonempty → ᾥ=1):=by
    intro t
    let 𝓠 : Fin (n+1) → Fin 2:=λ s => if h : T.Adj s t then Classical.choose (ᾄ s t h) else 0
    have 𝓻 : ∀ s : Fin (n+1),T.Adj s t → H s t (𝓠 s):=λ s h=>by simp [𝓠,h,↓reduceDIte];exact ἥ (ᾄ s t h)
    have ⟨ᾥ,𝒰,𝒿,Ῠ⟩:=ᾗ t 𝓠 𝓻;refine ⟨ᾥ,λ 𝓕 𝓁 γ 𝕂 => ?_,𝒿,Ῠ⟩;let 𝓟 : Fin (n+1) → Fin 2:=λ s=>if s=𝓕 then γ else 𝓠 s
    have 𝔟 : ∀ s : Fin (n+1),T.Adj s t → H s t (𝓟 s):=λ s h=>by dsimp [𝓟];split_ifs with ῥ; exact ῥ▸𝕂; exact 𝓻 s h
    have ⟨𝒱,Ᾱ,𝔂,𝒦⟩:=ᾗ t 𝓟 𝔟;have 𝓙 : γ = 𝒱:=by simpa [𝓟] using Ᾱ 𝓕 𝓁
    rw [𝓙];have 𝓪:=F t▸ή ⟨(j 𝓕 t 𝓁).2.1,(j 𝓕 t 𝓁).2.2.2⟩;have ⟨z,𝔘,𝓣⟩:=Ὗ (by have:=ᾠ t;omega : 1 < #(B t)) (o s(𝓕,t))
    rcases ὶ 𝔘 with 𝓮 | 𝔪
    · rw [𝒦 ⟨z,𝓮⟩,Ῠ ⟨z,𝓮⟩]
    · rcases Ὧ 𝔪 with ⟨Z,𝔜,rfl⟩
      have 𝒶:=(Ὥ 𝔜).2.symm;have 𝒽 : Z≠𝓕:=λ h=>𝓣 (by rw [h,ἒ])
      have ᾦ:=Ᾱ Z 𝒶;simp [𝓟,𝒽,↓reduceIte] at ᾦ;exact ᾦ.symm.trans (𝒰 Z 𝒶)
  choose cNode hcNode_br hcNode_M hcNode_P using ῐ
  have ῃ : ∀ s t : Fin (n+1),T.Adj s t → cNode s≠cNode t:=by
    intro s t q;have ⟨α,c,ᾍ,ᾫ,𝓧⟩:=ᾄ s t q;have 𝒹:=hcNode_br t s q α ⟨c,ᾍ,ᾫ,𝓧⟩
    have ᾕ : ∀ x∈d s,x≠o s(s,t) → c x=cNode s:=by
      intro x ῴ 𝓱;by_cases D : x=v
      · subst D;rw [ᾫ,hcNode_M s (Ὦ ⟨ἷ s,ῴ⟩)]
      · have 𝓔:=F s▸ή ⟨D,ῴ⟩
        rcases ὶ 𝓔 with ῠ | 𝔈
        · have ᾎ : {v,x}∈(r s t).edges:=ἳ _ (ὰ
              ⟨x,ὺ ⟨s,Ὦ ⟨ἷ s,(è A q).2.1⟩,ῠ⟩,rfl⟩)
          have ⟨a,ᾪ,b,Έ,N⟩:=ᾍ {v,x} ᾎ
          have Ὼ : c x ≠ 0 := by simp only [Ἥ, ἰ] at ᾪ Έ; rcases ᾪ with rfl | rfl <;> rcases Έ with rfl | rfl <;> [exact (N rfl).elim; exact ᾫ ▸ N.symm; exact ᾫ ▸ N; exact (N rfl).elim]
          rw [(by decide : ∀ a : Fin 2, a ≠ 0 → a = 1) _ Ὼ, hcNode_P s ⟨x, ῠ⟩]
        · rcases Ὧ 𝔈 with ⟨u,ΰ,rfl⟩
          have ῡ:=(Ὥ ΰ).2.symm;have ᾙ : u≠t:=λ h=>𝓱 (by rw [h])
          have ᾂ : i u s⊆i s t:=by
            intro w 𝒩;by_contra Y;have 𝒾:=(Ὥ 𝒩).2
            have 𝔖 : T.dist t w < T.dist s w:=by
              have ᾢ:=(è A q).1 w;have ᾦ : ¬ (T.dist s w < T.dist t w):=λ h=>Y (Ὦ ⟨ἷ w,h⟩);omega
            have 𝔧 : w≠s:=λ h=>by subst h;simp at 𝒾
            have ⟨z,⟨𝕐,𝕋⟩,Ὲ⟩:=(ç A w).2 s 𝔧.symm;have 𝔴 : u=z:=Ὲ u ⟨ῡ,by rwa [SimpleGraph.dist_comm (u:=w) (v:=u),SimpleGraph.dist_comm (u:=w) (v:=s)]⟩
            have 𝔞 : t=z:=Ὲ t ⟨q.symm,by rwa [SimpleGraph.dist_comm (u:=w) (v:=t),SimpleGraph.dist_comm (u:=w) (v:=s)]⟩
            exact ᾙ (𝔴.trans 𝔞.symm)
          have 𝒞 : ů (r u s) (r s t):=by
            constructor
            · intro a ᾪ
              rcases ά ᾪ with rfl | 𝔩
              · exact Ὣ
              · have ⟨w,𝒩,𝔓⟩:=ό 𝔩
                exact Ἣ (ὺ ⟨w,ᾂ 𝒩,𝔓⟩)
            · intro f ᾔ
              rcases ὶ ᾔ with ᾮ | ᾰ
              · rcases Ὧ ᾮ with ⟨w,𝒩,rfl⟩
                exact ἲ _ (ὰ ⟨w,ᾂ 𝒩,rfl⟩)
              · rcases Ὧ ᾰ with ⟨p,ῄ,rfl⟩
                have ⟨w,𝒩,𝔇⟩:=ό ῄ;exact ἳ _ (ὰ ⟨p,ὺ ⟨w,ᾂ 𝒩,𝔇⟩,rfl⟩)
          rw [ἒ];exact hcNode_br s u ῡ (c (o s(u,s))) (⟨c,À 𝒞 ᾍ,ᾫ,rfl⟩)
    have ⟨x,ᾋ,y,𝕎,𝒬⟩:=ᾍ (d s) (ἲ _ (ὰ ⟨s,Ὦ ⟨ἷ s,(è A q).2.1⟩,rfl⟩));intro ᾜ;have 𝓼 : c (o s(s,t))=cNode s:=by rw [𝓧,𝒹,ᾜ]
    have 𝔠 : c x=cNode s:=by
      by_cases h : x=o s(s,t)
      · exact h▸𝓼
      · exact ᾕ x ᾋ h
    have 𝔳 : c y=cNode s:=by
      by_cases h : y=o s(s,t)
      · exact h▸𝓼
      · exact ᾕ y 𝕎 h
    exact 𝒬 (𝔠.trans 𝔳.symm)
  let σ : Fin (n+1) → Bool:=λ t=>decide (cNode t=1)
  refine ⟨n,T,inferInstance,v,o,P,M,σ,A,?_,?_,?_,ᾴ,𝒟,ῲ,ᾞ,ᾶ,ᾠ,by omega,ῦ,𝓚⟩
  · intro ᾐ Ᾰ ᾘ ΐ
    have X:=ῃ ᾐ Ᾰ ᾘ;dsimp [σ] at ΐ;generalize cNode ᾐ=a at X ΐ;generalize cNode Ᾰ=b at X ΐ;fin_cases a <;> fin_cases b <;> first | exact ἢ rfl X | exact ἢ ΐ (by decide)
  · intro t Ῥ
    dsimp [σ];rw [hcNode_M t Ῥ];rfl
  · intro t 𝔒
    dsimp [σ];rw [hcNode_P t 𝔒];rfl
lemma ć (G : ū) : ų G↔InRecC2 G:=by
  refine ⟨?_,λ h=>(ü h).1⟩
  suffices ∀ m : ℕ,∀ H : ū,#H.verts ≤ m → ų H → InRecC2 H by
    exact this #G.verts G ἠ
  intro m;induction m with
  | zero =>
    intro H ᾁ n;have:=É (by omega) n.1;omega
  | succ m ᾅ =>
    intro H ᾁ n;let c : Ζ := H.verts.filter (λ x=>3 ≤ vertexDeg H x);by_cases W : #c ≤ 1
    ·
      apply InRecC2.base
      by_cases ᾍ : #c=0
      · left
        apply Ą n.1
        intro x K;by_contra hgt;have J : x∈c:=Ὦ ⟨K,by omega⟩
        have ᾃ:=ώ ⟨x,J⟩;omega
      · right
        have B : #c=1:=by omega
        have ⟨v,i⟩:=Ὂ.mp B;have ⟨ᾂ,p⟩:=Ὥ (𝕚 i▸Ἧ v);apply Ć n.1 ᾂ p;intro x K Y;have ᾈ:=Ë (by omega) n.1 K
        have ᾄ : vertexDeg H x ≤ 2:=by
          by_contra hgt
          have g : x∈c:=Ὦ ⟨K,by omega⟩
          rw [i,ἰ] at g;exact Y g
        omega
    ·
      have ⟨a,ᾉ,b,ᾋ,M⟩:=one_lt_card.mp (by omega : 1 < #c)
      have ⟨U,o⟩:=Ὥ ᾉ;have ⟨r,t⟩:=Ὥ ᾋ;have ⟨X,A,s,C,D⟩:=n.2 a U b r M;have I:=Ê (by omega) n.1 A ⟨a,s⟩ ⟨b,ὸ ⟨r,C⟩⟩
      have d : #(edgeCut H X)=2:=by omega
      have N : 2 ≤ #X:=by
        by_contra hlt
        have B : #X=1:=by have:=ώ ⟨a,s⟩;omega
        have ⟨x,f⟩:=Ὂ.mp B;have ᾀ:=ἰ.mp (f▸s);subst ᾀ
        have u : edgeCut H {a}=H.edges.filter (λ e=>a∈e):=by
          ext e;simp only [edgeCut,ἧ]
          constructor
          · rintro ⟨k,⟨z,q⟩,_⟩;rw [Ἦ,ἰ] at q;exact ⟨k,q.2▸q.1⟩
          · rintro ⟨k,R⟩
            refine ⟨k,⟨a,έ ⟨R,Ἧ a⟩⟩,?_⟩
            have ⟨w,F,S⟩:=Ὗ (by have:=𝕙 H e k;omega : 1 < #e) a
            exact ⟨w,έ ⟨F,ὸ ⟨𝕘 H e k F,by simp [S]⟩⟩⟩
        rw [f,u] at d;rw [vertexDeg] at o;omega
      have T : 2 ≤ #(H.verts \ X):=by
        by_contra hlt
        have E:=ὸ ⟨r,C⟩;have B : #(H.verts \ X)=1:=by have:=ώ ⟨b,E⟩;omega
        have ⟨y,j⟩:=Ὂ.mp B;have L:=ἰ.mp (j▸E);subst L
        have u : edgeCut H {b}=H.edges.filter (λ e=>b∈e):=by
          ext e;simp only [edgeCut,ἧ]
          constructor
          · rintro ⟨k,⟨z,q⟩,_⟩;rw [Ἦ,ἰ] at q;exact ⟨k,q.2▸q.1⟩
          · rintro ⟨k,Z⟩
            refine ⟨k,⟨b,έ ⟨Z,Ἧ b⟩⟩,?_⟩
            have ⟨w,F,V⟩:=Ὗ (by have:=𝕙 H e k;omega : 1 < #e) b
            exact ⟨w,έ ⟨F,ὸ ⟨𝕘 H e k F,by simp [V]⟩⟩⟩
        rw [← Ì H A,j,u] at d;rw [vertexDeg] at t;omega
      have ⟨ᾌ,ᾊ,P,Q,ᾇ,ᾆ,O⟩:=Ā n A N T d;exact InRecC2.split (ᾅ ᾌ (by omega) P) (ᾅ ᾊ (by omega) Q) O
lemma Ĉ (G : ū) (a : ų G) : #G.edges=#G.verts:=(ü ((ć G).mp a)).2
lemma ĉ {M D G : ū} {e : Ζ} {v : ℕ}
    {A S : Fin 2 → Ζ} (a : Ÿ 2 M D G e v A S)
    (J : #(S 0)=1∨#(S 1)=1) :
    ż M D G:=by
  classical
  have t : ∀ c b:Fin 2,c≠b → #(S c)=1 → ż M D G:=by
    intro c b V F;have ⟨s,l⟩:=Ὂ.mp F;have H:=((𝕕 a) c).2 (𝕚 l▸Ἧ s);have B:=a.2.1;have O:=(Ὥ (a.2.2.2.2.2.2.1.symm▸ὰ ⟨c,ἷ c,rfl⟩)).1;have N:=(Ὥ (a.2.2.2.2.2.2.1.symm▸ὰ ⟨b,ἷ b,rfl⟩)).1
    have L : 𝕢 v (A c)≠𝕢 v (A b):=λ h=>V (a.2.2.2.2.1 (by
      have:=Ἓ (λ u=>Finset.erase u v) h;simpa [ὕ ((𝕗 a) c).1,ὕ ((𝕗 a) b).1] using this))
    have C:=𝕘 M e a.2.2.1 H;have y : s∉D.verts.erase v:=λ h=>ύ B C (Ἢ h)
    have i : S c∪S b=e:=by
      have R:=a.2.2.2.2.2.2.2.2.1;rw [← R];ext x;simp only [ἴ,ἶ,ἷ,true_and];constructor
      · rintro (h | h);exact ⟨c,h⟩;exact ⟨b,h⟩
      · rintro ⟨j,Y⟩
        have : j=c∨j=b:=by fin_cases c <;> fin_cases b <;> fin_cases j <;> simp_all
        rcases this with rfl | rfl <;> [exact Ἑ Y;exact Ἒ Y]
    have d : (if decide (s∈S b) then 𝕢 s (ὀ e s) else e.erase s)=S b:=by
      ext x
      by_cases p : s∈S b
      · simp only [p,decide_true,↓reduceIte,Ἥ,ἱ]
        constructor
        · rintro (rfl | ⟨k,K⟩)
          · exact p
          · have : x∈S c∪S b:=𝕚 i▸K
            rcases ὶ this with I | P
            · rw [l,ἰ] at I;exact (k I).elim
            · exact P
        · intro U
          by_cases k : x=s
          · exact Ἑ k
          · exact Ἒ ⟨k,((𝕕 a) b).2 U⟩
      · simp only [p,decide_false,ἀ,↓reduceIte,ἱ]
        constructor
        · rintro ⟨k,K⟩
          have : x∈S c∪S b:=𝕚 i▸K;rcases ὶ this with I | P
          · rw [l,ἰ] at I;exact (k I).elim
          · exact P
        · intro U
          exact ⟨λ h=>p (h▸U),((𝕕 a) b).2 U⟩
    refine ⟨B,e,𝕢 v (A b),s,v,s,decide (s∈S b),a.2.2.1,N,H,Ὣ,Ἲ s M.verts,y,?_,?_⟩
    · rw [(𝕔 a)]
      ext x;simp only [ἴ,Ἥ,ἱ]
      by_cases k : x=s
      · subst k;simp [C]
      · simp [k]
    ·
      have r : ∀ f : Ζ,(if s∈f then 𝕢 s (ὀ f s) else f)=f:=λ f=>by
        split_ifs with h
        · exact insert_erase h
        · rfl
      have E : D.edges.erase (𝕢 v (A b)) =
          𝕢 (𝕢 v (A c)) (D.edges.filter (λ f=>v∉f)):=by
        ext f
        simp only [ἱ,Ἥ,ἧ];constructor
        · rintro ⟨Q,w⟩
          by_cases m : v∈f
          · left
            rcases Ὧ ((𝕖 a)▸Ὦ ⟨w,m⟩) with ⟨j,-,rfl⟩;have : j=c∨j=b:=by fin_cases c <;> fin_cases b <;> fin_cases j <;> simp_all
            rcases this with rfl | rfl
            · rfl
            · exact (Q rfl).elim
          · exact Ἒ ⟨w,m⟩
        · rintro (rfl | ⟨w,m⟩)
          · exact ⟨L,O⟩
          · exact ⟨λ h=>m (h▸Ὣ),w⟩
      have z : (if decide (s∈S b) then 𝕢 s ((ὀ e s)∪((𝕢 v (A b)).erase v))
            else (ὀ e s)∪((𝕢 v (A b)).erase v))=S b∪A b:=by
        rw [ὕ ((𝕗 a) b).1];by_cases p : s∈S b
        · simp [p,decide_true,↓reduceIte] at d ⊢
          rw [← d,Finset.insert_union]
        · simp only [p,decide_false,ἀ,↓reduceIte] at d ⊢
          rw [← d]
      rw [(𝕓 a)];rw [z,E,image_insert];simp_rw [r]
      have q : (D.edges.filter (λ f=>v∉f)).image (λ f=>if v∈f then 𝕢 s (ὀ f v) else f) =
          D.edges.filter (λ f=>v∉f):=by
        ext f;simp only [Ἡ,ἧ]
        constructor
        · rintro ⟨g,⟨W,X⟩,rfl⟩;simp [X,W]
        · rintro ⟨w,m⟩;exact ⟨f,⟨w,m⟩,by simp [m]⟩
      rw [image_id',q]
      have n : (if v∈𝕢 v (A c) then 𝕢 s ((𝕢 v (A c)).erase v) else 𝕢 v (A c)) =
          S c∪A c:=by
        simp [ὕ ((𝕗 a) c).1,l]
      rw [n]
      have o : univ.image (λ j : Fin 2=>S j∪A j)={S c∪A c,S b∪A b}:=by
        ext f;simp only [Ἡ,ἷ,true_and,Ἥ,ἰ]
        constructor
        · rintro ⟨j,rfl⟩
          have : j=c∨j=b:=by fin_cases c <;> fin_cases b <;> fin_cases j <;> simp_all
          rcases this with rfl | rfl <;> [exact Ἑ rfl;exact Ἒ rfl]
        · rintro (rfl | rfl) <;> [exact ⟨c,rfl⟩;exact ⟨b,rfl⟩]
      rw [o];ext f;simp only [ἴ,Ἥ,ἰ];tauto
  rcases J with I | P
  · exact t 0 1 (by decide) I
  · exact t 1 0 (by decide) P
lemma Ċ (f : ℕ → Bool) : ∀ k, ∃ m < 2^k, ∀ i < k, m.testBit i = f i
  | 0 => ⟨0, by decide, by omega⟩
  | k+1 =>
    let ⟨m, hm, h⟩ := Ċ f k
    ⟨m ||| (if f k then 2^k else 0),
      Nat.or_lt_two_pow (lt_trans hm (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k)))
        (by split_ifs <;> [exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k); exact Nat.two_pow_pos _]),
      λ i b => by
        rw [Nat.testBit_lor]
        by_cases e : i = k
        · subst e; rw [Nat.testBit_lt_two_pow hm]; split_ifs with hfk <;> simp [hfk]
        · have a : i < k := by omega
          rw [h i a]; split_ifs <;> simp [ἡ e]⟩
lemma ċ (G : ū) (d : List ℕ)
    (F : ∀ x ∈ G.verts, x ∈ d)
    (J : ∀ m ∈ List.range (2^d.length), ∃ e ∈ G.edges,
      (∀ x ∈ e, m.testBit (d.idxOf x) = true) ∨ (∀ x ∈ e, m.testBit (d.idxOf x) = false))
    (L : ∀ v ∈ G.verts, ∃ e ∈ G.edges, v ∈ e)
    (K : ∀ e ∈ G.edges, ∃ m ∈ List.range (2^d.length),
      ∀ f ∈ G.edges.erase e, ∃ x ∈ f, ∃ y ∈ f, m.testBit (d.idxOf x) ≠ m.testBit (d.idxOf y))
    (N : ∀ x ∈ G.verts, ∀ y ∈ G.verts, x ≠ y → ∃ U ∈ G.verts.powerset, x ∈ U ∧ y ∉ U ∧ #(edgeCut G U) ≤ 2) :
    ų G := by
  refine ⟨⟨?_, λ H ⟨⟨hHV, hHE⟩, hne⟩ => ?_⟩, λ x k y o g => ?_⟩
  · rintro ⟨c, A⟩
    have ⟨m, r, p⟩:=Ċ (λ i => decide (c (d.getD i 0) = 1)) d.length
    have ⟨e, q, n⟩:=J m (List.mem_range.mpr r)
    have ⟨x, k, y, o, g⟩:=A e q
    have D : ∀ z ∈ e, m.testBit (d.idxOf z) = decide (c z = 1) := λ z I => by
      have B := ἄ.mpr (F z (𝕘 G e q I))
      rw [p _ B, List.getD_eq_getElem _ _ B, ἅ]
    have hx' := D x k; have hy' := D y o
    rcases n with C | l
    · rw [C x k] at hx'; rw [C y o] at hy'
      exact g (by have := of_decide_eq_true hx'.symm; have := of_decide_eq_true hy'.symm; omega)
    · rw [l x k] at hx'; rw [l y o] at hy'
      have := of_decide_eq_false hx'.symm; have := of_decide_eq_false hy'.symm
      exact g (ἣ (by omega))
  · by_cases j : H.edges = G.edges
    · exfalso; apply hne.resolve_right (not_not.mpr j)
      exact ὣ hHV λ v M => let ⟨e, q, hve⟩ := L v M; 𝕘 H e (by rw [j]; exact q) hve
    · have ⟨e, t, s⟩:=Ὕ (ὡ.mpr ⟨hHE, j⟩)
      have ⟨m, _, r⟩:=K e t
      refine Á (G := delEdge G e) ⟨hHV, λ f l => ή ⟨λ h => s (by rw [← h]; exact l), hHE l⟩⟩
        ⟨λ x => if m.testBit (d.idxOf x) then 1 else 0, λ f l => ?_⟩
      have ⟨x, k, y, o, g⟩:=r f l
      exact ⟨x, k, y, o, λ h => g (by cases a : m.testBit (d.idxOf x) <;> cases b : m.testBit (d.idxOf y) <;> simp [a, b] at h ⊢)⟩
  · have ⟨U, E, u, w, A⟩:=N x k y o g
    exact ⟨U, Ἰ.mp E, u, w, A⟩
lemma Č : ų Β :=
  ċ Β [0,1,2,3,4,5,6,7] (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
def č (G : ū) : Prop:=∃ z∈G.verts,∃ f∈G.edges,∃ a b : Ζ,a.Nonempty∧b.Nonempty∧Disjoint a b∧a∪b=G.verts.erase z∧(∀ g∈G.edges.erase f,¬ ((g∩a).Nonempty∧(g∩b).Nonempty))∧(∀ c : ℕ → Fin 2,ŭ (delEdge G f) 2 c → ∀ x∈f,c x=c z)
lemma Ď {G H : ū} (d : Ŭ G H) (p : Ż G) :
    Ż H:=by
  have ⟨φ,a,g,l⟩:=d;have ⟨u,n,R,k,i,b,j⟩:=p;refine ⟨φ u,g▸Ἠ φ n,𝕛 R φ,?_,?_,?_,?_⟩
  · intro h
    have ⟨r,c,f⟩:=Ὧ h;exact k (a (b▸Ἣ c) n f▸c)
  · rwa [Ὄ (a.mono (λ x o=>b▸Ἣ o))]
  · rw [← g,b,image_insert]
  · rw [← l,j,image_insert,ὓ]
    congr 1;ext e
    simp only [Ἡ,Ἅ];constructor
    · rintro ⟨r,c,rfl⟩
      exact ⟨φ r,⟨r,c,rfl⟩,by ext x;simp⟩
    · rintro ⟨y,⟨r,c,rfl⟩,rfl⟩
      exact ⟨r,c,by ext x;simp⟩
lemma ď {G H : ū} (Y : Ŭ G H) (ᾍ : č G) :
    č H:=by
  have ⟨φ,d,W,I⟩:=Y;have ⟨z,ᾎ,f,ᾆ,ᾂ,ᾃ,B,C,S,e,m,ᾁ⟩:=ᾍ
  have k : ᾂ⊆G.verts:=λ x ᾅ =>
    Ἢ (e▸ἲ ᾃ ᾅ)
  have l : ᾃ⊆G.verts:=λ x ᾅ =>
    Ἢ (e▸ἳ ᾂ ᾅ)
  refine ⟨φ z,W▸Ἠ φ ᾎ,f.image φ,I▸Ἠ _ ᾆ,ᾂ.image φ,ᾃ.image φ,B.image φ,C.image φ,?_,?_,?_,?_⟩
  · rw [Ἳ]
    intro y ᾈ ᾇ;rcases Ὧ ᾈ with ⟨M,p,rfl⟩;have ⟨O,q,T⟩:=Ὧ ᾇ;exact ύ S p (d (l q) (k p) T▸q)
  · rw [← image_union,e,← W]
    ext y;simp only [Ἡ,ἱ]
    constructor
    · rintro ⟨x,⟨ᾌ,r⟩,rfl⟩
      exact ⟨λ h=>ᾌ (d r ᾎ h),x,r,rfl⟩
    · rintro ⟨ᾉ,x,r,rfl⟩
      exact ⟨x,⟨λ h=>ᾉ (h▸rfl),r⟩,rfl⟩
  · intro ᾖ ᾊ o
    have ⟨i,s⟩:=ὴ ᾊ;rw [← I] at s;rcases Ὧ s with ⟨g,j,rfl⟩;have n : g≠f:=λ h=>i (h▸rfl);have ⟨⟨ᾓ,D⟩,⟨ᾏ,E⟩⟩:=o;have ⟨ᾀ,Q⟩:=ὲ D;have ⟨U,X⟩:=ὲ E;rcases Ὧ ᾀ with ⟨M,u,rfl⟩;have ⟨ᾕ,A,N⟩:=Ὧ Q;rcases Ὧ U with ⟨O,v,rfl⟩;have ⟨ᾔ,t,V⟩:=Ὧ X;have L:=d (k A) (𝕘 G g j u) N▸A;have K:=d (l t) (𝕘 G g j v) V▸t
    exact m g (ή ⟨n,j⟩)
      ⟨⟨M,έ ⟨u,L⟩⟩,⟨O,έ ⟨v,K⟩⟩⟩
  · intro c ᾑ y ᾒ
    rcases Ὧ ᾒ with ⟨x,ᾋ,rfl⟩
    have hc' : ŭ (delEdge G f) 2 (λ w=>c (φ w)):=by
      intro g ᾐ;have ⟨n,j⟩:=ὴ ᾐ
      have i : 𝕛 g φ ≠ 𝕛 f φ := by
        intro Z;apply n;ext a;constructor
        · intro J
          have : φ a∈𝕛 f φ := Z▸Ἠ φ J;have ⟨b,P,F⟩:=Ὧ this;exact d (𝕘 G f ᾆ P) (𝕘 G g j J) F▸P
        · intro J
          have : φ a∈𝕛 g φ := 𝕚 Z▸Ἠ φ J;have ⟨b,R,F⟩:=Ὧ this;exact d (𝕘 G g j R) (𝕘 G f ᾆ J) F▸R
      rcases ᾑ (𝕛 g φ) (ή ⟨i,I▸Ἠ _ j⟩) with
        ⟨ᾓ,D,ᾏ,E,ᾄ⟩
      rcases Ὧ D with ⟨M,p,rfl⟩;rcases Ὧ E with ⟨O,q,rfl⟩;exact ⟨M,p,O,q,ᾄ⟩
    exact ᾁ (λ w=>c (φ w)) hc' x ᾋ
lemma Đ {D E G : ū}
    (hj : ż D E G) (ᾦ : ų D) (ᾨ : ų E) :
    č G:=by
  have ⟨ᾅ,Q,P,B,C,z,ᾇ,ᾏ,ᾐ,Y,ᾋ,ᾉ,ᾎ,ᾒ,W⟩:=hj;set ê₁ : Ζ → Ζ := λ f=>if B∈f then 𝕢 z (ὀ f B) else f;set ê₂ : Ζ → Ζ := λ f=>if C∈f then 𝕢 z (ὀ f C) else f;set i : Ζ := (ὀ Q B)∪(ὀ P C);set k : Ζ := if ᾇ then 𝕢 z i else i;set ᾃ : Ζ := D.verts.erase B;set ᾀ : Ζ := E.verts.erase C;have ᾔ : B∈D.verts:=𝕘 D Q ᾏ Y;have ᾕ : C∈E.verts:=𝕘 E P ᾐ ᾋ;have ᾘ : 3 ≤ #D.verts:=É (by omega) ᾦ.1
  have ᾗ:=É (by omega) ᾨ.1
  have ᾄ:=ὼ (by rw [ὃ ᾔ];omega)
  have ᾊ:=ὼ (by rw [ὃ ᾕ];omega)
  have j : Disjoint ᾃ ᾀ:=ᾅ.mono (ὖ _ _) (ὖ _ _)
  have ᾌ : ᾃ∪ᾀ=G.verts.erase z:=by
    rw [ᾒ,ὕ (by simp [ᾃ,ᾀ,ᾉ,ᾎ])]
  refine ⟨z,ᾒ▸Ὣ,k,W▸Ὣ,ᾃ,ᾀ,ᾄ,ᾊ,j,ᾌ,?_,?_⟩
  · intro g ᾩ A
    have ⟨ᾖ,ᾓ⟩:=ὴ ᾩ;rw [W] at ᾓ;rcases ὶ ((ά ᾓ).resolve_left ᾖ) with ᾝ | ᾞ
    · rcases Ὧ ᾝ with ⟨f,l,rfl⟩
      have ⟨x,X⟩:=A.2;have ⟨e,t⟩:=ὲ X
      have q : x∈𝕢 z ᾃ:=by
        dsimp [ê₁] at e;split_ifs at e with hv
        · rcases ά e with rfl | ᾑ
          · exact Ὣ
          · exact Ἣ (ή ⟨(ὴ ᾑ).1,𝕘 D f (Ἢ l) (Ἢ ᾑ)⟩)
        · exact Ἣ (ή ⟨λ h=>hv (h▸e),𝕘 D f (Ἢ l) e⟩)
      rcases ά q with rfl | r
      · exact ᾎ t
      · exact ύ j r t
    · rcases Ὧ ᾞ with ⟨f,l,rfl⟩
      have ⟨x,X⟩:=A.1;have ⟨e,r⟩:=ὲ X
      have q : x∈𝕢 z ᾀ:=by
        dsimp [ê₂] at e;split_ifs at e with hv
        · rcases ά e with rfl | ᾑ
          · exact Ὣ
          · exact Ἣ (ή ⟨(ὴ ᾑ).1,𝕘 E f (Ἢ l) (Ἢ ᾑ)⟩)
        · exact Ἣ (ή ⟨λ h=>hv (h▸e),𝕘 E f (Ἢ l) e⟩)
      rcases ά q with rfl | t
      · exact ᾉ r
      · exact ύ j r t
  · intro c ᾧ x X
    have s : ∀ a∈ὀ Q B,c a=c z:=by
      let R : ℕ → Fin 2:=λ w=>if w=B then c z else c w
      have ᾛ : ŭ (delEdge D Q) 2 R:=by
        intro f l
        have ᾈ : ê₁ f∈(delEdge G k).edges:=by
          apply ή
          refine ⟨?_,W▸Ἣ (ἲ _ (Ἠ _ l))⟩
          intro Z;have T : (ὀ P C).Nonempty:=ὼ (by rw [ὃ ᾋ];have:=𝕙 E P ᾐ;omega)
          have ⟨y,V⟩:=T
          have d : y∈ê₁ f:=by
            rw [Z];dsimp [k,i];split_ifs
            · exact Ἣ (ἳ _ V)
            · exact ἳ _ V
          have H:=ή ⟨(ὴ V).1,𝕘 E P ᾐ (Ἢ V)⟩;dsimp [ê₁] at d;split_ifs at d with hv
          · rcases ά d with rfl | K
            · exact ᾎ H
            · exact ύ j
                (ή ⟨(ὴ K).1,𝕘 D f (Ἢ l) (Ἢ K)⟩) H
          · exact ύ j
              (ή ⟨λ h=>hv (h▸d),𝕘 D f (Ἢ l) d⟩) H
        have ⟨a,m,b,F,M⟩:=ᾧ (ê₁ f) ᾈ;dsimp [ê₁] at m F;split_ifs at m F with hv
        · have n : ∀ u∈𝕢 z (ὀ f B),∃ ᾡ∈f,R ᾡ=c u:=by
            intro u ᾚ;rcases ά ᾚ with rfl | I
            · exact ⟨B,hv,by simp [R]⟩
            · exact ⟨u,Ἢ I,by simp [R,(ὴ I).1]⟩
          have ⟨ᾢ,ᾁ,O⟩:=n a m;have ⟨ᾤ,ᾆ,N⟩:=n b F;exact ⟨ᾢ,ᾁ,ᾤ,ᾆ,by rw [O,N];exact M⟩
        · exact ⟨a,m,b,F,by
            have ᾜ : a≠B:=λ h=>hv (h▸m);have ᾟ : b≠B:=λ h=>hv (h▸F);simpa [R,ᾜ,ᾟ] using M⟩
      have o : ¬ (∃ a∈Q,∃ b∈Q,R a≠R b):=by
        intro p;apply ᾦ.1.1;refine ⟨R,λ f l => ?_⟩;by_cases L : f=Q
        · exact L▸p
        · exact ᾛ f (ή ⟨L,l⟩)
      intro a m;by_contra hne;apply o;refine ⟨a,Ἢ m,B,Y,?_⟩;simpa [R,(ὴ m).1] using hne
    have v : ∀ a∈ὀ P C,c a=c z:=by
      let S : ℕ → Fin 2:=λ w=>if w=C then c z else c w
      have ᾠ : ŭ (delEdge E P) 2 S:=by
        intro f l
        have ᾈ : ê₂ f∈(delEdge G k).edges:=by
          apply ή
          refine ⟨?_,W▸Ἣ (ἳ _ (Ἠ _ l))⟩
          intro Z;have U : (ὀ Q B).Nonempty:=ὼ (by rw [ὃ Y];have:=𝕙 D Q ᾏ;omega)
          have ⟨y,V⟩:=U
          have d : y∈ê₂ f:=by
            rw [Z];dsimp [k,i];split_ifs
            · exact Ἣ (ἲ _ V)
            · exact ἲ _ V
          have J:=ή ⟨(ὴ V).1,𝕘 D Q ᾏ (Ἢ V)⟩;dsimp [ê₂] at d;split_ifs at d with hv
          · rcases ά d with rfl | K
            · exact ᾉ J
            · exact ύ j J
                (ή ⟨(ὴ K).1,𝕘 E f (Ἢ l) (Ἢ K)⟩)
          · exact ύ j J
              (ή ⟨λ h=>hv (h▸d),𝕘 E f (Ἢ l) d⟩)
        have ⟨a,m,b,F,M⟩:=ᾧ (ê₂ f) ᾈ;dsimp [ê₂] at m F;split_ifs at m F with hv
        · have n : ∀ u∈𝕢 z (ὀ f C),∃ ᾡ∈f,S ᾡ=c u:=by
            intro u ᾚ;rcases ά ᾚ with rfl | I
            · exact ⟨C,hv,by simp [S]⟩
            · exact ⟨u,Ἢ I,by simp [S,(ὴ I).1]⟩
          have ⟨ᾢ,ᾁ,O⟩:=n a m;have ⟨ᾤ,ᾆ,N⟩:=n b F;exact ⟨ᾢ,ᾁ,ᾤ,ᾆ,by rw [O,N];exact M⟩
        · exact ⟨a,m,b,F,by
            have ᾣ : a≠C:=λ h=>hv (h▸m);have ᾥ : b≠C:=λ h=>hv (h▸F);simpa [S,ᾣ,ᾥ] using M⟩
      have o : ¬ (∃ a∈P,∃ b∈P,S a≠S b):=by
        intro p;apply ᾨ.1.1;refine ⟨S,λ f l => ?_⟩;by_cases L : f=P
        · exact L▸p
        · exact ᾠ f (ή ⟨L,l⟩)
      intro a m;by_contra hne;apply o;refine ⟨a,Ἢ m,C,ᾋ,?_⟩;simpa [S,(ὴ m).1] using hne
    dsimp [k,i] at X;split_ifs at X
    · rcases ά X with rfl | ᾙ
      · rfl
      · rcases ὶ ᾙ with ᾂ | ᾍ
        · exact s x ᾂ
        · exact v x ᾍ
    · rcases ὶ X with ᾂ | ᾍ
      · exact s x ᾂ
      · exact v x ᾍ
lemma đ {G : ū} (h : Α G) :
    Ż G∨č G:=by
  induction h with
  | wheel G a=>exact Ἑ a
  | iso _ hiso ih =>
    rcases ih with a | b
    · exact Ἑ (Ď hiso a)
    · exact Ἒ (ď hiso b)
  | hajos c e d _ _ =>
    exact Ἒ (Đ d (ï _ c) (ï _ e))
def Ē : List (List ℕ):=[[0,2],[0,3],[0,4],[0,5],[1,6],[1,7],[2,3,1],[4,5,6,7]]
def ē (z d : ℕ) (S : List ℕ) : List ℕ := S ++ [0,1,2,3,4,5,6,7].filter (λ b =>
    b != z && !S.contains b &&
    (List.range 8).any (λ c =>
      c != d &&
      let g:=Ē.getD c []
      g.contains b && S.any (λ a=>g.contains a)))
def Ĕ (z b a : ℕ) : List ℕ := ē z b (ē z b (ē z b (ē z b (ē z b (ē z b [a])))))
def ĕ : Bool:=[0,1,2,3,4,5,6,7].all (λ z =>
    (List.range 8).all (λ c =>
      (z == 0 && (c == 6 || c == 7)) || (z == 1 && c == 7) ||
      [0,1,2,3,4,5,6,7].any (λ a =>
        a != z && [0,1,2,3,4,5,6,7].all (λ b=>b == z || (Ĕ z c a).contains b))))
lemma Ė : ¬ Α Β:=by
  intro ᾒ;rcases đ ᾒ with ᾞ | ᾐ
  · have ⟨u,_,R,ᾛ,_,_,ᾇ⟩:=ᾞ
    have B : ∀ e∈obstructionQ.edges,3 ≤ #e → e=R:=by
      intro e ᾘ ᾥ;rw [ᾇ] at ᾘ;rcases ά ᾘ with rfl | O
      · rfl
      · rcases Ὧ O with ⟨r,-,rfl⟩
        have ᾟ : #{u,r} ≤ 2:=ὧ;omega
    have ᾜ:=B {2,3,1} (by decide) (by decide)
    have ᾣ:=B {4,5,6,7} (by decide) (by decide)
    exact ἢ (ᾜ.trans ᾣ.symm) (by decide)
  · rcases ᾐ with ⟨z,ᾢ,f,ᾕ,p,ᾆ,F,G,Z,i,m,o⟩
    have H : ∀ a b : ℕ,a∈obstructionQ.verts.erase z → b∈obstructionQ.verts.erase z → (∃ g∈obstructionQ.edges.erase f,a∈g∧b∈g) → (a∈p↔b∈p):=by
      intro a b ᾈ v ⟨g,ᾡ,y,A⟩;have P:=m g ᾡ;constructor <;> intro h
      · by_contra hb1
        have ᾓ:=(ὶ (𝕚 i▸v)).resolve_left hb1;exact P ⟨⟨a,έ ⟨y,h⟩⟩,⟨b,έ ⟨A,ᾓ⟩⟩⟩
      · by_contra ha1
        have ᾑ:=(ὶ (𝕚 i▸ᾈ)).resolve_left ha1;exact P ⟨⟨b,έ ⟨A,h⟩⟩,⟨a,έ ⟨y,ᾑ⟩⟩⟩
    have ᾌ : ∃ T∈List.range 8,(Ē.getD T []).toFinset=f:=by
      simp only [Ἥ,ἰ] at ᾕ;rcases ᾕ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨0,by decide,by decide⟩
      · exact ⟨1,by decide,by decide⟩
      · exact ⟨2,by decide,by decide⟩
      · exact ⟨3,by decide,by decide⟩
      · exact ⟨4,by decide,by decide⟩
      · exact ⟨5,by decide,by decide⟩
      · exact ⟨6,by decide,by decide⟩
      · exact ⟨7,by decide,by decide⟩
    have ⟨T,j,d⟩:=ᾌ;have n : ∀ J∈List.range 8,(Ē.getD J []).toFinset∈obstructionQ.edges:=by decide
    have s : ∀ ᾗ∈List.range 8,∀ ᾚ∈List.range 8,(Ē.getD ᾗ []).toFinset=(Ē.getD ᾚ []).toFinset → ᾗ=ᾚ:=by decide
    have c : ∀ l S,(∀ x∈S,x∈obstructionQ.verts.erase z∧(l∈p↔x∈p)) → ∀ b∈ē z T S,b∈obstructionQ.verts.erase z∧(l∈p↔b∈p):=by
      intro l S ᾄ b I;unfold ē at I;rcases List.mem_append.mp I with ᾃ | ᾉ
      · exact ᾄ b ᾃ
      · rcases List.mem_filter.mp ᾉ with ⟨ᾏ,q⟩
        simp only [η,bne_iff_ne,ne_eq,ο,ἂ,List.contains_iff_mem] at q;rcases q with ⟨⟨E,-⟩,J,W,N,A,a,Y,y⟩
        have v : b∈obstructionQ.verts.erase z:=ή ⟨E,by
          have : ∀ x∈([0,1,2,3,4,5,6,7] : List ℕ),x∈obstructionQ.verts:=by decide
          exact this b ᾏ⟩
        have ᾎ : (Ē.getD J []).toFinset∈obstructionQ.edges.erase f:=by
          refine ή ⟨λ k=>N (s J W T j (k.trans d.symm)),n J W⟩
        exact ⟨v,(ᾄ a Y).2.trans (H a b (ᾄ a Y).1 v
          ⟨_,ᾎ,ἃ.mpr y,ἃ.mpr A⟩)⟩
    have t : ĕ=true:=by decide
    have ᾋ : z∈([0,1,2,3,4,5,6,7] : List ℕ):=by
      have : ∀ x∈obstructionQ.verts,x∈([0,1,2,3,4,5,6,7] : List ℕ):=by decide
      exact this z ᾢ
    have w : (z=0∧f={4,5,6,7})∨(z=0∧f={2,3,1})∨(z=1∧f={4,5,6,7}):=by
      unfold ĕ at t
      rw [ἁ] at t;have V:=t z ᾋ;rw [ἁ] at V;have C:=V T j;simp only [κ,η,beq_iff_eq,ἂ,bne_iff_ne,ne_eq,ἁ,List.contains_iff_mem] at C;rcases C with ((⟨rfl,rfl | rfl⟩ | ⟨rfl,rfl⟩) | ⟨l,Q,X,M⟩)
      · exact Ἒ (Ἑ ⟨rfl,by rw [← d];decide⟩)
      · exact Ἑ ⟨rfl,by rw [← d];decide⟩
      · exact Ἒ (Ἒ ⟨rfl,by rw [← d];decide⟩)
      · exfalso
        have ᾁ : l∈obstructionQ.verts.erase z:=ή ⟨X,by
          have : ∀ x∈([0,1,2,3,4,5,6,7] : List ℕ),x∈obstructionQ.verts:=by decide
          exact this l Q⟩
        have ᾠ : ∀ x∈([l] : List ℕ),x∈obstructionQ.verts.erase z∧(l∈p↔x∈p):=λ x ᾝ=>by
          rw [List.mem_singleton.mp ᾝ];exact ⟨ᾁ,Iff.rfl⟩
        have hall' : ∀ b∈obstructionQ.verts.erase z,l∈p↔b∈p:=λ b I=>by
          have ᾅ : b∈([0,1,2,3,4,5,6,7] : List ℕ):=by
            have : ∀ x∈obstructionQ.verts,x∈([0,1,2,3,4,5,6,7] : List ℕ):=by decide
            exact this b (Ἢ I)
          exact ((c l _ (c l _ (c l _ (c l _ (c l _ (c l _ ᾠ)))))) b ((M b ᾅ).resolve_left ((ὴ I).1))).2
        have ⟨ᾔ,U⟩:=F;have ⟨ᾖ,ᾀ⟩:=G;exact ύ Z ((hall' ᾖ (i▸ἳ p ᾀ)).mp ((hall' ᾔ (i▸ἲ ᾆ U)).mpr U)) ᾀ
    rcases w with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · let K : ℕ → Fin 2:=λ x=>if x=0∨x=1 then 0 else 1
      have D : ŭ (delEdge Β {4,5,6,7}) 2 K:=by decide
      have k:=o K D 4 (by decide)
      exact ἢ k (by decide)
    · let ᾙ : ℕ → Fin 2:=λ x=>if x=0∨x=6∨x=7 then 0 else 1
      have ᾊ : ŭ (delEdge Β {2,3,1}) 2 ᾙ:=by decide
      have k:=o ᾙ ᾊ 2 (by decide)
      exact ἢ k (by decide)
    · let K : ℕ → Fin 2:=λ x=>if x=0∨x=1 then 0 else 1
      have D : ŭ (delEdge Β {4,5,6,7}) 2 K:=by decide
      have k:=o K D 4 (by decide)
      exact ἢ k (by decide)
lemma ė {b : ū} {e l k : Ζ}
    (o : e∈b.edges) (f : l⊆e) (_hS1 : k⊆e)
    (d : Ź b l k) :
    #(l∩k) ≤ 1:=by
  by_contra hgt
  push Not at hgt
  have ⟨x,j,y,m,n⟩:=one_lt_card.mp hgt;have i:=𝕘 b e o (f (ὲ j).1);have a:=𝕘 b e o (f (ὲ m).1);have ⟨U,p,g,h,_,c⟩:=d x i y a n;apply c;exact ⟨⟨⟨x,έ ⟨(ὲ j).1,g⟩⟩,⟨y,έ ⟨(ὲ m).1,ὸ ⟨a,h⟩⟩⟩⟩,⟨⟨x,έ ⟨(ὲ j).2,g⟩⟩,⟨y,έ ⟨(ὲ m).2,ὸ ⟨a,h⟩⟩⟩⟩⟩
lemma Ę {o k G : ū} {e : Ζ} {v : ℕ} {A S : Fin 2 → Ζ}
    (T : Ÿ 2 o k G e v A S) :
    (∀ x∈o.verts,vertexDeg G x=vertexDeg o x+(if x∈S 0∩S 1 then 1 else 0)) ∧
    (∀ y∈k.verts.erase v,vertexDeg G y=vertexDeg k y):=by
  rcases T with ⟨-,a,ᾑ,ᾓ,N,c,X,d,ᾃ,ᾒ,ᾋ⟩
  have m : ∀ i : Fin 2,A i⊆k.verts.erase v:=by
    intro i y C
    have w : 𝕢 v (A i)∈k.edges:=by
      exact (Ὥ (X▸Ἠ _ (ἷ i))).1
    exact ή ⟨λ h=>(c i).1 (h▸C),𝕘 k _ w (Ἣ C)⟩
  have l : ∀ i : Fin 2,S i⊆o.verts:=λ i=>(d i).2.trans (𝕘 o e ᾑ)
  have D : S 0∪A 0≠S 1∪A 1:=by
    intro U
    have L : A 0=A 1:=by
      ext y;constructor
      · intro C
        have hy':=U▸ἳ _ C
        exact (ὶ hy').resolve_left (λ h =>
          ύ a (l 1 h) (Ἢ (m 0 C)))
      · intro C
        have hy':=𝕚 U▸ἳ _ C
        exact (ὶ hy').resolve_left (λ h =>
          ύ a (l 0 h) (Ἢ (m 1 C)))
    exact ἢ (N L) (by decide)
  have g : ∀ i : Fin 2,S i∪A i∉o.edges:=by
    intro i w;have ⟨y,C⟩:=(c i).2
    exact ύ a (𝕘 o _ w (ἳ _ C))
      (Ἢ (m i C))
  have j : ∀ i : Fin 2,S i∪A i∉k.edges:=by
    intro i w;have ⟨x,ᾅ⟩:=(d i).1;exact ύ a (l i ᾅ) (𝕘 k _ w (ἲ _ ᾅ))
  have r : (univ.image (λ i : Fin 2=>S i∪A i))={S 0∪A 0,S 1∪A 1}:=by
    ext f;simp only [Ἡ,ἷ,true_and,Ἥ,ἰ]
    constructor
    · rintro ⟨i,rfl⟩;fin_cases i <;> simp
    · rintro (rfl | rfl);exact ⟨0,rfl⟩;exact ⟨1,rfl⟩
  constructor
  · intro x ᾅ
    have F : ∀ f∈k.edges,x∉f:=λ f Z b =>
      ύ a ᾅ (𝕘 k f Z b)
    have s : ∀ i : Fin 2,x∉A i:=λ i ᾏ =>
      ύ a ᾅ (Ἢ (m i ᾏ))
    have ᾂ : G.edges.filter (λ f=>x∈f) =
        (o.edges.erase e).filter (λ f=>x∈f) ∪
        ({S 0∪A 0,S 1∪A 1} : Ε).filter (λ f=>x∈f):=by
      rw [ᾋ,r];ext f;simp only [ἧ,ἴ,Ἥ,ἰ];constructor
      · rintro ⟨(z | ᾁ) | ᾀ,b⟩
        · exact Ἑ ⟨z,b⟩
        · exact (F f ᾁ.1 b).elim
        · exact Ἒ ⟨ᾀ,b⟩
      · rintro (⟨z,b⟩ | ⟨ᾀ,b⟩)
        · exact ⟨Ἑ (Ἑ z),b⟩
        · exact ⟨Ἒ ᾀ,b⟩
    have Q : Disjoint ((o.edges.erase e).filter (λ f=>x∈f))
        (({S 0∪A 0,S 1∪A 1} : Ε).filter (λ f=>x∈f)):=by
      rw [Ἳ];intro f Y ᾄ;have V:=Ἢ (Ὥ Y).1;rcases ά (Ὥ ᾄ).1 with rfl | ᾉ
      · exact g 0 V
      · rw [ἰ] at ᾉ;exact g 1 (ᾉ▸V)
    have q : #(({S 0∪A 0,S 1∪A 1} : Ε).filter (λ f=>x∈f)) =
        (if x∈S 0 then 1 else 0)+(if x∈S 1 then 1 else 0):=by
      have ᾌ : (x∈S 0∪A 0)↔x∈S 0:=by simp [s 0]
      have z : (x∈S 1∪A 1)↔x∈S 1:=by simp [s 1]
      rw [filter_insert,filter_singleton];by_cases u : x∈S 0 <;> by_cases p : x∈S 1 <;> simp [ᾌ,z,u,p,D]
    unfold vertexDeg
    rw [ᾂ,ὄ Q,q];by_cases I : x∈e
    · have R : x∈S 0∨x∈S 1:=by
        rw [← ᾃ] at I;have ⟨i,_,ᾇ⟩:=ό I;fin_cases i
        · exact Ἑ ᾇ
        · exact Ἒ ᾇ
      have ᾈ : #((o.edges.erase e).filter (λ f=>x∈f))+1 =
          #(o.edges.filter (λ f=>x∈f)):=by
        have z : (o.edges.erase e).filter (λ f=>x∈f) =
            (o.edges.filter (λ f=>x∈f)).erase e:=by
          ext f;simp only [ἧ,ἱ];tauto
        rw [z,ὂ (Ὦ ⟨ᾑ,I⟩)]
      by_cases u : x∈S 0 <;> by_cases p : x∈S 1
      · simp only [Ἦ,u,p,and_self,↓reduceIte];omega
      · simp only [Ἦ,u,p,and_false,↓reduceIte];omega
      · simp only [Ἦ,u,p,false_and,↓reduceIte];omega
      · exact (R.elim u p).elim
    · have u : x∉S 0:=λ h=>I ((d 0).2 h)
      have p : x∉S 1:=λ h=>I ((d 1).2 h)
      have ᾈ : (o.edges.erase e).filter (λ f=>x∈f)=o.edges.filter (λ f=>x∈f):=by
        ext f;simp only [ἧ,ἱ]
        constructor
        · rintro ⟨⟨-,Z⟩,b⟩;exact ⟨Z,b⟩
        · rintro ⟨Z,b⟩;exact ⟨⟨λ h=>I (h▸b),Z⟩,b⟩
      rw [ᾈ];simp [u,p]
  · intro y C
    have ᾆ:=(ὴ C).1;have ᾊ:=Ἢ C
    have E : ∀ f∈o.edges,y∉f:=λ f Z n =>
      ύ a (𝕘 o f Z n) ᾊ
    have t : ∀ i : Fin 2,y∉S i:=λ i ᾐ =>
      ύ a (l i ᾐ) ᾊ
    have P : G.edges.filter (λ f=>y∈f) =
        (k.edges.filter (λ f=>v∉f)).filter (λ f=>y∈f) ∪
        ({S 0∪A 0,S 1∪A 1} : Ε).filter (λ f=>y∈f):=by
      rw [ᾋ,r];ext f;simp only [ἧ,ἴ,Ἥ,ἰ];constructor
      · rintro ⟨(z | ᾁ) | ᾀ,n⟩
        · exact (E f (Ἢ z) n).elim
        · exact Ἑ ⟨ᾁ,n⟩
        · exact Ἒ ⟨ᾀ,n⟩
      · rintro (⟨ᾁ,n⟩ | ⟨ᾀ,n⟩)
        · exact ⟨Ἑ (Ἒ ᾁ),n⟩
        · exact ⟨Ἒ ᾀ,n⟩
    have O : Disjoint ((k.edges.filter (λ f=>v∉f)).filter (λ f=>y∈f))
        (({S 0∪A 0,S 1∪A 1} : Ε).filter (λ f=>y∈f)):=by
      rw [Ἳ];intro f Y ᾄ;have W:=(Ὥ (Ὥ Y).1).1;rcases ά (Ὥ ᾄ).1 with rfl | ᾉ
      · exact j 0 W
      · rw [ἰ] at ᾉ;exact j 1 (ᾉ▸W)
    have B : k.edges.filter (λ f=>y∈f) =
        (k.edges.filter (λ f=>v∉f)).filter (λ f=>y∈f) ∪
        (k.edges.filter (λ f=>v∈f)).filter (λ f=>y∈f):=by
      ext f;simp only [ἧ,ἴ];tauto
    have M : Disjoint ((k.edges.filter (λ f=>v∉f)).filter (λ f=>y∈f))
        ((k.edges.filter (λ f=>v∈f)).filter (λ f=>y∈f)):=by
      rw [Ἳ];intro f z ᾁ
      exact (Ὥ (Ὥ z).1).2
        (Ὥ (Ὥ ᾁ).1).2
    have J : k.edges.filter (λ f=>v∈f)={𝕢 v (A 0),𝕢 v (A 1)}:=by
      rw [X];ext f;simp only [Ἡ,ἷ,true_and,Ἥ,ἰ];constructor
      · rintro ⟨i,rfl⟩;fin_cases i <;> simp
      · rintro (rfl | rfl);exact ⟨0,rfl⟩;exact ⟨1,rfl⟩
    have K : insert v (A 0)≠insert v (A 1):=by
      intro U
      have L : A 0=A 1:=by
        rw [← ὕ (c 0).1,U,ὕ (c 1).1]
      exact ἢ (N L) (by decide)
    have H : #(({S 0∪A 0,S 1∪A 1} : Ε).filter (λ f=>y∈f)) =
        #(({𝕢 v (A 0),𝕢 v (A 1)} : Ε).filter (λ f=>y∈f)):=by
      have ᾌ : (y∈S 0∪A 0)↔y∈A 0:=by simp [t 0]
      have z : (y∈S 1∪A 1)↔y∈A 1:=by simp [t 1]
      have h0' : (y∈𝕢 v (A 0))↔y∈A 0:=by simp [ᾆ]
      have h1' : (y∈𝕢 v (A 1))↔y∈A 1:=by simp [ᾆ]
      rw [filter_insert,filter_singleton,filter_insert,filter_singleton];by_cases ᾎ : y∈A 0 <;> by_cases ᾍ : y∈A 1 <;> simp [ᾌ,z,h0',h1',ᾎ,ᾍ,D,K]
    unfold vertexDeg
    rw [P,ὄ O,B,ὄ M,J,H]
def ę : ū where
  verts:={0,1,2}
  edges:={{0,1},{1,2},{0,2}}
  edge_sub:=by decide
  edge_card:=by decide
def Ě : ū where
  verts:={0,1,2,3}
  edges:={{0,1},{0,2},{0,3},{1,2,3}}
  edge_sub:=by decide
  edge_card:=by decide
def ě : ū where
  verts:={0,1,2,3,4}
  edges:={{0,1},{1,2},{2,3},{3,4},{0,4}}
  edge_sub:=by decide
  edge_card:=by decide
def Ĝ : ū where
  verts:={0,1,2,3,4}
  edges:={{0,1},{0,2},{0,3},{0,4},{1,2,3,4}}
  edge_sub:=by decide
  edge_card:=by decide
def ĝ : ū where
  verts:={0,1,2,3,4}
  edges:={{0,1},{0,2},{1,3},{2,4},{0,3,4}}
  edge_sub:=by decide
  edge_card:=by decide
def Ğ : ū where
  verts:={0,1,2,3,4,5}
  edges:={{0,1},{0,2},{0,3},{0,4},{0,5},{1,2,3,4,5}}
  edge_sub:=by decide
  edge_card:=by decide
def ğ : ū where
  verts:={0,1,2,3,4,5}
  edges:={{0,1},{0,2},{1,3},{1,4},{1,2,5},{3,4,5}}
  edge_sub:=by decide
  edge_card:=by decide
def Ġ : ū where
  verts:={0,1,2,3,4,5}
  edges:={{0,1},{0,2},{1,3},{2,4},{2,5},{3,4,5}}
  edge_sub:=by decide
  edge_card:=by decide
def ġ : ū where
  verts:={0,1,2,3,4,5}
  edges:={{0,2},{0,3},{1,2},{1,4},{1,5},{2,3,4,5}}
  edge_sub:=by decide
  edge_card:=by decide
def Ģ : ū where
  verts:={0,1,2,3,4,5}
  edges:={{0,2},{0,5},{1,3},{1,4},{1,2,5},{3,4,5}}
  edge_sub:=by decide
  edge_card:=by decide
lemma ģ {G H : ū} {φ : ℕ → ℕ}
    (c : ἑ φ (G.verts : Set ℕ))
    (v : G.edges.image (λ e=>e.image φ)=H.edges)
    {x : ℕ} (w : x∈G.verts) :
    vertexDeg H (φ x)=vertexDeg G x:=by
  unfold vertexDeg
  rw [← v]
  have z : (G.edges.image (λ e=>𝕛 e φ)).filter (λ f => φ x∈f) =
      (G.edges.filter (λ e=>x∈e)).image (λ e=>𝕛 e φ):=by
    ext f;simp only [ἧ,Ἡ]
    constructor
    · rintro ⟨⟨e,o,rfl⟩,q⟩
      have ⟨y,m,r⟩:=Ὧ q;have h:=c (𝕘 G e o m) w r;exact ⟨e,⟨o,h▸m⟩,rfl⟩
    · rintro ⟨e,⟨o,s⟩,rfl⟩
      exact ⟨⟨e,o,rfl⟩,Ἠ φ s⟩
  rw [z,Ὄ];intro p t n u d;have j:=(Ὥ t).1;have l:=(Ὥ u).1;ext a;constructor
  · intro i
    dsimp at d;have : φ a∈𝕛 n φ := d▸Ἠ φ i;have ⟨b,k,g⟩:=Ὧ this;exact c (𝕘 G n l k) (𝕘 G p j i) g▸k
  · intro i
    dsimp at d;have : φ a∈𝕛 p φ := 𝕚 d▸Ἠ φ i;have ⟨b,k,g⟩:=Ὧ this;exact c (𝕘 G p j k) (𝕘 G n l i) g▸k
lemma Ĥ {G H : ū} {φ : ℕ → ℕ}
    (c : ἑ φ (G.verts : Set ℕ))
    (t : G.verts.image φ = H.verts)
    (T : G.edges.image (λ e=>e.image φ)=H.edges)
    {ᾁ X : Ζ} (ᾅ : ᾁ⊆G.verts) (ᾃ : X⊆G.verts)
    (D : Ź G ᾁ X) :
    Ź H (ᾁ.image φ) (X.image φ):=by
  intro ᾒ F ᾑ I E;rw [← t] at F I;rcases Ὧ F with ⟨x,ᾎ,rfl⟩;rcases Ὧ I with ⟨y,ᾍ,rfl⟩;have ᾋ : x≠y:=λ h=>E (h▸rfl);have ⟨U,C,ᾊ,ᾆ,P,J⟩:=D x ᾎ y ᾍ ᾋ;refine ⟨𝕛 U φ,?_,Ἠ φ ᾊ,?_,?_,?_⟩
  · rw [← t];exact ὒ C
  · intro W
    have ⟨u,g,ᾂ⟩:=Ὧ W;exact ᾆ (c (C g) ᾍ ᾂ▸g)
  · have i : edgeCut H (𝕛 U φ)=(edgeCut G U).image (λ e=>𝕛 e φ):=by
      have l : H.verts \ 𝕛 U φ = (G.verts \ U).image φ := by
        rw [← t];ext z;simp only [ἵ,Ἡ];constructor
        · rintro ⟨⟨w,Z,rfl⟩,A⟩
          exact ⟨w,⟨Z,λ q=>A ⟨w,q,rfl⟩⟩,rfl⟩
        · rintro ⟨w,⟨Z,q⟩,rfl⟩
          refine ⟨⟨w,Z,rfl⟩,λ ⟨u,g,huw⟩=>q (c (C g) Z huw▸g)⟩
      ext f
      simp only [edgeCut,ἧ,Ἡ];constructor
      · rintro ⟨L,⟨ᾐ,r⟩,⟨ᾏ,s⟩⟩
        rw [← T] at L;rcases Ὧ L with ⟨e,R,rfl⟩;refine ⟨e,⟨R,?_,?_⟩,rfl⟩
        · have ⟨B,p⟩:=ὲ r
          rcases Ὧ B with ⟨a,d,rfl⟩;have ⟨u,g,j⟩:=Ὧ p;exact ⟨a,έ ⟨d,c (C g) (𝕘 G e R d) j▸g⟩⟩
        · have ⟨B,V⟩:=ὲ s
          rw [l] at V;rcases Ὧ B with ⟨a,d,rfl⟩;have ⟨u,g,j⟩:=Ὧ V;exact ⟨a,έ ⟨d,c (ί g).1 (𝕘 G e R d) j▸g⟩⟩
      · rintro ⟨e,⟨R,⟨a,d⟩,⟨b,k⟩⟩,rfl⟩
        refine ⟨T▸Ἠ _ R,?_,?_⟩
        · exact ⟨φ a,έ ⟨Ἠ φ (ὲ d).1,Ἠ φ (ὲ d).2⟩⟩
        · rw [l]
          exact ⟨φ b,έ ⟨Ἠ φ (ὲ k).1,Ἠ φ (ὲ k).2⟩⟩
    rw [i,Ὄ]
    · exact P
    · intro Y ᾇ ᾀ ᾉ n
      have K:=(Ὥ ᾇ).1;have Q:=(Ὥ ᾉ).1;ext a;constructor
      · intro d
        dsimp at n;have : φ a∈𝕛 ᾀ φ := n▸Ἠ φ d;have ⟨b,k,v⟩:=Ὧ this;exact c (𝕘 G ᾀ Q k) (𝕘 G Y K d) v▸k
      · intro d
        dsimp at n;have : φ a∈𝕛 Y φ := 𝕚 n▸Ἠ φ d;have ⟨b,k,v⟩:=Ὧ this;exact c (𝕘 G Y K k) (𝕘 G ᾀ Q d) v▸k
  · intro O
    apply J
    have o : ∀ S : Ζ,S⊆G.verts → Ŵ H.verts (𝕛 U φ) (𝕛 S φ) → Ŵ G.verts U S:=by
      intro S ᾌ ⟨⟨ᾐ,r⟩,⟨ᾏ,s⟩⟩;have ⟨ᾈ,p⟩:=ὲ r;rcases Ὧ ᾈ with ⟨a,d,rfl⟩;have ⟨u,g,j⟩:=Ὧ p;have ⟨M,N⟩:=ὲ s;rcases Ὧ M with ⟨b,k,rfl⟩;have m : b∉U:=λ ᾄ=>(ί N).2 (Ἠ φ ᾄ);exact ⟨⟨a,έ ⟨d,c (C g) (ᾌ d) j▸g⟩⟩,⟨b,έ ⟨k,ὸ ⟨ᾌ k,m⟩⟩⟩⟩
    exact ⟨o ᾁ ᾅ O.1,o X ᾃ O.2⟩
lemma ĥ (a : ū) (e d : Ζ) (b : Ź a e d) :
    ∀ x∈a.verts,∀ y∈a.verts,x≠y → ∃ U∈a.verts.powerset,x∈U∧y∉U∧#(edgeCut a U)=2∧¬ (Ŵ a.verts U e∧Ŵ a.verts U d):=by
  intro x i y l c;have ⟨U,f,h,k,g,j⟩:=b x i y l c;exact ⟨U,Ἰ.mpr f,h,k,g,j⟩
lemma Ħ {e b a : Ζ}
    (k : e∈Ě.edges) (h : b⊆e) (g : a⊆e) (d : b∪a=e)
    (j : 2 ≤ #b) (i : 2 ≤ #a) (c : Ź Ě b a) : False:=by
  have f : ∀ e∈Ě.edges,∀ b∈e.powerset,∀ a∈e.powerset,b∪a=e → 2 ≤ #b → 2 ≤ #a → ¬ (∀ x∈Ě.verts,∀ y∈Ě.verts,x≠y → ∃ U∈Ě.verts.powerset,x∈U∧y∉U∧#(edgeCut Ě U)=2∧¬ (Ŵ Ě.verts U b∧Ŵ Ě.verts U a)):=by decide
  exact f e k b (Ἰ.mpr h) a (Ἰ.mpr g) d j i
    (ĥ Ě b a c)
lemma ħ {e b a : Ζ}
    (k : e∈Ĝ.edges) (h : b⊆e) (g : a⊆e) (d : b∪a=e)
    (j : 2 ≤ #b) (i : 2 ≤ #a) (c : Ź Ĝ b a) :
    e={1,2,3,4}∧Disjoint b a∧#b=2∧#a=2:=by
  have f : ∀ e∈Ĝ.edges,∀ b∈e.powerset,∀ a∈e.powerset,b∪a=e → 2 ≤ #b → 2 ≤ #a → (∀ x∈Ĝ.verts,∀ y∈Ĝ.verts,x≠y → ∃ U∈Ĝ.verts.powerset,x∈U∧y∉U∧#(edgeCut Ĝ U)=2∧¬ (Ŵ Ĝ.verts U b∧Ŵ Ĝ.verts U a)) → e={1,2,3,4}∧Disjoint b a∧#b=2∧#a=2:=by decide
  exact f e k b (Ἰ.mpr h) a (Ἰ.mpr g) d j i
    (ĥ Ĝ b a c)
lemma Ĩ {e b a : Ζ}
    (k : e∈ĝ.edges) (h : b⊆e) (g : a⊆e) (d : b∪a=e)
    (j : 2 ≤ #b) (i : 2 ≤ #a) (c : Ź ĝ b a) :
    e={0,3,4}∧((b={0,3}∧a={0,4})∨(b={0,4}∧a={0,3})):=by
  have f : ∀ e∈ĝ.edges,∀ b∈e.powerset,∀ a∈e.powerset,b∪a=e → 2 ≤ #b → 2 ≤ #a → (∀ x∈ĝ.verts,∀ y∈ĝ.verts,x≠y → ∃ U∈ĝ.verts.powerset,x∈U∧y∉U∧#(edgeCut ĝ U)=2∧¬ (Ŵ ĝ.verts U b∧Ŵ ĝ.verts U a)) → e={0,3,4}∧((b={0,3}∧a={0,4})∨(b={0,4}∧a={0,3})):=by decide
  exact f e k b (Ἰ.mpr h) a (Ἰ.mpr g) d j i
    (ĥ ĝ b a c)
def ĩ (S : Ζ) : ℕ := (if 0∈S then 1 else 0)+(if 1∈S then 2 else 0)+(if 2∈S then 4 else 0) +
  (if 3∈S then 8 else 0)+(if 4∈S then 16 else 0)+(if 5∈S then 32 else 0)
lemma Ī (S : Ζ) : ĩ S < 64:=by
  unfold ĩ;split_ifs <;> omega
lemma ī (S : Ζ) {i : ℕ} (hi : i < 6) :
    (ĩ S).testBit i=decide (i∈S):=by
  have h : ∀ (b f d a e c : Bool) (j : Fin 6),((if b then 1 else 0)+(if f then 2 else 0)+(if d then 4 else 0) +
       (if a then 8 else 0)+(if e then 16 else 0)+(if c then 32 else 0)).testBit j.1 =
      (match j with | 0=>b | 1=>f | 2=>d | 3=>a | 4=>e | 5=>c):=by decide
  have h':=h (decide (0∈S)) (decide (1∈S)) (decide (2∈S))
    (decide (3∈S)) (decide (4∈S)) (decide (5∈S)) ⟨i,hi⟩
  unfold ĩ
  simp [decide_eq_true_eq] at h';interval_cases i <;> exact h'
lemma Ĭ {A B : Ζ}
    (e : A⊆({0,1,2,3,4,5} : Ζ)) (f : B⊆({0,1,2,3,4,5} : Ζ))
    (b : ĩ A=ĩ B) : A=B:=by
  ext x
  by_cases d : x < 6
  · have c:=ī A d
    rw [b] at c;simpa using (c.symm.trans (ī B d))
  · constructor <;> intro h <;> exfalso
    · have:=e h;simp only [Ἥ,ἰ] at this;omega
    · have:=f h;simp only [Ἥ,ἰ] at this;omega
def ĭ (a b : ℕ) : Bool:=[0,1,2,3,4,5].any (λ i=>a.testBit i && b.testBit i)
def Į (a b : ℕ) : Bool:=[0,1,2,3,4,5].any (λ i=>a.testBit i && !b.testBit i)
def į (u s : ℕ) : Bool:=ĭ s u && Į s u
def İ (a : List ℕ) (u : ℕ) : ℕ := (a.filter (λ e=>į u e)).length
def ı (a b : ℕ) : Bool:=[0,1,2,3,4,5].all (λ i => !a.testBit i || b.testBit i)
def Ĳ (a : ℕ) : ℕ := ([0,1,2,3,4,5].filter (λ i=>a.testBit i)).length
def ĳ (a b e : ℕ) : Bool:=[0,1,2,3,4,5].all (λ i=>(a.testBit i || b.testBit i) == e.testBit i)
def Ĵ (esG : List ℕ) (pred : ℕ → ℕ → ℕ → Bool) : Bool :=
  let b:=(List.range 64).filter (λ u=>İ esG u == 2)
  esG.all (λ e =>
    let a:=(List.range 64).filter (λ s=>ı s e && decide (2 ≤ Ĳ s))
    a.all (λ c =>
      a.all (λ d =>
        if !ĳ c d e then true
        else if [0,1,2,3,4,5].all (λ x=>[0,1,2,3,4,5].all (λ y =>
          x == y || b.any (λ u=>u.testBit x && !u.testBit y && !(į u c && į u d))))
        then pred e c d
        else true)))
lemma ĵ {x : ℕ} : x∈({0,1,2,3,4,5} : Ζ)↔x < 6:=by
  simp only [Ἥ,ἰ];omega
lemma Ķ {A B : Ζ} (g : A⊆({0,1,2,3,4,5} : Ζ)) :
    ĭ (ĩ A) (ĩ B)=true↔(A∩B).Nonempty:=by
  simp only [ĭ,ἂ,η,Finset.Nonempty,Ἦ];constructor
  · rintro ⟨i,f,d,e⟩
    have a : i < 6:=by simp at f;omega
    rw [ī A a,decide_eq_true_eq] at d;rw [ī B a,decide_eq_true_eq] at e;exact ⟨i,d,e⟩
  · rintro ⟨i,b,c⟩
    have a:=ĵ.mp (g b);refine ⟨i,by simp;omega,?_,?_⟩
    · rw [ī A a,decide_eq_true_eq];exact b
    · rw [ī B a,decide_eq_true_eq];exact c
lemma ķ {A B : Ζ} (g : A⊆({0,1,2,3,4,5} : Ζ)) :
    Į (ĩ A) (ĩ B)=true↔(A∩(({0,1,2,3,4,5} : Ζ) \ B)).Nonempty:=by
  simp only [Į,ἂ,η,ο,Finset.Nonempty,Ἦ,ἵ];constructor
  · rintro ⟨i,f,d,e⟩
    have a : i < 6:=by simp at f;omega
    rw [ī A a,decide_eq_true_eq] at d;rw [ī B a,decide_eq_false_iff_not] at e;exact ⟨i,d,ĵ.mpr a,e⟩
  · rintro ⟨i,b,-,c⟩
    have a:=ĵ.mp (g b);refine ⟨i,by simp;omega,?_,?_⟩
    · rw [ī A a,decide_eq_true_eq];exact b
    · rw [ī B a,decide_eq_false_iff_not];exact c
lemma ĸ {U S : Ζ} (a : S⊆({0,1,2,3,4,5} : Ζ)) :
    į (ĩ U) (ĩ S)=true↔Ŵ ({0,1,2,3,4,5} : Ζ) U S:=by
  simp only [į,η,Ŵ,Ķ a,ķ a]
lemma Ĺ {S : Ζ} (f : S⊆({0,1,2,3,4,5} : Ζ)) :
    Ĳ (ĩ S)=#S:=by
  have h : (([0,1,2,3,4,5].filter (λ i=>(ĩ S).testBit i)).toFinset)=S:=by
    ext x
    simp only [ἃ,List.mem_filter];constructor
    · rintro ⟨e,b⟩
      have a : x < 6:=by simp at e;omega
      rw [ī S a,decide_eq_true_eq] at b;exact b
    · intro c
      have a:=ĵ.mp (f c);exact ⟨by simp;omega,by rw [ī S a,decide_eq_true_eq];exact c⟩
  have d : ([0,1,2,3,4,5].filter (λ i=>(ĩ S).testBit i)).Nodup:=List.Nodup.filter _ (by decide)
  unfold Ĳ;rw [← List.toFinset_card_of_nodup d,h]
lemma ĺ {G : ū} {esG : List ℕ} {pred : ℕ → ℕ → ℕ → Bool}
    (d : G.verts={0,1,2,3,4,5})
    (V : esG.Nodup) (I : esG.toFinset=G.edges.image ĩ)
    (n : Ĵ esG pred=true)
    {e k g : Ζ} (O : e∈G.edges) (F : k⊆e) (D : g⊆e)
    (E : k∪g=e) (T : 2 ≤ #k) (R : 2 ≤ #g)
    (z : Ź G k g) :
    pred (ĩ e) (ĩ k) (ĩ g)=true:=by
  have B:=d▸Subset.trans F (𝕘 G e O);have A:=d▸Subset.trans D (𝕘 G e O);have Z:=d▸𝕘 G e O
  have j : ∀ U : Ζ,İ esG (ĩ U)=#(edgeCut G U):=by
    intro U;have L : (esG.filter (λ m=>į (ĩ U) m)).Nodup:=V.filter _
    have J : (esG.filter (λ m=>į (ĩ U) m)).toFinset =
        (edgeCut G U).image ĩ:=by
      ext m
      simp only [ἃ,List.mem_filter,Ἡ];rw [← ἃ,I,Ἡ];constructor
      · rintro ⟨⟨f,l,rfl⟩,c⟩
        refine ⟨f,Ὦ ⟨l,?_⟩,rfl⟩;rw [d];exact (ĸ (d▸𝕘 G f l)).mp c
      · rintro ⟨f,Q,rfl⟩
        have ⟨l,c⟩:=Ὥ Q;rw [d] at c;exact ⟨⟨f,l,rfl⟩,(ĸ (d▸𝕘 G f l)).mpr c⟩
    have C : ἑ ĩ (edgeCut G U : Set (Ζ)):=λ ᾊ X ᾉ Y ᾁ =>
      Ĭ (d▸𝕘 G ᾊ (Ὥ X).1)
        (d▸𝕘 G ᾉ (Ὥ Y).1) ᾁ
    unfold İ
    rw [← List.toFinset_card_of_nodup L,J,Ὄ C]
  have q : ĩ e∈esG:=by
    rw [← ἃ,I];exact Ἠ _ O
  have b : ∀ S : Ζ,S⊆e → 2 ≤ #S → ĩ S∈(List.range 64).filter (λ s=>ı s (ĩ e) && decide (2 ≤ Ĳ s)):=by
    intro S M P;have ᾀ:=Subset.trans M Z;rw [List.mem_filter];refine ⟨List.mem_range.mpr (Ī S),?_⟩;simp only [η,ı,ἁ,κ,ο,decide_eq_true_eq,Ĺ ᾀ];refine ⟨λ i W => ?_,P⟩;have a : i < 6:=by simp at W;omega
    rw [ī S a,ī e a,decide_eq_false_iff_not,decide_eq_true_eq];by_cases h : i∈S
    · exact Ἒ (M h)
    · exact Ἑ h
  have o : ĳ (ĩ k) (ĩ g) (ĩ e)=true:=by
    simp only [ĳ,ἁ,beq_iff_eq];intro i W;have a : i < 6:=by simp at W;omega
    rw [ī k a,ī g a,ī e a];rw [← E];simp
  have p : [0,1,2,3,4,5].all (λ x=>[0,1,2,3,4,5].all (λ y =>
      x == y || ((List.range 64).filter (λ u=>İ esG u == 2)).any
        (λ u=>u.testBit x && !u.testBit y && !(į u (ĩ k) && į u (ĩ g)))))=true:=by
    simp only [ἁ,κ,beq_iff_eq,ἂ,List.mem_filter,List.mem_range,η,ο];intro x ᾆ y ᾈ;by_cases N : x=y
    · exact Ἑ N
    · right
      have r : x < 6:=by simp at ᾆ;omega
      have v : y < 6:=by simp at ᾈ;omega
      have ⟨U,ᾇ,ᾂ,ᾃ,K,H⟩:=z x (d▸ĵ.mpr r) y (d▸ĵ.mpr v) N;refine ⟨ĩ U,⟨Ī U,by rw [j U];exact K⟩,?_,?_⟩
      · rw [ī U r,ī U v,decide_eq_true_eq,decide_eq_false_iff_not]
        exact ⟨ᾂ,ᾃ⟩
      · by_contra c
        simp only [Bool.not_eq_false,η] at c;rw [ĸ B,ĸ A,← d] at c;exact H c
  unfold Ĵ at n
  rw [ἁ] at n;have ᾄ:=n (ĩ e) q;rw [ἁ] at ᾄ;have ᾅ:=ᾄ (ĩ k) (b k F T);rw [ἁ] at ᾅ;have t:=ᾅ (ĩ g) (b g D R);simp only [o,Bool.not_true,ἀ,↓reduceIte,p] at t;exact t
lemma Ļ {e a f : Ζ}
    (m : e∈Ğ.edges) (g : a⊆e) (j : f⊆e) (d : a∪f=e)
    (l : 2 ≤ #a) (k : 2 ≤ #f) (b : Ź Ğ a f) :
    Disjoint a f:=by
  have h:=ĺ (G:=Ğ) (esG:=[3,5,9,17,33,62])
    (pred:=λ _ s0 s1 => !ĭ s0 s1) rfl (by decide) (by decide) (by decide)
    m g j d l k b
  rw [Finset.disjoint_iff_inter_eq_empty,← not_nonempty_iff_eq_empty];intro i;have c:=Subset.trans g (𝕘 Ğ e m);rw [(Ķ c).mpr i] at h;exact ς h
lemma ļ {e c b : Ζ}
    (o : e∈ğ.edges) (j : c⊆e) (l : b⊆e) (f : c∪b=e)
    (n : 2 ≤ #c) (m : 2 ≤ #b) (d : Ź ğ c b) :
    c∩b⊆{1}:=by
  have h:=ĺ (G:=ğ) (esG:=[3,5,10,18,38,56])
    (pred:=λ _ s0 s1=>[0,2,3,4,5].all (λ i => !(s0.testBit i && s1.testBit i)))
    rfl (by decide) (by decide) (by decide) o j l f n m d
  simp only [ἁ,ο,Bool.and_eq_false_iff] at h;intro x p;have ⟨g,k⟩:=ὲ p;have a:=ĵ.mp (𝕘 ğ e o (j g));rw [ἰ];by_contra hxne;have:=h x (by simp;omega)
  rw [ī c a,ī b a] at this;simp [g,k] at this
lemma Ľ {e c b : Ζ}
    (o : e∈Ġ.edges) (j : c⊆e) (l : b⊆e) (f : c∪b=e)
    (n : 2 ≤ #c) (m : 2 ≤ #b) (d : Ź Ġ c b) :
    c∩b⊆{2}:=by
  have h:=ĺ (G:=Ġ) (esG:=[3,5,10,20,36,56])
    (pred:=λ _ s0 s1=>[0,1,3,4,5].all (λ i => !(s0.testBit i && s1.testBit i)))
    rfl (by decide) (by decide) (by decide) o j l f n m d
  simp only [ἁ,ο,Bool.and_eq_false_iff] at h;intro x p;have ⟨g,k⟩:=ὲ p;have a:=ĵ.mp (𝕘 Ġ e o (j g));rw [ἰ];by_contra hxne;have:=h x (by simp;omega)
  rw [ī c a,ī b a] at this;simp [g,k] at this
lemma ľ {e b a : Ζ}
    (r : e∈ġ.edges) (m : b⊆e) (l : a⊆e) (k : b∪a=e)
    (q : 2 ≤ #b) (p : 2 ≤ #a) (j : Ź ġ b a) :
    e={2,3,4,5}∧((b={2,3}∧a={4,5})∨(b={4,5}∧a={2,3})∨(b={2,3}∧a={2,4,5})∨(b={2,4,5}∧a={2,3})):=by
  have h:=ĺ (G:=ġ) (esG:=[5,9,6,18,34,60])
    (pred:=λ e n o=>e == 60 && ((n == 12 && o == 48) || (n == 48 && o == 12) ||
      (n == 12 && o == 52) || (n == 52 && o == 12)))
    rfl (by decide) (by decide) (by decide) r m l k q p j
  have i:=𝕘 ġ e r;have d:=Subset.trans m i;have c:=Subset.trans l i;simp only [η,κ,beq_iff_eq] at h;refine ⟨Ĭ i (by decide) h.1,?_⟩
  rcases h.2 with (((⟨f,g⟩ | ⟨f,g⟩) | ⟨f,g⟩) | ⟨f,g⟩)
  · exact Ἑ ⟨Ĭ d (by decide) f,Ĭ c (by decide) g⟩
  · exact Ἒ (Ἑ ⟨Ĭ d (by decide) f,Ĭ c (by decide) g⟩)
  · exact Ἒ (Ἒ (Ἑ ⟨Ĭ d (by decide) f,Ĭ c (by decide) g⟩))
  · exact Ἒ (Ἒ (Ἒ ⟨Ĭ d (by decide) f,Ĭ c (by decide) g⟩))
lemma Ŀ {e b a : Ζ}
    (r : e∈Ģ.edges) (i : b⊆e) (g : a⊆e) (f : b∪a=e)
    (o : 2 ≤ #b) (n : 2 ≤ #a) (d : Ź Ģ b a) :
    e={1,2,5}∧((b={1,5}∧a={2,5})∨(b={2,5}∧a={1,5})):=by
  have h:=ĺ (G:=Ģ) (esG:=[5,33,10,18,38,56])
    (pred:=λ e p q=>e == 38 && ((p == 34 && q == 36) || (p == 36 && q == 34)))
    rfl (by decide) (by decide) (by decide) r i g f o n d
  have c:=𝕘 Ģ e r;have k:=Subset.trans i c;have j:=Subset.trans g c;simp only [η,κ,beq_iff_eq] at h;refine ⟨Ĭ c (by decide) h.1,?_⟩
  rcases h.2 with ⟨l,m⟩ | ⟨l,m⟩
  · exact Ἑ ⟨Ĭ k (by decide) l,Ĭ j (by decide) m⟩
  · exact Ἒ ⟨Ĭ k (by decide) l,Ĭ j (by decide) m⟩
lemma ŀ {f d G : ū} {e : Ζ} {v : ℕ} {A S : Fin 2 → Ζ}
    (a : Ÿ 2 f d G e v A S) :
    #f.verts+#d.verts=#G.verts+1:=by
  rcases a with ⟨-,b,-,g,-,-,-,-,-,c,-⟩;have hdisj' : Disjoint f.verts (d.verts.erase v):=b.mono_right (ὖ _ _);rw [c,ὄ hdisj',add_assoc,ὂ g]
lemma Ł {G : ū} (c : ų G) :
    ŷ G∨∃ u∈G.verts,∃ w∈G.verts,u≠w∧3 ≤ vertexDeg G u∧3 ≤ vertexDeg G w:=by
  by_cases b : ∀ x∈G.verts,vertexDeg G x ≤ 2
  · exact Ἑ (Ἑ (Ą c.1 b))
  · push Not at b
    have ⟨u,i,a⟩:=b;by_cases d : ∀ x∈G.verts,x≠u → vertexDeg G x ≤ 2
    · exact Ἑ (Ἒ (Ć c.1 i a
        (λ x h e=>le_antisymm (d x h e) (Ë (by omega) c.1 h))))
    · push Not at d
      have ⟨w,j,f,g⟩:=d;exact Ἒ ⟨u,i,w,j,f.symm,a,g⟩
lemma ł {G : ū} (L : ų G)
    {u w : ℕ} (P : u∈G.verts) (H : w∈G.verts) (N : u≠w)
    (I : 3 ≤ vertexDeg G u) (K : 3 ≤ vertexDeg G w) :
    ∃ J D : ū,ų J∧ų D∧#J.verts < #G.verts∧#D.verts < #G.verts∧ź J D G:=by
  have ⟨X,m,v,o,q⟩:=L.2 u P w H N;have i : Ο X:=⟨u,v⟩;have h : (G.verts \ X).Nonempty:=⟨w,ὸ ⟨H,o⟩⟩;have t:=Ê (by omega) L.1 m i h
  have d : #(edgeCut G X)=2:=by omega
  have B : 2 ≤ #X:=by
    by_contra hlt
    have M : #X=1:=by have:=ώ i;omega
    have r : X={u}:=(Ὂ.mp M).elim λ a n=>by
      have : u=a:=ἰ.mp (n▸v);exact this▸n
    have b : edgeCut G {u}=G.edges.filter (λ e=>u∈e):=by
      ext e;simp only [edgeCut,ἧ]
      constructor
      · rintro ⟨g,⟨x,A⟩,-⟩
        have ⟨l,O⟩:=ὲ A;exact ⟨g,ἰ.mp O▸l⟩
      · rintro ⟨g,s⟩
        refine ⟨g,⟨u,έ ⟨s,Ἧ u⟩⟩,?_⟩
        have j:=𝕙 G e g;have c : 0 < #(ὀ e u):=by rw [ὃ s];omega
        have ⟨y,k⟩:=ὼ c;exact ⟨y,έ ⟨Ἢ k,ὸ ⟨𝕘 G e g (Ἢ k),notMem_singleton.mpr (ὴ k).1⟩⟩⟩
    rw [r,b] at d;unfold vertexDeg at I;omega
  have F : 2 ≤ #(G.verts \ X):=by
    by_contra hlt
    have C : #(G.verts \ X)=1:=by have:=ώ h;omega
    have p : G.verts \ X={w}:=(Ὂ.mp C).elim λ a n=>by
      have : w=a:=ἰ.mp (n▸ὸ ⟨H,o⟩);exact this▸n
    have f:=Ì G m
    have b : edgeCut G {w}=G.edges.filter (λ e=>w∈e):=by
      ext e;simp only [edgeCut,ἧ]
      constructor
      · rintro ⟨g,⟨x,A⟩,-⟩
        have ⟨l,E⟩:=ὲ A;exact ⟨g,ἰ.mp E▸l⟩
      · rintro ⟨g,z⟩
        refine ⟨g,⟨w,έ ⟨z,Ἧ w⟩⟩,?_⟩
        have j:=𝕙 G e g;have c : 0 < #(ὀ e w):=by rw [ὃ z];omega
        have ⟨y,k⟩:=ὼ c;exact ⟨y,έ ⟨Ἢ k,ὸ ⟨𝕘 G e g (Ἢ k),notMem_singleton.mpr (ὴ k).1⟩⟩⟩
    rw [← f,p,b] at d;unfold vertexDeg at K;omega
  exact Ā L m B F d
lemma Ń {G H : ū}
    (C : Ż G) (B : Ż H) (o : #G.verts=#H.verts) :
    Ŭ G H:=by
  classical
  have ⟨t,_,p,m,_,n,w⟩:=C;have ⟨A,_,u,j,_,q,z⟩:=B
  have k : #p=#u:=by
    rw [n,ὁ m,q,ὁ j] at o;omega
  let h : {x // x∈p} ≃ {y // y∈u}:=Fintype.equivOfCardEq (by simp [k])
  let φ : ℕ → ℕ := λ x=>if l : x∈p then (h ⟨x,l⟩).1 else if x=t then A else 0
  have d : φ t=A:=by simp [φ,m]
  have a : ∀ x (l : x∈p),φ x=(h ⟨x,l⟩).1:=λ x l=>by simp [φ,l]
  refine ⟨φ,?_,?_,?_⟩
  · intro x l y s i
    rw [n] at l s;rcases ά l with rfl | c <;> rcases ά s with rfl | b
    · rfl
    · rw [d,a y b] at i
      exact (j (i▸(h ⟨y,b⟩).2)).elim
    · rw [a x c,d] at i
      exact (j (𝕚 i▸(h ⟨x,c⟩).2)).elim
    · rw [a x c,a y b] at i
      exact Ἓ Subtype.val (h.injective (Subtype.ext i))
  · rw [n,q,image_insert,d]
    congr 1;ext y;simp only [Ἡ]
    constructor
    · rintro ⟨x,c,rfl⟩;rw [a x c];exact (h ⟨x,c⟩).2
    · intro b
      refine ⟨(h.symm ⟨y,b⟩).1,(h.symm ⟨y,b⟩).2,?_⟩
      rw [a _ (h.symm ⟨y,b⟩).2];simp
  · have g : p.image φ = u:=by
      ext y;simp only [Ἡ]
      constructor
      · rintro ⟨x,c,rfl⟩;rw [a x c];exact (h ⟨x,c⟩).2
      · intro b
        refine ⟨(h.symm ⟨y,b⟩).1,(h.symm ⟨y,b⟩).2,?_⟩
        rw [a _ (h.symm ⟨y,b⟩).2];simp
    rw [w,z,image_insert,g];congr 1;ext e;simp only [Ἡ];constructor
    · rintro ⟨f,⟨r,v,rfl⟩,rfl⟩
      refine ⟨φ r,g▸Ἠ φ v,?_⟩
      rw [image_insert,image_singleton,d]
    · rintro ⟨y,s,rfl⟩
      rw [← g] at s;rcases Ὧ s with ⟨r,v,rfl⟩;refine ⟨{t,r},⟨r,v,rfl⟩,?_⟩;rw [image_insert,image_singleton,d]
lemma ń : Ż Ě:=⟨0,by decide,{1,2,3},by decide,by decide,by decide,by decide⟩
lemma Ņ : Ż Ĝ:=⟨0,by decide,{1,2,3,4},by decide,by decide,by decide,by decide⟩
lemma ņ : Ż Ğ:=⟨0,by decide,{1,2,3,4,5},by decide,by decide,by decide,by decide⟩
lemma Ň : Ŭ (ò 1 (by omega)) ę:=⟨id,Set.injOn_id _,by decide,by decide⟩
lemma ň : Ŭ (ò 2 (by omega)) ě:=⟨id,Set.injOn_id _,by decide,by decide⟩
lemma ŉ {G H : ū} (L : List ℕ) (n : ℕ) (j : L.Nodup) (g : L.length = n)
    (d : G.verts = L.toFinset) (b : H.verts = (List.range n).toFinset)
    (k : G.edges.image (λ f => f.image L.idxOf) = H.edges) : Ŭ G H := by
  have hi : ∀ i (h : i < L.length), L.idxOf L[i] = i := λ i h =>
    (List.Nodup.getElem_inj_iff j (hi := ἄ.mpr (ἆ h)) (hj := h)).mp (ἅ _)
  refine ⟨L.idxOf, λ x a y e c => ?_, ?_, k⟩
  · rw [d, mem_coe, ἃ] at a e
    have := Ἓ (λ i => L.getD i 0) c
    rwa [List.getD_eq_getElem _ _ (ἄ.mpr a),
         List.getD_eq_getElem _ _ (ἄ.mpr e),
         ἅ, ἅ] at this
  · rw [d, b, ← g]; ext i; simp only [Ἡ, ἃ, List.mem_range]; constructor
    · rintro ⟨x, a, rfl⟩; exact ἄ.mpr a
    · intro h; exact ⟨L[i], ἆ h, hi i h⟩
lemma Ŋ {G : ū} {T : Υ (Fin 3)}
    {v : ℕ} {c : Sym2 (Fin 3) → ℕ} {P : Fin 3 → Ζ} {M : Η (Fin 3)}
    {B : Fin 3 → Ζ} {n m l : Fin 3}
    (N : ∀ ᾘ ᾓ : Sym2 (Fin 3), ᾘ ∈ T.edgeSet → ᾓ ∈ T.edgeSet → c ᾘ = c ᾓ → ᾘ = ᾓ)
    (D : ∀ e : Sym2 (Fin 3), e ∈ T.edgeSet → c e ≠ v)
    (q : ∀ t, v ∉ P t) (z : ∀ t₁ t₂, t₁ ≠ t₂ → Disjoint (P t₁) (P t₂))
    (d : ∀ e : Sym2 (Fin 3), e ∈ T.edgeSet → ∀ t, c e ∉ P t)
    (ᾎ : G.verts = insert v (univ.biUnion B))
    (ᾖ : G.edges = (univ.image λ t => if t ∈ M then insert v (B t) else B t) ∪
        (univ.biUnion P).image (λ p => {v, p}))
    (ᾈ : n ≠ m) (_hb'm : l ≠ m) (A : n ≠ l)
    (j : T.Adj n m) (g : T.Adj l m)
    (R : #(P n) = 1) (S : #(P l) = 2) (ᾍ : P m = ∅)
    (C : B n = insert (c s(n, m)) (P n))
    (u : B l = insert (c s(l, m)) (P l))
    (y : B m = {c s(n, m), c s(l, m)})
    (ᾃ : n ∉ M) (ᾁ : l ∉ M) (w : ∀ t : Fin 3, t = n ∨ t = m ∨ t = l) :
    Ŭ G ğ ∨ Ŭ G Ġ := by
  rcases Ὂ.mp R with ⟨E, b⟩; rcases Ὃ.mp S with ⟨H, K, Q, a⟩
  set J := c s(n, m); set I := c s(l, m)
  have r : J ≠ I := λ ᾕ => by
    have : n ∈ s(l, m) := N s(n, m) s(l, m) j g ᾕ ▸ ἕ _ _
    rcases ἓ.mp this with rfl | rfl <;> [exact A rfl; exact ᾈ rfl]
  have V : E ≠ v := λ h => q n (b ▸ h ▸ Ὤ)
  have U : H ≠ v := λ h => q l (a ▸ h ▸ Ὣ)
  have ᾇ : K ≠ v := λ h => q l (a ▸ h ▸ Ὢ)
  have ᾊ : E ≠ H := λ h => ύ (z n l A) (b ▸ Ὤ) (a ▸ h ▸ Ὣ)
  have X : E ≠ K := λ h => ύ (z n l A) (b ▸ Ὤ) (a ▸ h ▸ Ὢ)
  have ᾅ : J ≠ v := D s(n, m) j
  have W : I ≠ v := D s(l, m) g
  have Z : J ≠ E := λ h => d s(n, m) j n (b ▸ h ▸ Ὤ)
  have ᾋ : J ≠ H := λ h => d s(n, m) j l (a ▸ h ▸ Ὣ)
  have ᾂ : J ≠ K := λ h => d s(n, m) j l (a ▸ h ▸ Ὢ)
  have ᾉ : I ≠ E := λ h => d s(l, m) g n (b ▸ h ▸ Ὤ)
  have ᾄ : I ≠ H := λ h => d s(l, m) g l (a ▸ h ▸ Ὣ)
  have ᾆ : I ≠ K := λ h => d s(l, m) g l (a ▸ h ▸ Ὢ)
  have F : G.verts = {v, E, H, K, J, I} := by
    rw [ᾎ]; ext x; simp only [Ἥ, ἰ, ἶ, ἷ, true_and]; constructor
    · rintro (rfl | ⟨t, O⟩)
      · exact Ἑ rfl
      · rcases w t with rfl | rfl | rfl <;> [rw [C, b] at O; rw [y] at O; rw [u, a] at O] <;>
          (simp only [Ἥ, ἰ] at O; tauto)
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Ἑ rfl
      · exact Ἒ ⟨n, C ▸ Ἣ (b ▸ Ὤ)⟩
      · exact Ἒ ⟨l, u ▸ Ἣ (a ▸ Ὣ)⟩
      · exact Ἒ ⟨l, u ▸ Ἣ (a ▸ Ὢ)⟩
      · exact Ἒ ⟨m, y ▸ Ὣ⟩
      · exact Ἒ ⟨m, y ▸ Ὢ⟩
  have ᾏ : (univ : Η (Fin 3)) = {n, m, l} := by ext t; simp [w t]
  have Y : G.edges = {B n, if m ∈ M then 𝕢 v (B m) else B m, B l, {v, E}, {v, H}, {v, K}} := by
    rw [ᾖ, ᾏ]; simp [ᾃ, ᾁ, b, a, ᾍ, image_insert, image_singleton]; ext f; simp; tauto
  have o : ∀ (L : List ℕ) (ᾙ : L.Nodup) (i : ℕ) (h : i < L.length), L.idxOf L[i] = i := λ L ᾙ i h =>
    (List.Nodup.getElem_inj_iff ᾙ (hi := ἄ.mpr (ἆ h)) (hj := h)).mp (ἅ _)
  by_cases ᾀ : m ∈ M
  · left
    let L := [E, v, J, H, K, I]
    have k : L.Nodup := by simp only [L, Ἀ, ἇ, Ἁ, or_false, not_or, Ἂ, ἦ, and_true]; exact ⟨⟨V, Z.symm, ᾊ, X, ᾉ.symm⟩, ⟨ᾅ.symm, U.symm, ᾇ.symm, W.symm⟩, ⟨ᾋ, ᾂ, r⟩, ⟨Q, ᾄ.symm⟩, ᾆ.symm⟩
    refine ŉ L 6 k rfl (by rw [F]; ext x; simp only [L, Ἃ, Ἄ, Ἥ, ἰ, Ἱ, or_false]; simp only [or_left_comm]) (by decide) ?_
    have ᾌ : L.idxOf E = 0 := o L k 0 (by simp [L])
    have ᾑ : L.idxOf v = 1 := o L k 1 (by simp [L])
    have ᾒ : L.idxOf J = 2 := o L k 2 (by simp [L])
    have ᾐ : L.idxOf H = 3 := o L k 3 (by simp [L])
    have ᾔ : L.idxOf K = 4 := o L k 4 (by simp [L])
    have ᾗ : L.idxOf I = 5 := o L k 5 (by simp [L])
    rw [Y]; simp [ᾀ, ↓reduceIte, C, u, y, b, a, image_insert, image_singleton, ᾌ, ᾑ, ᾒ, ᾐ, ᾔ, ᾗ]; decide
  · right
    let L := [E, J, v, I, H, K]
    have k : L.Nodup := by simp only [L, Ἀ, ἇ, Ἁ, or_false, not_or, Ἂ, ἦ, and_true]; exact ⟨⟨Z.symm, V, ᾉ.symm, ᾊ, X⟩, ⟨ᾅ, r, ᾋ, ᾂ⟩, ⟨W.symm, U.symm, ᾇ.symm⟩, ⟨ᾄ, ᾆ⟩, Q⟩
    refine ŉ L 6 k rfl (by rw [F]; ext x; simp only [L, Ἃ, Ἄ, Ἥ, ἰ, Ἱ, or_false]; simp only [or_comm, or_left_comm, or_assoc]) (by decide) ?_
    have ᾌ : L.idxOf E = 0 := o L k 0 (by simp [L])
    have ᾑ : L.idxOf J = 1 := o L k 1 (by simp [L])
    have ᾒ : L.idxOf v = 2 := o L k 2 (by simp [L])
    have ᾐ : L.idxOf I = 3 := o L k 3 (by simp [L])
    have ᾔ : L.idxOf H = 4 := o L k 4 (by simp [L])
    have ᾗ : L.idxOf K = 5 := o L k 5 (by simp [L])
    rw [Y]; simp [ᾀ, ↓reduceIte, C, u, y, b, a, image_insert, image_singleton, ᾌ, ᾑ, ᾒ, ᾐ, ᾔ, ᾗ]; decide
lemma ŋ {G : ū} (ῷ : Ŷ G)
    (ᾒ : #G.verts ≤ 6) :
    Ŭ G Ě∨Ŭ G Ĝ∨Ŭ G ĝ ∨
    Ŭ G Ğ∨Ŭ G ğ∨Ŭ G Ġ:=by
  rcases ῷ with ⟨n,T,ᾬ,v,c,P,M,σ,ῲ,A,ᾘ,R,K,H,q,O,j,l,ᾆ,ᾃ,ᾍ⟩;have : DecidableRel T.Adj:=ᾬ
  set B : Fin (n+1) → Ζ := λ t =>
    P t∪((univ.filter (λ s : Fin (n+1)=>T.Adj t s)).image (λ s=>c s(t,s)))
  have W : ∀ t,B t=(λ t=>P t∪((@Finset.filter _ (λ s=>T.Adj t s) (ᾬ t) univ).image (λ s=>c s(t,s)))) t:=λ t=>by
    dsimp [B];congr 2;ext s;simp
  have hGV' : G.verts=insert v (univ.biUnion B):=by
    rw [ᾃ];congr 1;exact biUnion_congr rfl (λ t _=>(W t).symm)
  have hGE' : G.edges=(univ.image λ t=>if t∈M then insert v (B t) else B t) ∪
      (univ.biUnion P).image (λ p=>{v,p}):=by
    rw [ᾍ];congr 1;apply ὔ;intro t _;dsimp;split_ifs <;> simp [W t]
  have hB_card' : ∀ t,2 ≤ #(B t):=λ t=>by rw [W t];exact l t
  clear ᾃ ᾍ l;rename' hGV'=>ᾃ,hGE'=>ᾍ,hB_card'=>l
  classical
  have ᾓ : ∀ t,v∉B t:=λ t h=>by
    rcases ὶ h with ῗ | 𝒬
    · exact q t ῗ
    · have ⟨s,ᾁ,Ῠ⟩:=Ὧ 𝒬
      exact H s(t,s) (Ὥ ᾁ).2 Ῠ
  have ᾌ : univ.biUnion B =
      (univ.biUnion P)∪(T.edgeFinset.image c):=by
    ext x;simp only [ἶ,ἷ,true_and,ἴ,Ἡ,Ι]
    constructor
    · rintro ⟨t,ᾤ⟩
      rcases ὶ ᾤ with ῗ | 𝒬
      · exact Ἑ ⟨t,ῗ⟩
      · rcases Ὧ 𝒬 with ⟨s,ᾁ,rfl⟩
        exact Ἒ ⟨s(t,s),(Ὥ ᾁ).2,rfl⟩
    · rintro (⟨t,ῗ⟩ | ⟨e,Ῑ,rfl⟩)
      · exact ⟨t,ἲ _ ῗ⟩
      · induction e using ἔ with
        | _ a b =>
          exact ⟨a,ἳ _ (ὰ
            ⟨b,Ὦ ⟨ἷ b,Ῑ⟩,rfl⟩)⟩
  have ᾇ : Disjoint (univ.biUnion P) (T.edgeFinset.image c):=by
    rw [Ἳ];intro x Q ᾮ;have ⟨t,_,𝒰⟩:=ό Q;rcases Ὧ ᾮ with ⟨e,Ῑ,rfl⟩;exact j e (Ι.mp Ῑ) t 𝒰
  have ᾚ : #(T.edgeFinset.image c)=n:=by
    rw [Ὄ]
    · have ᾀ:=ῲ.card_edgeFinset
      simp [Fintype.card_fin] at ᾀ;omega
    · intro 𝓊 Ὲ 𝓆 Έ V
      exact K 𝓊 𝓆 (Ι.mp Ὲ) (Ι.mp Έ) V
  have ᾖ : #(univ.biUnion P)=∑ t : Fin (n+1),#(P t):=card_biUnion (λ ῶ _ ῴ _ S=>O ῶ ῴ S)
  have D : #G.verts=n+1+∑ t : Fin (n+1),#(P t):=by
    rw [ᾃ,ὁ (by
      intro h;have ⟨t,_,𝒻⟩:=ό h;exact ᾓ t 𝒻),
      ᾌ,ὄ ᾇ,ᾖ,ᾚ]
    omega
  have E : ∀ t : Fin (n+1),#(B t)=#(P t)+T.degree t:=by
    intro t
    have Ὸ : Disjoint (P t) ((univ.filter (λ s : Fin (n+1)=>T.Adj t s)).image (λ s=>c s(t,s))):=by
      rw [Ἳ];intro x Q ᾮ;rcases Ὧ ᾮ with ⟨s,ᾁ,rfl⟩;exact j s(t,s) (Ὥ ᾁ).2 t Q
    rw [ὄ Ὸ,Ὄ]
    · congr 1
      rw [← Κ];congr 1;ext s;simp [SimpleGraph.mem_neighborFinset]
    · intro 𝒸 ᾶ Ῥ ῄ V
      have ᾏ:=K s(t,𝒸) s(t,Ῥ) (Ὥ ᾶ).2 (Ὥ ῄ).2 V;rcases ἓ.mp (ᾏ▸Ἐ _ _) with rfl | rfl
      · exact ((Ὥ ᾶ).2.ne rfl).elim
      · rfl
  have r : ∑ t : Fin (n+1),T.degree t=2*n:=by
    have ᾝ:=T.sum_degrees_eq_twice_card_edges;have ᾀ:=ῲ.card_edgeFinset;simp [Fintype.card_fin] at ᾀ;omega
  have ῳ : 2*(n+1) ≤ (∑ t : Fin (n+1),#(P t))+2*n:=by
    calc 2*(n+1)=∑ _t : Fin (n+1),2:=by simp [mul_comm]
      _ ≤ ∑ t : Fin (n+1),#(B t):=ὥ (λ t _=>l t)
      _=∑ t : Fin (n+1),(#(P t)+T.degree t):=sum_congr rfl (λ t _=>E t)
      _=(∑ t : Fin (n+1),#(P t))+∑ t : Fin (n+1),T.degree t:=sum_add_distrib
      _=(∑ t : Fin (n+1),#(P t))+2*n:=by rw [r]
  have ᾉ : 2 ≤ ∑ t : Fin (n+1),#(P t):=by omega
  have Ύ : n ≤ 3:=by omega
  have o : ∀ t : Fin (n+1),T.degree t ≤ 1 → (P t).Nonempty:=by
    intro t 𝓐;have:=l t;rw [E t] at this;exact ὼ (by omega)
  have d : 1 ≤ n → ∀ t : Fin (n+1),1 ≤ T.degree t:=by
    intro 𝓌 t
    have 𝒹 : ∃ s : Fin (n+1),s≠t:=by
      by_cases ᾧ : t=⟨0,by omega⟩
      · exact ⟨⟨1,by omega⟩,by subst ᾧ;intro h;have:=Ἓ Fin.val h;simp at this⟩
      · exact ⟨⟨0,by omega⟩,ἡ ᾧ⟩
    rcases 𝒹 with ⟨s,Ὴ⟩;rcases ῲ.connected t s with ⟨p⟩;cases p with
    | nil=>exact (Ὴ rfl).elim
    | @cons _ w _ ᾋ _ =>
      have : w∈T.neighborFinset t:=(SimpleGraph.mem_neighborFinset T t w).mpr ᾋ;rw [← Κ];exact ώ ⟨w,this⟩
  interval_cases n
  ·
    have ᾡ : (P 0).Nonempty:=ὼ (by have h : 2 ≤ ∑ t : Fin 1,#(P t):=ᾉ;rw [ἤ] at h;omega)
    have N : M = ∅ := by
      ext t;simp only [Ἱ,iff_false]
      intro 𝒢;have ᾧ : t=0:=ἣ (by omega)
      subst ᾧ;have ᾝ:=ᾘ 0 𝒢;have ῆ:=R 0 ᾡ;rw [ᾝ] at ῆ;exact ς ῆ
    have Ᾰ : B 0=P 0:=by
      simp [B,union_eq_left];intro x ᾤ;rcases Ὧ ᾤ with ⟨s,ᾁ,-⟩;have Ό : s=0:=ἣ (by omega)
      exact ((Ὥ ᾁ).2.ne Ό.symm).elim
    have 𝒮 : Ż G:=by
      refine ⟨v,ᾃ▸Ὣ,P 0,q 0,?_,?_,?_⟩
      · have:=l 0;rwa [Ᾰ] at this
      · rw [ᾃ];congr 1;simp [Ᾰ]
      · rw [ᾍ,N];ext e;simp [Ᾰ]
    have ῌ : 4 ≤ #G.verts:=by
      have Ὸ : 3 ≤ ∑ t : Fin 1,#(P t):=by simpa [N] using ᾆ
      rw [ἤ] at Ὸ;have 𝓇 : #G.verts=1+∑ t : Fin 1,#(P t):=by simpa using D
      rw [ἤ] at 𝓇;omega
    have U : #G.verts=4∨#G.verts=5∨#G.verts=6:=by omega
    rcases U with 𝒱 | 𝒴 | 𝒩
    · exact Ἑ (Ń 𝒮 ń (by rw [𝒱];decide))
    · exact Ἒ (Ἑ (Ń 𝒮 Ņ (by rw [𝒴];decide)))
    · exact Ἒ (Ἒ (Ἒ (Ἑ (Ń 𝒮 ņ (by rw [𝒩];decide)))))
  ·
    exfalso
    have ᾭ:=d (by omega) 0
    have 𝒜:=d (by omega) 1
    have 𝒦 : T.degree 0+T.degree 1=2:=by simpa [Fin.sum_univ_two] using r
    have 𝒵 : T.Adj 0 1:=by
      rw [← Κ] at ᾭ;have ⟨w,ῧ⟩:=ὼ ᾭ;have ᾋ:=(SimpleGraph.mem_neighborFinset T 0 w).mp ῧ;fin_cases w
      · exact (ᾋ.ne rfl).elim
      · exact ᾋ
    have 𝒥:=R 0 (o 0 (by omega))
    have Ὼ:=R 1 (o 1 (by omega))
    exact A 0 1 𝒵 (𝒥.trans Ὼ.symm)
  ·
    have ᾭ:=d (by omega) 0
    have 𝒜:=d (by omega) 1
    have 𝓉:=d (by omega) 2
    have 𝒲 : T.degree 0+T.degree 1+T.degree 2=4:=by
      simpa [Fin.sum_univ_three,add_assoc] using r
    have Ᾱ : ∃ a m b : Fin 3,a≠m∧b≠m∧a≠b∧T.Adj a m∧T.Adj b m∧¬ T.Adj a b∧T.degree a=1∧T.degree b=1∧T.degree m=2:=by
      have ᾲ : ∃ m : Fin 3,T.degree m=2:=by
        by_contra h;push Not at h
        have C : ∀ x : Fin 3,T.degree x ≤ 2:=λ x=>by
          rw [← Κ]
          have ᾗ : T.neighborFinset x⊆univ.erase x:=λ w ῧ =>
            ή ⟨((SimpleGraph.mem_neighborFinset T _ w).mp ῧ).ne.symm,ἷ w⟩
          exact Ἔ (Ὀ ᾗ) (by fin_cases x <;> decide)
        have 𝓀 : T.degree 0 ≤ 1:=by have:=h 0;have:=C 0;omega
        have ᾝ : T.degree 1 ≤ 1:=by have:=h 1;have:=C 1;omega
        have ῆ : T.degree 2 ≤ 1:=by have:=h 2;have:=C 2;omega
        omega
      have ⟨m,ᾳ⟩:=ᾲ
      have ᾊ : T.neighborFinset m=univ.erase m:=by
        apply ὢ
        · intro w ῧ;exact ή ⟨((SimpleGraph.mem_neighborFinset T _ w).mp ῧ).ne.symm,ἷ w⟩
        · rw [Κ,ᾳ,ὃ (ἷ m)]
          decide
      have ᾥ : ∃ a b : Fin 3,a≠m∧b≠m∧a≠b∧univ.erase m={a,b}:=by
        fin_cases m
        · exact ⟨1,2,by decide,by decide,by decide,by decide⟩
        · exact ⟨0,2,by decide,by decide,by decide,by decide⟩
        · exact ⟨0,1,by decide,by decide,by decide,by decide⟩
      have ⟨a,b,ᾂ,ᾄ,Z,Ά⟩:=ᾥ;have f:=((SimpleGraph.mem_neighborFinset T m a).mp (ᾊ▸Ά▸Ἤ a {b})).symm;have g:=((SimpleGraph.mem_neighborFinset T m b).mp (ᾊ▸Ά▸Ἣ (Ἧ b))).symm
      have ΐ : T.degree a+T.degree b=2:=by
        have ᾯ : ({a,b,m} : Η (Fin 3))=univ:=by
          rw [← insert_erase (ἷ m),Ά];ext x;simp [or_comm,or_left_comm]
        have ᾁ : ∑ t : Fin 3,T.degree t=T.degree a+T.degree b+T.degree m:=by
          rw [← ᾯ,sum_insert (by simp [Z,ᾂ]),sum_insert (by simp [ᾄ]),sum_singleton];omega
        have 𝓃 : ∑ t : Fin 3,T.degree t=4:=r;omega
      have ᾱ : T.degree a=1:=by have:=d (by omega) a;have:=d (by omega) b;omega
      have ῦ : T.degree b=1:=by have:=d (by omega) a;have:=d (by omega) b;omega
      have X : ¬ T.Adj a b:=by
        intro ᾜ
        have ᾗ : ({m,b} : Η (Fin 3))⊆T.neighborFinset a:=by
          intro x ᾤ;simp only [Ἥ,ἰ] at ᾤ;rcases ᾤ with rfl | rfl
          · exact (SimpleGraph.mem_neighborFinset T a x).mpr f
          · exact (SimpleGraph.mem_neighborFinset T a x).mpr ᾜ
        have:=Ὀ ᾗ;rw [Ὁ ᾄ.symm,Κ,ᾱ] at this;omega
      exact ⟨a,m,b,ᾂ,ᾄ,Z,f,g,X,ᾱ,ῦ,ᾳ⟩
    have ⟨a,m,b,ᾂ,ᾄ,Z,f,g,X,ᾱ,ῦ,ᾳ⟩:=Ᾱ
    have k : ∀ t : Fin 3,t=a∨t=m∨t=b:=by
      intro t
      have ῒ : #({a,m,b} : Η (Fin 3))=3:=by
        rw [ὁ (by simp [ᾂ,Z]),Ὁ ᾄ.symm]
      have 𝒪 : ({a,m,b} : Η (Fin 3))=univ:=eq_univ_of_card _ (by simpa using ῒ)
      have : t∈({a,m,b} : Η (Fin 3)):=𝒪▸ἷ t;simpa [Ἥ,ἰ] using this
    have J:=o a (by omega)
    have I:=o b (by omega)
    have ῠ:=R a J;have ῼ:=R b I
    have 𝒳 : σ m=false:=by
      have S:=A a m f;rw [ῠ] at S;cases h : σ m;rfl;exact (S h.symm).elim
    have ᾟ : P m = ∅ := by
      by_contra S
      have:=R m (nonempty_iff_ne_empty.mpr S);rw [𝒳] at this;exact ς this
    have ᾩ : a∉M:=λ h=>by have:=ᾘ a h;rw [ῠ] at this;exact ς this.symm
    have ᾨ : b∉M:=λ h=>by have:=ᾘ b h;rw [ῼ] at this;exact ς this.symm
    have ᾫ : #(P a)+#(P b)=∑ t : Fin 3,#(P t):=by
      have 𝒪 : ({a,m,b} : Η (Fin 3))=univ:=by
        ext t;simp [k t]
      rw [← 𝒪,sum_insert (by simp [ᾂ,Z]),sum_insert (by simp [ᾄ.symm]),sum_singleton,ᾟ,card_empty];omega
    have ᾪ : B a=insert (c s(a,m)) (P a):=by
      ext x;simp only [B,ἴ,Ἡ,ἧ,ἷ,true_and,Ἥ]
      constructor
      · rintro (Q | ⟨s,ᾁ,rfl⟩)
        · exact Ἒ Q
        · rcases k s with rfl | rfl | rfl
          · exact (ᾁ.ne rfl).elim
          · exact Ἑ rfl
          · exact (X ᾁ).elim
      · rintro (rfl | Q)
        · exact Ἒ ⟨m,f,rfl⟩
        · exact Ἑ Q
    have ᾞ : B b=insert (c s(b,m)) (P b):=by
      ext x;simp only [B,ἴ,Ἡ,ἧ,ἷ,true_and,Ἥ]
      constructor
      · rintro (Q | ⟨s,ᾁ,rfl⟩)
        · exact Ἒ Q
        · rcases k s with rfl | rfl | rfl
          · exact (X ᾁ.symm).elim
          · exact Ἑ rfl
          · exact (ᾁ.ne rfl).elim
      · rintro (rfl | Q)
        · exact Ἒ ⟨m,g,rfl⟩
        · exact Ἑ Q
    have ᾦ : B m={c s(a,m),c s(b,m)}:=by
      ext x;simp only [B,ᾟ,empty_union,Ἡ,ἧ,ἷ,true_and,Ἥ,ἰ]
      constructor
      · rintro ⟨s,ᾁ,rfl⟩
        rcases k s with rfl | rfl | rfl
        · exact Ἑ (by rw [ἒ])
        · exact (ᾁ.ne rfl).elim
        · exact Ἒ (by rw [ἒ])
      · rintro (rfl | rfl)
        · exact ⟨a,f.symm,by rw [ἒ]⟩
        · exact ⟨b,g.symm,by rw [ἒ]⟩
    have ᾣ : c s(a,m)≠c s(b,m):=by
      intro V;have ᾏ:=K s(a,m) s(b,m) f g V;rcases ἓ.mp (ᾏ▸ἕ _ _) with rfl | rfl
      · exact Z rfl
      · exact ᾂ rfl
    have ῑ := 𝕚 ᾫ
    have Ή : ∑ t : Fin 3,#(P t) ≤ 3:=by
      have : #G.verts=3+∑ t : Fin 3,#(P t):=by simpa using D
      omega
    have ῐ : 2 ≤ ∑ t : Fin 3,#(P t):=ᾉ;have Y : #(P a)+#(P b)=2∨#(P a)+#(P b)=3:=by omega
    rcases Y with ῆ | ῒ
    ·
      have Ῐ : #(P a)=1:=by have:=ώ J;have:=ώ I;omega
      have ῖ : #(P b)=1:=by have:=ώ J;have:=ώ I;omega
      have ⟨𝒿,u⟩:=Ὂ.mp Ῐ;have ⟨𝓁,z⟩:=Ὂ.mp ῖ
      have 𝒶 : m∈M:=by
        by_contra hnot
        have N : M = ∅ := by
          ext t;simp only [Ἱ,iff_false];intro ᾰ
          rcases k t with rfl | rfl | rfl
          · exact ᾩ ᾰ
          · exact hnot ᾰ
          · exact ᾨ ᾰ
        rw [N,card_empty,zero_add] at ᾆ;have 𝓋 : 3 ≤ ∑ t : Fin 3,#(P t):=ᾆ;omega
      set 𝒾 := c s(a, m); set 𝓂 := c s(b, m)
      have Ί : (univ : Η (Fin 3)) = {a, m, b} := by ext t; simp [k t]
      let L := [v, 𝒿, 𝓁, 𝒾, 𝓂]
      have ῢ : L.Nodup := by
        simp only [L, Ἀ, ἇ, Ἁ, or_false, not_or, Ἂ, ἦ, and_true]
        exact ⟨⟨λ h => q a (u ▸ 𝕚 h ▸ Ὤ),
          λ h => q b (z ▸ 𝕚 h ▸ Ὤ),
          (H s(a, m) f).symm, (H s(b, m) g).symm⟩,
          ⟨λ h => ύ (O a b Z) (u ▸ Ὤ) (z ▸ h ▸ Ὤ),
          λ h => j s(a, m) f a (u ▸ 𝕚 h ▸ Ὤ),
          λ h => j s(b, m) g a (u ▸ 𝕚 h ▸ Ὤ)⟩,
          ⟨λ h => j s(a, m) f b (z ▸ 𝕚 h ▸ Ὤ),
          λ h => j s(b, m) g b (z ▸ 𝕚 h ▸ Ὤ)⟩, ᾣ⟩
      have ᾔ : ∀ (i : ℕ) (h : i < L.length), L.idxOf L[i] = i := λ i h =>
        (List.Nodup.getElem_inj_iff ῢ (hi := ἄ.mpr (ἆ h)) (hj := h)).mp (ἅ _)
      refine Ἒ (Ἒ (Ἑ (ŉ L 5 ῢ rfl ?_ (by decide) ?_)))
      · rw [ᾃ, Ί]; simp only [L, Ἃ, Ἄ, biUnion_insert, singleton_biUnion, ᾪ, ᾞ, ᾦ, u, z]
        ext x; simp [or_comm, or_assoc]
      · have 𝓀 : L.idxOf v = 0 := ᾔ 0 (by simp [L])
        have ᾝ : L.idxOf 𝒿 = 1 := ᾔ 1 (by simp [L])
        have ῆ : L.idxOf 𝓁 = 2 := ᾔ 2 (by simp [L])
        have ῒ : L.idxOf 𝒾 = 3 := ᾔ 3 (by simp [L])
        have 𝓈 : L.idxOf 𝓂 = 4 := ᾔ 4 (by simp [L])
        rw [ᾍ, Ί]; simp [ᾩ, ᾨ, 𝒶, ᾪ, ᾞ, ᾦ, u, z, ᾟ, 𝓀, ᾝ, ῆ, ῒ, 𝓈]; decide
    ·
      have ᾴ : ∃ ᾙ ᾛ : Fin 3,ᾙ≠m∧ᾛ≠m∧ᾙ≠ᾛ∧T.Adj ᾙ m∧T.Adj ᾛ m∧#(P ᾙ)=1∧#(P ᾛ)=2∧B ᾙ=𝕢 (c s(ᾙ,m)) (P ᾙ)∧B ᾛ=𝕢 (c s(ᾛ,m)) (P ᾛ)∧B m={c s(ᾙ,m),c s(ᾛ,m)}∧ᾙ∉M∧ᾛ∉M∧(∀ t : Fin 3,t=ᾙ∨t=m∨t=ᾛ):=by
        have 𝓍:=ώ J;have 𝓑:=ώ I;by_cases ᾝ : #(P a)=1
        · exact ⟨a,b,ᾂ,ᾄ,Z,f,g,ᾝ,by omega,ᾪ,ᾞ,ᾦ,ᾩ,ᾨ,k⟩
        · refine ⟨b,a,ᾄ,ᾂ,Z.symm,g,f,by omega,by omega,ᾞ,ᾪ,?_,ᾨ,ᾩ,λ t=>by rcases k t with rfl | rfl | rfl <;> tauto⟩
          rw [ᾦ];ext x;simp [or_comm]
      have ⟨ᾙ,ᾛ,ῥ,Ὺ,ᾼ,ᾐ,ᾕ,ῃ,ῇ,Ῡ,Ὶ,ΰ,ῤ,ῡ,ᾑ⟩:=ᾴ
      rcases Ŋ K H q O j ᾃ ᾍ
          ῥ Ὺ ᾼ ᾐ ᾕ ῃ ῇ ᾟ Ῡ Ὶ ΰ ῤ ῡ ᾑ with hB | hC
      · exact Ἒ (Ἒ (Ἒ (Ἒ (Ἑ hB))))
      · exact Ἒ (Ἒ (Ἒ (Ἒ (Ἒ hC))))
  ·
    exfalso
    have 𝓅 : ∑ t : Fin 4, #(P t) = 2 := by
      have ᾝ : #G.verts = 4 + ∑ t : Fin 4, #(P t) := by simpa using D
      omega
    let F := 𝕟 (λ t : Fin 4 => σ t = false)
    have ᾈ : ∑ t ∈ F, T.degree t = 3 := by
      have 𝒯 : T.edgeFinset = 𝕞 F (λ t => (T.neighborFinset t).image (λ s => s(t, s))) := by
        ext e; simp only [F, Ι, ἶ, ἧ, ἷ, true_and, Ἡ, SimpleGraph.mem_neighborFinset]
        induction e using ἔ with
        | _ x y =>
          constructor
          · intro ῂ
            cases ᾤ : σ x
            · exact ⟨x, ᾤ, y, ῂ, rfl⟩
            · have 𝓏 : σ y = false := by cases h : σ y <;> [rfl; exact (A x y ῂ (ᾤ.trans h.symm)).elim]
              exact ⟨y, 𝓏, x, ῂ.symm, ἒ⟩
          · rintro ⟨t, _, s, Ώ, V⟩; rw [← V]; exact Ώ
      have Ὰ : (F : Set (Fin 4)).PairwiseDisjoint (λ t => (T.neighborFinset t).image (λ s => s(t, s))) := by
        intro ῶ 𝒟 ῴ 𝒽 S; rw [Function.onFun, Ἳ]
        intro e Ὲ Έ
        rcases Ὧ Ὲ with ⟨𝒸, ᾶ, rfl⟩; have ⟨Ῥ, ῄ, V⟩:=Ὧ Έ
        have ᾝ : ῶ ∈ s(ῴ, Ῥ) := V ▸ ἕ _ _
        rcases ἓ.mp ᾝ with rfl | rfl
        · exact S rfl
        · exact A ῴ ῶ ((SimpleGraph.mem_neighborFinset T _ _).mp ῄ) ((Ὥ 𝒽).2.trans (Ὥ 𝒟).2.symm)
      have ᾒ := ῲ.card_edgeFinset; simp [Fintype.card_fin] at ᾒ
      have ῒ : T.edgeFinset.card = 3 := by omega
      calc ∑ t ∈ F, T.degree t = ∑ t ∈ F, #((T.neighborFinset t).image (λ s => s(t, s))) := sum_congr rfl λ t _ => by
              rw [Ὄ (λ a _ b _ h => by rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl), Κ]
        _ = T.edgeFinset.card := by rw [𝒯, card_biUnion Ὰ]
        _ = 3 := ῒ
    have ᾠ : ∀ t ∈ F, 2 ≤ T.degree t := λ t ᾰ => by
      by_contra hlt; have := R t (o t (by omega)); rw [(Ὥ ᾰ).2] at this; exact ς this
    have ᾅ : #F = 1 := by
      have ῆ : 2 * #F ≤ 3 := by
        calc 2 * #F = ∑ _t ∈ F, 2 := by simp [mul_comm]
          _ ≤ ∑ t ∈ F, T.degree t := ὥ ᾠ
          _ = 3 := ᾈ
      have S : Ο F := by by_contra Ῑ; rw [not_nonempty_iff_eq_empty.mp Ῑ, sum_empty] at ᾈ; omega
      have := ώ S; omega
    have ᾎ : #(univ \ F) = 3 := by
      rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, ᾅ]
    have 𝓎 : 3 ≤ ∑ t : Fin 4, #(P t) := by
      calc 3 = ∑ _t ∈ univ \ F, 1 := by simp [ᾎ]
        _ ≤ ∑ t ∈ univ \ F, #(P t) := ὥ λ t ᾰ => by
            apply ώ (o t _)
            rw [← Κ]
            refine Ἔ (Ὀ λ s ᾁ => Ὦ ⟨ἷ s, ?_⟩) (Ἕ ᾅ)
            have Ὴ := (SimpleGraph.mem_neighborFinset T t s).mp ᾁ
            have 𝒷 : σ t = true := by
              cases h : σ t
              · exact ((ί ᾰ).2 (Ὦ ⟨ἷ t, h⟩)).elim
              · rfl
            cases 𝒞 : σ s
            · rfl
            · exact (A t s Ὴ (𝒷.trans 𝒞.symm)).elim
        _ ≤ ∑ t : Fin 4, #(P t) := sum_le_sum_of_subset (subset_univ _)
    omega
lemma Ō {G : ū} (ᾁ : ų G) (N : #G.verts ≤ 5) :
    Ŭ G ę∨Ŭ G Ě∨Ŭ G ě ∨
    Ŭ G Ĝ∨Ŭ G ĝ:=by
  have g : ŷ G:=by
    rcases Ł ᾁ with ᾈ | ⟨u,V,w,ᾀ,D,z,B⟩
    · exact ᾈ
    · exfalso
      rcases ł ᾁ V ᾀ D z B with
        ⟨R,P,F,q,-,-,e,v,A,S,a,m⟩
      have ᾃ:=É (by omega) F.1
      have ᾅ:=É (by omega) q.1
      have U:=ŀ a;have p : #R.verts=3:=by omega
      have s : #P.verts=3:=by omega
      have c : ∀ H : ū,ų H → #H.verts=3 → ∀ x∈H.verts,vertexDeg H x=2:=by
        intro H M ᾊ x j;have ᾂ:=Ë (by omega) M.1 j
        have ᾋ : vertexDeg H x ≤ 2:=by
          have ᾆ:=Ĉ H M;by_contra hgt
          have ᾄ : vertexDeg H x=3:=by
            have X : vertexDeg H x ≤ #H.edges:=Ὀ (Ὓ _ _);omega
          have n : ∀ f∈H.edges,x∈f:=by
            have T : H.edges.filter (λ f=>x∈f)=H.edges:=ὢ (Ὓ _ _) (by unfold vertexDeg at ᾄ;omega)
            intro f J;have hf':=𝕚 T▸J;exact (Ὥ hf').2
          apply M.1.1
          refine ⟨λ y=>if y=x then 0 else 1,λ f J => ?_⟩
          have C:=n f J;have K:=𝕙 H f J;have O : 0 < #(ὀ f x):=by rw [ὃ C];omega
          have ⟨y,Y⟩:=ὼ O;exact ⟨x,C,y,Ἢ Y,by simp [(ὴ Y).1]⟩
        omega
      have i:=Ę a;have L:=ė a.2.2.1 ((𝕕 a) 0).2 ((𝕕 a) 1).2 m
      have b : ∀ x∈G.verts,3 ≤ vertexDeg G x → x∈S 0∩S 1:=by
        intro x j l;rw [(𝕔 a)] at j;rcases ὶ j with o | t
        · rw [i.1 x o,c R F p x o] at l
          by_contra hnot;simp [hnot] at l
        · rw [i.2 x t,c P q s x (Ἢ t)] at l
          omega
      have W : 2 ≤ #(S 0∩S 1):=by
        have E : {u,w}⊆S 0∩S 1:=by
          intro x j;simp only [Ἥ,ἰ] at j;rcases j with rfl | rfl
          · exact b x V z
          · exact b x ᾀ B
        exact Ἔ (by rw [Ὁ D]) (Ὀ E)
      omega
  rcases g with ᾇ | Q
  · have ⟨r,ᾉ,d⟩:=ó ᾇ
    have ᾌ:=(â d).1;have I : (ò r ᾉ).verts.card=2*r+1:=card_range _;have k : r=1∨r=2:=by omega
    rcases k with rfl | rfl
    · exact Ἑ (à (á d) Ň)
    · exact Ἒ (Ἒ (Ἑ (à (á d) ň)))
  · rcases ŋ Q (by omega) with h | h | h | h | h | h
    · exact Ἒ (Ἑ h)
    · exact Ἒ (Ἒ (Ἒ (Ἑ h)))
    · exact Ἒ (Ἒ (Ἒ (Ἒ h)))
    · exfalso;have:=(â h).1;have Z : #Ğ.verts=6:=(by decide);omega
    · exfalso;have:=(â h).1;have Z : #ğ.verts=6:=(by decide);omega
    · exfalso;have:=(â h).1;have Z : #Ġ.verts=6:=(by decide);omega
lemma ō {p k G : ū} (hj : ż p k G) :
    ż k p G:=by
  have ⟨b,o,h,m,n,z,a,c,g,i,d,e,l,j,f⟩:=hj;refine ⟨b.symm,h,o,n,m,z,a,g,c,d,i,l,e,?_,?_⟩
  · rw [j,ὦ]
  · rw [f,ὦ (ὀ h n) (ὀ o m),ὦ ((k.edges.erase h).image _)]
def Ŏ : ū where
  verts:={3,4,5,6}
  edges:={{3,4},{3,5},{3,6},{4,5,6}}
  edge_sub:=by decide
  edge_card:=by decide
lemma ŏ : Ŭ Ě Ŏ:=⟨λ x=>x+3,by intro x _ y _ h;dsimp at h;omega,by decide,by decide⟩
def Ő (j i : ū) (h g : Ζ) (d e z : ℕ) (b : Bool) :
    Ε :=
  let ê₁ : Ζ → Ζ := λ f=>if d∈f then insert z (f.erase d) else f
  let ê₂ : Ζ → Ζ := λ f=>if e∈f then insert z (f.erase e) else f
  let a : Ζ := (h.erase d)∪(g.erase e)
  let c : Ζ := if b then insert z a else a
  insert c (((j.edges.erase h).image ê₁)∪((i.edges.erase g).image ê₂))
def ő (a b : ū) (d c z : ℕ) : Ζ := insert z ((a.verts.erase d)∪(b.verts.erase c))
def Œ (a b c _r₂ x : ℕ) : ℕ :=
  if x=a then 0 else if x=3 then 1 else if x=7 then 2
  else if x=b then 3 else if x=c then 4 else 5
def œ (a b d c x : ℕ) : ℕ :=
  if x=a then 0 else if x=3 then 1 else if x=b then 2
  else if x=d then 3 else if x=c then 4 else 5
lemma Ŕ {P X G : ū}
    (ῇ : Ŭ P ę) (Ὲ : Ŭ X Ě)
    (hj : ż P X G)
    (ᾕ : 2 ≤ #(G.verts.filter (λ x=>3 ≤ vertexDeg G x))) :
    Ŭ G ġ∨Ŭ G Ģ:=by
  have h2' : Ŭ X Ŏ:=à Ὲ ŏ;have ⟨ᾃ,d,ᾌ,ᾋ⟩:=ῇ;have ⟨ᾅ,j,ᾉ,ᾊ⟩:=h2';have ⟨ᾑ,ᾚ,ᾘ,ᾗ,ᾙ,z,l,ᾀ,ᾁ,ᾂ,ᾇ,Ᾱ,ᾼ,ᾟ,ῂ⟩:=hj;set r:=𝕛 ᾚ ᾃ;set s:=𝕛 ᾘ ᾅ;set o := ᾃ ᾗ;set n := ᾅ ᾙ;have he1' : r∈ę.edges:=ᾋ▸Ἠ _ ᾀ;have he2' : s∈Ŏ.edges:=ᾊ▸Ἠ _ ᾁ;have hv1' : o∈r:=Ἠ _ ᾂ;have hv2' : n∈s:=Ἠ _ ᾇ
  let ψ : ℕ → ℕ := λ x =>
    if x=z then 7 else if x∈P.verts then ᾃ x else ᾅ x
  have i : Disjoint ę.verts Ŏ.verts:=by decide
  have u : 7∉ę.verts:=by decide
  have t : 7∉Ŏ.verts:=by decide
  have ᾆ : ψ z = 7 := if_pos rfl
  have O : ∀ x ∈ P.verts.erase ᾗ, ψ x = ᾃ x := λ x C => by dsimp [ψ]; rw [if_neg (λ (h : x = z) => Ᾱ (h ▸ C)), if_pos (Ἢ C)]
  have L : ∀ x ∈ X.verts.erase ᾙ, ψ x = ᾅ x := λ x C => by dsimp [ψ]; rw [if_neg (λ (h : x = z) => ᾼ (h ▸ C)), if_neg (λ h => ύ ᾑ h (Ἢ C))]
  have ᾍ : ∀ x ∈ G.verts, (x = z ∧ ψ x = 7) ∨ (x ∈ P.verts.erase ᾗ ∧ ψ x = ᾃ x ∧ ψ x ∈ ę.verts) ∨ (x ∈ X.verts.erase ᾙ ∧ ψ x = ᾅ x ∧ ψ x ∈ Ŏ.verts) := λ x C => by
    rw [ᾟ] at C; rcases ά C with rfl | ᾩ
    · exact Ἑ ⟨rfl, ᾆ⟩
    · rcases ὶ ᾩ with J | K
      · exact Ἒ (Ἑ ⟨J, O x J, O x J ▸ ᾌ ▸ Ἠ ᾃ (Ἢ J)⟩)
      · exact Ἒ (Ἒ ⟨K, L x K, L x K ▸ ᾉ ▸ Ἠ ᾅ (Ἢ K)⟩)
  have k : ἑ ψ (G.verts : Set ℕ) := λ x C y ᾨ m => by
    rcases ᾍ x C with ⟨rfl, ᾧ⟩ | ⟨J, ᾔ, ᾜ⟩ | ⟨K, ᾔ, ᾦ⟩ <;>
    rcases ᾍ y ᾨ with ⟨rfl, ᾢ⟩ | ⟨Ᾰ, ᾐ, ᾫ⟩ | ⟨ᾷ, ᾐ, ᾥ⟩
    · rfl
    · exact ἢ (m.symm.trans ᾧ ▸ ᾫ) u
    · exact ἢ (m.symm.trans ᾧ ▸ ᾥ) t
    · exact ἢ (m.trans ᾢ ▸ ᾜ) u
    · exact d (Ἢ J) (Ἢ Ᾰ) (ᾔ.symm.trans (m.trans ᾐ))
    · exact ἢ (m ▸ ᾜ) (Ἴ.mp i ᾥ)
    · exact ἢ (m.trans ᾢ ▸ ᾦ) t
    · exact ἢ (𝕚 m ▸ ᾫ) (Ἴ.mp i ᾦ)
    · exact j (Ἢ K) (Ἢ ᾷ) (ᾔ.symm.trans (m.trans ᾐ))
  have c : ∀ (H : ū) (φ : ℕ → ℕ) (v : ℕ), ἑ φ (H.verts : Set ℕ) → v ∈ H.verts →
      (∀ x ∈ H.verts.erase v, ψ x = φ x) → ∀ f ⊆ H.verts, (f.erase v).image ψ = (f.image φ).erase (φ v) := by
    intro H φ v I ᾬ B f w; ext y; simp only [Ἡ, ἱ]; constructor
    · rintro ⟨x, ⟨N, F⟩, rfl⟩
      rw [B x (ή ⟨N, w F⟩)]; exact ⟨λ h => N (I (w F) ᾬ h), x, F, rfl⟩
    · rintro ⟨ᾱ, x, F, rfl⟩
      have N : x ≠ v := λ h => ᾱ (h ▸ rfl)
      exact ⟨x, ⟨N, F⟩, B x (ή ⟨N, w F⟩)⟩
  have ᾄ : G.verts.image ψ = ő ę Ŏ o n 7 := by
    rw [ᾟ, image_insert, image_union, ᾆ, c P ᾃ ᾗ d (𝕘 P ᾚ ᾀ ᾂ) O _ Subset.rfl,
      c X ᾅ ᾙ j (𝕘 X ᾘ ᾁ ᾇ) L _ Subset.rfl, ᾌ, ᾉ]; rfl
  have Z : G.edges.image (λ f => f.image ψ) = Ő ę Ŏ r s o n 7 l := by
    have S : ∀ (H ᾲ : ū) (φ : ℕ → ℕ) (e : Ζ) (v : ℕ), ἑ φ (H.verts : Set ℕ) →
        H.edges.image (λ f => 𝕛 f φ) = ᾲ.edges → e ∈ H.edges → v ∈ e → (∀ x ∈ H.verts.erase v, ψ x = φ x) →
        ((H.edges.erase e).image (λ f => if v ∈ f then 𝕢 z (ὀ f v) else f)).image (λ f => 𝕛 f ψ) =
        (ᾲ.edges.erase (𝕛 e φ)).image (λ f => if φ v ∈ f then 𝕢 7 (ὀ f (φ v)) else f) := by
      intro H ᾲ φ e v I ᾶ ᾭ ᾬ B
      have R : ∀ f ∈ H.edges, (if v ∈ f then 𝕢 z (ὀ f v) else f).image ψ =
          if φ v ∈ 𝕛 f φ then 𝕢 7 ((𝕛 f φ).erase (φ v)) else f.image φ := λ f w => by
        have ᾤ := c H φ v I (𝕘 H e ᾭ ᾬ) B f (𝕘 H f w)
        have q : φ v ∈ f.image φ ↔ v ∈ f := ⟨λ h => by rcases Ὧ h with ⟨b, ᾣ, ῃ⟩; exact I (𝕘 H f w ᾣ) (𝕘 H e ᾭ ᾬ) ῃ ▸ ᾣ, Ἠ φ⟩
        by_cases D : v ∈ f
        · simp [D, q.mpr D, ↓reduceIte, image_insert, ᾆ, ᾤ]
        · simp [D, mt q.mp D, ↓reduceIte]; rwa [Ὡ D, Ὡ (mt q.mp D)] at ᾤ
      have p : ∀ f ∈ H.edges, f.image φ ≠ e.image φ ↔ f ≠ e := λ f w => not_congr ⟨λ ᾝ => by
        ext a; constructor
        · intro ᾞ; have ⟨b, ᾛ, ᾓ⟩:=Ὧ (ᾝ ▸ Ἠ φ ᾞ); exact I (𝕘 H e ᾭ ᾛ) (𝕘 H f w ᾞ) ᾓ ▸ ᾛ
        · intro ᾞ; have ⟨b, ᾛ, ᾓ⟩:=Ὧ (𝕚 ᾝ ▸ Ἠ φ ᾞ); exact I (𝕘 H f w ᾛ) (𝕘 H e ᾭ ᾞ) ᾓ ▸ ᾛ, λ h => h ▸ rfl⟩
      rw [← ᾶ]; ext g; simp only [Ἡ, ἱ]; constructor
      · rintro ⟨_, ⟨f, ⟨ᾪ, A⟩, rfl⟩, rfl⟩; exact ⟨𝕛 f φ, ⟨(p f A).mpr ᾪ, f, A, rfl⟩, (R f A).symm⟩
      · rintro ⟨_, ⟨ᾎ, f, A, rfl⟩, rfl⟩; exact ⟨_, ⟨f, ⟨(p f A).mp ᾎ, A⟩, rfl⟩, R f A⟩
    rw [ῂ, image_insert, image_union]; unfold Ő; dsimp only; congr 1
    · cases l <;> simp [image_insert, image_union, ᾆ, c P ᾃ ᾗ d (𝕘 P ᾚ ᾀ ᾂ) O ᾚ (𝕘 P ᾚ ᾀ),
        c X ᾅ ᾙ j (𝕘 X ᾘ ᾁ ᾇ) L ᾘ (𝕘 X ᾘ ᾁ), r, s, o, n]
    · rw [S P ę ᾃ ᾚ ᾗ d ᾋ ᾀ ᾂ O, S X Ŏ ᾅ ᾘ ᾙ j ᾊ ᾁ ᾇ L]
  let H : ū :=
    { verts:=ő ę Ŏ o n 7
      edges:=Ő ę Ŏ r s o n 7 l
      edge_sub:=λ f w=>by
        rw [← Z] at w;rcases Ὧ w with ⟨g,ᾮ,rfl⟩;rw [← ᾄ];exact ὒ (𝕘 G g ᾮ)
      edge_card:=λ f w=>by
        rw [← Z] at w;rcases Ὧ w with ⟨g,ᾮ,rfl⟩;rw [Ὄ (k.mono (𝕘 G g ᾮ))];exact (𝕙 G) g ᾮ }
  have ᾡ : Ŭ G H:=⟨ψ,k,ᾄ,Z⟩
  have ᾈ : 2 ≤ (H.verts.filter (λ y=>3 ≤ #(H.edges.filter (λ f=>y∈f)))).card:=by
    have ᾖ : H.verts.filter (λ y=>3 ≤ #(H.edges.filter (λ f=>y∈f))) =
        (G.verts.filter (λ x=>3 ≤ vertexDeg G x)).image ψ := by
      ext y;simp only [ἧ,Ἡ]
      constructor
      · rintro ⟨ῄ,ᾯ⟩
        have Ά : y∈G.verts.image ψ := 𝕚 ᾄ▸ῄ;rcases Ὧ Ά with ⟨x,Y,rfl⟩;have U:=ģ (H:=H) k Z Y;exact ⟨x,⟨Y,U▸ᾯ⟩,rfl⟩
      · rintro ⟨x,⟨Y,ῆ⟩,rfl⟩
        have U:=ģ (H:=H) k Z Y;exact ⟨by change ψ x∈ő _ _ _ _ _;rw [← ᾄ];exact Ἠ ψ Y,by change 3 ≤ vertexDeg H (ψ x);rw [U];exact ῆ⟩
    rw [ᾖ,Ὄ (k.mono (Ὓ _ _))];exact ᾕ
  have ᾠ : ∀ r∈ę.edges,∀ s∈Ŏ.edges,∀ o∈r,∀ n∈s,∀ l : Bool,let V:=ő ę Ŏ o n 7
      let E:=Ő ę Ŏ r s o n 7 l
      2 ≤ (𝕝 V (λ y=>3 ≤ #(𝕝 E (λ f=>y∈f)))).card →
      ∃ Q∈ę.verts,∃ T∈ę.verts,∃ M∈Ŏ.verts,∃ W∈Ŏ.verts,((𝕛 V (Œ Q T M W)=ġ.verts∧𝕛 E (λ f=>𝕛 f (Œ Q T M W))=ġ.edges∧∀ x∈V,∀ y∈V,Œ Q T M W x=Œ Q T M W y → x=y)∨(𝕛 V (œ Q T M W)=Ģ.verts∧𝕛 E (λ f=>𝕛 f (œ Q T M W))=Ģ.edges∧∀ x∈V,∀ y∈V,œ Q T M W x=œ Q T M W y → x=y)):=by decide
  rcases ᾠ r he1' s he2' o hv1' n hv2' l ᾈ with
    ⟨Q,-,T,-,M,-,W,-,⟨ᾰ,Ὰ,ᾒ⟩ | ⟨ᾴ,ᾳ,ᾏ⟩⟩
  · exact Ἑ (à ᾡ ⟨Œ Q T M W,λ x C y ᾨ m=>ᾒ x C y ᾨ m,ᾰ,Ὰ⟩)
  · exact Ἒ (à ᾡ ⟨œ Q T M W,λ x C y ᾨ m=>ᾏ x C y ᾨ m,ᾴ,ᾳ⟩)
lemma ŕ {G : ū} (ᾂ : ų G) (R : #G.verts=6) :
    Ŭ G Ğ∨Ŭ G ğ∨Ŭ G Ġ ∨
    Ŭ G ġ∨Ŭ G Ģ:=by
  rcases Ł ᾂ with m | ⟨u,ᾀ,w,ᾁ,J,D,F⟩
  · rcases m with ᾈ | T
    · exfalso
      have ⟨r,ᾉ,I⟩:=ó ᾈ;have:=(â I).1;rw [show (ò r ᾉ).verts.card=2*r+1 from card_range _] at this;omega
    · rcases ŋ T (by omega) with h | h | h | h | h | h
      · exfalso;have:=(â h).1;have ᾊ : #Ě.verts=4:=(by decide);omega
      · exfalso;have:=(â h).1;have l : #Ĝ.verts=5:=(by decide);omega
      · exfalso;have:=(â h).1;have l : #ĝ.verts=5:=(by decide);omega
      · exact Ἑ h
      · exact Ἒ (Ἑ h)
      · exact Ἒ (Ἒ (Ἑ h))
  · rcases ł ᾂ ᾀ ᾁ J D F with
      ⟨j,z,p,y,-,-,e,v,A,S,a,q⟩
    have ᾄ:=É (by omega) p.1
    have ᾇ:=É (by omega) y.1
    have Z:=ŀ a
    have k : 2 ≤ #(G.verts.filter (λ x=>3 ≤ vertexDeg G x)):=by
      have C : {u,w}⊆G.verts.filter (λ x=>3 ≤ vertexDeg G x):=by
        intro x Y;simp only [Ἥ,ἰ] at Y;rcases Y with rfl | rfl
        · exact Ὦ ⟨ᾀ,D⟩
        · exact Ὦ ⟨ᾁ,F⟩
      exact Ἔ (by rw [Ὁ J]) (Ὀ C)
    have t : #(S 0)=1∨#(S 1)=1:=by
      by_contra hnot;push Not at hnot
      have K : 2 ≤ #(S 0):=by have:=ώ ((𝕕 a) 0).1;omega
      have L : 2 ≤ #(S 1):=by have:=ώ ((𝕕 a) 1).1;omega
      have M:=ė a.2.2.1 ((𝕕 a) 0).2 ((𝕕 a) 1).2 q
      have s : S 0∪S 1=e:=by
        rw [← a.2.2.2.2.2.2.2.2.1];ext x;simp [Fin.exists_fin_two]
      have ᾆ : 3 ≤ #e:=by
        have:=ὅ (S 0) (S 1);rw [s] at this;omega
      rcases Ō p (by omega) with V | N | Q | W | X
      · have ⟨φ,b,E,o⟩:=V
        have he':=o▸Ἠ _ a.2.2.1;have ᾅ:=Ὄ (b.mono (𝕘 j e a.2.2.1));have B : ∀ f∈ę.edges,#f ≤ 2:=by decide
        have:=B _ he';omega
      · have ⟨φ,b,E,o⟩:=N
        have hadm':=Ĥ b E o
          (((𝕕 a) 0).2.trans (𝕘 j e a.2.2.1))
          (((𝕕 a) 1).2.trans (𝕘 j e a.2.2.1)) q
        exact Ħ (o▸Ἠ _ a.2.2.1)
          (ὒ ((𝕕 a) 0).2)
          (ὒ ((𝕕 a) 1).2)
          (by rw [← image_union,s])
          (by rw [Ὄ (b.mono (((𝕕 a) 0).2.trans (𝕘 j e a.2.2.1)))];exact K)
          (by rw [Ὄ (b.mono (((𝕕 a) 1).2.trans (𝕘 j e a.2.2.1)))];exact L)
          hadm'
      · have:=(â Q).1;have l : #ě.verts=5:=(by decide);omega
      · have:=(â W).1;have l : #Ĝ.verts=5:=(by decide);omega
      · have:=(â X).1;have l : #ĝ.verts=5:=(by decide);omega
    have ᾃ:=ĉ a t;have n : (#j.verts=3∧#z.verts=4)∨(#j.verts=4∧#z.verts=3):=by omega
    have g : ∀ H : ū,ų H → #H.verts=3 → Ŭ H ę:=by
      intro H P ᾋ;rcases Ō P (by omega) with h | h | h | h | h
      · exact h
      · exfalso;have:=(â h).1;have ᾊ : #Ě.verts=4:=(by decide);omega
      · exfalso;have:=(â h).1;have l : #ě.verts=5:=(by decide);omega
      · exfalso;have:=(â h).1;have l : #Ĝ.verts=5:=(by decide);omega
      · exfalso;have:=(â h).1;have l : #ĝ.verts=5:=(by decide);omega
    have i : ∀ H : ū,ų H → #H.verts=4 → Ŭ H Ě:=by
      intro H P ᾋ;rcases Ō P (by omega) with h | h | h | h | h
      · exfalso;have:=(â h).1;have ᾌ : #ę.verts=3:=(by decide);omega
      · exact h
      · exfalso;have:=(â h).1;have l : #ě.verts=5:=(by decide);omega
      · exfalso;have:=(â h).1;have l : #Ĝ.verts=5:=(by decide);omega
      · exfalso;have:=(â h).1;have l : #ĝ.verts=5:=(by decide);omega
    rcases n with ⟨d,c⟩ | ⟨d,c⟩
    · rcases Ŕ (g j p d) (i z y c) ᾃ k with U | O
      · exact Ἒ (Ἒ (Ἒ (Ἑ U)))
      · exact Ἒ (Ἒ (Ἒ (Ἒ O)))
    · rcases Ŕ (g z y c) (i j p d) (ō ᾃ) k with U | O
      · exact Ἒ (Ἒ (Ἒ (Ἑ U)))
      · exact Ἒ (Ἒ (Ἒ (Ἒ O)))
lemma Ŗ : ∀ G : ū,ų G → #G.verts ≤ 7 → Α G:=by
  suffices ∀ m : ℕ,m ≤ 7 → ∀ G : ū,#G.verts ≤ m → ų G → Α G by
    intro G X ᾁ;exact this #G.verts ᾁ G ἠ X
  intro m;induction m with
  | zero =>
    intro _ G ᾖ X;have:=É (by omega) X.1;omega
  | succ m ᾎ =>
    intro ᾒ G ᾁ X;rcases Ł X with H | ⟨u,ᾇ,w,ᾋ,W,R,U⟩
    · exact ú H
    · rcases ł X ᾇ ᾋ W R U with
        ⟨j,M,ᾃ,E,ᾐ,ᾏ,e,v,A,S,a,q⟩
      have I:=ᾎ (by omega) j (by omega) ᾃ
      have F:=ᾎ (by omega) M (by omega) E
      by_cases t : #(S 0)=1∨#(S 1)=1
      · exact ž I F (ĉ a t)
      · exfalso
        push Not at t
        have C : 2 ≤ #(S 0):=by have:=ώ ((𝕕 a) 0).1;omega
        have D : 2 ≤ #(S 1):=by have:=ώ ((𝕕 a) 1).1;omega
        have s : S 0∪S 1=e:=by
          rw [← a.2.2.2.2.2.2.2.2.1];ext x;simp [Fin.exists_fin_two]
        have ᾅ:=ė a.2.2.1 ((𝕕 a) 0).2 ((𝕕 a) 1).2 q
        have ᾓ : 3 ≤ #e:=by
          have:=ὅ (S 0) (S 1);rw [s] at this;omega
        have ᾌ:=ŀ a;have ᾔ:=É (by omega) E.1
        have B : #j.verts ≤ 5:=by omega
        have r:=Ę a;rcases Ō ᾃ B with ᾊ | ᾆ | ᾉ | Z | ᾀ
        · have ⟨φ,b,_,d⟩:=ᾊ
          have he':=d▸Ἠ _ a.2.2.1;have ᾈ:=Ὄ (b.mono (𝕘 j e a.2.2.1));have z : ∀ f∈ę.edges,#f ≤ 2:=by decide
          have:=z _ he';omega
        · have ⟨φ,b,p,d⟩:=ᾆ
          have hadm':=Ĥ b p d
            (((𝕕 a) 0).2.trans (𝕘 j e a.2.2.1))
            (((𝕕 a) 1).2.trans (𝕘 j e a.2.2.1)) q
          exact Ħ (d▸Ἠ _ a.2.2.1)
            (ὒ ((𝕕 a) 0).2)
            (ὒ ((𝕕 a) 1).2)
            (by rw [← image_union,s])
            (by rw [Ὄ (b.mono (((𝕕 a) 0).2.trans (𝕘 j e a.2.2.1)))];exact C)
            (by rw [Ὄ (b.mono (((𝕕 a) 1).2.trans (𝕘 j e a.2.2.1)))];exact D)
            hadm'
        · have ⟨φ,b,_,d⟩:=ᾉ
          have he':=d▸Ἠ _ a.2.2.1;have ᾈ:=Ὄ (b.mono (𝕘 j e a.2.2.1));have z : ∀ f∈ě.edges,#f ≤ 2:=by decide
          have:=z _ he';omega
        ·
          have K : #j.verts=5:=by rw [(â Z).1];decide
          have J : #M.verts=3:=by omega
          have ⟨φ,b,p,d⟩:=Z
          have hadm':=Ĥ b p d
            (((𝕕 a) 0).2.trans (𝕘 j e a.2.2.1))
            (((𝕕 a) 1).2.trans (𝕘 j e a.2.2.1)) q
          have hdisjS':=(ħ (d▸Ἠ _ a.2.2.1)
            (ὒ ((𝕕 a) 0).2)
            (ὒ ((𝕕 a) 1).2)
            (by rw [← image_union,s])
            (by rw [Ὄ (b.mono (((𝕕 a) 0).2.trans (𝕘 j e a.2.2.1)))];exact C)
            (by rw [Ὄ (b.mono (((𝕕 a) 1).2.trans (𝕘 j e a.2.2.1)))];exact D)
            hadm').2.1
          have k : Ŭ M ę:=by
            rcases Ō E (by omega) with h | h | h | h | h
            · exact h
            · exfalso;have:=(â h).1;have ᾕ : #Ě.verts=4:=(by decide);omega
            · exfalso;have:=(â h).1;have ᾂ : #ě.verts=5:=(by decide);omega
            · exfalso;have:=(â h).1;have ᾂ : #Ĝ.verts=5:=(by decide);omega
            · exfalso;have:=(â h).1;have ᾂ : #ĝ.verts=5:=(by decide);omega
          have ⟨ψ,n,Q,O⟩:=k
          have c : ∀ x∈G.verts,3 ≤ vertexDeg G x → x∈j.verts ∧ φ x=0:=by
            intro x Y l;rw [(𝕔 a)] at Y;rcases ὶ Y with g | o
            · have P : x∉S 0∩S 1:=λ h =>
                ύ hdisjS' (Ἠ φ (ὲ h).1)
                  (Ἠ φ (ὲ h).2)
              rw [r.1 x g,if_neg P,add_zero,← ģ b d g] at l;have L:=p▸Ἠ φ g;have i : ∀ y∈Ĝ.verts,3 ≤ vertexDeg Ĝ y → y=0:=by decide
              exact ⟨g,i (φ x) L l⟩
            · rw [r.2 x o,← ģ n O (Ἢ o)] at l
              have T:=Q▸Ἠ ψ (Ἢ o);have i : ∀ y∈ę.verts,¬ (3 ≤ vertexDeg ę y):=by decide
              exact (i (ψ x) T l).elim
          have hu':=c u ᾇ R;have hw':=c w ᾋ U;exact W (b hu'.1 hw'.1 (hu'.2.trans hw'.2.symm))
        ·
          have K : #j.verts=5:=by rw [(â ᾀ).1];decide
          have J : #M.verts=3:=by omega
          have ⟨φ,b,p,d⟩:=ᾀ
          have hadm':=Ĥ b p d
            (((𝕕 a) 0).2.trans (𝕘 j e a.2.2.1))
            (((𝕕 a) 1).2.trans (𝕘 j e a.2.2.1)) q
          have ᾄ:=(Ĩ (d▸Ἠ _ a.2.2.1)
            (ὒ ((𝕕 a) 0).2)
            (ὒ ((𝕕 a) 1).2)
            (by rw [← image_union,s])
            (by rw [Ὄ (b.mono (((𝕕 a) 0).2.trans (𝕘 j e a.2.2.1)))];exact C)
            (by rw [Ὄ (b.mono (((𝕕 a) 1).2.trans (𝕘 j e a.2.2.1)))];exact D)
            hadm').2
          have k : Ŭ M ę:=by
            rcases Ō E (by omega) with h | h | h | h | h
            · exact h
            · exfalso;have:=(â h).1;have ᾕ : #Ě.verts=4:=(by decide);omega
            · exfalso;have:=(â h).1;have ᾂ : #ě.verts=5:=(by decide);omega
            · exfalso;have:=(â h).1;have ᾂ : #Ĝ.verts=5:=(by decide);omega
            · exfalso;have:=(â h).1;have ᾂ : #ĝ.verts=5:=(by decide);omega
          have ⟨ψ,n,Q,O⟩:=k
          have c : ∀ x∈G.verts,3 ≤ vertexDeg G x → x∈j.verts ∧ φ x=0:=by
            intro x Y l;rw [(𝕔 a)] at Y;rcases ὶ Y with g | o
            · by_cases N : x∈S 0∩S 1
              · have V:=έ ⟨Ἠ φ (ὲ N).1,Ἠ φ (ὲ N).2⟩
                rcases ᾄ with ⟨ᾍ,ᾑ⟩ | ⟨ᾍ,ᾑ⟩ <;> rw [ᾍ,ᾑ] at V
                · exact ⟨g,by have : ({0,3} : Ζ)∩{0,4}={0}:=(by decide);exact ἰ.mp (this▸V)⟩
                · exact ⟨g,by have : ({0,4} : Ζ)∩{0,3}={0}:=(by decide);exact ἰ.mp (this▸V)⟩
              · rw [r.1 x g,if_neg N,add_zero,← ģ b d g] at l
                have L:=p▸Ἠ φ g;have i : ∀ y∈ĝ.verts,3 ≤ vertexDeg ĝ y → y=0:=by decide
                exact ⟨g,i (φ x) L l⟩
            · rw [r.2 x o,← ģ n O (Ἢ o)] at l
              have T:=Q▸Ἠ ψ (Ἢ o);have i : ∀ y∈ę.verts,¬ (3 ≤ vertexDeg ę y):=by decide
              exact (i (ψ x) T l).elim
          have hu':=c u ᾇ R;have hw':=c w ᾋ U;exact W (b hu'.1 hw'.1 (hu'.2.trans hw'.2.symm))
def ŗ : ū where
  verts:={0,1,2,3,4,5,6,7}
  edges:={{0,1},{0,2},{1,3},{2,4},{5,6},{5,7},{0,3,5},{0,4,6,7}}
  edge_sub:=by decide
  edge_card:=by decide
def Ř : ū where
  verts:={0,1,3}
  edges:={{0,1},{1,3},{0,3}}
  edge_sub:=by decide
  edge_card:=by decide
def ř : ū where
  verts:={8,2,4,5,6,7}
  edges:={{8,2},{2,4},{5,6},{5,7},{8,4,6,7},{8,5}}
  edge_sub:=by decide
  edge_card:=by decide
def Ś : ū where
  verts:={0,1,2,3,4,5,6,7}
  edges:={{0,2},{0,3},{1,2},{1,4},{1,5},{6,7},{2,3,6},{4,5,7}}
  edge_sub:=by decide
  edge_card:=by decide
def ś : ū where
  verts:={1,4,5,7}
  edges:={{1,4},{1,5},{4,5,7},{1,7}}
  edge_sub:=by decide
  edge_card:=by decide
def Ŝ : ū where
  verts:={8,0,2,3,6}
  edges:={{0,2},{0,3},{8,2},{2,3,6},{8,6}}
  edge_sub:=by decide
  edge_card:=by decide
def ŝ : ū where
  verts:={0,1,2,3,4,5,6,7}
  edges:={{0,2},{0,3},{1,2},{1,4},{1,5},{6,7},{2,3,6},{2,4,5,7}}
  edge_sub:=by decide
  edge_card:=by decide
def Ş : ū where
  verts:={2,1,4,5}
  edges:={{1,2},{1,4},{1,5},{2,4,5}}
  edge_sub:=by decide
  edge_card:=by decide
def ş : ū where
  verts:={8,0,3,6,7}
  edges:={{0,8},{0,3},{8,3,6},{6,7},{8,7}}
  edge_sub:=by decide
  edge_card:=by decide
def Š : ū where
  verts:={0,1,2,3,4,5,6,7}
  edges:={{0,2},{0,5},{1,3},{1,4},{3,4,5},{6,7},{1,5,6},{2,5,7}}
  edge_sub:=by decide
  edge_card:=by decide
def š : ū where
  verts:={5,0,2}
  edges:={{0,2},{0,5},{2,5}}
  edge_sub:=by decide
  edge_card:=by decide
def Ţ : ū where
  verts:={8,1,3,4,6,7}
  edges:={{1,3},{1,4},{3,4,8},{6,7},{1,8,6},{8,7}}
  edge_sub:=by decide
  edge_card:=by decide
lemma ţ : Α ŗ :=
  ž (Ŗ _ (ċ Ř [0,1,3] (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide)) (by decide))
    (Ŗ _ (ċ ř [8,2,4,5,6,7] (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide)) (by decide))
    ⟨by decide,{0,3},{8,5},0,8,0,true,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
lemma Ť : Α Ś :=
  ž (Ŗ _ (ċ ś [1,4,5,7] (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide)) (by decide))
    (Ŗ _ (ċ Ŝ [8,0,2,3,6] (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide)) (by decide))
    ⟨by decide,{1,7},{8,6},1,8,1,false,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
lemma ť : Α ŝ :=
  ž (Ŗ _ (ċ Ş [2,1,4,5] (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide)) (by decide))
    (Ŗ _ (ċ ş [8,0,3,6,7] (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide)) (by decide))
    ⟨by decide,{2,4,5},{8,7},2,8,2,true,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
lemma Ŧ : Α Š :=
  ž (Ŗ _ (ċ š [5,0,2] (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide)) (by decide))
    (Ŗ _ (ċ Ţ [8,1,3,4,6,7] (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide)) (by decide))
    ⟨by decide,{2,5},{8,7},5,8,5,true,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
lemma ŧ {n C G P F : ū} {e : Ζ} {v : ℕ} {A S : Fin 2 → Ζ}
    (O : Ÿ 2 n C G e v A S)
    {s o : ℕ → ℕ}
    (m : ἑ s (n.verts : Set ℕ)) (D : n.verts.image s=P.verts)
    (ᾇ : n.edges.image (λ f=>f.image s)=P.edges)
    (k : ἑ o (C.verts : Set ℕ)) (B : C.verts.image o=F.verts)
    (Z : C.edges.image (λ f=>f.image o)=F.edges)
    (w : Disjoint P.verts F.verts) :
    ∃ H : ū,Ŭ G H∧H.verts=P.verts∪(F.verts.erase (o v))∧H.edges=(P.edges.erase (e.image s))∪(F.edges.filter (λ f => o v∉f)) ∪
        {(S 0).image s∪(A 0).image o,(S 1).image s∪(A 1).image o}:=by
  rcases O with ⟨-,l,ᾆ,ᾒ,ᾑ,ᾉ,W,p,ᾍ,X,ᾎ⟩;let ψ : ℕ → ℕ := λ x=>if x∈n.verts then s x else o x
  have z : ἑ ψ (G.verts : Set ℕ):=by
    intro x U y ᾊ t;rw [X] at U ᾊ;rcases ὶ U with I | N <;> rcases ὶ ᾊ with L | K
    · simp [ψ,I,L,↓reduceIte] at t;exact m I L t
    · have r : y∉n.verts:=λ h=>ύ l h (Ἢ K)
      simp [ψ,I,r,↓reduceIte] at t
      exact (ύ w (D▸Ἠ s I)
        (t▸B▸Ἠ o (Ἢ K))).elim
    · have q : x∉n.verts:=λ h=>ύ l h (Ἢ N)
      simp [ψ,q,L,↓reduceIte] at t
      exact (ύ w (D▸Ἠ s L)
        (𝕚 t▸B▸Ἠ o (Ἢ N))).elim
    · have q : x∉n.verts:=λ h=>ύ l h (Ἢ N)
      have r : y∉n.verts:=λ h=>ύ l h (Ἢ K);simp [ψ,q,r,↓reduceIte] at t;exact k (Ἢ N) (Ἢ K) t
  have d : ∀ f : Ζ,f⊆n.verts → f.image ψ = f.image s:=λ f J =>
    ὔ (λ x U=>by simp [ψ,J U])
  have c : ∀ f : Ζ,f⊆C.verts → f.image ψ = f.image o:=λ f J =>
    ὔ (λ x U=>by
      have R : x∉n.verts:=λ h=>ύ l h (J U);simp [ψ,R])
  have ᾁ : G.verts.image ψ = P.verts∪(F.verts.erase (o v)):=by
    rw [X,image_union,d _ (ὤ _),D,c _ (ὖ _ _)];congr 1;rw [← B];ext y;simp only [Ἡ,ἱ];constructor
    · rintro ⟨x,⟨ᾐ,M⟩,rfl⟩
      exact ⟨λ h=>ᾐ (k M ᾒ h),x,M,rfl⟩
    · rintro ⟨ᾋ,x,M,rfl⟩
      exact ⟨x,⟨λ h=>ᾋ (h▸rfl),M⟩,rfl⟩
  have Q : G.edges.image (λ f=>f.image ψ) =
      (P.edges.erase (e.image s))∪(F.edges.filter (λ f => o v∉f)) ∪
        {(S 0).image s∪(A 0).image o,(S 1).image s∪(A 1).image o}:=by
    have u : ∀ i : Fin 2,A i⊆C.verts:=λ i y ᾊ=>by
      exact (𝕘 C) _ ((Ὥ (W▸Ἠ _ (ἷ i))).1) (Ἣ ᾊ)
    rw [ᾎ,image_union,image_union];congr 1
    · congr 1
      · rw [← ᾇ];ext g;simp only [Ἡ,ἱ]
        constructor
        · rintro ⟨f,⟨ᾃ,j⟩,rfl⟩
          rw [d f (𝕘 n f j)];refine ⟨?_,f,j,rfl⟩;intro ᾄ;apply ᾃ;ext a;constructor
          · intro V
            have ⟨b,ᾀ,T⟩:=Ὧ (ᾄ▸Ἠ s V);exact m (𝕘 n e ᾆ ᾀ) (𝕘 n f j V) T▸ᾀ
          · intro V
            have ⟨b,ᾀ,T⟩:=Ὧ (𝕚 ᾄ▸Ἠ s V);exact m (𝕘 n f j ᾀ) (𝕘 n e ᾆ V) T▸ᾀ
        · rintro ⟨ᾂ,f,j,rfl⟩
          exact ⟨f,⟨λ h=>ᾂ (h▸rfl),j⟩,d f (𝕘 n f j)⟩
      · rw [← Z];ext g;simp only [Ἡ,ἧ]
        constructor
        · rintro ⟨f,⟨j,ᾌ⟩,rfl⟩
          rw [c f (𝕘 C f j)];refine ⟨⟨f,j,rfl⟩,λ E => ?_⟩;have ⟨b,Y,ᾏ⟩:=Ὧ E;exact ᾌ (k (𝕘 C f j Y) ᾒ ᾏ▸Y)
        · rintro ⟨⟨f,j,rfl⟩,ᾅ⟩
          exact ⟨f,⟨j,λ h=>ᾅ (Ἠ o h)⟩,c f (𝕘 C f j)⟩
    · ext g;simp only [Ἡ,ἷ,true_and,Ἥ,ἰ]
      constructor
      · rintro ⟨_,⟨i,rfl⟩,rfl⟩
        rw [image_union,d _ ((p i).2.trans (𝕘 n e ᾆ)),c _ (u i)];fin_cases i <;> simp
      · rintro (rfl | rfl)
        · exact ⟨S 0∪A 0,⟨0,rfl⟩,by rw [image_union,d _ ((p 0).2.trans (𝕘 n e ᾆ)),c _ (u 0)]⟩
        · exact ⟨S 1∪A 1,⟨1,rfl⟩,by rw [image_union,d _ ((p 1).2.trans (𝕘 n e ᾆ)),c _ (u 1)]⟩
  let H : ū :=
    { verts:=P.verts∪(F.verts.erase (o v))
      edges:=(P.edges.erase (𝕛 e s))∪(F.edges.filter (λ f => o v∉f)) ∪
        {(S 0).image s∪(A 0).image o,(S 1).image s∪(A 1).image o}
      edge_sub:=λ f J=>by
        rw [← Q] at J;rcases Ὧ J with ⟨g,ᾈ,rfl⟩;rw [← ᾁ];exact ὒ (𝕘 G g ᾈ)
      edge_card:=λ f J=>by
        rw [← Q] at J;rcases Ὧ J with ⟨g,ᾈ,rfl⟩;rw [Ὄ (z.mono (𝕘 G g ᾈ))];exact (𝕙 G) g ᾈ }
  exact ⟨H,⟨ψ,z,ᾁ,Q⟩,rfl,rfl⟩
lemma Ũ {b i G c : ū} {e : Ζ} {v : ℕ} {A S : Fin 2 → Ζ}
    (a : Ÿ 2 b i G e v A S) (g : Ź b (S 0) (S 1))
    (j : 2 ≤ #(S 0)) (h : 2 ≤ #(S 1)) (l : S 0 ∪ S 1 = e)
    {φ : ℕ → ℕ} (hi : ἑ φ (b.verts : Set ℕ)) (k : b.verts.image φ = c.verts)
    (d : b.edges.image (λ f => f.image φ) = c.edges) :
    e.image φ ∈ c.edges ∧ (S 0).image φ ⊆ e.image φ ∧ (S 1).image φ ⊆ e.image φ ∧
    (S 0).image φ ∪ (S 1).image φ = e.image φ ∧ 2 ≤ #((S 0).image φ) ∧
    2 ≤ #((S 1).image φ) ∧ Ź c ((S 0).image φ) ((S 1).image φ) :=
  ⟨d ▸ Ἠ _ a.2.2.1, ὒ ((𝕕 a) 0).2,
   ὒ ((𝕕 a) 1).2, by rw [← image_union, l],
   by rw [Ὄ (hi.mono (((𝕕 a) 0).2.trans (𝕘 b e a.2.2.1)))]; exact j,
   by rw [Ὄ (hi.mono (((𝕕 a) 1).2.trans (𝕘 b e a.2.2.1)))]; exact h,
   Ĥ hi k d (((𝕕 a) 0).2.trans (𝕘 b e a.2.2.1))
     (((𝕕 a) 1).2.trans (𝕘 b e a.2.2.1)) g⟩
lemma ũ {H d G s : ū} {e : Ζ} {v : ℕ} {A S : Fin 2 → Ζ}
    (j : Ÿ 2 H d G e v A S) {φ : ℕ → ℕ}
    (hi : ἑ φ (d.verts : Set ℕ)) (D : d.edges.image (λ f => f.image φ) = s.edges)
    (r : φ v = 8) {P Q : Ζ}
    (E : s.edges.filter (λ f => 8 ∈ f) = {insert 8 P, insert 8 Q}) (u : 8 ∉ P) (w : 8 ∉ Q) :
    ((A 0).image φ = P ∧ (A 1).image φ = Q) ∨ ((A 0).image φ = Q ∧ (A 1).image φ = P) := by
  have z : (d.edges.filter (λ f => v ∈ f)).image (λ f => f.image φ) = s.edges.filter (λ f => 8 ∈ f) := by
    rw [← D]; ext g; simp only [Ἡ, ἧ]; constructor
    · rintro ⟨f, ⟨a, b⟩, rfl⟩; exact ⟨⟨f, a, rfl⟩, r ▸ Ἠ φ b⟩
    · rintro ⟨⟨f, a, rfl⟩, I⟩; have ⟨b, h, x⟩:=Ὧ I
      exact ⟨f, ⟨a, hi (𝕘 d f a h) j.2.2.2.1 (x.trans r.symm) ▸ h⟩, rfl⟩
  rw [(𝕖 j), E] at z
  have p : ∀ i : Fin 2, 8 ∉ (A i).image φ := λ i F => by
    have ⟨y, l, t⟩:=Ὧ F
    have hm' := (Ὥ ((𝕖 j) ▸ Ἠ _ (ἷ i))).1
    exact ((𝕗 j) i).1 (hi (𝕘 d _ hm' (Ἣ l)) j.2.2.2.1 (t.trans r.symm) ▸ l)
  have k : ∀ i : Fin 2, (A i).image φ = P ∨ (A i).image φ = Q := λ i => by
    have c : insert 8 ((A i).image φ) ∈ ({insert 8 P, insert 8 Q} : Ε) :=
      z ▸ ὰ ⟨insert v (A i), Ἠ _ (ἷ i), by rw [image_insert, r]⟩
    simp only [Ἥ, ἰ] at c
    rcases c with c | c
    · left; rw [← ὕ (p i), c, ὕ u]
    · right; rw [← ὕ (p i), c, ὕ w]
  have o : (A 0).image φ ≠ (A 1).image φ := λ q => by
    apply ἢ (j.2.2.2.2.1 _) (by decide : (0 : Fin 2) ≠ 1)
    have C := (Ὥ ((𝕖 j) ▸ Ἠ _ (ἷ 0))).1
    have B := (Ὥ ((𝕖 j) ▸ Ἠ _ (ἷ 1))).1
    ext y; constructor <;> intro l
    · have ⟨b, h, m⟩:=Ὧ (q ▸ Ἠ φ l)
      exact hi (𝕘 d _ B (Ἣ h)) (𝕘 d _ C (Ἣ l)) m ▸ h
    · have ⟨b, h, m⟩:=Ὧ (𝕚 q ▸ Ἠ φ l)
      exact hi (𝕘 d _ C (Ἣ h)) (𝕘 d _ B (Ἣ l)) m ▸ h
  rcases k 0 with n | n <;> rcases k 1 with c | c
  · exact (o (n.trans c.symm)).elim
  · exact Ἑ ⟨n, c⟩
  · exact Ἒ ⟨n, c⟩
  · exact (o (n.trans c.symm)).elim
lemma Ū :
    ∀ G : ū, ų G → ¬ Α G → #G.verts = 8 → Ŭ G Β := by
  intro G Ὺ W ῑ
  have ᾳ : ∃ u ∈ G.verts, ∃ w ∈ G.verts, u ≠ w ∧ 3 ≤ vertexDeg G u ∧ 3 ≤ vertexDeg G w := by
    rcases Ł Ὺ with Ὰ | Ό
    · exact (W (ú Ὰ)).elim
    · exact Ό
  have ⟨u, ῧ, w, Ῥ, ῃ, ᾷ, ᾰ⟩:=ᾳ
  rcases ł Ὺ ῧ Ῥ ῃ ᾷ ᾰ with
    ⟨ᾞ, ᾇ, ᾚ, ᾢ, Ύ, Ῡ, e, v, A, S, k, D⟩
  have ᾑ := Ŗ ᾞ ᾚ (by omega)
  have ᾕ := Ŗ ᾇ ᾢ (by omega)
  have N : 2 ≤ #(S 0) := by
    by_contra hlt; have ῠ : #(S 0) = 1 := by have := ώ ((𝕕 k) 0).1; omega
    exact W (ž ᾑ ᾕ (ĉ k (Ἑ ῠ)))
  have R : 2 ≤ #(S 1) := by
    by_contra hlt; have ῠ : #(S 1) = 1 := by have := ώ ((𝕕 k) 1).1; omega
    exact W (ž ᾑ ᾕ (ĉ k (Ἒ ῠ)))
  have F : S 0 ∪ S 1 = e := by rw [← k.2.2.2.2.2.2.2.2.1]; ext x; simp [Fin.exists_fin_two]
  have ῐ := ė k.2.2.1 ((𝕕 k) 0).2 ((𝕕 k) 1).2 D
  have ῴ : 3 ≤ #e := by have := ὅ (S 0) (S 1); rw [F] at this; omega
  have ῲ := ŀ k
  have Ή := É (by omega) ᾚ.1
  have ῌ := É (by omega) ᾢ.1
  have l : ∀ {A B : ū}, Ŭ A B → #A.verts ≠ #B.verts → False := λ h ῢ => ῢ (â h).1
  have Ὴ : 5 ≤ #ᾞ.verts := by
    by_contra hlt
    rcases Ō ᾚ (by omega) with ᾦ | ᾪ | ᾫ | ᾧ | ᾨ
    · have ⟨φ, ᾊ, _, ᾁ⟩:=ᾦ
      have Ί:=Ὄ (ᾊ.mono (𝕘 ᾞ e k.2.2.1))
      have := (by decide : ∀ f ∈ ę.edges, #f ≤ 2) _ (ᾁ ▸ Ἠ _ k.2.2.1); omega
    · have ⟨φ, ᾊ, ᾍ, ᾁ⟩:=ᾪ
      have ⟨a, b, c, d, f, g, ᾎ⟩:=Ũ k D N R F ᾊ ᾍ ᾁ
      exact Ħ a b c d f g ᾎ
    · exact l ᾫ (by have : #ě.verts = 5 := (by decide); omega)
    · exact l ᾧ (by have : #Ĝ.verts = 5 := (by decide); omega)
    · exact l ᾨ (by have : #ĝ.verts = 5 := (by decide); omega)
  have ῂ : (#ᾞ.verts = 5 ∧ #ᾇ.verts = 4) ∨ (#ᾞ.verts = 6 ∧ #ᾇ.verts = 3) := by omega
  have ᾥ := Ę k
  have n : ∀ {X ᾌ : ū} (ψ τ : ℕ → ℕ), ἑ ψ (ᾇ.verts : Set ℕ) → ᾇ.verts.image ψ = X.verts →
      ᾇ.edges.image (λ f => f.image ψ) = X.edges → (∀ a ∈ X.verts, ∀ b ∈ X.verts, τ a = τ b → a = b) →
      X.verts.image τ = ᾌ.verts → X.edges.image (λ f => f.image τ) = ᾌ.edges → τ (ψ v) = 8 →
      ∃ ᾋ : ℕ → ℕ, ἑ ᾋ (ᾇ.verts : Set ℕ) ∧ ᾇ.verts.image ᾋ = ᾌ.verts ∧ ᾇ.edges.image (λ f => f.image ᾋ) = ᾌ.edges ∧ ᾋ v = 8 :=
    λ ψ τ Ῐ J ᾄ Ὶ ῤ ῖ ΰ =>
      ⟨τ ∘ ψ, λ x ᾀ y ᾗ ᾈ => Ῐ ᾀ ᾗ (Ὶ _ (J ▸ Ἠ ψ ᾀ) _ (J ▸ Ἠ ψ ᾗ) ᾈ),
        by rw [image_comp, J, ῤ],
        by rw [← ῖ, ← ᾄ]; ext g; simp only [Ἡ]; exact ⟨λ ⟨f, hf, h⟩ => ⟨f.image ψ, ⟨f, hf, rfl⟩, by rw [← image_comp, h]⟩, λ ⟨_, ⟨f, hf, rfl⟩, h⟩ => ⟨f, hf, by rw [image_comp, h]⟩⟩,
        ΰ⟩
  have ᾠ : ∀ (H K : ū) (ᾂ : ℕ → ℕ), Ŭ G H → Α K → ἑ ᾂ (H.verts : Set ℕ) →
      (H.verts = K.verts ∧ H.edges = K.edges ∨ H.verts.image ᾂ = K.verts ∧ H.edges.image (λ f => 𝕛 f ᾂ) = K.edges) → False :=
    λ H K ᾂ Y Ῠ ᾉ h => W (Ž (h.elim (λ ⟨ᾍ, ᾁ⟩ => Ž Ῠ (á ⟨id, Set.injOn_id _, by simpa using ᾍ, by simpa using ᾁ⟩))
      (λ ⟨ᾍ, ᾁ⟩ => Ž Ῠ (á ⟨ᾂ, ᾉ, ᾍ, ᾁ⟩))) (á Y))
  rcases ῂ with ⟨ᾬ, Ῑ⟩ | ⟨ᾬ, Ῑ⟩
  · have ᾟ : Ŭ ᾇ Ě := by
      rcases Ō ᾢ (by omega) with h | h | h | h | h
      · exact (l h (by have : #ę.verts = 3 := (by decide); omega)).elim
      · exact h
      · exact (l h (by have : #ě.verts = 5 := (by decide); omega)).elim
      · exact (l h (by have : #Ĝ.verts = 5 := (by decide); omega)).elim
      · exact (l h (by have : #ĝ.verts = 5 := (by decide); omega)).elim
    let ᾌ : ū := ⟨{5,6,7,8}, {{5,6},{5,7},{5,8},{6,7,8}}, by decide, by decide⟩
    have L : ∃ ᾋ : ℕ → ℕ, ἑ ᾋ (ᾇ.verts : Set ℕ) ∧ ᾇ.verts.image ᾋ = ᾌ.verts ∧
        ᾇ.edges.image (λ f => 𝕛 f ᾋ) = ᾌ.edges ∧ ᾋ v = 8 := by
      have ⟨ψ, s, J, ᾄ⟩:=ᾟ
      have ᾜ : vertexDeg ᾇ v = 2 := by
        unfold vertexDeg; rw [(𝕖 k), Ὄ]
        · simp
        · intro i _ j _ ᾱ; apply k.2.2.2.2.1; dsimp at ᾱ
          rw [← ὕ ((𝕗 k) i).1, ᾱ, ὕ ((𝕗 k) j).1]
      have ᾘ : ψ v = 1 ∨ ψ v = 2 ∨ ψ v = 3 :=
        (by decide : ∀ y ∈ Ě.verts, vertexDeg Ě y = 2 → y = 1 ∨ y = 2 ∨ y = 3) _
          (J ▸ Ἠ ψ k.2.2.2.1) (by rw [ģ s ᾄ k.2.2.2.1, ᾜ])
      rcases ᾘ with h | h | h
      · exact n ψ (λ y => if y=0 then 5 else if y=1 then 8 else if y=2 then 6 else 7) s J ᾄ (by decide) (by decide) (by decide) (by simp [h])
      · exact n ψ (λ y => if y=0 then 5 else if y=2 then 8 else if y=1 then 6 else 7) s J ᾄ (by decide) (by decide) (by decide) (by simp [h])
      · exact n ψ (λ y => if y=0 then 5 else if y=3 then 8 else if y=1 then 6 else 7) s J ᾄ (by decide) (by decide) (by decide) (by simp [h])
    have ⟨ᾋ, o, ᾆ, O, Z⟩:=L
    have q := ũ k o O Z (P := {5}) (Q := {6,7}) (by decide) (by decide) (by decide)
    rcases Ō ᾚ (by omega) with ᾦ | ᾪ | ᾫ | ᾧ | ᾨ
    · exact (l ᾦ (by have : #ę.verts = 3 := (by decide); omega)).elim
    · exact (l ᾪ (by have : #Ě.verts = 4 := (by decide); omega)).elim
    · exfalso; have ⟨φ, ᾊ, _, ᾁ⟩:=ᾫ
      have Ί:=Ὄ (ᾊ.mono (𝕘 ᾞ e k.2.2.1))
      have := (by decide : ∀ f ∈ ě.edges, #f ≤ 2) _ (ᾁ ▸ Ἠ _ k.2.2.1); omega
    · have ⟨I, m, t, r⟩:=ᾧ
      have ⟨a, b, c, d, f, g, ᾎ⟩:=Ũ k D N R F m t r
      have M := ħ a b c d f g ᾎ
      have ⟨H, Y, C, p⟩:=ŧ k m t r o ᾆ O (by decide)
      have ᾓ : ∀ Ᾱ ᾲ:Ζ, Ᾱ ⊆ {1,2,3,4} → ᾲ ⊆ {1,2,3,4} → Ᾱ ∪ ᾲ = {1,2,3,4} → #Ᾱ = 2 → #ᾲ = 2 →
          H.verts = Ĝ.verts ∪ (ᾌ.verts.erase 8) → H.edges = (Ĝ.edges.erase {1,2,3,4}) ∪ (ᾌ.edges.filter (λ f => 8 ∉ f)) ∪ {Ᾱ ∪ {5}, ᾲ ∪ {6,7}} →
          Ŭ H Β := by
        intro Ᾱ ᾲ Ά Έ ᾩ ῄ ᾯ ᾙ ᾼ
        rcases Ὃ.mp ῄ with ⟨a, b, ῥ, rfl⟩; rcases Ὃ.mp ᾯ with ⟨c, d, ῦ, rfl⟩
        have ᾴ : ∀ a ∈ ({1,2,3,4} : Ζ), ∀ b ∈ ({1,2,3,4} : Ζ), ∀ c ∈ ({1,2,3,4} : Ζ), ∀ d ∈ ({1,2,3,4} : Ζ),
            a ≠ b → c ≠ d → ({a,b} : Ζ) ∪ {c,d} = {1,2,3,4} →
            let V : Ζ := Ĝ.verts ∪ (ᾌ.verts.erase 8)
            let E : Ε := (Ĝ.edges.erase {1,2,3,4}) ∪ (ᾌ.edges.filter (λ f => 8 ∉ f)) ∪ {{a,b} ∪ {5}, {c,d} ∪ {6,7}}
            let ρ : ℕ → ℕ := λ x => if x=0 then 0 else if x=5 then 1 else if x=a then 2 else if x=b then 3 else if x=c then 4 else if x=d then 5 else if x=6 then 6 else 7
            (∀ x ∈ V, ∀ y ∈ V, ρ x = ρ y → x = y) ∧ 𝕛 V ρ = obstructionQ.verts ∧ 𝕛 E (λ f => 𝕛 f ρ) = obstructionQ.edges := by decide
        rcases ᾴ a (Ά (Ὣ)) b (Ά (Ὢ))
          c (Έ (Ὣ)) d (Έ (Ὢ)) ῥ ῦ ᾩ with ⟨ᾭ, ῡ, ΐ⟩
        exact ⟨_, λ x ᾀ y ᾗ ᾈ => ᾭ x (ᾙ ▸ ᾀ) y (ᾙ ▸ ᾗ) ᾈ, ᾙ ▸ ῡ, ᾼ ▸ ΐ⟩
      rw [Z] at C p; rw [M.1] at p
      have ᾔ:=M.1 ▸ b
      have ᾒ:=M.1 ▸ c
      have hScov':=M.1 ▸ d
      rcases q with ⟨T, U⟩ | ⟨T, U⟩
      · rw [T, U] at p; exact à Y (ᾓ _ _ ᾔ ᾒ hScov' M.2.2.1 M.2.2.2 C p)
      · rw [T, U] at p
        exact à Y (ᾓ _ _ ᾒ ᾔ (by rw [ὦ]; exact hScov') M.2.2.2 M.2.2.1 C
          (by rw [p]; congr 1; ext f; simp [or_comm]))
    · exfalso; have ⟨I, m, t, r⟩:=ᾨ
      have ⟨a, b, c, d, f, g, ᾎ⟩:=Ũ k D N R F m t r
      have ᾤ := Ĩ a b c d f g ᾎ
      have ⟨H, Y, C, p⟩:=ŧ k m t r o ᾆ O (by decide)
      rw [Z] at C p; rw [ᾤ.1] at p
      let ᾂ : ℕ → ℕ := λ x => if x=1 then 2 else if x=2 then 1 else if x=3 then 4 else if x=4 then 3 else x
      have ᾉ : ἑ ᾂ (H.verts : Set ℕ) := λ x ᾀ y ᾗ ᾈ => (by rw [C]; decide : ∀ x ∈ H.verts, ∀ y ∈ H.verts, ᾂ x = ᾂ y → x = y) x ᾀ y ᾗ ᾈ
      rcases ᾤ.2 with ⟨ᾅ, ᾃ⟩ | ⟨ᾅ, ᾃ⟩ <;> rcases q with ⟨T, U⟩ | ⟨T, U⟩ <;>
        rw [ᾅ, ᾃ, T, U] at p <;> exact ᾠ H _ ᾂ Y ţ ᾉ (by rw [C, p]; decide)
  · exfalso
    have ᾡ : Ŭ ᾇ ę := by
      rcases Ō ᾢ (by omega) with h | h | h | h | h
      · exact h
      · exact (l h (by have : #Ě.verts = 4 := (by decide); omega)).elim
      · exact (l h (by have : #ě.verts = 5 := (by decide); omega)).elim
      · exact (l h (by have : #Ĝ.verts = 5 := (by decide); omega)).elim
      · exact (l h (by have : #ĝ.verts = 5 := (by decide); omega)).elim
    let ᾌ : ū := ⟨{6,7,8}, {{6,7},{6,8},{7,8}}, by decide, by decide⟩
    have L : ∃ ᾋ : ℕ → ℕ, ἑ ᾋ (ᾇ.verts : Set ℕ) ∧ ᾇ.verts.image ᾋ = ᾌ.verts ∧
        ᾇ.edges.image (λ f => 𝕛 f ᾋ) = ᾌ.edges ∧ ᾋ v = 8 := by
      have ⟨ψ, s, J, ᾄ⟩:=ᾡ
      have ᾏ : ψ v = 0 ∨ ψ v = 1 ∨ ψ v = 2 := by
        have := J ▸ Ἠ ψ k.2.2.2.1; simpa only [ę, Ἥ, ἰ] using this
      rcases ᾏ with h | h | h
      · exact n ψ (λ y => if y=0 then 8 else if y=1 then 6 else 7) s J ᾄ (by decide) (by decide) (by decide) (by simp [h])
      · exact n ψ (λ y => if y=1 then 8 else if y=0 then 6 else 7) s J ᾄ (by decide) (by decide) (by decide) (by simp [h])
      · exact n ψ (λ y => if y=2 then 8 else if y=0 then 6 else 7) s J ᾄ (by decide) (by decide) (by decide) (by simp [h])
    have ⟨ᾋ, o, ᾆ, O, Z⟩:=L
    have q := ũ k o O Z (P := {6}) (Q := {7}) (by decide) (by decide) (by decide)
    have ᾖ : ∀ y ∈ ᾇ.verts.erase v, ¬ (3 ≤ vertexDeg ᾇ y) := λ y ᾗ ᾮ => by
      rw [← ģ o O (Ἢ ᾗ)] at ᾮ
      exact (by decide : ∀ z ∈ ᾌ.verts, ¬ (3 ≤ vertexDeg ᾌ z)) _ (ᾆ ▸ Ἠ ᾋ (Ἢ ᾗ)) ᾮ
    have ᾐ : ∀ (ῆ : ū) (ῒ : ℕ) (I : ℕ → ℕ), ἑ I (ᾞ.verts : Set ℕ) →
        ᾞ.verts.image I = ῆ.verts → ᾞ.edges.image (λ f => 𝕛 f I) = ῆ.edges →
        (∀ x ∈ S 0 ∩ S 1, I x = ῒ) → (∀ z ∈ ῆ.verts, 3 ≤ vertexDeg ῆ z → z = ῒ) → False := by
      intro ῆ ῒ I ᾊ ᾍ ᾁ ῳ ῗ
      have ᾝ : ∀ x ∈ G.verts, 3 ≤ vertexDeg G x → x ∈ ᾞ.verts ∧ I x = ῒ := λ x ᾀ ᾣ => by
        rw [(𝕔 k)] at ᾀ; rcases ὶ ᾀ with ᾛ | Ὲ
        · by_cases Ᾰ : x ∈ S 0 ∩ S 1
          · exact ⟨ᾛ, ῳ x Ᾰ⟩
          · rw [ᾥ.1 x ᾛ, if_neg Ᾰ, add_zero, ← ģ ᾊ ᾁ ᾛ] at ᾣ
            exact ⟨ᾛ, ῗ _ (ᾍ ▸ Ἠ I ᾛ) ᾣ⟩
        · rw [ᾥ.2 x Ὲ] at ᾣ; exact (ᾖ x Ὲ ᾣ).elim
      have hu' := ᾝ u ῧ ᾷ; have hw' := ᾝ w Ῥ ᾰ
      exact ῃ (ᾊ hu'.1 hw'.1 (hu'.2.trans hw'.2.symm))
    rcases ŕ ᾚ ᾬ with Ὸ | Ὼ | ῶ | ῷ | ᾁ
    · have ⟨I, ᾊ, ᾍ, ᾁ⟩:=Ὸ
      have ⟨a, b, c, d, f, g, ᾎ⟩:=Ũ k D N R F ᾊ ᾍ ᾁ
      exact ᾐ Ğ 0 I ᾊ ᾍ ᾁ (λ x ᾀ => (ύ (Ļ a b c d f g ᾎ) (Ἠ I (ὲ ᾀ).1) (Ἠ I (ὲ ᾀ).2)).elim) (by decide)
    · have ⟨I, ᾊ, ᾍ, ᾁ⟩:=Ὼ
      have ⟨a, b, c, d, f, g, ᾎ⟩:=Ũ k D N R F ᾊ ᾍ ᾁ
      exact ᾐ ğ 1 I ᾊ ᾍ ᾁ (λ x ᾀ => ἰ.mp ((ļ a b c d f g ᾎ) (έ ⟨Ἠ I (ὲ ᾀ).1, Ἠ I (ὲ ᾀ).2⟩))) (by decide)
    · have ⟨I, ᾊ, ᾍ, ᾁ⟩:=ῶ
      have ⟨a, b, c, d, f, g, ᾎ⟩:=Ũ k D N R F ᾊ ᾍ ᾁ
      exact ᾐ Ġ 2 I ᾊ ᾍ ᾁ (λ x ᾀ => ἰ.mp ((Ľ a b c d f g ᾎ) (έ ⟨Ἠ I (ὲ ᾀ).1, Ἠ I (ὲ ᾀ).2⟩))) (by decide)
    · have ⟨I, m, t, r⟩:=ῷ
      have ⟨a, b, c, d, f, g, ᾎ⟩:=Ũ k D N R F m t r
      have ῇ := ľ a b c d f g ᾎ
      have ⟨H, Y, C, p⟩:=ŧ k m t r o ᾆ O (by decide)
      rw [Z] at C p; rw [ῇ.1] at p
      let ᾂ : ℕ → ℕ := λ x => if x=6 then 7 else if x=7 then 6 else x
      have ᾉ : ἑ ᾂ (H.verts : Set ℕ) := λ x ᾀ y ᾗ ᾈ => (by rw [C]; decide : ∀ x ∈ H.verts, ∀ y ∈ H.verts, ᾂ x = ᾂ y → x = y) x ᾀ y ᾗ ᾈ
      rcases ῇ.2 with ⟨ᾅ, ᾃ⟩ | ⟨ᾅ, ᾃ⟩ | ⟨ᾅ, ᾃ⟩ | ⟨ᾅ, ᾃ⟩ <;> rcases q with ⟨T, U⟩ | ⟨T, U⟩ <;>
        rw [ᾅ, ᾃ, T, U] at p <;> first | exact ᾠ H _ ᾂ Y Ť ᾉ (by rw [C, p]; decide) | exact ᾠ H _ ᾂ Y ť ᾉ (by rw [C, p]; decide)
    · have ⟨I, m, t, r⟩:=ᾁ
      have ⟨a, b, c, d, f, g, ᾎ⟩:=Ũ k D N R F m t r
      have ᾶ := Ŀ a b c d f g ᾎ
      have ⟨H, Y, C, p⟩:=ŧ k m t r o ᾆ O (by decide)
      rw [Z] at C p; rw [ᾶ.1] at p
      let ᾂ : ℕ → ℕ := λ x => if x=6 then 7 else if x=7 then 6 else x
      have ᾉ : ἑ ᾂ (H.verts : Set ℕ) := λ x ᾀ y ᾗ ᾈ => (by rw [C]; decide : ∀ x ∈ H.verts, ∀ y ∈ H.verts, ᾂ x = ᾂ y → x = y) x ᾀ y ᾗ ᾈ
      rcases ᾶ.2 with ⟨ᾅ, ᾃ⟩ | ⟨ᾅ, ᾃ⟩ <;> rcases q with ⟨T, U⟩ | ⟨T, U⟩ <;>
        rw [ᾅ, ᾃ, T, U] at p <;> exact ᾠ H _ ᾂ Y Ŧ ᾉ (by rw [C, p]; decide)
end ù
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_07856.main :=
  ⟨fun _ _ _ _ _ _ _ _ a b c _ d => ù.Û a b c d,
   fun _ _ _ _ _ _ _ a b c => ù.ß a b c,
   ù.ć, ù.Ĉ, fun G h => ù.ï G h,
   ⟨ù.Č, ù.Ė⟩, ù.Ŗ, ù.Ū⟩
