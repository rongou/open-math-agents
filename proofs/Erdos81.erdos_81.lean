import FormalConjectures.ErdosProblems.«81»
import Mathlib
open SimpleGraph Finset
universe u_1 u_2 u_3
lemma qa : ∀ {α : Type u_1} {p : α → Prop} [DecidablePred p] {s : Finset α} {a : α}, a ∈ Finset.filter p s ↔ a ∈ s ∧ p a := mem_filter
lemma qb : ∀ {α : Type u_1} {s t : Finset α}, Disjoint s t ↔ ∀ ⦃a : α⦄, a ∈ s → a ∉ t := Finset.disjoint_left
abbrev qc {α : Type u_1} [Fintype α] : Finset α := Finset.univ
lemma qd : ∀ {α : Type u_1} [DecidableEq α] {x : α} {z : Sym2 α}, x ∈ z.toFinset ↔ x ∈ z := Sym2.mem_toFinset
lemma qe : ∀ {α : Type u_1} {a b c : α}, a ∈ s(b, c) ↔ a = b ∨ a = c := Sym2.mem_iff
lemma qf : ∀ {α : Type u_1} [Mul α] [Zero α] [Preorder α] {a b c : α} [PosMulMono α], b ≤ c → 0 ≤ a → a * b ≤ a * c := mul_le_mul_of_nonneg_left
lemma qg : ∀ {α : Type u_1} [Mul α] [Zero α] [Preorder α] {a b c : α} [MulPosMono α], b ≤ c → 0 ≤ a → b * a ≤ c * a := mul_le_mul_of_nonneg_right
lemma qh : ∀ {α : Type u_1} {β : Type u_2} [DecidableEq β] {f : α → β} {s : Finset α} {b : β}, b ∈ Finset.image f s ↔ ∃ a ∈ s, f a = b := mem_image
lemma qi : ∀ {α : Type u_1} {s t : Finset α}, s ⊆ t → #s ≤ #t := card_le_card
lemma qj : ∀ {α : Type u_1} (p : α → Prop) [DecidablePred p] (s : Finset α), Finset.filter p s ⊆ s := filter_subset
lemma qk : ∀ {α : Type u_1} [DecidableEq α] {s t : Finset α} {a : α}, a ∈ s \ t ↔ a ∈ s ∧ a ∉ t := mem_sdiff
lemma ql : ∀ {α : Type u_1} [DecidableEq α] {a b : α} {s : Finset α}, a ∈ s.erase b ↔ a ≠ b ∧ a ∈ s := mem_erase
lemma qm : ∀ {α : Type u_1} [DecidableEq α] {s t : Finset α} {a : α}, a ∈ s ∪ t ↔ a ∈ s ∨ a ∈ t := mem_union
lemma qo : ∀ {α : Type u_1} {a b : α}, s(a, b) = s(b, a) := Sym2.eq_swap
lemma qp : ∀ {α : Type u_1} [DecidableEq α] {s : Finset α} {a b : α}, a ∈ Insert.insert b s ↔ a = b ∨ a ∈ s := mem_insert
lemma qq : ∀ {α : Type u_1} [DecidableEq α] {a : α} {s₁ s₂ : Finset α}, a ∈ s₁ ∩ s₂ ↔ a ∈ s₁ ∧ a ∈ s₂ := mem_inter
lemma qr : ∀ {α : Type u_1} {β : Type u_2} {s : Finset α} {t : α → Finset β} [DecidableEq β] {b : β}, b ∈ s.biUnion t ↔ ∃ a ∈ s, b ∈ t a := mem_biUnion
lemma qs : ∀ {V : Type u_1} {G : SimpleGraph V} {e : Sym2 V} [Fintype ↑G.edgeSet], e ∈ G.edgeFinset ↔ e ∈ G.edgeSet := mem_edgeFinset
lemma qt : ∀ {α : Type u_1} {x y z w : α}, s(x, y) = s(z, w) ↔ x = z ∧ y = w ∨ x = w ∧ y = z := Sym2.eq_iff
lemma qw : ∀ {α : Type u_1} [DecidableEq α] {x y : α}, s(x, y).toFinset = {x, y} := Sym2.toFinset_mk_eq
lemma qx : ∀ {α : Type u_1} {x y : α} {z : Sym2 α}, x ≠ y → (x ∈ z ∧ y ∈ z ↔ z = s(x, y)) := Sym2.mem_and_mem_iff
lemma qy : ∀ {ι : Type u_1} {M : Type u_2} [AddCommMonoid M] (s : Finset ι) (p : ι → Prop) [DecidablePred p] [(x : ι) → Decidable ¬p x] (f : ι → M), ∑ x ∈ s with p x, f x + ∑ x ∈ s with ¬p x, f x = ∑ x ∈ s, f x := Finset.sum_filter_add_sum_filter_not
lemma qz : ∀ {α : Type u_1} {β : Type u_2} {s : Finset α} {t : Finset β} (i : (a : α) → a ∈ s → β), (∀ (a : α) (ha : a ∈ s), i a ha ∈ t) → (∀ (a₁ : α) (ha₁ : a₁ ∈ s) (a₂ : α) (ha₂ : a₂ ∈ s), i a₁ ha₁ = i a₂ ha₂ → a₁ = a₂) → (∀ b ∈ t, ∃ a, ∃ (ha : a ∈ s), i a ha = b) → #s = #t := Finset.card_bij
lemma q0 : ∀ {ι : Type u_1} {M : Type u_2} {s : Finset ι} [AddCommMonoid M] (b : M), ∑ _x ∈ s, b = #s • b := Finset.sum_const
lemma q1 {α : Type u_1} [Semiring α] [PartialOrder α] [IsOrderedRing α] (n : ℕ) : (0 : α) ≤ (n : α) := Nat.cast_nonneg n
lemma q2 {R : Type u_1} [AddGroupWithOne R] {m n : ℕ} (h : m ≤ n) : ((n - m : ℕ) : R) = (n : R) - (m : R) := Nat.cast_sub h
lemma q3 : ∀ (n : ℕ), n.choose 2 = n * (n - 1) / 2 := Nat.choose_two_right
lemma q5 : ∀ {α : Type u_1} {β : Type u_2} {fst : α} {snd : β} {fst_1 : α} {snd_1 : β}, (fst, snd) = (fst_1, snd_1) → fst = fst_1 ∧ snd = snd_1 := Prod.mk.inj
lemma q6 {α : Sort u_1} {p : α → Prop} {a1 a2 : Subtype p} (h : a1.val = a2.val) : a1 = a2 := Subtype.ext h
lemma q7 : ∀ {α : Type u_1} (G : SimpleGraph α) [DecidableRel G.Adj] {s t : Finset α} {x : α × α}, x ∈ G.interedges s t ↔ x.1 ∈ s ∧ x.2 ∈ t ∧ G.Adj x.1 x.2 := SimpleGraph.mem_interedges_iff
lemma q8 : ∀ {α : Type u_1} [DecidableEq α] {s : Finset α} {a : α} (t : Finset α), a ∈ s → a ∈ s ∪ t := mem_union_left
lemma q9 : ∀ {α : Type u_1} [DecidableEq α] {t : Finset α} {a : α} (s : Finset α), a ∈ t → a ∈ s ∪ t := mem_union_right
lemma ra : ∀ {ι : Type u_1} {M : Type u_2} {s : Finset ι} [AddCommMonoid M] (p : ι → Prop) [DecidablePred p] (f : ι → M), ∑ a ∈ s with p a, f a = ∑ a ∈ s, if p a then f a else 0 := Finset.sum_filter
lemma rb {α : Type u_1} [DecidableEq α] {s t : Finset α} : s \ t ⊆ s := sdiff_subset
lemma rc : ∀ {α : Type u_1} {s t : Finset α} [DecidableEq α], s ⊆ t → #(t \ s) = #t - #s := card_sdiff_of_subset
lemma rd : ∀ {α : Type u_1} {s : Finset α} {a : α} [DecidableEq α], a ∈ s → #(s.erase a) = #s - 1 := card_erase_of_mem
lemma re : ∀ {α : Type u_1} [LinearOrder α] (a b : α), b ≤ Max.max a b := le_max_right
lemma rf : ∀ {α : Type u_1} [LinearOrder α] (a b : α), Min.min a b ≤ b := min_le_right
lemma rg : ∀ {α : Type u_1} [NonAssocSemiring α] (n : ℕ) (a : α), n • a = ↑n * a := nsmul_eq_mul
lemma rh : ∀ {α : Type u_1} [DecidableEq α] (s t : Finset α), #(s ∪ t) ≤ #s + #t := card_union_le
lemma ri : ∀ {α : Type u_1} [Preorder α] {a b c : α}, a < b → b ≤ c → a < c := lt_of_lt_of_le
lemma rj : ∀ {α : Type u_1} {n : ℕ} {s t : Finset α}, s ∈ Finset.powersetCard n t ↔ s ⊆ t ∧ #s = n := mem_powersetCard
lemma rl : ∀ {α : Type u_1} {β : Type u_2} {s : Finset α} {f : α → β} [DecidableEq β], #(Finset.image f s) ≤ #s := card_image_le
lemma rm : ∀ {α : Type u_1} {β : Type u_2} [DecidableEq β] {s : Finset α} (f : α → β) {a : α}, a ∈ s → f a ∈ Finset.image f s := mem_image_of_mem
lemma rn : ∀ {α : Type u_1} [DecidableEq α] (a : α) (s : Finset α), s.erase a ⊆ s := erase_subset
lemma ro {α : Type u_1} {a b : α} : b ∈ ({a} : Finset α) ↔ b = a := mem_singleton
lemma rp : ∀ {ι : Type u_1} {M : Type u_2} {s : Finset ι} [AddCommMonoid M] {f g : ι → M}, ∑ x ∈ s, (f x + g x) = ∑ x ∈ s, f x + ∑ x ∈ s, g x := sum_add_distrib
lemma rq : ∀ {α : Type u_1} {β : Type u_2} {γ : Type u_3} [AddCommMonoid β] {s : Finset γ} {t : Finset α} {f : γ → α → β}, ∑ x ∈ s, ∑ y ∈ t, f x y = ∑ y ∈ t, ∑ x ∈ s, f x y := Finset.sum_comm
lemma rr : ∀ {α : Type u_1} {s t : Finset α}, Disjoint s t ↔ ∀ ⦃a : α⦄, a ∈ t → a ∉ s := Finset.disjoint_right
namespace OMA.R_Erdos81_erdos_81_R1
open SimpleGraph Finset
def H1:Prop :=
 ∀ (n:ℕ) (G:SimpleGraph (Fin n)) [DecidableRel G.Adj],G.IsChordal →
   ∀ S:Finset (Fin n),
     (∃ u∈S,∃ v∈S,u ≠ v ∧ ¬ G.Adj u v) →
     ∃ u∈S,∃ v∈S,u ≠ v ∧ ¬ G.Adj u v ∧
       G.IsClique ((S.filter (fun w ↦ G.Adj u w)):Set (Fin n)) ∧
       G.IsClique ((S.filter (fun w ↦ G.Adj v w)):Set (Fin n))
def H2:Prop :=
 ∀ (L:ℕ),3<=L->∀ ζ:ℝ,0 < ζ →
   ∃ n₀:ℕ,∀ n:ℕ,n₀<=n->∀ (G:SimpleGraph (Fin n)) [DecidableRel G.Adj] (M:ℝ),
     (∀ z:Sym2 (Fin n)->ℝ,
       (∀ Q:Finset (Fin n),2<=Q.card->Q.card<=L->G.IsClique (Q:Set (Fin n)) →
         ∑ e∈G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈Q),z e<=1) →
       ∑ e∈G.edgeFinset,z e<=M) →
     ∃ P:Finset (Finset (Fin n)),G.IsCliqueEdgePartition P ∧
       (P.card:ℝ)<=M+ζ*(n:ℝ) ^ 2
def H3:Prop :=
 ∀ (n:ℕ) (G:SimpleGraph (Fin n)) [DecidableRel G.Adj] (C R:Finset (Fin n)) (τ:ℕ),
   Disjoint C R->3<=C.card →
   (∀ u∈C,(R.filter (fun r ↦ ¬ G.Adj u r)).card<=τ) →
   3*((C.card+1) / 2)+4*τ<=R.card+3 →
   ∃ φ:Sym2 (Fin n)->Fin n,
     (∀ u∈C,∀ v∈C,G.Adj u v →
       φ s(u,v)∈R ∧ G.Adj u (φ s(u,v)) ∧ G.Adj v (φ s(u,v))) ∧
     (∀ u∈C,∀ v∈C,∀ w∈C,v ≠ w->G.Adj u v->G.Adj u w →
       φ s(u,v) ≠ φ s(u,w))
lemma exists_simplicial_outside_clique (h1:H1) {n:ℕ} {G:SimpleGraph (Fin n)}
   [DecidableRel G.Adj]
   (hG:G.IsChordal) (S C:Finset (Fin n)) (hC:G.IsClique (C:Set (Fin n)))
   (hne:(S \ C).Nonempty) :
   ∃ v∈S \ C,G.IsClique ((S.filter (fun w ↦ G.Adj v w)):Set (Fin n)):=by
 by_cases hS:G.IsClique (S:Set (Fin n))
 · obtain ⟨v,hv⟩:=hne
   refine ⟨v,hv,?_⟩
   exact fun x hx y hy hxy ↦ hS (qa.mp hx).1 (qa.mp hy).1 hxy
 · have hnon:∃ u∈S,∃ v∈S,u ≠ v ∧ ¬ G.Adj u v:=by
     unfold SimpleGraph.IsClique Set.Pairwise at hS
     push Not at hS
     rcases hS with ⟨u,hu,v,hv,huv,hna⟩
     exact ⟨u,hu,v,hv,huv,hna⟩
   obtain ⟨u,huS,v,hvS,huv,hna,huSimp,hvSimp⟩:=h1 n G hG S hnon
   by_cases huC:u∈C
   · have hvC:v ∉ C:=fun hvC ↦ hna (hC huC hvC huv)
     exact ⟨v,qk.mpr ⟨hvS,hvC⟩,hvSimp⟩
   · exact ⟨u,qk.mpr ⟨huS,huC⟩,huSimp⟩
lemma chordal_no_c4 {n:ℕ} {G:SimpleGraph (Fin n)} (hG:G.IsChordal)
   {a b w₁ w₂:Fin n} (hab:a ≠ b) (hnab:¬ G.Adj a b)
   (hw12:w₁ ≠ w₂) (hnw12:¬ G.Adj w₁ w₂)
   (haw1:G.Adj a w₁) (haw2:G.Adj a w₂)
   (hbw1:G.Adj b w₁) (hbw2:G.Adj b w₂):False:=by
 have haw1_ne:a ≠ w₁:=haw1.ne
 have haw2_ne:a ≠ w₂:=haw2.ne
 have hbw1_ne:b ≠ w₁:=hbw1.ne
 have hbw2_ne:b ≠ w₂:=hbw2.ne
 let f:Fin 4->Fin n:=![a,w₁,b,w₂]
 have hfinj:Function.Injective f:=by
   intro i j hij
   fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
   all_goals first | exact absurd hij haw1_ne | exact absurd hij hab | exact absurd hij haw2_ne
                   | exact absurd hij.symm haw1_ne | exact absurd hij hbw1_ne.symm
                   | exact absurd hij hw12 | exact absurd hij.symm hab
                   | exact absurd hij hbw1_ne | exact absurd hij hbw2_ne
                   | exact absurd hij.symm haw2_ne | exact absurd hij.symm hw12
                   | exact absurd hij.symm hbw2_ne
 have hnba:¬ G.Adj b a:=fun h ↦ hnab h.symm
 have hnw21:¬ G.Adj w₂ w₁:=fun h ↦ hnw12 h.symm
 have hfadj:∀ i j:Fin 4,G.Adj (f i) (f j) ↔ (cycleGraph 4).Adj i j:=by
   intro i j
   fin_cases i <;> fin_cases j <;>
     simp [f,cycleGraph_adj,hnab,hnba,hnw12,hnw21,haw1,haw2,hbw1,hbw2,
       haw1.symm,haw2.symm,hbw1.symm,hbw2.symm] <;> decide
 exact hG 4 (by norm_num) ⟨⟨⟨f,hfinj⟩,hfadj _ _⟩⟩
lemma clique_edges_le {n:ℕ} {G:SimpleGraph (Fin n)} [DecidableRel G.Adj]
   {S Q:Finset (Fin n)} (hQS:Q ⊆ S) (hQ:G.IsClique (Q:Set (Fin n))) :
   Q.card.choose 2<=(G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈S)).card:=by
 by_cases hQ2:Q.card < 2
 · rw [Nat.choose_eq_zero_of_lt hQ2]
   exact Nat.zero_le _
 have hn_pos:0 < n:=by
   have:=card_le_univ Q
   simp at this
   omega
 have hinj:(Q.powersetCard 2).card ≤
     (G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈S)).card:=by
   refine Finset.card_le_card_of_injOn (fun p ↦ if hp:p.card=2 then
     s((p.orderEmbOfFin hp ⟨0,by norm_num⟩),(p.orderEmbOfFin hp ⟨1,by norm_num⟩))
     else s(⟨0,hn_pos⟩,⟨0,hn_pos⟩)) ?_ ?_
   · intro p hp
     have hp2:=rj.mp hp
     have h0:p.orderEmbOfFin hp2.2 ⟨0,by norm_num⟩∈p:=orderEmbOfFin_mem p hp2.2 ⟨0,by norm_num⟩
     have h1:p.orderEmbOfFin hp2.2 ⟨1,by norm_num⟩∈p:=orderEmbOfFin_mem p hp2.2 ⟨1,by norm_num⟩
     have hlt:p.orderEmbOfFin hp2.2 ⟨0,by norm_num⟩ < p.orderEmbOfFin hp2.2 ⟨1,by norm_num⟩ :=
       (p.orderEmbOfFin hp2.2).strictMono (by decide)
     simp only [mem_coe,qa,qs,dif_pos hp2.2]
     refine ⟨hQ (hp2.1 h0) (hp2.1 h1) (ne_of_lt hlt),?_⟩
     intro x hx
     rcases qe.mp hx with rfl | rfl
     · exact hQS (hp2.1 h0)
     · exact hQS (hp2.1 h1)
   · intro p₁ hp₁ p₂ hp₂ hEq
     have h1:=rj.mp hp₁
     have h2:=rj.mp hp₂
     simp only [dif_pos h1.2,dif_pos h2.2] at hEq
     have hset:∀ (p:Finset (Fin n)) (hp:p.card=2),
         p={p.orderEmbOfFin hp ⟨0,by norm_num⟩,p.orderEmbOfFin hp ⟨1,by norm_num⟩}:=by
       intro p hp
       have hlt:p.orderEmbOfFin hp ⟨0,by norm_num⟩ < p.orderEmbOfFin hp ⟨1,by norm_num⟩ :=
         (p.orderEmbOfFin hp).strictMono (by decide)
       apply Finset.eq_of_subset_of_card_le
       · intro x hx
         have hr:=range_orderEmbOfFin p hp
         have:x∈Set.range (p.orderEmbOfFin hp):=by rw [hr]; exact hx
         rcases this with ⟨idx,rfl⟩
         fin_cases idx <;> simp
       · rw [card_pair (ne_of_lt hlt),hp]
     rw [hset p₁ h1.2,hset p₂ h2.2]
     have:=congrArg Sym2.toFinset hEq
     simpa [qw] using this
 simpa [card_powersetCard] using hinj
lemma edge_filter_erase_split {n:ℕ} (G:SimpleGraph (Fin n)) [DecidableRel G.Adj]
   (S:Finset (Fin n)) {v:Fin n} (hv:v∈S) (f:Sym2 (Fin n)->ℝ) :
   ∑ e∈G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈S),f e =
     (∑ e∈G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈S.erase v),f e) +
     ∑ u∈(S.erase v).filter (fun u ↦ G.Adj v u),f s(v,u):=by
 let ES:=G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈S)
 let E1:=G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈S.erase v)
 let E2:=ES.filter (fun e ↦ v∈e)
 have h1:E1=ES.filter (fun e ↦ v ∉ e):=by
   ext e
   simp only [E1,ES,qa]
   constructor
   · rintro ⟨he,hsub⟩
     refine ⟨⟨he,fun x hx ↦ (ql.mp (hsub x hx)).2⟩,fun hv' ↦ (ql.mp (hsub v hv')).1 rfl⟩
   · rintro ⟨⟨he,hsub⟩,hnv⟩
     exact ⟨he,fun x hx ↦ ql.mpr ⟨fun hxv ↦ hnv (hxv ▸ hx),hsub x hx⟩⟩
 have hsum:=(qy ES (fun e ↦ v∈e) f).symm
 rw [← h1] at hsum
 have hbij:∑ e∈E2,f e=∑ u∈(S.erase v).filter (fun u ↦ G.Adj v u),f s(v,u):=by
   symm
   refine Finset.sum_bij (fun u _ ↦ s(v,u)) ?_ ?_ ?_ ?_
   · intro u hu
     rw [qa,ql] at hu
     rw [qa,qa,qs]
     refine ⟨⟨hu.2,?_⟩,by simp⟩
     intro x hx
     rcases qe.mp hx with rfl | rfl
     · exact hv
     · exact hu.1.2
   · intro u₁ hu₁ u₂ hu₂ hEq
     rw [qa,ql] at hu₁ hu₂
     have:=(qt).mp hEq
     rcases this with ⟨_,h⟩ | ⟨h,_⟩
     · exact h
     · exact absurd h.symm hu₂.1.1
   · intro e he
     rw [qa,qa,qs] at he
     induction e using Sym2.ind with
     | h a b =>
       have hab:G.Adj a b:=he.1.1
       rcases qe.mp he.2 with rfl | rfl
       · refine ⟨b,?_,rfl⟩
         rw [qa,ql]
         exact ⟨⟨hab.ne.symm,he.1.2 b (by simp)⟩,hab⟩
       · refine ⟨a,?_,qo⟩
         rw [qa,ql]
         exact ⟨⟨hab.ne,he.1.2 a (by simp)⟩,hab.symm⟩
   · intro _ _; rfl
 rw [hsum,add_comm,hbij]
lemma lem_localize_ind (h1:H1) {n:ℕ} {G:SimpleGraph (Fin n)} [DecidableRel G.Adj]
   (hG:G.IsChordal) (z:Sym2 (Fin n)->ℝ) (α:ℝ)
   (hα:∀ (v:Fin n) (Q:Finset (Fin n)),(∀ u∈Q,G.Adj v u) →
     G.IsClique (Q:Set (Fin n))->∑ u∈Q,z s(v,u)<=α) :
   ∀ k:ℕ,∀ S C:Finset (Fin n),(S \ C).card=k->C ⊆ S->G.IsClique (C:Set (Fin n)) →
     (∑ e∈G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈S),z e) +
     (∑ e∈(G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈S)).filter (fun e ↦ ¬ ∀ x∈e,x∈C),
       max 0 (-z e)) ≤
     ((S \ C).card:ℝ)*α +
     ∑ e∈G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈C),z e:=by
 intro k
 induction k with
 | zero =>
   intro S C hk hCS _
   have hSC:S=C:=by
     have h0:S \ C=∅:=card_eq_zero.mp hk
     exact Subset.antisymm (sdiff_eq_empty_iff_subset.mp h0) hCS
   subst hSC
   have hempty:(G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈S)).filter (fun e ↦ ¬ ∀ x∈e,x∈S)=∅:=by
     ext e; simp only [qa,notMem_empty,iff_false]
     rintro ⟨⟨_,h1⟩,h2⟩; exact h2 h1
   rw [hempty,sum_empty,sdiff_self]
   simp
 | succ k ih =>
   intro S C hk hCS hC
   have hne:(S \ C).Nonempty:=card_pos.mp (by omega)
   obtain ⟨v,hvSC,hvSimp⟩:=exists_simplicial_outside_clique h1 hG S C hC hne
   have hvS:v∈S:=(qk.mp hvSC).1
   have hvC:v ∉ C:=(qk.mp hvSC).2
   let S':=S.erase v
   have hCS':C ⊆ S':=fun x hx ↦ ql.mpr ⟨fun hxv ↦ hvC (hxv ▸ hx),hCS hx⟩
   have hS'card:(S' \ C).card=k:=by
     have heq:S' \ C=(S \ C).erase v:=by
       ext x; simp [S']; tauto
     rw [heq,rd hvSC,hk]
     omega
   have hih:=ih S' C hS'card hCS' hC
   have hZ:=edge_filter_erase_split G S hvS z
   have hN :
       ∑ e∈(G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈S)).filter (fun e ↦ ¬ ∀ x∈e,x∈C),
         max 0 (-z e) =
       (∑ e∈(G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈S')).filter (fun e ↦ ¬ ∀ x∈e,x∈C),
         max 0 (-z e)) +
       ∑ u∈S'.filter (fun u ↦ G.Adj v u),max 0 (-z s(v,u)):=by
     have hsplit:=edge_filter_erase_split G S hvS
       (fun e ↦ if ¬ ∀ x∈e,x∈C then max 0 (-z e) else 0)
     rw [← sum_filter,← sum_filter] at hsplit
     rw [hsplit]
     congr 1
     refine sum_congr rfl ?_
     intro u hu
     have hnotC:¬ ∀ x∈s(v,u),x∈C:=fun h ↦ hvC (h v (by simp))
     rw [if_pos hnotC]
   have hstar :
       (∑ u∈S'.filter (fun u ↦ G.Adj v u),z s(v,u)) +
       (∑ u∈S'.filter (fun u ↦ G.Adj v u),max 0 (-z s(v,u)))<=α:=by
     rw [← rp]
     let Nv:=S'.filter (fun u ↦ G.Adj v u)
     let Npos:=Nv.filter (fun u ↦ 0 < z s(v,u))
     have heq:∑ u∈Nv,(z s(v,u)+max 0 (-z s(v,u)))=∑ u∈Npos,z s(v,u):=by
       rw [← sum_filter_add_sum_filter_not Nv (fun u ↦ 0 < z s(v,u))]
       have hpos:∑ u∈Npos,(z s(v,u)+max 0 (-z s(v,u)))=∑ u∈Npos,z s(v,u):=by
         refine sum_congr rfl ?_
         intro u hu
         have h0:0 < z s(v,u):=(qa.mp hu).2
         rw [max_eq_left (by linarith:-z s(v,u)<=0),add_zero]
       have hneg:∑ u∈Nv.filter (fun u ↦ ¬ 0 < z s(v,u)),
           (z s(v,u)+max 0 (-z s(v,u)))=0:=by
         refine sum_eq_zero ?_
         intro u hu
         have h0:z s(v,u)<=0:=not_lt.mp (qa.mp hu).2
         rw [max_eq_right (by linarith:0<= -z s(v,u))]
         ring
       rw [hpos,hneg,add_zero]
     rw [heq]
     refine hα v Npos (fun u hu ↦ (qa.mp (qa.mp hu).1).2) ?_
     intro x hx y hy hxy
     have hx1:=qa.mp (qa.mp hx).1
     have hy1:=qa.mp (qa.mp hy).1
     exact hvSimp (qa.mpr ⟨(rn _ _) hx1.1,hx1.2⟩)
       (qa.mpr ⟨(rn _ _) hy1.1,hy1.2⟩) hxy
   have hcard_cast:((S \ C).card:ℝ)=((S' \ C).card:ℝ)+1:=by
     rw [hk,hS'card]; push_cast; ring
   rw [hZ,hN,hcard_cast]
   linarith
lemma hz_edge_of_feas {n L:ℕ} {G:SimpleGraph (Fin n)} [DecidableRel G.Adj]
   (hL4:4<=L) {z:Sym2 (Fin n)->ℝ}
   (hz:∀ Q:Finset (Fin n),2<=Q.card->Q.card<=L->G.IsClique (Q:Set (Fin n)) →
     ∑ e∈G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈Q),z e<=1)
   {u w:Fin n} (huw:G.Adj u w):z s(u,w)<=1:=by
 have hQ:=hz {u,w} (by rw [card_pair huw.ne]) (by rw [card_pair huw.ne]; omega)
   (by rw [coe_pair]; exact isClique_pair.mpr (fun _ ↦ huw))
 have hfilt:G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈({u,w}:Finset (Fin n)))={s(u,w)}:=by
   ext e
   simp only [qa,qs,ro]
   induction e using Sym2.ind with
   | h a b =>
     constructor
     · rintro ⟨hab,hsub⟩
       have ha:=hsub a (by simp)
       have hb:=hsub b (by simp)
       simp only [qp,ro] at ha hb
       rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
       · exact absurd rfl hab.ne
       · rfl
       · exact qo
       · exact absurd rfl hab.ne
     · intro hEq
       rw [hEq]
       refine ⟨huw,fun x hx ↦ ?_⟩
       rcases qe.mp hx with rfl | rfl <;> simp
 rw [hfilt,sum_singleton] at hQ
 exact hQ
lemma hz_tri_of_feas {n L:ℕ} {G:SimpleGraph (Fin n)} [DecidableRel G.Adj]
   (hL4:4<=L) {z:Sym2 (Fin n)->ℝ}
   (hz:∀ Q:Finset (Fin n),2<=Q.card->Q.card<=L->G.IsClique (Q:Set (Fin n)) →
     ∑ e∈G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈Q),z e<=1)
   {a b d:Fin n} (hab:G.Adj a b) (had:G.Adj a d) (hbd:G.Adj b d) :
   z s(a,b)+z s(a,d)+z s(b,d)<=1:=by
 have hQ:=hz {a,b,d}
   (by rw [card_insert_of_notMem (by simp [hab.ne,had.ne]),card_pair hbd.ne]; omega)
   (by rw [card_insert_of_notMem (by simp [hab.ne,had.ne]),card_pair hbd.ne]; omega)
   (by
     intro x hx y hy hxy
     simp only [mem_coe,qp,ro] at hx hy
     rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
     · exact absurd rfl hxy
     · exact hab
     · exact had
     · exact hab.symm
     · exact absurd rfl hxy
     · exact hbd
     · exact had.symm
     · exact hbd.symm
     · exact absurd rfl hxy)
 have hfilt:G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈({a,b,d}:Finset (Fin n))) =
     {s(a,b),s(a,d),s(b,d)}:=by
   ext e
   simp only [qa,qs,qp,ro]
   induction e using Sym2.ind with
   | h x y =>
     constructor
     · rintro ⟨hxy,hsub⟩
       have hx:=hsub x (by simp)
       have hy:=hsub y (by simp)
       rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
       · exact absurd rfl hxy.ne
       · exact Or.inl rfl
       · exact Or.inr (Or.inl rfl)
       · exact Or.inl qo
       · exact absurd rfl hxy.ne
       · exact Or.inr (Or.inr rfl)
       · exact Or.inr (Or.inl qo)
       · exact Or.inr (Or.inr qo)
       · exact absurd rfl hxy.ne
     · rintro (hEq | hEq | hEq) <;> rw [hEq]
       · exact ⟨hab,fun w hw ↦ by rcases qe.mp hw with rfl | rfl <;> simp⟩
       · exact ⟨had,fun w hw ↦ by rcases qe.mp hw with rfl | rfl <;> simp⟩
       · exact ⟨hbd,fun w hw ↦ by rcases qe.mp hw with rfl | rfl <;> simp⟩
 rw [hfilt] at hQ
 have hne1:s(a,b) ≠ s(a,d):=fun h ↦ by
   rcases qt.mp h with ⟨_,h1⟩ | ⟨h1,_⟩
   · exact hbd.ne h1
   · exact had.ne h1
 have hne2:s(a,b) ≠ s(b,d):=fun h ↦ by
   rcases qt.mp h with ⟨h1,_⟩ | ⟨h1,_⟩
   · exact hab.ne h1
   · exact had.ne h1
 have hne3:s(a,d) ≠ s(b,d):=fun h ↦ by
   rcases qt.mp h with ⟨h1,_⟩ | ⟨h1,_⟩
   · exact hab.ne h1
   · exact had.ne h1
 rw [sum_insert (by simp [hne1,hne2]),sum_insert (by simp [hne3]),sum_singleton] at hQ
 linarith
lemma lem_localize (h1:H1) {n L:ℕ} {G:SimpleGraph (Fin n)} [DecidableRel G.Adj]
   (hG:G.IsChordal) (hn8:8<=n) (hL4:4<=L) (z:Sym2 (Fin n)->ℝ)
   (hz:∀ Q:Finset (Fin n),2<=Q.card->Q.card<=L->G.IsClique (Q:Set (Fin n)) →
     ∑ e∈G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈Q),z e<=1) :
   ∃ (v:Fin n) (C:Finset (Fin n)),
     (∀ u∈C,G.Adj v u) ∧ G.IsClique (C:Set (Fin n)) ∧
     let c:ℕ:=C.card
     let α:ℝ:=∑ u∈C,z s(v,u)
     let W:ℝ:=∑ e∈G.edgeFinset,z e
     let Nout:ℝ:=∑ e∈G.edgeFinset.filter (fun e ↦ ¬ ∀ x∈e,x∈C),max 0 (-z e)
     0<=α ∧ α<=(c:ℝ) ∧
     (∀ u∈C,0 < z s(v,u)) ∧
     W+Nout<=((n:ℝ) - (c:ℝ))*α +
       ∑ e∈G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈C),z e ∧
     ∑ e∈G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈C),z e ≤
       (c.choose 2:ℝ) - ((c:ℝ) - 1)*α ∧
     (2*c<=n+1 →
       ((2*(n:ℝ)+1) ^ 2 / 24) - W ≥
         (3 / 2)*((c:ℝ) - (2*(n:ℝ)+1) / 6) ^ 2 +
         ((n:ℝ) - 2*(c:ℝ)+1)*((c:ℝ) - α)+Nout) ∧
     (n+1<=2*c->W+Nout<=25 / 192*(n:ℝ) ^ 2):=by
 have hz_edge:∀ u w:Fin n,G.Adj u w->z s(u,w)<=1:=fun _ _ h ↦ hz_edge_of_feas hL4 hz h
 have hz_tri:∀ a b d:Fin n,G.Adj a b->G.Adj a d->G.Adj b d →
     z s(a,b)+z s(a,d)+z s(b,d)<=1:=fun _ _ _ h1 h2 h3 ↦ hz_tri_of_feas hL4 hz h1 h2 h3
 let cand:Finset (Fin n × Finset (Fin n)) :=
   ((qc:Finset (Fin n)) ×ˢ (qc:Finset (Finset (Fin n)))).filter
     (fun p ↦ (∀ u∈p.2,G.Adj p.1 u) ∧ G.IsClique (p.2:Set (Fin n)))
 have hcand_ne:cand.Nonempty:=by
   refine ⟨(⟨0,by omega⟩,∅),?_⟩
   simp [cand]
 obtain ⟨⟨v,C₀⟩,hmem,hmax⟩:=Finset.exists_max_image cand (fun p ↦ ∑ u∈p.2,z s(p.1,u)) hcand_ne
 rw [qa] at hmem
 let C:=C₀.filter (fun u ↦ 0 < z s(v,u))
 have hC_sub:C ⊆ C₀:=qj _ _
 have hC_adj:∀ u∈C,G.Adj v u:=fun u hu ↦ hmem.2.1 u (hC_sub hu)
 have hC_clique:G.IsClique (C:Set (Fin n)):=fun x hx y hy hxy ↦ hmem.2.2 (hC_sub hx) (hC_sub hy) hxy
 have hC_pos:∀ u∈C,0 < z s(v,u):=fun u hu ↦ (qa.mp hu).2
 have hC_max:∀ (v':Fin n) (Q:Finset (Fin n)),(∀ u∈Q,G.Adj v' u) →
     G.IsClique (Q:Set (Fin n))->∑ u∈Q,z s(v',u)<=∑ u∈C,z s(v,u):=by
   intro v' Q hQadj hQcl
   have hQmem:(v',Q)∈cand:=by
     rw [qa]
     exact ⟨mem_product.mpr ⟨mem_univ _,mem_univ _⟩,hQadj,hQcl⟩
   have hle1:∑ u∈Q,z s(v',u)<=∑ u∈C₀,z s(v,u):=hmax (v',Q) hQmem
   have hle2:∑ u∈C₀,z s(v,u)<=∑ u∈C,z s(v,u):=by
     rw [← sum_filter_add_sum_filter_not C₀ (fun u ↦ 0 < z s(v,u))]
     have hnonpos:∑ u∈C₀.filter (fun u ↦ ¬ 0 < z s(v,u)),z s(v,u)<=0 :=
       sum_nonpos (fun u hu ↦ not_lt.mp (qa.mp hu).2)
     linarith
   exact le_trans hle1 hle2
 refine ⟨v,C,hC_adj,hC_clique,?_⟩
 dsimp only
 set c:ℕ:=C.card
 set α:ℝ:=∑ u∈C,z s(v,u)
 set W:ℝ:=∑ e∈G.edgeFinset,z e
 set Nout:ℝ:=∑ e∈G.edgeFinset.filter (fun e ↦ ¬ ∀ x∈e,x∈C),max 0 (-z e)
 set ZC:ℝ:=∑ e∈G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈C),z e
 have hα0:0<=α:=sum_nonneg (fun u hu ↦ (hC_pos u hu).le)
 have hαc:α<=(c:ℝ):=by
   calc
     α=∑ u∈C,z s(v,u):=rfl
     _<=∑ _u∈C,(1:ℝ):=sum_le_sum (fun u hu ↦ hz_edge v u (hC_adj u hu))
     _=(c:ℝ):=by simp [c]
 have hroot:W+Nout<=((n:ℝ) - (c:ℝ))*α+ZC:=by
   have hloc:=lem_localize_ind h1 hG z α hC_max ((qc:Finset (Fin n)) \ C).card
     qc C rfl (subset_univ C) hC_clique
   have huniv:G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈(qc:Finset (Fin n))) =
       G.edgeFinset:=by ext e; simp
   have hsdiff:(((qc:Finset (Fin n)) \ C).card:ℝ)=(n:ℝ) - (c:ℝ):=by
     rw [rc (subset_univ C),card_univ,Fintype.card_fin]
     have hcn:C.card<=n:=by simpa using card_le_univ C
     rw [q2 hcn]
   simpa [huniv,hsdiff,W,Nout,ZC] using hloc
 have htri_star:ZC<=(c.choose 2:ℝ) - ((c:ℝ) - 1)*α:=by
   have hsum_pairs :
       2*ZC=∑ u∈C,∑ w∈C.erase u,z s(u,w):=by
     have h1:∑ u∈C,∑ w∈C.erase u,z s(u,w) =
         ∑ p∈C.offDiag,z s(p.1,p.2):=by
       have hoff_eq:C.offDiag=C.biUnion (fun u ↦ (C.erase u).image (fun w ↦ (u,w))):=by
         ext ⟨u,w⟩; simp [mem_offDiag,ne_comm]; tauto
       symm
       rw [hoff_eq,sum_biUnion]
       · refine sum_congr rfl fun u _ ↦ ?_
         rw [sum_image (fun _ _ _ _ h ↦ (q5 h).2)]
       · intro u₁ _ u₂ _ hne
         change Disjoint _ _
         rw [qb]
         intro p hp₁ hp₂
         rcases qh.mp hp₁ with ⟨_,_,rfl⟩
         rcases qh.mp hp₂ with ⟨_,_,hEq⟩
         exact hne (q5 hEq).1.symm
     have h2:∑ p∈C.offDiag,z s(p.1,p.2) =
         2*∑ e∈G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈C),z e:=by
       have hmap:∀ e∈G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈C),
           (C.offDiag.filter (fun p ↦ s(p.1,p.2)=e)).card=2:=by
         intro e he
         rw [qa,qs] at he
         induction e using Sym2.ind with
         | h a b =>
           have hab:G.Adj a b:=he.1
           have haC:a∈C:=he.2 a (by simp)
           have hbC:b∈C:=he.2 b (by simp)
           have hset:C.offDiag.filter (fun p ↦ s(p.1,p.2)=s(a,b))={(a,b),(b,a)}:=by
             ext ⟨x,y⟩
             simp only [qa,mem_offDiag,qp,ro,Prod.mk.injEq,qt]
             constructor
             · rintro ⟨_,h⟩; exact h
             · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
               · exact ⟨⟨haC,hbC,hab.ne⟩,Or.inl ⟨rfl,rfl⟩⟩
               · exact ⟨⟨hbC,haC,hab.ne.symm⟩,Or.inr ⟨rfl,rfl⟩⟩
           rw [hset,card_pair (by intro h; exact hab.ne (q5 h).1)]
       have hfib:∑ p∈C.offDiag,z s(p.1,p.2) =
           ∑ e∈G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈C),
             ∑ p∈C.offDiag.filter (fun p ↦ s(p.1,p.2)=e),z s(p.1,p.2):=by
         rw [Finset.sum_fiberwise_of_maps_to]
         intro p hp
         rw [mem_offDiag] at hp
         rw [qa,qs]
         exact ⟨hC_clique hp.1 hp.2.1 hp.2.2,fun x hx ↦ by
           rcases qe.mp hx with rfl | rfl
           · exact hp.1
           · exact hp.2.1⟩
       rw [hfib]
       have hcongr:∀ e∈G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈C),
           ∑ p∈C.offDiag.filter (fun p ↦ s(p.1,p.2)=e),z s(p.1,p.2)=2*z e:=by
         intro e he
         have hsub:∑ p∈C.offDiag.filter (fun p ↦ s(p.1,p.2)=e),z s(p.1,p.2) =
             ∑ _p∈C.offDiag.filter (fun p ↦ s(p.1,p.2)=e),z e :=
           sum_congr rfl (fun p hp ↦ by rw [(qa.mp hp).2])
         rw [hsub,sum_const,hmap e he,rg]
         norm_num
       rw [sum_congr rfl hcongr,← mul_sum]
     linarith
   have htri_sum :
       ∑ u∈C,∑ w∈C.erase u,(z s(u,w)+z s(v,u)+z s(v,w)) ≤
         ∑ u∈C,∑ _w∈C.erase u,(1:ℝ):=by
     refine sum_le_sum ?_
     intro u hu
     refine sum_le_sum ?_
     intro w hw
     rw [ql] at hw
     have h1:=hz_tri v u w (hC_adj u hu) (hC_adj w hw.2) (hC_clique hu hw.2 hw.1.symm)
     linarith
   have hsum1:∑ u∈C,∑ _w∈C.erase u,(1:ℝ)=(c:ℝ)*((c:ℝ) - 1):=by
     by_cases hc0:c=0
     · have hCe:C=∅:=card_eq_zero.mp hc0
       rw [hCe,hc0]; simp
     · have h1:∑ u∈C,∑ _w∈C.erase u,(1:ℝ)=∑ u∈C,((c - 1:ℕ):ℝ):=by
         refine sum_congr rfl ?_
         intro u hu
         simp [rd hu,c]
       rw [h1,sum_const,rg,q2 (by omega:1<=c),Nat.cast_one]
   have hsum_vu:∑ u∈C,∑ _w∈C.erase u,z s(v,u)=((c:ℝ) - 1)*α:=by
     by_cases hc0:c=0
     · have hCe:C=∅:=card_eq_zero.mp hc0
       dsimp [α]; rw [hCe,hc0]; simp
     · have h1:∑ u∈C,∑ _w∈C.erase u,z s(v,u) =
           ∑ u∈C,((c - 1:ℕ):ℝ)*z s(v,u):=by
         refine sum_congr rfl ?_
         intro u hu
         rw [sum_const,rd hu,rg]
       rw [h1,← mul_sum,q2 (by omega:1<=c),Nat.cast_one]
   have hsum_vw:∑ u∈C,∑ w∈C.erase u,z s(v,w)=((c:ℝ) - 1)*α:=by
     have hswap:∑ u∈C,∑ w∈C.erase u,z s(v,w)=∑ w∈C,∑ _u∈C.erase w,z s(v,w):=by
       have h1:∀ f:Fin n->Fin n->ℝ,
           ∑ u∈C,∑ w∈C.erase u,f u w=∑ w∈C,∑ u∈C.erase w,f u w:=by
         intro f
         have hL:∑ u∈C,∑ w∈C.erase u,f u w=∑ u∈C,∑ w∈C,if w ≠ u then f u w else 0:=by
           refine sum_congr rfl ?_
           intro u _
           rw [← sum_filter]
           congr 1; ext w; simp; tauto
         have hR:∑ w∈C,∑ u∈C.erase w,f u w=∑ w∈C,∑ u∈C,if u ≠ w then f u w else 0:=by
           refine sum_congr rfl ?_
           intro w _
           rw [← sum_filter]
           congr 1; ext u; simp; tauto
         rw [hL,hR,sum_comm]
         refine sum_congr rfl ?_
         intro u _
         refine sum_congr rfl ?_
         intro w _
         by_cases h:u=w <;> simp [h,ne_comm]
       exact h1 (fun _ w ↦ z s(v,w))
     rw [hswap]
     exact hsum_vu
   have hchoose2:2*(c.choose 2:ℝ)=(c:ℝ)*((c:ℝ) - 1):=by
     by_cases hc0:c=0
     · simp [hc0]
     · have hnat:2*c.choose 2=c*(c - 1):=by
         rw [q3]
         have hev:=Nat.even_mul_pred_self c
         rcases hev with ⟨q,hq⟩
         omega
       have hR:((2*c.choose 2:ℕ):ℝ)=((c*(c - 1):ℕ):ℝ):=by exact_mod_cast hnat
       push_cast [q2 (by omega:1<=c)] at hR
       exact hR
   have hexpand :
       ∑ u∈C,∑ w∈C.erase u,(z s(u,w)+z s(v,u)+z s(v,w)) =
         (∑ u∈C,∑ w∈C.erase u,z s(u,w)) +
         (∑ u∈C,∑ _w∈C.erase u,z s(v,u)) +
         (∑ u∈C,∑ w∈C.erase u,z s(v,w)):=by
     simp_rw [rp]
   linarith
 refine ⟨hα0,hαc,hC_pos,hroot,htri_star,?_,?_⟩
 · intro _hc_le
   have hchoose2:2*(c.choose 2:ℝ)=(c:ℝ)*((c:ℝ) - 1):=by
     by_cases hc0:c=0
     · simp [hc0]
     · have hnat:2*c.choose 2=c*(c - 1):=by
         rw [q3]
         have hev:=Nat.even_mul_pred_self c
         rcases hev with ⟨q,hq⟩
         omega
       have hR:((2*c.choose 2:ℕ):ℝ)=((c*(c - 1):ℕ):ℝ):=by exact_mod_cast hnat
       push_cast [q2 (by omega:1<=c)] at hR
       exact hR
   nlinarith
 · intro hc_ge
   have hc4:4<=c:=by omega
   have hZC_k4:ZC<=(1 / 6:ℝ)*(c.choose 2:ℝ):=by
     have hsum4 :
         ∑ Q∈C.powersetCard 4,∑ e∈G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈Q),z e ≤
           (C.card.choose 4:ℝ):=by
       calc
         ∑ Q∈C.powersetCard 4,∑ e∈G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈Q),z e
            <=∑ _Q∈C.powersetCard 4,(1:ℝ):=by
               refine sum_le_sum ?_
               intro Q hQ
               rw [rj] at hQ
               exact hz Q (by omega) (by omega) (fun x hx y hy hxy ↦ hC_clique (hQ.1 hx) (hQ.1 hy) hxy)
         _=(C.card.choose 4:ℝ):=by simp [card_powersetCard]
     have hdouble :
         ∑ Q∈C.powersetCard 4,∑ e∈G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈Q),z e =
           ((c - 2).choose 2:ℝ)*ZC:=by
       let EC:=G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈C)
       have h1:∀ Q∈C.powersetCard 4,
           ∑ e∈G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈Q),z e =
             ∑ e∈EC,if ∀ x∈e,x∈Q then z e else 0:=by
         intro Q hQ
         rw [rj] at hQ
         rw [← sum_filter]
         congr 1
         ext e
         simp only [EC,qa]
         exact ⟨fun ⟨he,hQsub⟩ ↦ ⟨⟨he,fun x hx ↦ hQ.1 (hQsub x hx)⟩,hQsub⟩,
                fun ⟨⟨he,_⟩,hQsub⟩ ↦ ⟨he,hQsub⟩⟩
       rw [sum_congr rfl h1,sum_comm]
       have h2:∀ e∈EC,
           ∑ Q∈C.powersetCard 4,(if ∀ x∈e,x∈Q then z e else 0) =
             ((c - 2).choose 2:ℝ)*z e:=by
         intro e he
         rw [qa,qs] at he
         rw [← sum_filter,sum_const,rg]
         congr 1
         induction e using Sym2.ind with
         | h a b =>
           have hab:a ≠ b:=he.1.ne
           have haC:a∈C:=he.2 a (by simp)
           have hbC:b∈C:=he.2 b (by simp)
           have hbij:((C.powersetCard 4).filter (fun Q ↦ ∀ x∈s(a,b),x∈Q)).card =
               ((C \ {a,b}).powersetCard 2).card:=by
             symm
             refine qz (fun A _ ↦ {a,b} ∪ A) ?_ ?_ ?_
             · intro A hA
               rw [rj] at hA
               rw [qa,rj]
               have hdisj:Disjoint ({a,b}:Finset (Fin n)) A:=disjoint_sdiff.mono_right hA.1
               refine ⟨⟨union_subset (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
                 (hA.1.trans rb),?_⟩,?_⟩
               · rw [card_union_of_disjoint hdisj,card_pair hab,hA.2]
               · intro x hx; rcases qe.mp hx with rfl | rfl <;> simp
             · intro A₁ hA₁ A₂ hA₂ hEq
               rw [rj] at hA₁ hA₂
               have hd₁:Disjoint ({a,b}:Finset (Fin n)) A₁:=disjoint_sdiff.mono_right hA₁.1
               have hd₂:Disjoint ({a,b}:Finset (Fin n)) A₂:=disjoint_sdiff.mono_right hA₂.1
               have h1':({a,b} ∪ A₁) \ {a,b}=A₁:=union_sdiff_cancel_left hd₁
               have h2':({a,b} ∪ A₂) \ {a,b}=A₂:=union_sdiff_cancel_left hd₂
               rw [← h1',← h2',hEq]
             · intro Q hQ
               rw [qa,rj] at hQ
               have hsub:({a,b}:Finset (Fin n)) ⊆ Q:=by
                 intro x hx; simp at hx; rcases hx with rfl | rfl
                 · exact hQ.2 x (by simp)
                 · exact hQ.2 x (by simp)
               refine ⟨Q \ {a,b},?_,union_sdiff_of_subset hsub⟩
               rw [rj]
               refine ⟨sdiff_subset_sdiff hQ.1.1 Subset.rfl,?_⟩
               rw [rc hsub,hQ.1.2,card_pair hab]
           have hsubC:({a,b}:Finset (Fin n)) ⊆ C:=by
             intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
           rw [hbij,card_powersetCard,rc hsubC,card_pair hab]
       rw [sum_congr rfl h2,← mul_sum]
     have hchoose_id:6*c.choose 4=c.choose 2*(c - 2).choose 2:=by
       have h:=Nat.choose_mul (n:=c) (k:=4) (s:=2) (by omega)
       have h42:(4:ℕ).choose 2=6:=by decide
       rw [h42,mul_comm] at h
       exact h
     have hpos:(0:ℝ) < ((c - 2).choose 2:ℝ):=by
       exact_mod_cast Nat.choose_pos (by omega:2<=c - 2)
     have hmul:((c - 2).choose 2:ℝ)*(6*ZC)<=((c - 2).choose 2:ℝ)*(c.choose 2:ℝ):=by
       have hR:(6:ℝ)*(c.choose 4:ℝ)=(c.choose 2:ℝ)*((c - 2).choose 2:ℝ):=by
         exact_mod_cast hchoose_id
       linarith
     have h6:=le_of_mul_le_mul_left hmul hpos
     linarith
   have hchoose2:2*(c.choose 2:ℝ)=(c:ℝ)*((c:ℝ) - 1):=by
     have hnat:2*c.choose 2=c*(c - 1):=by
       rw [q3]
       have hev:=Nat.even_mul_pred_self c
       rcases hev with ⟨q,hq⟩
       omega
     have hR:((2*c.choose 2:ℕ):ℝ)=((c*(c - 1):ℕ):ℝ):=by exact_mod_cast hnat
     push_cast [q2 (by omega:1<=c)] at hR
     exact hR
   have hb1:W+Nout<=((n:ℝ) - 2*(c:ℝ)+1)*α+(c.choose 2:ℝ):=by linarith
   have hb2:W+Nout<=((n:ℝ) - (c:ℝ))*α+(1 / 6:ℝ)*(c.choose 2:ℝ):=by linarith
   have hc_geR:(n:ℝ)+1<=2*(c:ℝ):=by exact_mod_cast hc_ge
   have hc_leR:(c:ℝ)<=(n:ℝ):=by
     have:c<=n:=by simpa [c] using card_le_univ C
     exact_mod_cast this
   by_cases hα_cmp:α<=5 / 12*(c:ℝ)
   · have:W+Nout<=((n:ℝ) - (c:ℝ))*(5 / 12*(c:ℝ))+(1 / 6:ℝ)*(c.choose 2:ℝ):=by
       nlinarith
     nlinarith [sq_nonneg (8*(c:ℝ) - 5*(n:ℝ)+1)]
   · have:W+Nout<=((n:ℝ) - 2*(c:ℝ)+1)*(5 / 12*(c:ℝ))+(c.choose 2:ℝ):=by
       nlinarith
     nlinarith [sq_nonneg (8*(c:ℝ) - 5*(n:ℝ)+1)]
lemma lem_signedcover_step {n L:ℕ} {G:SimpleGraph (Fin n)} [DecidableRel G.Adj]
   (hL4:4<=L) (z:Sym2 (Fin n)->ℝ)
   (hz:∀ Q:Finset (Fin n),2<=Q.card->Q.card<=L->G.IsClique (Q:Set (Fin n)) →
     ∑ e∈G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈Q),z e<=1)
   {v:Fin n} {U:Finset (Fin n)} (hvU:v ∉ U) (hUadj:∀ u∈U,G.Adj v u)
   (hUcl:G.IsClique (U:Set (Fin n))) (hU2:2<=U.card) :
   ∑ u∈U,z s(v,u) ≤
     (U.card:ℝ) / ((L:ℝ) - 1)+1 +
     ((L:ℝ) - 2) / ((U.card:ℝ) - 1) *
       ∑ e∈G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈U),max 0 (-z e):=by
 let k:=U.card
 let m:=L - 1
 have hm_pos:0 < m:=by omega
 have hm_ge3:3<=m:=by omega
 let q:=(k+m - 1) / m
 have hq_le:(q:ℝ)<=(k:ℝ) / (m:ℝ)+1:=by
   have hnat:q*m<=k+m - 1:=Nat.div_mul_le_self (k+m - 1) m
   have hR:(q:ℝ)*(m:ℝ)<=(k:ℝ)+(m:ℝ):=by
     have:((q*m:ℕ):ℝ)<=((k+m:ℕ):ℝ):=by exact_mod_cast (by omega:q*m<=k+m)
     push_cast at this; linarith
   have hmR:(0:ℝ) < (m:ℝ):=by exact_mod_cast hm_pos
   have:(q:ℝ)<=((k:ℝ)+(m:ℝ)) / (m:ℝ):=(le_div_iff₀ hmR).mpr hR
   have heq:((k:ℝ)+(m:ℝ)) / (m:ℝ)=(k:ℝ) / (m:ℝ)+1:=by
     field_simp [ne_of_gt hmR]
   linarith
 let eqv0:Fin k ≃ U:=(Fintype.equivFinOfCardEq (by simp [k])).symm
 have hfor_perm:∀ σ:Equiv.Perm (Fin k),
     ∑ u∈U,z s(v,u)<=(q:ℝ) +
       ∑ e∈G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈U),
         if ∃ a b:Fin k,a ≠ b ∧ a.val / m=b.val / m ∧
             e=s((eqv0 (σ a)).1,(eqv0 (σ b)).1)
         then max 0 (-z e) else 0:=by
   intro σ
   let blk:ℕ->Finset (Fin n):=fun j ↦
     ((qc:Finset (Fin k)).filter (fun a ↦ a.val / m=j)).image (fun a ↦ (eqv0 (σ a)).1)
   have hblk_card:∀ j,(blk j).card<=m:=by
     intro j
     refine le_trans Finset.card_image_le ?_
     have hsub:((qc:Finset (Fin k)).filter (fun a ↦ a.val / m=j)).image Fin.val ⊆
         Finset.Ico (j*m) ((j+1)*m):=by
       intro x hx
       rcases qh.mp hx with ⟨a,ha,rfl⟩
       rw [qa] at ha
       rw [Finset.mem_Ico]
       have h1:=Nat.div_mul_le_self a.val m
       have h2:=Nat.lt_div_mul_add (a:=a.val) (b:=m) hm_pos
       rw [ha.2] at h1 h2
       exact ⟨by linarith,by linarith⟩
     calc
       ((qc:Finset (Fin k)).filter (fun a ↦ a.val / m=j)).card
          =(((qc:Finset (Fin k)).filter (fun a ↦ a.val / m=j)).image Fin.val).card :=
             (card_image_of_injective _ Fin.val_injective).symm
       _<=(Finset.Ico (j*m) ((j+1)*m)).card:=qi hsub
       _=(j+1)*m - j*m:=Nat.card_Ico _ _
       _=m:=by rw [add_mul,one_mul,Nat.add_sub_cancel_left]
   have hblk_sub:∀ j,blk j ⊆ U:=by
     intro j x hx
     rcases qh.mp hx with ⟨a,_,rfl⟩
     exact (eqv0 (σ a)).2
   have hblk_ineq:∀ j < q,
       ∑ u∈blk j,z s(v,u)<=1 +
         ∑ e∈G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈blk j),max 0 (-z e):=by
     intro j _
     by_cases hne:(blk j).Nonempty
     · let Q:=insert v (blk j)
       have hvB:v ∉ blk j:=fun h ↦ hvU (hblk_sub j h)
       have hQcard2:2<=Q.card:=by
         rw [card_insert_of_notMem hvB]
         have:=card_pos.mpr hne
         omega
       have hQcardL:Q.card<=L:=by
         rw [card_insert_of_notMem hvB]
         have:=hblk_card j
         omega
       have hQcl:G.IsClique (Q:Set (Fin n)):=by
         intro x hx y hy hxy
         rw [mem_coe,qp] at hx hy
         rcases hx with rfl | hxB <;> rcases hy with rfl | hyB
         · exact absurd rfl hxy
         · exact hUadj y (hblk_sub j hyB)
         · exact (hUadj x (hblk_sub j hxB)).symm
         · exact hUcl (hblk_sub j hxB) (hblk_sub j hyB) hxy
       have hQz:=hz Q hQcard2 hQcardL hQcl
       have hsplit:=edge_filter_erase_split G Q (mem_insert_self v (blk j)) z
       have herase:Q.erase v=blk j:=erase_insert hvB
       rw [herase] at hsplit
       have hfilt_adj:(blk j).filter (fun u ↦ G.Adj v u)=blk j:=by
         ext u; simp only [qa,and_iff_left_iff_imp]; exact fun hu ↦ hUadj u (hblk_sub j hu)
       rw [hfilt_adj] at hsplit
       have hneg_le:-(∑ e∈G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈blk j),z e) ≤
           ∑ e∈G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈blk j),max 0 (-z e):=by
         rw [← sum_neg_distrib]
         exact sum_le_sum (fun e _ ↦ re 0 (-z e))
       linarith
     · rw [not_nonempty_iff_eq_empty] at hne
       rw [hne,sum_empty]
       have hnonneg:0<=∑ e∈G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈(∅:Finset (Fin n))),max 0 (-z e) :=
         sum_nonneg (fun _ _ ↦ le_max_left 0 _)
       linarith
   have hU_part:U=(Finset.range q).biUnion blk:=by
     ext u
     simp only [qr,mem_range,blk,qh,qa,mem_univ,true_and]
     constructor
     · intro hu
       let a:=σ.symm (eqv0.symm ⟨u,hu⟩)
       refine ⟨a.val / m,?_,a,rfl,?_⟩
       · have ha:a.val < k:=a.isLt
         have hqdef:q=(k+m - 1) / m:=rfl
         rw [hqdef]
         exact Nat.div_lt_of_lt_mul (by
           have h1:=Nat.div_add_mod (k+m - 1) m
           have h2:=Nat.mod_lt (k+m - 1) hm_pos
           omega)
       · simp [a]
     · rintro ⟨_,_,a,_,rfl⟩
       exact (eqv0 (σ a)).2
   have hblk_disj:Set.PairwiseDisjoint (Finset.range q:Set ℕ) blk:=by
     intro j₁ _ j₂ _ hne
     change Disjoint (blk j₁) (blk j₂)
     rw [qb]
     intro u hu₁ hu₂
     rcases qh.mp hu₁ with ⟨a₁,ha₁,rfl⟩
     rcases qh.mp hu₂ with ⟨a₂,ha₂,hEq⟩
     have h12:a₁=a₂:=σ.injective (eqv0.injective (q6 hEq.symm))
     rw [qa] at ha₁ ha₂
     rw [h12] at ha₁
     exact hne (ha₁.2.symm.trans ha₂.2)
   have hsum_U:∑ u∈U,z s(v,u)=∑ j∈Finset.range q,∑ u∈blk j,z s(v,u):=by
     conv_lhs => rw [hU_part]
     exact Finset.sum_biUnion hblk_disj
   have hsum_neg :
       ∑ j∈Finset.range q,∑ e∈G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈blk j),max 0 (-z e) ≤
       ∑ e∈G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈U),
         if ∃ a b:Fin k,a ≠ b ∧ a.val / m=b.val / m ∧
             e=s((eqv0 (σ a)).1,(eqv0 (σ b)).1)
         then max 0 (-z e) else 0:=by
     have hdisj_e:Set.PairwiseDisjoint (Finset.range q:Set ℕ)
         (fun j ↦ G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈blk j)):=by
       intro j₁ hj₁ j₂ hj₂ hne
       change Disjoint _ _
       rw [qb]
       intro e he₁ he₂
       rw [qa,qs] at he₁ he₂
       induction e using Sym2.ind with
       | h x y =>
         exact qb.mp (hblk_disj hj₁ hj₂ hne) (he₁.2 x (by simp)) (he₂.2 x (by simp))
     rw [← Finset.sum_biUnion hdisj_e,← sum_filter]
     refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ le_max_left 0 _)
     intro e he
     rcases qr.mp he with ⟨j,hj,hej⟩
     rw [qa,qs] at hej
     rw [qa,qa,qs]
     refine ⟨⟨hej.1,fun x hx ↦ hblk_sub j (hej.2 x hx)⟩,?_⟩
     induction e using Sym2.ind with
     | h x y =>
       have hxB:x∈blk j:=hej.2 x (by simp)
       have hyB:y∈blk j:=hej.2 y (by simp)
       rcases qh.mp hxB with ⟨a,ha,rfl⟩
       rcases qh.mp hyB with ⟨b,hb,rfl⟩
       rw [qa] at ha hb
       refine ⟨a,b,?_,ha.2.trans hb.2.symm,rfl⟩
       intro hab; subst hab; exact hej.1.ne rfl
   calc
     ∑ u∈U,z s(v,u)=∑ j∈Finset.range q,∑ u∈blk j,z s(v,u):=hsum_U
     _<=∑ j∈Finset.range q,(1+∑ e∈G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈blk j),max 0 (-z e)) :=
           sum_le_sum (fun j hj ↦ hblk_ineq j (mem_range.mp hj))
     _=(q:ℝ)+∑ j∈Finset.range q,∑ e∈G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈blk j),max 0 (-z e):=by
           rw [rp,sum_const,card_range,rg,mul_one]
     _<=(q:ℝ)+∑ e∈G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈U),
           if ∃ a b:Fin k,a ≠ b ∧ a.val / m=b.val / m ∧
               e=s((eqv0 (σ a)).1,(eqv0 (σ b)).1)
           then max 0 (-z e) else 0:=by linarith
 let Np:=Fintype.card (Equiv.Perm (Fin k))
 have hNp_pos:(0:ℝ) < (Np:ℝ):=by exact_mod_cast Fintype.card_pos (α:=Equiv.Perm (Fin k))
 have havg:=Finset.sum_le_sum (s:=(qc:Finset (Equiv.Perm (Fin k))))
   (fun σ _ ↦ hfor_perm σ)
 rw [sum_const,card_univ,rg,rp,sum_const,card_univ,rg,
   sum_comm] at havg
 have hpair_prob:∀ e∈G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈U),
     (∑ σ:Equiv.Perm (Fin k),
       if ∃ a b:Fin k,a ≠ b ∧ a.val / m=b.val / m ∧
           e=s((eqv0 (σ a)).1,(eqv0 (σ b)).1)
       then max 0 (-z e) else 0) ≤
     (Np:ℝ)*(((L:ℝ) - 2) / ((k:ℝ) - 1))*max 0 (-z e):=by
   intro e he
   rw [qa,qs] at he
   induction e using Sym2.ind with
   | h x y =>
     have hxU:x∈U:=he.2 x (by simp)
     have hyU:y∈U:=he.2 y (by simp)
     let i₁:Fin k:=eqv0.symm ⟨x,hxU⟩
     let i₂:Fin k:=eqv0.symm ⟨y,hyU⟩
     have hi12:i₁ ≠ i₂:=fun h ↦ he.1.ne (congrArg Subtype.val (eqv0.symm.injective h))
     have hcond:∀ σ:Equiv.Perm (Fin k),
         (∃ a b:Fin k,a ≠ b ∧ a.val / m=b.val / m ∧
           s(x,y)=s((eqv0 (σ a)).1,(eqv0 (σ b)).1)) ↔
         (σ.symm i₁).val / m=(σ.symm i₂).val / m:=by
       intro σ
       constructor
       · rintro ⟨a,b,_,hdiv,hEq⟩
         have hxy:=qt.mp hEq
         rcases hxy with ⟨hx',hy'⟩ | ⟨hx',hy'⟩
         · have ha:σ a=i₁:=by
             have:eqv0 (σ a)=⟨x,hxU⟩:=q6 hx'.symm
             exact eqv0.eq_symm_apply.mpr this
           have hb:σ b=i₂:=by
             have:eqv0 (σ b)=⟨y,hyU⟩:=q6 hy'.symm
             exact eqv0.eq_symm_apply.mpr this
           rw [← ha,← hb,σ.symm_apply_apply,σ.symm_apply_apply]
           exact hdiv
         · have ha:σ a=i₂:=by
             have:eqv0 (σ a)=⟨y,hyU⟩:=q6 hy'.symm
             exact eqv0.eq_symm_apply.mpr this
           have hb:σ b=i₁:=by
             have:eqv0 (σ b)=⟨x,hxU⟩:=q6 hx'.symm
             exact eqv0.eq_symm_apply.mpr this
           rw [← ha,← hb,σ.symm_apply_apply,σ.symm_apply_apply]
           exact hdiv.symm
       · intro hdiv
         refine ⟨σ.symm i₁,σ.symm i₂,fun h ↦ hi12 (σ.symm.injective h),hdiv,?_⟩
         simp [i₁,i₂]
     simp_rw [hcond]
     rw [← sum_filter,sum_const,rg]
     let goodPairs:Finset (Fin k × Fin k) :=
       (qc:Finset (Fin k)).offDiag.filter (fun p ↦ p.1.val / m=p.2.val / m)
     have hgood_card:goodPairs.card<=k*(m - 1):=by
       have hfib:goodPairs.card=∑ a:Fin k,
           (((qc:Finset (Fin k)).erase a).filter (fun b ↦ a.val / m=b.val / m)).card:=by
         have h1:goodPairs=(qc:Finset (Fin k)).biUnion
             (fun a ↦ (((qc:Finset (Fin k)).erase a).filter (fun b ↦ a.val / m=b.val / m)).image (fun b ↦ (a,b))):=by
           ext ⟨a,b⟩
           simp [goodPairs,mem_offDiag,ne_comm]
         rw [h1,card_biUnion]
         · refine sum_congr rfl ?_
           intro a _
           exact card_image_of_injective _ (fun _ _ h ↦ (q5 h).2)
         · intro a₁ _ a₂ _ hne
           change Disjoint _ _
           rw [qb]
           intro p hp₁ hp₂
           rcases qh.mp hp₁ with ⟨_,_,rfl⟩
           rcases qh.mp hp₂ with ⟨_,_,hEq⟩
           exact hne (q5 hEq).1.symm
       rw [hfib]
       calc
         ∑ a:Fin k,(((qc:Finset (Fin k)).erase a).filter (fun b ↦ a.val / m=b.val / m)).card
            <=∑ _a:Fin k,(m - 1):=by
               refine sum_le_sum ?_
               intro a _
               let j:=a.val / m
               have hsub:((((qc:Finset (Fin k)).erase a).filter (fun b ↦ a.val / m=b.val / m)).image Fin.val) ⊆
                   (Finset.Ico (j*m) ((j+1)*m)).erase a.val:=by
                 intro x hx
                 rcases qh.mp hx with ⟨b,hb,rfl⟩
                 rw [qa,ql] at hb
                 rw [ql,Finset.mem_Ico]
                 have h1:=Nat.div_mul_le_self b.val m
                 have h2:=Nat.lt_div_mul_add (a:=b.val) (b:=m) hm_pos
                 rw [← hb.2] at h1 h2
                 exact ⟨fun h ↦ hb.1.1 (Fin.ext h),by dsimp [j]; omega,by dsimp [j]; rw [add_mul,one_mul]; omega⟩
               have ha_mem:a.val∈Finset.Ico (j*m) ((j+1)*m):=by
                 rw [Finset.mem_Ico]
                 have h1:=Nat.div_mul_le_self a.val m
                 have h2:=Nat.lt_div_mul_add (a:=a.val) (b:=m) hm_pos
                 exact ⟨by dsimp [j]; omega,by dsimp [j]; rw [add_mul,one_mul]; omega⟩
               calc
                 (((qc:Finset (Fin k)).erase a).filter (fun b ↦ a.val / m=b.val / m)).card
                    =((((qc:Finset (Fin k)).erase a).filter (fun b ↦ a.val / m=b.val / m)).image Fin.val).card :=
                       (card_image_of_injective _ Fin.val_injective).symm
                 _<=((Finset.Ico (j*m) ((j+1)*m)).erase a.val).card:=qi hsub
                 _=(Finset.Ico (j*m) ((j+1)*m)).card - 1:=rd ha_mem
                 _=m - 1:=by rw [Nat.card_Ico,add_mul,one_mul,Nat.add_sub_cancel_left]
         _=k*(m - 1):=by simp
     have hcount_perm :
         ((qc:Finset (Equiv.Perm (Fin k))).filter
           (fun σ ↦ (σ.symm i₁).val / m=(σ.symm i₂).val / m)).card*(k*(k - 1)) =
         goodPairs.card*Np:=by
       let fiber:(Fin k × Fin k)->Finset (Equiv.Perm (Fin k)):=fun p ↦
         (qc:Finset (Equiv.Perm (Fin k))).filter (fun σ ↦ σ.symm i₁=p.1 ∧ σ.symm i₂=p.2)
       have hfib_eq:∀ p₁ p₂:Fin k × Fin k,p₁∈(qc:Finset (Fin k)).offDiag →
           p₂∈(qc:Finset (Fin k)).offDiag->(fiber p₁).card=(fiber p₂).card:=by
         intro p₁ p₂ hp₁ hp₂
         rw [mem_offDiag] at hp₁ hp₂
         have hτ:∃ τ:Equiv.Perm (Fin k),τ p₁.1=p₂.1 ∧ τ p₁.2=p₂.2:=by
           let τ₁:=Equiv.swap p₁.1 p₂.1
           have hne':τ₁ p₁.2 ≠ p₂.1:=by
             intro h
             have:p₁.2=p₁.1:=τ₁.injective (by simpa [τ₁] using h)
             exact hp₁.2.2 this.symm
           let τ₂:=Equiv.swap (τ₁ p₁.2) p₂.2
           refine ⟨τ₁.trans τ₂,?_,?_⟩
           · simp only [Equiv.trans_apply]
             have h1:τ₁ p₁.1=p₂.1:=Equiv.swap_apply_left _ _
             rw [h1]
             exact Equiv.swap_apply_of_ne_of_ne hne'.symm hp₂.2.2
           · simp only [Equiv.trans_apply]
             exact Equiv.swap_apply_left _ _
         obtain ⟨τ,hτ1,hτ2⟩:=hτ
         refine qz (fun σ _ ↦ τ.symm.trans σ) ?_ ?_ ?_
         · intro σ hσ
           rw [qa] at hσ ⊢
           refine ⟨mem_univ _,?_,?_⟩
           · simp [hσ.2.1,hτ1]
           · simp [hσ.2.2,hτ2]
         · intro σ₁ _ σ₂ _ hEq
           refine Equiv.ext (fun a ↦ ?_)
           have:=congrArg (fun ρ:Equiv.Perm (Fin k) ↦ ρ (τ a)) hEq
           simpa using this
         · intro σ hσ
           rw [qa] at hσ
           refine ⟨τ.trans σ,?_,Equiv.ext (fun a ↦ by simp)⟩
           rw [qa]
           refine ⟨mem_univ _,?_,?_⟩
           · simp [hσ.2.1,← hτ1]
           · simp [hσ.2.2,← hτ2]
       have hNp_sum:Np=∑ p∈(qc:Finset (Fin k)).offDiag,(fiber p).card:=by
         have h1:(qc:Finset (Equiv.Perm (Fin k))).card =
             ∑ p∈(qc:Finset (Fin k)).offDiag,
               ((qc:Finset (Equiv.Perm (Fin k))).filter
                 (fun σ ↦ (σ.symm i₁,σ.symm i₂)=p)).card:=by
           refine Finset.card_eq_sum_card_fiberwise ?_
           intro σ _
           rw [mem_coe,mem_offDiag]
           exact ⟨mem_univ _,mem_univ _,fun h ↦ hi12 (σ.symm.injective h)⟩
         dsimp [Np]
         rw [← card_univ,h1]
         refine sum_congr rfl ?_
         intro p _
         congr 1; ext σ; simp [fiber,Prod.ext_iff]
       have hgood_sum :
           ((qc:Finset (Equiv.Perm (Fin k))).filter
             (fun σ ↦ (σ.symm i₁).val / m=(σ.symm i₂).val / m)).card =
           ∑ p∈goodPairs,(fiber p).card:=by
         have h1 :
             ((qc:Finset (Equiv.Perm (Fin k))).filter
               (fun σ ↦ (σ.symm i₁).val / m=(σ.symm i₂).val / m)).card =
             ∑ p∈goodPairs,
               (((qc:Finset (Equiv.Perm (Fin k))).filter
                 (fun σ ↦ (σ.symm i₁).val / m=(σ.symm i₂).val / m)).filter
                 (fun σ ↦ (σ.symm i₁,σ.symm i₂)=p)).card:=by
           refine Finset.card_eq_sum_card_fiberwise ?_
           intro σ hσ
           rw [mem_coe,qa] at hσ
           rw [mem_coe,qa,mem_offDiag]
           exact ⟨⟨mem_univ _,mem_univ _,fun h ↦ hi12 (σ.symm.injective h)⟩,hσ.2⟩
         rw [h1]
         refine sum_congr rfl ?_
         intro p hp
         rw [qa] at hp
         congr 1; ext σ
         simp only [fiber,qa,mem_univ,true_and,Prod.ext_iff]
         constructor
         · rintro ⟨_,h1,h2⟩; exact ⟨h1,h2⟩
         · rintro ⟨h1,h2⟩; exact ⟨by rw [h1,h2]; exact hp.2,h1,h2⟩
       have hp0:(i₁,i₂)∈(qc:Finset (Fin k)).offDiag :=
         mem_offDiag.mpr ⟨mem_univ _,mem_univ _,hi12⟩
       have hoff_card:((qc:Finset (Fin k)).offDiag).card=k*(k - 1):=by
         rw [Finset.offDiag_card,card_univ,Fintype.card_fin]
         have:k*k - k=k*(k - 1):=by rw [Nat.mul_sub_left_distrib,mul_one]
         exact this
       have hNp_eq:Np=k*(k - 1)*(fiber (i₁,i₂)).card:=by
         rw [hNp_sum,sum_congr rfl (fun p hp ↦ hfib_eq p (i₁,i₂) hp hp0),sum_const,
           hoff_card,smul_eq_mul]
       have hgood_eq :
           ((qc:Finset (Equiv.Perm (Fin k))).filter
             (fun σ ↦ (σ.symm i₁).val / m=(σ.symm i₂).val / m)).card =
           goodPairs.card*(fiber (i₁,i₂)).card:=by
         rw [hgood_sum,sum_congr rfl (fun p hp ↦ hfib_eq p (i₁,i₂) (qj _ _ hp) hp0),
           sum_const,smul_eq_mul]
       rw [hgood_eq,hNp_eq]
       ring
     have hcount_le :
         (((qc:Finset (Equiv.Perm (Fin k))).filter
           (fun σ ↦ (σ.symm i₁).val / m=(σ.symm i₂).val / m)).card:ℝ) ≤
         (Np:ℝ)*(((L:ℝ) - 2) / ((k:ℝ) - 1)):=by
       have hk_pos:(0:ℝ) < (k:ℝ):=by exact_mod_cast (by omega:0 < k)
       have hk1_pos:(0:ℝ) < (k:ℝ) - 1:=by
         have:(2:ℝ)<=(k:ℝ):=by exact_mod_cast hU2
         linarith
       have hR:(((qc:Finset (Equiv.Perm (Fin k))).filter
           (fun σ ↦ (σ.symm i₁).val / m=(σ.symm i₂).val / m)).card:ℝ) *
           ((k:ℝ)*((k:ℝ) - 1))=(goodPairs.card:ℝ)*(Np:ℝ):=by
         have h1:((((qc:Finset (Equiv.Perm (Fin k))).filter
             (fun σ ↦ (σ.symm i₁).val / m=(σ.symm i₂).val / m)).card*(k*(k - 1)):ℕ):ℝ) =
             ((goodPairs.card*Np:ℕ):ℝ):=by exact_mod_cast hcount_perm
         push_cast [q2 (by omega:1<=k)] at h1
         exact h1
       have hgpR:(goodPairs.card:ℝ)<=(k:ℝ)*((L:ℝ) - 2):=by
         have h1:(goodPairs.card:ℝ)<=((k*(m - 1):ℕ):ℝ):=by exact_mod_cast hgood_card
         push_cast [q2 (by omega:1<=m)] at h1
         have hmR:(m:ℝ) - 1=(L:ℝ) - 2:=by
           dsimp [m]; rw [q2 (by omega:1<=L)]; push_cast; ring
         rw [hmR] at h1
         exact h1
       have hmul:(((qc:Finset (Equiv.Perm (Fin k))).filter
           (fun σ ↦ (σ.symm i₁).val / m=(σ.symm i₂).val / m)).card:ℝ) *
           ((k:ℝ)*((k:ℝ) - 1)) ≤
           ((Np:ℝ)*(((L:ℝ) - 2) / ((k:ℝ) - 1)))*((k:ℝ)*((k:ℝ) - 1)):=by
         have hrhs:((Np:ℝ)*(((L:ℝ) - 2) / ((k:ℝ) - 1)))*((k:ℝ)*((k:ℝ) - 1)) =
             ((k:ℝ)*((L:ℝ) - 2))*(Np:ℝ):=by
           field_simp [ne_of_gt hk1_pos]
         rw [hR,hrhs]
         exact qg hgpR hNp_pos.le
       exact le_of_mul_le_mul_right hmul (mul_pos hk_pos hk1_pos)
     exact qg hcount_le (le_max_left 0 _)
 have hsum_all:=Finset.sum_le_sum hpair_prob
 rw [← mul_sum] at hsum_all
 have hdiv_all :
     (Np:ℝ)*(∑ u∈U,z s(v,u)) ≤
       (Np:ℝ)*((q:ℝ)+((L:ℝ) - 2) / ((k:ℝ) - 1) *
         ∑ e∈G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈U),max 0 (-z e)):=by
   linarith
 have hfinal:=le_of_mul_le_mul_left hdiv_all hNp_pos
 have hm_eq:(m:ℝ)=(L:ℝ) - 1:=by
   dsimp [m]; rw [q2 (by omega:1<=L)]; push_cast; ring
 rw [hm_eq] at hq_le
 linarith
lemma lem_signedcover (h1:H1) {n L:ℕ} {G:SimpleGraph (Fin n)} [DecidableRel G.Adj]
   (hG:G.IsChordal) (hL4:4<=L) (z:Sym2 (Fin n)->ℝ)
   (hz:∀ Q:Finset (Fin n),2<=Q.card->Q.card<=L->G.IsClique (Q:Set (Fin n)) →
     ∑ e∈G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈Q),z e<=1)
   {ξ:ℝ} (hξ:0 < ξ) (hn_pos:0 < n) (H:Finset (Fin n)) :
   ∑ e∈G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈H),z e ≤
     (H.card:ℝ)*(ξ*(n:ℝ)+1) +
     ((G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈H)).card:ℝ) / ((L:ℝ) - 1) +
     (H.card:ℝ)*(((L:ℝ) - 2) / (ξ*(n:ℝ))) *
       ∑ e∈G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈H),max 0 (-z e):=by
 have hz_edge:∀ u w:Fin n,G.Adj u w->z s(u,w)<=1:=fun _ _ h ↦ hz_edge_of_feas hL4 hz h
 have hmain:∀ k:ℕ,∀ S:Finset (Fin n),S.card=k →
     ∑ e∈G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈S),z e ≤
       (S.card:ℝ)*(ξ*(n:ℝ)+1) +
       ((G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈S)).card:ℝ) / ((L:ℝ) - 1) +
       (S.card:ℝ)*(((L:ℝ) - 2) / (ξ*(n:ℝ))) *
         ∑ e∈G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈S),max 0 (-z e):=by
   intro k
   induction k with
   | zero =>
     intro S hS
     have hSe:S=∅:=card_eq_zero.mp hS
     subst hSe
     have hfe:G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈(∅:Finset (Fin n)))=∅:=by
       ext e; simp only [qa,notMem_empty,iff_false,not_and]
       intro he hsub
       induction e using Sym2.ind with
       | h a _ => exact hsub a (by simp)
     rw [hfe]
     simp
   | succ k ih =>
     intro S hS
     have hne:(S \ ∅).Nonempty:=by simpa using card_pos.mp (by omega:0 < S.card)
     obtain ⟨v,hvS,hvSimp⟩:=exists_simplicial_outside_clique h1 hG S ∅ (by simp) hne
     rw [sdiff_empty] at hvS
     let S':=S.erase v
     have hS'card:S'.card=k:=by rw [rd hvS,hS]; omega
     have hih:=ih S' hS'card
     let U:=S'.filter (fun u ↦ G.Adj v u)
     have hvU:v ∉ U:=fun h ↦ (ql.mp (qa.mp h).1).1 rfl
     have hUadj:∀ u∈U,G.Adj v u:=fun u hu ↦ (qa.mp hu).2
     have hUcl:G.IsClique (U:Set (Fin n)) :=
       fun x hx y hy hxy ↦ hvSimp (qa.mpr ⟨(rn _ _) (qa.mp hx).1,(qa.mp hx).2⟩)
         (qa.mpr ⟨(rn _ _) (qa.mp hy).1,(qa.mp hy).2⟩) hxy
     have hZ:=edge_filter_erase_split G S hvS z
     have hEcard :
         ((G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈S)).card:ℝ) =
           ((G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈S')).card:ℝ)+(U.card:ℝ):=by
       have h1:=edge_filter_erase_split G S hvS (fun _ ↦ (1:ℝ))
       dsimp [S',U]
       rw [sum_const,sum_const,sum_const,rg,rg,rg,
         mul_one,mul_one,mul_one] at h1
       exact h1
     have hN_mono :
         ∑ e∈G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈S'),max 0 (-z e) ≤
         ∑ e∈G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈S),max 0 (-z e):=by
       refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ le_max_left 0 _)
       intro e he
       rw [qa] at he ⊢
       exact ⟨he.1,fun x hx ↦ (rn _ _) (he.2 x hx)⟩
     have hN_U :
         ∑ e∈G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈U),max 0 (-z e) ≤
         ∑ e∈G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈S),max 0 (-z e):=by
       refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ le_max_left 0 _)
       intro e he
       rw [qa] at he ⊢
       exact ⟨he.1,fun x hx ↦ (rn _ _) ((qj _ _) (he.2 x hx))⟩
     have hL1_pos:(0:ℝ) < (L:ℝ) - 1:=by
       have:(4:ℝ)<=(L:ℝ):=by exact_mod_cast hL4
       linarith
     have hL2_nonneg:(0:ℝ)<=(L:ℝ) - 2:=by
       have:(4:ℝ)<=(L:ℝ):=by exact_mod_cast hL4
       linarith
     have hξn_pos:(0:ℝ) < ξ*(n:ℝ):=mul_pos hξ (by exact_mod_cast hn_pos)
     have hstep :
         ∑ u∈U,z s(v,u) ≤
           (ξ*(n:ℝ)+1)+(U.card:ℝ) / ((L:ℝ) - 1) +
           ((L:ℝ) - 2) / (ξ*(n:ℝ)) *
             ∑ e∈G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈S),max 0 (-z e):=by
       by_cases hUsmall:(U.card:ℝ) < ξ*(n:ℝ)+1
       · have h1:∑ u∈U,z s(v,u)<=(U.card:ℝ):=by
           calc
             ∑ u∈U,z s(v,u)<=∑ _u∈U,(1:ℝ):=sum_le_sum (fun u hu ↦ hz_edge v u (hUadj u hu))
             _=(U.card:ℝ):=by simp
         have h2:0<=(U.card:ℝ) / ((L:ℝ) - 1):=div_nonneg (q1 _) hL1_pos.le
         have h3:0<=((L:ℝ) - 2) / (ξ*(n:ℝ)) *
             ∑ e∈G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈S),max 0 (-z e) :=
           mul_nonneg (div_nonneg hL2_nonneg hξn_pos.le) (sum_nonneg (fun _ _ ↦ le_max_left 0 _))
         linarith
       · push Not at hUsmall
         have hU2:2<=U.card:=by
           by_contra hlt
           have hU1:(U.card:ℝ)<=1:=by exact_mod_cast (by omega:U.card<=1)
           linarith
         have hsc:=lem_signedcover_step hL4 z hz hvU hUadj hUcl hU2
         have hden:ξ*(n:ℝ)<=(U.card:ℝ) - 1:=by linarith
         have hfrac:((L:ℝ) - 2) / ((U.card:ℝ) - 1)<=((L:ℝ) - 2) / (ξ*(n:ℝ)) :=
           div_le_div_of_nonneg_left hL2_nonneg hξn_pos hden
         have hmul1 :
             ((L:ℝ) - 2) / ((U.card:ℝ) - 1) *
               ∑ e∈G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈U),max 0 (-z e) ≤
             ((L:ℝ) - 2) / (ξ*(n:ℝ)) *
               ∑ e∈G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈S),max 0 (-z e):=by
           calc
             ((L:ℝ) - 2) / ((U.card:ℝ) - 1) *
                 ∑ e∈G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈U),max 0 (-z e)
                <=((L:ℝ) - 2) / (ξ*(n:ℝ)) *
                   ∑ e∈G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈U),max 0 (-z e) :=
                   qg hfrac (sum_nonneg (fun _ _ ↦ le_max_left 0 _))
             _<=((L:ℝ) - 2) / (ξ*(n:ℝ)) *
                   ∑ e∈G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈S),max 0 (-z e) :=
                   qf hN_U (div_nonneg hL2_nonneg hξn_pos.le)
         linarith
     have hScard:(S.card:ℝ)=(S'.card:ℝ)+1:=by
       rw [hS,hS'card]; push_cast; ring
     have hih_N :
         (S'.card:ℝ)*(((L:ℝ) - 2) / (ξ*(n:ℝ))) *
           ∑ e∈G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈S'),max 0 (-z e) ≤
         (S'.card:ℝ)*(((L:ℝ) - 2) / (ξ*(n:ℝ))) *
           ∑ e∈G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈S),max 0 (-z e) :=
       qf hN_mono (mul_nonneg (q1 _) (div_nonneg hL2_nonneg hξn_pos.le))
     have hdiv_add :
         ((G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈S)).card:ℝ) / ((L:ℝ) - 1) =
           ((G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈S')).card:ℝ) / ((L:ℝ) - 1) +
           (U.card:ℝ) / ((L:ℝ) - 1):=by
       rw [hEcard,add_div]
     rw [hZ,hScard,hdiv_add]
     linarith
 exact hmain H.card H rfl
set_option maxHeartbeats 800000 in
lemma thm_fracstability (h1:H1) {ε:ℝ} (hε0:0 < ε) (hε1:ε < 1 / 100) :
   ∃ (L:ℕ) (η₀:ℝ) (n₀:ℕ),4<=L ∧ 0 < η₀ ∧
     ∀ n:ℕ,n₀<=n->∀ (G:SimpleGraph (Fin n)) [DecidableRel G.Adj],G.IsChordal →
       ∀ z:Sym2 (Fin n)->ℝ,
         (∀ Q:Finset (Fin n),2<=Q.card->Q.card<=L->G.IsClique (Q:Set (Fin n)) →
           ∑ e∈G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈Q),z e<=1) →
         (1 / 6 - η₀)*(n:ℝ) ^ 2<=∑ e∈G.edgeFinset,z e →
         ∃ C:Finset (Fin n),G.IsClique (C:Set (Fin n)) ∧
           |(C.card:ℝ) - (n:ℝ) / 3|<=ε*(n:ℝ) ∧
           ((C.card*(n - C.card) -
               (G.edgeFinset.filter (fun e ↦ (∃ u∈C,u∈e) ∧ (∃ r∈qc \ C,r∈e))).card:ℕ):ℝ) +
             ((G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈qc \ C)).card:ℝ) ≤
             ε*(n:ℝ) ^ 2:=by
 let ξ:ℝ:=ε / 264
 have hξ:0 < ξ:=by dsimp [ξ]; positivity
 let L:ℕ:=max 4 (Nat.ceil (132 / ε)+2)
 have hL4:4<=L:=le_max_left _ _
 have hL_bound:33*(ξ+1 / (2*((L:ℝ) - 1))) < ε / 4:=by
   have hLgt:132 / ε < (L:ℝ) - 1:=by
     have h1':Nat.ceil (132 / ε)+2<=L:=re _ _
     have h1R:(Nat.ceil (132 / ε):ℝ)+2<=(L:ℝ):=by exact_mod_cast h1'
     have hc:=Nat.le_ceil (132 / ε)
     linarith
   have hL1pos:(0:ℝ) < (L:ℝ) - 1:=by
     have:(4:ℝ)<=(L:ℝ):=by exact_mod_cast hL4
     linarith
   have hinv:1 / (2*((L:ℝ) - 1)) < ε / 264:=by
     rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
     have:=(div_lt_iff₀ hε0).mp hLgt
     linarith
   dsimp [ξ]
   linarith
 let A₀:ℝ:=((L:ℝ) - 2) / ξ
 have hA₀:0<=A₀:=by
   have hL2:(0:ℝ)<=(L:ℝ) - 2:=by
     have:(4:ℝ)<=(L:ℝ):=by exact_mod_cast hL4
     linarith
   exact div_nonneg hL2 hξ.le
 let γ:ℝ:=min (1 / 1000) (min (3*ε ^ 2 / 32) (ε / (4*(33*(7+A₀)+2)+1)))
 have hγ:0 < γ:=by
   have h1':(0:ℝ) < 1 / 1000:=by norm_num
   have h2':(0:ℝ) < 3*ε ^ 2 / 32:=by positivity
   have h3':(0:ℝ) < ε / (4*(33*(7+A₀)+2)+1):=by positivity
   exact lt_min h1' (lt_min h2' h3')
 let η₀:ℝ:=min (γ / 2) (1 / 100)
 have hη₀:0 < η₀:=lt_min (by linarith) (by norm_num)
 let n₀:ℕ:=max 8 (max (Nat.ceil (1 / γ)+1) (max (Nat.ceil (800 / ε)+1) (Nat.ceil (1 / (ε / 4))+1)))
 refine ⟨L,η₀,n₀,hL4,hη₀,?_⟩
 intro n hn G _ hG z hz hW_ge
 have hn8:8<=n:=le_trans (le_max_left _ _) hn
 have hn_pos:0 < n:=by omega
 have hnR_pos:(0:ℝ) < (n:ℝ):=by exact_mod_cast hn_pos
 obtain ⟨v,C,hCadj,hCcl,hα0,hαc,_hCpos,hroot,htri,hlow,hhigh⟩ :=
   lem_localize h1 hG hn8 hL4 z hz
 set c:ℕ:=C.card
 set α:ℝ:=∑ u∈C,z s(v,u)
 set W:ℝ:=∑ e∈G.edgeFinset,z e
 set Nout:ℝ:=∑ e∈G.edgeFinset.filter (fun e ↦ ¬ ∀ x∈e,x∈C),max 0 (-z e)
 have hNout0:0<=Nout:=sum_nonneg (fun _ _ ↦ le_max_left 0 _)
 have hc_le_half:2*c<=n+1:=by
   by_contra hgt
   push Not at hgt
   have hh:=hhigh (by omega)
   have hη_le:η₀<=1 / 100:=rf _ _
   nlinarith [sq_nonneg (n:ℝ)]
 have hdef:=hlow hc_le_half
 set ϱ:ℝ:=(2*(n:ℝ)+1) ^ 2 / 24 - W
 have hϱ0:0<=ϱ:=by
   have h1':0<=(3 / 2:ℝ)*((c:ℝ) - (2*(n:ℝ)+1) / 6) ^ 2:=by positivity
   have h2':0<=((n:ℝ) - 2*(c:ℝ)+1)*((c:ℝ) - α):=by
     have:2*(c:ℝ)<=(n:ℝ)+1:=by exact_mod_cast hc_le_half
     exact mul_nonneg (by linarith) (by linarith)
   linarith
 have hϱ_le:ϱ<=γ*(n:ℝ) ^ 2:=by
   have h1':ϱ<=η₀*(n:ℝ) ^ 2+(n:ℝ) / 6+1 / 24:=by
     dsimp [ϱ]; linarith
   have h2':η₀<=γ / 2:=min_le_left _ _
   have hn_ge_invγ:1 / γ<=(n:ℝ):=by
     have hle:Nat.ceil (1 / γ)+1<=n :=
       le_trans (le_max_left _ _) (le_trans (re _ _) hn)
     have hleR:(Nat.ceil (1 / γ):ℝ)+1<=(n:ℝ):=by exact_mod_cast hle
     linarith [Nat.le_ceil (1 / γ)]
   have hγn:1<=γ*(n:ℝ):=by
     have:=qf hn_ge_invγ hγ.le
     rwa [mul_div_cancel₀ _ (ne_of_gt hγ)] at this
   have hnR8:(8:ℝ)<=(n:ℝ):=by exact_mod_cast hn8
   nlinarith
 have hγ_le_1000:γ<=1 / 1000:=min_le_left _ _
 have hγ_sq:γ<=3*ε ^ 2 / 32:=le_trans (rf _ _) (min_le_left _ _)
 have hγ_lin:γ<=ε / (4*(33*(7+A₀)+2)+1) :=
   le_trans (rf _ _) (rf _ _)
 have hc_dist_sq:((c:ℝ) - (2*(n:ℝ)+1) / 6) ^ 2<=2*ϱ / 3:=by
   have h2':0<=((n:ℝ) - 2*(c:ℝ)+1)*((c:ℝ) - α):=by
     have:2*(c:ℝ)<=(n:ℝ)+1:=by exact_mod_cast hc_le_half
     exact mul_nonneg (by linarith) (by linarith)
   linarith
 have hc_dist:|(c:ℝ) - (n:ℝ) / 3|<=ε*(n:ℝ):=by
   have hsq:((c:ℝ) - (2*(n:ℝ)+1) / 6) ^ 2<=(ε / 4*(n:ℝ)) ^ 2:=by
     calc
       ((c:ℝ) - (2*(n:ℝ)+1) / 6) ^ 2<=2*ϱ / 3:=hc_dist_sq
       _<=2*(γ*(n:ℝ) ^ 2) / 3:=by linarith
       _<=2*((3*ε ^ 2 / 32)*(n:ℝ) ^ 2) / 3:=by
             have:0<=(n:ℝ) ^ 2:=sq_nonneg _
             nlinarith
       _=(ε / 4*(n:ℝ)) ^ 2:=by ring
   have habs:|(c:ℝ) - (2*(n:ℝ)+1) / 6|<=ε / 4*(n:ℝ):=by
     have h1:=sq_le_sq.mp hsq
     rwa [abs_of_nonneg (by positivity:0<=ε / 4*(n:ℝ))] at h1
   have h16:(1 / 6:ℝ)<=ε / 4*(n:ℝ):=by
     have hle:Nat.ceil (1 / (ε / 4))+1<=n :=
       le_trans (re _ _) (le_trans (re _ _) (le_trans (re _ _) hn))
     have hleR:(Nat.ceil (1 / (ε / 4)):ℝ)+1<=(n:ℝ):=by exact_mod_cast hle
     have h1:1 / (ε / 4)<=(n:ℝ):=by linarith [Nat.le_ceil (1 / (ε / 4))]
     have h2:=qf h1 (show 0<=ε / 4 by positivity)
     rw [mul_div_cancel₀ _ (by positivity)] at h2
     linarith
   have htri_abs:|(c:ℝ) - (n:ℝ) / 3|<=|(c:ℝ) - (2*(n:ℝ)+1) / 6|+1 / 6:=by
     have heq:(c:ℝ) - (n:ℝ) / 3=((c:ℝ) - (2*(n:ℝ)+1) / 6)+1 / 6:=by ring
     rw [heq]
     exact le_trans (abs_add_le _ _) (by rw [abs_of_nonneg (by norm_num:(0:ℝ)<=1 / 6)])
   linarith
 have hc_range:(n:ℝ) / 4<=(c:ℝ) ∧ (c:ℝ)<=5*(n:ℝ) / 12:=by
   have h1:=abs_le.mp hc_dist
   constructor <;> nlinarith
 have hca_le:(c:ℝ) - α<=6*ϱ / (n:ℝ):=by
   have h1:((n:ℝ) - 2*(c:ℝ)+1)*((c:ℝ) - α)<=ϱ:=by
     have hsq0:0<=(3 / 2:ℝ)*((c:ℝ) - (2*(n:ℝ)+1) / 6) ^ 2:=by positivity
     linarith
   have h2:(n:ℝ) / 6<=(n:ℝ) - 2*(c:ℝ)+1:=by linarith [hc_range.2]
   have h3:(n:ℝ) / 6*((c:ℝ) - α)<=ϱ:=by
     calc
       (n:ℝ) / 6*((c:ℝ) - α)<=((n:ℝ) - 2*(c:ℝ)+1)*((c:ℝ) - α) :=
         qg h2 (by linarith)
       _<=ϱ:=h1
   rw [le_div_iff₀ hnR_pos]
   linarith
 have hNout_le:Nout<=ϱ:=by
   have hsq0:0<=(3 / 2:ℝ)*((c:ℝ) - (2*(n:ℝ)+1) / 6) ^ 2:=by positivity
   have h2':0<=((n:ℝ) - 2*(c:ℝ)+1)*((c:ℝ) - α):=by
     have:2*(c:ℝ)<=(n:ℝ)+1:=by exact_mod_cast hc_le_half
     exact mul_nonneg (by linarith) (by linarith)
   linarith
 let R:=(qc:Finset (Fin n)) \ C
 have hRcard:R.card=n - c:=by
   rw [rc (subset_univ C),card_univ,Fintype.card_fin]
 have hcn:c<=n:=by simpa [c] using card_le_univ C
 have hz_edge:∀ u w:Fin n,G.Adj u w->z s(u,w)<=1:=fun _ _ h ↦ hz_edge_of_feas hL4 hz h
 let bx:Fin n->ℝ:=fun x ↦ (c:ℝ) - ∑ u∈C.filter (fun u ↦ G.Adj x u),z s(x,u)
 let B:ℝ:=∑ x∈R,bx x
 have hbx_ge_miss:∀ x∈R,((C.filter (fun u ↦ ¬ G.Adj x u)).card:ℝ)<=bx x:=by
   intro x _
   have hsum_le:∑ u∈C.filter (fun u ↦ G.Adj x u),z s(x,u) ≤
       ((C.filter (fun u ↦ G.Adj x u)).card:ℝ):=by
     calc
       ∑ u∈C.filter (fun u ↦ G.Adj x u),z s(x,u)
          <=∑ _u∈C.filter (fun u ↦ G.Adj x u),(1:ℝ) :=
             sum_le_sum (fun u hu ↦ hz_edge x u (qa.mp hu).2)
       _=((C.filter (fun u ↦ G.Adj x u)).card:ℝ):=by simp
   have hpart:((C.filter (fun u ↦ G.Adj x u)).card:ℝ) +
       ((C.filter (fun u ↦ ¬ G.Adj x u)).card:ℝ)=(c:ℝ):=by
     have hnat:(C.filter (fun u ↦ G.Adj x u)).card +
         (C.filter (fun u ↦ ¬ G.Adj x u)).card=c:=by
       simpa [c] using qy C (fun u ↦ G.Adj x u) (fun _ ↦ (1:ℕ))
     exact_mod_cast hnat
   dsimp [bx]
   linarith
 have hbx_nonneg:∀ x∈R,0<=bx x:=fun x hx ↦ le_trans (q1 _) (hbx_ge_miss x hx)
 let EC:=G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈C)
 let ER:=G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈R)
 let ECR:=G.edgeFinset.filter (fun e ↦ (∃ u∈C,u∈e) ∧ (∃ r∈R,r∈e))
 have hECR_sum:∑ e∈ECR,z e=∑ x∈R,∑ u∈C.filter (fun u ↦ G.Adj x u),z s(x,u):=by
   have hdisj_bi:Set.PairwiseDisjoint (R:Set (Fin n))
       (fun x ↦ (C.filter (fun u ↦ G.Adj x u)).image (fun u ↦ (x,u))):=by
     intro x₁ _ x₂ _ hne
     change Disjoint _ _
     rw [qb]
     intro p hp₁ hp₂
     rcases qh.mp hp₁ with ⟨_,_,rfl⟩
     rcases qh.mp hp₂ with ⟨_,_,hEq⟩
     exact hne (q5 hEq).1.symm
   have hbi_eq:∑ x∈R,∑ u∈C.filter (fun u ↦ G.Adj x u),z s(x,u) =
       ∑ p∈R.biUnion (fun x ↦ (C.filter (fun u ↦ G.Adj x u)).image (fun u ↦ (x,u))),
         z s(p.1,p.2):=by
     rw [sum_biUnion hdisj_bi]
     refine sum_congr rfl fun x _ ↦ ?_
     rw [sum_image (fun _ _ _ _ h ↦ (q5 h).2)]
   rw [hbi_eq]
   symm
   refine Finset.sum_bij (fun p _ ↦ s(p.1,p.2)) ?_ ?_ ?_ ?_
   · intro p hp
     rcases qr.mp hp with ⟨x,hxR,hpx⟩
     rcases qh.mp hpx with ⟨u,hu,rfl⟩
     rw [qa] at hu
     rw [qa,qs]
     exact ⟨hu.2,⟨u,hu.1,by simp⟩,⟨x,hxR,by simp⟩⟩
   · intro p₁ hp₁ p₂ hp₂ hEq
     rcases qr.mp hp₁ with ⟨x₁,hx₁R,hp₁x⟩
     rcases qh.mp hp₁x with ⟨u₁,hu₁,rfl⟩
     rcases qr.mp hp₂ with ⟨x₂,hx₂R,hp₂x⟩
     rcases qh.mp hp₂x with ⟨u₂,hu₂,rfl⟩
     have hu₂C:u₂∈C:=(qa.mp hu₂).1
     rcases qt.mp hEq with ⟨h1,h2⟩ | ⟨h1,_⟩
     · exact Prod.ext h1 h2
     · simp only at h1
       exact absurd hu₂C (qk.mp (h1 ▸ hx₁R)).2
   · intro e he
     rw [qa,qs] at he
     rcases he.2.1 with ⟨u,huC,hue⟩
     rcases he.2.2 with ⟨x,hxR,hxe⟩
     have hux:u ≠ x:=fun h ↦ (qk.mp (h ▸ hxR)).2 huC
     have he_eq:e=s(x,u):=(qx hux.symm).mp ⟨hxe,hue⟩
     refine ⟨(x,u),?_,he_eq.symm⟩
     refine qr.mpr ⟨x,hxR,qh.mpr ⟨u,qa.mpr ⟨huC,?_⟩,rfl⟩⟩
     rw [he_eq] at he
     exact he.1
   · intro _ _; rfl
 have hECR_card :
     ((c*(n - c) - ECR.card:ℕ):ℝ)=∑ x∈R,((C.filter (fun u ↦ ¬ G.Adj x u)).card:ℝ):=by
   have hsum_adj:ECR.card=∑ x∈R,(C.filter (fun u ↦ G.Adj x u)).card:=by
     have hcard_bij:ECR.card =
         ((R.biUnion (fun x ↦ (C.filter (fun u ↦ G.Adj x u)).image (fun u ↦ (x,u))))).card:=by
       symm
       refine qz (fun p _ ↦ s(p.1,p.2)) ?_ ?_ ?_
       · intro p hp
         rcases qr.mp hp with ⟨x,hxR,hpx⟩
         rcases qh.mp hpx with ⟨u,hu,rfl⟩
         rw [qa] at hu
         rw [qa,qs]
         exact ⟨hu.2,⟨u,hu.1,by simp⟩,⟨x,hxR,by simp⟩⟩
       · intro p₁ hp₁ p₂ hp₂ hEq
         rcases qr.mp hp₁ with ⟨x₁,hx₁R,hp₁x⟩
         rcases qh.mp hp₁x with ⟨u₁,hu₁,rfl⟩
         rcases qr.mp hp₂ with ⟨x₂,hx₂R,hp₂x⟩
         rcases qh.mp hp₂x with ⟨u₂,hu₂,rfl⟩
         have hu₂C:u₂∈C:=(qa.mp hu₂).1
         rcases qt.mp hEq with ⟨h1,h2⟩ | ⟨h1,_⟩
         · exact Prod.ext h1 h2
         · simp only at h1
           exact absurd hu₂C (qk.mp (h1 ▸ hx₁R)).2
       · intro e he
         rw [qa,qs] at he
         rcases he.2.1 with ⟨u,huC,hue⟩
         rcases he.2.2 with ⟨x,hxR,hxe⟩
         have hux:u ≠ x:=fun h ↦ (qk.mp (h ▸ hxR)).2 huC
         have he_eq:e=s(x,u):=(qx hux.symm).mp ⟨hxe,hue⟩
         refine ⟨(x,u),?_,he_eq.symm⟩
         refine qr.mpr ⟨x,hxR,qh.mpr ⟨u,qa.mpr ⟨huC,?_⟩,rfl⟩⟩
         rw [he_eq] at he
         exact he.1
     rw [hcard_bij,card_biUnion]
     · refine sum_congr rfl ?_
       intro x _
       exact card_image_of_injective _ (fun _ _ h ↦ (q5 h).2)
     · intro x₁ _ x₂ _ hne
       change Disjoint _ _
       rw [qb]
       intro p hp₁ hp₂
       rcases qh.mp hp₁ with ⟨_,_,rfl⟩
       rcases qh.mp hp₂ with ⟨_,_,hEq⟩
       exact hne (q5 hEq).1.symm
   have hsum_tot :
       (∑ x∈R,(C.filter (fun u ↦ G.Adj x u)).card) +
       (∑ x∈R,(C.filter (fun u ↦ ¬ G.Adj x u)).card)=c*(n - c):=by
     rw [← rp]
     have hterm:∀ x∈R,(C.filter (fun u ↦ G.Adj x u)).card +
         (C.filter (fun u ↦ ¬ G.Adj x u)).card=c:=by
       intro x _
       simpa [c] using qy C (fun u ↦ G.Adj x u) (fun _ ↦ (1:ℕ))
     rw [sum_congr rfl hterm,sum_const,hRcard,smul_eq_mul,mul_comm]
   have hsub:c*(n - c) - ECR.card=∑ x∈R,(C.filter (fun u ↦ ¬ G.Adj x u)).card:=by omega
   rw [hsub]
   exact_mod_cast rfl
 have hDC_le_B:((c*(n - c) - ECR.card:ℕ):ℝ)<=B:=by
   rw [hECR_card]
   exact sum_le_sum hbx_ge_miss
 have hW_decomp:W=(∑ e∈EC,z e)+(∑ e∈ECR,z e)+(∑ e∈ER,z e):=by
   have hpart:G.edgeFinset=EC ∪ ECR ∪ ER:=by
     ext e
     simp only [EC,ECR,ER,qm,qa]
     constructor
     · intro he
       induction e using Sym2.ind with
       | h a b =>
         by_cases ha:a∈C <;> by_cases hb:b∈C
         · left; left
           exact ⟨he,fun x hx ↦ by rcases qe.mp hx with rfl | rfl <;> assumption⟩
         · left; right
           exact ⟨he,⟨a,ha,by simp⟩,⟨b,qk.mpr ⟨mem_univ _,hb⟩,by simp⟩⟩
         · left; right
           exact ⟨he,⟨b,hb,by simp⟩,⟨a,qk.mpr ⟨mem_univ _,ha⟩,by simp⟩⟩
         · right
           exact ⟨he,fun x hx ↦ by
             rcases qe.mp hx with rfl | rfl <;> exact qk.mpr ⟨mem_univ _,by assumption⟩⟩
     · rintro ((⟨he,_⟩ | ⟨he,_⟩) | ⟨he,_⟩) <;> exact he
   have hd1:Disjoint EC ECR:=by
     rw [qb]
     intro e he1 he2
     rcases (qa.mp he2).2.2 with ⟨r,hrR,hre⟩
     exact (qk.mp hrR).2 ((qa.mp he1).2 r hre)
   have hd2:Disjoint (EC ∪ ECR) ER:=by
     rw [qb]
     intro e he1 he2
     rcases qm.mp he1 with h | h
     · rw [qa,qs] at h
       induction e using Sym2.ind with
       | h a _ =>
         exact (qk.mp ((qa.mp he2).2 a (by simp))).2 (h.2 a (by simp))
     · rcases (qa.mp h).2.1 with ⟨u,huC,hue⟩
       exact (qk.mp ((qa.mp he2).2 u hue)).2 huC
   dsimp [W]
   rw [hpart,sum_union hd2,sum_union hd1]
 have hB_eq:B=(c:ℝ)*((n:ℝ) - (c:ℝ)) - ∑ e∈ECR,z e:=by
   dsimp [B,bx]
   rw [sum_sub_distrib,sum_const,hRcard,rg,q2 hcn,hECR_sum]
   ring
 have hB_le:B<=7*ϱ+∑ e∈ER,z e:=by
   have hchoose2:2*(c.choose 2:ℝ)=(c:ℝ)*((c:ℝ) - 1):=by
     by_cases hc0:c=0
     · simp [hc0]
     · have hnat:2*c.choose 2=c*(c - 1):=by
         rw [q3]
         have hev:=Nat.even_mul_pred_self c
         rcases hev with ⟨q,hq⟩
         omega
       have hR:((2*c.choose 2:ℕ):ℝ)=((c*(c - 1):ℕ):ℝ):=by exact_mod_cast hnat
       push_cast [q2 (by omega:1<=c)] at hR
       exact hR
   have hBn_le:(c:ℝ)*((n:ℝ) - (c:ℝ)) - (c.choose 2:ℝ)<=(2*(n:ℝ)+1) ^ 2 / 24:=by
     nlinarith [sq_nonneg ((c:ℝ) - (2*(n:ℝ)+1) / 6)]
   have hc1_ca:((c:ℝ) - 1)*((c:ℝ) - α)<=6*ϱ:=by
     have hc1_le_n:(c:ℝ) - 1<=(n:ℝ):=by linarith [hc_range.2]
     calc
       ((c:ℝ) - 1)*((c:ℝ) - α)<=(n:ℝ)*(6*ϱ / (n:ℝ)):=by
         have h1':0<=(c:ℝ) - α:=by linarith
         calc
           ((c:ℝ) - 1)*((c:ℝ) - α)<=(n:ℝ)*((c:ℝ) - α) :=
             qg hc1_le_n h1'
           _<=(n:ℝ)*(6*ϱ / (n:ℝ)):=qf hca_le hnR_pos.le
       _=6*ϱ:=by field_simp [ne_of_gt hnR_pos]
   have hW_upper:W<=(c:ℝ)*((n:ℝ) - (c:ℝ)) - (c.choose 2:ℝ) - B +
       ((c:ℝ) - 1)*((c:ℝ) - α)+∑ e∈ER,z e:=by
     have hEC_tri:∑ e∈EC,z e<=(c.choose 2:ℝ) - ((c:ℝ) - 1)*α:=htri
     linarith
   dsimp [ϱ] at hc1_ca ⊢
   linarith
 have hZR_le:∑ e∈ER,z e<=(ξ+1 / (2*((L:ℝ) - 1)))*(n:ℝ) ^ 2+3*(n:ℝ)+A₀*Nout:=by
   have hcov:=lem_signedcover h1 hG hL4 z hz hξ hn_pos R
   have hRn:(R.card:ℝ)<=(n:ℝ):=by
     have:R.card<=n:=by rw [hRcard]; omega
     exact_mod_cast this
   have hER_card:(ER.card:ℝ)<=(n:ℝ) ^ 2 / 2:=by
     have h1:ER.card<=n.choose 2:=by
       have hsub:ER ⊆ G.edgeFinset:=qj _ _
       have h2:G.edgeFinset.card<=n.choose 2:=by
         have:=G.card_edgeFinset_le_card_choose_two
         simpa using this
       exact le_trans (qi hsub) h2
     have h2:(n.choose 2:ℝ)<=(n:ℝ) ^ 2 / 2:=by
       have hnat:2*n.choose 2=n*(n - 1):=by
         rw [q3]
         have hev:=Nat.even_mul_pred_self n
         rcases hev with ⟨q,hq⟩
         omega
       have hR:(2:ℝ)*(n.choose 2:ℝ)=(n:ℝ)*((n:ℝ) - 1):=by
         have h':((2*n.choose 2:ℕ):ℝ)=((n*(n - 1):ℕ):ℝ):=by exact_mod_cast hnat
         push_cast [q2 (by omega:1<=n)] at h'
         exact h'
       nlinarith
     exact le_trans (by exact_mod_cast h1) h2
   have hNR_le:∑ e∈ER,max 0 (-z e)<=Nout:=by
     refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ le_max_left 0 _)
     intro e he
     rw [qa] at he ⊢
     refine ⟨he.1,?_⟩
     intro hsub
     induction e using Sym2.ind with
     | h a _ => exact (qk.mp (he.2 a (by simp))).2 (hsub a (by simp))
   have hL1_pos:(0:ℝ) < (L:ℝ) - 1:=by
     have:(4:ℝ)<=(L:ℝ):=by exact_mod_cast hL4
     linarith
   have hterm1:(R.card:ℝ)*(ξ*(n:ℝ)+1)<=ξ*(n:ℝ) ^ 2+(n:ℝ):=by
     have h1:=qg hRn (show 0<=ξ*(n:ℝ)+1 by positivity)
     linarith
   have hterm2:(ER.card:ℝ) / ((L:ℝ) - 1)<=(n:ℝ) ^ 2 / (2*((L:ℝ) - 1)):=by
     rw [div_le_div_iff₀ hL1_pos (by linarith)]
     have h1:=qg hER_card hL1_pos.le
     linarith
   have hterm3:(R.card:ℝ)*(((L:ℝ) - 2) / (ξ*(n:ℝ)))*∑ e∈ER,max 0 (-z e)<=A₀*Nout:=by
     have hfrac_le:(R.card:ℝ)*(((L:ℝ) - 2) / (ξ*(n:ℝ)))<=A₀:=by
       dsimp [A₀]
       have hL2:0<=(L:ℝ) - 2:=by
         have:(4:ℝ)<=(L:ℝ):=by exact_mod_cast hL4
         linarith
       have h1':(R.card:ℝ)*(((L:ℝ) - 2) / (ξ*(n:ℝ))) ≤
           (n:ℝ)*(((L:ℝ) - 2) / (ξ*(n:ℝ))) :=
         qg hRn (by positivity)
       have heq:(n:ℝ)*(((L:ℝ) - 2) / (ξ*(n:ℝ)))=((L:ℝ) - 2) / ξ:=by
         field_simp [ne_of_gt hnR_pos,ne_of_gt hξ]
       linarith
     calc
       (R.card:ℝ)*(((L:ℝ) - 2) / (ξ*(n:ℝ)))*∑ e∈ER,max 0 (-z e)
          <=A₀*∑ e∈ER,max 0 (-z e) :=
             qg hfrac_le (sum_nonneg (fun _ _ ↦ le_max_left 0 _))
       _<=A₀*Nout:=qf hNR_le hA₀
   have heq_rhs:(ξ+1 / (2*((L:ℝ) - 1)))*(n:ℝ) ^ 2 =
       ξ*(n:ℝ) ^ 2+(n:ℝ) ^ 2 / (2*((L:ℝ) - 1)):=by ring
   linarith
 let Rbad:=R.filter (fun x ↦ (c:ℝ) / 8<=bx x)
 have hRbad_card:(Rbad.card:ℝ)<=32*B / (n:ℝ):=by
   have hsum:(Rbad.card:ℝ)*((c:ℝ) / 8)<=B:=by
     calc
       (Rbad.card:ℝ)*((c:ℝ) / 8)=∑ _x∈Rbad,(c:ℝ) / 8:=by simp
       _<=∑ x∈Rbad,bx x:=sum_le_sum (fun x hx ↦ (qa.mp hx).2)
       _<=∑ x∈R,bx x:=Finset.sum_le_sum_of_subset_of_nonneg (qj _ _) (fun x hx _ ↦ hbx_nonneg x hx)
   rw [le_div_iff₀ hnR_pos]
   have hmul:(Rbad.card:ℝ)*(n:ℝ)<=(Rbad.card:ℝ)*(4*(c:ℝ)) :=
     qf (by linarith [hc_range.1]) (q1 _)
   linarith
 let ER_bad:=ER.filter (fun e ↦ ∃ x∈Rbad,x∈e)
 let ER_good:=ER.filter (fun e ↦ ¬ ∃ x∈Rbad,x∈e)
 have hER_bad:(ER_bad.card:ℝ)<=32*B:=by
   have hsub:ER_bad ⊆ Rbad.biUnion (fun x ↦ (qc:Finset (Fin n)).image (fun y ↦ s(x,y))):=by
     intro e he
     rw [qa] at he
     rcases he.2 with ⟨x,hxR,hxe⟩
     induction e using Sym2.ind with
     | h a b =>
       rcases qe.mp hxe with rfl | rfl
       · exact qr.mpr ⟨x,hxR,qh.mpr ⟨b,mem_univ b,rfl⟩⟩
       · exact qr.mpr ⟨x,hxR,qh.mpr ⟨a,mem_univ a,qo⟩⟩
   have hcard:ER_bad.card<=Rbad.card*n:=by
     calc
       ER_bad.card<=(Rbad.biUnion (fun x ↦ (qc:Finset (Fin n)).image (fun y ↦ s(x,y)))).card :=
         qi hsub
       _<=∑ x∈Rbad,((qc:Finset (Fin n)).image (fun y ↦ s(x,y))).card:=card_biUnion_le
       _<=∑ _x∈Rbad,n:=sum_le_sum (fun x _ ↦ le_trans rl (by simp))
       _=Rbad.card*n:=by simp
   have hcardR:(ER_bad.card:ℝ)<=(Rbad.card:ℝ)*(n:ℝ):=by exact_mod_cast hcard
   have hmul:=qg hRbad_card hnR_pos.le
   rw [div_mul_cancel₀ _ (ne_of_gt hnR_pos)] at hmul
   linarith
 have hER_good:(ER_good.card:ℝ)<=2*ϱ:=by
   have hneg_good:∀ e∈ER_good,3 / 4 < -z e:=by
     intro e he
     rw [qa,qa,qs] at he
     induction e using Sym2.ind with
     | h x y =>
       have hxR:x∈R:=he.1.2 x (by simp)
       have hyR:y∈R:=he.1.2 y (by simp)
       have hxb:bx x < (c:ℝ) / 8:=by
         by_contra hge
         push Not at hge
         exact he.2 ⟨x,qa.mpr ⟨hxR,hge⟩,by simp⟩
       have hyb:bx y < (c:ℝ) / 8:=by
         by_contra hge
         push Not at hge
         exact he.2 ⟨y,qa.mpr ⟨hyR,hge⟩,by simp⟩
       have hc_pos:(0:ℝ) < (c:ℝ):=by linarith [hc_range.1]
       let def_u:Fin n->ℝ:=fun u ↦
         (if G.Adj x u then 1 - z s(x,u) else 1)+(if G.Adj y u then 1 - z s(y,u) else 1)
       have hsum_def:∑ u∈C,def_u u=bx x+bx y:=by
         have h1:∀ w:Fin n,∑ u∈C,(if G.Adj w u then 1 - z s(w,u) else 1)=bx w:=by
           intro w
           rw [← sum_filter_add_sum_filter_not C (fun u ↦ G.Adj w u)]
           have hA:∑ u∈C.filter (fun u ↦ G.Adj w u),(if G.Adj w u then 1 - z s(w,u) else 1) =
               ((C.filter (fun u ↦ G.Adj w u)).card:ℝ) - ∑ u∈C.filter (fun u ↦ G.Adj w u),z s(w,u):=by
             rw [sum_congr rfl (fun u hu ↦ if_pos (qa.mp hu).2),sum_sub_distrib,sum_const,
               rg,mul_one]
           have hB:∑ u∈C.filter (fun u ↦ ¬ G.Adj w u),(if G.Adj w u then 1 - z s(w,u) else 1) =
               ((C.filter (fun u ↦ ¬ G.Adj w u)).card:ℝ):=by
             rw [sum_congr rfl (fun u hu ↦ if_neg (qa.mp hu).2),sum_const,rg,mul_one]
           have hpart:((C.filter (fun u ↦ G.Adj w u)).card:ℝ) +
               ((C.filter (fun u ↦ ¬ G.Adj w u)).card:ℝ)=(c:ℝ):=by
             have hnat:(C.filter (fun u ↦ G.Adj w u)).card +
                 (C.filter (fun u ↦ ¬ G.Adj w u)).card=c:=by
               simpa [c] using qy C (fun u ↦ G.Adj w u) (fun _ ↦ (1:ℕ))
             exact_mod_cast hnat
           dsimp [bx]; linarith
         dsimp [def_u]
         rw [rp,h1 x,h1 y]
       have hex_u:∃ u∈C,def_u u < 1 / 4:=by
         by_contra hall
         push Not at hall
         have hge:(c:ℝ)*(1 / 4)<=∑ u∈C,def_u u:=by
           calc
             (c:ℝ)*(1 / 4)=∑ _u∈C,(1 / 4:ℝ):=by simp [c]
             _<=∑ u∈C,def_u u:=sum_le_sum hall
         linarith
       obtain ⟨u,huC,hu_lt⟩:=hex_u
       have hxu:G.Adj x u:=by
         by_contra hna
         have h2:0<=(if G.Adj y u then 1 - z s(y,u) else 1):=by
           split_ifs with h
           · linarith [hz_edge y u h]
           · norm_num
         dsimp [def_u] at hu_lt
         simp [hna] at hu_lt
         linarith
       have hyu:G.Adj y u:=by
         by_contra hna
         have h1:0<=(if G.Adj x u then 1 - z s(x,u) else 1):=by
           rw [if_pos hxu]
           linarith [hz_edge x u hxu]
         dsimp [def_u] at hu_lt
         simp [hna] at hu_lt
         linarith
       dsimp [def_u] at hu_lt
       simp only [hxu,hyu,↓reduceIte] at hu_lt
       have htri_xyu:z s(x,y)+z s(x,u)+z s(y,u)<=1 :=
         hz_tri_of_feas hL4 hz he.1.1 hxu hyu
       linarith
   have hsum_good:(ER_good.card:ℝ)*(3 / 4)<=Nout:=by
     have hsub:ER_good ⊆ G.edgeFinset.filter (fun e ↦ ¬ ∀ x∈e,x∈C):=by
       intro e he
       have heR:=(qj _ _) he
       rw [qa] at heR ⊢
       refine ⟨heR.1,?_⟩
       intro hsub
       induction e using Sym2.ind with
       | h a _ => exact (qk.mp (heR.2 a (by simp))).2 (hsub a (by simp))
     calc
       (ER_good.card:ℝ)*(3 / 4)=∑ _e∈ER_good,(3 / 4:ℝ):=by simp
       _<=∑ e∈ER_good,max 0 (-z e):=sum_le_sum (fun e he ↦ le_trans (hneg_good e he).le (re 0 _))
       _<=Nout:=Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ le_max_left 0 _)
   linarith
 have hER_split:(ER.card:ℝ)=(ER_bad.card:ℝ)+(ER_good.card:ℝ):=by
   have hnat:ER_bad.card+ER_good.card=ER.card:=by
     simpa [ER_bad,ER_good] using qy ER (fun e ↦ ∃ x∈Rbad,x∈e) (fun _ ↦ (1:ℕ))
   exact_mod_cast hnat.symm
 have hbudget:((c*(n - c) - ECR.card:ℕ):ℝ)+(ER.card:ℝ)<=33*B+2*ϱ:=by linarith
 have hB_total:33*B+2*ϱ<=ε*(n:ℝ) ^ 2:=by
   have h1:33*B+2*ϱ ≤
       33*(ξ+1 / (2*((L:ℝ) - 1)))*(n:ℝ) ^ 2+99*(n:ℝ) +
       (33*(7+A₀)+2)*ϱ:=by
     have:=qf hNout_le hA₀
     linarith
   have h2:33*(ξ+1 / (2*((L:ℝ) - 1)))*(n:ℝ) ^ 2<=(ε / 4)*(n:ℝ) ^ 2 :=
     qg hL_bound.le (sq_nonneg _)
   have h3:99*(n:ℝ)<=(ε / 4)*(n:ℝ) ^ 2:=by
     have hle:Nat.ceil (800 / ε)+1<=n :=
       le_trans (le_max_left _ _) (le_trans (re _ _) (le_trans (re _ _) hn))
     have hleR:(Nat.ceil (800 / ε):ℝ)+1<=(n:ℝ):=by exact_mod_cast hle
     have h800:800 / ε<=(n:ℝ):=by linarith [Nat.le_ceil (800 / ε)]
     have hεn:800<=ε*(n:ℝ):=by
       have:=qf h800 hε0.le
       rwa [mul_div_cancel₀ _ (ne_of_gt hε0)] at this
     have hmul:=qg hεn hnR_pos.le
     linarith
   have h4:(33*(7+A₀)+2)*ϱ<=(ε / 4)*(n:ℝ) ^ 2:=by
     have hden_pos:(0:ℝ) < 4*(33*(7+A₀)+2)+1:=by positivity
     have hγ_mul:(33*(7+A₀)+2)*γ<=ε / 4:=by
       have:=qf hγ_lin (show 0<=33*(7+A₀)+2 by positivity)
       have hfrac:(33*(7+A₀)+2)*(ε / (4*(33*(7+A₀)+2)+1))<=ε / 4:=by
         rw [mul_div_assoc',div_le_div_iff₀ hden_pos (by norm_num)]
         have h1:(33*(7+A₀)+2)*ε*4<=(33*(7+A₀)+2)*ε*4+ε:=by linarith
         linarith
       linarith
     calc
       (33*(7+A₀)+2)*ϱ<=(33*(7+A₀)+2)*(γ*(n:ℝ) ^ 2) :=
         qf hϱ_le (by positivity)
       _=((33*(7+A₀)+2)*γ)*(n:ℝ) ^ 2:=by ring
       _<=(ε / 4)*(n:ℝ) ^ 2:=qg hγ_mul (sq_nonneg _)
   linarith
 refine ⟨C,hCcl,hc_dist,by linarith⟩
lemma degenerate_edge_coloring {n d Δ k:ℕ} {G:SimpleGraph (Fin n)} [DecidableRel G.Adj]
   (hΔk:Δ+d<=k) (hk:1<=k) :
   ∀ m:ℕ,∀ R:Finset (Fin n),R.card=m →
     (∀ v∈R,(R.filter (fun w ↦ G.Adj v w)).card<=Δ) →
     (∀ S ⊆ R,S.Nonempty->∃ v∈S,(S.filter (fun w ↦ G.Adj v w)).card<=d) →
     ∃ col:Sym2 (Fin n)->Fin k,
       ∀ u∈R,∀ v∈R,∀ w∈R,v ≠ w->G.Adj u v->G.Adj u w →
         col s(u,v) ≠ col s(u,w):=by
 intro m
 induction m with
 | zero =>
   intro R hR _ _
   have hRe:R=∅:=card_eq_zero.mp hR
   subst hRe
   exact ⟨fun _ ↦ ⟨0,hk⟩,by simp⟩
 | succ m ih =>
   intro R hR hΔ hdeg
   have hne:R.Nonempty:=card_pos.mp (by omega)
   obtain ⟨v,hvR,hvdeg⟩:=hdeg R Subset.rfl hne
   let R':=R.erase v
   have hR'card:R'.card=m:=by rw [rd hvR,hR]; omega
   have hR'Δ:∀ u∈R',(R'.filter (fun w ↦ G.Adj u w)).card<=Δ:=by
     intro u hu
     exact le_trans (qi (filter_subset_filter _ (rn _ _))) (hΔ u (rn _ _ hu))
   have hR'deg:∀ S ⊆ R',S.Nonempty->∃ u∈S,(S.filter (fun w ↦ G.Adj u w)).card<=d :=
     fun S hS ↦ hdeg S (hS.trans (rn _ _))
   obtain ⟨col₀,hcol₀⟩:=ih R' hR'card hR'Δ hR'deg
   let Nv:=R'.filter (fun w ↦ G.Adj v w)
   have hNv_card:Nv.card<=d:=by
     have hsub:Nv ⊆ R.filter (fun w ↦ G.Adj v w):=filter_subset_filter _ (rn _ _)
     exact le_trans (qi hsub) hvdeg
   have hgreedy:∀ t:ℕ,∀ A:Finset (Fin n),A ⊆ Nv->A.card=t →
       ∃ col:Sym2 (Fin n)->Fin k,
         (∀ u∈R',∀ w∈R',col s(u,w)=col₀ s(u,w)) ∧
         (∀ a∈A,∀ b∈A,a ≠ b->col s(v,a) ≠ col s(v,b)) ∧
         (∀ a∈A,∀ w∈R',G.Adj a w->col s(v,a) ≠ col s(a,w)):=by
     intro t
     induction t with
     | zero =>
       intro A _ hA
       have hAe:A=∅:=card_eq_zero.mp hA
       subst hAe
       exact ⟨col₀,fun _ _ _ _ ↦ rfl,by simp,by simp⟩
     | succ t iht =>
       intro A hAsub hAc
       obtain ⟨a,haA⟩:=card_pos.mp (by omega:0 < A.card)
       let A':=A.erase a
       have hA'card:A'.card=t:=by rw [rd haA,hAc]; omega
       obtain ⟨col₁,hcol₁_R',hcol₁_A',hcol₁_cross⟩:=iht A' ((rn _ _).trans hAsub) hA'card
       have haR':a∈R':=(qa.mp (hAsub haA)).1
       have hva:G.Adj v a:=(qa.mp (hAsub haA)).2
       have hused_A':(A'.image (fun b ↦ col₁ s(v,b))).card<=t :=
         le_trans rl (by omega)
       have hused_a:((R'.filter (fun w ↦ G.Adj a w)).image (fun w ↦ col₁ s(a,w))).card<=Δ - 1:=by
         have hv_mem:v∈R.filter (fun w ↦ G.Adj a w):=qa.mpr ⟨hvR,hva.symm⟩
         have hsub:R'.filter (fun w ↦ G.Adj a w) ⊆ (R.filter (fun w ↦ G.Adj a w)).erase v:=by
           intro w hw
           rw [qa,ql] at hw
           exact ql.mpr ⟨hw.1.1,qa.mpr ⟨hw.1.2,hw.2⟩⟩
         have hle1:(R'.filter (fun w ↦ G.Adj a w)).card<=(R.filter (fun w ↦ G.Adj a w)).card - 1:=by
           rw [← rd hv_mem]
           exact qi hsub
         have hle2:=hΔ a (rn _ _ haR')
         exact le_trans rl (by omega)
       let forb:Finset (Fin k) :=
         A'.image (fun b ↦ col₁ s(v,b)) ∪ (R'.filter (fun w ↦ G.Adj a w)).image (fun w ↦ col₁ s(a,w))
       have hforb_lt:forb.card < k:=by
         have ht_le:t+1<=d:=by
           have:=qi hAsub
           omega
         have h1:=rh (A'.image (fun b ↦ col₁ s(v,b)))
           ((R'.filter (fun w ↦ G.Adj a w)).image (fun w ↦ col₁ s(a,w)))
         dsimp [forb]
         omega
       obtain ⟨c,_,hc_not⟩:∃ c∈(qc:Finset (Fin k)),c ∉ forb:=by
         by_contra hall
         push Not at hall
         have hsub:(qc:Finset (Fin k)) ⊆ forb:=fun x hx ↦ hall x hx
         have hle:=qi hsub
         simp at hle
         omega
       let col₂:Sym2 (Fin n)->Fin k:=fun e ↦ if e=s(v,a) then c else col₁ e
       refine ⟨col₂,?_,?_,?_⟩
       · intro u hu w hw
         have hne:s(u,w) ≠ s(v,a):=by
           intro hEq
           rcases qt.mp hEq with ⟨h1,_⟩ | ⟨_,h2⟩
           · exact (ql.mp hu).1 h1
           · exact (ql.mp hw).1 h2
         simp [col₂,hne,hcol₁_R' u hu w hw]
       · intro b₁ hb₁ b₂ hb₂ hne
         by_cases h1:b₁=a
         · subst h1
           have hb₂':b₂∈A':=ql.mpr ⟨hne.symm,hb₂⟩
           have hne_e:s(v,b₂) ≠ s(v,b₁):=fun h ↦ by
             rcases qt.mp h with ⟨_,h'⟩ | ⟨h',_⟩
             · exact hne h'.symm
             · exact hva.ne h'
           simp only [col₂,↓reduceIte,hne_e]
           intro heq
           exact hc_not (q8 _ (qh.mpr ⟨b₂,hb₂',heq.symm⟩))
         · by_cases h2:b₂=a
           · subst h2
             have hb₁':b₁∈A':=ql.mpr ⟨h1,hb₁⟩
             have hne_e:s(v,b₁) ≠ s(v,b₂):=fun h ↦ by
               rcases qt.mp h with ⟨_,h'⟩ | ⟨h',_⟩
               · exact hne h'
               · exact hva.ne h'
             simp only [col₂,↓reduceIte,hne_e]
             intro heq
             exact hc_not (q8 _ (qh.mpr ⟨b₁,hb₁',heq⟩))
           · have hb₁':b₁∈A':=ql.mpr ⟨h1,hb₁⟩
             have hb₂':b₂∈A':=ql.mpr ⟨h2,hb₂⟩
             have hne1:s(v,b₁) ≠ s(v,a):=fun h ↦ by
               rcases qt.mp h with ⟨_,h'⟩ | ⟨h',_⟩
               · exact h1 h'
               · exact hva.ne h'
             have hne2:s(v,b₂) ≠ s(v,a):=fun h ↦ by
               rcases qt.mp h with ⟨_,h'⟩ | ⟨h',_⟩
               · exact h2 h'
               · exact hva.ne h'
             simp only [col₂,hne1,hne2,↓reduceIte]
             exact hcol₁_A' b₁ hb₁' b₂ hb₂' hne
       · intro b hb w hw hbw
         have hne_bw:s(b,w) ≠ s(v,a):=fun h ↦ by
           have hbR':b∈R':=(qa.mp (hAsub hb)).1
           rcases qt.mp h with ⟨h1,_⟩ | ⟨_,h2⟩
           · exact (ql.mp hbR').1 h1
           · exact (ql.mp hw).1 h2
         by_cases hba:b=a
         · subst hba
           simp only [col₂,↓reduceIte,hne_bw]
           intro heq
           exact hc_not (q9 _ (qh.mpr ⟨w,qa.mpr ⟨hw,hbw⟩,heq.symm⟩))
         · have hb':b∈A':=ql.mpr ⟨hba,hb⟩
           have hne_vb:s(v,b) ≠ s(v,a):=fun h ↦ by
             rcases qt.mp h with ⟨_,h'⟩ | ⟨h',_⟩
             · exact hba h'
             · exact hva.ne h'
           simp only [col₂,hne_vb,hne_bw,↓reduceIte]
           exact hcol₁_cross b hb' w hw hbw
   obtain ⟨col,hcol_R',hcol_A,hcol_cross⟩:=hgreedy Nv.card Nv Subset.rfl rfl
   refine ⟨col,?_⟩
   intro u hu x hx y hy hxy hux huy
   by_cases huv:u=v
   · subst huv
     have hxN:x∈Nv:=qa.mpr ⟨ql.mpr ⟨hux.ne.symm,hx⟩,hux⟩
     have hyN:y∈Nv:=qa.mpr ⟨ql.mpr ⟨huy.ne.symm,hy⟩,huy⟩
     exact hcol_A x hxN y hyN hxy
   · have huR':u∈R':=ql.mpr ⟨huv,hu⟩
     by_cases hxv:x=v
     · subst hxv
       have huN:u∈Nv:=qa.mpr ⟨huR',hux.symm⟩
       have hyR':y∈R':=ql.mpr ⟨hxy.symm,hy⟩
       rw [qo]
       exact hcol_cross u huN y hyR' huy
     · by_cases hyv:y=v
       · subst hyv
         have huN:u∈Nv:=qa.mpr ⟨huR',huy.symm⟩
         have hxR':x∈R':=ql.mpr ⟨hxv,hx⟩
         rw [qo (a:=u) (b:=y)]
         exact (hcol_cross u huN x hxR' hux).symm
       · have hxR':x∈R':=ql.mpr ⟨hxv,hx⟩
         have hyR':y∈R':=ql.mpr ⟨hyv,hy⟩
         rw [hcol_R' u huR' x hxR',hcol_R' u huR' y hyR']
         exact hcol₀ u huR' x hxR' y hyR' hxy hux huy
lemma matching_swap_step {n:ℕ} :
   ∀ s:ℕ,∀ M₁ M₂:Finset (Sym2 (Fin n)),
     M₁.card+M₂.card=s →
     (∀ e∈M₁,¬ e.IsDiag)->(∀ e∈M₂,¬ e.IsDiag) →
     Disjoint M₁ M₂ →
     (∀ e₁∈M₁,∀ e₂∈M₁,e₁ ≠ e₂->∀ x,x∈e₁->x ∉ e₂) →
     (∀ e₁∈M₂,∀ e₂∈M₂,e₁ ≠ e₂->∀ x,x∈e₁->x ∉ e₂) →
     M₂.card < M₁.card →
     ∃ M₁' M₂':Finset (Sym2 (Fin n)),
       M₁' ∪ M₂'=M₁ ∪ M₂ ∧ Disjoint M₁' M₂' ∧
       M₁'.card=M₁.card - 1 ∧ M₂'.card=M₂.card+1 ∧
       (∀ e₁∈M₁',∀ e₂∈M₁',e₁ ≠ e₂->∀ x,x∈e₁->x ∉ e₂) ∧
       (∀ e₁∈M₂',∀ e₂∈M₂',e₁ ≠ e₂->∀ x,x∈e₁->x ∉ e₂):=by
 intro s
 induction s using Nat.strong_induction_on with
 | h s ih =>
   intro M₁ M₂ hs hnd1 hnd2 hdisj hm1 hm2 hlt
   let V1:Finset (Fin n):=(qc:Finset (Fin n)).filter (fun x ↦ ∃ e∈M₁,x∈e)
   let V2:Finset (Fin n):=(qc:Finset (Fin n)).filter (fun x ↦ ∃ e∈M₂,x∈e)
   have hVcard:∀ M:Finset (Sym2 (Fin n)),(∀ e∈M,¬ e.IsDiag) →
       (∀ e₁∈M,∀ e₂∈M,e₁ ≠ e₂->∀ x,x∈e₁->x ∉ e₂) →
       ((qc:Finset (Fin n)).filter (fun x ↦ ∃ e∈M,x∈e)).card=2*M.card:=by
     intro M hnd hm
     have hbi:(qc:Finset (Fin n)).filter (fun x ↦ ∃ e∈M,x∈e) =
         M.biUnion Sym2.toFinset:=by
       ext x
       simp only [qa,mem_univ,true_and,qr,qd]
     rw [hbi,card_biUnion]
     · have h2:∀ e∈M,e.toFinset.card=2:=by
         intro e he
         induction e using Sym2.ind with
         | h a b =>
           have hab:a ≠ b:=fun h ↦ hnd s(a,b) he (by subst h; simp)
           rw [qw,card_pair hab]
       rw [sum_congr rfl h2,sum_const,smul_eq_mul,mul_comm]
     · intro e₁ he₁ e₂ he₂ hne
       change Disjoint e₁.toFinset e₂.toFinset
       rw [qb]
       intro x hx₁ hx₂
       exact hm e₁ he₁ e₂ he₂ hne x (qd.mp hx₁) (qd.mp hx₂)
   have hV2_lt_V1:V2.card < V1.card:=by
     rw [hVcard M₁ hnd1 hm1,hVcard M₂ hnd2 hm2]
     omega
   obtain ⟨v₀,hv₀1,hv₀2⟩:∃ v₀∈V1,v₀ ∉ V2:=by
     by_contra hall
     push Not at hall
     exact (qi hall).not_gt hV2_lt_V1
   let H:SimpleGraph (Fin n) :=
     SimpleGraph.fromRel (fun a b ↦ s(a,b)∈M₁ ∪ M₂)
   have hH_adj:∀ a b:Fin n,H.Adj a b ↔ a ≠ b ∧ s(a,b)∈M₁ ∪ M₂:=by
     intro a b
     simp only [H,SimpleGraph.fromRel_adj]
     constructor
     · rintro ⟨hab,h | h⟩
       · exact ⟨hab,h⟩
       · exact ⟨hab,by rwa [qo]⟩
     · rintro ⟨hab,h⟩
       exact ⟨hab,Or.inl h⟩
   let K:Finset (Fin n):=(qc:Finset (Fin n)).filter (fun x ↦ H.Reachable v₀ x)
   let P1:Finset (Sym2 (Fin n)):=M₁.filter (fun e ↦ ∀ x∈e,x∈K)
   let P2:Finset (Sym2 (Fin n)):=M₂.filter (fun e ↦ ∀ x∈e,x∈K)
   have hK_closed:∀ e∈M₁ ∪ M₂,(∃ x∈e,x∈K)->∀ y∈e,y∈K:=by
     intro e he ⟨x,hxe,hxK⟩ y hye
     rw [qa] at hxK ⊢
     refine ⟨mem_univ y,?_⟩
     by_cases hxy:x=y
     · subst hxy; exact hxK.2
     · have he_eq:e=s(x,y):=(qx hxy).mp ⟨hxe,hye⟩
       have hadj:H.Adj x y:=(hH_adj x y).mpr ⟨hxy,he_eq ▸ he⟩
       exact hxK.2.trans hadj.reachable
   have hK_conn_edges:K.card<=P1.card+P2.card+1:=by
     have hgrow:∀ t:ℕ,t<=K.card->1<=t →
         ∃ A ⊆ K,A.card=t ∧ A.card<=((P1 ∪ P2).filter (fun e ↦ ∀ x∈e,x∈A)).card+1:=by
       intro t
       induction t with
       | zero => intro _ h; omega
       | succ t iht =>
         intro htK _
         by_cases ht0:t=0
         · subst ht0
           refine ⟨{v₀},?_,card_singleton v₀,by rw [card_singleton]; omega⟩
           intro x hx
           rw [ro.mp hx,qa]
           exact ⟨mem_univ _,SimpleGraph.Reachable.refl v₀⟩
         · obtain ⟨A,hAK,hAc,hAedges⟩:=iht (by omega) (by omega)
           have hKA_ne:(K \ A).Nonempty:=by
             have hcard:(K \ A).card=K.card - A.card:=rc hAK
             exact card_pos.mp (by omega)
           obtain ⟨z,hzKA⟩:=hKA_ne
           have hzK:z∈K:=(qk.mp hzKA).1
           have hzA:z ∉ A:=(qk.mp hzKA).2
           have hv₀A:v₀∈A ∨ v₀ ∉ A:=em _
           have hbridge:∃ a∈A,∃ b∈K \ A,H.Adj a b:=by
             obtain ⟨a₀,ha₀⟩:=card_pos.mp (by omega:0 < A.card)
             have hreach:H.Reachable a₀ z :=
               ((qa.mp (hAK ha₀)).2).symm.trans (qa.mp hzK).2
             obtain ⟨w⟩:=hreach
             have hwalk:∀ {u v:Fin n} (p:H.Walk u v),u∈A->v ∉ A →
                 ∃ a∈A,∃ b ∉ A,H.Adj a b:=by
               intro u v p
               induction p with
               | nil => intro hu hv; exact absurd hu hv
               | @cons x y z hxy p' ihp =>
                 intro hxA hzA'
                 by_cases hyA:y∈A
                 · exact ihp hyA hzA'
                 · exact ⟨x,hxA,y,hyA,hxy⟩
             obtain ⟨a,haA,b,hbA,hab⟩:=hwalk w ha₀ hzA
             have hbK:b∈K:=qa.mpr ⟨mem_univ b,(qa.mp (hAK haA)).2.trans hab.reachable⟩
             exact ⟨a,haA,b,qk.mpr ⟨hbK,hbA⟩,hab⟩
           obtain ⟨a,haA,b,hbKA,hab⟩:=hbridge
           have hbK:b∈K:=(qk.mp hbKA).1
           have hbA:b ∉ A:=(qk.mp hbKA).2
           let A':=insert b A
           have hA'K:A' ⊆ K:=insert_subset hbK hAK
           have hA'c:A'.card=t+1:=by rw [card_insert_of_notMem hbA,hAc]
           have hab_mem:s(a,b)∈(P1 ∪ P2).filter (fun e ↦ ∀ x∈e,x∈A'):=by
             rw [qa]
             refine ⟨?_,fun x hx ↦ ?_⟩
             · have h1:=(hH_adj a b).mp hab
               rcases qm.mp h1.2 with hM1 | hM2
               · exact q8 _ (qa.mpr ⟨hM1,fun x hx ↦ by
                   rcases qe.mp hx with rfl | rfl
                   · exact hAK haA
                   · exact hbK⟩)
               · exact q9 _ (qa.mpr ⟨hM2,fun x hx ↦ by
                   rcases qe.mp hx with rfl | rfl
                   · exact hAK haA
                   · exact hbK⟩)
             · rcases qe.mp hx with rfl | rfl
               · exact mem_insert_of_mem haA
               · exact mem_insert_self x A
           have hab_not:s(a,b) ∉ (P1 ∪ P2).filter (fun e ↦ ∀ x∈e,x∈A):=by
             intro hmem
             exact hbA ((qa.mp hmem).2 b (by simp))
           have hsub_e:insert s(a,b) ((P1 ∪ P2).filter (fun e ↦ ∀ x∈e,x∈A)) ⊆
               (P1 ∪ P2).filter (fun e ↦ ∀ x∈e,x∈A'):=by
             intro e he
             rcases qp.mp he with rfl | heA
             · exact hab_mem
             · rw [qa] at heA ⊢
               exact ⟨heA.1,fun x hx ↦ mem_insert_of_mem (heA.2 x hx)⟩
           have hcard_e:=qi hsub_e
           rw [card_insert_of_notMem hab_not] at hcard_e
           refine ⟨A',hA'K,hA'c,by omega⟩
     have hK_pos:1<=K.card:=card_pos.mpr ⟨v₀,qa.mpr ⟨mem_univ _,SimpleGraph.Reachable.refl v₀⟩⟩
     obtain ⟨A,hAK,hAc,hAe⟩:=hgrow K.card le_rfl hK_pos
     have hAK_eq:A=K:=Finset.eq_of_subset_of_card_le hAK (by omega)
     subst hAK_eq
     have hfilt_eq:(P1 ∪ P2).filter (fun e ↦ ∀ x∈e,x∈K)=P1 ∪ P2:=by
       ext e; simp only [qa,and_iff_left_iff_imp]
       intro he
       rcases qm.mp he with h | h <;> exact (qa.mp h).2
     rw [hfilt_eq,card_union_of_disjoint (hdisj.mono (qj _ _) (qj _ _))] at hAe
     exact hAe
   have hP1_bound:2*P1.card<=K.card:=by
     have hsub:(qc:Finset (Fin n)).filter (fun x ↦ ∃ e∈P1,x∈e) ⊆ K:=by
       intro x hx
       rcases (qa.mp hx).2 with ⟨e,he,hxe⟩
       exact (qa.mp he).2 x hxe
     have hle:=qi hsub
     rw [hVcard P1 (fun e he ↦ hnd1 e (qj _ _ he))
       (fun e₁ he₁ e₂ he₂ ↦ hm1 e₁ (qj _ _ he₁) e₂ (qj _ _ he₂))] at hle
     exact hle
   have hP2_bound:2*P2.card+1<=K.card:=by
     have hv₀K:v₀∈K:=qa.mpr ⟨mem_univ _,SimpleGraph.Reachable.refl v₀⟩
     have hsub:(qc:Finset (Fin n)).filter (fun x ↦ ∃ e∈P2,x∈e) ⊆ K.erase v₀:=by
       intro x hx
       rcases (qa.mp hx).2 with ⟨e,he,hxe⟩
       refine ql.mpr ⟨?_,(qa.mp he).2 x hxe⟩
       intro hxv
       subst hxv
       exact hv₀2 (qa.mpr ⟨mem_univ _,e,qj _ _ he,hxe⟩)
     have hle:=qi hsub
     rw [hVcard P2 (fun e he ↦ hnd2 e (qj _ _ he))
       (fun e₁ he₁ e₂ he₂ ↦ hm2 e₁ (qj _ _ he₁) e₂ (qj _ _ he₂)),
       rd hv₀K] at hle
     have hKpos:1<=K.card:=card_pos.mpr ⟨v₀,hv₀K⟩
     omega
   have hP1_pos:1<=P1.card:=by
     rcases (qa.mp hv₀1).2 with ⟨e₀,he₀,hv₀e⟩
     have hv₀K:v₀∈K:=qa.mpr ⟨mem_univ _,SimpleGraph.Reachable.refl v₀⟩
     have he₀P:e₀∈P1:=qa.mpr ⟨he₀,hK_closed e₀ (q8 _ he₀) ⟨v₀,hv₀e,hv₀K⟩⟩
     exact card_pos.mpr ⟨e₀,he₀P⟩
   have hP1_le:P1.card<=P2.card+1:=by omega
   have hP2_le:P2.card<=P1.card:=by omega
   by_cases hodd:P1.card=P2.card+1
   ·
     let M₁':=(M₁ \ P1) ∪ P2
     let M₂':=(M₂ \ P2) ∪ P1
     have hP1sub:P1 ⊆ M₁:=qj _ _
     have hP2sub:P2 ⊆ M₂:=qj _ _
     have hd_1_2:Disjoint (M₁ \ P1) P2:=hdisj.mono rb hP2sub
     have hd_2_1:Disjoint (M₂ \ P2) P1:=hdisj.symm.mono rb hP1sub
     have hno_cross:∀ e∈(M₁ \ P1) ∪ (M₂ \ P2),∀ x∈e,x ∉ K:=by
       intro e he x hxe hxK
       have heM:e∈M₁ ∪ M₂:=by
         rcases qm.mp he with h | h
         · exact q8 _ (rb h)
         · exact q9 _ (rb h)
       have hallK:=hK_closed e heM ⟨x,hxe,hxK⟩
       rcases qm.mp he with h | h
       · exact (qk.mp h).2 (qa.mpr ⟨(qk.mp h).1,hallK⟩)
       · exact (qk.mp h).2 (qa.mpr ⟨(qk.mp h).1,hallK⟩)
     refine ⟨M₁',M₂',?_,?_,?_,?_,?_,?_⟩
     · ext e
       simp only [M₁',M₂',qm,qk]
       by_cases h1:e∈P1 <;> by_cases h2:e∈P2
       · exact absurd (hP2sub h2) (qb.mp hdisj (hP1sub h1))
       · simp [h1,h2,hP1sub h1]
       · simp [h1,h2,hP2sub h2]
       · simp [h1,h2]
     · rw [qb]
       intro e he1 he2
       rcases qm.mp he1 with h1 | h1 <;> rcases qm.mp he2 with h2 | h2
       · exact qb.mp hdisj (rb h1) (rb h2)
       · exact (qk.mp h1).2 h2
       · exact (qk.mp h2).2 h1
       · exact qb.mp hdisj (hP1sub h2) (hP2sub h1)
     · rw [card_union_of_disjoint hd_1_2,rc hP1sub]
       have:P1.card<=M₁.card:=qi hP1sub
       omega
     · rw [card_union_of_disjoint hd_2_1,rc hP2sub]
       have:P2.card<=M₂.card:=qi hP2sub
       omega
     · intro e₁ he₁ e₂ he₂ hne x hx₁ hx₂
       rcases qm.mp he₁ with h1 | h1 <;> rcases qm.mp he₂ with h2 | h2
       · exact hm1 e₁ (rb h1) e₂ (rb h2) hne x hx₁ hx₂
       · exact hno_cross e₁ (q8 _ h1) x hx₁ ((qa.mp h2).2 x hx₂)
       · exact hno_cross e₂ (q8 _ h2) x hx₂ ((qa.mp h1).2 x hx₁)
       · exact hm2 e₁ (hP2sub h1) e₂ (hP2sub h2) hne x hx₁ hx₂
     · intro e₁ he₁ e₂ he₂ hne x hx₁ hx₂
       rcases qm.mp he₁ with h1 | h1 <;> rcases qm.mp he₂ with h2 | h2
       · exact hm2 e₁ (rb h1) e₂ (rb h2) hne x hx₁ hx₂
       · exact hno_cross e₁ (q9 _ h1) x hx₁ ((qa.mp h2).2 x hx₂)
       · exact hno_cross e₂ (q9 _ h2) x hx₂ ((qa.mp h1).2 x hx₁)
       · exact hm1 e₁ (hP1sub h1) e₂ (hP1sub h2) hne x hx₁ hx₂
   ·
     have heven:P1.card=P2.card:=by omega
     have hP1sub:P1 ⊆ M₁:=qj _ _
     have hP2sub:P2 ⊆ M₂:=qj _ _
     have hs':(M₁ \ P1).card+(M₂ \ P2).card < s:=by
       rw [rc hP1sub,rc hP2sub]
       have:P1.card<=M₁.card:=qi hP1sub
       have:P2.card<=M₂.card:=qi hP2sub
       omega
     have hlt':(M₂ \ P2).card < (M₁ \ P1).card:=by
       rw [rc hP1sub,rc hP2sub]
       have:P1.card<=M₁.card:=qi hP1sub
       have:P2.card<=M₂.card:=qi hP2sub
       omega
     obtain ⟨Q1,Q2,hQunion,hQdisj,hQ1c,hQ2c,hQ1m,hQ2m⟩ :=
       ih ((M₁ \ P1).card+(M₂ \ P2).card) hs' (M₁ \ P1) (M₂ \ P2) rfl
         (fun e he ↦ hnd1 e (rb he)) (fun e he ↦ hnd2 e (rb he))
         (hdisj.mono rb rb)
         (fun e₁ he₁ e₂ he₂ ↦ hm1 e₁ (rb he₁) e₂ (rb he₂))
         (fun e₁ he₁ e₂ he₂ ↦ hm2 e₁ (rb he₁) e₂ (rb he₂))
         hlt'
     have hno_cross:∀ e∈Q1 ∪ Q2,∀ x∈e,x ∉ K:=by
       intro e he x hxe hxK
       rw [hQunion] at he
       have heM:e∈M₁ ∪ M₂:=by
         rcases qm.mp he with h | h
         · exact q8 _ (rb h)
         · exact q9 _ (rb h)
       have hallK:=hK_closed e heM ⟨x,hxe,hxK⟩
       rcases qm.mp he with h | h
       · exact (qk.mp h).2 (qa.mpr ⟨(qk.mp h).1,hallK⟩)
       · exact (qk.mp h).2 (qa.mpr ⟨(qk.mp h).1,hallK⟩)
     have hdQ1P1:Disjoint Q1 P1:=by
       rw [qb]
       intro e heQ heP
       have:e∈(M₁ \ P1) ∪ (M₂ \ P2):=by rw [← hQunion]; exact q8 _ heQ
       rcases qm.mp this with h | h
       · exact (qk.mp h).2 heP
       · exact qb.mp hdisj (hP1sub heP) (rb h)
     have hdQ2P2:Disjoint Q2 P2:=by
       rw [qb]
       intro e heQ heP
       have:e∈(M₁ \ P1) ∪ (M₂ \ P2):=by rw [← hQunion]; exact q9 _ heQ
       rcases qm.mp this with h | h
       · exact qb.mp hdisj (rb h) (hP2sub heP)
       · exact (qk.mp h).2 heP
     refine ⟨Q1 ∪ P1,Q2 ∪ P2,?_,?_,?_,?_,?_,?_⟩
     · ext e
       have hmemQ:e∈Q1 ∪ Q2 ↔ e∈(M₁ \ P1) ∪ (M₂ \ P2):=by rw [hQunion]
       simp only [qm] at hmemQ ⊢
       by_cases h1:e∈P1 <;> by_cases h2:e∈P2
       · exact absurd (hP2sub h2) (qb.mp hdisj (hP1sub h1))
       · simp [h1,h2,hP1sub h1]
       · simp [h1,h2,hP2sub h2]
       · constructor
         · rintro ((h | h) | (h | h))
           · have:=hmemQ.mp (Or.inl h)
             rcases this with hm | hm
             · exact Or.inl (rb hm)
             · exact Or.inr (rb hm)
           · exact absurd h h1
           · have:=hmemQ.mp (Or.inr h)
             rcases this with hm | hm
             · exact Or.inl (rb hm)
             · exact Or.inr (rb hm)
           · exact absurd h h2
         · rintro (hm | hm)
           · rcases hmemQ.mpr (Or.inl (qk.mpr ⟨hm,h1⟩)) with h | h
             · exact Or.inl (Or.inl h)
             · exact Or.inr (Or.inl h)
           · rcases hmemQ.mpr (Or.inr (qk.mpr ⟨hm,h2⟩)) with h | h
             · exact Or.inl (Or.inl h)
             · exact Or.inr (Or.inl h)
     · rw [qb]
       intro e he1 he2
       rcases qm.mp he1 with h1 | h1 <;> rcases qm.mp he2 with h2 | h2
       · exact qb.mp hQdisj h1 h2
       · have:e∈(M₁ \ P1) ∪ (M₂ \ P2):=by rw [← hQunion]; exact q8 _ h1
         rcases qm.mp this with h | h
         · exact qb.mp hdisj (rb h) (hP2sub h2)
         · exact (qk.mp h).2 h2
       · have:e∈(M₁ \ P1) ∪ (M₂ \ P2):=by rw [← hQunion]; exact q9 _ h2
         rcases qm.mp this with h | h
         · exact (qk.mp h).2 h1
         · exact qb.mp hdisj (hP1sub h1) (rb h)
       · exact qb.mp hdisj (hP1sub h1) (hP2sub h2)
     · rw [card_union_of_disjoint hdQ1P1,hQ1c,rc hP1sub]
       have hltP:P1.card < M₁.card:=by
         rw [rc hP1sub] at hlt'
         omega
       omega
     · rw [card_union_of_disjoint hdQ2P2,hQ2c,rc hP2sub]
       have:P2.card<=M₂.card:=qi hP2sub
       omega
     · intro e₁ he₁ e₂ he₂ hne x hx₁ hx₂
       rcases qm.mp he₁ with h1 | h1 <;> rcases qm.mp he₂ with h2 | h2
       · exact hQ1m e₁ h1 e₂ h2 hne x hx₁ hx₂
       · exact hno_cross e₁ (q8 _ h1) x hx₁ ((qa.mp h2).2 x hx₂)
       · exact hno_cross e₂ (q8 _ h2) x hx₂ ((qa.mp h1).2 x hx₁)
       · exact hm1 e₁ (hP1sub h1) e₂ (hP1sub h2) hne x hx₁ hx₂
     · intro e₁ he₁ e₂ he₂ hne x hx₁ hx₂
       rcases qm.mp he₁ with h1 | h1 <;> rcases qm.mp he₂ with h2 | h2
       · exact hQ2m e₁ h1 e₂ h2 hne x hx₁ hx₂
       · exact hno_cross e₁ (q9 _ h1) x hx₁ ((qa.mp h2).2 x hx₂)
       · exact hno_cross e₂ (q9 _ h2) x hx₂ ((qa.mp h1).2 x hx₁)
       · exact hm2 e₁ (hP2sub h1) e₂ (hP2sub h2) hne x hx₁ hx₂
lemma balanced_edge_coloring {n k:ℕ} (hk:1<=k) (E:Finset (Sym2 (Fin n)))
   (hnd:∀ e∈E,¬ e.IsDiag)
   (col₀:Sym2 (Fin n)->Fin k)
   (hcol₀:∀ e₁∈E,∀ e₂∈E,e₁ ≠ e₂->col₀ e₁=col₀ e₂->∀ x,x∈e₁->x ∉ e₂) :
   ∃ col:Sym2 (Fin n)->Fin k,
     (∀ e₁∈E,∀ e₂∈E,e₁ ≠ e₂->col e₁=col e₂->∀ x,x∈e₁->x ∉ e₂) ∧
     ∀ c:Fin k,(E.filter (fun e ↦ col e=c)).card<=E.card / k+1:=by
 let proper:Finset (E->Fin k) :=
   (qc:Finset (E->Fin k)).filter (fun f ↦
     ∀ e₁ e₂:E,e₁ ≠ e₂->f e₁=f e₂->∀ x,x∈e₁.1->x ∉ e₂.1)
 have hne:proper.Nonempty:=by
   refine ⟨fun e ↦ col₀ e.1,qa.mpr ⟨mem_univ _,?_⟩⟩
   intro e₁ e₂ hne' heq x hx₁
   exact hcol₀ e₁.1 e₁.2 e₂.1 e₂.2 (fun h ↦ hne' (q6 h)) heq x hx₁
 let energy:(E->Fin k)->ℕ:=fun f ↦
   ∑ c:Fin k,((qc:Finset E).filter (fun e ↦ f e=c)).card ^ 2
 obtain ⟨f,hfmem,hfmin⟩:=Finset.exists_min_image proper energy hne
 have hfprop:∀ e₁ e₂:E,e₁ ≠ e₂->f e₁=f e₂->∀ x,x∈e₁.1->x ∉ e₂.1 :=
   (qa.mp hfmem).2
 let col:Sym2 (Fin n)->Fin k:=fun e ↦ if he:e∈E then f ⟨e,he⟩ else ⟨0,hk⟩
 have hcol_sub:∀ e:E,col e.1=f e:=fun e ↦ by simp [col,e.2]
 have hclass_card:∀ c:Fin k,
     (E.filter (fun e ↦ col e=c)).card=((qc:Finset E).filter (fun e ↦ f e=c)).card:=by
   intro c
   symm
   refine qz (fun e _ ↦ e.1) ?_ ?_ ?_
   · intro e he
     rw [qa] at he ⊢
     exact ⟨e.2,by rw [hcol_sub e]; exact he.2⟩
   · intro e₁ _ e₂ _ hEq; exact q6 hEq
   · intro e he
     rw [qa] at he
     refine ⟨⟨e,he.1⟩,qa.mpr ⟨mem_univ _,?_⟩,rfl⟩
     rw [← hcol_sub ⟨e,he.1⟩]
     exact he.2
 refine ⟨col,?_,?_⟩
 · intro e₁ he₁ e₂ he₂ hne' heq x hx₁
   dsimp [col] at heq
   rw [dif_pos he₁,dif_pos he₂] at heq
   exact hfprop ⟨e₁,he₁⟩ ⟨e₂,he₂⟩ (fun h ↦ hne' (congrArg Subtype.val h)) heq x hx₁
 · intro c₁
   by_contra hgt
   push Not at hgt
   have hsum_c:∑ c:Fin k,(E.filter (fun e ↦ col e=c)).card=E.card:=by
     have:=Finset.card_eq_sum_card_fiberwise (s:=E) (t:=(qc:Finset (Fin k)))
       (f:=col) (fun _ _ ↦ mem_univ _)
     exact this.symm
   have hex_c₂:∃ c₂:Fin k,(E.filter (fun e ↦ col e=c₂)).card<=E.card / k:=by
     by_contra hall
     push Not at hall
     have hge:∑ _c:Fin k,(E.card / k+1)<=∑ c:Fin k,(E.filter (fun e ↦ col e=c)).card :=
       sum_le_sum (fun c _ ↦ hall c)
     rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,hsum_c] at hge
     have hdiv:E.card < k*(E.card / k+1):=by
       have h1:=Nat.div_add_mod E.card k
       have h2:=Nat.mod_lt E.card (by omega:0 < k)
       nlinarith
     omega
   obtain ⟨c₂,hc₂⟩:=hex_c₂
   have hc12:c₁ ≠ c₂:=fun h ↦ by subst h; omega
   let M₁:=E.filter (fun e ↦ col e=c₁)
   let M₂:=E.filter (fun e ↦ col e=c₂)
   have hM12_disj:Disjoint M₁ M₂:=by
     rw [qb]
     intro e h1 h2
     exact hc12 ((qa.mp h1).2.symm.trans (qa.mp h2).2)
   have hM1m:∀ e₁∈M₁,∀ e₂∈M₁,e₁ ≠ e₂->∀ x,x∈e₁->x ∉ e₂:=by
     intro e₁ h1 e₂ h2 hne' x hx₁
     rw [qa] at h1 h2
     dsimp [col] at h1 h2
     rw [dif_pos h1.1] at h1
     rw [dif_pos h2.1] at h2
     exact hfprop ⟨e₁,h1.1⟩ ⟨e₂,h2.1⟩ (fun h ↦ hne' (congrArg Subtype.val h)) (h1.2.trans h2.2.symm) x hx₁
   have hM2m:∀ e₁∈M₂,∀ e₂∈M₂,e₁ ≠ e₂->∀ x,x∈e₁->x ∉ e₂:=by
     intro e₁ h1 e₂ h2 hne' x hx₁
     rw [qa] at h1 h2
     dsimp [col] at h1 h2
     rw [dif_pos h1.1] at h1
     rw [dif_pos h2.1] at h2
     exact hfprop ⟨e₁,h1.1⟩ ⟨e₂,h2.1⟩ (fun h ↦ hne' (congrArg Subtype.val h)) (h1.2.trans h2.2.symm) x hx₁
   have hM2_lt_M1:M₂.card+2<=M₁.card:=by
     dsimp [M₁,M₂]
     omega
   obtain ⟨M₁',M₂',hU,hD,h1c,h2c,h1m,h2m⟩ :=
     matching_swap_step (M₁.card+M₂.card) M₁ M₂ rfl
       (fun e he ↦ hnd e (qj _ _ he)) (fun e he ↦ hnd e (qj _ _ he))
       hM12_disj hM1m hM2m (by omega)
   let f':E->Fin k:=fun e ↦
     if e.1∈M₁' then c₁ else if e.1∈M₂' then c₂ else f e
   have hf'_mem:f'∈proper:=by
     rw [qa]
     refine ⟨mem_univ _,?_⟩
     intro e₁ e₂ hne' heq x hx₁
     have hne12:e₁.1 ≠ e₂.1:=fun h ↦ hne' (q6 h)
     have hcase:∀ e:E,f' e=c₁ ↔ e.1∈M₁':=by
       intro e
       dsimp [f']
       by_cases h1:e.1∈M₁'
       · simp [h1]
       · by_cases h2:e.1∈M₂'
         · simp [h1,h2,hc12.symm]
         · simp only [h1,h2,↓reduceIte,iff_false]
           intro hfc1
           have:e.1∈M₁ ∪ M₂:=q8 _ (qa.mpr ⟨e.2,(hcol_sub e).trans hfc1⟩)
           rw [← hU] at this
           rcases qm.mp this with h | h
           · exact h1 h
           · exact h2 h
     have hcase2:∀ e:E,f' e=c₂ ↔ e.1∈M₂':=by
       intro e
       dsimp [f']
       by_cases h1:e.1∈M₁'
       · simp [h1,hc12,qb.mp hD h1]
       · by_cases h2:e.1∈M₂'
         · simp [h1,h2]
         · simp only [h1,h2,↓reduceIte,iff_false]
           intro hfc2
           have:e.1∈M₁ ∪ M₂:=q9 _ (qa.mpr ⟨e.2,(hcol_sub e).trans hfc2⟩)
           rw [← hU] at this
           rcases qm.mp this with h | h
           · exact h1 h
           · exact h2 h
     by_cases hc:f' e₁=c₁
     · exact h1m e₁.1 ((hcase e₁).mp hc) e₂.1 ((hcase e₂).mp (heq.symm.trans hc)) hne12 x hx₁
     · by_cases hc':f' e₁=c₂
       · exact h2m e₁.1 ((hcase2 e₁).mp hc') e₂.1 ((hcase2 e₂).mp (heq.symm.trans hc')) hne12 x hx₁
       · have h1not1:e₁.1 ∉ M₁':=fun h ↦ hc ((hcase e₁).mpr h)
         have h1not2:e₁.1 ∉ M₂':=fun h ↦ hc' ((hcase2 e₁).mpr h)
         have h2not1:e₂.1 ∉ M₁':=fun h ↦ hc (heq.trans ((hcase e₂).mpr h))
         have h2not2:e₂.1 ∉ M₂':=fun h ↦ hc' (heq.trans ((hcase2 e₂).mpr h))
         dsimp [f'] at heq
         simp only [h1not1,h1not2,h2not1,h2not2,↓reduceIte] at heq
         exact hfprop e₁ e₂ hne' heq x hx₁
   have hE_lt:energy f' < energy f:=by
     have hc_eq:∀ c:Fin k,c ≠ c₁->c ≠ c₂ →
         ((qc:Finset E).filter (fun e ↦ f' e=c)).card =
         ((qc:Finset E).filter (fun e ↦ f e=c)).card:=by
       intro c h1 h2
       congr 1; ext e
       simp only [qa,mem_univ,true_and,f']
       by_cases hm1':e.1∈M₁'
       · simp only [hm1',↓reduceIte,h1.symm,false_iff]
         intro hfc
         have:e.1∈M₁ ∪ M₂:=by rw [← hU]; exact q8 _ hm1'
         rcases qm.mp this with hm | hm
         · rw [qa] at hm
           exact h1 (hfc.symm.trans ((hcol_sub e).symm.trans hm.2))
         · rw [qa] at hm
           exact h2 (hfc.symm.trans ((hcol_sub e).symm.trans hm.2))
       · by_cases hm2':e.1∈M₂'
         · simp only [hm1',hm2',↓reduceIte,h2.symm,false_iff]
           intro hfc
           have:e.1∈M₁ ∪ M₂:=by rw [← hU]; exact q9 _ hm2'
           rcases qm.mp this with hm | hm
           · rw [qa] at hm
             exact h1 (hfc.symm.trans ((hcol_sub e).symm.trans hm.2))
           · rw [qa] at hm
             exact h2 (hfc.symm.trans ((hcol_sub e).symm.trans hm.2))
         · simp [hm1',hm2']
     have hc1_eq:((qc:Finset E).filter (fun e ↦ f' e=c₁)).card=M₁'.card:=by
       refine qz (fun e _ ↦ e.1) ?_ ?_ ?_
       · intro e he
         rw [qa] at he
         dsimp [f'] at he
         by_cases h1:e.1∈M₁'
         · exact h1
         · by_cases h2:e.1∈M₂'
           · simp [h1,h2,hc12.symm] at he
           · simp [h1,h2] at he
             have:e.1∈M₁ ∪ M₂:=q8 _ (qa.mpr ⟨e.2,(hcol_sub e).trans he⟩)
             rw [← hU] at this
             rcases qm.mp this with h | h
             · exact absurd h h1
             · exact absurd h h2
       · intro e₁ _ e₂ _ hEq; exact q6 hEq
       · intro e he
         have heE:e∈E:=by
           have:e∈M₁ ∪ M₂:=by rw [← hU]; exact q8 _ he
           rcases qm.mp this with h | h <;> exact (qa.mp h).1
         exact ⟨⟨e,heE⟩,qa.mpr ⟨mem_univ _,by simp [f',he]⟩,rfl⟩
     have hc2_eq:((qc:Finset E).filter (fun e ↦ f' e=c₂)).card=M₂'.card:=by
       refine qz (fun e _ ↦ e.1) ?_ ?_ ?_
       · intro e he
         rw [qa] at he
         dsimp [f'] at he
         by_cases h1:e.1∈M₁'
         · simp [h1,hc12] at he
         · by_cases h2:e.1∈M₂'
           · exact h2
           · simp [h1,h2] at he
             have:e.1∈M₁ ∪ M₂:=q9 _ (qa.mpr ⟨e.2,(hcol_sub e).trans he⟩)
             rw [← hU] at this
             rcases qm.mp this with h | h
             · exact absurd h h1
             · exact absurd h h2
       · intro e₁ _ e₂ _ hEq; exact q6 hEq
       · intro e he
         have heE:e∈E:=by
           have:e∈M₁ ∪ M₂:=by rw [← hU]; exact q9 _ he
           rcases qm.mp this with h | h <;> exact (qa.mp h).1
         have hnot1:e ∉ M₁':=rr.mp hD he
         exact ⟨⟨e,heE⟩,qa.mpr ⟨mem_univ _,by simp [f',hnot1,he]⟩,rfl⟩
     have hsplit_e:∀ g:E->Fin k,energy g =
         ((qc:Finset E).filter (fun e ↦ g e=c₁)).card ^ 2 +
         ((qc:Finset E).filter (fun e ↦ g e=c₂)).card ^ 2 +
         ∑ c∈((qc:Finset (Fin k)).erase c₁).erase c₂,
           ((qc:Finset E).filter (fun e ↦ g e=c)).card ^ 2:=by
       intro g
       dsimp [energy]
       rw [← add_sum_erase _ _ (mem_univ c₁),← add_sum_erase _ _ (ql.mpr ⟨hc12.symm,mem_univ c₂⟩)]
       ring
     rw [hsplit_e f',hsplit_e f,hc1_eq,hc2_eq,← hclass_card c₁,← hclass_card c₂,h1c,h2c]
     have hrest :
         ∑ c∈((qc:Finset (Fin k)).erase c₁).erase c₂,
           ((qc:Finset E).filter (fun e ↦ f' e=c)).card ^ 2 =
         ∑ c∈((qc:Finset (Fin k)).erase c₁).erase c₂,
           ((qc:Finset E).filter (fun e ↦ f e=c)).card ^ 2:=by
       refine sum_congr rfl ?_
       intro c hc
       rw [ql,ql] at hc
       rw [hc_eq c hc.2.1 hc.1]
     rw [hrest]
     have hdiff:(M₁.card - 1) ^ 2+(M₂.card+1) ^ 2 < M₁.card ^ 2+M₂.card ^ 2:=by
       zify [show 1<=M₁.card by omega]
       nlinarith
     change (M₁.card - 1) ^ 2+(M₂.card+1) ^ 2+_ < M₁.card ^ 2+M₂.card ^ 2+_
     omega
   exact (hfmin f' hf'_mem).not_gt hE_lt
lemma lem_absorption (h3:H3) {n k σ τ:ℕ} {G:SimpleGraph (Fin n)} [DecidableRel G.Adj]
   (C R:Finset (Fin n)) (hdisj:Disjoint C R) (hCR:C ∪ R=qc)
   (hCcl:G.IsClique (C:Set (Fin n)))
   (hc3:3<=C.card) (hck:C.card<=k)
   (hσ:∀ x∈R,(C.filter (fun u ↦ ¬ G.Adj x u)).card<=σ)
   (hτ:∀ u∈C,(R.filter (fun r ↦ ¬ G.Adj u r)).card<=τ)
   (hcap1:k<=2*(C.card - 2*σ))
   (colR:Sym2 (Fin n)->Fin k)
   (hcolR_prop:∀ e₁∈G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈R),
     ∀ e₂∈G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈R),
     e₁ ≠ e₂->colR e₁=colR e₂->∀ x,x∈e₁->x ∉ e₂)
   (hcolR_bal:∀ j:Fin k,
     ((G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈R)).filter (fun e ↦ colR e=j)).card ≤
       (G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈R)).card / k+1)
   (hcap2:3*((C.card+1) / 2)+4*(τ+2*((G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈R)).card / k+1)) ≤
     R.card+3) :
   ∃ P:Finset (Finset (Fin n)),G.IsCliqueEdgePartition P ∧
     P.card<=C.card*R.card - C.card.choose 2:=by
 let ER:=G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈R)
 let EC:=G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈C)
 let ECR:=G.edgeFinset.filter (fun e ↦ (∃ u∈C,u∈e) ∧ (∃ r∈R,r∈e))
 have hk_pos:0 < k:=by omega
 let injs:Finset (C ↪ Fin k):=qc
 have hinjs_ne:injs.Nonempty:=by
   have hcard_le:Fintype.card C<=Fintype.card (Fin k):=by simp [hck]
   exact ⟨Function.Embedding.nonempty_of_card_le hcard_le |>.some,mem_univ _⟩
 let goodEdges:(C ↪ Fin k)->Finset (Sym2 (Fin n)):=fun ι ↦
   ER.filter (fun e ↦ ∃ u:C,ι u=colR e ∧ ∀ x∈e,G.Adj u.1 x)
 obtain ⟨ι,_,hι_max⟩:=Finset.exists_max_image injs (fun ι ↦ (goodEdges ι).card) hinjs_ne
 have hgood_bound:ER.card*(C.card - 2*σ)<=(goodEdges ι).card*k:=by
   have hsum_le:∑ ι'∈injs,(goodEdges ι').card<=injs.card*(goodEdges ι).card:=by
     calc
       ∑ ι'∈injs,(goodEdges ι').card<=∑ _ι'∈injs,(goodEdges ι).card :=
         sum_le_sum (fun ι' hι' ↦ hι_max ι' hι')
       _=injs.card*(goodEdges ι).card:=by simp
   have hsum_eq:∑ ι'∈injs,(goodEdges ι').card =
       ∑ e∈ER,(injs.filter (fun ι' ↦ ∃ u:C,ι' u=colR e ∧ ∀ x∈e,G.Adj u.1 x)).card:=by
     have h1:∀ ι'∈injs,(goodEdges ι').card =
         ∑ e∈ER,if ∃ u:C,ι' u=colR e ∧ ∀ x∈e,G.Adj u.1 x then 1 else 0:=by
       intro ι' _
       rw [Finset.sum_boole,Nat.cast_id]
     rw [sum_congr rfl h1,sum_comm]
     refine sum_congr rfl ?_
     intro e _
     rw [Finset.sum_boole,Nat.cast_id]
   have hper_e:∀ e∈ER,
       (C.card - 2*σ)*injs.card ≤
         (injs.filter (fun ι' ↦ ∃ u:C,ι' u=colR e ∧ ∀ x∈e,G.Adj u.1 x)).card*k:=by
     intro e he
     rw [qa,qs] at he
     induction e using Sym2.ind with
     | h x y =>
       have hxR:x∈R:=he.2 x (by simp)
       have hyR:y∈R:=he.2 y (by simp)
       let CN:Finset C:=(qc:Finset C).filter (fun u ↦ G.Adj u.1 x ∧ G.Adj u.1 y)
       have hCN_card:C.card - 2*σ<=CN.card:=by
         have hmiss:((qc:Finset C).filter (fun u ↦ ¬ (G.Adj u.1 x ∧ G.Adj u.1 y))).card<=2*σ:=by
           have hsub:(qc:Finset C).filter (fun u ↦ ¬ (G.Adj u.1 x ∧ G.Adj u.1 y)) ⊆
               (qc:Finset C).filter (fun u ↦ ¬ G.Adj x u.1) ∪
               (qc:Finset C).filter (fun u ↦ ¬ G.Adj y u.1):=by
             intro u hu
             rw [qa] at hu
             rw [qm,qa,qa]
             by_cases h1:G.Adj u.1 x
             · right; exact ⟨mem_univ _,fun h ↦ hu.2 ⟨h1,h.symm⟩⟩
             · left; exact ⟨mem_univ _,fun h ↦ h1 h.symm⟩
           have hle1:((qc:Finset C).filter (fun u ↦ ¬ G.Adj x u.1)).card<=σ:=by
             have hbij:((qc:Finset C).filter (fun u ↦ ¬ G.Adj x u.1)).card =
                 (C.filter (fun u ↦ ¬ G.Adj x u)).card:=by
               refine qz (fun u _ ↦ u.1) ?_ ?_ ?_
               · intro u hu; rw [qa] at hu ⊢; exact ⟨u.2,hu.2⟩
               · intro u₁ _ u₂ _ h; exact q6 h
               · intro u hu; rw [qa] at hu; exact ⟨⟨u,hu.1⟩,qa.mpr ⟨mem_univ _,hu.2⟩,rfl⟩
             rw [hbij]; exact hσ x hxR
           have hle2:((qc:Finset C).filter (fun u ↦ ¬ G.Adj y u.1)).card<=σ:=by
             have hbij:((qc:Finset C).filter (fun u ↦ ¬ G.Adj y u.1)).card =
                 (C.filter (fun u ↦ ¬ G.Adj y u)).card:=by
               refine qz (fun u _ ↦ u.1) ?_ ?_ ?_
               · intro u hu; rw [qa] at hu ⊢; exact ⟨u.2,hu.2⟩
               · intro u₁ _ u₂ _ h; exact q6 h
               · intro u hu; rw [qa] at hu; exact ⟨⟨u,hu.1⟩,qa.mpr ⟨mem_univ _,hu.2⟩,rfl⟩
             rw [hbij]; exact hσ y hyR
           exact le_trans (qi hsub) (le_trans (rh _ _) (by omega))
         have htot:CN.card+((qc:Finset C).filter (fun u ↦ ¬ (G.Adj u.1 x ∧ G.Adj u.1 y))).card=C.card:=by
           simpa [CN] using qy (qc:Finset C)
             (fun u ↦ G.Adj u.1 x ∧ G.Adj u.1 y) (fun _ ↦ (1:ℕ))
         omega
       let c₀:Fin k:=colR s(x,y)
       have hdisj_ev:Set.PairwiseDisjoint (CN:Set C) (fun u ↦ injs.filter (fun ι' ↦ ι' u=c₀)):=by
         intro u₁ _ u₂ _ hne
         change Disjoint _ _
         rw [qb]
         intro ι' h1 h2
         exact hne (ι'.injective ((qa.mp h1).2.trans (qa.mp h2).2.symm))
       have hev_sub:CN.biUnion (fun u ↦ injs.filter (fun ι' ↦ ι' u=c₀)) ⊆
           injs.filter (fun ι' ↦ ∃ u:C,ι' u=c₀ ∧ ∀ w∈s(x,y),G.Adj u.1 w):=by
         intro ι' hι'
         rcases qr.mp hι' with ⟨u,huCN,hu'⟩
         rw [qa] at huCN hu' ⊢
         refine ⟨hu'.1,u,hu'.2,fun w hw ↦ ?_⟩
         rcases qe.mp hw with rfl | rfl
         · exact huCN.2.1
         · exact huCN.2.2
       have hev_card_eq:∀ u:C,(injs.filter (fun ι' ↦ ι' u=c₀)).card*k=injs.card:=by
         intro u
         have hall_eq:∀ j:Fin k,
             (injs.filter (fun ι' ↦ ι' u=j)).card=(injs.filter (fun ι' ↦ ι' u=c₀)).card:=by
           intro j
           let sw:Equiv.Perm (Fin k):=Equiv.swap j c₀
           refine qz (fun ι' _ ↦ ι'.trans sw.toEmbedding) ?_ ?_ ?_
           · intro ι' hι'
             rw [qa] at hι' ⊢
             exact ⟨mem_univ _,by simp [sw,hι'.2]⟩
           · intro ι₁ _ ι₂ _ hEq
             refine Function.Embedding.ext (fun w ↦ ?_)
             have:=congrArg (fun f:C ↪ Fin k ↦ sw.symm (f w)) hEq
             simpa using this
           · intro ι' hι'
             rw [qa] at hι'
             refine ⟨ι'.trans sw.symm.toEmbedding,qa.mpr ⟨mem_univ _,by simp [sw,hι'.2]⟩,
               Function.Embedding.ext (fun w ↦ by simp)⟩
         have hfib:injs.card=∑ j:Fin k,(injs.filter (fun ι' ↦ ι' u=j)).card:=by
           exact Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ mem_univ _)
         rw [hfib,sum_congr rfl (fun j _ ↦ hall_eq j),sum_const,card_univ,Fintype.card_fin,
           smul_eq_mul,mul_comm]
       have hbi_card:(CN.biUnion (fun u ↦ injs.filter (fun ι' ↦ ι' u=c₀))).card*k =
           CN.card*injs.card:=by
         rw [card_biUnion hdisj_ev,sum_mul]
         rw [sum_congr rfl (fun u _ ↦ hev_card_eq u),sum_const,smul_eq_mul]
       calc
         (C.card - 2*σ)*injs.card<=CN.card*injs.card:=Nat.mul_le_mul_right _ hCN_card
         _=(CN.biUnion (fun u ↦ injs.filter (fun ι' ↦ ι' u=c₀))).card*k:=hbi_card.symm
         _<=(injs.filter (fun ι' ↦ ∃ u:C,ι' u=c₀ ∧ ∀ w∈s(x,y),G.Adj u.1 w)).card*k :=
               Nat.mul_le_mul_right k (qi hev_sub)
   have htot_sum:ER.card*((C.card - 2*σ)*injs.card) ≤
       (injs.card*(goodEdges ι).card)*k:=by
     have h1:∑ _e∈ER,(C.card - 2*σ)*injs.card ≤
         ∑ e∈ER,(injs.filter (fun ι' ↦ ∃ u:C,ι' u=colR e ∧ ∀ x∈e,G.Adj u.1 x)).card*k :=
       sum_le_sum hper_e
     rw [sum_const,smul_eq_mul,← sum_mul,← hsum_eq] at h1
     exact le_trans h1 (Nat.mul_le_mul_right k hsum_le)
   have hinjs_pos:0 < injs.card:=card_pos.mpr hinjs_ne
   have hmul:injs.card*(ER.card*(C.card - 2*σ))<=injs.card*((goodEdges ι).card*k):=by
     linarith
   exact Nat.le_of_mul_le_mul_left hmul hinjs_pos
 have hER_le_2t:ER.card<=2*(goodEdges ι).card:=by
   have h1:ER.card*k<=ER.card*(2*(C.card - 2*σ)):=Nat.mul_le_mul_left ER.card hcap1
   have h2:ER.card*k<=(2*(goodEdges ι).card)*k:=by linarith
   exact Nat.le_of_mul_le_mul_right h2 hk_pos
 have hn_pos:0 < n:=by
   have:=card_le_univ C
   simp at this
   omega
 let uOf:Sym2 (Fin n)->Fin n:=fun e ↦
   if he:∃ u:C,ι u=colR e ∧ ∀ x∈e,G.Adj u.1 x then (Classical.choose he).1 else ⟨0,hn_pos⟩
 have huOf_spec:∀ e∈goodEdges ι,
     uOf e∈C ∧ (∃ hu:uOf e∈C,ι ⟨uOf e,hu⟩=colR e) ∧ ∀ x∈e,G.Adj (uOf e) x:=by
   intro e he
   have hex:∃ u:C,ι u=colR e ∧ ∀ x∈e,G.Adj u.1 x:=(qa.mp he).2
   dsimp [uOf]
   rw [dif_pos hex]
   have hsp:=Classical.choose_spec hex
   exact ⟨(Classical.choose hex).2,⟨(Classical.choose hex).2,hsp.1⟩,hsp.2⟩
 let T1:Finset (Finset (Fin n)):=(goodEdges ι).image (fun e ↦ insert (uOf e) e.toFinset)
 let usedCross:Finset (Sym2 (Fin n)) :=
   (goodEdges ι).biUnion (fun e ↦ e.toFinset.image (fun x ↦ s(uOf e,x)))
 let G':SimpleGraph (Fin n) :=
   { Adj:=fun a b ↦ G.Adj a b ∧ s(a,b) ∉ usedCross
     symm:=⟨fun a b h ↦ ⟨h.1.symm,by rw [qo]; exact h.2⟩⟩
     loopless:=⟨fun a h ↦ G.loopless.irrefl a h.1⟩ }
 have hG'_tau:∀ u∈C,(R.filter (fun r ↦ ¬ G'.Adj u r)).card<=τ+2*(ER.card / k+1):=by
   intro u huC
   have hsub:R.filter (fun r ↦ ¬ G'.Adj u r) ⊆
       R.filter (fun r ↦ ¬ G.Adj u r) ∪
       ((ER.filter (fun e ↦ colR e=ι ⟨u,huC⟩)).biUnion Sym2.toFinset):=by
     intro r hr
     rw [qa] at hr
     by_cases hadj:G.Adj u r
     · refine q9 _ ?_
       have hused:s(u,r)∈usedCross:=by
         by_contra hnot
         exact hr.2 ⟨hadj,hnot⟩
       rcases qr.mp hused with ⟨e,he_good,hmem_e⟩
       rcases qh.mp hmem_e with ⟨x,hxe,hEq⟩
       have heR:e∈ER:=(qa.mp he_good).1
       have hxR:x∈R:=(qa.mp heR).2 x (qd.mp hxe)
       have hsp:=huOf_spec e he_good
       rcases qt.mp hEq with ⟨h1,h2⟩ | ⟨h1,h2⟩
       · have hu_eq:uOf e=u:=h1
         have hr_eq:x=r:=h2
         rcases hsp.2.1 with ⟨hu',hι'⟩
         have hcol_eq:colR e=ι ⟨u,huC⟩:=by
           rw [← hι']; congr 1; exact q6 hu_eq
         exact qr.mpr ⟨e,qa.mpr ⟨heR,hcol_eq⟩,hr_eq ▸ hxe⟩
       · exact absurd huC (rr.mp hdisj (h2 ▸ hxR))
     · exact q8 _ (qa.mpr ⟨hr.1,hadj⟩)
   have hbi_le:((ER.filter (fun e ↦ colR e=ι ⟨u,huC⟩)).biUnion Sym2.toFinset).card ≤
       2*(ER.card / k+1):=by
     calc
       ((ER.filter (fun e ↦ colR e=ι ⟨u,huC⟩)).biUnion Sym2.toFinset).card
          <=∑ e∈ER.filter (fun e ↦ colR e=ι ⟨u,huC⟩),e.toFinset.card:=card_biUnion_le
       _<=∑ _e∈ER.filter (fun e ↦ colR e=ι ⟨u,huC⟩),2:=by
             refine sum_le_sum ?_
             intro e _
             induction e using Sym2.ind with
             | h a b => rw [qw]; exact card_le_two
       _=(ER.filter (fun e ↦ colR e=ι ⟨u,huC⟩)).card*2:=by simp
       _<=(ER.card / k+1)*2:=Nat.mul_le_mul_right 2 (hcolR_bal (ι ⟨u,huC⟩))
       _=2*(ER.card / k+1):=by ring
   exact le_trans (qi hsub) (le_trans (rh _ _) (Nat.add_le_add (hτ u huC) hbi_le))
 obtain ⟨φ,hφ_mem,hφ_inj⟩:=h3 n G' C R (τ+2*(ER.card / k+1)) hdisj hc3 hG'_tau hcap2
 have hG'_C:∀ u∈C,∀ v∈C,G'.Adj u v ↔ G.Adj u v:=by
   intro u hu v hv
   simp only [G',and_iff_left_iff_imp]
   intro _ hused
   rcases qr.mp hused with ⟨e,he_good,hmem_e⟩
   rcases qh.mp hmem_e with ⟨x,hxe,hEq⟩
   have hxR:x∈R:=(qa.mp (qa.mp he_good).1).2 x (qd.mp hxe)
   rcases qt.mp hEq with ⟨_,h2⟩ | ⟨_,h2⟩
   · exact qb.mp hdisj hv (h2 ▸ hxR)
   · exact qb.mp hdisj hu (h2 ▸ hxR)
 let T2:Finset (Finset (Fin n)):=EC.image (fun e ↦ insert (φ e) e.toFinset)
 let coveredByTri:Finset (Sym2 (Fin n)) :=
   G.edgeFinset.filter (fun e ↦ ∃ Q∈T1 ∪ T2,∀ x∈e,x∈Q)
 let T3:Finset (Finset (Fin n)):=(G.edgeFinset \ coveredByTri).image Sym2.toFinset
 let P:Finset (Finset (Fin n)):=T1 ∪ T2 ∪ T3
 have hT1_cl:∀ Q∈T1,Q.card=3 ∧ G.IsClique (Q:Set (Fin n)) ∧
     ∃ e∈goodEdges ι,Q=insert (uOf e) e.toFinset:=by
   intro Q hQ
   rcases qh.mp hQ with ⟨e,he,rfl⟩
   have hsp:=huOf_spec e he
   have heR:=qa.mp (qa.mp he).1
   have hadj:e∈G.edgeSet:=qs.mp heR.1
   induction e using Sym2.ind with
   | h a b =>
     have hab:G.Adj a b:=hadj
     have haR:a∈R:=heR.2 a (by simp)
     have hbR:b∈R:=heR.2 b (by simp)
     have hua:uOf s(a,b) ≠ a:=fun h ↦ qb.mp hdisj hsp.1 (by rw [h]; exact haR)
     have hub:uOf s(a,b) ≠ b:=fun h ↦ qb.mp hdisj hsp.1 (by rw [h]; exact hbR)
     refine ⟨?_,?_,s(a,b),he,rfl⟩
     · rw [qw,card_insert_of_notMem (by simp [hua,hub]),card_pair hab.ne]
     · intro x hx y hy hxy
       rw [qw,mem_coe,qp,qp,ro] at hx hy
       rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
       · exact absurd rfl hxy
       · exact hsp.2.2 y (by simp)
       · exact hsp.2.2 y (by simp)
       · exact (hsp.2.2 x (by simp)).symm
       · exact absurd rfl hxy
       · exact hab
       · exact (hsp.2.2 x (by simp)).symm
       · exact hab.symm
       · exact absurd rfl hxy
 have hT2_cl:∀ Q∈T2,Q.card=3 ∧ G.IsClique (Q:Set (Fin n)) ∧
     ∃ e∈EC,Q=insert (φ e) e.toFinset:=by
   intro Q hQ
   rcases qh.mp hQ with ⟨e,he,rfl⟩
   have heC:=qa.mp he
   have hadj:e∈G.edgeSet:=qs.mp heC.1
   induction e using Sym2.ind with
   | h u v =>
     have huv:G.Adj u v:=hadj
     have huC:u∈C:=heC.2 u (by simp)
     have hvC:v∈C:=heC.2 v (by simp)
     have huv':G'.Adj u v:=(hG'_C u huC v hvC).mpr huv
     have hφ:=hφ_mem u huC v hvC huv'
     have hru:φ s(u,v) ≠ u:=fun h ↦ qb.mp hdisj huC (h ▸ hφ.1)
     have hrv:φ s(u,v) ≠ v:=fun h ↦ qb.mp hdisj hvC (h ▸ hφ.1)
     refine ⟨?_,?_,s(u,v),he,rfl⟩
     · rw [qw,card_insert_of_notMem (by simp [hru,hrv]),card_pair huv.ne]
     · intro x hx y hy hxy
       rw [qw,mem_coe,qp,qp,ro] at hx hy
       rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
       · exact absurd rfl hxy
       · exact hφ.2.1.1.symm
       · exact hφ.2.2.1.symm
       · exact hφ.2.1.1
       · exact absurd rfl hxy
       · exact huv
       · exact hφ.2.2.1
       · exact huv.symm
       · exact absurd rfl hxy
 have hT12_uniq:∀ Q₁∈T1 ∪ T2,∀ Q₂∈T1 ∪ T2,∀ a b:Fin n,a ≠ b →
     a∈Q₁->b∈Q₁->a∈Q₂->b∈Q₂->Q₁=Q₂:=by
   intro Q₁ hQ₁ Q₂ hQ₂ a b hab ha₁ hb₁ ha₂ hb₂
   have hdisj_T1_T1:∀ e₁∈goodEdges ι,∀ e₂∈goodEdges ι,
       a∈insert (uOf e₁) e₁.toFinset->b∈insert (uOf e₁) e₁.toFinset →
       a∈insert (uOf e₂) e₂.toFinset->b∈insert (uOf e₂) e₂.toFinset->e₁=e₂:=by
     intro e₁ he₁ e₂ he₂ ha1 hb1 ha2 hb2
     have hsp1:=huOf_spec e₁ he₁
     have hsp2:=huOf_spec e₂ he₂
     have he1R:=qa.mp (qa.mp he₁).1
     have he2R:=qa.mp (qa.mp he₂).1
     by_cases haC:a∈C
     · have ha_eq1:a=uOf e₁:=by
         rcases qp.mp ha1 with h | h
         · exact h
         · exact absurd haC (rr.mp hdisj (he1R.2 a (qd.mp h)))
       have ha_eq2:a=uOf e₂:=by
         rcases qp.mp ha2 with h | h
         · exact h
         · exact absurd haC (rr.mp hdisj (he2R.2 a (qd.mp h)))
       have hb_e1:b∈e₁:=by
         rcases qp.mp hb1 with h | h
         · exact absurd (ha_eq1.trans h.symm) hab
         · exact qd.mp h
       have hb_e2:b∈e₂:=by
         rcases qp.mp hb2 with h | h
         · exact absurd (ha_eq2.trans h.symm) hab
         · exact qd.mp h
       have hcol_eq:colR e₁=colR e₂:=by
         rcases hsp1.2.1 with ⟨hu1,h1⟩
         rcases hsp2.2.1 with ⟨hu2,h2⟩
         rw [← h1,← h2]
         congr 1; exact q6 (ha_eq1.symm.trans ha_eq2)
       by_contra hne
       exact hcolR_prop e₁ (qa.mp he₁).1 e₂ (qa.mp he₂).1 hne hcol_eq b hb_e1 hb_e2
     · by_cases hbC:b∈C
       · have hb_eq1:b=uOf e₁:=by
           rcases qp.mp hb1 with h | h
           · exact h
           · exact absurd hbC (rr.mp hdisj (he1R.2 b (qd.mp h)))
         have hb_eq2:b=uOf e₂:=by
           rcases qp.mp hb2 with h | h
           · exact h
           · exact absurd hbC (rr.mp hdisj (he2R.2 b (qd.mp h)))
         have ha_e1:a∈e₁:=by
           rcases qp.mp ha1 with h | h
           · exact absurd (h.trans hb_eq1.symm) hab
           · exact qd.mp h
         have ha_e2:a∈e₂:=by
           rcases qp.mp ha2 with h | h
           · exact absurd (h.trans hb_eq2.symm) hab
           · exact qd.mp h
         have hcol_eq:colR e₁=colR e₂:=by
           rcases hsp1.2.1 with ⟨hu1,h1⟩
           rcases hsp2.2.1 with ⟨hu2,h2⟩
           rw [← h1,← h2]
           congr 1; exact q6 (hb_eq1.symm.trans hb_eq2)
         by_contra hne
         exact hcolR_prop e₁ (qa.mp he₁).1 e₂ (qa.mp he₂).1 hne hcol_eq a ha_e1 ha_e2
       · have ha_e1:a∈e₁:=by
           rcases qp.mp ha1 with h | h
           · exact absurd (h ▸ hsp1.1) haC
           · exact qd.mp h
         have hb_e1:b∈e₁:=by
           rcases qp.mp hb1 with h | h
           · exact absurd (h ▸ hsp1.1) hbC
           · exact qd.mp h
         have ha_e2:a∈e₂:=by
           rcases qp.mp ha2 with h | h
           · exact absurd (h ▸ hsp2.1) haC
           · exact qd.mp h
         have hb_e2:b∈e₂:=by
           rcases qp.mp hb2 with h | h
           · exact absurd (h ▸ hsp2.1) hbC
           · exact qd.mp h
         have h1:e₁=s(a,b):=(qx hab).mp ⟨ha_e1,hb_e1⟩
         have h2:e₂=s(a,b):=(qx hab).mp ⟨ha_e2,hb_e2⟩
         exact h1.trans h2.symm
   have hdisj_T2_T2:∀ e₁∈EC,∀ e₂∈EC,
       a∈insert (φ e₁) e₁.toFinset->b∈insert (φ e₁) e₁.toFinset →
       a∈insert (φ e₂) e₂.toFinset->b∈insert (φ e₂) e₂.toFinset->e₁=e₂:=by
     intro e₁ he₁ e₂ he₂ ha1 hb1 ha2 hb2
     have h1:=qa.mp he₁
     have h2:=qa.mp he₂
     induction e₁ using Sym2.ind with
     | h u₁ v₁ =>
       induction e₂ using Sym2.ind with
       | h u₂ v₂ =>
         have hu₁C:u₁∈C:=h1.2 u₁ (by simp)
         have hv₁C:v₁∈C:=h1.2 v₁ (by simp)
         have hu₂C:u₂∈C:=h2.2 u₂ (by simp)
         have hv₂C:v₂∈C:=h2.2 v₂ (by simp)
         have huv₁:G.Adj u₁ v₁:=qs.mp h1.1
         have huv₂:G.Adj u₂ v₂:=qs.mp h2.1
         have hφ1:=hφ_mem u₁ hu₁C v₁ hv₁C ((hG'_C u₁ hu₁C v₁ hv₁C).mpr huv₁)
         have hφ2:=hφ_mem u₂ hu₂C v₂ hv₂C ((hG'_C u₂ hu₂C v₂ hv₂C).mpr huv₂)
         by_cases haR:a∈R
         · have ha_eq1:a=φ s(u₁,v₁):=by
             rcases qp.mp ha1 with h | h
             · exact h
             · exact absurd haR (qb.mp hdisj (h1.2 a (qd.mp h)))
           have ha_eq2:a=φ s(u₂,v₂):=by
             rcases qp.mp ha2 with h | h
             · exact h
             · exact absurd haR (qb.mp hdisj (h2.2 a (qd.mp h)))
           have hb_e1:b∈s(u₁,v₁):=by
             rcases qp.mp hb1 with h | h
             · exact absurd (ha_eq1.trans h.symm) hab
             · exact qd.mp h
           have hb_e2:b∈s(u₂,v₂):=by
             rcases qp.mp hb2 with h | h
             · exact absurd (ha_eq2.trans h.symm) hab
             · exact qd.mp h
           rcases qe.mp hb_e1 with rfl | rfl <;> rcases qe.mp hb_e2 with hEq | hEq
           · subst hEq
             by_cases hvv:v₁=v₂
             · subst hvv; rfl
             · exact absurd (ha_eq1.symm.trans ha_eq2)
                 (hφ_inj b hu₁C v₁ hv₁C v₂ hv₂C hvv ((hG'_C _ hu₁C _ hv₁C).mpr huv₁) ((hG'_C _ hu₁C _ hv₂C).mpr huv₂))
           · subst hEq
             by_cases hvu:v₁=u₂
             · subst hvu; exact qo
             · have ha2':a=φ s(b,u₂):=by rwa [qo] at ha_eq2
               exact absurd (ha_eq1.symm.trans ha2')
                 (hφ_inj b hu₁C v₁ hv₁C u₂ hu₂C hvu ((hG'_C _ hu₁C _ hv₁C).mpr huv₁) ((hG'_C _ hu₁C _ hu₂C).mpr huv₂.symm))
           · subst hEq
             by_cases huv':u₁=v₂
             · subst huv'; exact qo
             · have ha1':a=φ s(b,u₁):=by rwa [qo] at ha_eq1
               exact absurd (ha1'.symm.trans ha_eq2)
                 (hφ_inj b hv₁C u₁ hu₁C v₂ hv₂C huv' ((hG'_C _ hv₁C _ hu₁C).mpr huv₁.symm) ((hG'_C _ hv₁C _ hv₂C).mpr huv₂))
           · subst hEq
             by_cases huu:u₁=u₂
             · subst huu; rfl
             · have ha1':a=φ s(b,u₁):=by rwa [qo] at ha_eq1
               have ha2':a=φ s(b,u₂):=by rwa [qo] at ha_eq2
               exact absurd (ha1'.symm.trans ha2')
                 (hφ_inj b hv₁C u₁ hu₁C u₂ hu₂C huu ((hG'_C _ hv₁C _ hu₁C).mpr huv₁.symm) ((hG'_C _ hv₁C _ hu₂C).mpr huv₂.symm))
         · by_cases hbR:b∈R
           · have hb_eq1:b=φ s(u₁,v₁):=by
               rcases qp.mp hb1 with h | h
               · exact h
               · exact absurd hbR (qb.mp hdisj (h1.2 b (qd.mp h)))
             have hb_eq2:b=φ s(u₂,v₂):=by
               rcases qp.mp hb2 with h | h
               · exact h
               · exact absurd hbR (qb.mp hdisj (h2.2 b (qd.mp h)))
             have ha_e1:a∈s(u₁,v₁):=by
               rcases qp.mp ha1 with h | h
               · exact absurd (h.trans hb_eq1.symm) hab
               · exact qd.mp h
             have ha_e2:a∈s(u₂,v₂):=by
               rcases qp.mp ha2 with h | h
               · exact absurd (h.trans hb_eq2.symm) hab
               · exact qd.mp h
             rcases qe.mp ha_e1 with rfl | rfl <;> rcases qe.mp ha_e2 with hEq | hEq
             · subst hEq
               by_cases hvv:v₁=v₂
               · subst hvv; rfl
               · exact absurd (hb_eq1.symm.trans hb_eq2)
                   (hφ_inj a hu₁C v₁ hv₁C v₂ hv₂C hvv ((hG'_C _ hu₁C _ hv₁C).mpr huv₁) ((hG'_C _ hu₁C _ hv₂C).mpr huv₂))
             · subst hEq
               by_cases hvu:v₁=u₂
               · subst hvu; exact qo
               · have hb2':b=φ s(a,u₂):=by rwa [qo] at hb_eq2
                 exact absurd (hb_eq1.symm.trans hb2')
                   (hφ_inj a hu₁C v₁ hv₁C u₂ hu₂C hvu ((hG'_C _ hu₁C _ hv₁C).mpr huv₁) ((hG'_C _ hu₁C _ hu₂C).mpr huv₂.symm))
             · subst hEq
               by_cases huv':u₁=v₂
               · subst huv'; exact qo
               · have hb1':b=φ s(a,u₁):=by rwa [qo] at hb_eq1
                 exact absurd (hb1'.symm.trans hb_eq2)
                   (hφ_inj a hv₁C u₁ hu₁C v₂ hv₂C huv' ((hG'_C _ hv₁C _ hu₁C).mpr huv₁.symm) ((hG'_C _ hv₁C _ hv₂C).mpr huv₂))
             · subst hEq
               by_cases huu:u₁=u₂
               · subst huu; rfl
               · have hb1':b=φ s(a,u₁):=by rwa [qo] at hb_eq1
                 have hb2':b=φ s(a,u₂):=by rwa [qo] at hb_eq2
                 exact absurd (hb1'.symm.trans hb2')
                   (hφ_inj a hv₁C u₁ hu₁C u₂ hu₂C huu ((hG'_C _ hv₁C _ hu₁C).mpr huv₁.symm) ((hG'_C _ hv₁C _ hu₂C).mpr huv₂.symm))
           · have ha_e1:a∈s(u₁,v₁):=by
               rcases qp.mp ha1 with h | h
               · exact absurd (h ▸ hφ1.1) haR
               · exact qd.mp h
             have hb_e1:b∈s(u₁,v₁):=by
               rcases qp.mp hb1 with h | h
               · exact absurd (h ▸ hφ1.1) hbR
               · exact qd.mp h
             have ha_e2:a∈s(u₂,v₂):=by
               rcases qp.mp ha2 with h | h
               · exact absurd (h ▸ hφ2.1) haR
               · exact qd.mp h
             have hb_e2:b∈s(u₂,v₂):=by
               rcases qp.mp hb2 with h | h
               · exact absurd (h ▸ hφ2.1) hbR
               · exact qd.mp h
             have he1:s(u₁,v₁)=s(a,b):=(qx hab).mp ⟨ha_e1,hb_e1⟩
             have he2:s(u₂,v₂)=s(a,b):=(qx hab).mp ⟨ha_e2,hb_e2⟩
             exact he1.trans he2.symm
   have hdisj_T1_T2:∀ e₁∈goodEdges ι,∀ e₂∈EC,
       a∈insert (uOf e₁) e₁.toFinset->b∈insert (uOf e₁) e₁.toFinset →
       a∈insert (φ e₂) e₂.toFinset->b∈insert (φ e₂) e₂.toFinset->False:=by
     intro e₁ he₁ e₂ he₂ ha1 hb1 ha2 hb2
     have hsp1:=huOf_spec e₁ he₁
     have he1R:=qa.mp (qa.mp he₁).1
     have h2:=qa.mp he₂
     induction e₂ using Sym2.ind with
     | h u₂ v₂ =>
       have hu₂C:u₂∈C:=h2.2 u₂ (by simp)
       have hv₂C:v₂∈C:=h2.2 v₂ (by simp)
       have huv₂:G.Adj u₂ v₂:=qs.mp h2.1
       have hφ2:=hφ_mem u₂ hu₂C v₂ hv₂C ((hG'_C u₂ hu₂C v₂ hv₂C).mpr huv₂)
       by_cases haC:a∈C
       · have ha_eq1:a=uOf e₁:=by
           rcases qp.mp ha1 with h | h
           · exact h
           · exact absurd haC (rr.mp hdisj (he1R.2 a (qd.mp h)))
         have hb_e1:b∈e₁.toFinset:=by
           rcases qp.mp hb1 with h | h
           · exact absurd (ha_eq1.trans h.symm) hab
           · exact h
         have hbR:b∈R:=he1R.2 b (qd.mp hb_e1)
         have hb_eq2:b=φ s(u₂,v₂):=by
           rcases qp.mp hb2 with h | h
           · exact h
           · exact absurd hbR (qb.mp hdisj (h2.2 b (qd.mp h)))
         have ha_e2:a∈s(u₂,v₂):=by
           rcases qp.mp ha2 with h | h
           · exact absurd (h.trans hb_eq2.symm) hab
           · exact qd.mp h
         have hused:s(a,b)∈usedCross :=
           qr.mpr ⟨e₁,he₁,qh.mpr ⟨b,hb_e1,by rw [ha_eq1]⟩⟩
         rcases qe.mp ha_e2 with rfl | rfl
         · exact hφ2.2.1.2 (hb_eq2 ▸ hused)
         · exact hφ2.2.2.2 (hb_eq2 ▸ hused)
       · have ha_e1:a∈e₁.toFinset:=by
           rcases qp.mp ha1 with h | h
           · exact absurd (h ▸ hsp1.1) haC
           · exact h
         have haR:a∈R:=he1R.2 a (qd.mp ha_e1)
         have ha_eq2:a=φ s(u₂,v₂):=by
           rcases qp.mp ha2 with h | h
           · exact h
           · exact absurd haR (qb.mp hdisj (h2.2 a (qd.mp h)))
         have hb_e2:b∈s(u₂,v₂):=by
           rcases qp.mp hb2 with h | h
           · exact absurd (ha_eq2.trans h.symm) hab
           · exact qd.mp h
         have hbC:b∈C:=h2.2 b hb_e2
         have hb_eq1:b=uOf e₁:=by
           rcases qp.mp hb1 with h | h
           · exact h
           · exact absurd hbC (rr.mp hdisj (he1R.2 b (qd.mp h)))
         have hused:s(b,a)∈usedCross :=
           qr.mpr ⟨e₁,he₁,qh.mpr ⟨a,ha_e1,by rw [hb_eq1]⟩⟩
         rcases qe.mp hb_e2 with rfl | rfl
         · exact hφ2.2.1.2 (ha_eq2 ▸ hused)
         · exact hφ2.2.2.2 (ha_eq2 ▸ hused)
   rcases qm.mp hQ₁ with h1 | h1 <;> rcases qm.mp hQ₂ with h2 | h2
   · obtain ⟨_,_,e₁,he₁,rfl⟩:=hT1_cl Q₁ h1
     obtain ⟨_,_,e₂,he₂,rfl⟩:=hT1_cl Q₂ h2
     rw [hdisj_T1_T1 e₁ he₁ e₂ he₂ ha₁ hb₁ ha₂ hb₂]
   · obtain ⟨_,_,e₁,he₁,rfl⟩:=hT1_cl Q₁ h1
     obtain ⟨_,_,e₂,he₂,rfl⟩:=hT2_cl Q₂ h2
     exact absurd (hdisj_T1_T2 e₁ he₁ e₂ he₂ ha₁ hb₁ ha₂ hb₂) False.elim
   · obtain ⟨_,_,e₁,he₁,rfl⟩:=hT2_cl Q₁ h1
     obtain ⟨_,_,e₂,he₂,rfl⟩:=hT1_cl Q₂ h2
     exact absurd (hdisj_T1_T2 e₂ he₂ e₁ he₁ ha₂ hb₂ ha₁ hb₁) False.elim
   · obtain ⟨_,_,e₁,he₁,rfl⟩:=hT2_cl Q₁ h1
     obtain ⟨_,_,e₂,he₂,rfl⟩:=hT2_cl Q₂ h2
     rw [hdisj_T2_T2 e₁ he₁ e₂ he₂ ha₁ hb₁ ha₂ hb₂]
 have hP_part:G.IsCliqueEdgePartition P:=by
   constructor
   · intro Q hQ
     rcases qm.mp hQ with h12 | h3'
     · rcases qm.mp h12 with h1 | h2
       · obtain ⟨hc,hcl,_⟩:=hT1_cl Q h1
         exact ⟨by omega,hcl⟩
       · obtain ⟨hc,hcl,_⟩:=hT2_cl Q h2
         exact ⟨by omega,hcl⟩
     · rcases qh.mp h3' with ⟨e,he,rfl⟩
       have hadj:e∈G.edgeSet:=qs.mp (qk.mp he).1
       induction e using Sym2.ind with
       | h a b =>
         rw [qw,card_pair hadj.ne,coe_pair]
         exact ⟨le_rfl,isClique_pair.mpr (fun _ ↦ hadj)⟩
   · intro a b hab
     by_cases hcov:s(a,b)∈coveredByTri
     · rcases (qa.mp hcov).2 with ⟨Q,hQ,hQab⟩
       refine ⟨Q,⟨q8 _ hQ,hQab a (by simp),hQab b (by simp)⟩,?_⟩
       rintro Q' ⟨hQ'P,haQ',hbQ'⟩
       rcases qm.mp hQ'P with h12 | h3'
       · exact hT12_uniq Q' h12 Q hQ a b hab.ne haQ' hbQ' (hQab a (by simp)) (hQab b (by simp))
       · rcases qh.mp h3' with ⟨e,he,rfl⟩
         have hae:a∈e:=qd.mp haQ'
         have hbe:b∈e:=qd.mp hbQ'
         have heq:e=s(a,b):=(qx hab.ne).mp ⟨hae,hbe⟩
         exact absurd (heq ▸ hcov) (qk.mp he).2
     · have hmem3:s(a,b).toFinset∈T3 :=
         qh.mpr ⟨s(a,b),qk.mpr ⟨qs.mpr hab,hcov⟩,rfl⟩
       refine ⟨s(a,b).toFinset,⟨q9 _ hmem3,by simp,by simp⟩,?_⟩
       rintro Q' ⟨hQ'P,haQ',hbQ'⟩
       rcases qm.mp hQ'P with h12 | h3'
       · exfalso
         apply hcov
         rw [qa]
         exact ⟨qs.mpr hab,Q',h12,fun x hx ↦ by
           rcases qe.mp hx with rfl | rfl <;> assumption⟩
       · rcases qh.mp h3' with ⟨e,_,rfl⟩
         have heq:e=s(a,b):=(qx hab.ne).mp
           ⟨qd.mp haQ',qd.mp hbQ'⟩
         rw [heq]
 have hT1_card:T1.card=(goodEdges ι).card:=by
   rw [card_image_of_injOn]
   intro e₁ he₁ e₂ he₂ hEq
   dsimp only at hEq
   have hsp1:=huOf_spec e₁ he₁
   have he1R:=qa.mp (qa.mp he₁).1
   have he2R:=qa.mp (qa.mp he₂).1
   have hadj1:e₁∈G.edgeSet:=qs.mp he1R.1
   induction e₁ using Sym2.ind with
   | h a b =>
     have ha1:a∈insert (uOf s(a,b)) s(a,b).toFinset:=by simp
     have hb1:b∈insert (uOf s(a,b)) s(a,b).toFinset:=by simp
     have ha2:a∈insert (uOf e₂) e₂.toFinset:=hEq ▸ ha1
     have hb2:b∈insert (uOf e₂) e₂.toFinset:=hEq ▸ hb1
     have hsp2:=huOf_spec e₂ he₂
     have haR:a∈R:=he1R.2 a (by simp)
     have hbR:b∈R:=he1R.2 b (by simp)
     have ha_e2:a∈e₂:=by
       rcases qp.mp ha2 with h | h
       · exact absurd (h ▸ hsp2.1) (rr.mp hdisj haR)
       · exact qd.mp h
     have hb_e2:b∈e₂:=by
       rcases qp.mp hb2 with h | h
       · exact absurd (h ▸ hsp2.1) (rr.mp hdisj hbR)
       · exact qd.mp h
     exact ((qx hadj1.ne).mp ⟨ha_e2,hb_e2⟩).symm
 have hT2_card:T2.card=EC.card:=by
   rw [card_image_of_injOn]
   intro e₁ he₁ e₂ he₂ hEq
   dsimp only at hEq
   have h1:=qa.mp he₁
   have h2:=qa.mp he₂
   have hadj1:e₁∈G.edgeSet:=qs.mp h1.1
   induction e₁ using Sym2.ind with
   | h u₁ v₁ =>
     have hu₁C:u₁∈C:=h1.2 u₁ (by simp)
     have hv₁C:v₁∈C:=h1.2 v₁ (by simp)
     have hu1:u₁∈insert (φ s(u₁,v₁)) s(u₁,v₁).toFinset:=by simp
     have hv1:v₁∈insert (φ s(u₁,v₁)) s(u₁,v₁).toFinset:=by simp
     have hu2:u₁∈insert (φ e₂) e₂.toFinset:=hEq ▸ hu1
     have hv2:v₁∈insert (φ e₂) e₂.toFinset:=hEq ▸ hv1
     induction e₂ using Sym2.ind with
     | h u₂ v₂ =>
       have hφ2:=hφ_mem u₂ (h2.2 u₂ (by simp)) v₂ (h2.2 v₂ (by simp))
         ((hG'_C _ (h2.2 u₂ (by simp)) _ (h2.2 v₂ (by simp))).mpr (qs.mp h2.1))
       have hu_e2:u₁∈s(u₂,v₂):=by
         rcases qp.mp hu2 with h | h
         · exact absurd (h ▸ hφ2.1) (qb.mp hdisj hu₁C)
         · exact qd.mp h
       have hv_e2:v₁∈s(u₂,v₂):=by
         rcases qp.mp hv2 with h | h
         · exact absurd (h ▸ hφ2.1) (qb.mp hdisj hv₁C)
         · exact qd.mp h
       exact ((qx hadj1.ne).mp ⟨hu_e2,hv_e2⟩).symm
 have hT12_disj:Disjoint T1 T2:=by
   rw [qb]
   intro Q h1 h2
   obtain ⟨_,_,e₁,he₁,rfl⟩:=hT1_cl Q h1
   obtain ⟨_,_,e₂,he₂,hEq⟩:=hT2_cl _ h2
   have he1R:=qa.mp (qa.mp he₁).1
   have hadj1:e₁∈G.edgeSet:=qs.mp he1R.1
   induction e₁ using Sym2.ind with
   | h a b =>
     have ha1:a∈insert (uOf s(a,b)) s(a,b).toFinset:=by simp
     have hb1:b∈insert (uOf s(a,b)) s(a,b).toFinset:=by simp
     have ha2:a∈insert (φ e₂) e₂.toFinset:=hEq ▸ ha1
     have hb2:b∈insert (φ e₂) e₂.toFinset:=hEq ▸ hb1
     have haR:a∈R:=he1R.2 a (by simp)
     have hbR:b∈R:=he1R.2 b (by simp)
     have h2':=qa.mp he₂
     have ha_eq:a=φ e₂:=by
       rcases qp.mp ha2 with h | h
       · exact h
       · exact absurd haR (qb.mp hdisj (h2'.2 a (qd.mp h)))
     have hb_eq:b=φ e₂:=by
       rcases qp.mp hb2 with h | h
       · exact h
       · exact absurd hbR (qb.mp hdisj (h2'.2 b (qd.mp h)))
     exact hadj1.ne (ha_eq.trans hb_eq.symm)
 have hcov_card:coveredByTri.card=3*(T1.card+T2.card):=by
   have hbi:coveredByTri =
       (T1 ∪ T2).biUnion (fun Q ↦ G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈Q)):=by
     ext e
     simp only [coveredByTri,qr,qa]
     constructor
     · rintro ⟨he,Q,hQ,hsub⟩; exact ⟨Q,hQ,he,hsub⟩
     · rintro ⟨Q,hQ,he,hsub⟩; exact ⟨he,Q,hQ,hsub⟩
   rw [hbi,card_biUnion]
   · have h3_each:∀ Q∈T1 ∪ T2,(G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈Q)).card=3:=by
       intro Q hQ
       have hQcl:Q.card=3 ∧ G.IsClique (Q:Set (Fin n)):=by
         rcases qm.mp hQ with h | h
         · exact ⟨(hT1_cl Q h).1,(hT1_cl Q h).2.1⟩
         · exact ⟨(hT2_cl Q h).1,(hT2_cl Q h).2.1⟩
       have hbij:(G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈Q)).card=(Q.powersetCard 2).card:=by
         refine qz (fun e _ ↦ e.toFinset) ?_ ?_ ?_
         · intro e he
           rw [qa,qs] at he
           rw [rj]
           induction e using Sym2.ind with
           | h a b =>
             rw [qw,card_pair he.1.ne]
             exact ⟨fun x hx ↦ he.2 x (by simp at hx; rcases hx with rfl | rfl <;> simp),rfl⟩
         · intro e₁ he₁ e₂ he₂ hEq
           rw [qa,qs] at he₁ he₂
           induction e₁ using Sym2.ind with
           | h a b =>
             have ha:a∈e₂:=qd.mp (hEq ▸ (by simp))
             have hb:b∈e₂:=qd.mp (hEq ▸ (by simp))
             exact ((qx he₁.1.ne).mp ⟨ha,hb⟩).symm
         · intro s hs
           rw [rj] at hs
           obtain ⟨a,b,hab,rfl⟩:=card_eq_two.mp hs.2
           refine ⟨s(a,b),?_,by rw [qw]⟩
           rw [qa,qs]
           exact ⟨hQcl.2 (hs.1 (by simp)) (hs.1 (by simp)) hab,
             fun x hx ↦ by rcases qe.mp hx with rfl | rfl <;> exact hs.1 (by simp)⟩
       rw [hbij,card_powersetCard,hQcl.1]
       decide
     rw [sum_congr rfl h3_each,sum_const,card_union_of_disjoint hT12_disj,smul_eq_mul,mul_comm]
   · intro Q₁ hQ₁ Q₂ hQ₂ hne
     change Disjoint _ _
     rw [qb]
     intro e he₁ he₂
     rw [qa,qs] at he₁ he₂
     induction e using Sym2.ind with
     | h a b =>
       exact hne (hT12_uniq Q₁ hQ₁ Q₂ hQ₂ a b he₁.1.ne
         (he₁.2 a (by simp)) (he₁.2 b (by simp)) (he₂.2 a (by simp)) (he₂.2 b (by simp)))
 have hP_card_le:P.card<=G.edgeFinset.card - 2*((goodEdges ι).card+EC.card):=by
   have h1:P.card<=(T1 ∪ T2).card+T3.card:=rh _ _
   have h2:T3.card<=(G.edgeFinset \ coveredByTri).card:=rl
   have h3:(G.edgeFinset \ coveredByTri).card=G.edgeFinset.card - coveredByTri.card :=
     rc (qj _ _)
   have hcov_le:coveredByTri.card<=G.edgeFinset.card:=qi (qj _ _)
   rw [card_union_of_disjoint hT12_disj] at h1
   rw [hT1_card,hT2_card] at h1 hcov_card
   omega
 have hG_split:G.edgeFinset.card=EC.card+ECR.card+ER.card:=by
   have hpart:G.edgeFinset=EC ∪ ECR ∪ ER:=by
     ext e
     simp only [EC,ECR,ER,qm,qa]
     constructor
     · intro he
       induction e using Sym2.ind with
       | h a b =>
         have hmem_CR:∀ x:Fin n,x∈C ∨ x∈R:=fun x ↦ by
           have:x∈C ∪ R:=by rw [hCR]; exact mem_univ x
           exact qm.mp this
         rcases hmem_CR a with ha | ha <;> rcases hmem_CR b with hb | hb
         · left; left; exact ⟨he,fun x hx ↦ by rcases qe.mp hx with rfl | rfl <;> assumption⟩
         · left; right; exact ⟨he,⟨a,ha,by simp⟩,⟨b,hb,by simp⟩⟩
         · left; right; exact ⟨he,⟨b,hb,by simp⟩,⟨a,ha,by simp⟩⟩
         · right; exact ⟨he,fun x hx ↦ by rcases qe.mp hx with rfl | rfl <;> assumption⟩
     · rintro ((⟨he,_⟩ | ⟨he,_⟩) | ⟨he,_⟩) <;> exact he
   have hd1:Disjoint EC ECR:=by
     rw [qb]; intro e h1 h2
     rcases (qa.mp h2).2.2 with ⟨r,hr,hre⟩
     exact qb.mp hdisj ((qa.mp h1).2 r hre) hr
   have hd2:Disjoint (EC ∪ ECR) ER:=by
     rw [qb]; intro e h1 h2
     rcases qm.mp h1 with h | h
     · induction e using Sym2.ind with
       | h a _ => exact qb.mp hdisj ((qa.mp h).2 a (by simp)) ((qa.mp h2).2 a (by simp))
     · rcases (qa.mp h).2.1 with ⟨u,hu,hue⟩
       exact qb.mp hdisj hu ((qa.mp h2).2 u hue)
   rw [hpart,card_union_of_disjoint hd2,card_union_of_disjoint hd1]
 have hECR_le:ECR.card<=C.card*R.card:=by
   have hsub:ECR ⊆ (C ×ˢ R).image (fun p ↦ s(p.1,p.2)):=by
     intro e he
     rcases (qa.mp he).2 with ⟨⟨u,huC,hue⟩,⟨r,hrR,hre⟩⟩
     have hur:u ≠ r:=fun h ↦ qb.mp hdisj huC (h ▸ hrR)
     exact qh.mpr ⟨(u,r),mem_product.mpr ⟨huC,hrR⟩,((qx hur).mp ⟨hue,hre⟩).symm⟩
   exact le_trans (qi hsub) (le_trans rl (by rw [card_product]))
 have hEC_eq:EC.card=C.card.choose 2:=by
   have hbij:EC.card=(C.powersetCard 2).card:=by
     refine qz (fun e _ ↦ e.toFinset) ?_ ?_ ?_
     · intro e he
       rw [qa,qs] at he
       rw [rj]
       induction e using Sym2.ind with
       | h a b =>
         rw [qw,card_pair he.1.ne]
         exact ⟨fun x hx ↦ he.2 x (by simp at hx; rcases hx with rfl | rfl <;> simp),rfl⟩
     · intro e₁ he₁ e₂ he₂ hEq
       rw [qa,qs] at he₁ he₂
       induction e₁ using Sym2.ind with
       | h a b =>
         have ha:a∈e₂:=qd.mp (hEq ▸ (by simp))
         have hb:b∈e₂:=qd.mp (hEq ▸ (by simp))
         exact ((qx he₁.1.ne).mp ⟨ha,hb⟩).symm
     · intro s hs
       rw [rj] at hs
       obtain ⟨a,b,hab,rfl⟩:=card_eq_two.mp hs.2
       refine ⟨s(a,b),?_,by rw [qw]⟩
       rw [qa,qs]
       exact ⟨hCcl (hs.1 (by simp)) (hs.1 (by simp)) hab,
         fun x hx ↦ by rcases qe.mp hx with rfl | rfl <;> exact hs.1 (by simp)⟩
   rw [hbij,card_powersetCard]
 refine ⟨P,hP_part,?_⟩
 omega
set_option maxHeartbeats 800000 in
theorem main:H1->H2->H3->type_of% @Erdos81.erdos_81:=by
 intro h1 h2 h3
 let ε:ℝ:=1 / (10:ℝ) ^ 16
 have hε0:0 < ε:=by dsimp [ε]; positivity
 have hε1:ε < 1 / 100:=by dsimp [ε]; norm_num
 obtain ⟨L,η₀,n₁,hL4,hη₀,hfrac⟩:=thm_fracstability h1 hε0 hε1
 obtain ⟨n₂,hround⟩:=h2 L (by omega) (η₀ / 2) (by linarith)
 let N₀:ℕ:=max (max n₁ n₂) 1000000
 let Cconst:ℝ:=(N₀:ℝ)+10
 refine ⟨Cconst,?_⟩
 intro n
 induction n using Nat.strong_induction_on with
 | h n ih =>
   intro G hG
   classical
   by_cases hn_small:n<=N₀
   · obtain ⟨P,hP,hPcard⟩:=G.exists_isCliqueEdgePartition_card_eq
     refine ⟨P,hP,?_⟩
     have h1':P.card<=n.choose 2:=by
       rw [hPcard]
       simpa using G.card_edgeFinset_le_card_choose_two
     have h2':(n.choose 2:ℝ)<=(n:ℝ) ^ 2 / 2:=by
       by_cases hn0:n=0
       · simp [hn0]
       · have hnat:2*n.choose 2=n*(n - 1):=by
           rw [q3]
           have hev:=Nat.even_mul_pred_self n
           rcases hev with ⟨q,hq⟩
           omega
         have hR:(2:ℝ)*(n.choose 2:ℝ)=(n:ℝ)*((n:ℝ) - 1):=by
           have h':((2*n.choose 2:ℕ):ℝ)=((n*(n - 1):ℕ):ℝ):=by exact_mod_cast hnat
           push_cast [q2 (by omega:1<=n)] at h'
           exact h'
         nlinarith
     have hleR:(P.card:ℝ)<=(n.choose 2:ℝ):=by exact_mod_cast h1'
     have hnN:(n:ℝ)<=(N₀:ℝ):=by exact_mod_cast hn_small
     dsimp [Cconst]
     nlinarith
   · push Not at hn_small
     have hN₀_lt:max (max n₁ n₂) 1000000 < n:=hn_small
     have hn_ge_n1:n₁<=n:=le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN₀_lt.le
     have hn_ge_n2:n₂<=n:=le_trans (le_trans (re _ _) (le_max_left _ _)) hN₀_lt.le
     have hn_ge_M:1000000<=n:=le_trans (re _ _) hN₀_lt.le
     by_cases hlowdeg:∃ v:Fin n,((qc:Finset (Fin n)).filter (fun w ↦ G.Adj v w)).card*3 < n
     · obtain ⟨v,hvdeg⟩:=hlowdeg
       let S:Finset (Fin n):=(qc:Finset (Fin n)).erase v
       have hScard:S.card=n - 1:=by simp [S]
       let emb:Fin (n - 1) ↪ Fin n:=(S.orderEmbOfFin hScard).toEmbedding
       let G':SimpleGraph (Fin (n - 1)):=G.comap emb
       have hG'_ch:G'.IsChordal:=by
         intro k hk ⟨f⟩
         exact hG k hk ⟨⟨f.toEmbedding.trans emb,f.map_rel_iff⟩⟩
       obtain ⟨P',hP'_part,hP'_card⟩:=ih (n - 1) (by omega) G' hG'_ch
       let P1:Finset (Finset (Fin n)):=P'.image (fun Q ↦ Q.map emb)
       let P2:Finset (Finset (Fin n)) :=
         ((qc:Finset (Fin n)).filter (fun w ↦ G.Adj v w)).image (fun w ↦ ({v,w}:Finset (Fin n)))
       let P:=P1 ∪ P2
       have hP_part:G.IsCliqueEdgePartition P:=by
         constructor
         · intro Q hQ
           rcases qm.mp hQ with h1' | h2'
           · rcases qh.mp h1' with ⟨Q',hQ',rfl⟩
             have hq:=hP'_part.1 Q' hQ'
             refine ⟨by rw [card_map]; exact hq.1,?_⟩
             intro x hx y hy hxy
             rw [mem_coe,mem_map] at hx hy
             rcases hx with ⟨a,ha,rfl⟩
             rcases hy with ⟨b,hb,rfl⟩
             exact hq.2 ha hb (fun h ↦ hxy (congrArg emb h))
           · rcases qh.mp h2' with ⟨w,hw,rfl⟩
             have hvw:G.Adj v w:=(qa.mp hw).2
             rw [card_pair hvw.ne,coe_pair]
             exact ⟨le_rfl,isClique_pair.mpr (fun _ ↦ hvw)⟩
         · intro a b hab
           by_cases hav:a=v
           · subst hav
             refine ⟨{a,b},⟨q9 _ (qh.mpr ⟨b,qa.mpr ⟨mem_univ _,hab⟩,rfl⟩),
               by simp,by simp⟩,?_⟩
             rintro Q ⟨hQP,haQ,hbQ⟩
             rcases qm.mp hQP with h1' | h2'
             · rcases qh.mp h1' with ⟨Q',_,rfl⟩
               rcases mem_map.mp haQ with ⟨i,_,hi⟩
               have hiS:emb i∈S:=S.orderEmbOfFin_mem hScard i
               exact absurd hi (ql.mp hiS).1
             · rcases qh.mp h2' with ⟨w,hw,rfl⟩
               have hbw:b=w:=by
                 rcases qp.mp hbQ with h | h
                 · exact absurd h hab.ne.symm
                 · exact ro.mp h
               rw [hbw]
           · by_cases hbv:b=v
             · subst hbv
               refine ⟨{b,a},⟨q9 _ (qh.mpr ⟨a,qa.mpr ⟨mem_univ _,hab.symm⟩,rfl⟩),
                 by simp,by simp⟩,?_⟩
               rintro Q ⟨hQP,haQ,hbQ⟩
               rcases qm.mp hQP with h1' | h2'
               · rcases qh.mp h1' with ⟨Q',_,rfl⟩
                 rcases mem_map.mp hbQ with ⟨i,_,hi⟩
                 have hiS:emb i∈S:=S.orderEmbOfFin_mem hScard i
                 exact absurd hi (ql.mp hiS).1
               · rcases qh.mp h2' with ⟨w,hw,rfl⟩
                 have haw:a=w:=by
                   rcases qp.mp haQ with h | h
                   · exact absurd h hab.ne
                   · exact ro.mp h
                 rw [haw]
             · have haS:a∈S:=ql.mpr ⟨hav,mem_univ _⟩
               have hbS:b∈S:=ql.mpr ⟨hbv,mem_univ _⟩
               have hrange:=range_orderEmbOfFin S hScard
               obtain ⟨i,hi⟩:∃ i:Fin (n - 1),emb i=a:=by
                 have:a∈Set.range (S.orderEmbOfFin hScard):=by rw [hrange]; exact haS
                 exact this
               obtain ⟨j,hj⟩:∃ j:Fin (n - 1),emb j=b:=by
                 have:b∈Set.range (S.orderEmbOfFin hScard):=by rw [hrange]; exact hbS
                 exact this
               have hij:G'.Adj i j:=by simp [G',hi,hj,hab]
               obtain ⟨Q',⟨hQ'P,hiQ',hjQ'⟩,hQ'u⟩:=hP'_part.2 i j hij
               refine ⟨Q'.map emb,⟨q8 _ (qh.mpr ⟨Q',hQ'P,rfl⟩),
                 mem_map.mpr ⟨i,hiQ',hi⟩,mem_map.mpr ⟨j,hjQ',hj⟩⟩,?_⟩
               rintro Q ⟨hQP,haQ,hbQ⟩
               rcases qm.mp hQP with h1' | h2'
               · rcases qh.mp h1' with ⟨Q'',hQ''P,rfl⟩
                 rcases mem_map.mp haQ with ⟨i',hi'Q'',hi'⟩
                 rcases mem_map.mp hbQ with ⟨j',hj'Q'',hj'⟩
                 have hi_eq:i'=i:=emb.injective (hi'.trans hi.symm)
                 have hj_eq:j'=j:=emb.injective (hj'.trans hj.symm)
                 rw [hQ'u Q'' ⟨hQ''P,hi_eq ▸ hi'Q'',hj_eq ▸ hj'Q''⟩]
               · rcases qh.mp h2' with ⟨w,_,rfl⟩
                 rcases qp.mp haQ with h | h
                 · exact absurd h hav
                 · rcases qp.mp hbQ with h' | h'
                   · exact absurd h' hbv
                   · exact absurd ((ro.mp h).trans (ro.mp h').symm) hab.ne
       refine ⟨P,hP_part,?_⟩
       have hP_le:P.card<=P'.card+((qc:Finset (Fin n)).filter (fun w ↦ G.Adj v w)).card:=by
         calc
           P.card<=P1.card+P2.card:=rh P1 P2
           _<=P'.card+((qc:Finset (Fin n)).filter (fun w ↦ G.Adj v w)).card :=
                 Nat.add_le_add rl rl
       have hP_leR:(P.card:ℝ)<=(P'.card:ℝ) +
           (((qc:Finset (Fin n)).filter (fun w ↦ G.Adj v w)).card:ℝ):=by exact_mod_cast hP_le
       have hdegR:(((qc:Finset (Fin n)).filter (fun w ↦ G.Adj v w)).card:ℝ)*3<=(n:ℝ):=by
         have:((qc:Finset (Fin n)).filter (fun w ↦ G.Adj v w)).card*3<=n:=by omega
         exact_mod_cast this
       have hn1R:((n - 1:ℕ):ℝ)=(n:ℝ) - 1:=by
         rw [q2 (by omega:1<=n),Nat.cast_one]
       rw [hn1R] at hP'_card
       dsimp [Cconst] at hP'_card ⊢
       nlinarith
     ·
       push Not at hlowdeg
       by_cases hdual:∃ z:Sym2 (Fin n)->ℝ,
           (∀ Q:Finset (Fin n),2<=Q.card->Q.card<=L->G.IsClique (Q:Set (Fin n)) →
             ∑ e∈G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈Q),z e<=1) ∧
           (1 / 6 - η₀)*(n:ℝ) ^ 2<=∑ e∈G.edgeFinset,z e
       · obtain ⟨z,hz,hW_ge⟩:=hdual
         obtain ⟨A,hAcl,hAcard,hAerr⟩:=hfrac n hn_ge_n1 G hG z hz hW_ge
         let ρ:ℝ:=1 / 10000
         let lam:ℝ:=1 / 100
         let R_A:=(qc:Finset (Fin n)) \ A
         let Abad:=A.filter (fun u ↦ (ρ / 4)*(n:ℝ) < ((R_A.filter (fun r ↦ ¬ G.Adj u r)).card:ℝ))
         let A₀:=A \ Abad
         let R₀:=(qc:Finset (Fin n)) \ A₀
         have hA₀cl:G.IsClique (A₀:Set (Fin n)):=fun x hx y hy hxy ↦ hAcl (rb hx) (rb hy) hxy
         have hAbad_card:(Abad.card:ℝ)<=(4*ε / ρ)*(n:ℝ):=by
           have hsum_DA:∑ u∈A,((R_A.filter (fun r ↦ ¬ G.Adj u r)).card:ℝ) =
               ((A.card*(n - A.card) -
                 (G.edgeFinset.filter (fun e ↦ (∃ u∈A,u∈e) ∧ (∃ r∈R_A,r∈e))).card:ℕ):ℝ):=by
             let ERA:=G.edgeFinset.filter (fun e ↦ (∃ u∈A,u∈e) ∧ (∃ r∈R_A,r∈e))
             have hcard_bij:ERA.card=∑ u∈A,(R_A.filter (fun r ↦ G.Adj u r)).card:=by
               have h1:ERA.card =
                   (A.biUnion (fun u ↦ (R_A.filter (fun r ↦ G.Adj u r)).image (fun r ↦ (u,r)))).card:=by
                 symm
                 refine qz (fun p _ ↦ s(p.1,p.2)) ?_ ?_ ?_
                 · intro p hp
                   rcases qr.mp hp with ⟨u,huA,hpu⟩
                   rcases qh.mp hpu with ⟨r,hr,rfl⟩
                   rw [qa] at hr
                   rw [qa,qs]
                   exact ⟨hr.2,⟨u,huA,by simp⟩,⟨r,hr.1,by simp⟩⟩
                 · intro p₁ hp₁ p₂ hp₂ hEq
                   rcases qr.mp hp₁ with ⟨u₁,hu₁A,hp₁u⟩
                   rcases qh.mp hp₁u with ⟨r₁,hr₁,rfl⟩
                   rcases qr.mp hp₂ with ⟨u₂,hu₂A,hp₂u⟩
                   rcases qh.mp hp₂u with ⟨r₂,hr₂,rfl⟩
                   have hr₂R:r₂∈R_A:=(qa.mp hr₂).1
                   rcases qt.mp hEq with ⟨h1,h2⟩ | ⟨h1,_⟩
                   · exact Prod.ext h1 h2
                   · simp only at h1
                     exact absurd hu₁A (qk.mp (h1.symm ▸ hr₂R)).2
                 · intro e he
                   rw [qa,qs] at he
                   rcases he.2.1 with ⟨u,huA,hue⟩
                   rcases he.2.2 with ⟨r,hrR,hre⟩
                   have hur:u ≠ r:=fun h ↦ (qk.mp (h ▸ hrR)).2 huA
                   have heq:e=s(u,r):=(qx hur).mp ⟨hue,hre⟩
                   refine ⟨(u,r),qr.mpr ⟨u,huA,qh.mpr ⟨r,qa.mpr ⟨hrR,?_⟩,rfl⟩⟩,heq.symm⟩
                   rw [heq] at he; exact he.1
               rw [h1,card_biUnion]
               · refine sum_congr rfl (fun u _ ↦ card_image_of_injective _ (fun _ _ h ↦ (q5 h).2))
               · intro u₁ _ u₂ _ hne
                 change Disjoint _ _
                 rw [qb]; intro p hp₁ hp₂
                 rcases qh.mp hp₁ with ⟨_,_,rfl⟩
                 rcases qh.mp hp₂ with ⟨_,_,hEq⟩
                 exact hne (q5 hEq).1.symm
             have hRA_card:R_A.card=n - A.card:=by
               rw [rc (subset_univ A),card_univ,Fintype.card_fin]
             have htot:(∑ u∈A,(R_A.filter (fun r ↦ G.Adj u r)).card) +
                 (∑ u∈A,(R_A.filter (fun r ↦ ¬ G.Adj u r)).card)=A.card*(n - A.card):=by
               rw [← rp]
               have hterm:∀ u∈A,(R_A.filter (fun r ↦ G.Adj u r)).card +
                   (R_A.filter (fun r ↦ ¬ G.Adj u r)).card=n - A.card:=by
                 intro u _
                 simpa [hRA_card] using qy R_A (fun r ↦ G.Adj u r) (fun _ ↦ (1:ℕ))
               rw [sum_congr rfl hterm,sum_const,smul_eq_mul]
             have hsub:A.card*(n - A.card) - ERA.card=∑ u∈A,(R_A.filter (fun r ↦ ¬ G.Adj u r)).card:=by omega
             rw [hsub]; exact_mod_cast rfl
           have hmarkov:(Abad.card:ℝ)*((ρ / 4)*(n:ℝ))<=ε*(n:ℝ) ^ 2:=by
             calc
               (Abad.card:ℝ)*((ρ / 4)*(n:ℝ))=∑ _u∈Abad,(ρ / 4)*(n:ℝ):=by simp
               _<=∑ u∈Abad,((R_A.filter (fun r ↦ ¬ G.Adj u r)).card:ℝ) :=
                     sum_le_sum (fun u hu ↦ (qa.mp hu).2.le)
               _<=∑ u∈A,((R_A.filter (fun r ↦ ¬ G.Adj u r)).card:ℝ) :=
                     Finset.sum_le_sum_of_subset_of_nonneg (qj _ _) (fun _ _ _ ↦ q1 _)
               _<=ε*(n:ℝ) ^ 2:=by
                     rw [hsum_DA]
                     dsimp [R_A]
                     have hnn:(0:ℝ)<=((G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈qc \ A)).card:ℝ) :=
                       q1 _
                     linarith
           have hnR:(0:ℝ) < (n:ℝ):=by exact_mod_cast (by omega:0 < n)
           have hρ4:(0:ℝ) < (ρ / 4)*(n:ℝ):=by dsimp [ρ]; positivity
           have heq:(4*ε / ρ)*(n:ℝ)*((ρ / 4)*(n:ℝ))=ε*(n:ℝ) ^ 2:=by
             dsimp [ρ]; ring
           exact le_of_mul_le_mul_right (by linarith) hρ4
         have hA₀_miss:∀ u∈A₀,((R₀.filter (fun r ↦ ¬ G.Adj u r)).card:ℝ)<=(ρ / 4)*(n:ℝ):=by
           intro u hu
           have huA:u∈A:=(qk.mp hu).1
           have huNotBad:u ∉ Abad:=(qk.mp hu).2
           have h1:((R_A.filter (fun r ↦ ¬ G.Adj u r)).card:ℝ)<=(ρ / 4)*(n:ℝ):=by
             by_contra hgt
             push Not at hgt
             exact huNotBad (qa.mpr ⟨huA,hgt⟩)
           have hsub':R₀.filter (fun r ↦ ¬ G.Adj u r) ⊆ R_A.filter (fun r ↦ ¬ G.Adj u r):=by
             intro r hr
             rw [qa] at hr
             have hru:r ≠ u:=fun h ↦ (qk.mp hr.1).2 (h ▸ hu)
             have hrnotA:r ∉ A:=fun hrA ↦ hr.2 (hAcl huA hrA (Ne.symm hru))
             exact qa.mpr ⟨qk.mpr ⟨mem_univ _,hrnotA⟩,hr.2⟩
           exact le_trans (by exact_mod_cast qi hsub') h1
         have hER₀_card:((G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈R₀)).card:ℝ) ≤
             (ε+4*ε / ρ)*(n:ℝ) ^ 2:=by
           have hsub:G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈R₀) ⊆
               G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈R_A) ∪
               Abad.biUnion (fun x ↦ (qc:Finset (Fin n)).image (fun y ↦ s(x,y))):=by
             intro e he
             rw [qa] at he
             by_cases hRA:∀ x∈e,x∈R_A
             · exact q8 _ (qa.mpr ⟨he.1,hRA⟩)
             · push Not at hRA
               rcases hRA with ⟨x,hxe,hxnotRA⟩
               have hxA:x∈A:=by
                 by_contra hxnotA
                 exact hxnotRA (qk.mpr ⟨mem_univ _,hxnotA⟩)
               have hxR₀:x∈R₀:=he.2 x hxe
               have hxAbad:x∈Abad:=by
                 by_contra hxnot
                 exact (qk.mp hxR₀).2 (qk.mpr ⟨hxA,hxnot⟩)
               induction e using Sym2.ind with
               | h a b =>
                 rcases qe.mp hxe with rfl | rfl
                 · exact q9 _ (qr.mpr ⟨x,hxAbad,qh.mpr ⟨b,mem_univ _,rfl⟩⟩)
                 · exact q9 _ (qr.mpr ⟨x,hxAbad,qh.mpr ⟨a,mem_univ _,qo⟩⟩)
           have hbi:(Abad.biUnion (fun x ↦ (qc:Finset (Fin n)).image (fun y ↦ s(x,y)))).card ≤
               Abad.card*n:=by
             calc
               (Abad.biUnion (fun x ↦ (qc:Finset (Fin n)).image (fun y ↦ s(x,y)))).card
                  <=∑ x∈Abad,((qc:Finset (Fin n)).image (fun y ↦ s(x,y))).card:=card_biUnion_le
               _<=∑ _x∈Abad,n:=sum_le_sum (fun x _ ↦ le_trans rl (by simp))
               _=Abad.card*n:=by simp
           have hle1:((G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈R₀)).card:ℝ) ≤
               ((G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈R_A)).card:ℝ)+(Abad.card:ℝ)*(n:ℝ):=by
             have hnat:=le_trans (qi hsub) (le_trans (rh _ _) (Nat.add_le_add_left hbi _))
             exact_mod_cast hnat
           have hRA_le:((G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈R_A)).card:ℝ)<=ε*(n:ℝ) ^ 2:=by
             dsimp [R_A]
             have hnn:(0:ℝ)<=((A.card*(n - A.card) -
               (G.edgeFinset.filter (fun e ↦ (∃ u∈A,u∈e) ∧ (∃ r∈qc \ A,r∈e))).card:ℕ):ℝ) :=
               q1 _
             linarith
           have hAb_mul:(Abad.card:ℝ)*(n:ℝ)<=(4*ε / ρ)*(n:ℝ) ^ 2:=by
             have:=qg hAbad_card (q1 n)
             linarith
           rw [add_mul]
           exact le_trans hle1 (add_le_add hRA_le hAb_mul)
         have hωR₀:∀ Q ⊆ R₀,G.IsClique (Q:Set (Fin n))->(Q.card:ℝ)<=(1 / 100000:ℝ)*(n:ℝ):=by
           intro Q hQR₀ hQcl
           have h1:=clique_edges_le hQR₀ hQcl
           have h1R:(Q.card.choose 2:ℝ)<=(ε+4*ε / ρ)*(n:ℝ) ^ 2 :=
             le_trans (by exact_mod_cast h1) hER₀_card
           have hch:2*(Q.card.choose 2:ℝ)=(Q.card:ℝ)*((Q.card:ℝ) - 1):=by
             by_cases hq0:Q.card=0
             · simp [hq0]
             · have hnat:2*Q.card.choose 2=Q.card*(Q.card - 1):=by
                 rw [q3]
                 have hev:=Nat.even_mul_pred_self Q.card
                 rcases hev with ⟨q,hq⟩
                 omega
               have hR:((2*Q.card.choose 2:ℕ):ℝ)=((Q.card*(Q.card - 1):ℕ):ℝ):=by exact_mod_cast hnat
               push_cast [q2 (by omega:1<=Q.card)] at hR
               exact hR
           have hnR:(1000000:ℝ)<=(n:ℝ):=by exact_mod_cast hn_ge_M
           dsimp [ε,ρ] at h1R
           nlinarith
         let Y₀:=R₀.filter (fun y ↦ ρ*(n:ℝ)<=((R₀.filter (fun w ↦ G.Adj y w)).card:ℝ))
         have hY₀_complete:∀ a∈A₀,∀ y∈Y₀,G.Adj a y:=by
           intro a haA₀ y hyY₀
           by_contra hna
           have hyR₀:y∈R₀:=(qa.mp hyY₀).1
           have hay_ne:a ≠ y:=fun h ↦ (qk.mp hyR₀).2 (h ▸ haA₀)
           let CN:=R₀.filter (fun w ↦ G.Adj a w ∧ G.Adj y w)
           have hCN_card:(3 / 4)*ρ*(n:ℝ)<=(CN.card:ℝ):=by
             have hsub:R₀.filter (fun w ↦ G.Adj y w) ⊆
                 CN ∪ R₀.filter (fun w ↦ ¬ G.Adj a w):=by
               intro w hw
               rw [qa] at hw
               by_cases haw:G.Adj a w
               · exact q8 _ (qa.mpr ⟨hw.1,haw,hw.2⟩)
               · exact q9 _ (qa.mpr ⟨hw.1,haw⟩)
             have hle:((R₀.filter (fun w ↦ G.Adj y w)).card:ℝ) ≤
                 (CN.card:ℝ)+((R₀.filter (fun w ↦ ¬ G.Adj a w)).card:ℝ):=by
               exact_mod_cast le_trans (qi hsub) (rh _ _)
             have hydeg:=(qa.mp hyY₀).2
             have hamiss:=hA₀_miss a haA₀
             dsimp [ρ] at hydeg hamiss ⊢
             linarith
           have hCN_not_cl:¬ G.IsClique (CN:Set (Fin n)):=by
             intro hcl
             have hle:=hωR₀ CN (qj _ _) hcl
             have hnR:(1000000:ℝ)<=(n:ℝ):=by exact_mod_cast hn_ge_M
             dsimp [ρ] at hCN_card
             nlinarith
           unfold SimpleGraph.IsClique Set.Pairwise at hCN_not_cl
           push Not at hCN_not_cl
           rcases hCN_not_cl with ⟨w₁,hw₁,w₂,hw₂,hw12,hnw12⟩
           rw [mem_coe,qa] at hw₁ hw₂
           exact chordal_no_c4 hG hay_ne hna hw12 hnw12 hw₁.2.1 hw₂.2.1 hw₁.2.2 hw₂.2.2
         let U:=R₀.filter (fun x ↦ (R₀.card:ℝ) - lam*(n:ℝ) < ((R₀.filter (fun w ↦ G.Adj x w)).card:ℝ))
         have hA₀_card_bounds:(n:ℝ) / 3 - (1 / 10 ^ 10:ℝ)*(n:ℝ)<=(A₀.card:ℝ) ∧
             (A₀.card:ℝ)<=(n:ℝ) / 3+(1 / 10 ^ 10:ℝ)*(n:ℝ):=by
           have h1:=abs_le.mp hAcard
           have hsub:A₀.card=A.card - Abad.card:=rc (qj _ _)
           have hle:Abad.card<=A.card:=qi (qj _ _)
           have hR:(A₀.card:ℝ)=(A.card:ℝ) - (Abad.card:ℝ):=by
             rw [hsub,q2 hle]
           dsimp [ε,ρ] at h1 hAbad_card
           constructor <;> nlinarith
         have hR₀_card:(R₀.card:ℝ)=(n:ℝ) - (A₀.card:ℝ):=by
           have hle:A₀.card<=n:=by simpa using card_le_univ A₀
           rw [rc (subset_univ A₀),card_univ,Fintype.card_fin,q2 hle]
         have hU_sub_Y₀:U ⊆ Y₀:=by
           intro x hx
           rw [qa] at hx ⊢
           have hnR:(1000000:ℝ)<=(n:ℝ):=by exact_mod_cast hn_ge_M
           dsimp [ρ,lam] at hx ⊢
           exact ⟨hx.1,by linarith [hA₀_card_bounds.2,hR₀_card]⟩
         have hU_card:(U.card:ℝ)<=(1 / 10 ^ 9:ℝ)*(n:ℝ):=by
           have hsum_deg:∑ x∈R₀,(R₀.filter (fun w ↦ G.Adj x w)).card =
               2*(G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈R₀)).card:=by
             have h1:∑ x∈R₀,(R₀.filter (fun w ↦ G.Adj x w)).card =
                 ∑ x∈R₀,∑ e∈G.edgeFinset.filter (fun e ↦ ∀ y∈e,y∈R₀),if x∈e then 1 else 0:=by
               refine sum_congr rfl ?_
               intro x hx
               rw [sum_boole,Nat.cast_id]
               refine qz (fun w _ ↦ s(x,w)) ?_ ?_ ?_
               · intro w hw
                 rw [qa] at hw ⊢
                 rw [qa,qs]
                 refine ⟨⟨hw.2,fun y hy ↦ ?_⟩,by simp⟩
                 rcases qe.mp hy with rfl | rfl
                 · exact hx
                 · exact hw.1
               · intro w₁ hw₁ w₂ hw₂ hEq
                 rw [qa] at hw₁ hw₂
                 rcases qt.mp hEq with ⟨_,h⟩ | ⟨h,_⟩
                 · exact h
                 · exact absurd h hw₂.2.ne
               · intro e he
                 rw [qa,qa,qs] at he
                 induction e using Sym2.ind with
                 | h a b =>
                   rcases qe.mp he.2 with rfl | rfl
                   · exact ⟨b,qa.mpr ⟨he.1.2 b (by simp),he.1.1⟩,rfl⟩
                   · exact ⟨a,qa.mpr ⟨he.1.2 a (by simp),he.1.1.symm⟩,qo⟩
             rw [h1,sum_comm]
             have h2:∀ e∈G.edgeFinset.filter (fun e ↦ ∀ y∈e,y∈R₀),
                 ∑ x∈R₀,(if x∈e then 1 else 0)=2:=by
               intro e he
               rw [qa,qs] at he
               rw [sum_boole,Nat.cast_id]
               induction e using Sym2.ind with
               | h a b =>
                 have hfilt:R₀.filter (fun x ↦ x∈s(a,b))={a,b}:=by
                   ext x; simp only [qa,qe,qp,ro]
                   exact ⟨fun h ↦ h.2,fun h ↦ ⟨by rcases h with rfl | rfl <;> exact he.2 _ (by simp),h⟩⟩
                 rw [hfilt,card_pair he.1.ne]
             rw [sum_congr rfl h2,sum_const,smul_eq_mul,mul_comm]
           have hsum_U:(U.card:ℝ)*((n:ℝ) / 2) ≤
               2*((G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈R₀)).card:ℝ):=by
             calc
               (U.card:ℝ)*((n:ℝ) / 2)=∑ _x∈U,(n:ℝ) / 2:=by simp
               _<=∑ x∈U,((R₀.filter (fun w ↦ G.Adj x w)).card:ℝ):=by
                     refine sum_le_sum ?_
                     intro x hx
                     have h1:=(qa.mp hx).2
                     dsimp [lam] at h1
                     linarith [hA₀_card_bounds.2,hR₀_card]
               _<=∑ x∈R₀,((R₀.filter (fun w ↦ G.Adj x w)).card:ℝ) :=
                     Finset.sum_le_sum_of_subset_of_nonneg (qj _ _) (fun _ _ _ ↦ q1 _)
               _=2*((G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈R₀)).card:ℝ):=by exact_mod_cast hsum_deg
           have hnR:(0:ℝ) < (n:ℝ):=by exact_mod_cast (by omega:0 < n)
           dsimp [ε,ρ] at hER₀_card
           nlinarith
         let C:=A₀ ∪ U
         let R:=R₀ \ U
         have hCR_disj:Disjoint C R:=by
           rw [qb]
           intro x hxC hxR
           rw [qk] at hxR
           rcases qm.mp hxC with hxA | hxU
           · exact (qk.mp hxR.1).2 hxA
           · exact hxR.2 hxU
         have hCR_univ:C ∪ R=qc:=by
           ext x
           simp only [C,R,R₀,qm,qk,mem_univ,true_and,iff_true]
           by_cases h1:x∈A₀
           · exact Or.inl (Or.inl h1)
           · by_cases h2:x∈U
             · exact Or.inl (Or.inr h2)
             · exact Or.inr ⟨h1,h2⟩
         have hC_clique:G.IsClique (C:Set (Fin n)):=by
           intro x hx y hy hxy
           rw [mem_coe,qm] at hx hy
           rcases hx with hxA | hxU <;> rcases hy with hyA | hyU
           · exact hA₀cl hxA hyA hxy
           · exact hY₀_complete x hxA y (hU_sub_Y₀ hyU)
           · exact (hY₀_complete y hyA x (hU_sub_Y₀ hxU)).symm
           · by_contra hna
             let CN:=R₀.filter (fun w ↦ G.Adj x w ∧ G.Adj y w)
             have hCN_card:(R₀.card:ℝ) - 2*lam*(n:ℝ)<=(CN.card:ℝ):=by
               have hmiss:∀ z∈U,((R₀.filter (fun w ↦ ¬ G.Adj z w)).card:ℝ)<=lam*(n:ℝ):=by
                 intro z hz
                 have h1:=(qa.mp hz).2
                 have hpart:((R₀.filter (fun w ↦ G.Adj z w)).card:ℝ) +
                     ((R₀.filter (fun w ↦ ¬ G.Adj z w)).card:ℝ)=(R₀.card:ℝ):=by
                   have hnat:(R₀.filter (fun w ↦ G.Adj z w)).card +
                       (R₀.filter (fun w ↦ ¬ G.Adj z w)).card=R₀.card:=by
                     simpa using qy R₀ (fun w ↦ G.Adj z w) (fun _ ↦ (1:ℕ))
                   exact_mod_cast hnat
                 linarith
               have hsub:R₀ ⊆ CN ∪ R₀.filter (fun w ↦ ¬ G.Adj x w) ∪ R₀.filter (fun w ↦ ¬ G.Adj y w):=by
                 intro w hw
                 by_cases h1:G.Adj x w
                 · by_cases h2:G.Adj y w
                   · exact q8 _ (q8 _ (qa.mpr ⟨hw,h1,h2⟩))
                   · exact q9 _ (qa.mpr ⟨hw,h2⟩)
                 · exact q8 _ (q9 _ (qa.mpr ⟨hw,h1⟩))
               have hle:(R₀.card:ℝ)<=(CN.card:ℝ) +
                   ((R₀.filter (fun w ↦ ¬ G.Adj x w)).card:ℝ) +
                   ((R₀.filter (fun w ↦ ¬ G.Adj y w)).card:ℝ):=by
                 exact_mod_cast le_trans (qi hsub)
                   (le_trans (rh _ _) (Nat.add_le_add_right (rh _ _) _))
               linarith [hmiss x hxU,hmiss y hyU]
             have hCN_not_cl:¬ G.IsClique (CN:Set (Fin n)):=by
               intro hcl
               have hle:=hωR₀ CN (qj _ _) hcl
               have hnR:(1000000:ℝ)<=(n:ℝ):=by exact_mod_cast hn_ge_M
               dsimp [lam] at hCN_card
               nlinarith [hA₀_card_bounds.2,hR₀_card]
             unfold SimpleGraph.IsClique Set.Pairwise at hCN_not_cl
             push Not at hCN_not_cl
             rcases hCN_not_cl with ⟨w₁,hw₁,w₂,hw₂,hw12,hnw12⟩
             rw [mem_coe,qa] at hw₁ hw₂
             exact chordal_no_c4 hG hxy hna hw12 hnw12 hw₁.2.1 hw₂.2.1 hw₁.2.2 hw₂.2.2
         have hC_card_eq:(C.card:ℝ)=(A₀.card:ℝ)+(U.card:ℝ):=by
           have hd:Disjoint A₀ U:=disjoint_sdiff.mono_right (qj _ _)
           exact_mod_cast card_union_of_disjoint hd
         have hR_card_eq:(R.card:ℝ)=(R₀.card:ℝ) - (U.card:ℝ):=by
           have hle:U.card<=R₀.card:=qi (qj _ _)
           rw [rc (qj _ _),q2 hle]
         have hU_nn:(0:ℝ)<=(U.card:ℝ):=q1 _
         have hc3:3<=C.card:=by
           have hnR:(1000000:ℝ)<=(n:ℝ):=by exact_mod_cast hn_ge_M
           have hCR:(3:ℝ)<=(C.card:ℝ):=by linarith [hA₀_card_bounds.1,hC_card_eq,hU_nn]
           exact_mod_cast hCR
         let σ:ℕ:=Nat.floor (2*ρ*(n:ℝ))
         let τ:ℕ:=Nat.floor (lam*(n:ℝ))
         let wR:ℕ:=Nat.floor ((1 / 100000:ℝ)*(n:ℝ))
         let ΔR:ℕ:=Nat.floor ((R.card:ℝ) - (lam / 2)*(n:ℝ))
         have hσ_bound:∀ x∈R,(C.filter (fun u ↦ ¬ G.Adj x u)).card<=σ:=by
           intro x hxR
           have hxR₀:x∈R₀:=(qk.mp hxR).1
           have hR_ineq:((C.filter (fun u ↦ ¬ G.Adj x u)).card:ℝ)<=2*ρ*(n:ℝ):=by
             by_cases hxY:x∈Y₀
             · have hsub:C.filter (fun u ↦ ¬ G.Adj x u) ⊆ U:=by
                 intro u hu
                 rw [qa] at hu
                 rcases qm.mp hu.1 with huA | huU
                 · exact absurd (hY₀_complete u huA x hxY).symm hu.2
                 · exact huU
               have hle:((C.filter (fun u ↦ ¬ G.Adj x u)).card:ℝ)<=(U.card:ℝ):=by
                 exact_mod_cast qi hsub
               dsimp [ρ]; linarith [hU_card]
             · have hdegR₀:((R₀.filter (fun w ↦ G.Adj x w)).card:ℝ) < ρ*(n:ℝ):=by
                 by_contra hge; push Not at hge
                 exact hxY (qa.mpr ⟨hxR₀,hge⟩)
               have hdegG:(n:ℝ) / 3<=(((qc:Finset (Fin n)).filter (fun w ↦ G.Adj x w)).card:ℝ):=by
                 have h1:=hlowdeg x
                 have h1R:(n:ℝ)<=(((qc:Finset (Fin n)).filter (fun w ↦ G.Adj x w)).card:ℝ)*3:=by
                   exact_mod_cast h1
                 linarith
               have hdegA₀:(n:ℝ) / 3 - ρ*(n:ℝ)<=((A₀.filter (fun u ↦ G.Adj x u)).card:ℝ):=by
                 have hsub:(qc:Finset (Fin n)).filter (fun w ↦ G.Adj x w) ⊆
                     A₀.filter (fun u ↦ G.Adj x u) ∪ R₀.filter (fun w ↦ G.Adj x w):=by
                   intro w hw
                   rw [qa] at hw
                   by_cases hwA:w∈A₀
                   · exact q8 _ (qa.mpr ⟨hwA,hw.2⟩)
                   · exact q9 _ (qa.mpr ⟨qk.mpr ⟨mem_univ _,hwA⟩,hw.2⟩)
                 have hle:(((qc:Finset (Fin n)).filter (fun w ↦ G.Adj x w)).card:ℝ) ≤
                     ((A₀.filter (fun u ↦ G.Adj x u)).card:ℝ)+((R₀.filter (fun w ↦ G.Adj x w)).card:ℝ):=by
                   exact_mod_cast le_trans (qi hsub) (rh _ _)
                 have hle':(n:ℝ) / 3 ≤
                     ((A₀.filter (fun u ↦ G.Adj x u)).card:ℝ)+((R₀.filter (fun w ↦ G.Adj x w)).card:ℝ) :=
                   le_trans hdegG hle
                 dsimp [ρ] at hdegR₀ ⊢
                 linarith
               have hmissA₀:((A₀.filter (fun u ↦ ¬ G.Adj x u)).card:ℝ) ≤
                   (A₀.card:ℝ) - ((n:ℝ) / 3 - ρ*(n:ℝ)):=by
                 have hpart:((A₀.filter (fun u ↦ G.Adj x u)).card:ℝ) +
                     ((A₀.filter (fun u ↦ ¬ G.Adj x u)).card:ℝ)=(A₀.card:ℝ):=by
                   have hnat:(A₀.filter (fun u ↦ G.Adj x u)).card +
                       (A₀.filter (fun u ↦ ¬ G.Adj x u)).card=A₀.card:=by
                     simpa using qy A₀ (fun u ↦ G.Adj x u) (fun _ ↦ (1:ℕ))
                   exact_mod_cast hnat
                 linarith
               have hsub:C.filter (fun u ↦ ¬ G.Adj x u) ⊆ A₀.filter (fun u ↦ ¬ G.Adj x u) ∪ U:=by
                 intro u hu
                 rw [qa] at hu
                 rcases qm.mp hu.1 with huA | huU
                 · exact q8 _ (qa.mpr ⟨huA,hu.2⟩)
                 · exact q9 _ huU
               have hle:((C.filter (fun u ↦ ¬ G.Adj x u)).card:ℝ) ≤
                   ((A₀.filter (fun u ↦ ¬ G.Adj x u)).card:ℝ)+(U.card:ℝ):=by
                 exact_mod_cast le_trans (qi hsub) (rh _ _)
               dsimp [ρ] at hmissA₀ ⊢
               linarith [hA₀_card_bounds.2,hU_card]
           exact Nat.le_floor hR_ineq
         have hτ_bound:∀ u∈C,(R.filter (fun r ↦ ¬ G.Adj u r)).card<=τ:=by
           intro u huC
           have hR_ineq:((R.filter (fun r ↦ ¬ G.Adj u r)).card:ℝ)<=lam*(n:ℝ):=by
             have hsub:R.filter (fun r ↦ ¬ G.Adj u r) ⊆ R₀.filter (fun r ↦ ¬ G.Adj u r) :=
               filter_subset_filter _ rb
             have hle:((R.filter (fun r ↦ ¬ G.Adj u r)).card:ℝ) ≤
                 ((R₀.filter (fun r ↦ ¬ G.Adj u r)).card:ℝ):=by exact_mod_cast qi hsub
             rcases qm.mp huC with huA | huU
             · dsimp [ρ,lam] at *; linarith [hA₀_miss u huA]
             · have h1:=(qa.mp huU).2
               have hpart:((R₀.filter (fun w ↦ G.Adj u w)).card:ℝ) +
                   ((R₀.filter (fun w ↦ ¬ G.Adj u w)).card:ℝ)=(R₀.card:ℝ):=by
                 have hnat:(R₀.filter (fun w ↦ G.Adj u w)).card +
                     (R₀.filter (fun w ↦ ¬ G.Adj u w)).card=R₀.card:=by
                   simpa using qy R₀ (fun w ↦ G.Adj u w) (fun _ ↦ (1:ℕ))
                 exact_mod_cast hnat
               linarith
           exact Nat.le_floor hR_ineq
         have hΔR_bound:∀ x∈R,(R.filter (fun w ↦ G.Adj x w)).card<=ΔR:=by
           intro x hxR
           have hxR₀:x∈R₀:=(qk.mp hxR).1
           have hxnotU:x ∉ U:=(qk.mp hxR).2
           have h1:((R₀.filter (fun w ↦ G.Adj x w)).card:ℝ)<=(R₀.card:ℝ) - lam*(n:ℝ):=by
             by_contra hgt; push Not at hgt
             exact hxnotU (qa.mpr ⟨hxR₀,hgt⟩)
           have hsub:R.filter (fun w ↦ G.Adj x w) ⊆ R₀.filter (fun w ↦ G.Adj x w) :=
             filter_subset_filter _ rb
           have hle:((R.filter (fun w ↦ G.Adj x w)).card:ℝ) ≤
               (R.card:ℝ) - (lam / 2)*(n:ℝ):=by
             have h2:((R.filter (fun w ↦ G.Adj x w)).card:ℝ) ≤
                 ((R₀.filter (fun w ↦ G.Adj x w)).card:ℝ):=by exact_mod_cast qi hsub
             dsimp [lam] at h1 ⊢
             linarith [hR_card_eq,hU_card]
           exact Nat.le_floor hle
         have hdeg_R:∀ S ⊆ R,S.Nonempty->∃ v∈S,(S.filter (fun w ↦ G.Adj v w)).card<=wR:=by
           intro S hSR hSne
           have hne':(S \ ∅).Nonempty:=by simpa using hSne
           obtain ⟨v,hvS,hvSimp⟩:=exists_simplicial_outside_clique h1 hG S ∅ (by simp) hne'
           rw [sdiff_empty] at hvS
           refine ⟨v,hvS,?_⟩
           have hsub:S.filter (fun w ↦ G.Adj v w) ⊆ R₀ :=
             (qj _ _).trans (hSR.trans rb)
           exact Nat.le_floor (hωR₀ _ hsub hvSimp)
         let k:ℕ:=max C.card (ΔR+wR)
         have hck:C.card<=k:=le_max_left _ _
         have hΔk:ΔR+wR<=k:=re _ _
         have hk1:1<=k:=by omega
         obtain ⟨colR₀,hcolR₀⟩:=degenerate_edge_coloring hΔk hk1 R.card R rfl hΔR_bound hdeg_R
         let ER:=G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈R)
         have hcolR₀_edge:∀ e₁∈ER,∀ e₂∈ER,e₁ ≠ e₂->colR₀ e₁=colR₀ e₂ →
             ∀ x,x∈e₁->x ∉ e₂:=by
           intro e₁ he₁ e₂ he₂ hne hceq x hx₁ hx₂
           rw [qa,qs] at he₁ he₂
           induction e₁ using Sym2.ind with
           | h a₁ b₁ =>
             induction e₂ using Sym2.ind with
             | h a₂ b₂ =>
               have ha₁R:a₁∈R:=he₁.2 a₁ (by simp)
               have hb₁R:b₁∈R:=he₁.2 b₁ (by simp)
               have ha₂R:a₂∈R:=he₂.2 a₂ (by simp)
               have hb₂R:b₂∈R:=he₂.2 b₂ (by simp)
               rcases qe.mp hx₁ with rfl | rfl <;> rcases qe.mp hx₂ with h | h
               · subst h
                 have hne':b₁ ≠ b₂:=fun hb ↦ hne (by rw [hb])
                 exact hcolR₀ x ha₁R b₁ hb₁R b₂ hb₂R hne' he₁.1 he₂.1 hceq
               · subst h
                 have hne':b₁ ≠ a₂:=fun hb ↦ hne (by rw [hb,qo])
                 exact hcolR₀ x ha₁R b₁ hb₁R a₂ ha₂R hne' he₁.1 he₂.1.symm (by simpa [qo] using hceq)
               · subst h
                 have hne':a₁ ≠ b₂:=fun ha ↦ hne (by rw [ha,qo])
                 exact hcolR₀ x hb₁R a₁ ha₁R b₂ hb₂R hne' he₁.1.symm he₂.1 (by simpa [qo] using hceq)
               · subst h
                 have hne':a₁ ≠ a₂:=fun ha ↦ hne (by rw [ha])
                 exact hcolR₀ x hb₁R a₁ ha₁R a₂ ha₂R hne' he₁.1.symm he₂.1.symm (by simpa [qo] using hceq)
         have hER_nd:∀ e∈ER,¬ e.IsDiag:=fun e he ↦ G.not_isDiag_of_mem_edgeSet (qs.mp (qa.mp he).1)
         obtain ⟨colR,hcolR_prop,hcolR_bal⟩:=balanced_edge_coloring hk1 ER hER_nd colR₀ hcolR₀_edge
         have hnR:(1000000:ℝ)<=(n:ℝ):=by exact_mod_cast hn_ge_M
         have hσR:(σ:ℝ)<=2*ρ*(n:ℝ):=Nat.floor_le (by dsimp [ρ]; positivity)
         have hτR:(τ:ℝ)<=lam*(n:ℝ):=Nat.floor_le (by dsimp [lam]; positivity)
         have hwRR:(wR:ℝ)<=(1 / 100000:ℝ)*(n:ℝ):=Nat.floor_le (by positivity)
         have hΔRR:(ΔR:ℝ)<=(R.card:ℝ) - (lam / 2)*(n:ℝ) :=
           Nat.floor_le (by dsimp [lam]; linarith [hR_card_eq,hR₀_card,hA₀_card_bounds.2,hU_card])
         have hcap1:k<=2*(C.card - 2*σ):=by
           have h2σ:2*σ<=C.card:=by
             have:(2*(σ:ℝ))<=(C.card:ℝ):=by
               dsimp [ρ] at hσR; linarith [hA₀_card_bounds.1,hC_card_eq,hU_nn]
             exact_mod_cast this
           have hkR:(k:ℝ)<=2*((C.card:ℝ) - 2*(σ:ℝ)):=by
             dsimp [k]
             rw [Nat.cast_max,max_le_iff]
             constructor
             · dsimp [ρ] at hσR; linarith [hA₀_card_bounds.1,hC_card_eq,hU_nn]
             · push_cast
               dsimp [ρ,lam] at hσR hΔRR
               linarith [hA₀_card_bounds.1,hA₀_card_bounds.2,hC_card_eq,hR_card_eq,hR₀_card,hU_card,hwRR]
           have hcast:((2*(C.card - 2*σ):ℕ):ℝ)=2*((C.card:ℝ) - 2*(σ:ℝ)):=by
             push_cast [q2 h2σ]; ring
           exact_mod_cast (hcast ▸ hkR)
         have hcap2:3*((C.card+1) / 2)+4*(τ+2*(ER.card / k+1))<=R.card+3:=by
           have hER_le:(ER.card:ℝ)<=(ε+4*ε / ρ)*(n:ℝ) ^ 2:=by
             have hsub:ER ⊆ G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈R₀):=by
               intro e he; rw [qa] at he ⊢
               exact ⟨he.1,fun x hx ↦ rb (he.2 x hx)⟩
             exact le_trans (by exact_mod_cast qi hsub) hER₀_card
           have hERk:((ER.card / k:ℕ):ℝ)<=(1 / 10 ^ 9:ℝ)*(n:ℝ):=by
             have hmul:(ER.card / k:ℕ)*k<=ER.card:=Nat.div_mul_le_self ER.card k
             have hmulR:((ER.card / k:ℕ):ℝ)*(k:ℝ)<=(ER.card:ℝ):=by exact_mod_cast hmul
             have hk_ge:(n:ℝ) / 4<=(k:ℝ):=by
               have:(C.card:ℝ)<=(k:ℝ):=by exact_mod_cast hck
               linarith [hA₀_card_bounds.1,hC_card_eq,hU_nn]
             have hq1:((ER.card / k:ℕ):ℝ)*((n:ℝ) / 4)<=(ER.card:ℝ) :=
               le_trans (qf hk_ge (q1 _)) hmulR
             have hq2:((ER.card / k:ℕ):ℝ)*((n:ℝ) / 4)<=((1 / 10 ^ 9:ℝ)*(n:ℝ))*((n:ℝ) / 4):=by
               dsimp [ε,ρ] at hER_le
               have hn2:(0:ℝ)<=(n:ℝ) ^ 2:=sq_nonneg _
               have hcoeff:(1 / (10:ℝ) ^ 16+4*(1 / (10:ℝ) ^ 16) / (1 / 10000))*(n:ℝ) ^ 2 ≤
                   (1 / (4*10 ^ 9:ℝ))*(n:ℝ) ^ 2 :=
                 qg (by norm_num) hn2
               have hrhs:((1 / 10 ^ 9:ℝ)*(n:ℝ))*((n:ℝ) / 4)=(1 / (4*10 ^ 9:ℝ))*(n:ℝ) ^ 2:=by ring
               linarith
             exact le_of_mul_le_mul_right hq2 (by linarith:(0:ℝ) < (n:ℝ) / 4)
           have hdiv2:(((C.card+1) / 2:ℕ):ℝ)<=((C.card:ℝ)+1) / 2:=by
             have hnat:((C.card+1) / 2)*2<=C.card+1:=Nat.div_mul_le_self (C.card+1) 2
             have hR:(((C.card+1) / 2:ℕ):ℝ)*2<=(C.card:ℝ)+1:=by exact_mod_cast hnat
             linarith
           have hgoalR :
               (3:ℝ)*(((C.card+1) / 2:ℕ):ℝ) +
               4*((τ:ℝ)+2*(((ER.card / k:ℕ):ℝ)+1))<=(R.card:ℝ)+3:=by
             dsimp [lam] at hτR
             linarith [hA₀_card_bounds.1,hA₀_card_bounds.2,hC_card_eq,hR_card_eq,hR₀_card,hU_card,hdiv2,hERk]
           exact_mod_cast hgoalR
         obtain ⟨P,hP_part,hP_card⟩ :=
           lem_absorption h3 C R hCR_disj hCR_univ hC_clique hc3 hck hσ_bound hτ_bound hcap1
             colR hcolR_prop hcolR_bal hcap2
         refine ⟨P,hP_part,?_⟩
         have hP_leR:(P.card:ℝ)<=(C.card:ℝ)*(R.card:ℝ) - (C.card.choose 2:ℝ):=by
           have hle:C.card.choose 2<=C.card*R.card:=by
             have h1:C.card.choose 2<=C.card*C.card:=by
               rw [q3]
               exact le_trans (Nat.div_le_self _ _) (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
             have hCR_le:C.card<=R.card:=by
               have:(C.card:ℝ)<=(R.card:ℝ):=by
                 linarith [hA₀_card_bounds.1,hA₀_card_bounds.2,hC_card_eq,hR_card_eq,hR₀_card,hU_card]
               exact_mod_cast this
             exact le_trans h1 (Nat.mul_le_mul_left C.card hCR_le)
           have hR:(P.card:ℝ)<=((C.card*R.card - C.card.choose 2:ℕ):ℝ):=by exact_mod_cast hP_card
           rw [q2 hle] at hR
           push_cast at hR
           exact hR
         have hchoose2:2*(C.card.choose 2:ℝ)=(C.card:ℝ)*((C.card:ℝ) - 1):=by
           have hnat:2*C.card.choose 2=C.card*(C.card - 1):=by
             rw [q3]
             have hev:=Nat.even_mul_pred_self C.card
             rcases hev with ⟨q,hq⟩
             omega
           have hR:((2*C.card.choose 2:ℕ):ℝ)=((C.card*(C.card - 1):ℕ):ℝ):=by exact_mod_cast hnat
           push_cast [q2 (by omega:1<=C.card)] at hR
           exact hR
         have hCR_sum:(C.card:ℝ)+(R.card:ℝ)=(n:ℝ):=by
           have hnat:C.card+R.card=n:=by
             rw [← card_union_of_disjoint hCR_disj,hCR_univ,card_univ,Fintype.card_fin]
           exact_mod_cast hnat
         have hquad:(C.card:ℝ)*(R.card:ℝ) - (C.card.choose 2:ℝ)<=(2*(n:ℝ)+1) ^ 2 / 24:=by
           have hRsub:(R.card:ℝ)=(n:ℝ) - (C.card:ℝ):=by linarith
           have hch:(C.card.choose 2:ℝ)=(C.card:ℝ)*((C.card:ℝ) - 1) / 2:=by linarith
           have hid:(2*(n:ℝ)+1) ^ 2 / 24 - ((C.card:ℝ)*((n:ℝ) - (C.card:ℝ)) -
               (C.card:ℝ)*((C.card:ℝ) - 1) / 2) =
               (3 / 2:ℝ)*((C.card:ℝ) - (2*(n:ℝ)+1) / 6) ^ 2:=by ring
           have hsq:(0:ℝ)<=(3 / 2:ℝ)*((C.card:ℝ) - (2*(n:ℝ)+1) / 6) ^ 2:=by positivity
           rw [hRsub,hch]
           linarith
         have hCconst_ge:(1:ℝ)<=Cconst:=by
           dsimp [Cconst]
           have:(0:ℝ)<=(N₀:ℝ):=q1 _
           linarith
         have hlin:(2*(n:ℝ)+1) ^ 2 / 24<=(n:ℝ) ^ 2 / 6+Cconst*(n:ℝ):=by
           have h1':(n:ℝ)<=Cconst*(n:ℝ):=by
             have:=qg hCconst_ge (show (0:ℝ)<=(n:ℝ) by linarith)
             linarith
           linarith
         linarith
       ·
         push Not at hdual
         obtain ⟨P,hP_part,hP_card⟩ :=
           hround n hn_ge_n2 G ((1 / 6 - η₀)*(n:ℝ) ^ 2) (fun z hz ↦ (hdual z hz).le)
         refine ⟨P,hP_part,?_⟩
         have hCpos:0<=Cconst*(n:ℝ):=by dsimp [Cconst]; positivity
         nlinarith [sq_nonneg (n:ℝ)]
end OMA.R_Erdos81_erdos_81_R1
section CompositionH1
namespace OMA.ChordalSeparators
open SimpleGraph
variable {V:Type*} {G:SimpleGraph V}
lemma cycle_adj_iff_succ {n:ℕ} [NeZero n] (hn:2<=n) (i j:Fin n) :
   (cycleGraph n).Adj i j ↔ i+1=j ∨ j+1=i:=by
 obtain ⟨m,rfl⟩:=Nat.exists_eq_add_of_le' hn
 simp only [cycleGraph_adj,sub_eq_iff_eq_add,add_comm,eq_comm,or_comm]
lemma cycle_getVert_succ {a:V} (p:G.Walk a a) [NeZero p.length] (hp:p.IsCycle) (i:Fin p.length) :
   p.getVert (i+1:Fin p.length).val=p.getVert (i.val+1):=by
 have hl:=hp.three_le_length
 have hone:(1:Fin p.length).val=1:=by simp [Nat.mod_eq_of_lt (by omega:1 < p.length)]
 rw [Fin.val_add,hone]
 by_cases h:i.val+1 < p.length
 · rw [Nat.mod_eq_of_lt h]
 · have he:i.val+1=p.length:=by omega
   simp [he]
lemma induced_cycle_of_chordless {a:V} (p:G.Walk a a) (hp:p.IsCycle)
   (hc:p.IsChordless):(cycleGraph p.length).IsIndContained G:=by
 have hl:=hp.three_le_length
 let:NeZero p.length:=⟨by omega⟩
 let f:Fin p.length->V:=fun i => p.getVert i.val
 have hinj:Function.Injective f:=by
   intro i j hij
   apply Fin.ext
   exact hp.getVert_injOn' (by have:=i.isLt; simp only [Set.mem_ofPred_eq]; omega)
     (by have:=j.isLt; simp only [Set.mem_ofPred_eq]; omega) hij
 have hadj:∀ i:Fin p.length,G.Adj (f i) (f (i+1)):=by
   intro i
   dsimp [f]
   rw [cycle_getVert_succ p hp i]
   exact p.adj_getVert_succ i.isLt
 refine ⟨⟨⟨f,hinj⟩,?_⟩⟩
 intro i j
 rw [cycle_adj_iff_succ (by omega)]
 constructor
 · intro hij
   have he:=hc.mem_edges (p.getVert_mem_support i.val) (p.getVert_mem_support j.val) hij
   obtain ⟨k,hk,he⟩:=(p.mk_mem_edges_iff_exists).mp he
   let t:Fin p.length:=⟨k,hk⟩
   have he':s(f t,f (t+1))=s(f i,f j):=by
     simpa only [f,cycle_getVert_succ p hp,t] using he
   simp only [Sym2.eq,Sym2.rel_iff',Prod.mk.injEq,Prod.swap_prod_mk] at he'
   rcases he' with ⟨hti,htj⟩ | ⟨htj,hti⟩
   · have hti':=hinj hti
     have htj':=hinj htj
     exact Or.inl (hti' ▸ htj')
   · have htj':=hinj htj
     have hti':=hinj hti
     exact Or.inr (htj' ▸ hti')
 · rintro (h | h)
   · exact h ▸ hadj i
   · exact (h ▸ hadj j).symm
lemma shortest_isChordless {a b:V} (p:G.Walk a b) (hp:p.length=G.dist a b) :
   p.IsChordless:=by
 have key:∀ i j:ℕ,i<=j->j<=p.length->G.Adj (p.getVert i) (p.getVert j) →
     s(p.getVert i,p.getVert j)∈p.edges:=by
   intro i j hij hj hAdj
   let q:=(p.take i).append (hAdj.toWalk.append (p.drop j))
   have hmin:=dist_le q
   rw [← hp] at hmin
   simp only [q,Walk.length_append,Walk.take_length,Adj.length_toWalk,
     Walk.drop_length] at hmin
   have hne:i ≠ j:=fun h => hAdj.ne (congrArg p.getVert h)
   have he:j=i+1:=by omega
   exact (p.mk_mem_edges_iff_exists).mpr ⟨i,by omega,by rw [he]⟩
 apply Walk.isChordless_iff_forall_mem_edges.mpr
 intro x y hx hy hxy
 obtain ⟨i,hi,hil⟩:=p.mem_support_iff_exists_getVert.mp hx
 obtain ⟨j,hj,hjl⟩:=p.mem_support_iff_exists_getVert.mp hy
 rw [← hi,← hj] at hxy ⊢
 rcases le_total i j with hij | hji
 · exact key i j hij hjl hxy
 · simpa only [qo] using key j i hji hil hxy.symm
lemma chordal_no_chordless_cycle (hG:G.IsChordal) {a:V} (p:G.Walk a a)
   (hp:p.IsCycle) (hl:4<=p.length):¬ p.IsChordless:=by
 intro hc
 exact hG p.length hl (induced_cycle_of_chordless p hp hc)
end OMA.ChordalSeparators
namespace OMA.ChordalSeparators
open SimpleGraph
variable {V W:Type*} {G:SimpleGraph V} {H:SimpleGraph W}
lemma chordless_map (f:G ↪g H) {a b:V} (p:G.Walk a b)
   (hp:p.IsChordless):(p.map f.toHom).IsChordless:=by
 apply Walk.isChordless_iff_forall_mem_edges.mpr
 intro x y hx hy hxy
 simp only [Walk.support_map,List.mem_map] at hx hy
 obtain ⟨x',hx',rfl⟩:=hx
 obtain ⟨y',hy',rfl⟩:=hy
 have hxy':G.Adj x' y':=f.map_adj_iff.mp hxy
 rw [Walk.edges_map]
 exact List.mem_map.mpr ⟨s(x',y'),hp.mem_edges hx' hy' hxy',rfl⟩
lemma exists_chordless_path_inside {a b:V} (T:Set V) (w:G.Walk a b)
   (hw:∀ x∈w.support,x∈T) :
   ∃ p:G.Walk a b,p.IsPath ∧ p.IsChordless ∧ ∀ x∈p.support,x∈T:=by
 let wi:=w.induce T hw
 obtain ⟨q,hq,hlen⟩:=wi.reachable.exists_path_of_dist
 have hinside:∀ x∈(q.map (Embedding.induce T).toHom).support,x∈T:=by
   intro x hx
   rw [Walk.support_map] at hx
   obtain ⟨x',_,rfl⟩:=List.mem_map.mp hx
   exact x'.property
 exact ⟨q.map (Embedding.induce T).toHom,hq.map Subtype.val_injective,
   chordless_map (Embedding.induce T) q (shortest_isChordless q hlen),hinside⟩
end OMA.ChordalSeparators
namespace OMA.ChordalSeparators
open Finset SimpleGraph
variable {V:Type*}
def Separates (G:SimpleGraph V) (S C:Finset V) (a b:V):Prop :=
 C ⊆ S ∧ a ∉ C ∧ b ∉ C ∧
   ∀ w:G.Walk a b,(∀ x∈w.support,x∈S)->∃ x∈w.support,x∈C
def MinimalSeparator (G:SimpleGraph V) (S C:Finset V) (a b:V):Prop :=
 Separates G S C a b ∧ ∀ D:Finset V,D ⊆ C->Separates G S D a b->C ⊆ D
def ReachesAvoiding (G:SimpleGraph V) (S C:Finset V) (a x:V):Prop :=
 ∃ w:G.Walk a x,∀ y∈w.support,y∈S ∧ y ∉ C
lemma walk_has_interior {G:SimpleGraph V} {a b:V}
   (hab:a ≠ b) (hnab:¬ G.Adj a b) (w:G.Walk a b) :
   ∃ x∈w.support,x ≠ a ∧ x ≠ b:=by
 cases w with
 | nil => exact (hab rfl).elim
 | @cons _ c _ hac w =>
   refine ⟨c,?_,hac.ne.symm,fun h => hnab (h ▸ hac)⟩
   simp [w.start_mem_support]
lemma exists_minimal_separator (G:SimpleGraph V) (S:Finset V) (a b:V)
   (hab:a ≠ b) (hnab:¬ G.Adj a b) :
   ∃ C:Finset V,MinimalSeparator G S C a b:=by
 classical
 have hfull:Separates G S (S \ {a,b}) a b:=by
   refine ⟨rb,by simp,by simp,?_⟩
   intro w hw
   obtain ⟨x,hx,hxa,hxb⟩:=walk_has_interior hab hnab w
   exact ⟨x,hx,qk.mpr ⟨hw x hx,by simp [hxa,hxb]⟩⟩
 obtain ⟨C,hC,hmin⟩:=exists_minimal_of_wellFoundedLT
   (fun C:Finset V => Separates G S C a b) ⟨S \ {a,b},hfull⟩
 exact ⟨C,hC,fun D hDC hD => hmin hD hDC⟩
lemma separator_sides [DecidableEq V] (G:SimpleGraph V) (S C:Finset V) (a b:V)
   (ha:a∈S) (hb:b∈S) (hsep:Separates G S C a b) :
   ∃ L R:Finset V,S=L ∪ R ∪ C ∧
     Disjoint L R ∧ Disjoint L C ∧ Disjoint R C ∧ a∈L ∧ b∈R ∧
     (∀ x∈L,∀ y∈R,¬ G.Adj x y):=by
 classical
 let L:=S.filter (ReachesAvoiding G S C a)
 let R:=S \ (L ∪ C)
 have hLS:L ⊆ S:=qj _ _
 have hLC:∀ x∈L,x ∉ C:=by
   intro x hx
   obtain ⟨w,hw⟩:=(qa.mp hx).2
   exact (hw x w.end_mem_support).2
 have haL:a∈L:=by
   refine qa.mpr ⟨ha,.intro .nil ?_⟩
   simpa using And.intro ha hsep.2.1
 have hbL:b ∉ L:=by
   intro hbL
   obtain ⟨w,hw⟩:=(qa.mp hbL).2
   obtain ⟨x,hx,hxC⟩:=hsep.2.2.2 w (fun y hy => (hw y hy).1)
   exact (hw x hx).2 hxC
 refine ⟨L,R,?_,?_,?_,?_,haL,?_,?_⟩
 · ext x
   have hxL:x∈L->x∈S:=fun h => hLS h
   have hxC:x∈C->x∈S:=fun h => hsep.1 h
   simp only [qm,R,qk]
   tauto
 · simp [R,qb]; tauto
 · exact qb.mpr (fun x hxL hxC => hLC x hxL hxC)
 · simp [R,qb]
 · exact qk.mpr ⟨hb,by simp [hbL,hsep.2.2.1]⟩
 · intro x hxL y hyR hxy
   obtain ⟨w,hw⟩:=(qa.mp hxL).2
   have hyS:y∈S:=(qk.mp hyR).1
   have hyC:y ∉ C:=fun hyC => (qk.mp hyR).2 (q9 L hyC)
   have hyL:y∈L:=by
     refine qa.mpr ⟨hyS,w.concat hxy,?_⟩
     intro z hz
     simp only [Walk.support_concat,List.mem_append,List.mem_singleton] at hz
     rcases hz with hz | rfl
     · exact hw z hz
     · exact ⟨hyS,hyC⟩
   exact (qk.mp hyR).2 (q8 C hyL)
lemma finite_separator_exists [DecidableEq V] (G:SimpleGraph V) (S:Finset V) (a b:V)
   (ha:a∈S) (hb:b∈S) (hab:a ≠ b) (hnab:¬ G.Adj a b) :
   ∃ L R C:Finset V,S=L ∪ R ∪ C ∧
     Disjoint L R ∧ Disjoint L C ∧ Disjoint R C ∧ a∈L ∧ b∈R ∧
     (∀ x∈L,∀ y∈R,¬ G.Adj x y) ∧ MinimalSeparator G S C a b:=by
 classical
 obtain ⟨C,hC⟩:=exists_minimal_separator G S a b hab hnab
 obtain ⟨L,R,hp,hLR,hLC,hRC,haL,hbR,hcross⟩:=separator_sides G S C a b ha hb hC.1
 exact ⟨L,R,C,hp,hLR,hLC,hRC,haL,hbR,hcross,hC⟩
end OMA.ChordalSeparators
namespace OMA.ChordalSeparators
open Finset SimpleGraph
variable {V:Type*} [DecidableEq V] {G:SimpleGraph V}
lemma minimal_separator_path {S C:Finset V} {a b c:V}
   (hmin:MinimalSeparator G S C a b) (hc:c∈C) :
   ∃ p:G.Walk a b,p.IsPath ∧ c∈p.support ∧
     ∀ x∈p.support,x∈S ∧ (x∈C->x=c):=by
 classical
 have hnot:¬ Separates G S (C.erase c) a b:=by
   intro h
   exact notMem_erase c C (hmin.2 (C.erase c) (rn c C) h hc)
 have hex:∃ w:G.Walk a b,(∀ x∈w.support,x∈S) ∧
     ∀ x∈w.support,x ∉ C.erase c:=by
   by_contra! h
   apply hnot
   refine ⟨(rn c C).trans hmin.1.1,?_,?_,?_⟩
   · exact fun ha => hmin.1.2.1 (mem_of_mem_erase ha)
   · exact fun hb => hmin.1.2.2.1 (mem_of_mem_erase hb)
   · intro w hw
     simpa using h w hw
 obtain ⟨w,hwS,hwC⟩:=hex
 have hpS:∀ x∈w.bypass.support,x∈S ∧ (x∈C->x=c):=by
   intro x hx
   have hxw:=w.support_bypass_subset_support hx
   refine ⟨hwS x hxw,?_⟩
   intro hxC
   by_contra hxc
   exact hwC x hxw (ql.mpr ⟨hxc,hxC⟩)
 have hcP:c∈w.bypass.support:=by
   obtain ⟨x,hx,hxC⟩:=hmin.1.2.2.2 w.bypass (fun y hy => (hpS y hy).1)
   exact (hpS x hx).2 hxC ▸ hx
 exact ⟨w.bypass,w.bypass_isPath,hcP,hpS⟩
lemma path_stays_side {S L R C:Finset V}
   (hS:S=L ∪ R ∪ C) (hcross:∀ x∈L,∀ y∈R,¬ G.Adj x y)
   {a c:V} (p:G.Walk a c) :
   p.IsPath->a∈L->(∀ x∈p.support,x∈S ∧ (x∈C->x=c)) →
     ∀ x∈p.support,x∈L ∨ x=c:=by
 induction p with
 | nil =>
   intro _ _ _ x hx
   exact Or.inr (by simpa using hx)
 | @cons a d c had w ih =>
   intro hp ha hw
   have hpw:w.IsPath:=hp.of_cons
   have hw':∀ x∈w.support,x∈S ∧ (x∈C->x=c):=by
     intro x hx
     exact hw x (by simp [hx])
   by_cases hdc:d=c
   · subst d
     have hn:w=.nil:=(Walk.isPath_iff_nil.mp hpw).eq_nil
     subst w
     intro x hx
     simp only [Walk.support_cons,Walk.support_nil,List.mem_cons,List.not_mem_nil,or_false] at hx
     rcases hx with rfl | rfl
     · exact Or.inl ha
     · exact Or.inr rfl
   · have hdC:d ∉ C:=fun h => hdc ((hw' d w.start_mem_support).2 h)
     have hdS:=(hw' d w.start_mem_support).1
     rw [hS] at hdS
     have hdL:d∈L:=by
       exact ((qm.mp hdS).resolve_right hdC |> qm.mp).resolve_right
         (fun hd => hcross a ha d hd had)
     intro x hx
     simp only [Walk.support_cons,List.mem_cons] at hx
     rcases hx with rfl | hx
     · exact Or.inl ha
     · exact ih hpw hdL hw' x hx
end OMA.ChordalSeparators
namespace OMA.ChordalSeparators
open Finset SimpleGraph
variable {V:Type*} [DecidableEq V] {G:SimpleGraph V}
lemma separator_vertex_paths {S L R C:Finset V} {a b c:V}
   (hS:S=L ∪ R ∪ C) (hcross:∀ x∈L,∀ y∈R,¬ G.Adj x y)
   (ha:a∈L) (hb:b∈R) (hmin:MinimalSeparator G S C a b) (hc:c∈C) :
   (∃ p:G.Walk a c,∀ x∈p.support,x∈L ∨ x=c) ∧
   (∃ q:G.Walk b c,∀ x∈q.support,x∈R ∨ x=c):=by
 obtain ⟨p,hp,hcP,hw⟩:=minimal_separator_path hmin hc
 constructor
 · refine ⟨p.takeUntil c hcP,path_stays_side hS hcross _ (hp.takeUntil hcP) ha ?_⟩
   intro x hx
   exact hw x (p.support_takeUntil_subset_support hcP hx)
 · have hS':S=R ∪ L ∪ C:=by rwa [union_comm R L]
   have hcross':∀ x∈R,∀ y∈L,¬ G.Adj x y :=
     fun x hx y hy h => hcross y hy x hx h.symm
   refine ⟨(p.dropUntil c hcP).reverse,
     path_stays_side hS' hcross' _ (hp.dropUntil hcP).reverse hb ?_⟩
   intro x hx
   simp only [Walk.support_reverse,List.mem_reverse] at hx
   exact hw x (p.support_dropUntil_subset_support hcP hx)
omit [DecidableEq V] in
lemma path_between_through_side {X:Finset V} {a u v:V}
   (p:G.Walk a u) (q:G.Walk a v)
   (hp:∀ x∈p.support,x∈X ∨ x=u)
   (hq:∀ x∈q.support,x∈X ∨ x=v) :
   ∃ r:G.Walk u v,r.IsPath ∧ r.IsChordless ∧
     ∀ x∈r.support,x∈X ∨ x=u ∨ x=v:=by
 apply exists_chordless_path_inside {x | x∈X ∨ x=u ∨ x=v} (p.reverse.append q)
 intro x hx
 simp only [Walk.mem_support_append_iff] at hx
 rcases hx with hx | hx
 · simp only [Walk.support_reverse,List.mem_reverse] at hx
   rcases hp x hx with h | h
   · exact Or.inl h
   · exact Or.inr (Or.inl h)
 · rcases hq x hx with h | h
   · exact Or.inl h
   · exact Or.inr (Or.inr h)
end OMA.ChordalSeparators
namespace OMA.ChordalSeparators
open Finset SimpleGraph
variable {V:Type*} {G:SimpleGraph V}
lemma cycle_from_two_sides {L R:Finset V} (hLR:Disjoint L R)
   (hcross:∀ x∈L,∀ y∈R,¬ G.Adj x y) {u v:V}
   (huv:u ≠ v) (hnuv:¬ G.Adj u v) (p q:G.Walk u v)
   (hp:p.IsPath) (hq:q.IsPath) (hcp:p.IsChordless) (hcq:q.IsChordless)
   (hpS:∀ x∈p.support,x∈L ∨ x=u ∨ x=v)
   (hqS:∀ x∈q.support,x∈R ∨ x=u ∨ x=v) :
   (p.append q.reverse).IsCycle ∧ 4<=(p.append q.reverse).length ∧
     (p.append q.reverse).IsChordless:=by
 have hinter:∀ x∈p.support,x∈q.support->x=u ∨ x=v:=by
   intro x hx hy
   rcases hpS x hx with hxL | h
   · rcases hqS x hy with hxR | h
     · exact (qb.mp hLR hxL hxR).elim
     · exact h
   · exact h
 have hpnot:u ∉ p.support.tail:=by
   have h:=hp.support_nodup
   rw [← p.cons_tail_support,List.nodup_cons] at h
   exact h.1
 have hqnot:v ∉ q.reverse.support.tail:=by
   have h:=hq.reverse.support_nodup
   rw [← q.reverse.cons_tail_support,List.nodup_cons] at h
   exact h.1
 have htail:p.support.tail.Disjoint q.reverse.support.tail:=by
   intro x hx hy
   have hxP:=List.mem_of_mem_tail hx
   have hxQ:x∈q.support:=by
     simpa only [Walk.support_reverse,List.mem_reverse] using List.mem_of_mem_tail hy
   rcases hinter x hxP hxQ with rfl | rfl
   · exact hpnot hx
   · exact hqnot hy
 have length_two:∀ w:G.Walk u v,2<=w.length:=by
   intro w
   have h0:w.length ≠ 0:=fun h => huv (Walk.eq_of_length_eq_zero h)
   have h1:w.length ≠ 1:=fun h => hnuv (Walk.adj_of_length_eq_one h)
   omega
 have hpLen:=length_two p
 have hqLen:=length_two q
 refine ⟨hp.isCycle_append hq.reverse htail (Or.inl (by omega)),?_,?_⟩
 · simp only [Walk.length_append,Walk.length_reverse]
   omega
 · have edgeP {x y:V} (h:s(x,y)∈p.edges):s(x,y)∈(p.append q.reverse).edges:=by
     simp only [Walk.edges_append,List.mem_append]
     exact Or.inl h
   have edgeQ {x y:V} (h:s(x,y)∈q.edges):s(x,y)∈(p.append q.reverse).edges:=by
     simp only [Walk.edges_append,Walk.edges_reverse,List.mem_append,List.mem_reverse]
     exact Or.inr h
   have crossEdge:∀ x∈p.support,∀ y∈q.support,G.Adj x y →
       s(x,y)∈(p.append q.reverse).edges:=by
     intro x hx y hy hxy
     rcases hpS x hx with hxL | rfl | rfl
     · rcases hqS y hy with hyR | rfl | rfl
       · exact (hcross x hxL y hyR hxy).elim
       · exact edgeP (hcp.mem_edges hx p.start_mem_support hxy)
       · exact edgeP (hcp.mem_edges hx p.end_mem_support hxy)
     · exact edgeQ (hcq.mem_edges q.start_mem_support hy hxy)
     · exact edgeQ (hcq.mem_edges q.end_mem_support hy hxy)
   apply Walk.isChordless_iff_forall_mem_edges.mpr
   intro x y hx hy hxy
   simp only [Walk.mem_support_append_iff,Walk.support_reverse,List.mem_reverse] at hx hy
   rcases hx with hx | hx <;> rcases hy with hy | hy
   · exact edgeP (hcp.mem_edges hx hy hxy)
   · exact crossEdge x hx y hy hxy
   · simpa only [qo] using crossEdge y hy x hx hxy.symm
   · exact edgeQ (hcq.mem_edges hx hy hxy)
end OMA.ChordalSeparators
namespace OMA.ChordalSeparators
open Finset SimpleGraph
variable {V:Type*} [DecidableEq V] {G:SimpleGraph V}
lemma minimal_separator_isClique (hG:G.IsChordal) {S C:Finset V} {a b:V}
   (ha:a∈S) (hb:b∈S) (hmin:MinimalSeparator G S C a b) :
   G.IsClique (C:Set V):=by
 obtain ⟨L,R,hS,hLR,_,_,haL,hbR,hcross⟩:=separator_sides G S C a b ha hb hmin.1
 intro u hu v hv huv
 by_contra hnuv
 obtain ⟨⟨pu,hpu⟩,⟨qu,hqu⟩⟩:=separator_vertex_paths hS hcross haL hbR hmin hu
 obtain ⟨⟨pv,hpv⟩,⟨qv,hqv⟩⟩:=separator_vertex_paths hS hcross haL hbR hmin hv
 obtain ⟨p,hp,hcp,hpS⟩:=path_between_through_side pu pv hpu hpv
 obtain ⟨q,hq,hcq,hqS⟩:=path_between_through_side qu qv hqu hqv
 obtain ⟨hcyc,hlen,hchordless⟩:=cycle_from_two_sides hLR hcross huv hnuv p q hp hq hcp hcq hpS hqS
 exact chordal_no_chordless_cycle hG (p.append q.reverse) hcyc hlen hchordless
end OMA.ChordalSeparators
namespace OMA.ChordalSeparators
open Finset SimpleGraph
private lemma simplicial_outside_clique {n:ℕ} (G:SimpleGraph (Fin n))
   [DecidableRel G.Adj] (T C:Finset (Fin n)) (hC:G.IsClique (C:Set (Fin n)))
   (hout:∃ x∈T,x ∉ C)
   (ih:(∃ u∈T,∃ v∈T,u ≠ v ∧ ¬ G.Adj u v) →
     ∃ u∈T,∃ v∈T,u ≠ v ∧ ¬ G.Adj u v ∧
       G.IsClique ((T.filter (G.Adj u)):Set (Fin n)) ∧
       G.IsClique ((T.filter (G.Adj v)):Set (Fin n))) :
   ∃ x∈T,x ∉ C ∧ G.IsClique ((T.filter (G.Adj x)):Set (Fin n)):=by
 classical
 by_cases hT:G.IsClique (T:Set (Fin n))
 · obtain ⟨x,hx,hxC⟩:=hout
   exact ⟨x,hx,hxC,fun _ hy _ hz hne => hT (qa.mp hy).1 (qa.mp hz).1 hne⟩
 · obtain ⟨u,v,huv,hna⟩:=(G.not_isClique_iff).mp hT
   obtain ⟨x,hx,y,hy,hxy,hna,hsx,hsy⟩:=ih
     ⟨u,u.property,v,v.property,fun h => huv (q6 h),hna⟩
   by_cases hxC:x∈C
   · exact ⟨y,hy,fun hyC => hna (hC hxC hyC hxy),hsy⟩
   · exact ⟨x,hx,hxC,hsx⟩
private lemma lift_side_clique {V:Type*} [DecidableEq V] {G:SimpleGraph V}
   [DecidableRel G.Adj] {S L R C:Finset V} {u:V}
   (hS:S=L ∪ R ∪ C) (hcross:∀ x∈L,∀ y∈R,¬ G.Adj x y) (hu:u∈L)
   (hc:G.IsClique (((L ∪ C).filter (G.Adj u)):Set V)) :
   G.IsClique ((S.filter (G.Adj u)):Set V):=by
 apply Set.Pairwise.mono _ hc
 intro x hx
 obtain ⟨hxS,hux⟩:=qa.mp hx
 have hxR:x ∉ R:=fun h => hcross u hu x h hux
 rw [hS] at hxS
 simp only [qm] at hxS
 exact qa.mpr ⟨by simpa [hxR] using hxS,hux⟩
end OMA.ChordalSeparators
open OMA.ChordalSeparators Finset SimpleGraph
theorem OMA.erdos81_h1:OMA.R_Erdos81_erdos_81_R1.H1:=by
 classical
 intro n G _ hch S
 induction S using Finset.strongInductionOn with
 | _ S ih =>
   intro hnon
   obtain ⟨a,ha,b,hb,hab,hnab⟩:=hnon
   obtain ⟨L,R,C,hS,hLR,hLC,hRC,haL,hbR,hcross,hsep⟩ :=
     finite_separator_exists G S a b ha hb hab hnab
   have hC:=minimal_separator_isClique hch ha hb hsep
   have haC:a ∉ C:=fun h => qb.mp hLC haL h
   have hbC:b ∉ C:=fun h => qb.mp hRC hbR h
   have hleft:L ∪ C ⊂ S:=by
     apply (ssubset_iff_of_subset (by
       rw [hS]
       intro x hx
       simp only [qm] at hx ⊢
       tauto)).mpr
     exact ⟨b,hb,fun h => (qm.mp h).elim
       (fun h => qb.mp hLR h hbR) hbC⟩
   have hright:R ∪ C ⊂ S:=by
     apply (ssubset_iff_of_subset (by
       rw [hS]
       intro x hx
       simp only [qm] at hx ⊢
       tauto)).mpr
     exact ⟨a,ha,fun h => (qm.mp h).elim
       (fun h => qb.mp hLR haL h) haC⟩
   obtain ⟨u,hu,huC,hus⟩:=simplicial_outside_clique G (L ∪ C) C hC
     ⟨a,q8 C haL,haC⟩ (ih (L ∪ C) hleft)
   obtain ⟨v,hv,hvC,hvs⟩:=simplicial_outside_clique G (R ∪ C) C hC
     ⟨b,q8 C hbR,hbC⟩ (ih (R ∪ C) hright)
   have huL:u∈L:=(qm.mp hu).resolve_right huC
   have hvR:v∈R:=(qm.mp hv).resolve_right hvC
   refine ⟨u,hleft.subset hu,v,hright.subset hv,?_,hcross u huL v hvR,?_,?_⟩
   · intro huv
     exact qb.mp hLR huL (huv.symm ▸ hvR)
   · exact lift_side_clique hS hcross huL hus
   · exact lift_side_clique (by rw [hS,union_comm L R])
       (fun x hx y hy h => hcross y hy x hx h.symm) hvR hvs
end CompositionH1
section CompositionH2
namespace OMA.R_Erdos81_erdos_81_R1_H2_R1
open SimpleGraph Finset
def H1:Prop :=
 ∀ ε₁:ℝ,0 < ε₁->∀ δ:ℝ,0 < δ →
   ∃ ε:ℝ,0 < ε ∧ ∃ m₀:ℕ,
     ∀ (n m:ℕ),m₀<=m->∀ (G:SimpleGraph (Fin n)) [DecidableRel G.Adj]
       (A B:Finset (Fin n)),Disjoint A B->A.card=m->B.card=m →
       G.IsUniform ε A B →
       ∀ (r:ℕ) (α:Fin r->ℝ),(∀ s,δ<=α s) →
         ∑ s,α s<=(G.edgeDensity A B:ℝ) →
         ∃ col:Sym2 (Fin n)->Option (Fin r),
           ∀ s:Fin r,∀ (H:SimpleGraph (Fin n)) [DecidableRel H.Adj],
             (∀ u v,H.Adj u v ↔ G.Adj u v ∧ col s(u,v)=some s) →
             H.IsUniform ε₁ A B ∧ |(H.edgeDensity A B:ℝ) - α s|<=ε₁
def H2:Prop :=
 ∀ (q:ℕ),3<=q->∀ δ:ℝ,0 < δ->∀ η:ℝ,0 < η →
   ∃ ε₁:ℝ,0 < ε₁ ∧ ∃ m₀:ℕ,
     ∀ (n m:ℕ),m₀<=m->∀ (G:SimpleGraph (Fin n)) [DecidableRel G.Adj]
       (V:Fin q->Finset (Fin n)),
       (∀ i j,i ≠ j->Disjoint (V i) (V j)) →
       (∀ i,(V i).card=m) →
       ∀ p:ℝ,δ<=p->p<=1 →
       (∀ i j,i ≠ j->G.IsUniform ε₁ (V i) (V j) ∧
         |(G.edgeDensity (V i) (V j):ℝ) - p|<=ε₁) →
       ∃ 𝒬:Finset (Finset (Fin n)),
         (∀ Q∈𝒬,Q.card=q ∧ G.IsClique (Q:Set (Fin n)) ∧
           ∀ i:Fin q,(Q ∩ V i).card=1) ∧
         (∀ Q₁∈𝒬,∀ Q₂∈𝒬,Q₁ ≠ Q₂->(Q₁ ∩ Q₂).card<=1) ∧
         (p - η)*(m:ℝ) ^ 2<=(𝒬.card:ℝ)
lemma clique_edges_card {n:ℕ} (G:SimpleGraph (Fin n)) [DecidableRel G.Adj]
   (Q:Finset (Fin n)) (hQ:G.IsClique (Q:Set (Fin n))) :
   (G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈Q)).card=Q.card.choose 2:=by
 have hcard:(Q.powersetCard 2).card=Q.card.choose 2:=card_powersetCard 2 Q
 rw [← hcard]
 refine qz (fun e _ ↦ e.toFinset) ?_ ?_ ?_
 · intro e he
   rw [qa] at he
   have hadj:e∈G.edgeSet:=qs.mp he.1
   induction e using Sym2.ind with
   | h a b =>
     rw [rj]
     refine ⟨?_,?_⟩
     · intro x hx
       rw [qd] at hx
       exact he.2 x hx
     · rw [qw,card_pair (G.ne_of_adj hadj)]
 · intro e₁ he₁ e₂ he₂ heq
   have hnd₁:¬e₁.IsDiag:=G.not_isDiag_of_mem_edgeSet (qs.mp (qa.mp he₁).1)
   have hnd₂:¬e₂.IsDiag:=G.not_isDiag_of_mem_edgeSet (qs.mp (qa.mp he₂).1)
   induction e₁ using Sym2.ind with
   | h a b =>
     induction e₂ using Sym2.ind with
     | h c d =>
       have hab:a ≠ b:=by simpa [Sym2.mk_isDiag_iff] using hnd₁
       have hcd:c ≠ d:=by simpa [Sym2.mk_isDiag_iff] using hnd₂
       rw [qw,qw] at heq
       have ha:a∈({c,d}:Finset (Fin n)):=heq ▸ mem_insert_self a {b}
       have hb:b∈({c,d}:Finset (Fin n)):=heq ▸ mem_insert_of_mem (mem_singleton_self b)
       simp only [qp,ro] at ha hb
       rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
       · exact absurd rfl hab
       · rfl
       · exact qo
       · exact absurd rfl hab
 · intro s hs
   rw [rj] at hs
   obtain ⟨a,b,hab,rfl⟩:=card_eq_two.mp hs.2
   have haQ:a∈Q:=hs.1 (mem_insert_self a {b})
   have hbQ:b∈Q:=hs.1 (mem_insert_of_mem (mem_singleton_self b))
   refine ⟨s(a,b),qa.mpr ⟨qs.mpr (hQ haQ hbQ hab),?_⟩,?_⟩
   · intro x hx
     rcases qe.mp hx with rfl | rfl <;> assumption
   · rw [qw]
lemma edgeDensity_congr_on {n:ℕ} (G₁ G₂:SimpleGraph (Fin n))
   [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {A B:Finset (Fin n)}
   (h:∀ u∈A,∀ v∈B,G₁.Adj u v ↔ G₂.Adj u v) :
   G₁.edgeDensity A B=G₂.edgeDensity A B:=by
 have hint:G₁.interedges A B=G₂.interedges A B:=by
   ext ⟨u,v⟩
   simp only [q7]
   exact ⟨fun ⟨hu,hv,hadj⟩ ↦ ⟨hu,hv,(h u hu v hv).mp hadj⟩,
     fun ⟨hu,hv,hadj⟩ ↦ ⟨hu,hv,(h u hu v hv).mpr hadj⟩⟩
 change ((G₁.interedges A B).card:ℚ) / (A.card*B.card) =
   ((G₂.interedges A B).card:ℚ) / (A.card*B.card)
 rw [hint]
lemma isUniform_congr_on {n:ℕ} (G₁ G₂:SimpleGraph (Fin n))
   [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {ε:ℝ} {A B:Finset (Fin n)}
   (h:∀ u∈A,∀ v∈B,G₁.Adj u v ↔ G₂.Adj u v) :
   G₁.IsUniform ε A B ↔ G₂.IsUniform ε A B:=by
 constructor <;> intro hunif s' hs' t' ht' hs ht
 · rw [← edgeDensity_congr_on G₁ G₂ (fun u hu v hv ↦ h u (hs' hu) v (ht' hv)),
     ← edgeDensity_congr_on G₁ G₂ h]
   exact hunif hs' ht' hs ht
 · rw [edgeDensity_congr_on G₁ G₂ (fun u hu v hv ↦ h u (hs' hu) v (ht' hv)),
     edgeDensity_congr_on G₁ G₂ h]
   exact hunif hs' ht' hs ht
lemma trim_isUniform {n m:ℕ} (hm:1<=m) {ε:ℝ} (hε:ε<=1 / 2)
   (G:SimpleGraph (Fin n)) [DecidableRel G.Adj]
   {U₁ U₂ V₁ V₂:Finset (Fin n)}
   (hV₁U:V₁ ⊆ U₁) (hV₂U:V₂ ⊆ U₂)
   (hV₁:V₁.card=m) (hV₂:V₂.card=m)
   (hU₁:U₁.card<=m+1) (hU₂:U₂.card<=m+1)
   (hunif:G.IsUniform ε U₁ U₂) :
   G.IsUniform (2*ε) V₁ V₂:=by
 have hm_pos:(0:ℝ) < (m:ℝ):=by exact_mod_cast (show 0 < m by omega)
 have hε_pos:0 < ε:=hunif.pos
 have hU₁m:(U₁.card:ℝ)<=(m:ℝ)+1:=by exact_mod_cast hU₁
 have hU₂m:(U₂.card:ℝ)<=(m:ℝ)+1:=by exact_mod_cast hU₂
 have hm1:(1:ℝ)<=(m:ℝ):=by exact_mod_cast hm
 have hVU₁:(U₁.card:ℝ)*ε<=(V₁.card:ℝ):=by rw [hV₁]; nlinarith
 have hVU₂:(U₂.card:ℝ)*ε<=(V₂.card:ℝ):=by rw [hV₂]; nlinarith
 have hbase:|(G.edgeDensity V₁ V₂:ℝ) - (G.edgeDensity U₁ U₂:ℝ)| < ε :=
   hunif hV₁U hV₂U hVU₁ hVU₂
 intro s' hs' t' ht' hs ht
 have hs_U:(U₁.card:ℝ)*ε<=(s'.card:ℝ):=by
   rw [hV₁] at hs; nlinarith
 have ht_U:(U₂.card:ℝ)*ε<=(t'.card:ℝ):=by
   rw [hV₂] at ht; nlinarith
 have hsub:|(G.edgeDensity s' t':ℝ) - (G.edgeDensity U₁ U₂:ℝ)| < ε :=
   hunif (hs'.trans hV₁U) (ht'.trans hV₂U) hs_U ht_U
 calc |(G.edgeDensity s' t':ℝ) - (G.edgeDensity V₁ V₂:ℝ)|
    =|((G.edgeDensity s' t':ℝ) - (G.edgeDensity U₁ U₂:ℝ)) -
         ((G.edgeDensity V₁ V₂:ℝ) - (G.edgeDensity U₁ U₂:ℝ))|:=by ring_nf
   _<=|(G.edgeDensity s' t':ℝ) - (G.edgeDensity U₁ U₂:ℝ)| +
       |(G.edgeDensity V₁ V₂:ℝ) - (G.edgeDensity U₁ U₂:ℝ)|:=abs_sub _ _
   _ < ε+ε:=add_lt_add hsub hbase
   _=2*ε:=by ring
lemma lp_duality_cliques {n L:ℕ} (G:SimpleGraph (Fin n)) [DecidableRel G.Adj]
   (M:ℝ)
   (hdual:∀ z:Sym2 (Fin n)->ℝ,
     (∀ Q:Finset (Fin n),2<=Q.card->Q.card<=L->G.IsClique (Q:Set (Fin n)) →
       ∑ e∈G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈Q),z e<=1) →
     ∑ e∈G.edgeFinset,z e<=M) :
   ∃ w:Finset (Fin n)->ℝ,
     (∀ Q,0<=w Q) ∧
     (∀ e∈G.edgeFinset,
       ∑ Q∈(qc:Finset (Finset (Fin n))).filter
         (fun (Q:Finset (Fin n)) ↦ 3<=Q.card ∧ Q.card<=L ∧ G.IsClique (Q:Set (Fin n)) ∧ ∀ x∈e,x∈Q),
         w Q<=1) ∧
     (G.edgeFinset.card:ℝ) -
       ∑ Q∈(qc:Finset (Finset (Fin n))).filter
         (fun (Q:Finset (Fin n)) ↦ 3<=Q.card ∧ Q.card<=L ∧ G.IsClique (Q:Set (Fin n))),
         ((Q.card.choose 2:ℝ) - 1)*w Q<=M:=by
 classical
 have hM_nonneg:0<=M:=by
   have h0:=hdual (fun _ ↦ 0) (fun _ _ _ _ ↦ by simp)
   simpa using h0
 rcases eq_or_lt_of_le hM_nonneg with rfl | hM_pos
 · have hE_empty:G.edgeFinset=∅:=by
     rw [eq_empty_iff_forall_notMem]
     intro e₀ he₀
     let z:Sym2 (Fin n)->ℝ:=fun e ↦ if e=e₀ then 1 else 0
     have hz:∀ Q:Finset (Fin n),2<=Q.card->Q.card<=L->G.IsClique (Q:Set (Fin n)) →
         ∑ e∈G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈Q),z e<=1:=by
       intro Q _ _ _
       simp only [z,sum_ite_eq']
       split_ifs <;> norm_num
     have h1:=hdual z hz
     simp only [z,sum_ite_eq',if_pos he₀] at h1
     linarith
   refine ⟨fun _ ↦ 0,fun _ ↦ le_rfl,fun _ _ ↦ by simp,?_⟩
   simp [hE_empty]
 let E:Finset (Sym2 (Fin n)):=G.edgeFinset
 let 𝒬:Finset (Finset (Fin n)) :=
   qc.filter (fun Q ↦ 2<=Q.card ∧ Q.card<=L ∧ G.IsClique (Q:Set (Fin n)))
 let S:Set ({ Q // Q∈𝒬 }->ℝ) :=
   { w | (∀ Q,0<=w Q) ∧ ∑ Q,w Q<=M }
 let Φ:({ Q // Q∈𝒬 }->ℝ) →ₗ[ℝ] ({ e // e∈E }->ℝ) :=
   { toFun:=fun w e ↦ ∑ Q:{ Q // Q∈𝒬 },if (∀ x∈e.1,x∈Q.1) then w Q else 0
     map_add':=fun w₁ w₂ ↦ by
       ext e
       simp only [Pi.add_apply,← rp]
       refine sum_congr rfl fun Q _ ↦ ?_
       split_ifs <;> ring
     map_smul':=fun r w ↦ by
       ext e
       simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
       refine sum_congr rfl fun Q _ ↦ ?_
       split_ifs <;> ring }
 have hS_closed:IsClosed S:=by
   have h1:IsClosed { w:{ Q // Q∈𝒬 }->ℝ | ∀ Q,0<=w Q }:=by
     have:{ w:{ Q // Q∈𝒬 }->ℝ | ∀ Q,0<=w Q } =
         ⋂ Q:{ Q // Q∈𝒬 },{ w | 0<=w Q }:=by ext; simp
     rw [this]
     exact isClosed_iInter fun Q ↦ isClosed_le continuous_const (continuous_apply Q)
   have h2:IsClosed { w:{ Q // Q∈𝒬 }->ℝ | ∑ Q,w Q<=M } :=
     isClosed_le (continuous_finsetSum _ fun Q _ ↦ continuous_apply Q) continuous_const
   exact h1.inter h2
 have hS_sub:S ⊆ Set.pi Set.univ (fun _ ↦ Set.Icc (0:ℝ) M):=by
   intro w hw Q _
   refine ⟨hw.1 Q,?_⟩
   calc w Q<=∑ Q':{ Q // Q∈𝒬 },w Q' :=
         single_le_sum (fun Q' _ ↦ hw.1 Q') (mem_univ Q)
     _<=M:=hw.2
 have hS_compact:IsCompact S :=
   (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hS_closed hS_sub
 have hS_convex:Convex ℝ S:=by
   intro w₁ hw₁ w₂ hw₂ a b ha hb hab
   refine ⟨fun Q ↦ add_nonneg (mul_nonneg ha (hw₁.1 Q)) (mul_nonneg hb (hw₂.1 Q)),?_⟩
   calc ∑ Q,(a*w₁ Q+b*w₂ Q)
      =a*∑ Q,w₁ Q+b*∑ Q,w₂ Q:=by
         rw [rp,← mul_sum,← mul_sum]
     _<=a*M+b*M:=add_le_add (qf hw₁.2 ha)
         (qf hw₂.2 hb)
     _=(a+b)*M:=by ring
     _=M:=by rw [hab,one_mul]
 have hΦ_cont:Continuous Φ:=Φ.continuous_of_finiteDimensional
 let K:Set ({ e // e∈E }->ℝ):=Φ '' S
 have hK_closed:IsClosed K:=(hS_compact.image hΦ_cont).isClosed
 have hK_convex:Convex ℝ K:=hS_convex.linear_image Φ
 have h0_mem:(0:{ e // e∈E }->ℝ)∈K :=
   ⟨0,⟨fun _ ↦ le_rfl,by simpa using hM_nonneg⟩,map_zero Φ⟩
 let one_E:{ e // e∈E }->ℝ:=fun _ ↦ 1
 have hone_mem:one_E∈K:=by
   by_contra hnot
   obtain ⟨f,u,hK_lt,hu_lt⟩:=geometric_hahn_banach_closed_point hK_convex hK_closed hnot
   have hu_pos:0 < u:=by
     have h0:=hK_lt 0 h0_mem
     rwa [map_zero] at h0
   have hf_repr:∀ v:{ e // e∈E }->ℝ,
       f v=∑ e:{ e // e∈E },v e*f (Pi.single e 1):=by
     intro v
     have hv:v=∑ e:{ e // e∈E },v e • Pi.single e (1:ℝ):=by
       ext e
       simp [Finset.sum_apply,Pi.single_apply]
     conv_lhs => rw [hv]
     rw [map_sum]
     refine sum_congr rfl fun e _ ↦ ?_
     rw [map_smul,smul_eq_mul]
   let z:Sym2 (Fin n)->ℝ:=fun e ↦
     if he:e∈E then (M / u)*f (Pi.single ⟨e,he⟩ 1) else 0
   have hz_dual:∀ Q:Finset (Fin n),2<=Q.card->Q.card<=L →
       G.IsClique (Q:Set (Fin n)) →
       ∑ e∈G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈Q),z e<=1:=by
     intro Q hQ2 hQL hQcl
     have hQmem:Q∈𝒬:=qa.mpr ⟨mem_univ Q,hQ2,hQL,hQcl⟩
     let wQ:{ Q // Q∈𝒬 }->ℝ:=Pi.single ⟨Q,hQmem⟩ M
     have hwQ_mem:wQ∈S:=by
       refine ⟨fun Q' ↦ ?_,?_⟩
       · by_cases h:Q'=⟨Q,hQmem⟩
         · subst h; simp [wQ,hM_nonneg]
         · simp [wQ,Pi.single_eq_of_ne h]
       · simp [wQ,Pi.single_apply]
     have hΦwQ:f (Φ wQ) < u:=hK_lt (Φ wQ) ⟨wQ,hwQ_mem,rfl⟩
     have hΦ_eval:∀ e:{ e // e∈E },
         Φ wQ e=if (∀ x∈e.1,x∈Q) then M else 0:=by
       intro e
       simp only [Φ,LinearMap.coe_mk,AddHom.coe_mk,wQ,Pi.single_apply]
       rw [Finset.sum_eq_single ⟨Q,hQmem⟩]
       · simp
       · intro Q' _ hne; simp [hne]
       · intro h; exact absurd (mem_univ _) h
     have hfΦ:f (Φ wQ)=M*∑ e:{ e // e∈E },
         if (∀ x∈e.1,x∈Q) then f (Pi.single e 1) else 0:=by
       rw [hf_repr (Φ wQ),mul_sum]
       refine sum_congr rfl fun e _ ↦ ?_
       rw [hΦ_eval e]
       split_ifs <;> ring
     have hsum_eq:∑ e∈G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈Q),z e =
         f (Φ wQ) / u:=by
       rw [hfΦ,mul_div_assoc]
       have hlhs:∑ e∈G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈Q),z e =
           ∑ e:{ e // e∈E },if (∀ x∈e.1,x∈Q) then z e.1 else 0:=by
         change ∑ e∈E.filter (fun e ↦ ∀ x∈e,x∈Q),z e=_
         rw [ra,← Finset.sum_coe_sort E]
       rw [hlhs,sum_div,mul_sum]
       refine sum_congr rfl fun e _ ↦ ?_
       split_ifs
       · simp only [z,dif_pos e.2]; ring
       · simp
     rw [hsum_eq]
     exact (div_lt_one hu_pos).mpr hΦwQ |>.le
   have hbound:=hdual z hz_dual
   have htotal:∑ e∈G.edgeFinset,z e=(M / u)*f one_E:=by
     rw [hf_repr one_E,mul_sum]
     have hlhs:∑ e∈G.edgeFinset,z e=∑ e:{ e // e∈E },z e.1:=by
       simpa [E] using (Finset.sum_coe_sort E z).symm
     rw [hlhs]
     refine sum_congr rfl fun e _ ↦ ?_
     simp [z,one_E,dif_pos e.2]
   rw [htotal] at hbound
   have hgt:M < (M / u)*f one_E:=by
     have h1:(M / u)*u < (M / u)*f one_E :=
       mul_lt_mul_of_pos_left hu_lt (div_pos hM_pos hu_pos)
     rwa [div_mul_cancel₀ M hu_pos.ne'] at h1
   linarith
 obtain ⟨w_sub,hw_mem,hw_eq⟩:=hone_mem
 let w:Finset (Fin n)->ℝ:=fun Q ↦ if hQ:Q∈𝒬 then w_sub ⟨Q,hQ⟩ else 0
 have hw_nonneg:∀ Q,0<=w Q:=by
   intro Q; simp only [w]; split_ifs with h
   · exact hw_mem.1 ⟨Q,h⟩
   · exact le_rfl
 have hw_cover:∀ e∈E,∑ Q∈𝒬.filter (fun Q ↦ ∀ x∈e,x∈Q),w Q=1:=by
   intro e he
   have h1:=congr_fun hw_eq ⟨e,he⟩
   simp only [Φ,LinearMap.coe_mk,AddHom.coe_mk,one_E] at h1
   rw [← h1,ra,← Finset.sum_coe_sort 𝒬]
   refine sum_congr rfl fun Q _ ↦ ?_
   simp [w,dif_pos Q.2]
 have hdouble:(E.card:ℝ)=∑ Q∈𝒬,(Q.card.choose 2:ℝ)*w Q:=by
   calc (E.card:ℝ)
      =∑ e∈E,(1:ℝ):=by simp
     _=∑ e∈E,∑ Q∈𝒬.filter (fun Q ↦ ∀ x∈e,x∈Q),w Q :=
         sum_congr rfl fun e he ↦ (hw_cover e he).symm
     _=∑ e∈E,∑ Q∈𝒬,if (∀ x∈e,x∈Q) then w Q else 0:=by
         refine sum_congr rfl fun e _ ↦ ra _ _
     _=∑ Q∈𝒬,∑ e∈E,if (∀ x∈e,x∈Q) then w Q else 0:=rq
     _=∑ Q∈𝒬,(Q.card.choose 2:ℝ)*w Q:=by
         refine sum_congr rfl fun Q hQ ↦ ?_
         rw [← ra,q0,rg]
         have hQcl:G.IsClique (Q:Set (Fin n)):=(qa.mp hQ).2.2.2
         rw [clique_edges_card G Q hQcl]
 have hw_sum_le:∑ Q∈𝒬,w Q<=M:=by
   calc ∑ Q∈𝒬,w Q=∑ Q:{ Q // Q∈𝒬 },w_sub Q:=by
         rw [← Finset.sum_coe_sort 𝒬]
         refine sum_congr rfl fun Q _ ↦ by simp [w,dif_pos Q.2]
     _<=M:=hw_mem.2
 let 𝒬3:Finset (Finset (Fin n)) :=
   qc.filter (fun Q ↦ 3<=Q.card ∧ Q.card<=L ∧ G.IsClique (Q:Set (Fin n)))
 have h𝒬3_sub:𝒬3 ⊆ 𝒬:=by
   intro Q hQ
   simp only [𝒬3,𝒬,qa,mem_univ,true_and] at hQ ⊢
   exact ⟨by omega,hQ.2.1,hQ.2.2⟩
 refine ⟨w,hw_nonneg,?_,?_⟩
 · intro e he
   have hsub:((qc:Finset (Finset (Fin n))).filter (fun (Q:Finset (Fin n)) ↦
       3<=Q.card ∧ Q.card<=L ∧ G.IsClique (Q:Set (Fin n)) ∧ ∀ x∈e,x∈Q)) ⊆
       𝒬.filter (fun Q ↦ ∀ x∈e,x∈Q):=by
     intro Q hQ
     simp only [𝒬,qa,mem_univ,true_and] at hQ ⊢
     exact ⟨⟨by omega,hQ.2.1,hQ.2.2.1⟩,hQ.2.2.2⟩
   calc ∑ Q∈(qc:Finset (Finset (Fin n))).filter (fun (Q:Finset (Fin n)) ↦
           3<=Q.card ∧ Q.card<=L ∧ G.IsClique (Q:Set (Fin n)) ∧ ∀ x∈e,x∈Q),w Q
      <=∑ Q∈𝒬.filter (fun Q ↦ ∀ x∈e,x∈Q),w Q :=
         sum_le_sum_of_subset_of_nonneg hsub (fun Q _ _ ↦ hw_nonneg Q)
     _=1:=hw_cover e he
 · have hsplit:∑ Q∈𝒬,((Q.card.choose 2:ℝ) - 1)*w Q =
       ∑ Q∈𝒬3,((Q.card.choose 2:ℝ) - 1)*w Q:=by
     symm
     refine sum_subset h𝒬3_sub fun Q hQ hQ3 ↦ ?_
     simp only [𝒬,qa,mem_univ,true_and] at hQ
     simp only [𝒬3,qa,mem_univ,true_and] at hQ3
     have hnot3:¬(3<=Q.card):=fun h3 ↦ hQ3 ⟨h3,hQ.2.1,hQ.2.2⟩
     have hcard2:Q.card=2:=by omega
     simp [hcard2]
   have hident:(E.card:ℝ) - ∑ Q∈𝒬,((Q.card.choose 2:ℝ) - 1)*w Q =
       ∑ Q∈𝒬,w Q:=by
     rw [hdouble]
     have:∑ Q∈𝒬,((Q.card.choose 2:ℝ) - 1)*w Q =
         ∑ Q∈𝒬,(Q.card.choose 2:ℝ)*w Q - ∑ Q∈𝒬,w Q:=by
       rw [← sum_sub_distrib]
       refine sum_congr rfl fun Q _ ↦ by ring
     linarith
   have:(E.card:ℝ) - ∑ Q∈𝒬3,((Q.card.choose 2:ℝ) - 1)*w Q=∑ Q∈𝒬,w Q:=by
     rw [← hsplit,hident]
   linarith
lemma bfs_support_bound {ι κ:Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
   (A:κ->ι->ℝ) (b:κ->ℝ) (c:ι->ℝ) (B:ℝ)
   (x₀:ι->ℝ)
   (hx₀_nonneg:∀ i,0<=x₀ i)
   (hx₀_le:∀ j,∑ i,A j i*x₀ i<=b j)
   (hbounded:∀ x:ι->ℝ,(∀ i,0<=x i)->(∀ j,∑ i,A j i*x i<=b j)->∀ i,x i<=B) :
   ∃ x:ι->ℝ,
     (∀ i,0<=x i) ∧
     (∀ j,∑ i,A j i*x i<=b j) ∧
     ∑ i,c i*x₀ i<=∑ i,c i*x i ∧
     (qc.filter (fun i ↦ x i ≠ 0)).card<=Fintype.card κ:=by
 classical
 let P:Set (ι->ℝ):={ x | (∀ i,0<=x i) ∧ ∀ j,∑ i,A j i*x i<=b j }
 have hx₀P:x₀∈P:=⟨hx₀_nonneg,hx₀_le⟩
 have hP_closed:IsClosed P:=by
   have h1:IsClosed { x:ι->ℝ | ∀ i,0<=x i }:=by
     have:{ x:ι->ℝ | ∀ i,0<=x i }=⋂ i:ι,{ x | 0<=x i }:=by ext; simp
     rw [this]
     exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
   have h2:IsClosed { x:ι->ℝ | ∀ j,∑ i,A j i*x i<=b j }:=by
     have:{ x:ι->ℝ | ∀ j,∑ i,A j i*x i<=b j } =
         ⋂ j:κ,{ x | ∑ i,A j i*x i<=b j }:=by ext; simp
     rw [this]
     exact isClosed_iInter fun j ↦
       isClosed_le (continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i))
         continuous_const
   exact h1.inter h2
 have hP_sub:P ⊆ Set.pi Set.univ (fun _ ↦ Set.Icc (0:ℝ) B) :=
   fun x hx i _ ↦ ⟨hx.1 i,hbounded x hx.1 hx.2 i⟩
 have hP_compact:IsCompact P :=
   (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hP_closed hP_sub
 let obj:(ι->ℝ)->ℝ:=fun x ↦ ∑ i,c i*x i
 have hobj_cont:Continuous obj :=
   continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i)
 obtain ⟨x_init,hx_initP,hx_init_max⟩ :=
   hP_compact.exists_isMaxOn ⟨x₀,hx₀P⟩ hobj_cont.continuousOn
 let P_opt:Set (ι->ℝ):={ x∈P | ∀ y∈P,obj y<=obj x }
 have hP_opt_ne:∃ s:ℕ,∃ x∈P_opt,(qc.filter (fun i ↦ x i ≠ 0)).card=s :=
   ⟨(qc.filter (fun i ↦ x_init i ≠ 0)).card,x_init,
     ⟨hx_initP,fun y hy ↦ hx_init_max hy⟩,rfl⟩
 let s_min:=Nat.find hP_opt_ne
 obtain ⟨x,hx_opt,hx_card⟩:=Nat.find_spec hP_opt_ne
 refine ⟨x,hx_opt.1.1,hx_opt.1.2,hx_opt.2 x₀ hx₀P,?_⟩
 rw [hx_card]
 by_contra hlt
 push Not at hlt
 let supp:Finset ι:=qc.filter (fun i ↦ x i ≠ 0)
 have hsupp_gt:Fintype.card κ < supp.card:=by simpa [supp,hx_card] using hlt
 let Lmap:({ i // i∈supp }->ℝ) →ₗ[ℝ] (κ->ℝ) :=
   { toFun:=fun d j ↦ ∑ i:{ i // i∈supp },A j i.1*d i
     map_add':=fun d₁ d₂ ↦ by
       ext j; simp only [Pi.add_apply,mul_add,rp]
     map_smul':=fun r d ↦ by
       ext j; simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
       refine sum_congr rfl fun i _ ↦ by ring }
 have hrank:Module.finrank ℝ (LinearMap.range Lmap)+Module.finrank ℝ (LinearMap.ker Lmap) =
     Module.finrank ℝ ({ i // i∈supp }->ℝ) :=
   LinearMap.finrank_range_add_finrank_ker Lmap
 have hrange_le:Module.finrank ℝ (LinearMap.range Lmap)<=Fintype.card κ:=by
   calc Module.finrank ℝ (LinearMap.range Lmap)
      <=Module.finrank ℝ (κ->ℝ):=Submodule.finrank_le _
     _=Fintype.card κ:=Module.finrank_pi ℝ
 have hdom:Module.finrank ℝ ({ i // i∈supp }->ℝ)=supp.card:=by
   rw [Module.finrank_pi ℝ,Fintype.card_coe]
 have hker_pos:0 < Module.finrank ℝ (LinearMap.ker Lmap):=by omega
 have hker_ne:LinearMap.ker Lmap ≠ ⊥:=by
   intro hbot
   rw [hbot,finrank_bot] at hker_pos
   omega
 obtain ⟨d_sub,hd_ker,hd_ne⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
 let d0:ι->ℝ:=fun i ↦ if hi:i∈supp then d_sub ⟨i,hi⟩ else 0
 have hd0_ne:∃ i∈supp,d0 i ≠ 0:=by
   by_contra hall
   push Not at hall
   apply hd_ne
   ext ⟨i,hi⟩
   have:=hall i hi
   simpa [d0,dif_pos hi] using this
 have hd0_out:∀ i,i ∉ supp->d0 i=0:=fun i hi ↦ dif_neg hi
 have hd0_ker:∀ j:κ,∑ i:ι,A j i*d0 i=0:=by
   intro j
   have hj:Lmap d_sub j=0:=congr_fun (LinearMap.mem_ker.mp hd_ker) j
   have hsum:∑ i:ι,A j i*d0 i=∑ i∈supp,A j i*d0 i:=by
     symm
     refine sum_subset (subset_univ supp) fun i _ hi ↦ by simp [hd0_out i hi]
   rw [hsum,← Finset.sum_coe_sort supp]
   simpa [Lmap,d0] using hj
 have hsupp_pos:∀ i∈supp,0 < x i:=fun i hi ↦
   lt_of_le_of_ne (hx_opt.1.1 i) (Ne.symm (qa.mp hi).2)
 have hsupp_ne:supp.Nonempty:=by
   obtain ⟨i,hi,_⟩:=hd0_ne; exact ⟨i,hi⟩
 obtain ⟨i_min,hi_min,hmin_le⟩ :=
   Finset.exists_min_image supp (fun i ↦ x i / (|d0 i|+1)) hsupp_ne
 let t₀:ℝ:=x i_min / (|d0 i_min|+1)
 have ht₀_pos:0 < t₀:=div_pos (hsupp_pos i_min hi_min) (by positivity)
 have hpert:∀ t:ℝ,|t|<=t₀->(fun i ↦ x i+t*d0 i)∈P:=by
   intro t ht
   refine ⟨fun i ↦ ?_,fun j ↦ ?_⟩
   · by_cases hi:i∈supp
     · have hle:t₀<=x i / (|d0 i|+1):=hmin_le i hi
       have h1:|t| *(|d0 i|+1)<=x i:=by
         have hpos:(0:ℝ) < |d0 i|+1:=by positivity
         calc |t| *(|d0 i|+1)<=t₀*(|d0 i|+1) :=
               qg ht hpos.le
           _<=(x i / (|d0 i|+1))*(|d0 i|+1) :=
               qg hle hpos.le
           _=x i:=div_mul_cancel₀ _ hpos.ne'
       have h2:-(t*d0 i)<=|t| * |d0 i|:=by
         calc -(t*d0 i)<=|t*d0 i|:=neg_le_abs _
           _=|t| * |d0 i|:=abs_mul _ _
       nlinarith [abs_nonneg t]
     · simp [hd0_out i hi,hx_opt.1.1 i]
   · calc ∑ i,A j i*(x i+t*d0 i)
        =∑ i,A j i*x i+t*∑ i,A j i*d0 i:=by
           rw [mul_sum,← rp]
           refine sum_congr rfl fun i _ ↦ by ring
       _=∑ i,A j i*x i:=by rw [hd0_ker j,mul_zero,add_zero]
       _<=b j:=hx_opt.1.2 j
 have hobj_d0:obj d0=0:=by
   have hplus:=hx_opt.2 (fun i ↦ x i+t₀*d0 i) (hpert t₀ (by rw [abs_of_pos ht₀_pos]))
   have hminus:=hx_opt.2 (fun i ↦ x i+(-t₀)*d0 i)
     (hpert (-t₀) (by rw [abs_neg,abs_of_pos ht₀_pos]))
   have heq1:obj (fun i ↦ x i+t₀*d0 i)=obj x+t₀*obj d0:=by
     simp only [obj,mul_sum,← rp]
     refine sum_congr rfl fun i _ ↦ by ring
   have heq2:obj (fun i ↦ x i+(-t₀)*d0 i)=obj x - t₀*obj d0:=by
     simp only [obj,mul_sum,← sum_sub_distrib]
     refine sum_congr rfl fun i _ ↦ by ring
   rw [heq1] at hplus
   rw [heq2] at hminus
   nlinarith
 obtain ⟨i_nz,hi_nz,hnz⟩:=hd0_ne
 let d:ι->ℝ:=if d0 i_nz < 0 then d0 else fun i ↦ -d0 i
 have hd_out:∀ i,i ∉ supp->d i=0:=by
   intro i hi; simp only [d]; split_ifs <;> simp [hd0_out i hi]
 have hd_ker_eq:∀ j:κ,∑ i:ι,A j i*d i=0:=by
   intro j; simp only [d]; split_ifs
   · exact hd0_ker j
   · simp only [mul_neg,sum_neg_distrib,hd0_ker j,neg_zero]
 have hd_obj:obj d=0:=by
   simp only [d]; split_ifs
   · exact hobj_d0
   · simp only [obj,mul_neg,sum_neg_distrib]
     have:∑ i,c i*d0 i=0:=hobj_d0
     linarith
 have hd_has_neg:∃ i∈supp,d i < 0:=by
   refine ⟨i_nz,hi_nz,?_⟩
   simp only [d]; split_ifs with h
   · exact h
   · push Not at h
     have:0 < d0 i_nz:=lt_of_le_of_ne h (Ne.symm hnz)
     linarith
 let S_neg:Finset ι:=supp.filter (fun i ↦ d i < 0)
 have hS_neg:S_neg.Nonempty:=by
   obtain ⟨i,hi,hdi⟩:=hd_has_neg
   exact ⟨i,qa.mpr ⟨hi,hdi⟩⟩
 obtain ⟨i_hit,hi_hit,hhit_min⟩ :=
   Finset.exists_min_image S_neg (fun i ↦ x i / (-d i)) hS_neg
 have hi_hit_supp:i_hit∈supp:=(qa.mp hi_hit).1
 have hdi_hit_neg:d i_hit < 0:=(qa.mp hi_hit).2
 let t_star:ℝ:=x i_hit / (-d i_hit)
 have ht_star_pos:0 < t_star :=
   div_pos (hsupp_pos i_hit hi_hit_supp) (by linarith)
 let x_new:ι->ℝ:=fun i ↦ x i+t_star*d i
 have hx_newP:x_new∈P:=by
   refine ⟨fun i ↦ ?_,fun j ↦ ?_⟩
   · by_cases hi:i∈supp
     · by_cases hdi:d i < 0
       · have hi_neg:i∈S_neg:=qa.mpr ⟨hi,hdi⟩
         have hle:t_star<=x i / (-d i):=hhit_min i hi_neg
         have hpos:0 < -d i:=by linarith
         have hmul:t_star*(-d i)<=x i:=(le_div_iff₀ hpos).mp hle
         simp only [x_new]; linarith
       · push Not at hdi
         simp only [x_new]
         exact add_nonneg (hx_opt.1.1 i) (mul_nonneg ht_star_pos.le hdi)
     · simp [x_new,hd_out i hi,hx_opt.1.1 i]
   · calc ∑ i,A j i*x_new i
        =∑ i,A j i*x i+t_star*∑ i,A j i*d i:=by
           simp only [x_new,mul_sum,← rp]
           refine sum_congr rfl fun i _ ↦ by ring
       _=∑ i,A j i*x i:=by rw [hd_ker_eq j,mul_zero,add_zero]
       _<=b j:=hx_opt.1.2 j
 have hx_new_obj:obj x_new=obj x:=by
   have:obj x_new=obj x+t_star*obj d:=by
     simp only [obj,x_new,mul_sum,← rp]
     refine sum_congr rfl fun i _ ↦ by ring
   rw [this,hd_obj,mul_zero,add_zero]
 have hx_new_opt:x_new∈P_opt :=
   ⟨hx_newP,fun y hy ↦ hx_new_obj.symm ▸ hx_opt.2 y hy⟩
 have hx_hit_zero:x_new i_hit=0:=by
   have hne:-d i_hit ≠ 0:=by linarith
   have hmul:x i_hit / (-d i_hit)*d i_hit=-x i_hit:=by
     rw [div_mul_eq_mul_div,div_eq_iff hne]
     ring
   simp only [x_new,t_star]
   linarith
 have hsub_supp:qc.filter (fun i ↦ x_new i ≠ 0) ⊆ supp.erase i_hit:=by
   intro i hi
   have hne:x_new i ≠ 0:=(qa.mp hi).2
   have hi_ne:i ≠ i_hit:=fun heq ↦ hne (heq ▸ hx_hit_zero)
   have hi_supp:i∈supp:=by
     by_contra hnot
     have hxi:x i=0:=by
       by_contra hxne
       exact hnot (qa.mpr ⟨mem_univ i,hxne⟩)
     exact hne (by simp [x_new,hxi,hd_out i hnot])
   exact ql.mpr ⟨hi_ne,hi_supp⟩
 have hcard_lt:(qc.filter (fun i ↦ x_new i ≠ 0)).card < s_min:=by
   have h1:=Finset.card_le_card hsub_supp
   have h2:(supp.erase i_hit).card < supp.card:=card_erase_lt_of_mem hi_hit_supp
   have hsupp_eq:supp.card=s_min:=hx_card
   omega
 exact Nat.find_min hP_opt_ne hcard_lt ⟨x_new,hx_new_opt,rfl⟩
lemma h2_uniform_params (h2:H2) (L:ℕ) (hL:3<=L) (δ:ℝ) (hδ:0 < δ)
   (η:ℝ) (hη:0 < η) :
   ∃ ε₁:ℝ,0 < ε₁ ∧ ∃ m₀:ℕ,
     ∀ q:ℕ,3<=q->q<=L →
       ∀ (n m:ℕ),m₀<=m->∀ (G:SimpleGraph (Fin n)) [DecidableRel G.Adj]
         (V:Fin q->Finset (Fin n)),
         (∀ i j,i ≠ j->Disjoint (V i) (V j)) →
         (∀ i,(V i).card=m) →
         ∀ p:ℝ,δ<=p->p<=1 →
         (∀ i j,i ≠ j->G.IsUniform ε₁ (V i) (V j) ∧
           |(G.edgeDensity (V i) (V j):ℝ) - p|<=ε₁) →
         ∃ 𝒬:Finset (Finset (Fin n)),
           (∀ Q∈𝒬,Q.card=q ∧ G.IsClique (Q:Set (Fin n)) ∧
             ∀ i:Fin q,(Q ∩ V i).card=1) ∧
           (∀ Q₁∈𝒬,∀ Q₂∈𝒬,Q₁ ≠ Q₂->(Q₁ ∩ Q₂).card<=1) ∧
           (p - η)*(m:ℝ) ^ 2<=(𝒬.card:ℝ):=by
 induction L,hL using Nat.le_induction with
 | base =>
   obtain ⟨ε₁,hε₁,m₀,hspec⟩:=h2 3 le_rfl δ hδ η hη
   refine ⟨ε₁,hε₁,m₀,fun q hq3 hqL ↦ ?_⟩
   have hq:q=3:=by omega
   subst hq
   exact hspec
 | succ k hk ih =>
   obtain ⟨ε_ih,hε_ih,m_ih,hspec_ih⟩:=ih
   obtain ⟨ε_k,hε_k,m_k,hspec_k⟩:=h2 (k+1) (by omega) δ hδ η hη
   refine ⟨min ε_ih ε_k,lt_min hε_ih hε_k,max m_ih m_k,?_⟩
   intro q hq3 hqk n m hm G _ V hdisj hcard p hpδ hp1 hunif
   rcases lt_or_eq_of_le hqk with hlt | rfl
   · exact hspec_ih q hq3 (by omega) n m (le_trans (le_max_left _ _) hm) G V hdisj hcard
       p hpδ hp1 (fun i j hij ↦
         ⟨(hunif i j hij).1.mono (min_le_left _ _),
           (hunif i j hij).2.trans (min_le_left _ _)⟩)
   · exact hspec_k n m (le_trans (re _ _) hm) G V hdisj hcard
       p hpδ hp1 (fun i j hij ↦
         ⟨(hunif i j hij).1.mono (rf _ _),
           (hunif i j hij).2.trans (rf _ _)⟩)
set_option maxHeartbeats 1600000 in
theorem main:H1->H2->OMA.R_Erdos81_erdos_81_R1.H2:=by
 intro h1 h2 L hL ζ hζ
 classical
 have hL_pos:(0:ℝ) < (L:ℝ):=by exact_mod_cast (show 0 < L by omega)
 have hL2_pos:(0:ℝ) < (L:ℝ) ^ 2:=sq_pos_of_pos hL_pos
 let δ:ℝ:=ζ / (16*(L:ℝ) ^ 2)
 let η:ℝ:=ζ / (16*(L:ℝ) ^ 2)
 have hδ_pos:0 < δ:=div_pos hζ (by positivity)
 have hη_pos:0 < η:=div_pos hζ (by positivity)
 obtain ⟨ε₁,hε₁_pos,m₀_pack,hpack⟩:=h2_uniform_params h2 L hL δ hδ_pos η hη_pos
 obtain ⟨ε_split,hε_split_pos,m₀_split,hsplit⟩:=h1 ε₁ hε₁_pos δ hδ_pos
 let ε_reg:ℝ:=min (min (ε_split / 2) (1 / 2)) (ζ / (16*(L:ℝ) ^ 2))
 have hε_reg_pos:0 < ε_reg :=
   lt_min (lt_min (half_pos hε_split_pos) (by norm_num)) (div_pos hζ (by positivity))
 have hε_reg_split:2*ε_reg<=ε_split:=by
   have:ε_reg<=ε_split / 2:=le_trans (min_le_left _ _) (min_le_left _ _)
   linarith
 have hε_reg_half:ε_reg<=1 / 2:=le_trans (min_le_left _ _) (rf _ _)
 have hε_reg_ζ:ε_reg<=ζ / (16*(L:ℝ) ^ 2):=rf _ _
 let l:ℕ:=max 1 (Nat.ceil (16*(L:ℝ) ^ 2 / ζ))
 have hl_pos:1<=l:=le_max_left _ _
 have hl_bound:16*(L:ℝ) ^ 2 / ζ<=(l:ℝ) :=
   (Nat.le_ceil _).trans (Nat.cast_le.mpr (re 1 _))
 let K_max:ℕ:=SzemerediRegularity.bound ε_reg l
 let m_req:ℕ:=max 1 (max m₀_split m₀_pack)
 let n₀:ℕ:=max (max l (K_max*m_req))
   (Nat.ceil (16*(L:ℝ) ^ 2*(K_max:ℝ) / ζ))
 refine ⟨n₀,fun n hn G _ M hdual ↦ ?_⟩
 have hn_l:l<=n:=le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
 have hn_pos:0 < n:=ri (by omega) hn_l
 have hn_real_pos:(0:ℝ) < (n:ℝ):=by exact_mod_cast hn_pos
 obtain ⟨w,hw_nonneg,hw_edge,hw_val⟩:=lp_duality_cliques G M hdual
 let 𝒬3:Finset (Finset (Fin n)) :=
   qc.filter (fun Q ↦ 3<=Q.card ∧ Q.card<=L ∧ G.IsClique (Q:Set (Fin n)))
 have hl_card:l<=Fintype.card (Fin n):=by simpa using hn_l
 obtain ⟨P,hP_eq,hl_k,hk_max,hP_unif⟩:=szemeredi_regularity G hε_reg_pos hl_card
 let k:ℕ:=P.parts.card
 have hk_pos:0 < k:=ri (by omega) hl_k
 have hk_real_pos:(0:ℝ) < (k:ℝ):=by exact_mod_cast hk_pos
 let eParts:P.parts ≃ Fin k:=P.parts.equivFin
 let U:Fin k->Finset (Fin n):=fun i ↦ (eParts.symm i).1
 have hU_mem:∀ i:Fin k,U i∈P.parts:=fun i ↦ (eParts.symm i).2
 have hU_inj:Function.Injective U:=fun i j hij ↦ by
   apply eParts.symm.injective
   exact q6 hij
 have hU_disj:∀ i j:Fin k,i ≠ j->Disjoint (U i) (U j):=fun i j hij ↦
   P.disjoint (hU_mem i) (hU_mem j) (fun h ↦ hij (hU_inj h))
 let m:ℕ:=n / k
 have hU_card_lo:∀ i:Fin k,m<=(U i).card:=by
   intro i
   have:=hP_eq.average_le_card_part (hU_mem i)
   simpa [m,k] using this
 have hU_card_hi:∀ i:Fin k,(U i).card<=m+1:=by
   intro i
   have:=hP_eq.card_part_le_average_add_one (hU_mem i)
   simpa [m,k] using this
 have hm_req:m_req<=m:=by
   have hn_Km:K_max*m_req<=n :=
     le_trans (le_trans (re _ _) (le_max_left _ _)) hn
   have hkm:k*m_req<=n:=le_trans (Nat.mul_le_mul_right m_req hk_max) hn_Km
   exact (Nat.le_div_iff_mul_le hk_pos).mpr (by rwa [mul_comm])
 have hm_one:1<=m:=le_trans (le_max_left _ _) hm_req
 have hm_split:m₀_split<=m:=le_trans (le_trans (le_max_left _ _) (re _ _)) hm_req
 have hm_pack:m₀_pack<=m:=le_trans (le_trans (re _ _) (re _ _)) hm_req
 have hm_pos:(0:ℝ) < (m:ℝ):=by exact_mod_cast (show 0 < m by omega)
 have hkm_le_n:k*m<=n:=Nat.mul_div_le n k
 have hkm_le_n_real:(k:ℝ)*(m:ℝ)<=(n:ℝ):=by exact_mod_cast hkm_le_n
 have hV_ex:∀ i:Fin k,∃ s:Finset (Fin n),s ⊆ U i ∧ s.card=m :=
   fun i ↦ Finset.exists_subset_card_eq (hU_card_lo i)
 let V:Fin k->Finset (Fin n):=fun i ↦ (hV_ex i).choose
 have hV_sub:∀ i:Fin k,V i ⊆ U i:=fun i ↦ (hV_ex i).choose_spec.1
 have hV_card:∀ i:Fin k,(V i).card=m:=fun i ↦ (hV_ex i).choose_spec.2
 have hV_disj:∀ i j:Fin k,i ≠ j->Disjoint (V i) (V j):=fun i j hij ↦
   (hU_disj i j hij).mono (hV_sub i) (hV_sub j)
 let E_reg:Finset (Sym2 (Fin k)) :=
   qc.filter (fun e ↦ ¬e.IsDiag ∧ ∀ i j:Fin k,e=s(i,j) →
     G.IsUniform ε_reg (U i) (U j))
 have hE_reg_mem:∀ i j:Fin k,s(i,j)∈E_reg ↔ i ≠ j ∧ G.IsUniform ε_reg (U i) (U j):=by
   intro i j
   simp only [E_reg,qa,mem_univ,true_and,Sym2.mk_isDiag_iff]
   constructor
   · rintro ⟨hij,h⟩; exact ⟨hij,h i j rfl⟩
   · rintro ⟨hij,h⟩
     refine ⟨hij,fun a b hab ↦ ?_⟩
     rcases qt.mp hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
     · exact h
     · exact h.symm
 have hE_reg_unif_split:∀ i j:Fin k,s(i,j)∈E_reg->G.IsUniform ε_split (V i) (V j):=by
   intro i j hij
   have hu:=(hE_reg_mem i j).mp hij |>.2
   exact (trim_isUniform hm_one hε_reg_half G (hV_sub i) (hV_sub j)
     (hV_card i) (hV_card j) (hU_card_hi i) (hU_card_hi j) hu).mono hε_reg_split
 have hE_reg_card:(E_reg.card:ℝ)<=(k:ℝ) ^ 2 / 2:=by
   have h2:2*E_reg.card<=k*k:=by
     let S_ord:Finset (Fin k × Fin k) :=
       qc.filter (fun p ↦ s(p.1,p.2)∈E_reg)
     have hS_le:S_ord.card<=k*k:=by
       calc S_ord.card<=(qc:Finset (Fin k × Fin k)).card:=qi (subset_univ _)
         _=k*k:=by simp
     have hfib:S_ord.card=2*E_reg.card:=by
       have hmap:S_ord.card=∑ e∈E_reg,(S_ord.filter (fun p ↦ s(p.1,p.2)=e)).card:=by
         rw [← Finset.card_biUnion]
         · congr 1; ext p; simp [S_ord]
         · intro e₁ _ e₂ _ hne
           dsimp only [Function.onFun]
           rw [qb]
           intro p hp₁ hp₂
           exact hne ((qa.mp hp₁).2.symm.trans (qa.mp hp₂).2)
       rw [hmap]
       have h2e:∀ e∈E_reg,(S_ord.filter (fun p ↦ s(p.1,p.2)=e)).card=2:=by
         intro e he
         induction e using Sym2.ind with
         | h a b =>
           have hab:a ≠ b:=((hE_reg_mem a b).mp he).1
           have hset:S_ord.filter (fun p ↦ s(p.1,p.2)=s(a,b))={(a,b),(b,a)}:=by
             ext ⟨x,y⟩
             simp only [S_ord,qa,mem_univ,true_and,qp,ro,
               Prod.mk.injEq,qt]
             constructor
             · rintro ⟨_,h⟩; exact h
             · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
               · exact ⟨he,Or.inl ⟨rfl,rfl⟩⟩
               · exact ⟨by rwa [qo],Or.inr ⟨rfl,rfl⟩⟩
           rw [hset,card_pair]
           intro h; exact hab (q5 h).1
       rw [Finset.sum_congr rfl h2e,q0,smul_eq_mul,mul_comm]
     omega
   have h2r:2*(E_reg.card:ℝ)<=(k:ℝ) ^ 2:=by
     have:(2*E_reg.card:ℝ)<=((k*k:ℕ):ℝ):=by exact_mod_cast h2
     push_cast at this; linarith
   linarith
 let E_good:Finset (Sym2 (Fin n)) :=
   G.edgeFinset.filter (fun e ↦ ∃ i j:Fin k,s(i,j)∈E_reg ∧
     ∃ u∈V i,∃ v∈V j,e=s(u,v))
 let E_bad:Finset (Sym2 (Fin n)):=G.edgeFinset \ E_good
 let V_union:Finset (Fin n):=qc.biUnion V
 let D_trim:Finset (Fin n):=qc \ V_union
 have hV_union_card:V_union.card=k*m:=by
   rw [Finset.card_biUnion (fun i _ j _ hij ↦ hV_disj i j hij)]
   simp [hV_card]
 have hD_trim_card:D_trim.card<=k:=by
   have hsub:V_union ⊆ qc:=subset_univ _
   rw [Finset.card_sdiff_of_subset hsub,Finset.card_univ,Fintype.card_fin,hV_union_card]
   have hmod:n=k*m+n % k:=(Nat.div_add_mod n k).symm
   have hlt:n % k < k:=Nat.mod_lt n hk_pos
   omega
 let B_trim:Finset (Sym2 (Fin n)) :=
   D_trim.biUnion (fun x ↦ (qc:Finset (Fin n)).image (fun y ↦ s(x,y)))
 let B_intra:Finset (Sym2 (Fin n)) :=
   (qc:Finset (Fin k)).biUnion (fun i ↦
     (V i ×ˢ V i).image (fun p ↦ s(p.1,p.2)))
 let badPairs:Finset (Fin k × Fin k) :=
   qc.filter (fun p ↦ p.1 ≠ p.2 ∧ ¬ G.IsUniform ε_reg (U p.1) (U p.2))
 let B_nonunif:Finset (Sym2 (Fin n)) :=
   badPairs.biUnion (fun p ↦ (V p.1 ×ˢ V p.2).image (fun q ↦ s(q.1,q.2)))
 have hE_bad_sub:E_bad ⊆ B_trim ∪ (B_intra ∪ B_nonunif):=by
   intro e he
   rw [qk] at he
   obtain ⟨heG,he_not_good⟩:=he
   induction e using Sym2.ind with
   | h u v =>
     by_cases hu:u∈V_union
     · by_cases hv:v∈V_union
       · obtain ⟨i,_,hui⟩:=qr.mp hu
         obtain ⟨j,_,hvj⟩:=qr.mp hv
         by_cases hij:i=j
         · subst hij
           refine q9 _ (q8 _ ?_)
           exact qr.mpr ⟨i,mem_univ i,
             qh.mpr ⟨(u,v),mem_product.mpr ⟨hui,hvj⟩,rfl⟩⟩
         · have hnotreg:s(i,j) ∉ E_reg:=fun hreg ↦
             he_not_good (qa.mpr ⟨heG,i,j,hreg,u,hui,v,hvj,rfl⟩)
           have hnotunif:¬ G.IsUniform ε_reg (U i) (U j):=fun hunif ↦
             hnotreg ((hE_reg_mem i j).mpr ⟨hij,hunif⟩)
           refine q9 _ (q9 _ ?_)
           exact qr.mpr ⟨(i,j),qa.mpr ⟨mem_univ _,hij,hnotunif⟩,
             qh.mpr ⟨(u,v),mem_product.mpr ⟨hui,hvj⟩,rfl⟩⟩
       · refine q8 _ (qr.mpr ⟨v,qk.mpr ⟨mem_univ v,hv⟩,
           qh.mpr ⟨u,mem_univ u,qo⟩⟩)
     · refine q8 _ (qr.mpr ⟨u,qk.mpr ⟨mem_univ u,hu⟩,
         qh.mpr ⟨v,mem_univ v,rfl⟩⟩)
 have hB_trim_card:(B_trim.card:ℝ)<=(K_max:ℝ)*(n:ℝ):=by
   have h1:B_trim.card<=D_trim.card*n:=by
     calc B_trim.card
        <=∑ x∈D_trim,((qc:Finset (Fin n)).image (fun y ↦ s(x,y))).card :=
           card_biUnion_le
       _<=∑ _x∈D_trim,n:=sum_le_sum fun x _ ↦
           rl.trans (by simp)
       _=D_trim.card*n:=by simp
   have h2:B_trim.card<=K_max*n :=
     h1.trans (Nat.mul_le_mul_right n (hD_trim_card.trans hk_max))
   exact_mod_cast h2
 have hB_intra_card:(B_intra.card:ℝ)<=(ζ / (16*(L:ℝ) ^ 2))*(n:ℝ) ^ 2:=by
   have h1:B_intra.card<=k*(m*m):=by
     calc B_intra.card
        <=∑ i:Fin k,((V i ×ˢ V i).image (fun p ↦ s(p.1,p.2))).card:=card_biUnion_le
       _<=∑ i:Fin k,(m*m):=sum_le_sum fun i _ ↦
           rl.trans (by rw [card_product,hV_card i])
       _=k*(m*m):=by simp
   have h1r:(B_intra.card:ℝ)<=(k:ℝ)*(m:ℝ) ^ 2:=by
     have:(B_intra.card:ℝ)<=((k*(m*m):ℕ):ℝ):=by exact_mod_cast h1
     push_cast at this; linarith
   have hl_le_k:(l:ℝ)<=(k:ℝ):=by exact_mod_cast hl_k
   have hkm2:(k:ℝ)*(m:ℝ) ^ 2<=(n:ℝ) ^ 2 / (k:ℝ):=by
     rw [le_div_iff₀ hk_real_pos]
     have:((k:ℝ)*(m:ℝ)) ^ 2<=(n:ℝ) ^ 2 :=
       pow_le_pow_left₀ (by positivity) hkm_le_n_real 2
     nlinarith
   have hdiv:(n:ℝ) ^ 2 / (k:ℝ)<=(ζ / (16*(L:ℝ) ^ 2))*(n:ℝ) ^ 2:=by
     have h16:(16*(L:ℝ) ^ 2) / ζ<=(k:ℝ):=hl_bound.trans hl_le_k
     have hinv:1 / (k:ℝ)<=ζ / (16*(L:ℝ) ^ 2):=by
       rw [div_le_div_iff₀ hk_real_pos (by positivity)]
       have:=(div_le_iff₀ hζ).mp h16
       linarith
     calc (n:ℝ) ^ 2 / (k:ℝ)=(1 / (k:ℝ))*(n:ℝ) ^ 2:=by ring
       _<=(ζ / (16*(L:ℝ) ^ 2))*(n:ℝ) ^ 2 :=
         qg hinv (sq_nonneg _)
   exact h1r.trans (hkm2.trans hdiv)
 have hB_nonunif_card:(B_nonunif.card:ℝ)<=(ζ / (16*(L:ℝ) ^ 2))*(n:ℝ) ^ 2:=by
   have hbad_le:badPairs.card<=(P.nonUniforms G ε_reg).card:=by
     refine Finset.card_le_card_of_injOn (fun p ↦ (U p.1,U p.2)) ?_ ?_
     · intro p hp
       simp only [mem_coe,badPairs,qa,mem_univ,true_and] at hp
       rw [mem_coe,Finpartition.mk_mem_nonUniforms]
       exact ⟨hU_mem p.1,hU_mem p.2,fun h ↦ hp.1 (hU_inj h),hp.2⟩
     · intro p₁ _ p₂ _ h
       have h1:U p₁.1=U p₂.1:=(q5 h).1
       have h2:U p₁.2=U p₂.2:=(q5 h).2
       exact Prod.ext (hU_inj h1) (hU_inj h2)
   have h1:B_nonunif.card<=badPairs.card*(m*m):=by
     calc B_nonunif.card
        <=∑ p∈badPairs,((V p.1 ×ˢ V p.2).image (fun q ↦ s(q.1,q.2))).card :=
           card_biUnion_le
       _<=∑ _p∈badPairs,(m*m):=sum_le_sum fun p _ ↦
           rl.trans (by rw [card_product,hV_card p.1,hV_card p.2])
       _=badPairs.card*(m*m):=by simp
   have h1r:(B_nonunif.card:ℝ)<=(badPairs.card:ℝ)*(m:ℝ) ^ 2:=by
     have:(B_nonunif.card:ℝ)<=((badPairs.card*(m*m):ℕ):ℝ):=by exact_mod_cast h1
     push_cast at this; linarith
   have hbad_r:(badPairs.card:ℝ)<=(k:ℝ) ^ 2*ε_reg:=by
     have hnu:((P.nonUniforms G ε_reg).card:ℝ)<=((k*(k - 1):ℕ):ℝ)*ε_reg:=hP_unif
     have hkk:((k*(k - 1):ℕ):ℝ)<=(k:ℝ) ^ 2:=by
       have:k*(k - 1)<=k*k:=Nat.mul_le_mul_left k (Nat.sub_le k 1)
       rw [sq]
       exact_mod_cast this
     calc (badPairs.card:ℝ)<=((P.nonUniforms G ε_reg).card:ℝ):=by exact_mod_cast hbad_le
       _<=((k*(k - 1):ℕ):ℝ)*ε_reg:=hnu
       _<=(k:ℝ) ^ 2*ε_reg:=qg hkk hε_reg_pos.le
   calc (B_nonunif.card:ℝ)
      <=((k:ℝ) ^ 2*ε_reg)*(m:ℝ) ^ 2 :=
         h1r.trans (qg hbad_r (sq_nonneg _))
     _=ε_reg*((k:ℝ)*(m:ℝ)) ^ 2:=by ring
     _<=ε_reg*(n:ℝ) ^ 2 :=
         qf (pow_le_pow_left₀ (by positivity) hkm_le_n_real 2) hε_reg_pos.le
     _<=(ζ / (16*(L:ℝ) ^ 2))*(n:ℝ) ^ 2 :=
         qg hε_reg_ζ (sq_nonneg _)
 have htrim_n:(K_max:ℝ)*(n:ℝ)<=(ζ / (16*(L:ℝ) ^ 2))*(n:ℝ) ^ 2:=by
   have hn_ceil:16*(L:ℝ) ^ 2*(K_max:ℝ) / ζ<=(n:ℝ):=by
     have h1:Nat.ceil (16*(L:ℝ) ^ 2*(K_max:ℝ) / ζ)<=n :=
       le_trans (re _ _) hn
     exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
   have hmul:16*(L:ℝ) ^ 2*(K_max:ℝ)<=(n:ℝ)*ζ:=(div_le_iff₀ hζ).mp hn_ceil
   have hdiv:(K_max:ℝ)<=(ζ / (16*(L:ℝ) ^ 2))*(n:ℝ):=by
     rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
     linarith
   calc (K_max:ℝ)*(n:ℝ)<=((ζ / (16*(L:ℝ) ^ 2))*(n:ℝ))*(n:ℝ) :=
         qg hdiv hn_real_pos.le
     _=(ζ / (16*(L:ℝ) ^ 2))*(n:ℝ) ^ 2:=by ring
 have hE_bad_card:(E_bad.card:ℝ)<=(3*ζ / (16*(L:ℝ) ^ 2))*(n:ℝ) ^ 2:=by
   have hcard:E_bad.card<=B_trim.card+(B_intra.card+B_nonunif.card) :=
     (qi hE_bad_sub).trans
       ((rh _ _).trans (Nat.add_le_add_left (rh _ _) _))
   have hcard_r:(E_bad.card:ℝ)<=(B_trim.card:ℝ)+(B_intra.card:ℝ)+(B_nonunif.card:ℝ):=by
     have:(E_bad.card:ℝ)<=((B_trim.card+(B_intra.card+B_nonunif.card):ℕ):ℝ):=by
       exact_mod_cast hcard
     push_cast at this; linarith
   calc (E_bad.card:ℝ)
      <=(B_trim.card:ℝ)+(B_intra.card:ℝ)+(B_nonunif.card:ℝ):=hcard_r
     _<=(ζ / (16*(L:ℝ) ^ 2))*(n:ℝ) ^ 2+(ζ / (16*(L:ℝ) ^ 2))*(n:ℝ) ^ 2 +
         (ζ / (16*(L:ℝ) ^ 2))*(n:ℝ) ^ 2 :=
       add_le_add (add_le_add (hB_trim_card.trans htrim_n) hB_intra_card) hB_nonunif_card
     _=(3*ζ / (16*(L:ℝ) ^ 2))*(n:ℝ) ^ 2:=by ring
 let 𝒬_good:Finset (Finset (Fin n)) :=
   𝒬3.filter (fun Q ↦ ∀ e∈G.edgeFinset,(∀ x∈e,x∈Q)->e∈E_good)
 let clSet:Finset (Fin n)->Finset (Fin k) :=
   fun Q ↦ qc.filter (fun i ↦ (Q ∩ V i).Nonempty)
 let 𝒯:Finset (Finset (Fin k)) :=
   qc.filter (fun T ↦ 3<=T.card ∧ T.card<=L ∧
     ∀ i∈T,∀ j∈T,i ≠ j->s(i,j)∈E_reg)
 have hQgood_props:∀ Q∈𝒬_good,
     clSet Q∈𝒯 ∧ (clSet Q).card=Q.card ∧
     (∀ i∈clSet Q,(Q ∩ V i).card=1) ∧
     (∀ u∈Q,∃ i∈clSet Q,u∈V i):=by
   intro Q hQ
   have hQ3:Q∈𝒬3:=(qa.mp hQ).1
   have hQedge_good:∀ e∈G.edgeFinset,(∀ x∈e,x∈Q)->e∈E_good :=
     (qa.mp hQ).2
   simp only [𝒬3,qa,mem_univ,true_and] at hQ3
   obtain ⟨hQ_lo,hQ_hi,hQ_cl⟩:=hQ3
   have hv_in_V:∀ u∈Q,∃ i:Fin k,u∈V i:=by
     intro u hu
     have hne:(Q.erase u).Nonempty:=by
       rw [Finset.nonempty_iff_ne_empty]
       intro hemp
       have:=rd hu
       rw [hemp,card_empty] at this
       omega
     obtain ⟨v,hv⟩:=hne
     have huv:u ≠ v:=(ql.mp hv).1.symm
     have hvQ:v∈Q:=(ql.mp hv).2
     have hadj:G.Adj u v:=hQ_cl hu hvQ huv
     have hgood:=hQedge_good s(u,v) (qs.mpr hadj) (fun x hx ↦ by
       rcases qe.mp hx with rfl | rfl <;> assumption)
     obtain ⟨i,j,_,a,ha,b,hb,heq⟩:=(qa.mp hgood).2
     rcases qt.mp heq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
     · exact ⟨i,ha⟩
     · exact ⟨j,hb⟩
   have huniq_in_V:∀ i:Fin k,∀ u∈Q,∀ v∈Q,u∈V i->v∈V i->u=v:=by
     intro i u hu v hv hui hvi
     by_contra huv
     have hadj:G.Adj u v:=hQ_cl hu hv huv
     have hgood:=hQedge_good s(u,v) (qs.mpr hadj) (fun x hx ↦ by
       rcases qe.mp hx with rfl | rfl <;> assumption)
     obtain ⟨a,b,hab_reg,x,hxa,y,hyb,heq⟩:=(qa.mp hgood).2
     have hab_ne:a ≠ b:=((hE_reg_mem a b).mp hab_reg).1
     rcases qt.mp heq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
     · have hia:i=a:=by
         by_contra h; exact qb.mp (hV_disj i a h) hui hxa
       have hib:i=b:=by
         by_contra h; exact qb.mp (hV_disj i b h) hvi hyb
       exact hab_ne (hia.symm.trans hib)
     · have hib:i=b:=by
         by_contra h; exact qb.mp (hV_disj i b h) hui hyb
       have hia:i=a:=by
         by_contra h; exact qb.mp (hV_disj i a h) hvi hxa
       exact hab_ne (hia.symm.trans hib)
   have hcard_one:∀ i∈clSet Q,(Q ∩ V i).card=1:=by
     intro i hi
     obtain ⟨u,hu⟩:=(qa.mp hi).2
     rw [Finset.card_eq_one]
     refine ⟨u,?_⟩
     ext v
     simp only [qq,ro]
     constructor
     · rintro ⟨hvQ,hvi⟩
       exact huniq_in_V i v hvQ u (qq.mp hu).1 hvi (qq.mp hu).2
     · rintro rfl; exact qq.mp hu
   have hv_cl:∀ u∈Q,∃ i∈clSet Q,u∈V i:=by
     intro u hu
     obtain ⟨i,hui⟩:=hv_in_V u hu
     exact ⟨i,qa.mpr ⟨mem_univ i,⟨u,qq.mpr ⟨hu,hui⟩⟩⟩,hui⟩
   have hcard_eq:(clSet Q).card=Q.card:=by
     symm
     refine qz (fun u hu ↦ (hv_cl u hu).choose) ?_ ?_ ?_
     · intro u hu; exact (hv_cl u hu).choose_spec.1
     · intro u₁ hu₁ u₂ hu₂ heq
       have h1:u₁∈V ((hv_cl u₁ hu₁).choose):=(hv_cl u₁ hu₁).choose_spec.2
       have h2:u₂∈V ((hv_cl u₁ hu₁).choose):=heq ▸ (hv_cl u₂ hu₂).choose_spec.2
       exact huniq_in_V _ u₁ hu₁ u₂ hu₂ h1 h2
     · intro i hi
       obtain ⟨u,hu⟩:=(qa.mp hi).2
       have huQ:u∈Q:=(qq.mp hu).1
       have hui:u∈V i:=(qq.mp hu).2
       refine ⟨u,huQ,?_⟩
       by_contra hne
       exact qb.mp (hV_disj _ i hne) (hv_cl u huQ).choose_spec.2 hui
   have hreg_pairs:∀ i∈clSet Q,∀ j∈clSet Q,i ≠ j->s(i,j)∈E_reg:=by
     intro i hi j hj hij
     obtain ⟨u,hu⟩:=(qa.mp hi).2
     obtain ⟨v,hv⟩:=(qa.mp hj).2
     have huQ:u∈Q:=(qq.mp hu).1
     have hui:u∈V i:=(qq.mp hu).2
     have hvQ:v∈Q:=(qq.mp hv).1
     have hvj:v∈V j:=(qq.mp hv).2
     have huv:u ≠ v:=fun heq ↦ qb.mp (hV_disj i j hij) hui (heq ▸ hvj)
     have hgood:=hQedge_good s(u,v) (qs.mpr (hQ_cl huQ hvQ huv)) (fun x hx ↦ by
       rcases qe.mp hx with rfl | rfl <;> assumption)
     obtain ⟨a,b,hab_reg,x,hxa,y,hyb,heq⟩:=(qa.mp hgood).2
     rcases qt.mp heq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
     · have hia:i=a:=by
         by_contra h; exact qb.mp (hV_disj i a h) hui hxa
       have hjb:j=b:=by
         by_contra h; exact qb.mp (hV_disj j b h) hvj hyb
       rwa [hia,hjb]
     · have hib:i=b:=by
         by_contra h; exact qb.mp (hV_disj i b h) hui hyb
       have hja:j=a:=by
         by_contra h; exact qb.mp (hV_disj j a h) hvj hxa
       rw [hib,hja,qo]; exact hab_reg
   refine ⟨qa.mpr ⟨mem_univ _,hcard_eq ▸ hQ_lo,hcard_eq ▸ hQ_hi,hreg_pairs⟩,
     hcard_eq,hcard_one,hv_cl⟩
 have hdrop_bad :
     ∑ Q∈𝒬3 \ 𝒬_good,((Q.card.choose 2:ℝ) - 1)*w Q ≤
       (L:ℝ) ^ 2*(E_bad.card:ℝ):=by
   have hstep1:∑ Q∈𝒬3 \ 𝒬_good,((Q.card.choose 2:ℝ) - 1)*w Q ≤
       (L:ℝ) ^ 2*∑ Q∈𝒬3 \ 𝒬_good,w Q:=by
     rw [mul_sum]
     refine sum_le_sum fun Q hQ ↦ ?_
     have hQ3:Q∈𝒬3:=(qk.mp hQ).1
     have hQL:Q.card<=L:=(qa.mp hQ3).2.2.1
     have hch:(Q.card.choose 2:ℝ) - 1<=(L:ℝ) ^ 2:=by
       have h1:Q.card.choose 2<=Q.card*Q.card:=by
         rw [q3]
         exact Nat.div_le_self _ 2 |>.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ 1))
       have h2:Q.card*Q.card<=L*L:=Nat.mul_le_mul hQL hQL
       have h3:(Q.card.choose 2:ℝ)<=(L:ℝ) ^ 2:=by
         have:(Q.card.choose 2:ℝ)<=((L*L:ℕ):ℝ):=by
           exact_mod_cast h1.trans h2
         push_cast at this; linarith
       linarith
     exact qg hch (hw_nonneg Q)
   have hstep2:∑ Q∈𝒬3 \ 𝒬_good,w Q<=(E_bad.card:ℝ):=by
     have hhas_bad:∀ Q∈𝒬3 \ 𝒬_good,
         ∃ e∈E_bad,∀ x∈e,x∈Q:=by
       intro Q hQ
       obtain ⟨hQ3,hnot⟩:=qk.mp hQ
       simp only [𝒬_good,qa,hQ3,true_and,not_forall] at hnot
       obtain ⟨e,heG,heQ,hnotg⟩:=hnot
       exact ⟨e,qk.mpr ⟨heG,hnotg⟩,heQ⟩
     calc ∑ Q∈𝒬3 \ 𝒬_good,w Q
        <=∑ Q∈𝒬3 \ 𝒬_good,∑ e∈E_bad,if (∀ x∈e,x∈Q) then w Q else 0:=by
           refine sum_le_sum fun Q hQ ↦ ?_
           obtain ⟨e₀,he₀,he₀Q⟩:=hhas_bad Q hQ
           calc w Q=(if (∀ x∈e₀,x∈Q) then w Q else 0):=(if_pos he₀Q).symm
             _<=∑ e∈E_bad,if (∀ x∈e,x∈Q) then w Q else 0 :=
               single_le_sum (f:=fun e ↦ if (∀ x∈e,x∈Q) then w Q else 0)
                 (fun e _ ↦ by split_ifs <;> [exact hw_nonneg Q; exact le_rfl]) he₀
       _=∑ e∈E_bad,∑ Q∈𝒬3 \ 𝒬_good,if (∀ x∈e,x∈Q) then w Q else 0:=rq
       _<=∑ e∈E_bad,(1:ℝ):=by
           refine sum_le_sum fun e he ↦ ?_
           rw [← ra]
           have hsub:(𝒬3 \ 𝒬_good).filter (fun Q ↦ ∀ x∈e,x∈Q) ⊆
               qc.filter (fun Q ↦ 3<=Q.card ∧ Q.card<=L ∧
                 G.IsClique (Q:Set (Fin n)) ∧ ∀ x∈e,x∈Q):=by
             intro Q hQ
             obtain ⟨hQs,heQ⟩:=qa.mp hQ
             have hQ3:=(qk.mp hQs).1
             simp only [𝒬3,qa,mem_univ,true_and] at hQ3 ⊢
             exact ⟨hQ3.1,hQ3.2.1,hQ3.2.2,heQ⟩
           exact (sum_le_sum_of_subset_of_nonneg hsub (fun Q _ _ ↦ hw_nonneg Q)).trans
             (hw_edge e (qk.mp he).1)
       _=(E_bad.card:ℝ):=by simp
   exact hstep1.trans (qf hstep2 hL2_pos.le)
 let α₀:{ T // T∈𝒯 }->ℝ:=fun T ↦
   (1 / (m:ℝ) ^ 2)*∑ Q∈𝒬_good.filter (fun Q ↦ clSet Q=T.1),w Q
 have hα₀_nonneg:∀ T,0<=α₀ T:=fun T ↦
   mul_nonneg (by positivity) (sum_nonneg fun Q _ ↦ hw_nonneg Q)
 have hep_ex:∀ e∈E_reg,∃ i j:Fin k,i ≠ j ∧ e=s(i,j):=by
   intro e he
   induction e using Sym2.ind with
   | h i j => exact ⟨i,j,((hE_reg_mem i j).mp he).1,rfl⟩
 let ep1:{ e // e∈E_reg }->Fin k:=fun e ↦ (hep_ex e.1 e.2).choose
 let ep2:{ e // e∈E_reg }->Fin k:=fun e ↦ (hep_ex e.1 e.2).choose_spec.choose
 have hep_ne:∀ e:{ e // e∈E_reg },ep1 e ≠ ep2 e :=
   fun e ↦ (hep_ex e.1 e.2).choose_spec.choose_spec.1
 have hep_eq:∀ e:{ e // e∈E_reg },e.1=s(ep1 e,ep2 e) :=
   fun e ↦ (hep_ex e.1 e.2).choose_spec.choose_spec.2
 let A:{ e // e∈E_reg }->{ T // T∈𝒯 }->ℝ :=
   fun e T ↦ if (∀ i∈e.1,i∈T.1) then 1 else 0
 let b:{ e // e∈E_reg }->ℝ :=
   fun e ↦ (G.edgeDensity (V (ep1 e)) (V (ep2 e)):ℝ)
 let c:{ T // T∈𝒯 }->ℝ :=
   fun T ↦ (T.1.card.choose 2:ℝ) - 1
 have hα₀_le:∀ e:{ e // e∈E_reg },∑ T:{ T // T∈𝒯 },A e T*α₀ T<=b e:=by
   intro e
   let i:=ep1 e
   let j:=ep2 e
   have hij:i ≠ j:=hep_ne e
   have he_eq:e.1=s(i,j):=hep_eq e
   have hcond:∀ T:Finset (Fin k),(∀ x∈e.1,x∈T) ↔ (i∈T ∧ j∈T):=by
     intro T; rw [he_eq]
     exact ⟨fun h ↦ ⟨h i (Sym2.mem_mk_left i j),h j (Sym2.mem_mk_right i j)⟩,
       fun ⟨hi,hj⟩ x hx ↦ by rcases qe.mp hx with rfl | rfl <;> assumption⟩
   have hsum_lhs:∑ T:{ T // T∈𝒯 },A e T*α₀ T =
       (1 / (m:ℝ) ^ 2)*∑ Q∈𝒬_good.filter (fun Q ↦ i∈clSet Q ∧ j∈clSet Q),w Q:=by
     have h1:∑ T:{ T // T∈𝒯 },A e T*α₀ T =
         (1 / (m:ℝ) ^ 2)*∑ T∈𝒯.filter (fun T ↦ i∈T ∧ j∈T),
           ∑ Q∈𝒬_good.filter (fun Q ↦ clSet Q=T),w Q:=by
       rw [mul_sum,ra,← Finset.sum_coe_sort 𝒯]
       refine sum_congr rfl fun T _ ↦ ?_
       simp only [A,hcond T.1,α₀]
       split_ifs <;> ring
     rw [h1]
     congr 1
     rw [← Finset.sum_biUnion]
     · congr 1
       ext Q
       simp only [qr,qa]
       constructor
       · rintro ⟨T,⟨_,hiT,hjT⟩,hQg,rfl⟩; exact ⟨hQg,hiT,hjT⟩
       · rintro ⟨hQg,hiQ,hjQ⟩
         exact ⟨clSet Q,⟨(hQgood_props Q hQg).1,hiQ,hjQ⟩,hQg,rfl⟩
     · intro T₁ _ T₂ _ hne
       dsimp only [Function.onFun]
       rw [qb]
       intro Q h1 h2
       exact hne ((qa.mp h1).2.symm.trans (qa.mp h2).2)
   rw [hsum_lhs]
   have hsum_inter:∑ Q∈𝒬_good.filter (fun Q ↦ i∈clSet Q ∧ j∈clSet Q),w Q ≤
       ((G.interedges (V i) (V j)).card:ℝ):=by
     have hpair_ex:∀ Q∈𝒬_good.filter (fun Q ↦ i∈clSet Q ∧ j∈clSet Q),
         ∃ p∈G.interedges (V i) (V j),p.1∈Q ∧ p.2∈Q:=by
       intro Q hQ
       obtain ⟨hQg,hiQ,hjQ⟩:=qa.mp hQ
       obtain ⟨u,hu⟩:=(qa.mp hiQ).2
       obtain ⟨v,hv⟩:=(qa.mp hjQ).2
       have huQ:u∈Q:=(qq.mp hu).1
       have hui:u∈V i:=(qq.mp hu).2
       have hvQ:v∈Q:=(qq.mp hv).1
       have hvj:v∈V j:=(qq.mp hv).2
       have huv:u ≠ v:=fun h ↦ qb.mp (hV_disj i j hij) hui (h ▸ hvj)
       have hQcl:G.IsClique (Q:Set (Fin n)):=(qa.mp (qa.mp hQg).1).2.2.2
       exact ⟨(u,v),(q7 G).mpr ⟨hui,hvj,hQcl huQ hvQ huv⟩,huQ,hvQ⟩
     calc ∑ Q∈𝒬_good.filter (fun Q ↦ i∈clSet Q ∧ j∈clSet Q),w Q
        <=∑ Q∈𝒬_good.filter (fun Q ↦ i∈clSet Q ∧ j∈clSet Q),
             ∑ p∈G.interedges (V i) (V j),if (p.1∈Q ∧ p.2∈Q) then w Q else 0:=by
           refine sum_le_sum fun Q hQ ↦ ?_
           obtain ⟨p₀,hp₀,hp₀Q⟩:=hpair_ex Q hQ
           calc w Q=(if (p₀.1∈Q ∧ p₀.2∈Q) then w Q else 0):=(if_pos hp₀Q).symm
             _<=∑ p∈G.interedges (V i) (V j),if (p.1∈Q ∧ p.2∈Q) then w Q else 0 :=
               single_le_sum (f:=fun p ↦ if (p.1∈Q ∧ p.2∈Q) then w Q else 0)
                 (fun p _ ↦ by split_ifs <;> [exact hw_nonneg Q; exact le_rfl]) hp₀
       _=∑ p∈G.interedges (V i) (V j),
             ∑ Q∈𝒬_good.filter (fun Q ↦ i∈clSet Q ∧ j∈clSet Q),
               if (p.1∈Q ∧ p.2∈Q) then w Q else 0:=rq
       _<=∑ p∈G.interedges (V i) (V j),(1:ℝ):=by
           refine sum_le_sum fun p hp ↦ ?_
           rw [← ra]
           have hadj:G.Adj p.1 p.2:=((q7 G).mp hp).2.2
           have hsub:(𝒬_good.filter (fun Q ↦ i∈clSet Q ∧ j∈clSet Q)).filter
               (fun Q ↦ p.1∈Q ∧ p.2∈Q) ⊆
               qc.filter (fun Q ↦ 3<=Q.card ∧ Q.card<=L ∧
                 G.IsClique (Q:Set (Fin n)) ∧ ∀ x∈s(p.1,p.2),x∈Q):=by
             intro Q hQ
             obtain ⟨hQ1,hp1,hp2⟩:=qa.mp hQ
             have hQ3:=(qa.mp (qa.mp hQ1).1).1
             simp only [𝒬3,qa,mem_univ,true_and] at hQ3 ⊢
             refine ⟨hQ3.1,hQ3.2.1,hQ3.2.2,fun x hx ↦ ?_⟩
             rcases qe.mp hx with rfl | rfl <;> assumption
           exact (sum_le_sum_of_subset_of_nonneg hsub (fun Q _ _ ↦ hw_nonneg Q)).trans
             (hw_edge s(p.1,p.2) (qs.mpr hadj))
       _=((G.interedges (V i) (V j)).card:ℝ):=by simp
   have hbd:b e=(1 / (m:ℝ) ^ 2)*((G.interedges (V i) (V j)).card:ℝ):=by
     simp only [b,i,j,SimpleGraph.edgeDensity,Rel.edgeDensity,SimpleGraph.interedges]
     push_cast
     rw [hV_card (ep1 e),hV_card (ep2 e)]
     ring
   rw [hbd]
   exact qf hsum_inter (by positivity)
 have hbounded:∀ x:{ T // T∈𝒯 }->ℝ,
     (∀ T,0<=x T)->(∀ e,∑ T,A e T*x T<=b e)->∀ T,x T<=1:=by
   intro x hx_nn hx_le T
   have hT:=(qa.mp T.2).2
   have h2:2<=T.1.card:=by omega
   obtain ⟨a,ha,b',hb',hab⟩:=Finset.one_lt_card.mp (by omega:1 < T.1.card)
   have he_mem:s(a,b')∈E_reg:=hT.2.2 a ha b' hb' hab
   let e:{ e // e∈E_reg }:=⟨s(a,b'),he_mem⟩
   have hAeT:A e T=1:=by
     simp only [A,e]
     rw [if_pos]
     intro u hu
     rcases qe.mp hu with rfl | rfl <;> assumption
   have hbe_le:b e<=1:=by
     have h1:G.edgeDensity (V (ep1 e)) (V (ep2 e))<=1 :=
       SimpleGraph.edgeDensity_le_one G _ _
     change (G.edgeDensity (V (ep1 e)) (V (ep2 e)):ℝ)<=1
     exact_mod_cast h1
   calc x T=A e T*x T:=by rw [hAeT,one_mul]
     _<=∑ T':{ T // T∈𝒯 },A e T'*x T' :=
       single_le_sum (fun T' _ ↦ mul_nonneg (by simp only [A]; split_ifs <;> norm_num) (hx_nn T'))
         (mem_univ T)
     _<=b e:=hx_le e
     _<=1:=hbe_le
 obtain ⟨α_star,hα_nn,hα_le,hα_opt,hα_supp_card⟩ :=
   bfs_support_bound A b c 1 α₀ hα₀_nonneg hα₀_le hbounded
 have hα₀_obj:(∑ T:{ T // T∈𝒯 },c T*α₀ T)*(m:ℝ) ^ 2 =
     ∑ Q∈𝒬_good,((Q.card.choose 2:ℝ) - 1)*w Q:=by
   rw [sum_mul]
   have h1:∑ T:{ T // T∈𝒯 },c T*α₀ T*(m:ℝ) ^ 2 =
       ∑ T∈𝒯,∑ Q∈𝒬_good.filter (fun Q ↦ clSet Q=T),
         ((Q.card.choose 2:ℝ) - 1)*w Q:=by
     rw [← Finset.sum_coe_sort 𝒯]
     refine sum_congr rfl fun T _ ↦ ?_
     have hm2_ne:(m:ℝ) ^ 2 ≠ 0:=by positivity
     calc c T*α₀ T*(m:ℝ) ^ 2
        =c T*∑ Q∈𝒬_good.filter (fun Q ↦ clSet Q=T.1),w Q:=by
           simp only [α₀]; field_simp
       _=∑ Q∈𝒬_good.filter (fun Q ↦ clSet Q=T.1),c T*w Q:=mul_sum _ _ _
       _=∑ Q∈𝒬_good.filter (fun Q ↦ clSet Q=T.1),
           ((Q.card.choose 2:ℝ) - 1)*w Q:=by
         refine sum_congr rfl fun Q hQ ↦ ?_
         have hQg:Q∈𝒬_good:=(qa.mp hQ).1
         have hcl:clSet Q=T.1:=(qa.mp hQ).2
         have hcard:=(hQgood_props Q hQg).2.1
         simp only [c,← hcl,hcard]
   rw [h1,← Finset.sum_biUnion]
   · congr 1
     ext Q
     simp only [qr,qa]
     exact ⟨fun ⟨_,_,hQg,_⟩ ↦ hQg,
       fun hQg ↦ ⟨clSet Q,(hQgood_props Q hQg).1,hQg,rfl⟩⟩
   · intro T₁ _ T₂ _ hne
     dsimp only [Function.onFun]
     rw [qb]
     intro Q h1 h2
     exact hne ((qa.mp h1).2.symm.trans (qa.mp h2).2)
 let 𝒯_big:Finset { T // T∈𝒯 }:=qc.filter (fun T ↦ δ<=α_star T)
 let supp_α:Finset { T // T∈𝒯 }:=qc.filter (fun T ↦ α_star T ≠ 0)
 have h𝒯_big_sub:𝒯_big ⊆ supp_α:=by
   intro T hT
   exact qa.mpr ⟨mem_univ T,ne_of_gt (ri hδ_pos (qa.mp hT).2)⟩
 have hsupp_le_k2:(supp_α.card:ℝ)<=(k:ℝ) ^ 2 / 2:=by
   have h1:(supp_α.card:ℝ)<=(Fintype.card { e // e∈E_reg }:ℝ):=by
     exact_mod_cast hα_supp_card
   rw [Fintype.card_coe] at h1
   exact h1.trans hE_reg_card
 have hc_le_L2:∀ T:{ T // T∈𝒯 },c T<=(L:ℝ) ^ 2:=by
   intro T
   have hTL:T.1.card<=L:=(qa.mp T.2).2.2.1
   have h1:T.1.card.choose 2<=T.1.card*T.1.card:=by
     rw [q3]
     exact (Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ 1))
   have h2:T.1.card*T.1.card<=L*L:=Nat.mul_le_mul hTL hTL
   have h3:(T.1.card.choose 2:ℝ)<=(L:ℝ) ^ 2:=by
     have:(T.1.card.choose 2:ℝ)<=((L*L:ℕ):ℝ):=by exact_mod_cast h1.trans h2
     push_cast at this; linarith
   simp only [c]; linarith
 have hc_nonneg:∀ T:{ T // T∈𝒯 },0<=c T:=by
   intro T
   have hT3:3<=T.1.card:=(qa.mp T.2).2.1
   have h1:1<=T.1.card.choose 2:=by
     rw [q3]
     have h32:3*(3 - 1)<=T.1.card*(T.1.card - 1):=Nat.mul_le_mul hT3 (by omega)
     omega
   have h1r:(1:ℝ)<=(T.1.card.choose 2:ℝ):=by exact_mod_cast h1
   simp only [c]; linarith
 have hdrop_small :
     (∑ T:{ T // T∈𝒯 },c T*α_star T - ∑ T∈𝒯_big,c T*α_star T)*(m:ℝ) ^ 2 ≤
       (ζ / 32)*(n:ℝ) ^ 2:=by
   have hdiff:∑ T:{ T // T∈𝒯 },c T*α_star T - ∑ T∈𝒯_big,c T*α_star T =
       ∑ T∈supp_α \ 𝒯_big,c T*α_star T:=by
     have hsub1:𝒯_big ⊆ supp_α:=h𝒯_big_sub
     have htot:∑ T:{ T // T∈𝒯 },c T*α_star T=∑ T∈supp_α,c T*α_star T:=by
       symm
       refine sum_subset (subset_univ supp_α) fun T _ hT ↦ ?_
       have h0:α_star T=0:=by
         by_contra hne; exact hT (qa.mpr ⟨mem_univ T,hne⟩)
       simp [h0]
     rw [htot,← Finset.sum_sdiff hsub1]
     ring
   rw [hdiff]
   have h1:∑ T∈supp_α \ 𝒯_big,c T*α_star T<=(supp_α.card:ℝ)*((L:ℝ) ^ 2*δ):=by
     calc ∑ T∈supp_α \ 𝒯_big,c T*α_star T
        <=∑ _T∈supp_α \ 𝒯_big,((L:ℝ) ^ 2*δ):=by
           refine sum_le_sum fun T hT ↦ ?_
           have hlt:α_star T < δ:=by
             have hnot:=(qk.mp hT).2
             simp only [𝒯_big,qa,mem_univ,true_and,not_le] at hnot
             exact hnot
           exact mul_le_mul (hc_le_L2 T) hlt.le (hα_nn T) hL2_pos.le
       _=((supp_α \ 𝒯_big).card:ℝ)*((L:ℝ) ^ 2*δ):=by simp
       _<=(supp_α.card:ℝ)*((L:ℝ) ^ 2*δ) :=
           qg (by exact_mod_cast qi rb) (by positivity)
   calc (∑ T∈supp_α \ 𝒯_big,c T*α_star T)*(m:ℝ) ^ 2
      <=((supp_α.card:ℝ)*((L:ℝ) ^ 2*δ))*(m:ℝ) ^ 2 :=
         qg h1 (sq_nonneg _)
     _<=(((k:ℝ) ^ 2 / 2)*((L:ℝ) ^ 2*δ))*(m:ℝ) ^ 2 :=
         qg
           (qg hsupp_le_k2 (by positivity)) (sq_nonneg _)
     _=((L:ℝ) ^ 2*δ / 2)*((k:ℝ)*(m:ℝ)) ^ 2:=by ring
     _<=((L:ℝ) ^ 2*δ / 2)*(n:ℝ) ^ 2 :=
         qf
           (pow_le_pow_left₀ (mul_nonneg hk_real_pos.le hm_pos.le) hkm_le_n_real 2)
           (div_nonneg (mul_nonneg hL2_pos.le hδ_pos.le) (by norm_num))
     _=(ζ / 32)*(n:ℝ) ^ 2:=by
         simp only [δ]; field_simp; ring
 have hcol_ex:∀ e:{ e // e∈E_reg },
     ∃ col:Sym2 (Fin n)->Option (Finset (Fin k)),
       ∀ T∈𝒯_big,(∀ x∈e.1,x∈T.1) →
         ∀ (H:SimpleGraph (Fin n)) [DecidableRel H.Adj],
           (∀ u v,H.Adj u v ↔ G.Adj u v ∧ col s(u,v)=some T.1) →
           H.IsUniform ε₁ (V (ep1 e)) (V (ep2 e)) ∧
           |(H.edgeDensity (V (ep1 e)) (V (ep2 e)):ℝ) - α_star T|<=ε₁:=by
   intro e
   let 𝒯_e:Finset { T // T∈𝒯 }:=𝒯_big.filter (fun T ↦ ∀ x∈e.1,x∈T.1)
   let r:ℕ:=𝒯_e.card
   let equiv_e:𝒯_e ≃ Fin r:=𝒯_e.equivFin
   let α_e:Fin r->ℝ:=fun s ↦ α_star (equiv_e.symm s).1
   have hα_e_δ:∀ s:Fin r,δ<=α_e s:=fun s ↦
     (qa.mp (qa.mp (equiv_e.symm s).2).1).2
   have hα_e_sum:∑ s:Fin r,α_e s<=(G.edgeDensity (V (ep1 e)) (V (ep2 e)):ℝ):=by
     have h1:∑ s:Fin r,α_e s=∑ T∈𝒯_e,α_star T:=by
       rw [← Finset.sum_coe_sort 𝒯_e]
       exact Fintype.sum_equiv equiv_e.symm _ _ (fun _ ↦ rfl)
     rw [h1]
     calc ∑ T∈𝒯_e,α_star T
        =∑ T∈𝒯_e,A e T*α_star T:=by
           refine sum_congr rfl fun T hT ↦ ?_
           have hTe:∀ x∈e.1,x∈T.1:=(qa.mp hT).2
           simp only [A,if_pos hTe,one_mul]
       _<=∑ T:{ T // T∈𝒯 },A e T*α_star T :=
           sum_le_sum_of_subset_of_nonneg (subset_univ _) fun T _ _ ↦
             mul_nonneg (by simp only [A]; split_ifs <;> norm_num) (hα_nn T)
       _<=b e:=hα_le e
   have he_unif:G.IsUniform ε_split (V (ep1 e)) (V (ep2 e)) :=
     hE_reg_unif_split (ep1 e) (ep2 e) (hep_eq e ▸ e.2)
   obtain ⟨col_raw,hcol_raw⟩:=hsplit n m hm_split G (V (ep1 e)) (V (ep2 e))
     (hV_disj (ep1 e) (ep2 e) (hep_ne e)) (hV_card (ep1 e)) (hV_card (ep2 e))
     he_unif r α_e hα_e_δ hα_e_sum
   refine ⟨fun f ↦ (col_raw f).map (fun s ↦ (equiv_e.symm s).1.1),?_⟩
   intro T hT hTe H _ hH
   have hT_mem:T∈𝒯_e:=qa.mpr ⟨hT,hTe⟩
   let s:Fin r:=equiv_e ⟨T,hT_mem⟩
   have hs_eq:(equiv_e.symm s).1=T:=by simp [s]
   have hcol_iff:∀ f:Sym2 (Fin n),
       (col_raw f).map (fun s' ↦ (equiv_e.symm s').1.1)=some T.1 ↔ col_raw f=some s:=by
     intro f
     cases hc:col_raw f with
     | none => simp
     | some s' =>
       simp only [Option.map_some,Option.some.injEq]
       constructor
       · intro heq
         have h1:(equiv_e.symm s').1=(equiv_e.symm s).1:=q6 (heq.trans (by rw [hs_eq]))
         have h2:equiv_e.symm s'=equiv_e.symm s:=q6 h1
         exact equiv_e.symm.injective h2
       · rintro rfl; rw [hs_eq]
   have hH':∀ u v,H.Adj u v ↔ G.Adj u v ∧ col_raw s(u,v)=some s:=fun u v ↦ by
     rw [hH u v,hcol_iff s(u,v)]
   have hres:=hcol_raw s H hH'
   simpa [α_e,hs_eq] using hres
 let owner:Sym2 (Fin k)->Sym2 (Fin n)->Option (Finset (Fin k)) :=
   fun e f ↦ if he:e∈E_reg then (hcol_ex ⟨e,he⟩).choose f else none
 have hQT_ex:∀ T∈𝒯_big,
     ∃ 𝒬:Finset (Finset (Fin n)),
       (∀ Q∈𝒬,Q.card=T.1.card ∧ G.IsClique (Q:Set (Fin n)) ∧
         (∀ i∈T.1,(Q ∩ V i).card=1) ∧
         (∀ u∈Q,∀ v∈Q,u ≠ v →
           ∃ i∈T.1,∃ j∈T.1,i ≠ j ∧ u∈V i ∧ v∈V j ∧
             owner s(i,j) s(u,v)=some T.1)) ∧
       (∀ Q₁∈𝒬,∀ Q₂∈𝒬,Q₁ ≠ Q₂->(Q₁ ∩ Q₂).card<=1) ∧
       (α_star T - η)*(m:ℝ) ^ 2<=(𝒬.card:ℝ):=by
   intro T hT
   have hT_props:=(qa.mp T.2).2
   let q:ℕ:=T.1.card
   have hq3:3<=q:=hT_props.1
   have hqL:q<=L:=hT_props.2.1
   let τ:T.1 ≃ Fin q:=T.1.equivFin
   let W:Fin q->Finset (Fin n):=fun a ↦ V (τ.symm a).1
   have hW_disj:∀ a b:Fin q,a ≠ b->Disjoint (W a) (W b):=fun a b hab ↦
     hV_disj _ _ (fun h ↦ hab (τ.symm.injective (q6 h)))
   have hW_card:∀ a:Fin q,(W a).card=m:=fun a ↦ hV_card _
   let G_T:SimpleGraph (Fin n) :=
     { Adj:=fun u v ↦ G.Adj u v ∧
         ∃ i∈T.1,∃ j∈T.1,i ≠ j ∧ u∈V i ∧ v∈V j ∧
           owner s(i,j) s(u,v)=some T.1
       symm:=⟨fun u v ⟨hadj,i,hi,j,hj,hij,hui,hvj,hown⟩ ↦
         ⟨hadj.symm,j,hj,i,hi,hij.symm,hvj,hui,by
           rw [qo (a:=j) (b:=i),qo (a:=v) (b:=u)]
           exact hown⟩⟩
       loopless:=⟨fun u ⟨hadj,_⟩ ↦ hadj.ne rfl⟩ }
   have hGT_unif:∀ a b:Fin q,a ≠ b →
       G_T.IsUniform ε₁ (W a) (W b) ∧
       |(G_T.edgeDensity (W a) (W b):ℝ) - α_star T|<=ε₁:=by
     intro a b hab
     let i:=(τ.symm a).1
     let j:=(τ.symm b).1
     have hiT:i∈T.1:=(τ.symm a).2
     have hjT:j∈T.1:=(τ.symm b).2
     have hij:i ≠ j:=fun h ↦ hab (τ.symm.injective (q6 h))
     have he_mem:s(i,j)∈E_reg:=hT_props.2.2 i hiT j hjT hij
     let e:{ e // e∈E_reg }:=⟨s(i,j),he_mem⟩
     let H_e:SimpleGraph (Fin n) :=
       { Adj:=fun u v ↦ G.Adj u v ∧ (hcol_ex e).choose s(u,v)=some T.1
         symm:=⟨fun u v ⟨h,hc⟩ ↦ ⟨h.symm,by rwa [qo]⟩⟩
         loopless:=⟨fun u ⟨h,_⟩ ↦ h.ne rfl⟩ }
     have hHe_spec:=(hcol_ex e).choose_spec T hT (fun x hx ↦ by
       rcases qe.mp hx with rfl | rfl <;> assumption) H_e (fun _ _ ↦ Iff.rfl)
     have hHe_ij:H_e.IsUniform ε₁ (V i) (V j) ∧
         |(H_e.edgeDensity (V i) (V j):ℝ) - α_star T|<=ε₁:=by
       rcases qt.mp (hep_eq e) with ⟨h1,h2⟩ | ⟨h1,h2⟩
       · rw [h1,h2]
         exact hHe_spec
       · rw [h1,h2]
         exact ⟨hHe_spec.1.symm,by rw [SimpleGraph.edgeDensity_comm]; exact hHe_spec.2⟩
     have hcongr:∀ u∈V i,∀ v∈V j,G_T.Adj u v ↔ H_e.Adj u v:=by
       intro u hui v hvj
       constructor
       · rintro ⟨hadj,i',_,j',_,_,hui',hvj',hown⟩
         have hii':i=i':=by
           by_contra h; exact qb.mp (hV_disj i i' h) hui hui'
         have hjj':j=j':=by
           by_contra h; exact qb.mp (hV_disj j j' h) hvj hvj'
         subst hii' hjj'
         refine ⟨hadj,?_⟩
         simpa [owner,dif_pos he_mem,e] using hown
       · rintro ⟨hadj,hc⟩
         refine ⟨hadj,i,hiT,j,hjT,hij,hui,hvj,?_⟩
         simpa [owner,dif_pos he_mem,e] using hc
     change G_T.IsUniform ε₁ (V i) (V j) ∧ |(G_T.edgeDensity (V i) (V j):ℝ) - α_star T|<=ε₁
     rw [isUniform_congr_on G_T H_e hcongr,edgeDensity_congr_on G_T H_e hcongr]
     exact hHe_ij
   have hα_δ:δ<=α_star T:=(qa.mp hT).2
   have hα_1:α_star T<=1:=hbounded α_star hα_nn hα_le T
   obtain ⟨𝒬,hQ_cl,hQ_disj,hQ_card⟩ :=
     hpack q hq3 hqL n m hm_pack G_T W hW_disj hW_card (α_star T) hα_δ hα_1 hGT_unif
   refine ⟨𝒬,?_,hQ_disj,hQ_card⟩
   intro Q hQ
   obtain ⟨hQc,hQ_GT_cl,hQ_trans⟩:=hQ_cl Q hQ
   refine ⟨hQc,fun u hu v hv huv ↦ (hQ_GT_cl hu hv huv).1,?_,?_⟩
   · intro i hiT
     simpa [W] using hQ_trans (τ ⟨i,hiT⟩)
   · intro u hu v hv huv
     exact (hQ_GT_cl hu hv huv).2
 let 𝒬_of:{ T // T∈𝒯_big }->Finset (Finset (Fin n)) :=
   fun T ↦ (hQT_ex T.1 T.2).choose
 have hQof_spec:∀ T:{ T // T∈𝒯_big },
     (∀ Q∈𝒬_of T,Q.card=T.1.1.card ∧ G.IsClique (Q:Set (Fin n)) ∧
       (∀ i∈T.1.1,(Q ∩ V i).card=1) ∧
       (∀ u∈Q,∀ v∈Q,u ≠ v →
         ∃ i∈T.1.1,∃ j∈T.1.1,i ≠ j ∧ u∈V i ∧ v∈V j ∧
           owner s(i,j) s(u,v)=some T.1.1)) ∧
     (∀ Q₁∈𝒬_of T,∀ Q₂∈𝒬_of T,Q₁ ≠ Q₂->(Q₁ ∩ Q₂).card<=1) ∧
     (α_star T.1 - η)*(m:ℝ) ^ 2<=((𝒬_of T).card:ℝ) :=
   fun T ↦ (hQT_ex T.1 T.2).choose_spec
 have hcross_disj:∀ T₁ T₂:{ T // T∈𝒯_big },∀ Q₁∈𝒬_of T₁,∀ Q₂∈𝒬_of T₂,
     ∀ u v:Fin n,u ≠ v->u∈Q₁->v∈Q₁->u∈Q₂->v∈Q₂->T₁=T₂:=by
   intro T₁ T₂ Q₁ hQ₁ Q₂ hQ₂ u v huv hu₁ hv₁ hu₂ hv₂
   obtain ⟨i₁,_,j₁,_,_,hui₁,hvj₁,hown₁⟩:=(hQof_spec T₁).1 Q₁ hQ₁ |>.2.2.2 u hu₁ v hv₁ huv
   obtain ⟨i₂,_,j₂,_,_,hui₂,hvj₂,hown₂⟩:=(hQof_spec T₂).1 Q₂ hQ₂ |>.2.2.2 u hu₂ v hv₂ huv
   have hi:i₁=i₂:=by
     by_contra h; exact qb.mp (hV_disj i₁ i₂ h) hui₁ hui₂
   have hj:j₁=j₂:=by
     by_contra h; exact qb.mp (hV_disj j₁ j₂ h) hvj₁ hvj₂
   subst hi hj
   have heq:some T₁.1.1=some T₂.1.1:=hown₁.symm.trans hown₂
   exact q6 (q6 (Option.some.inj heq))
 have hQof_pairwise_disj :
     Set.PairwiseDisjoint (qc:Finset { T // T∈𝒯_big }) 𝒬_of:=by
   intro T₁ _ T₂ _ hne
   dsimp only [Function.onFun]
   rw [qb]
   intro Q hQ₁ hQ₂
   have hQcard:3<=Q.card:=by
     rw [((hQof_spec T₁).1 Q hQ₁).1]
     exact (qa.mp T₁.1.2).2.1
   obtain ⟨u,hu,v,hv,huv⟩:=Finset.one_lt_card.mp (by omega:1 < Q.card)
   exact hne (hcross_disj T₁ T₂ Q hQ₁ Q hQ₂ u v huv hu hv hu hv)
 let 𝒬_pack:Finset (Finset (Fin n)):=qc.biUnion 𝒬_of
 have hpack_clique:∀ Q∈𝒬_pack,3<=Q.card ∧ G.IsClique (Q:Set (Fin n)):=by
   intro Q hQ
   obtain ⟨T,_,hQT⟩:=qr.mp hQ
   have hs:=(hQof_spec T).1 Q hQT
   exact ⟨hs.1 ▸ (qa.mp T.1.2).2.1,hs.2.1⟩
 have hpack_edge_uniq:∀ Q₁∈𝒬_pack,∀ Q₂∈𝒬_pack,
     ∀ u v:Fin n,u ≠ v->u∈Q₁->v∈Q₁->u∈Q₂->v∈Q₂->Q₁=Q₂:=by
   intro Q₁ hQ₁ Q₂ hQ₂ u v huv hu₁ hv₁ hu₂ hv₂
   obtain ⟨T₁,_,hQT₁⟩:=qr.mp hQ₁
   obtain ⟨T₂,_,hQT₂⟩:=qr.mp hQ₂
   have hT:T₁=T₂:=hcross_disj T₁ T₂ Q₁ hQT₁ Q₂ hQT₂ u v huv hu₁ hv₁ hu₂ hv₂
   subst hT
   by_contra hne
   have hle:=(hQof_spec T₁).2.1 Q₁ hQT₁ Q₂ hQT₂ hne
   have hge:2<=(Q₁ ∩ Q₂).card:=by
     have hsub:({u,v}:Finset (Fin n)) ⊆ Q₁ ∩ Q₂:=by
       intro x hx
       simp only [qp,ro] at hx
       rcases hx with rfl | rfl <;> exact qq.mpr ⟨by assumption,by assumption⟩
     exact (card_pair huv).symm.le.trans (qi hsub)
   omega
 let E_cov:Finset (Sym2 (Fin n)) :=
   G.edgeFinset.filter (fun e ↦ ∃ Q∈𝒬_pack,∀ x∈e,x∈Q)
 let P_rem:Finset (Finset (Fin n)):=(G.edgeFinset \ E_cov).image Sym2.toFinset
 let P_out:Finset (Finset (Fin n)):=𝒬_pack ∪ P_rem
 have hP_part:G.IsCliqueEdgePartition P_out:=by
   constructor
   · intro Q hQ
     rcases qm.mp hQ with h1 | h2
     · obtain ⟨hc,hcl⟩:=hpack_clique Q h1
       exact ⟨by omega,hcl⟩
     · obtain ⟨e,he,rfl⟩:=qh.mp h2
       have hadj:e∈G.edgeSet:=qs.mp (qk.mp he).1
       induction e using Sym2.ind with
       | h a b =>
         rw [qw,card_pair (G.ne_of_adj hadj),coe_pair]
         exact ⟨le_rfl,isClique_pair.mpr (fun _ ↦ hadj)⟩
   · intro a b hab
     by_cases hcov:s(a,b)∈E_cov
     · obtain ⟨Q,hQ,hQab⟩:=(qa.mp hcov).2
       refine ⟨Q,⟨q8 _ hQ,hQab a (by simp),hQab b (by simp)⟩,?_⟩
       rintro Q' ⟨hQ'P,haQ',hbQ'⟩
       rcases qm.mp hQ'P with h1 | h2
       · exact hpack_edge_uniq Q' h1 Q hQ a b hab.ne haQ' hbQ'
           (hQab a (by simp)) (hQab b (by simp))
       · obtain ⟨e,he,rfl⟩:=qh.mp h2
         have heq:e=s(a,b):=(qx hab.ne).mp
           ⟨qd.mp haQ',qd.mp hbQ'⟩
         exact absurd (heq ▸ hcov) (qk.mp he).2
     · have hmem:s(a,b).toFinset∈P_rem :=
         qh.mpr ⟨s(a,b),qk.mpr ⟨qs.mpr hab,hcov⟩,rfl⟩
       refine ⟨s(a,b).toFinset,⟨q9 _ hmem,by simp,by simp⟩,?_⟩
       rintro Q' ⟨hQ'P,haQ',hbQ'⟩
       rcases qm.mp hQ'P with h1 | h2
       · exfalso
         exact hcov (qa.mpr ⟨qs.mpr hab,Q',h1,fun x hx ↦ by
           rcases qe.mp hx with rfl | rfl <;> assumption⟩)
       · obtain ⟨e,_,rfl⟩:=qh.mp h2
         have heq:e=s(a,b):=(qx hab.ne).mp
           ⟨qd.mp haQ',qd.mp hbQ'⟩
         rw [heq]
 have hE_cov_card:E_cov.card=∑ Q∈𝒬_pack,Q.card.choose 2:=by
   have hbi:E_cov=𝒬_pack.biUnion (fun Q ↦ G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈Q)):=by
     ext e
     simp only [E_cov,qa,qr]
     exact ⟨fun ⟨he,Q,hQ,hQe⟩ ↦ ⟨Q,hQ,he,hQe⟩,
       fun ⟨Q,hQ,he,hQe⟩ ↦ ⟨he,Q,hQ,hQe⟩⟩
   rw [hbi,Finset.card_biUnion]
   · exact sum_congr rfl fun Q hQ ↦ clique_edges_card G Q (hpack_clique Q hQ).2
   · intro Q₁ hQ₁ Q₂ hQ₂ hne
     dsimp only [Function.onFun]
     rw [qb]
     intro e he₁ he₂
     have hadj:e∈G.edgeSet:=qs.mp (qa.mp he₁).1
     induction e using Sym2.ind with
     | h u v =>
       exact hne (hpack_edge_uniq Q₁ hQ₁ Q₂ hQ₂ u v (G.ne_of_adj hadj)
         ((qa.mp he₁).2 u (by simp)) ((qa.mp he₁).2 v (by simp))
         ((qa.mp he₂).2 u (by simp)) ((qa.mp he₂).2 v (by simp)))
 have hP_card_le:(P_out.card:ℝ) ≤
     (G.edgeFinset.card:ℝ) - ∑ Q∈𝒬_pack,((Q.card.choose 2:ℝ) - 1):=by
   have h1:P_out.card<=𝒬_pack.card+P_rem.card:=rh _ _
   have h2:P_rem.card<=(G.edgeFinset \ E_cov).card:=rl
   have h3:(G.edgeFinset \ E_cov).card+E_cov.card=G.edgeFinset.card :=
     card_sdiff_add_card_eq_card (qj _ _)
   have h4:P_out.card+E_cov.card<=G.edgeFinset.card+𝒬_pack.card:=by omega
   have h4r:(P_out.card:ℝ)+(E_cov.card:ℝ)<=(G.edgeFinset.card:ℝ)+(𝒬_pack.card:ℝ):=by
     exact_mod_cast h4
   have h5:∑ Q∈𝒬_pack,((Q.card.choose 2:ℝ) - 1) =
       (E_cov.card:ℝ) - (𝒬_pack.card:ℝ):=by
     rw [sum_sub_distrib,sum_const,rg,mul_one,hE_cov_card]
     push_cast; rfl
   linarith
 have hpack_gain :
     ∑ Q∈𝒬_pack,((Q.card.choose 2:ℝ) - 1) ≥
       (∑ T∈𝒯_big,c T*α_star T)*(m:ℝ) ^ 2 - (ζ / 32)*(n:ℝ) ^ 2:=by
   rw [Finset.sum_biUnion hQof_pairwise_disj]
   have hterm:∀ T:{ T // T∈𝒯_big },
       ∑ Q∈𝒬_of T,((Q.card.choose 2:ℝ) - 1) ≥
         c T.1*(α_star T.1 - η)*(m:ℝ) ^ 2:=by
     intro T
     have heq:∑ Q∈𝒬_of T,((Q.card.choose 2:ℝ) - 1) =
         c T.1*((𝒬_of T).card:ℝ):=by
       calc ∑ Q∈𝒬_of T,((Q.card.choose 2:ℝ) - 1)
          =∑ _Q∈𝒬_of T,c T.1:=by
             refine sum_congr rfl fun Q hQ ↦ ?_
             simp [c,((hQof_spec T).1 Q hQ).1]
         _=((𝒬_of T).card:ℝ)*c T.1:=by simp
         _=c T.1*((𝒬_of T).card:ℝ):=mul_comm _ _
     rw [heq,mul_assoc]
     exact qf (hQof_spec T).2.2 (hc_nonneg T.1)
   have hsum1:∑ T:{ T // T∈𝒯_big },∑ Q∈𝒬_of T,((Q.card.choose 2:ℝ) - 1) ≥
       ∑ T∈𝒯_big,c T*(α_star T - η)*(m:ℝ) ^ 2:=by
     rw [← Finset.sum_coe_sort 𝒯_big]
     exact sum_le_sum fun T _ ↦ hterm T
   have hη_err:(∑ T∈𝒯_big,c T*η)*(m:ℝ) ^ 2<=(ζ / 32)*(n:ℝ) ^ 2:=by
     have h1:∑ T∈𝒯_big,c T*η<=(supp_α.card:ℝ)*((L:ℝ) ^ 2*η):=by
       calc ∑ T∈𝒯_big,c T*η
          <=∑ _T∈𝒯_big,((L:ℝ) ^ 2*η) :=
             sum_le_sum fun T _ ↦ qg (hc_le_L2 T) hη_pos.le
         _=(𝒯_big.card:ℝ)*((L:ℝ) ^ 2*η):=by simp
         _<=(supp_α.card:ℝ)*((L:ℝ) ^ 2*η) :=
             qg (by exact_mod_cast qi h𝒯_big_sub) (by positivity)
     calc (∑ T∈𝒯_big,c T*η)*(m:ℝ) ^ 2
        <=((supp_α.card:ℝ)*((L:ℝ) ^ 2*η))*(m:ℝ) ^ 2 :=
           qg h1 (sq_nonneg _)
       _<=(((k:ℝ) ^ 2 / 2)*((L:ℝ) ^ 2*η))*(m:ℝ) ^ 2 :=
           qg
             (qg hsupp_le_k2 (by positivity)) (sq_nonneg _)
       _=((L:ℝ) ^ 2*η / 2)*((k:ℝ)*(m:ℝ)) ^ 2:=by ring
       _<=((L:ℝ) ^ 2*η / 2)*(n:ℝ) ^ 2 :=
           qf (pow_le_pow_left₀ (by positivity) hkm_le_n_real 2)
             (by positivity)
       _=(ζ / 32)*(n:ℝ) ^ 2:=by
           simp only [η]; field_simp; ring
   have halg:∑ T∈𝒯_big,c T*(α_star T - η)*(m:ℝ) ^ 2 =
       (∑ T∈𝒯_big,c T*α_star T)*(m:ℝ) ^ 2 - (∑ T∈𝒯_big,c T*η)*(m:ℝ) ^ 2:=by
     rw [sum_mul,sum_mul,← sum_sub_distrib]
     refine sum_congr rfl fun T _ ↦ by ring
   linarith
 have h𝒬3_split:∑ Q∈𝒬3,((Q.card.choose 2:ℝ) - 1)*w Q =
     ∑ Q∈𝒬_good,((Q.card.choose 2:ℝ) - 1)*w Q +
     ∑ Q∈𝒬3 \ 𝒬_good,((Q.card.choose 2:ℝ) - 1)*w Q:=by
   rw [add_comm,Finset.sum_sdiff (qj _ _)]
 have hbad_L2:(L:ℝ) ^ 2*(E_bad.card:ℝ)<=(3*ζ / 16)*(n:ℝ) ^ 2:=by
   have h1:=qf hE_bad_card hL2_pos.le
   have h2:(L:ℝ) ^ 2*((3*ζ / (16*(L:ℝ) ^ 2))*(n:ℝ) ^ 2) =
       (3*ζ / 16)*(n:ℝ) ^ 2:=by field_simp
   linarith
 have hα_opt_m2:(∑ T:{ T // T∈𝒯 },c T*α₀ T)*(m:ℝ) ^ 2 ≤
     (∑ T:{ T // T∈𝒯 },c T*α_star T)*(m:ℝ) ^ 2 :=
   qg hα_opt (sq_nonneg _)
 have hζ_pos_n2:0<=ζ*(n:ℝ) ^ 2:=by positivity
 refine ⟨P_out,hP_part,?_⟩
 linarith
end OMA.R_Erdos81_erdos_81_R1_H2_R1
namespace OMA.Erdos81_erdos_81_R1_H2_R1_H1
open SimpleGraph Finset
lemma sum_union_le_of_nonneg {α:Type*} [DecidableEq α]
   {s₁ s₂:Finset α} {f:α->ℝ} (hf:∀ a,0<=f a) :
   ∑ a∈s₁ ∪ s₂,f a<=∑ a∈s₁,f a+∑ a∈s₂,f a:=by
 have h:=Finset.sum_union_inter (s₁:=s₁) (s₂:=s₂) (f:=f)
 have hnn:0<=∑ a∈s₁ ∩ s₂,f a:=Finset.sum_nonneg fun a _ ↦ hf a
 linarith
lemma sum_biUnion_le_of_nonneg {α β:Type*} [DecidableEq β]
   {s:Finset α} {t:α->Finset β} {f:β->ℝ} (hf:∀ b,0<=f b) :
   ∑ b∈s.biUnion t,f b<=∑ a∈s,∑ b∈t a,f b:=by
 classical
 induction s using Finset.induction_on with
 | empty => simp
 | insert a s ha ih =>
   rw [Finset.biUnion_insert,Finset.sum_insert ha]
   exact (sum_union_le_of_nonneg hf).trans (by linarith)
lemma exp_le_one_add_add_sq {x:ℝ} (hx:|x|<=1) :
   Real.exp x<=1+x+x ^ 2:=by
 have h:=Real.exp_bound hx (n:=2) (by norm_num)
 simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add,
   pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,pow_one,Nat.factorial_one,
   Nat.succ_eq_add_one,Nat.factorial_two,Nat.cast_ofNat] at h
 push_cast at h
 have h1:Real.exp x - (1+x)<=|x| ^ 2*((3:ℝ) / (2*2)) :=
   (abs_le.mp h).2
 rw [sq_abs] at h1
 nlinarith [sq_nonneg x]
lemma bernoulli_mgf_le {p t:ℝ} (hp0:0<=p) (hp1:p<=1) (ht:|t|<=1) :
   p*Real.exp (t*(1 - p))+(1 - p)*Real.exp (-t*p)<=Real.exp (t ^ 2 / 4):=by
 have h1:|t*(1 - p)|<=1:=by
   rw [abs_mul,abs_of_nonneg (show 0<=1 - p by linarith)]
   calc |t| *(1 - p)<=1*1:=mul_le_mul ht (by linarith) (by linarith) zero_le_one
     _=1:=one_mul 1
 have h2:|-t*p|<=1:=by
   rw [abs_mul,abs_neg,abs_of_nonneg hp0]
   calc |t| *p<=1*1:=mul_le_mul ht hp1 hp0 zero_le_one
     _=1:=one_mul 1
 have he1:=exp_le_one_add_add_sq h1
 have he2:=exp_le_one_add_add_sq h2
 have hcomb:p*Real.exp (t*(1 - p))+(1 - p)*Real.exp (-t*p) ≤
     1+t ^ 2*(p*(1 - p)):=by
   have ha:=qf he1 hp0
   have hb:=qf he2 (by linarith:0<=1 - p)
   linarith
 have hpq:p*(1 - p)<=1 / 4:=by nlinarith [sq_nonneg (p - 1 / 2)]
 have hle:1+t ^ 2*(p*(1 - p))<=1+t ^ 2 / 4:=by
   nlinarith [sq_nonneg t]
 exact hcomb.trans (hle.trans (by linarith [Real.add_one_le_exp (t ^ 2 / 4)]))
lemma prod_hoeffding_tail {ι κ:Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
   (w:κ->ℝ) (hw_nn:∀ c,0<=w c) (hw_sum:∑ c:κ,w c=1)
   (c₀:κ) (S:Finset ι) (t Δ:ℝ) (ht:0<=t) (ht1:t<=1) (_hΔ:0<=Δ) :
   ∑ ω∈(qc:Finset (ι->κ)).filter
       (fun ω ↦ Δ<=|((S.filter (fun e ↦ ω e=c₀)).card:ℝ) - (S.card:ℝ)*w c₀|),
       (∏ e:ι,w (ω e)) ≤
     2*Real.exp (-t*Δ+(S.card:ℝ)*(t ^ 2 / 4)):=by
 classical
 let p:ℝ:=w c₀
 have hp0:0<=p:=hw_nn c₀
 have hp1:p<=1:=by
   calc w c₀<=∑ c:κ,w c:=single_le_sum (fun c _ ↦ hw_nn c) (mem_univ c₀)
     _=1:=hw_sum
 have hmgf:∀ lam:ℝ,|lam|<=1 →
     ∑ ω:ι->κ,(∏ e:ι,w (ω e)) *
         Real.exp (lam*(((S.filter (fun e ↦ ω e=c₀)).card:ℝ) - (S.card:ℝ)*p)) ≤
       Real.exp ((S.card:ℝ)*(lam ^ 2 / 4)):=by
   intro lam hlam
   let g:ι->κ->ℝ:=fun e c ↦
     if e∈S then (if c=c₀ then Real.exp (lam*(1 - p)) else Real.exp (-lam*p)) else 1
   have hprod_eq:∀ ω:ι->κ,
       Real.exp (lam*(((S.filter (fun e ↦ ω e=c₀)).card:ℝ) - (S.card:ℝ)*p)) =
         ∏ e:ι,g e (ω e):=by
     intro ω
     have h1:∏ e:ι,g e (ω e) =
         ∏ e∈S,(if ω e=c₀ then Real.exp (lam*(1 - p)) else Real.exp (-lam*p)):=by
       calc ∏ e:ι,g e (ω e)
          =∏ e∈S,g e (ω e) :=
             (Finset.prod_subset (subset_univ S) fun e _ he ↦ by simp [g,he]).symm
         _=∏ e∈S,(if ω e=c₀ then Real.exp (lam*(1 - p)) else Real.exp (-lam*p)) :=
             Finset.prod_congr rfl fun e he ↦ by simp [g,he]
     rw [h1]
     have h2:∏ e∈S,(if ω e=c₀ then Real.exp (lam*(1 - p)) else Real.exp (-lam*p)) =
         ∏ e∈S,Real.exp (if ω e=c₀ then lam*(1 - p) else -lam*p):=by
       refine Finset.prod_congr rfl fun e _ ↦ by split_ifs <;> rfl
     rw [h2,← Real.exp_sum]
     congr 1
     have hsum:∑ e∈S,(if ω e=c₀ then lam*(1 - p) else -lam*p) =
         ∑ e∈S,((if ω e=c₀ then lam else 0) - lam*p):=by
       refine Finset.sum_congr rfl fun e _ ↦ ?_
       split_ifs <;> ring
     rw [hsum,Finset.sum_sub_distrib,q0,rg,
       ← ra,q0,rg]
     ring
   have hfactor:∑ ω:ι->κ,(∏ e:ι,w (ω e)) *
         Real.exp (lam*(((S.filter (fun e ↦ ω e=c₀)).card:ℝ) - (S.card:ℝ)*p)) =
       ∏ e:ι,∑ c:κ,w c*g e c:=by
     have h1:∀ ω:ι->κ,
         (∏ e:ι,w (ω e)) *
           Real.exp (lam*(((S.filter (fun e ↦ ω e=c₀)).card:ℝ) - (S.card:ℝ)*p)) =
           ∏ e:ι,(w (ω e)*g e (ω e)):=by
       intro ω; rw [hprod_eq ω,Finset.prod_mul_distrib]
     simp_rw [h1]
     exact (Fintype.prod_sum (fun e c ↦ w c*g e c)).symm
   rw [hfactor]
   have hterm_out:∀ e:ι,e ∉ S->∑ c:κ,w c*g e c=1:=by
     intro e he
     simp [g,he,hw_sum]
   have hterm_in:∀ e:ι,e∈S →
       ∑ c:κ,w c*g e c<=Real.exp (lam ^ 2 / 4):=by
     intro e he
     have hsplit:∑ c:κ,w c*g e c =
         p*Real.exp (lam*(1 - p))+(1 - p)*Real.exp (-lam*p):=by
       have h1:∑ c:κ,w c*g e c =
           w c₀*Real.exp (lam*(1 - p)) +
           ∑ c∈qc.erase c₀,w c*Real.exp (-lam*p):=by
         rw [← Finset.add_sum_erase _ _ (mem_univ c₀)]
         congr 1
         · simp [g,he]
         · refine Finset.sum_congr rfl fun c hc ↦ ?_
           simp [g,he,(ql.mp hc).1]
       have h2:∑ c∈qc.erase c₀,w c=1 - p:=by
         have:=Finset.add_sum_erase (qc:Finset κ) w (mem_univ c₀)
         linarith
       rw [h1,← Finset.sum_mul,h2]
     rw [hsplit]
     exact bernoulli_mgf_le hp0 hp1 hlam
   have hprod_S:∏ e:ι,∑ c:κ,w c*g e c=∏ e∈S,∑ c:κ,w c*g e c:=by
     symm
     refine Finset.prod_subset (subset_univ S) fun e _ he ↦ hterm_out e he
   rw [hprod_S]
   calc ∏ e∈S,∑ c:κ,w c*g e c
      <=∏ _e∈S,Real.exp (lam ^ 2 / 4):=by
         refine Finset.prod_le_prod (fun e _ ↦ Finset.sum_nonneg fun c _ ↦ ?_) hterm_in
         exact mul_nonneg (hw_nn c) (by simp only [g]; split_ifs <;> positivity)
     _=Real.exp (lam ^ 2 / 4) ^ S.card:=by simp
     _=Real.exp ((S.card:ℝ)*(lam ^ 2 / 4)):=by
         rw [← Real.exp_nat_mul]
 have hP_nn:∀ ω:ι->κ,0<=∏ e:ι,w (ω e) :=
   fun ω ↦ Finset.prod_nonneg fun e _ ↦ hw_nn (ω e)
 have hupper :
     ∑ ω∈(qc:Finset (ι->κ)).filter
         (fun ω ↦ Δ<=((S.filter (fun e ↦ ω e=c₀)).card:ℝ) - (S.card:ℝ)*p),
         (∏ e:ι,w (ω e)) ≤
       Real.exp (-t*Δ+(S.card:ℝ)*(t ^ 2 / 4)):=by
   have h1:Real.exp (t*Δ) *
       ∑ ω∈(qc:Finset (ι->κ)).filter
           (fun ω ↦ Δ<=((S.filter (fun e ↦ ω e=c₀)).card:ℝ) - (S.card:ℝ)*p),
           (∏ e:ι,w (ω e)) ≤
       Real.exp ((S.card:ℝ)*(t ^ 2 / 4)):=by
     rw [Finset.mul_sum]
     calc ∑ ω∈(qc:Finset (ι->κ)).filter
             (fun ω ↦ Δ<=((S.filter (fun e ↦ ω e=c₀)).card:ℝ) - (S.card:ℝ)*p),
             Real.exp (t*Δ)*(∏ e:ι,w (ω e))
        <=∑ ω∈(qc:Finset (ι->κ)).filter
             (fun ω ↦ Δ<=((S.filter (fun e ↦ ω e=c₀)).card:ℝ) - (S.card:ℝ)*p),
             (∏ e:ι,w (ω e)) *
               Real.exp (t*(((S.filter (fun e ↦ ω e=c₀)).card:ℝ) - (S.card:ℝ)*p)):=by
           refine Finset.sum_le_sum fun ω hω ↦ ?_
           rw [mul_comm (Real.exp (t*Δ))]
           refine qf ?_ (hP_nn ω)
           exact Real.exp_le_exp.mpr (qf (qa.mp hω).2 ht)
       _<=∑ ω:ι->κ,(∏ e:ι,w (ω e)) *
             Real.exp (t*(((S.filter (fun e ↦ ω e=c₀)).card:ℝ) - (S.card:ℝ)*p)) :=
           Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _)
             (fun ω _ _ ↦ mul_nonneg (hP_nn ω) (Real.exp_pos _).le)
       _<=Real.exp ((S.card:ℝ)*(t ^ 2 / 4)):=hmgf t (by rw [abs_of_nonneg ht]; exact ht1)
   have hpos:=Real.exp_pos (t*Δ)
   calc _<=Real.exp ((S.card:ℝ)*(t ^ 2 / 4)) / Real.exp (t*Δ) :=
         (le_div_iff₀' hpos).mpr h1
     _=Real.exp (-t*Δ+(S.card:ℝ)*(t ^ 2 / 4)):=by
         rw [← Real.exp_sub]; congr 1; ring
 have hlower :
     ∑ ω∈(qc:Finset (ι->κ)).filter
         (fun ω ↦ Δ<=(S.card:ℝ)*p - ((S.filter (fun e ↦ ω e=c₀)).card:ℝ)),
         (∏ e:ι,w (ω e)) ≤
       Real.exp (-t*Δ+(S.card:ℝ)*(t ^ 2 / 4)):=by
   have h1:Real.exp (t*Δ) *
       ∑ ω∈(qc:Finset (ι->κ)).filter
           (fun ω ↦ Δ<=(S.card:ℝ)*p - ((S.filter (fun e ↦ ω e=c₀)).card:ℝ)),
           (∏ e:ι,w (ω e)) ≤
       Real.exp ((S.card:ℝ)*((-t) ^ 2 / 4)):=by
     rw [Finset.mul_sum]
     calc ∑ ω∈(qc:Finset (ι->κ)).filter
             (fun ω ↦ Δ<=(S.card:ℝ)*p - ((S.filter (fun e ↦ ω e=c₀)).card:ℝ)),
             Real.exp (t*Δ)*(∏ e:ι,w (ω e))
        <=∑ ω∈(qc:Finset (ι->κ)).filter
             (fun ω ↦ Δ<=(S.card:ℝ)*p - ((S.filter (fun e ↦ ω e=c₀)).card:ℝ)),
             (∏ e:ι,w (ω e)) *
               Real.exp ((-t)*(((S.filter (fun e ↦ ω e=c₀)).card:ℝ) - (S.card:ℝ)*p)):=by
           refine Finset.sum_le_sum fun ω hω ↦ ?_
           rw [mul_comm (Real.exp (t*Δ))]
           refine qf ?_ (hP_nn ω)
           apply Real.exp_le_exp.mpr
           have hle:Δ<=(S.card:ℝ)*p - ((S.filter (fun e ↦ ω e=c₀)).card:ℝ) :=
             (qa.mp hω).2
           nlinarith
       _<=∑ ω:ι->κ,(∏ e:ι,w (ω e)) *
             Real.exp ((-t)*(((S.filter (fun e ↦ ω e=c₀)).card:ℝ) - (S.card:ℝ)*p)) :=
           Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _)
             (fun ω _ _ ↦ mul_nonneg (hP_nn ω) (Real.exp_pos _).le)
       _<=Real.exp ((S.card:ℝ)*((-t) ^ 2 / 4)) :=
           hmgf (-t) (by rw [abs_neg,abs_of_nonneg ht]; exact ht1)
   have hpos:=Real.exp_pos (t*Δ)
   have hsq:(-t) ^ 2=t ^ 2:=neg_sq t
   rw [hsq] at h1
   calc _<=Real.exp ((S.card:ℝ)*(t ^ 2 / 4)) / Real.exp (t*Δ) :=
         (le_div_iff₀' hpos).mpr h1
     _=Real.exp (-t*Δ+(S.card:ℝ)*(t ^ 2 / 4)):=by
         rw [← Real.exp_sub]; congr 1; ring
 have hsub :
     (qc:Finset (ι->κ)).filter
         (fun ω ↦ Δ<=|((S.filter (fun e ↦ ω e=c₀)).card:ℝ) - (S.card:ℝ)*p|) ⊆
       (qc:Finset (ι->κ)).filter
         (fun ω ↦ Δ<=((S.filter (fun e ↦ ω e=c₀)).card:ℝ) - (S.card:ℝ)*p) ∪
       (qc:Finset (ι->κ)).filter
         (fun ω ↦ Δ<=(S.card:ℝ)*p - ((S.filter (fun e ↦ ω e=c₀)).card:ℝ)):=by
   intro ω hω
   have hge:=(qa.mp hω).2
   rcases le_abs.mp hge with h | h
   · exact q8 _ (qa.mpr ⟨mem_univ _,h⟩)
   · exact q9 _ (qa.mpr ⟨mem_univ _,by linarith⟩)
 calc ∑ ω∈(qc:Finset (ι->κ)).filter
         (fun ω ↦ Δ<=|((S.filter (fun e ↦ ω e=c₀)).card:ℝ) - (S.card:ℝ)*p|),
         (∏ e:ι,w (ω e))
    <=∑ ω∈(qc:Finset (ι->κ)).filter
           (fun ω ↦ Δ<=((S.filter (fun e ↦ ω e=c₀)).card:ℝ) - (S.card:ℝ)*p) ∪
         (qc:Finset (ι->κ)).filter
           (fun ω ↦ Δ<=(S.card:ℝ)*p - ((S.filter (fun e ↦ ω e=c₀)).card:ℝ)),
         (∏ e:ι,w (ω e)) :=
       Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ω _ _ ↦ hP_nn ω)
   _<=∑ ω∈(qc:Finset (ι->κ)).filter
           (fun ω ↦ Δ<=((S.filter (fun e ↦ ω e=c₀)).card:ℝ) - (S.card:ℝ)*p),
           (∏ e:ι,w (ω e)) +
       ∑ ω∈(qc:Finset (ι->κ)).filter
           (fun ω ↦ Δ<=(S.card:ℝ)*p - ((S.filter (fun e ↦ ω e=c₀)).card:ℝ)),
           (∏ e:ι,w (ω e)) :=
       sum_union_le_of_nonneg hP_nn
   _<=Real.exp (-t*Δ+(S.card:ℝ)*(t ^ 2 / 4)) +
       Real.exp (-t*Δ+(S.card:ℝ)*(t ^ 2 / 4)):=add_le_add hupper hlower
   _=2*Real.exp (-t*Δ+(S.card:ℝ)*(t ^ 2 / 4)):=by ring
theorem main_aux:OMA.R_Erdos81_erdos_81_R1_H2_R1.H1:=by
 intro ε₁ hε₁ δ hδ
 classical
 by_cases hε₁_ge:1<=ε₁
 · refine ⟨1,zero_lt_one,1,fun n m _ G _ A B _ _ _ _ r α hα_δ hα_sum ↦ ?_⟩
   refine ⟨fun _ ↦ none,fun s H _ hH ↦ ?_⟩
   refine ⟨H.isUniform_one.mono hε₁_ge,?_⟩
   have hH_empty:H.interedges A B=∅:=by
     rw [eq_empty_iff_forall_notMem]
     intro ⟨u,v⟩ hp
     have hadj:H.Adj u v:=((q7 H).mp hp).2.2
     have hnone:=((hH u v).mp hadj).2
     simp at hnone
   have hH_dens:(H.edgeDensity A B:ℝ)=0:=by
     have hint:Rel.interedges H.Adj A B=∅:=hH_empty
     simp [SimpleGraph.edgeDensity,Rel.edgeDensity,hint]
   have hα_nn:0<=α s:=hδ.le.trans (hα_δ s)
   have hα_le1:α s<=1:=by
     have hd1:(G.edgeDensity A B:ℝ)<=1:=by
       exact_mod_cast SimpleGraph.edgeDensity_le_one G A B
     calc α s<=∑ s':Fin r,α s' :=
           single_le_sum (fun s' _ ↦ hδ.le.trans (hα_δ s')) (mem_univ s)
       _<=(G.edgeDensity A B:ℝ):=hα_sum
       _<=1:=hd1
   rw [hH_dens,zero_sub,abs_neg,abs_of_nonneg hα_nn]
   exact hα_le1.trans hε₁_ge
 push Not at hε₁_ge
 let ε:ℝ:=ε₁ / 4
 have hε_pos:0 < ε:=by positivity
 let t_dev:ℝ:=ε₁ / 4
 let lam:ℝ:=2*t_dev
 have hlam_nn:0<=lam:=by positivity
 have hlam_le1:lam<=1:=by simp only [lam,t_dev]; linarith
 let c₀:ℝ:=t_dev ^ 2*ε₁ ^ 2
 have hc₀_pos:0 < c₀:=by positivity
 let m₀:ℕ:=max 1 (max (Nat.ceil (3 / c₀)) (Nat.ceil (2 / δ)))
 refine ⟨ε,hε_pos,m₀,fun n m hm G _ A B hdisj hA hB hunif r α hα_δ hα_sum ↦ ?_⟩
 by_cases hr0:r=0
 · subst hr0
   exact ⟨fun _ ↦ none,fun s ↦ Fin.elim0 s⟩
 have hr_pos:0 < r:=Nat.pos_of_ne_zero hr0
 have hm_one:1<=m:=le_trans (le_max_left _ _) hm
 have hm_pos:(0:ℝ) < (m:ℝ):=by exact_mod_cast (show 0 < m by omega)
 let d:ℝ:=(G.edgeDensity A B:ℝ)
 have hd_ge_δ:δ<=d:=by
   let s0:Fin r:=⟨0,hr_pos⟩
   calc δ<=α s0:=hα_δ s0
     _<=∑ s:Fin r,α s:=single_le_sum (fun s _ ↦ hδ.le.trans (hα_δ s)) (mem_univ s0)
     _<=d:=hα_sum
 have hd_pos:0 < d:=ri hδ hd_ge_δ
 have hd_le1:d<=1:=by
   change (G.edgeDensity A B:ℝ)<=1
   exact_mod_cast SimpleGraph.edgeDensity_le_one G A B
 have hr_le:(r:ℝ)<=1 / δ:=by
   have h1:(r:ℝ)*δ<=d:=by
     calc (r:ℝ)*δ=∑ _s:Fin r,δ:=by simp
       _<=∑ s:Fin r,α s:=sum_le_sum fun s _ ↦ hα_δ s
       _<=d:=hα_sum
   exact (le_div_iff₀ hδ).mpr (h1.trans hd_le1)
 let w:Option (Fin r)->ℝ:=fun c ↦
   match c with
   | some s => α s / d
   | none => 1 - (∑ s:Fin r,α s) / d
 have hw_nn:∀ c:Option (Fin r),0<=w c:=by
   intro c
   cases c with
   | none =>
     simp only [w]
     have:(∑ s:Fin r,α s) / d<=1:=(div_le_one hd_pos).mpr hα_sum
     linarith
   | some s =>
     simp only [w]
     exact div_nonneg (hδ.le.trans (hα_δ s)) hd_pos.le
 have hw_sum:∑ c:Option (Fin r),w c=1:=by
   rw [Fintype.sum_option]
   simp only [w,← Finset.sum_div]
   ring
 let E:Finset (Sym2 (Fin n)):=(G.interedges A B).image (fun p ↦ s(p.1,p.2))
 have hpair_inj:∀ A' ⊆ A,∀ B' ⊆ B,
     Set.InjOn (fun p:Fin n × Fin n ↦ s(p.1,p.2)) (G.interedges A' B':Set (Fin n × Fin n)):=by
   intro A' hA' B' hB' p₁ hp₁ p₂ hp₂ heq
   have hp₁':=(q7 G).mp (mem_coe.mp hp₁)
   have hp₂':=(q7 G).mp (mem_coe.mp hp₂)
   rcases qt.mp heq with ⟨h1,h2⟩ | ⟨h1,h2⟩
   · exact Prod.ext h1 h2
   · exfalso
     exact qb.mp hdisj (hA' hp₁'.1) (h1 ▸ hB' hp₂'.2.1)
 let S_of:Finset (Fin n)->Finset (Fin n)->Finset { e // e∈E }:=fun A' B' ↦
   qc.filter (fun e ↦ e.1∈(G.interedges A' B').image (fun p ↦ s(p.1,p.2)))
 have hS_card:∀ A' ⊆ A,∀ B' ⊆ B,(S_of A' B').card=(G.interedges A' B').card:=by
   intro A' hA' B' hB'
   have hsub:(G.interedges A' B').image (fun p ↦ s(p.1,p.2)) ⊆ E :=
     image_subset_image (Rel.interedges_mono hA' hB')
   have h1:(S_of A' B').card=((G.interedges A' B').image (fun p ↦ s(p.1,p.2))).card:=by
     refine qz (fun e _ ↦ e.1) ?_ ?_ ?_
     · intro e he; exact (qa.mp he).2
     · intro e₁ _ e₂ _ h; exact q6 h
     · intro f hf; exact ⟨⟨f,hsub hf⟩,qa.mpr ⟨mem_univ _,hf⟩,rfl⟩
   rw [h1,Finset.card_image_of_injOn (hpair_inj A' hA' B' hB')]
 let bigA:Finset (Finset (Fin n)):=A.powerset.filter (fun A' ↦ (m:ℝ)*ε₁<=(A'.card:ℝ))
 let bigB:Finset (Finset (Fin n)):=B.powerset.filter (fun B' ↦ (m:ℝ)*ε₁<=(B'.card:ℝ))
 let badEv:Fin r->Finset (Fin n)->Finset (Fin n)->Finset ({ e // e∈E }->Option (Fin r)) :=
   fun s A' B' ↦
     qc.filter (fun ω ↦
       t_dev*(A'.card:ℝ)*(B'.card:ℝ) ≤
         |(((S_of A' B').filter (fun e ↦ ω e=some s)).card:ℝ) -
           ((S_of A' B').card:ℝ)*w (some s)|)
 let Ω_bad:Finset ({ e // e∈E }->Option (Fin r)) :=
   (qc:Finset (Fin r)).biUnion (fun s ↦
     (bigA ×ˢ bigB).biUnion (fun AB ↦ badEv s AB.1 AB.2))
 have hP_nn:∀ ω:{ e // e∈E }->Option (Fin r),0<=∏ e:{ e // e∈E },w (ω e) :=
   fun ω ↦ Finset.prod_nonneg fun e _ ↦ hw_nn (ω e)
 have hP_total:∑ ω:{ e // e∈E }->Option (Fin r),(∏ e:{ e // e∈E },w (ω e))=1:=by
   rw [← Fintype.prod_sum (fun (_:{ e // e∈E }) c ↦ w c)]
   simp [hw_sum]
 have hbad_single:∀ s:Fin r,∀ A'∈bigA,∀ B'∈bigB,
     ∑ ω∈badEv s A' B',(∏ e:{ e // e∈E },w (ω e)) ≤
       2*Real.exp (-c₀*(m:ℝ) ^ 2):=by
   intro s A' hA' B' hB'
   have hA'_sub:A' ⊆ A:=mem_powerset.mp (qa.mp hA').1
   have hB'_sub:B' ⊆ B:=mem_powerset.mp (qa.mp hB').1
   have hA'_sz:(m:ℝ)*ε₁<=(A'.card:ℝ):=(qa.mp hA').2
   have hB'_sz:(m:ℝ)*ε₁<=(B'.card:ℝ):=(qa.mp hB').2
   have hΔ_nn:0<=t_dev*(A'.card:ℝ)*(B'.card:ℝ):=by positivity
   have htail:=prod_hoeffding_tail w hw_nn hw_sum (some s) (S_of A' B')
     lam (t_dev*(A'.card:ℝ)*(B'.card:ℝ)) hlam_nn hlam_le1 hΔ_nn
   have hS_le:((S_of A' B').card:ℝ)<=(A'.card:ℝ)*(B'.card:ℝ):=by
     rw [hS_card A' hA'_sub B' hB'_sub]
     exact_mod_cast Rel.card_interedges_le_mul G.Adj A' B'
   have hexp_le:-lam*(t_dev*(A'.card:ℝ)*(B'.card:ℝ)) +
       ((S_of A' B').card:ℝ)*(lam ^ 2 / 4)<= -c₀*(m:ℝ) ^ 2:=by
     have h1:((S_of A' B').card:ℝ)*(lam ^ 2 / 4) ≤
         (A'.card:ℝ)*(B'.card:ℝ)*(lam ^ 2 / 4) :=
       qg hS_le (by positivity)
     have h2:-lam*(t_dev*(A'.card:ℝ)*(B'.card:ℝ)) +
         (A'.card:ℝ)*(B'.card:ℝ)*(lam ^ 2 / 4) =
         -(t_dev ^ 2)*((A'.card:ℝ)*(B'.card:ℝ)):=by
       simp only [lam]; ring
     have h3:(m:ℝ) ^ 2*ε₁ ^ 2<=(A'.card:ℝ)*(B'.card:ℝ):=by
       have:=mul_le_mul hA'_sz hB'_sz (by positivity) (by positivity)
       linarith
     have h4:c₀*(m:ℝ) ^ 2<=t_dev ^ 2*((A'.card:ℝ)*(B'.card:ℝ)):=by
       have:=qf h3 (sq_nonneg t_dev)
       simp only [c₀]; linarith
     linarith
   exact htail.trans (qf (Real.exp_le_exp.mpr hexp_le) (by norm_num))
 have hbad_lt_one:∑ ω∈Ω_bad,(∏ e:{ e // e∈E },w (ω e)) < 1:=by
   have hstep1:∑ ω∈Ω_bad,(∏ e:{ e // e∈E },w (ω e)) ≤
       (r:ℝ)*((bigA.card:ℝ)*(bigB.card:ℝ))*(2*Real.exp (-c₀*(m:ℝ) ^ 2)):=by
     calc ∑ ω∈Ω_bad,(∏ e:{ e // e∈E },w (ω e))
        <=∑ s:Fin r,∑ ω∈(bigA ×ˢ bigB).biUnion (fun AB ↦ badEv s AB.1 AB.2),
             (∏ e:{ e // e∈E },w (ω e)) :=
           sum_biUnion_le_of_nonneg hP_nn
       _<=∑ s:Fin r,∑ AB∈bigA ×ˢ bigB,∑ ω∈badEv s AB.1 AB.2,
             (∏ e:{ e // e∈E },w (ω e)) :=
           Finset.sum_le_sum fun s _ ↦ sum_biUnion_le_of_nonneg hP_nn
       _<=∑ _s:Fin r,∑ _AB∈bigA ×ˢ bigB,(2*Real.exp (-c₀*(m:ℝ) ^ 2)):=by
           refine Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun AB hAB ↦ ?_
           exact hbad_single s AB.1 (mem_product.mp hAB).1 AB.2 (mem_product.mp hAB).2
       _=(r:ℝ)*((bigA.card:ℝ)*(bigB.card:ℝ))*(2*Real.exp (-c₀*(m:ℝ) ^ 2)):=by
           simp [card_product,mul_assoc]
   have hbigA_le:(bigA.card:ℝ)<=(2:ℝ) ^ m:=by
     have h1:bigA.card<=2 ^ m :=
       (qi (qj _ _)).trans (by rw [card_powerset,hA])
     exact_mod_cast h1
   have hbigB_le:(bigB.card:ℝ)<=(2:ℝ) ^ m:=by
     have h1:bigB.card<=2 ^ m :=
       (qi (qj _ _)).trans (by rw [card_powerset,hB])
     exact_mod_cast h1
   have h4m_le:(2:ℝ) ^ m*(2:ℝ) ^ m<=Real.exp (2*(m:ℝ)):=by
     have h2e:(2:ℝ)<=Real.exp 1:=by linarith [Real.add_one_le_exp (1:ℝ)]
     have h4e:(4:ℝ)<=Real.exp 2:=by
       have hsq:(2:ℝ) ^ 2<=(Real.exp 1) ^ 2:=pow_le_pow_left₀ zero_le_two h2e 2
       rw [← Real.exp_nat_mul] at hsq
       norm_num at hsq
       exact hsq
     have hpow:(4:ℝ) ^ m<=(Real.exp 2) ^ m:=pow_le_pow_left₀ (by norm_num) h4e m
     rw [← Real.exp_nat_mul] at hpow
     have hlhs:(2:ℝ) ^ m*(2:ℝ) ^ m=(4:ℝ) ^ m:=by
       rw [← mul_pow]; norm_num
     rw [hlhs]
     simpa [mul_comm] using hpow
   have hm_c0:3 / c₀<=(m:ℝ):=by
     have h1:Nat.ceil (3 / c₀)<=m :=
       le_trans (le_trans (le_max_left _ _) (re _ _)) hm
     exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
   have hm_δ:2 / δ<=(m:ℝ):=by
     have h1:Nat.ceil (2 / δ)<=m :=
       le_trans (le_trans (re _ _) (re _ _)) hm
     exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
   have hexp_comb:2*(m:ℝ)+(-c₀*(m:ℝ) ^ 2)<= -(m:ℝ):=by
     have h1:3<=c₀*(m:ℝ):=by
       have:=(div_le_iff₀ hc₀_pos).mp hm_c0
       linarith
     nlinarith
   have hlt_exp:2 / δ < Real.exp (m:ℝ):=by
     linarith [Real.add_one_le_exp (m:ℝ)]
   calc ∑ ω∈Ω_bad,(∏ e:{ e // e∈E },w (ω e))
      <=(r:ℝ)*((bigA.card:ℝ)*(bigB.card:ℝ))*(2*Real.exp (-c₀*(m:ℝ) ^ 2)) :=
         hstep1
     _<=(1 / δ)*((2:ℝ) ^ m*(2:ℝ) ^ m)*(2*Real.exp (-c₀*(m:ℝ) ^ 2)):=by
         refine qg
           (mul_le_mul hr_le (mul_le_mul hbigA_le hbigB_le (by positivity) (by positivity))
             (by positivity) (by positivity)) (by positivity)
     _<=(1 / δ)*Real.exp (2*(m:ℝ))*(2*Real.exp (-c₀*(m:ℝ) ^ 2)):=by
         refine qg
           (qf h4m_le (by positivity)) (by positivity)
     _=(2 / δ)*Real.exp (2*(m:ℝ)+(-c₀*(m:ℝ) ^ 2)):=by
         rw [Real.exp_add]; ring
     _<=(2 / δ)*Real.exp (-(m:ℝ)) :=
         qf (Real.exp_le_exp.mpr hexp_comb) (by positivity)
     _=(2 / δ) / Real.exp (m:ℝ):=by rw [Real.exp_neg]; ring
     _ < 1:=(div_lt_one (Real.exp_pos _)).mpr hlt_exp
 have hex_good:∃ ω₀:{ e // e∈E }->Option (Fin r),ω₀ ∉ Ω_bad:=by
   by_contra hall
   push Not at hall
   have hEq:Ω_bad=qc:=eq_univ_of_forall hall
   rw [hEq,hP_total] at hbad_lt_one
   linarith
 obtain ⟨ω₀,hω₀_good⟩:=hex_good
 let col:Sym2 (Fin n)->Option (Fin r):=fun e ↦ if he:e∈E then ω₀ ⟨e,he⟩ else none
 refine ⟨col,fun s H _ hH ↦ ?_⟩
 have hdev:∀ A'∈bigA,∀ B'∈bigB,
     |(H.edgeDensity A' B':ℝ) - (G.edgeDensity A' B':ℝ)*(α s / d)| < t_dev:=by
   intro A' hA' B' hB'
   have hA'_sub:A' ⊆ A:=mem_powerset.mp (qa.mp hA').1
   have hB'_sub:B' ⊆ B:=mem_powerset.mp (qa.mp hB').1
   have hA'_pos:(0:ℝ) < (A'.card:ℝ):=ri (by positivity) (qa.mp hA').2
   have hB'_pos:(0:ℝ) < (B'.card:ℝ):=ri (by positivity) (qa.mp hB').2
   have hnot:ω₀ ∉ badEv s A' B':=by
     intro hmem
     exact hω₀_good (qr.mpr ⟨s,mem_univ s,
       qr.mpr ⟨(A',B'),mem_product.mpr ⟨hA',hB'⟩,hmem⟩⟩)
   have hlt:|(((S_of A' B').filter (fun e ↦ ω₀ e=some s)).card:ℝ) -
       ((S_of A' B').card:ℝ)*(α s / d)| < t_dev*(A'.card:ℝ)*(B'.card:ℝ):=by
     simp only [badEv,qa,mem_univ,true_and,not_le,w] at hnot
     exact hnot
   have hH_card:(H.interedges A' B').card=((S_of A' B').filter (fun e ↦ ω₀ e=some s)).card:=by
     have hsubE:(G.interedges A' B').image (fun p ↦ s(p.1,p.2)) ⊆ E :=
       image_subset_image (Rel.interedges_mono hA'_sub hB'_sub)
     refine qz
       (fun p hp ↦ ⟨s(p.1,p.2),hsubE (rm _ (by
         have hp':=(q7 H).mp hp
         exact (q7 G).mpr ⟨hp'.1,hp'.2.1,((hH p.1 p.2).mp hp'.2.2).1⟩))⟩)
       ?_ ?_ ?_
     · intro p hp
       have hp':=(q7 H).mp hp
       have hG:=((hH p.1 p.2).mp hp'.2.2).1
       have hc:=((hH p.1 p.2).mp hp'.2.2).2
       have hmem_im:s(p.1,p.2)∈(G.interedges A' B').image (fun q ↦ s(q.1,q.2)) :=
         rm _ ((q7 G).mpr ⟨hp'.1,hp'.2.1,hG⟩)
       refine qa.mpr ⟨qa.mpr ⟨mem_univ _,hmem_im⟩,?_⟩
       simpa [col,dif_pos (hsubE hmem_im)] using hc
     · intro p₁ hp₁ p₂ hp₂ heq
       have hp₁':=(q7 H).mp hp₁
       have hp₂':=(q7 H).mp hp₂
       have hp₁G:=(q7 G).mpr
         ⟨hp₁'.1,hp₁'.2.1,((hH p₁.1 p₁.2).mp hp₁'.2.2).1⟩
       have hp₂G:=(q7 G).mpr
         ⟨hp₂'.1,hp₂'.2.1,((hH p₂.1 p₂.2).mp hp₂'.2.2).1⟩
       exact hpair_inj A' hA'_sub B' hB'_sub hp₁G hp₂G (congrArg Subtype.val heq)
     · intro e he
       obtain ⟨heS,hωe⟩:=qa.mp he
       obtain ⟨p,hpG,hp_eq⟩:=qh.mp (qa.mp heS).2
       have hp':=(q7 G).mp hpG
       have hc:col s(p.1,p.2)=some s:=by
         simp only [col,dif_pos (hp_eq ▸ e.2)]
         convert hωe using 2
         exact q6 hp_eq
       refine ⟨p,(q7 H).mpr
         ⟨hp'.1,hp'.2.1,(hH p.1 p.2).mpr ⟨hp'.2.2,hc⟩⟩,q6 hp_eq⟩
   rw [← hH_card,hS_card A' hA'_sub B' hB'_sub] at hlt
   have hAB_pos:(0:ℝ) < (A'.card:ℝ)*(B'.card:ℝ):=mul_pos hA'_pos hB'_pos
   have hdiv:=(div_lt_iff₀ hAB_pos).mpr (by simpa [mul_assoc] using hlt)
   have hrew:|(H.edgeDensity A' B':ℝ) - (G.edgeDensity A' B':ℝ)*(α s / d)| =
       |((H.interedges A' B').card:ℝ) - ((G.interedges A' B').card:ℝ)*(α s / d)| /
         ((A'.card:ℝ)*(B'.card:ℝ)):=by
     rw [← abs_of_pos hAB_pos,← abs_div]
     congr 1
     simp only [SimpleGraph.edgeDensity,Rel.edgeDensity,SimpleGraph.interedges]
     push_cast
     ring
   rwa [hrew]
 have hA_big:A∈bigA:=qa.mpr ⟨mem_powerset.mpr Subset.rfl,by rw [hA]; nlinarith⟩
 have hB_big:B∈bigB:=qa.mpr ⟨mem_powerset.mpr Subset.rfl,by rw [hB]; nlinarith⟩
 have hbase:|(H.edgeDensity A B:ℝ) - α s| < t_dev:=by
   have h1:=hdev A hA_big B hB_big
   have hmul:(G.edgeDensity A B:ℝ)*(α s / d)=α s:=by
     change d*(α s / d)=α s
     exact mul_div_cancel₀ (α s) hd_pos.ne'
   rwa [hmul] at h1
 refine ⟨?_,hbase.le.trans (by simp only [t_dev]; linarith)⟩
 intro A' hA' B' hB' hA'_sz hB'_sz
 have hA'_big:A'∈bigA:=qa.mpr ⟨mem_powerset.mpr hA',by rwa [← hA]⟩
 have hB'_big:B'∈bigB:=qa.mpr ⟨mem_powerset.mpr hB',by rwa [← hB]⟩
 have h1:=hdev A' hA'_big B' hB'_big
 have hG_unif:|(G.edgeDensity A' B':ℝ) - d| < ε:=by
   refine hunif hA' hB' ?_ ?_
   · calc (A.card:ℝ)*ε<=(A.card:ℝ)*ε₁ :=
           qf (by simp only [ε]; linarith) (q1 _)
       _<=(A'.card:ℝ):=hA'_sz
   · calc (B.card:ℝ)*ε<=(B.card:ℝ)*ε₁ :=
           qf (by simp only [ε]; linarith) (q1 _)
       _<=(B'.card:ℝ):=hB'_sz
 have hαd_nn:0<=α s / d:=div_nonneg (hδ.le.trans (hα_δ s)) hd_pos.le
 have hαd_le1:α s / d<=1:=(div_le_one hd_pos).mpr (by
   calc α s<=∑ s':Fin r,α s' :=
         single_le_sum (fun s' _ ↦ hδ.le.trans (hα_δ s')) (mem_univ s)
     _<=d:=hα_sum)
 have h2:|(G.edgeDensity A' B':ℝ)*(α s / d) - α s| < ε:=by
   have heq:(G.edgeDensity A' B':ℝ)*(α s / d) - α s =
       ((G.edgeDensity A' B':ℝ) - d)*(α s / d):=by
     have:d*(α s / d)=α s:=mul_div_cancel₀ (α s) hd_pos.ne'
     linarith
   rw [heq,abs_mul,abs_of_nonneg hαd_nn]
   calc |(G.edgeDensity A' B':ℝ) - d| *(α s / d)
      <=|(G.edgeDensity A' B':ℝ) - d| *1 :=
         qf hαd_le1 (abs_nonneg _)
     _=|(G.edgeDensity A' B':ℝ) - d|:=mul_one _
     _ < ε:=hG_unif
 have htri:|(H.edgeDensity A' B':ℝ) - (H.edgeDensity A B:ℝ)| ≤
     |(H.edgeDensity A' B':ℝ) - (G.edgeDensity A' B':ℝ)*(α s / d)| +
     |(G.edgeDensity A' B':ℝ)*(α s / d) - α s| +
     |(H.edgeDensity A B:ℝ) - α s|:=by
   calc |(H.edgeDensity A' B':ℝ) - (H.edgeDensity A B:ℝ)|
      =|((H.edgeDensity A' B':ℝ) - (G.edgeDensity A' B':ℝ)*(α s / d)) +
           ((G.edgeDensity A' B':ℝ)*(α s / d) - α s) -
           ((H.edgeDensity A B:ℝ) - α s)|:=by ring_nf
     _<=|((H.edgeDensity A' B':ℝ) - (G.edgeDensity A' B':ℝ)*(α s / d)) +
           ((G.edgeDensity A' B':ℝ)*(α s / d) - α s)| +
           |(H.edgeDensity A B:ℝ) - α s|:=abs_sub _ _
     _<=|(H.edgeDensity A' B':ℝ) - (G.edgeDensity A' B':ℝ)*(α s / d)| +
           |(G.edgeDensity A' B':ℝ)*(α s / d) - α s| +
           |(H.edgeDensity A B:ℝ) - α s|:=add_le_add (abs_add_le _ _) le_rfl
 have hsum:t_dev+ε+t_dev < ε₁:=by simp only [t_dev,ε]; linarith
 linarith
end OMA.Erdos81_erdos_81_R1_H2_R1_H1
namespace OMA.Erdos81_erdos_81_R1_H2_R1_H2
open SimpleGraph Finset
lemma one_sub_mul_le_pow {p:ℝ} (_hp0:0<=p) (hp1:p<=1) (k:ℕ) :
   1 - (k:ℝ)*p<=(1 - p) ^ k:=by
 induction k with
 | zero => simp
 | succ k ih =>
   rw [pow_succ,Nat.cast_succ]
   have h1:(1 - (k:ℝ)*p)*(1 - p)<=(1 - p) ^ k*(1 - p) :=
     qg ih (by linarith)
   nlinarith [mul_nonneg (q1 k) (sq_nonneg p)]
lemma pow_mul_one_add_le_one {ε:ℝ} (_hε0:0<=ε) (hε1:ε<=1) (T:ℕ) :
   (1 - ε) ^ T*(1+(T:ℝ)*ε)<=1:=by
 induction T with
 | zero => simp
 | succ T ih =>
   rw [pow_succ,Nat.cast_succ]
   have h1:(1 - ε)*(1+((T:ℝ)+1)*ε)<=1+(T:ℝ)*ε:=by
     nlinarith [mul_nonneg (q1 T) (sq_nonneg ε),sq_nonneg ε]
   have h2:(1 - ε) ^ T*((1 - ε)*(1+((T:ℝ)+1)*ε)) ≤
       (1 - ε) ^ T*(1+(T:ℝ)*ε) :=
     qf h1 (pow_nonneg (by linarith) T)
   linarith
lemma exp_le_one_add_two_mul {x:ℝ} (hx0:0<=x) (hx1:x<=1) :
   Real.exp x<=1+2*x:=by
 have hx:|x|<=1:=by rwa [abs_of_nonneg hx0]
 have h:=Real.exp_bound hx (n:=2) (by norm_num)
 simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add,
   pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,pow_one,Nat.factorial_one,
   Nat.succ_eq_add_one,Nat.factorial_two,Nat.cast_ofNat] at h
 push_cast at h
 have h1:Real.exp x - (1+x)<=|x| ^ 2*((3:ℝ) / (2*2)):=(abs_le.mp h).2
 rw [sq_abs] at h1
 nlinarith
lemma inv_one_sub_pow_le {p:ℝ} (hp0:0<=p) (hp1:p<=1 / 2) (k:ℕ)
   (hk:2*(k:ℝ)*p<=1) :
   ((1 - p) ^ k)⁻¹<=1+4*(k:ℝ)*p:=by
 have h1p:0 < 1 - p:=by linarith
 have hinv:(1 - p)⁻¹<=Real.exp (2*p):=by
   have h1:(1 - p)⁻¹<=1+2*p:=by
     rw [inv_le_iff_one_le_mul₀ h1p]
     nlinarith
   exact h1.trans (by linarith [Real.add_one_le_exp (2*p)])
 calc ((1 - p) ^ k)⁻¹=((1 - p)⁻¹) ^ k:=(inv_pow (1 - p) k).symm
   _<=(Real.exp (2*p)) ^ k:=pow_le_pow_left₀ (inv_nonneg.mpr h1p.le) hinv k
   _=Real.exp ((k:ℝ)*(2*p)):=by rw [← Real.exp_nat_mul]
   _=Real.exp (2*(k:ℝ)*p):=by congr 1; ring
   _<=1+2*(2*(k:ℝ)*p):=exp_le_one_add_two_mul (by positivity) hk
   _=1+4*(k:ℝ)*p:=by ring
lemma abs_pow_sub_pow_le {a b:ℝ} (ha0:0<=a) (ha2:a<=2) (hb0:0<=b) (hb2:b<=2)
   (k:ℕ):|a ^ k - b ^ k|<=(k:ℝ)*(2:ℝ) ^ k* |a - b|:=by
 induction k with
 | zero => simp
 | succ k ih =>
   rw [pow_succ,pow_succ,pow_succ,Nat.cast_succ]
   have hsplit:a ^ k*a - b ^ k*b=(a ^ k - b ^ k)*a+b ^ k*(a - b):=by ring
   rw [hsplit]
   have hbk:b ^ k<=(2:ℝ) ^ k:=pow_le_pow_left₀ hb0 hb2 k
   calc |(a ^ k - b ^ k)*a+b ^ k*(a - b)|
      <=|(a ^ k - b ^ k)*a|+|b ^ k*(a - b)|:=abs_add_le _ _
     _=|a ^ k - b ^ k| *a+b ^ k* |a - b|:=by
         rw [abs_mul,abs_mul,abs_of_nonneg ha0,abs_of_nonneg (pow_nonneg hb0 k)]
     _<=((k:ℝ)*(2:ℝ) ^ k* |a - b|)*2+(2:ℝ) ^ k* |a - b| :=
         add_le_add (mul_le_mul ih ha2 ha0 (by positivity))
           (qg hbk (abs_nonneg _))
     _<=((k:ℝ)+1)*((2:ℝ) ^ k*2)* |a - b|:=by
         nlinarith [pow_nonneg (by norm_num:(0:ℝ)<=2) k,abs_nonneg (a - b)]
lemma bern_sum_one {ι:Type*} [Fintype ι] [DecidableEq ι] (p:ℝ) :
   ∑ ω:ι->Bool,(∏ e:ι,if ω e then p else 1 - p)=1:=by
 rw [← Fintype.prod_sum (fun (_:ι) (b:Bool) ↦ if b then p else 1 - p)]
 simp
lemma bern_sum_all_false {ι:Type*} [Fintype ι] [DecidableEq ι] (p:ℝ) (A:Finset ι) :
   ∑ ω∈(qc:Finset (ι->Bool)).filter (fun ω ↦ ∀ e∈A,ω e=false),
     (∏ e:ι,if ω e then p else 1 - p)=(1 - p) ^ A.card:=by
 let g:ι->Bool->ℝ:=fun e b ↦ if e∈A then (if b=false then 1 else 0) else 1
 have hrew:∀ ω:ι->Bool,
     (if (∀ e∈A,ω e=false) then (∏ e:ι,if ω e then p else 1 - p) else 0) =
       ∏ e:ι,((if ω e then p else 1 - p)*g e (ω e)):=by
   intro ω
   rw [Finset.prod_mul_distrib]
   by_cases h:∀ e∈A,ω e=false
   · rw [if_pos h]
     have hg:∏ e:ι,g e (ω e)=1:=Finset.prod_eq_one fun e _ ↦ by
       simp only [g]; split_ifs with he hb
       · rfl
       · exact absurd (h e he) hb
       · rfl
     rw [hg,mul_one]
   · rw [if_neg h]
     push Not at h
     obtain ⟨e₀,he₀A,he₀⟩:=h
     have hg:∏ e:ι,g e (ω e)=0 :=
       Finset.prod_eq_zero (mem_univ e₀) (by simp [g,he₀A,he₀])
     rw [hg,mul_zero]
 rw [ra]
 simp_rw [hrew]
 rw [← Fintype.prod_sum (fun e b ↦ (if b then p else 1 - p)*g e b)]
 have hterm:∀ e:ι,∑ b:Bool,(if b then p else 1 - p)*g e b =
     if e∈A then 1 - p else 1:=by
   intro e
   by_cases he:e∈A <;> simp [g,he]
 simp_rw [hterm]
 rw [Finset.prod_ite,Finset.prod_const_one,mul_one,Finset.prod_const]
 congr 2
 ext e; simp
lemma bern_sum_one_true_rest_false {ι:Type*} [Fintype ι] [DecidableEq ι]
   (p:ℝ) (e₀:ι) (A:Finset ι) (he₀:e₀ ∉ A) :
   ∑ ω∈(qc:Finset (ι->Bool)).filter
       (fun ω ↦ ω e₀=true ∧ ∀ e∈A,ω e=false),
     (∏ e:ι,if ω e then p else 1 - p)=p*(1 - p) ^ A.card:=by
 let g:ι->Bool->ℝ:=fun e b ↦
   if e=e₀ then (if b=true then 1 else 0)
   else if e∈A then (if b=false then 1 else 0) else 1
 have hrew:∀ ω:ι->Bool,
     (if (ω e₀=true ∧ ∀ e∈A,ω e=false) then (∏ e:ι,if ω e then p else 1 - p) else 0) =
       ∏ e:ι,((if ω e then p else 1 - p)*g e (ω e)):=by
   intro ω
   rw [Finset.prod_mul_distrib]
   by_cases h:ω e₀=true ∧ ∀ e∈A,ω e=false
   · rw [if_pos h]
     have hg:∏ e:ι,g e (ω e)=1:=Finset.prod_eq_one fun e _ ↦ by
       simp only [g]; split_ifs with h1 h2 h3 h4
       · rfl
       · subst h1; exact absurd h.1 h2
       · rfl
       · exact absurd (h.2 e h3) h4
       · rfl
     rw [hg,mul_one]
   · rw [if_neg h]
     by_cases h0:ω e₀=true
     · have hnot:¬(∀ e∈A,ω e=false):=fun ha ↦ h ⟨h0,ha⟩
       push Not at hnot
       obtain ⟨e₁,he₁A,he₁⟩:=hnot
       have hne:e₁ ≠ e₀:=fun heq ↦ he₀ (heq ▸ he₁A)
       have hg:∏ e:ι,g e (ω e)=0 :=
         Finset.prod_eq_zero (mem_univ e₁) (by simp [g,hne,he₁A,he₁])
       rw [hg,mul_zero]
     · have hg:∏ e:ι,g e (ω e)=0 :=
         Finset.prod_eq_zero (mem_univ e₀) (by simp [g,h0])
       rw [hg,mul_zero]
 rw [ra]
 simp_rw [hrew]
 rw [← Fintype.prod_sum (fun e b ↦ (if b then p else 1 - p)*g e b)]
 have hterm:∀ e:ι,∑ b:Bool,(if b then p else 1 - p)*g e b =
     if e=e₀ then p else if e∈A then 1 - p else 1:=by
   intro e
   by_cases h1:e=e₀
   · simp [g,h1]
   · by_cases h2:e∈A <;> simp [g,h1,h2]
 simp_rw [hterm]
 rw [← Finset.mul_prod_erase qc _ (mem_univ e₀),if_pos rfl]
 congr 1
 have hrest:∀ e∈qc.erase e₀,
     (if e=e₀ then p else if e∈A then 1 - p else 1)=if e∈A then 1 - p else 1:=by
   intro e he; rw [if_neg (ql.mp he).1]
 rw [Finset.prod_congr rfl hrest,Finset.prod_ite,Finset.prod_const_one,mul_one,
   Finset.prod_const]
 congr 2
 ext e
 simp only [qa,ql,mem_univ,and_true]
 exact ⟨fun h ↦ h.2,fun h ↦ ⟨fun heq ↦ he₀ (heq ▸ h),h⟩⟩
lemma regularize_hypergraph {α:Type*} [DecidableEq α]
   (U:Finset α) (ℰ:Finset (Finset α)) (r D Δ₂:ℕ)
   (hr:2<=r) (_hD:1<=D)
   (hunif:∀ e∈ℰ,e ⊆ U ∧ e.card=r)
   (hdeg:∀ x∈U,(ℰ.filter (fun e ↦ x∈e)).card<=D)
   (hcodeg:∀ x∈U,∀ y∈U,x ≠ y->(ℰ.filter (fun e ↦ x∈e ∧ y∈e)).card<=Δ₂) :
   ∃ (p_prime:ℕ) (_:Fact p_prime.Prime),
     let W:Finset (Fin r × ZMod p_prime):=qc
     ∃ (ℰ_orig ℰ_reg:Finset (Finset ((Fin r × ZMod p_prime) × α))),
       ℰ_orig ⊆ ℰ_reg ∧
       (∀ e∈ℰ_reg,e ⊆ W ×ˢ U ∧ e.card=r) ∧
       (∀ v∈W ×ˢ U,(ℰ_reg.filter (fun e ↦ v∈e)).card=D) ∧
       (∀ v₁∈W ×ˢ U,∀ v₂∈W ×ˢ U,v₁ ≠ v₂ →
         (ℰ_reg.filter (fun e ↦ v₁∈e ∧ v₂∈e)).card<=max Δ₂ 1) ∧
       ℰ_orig.card=W.card*ℰ.card ∧
       (∀ ℳ:Finset (Finset ((Fin r × ZMod p_prime) × α)),
         ℳ ⊆ ℰ_orig →
         (∀ e₁∈ℳ,∀ e₂∈ℳ,e₁ ≠ e₂->Disjoint e₁ e₂) →
         ∃ ℳ_orig:Finset (Finset α),ℳ_orig ⊆ ℰ ∧
           (∀ e₁∈ℳ_orig,∀ e₂∈ℳ_orig,e₁ ≠ e₂->Disjoint e₁ e₂) ∧
           (ℳ.card:ℝ)<=(W.card:ℝ)*(ℳ_orig.card:ℝ)):=by
 classical
 obtain ⟨p_prime,hp_ge,hp_prime⟩:=Nat.exists_infinite_primes (max D r)
 have:Fact p_prime.Prime:=⟨hp_prime⟩
 have hp_D:D<=p_prime:=le_trans (le_max_left _ _) hp_ge
 have hp_r:r<=p_prime:=le_trans (re _ _) hp_ge
 let W:Finset (Fin r × ZMod p_prime):=qc
 let liftOrig:(Fin r × ZMod p_prime)->Finset α->Finset ((Fin r × ZMod p_prime) × α) :=
   fun w e ↦ e.image (fun x ↦ (w,x))
 let ℰ_orig:Finset (Finset ((Fin r × ZMod p_prime) × α)) :=
   (W ×ˢ ℰ).image (fun p ↦ liftOrig p.1 p.2)
 let lineOf:ZMod p_prime->ZMod p_prime->α->Finset ((Fin r × ZMod p_prime) × α) :=
   fun a b x ↦ (qc:Finset (Fin r)).image (fun i ↦ ((i,a*(i.1:ZMod p_prime)+b),x))
 let defOf:α->ℕ:=fun x ↦ D - (ℰ.filter (fun e ↦ x∈e)).card
 let padTriples:Finset (α × Fin p_prime × ZMod p_prime) :=
   (U ×ˢ ((qc:Finset (Fin p_prime)) ×ˢ (qc:Finset (ZMod p_prime)))).filter
     (fun t ↦ t.2.1.1 < defOf t.1)
 let ℰ_pad:Finset (Finset ((Fin r × ZMod p_prime) × α)) :=
   padTriples.image (fun t ↦ lineOf (t.2.1.1:ZMod p_prime) t.2.2 t.1)
 let ℰ_reg:Finset (Finset ((Fin r × ZMod p_prime) × α)):=ℰ_orig ∪ ℰ_pad
 have hfin_inj:∀ i j:Fin r,((i.1:ZMod p_prime)=(j.1:ZMod p_prime))->i=j:=by
   intro i j hij
   have hi:i.1 < p_prime:=ri i.2 hp_r
   have hj:j.1 < p_prime:=ri j.2 hp_r
   have hval:i.1 % p_prime=j.1 % p_prime:=by
     have:=(ZMod.natCast_eq_natCast_iff' i.1 j.1 p_prime).mp hij
     exact this
   rw [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at hval
   exact Fin.ext hval
 have hdisj_op:Disjoint ℰ_orig ℰ_pad:=by
   rw [qb]
   intro E hEo hEp
   obtain ⟨⟨w,e⟩,hwe,rfl⟩:=qh.mp hEo
   obtain ⟨⟨x,a,b⟩,_,heq⟩:=qh.mp hEp
   have he_card:e.card=r:=(hunif e (mem_product.mp hwe).2).2
   obtain ⟨x₁,hx₁,x₂,hx₂,hxne⟩:=Finset.one_lt_card.mp (by omega:1 < e.card)
   have h1:(w,x₁)∈lineOf (a.1:ZMod p_prime) b x:=heq ▸ rm _ hx₁
   have h2:(w,x₂)∈lineOf (a.1:ZMod p_prime) b x:=heq ▸ rm _ hx₂
   obtain ⟨_,_,h1'⟩:=qh.mp h1
   obtain ⟨_,_,h2'⟩:=qh.mp h2
   have hx1:x₁=x:=(q5 h1').2.symm
   have hx2:x₂=x:=(q5 h2').2.symm
   exact hxne (hx1.trans hx2.symm)
 have hlift_inj:Set.InjOn (fun p:(Fin r × ZMod p_prime) × Finset α ↦ liftOrig p.1 p.2)
     ((W ×ˢ ℰ:Finset ((Fin r × ZMod p_prime) × Finset α)):Set ((Fin r × ZMod p_prime) × Finset α)):=by
   intro ⟨w₁,e₁⟩ h₁ ⟨w₂,e₂⟩ h₂ heq
   dsimp only at heq
   have he₁_mem:e₁∈ℰ:=(mem_product.mp (mem_coe.mp h₁)).2
   have he₁_ne:e₁.Nonempty:=card_pos.mp (by have:=(hunif e₁ he₁_mem).2; omega)
   obtain ⟨x₀,hx₀⟩:=he₁_ne
   have hmem:(w₁,x₀)∈liftOrig w₂ e₂:=by
     rw [← heq]; exact rm _ hx₀
   obtain ⟨_,_,hw⟩:=qh.mp hmem
   have hweq:w₁=w₂:=(q5 hw).1.symm
   subst hweq
   have heeq:e₁=e₂:=by
     ext x
     constructor
     · intro hx
       have h1:(w₁,x)∈liftOrig w₁ e₂:=by rw [← heq]; exact rm _ hx
       obtain ⟨y,hy,hxy⟩:=qh.mp h1
       exact (q5 hxy).2 ▸ hy
     · intro hx
       have h1:(w₁,x)∈liftOrig w₁ e₁:=by rw [heq]; exact rm _ hx
       obtain ⟨y,hy,hxy⟩:=qh.mp h1
       exact (q5 hxy).2 ▸ hy
   exact Prod.ext rfl heeq
 have hline_inj:∀ a₁ a₂:Fin p_prime,∀ b₁ b₂:ZMod p_prime,∀ x₁ x₂:α,
     lineOf (a₁.1:ZMod p_prime) b₁ x₁=lineOf (a₂.1:ZMod p_prime) b₂ x₂ →
     x₁=x₂ ∧ a₁=a₂ ∧ b₁=b₂:=by
   intro a₁ a₂ b₁ b₂ x₁ x₂ heq
   let i0:Fin r:=⟨0,by omega⟩
   let i1:Fin r:=⟨1,by omega⟩
   have h0:((i0,(a₁.1:ZMod p_prime)*(i0.1:ZMod p_prime)+b₁),x₁) ∈
       lineOf (a₂.1:ZMod p_prime) b₂ x₂:=heq ▸ rm _ (mem_univ i0)
   have h1:((i1,(a₁.1:ZMod p_prime)*(i1.1:ZMod p_prime)+b₁),x₁) ∈
       lineOf (a₂.1:ZMod p_prime) b₂ x₂:=heq ▸ rm _ (mem_univ i1)
   obtain ⟨j0,_,hj0⟩:=qh.mp h0
   obtain ⟨j1,_,hj1⟩:=qh.mp h1
   have hx:x₁=x₂:=(q5 hj0).2.symm
   have hj0_eq:j0=i0:=(q5 (q5 hj0).1).1
   have hj1_eq:j1=i1:=(q5 (q5 hj1).1).1
   have hb_eq:b₁=b₂:=by
     have hy:=(q5 (q5 hj0).1).2
     rw [hj0_eq] at hy
     simpa [i0] using hy.symm
   have ha_zmod:(a₁.1:ZMod p_prime)=(a₂.1:ZMod p_prime):=by
     have hy:=(q5 (q5 hj1).1).2
     rw [hj1_eq,hb_eq] at hy
     simpa [i1] using hy.symm
   have ha_eq:a₁=a₂:=by
     have hmod:=(ZMod.natCast_eq_natCast_iff' a₁.1 a₂.1 p_prime).mp ha_zmod
     rw [Nat.mod_eq_of_lt a₁.2,Nat.mod_eq_of_lt a₂.2] at hmod
     exact Fin.ext hmod
   exact ⟨hx,ha_eq,hb_eq⟩
 refine ⟨p_prime,⟨hp_prime⟩,ℰ_orig,ℰ_reg,subset_union_left,?_,?_,?_,?_,?_⟩
 ·
   intro E hE
   rcases qm.mp hE with hEo | hEp
   · obtain ⟨⟨w,e⟩,hwe,rfl⟩:=qh.mp hEo
     have he_sub:=(hunif e (mem_product.mp hwe).2).1
     have he_card:=(hunif e (mem_product.mp hwe).2).2
     refine ⟨fun p hp ↦ ?_,?_⟩
     · obtain ⟨x,hx,rfl⟩:=qh.mp hp
       exact mem_product.mpr ⟨mem_univ w,he_sub hx⟩
     · rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (q5 h).2),he_card]
   · obtain ⟨⟨x,a,b⟩,ht,rfl⟩:=qh.mp hEp
     have hxU:x∈U:=(mem_product.mp (qa.mp ht).1).1
     refine ⟨fun p hp ↦ ?_,?_⟩
     · obtain ⟨i,_,rfl⟩:=qh.mp hp
       exact mem_product.mpr ⟨mem_univ _,hxU⟩
     · rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (q5 (q5 h).1).1)]
       simp
 ·
   intro ⟨w,x⟩ hv
   have hxU:x∈U:=(mem_product.mp hv).2
   have hsplit:(ℰ_reg.filter (fun E ↦ (w,x)∈E)).card =
       (ℰ_orig.filter (fun E ↦ (w,x)∈E)).card+(ℰ_pad.filter (fun E ↦ (w,x)∈E)).card:=by
     rw [Finset.filter_union,Finset.card_union_of_disjoint
       (hdisj_op.mono (qj _ _) (qj _ _))]
   rw [hsplit]
   have hdeg_orig:(ℰ_orig.filter (fun E ↦ (w,x)∈E)).card =
       (ℰ.filter (fun e ↦ x∈e)).card:=by
     refine qz (fun E _ ↦ E.image Prod.snd) ?_ ?_ ?_
     · intro E hE
       obtain ⟨hEo,hwx⟩:=qa.mp hE
       obtain ⟨⟨w',e⟩,hwe,rfl⟩:=qh.mp hEo
       obtain ⟨x',hx',hwx'⟩:=qh.mp hwx
       have hx_eq:x'=x:=(q5 hwx').2
       have him:(liftOrig w' e).image Prod.snd=e:=by
         ext y; simp [liftOrig]
       rw [him]
       exact qa.mpr ⟨(mem_product.mp hwe).2,hx_eq ▸ hx'⟩
     · intro E₁ hE₁ E₂ hE₂ heq
       obtain ⟨hEo₁,hwx₁⟩:=qa.mp hE₁
       obtain ⟨hEo₂,hwx₂⟩:=qa.mp hE₂
       obtain ⟨⟨w₁,e₁⟩,_,rfl⟩:=qh.mp hEo₁
       obtain ⟨⟨w₂,e₂⟩,_,rfl⟩:=qh.mp hEo₂
       obtain ⟨_,_,h1⟩:=qh.mp hwx₁
       obtain ⟨_,_,h2⟩:=qh.mp hwx₂
       have hw1:w₁=w:=(q5 h1).1
       have hw2:w₂=w:=(q5 h2).1
       have him1:(liftOrig w₁ e₁).image Prod.snd=e₁:=by ext y; simp [liftOrig]
       have him2:(liftOrig w₂ e₂).image Prod.snd=e₂:=by ext y; simp [liftOrig]
       rw [him1,him2] at heq
       rw [hw1,hw2,heq]
     · intro e he
       obtain ⟨heℰ,hxe⟩:=qa.mp he
       refine ⟨liftOrig w e,qa.mpr
         ⟨qh.mpr ⟨(w,e),mem_product.mpr ⟨mem_univ w,heℰ⟩,rfl⟩,
           rm _ hxe⟩,?_⟩
       ext y; simp [liftOrig]
   have hdeg_pad:(ℰ_pad.filter (fun E ↦ (w,x)∈E)).card=defOf x:=by
     have hdef_le:defOf x<=p_prime:=(Nat.sub_le D _).trans hp_D
     have hcard_fin:(qc.filter (fun a:Fin p_prime ↦ a.1 < defOf x)).card=defOf x:=by
       have hbij:(qc.filter (fun a:Fin p_prime ↦ a.1 < defOf x)).card =
           (Finset.range (defOf x)).card:=by
         refine qz (fun a _ ↦ a.1) ?_ ?_ ?_
         · intro a ha; exact mem_range.mpr (qa.mp ha).2
         · intro a₁ _ a₂ _ h; exact Fin.ext h
         · intro k hk; exact ⟨⟨k,ri (mem_range.mp hk) hdef_le⟩,
             qa.mpr ⟨mem_univ _,mem_range.mp hk⟩,rfl⟩
       rw [hbij,card_range]
     rw [← hcard_fin]
     symm
     refine qz
       (fun a _ ↦ lineOf (a.1:ZMod p_prime) (w.2 - (a.1:ZMod p_prime)*(w.1.1:ZMod p_prime)) x)
       ?_ ?_ ?_
     · intro a ha
       refine qa.mpr ⟨qh.mpr ⟨(x,a,w.2 - (a.1:ZMod p_prime)*(w.1.1:ZMod p_prime)),
         qa.mpr ⟨mem_product.mpr ⟨hxU,mem_product.mpr ⟨mem_univ _,mem_univ _⟩⟩,
           (qa.mp ha).2⟩,rfl⟩,?_⟩
       exact qh.mpr ⟨w.1,mem_univ w.1,by ext <;> simp⟩
     · intro a₁ _ a₂ _ heq
       exact (hline_inj a₁ a₂ _ _ x x heq).2.1
     · intro E hE
       obtain ⟨hEp,hwx⟩:=qa.mp hE
       obtain ⟨⟨x',a,b⟩,ht,rfl⟩:=qh.mp hEp
       obtain ⟨i,_,hi_eq⟩:=qh.mp hwx
       have hx_eq:x'=x:=(q5 hi_eq).2
       have hi_w1:i=w.1:=(q5 (q5 hi_eq).1).1
       have hy_w2:(a.1:ZMod p_prime)*(i.1:ZMod p_prime)+b=w.2 :=
         (q5 (q5 hi_eq).1).2
       have hb_eq:b=w.2 - (a.1:ZMod p_prime)*(w.1.1:ZMod p_prime):=by
         rw [hi_w1] at hy_w2; exact eq_sub_of_add_eq' hy_w2
       subst hx_eq
       refine ⟨a,qa.mpr ⟨mem_univ a,(qa.mp ht).2⟩,by rw [hb_eq]⟩
   rw [hdeg_orig,hdeg_pad]
   have hle:=hdeg x hxU
   simp only [defOf]
   omega
 ·
   intro ⟨w₁,x₁⟩ hv₁ ⟨w₂,x₂⟩ hv₂ hne
   have hx₁U:x₁∈U:=(mem_product.mp hv₁).2
   have hx₂U:x₂∈U:=(mem_product.mp hv₂).2
   have hsplit:(ℰ_reg.filter (fun E ↦ (w₁,x₁)∈E ∧ (w₂,x₂)∈E)).card =
       (ℰ_orig.filter (fun E ↦ (w₁,x₁)∈E ∧ (w₂,x₂)∈E)).card +
       (ℰ_pad.filter (fun E ↦ (w₁,x₁)∈E ∧ (w₂,x₂)∈E)).card:=by
     rw [Finset.filter_union,Finset.card_union_of_disjoint
       (hdisj_op.mono (qj _ _) (qj _ _))]
   rw [hsplit]
   by_cases hw:w₁=w₂
   · subst hw
     have hxne:x₁ ≠ x₂:=fun h ↦ hne (Prod.ext rfl h)
     have hpad0:(ℰ_pad.filter (fun E ↦ (w₁,x₁)∈E ∧ (w₁,x₂)∈E)).card=0:=by
       rw [card_eq_zero,eq_empty_iff_forall_notMem]
       intro E hE
       obtain ⟨hEp,h1,h2⟩:=qa.mp hE
       obtain ⟨⟨x,a,b⟩,_,rfl⟩:=qh.mp hEp
       obtain ⟨_,_,h1'⟩:=qh.mp h1
       obtain ⟨_,_,h2'⟩:=qh.mp h2
       exact hxne ((q5 h1').2.symm.trans (q5 h2').2)
     have horig_le:(ℰ_orig.filter (fun E ↦ (w₁,x₁)∈E ∧ (w₁,x₂)∈E)).card<=Δ₂:=by
       refine (Finset.card_le_card_of_injOn (fun E ↦ E.image Prod.snd) ?_ ?_).trans
         (hcodeg x₁ hx₁U x₂ hx₂U hxne)
       · intro E hE
         obtain ⟨hEo,h1,h2⟩:=qa.mp (mem_coe.mp hE)
         obtain ⟨⟨w',e⟩,hwe,rfl⟩:=qh.mp hEo
         obtain ⟨y₁,hy₁,h1'⟩:=qh.mp h1
         obtain ⟨y₂,hy₂,h2'⟩:=qh.mp h2
         have him:(liftOrig w' e).image Prod.snd=e:=by ext y; simp [liftOrig]
         dsimp only
         rw [mem_coe,him]
         exact qa.mpr ⟨(mem_product.mp hwe).2,
           (q5 h1').2 ▸ hy₁,(q5 h2').2 ▸ hy₂⟩
       · intro E₁ hE₁ E₂ hE₂ heq
         obtain ⟨hEo₁,h1₁,_⟩:=qa.mp (mem_coe.mp hE₁)
         obtain ⟨hEo₂,h1₂,_⟩:=qa.mp (mem_coe.mp hE₂)
         obtain ⟨⟨w₁',e₁⟩,_,rfl⟩:=qh.mp hEo₁
         obtain ⟨⟨w₂',e₂⟩,_,rfl⟩:=qh.mp hEo₂
         obtain ⟨_,_,hw1'⟩:=qh.mp h1₁
         obtain ⟨_,_,hw2'⟩:=qh.mp h1₂
         have him1:(liftOrig w₁' e₁).image Prod.snd=e₁:=by ext y; simp [liftOrig]
         have him2:(liftOrig w₂' e₂).image Prod.snd=e₂:=by ext y; simp [liftOrig]
         dsimp only at heq
         rw [him1,him2] at heq
         rw [(q5 hw1').1,(q5 hw2').1,heq]
     rw [hpad0,add_zero]
     exact horig_le.trans (le_max_left _ _)
   ·
     have horig0:(ℰ_orig.filter (fun E ↦ (w₁,x₁)∈E ∧ (w₂,x₂)∈E)).card=0:=by
       rw [card_eq_zero,eq_empty_iff_forall_notMem]
       intro E hE
       obtain ⟨hEo,h1,h2⟩:=qa.mp hE
       obtain ⟨⟨w',e⟩,_,rfl⟩:=qh.mp hEo
       obtain ⟨_,_,h1'⟩:=qh.mp h1
       obtain ⟨_,_,h2'⟩:=qh.mp h2
       exact hw ((q5 h1').1.symm.trans (q5 h2').1)
     have hpad_le1:(ℰ_pad.filter (fun E ↦ (w₁,x₁)∈E ∧ (w₂,x₂)∈E)).card<=1:=by
       rw [Finset.card_le_one]
       intro E₁ hE₁ E₂ hE₂
       obtain ⟨hEp₁,h1₁,h2₁⟩:=qa.mp hE₁
       obtain ⟨hEp₂,h1₂,h2₂⟩:=qa.mp hE₂
       obtain ⟨⟨x,a₁,b₁⟩,_,rfl⟩:=qh.mp hEp₁
       obtain ⟨⟨x',a₂,b₂⟩,_,rfl⟩:=qh.mp hEp₂
       obtain ⟨i₁,_,hi₁⟩:=qh.mp h1₁
       obtain ⟨j₁,_,hj₁⟩:=qh.mp h2₁
       obtain ⟨i₂,_,hi₂⟩:=qh.mp h1₂
       obtain ⟨j₂,_,hj₂⟩:=qh.mp h2₂
       have hx_eq:x=x':=(q5 hi₁).2.trans (q5 hi₂).2.symm
       have hi1:i₁=w₁.1:=(q5 (q5 hi₁).1).1
       have hj1:j₁=w₂.1:=(q5 (q5 hj₁).1).1
       have hi2:i₂=w₁.1:=(q5 (q5 hi₂).1).1
       have hj2:j₂=w₂.1:=(q5 (q5 hj₂).1).1
       have hy1_1:(a₁.1:ZMod p_prime)*(w₁.1.1:ZMod p_prime)+b₁=w₁.2 :=
         hi1 ▸ (q5 (q5 hi₁).1).2
       have hy2_1:(a₁.1:ZMod p_prime)*(w₂.1.1:ZMod p_prime)+b₁=w₂.2 :=
         hj1 ▸ (q5 (q5 hj₁).1).2
       have hy1_2:(a₂.1:ZMod p_prime)*(w₁.1.1:ZMod p_prime)+b₂=w₁.2 :=
         hi2 ▸ (q5 (q5 hi₂).1).2
       have hy2_2:(a₂.1:ZMod p_prime)*(w₂.1.1:ZMod p_prime)+b₂=w₂.2 :=
         hj2 ▸ (q5 (q5 hj₂).1).2
       have hw12_ne:w₁.1 ≠ w₂.1:=by
         intro hsame
         have:w₁.2=w₂.2:=by rw [← hy1_1,← hy2_1,hsame]
         exact hw (Prod.ext hsame this)
       have hdiff_ne:(w₁.1.1:ZMod p_prime) - (w₂.1.1:ZMod p_prime) ≠ 0:=by
         intro h0
         exact hw12_ne (hfin_inj w₁.1 w₂.1 (sub_eq_zero.mp h0))
       have ha_eq:(a₁.1:ZMod p_prime)=(a₂.1:ZMod p_prime):=by
         have hsub:((a₁.1:ZMod p_prime) - (a₂.1:ZMod p_prime)) *
             ((w₁.1.1:ZMod p_prime) - (w₂.1.1:ZMod p_prime))=0:=by
           linear_combination (hy1_1 - hy2_1) - (hy1_2 - hy2_2)
         exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hdiff_ne)
       have hb_eq:b₁=b₂:=by
         linear_combination hy1_1 - hy1_2 - (w₁.1.1:ZMod p_prime)*ha_eq
       rw [hx_eq,ha_eq,hb_eq]
     rw [horig0,zero_add]
     exact hpad_le1.trans (re _ _)
 ·
   rw [Finset.card_image_of_injOn hlift_inj,Finset.card_product]
 ·
   intro ℳ hℳ_sub hℳ_disj
   let slice:(Fin r × ZMod p_prime)->Finset (Finset α):=fun w ↦
     ℰ.filter (fun e ↦ liftOrig w e∈ℳ)
   have hsum_slice:∑ w∈W,(slice w).card=ℳ.card:=by
     have hbi:ℳ=W.biUnion (fun w ↦ (slice w).image (liftOrig w)):=by
       ext E
       simp only [qr,qh,slice,qa]
       constructor
       · intro hE
         obtain ⟨⟨w,e⟩,hwe,rfl⟩:=qh.mp (hℳ_sub hE)
         exact ⟨w,mem_univ w,e,⟨(mem_product.mp hwe).2,hE⟩,rfl⟩
       · rintro ⟨w,_,e,⟨_,hE⟩,rfl⟩; exact hE
     conv_rhs => rw [hbi]
     rw [Finset.card_biUnion]
     · refine sum_congr rfl fun w _ ↦ ?_
       rw [Finset.card_image_of_injOn]
       intro e₁ he₁ e₂ he₂ heq
       have h1:=hlift_inj
         (x₁:=(w,e₁)) (mem_coe.mpr (mem_product.mpr ⟨mem_univ w,(qa.mp (mem_coe.mp he₁)).1⟩))
         (x₂:=(w,e₂)) (mem_coe.mpr (mem_product.mpr ⟨mem_univ w,(qa.mp (mem_coe.mp he₂)).1⟩))
         heq
       exact (q5 h1).2
     · intro w₁ _ w₂ _ hne
       dsimp only [Function.onFun]
       rw [qb]
       intro E h1 h2
       obtain ⟨e₁,he₁,rfl⟩:=qh.mp h1
       obtain ⟨e₂,he₂,heq⟩:=qh.mp h2
       have hpair:=hlift_inj
         (x₁:=(w₂,e₂)) (mem_coe.mpr (mem_product.mpr ⟨mem_univ w₂,(qa.mp he₂).1⟩))
         (x₂:=(w₁,e₁)) (mem_coe.mpr (mem_product.mpr ⟨mem_univ w₁,(qa.mp he₁).1⟩))
         heq
       exact hne (q5 hpair).1.symm
   have hW_ne:W.Nonempty:=⟨(⟨0,by omega⟩,0),mem_univ _⟩
   obtain ⟨w₀,_,hw₀_max⟩:=Finset.exists_max_image W (fun w ↦ (slice w).card) hW_ne
   refine ⟨slice w₀,qj _ _,?_,?_⟩
   · intro e₁ he₁ e₂ he₂ hne
     have h1:liftOrig w₀ e₁∈ℳ:=(qa.mp he₁).2
     have h2:liftOrig w₀ e₂∈ℳ:=(qa.mp he₂).2
     have hne':liftOrig w₀ e₁ ≠ liftOrig w₀ e₂:=fun heq ↦
       hne (q5 (hlift_inj
         (x₁:=(w₀,e₁)) (mem_coe.mpr (mem_product.mpr ⟨mem_univ w₀,(qa.mp he₁).1⟩))
         (x₂:=(w₀,e₂)) (mem_coe.mpr (mem_product.mpr ⟨mem_univ w₀,(qa.mp he₂).1⟩))
         heq)).2
     have hd:=hℳ_disj _ h1 _ h2 hne'
     rw [qb] at hd ⊢
     intro x hx₁ hx₂
     exact hd (rm _ hx₁) (rm _ hx₂)
   · have hle:ℳ.card<=W.card*(slice w₀).card:=by
       calc ℳ.card=∑ w∈W,(slice w).card:=hsum_slice.symm
         _<=∑ _w∈W,(slice w₀).card:=sum_le_sum fun w hw ↦ hw₀_max w hw
         _=W.card*(slice w₀).card:=by simp
     exact_mod_cast hle
set_option maxHeartbeats 1200000 in
lemma nibble_one_step {α:Type*} [DecidableEq α]
   (U:Finset α) (ℰ_orig ℰ_reg:Finset (Finset α)) (r D Δ₂:ℕ)
   (ε η₁ c_next:ℝ)
   (hr:2<=r) (hD:1<=D)
   (hε0:0 < ε) (hε_small:4*(r:ℝ)*ε<=1)
   (hη₁0:0 < η₁) (hη₁_le:η₁<=1 / 4)
   (hc_nn:0<=c_next)
   (hβ_small:4*(r:ℝ) ^ 2*((Δ₂:ℝ) / (D:ℝ))<=η₁)
   (hβ_cheb:32*((r:ℝ)+(r:ℝ) ^ 2)*((Δ₂:ℝ) / (D:ℝ))*(r:ℝ)<=η₁ ^ 3)
   (hD_η:2<=η₁*(D:ℝ))
   (hsub:ℰ_orig ⊆ ℰ_reg)
   (hunif:∀ e∈ℰ_reg,e ⊆ U ∧ e.card=r)
   (hreg:∀ v∈U,(ℰ_reg.filter (fun e ↦ v∈e)).card=D)
   (hcodeg:∀ v₁∈U,∀ v₂∈U,v₁ ≠ v₂ →
     (ℰ_reg.filter (fun e ↦ v₁∈e ∧ v₂∈e)).card<=Δ₂) :
   let p:ℝ:=ε / (D:ℝ)
   let D':ℕ:=Nat.ceil ((1+η₁)*(1 - p) ^ ((r - 1)*D)*(D:ℝ))
   ∃ (ℳ₁ ℰ_rem:Finset (Finset α)),
     ℳ₁ ⊆ ℰ_orig ∧ ℰ_rem ⊆ ℰ_orig ∧
     (∀ e₁∈ℳ₁,∀ e₂∈ℳ₁,e₁ ≠ e₂->Disjoint e₁ e₂) ∧
     (∀ e₁∈ℳ₁,∀ e₂∈ℰ_rem,Disjoint e₁ e₂) ∧
     (∀ v∈U,(ℰ_rem.filter (fun e ↦ v∈e)).card<=D') ∧
     (D:ℝ) / 2<=(D':ℝ) ∧
     (ε*(1 - (r:ℝ)*ε)+c_next*(1 - ε - 4*η₁))*((ℰ_orig.card:ℝ) / (D:ℝ)) ≤
       (ℳ₁.card:ℝ)+c_next*((ℰ_rem.card:ℝ) / (D':ℝ)):=by
 classical
 have hD_pos:(0:ℝ) < (D:ℝ):=by exact_mod_cast (show 0 < D by omega)
 have hr_pos:(0:ℝ) < (r:ℝ):=by exact_mod_cast (show 0 < r by omega)
 let p:ℝ:=ε / (D:ℝ)
 have hp0:0<=p:=by positivity
 have hp_half:p<=1 / 2:=by
   have:ε<=(D:ℝ) / 2:=by
     have h1:1<=(D:ℝ):=by exact_mod_cast hD
     have h2:2<=(r:ℝ):=by exact_mod_cast hr
     nlinarith
   exact (div_le_iff₀ hD_pos).mpr (by linarith)
 have hp1:p<=1:=hp_half.trans (by norm_num)
 let D_exp:ℝ:=(1 - p) ^ ((r - 1)*D)*(D:ℝ)
 let D':ℕ:=Nat.ceil ((1+η₁)*(1 - p) ^ ((r - 1)*D)*(D:ℝ))
 have hD'_arg:(1+η₁)*(1 - p) ^ ((r - 1)*D)*(D:ℝ)=(1+η₁)*D_exp:=by
   simp only [D_exp]; ring
 have hpow_r1:1 / 2<=(1 - p) ^ ((r - 1)*D):=by
   have h1:=one_sub_mul_le_pow hp0 hp1 ((r - 1)*D)
   have h2:(((r - 1)*D:ℕ):ℝ)*p=((r:ℝ) - 1)*ε:=by
     rw [Nat.cast_mul,q2 (by omega:1<=r),Nat.cast_one]
     simp only [p]; field_simp
   rw [h2] at h1
   nlinarith
 have hD_exp_ge:(D:ℝ) / 2<=D_exp:=by
   simp only [D_exp]; nlinarith
 have hD'_ge:(D:ℝ) / 2<=(D':ℝ):=by
   have h1:(1+η₁)*D_exp<=(D':ℝ):=hD'_arg ▸ Nat.le_ceil _
   nlinarith
 have hD'_pos:(0:ℝ) < (D':ℝ):=by linarith
 have hD'_le:(D':ℝ)<=(1+2*η₁)*D_exp:=by
   have h1:(D':ℝ) < (1+η₁)*D_exp+1:=by
     rw [← hD'_arg]; exact Nat.ceil_lt_add_one (by positivity)
   have h2:1<=η₁*D_exp:=by nlinarith
   linarith
 let P:({ e // e∈ℰ_reg }->Bool)->ℝ:=fun ω ↦ ∏ e:{ e // e∈ℰ_reg },if ω e then p else 1 - p
 have hP_nn:∀ ω,0<=P ω:=fun ω ↦ Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> linarith
 have hP_sum:∑ ω:{ e // e∈ℰ_reg }->Bool,P ω=1 :=
   bern_sum_one (ι:={ e // e∈ℰ_reg }) p
 let N_all:Finset α->Finset { e // e∈ℰ_reg }:=fun s ↦
   qc.filter (fun f ↦ (f.1 ∩ s).Nonempty)
 have hN_card_le:∀ s ⊆ U,(N_all s).card<=s.card*D:=by
   intro s hs
   have hsubN:(N_all s).image Subtype.val ⊆ s.biUnion (fun v ↦ ℰ_reg.filter (fun f ↦ v∈f)):=by
     intro f hf
     obtain ⟨f',hf',rfl⟩:=qh.mp hf
     obtain ⟨v,hv⟩:=(qa.mp hf').2
     exact qr.mpr ⟨v,(qq.mp hv).2,qa.mpr ⟨f'.2,(qq.mp hv).1⟩⟩
   calc (N_all s).card
      =((N_all s).image Subtype.val).card :=
         (Finset.card_image_of_injective _ Subtype.val_injective).symm
     _<=(s.biUnion (fun v ↦ ℰ_reg.filter (fun f ↦ v∈f))).card:=qi hsubN
     _<=∑ v∈s,(ℰ_reg.filter (fun f ↦ v∈f)).card:=card_biUnion_le
     _=∑ _v∈s,D:=sum_congr rfl fun v hv ↦ hreg v (hs hv)
     _=s.card*D:=by simp
 have hN_card_ge:∀ s ⊆ U,s.card*D<=(N_all s).card+s.card*s.card*Δ₂:=by
   intro s hs
   have h1:s.card*D=∑ v∈s,(ℰ_reg.filter (fun f ↦ v∈f)).card:=by
     rw [sum_congr rfl fun v hv ↦ hreg v (hs hv)]; simp
   have h2:∑ v∈s,(ℰ_reg.filter (fun f ↦ v∈f)).card =
       ∑ f∈N_all s,(f.1 ∩ s).card:=by
     have hlhs:∑ v∈s,(ℰ_reg.filter (fun f ↦ v∈f)).card =
         ∑ v∈s,∑ f:{ e // e∈ℰ_reg },if v∈f.1 then 1 else 0:=by
       refine sum_congr rfl fun v _ ↦ ?_
       rw [← ra,q0,smul_eq_mul,mul_one]
       refine qz (fun f _ ↦ ⟨f,(qa.mp ‹_›).1⟩) ?_ ?_ ?_
       · intro f hf; exact qa.mpr ⟨mem_univ _,(qa.mp hf).2⟩
       · intro _ _ _ _ h; exact congrArg Subtype.val h
       · intro f hf; exact ⟨f.1,qa.mpr ⟨f.2,(qa.mp hf).2⟩,rfl⟩
     rw [hlhs,rq]
     have hsub2:∑ f:{ e // e∈ℰ_reg },∑ v∈s,(if v∈f.1 then 1 else 0) =
         ∑ f∈N_all s,∑ v∈s,(if v∈f.1 then 1 else 0):=by
       symm
       refine sum_subset (subset_univ _) fun f _ hf ↦ ?_
       have hemp:f.1 ∩ s=∅:=by
         rw [← Finset.not_nonempty_iff_eq_empty]
         exact fun hne ↦ hf (qa.mpr ⟨mem_univ f,hne⟩)
       refine sum_eq_zero fun v hv ↦ ?_
       rw [if_neg]
       intro hvf
       have:v∈f.1 ∩ s:=qq.mpr ⟨hvf,hv⟩
       rw [hemp] at this; exact notMem_empty v this
     rw [hsub2]
     refine sum_congr rfl fun f _ ↦ ?_
     rw [← ra,q0,smul_eq_mul,mul_one]
     congr 1; ext v; simp [and_comm]
   have h3:∑ f∈N_all s,((f.1 ∩ s).card*((f.1 ∩ s).card - 1))<=s.card*s.card*Δ₂:=by
     have hpair:∑ f∈N_all s,((f.1 ∩ s).card*((f.1 ∩ s).card - 1)) =
         ∑ p∈s.offDiag,(ℰ_reg.filter (fun f ↦ p.1∈f ∧ p.2∈f)).card:=by
       have hl:∀ f∈N_all s,(f.1 ∩ s).card*((f.1 ∩ s).card - 1) =
           ((f.1 ∩ s).offDiag).card:=fun f _ ↦ by
         rw [Finset.offDiag_card,Nat.mul_sub_left_distrib,mul_one]
       rw [sum_congr rfl hl]
       calc ∑ f∈N_all s,((f.1 ∩ s).offDiag).card
          =∑ f∈N_all s,∑ p∈s.offDiag,if (p.1∈f.1 ∧ p.2∈f.1) then 1 else 0:=by
             refine sum_congr rfl fun f _ ↦ ?_
             rw [← ra,q0,smul_eq_mul,mul_one]
             congr 1; ext ⟨u,v⟩; simp [mem_offDiag]; tauto
         _=∑ p∈s.offDiag,∑ f∈N_all s,if (p.1∈f.1 ∧ p.2∈f.1) then 1 else 0 :=
             rq
         _=∑ p∈s.offDiag,(ℰ_reg.filter (fun f ↦ p.1∈f ∧ p.2∈f)).card:=by
             refine sum_congr rfl fun p hp ↦ ?_
             rw [← ra,q0,smul_eq_mul,mul_one]
             refine qz (fun f _ ↦ f.1) ?_ ?_ ?_
             · intro f hf; exact qa.mpr ⟨f.2,(qa.mp hf).2⟩
             · intro _ _ _ _ h; exact q6 h
             · intro f hf
               obtain ⟨hfℰ,h1,h2⟩:=qa.mp hf
               exact ⟨⟨f,hfℰ⟩,qa.mpr ⟨qa.mpr ⟨mem_univ _,
                 ⟨p.1,qq.mpr ⟨h1,(mem_offDiag.mp hp).1⟩⟩⟩,h1,h2⟩,rfl⟩
     rw [hpair]
     calc ∑ p∈s.offDiag,(ℰ_reg.filter (fun f ↦ p.1∈f ∧ p.2∈f)).card
        <=∑ _p∈s.offDiag,Δ₂:=sum_le_sum fun p hp ↦
           hcodeg p.1 (hs (mem_offDiag.mp hp).1) p.2 (hs (mem_offDiag.mp hp).2.1)
             (mem_offDiag.mp hp).2.2
       _=s.offDiag.card*Δ₂:=by simp
       _<=s.card*s.card*Δ₂:=by
           rw [Finset.offDiag_card]
           exact Nat.mul_le_mul_right Δ₂ (Nat.sub_le _ _)
   have h4:∑ f∈N_all s,(f.1 ∩ s).card ≤
       (N_all s).card+∑ f∈N_all s,((f.1 ∩ s).card*((f.1 ∩ s).card - 1)):=by
     have:(N_all s).card+∑ f∈N_all s,((f.1 ∩ s).card*((f.1 ∩ s).card - 1)) =
         ∑ f∈N_all s,(1+(f.1 ∩ s).card*((f.1 ∩ s).card - 1)):=by
       rw [Finset.sum_add_distrib,q0,smul_eq_mul,mul_one]
     rw [this]
     refine sum_le_sum fun f _ ↦ ?_
     cases hk:(f.1 ∩ s).card with
     | zero => omega
     | succ m =>
       cases m with
       | zero => simp
       | succ m' =>
         have hsub1:m'+1+1 - 1=m'+1:=by omega
         rw [hsub1]
         have hmul:m'+1+1<=(m'+1+1)*(m'+1):=Nat.le_mul_of_pos_right _ (by omega)
         omega
   omega
 let ℳ₁_of:({ e // e∈ℰ_reg }->Bool)->Finset (Finset α):=fun ω ↦
   ℰ_orig.filter (fun e ↦ ∃ he:e∈ℰ_reg,ω ⟨e,he⟩=true ∧
     ∀ f∈(N_all e).erase ⟨e,he⟩,ω f=false)
 let ℰ'_of:({ e // e∈ℰ_reg }->Bool)->Finset (Finset α):=fun ω ↦
   ℰ_orig.filter (fun e ↦ ∀ f∈N_all e,ω f=false)
 let X_of:α->({ e // e∈ℰ_reg }->Bool)->ℕ:=fun v ω ↦
   (ℰ_reg.filter (fun e ↦ v∈e ∧ ∀ f∈N_all (e.erase v),ω f=false)).card
 let B_of:({ e // e∈ℰ_reg }->Bool)->Finset α:=fun ω ↦
   U.filter (fun v ↦ D' < X_of v ω)
 let ℰ_rem_of:({ e // e∈ℰ_reg }->Bool)->Finset (Finset α):=fun ω ↦
   (ℰ'_of ω).filter (fun e ↦ Disjoint e (B_of ω))
 have hE_M1:ε*(1 - (r:ℝ)*ε)*((ℰ_orig.card:ℝ) / (D:ℝ)) ≤
     ∑ ω,P ω*((ℳ₁_of ω).card:ℝ):=by
   have hsw:∑ ω,P ω*((ℳ₁_of ω).card:ℝ) =
       ∑ e∈ℰ_orig,∑ ω∈qc.filter (fun ω ↦
         ∃ he:e∈ℰ_reg,ω ⟨e,he⟩=true ∧ ∀ f∈(N_all e).erase ⟨e,he⟩,ω f=false),P ω:=by
     have h1:∀ ω,P ω*((ℳ₁_of ω).card:ℝ) =
         ∑ e∈ℰ_orig,if (∃ he:e∈ℰ_reg,ω ⟨e,he⟩=true ∧
           ∀ f∈(N_all e).erase ⟨e,he⟩,ω f=false) then P ω else 0:=by
       intro ω; rw [← ra,q0,rg,mul_comm]
     simp_rw [h1]
     rw [rq]
     refine sum_congr rfl fun e _ ↦ (ra _ _).symm
   rw [hsw]
   calc ε*(1 - (r:ℝ)*ε)*((ℰ_orig.card:ℝ) / (D:ℝ))
      =∑ _e∈ℰ_orig,(p*(1 - (r:ℝ)*ε)):=by
         simp only [p,q0,rg]; ring
     _<=∑ e∈ℰ_orig,∑ ω∈qc.filter (fun ω ↦
           ∃ he:e∈ℰ_reg,ω ⟨e,he⟩=true ∧ ∀ f∈(N_all e).erase ⟨e,he⟩,ω f=false),
           P ω:=by
         refine sum_le_sum fun e he ↦ ?_
         have he_reg:e∈ℰ_reg:=hsub he
         have hfilt:qc.filter (fun ω:{ e // e∈ℰ_reg }->Bool ↦
             ∃ he':e∈ℰ_reg,ω ⟨e,he'⟩=true ∧ ∀ f∈(N_all e).erase ⟨e,he'⟩,ω f=false) =
             qc.filter (fun ω:{ e // e∈ℰ_reg }->Bool ↦
               ω ⟨e,he_reg⟩=true ∧ ∀ f∈(N_all e).erase ⟨e,he_reg⟩,ω f=false):=by
           ext ω; simp [he_reg]
         rw [hfilt]
         have hbern_eq:∑ ω∈qc.filter (fun ω:{ e // e∈ℰ_reg }->Bool ↦
               ω ⟨e,he_reg⟩=true ∧ ∀ f∈(N_all e).erase ⟨e,he_reg⟩,ω f=false),P ω =
             p*(1 - p) ^ ((N_all e).erase ⟨e,he_reg⟩).card:=by
           convert bern_sum_one_true_rest_false p ⟨e,he_reg⟩ ((N_all e).erase ⟨e,he_reg⟩)
             (notMem_erase _ _) using 1
         rw [hbern_eq]
         have hcard:((N_all e).erase ⟨e,he_reg⟩).card<=r*D :=
           (card_erase_le).trans ((hunif e he_reg).2 ▸ hN_card_le e (hunif e he_reg).1)
         have hpow:(1 - p) ^ (r*D)<=(1 - p) ^ ((N_all e).erase ⟨e,he_reg⟩).card :=
           pow_le_pow_of_le_one (by linarith) (by linarith) hcard
         have hbern:1 - (r:ℝ)*ε<=(1 - p) ^ (r*D):=by
           have:=one_sub_mul_le_pow hp0 hp1 (r*D)
           have hmul:((r*D:ℕ):ℝ)*p=(r:ℝ)*ε:=by
             rw [Nat.cast_mul]; simp only [p]; field_simp
           rwa [hmul] at this
         exact qf (hbern.trans hpow) hp0
 have hE_E':(1 - p) ^ (r*D)*(ℰ_orig.card:ℝ)<=∑ ω,P ω*((ℰ'_of ω).card:ℝ):=by
   have hsw:∑ ω,P ω*((ℰ'_of ω).card:ℝ) =
       ∑ e∈ℰ_orig,∑ ω∈qc.filter (fun ω ↦ ∀ f∈N_all e,ω f=false),P ω:=by
     have h1:∀ ω,P ω*((ℰ'_of ω).card:ℝ) =
         ∑ e∈ℰ_orig,if (∀ f∈N_all e,ω f=false) then P ω else 0:=by
       intro ω; rw [← ra,q0,rg,mul_comm]
     simp_rw [h1]
     rw [rq]
     refine sum_congr rfl fun e _ ↦ (ra _ _).symm
   rw [hsw]
   calc (1 - p) ^ (r*D)*(ℰ_orig.card:ℝ)
      =∑ _e∈ℰ_orig,(1 - p) ^ (r*D):=by simp [mul_comm]
     _<=∑ e∈ℰ_orig,∑ ω∈qc.filter (fun ω ↦ ∀ f∈N_all e,ω f=false),P ω:=by
         refine sum_le_sum fun e he ↦ ?_
         rw [bern_sum_all_false p (N_all e)]
         have hcard:(N_all e).card<=r*D :=
           (hunif e (hsub he)).2 ▸ hN_card_le e (hunif e (hsub he)).1
         exact pow_le_pow_of_le_one (by linarith) (by linarith) hcard
 have hbad_prob:∀ v∈U,
     ∑ ω∈qc.filter (fun ω ↦ D' < X_of v ω),P ω<=η₁ / (r:ℝ):=by
   intro v hv
   let Ev:Finset (Finset α):=ℰ_reg.filter (fun e ↦ v∈e)
   have hEv_card:Ev.card=D:=hreg v hv
   let μ:ℝ:=∑ ω,P ω*(X_of v ω:ℝ)
   have hμ_eq:μ=∑ e∈Ev,(1 - p) ^ (N_all (e.erase v)).card:=by
     have h1:∀ ω,P ω*(X_of v ω:ℝ) =
         ∑ e∈Ev,if (∀ f∈N_all (e.erase v),ω f=false) then P ω else 0:=by
       intro ω
       have hcard_eq:X_of v ω=(Ev.filter (fun e ↦ ∀ f∈N_all (e.erase v),ω f=false)).card:=by
         simp only [X_of,Ev,Finset.filter_filter]
       rw [hcard_eq,← ra,q0,rg,mul_comm]
     simp only [μ]
     simp_rw [h1]
     rw [rq]
     refine sum_congr rfl fun e _ ↦ ?_
     rw [← ra,bern_sum_all_false p (N_all (e.erase v))]
   have hε_half:ε<=1 / 2:=by
     have:2<=(r:ℝ):=by exact_mod_cast hr
     nlinarith
   have hk_small:2*((r*r*Δ₂:ℕ):ℝ)*p<=1:=by
     have h1:2*((r*r*Δ₂:ℕ):ℝ)*p=2*ε*(r:ℝ) ^ 2*((Δ₂:ℝ) / (D:ℝ)):=by
       push_cast; simp only [p]; ring
     rw [h1]
     have h2:4*(r:ℝ) ^ 2*((Δ₂:ℝ) / (D:ℝ))<=1 / 4:=hβ_small.trans hη₁_le
     have h3:=qf h2 hε0.le
     have h4:2*ε*(r:ℝ) ^ 2*((Δ₂:ℝ) / (D:ℝ))<=(1 / 8)*ε:=by linarith
     linarith
   have hinv_le:((1 - p) ^ (r*r*Δ₂))⁻¹<=1+4*ε*(r:ℝ) ^ 2*((Δ₂:ℝ) / (D:ℝ)):=by
     have h:=inv_one_sub_pow_le hp0 hp_half (r*r*Δ₂) hk_small
     have h1:4*((r*r*Δ₂:ℕ):ℝ)*p=4*ε*(r:ℝ) ^ 2*((Δ₂:ℝ) / (D:ℝ)):=by
       push_cast; simp only [p]; ring
     rwa [h1] at h
   have hμ_le:μ<=(1+η₁ / 2)*D_exp:=by
     have hterm:∀ e∈Ev,(1 - p) ^ (N_all (e.erase v)).card ≤
         ((1 - p) ^ (r*r*Δ₂))⁻¹*(1 - p) ^ ((r - 1)*D):=by
       intro e he
       have he_reg:e∈ℰ_reg:=(qa.mp he).1
       have hve:v∈e:=(qa.mp he).2
       have herase_sub:e.erase v ⊆ U:=(rn v e).trans (hunif e he_reg).1
       have herase_card:(e.erase v).card=r - 1:=by
         rw [rd hve,(hunif e he_reg).2]
       have hge:=hN_card_ge (e.erase v) herase_sub
       rw [herase_card] at hge
       have hle2:(r - 1)*D<=(N_all (e.erase v)).card+r*r*Δ₂:=by
         have:(r - 1)*(r - 1)<=r*r:=Nat.mul_le_mul (Nat.sub_le r 1) (Nat.sub_le r 1)
         have:(r - 1)*(r - 1)*Δ₂<=r*r*Δ₂:=Nat.mul_le_mul_right Δ₂ this
         omega
       have hpow_le:(1 - p) ^ ((N_all (e.erase v)).card+r*r*Δ₂) ≤
           (1 - p) ^ ((r - 1)*D) :=
         pow_le_pow_of_le_one (by linarith) (by linarith) hle2
       rw [pow_add] at hpow_le
       have hpos_f:0 < (1 - p) ^ (r*r*Δ₂):=pow_pos (by linarith) _
       calc (1 - p) ^ (N_all (e.erase v)).card
          =((1 - p) ^ (r*r*Δ₂))⁻¹*((1 - p) ^ (N_all (e.erase v)).card *
               (1 - p) ^ (r*r*Δ₂)):=by field_simp
         _<=((1 - p) ^ (r*r*Δ₂))⁻¹*(1 - p) ^ ((r - 1)*D) :=
             qf hpow_le (inv_nonneg.mpr hpos_f.le)
     have h1:μ<=((1 - p) ^ (r*r*Δ₂))⁻¹*D_exp:=by
       rw [hμ_eq]
       calc ∑ e∈Ev,(1 - p) ^ (N_all (e.erase v)).card
          <=∑ _e∈Ev,(((1 - p) ^ (r*r*Δ₂))⁻¹*(1 - p) ^ ((r - 1)*D)) :=
             sum_le_sum hterm
         _=(D:ℝ)*(((1 - p) ^ (r*r*Δ₂))⁻¹*(1 - p) ^ ((r - 1)*D)):=by
             rw [q0,rg,hEv_card]
         _=((1 - p) ^ (r*r*Δ₂))⁻¹*D_exp:=by simp only [D_exp]; ring
     have hinv2:((1 - p) ^ (r*r*Δ₂))⁻¹<=1+η₁ / 2:=by
       have hmul:4*ε*(r:ℝ) ^ 2*((Δ₂:ℝ) / (D:ℝ)) ≤
           2*(r:ℝ) ^ 2*((Δ₂:ℝ) / (D:ℝ)):=by
         have hnn:0<=(r:ℝ) ^ 2*((Δ₂:ℝ) / (D:ℝ)):=by positivity
         have:=qg hε_half hnn
         linarith
       linarith
     exact h1.trans (qg hinv2 (by positivity))
   have hE_X2:∑ ω,P ω*(X_of v ω:ℝ) ^ 2 ≤
       (r:ℝ)*(Δ₂:ℝ)*(D:ℝ)+((1 - p) ^ (r*r*Δ₂))⁻¹*μ ^ 2:=by
     have hexp:∑ ω,P ω*(X_of v ω:ℝ) ^ 2 =
         ∑ e₁∈Ev,∑ e₂∈Ev,
           (1 - p) ^ (N_all (e₁.erase v) ∪ N_all (e₂.erase v)).card:=by
       have h1:∀ ω,P ω*(X_of v ω:ℝ) ^ 2 =
           ∑ e₁∈Ev,∑ e₂∈Ev,
             if (∀ f∈N_all (e₁.erase v) ∪ N_all (e₂.erase v),ω f=false) then P ω else 0:=by
         intro ω
         have hcard:(X_of v ω:ℝ)=∑ e∈Ev,if (∀ f∈N_all (e.erase v),ω f=false) then (1:ℝ) else 0:=by
           have hce:X_of v ω=(Ev.filter (fun e ↦ ∀ f∈N_all (e.erase v),ω f=false)).card:=by
             simp only [X_of,Ev,Finset.filter_filter]
           rw [hce,← ra,q0,rg,mul_one]
         rw [sq,hcard,Finset.sum_mul,Finset.mul_sum]
         refine sum_congr rfl fun e₁ _ ↦ ?_
         rw [Finset.mul_sum,Finset.mul_sum]
         refine sum_congr rfl fun e₂ _ ↦ ?_
         by_cases h1:∀ f∈N_all (e₁.erase v),ω f=false
         · by_cases h2:∀ f∈N_all (e₂.erase v),ω f=false
           · have hu:∀ f∈N_all (e₁.erase v) ∪ N_all (e₂.erase v),ω f=false:=fun f hf ↦ by
               rcases qm.mp hf with hf1 | hf2
               · exact h1 f hf1
               · exact h2 f hf2
             rw [if_pos h1,if_pos h2,if_pos hu]; ring
           · have hu:¬(∀ f∈N_all (e₁.erase v) ∪ N_all (e₂.erase v),ω f=false):=fun ha ↦
               h2 fun f hf ↦ ha f (q9 _ hf)
             rw [if_pos h1,if_neg h2,if_neg hu]; ring
         · have hu:¬(∀ f∈N_all (e₁.erase v) ∪ N_all (e₂.erase v),ω f=false):=fun ha ↦
             h1 fun f hf ↦ ha f (q8 _ hf)
           rw [if_neg h1,if_neg hu]; ring
       simp_rw [h1]
       rw [rq]
       refine sum_congr rfl fun e₁ _ ↦ ?_
       rw [rq]
       refine sum_congr rfl fun e₂ _ ↦ ?_
       rw [← ra,bern_sum_all_false p _]
     rw [hexp]
     have hterm_split:∀ e₁∈Ev,
         ∑ e₂∈Ev,(1 - p) ^ (N_all (e₁.erase v) ∪ N_all (e₂.erase v)).card ≤
           (r:ℝ)*(Δ₂:ℝ) +
           ((1 - p) ^ (r*r*Δ₂))⁻¹*(1 - p) ^ (N_all (e₁.erase v)).card*μ:=by
       intro e₁ he₁
       let Ev_ov:Finset (Finset α):=Ev.filter (fun e₂ ↦ (e₁.erase v ∩ e₂.erase v).Nonempty)
       let Ev_dj:Finset (Finset α):=Ev.filter (fun e₂ ↦ ¬(e₁.erase v ∩ e₂.erase v).Nonempty)
       have hpart:∑ e₂∈Ev,(1 - p) ^ (N_all (e₁.erase v) ∪ N_all (e₂.erase v)).card =
           ∑ e₂∈Ev_ov,(1 - p) ^ (N_all (e₁.erase v) ∪ N_all (e₂.erase v)).card +
           ∑ e₂∈Ev_dj,(1 - p) ^ (N_all (e₁.erase v) ∪ N_all (e₂.erase v)).card :=
         (qy Ev _ _).symm
       rw [hpart]
       have hov_le:∑ e₂∈Ev_ov,(1 - p) ^ (N_all (e₁.erase v) ∪ N_all (e₂.erase v)).card ≤
           (r:ℝ)*(Δ₂:ℝ):=by
         have hov_card:Ev_ov.card<=r*Δ₂:=by
           have hsub_ov:Ev_ov ⊆ (e₁.erase v).biUnion (fun u ↦ ℰ_reg.filter (fun f ↦ v∈f ∧ u∈f)):=by
             intro e₂ he₂
             obtain ⟨he₂Ev,⟨u,hu⟩⟩:=qa.mp he₂
             exact qr.mpr ⟨u,(qq.mp hu).1,
               qa.mpr ⟨(qa.mp he₂Ev).1,(qa.mp he₂Ev).2,
                 (ql.mp (qq.mp hu).2).2⟩⟩
           calc Ev_ov.card
              <=((e₁.erase v).biUnion (fun u ↦ ℰ_reg.filter (fun f ↦ v∈f ∧ u∈f))).card :=
                 qi hsub_ov
             _<=∑ u∈e₁.erase v,(ℰ_reg.filter (fun f ↦ v∈f ∧ u∈f)).card:=card_biUnion_le
             _<=∑ _u∈e₁.erase v,Δ₂:=sum_le_sum fun u hu ↦
                 hcodeg v hv u ((hunif e₁ (qa.mp he₁).1).1 (ql.mp hu).2)
                   (ql.mp hu).1.symm
             _=(e₁.erase v).card*Δ₂:=by simp
             _<=r*Δ₂:=Nat.mul_le_mul_right Δ₂
                 ((card_erase_le).trans (hunif e₁ (qa.mp he₁).1).2.le)
         calc ∑ e₂∈Ev_ov,(1 - p) ^ (N_all (e₁.erase v) ∪ N_all (e₂.erase v)).card
            <=∑ _e₂∈Ev_ov,(1:ℝ):=sum_le_sum fun _ _ ↦ pow_le_one₀ (by linarith) (by linarith)
           _=(Ev_ov.card:ℝ):=by simp
           _<=(r:ℝ)*(Δ₂:ℝ):=by exact_mod_cast hov_card
       have hdj_le:∑ e₂∈Ev_dj,(1 - p) ^ (N_all (e₁.erase v) ∪ N_all (e₂.erase v)).card ≤
           ((1 - p) ^ (r*r*Δ₂))⁻¹*(1 - p) ^ (N_all (e₁.erase v)).card*μ:=by
         have hterm_dj:∀ e₂∈Ev_dj,
             (1 - p) ^ (N_all (e₁.erase v) ∪ N_all (e₂.erase v)).card ≤
               ((1 - p) ^ (r*r*Δ₂))⁻¹*(1 - p) ^ (N_all (e₁.erase v)).card *
                 (1 - p) ^ (N_all (e₂.erase v)).card:=by
           intro e₂ he₂
           have he₂Ev:e₂∈Ev:=(qa.mp he₂).1
           have hdisj12:Disjoint (e₁.erase v) (e₂.erase v) :=
             Finset.disjoint_iff_inter_eq_empty.mpr
               (Finset.not_nonempty_iff_eq_empty.mp (qa.mp he₂).2)
           have hinter_le:(N_all (e₁.erase v) ∩ N_all (e₂.erase v)).card<=r*r*Δ₂:=by
             have hsubI:(N_all (e₁.erase v) ∩ N_all (e₂.erase v)).image Subtype.val ⊆
                 ((e₁.erase v) ×ˢ (e₂.erase v)).biUnion
                   (fun q ↦ ℰ_reg.filter (fun f ↦ q.1∈f ∧ q.2∈f)):=by
               intro f hf
               obtain ⟨f',hf',rfl⟩:=qh.mp hf
               obtain ⟨hf1,hf2⟩:=qq.mp hf'
               obtain ⟨u₁,hu₁⟩:=(qa.mp hf1).2
               obtain ⟨u₂,hu₂⟩:=(qa.mp hf2).2
               exact qr.mpr ⟨(u₁,u₂),mem_product.mpr ⟨(qq.mp hu₁).2,(qq.mp hu₂).2⟩,
                 qa.mpr ⟨f'.2,(qq.mp hu₁).1,(qq.mp hu₂).1⟩⟩
             calc (N_all (e₁.erase v) ∩ N_all (e₂.erase v)).card
                =((N_all (e₁.erase v) ∩ N_all (e₂.erase v)).image Subtype.val).card :=
                   (Finset.card_image_of_injective _ Subtype.val_injective).symm
               _<=(((e₁.erase v) ×ˢ (e₂.erase v)).biUnion
                     (fun q ↦ ℰ_reg.filter (fun f ↦ q.1∈f ∧ q.2∈f))).card:=qi hsubI
               _<=∑ q∈(e₁.erase v) ×ˢ (e₂.erase v),
                     (ℰ_reg.filter (fun f ↦ q.1∈f ∧ q.2∈f)).card:=card_biUnion_le
               _<=∑ _q∈(e₁.erase v) ×ˢ (e₂.erase v),Δ₂:=by
                   refine sum_le_sum fun q hq ↦ ?_
                   have hq1:=(mem_product.mp hq).1
                   have hq2:=(mem_product.mp hq).2
                   have hqne:q.1 ≠ q.2:=fun h ↦ qb.mp hdisj12 hq1 (h ▸ hq2)
                   exact hcodeg q.1 ((hunif e₁ (qa.mp he₁).1).1 (ql.mp hq1).2)
                     q.2 ((hunif e₂ (qa.mp he₂Ev).1).1 (ql.mp hq2).2) hqne
               _=(e₁.erase v).card*(e₂.erase v).card*Δ₂:=by simp [card_product]
               _<=r*r*Δ₂:=Nat.mul_le_mul_right Δ₂ (Nat.mul_le_mul
                   ((card_erase_le).trans (hunif e₁ (qa.mp he₁).1).2.le)
                   ((card_erase_le).trans (hunif e₂ (qa.mp he₂Ev).1).2.le))
           have hcard_u:(N_all (e₁.erase v)).card+(N_all (e₂.erase v)).card ≤
               (N_all (e₁.erase v) ∪ N_all (e₂.erase v)).card+r*r*Δ₂:=by
             have:=Finset.card_union_add_card_inter (N_all (e₁.erase v)) (N_all (e₂.erase v))
             omega
           have hpow_le:(1 - p) ^ ((N_all (e₁.erase v) ∪ N_all (e₂.erase v)).card+r*r*Δ₂) ≤
               (1 - p) ^ ((N_all (e₁.erase v)).card+(N_all (e₂.erase v)).card) :=
             pow_le_pow_of_le_one (by linarith) (by linarith) hcard_u
           rw [pow_add,pow_add] at hpow_le
           have hpos_f:0 < (1 - p) ^ (r*r*Δ₂):=pow_pos (by linarith) _
           calc (1 - p) ^ (N_all (e₁.erase v) ∪ N_all (e₂.erase v)).card
              =((1 - p) ^ (r*r*Δ₂))⁻¹ *
                   ((1 - p) ^ (N_all (e₁.erase v) ∪ N_all (e₂.erase v)).card *
                     (1 - p) ^ (r*r*Δ₂)):=by field_simp
             _<=((1 - p) ^ (r*r*Δ₂))⁻¹ *
                   ((1 - p) ^ (N_all (e₁.erase v)).card*(1 - p) ^ (N_all (e₂.erase v)).card) :=
                 qf hpow_le (inv_nonneg.mpr hpos_f.le)
             _=_:=by ring
         calc ∑ e₂∈Ev_dj,(1 - p) ^ (N_all (e₁.erase v) ∪ N_all (e₂.erase v)).card
            <=∑ e₂∈Ev_dj,(((1 - p) ^ (r*r*Δ₂))⁻¹*(1 - p) ^ (N_all (e₁.erase v)).card *
                 (1 - p) ^ (N_all (e₂.erase v)).card):=sum_le_sum hterm_dj
           _<=∑ e₂∈Ev,(((1 - p) ^ (r*r*Δ₂))⁻¹*(1 - p) ^ (N_all (e₁.erase v)).card *
                 (1 - p) ^ (N_all (e₂.erase v)).card) :=
               sum_le_sum_of_subset_of_nonneg (qj _ _)
                 (fun _ _ _ ↦ by positivity)
           _=((1 - p) ^ (r*r*Δ₂))⁻¹*(1 - p) ^ (N_all (e₁.erase v)).card*μ:=by
               rw [← Finset.mul_sum,← hμ_eq]
       exact add_le_add hov_le hdj_le
     calc ∑ e₁∈Ev,∑ e₂∈Ev,(1 - p) ^ (N_all (e₁.erase v) ∪ N_all (e₂.erase v)).card
        <=∑ e₁∈Ev,((r:ℝ)*(Δ₂:ℝ) +
             ((1 - p) ^ (r*r*Δ₂))⁻¹*(1 - p) ^ (N_all (e₁.erase v)).card*μ) :=
           sum_le_sum hterm_split
       _=(D:ℝ)*((r:ℝ)*(Δ₂:ℝ)) +
           ((1 - p) ^ (r*r*Δ₂))⁻¹*(∑ e₁∈Ev,(1 - p) ^ (N_all (e₁.erase v)).card)*μ:=by
           rw [Finset.sum_add_distrib,q0,rg,hEv_card,
             ← Finset.sum_mul,← Finset.mul_sum]
       _=(r:ℝ)*(Δ₂:ℝ)*(D:ℝ)+((1 - p) ^ (r*r*Δ₂))⁻¹*μ ^ 2:=by
           rw [← hμ_eq]; ring
   have hμ_le_D:μ<=(D:ℝ):=by
     rw [hμ_eq]
     calc ∑ e∈Ev,(1 - p) ^ (N_all (e.erase v)).card
        <=∑ _e∈Ev,(1:ℝ):=sum_le_sum fun _ _ ↦ pow_le_one₀ (by linarith) (by linarith)
       _=(D:ℝ):=by simp [hEv_card]
   have hμ_nn:0<=μ:=by
     rw [hμ_eq]; exact sum_nonneg fun _ _ ↦ pow_nonneg (by linarith) _
   have hvar:∑ ω,P ω*((X_of v ω:ℝ) - μ) ^ 2 ≤
       ((r:ℝ)+(r:ℝ) ^ 2)*((Δ₂:ℝ) / (D:ℝ))*(D:ℝ) ^ 2:=by
     have hid:∑ ω,P ω*((X_of v ω:ℝ) - μ) ^ 2 =
         ∑ ω,P ω*(X_of v ω:ℝ) ^ 2 - μ ^ 2:=by
       have h1:∀ ω,P ω*((X_of v ω:ℝ) - μ) ^ 2 =
           P ω*(X_of v ω:ℝ) ^ 2 - 2*μ*(P ω*(X_of v ω:ℝ))+μ ^ 2*P ω:=fun ω ↦ by ring
       simp_rw [h1]
       rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,
         hP_sum]
       change ∑ ω,P ω*(X_of v ω:ℝ) ^ 2 - 2*μ*μ+μ ^ 2*1=_
       ring
     rw [hid]
     have hε_q:4*ε<=1:=by
       have:2<=(r:ℝ):=by exact_mod_cast hr
       nlinarith
     have hdiff_inv:((1 - p) ^ (r*r*Δ₂))⁻¹ - 1<=(r:ℝ) ^ 2*((Δ₂:ℝ) / (D:ℝ)):=by
       have:0<=(r:ℝ) ^ 2*((Δ₂:ℝ) / (D:ℝ)):=by positivity
       nlinarith
     have hμ2:μ ^ 2<=(D:ℝ) ^ 2:=pow_le_pow_left₀ hμ_nn hμ_le_D 2
     have h1:(((1 - p) ^ (r*r*Δ₂))⁻¹ - 1)*μ ^ 2 ≤
         ((r:ℝ) ^ 2*((Δ₂:ℝ) / (D:ℝ)))*(D:ℝ) ^ 2 :=
       mul_le_mul hdiff_inv hμ2 (sq_nonneg μ) (by positivity)
     have h2:(r:ℝ)*(Δ₂:ℝ)*(D:ℝ)=(r:ℝ)*((Δ₂:ℝ) / (D:ℝ))*(D:ℝ) ^ 2:=by
       field_simp
     linarith
   have hgap:(η₁ / 4)*(D:ℝ)<=(D':ℝ) - μ:=by
     have hD'_lo:(1+η₁)*D_exp<=(D':ℝ):=hD'_arg ▸ Nat.le_ceil _
     nlinarith
   have hcheb:((η₁ / 4)*(D:ℝ)) ^ 2 *
       ∑ ω∈qc.filter (fun ω ↦ D' < X_of v ω),P ω ≤
       ∑ ω,P ω*((X_of v ω:ℝ) - μ) ^ 2:=by
     rw [Finset.mul_sum]
     calc ∑ ω∈qc.filter (fun ω ↦ D' < X_of v ω),((η₁ / 4)*(D:ℝ)) ^ 2*P ω
        <=∑ ω∈qc.filter (fun ω ↦ D' < X_of v ω),P ω*((X_of v ω:ℝ) - μ) ^ 2:=by
           refine sum_le_sum fun ω hω ↦ ?_
           have hlt:(D':ℝ) < (X_of v ω:ℝ):=by exact_mod_cast (qa.mp hω).2
           have hle_sq:((η₁ / 4)*(D:ℝ)) ^ 2<=((X_of v ω:ℝ) - μ) ^ 2 :=
             pow_le_pow_left₀ (by positivity) (by linarith) 2
           rw [mul_comm (P ω)]
           exact qg hle_sq (hP_nn ω)
       _<=∑ ω,P ω*((X_of v ω:ℝ) - μ) ^ 2 :=
           sum_le_sum_of_subset_of_nonneg (subset_univ _)
             (fun ω _ _ ↦ mul_nonneg (hP_nn ω) (sq_nonneg _))
   have hcomb:=hcheb.trans hvar
   have hpos_den:0 < ((η₁ / 4)*(D:ℝ)) ^ 2:=by positivity
   have hdiv:∑ ω∈qc.filter (fun ω ↦ D' < X_of v ω),P ω ≤
       (((r:ℝ)+(r:ℝ) ^ 2)*((Δ₂:ℝ) / (D:ℝ))*(D:ℝ) ^ 2) /
         (((η₁ / 4)*(D:ℝ)) ^ 2):=(le_div_iff₀' hpos_den).mpr hcomb
   have hsimp:(((r:ℝ)+(r:ℝ) ^ 2)*((Δ₂:ℝ) / (D:ℝ))*(D:ℝ) ^ 2) /
       (((η₁ / 4)*(D:ℝ)) ^ 2) =
       16*((r:ℝ)+(r:ℝ) ^ 2)*((Δ₂:ℝ) / (D:ℝ)) / η₁ ^ 2:=by
     field_simp; ring
   rw [hsimp] at hdiv
   refine hdiv.trans ?_
   rw [div_le_div_iff₀ (sq_pos_of_pos hη₁0) hr_pos]
   nlinarith
 have hE_lost:∑ ω,P ω*((ℰ'_of ω \ ℰ_rem_of ω).card:ℝ)<=η₁*(ℰ_orig.card:ℝ):=by
   have hdet:∀ ω,((ℰ'_of ω \ ℰ_rem_of ω).card:ℝ) ≤
       ∑ v∈U,if D' < X_of v ω then ((ℰ_orig.filter (fun e ↦ v∈e)).card:ℝ) else 0:=by
     intro ω
     have hsub_l:ℰ'_of ω \ ℰ_rem_of ω ⊆
         (B_of ω).biUnion (fun v ↦ ℰ_orig.filter (fun e ↦ v∈e)):=by
       intro e he
       obtain ⟨he',hnot⟩:=qk.mp he
       have he_orig:e∈ℰ_orig:=(qa.mp he').1
       have hnd:¬Disjoint e (B_of ω):=fun hd ↦ hnot (qa.mpr ⟨he',hd⟩)
       rw [Finset.not_disjoint_iff] at hnd
       obtain ⟨v,hve,hvB⟩:=hnd
       exact qr.mpr ⟨v,hvB,qa.mpr ⟨he_orig,hve⟩⟩
     have hcard_l:(ℰ'_of ω \ ℰ_rem_of ω).card ≤
         ∑ v∈B_of ω,(ℰ_orig.filter (fun e ↦ v∈e)).card :=
       (qi hsub_l).trans card_biUnion_le
     have hcard_r:((ℰ'_of ω \ ℰ_rem_of ω).card:ℝ) ≤
         ∑ v∈B_of ω,((ℰ_orig.filter (fun e ↦ v∈e)).card:ℝ):=by exact_mod_cast hcard_l
     rwa [ra] at hcard_r
   calc ∑ ω,P ω*((ℰ'_of ω \ ℰ_rem_of ω).card:ℝ)
      <=∑ ω,P ω*(∑ v∈U,if D' < X_of v ω then ((ℰ_orig.filter (fun e ↦ v∈e)).card:ℝ) else 0) :=
         sum_le_sum fun ω _ ↦ qf (hdet ω) (hP_nn ω)
     _=∑ v∈U,((ℰ_orig.filter (fun e ↦ v∈e)).card:ℝ) *
           ∑ ω∈qc.filter (fun ω ↦ D' < X_of v ω),P ω:=by
         simp_rw [Finset.mul_sum]
         rw [rq]
         refine sum_congr rfl fun v _ ↦ ?_
         rw [ra]
         refine sum_congr rfl fun ω _ ↦ by split_ifs <;> ring
     _<=∑ v∈U,((ℰ_orig.filter (fun e ↦ v∈e)).card:ℝ)*(η₁ / (r:ℝ)) :=
         sum_le_sum fun v hv ↦ qf (hbad_prob v hv) (q1 _)
     _=(η₁ / (r:ℝ))*∑ v∈U,((ℰ_orig.filter (fun e ↦ v∈e)).card:ℝ):=by
         rw [← Finset.sum_mul,mul_comm]
     _=(η₁ / (r:ℝ))*((r:ℝ)*(ℰ_orig.card:ℝ)):=by
         congr 1
         have hdc:∑ v∈U,(ℰ_orig.filter (fun e ↦ v∈e)).card=r*ℰ_orig.card:=by
           calc ∑ v∈U,(ℰ_orig.filter (fun e ↦ v∈e)).card
              =∑ v∈U,∑ e∈ℰ_orig,if v∈e then 1 else 0:=by
                 refine sum_congr rfl fun v _ ↦ by
                   rw [← ra,q0,smul_eq_mul,mul_one]
             _=∑ e∈ℰ_orig,∑ v∈U,if v∈e then 1 else 0:=rq
             _=∑ e∈ℰ_orig,r:=by
                 refine sum_congr rfl fun e he ↦ ?_
                 rw [← ra,q0,smul_eq_mul,mul_one]
                 have hesub:=(hunif e (hsub he)).1
                 have heq:U.filter (fun v ↦ v∈e)=e:=by
                   ext v; simp only [qa]; exact ⟨fun h ↦ h.2,fun h ↦ ⟨hesub h,h⟩⟩
                 rw [heq,(hunif e (hsub he)).2]
             _=r*ℰ_orig.card:=by simp [mul_comm]
         exact_mod_cast hdc
     _=η₁*(ℰ_orig.card:ℝ):=by field_simp
 have hE_rem:((1 - p) ^ (r*D) - η₁)*(ℰ_orig.card:ℝ) ≤
     ∑ ω,P ω*((ℰ_rem_of ω).card:ℝ):=by
   have hcard_diff:∀ ω,((ℰ'_of ω).card:ℝ) - ((ℰ'_of ω \ ℰ_rem_of ω).card:ℝ) =
       ((ℰ_rem_of ω).card:ℝ):=by
     intro ω
     have:=Finset.card_sdiff_add_card_eq_card (qj (fun e ↦ Disjoint e (B_of ω)) (ℰ'_of ω))
     have:((ℰ'_of ω \ ℰ_rem_of ω).card:ℝ)+((ℰ_rem_of ω).card:ℝ)=((ℰ'_of ω).card:ℝ):=by
       exact_mod_cast this
     linarith
   have hsum_eq:∑ ω,P ω*((ℰ_rem_of ω).card:ℝ) =
       ∑ ω,P ω*((ℰ'_of ω).card:ℝ) - ∑ ω,P ω*((ℰ'_of ω \ ℰ_rem_of ω).card:ℝ):=by
     rw [← Finset.sum_sub_distrib]
     refine sum_congr rfl fun ω _ ↦ by rw [← hcard_diff ω]; ring
   linarith
 have hratio:1 - ε - 4*η₁<=((1 - p) ^ (r*D) - η₁)*(D:ℝ) / (D':ℝ):=by
   have hsplit_pow:(1 - p) ^ (r*D)=(1 - p) ^ D*(1 - p) ^ ((r - 1)*D):=by
     rw [← pow_add]; congr 1
     have:D+(r - 1)*D=(1+(r - 1))*D:=by ring
     rw [this,Nat.add_sub_cancel' (by omega:1<=r)]
   have h1pD:1 - ε<=(1 - p) ^ D:=by
     have:=one_sub_mul_le_pow hp0 hp1 D
     have hmul:(D:ℝ)*p=ε:=by simp only [p]; field_simp
     rwa [hmul] at this
   have hnum:(1 - ε - 2*η₁)*D_exp<=((1 - p) ^ (r*D) - η₁)*(D:ℝ):=by
     rw [hsplit_pow]
     have h1:(1 - p) ^ D*(1 - p) ^ ((r - 1)*D)*(D:ℝ) - η₁*(D:ℝ) =
         (1 - p) ^ D*D_exp - η₁*(D:ℝ):=by simp only [D_exp]; ring
     have h2:η₁*(D:ℝ)<=2*η₁*D_exp:=by nlinarith
     nlinarith
   have h3:(1 - ε - 4*η₁)*(1+2*η₁)<=1 - ε - 2*η₁:=by
     have:ε<=1 / 4:=by
       have:2<=(r:ℝ):=by exact_mod_cast hr
       nlinarith
     nlinarith
   rw [le_div_iff₀ hD'_pos]
   by_cases hneg:0<=1 - ε - 4*η₁
   · calc (1 - ε - 4*η₁)*(D':ℝ)
        <=(1 - ε - 4*η₁)*((1+2*η₁)*D_exp):=qf hD'_le hneg
       _=((1 - ε - 4*η₁)*(1+2*η₁))*D_exp:=by ring
       _<=(1 - ε - 2*η₁)*D_exp:=qg h3 (by positivity)
       _<=((1 - p) ^ (r*D) - η₁)*(D:ℝ):=hnum
   · push Not at hneg
     have hle1:(1 - ε - 4*η₁)*(D':ℝ)<=0 :=
       mul_nonpos_of_nonpos_of_nonneg hneg.le hD'_pos.le
     have h1prD:1 - (r:ℝ)*ε<=(1 - p) ^ (r*D):=by
       have:=one_sub_mul_le_pow hp0 hp1 (r*D)
       have hmul:((r*D:ℕ):ℝ)*p=(r:ℝ)*ε:=by
         rw [Nat.cast_mul]; simp only [p]; field_simp
       rwa [hmul] at this
     have hrhs_nn:0<=((1 - p) ^ (r*D) - η₁)*(D:ℝ) :=
       mul_nonneg (by linarith) hD_pos.le
     exact hle1.trans hrhs_nn
 let target:ℝ :=
   (ε*(1 - (r:ℝ)*ε)+c_next*(1 - ε - 4*η₁))*((ℰ_orig.card:ℝ) / (D:ℝ))
 have hE_total:target ≤
     ∑ ω,P ω*(((ℳ₁_of ω).card:ℝ)+c_next*(((ℰ_rem_of ω).card:ℝ) / (D':ℝ))):=by
   have h1:∑ ω,P ω*(((ℳ₁_of ω).card:ℝ)+c_next*(((ℰ_rem_of ω).card:ℝ) / (D':ℝ))) =
       ∑ ω,P ω*((ℳ₁_of ω).card:ℝ) +
       (c_next / (D':ℝ))*∑ ω,P ω*((ℰ_rem_of ω).card:ℝ):=by
     simp_rw [mul_add,Finset.sum_add_distrib]
     congr 1
     rw [Finset.mul_sum]
     refine sum_congr rfl fun ω _ ↦ by ring
   rw [h1]
   have h2:c_next*(1 - ε - 4*η₁)*((ℰ_orig.card:ℝ) / (D:ℝ)) ≤
       (c_next / (D':ℝ))*(((1 - p) ^ (r*D) - η₁)*(ℰ_orig.card:ℝ)):=by
     have hmul:=qf
       (qg hratio (div_nonneg (q1 ℰ_orig.card) hD_pos.le)) hc_nn
     have hrew:c_next*(((1 - p) ^ (r*D) - η₁)*(D:ℝ) / (D':ℝ) *
         ((ℰ_orig.card:ℝ) / (D:ℝ))) =
         (c_next / (D':ℝ))*(((1 - p) ^ (r*D) - η₁)*(ℰ_orig.card:ℝ)):=by
       field_simp
     linarith
   have h3:(c_next / (D':ℝ))*(((1 - p) ^ (r*D) - η₁)*(ℰ_orig.card:ℝ)) ≤
       (c_next / (D':ℝ))*∑ ω,P ω*((ℰ_rem_of ω).card:ℝ) :=
     qf hE_rem (div_nonneg hc_nn hD'_pos.le)
   simp only [target]
   linarith
 have hex_ω:∃ ω,target ≤
     ((ℳ₁_of ω).card:ℝ)+c_next*(((ℰ_rem_of ω).card:ℝ) / (D':ℝ)):=by
   by_contra hall
   push Not at hall
   have hlt:∑ ω,P ω*(((ℳ₁_of ω).card:ℝ)+c_next*(((ℰ_rem_of ω).card:ℝ) / (D':ℝ))) <
       target:=by
     have hle_t:∑ ω,P ω*(((ℳ₁_of ω).card:ℝ)+c_next*(((ℰ_rem_of ω).card:ℝ) / (D':ℝ))) ≤
         ∑ ω,P ω*target:=sum_le_sum fun ω _ ↦ qf (hall ω).le (hP_nn ω)
     have hstrict:∃ ω,0 < P ω:=by
       by_contra h0
       push Not at h0
       have:∑ ω,P ω<=0:=sum_nonpos fun ω _ ↦ h0 ω
       linarith
     obtain ⟨ω₁,hω₁⟩:=hstrict
     have hlt_s:∑ ω,P ω*(((ℳ₁_of ω).card:ℝ)+c_next*(((ℰ_rem_of ω).card:ℝ) / (D':ℝ))) <
         ∑ ω,P ω*target :=
       Finset.sum_lt_sum (fun ω _ ↦ qf (hall ω).le (hP_nn ω))
         ⟨ω₁,mem_univ ω₁,mul_lt_mul_of_pos_left (hall ω₁) hω₁⟩
     rwa [← Finset.sum_mul,hP_sum,one_mul] at hlt_s
   linarith
 obtain ⟨ω₀,hω₀⟩:=hex_ω
 refine ⟨ℳ₁_of ω₀,ℰ_rem_of ω₀,qj _ _,(qj _ _).trans (qj _ _),
   ?_,?_,?_,hD'_ge,hω₀⟩
 ·
   intro e₁ he₁ e₂ he₂ hne
   obtain ⟨he₁_reg,hω₁,hiso₁⟩:=(qa.mp he₁).2
   obtain ⟨he₂_reg,hω₂,_⟩:=(qa.mp he₂).2
   rw [qb]
   intro v hv₁ hv₂
   have hf_mem:(⟨e₂,he₂_reg⟩:{ e // e∈ℰ_reg })∈(N_all e₁).erase ⟨e₁,he₁_reg⟩ :=
     ql.mpr ⟨fun h ↦ hne (congrArg Subtype.val h).symm,
       qa.mpr ⟨mem_univ _,⟨v,qq.mpr ⟨hv₂,hv₁⟩⟩⟩⟩
   have:=hiso₁ ⟨e₂,he₂_reg⟩ hf_mem
   rw [hω₂] at this
   exact Bool.noConfusion this
 ·
   intro e₁ he₁ e₂ he₂
   obtain ⟨he₁_reg,hω₁,_⟩:=(qa.mp he₁).2
   have hrem2:=(qa.mp (qa.mp he₂).1).2
   rw [qb]
   intro v hv₁ hv₂
   have hf_mem:(⟨e₁,he₁_reg⟩:{ e // e∈ℰ_reg })∈N_all e₂ :=
     qa.mpr ⟨mem_univ _,⟨v,qq.mpr ⟨hv₁,hv₂⟩⟩⟩
   have:=hrem2 ⟨e₁,he₁_reg⟩ hf_mem
   rw [hω₁] at this
   exact Bool.noConfusion this
 ·
   intro v hv
   by_cases hvB:v∈B_of ω₀
   · have hemp:(ℰ_rem_of ω₀).filter (fun e ↦ v∈e)=∅:=by
       rw [eq_empty_iff_forall_notMem]
       intro e he
       obtain ⟨her,hve⟩:=qa.mp he
       exact qb.mp (qa.mp her).2 hve hvB
     simp [hemp]
   · have hle_X:X_of v ω₀<=D':=by
       by_contra hgt; push Not at hgt
       exact hvB (qa.mpr ⟨hv,hgt⟩)
     have hsub_X:(ℰ_rem_of ω₀).filter (fun e ↦ v∈e) ⊆
         ℰ_reg.filter (fun e ↦ v∈e ∧ ∀ f∈N_all (e.erase v),ω₀ f=false):=by
       intro e he
       obtain ⟨her,hve⟩:=qa.mp he
       have he':=(qa.mp her).1
       refine qa.mpr ⟨hsub (qa.mp he').1,hve,fun f hf ↦ ?_⟩
       apply (qa.mp he').2 f
       obtain ⟨u,hu⟩:=(qa.mp hf).2
       exact qa.mpr ⟨mem_univ f,⟨u,qq.mpr ⟨(qq.mp hu).1,
         (ql.mp (qq.mp hu).2).2⟩⟩⟩
     exact (qi hsub_X).trans hle_X
lemma nibble_T_rounds (r:ℕ) (hr:2<=r) (ε:ℝ) (hε0:0 < ε) (hε_small:4*(r:ℝ)*ε<=1)
   (T:ℕ) :
   let η₁:ℝ:=ε ^ 2
   let c_T:ℝ:=(ε*(1 - (r:ℝ)*ε)) / (ε+4*η₁)*(1 - (1 - ε - 4*η₁) ^ T)
   ∃ β:ℝ,0 < β ∧ ∃ D₀:ℕ,1<=D₀ ∧
     ∀ {α:Type*} [DecidableEq α] (U:Finset α) (ℰ:Finset (Finset α)) (D:ℕ),
       D₀<=D →
       (∀ e∈ℰ,e ⊆ U ∧ e.card=r) →
       (∀ x∈U,(ℰ.filter (fun e ↦ x∈e)).card<=D) →
       (∀ x∈U,∀ y∈U,x ≠ y->((ℰ.filter (fun e ↦ x∈e ∧ y∈e)).card:ℝ)<=β*(D:ℝ)) →
       ∃ ℳ:Finset (Finset α),ℳ ⊆ ℰ ∧
         (∀ e₁∈ℳ,∀ e₂∈ℳ,e₁ ≠ e₂->Disjoint e₁ e₂) ∧
         c_T*((ℰ.card:ℝ) / (D:ℝ))<=(ℳ.card:ℝ):=by
 have hr_pos:(0:ℝ) < (r:ℝ):=by exact_mod_cast (show 0 < r by omega)
 have hε_le_q:ε<=1 / 8:=by
   have:2<=(r:ℝ):=by exact_mod_cast hr
   nlinarith
 let η₁:ℝ:=ε ^ 2
 have hη₁0:0 < η₁:=sq_pos_of_pos hε0
 have hη₁_le:η₁<=1 / 4:=by simp only [η₁]; nlinarith
 induction T with
 | zero =>
   refine ⟨1,zero_lt_one,1,le_rfl,fun U ℰ D _ _ _ _ ↦ ⟨∅,empty_subset _,by simp,by simp⟩⟩
 | succ T ih =>
   obtain ⟨β_T,hβ_T0,D_T,hD_T1,hIH⟩:=ih
   let c_T:ℝ:=(ε*(1 - (r:ℝ)*ε)) / (ε+4*η₁)*(1 - (1 - ε - 4*η₁) ^ T)
   have hc_T_nn:0<=c_T:=by
     have h1:0<=1 - (r:ℝ)*ε:=by nlinarith
     have h2:(1 - ε - 4*η₁) ^ T<=1:=pow_le_one₀ (by simp only [η₁]; nlinarith)
       (by simp only [η₁]; nlinarith)
     exact mul_nonneg (div_nonneg (mul_nonneg hε0.le h1) (by positivity)) (by linarith)
   let β_raw:ℝ:=min (β_T / 4) (min (η₁ / (8*(r:ℝ) ^ 2))
     (η₁ ^ 3 / (64*((r:ℝ)+(r:ℝ) ^ 2)*(r:ℝ))))
   have hβ0:0 < β_raw:=lt_min (by positivity) (lt_min (by positivity) (by positivity))
   let D₀:ℕ:=max (max (2*D_T) (Nat.ceil (2 / η₁))) (Nat.ceil (1 / β_raw))
   have hD₀1:1<=D₀:=le_trans (by omega:1<=2*D_T)
     (le_trans (le_max_left _ _) (le_max_left _ _))
   refine ⟨β_raw,hβ0,D₀,hD₀1,fun {α} _ U ℰ D hD hunif hdeg hcodeg ↦ ?_⟩
   have hD1:1<=D:=hD₀1.trans hD
   have hD_pos:(0:ℝ) < (D:ℝ):=by exact_mod_cast (show 0 < D by omega)
   let Δ₂:ℕ:=Nat.floor (β_raw*(D:ℝ))
   have hΔ₂_le:(Δ₂:ℝ)<=β_raw*(D:ℝ):=Nat.floor_le (by positivity)
   have hcodeg_nat:∀ x∈U,∀ y∈U,x ≠ y->(ℰ.filter (fun e ↦ x∈e ∧ y∈e)).card<=Δ₂ :=
     fun x hx y hy hxy ↦ Nat.le_floor (hcodeg x hx y hy hxy)
   obtain ⟨p_prime,hp_fact,ℰ_orig,ℰ_reg,hsub_or,hunif_reg,hreg_deg,hreg_codeg,
     hcard_orig,hpigeon⟩:=regularize_hypergraph U ℰ r D Δ₂ hr hD1 hunif hdeg hcodeg_nat
   let W:Finset (Fin r × ZMod p_prime):=qc
   have h1_le_βD:1<=β_raw*(D:ℝ):=by
     have h1:1 / β_raw<=(D:ℝ) :=
       (Nat.le_ceil _).trans (by exact_mod_cast (re _ _).trans hD)
     have:=(div_le_iff₀ hβ0).mp h1
     linarith
   have hΔ₂_reg_le:((max Δ₂ 1:ℕ):ℝ) / (D:ℝ)<=2*β_raw:=by
     have hmax:((max Δ₂ 1:ℕ):ℝ)<=2*β_raw*(D:ℝ):=by
       rw [Nat.cast_max]; simp only [Nat.cast_one]
       exact max_le (by linarith) (by linarith)
     exact (div_le_iff₀ hD_pos).mpr hmax
   have hβ_small':4*(r:ℝ) ^ 2*(((max Δ₂ 1:ℕ):ℝ) / (D:ℝ))<=η₁:=by
     have h1:β_raw<=η₁ / (8*(r:ℝ) ^ 2):=(rf _ _).trans (min_le_left _ _)
     have h2:8*(r:ℝ) ^ 2*β_raw<=η₁:=by
       have:=(le_div_iff₀ (by positivity:(0:ℝ) < 8*(r:ℝ) ^ 2)).mp h1
       linarith
     have h3:=qf hΔ₂_reg_le (by positivity:(0:ℝ)<=4*(r:ℝ) ^ 2)
     linarith
   have hβ_cheb':32*((r:ℝ)+(r:ℝ) ^ 2)*(((max Δ₂ 1:ℕ):ℝ) / (D:ℝ))*(r:ℝ)<=η₁ ^ 3:=by
     have h1:β_raw<=η₁ ^ 3 / (64*((r:ℝ)+(r:ℝ) ^ 2)*(r:ℝ)) :=
       (rf _ _).trans (rf _ _)
     have h2:64*((r:ℝ)+(r:ℝ) ^ 2)*(r:ℝ)*β_raw<=η₁ ^ 3:=by
       have:=(le_div_iff₀ (by positivity:(0:ℝ) < 64*((r:ℝ)+(r:ℝ) ^ 2)*(r:ℝ))).mp h1
       linarith
     have h3:=qf hΔ₂_reg_le
       (by positivity:(0:ℝ)<=32*((r:ℝ)+(r:ℝ) ^ 2)*(r:ℝ))
     linarith
   have hD_η':2<=η₁*(D:ℝ):=by
     have h1:2 / η₁<=(D:ℝ) :=
       (Nat.le_ceil _).trans (by exact_mod_cast ((re _ _).trans (le_max_left _ _)).trans hD)
     have:=(div_le_iff₀ hη₁0).mp h1
     linarith
   obtain ⟨ℳ₁,ℰ_rem,hℳ₁_sub,hℰ_rem_sub,hℳ₁_disj,hdisj_12,hdeg_rem,hD'_ge,hgain⟩ :=
     nibble_one_step (W ×ˢ U) ℰ_orig ℰ_reg r D (max Δ₂ 1) ε η₁ c_T hr hD1 hε0 hε_small
       hη₁0 hη₁_le hc_T_nn hβ_small' hβ_cheb' hD_η' hsub_or hunif_reg hreg_deg hreg_codeg
   let D':ℕ:=Nat.ceil ((1+η₁)*(1 - ε / (D:ℝ)) ^ ((r - 1)*D)*(D:ℝ))
   have hD'_ge_DT:D_T<=D':=by
     have h2DT:2*D_T<=D:=((le_max_left _ _).trans (le_max_left _ _)).trans hD
     have h2DT_r:(D_T:ℝ)<=(D:ℝ) / 2:=by
       have:(2*D_T:ℝ)<=(D:ℝ):=by exact_mod_cast h2DT
       linarith
     exact_mod_cast h2DT_r.trans hD'_ge
   have hcodeg_rem:∀ v₁∈W ×ˢ U,∀ v₂∈W ×ˢ U,v₁ ≠ v₂ →
       ((ℰ_rem.filter (fun e ↦ v₁∈e ∧ v₂∈e)).card:ℝ)<=β_T*(D':ℝ):=by
     intro v₁ hv₁ v₂ hv₂ hne
     have h1:(ℰ_rem.filter (fun e ↦ v₁∈e ∧ v₂∈e)).card<=max Δ₂ 1 :=
       (qi (filter_subset_filter _ (hℰ_rem_sub.trans hsub_or))).trans
         (hreg_codeg v₁ hv₁ v₂ hv₂ hne)
     have h2:((max Δ₂ 1:ℕ):ℝ)<=2*β_raw*(D:ℝ):=(div_le_iff₀ hD_pos).mp hΔ₂_reg_le
     have h3:2*β_raw*(D:ℝ)<=β_T*(D':ℝ):=by
       have hβ_le:β_raw<=β_T / 4:=min_le_left _ _
       nlinarith
     exact (by exact_mod_cast h1:((ℰ_rem.filter _).card:ℝ)<=((max Δ₂ 1:ℕ):ℝ)).trans
       (h2.trans h3)
   obtain ⟨ℳ₂,hℳ₂_sub,hℳ₂_disj,hℳ₂_card⟩ :=
     hIH (W ×ˢ U) ℰ_rem D' hD'_ge_DT
       (fun e he ↦ hunif_reg e (hsub_or (hℰ_rem_sub he))) hdeg_rem hcodeg_rem
   have hdisj_M12:Disjoint ℳ₁ ℳ₂:=by
     rw [qb]
     intro e he₁ he₂
     have hd:=hdisj_12 e he₁ e (hℳ₂_sub he₂)
     have hne:e.Nonempty:=card_pos.mp (by have:=(hunif_reg e (hsub_or (hℳ₁_sub he₁))).2; omega)
     obtain ⟨v,hv⟩:=hne
     exact qb.mp hd hv hv
   have hM12_disj:∀ e₁∈ℳ₁ ∪ ℳ₂,∀ e₂∈ℳ₁ ∪ ℳ₂,e₁ ≠ e₂->Disjoint e₁ e₂:=by
     intro e₁ h1 e₂ h2 hne
     rcases qm.mp h1 with h1a | h1b <;> rcases qm.mp h2 with h2a | h2b
     · exact hℳ₁_disj e₁ h1a e₂ h2a hne
     · exact hdisj_12 e₁ h1a e₂ (hℳ₂_sub h2b)
     · exact (hdisj_12 e₂ h2a e₁ (hℳ₂_sub h1b)).symm
     · exact hℳ₂_disj e₁ h1b e₂ h2b hne
   obtain ⟨ℳ_out,hℳ_out_sub,hℳ_out_disj,hℳ_out_card⟩ :=
     hpigeon (ℳ₁ ∪ ℳ₂) (union_subset hℳ₁_sub (hℳ₂_sub.trans hℰ_rem_sub)) hM12_disj
   refine ⟨ℳ_out,hℳ_out_sub,hℳ_out_disj,?_⟩
   have hcard_u:((ℳ₁ ∪ ℳ₂).card:ℝ)=(ℳ₁.card:ℝ)+(ℳ₂.card:ℝ):=by
     exact_mod_cast Finset.card_union_of_disjoint hdisj_M12
   have hrec:(ε*(1 - (r:ℝ)*ε)) / (ε+4*η₁)*(1 - (1 - ε - 4*η₁) ^ (T+1)) =
       ε*(1 - (r:ℝ)*ε)+c_T*(1 - ε - 4*η₁):=by
     simp only [c_T,pow_succ]
     have hden:ε+4*η₁ ≠ 0:=by positivity
     field_simp; ring
   have hbig:(ε*(1 - (r:ℝ)*ε)+c_T*(1 - ε - 4*η₁)) *
       ((W.card:ℝ)*((ℰ.card:ℝ) / (D:ℝ)))<=(W.card:ℝ)*(ℳ_out.card:ℝ):=by
     have hcard_r:(ℰ_orig.card:ℝ)=(W.card:ℝ)*(ℰ.card:ℝ):=by exact_mod_cast hcard_orig
     have hrew:(W.card:ℝ)*((ℰ.card:ℝ) / (D:ℝ))=(ℰ_orig.card:ℝ) / (D:ℝ):=by
       rw [hcard_r]; ring
     rw [hrew]
     linarith
   have hW_pos:(0:ℝ) < (W.card:ℝ):=by
     have:0 < W.card:=card_pos.mpr ⟨(⟨0,by omega⟩,0),mem_univ _⟩
     exact_mod_cast this
   rw [hrec]
   nlinarith
lemma rodl_nibble_matching (r:ℕ) (hr:2<=r) (γ:ℝ) (hγ:0 < γ) :
   ∃ β:ℝ,0 < β ∧ ∃ D₀:ℕ,1<=D₀ ∧
     ∀ {α:Type*} [DecidableEq α] (U:Finset α) (ℰ:Finset (Finset α)) (D:ℕ),
       D₀<=D →
       (∀ e∈ℰ,e ⊆ U ∧ e.card=r) →
       (∀ x∈U,(ℰ.filter (fun e ↦ x∈e)).card<=D) →
       (∀ x∈U,∀ y∈U,x ≠ y->((ℰ.filter (fun e ↦ x∈e ∧ y∈e)).card:ℝ)<=β*(D:ℝ)) →
       ∃ ℳ:Finset (Finset α),ℳ ⊆ ℰ ∧
         (∀ e₁∈ℳ,∀ e₂∈ℳ,e₁ ≠ e₂->Disjoint e₁ e₂) ∧
         (1 - γ)*((ℰ.card:ℝ) / (D:ℝ))<=(ℳ.card:ℝ):=by
 let γ':ℝ:=min γ (1 / 2)
 have hγ'0:0 < γ':=lt_min hγ (by norm_num)
 have hγ'_le:γ'<=γ:=min_le_left _ _
 let ε:ℝ:=min (1 / (8*(r:ℝ))) (γ' / (4*((r:ℝ)+4)))
 have hr_pos:(0:ℝ) < (r:ℝ):=by exact_mod_cast (show 0 < r by omega)
 have hε0:0 < ε:=lt_min (by positivity) (by positivity)
 have hε_small:4*(r:ℝ)*ε<=1:=by
   have:ε<=1 / (8*(r:ℝ)):=min_le_left _ _
   have:=(le_div_iff₀ (by positivity:(0:ℝ) < 8*(r:ℝ))).mp this
   linarith
 have hε_γ:((r:ℝ)+4)*ε<=γ' / 4:=by
   have:ε<=γ' / (4*((r:ℝ)+4)):=rf _ _
   have:=(le_div_iff₀ (by positivity:(0:ℝ) < 4*((r:ℝ)+4))).mp this
   linarith
 let T:ℕ:=Nat.ceil (2 / (γ'*ε))
 obtain ⟨β,hβ0,D₀,hD₀1,hspec⟩:=nibble_T_rounds r hr ε hε0 hε_small T
 refine ⟨β,hβ0,D₀,hD₀1,fun U ℰ D hD hunif hdeg hcodeg ↦ ?_⟩
 obtain ⟨ℳ,hℳ_sub,hℳ_disj,hℳ_card⟩:=hspec U ℰ D hD hunif hdeg hcodeg
 refine ⟨ℳ,hℳ_sub,hℳ_disj,?_⟩
 let η₁:ℝ:=ε ^ 2
 have hε_le1:ε<=1 / 8:=by
   have:2<=(r:ℝ):=by exact_mod_cast hr
   nlinarith
 have hfrac:1 - γ' / 4<=(ε*(1 - (r:ℝ)*ε)) / (ε+4*η₁):=by
   rw [le_div_iff₀ (by positivity)]
   simp only [η₁]
   have:γ' / 4*(4*ε)>=0:=by positivity
   nlinarith
 have hpow_le:(1 - ε - 4*η₁) ^ T<=γ' / 2:=by
   have h1:(1 - ε - 4*η₁) ^ T<=(1 - ε) ^ T :=
     pow_le_pow_left₀ (by simp only [η₁]; nlinarith) (by simp only [η₁]; nlinarith) T
   have h2:(1 - ε) ^ T*(1+(T:ℝ)*ε)<=1 :=
     pow_mul_one_add_le_one hε0.le (by linarith) T
   have hT:2 / (γ'*ε)<=(T:ℝ):=Nat.le_ceil _
   have h3:2 / γ'<=1+(T:ℝ)*ε:=by
     have:2<=(T:ℝ)*(γ'*ε):=(div_le_iff₀ (by positivity)).mp hT
     have:2 / γ'<=(T:ℝ)*ε:=(div_le_iff₀ hγ'0).mpr (by linarith)
     linarith
   have h4:(1 - ε) ^ T*(2 / γ')<=1:=by
     calc (1 - ε) ^ T*(2 / γ')<=(1 - ε) ^ T*(1+(T:ℝ)*ε) :=
           qf h3 (pow_nonneg (by linarith) T)
       _<=1:=h2
   have h5:(1 - ε) ^ T<=γ' / 2:=by
     have hpos:0 < 2 / γ':=by positivity
     calc (1 - ε) ^ T<=1 / (2 / γ'):=(le_div_iff₀ hpos).mpr h4
       _=γ' / 2:=by field_simp
   exact h1.trans h5
 have hc_ge:1 - γ<=(ε*(1 - (r:ℝ)*ε)) / (ε+4*η₁)*(1 - (1 - ε - 4*η₁) ^ T):=by
   have hprod:(1 - γ' / 4)*(1 - γ' / 2) ≤
       (ε*(1 - (r:ℝ)*ε)) / (ε+4*η₁)*(1 - (1 - ε - 4*η₁) ^ T) :=
     mul_le_mul hfrac (by linarith) (by have:γ'<=1 / 2:=rf _ _; linarith)
       (div_nonneg (mul_nonneg hε0.le (by linarith)) (by positivity))
   have:1 - γ'<=(1 - γ' / 4)*(1 - γ' / 2):=by nlinarith
   linarith
 exact (qg hc_ge
   (div_nonneg (q1 _) (q1 _))).trans hℳ_card
lemma atypical_deg_card_lt {n m:ℕ} (hm:1<=m) (G:SimpleGraph (Fin n)) [DecidableRel G.Adj]
   {ε p:ℝ} (hε:0 < ε)
   {U V A B:Finset (Fin n)} (hU:U.card=m) (hV:V.card=m)
   (hA:A ⊆ U) (hB:B ⊆ V) (hB_sz:(m:ℝ)*ε<=(B.card:ℝ))
   (hunif:G.IsUniform ε U V) (hdens:|(G.edgeDensity U V:ℝ) - p|<=ε) :
   ((A.filter (fun u ↦ ((B.filter (G.Adj u)).card:ℝ) < (p - 2*ε)*(B.card:ℝ))).card:ℝ) <
     (m:ℝ)*ε ∧
   ((A.filter (fun u ↦ (p+2*ε)*(B.card:ℝ) < ((B.filter (G.Adj u)).card:ℝ))).card:ℝ) <
     (m:ℝ)*ε:=by
 have hm_pos:(0:ℝ) < (m:ℝ):=by exact_mod_cast (show 0 < m by omega)
 have hB_pos:(0:ℝ) < (B.card:ℝ):=ri (mul_pos hm_pos hε) hB_sz
 constructor <;> by_contra hge <;> push Not at hge
 · let S:=A.filter (fun u ↦ ((B.filter (G.Adj u)).card:ℝ) < (p - 2*ε)*(B.card:ℝ))
   have hS_pos:(0:ℝ) < (S.card:ℝ):=ri (mul_pos hm_pos hε) hge
   have hSB:=hunif ((qj _ _).trans hA) hB (hU.symm ▸ hge) (hV.symm ▸ hB_sz)
   have hd_gt:p - 2*ε < (G.edgeDensity S B:ℝ):=by
     have h1:=(abs_lt.mp hSB).1
     have h2:=(abs_le.mp hdens).1
     linarith
   have hint_eq:((G.interedges S B).card:ℝ)=∑ u∈S,((B.filter (G.Adj u)).card:ℝ):=by
     have hnat:(G.interedges S B).card=∑ u∈S,(B.filter (G.Adj u)).card:=by
       rw [SimpleGraph.interedges,Rel.interedges_eq_biUnion,Finset.card_biUnion]
       · refine sum_congr rfl fun u _ ↦ by rw [card_map]
       · intro u₁ _ u₂ _ hne
         dsimp only [Function.onFun]
         rw [qb]
         intro p hp₁ hp₂
         simp only [mem_map,Function.Embedding.coeFn_mk] at hp₁ hp₂
         obtain ⟨_,_,h1⟩:=hp₁; obtain ⟨_,_,h2⟩:=hp₂
         exact hne ((q5 (h1.trans h2.symm)).1)
     exact_mod_cast hnat
   have hint_lt:((G.interedges S B).card:ℝ) < (p - 2*ε)*((S.card:ℝ)*(B.card:ℝ)):=by
     rw [hint_eq]
     have hSne:S.Nonempty:=card_pos.mp (by exact_mod_cast hS_pos)
     calc ∑ u∈S,((B.filter (G.Adj u)).card:ℝ)
         < ∑ _u∈S,((p - 2*ε)*(B.card:ℝ)) :=
           Finset.sum_lt_sum_of_nonempty hSne fun u hu ↦ (qa.mp hu).2
       _=(p - 2*ε)*((S.card:ℝ)*(B.card:ℝ)):=by simp; ring
   have hd_lt:(G.edgeDensity S B:ℝ) < p - 2*ε:=by
     have hrew:(G.edgeDensity S B:ℝ) =
         ((G.interedges S B).card:ℝ) / ((S.card:ℝ)*(B.card:ℝ)):=by
       simp only [SimpleGraph.edgeDensity,Rel.edgeDensity,SimpleGraph.interedges]
       push_cast; rfl
     rw [hrew,div_lt_iff₀ (mul_pos hS_pos hB_pos)]
     linarith
   linarith
 · let S:=A.filter (fun u ↦ (p+2*ε)*(B.card:ℝ) < ((B.filter (G.Adj u)).card:ℝ))
   have hS_pos:(0:ℝ) < (S.card:ℝ):=ri (mul_pos hm_pos hε) hge
   have hSB:=hunif ((qj _ _).trans hA) hB (hU.symm ▸ hge) (hV.symm ▸ hB_sz)
   have hd_lt:(G.edgeDensity S B:ℝ) < p+2*ε:=by
     have h1:=(abs_lt.mp hSB).2
     have h2:=(abs_le.mp hdens).2
     linarith
   have hint_eq:((G.interedges S B).card:ℝ)=∑ u∈S,((B.filter (G.Adj u)).card:ℝ):=by
     have hnat:(G.interedges S B).card=∑ u∈S,(B.filter (G.Adj u)).card:=by
       rw [SimpleGraph.interedges,Rel.interedges_eq_biUnion,Finset.card_biUnion]
       · refine sum_congr rfl fun u _ ↦ by rw [card_map]
       · intro u₁ _ u₂ _ hne
         dsimp only [Function.onFun]
         rw [qb]
         intro p hp₁ hp₂
         simp only [mem_map,Function.Embedding.coeFn_mk] at hp₁ hp₂
         obtain ⟨_,_,h1⟩:=hp₁; obtain ⟨_,_,h2⟩:=hp₂
         exact hne ((q5 (h1.trans h2.symm)).1)
     exact_mod_cast hnat
   have hint_gt:(p+2*ε)*((S.card:ℝ)*(B.card:ℝ)) < ((G.interedges S B).card:ℝ):=by
     rw [hint_eq]
     have hSne:S.Nonempty:=card_pos.mp (by exact_mod_cast hS_pos)
     calc (p+2*ε)*((S.card:ℝ)*(B.card:ℝ))
        =∑ _u∈S,((p+2*ε)*(B.card:ℝ)):=by simp; ring
       _ < ∑ u∈S,((B.filter (G.Adj u)).card:ℝ) :=
           Finset.sum_lt_sum_of_nonempty hSne fun u hu ↦ (qa.mp hu).2
   have hd_gt:p+2*ε < (G.edgeDensity S B:ℝ):=by
     have hrew:(G.edgeDensity S B:ℝ) =
         ((G.interedges S B).card:ℝ) / ((S.card:ℝ)*(B.card:ℝ)):=by
       simp only [SimpleGraph.edgeDensity,Rel.edgeDensity,SimpleGraph.interedges]
       push_cast; rfl
     rw [hrew,lt_div_iff₀ (mul_pos hS_pos hB_pos)]
     linarith
   linarith
set_option maxHeartbeats 800000 in
lemma clique_counting_lemma (k:ℕ) :
   ∀ (δ α γ:ℝ),0 < δ->0 < α->0 < γ →
     ∃ ε:ℝ,0 < ε ∧
       ∀ (n m:ℕ),1<=m->∀ (G:SimpleGraph (Fin n)) [DecidableRel G.Adj]
         (V A:Fin k->Finset (Fin n)) (p:ℝ),
         δ<=p->p<=1 →
         (∀ i,(V i).card=m) →
         (∀ i,A i ⊆ V i) →
         (∀ i,α*(m:ℝ)<=((A i).card:ℝ)) →
         (∀ i j,i ≠ j->G.IsUniform ε (V i) (V j) ∧
           |(G.edgeDensity (V i) (V j):ℝ) - p|<=ε) →
         |(((qc:Finset (Fin k->Fin n)).filter
             (fun f ↦ (∀ i,f i∈A i) ∧ ∀ i j,i ≠ j->G.Adj (f i) (f j))).card:ℝ) -
           p ^ (k.choose 2)*∏ i:Fin k,((A i).card:ℝ)| ≤
           γ*∏ i:Fin k,((A i).card:ℝ):=by
 induction k with
 | zero =>
   intro δ α γ _ _ hγ
   refine ⟨1,zero_lt_one,fun n m _ G _ V A p _ _ _ _ _ _ ↦ ?_⟩
   have h1:(qc:Finset (Fin 0->Fin n)).filter
       (fun f ↦ (∀ i,f i∈A i) ∧ ∀ i j,i ≠ j->G.Adj (f i) (f j))=qc:=by
     ext f; simp
   rw [h1,Finset.card_univ,Fintype.card_fun,Fintype.card_fin]
   simp [hγ.le]
 | succ k ih =>
   intro δ α γ hδ hα hγ
   let γ':ℝ:=min γ 1 / 8
   have hγ'0:0 < γ':=by positivity
   let α':ℝ:=(δ / 2)*α
   have hα'0:0 < α':=by positivity
   obtain ⟨ε_ih,hε_ih0,hspec_ih⟩:=ih δ α' γ' hδ hα'0 hγ'0
   let ε:ℝ:=min (min ε_ih (min (δ / 4) α))
     (min (γ' / (2*((k:ℝ)+1)*(2:ℝ) ^ k)) (γ'*α / (2*((k:ℝ)+1))))
   have hε0:0 < ε:=lt_min (lt_min hε_ih0 (lt_min (by positivity) hα))
     (lt_min (by positivity) (by positivity))
   refine ⟨ε,hε0,fun n m hm G _ V A p hpδ hp1 hVcard hAV hAsz hunif ↦ ?_⟩
   classical
   have hm_pos:(0:ℝ) < (m:ℝ):=by exact_mod_cast (show 0 < m by omega)
   have hε_ih:ε<=ε_ih:=(min_le_left _ _).trans (min_le_left _ _)
   have hε_δ:ε<=δ / 4:=(min_le_left _ _).trans ((rf _ _).trans (min_le_left _ _))
   have hε_α:ε<=α:=(min_le_left _ _).trans ((rf _ _).trans (rf _ _))
   have hε_pow:2*((k:ℝ)+1)*(2:ℝ) ^ k*ε<=γ':=by
     have h1:ε<=γ' / (2*((k:ℝ)+1)*(2:ℝ) ^ k) :=
       (rf _ _).trans (min_le_left _ _)
     have:=(le_div_iff₀ (by positivity:(0:ℝ) < 2*((k:ℝ)+1)*(2:ℝ) ^ k)).mp h1
     linarith
   have hε_bad:2*(k:ℝ)*ε / α<=γ':=by
     have h1:ε<=γ'*α / (2*((k:ℝ)+1)) :=
       (rf _ _).trans (rf _ _)
     have h2:2*((k:ℝ)+1)*ε<=γ'*α:=by
       have:=(le_div_iff₀ (by positivity:(0:ℝ) < 2*((k:ℝ)+1))).mp h1
       linarith
     rw [div_le_iff₀ hα]; nlinarith
   let totK:=(qc:Finset (Fin (k+1)->Fin n)).filter
     (fun f ↦ (∀ i,f i∈A i) ∧ ∀ i j,i ≠ j->G.Adj (f i) (f j))
   let extK:Fin n->Finset (Fin k->Fin n):=fun v ↦
     (qc:Finset (Fin k->Fin n)).filter
       (fun g ↦ (∀ j,g j∈(A j.succ).filter (G.Adj v)) ∧ ∀ i j,i ≠ j->G.Adj (g i) (g j))
   have htot_sum:totK.card=∑ v∈A 0,(extK v).card:=by
     have hbi:totK.card=((A 0).biUnion (fun v ↦
         (extK v).image (fun g ↦ Fin.cons (α:=fun _ ↦ Fin n) v g))).card:=by
       congr 1; ext f
       simp only [totK,qa,mem_univ,true_and,qr,qh,extK]
       constructor
       · rintro ⟨hfA,hfAdj⟩
         refine ⟨f 0,hfA 0,fun j ↦ f j.succ,⟨fun j ↦ ⟨hfA j.succ,
           hfAdj 0 j.succ (Fin.succ_ne_zero j).symm⟩,
           fun i j hij ↦ hfAdj i.succ j.succ (fun h ↦ hij (Fin.succ_injective _ h))⟩,?_⟩
         funext i; cases i using Fin.cases with
         | zero => simp
         | succ j => simp
       · rintro ⟨v,hvA,g,⟨hg1,hg2⟩,rfl⟩
         refine ⟨fun i ↦ ?_,fun i j hij ↦ ?_⟩
         · cases i using Fin.cases with
           | zero => simpa using hvA
           | succ j => simpa using (hg1 j).1
         · cases i using Fin.cases with
           | zero =>
             cases j using Fin.cases with
             | zero => exact absurd rfl hij
             | succ j' => simpa using (hg1 j').2
           | succ i' =>
             cases j using Fin.cases with
             | zero => simpa using (hg1 i').2.symm
             | succ j' => simpa using hg2 i' j' (fun h ↦ hij (congrArg Fin.succ h))
     rw [hbi,Finset.card_biUnion]
     · refine sum_congr rfl fun v _ ↦ Finset.card_image_of_injective _ (fun g₁ g₂ h ↦ by
         funext j; have:=congr_fun h j.succ; simpa using this)
     · intro v₁ _ v₂ _ hne
       dsimp only [Function.onFun]
       rw [qb]
       intro f h1 h2
       obtain ⟨g₁,_,rfl⟩:=qh.mp h1
       obtain ⟨g₂,_,heq⟩:=qh.mp h2
       have:=congr_fun heq 0
       simpa using hne this.symm
   let Good:Finset (Fin n):=(A 0).filter (fun v ↦ ∀ j:Fin k,
     (p - 2*ε)*((A j.succ).card:ℝ)<=(((A j.succ).filter (G.Adj v)).card:ℝ) ∧
     (((A j.succ).filter (G.Adj v)).card:ℝ)<=(p+2*ε)*((A j.succ).card:ℝ))
   let Bad:Finset (Fin n):=(A 0) \ Good
   have hBad_card:(Bad.card:ℝ)<=2*(k:ℝ)*ε*(m:ℝ):=by
     have hsubB:Bad ⊆ (qc:Finset (Fin k)).biUnion (fun j ↦
         (A 0).filter (fun v ↦ (((A j.succ).filter (G.Adj v)).card:ℝ) <
           (p - 2*ε)*((A j.succ).card:ℝ)) ∪
         (A 0).filter (fun v ↦ (p+2*ε)*((A j.succ).card:ℝ) <
           (((A j.succ).filter (G.Adj v)).card:ℝ))):=by
       intro v hv
       obtain ⟨hvA,hnotG⟩:=qk.mp hv
       simp only [Good,qa,hvA,true_and,not_forall,not_and_or,not_le] at hnotG
       obtain ⟨j,hj | hj⟩:=hnotG
       · exact qr.mpr ⟨j,mem_univ j,q8 _ (qa.mpr ⟨hvA,hj⟩)⟩
       · exact qr.mpr ⟨j,mem_univ j,q9 _ (qa.mpr ⟨hvA,hj⟩)⟩
     have h1:(Bad.card:ℝ)<=∑ j:Fin k,
         ((((A 0).filter (fun v ↦ (((A j.succ).filter (G.Adj v)).card:ℝ) <
             (p - 2*ε)*((A j.succ).card:ℝ))).card:ℝ) +
         (((A 0).filter (fun v ↦ (p+2*ε)*((A j.succ).card:ℝ) <
             (((A j.succ).filter (G.Adj v)).card:ℝ))).card:ℝ)):=by
       have hnat:Bad.card<=∑ j:Fin k,
           (((A 0).filter (fun v ↦ (((A j.succ).filter (G.Adj v)).card:ℝ) <
               (p - 2*ε)*((A j.succ).card:ℝ))).card +
           ((A 0).filter (fun v ↦ (p+2*ε)*((A j.succ).card:ℝ) <
               (((A j.succ).filter (G.Adj v)).card:ℝ))).card) :=
         (qi hsubB).trans (card_biUnion_le.trans (sum_le_sum fun j _ ↦ rh _ _))
       exact_mod_cast hnat
     calc (Bad.card:ℝ)<=∑ _j:Fin k,(2*ε*(m:ℝ)):=h1.trans (sum_le_sum fun j _ ↦ by
           have hBsz:(m:ℝ)*ε<=((A j.succ).card:ℝ) :=
             (qf hε_α hm_pos.le).trans (by rw [mul_comm]; exact hAsz j.succ)
           have hat:=atypical_deg_card_lt hm G hε0 (hVcard 0) (hVcard j.succ) (hAV 0) (hAV j.succ)
             hBsz (hunif 0 j.succ (Fin.succ_ne_zero j).symm).1
             (hunif 0 j.succ (Fin.succ_ne_zero j).symm).2
           linarith)
       _=2*(k:ℝ)*ε*(m:ℝ):=by simp; ring
   have hBad_frac:(Bad.card:ℝ)<=γ'*((A 0).card:ℝ):=by
     have h1:(m:ℝ)<=((A 0).card:ℝ) / α:=(le_div_iff₀ hα).mpr (by linarith [hAsz 0])
     calc (Bad.card:ℝ)<=2*(k:ℝ)*ε*(m:ℝ):=hBad_card
       _<=2*(k:ℝ)*ε*(((A 0).card:ℝ) / α) :=
           qf h1 (by positivity)
       _=(2*(k:ℝ)*ε / α)*((A 0).card:ℝ):=by ring
       _<=γ'*((A 0).card:ℝ):=qg hε_bad (q1 _)
   let P_rest:ℝ:=∏ j:Fin k,((A j.succ).card:ℝ)
   have hP_tot:∏ i:Fin (k+1),((A i).card:ℝ)=((A 0).card:ℝ)*P_rest :=
     Fin.prod_univ_succ _
   have hP_rest_nn:0<=P_rest:=Finset.prod_nonneg fun _ _ ↦ q1 _
   have hp_sub_nn:0<=p - 2*ε:=by linarith
   have hp_add_le2:p+2*ε<=2:=by
     have:ε<=1 / 4:=hε_δ.trans (by linarith)
     linarith
   have hpow_lo:p ^ k - γ'<=(p - 2*ε) ^ k:=by
     have habs:=abs_pow_sub_pow_le (a:=p) (b:=p - 2*ε)
       (by linarith) (by linarith) hp_sub_nn (by linarith) k
     have h1:|p - (p - 2*ε)|=2*ε:=by rw [show p - (p - 2*ε)=2*ε by ring,abs_of_pos (by positivity)]
     rw [h1] at habs
     have h2:(k:ℝ)*(2:ℝ) ^ k*(2*ε)<=γ':=by
       nlinarith [pow_nonneg (by norm_num:(0:ℝ)<=2) k]
     linarith [(abs_le.mp habs).2]
   have hpow_hi:(p+2*ε) ^ k<=p ^ k+γ':=by
     have habs:=abs_pow_sub_pow_le (a:=p+2*ε) (b:=p)
       (by linarith) hp_add_le2 (by linarith) (by linarith) k
     have h1:|p+2*ε - p|=2*ε:=by rw [show p+2*ε - p=2*ε by ring,abs_of_pos (by positivity)]
     rw [h1] at habs
     have h2:(k:ℝ)*(2:ℝ) ^ k*(2*ε)<=γ':=by
       nlinarith [pow_nonneg (by norm_num:(0:ℝ)<=2) k]
     linarith [(abs_le.mp habs).2]
   have hGood_est:∀ v∈Good,
       (p ^ (k.choose 2) - γ')*(p - 2*ε) ^ k*P_rest<=((extK v).card:ℝ) ∧
       ((extK v).card:ℝ)<=(p ^ (k.choose 2)+γ')*(p+2*ε) ^ k*P_rest:=by
     intro v hv
     have hv_deg:=(qa.mp hv).2
     let A_v:Fin k->Finset (Fin n):=fun j ↦ (A j.succ).filter (G.Adj v)
     have hAv_sub:∀ j:Fin k,A_v j ⊆ V j.succ:=fun j ↦ (qj _ _).trans (hAV j.succ)
     have hAv_sz:∀ j:Fin k,α'*(m:ℝ)<=((A_v j).card:ℝ):=by
       intro j
       have h1:δ / 2<=p - 2*ε:=by linarith
       calc α'*(m:ℝ)=(δ / 2)*(α*(m:ℝ)):=by simp only [α']; ring
         _<=(p - 2*ε)*((A j.succ).card:ℝ) :=
             mul_le_mul h1 (hAsz j.succ) (by positivity) hp_sub_nn
         _<=((A_v j).card:ℝ):=(hv_deg j).1
     have hIH_v:=hspec_ih n m hm G (fun j ↦ V j.succ) A_v p hpδ hp1
       (fun j ↦ hVcard j.succ) hAv_sub hAv_sz (fun i j hij ↦
         let h:=hunif i.succ j.succ (fun h ↦ hij (Fin.succ_injective _ h))
         ⟨h.1.mono hε_ih,h.2.trans hε_ih⟩)
     have hprod_lo:(p - 2*ε) ^ k*P_rest<=∏ j:Fin k,((A_v j).card:ℝ):=by
       calc (p - 2*ε) ^ k*P_rest
          =∏ j:Fin k,((p - 2*ε)*((A j.succ).card:ℝ)):=by
             rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
         _<=∏ j:Fin k,((A_v j).card:ℝ) :=
             Finset.prod_le_prod (fun j _ ↦ by positivity) (fun j _ ↦ (hv_deg j).1)
     have hprod_hi:∏ j:Fin k,((A_v j).card:ℝ)<=(p+2*ε) ^ k*P_rest:=by
       calc ∏ j:Fin k,((A_v j).card:ℝ)
          <=∏ j:Fin k,((p+2*ε)*((A j.succ).card:ℝ)) :=
             Finset.prod_le_prod (fun j _ ↦ q1 _) (fun j _ ↦ (hv_deg j).2)
         _=(p+2*ε) ^ k*P_rest:=by
             rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
     have hlo:=(abs_le.mp hIH_v).1
     have hhi:=(abs_le.mp hIH_v).2
     constructor
     · by_cases hpos:0<=p ^ (k.choose 2) - γ'
       · calc (p ^ (k.choose 2) - γ')*(p - 2*ε) ^ k*P_rest
            =(p ^ (k.choose 2) - γ')*((p - 2*ε) ^ k*P_rest):=by ring
           _<=(p ^ (k.choose 2) - γ')*∏ j:Fin k,((A_v j).card:ℝ) :=
               qf hprod_lo hpos
           _<=((extK v).card:ℝ):=by linarith
       · push Not at hpos
         have h1:(p ^ (k.choose 2) - γ')*(p - 2*ε) ^ k*P_rest<=0 :=
           mul_nonpos_of_nonpos_of_nonneg
             (mul_nonpos_of_nonpos_of_nonneg hpos.le (pow_nonneg hp_sub_nn k)) hP_rest_nn
         exact h1.trans (q1 _)
     · calc ((extK v).card:ℝ)
          <=(p ^ (k.choose 2)+γ')*∏ j:Fin k,((A_v j).card:ℝ):=by linarith
         _<=(p ^ (k.choose 2)+γ')*((p+2*ε) ^ k*P_rest) :=
             qf hprod_hi (add_nonneg (pow_nonneg (by linarith) _) hγ'0.le)
         _=(p ^ (k.choose 2)+γ')*(p+2*ε) ^ k*P_rest:=by ring
   have hBad_est:∀ v∈Bad,((extK v).card:ℝ)<=P_rest:=by
     intro v _
     have hsub_triv:extK v ⊆ Fintype.piFinset (fun j:Fin k ↦ A j.succ):=by
       intro g hg
       rw [Fintype.mem_piFinset]
       intro j
       exact (qa.mp ((qa.mp hg).2.1 j)).1
     have hcard_le:(extK v).card<=∏ j:Fin k,(A j.succ).card :=
       (qi hsub_triv).trans (Fintype.card_piFinset _).le
     change ((extK v).card:ℝ)<=∏ j:Fin k,((A j.succ).card:ℝ)
     exact_mod_cast hcard_le
   have hchoose:(k+1).choose 2=k.choose 2+k:=by
     rw [Nat.choose_succ_succ,Nat.choose_one_right,add_comm]
   have hpow_succ:p ^ ((k+1).choose 2)=p ^ (k.choose 2)*p ^ k:=by
     rw [hchoose,pow_add]
   have hGood_sub:Good ⊆ A 0:=qj _ (A 0)
   have hGood_card:((A 0).card:ℝ) - (Bad.card:ℝ)=(Good.card:ℝ):=by
     have:=Finset.card_sdiff_add_card_eq_card hGood_sub
     have:(Bad.card:ℝ)+(Good.card:ℝ)=((A 0).card:ℝ):=by exact_mod_cast this
     linarith
   have hsum_split:(totK.card:ℝ) =
       ∑ v∈Good,((extK v).card:ℝ)+∑ v∈Bad,((extK v).card:ℝ):=by
     have:totK.card=∑ v∈Good,(extK v).card+∑ v∈Bad,(extK v).card:=by
       rw [htot_sum,← Finset.sum_sdiff hGood_sub,add_comm]
     exact_mod_cast this
   have hγ'_le1:γ'<=1 / 8:=by
     have:min γ 1<=1:=rf _ _
     simp only [γ']; linarith
   have h8γ':8*γ'<=γ:=by
     have:min γ 1<=γ:=min_le_left _ _
     simp only [γ']; linarith
   have hp_pow_le1:p ^ (k.choose 2)<=1:=pow_le_one₀ (by linarith) hp1
   have hp_k_le1:p ^ k<=1:=pow_le_one₀ (by linarith) hp1
   rw [hP_tot,abs_le]
   constructor
   ·
     have hlo1:(Good.card:ℝ)*((p ^ (k.choose 2) - γ')*(p - 2*ε) ^ k*P_rest) ≤
         (totK.card:ℝ):=by
       rw [hsum_split]
       have h1:(Good.card:ℝ)*((p ^ (k.choose 2) - γ')*(p - 2*ε) ^ k*P_rest) ≤
           ∑ v∈Good,((extK v).card:ℝ):=by
         calc _=∑ _v∈Good,((p ^ (k.choose 2) - γ')*(p - 2*ε) ^ k*P_rest):=by simp
           _<=∑ v∈Good,((extK v).card:ℝ):=sum_le_sum fun v hv ↦ (hGood_est v hv).1
       have h2:0<=∑ v∈Bad,((extK v).card:ℝ):=sum_nonneg fun _ _ ↦ q1 _
       linarith
     have hcoeff:p ^ ((k+1).choose 2) - 4*γ' ≤
         (1 - γ')*((p ^ (k.choose 2) - γ')*(p - 2*ε) ^ k):=by
       rw [hpow_succ]
       have h1:p ^ (k.choose 2)*p ^ k - 2*γ'<=(p ^ (k.choose 2) - γ')*(p - 2*ε) ^ k:=by
         have:(p - 2*ε) ^ k<=1:=pow_le_one₀ hp_sub_nn (by linarith)
         nlinarith [pow_nonneg (show 0<=p by linarith) (k.choose 2),
           pow_nonneg (show 0<=p by linarith) k]
       have h2:(1 - γ')*(p ^ (k.choose 2)*p ^ k - 2*γ') ≤
           (1 - γ')*((p ^ (k.choose 2) - γ')*(p - 2*ε) ^ k) :=
         qf h1 (by linarith)
       have:p ^ (k.choose 2)*p ^ k<=1 :=
         mul_le_one₀ hp_pow_le1 (pow_nonneg (by linarith) _) hp_k_le1
       nlinarith
     have hG_ge:(1 - γ')*((A 0).card:ℝ)<=(Good.card:ℝ):=by linarith
     by_cases hnn:0<=(p ^ (k.choose 2) - γ')*(p - 2*ε) ^ k
     · have hA0_prod:(p ^ ((k+1).choose 2) - γ)*(((A 0).card:ℝ)*P_rest) ≤
           (Good.card:ℝ)*((p ^ (k.choose 2) - γ')*(p - 2*ε) ^ k*P_rest):=by
         calc (p ^ ((k+1).choose 2) - γ)*(((A 0).card:ℝ)*P_rest)
            <=(p ^ ((k+1).choose 2) - 4*γ')*(((A 0).card:ℝ)*P_rest) :=
               qg (by linarith) (mul_nonneg (q1 _) hP_rest_nn)
           _<=((1 - γ')*((p ^ (k.choose 2) - γ')*(p - 2*ε) ^ k)) *
                 (((A 0).card:ℝ)*P_rest) :=
               qg hcoeff (mul_nonneg (q1 _) hP_rest_nn)
           _=((1 - γ')*((A 0).card:ℝ)) *
                 ((p ^ (k.choose 2) - γ')*(p - 2*ε) ^ k*P_rest):=by ring
           _<=(Good.card:ℝ)*((p ^ (k.choose 2) - γ')*(p - 2*ε) ^ k*P_rest) :=
               qg hG_ge (mul_nonneg hnn hP_rest_nn)
       linarith
     · push Not at hnn
       have hneg1:(1 - γ')*((p ^ (k.choose 2) - γ')*(p - 2*ε) ^ k)<=0 :=
         mul_nonpos_of_nonneg_of_nonpos (by linarith) hnn.le
       have hlt0:p ^ ((k+1).choose 2) - γ<=0:=by linarith
       have h1:(p ^ ((k+1).choose 2) - γ)*(((A 0).card:ℝ)*P_rest)<=0 :=
         mul_nonpos_of_nonpos_of_nonneg hlt0 (mul_nonneg (q1 _) hP_rest_nn)
       linarith [q1 (α:=ℝ) totK.card]
   ·
     have hhi1:(totK.card:ℝ) ≤
         ((A 0).card:ℝ)*((p ^ (k.choose 2)+γ')*(p+2*ε) ^ k*P_rest) +
         (Bad.card:ℝ)*P_rest:=by
       rw [hsum_split]
       have h1:∑ v∈Good,((extK v).card:ℝ) ≤
           (Good.card:ℝ)*((p ^ (k.choose 2)+γ')*(p+2*ε) ^ k*P_rest):=by
         calc ∑ v∈Good,((extK v).card:ℝ)
            <=∑ _v∈Good,((p ^ (k.choose 2)+γ')*(p+2*ε) ^ k*P_rest) :=
               sum_le_sum fun v hv ↦ (hGood_est v hv).2
           _=_:=by simp
       have h1':(Good.card:ℝ)*((p ^ (k.choose 2)+γ')*(p+2*ε) ^ k*P_rest) ≤
           ((A 0).card:ℝ)*((p ^ (k.choose 2)+γ')*(p+2*ε) ^ k*P_rest) :=
         qg (by exact_mod_cast qi (qj _ _))
           (mul_nonneg (mul_nonneg (add_nonneg (pow_nonneg (by linarith) _) hγ'0.le)
             (pow_nonneg (by linarith) _)) hP_rest_nn)
       have h2:∑ v∈Bad,((extK v).card:ℝ)<=(Bad.card:ℝ)*P_rest:=by
         calc ∑ v∈Bad,((extK v).card:ℝ)
            <=∑ _v∈Bad,P_rest:=sum_le_sum hBad_est
           _=(Bad.card:ℝ)*P_rest:=by simp
       linarith
     have hcoeff:(p ^ (k.choose 2)+γ')*(p+2*ε) ^ k+γ'<=p ^ ((k+1).choose 2)+4*γ':=by
       rw [hpow_succ]
       have h1:(p ^ (k.choose 2)+γ')*(p+2*ε) ^ k ≤
           (p ^ (k.choose 2)+γ')*(p ^ k+γ') :=
         qf hpow_hi (add_nonneg (pow_nonneg (by linarith) _) hγ'0.le)
       nlinarith
     have hbad_p:(Bad.card:ℝ)*P_rest<=γ'*(((A 0).card:ℝ)*P_rest):=by
       have:=qg hBad_frac hP_rest_nn
       linarith
     calc (totK.card:ℝ) - p ^ ((k+1).choose 2)*(((A 0).card:ℝ)*P_rest)
        <=(((p ^ (k.choose 2)+γ')*(p+2*ε) ^ k+γ') - p ^ ((k+1).choose 2)) *
             (((A 0).card:ℝ)*P_rest):=by linarith
       _<=(4*γ')*(((A 0).card:ℝ)*P_rest) :=
           qg (by linarith) (mul_nonneg (q1 _) hP_rest_nn)
       _<=γ*(((A 0).card:ℝ)*P_rest) :=
           qg (by linarith) (mul_nonneg (q1 _) hP_rest_nn)
set_option maxHeartbeats 1600000 in
theorem main_aux:OMA.R_Erdos81_erdos_81_R1_H2_R1.H2:=by
 intro q hq δ hδ η hη
 classical
 by_cases htriv:1<=η ∨ 1 < δ
 · refine ⟨1,zero_lt_one,1,fun n m _ G _ V _ _ p hpδ hp1 _ ↦ ⟨∅,by simp,by simp,?_⟩⟩
   rcases htriv with hη1 | hδ1
   · have:p - η<=0:=by linarith
     simpa using mul_nonpos_of_nonpos_of_nonneg this (sq_nonneg (m:ℝ))
   · linarith
 push Not at htriv
 obtain ⟨hη1,hδ1⟩:=htriv
 let r:ℕ:=q.choose 2
 have hr3:3<=r:=by
   simp only [r,q3]
   have:3*(3 - 1)<=q*(q - 1):=Nat.mul_le_mul hq (by omega)
   omega
 have hr2:2<=r:=by omega
 have hq_pos:(0:ℝ) < (q:ℝ):=by exact_mod_cast (show 0 < q by omega)
 have hr_pos:(0:ℝ) < (r:ℝ):=by exact_mod_cast (show 0 < r by omega)
 let γ_nib:ℝ:=η / 4
 have hγ_nib0:0 < γ_nib:=by positivity
 obtain ⟨β,hβ0,D₀,hD₀1,hnibble⟩:=rodl_nibble_matching r hr2 γ_nib hγ_nib0
 let γ_D:ℝ:=η*δ ^ (r - 1) / 16
 have hγ_D0:0 < γ_D:=by positivity
 let γ_cnt:ℝ:=min (η*δ ^ r / 16) (γ_D / 4)
 have hγ_cnt0:0 < γ_cnt:=lt_min (by positivity) (by positivity)
 obtain ⟨ε_q,hε_q0,hcnt_q⟩:=clique_counting_lemma q δ 1 γ_cnt hδ zero_lt_one hγ_cnt0
 let α_q2:ℝ:=δ ^ 2 / 4
 have hα_q20:0 < α_q2:=by positivity
 obtain ⟨ε_q2,hε_q20,hcnt_q2⟩:=clique_counting_lemma (q - 2) δ α_q2 γ_cnt hδ hα_q20 hγ_cnt0
 let ε₁:ℝ:=min (min ε_q ε_q2)
   (min (min (δ / 4) (γ_cnt / (8*(q:ℝ)*(r:ℝ)+1)))
     (γ_D / (16*(q:ℝ)*(2:ℝ) ^ (2*q)+1)))
 have hε₁0:0 < ε₁:=lt_min (lt_min hε_q0 hε_q20)
   (lt_min (lt_min (by positivity) (by positivity)) (by positivity))
 have hε₁_q:ε₁<=ε_q:=(min_le_left _ _).trans (min_le_left _ _)
 have hε₁_q2:ε₁<=ε_q2:=(min_le_left _ _).trans (rf _ _)
 have hε₁_δ:ε₁<=δ / 4:=(rf _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
 have hε₁_bad:4*(q:ℝ)*(r:ℝ)*ε₁<=γ_cnt:=by
   have h1:ε₁<=γ_cnt / (8*(q:ℝ)*(r:ℝ)+1) :=
     (rf _ _).trans ((min_le_left _ _).trans (rf _ _))
   have:=(le_div_iff₀ (by positivity:(0:ℝ) < 8*(q:ℝ)*(r:ℝ)+1)).mp h1
   nlinarith
 have hε₁_pow:4*(q:ℝ)*(2:ℝ) ^ (2*(q - 2))*ε₁<=γ_D / 4:=by
   have h1:ε₁<=γ_D / (16*(q:ℝ)*(2:ℝ) ^ (2*q)+1) :=
     (rf _ _).trans (rf _ _)
   have h2:(16*(q:ℝ)*(2:ℝ) ^ (2*q)+1)*ε₁<=γ_D:=by
     have:=(le_div_iff₀ (by positivity:(0:ℝ) < 16*(q:ℝ)*(2:ℝ) ^ (2*q)+1)).mp h1
     linarith
   have h2pow:(2:ℝ) ^ (2*(q - 2))<=(2:ℝ) ^ (2*q) :=
     pow_le_pow_right₀ (by norm_num) (by omega)
   have h3:4*(q:ℝ)*(2:ℝ) ^ (2*(q - 2))*ε₁ ≤
       4*(q:ℝ)*(2:ℝ) ^ (2*q)*ε₁:=by
     have hmul:=qf h2pow (by positivity:(0:ℝ)<=4*(q:ℝ))
     exact qg hmul hε₁0.le
   linarith
 let m₀:ℕ:=max (max 1 (Nat.ceil ((D₀:ℝ) / δ ^ (r - 1))))
   (max (Nat.ceil (1 / (β*δ ^ (r - 1)))) (Nat.ceil (1 / γ_D)))
 refine ⟨ε₁,hε₁0,m₀,fun n m hm G _ V hV_disj hV_card p hpδ hp1 hunif ↦ ?_⟩
 have hm1:1<=m:=le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm
 have hm_pos:(0:ℝ) < (m:ℝ):=by exact_mod_cast (show 0 < m by omega)
 have hp0:0 < p:=ri hδ hpδ
 have hq2_ge1:1<=q - 2:=by omega
 have hm_ge_q2:(m:ℝ)<=(m:ℝ) ^ (q - 2):=by
   calc (m:ℝ)=(m:ℝ) ^ 1:=(pow_one _).symm
     _<=(m:ℝ) ^ (q - 2):=pow_le_pow_right₀ (by exact_mod_cast hm1) hq2_ge1
 let U:Finset (Sym2 (Fin n)) :=
   G.edgeFinset.filter (fun e ↦ ∃ i j:Fin q,i ≠ j ∧ ∃ u∈V i,∃ v∈V j,e=s(u,v))
 let transF:Finset (Fin q->Fin n) :=
   qc.filter (fun f ↦ (∀ i,f i∈V i) ∧ ∀ i j,i ≠ j->G.Adj (f i) (f j))
 let cliqueOf:(Fin q->Fin n)->Finset (Fin n):=fun f ↦ qc.image f
 let edgesOf:Finset (Fin n)->Finset (Sym2 (Fin n)):=fun Q ↦
   G.edgeFinset.filter (fun e ↦ ∀ x∈e,x∈Q)
 have hf_inj:∀ f∈transF,Function.Injective f:=by
   intro f hf i j hij
   by_contra hne
   exact qb.mp (hV_disj i j hne) ((qa.mp hf).2.1 i)
     (hij ▸ (qa.mp hf).2.1 j)
 have hcl_props:∀ f∈transF,
     (cliqueOf f).card=q ∧ G.IsClique ((cliqueOf f):Set (Fin n)) ∧
     (∀ i:Fin q,(cliqueOf f ∩ V i).card=1) ∧
     edgesOf (cliqueOf f) ⊆ U ∧ (edgesOf (cliqueOf f)).card=r:=by
   intro f hf
   have hf1:=(qa.mp hf).2.1
   have hf2:=(qa.mp hf).2.2
   have hcard:(cliqueOf f).card=q:=by
     rw [Finset.card_image_of_injective _ (hf_inj f hf),card_univ,Fintype.card_fin]
   have hcl:G.IsClique ((cliqueOf f):Set (Fin n)):=by
     intro u hu v hv huv
     obtain ⟨i,_,rfl⟩:=qh.mp (mem_coe.mp hu)
     obtain ⟨j,_,rfl⟩:=qh.mp (mem_coe.mp hv)
     exact hf2 i j (fun h ↦ huv (congrArg f h))
   have htrans:∀ i:Fin q,(cliqueOf f ∩ V i).card=1:=by
     intro i
     rw [Finset.card_eq_one]
     refine ⟨f i,?_⟩
     ext x
     simp only [qq,ro,cliqueOf,qh,mem_univ,true_and]
     constructor
     · rintro ⟨⟨j,rfl⟩,hxi⟩
       have hij:j=i:=by
         by_contra hne
         exact qb.mp (hV_disj j i hne) (hf1 j) hxi
       rw [hij]
     · rintro rfl; exact ⟨⟨i,rfl⟩,hf1 i⟩
   have hesub:edgesOf (cliqueOf f) ⊆ U:=by
     intro e he
     obtain ⟨heG,heQ⟩:=qa.mp he
     have hadj:e∈G.edgeSet:=qs.mp heG
     induction e using Sym2.ind with
     | h u v =>
       obtain ⟨i,_,rfl⟩:=qh.mp (heQ u (by simp))
       obtain ⟨j,_,rfl⟩:=qh.mp (heQ v (by simp))
       exact qa.mpr ⟨heG,i,j,fun h ↦ G.ne_of_adj hadj (congrArg f h),
         f i,hf1 i,f j,hf1 j,rfl⟩
   have hecard:(edgesOf (cliqueOf f)).card=r:=by
     have hbij:(edgesOf (cliqueOf f)).card=((cliqueOf f).powersetCard 2).card:=by
       refine qz (fun e _ ↦ e.toFinset) ?_ ?_ ?_
       · intro e he
         obtain ⟨heG,heQ⟩:=qa.mp he
         have hadj:e∈G.edgeSet:=qs.mp heG
         induction e using Sym2.ind with
         | h a b =>
           rw [rj,qw,card_pair (G.ne_of_adj hadj)]
           refine ⟨fun x hx ↦ heQ x (by simpa [qe] using hx),rfl⟩
       · intro e₁ he₁ e₂ he₂ heq
         have h1:=G.not_isDiag_of_mem_edgeSet (qs.mp (qa.mp he₁).1)
         have h2:=G.not_isDiag_of_mem_edgeSet (qs.mp (qa.mp he₂).1)
         induction e₁ using Sym2.ind with
         | h a b =>
           induction e₂ using Sym2.ind with
           | h c d =>
             have hab:a ≠ b:=by simpa [Sym2.mk_isDiag_iff] using h1
             rw [qw,qw] at heq
             have ha:a∈({c,d}:Finset (Fin n)):=heq ▸ mem_insert_self a {b}
             have hb:b∈({c,d}:Finset (Fin n)):=heq ▸ mem_insert_of_mem (mem_singleton_self b)
             simp only [qp,ro] at ha hb
             rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
             · exact absurd rfl hab
             · rfl
             · exact qo
             · exact absurd rfl hab
       · intro s hs
         rw [rj] at hs
         obtain ⟨a,b,hab,rfl⟩:=card_eq_two.mp hs.2
         have ha:=hs.1 (mem_insert_self a {b})
         have hb:=hs.1 (mem_insert_of_mem (mem_singleton_self b))
         refine ⟨s(a,b),qa.mpr ⟨qs.mpr (hcl ha hb hab),
           fun x hx ↦ by rcases qe.mp hx with rfl | rfl <;> assumption⟩,
           qw⟩
     rw [hbij,card_powersetCard,hcard]
   exact ⟨hcard,hcl,htrans,hesub,hecard⟩
 have hedges_inj:Set.InjOn (fun f ↦ edgesOf (cliqueOf f)) (transF:Set (Fin q->Fin n)):=by
   intro f₁ hf₁ f₂ hf₂ heq
   dsimp only at heq
   ext i
   have hne:(qc.erase i).Nonempty :=
     card_pos.mp (by rw [rd (mem_univ i),card_univ,Fintype.card_fin]; omega)
   obtain ⟨j,hj⟩:=hne
   have hij:i ≠ j:=(ql.mp hj).1.symm
   have hmem:s(f₁ i,f₁ j)∈edgesOf (cliqueOf f₂):=by
     rw [← heq]
     refine qa.mpr ⟨qs.mpr ((qa.mp (mem_coe.mp hf₁)).2.2 i j hij),
       fun x hx ↦ ?_⟩
     rcases qe.mp hx with rfl | rfl
     · exact rm _ (mem_univ i)
     · exact rm _ (mem_univ j)
   have hfi_in:f₁ i∈cliqueOf f₂:=(qa.mp hmem).2 (f₁ i) (by simp)
   obtain ⟨i',_,hi'⟩:=qh.mp hfi_in
   have hii':i'=i:=by
     by_contra hne'
     exact qb.mp (hV_disj i' i hne')
       ((qa.mp (mem_coe.mp hf₂)).2.1 i') (hi' ▸ (qa.mp (mem_coe.mp hf₁)).2.1 i)
   rw [← hi',hii']
 let D:ℕ:=Nat.ceil ((p ^ (r - 1)+γ_D)*(m:ℝ) ^ (q - 2))
 have hD_ge_real:(p ^ (r - 1)+γ_D)*(m:ℝ) ^ (q - 2)<=(D:ℝ):=Nat.le_ceil _
 have hD_le_real:(D:ℝ)<=(p ^ (r - 1)+2*γ_D)*(m:ℝ) ^ (q - 2):=by
   have h1:(D:ℝ) < (p ^ (r - 1)+γ_D)*(m:ℝ) ^ (q - 2)+1 :=
     Nat.ceil_lt_add_one (by positivity)
   have hm_γ:1 / γ_D<=(m:ℝ) :=
     (Nat.le_ceil _).trans (by exact_mod_cast ((re _ _).trans (re _ _)).trans hm)
   have h2:1<=γ_D*(m:ℝ) ^ (q - 2):=by
     have:1<=γ_D*(m:ℝ):=(div_le_iff₀ hγ_D0).mp hm_γ |>.trans_eq (mul_comm _ _)
     calc (1:ℝ)<=γ_D*(m:ℝ):=this
       _<=γ_D*(m:ℝ) ^ (q - 2):=qf hm_ge_q2 hγ_D0.le
   linarith
 have hD_ge_D0:D₀<=D:=by
   have hm_D0:(D₀:ℝ) / δ ^ (r - 1)<=(m:ℝ) :=
     (Nat.le_ceil _).trans (by exact_mod_cast ((re _ _).trans (le_max_left _ _)).trans hm)
   have h1:(D₀:ℝ)<=δ ^ (r - 1)*(m:ℝ):=by
     have:=(div_le_iff₀ (pow_pos hδ (r - 1))).mp hm_D0
     linarith
   have h2:δ ^ (r - 1)*(m:ℝ)<=(p ^ (r - 1)+γ_D)*(m:ℝ) ^ (q - 2):=by
     have hpow:δ ^ (r - 1)<=p ^ (r - 1):=pow_le_pow_left₀ hδ.le hpδ (r - 1)
     have:δ ^ (r - 1)*(m:ℝ)<=p ^ (r - 1)*(m:ℝ) ^ (q - 2) :=
       mul_le_mul hpow hm_ge_q2 hm_pos.le (pow_nonneg hp0.le _)
     nlinarith [pow_nonneg hm_pos.le (q - 2)]
   exact_mod_cast h1.trans (h2.trans hD_ge_real)
 let E_good:Finset (Sym2 (Fin n)) :=
   U.filter (fun e ↦ (transF.filter (fun f ↦ e∈edgesOf (cliqueOf f))).card<=D)
 let transF_good:Finset (Fin q->Fin n) :=
   transF.filter (fun f ↦ edgesOf (cliqueOf f) ⊆ E_good)
 let ℰ:Finset (Finset (Sym2 (Fin n))):=transF_good.image (fun f ↦ edgesOf (cliqueOf f))
 have hbad_edges_card:((U \ E_good).card:ℝ)<=4*(q:ℝ)*(r:ℝ)*ε₁*(m:ℝ) ^ 2:=by
   let typV:Fin q->Finset (Fin n):=fun i ↦
     (V i).filter (fun u ↦ ∀ ℓ:Fin q,ℓ ≠ i →
       (p - 2*ε₁)*(m:ℝ)<=(((V ℓ).filter (G.Adj u)).card:ℝ) ∧
       (((V ℓ).filter (G.Adj u)).card:ℝ)<=(p+2*ε₁)*(m:ℝ))
   let badPairE:Fin q->Fin q->Finset (Sym2 (Fin n)):=fun i j ↦
     ((G.interedges (V i) (V j)).filter (fun uv ↦
       ¬(uv.1∈typV i ∧ ∀ ℓ:Fin q,ℓ ≠ i->ℓ ≠ j →
         (p - 2*ε₁) ^ 2*(m:ℝ) ≤
           ((((V ℓ).filter (G.Adj uv.1)).filter (G.Adj uv.2)).card:ℝ) ∧
         ((((V ℓ).filter (G.Adj uv.1)).filter (G.Adj uv.2)).card:ℝ) ≤
           (p+2*ε₁) ^ 2*(m:ℝ)))).image (fun uv ↦ s(uv.1,uv.2))
   have htyp_in_good:∀ i j:Fin q,i ≠ j->∀ u∈V i,∀ v∈V j,G.Adj u v →
       u∈typV i →
       (∀ ℓ:Fin q,ℓ ≠ i->ℓ ≠ j →
         (p - 2*ε₁) ^ 2*(m:ℝ) ≤
           ((((V ℓ).filter (G.Adj u)).filter (G.Adj v)).card:ℝ) ∧
         ((((V ℓ).filter (G.Adj u)).filter (G.Adj v)).card:ℝ) ≤
           (p+2*ε₁) ^ 2*(m:ℝ)) →
       s(u,v)∈E_good:=by
     intro i j hij u hui v hvj hadj _ hcn
     have heU:s(u,v)∈U :=
       qa.mpr ⟨qs.mpr hadj,i,j,hij,u,hui,v,hvj,rfl⟩
     refine qa.mpr ⟨heU,?_⟩
     let rest:Finset (Fin q):=(qc.erase i).erase j
     have hrest_card:rest.card=q - 2:=by
       rw [rd (ql.mpr ⟨hij.symm,mem_univ j⟩),
         rd (mem_univ i),card_univ,Fintype.card_fin]
       omega
     let τ':Fin (q - 2) ≃ rest:=(Fin.castOrderIso hrest_card.symm).toEquiv.trans rest.equivFin.symm
     let V':Fin (q - 2)->Finset (Fin n):=fun a ↦ V (τ' a).1
     let A':Fin (q - 2)->Finset (Fin n):=fun a ↦ ((V' a).filter (G.Adj u)).filter (G.Adj v)
     have hτ'_ne_i:∀ a:Fin (q - 2),(τ' a).1 ≠ i:=fun a ↦
       (ql.mp (ql.mp (τ' a).2).2).1
     have hτ'_ne_j:∀ a:Fin (q - 2),(τ' a).1 ≠ j:=fun a ↦
       (ql.mp (τ' a).2).1
     have hA'_sz:∀ a:Fin (q - 2),α_q2*(m:ℝ)<=((A' a).card:ℝ):=by
       intro a
       have h1:=(hcn (τ' a).1 (hτ'_ne_i a) (hτ'_ne_j a)).1
       have h2:δ / 2<=p - 2*ε₁:=by linarith
       have h3:α_q2<=(p - 2*ε₁) ^ 2:=by
         have:(δ / 2) ^ 2<=(p - 2*ε₁) ^ 2:=pow_le_pow_left₀ (by positivity) h2 2
         simp only [α_q2]; linarith
       exact (qg h3 hm_pos.le).trans h1
     have hcnt_uv:=hcnt_q2 n m hm1 G V' A' p hpδ hp1
       (fun a ↦ hV_card _) (fun a ↦ (qj _ _).trans (qj _ _)) hA'_sz
       (fun a b hab ↦
         let h:=hunif (τ' a).1 (τ' b).1 (fun h ↦ hab (τ'.injective (q6 h)))
         ⟨h.1.mono hε₁_q2,h.2.trans hε₁_q2⟩)
     have hinj_ext:(transF.filter (fun f ↦ s(u,v)∈edgesOf (cliqueOf f))).card ≤
         ((qc:Finset (Fin (q - 2)->Fin n)).filter
           (fun g ↦ (∀ a,g a∈A' a) ∧ ∀ a b,a ≠ b->G.Adj (g a) (g b))).card:=by
       refine Finset.card_le_card_of_injOn (fun f a ↦ f (τ' a).1) ?_ ?_
       · intro f hf
         obtain ⟨hfT,hfe⟩:=qa.mp (mem_coe.mp hf)
         have hf1:=(qa.mp hfT).2.1
         have hf2:=(qa.mp hfT).2.2
         have hu_in:u∈cliqueOf f:=(qa.mp hfe).2 u (by simp)
         have hv_in:v∈cliqueOf f:=(qa.mp hfe).2 v (by simp)
         have hfi:f i=u:=by
           obtain ⟨i',_,hi'⟩:=qh.mp hu_in
           have heq:i'=i:=by
             by_contra hne; exact qb.mp (hV_disj i' i hne) (hf1 i') (hi' ▸ hui)
           exact heq ▸ hi'
         have hfj:f j=v:=by
           obtain ⟨j',_,hj'⟩:=qh.mp hv_in
           have heq:j'=j:=by
             by_contra hne; exact qb.mp (hV_disj j' j hne) (hf1 j') (hj' ▸ hvj)
           exact heq ▸ hj'
         rw [mem_coe,qa]
         refine ⟨mem_univ _,fun a ↦ qa.mpr ⟨qa.mpr ⟨hf1 _,
           hfi ▸ hf2 i (τ' a).1 (hτ'_ne_i a).symm⟩,hfj ▸ hf2 j (τ' a).1 (hτ'_ne_j a).symm⟩,
           fun a b hab ↦ hf2 _ _ (fun h ↦ hab (τ'.injective (q6 h)))⟩
       · intro f₁ hf₁ f₂ hf₂ heq
         obtain ⟨hfT₁,hfe₁⟩:=qa.mp (mem_coe.mp hf₁)
         obtain ⟨hfT₂,hfe₂⟩:=qa.mp (mem_coe.mp hf₂)
         have hfi1:f₁ i=u:=by
           obtain ⟨i',_,hi'⟩:=qh.mp ((qa.mp hfe₁).2 u (by simp))
           have:i'=i:=by by_contra h; exact qb.mp (hV_disj i' i h) ((qa.mp hfT₁).2.1 i') (hi' ▸ hui)
           exact this ▸ hi'
         have hfj1:f₁ j=v:=by
           obtain ⟨j',_,hj'⟩:=qh.mp ((qa.mp hfe₁).2 v (by simp))
           have:j'=j:=by by_contra h; exact qb.mp (hV_disj j' j h) ((qa.mp hfT₁).2.1 j') (hj' ▸ hvj)
           exact this ▸ hj'
         have hfi2:f₂ i=u:=by
           obtain ⟨i',_,hi'⟩:=qh.mp ((qa.mp hfe₂).2 u (by simp))
           have:i'=i:=by by_contra h; exact qb.mp (hV_disj i' i h) ((qa.mp hfT₂).2.1 i') (hi' ▸ hui)
           exact this ▸ hi'
         have hfj2:f₂ j=v:=by
           obtain ⟨j',_,hj'⟩:=qh.mp ((qa.mp hfe₂).2 v (by simp))
           have:j'=j:=by by_contra h; exact qb.mp (hV_disj j' j h) ((qa.mp hfT₂).2.1 j') (hj' ▸ hvj)
           exact this ▸ hj'
         funext ℓ
         by_cases h1:ℓ=i
         · rw [h1,hfi1,hfi2]
         · by_cases h2:ℓ=j
           · rw [h2,hfj1,hfj2]
           · have hmem:ℓ∈rest:=ql.mpr ⟨h2,ql.mpr ⟨h1,mem_univ ℓ⟩⟩
             have:=congr_fun heq (τ'.symm ⟨ℓ,hmem⟩)
             simpa using this
     have hprodA:∏ a:Fin (q - 2),((A' a).card:ℝ) ≤
         (p+2*ε₁) ^ (2*(q - 2))*(m:ℝ) ^ (q - 2):=by
       calc ∏ a:Fin (q - 2),((A' a).card:ℝ)
          <=∏ _a:Fin (q - 2),((p+2*ε₁) ^ 2*(m:ℝ)) :=
             Finset.prod_le_prod (fun _ _ ↦ q1 _)
               (fun a _ ↦ (hcn (τ' a).1 (hτ'_ne_i a) (hτ'_ne_j a)).2)
         _=((p+2*ε₁) ^ 2*(m:ℝ)) ^ (q - 2):=by simp
         _=(p+2*ε₁) ^ (2*(q - 2))*(m:ℝ) ^ (q - 2):=by rw [mul_pow,← pow_mul]
     have hexp_eq:(q - 2).choose 2+2*(q - 2)=r - 1:=by
       obtain ⟨t,rfl⟩:∃ t,q=t+3:=⟨q - 3,by omega⟩
       simp only [r,q3]
       have ha:t+3 - 2=t+1:=by omega
       have hb:t+1 - 1=t:=by omega
       have hc:t+3 - 1=t+2:=by omega
       rw [ha,hb,hc]
       have hd:(t+3)*(t+2)=(t+1)*t+4*(t+1)+2:=by ring
       rw [hd]
       omega
     have hpow_diff:(p+2*ε₁) ^ (2*(q - 2))<=p ^ (2*(q - 2))+γ_D / 4:=by
       have habs:=abs_pow_sub_pow_le (by linarith) (by linarith:p+2*ε₁<=2)
         hp0.le (by linarith) (2*(q - 2))
       have h1:|p+2*ε₁ - p|=2*ε₁:=by
         rw [show p+2*ε₁ - p=2*ε₁ by ring,abs_of_pos (by positivity)]
       rw [h1] at habs
       have h2:((2*(q - 2):ℕ):ℝ)*(2:ℝ) ^ (2*(q - 2))*(2*ε₁)<=γ_D / 4:=by
         have hqle:((2*(q - 2):ℕ):ℝ)<=2*(q:ℝ):=by
           have:2*(q - 2)<=2*q:=by omega
           exact_mod_cast this
         have:=qg hqle (by positivity:(0:ℝ)<=(2:ℝ) ^ (2*(q - 2))*(2*ε₁))
         linarith
       linarith [(abs_le.mp habs).2]
     have hle_D_real:((transF.filter (fun f ↦ s(u,v)∈edgesOf (cliqueOf f))).card:ℝ) ≤
         (p ^ (r - 1)+γ_D)*(m:ℝ) ^ (q - 2):=by
       have h1:((transF.filter (fun f ↦ s(u,v)∈edgesOf (cliqueOf f))).card:ℝ) ≤
           (p ^ ((q - 2).choose 2)+γ_cnt)*∏ a:Fin (q - 2),((A' a).card:ℝ):=by
         have hhi:=(abs_le.mp hcnt_uv).2
         have hcast:((transF.filter (fun f ↦ s(u,v)∈edgesOf (cliqueOf f))).card:ℝ) ≤
             (((qc:Finset (Fin (q - 2)->Fin n)).filter
               (fun g ↦ (∀ a,g a∈A' a) ∧ ∀ a b,a ≠ b->G.Adj (g a) (g b))).card:ℝ):=by
           exact_mod_cast hinj_ext
         linarith
       have h2:(p ^ ((q - 2).choose 2)+γ_cnt)*(p+2*ε₁) ^ (2*(q - 2)) ≤
           p ^ (r - 1)+γ_D:=by
         have hA:p ^ ((q - 2).choose 2)*p ^ (2*(q - 2))=p ^ (r - 1):=by
           rw [← pow_add,hexp_eq]
         have hB:(p ^ ((q - 2).choose 2)+γ_cnt)*(p+2*ε₁) ^ (2*(q - 2)) ≤
             (p ^ ((q - 2).choose 2)+γ_cnt)*(p ^ (2*(q - 2))+γ_D / 4) :=
           qf hpow_diff (by positivity)
         have hC:p ^ ((q - 2).choose 2)<=1:=pow_le_one₀ hp0.le hp1
         have hD':p ^ (2*(q - 2))<=1:=pow_le_one₀ hp0.le hp1
         have hγcnt_le:γ_cnt<=γ_D / 4:=rf _ _
         have hγD_le1:γ_D<=1:=by
           have:δ ^ (r - 1)<=1:=pow_le_one₀ hδ.le hδ1
           simp only [γ_D]; nlinarith
         nlinarith
       calc ((transF.filter (fun f ↦ s(u,v)∈edgesOf (cliqueOf f))).card:ℝ)
          <=(p ^ ((q - 2).choose 2)+γ_cnt)*((p+2*ε₁) ^ (2*(q - 2))*(m:ℝ) ^ (q - 2)) :=
             h1.trans (qf hprodA (by positivity))
         _=((p ^ ((q - 2).choose 2)+γ_cnt)*(p+2*ε₁) ^ (2*(q - 2)))*(m:ℝ) ^ (q - 2):=by ring
         _<=(p ^ (r - 1)+γ_D)*(m:ℝ) ^ (q - 2) :=
             qg h2 (pow_nonneg hm_pos.le _)
     exact_mod_cast hle_D_real.trans hD_ge_real
   let pairsLT:Finset (Fin q × Fin q):=qc.filter (fun p ↦ p.1 < p.2)
   have hpairsLT_card:pairsLT.card=r:=by
     have h2:2*pairsLT.card=q*(q - 1):=by
       have hdisj:Disjoint pairsLT (qc.filter (fun p:Fin q × Fin q ↦ p.2 < p.1)):=by
         rw [qb]; intro p h1 h2
         exact lt_asymm (qa.mp h1).2 (qa.mp h2).2
       have hu:pairsLT ∪ qc.filter (fun p:Fin q × Fin q ↦ p.2 < p.1) =
           (qc:Finset (Fin q)).offDiag:=by
         ext ⟨a,b⟩
         simp only [pairsLT,qm,qa,mem_univ,true_and,mem_offDiag]
         rcases lt_trichotomy a b with h | rfl | h
         · simp [h,h.ne,h.asymm]
         · simp
         · simp [h,h.ne',h.asymm]
       have hsym:(qc.filter (fun p:Fin q × Fin q ↦ p.2 < p.1)).card=pairsLT.card:=by
         refine qz (fun p _ ↦ (p.2,p.1)) ?_ ?_ ?_
         · intro p hp; exact qa.mpr ⟨mem_univ _,(qa.mp hp).2⟩
         · intro ⟨a₁,b₁⟩ _ ⟨a₂,b₂⟩ _ h; exact Prod.ext (q5 h).2 (q5 h).1
         · intro ⟨a,b⟩ hp; exact ⟨(b,a),qa.mpr ⟨mem_univ _,(qa.mp hp).2⟩,rfl⟩
       have hcard:=Finset.card_union_of_disjoint hdisj
       rw [hu,Finset.offDiag_card,card_univ,Fintype.card_fin,hsym] at hcard
       have hmul:q*(q - 1)=q*q - q:=by rw [Nat.mul_sub_left_distrib,mul_one]
       omega
     simp only [r,q3]; omega
   have hUbad_sub:U \ E_good ⊆ pairsLT.biUnion (fun ij ↦ badPairE ij.1 ij.2):=by
     intro e he
     obtain ⟨heU,hnotG⟩:=qk.mp he
     obtain ⟨heG,i,j,hij,u,hui,v,hvj,rfl⟩:=qa.mp heU
     have hadj:G.Adj u v:=qs.mp heG
     rcases lt_or_gt_of_ne hij with hlt | hgt
     · refine qr.mpr ⟨(i,j),qa.mpr ⟨mem_univ _,hlt⟩,
         qh.mpr ⟨(u,v),qa.mpr ⟨(q7 G).mpr
           ⟨hui,hvj,hadj⟩,fun ⟨ht,hc⟩ ↦ hnotG (htyp_in_good i j hij u hui v hvj hadj ht hc)⟩,rfl⟩⟩
     · refine qr.mpr ⟨(j,i),qa.mpr ⟨mem_univ _,hgt⟩,
         qh.mpr ⟨(v,u),qa.mpr ⟨(q7 G).mpr
           ⟨hvj,hui,hadj.symm⟩,fun ⟨ht,hc⟩ ↦ hnotG (by
             rw [qo]; exact htyp_in_good j i hij.symm v hvj u hui hadj.symm ht hc)⟩,
           qo⟩⟩
   have hbadPair_le:∀ i j:Fin q,i ≠ j →
       ((badPairE i j).card:ℝ)<=4*(q:ℝ)*ε₁*(m:ℝ) ^ 2:=by
     intro i j hij
     have hatyp_i:(((V i) \ typV i).card:ℝ)<=2*(q:ℝ)*ε₁*(m:ℝ):=by
       have hsub:(V i) \ typV i ⊆ (qc.erase i).biUnion (fun ℓ ↦
           (V i).filter (fun u ↦ (((V ℓ).filter (G.Adj u)).card:ℝ) < (p - 2*ε₁)*(m:ℝ)) ∪
           (V i).filter (fun u ↦ (p+2*ε₁)*(m:ℝ) < (((V ℓ).filter (G.Adj u)).card:ℝ))):=by
         intro u hu
         obtain ⟨hui,hnot⟩:=qk.mp hu
         simp only [typV,qa,hui,true_and,not_forall,not_and_or,not_le] at hnot
         obtain ⟨ℓ,hℓi,h | h⟩:=hnot
         · exact qr.mpr ⟨ℓ,ql.mpr ⟨hℓi,mem_univ _⟩,
             q8 _ (qa.mpr ⟨hui,h⟩)⟩
         · exact qr.mpr ⟨ℓ,ql.mpr ⟨hℓi,mem_univ _⟩,
             q9 _ (qa.mpr ⟨hui,h⟩)⟩
       have h1:(((V i) \ typV i).card:ℝ)<=∑ ℓ∈qc.erase i,
           ((((V i).filter (fun u ↦ (((V ℓ).filter (G.Adj u)).card:ℝ) < (p - 2*ε₁)*(m:ℝ))).card:ℝ) +
            (((V i).filter (fun u ↦ (p+2*ε₁)*(m:ℝ) < (((V ℓ).filter (G.Adj u)).card:ℝ))).card:ℝ)):=by
         have hnat:((V i) \ typV i).card<=∑ ℓ∈qc.erase i,
             (((V i).filter (fun u ↦ (((V ℓ).filter (G.Adj u)).card:ℝ) < (p - 2*ε₁)*(m:ℝ))).card +
              ((V i).filter (fun u ↦ (p+2*ε₁)*(m:ℝ) < (((V ℓ).filter (G.Adj u)).card:ℝ))).card) :=
           (qi hsub).trans (card_biUnion_le.trans (sum_le_sum fun _ _ ↦ rh _ _))
         exact_mod_cast hnat
       calc (((V i) \ typV i).card:ℝ)
          <=∑ _ℓ∈qc.erase i,(2*ε₁*(m:ℝ)):=h1.trans (sum_le_sum fun ℓ hℓ ↦ by
             have hℓi:i ≠ ℓ:=(ql.mp hℓ).1.symm
             have hBsz:(m:ℝ)*ε₁<=((V ℓ).card:ℝ):=by
               rw [hV_card ℓ]; nlinarith
             have hat:=atypical_deg_card_lt hm1 G hε₁0 (hV_card i) (hV_card ℓ) Subset.rfl Subset.rfl
               hBsz (hunif i ℓ hℓi).1 (hunif i ℓ hℓi).2
             rw [hV_card ℓ] at hat
             linarith)
         _=((qc.erase i).card:ℝ)*(2*ε₁*(m:ℝ)):=by simp
         _<=(q:ℝ)*(2*ε₁*(m:ℝ)):=qg
             (by exact_mod_cast (card_erase_le.trans (by simp:(qc:Finset (Fin q)).card<=q)))
             (by positivity)
         _=2*(q:ℝ)*ε₁*(m:ℝ):=by ring
     have hatyp_v:∀ u∈typV i,
         (((V j).filter (fun v ↦ ¬(∀ ℓ:Fin q,ℓ ≠ i->ℓ ≠ j →
           (p - 2*ε₁) ^ 2*(m:ℝ)<=((((V ℓ).filter (G.Adj u)).filter (G.Adj v)).card:ℝ) ∧
           ((((V ℓ).filter (G.Adj u)).filter (G.Adj v)).card:ℝ) ≤
             (p+2*ε₁) ^ 2*(m:ℝ)))).card:ℝ)<=2*(q:ℝ)*ε₁*(m:ℝ):=by
       intro u hu
       have hu_deg:=(qa.mp hu).2
       let S_bad_v:=(V j).filter (fun v ↦ ¬(∀ ℓ:Fin q,ℓ ≠ i->ℓ ≠ j →
         (p - 2*ε₁) ^ 2*(m:ℝ)<=((((V ℓ).filter (G.Adj u)).filter (G.Adj v)).card:ℝ) ∧
         ((((V ℓ).filter (G.Adj u)).filter (G.Adj v)).card:ℝ)<=(p+2*ε₁) ^ 2*(m:ℝ)))
       have hsub:S_bad_v ⊆ ((qc.erase i).erase j).biUnion (fun ℓ ↦
           (V j).filter (fun v ↦ ((((V ℓ).filter (G.Adj u)).filter (G.Adj v)).card:ℝ) <
             (p - 2*ε₁)*(((V ℓ).filter (G.Adj u)).card:ℝ)) ∪
           (V j).filter (fun v ↦ (p+2*ε₁)*(((V ℓ).filter (G.Adj u)).card:ℝ) <
             ((((V ℓ).filter (G.Adj u)).filter (G.Adj v)).card:ℝ))):=by
         intro v hv
         obtain ⟨hvj,hnot⟩:=qa.mp hv
         push Not at hnot
         obtain ⟨ℓ,hℓi,hℓj,hfail⟩:=hnot
         have hℓ_mem:ℓ∈(qc.erase i).erase j :=
           ql.mpr ⟨hℓj,ql.mpr ⟨hℓi,mem_univ ℓ⟩⟩
         have huℓ:=hu_deg ℓ hℓi
         refine qr.mpr ⟨ℓ,hℓ_mem,?_⟩
         by_cases hlo:((((V ℓ).filter (G.Adj u)).filter (G.Adj v)).card:ℝ) <
             (p - 2*ε₁)*(((V ℓ).filter (G.Adj u)).card:ℝ)
         · exact q8 _ (qa.mpr ⟨hvj,hlo⟩)
         · push Not at hlo
           have hlo2:(p - 2*ε₁) ^ 2*(m:ℝ) ≤
               ((((V ℓ).filter (G.Adj u)).filter (G.Adj v)).card:ℝ):=by
             have hpos:0<=p - 2*ε₁:=by linarith
             have:=qf huℓ.1 hpos
             nlinarith
           have hhi2:=hfail hlo2
           have hhi:(p+2*ε₁)*(((V ℓ).filter (G.Adj u)).card:ℝ) <
               ((((V ℓ).filter (G.Adj u)).filter (G.Adj v)).card:ℝ):=by
             have:=qf huℓ.2 (by positivity:0<=p+2*ε₁)
             nlinarith
           exact q9 _ (qa.mpr ⟨hvj,hhi⟩)
       have h1:(S_bad_v.card:ℝ)<=∑ ℓ∈(qc.erase i).erase j,
           ((((V j).filter (fun v ↦ ((((V ℓ).filter (G.Adj u)).filter (G.Adj v)).card:ℝ) <
               (p - 2*ε₁)*(((V ℓ).filter (G.Adj u)).card:ℝ))).card:ℝ) +
            (((V j).filter (fun v ↦ (p+2*ε₁)*(((V ℓ).filter (G.Adj u)).card:ℝ) <
               ((((V ℓ).filter (G.Adj u)).filter (G.Adj v)).card:ℝ))).card:ℝ)):=by
         have hnat:S_bad_v.card<=∑ ℓ∈(qc.erase i).erase j,
             (((V j).filter (fun v ↦ ((((V ℓ).filter (G.Adj u)).filter (G.Adj v)).card:ℝ) <
                 (p - 2*ε₁)*(((V ℓ).filter (G.Adj u)).card:ℝ))).card +
              ((V j).filter (fun v ↦ (p+2*ε₁)*(((V ℓ).filter (G.Adj u)).card:ℝ) <
                 ((((V ℓ).filter (G.Adj u)).filter (G.Adj v)).card:ℝ))).card) :=
           (qi hsub).trans (card_biUnion_le.trans (sum_le_sum fun _ _ ↦ rh _ _))
         exact_mod_cast hnat
       calc (S_bad_v.card:ℝ)
          <=∑ _ℓ∈(qc.erase i).erase j,(2*ε₁*(m:ℝ)):=h1.trans (sum_le_sum fun ℓ hℓ ↦ by
             have hℓj:j ≠ ℓ:=(ql.mp hℓ).1.symm
             have hℓi:ℓ ≠ i:=(ql.mp (ql.mp hℓ).2).1
             have hBsz:(m:ℝ)*ε₁<=(((V ℓ).filter (G.Adj u)).card:ℝ):=by
               have:=(hu_deg ℓ hℓi).1
               nlinarith
             have hat:=atypical_deg_card_lt hm1 G hε₁0 (hV_card j) (hV_card ℓ) Subset.rfl
               (qj _ _) hBsz (hunif j ℓ hℓj).1 (hunif j ℓ hℓj).2
             linarith)
         _=(((qc.erase i).erase j).card:ℝ)*(2*ε₁*(m:ℝ)):=by simp
         _<=(q:ℝ)*(2*ε₁*(m:ℝ)):=qg
             (by exact_mod_cast (card_erase_le.trans (card_erase_le.trans (by simp:(qc:Finset (Fin q)).card<=q))))
             (by positivity)
         _=2*(q:ℝ)*ε₁*(m:ℝ):=by ring
     let badV:Fin n->Finset (Fin n):=fun u ↦
       (V j).filter (fun v ↦ ¬(∀ ℓ:Fin q,ℓ ≠ i->ℓ ≠ j →
         (p - 2*ε₁) ^ 2*(m:ℝ)<=((((V ℓ).filter (G.Adj u)).filter (G.Adj v)).card:ℝ) ∧
         ((((V ℓ).filter (G.Adj u)).filter (G.Adj v)).card:ℝ)<=(p+2*ε₁) ^ 2*(m:ℝ)))
     have hbad_pair_sub :
         (G.interedges (V i) (V j)).filter (fun uv ↦
           ¬(uv.1∈typV i ∧ ∀ ℓ:Fin q,ℓ ≠ i->ℓ ≠ j →
             (p - 2*ε₁) ^ 2*(m:ℝ)<=((((V ℓ).filter (G.Adj uv.1)).filter (G.Adj uv.2)).card:ℝ) ∧
             ((((V ℓ).filter (G.Adj uv.1)).filter (G.Adj uv.2)).card:ℝ)<=(p+2*ε₁) ^ 2*(m:ℝ))) ⊆
         (((V i) \ typV i) ×ˢ V j) ∪
         (typV i).biUnion (fun u ↦ (badV u).image (fun v ↦ (u,v))):=by
       intro ⟨u,v⟩ huv
       obtain ⟨hint,hnot⟩:=qa.mp huv
       have hui:=((q7 G).mp hint).1
       have hvj:=((q7 G).mp hint).2.1
       by_cases hu:u∈typV i
       · refine q9 _ (qr.mpr ⟨u,hu,qh.mpr ⟨v,qa.mpr
           ⟨hvj,fun h ↦ hnot ⟨hu,h⟩⟩,rfl⟩⟩)
       · exact q8 _ (mem_product.mpr ⟨qk.mpr ⟨hui,hu⟩,hvj⟩)
     have hcard_nat:(badPairE i j).card ≤
         ((V i) \ typV i).card*m+∑ u∈typV i,(badV u).card:=by
       calc (badPairE i j).card
          <=((G.interedges (V i) (V j)).filter _).card:=rl
         _<=((((V i) \ typV i) ×ˢ V j) ∪ (typV i).biUnion (fun u ↦ (badV u).image (fun v ↦ (u,v)))).card :=
             qi hbad_pair_sub
         _<=(((V i) \ typV i) ×ˢ V j).card +
               ((typV i).biUnion (fun u ↦ (badV u).image (fun v ↦ (u,v)))).card:=rh _ _
         _<=((V i) \ typV i).card*m+∑ u∈typV i,((badV u).image (fun v ↦ (u,v))).card :=
             Nat.add_le_add (by rw [card_product,hV_card j]) card_biUnion_le
         _<=((V i) \ typV i).card*m+∑ u∈typV i,(badV u).card :=
             Nat.add_le_add_left (sum_le_sum fun _ _ ↦ rl) _
     have hcard_r:((badPairE i j).card:ℝ) ≤
         (((V i) \ typV i).card:ℝ)*(m:ℝ)+∑ u∈typV i,((badV u).card:ℝ):=by
       exact_mod_cast hcard_nat
     have hterm1:(((V i) \ typV i).card:ℝ)*(m:ℝ)<=2*(q:ℝ)*ε₁*(m:ℝ) ^ 2:=by
       have:=qg hatyp_i hm_pos.le
       linarith
     have hterm2:∑ u∈typV i,((badV u).card:ℝ)<=2*(q:ℝ)*ε₁*(m:ℝ) ^ 2:=by
       calc _<=∑ _u∈typV i,(2*(q:ℝ)*ε₁*(m:ℝ)):=sum_le_sum hatyp_v
         _=((typV i).card:ℝ)*(2*(q:ℝ)*ε₁*(m:ℝ)):=by simp
         _<=(m:ℝ)*(2*(q:ℝ)*ε₁*(m:ℝ)):=qg
             (by exact_mod_cast (qi (qj _ _)).trans (hV_card i).le) (by positivity)
         _=2*(q:ℝ)*ε₁*(m:ℝ) ^ 2:=by ring
     linarith
   have hsum_bad:((U \ E_good).card:ℝ)<=∑ ij∈pairsLT,((badPairE ij.1 ij.2).card:ℝ):=by
     have hnat:(U \ E_good).card<=∑ ij∈pairsLT,(badPairE ij.1 ij.2).card :=
       (qi hUbad_sub).trans card_biUnion_le
     exact_mod_cast hnat
   calc ((U \ E_good).card:ℝ)
      <=∑ ij∈pairsLT,(4*(q:ℝ)*ε₁*(m:ℝ) ^ 2):=hsum_bad.trans (sum_le_sum fun ij hij ↦
         hbadPair_le ij.1 ij.2 (ne_of_lt (qa.mp hij).2))
     _=(pairsLT.card:ℝ)*(4*(q:ℝ)*ε₁*(m:ℝ) ^ 2):=by simp
     _=4*(q:ℝ)*(r:ℝ)*ε₁*(m:ℝ) ^ 2:=by rw [hpairsLT_card]; ring
 have hℰ_card:(p ^ r - 2*γ_cnt)*(m:ℝ) ^ q<=(ℰ.card:ℝ):=by
   have hcnt_all:=hcnt_q n m hm1 G V V p hpδ hp1 hV_card (fun _ ↦ Subset.rfl)
     (fun i ↦ by rw [hV_card i,one_mul]) (fun i j hij ↦
       ⟨(hunif i j hij).1.mono hε₁_q,(hunif i j hij).2.trans hε₁_q⟩)
   have hprodV:∏ i:Fin q,((V i).card:ℝ)=(m:ℝ) ^ q:=by
     simp [hV_card]
   rw [hprodV] at hcnt_all
   have htot_lo:(p ^ r - γ_cnt)*(m:ℝ) ^ q<=(transF.card:ℝ):=by
     have:=(abs_le.mp hcnt_all).1
     simp only [r]; linarith
   have hbad_edge_deg:∀ e∈U \ E_good,
       (transF.filter (fun f ↦ e∈edgesOf (cliqueOf f))).card<=m ^ (q - 2):=by
     intro e he
     have heU:=(qk.mp he).1
     obtain ⟨_,i,j,hij,u,hui,v,hvj,rfl⟩:=qa.mp heU
     let rest:Finset (Fin q):=(qc.erase i).erase j
     have hrest_card:rest.card=q - 2:=by
       rw [rd (ql.mpr ⟨hij.symm,mem_univ j⟩),
         rd (mem_univ i),card_univ,Fintype.card_fin]
       omega
     refine (Finset.card_le_card_of_injOn (fun f (x:rest) ↦ f x.1) (t:=Fintype.piFinset (fun x:rest ↦ V x.1)) ?_ ?_).trans ?_
     · intro f hf
       rw [mem_coe,Fintype.mem_piFinset]
       intro x
       exact (qa.mp (qa.mp (mem_coe.mp hf)).1).2.1 x.1
     · intro f₁ hf₁ f₂ hf₂ heq
       obtain ⟨hfT₁,hfe₁⟩:=qa.mp (mem_coe.mp hf₁)
       obtain ⟨hfT₂,hfe₂⟩:=qa.mp (mem_coe.mp hf₂)
       have hfi1:f₁ i=u:=by
         obtain ⟨i',_,hi'⟩:=qh.mp ((qa.mp hfe₁).2 u (by simp))
         have:i'=i:=by by_contra h; exact qb.mp (hV_disj i' i h) ((qa.mp hfT₁).2.1 i') (hi' ▸ hui)
         exact this ▸ hi'
       have hfj1:f₁ j=v:=by
         obtain ⟨j',_,hj'⟩:=qh.mp ((qa.mp hfe₁).2 v (by simp))
         have:j'=j:=by by_contra h; exact qb.mp (hV_disj j' j h) ((qa.mp hfT₁).2.1 j') (hj' ▸ hvj)
         exact this ▸ hj'
       have hfi2:f₂ i=u:=by
         obtain ⟨i',_,hi'⟩:=qh.mp ((qa.mp hfe₂).2 u (by simp))
         have:i'=i:=by by_contra h; exact qb.mp (hV_disj i' i h) ((qa.mp hfT₂).2.1 i') (hi' ▸ hui)
         exact this ▸ hi'
       have hfj2:f₂ j=v:=by
         obtain ⟨j',_,hj'⟩:=qh.mp ((qa.mp hfe₂).2 v (by simp))
         have:j'=j:=by by_contra h; exact qb.mp (hV_disj j' j h) ((qa.mp hfT₂).2.1 j') (hj' ▸ hvj)
         exact this ▸ hj'
       funext ℓ
       by_cases h1:ℓ=i
       · rw [h1,hfi1,hfi2]
       · by_cases h2:ℓ=j
         · rw [h2,hfj1,hfj2]
         · exact congr_fun heq ⟨ℓ,ql.mpr ⟨h2,ql.mpr ⟨h1,mem_univ ℓ⟩⟩⟩
     · rw [Fintype.card_piFinset]
       simp [hV_card,hrest_card]
   have hlost_cliques:((transF \ transF_good).card:ℝ)<=γ_cnt*(m:ℝ) ^ q:=by
     have hsub:transF \ transF_good ⊆
         (U \ E_good).biUnion (fun e ↦ transF.filter (fun f ↦ e∈edgesOf (cliqueOf f))):=by
       intro f hf
       obtain ⟨hfT,hnot⟩:=qk.mp hf
       simp only [transF_good,qa,hfT,true_and] at hnot
       rw [Finset.not_subset] at hnot
       obtain ⟨e,heF,heNot⟩:=hnot
       exact qr.mpr ⟨e,qk.mpr ⟨(hcl_props f hfT).2.2.2.1 heF,heNot⟩,
         qa.mpr ⟨hfT,heF⟩⟩
     have hnat:(transF \ transF_good).card<=(U \ E_good).card*m ^ (q - 2) :=
       (qi hsub).trans (card_biUnion_le.trans (by
         calc ∑ e∈U \ E_good,(transF.filter (fun f ↦ e∈edgesOf (cliqueOf f))).card
            <=∑ _e∈U \ E_good,m ^ (q - 2):=sum_le_sum hbad_edge_deg
           _=(U \ E_good).card*m ^ (q - 2):=by simp))
     have hr_le:((transF \ transF_good).card:ℝ)<=((U \ E_good).card:ℝ)*(m:ℝ) ^ (q - 2):=by
       exact_mod_cast hnat
     have hpow_q:(m:ℝ) ^ 2*(m:ℝ) ^ (q - 2)=(m:ℝ) ^ q:=by
       rw [← pow_add,show 2+(q - 2)=q by omega]
     calc ((transF \ transF_good).card:ℝ)
        <=(4*(q:ℝ)*(r:ℝ)*ε₁*(m:ℝ) ^ 2)*(m:ℝ) ^ (q - 2) :=
           hr_le.trans (qg hbad_edges_card (pow_nonneg hm_pos.le _))
       _=(4*(q:ℝ)*(r:ℝ)*ε₁)*(m:ℝ) ^ q:=by rw [mul_assoc,hpow_q]
       _<=γ_cnt*(m:ℝ) ^ q:=qg hε₁_bad (pow_nonneg hm_pos.le _)
   have hℰ_eq:ℰ.card=transF_good.card :=
     Finset.card_image_of_injOn (hedges_inj.mono (qj _ _))
   have hdiff:((transF \ transF_good).card:ℝ)+(transF_good.card:ℝ)=(transF.card:ℝ):=by
     exact_mod_cast Finset.card_sdiff_add_card_eq_card (qj _ transF)
   rw [hℰ_eq]
   linarith
 have hℰ_unif:∀ F∈ℰ,F ⊆ U ∧ F.card=r:=by
   intro F hF
   obtain ⟨f,hf,rfl⟩:=qh.mp hF
   have hp:=hcl_props f (qa.mp hf).1
   exact ⟨hp.2.2.2.1,hp.2.2.2.2⟩
 have hℰ_deg:∀ e∈U,(ℰ.filter (fun F ↦ e∈F)).card<=D:=by
   intro e _
   by_cases he:e∈E_good
   · have h1:(ℰ.filter (fun F ↦ e∈F)).card ≤
         (transF.filter (fun f ↦ e∈edgesOf (cliqueOf f))).card:=by
       have hsub:ℰ.filter (fun F ↦ e∈F) ⊆
           (transF.filter (fun f ↦ e∈edgesOf (cliqueOf f))).image (fun f ↦ edgesOf (cliqueOf f)):=by
         intro F hF
         obtain ⟨hFℰ,heF⟩:=qa.mp hF
         obtain ⟨f,hf,rfl⟩:=qh.mp hFℰ
         exact qh.mpr ⟨f,qa.mpr ⟨(qa.mp hf).1,heF⟩,rfl⟩
       exact (qi hsub).trans rl
     exact h1.trans (qa.mp he).2
   · have hemp:ℰ.filter (fun F ↦ e∈F)=∅:=by
       rw [eq_empty_iff_forall_notMem]
       intro F hF
       obtain ⟨hFℰ,heF⟩:=qa.mp hF
       obtain ⟨f,hf,rfl⟩:=qh.mp hFℰ
       exact he ((qa.mp hf).2 heF)
     simp [hemp]
 have hℰ_codeg:∀ e₁∈U,∀ e₂∈U,e₁ ≠ e₂ →
     ((ℰ.filter (fun F ↦ e₁∈F ∧ e₂∈F)).card:ℝ)<=β*(D:ℝ):=by
   intro e₁ he₁ e₂ he₂ hne
   obtain ⟨_,i₁,j₁,hij₁,u₁,hu₁,v₁,hv₁,rfl⟩:=qa.mp he₁
   obtain ⟨_,i₂,j₂,hij₂,u₂,hu₂,v₂,hv₂,rfl⟩:=qa.mp he₂
   have hnat:(ℰ.filter (fun F ↦ s(u₁,v₁)∈F ∧ s(u₂,v₂)∈F)).card<=m ^ (q - 3):=by
     have hcard3:3<=({i₁,j₁,i₂,j₂}:Finset (Fin q)).card ∨
         (ℰ.filter (fun F ↦ s(u₁,v₁)∈F ∧ s(u₂,v₂)∈F))=∅:=by
       by_cases hsub:({i₂,j₂}:Finset (Fin q)) ⊆ {i₁,j₁}
       ·
         right
         rw [eq_empty_iff_forall_notMem]
         intro F hF
         obtain ⟨hFℰ,h1F,h2F⟩:=qa.mp hF
         obtain ⟨f,hf,rfl⟩:=qh.mp hFℰ
         have hf1:=(qa.mp (qa.mp hf).1).2.1
         have hfi1:f i₁=u₁:=by
           obtain ⟨a,_,ha⟩:=qh.mp ((qa.mp h1F).2 u₁ (by simp))
           have:a=i₁:=by by_contra h; exact qb.mp (hV_disj a i₁ h) (hf1 a) (ha ▸ hu₁)
           exact this ▸ ha
         have hfj1:f j₁=v₁:=by
           obtain ⟨a,_,ha⟩:=qh.mp ((qa.mp h1F).2 v₁ (by simp))
           have:a=j₁:=by by_contra h; exact qb.mp (hV_disj a j₁ h) (hf1 a) (ha ▸ hv₁)
           exact this ▸ ha
         have hfi2:f i₂=u₂:=by
           obtain ⟨a,_,ha⟩:=qh.mp ((qa.mp h2F).2 u₂ (by simp))
           have:a=i₂:=by by_contra h; exact qb.mp (hV_disj a i₂ h) (hf1 a) (ha ▸ hu₂)
           exact this ▸ ha
         have hfj2:f j₂=v₂:=by
           obtain ⟨a,_,ha⟩:=qh.mp ((qa.mp h2F).2 v₂ (by simp))
           have:a=j₂:=by by_contra h; exact qb.mp (hV_disj a j₂ h) (hf1 a) (ha ▸ hv₂)
           exact this ▸ ha
         have hi2m:i₂∈({i₁,j₁}:Finset (Fin q)):=hsub (by simp)
         have hj2m:j₂∈({i₁,j₁}:Finset (Fin q)):=hsub (by simp)
         simp only [qp,ro] at hi2m hj2m
         rcases hi2m with rfl | rfl <;> rcases hj2m with rfl | rfl
         · exact hij₂ rfl
         · exact hne (by rw [← hfi1,← hfj1,← hfi2,← hfj2])
         · exact hne (by rw [← hfi1,← hfj1,← hfi2,← hfj2,qo])
         · exact hij₂ rfl
       · left
         rw [Finset.not_subset] at hsub
         obtain ⟨k₀,hk₀_in,hk₀_not⟩:=hsub
         have hsub3:insert k₀ ({i₁,j₁}:Finset (Fin q)) ⊆ {i₁,j₁,i₂,j₂}:=by
           intro x hx
           simp only [qp,ro] at hx hk₀_in ⊢
           rcases hx with rfl | rfl | rfl
           · rcases hk₀_in with rfl | rfl <;> simp
           · simp
           · simp
         have h3:(insert k₀ ({i₁,j₁}:Finset (Fin q))).card=3:=by
           rw [card_insert_of_notMem hk₀_not,card_pair hij₁]
         exact h3 ▸ qi hsub3
     rcases hcard3 with h3 | hemp
     · let fixed:Finset (Fin q):={i₁,j₁,i₂,j₂}
       let free:Finset (Fin q):=qc \ fixed
       have hfree_le:free.card<=q - 3:=by
         rw [Finset.card_sdiff_of_subset (subset_univ fixed),card_univ,Fintype.card_fin]
         have hfixed3:3<=fixed.card:=h3
         omega
       have hstep1:(ℰ.filter (fun F ↦ s(u₁,v₁)∈F ∧ s(u₂,v₂)∈F)).card ≤
           (transF.filter (fun f ↦ s(u₁,v₁)∈edgesOf (cliqueOf f) ∧
             s(u₂,v₂)∈edgesOf (cliqueOf f))).card:=by
         have hsub:ℰ.filter (fun F ↦ s(u₁,v₁)∈F ∧ s(u₂,v₂)∈F) ⊆
             (transF.filter (fun f ↦ s(u₁,v₁)∈edgesOf (cliqueOf f) ∧
               s(u₂,v₂)∈edgesOf (cliqueOf f))).image (fun f ↦ edgesOf (cliqueOf f)):=by
           intro F hF
           obtain ⟨hFℰ,h1F,h2F⟩:=qa.mp hF
           obtain ⟨f,hf,rfl⟩:=qh.mp hFℰ
           exact qh.mpr ⟨f,qa.mpr ⟨(qa.mp hf).1,h1F,h2F⟩,rfl⟩
         exact (qi hsub).trans rl
       refine hstep1.trans ?_
       refine (Finset.card_le_card_of_injOn (fun f (x:free) ↦ f x.1)
         (t:=Fintype.piFinset (fun x:free ↦ V x.1)) ?_ ?_).trans ?_
       · intro f hf
         rw [mem_coe,Fintype.mem_piFinset]
         intro x; exact (qa.mp (qa.mp (mem_coe.mp hf)).1).2.1 x.1
       · intro f₁ hf₁ f₂ hf₂ heq
         obtain ⟨hfT₁,h1₁,h2₁⟩:=qa.mp (mem_coe.mp hf₁)
         obtain ⟨hfT₂,h1₂,h2₂⟩:=qa.mp (mem_coe.mp hf₂)
         have hfix:∀ f∈transF,s(u₁,v₁)∈edgesOf (cliqueOf f) →
             s(u₂,v₂)∈edgesOf (cliqueOf f) →
             f i₁=u₁ ∧ f j₁=v₁ ∧ f i₂=u₂ ∧ f j₂=v₂:=by
           intro f hfT h1F h2F
           have hf1:=(qa.mp hfT).2.1
           refine ⟨?_,?_,?_,?_⟩
           · obtain ⟨a,_,ha⟩:=qh.mp ((qa.mp h1F).2 u₁ (by simp))
             have:a=i₁:=by by_contra h; exact qb.mp (hV_disj a i₁ h) (hf1 a) (ha ▸ hu₁)
             exact this ▸ ha
           · obtain ⟨a,_,ha⟩:=qh.mp ((qa.mp h1F).2 v₁ (by simp))
             have:a=j₁:=by by_contra h; exact qb.mp (hV_disj a j₁ h) (hf1 a) (ha ▸ hv₁)
             exact this ▸ ha
           · obtain ⟨a,_,ha⟩:=qh.mp ((qa.mp h2F).2 u₂ (by simp))
             have:a=i₂:=by by_contra h; exact qb.mp (hV_disj a i₂ h) (hf1 a) (ha ▸ hu₂)
             exact this ▸ ha
           · obtain ⟨a,_,ha⟩:=qh.mp ((qa.mp h2F).2 v₂ (by simp))
             have:a=j₂:=by by_contra h; exact qb.mp (hV_disj a j₂ h) (hf1 a) (ha ▸ hv₂)
             exact this ▸ ha
         have hf1_eq:=hfix f₁ hfT₁ h1₁ h2₁
         have hf2_eq:=hfix f₂ hfT₂ h1₂ h2₂
         funext ℓ
         by_cases hℓ:ℓ∈fixed
         · simp only [fixed,qp,ro] at hℓ
           rcases hℓ with rfl | rfl | rfl | rfl
           · exact hf1_eq.1.trans hf2_eq.1.symm
           · exact hf1_eq.2.1.trans hf2_eq.2.1.symm
           · exact hf1_eq.2.2.1.trans hf2_eq.2.2.1.symm
           · exact hf1_eq.2.2.2.trans hf2_eq.2.2.2.symm
         · exact congr_fun heq ⟨ℓ,qk.mpr ⟨mem_univ ℓ,hℓ⟩⟩
       · rw [Fintype.card_piFinset]
         simp only [hV_card,Finset.prod_const,Finset.card_univ,Fintype.card_coe]
         exact Nat.pow_le_pow_right (by omega) hfree_le
     · rw [hemp,card_empty]; exact Nat.zero_le _
   have hm_β:1 / (β*δ ^ (r - 1))<=(m:ℝ) :=
     (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_left _ _).trans (re _ _)).trans hm)
   have h1:1<=β*δ ^ (r - 1)*(m:ℝ):=by
     have:=(div_le_iff₀ (by positivity:(0:ℝ) < β*δ ^ (r - 1))).mp hm_β
     linarith
   have h2:(m:ℝ) ^ (q - 3)<=β*(D:ℝ):=by
     have hpow_m:(m:ℝ) ^ (q - 3)*(m:ℝ)=(m:ℝ) ^ (q - 2):=by
       rw [← pow_succ,show q - 3+1=q - 2 by omega]
     have hpow_p:δ ^ (r - 1)<=p ^ (r - 1):=pow_le_pow_left₀ hδ.le hpδ (r - 1)
     have hD_lo:δ ^ (r - 1)*(m:ℝ) ^ (q - 2)<=(D:ℝ):=by
       have:δ ^ (r - 1)*(m:ℝ) ^ (q - 2)<=(p ^ (r - 1)+γ_D)*(m:ℝ) ^ (q - 2) :=
         qg (by linarith) (pow_nonneg hm_pos.le _)
       exact this.trans hD_ge_real
     calc (m:ℝ) ^ (q - 3)
        <=(m:ℝ) ^ (q - 3)*(β*δ ^ (r - 1)*(m:ℝ)) :=
           le_mul_of_one_le_right (pow_nonneg hm_pos.le _) h1
       _=β*(δ ^ (r - 1)*((m:ℝ) ^ (q - 3)*(m:ℝ))):=by ring
       _=β*(δ ^ (r - 1)*(m:ℝ) ^ (q - 2)):=by rw [hpow_m]
       _<=β*(D:ℝ):=qf hD_lo hβ0.le
   exact (by exact_mod_cast hnat:((ℰ.filter _).card:ℝ)<=(m:ℝ) ^ (q - 3)).trans h2
 obtain ⟨ℳ,hℳ_sub,hℳ_disj,hℳ_card⟩ :=
   hnibble U ℰ D hD_ge_D0 hℰ_unif hℰ_deg hℰ_codeg
 have hrec_ex:∀ F∈ℳ,∃ f∈transF_good,edgesOf (cliqueOf f)=F :=
   fun F hF ↦ qh.mp (hℳ_sub hF)
 let 𝒬:Finset (Finset (Fin n)):=ℳ.attach.image (fun F ↦ cliqueOf (hrec_ex F.1 F.2).choose)
 have hQ_inj:Function.Injective (fun F:{ F // F∈ℳ } ↦ cliqueOf (hrec_ex F.1 F.2).choose):=by
   intro F₁ F₂ heq
   dsimp only at heq
   have h1:=(hrec_ex F₁.1 F₁.2).choose_spec.2
   have h2:=(hrec_ex F₂.1 F₂.2).choose_spec.2
   exact q6 (by rw [← h1,heq,h2])
 have hQ_card:𝒬.card=ℳ.card:=by
   rw [Finset.card_image_of_injective _ hQ_inj,Finset.card_attach]
 refine ⟨𝒬,?_,?_,?_⟩
 · intro Q hQ
   obtain ⟨F,_,rfl⟩:=qh.mp hQ
   have hfT:=(qa.mp (hrec_ex F.1 F.2).choose_spec.1).1
   have hp:=hcl_props _ hfT
   exact ⟨hp.1,hp.2.1,hp.2.2.1⟩
 · intro Q₁ hQ₁ Q₂ hQ₂ hne
   obtain ⟨F₁,_,rfl⟩:=qh.mp hQ₁
   obtain ⟨F₂,_,rfl⟩:=qh.mp hQ₂
   have hFne:F₁.1 ≠ F₂.1:=fun heq ↦ hne (by have h:=q6 heq; rw [h])
   have hdisjF:=hℳ_disj F₁.1 F₁.2 F₂.1 F₂.2 hFne
   rw [← (hrec_ex F₁.1 F₁.2).choose_spec.2,← (hrec_ex F₂.1 F₂.2).choose_spec.2] at hdisjF
   by_contra hgt
   push Not at hgt
   obtain ⟨u,hu,v,hv,huv⟩:=Finset.one_lt_card.mp hgt
   have hcl1:=(hcl_props _ (qa.mp (hrec_ex F₁.1 F₁.2).choose_spec.1).1).2.1
   have hadj:G.Adj u v:=hcl1 (qq.mp hu).1 (qq.mp hv).1 huv
   have h1:s(u,v)∈edgesOf (cliqueOf (hrec_ex F₁.1 F₁.2).choose) :=
     qa.mpr ⟨qs.mpr hadj,fun x hx ↦ by
       rcases qe.mp hx with rfl | rfl
       · exact (qq.mp hu).1
       · exact (qq.mp hv).1⟩
   have h2:s(u,v)∈edgesOf (cliqueOf (hrec_ex F₂.1 F₂.2).choose) :=
     qa.mpr ⟨qs.mpr hadj,fun x hx ↦ by
       rcases qe.mp hx with rfl | rfl
       · exact (qq.mp hu).2
       · exact (qq.mp hv).2⟩
   exact qb.mp hdisjF h1 h2
 ·
   rw [hQ_card]
   have hD_pos:(0:ℝ) < (D:ℝ):=by
     have:0 < D:=ri (by omega) hD_ge_D0
     exact_mod_cast this
   have hpow_r:p ^ r=p*p ^ (r - 1):=by
     rw [← pow_succ',show r - 1+1=r by omega]
   have hpow_q:(m:ℝ) ^ q=(m:ℝ) ^ 2*(m:ℝ) ^ (q - 2):=by
     rw [← pow_add,show 2+(q - 2)=q by omega]
   have h2γ_cnt:2*γ_cnt<=(η / 4)*p ^ r:=by
     have h1:γ_cnt<=η*δ ^ r / 16:=min_le_left _ _
     have h2:δ ^ r<=p ^ r:=pow_le_pow_left₀ hδ.le hpδ r
     nlinarith
   have h2γ_D:2*γ_D<=(η / 4)*p ^ (r - 1):=by
     have h2:δ ^ (r - 1)<=p ^ (r - 1):=pow_le_pow_left₀ hδ.le hpδ (r - 1)
     have h3:=qf h2 (by positivity:(0:ℝ)<=η / 8)
     have h4:0<=η*p ^ (r - 1):=mul_nonneg hη.le (pow_nonneg hp0.le _)
     simp only [γ_D]; linarith
   have hℰ_lo:(1 - η / 4)*p ^ r*(m:ℝ) ^ q<=(ℰ.card:ℝ):=by
     have h1:(1 - η / 4)*p ^ r<=p ^ r - 2*γ_cnt:=by linarith
     exact (qg h1 (pow_nonneg hm_pos.le _)).trans hℰ_card
   have hD_hi:(D:ℝ)<=(1+η / 4)*p ^ (r - 1)*(m:ℝ) ^ (q - 2):=by
     have h1:p ^ (r - 1)+2*γ_D<=(1+η / 4)*p ^ (r - 1):=by linarith
     exact hD_le_real.trans (qg h1 (pow_nonneg hm_pos.le _))
   have hnum_frac:(p - η)*(m:ℝ) ^ 2<=(1 - γ_nib)*((ℰ.card:ℝ) / (D:ℝ)):=by
     by_cases hpη:0<=p - η
     · rw [mul_div_assoc',le_div_iff₀ hD_pos]
       have h1:(p - η)*(m:ℝ) ^ 2*(D:ℝ) ≤
           (p - η)*(1+η / 4)*p ^ (r - 1)*(m:ℝ) ^ q:=by
         calc (p - η)*(m:ℝ) ^ 2*(D:ℝ)
            <=(p - η)*(m:ℝ) ^ 2*((1+η / 4)*p ^ (r - 1)*(m:ℝ) ^ (q - 2)) :=
               qf hD_hi (mul_nonneg hpη (sq_nonneg _))
           _=(p - η)*(1+η / 4)*p ^ (r - 1)*((m:ℝ) ^ 2*(m:ℝ) ^ (q - 2)):=by ring
           _=(p - η)*(1+η / 4)*p ^ (r - 1)*(m:ℝ) ^ q:=by rw [hpow_q]
       have halg:(p - η)*(1+η / 4)<=(1 - η / 4)*(1 - η / 4)*p:=by
         have hpη_le:p*η<=η:=mul_le_of_le_one_left hη.le hp1
         nlinarith [mul_nonneg hp0.le (sq_nonneg η),sq_nonneg η]
       calc (p - η)*(m:ℝ) ^ 2*(D:ℝ)
          <=(p - η)*(1+η / 4)*p ^ (r - 1)*(m:ℝ) ^ q:=h1
         _<=((1 - η / 4)*(1 - η / 4)*p)*p ^ (r - 1)*(m:ℝ) ^ q :=
             qg
               (qg halg (pow_nonneg hp0.le _)) (pow_nonneg hm_pos.le _)
         _=(1 - γ_nib)*((1 - η / 4)*p ^ r*(m:ℝ) ^ q):=by
             simp only [γ_nib,hpow_r]; ring
         _<=(1 - γ_nib)*(ℰ.card:ℝ) :=
             qf hℰ_lo (by simp only [γ_nib]; linarith)
     · push Not at hpη
       have hl:(p - η)*(m:ℝ) ^ 2<=0:=mul_nonpos_of_nonpos_of_nonneg hpη.le (sq_nonneg _)
       have hr':0<=(1 - γ_nib)*((ℰ.card:ℝ) / (D:ℝ)) :=
         mul_nonneg (by simp only [γ_nib]; linarith) (div_nonneg (q1 _) hD_pos.le)
       exact hl.trans hr'
   exact hnum_frac.trans hℳ_card
end OMA.Erdos81_erdos_81_R1_H2_R1_H2
theorem OMA.erdos81_h2:OMA.R_Erdos81_erdos_81_R1.H2 :=
 OMA.R_Erdos81_erdos_81_R1_H2_R1.main
   OMA.Erdos81_erdos_81_R1_H2_R1_H1.main_aux
   OMA.Erdos81_erdos_81_R1_H2_R1_H2.main_aux
end CompositionH2
section CompositionH3
namespace Galvin95
open SimpleGraph Finset
lemma exists_stable_matching {a:ℕ} (S:Finset (Fin a × Fin a))
   (rRow:Fin a->Fin a->ℕ) (rCol:Fin a->Fin a->ℕ)
   (hRow_inj:∀ i j₁ j₂,j₁ ≠ j₂->rRow i j₁ ≠ rRow i j₂)
   (hCol_inj:∀ j i₁ i₂,i₁ ≠ i₂->rCol j i₁ ≠ rCol j i₂) :
   ∃ K ⊆ S,
     (∀ i j₁ j₂,(i,j₁)∈K->(i,j₂)∈K->j₁=j₂) ∧
     (∀ i₁ i₂ j,(i₁,j)∈K->(i₂,j)∈K->i₁=i₂) ∧
     (∀ e∈S \ K,
       (∃ j',(e.1,j')∈K ∧ rRow e.1 e.2 < rRow e.1 j') ∨
       (∃ i',(i',e.2)∈K ∧ rCol e.2 e.1 < rCol e.2 i')):=by
 let topProp:Finset (Fin a × Fin a)->Finset (Fin a × Fin a):=fun A ↦
   A.filter (fun e ↦ ∀ j',(e.1,j')∈A->rRow e.1 j'<=rRow e.1 e.2)
 have htop_sub:∀ A,topProp A ⊆ A:=fun A ↦ qj _ _
 have htop_row_uniq:∀ A i j₁ j₂,(i,j₁)∈topProp A->(i,j₂)∈topProp A->j₁=j₂:=by
   intro A i j₁ j₂ h1 h2
   rw [qa] at h1 h2
   have hle1:rRow i j₂<=rRow i j₁:=h1.2 j₂ h2.1
   have hle2:rRow i j₁<=rRow i j₂:=h2.2 j₁ h1.1
   by_contra hne
   exact hRow_inj i j₁ j₂ hne (le_antisymm hle2 hle1)
 have htop_exists:∀ A i j,(i,j)∈A →
     ∃ j',(i,j')∈topProp A ∧ rRow i j<=rRow i j':=by
   intro A i j hij
   let rowA:=(qc:Finset (Fin a)).filter (fun j' ↦ (i,j')∈A)
   have hne:rowA.Nonempty:=⟨j,qa.mpr ⟨mem_univ j,hij⟩⟩
   obtain ⟨j',hj'mem,hj'max⟩:=Finset.exists_max_image rowA (fun j' ↦ rRow i j') hne
   rw [qa] at hj'mem
   refine ⟨j',qa.mpr ⟨hj'mem.2,fun j'' hj'' ↦ hj'max j'' (qa.mpr ⟨mem_univ _,hj''⟩)⟩,
     hj'max j (qa.mpr ⟨mem_univ _,hij⟩)⟩
 have hiter:∀ t:ℕ,∀ A ⊆ S,A.card=t →
     (∀ e∈S \ A,∃ i',(i',e.2)∈topProp A ∧ rCol e.2 e.1 < rCol e.2 i') →
     ∃ K ⊆ S,
       (∀ i j₁ j₂,(i,j₁)∈K->(i,j₂)∈K->j₁=j₂) ∧
       (∀ i₁ i₂ j,(i₁,j)∈K->(i₂,j)∈K->i₁=i₂) ∧
       (∀ e∈S \ K,
         (∃ j',(e.1,j')∈K ∧ rRow e.1 e.2 < rRow e.1 j') ∨
         (∃ i',(i',e.2)∈K ∧ rCol e.2 e.1 < rCol e.2 i')):=by
   intro t
   induction t with
   | zero =>
     intro A hAS hA0 hInv
     have hAe:A=∅:=card_eq_zero.mp hA0
     subst hAe
     refine ⟨∅,empty_subset S,by simp,by simp,?_⟩
     intro e he
     rw [sdiff_empty] at he
     have h1:=hInv e (by simpa using he)
     rcases h1 with ⟨i',hi',_⟩
     simp [topProp] at hi'
   | succ t ih =>
     intro A hAS hAc hInv
     by_cases hcol:∀ i₁ i₂ j,(i₁,j)∈topProp A->(i₂,j)∈topProp A->i₁=i₂
     · refine ⟨topProp A,(htop_sub A).trans hAS,htop_row_uniq A,hcol,?_⟩
       intro e he
       rw [qk] at he
       by_cases heA:e∈A
       · left
         obtain ⟨j',hj'top,hle⟩:=htop_exists A e.1 e.2 heA
         have hne:e.2 ≠ j':=fun h ↦ he.2 (by rwa [← h] at hj'top)
         have hlt:rRow e.1 e.2 < rRow e.1 j' :=
           lt_of_le_of_ne hle (hRow_inj e.1 e.2 j' hne)
         exact ⟨j',hj'top,hlt⟩
       · right
         exact hInv e (qk.mpr ⟨he.1,heA⟩)
     · push Not at hcol
       rcases hcol with ⟨i₁,i₂,j₀,h1,h2,hne⟩
       have hlt_or:rCol j₀ i₁ < rCol j₀ i₂ ∨ rCol j₀ i₂ < rCol j₀ i₁:=by
         have:=hCol_inj j₀ i₁ i₂ hne
         omega
       have hstep:∀ ilo iwin:Fin a,
           (ilo,j₀)∈topProp A->(iwin,j₀)∈topProp A →
           rCol j₀ ilo < rCol j₀ iwin →
           ∃ K ⊆ S,
             (∀ i j₁ j₂,(i,j₁)∈K->(i,j₂)∈K->j₁=j₂) ∧
             (∀ i₁ i₂ j,(i₁,j)∈K->(i₂,j)∈K->i₁=i₂) ∧
             (∀ e∈S \ K,
               (∃ j',(e.1,j')∈K ∧ rRow e.1 e.2 < rRow e.1 j') ∨
               (∃ i',(i',e.2)∈K ∧ rCol e.2 e.1 < rCol e.2 i')):=by
         intro ilo iwin hlo hwin hlt
         have hne_lw:ilo ≠ iwin:=fun h ↦ by subst h; omega
         let A':=A.erase (ilo,j₀)
         have hA'sub:A' ⊆ S:=(rn _ _).trans hAS
         have hA'card:A'.card=t:=by
           rw [rd (htop_sub A hlo),hAc]; omega
         have hkeep:∀ e∈topProp A,e ≠ (ilo,j₀)->e∈topProp A':=by
           intro e he hne_e
           rw [qa] at he ⊢
           exact ⟨ql.mpr ⟨hne_e,he.1⟩,fun j' hj' ↦ he.2 j' (rn _ _ hj')⟩
         have hwin':(iwin,j₀)∈topProp A' :=
           hkeep (iwin,j₀) hwin (fun h ↦ hne_lw (q5 h).1.symm)
         refine ih A' hA'sub hA'card ?_
         intro e he
         rw [qk] at he
         by_cases he_eq:e=(ilo,j₀)
         · rw [he_eq]
           exact ⟨iwin,hwin',hlt⟩
         · have heNotA:e ∉ A:=fun h ↦ he.2 (ql.mpr ⟨he_eq,h⟩)
           obtain ⟨i',hi'top,hi'lt⟩:=hInv e (qk.mpr ⟨he.1,heNotA⟩)
           by_cases hi'_eq:(i',e.2)=(ilo,j₀)
           · have hi'lo:i'=ilo:=(q5 hi'_eq).1
             have hej0:e.2=j₀:=(q5 hi'_eq).2
             rw [hej0]
             exact ⟨iwin,hwin',lt_trans (by rwa [hej0,hi'lo] at hi'lt) hlt⟩
           · exact ⟨i',hkeep (i',e.2) hi'top hi'_eq,hi'lt⟩
       rcases hlt_or with h | h
       · exact hstep i₁ i₂ h1 h2 h
       · exact hstep i₂ i₁ h2 h1 h
 exact hiter S.card S Subset.rfl rfl (by simp)
lemma galvin_list_coloring {α:Type*} [DecidableEq α] {a:ℕ} (ha:1<=a)
   (L:Fin a × Fin a->Finset α) (hL:∀ e:Fin a × Fin a,a<=(L e).card) :
   ∃ f:Fin a × Fin a->α,
     (∀ e:Fin a × Fin a,f e∈L e) ∧
     (∀ i j₁ j₂:Fin a,j₁ ≠ j₂->f (i,j₁) ≠ f (i,j₂)) ∧
     (∀ i₁ i₂ j:Fin a,i₁ ≠ i₂->f (i₁,j) ≠ f (i₂,j)):=by
 let rRow:Fin a->Fin a->ℕ:=fun i j ↦ (i.val+j.val) % a
 let rCol:Fin a->Fin a->ℕ:=fun j i ↦ a - 1 - (i.val+j.val) % a
 have hRow_inj:∀ i j₁ j₂:Fin a,j₁ ≠ j₂->rRow i j₁ ≠ rRow i j₂:=by
   intro i j₁ j₂ hne hEq
   dsimp [rRow] at hEq
   have h1:=j₁.isLt
   have h2:=j₂.isLt
   have h3:(i.val+j₁.val) % a=(i.val+j₂.val) % a:=hEq
   have hne_v:j₁.val ≠ j₂.val:=fun h ↦ hne (Fin.ext h)
   have hlt:i.val+j₁.val < 2*a:=by omega
   have hlt2:i.val+j₂.val < 2*a:=by omega
   have hmod:∀ x:ℕ,x < 2*a->x % a=if x < a then x else x - a:=by
     intro x hx
     split_ifs with hxa
     · exact Nat.mod_eq_of_lt hxa
     · have hsum:x=a+(x - a):=by omega
       conv_lhs => rw [hsum]
       rw [Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
   rw [hmod _ hlt,hmod _ hlt2] at h3
   split_ifs at h3 <;> omega
 have hCol_inj:∀ j i₁ i₂:Fin a,i₁ ≠ i₂->rCol j i₁ ≠ rCol j i₂:=by
   intro j i₁ i₂ hne hEq
   dsimp [rCol] at hEq
   have hm1:(i₁.val+j.val) % a < a:=Nat.mod_lt _ (by omega)
   have hm2:(i₂.val+j.val) % a < a:=Nat.mod_lt _ (by omega)
   have heq_mod:(j.val+i₁.val) % a=(j.val+i₂.val) % a:=by
     rw [add_comm j.val i₁.val,add_comm j.val i₂.val]; omega
   exact hRow_inj j i₁ i₂ hne heq_mod
 let outN:Finset (Fin a × Fin a)->(Fin a × Fin a)->Finset (Fin a × Fin a):=fun S e ↦
   S.filter (fun e' ↦
     (e'.1=e.1 ∧ rRow e.1 e.2 < rRow e.1 e'.2) ∨
     (e'.2=e.2 ∧ rCol e.2 e.1 < rCol e.2 e'.1))
 have hout_univ:∀ e:Fin a × Fin a,(outN qc e).card < a:=by
   intro ⟨i,j⟩
   let c:=rRow i j
   have hc_lt:c < a:=Nat.mod_lt _ (by omega)
   have hsub:outN qc (i,j) ⊆
       ((qc:Finset (Fin a)).filter (fun j' ↦ c < rRow i j')).image (fun j' ↦ (i,j')) ∪
       ((qc:Finset (Fin a)).filter (fun i' ↦ rRow i' j < c)).image (fun i' ↦ (i',j)):=by
     intro ⟨i',j'⟩ hmem
     rw [qa] at hmem
     rcases hmem.2 with ⟨rfl,hlt⟩ | ⟨rfl,hlt⟩
     · exact q8 _ (qh.mpr ⟨j',qa.mpr ⟨mem_univ _,hlt⟩,rfl⟩)
     · have hlt':rRow i' j' < c:=by
         dsimp [rCol,c,rRow] at hlt ⊢
         have hm1:(i.val+j'.val) % a < a:=Nat.mod_lt _ (by omega)
         have hm2:(i'.val+j'.val) % a < a:=Nat.mod_lt _ (by omega)
         omega
       exact q9 _ (qh.mpr ⟨i',qa.mpr ⟨mem_univ _,hlt'⟩,rfl⟩)
   have hrow_card:((qc:Finset (Fin a)).filter (fun j' ↦ c < rRow i j')).card<=a - 1 - c:=by
     have hinj:(((qc:Finset (Fin a)).filter (fun j' ↦ c < rRow i j')).image (rRow i)).card =
         ((qc:Finset (Fin a)).filter (fun j' ↦ c < rRow i j')).card :=
       card_image_of_injOn (fun j₁ _ j₂ _ hEq ↦ by by_contra hne; exact hRow_inj i j₁ j₂ hne hEq)
     rw [← hinj]
     have hsub_ico:((qc:Finset (Fin a)).filter (fun j' ↦ c < rRow i j')).image (rRow i) ⊆
         Finset.Ico (c+1) a:=by
       intro x hx
       rcases qh.mp hx with ⟨j',hj',rfl⟩
       rw [qa] at hj'
       rw [Finset.mem_Ico]
       exact ⟨by omega,Nat.mod_lt _ (by omega)⟩
     exact le_trans (qi hsub_ico) (by rw [Nat.card_Ico]; omega)
   have hcol_card:((qc:Finset (Fin a)).filter (fun i' ↦ rRow i' j < c)).card<=c:=by
     have hinj:(((qc:Finset (Fin a)).filter (fun i' ↦ rRow i' j < c)).image (fun i' ↦ rRow i' j)).card =
         ((qc:Finset (Fin a)).filter (fun i' ↦ rRow i' j < c)).card :=
       card_image_of_injOn (fun i₁ _ i₂ _ hEq ↦ by
         by_contra hne
         have:rRow j i₁=rRow j i₂:=by dsimp [rRow] at hEq ⊢; rw [add_comm j.val i₁.val,add_comm j.val i₂.val]; exact hEq
         exact hRow_inj j i₁ i₂ hne this)
     rw [← hinj]
     have hsub_rg:((qc:Finset (Fin a)).filter (fun i' ↦ rRow i' j < c)).image (fun i' ↦ rRow i' j) ⊆
         Finset.range c:=by
       intro x hx
       rcases qh.mp hx with ⟨i',hi',rfl⟩
       exact mem_range.mpr (qa.mp hi').2
     exact le_trans (qi hsub_rg) (by rw [card_range])
   have h1:=qi hsub
   have h2:=rh
     (((qc:Finset (Fin a)).filter (fun j' ↦ c < rRow i j')).image (fun j' ↦ (i,j')))
     (((qc:Finset (Fin a)).filter (fun i' ↦ rRow i' j < c)).image (fun i' ↦ (i',j)))
   have h3:(((qc:Finset (Fin a)).filter (fun j' ↦ c < rRow i j')).image (fun j' ↦ (i,j'))).card<=a - 1 - c :=
     le_trans rl hrow_card
   have h4:(((qc:Finset (Fin a)).filter (fun i' ↦ rRow i' j < c)).image (fun i' ↦ (i',j))).card<=c :=
     le_trans rl hcol_card
   omega
 have hmain:∀ m:ℕ,∀ S:Finset (Fin a × Fin a),S.card=m →
     ∀ Ls:Fin a × Fin a->Finset α,
       (∀ e∈S,(outN S e).card < (Ls e).card) →
       ∃ f:Fin a × Fin a->α,
         (∀ e∈S,f e∈Ls e) ∧
         (∀ e₁∈S,∀ e₂∈S,e₁ ≠ e₂->f e₁=f e₂->e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2):=by
   intro m
   induction m using Nat.strong_induction_on with
   | h m ih =>
     intro S hSm Ls hLs
     by_cases hSe:S=∅
     · subst hSe
       have hex_col:Nonempty α:=by
         have hpos:0 < (L (⟨0,ha⟩,⟨0,ha⟩)).card:=by
           have:=hL (⟨0,ha⟩,⟨0,ha⟩); omega
         obtain ⟨γ,_⟩:=card_pos.mp hpos
         exact ⟨γ⟩
       exact ⟨fun _ ↦ hex_col.some,by simp,by simp⟩
     · obtain ⟨e₀,he₀⟩:=Finset.nonempty_iff_ne_empty.mpr hSe
       have hpos₀:0 < (Ls e₀).card:=by have:=hLs e₀ he₀; omega
       obtain ⟨γ,hγ⟩:=card_pos.mp hpos₀
       let Sγ:=S.filter (fun e ↦ γ∈Ls e)
       have he₀Sγ:e₀∈Sγ:=qa.mpr ⟨he₀,hγ⟩
       obtain ⟨K,hKSγ,hKrow,hKcol,hKker⟩:=exists_stable_matching Sγ rRow rCol hRow_inj hCol_inj
       have hKS:K ⊆ S:=hKSγ.trans (qj _ _)
       have hKne:K.Nonempty:=by
         by_contra hKe
         rw [not_nonempty_iff_eq_empty] at hKe
         have hker0:=hKker e₀ (by rw [hKe,sdiff_empty]; exact he₀Sγ)
         rcases hker0 with ⟨_,h,_⟩ | ⟨_,h,_⟩ <;> simp [hKe] at h
       let S':=S \ K
       have hS'lt:S'.card < m:=by
         rw [rc hKS,hSm]
         have h1:0 < K.card:=card_pos.mpr hKne
         have h2:K.card<=S.card:=qi hKS
         omega
       let Ls':Fin a × Fin a->Finset α:=fun e ↦ (Ls e).erase γ
       have hLs':∀ e∈S',(outN S' e).card < (Ls' e).card:=by
         intro e heS'
         have heS:e∈S:=(qk.mp heS').1
         have henotK:e ∉ K:=(qk.mp heS').2
         by_cases hγe:γ∈Ls e
         · have heSγ:e∈Sγ \ K:=qk.mpr ⟨qa.mpr ⟨heS,hγe⟩,henotK⟩
           have hex_out:∃ e'∈K,e'∈outN S e:=by
             rcases hKker e heSγ with ⟨j',hj'K,hlt⟩ | ⟨i',hi'K,hlt⟩
             · exact ⟨(e.1,j'),hj'K,qa.mpr ⟨hKS hj'K,Or.inl ⟨rfl,hlt⟩⟩⟩
             · exact ⟨(i',e.2),hi'K,qa.mpr ⟨hKS hi'K,Or.inr ⟨rfl,hlt⟩⟩⟩
           obtain ⟨e',he'K,he'out⟩:=hex_out
           have hsub:outN S' e ⊆ (outN S e).erase e':=by
             intro z hz
             rw [qa] at hz
             refine ql.mpr ⟨fun hze' ↦ (qk.mp hz.1).2 (hze' ▸ he'K),
               qa.mpr ⟨(qk.mp hz.1).1,hz.2⟩⟩
           have hle:=qi hsub
           rw [rd he'out] at hle
           have hcard_L:(Ls' e).card=(Ls e).card - 1:=rd hγe
           have hlt0:=hLs e heS
           have hout_pos:1<=(outN S e).card:=card_pos.mpr ⟨e',he'out⟩
           omega
         · have hsub:outN S' e ⊆ outN S e:=filter_subset_filter _ rb
           have hle:=qi hsub
           have hcard_L:Ls' e=Ls e:=erase_eq_of_notMem hγe
           rw [hcard_L]
           have:=hLs e heS
           omega
       obtain ⟨f',hf'L,hf'prop⟩:=ih S'.card hS'lt S' rfl Ls' hLs'
       let f:Fin a × Fin a->α:=fun e ↦ if e∈K then γ else f' e
       refine ⟨f,?_,?_⟩
       · intro e heS
         dsimp [f]
         split_ifs with heK
         · exact (qa.mp (hKSγ heK)).2
         · exact rn _ _ (hf'L e (qk.mpr ⟨heS,heK⟩))
       · intro e₁ he₁ e₂ he₂ hne hfeq
         dsimp [f] at hfeq
         by_cases h1K:e₁∈K <;> by_cases h2K:e₂∈K
         · constructor
           · intro hrow
             have:e₁.2=e₂.2:=hKrow e₁.1 e₁.2 e₂.2 h1K (hrow ▸ h2K)
             exact hne (Prod.ext hrow this)
           · intro hcol
             have:e₁.1=e₂.1:=hKcol e₁.1 e₂.1 e₁.2 h1K (hcol ▸ h2K)
             exact hne (Prod.ext this hcol)
         · simp only [h1K,h2K,↓reduceIte] at hfeq
           have hmem:=hf'L e₂ (qk.mpr ⟨he₂,h2K⟩)
           rw [← hfeq] at hmem
           exact absurd hmem (notMem_erase γ (Ls e₂))
         · simp only [h1K,h2K,↓reduceIte] at hfeq
           have hmem:=hf'L e₁ (qk.mpr ⟨he₁,h1K⟩)
           rw [hfeq] at hmem
           exact absurd hmem (notMem_erase γ (Ls e₁))
         · simp only [h1K,h2K,↓reduceIte] at hfeq
           exact hf'prop e₁ (qk.mpr ⟨he₁,h1K⟩) e₂ (qk.mpr ⟨he₂,h2K⟩) hne hfeq
 obtain ⟨f,hfL,hfprop⟩:=hmain (qc:Finset (Fin a × Fin a)).card qc rfl L
   (fun e _ ↦ ri (hout_univ e) (hL e))
 refine ⟨f,fun e ↦ hfL e (mem_univ e),?_,?_⟩
 · intro i j₁ j₂ hne hfeq
   exact (hfprop (i,j₁) (mem_univ _) (i,j₂) (mem_univ _)
     (fun h ↦ hne (q5 h).2) hfeq).1 rfl
 · intro i₁ i₂ j hne hfeq
   exact (hfprop (i₁,j) (mem_univ _) (i₂,j) (mem_univ _)
     (fun h ↦ hne (q5 h).1) hfeq).2 rfl
lemma greedy_clique_list_coloring {n a:ℕ} (ha:2<=a) (A:Finset (Fin n)) (hAa:A.card<=a)
   (L:Sym2 (Fin n)->Finset (Fin n))
   (hL:∀ u∈A,∀ v∈A,u ≠ v->2*a - 3<=(L s(u,v)).card) :
   ∃ ψ:Sym2 (Fin n)->Fin n,
     (∀ u∈A,∀ v∈A,u ≠ v->ψ s(u,v)∈L s(u,v)) ∧
     (∀ u∈A,∀ v∈A,∀ w∈A,u ≠ v->u ≠ w->v ≠ w->ψ s(u,v) ≠ ψ s(u,w)):=by
 let E0:Finset (Sym2 (Fin n)):=A.offDiag.image (fun p ↦ s(p.1,p.2))
 have hE0_mem:∀ u∈A,∀ v∈A,u ≠ v->s(u,v)∈E0:=fun u hu v hv huv ↦
   qh.mpr ⟨(u,v),mem_offDiag.mpr ⟨hu,hv,huv⟩,rfl⟩
 have hE0_spec:∀ e∈E0,∃ u∈A,∃ v∈A,u ≠ v ∧ e=s(u,v):=by
   intro e he
   rcases qh.mp he with ⟨⟨u,v⟩,huv,rfl⟩
   rw [mem_offDiag] at huv
   exact ⟨u,huv.1,v,huv.2.1,huv.2.2,rfl⟩
 have hE0_inc:∀ u∈A,∀ v∈A,u ≠ v →
     ((E0.erase s(u,v)).filter (fun e ↦ u∈e ∨ v∈e)).card<=2*a - 4:=by
   intro u hu v hv huv
   have hsub:(E0.erase s(u,v)).filter (fun e ↦ u∈e ∨ v∈e) ⊆
       ((A.erase u).erase v).image (fun w ↦ s(u,w)) ∪
       ((A.erase u).erase v).image (fun w ↦ s(v,w)):=by
     intro e he
     rw [qa,ql] at he
     obtain ⟨x,hxA,y,hyA,hxy,rfl⟩:=hE0_spec e he.1.2
     rcases he.2 with hu' | hv'
     · rcases qe.mp hu' with rfl | rfl
       · have hyne:y ≠ v:=fun h ↦ he.1.1 (by rw [h])
         exact q8 _ (qh.mpr ⟨y,ql.mpr ⟨hyne,ql.mpr ⟨hxy.symm,hyA⟩⟩,rfl⟩)
       · have hxne:x ≠ v:=fun h ↦ he.1.1 (by rw [h,qo])
         exact q8 _ (qh.mpr ⟨x,ql.mpr ⟨hxne,ql.mpr ⟨hxy,hxA⟩⟩,qo⟩)
     · rcases qe.mp hv' with rfl | rfl
       · have hyne:y ≠ u:=fun h ↦ he.1.1 (by rw [h,qo])
         exact q9 _ (qh.mpr ⟨y,ql.mpr ⟨hxy.symm,ql.mpr ⟨hyne,hyA⟩⟩,rfl⟩)
       · have hxne:x ≠ u:=fun h ↦ he.1.1 (by rw [h])
         exact q9 _ (qh.mpr ⟨x,ql.mpr ⟨hxy,ql.mpr ⟨hxne,hxA⟩⟩,qo⟩)
   have hcard_er:((A.erase u).erase v).card=A.card - 2:=by
     rw [rd (ql.mpr ⟨huv.symm,hv⟩),rd hu]
     omega
   have hle1:=qi hsub
   have hle2:=rh (((A.erase u).erase v).image (fun w ↦ s(u,w)))
     (((A.erase u).erase v).image (fun w ↦ s(v,w)))
   have hle3:(((A.erase u).erase v).image (fun w ↦ s(u,w))).card<=A.card - 2 :=
     le_trans rl (by omega)
   have hle4:(((A.erase u).erase v).image (fun w ↦ s(v,w))).card<=A.card - 2 :=
     le_trans rl (by omega)
   omega
 by_cases hn0:n=0
 · subst hn0
   exact ⟨Sym2.lift ⟨fun u _ ↦ Fin.elim0 u,fun u _ ↦ Fin.elim0 u⟩,
     fun u _ ↦ Fin.elim0 u,fun u _ ↦ Fin.elim0 u⟩
 have hn_pos:0 < n:=by omega
 have hind:∀ m:ℕ,∀ E ⊆ E0,E.card=m →
     ∃ ψ:Sym2 (Fin n)->Fin n,
       (∀ e∈E,ψ e∈L e) ∧
       (∀ e₁∈E,∀ e₂∈E,e₁ ≠ e₂->(∃ x,x∈e₁ ∧ x∈e₂)->ψ e₁ ≠ ψ e₂):=by
   intro m
   induction m with
   | zero =>
     intro E _ hE0'
     have hEe:E=∅:=card_eq_zero.mp hE0'
     subst hEe
     exact ⟨fun _ ↦ ⟨0,hn_pos⟩,by simp,by simp⟩
   | succ m ih =>
     intro E hEE0 hEm
     obtain ⟨e,heE⟩:=card_pos.mp (by omega:0 < E.card)
     obtain ⟨u,huA,v,hvA,huv,rfl⟩:=hE0_spec e (hEE0 heE)
     let E':=E.erase s(u,v)
     have hE'sub:E' ⊆ E0:=(rn _ _).trans hEE0
     have hE'card:E'.card=m:=by rw [rd heE,hEm]; omega
     obtain ⟨ψ₀,hψ₀L,hψ₀prop⟩:=ih E' hE'sub hE'card
     let inc:=E'.filter (fun e' ↦ u∈e' ∨ v∈e')
     have hinc_sub:inc ⊆ (E0.erase s(u,v)).filter (fun e' ↦ u∈e' ∨ v∈e') :=
       filter_subset_filter _ (erase_subset_erase _ hEE0)
     have hforb_card:(inc.image ψ₀).card<=2*a - 4 :=
       le_trans rl (le_trans (qi hinc_sub) (hE0_inc u huA v hvA huv))
     have hL_card:=hL u huA v hvA huv
     have hex_c:∃ c∈L s(u,v),c ∉ inc.image ψ₀:=by
       by_contra hall
       push Not at hall
       have hle:=qi (show L s(u,v) ⊆ inc.image ψ₀ from hall)
       omega
     obtain ⟨c,hcL,hcnot⟩:=hex_c
     let ψ:Sym2 (Fin n)->Fin n:=fun e' ↦ if e'=s(u,v) then c else ψ₀ e'
     refine ⟨ψ,?_,?_⟩
     · intro e' he'
       dsimp [ψ]
       split_ifs with heq
       · rwa [heq]
       · exact hψ₀L e' (ql.mpr ⟨heq,he'⟩)
     · intro e₁ he₁ e₂ he₂ hne ⟨x,hx₁,hx₂⟩
       by_cases h1:e₁=s(u,v)
       · subst h1
         have h2ne:e₂ ≠ s(u,v):=hne.symm
         have h2E':e₂∈E':=ql.mpr ⟨h2ne,he₂⟩
         have h2inc:e₂∈inc:=by
           rw [qa]
           refine ⟨h2E',?_⟩
           rcases qe.mp hx₁ with rfl | rfl
           · exact Or.inl hx₂
           · exact Or.inr hx₂
         dsimp [ψ]
         simp only [↓reduceIte,h2ne]
         intro hceq
         exact hcnot (qh.mpr ⟨e₂,h2inc,hceq.symm⟩)
       · by_cases h2:e₂=s(u,v)
         · subst h2
           have h1E':e₁∈E':=ql.mpr ⟨h1,he₁⟩
           have h1inc:e₁∈inc:=by
             rw [qa]
             refine ⟨h1E',?_⟩
             rcases qe.mp hx₂ with rfl | rfl
             · exact Or.inl hx₁
             · exact Or.inr hx₁
           dsimp [ψ]
           simp only [h1,↓reduceIte]
           intro hceq
           exact hcnot (qh.mpr ⟨e₁,h1inc,hceq⟩)
         · dsimp [ψ]
           simp only [h1,h2,↓reduceIte]
           exact hψ₀prop e₁ (ql.mpr ⟨h1,he₁⟩) e₂ (ql.mpr ⟨h2,he₂⟩) hne ⟨x,hx₁,hx₂⟩
 obtain ⟨ψ,hψL,hψprop⟩:=hind E0.card E0 Subset.rfl rfl
 refine ⟨ψ,fun u hu v hv huv ↦ hψL s(u,v) (hE0_mem u hu v hv huv),?_⟩
 intro u hu v hv w hw huv huw hvw
 have hne:s(u,v) ≠ s(u,w):=fun h ↦ by
   rcases qt.mp h with ⟨_,h1⟩ | ⟨h1,_⟩
   · exact hvw h1
   · exact huw h1
 exact hψprop s(u,v) (hE0_mem u hu v hv huv) s(u,w) (hE0_mem u hu w hw huw) hne ⟨u,by simp,by simp⟩
end Galvin95
theorem OMA.erdos81_h3:OMA.R_Erdos81_erdos_81_R1.H3:=by
 intro n G _ C R τ hdisj hC3 hτ hRcard
 open Finset in
 let a:ℕ:=(C.card+1) / 2
 have ha2:2<=a:=by dsimp [a]; omega
 have ha_le_C:a<=C.card:=by dsimp [a]; omega
 obtain ⟨C₁,hC₁sub,hC₁card⟩:=Finset.exists_subset_card_eq ha_le_C
 let C₂:=C \ C₁
 have hC₂card:C₂.card<=a:=by
   rw [rc hC₁sub,hC₁card]; dsimp [a]; omega
 have hC₁₂_disj:Disjoint C₁ C₂:=disjoint_sdiff
 have hC₁₂_union:C₁ ∪ C₂=C:=union_sdiff_of_subset hC₁sub
 have hR₁_le:a+2*τ<=R.card:=by dsimp [a] at *; omega
 obtain ⟨R₁,hR₁sub,hR₁card⟩:=Finset.exists_subset_card_eq hR₁_le
 have hR₂_le:2*a - 3+2*τ<=(R \ R₁).card:=by
   rw [rc hR₁sub,hR₁card]; dsimp [a] at *; omega
 obtain ⟨R₂,hR₂sub',hR₂card⟩:=Finset.exists_subset_card_eq hR₂_le
 have hR₂sub:R₂ ⊆ R:=hR₂sub'.trans rb
 have hR₁₂_disj:Disjoint R₁ R₂:=disjoint_sdiff.mono_right hR₂sub'
 have hCN_size:∀ (P:Finset (Fin n)),P ⊆ R->∀ u∈C,∀ v∈C,
     P.card - 2*τ<=(P.filter (fun r ↦ G.Adj u r ∧ G.Adj v r)).card:=by
   intro P hPR u hu v hv
   have hmiss:(P.filter (fun r ↦ ¬ (G.Adj u r ∧ G.Adj v r))).card<=2*τ:=by
     have hsub:P.filter (fun r ↦ ¬ (G.Adj u r ∧ G.Adj v r)) ⊆
         R.filter (fun r ↦ ¬ G.Adj u r) ∪ R.filter (fun r ↦ ¬ G.Adj v r):=by
       intro r hr
       rw [qa] at hr
       by_cases h1:G.Adj u r
       · exact q9 _ (qa.mpr ⟨hPR hr.1,fun h2 ↦ hr.2 ⟨h1,h2⟩⟩)
       · exact q8 _ (qa.mpr ⟨hPR hr.1,h1⟩)
     have h1:=qi hsub
     have h2:=rh (R.filter (fun r ↦ ¬ G.Adj u r)) (R.filter (fun r ↦ ¬ G.Adj v r))
     have h3:=hτ u hu
     have h4:=hτ v hv
     omega
   have htot:(P.filter (fun r ↦ G.Adj u r ∧ G.Adj v r)).card +
       (P.filter (fun r ↦ ¬ (G.Adj u r ∧ G.Adj v r))).card=P.card:=by
     simpa using qy P (fun r ↦ G.Adj u r ∧ G.Adj v r) (fun _ ↦ (1:ℕ))
   omega
 let e1:Fin a ≃ C₁:=(Fintype.equivFinOfCardEq (by simp [hC₁card])).symm
 let e2:Fin C₂.card ≃ C₂:=(Fintype.equivFinOfCardEq (by simp)).symm
 let Lcross:Fin a × Fin a->Finset (Fin n):=fun p ↦
   if h:p.2.val < C₂.card then
     R₁.filter (fun r ↦ G.Adj (e1 p.1).1 r ∧ G.Adj (e2 ⟨p.2.val,h⟩).1 r)
   else R₁
 have hLcross:∀ p:Fin a × Fin a,a<=(Lcross p).card:=by
   intro p
   dsimp [Lcross]
   split_ifs with h
   · have:=hCN_size R₁ hR₁sub (e1 p.1).1 (hC₁sub (e1 p.1).2) (e2 ⟨p.2.val,h⟩).1 (rb (e2 ⟨p.2.val,h⟩).2)
     omega
   · omega
 obtain ⟨fcross,hfcrossL,hfcrossRow,hfcrossCol⟩:=Galvin95.galvin_list_coloring (by omega) Lcross hLcross
 let L2:Sym2 (Fin n)->Finset (Fin n):=fun e ↦
   R₂.filter (fun r ↦ ∀ x∈e,G.Adj x r)
 have hL2_card:∀ u∈C,∀ v∈C,2*a - 3<=(L2 s(u,v)).card:=by
   intro u hu v hv
   have heq:L2 s(u,v)=R₂.filter (fun r ↦ G.Adj u r ∧ G.Adj v r):=by
     ext r; simp only [L2,qa,qe]
     exact ⟨fun ⟨hr,h⟩ ↦ ⟨hr,h u (Or.inl rfl),h v (Or.inr rfl)⟩,
            fun ⟨hr,h1,h2⟩ ↦ ⟨hr,fun x hx ↦ by rcases hx with rfl | rfl <;> assumption⟩⟩
   rw [heq]
   have:=hCN_size R₂ hR₂sub u hu v hv
   omega
 obtain ⟨ψ₁,hψ₁L,hψ₁prop⟩:=Galvin95.greedy_clique_list_coloring ha2 C₁ (by omega) L2
   (fun u hu v hv _ ↦ hL2_card u (hC₁sub hu) v (hC₁sub hv))
 obtain ⟨ψ₂,hψ₂L,hψ₂prop⟩:=Galvin95.greedy_clique_list_coloring ha2 C₂ hC₂card L2
   (fun u hu v hv _ ↦ hL2_card u (rb hu) v (rb hv))
 have hn_pos:0 < n:=by
   have:=card_le_univ C; simp at this; omega
 let crossVal:Fin n->Fin n->Fin n:=fun x y ↦
   if hx:x∈C₁ then
     if hy:y∈C₂ then
       fcross (e1.symm ⟨x,hx⟩,⟨(e2.symm ⟨y,hy⟩).val,ri (e2.symm ⟨y,hy⟩).isLt hC₂card⟩)
     else ⟨0,hn_pos⟩
   else if hy:y∈C₁ then
     if hx2:x∈C₂ then
       fcross (e1.symm ⟨y,hy⟩,⟨(e2.symm ⟨x,hx2⟩).val,ri (e2.symm ⟨x,hx2⟩).isLt hC₂card⟩)
     else ⟨0,hn_pos⟩
   else ⟨0,hn_pos⟩
 have hcross_symm:∀ x y,crossVal x y=crossVal y x:=by
   intro x y
   dsimp [crossVal]
   by_cases hx1:x∈C₁ <;> by_cases hy1:y∈C₁
   · have hx2:x ∉ C₂:=qb.mp hC₁₂_disj hx1
     have hy2:y ∉ C₂:=qb.mp hC₁₂_disj hy1
     simp [hx1,hy1,hx2,hy2]
   · simp [hx1,hy1]
   · simp [hx1,hy1]
   · simp [hx1,hy1]
 let φ:Sym2 (Fin n)->Fin n:=fun e ↦
   if ∀ x∈e,x∈C₁ then ψ₁ e
   else if ∀ x∈e,x∈C₂ then ψ₂ e
   else Sym2.lift ⟨crossVal,hcross_symm⟩ e
 have hφ_C1:∀ u∈C₁,∀ v∈C₁,φ s(u,v)=ψ₁ s(u,v):=by
   intro u hu v hv
   dsimp [φ]
   rw [if_pos (fun x hx ↦ by rcases qe.mp hx with rfl | rfl <;> assumption)]
 have hφ_C2:∀ u∈C₂,∀ v∈C₂,φ s(u,v)=ψ₂ s(u,v):=by
   intro u hu v hv
   dsimp [φ]
   have hnot1:¬ ∀ x∈s(u,v),x∈C₁:=fun h ↦
     rr.mp hC₁₂_disj hu (h u (by simp))
   rw [if_neg hnot1,if_pos (fun x hx ↦ by rcases qe.mp hx with rfl | rfl <;> assumption)]
 have hφ_cross:∀ (u:Fin n) (hu:u∈C₁) (v:Fin n) (hv:v∈C₂),
     φ s(u,v)=fcross (e1.symm ⟨u,hu⟩,
       ⟨(e2.symm ⟨v,hv⟩).val,ri (e2.symm ⟨v,hv⟩).isLt hC₂card⟩):=by
   intro u hu v hv
   dsimp [φ]
   have hnot1:¬ ∀ x∈s(u,v),x∈C₁:=fun h ↦
     rr.mp hC₁₂_disj hv (h v (by simp))
   have hnot2:¬ ∀ x∈s(u,v),x∈C₂:=fun h ↦
     qb.mp hC₁₂_disj hu (h u (by simp))
   rw [if_neg hnot1,if_neg hnot2]
   change crossVal u v=_
   dsimp [crossVal]
   rw [dif_pos hu,dif_pos hv]
 have hφ_R1_cross:∀ u∈C₁,∀ v∈C₂,
     φ s(u,v)∈R₁ ∧ G.Adj u (φ s(u,v)) ∧ G.Adj v (φ s(u,v)):=by
   intro u hu v hv
   rw [hφ_cross u hu v hv]
   let p:Fin a × Fin a:=(e1.symm ⟨u,hu⟩,
     ⟨(e2.symm ⟨v,hv⟩).val,ri (e2.symm ⟨v,hv⟩).isLt hC₂card⟩)
   have hmem:=hfcrossL p
   dsimp [Lcross,p] at hmem
   rw [dif_pos (e2.symm ⟨v,hv⟩).isLt] at hmem
   rw [qa] at hmem
   have he1:(e1 (e1.symm ⟨u,hu⟩)).1=u:=by simp
   have he2:(e2 ⟨(e2.symm ⟨v,hv⟩).val,(e2.symm ⟨v,hv⟩).isLt⟩).1=v:=by simp
   rw [he1,he2] at hmem
   exact ⟨hmem.1,hmem.2.1,hmem.2.2⟩
 refine ⟨φ,?_,?_⟩
 · intro u hu v hv huv
   have hu12:u∈C₁ ∨ u∈C₂:=qm.mp (hC₁₂_union.symm ▸ hu)
   have hv12:v∈C₁ ∨ v∈C₂:=qm.mp (hC₁₂_union.symm ▸ hv)
   rcases hu12 with hu1 | hu2 <;> rcases hv12 with hv1 | hv2
   · rw [hφ_C1 u hu1 v hv1]
     have hmem:=hψ₁L u hu1 v hv1 huv.ne
     rw [qa] at hmem
     exact ⟨hR₂sub hmem.1,hmem.2 u (by simp),hmem.2 v (by simp)⟩
   · have h:=hφ_R1_cross u hu1 v hv2
     exact ⟨hR₁sub h.1,h.2.1,h.2.2⟩
   · rw [qo]
     have h:=hφ_R1_cross v hv1 u hu2
     exact ⟨hR₁sub h.1,h.2.2,h.2.1⟩
   · rw [hφ_C2 u hu2 v hv2]
     have hmem:=hψ₂L u hu2 v hv2 huv.ne
     rw [qa] at hmem
     exact ⟨hR₂sub hmem.1,hmem.2 u (by simp),hmem.2 v (by simp)⟩
 · intro u hu v hv w hw hvw huv huw
   have hu12:u∈C₁ ∨ u∈C₂:=qm.mp (hC₁₂_union.symm ▸ hu)
   have hv12:v∈C₁ ∨ v∈C₂:=qm.mp (hC₁₂_union.symm ▸ hv)
   have hw12:w∈C₁ ∨ w∈C₂:=qm.mp (hC₁₂_union.symm ▸ hw)
   rcases hu12 with hu1 | hu2 <;> rcases hv12 with hv1 | hv2 <;> rcases hw12 with hw1 | hw2
   · rw [hφ_C1 u hu1 v hv1,hφ_C1 u hu1 w hw1]
     exact hψ₁prop u hu1 v hv1 w hw1 huv.ne huw.ne hvw
   · have h1:φ s(u,v)∈R₂:=by
       rw [hφ_C1 u hu1 v hv1]; exact (qa.mp (hψ₁L u hu1 v hv1 huv.ne)).1
     have h2:φ s(u,w)∈R₁:=(hφ_R1_cross u hu1 w hw2).1
     exact fun hEq ↦ qb.mp hR₁₂_disj h2 (hEq ▸ h1)
   · have h1:φ s(u,v)∈R₁:=(hφ_R1_cross u hu1 v hv2).1
     have h2:φ s(u,w)∈R₂:=by
       rw [hφ_C1 u hu1 w hw1]; exact (qa.mp (hψ₁L u hu1 w hw1 huw.ne)).1
     exact fun hEq ↦ qb.mp hR₁₂_disj h1 (hEq ▸ h2)
   · rw [hφ_cross u hu1 v hv2,hφ_cross u hu1 w hw2]
     refine hfcrossRow (e1.symm ⟨u,hu1⟩) _ _ ?_
     intro hEq
     have hval:(e2.symm ⟨v,hv2⟩).val=(e2.symm ⟨w,hw2⟩).val:=congrArg (Fin.val (n:=a)) hEq
     exact hvw (congrArg Subtype.val (e2.symm.injective (Fin.ext hval)))
   · rw [qo (a:=u) (b:=v),qo (a:=u) (b:=w),
         hφ_cross v hv1 u hu2,hφ_cross w hw1 u hu2]
     refine hfcrossCol _ _ _ ?_
     intro hEq
     exact hvw (congrArg Subtype.val (e1.symm.injective hEq))
   · have h1:φ s(u,v)∈R₁:=by rw [qo]; exact (hφ_R1_cross v hv1 u hu2).1
     have h2:φ s(u,w)∈R₂:=by
       rw [hφ_C2 u hu2 w hw2]; exact (qa.mp (hψ₂L u hu2 w hw2 huw.ne)).1
     exact fun hEq ↦ qb.mp hR₁₂_disj h1 (hEq ▸ h2)
   · have h1:φ s(u,v)∈R₂:=by
       rw [hφ_C2 u hu2 v hv2]; exact (qa.mp (hψ₂L u hu2 v hv2 huv.ne)).1
     have h2:φ s(u,w)∈R₁:=by rw [qo]; exact (hφ_R1_cross w hw1 u hu2).1
     exact fun hEq ↦ qb.mp hR₁₂_disj h2 (hEq ▸ h1)
   · rw [hφ_C2 u hu2 v hv2,hφ_C2 u hu2 w hw2]
     exact hψ₂prop u hu2 v hv2 w hw2 huv.ne huw.ne hvw
end CompositionH3
theorem OMA.solution:type_of% @Erdos81.erdos_81:=by
 exact OMA.R_Erdos81_erdos_81_R1.main OMA.erdos81_h1 OMA.erdos81_h2 OMA.erdos81_h3
