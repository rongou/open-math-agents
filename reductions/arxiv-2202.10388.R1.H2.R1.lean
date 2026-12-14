import OMAReductions.R_arxiv_2202_10388_R1
import Mathlib

/-!
For any finite pattern H, a feedback vertex set of size t gives
R(H,K_n) ≤ (|V(H)|+t+1)n^(t+1). The host contains either an independent
n-set or a t-clique joined to a nonempty subgraph of minimum degree at
least |V(H)|. The forest left after deleting the t vertices embeds greedily.

Consequently any remaining case of the parent step has feedback vertex
number at least k. The handshaking lemma bounds the number of vertices of
degree at least three by 2 * choose (k+1) 2 - 4. Patterns of minimum degree
three thus have bounded order for each k.
-/

-- Credit: @Deldor14
namespace OMA.R_arxiv_2202_10388_R1_H2_R1
open SimpleGraph

-- The following local lemmas are reused from the parent reduction by @chenran818.
private theorem host_core {V : Type} (G : SimpleGraph V) (d L n : ℕ) [DecidableEq V]
    [DecidableRel G.Adj] (S : Finset V) (hS : L+d*n ≤ S.card) :
    (∃ T : Finset V, T⊆S ∧ L≤T.card ∧ ∀ v∈T, d≤(T.filter (G.Adj v)).card) ∨
      ∃ T : Finset V, T⊆S ∧ Gᶜ.IsNClique n T := by
  induction n generalizing S with
  | zero => right; exact ⟨∅,Finset.empty_subset _,by simp⟩
  | succ n ih =>
    by_cases hg : ∀ v∈S, d≤(S.filter (G.Adj v)).card
    · exact Or.inl ⟨S,le_rfl,by omega,hg⟩
    push Not at hg
    obtain ⟨v,hv,hvdeg⟩ := hg
    let R := insert v (S.filter (G.Adj v))
    let S' := S \ R
    have hR : R⊆S := Finset.insert_subset hv (Finset.filter_subset _ _)
    have hc : R.card≤d := by
      rw [Finset.card_insert_of_notMem]
      · omega
      · simp
    have hh := Finset.card_sdiff_add_card_eq_card hR
    have hs' : L+d*n ≤ S'.card := by
      change S'.card + R.card = S.card at hh
      rw [Nat.mul_succ] at hS
      omega
    rcases ih S' hs' with ⟨T,hT,hcT,hdegT⟩ | ⟨T,hT,hcl⟩
    · left
      exact ⟨T,hT.trans (Finset.sdiff_subset),hcT,hdegT⟩
    · right
      refine ⟨insert v T,Finset.insert_subset hv (hT.trans Finset.sdiff_subset),?_⟩
      apply hcl.insert
      intro b hb
      have hbb := Finset.mem_sdiff.mp (hT hb)
      rw [SimpleGraph.compl_adj]
      refine ⟨?_,?_⟩
      · intro e
        apply hbb.2
        simp [R,e]
      · intro hadj
        exact hbb.2 (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hbb.1,hadj⟩))


private theorem card_compl_point {V : Type} [Fintype V] [DecidableEq V] (v : V) :
    Fintype.card (↥({v}ᶜ : Set V)) = Fintype.card V - 1 := by
  rw [Fintype.card_compl_set]
  simp

private theorem lift_leaf {V W : Type} [Fintype V] [DecidableEq V]
    [DecidableEq W] (H : SimpleGraph V) (G : SimpleGraph W) [DecidableRel H.Adj]
    [DecidableRel G.Adj] (v : V) (hv : H.degree v=1)
    (T : Finset W) (hT : ∀ w∈T, Fintype.card V ≤ (T.filter (G.Adj w)).card)
    (f : ↥({v}ᶜ : Set V) → W) (hf : Function.Injective f)
    (hft : ∀ x, f x∈T) (ha : ∀ x y : ↥({v}ᶜ : Set V), H.Adj x.val y.val → G.Adj (f x) (f y)) :
    ∃ g : V→W, Function.Injective g ∧ ∀ x y, H.Adj x y → G.Adj (g x) (g y) := by
  classical
  obtain ⟨u,hu,huu⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hv
  have hun : u≠v := (H.ne_of_adj hu).symm
  let u' : ↥({v}ᶜ : Set V) := ⟨u,by simp [hun]⟩
  let used := Finset.univ.image f
  have hused : used.card ≤ Fintype.card V-1 := by
    calc
      used.card ≤ (Finset.univ : Finset (↥({v}ᶜ : Set V))).card := Finset.card_image_le
      _ = _ := by rw [Finset.card_univ, card_compl_point]
  have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  have hdeg := hT (f u') (hft u')
  obtain ⟨w,hw,hwused⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show used.card < (T.filter (G.Adj (f u'))).card by omega)
  have hwa := (Finset.mem_filter.mp hw).2
  let g : V→W := fun x => if hx : x=v then w else f ⟨x,by simp [hx]⟩
  have hneq (x : ↥({v}ᶜ : Set V)) : w≠f x := by
    intro he
    exact hwused (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,he.symm⟩)
  have hval (x : V) (hx : x≠v) : g x=f ⟨x,by simp [hx]⟩ := by simp [g,hx]
  have hgv : g v=w := by simp [g]
  refine ⟨g,?_,?_⟩
  · intro x y h
    by_cases hx : x=v
    · subst x
      by_cases hy : y=v
      · exact hy.symm
      · rw [hgv,hval y hy] at h
        exact False.elim (hneq _ h)
    · by_cases hy : y=v
      · subst y
        rw [hval x hx,hgv] at h
        exact False.elim (hneq _ h.symm)
      · rw [hval x hx,hval y hy] at h
        exact congrArg Subtype.val (hf h)
  · intro x y hxy
    by_cases hx : x=v
    · subst x
      have hy : y=u := huu y hxy
      subst y
      rw [hgv,hval u hun]
      exact hwa.symm
    · by_cases hy : y=v
      · subst y
        have hx' : x=u := huu x hxy.symm
        subst x
        rw [hval u hun,hgv]
        exact hwa
      · rw [hval x hx,hval y hy]
        exact ha _ _ hxy


/-- In a host avoiding an independent n-set, t successive red neighborhoods
leave a high-minimum-degree subgraph joined to a red t-clique. -/
theorem clique_forest_reservoir (d t : ℕ) : ∃ C : ℕ, C = d+t+1 ∧ ∀ n : ℕ, 1 ≤ n →
    ∀ (W : Type) [Fintype W] (G : SimpleGraph W) [DecidableEq W] [DecidableRel G.Adj]
      (S : Finset W), C * n^(t+1) ≤ S.card →
    (∃ Q T : Finset W, Q ⊆ S ∧ T ⊆ S ∧ Q.card = t ∧ G.IsClique Q ∧ T.Nonempty ∧
      (∀ a ∈ Q, ∀ b ∈ T, G.Adj a b) ∧ (∀ b ∈ T, d ≤ (T.filter (G.Adj b)).card)) ∨
      ∃ I : Finset W, I ⊆ S ∧ Gᶜ.IsNClique n I := by
  induction t with
  | zero =>
    refine ⟨d+1,by omega,?_⟩
    intro n hn W _ G _ _ S h
    simp only [zero_add,pow_one,Nat.add_mul,one_mul] at h
    rcases host_core G d 1 n S (by omega) with ⟨T,hs,hc,hd⟩ | he
    · exact Or.inl ⟨∅,T,Finset.empty_subset _,hs,by simp,by simp,
        Finset.card_pos.mp hc,by simp,hd⟩
    · exact Or.inr he
  | succ t ih =>
    obtain ⟨C,hEq,hC⟩ := ih
    refine ⟨C+1,by omega,?_⟩
    intro n hn W _ G _ _ S h
    have hp : 0 < n^(t+1+1) := pow_pos (by omega) _
    have hneed : 1 + (C * n^(t+1))*n ≤ S.card := by
      rw [Nat.add_mul,one_mul,pow_succ n (t+1),← Nat.mul_assoc] at h
      rw [pow_succ n (t+1)] at hp
      omega
    rcases host_core G (C*n^(t+1)) 1 n S hneed with ⟨B,hBS,hB,hdB⟩ | he
    · obtain ⟨v,hv⟩ := Finset.card_pos.mp hB
      let A := B.filter (G.Adj v)
      have hAS : A ⊆ S := (Finset.filter_subset _ _).trans hBS
      rcases hC n hn W G A (hdB v hv) with ⟨Q,T,hQ,hT,hcard,hcl,hne,hjoin,hdeg⟩ | ⟨I,hI,hcl⟩
      · have hvQ : v ∉ Q := fun hvQ => G.ne_of_adj (Finset.mem_filter.mp (hQ hvQ)).2 rfl
        left
        refine ⟨insert v Q,T,Finset.insert_subset (hBS hv) (hQ.trans hAS),hT.trans hAS,
          by rw [Finset.card_insert_of_notMem hvQ,hcard],?_,hne,?_,hdeg⟩
        · intro a ha b hb hab
          simp only [Finset.coe_insert,Set.mem_insert_iff,Finset.mem_coe] at ha hb
          rcases ha with rfl | ha <;> rcases hb with rfl | hb
          · exact (hab rfl).elim
          · exact (Finset.mem_filter.mp (hQ hb)).2
          · exact ((Finset.mem_filter.mp (hQ ha)).2).symm
          · exact hcl ha hb hab
        · intro a ha b hb
          rcases Finset.mem_insert.mp ha with rfl | ha
          · exact (Finset.mem_filter.mp (hT hb)).2
          · exact hjoin a ha b hb
      · exact Or.inr ⟨I,hI.trans hAS,hcl⟩
    · exact Or.inr he

/-- A forest on at most d vertices embeds in a nonempty host of minimum
degree at least d. Extend a nonempty forest to a spanning tree and prune leaves. -/
theorem forest_into_core {V W : Type} [Fintype V] [Fintype W] [Nonempty W]
    (H : SimpleGraph V) (G : SimpleGraph W) [DecidableRel G.Adj]
    (hH : H.IsAcyclic) (hd : ∀ w, Fintype.card V ≤ G.degree w) :
    ∃ f : V → W, Function.Injective f ∧ ∀ x y, H.Adj x y → G.Adj (f x) (f y) := by
  classical
  by_cases hem : IsEmpty V
  · letI := hem
    exact ⟨isEmptyElim, fun x => isEmptyElim x, fun x => isEmptyElim x⟩
  haveI : Nonempty V := not_isEmpty_iff.mp hem
  obtain ⟨K,hHK,_,hK⟩ := (SimpleGraph.connected_top (V := V)).exists_isTree_le_of_le_of_isAcyclic
    (show H ≤ ⊤ from le_top) hH
  suffices tree : ∀ M : ℕ, ∀ (X : Type) [Fintype X] (F : SimpleGraph X), F.IsTree →
        Fintype.card X = M → (∀ w, M ≤ G.degree w) →
        ∃ f : X → W, Function.Injective f ∧ ∀ x y, F.Adj x y → G.Adj (f x) (f y) by
    obtain ⟨f,hf,ha⟩ := tree _ _ K hK rfl hd
    exact ⟨f,hf,fun x y h => ha x y (hHK h)⟩
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro X _ F hF hM hdeg
    classical
    by_cases hsmall : M ≤ 1
    · have hpos := Fintype.card_pos_iff.mpr hF.connected.nonempty
      obtain ⟨a,ha⟩ := Fintype.card_eq_one_iff.mp (by omega : Fintype.card X = 1)
      obtain ⟨w⟩ := ‹Nonempty W›
      exact ⟨fun _ => w,fun x y _ => (ha x).trans (ha y).symm,
        fun x y h => (F.ne_of_adj h ((ha x).trans (ha y).symm)).elim⟩
    letI : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨v,hv⟩ := hF.exists_vert_degree_one_of_nontrivial
    let A : Set X := {v}ᶜ
    have hA : (F.induce A).IsTree :=
      ⟨hF.connected.induce_compl_singleton_of_degree_eq_one hv,hF.isAcyclic.induce A⟩
    have hcard : Fintype.card A = M-1 := (card_compl_point v).trans (by rw [hM])
    obtain ⟨f,hf,ha⟩ := ih (M-1) (by omega) _ _ hA hcard (fun w => le_trans (by omega) (hdeg w))
    apply lift_leaf F G v hv Finset.univ ?_ f hf (fun _ => Finset.mem_univ _) ha
    intro w _
    have hh := hdeg w
    simpa [SimpleGraph.degree,SimpleGraph.neighborFinset,Set.toFinset_ofPred,hM] using hh

/-- Deleting a feedback vertex set of size t leaves a forest. Thus the
off-diagonal Ramsey exponent is at most t+1, for arbitrary finite graphs. -/
theorem feedback_ramsey {V : Type} [Fintype V] (H : SimpleGraph V) (P : Finset V)
    (hF : (H.induce ((P : Set V)ᶜ)).IsAcyclic) (n : ℕ) (hn : 1 ≤ n)
    (W : Type) [Fintype W] (G : SimpleGraph W)
    (hW : (Fintype.card V + P.card + 1) * n^(P.card+1) ≤ Fintype.card W) :
    (∃ f : V → W, Function.Injective f ∧ ∀ a b, H.Adj a b → G.Adj (f a) (f b)) ∨
    ∃ I : Finset W, Gᶜ.IsNClique n I := by
  classical
  obtain ⟨C,rfl',hh⟩ := clique_forest_reservoir (Fintype.card V) P.card
  subst C
  have hw' : (Fintype.card V + P.card + 1) * n^(P.card+1) ≤ (Finset.univ : Finset W).card :=
    by simpa using hW
  rcases hh n hn W G Finset.univ hw' with ⟨Q,T,_,_,hQ,hcl,hT,hjoin,hdeg⟩ | ⟨I,_,hi⟩
  · haveI : Nonempty ↥T := hT.to_subtype
    let A : Set V := (P : Set V)ᶜ
    have hcard : Fintype.card A ≤ Fintype.card V := Fintype.card_subtype_le _
    have hdegree (w : ↥T) : Fintype.card A ≤ (G.induce (T : Set W)).degree w := by
      let i (x : ↥(T.filter (G.Adj w.val))) : (G.induce (T : Set W)).neighborSet w :=
        ⟨⟨x.val,(Finset.mem_filter.mp x.property).1⟩,(Finset.mem_filter.mp x.property).2⟩
      have inj : Function.Injective i := fun x y h => Subtype.ext (congrArg (fun z => z.val.val) h)
      have bound := Fintype.card_le_of_injective i inj
      rw [Fintype.card_coe, SimpleGraph.card_neighborSet_eq_degree] at bound
      exact hcard.trans ((hdeg w.val w.property).trans bound)
    obtain ⟨f,hfi,hfa⟩ := forest_into_core (H.induce A) (G.induce (T : Set W)) hF hdegree
    let j : ↥P ≃ ↥Q := Fintype.equivOfCardEq (by simpa using hQ.symm)
    let g (v : V) : W := if h : v ∈ P then (j ⟨v,h⟩).val else (f ⟨v,h⟩).val
    have hd (q : ↥Q) (t : ↥T) : q.val ≠ t.val := G.ne_of_adj (hjoin q q.property t t.property)
    left
    refine ⟨g,?_,?_⟩
    · intro a b hab
      by_cases h₁ : a ∈ P <;> by_cases h₂ : b ∈ P <;> simp only [g,dif_pos,dif_neg,h₁,h₂] at hab
      · exact congrArg Subtype.val (j.injective (Subtype.ext hab))
      · exact (hd _ _ hab).elim
      · exact (hd _ _ hab.symm).elim
      · exact congrArg Subtype.val (hfi (Subtype.ext hab))
    · intro a b hab
      by_cases h₁ : a ∈ P <;> by_cases h₂ : b ∈ P <;> simp only [g,dif_pos,dif_neg,h₁,h₂]
      · apply hcl (j ⟨a,h₁⟩).property (j ⟨b,h₂⟩).property
        exact fun eq => H.ne_of_adj hab (congrArg Subtype.val (j.injective (Subtype.ext eq)))
      · exact hjoin _ (j ⟨a,h₁⟩).property _ (f ⟨b,h₂⟩).property
      · exact (hjoin _ (j ⟨b,h₂⟩).property _ (f ⟨a,h₁⟩).property).symm
      · exact hfa _ _ hab
  · exact Or.inr ⟨I,hi⟩

private theorem branch_count {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (k : ℕ) (hex : (H.edgeSet.ncard : ℤ) - Fintype.card V ≤ ((k+1).choose 2 : ℤ) - 2)
    (hd : ∀ v, 2 ≤ H.degree v) :
    (Finset.univ.filter (fun v => 3 ≤ H.degree v)).card + 4 ≤ 2*((k+1).choose 2) := by
  classical
  have hsum : (∑ v : V, (2 + if 3 ≤ H.degree v then 1 else 0)) ≤ ∑ v : V, H.degree v := by
    apply Finset.sum_le_sum
    intro v _
    split <;> have := hd v <;> omega
  rw [Finset.sum_add_distrib,H.sum_degrees_eq_twice_card_edges] at hsum
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,Finset.sum_boole] at hsum
  have he : H.edgeSet.ncard = H.edgeFinset.card := by
    rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    simp [SimpleGraph.edgeFinset]
  rw [he] at hex
  change Fintype.card V * 2 + (Finset.univ.filter (fun v => 3 ≤ H.degree v)).card ≤ 2*H.edgeFinset.card at hsum
  omega

def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ (V : Type) [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj], H.Connected →
    ((H.edgeSet.ncard:ℤ) - (Fintype.card V:ℤ) ≤ ((k + 1).choose 2 : ℤ) - 2) →
    (∀ v : V, 3 ≤ H.degree v) →
    Fintype.card V + 4 ≤ 2*((k+1).choose 2) →
    (∀ P : Finset V, (H.induce ((P : Set V)ᶜ)).IsAcyclic → k ≤ P.card) →
    ∃ C : ℕ, ∀ (n : ℕ), 1 ≤ n → ∀ (W : Type) [Fintype W] (G : SimpleGraph W),
      C*n^k ≤ Fintype.card W →
        (∃ f : V → W, Function.Injective f ∧ ∀ a b, H.Adj a b → G.Adj (f a) (f b)) ∨
        ∃ s : Finset W, Gᶜ.IsNClique n s

def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ (V : Type) [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj], H.Connected →
    ((H.edgeSet.ncard:ℤ) - (Fintype.card V:ℤ) ≤ ((k + 1).choose 2 : ℤ) - 2) →
    (∀ v : V, 2 ≤ H.degree v) → (∃ v : V, H.degree v = 2) →
    (Finset.univ.filter (fun v => 3 ≤ H.degree v)).card + 4 ≤ 2*((k+1).choose 2) →
    (∀ P : Finset V, (H.induce ((P : Set V)ᶜ)).IsAcyclic → k ≤ P.card) →
    ∃ C : ℕ, ∀ (n : ℕ), 1 ≤ n → ∀ (W : Type) [Fintype W] (G : SimpleGraph W),
      C*n^k ≤ Fintype.card W →
        (∃ f : V → W, Function.Injective f ∧ ∀ a b, H.Adj a b → G.Adj (f a) (f b)) ∨
        ∃ s : Finset W, Gᶜ.IsNClique n s

theorem main : H1 → H2 → OMA.R_arxiv_2202_10388_R1.H2 := by
  intro small subdiv k hk V _ H hconn hex hdeg
  classical
  by_cases fvs : ∃ P : Finset V, P.card < k ∧ (H.induce ((P : Set V)ᶜ)).IsAcyclic
  · obtain ⟨P,hP,hF⟩ := fvs
    refine ⟨Fintype.card V + P.card + 1,?_⟩
    intro n hn W _ G hW
    have hp : n^(P.card+1) ≤ n^k := Nat.pow_le_pow_right hn (by omega)
    exact feedback_ramsey H P hF n hn W G ((Nat.mul_le_mul_left _ hp).trans hW)
  · have hard : ∀ P : Finset V, (H.induce ((P : Set V)ᶜ)).IsAcyclic → k ≤ P.card := by
      intro P hP
      by_contra! h
      exact fvs ⟨P,h,hP⟩
    have hdn (v : V) : 2 ≤ H.degree v := by
      have eqn : (H.neighborSet v).ncard = H.degree v := by
        rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
        simp [SimpleGraph.degree, SimpleGraph.neighborFinset]
      exact eqn ▸ hdeg v
    have b := branch_count H k hex hdn
    by_cases h : ∀ v, 3 ≤ H.degree v
    · have hset : Finset.univ.filter (fun v => 3 ≤ H.degree v) = Finset.univ := by
        ext v; simp [h v]
      rw [hset,Finset.card_univ] at b
      exact small k hk V H hconn hex h b hard
    · push Not at h
      obtain ⟨v,hv⟩ := h
      exact subdiv k hk V H hconn hex hdn ⟨v,le_antisymm (by omega) (hdn v)⟩ b hard

end OMA.R_arxiv_2202_10388_R1_H2_R1
