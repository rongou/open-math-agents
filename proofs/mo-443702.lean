import OMAStatements.S_mo_443702

/-!
# Induced tree partitions of a binomial random graph

For fixed edge probability strictly between zero and one, the minimum number of
edge-disjoint induced trees covering all edges has order p n² / log n with
probability tending to one. The questioner observed the lower-bound strategy.
We realize the upper bound by coloring the leaves of oriented stars and using
an asymmetric Ramsey estimate on every sufficiently large vertex set.

Original question: https://mathoverflow.net/questions/443702
Formal statement credited to @leyanpan. Proof submitted by @jh005479-sudo.
-/

open SimpleGraph Finset
namespace OMA.InducedTreePartition
open OMA.S_mo_443702

variable {n q : ℕ} (G : SimpleGraph (Fin n))

noncomputable def piece (color : Fin n → Fin q) (u : Fin n) (c : Fin q) : Finset (Fin n) := by
  classical exact insert u (univ.filter (fun v => u < v ∧ G.Adj u v ∧ color v = c))

lemma mem_piece (color : Fin n → Fin q) (u v : Fin n) (c : Fin q) :
    v ∈ piece G color u c ↔ v = u ∨ u < v ∧ G.Adj u v ∧ color v = c := by
  classical simp [piece]

lemma edge_piece (color : Fin n → Fin q) (proper : ∀ a b, G.Adj a b → color a ≠ color b)
    {u v : Fin n} (h : G.Adj u v) (hlt : u < v) {w : Fin n} {c : Fin q}
    (hu : u ∈ piece G color w c) (hv : v ∈ piece G color w c) :
    w = u ∧ c = color v := by
  rw [mem_piece] at hu hv
  rcases hu with rfl | ⟨hwu, _, hcu⟩ <;> rcases hv with rfl | ⟨hwv, _, hcv⟩
  · exact (lt_irrefl _ hlt).elim
  · exact ⟨rfl, hcv.symm⟩
  · exact (lt_asymm hlt hwu).elim
  · exact (proper _ _ h (hcu.trans hcv.symm)).elim

lemma piece_tree (color : Fin n → Fin q) (proper : ∀ a b, G.Adj a b → color a ≠ color b)
    (w : Fin n) (c : Fin q) : (G.induce (piece G color w c : Set _)).IsTree := by
  let center : (piece G color w c : Set _) := ⟨w,(mem_piece G color w w c).2 (Or.inl rfl)⟩
  have eqn : G.induce (piece G color w c : Set _) = starGraph center := by
    ext x y
    change G.Adj x.val y.val ↔ _
    rw [starGraph_adj]
    have hx := (mem_piece G color w x.val c).1 x.property
    have hy := (mem_piece G color w y.val c).1 y.property
    constructor
    · intro h
      refine ⟨fun e => h.ne (congrArg Subtype.val e), ?_⟩
      rcases hx with hx | hx
      · exact Or.inl (Subtype.ext hx)
      rcases hy with hy | hy
      · exact Or.inr (Subtype.ext hy)
      exact (proper _ _ h (hx.2.2.trans hy.2.2.symm)).elim
    · rintro ⟨hne, hxw | hyw⟩
      · subst x
        rcases hy with hy | hy
        · exact (hne (Subtype.ext hy.symm)).elim
        exact hy.2.1
      · subst y
        rcases hx with hx | hx
        · exact (hne (Subtype.ext hx)).elim
        exact hx.2.1.symm
  rw [eqn]
  exact isTree_starGraph center

lemma partition_from_coloring (color : Fin n → Fin q)
    (proper : ∀ a b, G.Adj a b → color a ≠ color b) :
    ∃ P : Finset (Finset (Fin n)), TreePartition G P ∧ P.card ≤ n*q := by
  classical
  let make := fun wc : Fin n × Fin q => piece G color wc.1 wc.2
  let P := univ.image make
  have contains (w : Fin n) (c : Fin q) : piece G color w c ∈ P :=
    mem_image.mpr ⟨(w,c),mem_univ _,rfl⟩
  have ordered {u v : Fin n} (hlt : u < v) (h : G.Adj u v) :
      ∃! S, S ∈ P ∧ u ∈ S ∧ v ∈ S := by
    refine ⟨piece G color u (color v), ⟨contains _ _, (mem_piece ..).2 (Or.inl rfl),
      (mem_piece ..).2 (Or.inr ⟨hlt,h,rfl⟩)⟩, ?_⟩
    rintro T ⟨hT,hu,hv⟩
    obtain ⟨⟨w,c⟩, _, rfl⟩ := mem_image.mp hT
    obtain ⟨rfl,rfl⟩ := edge_piece G color proper h hlt hu hv
    rfl
  refine ⟨P, ⟨?_, ?_⟩, ?_⟩
  · intro S h
    obtain ⟨⟨w,c⟩, _, rfl⟩ := mem_image.mp h
    exact piece_tree G color proper w c
  · intro u v h
    rcases lt_or_gt_of_ne h.ne with hl | hg
    · exact ordered hl h
    · simpa only [and_left_comm, and_comm, and_assoc] using ordered hg h.symm
  · simpa [P] using (card_image_le (f := make) (s := univ))

lemma stc_le_colors (color : Fin n → Fin q) (proper : ∀ a b, G.Adj a b → color a ≠ color b) :
    stc G ≤ n*q := by
  obtain ⟨P,h,hs⟩ := partition_from_coloring G color proper
  exact (Nat.sInf_le (show ∃ T, TreePartition G T ∧ T.card = P.card from ⟨P,h,rfl⟩)).trans hs

end OMA.InducedTreePartition

namespace OMA.InducedTreePartition
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V)

def HasClique (s : Finset V) (k : ℕ) : Prop :=
  ∃ t : Finset V, t ⊆ s ∧ t.card = k ∧ G.IsClique (t : Set V)

omit [DecidableEq V] in
lemma clique_mono {s t : Finset V} {k : ℕ} (h : s ⊆ t) :
    HasClique G s k → HasClique G t k := by
  rintro ⟨a,ha,rfl,he⟩
  exact ⟨a,ha.trans h,rfl,he⟩

lemma extend_clique {s t : Finset V} {x : V} {k : ℕ} (hx : x ∈ s)
    (ht : t ⊆ s) (hx' : x ∉ t) (ha : ∀ y ∈ t, G.Adj x y)
    (h : HasClique G t k) : HasClique G s (k+1) := by
  obtain ⟨a,hat,hk,hc⟩ := h
  have hxa : x ∉ a := fun h => hx' (hat h)
  refine ⟨insert x a, insert_subset hx (hat.trans ht), by simp [hxa,hk], ?_⟩
  rw [coe_insert]
  exact hc.insert (fun y hy _ => ha _ (hat hy))

/-- A weighted two-color Ramsey bound. The two exponential bases may be quite different. -/
lemma weighted_ramsey (A B : ℝ) (hA : 1 ≤ A) (hB : 1 ≤ B) (hab : A+B = A*B)
    (i j : ℕ) (s : Finset V) (h : A^i * B^j < s.card+1) :
    HasClique G s (i+1) ∨ HasClique Gᶜ s (j+1) := by
  classical
  have hn : s.Nonempty := by
    by_contra! he
    simp [he] at h
    have ha := one_le_pow₀ hA (n := i)
    have hb := one_le_pow₀ hB (n := j)
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  obtain ⟨x,hx⟩ := hn
  cases i with
  | zero => exact Or.inl ⟨{x}, by simpa using hx, by simp, by simp⟩
  | succ i =>
    cases j with
    | zero => exact Or.inr ⟨{x}, by simpa using hx, by simp, by simp⟩
    | succ j =>
      let u := (s.erase x).filter (G.Adj x)
      let v := (s.erase x).filter (fun y => ¬ G.Adj x y)
      have hu : u ⊆ s := (filter_subset ..).trans (erase_subset ..)
      have hv : v ⊆ s := (filter_subset ..).trans (erase_subset ..)
      have counts : u.card + v.card + 1 = s.card := by
        dsimp [u,v]
        rw [card_filter_add_card_filter_not, card_erase_of_mem hx]
        have := card_pos.mpr (show s.Nonempty from ⟨_,hx⟩)
        omega
      by_cases big : A^i * B^(j+1) < u.card+1
      · rcases weighted_ramsey A B hA hB hab i (j+1) u big with h1 | h2
        · exact Or.inl (extend_clique G hx hu (by simp [u]) (by simp [u]) h1)
        · exact Or.inr (clique_mono _ hu h2)
      · have big' : A^(i+1) * B^j < v.card+1 := by
          push Not at big
          have hc : (u.card : ℝ) + v.card + 1 = s.card := by exact_mod_cast counts
          have split : A^i * B^(j+1) + A^(i+1) * B^j = A^(i+1) * B^(j+1) := by
            simp only [pow_succ]
            linear_combination (A^i * B^j) * hab
          linarith
        rcases weighted_ramsey A B hA hB hab (i+1) j v big' with h1 | h2
        · exact Or.inl (clique_mono _ hv h1)
        · refine Or.inr (extend_clique Gᶜ hx hv (by simp [v]) ?_ h2)
          intro y hy
          have hh := (mem_filter.mp hy)
          exact ⟨(ne_of_mem_erase hh.1).symm,hh.2⟩
termination_by i+j

end OMA.InducedTreePartition

namespace OMA.InducedTreePartition
open SimpleGraph Finset

variable {n : ℕ} (G : SimpleGraph (Fin n))

lemma color_sparse_parts (k m : ℕ) (hk : 0 < k)
    (large : ∀ s : Finset (Fin n), m < s.card → HasClique Gᶜ s k)
    (s : Finset (Fin n)) :
    ∃ f : Fin n → ℕ, (∀ x ∈ s, f x < s.card / k + m) ∧
      ∀ x ∈ s, ∀ y ∈ s, G.Adj x y → f x ≠ f y := by
  classical
  by_cases h : m < s.card
  · obtain ⟨t,ht,htk,htc⟩ := large s h
    let r := s \ t
    have hr : r.card + k = s.card := by
      simpa [r,← htk] using card_sdiff_add_card_eq_card ht
    have hlt : r.card < s.card := by omega
    obtain ⟨f,hf,hproper⟩ := color_sparse_parts k m hk large r
    let b := r.card / k + m
    let f' := fun x => if x ∈ t then b else f x
    have hb : s.card / k + m = b+1 := by
      rw [← hr,Nat.add_div_right _ hk]
      dsimp [b]; omega
    refine ⟨f', ?_, ?_⟩
    · intro x hx
      rw [hb]
      by_cases hxt : x ∈ t
      · simp [f',hxt]
      · have hh := hf x (mem_sdiff.mpr ⟨hx,hxt⟩)
        simpa [f',hxt] using hh.trans (Nat.lt_succ_self b)
    · intro x hx y hy ha
      by_cases hxt : x ∈ t <;> by_cases hyt : y ∈ t
      · exact ((htc hxt hyt ha.ne).2 ha).elim
      · have hh := hf y (mem_sdiff.mpr ⟨hy,hyt⟩)
        simpa [f',hxt,hyt] using hh.ne.symm
      · have hh := hf x (mem_sdiff.mpr ⟨hx,hxt⟩)
        simpa [f',hxt,hyt] using hh.ne
      · simpa [f',hxt,hyt] using hproper x (mem_sdiff.mpr ⟨hx,hxt⟩) y (mem_sdiff.mpr ⟨hy,hyt⟩) ha
  · let e := Fintype.equivFin s
    let f := fun x => if hx : x ∈ s then (e ⟨x,hx⟩).val else 0
    refine ⟨f, ?_, ?_⟩
    · intro x hx
      have hlt := (e ⟨x,hx⟩).isLt
      have heq := Fintype.card_coe s
      simp only [f,dif_pos hx]
      exact hlt.trans_le (heq.le.trans ((le_of_not_gt h).trans (Nat.le_add_left ..)))
    · intro x hx y hy ha he
      simp only [f,dif_pos hx,dif_pos hy] at he
      exact ha.ne (congrArg Subtype.val (e.injective (Fin.ext he)))
termination_by s.card

lemma stc_from_indep_sets (k m : ℕ) (hk : 0 < k)
    (large : ∀ s : Finset (Fin n), m < s.card → HasClique Gᶜ s k) :
    OMA.S_mo_443702.stc G ≤ n*(n/k + m) := by
  classical
  obtain ⟨f,hf,hp⟩ := color_sparse_parts G k m hk large univ
  let c (x : Fin n) : Fin (n/k + m) := ⟨f x, by simpa using hf x (mem_univ _)⟩
  exact stc_le_colors G c (fun a b h e => hp a (mem_univ _) b (mem_univ _) h (congrArg Fin.val e))

end OMA.InducedTreePartition

open SimpleGraph Finset
namespace OMA.InducedTreePartition
open OMA.S_mo_443702
variable {n : ℕ} (G : SimpleGraph (Fin n))

lemma card_tree_le {K : ℕ} (small : ∀ t : Finset (Fin n), Gᶜ.IsClique (t : Set _) → t.card ≤ K)
    {s : Finset (Fin n)} (hs : (G.induce (s : Set _)).IsTree) : s.card ≤ 2*K := by
  classical
  let f := hs.coloringTwo
  let c (x : Fin n) : Fin 2 := if h : x ∈ s then f ⟨x,h⟩ else 0
  have each (i : Fin 2) : (s.filter (fun x => c x = i)).card ≤ K := by
    apply small
    intro x hx y hy hxy
    obtain ⟨hxs,hxc⟩ := mem_filter.mp hx
    obtain ⟨hys,hyc⟩ := mem_filter.mp hy
    refine ⟨hxy,fun h => ?_⟩
    have hh : f ⟨x,hxs⟩ = f ⟨y,hys⟩ := by simpa [c,hxs,hys] using hxc.trans hyc.symm
    exact f.valid (show (G.induce (s : Set _)).Adj ⟨x,hxs⟩ ⟨y,hys⟩ from h) hh
  calc
    s.card = ∑ i : Fin 2, (s.filter (fun x => c x = i)).card :=
      card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
    _ ≤ ∑ _i : Fin 2, K := sum_le_sum (fun i _ => each i)
    _ = _ := by simp

lemma edge_count_bound [DecidableRel G.Adj] {P : Finset (Finset (Fin n))}
    (h : TreePartition G P) {K : ℕ} (small : ∀ s ∈ P, s.card ≤ K) :
    G.edgeFinset.card ≤ P.card * K := by
  classical
  let edges (s : Finset (Fin n)) := G.edgeFinset.filter (fun e => e.toFinset ⊆ s)
  have sub : G.edgeFinset ⊆ P.biUnion edges := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro he
      have ha : G.Adj x y := by simpa using he
      obtain ⟨s,⟨hs,hx,hy⟩,_⟩ := h.2 _ _ ha
      exact mem_biUnion.mpr ⟨s,hs,mem_filter.mpr ⟨he,by simpa [Sym2.toFinset_mk_eq,Finset.insert_subset_iff] using And.intro hx hy⟩⟩
  calc
    G.edgeFinset.card ≤ (P.biUnion edges).card := card_le_card sub
    _ ≤ ∑ s ∈ P, (edges s).card := card_biUnion_le
    _ ≤ ∑ _s ∈ P, K := by
      apply sum_le_sum
      intro s hs
      have he := (h.1 s hs).card_edgeFinset
      have he' : (edges s).card + 1 = s.card := by
        simpa [edges, G.card_filter_edgeFinset_toFinset_subset] using he
      exact (by omega : (edges s).card ≤ s.card) |>.trans (small _ hs)
    _ = _ := by simp

lemma edge_count_stc [DecidableRel G.Adj] {K : ℕ}
    (small : ∀ t : Finset (Fin n), Gᶜ.IsClique (t : Set _) → t.card ≤ K) :
    G.edgeFinset.card ≤ stc G * (2*K) := by
  obtain ⟨P,hP,_⟩ := partition_from_coloring G id (fun _ _ h => h.ne)
  have hn : {k : ℕ | ∃ P, TreePartition G P ∧ P.card = k}.Nonempty :=
    ⟨P.card,P,hP,rfl⟩
  obtain ⟨T,ht,he⟩ := Nat.sInf_mem hn
  change T.card = stc G at he
  rw [← he]
  exact edge_count_bound G ht (fun s hs => card_tree_le G small (ht.1 s hs))

end OMA.InducedTreePartition

namespace OMA.InducedTreePartition
open MeasureTheory ProbabilityTheory MeasureTheory.Measure unitInterval Finset
open scoped ENNReal unitInterval ProbabilityTheory
variable {V : Type*} [Fintype V] [DecidableEq V]

lemma graphMeas {n : ℕ} (s : Set (SimpleGraph (Fin n))) : MeasurableSet s := by
  have h : MeasurableSet (SimpleGraph.edgeSet '' s) := .of_discrete
  simpa only [Set.preimage_image_eq _ SimpleGraph.edgeSet_injective] using h.preimage SimpleGraph.measurable_edgeSet

lemma required_edges {T : Type*} (u : Set T) (s : Finset T) (hu : (s : Set T) ⊆ u)
    (p : I) (b : Prop) [Decidable b] :
    setBer(u,p) {t | ∀ e ∈ s, (e ∈ t ↔ b)} =
      (if b then (toNNReal p : ℝ≥0∞) else (toNNReal (σ p) : ℝ≥0∞)) ^ s.card := by
  classical
  rw [setBernoulli_apply']
  let E : T → Set Prop := fun _ => {b}
  have eqn : (fun f : T → Prop => {i | f i}) ⁻¹' {t | ∀ e ∈ s, (e ∈ t ↔ b)} =
      (s : Set T).pi E := by
    ext f
    change (∀ e ∈ s, f e ↔ b) ↔ (∀ e ∈ s, f e ∈ E e)
    simp [E, eq_iff_iff]
  rw [eqn,infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
  have each (i : T) (hi : i ∈ s) :
      (toNNReal p • dirac (i ∈ u) + toNNReal (σ p) • dirac False : Measure Prop) (E i) =
         (if b then (toNNReal p : ℝ≥0∞) else (toNNReal (σ p) : ℝ≥0∞)) := by
    have h := hu hi
    by_cases hb : b <;> simp [h,hb,E]
  rw [Finset.prod_congr rfl each]
  simp

end OMA.InducedTreePartition

namespace OMA.InducedTreePartition
open MeasureTheory ProbabilityTheory MeasureTheory.Measure unitInterval Finset SimpleGraph
open scoped ENNReal unitInterval ProbabilityTheory
variable {n : ℕ}

noncomputable def pairs (s : Finset (Fin n)) : Finset (Sym2 (Fin n)) := by
  classical exact (⊤ : SimpleGraph (Fin n)).edgeFinset.filter (fun e => e.toFinset ⊆ s)

lemma mem_pairs {s : Finset (Fin n)} {x y : Fin n} :
    s(x,y) ∈ pairs s ↔ x ≠ y ∧ x ∈ s ∧ y ∈ s := by
  classical simp [pairs,Sym2.toFinset_mk_eq,insert_subset_iff]

lemma card_pairs (s : Finset (Fin n)) : (pairs s).card = s.card.choose 2 := by
  classical
  rw [pairs,card_filter_edgeFinset_toFinset_subset]
  have e : (⊤ : SimpleGraph (Fin n)).induce (s : Set _) = ⊤ := induce_eq_top.mpr (by intro x _ y _ h; exact h)
  have eqCard := congrArg (fun g : SimpleGraph (s : Set (Fin n)) => Nat.card g.edgeSet) e
  have hcard : Fintype.card (s : Set (Fin n)) = s.card := Fintype.card_coe s
  simpa only [Nat.card_eq_fintype_card, card_edgeSet, card_edgeFinset_top_eq_card_choose_two, hcard] using eqCard

lemma all_pairs_off (s : Finset (Fin n)) : (pairs s : Set (Sym2 (Fin n))) ⊆ Sym2.diagSetᶜ := by
  intro e
  induction e using Sym2.inductionOn with
  | _ x y => intro he; simpa using (mem_pairs.mp he).1

def homogeneous (b : Bool) (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) : Prop :=
  if b then G.IsClique (s : Set _) else Gᶜ.IsClique (s : Set _)

lemma hom_from_edges (b : Bool) (t : Set (Sym2 (Fin n))) (s : Finset (Fin n)) :
    homogeneous b (fromEdgeSet t) s ↔ ∀ e ∈ pairs s, (e ∈ t ↔ b = true) := by
  constructor
  · intro h e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro he
      obtain ⟨hn,hx,hy⟩ := mem_pairs.mp he
      cases b with
      | true =>
        change (fromEdgeSet t).IsClique (s : Set _) at h
        simpa using ((fromEdgeSet_adj t).mp (h hx hy hn)).1
      | false =>
        change (fromEdgeSet t)ᶜ.IsClique (s : Set _) at h
        simpa using (fun hxy => (h hx hy hn).2 ((fromEdgeSet_adj t).mpr ⟨hxy,hn⟩))
  · intro h
    cases b with
    | true =>
      intro x hx y hy hn
      exact (fromEdgeSet_adj t).mpr ⟨(h _ (mem_pairs.mpr ⟨hn,hx,hy⟩)).2 rfl,hn⟩
    | false =>
      intro x hx y hy hn
      exact ⟨hn, fun ha => Bool.noConfusion ((h _ (mem_pairs.mpr ⟨hn,hx,hy⟩)).1
        ((fromEdgeSet_adj t).mp ha).1)⟩

lemma prob_hom (p : I) (b : Bool) (s : Finset (Fin n)) :
    (binomialRandom (Fin n) p) {G | homogeneous b G s} =
      (if b then (toNNReal p : ℝ≥0∞) else (toNNReal (σ p) : ℝ≥0∞)) ^ s.card.choose 2 := by
  classical
  rw [binomialRandom_eq_map, Measure.map_apply measurable_fromEdgeSet (graphMeas _)]
  have eqn : fromEdgeSet ⁻¹' {G | homogeneous b G s} = {t | ∀ e ∈ pairs s, (e ∈ t ↔ b = true)} := by
    ext t; exact hom_from_edges b t s
  rw [eqn, required_edges _ _ (all_pairs_off s), card_pairs]

lemma prob_some_hom (p : I) (b : Bool) (k : ℕ) :
    (binomialRandom (Fin n) p) {G | ∃ s : Finset (Fin n), s.card = k ∧ homogeneous b G s} ≤
      (n : ℝ≥0∞)^k *
      (if b then (toNNReal p : ℝ≥0∞) else (toNNReal (σ p) : ℝ≥0∞)) ^ k.choose 2 := by
  classical
  let all := (univ : Finset (Fin n)).powersetCard k
  have sub : {G | ∃ s : Finset (Fin n), s.card = k ∧ homogeneous b G s} ⊆
      ⋃ s ∈ all, {G | homogeneous b G s} := by
    rintro G ⟨s,hc,hh⟩
    exact Set.mem_iUnion₂.mpr ⟨s,mem_powersetCard.mpr ⟨subset_univ _,hc⟩,hh⟩
  refine (measure_mono sub).trans ((measure_biUnion_finset_le ..).trans ?_)
  let q : ℝ≥0∞ := if b then toNNReal p else toNNReal (σ p)
  calc
    _ = ∑ _s ∈ all, q ^ k.choose 2 := by
      apply sum_congr rfl
      intro s hs
      rw [prob_hom, (mem_powersetCard.mp hs).2]
    _ = (n.choose k : ℝ≥0∞) * q ^ k.choose 2 := by simp [all]
    _ ≤ _ := by
      refine mul_le_mul_left ?_ _
      exact_mod_cast Nat.choose_le_pow n k

end OMA.InducedTreePartition

namespace OMA.InducedTreePartition
open Real

lemma choose_two_succ (i : ℕ) : (((i+1).choose 2 : ℕ) : ℝ)*2 = (i+1 : ℝ)*i := by
  have h : (i+1).choose 2 * 2 = (i+1)*i := by
    simpa using Nat.choose_succ_right_eq (i+1) 1
  exact_mod_cast h

/-- With logarithmic clique size, the quadratic penalty from the edges absorbs the number of vertex sets. -/
lemma clique_decay {x q D : ℝ} {i : ℕ} (hx : 1 ≤ x) (hq : 0 < q) (hq' : q < 1)
    (hD : D * (-log q) ≥ 4) (hi : D*log x ≤ i) :
    x^(i+1) * q^((i+1).choose 2) ≤ x⁻¹ := by
  have hxp : 0 < x := by linarith
  have hL : 0 ≤ log x := log_nonneg hx
  have hQ := log_neg hq hq'
  have h1 : (i:ℝ)*(-log q) ≥ 4 * log x := by
    calc (4:ℝ) * log x ≤ (D*(-log q))*log x := mul_le_mul_of_nonneg_right hD hL
         _ = (D*log x)*(-log q) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right hi (by linarith)
  have h2 : (i+1 : ℝ) * ((i:ℝ)*(-log q)) ≥ (i+1)* (4*log x) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have he := choose_two_succ i
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow, log_inv]
  push_cast
  have h3 := mul_nonneg (show (0:ℝ) ≤ i by positivity) hL
  nlinarith [congrArg (fun z : ℝ => z * log q) he]

end OMA.InducedTreePartition

namespace OMA.InducedTreePartition
open Real MeasureTheory ProbabilityTheory MeasureTheory.Measure unitInterval Finset SimpleGraph
open scoped ENNReal unitInterval ProbabilityTheory
variable {n : ℕ}

noncomputable def edgesN (G : SimpleGraph (Fin n)) := G.edgeSet.ncard
lemma edgesN_eq (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : edgesN G = G.edgeFinset.card := by
  simp [edgesN,SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']

lemma edge_count_law (p : I) (k : ℕ) :
    (binomialRandom (Fin n) p).real {G | edgesN G = k} =
      ((n.choose 2).choose k : ℝ) * (p:ℝ)^k * (1-p:ℝ)^(n.choose 2-k) := by
  classical
  let u : Set (Sym2 (Fin n)) := Sym2.diagSetᶜ
  have hc : u.ncard = n.choose 2 := by
    rw [Set.ncard_eq_toFinset_card']
    change Sym2.diagSetᶜ.toFinset.card = _
    rw [← edgeFinset_top,card_edgeFinset_top_eq_card_choose_two,Fintype.card_fin]
  rw [binomialRandom_eq_map, map_measureReal_apply measurable_fromEdgeSet (graphMeas _)]
  calc
    _ = (setBer(u,p)).real ((Set.ncard : Set (Sym2 (Fin n)) → ℕ) ⁻¹' {k}) := by
      apply measureReal_congr
      filter_upwards [setBernoulli_ae_subset (u := u) (p := p)] with t ht
      apply propext
      change (fromEdgeSet t).edgeSet.ncard = k ↔ t.ncard = k
      have hh : Disjoint t Sym2.diagSet := Set.disjoint_left.mpr (fun e he => ht he)
      rw [edgeSet_fromEdgeSet,(show t \ Sym2.diagSet = t by exact sdiff_eq_left.mpr hh)]
    _ = ((setBer(u,p)).map Set.ncard).real {k} := (map_measureReal_apply (by fun_prop) .of_discrete).symm
    _ = _ := by rw [map_ncard_setBernoulli_real_singleton (Set.toFinite u),hc]

lemma sparse_prob (p : I) (a : ℝ) :
    (binomialRandom (Fin n) p).real {G | (edgesN G : ℝ) ≤ a*(n.choose 2)} ≤
      (exp a * ((p:ℝ)*exp (-1) + (1-p))) ^ (n.choose 2) := by
  classical
  let N := n.choose 2
  let f (k : ℕ) := (N.choose k : ℝ) * (p:ℝ)^k * (1-p:ℝ)^(N-k)
  let good : Finset ℕ := (range (N+1)).filter (fun k : ℕ => (k:ℝ) ≤ a*N)
  have posf (k : ℕ) : 0 ≤ f k :=
    mul_nonneg (mul_nonneg (by positivity) (pow_nonneg p.2.1 _)) (pow_nonneg (sub_nonneg.mpr p.2.2) _)
  have sub : {G : SimpleGraph (Fin n) | (edgesN G : ℝ) ≤ a*N} ⊆
      ⋃ k ∈ good, {G | edgesN G = k} := by
    intro G h
    have hb : edgesN G ≤ N := by simpa [edgesN_eq,N] using G.card_edgeFinset_le_card_choose_two
    exact Set.mem_iUnion₂.mpr ⟨edgesN G,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hb),h⟩,rfl⟩
  change (binomialRandom (Fin n) p).real {G | (edgesN G : ℝ) ≤ a*N} ≤ _
  refine (measureReal_mono (μ := binomialRandom (Fin n) p) sub (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le ..).trans ?_)
  simp only [edge_count_law]
  change ∑ k ∈ good, f k ≤ _
  calc
    _ ≤ ∑ k ∈ good, exp (a*N) * (exp (-1))^k * f k := by
      apply sum_le_sum; intro k hk
      have h := (mem_filter.mp hk).2
      apply le_mul_of_one_le_left (posf k)
      rw [← exp_nat_mul, ← exp_add, one_le_exp_iff]
      linarith
    _ ≤ ∑ k ∈ range (N+1), exp (a*N) * (exp (-1))^k * f k := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset ..)
      intro k _ _; exact mul_nonneg (by positivity) (posf k)
    _ = _ := by
      rw [mul_pow, ← exp_nat_mul, add_pow]
      rw [mul_sum]
      have hh : (N:ℝ)*a = a*N := mul_comm _ _
      change _ = ∑ k ∈ range (N+1), exp ((N:ℝ)*a)*_
      rw [hh]
      apply sum_congr rfl
      intro k hk
      simp only [f, mul_pow]
      ring

end OMA.InducedTreePartition

namespace OMA.InducedTreePartition
open Finset SimpleGraph Real
open OMA.S_mo_443702

lemma small_of_forbidden {n i : ℕ} (G : SimpleGraph (Fin n))
    (h : ¬∃ t : Finset (Fin n), t.card = i+1 ∧ G.IsClique (t : Set _)) :
    ∀ t : Finset (Fin n), G.IsClique (t : Set _) → t.card ≤ i := by
  intro t ht
  by_contra! hh
  obtain ⟨v,hv,hc⟩ := exists_subset_card_eq hh
  exact h ⟨v,hc,ht.subset (by exact_mod_cast hv)⟩

lemma upper_quant {n : ℕ} (G : SimpleGraph (Fin n)) {D A B : ℝ}
    (hD : 1 ≤ D) (hA : 1 < A) (hB : 1 < B) (hab : A+B=A*B)
    (hla : log A = 1/(8*D)) (hL : 1 ≤ log n) (hn : 1 ≤ (n:ℝ))
    (h : ¬∃ t : Finset (Fin n), t.card = ⌈D*log n⌉₊+1 ∧ G.IsClique (t : Set _)) :
    (stc G : ℝ) ≤ (4*log B+4)*((n:ℝ)^2/log n) := by
  classical
  let i := ⌈D*log n⌉₊
  let j := ⌊log n/(4*log B)⌋₊
  let m := ⌈sqrt n⌉₊
  have hDp : 0 < D := by linarith
  have hLp : 0 < log n := by linarith
  have hn' : 0 < (n:ℝ) := by linarith
  have hLB := log_pos hB
  have hi : (i:ℝ) ≤ 2*(D*log n) := by
    have hle : (1:ℝ) ≤ D*log n := one_le_mul_of_one_le_of_one_le hD hL
    have hh := Nat.ceil_lt_add_one (show 0 ≤ D*log n by positivity)
    dsimp [i]; linarith
  have hj : (j:ℝ)*(4*log B) ≤ log n :=
    (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  have hmul : (i:ℝ)*log A ≤ log n/4 := by
    rw [hla, div_eq_mul_inv, one_mul, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    nlinarith
  have power : A^i * B^j ≤ sqrt n := by
    apply (log_le_log_iff (mul_pos (pow_pos (by linarith) _) (pow_pos (by linarith) _))
      (sqrt_pos_of_pos hn')).mp
    rw [log_mul (by positivity) (by positivity), log_pow, log_pow, log_sqrt (by positivity)]
    linarith
  have big (s : Finset (Fin n)) (hs : m < s.card) : HasClique Gᶜ s (j+1) := by
    have hm : sqrt n ≤ (m:ℝ) := Nat.le_ceil _
    have hs' : (m:ℝ) < s.card := by exact_mod_cast hs
    have cut : A^i * B^j < s.card+1 := by linarith
    rcases weighted_ramsey G A B hA.le hB.le hab i j s cut with hc | hc
    · obtain ⟨t,_,ht,hcl⟩ := hc
      exact (h ⟨t,ht,hcl⟩).elim
    · exact hc
  have hcolor := stc_from_indep_sets G (j+1) m (by omega) big
  have hc : (stc G : ℝ) ≤ (n:ℝ)*(((n/(j+1) : ℕ) : ℝ)+(m:ℝ)) := by exact_mod_cast hcolor
  have hround : log n ≤ ((j:ℝ)+1)*(4*log B) :=
    (div_le_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _).le
  have hdiv : (↑(n/(j+1) : ℕ) : ℝ) ≤ (n:ℝ)*(4*log B)/log n := by
    refine Nat.cast_div_le.trans ?_
    push_cast
    rw [div_le_div_iff₀ (by positivity) hLp]
    nlinarith [mul_le_mul_of_nonneg_left hround hn'.le]
  have hm : (m:ℝ) ≤ 2*sqrt n := by
    have hh := Nat.ceil_lt_add_one (sqrt_nonneg (n:ℝ))
    have hs : 1 ≤ sqrt (n:ℝ) := by simpa using Real.sqrt_le_sqrt hn
    dsimp [m]; linarith
  have hlog : log n ≤ 2*sqrt n := by
    have hh := log_le_sub_one_of_pos (sqrt_pos_of_pos hn')
    rw [log_sqrt hn'.le] at hh
    linarith
  have hm' : (m:ℝ) ≤ 4*(n:ℝ)/log n := by
    rw [le_div_iff₀ hLp]
    have hh := mul_le_mul hm hlog hLp.le (by positivity)
    nlinarith [sq_sqrt hn'.le]
  calc
    _ ≤ _ := hc
    _ ≤ (n:ℝ)*(n*(4*log B)/log n + 4*n/log n) := by gcongr
    _ = _ := by ring

lemma lower_quant {n : ℕ} (G : SimpleGraph (Fin n)) {D a : ℝ}
    (hD : 1 ≤ D) (ha : 0 ≤ a) (hL : 1 ≤ log n) (hn : 2 ≤ n)
    (hedge : a * ((n.choose 2 : ℕ):ℝ) ≤ G.edgeSet.ncard)
    (h : ¬∃ t : Finset (Fin n), t.card = ⌈D*log n⌉₊+1 ∧ Gᶜ.IsClique (t : Set _)) :
    (a/(8*(D+1)))*((n:ℝ)^2/log n) ≤ (stc G : ℝ) := by
  classical
  let i := ⌈D*log n⌉₊
  have hlp : 0 < log n := by linarith
  have hi : (i:ℝ) ≤ (D+1)*log n := by
    have hh := Nat.ceil_lt_add_one (show 0 ≤ D*log n from mul_nonneg (by linarith) hlp.le)
    dsimp [i]; nlinarith
  have hc := edge_count_stc G (small_of_forbidden Gᶜ h)
  have he : (G.edgeSet.ncard : ℝ) ≤ (stc G:ℝ)*(2*(i:ℝ)) := by
    simpa only [Set.ncard_eq_toFinset_card', SimpleGraph.edgeFinset, Nat.cast_mul,Nat.cast_ofNat]
      using (show (G.edgeFinset.card : ℝ) ≤ (stc G:ℝ)*(2*(i:ℝ)) by exact_mod_cast hc)
  have hc' : (n:ℝ)^2 ≤ 4*((n.choose 2 : ℕ):ℝ) := by
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hn
    have hh := choose_two_succ (v+1)
    rw [show 2+v = v+1+1 by omega]
    push_cast at *
    nlinarith
  have hfin : a*(n:ℝ)^2 ≤ (8*(D+1)*log n)*(stc G) := by
    nlinarith [mul_le_mul_of_nonneg_left hc' ha, mul_le_mul_of_nonneg_right hi (show (0:ℝ) ≤ stc G by positivity)]
  rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
  linarith

end OMA.InducedTreePartition

namespace OMA.InducedTreePartition
open MeasureTheory ProbabilityTheory unitInterval Finset SimpleGraph Filter Real
open scoped ENNReal unitInterval ProbabilityTheory Topology
open OMA.S_mo_443702

lemma hom_small_prob {p : I} {q D : ℝ} (hp : (p:ℝ) ≤ q) (hp' : 1-(p:ℝ) ≤ q)
    (hq : 0 < q) (hq' : q < 1) (hD : 4 ≤ D*(-log q)) (n : ℕ) (hn : 1 ≤ (n:ℝ)) (b : Bool) :
    (binomialRandom (Fin n) p).real {G | ∃ s : Finset (Fin n),
      s.card = ⌈D*log n⌉₊+1 ∧ homogeneous b G s} ≤ (n:ℝ)⁻¹ := by
  classical
  let i := ⌈D*log n⌉₊
  let r : ℝ := if b then p else (1-p:ℝ)
  have hr : 0 ≤ r := by cases b <;> simp [r,p.2.1,p.2.2]
  have hrq : r ≤ q := by cases b <;> simp [r,hp,hp']
  have h := prob_some_hom (n:=n) p b (i+1)
  have h' := ENNReal.toReal_mono (by cases b <;> finiteness) h
  have h'' : (binomialRandom (Fin n) p).real {G | ∃ s : Finset (Fin n),
      s.card = i+1 ∧ homogeneous b G s} ≤ (n:ℝ)^(i+1)*r^((i+1).choose 2) := by
    cases b <;> simpa [r,measureReal_def, ENNReal.toReal_mul] using h'
  exact h''.trans <| (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hrq _) (by positivity)).trans
    (clique_decay hn hq hq' hD (Nat.le_ceil _))

lemma choose_two_atTop : Tendsto (fun n : ℕ => n.choose 2) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ tendsto_id
  filter_upwards [eventually_ge_atTop 3] with n hn
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hn
  have hh := Nat.choose_succ_right_eq (3+v) 1
  simp only [Nat.reduceAdd,Nat.choose_one_right] at hh
  have he : 3+v-1 = 2+v := by omega
  rw [he] at hh
  change 3+v ≤ (3+v).choose 2
  nlinarith

lemma full_conclusion : type_of% @OMA.S_mo_443702.main := by
  classical
  intro p hp hp1
  let q : ℝ := max p.val (1-p.val)
  have pq : p.val ≤ q := le_max_left .. 
  have pcq : 1-p.val ≤ q := le_max_right ..
  have hq : 0 < q := hp.trans_le pq
  have hq1 : q < 1 := max_lt hp1 (by linarith)
  have hqlog : 0 < -log q := neg_pos.mpr (log_neg hq hq1)
  let D := 1+4/(-log q)
  have hd : 1 ≤ D := le_add_of_nonneg_right (by positivity)
  have hd' : 0 < D := by linarith
  have hDq : 4 ≤ D*(-log q) := by dsimp [D]; rw [add_mul, div_mul_cancel₀ _ hqlog.ne',one_mul]; linarith
  let A := exp (1/(8*D))
  have hA : 1 < A := one_lt_exp_iff.mpr (by positivity)
  have hla : log A = 1/(8*D) := log_exp _
  let B := A/(A-1)
  have hsub : 0 < A-1 := by linarith
  have hB : 1 < B := (lt_div_iff₀ hsub).mpr (by linarith)
  have hab : A+B=A*B := by dsimp [B]; field_simp; ring
  let w := (p:ℝ)*exp (-1) + (1-p)
  have hwpos : 0 < w := by dsimp [w]; positivity
  have hw1 : w < 1 := by
    have hh : exp (-1) < 1 := exp_lt_one_iff.mpr (by norm_num)
    dsimp [w]; nlinarith [mul_pos hp (sub_pos.mpr hh)]
  let a := -log w / 2
  have ha : 0 < a := by dsimp [a]; linarith [log_neg hwpos hw1]
  let r := exp a * w
  have hr : 0 < r := mul_pos (exp_pos _) hwpos
  have hr1 : r < 1 := by
    apply (log_lt_log_iff hr zero_lt_one).mp
    simp only [r, log_mul (exp_ne_zero _) hwpos.ne', log_exp, log_one]
    dsimp [a]; linarith [log_neg hwpos hw1]
  let c := a/(8*(D+1))
  let C := (4*log B+4)/p.val + c
  have hc : 0 < c := by dsimp [c]; positivity
  have hbase : 0 ≤ (4*log B+4)/p.val := by have := log_pos hB; positivity
  refine ⟨c,C,hc, by dsimp [C]; linarith, ?_⟩
  let Q (n : ℕ) := {G : SimpleGraph (Fin n) |
    c*(p.val*(n:ℝ)^2/log n) ≤ (stc G : ℝ) ∧
    (stc G : ℝ) ≤ C*(p.val*(n:ℝ)^2/log n)}
  let μ (n : ℕ) := binomialRandom (Fin n) p
  have hlog : ∀ᶠ n : ℕ in atTop, 1 ≤ log (n:ℝ) :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  have estimate : ∀ᶠ n : ℕ in atTop,
      1-((n:ℝ)⁻¹+(n:ℝ)⁻¹+r^(n.choose 2)) ≤ (μ n).real (Q n) := by
    filter_upwards [hlog,eventually_ge_atTop 2] with n hl hn
    have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    let bad (b : Bool) := {G : SimpleGraph (Fin n) | ∃ s : Finset (Fin n),
      s.card = ⌈D*log n⌉₊+1 ∧ homogeneous b G s}
    let sparse := {G : SimpleGraph (Fin n) | (edgesN G : ℝ) ≤ a * (n.choose 2)}
    have sub : (Q n)ᶜ ⊆ (bad true ∪ bad false) ∪ sparse := by
      intro G hnot
      by_contra hh
      have hn1 : G ∉ bad true := fun h => hh (Or.inl (Or.inl h))
      have hn2 : G ∉ bad false := fun h => hh (Or.inl (Or.inr h))
      have hn3 : G ∉ sparse := fun h => hh (Or.inr h)
      have edge : a * ((n.choose 2 : ℕ):ℝ) ≤ G.edgeSet.ncard := le_of_not_ge hn3
      have low := lower_quant G hd ha.le hl hn edge hn2
      have up := upper_quant G hd hA hB hab hla hl hn' hn1
      have pos : 0 ≤ (n:ℝ)^2/log n := div_nonneg (by positivity) (by linarith)
      apply hnot
      refine ⟨?_, ?_⟩
      · calc
          _ = c*(p.val*((n:ℝ)^2/log n)) := by ring
          _ ≤ c*(1*((n:ℝ)^2/log n)) := by gcongr
          _ = c*((n:ℝ)^2/log n) := by ring
          _ ≤ _ := low
      · refine up.trans ?_
        have he : (4*log B+4) ≤ C*p.val := by
          dsimp [C]; rw [add_mul,div_mul_cancel₀ _ hp.ne']; nlinarith [mul_nonneg hc.le hp.le]
        calc
          _ ≤ (C*p.val)*((n:ℝ)^2/log n) := mul_le_mul_of_nonneg_right he pos
          _ = _ := by ring
    have hm := measureReal_mono (μ := μ n) sub (measure_ne_top _ _)
    have hu := measureReal_union_le (μ := μ n) (bad true ∪ bad false) sparse
    have hv := measureReal_union_le (μ := μ n) (bad true) (bad false)
    have h1 := hom_small_prob pq pcq hq hq1 hDq n hn' true
    have h2 := hom_small_prob pq pcq hq hq1 hDq n hn' false
    have h3 := sparse_prob (n:=n) p a
    change (μ n).real (bad true) ≤ _ at h1
    change (μ n).real (bad false) ≤ _ at h2
    change (μ n).real sparse ≤ r^(n.choose 2) at h3
    rw [probReal_compl_eq_one_sub (graphMeas _)] at hm
    linarith
  have hinv : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr1).comp choose_two_atTop
  have hreal : Tendsto (fun n => (μ n).real (Q n)) atTop (𝓝 1) := by
    have hlo : Tendsto (fun n : ℕ => 1-((n:ℝ)⁻¹+(n:ℝ)⁻¹+r^(n.choose 2))) atTop (𝓝 1) := by
      simpa [Function.comp_def] using (tendsto_const_nhds (x := (1:ℝ))).sub ((hinv.add hinv).add hpow)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds estimate ?_
    filter_upwards with n
    simp
  have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
  simpa only [Function.comp_def, ofReal_measureReal (measure_ne_top _ _), ENNReal.ofReal_one] using h

end OMA.InducedTreePartition

theorem OMA.solution : type_of% @OMA.S_mo_443702.main := OMA.InducedTreePartition.full_conclusion
