import OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R1_H2_R1_H2_R1

/-!
# Proof of SumnerUniversalTournamentConjecture.sumner_conjecture.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1

Every oriented tree on `n` vertices with at least 10 leaves and at most one leaf per internal
vertex embeds in every tournament on `2n - 2` vertices with minimum out-degree and in-degree at
least `n - 5`. The proof embeds the core tree rooted at an anchor vertex of out-degree or in-degree
at least `n - 1` and matches the leaves by Hall's marriage theorem; in the unique critical case
of 5 out-leaves and 5 in-leaves, the core embedding avoids forming a 5-vertex regular tournament
module on the in-leaf parents.
-/

-- Step SumnerUniversalTournamentConjecture.sumner_conjecture.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1
-- Credit: @dicksonsam

open Finset Digraph SimpleGraph SumnerUniversalTournamentConjecture

namespace SumnerAlphaFour

private lemma ne_of_adj_tourn {V : Type*} {G : Digraph V} (hG : G.IsTournament)
    {u v : V} (h : G.Adj u v) : u ≠ v :=
  fun heq => hG.1 u (heq ▸ h)

private lemma not_adj_rev_tourn {V : Type*} {G : Digraph V} (hG : G.IsTournament)
    {u v : V} (h : G.Adj u v) : ¬ G.Adj v u :=
  (hG.2 u v (ne_of_adj_tourn hG h)).mp h

private lemma adj_or_rev_tourn {V : Type*} {G : Digraph V} (hG : G.IsTournament)
    {u v : V} (hne : u ≠ v) : G.Adj u v ∨ G.Adj v u := by
  by_cases h : G.Adj u v
  · exact Or.inl h
  · exact Or.inr (not_not.mp ((hG.2 u v hne).not.mp h))

private lemma adj_iff_not_rev_tourn {V : Type*} {G : Digraph V} (hG : G.IsTournament)
    {u v : V} (hne : u ≠ v) : G.Adj u v ↔ ¬ G.Adj v u :=
  hG.2 u v hne

private lemma adj_or_rev_orient {W : Type*} {D : Digraph W} {T : SimpleGraph W}
    (hO : D.IsOrientation T) {u v : W} (hT : T.Adj u v) : D.Adj u v ∨ D.Adj v u := by
  by_cases h : D.Adj u v
  · exact Or.inl h
  · exact Or.inr (not_not.mp ((hO.2 u v hT).not.mp h))

private lemma degree_sum_finset {V : Type*} [DecidableEq V] {G : Digraph V}
    [DecidableRel G.Adj] (hG : G.IsTournament) (P : Finset V) (v : V) (hv : v ∈ P) :
    (P.filter (G.Adj v)).card + (P.filter (fun u => G.Adj u v)).card = P.card - 1 := by
  have hdisj : Disjoint (P.filter (G.Adj v)) (P.filter (fun u => G.Adj u v)) :=
    Finset.disjoint_left.mpr fun u hu hw =>
      not_adj_rev_tourn hG (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hw).2
  have hunion : P.filter (G.Adj v) ∪ P.filter (fun u => G.Adj u v) = P.erase v := by
    ext u
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro (⟨huP, h⟩ | ⟨huP, h⟩)
      · exact ⟨(ne_of_adj_tourn hG h).symm, huP⟩
      · exact ⟨ne_of_adj_tourn hG h, huP⟩
    · rintro ⟨hne, huP⟩
      rcases adj_or_rev_tourn hG hne.symm with h | h
      · exact Or.inl ⟨huP, h⟩
      · exact Or.inr ⟨huP, h⟩
  have hc := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hv] at hc
  exact hc

private lemma sum_outDeg_eq_sum_inDeg {V : Type*} [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (P : Finset V) :
    ∑ v ∈ P, (P.filter (G.Adj v)).card = ∑ v ∈ P, (P.filter (fun u => G.Adj u v)).card := by
  simp only [Finset.card_filter]
  exact Finset.sum_comm

private lemma two_mul_sum_inDeg_finset {V : Type*} [DecidableEq V] {G : Digraph V}
    [DecidableRel G.Adj] (hG : G.IsTournament) (P : Finset V) :
    2 * (∑ v ∈ P, (P.filter (fun u => G.Adj u v)).card) = P.card * (P.card - 1) := by
  have hsum : ∑ v ∈ P, ((P.filter (G.Adj v)).card + (P.filter (fun u => G.Adj u v)).card) =
      ∑ _v ∈ P, (P.card - 1) :=
    Finset.sum_congr rfl fun v hv => degree_sum_finset hG P v hv
  rw [Finset.sum_add_distrib, sum_outDeg_eq_sum_inDeg G P, Finset.sum_const, smul_eq_mul] at hsum
  omega

private lemma two_mul_sum_outDeg_finset {V : Type*} [DecidableEq V] {G : Digraph V}
    [DecidableRel G.Adj] (hG : G.IsTournament) (P : Finset V) :
    2 * (∑ v ∈ P, (P.filter (G.Adj v)).card) = P.card * (P.card - 1) := by
  rw [sum_outDeg_eq_sum_inDeg G P]
  exact two_mul_sum_inDeg_finset hG P

private lemma exists_outDeg_ge_n_sub_one {n : ℕ} (hn : 2 ≤ n)
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament) :
    ∃ v : V, n - 1 ≤ (Finset.univ.filter (G.Adj v)).card := by
  by_contra! hlt
  have hle : ∀ v ∈ (Finset.univ : Finset V), 2 * (Finset.univ.filter (G.Adj v)).card ≤ 2 * n - 4 :=
    fun v _ => by have := hlt v; omega
  have hsum_le : ∑ v ∈ (Finset.univ : Finset V), 2 * (Finset.univ.filter (G.Adj v)).card ≤
      (Finset.univ : Finset V).card * (2 * n - 4) := by
    calc ∑ v ∈ (Finset.univ : Finset V), 2 * (Finset.univ.filter (G.Adj v)).card
        ≤ ∑ _v ∈ (Finset.univ : Finset V), (2 * n - 4) := Finset.sum_le_sum hle
      _ = (Finset.univ : Finset V).card * (2 * n - 4) := by rw [Finset.sum_const, smul_eq_mul]
  rw [← Finset.mul_sum] at hsum_le
  have h2 := two_mul_sum_outDeg_finset hG (Finset.univ : Finset V)
  rw [Finset.card_univ, hV] at hsum_le h2
  have hlt_mul : (2 * n - 2) * (2 * n - 4) < (2 * n - 2) * (2 * n - 2 - 1) :=
    Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  omega

private lemma exists_inDeg_ge_n_sub_one {n : ℕ} (hn : 2 ≤ n)
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament) :
    ∃ v : V, n - 1 ≤ (Finset.univ.filter (fun u => G.Adj u v)).card := by
  let Grev : Digraph V := ⟨fun u v => G.Adj v u⟩
  have hGrev : Grev.IsTournament := ⟨fun v => hG.1 v, fun u v huv => hG.2 v u huv.symm⟩
  exact exists_outDeg_ge_n_sub_one hn Grev hV hGrev

private lemma degree_ge_two {W : Type} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) [DecidableRel T.Adj] {x y z : W}
    (hxy : T.Adj x y) (hxz : T.Adj x z) (hyz : y ≠ z) : 2 ≤ T.degree x := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact (Finset.card_pair hyz).symm.trans_le (Finset.card_le_card (by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff,
      SimpleGraph.mem_neighborFinset]
    exact ⟨hxy, hxz⟩))

private lemma unique_neighbor {W : Type} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) [DecidableRel T.Adj] {a b c : W} (ha : T.degree a = 1)
    (hab : T.Adj a b) (hac : T.Adj a c) : b = c := by
  by_contra hne
  have h := degree_ge_two T hab hac hne
  omega

private lemma path_stays_in_core {W : Type} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) [DecidableRel T.Adj] {x y : W} (p : T.Walk x y) :
    p.IsPath → x ∈ ({w : W | T.degree w ≠ 1} : Set W) → y ∈ ({w : W | T.degree w ≠ 1} : Set W) →
      ∀ z ∈ p.support, z ∈ ({w : W | T.degree w ≠ 1} : Set W) := by
  induction p with
  | nil =>
    intro _ hx _ z hz
    simpa [Walk.support_nil] using (List.mem_singleton.mp hz).symm ▸ hx
  | @cons a b c hab q ih =>
    intro hpath ha hc z hz
    have hb : b ∈ ({w : W | T.degree w ≠ 1} : Set W) := by
      cases q with
      | nil => exact hc
      | @cons _ d _ hbd rest =>
        have had : a ≠ d := by
          have hno := (Walk.cons_isPath_iff _ _).mp hpath |>.2
          intro h; apply hno; subst d
          exact List.mem_cons_of_mem b rest.start_mem_support
        have hdeg := degree_ge_two T hab.symm hbd had
        show T.degree b ≠ 1; omega
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact ha
    · exact ih hpath.of_cons hb hc z hz'

private lemma core_isTree {W : Type} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree)
    (hc : Nonempty ({w : W | T.degree w ≠ 1} : Set W)) :
    (T.induce ({w : W | T.degree w ≠ 1} : Set W)).IsTree := by
  have hpre : (T.induce ({w : W | T.degree w ≠ 1} : Set W)).Preconnected := by
    intro x y
    obtain ⟨p, hp⟩ := hT.connected.exists_isPath x.val y.val
    exact ⟨p.induce _ (path_stays_in_core T p hp x.property y.property)⟩
  exact ⟨@SimpleGraph.Connected.mk _ _ hpre hc, hT.isAcyclic.induce _⟩

private lemma path_of_adjacent_leaves {W : Type} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) [DecidableRel T.Adj] {a b z : W} (ha : T.degree a = 1) (hb : T.degree b = 1)
    (hab : T.Adj a b) (p : T.Walk a z) (hp : p.IsPath) : z = a ∨ z = b := by
  cases p with
  | nil => exact Or.inl rfl
  | @cons _ w _ haw q =>
    have e : w = b := unique_neighbor T ha haw hab
    subst w
    cases q with
    | nil => exact Or.inr rfl
    | @cons _ t _ hbt q' =>
      have e' : t = a := unique_neighbor T hb hbt hab.symm
      subst t
      have hno := (Walk.cons_isPath_iff _ _).mp hp |>.2
      exact (hno (List.mem_cons_of_mem _ q'.start_mem_support)).elim

private lemma no_adjacent_leaves {W : Type} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree)
    (hc : Nonempty ({w : W | T.degree w ≠ 1} : Set W))
    {a b : ({w : W | T.degree w = 1} : Set W)} (hab : T.Adj a.val b.val) : False := by
  obtain ⟨c⟩ := hc
  obtain ⟨p, hp⟩ := hT.connected.exists_isPath a.val c.val
  rcases path_of_adjacent_leaves T a.property b.property hab p hp with h | h
  · exact c.property (h.symm ▸ a.property)
  · exact c.property (h.symm ▸ b.property)

private lemma leaf_parent_exists {W : Type} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree)
    (hc : Nonempty ({w : W | T.degree w ≠ 1} : Set W))
    (a : ({w : W | T.degree w = 1} : Set W)) :
    ∃ p : ({w : W | T.degree w ≠ 1} : Set W), T.Adj a.val p.val := by
  have ha : 0 < T.degree a.val := by rw [a.property]; decide
  obtain ⟨p, hap⟩ := (T.degree_pos_iff_exists_adj a.val).mp ha
  have hp : p ∈ ({w : W | T.degree w ≠ 1} : Set W) :=
    fun e => no_adjacent_leaves T hT hc (a := a) (b := ⟨p, e⟩) hap
  exact ⟨⟨p, hp⟩, hap⟩

private lemma leaf_partition_sum {n : ℕ}
    {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    (hcore2 : 2 ≤ n - (Finset.univ.filter (fun w : W =>
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)).card) :
    let Lset := Finset.univ.filter (fun w : W =>
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)
    let Cset := Finset.univ.filter (fun w : W =>
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card ≠ 1)
    Lset.card = ∑ p ∈ Cset, ((Lset.filter (fun l => D.Adj p l)).card +
                             (Lset.filter (fun l => D.Adj l p)).card) := by
  classical
  dsimp only
  obtain ⟨T, hT, hO⟩ := hD
  have hdeg_eq : ∀ w : W, T.degree w =
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card := by
    intro w
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext z
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨adj_or_rev_orient hO, fun h => h.elim (hO.1 w z) (fun hz => (hO.1 z w hz).symm)⟩
  let Lset := Finset.univ.filter (fun w : W =>
    (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)
  let Cset := Finset.univ.filter (fun w : W =>
    (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card ≠ 1)
  have hL_iff : ∀ w : W, w ∈ Lset ↔ T.degree w = 1 := fun w => by simp [Lset, hdeg_eq w]
  have hC_iff : ∀ w : W, w ∈ Cset ↔ T.degree w ≠ 1 := fun w => by simp [Cset, hdeg_eq w]
  have hLC_sum : Cset.card + Lset.card = n := by
    have hdisj : Disjoint Cset Lset := Finset.disjoint_left.mpr fun w hwC hwL =>
      (hC_iff w).mp hwC ((hL_iff w).mp hwL)
    have hunion : Cset ∪ Lset = Finset.univ := by
      ext w; simp only [Finset.mem_union, hC_iff, hL_iff, Finset.mem_univ, iff_true]; tauto
    have hc := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, hW] at hc
    exact hc
  have hC_pos : 0 < Cset.card := by change 2 ≤ n - Lset.card at hcore2; omega
  obtain ⟨c0, hc0⟩ := Finset.card_pos.mp hC_pos
  have hc_ne : Nonempty ({w : W | T.degree w ≠ 1} : Set W) := ⟨⟨c0, (hC_iff c0).mp hc0⟩⟩
  have hbiU : Lset = Cset.biUnion (fun p => Lset.filter (fun l => D.Adj p l ∨ D.Adj l p)) := by
    ext l
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · intro hlL
      have hldeg : T.degree l = 1 := (hL_iff l).mp hlL
      obtain ⟨p, hp⟩ := leaf_parent_exists T hT hc_ne ⟨l, hldeg⟩
      refine ⟨p.val, (hC_iff p.val).mpr p.property, hlL, ?_⟩
      rcases adj_or_rev_orient hO hp with h1 | h2
      · exact Or.inr h1
      · exact Or.inl h2
    · rintro ⟨_, _, hlL, _⟩; exact hlL
  have hpw : (Cset : Set W).PairwiseDisjoint
      (fun p => Lset.filter (fun l => D.Adj p l ∨ D.Adj l p)) := by
    intro p1 _ p2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro l hl1 hl2
    simp only [Finset.mem_filter] at hl1 hl2
    have hldeg : T.degree l = 1 := (hL_iff l).mp hl1.1
    have hT1 : T.Adj l p1 := hl1.2.elim (fun h => (hO.1 p1 l h).symm) (hO.1 l p1)
    have hT2 : T.Adj l p2 := hl2.2.elim (fun h => (hO.1 p2 l h).symm) (hO.1 l p2)
    exact hne (unique_neighbor T hldeg hT1 hT2)
  have hcard_biU := congrArg Finset.card hbiU
  rw [Finset.card_biUnion hpw] at hcard_biU
  rw [hcard_biU]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hdisj_dir : Disjoint (Lset.filter (fun l => D.Adj p l))
      (Lset.filter (fun l => D.Adj l p)) :=
    Finset.disjoint_left.mpr fun l h1 h2 => by
      have hpl := (Finset.mem_filter.mp h1).2
      have hlp := (Finset.mem_filter.mp h2).2
      exact ((hO.2 p l (hO.1 p l hpl)).mp hpl) hlp
  have hun_dir : Lset.filter (fun l => D.Adj p l ∨ D.Adj l p) =
      Lset.filter (fun l => D.Adj p l) ∪ Lset.filter (fun l => D.Adj l p) := by
    ext l; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  rw [hun_dir, Finset.card_union_of_disjoint hdisj_dir]

private lemma cand_card_ge {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (hirr : ∀ v : V, ¬ G.Adj v v)
    (img : Finset V) (u : V) (hu : u ∈ img) (d : ℕ)
    (hdeg : d ≤ (Finset.univ.filter (fun x : V => G.Adj u x)).card ∧
            d ≤ (Finset.univ.filter (fun x : V => G.Adj x u)).card) :
    d - (img.card - 1) ≤ ((Finset.univ.filter (fun x : V => G.Adj u x)) \ img).card ∧
    d - (img.card - 1) ≤ ((Finset.univ.filter (fun x : V => G.Adj x u)) \ img).card := by
  constructor
  · have hsub : (Finset.univ.filter (fun x : V => G.Adj u x)) \ (img.erase u) ⊆
        (Finset.univ.filter (fun x : V => G.Adj u x)) \ img := by
      intro x hx
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase] at hx ⊢
      refine ⟨hx.1, fun hximg => hx.2 ⟨?_, hximg⟩⟩
      intro heq; exact hirr x (heq ▸ hx.1)
    have hc1 := Finset.card_le_card hsub
    have hc2 := Finset.le_card_sdiff (img.erase u) (Finset.univ.filter (fun x : V => G.Adj u x))
    have hc3 : (img.erase u).card = img.card - 1 := Finset.card_erase_of_mem hu
    have hd1 := hdeg.1
    omega
  · have hsub : (Finset.univ.filter (fun x : V => G.Adj x u)) \ (img.erase u) ⊆
        (Finset.univ.filter (fun x : V => G.Adj x u)) \ img := by
      intro x hx
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase] at hx ⊢
      refine ⟨hx.1, fun hximg => hx.2 ⟨?_, hximg⟩⟩
      intro heq; exact hirr x (heq ▸ hx.1)
    have hc1 := Finset.card_le_card hsub
    have hc2 := Finset.le_card_sdiff (img.erase u) (Finset.univ.filter (fun x : V => G.Adj x u))
    have hc3 : (img.erase u).card = img.card - 1 := Finset.card_erase_of_mem hu
    have hd2 := hdeg.2
    omega

private lemma embeds_rooted_of_minDeg_ge :
    ∀ (m : ℕ), 1 ≤ m →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ (r : W) {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          (∀ v : V, ¬ G.Adj v v) →
          ∀ (d : ℕ), m ≤ d + 1 →
          (∀ v : V, d ≤ (Finset.univ.filter (fun u : V => G.Adj v u)).card ∧
                    d ≤ (Finset.univ.filter (fun u : V => G.Adj u v)).card) →
          ∀ (v0 : V), ∃ f : D →g G, Function.Injective f ∧ f r = v0 := by
  intro m
  induction m with
  | zero => intro h0; omega
  | succ m' ih =>
    intro _ W _ _ D _ hW hD r V _ _ G _ hirr d hmd hdeg v0
    classical
    obtain ⟨T, hT, hO⟩ := hD
    by_cases hm' : m' = 0
    · subst hm'
      have hall_r : ∀ w : W, w = r := by
        intro w; by_contra hne
        have hlt : 1 < Fintype.card W := Fintype.one_lt_card_iff.mpr ⟨w, r, hne⟩
        omega
      refine ⟨⟨fun _ => v0, ?_⟩, ?_, rfl⟩
      · intro a b hab
        exact absurd ((hall_r a).trans (hall_r b).symm) (T.ne_of_adj (hO.1 a b hab))
      · intro a b _; exact (hall_r a).trans (hall_r b).symm
    · have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨l1, l2, hl12, hl1deg, hl2deg⟩ := hT.exists_ne_and_degree_eq_one
      have hex_leaf : ∃ l : W, l ≠ r ∧ T.degree l = 1 := by
        by_cases h1 : l1 = r
        · exact ⟨l2, fun h => hl12 (h1.trans h.symm), hl2deg⟩
        · exact ⟨l1, h1, hl1deg⟩
      obtain ⟨l, hlr, hldeg⟩ := hex_leaf
      have hnb_card : (T.neighborFinset l).card = 1 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hldeg
      obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hnb_card
      have hTlp : T.Adj l p := by
        have : p ∈ T.neighborFinset l := hp_eq.symm ▸ Finset.mem_singleton_self p
        exact (SimpleGraph.mem_neighborFinset T l p).mp this
      have hpl_ne : p ≠ l := (T.ne_of_adj hTlp).symm
      have hl_uniq : ∀ z : W, T.Adj l z → z = p := by
        intro z hz
        have : z ∈ ({p} : Finset W) := hp_eq ▸ (SimpleGraph.mem_neighborFinset T l z).mpr hz
        exact Finset.mem_singleton.mp this
      let S : Set W := ({l} : Set W)ᶜ
      have hT' : (T.induce S).IsTree :=
        ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hldeg, hT.isAcyclic.induce S⟩
      let D' : Digraph S := ⟨fun a b => D.Adj a.1 b.1⟩
      have hO' : D'.IsOrientation (T.induce S) :=
        ⟨fun a b h => hO.1 a.1 b.1 h, fun a b h => hO.2 a.1 b.1 h⟩
      have hcardS : Fintype.card S = m' := by
        have h1 : Fintype.card S = Fintype.card ↥(Finset.univ.erase l) := by
          refine Fintype.card_of_bijective
            (f := fun x : S => (⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩⟩ : Finset.univ.erase l))
            ⟨?_, ?_⟩
          · intro a b h; exact Subtype.ext (congrArg (fun z : ↥(Finset.univ.erase l) => z.1) h)
          · rintro ⟨w, hw⟩; exact ⟨⟨w, (Finset.mem_erase.mp hw).1⟩, rfl⟩
        rw [h1, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, hW]; omega
      have hrS : r ∈ S := fun h => hlr (Set.mem_singleton_iff.mp h).symm
      have hpS : p ∈ S := fun h => hpl_ne (Set.mem_singleton_iff.mp h)
      obtain ⟨f', hf'_inj, hf'_r⟩ := ih (by omega) D' hcardS ⟨T.induce S, hT', hO'⟩
        ⟨r, hrS⟩ G hirr d (by omega) hdeg v0
      let img : Finset V := Finset.univ.image f'
      have himg_card : img.card = m' := by
        rw [Finset.card_image_of_injective _ hf'_inj, Finset.card_univ, hcardS]
      have hfp_mem : f' ⟨p, hpS⟩ ∈ img := Finset.mem_image_of_mem f' (Finset.mem_univ _)
      have hcc := cand_card_ge G hirr img (f' ⟨p, hpS⟩) hfp_mem d (hdeg (f' ⟨p, hpS⟩))
      have hex_z : ∃ z : V, z ∉ img ∧
          (D.Adj p l → G.Adj (f' ⟨p, hpS⟩) z) ∧ (D.Adj l p → G.Adj z (f' ⟨p, hpS⟩)) := by
        rcases adj_or_rev_orient hO hTlp.symm with hDpl | hDlp
        · obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega :
            0 < ((Finset.univ.filter (fun u : V => G.Adj (f' ⟨p, hpS⟩) u)) \ img).card)
          simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hz
          exact ⟨z, hz.2, fun _ => hz.1, fun h => absurd h ((hO.2 p l (hO.1 p l hDpl)).mp hDpl)⟩
        · obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega :
            0 < ((Finset.univ.filter (fun u : V => G.Adj u (f' ⟨p, hpS⟩))) \ img).card)
          simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hz
          exact ⟨z, hz.2, fun h => absurd h ((hO.2 l p (hO.1 l p hDlp)).mp hDlp), fun _ => hz.1⟩
      obtain ⟨z, hz_not, hz_out, hz_in⟩ := hex_z
      let f : W → V := fun w => if hw : w = l then z else f' ⟨w, hw⟩
      refine ⟨⟨f, ?_⟩, ?_, ?_⟩
      · intro a b hab
        by_cases hal : a = l <;> by_cases hbl : b = l
        · exact absurd (hal.trans hbl.symm) (T.ne_of_adj (hO.1 a b hab))
        · subst hal; have hbp : b = p := hl_uniq b (hO.1 a b hab); subst hbp
          simp only [f, hbl, ↓reduceDIte]; exact hz_in hab
        · subst hbl; have hap : a = p := hl_uniq a (hO.1 a b hab).symm; subst hap
          simp only [f, hal, ↓reduceDIte]; exact hz_out hab
        · simp only [f, hal, hbl, ↓reduceDIte]; exact f'.map_adj' hab
      · intro a b hEq
        change f a = f b at hEq
        by_cases hal : a = l <;> by_cases hbl : b = l
        · exact hal.trans hbl.symm
        · simp only [f, hal, hbl, ↓reduceDIte] at hEq
          exact absurd (hEq ▸ Finset.mem_image_of_mem f' (Finset.mem_univ (⟨b, hbl⟩ : S))) hz_not
        · simp only [f, hal, hbl, ↓reduceDIte] at hEq
          exact absurd (hEq.symm ▸ Finset.mem_image_of_mem f' (Finset.mem_univ (⟨a, hal⟩ : S))) hz_not
        · simp only [f, hal, hbl, ↓reduceDIte] at hEq
          exact congrArg Subtype.val (hf'_inj hEq)
      · change f r = v0
        simp only [f, hlr.symm, ↓reduceDIte]; exact hf'_r

private lemma exists_core_embedding_pinned_avoid_set :
    ∀ (m : ℕ), 1 ≤ m →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ (r : W) (U : Finset W), U.card = 5 → r ∉ U →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          (∀ v : V, ¬ G.Adj v v) →
          ∀ (d : ℕ), m ≤ d →
          (∀ v : V, d ≤ (Finset.univ.filter (fun u : V => G.Adj v u)).card ∧
                    d ≤ (Finset.univ.filter (fun u : V => G.Adj u v)).card) →
          ∀ (BadSet : Finset V → Prop),
            (∀ (S : Finset V) (z1 z2 : V), S.card = 4 → z1 ∉ S → z2 ∉ S →
              BadSet (insert z1 S) → BadSet (insert z2 S) → z1 = z2) →
            ∀ (v0 : V), ∃ f : D →g G, Function.Injective f ∧ f r = v0 ∧
              ¬ BadSet (U.image f) := by
  intro m
  induction m with
  | zero => intro h0; omega
  | succ m' ih =>
    intro _ W _ _ D _ hW hD r U hUcard hrU V _ _ G _ hirr d hmd hdeg BadSet hBadUniq v0
    classical
    have hUle : U.card ≤ Fintype.card W := Finset.card_le_univ U
    have hm'_pos : 1 ≤ m' := by omega
    obtain ⟨T, hT, hO⟩ := hD
    have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨l1, l2, hl12, hl1deg, hl2deg⟩ := hT.exists_ne_and_degree_eq_one
    have hex_leaf : ∃ l : W, l ≠ r ∧ T.degree l = 1 := by
      by_cases h1 : l1 = r
      · exact ⟨l2, fun h => hl12 (h1.trans h.symm), hl2deg⟩
      · exact ⟨l1, h1, hl1deg⟩
    obtain ⟨l, hlr, hldeg⟩ := hex_leaf
    have hnb_card : (T.neighborFinset l).card = 1 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hldeg
    obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hnb_card
    have hTlp : T.Adj l p := by
      have : p ∈ T.neighborFinset l := hp_eq.symm ▸ Finset.mem_singleton_self p
      exact (SimpleGraph.mem_neighborFinset T l p).mp this
    have hpl_ne : p ≠ l := (T.ne_of_adj hTlp).symm
    have hl_uniq : ∀ z : W, T.Adj l z → z = p := by
      intro z hz
      have : z ∈ ({p} : Finset W) := hp_eq ▸ (SimpleGraph.mem_neighborFinset T l z).mpr hz
      exact Finset.mem_singleton.mp this
    let S : Set W := ({l} : Set W)ᶜ
    have hT' : (T.induce S).IsTree :=
      ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hldeg, hT.isAcyclic.induce S⟩
    let D' : Digraph S := ⟨fun a b => D.Adj a.1 b.1⟩
    have hO' : D'.IsOrientation (T.induce S) :=
      ⟨fun a b h => hO.1 a.1 b.1 h, fun a b h => hO.2 a.1 b.1 h⟩
    have hcardS : Fintype.card S = m' := by
      have h1 : Fintype.card S = Fintype.card ↥(Finset.univ.erase l) := by
        refine Fintype.card_of_bijective
          (f := fun x : S => (⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩⟩ : Finset.univ.erase l))
          ⟨?_, ?_⟩
        · intro a b h; exact Subtype.ext (congrArg (fun z : ↥(Finset.univ.erase l) => z.1) h)
        · rintro ⟨w, hw⟩; exact ⟨⟨w, (Finset.mem_erase.mp hw).1⟩, rfl⟩
      rw [h1, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, hW]; omega
    have hrS : r ∈ S := fun h => hlr (Set.mem_singleton_iff.mp h).symm
    have hpS : p ∈ S := fun h => hpl_ne (Set.mem_singleton_iff.mp h)
    let U' : Finset S := Finset.univ.filter (fun x : S => x.1 ∈ U)
    have hU'img : U'.image Subtype.val = U.erase l := by
      ext w
      simp only [Finset.mem_image, U', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      constructor
      · rintro ⟨x, hxU, rfl⟩; exact ⟨x.2, hxU⟩
      · rintro ⟨hwl, hwU⟩; exact ⟨⟨w, hwl⟩, hwU, rfl⟩
    have hU'card_eq : U'.card = (U.erase l).card := by
      rw [← hU'img, Finset.card_image_of_injective _ Subtype.val_injective]
    have hex_step : ∃ (f' : D' →g G) (z : V),
        Function.Injective f' ∧ f' ⟨r, hrS⟩ = v0 ∧
        z ∉ Finset.univ.image f' ∧
        (D.Adj p l → G.Adj (f' ⟨p, hpS⟩) z) ∧ (D.Adj l p → G.Adj z (f' ⟨p, hpS⟩)) ∧
        ¬ BadSet (if l ∈ U then insert z (U'.image f') else U'.image f') := by
      by_cases hlU : l ∈ U
      · obtain ⟨f', hf'_inj, hf'_r⟩ := embeds_rooted_of_minDeg_ge m' hm'_pos D' hcardS
          ⟨T.induce S, hT', hO'⟩ ⟨r, hrS⟩ G hirr d (by omega) hdeg v0
        let img : Finset V := Finset.univ.image f'
        have himg_card : img.card = m' := by
          rw [Finset.card_image_of_injective _ hf'_inj, Finset.card_univ, hcardS]
        have hfp_mem : f' ⟨p, hpS⟩ ∈ img := Finset.mem_image_of_mem f' (Finset.mem_univ _)
        have hcc := cand_card_ge G hirr img (f' ⟨p, hpS⟩) hfp_mem d (hdeg (f' ⟨p, hpS⟩))
        let S4 : Finset V := U'.image f'
        have hS4_card : S4.card = 4 := by
          rw [Finset.card_image_of_injective _ hf'_inj, hU'card_eq, Finset.card_erase_of_mem hlU, hUcard]
        have hS4_sub : S4 ⊆ img := Finset.image_subset_image (Finset.subset_univ U')
        have hpick : ∀ cand : Finset V, 2 ≤ cand.card → (∀ z ∈ cand, z ∉ img) →
            ∃ z ∈ cand, ¬ BadSet (insert z S4) := by
          intro cand hcand2 hdisj
          obtain ⟨z1, hz1, z2, hz2, hz12⟩ := Finset.one_lt_card.mp (by omega : 1 < cand.card)
          by_cases hb1 : BadSet (insert z1 S4)
          · refine ⟨z2, hz2, fun hb2 => hz12 ?_⟩
            exact hBadUniq S4 z1 z2 hS4_card (fun h => hdisj z1 hz1 (hS4_sub h))
              (fun h => hdisj z2 hz2 (hS4_sub h)) hb1 hb2
          · exact ⟨z1, hz1, hb1⟩
        rcases adj_or_rev_orient hO hTlp.symm with hDpl | hDlp
        · obtain ⟨z, hz, hnb⟩ := hpick
            ((Finset.univ.filter (fun u : V => G.Adj (f' ⟨p, hpS⟩) u)) \ img) (by omega)
            (fun u hu => (Finset.mem_sdiff.mp hu).2)
          simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hz
          refine ⟨f', z, hf'_inj, hf'_r, hz.2, fun _ => hz.1,
            fun h => absurd h ((hO.2 p l (hO.1 p l hDpl)).mp hDpl), ?_⟩
          simpa [hlU, S4] using hnb
        · obtain ⟨z, hz, hnb⟩ := hpick
            ((Finset.univ.filter (fun u : V => G.Adj u (f' ⟨p, hpS⟩))) \ img) (by omega)
            (fun u hu => (Finset.mem_sdiff.mp hu).2)
          simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hz
          refine ⟨f', z, hf'_inj, hf'_r, hz.2,
            fun h => absurd h ((hO.2 l p (hO.1 l p hDlp)).mp hDlp), fun _ => hz.1, ?_⟩
          simpa [hlU, S4] using hnb
      · have hU'card5 : U'.card = 5 := by
          rw [hU'card_eq, Finset.erase_eq_of_notMem hlU, hUcard]
        have hrU' : (⟨r, hrS⟩ : S) ∉ U' := by
          simp only [U', Finset.mem_filter, Finset.mem_univ, true_and]; exact hrU
        obtain ⟨f', hf'_inj, hf'_r, hnb'⟩ := ih hm'_pos D' hcardS ⟨T.induce S, hT', hO'⟩
          ⟨r, hrS⟩ U' hU'card5 hrU' G hirr d (by omega) hdeg BadSet hBadUniq v0
        let img : Finset V := Finset.univ.image f'
        have himg_card : img.card = m' := by
          rw [Finset.card_image_of_injective _ hf'_inj, Finset.card_univ, hcardS]
        have hfp_mem : f' ⟨p, hpS⟩ ∈ img := Finset.mem_image_of_mem f' (Finset.mem_univ _)
        have hcc := cand_card_ge G hirr img (f' ⟨p, hpS⟩) hfp_mem d (hdeg (f' ⟨p, hpS⟩))
        rcases adj_or_rev_orient hO hTlp.symm with hDpl | hDlp
        · obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega :
            0 < ((Finset.univ.filter (fun u : V => G.Adj (f' ⟨p, hpS⟩) u)) \ img).card)
          simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hz
          refine ⟨f', z, hf'_inj, hf'_r, hz.2, fun _ => hz.1,
            fun h => absurd h ((hO.2 p l (hO.1 p l hDpl)).mp hDpl), ?_⟩
          simpa [hlU] using hnb'
        · obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega :
            0 < ((Finset.univ.filter (fun u : V => G.Adj u (f' ⟨p, hpS⟩))) \ img).card)
          simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hz
          refine ⟨f', z, hf'_inj, hf'_r, hz.2,
            fun h => absurd h ((hO.2 l p (hO.1 l p hDlp)).mp hDlp), fun _ => hz.1, ?_⟩
          simpa [hlU] using hnb'
    obtain ⟨f', z, hf'_inj, hf'_r, hz_not, hz_out, hz_in, hnb⟩ := hex_step
    let f : W → V := fun w => if hw : w = l then z else f' ⟨w, hw⟩
    have hUimg_eq : U.image f = if l ∈ U then insert z (U'.image f') else U'.image f' := by
      by_cases hlU : l ∈ U
      · rw [if_pos hlU]
        ext v
        simp only [Finset.mem_image, Finset.mem_insert, U', Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨w, hwU, rfl⟩
          by_cases hwl : w = l
          · left; simp only [f, hwl, ↓reduceDIte]
          · right; exact ⟨⟨w, hwl⟩, hwU, by simp only [f, hwl, ↓reduceDIte]⟩
        · rintro (rfl | ⟨x, hxU, rfl⟩)
          · exact ⟨l, hlU, by simp only [f, ↓reduceDIte]⟩
          · exact ⟨x.1, hxU, by have hxne : x.1 ≠ l := x.2; simp only [f, hxne, ↓reduceDIte]⟩
      · rw [if_neg hlU]
        ext v
        simp only [Finset.mem_image, U', Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨w, hwU, rfl⟩
          have hwl : w ≠ l := fun h => hlU (h ▸ hwU)
          exact ⟨⟨w, hwl⟩, hwU, by simp only [f, hwl, ↓reduceDIte]⟩
        · rintro ⟨x, hxU, rfl⟩
          exact ⟨x.1, hxU, by have hxne : x.1 ≠ l := x.2; simp only [f, hxne, ↓reduceDIte]⟩
    refine ⟨⟨f, ?_⟩, ?_, ?_, ?_⟩
    · intro a b hab
      by_cases hal : a = l <;> by_cases hbl : b = l
      · exact absurd (hal.trans hbl.symm) (T.ne_of_adj (hO.1 a b hab))
      · subst hal; have hbp : b = p := hl_uniq b (hO.1 a b hab); subst hbp
        simp only [f, hbl, ↓reduceDIte]; exact hz_in hab
      · subst hbl; have hap : a = p := hl_uniq a (hO.1 a b hab).symm; subst hap
        simp only [f, hal, ↓reduceDIte]; exact hz_out hab
      · simp only [f, hal, hbl, ↓reduceDIte]; exact f'.map_adj' hab
    · intro a b hEq
      change f a = f b at hEq
      by_cases hal : a = l <;> by_cases hbl : b = l
      · exact hal.trans hbl.symm
      · simp only [f, hal, hbl, ↓reduceDIte] at hEq
        exact absurd (hEq ▸ Finset.mem_image_of_mem f' (Finset.mem_univ (⟨b, hbl⟩ : S))) hz_not
      · simp only [f, hal, hbl, ↓reduceDIte] at hEq
        exact absurd (hEq.symm ▸ Finset.mem_image_of_mem f' (Finset.mem_univ (⟨a, hal⟩ : S))) hz_not
      · simp only [f, hal, hbl, ↓reduceDIte] at hEq
        exact congrArg Subtype.val (hf'_inj hEq)
    · change f r = v0
      simp only [f, hlr.symm, ↓reduceDIte]; exact hf'_r
    · change ¬ BadSet (U.image f)
      rw [hUimg_eq]
      exact hnb

private lemma card_le_of_quad_bound {c r : ℕ} (h : c * (c - 1) ≤ 2 * c * r) : c ≤ 2 * r + 1 := by
  by_contra hgt
  have h1 : 2 * r + 2 ≤ c := by omega
  have h2 : (2 * r + 1) * c ≤ c * (c - 1) := by
    calc (2 * r + 1) * c = c * (2 * r + 1) := Nat.mul_comm _ _
      _ ≤ c * (c - 1) := Nat.mul_le_mul_left c (by omega)
  have h3 : 2 * c * r = (2 * r) * c := by ring
  have h4 : (2 * r) * c < (2 * r + 1) * c := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  omega

set_option maxHeartbeats 1200000 in
private lemma embeds_of_core_embedding_hall {n : ℕ} (hn : 2 ≤ n)
    {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    (hW : Fintype.card W = n)
    (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree) (hO : D.IsOrientation T)
    (hdeg_eq : ∀ w : W, T.degree w =
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card)
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament)
    (hSemi : ∀ v : V, n - 5 ≤ (Finset.univ.filter (G.Adj v)).card ∧
                      n - 5 ≤ (Finset.univ.filter (fun u => G.Adj u v)).card)
    (hk10 : 10 ≤ (Finset.univ.filter (fun w : W =>
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)).card)
    (hcore2 : 2 ≤ n - (Finset.univ.filter (fun w : W =>
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)).card)
    (r0_sub : ({w : W | T.degree w ≠ 1} : Set W))
    (signOut : Bool)
    (f : (⟨fun u v : ({w : W | T.degree w ≠ 1} : Set W) => D.Adj u.1 v.1⟩ : Digraph _) →g G)
    (hf_inj : Function.Injective f)
    (hr0_deg : (signOut = true → n - 1 ≤ (Finset.univ.filter (G.Adj (f r0_sub))).card) ∧
               (signOut = false → n - 1 ≤ (Finset.univ.filter (fun u => G.Adj u (f r0_sub))).card))
    (hNoObs :
      let Lset := Finset.univ.filter (fun w : W =>
        (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)
      let used : Finset V := Finset.univ.image f
      let F : Finset V := Finset.univ \ used
      ∀ d : ℕ, d < 4 → 1 ≤ Lset.card - d →
        ∀ Aplus Aminus : Finset ({w : W | T.degree w ≠ 1} : Set W),
          Disjoint Aplus Aminus →
          (signOut = true → r0_sub ∉ Aplus) →
          (signOut = false → r0_sub ∉ Aminus) →
          Aplus.card * (Aplus.card - 1) ≤ 2 * Aplus.card * (3 - d) →
          Aminus.card * (Aminus.card - 1) ≤ 2 * Aminus.card * (3 - d) →
          (∀ q ∈ Aminus, (used.filter (G.Adj (f q))).card ≤ 3 - d) →
          ∀ U_S : Finset V, U_S.card ≤ Lset.card - d - 1 →
            (∀ q ∈ Aminus, F.filter (fun u => G.Adj u (f q)) ⊆ U_S) →
            (∑ p ∈ Aplus, (Lset.filter (fun l => D.Adj p.1 l)).card) +
              (∑ q ∈ Aminus, (Lset.filter (fun l => D.Adj l q.1)).card) < Lset.card - d) :
    Embeds D G := by
  classical
  let Lset := Finset.univ.filter (fun w : W =>
    (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)
  let Cset := Finset.univ.filter (fun w : W =>
    (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card ≠ 1)
  let k := Lset.card
  let m := Cset.card
  have hL_iff : ∀ w : W, w ∈ Lset ↔ T.degree w = 1 := fun w => by simp [Lset, hdeg_eq w]
  have hC_iff : ∀ w : W, w ∈ Cset ↔ T.degree w ≠ 1 := fun w => by simp [Cset, hdeg_eq w]
  have hLC_sum : m + k = n := by
    have hdisj : Disjoint Cset Lset := Finset.disjoint_left.mpr fun w hwC hwL =>
      (hC_iff w).mp hwC ((hL_iff w).mp hwL)
    have hunion : Cset ∪ Lset = Finset.univ := by
      ext w; simp only [Finset.mem_union, hC_iff, hL_iff, Finset.mem_univ, iff_true]; tauto
    have hc := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, hW] at hc
    exact hc
  have hk10' : 10 ≤ k := hk10
  have hcore2' : 2 ≤ n - k := hcore2
  have hm_ge2 : 2 ≤ m := by omega
  let Csub := ({w : W | T.degree w ≠ 1} : Set W)
  have hc_ne : Nonempty Csub := ⟨r0_sub⟩
  choose parent hparent using leaf_parent_exists T hT hc_ne
  have hcard_core : Fintype.card Csub = m := Fintype.card_of_subtype Cset (fun w => hC_iff w)
  let fc : Csub → V := fun w => f w
  have hfc_inj : Function.Injective fc := hf_inj
  let used : Finset V := Finset.univ.image fc
  have hused_card : used.card = m := by
    rw [Finset.card_image_of_injective _ hfc_inj, Finset.card_univ, hcard_core]
  let F : Finset V := Finset.univ \ used
  have hF_card : F.card = n + k - 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ used), Finset.card_univ, hV, hused_card]
    omega
  let Lsub := ({w : W | T.degree w = 1} : Set W)
  have hLsub_card : Fintype.card Lsub = k := Fintype.card_of_subtype Lset (fun w => hL_iff w)
  let isOut (l : Lsub) : Prop := D.Adj (parent l).val l.val
  let choices (l : Lsub) : Finset V :=
    if isOut l then F.filter (G.Adj (fc (parent l)))
    else F.filter (fun u => G.Adj u (fc (parent l)))
  have hsplit_out : ∀ p : Csub,
      (F.filter (G.Adj (fc p))).card + (used.filter (G.Adj (fc p))).card =
        (Finset.univ.filter (G.Adj (fc p))).card := by
    intro p
    have hdisj : Disjoint (F.filter (G.Adj (fc p))) (used.filter (G.Adj (fc p))) :=
      Finset.disjoint_left.mpr fun u huF huU =>
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp huF).1).2 (Finset.mem_filter.mp huU).1
    have hunion : F.filter (G.Adj (fc p)) ∪ used.filter (G.Adj (fc p)) =
        Finset.univ.filter (G.Adj (fc p)) := by
      ext u; simp only [Finset.mem_union, Finset.mem_filter, F, Finset.mem_sdiff, Finset.mem_univ, true_and]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hsplit_in : ∀ p : Csub,
      (F.filter (fun u => G.Adj u (fc p))).card + (used.filter (fun u => G.Adj u (fc p))).card =
        (Finset.univ.filter (fun u => G.Adj u (fc p))).card := by
    intro p
    have hdisj : Disjoint (F.filter (fun u => G.Adj u (fc p))) (used.filter (fun u => G.Adj u (fc p))) :=
      Finset.disjoint_left.mpr fun u huF huU =>
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp huF).1).2 (Finset.mem_filter.mp huU).1
    have hunion : F.filter (fun u => G.Adj u (fc p)) ∪ used.filter (fun u => G.Adj u (fc p)) =
        Finset.univ.filter (fun u => G.Adj u (fc p)) := by
      ext u; simp only [Finset.mem_union, Finset.mem_filter, F, Finset.mem_sdiff, Finset.mem_univ, true_and]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hused_deg : ∀ p : Csub,
      (used.filter (G.Adj (fc p))).card + (used.filter (fun u => G.Adj u (fc p))).card = m - 1 := by
    intro p
    have hp_mem : fc p ∈ used := Finset.mem_image_of_mem fc (Finset.mem_univ p)
    have h := degree_sum_finset hG used (fc p) hp_mem
    rwa [hused_card] at h
  have hHall : ∀ S : Finset Lsub, S.card ≤ (S.biUnion choices).card := by
    intro S
    by_contra! hviol
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hScard_le_k : S.card ≤ k := by
      have := Finset.card_le_univ S; rwa [hLsub_card] at this
    obtain ⟨d, hd_eq⟩ : ∃ d, d = k - S.card := ⟨_, rfl⟩
    have hSkd : S.card = k - d := by omega
    have h1_le_kd : 1 ≤ k - d := by omega
    obtain ⟨U_S, hUS_eq⟩ : ∃ U, U = S.biUnion choices := ⟨_, rfl⟩
    have hUS_le : U_S.card ≤ k - d - 1 := by rw [hUS_eq]; omega
    obtain ⟨l0, hl0S⟩ := hSne
    have hchoices_lb : ∀ l : Lsub, k - 4 ≤ (choices l).card := by
      intro l
      have h1 := hused_deg (parent l)
      by_cases ho : isOut l
      · have h2 := hsplit_out (parent l)
        have h3 := (hSemi (fc (parent l))).1
        have hch : (choices l).card = (F.filter (G.Adj (fc (parent l)))).card := by
          simp only [choices, ho, ↓reduceIte]
        omega
      · have h2 := hsplit_in (parent l)
        have h3 := (hSemi (fc (parent l))).2
        have hch : (choices l).card = (F.filter (fun u => G.Adj u (fc (parent l)))).card := by
          simp only [choices, ho, ↓reduceIte]
        omega
    have hl0_le_US : (choices l0).card ≤ U_S.card := by
      rw [hUS_eq]; exact Finset.card_le_card (Finset.subset_biUnion_of_mem choices hl0S)
    have hd_lt_4 : d < 4 := by
      have := hchoices_lb l0
      omega
    let Splus := S.filter (fun l => isOut l)
    let Sminus := S.filter (fun l => ¬ isOut l)
    have hS_split : Splus.card + Sminus.card = S.card := by
      have hdisjS : Disjoint Splus Sminus :=
        Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
      rw [← Finset.card_union_of_disjoint hdisjS]
      congr 1; ext l; simp only [Splus, Sminus, Finset.mem_union, Finset.mem_filter]; tauto
    let Aplus : Finset Csub := Splus.image parent
    let Aminus : Finset Csub := Sminus.image parent
    have hDisj : Disjoint Aplus Aminus := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      obtain ⟨lp, hlpS, hlp_eq⟩ := Finset.mem_image.mp hp1
      obtain ⟨lm, hlmS, hlm_eq⟩ := Finset.mem_image.mp hp2
      have hlp_in : lp ∈ S := (Finset.mem_filter.mp hlpS).1
      have hlp_out : isOut lp := (Finset.mem_filter.mp hlpS).2
      have hlm_in : lm ∈ S := (Finset.mem_filter.mp hlmS).1
      have hlm_nout : ¬ isOut lm := (Finset.mem_filter.mp hlmS).2
      have hF_sub : F ⊆ U_S := by
        rw [hUS_eq]
        intro z hzF
        have hzne : z ≠ fc p := fun heq =>
          (Finset.mem_sdiff.mp hzF).2 (heq ▸ Finset.mem_image_of_mem fc (Finset.mem_univ p))
        rcases adj_or_rev_tourn hG hzne.symm with h1 | h2
        · apply Finset.subset_biUnion_of_mem choices hlp_in
          simp only [choices, hlp_out, ↓reduceIte, hlp_eq, Finset.mem_filter]
          exact ⟨hzF, h1⟩
        · apply Finset.subset_biUnion_of_mem choices hlm_in
          simp only [choices, hlm_nout, ↓reduceIte, hlm_eq, Finset.mem_filter]
          exact ⟨hzF, h2⟩
      have hF_le := Finset.card_le_card hF_sub
      omega
    have hr0_not_Ap : signOut = true → r0_sub ∉ Aplus := by
      intro hso hr0mem
      obtain ⟨lp, hlp, hlp_par⟩ := Finset.mem_image.mp hr0mem
      have hlpS : lp ∈ S := (Finset.mem_filter.mp hlp).1
      have hlpOut : isOut lp := (Finset.mem_filter.mp hlp).2
      have hv0_deg : n - 1 ≤ (Finset.univ.filter (G.Adj (fc r0_sub))).card := hr0_deg.1 hso
      have h1 := hsplit_out r0_sub
      have h2 := hused_deg r0_sub
      have hch_eq : (choices lp).card = (F.filter (G.Adj (fc r0_sub))).card := by
        simp only [choices, hlpOut, ↓reduceIte, hlp_par]
      have hle_US : (choices lp).card ≤ U_S.card := by
        rw [hUS_eq]; exact Finset.card_le_card (Finset.subset_biUnion_of_mem choices hlpS)
      omega
    have hr0_not_Am : signOut = false → r0_sub ∉ Aminus := by
      intro hso hr0mem
      obtain ⟨lm, hlm, hlm_par⟩ := Finset.mem_image.mp hr0mem
      have hlmS : lm ∈ S := (Finset.mem_filter.mp hlm).1
      have hlmNout : ¬ isOut lm := (Finset.mem_filter.mp hlm).2
      have hv0_deg : n - 1 ≤ (Finset.univ.filter (fun u => G.Adj u (fc r0_sub))).card := hr0_deg.2 hso
      have h1 := hsplit_in r0_sub
      have h2 := hused_deg r0_sub
      have hch_eq : (choices lm).card = (F.filter (fun u => G.Adj u (fc r0_sub))).card := by
        simp only [choices, hlmNout, ↓reduceIte, hlm_par]
      have hle_US : (choices lm).card ≤ U_S.card := by
        rw [hUS_eq]; exact Finset.card_le_card (Finset.subset_biUnion_of_mem choices hlmS)
      omega
    have hin_used_le : ∀ p ∈ Aplus, (used.filter (fun u => G.Adj u (fc p))).card ≤ 3 - d := by
      intro p hp
      obtain ⟨lp, hlp, hlp_par⟩ := Finset.mem_image.mp hp
      have hlpS : lp ∈ S := (Finset.mem_filter.mp hlp).1
      have hlpOut : isOut lp := (Finset.mem_filter.mp hlp).2
      have hle_US : (choices lp).card ≤ U_S.card := by
        rw [hUS_eq]; exact Finset.card_le_card (Finset.subset_biUnion_of_mem choices hlpS)
      have hch_eq : (choices lp).card = (F.filter (G.Adj (fc p))).card := by
        simp only [choices, hlpOut, ↓reduceIte, hlp_par]
      have h1 := hsplit_out p
      have h2 := hused_deg p
      have h3 := (hSemi (fc p)).1
      omega
    have hout_used_le : ∀ q ∈ Aminus, (used.filter (G.Adj (fc q))).card ≤ 3 - d := by
      intro q hq
      obtain ⟨lm, hlm, hlm_par⟩ := Finset.mem_image.mp hq
      have hlmS : lm ∈ S := (Finset.mem_filter.mp hlm).1
      have hlmNout : ¬ isOut lm := (Finset.mem_filter.mp hlm).2
      have hle_US : (choices lm).card ≤ U_S.card := by
        rw [hUS_eq]; exact Finset.card_le_card (Finset.subset_biUnion_of_mem choices hlmS)
      have hch_eq : (choices lm).card = (F.filter (fun u => G.Adj u (fc q))).card := by
        simp only [choices, hlmNout, ↓reduceIte, hlm_par]
      have h1 := hsplit_in q
      have h2 := hused_deg q
      have h3 := (hSemi (fc q)).2
      omega
    have hAm_sub_US : ∀ q ∈ Aminus, F.filter (fun u => G.Adj u (fc q)) ⊆ U_S := by
      intro q hq
      obtain ⟨lm, hlm, hlm_par⟩ := Finset.mem_image.mp hq
      have hlmS : lm ∈ S := (Finset.mem_filter.mp hlm).1
      have hlmNout : ¬ isOut lm := (Finset.mem_filter.mp hlm).2
      have hch_eq : choices lm = F.filter (fun u => G.Adj u (fc q)) := by
        simp only [choices, hlmNout, ↓reduceIte, hlm_par]
      rw [← hch_eq, hUS_eq]
      exact Finset.subset_biUnion_of_mem choices hlmS
    have hMaster_Ap : Aplus.card * (Aplus.card - 1) ≤ 2 * Aplus.card * (3 - d) := by
      let Pplus : Finset V := Aplus.image fc
      have hPp_card : Pplus.card = Aplus.card := Finset.card_image_of_injective _ hfc_inj
      have hPp_sub : Pplus ⊆ used := Finset.image_subset_image (Finset.subset_univ Aplus)
      have hsum1 : ∑ p ∈ Aplus, (Pplus.filter (fun u => G.Adj u (fc p))).card ≤
          ∑ _p ∈ Aplus, (3 - d) :=
        Finset.sum_le_sum fun p hp =>
          (Finset.card_le_card (Finset.filter_subset_filter _ hPp_sub)).trans (hin_used_le p hp)
      rw [Finset.sum_const, smul_eq_mul] at hsum1
      have hsumP : ∑ p ∈ Aplus, (Pplus.filter (fun u => G.Adj u (fc p))).card =
          ∑ v ∈ Pplus, (Pplus.filter (fun u => G.Adj u v)).card :=
        (Finset.sum_image (f := fun v => (Pplus.filter (fun u => G.Adj u v)).card)
          (fun a _ b _ h => hfc_inj h)).symm
      have h2P := two_mul_sum_inDeg_finset hG Pplus
      rw [hsumP] at hsum1
      rw [hPp_card] at h2P
      have hmul : 2 * (Aplus.card * (3 - d)) = 2 * Aplus.card * (3 - d) := by ring
      omega
    have hMaster_Am : Aminus.card * (Aminus.card - 1) ≤ 2 * Aminus.card * (3 - d) := by
      let Pminus : Finset V := Aminus.image fc
      have hPm_card : Pminus.card = Aminus.card := Finset.card_image_of_injective _ hfc_inj
      have hPm_sub : Pminus ⊆ used := Finset.image_subset_image (Finset.subset_univ Aminus)
      have hsum1 : ∑ q ∈ Aminus, (Pminus.filter (G.Adj (fc q))).card ≤
          ∑ _q ∈ Aminus, (3 - d) :=
        Finset.sum_le_sum fun q hq =>
          (Finset.card_le_card (Finset.filter_subset_filter _ hPm_sub)).trans (hout_used_le q hq)
      rw [Finset.sum_const, smul_eq_mul] at hsum1
      have hsumP : ∑ q ∈ Aminus, (Pminus.filter (G.Adj (fc q))).card =
          ∑ v ∈ Pminus, (Pminus.filter (G.Adj v)).card :=
        (Finset.sum_image (f := fun v => (Pminus.filter (G.Adj v)).card)
          (fun a _ b _ h => hfc_inj h)).symm
      have h2P := two_mul_sum_outDeg_finset hG Pminus
      rw [hsumP] at hsum1
      rw [hPm_card] at h2P
      have hmul : 2 * (Aminus.card * (3 - d)) = 2 * Aminus.card * (3 - d) := by ring
      omega
    let embL : Lsub ↪ W := ⟨Subtype.val, Subtype.val_injective⟩
    have hSp_le : Splus.card ≤ ∑ p ∈ Aplus, (Lset.filter (fun l => D.Adj p.1 l)).card := by
      rw [← Finset.card_map embL]
      have hsubL : Splus.map embL ⊆ Aplus.biUnion (fun p => Lset.filter (fun l => D.Adj p.1 l)) := by
        intro w hw
        obtain ⟨l, hlSp, rfl⟩ := Finset.mem_map.mp hw
        have hlOut : isOut l := (Finset.mem_filter.mp hlSp).2
        refine Finset.mem_biUnion.mpr ⟨parent l, Finset.mem_image_of_mem parent hlSp, ?_⟩
        exact Finset.mem_filter.mpr ⟨(hL_iff l.val).mpr l.property, hlOut⟩
      exact (Finset.card_le_card hsubL).trans Finset.card_biUnion_le
    have hSm_le : Sminus.card ≤ ∑ q ∈ Aminus, (Lset.filter (fun l => D.Adj l q.1)).card := by
      rw [← Finset.card_map embL]
      have hsubL : Sminus.map embL ⊆ Aminus.biUnion (fun q => Lset.filter (fun l => D.Adj l q.1)) := by
        intro w hw
        obtain ⟨l, hlSm, rfl⟩ := Finset.mem_map.mp hw
        have hlNout : ¬ isOut l := (Finset.mem_filter.mp hlSm).2
        have hlIn : D.Adj l.val (parent l).val := by
          rcases adj_or_rev_orient hO (hparent l) with h1 | h2
          · exact h1
          · exact absurd h2 hlNout
        refine Finset.mem_biUnion.mpr ⟨parent l, Finset.mem_image_of_mem parent hlSm, ?_⟩
        exact Finset.mem_filter.mpr ⟨(hL_iff l.val).mpr l.property, hlIn⟩
      exact (Finset.card_le_card hsubL).trans Finset.card_biUnion_le
    have hlt_obs := hNoObs d hd_lt_4 h1_le_kd Aplus Aminus hDisj hr0_not_Ap hr0_not_Am
      hMaster_Ap hMaster_Am hout_used_le U_S hUS_le hAm_sub_US
    change (∑ p ∈ Aplus, (Lset.filter (fun l => D.Adj p.1 l)).card) +
      (∑ q ∈ Aminus, (Lset.filter (fun l => D.Adj l q.1)).card) < k - d at hlt_obs
    omega
  obtain ⟨gL, hgL_inj, hgL_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective choices).mp hHall
  have hgL_F : ∀ l : Lsub, gL l ∉ used := by
    intro l
    have h := hgL_mem l
    by_cases ho : isOut l
    · simp only [choices, ho, ↓reduceIte, Finset.mem_filter, F, Finset.mem_sdiff] at h
      exact h.1.2
    · simp only [choices, ho, ↓reduceIte, Finset.mem_filter, F, Finset.mem_sdiff] at h
      exact h.1.2
  have hgL_out : ∀ l : Lsub, isOut l → G.Adj (fc (parent l)) (gL l) := by
    intro l ho
    have h := hgL_mem l
    simp only [choices, ho, ↓reduceIte, Finset.mem_filter] at h
    exact h.2
  have hgL_in : ∀ l : Lsub, D.Adj l.val (parent l).val → G.Adj (gL l) (fc (parent l)) := by
    intro l hin
    have hno : ¬ isOut l := (hO.2 _ _ (hparent l)).mp hin
    have h := hgL_mem l
    simp only [choices, hno, ↓reduceIte, Finset.mem_filter] at h
    exact h.2
  let g : W → V := fun w => if hw : T.degree w = 1 then gL ⟨w, hw⟩ else fc ⟨w, hw⟩
  refine ⟨⟨g, ?_⟩, ?_⟩
  · intro x y hxy
    by_cases hx : T.degree x = 1 <;> by_cases hy : T.degree y = 1
    · exact (no_adjacent_leaves T hT hc_ne (a := ⟨x, hx⟩) (b := ⟨y, hy⟩) (hO.1 _ _ hxy)).elim
    · let l : Lsub := ⟨x, hx⟩
      have e : y = (parent l).val := unique_neighbor T hx (hO.1 _ _ hxy) (hparent l)
      have e' : (⟨y, hy⟩ : Csub) = parent l := Subtype.ext e
      have h' : D.Adj l.val (parent l).val := e ▸ hxy
      simp only [g, hx, hy, ↓reduceDIte, e']
      exact hgL_in l h'
    · let l : Lsub := ⟨y, hy⟩
      have e : x = (parent l).val := unique_neighbor T hy (hO.1 _ _ hxy).symm (hparent l)
      have e' : (⟨x, hx⟩ : Csub) = parent l := Subtype.ext e
      have h' : isOut l := by change D.Adj (parent l).val y; rwa [← e]
      simp only [g, hx, hy, ↓reduceDIte, e']
      exact hgL_out l h'
    · simp only [g, hx, hy, ↓reduceDIte]
      exact f.map_adj' (u := ⟨x, hx⟩) (v := ⟨y, hy⟩) hxy
  · intro x y hEq
    change g x = g y at hEq
    by_cases hx : T.degree x = 1 <;> by_cases hy : T.degree y = 1
    · simp only [g, hx, hy, ↓reduceDIte] at hEq
      exact congrArg Subtype.val (hgL_inj hEq)
    · simp only [g, hx, hy, ↓reduceDIte] at hEq
      let y_sub : Csub := ⟨y, hy⟩
      exact (hgL_F ⟨x, hx⟩ (hEq ▸ Finset.mem_image_of_mem fc (Finset.mem_univ y_sub))).elim
    · simp only [g, hx, hy, ↓reduceDIte] at hEq
      let x_sub : Csub := ⟨x, hx⟩
      exact (hgL_F ⟨y, hy⟩ (hEq.symm ▸ Finset.mem_image_of_mem fc (Finset.mem_univ x_sub))).elim
    · simp only [g, hx, hy, ↓reduceDIte] at hEq
      exact congrArg Subtype.val (hfc_inj hEq)

set_option maxHeartbeats 1200000 in
theorem solve_H1 :
    OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro n hn W _ _ D _ hW hD
  dsimp only
  intro hcore2 V _ _ G _ hV hG ⟨hk10, hPureSing, hSemi⟩
  classical
  obtain ⟨T, hT, hO⟩ := hD
  have hdeg_eq : ∀ w : W, T.degree w =
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card := by
    intro w
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext z
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨adj_or_rev_orient hO, fun h => h.elim (hO.1 w z) (fun hz => (hO.1 z w hz).symm)⟩
  let Lset := Finset.univ.filter (fun w : W =>
    (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)
  let Cset := Finset.univ.filter (fun w : W =>
    (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card ≠ 1)
  let kp := fun p : W => (Lset.filter (fun l => D.Adj p l)).card
  let km := fun q : W => (Lset.filter (fun l => D.Adj l q)).card
  have hL_iff : ∀ w : W, w ∈ Lset ↔ T.degree w = 1 := fun w => by simp [Lset, hdeg_eq w]
  have hC_iff : ∀ w : W, w ∈ Cset ↔ T.degree w ≠ 1 := fun w => by simp [Cset, hdeg_eq w]
  have hLC_sum : Cset.card + Lset.card = n := by
    have hdisj : Disjoint Cset Lset := Finset.disjoint_left.mpr fun w hwC hwL =>
      (hC_iff w).mp hwC ((hL_iff w).mp hwL)
    have hunion : Cset ∪ Lset = Finset.univ := by
      ext w; simp only [Finset.mem_union, hC_iff, hL_iff, Finset.mem_univ, iff_true]; tauto
    have hc := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, hW] at hc
    exact hc
  let k := Lset.card
  let m := Cset.card
  have hk10' : 10 ≤ k := hk10
  have hcore2' : 2 ≤ n - k := hcore2
  have hmk_sum : m + k = n := hLC_sum
  have hm2 : 2 ≤ m := by omega
  have hpart : k = ∑ p ∈ Cset, (kp p + km p) := leaf_partition_sum D hW ⟨T, hT, hO⟩ hcore2
  have hsum_split : k = (∑ p ∈ Cset, kp p) + (∑ q ∈ Cset, km q) := by
    rw [hpart, Finset.sum_add_distrib]
  have hPureSing' : ∀ p ∈ Cset, kp p + km p ≤ 1 := hPureSing
  let Csub := ({w : W | T.degree w ≠ 1} : Set W)
  have hcard_core : Fintype.card Csub = m := Fintype.card_of_subtype Cset (fun w => hC_iff w)
  have hsum_sub_kp : (∑ p : Csub, kp p.1) = ∑ p ∈ Cset, kp p := by
    refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
    · intro p _; exact (hC_iff p.1).mpr p.2
    · intro a _ b _ h; exact Subtype.ext h
    · intro w hw; exact ⟨⟨w, (hC_iff w).mp hw⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  have hsum_sub_km : (∑ q : Csub, km q.1) = ∑ q ∈ Cset, km q := by
    refine Finset.sum_bij (fun q _ => q.1) ?_ ?_ ?_ ?_
    · intro q _; exact (hC_iff q.1).mpr q.2
    · intro a _ b _ h; exact Subtype.ext h
    · intro w hw; exact ⟨⟨w, (hC_iff w).mp hw⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  have hPure_sub : ∀ p : Csub, kp p.1 + km p.1 ≤ 1 :=
    fun p => hPureSing' p.1 ((hC_iff p.1).mpr p.2)
  have hex_pos : ∀ g : Csub → ℕ, 1 ≤ ∑ p : Csub, g p → ∃ r0 : Csub, 1 ≤ g r0 := by
    intro g hg
    by_contra! h0
    have hsum0 : ∑ p : Csub, g p = 0 := Finset.sum_eq_zero fun p _ => by have := h0 p; omega
    omega
  have hc_ne : Nonempty Csub := by
    obtain ⟨c0, hc0⟩ := Finset.card_pos.mp (by omega : 0 < Cset.card)
    exact ⟨⟨c0, (hC_iff c0).mp hc0⟩⟩
  have hTc := core_isTree T hT hc_ne
  let Dc : Digraph Csub := ⟨fun u v => D.Adj u.1 v.1⟩
  have hDc : IsOrientedTree Dc :=
    ⟨T.induce Csub, hTc, fun _ _ h => hO.1 _ _ h, fun _ _ h => hO.2 _ _ h⟩
  have hkp_le_card : ∀ A : Finset Csub, (∑ p ∈ A, kp p.1) ≤ A.card := by
    intro A
    calc ∑ p ∈ A, kp p.1 ≤ ∑ _p ∈ A, 1 := Finset.sum_le_sum fun p _ => by have := hPure_sub p; omega
      _ = A.card := by simp
  have hkm_le_card : ∀ A : Finset Csub, (∑ q ∈ A, km q.1) ≤ A.card := by
    intro A
    calc ∑ q ∈ A, km q.1 ≤ ∑ _q ∈ A, 1 := Finset.sum_le_sum fun q _ => by have := hPure_sub q; omega
      _ = A.card := by simp
  have pin_out_easy : ∀ (r0 : Csub), 1 ≤ kp r0.1 →
      min 5 ((∑ p : Csub, kp p.1) - 1) + min 5 (∑ q : Csub, km q.1) < k - 1 →
      Embeds D G := by
    intro r0 hr0_1 hlt1
    obtain ⟨v0, hv0⟩ := exists_outDeg_ge_n_sub_one hn G hV hG
    obtain ⟨f, hf_inj, hf_r0⟩ := embeds_rooted_of_minDeg_ge m (by omega) Dc hcard_core hDc
      r0 G hG.1 (n - 5) (by omega) hSemi v0
    refine embeds_of_core_embedding_hall hn D hW T hT hO hdeg_eq G hV hG hSemi hk10 hcore2
      r0 true f hf_inj ⟨fun _ => hf_r0.symm ▸ hv0, fun hf => by cases hf⟩ ?_
    dsimp only
    intro d hd _ Aplus Aminus _ hr0_not _ hMAp hMAm _ _ _ _
    change (∑ p ∈ Aplus, kp p.1) + (∑ q ∈ Aminus, km q.1) < k - d
    have hAp_er : Aplus ⊆ Finset.univ.erase r0 := fun x hx =>
      Finset.mem_erase.mpr ⟨fun heq => hr0_not rfl (heq ▸ hx), Finset.mem_univ x⟩
    have hs1_rem : ∑ p ∈ Aplus, kp p.1 ≤ ∑ p ∈ Finset.univ.erase r0, kp p.1 :=
      Finset.sum_le_sum_of_subset hAp_er
    have her_eq := Finset.add_sum_erase Finset.univ (fun p : Csub => kp p.1) (Finset.mem_univ r0)
    have hs2_all : ∑ q ∈ Aminus, km q.1 ≤ ∑ q : Csub, km q.1 :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ Aminus)
    have hs1_c : ∑ p ∈ Aplus, kp p.1 ≤ Aplus.card := hkp_le_card Aplus
    have hs2_c : ∑ q ∈ Aminus, km q.1 ≤ Aminus.card := hkm_le_card Aminus
    have hAp_bd := card_le_of_quad_bound hMAp
    have hAm_bd := card_le_of_quad_bound hMAm
    by_cases hd0 : d = 0
    · subst hd0; omega
    by_cases hd1 : d = 1
    · subst hd1; omega
    by_cases hd2 : d = 2
    · subst hd2; omega
    · have hd3 : d = 3 := by omega
      subst hd3; omega
  have pin_in_easy : ∀ (r0 : Csub), 1 ≤ km r0.1 →
      min 5 (∑ p : Csub, kp p.1) + min 5 ((∑ q : Csub, km q.1) - 1) < k - 1 →
      Embeds D G := by
    intro r0 hr0_1 hlt1
    obtain ⟨v0, hv0⟩ := exists_inDeg_ge_n_sub_one hn G hV hG
    obtain ⟨f, hf_inj, hf_r0⟩ := embeds_rooted_of_minDeg_ge m (by omega) Dc hcard_core hDc
      r0 G hG.1 (n - 5) (by omega) hSemi v0
    refine embeds_of_core_embedding_hall hn D hW T hT hO hdeg_eq G hV hG hSemi hk10 hcore2
      r0 false f hf_inj ⟨fun ht => (by cases ht), fun _ => hf_r0.symm ▸ hv0⟩ ?_
    dsimp only
    intro d hd _ Aplus Aminus _ _ hr0_not hMAp hMAm _ _ _ _
    change (∑ p ∈ Aplus, kp p.1) + (∑ q ∈ Aminus, km q.1) < k - d
    have hAm_er : Aminus ⊆ Finset.univ.erase r0 := fun x hx =>
      Finset.mem_erase.mpr ⟨fun heq => hr0_not rfl (heq ▸ hx), Finset.mem_univ x⟩
    have hs2_rem : ∑ q ∈ Aminus, km q.1 ≤ ∑ q ∈ Finset.univ.erase r0, km q.1 :=
      Finset.sum_le_sum_of_subset hAm_er
    have her_eq := Finset.add_sum_erase Finset.univ (fun q : Csub => km q.1) (Finset.mem_univ r0)
    have hs1_all : ∑ p ∈ Aplus, kp p.1 ≤ ∑ p : Csub, kp p.1 :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ Aplus)
    have hs1_c : ∑ p ∈ Aplus, kp p.1 ≤ Aplus.card := hkp_le_card Aplus
    have hs2_c : ∑ q ∈ Aminus, km q.1 ≤ Aminus.card := hkm_le_card Aminus
    have hAp_bd := card_le_of_quad_bound hMAp
    have hAm_bd := card_le_of_quad_bound hMAm
    by_cases hd0 : d = 0
    · subst hd0; omega
    by_cases hd1 : d = 1
    · subst hd1; omega
    by_cases hd2 : d = 2
    · subst hd2; omega
    · have hd3 : d = 3 := by omega
      subst hd3; omega
  let Kplus := ∑ p : Csub, kp p.1
  let Kminus := ∑ q : Csub, km q.1
  have hKsum : k = Kplus + Kminus := by
    change k = (∑ p : Csub, kp p.1) + (∑ q : Csub, km q.1)
    rw [hsum_sub_kp, hsum_sub_km, hsum_split]
  by_cases hcrit : k = 10 ∧ Kplus = 5 ∧ Kminus = 5
  · obtain ⟨hk10_eq, hKp5, hKm5⟩ := hcrit
    change (∑ p : Csub, kp p.1) = 5 at hKp5
    change (∑ q : Csub, km q.1) = 5 at hKm5
    have hmk : m + k = n := hLC_sum
    obtain ⟨r0, hr0_p1⟩ := hex_pos (fun p : Csub => kp p.1) (by omega)
    have hr0_m0 : km r0.1 = 0 := by have := hPure_sub r0; omega
    let U : Finset Csub := Finset.univ.filter (fun q : Csub => 1 ≤ km q.1)
    have hU_card : U.card = 5 := by
      rw [Finset.card_filter]
      have hcongr : (∑ q : Csub, if 1 ≤ km q.1 then 1 else 0) = ∑ q : Csub, km q.1 :=
        Finset.sum_congr rfl fun q _ => by have := hPure_sub q; split_ifs <;> omega
      rw [hcongr]; exact hKm5
    have hr0_notU : r0 ∉ U := by
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    let BadSet : Finset V → Prop := fun X =>
      X.card = 5 ∧
      (∀ x ∈ X, (X.filter (G.Adj x)).card = 2) ∧
      (∀ w : V, w ∉ X → ∀ x ∈ X, ∀ y ∈ X, G.Adj x w ↔ G.Adj y w)
    have hBadUniq : ∀ (S : Finset V) (z1 z2 : V), S.card = 4 → z1 ∉ S → z2 ∉ S →
        BadSet (insert z1 S) → BadSet (insert z2 S) → z1 = z2 := by
      intro S z1 z2 hSc hz1S hz2S hB1 hB2
      by_contra hz12
      have hz2_not1 : z2 ∉ insert z1 S := by
        simp only [Finset.mem_insert, not_or]; exact ⟨Ne.symm hz12, hz2S⟩
      obtain ⟨x0, hx0S⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      have hsame : ∀ y ∈ S, G.Adj z2 x0 ↔ G.Adj z2 y := by
        intro y hyS
        have hx0_ne : z2 ≠ x0 := fun h => hz2S (h ▸ hx0S)
        have hy_ne : z2 ≠ y := fun h => hz2S (h ▸ hyS)
        have hhom := hB1.2.2 z2 hz2_not1 x0 (Finset.mem_insert_of_mem hx0S)
          y (Finset.mem_insert_of_mem hyS)
        rw [adj_iff_not_rev_tourn hG hx0_ne, adj_iff_not_rev_tourn hG hy_ne]
        exact hhom.not
      have hfilt_eq : (insert z2 S).filter (G.Adj z2) = S.filter (G.Adj z2) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hy_eq | hyS, hadj⟩
          · subst hy_eq; exact absurd hadj (hG.1 y)
          · exact ⟨hyS, hadj⟩
        · rintro ⟨hyS, hadj⟩; exact ⟨Or.inr hyS, hadj⟩
      have hdeg2 := hB2.2.1 z2 (Finset.mem_insert_self z2 S)
      rw [hfilt_eq] at hdeg2
      by_cases h0 : G.Adj z2 x0
      · have hall : S.filter (G.Adj z2) = S :=
          Finset.filter_eq_self.mpr fun y hyS => (hsame y hyS).mp h0
        rw [hall, hSc] at hdeg2; omega
      · have hnone : S.filter (G.Adj z2) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun y hyS => fun hadj => h0 ((hsame y hyS).mpr hadj)
        rw [hnone] at hdeg2; simp at hdeg2
    obtain ⟨v0, hv0⟩ := exists_outDeg_ge_n_sub_one hn G hV hG
    obtain ⟨f, hf_inj, hf_r0, hNotBad⟩ := exists_core_embedding_pinned_avoid_set
      m (by omega) Dc hcard_core hDc r0 U hU_card hr0_notU G hG.1 (n - 5) (by omega)
      hSemi BadSet hBadUniq v0
    refine embeds_of_core_embedding_hall hn D hW T hT hO hdeg_eq G hV hG hSemi hk10 hcore2
      r0 true f hf_inj ⟨fun _ => hf_r0.symm ▸ hv0, fun hf => by cases hf⟩ ?_
    dsimp only
    intro d hd _ Aplus Aminus _ hr0_not _ hMAp hMAm hout_used U_S hUS_le hAm_sub_US
    change U_S.card ≤ k - d - 1 at hUS_le
    change (∑ p ∈ Aplus, kp p.1) + (∑ q ∈ Aminus, km q.1) < k - d
    have hAp_er : Aplus ⊆ Finset.univ.erase r0 := fun x hx =>
      Finset.mem_erase.mpr ⟨fun heq => hr0_not rfl (heq ▸ hx), Finset.mem_univ x⟩
    have hs1_rem : ∑ p ∈ Aplus, kp p.1 ≤ ∑ p ∈ Finset.univ.erase r0, kp p.1 :=
      Finset.sum_le_sum_of_subset hAp_er
    have her_eq := Finset.add_sum_erase Finset.univ (fun p : Csub => kp p.1) (Finset.mem_univ r0)
    have hs2_all : ∑ q ∈ Aminus, km q.1 ≤ ∑ q : Csub, km q.1 :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ Aminus)
    have hs1_c : ∑ p ∈ Aplus, kp p.1 ≤ Aplus.card := hkp_le_card Aplus
    have hs2_c : ∑ q ∈ Aminus, km q.1 ≤ Aminus.card := hkm_le_card Aminus
    have hAp_bd := card_le_of_quad_bound hMAp
    have hAm_bd := card_le_of_quad_bound hMAm
    by_cases hd0 : d = 0
    · subst hd0; omega
    by_cases hd2 : d = 2
    · subst hd2; omega
    by_cases hd3 : d = 3
    · subst hd3; omega
    have hd1 : d = 1 := by omega
    subst hd1
    by_contra! hge9
    have hSm_eq5 : ∑ q ∈ Aminus, km q.1 = 5 := by omega
    have hU_sub_Am : U ⊆ Aminus := by
      intro q hqU
      by_contra hq_not
      have hAm_er : Aminus ⊆ Finset.univ.erase q := fun x hx =>
        Finset.mem_erase.mpr ⟨fun heq => hq_not (heq ▸ hx), Finset.mem_univ x⟩
      have hs_le : ∑ x ∈ Aminus, km x.1 ≤ ∑ x ∈ Finset.univ.erase q, km x.1 :=
        Finset.sum_le_sum_of_subset hAm_er
      have heq := Finset.add_sum_erase Finset.univ (fun x : Csub => km x.1) (Finset.mem_univ q)
      have hq1 : 1 ≤ km q.1 := (Finset.mem_filter.mp hqU).2
      omega
    have hAm_eq_U : Aminus = U :=
      (Finset.eq_of_subset_of_card_le hU_sub_Am (by omega)).symm
    let used : Finset V := Finset.univ.image f
    let F : Finset V := Finset.univ \ used
    let X : Finset V := U.image f
    have hX_card : X.card = 5 := by
      rw [Finset.card_image_of_injective _ hf_inj, hU_card]
    have hX_sub_used : X ⊆ used := Finset.image_subset_image (Finset.subset_univ U)
    have hused_card : used.card = m := by
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, hcard_core]
    have hx_used_out_le2 : ∀ x ∈ X, (used.filter (G.Adj x)).card ≤ 2 := by
      intro x hx
      obtain ⟨q, hqU, rfl⟩ := Finset.mem_image.mp hx
      have hqAm : q ∈ Aminus := hAm_eq_U ▸ hqU
      simpa using hout_used q hqAm
    have hx_X_le_used : ∀ x ∈ X, (X.filter (G.Adj x)).card ≤ (used.filter (G.Adj x)).card :=
      fun x _ => Finset.card_le_card (Finset.filter_subset_filter _ hX_sub_used)
    have hsumX : ∑ x ∈ X, (X.filter (G.Adj x)).card = 10 := by
      have h2 := two_mul_sum_outDeg_finset hG X
      rw [hX_card] at h2; omega
    have hsum2 : ∑ _x ∈ X, 2 = 10 := by rw [Finset.sum_const, smul_eq_mul, hX_card]
    have hsum_eq : ∑ x ∈ X, (X.filter (G.Adj x)).card = ∑ _x ∈ X, 2 := hsumX.trans hsum2.symm
    have hx_deg2 : ∀ x ∈ X, (X.filter (G.Adj x)).card = 2 := by
      have hle : ∀ x ∈ X, (X.filter (G.Adj x)).card ≤ 2 :=
        fun x hx => (hx_X_le_used x hx).trans (hx_used_out_le2 x hx)
      exact (Finset.sum_eq_sum_iff_of_le hle).mp hsum_eq
    have hx_used_eq2 : ∀ x ∈ X, (used.filter (G.Adj x)).card = 2 := by
      intro x hx
      have h1 := hx_deg2 x hx
      have h2 := hx_X_le_used x hx
      have h3 := hx_used_out_le2 x hx
      omega
    have hx_ext_zero : ∀ x ∈ X, ((used \ X).filter (G.Adj x)).card = 0 := by
      intro x hx
      have hdisj : Disjoint (X.filter (G.Adj x)) ((used \ X).filter (G.Adj x)) :=
        Finset.disjoint_left.mpr fun w hw1 hw2 =>
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw2).1).2 (Finset.mem_filter.mp hw1).1
      have hunion : X.filter (G.Adj x) ∪ (used \ X).filter (G.Adj x) = used.filter (G.Adj x) := by
        ext w; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨⟨h1, _⟩, h2⟩)
          · exact ⟨hX_sub_used h1, h2⟩
          · exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; by_cases hX : w ∈ X <;> tauto
      have hc := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hdisj, hx_deg2 x hx, hx_used_eq2 x hx] at hc
      omega
    have hx_Fin_eq : ∀ x ∈ X, F.filter (fun u => G.Adj u x) = U_S := by
      intro x hx
      obtain ⟨q, hqU, rfl⟩ := Finset.mem_image.mp hx
      have hqAm : q ∈ Aminus := hAm_eq_U ▸ hqU
      have hsub := hAm_sub_US q hqAm
      have hsplit_in : (F.filter (fun u => G.Adj u (f q))).card +
          (used.filter (fun u => G.Adj u (f q))).card =
          (Finset.univ.filter (fun u => G.Adj u (f q))).card := by
        have hdisj : Disjoint (F.filter (fun u => G.Adj u (f q)))
            (used.filter (fun u => G.Adj u (f q))) :=
          Finset.disjoint_left.mpr fun u huF huU =>
            (Finset.mem_sdiff.mp (Finset.mem_filter.mp huF).1).2 (Finset.mem_filter.mp huU).1
        have hunion : F.filter (fun u => G.Adj u (f q)) ∪ used.filter (fun u => G.Adj u (f q)) =
            Finset.univ.filter (fun u => G.Adj u (f q)) := by
          ext u; simp only [Finset.mem_union, Finset.mem_filter, F, Finset.mem_sdiff, Finset.mem_univ, true_and]
          tauto
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      have hused_d := degree_sum_finset hG used (f q) (hX_sub_used hx)
      rw [hused_card] at hused_d
      have hu2 := hx_used_eq2 (f q) hx
      have hsemi_in := (hSemi (f q)).2
      exact Finset.eq_of_subset_of_card_le hsub (by omega)
    have hBad : BadSet X := by
      refine ⟨hX_card, hx_deg2, ?_⟩
      intro w hwX x hx y hy
      by_cases hwU : w ∈ used
      · have hw_sdiff : w ∈ used \ X := Finset.mem_sdiff.mpr ⟨hwU, hwX⟩
        have hnx : ¬ G.Adj x w := fun h => by
          have hmem : w ∈ (used \ X).filter (G.Adj x) := Finset.mem_filter.mpr ⟨hw_sdiff, h⟩
          have hpos := Finset.card_pos.mpr ⟨w, hmem⟩
          have hz := hx_ext_zero x hx
          omega
        have hny : ¬ G.Adj y w := fun h => by
          have hmem : w ∈ (used \ X).filter (G.Adj y) := Finset.mem_filter.mpr ⟨hw_sdiff, h⟩
          have hpos := Finset.card_pos.mpr ⟨w, hmem⟩
          have hz := hx_ext_zero y hy
          omega
        exact ⟨fun h => absurd h hnx, fun h => absurd h hny⟩
      · have hwF : w ∈ F := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwU⟩
        have hxw : x ≠ w := fun h => hwX (h ▸ hx)
        have hyw : y ≠ w := fun h => hwX (h ▸ hy)
        rw [adj_iff_not_rev_tourn hG hxw, adj_iff_not_rev_tourn hG hyw]
        have hmem_x : G.Adj w x ↔ w ∈ U_S := by
          rw [← hx_Fin_eq x hx, Finset.mem_filter]; exact ⟨fun h => ⟨hwF, h⟩, fun h => h.2⟩
        have hmem_y : G.Adj w y ↔ w ∈ U_S := by
          rw [← hx_Fin_eq y hy, Finset.mem_filter]; exact ⟨fun h => ⟨hwF, h⟩, fun h => h.2⟩
        rw [hmem_x, hmem_y]
    exact hNotBad hBad
  · by_cases hKp0 : Kplus = 0
    · obtain ⟨r0, hr0⟩ := hex_pos (fun q : Csub => km q.1) (by omega)
      exact pin_in_easy r0 hr0 (by omega)
    by_cases hKm0 : Kminus = 0
    · obtain ⟨r0, hr0⟩ := hex_pos (fun p : Csub => kp p.1) (by omega)
      exact pin_out_easy r0 hr0 (by omega)
    obtain ⟨r_out, hro⟩ := hex_pos (fun p : Csub => kp p.1) (by omega)
    obtain ⟨r_in, hri⟩ := hex_pos (fun q : Csub => km q.1) (by omega)
    by_cases hle : Kplus ≤ Kminus
    · exact pin_out_easy r_out hro (by omega)
    · exact pin_in_easy r_in hri (by omega)

end SumnerAlphaFour

theorem OMA.solution :
    OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 :=
  SumnerAlphaFour.solve_H1
