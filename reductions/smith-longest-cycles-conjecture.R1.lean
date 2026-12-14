import OMAStatements.S_smith_longest_cycles_conjecture
import Mathlib

-- Reduction smith-longest-cycles-conjecture.R1 of Smith's conjecture:
-- two longest cycles in a k-connected graph share at least k vertices
-- Credit: @minimumnz
--
-- Mathematical overview:
-- S. Smith conjectured (recorded by M. Groetschel 1984) that for every k >= 2,
-- any two longest cycles c, d of a k-connected simple graph G on Fin n share at
-- least k vertices.
--
-- In this reduction we prove unconditionally:
-- 1. Monotonicity of k-connectivity and the minimum-degree bound: for k >= 1,
--    every k-connected graph G on Fin n satisfies k <= G.degree w for all w.
-- 2. Exact cycle vertex count (c.support.toFinset).card = c.length (with
--    3 <= c.length and c.length = d.length for longest cycles) and the
--    circumference pigeonhole theorem settling all dense / Hamiltonian regimes
--    n + k <= 2 * c.length unconditionally.
-- 3. Complete unconditional proof of Smith's conjecture for k = 2:
--    - When |C \cap D| = 1 (say {z}), 2-connectivity yields a shortest path in
--      G - {z} between C \ {z} and D \ {z}; splicing it with the longer arcs of
--      c and d produces a simple cycle of length >= L + 1 > L.
--    - When C \cap D = \emptyset, an inductive 2-connected Menger augmentation
--      along the suffix of a shortest C-D path produces two vertex-disjoint
--      C-D bridges; splicing them with the longer arcs of c and d produces a
--      simple cycle of length >= L + 2 > L.
-- 4. Clean split of the remaining sparse regime 2 * c.length < n + k into:
--    - H1: 3 <= k <= 8 (proved in the literature: Groetschel 1984 for k <= 5,
--      Stewart-Thompson and Chen-Faudree-Gould 1998 for k <= 7, and k = 8 in
--      arXiv:2611.07145).
--    - H2: 9 <= k, 2 * c.length < n + k (the open core of Smith's conjecture).

namespace OMA.R_smith_longest_cycles_conjecture_R1

open Classical

def H1 : Prop :=
  ∀ (n k : ℕ), 3 ≤ k → k ≤ 8 → ∀ (G : SimpleGraph (Fin n)),
    OMA.S_smith_longest_cycles_conjecture.IsKConnected G k →
    (∀ w : Fin n, k ≤ G.degree w) →
    ∀ (u v : Fin n) (c : G.Walk u u) (d : G.Walk v v),
      OMA.S_smith_longest_cycles_conjecture.IsLongestCycle G c →
      OMA.S_smith_longest_cycles_conjecture.IsLongestCycle G d →
      3 ≤ c.length → c.length = d.length → 2 * c.length < n + k →
      k ≤ (c.support.toFinset ∩ d.support.toFinset).card

def H2 : Prop :=
  ∀ (n k : ℕ), 9 ≤ k → ∀ (G : SimpleGraph (Fin n)),
    OMA.S_smith_longest_cycles_conjecture.IsKConnected G k →
    (∀ w : Fin n, k ≤ G.degree w) →
    ∀ (u v : Fin n) (c : G.Walk u u) (d : G.Walk v v),
      OMA.S_smith_longest_cycles_conjecture.IsLongestCycle G c →
      OMA.S_smith_longest_cycles_conjecture.IsLongestCycle G d →
      3 ≤ c.length → c.length = d.length → 2 * c.length < n + k →
      k ≤ (c.support.toFinset ∩ d.support.toFinset).card

-- Part 1: Monotonicity of IsKConnected and minimum degree >= k

lemma isKConnected_mono {n k k' : ℕ} {G : SimpleGraph (Fin n)} (hle : k' ≤ k)
    (hconn : OMA.S_smith_longest_cycles_conjecture.IsKConnected G k) :
    OMA.S_smith_longest_cycles_conjecture.IsKConnected G k' :=
  ⟨lt_of_le_of_lt hle hconn.1, fun S hS => hconn.2 S (lt_of_lt_of_le hS hle)⟩

lemma degree_ge_of_isKConnected {n k : ℕ} {G : SimpleGraph (Fin n)}
    (hconn : OMA.S_smith_longest_cycles_conjecture.IsKConnected G k) :
    ∀ v : Fin n, k ≤ G.degree v := by
  intro v
  by_contra hlt
  let S : Finset (Fin n) := G.neighborFinset v
  have hScard : S.card < k := lt_of_not_ge hlt
  have hind : (G.induce ((S : Set (Fin n))ᶜ)).Connected := hconn.2 S hScard
  have hvS : v ∉ (S : Set (Fin n)) := by
    change v ∉ G.neighborFinset v
    rw [G.mem_neighborFinset]
    exact fun h => G.ne_of_adj h rfl
  have hex_w : ∃ w : Fin n, w ∉ insert v S := by
    by_contra hall
    have huniv : (Finset.univ : Finset (Fin n)) ⊆ insert v S :=
      fun w _ => by_contra (fun hnw => hall ⟨w, hnw⟩)
    have hc1 := Finset.card_le_card huniv
    rw [Finset.card_univ, Fintype.card_fin] at hc1
    have hc2 := Finset.card_insert_le v S
    have hkn := hconn.1
    omega
  obtain ⟨w, hw_not⟩ := hex_w
  rw [Finset.mem_insert, not_or] at hw_not
  rcases hw_not with ⟨hw_ne, hwS⟩
  have hwSc : w ∈ ((S : Set (Fin n))ᶜ) := hwS
  have hvSc : v ∈ ((S : Set (Fin n))ᶜ) := hvS
  obtain ⟨p⟩ := hind ⟨v, hvSc⟩ ⟨w, hwSc⟩
  cases p with
  | nil => exact hw_ne rfl
  | @cons _ z _ hadj _ =>
    have hadjG : G.Adj v z.1 := hadj
    have hzS : z.1 ∈ S := (G.mem_neighborFinset v z.1).mpr hadjG
    exact z.2 hzS

-- Part 2: Cycle support cardinality and circumference pigeonhole theorem

lemma walk_support_cons_tail {V : Type} {G : SimpleGraph V} {a b : V} (p : G.Walk a b) :
    p.support = a :: p.support.tail := by
  cases p <;> rfl

lemma end_mem_tail_support_of_pos {V : Type} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (hp : 1 ≤ p.length) : b ∈ p.support.tail := by
  induction p with
  | nil => simp at hp
  | @cons u v w _ q ih =>
    cases q with
    | nil => simp
    | @cons _ z _ hvz r =>
      have hq_pos : 1 ≤ (SimpleGraph.Walk.cons hvz r).length := Nat.succ_pos _
      have hm := ih hq_pos
      simp only [SimpleGraph.Walk.support_cons, List.tail_cons] at hm ⊢
      exact List.mem_cons_of_mem _ hm

lemma cycle_support_toFinset_eq_tail {n : ℕ} {G : SimpleGraph (Fin n)} {u : Fin n}
    {c : G.Walk u u} (hc : c.IsCycle) :
    c.support.toFinset = c.support.tail.toFinset := by
  have h3 : 3 ≤ c.length := hc.three_le_length
  have hu_mem : u ∈ c.support.tail := end_mem_tail_support_of_pos c (by omega)
  conv_lhs => rw [walk_support_cons_tail c]
  rw [List.toFinset_cons, Finset.insert_eq_of_mem (List.mem_toFinset.mpr hu_mem)]

lemma cycle_card_support {n : ℕ} {G : SimpleGraph (Fin n)} {u : Fin n}
    {c : G.Walk u u} (hc : c.IsCycle) :
    c.support.toFinset.card = c.length := by
  rw [cycle_support_toFinset_eq_tail hc, List.toFinset_card_of_nodup hc.support_nodup]
  have hlen := c.length_support
  rw [walk_support_cons_tail c, List.length_cons] at hlen
  omega

lemma longest_cycle_eq_length {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}
    {c : G.Walk u u} {d : G.Walk v v}
    (hc : OMA.S_smith_longest_cycles_conjecture.IsLongestCycle G c)
    (hd : OMA.S_smith_longest_cycles_conjecture.IsLongestCycle G d) :
    c.length = d.length :=
  le_antisymm (hd.2 u c hc.1) (hc.2 v d hd.1)

lemma pigeonhole_of_large_longest_cycle {n k : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}
    {c : G.Walk u u} {d : G.Walk v v}
    (hc : OMA.S_smith_longest_cycles_conjecture.IsLongestCycle G c)
    (hd : OMA.S_smith_longest_cycles_conjecture.IsLongestCycle G d)
    (hlarge : n + k ≤ 2 * c.length) :
    k ≤ (c.support.toFinset ∩ d.support.toFinset).card := by
  have hlen_eq : c.length = d.length := longest_cycle_eq_length hc hd
  have hcardC : c.support.toFinset.card = c.length := cycle_card_support hc.1
  have hcardD : d.support.toFinset.card = c.length := by
    rw [cycle_card_support hd.1, hlen_eq]
  have hunion : (c.support.toFinset ∪ d.support.toFinset).card ≤ n := by
    have h1 := Finset.card_le_univ (c.support.toFinset ∪ d.support.toFinset)
    rwa [Fintype.card_fin] at h1
  have hiu := Finset.card_union_add_card_inter c.support.toFinset d.support.toFinset
  omega

-- Part 3: Walk splitting, longer cycle arcs, and 3-path / 4-path cycle splicing

lemma walk_pos_of_ne {V : Type} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (hab : a ≠ b) : 1 ≤ p.length := by
  cases p with
  | nil => exact False.elim (hab rfl)
  | cons _ _ => exact Nat.succ_pos _

lemma walk_unsnoc_of_pos {V : Type} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (hp : 1 ≤ p.length) :
    ∃ (y : V) (p' : G.Walk a y) (h : G.Adj y b), p = p'.concat h := by
  induction p with
  | nil => simp at hp
  | @cons u v w huv q ih =>
    cases q with
    | nil => exact ⟨u, SimpleGraph.Walk.nil, huv, rfl⟩
    | @cons _ z _ hvz r =>
      obtain ⟨y, q', hy, hq⟩ := ih (Nat.succ_pos _)
      exact ⟨y, SimpleGraph.Walk.cons huv q', hy, by rw [hq]; rfl⟩

lemma isPath_append_of_inter_eq {V : Type} {G : SimpleGraph V} {a b c : V}
    {p : G.Walk a b} {q : G.Walk b c} (hp : p.IsPath) (hq : q.IsPath)
    (hinter : ∀ w, w ∈ p.support → w ∈ q.support → w = b) :
    (p.append q).IsPath := by
  rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append]
  have hq_nodup : (b :: q.support.tail).Nodup := by
    rw [← walk_support_cons_tail q]
    exact hq.support_nodup
  rcases List.nodup_cons.mp hq_nodup with ⟨hb_not_tail, hq_tail_nodup⟩
  refine List.nodup_append.mpr ⟨hp.support_nodup, hq_tail_nodup, ?_⟩
  intro w hwp w' hw'q heq
  subst heq
  have hwq : w ∈ q.support := by
    rw [walk_support_cons_tail q]
    exact List.mem_cons_of_mem b hw'q
  have hwb : w = b := hinter w hwp hwq
  subst hwb
  exact hb_not_tail hw'q

lemma isPath_concat_of_notMem {V : Type} {G : SimpleGraph V} {a b c : V}
    {p : G.Walk a b} (hp : p.IsPath) (hadj : G.Adj b c) (hc : c ∉ p.support) :
    (p.concat hadj).IsPath := by
  rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_concat]
  refine List.nodup_append.mpr ⟨hp.support_nodup, List.nodup_singleton c, ?_⟩
  intro w hwp w' hw' heq
  rw [List.mem_singleton] at hw'
  subst hw'
  subst heq
  exact hc hwp

lemma cycle_longer_arc {n : ℕ} {G : SimpleGraph (Fin n)} {u x y : Fin n}
    {c : G.Walk u u} (hc : c.IsCycle) (hx : x ∈ c.support) (hy : y ∈ c.support) (hxy : x ≠ y) :
    ∃ a : G.Walk x y, a.IsPath ∧ c.length ≤ 2 * a.length ∧
      ∀ w ∈ a.support, w ∈ c.support := by
  let c' : G.Walk x x := c.rotate x hx
  have hc' : c'.IsCycle := hc.rotate hx
  have hlen' : c'.length = c.length := SimpleGraph.Walk.length_rotate c x hx
  have hfin_eq : c'.support.toFinset = c.support.toFinset := by
    rw [cycle_support_toFinset_eq_tail hc', cycle_support_toFinset_eq_tail hc]
    ext w
    simp only [List.mem_toFinset]
    exact (SimpleGraph.Walk.support_rotate c x hx).mem_iff
  have hmem_iff : ∀ w, w ∈ c'.support ↔ w ∈ c.support := by
    intro w
    rw [← List.mem_toFinset, ← List.mem_toFinset, hfin_eq]
  have hy' : y ∈ c'.support := (hmem_iff y).mpr hy
  let p₁ : G.Walk x y := c'.takeUntil y hy'
  let q₂ : G.Walk y x := c'.dropUntil y hy'
  have hspec : p₁.append q₂ = c' := c'.take_spec hy'
  have hlen_sum : p₁.length + q₂.length = c.length := by
    rw [← SimpleGraph.Walk.length_append, hspec, hlen']
  have hp₁_pos : 1 ≤ p₁.length := walk_pos_of_ne p₁ hxy
  have hq₂_pos : 1 ≤ q₂.length := walk_pos_of_ne q₂ hxy.symm
  have htail_eq : c'.support.tail = p₁.support.tail ++ q₂.support.tail := by
    have hsup := congr_arg SimpleGraph.Walk.support hspec
    rw [SimpleGraph.Walk.support_append, walk_support_cons_tail p₁, List.cons_append,
      walk_support_cons_tail c'] at hsup
    exact List.cons.inj hsup |>.2.symm
  have htail_nodup : (p₁.support.tail ++ q₂.support.tail).Nodup := by
    rw [← htail_eq]
    exact hc'.support_nodup
  rcases List.nodup_append.mp htail_nodup with ⟨hp₁_tail_nd, hq₂_tail_nd, hdisj_tails⟩
  have hx_in_q₂ : x ∈ q₂.support.tail := end_mem_tail_support_of_pos q₂ hq₂_pos
  have hy_in_p₁ : y ∈ p₁.support.tail := end_mem_tail_support_of_pos p₁ hp₁_pos
  have hp₁_path : p₁.IsPath := by
    rw [SimpleGraph.Walk.isPath_def, walk_support_cons_tail p₁, List.nodup_cons]
    exact ⟨fun hx_p₁ => hdisj_tails x hx_p₁ x hx_in_q₂ rfl, hp₁_tail_nd⟩
  have hq₂_path : q₂.IsPath := by
    rw [SimpleGraph.Walk.isPath_def, walk_support_cons_tail q₂, List.nodup_cons]
    exact ⟨fun hy_q₂ => hdisj_tails y hy_in_p₁ y hy_q₂ rfl, hq₂_tail_nd⟩
  by_cases hhalf : c.length ≤ 2 * p₁.length
  · refine ⟨p₁, hp₁_path, hhalf, ?_⟩
    intro w hw
    exact (hmem_iff w).mp (SimpleGraph.Walk.support_takeUntil_subset_support c' hy' hw)
  · refine ⟨q₂.reverse, hq₂_path.reverse, ?_, ?_⟩
    · rw [SimpleGraph.Walk.length_reverse]
      omega
    · intro w hw
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hw
      exact (hmem_iff w).mp (SimpleGraph.Walk.support_dropUntil_subset_support c' hy' hw)

lemma disjoint_edges_of_inter_le_one {V : Type} {G : SimpleGraph V} {a b c d : V}
    (p : G.Walk a b) (q : G.Walk c d)
    (hinter : ∀ x y, x ∈ p.support → x ∈ q.support → y ∈ p.support → y ∈ q.support → x = y) :
    ∀ e₁ ∈ p.edges, ∀ e₂ ∈ q.edges, e₁ ≠ e₂ := by
  intro e₁ he₁ e₂ he₂ heq
  subst heq
  induction e₁ using Sym2.ind with
  | _ x y =>
  have hadj : G.Adj x y := p.adj_of_mem_edges he₁
  have hne : x ≠ y := G.ne_of_adj hadj
  exact hne (hinter x y
    (p.fst_mem_support_of_mem_edges he₁) (q.fst_mem_support_of_mem_edges he₂)
    (p.snd_mem_support_of_mem_edges he₁) (q.snd_mem_support_of_mem_edges he₂))

lemma mem_support_and_ne_start_of_mem_tail {V : Type} {G : SimpleGraph V} {a b : V}
    {p : G.Walk a b} (hp : p.IsPath) {w : V} (hw : w ∈ p.support.tail) :
    w ∈ p.support ∧ w ≠ a ∧ p.support.tail.Nodup := by
  have hnd : (a :: p.support.tail).Nodup := by
    rw [← walk_support_cons_tail p]
    exact hp.support_nodup
  rcases List.nodup_cons.mp hnd with ⟨ha_not, htail_nd⟩
  refine ⟨?_, ?_, htail_nd⟩
  · rw [walk_support_cons_tail p]
    exact List.mem_cons_of_mem a hw
  · rintro rfl
    exact ha_not hw

lemma splice_three_paths_isCycle {V : Type} {G : SimpleGraph V} {v₁ v₂ v₃ : V}
    {p₁ : G.Walk v₁ v₂} {p₂ : G.Walk v₂ v₃} {p₃ : G.Walk v₃ v₁}
    (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath) (hp₃ : p₃.IsPath)
    (h12_ne : v₁ ≠ v₂)
    (h12 : ∀ w, w ∈ p₁.support → w ∈ p₂.support → w = v₂)
    (h23 : ∀ w, w ∈ p₂.support → w ∈ p₃.support → w = v₃)
    (h13 : ∀ w, w ∈ p₁.support → w ∈ p₃.support → w = v₁) :
    ((p₁.append p₂).append p₃).IsCycle := by
  rw [SimpleGraph.Walk.isCycle_def]
  have hlen_pos : 1 ≤ ((p₁.append p₂).append p₃).length := by
    have hp₁_pos := walk_pos_of_ne p₁ h12_ne
    simp only [SimpleGraph.Walk.length_append]
    omega
  have hne_nil : (p₁.append p₂).append p₃ ≠ SimpleGraph.Walk.nil := by
    intro hnil
    rw [hnil] at hlen_pos
    simp at hlen_pos
  have htrail : ((p₁.append p₂).append p₃).IsTrail := by
    rw [SimpleGraph.Walk.isTrail_def, SimpleGraph.Walk.edges_append,
      SimpleGraph.Walk.edges_append]
    have he12 : (p₁.edges ++ p₂.edges).Nodup :=
      List.nodup_append.mpr ⟨SimpleGraph.Walk.isTrail_def _ |>.mp hp₁.isTrail,
        SimpleGraph.Walk.isTrail_def _ |>.mp hp₂.isTrail,
        disjoint_edges_of_inter_le_one p₁ p₂ (fun x y hx1 hx2 hy1 hy2 =>
          (h12 x hx1 hx2).trans (h12 y hy1 hy2).symm)⟩
    refine List.nodup_append.mpr ⟨he12, SimpleGraph.Walk.isTrail_def _ |>.mp hp₃.isTrail, ?_⟩
    intro e₁ he₁ e₂ he₂
    rcases List.mem_append.mp he₁ with he₁_1 | he₁_2
    · exact disjoint_edges_of_inter_le_one p₁ p₃
        (fun x y hx1 hx3 hy1 hy3 => (h13 x hx1 hx3).trans (h13 y hy1 hy3).symm) e₁ he₁_1 e₂ he₂
    · exact disjoint_edges_of_inter_le_one p₂ p₃
        (fun x y hx2 hx3 hy2 hy3 => (h23 x hx2 hx3).trans (h23 y hy2 hy3).symm) e₁ he₁_2 e₂ he₂
  refine ⟨htrail, hne_nil, ?_⟩
  have hsup : ((p₁.append p₂).append p₃).support.tail =
      (p₁.support.tail ++ p₂.support.tail) ++ p₃.support.tail := by
    have hs : ((p₁.append p₂).append p₃).support =
        v₁ :: ((p₁.support.tail ++ p₂.support.tail) ++ p₃.support.tail) := by
      conv_lhs =>
        rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_append,
          walk_support_cons_tail p₁]
      rfl
    rw [walk_support_cons_tail ((p₁.append p₂).append p₃)] at hs
    exact (List.cons.inj hs).2
  rw [hsup]
  have hnd₁ : p₁.support.tail.Nodup := (List.nodup_cons.mp (by
    rw [← walk_support_cons_tail p₁]; exact hp₁.support_nodup)).2
  have hnd₂ : p₂.support.tail.Nodup := (List.nodup_cons.mp (by
    rw [← walk_support_cons_tail p₂]; exact hp₂.support_nodup)).2
  have hnd₃ : p₃.support.tail.Nodup := (List.nodup_cons.mp (by
    rw [← walk_support_cons_tail p₃]; exact hp₃.support_nodup)).2
  have hnd12 : (p₁.support.tail ++ p₂.support.tail).Nodup := by
    refine List.nodup_append.mpr ⟨hnd₁, hnd₂, ?_⟩
    intro w hw1 w' hw2 heq
    subst heq
    have hm1 := mem_support_and_ne_start_of_mem_tail hp₁ hw1
    have hm2 := mem_support_and_ne_start_of_mem_tail hp₂ hw2
    exact hm2.2.1 (h12 w hm1.1 hm2.1)
  refine List.nodup_append.mpr ⟨hnd12, hnd₃, ?_⟩
  intro w hw12 w' hw3 heq
  subst heq
  have hm3 := mem_support_and_ne_start_of_mem_tail hp₃ hw3
  rcases List.mem_append.mp hw12 with hw1 | hw2
  · have hm1 := mem_support_and_ne_start_of_mem_tail hp₁ hw1
    exact hm1.2.1 (h13 w hm1.1 hm3.1)
  · have hm2 := mem_support_and_ne_start_of_mem_tail hp₂ hw2
    exact hm3.2.1 (h23 w hm2.1 hm3.1)

lemma splice_four_paths_isCycle {V : Type} {G : SimpleGraph V} {v₁ v₂ v₃ v₄ : V}
    {p₁ : G.Walk v₁ v₂} {p₂ : G.Walk v₂ v₃} {p₃ : G.Walk v₃ v₄} {p₄ : G.Walk v₄ v₁}
    (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath) (hp₃ : p₃.IsPath) (hp₄ : p₄.IsPath)
    (h12 : ∀ w, w ∈ p₁.support → w ∈ p₂.support → w = v₂)
    (h23 : ∀ w, w ∈ p₂.support → w ∈ p₃.support → w = v₃)
    (h34 : ∀ w, w ∈ p₃.support → w ∈ p₄.support → w = v₄)
    (h41 : ∀ w, w ∈ p₄.support → w ∈ p₁.support → w = v₁)
    (h13 : ∀ w, w ∈ p₁.support → w ∉ p₃.support)
    (h24 : ∀ w, w ∈ p₂.support → w ∉ p₄.support) :
    (((p₁.append p₂).append p₃).append p₄).IsCycle := by
  have hp12 : (p₁.append p₂).IsPath := isPath_append_of_inter_eq hp₁ hp₂ h12
  have h12_3 : ∀ w, w ∈ (p₁.append p₂).support → w ∈ p₃.support → w = v₃ := by
    intro w hw12 hw3
    rw [SimpleGraph.Walk.support_append] at hw12
    rcases List.mem_append.mp hw12 with hw1 | hw2
    · exact False.elim (h13 w hw1 hw3)
    · exact h23 w (mem_support_and_ne_start_of_mem_tail hp₂ hw2).1 hw3
  have h12_4 : ∀ w, w ∈ (p₁.append p₂).support → w ∈ p₄.support → w = v₁ := by
    intro w hw12 hw4
    rw [SimpleGraph.Walk.support_append] at hw12
    rcases List.mem_append.mp hw12 with hw1 | hw2
    · exact h41 w hw4 hw1
    · exact False.elim (h24 w (mem_support_and_ne_start_of_mem_tail hp₂ hw2).1 hw4)
  have h13_ne : v₁ ≠ v₃ := by
    intro heq
    subst heq
    have hv1 : v₁ ∈ p₁.support := SimpleGraph.Walk.start_mem_support p₁
    have hv3 : v₁ ∈ p₃.support := SimpleGraph.Walk.start_mem_support p₃
    exact h13 v₁ hv1 hv3
  exact splice_three_paths_isCycle hp12 hp₃ hp₄ h13_ne h12_3 h34 h12_4

-- Part 4: Shortest avoiding set-to-set bridges and 2-connected Menger augmentation

lemma exists_walk_avoiding_finset {n k : ℕ} {G : SimpleGraph (Fin n)}
    (hconn : OMA.S_smith_longest_cycles_conjecture.IsKConnected G k)
    {S U T : Finset (Fin n)} (hScard : S.card < k)
    (hUne : U.Nonempty) (hTne : T.Nonempty)
    (hUS : Disjoint U S) (hTS : Disjoint T S) :
    ∃ m : ℕ, ∃ u ∈ U, ∃ t ∈ T, ∃ r : G.Walk u t,
      r.IsPath ∧ r.length = m ∧ ∀ w ∈ r.support, w ∉ S := by
  obtain ⟨u₀, hu₀⟩ := hUne
  obtain ⟨t₀, ht₀⟩ := hTne
  have hu₀S : u₀ ∉ (S : Set (Fin n)) := Finset.disjoint_left.mp hUS hu₀
  have ht₀S : t₀ ∉ (S : Set (Fin n)) := Finset.disjoint_left.mp hTS ht₀
  obtain ⟨p_ind⟩ := hconn.2 S hScard ⟨u₀, hu₀S⟩ ⟨t₀, ht₀S⟩
  have hlift : ∀ {a b : ↑((S : Set (Fin n))ᶜ)}
      (_ : (G.induce ((S : Set (Fin n))ᶜ)).Walk a b),
      ∃ q : G.Walk a.1 b.1, ∀ w ∈ q.support, w ∉ S := by
    intro a b q
    induction q with
    | @nil x =>
      refine ⟨SimpleGraph.Walk.nil, ?_⟩
      intro w hw
      rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
      rw [hw]
      exact x.2
    | @cons x y _ hxy _ ih =>
      obtain ⟨q', hq'⟩ := ih
      have hxy' : G.Adj x.1 y.1 := hxy
      refine ⟨SimpleGraph.Walk.cons hxy' q', ?_⟩
      intro w hw
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
      rcases hw with hwx | hw'
      · rw [hwx]
        exact x.2
      · exact hq' w hw'
  obtain ⟨p₀, hp₀_avoid⟩ := hlift p_ind
  let r₀ : G.Walk u₀ t₀ := (p₀.toPath : G.Walk u₀ t₀)
  refine ⟨r₀.length, u₀, hu₀, t₀, ht₀, r₀, p₀.toPath.2, rfl, ?_⟩
  intro w hw
  exact hp₀_avoid w (SimpleGraph.Walk.support_toPath_subset_support p₀ hw)

lemma shortest_walk_avoiding_finset {n k : ℕ} {G : SimpleGraph (Fin n)}
    (hconn : OMA.S_smith_longest_cycles_conjecture.IsKConnected G k)
    {S U T : Finset (Fin n)} (hScard : S.card < k)
    (hUne : U.Nonempty) (hTne : T.Nonempty) (hUT : Disjoint U T)
    (hUS : Disjoint U S) (hTS : Disjoint T S) :
    ∃ u ∈ U, ∃ t ∈ T, ∃ r : G.Walk u t,
      r.IsPath ∧ 1 ≤ r.length ∧ (∀ w ∈ r.support, w ∉ S) ∧
      (∀ w ∈ r.support, w ∈ U → w = u) ∧
      (∀ w ∈ r.support, w ∈ T → w = t) := by
  have hex := exists_walk_avoiding_finset hconn hScard hUne hTne hUS hTS
  let m₀ : ℕ := Nat.find hex
  obtain ⟨u, huU, t, htT, r, hrPath, hrLen, hrAvoid⟩ := Nat.find_spec hex
  have hut_ne : u ≠ t := fun h => Finset.disjoint_left.mp hUT huU (h ▸ htT)
  refine ⟨u, huU, t, htT, r, hrPath, walk_pos_of_ne r hut_ne, hrAvoid, ?_, ?_⟩
  · intro w hw hwu
    by_contra hne
    let r' : G.Walk w t := r.dropUntil w hw
    have hr'_lt : r'.length < m₀ := by
      have hsp := congr_arg SimpleGraph.Walk.length (r.take_spec hw)
      rw [SimpleGraph.Walk.length_append, hrLen] at hsp
      have hpos : 1 ≤ (r.takeUntil w hw).length :=
        walk_pos_of_ne (r.takeUntil w hw) (Ne.symm hne)
      dsimp [r', m₀] at hsp ⊢
      omega
    exact Nat.find_min hex hr'_lt ⟨w, hwu, t, htT, r', hrPath.dropUntil hw, rfl,
      fun z hz => hrAvoid z (SimpleGraph.Walk.support_dropUntil_subset_support r hw hz)⟩
  · intro w hw hwt
    by_contra hne
    let r' : G.Walk u w := r.takeUntil w hw
    have hr'_lt : r'.length < m₀ := by
      have hsp := congr_arg SimpleGraph.Walk.length (r.take_spec hw)
      rw [SimpleGraph.Walk.length_append, hrLen] at hsp
      have hpos : 1 ≤ (r.dropUntil w hw).length :=
        walk_pos_of_ne (r.dropUntil w hw) hne
      dsimp [r', m₀] at hsp ⊢
      omega
    exact Nat.find_min hex hr'_lt ⟨u, huU, w, hwt, r', hrPath.takeUntil hw, rfl,
      fun z hz => hrAvoid z (SimpleGraph.Walk.support_takeUntil_subset_support r hw hz)⟩

lemma menger_two_step {n : ℕ} {G : SimpleGraph (Fin n)}
    (hconn : OMA.S_smith_longest_cycles_conjecture.IsKConnected G 2)
    {C D : Finset (Fin n)} (hCD : Disjoint C D) (hD2 : 2 ≤ D.card) :
    ∀ (m : ℕ) {x d₀ c₁ c₂ y : Fin n} (sfx : G.Walk x d₀)
      (q₁ : G.Walk c₁ y) (q₂ : G.Walk c₂ x),
      sfx.length = m →
      sfx.IsPath → d₀ ∈ D →
      (∀ w ∈ sfx.support, w ∉ C) →
      (∀ w ∈ sfx.support, w ∈ D → w = d₀) →
      c₁ ∈ C → c₂ ∈ C → G.Adj y x →
      q₁.IsPath → q₂.IsPath →
      (∀ w, w ∈ q₁.support → w ∉ q₂.support) →
      (∀ w ∈ q₁.support, w ∈ C → w = c₁) →
      (∀ w ∈ q₁.support, w ∉ D) →
      (∀ w ∈ q₁.support, w ∉ sfx.support) →
      (∀ w ∈ q₂.support, w ∈ C → w = c₂) →
      (∀ w ∈ q₂.support, w ∈ D → w = x) →
      (∀ w ∈ q₂.support, w ∈ sfx.support → w = x) →
      ∃ (ca da cb db : Fin n) (P : G.Walk ca da) (Q : G.Walk cb db),
        ca ∈ C ∧ da ∈ D ∧ cb ∈ C ∧ db ∈ D ∧
        P.IsPath ∧ Q.IsPath ∧
        (∀ w, w ∈ P.support → w ∉ Q.support) ∧
        (∀ w ∈ P.support, w ∈ C → w = ca) ∧
        (∀ w ∈ P.support, w ∈ D → w = da) ∧
        (∀ w ∈ Q.support, w ∈ C → w = cb) ∧
        (∀ w ∈ Q.support, w ∈ D → w = db) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
  intro x d₀ c₁ c₂ y sfx q₁ q₂ hm hsfx_path hd₀ hsfx_notC hsfx_D
    hc₁ hc₂ hadj_yx hq₁_path hq₂_path hq_disj
    hq₁_C hq₁_notD hq₁_notSfx hq₂_C hq₂_D hq₂_Sfx
  let U : Finset (Fin n) := (q₁.support.toFinset ∪ q₂.support.toFinset ∪ C).erase x
  let T : Finset (Fin n) := (D ∪ sfx.support.toFinset).erase x
  have hy_ne_x : y ≠ x := G.ne_of_adj hadj_yx
  have hUne : U.Nonempty := by
    refine ⟨y, Finset.mem_erase.mpr ⟨hy_ne_x, ?_⟩⟩
    simp only [Finset.mem_union, List.mem_toFinset]
    exact Or.inl (Or.inl q₁.end_mem_support)
  have hTne : T.Nonempty := by
    have hcard_er : 1 ≤ (D.erase x).card := by
      have hc := Finset.card_erase_le (s := D) (a := x)
      by_cases hxD : x ∈ D
      · rw [Finset.card_erase_of_mem hxD]; omega
      · rw [Finset.erase_eq_of_notMem hxD]; omega
    obtain ⟨d', hd'⟩ := Finset.card_pos.mp hcard_er
    rw [Finset.mem_erase] at hd'
    exact ⟨d', Finset.mem_erase.mpr ⟨hd'.1, Finset.mem_union_left _ hd'.2⟩⟩
  have hUT : Disjoint U T := by
    rw [Finset.disjoint_left]
    intro w hwU hwT
    rcases Finset.mem_erase.mp hwU with ⟨hw_ne_x, hwU'⟩
    rcases Finset.mem_erase.mp hwT with ⟨_, hwT'⟩
    simp only [Finset.mem_union, List.mem_toFinset] at hwU' hwT'
    rcases hwU' with (hw_q₁ | hw_q₂) | hw_C
    · rcases hwT' with hw_D | hw_sfx
      · exact hq₁_notD w hw_q₁ hw_D
      · exact hq₁_notSfx w hw_q₁ hw_sfx
    · rcases hwT' with hw_D | hw_sfx
      · exact hw_ne_x (hq₂_D w hw_q₂ hw_D)
      · exact hw_ne_x (hq₂_Sfx w hw_q₂ hw_sfx)
    · rcases hwT' with hw_D | hw_sfx
      · exact Finset.disjoint_left.mp hCD hw_C hw_D
      · exact hsfx_notC w hw_sfx hw_C
  have hUS : Disjoint U {x} := Finset.disjoint_singleton_right.mpr (Finset.notMem_erase x _)
  have hTS : Disjoint T {x} := Finset.disjoint_singleton_right.mpr (Finset.notMem_erase x _)
  have hScard : ({x} : Finset (Fin n)).card < 2 := by simp
  obtain ⟨u, huU, t, htT, r, hrPath, _, hrAvoid, hrOnlyU, hrOnlyT⟩ :=
    shortest_walk_avoiding_finset hconn hScard hUne hTne hUT hUS hTS
  have hr_not_x : ∀ w ∈ r.support, w ≠ x := fun w hw hwx =>
    hrAvoid w hw (Finset.mem_singleton.mpr hwx)
  have ht_ne_x : t ≠ x := (Finset.mem_erase.mp htT).1
  -- Build intermediate disjoint paths A : G.Walk ca x and B : G.Walk cb t
  have hAB : ∃ (ca cb : Fin n) (A : G.Walk ca x) (B : G.Walk cb t),
      ca ∈ C ∧ cb ∈ C ∧ A.IsPath ∧ B.IsPath ∧
      (∀ w, w ∈ A.support → w ∉ B.support) ∧
      (∀ w ∈ A.support, w ∈ C → w = ca) ∧
      (∀ w ∈ A.support, w ∈ D → w = x) ∧
      (∀ w ∈ A.support, w ∈ sfx.support → w = x) ∧
      (∀ w ∈ B.support, w ∈ C → w = cb) ∧
      (∀ w ∈ B.support, w ∈ D → w = t) ∧
      (∀ w ∈ B.support, w ∈ sfx.support → w = t) := by
    by_cases hu1 : u ∈ q₁.support
    · let pre : G.Walk c₁ u := q₁.takeUntil u hu1
      have hpre_sub : ∀ w ∈ pre.support, w ∈ q₁.support :=
        SimpleGraph.Walk.support_takeUntil_subset_support q₁ hu1
      have hpre_r_inter : ∀ w, w ∈ pre.support → w ∈ r.support → w = u := by
        intro w hwp hwr
        have hwU : w ∈ U := Finset.mem_erase.mpr ⟨hr_not_x w hwr,
          Finset.mem_union_left _ (Finset.mem_union_left _ (List.mem_toFinset.mpr (hpre_sub w hwp)))⟩
        exact hrOnlyU w hwr hwU
      let B : G.Walk c₁ t := pre.append r
      have hB_path : B.IsPath := isPath_append_of_inter_eq (hq₁_path.takeUntil hu1) hrPath hpre_r_inter
      refine ⟨c₂, c₁, q₂, B, hc₂, hc₁, hq₂_path, hB_path, ?_, hq₂_C, hq₂_D, hq₂_Sfx, ?_, ?_, ?_⟩
      · intro w hwA hwB
        rw [SimpleGraph.Walk.support_append] at hwB
        rcases List.mem_append.mp hwB with hwp | hwr_tail
        · exact hq_disj w (hpre_sub w hwp) hwA
        · rcases mem_support_and_ne_start_of_mem_tail hrPath hwr_tail with ⟨hwr, hwu, _⟩
          have hwU : w ∈ U := Finset.mem_erase.mpr ⟨hr_not_x w hwr,
            Finset.mem_union_left _ (Finset.mem_union_right _ (List.mem_toFinset.mpr hwA))⟩
          exact hwu (hrOnlyU w hwr hwU)
      · intro w hwB hwC
        rw [SimpleGraph.Walk.support_append] at hwB
        rcases List.mem_append.mp hwB with hwp | hwr_tail
        · exact hq₁_C w (hpre_sub w hwp) hwC
        · rcases mem_support_and_ne_start_of_mem_tail hrPath hwr_tail with ⟨hwr, hwu, _⟩
          have hwU : w ∈ U := Finset.mem_erase.mpr ⟨hr_not_x w hwr, Finset.mem_union_right _ hwC⟩
          exact False.elim (hwu (hrOnlyU w hwr hwU))
      · intro w hwB hwD
        rw [SimpleGraph.Walk.support_append] at hwB
        rcases List.mem_append.mp hwB with hwp | hwr_tail
        · exact False.elim (hq₁_notD w (hpre_sub w hwp) hwD)
        · rcases mem_support_and_ne_start_of_mem_tail hrPath hwr_tail with ⟨hwr, _, _⟩
          have hwT : w ∈ T := Finset.mem_erase.mpr ⟨hr_not_x w hwr, Finset.mem_union_left _ hwD⟩
          exact hrOnlyT w hwr hwT
      · intro w hwB hws
        rw [SimpleGraph.Walk.support_append] at hwB
        rcases List.mem_append.mp hwB with hwp | hwr_tail
        · exact False.elim (hq₁_notSfx w (hpre_sub w hwp) hws)
        · rcases mem_support_and_ne_start_of_mem_tail hrPath hwr_tail with ⟨hwr, _, _⟩
          have hwT : w ∈ T := Finset.mem_erase.mpr ⟨hr_not_x w hwr,
            Finset.mem_union_right _ (List.mem_toFinset.mpr hws)⟩
          exact hrOnlyT w hwr hwT
    · by_cases hu2 : u ∈ q₂.support
      · let A : G.Walk c₁ x := q₁.concat hadj_yx
        have hx_not_q₁ : x ∉ q₁.support := fun hx1 => hq_disj x hx1 q₂.end_mem_support
        have hA_path : A.IsPath := isPath_concat_of_notMem hq₁_path hadj_yx hx_not_q₁
        let pre : G.Walk c₂ u := q₂.takeUntil u hu2
        have hpre_sub : ∀ w ∈ pre.support, w ∈ q₂.support :=
          SimpleGraph.Walk.support_takeUntil_subset_support q₂ hu2
        have hu_ne_x : u ≠ x := (Finset.mem_erase.mp huU).1
        have hx_not_pre : x ∉ pre.support := by
          intro hx_pre
          have hsp := congr_arg SimpleGraph.Walk.support (q₂.take_spec hu2)
          rw [SimpleGraph.Walk.support_append] at hsp
          have hnd : (pre.support ++ (q₂.dropUntil u hu2).support.tail).Nodup := by
            dsimp [pre]
            rw [hsp]
            exact hq₂_path.support_nodup
          have hx_tail : x ∈ (q₂.dropUntil u hu2).support.tail :=
            end_mem_tail_support_of_pos (q₂.dropUntil u hu2)
              (walk_pos_of_ne (q₂.dropUntil u hu2) hu_ne_x)
          exact (List.nodup_append.mp hnd).2.2 x hx_pre x hx_tail rfl
        have hpre_r_inter : ∀ w, w ∈ pre.support → w ∈ r.support → w = u := by
          intro w hwp hwr
          have hwU : w ∈ U := Finset.mem_erase.mpr ⟨hr_not_x w hwr,
            Finset.mem_union_left _ (Finset.mem_union_right _ (List.mem_toFinset.mpr (hpre_sub w hwp)))⟩
          exact hrOnlyU w hwr hwU
        let B : G.Walk c₂ t := pre.append r
        have hB_path : B.IsPath := isPath_append_of_inter_eq (hq₂_path.takeUntil hu2) hrPath hpre_r_inter
        refine ⟨c₁, c₂, A, B, hc₁, hc₂, hA_path, hB_path, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro w hwA hwB
          rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hwA
          rw [SimpleGraph.Walk.support_append] at hwB
          rcases hwA with hw1 | hwx
          · rcases List.mem_append.mp hwB with hwp | hwr_tail
            · exact hq_disj w hw1 (hpre_sub w hwp)
            · rcases mem_support_and_ne_start_of_mem_tail hrPath hwr_tail with ⟨hwr, hwu, _⟩
              have hwU : w ∈ U := Finset.mem_erase.mpr ⟨hr_not_x w hwr,
                Finset.mem_union_left _ (Finset.mem_union_left _ (List.mem_toFinset.mpr hw1))⟩
              exact hwu (hrOnlyU w hwr hwU)
          · rcases List.mem_append.mp hwB with hwp | hwr_tail
            · exact hx_not_pre (hwx ▸ hwp)
            · rcases mem_support_and_ne_start_of_mem_tail hrPath hwr_tail with ⟨hwr, _, _⟩
              exact hr_not_x w hwr hwx
        · intro w hwA hwC
          rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hwA
          rcases hwA with hw1 | hwx
          · exact hq₁_C w hw1 hwC
          · exact False.elim (hsfx_notC x sfx.start_mem_support (hwx ▸ hwC))
        · intro w hwA hwD
          rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hwA
          rcases hwA with hw1 | rfl
          · exact False.elim (hq₁_notD w hw1 hwD)
          · rfl
        · intro w hwA hws
          rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hwA
          rcases hwA with hw1 | rfl
          · exact False.elim (hq₁_notSfx w hw1 hws)
          · rfl
        · intro w hwB hwC
          rw [SimpleGraph.Walk.support_append] at hwB
          rcases List.mem_append.mp hwB with hwp | hwr_tail
          · exact hq₂_C w (hpre_sub w hwp) hwC
          · rcases mem_support_and_ne_start_of_mem_tail hrPath hwr_tail with ⟨hwr, hwu, _⟩
            have hwU : w ∈ U := Finset.mem_erase.mpr ⟨hr_not_x w hwr, Finset.mem_union_right _ hwC⟩
            exact False.elim (hwu (hrOnlyU w hwr hwU))
        · intro w hwB hwD
          rw [SimpleGraph.Walk.support_append] at hwB
          rcases List.mem_append.mp hwB with hwp | hwr_tail
          · exact False.elim (hx_not_pre (hq₂_D w (hpre_sub w hwp) hwD ▸ hwp))
          · rcases mem_support_and_ne_start_of_mem_tail hrPath hwr_tail with ⟨hwr, _, _⟩
            have hwT : w ∈ T := Finset.mem_erase.mpr ⟨hr_not_x w hwr, Finset.mem_union_left _ hwD⟩
            exact hrOnlyT w hwr hwT
        · intro w hwB hws
          rw [SimpleGraph.Walk.support_append] at hwB
          rcases List.mem_append.mp hwB with hwp | hwr_tail
          · exact False.elim (hx_not_pre (hq₂_Sfx w (hpre_sub w hwp) hws ▸ hwp))
          · rcases mem_support_and_ne_start_of_mem_tail hrPath hwr_tail with ⟨hwr, _, _⟩
            have hwT : w ∈ T := Finset.mem_erase.mpr ⟨hr_not_x w hwr,
              Finset.mem_union_right _ (List.mem_toFinset.mpr hws)⟩
            exact hrOnlyT w hwr hwT
      · -- u is in C \ (q₁.support ∪ q₂.support ∪ {x})
        have huC : u ∈ C := by
          have huU' := (Finset.mem_erase.mp huU).2
          simp only [Finset.mem_union, List.mem_toFinset] at huU'
          rcases huU' with (h1 | h2) | h3
          · exact False.elim (hu1 h1)
          · exact False.elim (hu2 h2)
          · exact h3
        refine ⟨c₂, u, q₂, r, hc₂, huC, hq₂_path, hrPath, ?_, hq₂_C, hq₂_D, hq₂_Sfx, ?_, ?_, ?_⟩
        · intro w hwA hwr
          have hwU : w ∈ U := Finset.mem_erase.mpr ⟨hr_not_x w hwr,
            Finset.mem_union_left _ (Finset.mem_union_right _ (List.mem_toFinset.mpr hwA))⟩
          have hwu := hrOnlyU w hwr hwU
          exact hu2 (hwu ▸ hwA)
        · intro w hwr hwC
          have hwU : w ∈ U := Finset.mem_erase.mpr ⟨hr_not_x w hwr, Finset.mem_union_right _ hwC⟩
          exact hrOnlyU w hwr hwU
        · intro w hwr hwD
          have hwT : w ∈ T := Finset.mem_erase.mpr ⟨hr_not_x w hwr, Finset.mem_union_left _ hwD⟩
          exact hrOnlyT w hwr hwT
        · intro w hwr hws
          have hwT : w ∈ T := Finset.mem_erase.mpr ⟨hr_not_x w hwr,
            Finset.mem_union_right _ (List.mem_toFinset.mpr hws)⟩
          exact hrOnlyT w hwr hwT
  obtain ⟨ca, cb, A, B, hca, hcb, hA_path, hB_path, hAB_disj,
    hA_C, hA_D, hA_sfx, hB_C, hB_D, hB_sfx⟩ := hAB
  by_cases ht_sfx : t ∈ sfx.support
  · -- Advance strictly along sfx to t
    let seg : G.Walk x t := sfx.takeUntil t ht_sfx
    let sfx' : G.Walk t d₀ := sfx.dropUntil t ht_sfx
    have hspec : seg.append sfx' = sfx := sfx.take_spec ht_sfx
    have hseg_pos : 1 ≤ seg.length := walk_pos_of_ne seg ht_ne_x.symm
    have hsfx'_lt : sfx'.length < m := by
      have hlen := congr_arg SimpleGraph.Walk.length hspec
      rw [SimpleGraph.Walk.length_append, hm] at hlen
      omega
    obtain ⟨y', seg', hadj_y't, hseg_eq⟩ := walk_unsnoc_of_pos seg hseg_pos
    have hsup_split : sfx.support = seg'.support ++ sfx'.support := by
      have hsup := congr_arg SimpleGraph.Walk.support hspec
      rw [hseg_eq, SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_concat,
        List.append_assoc, List.singleton_append, ← walk_support_cons_tail sfx'] at hsup
      exact hsup.symm
    have hnd_split : (seg'.support ++ sfx'.support).Nodup := by
      rw [← hsup_split]
      exact hsfx_path.support_nodup
    rcases List.nodup_append.mp hnd_split with ⟨hseg'_nd, _, hseg'_sfx'_disj⟩
    have hseg'_sub : ∀ w ∈ seg'.support, w ∈ sfx.support := by
      intro w hw
      rw [hsup_split]
      exact List.mem_append_left _ hw
    have hsfx'_sub : ∀ w ∈ sfx'.support, w ∈ sfx.support :=
      SimpleGraph.Walk.support_dropUntil_subset_support sfx ht_sfx
    have hseg'_path : seg'.IsPath := SimpleGraph.Walk.isPath_def _ |>.mpr hseg'_nd
    have hA_seg'_inter : ∀ w, w ∈ A.support → w ∈ seg'.support → w = x :=
      fun w hwA hws => hA_sfx w hwA (hseg'_sub w hws)
    let q₁' : G.Walk ca y' := A.append seg'
    have hq₁'_path : q₁'.IsPath := isPath_append_of_inter_eq hA_path hseg'_path hA_seg'_inter
    have hd₀_in_sfx' : d₀ ∈ sfx'.support := sfx'.end_mem_support
    exact ih sfx'.length hsfx'_lt sfx' q₁' B rfl
      (hsfx_path.dropUntil ht_sfx) hd₀
      (fun w hw => hsfx_notC w (hsfx'_sub w hw))
      (fun w hw hwD => hsfx_D w (hsfx'_sub w hw) hwD)
      hca hcb hadj_y't hq₁'_path hB_path
      (by
        intro w hw1 hwB
        rw [SimpleGraph.Walk.support_append] at hw1
        rcases List.mem_append.mp hw1 with hwA | hw_tail
        · exact hAB_disj w hwA hwB
        · have hws : w ∈ seg'.support := (mem_support_and_ne_start_of_mem_tail hseg'_path hw_tail).1
          have hwt : w = t := hB_sfx w hwB (hseg'_sub w hws)
          exact hseg'_sfx'_disj w hws t sfx'.start_mem_support hwt)
      (by
        intro w hw1 hwC
        rw [SimpleGraph.Walk.support_append] at hw1
        rcases List.mem_append.mp hw1 with hwA | hw_tail
        · exact hA_C w hwA hwC
        · have hws := (mem_support_and_ne_start_of_mem_tail hseg'_path hw_tail).1
          exact False.elim (hsfx_notC w (hseg'_sub w hws) hwC))
      (by
        intro w hw1 hwD
        rw [SimpleGraph.Walk.support_append] at hw1
        rcases List.mem_append.mp hw1 with hwA | hw_tail
        · have hwx : w = x := hA_D w hwA hwD
          have hxd₀ : x = d₀ := hsfx_D x sfx.start_mem_support (hwx ▸ hwD)
          exact hseg'_sfx'_disj x seg'.start_mem_support d₀ hd₀_in_sfx' hxd₀
        · have hws := (mem_support_and_ne_start_of_mem_tail hseg'_path hw_tail).1
          have hwd₀ : w = d₀ := hsfx_D w (hseg'_sub w hws) hwD
          exact hseg'_sfx'_disj w hws d₀ hd₀_in_sfx' hwd₀)
      (by
        intro w hw1 hws'
        rw [SimpleGraph.Walk.support_append] at hw1
        rcases List.mem_append.mp hw1 with hwA | hw_tail
        · have hwx : w = x := hA_sfx w hwA (hsfx'_sub w hws')
          exact hseg'_sfx'_disj x seg'.start_mem_support w hws' hwx.symm
        · have hws := (mem_support_and_ne_start_of_mem_tail hseg'_path hw_tail).1
          exact hseg'_sfx'_disj w hws w hws' rfl)
      hB_C hB_D
      (fun w hwB hws' => hB_sfx w hwB (hsfx'_sub w hws'))
  · -- t is not in sfx.support, hence t ∈ D; extend A by sfx to complete two disjoint bridges!
    have htD : t ∈ D := by
      have htT' := (Finset.mem_erase.mp htT).2
      simp only [Finset.mem_union, List.mem_toFinset] at htT'
      rcases htT' with hD | hs
      · exact hD
      · exact False.elim (ht_sfx hs)
    let P : G.Walk ca d₀ := A.append sfx
    have hP_path : P.IsPath := isPath_append_of_inter_eq hA_path hsfx_path hA_sfx
    refine ⟨ca, d₀, cb, t, P, B, hca, hd₀, hcb, htD, hP_path, hB_path, ?_, ?_, ?_, hB_C, hB_D⟩
    · intro w hwP hwB
      rw [SimpleGraph.Walk.support_append] at hwP
      rcases List.mem_append.mp hwP with hwA | hws_tail
      · exact hAB_disj w hwA hwB
      · have hws := (mem_support_and_ne_start_of_mem_tail hsfx_path hws_tail).1
        have hwt : w = t := hB_sfx w hwB hws
        exact ht_sfx (hwt ▸ hws)
    · intro w hwP hwC
      rw [SimpleGraph.Walk.support_append] at hwP
      rcases List.mem_append.mp hwP with hwA | hws_tail
      · exact hA_C w hwA hwC
      · exact False.elim (hsfx_notC w (mem_support_and_ne_start_of_mem_tail hsfx_path hws_tail).1 hwC)
    · intro w hwP hwD
      rw [SimpleGraph.Walk.support_append] at hwP
      rcases List.mem_append.mp hwP with hwA | hws_tail
      · have hwx : w = x := hA_D w hwA hwD
        exact hwx.trans (hsfx_D x sfx.start_mem_support (hwx ▸ hwD))
      · exact hsfx_D w (mem_support_and_ne_start_of_mem_tail hsfx_path hws_tail).1 hwD

lemma two_disjoint_bridges {n : ℕ} {G : SimpleGraph (Fin n)}
    (hconn : OMA.S_smith_longest_cycles_conjecture.IsKConnected G 2)
    {C D : Finset (Fin n)} (hCD : Disjoint C D) (hC2 : 2 ≤ C.card) (hD2 : 2 ≤ D.card) :
    ∃ (ca da cb db : Fin n) (P : G.Walk ca da) (Q : G.Walk cb db),
      ca ∈ C ∧ da ∈ D ∧ cb ∈ C ∧ db ∈ D ∧
      P.IsPath ∧ Q.IsPath ∧
      (∀ w, w ∈ P.support → w ∉ Q.support) ∧
      (∀ w ∈ P.support, w ∈ C → w = ca) ∧
      (∀ w ∈ P.support, w ∈ D → w = da) ∧
      (∀ w ∈ Q.support, w ∈ C → w = cb) ∧
      (∀ w ∈ Q.support, w ∈ D → w = db) := by
  have hCne : C.Nonempty := Finset.card_pos.mp (by omega)
  have hDne : D.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨c₀, hc₀, d₀, hd₀, P₀, hP₀_path, _, _, hP₀_C, hP₀_D⟩ :=
    shortest_walk_avoiding_finset hconn (S := ∅) (by simp) hCne hDne hCD
      (Finset.disjoint_empty_right C) (Finset.disjoint_empty_right D)
  let U₀ : Finset (Fin n) := C.erase c₀
  let T₀ : Finset (Fin n) := (D ∪ P₀.support.toFinset).erase c₀
  have hU₀ne : U₀.Nonempty := by
    have hc : 1 ≤ U₀.card := by
      dsimp [U₀]
      rw [Finset.card_erase_of_mem hc₀]
      omega
    exact Finset.card_pos.mp hc
  have hT₀ne : T₀.Nonempty := by
    have hd₀_ne_c₀ : d₀ ≠ c₀ := fun h => Finset.disjoint_left.mp hCD hc₀ (h ▸ hd₀)
    exact ⟨d₀, Finset.mem_erase.mpr ⟨hd₀_ne_c₀, Finset.mem_union_left _ hd₀⟩⟩
  have hU₀T₀ : Disjoint U₀ T₀ := by
    rw [Finset.disjoint_left]
    intro w hwU hwT
    rcases Finset.mem_erase.mp hwU with ⟨hw_ne, hwC⟩
    rcases Finset.mem_erase.mp hwT with ⟨_, hwT'⟩
    simp only [Finset.mem_union, List.mem_toFinset] at hwT'
    rcases hwT' with hwD | hwP
    · exact Finset.disjoint_left.mp hCD hwC hwD
    · exact hw_ne (hP₀_C w hwP hwC)
  obtain ⟨u, huU, t, htT, r, hrPath, _, hrAvoid, hrOnlyU, hrOnlyT⟩ :=
    shortest_walk_avoiding_finset hconn (S := {c₀}) (by simp) hU₀ne hT₀ne hU₀T₀
      (Finset.disjoint_singleton_right.mpr (Finset.notMem_erase c₀ _))
      (Finset.disjoint_singleton_right.mpr (Finset.notMem_erase c₀ _))
  have huC : u ∈ C := (Finset.mem_erase.mp huU).2
  have hr_not_c₀ : ∀ w ∈ r.support, w ≠ c₀ := fun w hw hwc =>
    hrAvoid w hw (Finset.mem_singleton.mpr hwc)
  have hr_C : ∀ w ∈ r.support, w ∈ C → w = u := fun w hwr hwC =>
    hrOnlyU w hwr (Finset.mem_erase.mpr ⟨hr_not_c₀ w hwr, hwC⟩)
  have hr_D : ∀ w ∈ r.support, w ∈ D → w = t := fun w hwr hwD =>
    hrOnlyT w hwr (Finset.mem_erase.mpr ⟨hr_not_c₀ w hwr, Finset.mem_union_left _ hwD⟩)
  have hr_P₀ : ∀ w ∈ r.support, w ∈ P₀.support → w = t := fun w hwr hwP =>
    hrOnlyT w hwr (Finset.mem_erase.mpr ⟨hr_not_c₀ w hwr,
      Finset.mem_union_right _ (List.mem_toFinset.mpr hwP)⟩)
  by_cases htP : t ∈ P₀.support
  · have ht_ne_c₀ : t ≠ c₀ := (Finset.mem_erase.mp htT).1
    let seg : G.Walk c₀ t := P₀.takeUntil t htP
    let sfx : G.Walk t d₀ := P₀.dropUntil t htP
    have hspec : seg.append sfx = P₀ := P₀.take_spec htP
    have hseg_pos : 1 ≤ seg.length := walk_pos_of_ne seg ht_ne_c₀.symm
    obtain ⟨y, q₁, hadj_yt, hseg_eq⟩ := walk_unsnoc_of_pos seg hseg_pos
    have hsup_split : P₀.support = q₁.support ++ sfx.support := by
      have hsup := congr_arg SimpleGraph.Walk.support hspec
      rw [hseg_eq, SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_concat,
        List.append_assoc, List.singleton_append, ← walk_support_cons_tail sfx] at hsup
      exact hsup.symm
    have hnd_split : (q₁.support ++ sfx.support).Nodup := by
      rw [← hsup_split]
      exact hP₀_path.support_nodup
    rcases List.nodup_append.mp hnd_split with ⟨hq₁_nd, _, hq₁_sfx_disj⟩
    have hq₁_sub : ∀ w ∈ q₁.support, w ∈ P₀.support := by
      intro w hw
      rw [hsup_split]
      exact List.mem_append_left _ hw
    have hsfx_sub : ∀ w ∈ sfx.support, w ∈ P₀.support :=
      SimpleGraph.Walk.support_dropUntil_subset_support P₀ htP
    have hq₁_path : q₁.IsPath := SimpleGraph.Walk.isPath_def _ |>.mpr hq₁_nd
    exact menger_two_step hconn hCD hD2 sfx.length sfx q₁ r rfl
      (hP₀_path.dropUntil htP) hd₀
      (by
        intro w hws hwC
        have hwc₀ : w = c₀ := hP₀_C w (hsfx_sub w hws) hwC
        exact hq₁_sfx_disj c₀ q₁.start_mem_support w hws hwc₀.symm)
      (fun w hws hwD => hP₀_D w (hsfx_sub w hws) hwD)
      hc₀ huC hadj_yt hq₁_path hrPath
      (by
        intro w hw1 hwr
        have hwt : w = t := hr_P₀ w hwr (hq₁_sub w hw1)
        exact hq₁_sfx_disj w hw1 t sfx.start_mem_support hwt)
      (fun w hw1 hwC => hP₀_C w (hq₁_sub w hw1) hwC)
      (by
        intro w hw1 hwD
        have hwd₀ : w = d₀ := hP₀_D w (hq₁_sub w hw1) hwD
        exact hq₁_sfx_disj w hw1 d₀ sfx.end_mem_support hwd₀)
      (fun w hw1 hws => hq₁_sfx_disj w hw1 w hws rfl)
      hr_C hr_D
      (fun w hwr hws => hr_P₀ w hwr (hsfx_sub w hws))
  · have htD : t ∈ D := by
      have htT' := (Finset.mem_erase.mp htT).2
      simp only [Finset.mem_union, List.mem_toFinset] at htT'
      rcases htT' with hD | hP
      · exact hD
      · exact False.elim (htP hP)
    refine ⟨c₀, d₀, u, t, P₀, r, hc₀, hd₀, huC, htD, hP₀_path, hrPath, ?_,
      hP₀_C, hP₀_D, hr_C, hr_D⟩
    intro w hwP hwr
    have hwt : w = t := hr_P₀ w hwr hwP
    exact htP (hwt ▸ hwP)

-- Part 5: Complete unconditional resolution of the k = 2 case

lemma case_k_eq_two {n : ℕ} {G : SimpleGraph (Fin n)}
    (hconn : OMA.S_smith_longest_cycles_conjecture.IsKConnected G 2)
    {u v : Fin n} {c : G.Walk u u} {d : G.Walk v v}
    (hc : OMA.S_smith_longest_cycles_conjecture.IsLongestCycle G c)
    (hd : OMA.S_smith_longest_cycles_conjecture.IsLongestCycle G d) :
    2 ≤ (c.support.toFinset ∩ d.support.toFinset).card := by
  let C : Finset (Fin n) := c.support.toFinset
  let D : Finset (Fin n) := d.support.toFinset
  have hL_eq : c.length = d.length := longest_cycle_eq_length hc hd
  have hL3 : 3 ≤ c.length := hc.1.three_le_length
  have hcardC : C.card = c.length := cycle_card_support hc.1
  have hcardD : D.card = c.length := by
    dsimp [D]
    rw [cycle_card_support hd.1, hL_eq]
  by_contra hlt2
  change ¬ 2 ≤ (C ∩ D).card at hlt2
  have hcases : (C ∩ D).card = 0 ∨ (C ∩ D).card = 1 := by omega
  rcases hcases with h0 | h1
  · -- Subcase 1: C and D are disjoint
    have hCD : Disjoint C D := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h0)
    obtain ⟨c₁, d₁, c₂, d₂, P, Q, hc₁, hd₁, hc₂, hd₂,
      hP_path, hQ_path, hPQ_disj, hP_C, hP_D, hQ_C, hQ_D⟩ :=
      two_disjoint_bridges hconn hCD (by omega) (by omega)
    have hc₁_ne_c₂ : c₁ ≠ c₂ := fun h =>
      hPQ_disj c₁ P.start_mem_support (h.symm ▸ Q.start_mem_support)
    have hd₁_ne_d₂ : d₁ ≠ d₂ := fun h =>
      hPQ_disj d₁ P.end_mem_support (h.symm ▸ Q.end_mem_support)
    have hc₁_d₁ : c₁ ≠ d₁ := fun h => Finset.disjoint_left.mp hCD hc₁ (h ▸ hd₁)
    have hc₂_d₂ : c₂ ≠ d₂ := fun h => Finset.disjoint_left.mp hCD hc₂ (h ▸ hd₂)
    obtain ⟨aC, haC_path, haC_len, haC_sub⟩ :=
      cycle_longer_arc hc.1 (List.mem_toFinset.mp hc₂) (List.mem_toFinset.mp hc₁) hc₁_ne_c₂.symm
    obtain ⟨aD, haD_path, haD_len, haD_sub⟩ :=
      cycle_longer_arc hd.1 (List.mem_toFinset.mp hd₁) (List.mem_toFinset.mp hd₂) hd₁_ne_d₂
    let Qr : G.Walk d₂ c₂ := Q.reverse
    let γ : G.Walk c₂ c₂ := ((aC.append P).append aD).append Qr
    have hγ_cycle : γ.IsCycle := by
      refine splice_four_paths_isCycle haC_path hP_path haD_path hQ_path.reverse
        ?_ ?_ ?_ ?_ ?_ ?_
      · intro w hwa hwp
        exact hP_C w hwp (List.mem_toFinset.mpr (haC_sub w hwa))
      · intro w hwp hwd
        exact hP_D w hwp (List.mem_toFinset.mpr (haD_sub w hwd))
      · intro w hwd hwq
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hwq
        exact hQ_D w hwq (List.mem_toFinset.mpr (haD_sub w hwd))
      · intro w hwq hwa
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hwq
        exact hQ_C w hwq (List.mem_toFinset.mpr (haC_sub w hwa))
      · intro w hwa hwd
        exact Finset.disjoint_left.mp hCD
          (List.mem_toFinset.mpr (haC_sub w hwa))
          (List.mem_toFinset.mpr (haD_sub w hwd))
      · intro w hwp hwq
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hwq
        exact hPQ_disj w hwp hwq
    have hP_pos : 1 ≤ P.length := walk_pos_of_ne P hc₁_d₁
    have hQ_pos : 1 ≤ Qr.length := by
      rw [SimpleGraph.Walk.length_reverse]
      exact walk_pos_of_ne Q hc₂_d₂
    have hγ_le : γ.length ≤ c.length := hc.2 c₂ γ hγ_cycle
    have hγ_len : γ.length = aC.length + P.length + aD.length + Qr.length := by
      simp only [γ, SimpleGraph.Walk.length_append]
    omega
  · -- Subcase 2: C ∩ D = {z}
    obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp h1
    have hz_inter : z ∈ C ∩ D := by simp [hz_eq]
    rcases Finset.mem_inter.mp hz_inter with ⟨hzC, hzD⟩
    let U : Finset (Fin n) := C.erase z
    let T : Finset (Fin n) := D.erase z
    have hUne : U.Nonempty := by
      have hc1 : 1 ≤ U.card := by
        dsimp [U]; rw [Finset.card_erase_of_mem hzC]; omega
      exact Finset.card_pos.mp hc1
    have hTne : T.Nonempty := by
      have hd1 : 1 ≤ T.card := by
        dsimp [T]; rw [Finset.card_erase_of_mem hzD]; omega
      exact Finset.card_pos.mp hd1
    have hUT : Disjoint U T := by
      rw [Finset.disjoint_left]
      intro w hwU hwT
      rcases Finset.mem_erase.mp hwU with ⟨hw_ne, hwC⟩
      have hwD : w ∈ D := (Finset.mem_erase.mp hwT).2
      have hw_in : w ∈ C ∩ D := Finset.mem_inter.mpr ⟨hwC, hwD⟩
      rw [hz_eq, Finset.mem_singleton] at hw_in
      exact hw_ne hw_in
    obtain ⟨x, hxU, y, hyT, P, hP_path, hP_pos, hP_avoid, hP_U, hP_T⟩ :=
      shortest_walk_avoiding_finset hconn (S := {z}) (by simp) hUne hTne hUT
        (Finset.disjoint_singleton_right.mpr (Finset.notMem_erase z _))
        (Finset.disjoint_singleton_right.mpr (Finset.notMem_erase z _))
    rcases Finset.mem_erase.mp hxU with ⟨hx_ne_z, hxC⟩
    rcases Finset.mem_erase.mp hyT with ⟨hy_ne_z, hyD⟩
    have hxy_ne : x ≠ y := fun h => Finset.disjoint_left.mp hUT hxU (h ▸ hyT)
    have hP_not_z : ∀ w ∈ P.support, w ≠ z := fun w hw hwz =>
      hP_avoid w hw (Finset.mem_singleton.mpr hwz)
    obtain ⟨aC, haC_path, haC_len, haC_sub⟩ :=
      cycle_longer_arc hc.1 (List.mem_toFinset.mp hzC) (List.mem_toFinset.mp hxC) hx_ne_z.symm
    obtain ⟨aD, haD_path, haD_len, haD_sub⟩ :=
      cycle_longer_arc hd.1 (List.mem_toFinset.mp hyD) (List.mem_toFinset.mp hzD) hy_ne_z
    let γ : G.Walk z z := (aC.append P).append aD
    have hγ_cycle : γ.IsCycle := by
      refine splice_three_paths_isCycle haC_path hP_path haD_path hx_ne_z.symm ?_ ?_ ?_
      · intro w hwa hwp
        exact hP_U w hwp (Finset.mem_erase.mpr ⟨hP_not_z w hwp, List.mem_toFinset.mpr (haC_sub w hwa)⟩)
      · intro w hwp hwd
        exact hP_T w hwp (Finset.mem_erase.mpr ⟨hP_not_z w hwp, List.mem_toFinset.mpr (haD_sub w hwd)⟩)
      · intro w hwa hwd
        have hw_in : w ∈ C ∩ D := Finset.mem_inter.mpr
          ⟨List.mem_toFinset.mpr (haC_sub w hwa), List.mem_toFinset.mpr (haD_sub w hwd)⟩
        rwa [hz_eq, Finset.mem_singleton] at hw_in
    have hγ_le : γ.length ≤ c.length := hc.2 z γ hγ_cycle
    have hγ_len : γ.length = aC.length + P.length + aD.length := by
      simp only [γ, SimpleGraph.Walk.length_append]
    omega

-- Part 6: Assembling main from H1 and H2

theorem main : H1 → H2 → type_of% @OMA.S_smith_longest_cycles_conjecture.main := by
  intro h1 h2 n k hk2 G hconn u v c d hc hd
  by_cases hk_eq2 : k = 2
  · subst hk_eq2
    exact case_k_eq_two hconn hc hd
  · have hk3 : 3 ≤ k := by omega
    by_cases hlarge : n + k ≤ 2 * c.length
    · exact pigeonhole_of_large_longest_cycle hc hd hlarge
    · have hsmall : 2 * c.length < n + k := lt_of_not_ge hlarge
      have hdeg : ∀ w : Fin n, k ≤ G.degree w := degree_ge_of_isKConnected hconn
      have hlen3 : 3 ≤ c.length := hc.1.three_le_length
      have hlen_eq : c.length = d.length := longest_cycle_eq_length hc hd
      by_cases hk8 : k ≤ 8
      · exact h1 n k hk3 hk8 G hconn hdeg u v c d hc hd hlen3 hlen_eq hsmall
      · have hk9 : 9 ≤ k := by omega
        exact h2 n k hk9 G hconn hdeg u v c d hc hd hlen3 hlen_eq hsmall

end OMA.R_smith_longest_cycles_conjecture_R1
