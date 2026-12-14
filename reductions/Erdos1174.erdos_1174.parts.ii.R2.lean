import FormalConjectures.ErdosProblems.«1174»

/-!
# Erdős 1174(ii). A linear family of countable sets
Author: Ethan (@Ethant35)

A block means a countably infinite subset of the point set. Two blocks
meet in at most one point. Label the points separately in each block by
distinct natural numbers. The open question H2 asks whether some family
forces a single unordered pair of labels to occur on every pair from an
infinite set of points, while every pairwise covered set is countable.

One direction uses a fixed countable table which codes all edge colorings
of a countable set by labels on its points. The other uses a maximal
family of edge-disjoint infinite cliques. The unused edges cannot contain
any infinite clique, so they can be assigned a separate color.

In fact the selected pair of labels can be fixed before an arbitrary
further edge coloring. The selected edges use at most one pair per
block. For any partition of the points into at most continuum many
parts, even a single part still has the Ramsey property on these edges
(transversal_class). In particular any witness has size above continuum.
-/

namespace OMA.R_Erdos1174_erdos_1174_parts_ii_R2

open Cardinal SimpleGraph

/-- A universal decoding table for countable edge-colored graphs. -/
def H1 : Prop :=
  ∃ D : Sym2 ℕ → ℕ, ∀ (V : Type) (A : Set V), A.Countable →
    ∀ c : Sym2 V → ℕ, ∃ f : V → ℕ, Set.InjOn f A ∧
      ∀ x ∈ A, ∀ y ∈ A, x ≠ y → D s(f x, f y) = c s(x,y)

/-- In every local numbering, one fixed pair of positions covers all
pairs of some infinite set. The local numberings may have gaps. -/
def H2 : Prop :=
  ∃ (V I : Type) (B : I → Set V),
    (∀ i, (B i).Countable ∧ (B i).Infinite) ∧
    (∀ i j, i ≠ j → (B i ∩ B j).Subsingleton) ∧
    (∀ S : Set V, (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i) → S.Countable) ∧
    ∀ f : I → V → ℕ, (∀ i, Set.InjOn (f i) (B i)) →
      ∃ t : Sym2 ℕ, ∃ S : Set V, S.Infinite ∧
        ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i ∧ s(f i x, f i y) = t

/-- Give each point a distinct index n. Its label records n and the
edge colors to the earlier points in a table of length n. -/
theorem universal_table : H1 := by
  classical
  let Code := Σ n : ℕ, Fin n → ℕ
  have : Nonempty Code := ⟨⟨0, fun _ ↦ 0⟩⟩
  obtain ⟨enc, einj⟩ := Countable.exists_injective_nat Code
  let dec := Function.invFun enc
  have hdec : Function.LeftInverse dec enc := Function.leftInverse_invFun einj
  let read := fun a b : Code ↦ if h : b.1 < a.1 then a.2 ⟨b.1,h⟩ else 0
  let D : Sym2 ℕ → ℕ :=
    Sym2.lift ⟨fun a b ↦ read (dec a) (dec b) + read (dec b) (dec a),
      fun _ _ ↦ add_comm _ _⟩
  refine ⟨D, ?_⟩
  intro V A hA c
  have : Countable A := hA.to_subtype
  obtain ⟨idx, hi⟩ := Countable.exists_injective_nat A
  let r : V → ℕ := fun x ↦ if hx : x ∈ A then idx ⟨x,hx⟩ else 0
  have hr : Set.InjOn r A := by
    intro x hx y hy he
    simp only [r, dif_pos hx, dif_pos hy] at he
    exact congrArg Subtype.val (hi he)
  let entry : V → ℕ → ℕ := fun x k ↦
    if h : ∃ y ∈ A, r y = k then c s(x,h.choose) else 0
  have hentry (x y : V) (hy : y ∈ A) : entry x (r y) = c s(x,y) := by
    have hex : ∃ z ∈ A, r z = r y := ⟨y,hy,rfl⟩
    have hz : hex.choose = y := hr hex.choose_spec.1 hy hex.choose_spec.2
    simp only [entry, dif_pos hex, hz]
  let pack : V → Code := fun x ↦ ⟨r x, fun k ↦ entry x k.val⟩
  refine ⟨fun x ↦ enc (pack x), ?_, ?_⟩
  · intro x hx y hy he
    exact hr hx hy (congrArg Sigma.fst (einj he))
  · intro x hx y hy hxy
    change read (dec (enc (pack x))) (dec (enc (pack y))) +
      read (dec (enc (pack y))) (dec (enc (pack x))) = c s(x,y)
    rw [hdec _, hdec _]
    rcases lt_or_gt_of_ne (show r x ≠ r y from fun he ↦ hxy (hr hx hy he)) with h|h
    · simp only [read, pack, dif_neg h.not_gt, dif_pos h, zero_add]
      rw [hentry y x hx, Sym2.eq_swap]
    · simp only [read, pack, dif_neg h.not_gt, dif_pos h, add_zero]
      exact hentry x y hy

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos1174.erdos_1174.parts.ii.R1.H1.lean#L3-L15 (via LTS Wiki)
/-- Join points sharing a block. Apply the same decoding table
independently on every block. -/
theorem graph_of_blocks (hD : H1) (hB : H2) :
    ∃ (V : Type) (G : SimpleGraph V),
      (∀ S : Set V, G.IsClique S → #S ≤ ℵ₀) ∧
      ∀ c : Sym2 V → ℕ, ∃ S : Set V, G.IsClique S ∧ S.Infinite ∧
        ∃ k : ℕ, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c s(x, y) = k := by
  classical
  obtain ⟨D, hD⟩ := hD
  obtain ⟨V, I, B, hcount, _, hsmall, hB⟩ := hB
  let G : SimpleGraph V := {
    Adj := fun x y ↦ x ≠ y ∧ ∃ i, x ∈ B i ∧ y ∈ B i
    symm := by
      constructor
      rintro x y ⟨h, i, hx, hy⟩
      exact ⟨h.symm, i, hy, hx⟩
    loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  refine ⟨V, G, ?_, ?_⟩
  · intro S hS
    exact le_aleph0_iff_set_countable.mpr
      (hsmall S fun _ hx _ hy hxy ↦ (hS hx hy hxy).2)
  · intro c
    choose f hi hd using fun i ↦ hD V (B i) (hcount i).1 c
    obtain ⟨t, S, hS, ht⟩ := hB f hi
    refine ⟨S, ?_, hS, D t, ?_⟩
    · intro x hx y hy hxy
      obtain ⟨i, hi, hj, _⟩ := ht x hx y hy hxy
      exact ⟨hxy, i, hi, hj⟩
    · intro x hx y hy hxy
      obtain ⟨i, hi, hj, he⟩ := ht x hx y hy hxy
      rw [← he]
      exact (hd i x hi y hj hxy).symm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/mo-444545.lean#L35-L49 (via LTS Wiki)
/-- Pack infinite complete subgraphs, allowing a single common vertex. -/
theorem maximal_blocks {V : Type} (G : SimpleGraph V) :
    ∃ M : Set (Set V), Maximal (fun M ↦
      (∀ A ∈ M, G.IsClique A ∧ A.Infinite) ∧
      M.Pairwise (fun A B ↦ (A ∩ B).Subsingleton)) M := by
  apply zorn_subset
  intro c hc hchain
  refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun d hd ↦ Set.subset_sUnion_of_mem hd⟩
  · intro A hA
    obtain ⟨d, hd, hAd⟩ := Set.mem_sUnion.mp hA
    exact (hc hd).1 A hAd
  · intro A hA B hB hne
    obtain ⟨d, hd, hAd⟩ := Set.mem_sUnion.mp hA
    obtain ⟨e, he, hBe⟩ := Set.mem_sUnion.mp hB
    obtain ⟨m, hm, hdm, hem⟩ := hchain.directedOn d hd e he
    exact (hc hm).2 (hdm hAd) (hem hBe) hne

/-- No infinite clique survives after deleting the block edges. -/
theorem hits_pair {V : Type} {G : SimpleGraph V} {M : Set (Set V)}
    (hM : Maximal (fun M : Set (Set V) ↦
      (∀ A ∈ M, G.IsClique A ∧ A.Infinite) ∧
      M.Pairwise (fun A B ↦ (A ∩ B).Subsingleton)) M)
    {S : Set V} (hc : G.IsClique S) (hs : S.Infinite) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ∃ A ∈ M, x ∈ A ∧ y ∈ A := by
  classical
  by_contra h
  have hsub (A : Set V) (ha : A ∈ M) : (S ∩ A).Subsingleton := by
    intro x hx y hy
    exact of_not_not (fun hxy ↦ h ⟨x, hx.1, y, hy.1, hxy, A, ha, hx.2, hy.2⟩)
  have hSM : S ∈ M := by
    refine hM.2 ?_ (Set.subset_insert S M) (Set.mem_insert _ _)
    · constructor
      · intro A ha
        rcases Set.mem_insert_iff.mp ha with rfl | ha
        · exact ⟨hc, hs⟩
        · exact hM.1.1 A ha
      · intro A ha B hb hne
        rcases Set.mem_insert_iff.mp ha with rfl | hAM <;>
          rcases Set.mem_insert_iff.mp hb with rfl | hBM
        · exact (hne rfl).elim
        · exact hsub B hBM
        · rw [Set.inter_comm]
          exact hsub A hAM
        · exact hM.1.2 hAM hBM hne
  exact hs (by simpa using (hsub S hSM).finite)

/-- For any countable partition of the edges, a single cell still
has the full infinite Ramsey property for all subsequent colorings. -/
theorem select_fiber {V K : Type} [Countable K] {G : SimpleGraph V}
    (hr : ∀ c : Sym2 V → ℕ, ∃ S : Set V, G.IsClique S ∧ S.Infinite ∧
      ∃ k : ℕ, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c s(x, y) = k)
    (key : Sym2 V → K) :
    ∃ t : K, ∀ c : Sym2 V → ℕ, ∃ S : Set V, G.IsClique S ∧ S.Infinite ∧
      ∃ k : ℕ, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → key s(x,y) = t ∧ c s(x,y) = k := by
  classical
  by_contra h
  push Not at h
  choose bad hb using h
  obtain ⟨enc, he⟩ := Countable.exists_injective_nat (K × ℕ)
  obtain ⟨S, hc, hi, k, hk⟩ := hr (fun e ↦ enc (key e, bad (key e) e))
  obtain ⟨u, hu, v, hv, huv⟩ := hi.nontrivial
  let t := key s(u,v)
  obtain ⟨x, hx, y, hy, hxy, hbad⟩ := hb t S hc hi (bad t s(u,v))
  have hp : (key s(x,y), bad (key s(x,y)) s(x,y)) = (t, bad t s(u,v)) :=
    he ((hk x hx y hy hxy).trans (hk u hu v hv huv).symm)
  have hkey : key s(x,y) = t := congrArg Prod.fst hp
  have hcol : bad (key s(x,y)) s(x,y) = bad t s(u,v) := congrArg Prod.snd hp
  rw [hkey] at hcol
  exact hbad hkey hcol

/-- Fix the local labels, even allowing repetitions. A single pair of
labels works uniformly for every further countable edge coloring. -/
theorem ramsey_pair {V : Type} {G : SimpleGraph V} {M : Set (Set V)}
    (hM : Maximal (fun M : Set (Set V) ↦
      (∀ A ∈ M, G.IsClique A ∧ A.Infinite) ∧
      M.Pairwise (fun A B ↦ (A ∩ B).Subsingleton)) M)
    (hr : ∀ c : Sym2 V → ℕ, ∃ S : Set V, G.IsClique S ∧ S.Infinite ∧
      ∃ k : ℕ, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c s(x, y) = k)
    (f : M → V → ℕ) :
    ∃ t : Sym2 ℕ, ∀ c : Sym2 V → ℕ, ∃ S : Set V, S.Infinite ∧
      ∃ k : ℕ, ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
        (∃ i : M, x ∈ i.val ∧ y ∈ i.val ∧ s(f i x, f i y) = t) ∧ c s(x,y) = k := by
  classical
  let key : Sym2 V → Option (Sym2 ℕ) := fun e ↦
    if h : ∃ i : M, ∀ x ∈ e, x ∈ i.val then some (e.map (f h.choose)) else none
  obtain ⟨a, ha⟩ := select_fiber hr key
  obtain ⟨t, ht⟩ : ∃ t, a = some t := by
    obtain ⟨S, hc, hi, _, h⟩ := ha (fun _ ↦ 0)
    obtain ⟨x, hx, y, hy, hxy, A, hA, h1, h2⟩ := hits_pair hM hc hi
    have he : ∃ i : M, ∀ z ∈ s(x,y), z ∈ i.val :=
      ⟨⟨A,hA⟩, Sym2.forall_mem_pair.mpr ⟨h1,h2⟩⟩
    rw [← (h x hx y hy hxy).1]
    exact ⟨_, dif_pos he⟩
  subst a
  refine ⟨t, ?_⟩
  intro c
  obtain ⟨S, _, hi, k, hk⟩ := ha c
  refine ⟨S, hi, k, ?_⟩
  intro x hx y hy hxy
  obtain ⟨hkey, hcol⟩ := hk x hx y hy hxy
  refine ⟨?_, hcol⟩
  unfold key at hkey
  split at hkey
  · rename_i he
    obtain ⟨h1, h2⟩ := Sym2.forall_mem_pair.mp he.choose_spec
    exact ⟨he.choose, h1, h2, Option.some.inj hkey⟩
  · contradiction

/-- Under injective local numbering, a fixed pair selects at most
one unordered edge from any one block. -/
theorem one_per_block {V : Type} {B : Set V} {f : V → ℕ} (hf : Set.InjOn f B)
    {u v x y : V} (hu : u ∈ B) (hv : v ∈ B) (hx : x ∈ B) (hy : y ∈ B)
    (he : s(f u, f v) = s(f x, f y)) : s(u,v) = s(x,y) := by
  rw [Sym2.eq_iff] at he ⊢
  rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨hf hu hx h1, hf hv hy h2⟩
  · exact Or.inr ⟨hf hu hy h1, hf hv hx h2⟩

/-- For a partition of the vertices into at most continuum many parts,
one part already has the full Ramsey property. Across parts, color a
pair by a bit on which its two names differ. In a single color, such
edges form a bipartite graph. Within parts, combine their purported
counterexamples to obtain a global counterexample. -/
theorem select_vertex_class {V : Type} {G : SimpleGraph V}
    (hr : ∀ c : Sym2 V → ℕ, ∃ S : Set V, G.IsClique S ∧ S.Infinite ∧
      ∃ k : ℕ, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c s(x, y) = k)
    (g : V → Set ℕ) :
    ∃ b : Set ℕ, ∀ c : Sym2 V → ℕ, ∃ S : Set V, G.IsClique S ∧ S.Infinite ∧
      (∀ x ∈ S, g x = b) ∧ ∃ k : ℕ, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c s(x,y) = k := by
  classical
  let splitBit : Sym2 V → ℕ → Prop := fun e n ↦
    (∃ x ∈ e, n ∈ g x) ∧ (∃ y ∈ e, n ∉ g y)
  let key : Sym2 V → Option ℕ := fun e ↦
    if h : ∃ n, splitBit e n then some h.choose else none
  obtain ⟨a, ha⟩ := select_fiber hr key
  have hn : a = none := by
    cases a with
    | none => rfl
    | some n =>
      obtain ⟨S, _, hi, _, h⟩ := ha (fun _ ↦ 0)
      obtain ⟨x, hx, y, hy, hxy, hs⟩ := hi.exists_ne_map_eq_of_mapsTo
        (f := fun z ↦ decide (n ∈ g z)) (t := Set.univ) (fun _ _ ↦ Set.mem_univ _)
        (Set.finite_univ (α := Bool))
      have he := (h x hx y hy hxy).1
      unfold key at he
      split at he
      · rename_i hex
        have ht := hex.choose_spec
        rw [Option.some.inj he] at ht
        obtain ⟨⟨u, hu, h1⟩, v, hv, h2⟩ := ht
        simp only [decide_eq_decide] at hs
        rcases Sym2.mem_iff.mp hu with rfl | rfl <;>
          rcases Sym2.mem_iff.mp hv with rfl | rfl <;> tauto
      · contradiction
  subst a
  have heq {x y : V} (he : key s(x,y) = none) : g x = g y := by
    have hno : ¬ ∃ n, splitBit s(x,y) n := by
      intro hex
      simp only [key, dif_pos hex, reduceCtorEq] at he
    ext n
    constructor
    · intro hx
      by_contra hy
      exact hno ⟨n, ⟨x, by simp, hx⟩, y, by simp, hy⟩
    · intro hy
      by_contra hx
      exact hno ⟨n, ⟨y, by simp, hy⟩, x, by simp, hx⟩
  by_contra h
  push Not at h
  choose bad hb using h
  let part : Sym2 V → Set ℕ := fun e ↦
    if h : ∃ b, ∀ z ∈ e, g z = b then h.choose else ∅
  obtain ⟨S, hc, hi, k, hk⟩ := ha (fun e ↦ bad (part e) e)
  obtain ⟨u, hu⟩ := hi.nonempty
  have hs : ∀ x ∈ S, g x = g u := by
    intro x hx
    by_cases hxu : x = u
    · rw [hxu]
    exact heq (hk x hx u hu hxu).1
  obtain ⟨x, hx, y, hy, hxy, hn⟩ := hb (g u) S hc hi hs k
  have hp : ∃ b, ∀ z ∈ s(x,y), g z = b :=
    ⟨g u, Sym2.forall_mem_pair.mpr ⟨hs x hx, hs y hy⟩⟩
  have hg : part s(x,y) = g u := by
    simp only [part, dif_pos hp]
    exact ((Sym2.forall_mem_pair.mp hp.choose_spec).1).symm.trans (hs x hx)
  exact hn (hg ▸ (hk x hx y hy hxy).2 : bad (g u) s(x,y) = k)

/-- Every graph with this Ramsey property has more than continuum
many vertices, even when no upper bound is assumed on its cliques. -/
theorem many_vertices {V : Type} {G : SimpleGraph V}
    (hr : ∀ c : Sym2 V → ℕ, ∃ S : Set V, G.IsClique S ∧ S.Infinite ∧
      ∃ k : ℕ, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c s(x, y) = k) : 𝔠 < #V := by
  by_contra! hv
  have he : #V ≤ #(Set ℕ) := by
    rwa [mk_set, mk_nat, two_power_aleph0]
  obtain ⟨g⟩ := (Cardinal.le_def V (Set ℕ)).mp he
  obtain ⟨_, h⟩ := select_vertex_class hr g
  obtain ⟨S, _, hi, hs, _⟩ := h (fun _ ↦ 0)
  obtain ⟨x, hx, y, hy, hxy⟩ := hi.nontrivial
  exact hxy (g.injective ((hs x hx).trans (hs y hy).symm))

/-- A fixed transversal retains the Ramsey property even inside a single
class of any continuum-sized partition of the vertices. -/
theorem transversal_class {V : Type} {G : SimpleGraph V} {M : Set (Set V)}
    (hM : Maximal (fun M : Set (Set V) ↦
      (∀ A ∈ M, G.IsClique A ∧ A.Infinite) ∧
      M.Pairwise (fun A B ↦ (A ∩ B).Subsingleton)) M)
    (hr : ∀ c : Sym2 V → ℕ, ∃ S : Set V, G.IsClique S ∧ S.Infinite ∧
      ∃ k : ℕ, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c s(x, y) = k)
    (f : M → V → ℕ) :
    ∃ t : Sym2 ℕ, ∀ g : V → Set ℕ, ∃ b : Set ℕ, ∀ c : Sym2 V → ℕ,
      ∃ S : Set V, S.Infinite ∧ (∀ x ∈ S, g x = b) ∧
        ∃ k : ℕ, ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
          (∃ i : M, x ∈ i.val ∧ y ∈ i.val ∧ s(f i x, f i y) = t) ∧ c s(x,y) = k := by
  obtain ⟨t, ht⟩ := ramsey_pair hM hr f
  let R : SimpleGraph V := {
    Adj := fun x y ↦ x ≠ y ∧ ∃ i : M, x ∈ i.val ∧ y ∈ i.val ∧ s(f i x, f i y) = t
    symm := by
      constructor
      rintro x y ⟨hxy, i, hx, hy, he⟩
      exact ⟨hxy.symm, i, hy, hx, Sym2.eq_swap.trans he⟩
    loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  have hR : ∀ c : Sym2 V → ℕ, ∃ S : Set V, R.IsClique S ∧ S.Infinite ∧
      ∃ k : ℕ, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c s(x, y) = k := by
    intro c
    obtain ⟨S, hi, k, hs⟩ := ht c
    exact ⟨S, fun {x} hx {y} hy hxy ↦ ⟨hxy, (hs x hx y hy hxy).1⟩, hi,
      k, fun x hx y hy hxy ↦ (hs x hx y hy hxy).2⟩
  refine ⟨t, ?_⟩
  intro g
  obtain ⟨b, hb⟩ := select_vertex_class hR g
  refine ⟨b, ?_⟩
  intro c
  obtain ⟨S, hc, hi, hs, k, hk⟩ := hb c
  exact ⟨S, hi, hs, k, fun x hx y hy hxy ↦ ⟨(hc hx hy hxy).2, hk x hx y hy hxy⟩⟩

/-- The maximal packing also preserves the upper bound on cliques. -/
theorem blocks_of_graph (h :
    ∃ (V : Type) (G : SimpleGraph V),
      (∀ S : Set V, G.IsClique S → #S ≤ ℵ₀) ∧
      ∀ c : Sym2 V → ℕ, ∃ S : Set V, G.IsClique S ∧ S.Infinite ∧
        ∃ k : ℕ, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c s(x, y) = k) : H2 := by
  classical
  obtain ⟨V, G, hs, hr⟩ := h
  obtain ⟨M, hm⟩ := maximal_blocks G
  refine ⟨V, M, Subtype.val, ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨hc, hi⟩ := hm.1.1 i.val i.property
    exact ⟨le_aleph0_iff_set_countable.mp (hs i.val hc), hi⟩
  · intro i j hij
    exact hm.1.2 i.property j.property (fun he ↦ hij (Subtype.ext he))
  · intro S hS
    apply le_aleph0_iff_set_countable.mp
    apply hs
    intro x hx y hy hxy
    obtain ⟨i, hi, hj⟩ := hS x hx y hy hxy
    exact (hm.1.1 i.val i.property).1 hi hj hxy
  · intro f _
    obtain ⟨t, ht⟩ := ramsey_pair hm hr f
    obtain ⟨S, hi, _, hS⟩ := ht (fun _ ↦ 0)
    exact ⟨t, S, hi, fun x hx y hy hxy ↦ (hS x hx y hy hxy).1⟩

/-- This incidence problem is equivalent to the graph question. -/
theorem blocks_iff : H2 ↔
    ∃ (V : Type) (G : SimpleGraph V),
      (∀ S : Set V, G.IsClique S → #S ≤ ℵ₀) ∧
      ∀ c : Sym2 V → ℕ, ∃ S : Set V, G.IsClique S ∧ S.Infinite ∧
        ∃ k : ℕ, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c s(x, y) = k :=
  ⟨graph_of_blocks universal_table, blocks_of_graph⟩

theorem main : H1 → H2 → type_of% @Erdos1174.erdos_1174.parts.ii :=
  graph_of_blocks

end OMA.R_Erdos1174_erdos_1174_parts_ii_R2
