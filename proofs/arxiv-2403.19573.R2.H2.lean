import OMAReductions.R_arxiv_2403_19573_R2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3bd90641cba89a8087da1a48fbdc49dd77104626/proofs/arxiv-2403.19573.R1.H2.lean#L1-L2781 (via LTS Wiki)
-- The following lemmas through model_presentation_degree are from the merged
-- proof by AlexZander-666, PR #185683. Original credits follow.

/-
Licensed under Apache-2.0.
Tree path decomposition adapted from the merged main proof
proofs/BurningNumberConjecture.burning_number_conjecture.R1.H1.lean,
author lettucrisp, Apache-2.0.
Leaf-surplus argument adapted from the merged main proof
proofs/Erdos743.erdos_743.variants.largest_trees.R1.H1.lean,
Apache-2.0.
Both sources were read from main commit
15a200a6aec853255730f276e1325bd6a72ac4db.
All further arguments and extensions were developed for the original R1.H2 proof.
-/


open SimpleGraph

namespace StableColoringBridge

variable {V : Type*} [Fintype V]

def finiteWeight (G : SimpleGraph V) (s : ℕ) :=
  {c : G.Coloring (Fin (s + 2)) // (∑ v, (c v).val) = s}

end StableColoringBridge

open Finset SimpleGraph

namespace StableColoringBridge

open scoped Classical in
theorem weighted_avoid_inclusion_exclusion {Ω E : Type*} [Fintype Ω]
    (s : Finset E) (bad : E → Ω → Prop) (weight : Ω → ℤ) :
    (∑ x, if ∀ e ∈ s, ¬ bad e x then weight x else 0) =
      ∑ t ∈ s.powerset, (-1 : ℤ) ^ t.card *
        ∑ x, if ∀ e ∈ t, bad e x then weight x else 0 := by
  classical
  let S (e : E) : Finset Ω := univ.filter (bad e)
  have left : s.inf (fun e => (S e)ᶜ) =
      univ.filter (fun x => ∀ e ∈ s, ¬ bad e x) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert e s he ih =>
      rw [Finset.inf_insert, ih]
      ext x
      simp [S, Finset.inf_eq_inter, and_assoc]
  have right (t : Finset E) : t.inf S =
      univ.filter (fun x => ∀ e ∈ t, bad e x) := by
    induction t using Finset.induction_on with
    | empty => simp
    | insert e t he ih =>
      rw [Finset.inf_insert, ih]
      ext x
      simp [S, Finset.inf_eq_inter, and_assoc]
  simpa [left, right, sum_filter, zsmul_eq_mul] using
    (inclusion_exclusion_sum_inf_compl s S weight)

variable {V : Type*} [Fintype V] [LinearOrder V]

noncomputable def orderedEdges (G : SimpleGraph V) : Finset (V × V) := by
  classical
  exact univ.filter (fun e => e.1 < e.2 ∧ G.Adj e.1 e.2)

theorem proper_iff_ordered_edges {C : Type*} (G : SimpleGraph V) (c : V → C) :
    (∀ e ∈ orderedEdges G, c e.1 ≠ c e.2) ↔
      ∀ v w, G.Adj v w → c v ≠ c w := by
  classical
  constructor
  · intro h v w hadj
    rcases lt_or_gt_of_ne (G.ne_of_adj hadj) with hlt | hgt
    · exact h (v, w) (by simp [orderedEdges, hlt, hadj])
    · exact (h (w, v) (by simp [orderedEdges, hgt, hadj.symm])).symm
  · intro h e he
    exact h e.1 e.2 (mem_filter.mp he).2.2

noncomputable def properFunctionWeight (G : SimpleGraph V) (s : ℕ) : ℤ := by
  classical
  exact ∑ c : V → Fin (s + 2),
    if (∀ v w, G.Adj v w → c v ≠ c w) ∧ (∑ v, (c v).val) = s then 1 else 0

noncomputable def constantEdgeFunctionWeight (s : ℕ) (t : Finset (V × V)) : ℤ := by
  classical
  exact ∑ c : V → Fin (s + 2),
    if (∀ e ∈ t, c e.1 = c e.2) ∧ (∑ v, (c v).val) = s then 1 else 0

theorem proper_function_inclusion_exclusion (G : SimpleGraph V) (s : ℕ) :
    properFunctionWeight G s =
      ∑ t ∈ (orderedEdges G).powerset,
        (-1 : ℤ) ^ t.card * constantEdgeFunctionWeight s t := by
  classical
  have h := weighted_avoid_inclusion_exclusion (orderedEdges G)
    (fun e (c : V → Fin (s + 2)) => c e.1 = c e.2)
    (fun c => if (∑ v, (c v).val) = s then 1 else 0)
  simp only [proper_iff_ordered_edges, ← ite_and] at h
  unfold properFunctionWeight constantEdgeFunctionWeight
  convert h using 1
  apply Finset.sum_congr rfl
  intro t ht
  apply congrArg ((-1 : ℤ) ^ t.card * ·)
  apply Finset.sum_congr rfl
  intro c hc
  by_cases hadj : ∀ e ∈ t, c e.1 = c e.2 <;>
    by_cases hsum : (∑ v, (c v).val) = s <;> simp [hadj, hsum]

end StableColoringBridge
namespace StableColoringBridge

open Finset SimpleGraph

variable {V : Type*} [Fintype V]

def coloringFunctionEquiv (G : SimpleGraph V) (s : ℕ) :
    finiteWeight G s ≃
      {c : V → Fin (s + 2) //
        (∀ v w, G.Adj v w → c v ≠ c w) ∧ (∑ v, (c v).val) = s} where
  toFun c := ⟨c.val, (fun _ _ h => c.val.valid h), c.property⟩
  invFun c := ⟨Coloring.mk c.val (fun h => c.property.1 _ _ h), c.property.2⟩
  left_inv c := by
    apply Subtype.ext
    ext v
    rfl
  right_inv c := by
    apply Subtype.ext
    rfl

theorem properFunctionWeight_eq_card [LinearOrder V] (G : SimpleGraph V) (s : ℕ) :
    properFunctionWeight G s = (Nat.card (finiteWeight G s) : ℤ) := by
  classical
  rw [Nat.card_congr (coloringFunctionEquiv G s), Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  simp only [properFunctionWeight, Finset.card_filter, Nat.cast_sum,
    Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

theorem shifted_count_inclusion_exclusion [LinearOrder V]
    (G : SimpleGraph V) (s : ℕ) :
    (Nat.card {c : G.Coloring (Fin (s + 2)) //
      (∑ v, (c v).val) + 1 = s + 1} : ℤ) =
      ∑ t ∈ (orderedEdges G).powerset,
        (-1 : ℤ) ^ t.card * constantEdgeFunctionWeight s t := by
  have hcard : Nat.card {c : G.Coloring (Fin (s + 2)) //
      (∑ v, (c v).val) + 1 = s + 1} = Nat.card (finiteWeight G s) := by
    apply Nat.card_congr
    exact (Equiv.refl (G.Coloring (Fin (s + 2)))).subtypeEquiv
      (fun c => Nat.add_right_cancel_iff)
  rw [hcard, ← properFunctionWeight_eq_card]
  exact proper_function_inclusion_exclusion G s

end StableColoringBridge

open SimpleGraph Finset

namespace StableColoringBridge

variable {V C : Type*}

def EdgeConstant (G : SimpleGraph V) (c : V → C) : Prop :=
  ∀ v w, G.Adj v w → c v = c w

theorem EdgeConstant.eq_of_walk (G : SimpleGraph V) (c : V → C)
    (hc : EdgeConstant G c) {v w : V} (p : G.Walk v w) : c v = c w := by
  induction p with
  | nil => rfl
  | cons h p ih => exact (hc _ _ h).trans ih

def constantComponentEquiv (G : SimpleGraph V) (C : Type*) :
    (G.ConnectedComponent → C) ≃ {c : V → C // EdgeConstant G c} where
  toFun f := ⟨fun v => f (G.connectedComponentMk v),
    fun v w h => congrArg f (ConnectedComponent.sound h.reachable)⟩
  invFun c := Quot.lift c.val (fun _ _ h =>
    h.elim (fun p => EdgeConstant.eq_of_walk G c.val c.property p))
  left_inv f := by
    funext x
    induction x using Quot.ind with
    | mk v => rfl
  right_inv c := by
    apply Subtype.ext
    rfl

variable [Fintype V]

noncomputable def componentOrder (G : SimpleGraph V) (x : G.ConnectedComponent) : ℕ :=
  Nat.card {v : V // G.connectedComponentMk v = x}

theorem componentOrder_pos (G : SimpleGraph V) (x : G.ConnectedComponent) :
    0 < componentOrder G x := by
  induction x using ConnectedComponent.ind with
  | h v =>
    have : Nonempty {w : V // G.connectedComponentMk w = G.connectedComponentMk v} :=
      ⟨⟨v, rfl⟩⟩
    exact Nat.card_pos

theorem sum_components (G : SimpleGraph V) [Fintype G.ConnectedComponent]
    (c : G.ConnectedComponent → ℕ) :
    (∑ v, c (G.connectedComponentMk v)) =
      ∑ x, componentOrder G x * c x := by
  classical
  calc
    (∑ v, c (G.connectedComponentMk v)) =
        ∑ x, ∑ v ∈ univ.filter (fun v => G.connectedComponentMk v = x), c x :=
      (Finset.sum_fiberwise' univ G.connectedComponentMk c).symm
    _ = ∑ x, componentOrder G x * c x := by
      apply Finset.sum_congr rfl
      intro x hx
      simp [componentOrder, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem sum_component_orders (G : SimpleGraph V) [Fintype G.ConnectedComponent] :
    (∑ x, componentOrder G x) = Fintype.card V := by
  simpa using (sum_components G (fun _ => 1)).symm

end StableColoringBridge

open SimpleGraph Finset

namespace StableColoringBridge

open scoped Classical in
theorem component_degree (G : SimpleGraph V) [Fintype V]
    (C : G.ConnectedComponent) (v : C) :
    C.toSimpleGraph.degree v = G.degree v.val := by
  classical
  rw [← SimpleGraph.card_neighborSet_eq_degree,
    ← SimpleGraph.card_neighborSet_eq_degree]
  apply Fintype.card_congr
  refine
    { toFun := fun w => ⟨w.val.val, w.property⟩
      invFun := fun w =>
        ⟨⟨w.val, C.mem_supp_of_adj_mem_supp v.property w.property⟩, w.property⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro w
    apply Subtype.ext
    apply Subtype.ext
    rfl
  · intro w
    apply Subtype.ext
    rfl

open scoped Classical in
theorem forest_euler (G : SimpleGraph V) [Fintype V]
    [Fintype G.ConnectedComponent] (hG : G.IsAcyclic) :
    G.edgeFinset.card + Fintype.card G.ConnectedComponent = Fintype.card V := by
  classical
  have heach (C : G.ConnectedComponent) :
      C.toSimpleGraph.edgeFinset.card + 1 = Fintype.card C :=
    (hG.isTree_connectedComponent C).card_edgeFinset
  have hdegrees : (∑ C : G.ConnectedComponent, ∑ v : C, C.toSimpleGraph.degree v) =
      ∑ v, G.degree v := by
    simp_rw [component_degree]
    exact Fintype.sum_fiberwise G.connectedComponentMk (fun v => G.degree v)
  have hedgeSum : (∑ C : G.ConnectedComponent, C.toSimpleGraph.edgeFinset.card) =
      G.edgeFinset.card := by
    simp_rw [SimpleGraph.sum_degrees_eq_twice_card_edges, ← Finset.mul_sum] at hdegrees
    omega
  have horders : (∑ C : G.ConnectedComponent, Fintype.card C) = Fintype.card V := by
    have h := Fintype.sum_fiberwise G.connectedComponentMk (fun _ => (1 : ℕ))
    calc
      _ = ∑ C : G.ConnectedComponent,
          Fintype.card {v : V // G.connectedComponentMk v = C} := by
        apply Finset.sum_congr rfl
        intro C hC
        exact Fintype.card_congr (Equiv.refl _)
      _ = _ := by simpa using h
  have hsum := Finset.sum_congr rfl (fun C (_ : C ∈ (univ : Finset G.ConnectedComponent)) => heach C)
  simpa [Finset.sum_add_distrib, hedgeSum, horders] using hsum

end StableColoringBridge

open SimpleGraph Finset

namespace StableColoringBridge

variable {V : Type*}

open scoped Classical in
def edgeGraph (t : Finset (V × V)) : SimpleGraph V :=
  SimpleGraph.fromRel (fun u v => (u, v) ∈ t)

variable [Fintype V]

noncomputable def forestRationalTerm (t : Finset (V × V)) : RatFunc ℚ := by
  classical
  letI : Fintype (edgeGraph t).ConnectedComponent := Fintype.ofFinite _
  exact (-1) ^ t.card * ∏ C : (edgeGraph t).ConnectedComponent,
    (1 - RatFunc.X ^ componentOrder (edgeGraph t) C)⁻¹

noncomputable def forestRational [LinearOrder V] (G : SimpleGraph V) : RatFunc ℚ :=
  ∑ t ∈ (orderedEdges G).powerset, forestRationalTerm t

theorem edgeGraph_adj (t : Finset (V × V)) (u v : V) :
    (edgeGraph t).Adj u v ↔ u ≠ v ∧ ((u, v) ∈ t ∨ (v, u) ∈ t) :=
  Iff.rfl

theorem edgeGraph_le [LinearOrder V] (G : SimpleGraph V)
    (t : Finset (V × V)) (ht : t ⊆ orderedEdges G) : edgeGraph t ≤ G := by
  classical
  intro u v huv
  rcases huv.2 with h | h
  · exact (mem_filter.mp (ht h)).2.2
  · exact (mem_filter.mp (ht h)).2.2.symm

theorem edgeGraph_isAcyclic [LinearOrder V] (G : SimpleGraph V)
    (hG : G.IsAcyclic) (t : Finset (V × V)) (ht : t ⊆ orderedEdges G) :
    (edgeGraph t).IsAcyclic :=
  hG.anti (edgeGraph_le G t ht)

theorem edgeConstant_iff [LinearOrder V] (G : SimpleGraph V)
    (t : Finset (V × V)) (ht : t ⊆ orderedEdges G) {C : Type*} (c : V → C) :
    EdgeConstant (edgeGraph t) c ↔ ∀ e ∈ t, c e.1 = c e.2 := by
  classical
  constructor
  · intro h e he
    exact h _ _ ⟨ne_of_lt (mem_filter.mp (ht he)).2.1, Or.inl he⟩
  · intro h u v huv
    rcases huv.2 with he | he
    · exact h (u, v) he
    · exact (h (v, u) he).symm

end StableColoringBridge

open SimpleGraph Finset
open scoped Classical

namespace StableColoringBridge

variable {V : Type*} [Fintype V] [LinearOrder V]

theorem orderedEdges_lt (G : SimpleGraph V) {e : V × V}
    (he : e ∈ orderedEdges G) : e.1 < e.2 := by
  classical
  exact (mem_filter.mp he).2.1

theorem edgeGraph_edgeFinset (G : SimpleGraph V) (t : Finset (V × V))
    (ht : t ⊆ orderedEdges G) :
    (edgeGraph t).edgeFinset = t.image (fun e => s(e.1, e.2)) := by
  classical
  ext e
  induction e using Sym2.ind with
  | h u v =>
    rw [mem_edgeFinset, mem_edgeSet, edgeGraph_adj]
    constructor
    · rintro ⟨hne, h | h⟩
      · exact mem_image.mpr ⟨(u,v), h, rfl⟩
      · exact mem_image.mpr ⟨(v,u), h, Sym2.eq_swap⟩
    · intro h
      obtain ⟨e, he, heq⟩ := mem_image.mp h
      have hlt := orderedEdges_lt G (ht he)
      rcases Sym2.eq_iff.mp heq with ⟨h1,h2⟩ | ⟨h1,h2⟩
      · subst u
        subst v
        exact ⟨ne_of_lt hlt, Or.inl he⟩
      · subst u
        subst v
        exact ⟨(ne_of_lt hlt).symm, Or.inr he⟩

theorem edgeGraph_card_edges (G : SimpleGraph V) (t : Finset (V × V))
    (ht : t ⊆ orderedEdges G) : (edgeGraph t).edgeFinset.card = t.card := by
  classical
  rw [edgeGraph_edgeFinset G t ht]
  apply Finset.card_image_iff.mpr
  intro e he f hf hef
  have he' := orderedEdges_lt G (ht he)
  have hf' := orderedEdges_lt G (ht hf)
  rcases Sym2.eq_iff.mp hef with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exact Prod.ext h1 h2
  · rw [h1,h2] at he'
    exact (not_lt_of_gt hf' he').elim

theorem edgeGraph_forest_euler (G : SimpleGraph V) (hG : G.IsAcyclic)
    (t : Finset (V × V)) (ht : t ⊆ orderedEdges G)
    [Fintype (edgeGraph t).ConnectedComponent] :
    t.card + Fintype.card (edgeGraph t).ConnectedComponent = Fintype.card V := by
  classical
  have h := forest_euler (edgeGraph t) (edgeGraph_isAcyclic G hG t ht)
  rwa [edgeGraph_card_edges G t ht] at h

theorem edgeGraph_orderedEdges (G : SimpleGraph V) :
    edgeGraph (orderedEdges G) = G := by
  apply le_antisymm (edgeGraph_le G _ (subset_refl _))
  intro u v huv
  refine ⟨G.ne_of_adj huv, ?_⟩
  rcases lt_or_gt_of_ne (G.ne_of_adj huv) with h | h
  · exact Or.inl (by simp [orderedEdges, h, huv])
  · exact Or.inr (by simp [orderedEdges, h, huv.symm])

theorem orderedEdges_card (G : SimpleGraph V) :
    (orderedEdges G).card = G.edgeFinset.card := by
  have h := edgeGraph_card_edges G (orderedEdges G) (subset_refl _)
  rw [edgeGraph_orderedEdges] at h
  exact h.symm

theorem orderedEdges_tree_card (G : SimpleGraph V) (hG : G.IsTree) :
    (orderedEdges G).card + 1 = Fintype.card V := by
  rw [orderedEdges_card]
  exact hG.card_edgeFinset

end StableColoringBridge

open SimpleGraph Finset
open scoped Classical

namespace StableColoringBridge

variable {V : Type*} [Fintype V] [LinearOrder V]

theorem constantEdgeFunctionWeight_components
    (G : SimpleGraph V) (s : ℕ) (t : Finset (V × V))
    (ht : t ⊆ orderedEdges G)
    [Fintype (edgeGraph t).ConnectedComponent] :
    constantEdgeFunctionWeight s t =
      ∑ c : (edgeGraph t).ConnectedComponent → Fin (s + 2),
        if (∑ C, componentOrder (edgeGraph t) C * (c C).val) = s
          then (1 : ℤ) else 0 := by
  classical
  let w (c : V → Fin (s+2)) : ℤ := if (∑ v, (c v).val) = s then 1 else 0
  have hfilter : constantEdgeFunctionWeight s t =
      ∑ c ∈ univ.filter (EdgeConstant (edgeGraph t)), w c := by
    simp only [constantEdgeFunctionWeight, sum_filter, w, ← ite_and]
    apply sum_congr rfl
    intro c hc
    rw [edgeConstant_iff G t ht]
    by_cases h : (∀ e ∈ t, c e.1 = c e.2) ∧ (∑ v, (c v).val) = s <;> simp [h]
  rw [hfilter]
  rw [Finset.sum_subtype (p := EdgeConstant (edgeGraph t))
    (univ.filter (EdgeConstant (edgeGraph t))) (by simp) w]
  let e := constantComponentEquiv (edgeGraph t) (Fin (s+2))
  symm
  apply Fintype.sum_equiv e
  intro c
  change (if _ = s then (1 : ℤ) else 0) =
    (if (∑ v, (c ((edgeGraph t).connectedComponentMk v)).val) = s then 1 else 0)
  rw [sum_components (edgeGraph t) (fun C => (c C).val)]

end StableColoringBridge

open SimpleGraph Finset
open scoped LaurentSeries RatFunc

namespace StableColoringBridge

noncomputable def geometricSeries (w : ℕ) (hw : 0 < w) : PowerSeries ℚ :=
  PowerSeries.expand w (Nat.ne_of_gt hw) (PowerSeries.mk (1 : ℕ → ℚ))

theorem geometricSeries_coeff (w : ℕ) (hw : 0 < w) (n : ℕ) :
    PowerSeries.coeff n (geometricSeries w hw) = if w ∣ n then 1 else 0 := by
  simp only [geometricSeries, PowerSeries.coeff_expand, PowerSeries.coeff_mk, Pi.one_apply]

theorem geometricSeries_mul (w : ℕ) (hw : 0 < w) :
    geometricSeries w hw * (1 - PowerSeries.X ^ w) = (1 : PowerSeries ℚ) := by
  have h := congrArg (PowerSeries.expand w (Nat.ne_of_gt hw))
    (PowerSeries.mk_one_mul_one_sub_eq_one ℚ)
  simpa only [geometricSeries, map_mul, map_sub, map_one, PowerSeries.expand_X] using h

theorem geometricSeries_finite_coeff (w : ℕ) (hw : 0 < w) (s n : ℕ) (hn : n ≤ s) :
    PowerSeries.coeff n (geometricSeries w hw) =
      PowerSeries.coeff n
        (∑ j : Fin (s + 2), (PowerSeries.X : PowerSeries ℚ) ^ (w * j.val)) := by
  classical
  rw [geometricSeries_coeff, map_sum]
  simp only [PowerSeries.coeff_X_pow]
  by_cases hd : w ∣ n
  · obtain ⟨k, rfl⟩ := hd
    have hk : k < s + 2 := by
      have hk' : k ≤ w * k := Nat.le_mul_of_pos_left k hw
      omega
    let j : Fin (s + 2) := ⟨k, hk⟩
    rw [if_pos (dvd_mul_right w k)]
    symm
    have hh : (∑ x : Fin (s + 2), if w * k = w * x.val then (1 : ℚ) else 0) =
        (if w * k = w * j.val then 1 else 0) := by
      apply Finset.sum_eq_single j
      · intro b hb hbj
        have hne : w * k ≠ w * b.val := by
          intro hh
          have hval : k = b.val := Nat.eq_of_mul_eq_mul_left hw hh
          exact hbj (Fin.ext hval.symm)
        simp only [hne, if_false]
      · intro hj
        exact (hj (Finset.mem_univ j)).elim
    simpa [j] using hh
  · rw [if_neg hd]
    symm
    apply Finset.sum_eq_zero
    intro j hj
    have hne : n ≠ w * j.val := by
      intro h
      exact hd ⟨j.val, h⟩
    simp only [hne, if_false]

theorem coeff_prod_congr_upto {I : Type*} (s : Finset I)
    (f g : I → PowerSeries ℚ) (N : ℕ)
    (h : ∀ i ∈ s, ∀ n ≤ N, PowerSeries.coeff n (f i) = PowerSeries.coeff n (g i)) :
    ∀ n ≤ N, PowerSeries.coeff n (∏ i ∈ s, f i) =
      PowerSeries.coeff n (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    have hi := h i (Finset.mem_insert_self i s)
    have hs := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    intro n hn
    rw [Finset.prod_insert his, Finset.prod_insert his, PowerSeries.coeff_mul,
      PowerSeries.coeff_mul]
    apply Finset.sum_congr rfl
    intro x hx
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    rw [hi x.1 (by omega), hs x.2 (by omega)]

theorem geometricSeries_laurent (w : ℕ) (hw : 0 < w) :
    ((geometricSeries w hw : PowerSeries ℚ) : LaurentSeries ℚ) =
      ((1 - RatFunc.X ^ w : RatFunc ℚ)⁻¹ : RatFunc ℚ) := by
  have h := congrArg (fun p : PowerSeries ℚ => (p : LaurentSeries ℚ))
    (geometricSeries_mul w hw)
  simp only [PowerSeries.coe_mul, PowerSeries.coe_sub, PowerSeries.coe_one,
    PowerSeries.coe_pow, PowerSeries.coe_X] at h
  have heq : ((1 - RatFunc.X ^ w : RatFunc ℚ) : LaurentSeries ℚ) =
      1 - HahnSeries.single 1 (1 : ℚ) ^ w := by
    simp only [map_sub, map_one, map_pow, RatFunc.coe_X]
  rw [← heq] at h
  have hc := eq_inv_of_mul_eq_one_left h
  simpa only [map_inv₀] using hc

theorem geometricSeries_prod_coeff {I : Type*} [Fintype I] [DecidableEq I]
    (w : I → ℕ) (hw : ∀ i, 0 < w i) (s : ℕ) :
    PowerSeries.coeff s (∏ i, geometricSeries (w i) (hw i)) =
      ∑ c : I → Fin (s + 2),
        if (∑ i, w i * (c i).val) = s then (1 : ℚ) else 0 := by
  classical
  have hc := coeff_prod_congr_upto Finset.univ
    (fun i => geometricSeries (w i) (hw i))
    (fun i => ∑ j : Fin (s + 2),
      (PowerSeries.X : PowerSeries ℚ) ^ (w i * j.val)) s
    (fun i _ n hn => geometricSeries_finite_coeff (w i) (hw i) s n hn)
  rw [hc s le_rfl, Fintype.prod_sum, map_sum]
  apply Finset.sum_congr rfl
  intro c hc
  rw [Finset.prod_pow_eq_pow_sum, PowerSeries.coeff_X_pow]
  simp only [eq_comm]

variable {V : Type*} [Fintype V]

noncomputable def forestSeriesTerm (t : Finset (V × V)) : PowerSeries ℚ := by
  classical
  letI : Fintype (edgeGraph t).ConnectedComponent := Fintype.ofFinite _
  exact PowerSeries.C ((-1 : ℚ) ^ t.card) *
    ∏ C : (edgeGraph t).ConnectedComponent,
      geometricSeries (componentOrder (edgeGraph t) C)
        (componentOrder_pos (edgeGraph t) C)

noncomputable def forestSeries [LinearOrder V] (G : SimpleGraph V) : PowerSeries ℚ :=
  ∑ t ∈ (orderedEdges G).powerset, forestSeriesTerm t

theorem forestSeriesTerm_coeff [LinearOrder V] (G : SimpleGraph V)
    (t : Finset (V × V)) (ht : t ⊆ orderedEdges G) (s : ℕ) :
    PowerSeries.coeff s (forestSeriesTerm t) =
      (-1 : ℚ) ^ t.card * (constantEdgeFunctionWeight s t : ℚ) := by
  classical
  let : Fintype (edgeGraph t).ConnectedComponent := Fintype.ofFinite _
  rw [forestSeriesTerm, PowerSeries.coeff_C_mul, geometricSeries_prod_coeff,
    constantEdgeFunctionWeight_components G s t ht]
  simp only [Int.cast_sum, Int.cast_ite, Int.cast_one, Int.cast_zero]

theorem forestSeries_coeff [LinearOrder V] (G : SimpleGraph V) (s : ℕ) :
    PowerSeries.coeff s (forestSeries G) =
      (Nat.card {c : G.Coloring (Fin (s + 2)) //
        (∑ v, (c v).val) + 1 = s + 1} : ℚ) := by
  classical
  have h := shifted_count_inclusion_exclusion G s
  have hq := congrArg (fun z : ℤ => (z : ℚ)) h
  simp only [Int.cast_natCast, Int.cast_sum, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one] at hq
  rw [hq, forestSeries, map_sum]
  apply Finset.sum_congr rfl
  intro t ht
  exact forestSeriesTerm_coeff G t (Finset.mem_powerset.mp ht) s

theorem forestSeries_eq_of_counts [LinearOrder V]
    {W : Type*} [Fintype W] [LinearOrder W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    (h : ∀ d, Nat.card {c : G.Coloring (Fin (d + 1)) //
        (∑ v, (c v).val) + 1 = d} =
      Nat.card {c : H.Coloring (Fin (d + 1)) // (∑ v, (c v).val) + 1 = d}) :
    forestSeries G = forestSeries H := by
  ext s
  rw [forestSeries_coeff, forestSeries_coeff]
  have hs := h (s + 1)
  simpa only [Nat.add_assoc] using congrArg (fun z : ℕ => (z : ℚ)) hs

theorem forestSeriesTerm_laurent (t : Finset (V × V)) :
    ((forestSeriesTerm t : PowerSeries ℚ) : LaurentSeries ℚ) =
      ((forestRationalTerm t : RatFunc ℚ) : LaurentSeries ℚ) := by
  classical
  let : Fintype (edgeGraph t).ConnectedComponent := Fintype.ofFinite _
  unfold forestSeriesTerm forestRationalTerm
  simp only [map_prod, map_mul,
    map_pow, map_neg, map_one]
  apply congrArg (((-1 : LaurentSeries ℚ) ^ t.card) * ·)
  apply Finset.prod_congr rfl
  intro C hC
  exact geometricSeries_laurent (componentOrder (edgeGraph t) C)
    (componentOrder_pos (edgeGraph t) C)

theorem forestSeries_laurent [LinearOrder V] (G : SimpleGraph V) :
    ((forestSeries G : PowerSeries ℚ) : LaurentSeries ℚ) =
      ((forestRational G : RatFunc ℚ) : LaurentSeries ℚ) := by
  classical
  unfold forestSeries forestRational
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro t ht
  exact forestSeriesTerm_laurent t

theorem forestRational_eq_of_counts [LinearOrder V]
    {W : Type*} [Fintype W] [LinearOrder W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    (h : ∀ d, Nat.card {c : G.Coloring (Fin (d + 1)) //
        (∑ v, (c v).val) + 1 = d} =
      Nat.card {c : H.Coloring (Fin (d + 1)) // (∑ v, (c v).val) + 1 = d}) :
    forestRational G = forestRational H := by
  apply (algebraMap (RatFunc ℚ) (LaurentSeries ℚ)).injective
  change ((forestRational G : RatFunc ℚ) : LaurentSeries ℚ) =
    ((forestRational H : RatFunc ℚ) : LaurentSeries ℚ)
  rw [← forestSeries_laurent, ← forestSeries_laurent, forestSeries_eq_of_counts G H h]

end StableColoringBridge

open Polynomial

namespace StableColoringBridge

noncomputable def polynomialShift : ℚ[X] ≃ₐ[ℚ] ℚ[X] :=
  Polynomial.algEquivOfCompEqX (1 - X) (1 - X)
    (by simp) (by simp)

theorem polynomialShift_X : polynomialShift X = 1 - X := by
  simp [polynomialShift]

theorem polynomialShift_regular :
    nonZeroDivisors (Polynomial ℚ) ≤
      (nonZeroDivisors (Polynomial ℚ)).comap polynomialShift.toRingHom := by
  intro p hp
  apply mem_nonZeroDivisors_iff_ne_zero.mpr
  intro h
  have hp0 : p = 0 := polynomialShift.injective (h.trans polynomialShift.map_zero.symm)
  exact (mem_nonZeroDivisors_iff_ne_zero.mp hp) hp0

noncomputable def rationalShift : RatFunc ℚ →+* RatFunc ℚ :=
  RatFunc.mapRingHom polynomialShift.toRingHom polynomialShift_regular

theorem rationalShift_polynomial (p : ℚ[X]) :
    rationalShift (algebraMap ℚ[X] (RatFunc ℚ) p) =
      algebraMap ℚ[X] (RatFunc ℚ) (polynomialShift p) := by
  change RatFunc.map polynomialShift.toRingHom polynomialShift_regular _ = _
  have h := RatFunc.map_apply_div polynomialShift.toRingHom polynomialShift_regular p 1
  simpa using h

theorem rationalShift_X : rationalShift RatFunc.X = 1 - RatFunc.X := by
  rw [RatFunc.X, rationalShift_polynomial, polynomialShift_X]
  simp only [map_sub, map_one, RatFunc.algebraMap_X]

end StableColoringBridge

open Polynomial

namespace SpiderRecognition

theorem pole_exponent_unique {K : Type*} [CommRing K] [IsDomain K]
    (p q u v : K[X]) (m n : ℕ)
    (hp : p.coeff 0 ≠ 0) (hq : q.coeff 0 ≠ 0)
    (hu : u.coeff 0 ≠ 0) (hv : v.coeff 0 ≠ 0)
    (heq : p * v * X ^ n = u * q * X ^ m) : m = n := by
  have hpv : (p * v).coeff 0 ≠ 0 := by simpa using mul_ne_zero hp hv
  have huq : (u * q).coeff 0 ≠ 0 := by simpa using mul_ne_zero hu hq
  have hpv0 : p * v ≠ 0 := by intro h; simp [h] at hpv
  have huq0 : u * q ≠ 0 := by intro h; simp [h] at huq
  have h := congrArg Polynomial.natTrailingDegree heq
  rw [natTrailingDegree_mul_X_pow hpv0, natTrailingDegree_mul_X_pow huq0,
    natTrailingDegree_eq_zero.mpr (Or.inr hpv),
    natTrailingDegree_eq_zero.mpr (Or.inr huq)] at h
  simpa using h.symm

noncomputable def componentFactor (k : ℕ) : ℚ[X] :=
  ∑ j ∈ Finset.range k, (1 - X) ^ j

theorem componentFactor_constant (k : ℕ) :
    (componentFactor k).coeff 0 = k := by
  have hp (j : ℕ) : (((1 - X) ^ j : ℚ[X]).coeff 0) = 1 := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, mul_coeff_zero, ih]; simp
  simp [componentFactor, hp]

theorem componentFactor_constant_ne_zero {k : ℕ} (hk : 0 < k) :
    (componentFactor k).coeff 0 ≠ 0 := by
  rw [componentFactor_constant]
  exact_mod_cast (Nat.ne_zero_of_lt hk)

theorem componentFactor_one : componentFactor 1 = 1 := by
  simp [componentFactor]

theorem componentFactor_two : componentFactor 2 = 2 - X := by
  simp [componentFactor, Finset.sum_range_succ]
  ring

theorem componentFactor_three : componentFactor 3 = 3 - 3 * X + X ^ 2 := by
  simp [componentFactor, Finset.sum_range_succ]
  ring

theorem component_denominator_split (k : ℕ) :
    1 - (1 - X) ^ k = X * componentFactor k := by
  induction k with
  | zero => simp [componentFactor]
  | succ k ih =>
      simp only [componentFactor, Finset.sum_range_succ] at *
      rw [pow_succ]
      linear_combination ih

theorem forest_denominator_split {I : Type*} [Fintype I] (size : I → ℕ) :
    (∏ i, (1 - (1 - X) ^ size i : ℚ[X])) =
      X ^ Fintype.card I * ∏ i, componentFactor (size i) := by
  simp_rw [component_denominator_split]
  rw [Finset.prod_mul_distrib]
  simp

theorem forest_regular_constant_ne_zero {I : Type*} [Fintype I]
    (size : I → ℕ) (hsize : ∀ i, 0 < size i) :
    (∏ i, componentFactor (size i)).coeff 0 ≠ 0 := by
  rw [Polynomial.coeff_zero_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  exact componentFactor_constant_ne_zero (hsize i)

end SpiderRecognition

open SimpleGraph Finset Polynomial
open scoped Classical

namespace StableColoringBridge

theorem component_rank {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) (hG : G.IsAcyclic) (t : Finset (V × V))
    (ht : t ⊆ orderedEdges G) [Fintype (edgeGraph t).ConnectedComponent] :
    (∑ C, (componentOrder (edgeGraph t) C - 1)) = t.card := by
  have hs := sum_component_orders (edgeGraph t)
  have he := edgeGraph_forest_euler G hG t ht
  have hsub := Finset.sum_tsub_distrib (M := ℕ) univ
    (fun C _ => Nat.succ_le_of_lt (componentOrder_pos (edgeGraph t) C))
  simpa [hs, ← he] using hsub

theorem size_le_rank_add_one {I : Type*} [Fintype I]
    (size : I → ℕ) (rank : ℕ) (hs : (∑ i, (size i - 1)) = rank) (i : I) :
    size i ≤ rank + 1 := by
  have h := Finset.single_le_sum (fun j (_ : j ∈ (univ : Finset I)) =>
    Nat.zero_le (size j - 1)) (mem_univ i)
  rw [hs] at h
  omega

theorem two_terms_le_rank {I : Type*} [Fintype I]
    (size : I → ℕ) (rank : ℕ) (hs : (∑ i, (size i - 1)) = rank)
    (i j : I) (hij : i ≠ j) : (size i - 1) + (size j - 1) ≤ rank := by
  classical
  have h := Finset.sum_le_sum_of_subset (f := fun i => size i - 1)
    (show ({i,j} : Finset I) ⊆ univ from subset_univ _)
  simpa [hij, hs] using h

theorem component_factors_rank_zero {I : Type*} [Fintype I]
    (size : I → ℕ) (hp : ∀ i, 0 < size i)
    (hs : (∑ i, (size i - 1)) = 0) :
    (∏ i, SpiderRecognition.componentFactor (size i)) = 1 := by
  apply Finset.prod_eq_one
  intro i hi
  have hle := size_le_rank_add_one size 0 hs i
  have hi : size i = 1 := by have := hp i; omega
  rw [hi, SpiderRecognition.componentFactor_one]

theorem component_factors_rank_one {I : Type*} [Fintype I]
    (size : I → ℕ) (hp : ∀ i, 0 < size i)
    (hs : (∑ i, (size i - 1)) = 1) :
    (∏ i, SpiderRecognition.componentFactor (size i)) = 2 - X := by
  classical
  have hex : ∃ i, 1 < size i := by
    by_contra! h
    have hzero : (∑ i, (size i - 1)) = 0 :=
      Finset.sum_eq_zero (fun i _ => by have := h i; omega)
    omega
  obtain ⟨i,hi⟩ := hex
  have hii : size i = 2 := by have := size_le_rank_add_one size 1 hs i; omega
  rw [← SpiderRecognition.componentFactor_two, ← hii]
  apply Finset.prod_eq_single i
  · intro j hj hji
    have htwo := two_terms_le_rank size 1 hs i j hji.symm
    have hjj : size j = 1 := by have := hp j; omega
    rw [hjj, SpiderRecognition.componentFactor_one]
  · intro hi
    exact (hi (mem_univ i)).elim

theorem component_factors_rank_two_large {I : Type*} [Fintype I]
    (size : I → ℕ) (hp : ∀ i, 0 < size i)
    (hs : (∑ i, (size i - 1)) = 2) (hlarge : ∃ i, size i = 3) :
    (∏ i, SpiderRecognition.componentFactor (size i)) = 3 - 3 * X + X ^ 2 := by
  classical
  obtain ⟨i,hi⟩ := hlarge
  rw [← SpiderRecognition.componentFactor_three, ← hi]
  apply Finset.prod_eq_single i
  · intro j hj hji
    have htwo := two_terms_le_rank size 2 hs i j hji.symm
    have hjj : size j = 1 := by have := hp j; omega
    rw [hjj, SpiderRecognition.componentFactor_one]
  · intro hi
    exact (hi (mem_univ i)).elim

theorem component_factors_rank_two_small {I : Type*} [Fintype I]
    (size : I → ℕ) (hp : ∀ i, 0 < size i)
    (hs : (∑ i, (size i - 1)) = 2) (hsmall : ¬ ∃ i, size i = 3) :
    (∏ i, SpiderRecognition.componentFactor (size i)) = (2 - X) ^ 2 := by
  classical
  have hbound (i : I) : size i = 1 ∨ size i = 2 := by
    have hle := size_le_rank_add_one size 2 hs i
    have hne : size i ≠ 3 := fun h => hsmall ⟨i,h⟩
    have := hp i
    omega
  have hexp (i : I) : size i - 1 = if size i = 2 then 1 else 0 := by
    rcases hbound i with h | h <;> simp [h]
  have hcard : (univ.filter (fun i => size i = 2)).card = 2 := by
    rw [Finset.card_filter]
    simpa only [← hexp] using hs
  calc
    (∏ i, SpiderRecognition.componentFactor (size i)) =
        ∏ i : I, if size i = 2 then (2 - X : ℚ[X]) else 1 := by
          apply Finset.prod_congr rfl
          intro i hi
          rcases hbound i with h | h <;>
            simp [h, SpiderRecognition.componentFactor_one, SpiderRecognition.componentFactor_two]
    _ = ∏ i ∈ univ.filter (fun i => size i = 2), (2 - X : ℚ[X]) := by
      rw [Finset.prod_filter]
    _ = (2 - X) ^ 2 := by simp [hcard]

end StableColoringBridge

open SimpleGraph Finset
open scoped Classical

namespace StableColoringBridge

variable {V : Type*} [Fintype V] [LinearOrder V]

theorem componentOrder_eq_card (F : SimpleGraph V) (C : F.ConnectedComponent) :
    componentOrder F C = Fintype.card C := by
  exact Nat.card_eq_fintype_card

theorem component_three_iff_degree_two (G : SimpleGraph V) (hG : G.IsAcyclic)
    (t : Finset (V × V)) (ht : t ⊆ orderedEdges G) (hcard : t.card = 2)
    [Fintype (edgeGraph t).ConnectedComponent] :
    (∃ C, componentOrder (edgeGraph t) C = 3) ↔
      ∃ v, (edgeGraph t).degree v = 2 := by
  classical
  have hacyc := edgeGraph_isAcyclic G hG t ht
  have hdeg (v : V) : (edgeGraph t).degree v ≤ 2 := by
    have h := (edgeGraph t).degree_le_card_edgeFinset v
    rwa [edgeGraph_card_edges G t ht, hcard] at h
  constructor
  · rintro ⟨C,hC⟩
    have hsize : Fintype.card C = 3 := by
      rwa [componentOrder_eq_card] at hC
    have he := (hacyc.isTree_connectedComponent C).card_edgeFinset
    have hedge : C.toSimpleGraph.edgeFinset.card = 2 := by omega
    have hsum := C.toSimpleGraph.sum_degrees_eq_twice_card_edges
    have hex : ∃ v : C, 2 ≤ C.toSimpleGraph.degree v := by
      by_contra! hn
      have hbound : (∑ v : C, C.toSimpleGraph.degree v) ≤ Fintype.card C := by
        calc
          _ ≤ ∑ v : C, 1 := sum_le_sum (fun v _ => by have := hn v; omega)
          _ = _ := by simp
      rw [hedge] at hsum
      omega
    obtain ⟨v,hv⟩ := hex
    rw [component_degree] at hv
    exact ⟨v.val, Nat.le_antisymm (hdeg v.val) hv⟩
  · rintro ⟨v,hv⟩
    let C := (edgeGraph t).connectedComponentMk v
    let w : C := ⟨v,rfl⟩
    have hlt := C.toSimpleGraph.degree_lt_card_verts w
    rw [component_degree, ← componentOrder_eq_card] at hlt
    have hle := size_le_rank_add_one (componentOrder (edgeGraph t)) 2
      ((component_rank G hG t ht).trans hcard) C
    refine ⟨C, ?_⟩
    change (edgeGraph t).degree v < _ at hlt
    omega

theorem edgeGraph_degree_two_iff_endpoint (G : SimpleGraph V)
    (t : Finset (V × V)) (ht : t ⊆ orderedEdges G) (hcard : t.card = 2) (v : V) :
    (edgeGraph t).degree v = 2 ↔ ∀ e ∈ t, e.1 = v ∨ e.2 = v := by
  classical
  have hinc : (edgeGraph t).incidenceFinset v ⊆ (edgeGraph t).edgeFinset :=
    (edgeGraph t).incidenceFinset_subset v
  have heqcard : (edgeGraph t).edgeFinset.card = 2 :=
    (edgeGraph_card_edges G t ht).trans hcard
  constructor
  · intro hv e he
    have heq : (edgeGraph t).incidenceFinset v = (edgeGraph t).edgeFinset :=
      Finset.eq_of_subset_of_card_le hinc (by
        rw [card_incidenceFinset_eq_degree, hv, heqcard])
    have hm : s(e.1,e.2) ∈ (edgeGraph t).incidenceFinset v := by
      rw [heq, edgeGraph_edgeFinset G t ht]
      exact mem_image.mpr ⟨e,he,rfl⟩
    rw [incidenceFinset_eq_filter] at hm
    simpa [eq_comm] using (mem_filter.mp hm).2
  · intro hend
    have heq : (edgeGraph t).incidenceFinset v = (edgeGraph t).edgeFinset := by
      apply Finset.Subset.antisymm hinc
      intro e he
      rw [edgeGraph_edgeFinset G t ht] at he
      obtain ⟨f,hf,rfl⟩ := mem_image.mp he
      rw [incidenceFinset_eq_filter]
      refine mem_filter.mpr ⟨?_, ?_⟩
      · rw [edgeGraph_edgeFinset G t ht]
        exact mem_image.mpr ⟨f,hf,rfl⟩
      · simpa [eq_comm] using hend f hf
    rw [← card_incidenceFinset_eq_degree, heq, heqcard]

theorem component_three_iff_common_endpoint (G : SimpleGraph V) (hG : G.IsAcyclic)
    (t : Finset (V × V)) (ht : t ⊆ orderedEdges G) (hcard : t.card = 2)
    [Fintype (edgeGraph t).ConnectedComponent] :
    (∃ C, componentOrder (edgeGraph t) C = 3) ↔
      ∃ v, ∀ e ∈ t, e.1 = v ∨ e.2 = v := by
  rw [component_three_iff_degree_two G hG t ht hcard]
  exact exists_congr (fun v => edgeGraph_degree_two_iff_endpoint G t ht hcard v)

end StableColoringBridge

open SimpleGraph Finset Polynomial
open scoped Classical

namespace StableColoringBridge

noncomputable def regularForestDen {V : Type*} [Fintype V]
    (t : Finset (V × V)) : ℚ[X] := by
  classical
  letI : Fintype (edgeGraph t).ConnectedComponent := Fintype.ofFinite _
  exact ∏ C : (edgeGraph t).ConnectedComponent,
    SpiderRecognition.componentFactor (componentOrder (edgeGraph t) C)

theorem regularForestDen_constant_ne_zero {V : Type*} [Fintype V]
    (t : Finset (V × V)) : (regularForestDen t).coeff 0 ≠ 0 := by
  classical
  letI : Fintype (edgeGraph t).ConnectedComponent := Fintype.ofFinite _
  exact SpiderRecognition.forest_regular_constant_ne_zero
    (fun C => componentOrder (edgeGraph t) C) (componentOrder_pos _)

def HasRegularValue (f : RatFunc ℚ) (c : ℚ) : Prop :=
  ∃ p q : ℚ[X], q.coeff 0 ≠ 0 ∧ p.coeff 0 = c * q.coeff 0 ∧
    f = algebraMap ℚ[X] (RatFunc ℚ) p / algebraMap ℚ[X] (RatFunc ℚ) q

theorem HasRegularValue.zero : HasRegularValue 0 0 := by
  refine ⟨0, 1, ?_, ?_, ?_⟩ <;> simp

theorem HasRegularValue.add {f g : RatFunc ℚ} {a b : ℚ}
    (hf : HasRegularValue f a) (hg : HasRegularValue g b) :
    HasRegularValue (f + g) (a + b) := by
  obtain ⟨p,q,hq,hp,rfl⟩ := hf
  obtain ⟨u,v,hv,hu,rfl⟩ := hg
  have hq0 : q ≠ 0 := by intro h; simp [h] at hq
  have hv0 : v ≠ 0 := by intro h; simp [h] at hv
  refine ⟨p * v + u * q, q * v, ?_, ?_, ?_⟩
  · simpa using mul_ne_zero hq hv
  · simp only [coeff_add, mul_coeff_zero, hp, hu]
    ring
  · simp only [map_add, map_mul]
    simpa [mul_comm] using div_add_div
      (algebraMap ℚ[X] (RatFunc ℚ) p) (algebraMap ℚ[X] (RatFunc ℚ) u)
      (RatFunc.algebraMap_ne_zero hq0) (RatFunc.algebraMap_ne_zero hv0)

theorem HasRegularValue.sum {I : Type*} (s : Finset I)
    (f : I → RatFunc ℚ) (c : I → ℚ)
    (h : ∀ i ∈ s, HasRegularValue (f i) (c i)) :
    HasRegularValue (∑ i ∈ s, f i) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HasRegularValue.zero
  | @insert i s hi ih =>
      rw [sum_insert hi, sum_insert hi]
      exact (h i (mem_insert_self i s)).add
        (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem shifted_forest_term {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) (hG : G.IsAcyclic) (t : Finset (V × V))
    (ht : t ⊆ orderedEdges G) :
    RatFunc.X ^ Fintype.card V * rationalShift (forestRationalTerm t) =
      algebraMap ℚ[X] (RatFunc ℚ) ((-1) ^ t.card * X ^ t.card) /
        algebraMap ℚ[X] (RatFunc ℚ) (regularForestDen t) := by
  classical
  letI : Fintype (edgeGraph t).ConnectedComponent := Fintype.ofFinite _
  have heuler := edgeGraph_forest_euler G hG t ht
  have hden := SpiderRecognition.forest_denominator_split
    (fun C : (edgeGraph t).ConnectedComponent => componentOrder (edgeGraph t) C)
  have hden' := congrArg (algebraMap ℚ[X] (RatFunc ℚ)) hden
  simp only [map_prod, map_sub, map_one, map_pow, RatFunc.algebraMap_X,
    map_mul] at hden'
  change RatFunc.X ^ Fintype.card V *
    rationalShift ((-1) ^ t.card * ∏ C : (edgeGraph t).ConnectedComponent,
      (1 - RatFunc.X ^ componentOrder (edgeGraph t) C)⁻¹) = _
  simp only [map_mul, map_pow, map_neg, map_one, map_prod, map_inv₀,
    map_sub, rationalShift_X]
  rw [Finset.prod_inv_distrib, hden']
  rw [← map_prod]
  change RatFunc.X ^ Fintype.card V *
    ((-1) ^ t.card *
      (RatFunc.X ^ Fintype.card (edgeGraph t).ConnectedComponent *
        algebraMap ℚ[X] (RatFunc ℚ) (regularForestDen t))⁻¹) = _
  rw [← heuler, pow_add]
  simp only [map_mul, map_pow, map_neg, map_one, RatFunc.algebraMap_X,
    mul_inv_rev, div_eq_mul_inv]
  have hX : RatFunc.X (K := ℚ) ≠ 0 := RatFunc.algebraMap_ne_zero Polynomial.X_ne_zero
  field_simp

theorem normalized_term_regular_value {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) (hG : G.IsAcyclic) (t : Finset (V × V))
    (ht : t ⊆ orderedEdges G) :
    HasRegularValue
      (RatFunc.X ^ Fintype.card V * rationalShift (forestRationalTerm t))
      (if t = ∅ then ((regularForestDen t).coeff 0)⁻¹ else 0) := by
  classical
  refine ⟨(-1) ^ t.card * X ^ t.card, regularForestDen t,
    regularForestDen_constant_ne_zero t, ?_, shifted_forest_term G hG t ht⟩
  by_cases h : t = ∅
  · subst t
    simp [regularForestDen_constant_ne_zero]
  · have hcard : t.card ≠ 0 := by simpa using h
    simp [h, mul_coeff_zero, coeff_X_pow, hcard, Ne.symm hcard]

theorem normalized_forest_regular_value {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) (hG : G.IsAcyclic) :
    HasRegularValue (RatFunc.X ^ Fintype.card V * rationalShift (forestRational G))
      ((regularForestDen (∅ : Finset (V × V))).coeff 0)⁻¹ := by
  classical
  have h := HasRegularValue.sum ((orderedEdges G).powerset)
    (fun t => RatFunc.X ^ Fintype.card V * rationalShift (forestRationalTerm t))
    (fun t => if t = ∅ then ((regularForestDen t).coeff 0)⁻¹ else 0)
    (fun t ht => normalized_term_regular_value G hG t (mem_powerset.mp ht))
  simpa [forestRational, map_sum, mul_sum] using h

theorem forestRational_order {V W : Type*} [Fintype V] [Fintype W]
    [LinearOrder V] [LinearOrder W] (G : SimpleGraph V) (H : SimpleGraph W)
    (hG : G.IsAcyclic) (hH : H.IsAcyclic)
    (heq : forestRational G = forestRational H) : Fintype.card V = Fintype.card W := by
  obtain ⟨p,q,hq,hp,hpG⟩ := normalized_forest_regular_value G hG
  obtain ⟨u,v,hv,hu,huH⟩ := normalized_forest_regular_value H hH
  have hp0 : p.coeff 0 ≠ 0 := by
    rw [hp]
    exact mul_ne_zero (inv_ne_zero (regularForestDen_constant_ne_zero _)) hq
  have hu0 : u.coeff 0 ≠ 0 := by
    rw [hu]
    exact mul_ne_zero (inv_ne_zero (regularForestDen_constant_ne_zero _)) hv
  have hq0 : q ≠ 0 := by intro h; simp [h] at hq
  have hv0 : v ≠ 0 := by intro h; simp [h] at hv
  have hmul : (algebraMap ℚ[X] (RatFunc ℚ) p /
        algebraMap ℚ[X] (RatFunc ℚ) q) * RatFunc.X ^ Fintype.card W =
      (algebraMap ℚ[X] (RatFunc ℚ) u /
        algebraMap ℚ[X] (RatFunc ℚ) v) * RatFunc.X ^ Fintype.card V := by
    rw [← hpG, ← huH, heq]
    ring
  have hcross : algebraMap ℚ[X] (RatFunc ℚ) (p * v * X ^ Fintype.card W) =
      algebraMap ℚ[X] (RatFunc ℚ) (u * q * X ^ Fintype.card V) := by
    simp only [map_mul, map_pow, RatFunc.algebraMap_X]
    have hqR := RatFunc.algebraMap_ne_zero hq0
    have hvR := RatFunc.algebraMap_ne_zero hv0
    field_simp at hmul ⊢
    simpa [mul_assoc, mul_comm, mul_left_comm] using hmul
  exact SpiderRecognition.pole_exponent_unique p q u v _ _ hp0 hq hu0 hv
    (RatFunc.algebraMap_injective ℚ hcross)

end StableColoringBridge

open SimpleGraph Finset
open scoped Classical

namespace StableColoringBridge

variable {V : Type*} [Fintype V] [LinearOrder V]

noncomputable def incidentOrderedEdges (G : SimpleGraph V) (v : V) : Finset (V × V) :=
  (orderedEdges G).filter (fun e => e.1 = v ∨ e.2 = v)

theorem orderedEdges_sym2_injective (G : SimpleGraph V) :
    Set.InjOn (fun e : V × V => s(e.1,e.2)) (orderedEdges G) := by
  intro e he f hf hef
  have he' := orderedEdges_lt G he
  have hf' := orderedEdges_lt G hf
  rcases Sym2.eq_iff.mp hef with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exact Prod.ext h1 h2
  · rw [h1,h2] at he'
    exact (not_lt_of_gt hf' he').elim

theorem incidentOrderedEdges_image (G : SimpleGraph V) (v : V) :
    (incidentOrderedEdges G v).image (fun e => s(e.1,e.2)) = G.incidenceFinset v := by
  classical
  rw [G.incidenceFinset_eq_filter]
  ext e
  induction e using Sym2.ind with
  | h a b =>
    rw [Finset.mem_image, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
      SimpleGraph.mem_edgeSet]
    constructor
    · rintro ⟨e, he, heq⟩
      have hed := (mem_filter.mp he).1
      have hei := (mem_filter.mp he).2
      have hadj := (mem_filter.mp hed).2.2
      rcases Sym2.eq_iff.mp heq with ⟨ha,hb⟩ | ⟨ha,hb⟩
      · subst a
        subst b
        exact ⟨hadj, by simpa [Sym2.mem_iff, eq_comm] using hei⟩
      · subst b
        subst a
        exact ⟨hadj.symm, by simpa [Sym2.mem_iff, eq_comm, or_comm] using hei⟩
    · rintro ⟨hab,hv⟩
      have habne := hab.ne
      rcases lt_or_gt_of_ne habne with hlt | hlt
      · refine ⟨(a,b), ?_, rfl⟩
        apply mem_filter.mpr
        refine ⟨mem_filter.mpr ⟨mem_univ _, hlt, hab⟩, ?_⟩
        simpa [Sym2.mem_iff, eq_comm] using hv
      · refine ⟨(b,a), ?_, Sym2.eq_swap⟩
        apply mem_filter.mpr
        refine ⟨mem_filter.mpr ⟨mem_univ _, hlt, hab.symm⟩, ?_⟩
        simpa [Sym2.mem_iff, eq_comm, or_comm] using hv

theorem incidentOrderedEdges_card (G : SimpleGraph V) (v : V) :
    (incidentOrderedEdges G v).card = G.degree v := by
  classical
  rw [← G.card_incidenceFinset_eq_degree v, ← incidentOrderedEdges_image G v]
  exact (Finset.card_image_of_injOn
    ((orderedEdges_sym2_injective G).mono (by
      intro e he
      exact (mem_filter.mp he).1))).symm

theorem common_endpoint_unique (G : SimpleGraph V) (t : Finset (V × V))
    (ht : t ⊆ orderedEdges G) (hc : t.card = 2)
    {v w : V} (hv : ∀ e ∈ t, e.1 = v ∨ e.2 = v)
    (hw : ∀ e ∈ t, e.1 = w ∨ e.2 = w) : v = w := by
  by_contra hne
  have hsame (e : V × V) (he : e ∈ t) : s(e.1,e.2) = s(v,w) := by
    rcases hv e he with ev | ev <;> rcases hw e he with ew | ew
    · exact (hne (ev.symm.trans ew)).elim
    · exact Sym2.eq_iff.mpr (Or.inl ⟨ev,ew⟩)
    · exact Sym2.eq_iff.mpr (Or.inr ⟨ew,ev⟩)
    · exact (hne (ev.symm.trans ew)).elim
  obtain ⟨e,f,hef,heq⟩ := Finset.card_eq_two.mp hc
  have he : e ∈ t := by rw [heq]; simp
  have hf : f ∈ t := by rw [heq]; simp
  exact hef ((orderedEdges_sym2_injective G) (ht he) (ht hf)
    ((hsame e he).trans (hsame f hf).symm))

theorem powersetCard_incident (G : SimpleGraph V) (v : V) :
    (incidentOrderedEdges G v).powersetCard 2 =
      ((orderedEdges G).powersetCard 2).filter
        (fun t => ∀ e ∈ t, e.1 = v ∨ e.2 = v) := by
  classical
  ext t
  simp only [mem_powersetCard, mem_filter]
  constructor
  · rintro ⟨ht,hc⟩
    refine ⟨⟨fun e he => (mem_filter.mp (ht he)).1,hc⟩,
      fun e he => (mem_filter.mp (ht he)).2⟩
  · rintro ⟨⟨ht,hc⟩,hv⟩
    exact ⟨fun e he => mem_filter.mpr ⟨ht he,hv e he⟩,hc⟩

noncomputable def adjacentEdgePairs (G : SimpleGraph V) : Finset (Finset (V × V)) :=
  ((orderedEdges G).powersetCard 2).filter
    (fun t => ∃ v, ∀ e ∈ t, e.1 = v ∨ e.2 = v)

theorem adjacentEdgePairs_card (G : SimpleGraph V) :
    (adjacentEdgePairs G).card = ∑ v, (G.degree v).choose 2 := by
  classical
  have hone (t : Finset (V × V)) (ht : t ∈ (orderedEdges G).powersetCard 2) :
      (∑ v : V, if (∀ e ∈ t, e.1 = v ∨ e.2 = v) then 1 else 0 : ℕ) =
        if (∃ v, ∀ e ∈ t, e.1 = v ∨ e.2 = v) then 1 else 0 := by
    by_cases h : ∃ v, ∀ e ∈ t, e.1 = v ∨ e.2 = v
    · obtain ⟨v,hv⟩ := h
      rw [if_pos ⟨v,hv⟩]
      calc
        _ = ∑ w : V, if w = v then 1 else 0 := by
          apply sum_congr rfl
          intro w hw
          congr 1
          exact propext ⟨fun hw => common_endpoint_unique G t
            (mem_powersetCard.mp ht).1 (mem_powersetCard.mp ht).2 hw hv,
            fun hw => hw.symm ▸ hv⟩
        _ = 1 := by simp
    · rw [if_neg h]
      apply sum_eq_zero
      intro v hv
      rw [if_neg (fun hv => h ⟨v,hv⟩)]
  calc
    (adjacentEdgePairs G).card =
        ∑ t ∈ (orderedEdges G).powersetCard 2,
          if (∃ v, ∀ e ∈ t, e.1 = v ∨ e.2 = v) then 1 else 0 := by
      rw [adjacentEdgePairs, card_filter]
    _ = ∑ t ∈ (orderedEdges G).powersetCard 2,
        ∑ v : V, if (∀ e ∈ t, e.1 = v ∨ e.2 = v) then 1 else 0 := by
      apply sum_congr rfl
      intro t ht
      exact (hone t ht).symm
    _ = ∑ v : V, ∑ t ∈ (orderedEdges G).powersetCard 2,
        if (∀ e ∈ t, e.1 = v ∨ e.2 = v) then 1 else 0 := sum_comm
    _ = ∑ v : V, (G.degree v).choose 2 := by
      apply sum_congr rfl
      intro v hv
      rw [← card_filter, ← powersetCard_incident, card_powersetCard,
        incidentOrderedEdges_card]

theorem two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  simpa [Nat.descFactorial_succ, Nat.factorial, mul_comm] using
    (Nat.descFactorial_eq_factorial_mul_choose n 2).symm

theorem adjacentEdgePairs_wedge_count (G : SimpleGraph V) :
    2 * (adjacentEdgePairs G).card = ∑ v, G.degree v * (G.degree v - 1) := by
  rw [adjacentEdgePairs_card, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v hv
  exact two_mul_choose_two _

noncomputable def threeComponentPairs (G : SimpleGraph V) : Finset (Finset (V × V)) :=
  ((orderedEdges G).powersetCard 2).filter
    (fun t => ∃ C : (edgeGraph t).ConnectedComponent,
      componentOrder (edgeGraph t) C = 3)

theorem threeComponentPairs_eq_adjacent (G : SimpleGraph V) (hG : G.IsAcyclic) :
    threeComponentPairs G = adjacentEdgePairs G := by
  classical
  apply Finset.filter_congr
  intro t ht
  letI : Fintype (edgeGraph t).ConnectedComponent := Fintype.ofFinite _
  exact component_three_iff_common_endpoint G hG t
    (mem_powersetCard.mp ht).1 (mem_powersetCard.mp ht).2

theorem threeComponentPairs_wedge_count (G : SimpleGraph V) (hG : G.IsAcyclic) :
    2 * (threeComponentPairs G).card = ∑ v, G.degree v * (G.degree v - 1) := by
  rw [threeComponentPairs_eq_adjacent G hG]
  exact adjacentEdgePairs_wedge_count G

end StableColoringBridge

open SimpleGraph Finset Polynomial
open scoped Classical

namespace StableColoringBridge

def HasTaylorTwo (f : RatFunc ℚ) (a b c : ℚ) : Prop :=
  ∃ p q : ℚ[X], q.coeff 0 ≠ 0 ∧
    p.coeff 0 = a * q.coeff 0 ∧
    p.coeff 1 = a * q.coeff 1 + b * q.coeff 0 ∧
    p.coeff 2 = a * q.coeff 2 + b * q.coeff 1 + c * q.coeff 0 ∧
    f = algebraMap ℚ[X] (RatFunc ℚ) p / algebraMap ℚ[X] (RatFunc ℚ) q

theorem polynomial_mul_coeff_two (p q : ℚ[X]) :
    (p*q).coeff 2 = p.coeff 0*q.coeff 2 + p.coeff 1*q.coeff 1 +
      p.coeff 2*q.coeff 0 := by
  rw [Polynomial.coeff_mul, Finset.Nat.antidiagonal_eq_map]
  simp [Finset.sum_range_succ, add_assoc]
  rfl

theorem HasTaylorTwo.zero : HasTaylorTwo 0 0 0 0 := by
  refine ⟨0, 1, ?_, ?_, ?_, ?_, ?_⟩ <;> simp

theorem HasTaylorTwo.add {f g : RatFunc ℚ} {a b c d e f' : ℚ}
    (hf : HasTaylorTwo f a b c) (hg : HasTaylorTwo g d e f') :
    HasTaylorTwo (f+g) (a+d) (b+e) (c+f') := by
  obtain ⟨p,q,hq,hp0,hp1,hp2,rfl⟩ := hf
  obtain ⟨u,v,hv,hu0,hu1,hu2,rfl⟩ := hg
  have hq0 : q ≠ 0 := by intro h; simp [h] at hq
  have hv0 : v ≠ 0 := by intro h; simp [h] at hv
  refine ⟨p*v+u*q,q*v,?_,?_,?_,?_,?_⟩
  · simpa using mul_ne_zero hq hv
  · simp only [coeff_add,mul_coeff_zero,hp0,hu0]
    ring
  · simp only [coeff_add,mul_coeff_one,mul_coeff_zero,hp0,hp1,hu0,hu1]
    ring
  · simp only [coeff_add,polynomial_mul_coeff_two,mul_coeff_one,mul_coeff_zero,
      hp0,hp1,hp2,hu0,hu1,hu2]
    ring
  · simp only [map_add,map_mul]
    simpa [mul_comm] using div_add_div
      (algebraMap ℚ[X] (RatFunc ℚ) p) (algebraMap ℚ[X] (RatFunc ℚ) u)
      (RatFunc.algebraMap_ne_zero hq0) (RatFunc.algebraMap_ne_zero hv0)

theorem HasTaylorTwo.sum {I : Type*} (s : Finset I)
    (f : I → RatFunc ℚ) (a b c : I → ℚ)
    (h : ∀ i ∈ s, HasTaylorTwo (f i) (a i) (b i) (c i)) :
    HasTaylorTwo (∑i∈s,f i) (∑i∈s,a i) (∑i∈s,b i) (∑i∈s,c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HasTaylorTwo.zero
  | @insert i s hi ih =>
      rw [sum_insert hi, sum_insert hi, sum_insert hi, sum_insert hi]
      exact (h i (mem_insert_self i s)).add
        (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem HasTaylorTwo.eq {f : RatFunc ℚ} {a b c d e g : ℚ}
    (hf : HasTaylorTwo f a b c) (hg : HasTaylorTwo f d e g) :
    a=d ∧ b=e ∧ c=g := by
  obtain ⟨p,q,hq,hp0,hp1,hp2,hpf⟩ := hf
  obtain ⟨u,v,hv,hu0,hu1,hu2,huf⟩ := hg
  have hq0 : q ≠ 0 := by intro h; simp [h] at hq
  have hv0 : v ≠ 0 := by intro h; simp [h] at hv
  have hc := (div_eq_div_iff (RatFunc.algebraMap_ne_zero hq0)
    (RatFunc.algebraMap_ne_zero hv0)).mp (hpf.symm.trans huf)
  have hc' : p*v=u*q := RatFunc.algebraMap_injective ℚ (by simpa using hc)
  have hc0 := congrArg (fun r : ℚ[X] => r.coeff 0) hc'
  have hc1 := congrArg (fun r : ℚ[X] => r.coeff 1) hc'
  have hc2 := congrArg (fun r : ℚ[X] => r.coeff 2) hc'
  simp only [mul_coeff_zero,hp0,hu0] at hc0
  have had : a=d := by
    apply mul_right_cancel₀ (mul_ne_zero hq hv)
    simpa [mul_assoc,mul_comm,mul_left_comm] using hc0
  subst d
  simp only [mul_coeff_one,hp0,hp1,hu0,hu1] at hc1
  have hbe : b=e := by
    apply mul_right_cancel₀ (mul_ne_zero hq hv)
    linear_combination hc1
  subst e
  simp only [polynomial_mul_coeff_two,hp0,hp1,hp2,hu0,hu1,hu2] at hc2
  have hcg : c=g := by
    apply mul_right_cancel₀ (mul_ne_zero hq hv)
    linear_combination hc2
  exact ⟨rfl,rfl,hcg⟩

theorem regularForestDen_rank_zero {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) (hG : G.IsAcyclic) (t : Finset (V × V))
    (ht : t ⊆ orderedEdges G) (hc : t.card = 0) : regularForestDen t = 1 := by
  classical
  let : Fintype (edgeGraph t).ConnectedComponent := Fintype.ofFinite _
  exact component_factors_rank_zero (fun C => componentOrder (edgeGraph t) C)
    (componentOrder_pos _) (by simpa [hc] using component_rank G hG t ht)

theorem regularForestDen_rank_one {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) (hG : G.IsAcyclic) (t : Finset (V × V))
    (ht : t ⊆ orderedEdges G) (hc : t.card = 1) : regularForestDen t = 2-X := by
  classical
  let : Fintype (edgeGraph t).ConnectedComponent := Fintype.ofFinite _
  exact component_factors_rank_one (fun C => componentOrder (edgeGraph t) C)
    (componentOrder_pos _) (by simpa [hc] using component_rank G hG t ht)

theorem regularForestDen_rank_two_large {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) (hG : G.IsAcyclic) (t : Finset (V × V))
    (ht : t ⊆ orderedEdges G) (hc : t.card = 2)
    (hl : ∃ C : (edgeGraph t).ConnectedComponent, componentOrder (edgeGraph t) C = 3) :
    regularForestDen t = 3-3*X+X^2 := by
  classical
  let : Fintype (edgeGraph t).ConnectedComponent := Fintype.ofFinite _
  exact component_factors_rank_two_large (fun C => componentOrder (edgeGraph t) C)
    (componentOrder_pos _) (by simpa [hc] using component_rank G hG t ht) hl

theorem regularForestDen_rank_two_small {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) (hG : G.IsAcyclic) (t : Finset (V × V))
    (ht : t ⊆ orderedEdges G) (hc : t.card = 2)
    (hl : ¬ ∃ C : (edgeGraph t).ConnectedComponent, componentOrder (edgeGraph t) C = 3) :
    regularForestDen t = (2-X)^2 := by
  classical
  let : Fintype (edgeGraph t).ConnectedComponent := Fintype.ofFinite _
  exact component_factors_rank_two_small (fun C => componentOrder (edgeGraph t) C)
    (componentOrder_pos _) (by simpa [hc] using component_rank G hG t ht) hl

theorem signed_X_pow_coeff (k i : ℕ) :
    (((-1 : ℚ[X])^k)*X^k).coeff i = if k=i then (-1 : ℚ)^k else 0 := by
  rw [show (-1 : ℚ[X])^k = C ((-1 : ℚ)^k) by simp, coeff_C_mul, coeff_X_pow]
  split_ifs <;> simp_all

theorem normalized_term_taylor_two {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) (hG : G.IsAcyclic) (t : Finset (V × V))
    (ht : t ⊆ orderedEdges G) :
    HasTaylorTwo
      (RatFunc.X ^ Fintype.card V * rationalShift (forestRationalTerm t))
      (if t.card = 0 then 1 else 0)
      (if t.card = 1 then -1/2 else 0)
      (if t.card = 1 then -1/4 else
        if t.card = 2 then
          if ∃ C : (edgeGraph t).ConnectedComponent, componentOrder (edgeGraph t) C = 3
          then 1/3 else 1/4
        else 0) := by
  classical
  refine ⟨(-1)^t.card*X^t.card,regularForestDen t,
    regularForestDen_constant_ne_zero t,?_,?_,?_,shifted_forest_term G hG t ht⟩
  all_goals
    by_cases h0 : t.card = 0
    · rw [regularForestDen_rank_zero G hG t ht h0]
      norm_num [h0]
    · by_cases h1 : t.card = 1
      · rw [regularForestDen_rank_one G hG t ht h1]
        norm_num [h1,coeff_X]
      · by_cases h2 : t.card = 2
        · by_cases hl : ∃ C : (edgeGraph t).ConnectedComponent,
              componentOrder (edgeGraph t) C = 3
          · rw [regularForestDen_rank_two_large G hG t ht h2 hl]
            norm_num [h2,hl,polynomial_mul_coeff_two,mul_coeff_one,mul_coeff_zero]
          · rw [regularForestDen_rank_two_small G hG t ht h2 hl]
            norm_num [h2,hl,pow_two,polynomial_mul_coeff_two,mul_coeff_one,mul_coeff_zero]
        · simp only [signed_X_pow_coeff,h0,h1,h2,if_false,zero_mul,add_zero]

theorem sum_powerset_card_eq {I : Type*} (s : Finset I) (k : ℕ) (c : ℚ) :
    (∑t∈s.powerset, if t.card = k then c else 0) = (s.card.choose k : ℚ)*c := by
  classical
  rw [← Finset.sum_filter, ← Finset.powersetCard_eq_filter]
  simp

theorem sum_three_component_indicator {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) (c : ℚ) :
    (∑t∈(orderedEdges G).powerset,
      if t.card=2 ∧ ∃C:(edgeGraph t).ConnectedComponent,
        componentOrder (edgeGraph t) C=3 then c else 0) =
      ((threeComponentPairs G).card : ℚ)*c := by
  classical
  rw [← Finset.sum_filter]
  have hfilter : ((orderedEdges G).powerset.filter
      (fun t => t.card=2 ∧ ∃C:(edgeGraph t).ConnectedComponent,
        componentOrder (edgeGraph t) C=3)) = threeComponentPairs G := by
    ext t
    simp [threeComponentPairs,mem_powersetCard,mem_powerset,and_assoc]
  rw [hfilter]
  simp

theorem normalized_forest_taylor_two {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) (hG : G.IsAcyclic) :
    HasTaylorTwo
      (RatFunc.X ^ Fintype.card V * rationalShift (forestRational G))
      1 (-(orderedEdges G).card/2)
      (-(orderedEdges G).card/4 + ((orderedEdges G).card.choose 2 : ℚ)/4 +
        ((threeComponentPairs G).card : ℚ)/12) := by
  classical
  have h := HasTaylorTwo.sum ((orderedEdges G).powerset)
    (fun t => RatFunc.X ^ Fintype.card V * rationalShift (forestRationalTerm t))
    (fun t => if t.card=0 then 1 else 0)
    (fun t => if t.card=1 then -1/2 else 0)
    (fun t => if t.card=1 then -1/4 else
      if t.card=2 then
        if ∃C:(edgeGraph t).ConnectedComponent, componentOrder (edgeGraph t) C=3
        then 1/3 else 1/4
      else 0)
    (fun t ht => normalized_term_taylor_two G hG t (mem_powerset.mp ht))
  have hsecond :
      (∑t∈(orderedEdges G).powerset,
        if t.card=1 then (-1:ℚ)/4 else
          if t.card=2 then
            if ∃C:(edgeGraph t).ConnectedComponent, componentOrder (edgeGraph t) C=3
            then 1/3 else 1/4
          else 0) =
      -(orderedEdges G).card/4 + ((orderedEdges G).card.choose 2 : ℚ)/4 +
        ((threeComponentPairs G).card : ℚ)/12 := by
    calc
      _ = (∑t∈(orderedEdges G).powerset, if t.card=1 then (-1:ℚ)/4 else 0) +
          (∑t∈(orderedEdges G).powerset, if t.card=2 then (1:ℚ)/4 else 0) +
          (∑t∈(orderedEdges G).powerset,
            if t.card=2 ∧ ∃C:(edgeGraph t).ConnectedComponent,
              componentOrder (edgeGraph t) C=3 then (1:ℚ)/12 else 0) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro t ht
        by_cases h1 : t.card=1
        · simp [h1]
        · by_cases h2 : t.card=2
          · by_cases hl : ∃C:(edgeGraph t).ConnectedComponent,
                componentOrder (edgeGraph t) C=3 <;> norm_num [h1,h2,hl]
          · simp [h1,h2]
      _ = _ := by
        rw [sum_powerset_card_eq, sum_powerset_card_eq, sum_three_component_indicator]
        simp only [Nat.choose_one_right]
        ring
  rw [hsecond] at h
  simpa [forestRational,map_sum,mul_sum,sum_powerset_card_eq,div_eq_mul_inv] using h

theorem forestRational_edge_count_eq {V W : Type*} [Fintype V] [Fintype W]
    [LinearOrder V] [LinearOrder W] (G : SimpleGraph V) (H : SimpleGraph W)
    (hG : G.IsAcyclic) (hH : H.IsAcyclic)
    (heq : forestRational G = forestRational H) :
    (orderedEdges G).card = (orderedEdges H).card := by
  have hn := forestRational_order G H hG hH heq
  have hg := normalized_forest_taylor_two G hG
  rw [hn,heq] at hg
  have hi := (hg.eq (normalized_forest_taylor_two H hH)).2.1
  have hq : ((orderedEdges G).card : ℚ) = ((orderedEdges H).card : ℚ) := by
    linarith
  exact_mod_cast hq

theorem forestRational_three_component_count_eq {V W : Type*} [Fintype V] [Fintype W]
    [LinearOrder V] [LinearOrder W] (G : SimpleGraph V) (H : SimpleGraph W)
    (hG : G.IsAcyclic) (hH : H.IsAcyclic)
    (heq : forestRational G = forestRational H) :
    (threeComponentPairs G).card = (threeComponentPairs H).card := by
  have hn := forestRational_order G H hG hH heq
  have he := forestRational_edge_count_eq G H hG hH heq
  have hg := normalized_forest_taylor_two G hG
  rw [hn,heq] at hg
  have hi := (hg.eq (normalized_forest_taylor_two H hH)).2.2
  rw [he] at hi
  have hq : ((threeComponentPairs G).card : ℚ) =
      ((threeComponentPairs H).card : ℚ) := by linarith
  exact_mod_cast hq

theorem forestRational_wedge_count_eq {V W : Type*} [Fintype V] [Fintype W]
    [LinearOrder V] [LinearOrder W] (G : SimpleGraph V) (H : SimpleGraph W)
    (hG : G.IsAcyclic) (hH : H.IsAcyclic)
    (heq : forestRational G = forestRational H) :
    (∑v,G.degree v*(G.degree v-1)) = ∑w,H.degree w*(H.degree w-1) := by
  rw [← threeComponentPairs_wedge_count G hG,
    ← threeComponentPairs_wedge_count H hH,
    forestRational_three_component_count_eq G H hG hH heq]

end StableColoringBridge

open SimpleGraph Finset
open scoped Classical

namespace StableColoringBridge

section Profile
variable {V : Type*} [Fintype V]

theorem componentOrder_le (G : SimpleGraph V) [Fintype G.ConnectedComponent]
    (C : G.ConnectedComponent) : componentOrder G C ≤ Fintype.card V := by
  rw [← sum_component_orders G]
  exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ C)

theorem codim_one_profile (G : SimpleGraph V) [Fintype G.ConnectedComponent]
    (hn : 4 ≤ Fintype.card V) (C : G.ConnectedComponent)
    (hC : componentOrder G C + 1 = Fintype.card V) :
    ∃ D : G.ConnectedComponent, D ≠ C ∧
      componentOrder G D = 1 ∧ (univ : Finset G.ConnectedComponent) = {C,D} := by
  classical
  have hsum : ∑ D ∈ (univ : Finset G.ConnectedComponent).erase C,
      componentOrder G D = 1 := by
    have h := sum_erase_add (univ : Finset G.ConnectedComponent)
      (fun D => componentOrder G D) (mem_univ C)
    rw [sum_component_orders G] at h
    omega
  have hle : ((univ : Finset G.ConnectedComponent).erase C).card ≤ 1 := by
    calc
      _ = ∑ _D ∈ (univ : Finset G.ConnectedComponent).erase C, (1 : ℕ) := by simp
      _ ≤ ∑ D ∈ (univ : Finset G.ConnectedComponent).erase C, componentOrder G D := by
        apply sum_le_sum
        intro D hD
        exact componentOrder_pos G D
      _ = 1 := hsum
  have hne : ((univ : Finset G.ConnectedComponent).erase C).Nonempty := by
    by_contra h
    have he := Finset.not_nonempty_iff_eq_empty.mp h
    simp [he] at hsum
  have hcard : ((univ : Finset G.ConnectedComponent).erase C).card = 1 := by
    have hp := Finset.card_pos.mpr hne
    omega
  obtain ⟨D,hD⟩ := Finset.card_eq_one.mp hcard
  have hDmem : D ∈ (univ : Finset G.ConnectedComponent).erase C := by rw [hD]; simp
  refine ⟨D, (mem_erase.mp hDmem).1, ?_, ?_⟩
  · simpa [hD] using hsum
  · have h := insert_erase (mem_univ C : C ∈ (univ : Finset G.ConnectedComponent))
    simpa [hD] using h.symm

theorem codim_one_component_count (G : SimpleGraph V) [Fintype G.ConnectedComponent]
    (hn : 4 ≤ Fintype.card V) (C : G.ConnectedComponent)
    (hC : componentOrder G C + 1 = Fintype.card V) :
    Fintype.card G.ConnectedComponent = 2 := by
  classical
  obtain ⟨D,hDC,hD,huniv⟩ := codim_one_profile G hn C hC
  calc
    _ = (univ : Finset G.ConnectedComponent).card := rfl
    _ = 2 := by rw [huniv, card_pair hDC.symm]

end Profile

end StableColoringBridge

open Finset SimpleGraph

namespace SpiderRecognition

theorem support_singleton_of_sq_sum {V : Type*} [Fintype V]
    (f : V → ℕ) (hpos : 0 < ∑ i, f i)
    (hsq : (∑ i, f i) ^ 2 = ∑ i, f i ^ 2) :
    ∃ c : V, f c = ∑ i, f i ∧ ∀ v, v ≠ c → f v = 0 := by
  classical
  have hle (v : V) : f v ≤ ∑ i, f i :=
    single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ v)
  have hterm (v : V) : f v ^ 2 ≤ f v * ∑ i, f i := by
    nlinarith [hle v]
  have heq : (∑ i, f i ^ 2) = ∑ i, f i * ∑ j, f j := by
    rw [← sum_mul, ← hsq, pow_two]
  have heach : ∀ v, f v ^ 2 = f v * ∑ i, f i := by
    exact fun v => (sum_eq_sum_iff_of_le (fun v _ => hterm v)).mp heq v (mem_univ v)
  obtain ⟨c, _, hc⟩ := sum_pos_iff.mp hpos
  have hceq : f c = ∑ i, f i := by
    apply Nat.eq_of_mul_eq_mul_left hc
    simpa [pow_two] using heach c
  refine ⟨c, hceq, ?_⟩
  intro v hvc
  have hpair : f c + f v ≤ ∑ i, f i := by
    calc
      f c + f v = ∑ i ∈ ({c, v} : Finset V), f i := by simp [hvc, hvc.symm]
      _ ≤ ∑ i, f i := sum_le_univ_sum_of_nonneg (fun i => Nat.zero_le _)
  omega

noncomputable def leafCount {V : Type*} [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj] : ℕ :=
  (Finset.univ.filter fun v => T.degree v = 1).card

theorem leaves_eq_surplus {V : Type*} [Fintype V] [Nontrivial V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree) :
    leafCount T = 2 + ∑ v, (T.degree v - 2) := by
  classical
  have split (v : V) :
      T.degree v + (if T.degree v = 1 then 1 else 0) = 2 + (T.degree v - 2) := by
    have pos := hT.preconnected.degree_pos_of_nontrivial v
    split <;> omega
  have h := sum_congr rfl (fun v (_ : v ∈ (univ : Finset V)) => split v)
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter,
    T.sum_degrees_eq_twice_card_edges] at h
  change 2 * T.edgeFinset.card +
    (∑ _ ∈ univ.filter (fun v => T.degree v = 1), (1 : ℕ)) = _ at h
  simp only [sum_const, card_univ, smul_eq_mul, Nat.mul_one] at h
  have hcard := hT.card_edgeFinset
  dsimp [leafCount]
  omega

theorem degree_second_moment {V : Type*} [Fintype V] [Nontrivial V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree) :
    (∑ v, T.degree v * (T.degree v - 1)) + 2 * leafCount T =
      (∑ v, (T.degree v - 2) ^ 2) + 3 * (∑ v, (T.degree v - 2)) +
        2 * Fintype.card V := by
  classical
  have point (v : V) :
      T.degree v * (T.degree v - 1) + 2 * (if T.degree v = 1 then 1 else 0) =
        (T.degree v - 2) ^ 2 + 3 * (T.degree v - 2) + 2 := by
    have pos := hT.preconnected.degree_pos_of_nontrivial v
    by_cases h1 : T.degree v = 1
    · simp [h1]
    · rw [if_neg h1]
      have h2 : 2 ≤ T.degree v := by omega
      have hs2 := Nat.sub_add_cancel h2
      have hs1 := Nat.sub_add_cancel (by omega : 1 ≤ T.degree v)
      nlinarith
  have h := sum_congr rfl (fun v (_ : v ∈ (univ : Finset V)) => point v)
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, smul_eq_mul] at h
  have hleaf : (∑ v, if T.degree v = 1 then 1 else 0) = leafCount T := by
    simp [leafCount]
  rw [hleaf] at h
  simpa [Nat.mul_comm] using h

theorem degree_signature_recognizes_spider {V : Type*} [Fintype V] [Nontrivial V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree) (r : ℕ) (hr : 3 ≤ r)
    (hleaves : leafCount T = r)
    (hmoment : (∑ v, T.degree v * (T.degree v - 1)) + 2 * r + 2 =
      r * (r - 1) + 2 * Fintype.card V) :
    ∃ c : V, T.degree c = r ∧ ∀ v, v ≠ c → T.degree v ≤ 2 := by
  classical
  have hsum := leaves_eq_surplus T hT
  rw [hleaves] at hsum
  have hm := degree_second_moment T hT
  rw [hleaves] at hm
  have hsub : r - 1 + 1 = r := by omega
  have hsquare : (∑ v, (T.degree v - 2)) ^ 2 = ∑ v, (T.degree v - 2) ^ 2 := by
    nlinarith
  have hpositive : 0 < ∑ v, (T.degree v - 2) := by omega
  obtain ⟨c, hc, hother⟩ := support_singleton_of_sq_sum
    (fun v => T.degree v - 2) hpositive hsquare
  refine ⟨c, ?_, ?_⟩
  · have hcpos : 0 < T.degree c - 2 := by omega
    omega
  · intro v hv
    have := hother v hv
    omega

theorem spider_has_degree_signature {V : Type*} [Fintype V] [Nontrivial V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree) (c : V) (r : ℕ)
    (hr : 3 ≤ r) (hc : T.degree c = r)
    (hother : ∀ v, v ≠ c → T.degree v ≤ 2) :
    leafCount T = r ∧
      (∑ v, T.degree v * (T.degree v - 1)) + 2 * r + 2 =
        r * (r - 1) + 2 * Fintype.card V := by
  classical
  have hsum : (∑ v, (T.degree v - 2)) = r - 2 := by
    rw [Finset.sum_eq_single c]
    · rw [hc]
    · intro v hv hvc
      exact Nat.sub_eq_zero_of_le (hother v hvc)
    · simp
  have hsquare : (∑ v, (T.degree v - 2) ^ 2) = (r - 2) ^ 2 := by
    rw [Finset.sum_eq_single c]
    · rw [hc]
    · intro v hv hvc
      rw [Nat.sub_eq_zero_of_le (hother v hvc)]
      norm_num
    · simp
  have hleaf := leaves_eq_surplus T hT
  rw [hsum] at hleaf
  have hleaf' : leafCount T = r := by omega
  refine ⟨hleaf', ?_⟩
  have hm := degree_second_moment T hT
  rw [hleaf', hsum, hsquare] at hm
  have hr1 : r - 1 + 1 = r := by omega
  have hr2 : r - 2 + 2 = r := by omega
  nlinarith

end SpiderRecognition

open SimpleGraph Finset
open scoped Classical Polynomial

namespace StableColoringBridge

section Regular
variable {K : Type} [Field K] (f : ℚ →+* K) (z : K)

def RegularAt (x : RatFunc ℚ) : Prop := x.denom.eval₂ f z ≠ 0

theorem regular_polynomial (p : ℚ[X]) :
    RegularAt f z (algebraMap ℚ[X] (RatFunc ℚ) p) := by
  simp [RegularAt]

theorem regular_add {x y : RatFunc ℚ}
    (hx : RegularAt f z x) (hy : RegularAt f z y) : RegularAt f z (x+y) := by
  intro h
  have hh := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero f z
    (RatFunc.denom_add_dvd x y) h
  rw [Polynomial.eval₂_mul] at hh
  exact mul_ne_zero hx hy hh

theorem regular_mul {x y : RatFunc ℚ}
    (hx : RegularAt f z x) (hy : RegularAt f z y) : RegularAt f z (x*y) := by
  intro h
  have hh := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero f z
    (RatFunc.denom_mul_dvd x y) h
  rw [Polynomial.eval₂_mul] at hh
  exact mul_ne_zero hx hy hh

theorem regular_inverse_polynomial (p : ℚ[X]) (hp : p.eval₂ f z ≠ 0) :
    RegularAt f z (algebraMap ℚ[X] (RatFunc ℚ) p)⁻¹ := by
  have hdvd : (algebraMap ℚ[X] (RatFunc ℚ) p)⁻¹.denom ∣ p := by
    simpa using RatFunc.denom_div_dvd (1 : ℚ[X]) p
  intro h
  exact hp (Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero f z hdvd h)

theorem eval_inverse_polynomial (p : ℚ[X]) (hp : p.eval₂ f z ≠ 0) :
    RatFunc.eval f z (algebraMap ℚ[X] (RatFunc ℚ) p)⁻¹ = (p.eval₂ f z)⁻¹ := by
  have hp0 : p ≠ 0 := by intro h; simp [h] at hp
  have hr0 := RatFunc.algebraMap_ne_zero hp0
  have h := RatFunc.eval_mul f z (regular_polynomial f z p)
    (regular_inverse_polynomial f z p hp)
  rw [mul_inv_cancel₀ hr0, RatFunc.eval_one, RatFunc.eval_algebraMap] at h
  change 1 = p.eval₂ f z * RatFunc.eval f z ((algebraMap ℚ[X] (RatFunc ℚ) p)⁻¹) at h
  apply mul_left_cancel₀ hp
  rw [← h, mul_inv_cancel₀ hp]

theorem regular_sum {I : Type*} (s : Finset I) (x : I → RatFunc ℚ)
    (h : ∀ i ∈ s, RegularAt f z (x i)) : RegularAt f z (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [RegularAt]
  | @insert a s ha ih =>
    rw [sum_insert ha]
    exact regular_add f z (h a (mem_insert_self _ _))
      (ih (fun i hi => h i (mem_insert_of_mem hi)))

theorem eval_sum_regular {I : Type*} (s : Finset I) (x : I → RatFunc ℚ)
    (h : ∀ i ∈ s, RegularAt f z (x i)) :
    RatFunc.eval f z (∑ i ∈ s, x i) = ∑ i ∈ s, RatFunc.eval f z (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha,
      RatFunc.eval_add f z (h a (mem_insert_self _ _))
        (regular_sum f z s x (fun i hi => h i (mem_insert_of_mem hi))),
      ih (fun i hi => h i (mem_insert_of_mem hi))]

theorem regular_prod {I : Type*} (s : Finset I) (x : I → RatFunc ℚ)
    (h : ∀ i ∈ s, RegularAt f z (x i)) : RegularAt f z (∏ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [RegularAt]
  | @insert a s ha ih =>
    rw [prod_insert ha]
    exact regular_mul f z (h a (mem_insert_self _ _))
      (ih (fun i hi => h i (mem_insert_of_mem hi)))

theorem regular_sign (k : ℕ) : RegularAt f z ((-1 : RatFunc ℚ)^k) := by
  simpa using regular_polynomial f z (Polynomial.C ((-1 : ℚ)^k))

theorem eval_sign (k : ℕ) : RatFunc.eval f z ((-1 : RatFunc ℚ)^k) = (-1 : K)^k := by
  simpa only [map_pow, map_neg, map_one] using RatFunc.eval_C f z (c := (-1 : ℚ)^k)

theorem regular_factor (s : ℕ) : RegularAt f z (1-RatFunc.X^s) := by
  have h := regular_polynomial f z (1-Polynomial.X^s)
  rw [map_sub, map_one, map_pow, RatFunc.algebraMap_X] at h
  exact h

theorem eval_factor (s : ℕ) : RatFunc.eval f z (1-RatFunc.X^s) = 1-z^s := by
  have h := RatFunc.eval_algebraMap f z (1-Polynomial.X^s : ℚ[X])
  rw [map_sub, map_one, map_pow, RatFunc.algebraMap_X] at h
  simpa using h

theorem regular_factor_inv (s : ℕ) (hs : 1-z^s ≠ 0) :
    RegularAt f z (1-RatFunc.X^s)⁻¹ := by
  have h := regular_inverse_polynomial f z (1-Polynomial.X^s) (by simpa using hs)
  rw [map_sub, map_one, map_pow, RatFunc.algebraMap_X] at h
  exact h

theorem eval_factor_inv (s : ℕ) (hs : 1-z^s ≠ 0) :
    RatFunc.eval f z (1-RatFunc.X^s)⁻¹ = (1-z^s)⁻¹ := by
  have h := eval_inverse_polynomial f z (1-Polynomial.X^s) (by simpa using hs)
  rw [map_sub, map_one, map_pow, RatFunc.algebraMap_X] at h
  simpa using h

end Regular

theorem primitive_factor_ne_zero {K : Type*} [Field K] {n s : ℕ} {z : K}
    (hn : 4 ≤ n) (hz : IsPrimitiveRoot z (n-1))
    (hs : 0 < s) (hsn : s ≤ n) (hsne : s ≠ n-1) : 1-z^s ≠ 0 := by
  intro h
  have hd : n-1 ∣ s := (hz.pow_eq_one_iff_dvd s).mp (sub_eq_zero.mp h).symm
  obtain ⟨k,hk⟩ := hd
  have hp : 0 < n-1 := by omega
  have hkpos : 0 < k := by
    by_contra hh
    have hk0 : k = 0 := by omega
    simp [hk0] at hk
    omega
  have hnn : n - 1 + 1 = n := by omega
  have hklt : k < 2 := by nlinarith
  have hk1 : k=1 := by omega
  apply hsne
  simpa [hk1] using hk

theorem factor_ne_zero {s : ℕ} (hs : 0 < s) :
    (1-RatFunc.X^s : RatFunc ℚ) ≠ 0 := by
  have hp : (1-Polynomial.X^s : ℚ[X]) ≠ 0 := by
    intro h
    have he := congrArg (Polynomial.eval (0 : ℚ)) h
    simp [ne_of_gt hs] at he
  simpa using RatFunc.algebraMap_ne_zero hp

section TermResidue
variable {V : Type*} [Fintype V] [LinearOrder V]
variable {K : Type} [Field K] (f : ℚ →+* K) (z : K)

theorem forest_term_regular (t : Finset (V × V))
    (hn : 4 ≤ Fintype.card V) (hz : IsPrimitiveRoot z (Fintype.card V - 1))
    (h : ∀ C : (edgeGraph t).ConnectedComponent,
      componentOrder (edgeGraph t) C ≠ Fintype.card V - 1) :
    RegularAt f z (forestRationalTerm t) := by
  classical
  letI : Fintype (edgeGraph t).ConnectedComponent := Fintype.ofFinite _
  apply regular_mul f z (regular_sign f z t.card)
  apply regular_prod
  intro C hC
  apply regular_factor_inv
  exact primitive_factor_ne_zero hn hz (componentOrder_pos _ C) (componentOrder_le _ C) (h C)

theorem scaled_forest_term_regular_zero (t : Finset (V × V))
    (hn : 4 ≤ Fintype.card V) (hz : IsPrimitiveRoot z (Fintype.card V - 1))
    (h : ∀ C : (edgeGraph t).ConnectedComponent,
      componentOrder (edgeGraph t) C ≠ Fintype.card V - 1) :
    RegularAt f z ((1-RatFunc.X^(Fintype.card V - 1))*forestRationalTerm t) ∧
    RatFunc.eval f z ((1-RatFunc.X^(Fintype.card V - 1))*forestRationalTerm t) = 0 := by
  have ht := forest_term_regular f z t hn hz h
  refine ⟨regular_mul f z (regular_factor f z _) ht, ?_⟩
  rw [RatFunc.eval_mul f z (regular_factor f z _) ht, eval_factor, hz.pow_eq_one]
  simp

theorem forest_term_codim_one (G : SimpleGraph V) (hG : G.IsTree)
    (t : Finset (V × V)) (ht : t ⊆ orderedEdges G)
    (hn : 4 ≤ Fintype.card V)
    (C : (edgeGraph t).ConnectedComponent)
    (hC : componentOrder (edgeGraph t) C = Fintype.card V - 1) :
    (1-RatFunc.X^(Fintype.card V - 1))*forestRationalTerm t =
      (-1 : RatFunc ℚ)^(Fintype.card V - 2)*(1-RatFunc.X)⁻¹ := by
  classical
  letI : Fintype (edgeGraph t).ConnectedComponent := Fintype.ofFinite _
  have hC' : componentOrder (edgeGraph t) C + 1 = Fintype.card V := by omega
  obtain ⟨D,hDC,hD,huniv⟩ := codim_one_profile (edgeGraph t) hn C hC'
  have hc := codim_one_component_count (edgeGraph t) hn C hC'
  have he := edgeGraph_forest_euler G hG.isAcyclic t ht
  have htcard : t.card = Fintype.card V - 2 := by omega
  have hfactor := factor_ne_zero (show 0 < Fintype.card V - 1 by omega)
  unfold forestRationalTerm
  rw [huniv, prod_pair hDC.symm, hC, hD, htcard, pow_one]
  field_simp

 theorem scaled_forest_term_regular_nonzero (G : SimpleGraph V) (hG : G.IsTree)
    (t : Finset (V × V)) (ht : t ⊆ orderedEdges G)
    (hn : 4 ≤ Fintype.card V) (hz : IsPrimitiveRoot z (Fintype.card V - 1))
    (h : ∃ C : (edgeGraph t).ConnectedComponent,
      componentOrder (edgeGraph t) C = Fintype.card V - 1) :
    RegularAt f z ((1-RatFunc.X^(Fintype.card V - 1))*forestRationalTerm t) ∧
    RatFunc.eval f z ((1-RatFunc.X^(Fintype.card V - 1))*forestRationalTerm t) =
      (-1 : K)^(Fintype.card V - 2)*(1-z)⁻¹ := by
  obtain ⟨C,hC⟩ := h
  rw [forest_term_codim_one G hG t ht hn C hC]
  have hz1 : 1-z ≠ 0 := by
    simpa using primitive_factor_ne_zero hn hz (by omega : 0 < 1)
      (by omega : 1 ≤ Fintype.card V) (by omega : 1 ≠ Fintype.card V - 1)
  have hi := regular_factor_inv f z 1 (by simpa using hz1)
  simp only [pow_one] at hi
  refine ⟨regular_mul f z (regular_sign f z _) hi, ?_⟩
  rw [RatFunc.eval_mul f z (regular_sign f z _) hi, eval_sign]
  have hei := eval_factor_inv f z 1 (by simpa using hz1)
  simpa using congrArg (fun x => (-1 : K)^(Fintype.card V - 2)*x) hei

end TermResidue

noncomputable def codimOneCount {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) : ℕ :=
  ((orderedEdges G).powerset.filter (fun t => ∃ C : (edgeGraph t).ConnectedComponent,
    componentOrder (edgeGraph t) C = Fintype.card V - 1)).card

theorem scaled_forest_residue {V : Type*} [Fintype V] [LinearOrder V]
    {K : Type} [Field K] (f : ℚ →+* K) (z : K)
    (G : SimpleGraph V) (hG : G.IsTree) (hn : 4 ≤ Fintype.card V)
    (hz : IsPrimitiveRoot z (Fintype.card V - 1)) :
    RatFunc.eval f z ((1-RatFunc.X^(Fintype.card V - 1))*forestRational G) =
      (codimOneCount G : K)*((-1 : K)^(Fintype.card V - 2)*(1-z)⁻¹) := by
  classical
  let P := fun t : Finset (V × V) => ∃ C : (edgeGraph t).ConnectedComponent,
    componentOrder (edgeGraph t) C = Fintype.card V - 1
  let B : K := (-1 : K)^(Fintype.card V - 2)*(1-z)⁻¹
  have hr (t : Finset (V × V)) (ht : t ∈ (orderedEdges G).powerset) :
      RegularAt f z ((1-RatFunc.X^(Fintype.card V - 1))*forestRationalTerm t) := by
    by_cases h : P t
    · exact (scaled_forest_term_regular_nonzero f z G hG t
        (mem_powerset.mp ht) hn hz h).1
    · exact (scaled_forest_term_regular_zero f z t hn hz (not_exists.mp h)).1
  have he (t : Finset (V × V)) (ht : t ∈ (orderedEdges G).powerset) :
      RatFunc.eval f z ((1-RatFunc.X^(Fintype.card V - 1))*forestRationalTerm t) =
      if P t then B else 0 := by
    by_cases h : P t
    · rw [if_pos h]
      exact (scaled_forest_term_regular_nonzero f z G hG t
        (mem_powerset.mp ht) hn hz h).2
    · rw [if_neg h]
      exact (scaled_forest_term_regular_zero f z t hn hz (not_exists.mp h)).2
  unfold forestRational
  rw [mul_sum, eval_sum_regular f z _ _ hr]
  calc
    _ = ∑ t ∈ (orderedEdges G).powerset, if P t then B else 0 := by
      apply sum_congr rfl
      exact he
    _ = ∑ t ∈ (orderedEdges G).powerset.filter P, B := by rw [sum_filter]
    _ = (codimOneCount G : K)*B := by simp [codimOneCount, P]

theorem codimOneCount_eq_of_forestRational_eq
    {V W : Type*} [Fintype V] [LinearOrder V] [Fintype W] [LinearOrder W]
    (G : SimpleGraph V) (H : SimpleGraph W) (hG : G.IsTree) (hH : H.IsTree)
    (hn : 4 ≤ Fintype.card V) (hc : Fintype.card V = Fintype.card W)
    (hF : forestRational G = forestRational H) : codimOneCount G = codimOneCount H := by
  classical
  let z : ℂ := Complex.exp (2 * Real.pi * Complex.I / (Fintype.card V - 1 : ℕ))
  have hz : IsPrimitiveRoot z (Fintype.card V - 1) :=
    Complex.isPrimitiveRoot_exp _ (by omega)
  have hzH : IsPrimitiveRoot z (Fintype.card W - 1) := by simpa [← hc] using hz
  have hV := scaled_forest_residue (algebraMap ℚ ℂ) z G hG hn hz
  have hW := scaled_forest_residue (algebraMap ℚ ℂ) z H hH (by omega) hzH
  have hEq : (codimOneCount G : ℂ)*((-1 : ℂ)^(Fintype.card V - 2)*(1-z)⁻¹) =
      (codimOneCount H : ℂ)*((-1 : ℂ)^(Fintype.card V - 2)*(1-z)⁻¹) := by
    rw [← hV, hc, ← hW, hF]
  have hz1 : 1-z ≠ 0 := by
    simpa using primitive_factor_ne_zero hn hz (by omega : 0 < 1)
      (by omega : 1 ≤ Fintype.card V) (by omega : 1 ≠ Fintype.card V - 1)
  have hb : (-1 : ℂ)^(Fintype.card V - 2)*(1-z)⁻¹ ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (inv_ne_zero hz1)
  exact_mod_cast mul_right_cancel₀ hb hEq

end StableColoringBridge

open SimpleGraph Finset
open scoped Classical

namespace StableColoringBridge

variable {V : Type*} [Fintype V] [LinearOrder V]

theorem isolated_component_eq (G : SimpleGraph V) (v : V) (hv : G.IsIsolated v) (w : V) :
    G.connectedComponentMk w = G.connectedComponentMk v ↔ w = v := by
  constructor
  · intro h
    obtain ⟨p⟩ := (ConnectedComponent.exact h).symm
    cases p with
    | nil => rfl
    | cons h p => exact (hv _ h).elim
  · rintro rfl
    rfl

theorem isolated_componentOrder (G : SimpleGraph V) (v : V) (hv : G.IsIsolated v) :
    componentOrder G (G.connectedComponentMk v) = 1 := by
  classical
  simp only [componentOrder, Nat.card_eq_fintype_card, Fintype.card_subtype,
    isolated_component_eq G v hv]
  have he : (univ.filter (fun x : V => x = v)) = {v} := by
    ext x
    simp
  rw [he, card_singleton]

noncomputable def leafCutEdges (G : SimpleGraph V) (v : V) : Finset (V × V) :=
  (orderedEdges G).filter (fun e => e.1 ≠ v ∧ e.2 ≠ v)

theorem leafCutEdges_subset (G : SimpleGraph V) (v : V) :
    leafCutEdges G v ⊆ orderedEdges G := Finset.filter_subset _ _

theorem leafCutEdges_card (G : SimpleGraph V) (v : V) :
    (leafCutEdges G v).card + G.degree v = (orderedEdges G).card := by
  classical
  rw [← incidentOrderedEdges_card]
  have h := Finset.card_filter_add_card_filter_not (s := orderedEdges G)
    (fun e : V × V => e.1 = v ∨ e.2 = v)
  simpa [leafCutEdges, incidentOrderedEdges, not_or, Nat.add_comm] using h

theorem leafCutEdges_isolated (G : SimpleGraph V) (v : V) :
    (edgeGraph (leafCutEdges G v)).IsIsolated v := by
  intro w h
  rcases h.2 with h | h
  · exact (mem_filter.mp h).2.1 rfl
  · exact (mem_filter.mp h).2.2 rfl

theorem leafCutEdges_componentOrder (G : SimpleGraph V) (v : V) :
    componentOrder (edgeGraph (leafCutEdges G v))
      ((edgeGraph (leafCutEdges G v)).connectedComponentMk v) = 1 :=
  isolated_componentOrder _ v (leafCutEdges_isolated G v)

end StableColoringBridge

open SimpleGraph Finset
open scoped Classical

namespace StableColoringBridge

variable {V : Type*} [Fintype V] [LinearOrder V]

theorem codim_one_subset_is_leaf_cut (G : SimpleGraph V) (hG : G.IsTree)
    (hn : 4 ≤ Fintype.card V) (t : Finset (V × V))
    (ht : t ⊆ orderedEdges G)
    (hlarge : ∃ C : (edgeGraph t).ConnectedComponent,
      componentOrder (edgeGraph t) C + 1 = Fintype.card V) :
    ∃ v, G.degree v = 1 ∧
      t = (orderedEdges G).filter (fun e => e.1 ≠ v ∧ e.2 ≠ v) := by
  classical
  letI : Fintype (edgeGraph t).ConnectedComponent := Fintype.ofFinite _
  haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨C,hC⟩ := hlarge
  obtain ⟨D,hDC,hD,huniv⟩ := codim_one_profile (edgeGraph t) hn C hC
  obtain ⟨v,hv⟩ := D.exists_rep
  let w : D := ⟨v,hv⟩
  have hsize : Fintype.card D = 1 := by
    rwa [← componentOrder_eq_card]
  have hdegree0 : (edgeGraph t).degree v = 0 := by
    have hlt := D.toSimpleGraph.degree_lt_card_verts w
    rw [component_degree, hsize] at hlt
    change (edgeGraph t).degree v < 1 at hlt
    omega
  have hnotincident (e : V × V) (he : e ∈ t) : e.1 ≠ v ∧ e.2 ≠ v := by
    have hadj : (edgeGraph t).Adj e.1 e.2 :=
      ⟨ne_of_lt (orderedEdges_lt G (ht he)), Or.inl he⟩
    constructor
    · intro h
      have hpos := hadj.degree_pos_left
      rw [h,hdegree0] at hpos
      omega
    · intro h
      have hpos := hadj.degree_pos_right
      rw [h,hdegree0] at hpos
      omega
  have hcomp : Fintype.card (edgeGraph t).ConnectedComponent = 2 :=
    codim_one_component_count (edgeGraph t) hn C hC
  have htcard : t.card + 2 = Fintype.card V := by
    simpa [hcomp] using edgeGraph_forest_euler G hG.2 t ht
  have hecard := orderedEdges_tree_card G hG
  have hdiffcard : ((orderedEdges G) \ t).card = 1 := by
    rw [card_sdiff_of_subset ht]
    omega
  have hsub : incidentOrderedEdges G v ⊆ orderedEdges G \ t := by
    intro e he
    have hed := mem_filter.mp he
    refine mem_sdiff.mpr ⟨hed.1, ?_⟩
    intro het
    exact hed.2.elim (hnotincident e het).1 (hnotincident e het).2
  have hpos := hG.1.preconnected.degree_pos_of_nontrivial v
  have hdeg : G.degree v = 1 := by
    have hle := card_le_card hsub
    rw [incidentOrderedEdges_card, hdiffcard] at hle
    omega
  have hincEq : incidentOrderedEdges G v = orderedEdges G \ t := by
    apply eq_of_subset_of_card_le hsub
    rw [incidentOrderedEdges_card, hdeg, hdiffcard]
  refine ⟨v,hdeg,?_⟩
  calc
    t = orderedEdges G \ (orderedEdges G \ t) := (Finset.sdiff_sdiff_eq_self ht).symm
    _ = orderedEdges G \ incidentOrderedEdges G v := by rw [hincEq]
    _ = (orderedEdges G).filter (fun e => e.1 ≠ v ∧ e.2 ≠ v) := by
      ext e
      simp only [mem_sdiff, incidentOrderedEdges, mem_filter]
      constructor
      · rintro ⟨he,hn⟩
        exact ⟨he, fun h => hn ⟨he,Or.inl h⟩, fun h => hn ⟨he,Or.inr h⟩⟩
      · rintro ⟨he,h1,h2⟩
        exact ⟨he,fun h => h.2.elim h1 h2⟩

end StableColoringBridge

open SimpleGraph Finset
open scoped Classical

namespace StableColoringBridge

variable {V : Type*} [Fintype V] [LinearOrder V]

theorem isolated_unique_of_two_components (F : SimpleGraph V)
    [Fintype F.ConnectedComponent] (hn : 3 ≤ Fintype.card V)
    (hcount : Fintype.card F.ConnectedComponent = 2)
    {v w : V} (hv : F.IsIsolated v) (hw : F.IsIsolated w) : v = w := by
  classical
  by_contra hne
  have hcomp : F.connectedComponentMk v ≠ F.connectedComponentMk w := by
    intro h
    exact hne ((isolated_component_eq F w hw v).mp h)
  have huniv : (univ : Finset F.ConnectedComponent) =
      {F.connectedComponentMk v, F.connectedComponentMk w} := by
    symm
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ, hcount, card_pair hcomp]
  have hsum := sum_component_orders F
  rw [huniv, sum_pair hcomp, isolated_componentOrder F v hv,
    isolated_componentOrder F w hw] at hsum
  omega

theorem leafCutEdges_injective_on_leaves (G : SimpleGraph V) (hG : G.IsTree)
    (hn : 3 ≤ Fintype.card V) {v w : V} (hv : G.degree v = 1)
    (heq : leafCutEdges G v = leafCutEdges G w) : v = w := by
  classical
  letI : Fintype (edgeGraph (leafCutEdges G v)).ConnectedComponent := Fintype.ofFinite _
  have he := edgeGraph_forest_euler G hG.2 (leafCutEdges G v) (leafCutEdges_subset G v)
  have hcut := leafCutEdges_card G v
  have horder := orderedEdges_tree_card G hG
  have hcount : Fintype.card (edgeGraph (leafCutEdges G v)).ConnectedComponent = 2 := by
    rw [hv] at hcut
    omega
  have hw : (edgeGraph (leafCutEdges G v)).IsIsolated w := by
    rw [heq]
    exact leafCutEdges_isolated G w
  exact isolated_unique_of_two_components _ hn hcount (leafCutEdges_isolated G v) hw

end StableColoringBridge

open SimpleGraph Finset
open scoped Classical

namespace StableColoringBridge

variable {V : Type*} [Fintype V] [LinearOrder V]

theorem leafCut_component_count (G : SimpleGraph V) (hG : G.IsTree)
    (v : V) (hv : G.degree v = 1)
    [Fintype (edgeGraph (leafCutEdges G v)).ConnectedComponent] :
    Fintype.card (edgeGraph (leafCutEdges G v)).ConnectedComponent = 2 := by
  have he := orderedEdges_tree_card G hG
  have hc := leafCutEdges_card G v
  have hf := edgeGraph_forest_euler G hG.isAcyclic (leafCutEdges G v)
    (leafCutEdges_subset G v)
  omega

theorem leafCut_has_codim_one (G : SimpleGraph V) (hG : G.IsTree)
    (v : V) (hv : G.degree v = 1) :
    ∃ C : (edgeGraph (leafCutEdges G v)).ConnectedComponent,
      componentOrder (edgeGraph (leafCutEdges G v)) C + 1 = Fintype.card V := by
  classical
  let F := edgeGraph (leafCutEdges G v)
  letI : Fintype F.ConnectedComponent := Fintype.ofFinite _
  let C := F.connectedComponentMk v
  have hC : componentOrder F C = 1 := leafCutEdges_componentOrder G v
  have hcard : Fintype.card F.ConnectedComponent = 2 := leafCut_component_count G hG v hv
  have herase : ((univ : Finset F.ConnectedComponent).erase C).card = 1 := by
    rw [Finset.card_erase_of_mem (mem_univ C), Finset.card_univ, hcard]
  obtain ⟨D,hD⟩ := Finset.card_eq_one.mp herase
  have hDC : D ≠ C := by
    have hm : D ∈ (univ : Finset F.ConnectedComponent).erase C := by rw [hD]; simp
    exact (mem_erase.mp hm).1
  have hall : (univ : Finset F.ConnectedComponent) = {C,D} := by
    have h := insert_erase (mem_univ C : C ∈ (univ : Finset F.ConnectedComponent))
    simpa [hD] using h.symm
  have hsum := sum_component_orders F
  rw [hall] at hsum
  have hCD : C ∉ ({D} : Finset F.ConnectedComponent) := by simpa using hDC.symm
  rw [sum_insert hCD, sum_singleton, hC] at hsum
  refine ⟨D, ?_⟩
  change componentOrder F D + 1 = Fintype.card V
  omega

end StableColoringBridge

open SimpleGraph Finset
open scoped Classical

namespace StableColoringBridge

variable {V : Type*} [Fintype V] [LinearOrder V]

theorem codimOneCount_eq_leafCount (G : SimpleGraph V) (hG : G.IsTree)
    (hn : 4 ≤ Fintype.card V) : codimOneCount G = SpiderRecognition.leafCount G := by
  classical
  unfold codimOneCount SpiderRecognition.leafCount
  symm
  apply Finset.card_bij (fun v (_ : v ∈ univ.filter (fun v => G.degree v = 1)) =>
    leafCutEdges G v)
  · intro v hv
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (leafCutEdges_subset G v), ?_⟩
    obtain ⟨C,hC⟩ := leafCut_has_codim_one G hG v (mem_filter.mp hv).2
    exact ⟨C, by omega⟩
  · intro v hv w hw heq
    exact leafCutEdges_injective_on_leaves G hG (by omega) (mem_filter.mp hv).2 heq
  · intro t ht
    obtain ⟨C,hC⟩ := (mem_filter.mp ht).2
    obtain ⟨v,hv,heq⟩ := codim_one_subset_is_leaf_cut G hG hn t
      (mem_powerset.mp (mem_filter.mp ht).1) ⟨C,by omega⟩
    exact ⟨v, mem_filter.mpr ⟨mem_univ v,hv⟩, heq.symm⟩

theorem forestRational_leaf_count_eq {W : Type*} [Fintype W] [LinearOrder W]
    (G : SimpleGraph V) (H : SimpleGraph W) (hG : G.IsTree) (hH : H.IsTree)
    (hn : 4 ≤ Fintype.card V) (hc : Fintype.card V = Fintype.card W)
    (heq : forestRational G = forestRational H) :
    SpiderRecognition.leafCount G = SpiderRecognition.leafCount H := by
  calc
    _ = codimOneCount G := (codimOneCount_eq_leafCount G hG hn).symm
    _ = codimOneCount H := codimOneCount_eq_of_forestRational_eq G H hG hH hn hc heq
    _ = _ := codimOneCount_eq_leafCount H hH (by omega)

end StableColoringBridge

namespace SpiderAux

open SimpleGraph

def model {A : Type*} (a : A → ℕ) : SimpleGraph (Option (Σ i, Fin (a i))) :=
  SimpleGraph.fromRel (fun u v =>
    (∃ (i : A) (p : Fin (a i)), p.val = 0 ∧ u = none ∧ v = some ⟨i,p⟩) ∨
    (∃ (i : A) (p q : Fin (a i)), p.val + 1 = q.val ∧ u = some ⟨i,p⟩ ∧ v = some ⟨i,q⟩))

def iso_of_bijective_hom_to_tree {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : V ≃ W)
    (hG : G.Connected) (hH : H.IsTree)
    (hmap : ∀ ⦃v w⦄, G.Adj v w → H.Adj (e v) (e w)) : G ≃g H := by
  have hle : G ≤ H.comap e := hmap
  have ht : (H.comap e).IsTree := (SimpleGraph.Iso.comap e H).isTree_iff.mpr hH
  have hrev : H.comap e ≤ G := (isTree_iff_minimal_connected.mp ht).2 hG hle
  exact { e with map_rel_iff' := fun {_ _} => ⟨fun h => hrev h, fun h => hle h⟩ }

theorem model_connected {A : Type*} (a : A → ℕ) : (model a).Connected := by
  apply (connected_iff_exists_forall_reachable (model a)).mpr
  refine ⟨none, ?_⟩
  intro v
  cases v with
  | none => exact Reachable.rfl
  | some z =>
    rcases z with ⟨i, p⟩
    rcases p with ⟨j, hj⟩
    induction j with
    | zero =>
      apply Adj.reachable
      apply (SimpleGraph.fromRel_adj _ _ _).mpr
      refine ⟨by simp, Or.inl (Or.inl ?_)⟩
      exact ⟨i, ⟨0, hj⟩, rfl, rfl, rfl⟩
    | succ j ih =>
      have hj' : j < a i := by omega
      apply (ih hj').trans
      apply Adj.reachable
      apply (SimpleGraph.fromRel_adj _ _ _).mpr
      refine ⟨?_, Or.inl (Or.inr ?_)⟩
      · intro heq
        have heq' := congrArg (fun z : Option (Σ i, Fin (a i)) =>
          z.elim 0 (fun z => z.2.val)) heq
        change j = j + 1 at heq'
        omega
      · exact ⟨i, ⟨j, hj'⟩, ⟨j+1, hj⟩, rfl, rfl, rfl⟩

end SpiderAux

namespace SpiderAux

open SimpleGraph

open Finset
open scoped Classical

variable {V : Type} [Fintype V]

private lemma path_getVert_inj {T : SimpleGraph V} {c v : V} {p : T.Walk c v} (hp : p.IsPath)
    {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length) (heq : p.getVert i = p.getVert j) :
    i = j := by
  have hi' : i < p.support.length := by rw [Walk.length_support]; omega
  have hj' : j < p.support.length := by rw [Walk.length_support]; omega
  rw [Walk.getVert_eq_support_getElem p hi, Walk.getVert_eq_support_getElem p hj] at heq
  exact (List.Nodup.getElem_inj_iff hp.support_nodup).mp heq

private lemma spider_paths_prefix {T : SimpleGraph V} (c : V)
    (hdeg : ∀ v, v ≠ c → (T.neighborSet v).ncard ≤ 2)
    {v w : V} {pv : T.Walk c v} {pw : T.Walk c w}
    (hpv : pv.IsPath) (hpw : pw.IsPath)
    (hsnd : pv.snd = pw.snd) :
    ∀ i : ℕ, i ≤ pv.length → i ≤ pw.length → pv.getVert i = pw.getVert i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hiv hiw
    rcases i with _ | _ | j
    · simp
    · exact hsnd
    · have hprev : pv.getVert j = pw.getVert j := ih j (by omega) (by omega) (by omega)
      have hcurr : pv.getVert (j + 1) = pw.getVert (j + 1) :=
        ih (j + 1) (by omega) (by omega) (by omega)
      set x := pv.getVert (j + 1)
      have hx_ne_c : x ≠ c := by
        intro hxc
        have h0 : pv.getVert (j + 1) = pv.getVert 0 := by simp [x, hxc]
        have := path_getVert_inj hpv (by omega) (by omega) h0
        omega
      have hadj_prev : T.Adj x (pv.getVert j) := (pv.adj_getVert_succ (by omega)).symm
      have hadj_v : T.Adj x (pv.getVert (j + 2)) := pv.adj_getVert_succ (by omega)
      have hadj_w : T.Adj x (pw.getVert (j + 2)) := by
        rw [hcurr]
        exact pw.adj_getVert_succ (by omega)
      have hne_v : pv.getVert (j + 2) ≠ pv.getVert j := fun h => by
        have := path_getVert_inj hpv (by omega) (by omega) h; omega
      have hne_w : pw.getVert (j + 2) ≠ pv.getVert j := fun h => by
        rw [hprev] at h
        have := path_getVert_inj hpw (by omega) (by omega) h; omega
      by_contra hvw
      let S3 : Finset V := {pv.getVert j, pv.getVert (j + 2), pw.getVert (j + 2)}
      have hS3_card : S3.card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hvw]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hne_v.symm, hne_w.symm⟩
      have hsub : (S3 : Set V) ⊆ T.neighborSet x := by
        intro y hy
        simp only [S3, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hy
        rcases hy with rfl | rfl | rfl
        · exact hadj_prev
        · exact hadj_v
        · exact hadj_w
      have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_coe_finset, hS3_card] at hle
      have h2 := hdeg x hx_ne_c
      omega

theorem exists_arm_model (T : SimpleGraph V) (hT : T.IsTree) (c : V)
    (hdeg : ∀ v, v ≠ c → (T.neighborSet v).ncard ≤ 2) :
    ∃ a : {u : V // T.Adj c u} → ℕ,
      (∀ u, 0 < a u) ∧ Nonempty (model a ≃g T) := by
  let A := {u : V // T.Adj c u}
  
  have hex : ∀ v : V, ∃ p : T.Walk c v, p.IsPath := fun v => (hT.existsUnique_path c v).exists
  let p : (v : V) → T.Walk c v := fun v => Classical.choose (hex v)
  have hp : ∀ v : V, (p v).IsPath := fun v => Classical.choose_spec (hex v)
  have hp_uniq : ∀ {v : V} (q : T.Walk c v), q.IsPath → q = p v := fun q hq =>
    (hT.existsUnique_path c _).unique hq (hp _)
  have hp_nil : p c = Walk.nil := (hp_uniq Walk.nil Walk.IsPath.nil).symm
  have hlen_pos : ∀ {v : V}, v ≠ c → 1 ≤ (p v).length := by
    intro v hv
    by_contra h0
    have hlen0 : (p v).length = 0 := by omega
    have hnil := Walk.eq_of_length_eq_zero hlen0
    exact hv hnil.symm
  have hadj_snd : ∀ {v : V} (hv : v ≠ c), T.Adj c (p v).snd := fun {v} hv =>
    (p v).adj_snd (Walk.not_nil_of_ne hv.symm)
  let arm : (v : V) → v ≠ c → A := fun v hv => ⟨(p v).snd, hadj_snd hv⟩
  
  
  have htake : ∀ (v : V) (hv : v ≠ c) (d : ℕ) (hd1 : 1 ≤ d) (hd2 : d ≤ (p v).length),
      let w := (p v).getVert d
      ∃ hw : w ≠ c, (p w).length = d ∧ arm w hw = arm v hv := by
    intro v hv d hd1 hd2
    set w := (p v).getVert d
    have hw_mem : w ∈ (p v).support := Walk.getVert_mem_support (p v) d
    have hw_ne_c : w ≠ c := by
      intro hwc
      have h0 : (p v).getVert d = (p v).getVert 0 := by simp [w, hwc]
      have := path_getVert_inj (hp v) hd2 (by omega) h0
      omega
    let q : T.Walk c w := (p v).takeUntil w hw_mem
    have hq_path : q.IsPath := (hp v).takeUntil hw_mem
    have hq_eq : q = p w := hp_uniq q hq_path
    have hq_len : q.length = d := by
      have h1 : (p v).getVert q.length = w := (p v).getVert_length_takeUntil hw_mem
      have h2 : q.length ≤ (p v).length := Walk.length_takeUntil_le_length (p v) hw_mem
      exact path_getVert_inj (hp v) h2 hd2 h1
    have hq_snd : q.snd = (p v).snd := by
      have h1 : 1 ≤ q.length := by omega
      have := (p v).getVert_takeUntil hw_mem h1
      simpa [q] using this
    refine ⟨hw_ne_c, hq_eq ▸ hq_len, Subtype.ext ?_⟩
    simpa [arm, hq_eq] using hq_snd
  
  let armSet : A → Finset V := fun u => Finset.univ.filter fun v => ∃ hv : v ≠ c, arm v hv = u
  let armLen : A → ℕ := fun u => (armSet u).card
  
  have hlen_inj : ∀ (u : A) {v w : V}, v ∈ armSet u → w ∈ armSet u →
      (p v).length = (p w).length → v = w := by
    intro u v w hv hw hlen
    obtain ⟨hv_ne, hv_arm⟩ := (Finset.mem_filter.mp hv).2
    obtain ⟨hw_ne, hw_arm⟩ := (Finset.mem_filter.mp hw).2
    have hsnd : (p v).snd = (p w).snd := congrArg Subtype.val (hv_arm.trans hw_arm.symm)
    have hpre := spider_paths_prefix c hdeg (hp v) (hp w) hsnd (p v).length le_rfl (by omega)
    have hv_end : (p v).getVert (p v).length = v := Walk.getVert_length (p v)
    have hw_end : (p w).getVert (p v).length = w := by rw [hlen]; exact Walk.getVert_length (p w)
    exact hv_end.symm.trans (hpre.trans hw_end)
  
  have hlen_le_armLen : ∀ (u : A) {v : V}, v ∈ armSet u → (p v).length ≤ armLen u := by
    intro u v hv
    obtain ⟨hv_ne, hv_arm⟩ := (Finset.mem_filter.mp hv).2
    have hsub : (Finset.Icc 1 (p v).length).image (fun d => (p v).getVert d) ⊆ armSet u := by
      intro w hw
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hw
      rw [Finset.mem_Icc] at hd
      obtain ⟨hw_ne, _, hw_arm⟩ := htake v hv_ne d hd.1 hd.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_ne, hw_arm.trans hv_arm⟩
    have hinj : Set.InjOn (fun d => (p v).getVert d) (Finset.Icc 1 (p v).length : Set ℕ) := by
      intro i hi j hj heq
      simp only [Finset.coe_Icc, Set.mem_Icc] at hi hj
      exact path_getVert_inj (hp v) hi.2 hj.2 heq
    calc (p v).length
        = (Finset.Icc 1 (p v).length).card := by simp
      _ = ((Finset.Icc 1 (p v).length).image (fun d => (p v).getVert d)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (armSet u).card := Finset.card_le_card hsub
  
  have hex_vert : ∀ (u : A) (d : ℕ), 1 ≤ d → d ≤ armLen u →
      ∃ v ∈ armSet u, (p v).length = d := by
    intro u d hd1 hd2
    have hne : (armSet u).Nonempty := Finset.card_pos.mp (by dsimp [armLen] at hd2; omega)
    obtain ⟨vmax, hvmax_mem, hvmax_max⟩ :=
      Finset.exists_max_image (armSet u) (fun v => (p v).length) hne
    have hmax_ge : armLen u ≤ (p vmax).length := by
      have hsub : (armSet u).image (fun v => (p v).length) ⊆ Finset.Icc 1 (p vmax).length := by
        intro k hk
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hk
        obtain ⟨hw_ne, _⟩ := (Finset.mem_filter.mp hw).2
        exact Finset.mem_Icc.mpr ⟨hlen_pos hw_ne, hvmax_max w hw⟩
      have hinj : Set.InjOn (fun v => (p v).length) (armSet u : Set V) :=
        fun x hx y hy h => hlen_inj u hx hy h
      calc armLen u
          = ((armSet u).image (fun v => (p v).length)).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.Icc 1 (p vmax).length).card := Finset.card_le_card hsub
        _ = (p vmax).length := by simp
    obtain ⟨hvmax_ne, hvmax_arm⟩ := (Finset.mem_filter.mp hvmax_mem).2
    obtain ⟨hw_ne, hw_len, hw_arm⟩ := htake vmax hvmax_ne d hd1 (le_trans hd2 hmax_ge)
    exact ⟨(p vmax).getVert d,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_ne, hw_arm.trans hvmax_arm⟩, hw_len⟩
  
  let vert : (u : A) → (d : ℕ) → 1 ≤ d → d ≤ armLen u → V :=
    fun u d h1 h2 => Classical.choose (hex_vert u d h1 h2)
  have hvert_mem : ∀ u d h1 h2, vert u d h1 h2 ∈ armSet u :=
    fun u d h1 h2 => (Classical.choose_spec (hex_vert u d h1 h2)).1
  have hvert_len : ∀ u d h1 h2, (p (vert u d h1 h2)).length = d :=
    fun u d h1 h2 => (Classical.choose_spec (hex_vert u d h1 h2)).2
  
  have hdist_same : ∀ (u : A) (d₁ d₂ : ℕ) (h1 : 1 ≤ d₁) (h2 : d₁ ≤ armLen u)
      (h3 : 1 ≤ d₂) (h4 : d₂ ≤ armLen u),
      T.dist (vert u d₁ h1 h2) (vert u d₂ h3 h4) ≤ Nat.dist d₁ d₂ := by
    intro u d₁ d₂ h1 h2 h3 h4
    set v₁ := vert u d₁ h1 h2
    set v₂ := vert u d₂ h3 h4
    have hv₁_len : (p v₁).length = d₁ := hvert_len u d₁ h1 h2
    have hv₂_len : (p v₂).length = d₂ := hvert_len u d₂ h3 h4
    obtain ⟨_, hv₁_arm⟩ := (Finset.mem_filter.mp (hvert_mem u d₁ h1 h2)).2
    obtain ⟨_, hv₂_arm⟩ := (Finset.mem_filter.mp (hvert_mem u d₂ h3 h4)).2
    have hsnd : (p v₁).snd = (p v₂).snd := congrArg Subtype.val (hv₁_arm.trans hv₂_arm.symm)
    by_cases hle : d₁ ≤ d₂
    · have hpre : (p v₂).getVert d₁ = v₁ := by
        have := spider_paths_prefix c hdeg (hp v₁) (hp v₂) hsnd d₁ (by omega) (by omega)
        rw [← this, ← hv₁_len, Walk.getVert_length]
      let q : T.Walk v₁ v₂ := ((p v₂).drop d₁).copy hpre rfl
      have hq_len : q.length = d₂ - d₁ := by
        simp [q, hv₂_len]
      have hle_dist := SimpleGraph.dist_le q
      rw [hq_len] at hle_dist
      have : Nat.dist d₁ d₂ = d₂ - d₁ := by rw [Nat.dist_eq_max_sub_min]; omega
      omega
    · have hpre : (p v₁).getVert d₂ = v₂ := by
        have := spider_paths_prefix c hdeg (hp v₁) (hp v₂) hsnd d₂ (by omega) (by omega)
        rw [this, ← hv₂_len, Walk.getVert_length]
      let q : T.Walk v₂ v₁ := ((p v₁).drop d₂).copy hpre rfl
      have hq_len : q.length = d₁ - d₂ := by
        simp [q, hv₁_len]
      have hle_dist := SimpleGraph.dist_le q
      rw [SimpleGraph.dist_comm, hq_len] at hle_dist
      have : Nat.dist d₁ d₂ = d₁ - d₂ := by rw [Nat.dist_eq_max_sub_min]; omega
      omega

  have hpos : ∀ u : A, 0 < armLen u := by
    intro u
    have hu : u.val ≠ c := u.property.ne.symm
    have hpu : p u.val = u.property.toWalk :=
      (hp_uniq u.property.toWalk (Walk.IsPath.of_adj u.property)).symm
    have harm : arm u.val hu = u := by
      apply Subtype.ext
      simp [arm, hpu, Adj.toWalk]
    exact Finset.card_pos.mpr ⟨u.val, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hu, harm⟩⟩
  let f : Option (Σ u : A, Fin (armLen u)) → V := fun z =>
    match z with
    | none => c
    | some ⟨u, j⟩ => vert u (j.val + 1) (by omega) (by omega)
  have hf_ne : ∀ z, f (some z) ≠ c := by
    rintro ⟨u, j⟩
    exact ((Finset.mem_filter.mp (hvert_mem u (j.val+1) (by omega) (by omega))).2).1
  have hf_len : ∀ z, (p (f (some z))).length = z.2.val + 1 := by
    rintro ⟨u, j⟩
    exact hvert_len u (j.val+1) (by omega) (by omega)
  have hf_arm : ∀ z, arm (f (some z)) (hf_ne z) = z.1 := by
    rintro ⟨u, j⟩
    exact ((Finset.mem_filter.mp (hvert_mem u (j.val+1) (by omega) (by omega))).2).2
  have hfi : Function.Injective f := by
    intro x y hxy
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some y => exact False.elim ((hf_ne y) hxy.symm)
    | some x =>
      cases y with
      | none => exact False.elim ((hf_ne x) hxy)
      | some y =>
        have hu : x.1 = y.1 := by
          apply Subtype.ext
          exact (congrArg Subtype.val (hf_arm x)).symm.trans
            ((congrArg (fun v => (p v).snd) hxy).trans
              (congrArg Subtype.val (hf_arm y)))
        have hv : x.2.val = y.2.val := by
          have he := congrArg (fun v => (p v).length) hxy
          rw [hf_len, hf_len] at he
          omega
        rcases x with ⟨u, j⟩
        rcases y with ⟨v, k⟩
        dsimp only at hu hv
        subst v
        have hk : j = k := Fin.ext hv
        subst k
        rfl
  have hfs : Function.Surjective f := by
    intro v
    by_cases hvc : v = c
    · exact ⟨none, hvc.symm⟩
    · let u := arm v hvc
      have hv_mem : v ∈ armSet u :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvc, rfl⟩
      have hd1 : 1 ≤ (p v).length := hlen_pos hvc
      have hd2 : (p v).length ≤ armLen u := hlen_le_armLen u hv_mem
      let j : Fin (armLen u) := ⟨(p v).length - 1, by omega⟩
      refine ⟨some ⟨u, j⟩, ?_⟩
      have hvf : f (some ⟨u,j⟩) ∈ armSet u :=
        hvert_mem u (j.val+1) (by omega) (by omega)
      apply hlen_inj u hvf hv_mem
      rw [hf_len ⟨u,j⟩]
      dsimp [j]
      omega
  have hdist_adj : ∀ {x y : V}, x ≠ y → T.dist x y ≤ 1 → T.Adj x y := by
    intro x y hne hle
    have hne0 := dist_ne_zero_iff_ne_and_reachable.mpr ⟨hne, hT.connected x y⟩
    apply dist_eq_one_iff_adj.mp
    omega
  have hmap : ∀ ⦃x y⦄, (model armLen).Adj x y → T.Adj (f x) (f y) := by
    intro x y hxy
    have hne : f x ≠ f y := fun he => hxy.1 (hfi he)
    have one : ∀ x y,
        ((∃ (u : A) (j : Fin (armLen u)), j.val = 0 ∧ x = none ∧ y = some ⟨u,j⟩) ∨
         (∃ (u : A) (j k : Fin (armLen u)), j.val + 1 = k.val ∧
            x = some ⟨u,j⟩ ∧ y = some ⟨u,k⟩)) →
        f x ≠ f y → T.Adj (f x) (f y) := by
      intro x y hrel hne
      apply hdist_adj hne
      rcases hrel with ⟨u,j,hj,rfl,rfl⟩ | ⟨u,j,k,hjk,rfl,rfl⟩
      · have hd := SimpleGraph.dist_le (p (f (some ⟨u,j⟩)))
        have hl : (p (f (some ⟨u,j⟩))).length = j.val + 1 := hf_len ⟨u,j⟩
        change T.dist c (f (some ⟨u,j⟩)) ≤ 1
        calc
          T.dist c (f (some ⟨u,j⟩)) ≤ (p (f (some ⟨u,j⟩))).length := hd
          _ = j.val + 1 := hl
          _ = 1 := by rw [hj]
      · have hd := hdist_same u (j.val+1) (k.val+1) (by omega) (by omega)
          (by omega) (by omega)
        have hnat : Nat.dist (j.val+1) (k.val+1) = 1 := by
          rw [Nat.dist_eq_max_sub_min]
          omega
        simpa only [f, hnat] using hd
    rcases hxy.2 with hfwd | hbwd
    · exact one x y hfwd hne
    · exact (one y x hbwd hne.symm).symm
  let e : Option (Σ u : A, Fin (armLen u)) ≃ V := Equiv.ofBijective f ⟨hfi,hfs⟩
  exact ⟨armLen, hpos, ⟨iso_of_bijective_hom_to_tree e (model_connected armLen) hT hmap⟩⟩

def model_reindex_equiv {A B : Type*} (e : A ≃ B) (a : B → ℕ) :
    Option (Σ i : A, Fin (a (e i))) ≃ Option (Σ i : B, Fin (a i)) :=
  Equiv.optionCongr (Equiv.sigmaCongrLeft (β := fun i : B => Fin (a i)) e)

theorem model_reindex_adj {A B : Type*} (e : A ≃ B) (a : B → ℕ)
    {x y : Option (Σ i : A, Fin (a (e i)))}
    (hxy : (model (a ∘ e)).Adj x y) :
    (model a).Adj (model_reindex_equiv e a x) (model_reindex_equiv e a y) := by
  refine ⟨fun he => hxy.1 ((model_reindex_equiv e a).injective he), ?_⟩
  rcases hxy.2 with (⟨i,p,hp,rfl,rfl⟩ | ⟨i,p,q,hpq,rfl,rfl⟩) |
    (⟨i,p,hp,rfl,rfl⟩ | ⟨i,p,q,hpq,rfl,rfl⟩)
  · exact Or.inl (Or.inl ⟨e i,p,hp,rfl,rfl⟩)
  · exact Or.inl (Or.inr ⟨e i,p,q,hpq,rfl,rfl⟩)
  · exact Or.inr (Or.inl ⟨e i,p,hp,rfl,rfl⟩)
  · exact Or.inr (Or.inr ⟨e i,p,q,hpq,rfl,rfl⟩)

theorem exists_sorted_arm_model (T : SimpleGraph V) (hT : T.IsTree) (c : V)
    (hdeg : ∀ v, v ≠ c → (T.neighborSet v).ncard ≤ 2)
    (r : ℕ) (hr : (T.neighborSet c).ncard = r) :
    ∃ b : Fin r → ℕ, Monotone b ∧ (∀ i, 0 < b i) ∧ Nonempty (T ≃g model b) := by
  classical
  obtain ⟨a,hpos,⟨f⟩⟩ := exists_arm_model T hT c hdeg
  let A := {u : V // T.Adj c u}
  have hcard : Fintype.card A = r := by
    change Fintype.card (T.neighborSet c) = r
    rw [Set.fintypeCard_eq_ncard, hr]
  let e₀ : Fin r ≃ A := (Fintype.equivFinOfCardEq hcard).symm
  let b₀ : Fin r → ℕ := a ∘ e₀
  let e : Fin r ≃ A := (Tuple.sort b₀).trans e₀
  let b : Fin r → ℕ := a ∘ e
  have hm : Monotone b := Tuple.monotone_sort b₀
  let E : Option (Σ i : Fin r, Fin (b i)) ≃ V :=
    (model_reindex_equiv e a).trans f.toEquiv
  have hmap : ∀ ⦃x y⦄, (model b).Adj x y → T.Adj (E x) (E y) := by
    intro x y hxy
    exact f.toHom.map_adj (model_reindex_adj e a hxy)
  exact ⟨b,hm,fun i => hpos (e i),
    ⟨(iso_of_bijective_hom_to_tree E (model_connected b) hT hmap).symm⟩⟩

theorem exists_sorted_arm_model_degree (T : SimpleGraph V) [DecidableRel T.Adj]
    (hT : T.IsTree) (c : V) (r : ℕ) (hr : T.degree c = r)
    (hdeg : ∀ v, v ≠ c → T.degree v ≤ 2) :
    ∃ b : Fin r → ℕ, Monotone b ∧ (∀ i, 0 < b i) ∧ Nonempty (T ≃g model b) := by
  classical
  apply exists_sorted_arm_model T hT c ?_ r ?_
  · intro v hv
    have hn : (T.neighborSet v).ncard = T.degree v :=
      (Set.fintypeCard_eq_ncard _).symm.trans (T.card_neighborSet_eq_degree _)
    rw [hn]
    exact hdeg v hv
  · have hn : (T.neighborSet c).ncard = T.degree c :=
      (Set.fintypeCard_eq_ncard _).symm.trans (T.card_neighborSet_eq_degree _)
    exact hn.trans hr

end SpiderAux

open Finset SimpleGraph
open scoped Classical

namespace SpiderAux

theorem model_adj_none_some {A : Type*} (a : A → ℕ) (i : A) (p : Fin (a i)) :
    (model a).Adj none (some ⟨i, p⟩) ↔ p.val = 0 := by
  constructor
  · intro h
    rcases (SimpleGraph.fromRel_adj _ _ _).mp h with ⟨_, h | h⟩
    · rcases h with h | h
      · rcases h with ⟨j, q, hq, _, heq⟩
        cases Option.some.inj heq
        exact hq
      · rcases h with ⟨j, q, s, _, heq, _⟩
        cases heq
    · rcases h with h | h
      · rcases h with ⟨j, q, _, heq, _⟩
        cases heq
      · rcases h with ⟨j, q, s, _, _, heq⟩
        cases heq
  · intro hp
    apply (SimpleGraph.fromRel_adj _ _ _).mpr
    exact ⟨by simp, Or.inl (Or.inl ⟨i, p, hp, rfl, rfl⟩)⟩

theorem model_hub_degree {A : Type*} [Fintype A] (a : A → ℕ)
    (ha : ∀ i, 0 < a i) : (model a).degree none = Fintype.card A := by
  classical
  let f : A → (model a).neighborSet none := fun i =>
    ⟨some ⟨i, ⟨0, ha i⟩⟩, (model_adj_none_some a i ⟨0, ha i⟩).mpr rfl⟩
  have hinj : Function.Injective f := by
    intro i j hij
    have hsig := Option.some.inj (congrArg Subtype.val hij)
    exact congrArg Sigma.fst hsig
  have hsurj : Function.Surjective f := by
    rintro ⟨v, hv⟩
    cases v with
    | none => exact ((model a).irrefl hv).elim
    | some z =>
      rcases z with ⟨i, p⟩
      have hp := (model_adj_none_some a i p).mp hv
      refine ⟨i, Subtype.ext ?_⟩
      change (some ⟨i, ⟨0, ha i⟩⟩ : Option (Σ i, Fin (a i))) = some ⟨i, p⟩
      congr 2
      apply Fin.ext
      exact hp.symm
  rw [← SimpleGraph.card_neighborSet_eq_degree]
  exact (Fintype.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)).symm

noncomputable def modelPrev {A : Type*} (a : A → ℕ) (i : A) (p : Fin (a i)) :
    Option (Σ i, Fin (a i)) :=
  if h : p.val = 0 then none else some ⟨i, ⟨p.val - 1, by omega⟩⟩

noncomputable def modelNext {A : Type*} (a : A → ℕ) (i : A) (p : Fin (a i)) :
    Option (Σ i, Fin (a i)) :=
  if h : p.val + 1 < a i then some ⟨i, ⟨p.val + 1, h⟩⟩ else none

theorem model_neighbor_two_cases {A : Type*} (a : A → ℕ) (i : A) (p : Fin (a i))
    (v : Option (Σ i, Fin (a i))) (hv : (model a).Adj (some ⟨i, p⟩) v) :
    v = modelPrev a i p ∨ v = modelNext a i p := by
  rcases (SimpleGraph.fromRel_adj _ _ _).mp hv with ⟨_, h | h⟩
  · rcases h with h | h
    · rcases h with ⟨j, q, _, heq, _⟩
      cases heq
    · rcases h with ⟨j, q, s, hqs, heq, hv⟩
      cases Option.some.inj heq
      right
      rw [hv]
      have hnext : p.val + 1 < a i := by omega
      simp only [modelNext, dif_pos hnext]
      congr 2
      apply Fin.ext
      exact hqs.symm
  · rcases h with h | h
    · rcases h with ⟨j, q, hq, hv, heq⟩
      cases Option.some.inj heq
      left
      rw [hv]
      simp [modelPrev, hq]
    · rcases h with ⟨j, q, s, hqs, hv, heq⟩
      cases Option.some.inj heq
      left
      rw [hv]
      have hpzero : p.val ≠ 0 := by omega
      simp only [modelPrev, dif_neg hpzero]
      congr 2
      apply Fin.ext
      change q.val = p.val - 1
      omega

theorem model_arm_degree_le_two {A : Type*} [Fintype A] (a : A → ℕ)
    (i : A) (p : Fin (a i)) : (model a).degree (some ⟨i, p⟩) ≤ 2 := by
  classical
  have hsub : (model a).neighborFinset (some ⟨i, p⟩) ⊆
      {modelPrev a i p, modelNext a i p} := by
    intro v hv
    have h := model_neighbor_two_cases a i p v (by simpa using hv)
    simpa using h
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

end SpiderAux

open Finset SimpleGraph
open scoped Classical

namespace SpiderRecognition

theorem model_presentation_degree {V : Type*} [Fintype V]
    (G : SimpleGraph V) (r : ℕ) (a : Fin r → ℕ)
    (ha : ∀ i, 0 < a i) (e : G ≃g SpiderAux.model a) :
    ∃ c : V, G.degree c = r ∧ ∀ v, v ≠ c → G.degree v ≤ 2 := by
  classical
  let c : V := e.symm none
  refine ⟨c, ?_, ?_⟩
  · calc
      G.degree c = (SpiderAux.model a).degree (e c) := (e.degree_eq c).symm
      _ = r := by
        simp only [c, e.apply_symm_apply]
        simpa using SpiderAux.model_hub_degree a ha
  · intro v hv
    have hnone : e v ≠ none := by
      intro h
      apply hv
      simpa [c] using congrArg e.symm h
    calc
      G.degree v = (SpiderAux.model a).degree (e v) := (e.degree_eq v).symm
      _ ≤ 2 := by
        cases heq : e v with
        | none => exact (hnone heq).elim
        | some z =>
          rcases z with ⟨i, p⟩
          exact SpiderAux.model_arm_degree_le_two a i p

/-- The order and edge count recovered from the rational function determine
the component count even when neither forest is connected. -/
theorem componentCount_eq {V W : Type*} [Fintype V] [Fintype W]
    [LinearOrder V] [LinearOrder W] (G : SimpleGraph V) (H : SimpleGraph W)
    (hG : G.IsAcyclic) (hH : H.IsAcyclic)
    (hF : StableColoringBridge.forestRational G = StableColoringBridge.forestRational H) :
    Nat.card G.ConnectedComponent = Nat.card H.ConnectedComponent := by
  classical
  let : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let : Fintype H.ConnectedComponent := Fintype.ofFinite _
  have hv := StableColoringBridge.forestRational_order G H hG hH hF
  have he := StableColoringBridge.forestRational_edge_count_eq G H hG hH hF
  rw [StableColoringBridge.orderedEdges_card, StableColoringBridge.orderedEdges_card] at he
  have eG := StableColoringBridge.forest_euler G hG
  have eH := StableColoringBridge.forest_euler H hH
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  omega

/-- A forest matching the coloring counts of a tree with one branching vertex
is a spider with the same number of arms.
No arm presentation or additional bound on the order is needed. -/
theorem recoverArms {V W : Type} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (hG : G.IsTree) (hforest : H.IsAcyclic)
    (r : ℕ) (hr : 3 ≤ r) (c : V) (hc : G.degree c = r)
    (hother : ∀ v, v ≠ c → G.degree v ≤ 2)
    (counts : ∀ d, Nat.card {f : G.Coloring (Fin (d + 1)) //
        (∑ v, (f v).val) + 1 = d} =
      Nat.card {f : H.Coloring (Fin (d + 1)) // (∑ w, (f w).val) + 1 = d}) :
    ∃ b : Fin r → ℕ, Monotone b ∧ (∀ i, 0 < b i) ∧
      Nonempty (H ≃g SpiderAux.model b) := by
  classical
  let : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  let : LinearOrder W := LinearOrder.lift' (Fintype.equivFin W) (Fintype.equivFin W).injective
  have hF := StableColoringBridge.forestRational_eq_of_counts G H counts
  have hcard := StableColoringBridge.forestRational_order
    G H hG.isAcyclic hforest hF
  -- The hub and its distinct neighbours already give the required four vertices.
  have hfour : 4 ≤ Fintype.card V := by
    have := G.degree_lt_card_verts c
    omega
  let : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  -- Euler's identity also recovers connectedness from the coloring data.
  have hH : H.IsTree := by
    let : Fintype H.ConnectedComponent := Fintype.ofFinite _
    have hcomp := componentCount_eq G H hG.isAcyclic hforest hF
    let : Fintype G.ConnectedComponent := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcomp
    have hsingle : Fintype.card G.ConnectedComponent ≤ 1 :=
      Fintype.card_le_one_iff_subsingleton.mpr hG.connected.preconnected.subsingleton_connectedComponent
    have : Subsingleton H.ConnectedComponent :=
      Fintype.card_le_one_iff_subsingleton.mp (hcomp ▸ hsingle)
    exact { connected := { preconnected := fun _ _ => ConnectedComponent.exact (Subsingleton.elim _ _) }
            isAcyclic := hforest }
  have hleaves := StableColoringBridge.forestRational_leaf_count_eq
    G H hG hH hfour hcard hF
  have hwedges := StableColoringBridge.forestRational_wedge_count_eq
    G H hG.isAcyclic hforest hF
  obtain ⟨hl, hw⟩ := spider_has_degree_signature G hG c r hr hc hother
  rw [hleaves] at hl
  rw [hwedges, hcard] at hw
  obtain ⟨d, hd, hothers⟩ := degree_signature_recognizes_spider H hH r hr hl hw
  exact SpiderAux.exists_sorted_arm_model_degree H hH d r hd hothers

end SpiderRecognition

theorem OMA.solution : OMA.R_arxiv_2403_19573_R2.H2 := by
  classical
  intro m n G H hG hH r a hr _haMono ha _hlarge hIso counts
  obtain ⟨e⟩ := hIso
  change G ≃g SpiderAux.model a at e
  obtain ⟨c, hc, hother⟩ := SpiderRecognition.model_presentation_degree G r a ha e
  exact SpiderRecognition.recoverArms G H hG hH.isAcyclic r hr c hc hother counts
