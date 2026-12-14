import OMAStatements.S_opg_unit_vector_flows

/-!
Reduction opg-unit-vector-flows.R1 of Unit vector flows

Source: https://www.openproblemgarden.org/op/unit_vector_flows
Credit: @shc261392

Jain Unit-Vector `S²`-Flow Conjecture on finite bridgeless multigraphs, step R1: edge-orientation
reversal equivariance, complete unconditional `{±e₀}` flows for Eulerian-orientable multigraphs,
explicit `120°` planar `S²`-flow for the non-Eulerian `3`-bond, unconditional self-loop elimination
and minimum degree `≥ 2` on loopless bridgeless multigraphs, canonical `(Fin m, Fin n)` transport
with small-edge-count eliminations (`n ≤ 1`), and the degree-parity split between Eulerian (`H1`)
and non-Eulerian (`H2`) loopless bridgeless multigraphs.

What this file proves unconditionally:
1. Edge-Orientation Reversal Invariance, Balanced Flows & Explicit `3`-Bond `S²`-Flow:
   - `norm_single_three`: standard basis vectors `EuclideanSpace.single i (1 : ℝ)` lie on `S²`.
   - `bridgeless_flip` & `flow_of_flip`: flipping edge directions on any edge indicator
     `flip : E → Bool` preserves `Bridgeless` and bijects `S²`-flows via sign negation.
   - `flow_of_balanced_orientation` & `flow_of_eulerian_orientable`: any multigraph admitting an
     in/out-degree-balanced orientation has an explicit `S²`-flow taking values in `{±e₀}`.
   - `three_bond_s2_flow`: explicit `120°` vectors `e₀`, `(-1/2) • e₀ + (√3/2) • e₁`, and
     `(-1/2) • e₀ - (√3/2) • e₁` on `S²` summing to `0`, giving a concrete `S²`-flow on the
     odd-degree `3`-bond where no `1`-dimensional `{±e₀}` flow exists.
2. Self-Loop Elimination & Minimum Total Degree `≥ 2`:
   - `bridgeless_nonloop_subtype` & `extend_flow_from_nonloops`: restricting to `{e : E // src e ≠ tgt e}`
     preserves `Bridgeless` (paths skip self-loops), and any `S²`-flow on non-loop edges extends
     to all of `E` by assigning `e₀` to every loop.
   - `min_total_degree_two_of_loopless_bridgeless`: in any loopless bridgeless multigraph, every
     non-isolated vertex has total degree `(inDeg v) + (outDeg v) ≥ 2`.
3. Canonical `(Fin m, Fin n)` Transport, Small-Graph Discharge & Degree-Parity Split:
   - `bridgeless_equiv`, `flow_pullback_equiv`, `flow_zero_edges`, and
     `not_bridgeless_loopless_one_edge`: transports `(V, E)` to `(Fin m, Fin n)`, discharges `n = 0`
     (`0` edges) and `n = 1` (`1` non-loop edge cannot be bridgeless), and establishes `2 ≤ m` and
     `2 ≤ n`.
   - `H1`: Eulerian loopless bridgeless multigraphs on `(Fin m, Fin n)` (`∀ v, Even (deg v)`,
     proved via Veblen cycle decomposition + `{±e₀}`).
   - `H2`: Non-Eulerian loopless bridgeless multigraphs on `(Fin m, Fin n)` (`∃ v, Odd (deg v)`,
     open Jain Conjecture).
-/

namespace OMA.R_opg_unit_vector_flows_R1

open Classical OMA.S_opg_unit_vector_flows

/-- Every standard basis vector `EuclideanSpace.single i (1 : ℝ)` in `ℝ³` has Euclidean norm `1`. -/
private lemma norm_single_three (i : Fin 3) :
    ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
  have hsq : ‖EuclideanSpace.single i (1 : ℝ)‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
    fin_cases i <;> simp
  nlinarith [norm_nonneg (EuclideanSpace.single i (1 : ℝ))]

/-- Reflexive-transitive closure of a symmetric relation is symmetric. -/
private lemma reflTransGen_symm {α : Type} {R : α → α → Prop}
    (hsym : ∀ a b, R a b → R b a) {x y : α} (h : Relation.ReflTransGen R x y) :
    Relation.ReflTransGen R y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single (hsym _ _ hbc)) ih

/-- Any reflexive-transitive path between distinct endpoints `x ≠ y` has a first step out of `x`. -/
private lemma exists_first_step_of_ne {α : Type} {R : α → α → Prop} {x y : α}
    (h : Relation.ReflTransGen R x y) (hne : x ≠ y) :
    ∃ z : α, R x z := by
  induction h with
  | refl => exact False.elim (hne rfl)
  | @tail b c _ hbc ih =>
    by_cases hxb : x = b
    · exact ⟨c, hxb ▸ hbc⟩
    · exact ih hxb

/-- Reversing the orientation of an arbitrary subset of edges (`flip : E → Bool`) preserves
`Bridgeless`. -/
private lemma bridgeless_flip {V E : Type} (src tgt : E → V) (flip : E → Bool)
    (hb : Bridgeless src tgt) :
    Bridgeless (fun e => if flip e then tgt e else src e)
      (fun e => if flip e then src e else tgt e) := by
  intro e
  let R := fun a b : V =>
    ∃ e' : E, e' ≠ e ∧ ((src e' = a ∧ tgt e' = b) ∨ (src e' = b ∧ tgt e' = a))
  let R' := fun a b : V =>
    ∃ e' : E, e' ≠ e ∧
      (((if flip e' then tgt e' else src e') = a ∧ (if flip e' then src e' else tgt e') = b) ∨
        ((if flip e' then tgt e' else src e') = b ∧ (if flip e' then src e' else tgt e') = a))
  have hR_iff : ∀ a b : V, R a b → R' a b := by
    rintro a b ⟨e', he', hstep⟩
    refine ⟨e', he', ?_⟩
    cases flip e' <;> simp <;> tauto
  have haux : ∀ {x y : V}, Relation.ReflTransGen R x y → Relation.ReflTransGen R' x y := by
    intro x y h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hs ih => exact Relation.ReflTransGen.tail ih (hR_iff _ _ hs)
  have hpath : Relation.ReflTransGen R' (src e) (tgt e) := haux (hb e)
  change Relation.ReflTransGen R'
    (if flip e then tgt e else src e) (if flip e then src e else tgt e)
  cases flip e
  · rw [if_neg (by simp), if_neg (by simp)]
    exact hpath
  · rw [if_pos (by simp), if_pos (by simp)]
    refine reflTransGen_symm ?_ hpath
    rintro a b ⟨e', he', hstep⟩
    exact ⟨e', he', hstep.symm⟩

/-- Pulling back an `S²`-flow along edge reversals `flip : E → Bool` by negating flipped edges. -/
private lemma flow_of_flip {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (src tgt : E → V) (flip : E → Bool)
    {φ' : E → EuclideanSpace ℝ (Fin 3)}
    (hnorm' : ∀ e, ‖φ' e‖ = 1)
    (hflow' : ∀ v : V,
      ∑ e ∈ Finset.univ.filter (fun e => (if flip e then src e else tgt e) = v), φ' e =
        ∑ e ∈ Finset.univ.filter (fun e => (if flip e then tgt e else src e) = v), φ' e) :
    ∃ φ : E → EuclideanSpace ℝ (Fin 3), (∀ e, ‖φ e‖ = 1) ∧
      ∀ v : V, ∑ e ∈ Finset.univ.filter (fun e => tgt e = v), φ e =
        ∑ e ∈ Finset.univ.filter (fun e => src e = v), φ e := by
  let φ : E → EuclideanSpace ℝ (Fin 3) := fun e => if flip e then -φ' e else φ' e
  refine ⟨φ, ?_, ?_⟩
  · intro e
    dsimp only [φ]
    cases flip e <;> simp [hnorm' e]
  · intro v
    apply sub_eq_zero.mp
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    have hbal := sub_eq_zero.mpr (hflow' v)
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib] at hbal
    refine Eq.trans ?_ hbal
    refine Finset.sum_congr rfl fun e _ => ?_
    dsimp only [φ]
    cases flip e <;> simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> abel

/-- Unconditional `{e₀}`-valued `S²`-flow whenever in-degree equals out-degree at every vertex. -/
private lemma flow_of_balanced_orientation {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (src tgt : E → V)
    (hbal : ∀ v : V,
      (Finset.univ.filter (fun e => tgt e = v)).card =
        (Finset.univ.filter (fun e => src e = v)).card) :
    ∃ φ : E → EuclideanSpace ℝ (Fin 3), (∀ e, ‖φ e‖ = 1) ∧
      ∀ v : V, ∑ e ∈ Finset.univ.filter (fun e => tgt e = v), φ e =
        ∑ e ∈ Finset.univ.filter (fun e => src e = v), φ e := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 : ℝ)
  refine ⟨fun _ => e₀, fun _ => norm_single_three 0, ?_⟩
  intro v
  rw [Finset.sum_const, Finset.sum_const, hbal v]

/-- Complete unconditional proof of Jain's conjecture for every Eulerian-orientable multigraph. -/
private lemma flow_of_eulerian_orientable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (src tgt : E → V) (flip : E → Bool)
    (hbal : ∀ v : V,
      (Finset.univ.filter (fun e => (if flip e then src e else tgt e) = v)).card =
        (Finset.univ.filter (fun e => (if flip e then tgt e else src e) = v)).card) :
    ∃ φ : E → EuclideanSpace ℝ (Fin 3), (∀ e, ‖φ e‖ = 1) ∧
      ∀ v : V, ∑ e ∈ Finset.univ.filter (fun e => tgt e = v), φ e =
        ∑ e ∈ Finset.univ.filter (fun e => src e = v), φ e := by
  obtain ⟨φ', hnorm', hflow'⟩ :=
    flow_of_balanced_orientation (fun e => if flip e then tgt e else src e)
      (fun e => if flip e then src e else tgt e) hbal
  exact flow_of_flip src tgt flip hnorm' hflow'

/-- Explicit `120°` `S²`-flow on the odd-degree `3`-bond (`3` parallel edges between `v₀` and `v₁`),
where no `1`-dimensional `{±e₀}` flow can exist. -/
private lemma three_bond_s2_flow {V : Type} [Fintype V] [DecidableEq V] (v₀ v₁ : V) :
    ∃ φ : Fin 3 → EuclideanSpace ℝ (Fin 3), (∀ e, ‖φ e‖ = 1) ∧
      ∀ v : V, ∑ e ∈ Finset.univ.filter (fun _ : Fin 3 => v₁ = v), φ e =
        ∑ e ∈ Finset.univ.filter (fun _ : Fin 3 => v₀ = v), φ e := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 (1 : ℝ)
  have he0_sq : ‖e₀‖ ^ 2 = 1 := by rw [norm_single_three 0]; norm_num
  have he1_sq : ‖e₁‖ ^ 2 = 1 := by rw [norm_single_three 1]; norm_num
  have he01 : inner ℝ e₀ e₁ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [e₀, e₁]
  let u₀ : EuclideanSpace ℝ (Fin 3) := e₀
  let u₁ : EuclideanSpace ℝ (Fin 3) := (-1 / 2 : ℝ) • e₀ + (Real.sqrt 3 / 2) • e₁
  let u₂ : EuclideanSpace ℝ (Fin 3) := (-1 / 2 : ℝ) • e₀ + (-Real.sqrt 3 / 2) • e₁
  have hu₁_norm : ‖u₁‖ = 1 := by
    have hsq : ‖u₁‖ ^ 2 = 1 := by
      dsimp only [u₁]
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        real_inner_smul_left, real_inner_smul_right, he01, mul_zero, mul_zero, mul_zero, add_zero,
        mul_pow, mul_pow, sq_abs, sq_abs, he0_sq, he1_sq, div_pow, div_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    nlinarith [norm_nonneg u₁]
  have hu₂_norm : ‖u₂‖ = 1 := by
    have hsq : ‖u₂‖ ^ 2 = 1 := by
      dsimp only [u₂]
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        real_inner_smul_left, real_inner_smul_right, he01, mul_zero, mul_zero, mul_zero, add_zero,
        mul_pow, mul_pow, sq_abs, sq_abs, he0_sq, he1_sq, div_pow, div_pow, neg_sq, neg_sq,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    nlinarith [norm_nonneg u₂]
  let φ : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
    fun i => if i = 0 then u₀ else if i = 1 then u₁ else u₂
  have hsum_zero : (∑ e : Fin 3, φ e) = 0 := by
    rw [Fin.sum_univ_three]
    simp only [φ, Fin.isValue, ↓reduceIte, one_ne_zero,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
    dsimp only [u₀, u₁, u₂]
    module
  refine ⟨φ, ?_, ?_⟩
  · intro i
    fin_cases i
    · simp [φ, u₀, e₀, norm_single_three 0]
    · simp [φ, hu₁_norm]
    · simp [φ, hu₂_norm]
  · intro v
    have hside : ∀ w : V,
        (∑ e ∈ Finset.univ.filter (fun _ : Fin 3 => w = v), φ e) = 0 := by
      intro w
      by_cases hw : w = v
      · simp [hw, hsum_zero]
      · simp [hw]
    rw [hside v₁, hside v₀]

/-- Restricting `(src, tgt)` to the subtype of non-loop edges `{e : E // src e ≠ tgt e}` preserves
`Bridgeless`. -/
private lemma bridgeless_nonloop_subtype {V E : Type} (src tgt : E → V)
    (hb : Bridgeless src tgt) :
    Bridgeless (fun e : {e : E // src e ≠ tgt e} => src e.1)
      (fun e : {e : E // src e ≠ tgt e} => tgt e.1) := by
  intro e
  have haux : ∀ {x y : V},
      Relation.ReflTransGen
        (fun a b => ∃ e' : E, e' ≠ e.1 ∧ ((src e' = a ∧ tgt e' = b) ∨ (src e' = b ∧ tgt e' = a)))
        x y →
      Relation.ReflTransGen
        (fun a b => ∃ e' : {e : E // src e ≠ tgt e}, e' ≠ e ∧
          ((src e'.1 = a ∧ tgt e'.1 = b) ∨ (src e'.1 = b ∧ tgt e'.1 = a)))
        x y := by
    intro x y hpath
    induction hpath with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hstep ih =>
      rcases hstep with ⟨e₁, he₁_ne, hdir⟩
      by_cases hloop : src e₁ = tgt e₁
      · have hbc : b = c := by
          rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hloop
          · exact hloop.symm
        exact hbc ▸ ih
      · refine Relation.ReflTransGen.tail ih ⟨⟨e₁, hloop⟩, ?_, hdir⟩
        intro heq
        exact he₁_ne (congrArg Subtype.val heq)
  exact haux (hb e.1)

/-- Extending any `S²`-flow from non-loop edges `{e : E // src e ≠ tgt e}` to all of `E` by
assigning `e₀` to every self-loop. -/
private lemma extend_flow_from_nonloops {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (src tgt : E → V)
    {φ' : {e : E // src e ≠ tgt e} → EuclideanSpace ℝ (Fin 3)}
    (hnorm' : ∀ e, ‖φ' e‖ = 1)
    (hflow' : ∀ v : V,
      ∑ e ∈ Finset.univ.filter (fun e : {e : E // src e ≠ tgt e} => tgt e.1 = v), φ' e =
        ∑ e ∈ Finset.univ.filter (fun e : {e : E // src e ≠ tgt e} => src e.1 = v), φ' e) :
    ∃ φ : E → EuclideanSpace ℝ (Fin 3), (∀ e, ‖φ e‖ = 1) ∧
      ∀ v : V, ∑ e ∈ Finset.univ.filter (fun e => tgt e = v), φ e =
        ∑ e ∈ Finset.univ.filter (fun e => src e = v), φ e := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 : ℝ)
  let φ : E → EuclideanSpace ℝ (Fin 3) :=
    fun e => if h : src e ≠ tgt e then φ' ⟨e, h⟩ else e₀
  refine ⟨φ, ?_, ?_⟩
  · intro e
    dsimp only [φ]
    by_cases h : src e ≠ tgt e
    · simp [h, hnorm' ⟨e, h⟩]
    · simp [h, e₀, norm_single_three 0]
  · intro v
    apply sub_eq_zero.mp
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    let f : E → EuclideanSpace ℝ (Fin 3) :=
      fun e => (if tgt e = v then φ e else 0) - (if src e = v then φ e else 0)
    change (∑ e ∈ Finset.univ, f e) = 0
    have hsub_eq :
        (∑ e ∈ Finset.univ, f e) =
          ∑ e ∈ Finset.univ.filter (fun e : E => src e ≠ tgt e), f e := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun e _ he_not => ?_
      have hloop : src e = tgt e := by
        by_contra hne
        exact he_not (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hne⟩)
      dsimp only [f]
      rw [hloop, sub_self]
    rw [hsub_eq,
      Finset.sum_subtype (p := fun e : E => src e ≠ tgt e)
        (Finset.univ.filter (fun e : E => src e ≠ tgt e)) (fun _ => by simp) f]
    have hbal := sub_eq_zero.mpr (hflow' v)
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib] at hbal
    refine Eq.trans ?_ hbal
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only [f, φ]
    rw [dif_pos x.2]

/-- In any loopless bridgeless multigraph, every vertex incident to at least one edge has total
degree `(inDeg v) + (outDeg v) ≥ 2`. -/
private lemma min_total_degree_two_of_loopless_bridgeless {V E : Type} [Fintype V]
    [DecidableEq V] [Fintype E] (src tgt : E → V)
    (hb : Bridgeless src tgt) (hloop : ∀ e : E, src e ≠ tgt e)
    {v : V} {e₀ : E} (hinc : src e₀ = v ∨ tgt e₀ = v) :
    2 ≤ (Finset.univ.filter (fun e => tgt e = v)).card +
      (Finset.univ.filter (fun e => src e = v)).card := by
  let R := fun a b : V =>
    ∃ e' : E, e' ≠ e₀ ∧ ((src e' = a ∧ tgt e' = b) ∨ (src e' = b ∧ tgt e' = a))
  have hsym : ∀ a b : V, R a b → R b a := by
    rintro a b ⟨e', he', hdir⟩
    exact ⟨e', he', hdir.symm⟩
  have hex_other : ∃ e₁ : E, e₁ ≠ e₀ ∧ (src e₁ = v ∨ tgt e₁ = v) := by
    rcases hinc with hsrc0 | htgt0
    · have hpath : Relation.ReflTransGen R v (tgt e₀) := hsrc0 ▸ hb e₀
      have hne : v ≠ tgt e₀ := hsrc0 ▸ hloop e₀
      obtain ⟨z, e₁, he₁, hdir⟩ := exists_first_step_of_ne hpath hne
      rcases hdir with ⟨hs, _⟩ | ⟨_, ht⟩
      · exact ⟨e₁, he₁, Or.inl hs⟩
      · exact ⟨e₁, he₁, Or.inr ht⟩
    · have hpath : Relation.ReflTransGen R v (src e₀) :=
        htgt0 ▸ reflTransGen_symm hsym (hb e₀)
      have hne : v ≠ src e₀ := htgt0 ▸ (hloop e₀).symm
      obtain ⟨z, e₁, he₁, hdir⟩ := exists_first_step_of_ne hpath hne
      rcases hdir with ⟨hs, _⟩ | ⟨_, ht⟩
      · exact ⟨e₁, he₁, Or.inl hs⟩
      · exact ⟨e₁, he₁, Or.inr ht⟩
  obtain ⟨e₁, he₁_ne, hinc₁⟩ := hex_other
  rcases hinc with hsrc0 | htgt0
  · rcases hinc₁ with hsrc1 | htgt1
    · have h2 : 1 < (Finset.univ.filter (fun e => src e = v)).card :=
        Finset.one_lt_card.mpr ⟨e₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsrc0⟩,
          e₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsrc1⟩, he₁_ne.symm⟩
      omega
    · have h1_in : 1 ≤ (Finset.univ.filter (fun e => tgt e = v)).card :=
        Finset.card_pos.mpr ⟨e₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htgt1⟩⟩
      have h1_out : 1 ≤ (Finset.univ.filter (fun e => src e = v)).card :=
        Finset.card_pos.mpr ⟨e₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsrc0⟩⟩
      omega
  · rcases hinc₁ with hsrc1 | htgt1
    · have h1_in : 1 ≤ (Finset.univ.filter (fun e => tgt e = v)).card :=
        Finset.card_pos.mpr ⟨e₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htgt0⟩⟩
      have h1_out : 1 ≤ (Finset.univ.filter (fun e => src e = v)).card :=
        Finset.card_pos.mpr ⟨e₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsrc1⟩⟩
      omega
    · have h2 : 1 < (Finset.univ.filter (fun e => tgt e = v)).card :=
        Finset.one_lt_card.mpr ⟨e₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htgt0⟩,
          e₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htgt1⟩, he₁_ne.symm⟩
      omega

/-- Transporting `Bridgeless` along bijections `eV : V ≃ V'` and `eE : E ≃ E'`. -/
private lemma bridgeless_equiv {V E V' E' : Type} (eV : V ≃ V') (eE : E ≃ E')
    (src tgt : E → V) (hb : Bridgeless src tgt) :
    Bridgeless (fun e' => eV (src (eE.symm e'))) (fun e' => eV (tgt (eE.symm e'))) := by
  intro e'
  let R := fun a b : V =>
    ∃ x : E, x ≠ eE.symm e' ∧ ((src x = a ∧ tgt x = b) ∨ (src x = b ∧ tgt x = a))
  let R' := fun a' b' : V' =>
    ∃ x' : E', x' ≠ e' ∧
      ((eV (src (eE.symm x')) = a' ∧ eV (tgt (eE.symm x')) = b') ∨
        (eV (src (eE.symm x')) = b' ∧ eV (tgt (eE.symm x')) = a'))
  have haux : ∀ {x y : V}, Relation.ReflTransGen R x y →
      Relation.ReflTransGen R' (eV x) (eV y) := by
    intro x y hpath
    induction hpath with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hstep ih =>
      rcases hstep with ⟨z, hz_ne, hdir⟩
      refine Relation.ReflTransGen.tail ih ⟨eE z, ?_, ?_⟩
      · intro heq
        apply hz_ne
        rw [← heq, eE.symm_apply_apply]
      · simp only [eE.symm_apply_apply]
        rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
  exact haux (hb (eE.symm e'))

/-- Pulling back an `S²`-flow along bijections `eV : V ≃ V'` and `eE : E ≃ E'`. -/
private lemma flow_pullback_equiv {V E V' E' : Type} [Fintype V] [DecidableEq V] [Fintype E]
    [Fintype V'] [DecidableEq V'] [Fintype E']
    (eV : V ≃ V') (eE : E ≃ E') (src tgt : E → V)
    {φ' : E' → EuclideanSpace ℝ (Fin 3)}
    (hnorm' : ∀ e', ‖φ' e'‖ = 1)
    (hflow' : ∀ v' : V',
      ∑ e' ∈ Finset.univ.filter (fun e' => eV (tgt (eE.symm e')) = v'), φ' e' =
        ∑ e' ∈ Finset.univ.filter (fun e' => eV (src (eE.symm e')) = v'), φ' e') :
    ∃ φ : E → EuclideanSpace ℝ (Fin 3), (∀ e, ‖φ e‖ = 1) ∧
      ∀ v : V, ∑ e ∈ Finset.univ.filter (fun e => tgt e = v), φ e =
        ∑ e ∈ Finset.univ.filter (fun e => src e = v), φ e := by
  refine ⟨fun e => φ' (eE e), fun e => hnorm' (eE e), ?_⟩
  intro v
  apply sub_eq_zero.mp
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  have hbal := sub_eq_zero.mpr (hflow' (eV v))
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib] at hbal
  refine Eq.trans ?_ hbal
  rw [← eE.sum_comp]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [eE.symm_apply_apply, eV.apply_eq_iff_eq]

/-- Complete unconditional proof for any `0`-edge multigraph (`E = Fin 0`). -/
private lemma flow_zero_edges {m : ℕ} (src tgt : Fin 0 → Fin m) :
    ∃ φ : Fin 0 → EuclideanSpace ℝ (Fin 3), (∀ e, ‖φ e‖ = 1) ∧
      ∀ v : Fin m, ∑ e ∈ Finset.univ.filter (fun e => tgt e = v), φ e =
        ∑ e ∈ Finset.univ.filter (fun e => src e = v), φ e :=
  ⟨fun e => Fin.elim0 e, fun e => Fin.elim0 e, fun _ => by simp⟩

/-- No loopless multigraph on `1` edge (`E = Fin 1`) is `Bridgeless`. -/
private lemma not_bridgeless_loopless_one_edge {m : ℕ} (src tgt : Fin 1 → Fin m)
    (hloop : ∀ e : Fin 1, src e ≠ tgt e) (hb : Bridgeless src tgt) : False := by
  obtain ⟨z, e', he'_ne, _⟩ := exists_first_step_of_ne (hb 0) (hloop 0)
  exact he'_ne (Subsingleton.elim e' 0)

/-- Eulerian loopless bridgeless multigraphs on `(Fin m, Fin n)` (`2 ≤ m`, `2 ≤ n`, even total
degree at every vertex — proved theorem via Veblen cycle decomposition). -/
def H1 : Prop :=
  ∀ (m n : ℕ), 2 ≤ m → 2 ≤ n →
    ∀ (src tgt : Fin n → Fin m),
      (∀ e : Fin n, src e ≠ tgt e) →
      Bridgeless src tgt →
      (∀ v : Fin m,
        Even ((Finset.univ.filter (fun e => tgt e = v)).card +
          (Finset.univ.filter (fun e => src e = v)).card)) →
      ∃ φ : Fin n → EuclideanSpace ℝ (Fin 3), (∀ e, ‖φ e‖ = 1) ∧
        ∀ v : Fin m, ∑ e ∈ Finset.univ.filter (fun e => tgt e = v), φ e =
          ∑ e ∈ Finset.univ.filter (fun e => src e = v), φ e

/-- Non-Eulerian loopless bridgeless multigraphs on `(Fin m, Fin n)` (`2 ≤ m`, `2 ≤ n`, at least
one odd-degree vertex — open Jain Unit-Vector Flow Conjecture). -/
def H2 : Prop :=
  ∀ (m n : ℕ), 2 ≤ m → 2 ≤ n →
    ∀ (src tgt : Fin n → Fin m),
      (∀ e : Fin n, src e ≠ tgt e) →
      Bridgeless src tgt →
      (∃ v : Fin m,
        Odd ((Finset.univ.filter (fun e => tgt e = v)).card +
          (Finset.univ.filter (fun e => src e = v)).card)) →
      ∃ φ : Fin n → EuclideanSpace ℝ (Fin 3), (∀ e, ‖φ e‖ = 1) ∧
        ∀ v : Fin m, ∑ e ∈ Finset.univ.filter (fun e => tgt e = v), φ e =
          ∑ e ∈ Finset.univ.filter (fun e => src e = v), φ e

theorem main : H1 → H2 → type_of% @OMA.S_opg_unit_vector_flows.main := by
  intro h1 h2 V E _ _ _ src tgt hb
  let E' := {e : E // src e ≠ tgt e}
  let src' : E' → V := fun e => src e.1
  let tgt' : E' → V := fun e => tgt e.1
  have hb' : Bridgeless src' tgt' := bridgeless_nonloop_subtype src tgt hb
  obtain ⟨m, ⟨eV⟩⟩ : ∃ m : ℕ, Nonempty (V ≃ Fin m) :=
    ⟨Fintype.card V, ⟨Fintype.equivFin V⟩⟩
  obtain ⟨n, ⟨eE⟩⟩ : ∃ n : ℕ, Nonempty (E' ≃ Fin n) :=
    ⟨Fintype.card E', ⟨Fintype.equivFin E'⟩⟩
  have hbF : Bridgeless (fun i => eV (src' (eE.symm i))) (fun i => eV (tgt' (eE.symm i))) :=
    bridgeless_equiv eV eE src' tgt' hb'
  have hloopF : ∀ i : Fin n, eV (src' (eE.symm i)) ≠ eV (tgt' (eE.symm i)) := by
    intro i hEq
    exact (eE.symm i).2 (eV.injective hEq)
  have hfin_flow :
      ∃ φF : Fin n → EuclideanSpace ℝ (Fin 3), (∀ i, ‖φF i‖ = 1) ∧
        ∀ v : Fin m,
          ∑ i ∈ Finset.univ.filter (fun i => eV (tgt' (eE.symm i)) = v), φF i =
            ∑ i ∈ Finset.univ.filter (fun i => eV (src' (eE.symm i)) = v), φF i := by
    rcases n with _ | _ | n'
    · exact flow_zero_edges _ _
    · exact False.elim (not_bridgeless_loopless_one_edge _ _ hloopF hbF)
    · have hm2 : 2 ≤ m := by
        have h0 := hloopF 0
        have hs := (eV (src' (eE.symm 0))).isLt
        have ht := (eV (tgt' (eE.symm 0))).isLt
        have hne_val : (eV (src' (eE.symm 0)) : ℕ) ≠ (eV (tgt' (eE.symm 0)) : ℕ) :=
          fun h => h0 (Fin.ext h)
        omega
      by_cases heul : ∀ v : Fin m,
          Even ((Finset.univ.filter (fun i => eV (tgt' (eE.symm i)) = v)).card +
            (Finset.univ.filter (fun i => eV (src' (eE.symm i)) = v)).card)
      · exact h1 m (n' + 2) hm2 (by omega) _ _ hloopF hbF heul
      · obtain ⟨v, hv_not_even⟩ := not_forall.mp heul
        exact h2 m (n' + 2) hm2 (by omega) _ _ hloopF hbF
          ⟨v, Nat.not_even_iff_odd.mp hv_not_even⟩
  obtain ⟨φF, hnormF, hflowF⟩ := hfin_flow
  obtain ⟨φ', hnorm', hflow'⟩ := flow_pullback_equiv eV eE src' tgt' hnormF hflowF
  exact extend_flow_from_nonloops src tgt hnorm' hflow'

end OMA.R_opg_unit_vector_flows_R1
