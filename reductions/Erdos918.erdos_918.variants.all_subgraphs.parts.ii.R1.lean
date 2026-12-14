import FormalConjectures.ErdosProblems.«918»

/-!
# Erdős 918(ii). Eventual disagreement on long rows
Author: Ethan (@Ethant35)

Let κ = ℵ_(ω+1), with columns ordered by its initial ordinal. The remaining
question asks for one κ by κ array of naturals. Whatever natural labels are
assigned to the rows, two rows with the same label must disagree in all
sufficiently late columns.

Regularity of κ gives a simultaneous column for any ℵ_ω rows. To get
chromatic cardinal exactly ℵ₁, take one copy of every row for each of ℵ₁
tags and retain edges between different tags. The repeated-color argument
for this product follows @aptimass’s desk notes on this question. Conversely,
coloring padded initial segments of any witness gives the array.

The rows and columns live in Type 0. The construction and its converse
work for graphs in any universe. The last two lemmas constrain a possible witness. For any countable list
of ultrafilters containing all tails, κ many rows must tend to infinity along
every one of the listed ultrafilters. Even this subfamily defeats every
countable labeling, after deleting any further ℵ_ω rows.
-/

universe u v
open Cardinal SimpleGraph Filter
open scoped Ordinal

namespace OMA.R_Erdos918_erdos_918_variants_all_subgraphs_parts_ii_R1

/-- All eventual inequalities on a small family hold simultaneously in
each sufficiently late column. -/
def H1 : Prop :=
  let I := (ℵ_ (ω + 1) : Cardinal.{0}).ord.ToType
  ∀ W : Type, #W ≤ ℵ_ ω → ∀ F : W → I → ℕ,
    ∃ i : I, ∀ j ≥ i, ∀ x y : W,
      (∃ t : I, ∀ k ≥ t, F x k ≠ F y k) → F x j ≠ F y j

/-- A fixed array defeats every assignment of natural labels. There is no
separate local coloring condition or cardinal-valued chromatic constraint. -/
def H2 : Prop :=
  let I := (ℵ_ (ω + 1) : Cardinal.{0}).ord.ToType
  ∃ F : I → I → ℕ, ∀ c : I → ℕ, ∃ x y : I,
    c x = c y ∧ ∃ t : I, ∀ k ≥ t, F x k ≠ F y k

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos740.erdos_740.lean#L262-L272 (via LTS Wiki)
theorem chromaticCardinal_le_aleph0_of_coloring {V : Type u} (K : SimpleGraph V) {C' : Type v}
    [Countable C'] (c : K.Coloring C') : K.chromaticCardinal ≤ Cardinal.aleph0 := by
  obtain ⟨g, hg⟩ := Countable.exists_injective_nat C'
  have c' : K.Coloring (ULift.{u} ℕ) :=
    Coloring.mk (fun x => ULift.up (g (c x)))
      (fun hxy heq => c.valid hxy (hg (ULift.up_injective heq)))
  have hmem : Cardinal.mk (ULift.{u} ℕ) ∈
      {κ : Cardinal | ∃ (C : Type u) (_ : Cardinal.mk C = κ), Nonempty (K.Coloring C)} :=
    ⟨ULift.{u} ℕ, rfl, ⟨c'⟩⟩
  calc K.chromaticCardinal ≤ Cardinal.mk (ULift.{u} ℕ) := csInf_le' hmem
    _ = Cardinal.aleph0 := Cardinal.mk_eq_aleph0 _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos740.erdos_740.lean#L275-L278 (via LTS Wiki)
theorem chromaticCardinal_le_aleph0_of_fun {V : Type u} (K : SimpleGraph V) {C' : Type v}
    [Countable C'] (f : V → C') (hf : ∀ x y, K.Adj x y → f x ≠ f y) :
    K.chromaticCardinal ≤ Cardinal.aleph0 :=
  chromaticCardinal_le_aleph0_of_coloring K (Coloring.mk f (fun h => hf _ _ h))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos740.erdos_740.lean#L281-L292 (via LTS Wiki)
theorem nonempty_coloring_nat_of_le_aleph0 {V : Type u} (K : SimpleGraph V)
    (h : K.chromaticCardinal ≤ Cardinal.aleph0) : Nonempty (K.Coloring ℕ) := by
  have hne : {κ : Cardinal.{u} | ∃ (C : Type u) (_ : Cardinal.mk C = κ),
      Nonempty (K.Coloring C)}.Nonempty :=
    ⟨Cardinal.mk V, V, rfl, ⟨K.selfColoring⟩⟩
  obtain ⟨C, hC, ⟨c⟩⟩ := csInf_mem hne
  have hCle : Cardinal.mk C ≤ Cardinal.aleph0 := by
    rw [hC]
    exact h
  have hCc : Countable C := Cardinal.mk_le_aleph0_iff.mp hCle
  obtain ⟨g, hg⟩ := Countable.exists_injective_nat C
  exact ⟨Coloring.mk (fun x => g (c x)) (fun hxy heq => c.valid hxy (hg heq))⟩

/-- A single strict upper bound for at most ℵ_ω many columns. -/
theorem column_bound {W : Type u} (hW : #W ≤ ℵ_ ω)
    (g : W → (ℵ_ (ω + 1) : Cardinal.{u}).ord.ToType) :
    ∃ i, ∀ w, g w < i := by
  have hn : ¬ IsCofinal (Set.range g) := by
    intro h
    have hcof := (Order.cof_le h).trans (Cardinal.mk_range_le.trans hW)
    rw [Ordinal.cof_toType, (Cardinal.isRegular_aleph_add_one ω).cof_ord] at hcof
    rw [← Cardinal.succ_aleph] at hcof
    exact (Order.lt_succ _).not_ge hcof
  obtain ⟨i, hi⟩ := not_isCofinal_iff.mp hn
  exact ⟨i, fun w ↦ hi _ ⟨w, rfl⟩⟩

theorem simultaneous_column : H1 := by
  classical
  let I := (ℵ_ (ω + 1) : Cardinal.{0}).ord.ToType
  obtain ⟨base⟩ : Nonempty I := Cardinal.nonempty_ord_toType (Cardinal.aleph_pos _).ne'
  intro W hW F
  have hpair : #(W × W) ≤ ℵ_ ω := by
    simp only [Cardinal.mk_prod, Cardinal.lift_id]
    exact (mul_le_mul' hW hW).trans (Cardinal.mul_eq_self (Cardinal.aleph0_le_aleph _)).le
  have threshold (z : W × W) : ∃ t : I, ∀ j ≥ t,
      (∃ k : I, ∀ l ≥ k, F z.1 l ≠ F z.2 l) → F z.1 j ≠ F z.2 j := by
    by_cases h : ∃ k : I, ∀ l ≥ k, F z.1 l ≠ F z.2 l
    · obtain ⟨k, hk⟩ := h
      exact ⟨k, fun j hj _ ↦ hk j hj⟩
    · exact ⟨base, fun _ _ h' ↦ False.elim (h h')⟩
  choose t ht using threshold
  obtain ⟨i, hi⟩ := column_bound hpair t
  exact ⟨i, fun j hj x y ↦ ht (x,y) j ((hi (x,y)).le.trans hj)⟩

/-- Lifting a relation to a product with distinct tags caps the necessary
palette at ℵ₁. A countable coloring would repeat a color on two tags over
every vertex, so could already color the original relation. -/
theorem tag_construction {X T : Type u} (hT : #T = ℵ₁)
    (R : X → X → Prop) (hs : ∀ {x y}, R x y → R y x)
    (hbad : ∀ c : X → ℕ, ∃ x y, c x = c y ∧ R x y) :
    ∃ G : SimpleGraph (X × T), G.chromaticCardinal = ℵ₁ ∧
      ∀ x y : X × T, G.Adj x y ↔ R x.1 y.1 ∧ x.2 ≠ y.2 := by
  classical
  let G : SimpleGraph (X × T) := {
    Adj := fun x y ↦ R x.1 y.1 ∧ x.2 ≠ y.2
    symm := ⟨fun _ _ h ↦ ⟨hs h.1, h.2.symm⟩⟩
    loopless := ⟨fun _ h ↦ h.2 rfl⟩ }
  refine ⟨G, le_antisymm ?_ ?_, fun _ _ ↦ Iff.rfl⟩
  · have c : G.Coloring T := Coloring.mk Prod.snd (fun h ↦ h.2)
    exact csInf_le' ⟨T, hT, ⟨c⟩⟩
  · rw [aleph_one_le_iff]
    by_contra! hle
    obtain ⟨c⟩ := nonempty_coloring_nat_of_le_aleph0 G hle
    have reps (x : X) : ∃ a b : T, c (x,a) = c (x,b) ∧ a ≠ b := by
      by_contra! h
      have hinj : Function.Injective (fun a : T ↦ c (x,a)) := fun a b ↦ h a b
      have hcount : Countable T := ⟨_, hinj⟩
      have := Cardinal.mk_le_aleph0_iff.mpr hcount
      rw [hT] at this
      exact Cardinal.aleph0_lt_aleph_one.not_ge this
    choose a b he hne using reps
    obtain ⟨x, y, heq, hxy⟩ := hbad fun x ↦ c (x,a x)
    by_cases hab : a x = a y
    · exact c.valid (show G.Adj (x,a x) (y,b y) from
        ⟨hxy, hab ▸ hne y⟩) (heq.trans (he y))
    · exact c.valid (show G.Adj (x,a x) (y,a y) from ⟨hxy, hab⟩) heq

/-- Only a shared column is needed on the vertices of a subgraph, with no
need to coordinate the choices for two different subgraphs. -/
theorem array_to_graph (hcol : H1) (harr : H2) :
    ∃ (V : Type u) (G : SimpleGraph V), #V = ℵ_ (ω + 1) ∧ G.chromaticCardinal = ℵ₁ ∧
      ∀ H : G.Subgraph, #H.verts = ℵ_ ω → H.coe.chromaticCardinal ≤ ℵ₀ := by
  let I := (ℵ_ (ω + 1) : Cardinal.{0}).ord.ToType
  let X := ULift.{u} I
  let T := (ℵ₁ : Cardinal.{u}).ord.ToType
  have hX : #X = ℵ_ (ω + 1) := by simp [X, I]
  have hT : #T = ℵ₁ := Cardinal.mk_ord_toType _
  obtain ⟨F, hF⟩ := harr
  let R : X → X → Prop := fun x y ↦ ∃ t : I, ∀ j ≥ t, F x.down j ≠ F y.down j
  have hs : ∀ {x y}, R x y → R y x := by
    rintro x y ⟨t, ht⟩
    exact ⟨t, fun j hj ↦ (ht j hj).symm⟩
  have hbad : ∀ c : X → ℕ, ∃ x y, c x = c y ∧ R x y := by
    intro c
    obtain ⟨x,y,he,hd⟩ := hF (fun i ↦ c (ULift.up i))
    exact ⟨ULift.up x, ULift.up y, he, hd⟩
  obtain ⟨G, hG, hadj⟩ := tag_construction hT R hs hbad
  refine ⟨X × T, G, ?_, hG, ?_⟩
  · simp only [Cardinal.mk_prod, Cardinal.lift_id, hX, hT]
    exact Cardinal.mul_eq_left (Cardinal.aleph0_le_aleph _)
      (Cardinal.aleph_le_aleph.mpr (by exact le_add_self)) (Cardinal.aleph_pos _).ne'
  · intro H hH
    let project : H.verts → I := fun x ↦ x.val.1.down
    let S : Set I := Set.range project
    have hS : #S ≤ ℵ_ ω := by
      have h := Cardinal.mk_range_le_lift (f := project)
      apply Cardinal.lift_le.{u}.mp
      simpa only [S, hH, Cardinal.lift_aleph, Ordinal.lift_omega0, Cardinal.lift_uzero] using h
    obtain ⟨i, hi⟩ := hcol S hS (fun x ↦ F x.val)
    apply chromaticCardinal_le_aleph0_of_fun H.coe (fun x ↦ F (project x) i)
    intro x y hxy
    have hr : R x.val.1 y.val.1 := ((hadj _ _).mp (H.coe_adj_sub x y hxy)).1
    exact hi i le_rfl ⟨project x, x, rfl⟩ ⟨project y, y, rfl⟩ hr

/-- A local assumption at exactly ℵ_ω extends to every smaller set by
padding with the range of an embedding. The resulting coloring is total,
and only its restriction to the given set must be proper. -/
theorem small_coloring {V : Type u} (G : SimpleGraph V) (hV : #V = ℵ_ (ω + 1))
    (hsub : ∀ H : G.Subgraph, #H.verts = ℵ_ ω → H.coe.chromaticCardinal ≤ ℵ₀)
    {W : Set V} (hW : #W ≤ ℵ_ ω) :
    ∃ c : V → ℕ, ∀ x ∈ W, ∀ y ∈ W, G.Adj x y → c x ≠ c y := by
  classical
  let L := (ℵ_ ω : Cardinal.{u}).ord.ToType
  have hL : #L = ℵ_ ω := Cardinal.mk_ord_toType _
  have hle : #L ≤ #V := by
    rw [hL, hV, ← Cardinal.succ_aleph]
    exact Order.le_succ _
  obtain ⟨e⟩ := (Cardinal.le_def L V).mp hle
  have he : #(Set.range e) = ℵ_ ω := by
    simpa only [Cardinal.lift_id, hL] using Cardinal.mk_range_eq_of_injective e.injective
  let U := W ∪ Set.range e
  have hU : #U = ℵ_ ω := by
    refine le_antisymm ?_ (he ▸ Cardinal.mk_le_mk_of_subset Set.subset_union_right)
    calc
      _ ≤ #W + #(Set.range e) := Cardinal.mk_union_le _ _
      _ ≤ (ℵ_ ω) + ℵ_ ω := add_le_add hW he.le
      _ = _ := Cardinal.add_eq_self (Cardinal.aleph0_le_aleph _)
  have hWU : W ⊆ U := Set.subset_union_left
  let H := (⊤ : G.Subgraph).induce U
  obtain ⟨c⟩ := nonempty_coloring_nat_of_le_aleph0 H.coe (hsub H hU)
  refine ⟨fun x ↦ if h : x ∈ U then c ⟨x,h⟩ else 0, ?_⟩
  intro x hx y hy hxy
  simp only [dif_pos (hWU hx), dif_pos (hWU hy)]
  exact c.valid (show H.coe.Adj ⟨x, hWU hx⟩ ⟨y, hWU hy⟩ from ⟨hWU hx, hWU hy, hxy⟩)

/-- It is enough for the original graph to have uncountable chromatic
cardinal. Each column colors a larger initial segment of the vertex order. -/
theorem graph_to_array {V : Type u} (G : SimpleGraph V) (hV : #V = ℵ_ (ω + 1))
    (hG : ℵ₀ < G.chromaticCardinal)
    (hsub : ∀ H : G.Subgraph, #H.verts = ℵ_ ω → H.coe.chromaticCardinal ≤ ℵ₀) :
    H2 := by
  let I := (ℵ_ (ω + 1) : Cardinal.{0}).ord.ToType
  have hI : #I = ℵ_ (ω + 1) := Cardinal.mk_ord_toType _
  obtain ⟨e⟩ : Nonempty (I ≃ V) := Cardinal.lift_mk_eq'.mp (by simp [hI,hV])
  have hsmall (i : I) : #(e '' Set.Iic i) ≤ ℵ_ ω := by
    have hi : #(Set.Iic i) < #I := Cardinal.mk_Iic_lt i
      (by rw [hI]; exact (Ordinal.type_toType _).symm)
      (hI.symm ▸ Cardinal.aleph0_le_aleph _)
    have hi' : #(Set.Iic i) < Order.succ (ℵ_ ω) :=
      hi.trans_le (hI.le.trans (Cardinal.succ_aleph ω).ge)
    have hsmall := Order.lt_succ_iff.mp hi'
    have hlift := Cardinal.mk_image_le_lift (f := e) (s := Set.Iic i)
    simpa only [Cardinal.lift_uzero, Cardinal.lift_aleph, Ordinal.lift_omega0] using
      hlift.trans (Cardinal.lift_le.{u}.mpr hsmall)
  choose col hcol using fun i : I ↦ small_coloring G hV hsub (hsmall i)
  refine ⟨fun x i ↦ col i (e x), ?_⟩
  intro c
  have hpair : ∃ x y : V, c (e.symm x) = c (e.symm y) ∧ G.Adj x y := by
    by_contra! hc
    apply hG.not_ge
    apply chromaticCardinal_le_aleph0_of_fun G (fun x ↦ c (e.symm x))
    exact fun x y hxy heq ↦ hc x y heq hxy
  obtain ⟨x, y, heq, hxy⟩ := hpair
  refine ⟨e.symm x, e.symm y, heq, max (e.symm x) (e.symm y), ?_⟩
  intro j hj
  simp only [e.apply_symm_apply]
  exact hcol j x ⟨e.symm x, (le_max_left _ _).trans hj, e.apply_symm_apply _⟩
    y ⟨e.symm y, (le_max_right _ _).trans hj, e.apply_symm_apply _⟩ hxy

theorem array_iff : H2 ↔
    ∃ (V : Type u) (G : SimpleGraph V), #V = ℵ_ (ω + 1) ∧ G.chromaticCardinal = ℵ₁ ∧
      ∀ H : G.Subgraph, #H.verts = ℵ_ ω → H.coe.chromaticCardinal ≤ ℵ₀ := by
  refine ⟨array_to_graph simultaneous_column, ?_⟩
  rintro ⟨V, G, hV, hG, hsub⟩
  exact graph_to_array G hV (by rw [hG]; exact Cardinal.aleph0_lt_aleph_one) hsub

/-- A natural-valued row that does not go to infinity along an ultrafilter
is constant on an ultrafilter-large set. -/
theorem divergent_of_no_constant {I : Type u} (U : Ultrafilter I) (f : I → ℕ)
    (h : ∀ k : ℕ, ¬ ∀ᶠ i in U, f i = k) :
    Tendsto f (U : Filter I) atTop := by
  refine tendsto_atTop.mpr fun b ↦ ?_
  by_contra hb
  have hlt : ∀ᶠ i in U, ∃ k ∈ Set.Iio b, f i = k := by
    apply (Ultrafilter.eventually_not.mpr hb).mono
    exact fun i hi ↦ ⟨f i, not_le.mp hi, rfl⟩
  obtain ⟨k, -, hk⟩ := (Ultrafilter.eventually_exists_mem_iff (Set.finite_Iio b)).mp hlt
  exact h k hk

/-- The obstruction survives deletion of any small set of rows, together
with every row that stays finite along even one of countably many chosen
ultrafilters containing the tails. Both remaining rows tend to infinity
along all of these ultrafilters simultaneously. -/
theorem robust_pair :
    let I := (ℵ_ (ω + 1) : Cardinal.{0}).ord.ToType
    ∀ F : I → I → ℕ, (∀ c : I → ℕ, ∃ x y : I,
      c x = c y ∧ ∃ t : I, ∀ k ≥ t, F x k ≠ F y k) →
    ∀ S : Set I, #S ≤ ℵ_ ω → ∀ U : ℕ → Ultrafilter I,
    (∀ m : ℕ, (U m : Filter I) ≤ atTop) →
    ∀ c : I → ℕ, ∃ x y : I, x ∉ S ∧ y ∉ S ∧ c x = c y ∧
      (∃ t : I, ∀ k ≥ t, F x k ≠ F y k) ∧
      ∀ m : ℕ, Tendsto (F x) (U m : Filter I) atTop ∧
        Tendsto (F y) (U m : Filter I) atTop := by
  classical
  intro I F hF S hS U hU c
  obtain ⟨j,hj⟩ := simultaneous_column S hS (fun x ↦ F x.val)
  let E := fun x : I ↦ ∃ m k : ℕ, ∀ᶠ i in U m, F x i = k
  have pair (x : I) (h : E x) : ∃ a : ℕ × ℕ, ∀ᶠ i in U a.1, F x i = a.2 := by
    obtain ⟨m, k, h⟩ := h
    exact ⟨(m,k), h⟩
  choose! b hb using pair
  let key : I → ℕ ⊕ (ℕ × ℕ) ⊕ ℕ := fun x ↦
    if x ∈ S then .inl (F x j) else .inr (if E x then .inl (b x) else .inr (c x))
  obtain ⟨code, hcode⟩ := Countable.exists_injective_nat (ℕ ⊕ (ℕ × ℕ) ⊕ ℕ)
  obtain ⟨x, y, heq, hd⟩ := hF (fun x ↦ code (key x))
  have he : key x = key y := hcode heq
  have hout : x ∉ S ∧ y ∉ S := by
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
    · have hne := hj j le_rfl ⟨x,hx⟩ ⟨y,hy⟩ hd
      exact False.elim (hne (by simpa [key, hx, hy] using he))
    · simp [key, hx, hy] at he
    · simp [key, hx, hy] at he
    · exact ⟨hx,hy⟩
  simp only [key, if_neg hout.1, if_neg hout.2] at he
  have he' : ¬ E x ∧ ¬ E y ∧ c x = c y := by
    by_cases hx : E x <;> by_cases hy : E y
    · have hbb : b x = b y := by simpa [hx,hy] using he
      have hcx := hb x hx
      rw [hbb] at hcx
      obtain ⟨t,ht⟩ := hd
      have hge : ∀ᶠ i in U (b y).1, t ≤ i :=
        (eventually_ge_atTop t).filter_mono (hU _)
      obtain ⟨i, ⟨hix, hiy⟩, hi⟩ := ((hcx.and (hb y hy)).and hge).exists
      exact False.elim (ht i hi (hix.trans hiy.symm))
    · simp [hx,hy] at he
    · simp [hx,hy] at he
    · exact ⟨hx, hy, by simpa [hx,hy] using he⟩
  refine ⟨x,y,hout.1,hout.2,he'.2.2,hd, fun m ↦ ⟨?_, ?_⟩⟩
  · exact divergent_of_no_constant _ _ fun k hk ↦ he'.1 ⟨m,k,hk⟩
  · exact divergent_of_no_constant _ _ fun k hk ↦ he'.2.1 ⟨m,k,hk⟩

/-- For every countable list of tail ultrafilters, the simultaneous
divergence set has the full cardinality of the array. -/
theorem full_divergence :
    let I := (ℵ_ (ω + 1) : Cardinal.{0}).ord.ToType
    ∀ F : I → I → ℕ, (∀ c : I → ℕ, ∃ x y : I,
      c x = c y ∧ ∃ t : I, ∀ k ≥ t, F x k ≠ F y k) →
    ∀ U : ℕ → Ultrafilter I, (∀ m : ℕ, (U m : Filter I) ≤ atTop) →
      #({x : I | ∀ m : ℕ, Tendsto (F x) (U m : Filter I) atTop} : Set I) = ℵ_ (ω + 1) := by
  intro I F hF U hU
  let S := {x : I | ∀ m : ℕ, Tendsto (F x) (U m : Filter I) atTop}
  have hI : #I = ℵ_ (ω + 1) := Cardinal.mk_ord_toType _
  change #S = ℵ_ (ω + 1)
  refine le_antisymm ((Cardinal.mk_set_le S).trans hI.le) ?_
  by_contra! hlt
  have hS : #S ≤ ℵ_ ω :=
    Order.lt_succ_iff.mp (hlt.trans_le (Cardinal.succ_aleph ω).ge)
  obtain ⟨x, _, hx, -, -, -, hdiv⟩ := robust_pair F hF S hS U hU (fun _ ↦ 0)
  exact hx (fun m ↦ (hdiv m).1)

theorem main : H1 → H2 → type_of% @Erdos918.erdos_918.variants.all_subgraphs.parts.ii :=
  array_to_graph

end OMA.R_Erdos918_erdos_918_variants_all_subgraphs_parts_ii_R1
