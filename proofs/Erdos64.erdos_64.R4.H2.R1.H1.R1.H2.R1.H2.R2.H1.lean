import OMAReductions.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1_H2_R2
import Mathlib


/- Complete q1 unique-dodecagon-factor dyadic-cycle proof.
Geometric modules: bridge_plan and pr_tidy. Selection/length assembly: decagon_words.
The numerical mechanism is attributed in the arithmetic source docstrings. -/


-- Source: CycleFactor.lean

/- Coordinates for a spanning family of equal-length cycles with unique supports.
This is a structural lemma, not an Erdős 64 conclusion. -/
namespace CycleFactor
open SimpleGraph Function
open scoped Classical

variable {V : Type*} [Fintype V]

noncomputable def support {n : Nat} {G : SimpleGraph V} (C : (cycleGraph n).Copy G) : Finset V :=
  Finset.univ.image C

noncomputable def supports (n : Nat) (G : SimpleGraph V) : Finset (Finset V) :=
  Finset.univ.image (fun C : (cycleGraph n).Copy G => support C)

abbrev Factor (n : Nat) (G : SimpleGraph V) := {S : Finset V // S ∈ supports n G}

omit [Fintype V] in
lemma mem_support {n : Nat} {G : SimpleGraph V} (C : (cycleGraph n).Copy G) (v : V) :
    v ∈ support C ↔ v ∈ Set.range C := by
  simp only [support, Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range]

lemma mem_supports {n : Nat} {G : SimpleGraph V} (S : Finset V) :
    S ∈ supports n G ↔ ∃ C : (cycleGraph n).Copy G, support C = S := by
  simp only [supports, Finset.mem_image, Finset.mem_univ, true_and]

noncomputable def representative {n : Nat} {G : SimpleGraph V} (F : Factor n G) :
    (cycleGraph n).Copy G := Classical.choose ((mem_supports F.val).mp F.property)

lemma representative_support {n : Nat} {G : SimpleGraph V} (F : Factor n G) :
    support (representative F) = F.val :=
  Classical.choose_spec ((mem_supports F.val).mp F.property)

noncomputable def vertex {n : Nat} {G : SimpleGraph V} (p : Factor n G × Fin n) : V :=
  representative p.1 p.2

/-- Different cycle supports are disjoint whenever supports through a vertex are unique. -/
theorem factor_disjoint {n : Nat} {G : SimpleGraph V}
    (unique : ∀ (C D : (cycleGraph n).Copy G) (v : V),
      v ∈ Set.range C → v ∈ Set.range D → Set.range C = Set.range D)
    (F H : Factor n G) (different : F ≠ H) : Disjoint F.val H.val := by
  apply Finset.disjoint_left.mpr
  intro v hvF hvH
  have same := unique (representative F) (representative H) v
    ((mem_support _ v).mp ((representative_support F).symm ▸ hvF))
    ((mem_support _ v).mp ((representative_support H).symm ▸ hvH))
  have supportsSame : F.val = H.val := by
    rw [← representative_support F, ← representative_support H]
    ext w
    exact (mem_support _ w).trans ((Set.ext_iff.mp same w).trans (mem_support _ w).symm)
  exact different (Subtype.ext supportsSame)

theorem vertex_injective {n : Nat} {G : SimpleGraph V}
    (unique : ∀ (C D : (cycleGraph n).Copy G) (v : V),
      v ∈ Set.range C → v ∈ Set.range D → Set.range C = Set.range D) :
    Injective (vertex (n := n) (G := G)) := by
  rintro ⟨F, i⟩ ⟨H, j⟩ eq
  change representative F i = representative H j at eq
  have hvF : representative F i ∈ F.val := by
    rw [← representative_support F]; exact (mem_support _ _).mpr ⟨i, rfl⟩
  have hvH : representative H j ∈ H.val := by
    rw [← representative_support H]; exact (mem_support _ _).mpr ⟨j, rfl⟩
  have same : F = H := by
    by_contra diff
    exact Finset.disjoint_left.mp (factor_disjoint unique F H diff) hvF (eq.symm ▸ hvH)
  subst H
  have indices : i = j := (representative F).injective eq
  subst j
  rfl

theorem vertex_surjective {n : Nat} {G : SimpleGraph V}
    (cover : ∀ v : V, ∃ C : (cycleGraph n).Copy G, v ∈ Set.range C) :
    Surjective (vertex (n := n) (G := G)) := by
  intro v
  obtain ⟨C, hv⟩ := cover v
  let F : Factor n G := ⟨support C, (mem_supports _).mpr ⟨C, rfl⟩⟩
  have member : v ∈ support (representative F) := by
    rw [representative_support]; exact (mem_support C v).mpr hv
  obtain ⟨i, hi⟩ := (mem_support _ v).mp member
  exact ⟨(F, i), hi⟩

/-- Explicit product coordinates for the finite cycle factor. -/
noncomputable def coordinates {n : Nat} {G : SimpleGraph V}
    (cover : ∀ v : V, ∃ C : (cycleGraph n).Copy G, v ∈ Set.range C)
    (unique : ∀ (C D : (cycleGraph n).Copy G) (v : V),
      v ∈ Set.range C → v ∈ Set.range D → Set.range C = Set.range D) :
    (Factor n G × Fin n) ≃ V :=
  Equiv.ofBijective vertex ⟨vertex_injective unique, vertex_surjective cover⟩

theorem card_eq {n : Nat} {G : SimpleGraph V}
    (cover : ∀ v : V, ∃ C : (cycleGraph n).Copy G, v ∈ Set.range C)
    (unique : ∀ (C D : (cycleGraph n).Copy G) (v : V),
      v ∈ Set.range C → v ∈ Set.range D → Set.range C = Set.range D) :
    Fintype.card V = n * Fintype.card (Factor n G) := by
  have h := Fintype.card_congr (coordinates cover unique)
  simpa [Fintype.card_prod, mul_comm] using h.symm

end CycleFactor


-- Source: FactorMatching.lean

/- The external perfect matching of a cubic graph partitioned into its
unique twelve-cycle supports. This is a structural presentation, not a
dyadic-cycle conclusion. The cubic enumeration and short-path argument
follow the checked round-four decagon modules, specialized correctly to 12. -/

namespace FactorMatching

open SimpleGraph Function Finset
open scoped Classical

variable {V : Type*} {G : SimpleGraph V}

abbrev Cycle (G : SimpleGraph V) := (cycleGraph 12).Copy G
abbrev Cover (G : SimpleGraph V) := ∀ v : V, ∃ C : FactorMatching.Cycle G, v ∈ Set.range C
abbrev Unique (G : SimpleGraph V) := ∀ (C D : FactorMatching.Cycle G) (v : V),
  v ∈ Set.range C → v ∈ Set.range D → Set.range C = Set.range D

def GirthTwelve (G : SimpleGraph V) : Prop :=
  ∀ n : ℕ, 3 ≤ n → n < 12 → ¬ cycleGraph n ⊑ G

theorem girth_of_forbidden
    (odd : ∀ m : ℕ, 1 ≤ m → ¬ cycleGraph (2 * m + 1) ⊑ G)
    (four : ¬ cycleGraph 4 ⊑ G) (six : ¬ cycleGraph 6 ⊑ G)
    (eight : ¬ cycleGraph 8 ⊑ G) (ten : ¬ cycleGraph 10 ⊑ G) : GirthTwelve G := by
  intro n three bound
  interval_cases n
  · exact odd 1 (by omega)
  · exact four
  · exact odd 2 (by omega)
  · exact six
  · exact odd 3 (by omega)
  · exact eight
  · exact odd 4 (by omega)
  · exact ten
  · exact odd 5 (by omega)

private def distance (i j : Fin 12) : ℕ := min (j - i).val (i - j).val
private def forward (i j : Fin 12) : List (Fin 12) :=
  List.ofFn fun k : Fin ((j - i).val + 1) => i + ⟨k.val % 12, Nat.mod_lt _ (by decide)⟩
private def arc (i j : Fin 12) : List (Fin 12) :=
  if (j - i).val ≤ 6 then forward i j else (forward j i).reverse

private theorem distance_bound : ∀ i j : Fin 12, distance i j ≤ 6 := by decide
private theorem arc_length : ∀ i j : Fin 12, (arc i j).length = distance i j + 1 := by decide
private theorem arc_head : ∀ i j : Fin 12, (arc i j).head? = some i := by decide
private theorem arc_last : ∀ i j : Fin 12, (arc i j).getLast? = some j := by decide
private theorem arc_nodup : ∀ i j : Fin 12, (arc i j).Nodup := by decide
private theorem arc_chain : ∀ i j : Fin 12, (arc i j).IsChain (cycleGraph 12).Adj := by decide

private theorem arc_path (C : FactorMatching.Cycle G) (i j : Fin 12) :
    ∃ p : G.Walk (C i) (C j), p.length = distance i j ∧ p.IsPath := by
  let A : List V := (arc i j).map C
  have live : A ≠ [] := by
    intro eq
    have bad := congrArg List.length eq
    simp only [A, List.length_map, arc_length, List.length_nil] at bad
    omega
  have head : A.head? = some (C i) := by simp only [A, List.head?_map, arc_head, Option.map_some]
  have last : A.getLast? = some (C j) := by
    simp only [A, List.getLast?_map, arc_last, Option.map_some]
  have hHead : A.head live = C i :=
    Option.some.inj ((List.head?_eq_some_head live).symm.trans head)
  have hLast : A.getLast live = C j :=
    Option.some.inj ((List.getLast?_eq_some_getLast live).symm.trans last)
  have chain : A.IsChain G.Adj := List.isChain_map_of_isChain C
    (fun _ _ h => C.toHom.map_rel' h) (arc_chain i j)
  let p := SimpleGraph.Walk.ofSupport A live chain
  refine ⟨p.copy hHead hLast, ?_, ?_⟩
  · simp only [SimpleGraph.Walk.length_copy, p, SimpleGraph.Walk.length_ofSupport,
      A, List.length_map, arc_length, Nat.add_sub_cancel]
  · rw [SimpleGraph.Walk.isPath_copy, SimpleGraph.Walk.isPath_def]
    simp only [p, SimpleGraph.Walk.support_ofSupport]
    exact (arc_nodup i j).map C.injective

/-- Every twelve-cycle is induced under the girth-twelve premise. -/
theorem copy_adj_index (girth : GirthTwelve G) (C : FactorMatching.Cycle G) (i j : Fin 12)
    (edge : G.Adj (C i) (C j)) : (cycleGraph 12).Adj i j := by
  obtain ⟨p, length, path⟩ := arc_path C i j
  have singlePath : edge.toWalk.IsPath := by
    simp [SimpleGraph.Adj.toWalk, SimpleGraph.Walk.isPath_def, G.ne_of_adj edge]
  have equal : p = edge.toWalk := by
    by_contra different
    obtain ⟨w, _, _, c, hc, bound⟩ := path.exists_isCycle_length_le_add_of_ne singlePath different
    have limit := distance_bound i j
    have one : edge.toWalk.length = 1 := rfl
    exact girth c.length hc.three_le_length (by omega)
      ((cycleGraph_isContained_iff hc.three_le_length).mpr ⟨w, c, hc, rfl⟩)
  have same := congrArg SimpleGraph.Walk.length equal
  have one : edge.toWalk.length = 1 := rfl
  rw [length, one] at same
  have finite : ∀ i j : Fin 12, distance i j = 1 → (cycleGraph 12).Adj i j := by decide
  exact finite i j same

private theorem next_adj (C : FactorMatching.Cycle G) (i : Fin 12) : G.Adj (C i) (C (i + 1)) := by
  have finite : ∀ i : Fin 12, (cycleGraph 12).Adj i (i + 1) := by decide
  exact C.toHom.map_rel' (finite i)

private theorem previous_adj (C : FactorMatching.Cycle G) (i : Fin 12) : G.Adj (C i) (C (i + 11)) := by
  have finite : ∀ i : Fin 12, (cycleGraph 12).Adj i (i + 11) := by decide
  exact C.toHom.map_rel' (finite i)

section Finite

variable [Fintype V]

noncomputable def locate (cover : Cover G) (unique : Unique G) (x : V) : CycleFactor.Factor 12 G × Fin 12 :=
  (CycleFactor.coordinates cover unique).symm x

noncomputable def factorOf (cover : Cover G) (unique : Unique G) (x : V) : CycleFactor.Factor 12 G :=
  (locate cover unique x).1

theorem vertex_locate (cover : Cover G) (unique : Unique G) (x : V) :
    CycleFactor.vertex (locate cover unique x) = x :=
  (CycleFactor.coordinates cover unique).apply_symm_apply x

theorem locate_vertex (cover : Cover G) (unique : Unique G) (p : CycleFactor.Factor 12 G × Fin 12) :
    locate cover unique (CycleFactor.vertex p) = p :=
  (CycleFactor.coordinates cover unique).symm_apply_apply p

theorem factorOf_vertex (cover : Cover G) (unique : Unique G) (F : CycleFactor.Factor 12 G) (i : Fin 12) :
    factorOf cover unique (CycleFactor.vertex (F, i)) = F :=
  congrArg Prod.fst (locate_vertex cover unique (F, i))

theorem mem_factor_iff (cover : Cover G) (unique : Unique G) (x : V) (F : CycleFactor.Factor 12 G) :
    x ∈ F.val ↔ factorOf cover unique x = F := by
  constructor
  · intro member
    have inRepresentative : x ∈ CycleFactor.support (CycleFactor.representative F) :=
      (CycleFactor.representative_support F).symm ▸ member
    obtain ⟨i, value⟩ := (CycleFactor.mem_support _ x).mp inRepresentative
    exact (congrArg (factorOf cover unique) value).symm.trans (factorOf_vertex cover unique F i)
  · intro same
    let p := locate cover unique x
    have member : x ∈ p.1.val := by
      rw [← CycleFactor.representative_support p.1]
      exact (CycleFactor.mem_support _ x).mpr ⟨p.2, vertex_locate cover unique x⟩
    exact same ▸ member

section Cubic

variable [DecidableRel G.Adj]

private theorem cubic_neighbors (degree : ∀ v, G.degree v = 3) {v a b c : V}
    (ha : G.Adj v a) (hb : G.Adj v b) (hc : G.Adj v c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∀ w, G.Adj v w → w = a ∨ w = b ∨ w = c := by
  have subset : ({a, b, c} : Finset V) ⊆ G.neighborFinset v := by
    intro w member
    rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using member :
      w = a ∨ w = b ∨ w = c) with rfl | rfl | rfl
    all_goals exact (G.mem_neighborFinset _ _).mpr (by assumption)
  have card : ({a, b, c} : Finset V).card = 3 := by simp [hab, hac, hbc]
  have same : ({a, b, c} : Finset V) = G.neighborFinset v :=
    Finset.eq_of_subset_of_card_le subset (by
      rw [SimpleGraph.card_neighborFinset_eq_degree, degree, card])
  intro w edge
  have member : w ∈ ({a, b, c} : Finset V) := by rw [same]; exact (G.mem_neighborFinset _ _).mpr edge
  simpa only [Finset.mem_insert, Finset.mem_singleton] using member

theorem exists_unique_outside_copy (girth : GirthTwelve G) (degree : ∀ v, G.degree v = 3)
    (C : FactorMatching.Cycle G) (i : Fin 12) : ∃! w : V, G.Adj (C i) w ∧ ∀ j, w ≠ C j := by
  have different : C (i + 1) ≠ C (i + 11) := by
    intro same
    have finite : ∀ i : Fin 12, i + 1 ≠ i + 11 := by decide
    exact finite i (C.injective same)
  let S := ((G.neighborFinset (C i)).erase (C (i + 1))).erase (C (i + 11))
  have nextMember : C (i + 1) ∈ G.neighborFinset (C i) := (G.mem_neighborFinset _ _).mpr (next_adj C i)
  have prevMember : C (i + 11) ∈ (G.neighborFinset (C i)).erase (C (i + 1)) :=
    Finset.mem_erase.mpr ⟨different.symm, (G.mem_neighborFinset _ _).mpr (previous_adj C i)⟩
  have card : S.card = 1 := by
    dsimp only [S]
    rw [Finset.card_erase_of_mem prevMember, Finset.card_erase_of_mem nextMember,
      SimpleGraph.card_neighborFinset_eq_degree, degree]
  obtain ⟨w, singleton⟩ := Finset.card_eq_one.mp card
  have member : w ∈ S := by rw [singleton]; simp
  have outer := Finset.mem_erase.mp member
  have inner := Finset.mem_erase.mp outer.2
  have edge : G.Adj (C i) w := (G.mem_neighborFinset _ _).mp inner.2
  have outside : ∀ j, w ≠ C j := by
    intro j value
    have adjacency : (cycleGraph 12).Adj i j := copy_adj_index girth C i j (value ▸ edge)
    have finite : ∀ i j : Fin 12, (cycleGraph 12).Adj i j → j = i + 1 ∨ j = i + 11 := by decide
    rcases finite i j adjacency with next | prev
    · exact inner.1 (value.trans (congrArg C next))
    · exact outer.1 (value.trans (congrArg C prev))
  refine ⟨w, ⟨edge, outside⟩, ?_⟩
  intro z properties
  rcases cubic_neighbors degree (next_adj C i) (previous_adj C i) edge different
      (outside _).symm (outside _).symm z properties.1 with next | prev | same
  · exact False.elim (properties.2 _ next)
  · exact False.elim (properties.2 _ prev)
  · exact same

theorem exists_unique_external (cover : Cover G) (unique : Unique G)
    (girth : GirthTwelve G) (degree : ∀ v, G.degree v = 3) (x : V) :
    ∃! y : V, G.Adj x y ∧ factorOf cover unique y ≠ factorOf cover unique x := by
  let p := locate cover unique x
  let C := CycleFactor.representative p.1
  have value : C p.2 = x := vertex_locate cover unique x
  obtain ⟨w, ⟨edge, outside⟩, sole⟩ := exists_unique_outside_copy girth degree C p.2
  have factorW : factorOf cover unique w ≠ p.1 := by
    intro same
    have member : w ∈ p.1.val := (mem_factor_iff cover unique w p.1).mpr same
    have inCopy : w ∈ CycleFactor.support C := (CycleFactor.representative_support p.1).symm ▸ member
    obtain ⟨j, eq⟩ := (CycleFactor.mem_support _ w).mp inCopy
    exact outside j eq.symm
  refine ⟨w, ⟨(congrArg (fun v => G.Adj v w) value).mp edge, factorW⟩, ?_⟩
  intro z properties
  apply sole z
  refine ⟨(congrArg (fun v => G.Adj v z) value).mpr properties.1, ?_⟩
  intro j same
  have factorZ : factorOf cover unique z = p.1 :=
    (congrArg (factorOf cover unique) same).trans (factorOf_vertex cover unique p.1 j)
  exact properties.2 factorZ

noncomputable def external (cover : Cover G) (unique : Unique G)
    (girth : GirthTwelve G) (degree : ∀ v, G.degree v = 3) (x : V) : V :=
  (exists_unique_external cover unique girth degree x).choose

theorem external_adj (cover : Cover G) (unique : Unique G)
    (girth : GirthTwelve G) (degree : ∀ v, G.degree v = 3) (x : V) :
    G.Adj x (external cover unique girth degree x) :=
  (exists_unique_external cover unique girth degree x).choose_spec.1.1

theorem external_factor_ne (cover : Cover G) (unique : Unique G)
    (girth : GirthTwelve G) (degree : ∀ v, G.degree v = 3) (x : V) :
    factorOf cover unique (external cover unique girth degree x) ≠ factorOf cover unique x :=
  (exists_unique_external cover unique girth degree x).choose_spec.1.2

theorem external_eq (cover : Cover G) (unique : Unique G)
    (girth : GirthTwelve G) (degree : ∀ v, G.degree v = 3) {x y : V}
    (edge : G.Adj x y) (different : factorOf cover unique y ≠ factorOf cover unique x) :
    external cover unique girth degree x = y :=
  ((exists_unique_external cover unique girth degree x).choose_spec.2 y ⟨edge, different⟩).symm

theorem external_involutive (cover : Cover G) (unique : Unique G)
    (girth : GirthTwelve G) (degree : ∀ v, G.degree v = 3) :
    Function.Involutive (external cover unique girth degree) := by
  intro x
  exact external_eq cover unique girth degree (external_adj cover unique girth degree x).symm
    (external_factor_ne cover unique girth degree x).symm

theorem external_ne (cover : Cover G) (unique : Unique G)
    (girth : GirthTwelve G) (degree : ∀ v, G.degree v = 3) (x : V) :
    external cover unique girth degree x ≠ x :=
  (G.ne_of_adj (external_adj cover unique girth degree x)).symm

noncomputable def matching (cover : Cover G) (unique : Unique G)
    (girth : GirthTwelve G) (degree : ∀ v, G.degree v = 3) : Equiv.Perm V where
  toFun := external cover unique girth degree
  invFun := external cover unique girth degree
  left_inv := external_involutive cover unique girth degree
  right_inv := external_involutive cover unique girth degree

theorem matching_involutive (cover : Cover G) (unique : Unique G)
    (girth : GirthTwelve G) (degree : ∀ v, G.degree v = 3) :
    Function.Involutive (matching cover unique girth degree) :=
  external_involutive cover unique girth degree

theorem matching_ne (cover : Cover G) (unique : Unique G)
    (girth : GirthTwelve G) (degree : ∀ v, G.degree v = 3) (x : V) :
    matching cover unique girth degree x ≠ x := external_ne cover unique girth degree x

theorem matching_factor_ne (cover : Cover G) (unique : Unique G)
    (girth : GirthTwelve G) (degree : ∀ v, G.degree v = 3) (x : V) :
    factorOf cover unique (matching cover unique girth degree x) ≠ factorOf cover unique x :=
  external_factor_ne cover unique girth degree x

theorem neighbors_iff (cover : Cover G) (unique : Unique G)
    (girth : GirthTwelve G) (degree : ∀ v, G.degree v = 3)
    (F : CycleFactor.Factor 12 G) (i : Fin 12) (y : V) :
    G.Adj (CycleFactor.vertex (F, i)) y ↔
      y = CycleFactor.vertex (F, i + 1) ∨ y = CycleFactor.vertex (F, i + 11) ∨
      y = matching cover unique girth degree (CycleFactor.vertex (F, i)) := by
  let C := CycleFactor.representative F
  have different : C (i + 1) ≠ C (i + 11) := by
    intro same
    have finite : ∀ i : Fin 12, i + 1 ≠ i + 11 := by decide
    exact finite i (C.injective same)
  have nextExternal : C (i + 1) ≠ external cover unique girth degree (C i) := by
    intro same
    have change := external_factor_ne cover unique girth degree (C i)
    apply change
    rw [← same]
    exact (factorOf_vertex cover unique F (i + 1)).trans (factorOf_vertex cover unique F i).symm
  have prevExternal : C (i + 11) ≠ external cover unique girth degree (C i) := by
    intro same
    have change := external_factor_ne cover unique girth degree (C i)
    apply change
    rw [← same]
    exact (factorOf_vertex cover unique F (i + 11)).trans (factorOf_vertex cover unique F i).symm
  constructor
  · intro edge
    exact cubic_neighbors degree (next_adj C i) (previous_adj C i)
      (external_adj cover unique girth degree (C i)) different nextExternal prevExternal y edge
  · rintro (rfl | rfl | rfl)
    · exact next_adj C i
    · exact previous_adj C i
    · exact external_adj cover unique girth degree (C i)

noncomputable def coordinateMatching (cover : Cover G) (unique : Unique G)
    (girth : GirthTwelve G) (degree : ∀ v, G.degree v = 3) :
    Equiv.Perm (CycleFactor.Factor 12 G × Fin 12) :=
  (CycleFactor.coordinates cover unique).trans
    ((matching cover unique girth degree).trans (CycleFactor.coordinates cover unique).symm)

theorem coordinateMatching_vertex (cover : Cover G) (unique : Unique G)
    (girth : GirthTwelve G) (degree : ∀ v, G.degree v = 3)
    (p : CycleFactor.Factor 12 G × Fin 12) :
    CycleFactor.vertex (coordinateMatching cover unique girth degree p) =
      matching cover unique girth degree (CycleFactor.vertex p) :=
  (CycleFactor.coordinates cover unique).apply_symm_apply _

theorem coordinateMatching_involutive (cover : Cover G) (unique : Unique G)
    (girth : GirthTwelve G) (degree : ∀ v, G.degree v = 3) :
    Function.Involutive (coordinateMatching cover unique girth degree) := by
  intro p
  apply CycleFactor.vertex_injective unique
  rw [coordinateMatching_vertex, coordinateMatching_vertex]
  exact matching_involutive cover unique girth degree (CycleFactor.vertex p)

theorem coordinateMatching_factor_ne (cover : Cover G) (unique : Unique G)
    (girth : GirthTwelve G) (degree : ∀ v, G.degree v = 3)
    (p : CycleFactor.Factor 12 G × Fin 12) :
    (coordinateMatching cover unique girth degree p).1 ≠ p.1 := by
  have different := matching_factor_ne cover unique girth degree (CycleFactor.vertex p)
  rw [← coordinateMatching_vertex cover unique girth degree p] at different
  have left := factorOf_vertex cover unique
    (coordinateMatching cover unique girth degree p).1 (coordinateMatching cover unique girth degree p).2
  have right := factorOf_vertex cover unique p.1 p.2
  exact fun same => different (left.trans (same.trans right.symm))

theorem coordinateMatching_ne (cover : Cover G) (unique : Unique G)
    (girth : GirthTwelve G) (degree : ∀ v, G.degree v = 3)
    (p : CycleFactor.Factor 12 G × Fin 12) : coordinateMatching cover unique girth degree p ≠ p := by
  intro same
  exact coordinateMatching_factor_ne cover unique girth degree p (congrArg Prod.fst same)

theorem coordinate_neighbors_iff (cover : Cover G) (unique : Unique G)
    (girth : GirthTwelve G) (degree : ∀ v, G.degree v = 3)
    (p q : CycleFactor.Factor 12 G × Fin 12) :
    G.Adj (CycleFactor.vertex p) (CycleFactor.vertex q) ↔
      q = (p.1, p.2 + 1) ∨ q = (p.1, p.2 + 11) ∨ q = coordinateMatching cover unique girth degree p := by
  have neighbors := neighbors_iff cover unique girth degree p.1 p.2 (CycleFactor.vertex q)
  constructor
  · intro edge
    rcases neighbors.mp edge with next | previous | matching
    · exact Or.inl (CycleFactor.vertex_injective unique next)
    · exact Or.inr (Or.inl (CycleFactor.vertex_injective unique previous))
    · exact Or.inr (Or.inr (CycleFactor.vertex_injective unique
        (matching.trans (coordinateMatching_vertex cover unique girth degree p).symm)))
  · intro cases
    apply neighbors.mpr
    rcases cases with next | previous | matching
    · exact Or.inl (congrArg CycleFactor.vertex next)
    · exact Or.inr (Or.inl (congrArg CycleFactor.vertex previous))
    · exact Or.inr (Or.inr ((congrArg CycleFactor.vertex matching).trans
        (coordinateMatching_vertex cover unique girth degree p)))

/-- The actual graph has twelve-cycle coordinates and a factor-changing perfect matching. -/
theorem matching_presentation (cover : Cover G) (unique : Unique G)
    (girth : GirthTwelve G) (degree : ∀ v, G.degree v = 3) :
    ∃ M : Equiv.Perm (CycleFactor.Factor 12 G × Fin 12),
      Function.Involutive M ∧ (∀ p, M p ≠ p) ∧ (∀ p, (M p).1 ≠ p.1) ∧
      (∀ p q, G.Adj (CycleFactor.vertex p) (CycleFactor.vertex q) ↔
        q = (p.1, p.2 + 1) ∨ q = (p.1, p.2 + 11) ∨ q = M p) :=
  ⟨coordinateMatching cover unique girth degree, coordinateMatching_involutive cover unique girth degree,
    coordinateMatching_ne cover unique girth degree, coordinateMatching_factor_ne cover unique girth degree,
    coordinate_neighbors_iff cover unique girth degree⟩

end Cubic
end Finite
end FactorMatching


-- Source: DodecagonRingLift.lean

/-
Simple lifts of rings of vertex-disjoint dodecagon factors.
The cyclic-list primitive follows the R4 cycle_of_ring construction, as retained in
the checked DecagonConnections helpers. No first-return or q=1 theorem is asserted here.
-/

namespace DodecagonRingLift
open SimpleGraph Function
open Fin.NatCast

def distance (p q : Fin 12) : ℕ := min (q - p).val (p - q).val

def forward (p q : Fin 12) : List (Fin 12) :=
  List.ofFn fun k : Fin ((q - p).val + 1) => p + (k.val : Fin 12)

def arc (p q : Fin 12) (long : Bool) : List (Fin 12) :=
  if (q - p).val ≤ 6 then
    if long then (forward q p).reverse else forward p q
  else if long then forward p q else (forward q p).reverse

def arcLength (p q : Fin 12) (long : Bool) : ℕ :=
  if long then 12 - distance p q else distance p q

theorem distance_pos : ∀ p q : Fin 12, p ≠ q → 1 ≤ distance p q := by decide
theorem distance_le_six : ∀ p q : Fin 12, distance p q ≤ 6 := by decide
theorem arc_nonempty : ∀ p q : Fin 12, ∀ long, arc p q long ≠ [] := by decide
theorem arc_head : ∀ p q : Fin 12, ∀ long, (arc p q long).head? = some p := by decide
theorem arc_last : ∀ p q : Fin 12, ∀ long, (arc p q long).getLast? = some q := by decide
theorem arc_nodup : ∀ p q : Fin 12, ∀ long, (arc p q long).Nodup := by decide
theorem arc_chain : ∀ p q : Fin 12, ∀ long,
    (arc p q long).IsChain (cycleGraph 12).Adj := by decide
theorem arc_length : ∀ p q : Fin 12, p ≠ q → ∀ long,
    (arc p q long).length = arcLength p q long + 1 := by decide
theorem arc_mem_entry : ∀ p q : Fin 12, ∀ long, p ∈ arc p q long := by decide
theorem arc_mem_exit : ∀ p q : Fin 12, ∀ long, q ∈ arc p q long := by decide

/-- An injective circular adjacency list gives a cycle copy with exactly that vertex range. -/
theorem cycle_of_circular_list {V : Type*} (G : SimpleGraph V) (l : List V)
    (large : 3 ≤ l.length) (distinct : l.Nodup) (path : l.IsChain G.Adj)
    (close : ∀ h : l ≠ [], G.Adj (l.getLast h) (l.head h)) :
    ∃ C : (cycleGraph l.length).Copy G, ∀ v, v ∈ Set.range C ↔ v ∈ l := by
  let : NeZero l.length := ⟨by omega⟩
  have pos : 1 < l.length := by omega
  have next (i : Fin l.length) : G.Adj (l.get i) (l.get (i + 1)) := by
    have val : (i + 1 : Fin l.length).val = (i.val + 1) % l.length := by
      rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt pos]
    by_cases inside : i.val + 1 < l.length
    · have eq : (i + 1 : Fin l.length).val = i.val + 1 := val.trans (Nat.mod_eq_of_lt inside)
      simpa only [List.get_eq_getElem, eq] using path.getElem i.val inside
    · have last : i.val = l.length - 1 := by omega
      have start : (i + 1 : Fin l.length).val = 0 := by
        rw [val, show i.val + 1 = l.length by omega, Nat.mod_self]
      have h := close (List.length_pos_iff.mp (by omega))
      simpa only [List.get_eq_getElem, last, start, List.head_eq_getElem,
        List.getLast_eq_getElem] using h
  have map : ∀ i j : Fin l.length, (cycleGraph l.length).Adj i j → G.Adj (l.get i) (l.get j) := by
    intro i j adj
    have diff : i - j = 1 ∨ j - i = 1 := by
      simpa only [Fin.ext_iff, Fin.val_one', Nat.mod_eq_of_lt pos] using cycleGraph_adj'.mp adj
    rcases diff with h | h
    · have eq : i = j + 1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
      simpa only [eq] using (next j).symm
    · have eq : j = i + 1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
      simpa only [eq] using next i
  refine ⟨⟨⟨l.get, fun {i j} h => map i j h⟩, distinct.injective_get⟩, ?_⟩
  intro v
  change (∃ i : Fin l.length, l.get i = v) ↔ v ∈ l
  exact List.mem_iff_get.symm

private theorem flatten_head {V : Type*} {n : ℕ} (B : Fin (n + 1) → List V)
    (hB : B 0 ≠ []) : (List.ofFn B).flatten.head? = (B 0).head? := by
  rw [List.ofFn_succ, List.flatten_cons, List.head?_append_of_ne_nil _ hB]

private theorem flatten_last {V : Type*} {n : ℕ} (B : Fin (n + 1) → List V)
    (hB : B (Fin.last n) ≠ []) :
    (List.ofFn B).flatten.getLast? = (B (Fin.last n)).getLast? := by
  rw [List.ofFn_succ_last, List.flatten_append]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
  rw [List.getLast?_append_of_ne_nil _ hB]

/-- Nonempty, disjoint path blocks with cyclic endpoint edges form a simple cycle.
The range statement retains every selected sector vertex for later mixed-cycle arguments. -/
theorem cycle_of_circular_blocks {V : Type*} (G : SimpleGraph V) {n : ℕ} (hn : 0 < n)
    (B : Fin n → List V) (P Q : Fin n → V)
    (hB : ∀ i, B i ≠ []) (hN : ∀ i, (B i).Nodup)
    (hD : ∀ i j, i ≠ j → List.Disjoint (B i) (B j))
    (hC : ∀ i, (B i).IsChain G.Adj)
    (hP : ∀ i, (B i).head? = some (P i))
    (hQ : ∀ i, (B i).getLast? = some (Q i))
    (hcross : ∀ i, G.Adj (Q i) (P (finRotate n i)))
    (hlarge : 3 ≤ (List.ofFn B).flatten.length) :
    ∃ C : (cycleGraph (List.ofFn B).flatten.length).Copy G,
      ∀ v, v ∈ Set.range C ↔ ∃ i, v ∈ B i := by
  cases n with
  | zero => omega
  | succ n =>
    let L := (List.ofFn B).flatten
    have hnodup : L.Nodup := by
      apply List.nodup_flatten.mpr
      constructor
      · intro l hl
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
        exact hN i
      · apply List.pairwise_ofFn.mpr
        intro i j hij
        exact hD i j (ne_of_lt hij)
    have hchain : L.IsChain G.Adj := by
      apply (List.isChain_flatten ?_).mpr
      · constructor
        · intro l hl
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
          exact hC i
        · apply List.isChain_ofFn.mpr
          intro i hi x hx y hy
          rw [hQ ⟨i, by omega⟩] at hx
          rw [hP ⟨i + 1, hi⟩] at hy
          simp only [Option.mem_def, Option.some.injEq] at hx hy
          subst x
          subst y
          have hnxt : finRotate (n + 1) ⟨i, by omega⟩ = ⟨i + 1, hi⟩ := by
            apply Fin.ext
            simp only [finRotate_apply, Fin.val_add, Fin.val_one']
            rw [Nat.mod_eq_of_lt (by omega : 1 < n + 1), Nat.mod_eq_of_lt hi]
          simpa only [hnxt] using hcross ⟨i, by omega⟩
      · intro hmem
        obtain ⟨i, hi⟩ := List.mem_ofFn.mp hmem
        exact hB i hi
    have hhead : L.head? = some (P 0) := (flatten_head B (hB 0)).trans (hP 0)
    have hlast : L.getLast? = some (Q (Fin.last n)) :=
      (flatten_last B (hB (Fin.last n))).trans (hQ (Fin.last n))
    have hclose (h : L ≠ []) : G.Adj (L.getLast h) (L.head h) := by
      have hq : L.getLast h = Q (Fin.last n) :=
        Option.some.inj ((List.getLast?_eq_some_getLast h).symm.trans hlast)
      have hp : L.head h = P 0 :=
        Option.some.inj ((List.head?_eq_some_head h).symm.trans hhead)
      rw [hq, hp]
      simpa only [finRotate_apply, Fin.last_add_one] using hcross (Fin.last n)
    obtain ⟨C, hRange⟩ := cycle_of_circular_list G L hlarge hnodup hchain hclose
    refine ⟨C, ?_⟩
    intro v
    rw [hRange]
    change v ∈ (List.ofFn B).flatten ↔ ∃ i, v ∈ B i
    simp only [List.mem_flatten, List.mem_ofFn]
    constructor
    · rintro ⟨l, ⟨i, rfl⟩, hv⟩
      exact ⟨i, hv⟩
    · rintro ⟨i, hv⟩
      exact ⟨B i, ⟨i, rfl⟩, hv⟩

/-- Any choice of the two arcs in every factor of an injective matching ring gives
an actual simple cycle. The copy contains every entry and has exactly the sector range.
No matching involution law is needed once the displayed cyclic matching edges are given. -/
theorem exists_cycle_of_factor_ring {F V : Type*} (G : SimpleGraph V)
    (vertex : F × Fin 12 ↪ V) (M : Equiv.Perm (F × Fin 12))
    (hfactor : ∀ s i j, (cycleGraph 12).Adj i j →
      G.Adj (vertex (s, i)) (vertex (s, j)))
    (hmatching : ∀ z, G.Adj (vertex z) (vertex (M z)))
    (r : ℕ) (hr : 3 ≤ r) (f : Fin r ↪ F) (p q : Fin r → Fin 12)
    (hport : ∀ i, p i ≠ q i)
    (hglue : ∀ i, M (f i, q i) = (f (finRotate r i), p (finRotate r i)))
    (long : Fin r → Bool) :
    ∃ C : (cycleGraph (r + ∑ i, arcLength (p i) (q i) (long i))).Copy G,
      (∀ i, vertex (f i, p i) ∈ Set.range C) ∧
      (∀ v, v ∈ Set.range C ↔
        ∃ i, ∃ k ∈ arc (p i) (q i) (long i), v = vertex (f i, k)) := by
  let B : Fin r → List V := fun i =>
    (arc (p i) (q i) (long i)).map (fun k => vertex (f i, k))
  have hB : ∀ i, B i ≠ [] := by
    intro i he
    have hlen := congrArg List.length he
    simp only [B, List.length_map, List.length_nil] at hlen
    exact arc_nonempty (p i) (q i) (long i) (List.length_eq_zero_iff.mp hlen)
  have hN : ∀ i, (B i).Nodup := by
    intro i
    apply (arc_nodup (p i) (q i) (long i)).map
    intro a b h
    exact congrArg Prod.snd (vertex.injective h)
  have hD : ∀ i j, i ≠ j → List.Disjoint (B i) (B j) := by
    intro i j hne
    apply List.disjoint_left.mpr
    intro v hi hj
    obtain ⟨a, _, ha⟩ := List.mem_map.mp hi
    obtain ⟨b, _, hb⟩ := List.mem_map.mp hj
    exact hne (f.injective (congrArg Prod.fst (vertex.injective (ha.trans hb.symm))))
  have hC : ∀ i, (B i).IsChain G.Adj := by
    intro i
    exact List.isChain_map_of_isChain (fun k => vertex (f i, k))
      (fun a b h => hfactor (f i) a b h) (arc_chain (p i) (q i) (long i))
  have hP : ∀ i, (B i).head? = some (vertex (f i, p i)) := by
    intro i
    simp only [B, List.head?_map, arc_head, Option.map_some]
  have hQ : ∀ i, (B i).getLast? = some (vertex (f i, q i)) := by
    intro i
    simp only [B, List.getLast?_map, arc_last, Option.map_some]
  have hcross : ∀ i, G.Adj (vertex (f i, q i))
      (vertex (f (finRotate r i), p (finRotate r i))) := by
    intro i
    simpa only [hglue i] using hmatching (f i, q i)
  have hlength : (List.ofFn B).flatten.length = r + ∑ i, arcLength (p i) (q i) (long i) := by
    simp only [List.length_flatten, List.map_ofFn, List.sum_ofFn]
    have hlen : ∀ i, (B i).length = arcLength (p i) (q i) (long i) + 1 := by
      intro i
      simpa only [B, List.length_map] using arc_length (p i) (q i) (hport i) (long i)
    change (∑ i, (B i).length) = _
    simp_rw [hlen]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
    omega
  have hlarge : 3 ≤ (List.ofFn B).flatten.length := by rw [hlength]; omega
  have h := cycle_of_circular_blocks G (by omega : 0 < r) B
    (fun i => vertex (f i, p i)) (fun i => vertex (f i, q i))
    hB hN hD hC hP hQ hcross hlarge
  rw [hlength] at h
  obtain ⟨C, hRange⟩ := h
  refine ⟨C, ?_, ?_⟩
  · intro i
    apply (hRange _).mpr
    refine ⟨i, ?_⟩
    exact List.mem_map.mpr ⟨p i, arc_mem_entry (p i) (q i) (long i), rfl⟩
  · intro v
    rw [hRange]
    constructor
    · rintro ⟨i, hi⟩
      obtain ⟨k, hk, he⟩ := List.mem_map.mp hi
      exact ⟨i, k, hk, he.symm⟩
    · rintro ⟨i, k, hk, rfl⟩
      exact ⟨i, List.mem_map.mpr ⟨k, hk, rfl⟩⟩

end DodecagonRingLift



-- Source: FactorPortRigidity.lean

/- Parallel ports between different twelve-cycle factors are antipodal.
The exact two-connection cycle construction is adapted from round-four
DecagonConnections, retaining its round-three cyclic-list/R4 attribution. -/
namespace FactorPortRigidity
open SimpleGraph Function Finset FactorMatching
open scoped Classical

def distance (i j : Fin 12) : ℕ := min (j - i).val (i - j).val

def forward (i j : Fin 12) : List (Fin 12) :=
  List.ofFn fun k : Fin ((j - i).val + 1) => i + ⟨k.val % 12, Nat.mod_lt _ (by decide)⟩

def arc (i j : Fin 12) : List (Fin 12) :=
  if (j - i).val ≤ 6 then forward i j else (forward j i).reverse

theorem distance_pos : ∀ i j : Fin 12, i ≠ j → 1 ≤ distance i j := by decide
theorem distance_le_six : ∀ i j : Fin 12, distance i j ≤ 6 := by decide
theorem distance_symm : ∀ i j : Fin 12, distance i j = distance j i := by decide

theorem arc_length : ∀ i j : Fin 12, (arc i j).length = distance i j + 1 := by decide
theorem arc_nonempty : ∀ i j : Fin 12, arc i j ≠ [] := by decide
theorem arc_head : ∀ i j : Fin 12, (arc i j).head? = some i := by decide
theorem arc_last : ∀ i j : Fin 12, (arc i j).getLast? = some j := by decide
theorem arc_nodup : ∀ i j : Fin 12, (arc i j).Nodup := by decide
theorem arc_chain : ∀ i j : Fin 12, (arc i j).IsChain (cycleGraph 12).Adj := by decide

private theorem cycle_of_list {V : Type*} (G : SimpleGraph V) (l : List V)
    (large : 3 ≤ l.length) (distinct : l.Nodup) (path : l.IsChain G.Adj)
    (close : ∀ h : l ≠ [], G.Adj (l.getLast h) (l.head h)) :
    ∃ C : (cycleGraph l.length).Copy G, ∀ v, v ∈ Set.range C ↔ v ∈ l := by
  let : NeZero l.length := ⟨by omega⟩
  have pos : 1 < l.length := by omega
  have next (i : Fin l.length) : G.Adj (l.get i) (l.get (i+1)) := by
    have val : (i+1 : Fin l.length).val = (i.val+1) % l.length := by
      rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt pos]
    by_cases inside : i.val+1 < l.length
    · have eq : (i+1 : Fin l.length).val = i.val+1 := val.trans (Nat.mod_eq_of_lt inside)
      simpa only [List.get_eq_getElem,eq] using path.getElem i.val inside
    · have last : i.val=l.length-1 := by omega
      have start : (i+1 : Fin l.length).val = 0 := by
        rw [val,show i.val+1=l.length by omega,Nat.mod_self]
      have h := close (List.length_pos_iff.mp (by omega))
      simpa only [List.get_eq_getElem,last,start,List.head_eq_getElem,
        List.getLast_eq_getElem] using h
  have map : ∀ i j : Fin l.length, (cycleGraph l.length).Adj i j → G.Adj (l.get i) (l.get j) := by
    intro i j adj
    have diff : i-j=1 ∨ j-i=1 := by
      simpa only [Fin.ext_iff,Fin.val_one',Nat.mod_eq_of_lt pos] using cycleGraph_adj'.mp adj
    rcases diff with h | h
    · have eq : i=j+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
      simpa only [eq] using (next j).symm
    · have eq : j=i+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
      simpa only [eq] using next i
  refine ⟨⟨⟨l.get, fun {i j} h => map i j h⟩, distinct.injective_get⟩, ?_⟩
  intro v
  change (∃ i : Fin l.length, l.get i = v) ↔ v ∈ l
  exact List.mem_iff_get.symm

theorem two_connection_cycle {V : Type*} {G : SimpleGraph V} (C D : FactorMatching.Cycle G)
    (disjoint : ∀ i j, C i ≠ D j) (i k j l : Fin 12) (different : i ≠ k)
    (first : G.Adj (C i) (D j)) (second : G.Adj (C k) (D l)) :
    ∃ E : (cycleGraph (distance i k + distance j l + 2)).Copy G,
      C i ∈ Set.range E ∧ D j ∈ Set.range E := by
  let A : List V := (arc i k).map C
  let B : List V := (arc l j).map D
  have aLive : A ≠ [] := by
    intro eq
    have bad := congrArg List.length eq
    simp only [A, List.length_map, arc_length, List.length_nil] at bad
    omega
  have bLive : B ≠ [] := by
    intro eq
    have bad := congrArg List.length eq
    simp only [B, List.length_map, arc_length, List.length_nil] at bad
    omega
  have aHead : A.head? = some (C i) := by simp only [A, List.head?_map, arc_head, Option.map_some]
  have aLast : A.getLast? = some (C k) := by
    simp only [A, List.getLast?_map, arc_last, Option.map_some]
  have bHead : B.head? = some (D l) := by simp only [B, List.head?_map, arc_head, Option.map_some]
  have bLast : B.getLast? = some (D j) := by
    simp only [B, List.getLast?_map, arc_last, Option.map_some]
  have length : (A ++ B).length = distance i k + distance j l + 2 := by
    simp only [A, B, List.length_append, List.length_map, arc_length, distance_symm l j]
    omega
  have distinct : (A ++ B).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨(arc_nodup i k).map C.injective, (arc_nodup l j).map D.injective, ?_⟩
    intro x memberA y memberB same
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp memberA
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp memberB
    exact disjoint a b same
  have aChain : A.IsChain G.Adj := List.isChain_map_of_isChain C
    (fun _ _ h => C.toHom.map_rel' h) (arc_chain i k)
  have bChain : B.IsChain G.Adj := List.isChain_map_of_isChain D
    (fun _ _ h => D.toHom.map_rel' h) (arc_chain l j)
  have chain : (A ++ B).IsChain G.Adj := aChain.append bChain (by
    intro x hx y hy
    rw [aLast] at hx
    rw [bHead] at hy
    simp only [Option.mem_def, Option.some.injEq] at hx hy
    subst x
    subst y
    exact second)
  have head : (A ++ B).head? = some (C i) := by
    rw [List.head?_append_of_ne_nil A aLive]
    exact aHead
  have last : (A ++ B).getLast? = some (D j) := by
    rw [List.getLast?_append_of_ne_nil A bLive]
    exact bLast
  have close (h : A ++ B ≠ []) : G.Adj ((A ++ B).getLast h) ((A ++ B).head h) := by
    have hLast : (A ++ B).getLast h = D j :=
      Option.some.inj ((List.getLast?_eq_some_getLast h).symm.trans last)
    have hHead : (A ++ B).head h = C i :=
      Option.some.inj ((List.head?_eq_some_head h).symm.trans head)
    rw [hLast, hHead]
    exact first.symm
  have large : 3 ≤ (A ++ B).length := by
    rw [length]
    have positive := distance_pos i k different
    omega
  obtain ⟨E, range⟩ := cycle_of_list G (A ++ B) large distinct chain close
  rw [← length]
  refine ⟨E, (range _).mpr ?_, (range _).mpr ?_⟩
  · exact List.mem_append_left _ (List.mem_of_mem_head? (by rw [aHead]; rfl))
  · exact List.mem_append_right _ (List.mem_of_mem_getLast? (by rw [bLast]; rfl))


theorem two_connections_antipodal {V : Type*} {G : SimpleGraph V}
    (girth : GirthTwelve G) (unique : Unique G)
    (odd : ∀ m : ℕ, 1 ≤ m → ¬ cycleGraph (2 * m + 1) ⊑ G)
    (C D : FactorMatching.Cycle G) (disjoint : ∀ i j, C i ≠ D j)
    (i k j l : Fin 12) (different : i ≠ k)
    (first : G.Adj (C i) (D j)) (second : G.Adj (C k) (D l)) :
    k = i + 6 ∧ l = j + 6 := by
  have cycle := two_connection_cycle C D disjoint i k j l different first second
  have positive := distance_pos i k different
  have leftBound := distance_le_six i k
  have rightBound := distance_le_six j l
  have lower : 12 ≤ distance i k + distance j l + 2 := by
    by_contra bad
    obtain ⟨E, _, _⟩ := cycle
    exact girth _ (by omega) (by omega) ⟨E⟩
  have notTwelve : distance i k + distance j l + 2 ≠ 12 := by
    intro eq
    have lifted : ∃ E : FactorMatching.Cycle G, C i ∈ Set.range E ∧ D j ∈ Set.range E :=
      Eq.mp (congrArg (fun n => ∃ E : (cycleGraph n).Copy G,
        C i ∈ Set.range E ∧ D j ∈ Set.range E) eq) cycle
    obtain ⟨E, inC, inD⟩ := lifted
    have same := unique E C (C i) inC ⟨i, rfl⟩
    have point : D j ∈ Set.range C := same ▸ inD
    obtain ⟨a, eq⟩ := point
    exact disjoint a j eq
  have notThirteen : distance i k + distance j l + 2 ≠ 13 := by
    intro eq
    have lifted : cycleGraph 13 ⊑ G := by
      obtain ⟨E, _, _⟩ := cycle
      exact eq ▸ ⟨E⟩
    exact odd 6 (by omega) lifted
  have leftSix : distance i k = 6 := by omega
  have rightSix : distance j l = 6 := by omega
  have finite : ∀ i j : Fin 12, distance i j = 6 → j = i + 6 := by decide
  exact ⟨finite i k leftSix, finite j l rightSix⟩

section Coordinates
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [DecidableRel G.Adj] in
theorem representatives_disjoint (unique : Unique G) (F H : CycleFactor.Factor 12 G)
    (different : F ≠ H) : ∀ i j, CycleFactor.representative F i ≠ CycleFactor.representative H j := by
  intro i j same
  have inF : CycleFactor.representative F i ∈ F.val := by
    rw [← CycleFactor.representative_support F]
    exact (CycleFactor.mem_support _ _).mpr ⟨i, rfl⟩
  have inH : CycleFactor.representative H j ∈ H.val := by
    rw [← CycleFactor.representative_support H]
    exact (CycleFactor.mem_support _ _).mpr ⟨j, rfl⟩
  exact Finset.disjoint_left.mp (CycleFactor.factor_disjoint unique F H different) inF (same.symm ▸ inH)

theorem coordinate_parallel (cover : Cover G) (unique : Unique G) (girth : GirthTwelve G)
    (degree : ∀ v, G.degree v = 3)
    (odd : ∀ m : ℕ, 1 ≤ m → ¬ cycleGraph (2 * m + 1) ⊑ G)
    (F H : CycleFactor.Factor 12 G) (p a q b : Fin 12)
    (first : coordinateMatching cover unique girth degree (F, p) = (H, q))
    (second : coordinateMatching cover unique girth degree (F, a) = (H, b))
    (different : p ≠ a) : a = p + 6 ∧ b = q + 6 := by
  have differentFactors : F ≠ H := by
    intro same
    apply coordinateMatching_factor_ne cover unique girth degree (F, p)
    exact (congrArg Prod.fst first).trans same.symm
  have edgeFirst : G.Adj (CycleFactor.vertex (F, p)) (CycleFactor.vertex (H, q)) :=
    (coordinate_neighbors_iff cover unique girth degree (F, p) (H, q)).mpr
      (Or.inr (Or.inr first.symm))
  have edgeSecond : G.Adj (CycleFactor.vertex (F, a)) (CycleFactor.vertex (H, b)) :=
    (coordinate_neighbors_iff cover unique girth degree (F, a) (H, b)).mpr
      (Or.inr (Or.inr second.symm))
  exact two_connections_antipodal girth unique odd (CycleFactor.representative F)
    (CycleFactor.representative H) (representatives_disjoint unique F H differentFactors)
    p a q b different edgeFirst edgeSecond

end Coordinates
end FactorPortRigidity


-- Source: FirstReturn.lean

/- A first return to a factor yields a ring with controlled one/two-port
turns and one unrestricted closing turn. No dyadic conclusion is asserted. -/
namespace FirstReturn
open Function
open scoped Classical

variable {H : Type*}

def turn (t : ℕ) : Fin 12 := if t % 2 = 0 then 1 else 2

theorem turn_cases (t : ℕ) : turn t = 1 ∨ turn t = 2 := by
  by_cases parity : t % 2 = 0
  · exact Or.inl (if_pos parity)
  · exact Or.inr (if_neg parity)

theorem port_ne_turn (p : Fin 12) (t : ℕ) : p ≠ p + turn t := by
  have finite : ∀ p : Fin 12, p ≠ p + 1 ∧ p ≠ p + 2 := by decide
  rcases turn_cases t with one | two
  · simpa only [one] using (finite p).1
  · simpa only [two] using (finite p).2

theorem turn_ne_six (t : ℕ) : turn t ≠ 6 := by
  rcases turn_cases t with one | two
  · rw [one]
    decide
  · rw [two]
    decide

def Parallel (M : Equiv.Perm (H × Fin 12)) : Prop :=
  ∀ (F J : H) (p a q b : Fin 12), M (F, p) = (J, q) → M (F, a) = (J, b) →
    p ≠ a → a = p + 6 ∧ b = q + 6

def walk (M : Equiv.Perm (H × Fin 12)) (z : H × Fin 12) : ℕ → H × Fin 12
  | 0 => z
  | t + 1 => M ((walk M z t).1, (walk M z t).2 + turn t)

theorem walk_succ (M : Equiv.Perm (H × Fin 12)) (z : H × Fin 12) (t : ℕ) :
    walk M z (t + 1) = M ((walk M z t).1, (walk M z t).2 + turn t) := rfl

theorem walk_back (M : Equiv.Perm (H × Fin 12)) (involutive : Function.Involutive M)
    (z : H × Fin 12) (t : ℕ) :
    M (walk M z (t + 1)) = ((walk M z t).1, (walk M z t).2 + turn t) := by
  rw [walk_succ]
  exact involutive _

theorem next_factor_ne (M : Equiv.Perm (H × Fin 12))
    (factorChange : ∀ p, (M p).1 ≠ p.1) (z : H × Fin 12) (t : ℕ) :
    (walk M z (t + 1)).1 ≠ (walk M z t).1 :=
  factorChange ((walk M z t).1, (walk M z t).2 + turn t)

theorem two_step_factor_ne (M : Equiv.Perm (H × Fin 12))
    (involutive : Function.Involutive M) (parallel : Parallel M)
    (z : H × Fin 12) (t : ℕ) : (walk M z (t + 2)).1 ≠ (walk M z t).1 := by
  intro repeated
  have back : M ((walk M z (t + 1)).1, (walk M z (t + 1)).2) =
      ((walk M z t).1, (walk M z t).2 + turn t) := walk_back M involutive z t
  have forth : M ((walk M z (t + 1)).1, (walk M z (t + 1)).2 + turn (t + 1)) =
      ((walk M z t).1, (walk M z (t + 2)).2) := by
    change walk M z (t + 2) = ((walk M z t).1, (walk M z (t + 2)).2)
    exact Prod.ext repeated rfl
  have antipodal := (parallel _ _ _ _ _ _ back forth
    (port_ne_turn (walk M z (t + 1)).2 (t + 1))).1
  have same : turn (t + 1) = 6 := add_left_cancel antipodal
  exact turn_ne_six (t + 1) same

theorem exists_repeat [Fintype H] (M : Equiv.Perm (H × Fin 12)) (z : H × Fin 12) :
    ∃ b : ℕ, ∃ a : ℕ, a < b ∧ (walk M z a).1 = (walk M z b).1 := by
  let f : Fin (Fintype.card H + 1) → H := fun i => (walk M z i.val).1
  have collision : ¬ Injective f := Fintype.not_injective_of_card_lt f (by simp)
  change ¬ ∀ i j, f i = f j → i = j at collision
  push Not at collision
  obtain ⟨i, j, same, different⟩ := collision
  have values : i.val ≠ j.val := fun eq => different (Fin.ext eq)
  rcases lt_or_gt_of_ne values with less | greater
  · exact ⟨j.val, i.val, less, same⟩
  · exact ⟨i.val, j.val, greater, same.symm⟩

/-- The ring uses `finRotate` so its statement needs no external `NeZero` instance. -/
theorem exists_ring [Fintype H] (M : Equiv.Perm (H × Fin 12))
    (involutive : Function.Involutive M) (factorChange : ∀ p, (M p).1 ≠ p.1)
    (parallel : Parallel M) (z : H × Fin 12) :
    ∃ r : ℕ, 3 ≤ r ∧ ∃ phase : ℕ, ∃ f : Fin r ↪ H, ∃ p q : Fin r → Fin 12,
      (∀ i, p i ≠ q i) ∧
      (∀ i, M (f i, q i) = (f (finRotate r i), p (finRotate r i))) ∧
      (∀ i, i.val ≠ 0 → q i = p i + turn (phase + i.val)) := by
  have repeats := exists_repeat M z
  let b := Nat.find repeats
  obtain ⟨a, earlier, close⟩ := Nat.find_spec repeats
  change a < b at earlier
  change (walk M z a).1 = (walk M z b).1 at close
  have earlyInjective : ∀ u v : ℕ, u < b → v < b →
      (walk M z u).1 = (walk M z v).1 → u = v := by
    intro u v hu hv same
    rcases lt_trichotomy u v with less | equal | greater
    · exact False.elim (Nat.find_min repeats hv ⟨u, less, same⟩)
    · exact equal
    · exact False.elim (Nat.find_min repeats hu ⟨v, greater, same.symm⟩)
  have size : 3 ≤ b - a := by
    by_contra bad
    have cases : b = a + 1 ∨ b = a + 2 := by omega
    rcases cases with one | two
    · rw [one] at close
      exact next_factor_ne M factorChange z a close.symm
    · rw [two] at close
      exact two_step_factor_ne M involutive parallel z a close.symm
  let r := b - a
  have length : a + r = b := by omega
  let f : Fin r ↪ H := {
    toFun := fun i => (walk M z (a + i.val)).1
    inj' := by
      intro i j same
      have indices := earlyInjective (a + i.val) (a + j.val) (by have := i.isLt; omega)
        (by have := j.isLt; omega) same
      exact Fin.ext (by omega) }
  let p : Fin r → Fin 12 := fun i => if i.val = 0 then (walk M z b).2 else (walk M z (a + i.val)).2
  let q : Fin r → Fin 12 := fun i => (walk M z (a + i.val)).2 + turn (a + i.val)
  have closingDifferent : (walk M z b).2 ≠ (walk M z a).2 + turn a := by
    intro same
    have state : walk M z b = ((walk M z a).1, (walk M z a).2 + turn a) :=
      Prod.ext close.symm same
    have mapped := congrArg M state
    have back := walk_back M involutive z (b - 1)
    rw [show b - 1 + 1 = b by omega] at back
    rw [back, ← walk_succ] at mapped
    have factors := congrArg Prod.fst mapped
    have indices := earlyInjective (b - 1) (a + 1) (by omega) (by omega) factors
    omega
  have ports : ∀ i, p i ≠ q i := by
    intro i
    by_cases zero : i.val = 0
    · simpa only [p, q, zero, Nat.add_zero, ↓reduceIte] using closingDifferent
    · simpa only [p, q, if_neg zero] using port_ne_turn (walk M z (a + i.val)).2 (a + i.val)
  let : NeZero r := ⟨by omega⟩
  have stepValue (i : Fin r) : (finRotate r i).val = (i.val + 1) % r := by
    rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < r)]
  have glue : ∀ i, M (f i, q i) = (f (finRotate r i), p (finRotate r i)) := by
    intro i
    by_cases inside : i.val + 1 < r
    · have nextValue : (finRotate r i).val = i.val + 1 :=
        (stepValue i).trans (Nat.mod_eq_of_lt inside)
      have nextNonzero : (finRotate r i).val ≠ 0 := by omega
      change M ((walk M z (a + i.val)).1, (walk M z (a + i.val)).2 + turn (a + i.val)) = _
      rw [← walk_succ]
      change walk M z (a + i.val + 1) =
        ((walk M z (a + (finRotate r i).val)).1,
          if (finRotate r i).val = 0 then (walk M z b).2 else (walk M z (a + (finRotate r i).val)).2)
      rw [if_neg nextNonzero, nextValue, Nat.add_assoc]
    · have last : i.val + 1 = r := by have := i.isLt; omega
      have nextValue : (finRotate r i).val = 0 := by rw [stepValue, last, Nat.mod_self]
      change M ((walk M z (a + i.val)).1, (walk M z (a + i.val)).2 + turn (a + i.val)) = _
      rw [← walk_succ]
      change walk M z (a + i.val + 1) =
        ((walk M z (a + (finRotate r i).val)).1,
          if (finRotate r i).val = 0 then (walk M z b).2 else (walk M z (a + (finRotate r i).val)).2)
      rw [show a + i.val + 1 = b by omega, nextValue, Nat.add_zero, if_pos rfl]
      exact Prod.ext close.symm rfl
  refine ⟨r, size, a, f, p, q, ports, glue, ?_⟩
  intro i nonzero
  simp only [p, q, if_neg nonzero]

section Actual
open SimpleGraph FactorMatching
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The first-return ring is derived from the actual unique-support graph assumptions. -/
theorem exists_actual_ring (cover : Cover G) (unique : Unique G) (girth : GirthTwelve G)
    (degree : ∀ v, G.degree v = 3)
    (odd : ∀ m : ℕ, 1 ≤ m → ¬ cycleGraph (2 * m + 1) ⊑ G) (x : V) :
    ∃ r : ℕ, 3 ≤ r ∧ ∃ phase : ℕ, ∃ f : Fin r ↪ CycleFactor.Factor 12 G,
      ∃ p q : Fin r → Fin 12,
        (∀ i, p i ≠ q i) ∧
        (∀ i, coordinateMatching cover unique girth degree (f i, q i) =
          (f (finRotate r i), p (finRotate r i))) ∧
        (∀ i, i.val ≠ 0 → q i = p i + turn (phase + i.val)) := by
  apply exists_ring (coordinateMatching cover unique girth degree)
    (coordinateMatching_involutive cover unique girth degree)
    (coordinateMatching_factor_ne cover unique girth degree)
  · exact FactorPortRigidity.coordinate_parallel cover unique girth degree odd
  · exact locate cover unique x

end Actual
end FirstReturn


-- Source: DodecagonRingContradiction.lean

/- A cycle meeting two distinct factors cannot be a distinguished dodecagon.
Together with actual girth, this rules out both non-dyadic branches of the q=1
numerical gate once a simple mixed-ring lift has been constructed. -/

namespace DodecagonRingContradiction
open SimpleGraph Function

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

theorem no_twelve_copy_through_distinct_factors (unique : FactorMatching.Unique G)
    (F H : CycleFactor.Factor 12 G) (hne : F ≠ H) (i j : Fin 12)
    (C : (cycleGraph 12).Copy G)
    (hF : CycleFactor.vertex (F, i) ∈ Set.range C)
    (hH : CycleFactor.vertex (H, j) ∈ Set.range C) : False := by
  have hs := unique C (CycleFactor.representative F) (CycleFactor.vertex (F, i))
    hF ⟨i, rfl⟩
  have hh : CycleFactor.vertex (H, j) ∈ Set.range (CycleFactor.representative F) := hs ▸ hH
  obtain ⟨k, hk⟩ := hh
  have he : (F, k) = (H, j) := CycleFactor.vertex_injective unique hk
  exact hne (congrArg Prod.fst he)

/-- Any simple cycle of length at least three meeting two factor supports has length >12. -/
theorem length_gt_twelve_of_factor_entries (unique : FactorMatching.Unique G)
    (girth : FactorMatching.GirthTwelve G) {P : ℕ} (hP : 3 ≤ P)
    (C : (cycleGraph P).Copy G)
    (F H : CycleFactor.Factor 12 G) (hne : F ≠ H) (i j : Fin 12)
    (hF : CycleFactor.vertex (F, i) ∈ Set.range C)
    (hH : CycleFactor.vertex (H, j) ∈ Set.range C) : 12 < P := by
  by_contra h
  by_cases he : P = 12
  · subst P
    exact no_twelve_copy_through_distinct_factors unique F H hne i j C hF hH
  · exact girth P hP (by omega) ⟨C⟩

variable [DecidableRel G.Adj]

theorem actual_matching_adj (cover : FactorMatching.Cover G) (unique : FactorMatching.Unique G)
    (girth : FactorMatching.GirthTwelve G) (degree : ∀ v, G.degree v = 3)
    (z : CycleFactor.Factor 12 G × Fin 12) :
    G.Adj (CycleFactor.vertex z)
      (CycleFactor.vertex (FactorMatching.coordinateMatching cover unique girth degree z)) := by
  rw [FactorMatching.coordinateMatching_vertex]
  exact FactorMatching.external_adj cover unique girth degree _

/-- The actual coordinate matching lifts every arc choice to a mixed simple cycle of length >12.
All entry vertices and the exact sector range remain available to later adapters. -/
theorem exists_mixed_cycle_of_actual_ring (cover : FactorMatching.Cover G)
    (unique : FactorMatching.Unique G) (girth : FactorMatching.GirthTwelve G)
    (degree : ∀ v, G.degree v = 3)
    (r : ℕ) (hr : 3 ≤ r) (f : Fin r ↪ CycleFactor.Factor 12 G)
    (p q : Fin r → Fin 12) (hport : ∀ i, p i ≠ q i)
    (hglue : ∀ i, FactorMatching.coordinateMatching cover unique girth degree (f i, q i) =
      (f (finRotate r i), p (finRotate r i)))
    (long : Fin r → Bool) :
    ∃ C : (cycleGraph (r + ∑ i, DodecagonRingLift.arcLength (p i) (q i) (long i))).Copy G,
      12 < r + ∑ i, DodecagonRingLift.arcLength (p i) (q i) (long i) ∧
      (∀ i, CycleFactor.vertex (f i, p i) ∈ Set.range C) ∧
      (∀ v, v ∈ Set.range C ↔ ∃ i,
        ∃ k ∈ DodecagonRingLift.arc (p i) (q i) (long i), v = CycleFactor.vertex (f i, k)) := by
  let vertex : CycleFactor.Factor 12 G × Fin 12 ↪ V :=
    ⟨CycleFactor.vertex, CycleFactor.vertex_injective unique⟩
  have hfactor : ∀ s i j, (cycleGraph 12).Adj i j →
      G.Adj (vertex (s, i)) (vertex (s, j)) := by
    intro s i j h
    exact (CycleFactor.representative s).toHom.map_rel' h
  obtain ⟨C, hEntry, hRange⟩ := DodecagonRingLift.exists_cycle_of_factor_ring G vertex
    (FactorMatching.coordinateMatching cover unique girth degree) hfactor
    (actual_matching_adj cover unique girth degree) r hr f p q hport hglue long
  have hne : f ⟨0, by omega⟩ ≠ f ⟨1, by omega⟩ := by
    intro h
    have he := congrArg Fin.val (f.injective h)
    change (0 : ℕ) = 1 at he
    omega
  have hlen := length_gt_twelve_of_factor_entries unique girth (by omega) C
    (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) hne (p ⟨0, by omega⟩) (p ⟨1, by omega⟩)
    (hEntry ⟨0, by omega⟩) (hEntry ⟨1, by omega⟩)
  exact ⟨C, hlen, hEntry, hRange⟩

end DodecagonRingContradiction



-- Source: SectorCounts.lean

namespace SectorCounts
open Finset

def sectors (r phase parity : ℕ) : Finset (Fin r) :=
  univ.filter fun i => i.val ≠ 0 ∧ (phase + i.val) % 2 = parity

lemma sectors_disjoint (r phase : ℕ) : Disjoint (sectors r phase 1) (sectors r phase 0) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  simp only [sectors, mem_filter, mem_univ, true_and] at hi hj
  omega

lemma zero_not_mem (r phase parity : ℕ) [NeZero r] : (0 : Fin r) ∉ sectors r phase parity := by
  simp [sectors]

lemma sectors_union (r phase : ℕ) [NeZero r] :
    sectors r phase 1 ∪ sectors r phase 0 = univ.erase 0 := by
  ext i
  have hz : i ≠ (0 : Fin r) ↔ i.val ≠ 0 := by
    constructor
    · intro hi he
      apply hi
      exact Fin.ext (by simpa only [Fin.val_zero] using he)
    · intro hi he
      exact hi (by simpa only [Fin.val_zero] using congrArg (fun k : Fin r => k.val) he)
  simp only [mem_union, sectors, mem_filter, mem_univ, true_and, mem_erase, and_true, hz]
  have hm := Nat.mod_lt (phase + i.val) (by decide : 0 < 2)
  omega

lemma counts_add (r phase : ℕ) [NeZero r] :
    (sectors r phase 1).card + (sectors r phase 0).card + 1 = r := by
  have hc := congrArg Finset.card (sectors_union r phase)
  rw [card_union_of_disjoint (sectors_disjoint r phase),
    card_erase_of_mem (mem_univ (0 : Fin r)), card_univ, Fintype.card_fin] at hc
  have hr := NeZero.pos r
  omega

private lemma rotate_value (r : ℕ) [NeZero r] (hr : 3 ≤ r) (i : Fin r) :
    (finRotate r i).val = (i.val + 1) % r := by
  rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < r)]

lemma shift_subset (r phase parity : ℕ) [NeZero r] (hr : 3 ≤ r) (hpar : parity ≤ 1) :
    (sectors r phase parity).image (finRotate r) ⊆ insert 0 (sectors r phase (1-parity)) := by
  intro j hj
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
  have hival := i.isLt
  simp only [sectors, mem_filter, mem_univ, true_and] at hi
  by_cases hlast : i.val + 1 = r
  · apply mem_insert.mpr
    left
    apply Fin.ext
    rw [rotate_value r hr i, hlast, Nat.mod_self, Fin.val_zero]
  · have hins : i.val + 1 < r := by omega
    have hv : (finRotate r i).val = i.val + 1 :=
      (rotate_value r hr i).trans (Nat.mod_eq_of_lt hins)
    apply mem_insert.mpr
    right
    simp only [sectors, mem_filter, mem_univ, true_and, hv]
    constructor
    · omega
    · omega

lemma count_le_other_add_one (r phase parity : ℕ) [NeZero r]
    (hr : 3 ≤ r) (hpar : parity ≤ 1) :
    (sectors r phase parity).card ≤ (sectors r phase (1-parity)).card + 1 := by
  have hc := card_le_card (shift_subset r phase parity hr hpar)
  rw [card_image_of_injective _ (finRotate r).injective,
    card_insert_of_notMem (zero_not_mem r phase (1-parity))] at hc
  exact hc

lemma counts_balanced (r phase : ℕ) [NeZero r] (hr : 3 ≤ r) :
    (sectors r phase 1).card ≤ (sectors r phase 0).card + 1 ∧
    (sectors r phase 0).card ≤ (sectors r phase 1).card + 1 := by
  constructor
  · simpa using count_le_other_add_one r phase 1 hr (by decide)
  · simpa using count_le_other_add_one r phase 0 hr (by decide)

lemma sum_partition (r phase : ℕ) [NeZero r] (f : Fin r → ℕ) :
    ∑ i, f i = f 0 + (∑ i ∈ sectors r phase 1, f i) + ∑ i ∈ sectors r phase 0, f i := by
  have hsplit : (univ : Finset (Fin r)) = insert 0 (sectors r phase 1 ∪ sectors r phase 0) := by
    rw [sectors_union, insert_erase (mem_univ (0 : Fin r))]
  rw [hsplit, sum_insert (by simp [zero_not_mem]),
    sum_union (sectors_disjoint r phase)]
  omega

end SectorCounts


-- Source: FiniteSelections.lean

namespace FiniteSelections
open Finset

/-- Independent bounded selections from two disjoint sector classes, plus
an independent Boolean choice at a distinguished closing sector. -/
theorem exists_choice {I : Type*} (A B : Finset I) (z : I)
    (hzA : z ∉ A) (hzB : z ∉ B) (hAB : Disjoint A B)
    (x y : ℕ) (hx : x ≤ A.card) (hy : y ≤ B.card) (closing : Bool) :
    ∃ choice : I → Bool, choice z = closing ∧
      (A.filter fun i => choice i = true).card = x ∧
      (B.filter fun i => choice i = true).card = y := by
  classical
  obtain ⟨X, hXA, hX⟩ := exists_subset_card_eq hx
  obtain ⟨Y, hYB, hY⟩ := exists_subset_card_eq hy
  let choice : I → Bool := fun i => if i = z then closing else decide (i ∈ X ∨ i ∈ Y)
  have hAX : A.filter (fun i => choice i = true) = X := by
    ext i
    constructor
    · intro hi
      obtain ⟨hiA, hiC⟩ := mem_filter.mp hi
      have hiz : i ≠ z := fun he => hzA (he ▸ hiA)
      have hiXY : i ∈ X ∨ i ∈ Y := by simpa only [choice, if_neg hiz, decide_eq_true_eq] using hiC
      rcases hiXY with hiX | hiY
      · exact hiX
      · exact False.elim (disjoint_left.mp hAB hiA (hYB hiY))
    · intro hiX
      have hiA := hXA hiX
      have hiz : i ≠ z := fun he => hzA (he ▸ hiA)
      exact mem_filter.mpr ⟨hiA, by simp [choice, hiz, hiX]⟩
  have hBY : B.filter (fun i => choice i = true) = Y := by
    ext i
    constructor
    · intro hi
      obtain ⟨hiB, hiC⟩ := mem_filter.mp hi
      have hiz : i ≠ z := fun he => hzB (he ▸ hiB)
      have hiXY : i ∈ X ∨ i ∈ Y := by simpa only [choice, if_neg hiz, decide_eq_true_eq] using hiC
      rcases hiXY with hiX | hiY
      · exact False.elim (disjoint_left.mp hAB (hXA hiX) hiB)
      · exact hiY
    · intro hiY
      have hiB := hYB hiY
      have hiz : i ≠ z := fun he => hzB (he ▸ hiB)
      exact mem_filter.mpr ⟨hiB, by simp [choice, hiz, hiY]⟩
  refine ⟨choice, by simp [choice], ?_, ?_⟩
  · simpa only [hAX] using hX
  · simpa only [hBY] using hY

end FiniteSelections


-- Source: arithmetic/Bounded45.lean

/-
Pure arithmetic for the q=1 dodecagonal-factor approach to Erdős 64.
The bounded 4/5 interval follows the numerical mechanism of Jonas Jakob Gebendorfer,
https://www.researchgate.net/publication/410599962_Dyadic_cycles_in_cubic_dodecagonal-factor_graphs_a_first-return_theorem_and_the_exact_finite_spectrum
This file proves no graph-theoretic or full q=1 statement.
-/

namespace DodecagonArithmetic

def Bounded45 (a b n : ℕ) : Prop := ∃ x ≤ a, ∃ y ≤ b, n = 4 * x + 5 * y

private theorem small_table : ∀ n : Fin 13,
    ∃ x : Fin 5, ∃ y : Fin 5, n.val + 12 = 4 * x.val + 5 * y.val := by decide

theorem bounded45_small {a b n : ℕ} (ha : 4 ≤ a) (hb : 4 ≤ b)
    (hn : 12 ≤ n) (hn' : n ≤ 24) : Bounded45 a b n := by
  obtain ⟨x, y, hxy⟩ := small_table ⟨n - 12, by omega⟩
  refine ⟨x.val, by omega, y.val, by omega, ?_⟩
  change n - 12 + 12 = 4 * x.val + 5 * y.val at hxy
  omega

theorem bounded45_mono {a b a' b' n : ℕ} (ha : a ≤ a') (hb : b ≤ b')
    (h : Bounded45 a b n) : Bounded45 a' b' n := by
  obtain ⟨x, hx, y, hy, he⟩ := h
  exact ⟨x, hx.trans ha, y, hy.trans hb, he⟩

theorem bounded45_complement {a b n : ℕ} (hn : n ≤ 4 * a + 5 * b)
    (h : Bounded45 a b (4 * a + 5 * b - n)) : Bounded45 a b n := by
  obtain ⟨x, hx, y, hy, he⟩ := h
  refine ⟨a - x, by omega, b - y, by omega, ?_⟩
  omega

/-- Every integer in the central interval is a bounded sum of fours and fives. -/
theorem bounded45_interval (a b n : ℕ) (ha : 4 ≤ a) (hb : 4 ≤ b)
    (hn : 12 ≤ n) (hn' : n ≤ 4 * a + 5 * b - 12) : Bounded45 a b n := by
  have main : ∀ s : ℕ, ∀ a b n : ℕ, a + b = s → 4 ≤ a → 4 ≤ b →
      12 ≤ n → n ≤ 4 * a + 5 * b - 12 → Bounded45 a b n := by
    intro s
    induction s using Nat.strong_induction_on with
    | h s ih =>
      intro a b n hs ha hb hn hn'
      by_cases ha4 : a = 4
      · subst a
        by_cases hb4 : b = 4
        · subst b
          exact bounded45_small (by omega) (by omega) hn (by omega)
        · have hb5 : 5 ≤ b := by omega
          by_cases hprev : n ≤ 4 * 4 + 5 * (b - 1) - 12
          · have hp := ih (4 + (b - 1)) (by omega) 4 (b - 1) n rfl
              (by omega) (by omega) hn hprev
            exact bounded45_mono (by omega) (by omega) hp
          · apply bounded45_complement (by omega)
            apply bounded45_small (by omega) hb <;> omega
      · have ha5 : 5 ≤ a := by omega
        by_cases hprev : n ≤ 4 * (a - 1) + 5 * b - 12
        · have hp := ih ((a - 1) + b) (by omega) (a - 1) b n rfl
            (by omega) hb hn hprev
          exact bounded45_mono (by omega) (by omega) hp
        · apply bounded45_complement (by omega)
          apply bounded45_small ha hb <;> omega
  exact main (a + b) a b n rfl ha hb hn hn'

def Bounded45c (a b c n : ℕ) : Prop :=
  ∃ x ≤ a, ∃ y ≤ b, ∃ e : Bool, n = 4 * x + 5 * y + (if e then c else 0)

/-- Adding one optional defect of size at most five fills the translated interval too. -/
theorem bounded45c_interval (a b c n : ℕ) (ha : 4 ≤ a) (hb : 4 ≤ b)
    (hc : c ≤ 5) (hn : 12 ≤ n) (hn' : n ≤ 4 * a + 5 * b + c - 12) :
    Bounded45c a b c n := by
  by_cases hbase : n ≤ 4 * a + 5 * b - 12
  · obtain ⟨x, hx, y, hy, he⟩ := bounded45_interval a b n ha hb hn hbase
    exact ⟨x, hx, y, hy, false, by simpa using he⟩
  · obtain ⟨x, hx, y, hy, he⟩ := bounded45_interval a b (n - c) ha hb
      (by omega) (by omega)
    refine ⟨x, hx, y, hy, true, ?_⟩
    simp only [if_true]
    omega

/-- A power of two lies in every positive half-open doubling interval. -/
theorem dyadic_in_doubling_interval (n : ℕ) (hn : 0 < n) :
    ∃ k : ℕ, n ≤ 2 ^ k ∧ 2 ^ k < 2 * n := by
  by_cases hn1 : n = 1
  · subst n
    exact ⟨0, by decide, by decide⟩
  let k := Nat.clog 2 n
  have hk : 0 < k := Nat.clog_pos (by decide) (by omega)
  have hlo : n ≤ 2 ^ k := Nat.le_pow_clog (by decide) n
  have hp : 2 ^ (k - 1) < n := Nat.pow_pred_clog_lt_self (by decide) (by omega)
  refine ⟨k, hlo, ?_⟩
  have he : k = (k - 1) + 1 := by omega
  calc
    2 ^ k = 2 ^ (k - 1) * 2 := by rw [he, pow_succ, Nat.add_sub_cancel]
    _ < 2 * n := by omega

end DodecagonArithmetic



-- Source: arithmetic/LargeGate.lean

/-
The arbitrary-return arithmetic gate for the q=1 dodecagonal-factor approach.
Numerical mechanism: Jonas Jakob Gebendorfer, Theorem 1.1 and Sections 4--5,
https://www.researchgate.net/publication/410599962_Dyadic_cycles_in_cubic_dodecagonal-factor_graphs_a_first-return_theorem_and_the_exact_finite_spectrum
No graph existence, ring existence or simple-lift statement is assumed to be proved here.
-/

namespace DodecagonArithmetic

/-- A balanced alternating block of r-1 defects, and one closing defect, has a dyadic
bounded lift for r at least fourteen. All graph-theoretic work is outside this theorem. -/
theorem large_return_gate (r a b c : ℕ) (hr : 14 ≤ r) (hab : a + b + 1 = r)
    (hab₁ : a ≤ b + 1) (hab₂ : b ≤ a + 1) (hc : c ≤ 5)
    (hpar : Even (7 * r - (4 * a + 5 * b + c))) :
    ∃ k : ℕ, 5 ≤ k ∧ 2 ^ k ≤ 5 * r + 54 ∧
      ∃ x ≤ a, ∃ y ≤ b, ∃ e : Bool,
        2 ^ k = 7 * r - (4 * a + 5 * b + c) +
          2 * (4 * x + 5 * y + (if e then c else 0)) := by
  let D := 4 * a + 5 * b + c
  let L := 7 * r - D + 24
  have ha : 4 ≤ a := by omega
  have hb : 4 ≤ b := by omega
  have hD : D ≤ 7 * r := by dsimp [D]; omega
  have hDlo : 9 * r - 10 ≤ 2 * D := by dsimp [D]; omega
  have hgate : 7 * r + 72 ≤ 3 * D := by omega
  have hLpos : 38 ≤ L := by dsimp [L, D]; omega
  obtain ⟨k, hklo, hkhi⟩ := dyadic_in_doubling_interval L (by omega)
  have hk5 : 5 ≤ k := by
    by_contra h
    have hkp : k ≤ 4 := by omega
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hkp
    norm_num at hp
    omega
  have hpow4 : ∃ t : ℕ, 2 ^ k = 4 * t := by
    refine ⟨2 ^ (k - 2), ?_⟩
    have he : k = (k - 2) + 2 := by omega
    have hp := congrArg (fun n : ℕ => 2 ^ n) he
    rw [pow_add] at hp
    norm_num at hp
    omega
  obtain ⟨t, ht⟩ := hpow4
  obtain ⟨u, hu⟩ := hpar
  have hbound : 2 ^ k ≤ 5 * r + 54 := by dsimp [L] at *; omega
  have htwov : 2 ^ k = (2 * t) + (2 * t) := by omega
  have hzlo : 12 ≤ 2 * t - u := by dsimp [L] at hklo; omega
  have hzhi : 2 * t - u ≤ D - 12 := by dsimp [L] at hkhi; omega
  obtain ⟨x, hx, y, hy, e, he⟩ := bounded45c_interval a b c (2 * t - u)
    ha hb hc hzlo hzhi
  refine ⟨k, hk5, hbound, x, hx, y, hy, e, ?_⟩
  omega

end DodecagonArithmetic



-- Source: arithmetic/SmallLedger.lean

/-
Kernel-checked 66-cell arithmetic ledger for small dodecagon-factor returns.
The mechanism and source table are attributed to Jonas Jakob Gebendorfer, Appendix A,
https://www.researchgate.net/publication/410599962_Dyadic_cycles_in_cubic_dodecagonal-factor_graphs_a_first-return_theorem_and_the_exact_finite_spectrum
This file independently enumerates the formula instead of importing external results.
-/

namespace DodecagonArithmetic

def CountFour (r : ℕ) (startsFour : Bool) : ℕ :=
  if startsFour then r / 2 else (r - 1) / 2

def SmallLift (r a b c P : ℕ) : Prop :=
  ∃ x : Fin 7, x.val ≤ a ∧ ∃ y : Fin 7, y.val ≤ b ∧ ∃ e : Bool,
    P = 7 * r - (4 * a + 5 * b + c) +
      2 * (4 * x.val + 5 * y.val + (if e then c else 0))

instance (r a b c P : ℕ) : Decidable (SmallLift r a b c P) := by
  unfold SmallLift
  infer_instance

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- All parity-compatible phase/closing-defect cases for return lengths 3 through 13. -/
theorem small_ledger : ∀ rr : Fin 11, ∀ startsFour : Bool, ∀ cc : Fin 6,
    let r := rr.val + 3
    let a := CountFour r startsFour
    let b := r - 1 - a
    let c := cc.val
    let m := 7 * r - (4 * a + 5 * b + c)
    m % 2 = 0 →
      m < 12 ∨ SmallLift r a b c 12 ∨ SmallLift r a b c 32 ∨ SmallLift r a b c 64 := by
  decide

theorem small_ledger_nat (r c : ℕ) (startsFour : Bool) (hr : 3 ≤ r) (hr' : r ≤ 13)
    (hc : c ≤ 5)
    (hpar : Even (7 * r - (4 * CountFour r startsFour +
      5 * (r - 1 - CountFour r startsFour) + c))) :
    7 * r - (4 * CountFour r startsFour + 5 * (r - 1 - CountFour r startsFour) + c) < 12 ∨
      SmallLift r (CountFour r startsFour) (r - 1 - CountFour r startsFour) c 12 ∨
      SmallLift r (CountFour r startsFour) (r - 1 - CountFour r startsFour) c 32 ∨
      SmallLift r (CountFour r startsFour) (r - 1 - CountFour r startsFour) c 64 := by
  have h := small_ledger ⟨r - 3, by omega⟩ startsFour ⟨c, by omega⟩
  dsimp only at h
  rw [Nat.sub_add_cancel hr] at h
  exact h (Nat.even_iff.mp hpar)

end DodecagonArithmetic



-- Source: arithmetic/NumericalGate.lean

/-
Complete numerical alternative for alternating dodecagon-factor returns.
Attribution: Jonas Jakob Gebendorfer's first-return argument and numerical ledger,
https://www.researchgate.net/publication/410599962_Dyadic_cycles_in_cubic_dodecagonal-factor_graphs_a_first-return_theorem_and_the_exact_finite_spectrum
This theorem has explicit numerical hypotheses only; no graph theorem follows without
the separate first-return and simple-lift constructions.
-/

namespace DodecagonArithmetic

def NumericalLift (r a b c P : ℕ) : Prop :=
  ∃ x ≤ a, ∃ y ≤ b, ∃ e : Bool,
    P = 7 * r - (4 * a + 5 * b + c) +
      2 * (4 * x + 5 * y + (if e then c else 0))

theorem SmallLift.to_numerical {r a b c P : ℕ} (h : SmallLift r a b c P) :
    NumericalLift r a b c P := by
  obtain ⟨x, hx, y, hy, e, he⟩ := h
  exact ⟨x.val, hx, y.val, hy, e, he⟩

theorem balanced_counts_phase (r a b : ℕ) (hab : a + b + 1 = r)
    (hab₁ : a ≤ b + 1) (hab₂ : b ≤ a + 1) :
    ∃ startsFour : Bool, a = CountFour r startsFour ∧ b = r - 1 - a := by
  by_cases h : b ≤ a
  · refine ⟨true, ?_, by omega⟩
    simp only [CountFour, if_true]
    omega
  · refine ⟨false, ?_, by omega⟩
    simp only [CountFour, Bool.false_eq_true, if_false]
    omega

/-- The complete arithmetic alternative. In the intended graph application, the first
two disjuncts contradict girth/uniqueness; the third supplies a dyadic simple-lift length. -/
theorem numerical_gate (r a b c : ℕ) (hr : 3 ≤ r) (hab : a + b + 1 = r)
    (hab₁ : a ≤ b + 1) (hab₂ : b ≤ a + 1) (hc : c ≤ 5)
    (hpar : Even (7 * r - (4 * a + 5 * b + c))) :
    7 * r - (4 * a + 5 * b + c) < 12 ∨
      NumericalLift r a b c 12 ∨
      ∃ k : ℕ, 5 ≤ k ∧ 2 ^ k ≤ 5 * r + 54 ∧ NumericalLift r a b c (2 ^ k) := by
  by_cases hlarge : 14 ≤ r
  · obtain ⟨k, hk, hbnd, h⟩ := large_return_gate r a b c hlarge hab hab₁ hab₂ hc hpar
    exact Or.inr (Or.inr ⟨k, hk, hbnd, h⟩)
  · obtain ⟨phase, ha, hb⟩ := balanced_counts_phase r a b hab hab₁ hab₂
    have hs := small_ledger_nat r c phase hr (by omega) hc
    rw [← ha, ← hb] at hs
    rcases hs hpar with hshort | h12 | h32 | h64
    · exact Or.inl hshort
    · exact Or.inr (Or.inl h12.to_numerical)
    · exact Or.inr (Or.inr ⟨5, by decide, by norm_num, h32.to_numerical⟩)
    · exact Or.inr (Or.inr ⟨6, by decide, by norm_num; omega, h64.to_numerical⟩)

end DodecagonArithmetic



-- Source: RingLength.lean

namespace RingLength
open Finset DodecagonRingLift

def defect (p q : Fin 12) : ℕ := 6 - distance p q

def baseLength {r : ℕ} (p q : Fin r → Fin 12) : ℕ := r + ∑ i, distance (p i) (q i)
def liftLength {r : ℕ} (p q : Fin r → Fin 12) (choice : Fin r → Bool) : ℕ :=
  r + ∑ i, arcLength (p i) (q i) (choice i)

lemma distance_one : ∀ p : Fin 12, distance p (p + 1) = 1 := by decide
lemma distance_two : ∀ p : Fin 12, distance p (p + 2) = 2 := by decide
lemma arc_formula : ∀ p q : Fin 12, ∀ choice : Bool,
    arcLength p q choice = distance p q + 2 * (if choice then defect p q else 0) := by decide

lemma defect_four {r phase : ℕ} (p q : Fin r → Fin 12)
    (control : ∀ i, i.val ≠ 0 → q i = p i + FirstReturn.turn (phase + i.val))
    {i : Fin r} (hi : i ∈ SectorCounts.sectors r phase 1) : defect (p i) (q i) = 4 := by
  obtain ⟨hn, hp⟩ := (Finset.mem_filter.mp hi).2
  have hp0 : (phase + i.val) % 2 ≠ 0 := by omega
  rw [control i hn, FirstReturn.turn, if_neg hp0, defect, distance_two]

lemma defect_five {r phase : ℕ} (p q : Fin r → Fin 12)
    (control : ∀ i, i.val ≠ 0 → q i = p i + FirstReturn.turn (phase + i.val))
    {i : Fin r} (hi : i ∈ SectorCounts.sectors r phase 0) : defect (p i) (q i) = 5 := by
  obtain ⟨hn, hp⟩ := (Finset.mem_filter.mp hi).2
  rw [control i hn, FirstReturn.turn, if_pos hp, defect, distance_one]

lemma closing_bound {r : ℕ} [NeZero r] (p q : Fin r → Fin 12) (ports : ∀ i, p i ≠ q i) :
    defect (p 0) (q 0) ≤ 5 := by
  have hp := distance_pos (p 0) (q 0) (ports 0)
  unfold defect
  omega

lemma defect_sum {r phase : ℕ} [NeZero r] (p q : Fin r → Fin 12)
    (control : ∀ i, i.val ≠ 0 → q i = p i + FirstReturn.turn (phase + i.val)) :
    (∑ i, defect (p i) (q i)) =
      4 * (SectorCounts.sectors r phase 1).card +
      5 * (SectorCounts.sectors r phase 0).card + defect (p 0) (q 0) := by
  rw [SectorCounts.sum_partition r phase]
  have hf : (∑ i ∈ SectorCounts.sectors r phase 1, defect (p i) (q i)) =
      4 * (SectorCounts.sectors r phase 1).card := by
    calc _ = ∑ _i ∈ SectorCounts.sectors r phase 1, 4 :=
        sum_congr rfl (fun i hi => defect_four p q control hi)
      _ = _ := by simp [mul_comm]
  have hg : (∑ i ∈ SectorCounts.sectors r phase 0, defect (p i) (q i)) =
      5 * (SectorCounts.sectors r phase 0).card := by
    calc _ = ∑ _i ∈ SectorCounts.sectors r phase 0, 5 :=
        sum_congr rfl (fun i hi => defect_five p q control hi)
      _ = _ := by simp [mul_comm]
  omega

lemma base_formula {r phase : ℕ} [NeZero r] (p q : Fin r → Fin 12)
    (control : ∀ i, i.val ≠ 0 → q i = p i + FirstReturn.turn (phase + i.val)) :
    baseLength p q = 7*r - (4 * (SectorCounts.sectors r phase 1).card +
      5 * (SectorCounts.sectors r phase 0).card + defect (p 0) (q 0)) := by
  have hp : ∀ i, distance (p i) (q i) + defect (p i) (q i) = 6 := by
    intro i
    unfold defect
    have hd := distance_le_six (p i) (q i)
    omega
  have hs : (∑ i, distance (p i) (q i)) + (∑ i, defect (p i) (q i)) = 6*r := by
    rw [← sum_add_distrib]
    simp only [hp, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  have hd := defect_sum p q control
  unfold baseLength
  omega

private lemma selected_const {I : Type*} [DecidableEq I] (A : Finset I)
    (f : I → ℕ) (choice : I → Bool) (k : ℕ) (hf : ∀ i ∈ A, f i = k) :
    (∑ i ∈ A, if choice i then f i else 0) = k * (A.filter fun i => choice i = true).card := by
  calc
    _ = (∑ i ∈ A, if choice i then k else 0) := by
      apply sum_congr rfl
      intro i hi
      rw [hf i hi]
    _ = _ := by simp [Finset.sum_ite, mul_comm]

lemma selected_defect_sum {r phase : ℕ} [NeZero r] (p q : Fin r → Fin 12)
    (control : ∀ i, i.val ≠ 0 → q i = p i + FirstReturn.turn (phase + i.val))
    (choice : Fin r → Bool) :
    (∑ i, if choice i then defect (p i) (q i) else 0) =
      4 * ((SectorCounts.sectors r phase 1).filter fun i => choice i = true).card +
      5 * ((SectorCounts.sectors r phase 0).filter fun i => choice i = true).card +
      (if choice 0 then defect (p 0) (q 0) else 0) := by
  rw [SectorCounts.sum_partition r phase]
  have hf := selected_const (SectorCounts.sectors r phase 1) (fun i => defect (p i) (q i))
    choice 4 (fun _ hi => defect_four p q control hi)
  have hg := selected_const (SectorCounts.sectors r phase 0) (fun i => defect (p i) (q i))
    choice 5 (fun _ hi => defect_five p q control hi)
  omega

lemma choice_formula {r phase : ℕ} [NeZero r] (p q : Fin r → Fin 12)
    (control : ∀ i, i.val ≠ 0 → q i = p i + FirstReturn.turn (phase + i.val))
    (choice : Fin r → Bool) :
    liftLength p q choice = baseLength p q +
      2 * (4 * ((SectorCounts.sectors r phase 1).filter fun i => choice i = true).card +
        5 * ((SectorCounts.sectors r phase 0).filter fun i => choice i = true).card +
        (if choice 0 then defect (p 0) (q 0) else 0)) := by
  have hs : (∑ i, arcLength (p i) (q i) (choice i)) =
      (∑ i, distance (p i) (q i)) + 2 * (∑ i, if choice i then defect (p i) (q i) else 0) := by
    simp_rw [arc_formula]
    rw [sum_add_distrib, ← mul_sum]
  unfold liftLength baseLength
  rw [hs, selected_defect_sum p q control choice]
  omega

/-- Every bounded arithmetic lift is realized by actual independent arc choices. -/
theorem realize_numerical_lift {r phase P : ℕ} [NeZero r] (p q : Fin r → Fin 12)
    (control : ∀ i, i.val ≠ 0 → q i = p i + FirstReturn.turn (phase + i.val))
    (hnum : DodecagonArithmetic.NumericalLift r
      (SectorCounts.sectors r phase 1).card (SectorCounts.sectors r phase 0).card
      (defect (p 0) (q 0)) P) :
    ∃ choice : Fin r → Bool, liftLength p q choice = P := by
  obtain ⟨x, hx, y, hy, e, he⟩ := hnum
  obtain ⟨choice, hclose, hfour, hfive⟩ := FiniteSelections.exists_choice
    (SectorCounts.sectors r phase 1) (SectorCounts.sectors r phase 0) (0 : Fin r)
    (SectorCounts.zero_not_mem r phase 1) (SectorCounts.zero_not_mem r phase 0)
    (SectorCounts.sectors_disjoint r phase) x y hx hy e
  refine ⟨choice, ?_⟩
  rw [choice_formula p q control choice, hfour, hfive, hclose, base_formula p q control]
  exact he.symm

end RingLength


-- Source: Q1Dyadic.lean

/- The complete finite unique-dodecagon-factor dyadic-cycle argument.
The numerical mechanism is attributed to Jonas Jakob Gebendorfer's first-return
argument and finite ledger, as recorded in the arithmetic modules. -/
namespace Q1Dyadic
open SimpleGraph FactorMatching DodecagonArithmetic

lemma even_of_copy {V : Type*} {G : SimpleGraph V}
    (odd : ∀ m : ℕ, 1 ≤ m → ¬ cycleGraph (2*m+1) ⊑ G)
    {P : ℕ} (hP : 3 ≤ P) (C : (cycleGraph P).Copy G) : Even P := by
  by_contra hn
  obtain ⟨t, ht⟩ := Nat.not_even_iff_odd.mp hn
  have heq : P = 2*t+1 := by omega
  apply odd t (by omega)
  exact heq ▸ (show cycleGraph P ⊑ G from ⟨C⟩)

/-- Every finite cubic graph of girth at least twelve with a unique dodecagon
support through each vertex and no odd cycle contains a dyadic cycle.
No global edge coloring, vertex transitivity, order bound or no-C16 premise is used. -/
theorem exists_dyadic_cycle {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (cover : Cover G) (unique : Unique G) (girth : GirthTwelve G)
    (degree : ∀ v, G.degree v = 3)
    (odd : ∀ m : ℕ, 1 ≤ m → ¬ cycleGraph (2*m+1) ⊑ G) (x : V) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  obtain ⟨r, hr, phase, f, p, q, hport, hglue, hcontrol⟩ :=
    FirstReturn.exists_actual_ring cover unique girth degree odd x
  let : NeZero r := ⟨by omega⟩
  let a := (SectorCounts.sectors r phase 1).card
  let b := (SectorCounts.sectors r phase 0).card
  let c := RingLength.defect (p 0) (q 0)
  let m := 7*r-(4*a+5*b+c)
  have hbase : RingLength.baseLength p q = m := RingLength.base_formula p q hcontrol
  have hab : a+b+1=r := SectorCounts.counts_add r phase
  have hbalanced := SectorCounts.counts_balanced r phase hr
  have ha : a ≤ b+1 := hbalanced.1
  have hb : b ≤ a+1 := hbalanced.2
  have hc : c ≤ 5 := RingLength.closing_bound p q hport
  obtain ⟨C0, hbig0, _, _⟩ := DodecagonRingContradiction.exists_mixed_cycle_of_actual_ring
    cover unique girth degree r hr f p q hport hglue (fun _ => false)
  have hfalse : (r + ∑ i, DodecagonRingLift.arcLength (p i) (q i) false) = m := by
    calc _ = RingLength.baseLength p q := by simp [RingLength.baseLength, DodecagonRingLift.arcLength]
      _ = m := hbase
  have hmBig : 12 < m := hfalse ▸ hbig0
  have hpar : Even m := hfalse ▸ even_of_copy odd (by omega) C0
  have hgate := numerical_gate r a b c hr hab ha hb hc hpar
  rcases hgate with hshort | h12 | hdyadic
  · change m < 12 at hshort
    omega
  · obtain ⟨choice, hchoice⟩ := RingLength.realize_numerical_lift p q hcontrol h12
    obtain ⟨C, hbig, _, _⟩ := DodecagonRingContradiction.exists_mixed_cycle_of_actual_ring
      cover unique girth degree r hr f p q hport hglue choice
    change 12 < RingLength.liftLength p q choice at hbig
    rw [hchoice] at hbig
    omega
  · obtain ⟨k, hk, _, hnum⟩ := hdyadic
    obtain ⟨choice, hchoice⟩ := RingLength.realize_numerical_lift p q hcontrol hnum
    obtain ⟨C, _, _, _⟩ := DodecagonRingContradiction.exists_mixed_cycle_of_actual_ring
      cover unique girth degree r hr f p q hport hglue choice
    refine ⟨k, by omega, ?_⟩
    have hC : cycleGraph (RingLength.liftLength p q choice) ⊑ G := ⟨C⟩
    exact hchoice ▸ hC

/-- The same q1 closure with explicit short-cycle exclusions. -/
theorem exists_dyadic_of_forbidden {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (cover : Cover G) (unique : Unique G) (degree : ∀ v, G.degree v = 3)
    (odd : ∀ m : ℕ, 1 ≤ m → ¬ cycleGraph (2*m+1) ⊑ G)
    (four : ¬ cycleGraph 4 ⊑ G) (six : ¬ cycleGraph 6 ⊑ G)
    (eight : ¬ cycleGraph 8 ⊑ G) (ten : ¬ cycleGraph 10 ⊑ G) (x : V) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G :=
  exists_dyadic_cycle cover unique (girth_of_forbidden odd four six eight ten) degree odd x

end Q1Dyadic

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1_H2_R2.H1 := by
  intro V G _ _ x cover unique degree odd four six eight ten
  exact Q1Dyadic.exists_dyadic_of_forbidden cover unique degree odd four six eight ten x
