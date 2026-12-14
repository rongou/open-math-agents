import OMAStatements.S_arxiv_2310_20522

-- Credit: @dynamicwebpaige

/-!
# Reduction R1 for the Small Implicit Graph Conjecture (arXiv:2310.20522, Conjecture 1.7)

We reduce `OMA.S_arxiv_2310_20522.main` (logarithmic adjacency labelling for hereditary small
graph classes) by proving unconditionally:
1. Structural closure and monotonicity properties of `HasLogarithmicLabels`:
   - Empty class (`hasLogarithmicLabels_empty`) and subclass monotonicity
     (`hasLogarithmicLabels_mono`).
   - Complement invariance (`hasLogarithmicLabels_compl_of`, `hasLogarithmicLabels_compl_iff`).
   - Finite union closure (`hasLogarithmicLabels_union`, `hasLogarithmicLabels_biUnion`).
2. Complete bounded-order / finite-support theorem (`hasLogarithmicLabels_of_bounded_order`):
   every graph class with `C n = ∅` for all `n > N` admits logarithmic adjacency labels,
   yielding asymptotic tail invariance (`hasLogarithmicLabels_of_eventually_subset`).
3. Complete `0`-degenerate (edgeless) and complete-graph classes (`hasLogarithmicLabels_bot`,
   `hasLogarithmicLabels_top`, `hasLogarithmicLabels_zero_degenerate`,
   `hasLogarithmicLabels_zero_codegenerate`).

We then split the conjecture cleanly into two hypotheses:
- `H1`: The Kannan-Naor-Rudich (1992) bounded-degeneracy theorem: for every `d : ℕ`, the class
  of all `d`-degenerate finite simple graphs admits logarithmic adjacency labels. Using our
  unconditional complement invariance, union closure, and subclass monotonicity, `H1` resolves
  the conjecture for every class of bounded degeneracy or bounded co-degeneracy (covering
  forests, planar graphs, bounded-degree graphs, minor-closed classes, threshold graphs, and
  all their complements).
- `H2`: The remaining open case of the Small Implicit Graph Conjecture for hereditary small
  classes with unbounded degeneracy and unbounded co-degeneracy (containing, for every `d`,
  a graph with both an induced subgraph of minimum degree `> d` and an induced subgraph of
  co-minimum degree `> d`).
-/

namespace OMA.R_arxiv_2310_20522_R1

open scoped Classical
open OMA.S_arxiv_2310_20522 (GraphClass IsHereditary IsSmall HasLogarithmicLabels)

/-! ### Part 1: Monotonicity, complement invariance, and finite union closure -/

/-- The empty graph class trivially admits logarithmic adjacency labels. -/
theorem hasLogarithmicLabels_empty :
    HasLogarithmicLabels (fun _ => ∅) :=
  ⟨0, fun _ _ => false, fun _ _ h => False.elim h⟩

/-- Subclass monotonicity: if `C₁ n ⊆ C₂ n` for all `n`, logarithmic labels for `C₂`
restrict to logarithmic labels for `C₁`. -/
theorem hasLogarithmicLabels_mono {C₁ C₂ : GraphClass}
    (hsub : ∀ n, C₁ n ⊆ C₂ n) (h₂ : HasLogarithmicLabels C₂) :
    HasLogarithmicLabels C₁ := by
  obtain ⟨k, decode, hdec⟩ := h₂
  exact ⟨k, decode, fun n G hG => hdec n G (hsub n hG)⟩

/-- Complement closure: if `C` admits logarithmic adjacency labels, then so does the
complemented class `{G | Gᶜ ∈ C n}`, obtained by negating the decoder output. -/
theorem hasLogarithmicLabels_compl_of {C : GraphClass}
    (hC : HasLogarithmicLabels C) :
    HasLogarithmicLabels (fun n => {G | Gᶜ ∈ C n}) := by
  obtain ⟨k, decode, hdec⟩ := hC
  refine ⟨k, fun a b => !(decode a b), fun n G hG => ?_⟩
  obtain ⟨label, hlen, hadj⟩ := hdec n Gᶜ hG
  refine ⟨label, hlen, fun u v huv => ?_⟩
  have hgc : Gᶜ.Adj u v ↔ ¬ G.Adj u v := by
    simp [SimpleGraph.compl_adj, huv]
  have hdec' := hadj u v huv
  dsimp only
  generalize decode (label u) (label v) = b at hdec' ⊢
  cases b with
  | false =>
    simp only [Bool.not_false, iff_true]
    by_contra hnot
    exact Bool.false_ne_true (hdec'.mp (hgc.mpr hnot))
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, iff_false]
    exact hgc.mp (hdec'.mpr rfl)

/-- Complement invariance of logarithmic adjacency labelling. -/
theorem hasLogarithmicLabels_compl_iff (C : GraphClass) :
    HasLogarithmicLabels C ↔ HasLogarithmicLabels (fun n => {G | Gᶜ ∈ C n}) := by
  constructor
  · exact hasLogarithmicLabels_compl_of
  · intro h
    refine hasLogarithmicLabels_mono (fun n G hG => ?_) (hasLogarithmicLabels_compl_of h)
    simpa [compl_compl] using hG

/-- Binary union closure: prepending a 1-bit tag to each label combines logarithmic labelling
schemes for `C₁` and `C₂` into one for `C₁ ∪ C₂`. -/
theorem hasLogarithmicLabels_union {C₁ C₂ : GraphClass}
    (h₁ : HasLogarithmicLabels C₁) (h₂ : HasLogarithmicLabels C₂) :
    HasLogarithmicLabels (fun n => C₁ n ∪ C₂ n) := by
  obtain ⟨k₁, d₁, hd₁⟩ := h₁
  obtain ⟨k₂, d₂, hd₂⟩ := h₂
  let d : List Bool → List Bool → Bool := fun a b =>
    match a, b with
    | false :: a', false :: b' => d₁ a' b'
    | true :: a', true :: b' => d₂ a' b'
    | _, _ => false
  refine ⟨max k₁ k₂ + 1, d, fun n G hG => ?_⟩
  rcases hG with hG₁ | hG₂
  · obtain ⟨label, hlen, hadj⟩ := hd₁ n G hG₁
    refine ⟨fun v => false :: label v, fun v => ?_, fun u v huv => ?_⟩
    · have h1 := hlen v
      have hle : k₁ ≤ max k₁ k₂ := le_max_left k₁ k₂
      have hpos : 1 ≤ 1 + Nat.log 2 n := Nat.le_add_right 1 _
      simp only [List.length_cons]
      calc (label v).length + 1
          ≤ k₁ * (1 + Nat.log 2 n) + 1 := Nat.add_le_add_right h1 1
        _ ≤ max k₁ k₂ * (1 + Nat.log 2 n) + (1 + Nat.log 2 n) :=
            Nat.add_le_add (Nat.mul_le_mul_right _ hle) hpos
        _ = (max k₁ k₂ + 1) * (1 + Nat.log 2 n) := by ring
    · simpa [d] using hadj u v huv
  · obtain ⟨label, hlen, hadj⟩ := hd₂ n G hG₂
    refine ⟨fun v => true :: label v, fun v => ?_, fun u v huv => ?_⟩
    · have h2 := hlen v
      have hle : k₂ ≤ max k₁ k₂ := le_max_right k₁ k₂
      have hpos : 1 ≤ 1 + Nat.log 2 n := Nat.le_add_right 1 _
      simp only [List.length_cons]
      calc (label v).length + 1
          ≤ k₂ * (1 + Nat.log 2 n) + 1 := Nat.add_le_add_right h2 1
        _ ≤ max k₁ k₂ * (1 + Nat.log 2 n) + (1 + Nat.log 2 n) :=
            Nat.add_le_add (Nat.mul_le_mul_right _ hle) hpos
        _ = (max k₁ k₂ + 1) * (1 + Nat.log 2 n) := by ring
    · simpa [d] using hadj u v huv

/-- Finite indexed union closure of logarithmic adjacency labelling. -/
theorem hasLogarithmicLabels_biUnion {ι : Type*} (s : Finset ι) (F : ι → GraphClass)
    (hF : ∀ i ∈ s, HasLogarithmicLabels (F i)) :
    HasLogarithmicLabels (fun n => ⋃ i ∈ s, F i n) := by
  induction s using Finset.induction_on with
  | empty =>
    refine hasLogarithmicLabels_mono (fun n G hG => ?_) hasLogarithmicLabels_empty
    simp at hG
  | insert a t ha ih =>
    have ha' : HasLogarithmicLabels (F a) := hF a (Finset.mem_insert_self a t)
    have ht' : HasLogarithmicLabels (fun n => ⋃ i ∈ t, F i n) :=
      ih fun i hi => hF i (Finset.mem_insert_of_mem hi)
    refine hasLogarithmicLabels_mono (fun n G hG => ?_) (hasLogarithmicLabels_union ha' ht')
    simp only [Set.mem_iUnion, Finset.mem_insert] at hG
    rcases hG with ⟨i, rfl | hi, hGi⟩
    · exact Or.inl hGi
    · exact Or.inr (Set.mem_biUnion hi hGi)

/-! ### Part 2: Bounded-order classes and asymptotic tail invariance -/

private lemma takeWhile_id_replicate_true_append_false (m : ℕ) (rest : List Bool) :
    (List.replicate m true ++ false :: rest).takeWhile id = List.replicate m true := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp [List.replicate_succ, ih]

private lemma dropWhile_id_replicate_true_append_false (m : ℕ) (rest : List Bool) :
    (List.replicate m true ++ false :: rest).dropWhile id = false :: rest := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp [List.replicate_succ, ih]

/-- Every graph class of bounded vertex order (`C n = ∅` for all `n > N`) admits logarithmic
adjacency labels: each vertex stores its unary index followed by its full adjacency row,
requiring at most `2 * N` bits per vertex. -/
theorem hasLogarithmicLabels_of_bounded_order {C : GraphClass}
    (hbdd : ∃ N : ℕ, ∀ n : ℕ, N < n → C n = ∅) :
    HasLogarithmicLabels C := by
  obtain ⟨N, hN⟩ := hbdd
  let d : List Bool → List Bool → Bool := fun a b =>
    ((a.dropWhile id).tail[(b.takeWhile id).length]?).getD false
  refine ⟨2 * N, d, fun n G hG => ?_⟩
  have hn : n ≤ N := by
    by_contra hlt
    have hgt : N < n := Nat.lt_of_not_ge hlt
    rw [hN n hgt] at hG
    exact hG
  let label : Fin n → List Bool := fun v =>
    List.replicate v.val true ++ (false :: (List.finRange n).map (fun w => decide (G.Adj v w)))
  refine ⟨label, fun v => ?_, fun u v _ => ?_⟩
  · have hlen : (label v).length = v.val + 1 + n := by
      simp only [label, List.length_append, List.length_replicate, List.length_cons,
        List.length_map, List.length_finRange]
      omega
    have hle : (label v).length ≤ 2 * N := by
      have hv : v.val + 1 ≤ n := v.isLt
      omega
    have hpos : 1 ≤ 1 + Nat.log 2 n := Nat.le_add_right 1 _
    calc (label v).length
        ≤ 2 * N := hle
      _ = (2 * N) * 1 := (Nat.mul_one _).symm
      _ ≤ (2 * N) * (1 + Nat.log 2 n) := Nat.mul_le_mul_left _ hpos
  · have hdrop : ((label u).dropWhile id).tail =
        (List.finRange n).map (fun w => decide (G.Adj u w)) := by
      simp only [label, dropWhile_id_replicate_true_append_false, List.tail_cons]
    have htake : ((label v).takeWhile id).length = v.val := by
      simp only [label, takeWhile_id_replicate_true_append_false, List.length_replicate]
    have hidx : v.val < ((List.finRange n).map (fun w => decide (G.Adj u w))).length := by
      simp [v.isLt]
    have hget : (((List.finRange n).map (fun w => decide (G.Adj u w)))[v.val]?).getD false =
        decide (G.Adj u v) := by
      rw [List.getElem?_eq_getElem hidx]
      simp [List.getElem_finRange]
    simp only [d, hdrop, htake, hget, decide_eq_true_eq]

/-- Asymptotic tail invariance: if `C₁ n ⊆ C₂ n` for all sufficiently large `n > N` and `C₂`
admits logarithmic adjacency labels, then so does `C₁`. -/
theorem hasLogarithmicLabels_of_eventually_subset {C₁ C₂ : GraphClass} (N : ℕ)
    (hsub : ∀ n : ℕ, N < n → C₁ n ⊆ C₂ n) (h₂ : HasLogarithmicLabels C₂) :
    HasLogarithmicLabels C₁ := by
  let C_head : GraphClass := fun n => if n ≤ N then C₁ n else ∅
  have hhead : HasLogarithmicLabels C_head := by
    refine hasLogarithmicLabels_of_bounded_order ⟨N, fun n hn => ?_⟩
    simp [C_head, Nat.not_le.mpr hn]
  refine hasLogarithmicLabels_mono (fun n G hG => ?_) (hasLogarithmicLabels_union hhead h₂)
  by_cases hle : n ≤ N
  · exact Or.inl (by simp [C_head, hle, hG])
  · exact Or.inr (hsub n (Nat.lt_of_not_ge hle) hG)

/-! ### Part 3: Edgeless (`0`-degenerate) and complete-graph classes -/

/-- The class of edgeless graphs admits constant-zero-length adjacency labels (`k = 0`). -/
theorem hasLogarithmicLabels_bot :
    HasLogarithmicLabels (fun _ => {⊥}) := by
  refine ⟨0, fun _ _ => false, fun _ G hG => ?_⟩
  rw [Set.mem_singleton_iff] at hG
  subst hG
  exact ⟨fun _ => [], fun _ => by simp, fun _ _ _ => by simp⟩

/-- The class of complete graphs admits constant-zero-length adjacency labels (`k = 0`). -/
theorem hasLogarithmicLabels_top :
    HasLogarithmicLabels (fun _ => {⊤}) := by
  refine ⟨0, fun _ _ => true, fun _ G hG => ?_⟩
  rw [Set.mem_singleton_iff] at hG
  subst hG
  exact ⟨fun _ => [], fun _ => by simp, fun _ _ huv => by simp [huv]⟩

/-- Every `0`-degenerate finite simple graph is edgeless. -/
lemma eq_bot_of_zero_degenerate {n : ℕ} {G : SimpleGraph (Fin n)}
    (hdeg : ∀ S : Finset (Fin n), S.Nonempty →
      ∃ v ∈ S, (S.filter (fun u => G.Adj v u)).card ≤ 0) :
    G = ⊥ := by
  ext u v
  simp only [SimpleGraph.bot_adj, iff_false]
  intro huv
  obtain ⟨w, hw, hcard⟩ := hdeg {u, v} ⟨u, by simp⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl
  · have hmem : v ∈ ({w, v} : Finset (Fin n)).filter (fun x => G.Adj w x) := by
      simp [huv]
    have hpos : 0 < (({w, v} : Finset (Fin n)).filter (fun x => G.Adj w x)).card :=
      Finset.card_pos.mpr ⟨v, hmem⟩
    omega
  · have hmem : u ∈ ({u, w} : Finset (Fin n)).filter (fun x => G.Adj w x) := by
      simp [huv.symm]
    have hpos : 0 < (({u, w} : Finset (Fin n)).filter (fun x => G.Adj w x)).card :=
      Finset.card_pos.mpr ⟨u, hmem⟩
    omega

/-- The class of all `0`-degenerate graphs admits logarithmic adjacency labels. -/
theorem hasLogarithmicLabels_zero_degenerate :
    HasLogarithmicLabels (fun n => {G : SimpleGraph (Fin n) |
      ∀ S : Finset (Fin n), S.Nonempty →
        ∃ v ∈ S, (S.filter (fun u => G.Adj v u)).card ≤ 0}) :=
  hasLogarithmicLabels_mono (fun _ _ hG => Set.mem_singleton_iff.mpr (eq_bot_of_zero_degenerate hG))
    hasLogarithmicLabels_bot

/-- The class of all co-`0`-degenerate graphs admits logarithmic adjacency labels. -/
theorem hasLogarithmicLabels_zero_codegenerate :
    HasLogarithmicLabels (fun n => {G : SimpleGraph (Fin n) |
      ∀ S : Finset (Fin n), S.Nonempty →
        ∃ v ∈ S, (S.filter (fun u => Gᶜ.Adj v u)).card ≤ 0}) := by
  refine hasLogarithmicLabels_mono (fun _ _ hG => ?_)
    (hasLogarithmicLabels_compl_of hasLogarithmicLabels_zero_degenerate)
  intro S hS
  obtain ⟨v, hv, hcard⟩ := hG S hS
  refine ⟨v, hv, ?_⟩
  convert hcard

/-! ### Part 4: Reduction of the Small Implicit Graph Conjecture to `H1` and `H2` -/

/-- Kannan-Naor-Rudich (1992) bounded-degeneracy adjacency labelling theorem: for every `d : ℕ`,
the class of all `d`-degenerate finite simple graphs admits logarithmic adjacency labels. -/
def H1 : Prop :=
  ∀ d : ℕ,
    HasLogarithmicLabels
      (fun n => {G : SimpleGraph (Fin n) |
        ∀ S : Finset (Fin n), S.Nonempty →
          ∃ v ∈ S, (S.filter (fun u => G.Adj v u)).card ≤ d})

/-- Remaining open case of the Small Implicit Graph Conjecture: every hereditary small graph
class containing, for each `d : ℕ`, a graph with both an induced subgraph of minimum degree
`> d` and an induced subgraph of co-minimum degree `> d` admits logarithmic adjacency labels. -/
def H2 : Prop :=
  ∀ C : GraphClass, IsHereditary C → IsSmall C →
    (∀ d : ℕ, ∃ (n : ℕ) (G : SimpleGraph (Fin n)), G ∈ C n ∧
      (∃ S : Finset (Fin n), S.Nonempty ∧
        ∀ v ∈ S, d < (S.filter (fun u => G.Adj v u)).card) ∧
      (∃ T : Finset (Fin n), T.Nonempty ∧
        ∀ v ∈ T, d < (T.filter (fun u => Gᶜ.Adj v u)).card)) →
    HasLogarithmicLabels C

/-- Reduction of `OMA.S_arxiv_2310_20522.main` to `H1` and `H2`. -/
theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2310_20522.main := by
  intro h1 h2 C hHer hSmall
  by_cases hDeg :
      ∃ d : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G ∈ C n →
        (∀ S : Finset (Fin n), S.Nonempty →
          ∃ v ∈ S, (S.filter (fun u => G.Adj v u)).card ≤ d) ∨
        (∀ S : Finset (Fin n), S.Nonempty →
          ∃ v ∈ S, (S.filter (fun u => Gᶜ.Adj v u)).card ≤ d)
  · obtain ⟨d, hd⟩ := hDeg
    have hD : HasLogarithmicLabels
        (fun n => {G : SimpleGraph (Fin n) |
          ∀ S : Finset (Fin n), S.Nonempty →
            ∃ v ∈ S, (S.filter (fun u => G.Adj v u)).card ≤ d}) := h1 d
    have hCD : HasLogarithmicLabels
        (fun n => {G : SimpleGraph (Fin n) |
          ∀ S : Finset (Fin n), S.Nonempty →
            ∃ v ∈ S, (S.filter (fun u => Gᶜ.Adj v u)).card ≤ d}) := by
      refine hasLogarithmicLabels_mono (fun _ _ hG => ?_) (hasLogarithmicLabels_compl_of hD)
      intro S hS
      obtain ⟨v, hv, hcard⟩ := hG S hS
      refine ⟨v, hv, ?_⟩
      convert hcard
    refine hasLogarithmicLabels_mono (fun n G hG => ?_) (hasLogarithmicLabels_union hD hCD)
    exact hd n G hG
  · apply h2 C hHer hSmall
    intro d
    push Not at hDeg
    obtain ⟨n, G, hG, h1', h2'⟩ := hDeg d
    exact ⟨n, G, hG, h1', h2'⟩

end OMA.R_arxiv_2310_20522_R1
