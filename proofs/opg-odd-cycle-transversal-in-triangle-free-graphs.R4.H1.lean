import OMAReductions.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R4
import Mathlib.Tactic

-- Step opg-odd-cycle-transversal-in-triangle-free-graphs.R4.H1
-- Credit: @theopavlove
-- A five-cycle core with single-part attachments and at most 8/29 exceptional vertices
-- leaves a bipartite graph after deleting the pairs between the two smallest adjacent
-- parts and all edges inside the exceptional set (Mantel). Count: (n-t)^2/25 + t^2/4 <= n^2/25
-- because 29 t <= 8 n.


namespace Mantel

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- In a triangle-free graph, two adjacent vertices have disjoint neighbourhoods:
a common neighbour would span a triangle. -/
lemma disjoint_neighborFinset {H : SimpleGraph α} [DecidableRel H.Adj] [DecidableEq α]
    (h : H.CliqueFree 3) {u v : α} (huv : H.Adj u v) :
    Disjoint (H.neighborFinset u) (H.neighborFinset v) := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  simp only [SimpleGraph.mem_neighborFinset] at hx hx'
  exact h {u, v, x} (SimpleGraph.is3Clique_triple_iff.mpr ⟨huv, hx, hx'⟩)

/-- In a triangle-free graph, the degrees of two adjacent vertices sum to at most `n`. -/
lemma degree_add_degree_le_card {H : SimpleGraph α} [DecidableRel H.Adj] [DecidableEq α]
    (h : H.CliqueFree 3) {u v : α} (huv : H.Adj u v) :
    H.degree u + H.degree v ≤ Fintype.card α := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  calc
    #(H.neighborFinset u) + #(H.neighborFinset v)
        = #(H.neighborFinset u ∪ H.neighborFinset v) := by
          rw [Finset.card_union_of_disjoint (disjoint_neighborFinset h huv)]
    _ ≤ #(Finset.univ : Finset α) := Finset.card_le_card (Finset.subset_univ _)
    _ = Fintype.card α := Finset.card_univ

/-- Summing the first coordinate over the set of ordered adjacent pairs. -/
lemma sum_adj_fst {H : SimpleGraph α} [DecidableRel H.Adj] (f : α → ℝ) :
    ∑ p ∈ (Finset.univ.filter fun p : α × α => H.Adj p.1 p.2), f p.1
      = ∑ x, f x * (H.degree x : ℝ) := by
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  have h2 : ∑ y : α, (if H.Adj x y then (1 : ℝ) else 0) = (H.degree x : ℝ) := by
    rw [← Finset.sum_filter, ← SimpleGraph.neighborFinset_eq_filter, Finset.sum_const,
      SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul, mul_one]
  rw [← h2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by by_cases hxy : H.Adj x y <;> simp [hxy]

/-- Summing the second coordinate over the set of ordered adjacent pairs. -/
lemma sum_adj_snd {H : SimpleGraph α} [DecidableRel H.Adj] (f : α → ℝ) :
    ∑ p ∈ (Finset.univ.filter fun p : α × α => H.Adj p.1 p.2), f p.2
      = ∑ x, f x * (H.degree x : ℝ) := by
  rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  have hfil : (Finset.univ.filter fun x => H.Adj x y) = (Finset.univ.filter fun x => H.Adj y x) :=
    Finset.filter_congr fun x _ => SimpleGraph.adj_comm H x y
  have h2 : ∑ x : α, (if H.Adj x y then (1 : ℝ) else 0) = (H.degree y : ℝ) := by
    rw [← Finset.sum_filter, hfil, ← SimpleGraph.neighborFinset_eq_filter, Finset.sum_const,
      SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul, mul_one]
  rw [← h2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by by_cases hxy : H.Adj x y <;> simp [hxy]

/-- The degree sum over the ordered adjacent pairs, in terms of the sum of squared degrees. -/
lemma sum_adj_add {H : SimpleGraph α} [DecidableRel H.Adj] (f : α → ℝ) :
    ∑ p ∈ (Finset.univ.filter fun p : α × α => H.Adj p.1 p.2), (f p.1 + f p.2)
      = 2 * ∑ x, f x * (H.degree x : ℝ) := by
  rw [Finset.sum_add_distrib, sum_adj_fst (H := H) f, sum_adj_snd (H := H) f, two_mul]

/-- The number of ordered adjacent pairs, computed as the sum of `1` over them. -/
lemma sum_adj_one {H : SimpleGraph α} [DecidableRel H.Adj] :
    ∑ _p ∈ (Finset.univ.filter fun p : α × α => H.Adj p.1 p.2), (1 : ℝ)
      = 2 * (H.edgeFinset.card : ℝ) := by
  rw [sum_adj_fst (H := H) (f := fun _ => (1 : ℝ))]
  simp only [one_mul]
  rw [← Nat.cast_sum, SimpleGraph.sum_degrees_eq_twice_card_edges]
  push_cast
  ring

/-- The key counting estimate: the sum of `deg u + deg v` over ordered adjacent pairs `(u, v)`
is at most `n` times the number of ordered adjacent pairs. -/
lemma sum_adj_degree_le {H : SimpleGraph α} [DecidableRel H.Adj] [DecidableEq α]
    (h : H.CliqueFree 3) :
    ∑ p ∈ (Finset.univ.filter fun p : α × α => H.Adj p.1 p.2),
        ((H.degree p.1 : ℝ) + (H.degree p.2 : ℝ))
      ≤ (Fintype.card α : ℝ) * (2 * (H.edgeFinset.card : ℝ)) := by
  have hterm : ∀ p ∈ (Finset.univ.filter fun p : α × α => H.Adj p.1 p.2),
      ((H.degree p.1 : ℝ) + (H.degree p.2 : ℝ)) ≤ (Fintype.card α : ℝ) := by
    intro p hp
    have hadj : H.Adj p.1 p.2 := (Finset.mem_filter.mp hp).2
    have := degree_add_degree_le_card h hadj
    exact_mod_cast this
  have hconst : ∑ _p ∈ (Finset.univ.filter fun p : α × α => H.Adj p.1 p.2),
      (Fintype.card α : ℝ) = (Fintype.card α : ℝ) * (2 * (H.edgeFinset.card : ℝ)) := by
    rw [← sum_adj_one (H := H), Finset.mul_sum]
    simp
  calc
    ∑ p ∈ (Finset.univ.filter fun p : α × α => H.Adj p.1 p.2),
        ((H.degree p.1 : ℝ) + (H.degree p.2 : ℝ))
      ≤ ∑ _p ∈ (Finset.univ.filter fun p : α × α => H.Adj p.1 p.2), (Fintype.card α : ℝ) :=
        Finset.sum_le_sum hterm
    _ = (Fintype.card α : ℝ) * (2 * (H.edgeFinset.card : ℝ)) := hconst

theorem card_edges_le {α : Type*} [Fintype α] [DecidableEq α] (H : SimpleGraph α) [DecidableRel H.Adj]
    (h : H.CliqueFree 3) :
    (H.edgeFinset.card : ℝ) ≤ (Fintype.card α : ℝ) ^ 2 / 4 := by
  classical
  -- Step 1: the sum of the squares of the degrees is at most `n * #E`.
  have hsum : ∑ p ∈ (Finset.univ.filter fun p : α × α => H.Adj p.1 p.2),
      ((H.degree p.1 : ℝ) + (H.degree p.2 : ℝ)) = 2 * ∑ x, (H.degree x : ℝ) ^ 2 := by
    rw [sum_adj_add (H := H) (f := fun x => (H.degree x : ℝ))]
    congr 1
    exact Finset.sum_congr rfl fun x _ => by ring
  have hle := sum_adj_degree_le (H := H) h
  rw [hsum] at hle
  have hDle : ∑ x, (H.degree x : ℝ) ^ 2 ≤ (Fintype.card α : ℝ) * (H.edgeFinset.card : ℝ) := by
    linarith
  -- Step 2: Cauchy-Schwarz.
  have hdeg : ∑ x, (H.degree x : ℝ) = 2 * (H.edgeFinset.card : ℝ) := by
    rw [← Nat.cast_sum, SimpleGraph.sum_degrees_eq_twice_card_edges]
    push_cast
    ring
  have hcs : (2 * (H.edgeFinset.card : ℝ)) ^ 2
      ≤ (Fintype.card α : ℝ) * ∑ x, (H.degree x : ℝ) ^ 2 := by
    have hsq : (∑ x : α, (H.degree x : ℝ)) ^ 2
        ≤ (Fintype.card α : ℝ) * ∑ x : α, (H.degree x : ℝ) ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset α))
        (f := fun x : α => (H.degree x : ℝ))
    rwa [hdeg] at hsq
  -- Step 3: combine.
  have hn : (0 : ℝ) ≤ (Fintype.card α : ℝ) := Nat.cast_nonneg _
  have hnD : (Fintype.card α : ℝ) * ∑ x, (H.degree x : ℝ) ^ 2
      ≤ (Fintype.card α : ℝ) * ((Fintype.card α : ℝ) * (H.edgeFinset.card : ℝ)) :=
    mul_le_mul_of_nonneg_left hDle hn
  have h4 : 4 * (H.edgeFinset.card : ℝ) ^ 2
      ≤ (Fintype.card α : ℝ) ^ 2 * (H.edgeFinset.card : ℝ) := by
    nlinarith [hcs, hnD]
  rcases Nat.eq_zero_or_pos H.edgeFinset.card with hE | hE
  · rw [hE]
    push_cast
    positivity
  · have hE' : (0 : ℝ) < (H.edgeFinset.card : ℝ) := by exact_mod_cast hE
    have h4' : (4 * (H.edgeFinset.card : ℝ)) * (H.edgeFinset.card : ℝ)
        ≤ ((Fintype.card α : ℝ) ^ 2) * (H.edgeFinset.card : ℝ) := by linarith
    have hfin : 4 * (H.edgeFinset.card : ℝ) ≤ (Fintype.card α : ℝ) ^ 2 :=
      le_of_mul_le_mul_right h4' hE'
    linarith

end Mantel

open SimpleGraph Finset
open scoped BigOperators

namespace OMAH1

def cF (i0 : Fin 5) (k : Fin 5) : Bool := decide (Odd ((k.val + 9 - i0.val) % 5))

theorem cF_adj : ∀ (i0 k k' : Fin 5),
    (k' = k + 1 ∨ k = k' + 1) → ¬ (k = i0 ∧ k' = i0 + 1) → ¬ (k = i0 + 1 ∧ k' = i0) →
    cF i0 k ≠ cF i0 k' := by
  decide

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem mk_eq (a b u v : V) :
    Sym2.mk a b = Sym2.mk u v ↔ (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
  have := Sym2.mk_eq_mk_iff (p := (a, b)) (q := (u, v))
  simpa [Prod.ext_iff, Prod.swap_prod_mk] using this

theorem mem_pairs (P : Fin 5 → Finset V) (i0 : Fin 5) (u v : V) :
    Sym2.mk u v ∈ ((P i0 ×ˢ P (i0 + 1)).image (fun p : V × V => Sym2.mk p.1 p.2)) ↔
      (u ∈ P i0 ∧ v ∈ P (i0 + 1)) ∨ (u ∈ P (i0 + 1) ∧ v ∈ P i0) := by
  classical
  simp only [Finset.mem_image, Finset.mem_product]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, hab⟩
    rw [mk_eq] at hab
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr ⟨hb, ha⟩
  · rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
    · exact ⟨(u, v), ⟨hu, hv⟩, (mk_eq u v u v).mpr (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨(v, u), ⟨hv, hu⟩, (mk_eq v u u v).mpr (Or.inr ⟨rfl, rfl⟩)⟩

/-- Mantel: a triangle-free graph on `m` vertices has at most `m^2/4` edges. -/
theorem mantel {α : Type*} [Fintype α] [DecidableEq α] (H : SimpleGraph α) [DecidableRel H.Adj]
    (h : H.CliqueFree 3) :
    (H.edgeFinset.card : ℝ) ≤ (Fintype.card α : ℝ) ^ 2 / 4 :=
  Mantel.card_edges_le H h

end OMAH1

open OMAH1

theorem OMA.solution : OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R4.H1 := by
  intro V instV G hG hcore
  classical
  obtain ⟨label, att, hadj, hatch, hbound⟩ := hcore
  set T : Finset V := Finset.univ.filter (fun v => label v = none) with hTdef
  set P : Fin 5 → Finset V := fun i => Finset.univ.filter (fun v => label v = some i) with hPdef
  set n : ℕ := Fintype.card V with hndef
  set t : ℕ := T.card with htdef
  have hPm : ∀ (i : Fin 5) (v : V), v ∈ P i ↔ label v = some i := by
    intro i v; rw [hPdef]; simp
  have hTm : ∀ v : V, v ∈ T ↔ label v = none := by
    intro v; rw [hTdef]; simp
  have htcard : t = Nat.card {v : V // label v = none} := by
    rw [htdef, hTdef, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hbound' : 29 * t ≤ 8 * n := by rw [hndef, htcard]; exact hbound
  -- partition of the vertex set
  have hdisj : ∀ i j : Fin 5, i ≠ j → Disjoint (P i) (P j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro v hi hj
    rw [hPm] at hi hj
    rw [hi] at hj
    exact hij (Option.some.inj hj)
  have hbij : (Finset.univ.biUnion P) = Finset.univ.filter (fun v => label v ≠ none) := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, hPm]
    constructor
    · rintro ⟨i, hi⟩; rw [hi]; exact Option.some_ne_none i
    · intro h
      obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp h
      exact ⟨i, hi⟩
  have hsumP : ∑ i : Fin 5, (P i).card = n - t := by
    have hcard : (Finset.univ.biUnion P).card = ∑ i : Fin 5, (P i).card := by
      rw [Finset.card_biUnion (fun i _ j _ hij => hdisj i j hij)]

    have hcomp : (Finset.univ.filter (fun v => label v ≠ none)).card = n - t := by
      have hdisjT : Disjoint T (Finset.univ.filter (fun v => label v ≠ none)) := by
        rw [Finset.disjoint_left]
        intro v hv hv'
        rw [hTm] at hv
        rw [Finset.mem_filter] at hv'
        exact hv'.2 hv
      have hunion : T ∪ (Finset.univ.filter (fun v => label v ≠ none)) = Finset.univ := by
        ext v
        simp only [Finset.mem_union, Finset.mem_filter, hTm, Finset.mem_univ, iff_true]
        by_cases h : label v = none
        · left; exact h
        · right; exact ⟨trivial, h⟩
      have h1 : t + (Finset.univ.filter (fun v => label v ≠ none)).card = n := by
        have hc := Finset.card_union_of_disjoint hdisjT
        rw [hunion] at hc
        rw [htdef, hndef]
        simp only [Finset.card_univ] at hc
        omega
      omega
    rw [← hcard, hbij, hcomp]
  have hsum2 : ∑ i : Fin 5, ((P i).card : ℝ) = ((n - t : ℕ) : ℝ) := by
    have h : ((∑ i : Fin 5, (P i).card : ℕ) : ℝ) = ((n - t : ℕ) : ℝ) := by rw [hsumP]
    simpa using h
  have hshift : ∑ i : Fin 5, ((P (i + 1)).card : ℝ) = ∑ i : Fin 5, ((P i).card : ℝ) := by
    refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_univ _
    · intro i _ j _ hij; exact add_right_cancel hij
    · intro j _; exact ⟨j - 1, Finset.mem_univ _, by simp⟩
    · intro i _; rfl
  have htotal : ∑ i : Fin 5, (((P i).card : ℝ) + ((P (i + 1)).card : ℝ))
      = 2 * ((n - t : ℕ) : ℝ) := by
    rw [Finset.sum_add_distrib, hshift, hsum2]; ring
  obtain ⟨i0, hi0⟩ : ∃ i0 : Fin 5, ((P i0).card : ℝ) + ((P (i0 + 1)).card : ℝ)
      ≤ 2 * ((n - t : ℕ) : ℝ) / 5 := by
    by_contra h
    push_neg at h
    have hlt : ∑ i : Fin 5, (2 * ((n - t : ℕ) : ℝ) / 5)
        < ∑ i : Fin 5, (((P i).card : ℝ) + ((P (i + 1)).card : ℝ)) :=
      Finset.sum_lt_sum (fun i _ => le_of_lt (h i)) ⟨0, Finset.mem_univ _, h 0⟩
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, htotal] at hlt
    linarith
  -- the deleted sets
  set S1 : Finset (Sym2 V) := (P i0 ×ˢ P (i0 + 1)).image (fun p : V × V => Sym2.mk p.1 p.2) with hS1def
  set S2 : Finset (Sym2 V) := (G.induce (↑T : Set V)).edgeFinset.image (Sym2.map (Subtype.val)) with hS2def
  -- counting
  have hcard1 : ((S1.card : ℝ)) ≤ ((P i0).card : ℝ) * ((P (i0 + 1)).card : ℝ) := by
    have h : S1.card ≤ (P i0).card * (P (i0 + 1)).card := by
      rw [hS1def]
      exact le_trans Finset.card_image_le (by rw [Finset.card_product])
    exact_mod_cast h
  have hcf : (G.induce (↑T : Set V)).CliqueFree 3 := by
    intro s hs
    rw [SimpleGraph.isNClique_iff] at hs
    obtain ⟨hcl, hcard⟩ := hs
    rw [SimpleGraph.isClique_iff] at hcl
    have hmain : G.IsNClique 3 (Finset.image (fun x : ↥(↑T : Set V) => (x : V)) s) := by
      rw [SimpleGraph.isNClique_iff]
      refine ⟨?_, ?_⟩
      · rw [SimpleGraph.isClique_iff]
        intro a ha b hb hab
        obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
        exact SimpleGraph.induce_adj.mp (hcl ha' hb' (fun h => hab (by rw [h])))
      · rw [Finset.card_image_of_injective _ Subtype.val_injective, hcard]
    exact hG _ hmain
  have hcard2 : (S2.card : ℝ) ≤ (t : ℝ) ^ 2 / 4 := by
    rw [hS2def]
    have himg : ((G.induce (↑T : Set V)).edgeFinset.image (Sym2.map (Subtype.val))).card
        ≤ (G.induce (↑T : Set V)).edgeFinset.card := Finset.card_image_le
    have hcast : (((G.induce (↑T : Set V)).edgeFinset.image (Sym2.map (Subtype.val))).card : ℝ)
        ≤ ((G.induce (↑T : Set V)).edgeFinset.card : ℝ) := by exact_mod_cast himg
    have hm : ((G.induce (↑T : Set V)).edgeFinset.card : ℝ)
        ≤ ((T.card : ℕ) : ℝ) ^ 2 / 4 := by
      have h1 := mantel (G.induce (↑T : Set V)) hcf
      have hcardT : ((Fintype.card ↥(↑T : Set V) : ℕ) : ℝ) = ((T.card : ℕ) : ℝ) := by
        rw [show Fintype.card ↥(↑T : Set V) = T.card from Fintype.card_coe T]
      rwa [hcardT] at h1
    have htcast : ((T.card : ℕ) : ℝ) = (t : ℝ) := by rw [htdef]
    calc (((G.induce (↑T : Set V)).edgeFinset.image (Sym2.map (Subtype.val))).card : ℝ)
        ≤ ((G.induce (↑T : Set V)).edgeFinset.card : ℝ) := hcast
      _ ≤ ((T.card : ℕ) : ℝ) ^ 2 / 4 := hm
      _ = (t : ℝ) ^ 2 / 4 := by rw [htcast]
  -- the colouring
  let col : V → Bool := fun v =>
    match label v with
    | some k => cF i0 k
    | none => !(cF i0 (att v))
  have hmemS2 : ∀ u v : V, u ∈ T → v ∈ T → G.Adj u v → Sym2.mk u v ∈ S2 := by
    intro u v hu hv huv
    rw [hS2def]
    refine Finset.mem_image.mpr ⟨Sym2.mk ⟨u, by simpa using hu⟩ ⟨v, by simpa using hv⟩, ?_, ?_⟩
    · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact SimpleGraph.induce_adj.mpr huv
    · simp
  have hcol : ∀ u v : V, G.Adj u v → Sym2.mk u v ∉ S1 ∪ S2 → col u ≠ col v := by
    intro u v huv huvS
    have hnS1 : Sym2.mk u v ∉ S1 := fun h => huvS (Finset.mem_union_left _ h)
    have hnS2 : Sym2.mk u v ∉ S2 := fun h => huvS (Finset.mem_union_right _ h)
    by_cases h1 : label u = none
    · by_cases h2 : label v = none
      · exact absurd (hmemS2 u v ((hTm u).mpr h1) ((hTm v).mpr h2) huv) hnS2
      · obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp h2
        have hatt : j = att u := hatch u v j h1 hj huv
        simp only [col, h1, hj]
        rw [← hatt]
        cases cF i0 (att u) <;> simp
    · obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp h1
      by_cases h2 : label v = none
      · -- v exceptional, u core : j = att v, and label u = some k
        have hatt : k = att v := hatch v u k h2 hk huv.symm
        simp only [col, h2, hk]
        rw [← hatt]
        cases cF i0 (att v) <;> simp
      · obtain ⟨k', hk'⟩ := Option.ne_none_iff_exists'.mp h2
        have hcyc := hadj u v k k' hk hk' huv
        have hnS1' : Sym2.mk u v ∉ (P i0 ×ˢ P (i0 + 1)).image (fun p : V × V => Sym2.mk p.1 p.2) := by
          rwa [hS1def] at hnS1
        have hnot1 : ¬ (k = i0 ∧ k' = i0 + 1) := by
          rintro ⟨h1, h2⟩
          rw [h1] at hk
          rw [h2] at hk'
          exact hnS1' ((mem_pairs P i0 u v).mpr
            (Or.inl ⟨(hPm i0 u).mpr hk, (hPm (i0 + 1) v).mpr hk'⟩))
        have hnot2 : ¬ (k = i0 + 1 ∧ k' = i0) := by
          rintro ⟨h1, h2⟩
          rw [h1] at hk
          rw [h2] at hk'
          exact hnS1' ((mem_pairs P i0 u v).mpr
            (Or.inr ⟨(hPm (i0 + 1) u).mpr hk, (hPm i0 v).mpr hk'⟩))
        simp only [col, hk, hk']
        exact cF_adj i0 k k' hcyc hnot1 hnot2
  refine ⟨S1 ∪ S2, ?_, ?_⟩
  · have hScard : ((S1 ∪ S2).card : ℝ) ≤ ((P i0).card : ℝ) * ((P (i0 + 1)).card : ℝ) + (t : ℝ) ^ 2 / 4 := by
      have h := Finset.card_union_le S1 S2
      have : ((S1 ∪ S2).card : ℝ) ≤ (S1.card : ℝ) + (S2.card : ℝ) := by exact_mod_cast h
      linarith
    have hx : (0:ℝ) ≤ ((P i0).card : ℝ) := by positivity
    have hnt : ((n - t : ℕ) : ℝ) = (n : ℝ) - (t : ℝ) := by
      have hle : t ≤ n := by
        have h := hsumP
        have := Nat.zero_le (∑ i : Fin 5, (P i).card)
        omega
      rw [Nat.cast_sub hle]
    have hprod : ((P i0).card : ℝ) * ((P (i0 + 1)).card : ℝ) ≤ ((n : ℝ) - (t : ℝ)) ^ 2 / 25 := by
      have hy : (0:ℝ) ≤ ((P (i0 + 1)).card : ℝ) := by positivity
      rw [hnt] at hi0
      nlinarith [hi0, sq_nonneg (((P i0).card : ℝ) - ((P (i0 + 1)).card : ℝ))]
    have hfin : ((n : ℝ) - (t : ℝ)) ^ 2 / 25 + (t : ℝ) ^ 2 / 4 ≤ (n : ℝ) ^ 2 / 25 := by
      have ht0 : (0:ℝ) ≤ (t : ℝ) := by positivity
      have hb : (29:ℝ) * (t : ℝ) ≤ 8 * (n : ℝ) := by exact_mod_cast hbound'
      nlinarith [hb, ht0]
    linarith
  · intro v w hw
    have hc : (G.deleteEdges ((S1 ∪ S2 : Finset (Sym2 V)) : Set (Sym2 V))).Coloring Bool :=
      SimpleGraph.Coloring.mk col (fun {a b} hab => by
        rw [SimpleGraph.deleteEdges_adj] at hab
        exact hcol a b hab.1 (by simpa using hab.2))
    have := hc.even_length_iff_congr w
    exact this.mpr Iff.rfl
