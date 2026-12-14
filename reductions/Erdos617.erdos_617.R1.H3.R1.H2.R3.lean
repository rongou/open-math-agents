-- Credit: @MBimrose
import OMAReductions.R_Erdos617_erdos_617_R1_H3_R1
import Mathlib

/-!
# Erdős–Gyárfás, sparse pivot: the sparse end of the colour-`0` range

Parent step `Erdos617.erdos_617.R1.H3.R1.H2`: for every `r ≥ 7` and every colouring `c` of the
pairs of `Fin (r^2+1)` by `r` colours, if colour `0` occurs on at most `r * (r^2 + 1)` ordered
pairs, then some `r+1`-set misses a colour.

This reduction splits the hypothesis on the number of colour-`0` ordered pairs at the level where
the proof stops being an open problem:

* `H1` — colour `0` occurs on at most `(r-1) * (r^2+1)` ordered pairs.  This half is **PROVED**
  in this file (`h1_proved`): the colour-`0` graph then has average degree at most `r-1`, so its
  complement has more edges than the Turán graph `T(r^2+1, r)`, hence an `(r+1)`-clique, i.e. an
  `(r+1)`-set with no colour-`0` pair.  No Erdős–Gyárfás content is used.
* `H2` — the remaining window `(r-1) * (r^2+1) < colour-0 pairs ≤ r * (r^2+1)`.  Strictly weaker
  than the parent step; this is where the open content sits.

`main` is a fully proved case split on the size of that colour class, so `H1` and `H2` together
give the parent step.  Each hypothesis mentions neither the parent step, nor the other hypothesis,
nor `main`.
-/

namespace OMA.R_Erdos617_erdos_617_R1_H3_R1_H2_R3

open Finset

/- ## Two elementary counting facts -/

/-- The number of ordered pairs satisfying a symmetric relation is the sum of its star degrees. -/
private lemma card_pairs_eq_sum_starDeg {m : ℕ} (R : Fin m → Fin m → Prop) [DecidableRel R]
    (hR : ∀ u v, R u v ↔ R v u) :
    ((Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 ≠ p.2 ∧ R p.1 p.2)).card
      = ∑ v, ((univ.erase v).filter fun u => R u v).card := by
  have hL : ((Finset.univ : Finset (Fin m × Fin m)).filter
        (fun p => p.1 ≠ p.2 ∧ R p.1 p.2)).card
      = ∑ v, ∑ u, if (u ≠ v ∧ R u v) then 1 else 0 := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
    by_cases h : u ≠ v
    · have hvu : v ≠ u := fun hvu => h hvu.symm
      have hc : (R v u ↔ R u v) := (hR u v).symm
      simp [h, hvu, hc]
    · have huv : u = v := not_not.mp h
      subst huv
      simp
  rw [hL]
  refine Finset.sum_congr rfl fun v _ => ?_
  have h1 : (∑ u, (if (u ≠ v ∧ R u v) then 1 else 0))
      = ∑ u ∈ univ.erase v, (if (u ≠ v ∧ R u v) then 1 else 0) := by
    refine (Finset.sum_subset (s₁ := univ.erase v) (s₂ := univ) (fun x _ => by simp) ?_).symm
    intro x _ hx
    have hxv : x = v := by simpa [Finset.mem_erase] using hx
    subst hxv
    simp
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, h1]
  refine Finset.sum_congr rfl fun u hu => ?_
  have huv : u ≠ v := by simpa using hu
  simp [huv]

/-- A graph whose adjacency is `u ≠ v ∧ R u v` has twice as many edges as many ordered pairs
satisfy `R`. -/
private lemma two_mul_card_edgeFinset {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]
    (R : Fin m → Fin m → Prop) [DecidableRel R] (hR : ∀ u v, R u v ↔ R v u)
    (hAdj : ∀ u v, H.Adj u v ↔ u ≠ v ∧ R u v) :
    2 * #H.edgeFinset
      = ((Finset.univ : Finset (Fin m × Fin m)).filter
        (fun p => p.1 ≠ p.2 ∧ R p.1 p.2)).card := by
  have hdeg : ∀ v : Fin m, H.degree v = ((univ.erase v).filter fun u => R u v).card := by
    intro v
    have hn : H.neighborFinset v = (univ.erase v).filter (fun u => R u v) := by
      ext u
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_erase,
        Finset.mem_univ, and_true]
      rw [hAdj v u]
      exact and_congr ⟨fun h => h.symm, fun h => h.symm⟩ (hR u v).symm
    rw [SimpleGraph.degree, hn]
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges, card_pairs_eq_sum_starDeg R hR]
  exact Finset.sum_congr rfl fun v _ => hdeg v

/-- The ordered pairs of `Fin m × Fin m` split into the pairs satisfying `R` and those not; the
off-diagonal has `m * m` members once the `m` diagonal pairs are added back. -/
private lemma card_split_offDiag {m : ℕ} (R : Fin m → Fin m → Prop) [DecidableRel R] :
    ((Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 ≠ p.2 ∧ R p.1 p.2)).card
      + ((Finset.univ : Finset (Fin m × Fin m)).filter
          (fun p => p.1 ≠ p.2 ∧ ¬ R p.1 p.2)).card + m = m * m := by
  have e1 : ((univ : Finset (Fin m)).offDiag.filter fun p : Fin m × Fin m => R p.1 p.2)
      = univ.filter (fun p : Fin m × Fin m => p.1 ≠ p.2 ∧ R p.1 p.2) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and]
  have e2 : ((univ : Finset (Fin m)).offDiag.filter fun p : Fin m × Fin m => ¬ R p.1 p.2)
      = univ.filter (fun p : Fin m × Fin m => p.1 ≠ p.2 ∧ ¬ R p.1 p.2) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (Fin m)).offDiag) (p := fun p : Fin m × Fin m => R p.1 p.2)
  rw [e1, e2, Finset.offDiag_card] at hsplit
  simp only [Finset.card_univ, Fintype.card_fin] at hsplit
  rcases m with _ | k
  · simpa using hsplit
  · have hsub : (k + 1) ≤ (k + 1) * (k + 1) := Nat.le_mul_of_pos_left _ (by omega)
    have hmul : (k + 1) * (k + 1) - (k + 1) + (k + 1) = (k + 1) * (k + 1) :=
      Nat.sub_add_cancel hsub
    omega

/- ## The Turán step -/

/-- **Turán on the complement.**  A graph on `r^2+1` vertices with at most `(r-1) * (r^2+1) / 2`
edges has an independent set of size `r+1`: otherwise the complement is `(r+1)`-cliquefree, its
edge count is bounded by that of the Turán graph `T(r^2+1, r)`, and doubling gives
`r * n * (n - r) ≤ 2r * e(complement) ≤ (r-1) * n^2`, i.e. `n ≤ r^2` — a contradiction. -/
private theorem indep_of_few_edges (r : ℕ) (hr : 7 ≤ r)
    (G : SimpleGraph (Fin (r ^ 2 + 1))) [DecidableRel G.Adj]
    (hm : 2 * #G.edgeFinset ≤ (r - 1) * (r ^ 2 + 1)) :
    ∃ S : Finset (Fin (r ^ 2 + 1)), S.card = r + 1 ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ G.Adj u v := by
  classical
  by_contra hcon
  push_neg at hcon
  -- the complement is `(r+1)`-cliquefree
  have cf : (Gᶜ).CliqueFree (r + 1) := by
    intro t ht
    rw [SimpleGraph.isNClique_iff] at ht
    obtain ⟨hcl, hcard⟩ := ht
    obtain ⟨u, hu, v, hv, huv, hadj⟩ := hcon t hcard
    exact ((SimpleGraph.compl_adj G u v).mp (hcl hu hv huv)).2 hadj
  -- Turán: the complement has no more edges than the Turán graph
  have hturan := (SimpleGraph.isTuranMaximal_turanGraph (n := r ^ 2 + 1) (r := r) (by omega)).2 cf
  have hmul := SimpleGraph.mul_card_edgeFinset_turanGraph_le (n := r ^ 2 + 1) (r := r)
  have hH : 2 * r * #(Gᶜ).edgeFinset ≤ (r - 1) * (r ^ 2 + 1) ^ 2 := by
    calc 2 * r * #(Gᶜ).edgeFinset
        ≤ 2 * r * #(SimpleGraph.turanGraph (r ^ 2 + 1) r).edgeFinset := by gcongr
      _ ≤ (r - 1) * (r ^ 2 + 1) ^ 2 := hmul
  -- the two double-countings and the split
  have hsplit : 2 * #G.edgeFinset + 2 * #(Gᶜ).edgeFinset + (r ^ 2 + 1)
      = (r ^ 2 + 1) * (r ^ 2 + 1) := by
    have h1 := two_mul_card_edgeFinset G (fun u v => G.Adj u v) (fun u v => SimpleGraph.adj_comm G u v)
      (fun u v => ⟨fun h => ⟨h.ne, h⟩, fun h => h.2⟩)
    have h2 := two_mul_card_edgeFinset (Gᶜ) (fun u v => ¬ G.Adj u v)
      (fun u v => not_congr (SimpleGraph.adj_comm G u v)) (fun u v => SimpleGraph.compl_adj G u v)
    rw [h1, h2]
    exact card_split_offDiag (fun u v => G.Adj u v)
  -- the arithmetic contradiction
  have hz1 : (↑(2 * #G.edgeFinset) : ℤ) + 2 * ↑(#(Gᶜ).edgeFinset) + ((r : ℤ) ^ 2 + 1)
      = ((r : ℤ) ^ 2 + 1) * ((r : ℤ) ^ 2 + 1) := by
    have h : ((2 * #G.edgeFinset + 2 * #(Gᶜ).edgeFinset + (r ^ 2 + 1) : ℕ) : ℤ)
        = (((r ^ 2 + 1) * (r ^ 2 + 1) : ℕ) : ℤ) := by rw [hsplit]
    push_cast at h
    exact h
  have hz2 : (↑(2 * #G.edgeFinset) : ℤ) ≤ ((r : ℤ) - 1) * ((r : ℤ) ^ 2 + 1) := by
    have h : ((2 * #G.edgeFinset : ℕ) : ℤ) ≤ (((r - 1) * (r ^ 2 + 1) : ℕ) : ℤ) := by
      exact_mod_cast hm
    push_cast [Nat.cast_sub (by omega : 1 ≤ r)] at h
    exact h
  have hz3 : (r : ℤ) * (2 * ↑(#(Gᶜ).edgeFinset)) ≤ ((r : ℤ) - 1) * ((r : ℤ) ^ 2 + 1) ^ 2 := by
    have h : ((2 * r * #(Gᶜ).edgeFinset : ℕ) : ℤ) ≤ (((r - 1) * (r ^ 2 + 1) ^ 2 : ℕ) : ℤ) := by
      exact_mod_cast hH
    push_cast [Nat.cast_sub (by omega : 1 ≤ r)] at h
    linarith [h]
  have hz1' : (r : ℤ) * ((↑(2 * #G.edgeFinset) : ℤ) + 2 * ↑(#(Gᶜ).edgeFinset) + ((r : ℤ) ^ 2 + 1))
      = (r : ℤ) * (((r : ℤ) ^ 2 + 1) * ((r : ℤ) ^ 2 + 1)) := by rw [hz1]
  have hza : (r : ℤ) * (↑(2 * #G.edgeFinset) : ℤ)
      ≤ (r : ℤ) * (((r : ℤ) - 1) * ((r : ℤ) ^ 2 + 1)) :=
    mul_le_mul_of_nonneg_left hz2 (by positivity)
  nlinarith [hz1', hza, hz3]

/-- The sparse end of the parent step: colour `0` is used on at most `(r-1) * (r^2+1)` ordered
pairs. -/
def H1 : Prop :=
  ∀ (r : ℕ) (_ : r ≥ 7) (coloring : Sym2 (Fin (r ^ 2 + 1)) → Fin r),
    ((Finset.univ : Finset (Fin (r ^ 2 + 1) × Fin (r ^ 2 + 1))).filter
      (fun p => p.1 ≠ p.2 ∧ coloring s(p.1, p.2) = ⟨0, by omega⟩)).card
        ≤ (r - 1) * (r ^ 2 + 1) →
    ∃ (S : Finset (Fin (r ^ 2 + 1))) (k : Fin r),
      S.card = r + 1 ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → coloring s(u, v) ≠ k

/-- The remaining window of the parent step: colour `0` is used on more than `(r-1) * (r^2+1)`
and at most `r * (r^2+1)` ordered pairs. -/
def H2 : Prop :=
  ∀ (r : ℕ) (_ : r ≥ 7) (coloring : Sym2 (Fin (r ^ 2 + 1)) → Fin r),
    (r - 1) * (r ^ 2 + 1)
        < ((Finset.univ : Finset (Fin (r ^ 2 + 1) × Fin (r ^ 2 + 1))).filter
      (fun p => p.1 ≠ p.2 ∧ coloring s(p.1, p.2) = ⟨0, by omega⟩)).card →
    ((Finset.univ : Finset (Fin (r ^ 2 + 1) × Fin (r ^ 2 + 1))).filter
      (fun p => p.1 ≠ p.2 ∧ coloring s(p.1, p.2) = ⟨0, by omega⟩)).card ≤ r * (r ^ 2 + 1) →
    ∃ (S : Finset (Fin (r ^ 2 + 1))) (k : Fin r),
      S.card = r + 1 ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → coloring s(u, v) ≠ k

/-- **`H1` is proved.**  Few colour-`0` pairs means an `(r+1)`-set with no colour-`0` pair. -/
lemma h1_proved : H1 := by
  intro r hr c hcount
  classical
  let k : Fin r := ⟨0, by omega⟩
  let G : SimpleGraph (Fin (r ^ 2 + 1)) :=
    { Adj := fun u v => u ≠ v ∧ c s(u, v) = k
      symm := Std.Symm.mk (by
        intro u v h
        exact ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩)
      loopless := Std.Irrefl.mk (by
        intro u h
        exact h.1 rfl) }
  haveI : DecidableRel G.Adj := fun u v => by
    dsimp only [G]
    infer_instance
  have hAdj : ∀ u v : Fin (r ^ 2 + 1), G.Adj u v ↔ u ≠ v ∧ c s(u, v) = k := fun u v => Iff.rfl
  have h2m : 2 * #G.edgeFinset ≤ (r - 1) * (r ^ 2 + 1) := by
    rw [two_mul_card_edgeFinset G (fun u v => c s(u, v) = k)
      (fun u v => by rw [Sym2.eq_swap]) hAdj]
    exact hcount
  obtain ⟨S, hScard, hS⟩ := indep_of_few_edges r hr G h2m
  exact ⟨S, k, hScard, fun u hu v hv huv => by
    have h := hS u hu v hv huv
    rw [hAdj] at h
    exact fun hc => h ⟨huv, hc⟩⟩

theorem main : H1 → H2 → OMA.R_Erdos617_erdos_617_R1_H3_R1.H2 := by
  intro h1 h2 r hr coloring hc
  by_cases hlow : ((Finset.univ : Finset (Fin (r ^ 2 + 1) × Fin (r ^ 2 + 1))).filter
      (fun p => p.1 ≠ p.2 ∧ coloring s(p.1, p.2) = ⟨0, by omega⟩)).card
        ≤ (r - 1) * (r ^ 2 + 1)
  · exact h1 r hr coloring hlow
  · exact h2 r hr coloring (by omega) hc

end OMA.R_Erdos617_erdos_617_R1_H3_R1_H2_R3
