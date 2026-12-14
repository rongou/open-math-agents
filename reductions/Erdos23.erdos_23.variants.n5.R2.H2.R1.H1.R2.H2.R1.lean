import OMAReductions.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R2

-- Reduction Erdos23.erdos_23.variants.n5.R2.H2.R1.H1.R2.H2.R1 of step Erdos23.erdos_23.variants.n5.R2.H2.R1.H1.R2.H2
-- Credit: @Digital-ZEL

/-
For a maximum-degree pivot v its neighbors form an independent set N.
On the remaining R, a subset S specifies a cut. Each vertex of N pays
the smaller of its two incident counts, independently of the other choices.
The resulting cost counts ordered pairs. First test all neighborhood cuts
on R. The remaining search needs only subsets of R, with no variables for N.

The large-degree argument uses Mantel on the complement of the closed
neighborhood, as in the order-21 sibling reduction R2.H2.R1.H1.R2.H1.R1.
The hypotheses retain the parent exclusion of a nine-class quotient.
-/

namespace OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R2_H2_R1

open Finset SimpleGraph
open scoped Classical

def H1 : Prop :=
  let edges : Finset (Fin 9 × Fin 9) := {(2,1),(3,2),(4,1),(5,3),(5,4),(6,0),(6,2),(6,5),(7,0),(7,1),(7,3),(8,0),(8,2),(8,4)}
  ∀ (W : Finset (Fin 25)), W.card = 22 → ∀ K : SimpleGraph (Fin 25),
    K.CliqueFree 3 → (∀ i j, K.Adj i j → i ∈ W ∧ j ∈ W) →
    (∀ H : SimpleGraph (Fin 25), K ≤ H → H.CliqueFree 3 →
      (∀ i j, H.Adj i j → i ∈ W ∧ j ∈ W) → H = K) →
    (∀ i ∈ W, 4 ≤ (W.filter (K.Adj i)).card) →
    (¬ ∃ f : Fin 25 → Fin 9, (∀ a,∃ i∈W,f i=a) ∧
      ∀ i∈W,∀ j∈W,K.Adj i j → (f i,f j)∈edges ∨ (f j,f i)∈edges) →
    ∀ v ∈ W, (∀ w ∈ W, (W.filter (K.Adj w)).card ≤ (W.filter (K.Adj v)).card) →
    4 ≤ (W.filter (K.Adj v)).card → (W.filter (K.Adj v)).card ≤ 10 →
    let N := W.filter (K.Adj v)
    let R := W \ N
    let cost (S : Finset (Fin 25)) :=
      (∑ i ∈ R, ∑ j ∈ R, if K.Adj i j ∧ (i ∈ S ↔ j ∈ S) then (1 : ℕ) else 0) +
      2 * ∑ i ∈ N, min (R.filter (fun j => K.Adj i j ∧ j ∈ S)).card
        (R.filter (fun j => K.Adj i j ∧ j ∉ S)).card
    (∀ w ∈ W, 34 < cost (R.filter (K.Adj w))) →
    ∃ S ⊆ R, cost S ≤ 34

def H2 : Prop :=
  let edges : Finset (Fin 9 × Fin 9) := {(2,1),(3,2),(4,1),(5,3),(5,4),(6,0),(6,2),(6,5),(7,0),(7,1),(7,3),(8,0),(8,2),(8,4)}
  ∀ (W : Finset (Fin 25)), W.card = 22 → ∀ K : SimpleGraph (Fin 25),
    K.CliqueFree 3 → (∀ i j, K.Adj i j → i ∈ W ∧ j ∈ W) →
    (∀ H : SimpleGraph (Fin 25), K ≤ H → H.CliqueFree 3 →
      (∀ i j, H.Adj i j → i ∈ W ∧ j ∈ W) → H = K) →
    (∀ i ∈ W, 4 ≤ (W.filter (K.Adj i)).card) →
    (¬ ∃ f : Fin 25 → Fin 9, (∀ a,∃ i∈W,f i=a) ∧
      ∀ i∈W,∀ j∈W,K.Adj i j → (f i,f j)∈edges ∨ (f j,f i)∈edges) →
    ∀ v ∈ W, (∀ w ∈ W, (W.filter (K.Adj w)).card ≤ (W.filter (K.Adj v)).card) →
    11 ≤ (W.filter (K.Adj v)).card → (W.filter (K.Adj v)).card ≤ 12 →
    let N := W.filter (K.Adj v)
    let R := W \ N
    let cost (S : Finset (Fin 25)) :=
      (∑ i ∈ R, ∑ j ∈ R, if K.Adj i j ∧ (i ∈ S ↔ j ∈ S) then (1 : ℕ) else 0) +
      2 * ∑ i ∈ N, min (R.filter (fun j => K.Adj i j ∧ j ∈ S)).card
        (R.filter (fun j => K.Adj i j ∧ j ∉ S)).card
    (∀ w ∈ W, 34 < cost (R.filter (K.Adj w))) →
    ∃ S ⊆ R, cost S ≤ 34

/-- Extend a cut of the complement of an independent set at its exact local cost. -/
lemma extendCut (W N : Finset (Fin 25)) (K : SimpleGraph (Fin 25))
    (sub : N ⊆ W) (ind : ∀ i ∈ N, ∀ j ∈ N, ¬ K.Adj i j) (S : Finset (Fin 25)) :
    let R := W \ N
    ∃ c : Fin 25 → Bool,
      (∑ i ∈ W, ∑ j ∈ W, if K.Adj i j ∧ c i = c j then 1 else 0) =
      (∑ i ∈ R, ∑ j ∈ R, if K.Adj i j ∧ (i ∈ S ↔ j ∈ S) then (1 : ℕ) else 0) +
      2 * ∑ i ∈ N, min (R.filter (fun j => K.Adj i j ∧ j ∈ S)).card
        (R.filter (fun j => K.Adj i j ∧ j ∉ S)).card := by
  intro R
  let p (i : Fin 25) := (R.filter (fun j => K.Adj i j ∧ j ∈ S)).card
  let q (i : Fin 25) := (R.filter (fun j => K.Adj i j ∧ j ∉ S)).card
  let c (i : Fin 25) := if i ∈ N then decide (p i ≤ q i) else decide (i ∈ S)
  let f (i j : Fin 25) : ℕ := if K.Adj i j ∧ c i = c j then 1 else 0
  have outside {i : Fin 25} (hi : i ∈ R) : c i = decide (i ∈ S) :=
    if_neg (mem_sdiff.mp hi).2
  have split (g : Fin 25 → ℕ) :
      (∑ i ∈ W, g i) = (∑ i ∈ R, g i) + ∑ i ∈ N, g i :=
    (sum_sdiff sub).symm
  have rr : (∑ i ∈ R, ∑ j ∈ R, f i j) =
      ∑ i ∈ R, ∑ j ∈ R, if K.Adj i j ∧ (i ∈ S ↔ j ∈ S) then (1 : ℕ) else 0 := by
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    simp [f, outside hi, outside hj]
  have nn : (∑ i ∈ N, ∑ j ∈ N, f i j) = 0 := by
    refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => ?_
    simp [f, ind i hi j hj]
  have nr : (∑ i ∈ N, ∑ j ∈ R, f i j) = ∑ i ∈ N, min (p i) (q i) := by
    refine sum_congr rfl fun i hi => ?_
    by_cases h : p i ≤ q i
    · rw [min_eq_left h]
      change _ = (R.filter _).card
      rw [card_filter]
      refine sum_congr rfl fun j hj => ?_
      unfold f
      rw [outside hj, show c i = true by simp [c, hi, h]]
      simp
    · rw [min_eq_right (le_of_not_ge h)]
      change _ = (R.filter _).card
      rw [card_filter]
      refine sum_congr rfl fun j hj => ?_
      unfold f
      rw [outside hj, show c i = false by simp [c, hi, h]]
      simp
  have rn : (∑ i ∈ R, ∑ j ∈ N, f i j) = ∑ i ∈ N, ∑ j ∈ R, f i j := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [f, K.adj_comm j i, show (c j = c i) ↔ (c i = c j) from eq_comm]
  refine ⟨c, ?_⟩
  change (∑ i ∈ W, ∑ j ∈ W, f i j) = _
  rw [split]
  simp_rw [show ∀ i, (∑ j ∈ W, f i j) = (∑ j ∈ R, f i j) + ∑ j ∈ N, f i j from
    fun i => split (f i)]
  rw [sum_add_distrib, sum_add_distrib, rr, nn, rn, nr, add_zero, add_assoc, two_mul]

/-- A pivot of degree at least thirteen leaves at most eight other
non-neighbors. Its own row and column in the remainder vanish. -/
lemma largePivot (W : Finset (Fin 25)) (size : W.card = 22)
    (K : SimpleGraph (Fin 25)) (tri : K.CliqueFree 3) (v : Fin 25) (hv : v ∈ W)
    (large : 13 ≤ (W.filter (K.Adj v)).card) :
    let R := W \ W.filter (K.Adj v)
    (∑ i ∈ R, ∑ j ∈ R, if K.Adj i j then (1 : ℕ) else 0) ≤ 32 := by
  intro R
  let T := R.erase v
  have no {i} (hi : i ∈ R) : ¬ K.Adj v i :=
    fun a => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1, a⟩)
  have vr : v ∈ R := mem_sdiff.mpr ⟨hv, by simp⟩
  have small : T.card ≤ 8 := by
    unfold T
    rw [card_erase_of_mem vr]
    unfold R
    rw [card_sdiff_of_subset (filter_subset _ _)]
    omega
  let H := K.induce (T : Set (Fin 25))
  have free : H.CliqueFree 3 :=
    tri.comap (Embedding.induce (T : Set (Fin 25))).isContained
  have mantelBound := CliqueFree.card_edgeFinset_le (r := 2) free
  have calcBound : ∀ n : ℕ, n ≤ 8 →
      (n ^ 2 - (n % 2) ^ 2) * (2 - 1) / (2 * 2) + (n % 2).choose 2 ≤ 16 := by
    intro n hn
    interval_cases n <;> decide
  have bound : H.edgeFinset.card ≤ 16 := mantelBound.trans (calcBound _ (by simpa using small))
  have row (i : ↥(T : Set (Fin 25))) :
      (∑ j ∈ T, if K.Adj i.val j then (1 : ℕ) else 0) = H.degree i := by
    rw [Finset.sum_subtype T (fun _ => Iff.rfl)]
    change (∑ j, if H.Adj i j then (1 : ℕ) else 0) = H.degree i
    rw [← Finset.sum_filter, ← neighborFinset_eq_filter, Finset.sum_const,
      nsmul_eq_mul, mul_one, card_neighborFinset_eq_degree]
    simp
  calc
    _ = ∑ i ∈ T, ∑ j ∈ T, if K.Adj i j then (1 : ℕ) else 0 := by
      rw [← add_sum_erase R _ vr]
      rw [show (∑ j ∈ R, if K.Adj v j then (1 : ℕ) else 0) = 0 from
        sum_eq_zero fun j hj => if_neg (no hj), zero_add]
      refine sum_congr rfl fun i hi => ?_
      rw [← add_sum_erase R _ vr, if_neg (fun e => no (mem_of_mem_erase hi) e.symm), zero_add]
    _ = 2 * H.edgeFinset.card := by
      rw [Finset.sum_subtype T (fun _ => Iff.rfl)]
      simp_rw [row]
      exact H.sum_degrees_eq_twice_card_edges
    _ ≤ 32 := by omega

theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R2.H2 := by
  intro low high W size K tri supp maximal minimum excluded
  have nonempty : W.Nonempty := card_pos.mp (by omega)
  obtain ⟨v, hv, top⟩ := exists_max_image W (fun i => (W.filter (K.Adj i)).card) nonempty
  let N := W.filter (K.Adj v)
  let R := W \ N
  have ind : ∀ i ∈ N, ∀ j ∈ N, ¬ K.Adj i j := by
    intro i hi j hj ij
    exact tri _ (is3Clique_triple_iff.mpr
      ⟨(mem_filter.mp hi).2, (mem_filter.mp hj).2, ij⟩)
  let cost (S : Finset (Fin 25)) :=
    (∑ i ∈ R, ∑ j ∈ R, if K.Adj i j ∧ (i ∈ S ↔ j ∈ S) then (1 : ℕ) else 0) +
    2 * ∑ i ∈ N, min (R.filter (fun j => K.Adj i j ∧ j ∈ S)).card
      (R.filter (fun j => K.Adj i j ∧ j ∉ S)).card
  suffices cert : ∃ S ⊆ R, cost S ≤ 34 by
    obtain ⟨S, _, hS⟩ := cert
    obtain ⟨c, h⟩ := extendCut W N K (filter_subset _ _) ind S
    exact ⟨c, h.trans_le hS⟩
  by_cases large : 13 ≤ N.card
  · refine ⟨∅, empty_subset _, ?_⟩
    have small := largePivot W size K tri v hv large
    change (∑ i ∈ R, ∑ j ∈ R, if K.Adj i j then (1 : ℕ) else 0) ≤ 32 at small
    simpa [cost] using small.trans (show 32 ≤ 34 by decide)
  by_cases second : ∀ w ∈ W, 34 < cost (R.filter (K.Adj w))
  · by_cases h : N.card ≤ 10
    · exact low W size K tri supp maximal minimum excluded v hv top (minimum v hv) h second
    · exact high W size K tri supp maximal minimum excluded v hv top
        (show 11 ≤ N.card by omega) (show N.card ≤ 12 by omega) second
  · push Not at second
    obtain ⟨w, _, hw⟩ := second
    exact ⟨_, filter_subset _ _, hw⟩

end OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R2_H2_R1
