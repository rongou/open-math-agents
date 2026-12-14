import OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
Step `Erdos23.erdos_23.variants.n5.R1.H2.R1.H1.R1.H1.R1.H2`:
hypothesis `H2` of reduction `Erdos23.erdos_23.variants.n5.R1.H2.R1.H1.R1.H1.R1`.

Proves that every 25-vertex triangle-free graph with minimum degree at least 9 admits a
bipartition with at most 25 monochromatic undirected edges (50 ordered pairs), by adapting
and combining already-merged upstream files at commit
`8ca7b485a1b0347ee8bf589c3208a860a8486307` (Apache-2.0):
- `proofs/Erdos23.erdos_23.variants.n5.R3.H2.R1.H1.lean` (Jin-type homomorphism to the
  11-vertex Andrásfai circulant)
- `proofs/Erdos23.erdos_23.variants.n5.R3.H1.lean` (five-part interval inequality;
  Apache-2.0)
- `proofs/Erdos23.erdos_23.variants.n5.R3.H2.R1.H3.lean` (cut bound for `F_4`-homomorphic
  graphs without a `C_5`-homomorphic vertex deletion)
- `reductions/Erdos23.erdos_23.variants.n5.R3.lean` (`erase_total`, `exceptional`;
  `erase_total` originally from `reductions/Erdos23.erdos_23.variants.n5.R2.lean`)
- `reductions/Erdos23.erdos_23.variants.n5.R1.H2.R1.H1.R1.H1.R1.lean` (`ordered_edges`,
  `color_as_finset`)
-/


-- Adapted from upstream proofs/Erdos23.erdos_23.variants.n5.R3.H2.R1.H1.lean
-- (commit 8ca7b485a1b0347ee8bf589c3208a860a8486307; Apache-2.0).
-- A triangle-free graph on 25 vertices with minimum degree 9 maps to the circulant on 11 vertices with
-- differences 4..7 (the n = 25 case of Jin's theorem). Proof: pass to a maximal triangle-free supergraph, take
-- the largest k in {2, 3, 4} with a homomorphic image of the circulant F_k, and show by counting that every
-- vertex has the same neighbours on that image as one of its vertices.

namespace OMA.E23H1
open Finset SimpleGraph

abbrev W4 (c j : Fin 11) : Prop := j = c + 4 ∨ j = c + 5 ∨ j = c + 6 ∨ j = c + 7

lemma vec11 (P : (Fin 11 → Bool) → Prop)
    (h : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 : Bool, P ![b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10])
    (b : Fin 11 → Bool) : P b := by
  have e : b = ![b 0, b 1, b 2, b 3, b 4, b 5, b 6, b 7, b 8, b 9, b 10] := by
    funext i; fin_cases i <;> rfl
  rw [e]; exact h _ _ _ _ _ _ _ _ _ _ _

lemma BL1 (b : Fin 11 → Bool) : (∀ i j, b i = true → b j = true → ¬ W4 i j) →
    (∑ i, if b i = true then 1 else 0) ≤ 4 := by
  revert b
  apply vec11
  decide +kernel

lemma BL2 (b : Fin 11 → Bool) : (∀ i j, b i = true → b j = true → ¬ W4 i j) →
    (∑ i, if b i = true then 1 else 0) = 4 → ∃ c, ∀ j, b j = true ↔ W4 c j := by
  revert b
  apply vec11
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
lemma BL3 (b : Fin 11 → Bool) : (∀ i j, b i = true → b j = true → ¬ W4 i j) →
    (∑ i, if b i = true then 1 else 0) = 3 →
    (∃ c, ∀ j, (∀ l, W4 j l → b l = false) → W4 c j) ∨
    (∃ s, ∀ l, b l = true ↔ (l = s ∨ l = s + 1 ∨ l = s + 2)) := by
  revert b
  apply vec11
  decide +kernel

lemma BL4 : ∀ s j : Fin 11, (∀ l, W4 j l → ¬ (l = s ∨ l = s + 1 ∨ l = s + 2)) →
    (j = s + 10 ∨ j = s ∨ j = s + 1 ∨ j = s + 2 ∨ j = s + 3) := by
  decide +kernel

lemma BL5 : ∀ i j : Fin 11, ¬ W4 i j → ∃ l, W4 i l ∧ W4 j l := by
  decide +kernel

lemma W4_symm : ∀ i j : Fin 11, W4 i j → W4 j i := by
  decide +kernel

lemma BL6 : ∀ s j : Fin 11, (j = s ∨ j = s + 1 ∨ j = s + 2 ∨ j = s + 3) → W4 (s + 7) j := by
  decide +kernel

lemma BL7 : ∀ s j : Fin 11, (j = s + 10 ∨ j = s ∨ j = s + 1 ∨ j = s + 2) → W4 (s + 6) j := by
  decide +kernel

lemma BL8 : ∀ s k : Fin 11, (s + k = s ∨ s + k = s + 1 ∨ s + k = s + 2) ↔
    (k = 0 ∨ k = 1 ∨ k = 2) := by
  decide +kernel

abbrev W3 (c j : Fin 8) : Prop := j = c + 3 ∨ j = c + 4 ∨ j = c + 5

lemma vec8 (P : (Fin 8 → Bool) → Prop)
    (h : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool, P ![b0, b1, b2, b3, b4, b5, b6, b7])
    (b : Fin 8 → Bool) : P b := by
  have e : b = ![b 0, b 1, b 2, b 3, b 4, b 5, b 6, b 7] := by
    funext i; fin_cases i <;> rfl
  rw [e]; exact h _ _ _ _ _ _ _ _

lemma C3_le (b : Fin 8 → Bool) : (∀ i j, b i = true → b j = true → ¬ W3 i j) →
    (∑ i, if b i = true then 1 else 0) ≤ 3 := by
  revert b; apply vec8; decide +kernel

lemma C3_full (b : Fin 8 → Bool) : (∀ i j, b i = true → b j = true → ¬ W3 i j) →
    (∑ i, if b i = true then 1 else 0) = 3 → ∃ c, ∀ j, b j = true ↔ W3 c j := by
  revert b; apply vec8; decide +kernel

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
lemma C3_two (b : Fin 8 → Bool) : (∀ i j, b i = true → b j = true → ¬ W3 i j) →
    (∑ i, if b i = true then 1 else 0) = 2 →
    (∃ s, ∀ l, b l = true ↔ (l = s ∨ l = s + 1)) ∨ (∃ s, ∀ l, b l = true ↔ (l = s ∨ l = s + 2)) := by
  revert b; apply vec8; decide +kernel

lemma C3_one (b : Fin 8 → Bool) :
    (∑ i, if b i = true then 1 else 0) = 1 → ∃ s, ∀ l, b l = true ↔ l = s := by
  revert b; apply vec8; decide +kernel

lemma C3_zero (b : Fin 8 → Bool) :
    (∑ i, if b i = true then 1 else 0) = 0 → ∀ l, b l = false := by
  revert b; apply vec8; decide +kernel

lemma W3_symm : ∀ i j : Fin 8, W3 i j → W3 j i := by decide +kernel

lemma W3_5 : ∀ i j : Fin 8, ¬ W3 i j → ∃ l, W3 i l ∧ W3 j l := by decide +kernel

lemma W3_shift : ∀ s a b : Fin 8, W3 a b → W3 (s + a) (s + b) := by decide +kernel

/-- allowed types of full neighbours, by shape of the trace -/
lemma A3_C : ∀ s j : Fin 8, (∀ l, W3 j l → ¬ (l = s ∨ l = s + 1)) →
    (j = s + 7 ∨ j = s ∨ j = s + 1 ∨ j = s + 2) := by decide +kernel

lemma A3_G : ∀ s j : Fin 8, (∀ l, W3 j l → ¬ (l = s ∨ l = s + 2)) →
    (j = s ∨ j = s + 1 ∨ j = s + 2) := by decide +kernel

lemma A3_S : ∀ s j : Fin 8, (∀ l, W3 j l → ¬ (l = s)) →
    (j = s + 6 ∨ j = s + 7 ∨ j = s ∨ j = s + 1 ∨ j = s + 2) := by decide +kernel

/-- two types in the same window are not adjacent -/
lemma W3_win : ∀ t j l : Fin 8, (j = t ∨ j = t + 1 ∨ j = t + 2) → (l = t ∨ l = t + 1 ∨ l = t + 2) →
    ¬ W3 j l := by decide +kernel

/-- two windows that share a type differ by at most two -/
lemma W3_ov : ∀ t t' l : Fin 8, (l = t ∨ l = t + 1 ∨ l = t + 2) →
    (l = t' ∨ l = t' + 1 ∨ l = t' + 2) →
    (t' = t ∨ t' = t + 1 ∨ t' = t + 2 ∨ t = t' + 1 ∨ t = t' + 2) := by decide +kernel

lemma E3a : ∀ s k : Fin 8, (s + k = s ∨ s + k = s + 1 ∨ s + k = s + 2) →
    (k = 0 ∨ k = 1 ∨ k = 2) := by decide +kernel

lemma E3c : ∀ s i : Fin 8, (i = s ∨ i = s + 1) →
    (i = s + 7 ∨ i = s + 7 + 1 ∨ i = s + 7 + 2) := by decide +kernel

lemma E3d : ∀ t j : Fin 8, ¬ (j = t ∨ j = t + 1 ∨ j = t + 2) →
    ∃ k : Fin 8, k ≠ 0 ∧ k ≠ 1 ∧ k ≠ 2 ∧ t + k = j := by decide +kernel

lemma E3f : ∀ t l : Fin 8, (l = t ∨ l = t + 1 ∨ l = t + 2) →
    (l = t + 2 ∨ l = t + 2 + 1 ∨ l = t + 2 + 2) → l = t + 2 := by decide +kernel

lemma E3g : ∀ l k : Fin 8, (k = 3 ∨ k = 4 ∨ k = 5) → W3 (l + k) l := by decide +kernel

lemma E3h : ∀ s j : Fin 8, (j = s + 6 ∨ j = s + 7 ∨ j = s ∨ j = s + 1 ∨ j = s + 2) →
    W3 j (s + 1) → j = s + 6 := by decide +kernel

lemma E3i : ∀ s j : Fin 8, (j = s + 6 ∨ j = s + 7 ∨ j = s ∨ j = s + 1 ∨ j = s + 2) →
    W3 j (s + 7) → j = s + 2 := by decide +kernel

lemma E3j : ∀ s k : Fin 8, (k = 3 ∨ k = 4 ∨ k = 5) →
    ¬ (s + k = s + 6 ∨ s + k = s + 7 ∨ s + k = s ∨ s + k = s + 1 ∨ s + k = s + 2) := by
  decide +kernel

lemma E3k : ∀ t k : Fin 8, k ≠ 1 → k ≠ 2 → k ≠ 3 →
    ∃ k' : Fin 8, k' ≠ 0 ∧ k' ≠ 1 ∧ k' ≠ 2 ∧ t + 1 + k' = t + k := by decide +kernel

lemma E3l : ∀ t k : Fin 8, k ≠ 2 → k ≠ 3 → k ≠ 4 →
    ∃ k' : Fin 8, k' ≠ 0 ∧ k' ≠ 1 ∧ k' ≠ 2 ∧ t + 2 + k' = t + k := by decide +kernel

lemma E3m : ∀ s k : Fin 8, (s + 7 + k = s + 7 ∨ s + 7 + k = s ∨ s + 7 + k = s + 1) →
    (k = 0 ∨ k = 1 ∨ k = 2) := by decide +kernel

lemma E3n : ∀ s i : Fin 8, (i = s ∨ i = s + 2) → (i = s ∨ i = s + 1 ∨ i = s + 2) := by
  decide +kernel

lemma E3o : ∀ s i : Fin 8, (i = s ∨ i = s + 1) → (i = s ∨ i = s + 1 ∨ i = s + 2) := by
  decide +kernel

lemma E3p : ∀ s : Fin 8, ¬ (s + 1 = s ∨ s + 1 = s + 2) ∧ ¬ (s + 2 = s ∨ s + 2 = s + 1) ∧
    ¬ (s + 7 = s ∨ s + 7 = s + 1) := by decide +kernel

lemma E3q : ∀ s k : Fin 8, k ≠ 0 → s + k ≠ s := by decide +kernel

lemma E3r : ∀ j g : Fin 8, W3 g j → (g = j + 3 ∨ g = j + 4 ∨ g = j + 5) := by decide +kernel

abbrev W2 (c j : Fin 5) : Prop := j = c + 2 ∨ j = c + 3

lemma vec5 (P : (Fin 5 → Bool) → Prop)
    (h : ∀ b0 b1 b2 b3 b4 : Bool, P ![b0, b1, b2, b3, b4]) (b : Fin 5 → Bool) : P b := by
  have e : b = ![b 0, b 1, b 2, b 3, b 4] := by
    funext i; fin_cases i <;> rfl
  rw [e]; exact h _ _ _ _ _

lemma C2_le (b : Fin 5 → Bool) : (∀ i j, b i = true → b j = true → ¬ W2 i j) →
    (∑ i, if b i = true then 1 else 0) ≤ 2 := by
  revert b; apply vec5; decide +kernel

lemma C2_full (b : Fin 5 → Bool) : (∀ i j, b i = true → b j = true → ¬ W2 i j) →
    (∑ i, if b i = true then 1 else 0) = 2 → ∃ c, ∀ j, b j = true ↔ W2 c j := by
  revert b; apply vec5; decide +kernel

lemma C2_one (b : Fin 5 → Bool) :
    (∑ i, if b i = true then 1 else 0) = 1 → ∃ s, ∀ l, b l = true ↔ l = s := by
  revert b; apply vec5; decide +kernel

lemma C2_zero (b : Fin 5 → Bool) :
    (∑ i, if b i = true then 1 else 0) = 0 → ∀ l, b l = false := by
  revert b; apply vec5; decide +kernel

lemma W2_symm : ∀ i j : Fin 5, W2 i j → W2 j i := by decide +kernel

lemma W2_5 : ∀ i j : Fin 5, ¬ W2 i j → ∃ l, W2 i l ∧ W2 j l := by decide +kernel

lemma W2_shift : ∀ s a b : Fin 5, W2 a b → W2 (s + a) (s + b) := by decide +kernel

lemma A2_S : ∀ s j : Fin 5, (∀ l, W2 j l → ¬ (l = s)) → (j = s + 4 ∨ j = s ∨ j = s + 1) := by
  decide +kernel

lemma W2_win : ∀ t j l : Fin 5, (j = t ∨ j = t + 1) → (l = t ∨ l = t + 1) → ¬ W2 j l := by
  decide +kernel

lemma E2a : ∀ s k : Fin 5, (s + k = s ∨ s + k = s + 1) → (k = 0 ∨ k = 1) := by decide +kernel

lemma E2m : ∀ s k : Fin 5, (s + 4 + k = s + 4 ∨ s + 4 + k = s) → (k = 0 ∨ k = 1) := by
  decide +kernel

lemma E2d : ∀ t j : Fin 5, ¬ (j = t ∨ j = t + 1) → ∃ k : Fin 5, k ≠ 0 ∧ k ≠ 1 ∧ t + k = j := by
  decide +kernel

lemma E2p : ∀ s : Fin 5, s + 1 ≠ s ∧ s + 4 ≠ s := by decide +kernel

lemma E2c : ∀ s : Fin 5, s = s + 4 + 1 := by decide +kernel

lemma E2r : ∀ j g : Fin 5, W2 g j → (g = j + 2 ∨ g = j + 3) := by decide +kernel

lemma E2u : ∀ c c' : Fin 5, (∀ l, W2 c l ↔ W2 c' l) → c = c' := by decide +kernel

lemma E2q : ∀ s i j : Fin 5, s + i = s + j → i = j := by decide +kernel

lemma F2n : ∀ c l : Fin 5, W2 (-c) (-l) ↔ W2 c l := by decide +kernel

lemma F2k : ∀ s k : Fin 5, k ≠ 0 → k ≠ 1 →
    ∃ k' : Fin 5, k' ≠ 0 ∧ k' ≠ 1 ∧ s + 4 + k' = -(-s + k) := by decide +kernel

lemma F2r : ∀ s : Fin 5, -(-s + 1) = s + 4 := by decide +kernel

lemma F2c1 : ∀ s k : Fin 5, k ≠ 1 → k ≠ 2 →
    ∃ k' : Fin 5, k' ≠ 0 ∧ k' ≠ 1 ∧ s + 1 + k' = s + k := by decide +kernel

lemma F2c2 : ∀ s k : Fin 5, k ≠ 2 → k ≠ 3 →
    ∃ k' : Fin 5, k' ≠ 0 ∧ k' ≠ 1 ∧ s + 2 + k' = s + k := by decide +kernel

lemma F2c3 : ∀ s k : Fin 5, k ≠ 3 → k ≠ 4 →
    ∃ k' : Fin 5, k' ≠ 0 ∧ k' ≠ 1 ∧ s + 3 + k' = s + k := by decide +kernel

lemma F2c4 : ∀ s k : Fin 5, k ≠ 4 → k ≠ 0 →
    ∃ k' : Fin 5, k' ≠ 0 ∧ k' ≠ 1 ∧ s + 4 + k' = s + k := by decide +kernel

lemma F2e : ∀ s k : Fin 5, k ≠ 0 → k ≠ 1 →
    ∃ k' : Fin 5, k' ≠ 0 ∧ k' ≠ 1 ∧ s + 1 + 4 + k' = s + k := by decide +kernel

lemma F2s : ∀ s : Fin 5, s + 1 + 1 = s + 2 ∧ s + 2 + 1 = s + 3 ∧ s + 3 + 1 = s + 4 ∧
    s + 4 + 1 = s := by decide +kernel

lemma F2d : ∀ s : Fin 5, s ≠ s + 1 ∧ s ≠ s + 2 ∧ s ≠ s + 3 ∧ s ≠ s + 4 ∧ s + 1 ≠ s + 2 ∧
    s + 1 ≠ s + 3 ∧ s + 1 ≠ s + 4 ∧ s + 2 ≠ s + 3 ∧ s + 2 ≠ s + 4 ∧ s + 3 ≠ s + 4 := by
  decide +kernel

lemma F2x : ∀ i : Fin 5, -(i + 2) + 2 = -i := by decide +kernel

lemma emb3 : ∀ a b : Fin 8, (b = a + 3 ∨ b = a + 4 ∨ b = a + 5) →
    ((![1, 2, 3, 5, 6, 7, 9, 10] : Fin 8 → Fin 11) b = (![1, 2, 3, 5, 6, 7, 9, 10] : Fin 8 → Fin 11) a + 4 ∨
     (![1, 2, 3, 5, 6, 7, 9, 10] : Fin 8 → Fin 11) b = (![1, 2, 3, 5, 6, 7, 9, 10] : Fin 8 → Fin 11) a + 5 ∨
     (![1, 2, 3, 5, 6, 7, 9, 10] : Fin 8 → Fin 11) b = (![1, 2, 3, 5, 6, 7, 9, 10] : Fin 8 → Fin 11) a + 6 ∨
     (![1, 2, 3, 5, 6, 7, 9, 10] : Fin 8 → Fin 11) b = (![1, 2, 3, 5, 6, 7, 9, 10] : Fin 8 → Fin 11) a + 7) := by
  decide

lemma emb2 : ∀ a b : Fin 5, (b = a + 2 ∨ b = a + 3) →
    ((![0, 1, 4, 5, 8] : Fin 5 → Fin 11) b = (![0, 1, 4, 5, 8] : Fin 5 → Fin 11) a + 4 ∨
     (![0, 1, 4, 5, 8] : Fin 5 → Fin 11) b = (![0, 1, 4, 5, 8] : Fin 5 → Fin 11) a + 5 ∨
     (![0, 1, 4, 5, 8] : Fin 5 → Fin 11) b = (![0, 1, 4, 5, 8] : Fin 5 → Fin 11) a + 6 ∨
     (![0, 1, 4, 5, 8] : Fin 5 → Fin 11) b = (![0, 1, 4, 5, 8] : Fin 5 → Fin 11) a + 7) := by
  decide

open scoped Classical

lemma tf {G : SimpleGraph (Fin 25)} (tri : G.CliqueFree 3) {a b c : Fin 25}
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) : False :=
  tri {a, b, c} (is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩)

lemma deg_eq_sum (G : SimpleGraph (Fin 25)) (x : Fin 25) :
    G.degree x = ∑ v, if G.Adj v x then 1 else 0 := by
  rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter, card_filter]
  apply sum_congr rfl
  intro v _
  simp only [G.adj_comm]

section gen
variable {N : ℕ}

/-- `v` is full of type `c` with respect to the homomorphism `p` of the circulant with relation `W`. -/
def FullG (G : SimpleGraph (Fin 25)) (W : Fin N → Fin N → Prop) (p : Fin N → Fin 25)
    (v : Fin 25) (c : Fin N) : Prop :=
  ∀ l, G.Adj v (p l) ↔ W c l

/-- trace size -/
noncomputable def tcG (G : SimpleGraph (Fin 25)) (p : Fin N → Fin 25) (v : Fin 25) : ℕ :=
  ∑ i, if G.Adj v (p i) then 1 else 0

lemma sum_tcG (G : SimpleGraph (Fin 25)) (p : Fin N → Fin 25) :
    ∑ v, tcG G p v = ∑ i, G.degree (p i) := by
  simp only [tcG]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i _
  rw [deg_eq_sum]

lemma sum_tcG_ge {G : SimpleGraph (Fin 25)} (hd : ∀ x, 9 ≤ G.degree x) (p : Fin N → Fin 25) :
    9 * N ≤ ∑ v, tcG G p v := by
  rw [sum_tcG]
  have h : ∑ _i : Fin N, 9 ≤ ∑ i, G.degree (p i) := sum_le_sum (fun i _ => hd (p i))
  simpa [mul_comm] using h

/-- deficiency budget: for any set `T` of vertices, if all traces have size at most `k`. -/
lemma budget {G : SimpleGraph (Fin 25)} (hd : ∀ x, 9 ≤ G.degree x) (p : Fin N → Fin 25) (k : ℕ)
    (hk : ∀ v, tcG G p v ≤ k) (T : Finset (Fin 25)) :
    9 * N + k * T.card ≤ ∑ v ∈ T, tcG G p v + k * 25 := by
  have h := sum_tcG_ge hd p
  have h1 : ∑ v, tcG G p v = ∑ v ∈ T, tcG G p v + ∑ v ∈ univ \ T, tcG G p v := by
    rw [← Finset.sum_union (disjoint_sdiff)]
    congr 1
    ext v; simp
  have h2 : ∑ v ∈ univ \ T, tcG G p v ≤ (univ \ T).card • k :=
    Finset.sum_le_card_nsmul _ _ _ (fun x _ => hk x)
  have h3 : (univ \ T).card + T.card = 25 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    have := card_le_univ T
    rw [Fintype.card_fin] at this
    omega
  simp only [smul_eq_mul] at h2
  have h4 : (univ \ T).card * k + T.card * k = 25 * k := by rw [← add_mul, h3]
  nlinarith

lemma fiber_cardN (S : Finset (Fin 25)) (g : Fin 25 → Fin N) (Q : Fin 25 → Prop)
    (R : Fin N → Prop) [DecidablePred Q] [DecidablePred R] :
    (S.filter (fun v => Q v ∧ R (g v))).card =
      ∑ j, if R j then (S.filter (fun v => Q v ∧ g v = j)).card else 0 := by
  rw [Finset.card_eq_sum_card_fiberwise (f := g) (t := univ) (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro j _
  split_ifs with h
  · congr 1
    ext v
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨hS, hQ, _⟩, rfl⟩
      exact ⟨hS, hQ, rfl⟩
    · rintro ⟨hS, hQ, rfl⟩
      exact ⟨⟨hS, hQ, h⟩, rfl⟩
  · rw [card_eq_zero]
    ext v
    simp only [mem_filter, notMem_empty, iff_false]
    rintro ⟨⟨_, _, hR⟩, rfl⟩
    exact h hR

/-- class sizes of the full vertices -/
noncomputable def cX (D : Finset (Fin 25)) (g : Fin 25 → Fin N) (j : Fin N) : ℕ :=
  ((univ \ D).filter (fun v => True ∧ g v = j)).card

/-- number of full neighbours of `u` of type `j` -/
noncomputable def cm (G : SimpleGraph (Fin 25)) (D : Finset (Fin 25)) (g : Fin 25 → Fin N)
    (u : Fin 25) (j : Fin N) : ℕ :=
  ((univ \ D).filter (fun v => G.Adj u v ∧ g v = j)).card

/-- number of full non-neighbours of `u` of type `j` -/
noncomputable def cn (G : SimpleGraph (Fin 25)) (D : Finset (Fin 25)) (g : Fin 25 → Fin N)
    (u : Fin 25) (j : Fin N) : ℕ :=
  ((univ \ D).filter (fun v => ¬ G.Adj u v ∧ g v = j)).card

lemma cX_sum (D : Finset (Fin 25)) (g : Fin 25 → Fin N) : ∑ j, cX D g j + D.card = 25 := by
  have h := fiber_cardN (univ \ D) g (fun _ => True) (fun _ => True)
  simp only [if_true] at h
  have h' : ∑ j, cX D g j = (univ \ D).card := by
    simp only [cX]
    rw [← h]
    congr 1
    ext v; simp
  rw [h', card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  have := card_le_univ D
  rw [Fintype.card_fin] at this
  omega

lemma cm_split (G : SimpleGraph (Fin 25)) (D : Finset (Fin 25)) (g : Fin 25 → Fin N)
    (u : Fin 25) (j : Fin N) : cm G D g u j + cn G D g u j = cX D g j := by
  simp only [cm, cn, cX]
  have e : (univ \ D).filter (fun v => True ∧ g v = j) =
      (univ \ D).filter (fun v => G.Adj u v ∧ g v = j) ∪
        (univ \ D).filter (fun v => ¬ G.Adj u v ∧ g v = j) := by
    ext v
    simp only [mem_filter, mem_union, true_and]
    constructor
    · rintro ⟨hv, hgv⟩
      by_cases ha : G.Adj u v
      · exact Or.inl ⟨hv, ha, hgv⟩
      · exact Or.inr ⟨hv, ha, hgv⟩
    · rintro (⟨hv, _, hgv⟩ | ⟨hv, _, hgv⟩) <;> exact ⟨hv, hgv⟩
  rw [e]
  symm
  apply card_union_of_disjoint
  rw [Finset.disjoint_left]
  intro v ha hb
  exact (mem_filter.mp hb).2.1 (mem_filter.mp ha).2.1

lemma cX_pos (D : Finset (Fin 25)) (g : Fin 25 → Fin N) {v : Fin 25} (hv : v ∉ D) :
    1 ≤ cX D g (g v) := by
  simp only [cX]
  apply Finset.card_pos.mpr
  exact ⟨v, by simp [hv]⟩

lemma cm_pos (G : SimpleGraph (Fin 25)) (D : Finset (Fin 25)) (g : Fin 25 → Fin N)
    {u v : Fin 25} (hv : v ∉ D) (huv : G.Adj u v) : 1 ≤ cm G D g u (g v) := by
  simp only [cm]
  apply Finset.card_pos.mpr
  exact ⟨v, by simp [hv, huv]⟩

lemma cm_zero (G : SimpleGraph (Fin 25)) (D : Finset (Fin 25)) (g : Fin 25 → Fin N)
    (u : Fin 25) (j : Fin N) (h : ∀ v, v ∉ D → G.Adj u v → g v ≠ j) : cm G D g u j = 0 := by
  simp only [cm]
  rw [card_eq_zero]
  ext v
  simp only [mem_filter, mem_sdiff, mem_univ, true_and, notMem_empty, iff_false]
  rintro ⟨hv, huv, hgv⟩
  exact h v hv huv hgv

lemma cm_disj {G : SimpleGraph (Fin 25)} (tri : G.CliqueFree 3) (D : Finset (Fin 25))
    (g : Fin 25 → Fin N) {u u' : Fin 25} (h : G.Adj u u') (j : Fin N) :
    cm G D g u j + cm G D g u' j ≤ cX D g j := by
  rw [← cm_split G D g u j]
  apply Nat.add_le_add_left
  simp only [cm, cn]
  apply card_le_card
  intro v hv
  rw [mem_filter] at hv ⊢
  exact ⟨hv.1, fun huv => tf tri h huv hv.2.1, hv.2.2⟩

/-- degree of an arbitrary vertex, split into neighbours in `D` and full neighbours by type -/
lemma deg_u (G : SimpleGraph (Fin 25)) (D : Finset (Fin 25)) (g : Fin 25 → Fin N) (u : Fin 25) :
    G.degree u = (D.filter (fun v => G.Adj u v)).card + ∑ j, cm G D g u j := by
  have h := fiber_cardN (univ \ D) g (fun v => G.Adj u v) (fun _ => True)
  simp only [if_true] at h
  have h' : ∑ j, cm G D g u j = ((univ \ D).filter (fun v => G.Adj u v)).card := by
    simp only [cm]
    rw [← h]
    congr 1
    ext v; simp
  rw [h', ← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
  rw [← card_union_of_disjoint]
  · congr 1
    ext v
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_sdiff]
    constructor
    · intro hv
      by_cases hD : v ∈ D
      · exact Or.inl ⟨hD, hv⟩
      · exact Or.inr ⟨hD, hv⟩
    · rintro (⟨_, hv⟩ | ⟨_, hv⟩) <;> exact hv
  · rw [Finset.disjoint_left]
    intro v ha hb
    exact (mem_sdiff.mp (mem_filter.mp hb).1).2 (mem_filter.mp ha).1

/-- degree of an image vertex -/
lemma deg_p (G : SimpleGraph (Fin 25)) (W : Fin N → Fin N → Prop) [DecidableRel W]
    (hWs : ∀ i j, W i j → W j i) (p : Fin N → Fin 25) (D : Finset (Fin 25))
    (g : Fin 25 → Fin N) (hg : ∀ v, v ∉ D → FullG G W p v (g v)) (i : Fin N) :
    G.degree (p i) = (D.filter (fun v => G.Adj v (p i))).card +
      ∑ j, if W i j then cX D g j else 0 := by
  have h := fiber_cardN (univ \ D) g (fun _ => True) (fun j => W i j)
  simp only [cX]
  rw [← h, ← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
  rw [← card_union_of_disjoint]
  · congr 1
    ext v
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_sdiff]
    constructor
    · intro hv
      by_cases hD : v ∈ D
      · exact Or.inl ⟨hD, hv.symm⟩
      · exact Or.inr ⟨hD, hWs _ _ ((hg v hD i).mp hv.symm)⟩
    · rintro (⟨_, hv⟩ | ⟨hD, hv⟩)
      · exact hv.symm
      · exact ((hg v hD i).mpr (hWs _ _ hv)).symm
  · rw [Finset.disjoint_left]
    intro v ha hb
    exact (mem_sdiff.mp (mem_filter.mp hb).1).2 (mem_filter.mp ha).1

/-- adjacent full vertices have adjacent types -/
lemma full_edgeG {G : SimpleGraph (Fin 25)} (tri : G.CliqueFree 3) {W : Fin N → Fin N → Prop}
    (hW5 : ∀ i j, ¬ W i j → ∃ l, W i l ∧ W j l) {p : Fin N → Fin 25}
    {u v : Fin 25} {i j : Fin N} (hu : FullG G W p u i) (hv : FullG G W p v j)
    (huv : G.Adj u v) : W i j := by
  by_contra h
  obtain ⟨l, hl1, hl2⟩ := hW5 i j h
  exact tf tri huv ((hu l).mpr hl1) ((hv l).mpr hl2)

/-- degree bound for a full neighbour `z` of `w` -/
lemma deg_full {G : SimpleGraph (Fin 25)} (tri : G.CliqueFree 3) (W : Fin N → Fin N → Prop)
    [DecidableRel W] (hW5 : ∀ i j, ¬ W i j → ∃ l, W i l ∧ W j l) (p : Fin N → Fin 25)
    (D : Finset (Fin 25)) (g : Fin 25 → Fin N) (hg : ∀ v, v ∉ D → FullG G W p v (g v))
    {w z : Fin 25} (hz : z ∉ D) (hwz : G.Adj w z) :
    G.degree z ≤ (D.filter (fun v => G.Adj z v)).card +
      ∑ j, if W (g z) j then cn G D g w j else 0 := by
  have h := fiber_cardN (univ \ D) g (fun v => ¬ G.Adj w v) (fun j => W (g z) j)
  simp only [cn]
  rw [← h, ← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro v hv
  simp only [mem_filter, mem_univ, true_and, mem_union, mem_sdiff] at hv ⊢
  by_cases hD : v ∈ D
  · exact Or.inl ⟨hD, hv⟩
  · exact Or.inr ⟨hD, fun hwv => tf tri hwz hwv hv, full_edgeG tri hW5 (hg z hz) (hg v hD) hv⟩

end gen

lemma deg_mono {G H : SimpleGraph (Fin 25)} (hGH : G ≤ H) (x : Fin 25) :
    G.degree x ≤ H.degree x := by
  rw [← G.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree]
  apply card_le_card
  intro y hy
  rw [mem_neighborFinset] at hy ⊢
  exact hGH hy

/-- every triangle-free graph lies in a maximal one, in which two distinct non-adjacent vertices
always have a common neighbour -/
lemma exists_mtf (G : SimpleGraph (Fin 25)) (tri : G.CliqueFree 3) :
    ∃ H : SimpleGraph (Fin 25), G ≤ H ∧ H.CliqueFree 3 ∧
      ∀ u v, u ≠ v → ¬ H.Adj u v → ∃ z, H.Adj u z ∧ H.Adj v z := by
  obtain ⟨H, hGH, hmax⟩ := Set.Finite.exists_le_maximal
    (Set.toFinite {H : SimpleGraph (Fin 25) | H.CliqueFree 3}) tri
  have htri : H.CliqueFree 3 := hmax.prop
  refine ⟨H, hGH, htri, ?_⟩
  intro u v huv hnadj
  by_contra hcon
  have hno : ∀ z, H.Adj u z → H.Adj v z → False := fun z h1 h2 => hcon ⟨z, h1, h2⟩
  let H' : SimpleGraph (Fin 25) :=
    { Adj := fun a b => H.Adj a b ∨ (a = u ∧ b = v ∨ a = v ∧ b = u)
      symm := ⟨by
        intro a b h
        rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl h.symm
        · exact Or.inr (Or.inr ⟨h2, h1⟩)
        · exact Or.inr (Or.inl ⟨h2, h1⟩)⟩
      loopless := ⟨by
        intro a h
        rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact H.ne_of_adj h rfl
        · exact huv (h1.symm.trans h2)
        · exact huv (h2.symm.trans h1)⟩ }
  have hle : H ≤ H' := fun a b h => Or.inl h
  have hnew2 : ∀ x y z : Fin 25, (x = u ∧ y = v ∨ x = v ∧ y = u) →
      (x = u ∧ z = v ∨ x = v ∧ z = u) → y = z := by
    intro x y z h1 h2
    rcases h1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases h2 with ⟨b1, b2⟩ | ⟨b1, b2⟩
    · rw [a2, b2]
    · exact absurd (a1.symm.trans b1) huv
    · exact absurd (b1.symm.trans a1) huv
    · rw [a2, b2]
  have hsw : ∀ x y : Fin 25, (x = u ∧ y = v ∨ x = v ∧ y = u) →
      (y = u ∧ x = v ∨ y = v ∧ x = u) := by
    intro x y h
    rcases h with ⟨a1, a2⟩ | ⟨a1, a2⟩
    · exact Or.inr ⟨a2, a1⟩
    · exact Or.inl ⟨a2, a1⟩
  have htri' : H'.CliqueFree 3 := by
    intro s hs
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := is3Clique_iff.mp hs
    have hab_ne : a ≠ b := H'.ne_of_adj hab
    have hac_ne : a ≠ c := H'.ne_of_adj hac
    have hbc_ne : b ≠ c := H'.ne_of_adj hbc
    have hab' : H.Adj a b ∨ (a = u ∧ b = v ∨ a = v ∧ b = u) := hab
    have hac' : H.Adj a c ∨ (a = u ∧ c = v ∨ a = v ∧ c = u) := hac
    have hbc' : H.Adj b c ∨ (b = u ∧ c = v ∨ b = v ∧ c = u) := hbc
    by_cases n1 : (a = u ∧ b = v ∨ a = v ∧ b = u)
    · have oac : H.Adj a c := by
        rcases hac' with h | h
        · exact h
        · exact absurd (hnew2 a b c n1 h) hbc_ne
      have obc : H.Adj b c := by
        rcases hbc' with h | h
        · exact h
        · exact absurd (hnew2 b a c (hsw a b n1) h) hac_ne
      rcases n1 with ⟨a1, a2⟩ | ⟨a1, a2⟩
      · exact hno c (a1 ▸ oac) (a2 ▸ obc)
      · exact hno c (a2 ▸ obc) (a1 ▸ oac)
    · have oab : H.Adj a b := by
        rcases hab' with h | h
        · exact h
        · exact absurd h n1
      by_cases n2 : (a = u ∧ c = v ∨ a = v ∧ c = u)
      · have obc : H.Adj b c := by
          rcases hbc' with h | h
          · exact h
          · exact absurd (hnew2 c a b (hsw a c n2) (hsw b c h)) hab_ne
        rcases n2 with ⟨a1, a2⟩ | ⟨a1, a2⟩
        · exact hno b (a1 ▸ oab) (a2 ▸ obc.symm)
        · exact hno b (a2 ▸ obc.symm) (a1 ▸ oab)
      · have oac : H.Adj a c := by
          rcases hac' with h | h
          · exact h
          · exact absurd h n2
        by_cases n3 : (b = u ∧ c = v ∨ b = v ∧ c = u)
        · rcases n3 with ⟨a1, a2⟩ | ⟨a1, a2⟩
          · exact hno a (a1 ▸ oab.symm) (a2 ▸ oac.symm)
          · exact hno a (a2 ▸ oac.symm) (a1 ▸ oab.symm)
        · have obc : H.Adj b c := by
            rcases hbc' with h | h
            · exact h
            · exact absurd h n3
          exact tf htri oab oac obc
  have hle' : H' ≤ H := hmax.le_of_ge htri' hle
  have huv' : H'.Adj u v := Or.inr (Or.inl ⟨rfl, rfl⟩)
  exact hnadj (hle' huv')

def IsHom2 (G : SimpleGraph (Fin 25)) (p : Fin 5 → Fin 25) : Prop :=
  ∀ i, G.Adj (p i) (p (i + 2))

def IsHom3 (G : SimpleGraph (Fin 25)) (p : Fin 8 → Fin 25) : Prop :=
  ∀ i, G.Adj (p i) (p (i + 3)) ∧ G.Adj (p i) (p (i + 4))

def IsHom4 (G : SimpleGraph (Fin 25)) (p : Fin 11 → Fin 25) : Prop :=
  ∀ i, G.Adj (p i) (p (i + 4)) ∧ G.Adj (p i) (p (i + 5))

lemma T1 (G : SimpleGraph (Fin 25)) (tri : G.CliqueFree 3) (hd : ∀ x, 9 ≤ G.degree x)
    (h : ¬ ∃ p, IsHom2 G p) : ∃ c : Fin 25 → Bool, ∀ u v, G.Adj u v → c u ≠ c v := by
  refine ⟨fun x => decide (∃ a, G.Adj 0 a ∧ G.Adj a x), fun u w huw => ?_⟩
  by_cases hu : ∃ a, G.Adj 0 a ∧ G.Adj a u <;> by_cases hw : ∃ a, G.Adj 0 a ∧ G.Adj a w
  · exfalso
    obtain ⟨a1, h1, h1'⟩ := hu
    obtain ⟨a2, h2, h2'⟩ := hw
    apply h
    refine ⟨![0, w, a1, a2, u], ?_⟩
    intro i
    fin_cases i
    · exact h1
    · exact h2'.symm
    · exact h1'
    · exact h2.symm
    · exact huw
  · simp [hu, hw]
  · simp [hu, hw]
  · exfalso
    have hdu := hd u
    have hdw := hd w
    have hdv := hd 0
    rw [← G.card_neighborFinset_eq_degree] at hdu hdw hdv
    have hdisj : Disjoint (G.neighborFinset u) (G.neighborFinset w) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      rw [mem_neighborFinset] at hx hx'
      exact tf tri huw hx hx'
    have hsub : G.neighborFinset u ∪ G.neighborFinset w ⊆
        univ \ insert (0 : Fin 25) (G.neighborFinset 0) := by
      intro x hx
      simp only [mem_union, mem_neighborFinset, mem_sdiff, mem_univ, true_and, mem_insert,
        not_or] at hx ⊢
      constructor
      · rintro rfl
        rcases hx with hx | hx
        · exact hw ⟨u, hx.symm, huw⟩
        · exact hu ⟨w, hx.symm, huw.symm⟩
      · intro hvx
        rcases hx with hx | hx
        · exact hu ⟨x, hvx, hx.symm⟩
        · exact hw ⟨x, hvx, hx.symm⟩
    have hc := card_le_card hsub
    rw [card_union_of_disjoint hdisj, card_sdiff_of_subset (subset_univ _), card_univ,
      Fintype.card_fin, card_insert_of_notMem (by simp)] at hc
    omega

lemma hom4_adj {G : SimpleGraph (Fin 25)} {p : Fin 11 → Fin 25} (hp : IsHom4 G p) :
    ∀ i j, W4 i j → G.Adj (p i) (p j) := by
  intro i j h
  rcases h with rfl | rfl | rfl | rfl
  · exact (hp i).1
  · exact (hp i).2
  · have h := (hp (i + 6)).2.symm
    have e : i + 6 + 5 = i := by
      have h0 : (6 : Fin 11) + 5 = 0 := by decide
      rw [add_assoc, h0, add_zero]
    rwa [e] at h
  · have h := (hp (i + 7)).1.symm
    have e : i + 7 + 4 = i := by
      have h0 : (7 : Fin 11) + 4 = 0 := by decide
      rw [add_assoc, h0, add_zero]
    rwa [e] at h

/-- trace of a vertex on the image of `p` -/
noncomputable def tr (G : SimpleGraph (Fin 25)) (p : Fin 11 → Fin 25) (v : Fin 25) : Fin 11 → Bool :=
  fun i => decide (G.Adj v (p i))

/-- size of the trace -/
noncomputable def tc (G : SimpleGraph (Fin 25)) (p : Fin 11 → Fin 25) (v : Fin 25) : ℕ :=
  ∑ i, if tr G p v i = true then 1 else 0

lemma tr_ind {G : SimpleGraph (Fin 25)} (tri : G.CliqueFree 3) {p : Fin 11 → Fin 25}
    (hp : IsHom4 G p) (v : Fin 25) :
    ∀ i j, tr G p v i = true → tr G p v j = true → ¬ W4 i j := by
  intro i j hi hj hW
  simp only [tr, decide_eq_true_eq] at hi hj
  exact tf tri hi hj (hom4_adj hp i j hW)

lemma sum_tc (G : SimpleGraph (Fin 25)) (p : Fin 11 → Fin 25) :
    ∑ v, tc G p v = ∑ i, G.degree (p i) := by
  simp only [tc, tr, decide_eq_true_eq]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i _
  rw [deg_eq_sum]

lemma sum_tc_ge {G : SimpleGraph (Fin 25)} (hd : ∀ x, 9 ≤ G.degree x) (p : Fin 11 → Fin 25) :
    99 ≤ ∑ v, tc G p v := by
  rw [sum_tc]
  have h : ∑ _i : Fin 11, 9 ≤ ∑ i, G.degree (p i) := sum_le_sum (fun i _ => hd (p i))
  simpa using h

lemma tc_le {G : SimpleGraph (Fin 25)} (tri : G.CliqueFree 3) {p : Fin 11 → Fin 25}
    (hp : IsHom4 G p) (v : Fin 25) : tc G p v ≤ 4 :=
  BL1 _ (tr_ind tri hp v)

lemma tc_ge {G : SimpleGraph (Fin 25)} (tri : G.CliqueFree 3) (hd : ∀ x, 9 ≤ G.degree x)
    {p : Fin 11 → Fin 25} (hp : IsHom4 G p) (w : Fin 25) : 3 ≤ tc G p w := by
  have h := sum_tc_ge hd p
  rw [← Finset.add_sum_erase univ _ (mem_univ w)] at h
  have h2 : ∑ x ∈ univ.erase w, tc G p x ≤ (univ.erase w).card • 4 :=
    Finset.sum_le_card_nsmul _ _ _ (fun x _ => tc_le tri hp x)
  rw [card_erase_of_mem (mem_univ w), card_univ, Fintype.card_fin] at h2
  simp only [smul_eq_mul] at h2
  omega

lemma tc_unique {G : SimpleGraph (Fin 25)} (tri : G.CliqueFree 3) (hd : ∀ x, 9 ≤ G.degree x)
    {p : Fin 11 → Fin 25} (hp : IsHom4 G p) {v w : Fin 25} (hvw : v ≠ w)
    (hv : tc G p v ≤ 3) (hw : tc G p w ≤ 3) : False := by
  have h := sum_tc_ge hd p
  rw [← Finset.add_sum_erase univ _ (mem_univ w)] at h
  have hmem : v ∈ univ.erase w := mem_erase.mpr ⟨hvw, mem_univ v⟩
  rw [← Finset.add_sum_erase _ _ hmem] at h
  have h2 : ∑ x ∈ (univ.erase w).erase v, tc G p x ≤ ((univ.erase w).erase v).card • 4 :=
    Finset.sum_le_card_nsmul _ _ _ (fun x _ => tc_le tri hp x)
  rw [card_erase_of_mem hmem, card_erase_of_mem (mem_univ w), card_univ, Fintype.card_fin] at h2
  simp only [smul_eq_mul] at h2
  omega

/-- `v` is full of type `c` -/
def Full (G : SimpleGraph (Fin 25)) (p : Fin 11 → Fin 25) (v : Fin 25) (c : Fin 11) : Prop :=
  ∀ j, G.Adj v (p j) ↔ W4 c j

lemma full_of_tc {G : SimpleGraph (Fin 25)} (tri : G.CliqueFree 3) {p : Fin 11 → Fin 25}
    (hp : IsHom4 G p) {v : Fin 25} (h : tc G p v = 4) : ∃ c, Full G p v c := by
  obtain ⟨c, hc⟩ := BL2 _ (tr_ind tri hp v) h
  refine ⟨c, fun j => ?_⟩
  have := hc j
  simpa [tr] using this

lemma full_edge {G : SimpleGraph (Fin 25)} (tri : G.CliqueFree 3) {p : Fin 11 → Fin 25}
    {u v : Fin 25} {i j : Fin 11} (hu : Full G p u i) (hv : Full G p v j) (huv : G.Adj u v) :
    W4 i j := by
  by_contra h
  obtain ⟨l, hl1, hl2⟩ := BL5 i j h
  exact tf tri huv ((hu l).mpr hl1) ((hv l).mpr hl2)

lemma fiber_card (S : Finset (Fin 25)) (g : Fin 25 → Fin 11) (Q : Fin 25 → Prop)
    (R : Fin 11 → Prop) [DecidablePred Q] [DecidablePred R] :
    (S.filter (fun v => Q v ∧ R (g v))).card =
      ∑ j, if R j then (S.filter (fun v => Q v ∧ g v = j)).card else 0 := by
  rw [Finset.card_eq_sum_card_fiberwise (f := g) (t := univ) (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro j _
  split_ifs with h
  · congr 1
    ext v
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨hS, hQ, _⟩, rfl⟩
      exact ⟨hS, hQ, rfl⟩
    · rintro ⟨hS, hQ, rfl⟩
      exact ⟨⟨hS, hQ, h⟩, rfl⟩
  · rw [card_eq_zero]
    ext v
    simp only [mem_filter, notMem_empty, iff_false]
    rintro ⟨⟨_, _, hR⟩, rfl⟩
    exact h hR

lemma sumW (X : Fin 11 → ℕ) (c : Fin 11) :
    (∑ j, if W4 c j then X j else 0) = X (c + 4) + X (c + 5) + X (c + 6) + X (c + 7) := by
  have e : (univ.filter (fun j => W4 c j)) = {c + 4, c + 5, c + 6, c + 7} := by
    ext j; simp [W4]
  rw [← Finset.sum_filter, e]
  rw [sum_insert (by simp), sum_insert (by simp), sum_insert (by simp), sum_singleton]
  ring

lemma sum5 (X : Fin 11 → ℕ) (s : Fin 11) :
    (∑ j, if (j = s + 10 ∨ j = s ∨ j = s + 1 ∨ j = s + 2 ∨ j = s + 3) then X j else 0) =
      X (s + 10) + X s + X (s + 1) + X (s + 2) + X (s + 3) := by
  have e : (univ.filter (fun j => j = s + 10 ∨ j = s ∨ j = s + 1 ∨ j = s + 2 ∨ j = s + 3)) =
      {s + 10, s, s + 1, s + 2, s + 3} := by
    ext j; simp
  rw [← Finset.sum_filter, e]
  rw [sum_insert (by simp), sum_insert (by simp), sum_insert (by simp), sum_insert (by simp),
    sum_singleton]
  ring

set_option maxHeartbeats 1600000 in
lemma trouble {G : SimpleGraph (Fin 25)} (tri : G.CliqueFree 3) (hd : ∀ x, 9 ≤ G.degree x)
    {p : Fin 11 → Fin 25} (w : Fin 25) (g : Fin 25 → Fin 11)
    (hg : ∀ v, v ≠ w → Full G p v (g v)) (htw : tc G p w = 3)
    (htc : ∀ v, v ≠ w → tc G p v = 4) (s : Fin 11)
    (hs : ∀ l, G.Adj w (p l) ↔ (l = s ∨ l = s + 1 ∨ l = s + 2))
    (u1 u2 : Fin 25) (h1 : G.Adj w u1) (g1 : g u1 = s + 3) (h2 : G.Adj w u2)
    (g2 : g u2 = s + 10) : False := by
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin 25), S = univ.erase w := ⟨_, rfl⟩
  have hSm : ∀ v, v ∈ S ↔ v ≠ w := by intro v; simp [hS]
  -- every image vertex has degree exactly 9
  have hsum : ∑ i, G.degree (p i) = 99 := by
    rw [← sum_tc, ← Finset.add_sum_erase univ _ (mem_univ w), htw,
      sum_congr rfl (fun v hv => htc v (ne_of_mem_erase hv)), Finset.sum_const,
      card_erase_of_mem (mem_univ w), card_univ, Fintype.card_fin]
    rfl
  have hdeg : ∀ i, G.degree (p i) = 9 := by
    intro i
    by_contra hne
    have h10 : 10 ≤ G.degree (p i) := by have := hd (p i); omega
    have h := hsum
    rw [← Finset.add_sum_erase univ _ (mem_univ i)] at h
    have h2 : ∑ _x ∈ univ.erase i, 9 ≤ ∑ x ∈ univ.erase i, G.degree (p x) :=
      sum_le_sum (fun x _ => hd (p x))
    rw [Finset.sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin] at h2
    simp only [smul_eq_mul] at h2
    omega
  -- class sizes
  obtain ⟨X, hX⟩ : ∃ X : Fin 11 → ℕ, ∀ j, X j = (S.filter (fun v => True ∧ g v = j)).card :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : Fin 11 → ℕ, ∀ j, m j = (S.filter (fun v => G.Adj w v ∧ g v = j)).card :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨m', hm'⟩ : ∃ m' : Fin 11 → ℕ,
      ∀ j, m' j = (S.filter (fun v => ¬ G.Adj w v ∧ g v = j)).card := ⟨_, fun _ => rfl⟩
  have hsplit : ∀ j, m' j + m j = X j := by
    intro j
    rw [hm', hm, hX]
    have e : S.filter (fun v => True ∧ g v = j) =
        S.filter (fun v => ¬ G.Adj w v ∧ g v = j) ∪ S.filter (fun v => G.Adj w v ∧ g v = j) := by
      ext v
      simp only [mem_filter, mem_union, true_and]
      constructor
      · rintro ⟨hv, hgv⟩
        by_cases ha : G.Adj w v
        · exact Or.inr ⟨hv, ha, hgv⟩
        · exact Or.inl ⟨hv, ha, hgv⟩
      · rintro (⟨hv, _, hgv⟩ | ⟨hv, _, hgv⟩) <;> exact ⟨hv, hgv⟩
    rw [e]
    symm
    apply card_union_of_disjoint
    rw [Finset.disjoint_left]
    intro v ha hb
    exact (mem_filter.mp ha).2.1 (mem_filter.mp hb).2.1
  have hwin : ∀ i, (if G.Adj w (p i) then 1 else 0) +
      (X (i + 4) + X (i + 5) + X (i + 6) + X (i + 7)) = 9 := by
    intro i
    rw [← hdeg i, deg_eq_sum, ← Finset.add_sum_erase univ _ (mem_univ w)]
    congr 1
    rw [← hS, ← card_filter]
    have e : S.filter (fun v => G.Adj v (p i)) = S.filter (fun v => True ∧ W4 i (g v)) := by
      apply filter_congr
      intro v hv
      have := hg v ((hSm v).mp hv) i
      constructor
      · intro h; exact ⟨trivial, W4_symm _ _ (this.mp h)⟩
      · rintro ⟨_, h⟩; exact this.mpr (W4_symm _ _ h)
    rw [e, fiber_card S g (fun _ => True) (fun j => W4 i j)]
    simp only [← hX]
    exact (sumW X i).symm
  have hZ : ∀ k : Fin 11, (if (k = 0 ∨ k = 1 ∨ k = 2) then 1 else 0) +
      (X (s + (k + 4)) + X (s + (k + 5)) + X (s + (k + 6)) + X (s + (k + 7))) = 9 := by
    intro k
    have := hwin (s + k)
    rw [if_congr ((hs (s + k)).trans (BL8 s k)) rfl rfl, add_assoc s k 4, add_assoc s k 5,
      add_assoc s k 6, add_assoc s k 7] at this
    exact this
  have e0 := hZ 0
  have e1 := hZ 1
  have e2 := hZ 2
  have e3 := hZ 3
  have e4 := hZ 4
  have e5 := hZ 5
  have e6 := hZ 6
  have e7 := hZ 7
  have e8 := hZ 8
  have e9 := hZ 9
  have e10 := hZ 10
  simp at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
  have hw9 : 9 ≤ m (s + 10) + m s + m (s + 1) + m (s + 2) + m (s + 3) := by
    have hdw := hd w
    rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter] at hdw
    have hsub : univ.filter (fun v => G.Adj w v) ⊆ S.filter (fun v => G.Adj w v ∧
        (g v = s + 10 ∨ g v = s ∨ g v = s + 1 ∨ g v = s + 2 ∨ g v = s + 3)) := by
      intro v hv
      rw [mem_filter] at hv ⊢
      have hvw : v ≠ w := (G.ne_of_adj hv.2).symm
      refine ⟨(hSm v).mpr hvw, hv.2, BL4 s (g v) ?_⟩
      intro l hl hcon
      exact tf tri hv.2 ((hs l).mpr hcon) ((hg v hvw l).mpr hl)
    have hc := le_trans hdw (card_le_card hsub)
    rw [fiber_card S g (fun v => G.Adj w v)
      (fun j => j = s + 10 ∨ j = s ∨ j = s + 1 ∨ j = s + 2 ∨ j = s + 3)] at hc
    simp only [← hm] at hc
    rw [sum5 m s] at hc
    exact hc
  have hu1w : u1 ≠ w := (G.ne_of_adj h1).symm
  have hu2w : u2 ≠ w := (G.ne_of_adj h2).symm
  have hu1 : 9 ≤ m' (s + 7) + m' (s + 8) + m' (s + 9) + m' (s + 10) + 1 := by
    have hdu := hd u1
    rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter] at hdu
    have hsub : univ.filter (fun v => G.Adj u1 v) ⊆
        insert w (S.filter (fun v => ¬ G.Adj w v ∧ W4 (s + 3) (g v))) := by
      intro v hv
      rw [mem_filter] at hv
      by_cases hvw : v = w
      · rw [hvw]; exact mem_insert_self _ _
      · apply mem_insert_of_mem
        rw [mem_filter]
        refine ⟨(hSm v).mpr hvw, fun hwv => tf tri h1 hwv hv.2, ?_⟩
        have := full_edge tri (hg u1 hu1w) (hg v hvw) hv.2
        rwa [g1] at this
    have hc := le_trans (le_trans hdu (card_le_card hsub)) (card_insert_le _ _)
    rw [fiber_card S g (fun v => ¬ G.Adj w v) (fun j => W4 (s + 3) j)] at hc
    simp only [← hm'] at hc
    rw [sumW m' (s + 3)] at hc
    have a1 : s + 3 + 4 = s + 7 := by rw [add_assoc]; rfl
    have a2 : s + 3 + 5 = s + 8 := by rw [add_assoc]; rfl
    have a3 : s + 3 + 6 = s + 9 := by rw [add_assoc]; rfl
    have a4 : s + 3 + 7 = s + 10 := by rw [add_assoc]; rfl
    rw [a1, a2, a3, a4] at hc
    exact hc
  have hu2 : 9 ≤ m' (s + 3) + m' (s + 4) + m' (s + 5) + m' (s + 6) + 1 := by
    have hdu := hd u2
    rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter] at hdu
    have hsub : univ.filter (fun v => G.Adj u2 v) ⊆
        insert w (S.filter (fun v => ¬ G.Adj w v ∧ W4 (s + 10) (g v))) := by
      intro v hv
      rw [mem_filter] at hv
      by_cases hvw : v = w
      · rw [hvw]; exact mem_insert_self _ _
      · apply mem_insert_of_mem
        rw [mem_filter]
        refine ⟨(hSm v).mpr hvw, fun hwv => tf tri h2 hwv hv.2, ?_⟩
        have := full_edge tri (hg u2 hu2w) (hg v hvw) hv.2
        rwa [g2] at this
    have hc := le_trans (le_trans hdu (card_le_card hsub)) (card_insert_le _ _)
    rw [fiber_card S g (fun v => ¬ G.Adj w v) (fun j => W4 (s + 10) j)] at hc
    simp only [← hm'] at hc
    rw [sumW m' (s + 10)] at hc
    have a1 : s + 10 + 4 = s + 3 := by rw [add_assoc]; rfl
    have a2 : s + 10 + 5 = s + 4 := by rw [add_assoc]; rfl
    have a3 : s + 10 + 6 = s + 5 := by rw [add_assoc]; rfl
    have a4 : s + 10 + 7 = s + 6 := by rw [add_assoc]; rfl
    rw [a1, a2, a3, a4] at hc
    exact hc
  have s0 := hsplit s
  have s1 := hsplit (s + 1)
  have s2 := hsplit (s + 2)
  have s3 := hsplit (s + 3)
  have s4 := hsplit (s + 4)
  have s5 := hsplit (s + 5)
  have s6 := hsplit (s + 6)
  have s7 := hsplit (s + 7)
  have s8 := hsplit (s + 8)
  have s9 := hsplit (s + 9)
  have s10 := hsplit (s + 10)
  omega

lemma T2 (G : SimpleGraph (Fin 25)) (tri : G.CliqueFree 3) (hd : ∀ x, 9 ≤ G.degree x)
    (p : Fin 11 → Fin 25) (hp : IsHom4 G p) :
    ∃ f : Fin 25 → Fin 11, ∀ u v, G.Adj u v →
      (f v = f u + 4 ∨ f v = f u + 5 ∨ f v = f u + 6 ∨ f v = f u + 7) := by
  by_cases hex : ∃ w, tc G p w ≤ 3
  · obtain ⟨w, hw⟩ := hex
    have hw3 : tc G p w = 3 := le_antisymm hw (tc_ge tri hd hp w)
    have htc : ∀ v, v ≠ w → tc G p v = 4 := by
      intro v hv
      have h4 := tc_le tri hp v
      by_contra hne
      exact tc_unique tri hd hp hv (by omega) hw
    have hfull : ∀ v, v ≠ w → ∃ c, Full G p v c := fun v hv => full_of_tc tri hp (htc v hv)
    choose! g hg using hfull
    have hallow : ∀ v, G.Adj w v → ∀ l, W4 (g v) l → tr G p w l = false := by
      intro v hv l hl
      have hvw : v ≠ w := (G.ne_of_adj hv).symm
      by_contra hcon
      have hwl : G.Adj w (p l) := by simpa [tr] using hcon
      exact tf tri hv hwl ((hg v hvw l).mpr hl)
    have build : ∀ c : Fin 11, (∀ v, G.Adj w v → W4 c (g v)) →
        ∃ f : Fin 25 → Fin 11, ∀ u v, G.Adj u v →
          (f v = f u + 4 ∨ f v = f u + 5 ∨ f v = f u + 6 ∨ f v = f u + 7) := by
      intro c hc
      refine ⟨fun v => if v = w then c else g v, ?_⟩
      intro u v huv
      by_cases hu : u = w <;> by_cases hv : v = w
      · exact absurd (hu.trans hv.symm) (G.ne_of_adj huv)
      · simp only [hu, hv, if_true, if_false]
        exact hc v (hu ▸ huv)
      · simp only [hu, hv, if_true, if_false]
        exact W4_symm _ _ (hc u (hv ▸ huv.symm))
      · simp only [hu, hv, if_false]
        exact full_edge tri (hg u hu) (hg v hv) huv
    rcases BL3 (tr G p w) (tr_ind tri hp w) hw3 with ⟨c, hc⟩ | ⟨s, hs⟩
    · exact build c (fun v hv => hc (g v) (hallow v hv))
    · have hs' : ∀ l, G.Adj w (p l) ↔ (l = s ∨ l = s + 1 ∨ l = s + 2) := by
        intro l
        have := hs l
        simpa [tr] using this
      have htypes : ∀ v, G.Adj w v →
          (g v = s + 10 ∨ g v = s ∨ g v = s + 1 ∨ g v = s + 2 ∨ g v = s + 3) := by
        intro v hv
        apply BL4 s (g v)
        intro l hl hcon
        have h1 := hallow v hv l hl
        have h2 := (hs l).mpr hcon
        rw [h1] at h2
        exact Bool.false_ne_true h2
      by_cases h1 : ∃ u, G.Adj w u ∧ g u = s + 3
      · by_cases h2 : ∃ u, G.Adj w u ∧ g u = s + 10
        · exfalso
          obtain ⟨u1, hu1, gu1⟩ := h1
          obtain ⟨u2, hu2, gu2⟩ := h2
          exact trouble tri hd w g hg hw3 htc s hs' u1 u2 hu1 gu1 hu2 gu2
        · apply build (s + 7)
          intro v hv
          apply BL6
          rcases htypes v hv with h | h | h | h | h
          · exact absurd ⟨v, hv, h⟩ h2
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h))
      · apply build (s + 6)
        intro v hv
        apply BL7
        rcases htypes v hv with h | h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
        · exact absurd ⟨v, hv, h⟩ h1
  · have hfull : ∀ v, ∃ c, Full G p v c := by
      intro v
      apply full_of_tc tri hp
      have h4 := tc_le tri hp v
      by_contra hne
      exact hex ⟨v, by omega⟩
    choose g hg using hfull
    exact ⟨g, fun u v huv => full_edge tri (hg u) (hg v) huv⟩

lemma hom3_adj {G : SimpleGraph (Fin 25)} {p : Fin 8 → Fin 25} (hp : IsHom3 G p) :
    ∀ i j, W3 i j → G.Adj (p i) (p j) := by
  intro i j h
  rcases h with rfl | rfl | rfl
  · exact (hp i).1
  · exact (hp i).2
  · have h := (hp (i + 5)).1.symm
    have e : i + 5 + 3 = i := by
      have h0 : (5 : Fin 8) + 3 = 0 := by decide
      rw [add_assoc, h0, add_zero]
    rwa [e] at h

lemma tr3_ind {G : SimpleGraph (Fin 25)} (tri : G.CliqueFree 3) {p : Fin 8 → Fin 25}
    (hp : IsHom3 G p) (v : Fin 25) :
    ∀ i j, G.Adj v (p i) → G.Adj v (p j) → ¬ W3 i j :=
  fun i j hi hj hW => tf tri hi hj (hom3_adj hp i j hW)

lemma tc3_le {G : SimpleGraph (Fin 25)} (tri : G.CliqueFree 3) {p : Fin 8 → Fin 25}
    (hp : IsHom3 G p) (v : Fin 25) : tcG G p v ≤ 3 := by
  have h := C3_le (fun i => decide (G.Adj v (p i)))
    (by simpa using tr3_ind tri hp v)
  simpa [tcG] using h

lemma full3_of_tc {G : SimpleGraph (Fin 25)} (tri : G.CliqueFree 3) {p : Fin 8 → Fin 25}
    (hp : IsHom3 G p) {v : Fin 25} (h : tcG G p v = 3) : ∃ c, FullG G W3 p v c := by
  obtain ⟨c, hc⟩ := C3_full (fun i => decide (G.Adj v (p i)))
    (by simpa using tr3_ind tri hp v) (by simpa [tcG] using h)
  refine ⟨c, fun j => ?_⟩
  have := hc j
  simpa using this

lemma full3_p {G : SimpleGraph (Fin 25)} (tri : G.CliqueFree 3) {p : Fin 8 → Fin 25}
    (hp : IsHom3 G p) (l : Fin 8) : FullG G W3 p (p l) l := by
  intro j
  constructor
  · intro h
    by_contra hW
    obtain ⟨m, h1, h2⟩ := W3_5 l j hW
    exact tf tri h (hom3_adj hp l m h1) (hom3_adj hp j m h2)
  · exact hom3_adj hp l j

lemma sumW3 (X : Fin 8 → ℕ) (c : Fin 8) :
    (∑ j, if W3 c j then X j else 0) = X (c + 3) + X (c + 4) + X (c + 5) := by
  have e : (univ.filter (fun j => W3 c j)) = {c + 3, c + 4, c + 5} := by
    ext j; simp [W3]
  rw [← Finset.sum_filter, e]
  rw [sum_insert (by simp), sum_insert (by simp), sum_singleton]
  ring

lemma sum8 (f : Fin 8 → ℕ) (s : Fin 8) :
    ∑ j, f j = f s + f (s + 1) + f (s + 2) + f (s + 3) + f (s + 4) + f (s + 5) + f (s + 6) +
      f (s + 7) := by
  have h : ∑ j, f j = ∑ k, f (s + k) := (Equiv.sum_comp (Equiv.addLeft s) f).symm
  rw [h, Fin.sum_univ_eight]
  simp

lemma tc3_of_full {G : SimpleGraph (Fin 25)} {p : Fin 8 → Fin 25} {v : Fin 25} {c : Fin 8}
    (h : FullG G W3 p v c) : tcG G p v = 3 := by
  simp only [tcG]
  rw [sum_congr rfl (fun i _ => if_congr (h i) rfl rfl)]
  have := sumW3 (fun _ => 1) c
  simpa using this

lemma full3_unique {G : SimpleGraph (Fin 25)} {p : Fin 8 → Fin 25} {v : Fin 25} {c c' : Fin 8}
    (h : FullG G W3 p v c) (h' : FullG G W3 p v c') : c = c' := by
  have key : ∀ c c' : Fin 8, (∀ l, W3 c l ↔ W3 c' l) → c = c' := by decide +kernel
  exact key c c' (fun l => (h l).symm.trans (h' l))

section k3
variable {G : SimpleGraph (Fin 25)} {p : Fin 8 → Fin 25} {D : Finset (Fin 25)} {g : Fin 25 → Fin 8}

lemma win3 (hg : ∀ v, v ∉ D → FullG G W3 p v (g v)) (i : Fin 8) :
    G.degree (p i) = (D.filter (fun v => G.Adj v (p i))).card +
      (cX D g (i + 3) + cX D g (i + 4) + cX D g (i + 5)) := by
  rw [deg_p G W3 W3_symm p D g hg i, sumW3]

lemma tot3 (D : Finset (Fin 25)) (g : Fin 25 → Fin 8) (t : Fin 8) :
    cX D g t + cX D g (t + 1) + cX D g (t + 2) + cX D g (t + 3) + cX D g (t + 4) +
      cX D g (t + 5) + cX D g (t + 6) + cX D g (t + 7) + D.card = 25 := by
  rw [← sum8 (cX D g) t]
  exact cX_sum D g

lemma degu3 (G : SimpleGraph (Fin 25)) (D : Finset (Fin 25)) (g : Fin 25 → Fin 8)
    (u : Fin 25) (t : Fin 8) :
    G.degree u = (D.filter (fun v => G.Adj u v)).card +
      (cm G D g u t + cm G D g u (t + 1) + cm G D g u (t + 2) + cm G D g u (t + 3) +
        cm G D g u (t + 4) + cm G D g u (t + 5) + cm G D g u (t + 6) + cm G D g u (t + 7)) := by
  rw [← sum8 (cm G D g u) t]
  exact deg_u G D g u

lemma degf3 (tri : G.CliqueFree 3) (hg : ∀ v, v ∉ D → FullG G W3 p v (g v))
    {w z : Fin 25} (hz : z ∉ D) (hwz : G.Adj w z) :
    G.degree z ≤ (D.filter (fun v => G.Adj z v)).card +
      (cn G D g w (g z + 3) + cn G D g w (g z + 4) + cn G D g w (g z + 5)) := by
  have h := deg_full tri W3 W3_5 p D g hg hz hwz
  rwa [sumW3] at h

/-- the image vertex `p l` is full of type `l`, so it is not in `D` once `D` is the non-full set -/
lemma g_p (tri : G.CliqueFree 3) (hp : IsHom3 G p) (hg : ∀ v, v ∉ D → FullG G W3 p v (g v))
    {l : Fin 8} (hl : p l ∉ D) : g (p l) = l :=
  full3_unique (hg (p l) hl) (full3_p tri hp l)

end k3

/-- neighbourhoods inside `D` of two adjacent vertices are disjoint -/
lemma dD_disj {G : SimpleGraph (Fin 25)} (tri : G.CliqueFree 3) (D : Finset (Fin 25))
    {w z : Fin 25} (h : G.Adj w z) :
    (D.filter (fun v => G.Adj w v)).card + (D.filter (fun v => G.Adj z v)).card ≤ D.card := by
  rw [← card_union_of_disjoint]
  · apply card_le_card
    intro v hv
    rcases mem_union.mp hv with hv | hv <;> exact (mem_filter.mp hv).1
  · rw [Finset.disjoint_left]
    intro v ha hb
    exact tf tri h (mem_filter.mp ha).2 (mem_filter.mp hb).2

/-- two adjacent vertices of `D` are not both adjacent to `x` -/
lemma cD_lt {G : SimpleGraph (Fin 25)} (tri : G.CliqueFree 3) (D : Finset (Fin 25))
    {w z : Fin 25} (hw : w ∈ D) (hz : z ∈ D) (h : G.Adj w z) (x : Fin 25) :
    (D.filter (fun v => G.Adj v x)).card + 1 ≤ D.card := by
  by_cases hwx : G.Adj w x
  · have hsub : D.filter (fun v => G.Adj v x) ⊆ D.erase z := by
      intro v hv
      rw [mem_filter] at hv
      rw [mem_erase]
      refine ⟨?_, hv.1⟩
      rintro rfl
      exact tf tri h hwx hv.2
    have := card_le_card hsub
    rw [card_erase_of_mem hz] at this
    have hpos : 0 < D.card := Finset.card_pos.mpr ⟨z, hz⟩
    omega
  · have hsub : D.filter (fun v => G.Adj v x) ⊆ D.erase w := by
      intro v hv
      rw [mem_filter] at hv
      rw [mem_erase]
      refine ⟨?_, hv.1⟩
      rintro rfl
      exact hwx hv.2
    have := card_le_card hsub
    rw [card_erase_of_mem hw] at this
    have hpos : 0 < D.card := Finset.card_pos.mpr ⟨w, hw⟩
    omega

section k3c
variable {G : SimpleGraph (Fin 25)} {p : Fin 8 → Fin 25} {D : Finset (Fin 25)} {g : Fin 25 → Fin 8}

lemma win3k (hg : ∀ v, v ∉ D → FullG G W3 p v (g v)) (t k : Fin 8) :
    G.degree (p (t + k)) = (D.filter (fun v => G.Adj v (p (t + k)))).card +
      (cX D g (t + (k + 3)) + cX D g (t + (k + 4)) + cX D g (t + (k + 5))) := by
  rw [win3 hg (t + k), add_assoc t k 3, add_assoc t k 4, add_assoc t k 5]

lemma cXp (tri : G.CliqueFree 3) (hp : IsHom3 G p) (hg : ∀ v, v ∉ D → FullG G W3 p v (g v))
    (hpD : ∀ l, p l ∉ D) (l : Fin 8) : 1 ≤ cX D g l := by
  have h := cX_pos D g (hpD l)
  rwa [g_p tri hp hg (hpD l)] at h

/-- two adjacent vertices whose full neighbours lie in the same three classes -/
lemma clash3 (tri : G.CliqueFree 3) (hd : ∀ x, 9 ≤ G.degree x) (hp : IsHom3 G p)
    (hg : ∀ v, v ∉ D → FullG G W3 p v (g v)) (hpD : ∀ l, p l ∉ D) (hD3 : D.card ≤ 3)
    {w z : Fin 25} (hwz : G.Adj w z) (t : Fin 8)
    (fw : ∀ k : Fin 8, k ≠ 0 → k ≠ 1 → k ≠ 2 → cm G D g w (t + k) = 0)
    (fz : ∀ k : Fin 8, k ≠ 0 → k ≠ 1 → k ≠ 2 → cm G D g z (t + k) = 0) : False := by
  have dw := degu3 G D g w t
  have dz := degu3 G D g z t
  have hw9 := hd w
  have hz9 := hd z
  have w3 := fw 3 (by decide) (by decide) (by decide)
  have w4 := fw 4 (by decide) (by decide) (by decide)
  have w5 := fw 5 (by decide) (by decide) (by decide)
  have w6 := fw 6 (by decide) (by decide) (by decide)
  have w7 := fw 7 (by decide) (by decide) (by decide)
  have z3 := fz 3 (by decide) (by decide) (by decide)
  have z4 := fz 4 (by decide) (by decide) (by decide)
  have z5 := fz 5 (by decide) (by decide) (by decide)
  have z6 := fz 6 (by decide) (by decide) (by decide)
  have z7 := fz 7 (by decide) (by decide) (by decide)
  have j0 := cm_disj tri D g hwz t
  have j1 := cm_disj tri D g hwz (t + 1)
  have j2 := cm_disj tri D g hwz (t + 2)
  have hdd := dD_disj tri D hwz
  have hwin := win3 hg t
  have hc : (D.filter (fun v => G.Adj v (p t))).card ≤ D.card := card_filter_le _ _
  have h9 := hd (p t)
  have x6 := cXp tri hp hg hpD (t + 6)
  have x7 := cXp tri hp hg hpD (t + 7)
  have htot := tot3 D g t
  omega

/-- two adjacent vertices whose full neighbours lie in windows shifted by one -/
lemma shift1 (tri : G.CliqueFree 3) (hd : ∀ x, 9 ≤ G.degree x) (hp : IsHom3 G p)
    (hg : ∀ v, v ∉ D → FullG G W3 p v (g v)) (hpD : ∀ l, p l ∉ D) (hD3 : D.card ≤ 3)
    {w z : Fin 25} (hw : w ∈ D) (hz : z ∈ D) (hwz : G.Adj w z) (t : Fin 8)
    (fw : ∀ k : Fin 8, k ≠ 0 → k ≠ 1 → k ≠ 2 → cm G D g w (t + k) = 0)
    (fz : ∀ k : Fin 8, k ≠ 1 → k ≠ 2 → k ≠ 3 → cm G D g z (t + k) = 0) : False := by
  have dw := degu3 G D g w t
  have dz := degu3 G D g z t
  have hw9 := hd w
  have hz9 := hd z
  have w3 := fw 3 (by decide) (by decide) (by decide)
  have w4 := fw 4 (by decide) (by decide) (by decide)
  have w5 := fw 5 (by decide) (by decide) (by decide)
  have w6 := fw 6 (by decide) (by decide) (by decide)
  have w7 := fw 7 (by decide) (by decide) (by decide)
  have z0 := fz 0 (by decide) (by decide) (by decide)
  have z4 := fz 4 (by decide) (by decide) (by decide)
  have z5 := fz 5 (by decide) (by decide) (by decide)
  have z6 := fz 6 (by decide) (by decide) (by decide)
  have z7 := fz 7 (by decide) (by decide) (by decide)
  simp only [add_zero] at z0
  have j1 := cm_disj tri D g hwz (t + 1)
  have j2 := cm_disj tri D g hwz (t + 2)
  have s0 := cm_split G D g w t
  have s3 := cm_split G D g z (t + 3)
  have hdd := dD_disj tri D hwz
  have hwin := win3k hg t 1
  simp only [Fin.reduceAdd] at hwin
  have hc := cD_lt tri D hw hz hwz (p (t + 1))
  have h9 := hd (p (t + 1))
  have x7 := cXp tri hp hg hpD (t + 7)
  have htot := tot3 D g t
  omega

/-- two adjacent vertices whose full neighbours lie in windows shifted by two, when at most one
vertex of `D` is adjacent to the image vertex of the common class -/
lemma shift2 (tri : G.CliqueFree 3) (hd : ∀ x, 9 ≤ G.degree x)
    (hg : ∀ v, v ∉ D → FullG G W3 p v (g v)) (hD3 : D.card = 3)
    {a b : Fin 25} (hab : G.Adj a b) (t : Fin 8)
    (fa : ∀ k : Fin 8, k ≠ 0 → k ≠ 1 → k ≠ 2 → cm G D g a (t + k) = 0)
    (fb : ∀ k : Fin 8, k ≠ 2 → k ≠ 3 → k ≠ 4 → cm G D g b (t + k) = 0)
    (hc : (D.filter (fun v => G.Adj v (p (t + 2)))).card ≤ 1) : False := by
  have da := degu3 G D g a t
  have db := degu3 G D g b t
  have ha9 := hd a
  have hb9 := hd b
  have a3 := fa 3 (by decide) (by decide) (by decide)
  have a4 := fa 4 (by decide) (by decide) (by decide)
  have a5 := fa 5 (by decide) (by decide) (by decide)
  have a6 := fa 6 (by decide) (by decide) (by decide)
  have a7 := fa 7 (by decide) (by decide) (by decide)
  have b0 := fb 0 (by decide) (by decide) (by decide)
  have b1 := fb 1 (by decide) (by decide) (by decide)
  have b5 := fb 5 (by decide) (by decide) (by decide)
  have b6 := fb 6 (by decide) (by decide) (by decide)
  have b7 := fb 7 (by decide) (by decide) (by decide)
  simp only [add_zero] at b0
  have j2 := cm_disj tri D g hab (t + 2)
  have s0 := cm_split G D g a t
  have s1 := cm_split G D g a (t + 1)
  have s3 := cm_split G D g b (t + 3)
  have s4 := cm_split G D g b (t + 4)
  have hdd := dD_disj tri D hab
  have hwin := win3k hg t 2
  simp only [Fin.reduceAdd] at hwin
  have h9 := hd (p (t + 2))
  have htot := tot3 D g t
  omega

/-- a vertex of `D` has no neighbour among itself -/
lemma dD_lt (G : SimpleGraph (Fin 25)) (D : Finset (Fin 25)) {w : Fin 25} (hw : w ∈ D) :
    (D.filter (fun v => G.Adj w v)).card + 1 ≤ D.card := by
  have hsub : D.filter (fun v => G.Adj w v) ⊆ D.erase w := by
    intro v hv
    rw [mem_filter] at hv
    rw [mem_erase]
    exact ⟨(G.ne_of_adj hv.2).symm, hv.1⟩
  have := card_le_card hsub
  rw [card_erase_of_mem hw] at this
  have hpos : 0 < D.card := Finset.card_pos.mpr ⟨w, hw⟩
  omega

/-- a vertex with one image neighbour `p s` cannot have full neighbours of both extreme types -/
lemma single1 (tri : G.CliqueFree 3) (hd : ∀ x, 9 ≤ G.degree x)
    (hg : ∀ v, v ∉ D → FullG G W3 p v (g v)) (hD1 : D.card = 1)
    {w : Fin 25} (hw : w ∈ D) (s : Fin 8)
    (_hc0 : (D.filter (fun v => G.Adj v (p s))).card ≤ 1)
    (hck : ∀ k : Fin 8, k ≠ 0 → (D.filter (fun v => G.Adj v (p (s + k)))).card = 0)
    (fw : ∀ k : Fin 8, k = 3 ∨ k = 4 ∨ k = 5 → cm G D g w (s + k) = 0)
    {z1 z2 : Fin 25} (hz1 : z1 ∉ D) (hwz1 : G.Adj w z1) (g1 : g z1 = s + 6)
    (hz2 : z2 ∉ D) (hwz2 : G.Adj w z2) (g2 : g z2 = s + 2) : False := by
  have dw := degu3 G D g w s
  have hw9 := hd w
  have w3 := fw 3 (by decide)
  have w4 := fw 4 (by decide)
  have w5 := fw 5 (by decide)
  have hdw := dD_lt G D hw
  have f1 := degf3 tri hg hz1 hwz1
  have f2 := degf3 tri hg hz2 hwz2
  rw [g1] at f1
  rw [g2] at f2
  simp only [add_assoc, Fin.reduceAdd] at f1 f2
  have hz19 := hd z1
  have hz29 := hd z2
  have c1 : (D.filter (fun v => G.Adj z1 v)).card ≤ D.card := card_filter_le _ _
  have c2 : (D.filter (fun v => G.Adj z2 v)).card ≤ D.card := card_filter_le _ _
  have s0 := cm_split G D g w s
  have s1 := cm_split G D g w (s + 1)
  have s2 := cm_split G D g w (s + 2)
  have s3 := cm_split G D g w (s + 3)
  have s4 := cm_split G D g w (s + 4)
  have s5 := cm_split G D g w (s + 5)
  have s6 := cm_split G D g w (s + 6)
  have s7 := cm_split G D g w (s + 7)
  have e0 := win3 hg s
  have e1 := win3k hg s 1
  have e2 := win3k hg s 2
  have e3 := win3k hg s 3
  have e4 := win3k hg s 4
  have e5 := win3k hg s 5
  have e6 := win3k hg s 6
  have e7 := win3k hg s 7
  simp only [Fin.reduceAdd, add_zero] at e1 e2 e3 e4 e5 e6 e7
  rw [hck 1 (by decide)] at e1
  rw [hck 2 (by decide)] at e2
  rw [hck 3 (by decide)] at e3
  rw [hck 4 (by decide)] at e4
  rw [hck 5 (by decide)] at e5
  rw [hck 6 (by decide)] at e6
  rw [hck 7 (by decide)] at e7
  have d0 := hd (p s)
  have d1 := hd (p (s + 1))
  have d2 := hd (p (s + 2))
  have d3 := hd (p (s + 3))
  have d4 := hd (p (s + 4))
  have d5 := hd (p (s + 5))
  have d6 := hd (p (s + 6))
  have d7 := hd (p (s + 7))
  have htot := tot3 D g s
  omega

lemma cm_ex (G : SimpleGraph (Fin 25)) (D : Finset (Fin 25)) (g : Fin 25 → Fin 8)
    (u : Fin 25) (j : Fin 8) (h : 1 ≤ cm G D g u j) : ∃ v, v ∉ D ∧ g v = j ∧ G.Adj u v := by
  simp only [cm] at h
  obtain ⟨v, hv⟩ := Finset.card_pos.mp h
  rw [mem_filter, mem_sdiff] at hv
  exact ⟨v, hv.1.2, hv.2.2, hv.2.1⟩

/-- a vertex of trace size two (full neighbours in classes `t, t+1, t+2`) adjacent to a vertex
of trace size one whose image neighbour is `p l` with `l` in the same window -/
lemma pairS (tri : G.CliqueFree 3) (hd : ∀ x, 9 ≤ G.degree x)
    (hg : ∀ v, v ∉ D → FullG G W3 p v (g v)) (hD2 : D.card = 2)
    {w z : Fin 25} (hw : w ∈ D) (hz : z ∈ D) (hwz : G.Adj w z) (t l : Fin 8)
    (hl : l = t ∨ l = t + 1 ∨ l = t + 2)
    (hck : ∀ k : Fin 8, k ≠ 0 → k ≠ 1 → k ≠ 2 →
      (D.filter (fun v => G.Adj v (p (t + k)))).card = 0)
    (fw : ∀ k : Fin 8, k ≠ 0 → k ≠ 1 → k ≠ 2 → cm G D g w (t + k) = 0)
    (fz : ∀ k : Fin 8, k = 3 ∨ k = 4 ∨ k = 5 → cm G D g z (l + k) = 0) : False := by
  have dw := degu3 G D g w t
  have dz := degu3 G D g z t
  have hw9 := hd w
  have hz9 := hd z
  have w3 := fw 3 (by decide) (by decide) (by decide)
  have w4 := fw 4 (by decide) (by decide) (by decide)
  have w5 := fw 5 (by decide) (by decide) (by decide)
  have w6 := fw 6 (by decide) (by decide) (by decide)
  have w7 := fw 7 (by decide) (by decide) (by decide)
  have z3 := fz 3 (by decide)
  have z4 := fz 4 (by decide)
  have z5 := fz 5 (by decide)
  have j0 := cm_disj tri D g hwz t
  have j1 := cm_disj tri D g hwz (t + 1)
  have j2 := cm_disj tri D g hwz (t + 2)
  have j3 := cm_disj tri D g hwz (t + 3)
  have j4 := cm_disj tri D g hwz (t + 4)
  have j5 := cm_disj tri D g hwz (t + 5)
  have j6 := cm_disj tri D g hwz (t + 6)
  have j7 := cm_disj tri D g hwz (t + 7)
  have hdd := dD_disj tri D hwz
  have e0 := win3 hg t
  have e1 := win3k hg t 1
  have e2 := win3k hg t 2
  have e3 := win3k hg t 3
  have e4 := win3k hg t 4
  have e5 := win3k hg t 5
  have e6 := win3k hg t 6
  have e7 := win3k hg t 7
  simp only [Fin.reduceAdd, add_zero] at e1 e2 e3 e4 e5 e6 e7
  rw [hck 3 (by decide) (by decide) (by decide)] at e3
  rw [hck 4 (by decide) (by decide) (by decide)] at e4
  rw [hck 5 (by decide) (by decide) (by decide)] at e5
  rw [hck 6 (by decide) (by decide) (by decide)] at e6
  rw [hck 7 (by decide) (by decide) (by decide)] at e7
  have c0 := cD_lt tri D hw hz hwz (p t)
  have c1 := cD_lt tri D hw hz hwz (p (t + 1))
  have c2 := cD_lt tri D hw hz hwz (p (t + 2))
  have d0 := hd (p t)
  have d1 := hd (p (t + 1))
  have d2 := hd (p (t + 2))
  have d3 := hd (p (t + 3))
  have d4 := hd (p (t + 4))
  have d5 := hd (p (t + 5))
  have d6 := hd (p (t + 6))
  have d7 := hd (p (t + 7))
  have htot := tot3 D g t
  rcases hl with rfl | rfl | rfl
  · omega
  · simp only [add_assoc, Fin.reduceAdd] at z3 z4 z5
    omega
  · simp only [add_assoc, Fin.reduceAdd] at z3 z4 z5
    omega

set_option maxHeartbeats 4000000 in
/-- a vertex with no image neighbour at all -/
lemma zero1 (tri : G.CliqueFree 3) (hd : ∀ x, 9 ≤ G.degree x)
    (hg : ∀ v, v ∉ D → FullG G W3 p v (g v)) (hD1 : D.card = 1)
    {w : Fin 25} (hw : w ∈ D)
    (hck : ∀ j : Fin 8, (D.filter (fun v => G.Adj v (p j))).card = 0)
    (hcov : ∀ j : Fin 8, 1 ≤ cm G D g w (j + 3) + cm G D g w (j + 4) + cm G D g w (j + 5)) :
    False := by
  have spade : ∀ j : Fin 8, 1 ≤ cm G D g w j →
      9 ≤ 1 + (cn G D g w (j + 3) + cn G D g w (j + 4) + cn G D g w (j + 5)) := by
    intro j hj
    obtain ⟨z, hzD, hgz, hwz⟩ := cm_ex G D g w j hj
    have f := degf3 tri hg hzD hwz
    rw [hgz] at f
    have c : (D.filter (fun v => G.Adj z v)).card ≤ D.card := card_filter_le _ _
    have := hd z
    omega
  have dw := degu3 G D g w 0
  have hw9 := hd w
  have hdw := dD_lt G D hw
  have p0 := spade 0
  have p1 := spade 1
  have p2 := spade 2
  have p3 := spade 3
  have p4 := spade 4
  have p5 := spade 5
  have p6 := spade 6
  have p7 := spade 7
  have v0 := hcov 0
  have v1 := hcov 1
  have v2 := hcov 2
  have v3 := hcov 3
  have v4 := hcov 4
  have v5 := hcov 5
  have v6 := hcov 6
  have v7 := hcov 7
  have s0 := cm_split G D g w 0
  have s1 := cm_split G D g w 1
  have s2 := cm_split G D g w 2
  have s3 := cm_split G D g w 3
  have s4 := cm_split G D g w 4
  have s5 := cm_split G D g w 5
  have s6 := cm_split G D g w 6
  have s7 := cm_split G D g w 7
  have e0 := win3 hg 0
  have e1 := win3 hg 1
  have e2 := win3 hg 2
  have e3 := win3 hg 3
  have e4 := win3 hg 4
  have e5 := win3 hg 5
  have e6 := win3 hg 6
  have e7 := win3 hg 7
  rw [hck] at e0 e1 e2 e3 e4 e5 e6 e7
  have d0 := hd (p 0)
  have d1 := hd (p 1)
  have d2 := hd (p 2)
  have d3 := hd (p 3)
  have d4 := hd (p 4)
  have d5 := hd (p 5)
  have d6 := hd (p 6)
  have d7 := hd (p 7)
  have htot := tot3 D g 0
  simp only [Fin.reduceAdd, zero_add] at dw p0 p1 p2 p3 p4 p5 p6 p7 v0 v1 v2 v3 v4 v5 v6 v7 e0 e1 e2 e3 e4 e5 e6 e7 htot
  omega

end k3c

section k3d
variable {G : SimpleGraph (Fin 25)} {p : Fin 8 → Fin 25} {D : Finset (Fin 25)} {g : Fin 25 → Fin 8}

/-- a vertex adjacent to `p s`, `p (s+1)` and to full vertices of types `s+7` and `s+2` yields a
homomorphic image of the eleven-vertex circulant -/
lemma mk_hom4 (hp : IsHom3 G p) {w z1 z2 : Fin 25} (s : Fin 8)
    (hw0 : G.Adj w (p s)) (hw1 : G.Adj w (p (s + 1)))
    (hz1 : FullG G W3 p z1 (s + 7)) (hz2 : FullG G W3 p z2 (s + 2))
    (hwz1 : G.Adj w z1) (hwz2 : G.Adj w z2) : ∃ q, IsHom4 G q := by
  have A : ∀ a b : Fin 8, W3 a b → G.Adj (p (s + a)) (p (s + b)) :=
    fun a b h => hom3_adj hp _ _ (W3_shift s a b h)
  have B1 : ∀ b : Fin 8, W3 7 b → G.Adj z1 (p (s + b)) :=
    fun b h => (hz1 (s + b)).mpr (W3_shift s 7 b h)
  have B2 : ∀ b : Fin 8, W3 2 b → G.Adj z2 (p (s + b)) :=
    fun b h => (hz2 (s + b)).mpr (W3_shift s 2 b h)
  have a25 := A 2 5 (by decide)
  have a26 := A 2 6 (by decide)
  have a36 := A 3 6 (by decide)
  have a37 := A 3 7 (by decide)
  have a47 := A 4 7 (by decide)
  have a50 := A 5 0 (by decide)
  have a51 := A 5 1 (by decide)
  have a61 := A 6 1 (by decide)
  have a72 := A 7 2 (by decide)
  have a03 := A 0 3 (by decide)
  have a04 := A 0 4 (by decide)
  have a14 := A 1 4 (by decide)
  have b12 := B1 2 (by decide)
  have b13 := B1 3 (by decide)
  have b14 := B1 4 (by decide)
  have b25 := B2 5 (by decide)
  have b26 := B2 6 (by decide)
  have b27 := B2 7 (by decide)
  simp only [add_zero] at a50 a03 a04
  refine ⟨![z2, p (s + 2), p (s + 3), p (s + 4), w, p (s + 5), p (s + 6), p (s + 7), z1, p s,
    p (s + 1)], ?_⟩
  intro i
  fin_cases i
  · exact ⟨hwz2.symm, b25⟩
  · exact ⟨a25, a26⟩
  · exact ⟨a36, a37⟩
  · exact ⟨a47, b14.symm⟩
  · exact ⟨hwz1, hw0⟩
  · exact ⟨a50, a51⟩
  · exact ⟨a61, b26.symm⟩
  · exact ⟨b27.symm, a72⟩
  · exact ⟨b12, b13⟩
  · exact ⟨a03, a04⟩
  · exact ⟨a14, hw1.symm⟩

/-- frame of a vertex of trace size two: its full neighbours lie in three consecutive classes
`t, t+1, t+2`, and it misses the image vertex `p l` of one of them -/
lemma frame3 (tri : G.CliqueFree 3) (hp : IsHom3 G p)
    (hg : ∀ v, v ∉ D → FullG G W3 p v (g v)) (h4 : ¬ ∃ q, IsHom4 G q)
    {w : Fin 25} (htc : tcG G p w = 2) :
    ∃ t l : Fin 8, (∀ k : Fin 8, k ≠ 0 → k ≠ 1 → k ≠ 2 → cm G D g w (t + k) = 0) ∧
      (l = t ∨ l = t + 1 ∨ l = t + 2) ∧ ¬ G.Adj w (p l) ∧
      (∀ i, G.Adj w (p i) → (i = t ∨ i = t + 1 ∨ i = t + 2)) := by
  -- types of full neighbours avoid the trace
  have havoid : ∀ v, v ∉ D → G.Adj w v → ∀ l, W3 (g v) l → ¬ G.Adj w (p l) :=
    fun v hv hwv l hl hwl => tf tri hwv hwl ((hg v hv l).mpr hl)
  rcases C3_two (fun i => decide (G.Adj w (p i))) (by simpa using tr3_ind tri hp w)
    (by simpa [tcG] using htc) with ⟨s, hs⟩ | ⟨s, hs⟩
  · -- consecutive trace {s, s+1}
    have hs' : ∀ l, G.Adj w (p l) ↔ (l = s ∨ l = s + 1) := by
      intro l; have := hs l; simpa using this
    have hall : ∀ v, v ∉ D → G.Adj w v →
        (g v = s + 7 ∨ g v = s ∨ g v = s + 1 ∨ g v = s + 2) := by
      intro v hv hwv
      apply A3_C s (g v)
      intro l hl hcon
      exact havoid v hv hwv l hl ((hs' l).mpr hcon)
    by_cases hb : ∃ v, v ∉ D ∧ G.Adj w v ∧ g v = s + 7
    · -- backward: no full neighbour of type s+2
      obtain ⟨z1, hz1, hwz1, gz1⟩ := hb
      have hno : ∀ v, v ∉ D → G.Adj w v → g v ≠ s + 2 := by
        intro v hv hwv hgv
        apply h4
        have f1 := hg z1 hz1
        have f2 := hg v hv
        rw [gz1] at f1
        rw [hgv] at f2
        exact mk_hom4 hp s ((hs' s).mpr (Or.inl rfl)) ((hs' (s + 1)).mpr (Or.inr rfl)) f1 f2
          hwz1 hwv
      refine ⟨s + 7, s + 7, ?_, Or.inl rfl, ?_, ?_⟩
      · intro k k0 k1 k2
        apply cm_zero
        intro v hv hwv hgv
        rcases hall v hv hwv with h | h | h | h
        · rcases E3m s k (Or.inl (hgv.symm.trans h)) with h' | h' | h'
          · exact k0 h'
          · exact k1 h'
          · exact k2 h'
        · rcases E3m s k (Or.inr (Or.inl (hgv.symm.trans h))) with h' | h' | h'
          · exact k0 h'
          · exact k1 h'
          · exact k2 h'
        · rcases E3m s k (Or.inr (Or.inr (hgv.symm.trans h))) with h' | h' | h'
          · exact k0 h'
          · exact k1 h'
          · exact k2 h'
        · exact hno v hv hwv h
      · intro hcon
        exact (E3p s).2.2 ((hs' (s + 7)).mp hcon)
      · intro i hi
        exact E3c s i ((hs' i).mp hi)
    · -- forward: no full neighbour of type s+7
      refine ⟨s, s + 2, ?_, Or.inr (Or.inr rfl), ?_, ?_⟩
      · intro k k0 k1 k2
        apply cm_zero
        intro v hv hwv hgv
        rcases hall v hv hwv with h | h | h | h
        · exact hb ⟨v, hv, hwv, h⟩
        · rcases E3a s k (Or.inl (hgv.symm.trans h)) with h' | h' | h'
          · exact k0 h'
          · exact k1 h'
          · exact k2 h'
        · rcases E3a s k (Or.inr (Or.inl (hgv.symm.trans h))) with h' | h' | h'
          · exact k0 h'
          · exact k1 h'
          · exact k2 h'
        · rcases E3a s k (Or.inr (Or.inr (hgv.symm.trans h))) with h' | h' | h'
          · exact k0 h'
          · exact k1 h'
          · exact k2 h'
      · intro hcon
        exact (E3p s).2.1 ((hs' (s + 2)).mp hcon)
      · intro i hi
        exact E3o s i ((hs' i).mp hi)
  · -- gapped trace {s, s+2}
    have hs' : ∀ l, G.Adj w (p l) ↔ (l = s ∨ l = s + 2) := by
      intro l; have := hs l; simpa using this
    have hall : ∀ v, v ∉ D → G.Adj w v → (g v = s ∨ g v = s + 1 ∨ g v = s + 2) := by
      intro v hv hwv
      apply A3_G s (g v)
      intro l hl hcon
      exact havoid v hv hwv l hl ((hs' l).mpr hcon)
    refine ⟨s, s + 1, ?_, Or.inr (Or.inl rfl), ?_, ?_⟩
    · intro k k0 k1 k2
      apply cm_zero
      intro v hv hwv hgv
      rcases E3a s k (by rw [← hgv]; exact hall v hv hwv) with h' | h' | h'
      · exact k0 h'
      · exact k1 h'
      · exact k2 h'
    · intro hcon
      exact (E3p s).1 ((hs' (s + 1)).mp hcon)
    · intro i hi
      exact E3n s i ((hs' i).mp hi)

/-- in a maximal triangle-free graph the missed image vertex of a frame is supplied by a vertex
of `D` -/
lemma supplier3 (_tri : G.CliqueFree 3)
    (mtf : ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ z, G.Adj u z ∧ G.Adj v z)
    (hg : ∀ v, v ∉ D → FullG G W3 p v (g v)) (hpD : ∀ l, p l ∉ D)
    {w : Fin 25} (hw : w ∈ D) (t l : Fin 8)
    (fw : ∀ k : Fin 8, k ≠ 0 → k ≠ 1 → k ≠ 2 → cm G D g w (t + k) = 0)
    (hl : l = t ∨ l = t + 1 ∨ l = t + 2) (hwl : ¬ G.Adj w (p l)) :
    ∃ z, z ∈ D ∧ G.Adj w z ∧ G.Adj z (p l) := by
  have hne : w ≠ p l := fun h => hpD l (h ▸ hw)
  obtain ⟨z, hwz, hlz⟩ := mtf w (p l) hne hwl
  refine ⟨z, ?_, hwz, hlz.symm⟩
  by_contra hzD
  have hpos := cm_pos G D g hzD hwz
  have hgz : g z = t ∨ g z = t + 1 ∨ g z = t + 2 := by
    by_contra hcon
    obtain ⟨k, k0, k1, k2, hk⟩ := E3d t (g z) hcon
    have := fw k k0 k1 k2
    rw [hk] at this
    omega
  exact W3_win t (g z) l hgz hl ((hg z hzD l).mp hlz.symm)

end k3d

lemma mem1 {D : Finset (Fin 25)} (hD : D.card = 1) {a : Fin 25} (ha : a ∈ D) :
    ∀ v, v ∈ D → v = a := by
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hD
  intro v hv
  rw [hx, mem_singleton] at ha hv
  rw [ha, hv]

lemma mem2 {D : Finset (Fin 25)} (hD : D.card = 2) {a b : Fin 25} (ha : a ∈ D) (hb : b ∈ D)
    (hab : a ≠ b) : ∀ v, v ∈ D → v = a ∨ v = b := by
  have hsub : ({a, b} : Finset (Fin 25)) ⊆ D := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [card_pair hab, hD])
  intro v hv
  rw [← heq] at hv
  simpa using hv

lemma mem3 {D : Finset (Fin 25)} (hD3 : D.card ≤ 3) {a b c : Fin 25} (ha : a ∈ D) (hb : b ∈ D)
    (hc : c ∈ D) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    D.card = 3 ∧ ∀ v, v ∈ D → v = a ∨ v = b ∨ v = c := by
  have hsub : ({a, b, c} : Finset (Fin 25)) ⊆ D := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard : ({a, b, c} : Finset (Fin 25)).card = 3 := by
    rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc]
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; exact hD3)
  refine ⟨by rw [← heq, hcard], fun v hv => ?_⟩
  rw [← heq] at hv
  simpa using hv

section k3e
variable {G : SimpleGraph (Fin 25)} {p : Fin 8 → Fin 25} {D : Finset (Fin 25)} {g : Fin 25 → Fin 8}

lemma tc_pos3 (G : SimpleGraph (Fin 25)) (p : Fin 8 → Fin 25) {v : Fin 25} {l : Fin 8}
    (h : G.Adj v (p l)) : 1 ≤ tcG G p v := by
  simp only [tcG]
  have h1 : (if G.Adj v (p l) then 1 else 0) ≤ ∑ i, if G.Adj v (p i) then 1 else 0 :=
    Finset.single_le_sum (f := fun i => if G.Adj v (p i) then 1 else 0)
      (fun _ _ => Nat.zero_le _) (mem_univ l)
  simpa [h] using h1

lemma pD3 (tri : G.CliqueFree 3) (hp : IsHom3 G p)
    (hDdef : ∀ v, v ∈ D ↔ ¬ ∃ c, FullG G W3 p v c) (l : Fin 8) : p l ∉ D :=
  fun h => (hDdef _).mp h ⟨l, full3_p tri hp l⟩

lemma tcD3 (tri : G.CliqueFree 3) (hp : IsHom3 G p)
    (hDdef : ∀ v, v ∈ D ↔ ¬ ∃ c, FullG G W3 p v c) {v : Fin 25} (hv : v ∈ D) :
    tcG G p v ≤ 2 := by
  have h3 := tc3_le tri hp v
  by_contra h
  exact (hDdef v).mp hv (full3_of_tc tri hp (by omega))

lemma cardD3 (tri : G.CliqueFree 3) (hd : ∀ x, 9 ≤ G.degree x) (hp : IsHom3 G p)
    (hDdef : ∀ v, v ∈ D ↔ ¬ ∃ c, FullG G W3 p v c) : D.card ≤ 3 := by
  have hb := budget hd p 3 (tc3_le tri hp) D
  have hs : ∑ v ∈ D, tcG G p v ≤ D.card • 2 :=
    Finset.sum_le_card_nsmul _ _ _ (fun v hv => tcD3 tri hp hDdef hv)
  simp only [smul_eq_mul] at hs
  omega

lemma cardD_two (tri : G.CliqueFree 3) (hd : ∀ x, 9 ≤ G.degree x) (hp : IsHom3 G p)
    (hDdef : ∀ v, v ∈ D ↔ ¬ ∃ c, FullG G W3 p v c) {w z : Fin 25} (hw : w ∈ D) (hz : z ∈ D)
    (hwz : w ≠ z) (htw : tcG G p w = 2) (htz : tcG G p z = 1) : D.card = 2 := by
  have hb := budget hd p 3 (tc3_le tri hp) D
  have h1 := Finset.add_sum_erase D (tcG G p) hw
  have hz' : z ∈ D.erase w := mem_erase.mpr ⟨hwz.symm, hz⟩
  have h2 := Finset.add_sum_erase (D.erase w) (tcG G p) hz'
  have h3 : ∑ v ∈ (D.erase w).erase z, tcG G p v ≤ ((D.erase w).erase z).card • 2 :=
    Finset.sum_le_card_nsmul _ _ _
      (fun v hv => tcD3 tri hp hDdef (mem_of_mem_erase (mem_of_mem_erase hv)))
  have c1 := card_erase_of_mem hw
  have c2 := card_erase_of_mem hz'
  have hpos : 0 < (D.erase w).card := Finset.card_pos.mpr ⟨z, hz'⟩
  simp only [smul_eq_mul] at h3
  omega

lemma cardD_one (tri : G.CliqueFree 3) (hd : ∀ x, 9 ≤ G.degree x) (hp : IsHom3 G p)
    (h1 : ∀ v, v ∈ D → tcG G p v ≤ 1) : D.card ≤ 1 := by
  have hb := budget hd p 3 (tc3_le tri hp) D
  have hs : ∑ v ∈ D, tcG G p v ≤ D.card • 1 :=
    Finset.sum_le_card_nsmul _ _ _ (fun v hv => h1 v hv)
  simp only [smul_eq_mul] at hs
  omega

set_option maxHeartbeats 1600000 in
/-- no vertex has trace size exactly two -/
lemma no_two (tri : G.CliqueFree 3) (hd : ∀ x, 9 ≤ G.degree x)
    (mtf : ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ z, G.Adj u z ∧ G.Adj v z)
    (hp : IsHom3 G p) (h4 : ¬ ∃ q, IsHom4 G q)
    (hDdef : ∀ v, v ∈ D ↔ ¬ ∃ c, FullG G W3 p v c)
    (hg : ∀ v, v ∉ D → FullG G W3 p v (g v)) {w : Fin 25} (hw : w ∈ D)
    (htc : tcG G p w = 2) : False := by
  have hpD := fun l => pD3 tri hp hDdef l
  have hD3 := cardD3 tri hd hp hDdef
  obtain ⟨t, l, fw, hl, hwl, hwin⟩ := frame3 (D := D) (g := g) tri hp hg h4 htc
  obtain ⟨z, hz, hwz, hzl⟩ := supplier3 tri mtf hg hpD hw t l fw hl hwl
  have hz1 : 1 ≤ tcG G p z := tc_pos3 G p hzl
  have hz2 := tcD3 tri hp hDdef hz
  have hwz_ne : w ≠ z := G.ne_of_adj hwz
  rcases Nat.lt_or_ge (tcG G p z) 2 with hlt | hge
  · -- the supplier has trace size one
    have htz : tcG G p z = 1 := by omega
    obtain ⟨s', hs'⟩ := C3_one (fun i => decide (G.Adj z (p i))) (by simpa [tcG] using htz)
    have hzs : ∀ i, G.Adj z (p i) ↔ i = s' := by
      intro i; have := hs' i; simpa using this
    have hsl : s' = l := ((hzs l).mp hzl).symm
    have hD2 : D.card = 2 := cardD_two tri hd hp hDdef hw hz hwz_ne htc htz
    have hmem := mem2 hD2 hw hz hwz_ne
    apply pairS tri hd hg hD2 hw hz hwz t l hl ?_ fw ?_
    · intro k k0 k1 k2
      rw [card_eq_zero]
      ext v
      simp only [mem_filter, notMem_empty, iff_false]
      rintro ⟨hv, hvk⟩
      rcases hmem v hv with rfl | rfl
      · rcases E3a t k (hwin _ hvk) with h | h | h
        · exact k0 h
        · exact k1 h
        · exact k2 h
      · have e : t + k = l := by rw [← hsl]; exact (hzs _).mp hvk
        rcases E3a t k (by rw [e]; exact hl) with h | h | h
        · exact k0 h
        · exact k1 h
        · exact k2 h
    · intro k hk
      apply cm_zero
      intro v hv hzv hgv
      have hW : W3 (g v) l := by rw [hgv]; exact E3g l k hk
      exact tf tri hzv hzl ((hg v hv l).mpr hW)
  · -- the supplier has trace size two
    have htz : tcG G p z = 2 := by omega
    obtain ⟨t', l', fz, hl', hzl', hzwin⟩ := frame3 (D := D) (g := g) tri hp hg h4 htz
    obtain ⟨z', hz', hzz', hz'l'⟩ := supplier3 tri mtf hg hpD hz t' l' fz hl' hzl'
    have hlz : l = t' ∨ l = t' + 1 ∨ l = t' + 2 := hzwin l hzl
    have hzz'_ne : z ≠ z' := G.ne_of_adj hzz'
    rcases W3_ov t t' l hl hlz with h | h | h | h | h
    · exact clash3 tri hd hp hg hpD hD3 hwz t fw (h ▸ fz)
    · subst h
      apply shift1 tri hd hp hg hpD hD3 hw hz hwz t fw
      intro k k1 k2 k3
      obtain ⟨k', a, b, c, e⟩ := E3k t k k1 k2 k3
      rw [← e]
      exact fz k' a b c
    · subst h
      have hlt : l = t + 2 := E3f t l hl hlz
      have hz'w : w ≠ z' := by
        intro h
        rw [← h] at hz'l'
        have e : l' = t + 2 := E3f t l' (hwin l' hz'l') hl'
        rw [e, ← hlt] at hzl'
        exact hzl' hzl
      obtain ⟨hD3', hmem⟩ := mem3 hD3 hw hz hz' hwz_ne hzz'_ne hz'w
      have hc : (D.filter (fun v => G.Adj v (p (t + 2)))).card ≤ 1 := by
        have hsub : D.filter (fun v => G.Adj v (p (t + 2))) ⊆ {z} := by
          intro v hv
          rw [mem_filter] at hv
          rw [mem_singleton]
          rcases hmem v hv.1 with rfl | rfl | rfl
          · exact absurd (hlt ▸ hv.2) hwl
          · rfl
          · exact (tf tri hzz' (hlt ▸ hzl) hv.2).elim
        exact (card_le_card hsub).trans (by simp)
      apply shift2 tri hd hg hD3' hwz t fw ?_ hc
      intro k k2 k3 k4
      obtain ⟨k', a, b, c, e⟩ := E3l t k k2 k3 k4
      rw [← e]
      exact fz k' a b c
    · subst h
      apply shift1 tri hd hp hg hpD hD3 hz hw hwz.symm t' fz
      intro k k1 k2 k3
      obtain ⟨k', a, b, c, e⟩ := E3k t' k k1 k2 k3
      rw [← e]
      exact fw k' a b c
    · subst h
      have hlt : l = t' + 2 := E3f t' l hlz hl
      have hz'w : w ≠ z' := by
        intro h
        rw [← h] at hz'l'
        have e : l' = t' + 2 := E3f t' l' hl' (hwin l' hz'l')
        rw [e, ← hlt] at hzl'
        exact hzl' hzl
      obtain ⟨hD3', hmem⟩ := mem3 hD3 hw hz hz' hwz_ne hzz'_ne hz'w
      have hc : (D.filter (fun v => G.Adj v (p (t' + 2)))).card ≤ 1 := by
        have hsub : D.filter (fun v => G.Adj v (p (t' + 2))) ⊆ {z} := by
          intro v hv
          rw [mem_filter] at hv
          rw [mem_singleton]
          rcases hmem v hv.1 with rfl | rfl | rfl
          · exact absurd (hlt ▸ hv.2) hwl
          · rfl
          · exact (tf tri hzz' (hlt ▸ hzl) hv.2).elim
        exact (card_le_card hsub).trans (by simp)
      apply shift2 tri hd hg hD3' hwz.symm t' fz ?_ hc
      intro k k2 k3 k4
      obtain ⟨k', a, b, c, e⟩ := E3l t' k k2 k3 k4
      rw [← e]
      exact fw k' a b c

/-- the only non-full vertex cannot have trace size one -/
lemma no_one (tri : G.CliqueFree 3) (hd : ∀ x, 9 ≤ G.degree x)
    (mtf : ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ z, G.Adj u z ∧ G.Adj v z)
    (hpD : ∀ l, p l ∉ D)
    (hg : ∀ v, v ∉ D → FullG G W3 p v (g v)) {w : Fin 25} (hw : w ∈ D) (hD1 : D.card = 1)
    (htc : tcG G p w = 1) : False := by
  obtain ⟨s, hs⟩ := C3_one (fun i => decide (G.Adj w (p i))) (by simpa [tcG] using htc)
  have hws : ∀ i, G.Adj w (p i) ↔ i = s := by
    intro i; have := hs i; simpa using this
  have hmem := mem1 hD1 hw
  have hall : ∀ v, v ∉ D → G.Adj w v →
      (g v = s + 6 ∨ g v = s + 7 ∨ g v = s ∨ g v = s + 1 ∨ g v = s + 2) := by
    intro v hv hwv
    apply A3_S s (g v)
    intro l hl hcon
    exact tf tri hwv ((hws l).mpr hcon) ((hg v hv l).mpr hl)
  have hnD : ∀ z, G.Adj w z → z ∉ D := by
    intro z hwz hz
    exact G.ne_of_adj hwz (hmem z hz).symm
  have hne : ∀ l, w ≠ p l := fun l h => hpD l (h ▸ hw)
  obtain ⟨z1, hwz1, hz1p⟩ := mtf w (p (s + 1)) (hne _)
    (fun h => E3q s 1 (by decide) ((hws _).mp h))
  obtain ⟨z2, hwz2, hz2p⟩ := mtf w (p (s + 7)) (hne _)
    (fun h => E3q s 7 (by decide) ((hws _).mp h))
  have hz1 := hnD z1 hwz1
  have hz2 := hnD z2 hwz2
  have g1 : g z1 = s + 6 := E3h s (g z1) (hall z1 hz1 hwz1) ((hg z1 hz1 _).mp hz1p.symm)
  have g2 : g z2 = s + 2 := E3i s (g z2) (hall z2 hz2 hwz2) ((hg z2 hz2 _).mp hz2p.symm)
  apply single1 tri hd hg hD1 hw s ((card_filter_le _ _).trans hD1.le) ?_ ?_ hz1 hwz1 g1 hz2
    hwz2 g2
  · intro k k0
    rw [card_eq_zero]
    ext v
    simp only [mem_filter, notMem_empty, iff_false]
    rintro ⟨hv, hvk⟩
    rw [hmem v hv] at hvk
    exact E3q s k k0 ((hws _).mp hvk)
  · intro k hk
    apply cm_zero
    intro v hv hwv hgv
    exact E3j s k hk (hgv ▸ hall v hv hwv)

/-- the only non-full vertex cannot have empty trace -/
lemma no_zero (tri : G.CliqueFree 3) (hd : ∀ x, 9 ≤ G.degree x)
    (mtf : ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ z, G.Adj u z ∧ G.Adj v z)
    (hpD : ∀ l, p l ∉ D)
    (hg : ∀ v, v ∉ D → FullG G W3 p v (g v)) {w : Fin 25} (hw : w ∈ D) (hD1 : D.card = 1)
    (htc : tcG G p w = 0) : False := by
  have h0 := C3_zero (fun i => decide (G.Adj w (p i))) (by simpa [tcG] using htc)
  have hw0 : ∀ i, ¬ G.Adj w (p i) := by
    intro i; have := h0 i; simpa using this
  have hmem := mem1 hD1 hw
  apply zero1 tri hd hg hD1 hw
  · intro j
    rw [card_eq_zero]
    ext v
    simp only [mem_filter, notMem_empty, iff_false]
    rintro ⟨hv, hvj⟩
    rw [hmem v hv] at hvj
    exact hw0 j hvj
  · intro j
    obtain ⟨z, hwz, hzp⟩ := mtf w (p j) (fun h => hpD j (h ▸ hw)) (hw0 j)
    have hz : z ∉ D := fun hz => G.ne_of_adj hwz (hmem z hz).symm
    have hpos := cm_pos G D g hz hwz
    rcases E3r j (g z) ((hg z hz j).mp hzp.symm) with h | h | h <;> rw [h] at hpos <;> omega

/-- the eight-vertex case for maximal triangle-free graphs -/
lemma T3m (G : SimpleGraph (Fin 25)) (tri : G.CliqueFree 3) (hd : ∀ x, 9 ≤ G.degree x)
    (mtf : ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ z, G.Adj u z ∧ G.Adj v z)
    (p : Fin 8 → Fin 25) (hp : IsHom3 G p) (h4 : ¬ ∃ q, IsHom4 G q) :
    ∃ f : Fin 25 → Fin 8, ∀ u v, G.Adj u v →
      (f v = f u + 3 ∨ f v = f u + 4 ∨ f v = f u + 5) := by
  obtain ⟨D, hDdef⟩ : ∃ D : Finset (Fin 25), ∀ v, v ∈ D ↔ ¬ ∃ c, FullG G W3 p v c :=
    ⟨univ.filter (fun v => ¬ ∃ c, FullG G W3 p v c), by simp⟩
  let g : Fin 25 → Fin 8 := fun v =>
    if h : ∃ c, FullG G W3 p v c then h.choose else 0
  have hg : ∀ v, v ∉ D → FullG G W3 p v (g v) := by
    intro v hv
    have h : ∃ c, FullG G W3 p v c := by
      by_contra hc
      exact hv ((hDdef v).mpr hc)
    simpa [g, h] using h.choose_spec
  by_cases hDe : D = ∅
  · refine ⟨g, fun u v huv => ?_⟩
    have hu : u ∉ D := by rw [hDe]; simp
    have hv : v ∉ D := by rw [hDe]; simp
    exact full_edgeG tri W3_5 (hg u hu) (hg v hv) huv
  · exfalso
    have hpD := fun l => pD3 tri hp hDdef l
    have h1 : ∀ v, v ∈ D → tcG G p v ≤ 1 := by
      intro v hv
      have h2 := tcD3 tri hp hDdef hv
      by_contra hcon
      exact no_two tri hd mtf hp h4 hDdef hg hv (by omega)
    have hD1 := cardD_one tri hd hp h1
    obtain ⟨w, hw⟩ := Finset.nonempty_iff_ne_empty.mpr hDe
    have hD1' : D.card = 1 := by
      have : 0 < D.card := Finset.card_pos.mpr ⟨w, hw⟩
      omega
    have hw1 := h1 w hw
    rcases Nat.lt_or_ge (tcG G p w) 1 with hlt | hge
    · exact no_zero tri hd mtf hpD hg hw hD1' (by omega)
    · exact no_one tri hd mtf hpD hg hw hD1' (by omega)

end k3e

lemma hom2_adj {G : SimpleGraph (Fin 25)} {p : Fin 5 → Fin 25} (hp : IsHom2 G p) :
    ∀ i j, W2 i j → G.Adj (p i) (p j) := by
  intro i j h
  rcases h with rfl | rfl
  · exact hp i
  · have h := (hp (i + 3)).symm
    have e : i + 3 + 2 = i := by
      have h0 : (3 : Fin 5) + 2 = 0 := by decide
      rw [add_assoc, h0, add_zero]
    rwa [e] at h

lemma tr2_ind {G : SimpleGraph (Fin 25)} (tri : G.CliqueFree 3) {p : Fin 5 → Fin 25}
    (hp : IsHom2 G p) (v : Fin 25) :
    ∀ i j, G.Adj v (p i) → G.Adj v (p j) → ¬ W2 i j :=
  fun i j hi hj hW => tf tri hi hj (hom2_adj hp i j hW)

lemma tc2_le {G : SimpleGraph (Fin 25)} (tri : G.CliqueFree 3) {p : Fin 5 → Fin 25}
    (hp : IsHom2 G p) (v : Fin 25) : tcG G p v ≤ 2 := by
  have h := C2_le (fun i => decide (G.Adj v (p i)))
    (by simpa using tr2_ind tri hp v)
  simpa [tcG] using h

lemma full2_of_tc {G : SimpleGraph (Fin 25)} (tri : G.CliqueFree 3) {p : Fin 5 → Fin 25}
    (hp : IsHom2 G p) {v : Fin 25} (h : tcG G p v = 2) : ∃ c, FullG G W2 p v c := by
  obtain ⟨c, hc⟩ := C2_full (fun i => decide (G.Adj v (p i)))
    (by simpa using tr2_ind tri hp v) (by simpa [tcG] using h)
  refine ⟨c, fun j => ?_⟩
  have := hc j
  simpa using this

lemma full2_p {G : SimpleGraph (Fin 25)} (tri : G.CliqueFree 3) {p : Fin 5 → Fin 25}
    (hp : IsHom2 G p) (l : Fin 5) : FullG G W2 p (p l) l := by
  intro j
  constructor
  · intro h
    by_contra hW
    obtain ⟨m, h1, h2⟩ := W2_5 l j hW
    exact tf tri h (hom2_adj hp l m h1) (hom2_adj hp j m h2)
  · exact hom2_adj hp l j

lemma sumW2 (X : Fin 5 → ℕ) (c : Fin 5) :
    (∑ j, if W2 c j then X j else 0) = X (c + 2) + X (c + 3) := by
  have e : (univ.filter (fun j => W2 c j)) = {c + 2, c + 3} := by
    ext j; simp [W2]
  rw [← Finset.sum_filter, e]
  rw [sum_insert (by simp), sum_singleton]

lemma sumF5 (f : Fin 5 → ℕ) (s : Fin 5) :
    ∑ j, f j = f s + f (s + 1) + f (s + 2) + f (s + 3) + f (s + 4) := by
  have h : ∑ j, f j = ∑ k, f (s + k) := (Equiv.sum_comp (Equiv.addLeft s) f).symm
  rw [h, Fin.sum_univ_five]
  simp

lemma full2_unique {G : SimpleGraph (Fin 25)} {p : Fin 5 → Fin 25} {v : Fin 25} {c c' : Fin 5}
    (h : FullG G W2 p v c) (h' : FullG G W2 p v c') : c = c' :=
  E2u c c' (fun l => (h l).symm.trans (h' l))

lemma tc_pos2 (G : SimpleGraph (Fin 25)) (p : Fin 5 → Fin 25) {v : Fin 25} {l : Fin 5}
    (h : G.Adj v (p l)) : 1 ≤ tcG G p v := by
  simp only [tcG]
  have h1 : (if G.Adj v (p l) then 1 else 0) ≤ ∑ i, if G.Adj v (p i) then 1 else 0 :=
    Finset.single_le_sum (f := fun i => if G.Adj v (p i) then 1 else 0)
      (fun _ _ => Nat.zero_le _) (mem_univ l)
  simpa [h] using h1

lemma cm_ex5 (G : SimpleGraph (Fin 25)) (D : Finset (Fin 25)) (g : Fin 25 → Fin 5)
    (u : Fin 25) (j : Fin 5) (h : 1 ≤ cm G D g u j) : ∃ v, v ∉ D ∧ g v = j ∧ G.Adj u v := by
  simp only [cm] at h
  obtain ⟨v, hv⟩ := Finset.card_pos.mp h
  rw [mem_filter, mem_sdiff] at hv
  exact ⟨v, hv.1.2, hv.2.2, hv.2.1⟩

section k2
variable {G : SimpleGraph (Fin 25)} {p : Fin 5 → Fin 25} {D : Finset (Fin 25)} {g : Fin 25 → Fin 5}

lemma win2 (hg : ∀ v, v ∉ D → FullG G W2 p v (g v)) (i : Fin 5) :
    G.degree (p i) = (D.filter (fun v => G.Adj v (p i))).card +
      (cX D g (i + 2) + cX D g (i + 3)) := by
  rw [deg_p G W2 W2_symm p D g hg i, sumW2]

lemma win2k (hg : ∀ v, v ∉ D → FullG G W2 p v (g v)) (t k : Fin 5) :
    G.degree (p (t + k)) = (D.filter (fun v => G.Adj v (p (t + k)))).card +
      (cX D g (t + (k + 2)) + cX D g (t + (k + 3))) := by
  rw [win2 hg (t + k), add_assoc t k 2, add_assoc t k 3]

lemma tot2 (D : Finset (Fin 25)) (g : Fin 25 → Fin 5) (t : Fin 5) :
    cX D g t + cX D g (t + 1) + cX D g (t + 2) + cX D g (t + 3) + cX D g (t + 4) + D.card =
      25 := by
  rw [← sumF5 (cX D g) t]
  exact cX_sum D g

lemma degu2 (G : SimpleGraph (Fin 25)) (D : Finset (Fin 25)) (g : Fin 25 → Fin 5)
    (u : Fin 25) (t : Fin 5) :
    G.degree u = (D.filter (fun v => G.Adj u v)).card +
      (cm G D g u t + cm G D g u (t + 1) + cm G D g u (t + 2) + cm G D g u (t + 3) +
        cm G D g u (t + 4)) := by
  rw [← sumF5 (cm G D g u) t]
  exact deg_u G D g u

lemma degf2 (tri : G.CliqueFree 3) (hg : ∀ v, v ∉ D → FullG G W2 p v (g v))
    {w z : Fin 25} (hz : z ∉ D) (hwz : G.Adj w z) :
    G.degree z ≤ (D.filter (fun v => G.Adj z v)).card +
      (cn G D g w (g z + 2) + cn G D g w (g z + 3)) := by
  have h := deg_full tri W2 W2_5 p D g hg hz hwz
  rwa [sumW2] at h

lemma pD2 (tri : G.CliqueFree 3) (hp : IsHom2 G p)
    (hDdef : ∀ v, v ∈ D ↔ ¬ ∃ c, FullG G W2 p v c) (l : Fin 5) : p l ∉ D :=
  fun h => (hDdef _).mp h ⟨l, full2_p tri hp l⟩

lemma tcD2 (tri : G.CliqueFree 3) (hp : IsHom2 G p)
    (hDdef : ∀ v, v ∈ D ↔ ¬ ∃ c, FullG G W2 p v c) {v : Fin 25} (hv : v ∈ D) :
    tcG G p v ≤ 1 := by
  have h3 := tc2_le tri hp v
  by_contra h
  exact (hDdef v).mp hv (full2_of_tc tri hp (by omega))

lemma cardD5 (tri : G.CliqueFree 3) (hd : ∀ x, 9 ≤ G.degree x) (hp : IsHom2 G p)
    (hDdef : ∀ v, v ∈ D ↔ ¬ ∃ c, FullG G W2 p v c) : D.card ≤ 5 := by
  have hb := budget hd p 2 (tc2_le tri hp) D
  have hs : ∑ v ∈ D, tcG G p v ≤ D.card • 1 :=
    Finset.sum_le_card_nsmul _ _ _ (fun v hv => tcD2 tri hp hDdef hv)
  simp only [smul_eq_mul] at hs
  omega

/-- upper bound for the degree sum of the image vertices -/
lemma sum_up2 (tri : G.CliqueFree 3) (hp : IsHom2 G p)
    (hDdef : ∀ v, v ∈ D ↔ ¬ ∃ c, FullG G W2 p v c) (t : Fin 5) :
    G.degree (p t) + G.degree (p (t + 1)) + G.degree (p (t + 2)) + G.degree (p (t + 3)) +
      G.degree (p (t + 4)) + D.card ≤ 50 := by
  rw [← sumF5 (fun i => G.degree (p i)) t, ← sum_tcG]
  have h1 : ∑ v, tcG G p v = ∑ v ∈ D, tcG G p v + ∑ v ∈ univ \ D, tcG G p v := by
    rw [← Finset.sum_union (disjoint_sdiff)]
    congr 1
    ext v; simp
  have h2 : ∑ v ∈ D, tcG G p v ≤ D.card • 1 :=
    Finset.sum_le_card_nsmul _ _ _ (fun v hv => tcD2 tri hp hDdef hv)
  have h3 : ∑ v ∈ univ \ D, tcG G p v ≤ (univ \ D).card • 2 :=
    Finset.sum_le_card_nsmul _ _ _ (fun v _ => tc2_le tri hp v)
  have h4 : (univ \ D).card + D.card = 25 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    have := card_le_univ D
    rw [Fintype.card_fin] at this
    omega
  simp only [smul_eq_mul] at h2 h3
  omega

/-- two adjacent vertices of `D` whose full neighbours lie in the same two classes -/
lemma clash2 (tri : G.CliqueFree 3) (hd : ∀ x, 9 ≤ G.degree x) (hp : IsHom2 G p)
    (hDdef : ∀ v, v ∈ D ↔ ¬ ∃ c, FullG G W2 p v c)
    (hg : ∀ v, v ∉ D → FullG G W2 p v (g v))
    {w z : Fin 25} (hwz : G.Adj w z) (t : Fin 5)
    (fw : ∀ k : Fin 5, k ≠ 0 → k ≠ 1 → cm G D g w (t + k) = 0)
    (fz : ∀ k : Fin 5, k ≠ 0 → k ≠ 1 → cm G D g z (t + k) = 0) : False := by
  have dw := degu2 G D g w t
  have dz := degu2 G D g z t
  have hw9 := hd w
  have hz9 := hd z
  have w2 := fw 2 (by decide) (by decide)
  have w3 := fw 3 (by decide) (by decide)
  have w4 := fw 4 (by decide) (by decide)
  have z2 := fz 2 (by decide) (by decide)
  have z3 := fz 3 (by decide) (by decide)
  have z4 := fz 4 (by decide) (by decide)
  have j0 := cm_disj tri D g hwz t
  have j1 := cm_disj tri D g hwz (t + 1)
  have hdd := dD_disj tri D hwz
  have hwin := win2k hg t 3
  simp only [Fin.reduceAdd, add_zero] at hwin
  have hsum := sum_up2 tri hp hDdef t
  have d0 := hd (p t)
  have d1 := hd (p (t + 1))
  have d2 := hd (p (t + 2))
  have d4 := hd (p (t + 4))
  omega

/-- five vertices in cyclic position whose full neighbours lie in consecutive pairs of classes -/
lemma cycle5 (tri : G.CliqueFree 3) (hd : ∀ x, 9 ≤ G.degree x) (hD5 : D.card ≤ 5)
    {w0 w1 w2 w3 w4 : Fin 25} (s : Fin 5)
    (h01 : G.Adj w0 w1) (h12 : G.Adj w1 w2) (h23 : G.Adj w2 w3) (h34 : G.Adj w3 w4)
    (h40 : G.Adj w4 w0)
    (f0 : ∀ k : Fin 5, k ≠ 0 → k ≠ 1 → cm G D g w0 (s + k) = 0)
    (f1 : ∀ k : Fin 5, k ≠ 1 → k ≠ 2 → cm G D g w1 (s + k) = 0)
    (f2 : ∀ k : Fin 5, k ≠ 2 → k ≠ 3 → cm G D g w2 (s + k) = 0)
    (f3 : ∀ k : Fin 5, k ≠ 3 → k ≠ 4 → cm G D g w3 (s + k) = 0)
    (f4 : ∀ k : Fin 5, k ≠ 4 → k ≠ 0 → cm G D g w4 (s + k) = 0) : False := by
  have d0 := degu2 G D g w0 s
  have d1 := degu2 G D g w1 s
  have d2 := degu2 G D g w2 s
  have d3 := degu2 G D g w3 s
  have d4 := degu2 G D g w4 s
  have n0 := hd w0
  have n1 := hd w1
  have n2 := hd w2
  have n3 := hd w3
  have n4 := hd w4
  have a2 := f0 2 (by decide) (by decide)
  have a3 := f0 3 (by decide) (by decide)
  have a4 := f0 4 (by decide) (by decide)
  have b0 := f1 0 (by decide) (by decide)
  have b3 := f1 3 (by decide) (by decide)
  have b4 := f1 4 (by decide) (by decide)
  have c0 := f2 0 (by decide) (by decide)
  have c1 := f2 1 (by decide) (by decide)
  have c4 := f2 4 (by decide) (by decide)
  have e0 := f3 0 (by decide) (by decide)
  have e1 := f3 1 (by decide) (by decide)
  have e2 := f3 2 (by decide) (by decide)
  have g1 := f4 1 (by decide) (by decide)
  have g2 := f4 2 (by decide) (by decide)
  have g3 := f4 3 (by decide) (by decide)
  simp only [add_zero] at b0 c0 e0
  have j1 := cm_disj tri D g h01 (s + 1)
  have j2 := cm_disj tri D g h12 (s + 2)
  have j3 := cm_disj tri D g h23 (s + 3)
  have j4 := cm_disj tri D g h34 (s + 4)
  have j0 := cm_disj tri D g h40 s
  have q01 := dD_disj tri D h01
  have q12 := dD_disj tri D h12
  have q23 := dD_disj tri D h23
  have q34 := dD_disj tri D h34
  have q40 := dD_disj tri D h40
  have htot := tot2 D g s
  omega

end k2

lemma mem5 {D : Finset (Fin 25)} (hD5 : D.card ≤ 5) {a b c d e : Fin 25} (ha : a ∈ D)
    (hb : b ∈ D) (hc : c ∈ D) (hd : d ∈ D) (he : e ∈ D) (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hae : a ≠ e) (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d)
    (hce : c ≠ e) (hde : d ≠ e) : ∀ v, v ∈ D → v = a ∨ v = b ∨ v = c ∨ v = d ∨ v = e := by
  have hsub : ({a, b, c, d, e} : Finset (Fin 25)) ⊆ D := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hcard : ({a, b, c, d, e} : Finset (Fin 25)).card = 5 := by
    rw [card_insert_of_notMem (by simp [hab, hac, had, hae]),
      card_insert_of_notMem (by simp [hbc, hbd, hbe]),
      card_insert_of_notMem (by simp [hcd, hce]), card_pair hde]
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; exact hD5)
  intro v hv
  rw [← heq] at hv
  simpa using hv

/-- forward frame: `w` is adjacent to `p s` only, and its full neighbours have types `s`, `s+1` -/
def Fwd (G : SimpleGraph (Fin 25)) (p : Fin 5 → Fin 25) (D : Finset (Fin 25))
    (g : Fin 25 → Fin 5) (w : Fin 25) (s : Fin 5) : Prop :=
  w ∈ D ∧ G.Adj w (p s) ∧ ¬ G.Adj w (p (s + 1)) ∧ (∀ i, G.Adj w (p i) → i = s) ∧
    ∀ k : Fin 5, k ≠ 0 → k ≠ 1 → cm G D g w (s + k) = 0

/-- backward frame: `w` is adjacent to `p s` only, and its full neighbours have types `s+4`, `s` -/
def Bwd (G : SimpleGraph (Fin 25)) (p : Fin 5 → Fin 25) (D : Finset (Fin 25))
    (g : Fin 25 → Fin 5) (w : Fin 25) (s : Fin 5) : Prop :=
  w ∈ D ∧ G.Adj w (p s) ∧ ¬ G.Adj w (p (s + 4)) ∧ (∀ i, G.Adj w (p i) → i = s) ∧
    ∀ k : Fin 5, k ≠ 0 → k ≠ 1 → cm G D g w (s + 4 + k) = 0

section k2b
variable {G : SimpleGraph (Fin 25)} {p : Fin 5 → Fin 25} {D : Finset (Fin 25)} {g : Fin 25 → Fin 5}

/-- a vertex adjacent to `p s` and to full vertices of types `s+4` and `s+1` yields a homomorphic
image of the eight-vertex circulant -/
lemma mk_hom3 (hp : IsHom2 G p) {w a c : Fin 25} (s : Fin 5) (hw : G.Adj w (p s))
    (ha : FullG G W2 p a (s + 4)) (hc : FullG G W2 p c (s + 1))
    (hwa : G.Adj w a) (hwc : G.Adj w c) : ∃ q, IsHom3 G q := by
  have A : ∀ x y : Fin 5, W2 x y → G.Adj (p (s + x)) (p (s + y)) :=
    fun x y h => hom2_adj hp _ _ (W2_shift s x y h)
  have Ba : ∀ y : Fin 5, W2 4 y → G.Adj a (p (s + y)) :=
    fun y h => (ha (s + y)).mpr (W2_shift s 4 y h)
  have Bc : ∀ y : Fin 5, W2 1 y → G.Adj c (p (s + y)) :=
    fun y h => (hc (s + y)).mpr (W2_shift s 1 y h)
  have a02 := A 0 2 (by decide)
  have a13 := A 1 3 (by decide)
  have a14 := A 1 4 (by decide)
  have a24 := A 2 4 (by decide)
  have a30 := A 3 0 (by decide)
  have a41 := A 4 1 (by decide)
  have b1 := Ba 1 (by decide)
  have b2 := Ba 2 (by decide)
  have c3 := Bc 3 (by decide)
  have c4 := Bc 4 (by decide)
  simp only [add_zero] at a02 a30
  refine ⟨![p s, c, p (s + 1), p (s + 2), w, p (s + 3), p (s + 4), a], ?_⟩
  intro i
  fin_cases i
  · exact ⟨a02, hw.symm⟩
  · exact ⟨hwc.symm, c3⟩
  · exact ⟨a13, a14⟩
  · exact ⟨a24, b2.symm⟩
  · exact ⟨hwa, hw⟩
  · exact ⟨a30, c3.symm⟩
  · exact ⟨c4.symm, a41⟩
  · exact ⟨b1, b2⟩

/-- a vertex of trace size one is forward or backward -/
lemma frame2 (tri : G.CliqueFree 3) (hp : IsHom2 G p)
    (hg : ∀ v, v ∉ D → FullG G W2 p v (g v)) (h3 : ¬ ∃ q, IsHom3 G q)
    {w : Fin 25} (hw : w ∈ D) (htc : tcG G p w = 1) :
    ∃ s, Fwd G p D g w s ∨ Bwd G p D g w s := by
  obtain ⟨s, hs⟩ := C2_one (fun i => decide (G.Adj w (p i))) (by simpa [tcG] using htc)
  have hws : ∀ i, G.Adj w (p i) ↔ i = s := by
    intro i; have := hs i; simpa using this
  have hall : ∀ v, v ∉ D → G.Adj w v → (g v = s + 4 ∨ g v = s ∨ g v = s + 1) := by
    intro v hv hwv
    apply A2_S s (g v)
    intro l hl hcon
    exact tf tri hwv ((hws l).mpr hcon) ((hg v hv l).mpr hl)
  refine ⟨s, ?_⟩
  by_cases hb : ∃ v, v ∉ D ∧ G.Adj w v ∧ g v = s + 4
  · right
    obtain ⟨z1, hz1, hwz1, gz1⟩ := hb
    have hno : ∀ v, v ∉ D → G.Adj w v → g v ≠ s + 1 := by
      intro v hv hwv hgv
      apply h3
      have f1 := hg z1 hz1
      have f2 := hg v hv
      rw [gz1] at f1
      rw [hgv] at f2
      exact mk_hom3 hp s ((hws s).mpr rfl) f1 f2 hwz1 hwv
    refine ⟨hw, (hws s).mpr rfl, fun h => (E2p s).2 ((hws _).mp h), fun i hi => (hws i).mp hi, ?_⟩
    intro k k0 k1
    apply cm_zero
    intro v hv hwv hgv
    rcases hall v hv hwv with h | h | h
    · rcases E2m s k (Or.inl (hgv.symm.trans h)) with h' | h'
      · exact k0 h'
      · exact k1 h'
    · rcases E2m s k (Or.inr (hgv.symm.trans h)) with h' | h'
      · exact k0 h'
      · exact k1 h'
    · exact hno v hv hwv h
  · left
    refine ⟨hw, (hws s).mpr rfl, fun h => (E2p s).1 ((hws _).mp h), fun i hi => (hws i).mp hi, ?_⟩
    intro k k0 k1
    apply cm_zero
    intro v hv hwv hgv
    rcases hall v hv hwv with h | h | h
    · exact hb ⟨v, hv, hwv, h⟩
    · rcases E2a s k (Or.inl (hgv.symm.trans h)) with h' | h'
      · exact k0 h'
      · exact k1 h'
    · rcases E2a s k (Or.inr (hgv.symm.trans h)) with h' | h'
      · exact k0 h'
      · exact k1 h'

/-- one step of the forward chain -/
lemma fwd_step (tri : G.CliqueFree 3) (hd : ∀ x, 9 ≤ G.degree x)
    (mtf : ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ z, G.Adj u z ∧ G.Adj v z)
    (hp : IsHom2 G p) (h3 : ¬ ∃ q, IsHom3 G q)
    (hDdef : ∀ v, v ∈ D ↔ ¬ ∃ c, FullG G W2 p v c)
    (hg : ∀ v, v ∉ D → FullG G W2 p v (g v)) {w : Fin 25} {s : Fin 5}
    (hf : Fwd G p D g w s) : ∃ z, Fwd G p D g z (s + 1) ∧ G.Adj w z := by
  obtain ⟨hw, hws, hwn, hwt, fw⟩ := hf
  have hpD := fun l => pD2 tri hp hDdef l
  have hne : w ≠ p (s + 1) := fun h => hpD (s + 1) (h ▸ hw)
  obtain ⟨z, hwz, hpz⟩ := mtf w (p (s + 1)) hne hwn
  have hzD : z ∈ D := by
    by_contra hzD
    have hpos := cm_pos G D g hzD hwz
    have hgz : g z = s ∨ g z = s + 1 := by
      by_contra hcon
      obtain ⟨k, k0, k1, hk⟩ := E2d s (g z) hcon
      have := fw k k0 k1
      rw [hk] at this
      omega
    exact W2_win s (g z) (s + 1) hgz (Or.inr rfl) ((hg z hzD _).mp hpz.symm)
  have htz : tcG G p z = 1 := by
    have h1 := tc_pos2 G p hpz.symm
    have h2 := tcD2 tri hp hDdef hzD
    omega
  obtain ⟨s', hfr⟩ := frame2 (g := g) tri hp hg h3 hzD htz
  rcases hfr with hfz | hbz
  · have e : s + 1 = s' := hfz.2.2.2.1 _ hpz.symm
    rw [← e] at hfz
    exact ⟨z, hfz, hwz⟩
  · exfalso
    have e : s + 1 = s' := hbz.2.2.2.1 _ hpz.symm
    rw [← e] at hbz
    apply clash2 tri hd hp hDdef hg hwz s fw
    intro k k0 k1
    obtain ⟨k', a, b, e'⟩ := F2e s k k0 k1
    rw [← e']
    exact hbz.2.2.2.2 k' a b

set_option maxHeartbeats 1600000 in
/-- there is no forward vertex -/
lemma no_fwd (tri : G.CliqueFree 3) (hd : ∀ x, 9 ≤ G.degree x)
    (mtf : ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ z, G.Adj u z ∧ G.Adj v z)
    (hp : IsHom2 G p) (h3 : ¬ ∃ q, IsHom3 G q)
    (hDdef : ∀ v, v ∈ D ↔ ¬ ∃ c, FullG G W2 p v c)
    (hg : ∀ v, v ∉ D → FullG G W2 p v (g v)) {w0 : Fin 25} {s : Fin 5}
    (hf0 : Fwd G p D g w0 s) : False := by
  obtain ⟨w1, hf1, h01⟩ := fwd_step tri hd mtf hp h3 hDdef hg hf0
  obtain ⟨w2, hf2, h12⟩ := fwd_step tri hd mtf hp h3 hDdef hg hf1
  rw [(F2s s).1] at hf2
  obtain ⟨w3, hf3, h23⟩ := fwd_step tri hd mtf hp h3 hDdef hg hf2
  rw [(F2s s).2.1] at hf3
  obtain ⟨w4, hf4, h34⟩ := fwd_step tri hd mtf hp h3 hDdef hg hf3
  rw [(F2s s).2.2.1] at hf4
  obtain ⟨w5, hf5, h45⟩ := fwd_step tri hd mtf hp h3 hDdef hg hf4
  rw [(F2s s).2.2.2] at hf5
  have hD5 := cardD5 tri hd hp hDdef
  -- distinctness: equal vertices would have equal trace positions
  have dist : ∀ {a b : Fin 25} {i j : Fin 5}, Fwd G p D g a i → Fwd G p D g b j → i ≠ j →
      a ≠ b := by
    intro a b i j ha hb hij hab
    apply hij
    have := hb.2.2.2.1 i (hab ▸ ha.2.1)
    exact this
  obtain ⟨n01, n02, n03, n04, n12, n13, n14, n23, n24, n34⟩ := F2d s
  have hmem := mem5 hD5 hf0.1 hf1.1 hf2.1 hf3.1 hf4.1 (dist hf0 hf1 n01) (dist hf0 hf2 n02)
    (dist hf0 hf3 n03) (dist hf0 hf4 n04) (dist hf1 hf2 n12) (dist hf1 hf3 n13)
    (dist hf1 hf4 n14) (dist hf2 hf3 n23) (dist hf2 hf4 n24) (dist hf3 hf4 n34)
  have h50 : w5 = w0 := by
    rcases hmem w5 hf5.1 with h | h | h | h | h
    · exact h
    · exact absurd (hf1.2.2.2.1 s (h ▸ hf5.2.1)) n01
    · exact absurd (hf2.2.2.2.1 s (h ▸ hf5.2.1)) n02
    · exact absurd (hf3.2.2.2.1 s (h ▸ hf5.2.1)) n03
    · exact absurd (hf4.2.2.2.1 s (h ▸ hf5.2.1)) n04
  rw [h50] at h45
  apply cycle5 tri hd hD5 s h01 h12 h23 h34 h45 hf0.2.2.2.2
  · intro k k1 k2
    obtain ⟨k', a, b, e⟩ := F2c1 s k k1 k2
    rw [← e]
    exact hf1.2.2.2.2 k' a b
  · intro k k1 k2
    obtain ⟨k', a, b, e⟩ := F2c2 s k k1 k2
    rw [← e]
    exact hf2.2.2.2.2 k' a b
  · intro k k1 k2
    obtain ⟨k', a, b, e⟩ := F2c3 s k k1 k2
    rw [← e]
    exact hf3.2.2.2.2 k' a b
  · intro k k1 k2
    obtain ⟨k', a, b, e⟩ := F2c4 s k k1 k2
    rw [← e]
    exact hf4.2.2.2.2 k' a b

end k2b

section k2c
variable {G : SimpleGraph (Fin 25)} {p : Fin 5 → Fin 25} {D : Finset (Fin 25)} {g : Fin 25 → Fin 5}

lemma hom2_neg (hp : IsHom2 G p) : IsHom2 G (fun i => p (-i)) := by
  intro i
  have h := (hp (-(i + 2))).symm
  rw [F2x] at h
  exact h

lemma full_neg (v : Fin 25) (c : Fin 5) :
    FullG G W2 (fun i => p (-i)) v c ↔ FullG G W2 p v (-c) := by
  constructor
  · intro h m
    have h1 := h (-m)
    simp only [neg_neg] at h1
    have h2 := F2n (-c) m
    simp only [neg_neg] at h2
    exact h1.trans h2
  · intro h l
    exact (h (-l)).trans (F2n c l)

lemma cm_neg (G : SimpleGraph (Fin 25)) (D : Finset (Fin 25)) (g : Fin 25 → Fin 5) (w : Fin 25)
    (j : Fin 5) : cm G D (fun v => -(g v)) w j = cm G D g w (-j) := by
  simp only [cm]
  congr 1
  ext v
  simp only [mem_filter]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, neg_eq_iff_eq_neg.mp h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, neg_eq_iff_eq_neg.mpr h3⟩

lemma bwd_to_fwd {w : Fin 25} {s : Fin 5} (hb : Bwd G p D g w s) :
    Fwd G (fun i => p (-i)) D (fun v => -(g v)) w (-s) := by
  obtain ⟨hw, hws, hwn, hwt, fw⟩ := hb
  refine ⟨hw, ?_, ?_, ?_, ?_⟩
  · show G.Adj w (p (- -s))
    rw [neg_neg]
    exact hws
  · show ¬ G.Adj w (p (-(-s + 1)))
    rw [F2r]
    exact hwn
  · intro i hi
    have h : -i = s := hwt _ hi
    exact neg_eq_iff_eq_neg.mp h
  · intro k k0 k1
    rw [cm_neg]
    obtain ⟨k', a, b, e⟩ := F2k s k k0 k1
    rw [← e]
    exact fw k' a b

/-- there is no backward vertex: reflect the homomorphism -/
lemma no_bwd (tri : G.CliqueFree 3) (hd : ∀ x, 9 ≤ G.degree x)
    (mtf : ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ z, G.Adj u z ∧ G.Adj v z)
    (hp : IsHom2 G p) (h3 : ¬ ∃ q, IsHom3 G q)
    (hDdef : ∀ v, v ∈ D ↔ ¬ ∃ c, FullG G W2 p v c)
    (hg : ∀ v, v ∉ D → FullG G W2 p v (g v)) {w : Fin 25} {s : Fin 5}
    (hb : Bwd G p D g w s) : False := by
  have hDdef' : ∀ v, v ∈ D ↔ ¬ ∃ c, FullG G W2 (fun i => p (-i)) v c := by
    intro v
    rw [hDdef v, not_iff_not]
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨-c, (full_neg v (-c)).mpr (by rw [neg_neg]; exact hc)⟩
    · rintro ⟨c, hc⟩
      exact ⟨-c, (full_neg v c).mp hc⟩
  have hg' : ∀ v, v ∉ D → FullG G W2 (fun i => p (-i)) v (-(g v)) := by
    intro v hv
    exact (full_neg v (-(g v))).mpr (by rw [neg_neg]; exact hg v hv)
  exact no_fwd tri hd mtf (hom2_neg hp) h3 hDdef' hg' (bwd_to_fwd hb)

set_option maxHeartbeats 1600000 in
/-- non-full vertices with empty trace are impossible when no other kind exists -/
lemma zero2 (tri : G.CliqueFree 3) (hd : ∀ x, 9 ≤ G.degree x)
    (hg : ∀ v, v ∉ D → FullG G W2 p v (g v)) (hD2 : D.card ≤ 2)
    {w : Fin 25} (hw : w ∈ D)
    (hck : ∀ j : Fin 5, (D.filter (fun v => G.Adj v (p j))).card = 0)
    (hcov : ∀ j : Fin 5, 1 ≤ cm G D g w (j + 2) + cm G D g w (j + 3)) : False := by
  have spade : ∀ j : Fin 5, 1 ≤ cm G D g w j →
      9 ≤ D.card + (cn G D g w (j + 2) + cn G D g w (j + 3)) := by
    intro j hj
    obtain ⟨z, hzD, hgz, hwz⟩ := cm_ex5 G D g w j hj
    have f := degf2 tri hg hzD hwz
    rw [hgz] at f
    have c : (D.filter (fun v => G.Adj z v)).card ≤ D.card := card_filter_le _ _
    have := hd z
    omega
  have dw := degu2 G D g w 0
  have hw9 := hd w
  have hdw := dD_lt G D hw
  have p0 := spade 0
  have p1 := spade 1
  have p2 := spade 2
  have p3 := spade 3
  have p4 := spade 4
  have v0 := hcov 0
  have v1 := hcov 1
  have v2 := hcov 2
  have v3 := hcov 3
  have v4 := hcov 4
  have s0 := cm_split G D g w 0
  have s1 := cm_split G D g w 1
  have s2 := cm_split G D g w 2
  have s3 := cm_split G D g w 3
  have s4 := cm_split G D g w 4
  have e0 := win2 hg 0
  have e1 := win2 hg 1
  have e2 := win2 hg 2
  have e3 := win2 hg 3
  have e4 := win2 hg 4
  rw [hck] at e0 e1 e2 e3 e4
  have d0 := hd (p 0)
  have d1 := hd (p 1)
  have d2 := hd (p 2)
  have d3 := hd (p 3)
  have d4 := hd (p 4)
  have htot := tot2 D g 0
  simp only [Fin.reduceAdd, zero_add] at dw p0 p1 p2 p3 p4 v0 v1 v2 v3 v4 e0 e1 e2 e3 e4 htot
  omega

/-- the five-cycle case for maximal triangle-free graphs -/
lemma T4m (G : SimpleGraph (Fin 25)) (tri : G.CliqueFree 3) (hd : ∀ x, 9 ≤ G.degree x)
    (mtf : ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ z, G.Adj u z ∧ G.Adj v z)
    (p : Fin 5 → Fin 25) (hp : IsHom2 G p) (h3 : ¬ ∃ q, IsHom3 G q) :
    ∃ f : Fin 25 → Fin 5, ∀ u v, G.Adj u v → (f v = f u + 2 ∨ f v = f u + 3) := by
  obtain ⟨D, hDdef⟩ : ∃ D : Finset (Fin 25), ∀ v, v ∈ D ↔ ¬ ∃ c, FullG G W2 p v c :=
    ⟨univ.filter (fun v => ¬ ∃ c, FullG G W2 p v c), by simp⟩
  let g : Fin 25 → Fin 5 := fun v =>
    if h : ∃ c, FullG G W2 p v c then h.choose else 0
  have hg : ∀ v, v ∉ D → FullG G W2 p v (g v) := by
    intro v hv
    have h : ∃ c, FullG G W2 p v c := by
      by_contra hc
      exact hv ((hDdef v).mpr hc)
    simpa [g, h] using h.choose_spec
  by_cases hDe : D = ∅
  · refine ⟨g, fun u v huv => ?_⟩
    have hu : u ∉ D := by rw [hDe]; simp
    have hv : v ∉ D := by rw [hDe]; simp
    exact full_edgeG tri W2_5 (hg u hu) (hg v hv) huv
  · exfalso
    have hpD := fun l => pD2 tri hp hDdef l
    have h0 : ∀ v, v ∈ D → tcG G p v = 0 := by
      intro v hv
      have h1 := tcD2 tri hp hDdef hv
      by_contra hcon
      obtain ⟨s, hfr⟩ := frame2 (g := g) tri hp hg h3 hv (by omega)
      rcases hfr with hf | hb
      · exact no_fwd tri hd mtf hp h3 hDdef hg hf
      · exact no_bwd tri hd mtf hp h3 hDdef hg hb
    have hD2 : D.card ≤ 2 := by
      have hb := budget hd p 2 (tc2_le tri hp) D
      have hs : ∑ v ∈ D, tcG G p v = 0 := Finset.sum_eq_zero (fun v hv => h0 v hv)
      omega
    obtain ⟨w, hw⟩ := Finset.nonempty_iff_ne_empty.mpr hDe
    have hnone : ∀ v, v ∈ D → ∀ i, ¬ G.Adj v (p i) := by
      intro v hv i
      have hz := C2_zero (fun i => decide (G.Adj v (p i))) (by simpa [tcG] using h0 v hv)
      have := hz i
      simpa using this
    apply zero2 tri hd hg hD2 hw
    · intro j
      rw [card_eq_zero]
      ext v
      simp only [mem_filter, notMem_empty, iff_false]
      rintro ⟨hv, hvj⟩
      exact hnone v hv j hvj
    · intro j
      obtain ⟨z, hwz, hzp⟩ := mtf w (p j) (fun h => hpD j (h ▸ hw)) (hnone w hw j)
      have hz : z ∉ D := fun hz => hnone z hz j hzp.symm
      have hpos := cm_pos G D g hz hwz
      rcases E2r j (g z) ((hg z hz j).mp hzp.symm) with h | h <;> rw [h] at hpos <;> omega

end k2c

lemma main : ∀ G : SimpleGraph (Fin 25), G.CliqueFree 3 →
    (∀ x, 9 ≤ G.degree x) → ∃ f : Fin 25 → Fin 11, ∀ u v, G.Adj u v →
      (f v = f u + 4 ∨ f v = f u + 5 ∨ f v = f u + 6 ∨ f v = f u + 7) := by
  intro G tri hd
  obtain ⟨H, hGH, htri, mtf⟩ := exists_mtf G tri
  have hdH : ∀ x, 9 ≤ H.degree x := fun x => (hd x).trans (deg_mono hGH x)
  have key : ∃ f : Fin 25 → Fin 11, ∀ u v, H.Adj u v →
      (f v = f u + 4 ∨ f v = f u + 5 ∨ f v = f u + 6 ∨ f v = f u + 7) := by
    by_cases h4 : ∃ q, IsHom4 H q
    · obtain ⟨q, hq⟩ := h4
      exact T2 H htri hdH q hq
    by_cases h3 : ∃ q, IsHom3 H q
    · obtain ⟨q, hq⟩ := h3
      obtain ⟨f, hf⟩ := T3m H htri hdH mtf q hq h4
      exact ⟨fun v => (![1, 2, 3, 5, 6, 7, 9, 10] : Fin 8 → Fin 11) (f v),
        fun u v huv => emb3 _ _ (hf u v huv)⟩
    by_cases h2 : ∃ q, IsHom2 H q
    · obtain ⟨q, hq⟩ := h2
      obtain ⟨f, hf⟩ := T4m H htri hdH mtf q hq h3
      exact ⟨fun v => (![0, 1, 4, 5, 8] : Fin 5 → Fin 11) (f v),
        fun u v huv => emb2 _ _ (hf u v huv)⟩
    obtain ⟨c, hc⟩ := T1 H htri hdH h2
    refine ⟨fun v => if c v then 4 else 0, fun u v huv => ?_⟩
    have := hc u v huv
    cases hu : c u <;> cases hv : c v <;> simp_all
  obtain ⟨f, hf⟩ := key
  exact ⟨f, fun u v huv => hf u v (hGH huv)⟩

end OMA.E23H1


/- Interval proof of the five-part inequality using existential edge tests and
standard list quantification, adapted from upstream
proofs/Erdos23.erdos_23.variants.n5.R3.H1.lean
(commit 8ca7b485a1b0347ee8bf589c3208a860a8486307; Apache-2.0). -/

namespace Pentagonal

abbrev Row := Fin 5 → ℕ
def good (a t : Row) : Prop := ∃ i,
  a i*a (i+1) + min (t i+t (i+1)+t (i+3)) (t (i+2)+t (i+4)) ≤ 25+t i*t (i+1)

def box (a l u : Row) : Bool := decide (∃ i : Fin 5,
  a i*a (i+1) + min (u i+u (i+1)+u (i+3)) (u (i+2)+u (i+4)) ≤ 25+l i*l (i+1))

def check (a l u : Row) : List (Fin 5) → Bool
  | [] => box a l u
  | i::s => box a l u || ((List.range (u i+1)).all fun x =>
      check a (Function.update l i x) (Function.update u i x) s)

lemma box_sound {a t l u : Row} (h : box a l u = true) (hl : l ≤ t) (hu : t ≤ u) :
    good a t := by
  obtain ⟨i, hi⟩ := of_decide_eq_true h
  refine ⟨i, ?_⟩
  exact (Nat.add_le_add_left (min_le_min
    (Nat.add_le_add (Nat.add_le_add (hu i) (hu (i+1))) (hu (i+3)))
    (Nat.add_le_add (hu (i+2)) (hu (i+4)))) _).trans
    (hi.trans (Nat.add_le_add_left (Nat.mul_le_mul (hl i) (hl (i+1))) _))

lemma sound (a t : Row) (s : List (Fin 5)) : ∀ l u,
    check a l u s = true → l ≤ t → t ≤ u → good a t := by
  induction s with
  | nil =>
    intro l u h hl hu
    exact box_sound (by simpa [check] using h) hl hu
  | cons i s ih =>
    intro l u h hl hu
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact box_sound h hl hu
    · apply ih (Function.update l i (t i)) (Function.update u i (t i))
        (List.all_eq_true.mp h (t i) (List.mem_range.mpr (Nat.lt_succ_of_le (hu i))) )
      · intro j
        by_cases e : j = i
        · simp [e]
        · rw [Function.update_of_ne e]
          exact hl j
      · intro j
        by_cases e : j = i
        · simp [e]
        · rw [Function.update_of_ne e]
          exact hu j

def through (p : ℕ → Bool) (n : ℕ) := (List.range (n+1)).all p
lemma at_le {p : ℕ → Bool} {n x : ℕ} (h : through p n = true) (hx : x ≤ n) :
    p x = true := List.all_eq_true.mp h x (List.mem_range.mpr (by omega))

def slice (m : ℕ) :=
  let r := 24-5*m
  through (fun b => through (fun c => through (fun d =>
    let a : Row := ![m,m+b,m+c,m+d,m+(r-b-c-d)]
    check a (fun _ => 0) a [0,1,2,3,4]) (r-b-c)) (r-b)) r

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma cert (m : ℕ) (hm : 1 ≤ m) (hm4 : m ≤ 4) : slice m = true := by
  interval_cases m <;> decide +kernel

lemma least (a t : Row) (ha : ∑ i, a i = 24) (ht : t ≤ a)
    (hm : ∀ i, a 0 ≤ a i) : good a t := by
  rw [Fin.sum_univ_five] at ha
  have h1 := hm 1; have h2 := hm 2; have h3 := hm 3; have h4 := hm 4
  by_cases h0 : a 0 = 0
  · refine ⟨0, ?_⟩
    calc
      a 0*a 1 + min (t 0+t 1+t 3) (t 2+t 4)
          = min (t 0+t 1+t 3) (t 2+t 4) := by simp [h0]
      _ ≤ t 2+t 4 := min_le_right _ _
      _ ≤ a 2+a 4 := Nat.add_le_add (ht 2) (ht 4)
      _ ≤ 24 := by omega
      _ ≤ 25 + t 0*t 1 := by omega
  · have hc := cert (a 0) (by omega) (by omega)
    have hb := at_le hc (show a 1-a 0 ≤ 24-5*a 0 by omega)
    have hd := at_le hb (show a 2-a 0 ≤ 24-5*a 0-(a 1-a 0) by omega)
    have he := at_le hd (show a 3-a 0 ≤ 24-5*a 0-(a 1-a 0)-(a 2-a 0) by omega)
    have row : (![a 0,a 0+(a 1-a 0),a 0+(a 2-a 0),a 0+(a 3-a 0),
        a 0+(24-5*a 0-(a 1-a 0)-(a 2-a 0)-(a 3-a 0))] : Row) = a := by
      funext i; fin_cases i <;> simp <;> omega
    change check _ (fun _ => 0) _ [0,1,2,3,4] = true at he
    rw [row] at he
    exact sound a t _ _ _ he (fun _ => Nat.zero_le _) ht

end Pentagonal

theorem Pentagonal.five_part_bound : ∀ a t : Fin 5 → ℕ, (∑ i, a i) = 24 → t ≤ a →
    ∃ i, a i * a (i + 1) + min (t i + t (i + 1) + t (i + 3)) (t (i + 2) + t (i + 4)) ≤ 25 + t i * t (i + 1) := by
  intro a t ha ht
  obtain ⟨r, _, hr⟩ := Finset.exists_min_image Finset.univ a Finset.univ_nonempty
  let b (i : Fin 5) := a (r+i)
  have hb : ∑ i, b i = 24 :=
    (Fintype.sum_equiv (Equiv.addLeft r) b a (fun _ => rfl)).trans ha
  obtain ⟨i, hi⟩ := Pentagonal.least b (fun i => t (r+i)) hb
    (fun j => ht (r+j)) (fun j => by simpa [b] using hr (r+j) (Finset.mem_univ _))
  exact ⟨r+i, by simpa [b, add_assoc] using hi⟩

namespace PentagonalBridge
open Finset SimpleGraph
open scoped Classical

lemma erase_total {V : Type*} [DecidableEq V] (W : Finset V) {x : V} (hx : x∈W)
    (w : V → V → ℕ) (sym : ∀ i j,w i j = w j i) (diag : w x x=0) :
    (∑ i ∈ W, ∑ j ∈ W, w i j) =
      (∑ i ∈ W.erase x, ∑ j ∈ W.erase x, w i j) + 2*(∑ j ∈ W.erase x,w x j) := by
  let T := W.erase x
  have nx : x∉T := notMem_erase _ _
  have eqW : insert x T = W := insert_erase hx
  change (∑ i ∈ W, ∑ j ∈ W, w i j) = (∑ i ∈ T,∑ j ∈ T,w i j)+2*∑ j ∈ T,w x j
  conv_lhs => rw [←eqW]
  simp only [sum_insert nx,diag,zero_add,sum_add_distrib]
  have swap : (∑ i ∈ T,w i x) = ∑ i ∈ T,w x i := sum_congr rfl (fun i _ => sym i x)
  omega

lemma exceptional (cert : ∀ a t : Fin 5 → ℕ, (∑ i, a i) = 24 → t ≤ a → ∃ i, a i * a (i + 1) + min (t i + t (i + 1) + t (i + 3)) (t (i + 2) + t (i + 4)) ≤ 25 + t i * t (i + 1)) (G : SimpleGraph (Fin 25)) (tri : G.CliqueFree 3)
    (x : Fin 25) (g : Fin 25 → Fin 5)
    (hom : ∀ u v, u ≠ x → v ≠ x → G.Adj u v → g u+1=g v ∨ g v+1=g u) :
    ∃ f : Fin 25 → Bool, (∑ u, ∑ v, if G.Adj u v ∧ f u=f v then 1 else 0) ≤ (50:ℕ) := by
  classical
  let W := univ.erase x
  let tag (i : Fin 5) (u : Fin 25) : ℕ := if g u=i then 1 else 0
  let nbr (i : Fin 5) (u : Fin 25) : ℕ := if G.Adj x u then tag i u else 0
  let a (i : Fin 5) := ∑ u ∈ W, tag i u
  let t (i : Fin 5) := ∑ u ∈ W, nbr i u
  have total : ∑ i, a i = 24 := by
    dsimp [a]
    rw [sum_comm]
    simp [tag,W]
  have sub (i u) : nbr i u ≤ tag i u := by by_cases h : G.Adj x u <;> simp [nbr,h]
  obtain ⟨i,small⟩ := cert a t total (fun i => sum_le_sum fun u _ => sub i u)
  let paint (i j : Fin 5) : Bool := decide (j=i ∨ j=i+1 ∨ j=i+3)
  have onlyPair : ∀ i j k : Fin 5, (j+1=k ∨ k+1=j) → paint i j=paint i k →
      (j=i ∧ k=i+1) ∨ (j=i+1 ∧ k=i) := by decide
  let col (u : Fin 25) := paint i (g u)
  let cost (u v : Fin 25) : ℕ := if G.Adj u v ∧ col u=col v then 1 else 0
  have bound (u) (hu : u∈W) (v) (hv : v∈W) :
      cost u v + (nbr i u*nbr (i+1) v + nbr (i+1) u*nbr i v) ≤
      tag i u*tag (i+1) v + tag (i+1) u*tag i v := by
    by_cases good : G.Adj u v ∧ col u=col v
    · have no : ¬(G.Adj x u ∧ G.Adj x v) :=
        fun h => tri _ (is3Clique_triple_iff.mpr ⟨h.1,h.2,good.1⟩)
      have vanish (j k : Fin 5) : nbr j u*nbr k v = 0 := by
        by_cases e : G.Adj x u
        · simp [nbr,e, show ¬G.Adj x v from fun ev => no ⟨e,ev⟩]
        · simp [nbr,e]
      rw [vanish,vanish]
      rcases onlyPair i _ _ (hom _ _ (mem_erase.mp hu).1 (mem_erase.mp hv).1 good.1) good.2 with hh|hh <;>
        simp [cost,good,tag,hh.1,hh.2]
    · simp only [cost,if_neg good,zero_add]
      exact Nat.add_le_add (Nat.mul_le_mul (sub ..) (sub ..)) (Nat.mul_le_mul (sub ..) (sub ..))
  have box (p q : Fin 25 → ℕ) :
      (∑ u ∈ W, ∑ v ∈ W, p u*q v) = (∑ u ∈ W,p u)*(∑ v ∈ W,q v) := by
    simp only [mul_sum,sum_mul]
    rw [sum_comm]
  have core := sum_le_sum (s := W) (fun u hu => sum_le_sum (s := W) (fun v hv => bound u hu v hv))
  simp only [sum_add_distrib,box] at core
  change _ + (t i*t (i+1)+t (i+1)*t i) ≤ a i*a (i+1)+a (i+1)*a i at core
  rw [Nat.mul_comm (t (i+1)), Nat.mul_comm (a (i+1))] at core
  let count (b : Bool) := ∑ u ∈ W, if G.Adj x u ∧ b=col u then (1:ℕ) else 0
  have rows : ∀ i j : Fin 5,
      (if true=paint i j then 1 else 0) =
        (if j=i then 1 else 0)+(if j=i+1 then 1 else 0)+(if j=i+3 then 1 else (0:ℕ)) ∧
      (if false=paint i j then 1 else 0) =
        (if j=i+2 then 1 else 0)+(if j=i+4 then 1 else (0:ℕ)) := by decide
  have ct : count true = t i + t (i+1) + t (i+3) := by
    simp only [count,t,←sum_add_distrib]
    apply sum_congr rfl
    intro u _
    by_cases h : G.Adj x u
    · simpa [col,tag,nbr,h] using (rows i (g u)).1
    · simp [h,nbr]
  have cf : count false = t (i+2)+t (i+4) := by
    simp only [count,t,←sum_add_distrib]
    apply sum_congr rfl
    intro u _
    by_cases h : G.Adj x u
    · simpa [col,tag,nbr,h] using (rows i (g u)).2
    · simp [h,nbr]
  obtain ⟨b,hb⟩ : ∃ b, count b = min (t i + t (i+1)+t (i+3)) (t (i+2)+t (i+4)) := by
    rw [←ct,←cf]
    rcases le_total (count true) (count false) with h|h
    · exact ⟨true,(min_eq_left h).symm⟩
    · exact ⟨false,(min_eq_right h).symm⟩
  let f (u : Fin 25) := if u=x then b else col u
  let w (u v : Fin 25) : ℕ := if G.Adj u v ∧ f u=f v then 1 else 0
  have sy (u v) : w u v=w v u := by simp [w,G.adj_comm u v,eq_comm]
  have parts := erase_total univ (mem_univ x) w sy (by simp [w])
  have row : (∑ u ∈ W,w x u) = count b := by
    apply sum_congr rfl
    intro u hu
    simp [w,f,(mem_erase.mp hu).1]
  have keep : (∑ u ∈ W,∑ v ∈ W,w u v) = ∑ u ∈ W,∑ v ∈ W,cost u v := by
    apply sum_congr rfl
    intro u hu
    apply sum_congr rfl
    intro v hv
    simp [w,cost,f,(mem_erase.mp hu).1,(mem_erase.mp hv).1]
  change (∑ u,∑ v,w u v) = (∑ u ∈ W,∑ v ∈ W,w u v)+2*(∑ u ∈ W,w x u) at parts
  rw [keep,row,hb] at parts
  exact ⟨f,by change (∑ u,∑ v,w u v) ≤ 50; omega⟩

lemma ordered_edges {V : Type*} [Fintype V] (B : SimpleGraph V) [DecidableRel B.Adj] :
    (∑ x, ∑ y, if B.Adj x y then 1 else 0) = 2*B.edgeFinset.card := by
  classical
  rw [← B.sum_degrees_eq_twice_card_edges]
  apply sum_congr rfl
  intro x _
  simp [← B.card_neighborFinset_eq_degree, neighborFinset_eq_filter, Finset.sum_boole]

lemma color_as_finset (G : SimpleGraph (Fin 25)) (f : Fin 25 → Bool)
    (budget : (∑ u,∑ v, if G.Adj u v ∧ f u=f v then (1:ℕ) else 0) ≤ 50) :
    ∃ S : Finset (Fin 25),
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card ≤ 25 := by
  classical
  let S : Finset (Fin 25) := univ.filter (fun v => f v = true)
  let M : SimpleGraph (Fin 25) := {
    Adj := fun u v => G.Adj u v ∧ f u = f v
    symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
    loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩ }
  have eq : G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S)) =
      M.edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | h u v =>
      simp only [mem_filter, mem_edgeFinset]
      change (G.Adj u v ∧ (∀ x ∈ s(u,v), ∀ y ∈ s(u,v), x ∈ S ↔ y ∈ S)) ↔
        (G.Adj u v ∧ f u=f v)
      refine and_congr_right (fun _ => ?_)
      constructor
      · intro cut
        have h := cut u (Sym2.mem_mk_left u v) v (Sym2.mem_mk_right u v)
        have h' : f u = true ↔ f v = true := by simpa [S] using h
        cases hu : f u <;> cases hv : f v <;> simp_all
      · intro h x hx y hy
        rw [Sym2.mem_iff] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [S,h]
  refine ⟨S, ?_⟩
  rw [eq]
  have h := ordered_edges M
  change (∑ u,∑ v, if G.Adj u v ∧ f u=f v then (1:ℕ) else 0) = 2*M.edgeFinset.card at h
  omega

end PentagonalBridge


namespace AstraErdos23

open Finset SimpleGraph
open scoped Classical

def Adj8 (i j : Fin 8) : Prop := j = i + 3 ∨ j = i + 4 ∨ j = i + 5
instance (i j : Fin 8) : Decidable (Adj8 i j) := by unfold Adj8; infer_instance

def rotateCut (s : Bool) (i : Fin 8) : Bool := decide ((i.val + (if s then 6 else 0)) % 8 < 4)

def foldClass (i j : Fin 8) : Fin 5 := ![0,0,2,2,4,1,1,3] (j-i)

private theorem omit_ok : ∀ i j k : Fin 8, j ≠ i → k ≠ i → Adj8 j k →
    foldClass i j + 1 = foldClass i k ∨ foldClass i k + 1 = foldClass i j := by decide +kernel

theorem weighted_sum {α β : Type*} [Fintype β] [DecidableEq β]
    (W : Finset α) (f : α → β) (g : β → ℕ) :
    (∑ x ∈ W, g (f x)) = ∑ i, (W.filter (fun x => f x = i)).card * g i := by
  rw [← sum_fiberwise' W f g]
  simp

def cutPairs (s : Bool) : Finset (Fin 8 × Fin 8) :=
  if s then {(1,6),(6,1),(2,5),(5,2)} else {(0,3),(3,0),(4,7),(7,4)}

private theorem membership : ∀ s : Bool, ∀ i j : Fin 8,
    (i,j) ∈ cutPairs s ↔ Adj8 i j ∧ rotateCut s i = rotateCut s j := by decide +kernel

def poly (a : Fin 8 → ℕ) (s : Bool) := ∑ ij ∈ cutPairs s, a ij.1 * a ij.2

private theorem expand (w : Fin 8 → ℕ) (s : Bool) :
    (∑ i, ∑ j, w i * w j * (if Adj8 i j ∧ rotateCut s i = rotateCut s j then 1 else 0)) =
      poly w s := by
  rw [← Fintype.sum_prod_type']
  unfold poly
  simp only [mul_ite, mul_one, mul_zero]
  rw [← sum_filter]
  · congr 1
    ext p
    rcases p with ⟨i,j⟩
    simp [membership]

-- The two cuts leave disjoint four-vertex sets of potentially monochromatic
-- template endpoints. At least one set has total weight at most 12.
private theorem cheap (a b c d : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hc : 2 ≤ c) (hd : 2 ≤ d) (hs : a+b+c+d ≤ 12) :
    a*b+b*a+c*d+d*c ≤ 40 := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hb
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hc
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hd
  have h : (a+c)*(b+d) ≤ 4 := by
    have h : b+d ≤ 4-(a+c) := by omega
    refine (Nat.mul_le_mul_left _ h).trans ?_
    have ha : a+c ≤ 4 := by omega
    interval_cases a+c <;> decide
  nlinarith only [h, hs, Nat.zero_le (a*d+c*b)]

private theorem small_poly (w : Fin 8 → ℕ) (hw : ∑ i, w i = 25) (hm : ∀ i, 2 ≤ w i) :
    ∃ s, poly w s ≤ 40 := by
  simp [Fin.sum_univ_succ] at hw
  by_cases h : w 0 + w 3 + w 4 + w 7 ≤ 12
  · refine ⟨false, ?_⟩
    simpa (disch := decide) [poly, cutPairs, add_assoc] using cheap _ _ _ _ (hm 0) (hm 3) (hm 4) (hm 7) h
  · refine ⟨true, ?_⟩
    simpa (disch := decide) [poly, cutPairs, add_assoc] using cheap _ _ _ _ (hm 1) (hm 6) (hm 2) (hm 5) (by omega)

/- For a Wagner-graph image, the hard branch of R3 admits a cut with
at most 20 undirected monochromatic edges. -/

private theorem pullback {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph (Fin 25)) (f : Fin 25 → α) (A : α → α → Prop)
    [DecidableRel A] (hom : ∀ u v, G.Adj u v → A (f u) (f v))
    (c : α → Bool) :
    (∑ u, ∑ v, if G.Adj u v ∧ c (f u)=c (f v) then 1 else 0 : ℕ) ≤
    ∑ i, ∑ j, (univ.filter (fun u => f u=i)).card * (univ.filter (fun u => f u=j)).card *
      (if A i j ∧ c i=c j then 1 else 0) := by
  let charge (i j : α) : ℕ := if A i j ∧ c i=c j then 1 else 0
  calc
    _ ≤ ∑ u, ∑ v, charge (f u) (f v) := by
      apply sum_le_sum; intro u _; apply sum_le_sum; intro v _
      by_cases h : G.Adj u v ∧ c (f u)=c (f v)
      · simp [charge,h,hom u v h.1]
      · simp [h]
    _ = _ := by
      rw [weighted_sum univ f (fun i => ∑ v, charge i (f v))]
      simp_rw [weighted_sum univ f (charge _), mul_sum, mul_assoc]; rfl

theorem wagner_cut (G : SimpleGraph (Fin 25))
    (hard : ∀ x : Fin 25, ¬ ∃ g : Fin 25 → Fin 5, ∀ u v, u ≠ x → v ≠ x → G.Adj u v →
        g u+1=g v ∨ g v+1=g u)
    (f : Fin 25 → Fin 8) (hom : ∀ u v, G.Adj u v → Adj8 (f u) (f v)) :
    ∃ c : Fin 25 → Bool, (∑ u, ∑ v, if G.Adj u v ∧ c u=c v then 1 else 0) ≤ (44:ℕ) := by
  classical
  let W : Finset (Fin 25) := univ
  let w (i : Fin 8) := (W.filter (fun u => f u = i)).card
  have hw : (∑ i, w i) = 25 := by
    simpa [W,w] using (weighted_sum W f (fun _ => 1)).symm
  have hmin (i : Fin 8) : 2 ≤ w i := by
    by_contra! h
    obtain ⟨x,hx⟩ := Finset.card_le_one_iff_subset_singleton.mp
      (show (W.filter (fun u => f u = i)).card ≤ 1 by change w i ≤ 1; omega)
    have away (u : Fin 25) (hu : u ≠ x) : f u ≠ i := by
      intro he
      exact hu (Finset.mem_singleton.mp (hx (by simp [W,he])))
    exact hard x ⟨fun u => foldClass i (f u), fun u v hu hv h =>
      omit_ok i _ _ (away u hu) (away v hv) (hom u v h)⟩
  obtain ⟨s,hs⟩ := small_poly w hw hmin
  exact ⟨_, (pullback G f Adj8 hom (rotateCut s)).trans
    ((expand w s).le.trans (hs.trans (by decide)))⟩

def Adj11 (i j : Fin 11) : Prop := j=i+4 ∨ j=i+5 ∨ j=i+6 ∨ j=i+7
instance (i j : Fin 11) : Decidable (Adj11 i j) := by unfold Adj11; infer_instance
def fold11 (i j : Fin 11) : Fin 8 := ![0,0,1,2,2,3,4,5,5,6,7] (j-i)
private theorem fold11_ok : ∀ i j k : Fin 11, j ≠ i → k ≠ i → Adj11 j k →
    Adj8 (fold11 i j) (fold11 i k) := by decide +kernel

private def bit (p i : Fin 11) : ℕ := if p=i then 1 else 0
private def shape (p i : Fin 11) : ℕ := 2 + bit p (i-4) + bit p i + bit p (i+4)
-- Use natural-number subtraction after adding one whole period.
private def paint11 (p i : Fin 11) : Bool := decide ((i.val+22-p.val-3)%11 < 5)

private theorem cut11 : ∀ p : Fin 11, (∑ i,∑ j, shape p i * shape p j *
    (if Adj11 i j ∧ paint11 p i = paint11 p j then 1 else 0)) = 36 := by decide +kernel

private theorem profile (w : Fin 11 → ℕ) (total : (∑ i, w i) = 25)
    (lower : ∀ i : Fin 11, 9 ≤ ∑ j, if Adj11 i j then w j else 0) :
    ∃ p : Fin 11, ∀ i, w i = shape p i := by
  let d (i : Fin 11) := ∑ j, if Adj11 i j then w j else 0
  let e (i : Fin 11) := d i - 9
  have de (i) : d i = 9 + e i := by have hh : 9 ≤ d i := lower i; dsimp [e]; omega
  have regular : ∀ j : Fin 11, (∑ i : Fin 11, if Adj11 i j then 1 else (0:ℕ)) = 4 := by
    decide +kernel
  have sumD : (∑ i, d i) = 100 := calc
    _ = ∑ j, (∑ i : Fin 11, if Adj11 i j then 1 else (0:ℕ)) * w j := by
      dsimp [d]; rw [sum_comm]; simp only [sum_mul,ite_mul,one_mul,zero_mul]
    _ = _ := by simp_rw [regular]; rw [← mul_sum,total]; decide
  have sumE : (∑ i, e i) = 1 := by
    simp only [de,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at sumD
    omega
  obtain ⟨p,hp⟩ : ∃ p, e p ≠ 0 := by
    by_contra! h; simp [h] at sumE
  have parts := sum_erase_add _ e (mem_univ p)
  rw [sumE] at parts
  have zero : (∑ i ∈ univ.erase p, e i) = 0 := by omega
  have hb (i) : e i = bit p i := by
    by_cases h : p=i
    · subst i; simp [bit]; omega
    · simpa [bit,h] using (sum_eq_zero_iff.mp zero i (mem_erase.mpr ⟨Ne.symm h, mem_univ _⟩))
  have cover : ∀ i j : Fin 11,
      (if Adj11 (i-4) j then 1 else (0:ℕ)) + (if Adj11 i j then 1 else 0) +
      (if Adj11 (i+4) j then 1 else 0) = 1 + (if i=j then 1 else 0) := by decide +kernel
  refine ⟨p,fun i => ?_⟩
  have deg3 : d (i-4) + d i + d (i+4) = 25 + w i := by
    dsimp only [d]
    rw [←sum_add_distrib,←sum_add_distrib]
    have terms (j) := congrArg (fun z : ℕ => z * w j) (cover i j)
    simp only [add_mul,ite_mul,one_mul,zero_mul] at terms
    simp_rw [terms]
    simp [total, sum_add_distrib]
  simp only [de,hb] at deg3
  unfold shape; omega

end AstraErdos23

open AstraErdos23 Finset SimpleGraph in
open scoped Classical in
theorem AstraErdos23.andrasfai4_cut : ∀ G : SimpleGraph (Fin 25),
    (∀ x : Fin 25, ¬ ∃ g : Fin 25 → Fin 5, ∀ u v, u ≠ x → v ≠ x → G.Adj u v →
      g u + 1 = g v ∨ g v + 1 = g u) →
    (∀ u, 9 ≤ G.degree u) →
    ∀ f : Fin 25 → Fin 11, (∀ u v, G.Adj u v →
      (f v = f u + 4 ∨ f v = f u + 5 ∨ f v = f u + 6 ∨ f v = f u + 7)) →
    ∃ c : Fin 25 → Bool, (∑ u, ∑ v, if G.Adj u v ∧ c u = c v then 1 else 0) ≤ (44 : ℕ) := by
  intro G hard mindeg f hom
  change ∀ u v, G.Adj u v → Adj11 (f u) (f v) at hom
  classical
  by_cases hit : Function.Surjective f
  · let W : Finset (Fin 25) := univ
    let w (i : Fin 11) := (W.filter (fun u => f u = i)).card
    have hw : (∑ i, w i) = 25 := by
      simpa [W,w] using (weighted_sum W f (fun _ => 1)).symm
    have degw (i : Fin 11) : 9 ≤ ∑ j, if Adj11 i j then w j else 0 := by
      obtain ⟨u, rfl⟩ := hit i
      calc
        9 ≤ G.degree u := mindeg u
        _ ≤ (W.filter (fun v => Adj11 (f u) (f v))).card := by
          rw [← G.card_neighborFinset_eq_degree]; apply card_le_card
          intro v hv; exact mem_filter.mpr ⟨mem_univ _,hom _ _ ((G.mem_neighborFinset _ _).mp hv)⟩
        _ = ∑ j, if Adj11 (f u) j then w j else 0 := by
          rw [card_filter,weighted_sum W f (fun j => if Adj11 (f u) j then 1 else 0)]
          simp [w,mul_ite]
    obtain ⟨p, hp⟩ := profile w hw degw
    refine ⟨_, (pullback G f Adj11 hom (paint11 p)).trans ?_⟩
    change (∑ i, ∑ j, w i * w j * _) ≤ 44
    simp_rw [hp]
    exact (cut11 p).le.trans (by decide)
  · obtain ⟨i,hi⟩ : ∃ i, ∀ u, f u ≠ i := by simpa [Function.Surjective] using hit
    exact wagner_cut G hard (fun u => fold11 i (f u))
      (fun u v h => fold11_ok i _ _ (hi _) (hi _) (hom u v h))

open scoped Classical in
theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro G adj tri _maximal _common _lo _hi _cap _badNeighbor _badPair mindeg
  have eqDec : adj = (fun a b => Classical.propDecidable (G.Adj a b)) :=
    Subsingleton.elim _ _
  subst adj
  by_cases h5 : ∃ (x : Fin 25) (g : Fin 25 → Fin 5), ∀ u v, u ≠ x → v ≠ x → G.Adj u v →
      g u + 1 = g v ∨ g v + 1 = g u
  · obtain ⟨x, g, hom⟩ := h5
    obtain ⟨f, hf⟩ := PentagonalBridge.exceptional Pentagonal.five_part_bound G tri x g hom
    exact PentagonalBridge.color_as_finset G f hf
  · have hard : ∀ x : Fin 25, ¬ ∃ g : Fin 25 → Fin 5, ∀ u v, u ≠ x → v ≠ x → G.Adj u v →
        g u + 1 = g v ∨ g v + 1 = g u := fun x ⟨g, hg⟩ => h5 ⟨x, g, hg⟩
    obtain ⟨f, hf⟩ := OMA.E23H1.main G tri mindeg
    obtain ⟨c, hc⟩ := AstraErdos23.andrasfai4_cut G hard mindeg f hf
    exact PentagonalBridge.color_as_finset G c (hc.trans (by decide))
