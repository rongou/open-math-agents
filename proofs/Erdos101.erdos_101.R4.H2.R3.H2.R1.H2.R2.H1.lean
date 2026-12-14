import OMAReductions.R_Erdos101_erdos_101_R4_H2_R3_H2_R1_H2_R2
import Mathlib

/-!
# Erdős 101, step R4.H2.R3.H2.R1.H2.R2.H1: minimum-degree peeling

Take `η = δ / 2`. Starting from `W i = V i` and `A' = A`, delete one at a time a point of degree
below `η |V|` together with the lines through it. A deleted point takes fewer than `η |V|` lines
with it, so `|A'| ≥ η |V| ^ 2 + η |V| * (|W0| + |W1| + |W2| + |W3|)` is kept; it holds at the
start because the four parts are disjoint subsets of `V`. When the process stops every point
left has degree at least `η |V|`, and `|A'| ≥ η |V| ^ 2`. A line kept misses every deleted
point, so it still meets each part in exactly one point.
-/

open EuclideanGeometry
open scoped Classical Finset

namespace OMA.Erdos101R4H2R3H2R1H2R2H1

/-- Erasing a point not on `L` does not change the points of a part on `L`. -/
lemma filter_erase_card (W : Finset (EuclideanSpace ℝ (Fin 2)))
    (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) (p : EuclideanSpace ℝ (Fin 2))
    (hp : p ∉ L) :
    ((W.erase p).filter (fun q => q ∈ L)).card = (W.filter (fun q => q ∈ L)).card := by
  rw [Finset.filter_erase]
  congr 1
  apply Finset.erase_eq_of_notMem
  simp [hp]

/-- The peeling process, by strong induction on the total size of the parts. -/
lemma peel (c base : ℝ) (hc : 0 ≤ c) :
    ∀ m : ℕ, ∀ W0 W1 W2 W3 : Finset (EuclideanSpace ℝ (Fin 2)),
      ∀ A' : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))),
      W0.card + W1.card + W2.card + W3.card = m →
      (∀ L ∈ A',
        (W0.filter (fun p => p ∈ L)).card = 1 ∧
        (W1.filter (fun p => p ∈ L)).card = 1 ∧
        (W2.filter (fun p => p ∈ L)).card = 1 ∧
        (W3.filter (fun p => p ∈ L)).card = 1) →
      base + c * m ≤ A'.card →
      ∃ X0 X1 X2 X3 : Finset (EuclideanSpace ℝ (Fin 2)),
        ∃ A'' : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))),
        X0 ⊆ W0 ∧ X1 ⊆ W1 ∧ X2 ⊆ W2 ∧ X3 ⊆ W3 ∧ A'' ⊆ A' ∧
        base ≤ A''.card ∧
        (∀ L ∈ A'',
          (X0.filter (fun p => p ∈ L)).card = 1 ∧
          (X1.filter (fun p => p ∈ L)).card = 1 ∧
          (X2.filter (fun p => p ∈ L)).card = 1 ∧
          (X3.filter (fun p => p ∈ L)).card = 1) ∧
        (∀ p ∈ X0 ∪ X1 ∪ X2 ∪ X3, c ≤ (A''.filter (fun L => p ∈ L)).card) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro W0 W1 W2 W3 A' hm hexact hinv
  by_cases hall : ∀ p ∈ W0 ∪ W1 ∪ W2 ∪ W3, c ≤ (A'.filter (fun L => p ∈ L)).card
  · refine ⟨W0, W1, W2, W3, A', subset_rfl, subset_rfl, subset_rfl, subset_rfl, subset_rfl,
      ?_, hexact, hall⟩
    have : 0 ≤ c * (m : ℝ) := mul_nonneg hc (Nat.cast_nonneg m)
    linarith
  push Not at hall
  obtain ⟨p, hp, hlow⟩ := hall
  set A2 := A'.filter (fun L => p ∉ L) with hA2
  have hsplit : (A'.filter (fun L => p ∈ L)).card + A2.card = A'.card :=
    Finset.card_filter_add_card_filter_not _
  set m' := (W0.erase p).card + (W1.erase p).card + (W2.erase p).card + (W3.erase p).card
    with hm'
  have hlt : m' + 1 ≤ m := by
    have e0 := Finset.card_erase_le (s := W0) (a := p)
    have e1 := Finset.card_erase_le (s := W1) (a := p)
    have e2 := Finset.card_erase_le (s := W2) (a := p)
    have e3 := Finset.card_erase_le (s := W3) (a := p)
    simp only [Finset.mem_union] at hp
    rcases hp with ((h | h) | h) | h
    · have := Finset.card_erase_add_one h; omega
    · have := Finset.card_erase_add_one h; omega
    · have := Finset.card_erase_add_one h; omega
    · have := Finset.card_erase_add_one h; omega
  have hexact2 : ∀ L ∈ A2,
      ((W0.erase p).filter (fun q => q ∈ L)).card = 1 ∧
      ((W1.erase p).filter (fun q => q ∈ L)).card = 1 ∧
      ((W2.erase p).filter (fun q => q ∈ L)).card = 1 ∧
      ((W3.erase p).filter (fun q => q ∈ L)).card = 1 := by
    intro L hL
    rw [hA2, Finset.mem_filter] at hL
    obtain ⟨hLA, hpL⟩ := hL
    rw [filter_erase_card _ L p hpL, filter_erase_card _ L p hpL, filter_erase_card _ L p hpL,
      filter_erase_card _ L p hpL]
    exact hexact L hLA
  have hinv2 : base + c * (m' : ℝ) ≤ A2.card := by
    have hsplitR : ((A'.filter (fun L => p ∈ L)).card : ℝ) + A2.card = A'.card := by
      exact_mod_cast hsplit
    have hmR : (m' : ℝ) + 1 ≤ m := by exact_mod_cast hlt
    have : c * (m' : ℝ) + c ≤ c * m := by nlinarith
    linarith
  obtain ⟨X0, X1, X2, X3, A'', h0, h1, h2, h3, hA, hbase, hex, hdeg⟩ :=
    ih m' (by omega) (W0.erase p) (W1.erase p) (W2.erase p) (W3.erase p) A2 rfl hexact2 hinv2
  exact ⟨X0, X1, X2, X3, A'', h0.trans (Finset.erase_subset _ _),
    h1.trans (Finset.erase_subset _ _), h2.trans (Finset.erase_subset _ _),
    h3.trans (Finset.erase_subset _ _), hA.trans (Finset.filter_subset _ _), hbase, hex, hdeg⟩

end OMA.Erdos101R4H2R3H2R1H2R2H1

open OMA.Erdos101R4H2R3H2R1H2R2H1 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R3_H2_R1_H2_R2.H1 := by
  intro δ hδ
  refine ⟨δ / 2, by positivity, 0, ?_⟩
  intro V V0 V1 V2 V3 _ s0 s1 s2 s3 d01 d02 d03 d12 d13 d23 A hA hL
  -- the four parts are disjoint subsets of `V`
  have hm : V0.card + V1.card + V2.card + V3.card ≤ V.card := by
    have u1 : (V0 ∪ V1).card = V0.card + V1.card := Finset.card_union_of_disjoint d01
    have u2 : (V0 ∪ V1 ∪ V2).card = (V0 ∪ V1).card + V2.card :=
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨d02, d12⟩)
    have u3 : (V0 ∪ V1 ∪ V2 ∪ V3).card = (V0 ∪ V1 ∪ V2).card + V3.card :=
      Finset.card_union_of_disjoint
        (Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨d03, d13⟩, d23⟩)
    have hsub : V0 ∪ V1 ∪ V2 ∪ V3 ⊆ V :=
      Finset.union_subset (Finset.union_subset (Finset.union_subset s0 s1) s2) s3
    have := Finset.card_le_card hsub
    omega
  set n : ℝ := (V.card : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hmR : ((V0.card + V1.card + V2.card + V3.card : ℕ) : ℝ) ≤ n := by
    rw [hn]; exact_mod_cast hm
  have hinv : δ / 2 * n ^ 2 + δ / 2 * n * ((V0.card + V1.card + V2.card + V3.card : ℕ) : ℝ)
      ≤ A.card := by
    have : δ / 2 * n * ((V0.card + V1.card + V2.card + V3.card : ℕ) : ℝ) ≤ δ / 2 * n * n :=
      mul_le_mul_of_nonneg_left hmR (by positivity)
    nlinarith
  obtain ⟨X0, X1, X2, X3, A'', h0, h1, h2, h3, hA'', hbase, hex, hdeg⟩ :=
    peel (δ / 2 * n) (δ / 2 * n ^ 2) (by positivity) _ V0 V1 V2 V3 A rfl
      (fun L hL1 => (hL L hL1).2) hinv
  exact ⟨X0, X1, X2, X3, A'', h0, h1, h2, h3, hA'', hbase, hex, hdeg⟩
