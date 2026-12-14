import OMAReductions.R_Erdos101_erdos_101_R1_H1_R8_H2_R2_H2_R1

-- Step Erdos101.erdos_101.R1.H1.R8.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R8.H2.R2.H2.R1
-- Credit: @MatEE404
-- H1 := peeling: from a dense family E of lines meeting all four point classes B i, keep
-- subclasses C i and a subfamily F with |F| >= eps n^2 / 2 in which every kept point lies on at
-- least eps n / 8 lines of F and every line of F still meets every C i.
-- Proof: generic pruning lemma by strong induction (delete a point of degree below t together
-- with its lines), applied to the vertex set of pairs (i, p) with p in B i, of size at most 4 n,
-- with t = eps n / 8; at most 4 n t = eps n^2 / 2 lines are lost.

open EuclideanGeometry

namespace OMA.E2P

lemma prune {γ δ : Type} [DecidableEq γ] [DecidableEq δ] (I : δ → γ → Prop) [DecidableRel I]
    (t : ℝ) (ht : 0 ≤ t) : ∀ (W : Finset γ) (D : Finset δ),
    ∃ V ⊆ W, ∃ E ⊆ D,
      (D.card : ℝ) - t * W.card ≤ E.card ∧
      (∀ u ∈ E, ∀ p ∈ W, I u p → p ∈ V) ∧
      ∀ p ∈ V, t ≤ ((E.filter fun u => I u p).card : ℝ) := by
  intro W
  induction W using Finset.strongInduction with
  | H W ih =>
    intro D
    by_cases hall : ∀ p ∈ W, t ≤ ((D.filter fun u => I u p).card : ℝ)
    · refine ⟨W, subset_rfl, D, subset_rfl, ?_, fun u _ p hp _ => hp, hall⟩
      have : (0 : ℝ) ≤ t * W.card := by positivity
      linarith
    · push_neg at hall
      obtain ⟨p0, hp0, hlow⟩ := hall
      obtain ⟨V, hV, E, hE, hcard, hclose, hdeg⟩ :=
        ih (W.erase p0) (Finset.erase_ssubset hp0) (D.filter fun u => ¬ I u p0)
      refine ⟨V, hV.trans (Finset.erase_subset _ _), E, hE.trans (Finset.filter_subset _ _), ?_, ?_,
        hdeg⟩
      · have hsplit := Finset.card_filter_add_card_filter_not (s := D) (fun u => I u p0)
        have hW := Finset.card_erase_of_mem hp0
        have hWpos : 1 ≤ W.card := Finset.card_pos.2 ⟨p0, hp0⟩
        have h1 : (D.card : ℝ) = ((D.filter (fun u => I u p0)).card : ℝ) +
            ((D.filter fun u => ¬ I u p0).card : ℝ) := by exact_mod_cast hsplit.symm
        have h2 : ((W.erase p0).card : ℝ) = (W.card : ℝ) - 1 := by
          rw [hW, Nat.cast_sub hWpos, Nat.cast_one]
        rw [h2] at hcard
        nlinarith
      · intro u hu p hp hI
        by_cases hpp : p = p0
        · subst hpp
          exact absurd hI (Finset.mem_filter.1 (hE hu)).2
        · exact hclose u hu p (Finset.mem_erase.2 ⟨hpp, hp⟩) hI

end OMA.E2P

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R8_H2_R2_H2_R1.H1 := by
  intro ε n B E hε hn hB hE hinc
  classical
  let inc : (ℝ × ℝ) → (Fin 4 × ℝ²) → Prop := fun e q => q.2 1 = e.1 * q.2 0 + e.2
  let W : Finset (Fin 4 × ℝ²) :=
    (Finset.univ ×ˢ (Finset.univ.biUnion B)).filter (fun q => q.2 ∈ B q.1)
  have hWB : ∀ q ∈ W, q.2 ∈ B q.1 := fun q hq => (Finset.mem_filter.mp hq).2
  have hWcard : (W.card : ℝ) ≤ 4 * n := by
    have h1 : W ⊆ Finset.univ.biUnion (fun i => (B i).image (fun p => (i, p))) := by
      intro q hq
      exact Finset.mem_biUnion.mpr ⟨q.1, Finset.mem_univ _,
        Finset.mem_image.mpr ⟨q.2, hWB q hq, rfl⟩⟩
    have h2 : W.card ≤ 4 * n := by
      calc W.card ≤ (Finset.univ.biUnion (fun i => (B i).image (fun p => (i, p)))).card :=
            Finset.card_le_card h1
        _ ≤ ∑ i : Fin 4, ((B i).image (fun p => (i, p))).card := Finset.card_biUnion_le
        _ ≤ ∑ _i : Fin 4, n := Finset.sum_le_sum (fun i _ => Finset.card_image_le.trans (hB i))
        _ = 4 * n := by simp
    exact_mod_cast h2
  have ht : 0 ≤ ε / 8 * n := by positivity
  obtain ⟨V, hVW, F, hFE, hcard, hclose, hdeg⟩ := OMA.E2P.prune inc (ε / 8 * n) ht W E
  let C : Fin 4 → Finset ℝ² := fun i => (V.filter (fun q => q.1 = i)).image Prod.snd
  have hmemC : ∀ i p, p ∈ C i ↔ (i, p) ∈ V := by
    intro i p
    constructor
    · intro h
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hqV, rfl⟩ := Finset.mem_filter.mp hq
      exact hqV
    · intro h
      exact Finset.mem_image.mpr ⟨(i, p), Finset.mem_filter.mpr ⟨h, rfl⟩, rfl⟩
  refine ⟨C, F, hFE, ?_, ?_, ?_, ?_⟩
  · intro i p hp
    exact hWB (i, p) (hVW ((hmemC i p).mp hp))
  · have hn0 : (0 : ℝ) ≤ n := by positivity
    have : ε / 8 * n * W.card ≤ ε / 8 * n * (4 * n) := mul_le_mul_of_nonneg_left hWcard ht
    nlinarith
  · intro e he i
    obtain ⟨p, hpB, hp⟩ := hinc e (hFE he) i
    have hqW : (i, p) ∈ W := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hpB⟩⟩, hpB⟩
    exact ⟨p, (hmemC i p).mpr (hclose e he (i, p) hqW hp), hp⟩
  · intro i p hp
    exact hdeg (i, p) ((hmemC i p).mp hp)
