import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R2_H3_R2

/- References:
No external sources. The proof uses finite maximization in Mathlib.
-/

open Finset

namespace TripleDegreeCore

lemma extract {A B : Type*} [Fintype B] (R : A → B → Prop)
    [DecidableRel R] (T : Finset A) (d : ℝ) (hd : 0 ≤ d) :
    ∃ U ⊆ T, (T.card : ℝ) - d * Fintype.card B ≤ U.card ∧
      ∀ t ∈ U, ∀ b, R t b → d ≤ ((U.filter (fun u => R u b)).card : ℝ) := by
  classical
  let supp (U : Finset A) : Finset B := univ.filter (fun b => ∃ t ∈ U, R t b)
  let score (U : Finset A) : ℝ := U.card - d * (supp U).card
  obtain ⟨U, hU, hmax⟩ := exists_max_image T.powerset score
    ⟨T, mem_powerset.mpr (Subset.rfl)⟩
  have hUT := mem_powerset.mp hU
  refine ⟨U, hUT, ?_, ?_⟩
  · have h := hmax T (mem_powerset.mpr Subset.rfl)
    change (T.card : ℝ) - d * (supp T).card ≤ U.card - d * (supp U).card at h
    have hbound : ((supp T).card : ℝ) ≤ Fintype.card B := by
      exact_mod_cast (card_le_univ (supp T))
    have hpos : 0 ≤ d * ((supp U).card : ℝ) := by positivity
    linarith [mul_le_mul_of_nonneg_left hbound hd]
  · intro t ht b htb
    let V := U.filter (fun u => ¬ R u b)
    have hVU : V ⊆ U := filter_subset _ _
    have hsub : supp V ⊆ supp U := by
      intro c hc
      obtain ⟨u, hu, hr⟩ := (mem_filter.mp hc).2
      exact mem_filter.mpr ⟨mem_univ _, u, hVU hu, hr⟩
    have hmem : b ∈ supp U := mem_filter.mpr ⟨mem_univ _, t, ht, htb⟩
    have habs : b ∉ supp V := by
      intro hb
      obtain ⟨u, hu, hr⟩ := (mem_filter.mp hb).2
      exact (mem_filter.mp hu).2 hr
    have hlt : (supp V).card < (supp U).card := card_lt_card
      (hsub.ssubset_of_ne (fun he => habs (he ▸ hmem)))
    have hdrop : ((supp V).card : ℝ) + 1 ≤ (supp U).card := by
      exact_mod_cast (Nat.succ_le_of_lt hlt)
    have hsplit : ((U.filter (fun u => R u b)).card : ℝ) + V.card = U.card := by
      exact_mod_cast (card_filter_add_card_filter_not (s := U) (fun u => R u b))
    have h := hmax V (mem_powerset.mpr (hVU.trans hUT))
    change (V.card : ℝ) - d * (supp V).card ≤ U.card - d * (supp U).card at h
    linarith [mul_le_mul_of_nonneg_left hdrop hd]

end TripleDegreeCore

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R2_H3_R2.H3 := by
  classical
  intro η hη n S hS T hT
  let R (t : S × S × S) : S ⊕ (S ⊕ S) → Prop :=
    Sum.elim (fun x => t.1 = x) (Sum.elim (fun x => t.2.1 = x) (fun x => t.2.2 = x))
  let d := (η / 6) * (n : ℝ)
  have hd : 0 ≤ d := by dsimp [d]; positivity
  obtain ⟨U, hUT, hsize, hdeg⟩ := TripleDegreeCore.extract R T d hd
  refine ⟨U, hUT, ?_, ?_⟩
  · have hb : Fintype.card (S ⊕ (S ⊕ S)) ≤ 3 * n := by
      simp only [Fintype.card_sum, Fintype.card_coe]
      omega
    have hb' : (Fintype.card (S ⊕ (S ⊕ S)) : ℝ) ≤ 3 * (n : ℝ) := by exact_mod_cast hb
    have hcost := mul_le_mul_of_nonneg_left hb' hd
    dsimp only [d] at hsize hcost
    nlinarith only [hT, hsize, hcost]
  · intro t ht
    have degree (b : S ⊕ (S ⊕ S)) (hb : R t b) (p : (S × S × S) → Prop)
        [DecidablePred p] (hp : ∀ u, R u b ↔ p u) :
        d ≤ ((U.filter p).card : ℝ) := by
      have he : U.filter (fun u => R u b) = U.filter p := by
        ext u
        simp only [mem_filter]
        exact and_congr_right (fun _ => hp u)
      rw [← he]
      exact hdeg t ht b hb
    exact ⟨degree (.inl t.1) rfl _ (fun _ => Iff.rfl),
      degree (.inr (.inl t.2.1)) rfl _ (fun _ => Iff.rfl),
      degree (.inr (.inr t.2.2)) rfl _ (fun _ => Iff.rfl)⟩
