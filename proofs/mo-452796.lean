import OMAStatements.S_mo_452796
import Mathlib

open OMA.S_mo_452796

private lemma select_spec (p : List ℤ) (qs : List (List ℤ)) (best : List ℤ)
    (hb : best.Perm p) (hq : ∀ q ∈ qs, q.Perm p) :
    (selectBest p.length best qs).Perm p ∧
      score best ≤ score (selectBest p.length best qs) ∧
      ∀ q ∈ qs, score q ≤ score (selectBest p.length best qs) := by
  induction qs generalizing best with
  | nil => simp [selectBest, hb]
  | cons q qs ih =>
    obtain ⟨hq0, ht⟩ := List.forall_mem_cons.mp hq
    simp only [selectBest]
    split
    next h =>
      exact ⟨hb, le_rfl, fun z hz => (le_trans (List.toFinset_card_le _) (by simp [List.length_zipWith])).trans ((hq z hz).length_eq ▸ h)⟩
    next _ =>
      by_cases h : score best < score q
      · simp only [if_pos h]
        obtain ⟨hp, hm, hr⟩ := ih q hq0 ht
        exact ⟨hp, h.le.trans hm, List.forall_mem_cons.mpr ⟨hm, hr⟩⟩
      · simp only [if_neg h]
        obtain ⟨hp, hm, hr⟩ := ih best hb ht
        exact ⟨hp, hm, List.forall_mem_cons.mpr ⟨(le_of_not_gt h).trans hm, hr⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_452796.main := by
  intro p
  obtain ⟨hp, _, hm⟩ := select_spec p p.permutations p (.refl _)
    (fun _ h => List.mem_permutations.mp h)
  exact ⟨hp, fun q h => hm q (List.mem_permutations.mpr h)⟩
