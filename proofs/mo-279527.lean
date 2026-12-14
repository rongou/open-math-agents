import OMAStatements.S_mo_279527
import Mathlib

-- Credit: @yhay81 (statement), @kent234535 (merged proof #217283).
-- Use one base-case identity for every pile and the same monotonicity bound
-- for both witnesses in the greedy induction.

open OMA.S_mo_279527 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_279527.main := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro w hw
    have h (b : Fin 4) : pileWeight w id b = w b := by
      unfold pileWeight
      rw [sum_eq_single b]
      · simp
      · intro x _ hne; simp [hne]
      · intro hb; exact False.elim (hb (mem_univ b))
    refine ⟨id, fun a b => ⟨b, rfl, ?_⟩⟩
    rw [h b, h a, sub_self]
    exact hw a
  | @succ k hk ih =>
    intro w hw
    let v : Fin k → ℝ := fun i => w i.castSucc
    obtain ⟨f, hf⟩ := ih v (fun i => hw i.castSucc)
    obtain ⟨m, -, hm⟩ := exists_min_image (univ : Finset (Fin 4))
      (pileWeight v f) univ_nonempty
    let g : Fin (k + 1) → Fin 4 := Fin.snoc f m
    have hp (b : Fin 4) : pileWeight w g b =
        pileWeight v f b + if m = b then w (Fin.last k) else 0 := by
      unfold pileWeight
      rw [Fin.sum_univ_castSucc]
      simp [g, v]
    have hge (a : Fin 4) : pileWeight v f a ≤ pileWeight w g a := by
      rw [hp a]
      split_ifs <;> linarith [hw (Fin.last k)]
    refine ⟨g, fun a b => ?_⟩
    by_cases h : b = m
    · subst b
      refine ⟨Fin.last k, by simp [g], ?_⟩
      rw [hp m, if_pos rfl, add_sub_cancel_right]
      exact (hm a (mem_univ a)).trans (hge a)
    · obtain ⟨c, hc, hle⟩ := hf a b
      refine ⟨c.castSucc, by simpa [g] using hc, ?_⟩
      rw [hp b, if_neg (Ne.symm h), add_zero]
      exact hle.trans (hge a)
