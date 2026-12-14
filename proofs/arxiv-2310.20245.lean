import OMAStatements.S_arxiv_2310_20245
import Mathlib

open OMA.S_arxiv_2310_20245 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2310_20245.main := by
  intro V D K E _ _ t b inside residual incident supported bounded
  constructor
  · rintro ⟨d, star, hsum, hF⟩
    choose F hFne _ hFeq using hF
    refine ⟨d, F, hFne, fun v => ?_⟩
    rw [← hsum v]
    congr 1
    exact Finset.sum_congr rfl (fun k _ => hFeq k v)
  · rintro ⟨d, F, hFne, hsum⟩
    have hle : ∀ k v, degree (incident k) (F k) v ≤ b v := by
      intro k v
      rw [← hsum v]
      have := Finset.single_le_sum (f := fun k => degree (incident k) (F k) v)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
      omega
    have hstar : ∀ k v, starDegree (inside k)
        (fun w => Finset.univ.filter (fun i : Fin t => (i : ℕ) < degree (incident k) (F k) w.1)) v
          = degree (incident k) (F k) v := by
      intro k v
      unfold starDegree
      split_ifs with h
      · rw [Fin.card_filter_val_lt]
        exact min_eq_right ((hle k v).trans (bounded v))
      · symm
        unfold degree
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro e _ he
        exact h (supported k e v he)
    refine ⟨d, fun k w => Finset.univ.filter
      (fun i : Fin t => (i : ℕ) < degree (incident k) (F k) w.1), fun v => ?_, fun k => ?_⟩
    · rw [← hsum v]
      congr 1
      exact Finset.sum_congr rfl (fun k _ => hstar k v)
    · exact ⟨F k, hFne k, hle k, fun v => (hstar k v).symm⟩
