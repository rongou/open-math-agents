import OMAStatements.S_mo_134577
import Mathlib

open OMA.S_mo_134577

lemma OMA.P_mo_134577.card_eq {n : ℕ} (f g : (Fin n → ℕ) → ℕ)
    (h : (partitions n).val.map f = (partitions n).val.map g) (k : ℕ) :
    ((partitions n).filter fun a => f a = k).card =
      ((partitions n).filter fun a => g a = k).card := by
  have hf : ((partitions n).filter fun a => f a = k).card =
      Multiset.countP (fun x => x = k) ((partitions n).val.map f) := by
    rw [Multiset.countP_map, Finset.card_def, Finset.filter_val]
  have hg : ((partitions n).filter fun a => g a = k).card =
      Multiset.countP (fun x => x = k) ((partitions n).val.map g) := by
    rw [Multiset.countP_map, Finset.card_def, Finset.filter_val]
  rw [hf, hg, h]

open OMA.P_mo_134577 in
theorem OMA.solution : type_of% @OMA.S_mo_134577.main := by
  intro n hn k
  interval_cases n <;>
    exact ⟨OMA.P_mo_134577.card_eq _ _ (by decide +kernel) k,
      OMA.P_mo_134577.card_eq _ _ (by decide +kernel) k⟩
