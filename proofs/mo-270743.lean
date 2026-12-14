import OMAStatements.S_mo_270743
import Mathlib

namespace MO270743
open Finset Matrix OMA.S_mo_270743

lemma topk {n : ℕ} (d : Fin n → ℝ) (k : ℕ) (hk : k ≤ n) :
    ∃ S : Finset (Fin n), S.card = k ∧ (∀ i ∈ S, ∀ j ∉ S, d j ≤ d i) ∧
      ∀ T : Finset (Fin n), T.card = k → ∑ i ∈ T, d i ≤ ∑ i ∈ S, d i := by
  have hne : (powersetCard k (univ : Finset (Fin n))).Nonempty := by
    rw [powersetCard_nonempty]
    simpa using hk
  obtain ⟨S, hS, hmax⟩ :=
    exists_max_image _ (fun S => ∑ i ∈ S, d i) hne
  rw [mem_powersetCard] at hS
  refine ⟨S, hS.2, ?_, ?_⟩
  · intro i hi j hj
    by_contra hlt
    have hlt' := lt_of_not_ge hlt
    have hjS : j ∉ S.erase i := fun h => hj (mem_of_mem_erase h)
    have hcard : (insert j (S.erase i)).card = k := by
      rw [card_insert_of_notMem hjS, card_erase_of_mem hi, hS.2]
      have hpos : 0 < S.card := card_pos.mpr ⟨i, hi⟩
      omega
    have hmem := mem_powersetCard.mpr ⟨subset_univ _, hcard⟩
    have h1 : ∑ x ∈ insert j (S.erase i), d x ≤ ∑ x ∈ S, d x := hmax _ hmem
    rw [sum_insert hjS] at h1
    have h2 := add_sum_erase S d hi
    linarith
  · intro T hT
    have hmem := mem_powersetCard.mpr ⟨subset_univ _, hT⟩
    exact hmax T hmem

lemma row_eq {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (S : Finset (Fin n)) (i : Fin n) :
    rowEnergy (A - retain A S) i = if i ∈ S then 0 else rowEnergy A i := by
  unfold rowEnergy retain
  by_cases h : i ∈ S <;> simp [h]

lemma frob_eq {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (S : Finset (Fin n)) :
    squaredFrobenius (A - retain A S) = (∑ i, rowEnergy A i) - ∑ i ∈ S, rowEnergy A i := by
  rw [eq_sub_iff_add_eq]
  simp [squaredFrobenius, row_eq, sum_ite, filter_not]

end MO270743
open MO270743

theorem OMA.solution : type_of% @OMA.S_mo_270743.main := by
  intro n m s _ hs A
  obtain ⟨S, hcard, htop, hmax⟩ := topk (fun i => OMA.S_mo_270743.rowEnergy A i) s hs
  refine ⟨S, hcard, htop, ?_⟩
  intro T hT
  rw [frob_eq, frob_eq]
  have := hmax T hT
  linarith

