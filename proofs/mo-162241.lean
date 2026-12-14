import OMAStatements.S_mo_162241
open Finset

open OMA.S_mo_162241

namespace Proof_mo_162241

theorem main : 
    ∀ (m k : ℕ) (B : Fin k → Finset (Fin m)) (c : Fin k → ℕ),
    (∀ w : Fin m → ℕ, (∀ j, c j ≤ ∑ i ∈ B j, w i) → IdentityOptimal B w c) ∧
    (∀ (M d : ℕ), 1 ≤ M → (∀ j, 1 ≤ c j ∧ c j ≤ M) →
      (∀ j, d ≤ (B j).card) → (failures B c M).card ≤ k * 2 ^ (m - d)) := by
  classical
  intro m k B c
  have cert (w : Fin m → ℕ) (dom : ∀ j, c j ≤ ∑ i ∈ B j, w i) :
      IdentityOptimal B w c := by
    intro s x _ hx hf
    have scaled (i : Fin m) : (w i : ℝ) * s i +
        ∑ j, (if i ∈ B j then (w i : ℝ) * x j else 0) = w i := by
      simpa [mul_add, mul_sum, mul_ite] using congrArg ((w i : ℝ) * ·) (hf i)
    have per (j : Fin k) : (c j : ℝ) * x j ≤
        ∑ i, (if i ∈ B j then (w i : ℝ) * x j else 0) := by
      have bound : (c j : ℝ) ≤ ∑ i ∈ B j, (w i : ℝ) := by exact_mod_cast dom j
      simpa [sum_ite_mem, sum_mul] using mul_le_mul_of_nonneg_right bound (hx j)
    calc
      _ ≤ (∑ i, (w i : ℝ) * s i) +
          ∑ j, ∑ i, (if i ∈ B j then (w i : ℝ) * x j else 0) :=
        add_le_add (le_refl _) (sum_le_sum fun j _ => per j)
      _ = _ := by
        rw [sum_comm (s := (univ : Finset (Fin k))), ← sum_add_distrib]
        exact sum_congr rfl fun i _ => scaled i
  refine ⟨cert, ?_⟩
  intro M d _ hc hd
  let missed (j : Fin k) := ((univ : Finset (Fin m)) \ B j).powerset
  have sub : failures B c M ⊆ univ.biUnion missed := by
    intro H hH
    by_contra hn
    apply (mem_filter.mp hH).2
    apply cert
    intro j
    obtain ⟨i, hi, hH'⟩ : ∃ i ∈ B j, i ∈ H := by
      by_contra! nh
      apply hn
      apply mem_biUnion.mpr
      refine ⟨j, mem_univ _, mem_powerset.mpr ?_⟩
      intro i hi
      exact mem_sdiff.mpr ⟨mem_univ _, fun hb => nh i hb hi⟩
    calc
      c j ≤ M := (hc j).2
      _ = rowCost M H i := by simp [rowCost, hH']
      _ ≤ ∑ a ∈ B j, rowCost M H a := single_le_sum (fun a _ => Nat.zero_le _) hi
  calc
    _ ≤ (univ.biUnion missed).card := card_le_card sub
    _ ≤ ∑ j, (missed j).card := card_biUnion_le
    _ ≤ ∑ _j : Fin k, 2 ^ (m - d) := by
      apply sum_le_sum
      intro j _
      simp only [missed, card_powerset, card_sdiff_of_subset (subset_univ _),
        card_univ, Fintype.card_fin]
      exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left (hd j) _)
    _ = _ := by simp

end Proof_mo_162241

theorem OMA.solution : type_of% @OMA.S_mo_162241.main := Proof_mo_162241.main
