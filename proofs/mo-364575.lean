import OMAStatements.S_mo_364575
import Mathlib

namespace OMA.Sol364575

open OMA.S_mo_364575
open scoped Pointwise

def G0 : Fam := fun n => {n}
def H0 : Fam := fun m => if m = 0 then Set.univ else ∅

theorem strongG : Strong G0 := by
  refine ⟨rfl, fun a b => ?_⟩
  change ({a} : Set ℤ) + {b} = {a + b}
  exact Set.singleton_add_singleton

theorem laxH : Lax H0 := by
  refine ⟨?_, fun a b => ?_⟩
  · change (0 : ℤ) ∈ (if (0 : ℤ) = 0 then Set.univ else ∅)
    rw [if_pos rfl]
    exact Set.mem_univ _
  · intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Set.mem_add.mp hx
    by_cases ha : a = 0
    · by_cases hb : b = 0
      · change y + z ∈ (if a + b = 0 then Set.univ else ∅)
        rw [if_pos (by omega)]
        exact Set.mem_univ _
      · change z ∈ (if b = 0 then Set.univ else ∅) at hz
        rw [if_neg hb] at hz
        exact absurd hz (Set.notMem_empty _)
    · change y ∈ (if a = 0 then Set.univ else ∅) at hy
      rw [if_neg ha] at hy
      exact absurd hy (Set.notMem_empty _)

theorem sol : ∃ (f : ℤ →+ ℤ) (G H : Fam),
    Strong G ∧ Lan Lax f G H ∧ ¬ Strong H ∧ ¬ ∃ K, Lan Strong f G K := by
  refine ⟨0, G0, H0, strongG, ⟨laxH, ?_, ?_⟩, ?_, ?_⟩
  · intro n x _
    change x ∈ (if (0 : ℤ) = 0 then Set.univ else ∅)
    rw [if_pos rfl]
    exact Set.mem_univ _
  · intro K _ hK m x hx
    by_cases hm : m = 0
    · subst hm
      have : x ∈ K ((0 : ℤ →+ ℤ) x) := hK x (Set.mem_singleton x)
      exact this
    · change x ∈ (if m = 0 then Set.univ else ∅) at hx
      rw [if_neg hm] at hx
      exact absurd hx (Set.notMem_empty _)
  · rintro ⟨h0, -⟩
    have h1 : (1 : ℤ) ∈ H0 0 := by
      change (1 : ℤ) ∈ (if (0 : ℤ) = 0 then Set.univ else ∅)
      rw [if_pos rfl]
      exact Set.mem_univ _
    rw [h0] at h1
    exact absurd (Set.mem_singleton_iff.mp h1) (by decide)
  · rintro ⟨K, ⟨h0, -⟩, hK, -⟩
    have h1 : (1 : ℤ) ∈ K ((0 : ℤ →+ ℤ) 1) := hK 1 (Set.mem_singleton 1)
    change (1 : ℤ) ∈ K 0 at h1
    rw [h0] at h1
    exact absurd (Set.mem_singleton_iff.mp h1) (by decide)

end OMA.Sol364575

theorem OMA.solution : type_of% @OMA.S_mo_364575.main := OMA.Sol364575.sol
