import OMAReductions.R_mo_210576_R1
import Mathlib
-- Credit: @LordMike

/-! Cut the Hamiltonian path into the consecutive triples `f (3j), f (3j+1), f (3j+2)`. -/

theorem OMA.solution : OMA.R_mo_210576_R1.H1 := by
  intro V _ G hdiv hf
  obtain ⟨f, huniq, hadj⟩ := hf
  obtain ⟨m, hm⟩ := hdiv
  set n := Fintype.card V with hn
  -- indices are unique
  have hinj : ∀ i j : ℕ, i < n → j < n → f i = f j → i = j := by
    intro i j hi hj hij
    obtain ⟨k, _, hk⟩ := huniq (f i)
    exact (hk i ⟨hi, rfl⟩).trans (hk j ⟨hj, hij.symm⟩).symm
  refine ⟨{t | ∃ j : ℕ, 3 * j + 2 < n ∧ t = (f (3 * j), f (3 * j + 1), f (3 * j + 2))}, ?_, ?_⟩
  · rintro t ⟨j, hj, rfl⟩
    refine ⟨hadj _ (by omega), hadj _ (by omega), fun h => ?_⟩
    have := hinj _ _ (by omega) hj h
    omega
  · intro v
    obtain ⟨i, ⟨hi, hfi⟩, _⟩ := huniq v
    refine ⟨(f (3 * (i / 3)), f (3 * (i / 3) + 1), f (3 * (i / 3) + 2)),
      ⟨⟨i / 3, by omega, rfl⟩, ?_⟩, ?_⟩
    · have : i = 3 * (i / 3) ∨ i = 3 * (i / 3) + 1 ∨ i = 3 * (i / 3) + 2 := by omega
      rcases this with h | h | h
      · left; rw [← hfi, ← h]
      · right; left; rw [← hfi, ← h]
      · right; right; rw [← hfi, ← h]
    · rintro t ⟨⟨j, hj, rfl⟩, hv⟩
      have hji : j = i / 3 := by
        rcases hv with h | h | h <;> have := hinj _ _ hi (by omega) (hfi.trans h) <;> omega
      rw [hji]

