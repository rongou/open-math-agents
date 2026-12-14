import OMAStatements.S_mo_160506
import Mathlib

-- Credit: @pankajarm

namespace OMA.Sol160

theorem key (p : ℕ) [Fact p.Prime] (n : ℕ) (χ : Fin n → (ℚ_[p]ˣ →* ℤ_[p]ˣ))
    (w : Equiv.Perm (Fin n)) (h : ∀ t : Fin n → ℚ_[p]ˣ, ∏ i, χ i (t (w i)) = ∏ i, χ i (t i))
    (k : Fin n) (x : ℚ_[p]ˣ) : χ (w.symm k) x = χ k x := by
  classical
  have := h (Pi.mulSingle k x)
  have e1 : ∏ i, χ i ((Pi.mulSingle k x : Fin n → ℚ_[p]ˣ) (w i)) = χ (w.symm k) x := by
    rw [Finset.prod_eq_single (w.symm k)]
    · simp
    · intro b _ hb
      have : w b ≠ k := by
        intro hh; apply hb; rw [← hh]; simp
      simp [Pi.mulSingle_eq_of_ne this]
    · simp
  have e2 : ∏ i, χ i ((Pi.mulSingle k x : Fin n → ℚ_[p]ˣ) i) = χ k x := by
    rw [Finset.prod_eq_single k]
    · simp
    · intro b _ hb
      simp [Pi.mulSingle_eq_of_ne hb]
    · simp
  rw [← e1, ← e2]; exact this

end OMA.Sol160
theorem OMA.solution : type_of% @OMA.S_mo_160506.main := by
  intro p _ n χ _ hne w
  constructor
  · intro h
    refine Equiv.ext fun k => ?_
    by_contra hk
    have hk' : w.symm k ≠ k := by
      intro e; apply hk; conv_lhs => rw [← e]
      simp
    obtain ⟨x, hx⟩ := hne (w.symm k) k hk'
    apply hx
    rw [OMA.Sol160.key p n χ w h k x]; simp
  · rintro rfl t
    simp
