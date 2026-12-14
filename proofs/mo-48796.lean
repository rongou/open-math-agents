import OMAStatements.S_mo_48796
import Mathlib

open OMA.S_mo_48796

theorem OMA.solution : type_of% @OMA.S_mo_48796.main := by
  intro a f g init rec first refl
  have anti (n : ℕ) : ∀ k : ℤ, a (n+1) ((n:ℤ)+1-k) = -a (n+1) k := by
    induction n with
    | zero =>
      intro k
      simp [rec 0, init, first]
      split_ifs <;> simp_all <;> ring_nf at * <;> omega
    | succ n ih =>
      intro k
      rw [rec (n+1), rec (n+1), refl, refl]
      push_cast
      rw [show (n:ℤ)+1+1-k = (n:ℤ)+1-(k-1) by ring,
          ih (k-1), show (n:ℤ)+1-(k-1)-1 = (n:ℤ)+1-k by ring, ih k]
      ring_nf
  intro n
  have hh := Equiv.sum_comp (@Fin.revPerm (n+2)) (fun j : Fin (n+2) => a (n+1) (j.val : ℤ))
  have term (j : Fin (n+2)) : a (n+1) ((Fin.revPerm j).val : ℤ) = -a (n+1) (j.val : ℤ) := by
    convert anti n j.val using 2
    change ((n+2-(j.val+1) : ℕ) : ℤ) = _
    omega
  simp only [term, Finset.sum_neg_distrib] at hh
  linarith
