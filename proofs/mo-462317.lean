import OMAStatements.S_mo_462317
import Mathlib

/-!
In a distributive lattice, `a = a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c) = a ⊓ c ≤ c`. For integers with
`gcd a b = 1`, `a ∣ b * c` gives `a ∣ c`, and `c` divides `lcm b c`, which divides `b * c`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_462317.main := by
  constructor
  · intro L _ _ a b c hab hle
    have h1 : a = a ⊓ (b ⊔ c) := (inf_eq_left.mpr hle).symm
    rw [inf_sup_left, hab, bot_sup_eq] at h1
    calc a = a ⊓ c := h1
      _ ≤ c := inf_le_right
  · intro a b c h
    have key : a ∣ b * c → a ∣ c := fun h2 => Int.dvd_of_dvd_mul_right_of_gcd_one h2 h
    have h3 : c ∣ ((Int.lcm b c : ℕ) : ℤ) := by
      rw [Int.coe_lcm]
      exact dvd_lcm_right b c
    have h4 : ((Int.lcm b c : ℕ) : ℤ) ∣ b * c := by
      rw [Int.coe_lcm]
      exact lcm_dvd (dvd_mul_right b c) (dvd_mul_left c b)
    exact ⟨⟨fun h2 => (key h2).trans h3, fun h2 => h2.trans h4⟩, key⟩
