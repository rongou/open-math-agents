import OMAReductions.R_oeis_a279141_R1_H1_R1

/-! For the unbounded dark-cell step of @braklouis's reduction, the first
eligible time at x = 8j+7 is x+34. All later eligible times at that exact
site are obtained by repeatedly advancing three stages. -/
namespace OMA.R_oeis_a279141_R1_H1_R1_H2_R1
open OMA.S_oeis_a279141

/-- The first dark cell at each eligible horizontal position. -/
def H1 : Prop := ∀ j : ℕ, cell 137 (8*j+41) (8*(j:ℤ)+7) 1 = false

/-- Once dark at an eligible time, the same site is dark three stages later. -/
def H2 : Prop := ∀ j h : ℕ,
    cell 137 (8*j+41+3*h) (8*(j:ℤ)+7) 1 = false →
    cell 137 (8*j+44+3*h) (8*(j:ℤ)+7) 1 = false

/-- The congruence and depth condition give a unique progression of times
for each position; in particular depths 32 and 33 are never eligible. -/
theorem coordinates {t : ℕ} {x : ℤ} (hx : 3 ≤ x) (hd : x+32 ≤ (t:ℤ))
    (hr : (x+8*(t:ℤ)+1)%24=0) :
    ∃ j h : ℕ, x = 8*(j:ℤ)+7 ∧ t = 8*j+41+3*h := by
  obtain ⟨m, hm⟩ := Int.dvd_of_emod_eq_zero hr
  let j := (3*m - (t:ℤ) - 1).toNat
  have hj : (j:ℤ) = 3*m - (t:ℤ) - 1 := Int.toNat_of_nonneg (by omega)
  let h := (m-3*(j:ℤ)-14).toNat
  have hh : (h:ℤ) = m-3*(j:ℤ)-14 := Int.toNat_of_nonneg (by omega)
  exact ⟨j, h, by omega, by omega⟩

theorem main : H1 → H2 → OMA.R_oeis_a279141_R1_H1_R1.H2 := by
  intro seed advance t x _ht hx hd hres
  obtain ⟨j, h, rfl, rfl⟩ := coordinates hx hd hres
  clear _ht hx hd hres
  induction h with
  | zero => simpa using seed j
  | succ h ih =>
    simpa only [show 8*j+41+3*(h+1) = 8*j+44+3*h by omega] using advance j h ih

end OMA.R_oeis_a279141_R1_H1_R1_H2_R1
