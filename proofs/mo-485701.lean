import OMAStatements.S_mo_485701
import Mathlib
open OMA.S_mo_485701
private theorem calcComp (q r a z : ℂ) (hq : q ≠ 0) (hr : r ≠ 0)
    (h : ∀ k : ℤ, 1-a*z*r^k ≠ 0) (c : ℤ) (p : Prop) [Decidable p]
    (hc : if p then c = 2 else c ∈ ({0,-1,-2,-3} : Finset ℤ))
    (hd : c ≤ -2 → r=q) : hj p c r q a z = r^c*(1-a*z/r^c)/(1-a*z*r^c) := by
  let f := fun k : ℤ => 1-a*z*r^k
  have hf (k : ℤ) : f k ≠ 0 := h k
  have hy (k : ℤ) : Y r (a*r^k) z = r*f (k-1)/f (k+1) := by
    simp [Y,f,zpow_sub₀ hr,zpow_add₀ hr,div_eq_mul_inv]; ring
  have y0 := hy 0
  have y1 := hy 1
  have ym1 := hy (-1)
  have y2 := hy 2
  have ym2 := hy (-2)
  norm_num [zpow_neg, ← div_eq_mul_inv] at y0 y1 ym1 y2 ym2
  change hj p c r q a z = r^c*(1-a*z/r^c)/f c
  rw [show 1-a*z/r^c = f (-c) by simp [f,zpow_neg,div_eq_mul_inv]]
  by_cases hp : p
  · simp [hp] at hc
    subst c
    simp [hj,hp,y1,ym1]
    field_simp [hf] <;> ring
  · simp [hp] at hc
    rcases hc with hc|hc|hc|hc <;> subst c
    all_goals try rw [← hd (by decide)]
    all_goals norm_num [hj,hp,y0,y1,ym1,y2,ym2,zpow_neg]
    all_goals field_simp [hf] <;> ring
theorem OMA.solution : type_of% @OMA.S_mo_485701.main := by
  intro I _ _ _ C d _ hdiag hoff hshort hsym q a z hq _ _ hreg i j
  dsimp only
  rw [hsym i j, zpow_mul, zpow_natCast]
  apply calcComp _ _ _ _ hq (pow_ne_zero _ hq)
  · intro k
    simpa [zpow_mul] using hreg ((d j : ℤ)*k)
  · split <;> rename_i hh
    · subst j; exact hdiag i
    · exact hoff i j (Ne.symm hh)
  · intro hh
    simp [hshort i j hh]
