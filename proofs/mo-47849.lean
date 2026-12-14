import OMAStatements.S_mo_47849
import Mathlib

namespace Counter47849
open OMA.S_mo_47849
private noncomputable def A (x : ℝ × ℝ) := x.1 + 2*x.2 - 3/2
private noncomputable def B (x : ℝ × ℝ) := x.2 - 1/2
private noncomputable def F (x : ℝ × ℝ) := -(A x ^ 2 + B x ^ 2)
private noncomputable def m : ℝ × ℝ := (1/2,1/2)
private theorem sep {x y : ℝ × ℝ} (h : x ≠ y) : 0 < (A x - A y)^2 + (B x - B y)^2 := by
  by_contra! hn
  have h₁ : A x - A y = 0 := by nlinarith [sq_nonneg (B x - B y)]
  have h₂ : B x - B y = 0 := by nlinarith [sq_nonneg (A x - A y)]
  unfold A B at *
  exact h (Prod.ext (by linarith) (by linarith))
private theorem cv (c : ℝ) : StrictConvex ℝ {x | c ≤ F x} := by
  intro x hx y hy h a b ha hb hab
  change c ≤ F x at hx
  change c ≤ F y at hy
  refine mem_interior.mpr ⟨{z | c < F z}, fun z hz => (show c ≤ F z from (show c < F z from hz).le), isOpen_lt continuous_const (by unfold F A B; fun_prop), ?_⟩
  change c < F (a • x + b • y)
  have e : F (a • x + b • y) = a*F x + b*F y + a*b*((A x-A y)^2+(B x-B y)^2) := by
    obtain rfl : b = 1-a := by linarith
    simp [F,A,B, smul_eq_mul] <;> ring
  rw [e]
  nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hx), mul_nonneg hb.le (sub_nonneg.mpr hy), mul_pos (mul_pos ha hb) (sep h), congrArg (fun t : ℝ => t*c) hab]
private theorem reg (x : ℝ × ℝ) (hx : x ≠ m) : fderiv ℝ F x ≠ 0 := by
  have hA := (((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).add ((hasFDerivAt_snd (𝕜 := ℝ) (p := x)).const_mul 2)).sub_const (3/2)).pow 2
  have hB := ((hasFDerivAt_snd (𝕜 := ℝ) (p := x)).sub_const (1/2)).pow 2
  intro hz
  rw [show fderiv ℝ F x = _ from ((hA.add hB).neg).fderiv] at hz
  have h₁ := DFunLike.congr_fun hz ((1,0) : ℝ × ℝ)
  have h₂ := DFunLike.congr_fun hz ((0,1) : ℝ × ℝ)
  norm_num at h₁ h₂
  exact hx (Prod.ext (by dsimp [m]; linarith) (by dsimp [m]; linarith))
private def state : ℕ → (ℤ × ℤ) × (ℤ × ℤ)
  | 0 => ((1,0),(2,0))
  | 1 => ((2,0),(2,1))
  | 2 => ((2,1),(1,1))
  | 3 => ((1,1),(0,1))
  | 4 => ((0,1),(0,0))
  | _ => ((0,0),(1,0))
private def w (k : ℕ) := state (k%6)
private theorem steps (k : ℕ) : IsStep 2 F (w k) (w (k+1)) := by
  unfold w
  rw [Nat.add_mod]
  have h := Nat.mod_lt k (by decide : 0 < 6)
  generalize k % 6 = r at *
  interval_cases r <;> norm_num [state,IsStep,dirs,inBox,toR,F,A,B,cwRank,Prod.sub_def,Prod.add_def, Prod.ext_iff, or_imp, forall_and]
end Counter47849

open Counter47849 OMA.S_mo_47849 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_47849.main) := by
  intro H
  have hm : ∀ q, q ≠ m → F q < F m := by
    intro q h
    have hp := sep h
    norm_num [F,A,B,m] at hp ⊢
    linarith
  obtain ⟨i,j,he,-⟩ := H 2 F m (by norm_num [m]) hm (by unfold F A B; fun_prop) reg cv w (by decide) steps 0 6 (by decide) (by rfl)
  have hmem (k : ℕ) : (w k).2 ∈ ({(i,j),(i+1,j),(i,j+1),(i+1,j+1)} : Set (ℤ × ℤ)) := by
    rw [← he]; exact ⟨k,Nat.zero_le _,rfl⟩
  have h₁ := hmem 0
  have h₂ := hmem 4
  norm_num [w,state,Prod.ext_iff] at h₁ h₂
  omega
