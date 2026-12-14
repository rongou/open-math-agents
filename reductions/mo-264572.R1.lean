import OMAStatements.S_mo_264572
import Mathlib

/-! Split Galperin’s conjecture at the scaled threshold one. The arctangent correction
lies between t and π*t/3 for t = 10^(-N) and N ≥ 1. H1 handles complete carry blocks;
H2 isolates the smaller interval above them. Galperin's Playing Pool with π uses the
limiting coefficient 1/3 and gives a coarser long-run criterion, also discussed in
Tabachnikov's Geometry and Billiards, Section 1.1. -/

namespace OMA.R_mo_264572_R1

open Real Set

private theorem lower_arctan {t : ℝ} (ht : 0 < t) :
    3 * t / (3 + t ^ 2) < arctan t := by
  let g (x : ℝ) := arctan x - 3 * x / (3 + x ^ 2)
  have hcont : Continuous g := by
    dsimp [g]
    exact continuous_arctan.sub
      ((continuous_const.mul continuous_id).div (by fun_prop) (fun _ => by positivity))
  have hmono : StrictMonoOn g (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0) hcont.continuousOn
    intro x hx
    have hx' : 0 < x := by simpa [interior_Ici] using hx
    have hd : HasDerivAt g
        (1 / (1 + x ^ 2) - (3 * (3 + x ^ 2) - 3 * x * (2 * x)) / (3 + x ^ 2)^2) x := by
      have hnum : HasDerivAt (fun y : ℝ => 3 * y) 3 x := by
        simpa using (hasDerivAt_id x).const_mul (3 : ℝ)
      have hden : HasDerivAt (fun y : ℝ => 3 + y^2) (2*x) x := by
        simpa using ((hasDerivAt_id x).pow 2).const_add (3 : ℝ)
      exact (hasDerivAt_arctan x).sub (hnum.div hden (by positivity))
    rw [hd.deriv]
    have h₁ : 0 < 1 + x^2 := by positivity
    have h₂ : 0 < 3 + x^2 := by positivity
    rw [div_sub_div _ _ h₁.ne' (pow_ne_zero 2 h₂.ne')]
    apply div_pos _ (by positivity)
    have hnum : 1 * (3 + x^2)^2 - (1+x^2)*(3*(3+x^2) - 3*x*(2*x)) = 4*x^4 := by ring
    rw [hnum]
    positivity
  have h := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht.le) ht
  simpa [g, sub_pos] using h

private theorem upper_arctan {t : ℝ} (ht : 0 < t) :
    arctan t < t - t^3/3 + t^5/5 := by
  let g (x : ℝ) := x - x^3/3 + x^5/5 - arctan x
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hmono : StrictMonoOn g (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0) hg.continuousOn
    intro x hx
    have hx' : 0 < x := by simpa [interior_Ici] using hx
    have h3 : HasDerivAt (fun y : ℝ => y^3/3) (x^2) x := by
      have he := ((hasDerivAt_id x).pow 3).div_const (3 : ℝ)
      change HasDerivAt (fun y : ℝ => y^3/3) ((3 : ℝ)*x^2*1/3) x at he
      have hs : (3 : ℝ)*x^2*1/3 = x^2 := by ring
      rwa [hs] at he
    have h5 : HasDerivAt (fun y : ℝ => y^5/5) (x^4) x := by
      have he := ((hasDerivAt_id x).pow 5).div_const (5 : ℝ)
      change HasDerivAt (fun y : ℝ => y^5/5) ((5 : ℝ)*x^4*1/5) x at he
      have hs : (5 : ℝ)*x^4*1/5 = x^4 := by ring
      rwa [hs] at he
    have hd : HasDerivAt g (1 - x^2 + x^4 - 1/(1+x^2)) x :=
      (((hasDerivAt_id x).sub h3).add h5).sub (hasDerivAt_arctan x)
    rw [hd.deriv]
    have he : 1 - x^2 + x^4 - 1/(1+x^2) = x^6/(1+x^2) := by
      have hn : 1 + x^2 ≠ 0 := by positivity
      field_simp
      ring
    rw [he]
    positivity
  have h := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht.le) ht
  simpa [g, sub_pos] using h

theorem correction_bounds {t : ℝ} (ht : 0 < t) (hsmall : t ≤ 1/10) :
    t < Real.pi / arctan t - Real.pi / t ∧
      Real.pi / arctan t - Real.pi / t < Real.pi * t / 3 := by
  have ha : 0 < arctan t := arctan_pos.mpr ht
  have he : Real.pi / arctan t - Real.pi / t =
      Real.pi * (t - arctan t) / (arctan t * t) := by
    field_simp
  rw [he]
  constructor
  · apply (lt_div_iff₀ (mul_pos ha ht)).mpr
    have hu := upper_arctan ht
    have ht2 : t^2 ≤ 1/100 := by nlinarith [mul_nonneg ht.le (show 0 ≤ 1/10 - t by linarith)]
    have hbound : t^5 ≤ t^3 / 100 := by
      nlinarith [mul_le_mul_of_nonneg_left ht2 (pow_nonneg ht.le 3)]
    have hlt : arctan t < t := by
      nlinarith [show 0 < t^3 by positivity]
    have hlow : (331 / 1000 : ℝ)*t^3 < t - arctan t := by nlinarith
    have hp : (1 : ℝ) < π * (331 / 1000) := by nlinarith [pi_gt_d2]
    have ht3 : 0 < t^3 := by positivity
    have ht3a : t^3 < π * (t - arctan t) := by
      calc
        t^3 < (π * (331 / 1000)) * t^3 := by nlinarith [mul_lt_mul_of_pos_right hp ht3]
        _ < π * (t - arctan t) := by nlinarith [mul_lt_mul_of_pos_left hlow pi_pos]
    nlinarith [mul_lt_mul_of_pos_right hlt (show 0 < t^2 by positivity)]
  · apply (div_lt_iff₀ (mul_pos ha ht)).mpr
    have h := (div_lt_iff₀ (show 0 < 3+t^2 by positivity)).mp (lower_arctan ht)
    have h' := mul_lt_mul_of_pos_left h pi_pos
    nlinarith

theorem gap_condition (A B : ℝ) (h : A ≤ B) :
    ⌊B⌋ = ⌊A⌋ ↔ B < (⌊A⌋ : ℝ) + 1 := by
  constructor
  · intro e
    exact (Int.floor_eq_iff.mp e).2
  · intro hB
    exact Int.floor_eq_iff.mpr ⟨(Int.floor_le A).trans h,hB⟩


/-- Large denominator powers of ten admit no upper approximation with scaled gap at most one. -/
def H1 : Prop :=
  ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ m : ℤ,
    let t := 1 / (10 : ℝ)^N
    0 < (m : ℝ) - Real.pi / t → t < (m : ℝ) - Real.pi / t

/-- Large denominator powers of ten admit no upper approximation in the transition interval. -/
def H2 : Prop :=
  ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ m : ℤ,
    let t := 1 / (10 : ℝ)^N
    ¬ (t < (m : ℝ) - Real.pi / t ∧ (m : ℝ) - Real.pi / t < Real.pi*t/3)

theorem main : H1 → H2 → type_of% @OMA.S_mo_264572.main := by
  intro h₁ h₂
  obtain ⟨N₁, hn₁⟩ := h₁
  obtain ⟨N₂, hn₂⟩ := h₂
  refine ⟨max (max N₁ N₂) 1, fun N hN => ?_⟩
  have hN₁ : N₁ ≤ N := by omega
  have hN₂ : N₂ ≤ N := by omega
  have hN₀ : 1 ≤ N := by omega
  let t := 1 / (10 : ℝ)^N
  have ht : 0 < t := by dsimp [t]; positivity
  have hsmall : t ≤ 1 / 10 := by
    have hq : (10 : ℝ) ≤ 10^N := by
      simpa only [pow_one] using pow_le_pow_right₀ (show (1:ℝ) ≤ 10 by norm_num) hN₀
    dsimp [t]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hq
  have hb := correction_bounds ht hsmall
  let m : ℤ := ⌊Real.pi/t⌋ + 1
  have hp : 0 < (m : ℝ) - Real.pi/t := by
    simp [m, sub_pos, Int.lt_floor_add_one]
  have lower : t < (m : ℝ) - Real.pi/t := hn₁ N hN₁ m hp
  have upper : Real.pi*t/3 ≤ (m : ℝ) - Real.pi/t := by
    exact le_of_not_gt (fun hv => hn₂ N hN₂ m ⟨lower, hv⟩)
  change ⌊Real.pi / arctan t⌋ = ⌊Real.pi / t⌋
  apply (gap_condition _ _ (by linarith [hb.1])).mpr
  have hs : Real.pi / arctan t < (m : ℝ) := by linarith [hb.2]
  simpa [m] using hs

end OMA.R_mo_264572_R1
