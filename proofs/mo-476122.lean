import OMAStatements.S_mo_476122
import Mathlib
namespace OMA.S_mo_476122

theorem vsi_mul (c : Int) : ∀ n (f : Fin n → Int),
    vecSumInt n (fun i => c * f i) = c * vecSumInt n f
  | 0, f => by simp [vecSumInt]
  | n + 1, f => by simp only [vecSumInt]; rw [vsi_mul c n]; ring

theorem vsi_nonneg : ∀ n (f : Fin n → Int), (∀ i, 0 ≤ f i) → 0 ≤ vecSumInt n f
  | 0, f, _ => by simp [vecSumInt]
  | n + 1, f, h => by
    simp only [vecSumInt]
    have := vsi_nonneg n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) (fun i => h _)
    have := h ⟨0, Nat.zero_lt_succ n⟩
    linarith

theorem vsi_zero : ∀ n (f : Fin n → Int), (∀ i, f i = 0) → vecSumInt n f = 0
  | 0, f, _ => by simp [vecSumInt]
  | n + 1, f, h => by
    simp only [vecSumInt]
    rw [vsi_zero n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) (fun i => h _), h]
    simp

theorem vsn_ge (c : Nat) : ∀ n (w : Fin n → Nat), (∀ i, c ≤ w i) → n * c ≤ vecSumNat n w
  | 0, w, _ => by simp
  | n + 1, w, h => by
    simp only [vecSumNat]
    have := vsn_ge c n (fun i => w ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) (fun i => h _)
    have := h ⟨0, Nat.zero_lt_succ n⟩
    rw [Nat.succ_mul]; omega

theorem vmin_le : ∀ n (w : Fin (n + 1) → Nat) (i : Fin (n + 1)), vecMinNat n w ≤ w i
  | 0, w, ⟨k, hk⟩ => by
    obtain rfl : k = 0 := by omega
    exact le_refl _
  | n + 1, w, ⟨k, hk⟩ => by
    simp only [vecMinNat]
    cases k with
    | zero => exact min_le_left _ _
    | succ k => exact le_trans (min_le_right _ _) (vmin_le n _ ⟨k, by omega⟩)

theorem vmin_ge (c : Nat) : ∀ n (w : Fin (n + 1) → Nat), (∀ i, c ≤ w i) → c ≤ vecMinNat n w
  | 0, w, h => by simp only [vecMinNat]; exact h _
  | n + 1, w, h => by
    simp only [vecMinNat]
    exact le_min (h _) (vmin_ge c n _ (fun i => h _))

theorem vsn_one : ∀ n, vecSumNat n (fun _ => 1) = n
  | 0 => rfl
  | n + 1 => by simp only [vecSumNat]; rw [vsn_one n]; omega

theorem vmin_one : ∀ n, vecMinNat n (fun _ => 1) = 1
  | 0 => rfl
  | n + 1 => by simp only [vecMinNat]; rw [vmin_one n]; rfl

theorem disc_bound (n : Nat) (w0 : Nat) (w : Fin (n + 1) → Nat) (hw : ∀ i, 1 ≤ w i) :
    (vecSumNat (n + 1) w : Int) - 2 * (vecMinNat n w : Int) - 1 ≤ weightedDiscrepancy n w0 w := by
  unfold weightedDiscrepancy hypersurfaceWeightMult
  have a := min_le_left (2 * w0) (4 * vecMinNat n w)
  have b := min_le_right (2 * w0) (4 * vecMinNat n w)
  generalize min (2 * w0) (4 * vecMinNat n w) = M at a b
  push_cast
  have a' : (M : Int) ≤ 2 * w0 := by exact_mod_cast a
  have b' : (M : Int) ≤ 4 * vecMinNat n w := by exact_mod_cast b
  linarith

end OMA.S_mo_476122

open OMA.S_mo_476122 in
/-- Weighted discrepancy bounds via sum ≥ (n+1)·min and min(a,b) ≤ (a+b)/2; the remaining parts are polynomial identities, nonnegativity of fourth powers, and a coefficient comparison at y0. -/
theorem OMA.solution : type_of% @OMA.S_mo_476122.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w0 w h0 hw
    have d := disc_bound 2 w0 w hw
    have s := vsn_ge (vecMinNat 2 w) 3 w (vmin_le 2 w)
    have m := vmin_ge 1 2 w hw
    have s' : (3 * vecMinNat 2 w : Int) ≤ (vecSumNat 3 w : Int) := by exact_mod_cast s
    push_cast at d
    have m' : (1 : Int) ≤ vecMinNat 2 w := by exact_mod_cast m
    linarith
  · simp [weightedDiscrepancy, hypersurfaceWeightMult, vsn_one, vmin_one]
  · intro n hn w0 w h0 hw
    have d := disc_bound n w0 w hw
    have s := vsn_ge (vecMinNat n w) (n + 1) w (vmin_le n w)
    have m := vmin_ge 1 n w hw
    have s' : ((n + 1 : Nat) * vecMinNat n w : Int) ≤ (vecSumNat (n + 1) w : Int) := by exact_mod_cast s
    push_cast at d s'
    have m' : (1 : Int) ≤ vecMinNat n w := by exact_mod_cast m
    have hn' : (3 : Int) ≤ n := by exact_mod_cast hn
    nlinarith
  · intro n
    simp only [weightedDiscrepancy, hypersurfaceWeightMult, vsn_one, vmin_one]
    push_cast; omega
  · intro n x0 x
    constructor
    · rintro ⟨_, h0, hi⟩
      refine ⟨by simp [df0] at h0; exact h0, fun i => ?_⟩
      have := hi i
      simp only [dfi, pow3] at this
      have : x i ^ 3 = 0 := by linarith [this]
      exact pow_eq_zero_iff (by norm_num) |>.mp this
    · rintro ⟨h0, hi⟩
      refine ⟨?_, by simp [df0, h0], fun i => by simp [dfi, pow3, hi i]⟩
      simp only [fEval, h0]
      rw [vsi_zero n _ (fun i => by simp [pow4, hi i])]
      simp
  · intro m y0 y1 yRest
    simp only [fEval, gEval, vecSumInt, blowupXRest, consVec]
    simp only [dite_true, Nat.add_one_ne_zero, dite_false, Nat.add_sub_cancel]
    have : (fun i : Fin m => pow4 (yRest ⟨i.val, by omega⟩ * y1)) =
        (fun i => (y1 * y1 * (y1 * y1)) * pow4 (yRest i)) := by
      funext i; simp [pow4]; ring
    rw [this, vsi_mul]; simp only [pow4]; ring
  · intro m yRest
    simp [gEval, dg0, dg1, dgRest]
  · intro c q r h
    have := congrFun (congrFun h 1) 0
    simp [Series2.add, Series2.mul, Series2.y0, Series2.y1, Series2.blowupEq,
      Series2.const, sumFin] at this
  · intro m t y1 yRest
    simp only [gEval, gNormEval]; ring
  · intro m t y1 yRest
    refine ⟨⟨t * y1, rfl⟩, fun i => ?_⟩
    by_cases h : i.val = 0
    · exact ⟨1, by simp [blowupXRest, consVec, h]⟩
    · exact ⟨yRest ⟨i.val - 1, by omega⟩, by simp [blowupXRest, consVec, h]⟩
  · intro m t yRest ⟨h, _, _⟩
    simp only [gNormEval] at h
    have := vsi_nonneg m (fun j => pow4 (yRest j))
      (fun j => by simp only [pow4]; nlinarith [mul_self_nonneg (yRest j * yRest j)])
    nlinarith [mul_self_nonneg t]
