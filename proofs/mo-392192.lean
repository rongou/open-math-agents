import OMAStatements.S_mo_392192
import Mathlib
-- Credit: @pankajarm

namespace OMA.X392192

open OMA.S_mo_392192

theorem pf_mul_one (F : PolarField) (a : F.K) : F.mul a F.one = a := by
  rw [F.mul_comm, F.one_mul]

theorem pf_add_zero (F : PolarField) (a : F.K) : F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

theorem pf_neg_add (F : PolarField) (a : F.K) : F.add (F.neg a) a = F.zero := by
  rw [F.add_comm, F.add_neg]

theorem pf_right_distrib (F : PolarField) (a b c : F.K) :
    F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

theorem pf_mul_zero (F : PolarField) (a : F.K) : F.mul a F.zero = F.zero := by
  have h : F.mul a F.zero = F.add (F.mul a F.zero) (F.mul a F.zero) := by
    rw [← F.left_distrib, F.zero_add]
  have h2 := congrArg (fun x => F.add x (F.neg (F.mul a F.zero))) h
  rw [F.add_neg, F.add_assoc, F.add_neg, pf_add_zero] at h2
  exact h2.symm

theorem pf_zero_mul (F : PolarField) (a : F.K) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm, pf_mul_zero]

instance pfZero (F : PolarField) : Zero F.K := ⟨F.zero⟩
instance pfOne (F : PolarField) : One F.K := ⟨F.one⟩
instance pfAdd (F : PolarField) : Add F.K := ⟨F.add⟩
instance pfMul (F : PolarField) : Mul F.K := ⟨F.mul⟩
instance pfNeg (F : PolarField) : Neg F.K := ⟨F.neg⟩
instance pfInv (F : PolarField) : Inv F.K := ⟨F.inv⟩

instance pfCommRing (F : PolarField) : CommRing F.K where
  add_assoc := F.add_assoc
  add_comm := F.add_comm
  zero_add := F.zero_add
  add_zero := pf_add_zero F
  neg_add_cancel := pf_neg_add F
  mul_assoc := F.mul_assoc
  mul_comm := F.mul_comm
  one_mul := F.one_mul
  mul_one := pf_mul_one F
  left_distrib := F.left_distrib
  right_distrib := pf_right_distrib F
  zero_mul := pf_zero_mul F
  mul_zero := pf_mul_zero F
  nsmul := nsmulRec
  zsmul := zsmulRec
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl

instance pfField (F : PolarField) : Field F.K :=
  { pfCommRing F with
    inv := F.inv
    mul_inv_cancel := F.mul_inv
    inv_zero := F.inv_zero
    exists_pair_ne := ⟨F.one, F.zero, F.one_ne_zero⟩
    nnqsmul := _
    nnqsmul_def := fun _ _ => rfl
    qsmul := _
    qsmul_def := fun _ _ => rfl }

theorem e_mul (F : PolarField) (a b : F.K) : F.mul a b = a * b := rfl
theorem e_add (F : PolarField) (a b : F.K) : F.add a b = a + b := rfl
theorem e_one (F : PolarField) : F.one = 1 := rfl
theorem e_zero (F : PolarField) : F.zero = 0 := rfl
theorem e_neg (F : PolarField) (a : F.K) : F.neg a = -a := rfl
theorem e_inv (F : PolarField) (a : F.K) : F.inv a = a⁻¹ := rfl

theorem e_npow (F : PolarField) (a : F.K) (n : ℕ) : npow F a n = a ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [npow, ih, pow_succ]; rfl

theorem e_zpow (F : PolarField) (a : F.K) (w : ℤ) : zpow F a w = a ^ w := by
  cases w with
  | ofNat n => rw [zpow, e_npow]; simp
  | negSucc n => rw [zpow, e_npow, zpow_negSucc]; rfl

theorem abs_ne (F : PolarField) (a : F.K) (h : a ≠ 0) : F.abs a ≠ 0 := F.abs_ne_zero a h

theorem sgn_ne (F : PolarField) (a : F.K) (h : a ≠ 0) : F.sgn a ≠ 0 := by
  intro h0
  have := F.sgn_sq a h
  rw [h0, e_mul, e_one] at this
  simp at this

theorem abs_sq (F : PolarField) (a : F.K) (h : a ≠ 0) : F.abs a ^ 2 = a ^ 2 := by
  have h1 := F.sgn_mul_abs a
  have h2 := F.sgn_sq a h
  rw [e_mul] at h1 h2
  rw [e_one] at h2
  have h3 : a ^ 2 = (F.sgn a * F.abs a) ^ 2 := by rw [h1]
  rw [h3]
  linear_combination (-(F.abs a) ^ 2) * h2

theorem part1 : ∀ (F : PolarField) (GG : DetGroup F) (w w1 w2 : Int) (A B : GG.G),
      densityChar GG w (GG.mul A B) = F.mul (densityChar GG w A) (densityChar GG w B) ∧
      orientChar GG (GG.mul A B) = F.mul (orientChar GG A) (orientChar GG B) ∧
      pseudoDensityChar GG w (GG.mul A B) =
        F.mul (pseudoDensityChar GG w A) (pseudoDensityChar GG w B) ∧
      detChar GG w (GG.mul A B) = F.mul (detChar GG w A) (detChar GG w B) ∧
      densityChar GG (w1 + w2) A = F.mul (densityChar GG w1 A) (densityChar GG w2 A) ∧
      F.mul (orientChar GG A) (orientChar GG A) = F.one ∧
      pseudoDensityChar GG 1 A = GG.det A ∧
      densityChar GG (2 * w) A = detChar GG (2 * w) A ∧
      pseudoDensityChar GG (2 * w + 1) A = detChar GG (2 * w + 1) A := by
  intro F GG w w1 w2 A B
  have hA : GG.det A ≠ 0 := GG.det_ne_zero A
  have hsA := F.sgn_mul_abs (GG.det A)
  have hsq := F.sgn_sq (GG.det A) hA
  have habs := abs_sq F (GG.det A) hA
  have haA := abs_ne F _ hA
  have hsm : ∀ a b : F.K, F.sgn (a * b) = F.sgn a * F.sgn b := F.sgn_mul
  have ham : ∀ a b : F.K, F.abs (a * b) = F.abs a * F.abs b := F.abs_mul
  simp only [densityChar, orientChar, pseudoDensityChar, detChar, e_zpow, GG.det_mul,
    e_mul, e_one, hsm, ham] at hA hsA hsq habs haA ⊢
  refine ⟨mul_zpow _ _ _, trivial, ?_, mul_zpow _ _ _, zpow_add₀ haA _ _, hsq, ?_, ?_, ?_⟩
  · rw [mul_zpow]; ring
  · simpa using hsA
  · rw [zpow_mul, zpow_mul, zpow_two, zpow_two, ← pow_two, ← pow_two, habs]
  · rw [zpow_add₀ haA, zpow_add₀ hA, zpow_mul, zpow_mul, zpow_two, zpow_two, ← pow_two,
      ← pow_two, habs, zpow_one, zpow_one]
    linear_combination (GG.det A ^ 2) ^ w * hsA

theorem part2 : ∀ (F : PolarField) (GG : DetGroup F) (Atl : AtlasCocycle GG) (χ : Char1D GG),
      (∀ s, IsChartSection Atl χ s →
        IsFrameEquiv Atl χ (chartToFrame Atl χ s) ∧
        ∀ i, frameToChart Atl (chartToFrame Atl χ s) i = s i) ∧
      (∀ σ, IsFrameEquiv Atl χ σ →
        IsChartSection Atl χ (frameToChart Atl σ) ∧
        ∀ i A, chartToFrame Atl χ (frameToChart Atl σ) i A = σ i A) := by
  intro F GG Atl χ
  have hinv : ∀ i j, (χ.chi (Atl.g j i))⁻¹ = χ.chi (Atl.g i j) := by
    intro i j
    have h := χ.chi_mul (Atl.g i j) (Atl.g j i)
    rw [Atl.g_cocycle, Atl.g_refl, χ.chi_one, e_mul, e_one] at h
    have hne := χ.chi_ne_zero (Atl.g j i)
    apply inv_eq_of_mul_eq_one_right
    rw [mul_comm]; exact h.symm
  have hcm : ∀ a b, χ.chi (GG.mul a b) = χ.chi a * χ.chi b := χ.chi_mul
  have h1 : χ.chi GG.one = 1 := χ.chi_one
  refine ⟨fun s hs => ⟨⟨?_, ?_⟩, ?_⟩, fun σ hσ => ⟨?_, ?_⟩⟩
  · intro i j A
    simp only [chartToFrame, e_mul, e_inv, hcm, mul_inv, hinv]
    rw [hs i j, e_mul]; ring
  · intro i A B
    simp only [chartToFrame, e_mul, e_inv, hcm, mul_inv]; ring
  · intro i
    simp only [frameToChart, chartToFrame, e_mul, e_inv, h1]; simp
  · intro i j
    simp only [frameToChart, e_mul]
    rw [hσ.1 i j GG.one, GG.mul_one, ← GG.one_mul (Atl.g j i), hσ.2 j GG.one (Atl.g j i),
      e_mul, e_inv, hinv]
  · intro i A
    simp only [chartToFrame, frameToChart, e_mul, e_inv]
    rw [← GG.one_mul A, hσ.2 i GG.one A, GG.one_mul, e_mul, e_inv]

theorem part4 : ∀ (F : PolarField),
      (∀ s0 s1 : F.K,
        s0 = F.mul (F.sgn F.one) s1 →
        s0 = F.mul (F.sgn (F.neg F.one)) s1 →
        s0 = F.zero ∧ s1 = F.zero) ∧
      (∀ w : Int,
        F.one = F.mul (zpow F (F.abs F.one) w) F.one ∧
        F.one = F.mul (zpow F (F.abs (F.neg F.one)) w) F.one ∧
        F.one ≠ F.zero) := by
  intro F
  have h2 : (2 : F.K) ≠ 0 := by
    have := F.two_ne_zero
    rw [e_add, e_one, e_zero] at this
    rw [show (2 : F.K) = 1 + 1 by norm_num]; exact this
  refine ⟨fun s0 s1 ha hb => ?_, fun w => ?_⟩
  · rw [F.sgn_one] at ha
    rw [F.sgn_neg_one] at hb
    simp only [e_mul, e_one, e_neg, one_mul, e_zero] at ha hb ⊢
    have hs : s1 = 0 := by
      have : 2 * s1 = 0 := by linear_combination hb - ha
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h h2
      · exact h
    exact ⟨by rw [ha, hs], hs⟩
  · rw [F.abs_one, F.abs_neg_one, e_zpow, e_mul, e_one]
    exact ⟨by simp, by simp, one_ne_zero⟩

end OMA.X392192

open OMA.S_mo_392192 OMA.X392192 in
theorem OMA.solution : type_of% @OMA.S_mo_392192.main := by
  refine ⟨part1, part2, ?_, part4⟩
  intro F GG Atl h w i j
  simp only [pseudoDensityChar, h, F.one_mul]
