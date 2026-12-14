import OMAStatements.S_mo_483660

/-!
# Proof of the adjoint action of unit quaternions on pure imaginary quaternions

Purity, norm preservation, `ℝ`-linearity, and the kernel characterization all follow directly
from the `Quaternion` coordinate formulas (`re_mul`, `imI_mul`, `imJ_mul`, `imK_mul`, `re_star`,
etc.) and multiplicativity of `Quaternion.normSq`.
-/

open Quaternion in
theorem OMA.solution : type_of% @OMA.S_mo_483660.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q v hq hv
    constructor
    · simp only [re_mul, imI_mul, imJ_mul, imK_mul, re_star, imI_star, imJ_star, imK_star, hv]
      ring
    · rw [map_mul, map_mul, normSq_star, hq, one_mul, mul_one]
  · intro q₁ q₂ v
    rw [star_mul]
    simp only [mul_assoc]
  · intro q v₁ v₂ c
    refine ⟨by rw [mul_add, add_mul], ?_⟩
    apply Quaternion.ext <;>
      simp only [re_mul, imI_mul, imJ_mul, imK_mul, re_smul, imI_smul, imJ_smul, imK_smul,
        smul_eq_mul] <;>
      ring
  · intro q hq
    constructor
    · intro hact
      have hstar_mul : star q * q = 1 := by
        rw [normSq_def'] at hq
        apply Quaternion.ext <;>
          simp only [re_mul, imI_mul, imJ_mul, imK_mul, re_star, imI_star, imJ_star, imK_star,
            re_one, imI_one, imJ_one, imK_one] <;>
          nlinarith
      have hcomm : ∀ v : Quaternion ℝ, v.re = 0 → q * v = v * q := by
        intro v hv
        have h1 := congrArg (· * q) (hact v hv)
        rw [mul_assoc (q * v), hstar_mul, mul_one] at h1
        exact h1
      let iQ : Quaternion ℝ := ⟨0, 1, 0, 0⟩
      let jQ : Quaternion ℝ := ⟨0, 0, 1, 0⟩
      have hci := hcomm iQ rfl
      have hcj := hcomm jQ rfl
      have hci_j := congrArg (fun x : Quaternion ℝ => x.imJ) hci
      have hci_k := congrArg (fun x : Quaternion ℝ => x.imK) hci
      have hcj_k := congrArg (fun x : Quaternion ℝ => x.imK) hcj
      simp only [imJ_mul, imK_mul] at hci_j hci_k hcj_k
      dsimp only [iQ, jQ] at hci_j hci_k hcj_k
      have hc0 : q.imJ = 0 := by linarith
      have hd0 : q.imK = 0 := by linarith
      have hb0 : q.imI = 0 := by linarith
      rw [normSq_def'] at hq
      rw [hb0, hc0, hd0] at hq
      have ha : q.re = 1 ∨ q.re = -1 := by
        have : (q.re - 1) * (q.re + 1) = 0 := by nlinarith
        rcases mul_eq_zero.mp this with h1 | h2
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
      rcases ha with h1 | h1
      · left; apply Quaternion.ext <;> simp [h1, hb0, hc0, hd0]
      · right; apply Quaternion.ext <;> simp [h1, hb0, hc0, hd0]
    · rintro (rfl | rfl) v _
      · rw [star_one, one_mul, mul_one]
      · have hs : star (-1 : Quaternion ℝ) = -1 := by apply Quaternion.ext <;> simp
        rw [hs]
        apply Quaternion.ext <;>
          simp only [re_mul, imI_mul, imJ_mul, imK_mul, re_neg, imI_neg, imJ_neg, imK_neg,
            re_one, imI_one, imJ_one, imK_one] <;>
          ring
