import OMAStatements.S_mo_304886
import Mathlib

-- Problem: mo-304886
-- Upstream: https://mathoverflow.net/questions/304886
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_304886

open OMA.S_mo_304886

variable {M V : Type} [AddCommGroup V] [Module ℝ V]

private theorem inner_at_basepoint (H : HadamardBasepoint M V) (ξ : V) :
    H.inner ξ (H.log H.p) = 0 := by
  rw [H.log_p, H.inner_symm ξ 0, ← zero_smul ℝ (0 : V), H.inner_smul_left, zero_mul]

private theorem term_le_conj (H : HadamardBasepoint M V) (F : M → ℝ) (ξ : V) (y : M) :
    ((H.inner ξ (H.log y) - F y : ℝ) : EReal) ≤ fenchelConj H F ξ :=
  le_iSup (fun z : M => ((H.inner ξ (H.log z) - F z : ℝ) : EReal)) y

theorem fenchel_young (H : HadamardBasepoint M V) (F : M → ℝ) (y : M) (ξ : V) :
    (H.inner ξ (H.log y) : EReal) ≤ (F y : EReal) + fenchelConj H F ξ := by
  calc
    (H.inner ξ (H.log y) : EReal) =
        (F y : EReal) + ((H.inner ξ (H.log y) - F y : ℝ) : EReal) := by
      rw [← EReal.coe_add, add_comm, sub_add_cancel]
    _ ≤ _ := add_le_add_right (term_le_conj H F ξ y) _

theorem subgradient_iff (H : HadamardBasepoint M V) (F : M → ℝ) (ξ : V) :
    fenchelConj H F ξ = ((-F H.p : ℝ) : EReal) ↔ IsSubgradient H F ξ := by
  constructor
  · intro h y
    have hy := term_le_conj H F ξ y
    rw [h, EReal.coe_le_coe_iff] at hy
    linarith
  · intro h
    apply le_antisymm
    · apply iSup_le
      intro y
      apply EReal.coe_le_coe_iff.mpr
      have hy := h y
      linarith
    · simpa only [inner_at_basepoint, zero_sub] using term_le_conj H F ξ H.p

theorem conj_antitone (H : HadamardBasepoint M V) (F G : M → ℝ)
    (h : ∀ y, F y ≤ G y) (ξ : V) : fenchelConj H G ξ ≤ fenchelConj H F ξ := by
  apply iSup_le
  intro y
  exact (EReal.coe_le_coe (sub_le_sub_left (h y) _)).trans (term_le_conj H F ξ y)

theorem conj_convex_bound (H : HadamardBasepoint M V) (F : M → ℝ)
    (ξ₁ ξ₂ : V) (t a₁ a₂ : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (h₁ : fenchelConj H F ξ₁ ≤ (a₁ : EReal))
    (h₂ : fenchelConj H F ξ₂ ≤ (a₂ : EReal)) :
    fenchelConj H F (t • ξ₁ + (1 - t) • ξ₂) ≤ ((t * a₁ + (1 - t) * a₂ : ℝ) : EReal) := by
  apply iSup_le
  intro y
  apply EReal.coe_le_coe_iff.mpr
  rw [H.inner_add_left, H.inner_smul_left, H.inner_smul_left]
  have hy₁ := EReal.coe_le_coe_iff.mp ((term_le_conj H F ξ₁ y).trans h₁)
  have hy₂ := EReal.coe_le_coe_iff.mp ((term_le_conj H F ξ₂ y).trans h₂)
  calc
    t * H.inner ξ₁ (H.log y) + (1 - t) * H.inner ξ₂ (H.log y) - F y =
        t * (H.inner ξ₁ (H.log y) - F y) + (1 - t) * (H.inner ξ₂ (H.log y) - F y) := by
      ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hy₁ ht)
      (mul_le_mul_of_nonneg_left hy₂ (sub_nonneg.mpr ht'))

theorem biconj_le (H : HadamardBasepoint M V) (F : M → ℝ) (x : M) :
    fenchelBiconj H F x ≤ (F x : EReal) :=
  iSup_le fun ξ => EReal.sub_le_of_le_add (fenchel_young H F x ξ)

private theorem term_le_biconj (H : HadamardBasepoint M V) (F : M → ℝ) (x : M) (ξ : V) :
    (H.inner ξ (H.log x) : EReal) - fenchelConj H F ξ ≤ fenchelBiconj H F x :=
  le_iSup (fun ζ : V => (H.inner ζ (H.log x) : EReal) - fenchelConj H F ζ) ξ

theorem biconj_at_basepoint (H : HadamardBasepoint M V) (F : M → ℝ)
    (h : ∃ ξ, IsSubgradient H F ξ) : fenchelBiconj H F H.p = (F H.p : EReal) := by
  obtain ⟨ξ, hξ⟩ := h
  apply le_antisymm (biconj_le H F H.p)
  have hterm := term_le_biconj H F H.p ξ
  rw [inner_at_basepoint, (subgradient_iff H F ξ).mpr hξ, ← EReal.coe_sub,
    zero_sub, neg_neg] at hterm
  exact hterm

theorem weak_duality (H : HadamardBasepoint M V) (F G : M → ℝ) (x : M) (ξ : V) :
    -fenchelConj H F ξ + -fenchelConj H G (-ξ) ≤ ((F x + G x : ℝ) : EReal) := by
  have hF := EReal.neg_le_neg_iff.mpr (term_le_conj H F ξ x)
  have hG := EReal.neg_le_neg_iff.mpr (term_le_conj H G (-ξ) x)
  calc
    _ ≤ -((H.inner ξ (H.log x) - F x : ℝ) : EReal) +
        -((H.inner (-ξ) (H.log x) - G x : ℝ) : EReal) := add_le_add hF hG
    _ = _ := by
      rw [← EReal.coe_neg, ← EReal.coe_neg, ← EReal.coe_add]
      congr 1
      rw [← neg_one_smul ℝ ξ, H.inner_smul_left]
      ring

theorem pos_real_conj (ξ : ℝ) :
    fenchelConj posRealHadamard halfLogSq ξ = ((ξ ^ 2 / 2 : ℝ) : EReal) := by
  apply le_antisymm
  · apply iSup_le
    intro y
    apply EReal.coe_le_coe_iff.mpr
    change ξ * Real.log y.1 - (Real.log y.1) ^ 2 / 2 ≤ ξ ^ 2 / 2
    nlinarith [sq_nonneg (Real.log y.1 - ξ)]
  · have h := term_le_conj posRealHadamard halfLogSq ξ (posRealHadamard.exp ξ)
    change ((ξ * Real.log (Real.exp ξ) - (Real.log (Real.exp ξ)) ^ 2 / 2 : ℝ) : EReal) ≤
      fenchelConj posRealHadamard halfLogSq ξ at h
    rw [Real.log_exp, show ξ * ξ - ξ ^ 2 / 2 = ξ ^ 2 / 2 by ring] at h
    exact h

theorem pos_real_biconj (x : {x : ℝ // 0 < x}) :
    fenchelBiconj posRealHadamard halfLogSq x = (halfLogSq x : EReal) := by
  apply le_antisymm (biconj_le posRealHadamard halfLogSq x)
  have h := term_le_biconj posRealHadamard halfLogSq x (Real.log x.1)
  rw [pos_real_conj, ← EReal.coe_sub] at h
  change ((Real.log x.1 * Real.log x.1 - (Real.log x.1) ^ 2 / 2 : ℝ) : EReal) ≤
    fenchelBiconj posRealHadamard halfLogSq x at h
  rw [show Real.log x.1 * Real.log x.1 - (Real.log x.1) ^ 2 / 2 =
    (Real.log x.1) ^ 2 / 2 by ring] at h
  exact h

end OMA.Aux_mo_304886

open OMA.Aux_mo_304886 in
theorem OMA.solution : type_of% @OMA.S_mo_304886.main := by
  exact ⟨fun H F G => ⟨fenchel_young H F, subgradient_iff H F, conj_antitone H F G,
    conj_convex_bound H F, biconj_le H F, biconj_at_basepoint H F, weak_duality H F G⟩,
    pos_real_conj, pos_real_biconj⟩
