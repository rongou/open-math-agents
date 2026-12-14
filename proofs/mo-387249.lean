import OMAStatements.S_mo_387249
import Mathlib
-- Credit: @pankajarm

namespace OMA.X174w4B

open OMA.S_mo_387249

variable {n : ℕ}

lemma mv_mul (A B : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℂ) :
    mulVecC (A * B) u = mulVecC A (mulVecC B u) := by
  funext i
  simp only [mulVecC, Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

lemma mv_neg (A : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℂ) :
    mulVecC A (-u) = -mulVecC A u := by
  funext i; simp [mulVecC, Finset.sum_neg_distrib]

lemma mv_zero (A : Matrix (Fin n) (Fin n) ℝ) : mulVecC A (0 : Fin n → ℂ) = 0 := by
  funext i; simp [mulVecC]

lemma mv_add (A : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℂ) :
    mulVecC A (u + v) = mulVecC A u + mulVecC A v := by
  funext i; simp [mulVecC, mul_add, Finset.sum_add_distrib]

lemma mv_smul (A : Matrix (Fin n) (Fin n) ℝ) (c : ℂ) (u : Fin n → ℂ) :
    mulVecC A (c • u) = c • mulVecC A u := by
  funext i; simp [mulVecC, Finset.mul_sum, mul_left_comm]

lemma mv_conj (A : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℂ) :
    mulVecC A (conjVec u) = conjVec (mulVecC A u) := by
  funext i; simp [mulVecC, conjVec, map_sum]

lemma in_conj (x y : Fin n → ℂ) : starRingEnd ℂ (innerC x y) = innerC y x := by
  simp [innerC, map_sum, mul_comm]

lemma in_smul_right (x y : Fin n → ℂ) (c : ℂ) : innerC x (c • y) = c * innerC x y := by
  simp [innerC, Finset.mul_sum, mul_left_comm]

lemma in_smul_left (x y : Fin n → ℂ) (c : ℂ) :
    innerC (c • x) y = starRingEnd ℂ c * innerC x y := by
  simp [innerC, Finset.mul_sum, mul_assoc]

lemma in_neg_right (x y : Fin n → ℂ) : innerC x (-y) = -innerC x y := by
  simp [innerC, Finset.sum_neg_distrib]

lemma in_neg_left (x y : Fin n → ℂ) : innerC (-x) y = -innerC x y := by
  simp [innerC, Finset.sum_neg_distrib]

lemma in_add_right (x y z : Fin n → ℂ) : innerC x (y + z) = innerC x y + innerC x z := by
  simp [innerC, mul_add, Finset.sum_add_distrib]

lemma in_add_left (x y z : Fin n → ℂ) : innerC (x + y) z = innerC x z + innerC y z := by
  simp [innerC, add_mul, Finset.sum_add_distrib]

lemma in_zero_left (y : Fin n → ℂ) : innerC (0 : Fin n → ℂ) y = 0 := by simp [innerC]

lemma in_zero_right (y : Fin n → ℂ) : innerC y (0 : Fin n → ℂ) = 0 := by simp [innerC]

lemma in_symm (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsRealSymm A) (x y : Fin n → ℂ) :
    innerC x (mulVecC A y) = innerC (mulVecC A x) y := by
  simp only [innerC, mulVecC, map_sum, map_mul, Complex.conj_ofReal, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
  rw [hA j i]; ring

lemma in_self_re (w : Fin n → ℂ) : (innerC w w).re = ∑ i, Complex.normSq (w i) := by
  simp only [innerC, Complex.re_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]

lemma in_self_eq_zero (w : Fin n → ℂ) (h : (innerC w w).re = 0) : w = 0 := by
  rw [in_self_re, Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Complex.normSq_nonneg _)] at h
  funext i; simpa using h i (Finset.mem_univ _)

lemma in_self_re_nonneg (w : Fin n → ℂ) : 0 ≤ (innerC w w).re := by
  rw [in_self_re]; exact Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg _)

lemma psd_ker (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsRealSymm A) (hP : IsPosSemiDef A)
    (v : Fin n → ℂ) (hv : (innerC v (mulVecC A v)).re = 0) : mulVecC A v = 0 := by
  set w := mulVecC A v with hw
  set N := (innerC w w).re
  set Q := (innerC w (mulVecC A w)).re
  have hN : 0 ≤ N := in_self_re_nonneg w
  have hQ : 0 ≤ Q := hP w
  have key : ∀ t : ℝ, 0 ≤ 2 * t * N + t ^ 2 * Q := by
    intro t
    have h := hP (v + (t : ℂ) • w)
    have e1 : innerC v (mulVecC A w) = innerC w w := by rw [in_symm A hA]
    rw [mv_add, mv_smul, in_add_left, in_add_right, in_add_right, in_smul_left, in_smul_left,
      in_smul_right, in_smul_right, e1, ← hw, Complex.conj_ofReal] at h
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero] at h
    have : (innerC v w).re = 0 := hv
    rw [this] at h
    nlinarith [h]
  have hQ1 : 0 < Q + 1 := by linarith
  have h := key (-(N / (Q + 1)))
  have h2 : N ^ 2 * (-(Q + 2)) / (Q + 1) ^ 2 = 2 * (-(N / (Q + 1))) * N + (-(N / (Q + 1))) ^ 2 * Q := by
    field_simp; ring
  rw [← h2] at h
  have h3 : N ^ 2 * (-(Q + 2)) ≥ 0 := by
    have := mul_nonneg h (le_of_lt (pow_pos hQ1 2))
    rwa [div_mul_cancel₀ _ (ne_of_gt (pow_pos hQ1 2))] at this
  have hN0 : N = 0 := by nlinarith
  exact in_self_eq_zero w hN0


lemma eig (L₀ L₁ : Matrix (Fin n) (Fin n) ℝ) (μ : ℂ) (u v : Fin n → ℂ)
    (h : nlsOp L₀ L₁ (u, v) = (μ • u, μ • v)) :
    mulVecC L₀ v = μ • u ∧ mulVecC L₁ u = -(μ • v) := by
  simp only [nlsOp, Prod.mk.injEq] at h
  exact ⟨h.1, by rw [← h.2, neg_neg]⟩

theorem part1 : ∀ {n : ℕ} (L₀ L₁ : Matrix (Fin n) (Fin n) ℝ) (μ : ℂ) (u v : Fin n → ℂ),
      nlsOp L₀ L₁ (nlsOp L₀ L₁ (u, v)) = (-mulVecC (L₀ * L₁) u, -mulVecC (L₁ * L₀) v) ∧
      (nlsOp L₀ L₁ (u, v) = (μ • u, μ • v) →
        nlsOp L₀ L₁ (u, -v) = ((-μ) • u, (-μ) • (-v)) ∧
        nlsOp L₀ L₁ (conjVec u, conjVec v) =
          ((starRingEnd ℂ μ) • conjVec u, (starRingEnd ℂ μ) • conjVec v) ∧
        nlsOp L₀ L₁ (conjVec u, -conjVec v) =
          ((-starRingEnd ℂ μ) • conjVec u, (-starRingEnd ℂ μ) • (-conjVec v)) ∧
        mulVecC (L₀ * L₁) u = (-(μ ^ 2)) • u ∧
        mulVecC (L₁ * L₀) v = (-(μ ^ 2)) • v) := by
  intro n L₀ L₁ μ u v
  refine ⟨?_, ?_⟩
  · simp only [nlsOp, mv_mul, mv_neg]
  · intro h
    obtain ⟨h0, h1⟩ := eig L₀ L₁ μ u v h
    have c0 : mulVecC L₀ (conjVec v) = starRingEnd ℂ μ • conjVec u := by
      rw [mv_conj, h0]; funext i; simp [conjVec]
    have c1 : mulVecC L₁ (conjVec u) = -(starRingEnd ℂ μ • conjVec v) := by
      rw [mv_conj, h1]; funext i; simp [conjVec]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [nlsOp, mv_neg, h0, h1, neg_smul, smul_neg, neg_neg]
    · simp only [nlsOp, c0, c1, neg_neg]
    · simp only [nlsOp, mv_neg, c0, c1, neg_smul, smul_neg, neg_neg]
    · rw [mv_mul, h1, mv_neg, mv_smul, h0, smul_smul]; funext i; simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring
    · rw [mv_mul, h0, mv_smul, h1, smul_neg, smul_smul]; funext i; simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring

theorem part2 : ∀ {n : ℕ} (L₀ L₁ : Matrix (Fin n) (Fin n) ℝ),
      IsRealSymm L₀ → IsRealSymm L₁ →
      (∀ u v : Fin n → ℂ, nlsOp L₀ L₁ (u, v) = (0, 0) ↔ mulVecC L₁ u = 0 ∧ mulVecC L₀ v = 0) ∧
      (∀ φ ψ : Fin n → ℂ, mulVecC L₀ φ = 0 → mulVecC L₁ ψ = -φ →
        nlsOp L₀ L₁ (ψ, 0) = (0, φ) ∧ nlsOp L₀ L₁ (nlsOp L₀ L₁ (ψ, 0)) = (0, 0)) ∧
      (∀ φ ψ : Fin n → ℂ, mulVecC L₀ φ = 0 → innerC φ ψ ≠ 0 →
        ¬ ∃ w₁ w₂ : Fin n → ℂ, nlsOp L₀ L₁ (w₁, w₂) = (ψ, 0)) := by
  intro n L₀ L₁ h0 h1
  refine ⟨?_, ?_, ?_⟩
  · intro u v
    simp only [nlsOp, Prod.mk.injEq, neg_eq_zero]
    exact And.comm
  · intro φ ψ hφ hψ
    have e : nlsOp L₀ L₁ (ψ, 0) = (0, φ) := by
      simp only [nlsOp, mv_zero, hψ, neg_neg]
    refine ⟨e, ?_⟩
    rw [e]; simp only [nlsOp, hφ, mv_zero, neg_zero]
  · intro φ ψ hφ hne ⟨w₁, w₂, hw⟩
    simp only [nlsOp, Prod.mk.injEq] at hw
    apply hne
    rw [← hw.1, in_symm L₀ h0, hφ, in_zero_left]


lemma p3facts (L₀ L₁ : Matrix (Fin n) (Fin n) ℝ) (h0 : IsRealSymm L₀) (h1 : IsRealSymm L₁)
    (μ : ℂ) (u v : Fin n → ℂ) (h : nlsOp L₀ L₁ (u, v) = (μ • u, μ • v)) :
    innerC u (mulVecC L₁ u) = -μ * innerC u v ∧
    innerC u (mulVecC L₁ u) = -starRingEnd ℂ μ * starRingEnd ℂ (innerC u v) ∧
    innerC v (mulVecC L₀ v) = μ * starRingEnd ℂ (innerC u v) ∧
    innerC v (mulVecC L₀ v) = starRingEnd ℂ μ * innerC u v := by
  obtain ⟨e0, e1⟩ := eig L₀ L₁ μ u v h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e1, in_neg_right, in_smul_right]; ring
  · rw [in_symm L₁ h1, e1, in_neg_left, in_smul_left, in_conj]; ring
  · rw [e0, in_smul_right, in_conj]
  · rw [in_symm L₀ h0, e0, in_smul_left]

lemma p3a (L₀ L₁ : Matrix (Fin n) (Fin n) ℝ) (h0 : IsRealSymm L₀) (h1 : IsRealSymm L₁)
    (μ : ℂ) (u v : Fin n → ℂ) (h : nlsOp L₀ L₁ (u, v) = (μ • u, μ • v)) :
    ((2 * μ.re : ℝ) : ℂ) * hamEnergy L₀ L₁ u v = 0 := by
  obtain ⟨E1, E2, E3, E4⟩ := p3facts L₀ L₁ h0 h1 μ u v h
  have hre : ((2 * μ.re : ℝ) : ℂ) = μ + starRingEnd ℂ μ := by
    rw [Complex.add_conj]
  rw [hre, hamEnergy]
  linear_combination (starRingEnd ℂ μ) * E1 + μ * E2 + (starRingEnd ℂ μ) * E3 + μ * E4

lemma p3H (L₀ L₁ : Matrix (Fin n) (Fin n) ℝ) (h0 : IsRealSymm L₀) (h1 : IsRealSymm L₁)
    (μ : ℂ) (u v : Fin n → ℂ) (h : nlsOp L₀ L₁ (u, v) = (μ • u, μ • v)) (hμ : μ.re ≠ 0) :
    (innerC u (mulVecC L₁ u)).re + (innerC v (mulVecC L₀ v)).re = 0 := by
  have := p3a L₀ L₁ h0 h1 μ u v h
  rcases mul_eq_zero.1 this with h2 | h2
  · exfalso; apply hμ; have := Complex.ofReal_eq_zero.1 h2; linarith
  · have := congrArg Complex.re h2
    simpa [hamEnergy] using this

theorem part3 : ∀ {n : ℕ} (L₀ L₁ : Matrix (Fin n) (Fin n) ℝ),
      IsRealSymm L₀ → IsRealSymm L₁ →
      ∀ (μ : ℂ) (u v : Fin n → ℂ),
        nlsOp L₀ L₁ (u, v) = (μ • u, μ • v) →
        (((2 * μ.re : ℝ) : ℂ) * hamEnergy L₀ L₁ u v = 0) ∧
        (innerC v (mulVecC L₀ v) * innerC u (mulVecC L₁ u) =
          -(μ ^ 2) * (Complex.normSq (innerC u v) : ℂ)) ∧
        (μ ≠ 0 →
          (∀ φ : Fin n → ℂ, mulVecC L₀ φ = 0 → innerC φ u = 0) ∧
          (∀ ψ : Fin n → ℂ, mulVecC L₁ ψ = 0 → innerC ψ v = 0)) ∧
        (IsPosSemiDef L₀ → IsPosDefOnOrthKer L₀ L₁ → (u, v) ≠ (0, 0) → μ.re = 0) ∧
        (IsPosSemiDef L₀ → μ.re ≠ 0 → (u, v) ≠ (0, 0) → (innerC u (mulVecC L₁ u)).re < 0) := by
  intro n L₀ L₁ h0 h1 μ u v h
  obtain ⟨E1, E2, E3, E4⟩ := p3facts L₀ L₁ h0 h1 μ u v h
  obtain ⟨e0, e1⟩ := eig L₀ L₁ μ u v h
  have orth : μ ≠ 0 →
      (∀ φ : Fin n → ℂ, mulVecC L₀ φ = 0 → innerC φ u = 0) ∧
      (∀ ψ : Fin n → ℂ, mulVecC L₁ ψ = 0 → innerC ψ v = 0) := by
    intro hμ
    refine ⟨fun φ hφ => ?_, fun ψ hψ => ?_⟩
    · have : innerC φ (mulVecC L₀ v) = 0 := by rw [in_symm L₀ h0, hφ, in_zero_left]
      rw [e0, in_smul_right] at this
      exact (mul_eq_zero.1 this).resolve_left hμ
    · have : innerC ψ (mulVecC L₁ u) = 0 := by rw [in_symm L₁ h1, hψ, in_zero_left]
      rw [e1, in_neg_right, in_smul_right, neg_eq_zero] at this
      exact (mul_eq_zero.1 this).resolve_left hμ
  refine ⟨p3a L₀ L₁ h0 h1 μ u v h, ?_, orth, ?_, ?_⟩
  · rw [E3, E1, ← Complex.mul_conj]; ring
  · intro hP hD hne
    by_contra hμ
    have hμ0 : μ ≠ 0 := by intro h'; apply hμ; rw [h']; simp
    have hH := p3H L₀ L₁ h0 h1 μ u v h hμ
    by_cases hu : u = 0
    · apply hne
      have : μ • v = 0 := by rw [← neg_eq_zero, ← e1, hu, mv_zero]
      have hv : v = 0 := (smul_eq_zero.1 this).resolve_left hμ0
      rw [hu, hv]
    · have := hD u hu (orth hμ0).1
      have := hP v
      linarith
  · intro hP hμ hne
    have hH := p3H L₀ L₁ h0 h1 μ u v h hμ
    have hμ0 : μ ≠ 0 := by intro h'; apply hμ; rw [h']; simp
    have hv := hP v
    rcases lt_or_eq_of_le hv with hv | hv
    · linarith
    · exfalso
      have k := psd_ker L₀ h0 hP v hv.symm
      rw [e0] at k
      have hu : u = 0 := (smul_eq_zero.1 k).resolve_left hμ0
      have : μ • v = 0 := by rw [← neg_eq_zero, ← e1, hu, mv_zero]
      have hv' : v = 0 := (smul_eq_zero.1 this).resolve_left hμ0
      apply hne; rw [hu, hv']


lemma mv2 (a b c d : ℝ) (u : Fin 2 → ℂ) :
    mulVecC (mat2R a b c d) u = ![(a : ℂ) * u 0 + b * u 1, (c : ℂ) * u 0 + d * u 1] := by
  funext i; fin_cases i <;> simp [mulVecC, mat2R, Fin.sum_univ_two]

lemma in2 (x y : Fin 2 → ℂ) :
    innerC x y = starRingEnd ℂ (x 0) * y 0 + starRingEnd ℂ (x 1) * y 1 := by
  simp [innerC, Fin.sum_univ_two]

lemma vec2_eq (x y : Fin 2 → ℂ) : x = y ↔ x 0 = y 0 ∧ x 1 = y 1 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩; funext i; fin_cases i
    · exact h0
    · exact h1

theorem part4 : ∀ (α a b c : ℝ), 0 < α →
      let L₀ := mat2R 0 0 0 α
      let L₁ := mat2R a b b c
      IsRealSymm L₀ ∧ IsRealSymm L₁ ∧ IsPosSemiDef L₀ ∧
      (0 < c →
        IsPosDefOnOrthKer L₀ L₁ ∧
        ∀ (μ : ℂ) (u v : Fin 2 → ℂ),
          nlsOp L₀ L₁ (u, v) = (μ • u, μ • v) → (u, v) ≠ (0, 0) →
          μ.re = 0 ∧ (μ ^ 2 = 0 ∨ μ ^ 2 = -((α * c : ℝ) : ℂ))) ∧
      (∀ r : ℝ, 0 < r → r ^ 2 = α * (-c) →
        ∃ u v : Fin 2 → ℂ, (u, v) ≠ (0, 0) ∧
          nlsOp L₀ L₁ (u, v) = ((r : ℂ) • u, (r : ℂ) • v)) ∧
      (a * c - b ^ 2 < 0 →
        let φ : Fin 2 → ℂ := fun i => if i = 0 then 1 else 0
        let ψ : Fin 2 → ℂ := fun i =>
          if i = 0 then ((-c / (a * c - b ^ 2) : ℝ) : ℂ)
          else ((b / (a * c - b ^ 2) : ℝ) : ℂ)
        mulVecC L₀ φ = 0 ∧
        mulVecC L₁ ψ = -φ ∧
        (innerC φ ψ).re = -c / (a * c - b ^ 2) ∧
        (0 < (innerC φ ψ).re ↔ 0 < c)) := by
  intro α a b c hα
  intro L₀ L₁
  have sym0 : IsRealSymm L₀ := by
    intro i j; fin_cases i <;> fin_cases j <;> rfl
  have sym1 : IsRealSymm L₁ := by
    intro i j; fin_cases i <;> fin_cases j <;> rfl
  refine ⟨sym0, sym1, ?_, ?_, ?_, ?_⟩
  · intro u
    simp only [L₀, mv2, in2]
    simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    nlinarith [sq_nonneg (u 1).re, sq_nonneg (u 1).im]
  · intro hc
    refine ⟨?_, ?_⟩
    · intro u hu horth
      have hk : mulVecC L₀ (fun i => if i = 0 then (1 : ℂ) else 0) = 0 := by
        simp only [L₀, mv2]; rw [vec2_eq]; simp
      have h0 := horth _ hk
      rw [in2] at h0
      simp at h0
      have h1 : u 1 ≠ 0 := by
        intro h1; apply hu; rw [vec2_eq]; simp [h0, h1]
      simp only [L₁, mv2, in2, h0]
      simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      have : 0 < Complex.normSq (u 1) := Complex.normSq_pos.2 h1
      rw [Complex.normSq_apply] at this
      nlinarith
    · intro μ u v h hne
      obtain ⟨e0, e1⟩ := eig L₀ L₁ μ u v h
      simp only [L₀, L₁, mv2] at e0 e1
      rw [vec2_eq] at e0 e1
      simp at e0 e1
      obtain ⟨e00, e01⟩ := e0
      obtain ⟨e10, e11⟩ := e1
      by_cases hμ : μ = 0
      · subst hμ; simp
      · have hu0 : u 0 = 0 := e00.resolve_left hμ
        rw [hu0] at e10 e11
        have hsq : (μ ^ 2 + ((α * c : ℝ) : ℂ)) * u 1 = 0 := by
          push_cast
          linear_combination (-μ) * e01 + (α : ℂ) * e11
        have hu1 : u 1 ≠ 0 := by
          intro hu1
          apply hne
          rw [hu1] at e01 e10 e11
          have hv1 : v 1 = 0 := by
            have : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
            simpa [this] using e01
          have hv0 : v 0 = 0 := by
            have : μ * v 0 = 0 := by linear_combination e10
            exact (mul_eq_zero.1 this).resolve_left hμ
          have hu : u = 0 := by rw [vec2_eq]; simp [hu0, hu1]
          have hv : v = 0 := by rw [vec2_eq]; simp [hv0, hv1]
          rw [hu, hv]
        have hμ2 : μ ^ 2 = -((α * c : ℝ) : ℂ) := by
          have := (mul_eq_zero.1 hsq).resolve_right hu1
          linear_combination this
        refine ⟨?_, Or.inr hμ2⟩
        have hre := congrArg Complex.re hμ2
        have him := congrArg Complex.im hμ2
        simp [sq, Complex.mul_re, Complex.mul_im] at hre him
        have hac : 0 < α * c := mul_pos hα hc
        have him' : μ.re * μ.im = 0 := by linarith
        rcases mul_eq_zero.1 him' with h' | h'
        · exact h'
        · rw [h'] at hre; nlinarith [sq_nonneg μ.re]
  · intro r hr hr2
    refine ⟨![0, (r : ℂ)], ![-(b : ℂ), -(c : ℂ)], ?_, ?_⟩
    · intro h
      have := congrArg (fun p => p.1 1) h
      simp at this
      exact hr.ne' this
    · simp only [nlsOp, L₀, L₁, mv2, Prod.mk.injEq]
      have hr2' : ((r : ℂ)) ^ 2 = (α : ℂ) * (-(c : ℂ)) := by exact_mod_cast hr2
      constructor
      · rw [vec2_eq]; simp
        linear_combination -hr2'
      · rw [vec2_eq]; simp
        constructor <;> ring
  · intro hD
    intro φ ψ
    have hD0 : a * c - b ^ 2 ≠ 0 := hD.ne
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [L₀, mv2, φ]; rw [vec2_eq]; simp
    · simp only [L₁, mv2, ψ, φ]; rw [vec2_eq]; simp
      constructor
      · push_cast
        have : ((a * c - b ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hD0
        push_cast at this
        field_simp
        ring
      · push_cast
        have : ((a * c - b ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hD0
        push_cast at this
        field_simp
        ring
    · simp only [in2, φ, ψ]; simp
      have : (-↑c / (↑a * ↑c - ↑b ^ 2) : ℂ) = ((-c/(a*c-b^2) : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.ofReal_re]
    · have e : (innerC φ ψ).re = -c / (a * c - b ^ 2) := by
        simp only [in2, φ, ψ]; simp
        have : (-↑c / (↑a * ↑c - ↑b ^ 2) : ℂ) = ((-c/(a*c-b^2) : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.ofReal_re]
      rw [e]
      constructor
      · intro h
        by_contra hc
        push Not at hc
        have : -c / (a * c - b ^ 2) ≤ 0 := div_nonpos_of_nonneg_of_nonpos (by linarith) hD.le
        linarith
      · intro hc
        exact div_pos_of_neg_of_neg (by linarith) hD

end OMA.X174w4B

theorem OMA.solution : type_of% @OMA.S_mo_387249.main :=
  ⟨OMA.X174w4B.part1, OMA.X174w4B.part2, OMA.X174w4B.part3, OMA.X174w4B.part4⟩
