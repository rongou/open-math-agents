import OMAStatements.S_mo_328246
import Mathlib.Tactic

namespace OMA.S_mo_328246_proof

open OMA.S_mo_328246

private lemma diag_contract {n : ℕ} (a b c : Fin n → ℂ) (A B : Tensor12 n) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      Matrix.diagonal a j i * Matrix.diagonal b q p * Matrix.diagonal c k l *
        A i p k * starRingEnd ℂ (B j q l)) =
    ∑ i : Fin n, ∑ p : Fin n, ∑ k : Fin n,
      a i * b p * c k * A i p k * starRingEnd ℂ (B i p k) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp only [Matrix.diagonal_apply_eq]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single p]
    · simp only [Matrix.diagonal_apply_eq]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single k]
      · simp
      · intro l _ hl
        simp [Matrix.diagonal_apply_ne' _ hl]
      · simp
    · intro q _ hq
      simp [Matrix.diagonal_apply_ne _ hq]
    · simp
  · intro j _ hj
    simp [Matrix.diagonal_apply_ne _ hj]
  · simp

private lemma inner_one_re {n : ℕ} (A B : Tensor12 n) :
    (tensorInner (1 : Matrix (Fin n) (Fin n) ℂ) 1 A B).re =
      ∑ i : Fin n, ∑ p : Fin n, ∑ k : Fin n, (A i p k * starRingEnd ℂ (B i p k)).re := by
  simp only [tensorInner, ← Matrix.diagonal_one, diag_contract, one_mul, Complex.re_sum]

private lemma calabi_one {n : ℕ} (A : Tensor12 n) :
    calabiS (1 : Matrix (Fin n) (Fin n) ℂ) 1 A =
      ∑ i : Fin n, ∑ p : Fin n, ∑ k : Fin n, (A i p k * starRingEnd ℂ (A i p k)).re :=
  inner_one_re A A

private lemma self_re {z : ℂ} : (z * starRingEnd ℂ z).re = z.re * z.re + z.im * z.im := by
  simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]

private lemma self_re_nonneg (z : ℂ) : 0 ≤ (z * starRingEnd ℂ z).re := by
  rw [self_re]
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

private lemma calabi_one_nonneg {n : ℕ} (A : Tensor12 n) :
    0 ≤ calabiS (1 : Matrix (Fin n) (Fin n) ℂ) 1 A := by
  rw [calabi_one]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun p _ =>
    Finset.sum_nonneg fun k _ => self_re_nonneg _

private lemma mix_one {n : ℕ} (A B : Tensor12 n) :
    0 ≤ 2 * (tensorInner (1 : Matrix (Fin n) (Fin n) ℂ) 1 A B).re +
      calabiS 1 1 B + calabiS 1 1 A := by
  have h (z w : ℂ) :
      0 ≤ 2 * (z * starRingEnd ℂ w).re +
        (w * starRingEnd ℂ w).re + (z * starRingEnd ℂ z).re := by
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    nlinarith only [sq_nonneg (z.re + w.re), sq_nonneg (z.im + w.im)]
  rw [inner_one_re, calabi_one, calabi_one]
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum] using
    (Finset.sum_nonneg fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) =>
      Finset.sum_nonneg fun p (_ : p ∈ (Finset.univ : Finset (Fin n))) =>
        Finset.sum_nonneg fun k (_ : k ∈ (Finset.univ : Finset (Fin n))) =>
          h (A i p k) (B i p k))

private lemma ricci_diag {n : ℕ} (μ : Fin n → ℝ) (A : Tensor12 n) :
    ricciTerms (1 : Matrix (Fin n) (Fin n) ℂ) 1
        (-1 + Matrix.diagonal (fun i => (μ i : ℂ))) A =
      ∑ i : Fin n, ∑ p : Fin n, ∑ k : Fin n,
        (μ i + μ p - μ k - 1) * (A i p k * starRingEnd ℂ (A i p k)).re := by
  have hd : (-1 : Matrix (Fin n) (Fin n) ℂ) + Matrix.diagonal (fun i => (μ i : ℂ)) =
      Matrix.diagonal (fun i => ((μ i - 1 : ℝ) : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [sub_eq_add_neg, add_comm]
    · simp [Matrix.one_apply, Matrix.diagonal_apply, hij]
  unfold ricciTerms
  simp only [raiseRicci, one_mul, mul_one]
  rw [hd]
  simp only [← Matrix.diagonal_one, diag_contract, one_mul, mul_one,
    Complex.add_re, Complex.sub_re, Complex.re_sum]
  simp_rw [mul_assoc, Complex.re_ofReal_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ =>
    Finset.sum_congr rfl fun k _ => ?_
  ring

private lemma single_weight {n : ℕ} (i₀ i₁ : Fin n)
    (f : Fin n → Fin n → Fin n → ℝ) :
    let A : Tensor12 n := fun i p k => if i = i₀ ∧ p = i₀ ∧ k = i₁ then 1 else 0
    (∑ i : Fin n, ∑ p : Fin n, ∑ k : Fin n,
      f i p k * (A i p k * starRingEnd ℂ (A i p k)).re) = f i₀ i₀ i₁ := by
  intro A
  rw [Finset.sum_eq_single i₀]
  · rw [Finset.sum_eq_single i₀]
    · rw [Finset.sum_eq_single i₁]
      · simp [A]
      · intro k _ hk
        simp [A, hk]
      · simp
    · intro p _ hp
      simp [A, hp]
    · simp
  · intro i _ hi
    simp [A, hi]
  · simp

end OMA.S_mo_328246_proof

open OMA.S_mo_328246 OMA.S_mo_328246_proof

theorem OMA.solution : type_of% @OMA.S_mo_328246.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n g gInv nablaR nablaRhat Ψ normGradSq normBarGradSq hsym
    have htrace (i p k : Fin n) :
        lapPsiFromCurv gInv nablaR nablaRhat i p k =
          -nablaRicEndo gInv nablaR i p k +
            ∑ α : Fin n, ∑ β : Fin n, gInv β α * nablaRhat α i β p k := by
      simp only [lapPsiFromCurv, nablaRicEndo]
      simp_rw [hsym _ i _ p k, mul_add, mul_neg,
        Finset.sum_add_distrib, Finset.sum_neg_distrib]
    refine ⟨htrace, ?_⟩
    intro hRic hRhat
    have hlap (i p k : Fin n) : lapPsiFromCurv gInv nablaR nablaRhat i p k = 0 := by
      simp [htrace, hRic, hRhat]
    exact ⟨hlap, by simp [calabiLaplacianS, tensorInner, ricciTerms, raiseRicci, hlap]⟩
  · intro ρ S lapS lapRhoSq gradRhoSq normGradSq normBarGradSq innerGrad C R
      hS hG1 hG2 hC hR hlapS hgrad hlapRho hcs
    let A := ρ ^ 2 * (normGradSq + normBarGradSq)
    let B := 8 * C * R⁻¹ ^ 2 * S
    have hA : 0 ≤ A := by dsimp [A]; positivity
    have hB : 0 ≤ B := by dsimp [B]; positivity
    have hcoeff : 0 ≤ 8 * ρ ^ 2 * S * (normGradSq + normBarGradSq) := by positivity
    have hcs' : innerGrad ^ 2 ≤ A * B := by
      calc
        _ ≤ _ := hcs
        _ = (8 * ρ ^ 2 * S * (normGradSq + normBarGradSq)) * gradRhoSq := by ring
        _ ≤ (8 * ρ ^ 2 * S * (normGradSq + normBarGradSq)) * (C * R⁻¹ ^ 2) :=
          mul_le_mul_of_nonneg_left hgrad hcoeff
        _ = A * B := by dsimp [A, B]; ring
    have hsq : (2 * innerGrad) ^ 2 ≤ (A + B) ^ 2 := by
      nlinarith only [hcs', sq_nonneg (A - B)]
    have hi := (abs_le_of_sq_le_sq' hsq (add_nonneg hA hB)).1
    have h1 : A ≤ ρ ^ 2 * lapS := mul_le_mul_of_nonneg_left hlapS (sq_nonneg ρ)
    have h2 := mul_le_mul_of_nonneg_left hlapRho hS
    dsimp [B] at hi
    linarith only [hi, h1, h2]
  · intro n g gInv h Ψ hinv _
    have hraise : raiseRicci gInv (-g + h) = -gInv + gInv * h * gInv := by
      simp only [raiseRicci, Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg,
        Matrix.neg_mul, hinv, Matrix.one_mul]
    refine ⟨hraise, ?_⟩
    simp only [ricciTerms, hraise, calabiS, tensorInner, Matrix.add_apply, Matrix.neg_apply,
      add_mul, mul_add, neg_mul, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      Complex.add_re, Complex.sub_re, Complex.neg_re]
    ring
  · intro n μ Λ Ψ lapΨ normGradSq normBarGradSq hμ0 hμΛ
    dsimp only
    have hric : ricciTerms (1 : Matrix (Fin n) (Fin n) ℂ) 1
          (-1 + Matrix.diagonal (fun i => (μ i : ℂ))) Ψ ≥ -(1 + Λ) * calabiS 1 1 Ψ := by
      rw [ricci_diag, calabi_one]
      simp only [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun p _ =>
        Finset.sum_le_sum fun k _ => ?_
      exact mul_le_mul_of_nonneg_right
        (by linarith only [hμ0 i, hμ0 p, hμΛ k]) (self_re_nonneg _)
    refine ⟨calabi_one_nonneg Ψ, calabi_one_nonneg lapΨ, hric, ?_⟩
    unfold calabiLaplacianS
    linarith only [hric, mix_one lapΨ Ψ]
  · intro n hn C₁
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    have h01 : i₀ ≠ i₁ := by
      intro h
      have hv := congrArg Fin.val h
      simp [i₀, i₁] at hv
    let μ : Fin n → ℝ := fun i => if i = i₁ then max 1 (C₁ + 2) else 1
    let Ψ : Tensor12 n := fun i p k => if i = i₀ ∧ p = i₀ ∧ k = i₁ then 1 else 0
    have hS : calabiS (1 : Matrix (Fin n) (Fin n) ℂ) 1 Ψ = 1 := by
      rw [calabi_one]
      simpa only [one_mul] using single_weight i₀ i₁ (fun _ _ _ => 1)
    refine ⟨μ, Ψ, ?_, ?_, ?_⟩
    · intro i
      by_cases hi : i = i₁
      · simpa only [μ, hi, if_pos] using
          (lt_of_lt_of_le zero_lt_one (le_max_left (1 : ℝ) (C₁ + 2)))
      · simp [μ, hi]
    · rw [hS]
      exact zero_lt_one
    · rw [ricci_diag, hS]
      rw [show (∑ i : Fin n, ∑ p : Fin n, ∑ k : Fin n,
        (μ i + μ p - μ k - 1) * (Ψ i p k * starRingEnd ℂ (Ψ i p k)).re) =
          μ i₀ + μ i₀ - μ i₁ - 1 from
        single_weight i₀ i₁ (fun i p k => μ i + μ p - μ k - 1)]
      have hμ0 : μ i₀ = 1 := by simp [μ, h01]
      have hμ1 : C₁ + 2 ≤ μ i₁ := by simp [μ, le_max_right]
      linarith only [hμ0, hμ1]
