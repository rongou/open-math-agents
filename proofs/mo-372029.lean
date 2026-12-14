import OMAStatements.S_mo_372029
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs

open OMA.S_mo_372029

private lemma sum_nonneg_weights {N : ℕ} (w : Fin N → ℝ) (hw : ∀ k, 0 < w k)
    (s : ℝ) (c : Fin N → ℝ) :
    0 ≤ ∑ k : Fin N, w k ^ (2 * s) * (c k) ^ 2 :=
  Finset.sum_nonneg fun k _ => mul_nonneg (Real.rpow_nonneg (hw k).le _) (sq_nonneg _)

private lemma sum_mul_sq_le {N : ℕ} (u v : Fin N → ℝ) :
    (∑ k : Fin N, u k * v k) ^ 2 ≤ (∑ k : Fin N, u k ^ 2) * (∑ k : Fin N, v k ^ 2) :=
  Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v

theorem OMA.solution : type_of% @OMA.S_mo_372029.main := by
  intro N w hw s
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c
    constructor
    · intro h
      have hsum : ∑ k : Fin N, w k ^ (2 * s) * (c k) ^ 2 = 0 :=
        (Real.sqrt_eq_zero (sum_nonneg_weights w hw s c)).mp h
      funext k
      have hk : w k ^ (2 * s) * (c k) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
          mul_nonneg (Real.rpow_nonneg (hw j).le _) (sq_nonneg _)).mp hsum k (Finset.mem_univ k)
      have hwpos : 0 < w k ^ (2 * s) := Real.rpow_pos_of_pos (hw k) _
      have hcsq : (c k) ^ 2 = 0 := (mul_eq_zero.mp hk).resolve_left hwpos.ne'
      exact sq_eq_zero_iff.mp hcsq
    · rintro rfl
      simp [homSobolevNorm]
  · intro a c
    unfold homSobolevNorm
    have hrewrite : ∑ k : Fin N, w k ^ (2 * s) * ((a • c) k) ^ 2 =
        a ^ 2 * ∑ k : Fin N, w k ^ (2 * s) * (c k) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [hrewrite, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs]
  · intro c d
    unfold homSobolevNorm
    set A := ∑ k : Fin N, w k ^ (2 * s) * (c k) ^ 2
    set B := ∑ k : Fin N, w k ^ (2 * s) * (d k) ^ 2
    set C := ∑ k : Fin N, w k ^ (2 * s) * ((c + d) k) ^ 2
    have hA : 0 ≤ A := sum_nonneg_weights w hw s c
    have hB : 0 ≤ B := sum_nonneg_weights w hw s d
    have hC : 0 ≤ C := sum_nonneg_weights w hw s (c + d)
    have hcs : (∑ k : Fin N, (w k ^ s * c k) * (w k ^ s * d k)) ^ 2 ≤ A * B := by
      have h1 := sum_mul_sq_le (fun k => w k ^ s * c k) (fun k => w k ^ s * d k)
      have hAeq : ∑ k : Fin N, (w k ^ s * c k) ^ 2 = A := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (hw k).le]
        ring_nf
      have hBeq : ∑ k : Fin N, (w k ^ s * d k) ^ 2 = B := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (hw k).le]
        ring_nf
      simpa only [hAeq, hBeq] using h1
    have hcross : ∑ k : Fin N, (w k ^ s * c k) * (w k ^ s * d k) ≤ Real.sqrt A * Real.sqrt B := by
      rw [← Real.sqrt_mul hA]
      exact Real.le_sqrt_of_sq_le hcs
    have hCeq : C = A + B + 2 * ∑ k : Fin N, (w k ^ s * c k) * (w k ^ s * d k) := by
      simp only [C, A, B, Pi.add_apply]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hpow : w k ^ s * w k ^ s = w k ^ (2 * s) := by
        rw [← Real.rpow_add (hw k), two_mul]
      calc w k ^ (2 * s) * (c k + d k) ^ 2
          = w k ^ (2 * s) * c k ^ 2 + w k ^ (2 * s) * d k ^ 2 + 2 * (w k ^ (2 * s) * (c k * d k)) := by ring
        _ = w k ^ (2 * s) * c k ^ 2 + w k ^ (2 * s) * d k ^ 2 + 2 * ((w k ^ s * c k) * (w k ^ s * d k)) := by
            rw [← hpow]; ring
    rw [Real.sqrt_le_iff]
    refine ⟨add_nonneg (Real.sqrt_nonneg A) (Real.sqrt_nonneg B), ?_⟩
    have hsq : (Real.sqrt A + Real.sqrt B) ^ 2 = A + B + 2 * (Real.sqrt A * Real.sqrt B) := by
      rw [add_sq, Real.sq_sqrt hA, Real.sq_sqrt hB]
      ring
    rw [hCeq, hsq]
    linarith
  · intro s₁ s₂ c
    unfold homSobolevNorm
    set A := ∑ k : Fin N, w k ^ (2 * s₁) * (c k) ^ 2
    set B := ∑ k : Fin N, w k ^ (2 * s₂) * (c k) ^ 2
    have hA : 0 ≤ A := sum_nonneg_weights w hw s₁ c
    have hB : 0 ≤ B := sum_nonneg_weights w hw s₂ c
    have hM : 0 ≤ ∑ k : Fin N, w k ^ (2 * ((s₁ + s₂) / 2)) * (c k) ^ 2 :=
      sum_nonneg_weights w hw ((s₁ + s₂) / 2) c
    rw [Real.sq_sqrt hM, ← Real.sqrt_mul hA]
    refine Real.le_sqrt_of_sq_le ?_
    have hcs := sum_mul_sq_le (fun k => w k ^ s₁ * c k) (fun k => w k ^ s₂ * c k)
    have hAeq : ∑ k : Fin N, (w k ^ s₁ * c k) ^ 2 = A := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (hw k).le]
      ring_nf
    have hBeq : ∑ k : Fin N, (w k ^ s₂ * c k) ^ 2 = B := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (hw k).le]
      ring_nf
    have hMeq : ∑ k : Fin N, (w k ^ s₁ * c k) * (w k ^ s₂ * c k) =
        ∑ k : Fin N, w k ^ (2 * ((s₁ + s₂) / 2)) * (c k) ^ 2 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hexp : 2 * ((s₁ + s₂) / 2) = s₁ + s₂ := by ring
      rw [hexp, Real.rpow_add (hw k)]
      ring
    simpa only [hAeq, hBeq, hMeq] using hcs
