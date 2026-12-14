import OMAReductions.R_OeisA197630_conjecture_R2
import Mathlib

open OeisA197630

lemma oma_floor_lower (x P : ℤ) (hP : 0 < P) : x - P + 1 ≤ P * (x / P) := by
  have h1 := Int.mul_ediv_add_emod x P
  have h2 := Int.emod_lt_of_pos x hP
  linarith

lemma oma_floor_upper (y P : ℤ) (hP : 0 < P) : P * (y / P) ≤ y := by
  have h1 := Int.mul_ediv_add_emod y P
  have h2 := Int.emod_nonneg y hP.ne'
  linarith

lemma oma_arith (P x A B F S tA tB W : ℤ) (hP : 0 < P) (hx : 5 ≤ x) (hPx : P = x + 2)
    (hA : x ^ 6 ≤ A) (hsum : tA + tB ≤ S) (f1 : A - 1 - P + 1 ≤ P * tA)
    (f2 : B - 1 - P + 1 ≤ P * tB) (f3 : P * W ≤ F + 1) (hF : F ≤ B) :
    3 * P ≤ S - W := by
  subst hPx
  have h2 : 25 ≤ x ^ 2 := by nlinarith
  have h4 : 625 ≤ x ^ 4 := by nlinarith
  have h6 : 625 * x ^ 2 ≤ x ^ 6 := by
    nlinarith [mul_le_mul_of_nonneg_right h4 (sq_nonneg x)]
  have h5x : 5 * x ≤ x * x := mul_le_mul_of_nonneg_right hx (by linarith)
  have hS : (x + 2) * (tA + tB) ≤ (x + 2) * S := mul_le_mul_of_nonneg_left hsum hP.le
  by_contra hc
  have hc' : S - W ≤ 3 * (x + 2) - 1 := by omega
  have hm := mul_le_mul_of_nonneg_left hc' hP.le
  nlinarith

lemma oma_core (q : ℕ) :
    3 * ((q + 7 : ℕ) : ℤ) ≤
      (∑ k ∈ Finset.Ico 1 (q + 7), (((k : ℤ) ^ (q + 6) - 1) / ((q + 7 : ℕ) : ℤ)))
        - (((q + 6).factorial : ℤ) + 1) / ((q + 7 : ℕ) : ℤ) := by
  have hP : (0 : ℤ) < ((q + 7 : ℕ) : ℤ) := by positivity
  have term_nonneg : ∀ k ∈ Finset.Ico 1 (q + 7),
      (0 : ℤ) ≤ (((k : ℤ) ^ (q + 6) - 1) / ((q + 7 : ℕ) : ℤ)) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have : (1 : ℤ) ≤ (k : ℤ) ^ (q + 6) := one_le_pow₀ (by exact_mod_cast hk1)
    exact Int.ediv_nonneg (by linarith) hP.le
  have sub : ({q + 5, q + 6} : Finset ℕ) ⊆ Finset.Ico 1 (q + 7) := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rw [Finset.mem_Ico]
    omega
  have sum_ge := Finset.sum_le_sum_of_subset_of_nonneg sub (fun k hk _ => term_nonneg k hk)
  rw [Finset.sum_pair (by omega)] at sum_ge
  have hfac : (((q + 6).factorial : ℕ) : ℤ) ≤ ((q + 6 : ℕ) : ℤ) ^ (q + 6) := by
    rw [← Nat.cast_pow]
    exact Nat.cast_le.mpr (Nat.factorial_le_pow _)
  have hA : (((q + 5 : ℕ) : ℤ)) ^ 6 ≤ (((q + 5 : ℕ) : ℤ)) ^ (q + 6) :=
    pow_le_pow_right₀ (by push_cast; omega) (by omega)
  have hx : (5 : ℤ) ≤ ((q + 5 : ℕ) : ℤ) := by push_cast; omega
  have hPx : ((q + 7 : ℕ) : ℤ) = ((q + 5 : ℕ) : ℤ) + 2 := by push_cast; ring
  have f1 := oma_floor_lower ((((q + 5 : ℕ) : ℤ)) ^ (q + 6) - 1) ((q + 7 : ℕ) : ℤ) hP
  have f2 := oma_floor_lower ((((q + 6 : ℕ) : ℤ)) ^ (q + 6) - 1) ((q + 7 : ℕ) : ℤ) hP
  have f3 := oma_floor_upper ((((q + 6).factorial : ℕ) : ℤ) + 1) ((q + 7 : ℕ) : ℤ) hP
  exact oma_arith _ _ _ _ _ _ _ _ _ hP hx hPx hA sum_ge f1 f2 f3 hfac

lemma oma_fin (X P : ℤ) (hP : 0 < P) (h : 3 * P ≤ X) : 2 < (X / P).natAbs := by
  have h3 := Int.le_ediv_of_mul_le hP h
  omega

theorem OMA.solution : OMA.R_OeisA197630_conjecture_R2.H2 := by
  intro p _ hp
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 7 := ⟨p - 7, by omega⟩
  unfold lerchQuotient fermatQuotient wilsonQuotient
  have e1 : q + 7 - 1 = q + 6 := by omega
  simp only [e1]
  exact oma_fin _ _ (by positivity) (oma_core q)
