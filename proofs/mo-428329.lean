import OMAStatements.S_mo_428329

open OMA.S_mo_428329

namespace OMA.P_mo_428329
open Polynomial

lemma pair (u v : ℂ) (huv : u ≠ v) (n : ℕ) :
    u ^ n + v ^ n ≠ 0 ∨ u ^ (n + 1) + v ^ (n + 1) ≠ 0 := by
  by_contra h
  push_neg at h
  obtain ⟨h1, h2⟩ := h
  have h3 : (u - v) * v ^ n = 0 := by linear_combination u * h1 - h2
  rcases mul_eq_zero.mp h3 with h4 | h4
  · exact huv (sub_eq_zero.mp h4)
  · have h5 : u ^ n = 0 := by linear_combination h1 - h4
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp at h4
    · have hu : u = 0 := (pow_eq_zero_iff hn.ne').mp h5
      have hv : v = 0 := (pow_eq_zero_iff hn.ne').mp h4
      exact huv (hu.trans hv.symm)

lemma four (P : ℕ → Prop) [DecidablePred P] (a b c d : ℕ) (ha : P a) (hb : P b) (hc : P c)
    (hd : P d) (h1 : 1 ≤ a) (hab : a < b) (hbc : b < c) (hcd : c < d) (h9 : d ≤ 9) :
    4 ≤ ((Finset.Icc 1 9).filter P).card := by
  have hcard : ({a, b, c, d} : Finset ℕ).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair (by omega)]
    · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  rw [← hcard]
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rw [Finset.mem_filter, Finset.mem_Icc]
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨⟨by omega, by omega⟩, ha⟩
  · exact ⟨⟨by omega, by omega⟩, hb⟩
  · exact ⟨⟨by omega, by omega⟩, hc⟩
  · exact ⟨⟨by omega, by omega⟩, hd⟩

lemma card4 (P : ℕ → Prop) [DecidablePred P] (h1 : P 1 ∨ P 2) (h2 : P 3 ∨ P 4)
    (h3 : P 5 ∨ P 6) (h4 : P 7 ∨ P 8) : 4 ≤ ((Finset.Icc 1 9).filter P).card := by
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
    rcases h4 with h4 | h4 <;>
    exact four P _ _ _ _ h1 h2 h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)

end OMA.P_mo_428329

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_428329.main := by
  intro hall
  have hf : ((X + C (1:ℂ)) ^ 10 + X ^ 10 : ℂ[X]).natDegree = 10 := by compute_degree!
  obtain ⟨g, y, hmon, hdeg, hcard, heq⟩ := hall _ hf
  have hint : IsIntegral ℂ[X] y := by
    refine ⟨g.map (algebraMap ℂ ℂ[X]) - C ((X + C (1:ℂ)) ^ 10 + X ^ 10), ?_, ?_⟩
    · apply Monic.sub_of_left (hmon.map _)
      calc (C ((X + C (1:ℂ)) ^ 10 + X ^ 10)).degree ≤ 0 := degree_C_le
        _ < _ := by
          rw [degree_map, degree_eq_natDegree hmon.ne_zero, hdeg]; norm_num
    · rw [← aeval_def, map_sub, aeval_map_algebraMap, heq, aeval_C, sub_self]
  obtain ⟨p, hp⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  rw [← hp, aeval_algebraMap_apply] at heq
  have hcomp : g.comp p = (X + C (1:ℂ)) ^ 10 + X ^ 10 := by
    rw [comp_eq_aeval]; exact (IsFractionRing.injective ℂ[X] (RatFunc ℂ)) heq
  have hpdeg : p.natDegree = 1 := by
    have := congrArg natDegree hcomp
    rw [natDegree_comp, hdeg, hf] at this
    omega
  have hp1 : p = C (p.coeff 1) * X + C (p.coeff 0) := eq_X_add_C_of_natDegree_le_one hpdeg.le
  set a := p.coeff 1 with ha_def
  set b := p.coeff 0 with hb_def
  have ha : a ≠ 0 := by
    have hp0 : p ≠ 0 := by rintro rfl; simp at hpdeg
    have := leadingCoeff_ne_zero.mpr hp0
    rwa [leadingCoeff, hpdeg] at this
  have hpq : p.comp (C a⁻¹ * (X - C b)) = X := by
    rw [hp1]
    simp only [add_comp, mul_comp, C_comp, X_comp]
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ ha, C_1, one_mul, sub_add_cancel]
  have hg : g = ((X + C (1:ℂ)) ^ 10 + X ^ 10).comp (C a⁻¹ * (X - C b)) := by
    rw [← hcomp, comp_assoc, hpq, comp_X]
  have h1 : C a⁻¹ * C a = (1 : ℂ[X]) := by rw [← C_mul, inv_mul_cancel₀ ha, C_1]
  have e1 : C a⁻¹ * (X - C b) + C 1 = C a⁻¹ * (X + C (a - b)) := by
    rw [C_1, map_sub]; linear_combination (-1 : ℂ[X]) * h1
  have e2 : C a⁻¹ * (X - C b) = C a⁻¹ * (X + C (-b)) := by
    rw [map_neg]; ring
  have hg2 : g = C (a⁻¹ ^ 10) * ((X + C (a - b)) ^ 10 + (X + C (-b)) ^ 10) := by
    rw [hg]
    simp only [add_comp, pow_comp, X_comp, C_comp]
    rw [e1, e2, mul_pow, mul_pow, ← mul_add, ← C_pow]
  have hnz : ∀ k n : ℕ, k + n = 10 → (a - b) ^ n + (-b) ^ n ≠ 0 → g.coeff k ≠ 0 := by
    intro k n hkn h
    have hk : 10 - k = n := by omega
    rw [hg2, coeff_C_mul, coeff_add, coeff_X_add_C_pow, coeff_X_add_C_pow, hk]
    have hch : ((Nat.choose 10 k : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega : k ≤ 10)).ne'
    have : a⁻¹ ^ 10 * ((a - b) ^ n * (Nat.choose 10 k : ℂ) + (-b) ^ n * (Nat.choose 10 k : ℂ))
        = a⁻¹ ^ 10 * (Nat.choose 10 k : ℂ) * ((a - b) ^ n + (-b) ^ n) := by ring
    rw [this]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (inv_ne_zero ha)) hch) h
  have huv : a - b ≠ -b := by
    intro h; apply ha; linear_combination h
  have hpair : ∀ k n : ℕ, k + n = 9 → g.coeff k ≠ 0 ∨ g.coeff (k + 1) ≠ 0 := by
    intro k n hkn
    rcases OMA.P_mo_428329.pair (a - b) (-b) huv n with h | h
    · exact Or.inr (hnz (k + 1) n (by omega) h)
    · exact Or.inl (hnz k (n + 1) (by omega) h)
  have h4 := OMA.P_mo_428329.card4 (fun k => g.coeff k ≠ 0) (hpair 1 8 rfl) (hpair 3 6 rfl)
    (hpair 5 4 rfl) (hpair 7 2 rfl)
  omega
