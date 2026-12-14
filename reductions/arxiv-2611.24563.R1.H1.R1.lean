import OMAReductions.R_arxiv_2611_24563_R1
import Mathlib

open scoped BigOperators
open Polynomial
open OMA.S_arxiv_2611_24563 (chernAtOne schurCoefficient)
open OMA.R_arxiv_2611_24563_R1 (schurCoefficient_zero schurCoefficient_zero_zero
  schurCoefficient_succ_zero_zero schurCoefficient_succ_zero_succ)

namespace OMA.R_arxiv_2611_24563_R1_H1_R1

/-- Interior positivity of the reduced Schur polynomial for `j = 1` and `k ≥ 6`. -/
def H1 : Prop :=
  ∀ k : ℕ, 6 ≤ k →
    ∀ F : Polynomial ℚ,
      (∀ d : ℕ, (OMA.S_arxiv_2611_24563.schurCoefficient k 1 d : ℚ) =
        ((Finset.range k).prod (fun i => ((d : ℚ) + 1 - (i : ℚ)))) *
          F.eval ((d : ℚ) + 1 - (k : ℚ))) →
      ∀ r : ℕ, 1 ≤ r → r < k → 0 < F.coeff r

/-- Interior positivity of the reduced Schur polynomial for `2 ≤ j`, `2j ≤ k`, and `k ≥ 6`. -/
def H2 : Prop :=
  ∀ k j : ℕ, 6 ≤ k → 2 ≤ j → 2 * j ≤ k →
    ∀ F : Polynomial ℚ,
      (∀ d : ℕ, (OMA.S_arxiv_2611_24563.schurCoefficient k j d : ℚ) =
        ((Finset.range k).prod (fun i => ((d : ℚ) + 1 - (i : ℚ)))) *
          F.eval ((d : ℚ) + 1 - (k : ℚ))) →
      ∀ r : ℕ, 1 ≤ r → r < k → 0 < F.coeff r

/-! ### Part 1: Discrete antiderivatives and Nørlund-Stirling polynomials for all `m` -/

lemma X_add_one_pow_sub_X_pow_deg_coeff (n : ℕ) :
    ((Polynomial.X + 1 : Polynomial ℚ) ^ (n + 1) - Polynomial.X ^ (n + 1)).natDegree ≤ n ∧
      ((Polynomial.X + 1 : Polynomial ℚ) ^ (n + 1) - Polynomial.X ^ (n + 1)).coeff n =
        ((n + 1 : ℕ) : ℚ) := by
  have hexp : (Polynomial.X + 1 : Polynomial ℚ) ^ (n + 1) - Polynomial.X ^ (n + 1) =
      ∑ i ∈ Finset.range (n + 1),
        Polynomial.C (((n + 1).choose i : ℕ) : ℚ) * Polynomial.X ^ i := by
    rw [add_pow, Finset.sum_range_succ]
    simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one, add_sub_cancel_right]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_comm]
  rw [hexp]
  constructor
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range] at hi
    simp [show m ≠ i by omega]
  · simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single n]
    · simp [Nat.choose_succ_self_right]
    · intro b _ hbn; simp [Ne.symm hbn]
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))

lemma exists_discrete_antideriv :
    ∀ (N : ℕ) (P : Polynomial ℚ), P.natDegree ≤ N →
      ∃ Q : Polynomial ℚ, Q.natDegree ≤ N + 1 ∧ Q.eval 0 = 0 ∧
        (∀ x : ℚ, Q.eval (x + 1) - Q.eval x = P.eval x) ∧
        Q.coeff (N + 1) = P.coeff N / ((N + 1 : ℕ) : ℚ) := by
  intro N
  induction N with
  | zero =>
    intro P hdeg
    set a := P.coeff 0
    have hP : P = Polynomial.C a := Polynomial.eq_C_of_natDegree_le_zero hdeg
    refine ⟨Polynomial.C a * Polynomial.X, ?_, ?_, ?_, ?_⟩
    · exact (Polynomial.natDegree_C_mul_le a Polynomial.X).trans (by simp)
    · simp
    · intro x; rw [hP]; simp; ring
    · simp [a]
  | succ N ih =>
    intro P hdeg
    set a := P.coeff (N + 1)
    set Q₀ : Polynomial ℚ := Polynomial.C (a / ((N + 2 : ℕ) : ℚ)) * Polynomial.X ^ (N + 2)
    set D₀ : Polynomial ℚ :=
      Polynomial.C (a / ((N + 2 : ℕ) : ℚ)) *
        ((Polynomial.X + 1 : Polynomial ℚ) ^ (N + 2) - Polynomial.X ^ (N + 2))
    set R : Polynomial ℚ := P - D₀
    have hD₀ := X_add_one_pow_sub_X_pow_deg_coeff (N + 1)
    have hD₀_deg : ((Polynomial.X + 1 : Polynomial ℚ) ^ (N + 2) - Polynomial.X ^ (N + 2)).natDegree ≤ N + 1 := by
      simpa [Nat.add_assoc] using hD₀.1
    have hD₀_coeff : ((Polynomial.X + 1 : Polynomial ℚ) ^ (N + 2) - Polynomial.X ^ (N + 2)).coeff (N + 1) =
        ((N + 2 : ℕ) : ℚ) := by
      simpa [Nat.add_assoc] using hD₀.2
    have hRdeg : R.natDegree ≤ N := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
      dsimp [R, D₀]
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      by_cases hm1 : m = N + 1
      · subst hm1
        rw [hD₀_coeff]
        have hne : ((N + 2 : ℕ) : ℚ) ≠ 0 := by positivity
        dsimp [a]
        field_simp [hne]
        ring
      · have hP0 : P.coeff m = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have hD0 : ((Polynomial.X + 1 : Polynomial ℚ) ^ (N + 2) - Polynomial.X ^ (N + 2)).coeff m = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hD₀_deg (by omega))
        simp [hP0, hD0]
    obtain ⟨Q₁, hQ₁deg, hQ₁zero, hQ₁diff, _⟩ := ih R hRdeg
    refine ⟨Q₀ + Q₁, ?_, ?_, ?_, ?_⟩
    · calc (Q₀ + Q₁).natDegree ≤ max Q₀.natDegree Q₁.natDegree := Polynomial.natDegree_add_le _ _
        _ ≤ N + 2 := max_le
            ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))
            (by omega)
    · simp [Q₀, hQ₁zero]
    · intro x
      have hQ₀diff : Q₀.eval (x + 1) - Q₀.eval x = D₀.eval x := by
        simp [Q₀, D₀]; ring
      have hR : R.eval x = P.eval x - D₀.eval x := by simp [R]
      simp only [Polynomial.eval_add]
      linarith [hQ₁diff x]
    · have hQ₁c : Q₁.coeff (N + 2) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [Polynomial.coeff_add, hQ₁c, add_zero]
      simp [Q₀, a]
      ring

lemma falling_prod_dvd_of_roots (m : ℕ) (Q : Polynomial ℚ)
    (hroots : ∀ i ∈ Finset.range m, Q.eval ((i : ℚ) - 1) = 0) :
    (∏ i ∈ Finset.range m, (Polynomial.X + 1 - Polynomial.C (i : ℚ))) ∣ Q := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hprev : (∏ i ∈ Finset.range m, (Polynomial.X + 1 - Polynomial.C (i : ℚ))) ∣ Q :=
      ih fun i hi => hroots i (Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega))
    obtain ⟨H, hQH⟩ := hprev
    have hm_root : Q.eval ((m : ℚ) - 1) = 0 := hroots m (Finset.mem_range.mpr (by omega))
    rw [hQH, Polynomial.eval_mul, Polynomial.eval_prod] at hm_root
    have hprod_ne : (∏ i ∈ Finset.range m, (((m : ℚ) - 1) + 1 - (i : ℚ))) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro i hi
      rw [Finset.mem_range] at hi
      have him : (i : ℚ) < (m : ℚ) := by exact_mod_cast hi
      linarith
    have hHroot : H.eval ((m : ℚ) - 1) = 0 := by
      rcases mul_eq_zero.mp hm_root with h1 | h2
      · exfalso
        apply hprod_ne
        simpa [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
          Polynomial.eval_one] using h1
      · exact h2
    have hdvd : (Polynomial.X - Polynomial.C ((m : ℚ) - 1)) ∣ H :=
      Polynomial.dvd_iff_isRoot.mpr hHroot
    obtain ⟨H', hHH'⟩ := hdvd
    have hlin : Polynomial.X + 1 - Polynomial.C (m : ℚ) = Polynomial.X - Polynomial.C ((m : ℚ) - 1) := by
      rw [map_sub, map_one]; ring
    refine ⟨H', ?_⟩
    rw [Finset.prod_range_succ, hlin, hQH, hHH']
    ring

lemma schurCoefficient_zero_eq_zero_of_lt (m d : ℕ) (h : d + 1 < m) :
    schurCoefficient m 0 d = 0 := by
  rw [schurCoefficient_zero]
  have hemp : ((Finset.univ : Finset (Fin (d + 1))).powersetCard m) = ∅ := by
    rw [Finset.powersetCard_eq_empty]
    simp [h]
  simp [hemp]

lemma falling_prod_monic_deg (m : ℕ) :
    (∏ i ∈ Finset.range m, (Polynomial.X + 1 - Polynomial.C (i : ℚ))).Monic ∧
      (∏ i ∈ Finset.range m, (Polynomial.X + 1 - Polynomial.C (i : ℚ))).natDegree = m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hfac : (Polynomial.X + 1 - Polynomial.C (m : ℚ)).Monic ∧
        (Polynomial.X + 1 - Polynomial.C (m : ℚ)).natDegree = 1 := by
      have heq : Polynomial.X + 1 - Polynomial.C (m : ℚ) = Polynomial.X - Polynomial.C ((m : ℚ) - 1) := by
        rw [map_sub, map_one]; ring
      rw [heq]
      exact ⟨Polynomial.monic_X_sub_C _, Polynomial.natDegree_X_sub_C _⟩
    rw [Finset.prod_range_succ]
    refine ⟨ih.1.mul hfac.1, ?_⟩
    rw [ih.1.natDegree_mul hfac.1, ih.2, hfac.2]

private lemma coeff_mul_top (p q : Polynomial ℚ) (n m : ℕ)
    (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ m) :
    (p * q).coeff (n + m) = p.coeff n * q.coeff m := by
  rw [OMA.R_arxiv_2611_24563_R1.coeff_mul_range, Finset.sum_eq_single n]
  · simp
  · intro a ha hne
    rw [Finset.mem_range] at ha
    by_cases hgt : n < a
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp hgt), zero_mul]
    · have hb : m < n + m - a := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq hb), mul_zero]
  · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))

private lemma coeff_comp_X_add_C (P : Polynomial ℚ) (c : ℚ) (n : ℕ) (hPn : P.natDegree ≤ n) :
    (P.comp (Polynomial.X + Polynomial.C c)).coeff n = P.coeff n := by
  rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def, Polynomial.finsetSum_coeff]
  have hsub : P.support ⊆ Finset.range (P.natDegree + 1) := fun k hk =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp k hk))
  have heq1 : (∑ k ∈ P.support, (Polynomial.C (P.coeff k) * (Polynomial.X + Polynomial.C c) ^ k).coeff n) =
      ∑ k ∈ Finset.range (P.natDegree + 1),
        (Polynomial.C (P.coeff k) * (Polynomial.X + Polynomial.C c) ^ k).coeff n := by
    refine Finset.sum_subset hsub fun k _ hnot => ?_
    rw [Polynomial.notMem_support_iff.mp hnot, map_zero, zero_mul, Polynomial.coeff_zero]
  rw [heq1]
  have hterm : ∀ k ∈ Finset.range (P.natDegree + 1),
      (Polynomial.C (P.coeff k) * (Polynomial.X + Polynomial.C c) ^ k).coeff n =
        if k = n then P.coeff n else 0 := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [Polynomial.coeff_C_mul]
    by_cases hkn : k = n
    · subst hkn
      set q : Polynomial ℚ := (Polynomial.X + Polynomial.C c) ^ k
      have hmon : q.Monic := (Polynomial.monic_X_add_C c).pow k
      have hdegk : q.natDegree = k := by
        dsimp [q]; rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
      have htop : q.coeff k = 1 := by
        rw [← hdegk, Polynomial.coeff_natDegree, hmon.leadingCoeff]
      rw [if_pos rfl, htop, mul_one]
    · have hlt : k < n := by omega
      have hdegk : ((Polynomial.X + Polynomial.C c) ^ k).natDegree < n := by
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]; exact hlt
      rw [if_neg hkn, Polynomial.coeff_eq_zero_of_natDegree_lt hdegk, mul_zero]
  rw [Finset.sum_congr rfl hterm]
  by_cases hne : n ∈ Finset.range (P.natDegree + 1)
  · rw [Finset.sum_eq_single n]
    · simp
    · intro b _ hbn; simp [hbn]
    · intro h; exact False.elim (h hne)
  · rw [Finset.mem_range] at hne
    have hP0 : P.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hP0]
    refine Finset.sum_eq_zero fun b hb => ?_
    rw [Finset.mem_range] at hb
    simp [show b ≠ n by omega]

lemma exists_norlund_stirling_poly (m : ℕ) :
    ∃ G : Polynomial ℚ, G.natDegree ≤ m ∧
      (∀ d : ℕ, (schurCoefficient m 0 d : ℚ) =
        ((Finset.range m).prod (fun i => ((d : ℚ) + 1 - (i : ℚ)))) *
          G.eval ((d : ℚ) + 1 - (m : ℚ))) ∧
      G.coeff m = 1 / ((2 : ℚ) ^ m * (m.factorial : ℚ)) := by
  induction m with
  | zero =>
    refine ⟨1, by simp, fun d => by simp [schurCoefficient_zero_zero], by simp⟩
  | succ m ih =>
    obtain ⟨G, hGdeg, hGeval, hGlead⟩ := ih
    set Fp : Polynomial ℚ := ∏ i ∈ Finset.range m, (Polynomial.X + 1 - Polynomial.C (i : ℚ))
    have hFp := falling_prod_monic_deg m
    set Gs : Polynomial ℚ := G.comp (Polynomial.X + Polynomial.C (1 - (m : ℚ)))
    have hGs_deg : Gs.natDegree ≤ m := by
      calc Gs.natDegree ≤ G.natDegree * (Polynomial.X + Polynomial.C (1 - (m : ℚ))).natDegree :=
            Polynomial.natDegree_comp_le
        _ ≤ m * 1 := by
            have hlin : (Polynomial.X + Polynomial.C (1 - (m : ℚ))).natDegree = 1 :=
              Polynomial.natDegree_X_add_C _
            rw [hlin]; omega
        _ = m := mul_one m
    have hGs_coeff : Gs.coeff m = G.coeff m := coeff_comp_X_add_C G (1 - (m : ℚ)) m hGdeg
    have hX1_mon : (Polynomial.X + 1 : Polynomial ℚ).Monic := by
      rw [← Polynomial.C_1]; exact Polynomial.monic_X_add_C 1
    have hX1_deg : (Polynomial.X + 1 : Polynomial ℚ).natDegree = 1 := by
      rw [← Polynomial.C_1]; exact Polynomial.natDegree_X_add_C 1
    set P : Polynomial ℚ := (Polynomial.X + 1) * Fp * Gs
    have hPdeg : P.natDegree ≤ 2 * m + 1 := by
      have h1 : ((Polynomial.X + 1) * Fp).natDegree ≤ m + 1 := by
        calc ((Polynomial.X + 1) * Fp).natDegree
            ≤ (Polynomial.X + 1 : Polynomial ℚ).natDegree + Fp.natDegree := Polynomial.natDegree_mul_le
          _ = 1 + m := by rw [hX1_deg, hFp.2]
          _ = m + 1 := by omega
      calc P.natDegree ≤ ((Polynomial.X + 1) * Fp).natDegree + Gs.natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ (m + 1) + m := add_le_add h1 hGs_deg
        _ = 2 * m + 1 := by omega
    have hPlead : P.coeff (2 * m + 1) = 1 / ((2 : ℚ) ^ m * (m.factorial : ℚ)) := by
      have hmon1 : ((Polynomial.X + 1) * Fp).Monic := hX1_mon.mul hFp.1
      have hdeg1 : ((Polynomial.X + 1) * Fp).natDegree = m + 1 := by
        rw [hX1_mon.natDegree_mul hFp.1, hX1_deg, hFp.2]; omega
      have hmulc := coeff_mul_top ((Polynomial.X + 1) * Fp) Gs (m + 1) m (le_of_eq hdeg1) hGs_deg
      rw [show (m + 1) + m = 2 * m + 1 by omega] at hmulc
      rw [show P = ((Polynomial.X + 1) * Fp) * Gs by rfl, hmulc, ← hdeg1,
        Polynomial.coeff_natDegree, hmon1.leadingCoeff, one_mul, hGs_coeff, hGlead]
    obtain ⟨Q, hQdeg, hQzero, hQdiff, hQlead⟩ := exists_discrete_antideriv (2 * m + 1) P hPdeg
    have hQeval : ∀ d : ℕ, (schurCoefficient (m + 1) 0 d : ℚ) = Q.eval (d : ℚ) := by
      intro d
      induction d with
      | zero =>
        simp [schurCoefficient_succ_zero_zero, hQzero]
      | succ d ihd =>
        have hstep : (schurCoefficient (m + 1) 0 (d + 1) : ℚ) =
            (schurCoefficient (m + 1) 0 d : ℚ) + ((d + 1 : ℕ) : ℚ) * (schurCoefficient m 0 d : ℚ) := by
          exact_mod_cast schurCoefficient_succ_zero_succ m d
        have hPd : P.eval (d : ℚ) = ((d + 1 : ℕ) : ℚ) * (schurCoefficient m 0 d : ℚ) := by
          rw [hGeval d]
          simp only [P, Fp, Gs, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
            Polynomial.eval_one, Polynomial.eval_prod, Polynomial.eval_sub,
            Polynomial.eval_C, Polynomial.eval_comp]
          have harg : (d : ℚ) + (1 - (m : ℚ)) = (d : ℚ) + 1 - (m : ℚ) := by ring
          rw [harg]; push_cast; ring
        have hdiff := hQdiff (d : ℚ)
        push_cast
        linarith
    have hQroots : ∀ i ∈ Finset.range (m + 1), Q.eval ((i : ℚ) - 1) = 0 := by
      intro i hi
      rw [Finset.mem_range] at hi
      rcases i with _ | i
      · have hdiff := hQdiff (-1 : ℚ)
        have hPneg1 : P.eval (-1 : ℚ) = 0 := by
          simp [P]
        have h0 : (-1 : ℚ) + 1 = 0 := by ring
        rw [h0, hQzero, hPneg1] at hdiff
        simp only [Nat.cast_zero, zero_sub]
        linarith
      · have heq : ((i + 1 : ℕ) : ℚ) - 1 = (i : ℚ) := by push_cast; ring
        rw [heq, ← hQeval i, schurCoefficient_zero_eq_zero_of_lt (m + 1) i (by omega)]
        simp
    obtain ⟨H, hQH⟩ := falling_prod_dvd_of_roots (m + 1) Q hQroots
    set Fp1 : Polynomial ℚ := ∏ i ∈ Finset.range (m + 1), (Polynomial.X + 1 - Polynomial.C (i : ℚ))
    have hFp1 := falling_prod_monic_deg (m + 1)
    have hHdeg : H.natDegree ≤ m + 1 := by
      by_cases hH0 : H = 0
      · simp [hH0]
      · have hdegQ : Q.natDegree = (m + 1) + H.natDegree := by
          rw [hQH, hFp1.1.natDegree_mul' hH0, hFp1.2]
        omega
    have hHlead : H.coeff (m + 1) = 1 / ((2 : ℚ) ^ (m + 1) * ((m + 1).factorial : ℚ)) := by
      have hmulc := coeff_mul_top Fp1 H (m + 1) (m + 1) (le_of_eq hFp1.2) hHdeg
      rw [show (m + 1) + (m + 1) = 2 * m + 1 + 1 by omega] at hmulc
      have h1 : Q.coeff (2 * m + 1 + 1) = H.coeff (m + 1) := by
        rw [hQH, hmulc, ← hFp1.2, Polynomial.coeff_natDegree, hFp1.1.leadingCoeff, one_mul]
      rw [← h1, hQlead, hPlead]
      have hfac : ((m + 1).factorial : ℚ) = ((m + 1 : ℕ) : ℚ) * (m.factorial : ℚ) := by
        exact_mod_cast Nat.factorial_succ m
      rw [pow_succ, hfac]
      have hne1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hne2 : (m.factorial : ℚ) ≠ 0 := by positivity
      have hne3 : (2 : ℚ) ^ m ≠ 0 := by positivity
      have hne4 : ((2 * m + 1 + 1 : ℕ) : ℚ) = 2 * ((m + 1 : ℕ) : ℚ) := by push_cast; ring
      rw [hne4]
      field_simp [hne1, hne2, hne3]
    set G' : Polynomial ℚ := H.comp (Polynomial.X + Polynomial.C (m : ℚ))
    have hG'deg : G'.natDegree ≤ m + 1 := by
      calc G'.natDegree ≤ H.natDegree * (Polynomial.X + Polynomial.C (m : ℚ)).natDegree :=
            Polynomial.natDegree_comp_le
        _ ≤ (m + 1) * 1 := by rw [Polynomial.natDegree_X_add_C]; omega
        _ = m + 1 := mul_one _
    have hG'lead : G'.coeff (m + 1) = H.coeff (m + 1) := coeff_comp_X_add_C H (m : ℚ) (m + 1) hHdeg
    refine ⟨G', hG'deg, ?_, by rw [hG'lead, hHlead]⟩
    intro d
    rw [hQeval d, hQH]
    simp only [Fp1, G', Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C,
      Polynomial.eval_comp]
    have harg : (d : ℚ) + 1 - ((m + 1 : ℕ) : ℚ) + (m : ℚ) = (d : ℚ) := by push_cast; ring
    rw [harg]

/-! ### Part 2: Stirling-binomial expansion, unconditional existence & endpoint positivity -/

private lemma card_superset_powersetCard {α : Type*} [Fintype α] [DecidableEq α]
    (k : ℕ) (S : Finset α) (hSk : S.card ≤ k) :
    ((Finset.univ : Finset α).powersetCard k |>.filter (fun I => S ⊆ I)).card =
      (Fintype.card α - S.card).choose (k - S.card) := by
  have hbij : ((Finset.univ : Finset α).powersetCard k |>.filter (fun I => S ⊆ I)).card =
      ((Finset.univ \ S).powersetCard (k - S.card)).card := by
    symm
    refine Finset.card_bij (fun T _ => S ∪ T) ?_ ?_ ?_
    · intro T hT
      rw [Finset.mem_powersetCard] at hT
      have hdisj : Disjoint S T := Finset.disjoint_left.mpr fun x hxS hxT => by
        have := hT.1 hxT; simp [hxS] at this
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.subset_union_left⟩
      rw [Finset.card_union_of_disjoint hdisj, hT.2]; omega
    · intro T₁ hT₁ T₂ hT₂ heq
      rw [Finset.mem_powersetCard] at hT₁ hT₂
      have hd1 : Disjoint S T₁ := Finset.disjoint_left.mpr fun x hxS hx => by
        have := hT₁.1 hx; simp [hxS] at this
      have hd2 : Disjoint S T₂ := Finset.disjoint_left.mpr fun x hxS hx => by
        have := hT₂.1 hx; simp [hxS] at this
      rw [← Finset.union_sdiff_cancel_left hd1, ← Finset.union_sdiff_cancel_left hd2, heq]
    · intro I hI
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hI
      refine ⟨I \ S, ?_, Finset.union_sdiff_of_subset hI.2⟩
      rw [Finset.mem_powersetCard]
      exact ⟨fun x hx => by rw [Finset.mem_sdiff] at hx ⊢; exact ⟨Finset.mem_univ _, hx.2⟩,
        by rw [Finset.card_sdiff_of_subset hI.2, hI.1.2]⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ S),
    Finset.card_univ]

lemma chernAtOne_eq_stirling_sum (k d : ℕ) :
    chernAtOne k d =
      ∑ m ∈ Finset.range (k + 1),
        Polynomial.C (((d + 1 - m).choose (k - m) : ℤ) * (d : ℤ) ^ (k - m) *
          schurCoefficient m 0 d) *
          Polynomial.X ^ (k - m) * (1 - Polynomial.X) ^ m := by
  classical
  unfold chernAtOne
  have hterm : ∀ I ∈ (Finset.univ : Finset (Fin (d + 1))).powersetCard k,
      (∏ i ∈ I, (Polynomial.C (i.val : ℤ) + Polynomial.C ((d - i.val : ℕ) : ℤ) * Polynomial.X)) =
        ∑ m ∈ Finset.range (k + 1),
          ∑ S ∈ I.powersetCard m,
            Polynomial.C ((d : ℤ) ^ (k - m) * ∏ i ∈ S, (i.val : ℤ)) *
              Polynomial.X ^ (k - m) * (1 - Polynomial.X) ^ m := by
    intro I hI
    rw [Finset.mem_powersetCard] at hI
    have hrewrite :
        (∏ i ∈ I, (Polynomial.C (i.val : ℤ) + Polynomial.C ((d - i.val : ℕ) : ℤ) * Polynomial.X)) =
        ∏ i ∈ I, (Polynomial.C (i.val : ℤ) * (1 - Polynomial.X) + Polynomial.C (d : ℤ) * Polynomial.X) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      have hle : i.val ≤ d := Nat.lt_succ_iff.mp i.isLt
      have hsub : ((d - i.val : ℕ) : ℤ) = (d : ℤ) - (i.val : ℤ) := Int.ofNat_sub hle
      rw [hsub, map_sub]; ring
    rw [hrewrite, Finset.prod_add]
    have hpow : I.powerset = (Finset.range (k + 1)).biUnion (fun m => I.powersetCard m) := by
      ext S
      simp only [Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
      exact ⟨fun hSI => ⟨S.card, Nat.lt_succ_of_le ((Finset.card_le_card hSI).trans_eq hI.2), hSI, rfl⟩,
        fun ⟨_, _, hSI, _⟩ => hSI⟩
    have hdisj : Set.PairwiseDisjoint (Finset.range (k + 1) : Set ℕ) (fun m => I.powersetCard m) := by
      intro m₁ _ m₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro S h1 h2
      rw [Finset.mem_powersetCard] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
    rw [hpow, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun S hS => ?_
    rw [Finset.mem_powersetCard] at hS
    have hcard_sdiff : (I \ S).card = k - m := by
      rw [Finset.card_sdiff_of_subset hS.1, hI.2, hS.2]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
      Finset.prod_const, hS.2, hcard_sdiff, ← map_prod, ← map_pow, map_mul]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hswap :
      (∑ I ∈ (Finset.univ : Finset (Fin (d + 1))).powersetCard k,
        ∑ S ∈ I.powersetCard m,
          Polynomial.C ((d : ℤ) ^ (k - m) * ∏ i ∈ S, (i.val : ℤ)) *
            Polynomial.X ^ (k - m) * (1 - Polynomial.X) ^ m) =
      ∑ S ∈ (Finset.univ : Finset (Fin (d + 1))).powersetCard m,
        ∑ _I ∈ ((Finset.univ : Finset (Fin (d + 1))).powersetCard k).filter (fun I => S ⊆ I),
          Polynomial.C ((d : ℤ) ^ (k - m) * ∏ i ∈ S, (i.val : ℤ)) *
            Polynomial.X ^ (k - m) * (1 - Polynomial.X) ^ m := by
    have h1 : ∀ I ∈ (Finset.univ : Finset (Fin (d + 1))).powersetCard k,
        (∑ S ∈ I.powersetCard m,
          Polynomial.C ((d : ℤ) ^ (k - m) * ∏ i ∈ S, (i.val : ℤ)) *
            Polynomial.X ^ (k - m) * (1 - Polynomial.X) ^ m) =
        ∑ S ∈ (Finset.univ : Finset (Fin (d + 1))).powersetCard m,
          if S ⊆ I then
            Polynomial.C ((d : ℤ) ^ (k - m) * ∏ i ∈ S, (i.val : ℤ)) *
              Polynomial.X ^ (k - m) * (1 - Polynomial.X) ^ m
          else 0 := by
      intro I _
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext S; simp [Finset.mem_powersetCard, Finset.mem_filter, and_comm]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => by rw [Finset.sum_filter]
  rw [hswap]
  have hcount : ∀ S ∈ (Finset.univ : Finset (Fin (d + 1))).powersetCard m,
      (∑ _I ∈ ((Finset.univ : Finset (Fin (d + 1))).powersetCard k).filter (fun I => S ⊆ I),
        Polynomial.C ((d : ℤ) ^ (k - m) * ∏ i ∈ S, (i.val : ℤ)) *
          Polynomial.X ^ (k - m) * (1 - Polynomial.X) ^ m) =
      Polynomial.C (((d + 1 - m).choose (k - m) : ℤ) * (d : ℤ) ^ (k - m)) *
        Polynomial.X ^ (k - m) * (1 - Polynomial.X) ^ m *
          Polynomial.C (∏ i ∈ S, (i.val : ℤ)) := by
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    rw [Finset.sum_const, card_superset_powersetCard k S (by omega), hS.2, Fintype.card_fin,
      nsmul_eq_mul]
    have hC : (((d + 1 - m).choose (k - m) : ℕ) : Polynomial ℤ) =
        Polynomial.C (((d + 1 - m).choose (k - m) : ℤ)) := by simp
    rw [hC, map_mul, map_mul]; ring
  rw [Finset.sum_congr rfl hcount, ← Finset.mul_sum, ← map_sum, ← schurCoefficient_zero m d]
  simp only [map_mul]; ring

lemma schurCoefficient_eq_coeff_one_sub_X (k j d : ℕ) (hj : 1 ≤ j) :
    schurCoefficient k j d = ((1 - Polynomial.X) * chernAtOne k d).coeff j := by
  unfold schurCoefficient
  have hj0 : j ≠ 0 := by omega
  simp only [hj0, ↓reduceIte, sub_mul, one_mul, Polynomial.coeff_sub]
  congr 1
  obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
  simp [Polynomial.coeff_X_mul]

lemma choose_mul_falling_eq (k m d : ℕ) (hmk : m ≤ k) :
    (((d + 1 - m).choose (k - m) : ℕ) : ℚ) *
      ((Finset.range m).prod (fun i => ((d : ℚ) + 1 - (i : ℚ)))) =
      ((Finset.range k).prod (fun i => ((d : ℚ) + 1 - (i : ℚ)))) /
        ((k - m).factorial : ℚ) := by
  have hfac_ne : ((k - m).factorial : ℚ) ≠ 0 := by positivity
  rw [eq_div_iff hfac_ne]
  by_cases hdk : k ≤ d + 1
  · have hdesc : (d + 1 - m).choose (k - m) * (k - m).factorial =
        (d + 1 - m).descFactorial (k - m) := by
      rw [mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
    have hdescQ : (((d + 1 - m).choose (k - m) : ℕ) : ℚ) * ((k - m).factorial : ℚ) =
        ∏ r ∈ Finset.range (k - m), ((d : ℚ) + 1 - ((m + r : ℕ) : ℚ)) := by
      have hnat : ∀ n t : ℕ, t ≤ n →
          ((n.descFactorial t : ℕ) : ℚ) = ∏ r ∈ Finset.range t, ((n : ℚ) - (r : ℚ)) := by
        intro n t
        induction t with
        | zero => intro _; simp
        | succ t iht =>
          intro ht
          rw [Nat.descFactorial_succ, Finset.prod_range_succ, Nat.cast_mul, iht (by omega)]
          have hsub : ((n - t : ℕ) : ℚ) = (n : ℚ) - (t : ℚ) := by
            have : ((n - t : ℕ) : ℚ) + (t : ℚ) = (n : ℚ) := by
              exact_mod_cast Nat.sub_add_cancel (by omega)
            linarith
          rw [hsub]; ring
      have h1 : (((d + 1 - m).choose (k - m) : ℕ) : ℚ) * ((k - m).factorial : ℚ) =
          (((d + 1 - m).descFactorial (k - m) : ℕ) : ℚ) := by exact_mod_cast hdesc
      rw [h1, hnat (d + 1 - m) (k - m) (by omega)]
      refine Finset.prod_congr rfl fun r _ => ?_
      have hdm : ((d + 1 - m : ℕ) : ℚ) = (d : ℚ) + 1 - (m : ℚ) := by
        have : ((d + 1 - m : ℕ) : ℚ) + (m : ℚ) = (d : ℚ) + 1 := by
          exact_mod_cast Nat.sub_add_cancel (by omega)
        linarith
      rw [hdm]; push_cast; ring
    have hsplit : (Finset.range k).prod (fun i => ((d : ℚ) + 1 - (i : ℚ))) =
        ((Finset.range m).prod (fun i => ((d : ℚ) + 1 - (i : ℚ)))) *
          (Finset.range (k - m)).prod (fun r => ((d : ℚ) + 1 - ((m + r : ℕ) : ℚ))) := by
      have hk : k = m + (k - m) := by omega
      conv_lhs => rw [hk, Finset.prod_range_add]
    rw [hsplit]
    calc (((d + 1 - m).choose (k - m) : ℕ) : ℚ) *
            ((Finset.range m).prod (fun i => ((d : ℚ) + 1 - (i : ℚ)))) * ((k - m).factorial : ℚ)
        = ((Finset.range m).prod (fun i => ((d : ℚ) + 1 - (i : ℚ)))) *
            ((((d + 1 - m).choose (k - m) : ℕ) : ℚ) * ((k - m).factorial : ℚ)) := by ring
      _ = _ := by rw [hdescQ]
  · have hrhs0 : (Finset.range k).prod (fun i => ((d : ℚ) + 1 - (i : ℚ))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.mpr (show d + 1 < k by omega)) (by push_cast; ring)
    rw [hrhs0]
    by_cases hdm : m ≤ d + 1
    · have hch0 : (d + 1 - m).choose (k - m) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [hch0]
    · have hlhs0 : (Finset.range m).prod (fun i => ((d : ℚ) + 1 - (i : ℚ))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.mpr (show d + 1 < m by omega)) (by push_cast; ring)
      simp [hlhs0]

lemma choose_strict_mono_half (n t : ℕ) (ht1 : 1 ≤ t) (ht2 : 2 * t ≤ n) :
    n.choose (t - 1) < n.choose t := by
  have hrel := Nat.choose_succ_right_eq n (t - 1)
  have ht_eq : t - 1 + 1 = t := by omega
  rw [ht_eq] at hrel
  have hpos : 0 < n.choose (t - 1) := Nat.choose_pos (by omega)
  have hgap : t < n - (t - 1) := by omega
  nlinarith

lemma prod_sym_gamma_pos (n a : ℕ) (ha : 1 ≤ a) :
    ∃ c : ℕ → ℤ, (∀ s, 0 ≤ c s) ∧ 0 < c 0 ∧
      (∏ i ∈ Finset.range n,
        (Polynomial.C ((a + i : ℕ) : ℤ) + Polynomial.C ((a + n - 1 - i : ℕ) : ℤ) * Polynomial.X)) =
      ∑ s ∈ Finset.range (n / 2 + 1),
        Polynomial.C (c s) * Polynomial.X ^ s * (1 + Polynomial.X) ^ (n - 2 * s) := by
  induction n using Nat.strong_induction_on generalizing a with
  | h n ih =>
    rcases n with _ | _ | n
    · refine ⟨fun s => if s = 0 then 1 else 0, fun s => by dsimp only; split_ifs <;> omega, by simp, ?_⟩
      simp
    · refine ⟨fun s => if s = 0 then (a : ℤ) else 0,
        fun s => by dsimp only; split_ifs <;> omega, by simp; omega, ?_⟩
      simp; ring
    · obtain ⟨c, hc_nn, hc0, hprod⟩ := ih n (by omega) (a + 1) (by omega)
      set u : ℤ := (a : ℤ) * ((a + n + 1 : ℕ) : ℤ)
      set v : ℤ := ((n + 1 : ℕ) : ℤ) ^ 2
      have hu : 0 < u := by dsimp [u]; positivity
      have hv : 0 < v := by dsimp [v]; positivity
      have hpeel :
          (∏ i ∈ Finset.range (n + 2),
            (Polynomial.C ((a + i : ℕ) : ℤ) +
              Polynomial.C ((a + (n + 2) - 1 - i : ℕ) : ℤ) * Polynomial.X)) =
          (Polynomial.C u * (1 + Polynomial.X) ^ 2 + Polynomial.C v * Polynomial.X) *
            (∏ i ∈ Finset.range n,
              (Polynomial.C ((a + 1 + i : ℕ) : ℤ) +
                Polynomial.C ((a + 1 + n - 1 - i : ℕ) : ℤ) * Polynomial.X)) := by
        rw [Finset.prod_range_succ, Finset.prod_range_succ']
        have hmid : (∏ i ∈ Finset.range n,
              (Polynomial.C ((a + (i + 1) : ℕ) : ℤ) +
                Polynomial.C ((a + (n + 2) - 1 - (i + 1) : ℕ) : ℤ) * Polynomial.X)) =
            ∏ i ∈ Finset.range n,
              (Polynomial.C ((a + 1 + i : ℕ) : ℤ) +
                Polynomial.C ((a + 1 + n - 1 - i : ℕ) : ℤ) * Polynomial.X) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          have h1 : a + (i + 1) = a + 1 + i := by omega
          have h2 : a + (n + 2) - 1 - (i + 1) = a + 1 + n - 1 - i := by omega
          rw [h1, h2]
        rw [hmid]
        have hpair :
            (Polynomial.C ((a + 0 : ℕ) : ℤ) +
              Polynomial.C ((a + (n + 2) - 1 - 0 : ℕ) : ℤ) * Polynomial.X) *
            (Polynomial.C ((a + (n + 1) : ℕ) : ℤ) +
              Polynomial.C ((a + (n + 2) - 1 - (n + 1) : ℕ) : ℤ) * Polynomial.X) =
            Polynomial.C u * (1 + Polynomial.X) ^ 2 + Polynomial.C v * Polynomial.X := by
          have h1 : a + (n + 2) - 1 - 0 = a + n + 1 := by omega
          have h2 : a + (n + 1) = a + n + 1 := by omega
          have h3 : a + (n + 2) - 1 - (n + 1) = a := by omega
          rw [h1, h2, h3, Nat.add_zero]
          dsimp [u, v]
          simp only [map_mul, map_add, map_pow, map_one, map_natCast]
          ring
        calc (∏ i ∈ Finset.range n,
              (Polynomial.C ((a + 1 + i : ℕ) : ℤ) +
                Polynomial.C ((a + 1 + n - 1 - i : ℕ) : ℤ) * Polynomial.X)) *
              (Polynomial.C ((a + 0 : ℕ) : ℤ) +
                Polynomial.C ((a + (n + 2) - 1 - 0 : ℕ) : ℤ) * Polynomial.X) *
              (Polynomial.C ((a + (n + 1) : ℕ) : ℤ) +
                Polynomial.C ((a + (n + 2) - 1 - (n + 1) : ℕ) : ℤ) * Polynomial.X)
            = ((Polynomial.C ((a + 0 : ℕ) : ℤ) +
                Polynomial.C ((a + (n + 2) - 1 - 0 : ℕ) : ℤ) * Polynomial.X) *
               (Polynomial.C ((a + (n + 1) : ℕ) : ℤ) +
                Polynomial.C ((a + (n + 2) - 1 - (n + 1) : ℕ) : ℤ) * Polynomial.X)) *
              (∏ i ∈ Finset.range n,
                (Polynomial.C ((a + 1 + i : ℕ) : ℤ) +
                  Polynomial.C ((a + 1 + n - 1 - i : ℕ) : ℤ) * Polynomial.X)) := by ring
          _ = _ := by rw [hpair]
      set c' : ℕ → ℤ := fun s =>
        (if s ≤ n / 2 then u * c s else 0) + (if 1 ≤ s ∧ s - 1 ≤ n / 2 then v * c (s - 1) else 0)
      refine ⟨c', ?_, ?_, ?_⟩
      · intro s
        dsimp [c']
        refine add_nonneg ?_ ?_
        · split_ifs
          · exact mul_nonneg (le_of_lt hu) (hc_nn s)
          · exact le_rfl
        · split_ifs
          · exact mul_nonneg (le_of_lt hv) (hc_nn (s - 1))
          · exact le_rfl
      · dsimp [c']
        rw [add_zero]
        exact mul_pos hu hc0
      · rw [hpeel, hprod, add_mul, Finset.mul_sum, Finset.mul_sum]
        have hdiv : (n + 2) / 2 + 1 = (n / 2 + 1) + 1 := by omega
        have h1 : (∑ s ∈ Finset.range (n / 2 + 1),
            Polynomial.C u * (1 + Polynomial.X) ^ 2 *
              (Polynomial.C (c s) * Polynomial.X ^ s * (1 + Polynomial.X) ^ (n - 2 * s))) =
          ∑ s ∈ Finset.range ((n + 2) / 2 + 1),
            Polynomial.C (if s ≤ n / 2 then u * c s else 0) *
              Polynomial.X ^ s * (1 + Polynomial.X) ^ (n + 2 - 2 * s) := by
          conv_rhs => rw [hdiv, Finset.sum_range_succ]
          rw [if_neg (show ¬ (n / 2 + 1 ≤ n / 2) by omega)]
          simp only [map_zero, zero_mul, add_zero]
          refine Finset.sum_congr rfl fun s hs => ?_
          have hsl : s ≤ n / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
          have hpow : n + 2 - 2 * s = (n - 2 * s) + 2 := by omega
          rw [if_pos hsl, hpow, pow_add]
          simp only [u, map_mul]
          ring
        have h2 : (∑ s ∈ Finset.range (n / 2 + 1),
            Polynomial.C v * Polynomial.X *
              (Polynomial.C (c s) * Polynomial.X ^ s * (1 + Polynomial.X) ^ (n - 2 * s))) =
          ∑ s ∈ Finset.range ((n + 2) / 2 + 1),
            Polynomial.C (if 1 ≤ s ∧ s - 1 ≤ n / 2 then v * c (s - 1) else 0) *
              Polynomial.X ^ s * (1 + Polynomial.X) ^ (n + 2 - 2 * s) := by
          conv_rhs => rw [hdiv, Finset.sum_range_succ']
          rw [if_neg (show ¬ (1 ≤ 0 ∧ 0 - 1 ≤ n / 2) by omega)]
          simp only [map_zero, zero_mul, add_zero]
          refine Finset.sum_congr rfl fun s hs => ?_
          have hsl : s ≤ n / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
          have hcond : 1 ≤ s + 1 ∧ s + 1 - 1 ≤ n / 2 := by omega
          have hsub : n + 2 - 2 * (s + 1) = n - 2 * s := by omega
          rw [if_pos hcond, Nat.add_sub_cancel, map_mul, hsub, pow_succ]
          ring
        rw [h1, h2, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        dsimp [c']
        rw [map_add]
        ring

lemma schurCoefficient_base_pos (k j : ℕ) (hj : 1 ≤ j) (h2jk : 2 * j ≤ k) :
    0 < schurCoefficient k j (k - 1) := by
  have hk2 : 2 ≤ k := by omega
  have hchern : chernAtOne k (k - 1) =
      Polynomial.C (((k - 1 : ℕ) : ℤ) ^ 2) * Polynomial.X *
        ∏ i ∈ Finset.range (k - 2),
          (Polynomial.C ((1 + i : ℕ) : ℤ) +
            Polynomial.C ((1 + (k - 2) - 1 - i : ℕ) : ℤ) * Polynomial.X) := by
    unfold chernAtOne
    have hcard : (Finset.univ : Finset (Fin (k - 1 + 1))).card = k := by simp; omega
    have hpow : (Finset.univ : Finset (Fin (k - 1 + 1))).powersetCard k = {Finset.univ} := by
      ext S
      simp only [Finset.mem_powersetCard, Finset.mem_singleton]
      constructor
      · rintro ⟨hsub, hS⟩
        exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hS])
      · rintro rfl; exact ⟨Finset.subset_univ _, hcard⟩
    rw [hpow, Finset.sum_singleton]
    have hbij : (∏ i : Fin (k - 1 + 1),
          (Polynomial.C (i.val : ℤ) + Polynomial.C ((k - 1 - i.val : ℕ) : ℤ) * Polynomial.X)) =
        ∏ i ∈ Finset.range k,
          (Polynomial.C (i : ℤ) + Polynomial.C ((k - 1 - i : ℕ) : ℤ) * Polynomial.X) := by
      refine Finset.prod_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
      · intro i _; rw [Finset.mem_range]; omega
      · intro i₁ _ i₂ _ h; exact Fin.ext h
      · intro i hi; rw [Finset.mem_range] at hi; exact ⟨⟨i, by omega⟩, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl
    rw [hbij]
    have hrange : Finset.range k = Finset.range ((k - 2) + 2) := by congr 1; omega
    rw [hrange, Finset.prod_range_succ, Finset.prod_range_succ']
    have hmid : (∏ i ∈ Finset.range (k - 2),
          (Polynomial.C ((i + 1 : ℕ) : ℤ) +
            Polynomial.C ((k - 1 - (i + 1) : ℕ) : ℤ) * Polynomial.X)) =
        ∏ i ∈ Finset.range (k - 2),
          (Polynomial.C ((1 + i : ℕ) : ℤ) +
            Polynomial.C ((1 + (k - 2) - 1 - i : ℕ) : ℤ) * Polynomial.X) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      have h2 : k - 1 - (i + 1) = 1 + (k - 2) - 1 - i := by omega
      have h1 : i + 1 = 1 + i := by omega
      rw [h2, h1]
    rw [hmid]
    have h0 : k - 1 - 0 = k - 1 := by omega
    have hlast1 : k - 2 + 1 = k - 1 := by omega
    have hlast2 : k - 1 - (k - 2 + 1) = 0 := by omega
    rw [h0, hlast2, hlast1]
    simp only [Nat.cast_zero, map_zero, zero_add, zero_mul, add_zero, map_pow]
    ring
  obtain ⟨c, hc_nn, hc0, hgamma⟩ := prod_sym_gamma_pos (k - 2) 1 (le_refl 1)
  rw [schurCoefficient_eq_coeff_one_sub_X k j (k - 1) hj, hchern, hgamma]
  have hexpand :
      (1 - Polynomial.X) * (Polynomial.C (((k - 1 : ℕ) : ℤ) ^ 2) * Polynomial.X *
        ∑ s ∈ Finset.range ((k - 2) / 2 + 1),
          Polynomial.C (c s) * Polynomial.X ^ s * (1 + Polynomial.X) ^ (k - 2 - 2 * s)) =
      Polynomial.C (((k - 1 : ℕ) : ℤ) ^ 2) *
        ∑ s ∈ Finset.range ((k - 2) / 2 + 1),
          Polynomial.C (c s) * ((1 - Polynomial.X) * (Polynomial.X ^ (s + 1) *
            (1 + Polynomial.X) ^ (k - 2 - 2 * s))) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [pow_succ]; ring
  rw [hexpand, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
  have hcoeff_one_add_X : ∀ (L t : ℕ), ((1 + Polynomial.X : Polynomial ℤ) ^ L).coeff t =
      (L.choose t : ℤ) := by
    intro L t
    rw [add_comm, add_pow, Polynomial.finsetSum_coeff]
    have hterm : ∀ i ∈ Finset.range (L + 1),
        (Polynomial.X ^ i * 1 ^ (L - i) * (L.choose i : Polynomial ℤ)).coeff t =
          if i = t then (L.choose t : ℤ) else 0 := by
      intro i _
      have hC : ((L.choose i : ℕ) : Polynomial ℤ) = Polynomial.C (L.choose i : ℤ) := by simp
      rw [one_pow, mul_one, mul_comm, hC, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hit : i = t
      · subst hit; simp
      · simp [hit, Ne.symm hit]
    rw [Finset.sum_congr rfl hterm]
    by_cases htL : t ≤ L
    · rw [Finset.sum_eq_single t]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact False.elim (h (Finset.mem_range.mpr (by omega)))
    · rw [Nat.choose_eq_zero_of_lt (by omega)]
      refine Finset.sum_eq_zero fun b hb => ?_
      rw [Finset.mem_range] at hb
      simp [show b ≠ t by omega]
  have hterm_nn : ∀ s ∈ Finset.range ((k - 2) / 2 + 1),
      0 ≤ (Polynomial.C (c s) * ((1 - Polynomial.X) * (Polynomial.X ^ (s + 1) *
        (1 + Polynomial.X) ^ (k - 2 - 2 * s)))).coeff j := by
    intro s hs
    have hsl : 2 * s ≤ k - 2 := by
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs); omega
    rw [Polynomial.coeff_C_mul]
    refine mul_nonneg (hc_nn s) ?_
    have hj0 : j ≠ 0 := by omega
    obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
    rw [sub_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul,
      Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul']
    split_ifs with h1 h2 h2
    · rw [hcoeff_one_add_X, hcoeff_one_add_X]
      have hsub : j' + 1 - (s + 1) = (j' - (s + 1)) + 1 := by omega
      have hle : (k - 2 - 2 * s).choose (j' - (s + 1)) ≤
          (k - 2 - 2 * s).choose (j' + 1 - (s + 1)) := by
        have hlt := choose_strict_mono_half (k - 2 - 2 * s) (j' + 1 - (s + 1))
          (by omega) (by omega)
        have hsub2 : j' + 1 - (s + 1) - 1 = j' - (s + 1) := by omega
        rw [hsub2] at hlt; omega
      have hleZ : ((k - 2 - 2 * s).choose (j' - (s + 1)) : ℤ) ≤
          ((k - 2 - 2 * s).choose (j' + 1 - (s + 1)) : ℤ) := by exact_mod_cast hle
      linarith
    · rw [hcoeff_one_add_X, sub_zero]
      exact Nat.cast_nonneg _
    · omega
    · simp
  have hterm_0 : 0 < (Polynomial.C (c 0) * ((1 - Polynomial.X) * (Polynomial.X ^ (0 + 1) *
      (1 + Polynomial.X) ^ (k - 2 - 2 * 0)))).coeff j := by
    rw [Polynomial.coeff_C_mul]
    refine mul_pos hc0 ?_
    rcases j with _ | j'
    · omega
    · rw [sub_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul,
        Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul']
      simp only [Nat.zero_add, Nat.mul_zero, Nat.sub_zero, Nat.add_sub_cancel,
        show 1 ≤ j' + 1 by omega, ↓reduceIte]
      by_cases hj'1 : 1 ≤ j'
      · simp only [hj'1, ↓reduceIte, hcoeff_one_add_X]
        have hlt := choose_strict_mono_half (k - 2) j' hj'1 (by omega)
        have hltZ : ((k - 2).choose (j' - 1) : ℤ) < ((k - 2).choose j' : ℤ) := by exact_mod_cast hlt
        linarith
      · simp only [hj'1, ↓reduceIte, sub_zero, hcoeff_one_add_X]
        have hj'0 : j' = 0 := by omega
        subst hj'0; simp
  have hsum_pos : 0 < ∑ s ∈ Finset.range ((k - 2) / 2 + 1),
      (Polynomial.C (c s) * ((1 - Polynomial.X) * (Polynomial.X ^ (s + 1) *
        (1 + Polynomial.X) ^ (k - 2 - 2 * s)))).coeff j :=
    lt_of_lt_of_le hterm_0 (Finset.single_le_sum hterm_nn (Finset.mem_range.mpr (by omega)))
  have hsq_pos : (0 : ℤ) < ((k - 1 : ℕ) : ℤ) ^ 2 := by
    have : (1 : ℤ) ≤ ((k - 1 : ℕ) : ℤ) := by omega
    positivity
  exact mul_pos hsq_pos hsum_pos

lemma exists_schur_poly_with_endpoints (k j : ℕ) (hj : 1 ≤ j) (h2jk : 2 * j ≤ k) :
    ∃ F : Polynomial ℚ, F.natDegree ≤ k ∧
      (∀ d : ℕ, (schurCoefficient k j d : ℚ) =
        ((Finset.range k).prod (fun i => ((d : ℚ) + 1 - (i : ℚ)))) *
          F.eval ((d : ℚ) + 1 - (k : ℚ))) ∧
      0 < F.coeff 0 ∧ 0 < F.coeff k := by
  choose G hGdeg hGeval hGlead using exists_norlund_stirling_poly
  set α : ℕ → ℤ := fun m => ((Polynomial.X ^ (k - m) * (1 - Polynomial.X) ^ (m + 1) : Polynomial ℤ)).coeff j
  set F : Polynomial ℚ :=
    ∑ m ∈ Finset.range (k + 1),
      Polynomial.C ((α m : ℚ) / ((k - m).factorial : ℚ)) *
        (Polynomial.X + Polynomial.C ((k : ℚ) - 1)) ^ (k - m) *
          (G m).comp (Polynomial.X + Polynomial.C ((k - m : ℕ) : ℚ))
  have hterm_deg : ∀ m ∈ Finset.range (k + 1),
      (Polynomial.C ((α m : ℚ) / ((k - m).factorial : ℚ)) *
        (Polynomial.X + Polynomial.C ((k : ℚ) - 1)) ^ (k - m) *
          (G m).comp (Polynomial.X + Polynomial.C ((k - m : ℕ) : ℚ))).natDegree ≤ k := by
    intro m hm
    have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have h1 : (Polynomial.C ((α m : ℚ) / ((k - m).factorial : ℚ)) *
        (Polynomial.X + Polynomial.C ((k : ℚ) - 1)) ^ (k - m)).natDegree ≤ k - m := by
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
    have h2 : ((G m).comp (Polynomial.X + Polynomial.C ((k - m : ℕ) : ℚ))).natDegree ≤ m := by
      calc ((G m).comp (Polynomial.X + Polynomial.C ((k - m : ℕ) : ℚ))).natDegree
          ≤ (G m).natDegree * (Polynomial.X + Polynomial.C ((k - m : ℕ) : ℚ)).natDegree :=
            Polynomial.natDegree_comp_le
        _ ≤ m * 1 := by rw [Polynomial.natDegree_X_add_C]; exact Nat.mul_le_mul_right 1 (hGdeg m)
        _ = m := mul_one m
    calc (Polynomial.C ((α m : ℚ) / ((k - m).factorial : ℚ)) *
            (Polynomial.X + Polynomial.C ((k : ℚ) - 1)) ^ (k - m) *
              (G m).comp (Polynomial.X + Polynomial.C ((k - m : ℕ) : ℚ))).natDegree
        ≤ (Polynomial.C ((α m : ℚ) / ((k - m).factorial : ℚ)) *
            (Polynomial.X + Polynomial.C ((k : ℚ) - 1)) ^ (k - m)).natDegree +
          ((G m).comp (Polynomial.X + Polynomial.C ((k - m : ℕ) : ℚ))).natDegree :=
            Polynomial.natDegree_mul_le
      _ ≤ (k - m) + m := add_le_add h1 h2
      _ = k := by omega
  have hFdeg : F.natDegree ≤ k :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun r hr => by
      dsimp [F]
      rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun m hm =>
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hterm_deg m hm) hr)
  have hFeval : ∀ d : ℕ, (schurCoefficient k j d : ℚ) =
      ((Finset.range k).prod (fun i => ((d : ℚ) + 1 - (i : ℚ)))) *
        F.eval ((d : ℚ) + 1 - (k : ℚ)) := by
    intro d
    have hint : schurCoefficient k j d =
        ∑ m ∈ Finset.range (k + 1),
          ((d + 1 - m).choose (k - m) : ℤ) * (d : ℤ) ^ (k - m) *
            schurCoefficient m 0 d * α m := by
      rw [schurCoefficient_eq_coeff_one_sub_X k j d hj, chernAtOne_eq_stirling_sum,
        Finset.mul_sum, Polynomial.finsetSum_coeff]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hrearr :
          (1 - Polynomial.X) *
            (Polynomial.C (((d + 1 - m).choose (k - m) : ℤ) * (d : ℤ) ^ (k - m) *
              schurCoefficient m 0 d) * Polynomial.X ^ (k - m) * (1 - Polynomial.X) ^ m) =
          Polynomial.C (((d + 1 - m).choose (k - m) : ℤ) * (d : ℤ) ^ (k - m) *
            schurCoefficient m 0 d) * (Polynomial.X ^ (k - m) * (1 - Polynomial.X) ^ (m + 1)) := by
        rw [pow_succ]; ring
      rw [hrearr, Polynomial.coeff_C_mul]
    have hq : (schurCoefficient k j d : ℚ) =
        ∑ m ∈ Finset.range (k + 1),
          (((d + 1 - m).choose (k - m) : ℕ) : ℚ) * (d : ℚ) ^ (k - m) *
            (schurCoefficient m 0 d : ℚ) * (α m : ℚ) := by
      exact_mod_cast hint
    rw [hq]
    simp only [F, Polynomial.eval_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [hGeval m d]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_comp]
    have harg1 : (d : ℚ) + 1 - (k : ℚ) + ((k : ℚ) - 1) = (d : ℚ) := by ring
    have harg2 : (d : ℚ) + 1 - (k : ℚ) + ((k - m : ℕ) : ℚ) = (d : ℚ) + 1 - (m : ℚ) := by
      have : ((k - m : ℕ) : ℚ) + (m : ℚ) = (k : ℚ) := by exact_mod_cast Nat.sub_add_cancel hmk
      linarith
    rw [harg1, harg2]
    have hch := choose_mul_falling_eq k m d hmk
    calc (((d + 1 - m).choose (k - m) : ℕ) : ℚ) * (d : ℚ) ^ (k - m) *
            (((Finset.range m).prod (fun i => ((d : ℚ) + 1 - (i : ℚ)))) *
              (G m).eval ((d : ℚ) + 1 - (m : ℚ))) * (α m : ℚ)
        = ((((d + 1 - m).choose (k - m) : ℕ) : ℚ) *
            ((Finset.range m).prod (fun i => ((d : ℚ) + 1 - (i : ℚ))))) *
            (d : ℚ) ^ (k - m) * (G m).eval ((d : ℚ) + 1 - (m : ℚ)) * (α m : ℚ) := by ring
      _ = (((Finset.range k).prod (fun i => ((d : ℚ) + 1 - (i : ℚ)))) / ((k - m).factorial : ℚ)) *
            (d : ℚ) ^ (k - m) * (G m).eval ((d : ℚ) + 1 - (m : ℚ)) * (α m : ℚ) := by rw [hch]
      _ = _ := by ring
  have hF0 : 0 < F.coeff 0 := by
    have hbase := hFeval (k - 1)
    have harg0 : ((k - 1 : ℕ) : ℚ) + 1 - (k : ℚ) = 0 := by
      have : ((k - 1 : ℕ) : ℚ) + 1 = (k : ℚ) := by
        exact_mod_cast Nat.sub_add_cancel (show 1 ≤ k by omega)
      linarith
    have hprod_fac : (Finset.range k).prod (fun i => (((k - 1 : ℕ) : ℚ) + 1 - (i : ℚ))) =
        (k.factorial : ℚ) := by
      have hkcast : ((k - 1 : ℕ) : ℚ) + 1 = (k : ℚ) := by
        exact_mod_cast Nat.sub_add_cancel (show 1 ≤ k by omega)
      have hdesc : (k.descFactorial k : ℚ) = ∏ i ∈ Finset.range k, ((k : ℚ) - (i : ℚ)) := by
        have hnat : ∀ n t : ℕ, t ≤ n →
            ((n.descFactorial t : ℕ) : ℚ) = ∏ r ∈ Finset.range t, ((n : ℚ) - (r : ℚ)) := by
          intro n t
          induction t with
          | zero => intro _; simp
          | succ t iht =>
            intro ht
            rw [Nat.descFactorial_succ, Finset.prod_range_succ, Nat.cast_mul, iht (by omega)]
            have hsub : ((n - t : ℕ) : ℚ) = (n : ℚ) - (t : ℚ) := by
              have : ((n - t : ℕ) : ℚ) + (t : ℚ) = (n : ℚ) := by
                exact_mod_cast Nat.sub_add_cancel (by omega)
              linarith
            rw [hsub]; ring
        exact hnat k k le_rfl
      rw [← Nat.descFactorial_self k, hdesc]
      refine Finset.prod_congr rfl fun i _ => by rw [hkcast]
    rw [harg0, hprod_fac, ← Polynomial.coeff_zero_eq_eval_zero] at hbase
    have hpos_s : (0 : ℚ) < (schurCoefficient k j (k - 1) : ℚ) := by
      exact_mod_cast schurCoefficient_base_pos k j hj h2jk
    have hfac_pos : (0 : ℚ) < (k.factorial : ℚ) := by positivity
    nlinarith
  have hFk : 0 < F.coeff k := by
    have hFcoeff_k : F.coeff k =
        ∑ m ∈ Finset.range (k + 1),
          ((α m : ℚ) / ((k - m).factorial : ℚ)) * (1 / ((2 : ℚ) ^ m * (m.factorial : ℚ))) := by
      dsimp [F]
      rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      set A : Polynomial ℚ := Polynomial.C ((α m : ℚ) / ((k - m).factorial : ℚ)) *
        (Polynomial.X + Polynomial.C ((k : ℚ) - 1)) ^ (k - m)
      set B : Polynomial ℚ := (G m).comp (Polynomial.X + Polynomial.C ((k - m : ℕ) : ℚ))
      have hAdeg : A.natDegree ≤ k - m :=
        (Polynomial.natDegree_C_mul_le _ _).trans (by
          rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one])
      have hBdeg : B.natDegree ≤ m := by
        calc B.natDegree ≤ (G m).natDegree * (Polynomial.X + Polynomial.C ((k - m : ℕ) : ℚ)).natDegree :=
              Polynomial.natDegree_comp_le
          _ ≤ m * 1 := by rw [Polynomial.natDegree_X_add_C]; exact Nat.mul_le_mul_right 1 (hGdeg m)
          _ = m := mul_one m
      have hmul := coeff_mul_top A B (k - m) m hAdeg hBdeg
      rw [show (k - m) + m = k by omega] at hmul
      rw [hmul]
      have hAc : A.coeff (k - m) = (α m : ℚ) / ((k - m).factorial : ℚ) := by
        dsimp [A]
        rw [Polynomial.coeff_C_mul]
        set q : Polynomial ℚ := (Polynomial.X + Polynomial.C ((k : ℚ) - 1)) ^ (k - m)
        have hmon : q.Monic := (Polynomial.monic_X_add_C _).pow (k - m)
        have hd : q.natDegree = k - m := by
          dsimp [q]; rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
        have htop : q.coeff (k - m) = 1 := by
          rw [← hd, Polynomial.coeff_natDegree, hmon.leadingCoeff]
        rw [htop, mul_one]
      have hBc : B.coeff m = 1 / ((2 : ℚ) ^ m * (m.factorial : ℚ)) := by
        rw [← hGlead m]
        exact coeff_comp_X_add_C (G m) ((k - m : ℕ) : ℚ) m (hGdeg m)
      rw [hAc, hBc]
    have hbinom_id : (2 : ℚ) ^ k * (k.factorial : ℚ) * F.coeff k =
        ((k.choose j : ℚ) - (k.choose (j - 1) : ℚ)) := by
      rw [hFcoeff_k, Finset.mul_sum]
      have hterm : ∀ m ∈ Finset.range (k + 1),
          (2 : ℚ) ^ k * (k.factorial : ℚ) *
            (((α m : ℚ) / ((k - m).factorial : ℚ)) * (1 / ((2 : ℚ) ^ m * (m.factorial : ℚ)))) =
          ((k.choose m : ℕ) : ℚ) * (2 : ℚ) ^ (k - m) * (α m : ℚ) := by
        intro m hm
        have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        have hch : ((k.choose m : ℕ) : ℚ) * (m.factorial : ℚ) * ((k - m).factorial : ℚ) =
            (k.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmk
        have hpow : (2 : ℚ) ^ k = (2 : ℚ) ^ (k - m) * (2 : ℚ) ^ m := by
          rw [← pow_add, Nat.sub_add_cancel hmk]
        have hne1 : ((k - m).factorial : ℚ) ≠ 0 := by positivity
        have hne2 : (m.factorial : ℚ) ≠ 0 := by positivity
        have hne3 : (2 : ℚ) ^ m ≠ 0 := by positivity
        rw [hpow, ← hch]
        field_simp [hne1, hne2, hne3]
      rw [Finset.sum_congr rfl hterm]
      have hpoly_id : (∑ m ∈ Finset.range (k + 1),
            Polynomial.C (((k.choose m : ℕ) : ℤ) * (2 : ℤ) ^ (k - m)) *
              (Polynomial.X ^ (k - m) * (1 - Polynomial.X) ^ (m + 1))) =
          (1 - Polynomial.X) * (1 + Polynomial.X) ^ k := by
        have hbin : ((1 - Polynomial.X) + (2 * Polynomial.X) : Polynomial ℤ) ^ k =
            ∑ m ∈ Finset.range (k + 1),
              (1 - Polynomial.X) ^ m * (2 * Polynomial.X) ^ (k - m) * (k.choose m : Polynomial ℤ) :=
          add_pow _ _ _
        have hsum1 : ((1 - Polynomial.X) + (2 * Polynomial.X) : Polynomial ℤ) = 1 + Polynomial.X := by
          ring
        rw [← hsum1, hbin, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        have hC : ((k.choose m : ℕ) : Polynomial ℤ) = Polynomial.C (k.choose m : ℤ) := by simp
        have h2 : (2 * Polynomial.X : Polynomial ℤ) ^ (k - m) =
            Polynomial.C ((2 : ℤ) ^ (k - m)) * Polynomial.X ^ (k - m) := by
          rw [mul_pow, map_pow]; simp
        rw [hC, h2, map_mul, pow_succ]
        ring
      have hcoeff_j := congrArg (fun p : Polynomial ℤ => p.coeff j) hpoly_id
      rw [Polynomial.finsetSum_coeff] at hcoeff_j
      have hlhsZ : (∑ m ∈ Finset.range (k + 1),
            ((k.choose m : ℕ) : ℤ) * (2 : ℤ) ^ (k - m) * α m) =
          ((1 - Polynomial.X) * (1 + Polynomial.X : Polynomial ℤ) ^ k).coeff j := by
        rw [← hcoeff_j]
        refine Finset.sum_congr rfl fun m _ => by rw [Polynomial.coeff_C_mul]
      have hrhsZ : ((1 - Polynomial.X) * (1 + Polynomial.X : Polynomial ℤ) ^ k).coeff j =
          (k.choose j : ℤ) - (k.choose (j - 1) : ℤ) := by
        rcases j with _ | j'
        · omega
        · rw [sub_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Nat.add_sub_cancel]
          have h1X : ∀ t : ℕ, ((1 + Polynomial.X : Polynomial ℤ) ^ k).coeff t = (k.choose t : ℤ) := by
            intro t
            rw [add_comm, add_pow, Polynomial.finsetSum_coeff]
            have ht : ∀ i ∈ Finset.range (k + 1),
                (Polynomial.X ^ i * 1 ^ (k - i) * (k.choose i : Polynomial ℤ)).coeff t =
                  if i = t then (k.choose t : ℤ) else 0 := by
              intro i _
              have hC : ((k.choose i : ℕ) : Polynomial ℤ) = Polynomial.C (k.choose i : ℤ) := by simp
              rw [one_pow, mul_one, mul_comm, hC, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
              by_cases hit : i = t
              · subst hit; simp
              · simp [hit, Ne.symm hit]
            rw [Finset.sum_congr rfl ht]
            by_cases htk : t ≤ k
            · rw [Finset.sum_eq_single t]
              · simp
              · intro b _ hb; simp [hb]
              · intro h; exact False.elim (h (Finset.mem_range.mpr (by omega)))
            · rw [Nat.choose_eq_zero_of_lt (by omega)]
              refine Finset.sum_eq_zero fun b hb => ?_
              rw [Finset.mem_range] at hb
              simp [show b ≠ t by omega]
          rw [h1X (j' + 1), h1X j']
      have hfinal : (∑ m ∈ Finset.range (k + 1),
            ((k.choose m : ℕ) : ℤ) * (2 : ℤ) ^ (k - m) * α m) =
          (k.choose j : ℤ) - (k.choose (j - 1) : ℤ) := hlhsZ.trans hrhsZ
      exact_mod_cast hfinal
    have hlt : (k.choose (j - 1) : ℚ) < (k.choose j : ℚ) := by
      exact_mod_cast choose_strict_mono_half k j hj h2jk
    have hden_pos : (0 : ℚ) < (2 : ℚ) ^ k * (k.factorial : ℚ) := by positivity
    nlinarith
  exact ⟨F, hFdeg, hFeval, hF0, hFk⟩

/-! ### Part 3: Unconditional closure of all small degrees `k ≤ 5` -/

private lemma coeff_one_sub_X_pow_zero (n : ℕ) :
    ((1 - Polynomial.X : Polynomial ℤ) ^ n).coeff 0 = 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Polynomial.mul_coeff_zero, ih]; simp

private lemma coeff_one_sub_X_pow_one (n : ℕ) :
    ((1 - Polynomial.X : Polynomial ℤ) ^ n).coeff 1 = -(n : ℤ) := by
  induction n with
  | zero => simp [Polynomial.coeff_one]
  | succ n ih =>
    rw [pow_succ, mul_sub, mul_one, Polynomial.coeff_sub, Polynomial.coeff_mul_X,
      coeff_one_sub_X_pow_zero, ih]; push_cast; ring

private lemma coeff_one_sub_X_pow_two (n : ℕ) :
    ((1 - Polynomial.X : Polynomial ℤ) ^ n).coeff 2 = (n.choose 2 : ℤ) := by
  induction n with
  | zero => simp [Polynomial.coeff_one]
  | succ n ih =>
    rw [pow_succ, mul_sub, mul_one, Polynomial.coeff_sub, Polynomial.coeff_mul_X,
      coeff_one_sub_X_pow_one, ih, Nat.choose_succ_succ, Nat.choose_one_right]; push_cast; ring

private lemma schurCoefficient_one_formula (k d : ℕ) (hk : 1 ≤ k) :
    (schurCoefficient k 1 d : ℚ) =
      ((d : ℚ) + 2 - (k : ℚ)) * (d : ℚ) * (schurCoefficient (k - 1) 0 d : ℚ) -
        ((k : ℚ) + 1) * (schurCoefficient k 0 d : ℚ) := by
  have hint : schurCoefficient k 1 d =
      ((d + 2 - k : ℕ) : ℤ) * (d : ℤ) * schurCoefficient (k - 1) 0 d -
        ((k + 1 : ℕ) : ℤ) * schurCoefficient k 0 d := by
    rw [schurCoefficient_eq_coeff_one_sub_X k 1 d (le_refl 1), chernAtOne_eq_stirling_sum,
      Finset.mul_sum, Polynomial.finsetSum_coeff]
    have hsplit : ∀ m ∈ Finset.range (k + 1),
        ((1 - Polynomial.X) *
          (Polynomial.C (((d + 1 - m).choose (k - m) : ℤ) * (d : ℤ) ^ (k - m) *
            schurCoefficient m 0 d) * Polynomial.X ^ (k - m) * (1 - Polynomial.X) ^ m)).coeff 1 =
        if m = k - 1 then
          ((d + 2 - k : ℕ) : ℤ) * (d : ℤ) * schurCoefficient (k - 1) 0 d
        else if m = k then
          -((k + 1 : ℕ) : ℤ) * schurCoefficient k 0 d
        else 0 := by
      intro m hm
      have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hrearr :
          (1 - Polynomial.X) *
            (Polynomial.C (((d + 1 - m).choose (k - m) : ℤ) * (d : ℤ) ^ (k - m) *
              schurCoefficient m 0 d) * Polynomial.X ^ (k - m) * (1 - Polynomial.X) ^ m) =
          Polynomial.C (((d + 1 - m).choose (k - m) : ℤ) * (d : ℤ) ^ (k - m) *
            schurCoefficient m 0 d) * (Polynomial.X ^ (k - m) * (1 - Polynomial.X) ^ (m + 1)) := by
        rw [pow_succ]; ring
      rw [hrearr, Polynomial.coeff_C_mul]
      by_cases hm1 : m = k - 1
      · subst hm1
        have hksub : k - (k - 1) = 1 := by omega
        have hdsub : d + 1 - (k - 1) = d + 2 - k := by omega
        have hkm : k - 1 + 1 = k := by omega
        simp only [↓reduceIte, hksub, hdsub, hkm, pow_one, Nat.choose_one_right,
          Polynomial.coeff_X_mul, coeff_one_sub_X_pow_zero, mul_one]
      · by_cases hmk' : m = k
        · subst hmk'
          simp only [hm1, ↓reduceIte, Nat.sub_self, pow_zero, one_mul, Nat.choose_zero_right,
            Nat.cast_one, coeff_one_sub_X_pow_one]; ring
        · simp only [hm1, hmk', ↓reduceIte]
          rw [Polynomial.coeff_X_pow_mul']
          simp [show ¬ (k - m ≤ 1) by omega]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_range_succ, Finset.sum_eq_single (k - 1)]
    · simp [show k ≠ k - 1 by omega]; ring
    · intro b hb hne; rw [Finset.mem_range] at hb; simp [hne, show b ≠ k by omega]
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
  have hq : (schurCoefficient k 1 d : ℚ) =
      (((d + 2 - k : ℕ) : ℚ) * (d : ℚ) * (schurCoefficient (k - 1) 0 d : ℚ) -
        ((k + 1 : ℕ) : ℚ) * (schurCoefficient k 0 d : ℚ)) := by exact_mod_cast hint
  rw [hq]
  by_cases hdk : k ≤ d + 2
  · have hcast : ((d + 2 - k : ℕ) : ℚ) = (d : ℚ) + 2 - (k : ℚ) := by
      have : ((d + 2 - k : ℕ) : ℚ) + (k : ℚ) = (d : ℚ) + 2 := by
        exact_mod_cast Nat.sub_add_cancel hdk
      linarith
    rw [hcast]; push_cast; ring
  · have hzero : schurCoefficient (k - 1) 0 d = 0 :=
      schurCoefficient_zero_eq_zero_of_lt (k - 1) d (by omega)
    rw [hzero]; push_cast; ring

private lemma schurCoefficient_two_formula (k d : ℕ) (hk : 2 ≤ k) :
    (schurCoefficient k 2 d : ℚ) =
      ((d : ℚ) + 3 - (k : ℚ)) * ((d : ℚ) + 2 - (k : ℚ)) / 2 * (d : ℚ) ^ 2 *
        (schurCoefficient (k - 2) 0 d : ℚ) -
      (k : ℚ) * ((d : ℚ) + 2 - (k : ℚ)) * (d : ℚ) * (schurCoefficient (k - 1) 0 d : ℚ) +
      ((k : ℚ) + 1) * (k : ℚ) / 2 * (schurCoefficient k 0 d : ℚ) := by
  have hint : schurCoefficient k 2 d =
      (((d + 3 - k).choose 2 : ℕ) : ℤ) * (d : ℤ) ^ 2 * schurCoefficient (k - 2) 0 d -
        (k : ℤ) * ((d + 2 - k : ℕ) : ℤ) * (d : ℤ) * schurCoefficient (k - 1) 0 d +
        (((k + 1).choose 2 : ℕ) : ℤ) * schurCoefficient k 0 d := by
    rw [schurCoefficient_eq_coeff_one_sub_X k 2 d (by omega), chernAtOne_eq_stirling_sum,
      Finset.mul_sum, Polynomial.finsetSum_coeff]
    have hsplit : ∀ m ∈ Finset.range (k + 1),
        ((1 - Polynomial.X) *
          (Polynomial.C (((d + 1 - m).choose (k - m) : ℤ) * (d : ℤ) ^ (k - m) *
            schurCoefficient m 0 d) * Polynomial.X ^ (k - m) * (1 - Polynomial.X) ^ m)).coeff 2 =
        if m = k - 2 then
          (((d + 3 - k).choose 2 : ℕ) : ℤ) * (d : ℤ) ^ 2 * schurCoefficient (k - 2) 0 d
        else if m = k - 1 then
          -(k : ℤ) * ((d + 2 - k : ℕ) : ℤ) * (d : ℤ) * schurCoefficient (k - 1) 0 d
        else if m = k then
          (((k + 1).choose 2 : ℕ) : ℤ) * schurCoefficient k 0 d
        else 0 := by
      intro m hm
      have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hrearr :
          (1 - Polynomial.X) *
            (Polynomial.C (((d + 1 - m).choose (k - m) : ℤ) * (d : ℤ) ^ (k - m) *
              schurCoefficient m 0 d) * Polynomial.X ^ (k - m) * (1 - Polynomial.X) ^ m) =
          Polynomial.C (((d + 1 - m).choose (k - m) : ℤ) * (d : ℤ) ^ (k - m) *
            schurCoefficient m 0 d) * (Polynomial.X ^ (k - m) * (1 - Polynomial.X) ^ (m + 1)) := by
        rw [pow_succ]; ring
      rw [hrearr, Polynomial.coeff_C_mul]
      by_cases hm2 : m = k - 2
      · subst hm2
        have hksub : k - (k - 2) = 2 := by omega
        have hdsub : d + 1 - (k - 2) = d + 3 - k := by omega
        simp only [↓reduceIte, hksub, hdsub]
        rw [Polynomial.coeff_X_pow_mul']
        simp [coeff_one_sub_X_pow_zero]
      · by_cases hm1 : m = k - 1
        · subst hm1
          have hksub : k - (k - 1) = 1 := by omega
          have hdsub : d + 1 - (k - 1) = d + 2 - k := by omega
          have hkm : k - 1 + 1 = k := by omega
          simp only [hm2, ↓reduceIte, hksub, hdsub, hkm, pow_one, Nat.choose_one_right,
            Polynomial.coeff_X_mul, coeff_one_sub_X_pow_one]; ring
        · by_cases hmk' : m = k
          · subst hmk'
            simp only [hm2, hm1, ↓reduceIte, Nat.sub_self, pow_zero, one_mul,
              Nat.choose_zero_right, Nat.cast_one, coeff_one_sub_X_pow_two]; ring
          · simp only [hm2, hm1, hmk', ↓reduceIte]
            rw [Polynomial.coeff_X_pow_mul']
            simp [show ¬ (k - m ≤ 2) by omega]
    rw [Finset.sum_congr rfl hsplit]
    have hsplit_sum : Finset.range (k + 1) =
        insert k (insert (k - 1) (Finset.range (k - 1))) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert]; omega
    rw [hsplit_sum, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp),
      Finset.sum_eq_single (k - 2)]
    · simp [show k ≠ k - 2 by omega, show k ≠ k - 1 by omega, show k - 1 ≠ k - 2 by omega]; ring
    · intro b hb hne; rw [Finset.mem_range] at hb
      simp [hne, show b ≠ k - 1 by omega, show b ≠ k by omega]
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
  have hq : (schurCoefficient k 2 d : ℚ) =
      (((d + 3 - k).choose 2 : ℕ) : ℚ) * (d : ℚ) ^ 2 * (schurCoefficient (k - 2) 0 d : ℚ) -
        (k : ℚ) * ((d + 2 - k : ℕ) : ℚ) * (d : ℚ) * (schurCoefficient (k - 1) 0 d : ℚ) +
        (((k + 1).choose 2 : ℕ) : ℚ) * (schurCoefficient k 0 d : ℚ) := by exact_mod_cast hint
  rw [hq]
  have hchoose2Q : ∀ n : ℕ, ((n.choose 2 : ℕ) : ℚ) = (n : ℚ) * ((n : ℚ) - 1) / 2 := by
    intro n
    have h2 : 2 * n.choose 2 = n * (n - 1) := by
      rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
    rcases n with _ | n
    · simp
    · have h2Q : (2 : ℚ) * ((Nat.choose (n + 1) 2 : ℕ) : ℚ) = ((n + 1 : ℕ) : ℚ) * (n : ℚ) := by
        exact_mod_cast h2
      push_cast at h2Q ⊢; linarith
  have hck : (((k + 1).choose 2 : ℕ) : ℚ) = ((k : ℚ) + 1) * (k : ℚ) / 2 := by
    rw [hchoose2Q]; push_cast; ring
  rw [hck]
  have ht1 : (((d + 3 - k).choose 2 : ℕ) : ℚ) * (d : ℚ) ^ 2 * (schurCoefficient (k - 2) 0 d : ℚ) =
      ((d : ℚ) + 3 - (k : ℚ)) * ((d : ℚ) + 2 - (k : ℚ)) / 2 * (d : ℚ) ^ 2 *
        (schurCoefficient (k - 2) 0 d : ℚ) := by
    by_cases hdk : k ≤ d + 3
    · rw [hchoose2Q]
      have hcast : ((d + 3 - k : ℕ) : ℚ) = (d : ℚ) + 3 - (k : ℚ) := by
        have : ((d + 3 - k : ℕ) : ℚ) + (k : ℚ) = (d : ℚ) + 3 := by
          exact_mod_cast Nat.sub_add_cancel hdk
        linarith
      rw [hcast]; ring
    · simp [schurCoefficient_zero_eq_zero_of_lt (k - 2) d (by omega)]
  have ht2 : (k : ℚ) * ((d + 2 - k : ℕ) : ℚ) * (d : ℚ) * (schurCoefficient (k - 1) 0 d : ℚ) =
      (k : ℚ) * ((d : ℚ) + 2 - (k : ℚ)) * (d : ℚ) * (schurCoefficient (k - 1) 0 d : ℚ) := by
    by_cases hdk : k ≤ d + 2
    · have hcast : ((d + 2 - k : ℕ) : ℚ) = (d : ℚ) + 2 - (k : ℚ) := by
        have : ((d + 2 - k : ℕ) : ℚ) + (k : ℚ) = (d : ℚ) + 2 := by
          exact_mod_cast Nat.sub_add_cancel hdk
        linarith
      rw [hcast]
    · simp [schurCoefficient_zero_eq_zero_of_lt (k - 1) d (by omega)]
  rw [ht1, ht2]

private lemma schur0_1 (d : ℕ) :
    (schurCoefficient 1 0 d : ℚ) = (d : ℚ) * ((d : ℚ) + 1) / 2 := by
  induction d with
  | zero => simp [schurCoefficient_succ_zero_zero]
  | succ d ih =>
    have hq : (schurCoefficient 1 0 (d + 1) : ℚ) =
        (schurCoefficient 1 0 d : ℚ) + ((d + 1 : ℕ) : ℚ) * (schurCoefficient 0 0 d : ℚ) := by
      exact_mod_cast schurCoefficient_succ_zero_succ 0 d
    rw [hq, ih, schurCoefficient_zero_zero]; push_cast; ring

private lemma schur0_2 (d : ℕ) :
    (schurCoefficient 2 0 d : ℚ) =
      (d : ℚ) * ((d : ℚ) - 1) * ((d : ℚ) + 1) * (3 * (d : ℚ) + 2) / 24 := by
  induction d with
  | zero => simp [schurCoefficient_succ_zero_zero]
  | succ d ih =>
    have hq : (schurCoefficient 2 0 (d + 1) : ℚ) =
        (schurCoefficient 2 0 d : ℚ) + ((d + 1 : ℕ) : ℚ) * (schurCoefficient 1 0 d : ℚ) := by
      exact_mod_cast schurCoefficient_succ_zero_succ 1 d
    rw [hq, ih, schur0_1]; push_cast; ring

private lemma schur0_3 (d : ℕ) :
    (schurCoefficient 3 0 d : ℚ) =
      (d : ℚ) ^ 2 * ((d : ℚ) - 2) * ((d : ℚ) - 1) * ((d : ℚ) + 1) ^ 2 / 48 := by
  induction d with
  | zero => simp [schurCoefficient_succ_zero_zero]
  | succ d ih =>
    have hq : (schurCoefficient 3 0 (d + 1) : ℚ) =
        (schurCoefficient 3 0 d : ℚ) + ((d + 1 : ℕ) : ℚ) * (schurCoefficient 2 0 d : ℚ) := by
      exact_mod_cast schurCoefficient_succ_zero_succ 2 d
    rw [hq, ih, schur0_2]; push_cast; ring

private lemma schur0_4 (d : ℕ) :
    (schurCoefficient 4 0 d : ℚ) =
      (d : ℚ) * ((d : ℚ) - 3) * ((d : ℚ) - 2) * ((d : ℚ) - 1) * ((d : ℚ) + 1) *
        (15 * (d : ℚ) ^ 3 + 15 * (d : ℚ) ^ 2 - 10 * (d : ℚ) - 8) / 5760 := by
  induction d with
  | zero => simp [schurCoefficient_succ_zero_zero]
  | succ d ih =>
    have hq : (schurCoefficient 4 0 (d + 1) : ℚ) =
        (schurCoefficient 4 0 d : ℚ) + ((d + 1 : ℕ) : ℚ) * (schurCoefficient 3 0 d : ℚ) := by
      exact_mod_cast schurCoefficient_succ_zero_succ 3 d
    rw [hq, ih, schur0_3]; push_cast; ring

private lemma schur0_5 (d : ℕ) :
    (schurCoefficient 5 0 d : ℚ) =
      (d : ℚ) ^ 2 * ((d : ℚ) - 4) * ((d : ℚ) - 3) * ((d : ℚ) - 2) * ((d : ℚ) - 1) *
        ((d : ℚ) + 1) ^ 2 * (3 * (d : ℚ) ^ 2 - (d : ℚ) - 6) / 11520 := by
  induction d with
  | zero => simp [schurCoefficient_succ_zero_zero]
  | succ d ih =>
    have hq : (schurCoefficient 5 0 (d + 1) : ℚ) =
        (schurCoefficient 5 0 d : ℚ) + ((d + 1 : ℕ) : ℚ) * (schurCoefficient 4 0 d : ℚ) := by
      exact_mod_cast schurCoefficient_succ_zero_succ 4 d
    rw [hq, ih, schur0_4]; push_cast; ring

private lemma poly_natDegree_le_of_coeffs (G : Polynomial ℚ) (k : ℕ)
    (h : ∀ r : ℕ, k < r → G.coeff r = 0) : G.natDegree ≤ k :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr h

private lemma small_case_k2_j1 :
    ∃ F : Polynomial ℚ, F.natDegree ≤ 2 ∧
      (∀ d : ℕ, (schurCoefficient 2 1 d : ℚ) =
        ((Finset.range 2).prod (fun i => ((d : ℚ) + 1 - (i : ℚ)))) *
          F.eval ((d : ℚ) + 1 - (2 : ℚ))) ∧
      (∀ r : ℕ, r ≤ 2 → 0 < F.coeff r) := by
  refine ⟨Polynomial.C (1 / 2) + Polynomial.C (3 / 8) * Polynomial.X +
      Polynomial.C (1 / 8) * Polynomial.X ^ 2, ?_, ?_, ?_⟩
  · refine poly_natDegree_le_of_coeffs _ 2 fun r hr => ?_
    simp [Polynomial.coeff_C, Polynomial.coeff_X, Polynomial.coeff_X_pow,
      show r ≠ 0 by omega, show 1 ≠ r by omega, show r ≠ 2 by omega]
  · intro d
    rw [schurCoefficient_one_formula 2 d (by omega), schur0_1, schur0_2]
    simp [Finset.prod_range_succ]; ring
  · intro r hr; interval_cases r <;> norm_num

private lemma small_case_k3_j1 :
    ∃ F : Polynomial ℚ, F.natDegree ≤ 3 ∧
      (∀ d : ℕ, (schurCoefficient 3 1 d : ℚ) =
        ((Finset.range 3).prod (fun i => ((d : ℚ) + 1 - (i : ℚ)))) *
          F.eval ((d : ℚ) + 1 - (3 : ℚ))) ∧
      (∀ r : ℕ, r ≤ 3 → 0 < F.coeff r) := by
  refine ⟨Polynomial.C (2 / 3) + Polynomial.C (3 / 4) * Polynomial.X +
      Polynomial.C (7 / 24) * Polynomial.X ^ 2 + Polynomial.C (1 / 24) * Polynomial.X ^ 3,
      ?_, ?_, ?_⟩
  · refine poly_natDegree_le_of_coeffs _ 3 fun r hr => ?_
    simp [Polynomial.coeff_C, Polynomial.coeff_X, Polynomial.coeff_X_pow,
      show r ≠ 0 by omega, show 1 ≠ r by omega, show r ≠ 2 by omega, show r ≠ 3 by omega]
  · intro d
    rw [schurCoefficient_one_formula 3 d (by omega), schur0_2, schur0_3]
    simp [Finset.prod_range_succ]; ring
  · intro r hr; interval_cases r <;> norm_num

private lemma small_case_k4_j1 :
    ∃ F : Polynomial ℚ, F.natDegree ≤ 4 ∧
      (∀ d : ℕ, (schurCoefficient 4 1 d : ℚ) =
        ((Finset.range 4).prod (fun i => ((d : ℚ) + 1 - (i : ℚ)))) *
          F.eval ((d : ℚ) + 1 - (4 : ℚ))) ∧
      (∀ r : ℕ, r ≤ 4 → 0 < F.coeff r) := by
  refine ⟨Polynomial.C (3 / 4) + Polynomial.C (577 / 576) * Polynomial.X +
      Polynomial.C (547 / 1152) * Polynomial.X ^ 2 + Polynomial.C (19 / 192) * Polynomial.X ^ 3 +
      Polynomial.C (1 / 128) * Polynomial.X ^ 4, ?_, ?_, ?_⟩
  · refine poly_natDegree_le_of_coeffs _ 4 fun r hr => ?_
    simp [Polynomial.coeff_C, Polynomial.coeff_X, Polynomial.coeff_X_pow,
      show r ≠ 0 by omega, show 1 ≠ r by omega, show r ≠ 2 by omega,
      show r ≠ 3 by omega, show r ≠ 4 by omega]
  · intro d
    rw [schurCoefficient_one_formula 4 d (by omega), schur0_3, schur0_4]
    simp [Finset.prod_range_succ]; ring
  · intro r hr; interval_cases r <;> norm_num

private lemma small_case_k4_j2 :
    ∃ F : Polynomial ℚ, F.natDegree ≤ 4 ∧
      (∀ d : ℕ, (schurCoefficient 4 2 d : ℚ) =
        ((Finset.range 4).prod (fun i => ((d : ℚ) + 1 - (i : ℚ)))) *
          F.eval ((d : ℚ) + 1 - (4 : ℚ))) ∧
      (∀ r : ℕ, r ≤ 4 → 0 < F.coeff r) := by
  refine ⟨Polynomial.C (9 / 8) + Polynomial.C (305 / 288) * Polynomial.X +
      Polynomial.C (233 / 576) * Polynomial.X ^ 2 + Polynomial.C (7 / 96) * Polynomial.X ^ 3 +
      Polynomial.C (1 / 192) * Polynomial.X ^ 4, ?_, ?_, ?_⟩
  · refine poly_natDegree_le_of_coeffs _ 4 fun r hr => ?_
    simp [Polynomial.coeff_C, Polynomial.coeff_X, Polynomial.coeff_X_pow,
      show r ≠ 0 by omega, show 1 ≠ r by omega, show r ≠ 2 by omega,
      show r ≠ 3 by omega, show r ≠ 4 by omega]
  · intro d
    rw [schurCoefficient_two_formula 4 d (by omega), schur0_2, schur0_3, schur0_4]
    simp [Finset.prod_range_succ]; ring
  · intro r hr; interval_cases r <;> norm_num

private lemma small_case_k5_j1 :
    ∃ F : Polynomial ℚ, F.natDegree ≤ 5 ∧
      (∀ d : ℕ, (schurCoefficient 5 1 d : ℚ) =
        ((Finset.range 5).prod (fun i => ((d : ℚ) + 1 - (i : ℚ)))) *
          F.eval ((d : ℚ) + 1 - (5 : ℚ))) ∧
      (∀ r : ℕ, r ≤ 5 → 0 < F.coeff r) := by
  refine ⟨Polynomial.C (4 / 5) + Polynomial.C (85 / 72) * Polynomial.X +
      Polynomial.C (919 / 1440) * Polynomial.X ^ 2 + Polynomial.C (95 / 576) * Polynomial.X ^ 3 +
      Polynomial.C (1 / 48) * Polynomial.X ^ 4 + Polynomial.C (1 / 960) * Polynomial.X ^ 5,
      ?_, ?_, ?_⟩
  · refine poly_natDegree_le_of_coeffs _ 5 fun r hr => ?_
    simp [Polynomial.coeff_C, Polynomial.coeff_X, Polynomial.coeff_X_pow,
      show r ≠ 0 by omega, show 1 ≠ r by omega, show r ≠ 2 by omega,
      show r ≠ 3 by omega, show r ≠ 4 by omega, show r ≠ 5 by omega]
  · intro d
    rw [schurCoefficient_one_formula 5 d (by omega), schur0_4, schur0_5]
    simp [Finset.prod_range_succ]; ring
  · intro r hr; interval_cases r <;> norm_num

private lemma small_case_k5_j2 :
    ∃ F : Polynomial ℚ, F.natDegree ≤ 5 ∧
      (∀ d : ℕ, (schurCoefficient 5 2 d : ℚ) =
        ((Finset.range 5).prod (fun i => ((d : ℚ) + 1 - (i : ℚ)))) *
          F.eval ((d : ℚ) + 1 - (5 : ℚ))) ∧
      (∀ r : ℕ, r ≤ 5 → 0 < F.coeff r) := by
  refine ⟨Polynomial.C (8 / 3) + Polynomial.C (799 / 288) * Polynomial.X +
      Polynomial.C (1361 / 1152) * Polynomial.X ^ 2 + Polynomial.C (593 / 2304) * Polynomial.X ^ 3 +
      Polynomial.C (11 / 384) * Polynomial.X ^ 4 + Polynomial.C (1 / 768) * Polynomial.X ^ 5,
      ?_, ?_, ?_⟩
  · refine poly_natDegree_le_of_coeffs _ 5 fun r hr => ?_
    simp [Polynomial.coeff_C, Polynomial.coeff_X, Polynomial.coeff_X_pow,
      show r ≠ 0 by omega, show 1 ≠ r by omega, show r ≠ 2 by omega,
      show r ≠ 3 by omega, show r ≠ 4 by omega, show r ≠ 5 by omega]
  · intro d
    rw [schurCoefficient_two_formula 5 d (by omega), schur0_3, schur0_4, schur0_5]
    simp [Finset.prod_range_succ]; ring
  · intro r hr; interval_cases r <;> norm_num

theorem main : H1 → H2 → OMA.R_arxiv_2611_24563_R1.H1 := by
  intro h1 h2 k j hj h2jk
  by_cases hk6 : 6 ≤ k
  · obtain ⟨F, hdeg, heval, h0, hk⟩ := exists_schur_poly_with_endpoints k j hj h2jk
    refine ⟨F, hdeg, heval, fun r hr => ?_⟩
    by_cases hr0 : r = 0
    · subst hr0; exact h0
    · by_cases hrk : r = k
      · subst hrk; exact hk
      · by_cases hj1 : j = 1
        · subst hj1; exact h1 k hk6 F heval r (by omega) (by omega)
        · exact h2 k j hk6 (by omega) h2jk F heval r (by omega) (by omega)
  · have hk2 : 2 ≤ k := by omega
    have hk5 : k ≤ 5 := by omega
    interval_cases k
    · have hj1 : j = 1 := by omega
      subst hj1; exact small_case_k2_j1
    · have hj1 : j = 1 := by omega
      subst hj1; exact small_case_k3_j1
    · have hj2 : j ≤ 2 := by omega
      interval_cases j
      · exact small_case_k4_j1
      · exact small_case_k4_j2
    · have hj2 : j ≤ 2 := by omega
      interval_cases j
      · exact small_case_k5_j1
      · exact small_case_k5_j2

end OMA.R_arxiv_2611_24563_R1_H1_R1
