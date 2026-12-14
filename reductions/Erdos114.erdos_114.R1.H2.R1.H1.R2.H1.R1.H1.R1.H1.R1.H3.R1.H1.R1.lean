import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H3_R1
import Mathlib

/-!
Reduction of Erdos 114 step R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H1 (`lem:local-model`,
local maximality of `X ^ n - 1` among centered monic degree-`n` polynomials with all
critical values on the unit circle).

We reduce H1 to two self-contained leaves that mirror our short-arc normalization and
curvature bound (`lem:short-arc-normalization` and `lem:curvature256`):
- H1: Short-arc normalization with explicit diameter control `τ ≤ d / 2` and finite
  lemniscate length `lemniscateLength q ≠ ⊤`.
- H2: The curvature bound `eq:curvature256` (identical to `R1.H2.R1.H1.R1.H2.R1.H2.R1.H2`).

In `main`, we prove from scratch:
1. Compactness of the space `K_n` of centered monic degree-`n` polynomials whose critical
   values lie in `[-1, 1]` and include both `-1` and `1`.
2. A uniform positive lower bound `Δ(F, ℝ) ≥ c_n > 0` for all `F ∈ K_n`, via an elementary
   real-rootedness/Vieta argument, Borel measurability + uniform compact support in `h` of
   the line intersection deficit, openness of non-real-rootedness, and compactness of `K_n`.
3. Direct algebraic continuity of critical values near `X ^ n - 1` and rotation invariance
   for the single-critical-value case `X ^ n + C v` (`‖v‖ = 1`).
Choosing `d > 0` small enough that `64 n^2 (d / 2) + 8 n^(3/2) (d / 2)^(1 - 1/n) ≤ c_n`
and combining H1 and H2 yields `lemniscateLength p ≤ lemniscateLength (X ^ n - 1)`.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1

open Polynomial MeasureTheory Set Filter Complex Erdos114 Metric Topology
open scoped Real ENNReal

/-- Short-arc normalization (`lem:short-arc-normalization`) with explicit diameter bound
`τ ≤ d / 2` and finite lemniscate length `lemniscateLength q ≠ ⊤`. -/
def H1 : Prop :=
  ∀ n : ℕ, 28 ≤ n → ∀ d : ℝ, 0 < d → d ≤ 1 / (64 * (n : ℝ) ^ 2) →
    ∀ q : ℂ[X], q.Monic → q.natDegree = n →
      (∀ x : ℂ, q.derivative.IsRoot x → ‖q.eval x‖ = 1) →
      (∃ x y : ℂ, q.derivative.IsRoot x ∧ q.derivative.IsRoot y ∧ q.eval x ≠ q.eval y) →
      (∀ x y : ℂ, q.derivative.IsRoot x → q.derivative.IsRoot y → ‖q.eval x - q.eval y‖ ≤ d) →
      Erdos114.lemniscateLength q ≠ ⊤ ∧
      ∃ (τ : ℝ) (F : ℂ[X]) (P : ℝ → ℂ[X]) (σ : ℂ), 0 < τ ∧ τ ≤ d / 2 ∧
        F.Monic ∧ F.natDegree = n ∧ F.coeff (n - 1) = 0 ∧
        (∀ x : ℂ, F.derivative.IsRoot x → (F.eval x).im = 0 ∧ |(F.eval x).re| ≤ 1) ∧
        (∃ x : ℂ, F.derivative.IsRoot x ∧ F.eval x = 1) ∧
        (∃ y : ℂ, F.derivative.IsRoot y ∧ F.eval y = -1) ∧
        P 0 = F ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, (P s).Monic ∧ (P s).natDegree = n ∧
          ∀ k : ℕ, HasDerivWithinAt (fun t : ℝ => (P t).coeff k)
            (Complex.I * (τ : ℂ) * ((P s) ^ 2 % derivative (P s)).coeff k) (Set.Icc 0 1) s) ∧
        σ ^ n = 2 * Complex.I * (τ : ℂ) ∧
        Erdos114.lemniscateLength q = Erdos114.lemniscateLength
          (1 + C (2 * Complex.I * (τ : ℂ)) * (P 1).comp (C σ⁻¹ * X))

/-- The curvature bound `eq:curvature256` along the deformation of `F`. -/
def H2 : Prop :=
  ∀ n : ℕ, 28 ≤ n → ∀ (τ : ℝ) (F : ℂ[X]) (P : ℝ → ℂ[X]) (σ : ℂ),
    0 < τ → τ ≤ 1 / (128 * (n : ℝ) ^ 2) →
    F.Monic → F.natDegree = n → F.coeff (n - 1) = 0 →
    (∀ x : ℂ, F.derivative.IsRoot x → (F.eval x).im = 0 ∧ |(F.eval x).re| ≤ 1) →
    P 0 = F →
    (∀ s ∈ Set.Icc (0 : ℝ) 1, (P s).Monic ∧ (P s).natDegree = n ∧
      ∀ k : ℕ, HasDerivWithinAt (fun t : ℝ => (P t).coeff k)
        (Complex.I * (τ : ℂ) * ((P s) ^ 2 % derivative (P s)).coeff k) (Set.Icc 0 1) s) →
    σ ^ n = 2 * Complex.I * (τ : ℂ) →
    ((1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((n : ℝ) -
        (({x : ℝ | (F.eval (Complex.exp ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ))) -
      (2 * τ) ^ (-(1 / (n : ℝ))) * ((Erdos114.lemniscateLength (X ^ n - 1)).toReal -
        (Erdos114.lemniscateLength
          (1 + C (2 * Complex.I * (τ : ℂ)) * (P 1).comp (C σ⁻¹ * X))).toReal) ≤
      64 * (n : ℝ) ^ 2 * τ + 8 * (n : ℝ) ^ ((3 : ℝ) / 2) * τ ^ (1 - 1 / (n : ℝ))

section Helpers

/- ### Section 1: Centered monic polynomials and coefficient coordinates -/

private noncomputable def polyOf {n : ℕ} (a : Fin (n - 1) → ℂ) : ℂ[X] :=
  X ^ n + ∑ k : Fin (n - 1), C (a k) * X ^ (k : ℕ)

private def coeffsOf (n : ℕ) (p : ℂ[X]) : Fin (n - 1) → ℂ :=
  fun k => p.coeff k

private lemma coeff_polyOf {n : ℕ} (hn : 2 ≤ n) (a : Fin (n - 1) → ℂ) (k : ℕ) :
    (polyOf a).coeff k =
      if k = n then 1
      else if h : k < n - 1 then a ⟨k, h⟩
      else 0 := by
  unfold polyOf
  rw [coeff_add, coeff_X_pow, finsetSum_coeff]
  simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hkn : k = n
  · have hsum : (∑ x : Fin (n - 1), if k = (x : ℕ) then a x else 0) = 0 := by
      apply Finset.sum_eq_zero; intro x _; simp [show k ≠ (x : ℕ) by omega]
    rw [if_pos hkn, hsum, add_zero, if_pos hkn]
  · by_cases hk : k < n - 1
    · have hsum : (∑ x : Fin (n - 1), if k = (x : ℕ) then a x else 0) = a ⟨k, hk⟩ := by
        rw [Finset.sum_eq_single ⟨k, hk⟩]
        · simp
        · intro x _ hx; simp [show k ≠ (x : ℕ) from fun h => hx (Fin.ext h.symm)]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [if_neg hkn, zero_add, hsum, if_neg hkn, dif_pos hk]
    · have hsum : (∑ x : Fin (n - 1), if k = (x : ℕ) then a x else 0) = 0 := by
        apply Finset.sum_eq_zero; intro x _; simp [show k ≠ (x : ℕ) by omega]
      rw [if_neg hkn, zero_add, hsum, if_neg hkn, dif_neg hk]

private lemma natDegree_polyOf {n : ℕ} (hn : 2 ≤ n) (a : Fin (n - 1) → ℂ) :
    (polyOf a).natDegree = n := by
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk; rw [coeff_polyOf hn]
    simp [show k ≠ n by omega, show ¬ k < n - 1 by omega]
  · apply le_natDegree_of_ne_zero; rw [coeff_polyOf hn]; simp

private lemma monic_polyOf {n : ℕ} (hn : 2 ≤ n) (a : Fin (n - 1) → ℂ) :
    (polyOf a).Monic := by
  rw [Monic, leadingCoeff, natDegree_polyOf hn, coeff_polyOf hn]; simp

private lemma coeff_sub_one_polyOf {n : ℕ} (hn : 2 ≤ n) (a : Fin (n - 1) → ℂ) :
    (polyOf a).coeff (n - 1) = 0 := by
  rw [coeff_polyOf hn]; simp [show n - 1 ≠ n by omega]

private lemma polyOf_coeffsOf {n : ℕ} (hn : 2 ≤ n) {p : ℂ[X]}
    (hm : p.Monic) (hd : p.natDegree = n) (hc : p.coeff (n - 1) = 0) :
    polyOf (coeffsOf n p) = p := by
  ext k
  rw [coeff_polyOf hn]
  by_cases hkn : k = n
  · rw [if_pos hkn, hkn, ← hd, ← leadingCoeff, hm.leadingCoeff]
  · rw [if_neg hkn]
    by_cases hk : k < n - 1
    · rw [dif_pos hk]; rfl
    · rw [dif_neg hk]
      by_cases hkeq : k = n - 1
      · rw [hkeq, hc]
      · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

private lemma natDegree_derivative_of_monic {n : ℕ} (hn : 2 ≤ n) {p : ℂ[X]}
    (hm : p.Monic) (hd : p.natDegree = n) :
    p.derivative.natDegree = n - 1 := by
  have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  apply le_antisymm
  · exact le_trans (natDegree_derivative_le p) (by omega)
  · apply le_natDegree_of_ne_zero
    rw [coeff_derivative, Nat.sub_add_cancel (by omega : 1 ≤ n),
      ← hd, hm.coeff_natDegree, one_mul]
    have hcast : ((n - 1 : ℕ) : ℂ) + 1 = (n : ℂ) := by
      exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ n)
    rw [hd, hcast]; exact hne

private lemma coeff_X_sub_C_pow_sub_one (n : ℕ) (hn : 1 ≤ n) (ξ : ℂ) :
    ((X - C ξ) ^ n).coeff (n - 1) = -(n : ℂ) * ξ := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ k =>
      have h1 : (k + 1 + 1) - 1 = k + 1 := rfl
      rw [h1, pow_succ, coeff_mul_X_sub_C]
      have hlead : ((X - C ξ) ^ (k + 1)).coeff (k + 1) = 1 := by
        have hm : ((X - C ξ) ^ (k + 1)).Monic := (monic_X_sub_C ξ).pow (k + 1)
        have hd : ((X - C ξ) ^ (k + 1)).natDegree = k + 1 := by
          rw [natDegree_pow, natDegree_X_sub_C, mul_one]
        simpa [hd] using hm.coeff_natDegree
      have hih := ih (by omega)
      simp only [Nat.add_sub_cancel] at hih
      rw [hih, hlead]; push_cast; ring

private lemma rootMultiplicity_derivative_of_pos {p : ℂ[X]} (hp : p ≠ 0) {ξ : ℂ}
    (hpos : 1 ≤ p.rootMultiplicity ξ) :
    p.derivative.rootMultiplicity ξ = p.rootMultiplicity ξ - 1 := by
  set k := p.rootMultiplicity ξ
  obtain ⟨q, hq_eq, hq_ndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp ξ
  have hq_eval : q.eval ξ ≠ 0 := fun h => hq_ndvd (dvd_iff_isRoot.mpr h)
  have hp' : p.derivative = (X - C ξ) ^ (k - 1) * (C (k : ℂ) * q + (X - C ξ) * q.derivative) := by
    rw [hq_eq, derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C,
      sub_zero, mul_one]
    have hpow : (X - C ξ) ^ k = (X - C ξ) ^ (k - 1) * (X - C ξ) := by
      rw [← pow_succ, Nat.sub_add_cancel hpos]
    conv_lhs => rw [hpow]
    ring
  have hfac_eval : (C (k : ℂ) * q + (X - C ξ) * q.derivative).eval ξ ≠ 0 := by
    simp only [eval_add, eval_mul, eval_C, eval_sub, eval_X, sub_self, zero_mul, add_zero]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hq_eval
  have hfac_ne : C (k : ℂ) * q + (X - C ξ) * q.derivative ≠ 0 := fun h => by
    rw [h, eval_zero] at hfac_eval; exact hfac_eval rfl
  rw [hp', rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero ξ)) hfac_ne),
    rootMultiplicity_X_sub_C_pow, rootMultiplicity_eq_zero_iff.mpr (fun hr => absurd hr hfac_eval),
    add_zero]

private lemma centered_monic_eq_X_pow_of_critVal_zero {n : ℕ} (hn : 2 ≤ n) {p : ℂ[X]}
    (hm : p.Monic) (hd : p.natDegree = n) (hc : p.coeff (n - 1) = 0)
    (hcv : ∀ c : ℂ, p.derivative.IsRoot c → p.eval c = 0) :
    p = X ^ n := by
  have hp_ne : p ≠ 0 := hm.ne_zero
  have hp'_deg : p.derivative.natDegree = n - 1 := natDegree_derivative_of_monic hn hm hd
  have hp'_ne : p.derivative ≠ 0 := fun h => by rw [h, natDegree_zero] at hp'_deg; omega
  have hsp : p.Splits := IsAlgClosed.splits p
  have hsp' : p.derivative.Splits := IsAlgClosed.splits p.derivative
  let S : Finset ℂ := p.roots.toFinset
  have hsum_p : ∑ ξ ∈ S, p.rootMultiplicity ξ = n := by
    have h1 : ∑ ξ ∈ S, Multiset.count ξ p.roots = p.roots.card :=
      Multiset.toFinset_sum_count_eq p.roots
    simp_rw [count_roots] at h1
    rw [h1, ← hd]; exact hsp.natDegree_eq_card_roots.symm
  have hsub : p.derivative.roots.toFinset ⊆ S := by
    intro c hc'
    rw [Multiset.mem_toFinset, mem_roots hp'_ne] at hc'
    rw [Multiset.mem_toFinset, mem_roots hp_ne]
    exact hcv c hc'
  have hsum_p' : ∑ ξ ∈ S, p.derivative.rootMultiplicity ξ = n - 1 := by
    have h1 : ∑ ξ ∈ p.derivative.roots.toFinset, p.derivative.rootMultiplicity ξ = n - 1 := by
      have h0 : ∑ ξ ∈ p.derivative.roots.toFinset, Multiset.count ξ p.derivative.roots =
          p.derivative.roots.card := Multiset.toFinset_sum_count_eq p.derivative.roots
      simp_rw [count_roots] at h0
      rw [h0, ← hp'_deg]; exact hsp'.natDegree_eq_card_roots.symm
    rw [← h1]
    apply (Finset.sum_subset hsub _).symm
    intro ξ _ hnot
    rw [Multiset.mem_toFinset, mem_roots hp'_ne] at hnot
    exact rootMultiplicity_eq_zero_iff.mpr (fun hr => absurd hr hnot)
  have hpos_S : ∀ ξ ∈ S, 1 ≤ p.rootMultiplicity ξ := by
    intro ξ hξ
    rw [Multiset.mem_toFinset, mem_roots hp_ne] at hξ
    exact Nat.pos_of_ne_zero (fun h => hp_ne (rootMultiplicity_eq_zero_iff.mp h hξ))
  have hsum_sub : ∑ ξ ∈ S, p.derivative.rootMultiplicity ξ + S.card = ∑ ξ ∈ S, p.rootMultiplicity ξ := by
    have hcongr : ∑ ξ ∈ S, p.derivative.rootMultiplicity ξ = ∑ ξ ∈ S, (p.rootMultiplicity ξ - 1) :=
      Finset.sum_congr rfl fun ξ hξ => rootMultiplicity_derivative_of_pos hp_ne (hpos_S ξ hξ)
    rw [hcongr]
    have hadd : ∑ ξ ∈ S, ((p.rootMultiplicity ξ - 1) + 1) = ∑ ξ ∈ S, p.rootMultiplicity ξ :=
      Finset.sum_congr rfl fun ξ hξ => Nat.sub_add_cancel (hpos_S ξ hξ)
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hadd
    exact hadd
  rw [hsum_p', hsum_p] at hsum_sub
  have hScard : S.card = 1 := by omega
  obtain ⟨ξ, hS⟩ := Finset.card_eq_one.mp hScard
  have hmult : p.rootMultiplicity ξ = n := by
    rw [hS, Finset.sum_singleton] at hsum_p; exact hsum_p
  have hroots : p.roots = Multiset.replicate n ξ := by
    ext z
    rw [count_roots, Multiset.count_replicate]
    by_cases hz : z = ξ
    · subst hz; simp [hmult]
    · have hnot : z ∉ S := by rw [hS, Finset.mem_singleton]; exact hz
      rw [Multiset.mem_toFinset, mem_roots hp_ne] at hnot
      simp [Ne.symm hz, rootMultiplicity_eq_zero_iff.mpr (fun hr => absurd hr hnot)]
  have hpeq : p = (X - C ξ) ^ n := by
    rw [hsp.eq_prod_roots_of_monic hm, hroots, Multiset.map_replicate, Multiset.prod_replicate]
  have hcoeff := coeff_X_sub_C_pow_sub_one n (by omega) ξ
  rw [hpeq, hcoeff] at hc
  have hξ0 : ξ = 0 := by
    have hne : -(n : ℂ) ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
    exact (mul_eq_zero.mp hc).resolve_left hne
  rw [hpeq, hξ0, map_zero, sub_zero]

private lemma centered_monic_eq_X_pow_add_C_of_const_critVal {n : ℕ} (hn : 2 ≤ n) {p : ℂ[X]}
    (hm : p.Monic) (hd : p.natDegree = n) (hc : p.coeff (n - 1) = 0) (v : ℂ)
    (hcv : ∀ c : ℂ, p.derivative.IsRoot c → p.eval c = v) :
    p = X ^ n + C v := by
  set q : ℂ[X] := p - C v
  have hq_deg : q.natDegree = n := by
    have hC : (C v).natDegree < p.natDegree := by rw [natDegree_C, hd]; omega
    rw [natDegree_sub_eq_left_of_natDegree_lt hC, hd]
  have hq_monic : q.Monic := by
    rw [Monic, leadingCoeff, hq_deg, coeff_sub, coeff_C, if_neg (by omega : n ≠ 0), sub_zero,
      ← hd, ← leadingCoeff, hm.leadingCoeff]
  have hq_c : q.coeff (n - 1) = 0 := by
    rw [coeff_sub, coeff_C, if_neg (by omega : n - 1 ≠ 0), sub_zero, hc]
  have hq_cv : ∀ c : ℂ, q.derivative.IsRoot c → q.eval c = 0 := by
    intro c hc'
    have hder : q.derivative = p.derivative := by simp [q]
    rw [hder] at hc'
    simp [q, hcv c hc']
  exact sub_eq_iff_eq_add.mp (centered_monic_eq_X_pow_of_critVal_zero hn hq_monic hq_deg hq_c hq_cv)

/- ### Section 2: Rotation invariance for `X ^ n + C v` (`‖v‖ = 1`) -/

private lemma lemniscateLength_X_pow_add_unit {n : ℕ} (hn : 1 ≤ n) {v : ℂ} (hv : ‖v‖ = 1) :
    lemniscateLength (X ^ n + C v) = lemniscateLength (X ^ n - 1) := by
  have hv_ne : -v ≠ 0 := by
    intro h; rw [neg_eq_zero.mp h, norm_zero] at hv; norm_num at hv
  let u : ℂ := Complex.exp (Complex.log (-v) / (n : ℂ))
  have hun : u ^ n = -v := by
    dsimp [u]
    rw [← Complex.exp_nat_mul]
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [mul_div_cancel₀ _ hn0, Complex.exp_log hv_ne]
  have hu_norm : ‖u‖ = 1 := by
    have h1 : ‖u‖ ^ n = 1 := by rw [← norm_pow, hun, norm_neg, hv]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg u) (by omega : n ≠ 0)).mp h1
  have hu_ne : u ≠ 0 := fun h => by rw [h, norm_zero] at hu_norm; norm_num at hu_norm
  have hisom : Isometry (fun z : ℂ => u * z) := by
    intro z₁ z₂
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, hu_norm, one_mul]
  have himg : (fun z : ℂ => u * z) '' lemniscate (X ^ n - 1) = lemniscate (X ^ n + C v) := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      simp only [lemniscate, Set.mem_setOf_eq, eval_add, eval_pow, eval_X, eval_C,
        eval_sub, eval_one] at hz ⊢
      rw [mul_pow, hun]
      have : -v * z ^ n + v = (-v) * (z ^ n - 1) := by ring
      rw [this, norm_mul, norm_neg, hv, one_mul, hz]
    · intro hw
      refine ⟨u⁻¹ * w, ?_, mul_inv_cancel_left₀ hu_ne w⟩
      simp only [lemniscate, Set.mem_setOf_eq, eval_add, eval_pow, eval_X, eval_C,
        eval_sub, eval_one] at hw ⊢
      have hmul : (-v) * ((u⁻¹ * w) ^ n - 1) = w ^ n + v := by
        rw [mul_pow, inv_pow, ← hun, mul_sub, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hu_ne),
          one_mul, mul_one, hun]
        ring
      have hnorm : ‖(-v) * ((u⁻¹ * w) ^ n - 1)‖ = ‖(u⁻¹ * w) ^ n - 1‖ := by
        rw [norm_mul, norm_neg, hv, one_mul]
      rw [← hnorm, hmul, hw]
  unfold lemniscateLength
  rw [← himg, hisom.hausdorffMeasure_image (Or.inl zero_le_one)]

/- ### Section 3: Direct continuity of critical values near `X ^ n - 1` -/

private lemma crit_val_close_of_coeff_close {n : ℕ} (hn : 2 ≤ n) {d : ℝ} (hd_pos : 0 < d) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p : ℂ[X], p.Monic → p.natDegree = n → p.coeff (n - 1) = 0 →
      (∀ j < n - 1, ‖p.coeff j - (X ^ n - 1 : ℂ[X]).coeff j‖ < ε) →
      ∀ c : ℂ, p.derivative.IsRoot c → ‖p.eval c - (-1)‖ ≤ d / 2 := by
  refine ⟨min (1 / (2 * (n : ℝ))) (d / (4 * (n : ℝ))), by positivity, ?_⟩
  intro p hm hd hc hclose c hcrit
  set ε : ℝ := min (1 / (2 * (n : ℝ))) (d / (4 * (n : ℝ)))
  have hε_n : ε ≤ 1 / (2 * (n : ℝ)) := min_le_left _ _
  have hε_d : ε ≤ d / (4 * (n : ℝ)) := min_le_right _ _
  have hε_pos : 0 < ε := by positivity
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hcoeff_0 : ‖p.coeff 0 + 1‖ < ε := by
    have h0 := hclose 0 (by omega)
    have hX0 : ((X ^ n - 1 : ℂ[X]).coeff 0) = -1 := by
      rw [coeff_sub, coeff_X_pow, if_neg (by omega : 0 ≠ n), coeff_one, if_pos rfl, zero_sub]
    simpa [hX0, sub_neg_eq_add] using h0
  have hcoeff_j : ∀ j, 1 ≤ j → j < n - 1 → ‖p.coeff j‖ < ε := by
    intro j hj1 hj2
    have hj := hclose j hj2
    have hXj : ((X ^ n - 1 : ℂ[X]).coeff j) = 0 := by
      rw [coeff_sub, coeff_X_pow, if_neg (by omega : j ≠ n), coeff_one, if_neg (by omega : j ≠ 0),
        sub_zero]
    simpa [hXj] using hj
  have hp_eq : p = polyOf (coeffsOf n p) := (polyOf_coeffsOf hn hm hd hc).symm
  have hderiv_eval : p.derivative.eval c =
      (n : ℂ) * c ^ (n - 1) + ∑ j : Fin (n - 1), (j : ℂ) * p.coeff j * c ^ ((j : ℕ) - 1) := by
    conv_lhs => rw [hp_eq]
    simp only [polyOf, derivative_add, derivative_X_pow, derivative_sum, derivative_C_mul_X_pow,
      eval_add, eval_mul, eval_pow, eval_X, eval_finsetSum, eval_C]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [coeffsOf]; ring
  have hderiv0 : (n : ℂ) * c ^ (n - 1) =
      -(∑ j : Fin (n - 1), (j : ℂ) * p.coeff j * c ^ ((j : ℕ) - 1)) := by
    have h0 : p.derivative.eval c = 0 := hcrit.eq_zero
    rw [hderiv_eval] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hc_lt_one : ‖c‖ < 1 := by
    by_contra hge
    push Not at hge
    have hnorm_eq : (n : ℝ) * ‖c‖ ^ (n - 1) =
        ‖∑ j : Fin (n - 1), (j : ℂ) * p.coeff j * c ^ ((j : ℕ) - 1)‖ := by
      have := congrArg norm hderiv0
      simpa [norm_mul, norm_pow, norm_neg] using this
    have hsum_le : ‖∑ j : Fin (n - 1), (j : ℂ) * p.coeff j * c ^ ((j : ℕ) - 1)‖ ≤
        ((n - 1 : ℕ) : ℝ) * ((n : ℝ) * ε * ‖c‖ ^ (n - 2)) := by
      calc ‖∑ j : Fin (n - 1), (j : ℂ) * p.coeff j * c ^ ((j : ℕ) - 1)‖
          ≤ ∑ j : Fin (n - 1), ‖(j : ℂ) * p.coeff j * c ^ ((j : ℕ) - 1)‖ := norm_sum_le _ _
        _ ≤ ∑ _j : Fin (n - 1), ((n : ℝ) * ε * ‖c‖ ^ (n - 2)) := by
            refine Finset.sum_le_sum fun j _ => ?_
            by_cases hj0 : (j : ℕ) = 0
            · simp [hj0]; positivity
            · rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
              have hj_lt : ‖p.coeff j‖ ≤ ε := (hcoeff_j j (by omega) j.isLt).le
              have hj_le : (j : ℝ) ≤ n := by exact_mod_cast (show (j : ℕ) ≤ n by omega)
              have hpow_le : ‖c‖ ^ ((j : ℕ) - 1) ≤ ‖c‖ ^ (n - 2) :=
                pow_le_pow_right₀ hge (by omega)
              exact mul_le_mul (mul_le_mul hj_le hj_lt (norm_nonneg _) hn_pos.le)
                hpow_le (pow_nonneg (norm_nonneg _) _) (by positivity)
        _ = ((n - 1 : ℕ) : ℝ) * ((n : ℝ) * ε * ‖c‖ ^ (n - 2)) := by simp
    have hpow_split : ‖c‖ ^ (n - 1) = ‖c‖ ^ (n - 2) * ‖c‖ := by
      rw [← pow_succ, show n - 2 + 1 = n - 1 by omega]
    have hpow_pos : 0 < ‖c‖ ^ (n - 2) := pow_pos (by linarith) _
    have hn1_le : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
    have hcontra : (n : ℝ) * (‖c‖ ^ (n - 2) * ‖c‖) ≤ (n : ℝ) * (‖c‖ ^ (n - 2) * (n * ε)) := by
      calc (n : ℝ) * (‖c‖ ^ (n - 2) * ‖c‖)
          = (n : ℝ) * ‖c‖ ^ (n - 1) := by rw [hpow_split]
        _ ≤ ((n - 1 : ℕ) : ℝ) * ((n : ℝ) * ε * ‖c‖ ^ (n - 2)) := by rw [hnorm_eq]; exact hsum_le
        _ ≤ (n : ℝ) * ((n : ℝ) * ε * ‖c‖ ^ (n - 2)) :=
            mul_le_mul_of_nonneg_right hn1_le (by positivity)
        _ = (n : ℝ) * (‖c‖ ^ (n - 2) * (n * ε)) := by ring
    have hc_le : ‖c‖ ≤ n * ε :=
      le_of_mul_le_mul_left (le_of_mul_le_mul_left hcontra hn_pos) hpow_pos
    have hne_lt : n * ε ≤ 1 / 2 := by
      calc (n : ℝ) * ε ≤ n * (1 / (2 * n)) := mul_le_mul_of_nonneg_left hε_n hn_pos.le
        _ = 1 / 2 := by field_simp [hn_pos.ne']
    linarith
  have hcn1_le : ‖c‖ ^ (n - 1) ≤ (n : ℝ) * ε := by
    have hnorm_eq : (n : ℝ) * ‖c‖ ^ (n - 1) =
        ‖∑ j : Fin (n - 1), (j : ℂ) * p.coeff j * c ^ ((j : ℕ) - 1)‖ := by
      have := congrArg norm hderiv0
      simpa [norm_mul, norm_pow, norm_neg] using this
    have hsum_le : ‖∑ j : Fin (n - 1), (j : ℂ) * p.coeff j * c ^ ((j : ℕ) - 1)‖ ≤
        (n : ℝ) * ((n : ℝ) * ε) := by
      calc ‖∑ j : Fin (n - 1), (j : ℂ) * p.coeff j * c ^ ((j : ℕ) - 1)‖
          ≤ ∑ j : Fin (n - 1), ‖(j : ℂ) * p.coeff j * c ^ ((j : ℕ) - 1)‖ := norm_sum_le _ _
        _ ≤ ∑ _j : Fin (n - 1), ((n : ℝ) * ε) := by
            refine Finset.sum_le_sum fun j _ => ?_
            by_cases hj0 : (j : ℕ) = 0
            · simp [hj0]; positivity
            · rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
              have hj_lt : ‖p.coeff j‖ ≤ ε := (hcoeff_j j (by omega) j.isLt).le
              have hj_le : (j : ℝ) ≤ n := by exact_mod_cast (show (j : ℕ) ≤ n by omega)
              have hpow_le : ‖c‖ ^ ((j : ℕ) - 1) ≤ 1 := pow_le_one₀ (norm_nonneg _) hc_lt_one.le
              calc (j : ℝ) * ‖p.coeff j‖ * ‖c‖ ^ ((j : ℕ) - 1)
                  ≤ (j : ℝ) * ‖p.coeff j‖ * 1 :=
                    mul_le_mul_of_nonneg_left hpow_le (by positivity)
                _ = (j : ℝ) * ‖p.coeff j‖ := mul_one _
                _ ≤ (n : ℝ) * ε := mul_le_mul hj_le hj_lt (norm_nonneg _) hn_pos.le
        _ = ((n - 1 : ℕ) : ℝ) * ((n : ℝ) * ε) := by simp
        _ ≤ (n : ℝ) * ((n : ℝ) * ε) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n 1) (by positivity)
    rw [← hnorm_eq] at hsum_le
    exact le_of_mul_le_mul_left hsum_le hn_pos
  have hcn_le : ‖c‖ ^ n ≤ (n : ℝ) * ε := by
    have : ‖c‖ ^ n = ‖c‖ ^ (n - 1) * ‖c‖ := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
    rw [this]
    calc ‖c‖ ^ (n - 1) * ‖c‖ ≤ ‖c‖ ^ (n - 1) * 1 :=
          mul_le_mul_of_nonneg_left hc_lt_one.le (pow_nonneg (norm_nonneg _) _)
      _ = ‖c‖ ^ (n - 1) := mul_one _
      _ ≤ (n : ℝ) * ε := hcn1_le
  have heval_diff : p.eval c - (-1) =
      c ^ n + (p.coeff 0 + 1) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin (n - 1) => 1 ≤ (j : ℕ)),
          p.coeff j * c ^ (j : ℕ) := by
    conv_lhs => rw [hp_eq]
    simp only [polyOf, eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C, coeffsOf]
    have hsplit : ∑ j : Fin (n - 1), p.coeff j * c ^ (j : ℕ) =
        p.coeff 0 + ∑ j ∈ Finset.univ.filter (fun j : Fin (n - 1) => 1 ≤ (j : ℕ)),
          p.coeff j * c ^ (j : ℕ) := by
      have h0mem : (⟨0, by omega⟩ : Fin (n - 1)) ∈ (Finset.univ : Finset (Fin (n - 1))) :=
        Finset.mem_univ _
      rw [← Finset.add_sum_erase _ _ h0mem]
      congr 1
      · simp
      · refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and]
        exact ⟨fun h => Nat.pos_of_ne_zero (fun h0 => h (Fin.ext h0)), fun h h0 => by
          have := congrArg Fin.val h0; dsimp at this; omega⟩
    rw [hsplit]; ring
  rw [heval_diff]
  calc ‖c ^ n + (p.coeff 0 + 1) +
          ∑ j ∈ Finset.univ.filter (fun j : Fin (n - 1) => 1 ≤ (j : ℕ)),
            p.coeff j * c ^ (j : ℕ)‖
      ≤ ‖c ^ n‖ + ‖p.coeff 0 + 1‖ +
          ‖∑ j ∈ Finset.univ.filter (fun j : Fin (n - 1) => 1 ≤ (j : ℕ)),
            p.coeff j * c ^ (j : ℕ)‖ := by
        calc _ ≤ ‖c ^ n + (p.coeff 0 + 1)‖ + _ := norm_add_le _ _
          _ ≤ ‖c ^ n‖ + ‖p.coeff 0 + 1‖ + _ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ (n : ℝ) * ε + ε +
          ∑ j ∈ Finset.univ.filter (fun j : Fin (n - 1) => 1 ≤ (j : ℕ)), ε := by
        refine add_le_add (add_le_add ?_ hcoeff_0.le) ?_
        · rw [norm_pow]; exact hcn_le
        · calc ‖∑ j ∈ Finset.univ.filter (fun j : Fin (n - 1) => 1 ≤ (j : ℕ)),
                  p.coeff j * c ^ (j : ℕ)‖
              ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin (n - 1) => 1 ≤ (j : ℕ)),
                  ‖p.coeff j * c ^ (j : ℕ)‖ := norm_sum_le _ _
            _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin (n - 1) => 1 ≤ (j : ℕ)), ε := by
                refine Finset.sum_le_sum fun j hj => ?_
                have hj1 : 1 ≤ (j : ℕ) := (Finset.mem_filter.mp hj).2
                rw [norm_mul, norm_pow]
                calc ‖p.coeff j‖ * ‖c‖ ^ (j : ℕ)
                    ≤ ε * 1 := mul_le_mul (hcoeff_j j hj1 j.isLt).le
                      (pow_le_one₀ (norm_nonneg _) hc_lt_one.le) (pow_nonneg (norm_nonneg _) _)
                      hε_pos.le
                  _ = ε := mul_one _
    _ ≤ (n : ℝ) * ε + ε + (n - 1 : ℕ) * ε := by
        refine add_le_add le_rfl ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ hε_pos.le
        have hle : (Finset.univ.filter (fun j : Fin (n - 1) => 1 ≤ (j : ℕ))).card ≤ n - 1 := by
          calc _ ≤ (Finset.univ : Finset (Fin (n - 1))).card := Finset.card_filter_le _ _
            _ = n - 1 := Fintype.card_fin (n - 1)
        exact_mod_cast hle
    _ = 2 * (n : ℝ) * ε := by
        have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
          exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ n)
        linear_combination ε * hcast
    _ ≤ 2 * (n : ℝ) * (d / (4 * (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hε_d (by positivity)
    _ = d / 2 := by field_simp [hn_pos.ne']; ring

/- ### Section 4: Compactness of normalized polynomials `K_n` -/

private lemma tendsto_eval_polyOf {n : ℕ} {aseq : ℕ → Fin (n - 1) → ℂ} {a : Fin (n - 1) → ℂ}
    {cseq : ℕ → ℂ} {c : ℂ}
    (ha : Tendsto aseq atTop (nhds a)) (hc : Tendsto cseq atTop (nhds c)) :
    Tendsto (fun k => (polyOf (aseq k)).eval (cseq k)) atTop (nhds ((polyOf a).eval c)) := by
  have heval : ∀ b : Fin (n - 1) → ℂ, ∀ z : ℂ,
      (polyOf b).eval z = z ^ n + ∑ j : Fin (n - 1), b j * z ^ (j : ℕ) := by
    intro b z; simp [polyOf, eval_finsetSum]
  simp_rw [heval]
  exact (hc.pow n).add (tendsto_finsetSum Finset.univ fun j _ =>
    ((tendsto_pi_nhds.mp ha) j).mul (hc.pow (j : ℕ)))

private lemma tendsto_deriv_eval_polyOf {n : ℕ} {aseq : ℕ → Fin (n - 1) → ℂ} {a : Fin (n - 1) → ℂ}
    {cseq : ℕ → ℂ} {c : ℂ}
    (ha : Tendsto aseq atTop (nhds a)) (hc : Tendsto cseq atTop (nhds c)) :
    Tendsto (fun k => (polyOf (aseq k)).derivative.eval (cseq k)) atTop
      (nhds ((polyOf a).derivative.eval c)) := by
  have heval : ∀ b : Fin (n - 1) → ℂ, ∀ z : ℂ,
      (polyOf b).derivative.eval z =
        (n : ℂ) * z ^ (n - 1) + ∑ j : Fin (n - 1), (j : ℂ) * b j * z ^ ((j : ℕ) - 1) := by
    intro b z
    simp only [polyOf, derivative_add, derivative_X_pow, derivative_sum, derivative_C_mul_X_pow,
      eval_add, eval_mul, eval_pow, eval_X, eval_finsetSum, eval_C]
    congr 1; refine Finset.sum_congr rfl fun j _ => by ring
  simp_rw [heval]
  exact (tendsto_const_nhds.mul (hc.pow (n - 1))).add
    (tendsto_finsetSum Finset.univ fun j _ =>
      (tendsto_const_nhds.mul ((tendsto_pi_nhds.mp ha) j)).mul (hc.pow ((j : ℕ) - 1)))

private lemma exists_deriv_root_tendsto {n : ℕ} (hn : 2 ≤ n)
    {aseq : ℕ → Fin (n - 1) → ℂ} {a : Fin (n - 1) → ℂ}
    (ha : Tendsto aseq atTop (nhds a))
    {c : ℂ} (hc : (polyOf a).derivative.IsRoot c) :
    ∃ cseq : ℕ → ℂ, (∀ k, (polyOf (aseq k)).derivative.IsRoot (cseq k)) ∧
      Tendsto cseq atTop (nhds c) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let g : (Fin (n - 1) → ℂ) → ℂ[X] := fun b => C ((n : ℂ)⁻¹) * (polyOf b).derivative
  have hg_monic : ∀ b, (g b).Monic := by
    intro b
    have hdeg : (polyOf b).derivative.natDegree = n - 1 :=
      natDegree_derivative_of_monic hn (monic_polyOf hn b) (natDegree_polyOf hn b)
    have hlc : (polyOf b).derivative.leadingCoeff = (n : ℂ) := by
      rw [leadingCoeff, hdeg, coeff_derivative, Nat.sub_add_cancel (by omega : 1 ≤ n),
        coeff_polyOf hn, if_pos rfl, one_mul]
      exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ n)
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, hlc, inv_mul_cancel₀ hn0]
  have hg_deg : ∀ b, (g b).natDegree = n - 1 := by
    intro b
    rw [natDegree_C_mul (inv_ne_zero hn0),
      natDegree_derivative_of_monic hn (monic_polyOf hn b) (natDegree_polyOf hn b)]
  have hg_eval_tend : Tendsto (fun k => (g (aseq k)).eval c) atTop (nhds 0) := by
    have hlim : Tendsto (fun k => (n : ℂ)⁻¹ * (polyOf (aseq k)).derivative.eval c) atTop
        (nhds ((n : ℂ)⁻¹ * (polyOf a).derivative.eval c)) :=
      tendsto_const_nhds.mul (tendsto_deriv_eval_polyOf ha tendsto_const_nhds)
    simpa [g, hc.eq_zero] using hlim
  have hex_root : ∀ k : ℕ, ∃ r : ℂ, (polyOf (aseq k)).derivative.IsRoot r ∧
      ‖c - r‖ ^ (n - 1) ≤ ‖(g (aseq k)).eval c‖ := by
    intro k
    have hsp : (g (aseq k)).Splits := IsAlgClosed.splits (g (aseq k))
    have hcard : (g (aseq k)).roots.card = n - 1 := by
      rw [← hsp.natDegree_eq_card_roots, hg_deg]
    have hne : (g (aseq k)).roots.toFinset.Nonempty := by
      rw [Multiset.toFinset_nonempty]
      intro hemp; rw [hemp, Multiset.card_zero] at hcard; omega
    obtain ⟨r, hr_mem, hr_min⟩ := Finset.exists_min_image (g (aseq k)).roots.toFinset
      (fun z => ‖c - z‖) hne
    refine ⟨r, ?_, ?_⟩
    · rw [Multiset.mem_toFinset, mem_roots (hg_monic (aseq k)).ne_zero] at hr_mem
      have h1 : (n : ℂ)⁻¹ * (polyOf (aseq k)).derivative.eval r = 0 := by
        simpa [g, eval_mul, eval_C] using hr_mem
      exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero hn0)
    · have hprod : (g (aseq k)).eval c = ((g (aseq k)).roots.map (fun z => c - z)).prod := by
        conv_lhs => rw [hsp.eq_prod_roots_of_monic (hg_monic (aseq k))]
        rw [eval_multiset_prod, Multiset.map_map]
        congr 1; refine Multiset.map_congr rfl fun z _ => by simp
      have hnorm_prod : ∀ s : Multiset ℂ, ‖s.prod‖ = (s.map norm).prod := by
        intro s; induction s using Multiset.induction_on with
        | empty => simp
        | cons x t ih => rw [Multiset.prod_cons, norm_mul, ih, Multiset.map_cons, Multiset.prod_cons]
      rw [hprod, hnorm_prod, Multiset.map_map]
      have hle : (Multiset.replicate (n - 1) ‖c - r‖).prod ≤
          ((g (aseq k)).roots.map (fun z => ‖c - z‖)).prod := by
        rw [← hcard]
        have hmap : ∀ (s : Multiset ℂ), (∀ z ∈ s, ‖c - r‖ ≤ ‖c - z‖) →
            ‖c - r‖ ^ s.card ≤ (s.map (fun z => ‖c - z‖)).prod := by
          intro s
          induction s using Multiset.induction_on with
          | empty => simp
          | cons a s ih =>
            intro hall
            rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons]
            exact mul_le_mul (hall a (Multiset.mem_cons_self a s))
              (ih fun z hz => hall z (Multiset.mem_cons_of_mem hz))
              (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)
        rw [Multiset.prod_replicate]
        exact hmap _ (fun z hz => hr_min z (Multiset.mem_toFinset.mpr hz))
      simpa [Multiset.prod_replicate] using hle
  choose cseq hcseq_root hcseq_bound using hex_root
  refine ⟨cseq, hcseq_root, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hεp : 0 < ε ^ (n - 1) := pow_pos hε (n - 1)
  have hnorm_tend : Tendsto (fun k => ‖(g (aseq k)).eval c‖) atTop (nhds 0) := by
    simpa using hg_eval_tend.norm
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hnorm_tend) (ε ^ (n - 1)) hεp
  refine ⟨N, fun k hk => ?_⟩
  have h1 : ‖(g (aseq k)).eval c‖ < ε ^ (n - 1) := by
    simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hN k hk
  have h2 : ‖c - cseq k‖ ^ (n - 1) < ε ^ (n - 1) := lt_of_le_of_lt (hcseq_bound k) h1
  rw [dist_eq_norm, norm_sub_rev]
  by_contra hge
  push Not at hge
  have := pow_le_pow_left₀ hε.le hge (n - 1)
  linarith

private lemma deriv_root_bound {n : ℕ} (hn : 2 ≤ n) (a : Fin (n - 1) → ℂ) {c : ℂ}
    (hc : (polyOf a).derivative.IsRoot c) :
    ‖c‖ ≤ 1 + ∑ j : Fin (n - 1), ‖a j‖ := by
  by_cases hc1 : ‖c‖ ≤ 1
  · linarith [Finset.sum_nonneg (s := Finset.univ) fun (j : Fin (n - 1)) _ => norm_nonneg (a j)]
  · push Not at hc1
    have hderiv0 : (n : ℂ) * c ^ (n - 1) =
        -(∑ j : Fin (n - 1), (j : ℂ) * a j * c ^ ((j : ℕ) - 1)) := by
      have h0 : (polyOf a).derivative.eval c = 0 := hc.eq_zero
      simp only [polyOf, derivative_add, derivative_X_pow, derivative_sum, derivative_C_mul_X_pow,
        eval_add, eval_mul, eval_natCast, eval_pow, eval_X, eval_finsetSum, eval_C] at h0
      have h0' : (n : ℂ) * c ^ (n - 1) +
          ∑ j : Fin (n - 1), (j : ℂ) * a j * c ^ ((j : ℕ) - 1) = 0 := by
        convert h0 using 2; refine Finset.sum_congr rfl fun j _ => by ring
      exact eq_neg_of_add_eq_zero_left h0'
    have hnorm_eq : (n : ℝ) * ‖c‖ ^ (n - 1) =
        ‖∑ j : Fin (n - 1), (j : ℂ) * a j * c ^ ((j : ℕ) - 1)‖ := by
      have := congrArg norm hderiv0
      simpa [norm_mul, norm_pow, norm_neg] using this
    have hsum_le : ‖∑ j : Fin (n - 1), (j : ℂ) * a j * c ^ ((j : ℕ) - 1)‖ ≤
        (n : ℝ) * ‖c‖ ^ (n - 2) * ∑ j : Fin (n - 1), ‖a j‖ := by
      calc _ ≤ ∑ j : Fin (n - 1), ‖(j : ℂ) * a j * c ^ ((j : ℕ) - 1)‖ := norm_sum_le _ _
        _ ≤ ∑ j : Fin (n - 1), ((n : ℝ) * ‖c‖ ^ (n - 2) * ‖a j‖) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
            have hj_le : (j : ℝ) ≤ n := by exact_mod_cast (show (j : ℕ) ≤ n by omega)
            have hpow_le : ‖c‖ ^ ((j : ℕ) - 1) ≤ ‖c‖ ^ (n - 2) :=
              pow_le_pow_right₀ hc1.le (by omega)
            calc (j : ℝ) * ‖a j‖ * ‖c‖ ^ ((j : ℕ) - 1)
                ≤ (n : ℝ) * ‖a j‖ * ‖c‖ ^ (n - 2) :=
                  mul_le_mul (mul_le_mul_of_nonneg_right hj_le (norm_nonneg _))
                    hpow_le (pow_nonneg (norm_nonneg _) _) (by positivity)
              _ = (n : ℝ) * ‖c‖ ^ (n - 2) * ‖a j‖ := by ring
        _ = (n : ℝ) * ‖c‖ ^ (n - 2) * ∑ j : Fin (n - 1), ‖a j‖ := by rw [← Finset.mul_sum]
    have hpow_split : ‖c‖ ^ (n - 1) = ‖c‖ ^ (n - 2) * ‖c‖ := by
      rw [← pow_succ, show n - 2 + 1 = n - 1 by omega]
    have hpos : 0 < (n : ℝ) * ‖c‖ ^ (n - 2) :=
      mul_pos (Nat.cast_pos.mpr (by omega)) (pow_pos (by linarith) _)
    rw [← hnorm_eq, hpow_split, ← mul_assoc] at hsum_le
    have := le_of_mul_le_mul_left hsum_le hpos
    linarith

private def Kn (n : ℕ) : Set (Fin (n - 1) → ℂ) :=
  {a | (∀ c : ℂ, (polyOf a).derivative.IsRoot c →
        ((polyOf a).eval c).im = 0 ∧ |((polyOf a).eval c).re| ≤ 1) ∧
      (∃ c : ℂ, (polyOf a).derivative.IsRoot c ∧ (polyOf a).eval c = 1) ∧
      (∃ c : ℂ, (polyOf a).derivative.IsRoot c ∧ (polyOf a).eval c = -1)}

private lemma isClosed_Kn_val {n : ℕ} (hn : 2 ≤ n)
    {aseq : ℕ → Fin (n - 1) → ℂ} {a : Fin (n - 1) → ℂ} (ha_tend : Tendsto aseq atTop (nhds a))
    (v : ℂ) (hv : ∀ k, ∃ c : ℂ, (polyOf (aseq k)).derivative.IsRoot c ∧ (polyOf (aseq k)).eval c = v) :
    ∃ c : ℂ, (polyOf a).derivative.IsRoot c ∧ (polyOf a).eval c = v := by
  choose cseq hcseq_root hcseq_val using hv
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ k, ‖cseq k‖ ≤ B := by
    have hsum_tend : Tendsto (fun k => 1 + ∑ j : Fin (n - 1), ‖aseq k j‖) atTop
        (nhds (1 + ∑ j : Fin (n - 1), ‖a j‖)) :=
      tendsto_const_nhds.add (tendsto_finsetSum Finset.univ fun j _ =>
        ((tendsto_pi_nhds.mp ha_tend) j).norm)
    obtain ⟨M, hM⟩ := hsum_tend.isBoundedUnder_le
    rw [Filter.eventually_map, Filter.eventually_atTop] at hM
    obtain ⟨N, hN⟩ := hM
    refine ⟨max M ((Finset.range (N + 1)).sup' ⟨0, by simp⟩
      (fun k => 1 + ∑ j : Fin (n - 1), ‖aseq k j‖)), fun k => ?_⟩
    refine le_trans (deriv_root_bound hn (aseq k) (hcseq_root k)) ?_
    by_cases hk : N ≤ k
    · exact le_trans (hN k hk) (le_max_left _ _)
    · exact le_trans (Finset.le_sup' (fun k => 1 + ∑ j : Fin (n - 1), ‖aseq k j‖)
        (Finset.mem_range.mpr (by omega))) (le_max_right _ _)
  have hcomp : IsCompact (closedBall (0 : ℂ) B) := isCompact_closedBall 0 B
  obtain ⟨c, _, φ, hφ_mono, hc_tend⟩ := hcomp.tendsto_subseq (fun k => by
    rw [mem_closedBall_zero_iff]; exact hB k)
  have hderiv_tend := tendsto_deriv_eval_polyOf (ha_tend.comp hφ_mono.tendsto_atTop) hc_tend
  have hval_tend := tendsto_eval_polyOf (ha_tend.comp hφ_mono.tendsto_atTop) hc_tend
  simp only [Function.comp_apply] at hderiv_tend hval_tend
  refine ⟨c, ?_, ?_⟩
  · change (polyOf a).derivative.eval c = 0
    have h0 : (fun k => (polyOf (aseq (φ k))).derivative.eval (cseq (φ k))) = fun _ => 0 :=
      funext fun k => (hcseq_root (φ k)).eq_zero
    rw [h0] at hderiv_tend
    exact tendsto_nhds_unique hderiv_tend tendsto_const_nhds
  · have h1 : (fun k => (polyOf (aseq (φ k))).eval (cseq (φ k))) = fun _ => v :=
      funext fun k => hcseq_val (φ k)
    rw [h1] at hval_tend
    exact tendsto_nhds_unique hval_tend tendsto_const_nhds

private lemma isClosed_Kn {n : ℕ} (hn : 2 ≤ n) : IsClosed (Kn n) := by
  rw [← isSeqClosed_iff_isClosed]
  intro aseq a ha_mem ha_tend
  refine ⟨?_, isClosed_Kn_val hn ha_tend 1 (fun k => (ha_mem k).2.1),
    isClosed_Kn_val hn ha_tend (-1) (fun k => (ha_mem k).2.2)⟩
  intro c hc
  obtain ⟨cseq, hcseq_root, hcseq_tend⟩ := exists_deriv_root_tendsto hn ha_tend hc
  have hval_tend := tendsto_eval_polyOf ha_tend hcseq_tend
  have him_tend : Tendsto (fun k => ((polyOf (aseq k)).eval (cseq k)).im) atTop
      (nhds (((polyOf a).eval c).im)) := Complex.continuous_im.continuousAt.tendsto.comp hval_tend
  have hre_tend : Tendsto (fun k => |((polyOf (aseq k)).eval (cseq k)).re|) atTop
      (nhds |((polyOf a).eval c).re|) :=
    (continuous_abs.comp Complex.continuous_re).continuousAt.tendsto.comp hval_tend
  have him0 : ((polyOf a).eval c).im = 0 := by
    have hconst : (fun k => ((polyOf (aseq k)).eval (cseq k)).im) = fun _ => 0 :=
      funext fun k => ((ha_mem k).1 (cseq k) (hcseq_root k)).1
    rw [hconst] at him_tend
    exact tendsto_nhds_unique him_tend tendsto_const_nhds
  have hre1 : |((polyOf a).eval c).re| ≤ 1 :=
    le_of_tendsto hre_tend (Eventually.of_forall fun k => ((ha_mem k).1 (cseq k) (hcseq_root k)).2)
  exact ⟨him0, hre1⟩

private lemma polyOf_scale_eval {n : ℕ} {s : ℝ} (hs : s ≠ 0) (a : Fin (n - 1) → ℂ) (z : ℂ) :
    (polyOf (fun j : Fin (n - 1) => a j / ((s : ℂ) ^ (n - (j : ℕ))))).eval z =
      ((s : ℂ) ^ n)⁻¹ * (polyOf a).eval ((s : ℂ) * z) := by
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  simp only [polyOf, eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C]
  rw [mul_add, Finset.mul_sum, mul_pow, inv_mul_cancel_left₀ (pow_ne_zero n hs_ne)]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_pow]
  have hpow : (s : ℂ) ^ n = (s : ℂ) ^ (n - (j : ℕ)) * (s : ℂ) ^ (j : ℕ) := by
    rw [← pow_add, Nat.sub_add_cancel (by omega : (j : ℕ) ≤ n)]
  rw [hpow, mul_inv]
  field_simp [hs_ne]

private lemma polyOf_scale_deriv_eval {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs : s ≠ 0)
    (a : Fin (n - 1) → ℂ) (z : ℂ) :
    (polyOf (fun j : Fin (n - 1) => a j / ((s : ℂ) ^ (n - (j : ℕ))))).derivative.eval z =
      ((s : ℂ) ^ (n - 1))⁻¹ * (polyOf a).derivative.eval ((s : ℂ) * z) := by
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  simp only [polyOf, derivative_add, derivative_X_pow, derivative_sum, derivative_C_mul_X_pow,
    eval_add, eval_mul, eval_pow, eval_X, eval_finsetSum, eval_C]
  rw [mul_add, Finset.mul_sum, mul_pow]
  have h1 : ((s : ℂ) ^ (n - 1))⁻¹ * ((n : ℂ) * ((s : ℂ) ^ (n - 1) * z ^ (n - 1))) =
      (n : ℂ) * z ^ (n - 1) := by field_simp [hs_ne]
  rw [h1]; congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj0 : (j : ℕ) = 0
  · simp [hj0]
  · rw [mul_pow]
    have hpow : (s : ℂ) ^ (n - 1) = (s : ℂ) ^ (n - (j : ℕ)) * (s : ℂ) ^ ((j : ℕ) - 1) := by
      rw [← pow_add, show n - (j : ℕ) + ((j : ℕ) - 1) = n - 1 by omega]
    rw [hpow, mul_inv]; field_simp [hs_ne]

private lemma isBounded_Kn {n : ℕ} (hn : 2 ≤ n) : Bornology.IsBounded (Kn n) := by
  by_contra hnot
  have hunb : ∀ k : ℕ, ∃ a ∈ Kn n, (k + 1 : ℝ) < ‖a‖ := by
    intro k
    by_contra hall
    push Not at hall
    exact hnot (Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨k + 1, fun a ha => by
      rw [mem_closedBall_zero_iff]; exact hall a ha⟩)
  choose aseq ha_mem ha_norm using hunb
  let scale : (Fin (n - 1) → ℂ) → ℝ := fun a =>
    Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      (fun j : Fin (n - 1) => ‖a j‖ ^ (1 / ((n - (j : ℕ) : ℕ) : ℝ)))
  have hscale_pos : ∀ k, 0 < scale (aseq k) := by
    intro k
    have hpos_norm : 0 < ‖aseq k‖ := lt_trans (by positivity) (ha_norm k)
    have hne : ∃ j : Fin (n - 1), aseq k j ≠ 0 := by
      by_contra h0; push Not at h0
      have : aseq k = 0 := funext h0
      rw [this, norm_zero] at hpos_norm; exact lt_irrefl 0 hpos_norm
    obtain ⟨j, hj⟩ := hne
    have hj_pos : 0 < ‖aseq k j‖ ^ (1 / ((n - (j : ℕ) : ℕ) : ℝ)) :=
      Real.rpow_pos_of_pos (norm_pos_iff.mpr hj) _
    exact lt_of_lt_of_le hj_pos
      (Finset.le_sup' (fun j : Fin (n - 1) => ‖aseq k j‖ ^ (1 / ((n - (j : ℕ) : ℕ) : ℝ)))
        (Finset.mem_univ j))
  have hscale_tend : Tendsto (fun k => scale (aseq k)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    let N : ℕ := Nat.ceil (max M 1 ^ n)
    refine ⟨N, fun k hk => ?_⟩
    have hk1 : (max M 1) ^ n < ‖aseq k‖ := by
      have h1 : (max M 1) ^ n ≤ (N : ℝ) := Nat.le_ceil _
      have h2 : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith [ha_norm k]
    have hj_exists : ∃ j : Fin (n - 1), (max M 1) ^ n < ‖aseq k j‖ := by
      by_contra hall
      push Not at hall
      have hle : ‖aseq k‖ ≤ (max M 1) ^ n :=
        (pi_norm_le_iff_of_nonneg (by positivity)).mpr hall
      linarith
    obtain ⟨j, hj_gt⟩ := hj_exists
    have hpow_le : (max M 1) ^ (n - (j : ℕ)) ≤ (max M 1) ^ n :=
      pow_le_pow_right₀ (le_max_right M 1) (Nat.sub_le n j)
    have hgt2 : (max M 1) ^ (n - (j : ℕ)) ≤ ‖aseq k j‖ := le_trans hpow_le hj_gt.le
    have hd_pos : (0 : ℝ) < ((n - (j : ℕ) : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hrpow : max M 1 ≤ ‖aseq k j‖ ^ (1 / ((n - (j : ℕ) : ℕ) : ℝ)) := by
      calc max M 1 = ((max M 1) ^ (n - (j : ℕ))) ^ (1 / ((n - (j : ℕ) : ℕ) : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
              mul_one_div_cancel hd_pos.ne', Real.rpow_one]
        _ ≤ ‖aseq k j‖ ^ (1 / ((n - (j : ℕ) : ℕ) : ℝ)) :=
            Real.rpow_le_rpow (by positivity) hgt2 (by positivity)
    exact le_trans (le_max_left M 1) (le_trans hrpow
      (Finset.le_sup' (fun j : Fin (n - 1) => ‖aseq k j‖ ^ (1 / ((n - (j : ℕ) : ℕ) : ℝ)))
        (Finset.mem_univ j)))
  let bseq : ℕ → Fin (n - 1) → ℂ := fun k j =>
    aseq k j / ((scale (aseq k) : ℂ) ^ (n - (j : ℕ)))
  have hb_norm_le : ∀ k j, ‖bseq k j‖ ≤ 1 := by
    intro k j
    dsimp [bseq]
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hscale_pos k).le]
    rw [div_le_one (pow_pos (hscale_pos k) _)]
    have hle : ‖aseq k j‖ ^ (1 / ((n - (j : ℕ) : ℕ) : ℝ)) ≤ scale (aseq k) :=
      Finset.le_sup' (fun j : Fin (n - 1) => ‖aseq k j‖ ^ (1 / ((n - (j : ℕ) : ℕ) : ℝ)))
        (Finset.mem_univ j)
    have hd_pos : (0 : ℝ) < ((n - (j : ℕ) : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    calc ‖aseq k j‖ = (‖aseq k j‖ ^ (1 / ((n - (j : ℕ) : ℕ) : ℝ))) ^ (n - (j : ℕ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
            one_div_mul_cancel hd_pos.ne', Real.rpow_one]
      _ ≤ (scale (aseq k)) ^ (n - (j : ℕ)) :=
          pow_le_pow_left₀ (Real.rpow_nonneg (norm_nonneg _) _) hle _
  have hb_exists_one : ∀ k, ∃ j : Fin (n - 1), ‖bseq k j‖ = 1 := by
    intro k
    obtain ⟨j, _, hj_eq⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      (fun j : Fin (n - 1) => ‖aseq k j‖ ^ (1 / ((n - (j : ℕ) : ℕ) : ℝ)))
    refine ⟨j, ?_⟩
    dsimp [bseq]
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hscale_pos k).le]
    have hd_pos : (0 : ℝ) < ((n - (j : ℕ) : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have heq : ‖aseq k j‖ = (scale (aseq k)) ^ (n - (j : ℕ)) := by
      dsimp only [scale]
      rw [hj_eq, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
        one_div_mul_cancel hd_pos.ne', Real.rpow_one]
    rw [heq, div_self (pow_pos (hscale_pos k) _).ne']
  have hcomp : IsCompact (closedBall (0 : Fin (n - 1) → ℂ) 1) := isCompact_closedBall 0 1
  obtain ⟨b, _, φ, hφ_mono, hb_tend⟩ := hcomp.tendsto_subseq (fun k => by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    exact hb_norm_le k)
  have hb_ne_zero : b ≠ 0 := by
    have hnorm_b : ‖b‖ = 1 := by
      have h1 : ∀ k, ‖bseq (φ k)‖ = 1 := by
        intro k
        apply le_antisymm
        · exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr (hb_norm_le (φ k))
        · obtain ⟨j, hj⟩ := hb_exists_one (φ k)
          rw [← hj]; exact norm_le_pi_norm (bseq (φ k)) j
      have hlim := hb_tend.norm
      simp only [Function.comp_apply, h1] at hlim
      exact tendsto_nhds_unique hlim tendsto_const_nhds
    intro h0; rw [h0, norm_zero] at hnorm_b; norm_num at hnorm_b
  have hcv_zero : ∀ c : ℂ, (polyOf b).derivative.IsRoot c → (polyOf b).eval c = 0 := by
    intro c hc
    obtain ⟨cseq, hcseq_root, hcseq_tend⟩ := exists_deriv_root_tendsto hn hb_tend hc
    have hval_tend := tendsto_eval_polyOf hb_tend hcseq_tend
    have hnorm_bound : ∀ k, ‖(polyOf (bseq (φ k))).eval (cseq k)‖ ≤
        1 / (scale (aseq (φ k))) ^ n := by
      intro k
      set s : ℝ := scale (aseq (φ k))
      have hs_pos : 0 < s := hscale_pos (φ k)
      have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
      have hscale_deriv : (polyOf (aseq (φ k))).derivative.IsRoot ((s : ℂ) * cseq k) := by
        have h0 : (polyOf (bseq (φ k))).derivative.eval (cseq k) = 0 := (hcseq_root k).eq_zero
        have hd_eq : (polyOf (bseq (φ k))).derivative.eval (cseq k) =
            ((s : ℂ) ^ (n - 1))⁻¹ * (polyOf (aseq (φ k))).derivative.eval ((s : ℂ) * cseq k) :=
          polyOf_scale_deriv_eval hn hs_pos.ne' (aseq (φ k)) (cseq k)
        rw [hd_eq] at h0
        exact (mul_eq_zero.mp h0).resolve_left (inv_ne_zero (pow_ne_zero _ hs_ne))
      have hev_eq : (polyOf (bseq (φ k))).eval (cseq k) =
          ((s : ℂ) ^ n)⁻¹ * (polyOf (aseq (φ k))).eval ((s : ℂ) * cseq k) :=
        polyOf_scale_eval hs_pos.ne' (aseq (φ k)) (cseq k)
      rw [hev_eq, norm_mul, norm_inv, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hs_pos.le, inv_mul_eq_div]
      have hcv_le1 : ‖(polyOf (aseq (φ k))).eval ((s : ℂ) * cseq k)‖ ≤ 1 := by
        have hcvk := (ha_mem (φ k)).1 ((s : ℂ) * cseq k) hscale_deriv
        set w := (polyOf (aseq (φ k))).eval ((s : ℂ) * cseq k)
        have hw : w = (w.re : ℂ) := Complex.ext rfl (by simp [hcvk.1])
        rw [hw, Complex.norm_real, Real.norm_eq_abs]
        exact hcvk.2
      exact div_le_div_of_nonneg_right hcv_le1 (pow_nonneg hs_pos.le n)
    have hinv_tend : Tendsto (fun k => 1 / (scale (aseq (φ k))) ^ n) atTop (nhds 0) := by
      have hs_tend : Tendsto (fun k => (scale (aseq (φ k))) ^ n) atTop atTop :=
        (tendsto_pow_atTop (by omega : n ≠ 0)).comp (hscale_tend.comp hφ_mono.tendsto_atTop)
      have h1 : Tendsto (fun k => ((scale (aseq (φ k))) ^ n)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp hs_tend
      simpa [one_div] using h1
    have hnorm_zero : ‖(polyOf b).eval c‖ ≤ 0 :=
      le_of_tendsto_of_tendsto hval_tend.norm hinv_tend (Eventually.of_forall hnorm_bound)
    exact norm_eq_zero.mp (le_antisymm hnorm_zero (norm_nonneg _))
  have hbeq : polyOf b = X ^ n :=
    centered_monic_eq_X_pow_of_critVal_zero hn (monic_polyOf hn b) (natDegree_polyOf hn b)
      (coeff_sub_one_polyOf hn b) hcv_zero
  apply hb_ne_zero
  ext j
  have h1 := congrArg (fun p : ℂ[X] => p.coeff j) hbeq
  rw [coeff_polyOf hn, if_neg (by omega : (j : ℕ) ≠ n), dif_pos j.isLt,
    coeff_X_pow, if_neg (by omega : (j : ℕ) ≠ n)] at h1
  exact h1

private lemma isCompact_Kn {n : ℕ} (hn : 2 ≤ n) : IsCompact (Kn n) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_Kn hn) (isBounded_Kn hn)

/- ### Section 5: Real slice polynomial, uniform compact support in `h`, and measurability -/

private noncomputable def imPoly (P : ℂ[X]) : ℝ[X] :=
  ∑ k ∈ Finset.range (P.natDegree + 1), C (P.coeff k).im * X ^ k

private lemma coeff_imPoly (P : ℂ[X]) (k : ℕ) : (imPoly P).coeff k = (P.coeff k).im := by
  unfold imPoly
  rw [finsetSum_coeff]
  simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hk : k < P.natDegree + 1
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · intro h; exact absurd (Finset.mem_range.mpr hk) h
  · rw [Finset.sum_eq_zero]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), Complex.zero_im]
    · intro j hj
      have hj' := Finset.mem_range.mp hj
      simp [show k ≠ j by omega]

private lemma eval_imPoly (P : ℂ[X]) (x : ℝ) : (imPoly P).eval x = (P.eval (x : ℂ)).im := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_self P.natDegree)]
  simp_rw [Complex.im_sum]
  unfold imPoly
  rw [eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  rw [← Complex.ofReal_pow, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]

private noncomputable def slicePoly (F : ℂ[X]) (θ h : ℝ) : ℝ[X] :=
  imPoly (F.comp (C (Complex.exp ((θ : ℂ) * Complex.I)) * (X + C ((h : ℂ) * Complex.I))))

private lemma eval_slicePoly (F : ℂ[X]) (θ h x : ℝ) :
    (slicePoly F θ h).eval x =
      (F.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im := by
  unfold slicePoly
  rw [eval_imPoly, eval_comp]
  simp

private lemma coeff_slicePoly_zero (F : ℂ[X]) (θ : ℝ) (k : ℕ) :
    (slicePoly F θ 0).coeff k = (F.coeff k * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)).im := by
  unfold slicePoly
  rw [coeff_imPoly]
  congr 1
  have hcomp : F.comp (C (Complex.exp ((θ : ℂ) * Complex.I)) * (X + C ((0 : ℝ) * Complex.I))) =
      F.comp (C (Complex.exp ((θ : ℂ) * Complex.I)) * X) := by simp
  rw [hcomp, Polynomial.comp_eq_sum_left, Polynomial.sum_def, finsetSum_coeff]
  simp_rw [mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul, coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  have hexp : Complex.exp ((θ : ℂ) * Complex.I) ^ k =
      Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) := by
    rw [← Complex.exp_nat_mul]; ring_nf
  by_cases hk : k ∈ F.support
  · rw [Finset.sum_eq_single k]
    · simp [hexp]
    · intro j _ hj; simp [Ne.symm hj]
    · intro h; exact absurd hk h
  · rw [Finset.sum_eq_zero]
    · rw [mem_support_iff, not_not] at hk; simp [hk]
    · intro j hj; simp [show k ≠ j from fun h => hk (h ▸ hj)]

private lemma slicePoly_coeff_top {n : ℕ} {F : ℂ[X]} (hm : F.Monic) (hd : F.natDegree = n)
    (θ h : ℝ) :
    (slicePoly F θ h).coeff n = Real.sin ((n : ℝ) * θ) ∧
    ∀ k, n < k → (slicePoly F θ h).coeff k = 0 := by
  set L : ℂ[X] := C (Complex.exp ((θ : ℂ) * Complex.I)) * (X + C ((h : ℂ) * Complex.I))
  have hL_deg : L.natDegree = 1 := by
    have he_ne : Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    rw [natDegree_C_mul he_ne, natDegree_X_add_C]
  have hL_lc : L.leadingCoeff = Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [leadingCoeff_mul, leadingCoeff_C, (monic_X_add_C _).leadingCoeff, mul_one]
  have hcomp_deg : (F.comp L).natDegree = n := by
    rw [natDegree_comp, hd, hL_deg, mul_one]
  have hcomp_lc : (F.comp L).leadingCoeff = Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) := by
    rw [leadingCoeff_comp (by rw [hL_deg]; omega), hm.leadingCoeff, one_mul, hd, hL_lc,
      ← Complex.exp_nat_mul]
    ring_nf
  constructor
  · unfold slicePoly
    rw [coeff_imPoly]
    conv_lhs => rw [← hcomp_deg, ← leadingCoeff, hcomp_lc]
    have h1 : (n : ℂ) * (θ : ℂ) * Complex.I = (((n : ℝ) * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_im, Complex.I_re]
    ring
  · intro k hk
    unfold slicePoly
    rw [coeff_imPoly, coeff_eq_zero_of_natDegree_lt (by omega : (F.comp L).natDegree < k),
      Complex.zero_im]

private lemma slicePoly_natDegree_eq {n : ℕ} {F : ℂ[X]} (hm : F.Monic) (hd : F.natDegree = n)
    {θ : ℝ} (hsin : Real.sin ((n : ℝ) * θ) ≠ 0) (h : ℝ) :
    (slicePoly F θ h).natDegree = n ∧ (slicePoly F θ h).leadingCoeff = Real.sin ((n : ℝ) * θ) := by
  obtain ⟨htop, hgt⟩ := slicePoly_coeff_top hm hd θ h
  have hdeg : (slicePoly F θ h).natDegree = n := by
    apply le_antisymm
    · rw [natDegree_le_iff_coeff_eq_zero]; exact hgt
    · apply le_natDegree_of_ne_zero; rwa [htop]
  exact ⟨hdeg, by rw [leadingCoeff, hdeg, htop]⟩

private lemma slicePoly_ncard_le {n : ℕ} {F : ℂ[X]} (hm : F.Monic) (hd : F.natDegree = n)
    {θ : ℝ} (hsin : Real.sin ((n : ℝ) * θ) ≠ 0) (h : ℝ) :
    ({x : ℝ | (F.eval (Complex.exp ((θ : ℂ) * Complex.I) *
      ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard ≤ n := by
  obtain ⟨hdeg, hlc⟩ := slicePoly_natDegree_eq hm hd hsin h
  have hne : slicePoly F θ h ≠ 0 := by
    intro h0; rw [h0, leadingCoeff_zero] at hlc; exact hsin hlc.symm
  have hset : {x : ℝ | (F.eval (Complex.exp ((θ : ℂ) * Complex.I) *
      ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0} =
      (slicePoly F θ h).roots.toFinset := by
    ext x
    simp [← eval_slicePoly, Multiset.mem_toFinset, mem_roots hne]
  rw [hset, Set.ncard_coe_finset]
  calc (slicePoly F θ h).roots.toFinset.card
      ≤ (slicePoly F θ h).roots.card := Multiset.toFinset_card_le _
    _ ≤ (slicePoly F θ h).natDegree := card_roots' _
    _ = n := hdeg

private lemma slicePoly_ncard_eq_of_large_h {n : ℕ} (hn : 2 ≤ n) {F : ℂ[X]}
    (hm : F.Monic) (hd : F.natDegree = n) {θ : ℝ} (hsin : Real.sin ((n : ℝ) * θ) ≠ 0)
    {h : ℝ} (hh : 1 + ∑ k ∈ Finset.range n, ‖F.coeff k‖ < |h|) :
    ({x : ℝ | (F.eval (Complex.exp ((θ : ℂ) * Complex.I) *
      ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard = n := by
  apply le_antisymm (slicePoly_ncard_le hm hd hsin h)
  have hh_ne : h ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hh
    linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.range n) => norm_nonneg (F.coeff k)]
  set R : ℝ := 1 + ∑ k ∈ Finset.range n, ‖F.coeff k‖
  have hR_ge1 : 1 ≤ R := by
    dsimp [R]; linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.range n) => norm_nonneg (F.coeff k)]
  have hE_lt : ∀ z : ℂ, R < ‖z‖ →
      ‖(F.eval z - z ^ n) / z ^ n‖ < 1 := by
    intro z hz
    have hz1 : 1 < ‖z‖ := lt_of_le_of_lt hR_ge1 hz
    have hdiff : F.eval z - z ^ n = ∑ k ∈ Finset.range n, F.coeff k * z ^ k := by
      rw [Polynomial.eval_eq_sum_range' (show F.natDegree < n + 1 by omega),
        Finset.sum_range_succ, ← hd, hm.coeff_natDegree, one_mul, hd, add_sub_cancel_right]
    rw [hdiff, norm_div, norm_pow, div_lt_one (pow_pos (by linarith) n)]
    calc ‖∑ k ∈ Finset.range n, F.coeff k * z ^ k‖
        ≤ ∑ k ∈ Finset.range n, ‖F.coeff k * z ^ k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range n, ‖F.coeff k‖ * ‖z‖ ^ (n - 1) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [norm_mul, norm_pow]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hz1.le (Nat.le_sub_one_of_lt (Finset.mem_range.mp hk)))
            (norm_nonneg _)
      _ = (∑ k ∈ Finset.range n, ‖F.coeff k‖) * ‖z‖ ^ (n - 1) := by rw [← Finset.sum_mul]
      _ < R * ‖z‖ ^ (n - 1) :=
          mul_lt_mul_of_pos_right (by dsimp [R]; linarith) (pow_pos (by linarith) _)
      _ < ‖z‖ * ‖z‖ ^ (n - 1) := mul_lt_mul_of_pos_right hz (pow_pos (by linarith) _)
      _ = ‖z‖ ^ n := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
  let f : ℝ → ℝ := fun t =>
    (F.eval (Complex.exp ((θ : ℂ) * Complex.I) * (((h * t : ℝ) : ℂ) + (h : ℂ) * Complex.I))).im
  have hf_cont : Continuous f := by
    dsimp [f]
    exact Complex.continuous_im.comp (F.continuous.comp (by fun_prop))
  let m : ℤ := ⌊(n : ℝ) * θ / Real.pi⌋
  have hm_lt : (m : ℝ) * Real.pi < (n : ℝ) * θ := by
    have hle : (m : ℝ) * Real.pi ≤ (n : ℝ) * θ := by
      have := Int.floor_le ((n : ℝ) * θ / Real.pi)
      rwa [le_div_iff₀ Real.pi_pos] at this
    refine lt_of_le_of_ne hle fun heq => hsin ?_
    rw [← heq, Real.sin_int_mul_pi]
  have hm_gt : (n : ℝ) * θ < ((m : ℝ) + 1) * Real.pi := by
    have := Int.lt_floor_add_one ((n : ℝ) * θ / Real.pi)
    rwa [div_lt_iff₀ Real.pi_pos] at this
  let φ : ℕ → ℝ := fun j => (((m : ℝ) + (j : ℝ) + 1 / 2) * Real.pi - (n : ℝ) * θ) / (n : ℝ)
  have hφ_mem : ∀ j, 1 ≤ j → j ≤ n - 1 → φ j ∈ Ioo (0 : ℝ) Real.pi := by
    intro j hj1 hj2
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    constructor
    · dsimp [φ]
      apply div_pos _ hn_pos
      have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
      nlinarith [Real.pi_pos]
    · dsimp [φ]
      rw [div_lt_iff₀ hn_pos]
      have hj2' : (j : ℝ) ≤ (n : ℝ) - 1 := by
        have : (j : ℝ) + 1 ≤ n := by exact_mod_cast (show j + 1 ≤ n by omega)
        linarith
      nlinarith [Real.pi_pos]
  let tpt : ℕ → ℝ := fun j => Real.cos (φ j) / Real.sin (φ j)
  have htpt_anti : ∀ j₁ j₂, 1 ≤ j₁ → j₁ < j₂ → j₂ ≤ n - 1 → tpt j₂ < tpt j₁ := by
    intro j₁ j₂ hj1 hlt hj2
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hφ1 := hφ_mem j₁ hj1 (by omega)
    have hφ2 := hφ_mem j₂ (by omega) hj2
    have hφ_lt : φ j₁ < φ j₂ := by
      dsimp [φ]
      apply div_lt_div_of_pos_right _ hn_pos
      have : (j₁ : ℝ) < j₂ := by exact_mod_cast hlt
      nlinarith [Real.pi_pos]
    have hs1 : 0 < Real.sin (φ j₁) := Real.sin_pos_of_pos_of_lt_pi hφ1.1 hφ1.2
    have hs2 : 0 < Real.sin (φ j₂) := Real.sin_pos_of_pos_of_lt_pi hφ2.1 hφ2.2
    dsimp [tpt]
    rw [div_lt_div_iff₀ hs2 hs1]
    have hsin_sub : Real.sin (φ j₂ - φ j₁) =
        Real.sin (φ j₂) * Real.cos (φ j₁) - Real.cos (φ j₂) * Real.sin (φ j₁) :=
      Real.sin_sub _ _
    have hpos : 0 < Real.sin (φ j₂ - φ j₁) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hφ1.1, hφ2.2])
    linarith
  have hsign_int : ∀ j, 1 ≤ j → j ≤ n - 1 →
      0 < (h ^ n * (-1 : ℝ) ^ (m + (j : ℤ))) * f (tpt j) := by
    intro j hj1 hj2
    have hφ := hφ_mem j hj1 hj2
    have hs_pos : 0 < Real.sin (φ j) := Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2
    set z : ℂ := Complex.exp ((θ : ℂ) * Complex.I) * (((h * tpt j : ℝ) : ℂ) + (h : ℂ) * Complex.I)
    have hz_eq : z = ((h / Real.sin (φ j) : ℝ) : ℂ) * Complex.exp (((θ + φ j : ℝ) : ℂ) * Complex.I) := by
      dsimp [z, tpt]
      rw [Complex.ofReal_div, Complex.ofReal_add, add_mul, Complex.exp_add]
      simp only [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      have hs_ne : Complex.sin (φ j : ℂ) ≠ 0 := by
        rw [← Complex.ofReal_sin]; exact Complex.ofReal_ne_zero.mpr hs_pos.ne'
      push_cast
      field_simp [hs_ne]
    have hz_norm : R < ‖z‖ := by
      rw [hz_eq, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
        Real.norm_eq_abs, abs_div, abs_of_pos hs_pos]
      have h1 : |h| ≤ |h| / Real.sin (φ j) :=
        le_div_iff₀ hs_pos |>.mpr (mul_le_of_le_one_right (abs_nonneg h) (Real.sin_le_one _))
      linarith
    have hz_ne : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hz_norm; linarith
    have hzn : z ^ n = (((h / Real.sin (φ j)) ^ n * (-1 : ℝ) ^ (m + (j : ℤ)) : ℝ) : ℂ) * Complex.I := by
      rw [hz_eq, mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul]
      have hang : (n : ℂ) * (((θ + φ j : ℝ) : ℂ) * Complex.I) =
          ((((m : ℝ) + (j : ℝ)) * Real.pi + Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have h1 : (n : ℝ) * (θ + φ j) = ((m : ℝ) + (j : ℝ)) * Real.pi + Real.pi / 2 := by
          dsimp [φ]; field_simp [hn_ne]; ring
        have h2 : (n : ℂ) * (((θ + φ j : ℝ) : ℂ) * Complex.I) =
            (((n : ℝ) * (θ + φ j) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [h2, h1]
      rw [hang, Complex.ofReal_add, add_mul, Complex.exp_add,
        show (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = (Real.pi / 2 : ℂ) * Complex.I by push_cast; rfl,
        Complex.exp_pi_div_two_mul_I]
      have hpi : Complex.exp (((((m : ℝ) + (j : ℝ)) * Real.pi : ℝ) : ℂ) * Complex.I) =
          (((-1 : ℝ) ^ (m + (j : ℤ)) : ℝ) : ℂ) := by
        have hcast : ((((m : ℝ) + (j : ℝ)) * Real.pi : ℝ) : ℂ) * Complex.I =
            ((((m + (j : ℤ) : ℤ) : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [hcast, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_int_mul_pi, Real.sin_int_mul_pi]
        simp
      rw [hpi]; push_cast; ring
    have hf_eq : f (tpt j) =
        ((h / Real.sin (φ j)) ^ n * (-1 : ℝ) ^ (m + (j : ℤ))) *
          (1 + ((F.eval z - z ^ n) / z ^ n).re) := by
      set E : ℂ := (F.eval z - z ^ n) / z ^ n
      have hFz : F.eval z = z ^ n * (1 + E) := by
        dsimp [E]; field_simp [pow_ne_zero n hz_ne]; ring
      change (F.eval z).im = _
      rw [hFz, hzn, mul_assoc, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, Complex.I_mul_im]
      simp
    rw [hf_eq]
    have hE_re : 0 < 1 + ((F.eval z - z ^ n) / z ^ n).re := by
      have h1 : |((F.eval z - z ^ n) / z ^ n).re| ≤ ‖(F.eval z - z ^ n) / z ^ n‖ :=
        Complex.abs_re_le_norm _
      have h2 := hE_lt z hz_norm
      linarith [(abs_lt.mp (h1.trans_lt h2)).1]
    have hsq1 : 0 < (h ^ n) ^ 2 := sq_pos_of_ne_zero (pow_ne_zero n hh_ne)
    have hsq2 : ((-1 : ℝ) ^ (m + (j : ℤ))) ^ 2 = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]; norm_num
    have hden : 0 < (Real.sin (φ j)) ^ n := pow_pos hs_pos n
    have hprod : (h ^ n * (-1 : ℝ) ^ (m + (j : ℤ))) *
        ((h / Real.sin (φ j)) ^ n * (-1 : ℝ) ^ (m + (j : ℤ)) *
          (1 + ((F.eval z - z ^ n) / z ^ n).re)) =
        ((h ^ n) ^ 2 / (Real.sin (φ j)) ^ n) *
          (((-1 : ℝ) ^ (m + (j : ℤ))) ^ 2 * (1 + ((F.eval z - z ^ n) / z ^ n).re)) := by
      rw [div_pow]; ring
    rw [hprod, hsq2, one_mul]
    positivity
  have hsin_sign : 0 < (-1 : ℝ) ^ m * Real.sin ((n : ℝ) * θ) := by
    have hshift : Real.sin ((n : ℝ) * θ) = (-1 : ℝ) ^ m * Real.sin ((n : ℝ) * θ - (m : ℝ) * Real.pi) := by
      have : (n : ℝ) * θ = ((n : ℝ) * θ - (m : ℝ) * Real.pi) + (m : ℝ) * Real.pi := by ring
      conv_lhs => rw [this]
      rw [Real.sin_add_int_mul_pi]
    rw [hshift, ← mul_assoc, ← sq]
    have hsq : ((-1 : ℝ) ^ m) ^ 2 = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]; norm_num
    rw [hsq, one_mul]
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hf_poly : ∀ t : ℝ, f t = (slicePoly F θ h).eval (h * t) := by
    intro t; dsimp [f]; rw [eval_slicePoly]
  have hlead_tend : Tendsto (fun t : ℝ => f t / (h ^ n * t ^ n)) atTop
      (nhds (Real.sin ((n : ℝ) * θ))) := by
    obtain ⟨hdeg, hlc⟩ := slicePoly_natDegree_eq hm hd hsin h
    have hev : ∀ᶠ t : ℝ in atTop, f t / (h ^ n * t ^ n) =
        ∑ k ∈ Finset.range (n + 1), (slicePoly F θ h).coeff k * (h * t) ^ k / (h * t) ^ n := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
      rw [hf_poly, Polynomial.eval_eq_sum_range' (show (slicePoly F θ h).natDegree < n + 1 by omega),
        mul_pow, Finset.sum_div]
    rw [tendsto_congr' hev]
    simp_rw [Finset.sum_range_succ]
    have hsum_zero : Tendsto (fun t : ℝ =>
        ∑ k ∈ Finset.range n, (slicePoly F θ h).coeff k * (h * t) ^ k / (h * t) ^ n)
        atTop (nhds 0) := by
      have : (0 : ℝ) = ∑ _k ∈ Finset.range n, (0 : ℝ) := by simp
      rw [this]
      refine tendsto_finset_sum _ fun k hk => ?_
      have hkn : k < n := Finset.mem_range.mp hk
      have hev_k : ∀ᶠ t : ℝ in atTop,
          (slicePoly F θ h).coeff k * (h * t) ^ k / (h * t) ^ n =
            ((slicePoly F θ h).coeff k / h ^ (n - k)) * (t ^ (n - k))⁻¹ := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        have hpow : (h * t) ^ n = (h * t) ^ k * (h * t) ^ (n - k) := by
          rw [← pow_add, Nat.add_sub_of_le hkn.le]
        rw [hpow, mul_pow, mul_pow]; field_simp [hh_ne, ht.ne']
      rw [tendsto_congr' hev_k]
      have hinv : Tendsto (fun t : ℝ => (t ^ (n - k))⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by omega : n - k ≠ 0))
      simpa using hinv.const_mul ((slicePoly F θ h).coeff k / h ^ (n - k))
    have htop_tend : Tendsto (fun t : ℝ =>
        (slicePoly F θ h).coeff n * (h * t) ^ n / (h * t) ^ n) atTop
        (nhds (Real.sin ((n : ℝ) * θ))) := by
      have hcn : (slicePoly F θ h).coeff n = Real.sin ((n : ℝ) * θ) :=
        (slicePoly_coeff_top hm hd θ h).1
      have hev_n : ∀ᶠ t : ℝ in atTop,
          (slicePoly F θ h).coeff n * (h * t) ^ n / (h * t) ^ n = Real.sin ((n : ℝ) * θ) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        rw [mul_div_cancel_right₀ _ (pow_ne_zero n (mul_ne_zero hh_ne ht.ne')), hcn]
      exact tendsto_const_nhds.congr' (hev_n.mono fun _ h => h.symm)
    simpa using hsum_zero.add htop_tend
  have hlead_tend_bot : Tendsto (fun t : ℝ => f (-t) / (h ^ n * (-1 : ℝ) ^ n * t ^ n)) atTop
      (nhds (Real.sin ((n : ℝ) * θ))) := by
    obtain ⟨hdeg, hlc⟩ := slicePoly_natDegree_eq hm hd hsin h
    have hev : ∀ᶠ t : ℝ in atTop, f (-t) / (h ^ n * (-1 : ℝ) ^ n * t ^ n) =
        ∑ k ∈ Finset.range (n + 1), (slicePoly F θ h).coeff k * (h * (-t)) ^ k / (h * (-t)) ^ n := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
      rw [hf_poly, Polynomial.eval_eq_sum_range' (show (slicePoly F θ h).natDegree < n + 1 by omega),
        Finset.sum_div]
      congr 1; ext k; congr 1
      have : h * (-t) = h * ((-1 : ℝ) * t) := by ring
      rw [this, mul_pow, mul_pow]; ring
    rw [tendsto_congr' hev]
    simp_rw [Finset.sum_range_succ]
    have hsum_zero : Tendsto (fun t : ℝ =>
        ∑ k ∈ Finset.range n, (slicePoly F θ h).coeff k * (h * (-t)) ^ k / (h * (-t)) ^ n)
        atTop (nhds 0) := by
      have : (0 : ℝ) = ∑ _k ∈ Finset.range n, (0 : ℝ) := by simp
      rw [this]
      refine tendsto_finset_sum _ fun k hk => ?_
      have hkn : k < n := Finset.mem_range.mp hk
      have hev_k : ∀ᶠ t : ℝ in atTop,
          (slicePoly F θ h).coeff k * (h * (-t)) ^ k / (h * (-t)) ^ n =
            ((slicePoly F θ h).coeff k / ((-h) ^ (n - k))) * (t ^ (n - k))⁻¹ := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        have hpow : (h * (-t)) ^ n = (h * (-t)) ^ k * (h * (-t)) ^ (n - k) := by
          rw [← pow_add, Nat.add_sub_of_le hkn.le]
        rw [hpow, show h * (-t) = (-h) * t by ring, mul_pow, mul_pow]
        field_simp [neg_ne_zero.mpr hh_ne, ht.ne']
      rw [tendsto_congr' hev_k]
      have hinv : Tendsto (fun t : ℝ => (t ^ (n - k))⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by omega : n - k ≠ 0))
      simpa using hinv.const_mul ((slicePoly F θ h).coeff k / ((-h) ^ (n - k)))
    have htop_tend : Tendsto (fun t : ℝ =>
        (slicePoly F θ h).coeff n * (h * (-t)) ^ n / (h * (-t)) ^ n) atTop
        (nhds (Real.sin ((n : ℝ) * θ))) := by
      have hcn : (slicePoly F θ h).coeff n = Real.sin ((n : ℝ) * θ) :=
        (slicePoly_coeff_top hm hd θ h).1
      have hev_n : ∀ᶠ t : ℝ in atTop,
          (slicePoly F θ h).coeff n * (h * (-t)) ^ n / (h * (-t)) ^ n = Real.sin ((n : ℝ) * θ) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        rw [mul_div_cancel_right₀ _ (pow_ne_zero n (mul_ne_zero hh_ne (neg_ne_zero.mpr ht.ne'))), hcn]
      exact tendsto_const_nhds.congr' (hev_n.mono fun _ h => h.symm)
    simpa using hsum_zero.add htop_tend
  have hex_hi : ∃ t_hi : ℝ, (∀ j, 1 ≤ j → j ≤ n - 1 → tpt j < t_hi) ∧
      0 < (h ^ n * (-1 : ℝ) ^ m) * f t_hi := by
    have h1 : ∀ᶠ t : ℝ in atTop, 0 < (-1 : ℝ) ^ m * (f t / (h ^ n * t ^ n)) :=
      (hlead_tend.const_mul ((-1 : ℝ) ^ m)).eventually (lt_mem_nhds hsin_sign)
    have h2 : ∀ᶠ t : ℝ in atTop, max (tpt 1 + 1) 1 < t := eventually_gt_atTop _
    obtain ⟨t, ht1, ht2⟩ := (h1.and h2).exists
    have ht_pos : 0 < t := lt_trans zero_lt_one (lt_of_le_of_lt (le_max_right _ _) ht2)
    refine ⟨t, ?_, ?_⟩
    · intro j hj1 hj2
      have hle : tpt j ≤ tpt 1 := by
        rcases eq_or_lt_of_le hj1 with rfl | hlt
        · exact le_rfl
        · exact (htpt_anti 1 j le_rfl hlt hj2).le
      linarith [le_max_left (tpt 1 + 1) 1]
    · have hmul : (h ^ n * (-1 : ℝ) ^ m) * f t =
          (h ^ n) ^ 2 * t ^ n * ((-1 : ℝ) ^ m * (f t / (h ^ n * t ^ n))) := by
        field_simp [pow_ne_zero n hh_ne, pow_ne_zero n ht_pos.ne']
      rw [hmul]
      exact mul_pos (mul_pos (sq_pos_of_ne_zero (pow_ne_zero n hh_ne)) (pow_pos ht_pos n)) ht1
  have hex_lo : ∃ t_lo : ℝ, (∀ j, 1 ≤ j → j ≤ n - 1 → t_lo < tpt j) ∧
      0 < (h ^ n * (-1 : ℝ) ^ (m + (n : ℤ))) * f t_lo := by
    have h1 : ∀ᶠ t : ℝ in atTop,
        0 < (-1 : ℝ) ^ m * (f (-t) / (h ^ n * (-1 : ℝ) ^ n * t ^ n)) :=
      (hlead_tend_bot.const_mul ((-1 : ℝ) ^ m)).eventually (lt_mem_nhds hsin_sign)
    have h2 : ∀ᶠ t : ℝ in atTop, max (-tpt (n - 1) + 1) 1 < t := eventually_gt_atTop _
    obtain ⟨t, ht1, ht2⟩ := (h1.and h2).exists
    have ht_pos : 0 < t := lt_trans zero_lt_one (lt_of_le_of_lt (le_max_right _ _) ht2)
    refine ⟨-t, ?_, ?_⟩
    · intro j hj1 hj2
      have hle : tpt (n - 1) ≤ tpt j := by
        rcases eq_or_lt_of_le hj2 with rfl | hlt
        · exact le_rfl
        · exact (htpt_anti j (n - 1) hj1 hlt le_rfl).le
      linarith [le_max_left (-tpt (n - 1) + 1) 1]
    · have hzpow : (-1 : ℝ) ^ (m + (n : ℤ)) = (-1 : ℝ) ^ m * (-1 : ℝ) ^ n := by
        rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_natCast]
      have hsq : ((-1 : ℝ) ^ n) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have hmul : (h ^ n * (-1 : ℝ) ^ (m + (n : ℤ))) * f (-t) =
          (h ^ n) ^ 2 * ((-1 : ℝ) ^ n) ^ 2 * t ^ n *
            ((-1 : ℝ) ^ m * (f (-t) / (h ^ n * (-1 : ℝ) ^ n * t ^ n))) := by
        rw [hzpow]; field_simp [pow_ne_zero n hh_ne, pow_ne_zero n ht_pos.ne',
          pow_ne_zero n (by norm_num : (-1 : ℝ) ≠ 0)]
      rw [hmul, hsq, mul_one]
      exact mul_pos (mul_pos (sq_pos_of_ne_zero (pow_ne_zero n hh_ne)) (pow_pos ht_pos n)) ht1
  obtain ⟨t_hi, ht_hi_gt, ht_hi_sgn⟩ := hex_hi
  obtain ⟨t_lo, ht_lo_lt, ht_lo_sgn⟩ := hex_lo
  let u : Fin (n + 1) → ℝ := fun k =>
    if (k : ℕ) = 0 then t_hi
    else if (k : ℕ) = n then t_lo
    else tpt k
  have hu_strict : ∀ k : Fin n, u ⟨(k : ℕ) + 1, by omega⟩ < u ⟨(k : ℕ), by omega⟩ := by
    intro k
    have hk := k.isLt
    dsimp only [u]
    by_cases hk0 : (k : ℕ) = 0
    · have h1 : ¬ ((k : ℕ) + 1 = 0) := by omega
      have h2 : ¬ ((k : ℕ) + 1 = n) := by omega
      rw [if_pos hk0, if_neg h1, if_neg h2, hk0, Nat.zero_add]
      exact ht_hi_gt 1 le_rfl (by omega)
    · have h1 : ¬ ((k : ℕ) + 1 = 0) := by omega
      have h3 : ¬ ((k : ℕ) = n) := by omega
      rw [if_neg hk0, if_neg h3, if_neg h1]
      by_cases hkn : (k : ℕ) + 1 = n
      · rw [if_pos hkn]
        exact ht_lo_lt k (by omega) (by omega)
      · rw [if_neg hkn]
        exact htpt_anti k ((k : ℕ) + 1) (by omega) (Nat.lt_succ_self _) (by omega)
  have hu_sgn : ∀ k : Fin (n + 1), 0 < (h ^ n * (-1 : ℝ) ^ (m + ((k : ℕ) : ℤ))) * f (u k) := by
    intro k
    dsimp [u]
    by_cases hk0 : (k : ℕ) = 0
    · simp only [hk0, ↓reduceIte, CharP.cast_eq_zero, add_zero]; exact ht_hi_sgn
    · rw [if_neg hk0]
      by_cases hkn : (k : ℕ) = n
      · simp only [hkn, ↓reduceIte]; exact ht_lo_sgn
      · rw [if_neg hkn]; exact hsign_int k (by omega) (by omega)
  have hex_root : ∀ k : Fin n,
      ∃ t ∈ Ioo (u ⟨(k : ℕ) + 1, by omega⟩) (u ⟨(k : ℕ), by omega⟩), f t = 0 := by
    intro k
    have hlt := hu_strict k
    have hs1 := hu_sgn ⟨(k : ℕ), by omega⟩
    have hs2 := hu_sgn ⟨(k : ℕ) + 1, by omega⟩
    have hprod_neg : f (u ⟨(k : ℕ) + 1, by omega⟩) * f (u ⟨(k : ℕ), by omega⟩) < 0 := by
      have h1 : (-1 : ℝ) ^ (m + (((k : ℕ) + 1 : ℕ) : ℤ)) =
          -((-1 : ℝ) ^ (m + ((k : ℕ) : ℤ))) := by
        push_cast; rw [← add_assoc, zpow_add_one₀ (by norm_num : (-1 : ℝ) ≠ 0)]; ring
      rw [h1] at hs2
      have hmul := mul_pos hs1 hs2
      have hsq1 : 0 < (h ^ n) ^ 2 := sq_pos_of_ne_zero (pow_ne_zero n hh_ne)
      have hsq2 : ((-1 : ℝ) ^ (m + ((k : ℕ) : ℤ))) ^ 2 = 1 := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]; norm_num
      have heq : (h ^ n * (-1 : ℝ) ^ (m + ((k : ℕ) : ℤ))) * f (u ⟨(k : ℕ), by omega⟩) *
          (h ^ n * -((-1 : ℝ) ^ (m + ((k : ℕ) : ℤ))) * f (u ⟨(k : ℕ) + 1, by omega⟩)) =
          -((h ^ n) ^ 2 * ((-1 : ℝ) ^ (m + ((k : ℕ) : ℤ))) ^ 2 *
            (f (u ⟨(k : ℕ) + 1, by omega⟩) * f (u ⟨(k : ℕ), by omega⟩))) := by ring
      rw [heq, hsq2, mul_one] at hmul
      nlinarith
    have hne0 : f (u ⟨(k : ℕ) + 1, by omega⟩) ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at hprod_neg; exact lt_irrefl 0 hprod_neg
    rcases lt_or_gt_of_ne hne0 with hneg | hpos
    · have hpos2 : 0 < f (u ⟨(k : ℕ), by omega⟩) := by nlinarith
      exact intermediate_value_Ioo hlt.le hf_cont.continuousOn ⟨hneg, hpos2⟩
    · have hneg2 : f (u ⟨(k : ℕ), by omega⟩) < 0 := by nlinarith
      exact intermediate_value_Ioo' hlt.le hf_cont.continuousOn ⟨hneg2, hpos⟩
  choose rseq hr_mem hr_zero using hex_root
  have hinj : Function.Injective (fun k : Fin n => h * rseq k) := by
    intro k₁ k₂ heq
    have hr_eq : rseq k₁ = rseq k₂ := mul_left_cancel₀ hh_ne heq
    by_contra hne
    have hu_anti : ∀ a b : Fin (n + 1), (a : ℕ) ≤ (b : ℕ) → u b ≤ u a := by
      intro a b hab
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
      induction d generalizing b with
      | zero =>
        have : a = b := Fin.ext (by omega)
        subst this; exact le_rfl
      | succ d ih =>
        have hstep := (hu_strict ⟨(a : ℕ) + d, by omega⟩).le
        have hprev := ih ⟨(a : ℕ) + d, by omega⟩ (by dsimp only; omega) rfl
        have hb : b = ⟨(a : ℕ) + d + 1, by omega⟩ := Fin.ext (by omega)
        rw [hb]; exact le_trans hstep hprev
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have h1 := (hr_mem k₁).1; have h2 := (hr_mem k₂).2
      have h3 := hu_anti ⟨(k₁ : ℕ) + 1, by omega⟩ ⟨(k₂ : ℕ), by omega⟩ (by dsimp only; omega)
      linarith
    · have h1 := (hr_mem k₂).1; have h2 := (hr_mem k₁).2
      have h3 := hu_anti ⟨(k₂ : ℕ) + 1, by omega⟩ ⟨(k₁ : ℕ), by omega⟩ (by dsimp only; omega)
      linarith
  have hsub : Set.range (fun k : Fin n => h * rseq k) ⊆
      {x : ℝ | (F.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0} := by
    rintro x ⟨k, rfl⟩; exact hr_zero k
  have hfin : {x : ℝ | (F.eval (Complex.exp ((θ : ℂ) * Complex.I) *
      ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}.Finite := by
    obtain ⟨_, hlc⟩ := slicePoly_natDegree_eq hm hd hsin h
    have hne : slicePoly F θ h ≠ 0 := by
      intro h0; rw [h0, leadingCoeff_zero] at hlc; exact hsin hlc.symm
    have hset : {x : ℝ | (F.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0} = (slicePoly F θ h).roots.toFinset := by
      ext x; simp [← eval_slicePoly, Multiset.mem_toFinset, mem_roots hne]
    rw [hset]; exact Finset.finite_toSet _
  calc n = Fintype.card (Fin n) := (Fintype.card_fin n).symm
    _ = (Set.range (fun k : Fin n => h * rseq k)).ncard := by
        rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card]
    _ ≤ _ := Set.ncard_le_ncard hsub hfin

private lemma isClosed_exists_zero_Icc {X : Type*} [TopologicalSpace X]
    {f : X → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) (a b : ℝ) :
    IsClosed {p : X | ∃ x ∈ Icc a b, f p x = 0} := by
  haveI : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hclosed : IsClosed {q : X × Icc a b | f q.1 q.2.1 = 0} :=
    isClosed_eq (hf.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
      continuous_const
  have hmap : IsClosed (Prod.fst '' {q : X × Icc a b | f q.1 q.2.1 = 0}) :=
    isClosedMap_fst_of_compactSpace _ hclosed
  convert hmap using 1
  ext p
  simp only [mem_setOf_eq, mem_image, Prod.exists, Subtype.exists]
  exact ⟨fun ⟨x, hx, hfx⟩ => ⟨p, x, hx, hfx, rfl⟩,
    fun ⟨_, x, hx, hfx, rfl⟩ => ⟨x, hx, hfx⟩⟩

private lemma measurable_deficit_on {n : ℕ} (F : ℂ[X]) (hm : F.Monic) (hd : F.natDegree = n) :
    Measurable (fun p : ℝ × ℝ =>
      if Real.sin ((n : ℝ) * p.1) = 0 then (0 : ℝ)
      else ((n : ℝ) - (({x : ℝ | (F.eval (Complex.exp ((p.1 : ℂ) * Complex.I) *
        ((x : ℂ) + (p.2 : ℂ) * Complex.I))).im = 0}).ncard : ℝ))) := by
  let f : (ℝ × ℝ) → ℝ → ℝ := fun p x =>
    (F.eval (Complex.exp ((p.1 : ℂ) * Complex.I) * ((x : ℂ) + (p.2 : ℂ) * Complex.I))).im
  have hf_cont : Continuous (Function.uncurry f) :=
    Complex.continuous_im.comp (F.continuous.comp (by fun_prop))
  let U : Set (ℝ × ℝ) := {p : ℝ × ℝ | Real.sin ((n : ℝ) * p.1) ≠ 0}
  have hU0_meas : MeasurableSet {p : ℝ × ℝ | Real.sin ((n : ℝ) * p.1) = 0} :=
    (isClosed_eq (Real.continuous_sin.comp (continuous_const.mul continuous_fst))
      continuous_const).measurableSet
  have hU_meas : MeasurableSet U := hU0_meas.compl
  let N : ℝ × ℝ → ℕ := fun p =>
    if Real.sin ((n : ℝ) * p.1) = 0 then 0
    else ({x : ℝ | f p x = 0}).ncard
  have hN_meas : Measurable N := by
    suffices hge : ∀ m : ℕ, MeasurableSet {p : ℝ × ℝ | m ≤ N p} by
      intro s _
      rw [show N ⁻¹' s = ⋃ k ∈ s, N ⁻¹' {k} by ext p; simp]
      refine MeasurableSet.biUnion (Set.to_countable s) fun k _ => ?_
      have heq : N ⁻¹' {k} = {p | k ≤ N p} \ {p | k + 1 ≤ N p} := by
        ext p; simp only [mem_preimage, mem_singleton_iff, mem_diff, mem_setOf_eq]; omega
      rw [heq]; exact (hge k).diff (hge (k + 1))
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp
    · let Valid := {q : Fin m → ℚ × ℚ |
        (∀ i, (q i).1 < (q i).2) ∧ (∀ i j : Fin m, i < j → (q i).2 < (q j).1)}
      have hset : {p : ℝ × ℝ | m ≤ N p} =
          U ∩ ⋃ q : Valid, ⋂ i : Fin m, {p : ℝ × ℝ | ∃ x ∈ Icc ((q.1 i).1 : ℝ) ((q.1 i).2 : ℝ),
            f p x = 0} := by
        ext p
        simp only [mem_setOf_eq, mem_inter_iff, mem_iUnion, mem_iInter]
        constructor
        · intro hmp
          have hpU : p ∈ U := by
            intro h0; dsimp [N] at hmp; rw [if_pos h0] at hmp; omega
          refine ⟨hpU, ?_⟩
          dsimp [N] at hmp; rw [if_neg hpU] at hmp
          have hfin : {x : ℝ | f p x = 0}.Finite := by
            obtain ⟨_, hlc⟩ := slicePoly_natDegree_eq hm hd hpU p.2
            have hne : slicePoly F p.1 p.2 ≠ 0 := by
              intro h0; rw [h0, leadingCoeff_zero] at hlc; exact hpU hlc.symm
            have hs : {x : ℝ | f p x = 0} = (slicePoly F p.1 p.2).roots.toFinset := by
              ext x; simp [f, ← eval_slicePoly, Multiset.mem_toFinset, mem_roots hne]
            rw [hs]; exact Finset.finite_toSet _
          have hcard : m ≤ hfin.toFinset.card := by
            rwa [Set.ncard_eq_toFinset_card _ hfin] at hmp
          let e := hfin.toFinset.orderEmbOfFin rfl
          let x : Fin m → ℝ := fun i => e ⟨i.1, lt_of_lt_of_le i.2 hcard⟩
          have hx_strict : StrictMono x := fun i j hij => e.strictMono (by exact hij)
          have hx_zero : ∀ i, f p (x i) = 0 := fun i =>
            (hfin.mem_toFinset.mp (Finset.orderEmbOfFin_mem _ rfl _))
          let L : Fin m → ℝ := fun i =>
            if hi : 0 < (i : ℕ) then (x ⟨(i : ℕ) - 1, by omega⟩ + x i) / 2
            else x i - 1
          let R : Fin m → ℝ := fun i =>
            if hi : (i : ℕ) + 1 < m then (x i + x ⟨(i : ℕ) + 1, hi⟩) / 2
            else x i + 1
          have hLx : ∀ i, L i < x i := by
            intro i; dsimp [L]
            by_cases hi : 0 < (i : ℕ)
            · rw [dif_pos hi]
              have hlt : x ⟨(i : ℕ) - 1, by omega⟩ < x i :=
                hx_strict (by change (⟨(i : ℕ) - 1, _⟩ : Fin m).val < i.val; dsimp only; omega)
              linarith
            · rw [dif_neg hi]; linarith
          have hxR : ∀ i, x i < R i := by
            intro i; dsimp [R]
            by_cases hi : (i : ℕ) + 1 < m
            · rw [dif_pos hi]
              have hlt : x i < x ⟨(i : ℕ) + 1, hi⟩ :=
                hx_strict (by change i.val < (⟨(i : ℕ) + 1, hi⟩ : Fin m).val; dsimp only; omega)
              linarith
            · rw [dif_neg hi]; linarith
          have hRL : ∀ i j : Fin m, i < j → R i ≤ L j := by
            intro i j hij
            have hij' : (i : ℕ) < (j : ℕ) := hij
            have hi : (i : ℕ) + 1 < m := lt_of_le_of_lt hij' j.isLt
            have hj : 0 < (j : ℕ) := lt_of_le_of_lt (Nat.zero_le _) hij'
            dsimp [R, L]; rw [dif_pos hi, dif_pos hj]
            have h1 : x i ≤ x ⟨(j : ℕ) - 1, by omega⟩ :=
              hx_strict.monotone (by change (i : ℕ) ≤ (j : ℕ) - 1; omega)
            have h2 : x ⟨(i : ℕ) + 1, hi⟩ ≤ x j :=
              hx_strict.monotone (by change (i : ℕ) + 1 ≤ (j : ℕ); omega)
            linarith
          have hex_q : ∀ i : Fin m, ∃ ab : ℚ × ℚ,
              L i < (ab.1 : ℝ) ∧ (ab.1 : ℝ) < x i ∧ x i < (ab.2 : ℝ) ∧ (ab.2 : ℝ) < R i := by
            intro i
            obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (hLx i)
            obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (hxR i)
            exact ⟨(a, b), ha1, ha2, hb1, hb2⟩
          choose q hq using hex_q
          have hq_valid : q ∈ Valid := by
            refine ⟨fun i => ?_, fun i j hij => ?_⟩
            · exact_mod_cast lt_trans (hq i).2.1 (hq i).2.2.1
            · exact_mod_cast lt_of_lt_of_le (hq i).2.2.2 (le_trans (hRL i j hij) (hq j).1.le)
          exact ⟨⟨q, hq_valid⟩, fun i => ⟨x i, ⟨(hq i).2.1.le, (hq i).2.2.1.le⟩, hx_zero i⟩⟩
        · rintro ⟨hpU, ⟨q, hq_valid⟩, hq_ex⟩
          dsimp [N]; rw [if_neg hpU]
          choose x hx_mem hx_zero using hq_ex
          have hinj : Function.Injective x := by
            intro i j hij
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hlt
            · have h1 := (hx_mem i).2; have h2 := (hx_mem j).1
              have h3 : ((q i).2 : ℝ) < ((q j).1 : ℝ) := by exact_mod_cast hq_valid.2 i j hlt
              linarith
            · have h1 := (hx_mem j).2; have h2 := (hx_mem i).1
              have h3 : ((q j).2 : ℝ) < ((q i).1 : ℝ) := by exact_mod_cast hq_valid.2 j i hlt
              linarith
          have hfin : {x : ℝ | f p x = 0}.Finite := by
            obtain ⟨_, hlc⟩ := slicePoly_natDegree_eq hm hd hpU p.2
            have hne : slicePoly F p.1 p.2 ≠ 0 := by
              intro h0; rw [h0, leadingCoeff_zero] at hlc; exact hpU hlc.symm
            have hs : {x : ℝ | f p x = 0} = (slicePoly F p.1 p.2).roots.toFinset := by
              ext x; simp [f, ← eval_slicePoly, Multiset.mem_toFinset, mem_roots hne]
            rw [hs]; exact Finset.finite_toSet _
          calc m = Fintype.card (Fin m) := (Fintype.card_fin m).symm
            _ = (Set.range x).ncard := by
                rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card]
            _ ≤ _ := Set.ncard_le_ncard (by rintro _ ⟨i, rfl⟩; exact hx_zero i) hfin
      rw [hset]
      exact hU_meas.inter (MeasurableSet.iUnion fun q => MeasurableSet.iInter fun i =>
        (isClosed_exists_zero_Icc hf_cont _ _).measurableSet)
  have hsub : Measurable (fun p : ℝ × ℝ =>
      if Real.sin ((n : ℝ) * p.1) = 0 then (0 : ℝ) else (n : ℝ) - (N p : ℝ)) :=
    Measurable.ite hU0_meas measurable_const
      (measurable_const.sub (measurable_from_top.comp hN_meas))
  have heq_fn : (fun p : ℝ × ℝ =>
      if Real.sin ((n : ℝ) * p.1) = 0 then (0 : ℝ) else (n : ℝ) - (N p : ℝ)) =
      (fun p : ℝ × ℝ =>
        if Real.sin ((n : ℝ) * p.1) = 0 then (0 : ℝ)
        else ((n : ℝ) - (({x : ℝ | (F.eval (Complex.exp ((p.1 : ℂ) * Complex.I) *
          ((x : ℂ) + (p.2 : ℂ) * Complex.I))).im = 0}).ncard : ℝ))) := by
    ext p
    by_cases h0 : Real.sin ((n : ℝ) * p.1) = 0
    · simp [h0]
    · simp [h0, N, f]
  rwa [← heq_fn]

/- ### Section 6: Real-rootedness Vieta identity and existence of a non-splitting slice -/

private lemma prod_linear_sum_sq (s : Multiset ℝ) (hs : 2 ≤ s.card) :
    let P : ℝ[X] := (s.map (fun r => X - C r)).prod
    (P.coeff (s.card - 1)) ^ 2 - 2 * P.coeff (s.card - 2) = (s.map (fun r => r ^ 2)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp at hs
  | cons r t ih =>
    have hP_monic : ∀ u : Multiset ℝ, ((u.map (fun x => X - C x)).prod).Monic :=
      fun u => monic_multiset_prod_of_monic _ _ (fun x _ => monic_X_sub_C x)
    have hP_deg : ∀ u : Multiset ℝ, ((u.map (fun x => X - C x)).prod).natDegree = u.card := by
      intro u
      rw [natDegree_multiset_prod_of_monic _ (fun p hp => by
        obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp hp; exact monic_X_sub_C x)]
      simp [natDegree_X_sub_C]
    rcases lt_or_ge t.card 2 with ht1 | ht2
    · have ht_card : t.card = 1 := by simp only [Multiset.card_cons] at hs; omega
      obtain ⟨r', rfl⟩ := Multiset.card_eq_one.mp ht_card
      dsimp only
      simp only [Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
        Multiset.prod_singleton, Multiset.card_cons, Multiset.card_singleton,
        Multiset.sum_cons, Multiset.sum_singleton]
      have hmul : (X - C r) * (X - C r') = X ^ 2 - C (r + r') * X + C (r * r') := by
        simp only [map_add, map_mul]; ring
      rw [hmul]
      simp [coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
      ring
    · dsimp only
      set Pt : ℝ[X] := (t.map (fun x => X - C x)).prod
      have hcard : (r ::ₘ t).card = t.card + 1 := Multiset.card_cons r t
      have hprod : ((r ::ₘ t).map (fun x => X - C x)).prod = Pt * (X - C r) := by
        rw [Multiset.map_cons, Multiset.prod_cons, mul_comm]
      rw [hprod, hcard, Nat.add_sub_cancel, show t.card + 1 - 2 = t.card - 1 by omega]
      have hc1 : (Pt * (X - C r)).coeff t.card = Pt.coeff (t.card - 1) - r := by
        have hpos : 1 ≤ t.card := by omega
        have hEq : t.card = (t.card - 1) + 1 := (Nat.sub_add_cancel hpos).symm
        conv_lhs => rw [hEq, coeff_mul_X_sub_C]
        rw [← hEq, ← hP_deg t, ← leadingCoeff, (hP_monic t).leadingCoeff, one_mul]
      have hc2 : (Pt * (X - C r)).coeff (t.card - 1) =
          Pt.coeff (t.card - 2) - Pt.coeff (t.card - 1) * r := by
        have hEq : t.card - 1 = (t.card - 2) + 1 := by omega
        conv_lhs => rw [hEq, coeff_mul_X_sub_C]
        rw [← hEq]
      rw [hc1, hc2, Multiset.map_cons, Multiset.sum_cons]
      have hih := ih ht2
      dsimp only at hih
      linarith

private lemma splits_coeff_sum_sq_nonneg {n : ℕ} (hn : 2 ≤ n) {Q : ℝ[X]}
    (hdeg : Q.natDegree = n) (hsp : Q.Splits) :
    0 ≤ (Q.coeff (n - 1) / Q.leadingCoeff) ^ 2 - 2 * (Q.coeff (n - 2) / Q.leadingCoeff) := by
  have hQne : Q ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hdeg; omega
  have hlc_ne : Q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hQne
  have hcard : Q.roots.card = n := by rw [← hsp.natDegree_eq_card_roots, hdeg]
  have heq : Q = C Q.leadingCoeff * (Q.roots.map (fun r => X - C r)).prod :=
    hsp.eq_prod_roots
  have hsq := prod_linear_sum_sq Q.roots (by omega)
  dsimp only at hsq
  rw [hcard] at hsq
  have hc : ∀ k, Q.coeff k / Q.leadingCoeff =
      ((Q.roots.map (fun r => X - C r)).prod).coeff k := by
    intro k
    conv_lhs => arg 1; rw [heq, coeff_C_mul]
    exact mul_div_cancel_left₀ _ hlc_ne
  rw [hc (n - 1), hc (n - 2), hsq]
  exact Multiset.sum_nonneg fun x hx => by
    obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hx; exact sq_nonneg r

private lemma splits_eq_C_mul_X_pow_of_coeff_zero {n : ℕ} (hn : 2 ≤ n) {Q : ℝ[X]}
    (hdeg : Q.natDegree = n) (hsp : Q.Splits)
    (hc1 : Q.coeff (n - 1) = 0) (hc2 : Q.coeff (n - 2) = 0) :
    Q = C Q.leadingCoeff * X ^ n := by
  have hQne : Q ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hdeg; omega
  have hlc_ne : Q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hQne
  have hcard : Q.roots.card = n := by rw [← hsp.natDegree_eq_card_roots, hdeg]
  have heq : Q = C Q.leadingCoeff * (Q.roots.map (fun r => X - C r)).prod := hsp.eq_prod_roots
  have hsq := prod_linear_sum_sq Q.roots (by omega)
  dsimp only at hsq
  rw [hcard] at hsq
  have hc : ∀ k, Q.coeff k / Q.leadingCoeff =
      ((Q.roots.map (fun r => X - C r)).prod).coeff k := by
    intro k; conv_lhs => arg 1; rw [heq, coeff_C_mul]
    exact mul_div_cancel_left₀ _ hlc_ne
  have hsum0 : (Q.roots.map (fun r => r ^ 2)).sum = 0 := by
    rw [← hsq, ← hc (n - 1), ← hc (n - 2), hc1, hc2]; simp
  have hall0 : ∀ r ∈ Q.roots, r = 0 := by
    intro r hr
    have hnn : ∀ x ∈ Q.roots.map (fun r => r ^ 2), 0 ≤ x := by
      intro x hx; obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp hx; exact sq_nonneg y
    have hr2 : r ^ 2 = 0 :=
      Multiset.all_zero_of_le_zero_le_of_sum_eq_zero hnn hsum0 (r ^ 2)
        (Multiset.mem_map.mpr ⟨r, hr, rfl⟩)
    exact sq_eq_zero_iff.mp hr2
  have hrep : Q.roots = Multiset.replicate n 0 := by
    rw [← hcard]; exact Multiset.eq_replicate_of_mem hall0
  conv_lhs => rw [heq, hrep, Multiset.map_replicate, Multiset.prod_replicate, map_zero, sub_zero]

private lemma exists_theta_not_splits {n : ℕ} (hn : 28 ≤ n) {a : Fin (n - 1) → ℂ}
    (ha : a ∈ Kn n) :
    ∃ θ₀ ∈ Ioo (0 : ℝ) Real.pi, Real.sin ((n : ℝ) * θ₀) ≠ 0 ∧
      ¬ (slicePoly (polyOf a) θ₀ 0).Splits := by
  have hnz : ∃ k : Fin (n - 1), 1 ≤ (k : ℕ) ∧ a k ≠ 0 := by
    by_contra hall
    push Not at hall
    have hpoly : polyOf a = X ^ n + C (a ⟨0, by omega⟩) := by
      ext j
      rw [coeff_polyOf (by omega : 2 ≤ n), coeff_add, coeff_X_pow, coeff_C]
      by_cases hjn : j = n
      · rw [if_pos hjn, if_pos hjn, if_neg (by omega : j ≠ 0), add_zero]
      · rw [if_neg hjn, if_neg hjn, zero_add]
        by_cases hj0 : j = 0
        · subst hj0; rw [dif_pos (by omega), if_pos rfl]
        · rw [if_neg hj0]
          by_cases hj : j < n - 1
          · rw [dif_pos hj]; exact hall ⟨j, hj⟩ (by dsimp only; omega)
          · rw [dif_neg hj]
    obtain ⟨c₁, hc₁, hval₁⟩ := ha.2.1
    obtain ⟨c₂, hc₂, hval₂⟩ := ha.2.2
    have hder : (polyOf a).derivative = C (n : ℂ) * X ^ (n - 1) := by
      rw [hpoly, derivative_add, derivative_X_pow, derivative_C, add_zero]
    have hc10 : c₁ = 0 := by
      have h0 := hc₁.eq_zero; rw [hder, eval_mul, eval_C, eval_pow, eval_X] at h0
      exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h0).resolve_left (Nat.cast_ne_zero.mpr (by omega)))
    have hc20 : c₂ = 0 := by
      have h0 := hc₂.eq_zero; rw [hder, eval_mul, eval_C, eval_pow, eval_X] at h0
      exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h0).resolve_left (Nat.cast_ne_zero.mpr (by omega)))
    rw [hc10] at hval₁; rw [hc20] at hval₂
    have : (1 : ℂ) = -1 := hval₁.symm.trans hval₂
    norm_num at this
  by_cases ha2 : a ⟨n - 2, by omega⟩ ≠ 0
  · -- Case 1: a_{n-2} ≠ 0. Pick θ₀ ∈ (0, π) with sin(n θ₀) > 0 and Im(a_{n-2} e^{i(n-2)θ₀}) > 0.
    set w : ℂ := a ⟨n - 2, by omega⟩
    set α : ℝ := w.arg
    set k : ℤ := ⌈(-α) / (2 * Real.pi)⌉ + 1
    have hα_le : α ≤ Real.pi := Complex.arg_le_pi w
    have hα_gt : -Real.pi < α := Complex.neg_pi_lt_arg w
    have hk_ge : (1 : ℝ) ≤ k := by
      have h1 : (-1 : ℝ) < (-α) / (2 * Real.pi) := by
        rw [lt_div_iff₀ (by positivity)]; linarith
      have h2 : (-1 : ℤ) < ⌈(-α) / (2 * Real.pi)⌉ := by
        have hlt : ((-1 : ℤ) : ℝ) < (⌈(-α) / (2 * Real.pi)⌉ : ℝ) := by
          push_cast; exact lt_of_lt_of_le h1 (Int.le_ceil _)
        exact_mod_cast hlt
      dsimp [k]; exact_mod_cast (show (1 : ℤ) ≤ ⌈(-α) / (2 * Real.pi)⌉ + 1 by omega)
    have hk_le : (k : ℝ) ≤ 2 := by
      have h1 : (-α) / (2 * Real.pi) < 1 / 2 := by
        rw [div_lt_iff₀ (by positivity)]; linarith
      have h2 : ⌈(-α) / (2 * Real.pi)⌉ ≤ 1 := Int.ceil_le.mpr (by linarith)
      dsimp [k]; exact_mod_cast (show ⌈(-α) / (2 * Real.pi)⌉ + 1 ≤ 2 by omega)
    set m2 : ℝ := ((n - 2 : ℕ) : ℝ)
    have hm2_pos : 0 < m2 := Nat.cast_pos.mpr (by omega)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    set t₁ : ℝ := (2 * (k : ℝ) * Real.pi - α) / m2
    set t₂ : ℝ := (2 * (k : ℝ) * Real.pi + Real.pi - α) / m2
    have ht1_pos : 0 < t₁ := by
      dsimp [t₁]; apply div_pos _ hm2_pos; nlinarith [Real.pi_pos]
    have ht2_lt : t₂ < Real.pi := by
      dsimp [t₂]; rw [div_lt_iff₀ hm2_pos]
      have hm2_ge : (26 : ℝ) ≤ m2 := by dsimp [m2]; exact_mod_cast (show 26 ≤ n - 2 by omega)
      nlinarith [Real.pi_pos]
    set u : ℝ := (n : ℝ) * t₁
    set v : ℝ := (n : ℝ) * t₂
    have hvu : v - u = (n : ℝ) * Real.pi / m2 := by
      dsimp [u, v, t₁, t₂]; field_simp [hm2_pos.ne']; ring
    have hδ_pos : 0 < (v - u - Real.pi) / 2 := by
      rw [hvu]
      have hlt : m2 < (n : ℝ) := by dsimp [m2]; exact_mod_cast (show n - 2 < n by omega)
      have h1 : Real.pi < (n : ℝ) * Real.pi / m2 := by
        rw [lt_div_iff₀ hm2_pos]; nlinarith [Real.pi_pos]
      linarith
    set δ : ℝ := (v - u - Real.pi) / 2
    have hv_eq : v = u + Real.pi + 2 * δ := by dsimp [δ]; ring
    have hδ_lt : δ < Real.pi / 2 := by
      dsimp [δ]; rw [hvu]
      have hm2_ge : (26 : ℝ) ≤ m2 := by dsimp [m2]; exact_mod_cast (show 26 ≤ n - 2 by omega)
      have hm2_eq : (n : ℝ) = m2 + 2 := by dsimp [m2]; exact_mod_cast (show n = (n - 2) + 2 by omega)
      rw [hm2_eq]
      have h1 : (m2 + 2) * Real.pi / m2 < 2 * Real.pi := by
        rw [div_lt_iff₀ hm2_pos]; nlinarith [Real.pi_pos]
      linarith
    -- Find x ∈ (u, v) with sin x > 0
    have hex_x : ∃ x ∈ Ioo u v, 0 < Real.sin x := by
      by_cases h0 : Real.sin (u + δ) = 0
      · have hs : Real.sin (u + δ + δ / 2) ≠ 0 := by
          have hadd : Real.sin (u + δ + δ / 2) = Real.cos (u + δ) * Real.sin (δ / 2) := by
            rw [Real.sin_add, h0, zero_mul, zero_add]
          rw [hadd]
          have hcos : Real.cos (u + δ) ≠ 0 := by
            intro hc
            have := Real.sin_sq_add_cos_sq (u + δ)
            rw [h0, hc] at this; norm_num at this
          have hsin2 : 0 < Real.sin (δ / 2) :=
            Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
          exact mul_ne_zero hcos hsin2.ne'
        rcases lt_or_gt_of_ne hs with hneg | hpos
        · refine ⟨u + δ + δ / 2 + Real.pi, ⟨by linarith [Real.pi_pos], by linarith⟩, ?_⟩
          rw [Real.sin_add_pi]; linarith
        · exact ⟨u + δ + δ / 2, ⟨by linarith, by linarith [Real.pi_pos]⟩, hpos⟩
      · rcases lt_or_gt_of_ne h0 with hneg | hpos
        · refine ⟨u + δ + Real.pi, ⟨by linarith [Real.pi_pos], by linarith⟩, ?_⟩
          rw [Real.sin_add_pi]; linarith
        · exact ⟨u + δ, ⟨by linarith, by linarith [Real.pi_pos]⟩, hpos⟩
    obtain ⟨x, hx_mem, hsinx⟩ := hex_x
    set θ₀ : ℝ := x / (n : ℝ)
    have hθ_I : θ₀ ∈ Ioo t₁ t₂ := by
      dsimp [θ₀]
      exact ⟨(lt_div_iff₀ hn_pos).mpr (by linarith [hx_mem.1]),
        (div_lt_iff₀ hn_pos).mpr (by linarith [hx_mem.2])⟩
    have hθ_mem : θ₀ ∈ Ioo (0 : ℝ) Real.pi :=
      ⟨lt_trans ht1_pos hθ_I.1, lt_trans hθ_I.2 ht2_lt⟩
    have hsin_pos : 0 < Real.sin ((n : ℝ) * θ₀) := by
      dsimp [θ₀]; rwa [mul_div_cancel₀ _ hn_pos.ne']
    have him_pos : 0 < (slicePoly (polyOf a) θ₀ 0).coeff (n - 2) := by
      rw [coeff_slicePoly_zero, coeff_polyOf (by omega : 2 ≤ n),
        if_neg (by omega : n - 2 ≠ n), dif_pos (by omega : n - 2 < n - 1)]
      have hw : w = (‖w‖ : ℂ) * Complex.exp ((α : ℂ) * Complex.I) :=
        (Complex.norm_mul_exp_arg_mul_I w).symm
      change 0 < (w * Complex.exp (((n - 2 : ℕ) : ℂ) * (θ₀ : ℂ) * Complex.I)).im
      rw [hw, mul_assoc, ← Complex.exp_add]
      have hang : (α : ℂ) * Complex.I + ((n - 2 : ℕ) : ℂ) * (θ₀ : ℂ) * Complex.I =
          ((m2 * θ₀ + α : ℝ) : ℂ) * Complex.I := by dsimp [m2]; push_cast; ring
      rw [hang, Complex.exp_mul_I]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
        Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
        Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_mul, zero_add]
      refine mul_pos (norm_pos_iff.mpr ha2) ?_
      have h1 : 2 * (k : ℝ) * Real.pi < m2 * θ₀ + α := by
        have hlt : (2 * (k : ℝ) * Real.pi - α) / m2 < θ₀ := hθ_I.1
        have := (div_lt_iff₀ hm2_pos).mp hlt; linarith
      have h2 : m2 * θ₀ + α < 2 * (k : ℝ) * Real.pi + Real.pi := by
        have hlt : θ₀ < (2 * (k : ℝ) * Real.pi + Real.pi - α) / m2 := hθ_I.2
        have := (lt_div_iff₀ hm2_pos).mp hlt; linarith
      have hper : Real.sin (m2 * θ₀ + α) = Real.sin (m2 * θ₀ + α - (k : ℝ) * (2 * Real.pi)) := by
        have : m2 * θ₀ + α = (m2 * θ₀ + α - (k : ℝ) * (2 * Real.pi)) + (k : ℝ) * (2 * Real.pi) := by ring
        conv_lhs => rw [this]
        exact Real.sin_add_int_mul_two_pi _ k
      rw [hper]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    refine ⟨θ₀, hθ_mem, hsin_pos.ne', ?_⟩
    intro hsp
    obtain ⟨hdeg, hlc⟩ := slicePoly_natDegree_eq (monic_polyOf (by omega) a)
      (natDegree_polyOf (by omega) a) hsin_pos.ne' 0
    have hnn := splits_coeff_sum_sq_nonneg (by omega : 2 ≤ n) hdeg hsp
    have hc1 : (slicePoly (polyOf a) θ₀ 0).coeff (n - 1) = 0 := by
      rw [coeff_slicePoly_zero, coeff_sub_one_polyOf (by omega) a, zero_mul, Complex.zero_im]
    rw [hc1, zero_div, zero_pow (by norm_num), zero_sub, hlc] at hnn
    have hpos : 0 < (slicePoly (polyOf a) θ₀ 0).coeff (n - 2) / Real.sin ((n : ℝ) * θ₀) :=
      div_pos him_pos hsin_pos
    linarith
  · -- Case 2: a_{n-2} = 0. Pick θ₀ ∈ (0, π) with sin(n θ₀) ≠ 0 and Im(a_k e^{i k θ₀}) ≠ 0.
    push Not at ha2
    obtain ⟨k, hk1, hak⟩ := hnz
    set w : ℂ := a k
    set α : ℝ := w.arg
    have hfin1 : {θ ∈ Ioo (0 : ℝ) Real.pi | Real.sin ((n : ℝ) * θ) = 0}.Finite := by
      have hsub : {θ ∈ Ioo (0 : ℝ) Real.pi | Real.sin ((n : ℝ) * θ) = 0} ⊆
          (fun m : ℕ => (m : ℝ) * Real.pi / (n : ℝ)) '' (Finset.range (n + 1) : Set ℕ) := by
        intro θ ⟨hθ, hsin0⟩
        rw [Real.sin_eq_zero_iff] at hsin0
        obtain ⟨m, hm⟩ := hsin0
        have hm_pos : 0 < m := by
          have : (0 : ℝ) < (m : ℝ) * Real.pi := by
            rw [hm]; exact mul_pos (Nat.cast_pos.mpr (by omega)) hθ.1
          have : (0 : ℝ) < m := pos_of_mul_pos_left this Real.pi_pos.le
          exact_mod_cast this
        have hm_lt : m < n := by
          have : (m : ℝ) * Real.pi < (n : ℝ) * Real.pi := by
            rw [hm]; exact mul_lt_mul_of_pos_left hθ.2 (Nat.cast_pos.mpr (by omega))
          have : (m : ℝ) < n := lt_of_mul_lt_mul_right this Real.pi_pos.le
          exact_mod_cast this
        refine ⟨m.toNat, Finset.mem_range.mpr (by omega), ?_⟩
        dsimp only
        have hm_cast : (m.toNat : ℝ) = (m : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg (by omega)
        rw [hm_cast, hm, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega))]
      exact ((Finset.range (n + 1)).finite_toSet.image _).subset hsub
    have hfin2 : {θ ∈ Ioo (0 : ℝ) Real.pi | Real.sin ((k : ℝ) * θ + α) = 0}.Finite := by
      have hsub : {θ ∈ Ioo (0 : ℝ) Real.pi | Real.sin ((k : ℝ) * θ + α) = 0} ⊆
          (fun m : ℤ => ((m : ℝ) * Real.pi - α) / (k : ℝ)) '' (Finset.Icc (-2 : ℤ) (n + 2) : Set ℤ) := by
        intro θ ⟨hθ, hsin0⟩
        rw [Real.sin_eq_zero_iff] at hsin0
        obtain ⟨m, hm⟩ := hsin0
        have hα_le : α ≤ Real.pi := Complex.arg_le_pi w
        have hα_gt : -Real.pi < α := Complex.neg_pi_lt_arg w
        have hk_pos : (0 : ℝ) < (k : ℕ) := Nat.cast_pos.mpr (by omega)
        have hk_le : ((k : ℕ) : ℝ) ≤ n := by exact_mod_cast (show (k : ℕ) ≤ n by omega)
        have hm_lo : (-2 : ℤ) ≤ m := by
          have : (-2 : ℝ) * Real.pi < (m : ℝ) * Real.pi := by
            rw [hm]; nlinarith [hθ.1, Real.pi_pos]
          have : (-2 : ℝ) < m := lt_of_mul_lt_mul_right this Real.pi_pos.le
          have : (-2 : ℤ) < m := by exact_mod_cast this
          omega
        have hm_hi : m ≤ (n : ℤ) + 2 := by
          have : (m : ℝ) * Real.pi < ((n : ℝ) + 2) * Real.pi := by
            rw [hm]; nlinarith [hθ.2, Real.pi_pos]
          have : (m : ℝ) < (n : ℝ) + 2 := lt_of_mul_lt_mul_right this Real.pi_pos.le
          have : m < (n : ℤ) + 2 := by exact_mod_cast this
          omega
        refine ⟨m, Finset.mem_Icc.mpr ⟨hm_lo, hm_hi⟩, ?_⟩
        dsimp only
        rw [hm, add_sub_cancel_right, mul_div_cancel_left₀ _ hk_pos.ne']
      exact ((Finset.Icc (-2 : ℤ) (n + 2)).finite_toSet.image _).subset hsub
    have hinf : (Ioo (0 : ℝ) Real.pi).Infinite := Set.Ioo_infinite Real.pi_pos
    have hne : ((Ioo (0 : ℝ) Real.pi) \
        ({θ ∈ Ioo (0 : ℝ) Real.pi | Real.sin ((n : ℝ) * θ) = 0} ∪
         {θ ∈ Ioo (0 : ℝ) Real.pi | Real.sin ((k : ℝ) * θ + α) = 0})).Nonempty :=
      (hinf.diff (hfin1.union hfin2)).nonempty
    obtain ⟨θ₀, hθ_mem, hθ_not⟩ := hne
    have hsin_ne : Real.sin ((n : ℝ) * θ₀) ≠ 0 := fun h0 =>
      hθ_not (Or.inl ⟨hθ_mem, h0⟩)
    have hsink_ne : Real.sin ((k : ℝ) * θ₀ + α) ≠ 0 := fun h0 =>
      hθ_not (Or.inr ⟨hθ_mem, h0⟩)
    have hcoeff_k_ne : (slicePoly (polyOf a) θ₀ 0).coeff k ≠ 0 := by
      rw [coeff_slicePoly_zero, coeff_polyOf (by omega : 2 ≤ n),
        if_neg (by omega : (k : ℕ) ≠ n), dif_pos k.isLt]
      have hw : w = (‖w‖ : ℂ) * Complex.exp ((α : ℂ) * Complex.I) :=
        (Complex.norm_mul_exp_arg_mul_I w).symm
      change (w * Complex.exp (((k : ℕ) : ℂ) * (θ₀ : ℂ) * Complex.I)).im ≠ 0
      rw [hw, mul_assoc, ← Complex.exp_add]
      have hang : (α : ℂ) * Complex.I + ((k : ℕ) : ℂ) * (θ₀ : ℂ) * Complex.I =
          ((((k : ℕ) : ℝ) * θ₀ + α : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hang, Complex.exp_mul_I]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
        Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
        Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_mul, zero_add]
      exact mul_ne_zero (norm_pos_iff.mpr hak).ne' hsink_ne
    refine ⟨θ₀, hθ_mem, hsin_ne, ?_⟩
    intro hsp
    obtain ⟨hdeg, _⟩ := slicePoly_natDegree_eq (monic_polyOf (by omega) a)
      (natDegree_polyOf (by omega) a) hsin_ne 0
    have hc1 : (slicePoly (polyOf a) θ₀ 0).coeff (n - 1) = 0 := by
      rw [coeff_slicePoly_zero, coeff_sub_one_polyOf (by omega) a, zero_mul, Complex.zero_im]
    have hc2 : (slicePoly (polyOf a) θ₀ 0).coeff (n - 2) = 0 := by
      rw [coeff_slicePoly_zero, coeff_polyOf (by omega) a,
        if_neg (by omega : n - 2 ≠ n), dif_pos (by omega : n - 2 < n - 1), ha2, zero_mul,
        Complex.zero_im]
    have hmon := splits_eq_C_mul_X_pow_of_coeff_zero (by omega : 2 ≤ n) hdeg hsp hc1 hc2
    apply hcoeff_k_ne
    rw [hmon, coeff_C_mul, coeff_X_pow, if_neg (by omega : (k : ℕ) ≠ n), mul_zero]

/- ### Section 7: Openness of non-splitting and uniform lower bound on `Δ(F, ℝ)` -/

private lemma tendsto_coeff_slicePoly {n : ℕ} (hn : 2 ≤ n)
    {aseq : ℕ → Fin (n - 1) → ℂ} {a : Fin (n - 1) → ℂ}
    {θseq : ℕ → ℝ} {θ : ℝ} {hseq : ℕ → ℝ} {h : ℝ}
    (ha : Tendsto aseq atTop (nhds a))
    (hθ : Tendsto θseq atTop (nhds θ))
    (hh : Tendsto hseq atTop (nhds h))
    (k : ℕ) :
    Tendsto (fun m => (slicePoly (polyOf (aseq m)) (θseq m) (hseq m)).coeff k) atTop
      (nhds ((slicePoly (polyOf a) θ h).coeff k)) := by
  -- Express coeff k of F(e^{iθ}(X + ih)) via binomial expansion
  have hexpr : ∀ (b : Fin (n - 1) → ℂ) (φ t : ℝ),
      (slicePoly (polyOf b) φ t).coeff k =
        (∑ j ∈ Finset.range (n + 1),
          (polyOf b).coeff j * Complex.exp ((j : ℂ) * (φ : ℂ) * Complex.I) *
            ((X + C ((t : ℂ) * Complex.I)) ^ j).coeff k).im := by
    intro b φ t
    unfold slicePoly
    rw [coeff_imPoly]
    congr 1
    set L : ℂ[X] := C (Complex.exp ((φ : ℂ) * Complex.I)) * (X + C ((t : ℂ) * Complex.I))
    have hcomp : (polyOf b).comp L =
        ∑ j ∈ Finset.range (n + 1), C ((polyOf b).coeff j) * L ^ j := by
      rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def]
      refine Finset.sum_subset (fun j hj => Finset.mem_range.mpr
        (Nat.lt_succ_of_le (le_trans (le_natDegree_of_mem_supp j hj) (natDegree_polyOf hn b).le)))
        fun j _ hj => ?_
      rw [mem_support_iff, not_not] at hj; simp [hj]
    rw [hcomp, finsetSum_coeff]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [L]
    rw [mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul, ← Complex.exp_nat_mul]
    ring_nf
  have hbinom : ∀ (j : ℕ) (t : ℝ),
      ((X + C ((t : ℂ) * Complex.I)) ^ j).coeff k =
        if k ≤ j then ((Nat.choose j k : ℂ) * ((t : ℂ) * Complex.I) ^ (j - k)) else 0 := by
    intro j t
    rw [add_pow, finsetSum_coeff]
    have hterm : ∀ i : ℕ,
        (X ^ i * C ((t : ℂ) * Complex.I) ^ (j - i) * (Nat.choose j i : ℂ[X])).coeff k =
          if k = i then (Nat.choose j i : ℂ) * ((t : ℂ) * Complex.I) ^ (j - i) else 0 := by
      intro i
      have h1 : X ^ i * C ((t : ℂ) * Complex.I) ^ (j - i) * (Nat.choose j i : ℂ[X]) =
          C ((Nat.choose j i : ℂ) * ((t : ℂ) * Complex.I) ^ (j - i)) * X ^ i := by
        rw [← C_pow, ← C_eq_natCast, C_mul]; ring
      rw [h1, coeff_C_mul_X_pow]
    simp_rw [hterm]
    by_cases hkj : k ≤ j
    · rw [if_pos hkj, Finset.sum_eq_single k]
      · simp
      · intro i _ hik; simp [Ne.symm hik]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hkj)) h
    · rw [if_neg hkj]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      simp [show k ≠ i by omega]
  simp_rw [hexpr, hbinom]
  refine Complex.continuous_im.continuousAt.tendsto.comp ?_
  refine tendsto_finsetSum (Finset.range (n + 1)) fun j _ => ?_
  have hcoeff_tend : Tendsto (fun m => (polyOf (aseq m)).coeff j) atTop
      (nhds ((polyOf a).coeff j)) := by
    simp_rw [coeff_polyOf hn]
    by_cases hjn : j = n
    · simp [hjn]
    · simp only [if_neg hjn]
      by_cases hj : j < n - 1
      · simp only [dif_pos hj]; exact (tendsto_pi_nhds.mp ha) ⟨j, hj⟩
      · simp [dif_neg hj]
  have hexp_tend : Tendsto (fun m => Complex.exp ((j : ℂ) * (θseq m : ℂ) * Complex.I)) atTop
      (nhds (Complex.exp ((j : ℂ) * (θ : ℂ) * Complex.I))) :=
    Complex.continuous_exp.continuousAt.tendsto.comp
      ((tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hθ)).mul
        tendsto_const_nhds)
  have ht_tend : Tendsto (fun m =>
      if k ≤ j then ((Nat.choose j k : ℂ) * ((hseq m : ℂ) * Complex.I) ^ (j - k)) else 0) atTop
      (nhds (if k ≤ j then ((Nat.choose j k : ℂ) * ((h : ℂ) * Complex.I) ^ (j - k)) else 0)) := by
    by_cases hkj : k ≤ j
    · simp only [if_pos hkj]
      exact tendsto_const_nhds.mul
        (((Complex.continuous_ofReal.continuousAt.tendsto.comp hh).mul tendsto_const_nhds).pow _)
    · simp [if_neg hkj]
  exact (hcoeff_tend.mul hexp_tend).mul ht_tend

private lemma real_root_bound {n : ℕ} {Q : ℝ[X]} (hm : Q.Monic) (hd : Q.natDegree = n)
    {r : ℝ} (hr : Q.IsRoot r) :
    |r| ≤ 1 + ∑ k ∈ Finset.range n, |Q.coeff k| := by
  by_cases hr1 : |r| ≤ 1
  · linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.range n) => abs_nonneg (Q.coeff k)]
  · push Not at hr1
    have hr_pos : 0 < |r| := by linarith
    have hev : r ^ n = -(∑ k ∈ Finset.range n, Q.coeff k * r ^ k) := by
      have h0 : Q.eval r = 0 := hr.eq_zero
      rw [Polynomial.eval_eq_sum_range' (show Q.natDegree < n + 1 by omega),
        Finset.sum_range_succ, ← hd, hm.coeff_natDegree, one_mul, hd] at h0
      exact eq_neg_of_add_eq_zero_right h0
    have h1 : |r| ^ n ≤ (∑ k ∈ Finset.range n, |Q.coeff k|) * |r| ^ (n - 1) := by
      have hne := congrArg abs hev
      rw [abs_pow, abs_neg] at hne
      rw [hne]
      calc |∑ k ∈ Finset.range n, Q.coeff k * r ^ k|
          ≤ ∑ k ∈ Finset.range n, |Q.coeff k * r ^ k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range n, |Q.coeff k| * |r| ^ (n - 1) := by
            refine Finset.sum_le_sum fun k hk => ?_
            rw [abs_mul, abs_pow]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ hr1.le (Nat.le_sub_one_of_lt (Finset.mem_range.mp hk)))
              (abs_nonneg _)
        _ = (∑ k ∈ Finset.range n, |Q.coeff k|) * |r| ^ (n - 1) := by rw [← Finset.sum_mul]
    have hn1 : 1 ≤ n := by
      by_contra h0; push Not at h0
      have : n = 0 := by omega
      subst this; simp at hev
    have hsplit : |r| ^ n = |r| ^ (n - 1) * |r| := by
      rw [← pow_succ, Nat.sub_add_cancel hn1]
    rw [hsplit, mul_comm] at h1
    have h2 : |r| ≤ ∑ k ∈ Finset.range n, |Q.coeff k| :=
      le_of_mul_le_mul_right h1 (pow_pos hr_pos _)
    linarith

private lemma not_splits_open {n : ℕ} (hn : 2 ≤ n) (a₀ : Fin (n - 1) → ℂ) (θ₀ : ℝ)
    (hθ₀ : θ₀ ∈ Ioo (0 : ℝ) Real.pi) (hsin₀ : Real.sin ((n : ℝ) * θ₀) ≠ 0)
    (hnot : ¬ (slicePoly (polyOf a₀) θ₀ 0).Splits) :
    ∃ δ : ℝ, 0 < δ ∧ Ioo (θ₀ - δ) (θ₀ + δ) ⊆ Ioo (0 : ℝ) Real.pi ∧
      ∀ a ∈ ball a₀ δ, ∀ θ ∈ Ioo (θ₀ - δ) (θ₀ + δ), ∀ h ∈ Ioo (-δ) δ,
        Real.sin ((n : ℝ) * θ) ≠ 0 ∧ ¬ (slicePoly (polyOf a) θ h).Splits := by
  by_contra hall
  push Not at hall
  have hδ_pos : ∀ k : ℕ, 0 < min (min θ₀ (Real.pi - θ₀)) (1 / ((k : ℝ) + 1)) := fun k =>
    lt_min (lt_min hθ₀.1 (sub_pos.mpr hθ₀.2)) (by positivity)
  have hex : ∀ k : ℕ, ∃ a ∈ ball a₀ (min (min θ₀ (Real.pi - θ₀)) (1 / ((k : ℝ) + 1))),
      ∃ θ ∈ Ioo (θ₀ - min (min θ₀ (Real.pi - θ₀)) (1 / ((k : ℝ) + 1)))
                (θ₀ + min (min θ₀ (Real.pi - θ₀)) (1 / ((k : ℝ) + 1))),
      ∃ h ∈ Ioo (-(min (min θ₀ (Real.pi - θ₀)) (1 / ((k : ℝ) + 1))))
                (min (min θ₀ (Real.pi - θ₀)) (1 / ((k : ℝ) + 1))),
        Real.sin ((n : ℝ) * θ) = 0 ∨ (slicePoly (polyOf a) θ h).Splits := by
    intro k
    set δ := min (min θ₀ (Real.pi - θ₀)) (1 / ((k : ℝ) + 1))
    have hsub : Ioo (θ₀ - δ) (θ₀ + δ) ⊆ Ioo (0 : ℝ) Real.pi := by
      intro θ hθ
      have h1 : δ ≤ θ₀ := le_trans (min_le_left _ _) (min_le_left _ _)
      have h2 : δ ≤ Real.pi - θ₀ := le_trans (min_le_left _ _) (min_le_right _ _)
      exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    obtain ⟨a, ha, θ, hθ, h, hh, hnot_both⟩ := hall δ (hδ_pos k) hsub
    refine ⟨a, ha, θ, hθ, h, hh, ?_⟩
    by_cases hs : Real.sin ((n : ℝ) * θ) = 0
    · exact Or.inl hs
    · exact Or.inr (hnot_both hs)
  choose aseq ha_ball θseq hθ_Ioo hseq hh_Ioo hbad using hex
  have hδ_tend : Tendsto (fun k : ℕ => min (min θ₀ (Real.pi - θ₀)) (1 / ((k : ℝ) + 1)))
      atTop (nhds 0) := by
    refine squeeze_zero (fun k => (hδ_pos k).le) (fun k => min_le_right _ _) ?_
    have h1 : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [one_div] using h1
  have ha_tend : Tendsto aseq atTop (nhds a₀) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
      (fun k => (mem_ball.mp (ha_ball k)).le) hδ_tend)
  have hθ_tend : Tendsto θseq atTop (nhds θ₀) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) (fun k => by
      rw [Real.dist_eq, abs_le]; exact ⟨by linarith [(hθ_Ioo k).1], by linarith [(hθ_Ioo k).2]⟩)
      hδ_tend)
  have hh_tend : Tendsto hseq atTop (nhds 0) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) (fun k => by
      rw [Real.dist_eq, sub_zero, abs_le]; exact ⟨(hh_Ioo k).1.le, (hh_Ioo k).2.le⟩) hδ_tend)
  have hsin_tend : Tendsto (fun k => Real.sin ((n : ℝ) * θseq k)) atTop
      (nhds (Real.sin ((n : ℝ) * θ₀))) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousAt.tendsto.comp hθ_tend
  have hsin_ev : ∀ᶠ k in atTop, Real.sin ((n : ℝ) * θseq k) ≠ 0 :=
    hsin_tend.eventually_ne hsin₀
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hsin_ev
  have hsp_ev : ∀ k, (slicePoly (polyOf (aseq (k + N₀))) (θseq (k + N₀)) (hseq (k + N₀))).Splits :=
    fun k => (hbad (k + N₀)).resolve_left (hN₀ (k + N₀) (by omega))
  -- Normalize to monic polynomials Q_k = (sin(n θ_{k+N₀}))⁻¹ * slicePoly ...
  let Q : ℕ → ℝ[X] := fun k =>
    C ((Real.sin ((n : ℝ) * θseq (k + N₀)))⁻¹) *
      slicePoly (polyOf (aseq (k + N₀))) (θseq (k + N₀)) (hseq (k + N₀))
  let Q₀ : ℝ[X] := C ((Real.sin ((n : ℝ) * θ₀))⁻¹) * slicePoly (polyOf a₀) θ₀ 0
  have hQ_monic : ∀ k, (Q k).Monic := by
    intro k
    obtain ⟨_, hlc⟩ := slicePoly_natDegree_eq (monic_polyOf hn (aseq (k + N₀)))
      (natDegree_polyOf hn _) (hN₀ (k + N₀) (by omega)) (hseq (k + N₀))
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, hlc, inv_mul_cancel₀ (hN₀ (k + N₀) (by omega))]
  have hQ_deg : ∀ k, (Q k).natDegree = n := by
    intro k
    obtain ⟨hdeg, _⟩ := slicePoly_natDegree_eq (monic_polyOf hn (aseq (k + N₀)))
      (natDegree_polyOf hn _) (hN₀ (k + N₀) (by omega)) (hseq (k + N₀))
    rw [natDegree_C_mul (inv_ne_zero (hN₀ (k + N₀) (by omega))), hdeg]
  have hQ_splits : ∀ k, (Q k).Splits := fun k =>
    (Polynomial.Splits.C _).mul (hsp_ev k)
  have hQ_coeff_tend : ∀ j, Tendsto (fun k => (Q k).coeff j) atTop (nhds (Q₀.coeff j)) := by
    intro j
    have hshift : Tendsto (fun k : ℕ => k + N₀) atTop atTop :=
      tendsto_add_atTop_nat N₀
    have h1 := (hsin_tend.comp hshift).inv₀ hsin₀
    have h2 := tendsto_coeff_slicePoly hn (ha_tend.comp hshift) (hθ_tend.comp hshift)
      (hh_tend.comp hshift) j
    simpa [Q, Q₀, coeff_C_mul] using h1.mul h2
  -- Extract ordered tuples of roots r_k : Fin n → ℝ
  have hlist_prod : ∀ (l : List ℝ) (m : ℕ) (hl : l.length = m),
      (l.map (fun x => X - C x)).prod = ∏ i : Fin m, (X - C (l.get ⟨i.1, by omega⟩)) := by
    intro l
    induction l with
    | nil =>
      intro m hl; cases m with
      | zero => simp
      | succ _ => simp at hl
    | cons x xs ih =>
      intro m hl; cases m with
      | zero => simp at hl
      | succ m' =>
        have hl' : xs.length = m' := by simpa using hl
        rw [List.map_cons, List.prod_cons, ih m' hl', Fin.prod_univ_succ]
        rfl
  have hex_roots : ∀ k, ∃ r : Fin n → ℝ, Q k = ∏ i : Fin n, (X - C (r i)) := by
    intro k
    have hcard : (Q k).roots.card = n := by
      rw [← (hQ_splits k).natDegree_eq_card_roots, hQ_deg k]
    obtain ⟨l, hl⟩ := Quotient.exists_rep (Q k).roots
    have hl' : (l : Multiset ℝ) = (Q k).roots := hl
    have hlen : l.length = n := by rw [← Multiset.coe_card, hl', hcard]
    refine ⟨fun i => l.get ⟨i.1, by omega⟩, ?_⟩
    rw [(hQ_splits k).eq_prod_roots_of_monic (hQ_monic k), ← hl', Multiset.map_coe,
      Multiset.prod_coe, hlist_prod l n hlen]
  choose rseq hrseq using hex_roots
  -- Uniform bound on roots rseq k i
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ k i, |rseq k i| ≤ B := by
    have hsum_tend : Tendsto (fun k => 1 + ∑ j ∈ Finset.range n, |(Q k).coeff j|) atTop
        (nhds (1 + ∑ j ∈ Finset.range n, |Q₀.coeff j|)) :=
      tendsto_const_nhds.add (tendsto_finsetSum (Finset.range n) fun j _ =>
        (hQ_coeff_tend j).abs)
    obtain ⟨M, hM⟩ := hsum_tend.isBoundedUnder_le
    rw [Filter.eventually_map, Filter.eventually_atTop] at hM
    obtain ⟨N, hN⟩ := hM
    refine ⟨max M ((Finset.range (N + 1)).sup' ⟨0, by simp⟩
      (fun k => 1 + ∑ j ∈ Finset.range n, |(Q k).coeff j|)), fun k i => ?_⟩
    have hroot : (Q k).IsRoot (rseq k i) := by
      rw [IsRoot, hrseq k, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    refine le_trans (real_root_bound (hQ_monic k) (hQ_deg k) hroot) ?_
    by_cases hk : N ≤ k
    · exact le_trans (hN k hk) (le_max_left _ _)
    · exact le_trans (Finset.le_sup' (fun k => 1 + ∑ j ∈ Finset.range n, |(Q k).coeff j|)
        (Finset.mem_range.mpr (by omega))) (le_max_right _ _)
  have hcomp : IsCompact (closedBall (0 : Fin n → ℝ) B) := isCompact_closedBall 0 B
  obtain ⟨r, _, φ, hφ_mono, hr_tend⟩ := hcomp.tendsto_subseq (fun k => by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (le_trans (abs_nonneg _) (hB 0 ⟨0, by omega⟩))]
    intro i; simpa [Real.norm_eq_abs] using hB k i)
  -- Show Q₀ = ∏ i, (X - C (r i)) by evaluating at all x : ℝ
  have hQ0_eq : Q₀ = ∏ i : Fin n, (X - C (r i)) := by
    apply Polynomial.funext
    intro x
    have hlhs : Tendsto (fun k => (Q (φ k)).eval x) atTop (nhds (Q₀.eval x)) := by
      have hQ0_deg : Q₀.natDegree = n := by
        obtain ⟨hdeg, _⟩ := slicePoly_natDegree_eq (monic_polyOf hn a₀) (natDegree_polyOf hn a₀) hsin₀ 0
        rw [natDegree_C_mul (inv_ne_zero hsin₀), hdeg]
      have hev : ∀ k, (Q (φ k)).eval x = ∑ j ∈ Finset.range (n + 1), (Q (φ k)).coeff j * x ^ j :=
        fun k => Polynomial.eval_eq_sum_range' (show (Q (φ k)).natDegree < n + 1 by rw [hQ_deg]; omega) x
      have hev0 : Q₀.eval x = ∑ j ∈ Finset.range (n + 1), Q₀.coeff j * x ^ j :=
        Polynomial.eval_eq_sum_range' (show Q₀.natDegree < n + 1 by omega) x
      simp_rw [hev, hev0]
      exact tendsto_finsetSum (Finset.range (n + 1)) fun j _ =>
        ((hQ_coeff_tend j).comp hφ_mono.tendsto_atTop).mul tendsto_const_nhds
    have hrhs : Tendsto (fun k => (Q (φ k)).eval x) atTop
        (nhds ((∏ i : Fin n, (X - C (r i))).eval x)) := by
      simp_rw [hrseq, eval_prod, eval_sub, eval_X, eval_C]
      exact tendsto_finset_prod Finset.univ fun i _ =>
        tendsto_const_nhds.sub ((tendsto_pi_nhds.mp hr_tend) i)
    exact tendsto_nhds_unique hlhs hrhs
  apply hnot
  have hspQ0 : Q₀.Splits := by
    rw [hQ0_eq]
    exact Polynomial.Splits.prod fun i _ => Polynomial.Splits.X_sub_C (r i)
  have hslice_eq : slicePoly (polyOf a₀) θ₀ 0 = C (Real.sin ((n : ℝ) * θ₀)) * Q₀ := by
    dsimp [Q₀]
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hsin₀, map_one, one_mul]
  rw [hslice_eq]
  exact (Polynomial.Splits.C _).mul hspQ0

private lemma ncard_lt_of_not_splits {n : ℕ} {F : ℂ[X]} (hm : F.Monic) (hd : F.natDegree = n)
    {θ h : ℝ} (hsin : Real.sin ((n : ℝ) * θ) ≠ 0) (hnot : ¬ (slicePoly F θ h).Splits) :
    ({x : ℝ | (F.eval (Complex.exp ((θ : ℂ) * Complex.I) *
      ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard + 1 ≤ n := by
  have hle := slicePoly_ncard_le hm hd hsin h
  suffices hne : ({x : ℝ | (F.eval (Complex.exp ((θ : ℂ) * Complex.I) *
      ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard ≠ n by omega
  intro heq
  apply hnot
  obtain ⟨hdeg, hlc⟩ := slicePoly_natDegree_eq hm hd hsin h
  have hQne : slicePoly F θ h ≠ 0 := by
    intro h0; rw [h0, leadingCoeff_zero] at hlc; exact hsin hlc.symm
  have hset : {x : ℝ | (F.eval (Complex.exp ((θ : ℂ) * Complex.I) *
      ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0} = (slicePoly F θ h).roots.toFinset := by
    ext x; simp [← eval_slicePoly, Multiset.mem_toFinset, mem_roots hQne]
  rw [hset, Set.ncard_coe_finset] at heq
  have hcard : (slicePoly F θ h).roots.card = (slicePoly F θ h).natDegree := by
    have h1 : (slicePoly F θ h).roots.toFinset.card ≤ (slicePoly F θ h).roots.card :=
      Multiset.toFinset_card_le _
    have h2 : (slicePoly F θ h).roots.card ≤ (slicePoly F θ h).natDegree := card_roots' _
    omega
  exact Polynomial.splits_iff_card_roots.mpr hcard

private lemma delta_ge_of_not_splits_box {n : ℕ} (hn : 2 ≤ n) {F : ℂ[X]}
    (hm : F.Monic) (hd : F.natDegree = n) {θ₀ δ : ℝ} (hδ : 0 < δ)
    (hsub : Ioo (θ₀ - δ) (θ₀ + δ) ⊆ Ioo (0 : ℝ) Real.pi)
    (hbox : ∀ θ ∈ Ioo (θ₀ - δ) (θ₀ + δ), ∀ h ∈ Ioo (-δ) δ,
      Real.sin ((n : ℝ) * θ) ≠ 0 ∧ ¬ (slicePoly F θ h).Splits) :
    2 * δ ^ 2 ≤ (1 / 2 : ℝ) * ∫ θ in Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((n : ℝ) -
      (({x : ℝ | (F.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ)) := by
  let g : ℝ → ℝ → ℝ := fun θ h => (n : ℝ) -
    (({x : ℝ | (F.eval (Complex.exp ((θ : ℂ) * Complex.I) *
      ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ)
  let g₀ : ℝ × ℝ → ℝ := fun p => if Real.sin ((n : ℝ) * p.1) = 0 then 0 else g p.1 p.2
  have hg₀_meas : Measurable g₀ := measurable_deficit_on F hm hd
  set R : ℝ := 1 + ∑ k ∈ Finset.range n, ‖F.coeff k‖
  have hR_pos : 0 < R := by
    dsimp [R]; linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.range n) => norm_nonneg (F.coeff k)]
  have hg_nn : ∀ θ, Real.sin ((n : ℝ) * θ) ≠ 0 → ∀ h, 0 ≤ g θ h := by
    intro θ hsin h
    dsimp [g]
    have := slicePoly_ncard_le hm hd hsin h
    have : (({x : ℝ | (F.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ) ≤ n := by exact_mod_cast this
    linarith
  have hg_le : ∀ θ, Real.sin ((n : ℝ) * θ) ≠ 0 → ∀ h, g θ h ≤ n := by
    intro θ _ h; dsimp [g]
    have hnn : (0 : ℝ) ≤ ({x : ℝ | (F.eval (Complex.exp ((θ : ℂ) * Complex.I) *
      ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard := Nat.cast_nonneg _
    linarith
  have hg_supp : ∀ θ, Real.sin ((n : ℝ) * θ) ≠ 0 → ∀ h, R < |h| → g θ h = 0 := by
    intro θ hsin h hh
    dsimp [g]
    rw [slicePoly_ncard_eq_of_large_h hn hm hd hsin hh, sub_self]
  have hg_int : ∀ θ, Real.sin ((n : ℝ) * θ) ≠ 0 → Integrable (g θ) := by
    intro θ hsin
    have hmeas : Measurable (g θ) := by
      have heq : g θ = fun h => g₀ (θ, h) := by ext h; simp [g₀, hsin]
      rw [heq]; exact hg₀_meas.comp (measurable_const.prodMk measurable_id)
    have hbound : Integrable ((Icc (-R) R).indicator (fun _ => (n : ℝ))) :=
      (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
    refine hbound.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun h => ?_)
    rw [Real.norm_of_nonneg (hg_nn θ hsin h)]
    by_cases hh : h ∈ Icc (-R) R
    · rw [indicator_of_mem hh]; exact hg_le θ hsin h
    · rw [indicator_of_notMem hh]
      have hgt : R < |h| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hh
        rcases hh with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      rw [hg_supp θ hsin h hgt]
  -- Lower bound inner integral on Ioo (θ₀ - δ) (θ₀ + δ)
  have hinner_ge : ∀ θ ∈ Ioo (θ₀ - δ) (θ₀ + δ), 2 * δ ≤ ∫ h : ℝ, g θ h := by
    intro θ hθ
    have hsin : Real.sin ((n : ℝ) * θ) ≠ 0 := (hbox θ hθ 0 ⟨by linarith, hδ⟩).1
    have h1 : ∫ h in Ioo (-δ) δ, (1 : ℝ) ≤ ∫ h in Ioo (-δ) δ, g θ h := by
      refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
        (hg_int θ hsin).integrableOn measurableSet_Ioo fun h hh => ?_
      have hlt := ncard_lt_of_not_splits hm hd hsin (hbox θ hθ h hh).2
      dsimp [g]
      have : (({x : ℝ | (F.eval (Complex.exp ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ) + 1 ≤ n := by exact_mod_cast hlt
      linarith
    have h2 : ∫ h in Ioo (-δ) δ, g θ h ≤ ∫ h : ℝ, g θ h :=
      setIntegral_le_integral (hg_int θ hsin) (Eventually.of_forall (hg_nn θ hsin))
    have hvol : ∫ _h in Ioo (-δ) δ, (1 : ℝ) = 2 * δ := by
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by linarith)]; ring
    linarith
  -- Show outer integrand θ ↦ ∫ h, g θ h is integrable on Ioo 0 π and nonnegative a.e.
  have hsin_ae : ∀ᵐ θ ∂(volume.restrict (Ioo (0 : ℝ) Real.pi)), Real.sin ((n : ℝ) * θ) ≠ 0 := by
    have hfin : {θ ∈ Ioo (0 : ℝ) Real.pi | Real.sin ((n : ℝ) * θ) = 0}.Finite := by
      have hsub' : {θ ∈ Ioo (0 : ℝ) Real.pi | Real.sin ((n : ℝ) * θ) = 0} ⊆
          (fun m : ℕ => (m : ℝ) * Real.pi / (n : ℝ)) '' (Finset.range (n + 1) : Set ℕ) := by
        intro θ ⟨hθ, hsin0⟩
        rw [Real.sin_eq_zero_iff] at hsin0
        obtain ⟨m, hm⟩ := hsin0
        have hm_pos : 0 < m := by
          have : (0 : ℝ) < (m : ℝ) * Real.pi := by
            rw [hm]; exact mul_pos (Nat.cast_pos.mpr (by omega)) hθ.1
          have : (0 : ℝ) < m := pos_of_mul_pos_left this Real.pi_pos.le
          exact_mod_cast this
        have hm_lt : m < n := by
          have : (m : ℝ) * Real.pi < (n : ℝ) * Real.pi := by
            rw [hm]; exact mul_lt_mul_of_pos_left hθ.2 (Nat.cast_pos.mpr (by omega))
          have : (m : ℝ) < n := lt_of_mul_lt_mul_right this Real.pi_pos.le
          exact_mod_cast this
        refine ⟨m.toNat, Finset.mem_range.mpr (by omega), ?_⟩
        dsimp only
        have hm_cast : (m.toNat : ℝ) = (m : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
        rw [hm_cast, hm, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega))]
      exact ((Finset.range (n + 1)).finite_toSet.image _).subset hsub'
    rw [ae_restrict_iff' measurableSet_Ioo]
    have hnull : volume {θ ∈ Ioo (0 : ℝ) Real.pi | Real.sin ((n : ℝ) * θ) = 0} = 0 :=
      hfin.measure_zero volume
    have hae : ∀ᵐ θ ∂volume, θ ∉ {θ ∈ Ioo (0 : ℝ) Real.pi | Real.sin ((n : ℝ) * θ) = 0} :=
      compl_mem_ae_iff.mpr hnull
    filter_upwards [hae] with θ hθ hmem hsin0
    exact hθ ⟨hmem, hsin0⟩
  have houter_int : IntegrableOn (fun θ => ∫ h : ℝ, g θ h) (Ioo (0 : ℝ) Real.pi) := by
    have hmeas : AEStronglyMeasurable (fun θ => ∫ h : ℝ, g θ h)
        (volume.restrict (Ioo (0 : ℝ) Real.pi)) := by
      have hmeas0 : StronglyMeasurable (fun θ => ∫ h : ℝ, g₀ (θ, h)) :=
        hg₀_meas.stronglyMeasurable.integral_prod_right'
      refine hmeas0.aestronglyMeasurable.congr ?_
      filter_upwards [hsin_ae] with θ hsin
      exact integral_congr_ae (Eventually.of_forall fun h => by simp [g₀, hsin])
    refine (integrableOn_const (C := 2 * R * (n : ℝ)) (hs := measure_Ioo_lt_top.ne)).mono' hmeas ?_
    filter_upwards [hsin_ae] with θ hsin
    have hnn_int : 0 ≤ ∫ h : ℝ, g θ h := integral_nonneg (hg_nn θ hsin)
    rw [Real.norm_of_nonneg hnn_int]
    have hbound_int : Integrable ((Icc (-R) R).indicator (fun _ => (n : ℝ))) :=
      (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
    calc ∫ h : ℝ, g θ h
        ≤ ∫ h : ℝ, (Icc (-R) R).indicator (fun _ => (n : ℝ)) h := by
          refine integral_mono (hg_int θ hsin) hbound_int fun h => ?_
          by_cases hh : h ∈ Icc (-R) R
          · rw [indicator_of_mem hh]; exact hg_le θ hsin h
          · rw [indicator_of_notMem hh]
            have hgt : R < |h| := by
              rw [mem_Icc, not_and_or, not_le, not_le] at hh
              rcases hh with h1 | h2
              · rw [abs_of_neg (by linarith)]; linarith
              · rw [abs_of_pos (by linarith)]; linarith
            rw [hg_supp θ hsin h hgt]
      _ = ∫ _h in Icc (-R) R, (n : ℝ) := integral_indicator measurableSet_Icc
      _ = 2 * R * (n : ℝ) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
            ENNReal.toReal_ofReal (by linarith)]; ring
  have houter_nn : ∀ᵐ θ ∂(volume.restrict (Ioo (0 : ℝ) Real.pi)), 0 ≤ ∫ h : ℝ, g θ h := by
    filter_upwards [hsin_ae] with θ hsin
    exact integral_nonneg (hg_nn θ hsin)
  have hbox_int : ∫ _θ in Ioo (θ₀ - δ) (θ₀ + δ), (2 * δ) ≤
      ∫ θ in Ioo (θ₀ - δ) (θ₀ + δ), ∫ h : ℝ, g θ h :=
    setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
      (houter_int.mono_set hsub) measurableSet_Ioo hinner_ge
  have hbox_le : ∫ θ in Ioo (θ₀ - δ) (θ₀ + δ), ∫ h : ℝ, g θ h ≤
      ∫ θ in Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, g θ h :=
    setIntegral_mono_set houter_int houter_nn (Eventually.of_forall hsub)
  have hvol_box : ∫ _θ in Ioo (θ₀ - δ) (θ₀ + δ), (2 * δ) = 4 * δ ^ 2 := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith)]; ring
  change 2 * δ ^ 2 ≤ (1 / 2 : ℝ) * ∫ θ in Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, g θ h
  linarith

private lemma delta_pos_uniform {n : ℕ} (hn : 28 ≤ n) :
    ∃ c : ℝ, 0 < c ∧ ∀ F : ℂ[X], F.Monic → F.natDegree = n → F.coeff (n - 1) = 0 →
      (∀ x : ℂ, F.derivative.IsRoot x → (F.eval x).im = 0 ∧ |(F.eval x).re| ≤ 1) →
      (∃ x : ℂ, F.derivative.IsRoot x ∧ F.eval x = 1) →
      (∃ y : ℂ, F.derivative.IsRoot y ∧ F.eval y = -1) →
      c ≤ (1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((n : ℝ) -
        (({x : ℝ | (F.eval (Complex.exp ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ)) := by
  have hcov : ∀ a ∈ Kn n, ∃ δ : ℝ, 0 < δ ∧
      ∀ b ∈ ball a δ, 2 * δ ^ 2 ≤ (1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((n : ℝ) -
        (({x : ℝ | ((polyOf b).eval (Complex.exp ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ)) := by
    intro a ha
    obtain ⟨θ₀, hθ₀, hsin₀, hnot⟩ := exists_theta_not_splits hn ha
    obtain ⟨δ, hδ, hsub, hbox⟩ := not_splits_open (by omega) a θ₀ hθ₀ hsin₀ hnot
    refine ⟨δ, hδ, fun b hb => ?_⟩
    exact delta_ge_of_not_splits_box (by omega) (monic_polyOf (by omega) b)
      (natDegree_polyOf (by omega) b) hδ hsub (hbox b hb)
  have hcomp : IsCompact (Kn n) := isCompact_Kn (by omega)
  by_cases hemp : (Kn n).Nonempty
  · choose δ hδ_pos hδ_bound using fun a : Kn n => hcov a.1 a.2
    obtain ⟨t, ht_cov⟩ := hcomp.elim_finite_subcover (fun a : Kn n => ball a.1 (δ a))
      (fun a => isOpen_ball) (fun a ha => mem_iUnion.mpr ⟨⟨a, ha⟩, mem_ball_self (hδ_pos ⟨a, ha⟩)⟩)
    have ht_ne : t.Nonempty := by
      obtain ⟨a₀, ha₀⟩ := hemp
      obtain ⟨i, hi, _⟩ := mem_iUnion₂.mp (ht_cov ha₀)
      exact ⟨i, hi⟩
    set c : ℝ := t.inf' ht_ne (fun a => 2 * (δ a) ^ 2)
    have hc_pos : 0 < c := by
      obtain ⟨a, _, ha_eq⟩ := Finset.exists_mem_eq_inf' ht_ne (fun a => 2 * (δ a) ^ 2)
      dsimp [c]; rw [ha_eq]; positivity [hδ_pos a]
    refine ⟨c, hc_pos, fun F hFm hFd hFc hFre hp1 hm1 => ?_⟩
    have ha_mem : coeffsOf n F ∈ Kn n := by
      have heq : polyOf (coeffsOf n F) = F := polyOf_coeffsOf (by omega) hFm hFd hFc
      exact ⟨by simpa [heq] using hFre, by simpa [heq] using hp1, by simpa [heq] using hm1⟩
    obtain ⟨a, ha_t, hball⟩ := mem_iUnion₂.mp (ht_cov ha_mem)
    have hc_le : c ≤ 2 * (δ a) ^ 2 := Finset.inf'_le _ ha_t
    have heq : polyOf (coeffsOf n F) = F := polyOf_coeffsOf (by omega) hFm hFd hFc
    have hbound := hδ_bound a (coeffsOf n F) hball
    rw [heq] at hbound
    exact le_trans hc_le hbound
  · rw [Set.not_nonempty_iff_eq_empty] at hemp
    refine ⟨1, zero_lt_one, fun F hFm hFd hFc hFre hp1 hm1 => ?_⟩
    have ha_mem : coeffsOf n F ∈ Kn n := by
      have heq : polyOf (coeffsOf n F) = F := polyOf_coeffsOf (by omega) hFm hFd hFc
      exact ⟨by simpa [heq] using hFre, by simpa [heq] using hp1, by simpa [heq] using hm1⟩
    rw [hemp] at ha_mem
    exact False.elim ha_mem

end Helpers

/- ### Main reduction theorem -/

theorem main : H1 → H2 →
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro h1 h2 n hn
  obtain ⟨c, hc_pos, hdelta⟩ := delta_pos_uniform hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  set τ_max : ℝ := min (1 / (128 * (n : ℝ) ^ 2))
    (min (c / (128 * (n : ℝ) ^ 2)) ((c / (16 * (n : ℝ) ^ ((3 : ℝ) / 2))) ^ 2))
  have hτ_max_pos : 0 < τ_max := by positivity
  set d : ℝ := 2 * τ_max
  have hd_pos : 0 < d := by positivity
  have hd_le : d ≤ 1 / (64 * (n : ℝ) ^ 2) := by
    have hle : τ_max ≤ 1 / (128 * (n : ℝ) ^ 2) := min_le_left _ _
    calc d = 2 * τ_max := rfl
      _ ≤ 2 * (1 / (128 * (n : ℝ) ^ 2)) := by linarith
      _ = 1 / (64 * (n : ℝ) ^ 2) := by ring
  obtain ⟨ε, hε_pos, hcrit_close⟩ := crit_val_close_of_coeff_close (by omega : 2 ≤ n) hd_pos
  refine ⟨ε, hε_pos, fun p hpm hpd hpc hunit hclose => ?_⟩
  by_cases hmulti : ∃ x y : ℂ, p.derivative.IsRoot x ∧ p.derivative.IsRoot y ∧ p.eval x ≠ p.eval y
  · have hdiam : ∀ x y : ℂ, p.derivative.IsRoot x → p.derivative.IsRoot y →
        ‖p.eval x - p.eval y‖ ≤ d := by
      intro x y hx hy
      have hx' := hcrit_close p hpm hpd hpc hclose x hx
      have hy' := hcrit_close p hpm hpd hpc hclose y hy
      calc ‖p.eval x - p.eval y‖
          = ‖(p.eval x - (-1)) - (p.eval y - (-1))‖ := by ring_nf
        _ ≤ ‖p.eval x - (-1)‖ + ‖p.eval y - (-1)‖ := norm_sub_le _ _
        _ ≤ d / 2 + d / 2 := add_le_add hx' hy'
        _ = d := add_halves d
    obtain ⟨hp_ne_top, τ, F, P, σ, hτ_pos, hτ_le_d, hFm, hFd, hFc, hFre, hp1, hm1,
      hP0, hflow, hσ, hlen⟩ := h1 n hn d hd_pos hd_le p hpm hpd hunit hmulti hdiam
    have hτ_le_max : τ ≤ τ_max := by dsimp [d] at hτ_le_d; linarith
    have hτ_128 : τ ≤ 1 / (128 * (n : ℝ) ^ 2) := le_trans hτ_le_max (min_le_left _ _)
    have hcurv := h2 n hn τ F P σ hτ_pos hτ_128 hFm hFd hFc hFre hP0 hflow hσ
    rw [← hlen] at hcurv
    have hΔ : c ≤ (1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((n : ℝ) -
        (({x : ℝ | (F.eval (Complex.exp ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ)) :=
      hdelta F hFm hFd hFc hFre hp1 hm1
    have herr1 : 64 * (n : ℝ) ^ 2 * τ ≤ c / 2 := by
      have hτ_c : τ ≤ c / (128 * (n : ℝ) ^ 2) :=
        le_trans hτ_le_max (le_trans (min_le_right _ _) (min_le_left _ _))
      calc 64 * (n : ℝ) ^ 2 * τ
          ≤ 64 * (n : ℝ) ^ 2 * (c / (128 * (n : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hτ_c (by positivity)
        _ = c / 2 := by field_simp [hn_pos.ne']; ring
    have herr2 : 8 * (n : ℝ) ^ ((3 : ℝ) / 2) * τ ^ (1 - 1 / (n : ℝ)) ≤ c / 2 := by
      have hτ_le1 : τ ≤ 1 := by
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
        have h128 : (1 : ℝ) ≤ 128 * (n : ℝ) ^ 2 := by nlinarith
        exact le_trans hτ_128 ((div_le_one (by positivity)).mpr h128)
      have hexp : (1 / 2 : ℝ) ≤ 1 - 1 / (n : ℝ) := by
        have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
        have : 1 / (n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn2
        linarith
      have hrpow1 : τ ^ (1 - 1 / (n : ℝ)) ≤ τ ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hτ_pos hτ_le1 hexp
      have hτ_sq : τ ≤ (c / (16 * (n : ℝ) ^ ((3 : ℝ) / 2))) ^ 2 :=
        le_trans hτ_le_max (le_trans (min_le_right _ _) (min_le_right _ _))
      have hrpow2 : τ ^ (1 / 2 : ℝ) ≤ c / (16 * (n : ℝ) ^ ((3 : ℝ) / 2)) := by
        rw [← Real.sqrt_eq_rpow]
        exact Real.sqrt_le_iff.mpr ⟨by positivity, hτ_sq⟩
      calc 8 * (n : ℝ) ^ ((3 : ℝ) / 2) * τ ^ (1 - 1 / (n : ℝ))
          ≤ 8 * (n : ℝ) ^ ((3 : ℝ) / 2) * (c / (16 * (n : ℝ) ^ ((3 : ℝ) / 2))) :=
            mul_le_mul_of_nonneg_left (le_trans hrpow1 hrpow2) (by positivity)
        _ = c / 2 := by
            have hne : (n : ℝ) ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
            field_simp [hne]; ring
    have hgap_nn : 0 ≤ (2 * τ) ^ (-(1 / (n : ℝ))) *
        ((lemniscateLength (X ^ n - 1)).toReal - (lemniscateLength p).toReal) := by linarith
    have hfac_pos : 0 < (2 * τ) ^ (-(1 / (n : ℝ))) := Real.rpow_pos_of_pos (by positivity) _
    have htoReal : (lemniscateLength p).toReal ≤ (lemniscateLength (X ^ n - 1)).toReal := by
      have hsub := nonneg_of_mul_nonneg_right hgap_nn hfac_pos
      linarith
    by_cases htop : lemniscateLength (X ^ n - 1) = ⊤
    · rw [htop]; exact le_top
    · exact (ENNReal.toReal_le_toReal hp_ne_top htop).mp htoReal
  · push Not at hmulti
    -- Single critical value case: p = X ^ n + C v with ‖v‖ = 1
    have hp'_deg : p.derivative.natDegree = n - 1 := natDegree_derivative_of_monic (by omega) hpm hpd
    have hp'_ne : p.derivative ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hp'_deg; omega
    have hsp' : p.derivative.Splits := IsAlgClosed.splits p.derivative
    have hcard' : p.derivative.roots.card = n - 1 := by
      rw [← hsp'.natDegree_eq_card_roots, hp'_deg]
    have hne' : p.derivative.roots ≠ 0 := fun h0 => by rw [h0, Multiset.card_zero] at hcard'; omega
    obtain ⟨c₀, hc₀_mem⟩ := Multiset.exists_mem_of_ne_zero hne'
    have hc₀ : p.derivative.IsRoot c₀ := (mem_roots hp'_ne).mp hc₀_mem
    have hconst : ∀ c : ℂ, p.derivative.IsRoot c → p.eval c = p.eval c₀ :=
      fun c hc => hmulti c c₀ hc hc₀
    have hpeq : p = X ^ n + C (p.eval c₀) :=
      centered_monic_eq_X_pow_add_C_of_const_critVal (by omega) hpm hpd hpc (p.eval c₀) hconst
    rw [hpeq, lemniscateLength_X_pow_add_unit (by omega) (hunit c₀ hc₀)]

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
