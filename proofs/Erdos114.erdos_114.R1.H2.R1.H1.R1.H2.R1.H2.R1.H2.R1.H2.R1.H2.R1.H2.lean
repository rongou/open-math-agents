import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Direct proof of `OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2`:
degree-dependent lemniscate length bound for monic degree-`n` polynomials (`3 ≤ n`) with critical
values in `closedBall 0 1`, proved via critical-value compactness, centering, Cauchy's root bound,
and the local Hausdorff disk length bound (`16 * n * S`).
-/

namespace PolyBoundHelpers

open Polynomial MeasureTheory Set Filter Complex Erdos114 Metric
open scoped Real ENNReal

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
      apply Finset.sum_eq_zero
      intro x _
      have hne : k ≠ (x : ℕ) := by omega
      simp [hne]
    rw [if_pos hkn, hsum, add_zero, if_pos hkn]
  · by_cases hk : k < n - 1
    · have hsum : (∑ x : Fin (n - 1), if k = (x : ℕ) then a x else 0) = a ⟨k, hk⟩ := by
        rw [Finset.sum_eq_single ⟨k, hk⟩]
        · simp
        · intro x _ hx
          have hne : k ≠ (x : ℕ) := fun h => hx (Fin.ext h.symm)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [if_neg hkn, zero_add, hsum, if_neg hkn, dif_pos hk]
    · have hsum : (∑ x : Fin (n - 1), if k = (x : ℕ) then a x else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro x _
        have hne : k ≠ (x : ℕ) := by omega
        simp [hne]
      rw [if_neg hkn, zero_add, hsum, if_neg hkn, dif_neg hk]

private lemma natDegree_polyOf {n : ℕ} (hn : 2 ≤ n) (a : Fin (n - 1) → ℂ) :
    (polyOf a).natDegree = n := by
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [coeff_polyOf hn]
    have h1 : k ≠ n := by omega
    have h2 : ¬ k < n - 1 := by omega
    simp [h1, h2]
  · apply le_natDegree_of_ne_zero
    rw [coeff_polyOf hn]
    simp

private lemma monic_polyOf {n : ℕ} (hn : 2 ≤ n) (a : Fin (n - 1) → ℂ) :
    (polyOf a).Monic := by
  rw [Monic, leadingCoeff, natDegree_polyOf hn, coeff_polyOf hn]
  simp

private lemma coeff_sub_one_polyOf {n : ℕ} (hn : 2 ≤ n) (a : Fin (n - 1) → ℂ) :
    (polyOf a).coeff (n - 1) = 0 := by
  rw [coeff_polyOf hn]
  have h1 : n - 1 ≠ n := by omega
  simp [h1]

private lemma coeffsOf_polyOf {n : ℕ} (hn : 2 ≤ n) (a : Fin (n - 1) → ℂ) :
    coeffsOf n (polyOf a) = a := by
  ext j
  simp only [coeffsOf, coeff_polyOf hn]
  have h1 : (j : ℕ) ≠ n := by omega
  have h2 : (j : ℕ) < n - 1 := j.isLt
  simp [h1, h2]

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
    rw [hd, hcast]
    exact hne

private lemma coeff_X_sub_C_pow_sub_one (n : ℕ) (hn : 1 ≤ n) (ξ : ℂ) :
    ((X - C ξ) ^ n).coeff (n - 1) = -(n : ℂ) * ξ := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp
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
      rw [hih, hlead]
      push_cast
      ring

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
    rw [h1, ← hd]
    exact hsp.natDegree_eq_card_roots.symm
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
      rw [h0, ← hp'_deg]
      exact hsp'.natDegree_eq_card_roots.symm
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
    rw [hS, Finset.sum_singleton] at hsum_p
    exact hsum_p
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
  have hq_eq : q = X ^ n :=
    centered_monic_eq_X_pow_of_critVal_zero hn hq_monic hq_deg hq_c hq_cv
  exact sub_eq_iff_eq_add.mp hq_eq

private lemma tendsto_eval_polyOf {n : ℕ} {aseq : ℕ → Fin (n - 1) → ℂ} {a : Fin (n - 1) → ℂ}
    {cseq : ℕ → ℂ} {c : ℂ}
    (ha : Tendsto aseq atTop (nhds a)) (hc : Tendsto cseq atTop (nhds c)) :
    Tendsto (fun k => (polyOf (aseq k)).eval (cseq k)) atTop (nhds ((polyOf a).eval c)) := by
  have heval : ∀ b : Fin (n - 1) → ℂ, ∀ z : ℂ,
      (polyOf b).eval z = z ^ n + ∑ j : Fin (n - 1), b j * z ^ (j : ℕ) := by
    intro b z
    simp [polyOf, eval_finsetSum]
  simp_rw [heval]
  refine (hc.pow n).add (tendsto_finsetSum Finset.univ fun j _ => ?_)
  exact ((tendsto_pi_nhds.mp ha) j).mul (hc.pow (j : ℕ))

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
    have hexpr : ∀ b : Fin (n - 1) → ℂ, (g b).eval c =
        c ^ (n - 1) + ∑ j : Fin (n - 1), (n : ℂ)⁻¹ * b j * (j : ℂ) * c ^ ((j : ℕ) - 1) := by
      intro b
      simp only [g, polyOf, derivative_add, derivative_X_pow, derivative_sum, derivative_C_mul_X_pow,
        eval_mul, eval_C, eval_add, eval_pow, eval_X, eval_finsetSum, mul_add, Finset.mul_sum]
      congr 1
      · rw [← mul_assoc, inv_mul_cancel₀ hn0, one_mul]
      · refine Finset.sum_congr rfl fun j _ => ?_
        ring
    have hlim : Tendsto (fun k => (g (aseq k)).eval c) atTop (nhds ((g a).eval c)) := by
      simp_rw [hexpr]
      refine tendsto_const_nhds.add (tendsto_finsetSum Finset.univ fun j _ => ?_)
      exact (((tendsto_const_nhds.mul ((tendsto_pi_nhds.mp ha) j)).mul tendsto_const_nhds).mul
        tendsto_const_nhds)
    have hga0 : (g a).eval c = 0 := by simp [g, hc.eq_zero]
    rwa [hga0] at hlim
  have hex_root : ∀ k : ℕ, ∃ r : ℂ, (polyOf (aseq k)).derivative.IsRoot r ∧
      ‖c - r‖ ^ (n - 1) ≤ ‖(g (aseq k)).eval c‖ := by
    intro k
    have hsp : (g (aseq k)).Splits := IsAlgClosed.splits (g (aseq k))
    have hcard : (g (aseq k)).roots.card = n - 1 := by
      rw [← hsp.natDegree_eq_card_roots, hg_deg]
    have hne : (g (aseq k)).roots.toFinset.Nonempty := by
      rw [Multiset.toFinset_nonempty]
      intro hemp
      rw [hemp, Multiset.card_zero] at hcard
      omega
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
        congr 1
        refine Multiset.map_congr rfl fun z _ => ?_
        simp
      have hnorm_prod : ∀ s : Multiset ℂ,
          ‖(s.map (fun z => c - z)).prod‖ = (s.map (fun z => ‖c - z‖)).prod := by
        intro s
        refine Multiset.induction_on s (by simp) fun a s ih => ?_
        simp [ih]
      rw [hprod, hnorm_prod]
      have hstep : ∀ s : Multiset ℂ, (∀ z ∈ s, ‖c - r‖ ≤ ‖c - z‖) →
          ‖c - r‖ ^ s.card ≤ (s.map (fun z => ‖c - z‖)).prod := by
        intro s
        refine Multiset.induction_on s (by simp) fun a s ih hs => ?_
        rw [Multiset.card_cons, pow_succ, Multiset.map_cons, Multiset.prod_cons, mul_comm]
        exact mul_le_mul (hs a (Multiset.mem_cons_self a s))
          (ih fun z hz => hs z (Multiset.mem_cons_of_mem hz))
          (by positivity) (norm_nonneg _)
      have hle := hstep (g (aseq k)).roots fun z hz =>
        hr_min z (Multiset.mem_toFinset.mpr hz)
      simpa [hcard] using hle
  choose cseq hcseq_root hcseq_bound using hex_root
  refine ⟨cseq, hcseq_root, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm_tend : Tendsto (fun k => ‖(g (aseq k)).eval c‖ ^ (1 / ((n - 1 : ℕ) : ℝ)))
      atTop (nhds 0) := by
    have h0 : Tendsto (fun k => ‖(g (aseq k)).eval c‖) atTop (nhds 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp hg_eval_tend
    have hpos : (0 : ℝ) < 1 / ((n - 1 : ℕ) : ℝ) := by
      have : 0 < n - 1 := by omega
      positivity
    have h := h0.rpow_const (p := 1 / ((n - 1 : ℕ) : ℝ)) (Or.inr hpos.le)
    rwa [Real.zero_rpow hpos.ne'] at h
  refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) hnorm_tend
  rw [norm_sub_rev]
  have h1 := Real.rpow_le_rpow (pow_nonneg (norm_nonneg _) _) (hcseq_bound k)
    (by positivity : (0 : ℝ) ≤ 1 / ((n - 1 : ℕ) : ℝ))
  rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)] at h1
  have hne0 : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rwa [mul_one_div_cancel hne0, Real.rpow_one] at h1

private lemma exists_coeff_bound_of_critVal_bound {n : ℕ} (hn : 2 ≤ n) {M : ℝ} (hM : 0 ≤ M) :
    ∃ R : ℝ, 0 < R ∧ ∀ a : Fin (n - 1) → ℂ,
      (∀ c : ℂ, (polyOf a).derivative.IsRoot c → ‖(polyOf a).eval c‖ ≤ M) → ‖a‖ ≤ R := by
  by_contra hcontra
  push Not at hcontra
  have hseq : ∀ k : ℕ, ∃ a : Fin (n - 1) → ℂ,
      (∀ c : ℂ, (polyOf a).derivative.IsRoot c → ‖(polyOf a).eval c‖ ≤ M) ∧
      ((k + 1 : ℕ) : ℝ) ^ n < ‖a‖ := fun k => hcontra (((k + 1 : ℕ) : ℝ) ^ n) (by positivity)
  choose aseq ha_cv ha_norm using hseq
  have hne : (Finset.univ : Finset (Fin (n - 1))).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let Kseq : ℕ → ℝ := fun k =>
    Finset.univ.sup' hne (fun j : Fin (n - 1) => ‖aseq k j‖ ^ (1 / ((n - (j : ℕ) : ℕ) : ℝ)))
  have hK_gt : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) < Kseq k := by
    intro k
    have hex : ∃ j : Fin (n - 1), ((k + 1 : ℕ) : ℝ) ^ n < ‖aseq k j‖ := by
      by_contra hall
      push Not at hall
      have hle : ‖aseq k‖ ≤ ((k + 1 : ℕ) : ℝ) ^ n :=
        (pi_norm_le_iff_of_nonneg (by positivity)).mpr hall
      linarith [ha_norm k]
    obtain ⟨j, hj⟩ := hex
    have hj_le : ‖aseq k j‖ ^ (1 / ((n - (j : ℕ) : ℕ) : ℝ)) ≤ Kseq k :=
      Finset.le_sup' (fun j : Fin (n - 1) => ‖aseq k j‖ ^ (1 / ((n - (j : ℕ) : ℕ) : ℝ)))
        (Finset.mem_univ j)
    have hpos_k : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
    have hpow_le : ((k + 1 : ℕ) : ℝ) ^ (n - (j : ℕ)) ≤ ((k + 1 : ℕ) : ℝ) ^ n :=
      pow_le_pow_right₀ hpos_k (Nat.sub_le n j)
    have hlt_j : ((k + 1 : ℕ) : ℝ) ^ (n - (j : ℕ)) < ‖aseq k j‖ := lt_of_le_of_lt hpow_le hj
    have hexp_pos : (0 : ℝ) < 1 / ((n - (j : ℕ) : ℕ) : ℝ) := by
      have : 0 < n - (j : ℕ) := by omega
      positivity
    have hpow_lt := Real.rpow_lt_rpow (by positivity) hlt_j hexp_pos
    have hsimp : (((k + 1 : ℕ) : ℝ) ^ (n - (j : ℕ))) ^ (1 / ((n - (j : ℕ) : ℕ) : ℝ)) =
        ((k + 1 : ℕ) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      have hne0 : ((n - (j : ℕ) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [mul_one_div_cancel hne0, Real.rpow_one]
    rw [hsimp] at hpow_lt
    exact lt_of_lt_of_le hpow_lt hj_le
  have hK_pos : ∀ k : ℕ, 0 < Kseq k := fun k => lt_trans (by positivity) (hK_gt k)
  let bseq : ℕ → Fin (n - 1) → ℂ := fun k j =>
    (((Kseq k ^ (n - (j : ℕ)))⁻¹ : ℝ) : ℂ) * aseq k j
  have hb_sphere : ∀ k : ℕ, bseq k ∈ Metric.sphere (0 : Fin (n - 1) → ℂ) 1 := by
    intro k
    rw [mem_sphere_zero_iff_norm]
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro j
      simp only [bseq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (pow_pos (hK_pos k) _))]
      have hj_le : ‖aseq k j‖ ^ (1 / ((n - (j : ℕ) : ℕ) : ℝ)) ≤ Kseq k :=
        Finset.le_sup' (fun j : Fin (n - 1) => ‖aseq k j‖ ^ (1 / ((n - (j : ℕ) : ℕ) : ℝ)))
          (Finset.mem_univ j)
      have hpow : ‖aseq k j‖ ≤ Kseq k ^ (n - (j : ℕ)) := by
        have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hj_le
          (Nat.cast_nonneg (n - (j : ℕ)))
        rw [← Real.rpow_mul (norm_nonneg _), Real.rpow_natCast] at h1
        have hne0 : ((n - (j : ℕ) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rwa [one_div_mul_cancel hne0, Real.rpow_one] at h1
      rw [inv_mul_le_iff₀ (pow_pos (hK_pos k) _), mul_one]
      exact hpow
    · obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' hne
        (fun j : Fin (n - 1) => ‖aseq k j‖ ^ (1 / ((n - (j : ℕ) : ℕ) : ℝ)))
      have hnorm_j0 : ‖bseq k j₀‖ = 1 := by
        simp only [bseq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr (pow_pos (hK_pos k) _))]
        have hpow : ‖aseq k j₀‖ = Kseq k ^ (n - (j₀ : ℕ)) := by
          have h1 : (‖aseq k j₀‖ ^ (1 / ((n - (j₀ : ℕ) : ℕ) : ℝ))) ^ ((n - (j₀ : ℕ) : ℕ) : ℝ) =
              Kseq k ^ ((n - (j₀ : ℕ) : ℕ) : ℝ) := by rw [← hj₀]
          rw [← Real.rpow_mul (norm_nonneg _), Real.rpow_natCast] at h1
          have hne0 : ((n - (j₀ : ℕ) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          rwa [one_div_mul_cancel hne0, Real.rpow_one] at h1
        rw [hpow, inv_mul_cancel₀ (ne_of_gt (pow_pos (hK_pos k) _))]
      rw [← hnorm_j0]
      exact norm_le_pi_norm (bseq k) j₀
  obtain ⟨b, hb_mem, φ, hφ_mono, hφ_tend⟩ :=
    (isCompact_sphere (0 : Fin (n - 1) → ℂ) 1).tendsto_subseq hb_sphere
  have hb_cv : ∀ k : ℕ, ∀ c : ℂ, (polyOf (bseq k)).derivative.IsRoot c →
      ‖(polyOf (bseq k)).eval c‖ ≤ (Kseq k ^ n)⁻¹ * M := by
    intro k c hc
    have hK0 : (Kseq k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hK_pos k))
    have hscale_eval : ∀ z : ℂ, (polyOf (bseq k)).eval z =
        ((Kseq k : ℂ) ^ n)⁻¹ * (polyOf (aseq k)).eval ((Kseq k : ℂ) * z) := by
      intro z
      simp only [polyOf, eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C,
        mul_pow, mul_add, Finset.mul_sum]
      congr 1
      · rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero n hK0), one_mul]
      · refine Finset.sum_congr rfl fun j _ => ?_
        simp only [bseq, Complex.ofReal_inv, Complex.ofReal_pow]
        have hpow : (Kseq k : ℂ) ^ n = (Kseq k : ℂ) ^ (n - (j : ℕ)) * (Kseq k : ℂ) ^ (j : ℕ) := by
          rw [← pow_add, Nat.sub_add_cancel (by omega : (j : ℕ) ≤ n)]
        rw [hpow]
        field_simp [hK0]
    have hscale_poly : polyOf (bseq k) =
        C (((Kseq k : ℂ) ^ n)⁻¹) * (polyOf (aseq k)).comp (C (Kseq k : ℂ) * X) := by
      apply Polynomial.funext
      intro z
      simp only [eval_mul, eval_C, eval_comp, eval_X]
      exact hscale_eval z
    have hder : (polyOf (bseq k)).derivative =
        C (((Kseq k : ℂ) ^ n)⁻¹ * (Kseq k : ℂ)) *
          (polyOf (aseq k)).derivative.comp (C (Kseq k : ℂ) * X) := by
      rw [hscale_poly, derivative_C_mul, derivative_comp, derivative_C_mul_X, map_mul]
      ring
    have hroot : (polyOf (aseq k)).derivative.IsRoot ((Kseq k : ℂ) * c) := by
      have h1 : (polyOf (bseq k)).derivative.eval c = 0 := hc
      rw [hder, eval_mul, eval_C, eval_comp, eval_mul, eval_C, eval_X] at h1
      exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero (inv_ne_zero (pow_ne_zero n hK0)) hK0)
    rw [hscale_eval c, norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hK_pos k)]
    exact mul_le_mul_of_nonneg_left (ha_cv k _ hroot) (inv_nonneg.mpr (pow_nonneg (hK_pos k).le n))
  have hb_cv0 : ∀ c : ℂ, (polyOf b).derivative.IsRoot c → (polyOf b).eval c = 0 := by
    intro c hc
    obtain ⟨cseq, hcseq_root, hcseq_tend⟩ := exists_deriv_root_tendsto hn hφ_tend hc
    have heval_tend : Tendsto (fun k => ‖(polyOf (bseq (φ k))).eval (cseq k)‖)
        atTop (nhds ‖(polyOf b).eval c‖) :=
      (tendsto_eval_polyOf hφ_tend hcseq_tend).norm
    have hbound : ∀ k, ‖(polyOf (bseq (φ k))).eval (cseq k)‖ ≤
        (((φ k + 1 : ℕ) : ℝ) ^ n)⁻¹ * M := by
      intro k
      refine le_trans (hb_cv (φ k) (cseq k) (hcseq_root k)) ?_
      exact mul_le_mul_of_nonneg_right
        (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (hK_gt (φ k)).le n)) hM
    have h0 : Tendsto (fun k : ℕ => (((φ k + 1 : ℕ) : ℝ) ^ n)⁻¹ * M) atTop (nhds 0) := by
      have h1 : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ)⁻¹) atTop (nhds 0) := by
        simpa [one_div, Nat.cast_add, Nat.cast_one] using
          tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have h2 := ((h1.comp hφ_mono.tendsto_atTop).pow n).mul_const M
      rw [zero_pow (by omega : n ≠ 0), zero_mul] at h2
      simpa [inv_pow] using h2
    have hle0 : ‖(polyOf b).eval c‖ ≤ 0 := le_of_tendsto_of_tendsto' heval_tend h0 hbound
    exact norm_le_zero_iff.mp hle0
  have hb_Xn : polyOf b = X ^ n :=
    centered_monic_eq_X_pow_of_critVal_zero hn (monic_polyOf hn b) (natDegree_polyOf hn b)
      (coeff_sub_one_polyOf hn b) hb_cv0
  have hb_zero : b = 0 := by
    rw [← coeffsOf_polyOf hn b, hb_Xn]
    ext j
    simp only [coeffsOf, coeff_X_pow, Pi.zero_apply]
    have hne' : (j : ℕ) ≠ n := by omega
    simp [hne']
  rw [mem_sphere_zero_iff_norm, hb_zero, norm_zero] at hb_mem
  norm_num at hb_mem

private lemma exists_centered_same_critVals_and_length {n : ℕ} (hn : 2 ≤ n) {p : ℂ[X]}
    (hm : p.Monic) (hd : p.natDegree = n) :
    ∃ p_c : ℂ[X], p_c.Monic ∧ p_c.natDegree = n ∧ p_c.coeff (n - 1) = 0 ∧
      lemniscateLength p_c = lemniscateLength p ∧
      (∀ y, p_c.derivative.IsRoot y → ∃ x, p.derivative.IsRoot x ∧ p_c.eval y = p.eval x) := by
  let c : ℂ := -p.coeff (n - 1) / (n : ℂ)
  let p_c : ℂ[X] := p.comp (X + C c)
  have hXc_monic : (X + C c).Monic := monic_X_add_C c
  have hXc_deg : (X + C c).natDegree = 1 := natDegree_X_add_C c
  have hpc_deg : p_c.natDegree = n := by
    rw [natDegree_comp, hd, hXc_deg, mul_one]
  have hpc_monic : p_c.Monic := by
    rw [Monic, leadingCoeff_comp (by rw [hXc_deg]; exact one_ne_zero), hm.leadingCoeff, one_mul,
      hXc_monic.leadingCoeff, one_pow]
  have hpc_coeff : p_c.coeff (n - 1) = 0 := by
    have hsum_coeff : p_c.coeff (n - 1) = p.coeff (n - 1) + (n : ℂ) * c := by
      have hp_eq : p = ∑ k ∈ Finset.range (n + 1), C (p.coeff k) * X ^ k := by
        rw [← hd]; exact as_sum_range_C_mul_X_pow p
      have hpc_eq : p_c = ∑ k ∈ Finset.range (n + 1), C (p.coeff k) * (X + C c) ^ k := by
        conv_lhs => rw [show p_c = p.comp (X + C c) from rfl, hp_eq]
        simp [sum_comp, mul_comp, pow_comp]
      rw [hpc_eq, finsetSum_coeff]
      simp_rw [coeff_C_mul]
      have hsplit : Finset.range (n + 1) =
          insert n (insert (n - 1) (Finset.range (n - 1))) := by
        have h1 : Finset.range (n + 1) = insert n (Finset.range n) := Finset.range_add_one
        have h2 : Finset.range n = insert (n - 1) (Finset.range (n - 1)) := by
          conv_lhs => rw [show n = (n - 1) + 1 by omega]
          exact Finset.range_add_one
        rw [h1, h2]
      rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]
      have hrest : ∑ x ∈ Finset.range (n - 1), p.coeff x * ((X + C c) ^ x).coeff (n - 1) = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        rw [Finset.mem_range] at hx
        have hdeg_lt : ((X + C c) ^ x).natDegree < n - 1 := by
          rw [natDegree_pow, natDegree_X_add_C, mul_one]; exact hx
        rw [coeff_eq_zero_of_natDegree_lt hdeg_lt, mul_zero]
      rw [hrest, add_zero]
      have hlead_p : p.coeff n = 1 := by rw [← hd, ← leadingCoeff, hm.leadingCoeff]
      have hXc_sub : ((X + C c) ^ n).coeff (n - 1) = (n : ℂ) * c := by
        have h := coeff_X_sub_C_pow_sub_one n (by omega) (-c)
        simpa [sub_neg_eq_add] using h
      have hXc_top : ((X + C c) ^ (n - 1)).coeff (n - 1) = 1 := by
        have hm' : ((X + C c) ^ (n - 1)).Monic := (monic_X_add_C c).pow (n - 1)
        have hd' : ((X + C c) ^ (n - 1)).natDegree = n - 1 := by
          rw [natDegree_pow, natDegree_X_add_C, mul_one]
        simpa [hd'] using hm'.coeff_natDegree
      rw [hlead_p, one_mul, hXc_sub, hXc_top, mul_one, add_comm]
    rw [hsum_coeff]
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [c]
    field_simp [hn0]
    ring
  have hpc_len : lemniscateLength p_c = lemniscateLength p := by
    let e : ℂ ≃ᵢ ℂ := IsometryEquiv.addRight c
    have hset : lemniscate p_c = e ⁻¹' lemniscate p := by
      ext z
      change ‖p_c.eval z‖ = 1 ↔ ‖p.eval (z + c)‖ = 1
      simp [p_c, eval_comp]
    rw [lemniscateLength, lemniscateLength, hset, e.hausdorffMeasure_preimage]
  refine ⟨p_c, hpc_monic, hpc_deg, hpc_coeff, hpc_len, fun y hy => ?_⟩
  refine ⟨y + c, ?_, by simp [p_c, eval_comp]⟩
  have hder : p_c.derivative = p.derivative.comp (X + C c) := by
    simp [p_c, derivative_comp]
  rw [hder] at hy
  simpa [IsRoot, eval_comp] using hy

private lemma lemniscate_norm_le {p : ℂ[X]} (hp : p.Monic) (hdeg : 1 ≤ p.natDegree)
    {z : ℂ} (hz : z ∈ Erdos114.lemniscate p) :
    ‖z‖ ≤ 2 + ∑ k ∈ Finset.range p.natDegree, ‖p.coeff k‖ := by
  set n := p.natDegree
  set S := ∑ k ∈ Finset.range n, ‖p.coeff k‖
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => norm_nonneg _
  by_contra hgt
  push Not at hgt
  have hz1 : 1 ≤ ‖z‖ := by linarith
  have hz_pos : 0 < ‖z‖ := by linarith
  have hsum : p.eval z = z ^ n + ∑ k ∈ Finset.range n, p.coeff k * z ^ k := by
    have h := congr_arg (Polynomial.eval z) hp.as_sum
    simpa [n, Polynomial.eval_finsetSum] using h
  have hle : ‖z ^ n‖ ≤ ‖p.eval z‖ + ∑ k ∈ Finset.range n, ‖p.coeff k * z ^ k‖ := by
    calc ‖z ^ n‖
        = ‖p.eval z - ∑ k ∈ Finset.range n, p.coeff k * z ^ k‖ := by rw [hsum, add_sub_cancel_right]
      _ ≤ ‖p.eval z‖ + ‖∑ k ∈ Finset.range n, p.coeff k * z ^ k‖ := norm_sub_le _ _
      _ ≤ ‖p.eval z‖ + ∑ k ∈ Finset.range n, ‖p.coeff k * z ^ k‖ := by
          gcongr
          exact norm_sum_le _ _
  have hterm : ∑ k ∈ Finset.range n, ‖p.coeff k * z ^ k‖ ≤ S * ‖z‖ ^ (n - 1) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [norm_mul, norm_pow]
    have hkn : k ≤ n - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hk)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 hkn) (norm_nonneg _)
  have h1 : (1 : ℝ) ≤ ‖z‖ ^ (n - 1) := one_le_pow₀ hz1
  have hp1 : ‖p.eval z‖ = 1 := hz
  rw [norm_pow, hp1] at hle
  have hpow : ‖z‖ ^ n = ‖z‖ * ‖z‖ ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm]
  have hpow_pos : 0 < ‖z‖ ^ (n - 1) := pow_pos hz_pos _
  nlinarith

end PolyBoundHelpers

namespace DiskLengthHelpers

open Set Topology Polynomial Metric Filter Erdos114 MeasureTheory
open scoped ENNReal NNReal BigOperators

theorem ncard_level_line {p : ℂ[X]} {a b : ℂ}
    (hp : 0 < p.natDegree) (hb : b ≠ 0) :
    {t : ℝ | ‖p.eval (a + (t : ℂ) * b)‖ = 1}.ncard ≤ 2 * p.natDegree := by
  let q := p.comp (C b * X + C a)
  let c := starRingEnd ℂ
  let f := q * q.map c - 1
  have hq : q.natDegree = p.natDegree := by
    simp [q, natDegree_comp, natDegree_C_mul_X _ hb]
  have hq' : (q.map c).natDegree = q.natDegree :=
    natDegree_map_eq_of_injective c.injective q
  have hq₀ : q ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hq
    omega
  have hqc₀ : q.map c ≠ 0 := by
    intro h
    rw [h, natDegree_zero, hq] at hq'
    omega
  have hf : f.natDegree = 2 * p.natDegree := by
    dsimp [f]
    rw [← C_1, natDegree_sub_C, natDegree_mul hq₀ hqc₀, hq', hq]
    omega
  have hf₀ : f ≠ 0 := by
    intro he
    rw [he, natDegree_zero] at hf
    omega
  let S : Set ℝ := {t | ‖p.eval (a + (t : ℂ) * b)‖ = 1}
  have hMaps (t : ℝ) (ht : t ∈ S) : (t : ℂ) ∈ (f.roots.toFinset : Set ℂ) := by
    apply Finset.mem_coe.mpr
    rw [Multiset.mem_toFinset, mem_roots hf₀]
    change f.eval (t : ℂ) = 0
    have htEval : q.eval (t : ℂ) = p.eval (a + (t : ℂ) * b) := by
      simp [q, eval_comp, mul_comm b, add_comm a]
    have hc : c (t : ℂ) = (t : ℂ) := Complex.conj_ofReal t
    have hqEval : (q.map c).eval (t : ℂ) = c (q.eval (t : ℂ)) := by
      simpa only [hc] using eval_map_apply (p := q) (f := c) (t : ℂ)
    change ‖p.eval (a + (t : ℂ) * b)‖ = 1 at ht
    simp only [f, eval_sub, eval_mul, eval_one, hqEval]
    change q.eval (t : ℂ) * (starRingEnd ℂ) (q.eval (t : ℂ)) - 1 = 0
    rw [Complex.mul_conj, ← Complex.sq_norm, htEval, ht]
    norm_num
  calc
    S.ncard ≤ (f.roots.toFinset : Set ℂ).ncard :=
      ncard_le_ncard_of_injOn (fun t : ℝ => (t : ℂ)) hMaps Complex.ofReal_injective.injOn
        f.roots.toFinset.finite_toSet
    _ = f.roots.toFinset.card := ncard_coe_finset _
    _ ≤ f.roots.card := Multiset.toFinset_card_le _
    _ ≤ f.natDegree := card_roots' _
    _ = 2 * p.natDegree := hf


lemma unit_circle_re_sub {u₁ u₂ : ℂ} (h₁ : ‖u₁‖ = 1) (h₂ : ‖u₂‖ = 1) :
    2 * ((starRingEnd ℂ u₁) * (u₁ - u₂)).re = ‖u₁ - u₂‖ ^ 2 := by
  have n₁ : u₁.re * u₁.re + u₁.im * u₁.im = 1 := by
    have := congrArg (· ^ 2) h₁
    simpa [Complex.sq_norm, Complex.normSq_apply] using this
  have n₂ : u₂.re * u₂.re + u₂.im * u₂.im = 1 := by
    have := congrArg (· ^ 2) h₂
    simpa [Complex.sq_norm, Complex.normSq_apply] using this
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im]
  linear_combination n₁ - n₂

lemma norm_le_two_abs_re_of_im_bound (h : ℂ) (him : |h.im| ≤ |h.re| + (1 / 4 : ℝ) * ‖h‖) :
    ‖h‖ ≤ 2 * |h.re| := by
  by_contra! hlt
  have hpos : 0 < ‖h‖ := lt_of_le_of_lt (by positivity) hlt
  have hre : |h.re| < (1 / 2 : ℝ) * ‖h‖ := by linarith
  have him' : |h.im| < (3 / 4 : ℝ) * ‖h‖ := by linarith
  have hsq : ‖h‖ ^ 2 = |h.re| ^ 2 + |h.im| ^ 2 := by
    rw [sq_abs, sq_abs, Complex.sq_norm, Complex.normSq_apply]
    ring
  have hre_sq : |h.re| ^ 2 < (1 / 4 : ℝ) * ‖h‖ ^ 2 := by nlinarith [abs_nonneg h.re]
  have him_sq : |h.im| ^ 2 < (9 / 16 : ℝ) * ‖h‖ ^ 2 := by nlinarith [abs_nonneg h.im]
  linarith [sq_nonneg ‖h‖]

lemma local_re_antilipschitz (p : ℂ[X]) {z₀ : ℂ} (hz₀ : z₀ ∈ lemniscate p)
    (hw_le : |(starRingEnd ℂ (p.eval z₀) * p.derivative.eval z₀).re| ≤
      |(starRingEnd ℂ (p.eval z₀) * p.derivative.eval z₀).im|)
    (hw_ne : (starRingEnd ℂ (p.eval z₀) * p.derivative.eval z₀).im ≠ 0) :
    ∃ δ > 0, ∀ z₁ ∈ lemniscate p ∩ closedBall z₀ δ, ∀ z₂ ∈ lemniscate p ∩ closedBall z₀ δ,
      ‖z₁ - z₂‖ ≤ 2 * |(z₁ - z₂).re| := by
  let w₀ := p.eval z₀
  let d₀ := p.derivative.eval z₀
  let w := starRingEnd ℂ w₀ * d₀
  have hw₀_norm : ‖w₀‖ = 1 := hz₀
  have hwm_pos : 0 < |w.im| := abs_pos.mpr hw_ne
  have hd_pos : 0 < ‖d₀‖ := by
    have : 0 < ‖w‖ := lt_of_lt_of_le hwm_pos (Complex.abs_im_le_norm w)
    simpa [w, norm_mul, hw₀_norm] using this
  let ε := |w.im| / 8
  have hε : 0 < ε := by positivity
  have hderiv := (p.hasStrictDerivAt z₀).isLittleO.bound hε
  rw [Metric.eventually_nhds_iff] at hderiv
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hderiv
  let η := |w.im| / (16 * (‖d₀‖ + ε))
  have hη : 0 < η := by positivity
  have hcont : ContinuousAt (fun z => p.eval z) z₀ := p.continuous.continuousAt
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp hcont η hη
  refine ⟨min δ₁ δ₂ / 2, by positivity, ?_⟩
  intro z₁ ⟨hz₁L, hz₁B⟩ z₂ ⟨hz₂L, hz₂B⟩
  have hz₁_d₁ : dist z₁ z₀ < δ₁ :=
    lt_of_le_of_lt (mem_closedBall.mp hz₁B) (by linarith [min_le_left δ₁ δ₂])
  have hz₂_d₁ : dist z₂ z₀ < δ₁ :=
    lt_of_le_of_lt (mem_closedBall.mp hz₂B) (by linarith [min_le_left δ₁ δ₂])
  have hz₁_d₂ : dist z₁ z₀ < δ₂ :=
    lt_of_le_of_lt (mem_closedBall.mp hz₁B) (by linarith [min_le_right δ₁ δ₂])
  have hz₂_d₂ : dist z₂ z₀ < δ₂ :=
    lt_of_le_of_lt (mem_closedBall.mp hz₂B) (by linarith [min_le_right δ₁ δ₂])
  have hpair : dist (z₁, z₂) (z₀, z₀) < δ₁ := by
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨hz₁_d₁, hz₂_d₁⟩
  have hlin : ‖p.eval z₁ - p.eval z₂ - d₀ * (z₁ - z₂)‖ ≤ ε * ‖z₁ - z₂‖ := by
    simpa [d₀, mul_comm] using hδ₁ hpair
  let u₁ := p.eval z₁
  let u₂ := p.eval z₂
  let h := z₁ - z₂
  have hu_diff : ‖u₁ - u₂‖ ≤ (‖d₀‖ + ε) * ‖h‖ := by
    calc ‖u₁ - u₂‖ = ‖(u₁ - u₂ - d₀ * h) + d₀ * h‖ := by ring_nf
      _ ≤ ‖u₁ - u₂ - d₀ * h‖ + ‖d₀ * h‖ := norm_add_le _ _
      _ ≤ ε * ‖h‖ + ‖d₀‖ * ‖h‖ := by rw [norm_mul]; linarith
      _ = (‖d₀‖ + ε) * ‖h‖ := by ring
  have hu₁_near : ‖u₁ - w₀‖ < η := by simpa [u₁, w₀, dist_eq_norm] using hδ₂ hz₁_d₂
  have hu₂_near : ‖u₂ - w₀‖ < η := by simpa [u₂, w₀, dist_eq_norm] using hδ₂ hz₂_d₂
  have hu₁₂_small : ‖u₁ - u₂‖ ≤ 2 * η := by
    calc ‖u₁ - u₂‖ = ‖(u₁ - w₀) - (u₂ - w₀)‖ := by ring_nf
      _ ≤ ‖u₁ - w₀‖ + ‖u₂ - w₀‖ := norm_sub_le _ _
      _ ≤ η + η := by linarith
      _ = 2 * η := by ring
  have hcircle : 2 * ((starRingEnd ℂ u₁) * (u₁ - u₂)).re = ‖u₁ - u₂‖ ^ 2 :=
    unit_circle_re_sub hz₁L hz₂L
  have hre_u : |((starRingEnd ℂ w₀) * (u₁ - u₂)).re| ≤ (|w.im| / 8) * ‖h‖ := by
    have hsplit : ((starRingEnd ℂ w₀) * (u₁ - u₂)).re =
        ((starRingEnd ℂ u₁) * (u₁ - u₂)).re + ((starRingEnd ℂ (w₀ - u₁)) * (u₁ - u₂)).re := by
      rw [← Complex.add_re, ← add_mul, ← map_add]
      congr 2
      ring
    have h1 : |((starRingEnd ℂ u₁) * (u₁ - u₂)).re| ≤ η * ‖u₁ - u₂‖ := by
      have hnonneg : 0 ≤ ((starRingEnd ℂ u₁) * (u₁ - u₂)).re := by linarith [sq_nonneg ‖u₁ - u₂‖]
      rw [abs_of_nonneg hnonneg]
      nlinarith [norm_nonneg (u₁ - u₂)]
    have h2 : |((starRingEnd ℂ (w₀ - u₁)) * (u₁ - u₂)).re| ≤ η * ‖u₁ - u₂‖ := by
      calc |((starRingEnd ℂ (w₀ - u₁)) * (u₁ - u₂)).re|
          ≤ ‖(starRingEnd ℂ (w₀ - u₁)) * (u₁ - u₂)‖ := Complex.abs_re_le_norm _
        _ = ‖u₁ - w₀‖ * ‖u₁ - u₂‖ := by rw [norm_mul, RCLike.norm_conj, norm_sub_rev]
        _ ≤ η * ‖u₁ - u₂‖ := mul_le_mul_of_nonneg_right hu₁_near.le (norm_nonneg _)
    have h3 : |((starRingEnd ℂ w₀) * (u₁ - u₂)).re| ≤ 2 * η * ‖u₁ - u₂‖ := by
      rw [hsplit]
      linarith [abs_add_le ((starRingEnd ℂ u₁) * (u₁ - u₂)).re
        ((starRingEnd ℂ (w₀ - u₁)) * (u₁ - u₂)).re]
    have h5 : 2 * η * (‖d₀‖ + ε) = |w.im| / 8 := by
      dsimp [η]
      field_simp [ne_of_gt (add_pos hd_pos hε)]
      ring
    calc |((starRingEnd ℂ w₀) * (u₁ - u₂)).re|
        ≤ 2 * η * ‖u₁ - u₂‖ := h3
      _ ≤ 2 * η * ((‖d₀‖ + ε) * ‖h‖) := mul_le_mul_of_nonneg_left hu_diff (by positivity)
      _ = (2 * η * (‖d₀‖ + ε)) * ‖h‖ := by ring
      _ = (|w.im| / 8) * ‖h‖ := by rw [h5]
  have hre_err : |((starRingEnd ℂ w₀) * (u₁ - u₂ - d₀ * h)).re| ≤ (|w.im| / 8) * ‖h‖ := by
    calc |((starRingEnd ℂ w₀) * (u₁ - u₂ - d₀ * h)).re|
        ≤ ‖(starRingEnd ℂ w₀) * (u₁ - u₂ - d₀ * h)‖ := Complex.abs_re_le_norm _
      _ = ‖w₀‖ * ‖u₁ - u₂ - d₀ * h‖ := by rw [norm_mul, RCLike.norm_conj]
      _ ≤ 1 * (ε * ‖h‖) := by rw [hw₀_norm]; linarith
      _ = (|w.im| / 8) * ‖h‖ := by dsimp [ε]; ring
  have hre_wh : |(w * h).re| ≤ (|w.im| / 4) * ‖h‖ := by
    have hid : (w * h).re = ((starRingEnd ℂ w₀) * (u₁ - u₂)).re -
        ((starRingEnd ℂ w₀) * (u₁ - u₂ - d₀ * h)).re := by
      dsimp [w]
      rw [← Complex.sub_re]
      congr 1
      ring
    rw [hid]
    linarith [abs_sub ((starRingEnd ℂ w₀) * (u₁ - u₂)).re
      ((starRingEnd ℂ w₀) * (u₁ - u₂ - d₀ * h)).re]
  have him_bd : |h.im| ≤ |h.re| + (1 / 4 : ℝ) * ‖h‖ := by
    have hexp : (w * h).re = w.re * h.re - w.im * h.im := Complex.mul_re w h
    have htri : |w.im| * |h.im| ≤ |w.re| * |h.re| + |(w * h).re| := by
      calc |w.im| * |h.im| = |w.im * h.im| := (abs_mul _ _).symm
        _ = |w.re * h.re - (w * h).re| := by rw [hexp]; ring_nf
        _ ≤ |w.re * h.re| + |(w * h).re| := abs_sub _ _
        _ = |w.re| * |h.re| + |(w * h).re| := by rw [abs_mul]
    have htri2 : |w.im| * |h.im| ≤ |w.im| * |h.re| + (|w.im| / 4) * ‖h‖ := by
      nlinarith [abs_nonneg h.re]
    nlinarith [hwm_pos]
  exact norm_le_two_abs_re_of_im_bound h him_bd



lemma measurableSet_re_sdiff_compact {C D : Set ℂ} (hC : IsCompact C) (hD : IsCompact D) :
    MeasurableSet (Complex.re '' (C \ D)) := by
  by_cases hne : D.Nonempty
  · have hEq : C \ D = ⋃ m : ℕ, (C ∩ {z : ℂ | (1 : ℝ) / (m + 1) ≤ infDist z D}) := by
      ext z
      simp only [Set.mem_sdiff, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨hzC, hzD⟩
        have hpos : 0 < infDist z D := (hD.isClosed.notMem_iff_infDist_pos hne).mp hzD
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt hpos
        exact ⟨m, hzC, hm.le⟩
      · rintro ⟨m, hzC, hm⟩
        refine ⟨hzC, (hD.isClosed.notMem_iff_infDist_pos hne).mpr ?_⟩
        exact lt_of_lt_of_le (by positivity) hm
    rw [hEq, image_iUnion]
    refine MeasurableSet.iUnion fun m => ?_
    have hKm : IsCompact (C ∩ {z : ℂ | (1 : ℝ) / (m + 1) ≤ infDist z D}) :=
      hC.inter_right (isClosed_le continuous_const (continuous_infDist_pt D))
    exact (hKm.image Complex.continuous_re).isClosed.measurableSet
  · rw [not_nonempty_iff_eq_empty.mp hne, sdiff_empty]
    exact (hC.image Complex.continuous_re).isClosed.measurableSet

lemma hausdorff_le_two_volume_re {A : Set ℂ}
    (hA : ∀ z₁ ∈ A, ∀ z₂ ∈ A, ‖z₁ - z₂‖ ≤ 2 * |(z₁ - z₂).re|) :
    μH[1] A ≤ 2 * volume (Complex.re '' A) := by
  let f : A → ℝ := fun z => (z : ℂ).re
  have hf : AntilipschitzWith 2 f := by
    refine AntilipschitzWith.of_le_mul_dist fun x y => ?_
    change dist (x : ℂ) (y : ℂ) ≤ (2 : ℝ) * dist ((x : ℂ).re) ((y : ℂ).re)
    rw [dist_eq_norm, Real.dist_eq, ← Complex.sub_re]
    exact hA x.1 x.2 y.1 y.2
  have hiso : Isometry (Subtype.val : A → ℂ) := isometry_subtype_coe
  have h1 : μH[1] A = μH[1] (univ : Set A) := by
    simpa using hiso.hausdorffMeasure_image (Or.inl (zero_le_one' ℝ)) (univ : Set A)
  have h2 := hf.le_hausdorffMeasure_image (d := 1) zero_le_one (univ : Set A)
  have h3 : f '' (univ : Set A) = Complex.re '' A := by
    ext x
    simp [f]
  rw [h1]
  simpa [h3, hausdorffMeasure_real] using h2

lemma finite_line_intersections {p : ℂ[X]} (hp : 0 < p.natDegree) (a b : ℂ) (hb : b ≠ 0) :
    {t : ℝ | ‖p.eval (a + (t : ℂ) * b)‖ = 1}.Finite := by
  let q := p.comp (C b * X + C a)
  let c := starRingEnd ℂ
  let f := q * q.map c - 1
  have hq : q.natDegree = p.natDegree := by
    simp [q, natDegree_comp, natDegree_C_mul_X _ hb]
  have hq' : (q.map c).natDegree = q.natDegree :=
    natDegree_map_eq_of_injective c.injective q
  have hq₀ : q ≠ 0 := fun h => by rw [h, natDegree_zero] at hq; omega
  have hqc₀ : q.map c ≠ 0 := fun h => by rw [h, natDegree_zero, hq] at hq'; omega
  have hf : f.natDegree = 2 * p.natDegree := by
    dsimp [f]
    rw [← C_1, natDegree_sub_C, natDegree_mul hq₀ hqc₀, hq', hq]
    omega
  have hf₀ : f ≠ 0 := fun he => by rw [he, natDegree_zero] at hf; omega
  refine Set.Finite.of_finite_image (f := fun t : ℝ => (t : ℂ)) ?_ Complex.ofReal_injective.injOn
  refine f.roots.toFinset.finite_toSet.subset ?_
  rintro _ ⟨t, ht, rfl⟩
  rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hf₀]
  have htEval : q.eval (t : ℂ) = p.eval (a + (t : ℂ) * b) := by
    simp [q, eval_comp, mul_comm b, add_comm a]
  have hc : c (t : ℂ) = (t : ℂ) := Complex.conj_ofReal t
  have hqEval : (q.map c).eval (t : ℂ) = c (q.eval (t : ℂ)) := by
    simpa only [hc] using eval_map_apply (p := q) (f := c) (t : ℂ)
  change ‖p.eval (a + (t : ℂ) * b)‖ = 1 at ht
  dsimp only [f]
  rw [IsRoot, eval_sub, eval_mul, eval_one, hqEval]
  change q.eval (t : ℂ) * (starRingEnd ℂ) (q.eval (t : ℂ)) - 1 = 0
  rw [Complex.mul_conj, ← Complex.sq_norm, htEval, ht]
  norm_num

lemma sum_volume_re_le {p : ℂ[X]} (hp : 0 < p.natDegree)
    (hline : ∀ a b : ℂ, b ≠ 0 →
      {t : ℝ | ‖p.eval (a + (t : ℂ) * b)‖ = 1}.ncard ≤ 2 * p.natDegree)
    (a : ℂ) {r : ℝ} (_hr : 0 < r) {N : ℕ} (A : Fin N → Set ℂ)
    (hdisj : Pairwise fun i j => Disjoint (A i) (A j))
    (hsub : ∀ i, A i ⊆ lemniscate p ∩ closedBall a r)
    (hmeas : ∀ i, MeasurableSet (Complex.re '' A i)) :
    (∑ i : Fin N, volume (Complex.re '' A i)) ≤ ENNReal.ofReal (4 * p.natDegree * r) := by
  classical
  let J : Set ℝ := Icc (a.re - r) (a.re + r)
  have hpt : ∀ x : ℝ,
      (∑ i : Fin N, (Complex.re '' A i).indicator (fun _ => (1 : ℝ≥0∞)) x) ≤
        (2 * p.natDegree : ℝ≥0∞) * J.indicator (fun _ => (1 : ℝ≥0∞)) x := by
    intro x
    let F := Finset.univ.filter (fun i : Fin N => x ∈ Complex.re '' A i)
    have hsumF : (∑ i : Fin N, (Complex.re '' A i).indicator (fun _ => (1 : ℝ≥0∞)) x) = F.card := by
      calc (∑ i : Fin N, (Complex.re '' A i).indicator (fun _ => (1 : ℝ≥0∞)) x)
          = ∑ i : Fin N, if x ∈ Complex.re '' A i then (1 : ℝ≥0∞) else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hx : x ∈ Complex.re '' A i <;> simp [hx]
        _ = F.card := by simp [F]
    rw [hsumF]
    by_cases hF : F.Nonempty
    · obtain ⟨i₀, hi₀⟩ := hF
      obtain ⟨z₀, hz₀A, hz₀x⟩ := (Finset.mem_filter.mp hi₀).2
      have hz₀B : z₀ ∈ closedBall a r := (hsub i₀ hz₀A).2
      have hxJ : x ∈ J := by
        have habs : |x - a.re| ≤ r := by
          calc |x - a.re| = |(z₀ - a).re| := by rw [← hz₀x, Complex.sub_re]
            _ ≤ ‖z₀ - a‖ := Complex.abs_re_le_norm _
            _ ≤ r := dist_eq_norm z₀ a ▸ mem_closedBall.mp hz₀B
        exact ⟨by linarith [(abs_le.mp habs).1], by linarith [(abs_le.mp habs).2]⟩
      rw [indicator_of_mem hxJ, mul_one]
      let T : Set ℝ := {t : ℝ | ‖p.eval ((x : ℂ) + (t : ℂ) * Complex.I)‖ = 1}
      have hTfin : T.Finite := finite_line_intersections hp (x : ℂ) Complex.I Complex.I_ne_zero
      let g : Fin N → ℝ := fun i =>
        if hi : i ∈ F then ((Finset.mem_filter.mp hi).2.choose).im else 0
      have hg_maps : MapsTo g (F : Set (Fin N)) T := by
        intro i hi
        have hi' : i ∈ F := hi
        dsimp [g]
        rw [dif_pos hi']
        have hz := (Finset.mem_filter.mp hi').2.choose_spec
        have hL : ‖p.eval ((Finset.mem_filter.mp hi').2.choose)‖ = 1 := (hsub i hz.1).1
        have hdecomp : (x : ℂ) + (((Finset.mem_filter.mp hi').2.choose).im : ℂ) * Complex.I =
            (Finset.mem_filter.mp hi').2.choose := by
          apply Complex.ext
          · simp [hz.2]
          · simp
        change ‖p.eval ((x : ℂ) + (((Finset.mem_filter.mp hi').2.choose).im : ℂ) * Complex.I)‖ = 1
        rwa [hdecomp]
      have hg_inj : InjOn g (F : Set (Fin N)) := by
        intro i hi j hj hij
        have hi' : i ∈ F := hi
        have hj' : j ∈ F := hj
        dsimp [g] at hij
        rw [dif_pos hi', dif_pos hj'] at hij
        have hzi := (Finset.mem_filter.mp hi').2.choose_spec
        have hzj := (Finset.mem_filter.mp hj').2.choose_spec
        have heq : (Finset.mem_filter.mp hi').2.choose = (Finset.mem_filter.mp hj').2.choose :=
          Complex.ext (hzi.2.trans hzj.2.symm) hij
        by_contra hne
        exact Set.disjoint_left.mp (hdisj hne) hzi.1 (heq ▸ hzj.1)
      have hcard : F.card ≤ 2 * p.natDegree := by
        calc F.card = (F : Set (Fin N)).ncard := (ncard_coe_finset F).symm
          _ ≤ T.ncard := ncard_le_ncard_of_injOn g hg_maps hg_inj hTfin
          _ ≤ 2 * p.natDegree := hline (x : ℂ) Complex.I Complex.I_ne_zero
      exact_mod_cast hcard
    · rw [Finset.not_nonempty_iff_eq_empty.mp hF]
      simp
  have h1 : (∑ i : Fin N, volume (Complex.re '' A i)) =
      ∫⁻ x, (∑ i : Fin N, (Complex.re '' A i).indicator (fun _ => (1 : ℝ≥0∞)) x) ∂volume := by
    rw [lintegral_finsetSum _ (fun i _ => measurable_const.indicator (hmeas i))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (fun _ : ℝ => (1 : ℝ≥0∞)) = 1 from rfl, lintegral_indicator_one (hmeas i)]
  rw [h1]
  calc ∫⁻ x, (∑ i : Fin N, (Complex.re '' A i).indicator (fun _ => (1 : ℝ≥0∞)) x) ∂volume
      ≤ ∫⁻ x, (2 * p.natDegree : ℝ≥0∞) * J.indicator (fun _ => (1 : ℝ≥0∞)) x ∂volume :=
        lintegral_mono hpt
    _ = (2 * p.natDegree : ℝ≥0∞) * ∫⁻ x, J.indicator (fun _ => (1 : ℝ≥0∞)) x ∂volume :=
        lintegral_const_mul _ (measurable_const.indicator measurableSet_Icc)
    _ = (2 * p.natDegree : ℝ≥0∞) * volume J := by
        rw [show (fun _ : ℝ => (1 : ℝ≥0∞)) = 1 from rfl, lintegral_indicator_one measurableSet_Icc]
    _ = ENNReal.ofReal (4 * p.natDegree * r) := by
        rw [Real.volume_Icc]
        have hlen : a.re + r - (a.re - r) = 2 * r := by ring
        rw [hlen]
        have hcast : (2 * p.natDegree : ℝ≥0∞) = ENNReal.ofReal (2 * p.natDegree : ℝ) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
        rw [hcast, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

def Sx (p : ℂ[X]) (a : ℂ) (r : ℝ) : Set ℂ :=
  {z ∈ lemniscate p ∩ closedBall a r |
    |(starRingEnd ℂ (p.eval z) * p.derivative.eval z).re| ≤
      |(starRingEnd ℂ (p.eval z) * p.derivative.eval z).im| ∧
    (starRingEnd ℂ (p.eval z) * p.derivative.eval z).im ≠ 0}

lemma measure_Sx_le {p : ℂ[X]} (hp : 0 < p.natDegree)
    (hline : ∀ a b : ℂ, b ≠ 0 →
      {t : ℝ | ‖p.eval (a + (t : ℂ) * b)‖ = 1}.ncard ≤ 2 * p.natDegree)
    (a : ℂ) {r : ℝ} (hr : 0 < r) :
    μH[1] (Sx p a r) ≤ ENNReal.ofReal (8 * p.natDegree * r) := by
  classical
  let w : ℂ → ℂ := fun z => starRingEnd ℂ (p.eval z) * p.derivative.eval z
  have hw_cont : Continuous w :=
    (continuous_star.comp p.continuous).mul p.derivative.continuous
  let K : ℕ → Set ℂ := fun m =>
    {z ∈ lemniscate p ∩ closedBall a r |
      (1 : ℝ) / (m + 1) ≤ |(w z).im| ∧ |(w z).re| ≤ |(w z).im|}
  have hmono : Monotone K := by
    intro m₁ m₂ hm z ⟨hzS, hz1, hz2⟩
    refine ⟨hzS, le_trans ?_ hz1, hz2⟩
    gcongr
  have hunion : Sx p a r = ⋃ m : ℕ, K m := by
    ext z
    simp only [Sx, K, mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨hzS, hle, hne⟩
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (abs_pos.mpr hne)
      exact ⟨m, hzS, hm.le, hle⟩
    · rintro ⟨m, hzS, hm, hle⟩
      exact ⟨hzS, hle, abs_pos.mp (lt_of_lt_of_le (by positivity) hm)⟩
  rw [hunion, hmono.measure_iUnion]
  refine iSup_le fun m => ?_
  have hS_closed : IsClosed (lemniscate p) := isClosed_eq p.continuous.norm continuous_const
  have hKm_compact : IsCompact (K m) := by
    refine ((isCompact_closedBall a r).inter_left hS_closed).inter_right ?_
    exact (isClosed_le continuous_const (continuous_abs.comp (Complex.continuous_im.comp hw_cont))).inter
      (isClosed_le (continuous_abs.comp (Complex.continuous_re.comp hw_cont))
        (continuous_abs.comp (Complex.continuous_im.comp hw_cont)))
  have hloc : ∀ z : ℂ, ∃ δ : ℝ, 0 < δ ∧
      (z ∈ K m → ∀ z₁ ∈ lemniscate p ∩ closedBall z δ, ∀ z₂ ∈ lemniscate p ∩ closedBall z δ,
        ‖z₁ - z₂‖ ≤ 2 * |(z₁ - z₂).re|) := by
    intro z
    by_cases hz : z ∈ K m
    · obtain ⟨hzS, hm', hle⟩ := hz
      have hne : (w z).im ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by positivity) hm')
      obtain ⟨δ, hδ, hlip⟩ := local_re_antilipschitz p hzS.1 hle hne
      exact ⟨δ, hδ, fun _ => hlip⟩
    · exact ⟨1, zero_lt_one, fun h => (hz h).elim⟩
  choose δ hδ_pos hδ_lip using hloc
  obtain ⟨t, ht_cov⟩ := hKm_compact.elim_finite_subcover
    (fun x : K m => ball (x : ℂ) (δ x)) (fun _ => isOpen_ball)
    (fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, mem_ball_self (hδ_pos z)⟩)
  let N := Fintype.card t
  let e : Fin N ≃ t := (Fintype.equivFin t).symm
  let C : Fin N → Set ℂ := fun i => K m ∩ closedBall ((e i).1 : ℂ) (δ ((e i).1 : ℂ))
  have hC_compact : ∀ i, IsCompact (C i) := fun i =>
    hKm_compact.inter_right isClosed_closedBall
  let D : Fin N → Set ℂ := fun i => ⋃ j ∈ Finset.univ.filter (· < i), C j
  have hD_compact : ∀ i, IsCompact (D i) := fun i =>
    (Finset.univ.filter (· < i)).isCompact_biUnion (fun j _ => hC_compact j)
  let A : Fin N → Set ℂ := fun i => C i \ D i
  have hKm_sub : K m ⊆ ⋃ i : Fin N, A i := by
    intro z hz
    obtain ⟨w₀, hw₀⟩ := mem_iUnion.mp (ht_cov hz)
    obtain ⟨hw₀_t, hz_ball⟩ := mem_iUnion.mp hw₀
    let i₁ : Fin N := e.symm ⟨w₀, hw₀_t⟩
    have hzi₁ : z ∈ C i₁ := by
      refine ⟨hz, ?_⟩
      have heq : (e i₁).1 = w₀ := congrArg Subtype.val (e.apply_symm_apply ⟨w₀, hw₀_t⟩)
      rw [heq]
      exact ball_subset_closedBall hz_ball
    let S_idx := Finset.univ.filter (fun i : Fin N => z ∈ C i)
    have hSne : S_idx.Nonempty := ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzi₁⟩⟩
    let i₀ := S_idx.min' hSne
    refine mem_iUnion.mpr ⟨i₀, (Finset.mem_filter.mp (Finset.min'_mem S_idx hSne)).2, ?_⟩
    intro hzD
    obtain ⟨j, hjF, hzj⟩ := mem_iUnion₂.mp hzD
    have hj_lt : j < i₀ := (Finset.mem_filter.mp hjF).2
    have hj_mem : j ∈ S_idx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzj⟩
    exact not_le_of_gt hj_lt (Finset.min'_le S_idx j hj_mem)
  have hA_disj : Pairwise fun i j => Disjoint (A i) (A j) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · refine Set.disjoint_left.mpr fun z hzi hzj => hzj.2 ?_
      exact mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, hzi.1⟩
    · refine Set.disjoint_left.mpr fun z hzi hzj => hzi.2 ?_
      exact mem_iUnion₂.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, hzj.1⟩
  have hA_sub : ∀ i, A i ⊆ lemniscate p ∩ closedBall a r := by
    intro i z hz
    exact hz.1.1.1
  have hA_meas : ∀ i, MeasurableSet (Complex.re '' A i) := fun i =>
    measurableSet_re_sdiff_compact (hC_compact i) (hD_compact i)
  have hA_haus : ∀ i, μH[1] (A i) ≤ 2 * volume (Complex.re '' A i) := by
    intro i
    refine hausdorff_le_two_volume_re fun z₁ hz₁ z₂ hz₂ => ?_
    exact hδ_lip ((e i).1 : ℂ) (e i).1.2 z₁ ⟨hz₁.1.1.1.1, hz₁.1.2⟩ z₂ ⟨hz₂.1.1.1.1, hz₂.1.2⟩
  calc μH[1] (K m)
      ≤ μH[1] (⋃ i : Fin N, A i) := measure_mono hKm_sub
    _ ≤ ∑ i : Fin N, μH[1] (A i) := measure_iUnion_fintype_le (μH[1]) A
    _ ≤ ∑ i : Fin N, 2 * volume (Complex.re '' A i) := Finset.sum_le_sum fun i _ => hA_haus i
    _ = 2 * ∑ i : Fin N, volume (Complex.re '' A i) := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * ENNReal.ofReal (4 * p.natDegree * r) :=
        mul_le_mul_of_nonneg_left (sum_volume_re_le hp hline a hr A hA_disj hA_sub hA_meas) (by positivity)
    _ = ENNReal.ofReal (8 * p.natDegree * r) := by
        have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
        rw [h2, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

def Sy (p : ℂ[X]) (a : ℂ) (r : ℝ) : Set ℂ :=
  {z ∈ lemniscate p ∩ closedBall a r |
    |(starRingEnd ℂ (p.eval z) * p.derivative.eval z).im| ≤
      |(starRingEnd ℂ (p.eval z) * p.derivative.eval z).re| ∧
    (starRingEnd ℂ (p.eval z) * p.derivative.eval z).re ≠ 0}

lemma measure_Sy_le {p : ℂ[X]} (hp : 0 < p.natDegree)
    (hline : ∀ a b : ℂ, b ≠ 0 →
      {t : ℝ | ‖p.eval (a + (t : ℂ) * b)‖ = 1}.ncard ≤ 2 * p.natDegree)
    (a : ℂ) {r : ℝ} (hr : 0 < r) :
    μH[1] (Sy p a r) ≤ ENNReal.ofReal (8 * p.natDegree * r) := by
  let q : ℂ[X] := p.comp (C Complex.I * X)
  have hq_deg : q.natDegree = p.natDegree := by
    simp [q, natDegree_comp, natDegree_C_mul_X _ Complex.I_ne_zero]
  have hq_pos : 0 < q.natDegree := hq_deg.symm ▸ hp
  have hq_line : ∀ a' b' : ℂ, b' ≠ 0 →
      {t : ℝ | ‖q.eval (a' + (t : ℂ) * b')‖ = 1}.ncard ≤ 2 * q.natDegree := by
    intro a' b' hb'
    have hset : {t : ℝ | ‖q.eval (a' + (t : ℂ) * b')‖ = 1} =
        {t : ℝ | ‖p.eval (Complex.I * a' + (t : ℂ) * (Complex.I * b'))‖ = 1} := by
      ext t
      simp only [q, eval_comp, eval_mul, eval_C, eval_X, mem_ofPred_eq]
      congr 2
      ring
    rw [hset, hq_deg]
    exact hline (Complex.I * a') (Complex.I * b') (mul_ne_zero Complex.I_ne_zero hb')
  let rot : ℂ ≃ᵢ ℂ :=
    ⟨Equiv.mulLeft₀ Complex.I Complex.I_ne_zero, Isometry.of_dist_eq fun x y => by
      change dist (Complex.I * x) (Complex.I * y) = dist x y
      rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, Complex.norm_I, one_mul]⟩
  have hpre : rot ⁻¹' (Sy p a r) = Sx q (-Complex.I * a) r := by
    ext u
    have hq_eval : q.eval u = p.eval (Complex.I * u) := by simp [q, eval_comp]
    have hq_deriv : q.derivative.eval u = Complex.I * p.derivative.eval (Complex.I * u) := by
      have hd : q.derivative = p.derivative.comp (C Complex.I * X) * C Complex.I := by
        simp [q, derivative_comp]; ring
      simp only [hd, eval_mul, eval_comp, eval_C, eval_X, mul_comm]
    let wp := starRingEnd ℂ (p.eval (Complex.I * u)) * p.derivative.eval (Complex.I * u)
    have hwq : starRingEnd ℂ (q.eval u) * q.derivative.eval u = Complex.I * wp := by
      rw [hq_eval, hq_deriv]
      dsimp [wp]
      ring
    have hre : (Complex.I * wp).re = -wp.im := by simp
    have him : (Complex.I * wp).im = wp.re := by simp
    have hball : Complex.I * u ∈ closedBall a r ↔ u ∈ closedBall (-Complex.I * a) r := by
      simp only [mem_closedBall, dist_eq_norm]
      have hid : Complex.I * u - a = Complex.I * (u - (-Complex.I * a)) := by
        calc Complex.I * u - a = Complex.I * u - (Complex.I * (-Complex.I)) * a := by simp
          _ = Complex.I * (u - (-Complex.I * a)) := by ring
      rw [hid, norm_mul, Complex.norm_I, one_mul]
    change (Complex.I * u ∈ Sy p a r) ↔ (u ∈ Sx q (-Complex.I * a) r)
    simp only [Sy, Sx, mem_inter_iff, mem_ofPred_eq, lemniscate, hball]
    rw [hwq, hq_eval, hre, him, abs_neg]
  have hm := rot.hausdorffMeasure_preimage 1 (Sy p a r)
  rw [hpre] at hm
  rw [← hm, ← hq_deg]
  exact measure_Sx_le hq_pos hq_line (-Complex.I * a) hr

lemma measure_crit_zero {p : ℂ[X]} (hp : 0 < p.natDegree) :
    μH[1] {z : ℂ | p.derivative.eval z = 0} = 0 := by
  have hp_ne : p ≠ 0 := fun h => by rw [h, natDegree_zero] at hp; omega
  have hderiv_ne : p.derivative ≠ 0 := by
    intro hd
    have hc := congrArg (fun f : ℂ[X] => f.coeff (p.natDegree - 1)) hd
    simp only [coeff_zero, coeff_derivative] at hc
    have hsub : p.natDegree - 1 + 1 = p.natDegree := Nat.sub_add_cancel hp
    have hcast : ((p.natDegree - 1 : ℕ) : ℂ) + 1 = (p.natDegree : ℂ) := by exact_mod_cast hsub
    rw [hsub, hcast] at hc
    have hlead : p.coeff p.natDegree ≠ 0 := p.leadingCoeff_ne_zero.mpr hp_ne
    have hdeg_ne : ((p.natDegree : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
    exact mul_ne_zero hlead hdeg_ne hc
  have hfin : {z : ℂ | p.derivative.eval z = 0}.Finite := by
    refine p.derivative.roots.toFinset.finite_toSet.subset fun z hz => ?_
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hderiv_ne]
    exact hz
  have := MeasureTheory.Measure.nullSingletonClass_hausdorff ℂ (zero_lt_one' ℝ)
  exact hfin.measure_zero (μH[1])


lemma lemniscate_inter_closedBall_le {p : ℂ[X]} (hp : 0 < p.natDegree)
    (hline : ∀ a b : ℂ, b ≠ 0 →
      {t : ℝ | ‖p.eval (a + (t : ℂ) * b)‖ = 1}.ncard ≤ 2 * p.natDegree)
    (a : ℂ) {r : ℝ} (hr : 0 < r) :
    μH[1] (lemniscate p ∩ closedBall a r) ≤ ENNReal.ofReal (16 * p.natDegree * r) := by
  let Scrit : Set ℂ := {z : ℂ | p.derivative.eval z = 0}
  have hcov : lemniscate p ∩ closedBall a r ⊆
      Scrit ∪ (Sx p a r ∪ Sy p a r) := by
    intro z hz
    by_cases hc : p.derivative.eval z = 0
    · exact Or.inl hc
    · right
      let w := starRingEnd ℂ (p.eval z) * p.derivative.eval z
      have hw_ne : w ≠ 0 := by
        have hpz : p.eval z ≠ 0 := by
          intro h0
          have : ‖p.eval z‖ = 1 := hz.1
          simp [h0] at this
        have hconj : starRingEnd ℂ (p.eval z) ≠ 0 :=
          fun h => hpz (by simpa using congrArg (starRingEnd ℂ) h)
        exact mul_ne_zero hconj hc
      rcases le_total |w.re| |w.im| with hxy | hyx
      · refine Or.inl ⟨hz, hxy, ?_⟩
        intro him0
        have him0' : w.im = 0 := him0
        have hre0 : w.re = 0 := abs_nonpos_iff.mp (hxy.trans (by simp [him0']))
        exact hw_ne (Complex.ext hre0 him0')
      · refine Or.inr ⟨hz, hyx, ?_⟩
        intro hre0
        have hre0' : w.re = 0 := hre0
        have him0 : w.im = 0 := abs_nonpos_iff.mp (hyx.trans (by simp [hre0']))
        exact hw_ne (Complex.ext hre0' him0)
  calc μH[1] (lemniscate p ∩ closedBall a r)
      ≤ μH[1] (Scrit ∪ (Sx p a r ∪ Sy p a r)) :=
        measure_mono hcov
    _ ≤ μH[1] Scrit + μH[1] (Sx p a r ∪ Sy p a r) :=
        measure_union_le _ _
    _ ≤ μH[1] Scrit + (μH[1] (Sx p a r) + μH[1] (Sy p a r)) :=
        add_le_add_right (measure_union_le _ _) _
    _ ≤ 0 + (ENNReal.ofReal (8 * p.natDegree * r) + ENNReal.ofReal (8 * p.natDegree * r)) := by
        rw [measure_crit_zero hp]
        exact add_le_add_right (add_le_add
          (measure_Sx_le hp hline a hr)
          (measure_Sy_le hp hline a hr)) _
    _ = ENNReal.ofReal (16 * p.natDegree * r) := by
        rw [zero_add, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

end DiskLengthHelpers

theorem OMA.solution :
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro n hn
  have hn2 : 2 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have hnpos : 0 < n := by omega
  obtain ⟨R, hR_pos, hR⟩ :=
    PolyBoundHelpers.exists_coeff_bound_of_critVal_bound (n := n) hn2 zero_le_one
  let S : ℝ := 2 + (n : ℝ) * R
  have hS_pos : 0 < S := by dsimp [S]; positivity
  let B : ℝ := 16 * (n : ℝ) * S
  have hB_pos : 0 < B := by dsimp [B]; positivity
  refine ⟨B, hB_pos, fun p hm hd hcv => ?_⟩
  obtain ⟨q, hqm, hqd, hqc, hqlen, hqcv⟩ :=
    PolyBoundHelpers.exists_centered_same_critVals_and_length hn2 hm hd
  have hq_cv_le : ∀ c : ℂ, q.derivative.IsRoot c → ‖q.eval c‖ ≤ 1 := by
    intro c hc
    obtain ⟨x, hx, heq⟩ := hqcv c hc
    rw [heq]
    exact hcv x hx
  have ha_cv : ∀ c : ℂ,
      (PolyBoundHelpers.polyOf (PolyBoundHelpers.coeffsOf n q)).derivative.IsRoot c →
      ‖(PolyBoundHelpers.polyOf (PolyBoundHelpers.coeffsOf n q)).eval c‖ ≤ 1 := by
    rw [PolyBoundHelpers.polyOf_coeffsOf hn2 hqm hqd hqc]
    exact hq_cv_le
  have ha_norm : ‖PolyBoundHelpers.coeffsOf n q‖ ≤ R := hR (PolyBoundHelpers.coeffsOf n q) ha_cv
  have hcoeff_le : ∀ k < n, ‖q.coeff k‖ ≤ R := by
    intro k hk
    by_cases hkn : k < n - 1
    · exact le_trans (norm_le_pi_norm (PolyBoundHelpers.coeffsOf n q) ⟨k, hkn⟩) ha_norm
    · have hkeq : k = n - 1 := by omega
      rw [hkeq, hqc, norm_zero]
      exact hR_pos.le
  have hsum_coeff : (∑ k ∈ Finset.range q.natDegree, ‖q.coeff k‖) ≤ (n : ℝ) * R := by
    rw [hqd]
    calc ∑ k ∈ Finset.range n, ‖q.coeff k‖
        ≤ ∑ _k ∈ Finset.range n, R :=
          Finset.sum_le_sum fun k hk => hcoeff_le k (Finset.mem_range.mp hk)
      _ = (n : ℝ) * R := by simp [nsmul_eq_mul]
  have hlem_sub : Erdos114.lemniscate q ⊆ Metric.closedBall 0 S := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    have hbd := PolyBoundHelpers.lemniscate_norm_le hqm (by rw [hqd]; exact hn1) hz
    linarith
  have hlem_eq : Erdos114.lemniscate q = Erdos114.lemniscate q ∩ Metric.closedBall 0 S :=
    (Set.inter_eq_left.mpr hlem_sub).symm
  have hline : ∀ a b : ℂ, b ≠ 0 →
      {t : ℝ | ‖q.eval (a + (t : ℂ) * b)‖ = 1}.ncard ≤ 2 * q.natDegree := fun a b hb =>
    DiskLengthHelpers.ncard_level_line (by rw [hqd]; exact hnpos) hb
  have hdisk := DiskLengthHelpers.lemniscate_inter_closedBall_le
    (by rw [hqd]; exact hnpos) hline 0 hS_pos
  rw [← hqlen]
  unfold Erdos114.lemniscateLength
  rw [hlem_eq]
  refine hdisk.trans ?_
  rw [hqd]
