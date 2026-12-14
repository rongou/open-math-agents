import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Reduction of Erdos 114 step
`R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2` (`lem:local-model` + `lem:critical-compactness`
for Mobius deformations of centered polynomials with critical values in `closedBall 0 1`).

Splits `H2` of `R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1` into two clean leaves:
- `H1`: local maximality of `X ^ n - 1` among centered monic degree-`n` polynomials with critical
  values in `closedBall 0 1`.
- `H2`: degree-dependent universal lemniscate length bound (`4 * π * n` / `16 * n * S`) for monic
  degree-`n` polynomials with critical values in `closedBall 0 1`.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Polynomial MeasureTheory Set Filter Complex Erdos114 Metric
open scoped Real ENNReal

section Helpers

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


private lemma local_model_at_unit_v {n : ℕ} (hn : 3 ≤ n)
    (h1 : ∀ n : ℕ, 3 ≤ n → ∃ ε : ℝ, 0 < ε ∧
      ∀ p : ℂ[X], p.Monic → p.natDegree = n → p.coeff (n - 1) = 0 →
        (∀ c : ℂ, p.derivative.IsRoot c → ‖p.eval c‖ ≤ 1) →
        (∀ j < n - 1, ‖p.coeff j - (X ^ n - 1 : ℂ[X]).coeff j‖ < ε) →
        lemniscateLength p ≤ lemniscateLength (X ^ n - 1)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ v : ℂ, ‖v‖ = 1 →
      ∀ p : ℂ[X], p.Monic → p.natDegree = n → p.coeff (n - 1) = 0 →
        (∀ c : ℂ, p.derivative.IsRoot c → ‖p.eval c‖ ≤ 1) →
        (∀ j < n - 1, ‖p.coeff j - (X ^ n + C v : ℂ[X]).coeff j‖ < ε) →
        lemniscateLength p ≤ lemniscateLength (X ^ n - 1) := by
  obtain ⟨ε, hε, hloc⟩ := h1 n hn
  refine ⟨ε, hε, fun v hv p hm hd hc hcv hclose => ?_⟩
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (-v) (by omega : 0 < n)
  have hnu : ‖u‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg u) (by omega : n ≠ 0)).mp <| by
    rw [← norm_pow, hu, norm_neg, hv]
  have hune : u ≠ 0 := fun h => by simp [h] at hnu
  let q : ℂ[X] := C (u⁻¹ ^ n) * p.comp (C u * X)
  have hq_coeff : ∀ k, q.coeff k = u⁻¹ ^ n * u ^ k * p.coeff k := by
    intro k
    simp only [q, coeff_C_mul]
    have hcomp : (p.comp (C u * X)).coeff k = u ^ k * p.coeff k := by
      have hp_eq : p = ∑ i ∈ Finset.range (n + 1), C (p.coeff i) * X ^ i := by
        rw [← hd]; exact as_sum_range_C_mul_X_pow p
      conv_lhs => rw [hp_eq]
      rw [sum_comp, finsetSum_coeff]
      simp_rw [mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul,
        coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
      by_cases hk : k < n + 1
      · rw [Finset.sum_eq_single k]
        · simp [mul_comm]
        · intro i _ hik; simp [Ne.symm hik]
        · intro h; exact absurd (Finset.mem_range.mpr hk) h
      · have hzero : p.coeff k = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hzero, mul_zero]
        apply Finset.sum_eq_zero
        intro i hi
        rw [Finset.mem_range] at hi
        have hik : k ≠ i := by omega
        simp [hik]
    rw [hcomp]; ring
  have hq_deg : q.natDegree = n := by
    rw [natDegree_C_mul (pow_ne_zero n (inv_ne_zero hune)), natDegree_comp, hd,
      natDegree_C_mul_X u hune, mul_one]
  have hq_monic : q.Monic := by
    rw [Monic, leadingCoeff, hq_deg, hq_coeff n, ← hd, ← leadingCoeff, hm.leadingCoeff,
      mul_one, ← mul_pow, inv_mul_cancel₀ hune, one_pow]
  have hq_c : q.coeff (n - 1) = 0 := by rw [hq_coeff, hc, mul_zero]
  have hq_cv : ∀ c : ℂ, q.derivative.IsRoot c → ‖q.eval c‖ ≤ 1 := by
    intro c hc'
    have hder : q.derivative = C (u⁻¹ ^ n * u) * p.derivative.comp (C u * X) := by
      simp only [q, derivative_C_mul, derivative_comp, derivative_X, map_mul]
      ring
    rw [hder] at hc'
    have h1' : u⁻¹ ^ n * u * p.derivative.eval (u * c) = 0 := by
      simpa [IsRoot, eval_mul, eval_C, eval_comp, eval_X] using hc'
    have hroot : p.derivative.IsRoot (u * c) :=
      (mul_eq_zero.mp h1').resolve_left (mul_ne_zero (pow_ne_zero n (inv_ne_zero hune)) hune)
    have hqe : q.eval c = u⁻¹ ^ n * p.eval (u * c) := by simp [q, eval_comp]
    rw [hqe, norm_mul, norm_pow, norm_inv, hnu, inv_one, one_pow, one_mul]
    exact hcv (u * c) hroot
  have hq_close : ∀ j < n - 1, ‖q.coeff j - (X ^ n - 1 : ℂ[X]).coeff j‖ < ε := by
    intro j hj
    have hcoeff_eq : q.coeff j - (X ^ n - 1 : ℂ[X]).coeff j =
        u⁻¹ ^ n * u ^ j * (p.coeff j - (X ^ n + C v : ℂ[X]).coeff j) := by
      rw [hq_coeff j, coeff_sub, coeff_add, coeff_X_pow, coeff_one, coeff_C,
        if_neg (by omega : j ≠ n), zero_sub, zero_add]
      by_cases hj0 : j = 0
      · subst hj0
        simp only [pow_zero, mul_one, ite_true]
        have hun : u⁻¹ ^ n * v = -1 := by
          rw [inv_pow, hu]
          have hvne : v ≠ 0 := fun h => by simp [h] at hv
          field_simp [hvne]
        linear_combination hun
      · simp [hj0]
    rw [hcoeff_eq, norm_mul, norm_mul, norm_pow, norm_inv, norm_pow, hnu, inv_one, one_pow,
      one_pow, one_mul, one_mul]
    exact hclose j hj
  have hq_len : lemniscateLength q = lemniscateLength p := by
    let e : ℂ ≃ᵢ ℂ :=
      { toFun := fun z => u * z
        invFun := fun z => u⁻¹ * z
        left_inv := fun z => by dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hune, one_mul]
        right_inv := fun z => by dsimp only; rw [← mul_assoc, mul_inv_cancel₀ hune, one_mul]
        isometry_toFun := Isometry.of_dist_eq fun z w => by
          rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, hnu, one_mul] }
    have hset : lemniscate q = e ⁻¹' lemniscate p := by
      ext z
      change ‖q.eval z‖ = 1 ↔ ‖p.eval (u * z)‖ = 1
      have hqe : q.eval z = u⁻¹ ^ n * p.eval (u * z) := by simp [q, eval_comp]
      rw [hqe, norm_mul, norm_pow, norm_inv, hnu, inv_one, one_pow, one_mul]
    rw [lemniscateLength, lemniscateLength, hset, e.hausdorffMeasure_preimage]
  rw [← hq_len]
  exact hloc q hq_monic hq_deg hq_c hq_cv hq_close

private lemma exists_critVal_diam_threshold {n : ℕ} (hn : 3 ≤ n)
    (h1 : ∀ n : ℕ, 3 ≤ n → ∃ ε : ℝ, 0 < ε ∧
      ∀ p : ℂ[X], p.Monic → p.natDegree = n → p.coeff (n - 1) = 0 →
        (∀ c : ℂ, p.derivative.IsRoot c → ‖p.eval c‖ ≤ 1) →
        (∀ j < n - 1, ‖p.coeff j - (X ^ n - 1 : ℂ[X]).coeff j‖ < ε) →
        lemniscateLength p ≤ lemniscateLength (X ^ n - 1)) :
    ∃ d : ℝ, 0 < d ∧ ∀ p : ℂ[X], p.Monic → p.natDegree = n →
      (∀ c : ℂ, p.derivative.IsRoot c → 1 - d ≤ ‖p.eval c‖ ∧ ‖p.eval c‖ ≤ 1) →
      (∀ c₁ c₂ : ℂ, p.derivative.IsRoot c₁ → p.derivative.IsRoot c₂ →
        ‖p.eval c₁ - p.eval c₂‖ ≤ d) →
      lemniscateLength p ≤ lemniscateLength (X ^ n - 1) := by
  have hn2 : 2 ≤ n := by omega
  obtain ⟨ε, hε, hloc⟩ := local_model_at_unit_v hn h1
  by_contra hcontra
  push Not at hcontra
  have hseq : ∀ k : ℕ, ∃ a : Fin (n - 1) → ℂ,
      (∀ c : ℂ, (polyOf a).derivative.IsRoot c →
        1 - 1 / ((k + 1 : ℕ) : ℝ) ≤ ‖(polyOf a).eval c‖ ∧ ‖(polyOf a).eval c‖ ≤ 1) ∧
      (∀ c₁ c₂ : ℂ, (polyOf a).derivative.IsRoot c₁ → (polyOf a).derivative.IsRoot c₂ →
        ‖(polyOf a).eval c₁ - (polyOf a).eval c₂‖ ≤ 1 / ((k + 1 : ℕ) : ℝ)) ∧
      lemniscateLength (X ^ n - 1) < lemniscateLength (polyOf a) := by
    intro k
    obtain ⟨p, hm, hd, hcv, hdiam, hlen⟩ := hcontra (1 / ((k + 1 : ℕ) : ℝ)) (by positivity)
    obtain ⟨p_c, hcm, hcd, hcc, hclen, hccv⟩ := exists_centered_same_critVals_and_length hn2 hm hd
    refine ⟨coeffsOf n p_c, ?_, ?_, ?_⟩
    · rw [polyOf_coeffsOf hn2 hcm hcd hcc]
      intro c hc
      obtain ⟨x, hx, heq⟩ := hccv c hc
      rw [heq]; exact hcv x hx
    · rw [polyOf_coeffsOf hn2 hcm hcd hcc]
      intro c₁ c₂ hc₁ hc₂
      obtain ⟨x₁, hx₁, heq₁⟩ := hccv c₁ hc₁
      obtain ⟨x₂, hx₂, heq₂⟩ := hccv c₂ hc₂
      rw [heq₁, heq₂]; exact hdiam x₁ x₂ hx₁ hx₂
    · rw [polyOf_coeffsOf hn2 hcm hcd hcc, hclen]; exact hlen
  choose aseq ha_cv ha_diam ha_len using hseq
  obtain ⟨R, _, hR⟩ := exists_coeff_bound_of_critVal_bound hn2 zero_le_one
  have ha_ball : ∀ k, aseq k ∈ Metric.closedBall (0 : Fin (n - 1) → ℂ) R := fun k => by
    rw [mem_closedBall_zero_iff]
    exact hR (aseq k) fun c hc => (ha_cv k c hc).2
  obtain ⟨a, _, φ, hφ_mono, hφ_tend⟩ :=
    (isCompact_closedBall (0 : Fin (n - 1) → ℂ) R).tendsto_subseq ha_ball
  have ha_unit : ∀ c : ℂ, (polyOf a).derivative.IsRoot c → ‖(polyOf a).eval c‖ = 1 := by
    intro c hc
    obtain ⟨cseq, hcseq_root, hcseq_tend⟩ := exists_deriv_root_tendsto hn2 hφ_tend hc
    have hlim := (tendsto_eval_polyOf hφ_tend hcseq_tend).norm
    have hlo_t : Tendsto (fun k : ℕ => 1 - 1 / ((φ k + 1 : ℕ) : ℝ)) atTop (nhds 1) := by
      have h' : Tendsto (fun k : ℕ => 1 - 1 / ((k + 1 : ℕ) : ℝ)) atTop (nhds (1 - 0)) :=
        tendsto_const_nhds.sub (by simpa [Nat.cast_add, Nat.cast_one] using
          tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa [Function.comp_def] using h'.comp hφ_mono.tendsto_atTop
    have hle_1 : ‖(polyOf a).eval c‖ ≤ 1 :=
      le_of_tendsto hlim (Eventually.of_forall fun k => (ha_cv (φ k) (cseq k) (hcseq_root k)).2)
    have hge_1 : 1 ≤ ‖(polyOf a).eval c‖ :=
      le_of_tendsto_of_tendsto' hlo_t hlim fun k => (ha_cv (φ k) (cseq k) (hcseq_root k)).1
    exact le_antisymm hle_1 hge_1
  have ha_eq_cv : ∀ c₁ c₂ : ℂ, (polyOf a).derivative.IsRoot c₁ → (polyOf a).derivative.IsRoot c₂ →
      (polyOf a).eval c₁ = (polyOf a).eval c₂ := by
    intro c₁ c₂ hc₁ hc₂
    obtain ⟨cs₁, hcs₁_r, hcs₁_t⟩ := exists_deriv_root_tendsto hn2 hφ_tend hc₁
    obtain ⟨cs₂, hcs₂_r, hcs₂_t⟩ := exists_deriv_root_tendsto hn2 hφ_tend hc₂
    have hlim : Tendsto (fun k => ‖(polyOf (aseq (φ k))).eval (cs₁ k) -
        (polyOf (aseq (φ k))).eval (cs₂ k)‖) atTop
        (nhds ‖(polyOf a).eval c₁ - (polyOf a).eval c₂‖) :=
      ((tendsto_eval_polyOf hφ_tend hcs₁_t).sub (tendsto_eval_polyOf hφ_tend hcs₂_t)).norm
    have h0 : Tendsto (fun k : ℕ => 1 / ((φ k + 1 : ℕ) : ℝ)) atTop (nhds 0) := by
      have h' : Tendsto (fun k : ℕ => 1 / ((k + 1 : ℕ) : ℝ)) atTop (nhds 0) := by
        simpa [Nat.cast_add, Nat.cast_one] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      exact h'.comp hφ_mono.tendsto_atTop
    have hle0 : ‖(polyOf a).eval c₁ - (polyOf a).eval c₂‖ ≤ 0 :=
      le_of_tendsto_of_tendsto' hlim h0 fun k =>
        ha_diam (φ k) (cs₁ k) (cs₂ k) (hcs₁_r k) (hcs₂_r k)
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hle0)
  have hder_deg : (polyOf a).derivative.natDegree = n - 1 :=
    natDegree_derivative_of_monic hn2 (monic_polyOf hn2 a) (natDegree_polyOf hn2 a)
  obtain ⟨c₀, hc₀⟩ := IsAlgClosed.exists_root (polyOf a).derivative (by
    rw [degree_eq_natDegree (fun h => by rw [h, natDegree_zero] at hder_deg; omega), hder_deg]
    exact_mod_cast (by omega : n - 1 ≠ 0))
  set v : ℂ := (polyOf a).eval c₀
  have hv : ‖v‖ = 1 := ha_unit c₀ hc₀
  have hp_eq : polyOf a = X ^ n + C v :=
    centered_monic_eq_X_pow_add_C_of_const_critVal hn2 (monic_polyOf hn2 a) (natDegree_polyOf hn2 a)
      (coeff_sub_one_polyOf hn2 a) v fun c hc => ha_eq_cv c c₀ hc hc₀
  have hev : ∀ᶠ k in atTop, ‖aseq (φ k) - a‖ < ε :=
    (tendsto_iff_norm_sub_tendsto_zero.mp hφ_tend).eventually (gt_mem_nhds hε)
  obtain ⟨k, hk⟩ := hev.exists
  have hclose : ∀ j < n - 1, ‖(polyOf (aseq (φ k))).coeff j - (X ^ n + C v : ℂ[X]).coeff j‖ < ε := by
    intro j hj
    rw [← hp_eq, coeff_polyOf hn2, coeff_polyOf hn2, if_neg (by omega : j ≠ n),
      if_neg (by omega : j ≠ n), dif_pos hj, dif_pos hj]
    exact lt_of_le_of_lt (norm_le_pi_norm (aseq (φ k) - a) ⟨j, hj⟩) hk
  have hle := hloc v hv (polyOf (aseq (φ k))) (monic_polyOf hn2 _) (natDegree_polyOf hn2 _)
    (coeff_sub_one_polyOf hn2 _) (fun c hc => (ha_cv (φ k) c hc).2) hclose
  exact not_lt_of_ge hle (ha_len (φ k))

private lemma mobius_add_conj_beta_le (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) (t : ℝ) (v : ℂ)
    (hv : ‖v‖ ≤ 1) :
    ‖(v - (r : ℂ) * cexp (-(t : ℂ) * I)) / (1 - (r : ℂ) * cexp ((t : ℂ) * I) * v) +
      (r : ℂ) * cexp (-(t : ℂ) * I)‖ ≤
      (1 - r ^ 2) / ‖1 - (r : ℂ) * cexp ((t : ℂ) * I) * v‖ := by
  have hden_ne : 1 - (r : ℂ) * cexp ((t : ℂ) * I) * v ≠ 0 := by
    intro h0
    have h1 : ‖(r : ℂ) * cexp ((t : ℂ) * I) * v‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le,
      Complex.norm_exp_ofReal_mul_I, mul_one] at h1
    nlinarith [hr.1, hr.2, hv]
  have hexp : cexp (-(t : ℂ) * I) * cexp ((t : ℂ) * I) = 1 := by
    rw [← Complex.exp_add]; simp
  have hid : (v - (r : ℂ) * cexp (-(t : ℂ) * I)) / (1 - (r : ℂ) * cexp ((t : ℂ) * I) * v) +
      (r : ℂ) * cexp (-(t : ℂ) * I) =
      (((1 - r ^ 2 : ℝ) : ℂ) * v) / (1 - (r : ℂ) * cexp ((t : ℂ) * I) * v) := by
    rw [div_add' _ _ _ hden_ne]
    congr 1
    push_cast
    linear_combination -(r : ℂ) ^ 2 * v * hexp
  rw [hid, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by nlinarith [hr.1, hr.2] : (0 : ℝ) < 1 - r ^ 2)]
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_right (by nlinarith [hr.1, hr.2]) hv) (norm_nonneg _)

private lemma abs_sin_half_le_norm_one_sub_mul_exp (r : ℝ) (hr : 1 / 2 ≤ r) (θ : ℝ) :
    |Real.sin (θ / 2)| ≤ ‖1 - (r : ℂ) * cexp ((θ : ℂ) * I)‖ := by
  have hsq : |Real.sin (θ / 2)| ^ 2 ≤ ‖1 - (r : ℂ) * cexp ((θ : ℂ) * I)‖ ^ 2 := by
    rw [sq_abs, Complex.sq_norm, Complex.normSq_apply]
    have hre : (1 - (r : ℂ) * cexp ((θ : ℂ) * I)).re = 1 - r * Real.cos θ := by
      simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    have him : (1 - (r : ℂ) * cexp ((θ : ℂ) * I)).im = -(r * Real.sin θ) := by
      simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    rw [hre, him]
    have htrig : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h := Real.cos_two_mul' (θ / 2)
      have h2 : 2 * (θ / 2) = θ := by ring
      rw [h2] at h
      have hcs := Real.cos_sq_add_sin_sq (θ / 2)
      linarith
    nlinarith [sq_nonneg (1 - r), sq_nonneg (Real.sin (θ / 2))]
  nlinarith [abs_nonneg (Real.sin (θ / 2)), norm_nonneg (1 - (r : ℂ) * cexp ((θ : ℂ) * I))]

private lemma volume_exceptional_arc_unit_le (r : ℝ) (hr : 1 / 2 ≤ r) (v : ℂ) (hv : ‖v‖ = 1)
    (δ : ℝ) (hδ : 0 < δ) :
    volume {t ∈ Ioo (0 : ℝ) (2 * π) | ‖1 - (r : ℂ) * cexp ((t : ℂ) * I) * v‖ < δ} ≤
      ENNReal.ofReal (6 * π * δ) := by
  set α : ℝ := Complex.arg v
  have hv_exp : v = cexp ((α : ℂ) * I) := by
    have h := Complex.norm_mul_exp_arg_mul_I v
    rw [hv, Complex.ofReal_one, one_mul] at h
    exact h.symm
  set k : ℤ := ⌊α / (2 * π)⌋
  have hk_le : (k : ℝ) * π ≤ α / 2 := by
    have h1 : (k : ℝ) ≤ α / (2 * π) := Int.floor_le _
    have hpi : 0 < 2 * π := by positivity
    have h2 := mul_le_mul_of_nonneg_right h1 hpi.le
    rw [div_mul_cancel₀ _ hpi.ne'] at h2
    linarith
  have hk_lt : α / 2 < ((k + 1 : ℤ) : ℝ) * π := by
    have h1 : α / (2 * π) < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have hpi : 0 < 2 * π := by positivity
    have h2 := mul_lt_mul_of_pos_right h1 hpi
    rw [div_mul_cancel₀ _ hpi.ne'] at h2
    push_cast
    linarith
  let J : ℤ → Set ℝ := fun m =>
    Ioo (2 * (m : ℝ) * π - α - π * δ) (2 * (m : ℝ) * π - α + π * δ)
  have hsub : {t ∈ Ioo (0 : ℝ) (2 * π) | ‖1 - (r : ℂ) * cexp ((t : ℂ) * I) * v‖ < δ} ⊆
      J k ∪ J (k + 1) ∪ J (k + 2) := by
    intro t ⟨⟨ht0, ht2pi⟩, hnorm⟩
    have hsin : |Real.sin ((t + α) / 2)| < δ := by
      have hmul : (r : ℂ) * cexp ((t : ℂ) * I) * v = (r : ℂ) * cexp (((t + α : ℝ) : ℂ) * I) := by
        rw [hv_exp, mul_assoc, ← Complex.exp_add]
        push_cast
        ring_nf
      rw [hmul] at hnorm
      exact lt_of_le_of_lt (abs_sin_half_le_norm_one_sub_mul_exp r hr (t + α)) hnorm
    set u : ℝ := (t + α) / 2
    have hu_lo : (k : ℝ) * π < u := by dsimp [u]; linarith
    have hu_hi : u < ((k + 2 : ℤ) : ℝ) * π := by
      dsimp [u]
      push_cast at hk_lt ⊢
      linarith
    have hclose_int : ∀ m : ℤ, (m : ℝ) * π ≤ u → u ≤ ((m + 1 : ℤ) : ℝ) * π →
        u - (m : ℝ) * π < (π / 2) * δ ∨ ((m + 1 : ℤ) : ℝ) * π - u < (π / 2) * δ := by
      intro m hm1 hm2
      set y : ℝ := u - (m : ℝ) * π
      have hy0 : 0 ≤ y := by linarith
      have hypi : y ≤ π := by push_cast at hm2; linarith
      have hsin_y : Real.sin y < δ := by
        have h1 : |Real.sin y| = |Real.sin u| := by
          have hu_eq : u = y + (m : ℝ) * π := by ring
          simp [hu_eq, Real.sin_add_int_mul_pi, abs_mul, abs_zpow]
        have hnn : 0 ≤ Real.sin y := Real.sin_nonneg_of_nonneg_of_le_pi hy0 hypi
        rw [← abs_of_nonneg hnn, h1]
        exact hsin
      by_cases hyhalf : y ≤ π / 2
      · left
        have hjordan : 2 / π * y ≤ Real.sin y := Real.mul_le_sin hy0 hyhalf
        have hpi : 0 < π := Real.pi_pos
        have hlt : 2 / π * y < δ := lt_of_le_of_lt hjordan hsin_y
        have := mul_lt_mul_of_pos_left hlt (by positivity : 0 < π / 2)
        have hcancel : π / 2 * (2 / π * y) = y := by field_simp [hpi.ne']
        linarith
      · right
        push Not at hyhalf
        have hpy0 : 0 ≤ π - y := by linarith
        have hpyhalf : π - y ≤ π / 2 := by linarith
        have hjordan : 2 / π * (π - y) ≤ Real.sin (π - y) := Real.mul_le_sin hpy0 hpyhalf
        rw [Real.sin_pi_sub] at hjordan
        have hpi : 0 < π := Real.pi_pos
        have hlt : 2 / π * (π - y) < δ := lt_of_le_of_lt hjordan hsin_y
        have := mul_lt_mul_of_pos_left hlt (by positivity : 0 < π / 2)
        have hcancel : π / 2 * (2 / π * (π - y)) = π - y := by field_simp [hpi.ne']
        have hpy : ((m + 1 : ℤ) : ℝ) * π - u = π - y := by push_cast; ring
        linarith
    by_cases hmid : u ≤ ((k + 1 : ℤ) : ℝ) * π
    · rcases hclose_int k hu_lo.le hmid with hA | hB
      · left; left
        refine ⟨?_, ?_⟩ <;> dsimp [u] at hu_lo hA <;> linarith
      · left; right
        refine ⟨?_, ?_⟩ <;> dsimp [u] at hmid hB <;> linarith
    · push Not at hmid
      have hu_hi' : u ≤ ((k + 1 + 1 : ℤ) : ℝ) * π := by
        have hstep : ((k + 1 + 1 : ℤ) : ℝ) = ((k + 2 : ℤ) : ℝ) := by push_cast; ring
        rw [hstep]
        exact hu_hi.le
      rcases hclose_int (k + 1) hmid.le hu_hi' with hA | hB
      · left; right
        refine ⟨?_, ?_⟩ <;> dsimp [u] at hmid hA <;> linarith
      · right
        have hstep : ((k + 1 + 1 : ℤ) : ℝ) = ((k + 2 : ℤ) : ℝ) := by push_cast; ring
        rw [hstep] at hB
        refine ⟨?_, ?_⟩ <;> dsimp [u] at hu_hi hB <;> linarith
  have hJ_vol : ∀ m : ℤ, volume (J m) = ENNReal.ofReal (2 * π * δ) := by
    intro m
    dsimp [J]
    rw [Real.volume_Ioo]
    congr 1
    ring
  calc volume {t ∈ Ioo (0 : ℝ) (2 * π) | ‖1 - (r : ℂ) * cexp ((t : ℂ) * I) * v‖ < δ}
      ≤ volume (J k ∪ J (k + 1) ∪ J (k + 2)) := measure_mono hsub
    _ ≤ volume (J k ∪ J (k + 1)) + volume (J (k + 2)) := measure_union_le _ _
    _ ≤ volume (J k) + volume (J (k + 1)) + volume (J (k + 2)) :=
        add_le_add (measure_union_le _ _) le_rfl
    _ = ENNReal.ofReal (2 * π * δ) + ENNReal.ofReal (2 * π * δ) + ENNReal.ofReal (2 * π * δ) := by
        rw [hJ_vol, hJ_vol, hJ_vol]
    _ = ENNReal.ofReal (6 * π * δ) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

private lemma volume_exceptional_arc_le (r : ℝ) (hr : 1 / 2 ≤ r) (v : ℂ) (hv : ‖v‖ ≤ 1)
    (δ : ℝ) (hδ : 0 < δ) (hδ_le : δ ≤ 1 / 2) :
    volume {t ∈ Ioo (0 : ℝ) (2 * π) | ‖1 - (r : ℂ) * cexp ((t : ℂ) * I) * v‖ < δ} ≤
      ENNReal.ofReal (6 * π * δ) := by
  by_cases hrv : r * ‖v‖ < 1 / 2
  · have hemp : {t ∈ Ioo (0 : ℝ) (2 * π) | ‖1 - (r : ℂ) * cexp ((t : ℂ) * I) * v‖ < δ} = ∅ := by
      ext t
      simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_and, not_lt]
      intro _
      have hsub : ‖(r : ℂ) * cexp ((t : ℂ) * I) * v‖ = r * ‖v‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
          Complex.norm_exp_ofReal_mul_I, mul_one]
      have htri := norm_sub_norm_le (1 : ℂ) ((r : ℂ) * cexp ((t : ℂ) * I) * v)
      rw [norm_one, hsub] at htri
      linarith
    rw [hemp, measure_empty]
    exact zero_le
  · push Not at hrv
    have hv_pos : 0 < ‖v‖ := by
      by_contra hle
      have hv0 : ‖v‖ ≤ 0 := not_lt.mp hle
      have hr0 : r * ‖v‖ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hv0
      linarith
    let r' : ℝ := r * ‖v‖
    let v' : ℂ := v / (‖v‖ : ℂ)
    have hv'_norm : ‖v'‖ = 1 := by
      dsimp [v']
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hv_pos.le, div_self hv_pos.ne']
    have hmul : ∀ t : ℝ, (r : ℂ) * cexp ((t : ℂ) * I) * v =
        (r' : ℂ) * cexp ((t : ℂ) * I) * v' := fun t => by
      dsimp [r', v']
      have hvc : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv_pos.ne'
      push_cast
      field_simp [hvc]
    simp_rw [hmul]
    exact volume_exceptional_arc_unit_le r' hrv v' hv'_norm δ hδ


end Helpers

/-- Local maximality near `X ^ n - 1` (`lem:local-model`): for `n ≥ 3`, there exists `ε > 0` such
that every centered monic degree-`n` polynomial `p` with critical values in `closedBall 0 1` and
all lower coefficients within `ε` of `X ^ n - 1` satisfies
`lemniscateLength p ≤ lemniscateLength (X ^ n - 1)`. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ ε : ℝ, 0 < ε ∧
    ∀ p : ℂ[X], p.Monic → p.natDegree = n → p.coeff (n - 1) = 0 →
      (∀ c : ℂ, p.derivative.IsRoot c → ‖p.eval c‖ ≤ 1) →
      (∀ j < n - 1, ‖p.coeff j - (X ^ n - 1 : ℂ[X]).coeff j‖ < ε) →
      lemniscateLength p ≤ lemniscateLength (X ^ n - 1)

/-- Degree-dependent lemniscate length bound for monic polynomials with critical values in
`closedBall 0 1`. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ B : ℝ, 0 < B ∧
    ∀ p : ℂ[X], p.Monic → p.natDegree = n →
      (∀ c : ℂ, p.derivative.IsRoot c → ‖p.eval c‖ ≤ 1) →
      lemniscateLength p ≤ ENNReal.ofReal B


theorem main : H1 → H2 →
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn _x Q hqm hqd _hqcoeff hqcv P hP
  have hn2 : 2 ≤ n := by omega
  obtain ⟨B, hB_pos, hB_bound⟩ := h2 n hn
  obtain ⟨d, hd_pos, hdiam_bound⟩ := exists_critVal_diam_threshold hn h1
  have hX_monic : (X ^ n - 1 : ℂ[X]).Monic := by
    have h1lt : (1 : ℂ[X]).natDegree < (X ^ n : ℂ[X]).natDegree := by
      rw [natDegree_one, natDegree_X_pow]; omega
    exact (monic_X_pow n).sub_of_left (degree_lt_degree h1lt)
  have hX_deg : (X ^ n - 1 : ℂ[X]).natDegree = n := by
    have h1lt : (1 : ℂ[X]).natDegree < (X ^ n : ℂ[X]).natDegree := by
      rw [natDegree_one, natDegree_X_pow]; omega
    rw [natDegree_sub_eq_left_of_natDegree_lt h1lt, natDegree_X_pow]
  have hX_cv : ∀ c : ℂ, (X ^ n - 1 : ℂ[X]).derivative.IsRoot c →
      ‖(X ^ n - 1 : ℂ[X]).eval c‖ ≤ 1 := by
    intro c hc
    have hder : (X ^ n - 1 : ℂ[X]).derivative = C (n : ℂ) * X ^ (n - 1) := by
      simp [derivative_X_pow]
    rw [hder, IsRoot, eval_mul, eval_C, eval_pow, eval_X] at hc
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpow0 : c ^ (n - 1) = 0 := (mul_eq_zero.mp hc).resolve_left hn0
    have hc0 : c = 0 := by
      by_contra hcn
      exact (pow_ne_zero (n - 1) hcn) hpow0
    rw [hc0]
    simp [show n ≠ 0 by omega]
  have hL0_ne_top : lemniscateLength (X ^ n - 1) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hB_bound (X ^ n - 1) hX_monic hX_deg hX_cv)
  have hq'_ne : Q.derivative ≠ 0 := by
    have hdeg := natDegree_derivative_of_monic hn2 hqm hqd
    intro h0; rw [h0, natDegree_zero] at hdeg; omega
  let V : Finset ℂ := Q.derivative.roots.toFinset.image (fun x => Q.eval x)
  have hV_le1 : ∀ v ∈ V, ‖v‖ ≤ 1 := by
    intro v hv
    rw [Finset.mem_image] at hv
    obtain ⟨x, hx, rfl⟩ := hv
    rw [Multiset.mem_toFinset, mem_roots hq'_ne] at hx
    exact hqcv x hx
  set C : ℝ := (V.card : ℝ) * (12 * π / d) * B
  have hupper_tend : Tendsto (fun r : ℝ => C * (1 - r ^ 2) ^ (1 - 1 / (n : ℝ)))
      (nhdsWithin 1 (Iio 1)) (nhds 0) := by
    have h1r : Tendsto (fun r : ℝ => 1 - r ^ 2) (nhdsWithin 1 (Iio 1)) (nhds 0) := by
      have hsq : Tendsto (fun r : ℝ => r ^ 2) (nhds (1 : ℝ)) (nhds ((1 : ℝ) ^ 2)) :=
        (continuous_pow 2 : Continuous fun r : ℝ => r ^ 2).continuousAt.tendsto
      have h : Tendsto (fun r : ℝ => (1 : ℝ) - r ^ 2) (nhds (1 : ℝ)) (nhds ((1 : ℝ) - (1 : ℝ) ^ 2)) :=
        tendsto_const_nhds.sub hsq
      simpa using h.mono_left nhdsWithin_le_nhds
    have hexp_pos : (0 : ℝ) < 1 - 1 / (n : ℝ) := by
      have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
      have : 1 / (n : ℝ) < 1 := (div_lt_one (Nat.cast_pos.mpr (by omega))).mpr hn1
      linarith
    have hpow : Tendsto (fun r : ℝ => (1 - r ^ 2) ^ (1 - 1 / (n : ℝ)))
        (nhdsWithin 1 (Iio 1)) (nhds 0) := by
      have h := h1r.rpow_const (p := 1 - 1 / (n : ℝ)) (Or.inr hexp_pos.le)
      rwa [Real.zero_rpow hexp_pos.ne'] at h
    simpa [mul_zero] using hpow.const_mul C
  let r_cut : ℝ := max (max (1 / 2 : ℝ) (1 - d / 2)) (1 - d / 8)
  have hrcut_lt1 : r_cut < 1 := max_lt (max_lt (by norm_num) (by linarith)) (by linarith)
  have hnhds_mem : Ioo r_cut 1 ∈ nhdsWithin (1 : ℝ) (Iio 1) :=
    Ioo_mem_nhdsLT hrcut_lt1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tend
    (Eventually.of_forall fun r => integral_nonneg fun t => le_max_left 0 _) ?_
  filter_upwards [hnhds_mem] with r hr_cut
  have hr_half : 1 / 2 ≤ r := ((le_max_left (1 / 2 : ℝ) _).trans (le_max_left _ _)).trans hr_cut.1.le
  have hr_d2 : 1 - d / 2 ≤ r := ((le_max_right (1 / 2 : ℝ) _).trans (le_max_left _ _)).trans hr_cut.1.le
  have hr_d8 : 1 - d / 8 ≤ r := (le_max_right _ _).trans hr_cut.1.le
  have hr : r ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, hr_cut.2⟩
  have h1r_pos : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  obtain ⟨hP_all, hP_int⟩ := hP r hr
  set δ : ℝ := 2 * (1 - r ^ 2) / d
  have hδ_pos : 0 < δ := div_pos (mul_pos (by norm_num) h1r_pos) hd_pos
  have hδ_le_half : δ ≤ 1 / 2 := by
    have h1r_le : 1 - r ^ 2 ≤ d / 4 := by
      have h1 : 1 - r ≤ d / 8 := by linarith
      have h2 : 1 + r ≤ 2 := by linarith [hr.2]
      calc 1 - r ^ 2 = (1 - r) * (1 + r) := by ring
        _ ≤ (d / 8) * 2 := mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = d / 4 := by ring
    dsimp [δ]
    rw [div_le_div_iff₀ hd_pos (by norm_num)]
    linarith
  let E : Set ℝ := ⋃ v ∈ V,
    {t ∈ Ioo (0 : ℝ) (2 * π) | ‖1 - (r : ℂ) * cexp ((t : ℂ) * I) * v‖ < δ}
  have hE_sub : E ⊆ Ioo (0 : ℝ) (2 * π) := by
    intro t ht
    simp only [E, mem_iUnion] at ht
    obtain ⟨_, _, ht', _⟩ := ht
    exact ht'
  have hE_meas : MeasurableSet E := by
    refine Finset.measurableSet_biUnion V fun v _ => ?_
    refine measurableSet_Ioo.inter ?_
    have hcont : Continuous (fun t : ℝ => ‖1 - (r : ℂ) * cexp ((t : ℂ) * I) * v‖) := by
      fun_prop
    exact isOpen_lt hcont continuous_const |>.measurableSet
  have hE_vol : volume E ≤ ENNReal.ofReal ((V.card : ℝ) * (6 * π * δ)) := by
    calc volume E
        ≤ ∑ v ∈ V, volume {t ∈ Ioo (0 : ℝ) (2 * π) |
            ‖1 - (r : ℂ) * cexp ((t : ℂ) * I) * v‖ < δ} := measure_biUnion_finset_le _ _
      _ ≤ ∑ _v ∈ V, ENNReal.ofReal (6 * π * δ) :=
          Finset.sum_le_sum fun v hv =>
            volume_exceptional_arc_le r hr_half v (hV_le1 v hv) δ hδ_pos hδ_le_half
      _ = (V.card : ℝ≥0∞) * ENNReal.ofReal (6 * π * δ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ENNReal.ofReal ((V.card : ℝ) * (6 * π * δ)) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  set f : ℝ → ℝ := fun t => max 0 ((1 - r ^ 2) ^ (-(1 / (n : ℝ))) *
    ((lemniscateLength (P r t)).toReal - (lemniscateLength (X ^ n - 1)).toReal))
  set M : ℝ := (1 - r ^ 2) ^ (-(1 / (n : ℝ))) * B
  have hM_nonneg : 0 ≤ M :=
    mul_nonneg (Real.rpow_nonneg h1r_pos.le _) hB_pos.le
  have hf_int : IntegrableOn f (Ioo 0 (2 * π)) := by
    have hsub : IntegrableOn (fun t => (lemniscateLength (P r t)).toReal -
        (lemniscateLength (X ^ n - 1)).toReal) (Ioo 0 (2 * π)) :=
      hP_int.sub (integrableOn_const (hs := measure_Ioo_lt_top.ne))
    have hmul : IntegrableOn (fun t => (1 - r ^ 2) ^ (-(1 / (n : ℝ))) *
        ((lemniscateLength (P r t)).toReal - (lemniscateLength (X ^ n - 1)).toReal))
        (Ioo 0 (2 * π)) := hsub.const_mul _
    have hzero : IntegrableOn (fun _ : ℝ => (0 : ℝ)) (Ioo 0 (2 * π)) :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne)
    exact hzero.sup hmul
  have hind_int : IntegrableOn (E.indicator (fun _ => M)) (Ioo 0 (2 * π)) :=
    (integrableOn_const (hs := measure_Ioo_lt_top.ne)).indicator hE_meas
  have hpt : ∀ t ∈ Ioo (0 : ℝ) (2 * π), f t ≤ E.indicator (fun _ => M) t := by
    intro t ht
    obtain ⟨hPm, hPd, hP_le1, hPmob⟩ := hP_all t
    by_cases htE : t ∈ E
    · rw [indicator_of_mem htE]
      refine max_le hM_nonneg ?_
      have hP_le : (lemniscateLength (P r t)).toReal ≤ B :=
        ENNReal.toReal_le_of_le_ofReal hB_pos.le (hB_bound (P r t) hPm hPd hP_le1)
      have h0_le : 0 ≤ (lemniscateLength (X ^ n - 1)).toReal := ENNReal.toReal_nonneg
      exact mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg h1r_pos.le _)
    · rw [indicator_of_notMem htE]
      have hhalf : ∀ y, (P r t).derivative.IsRoot y →
          ‖(P r t).eval y + (r : ℂ) * cexp (-(t : ℂ) * I)‖ ≤ d / 2 := by
        intro y hy
        obtain ⟨z, hz, heq⟩ := hPmob y hy
        have hv_mem : Q.eval z ∈ V :=
          Finset.mem_image.mpr ⟨z, Multiset.mem_toFinset.mpr ((mem_roots hq'_ne).mpr hz), rfl⟩
        have hge : δ ≤ ‖1 - (r : ℂ) * cexp ((t : ℂ) * I) * Q.eval z‖ := by
          by_contra hlt
          push Not at hlt
          exact htE (mem_iUnion.mpr ⟨Q.eval z, mem_iUnion.mpr ⟨hv_mem, ht, hlt⟩⟩)
        rw [heq]
        refine (mobius_add_conj_beta_le r hr t (Q.eval z) (hqcv z hz)).trans ?_
        rw [div_le_iff₀ (lt_of_lt_of_le hδ_pos hge)]
        calc 1 - r ^ 2 = d / 2 * δ := by dsimp [δ]; field_simp [hd_pos.ne']
          _ ≤ d / 2 * ‖1 - (r : ℂ) * cexp ((t : ℂ) * I) * Q.eval z‖ :=
              mul_le_mul_of_nonneg_left hge (half_pos hd_pos).le
      have hdiam : ∀ y₁ y₂, (P r t).derivative.IsRoot y₁ → (P r t).derivative.IsRoot y₂ →
          ‖(P r t).eval y₁ - (P r t).eval y₂‖ ≤ d := by
        intro y₁ y₂ hy₁ hy₂
        have htri : (P r t).eval y₁ - (P r t).eval y₂ =
            ((P r t).eval y₁ + (r : ℂ) * cexp (-(t : ℂ) * I)) -
            ((P r t).eval y₂ + (r : ℂ) * cexp (-(t : ℂ) * I)) := by ring
        rw [htri]
        calc ‖((P r t).eval y₁ + (r : ℂ) * cexp (-(t : ℂ) * I)) -
              ((P r t).eval y₂ + (r : ℂ) * cexp (-(t : ℂ) * I))‖
            ≤ ‖(P r t).eval y₁ + (r : ℂ) * cexp (-(t : ℂ) * I)‖ +
              ‖(P r t).eval y₂ + (r : ℂ) * cexp (-(t : ℂ) * I)‖ := norm_sub_le _ _
          _ ≤ d / 2 + d / 2 := add_le_add (hhalf y₁ hy₁) (hhalf y₂ hy₂)
          _ = d := add_halves d
      have hcv_band : ∀ y, (P r t).derivative.IsRoot y →
          1 - d ≤ ‖(P r t).eval y‖ ∧ ‖(P r t).eval y‖ ≤ 1 := by
        intro y hy
        refine ⟨?_, hP_le1 y hy⟩
        have h1 : ‖-(r : ℂ) * cexp (-(t : ℂ) * I)‖ = r := by
          rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr.1.le,
            show -(t : ℂ) * I = ((-t : ℝ) : ℂ) * I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, mul_one]
        have htri := norm_sub_norm_le (-(r : ℂ) * cexp (-(t : ℂ) * I)) ((P r t).eval y)
        rw [h1, show -(r : ℂ) * cexp (-(t : ℂ) * I) - (P r t).eval y =
            -((P r t).eval y + (r : ℂ) * cexp (-(t : ℂ) * I)) by ring, norm_neg] at htri
        have := hhalf y hy
        linarith
      have hlen_le : lemniscateLength (P r t) ≤ lemniscateLength (X ^ n - 1) :=
        hdiam_bound (P r t) hPm hPd hcv_band hdiam
      have htoReal : (lemniscateLength (P r t)).toReal ≤ (lemniscateLength (X ^ n - 1)).toReal :=
        ENNReal.toReal_mono hL0_ne_top hlen_le
      exact max_le le_rfl (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg h1r_pos.le _)
        (sub_nonpos.mpr htoReal))
  have hbound_nonneg : 0 ≤ (V.card : ℝ) * (6 * π * δ) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) hδ_pos.le)
  calc ∫ t in Ioo (0 : ℝ) (2 * π), f t
      ≤ ∫ t in Ioo (0 : ℝ) (2 * π), E.indicator (fun _ => M) t :=
        setIntegral_mono_on hf_int hind_int measurableSet_Ioo hpt
    _ = ∫ t in E, M := by
        rw [setIntegral_indicator hE_meas, inter_eq_right.mpr hE_sub]
    _ = (volume E).toReal * M := by
        rw [setIntegral_const, smul_eq_mul, Measure.real]
    _ ≤ ((V.card : ℝ) * (6 * π * δ)) * M :=
        mul_le_mul_of_nonneg_right (ENNReal.toReal_le_of_le_ofReal hbound_nonneg hE_vol) hM_nonneg
    _ = C * (1 - r ^ 2) ^ (1 - 1 / (n : ℝ)) := by
        have hrpow : (1 - r ^ 2) * (1 - r ^ 2) ^ (-(1 / (n : ℝ))) =
            (1 - r ^ 2) ^ (1 - 1 / (n : ℝ)) := by
          rw [Real.rpow_sub h1r_pos, Real.rpow_one, Real.rpow_neg h1r_pos.le]
          ring
        dsimp only [C, δ, M]
        calc (V.card : ℝ) * (6 * π * (2 * (1 - r ^ 2) / d)) *
              ((1 - r ^ 2) ^ (-(1 / (n : ℝ))) * B)
            = (V.card : ℝ) * (12 * π / d) * B *
              ((1 - r ^ 2) * (1 - r ^ 2) ^ (-(1 / (n : ℝ)))) := by ring
          _ = (V.card : ℝ) * (12 * π / d) * B *
              (1 - r ^ 2) ^ (1 - 1 / (n : ℝ)) := by rw [hrpow]

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

