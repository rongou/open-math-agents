import OMAStatements.S_mo_457970
import Mathlib

open OMA.S_mo_457970
open scoped BigOperators
open Real Set

namespace OMA.P_mo_457970

lemma jacobi (ω v : ℝ) :
    jacobiMode ω v 0 = 0 ∧ jacobiMode ω v 1 = v ∧
    (∀ t : ℝ, HasDerivAt (jacobiMode ω v) (jacobiModeDeriv ω v t) t ∧
      HasDerivAt (jacobiModeDeriv ω v) (ω ^ 2 * jacobiMode ω v t) t) ∧
    jacobiModeDeriv ω v 1 = hessKernel ω * v := by
  by_cases h : ω = 0
  · subst ω
    have hJ : jacobiMode 0 v = (fun t => t * v) := by
      funext t
      simp [jacobiMode]
    have hD : jacobiModeDeriv 0 v = (fun _ => v) := by
      funext t
      simp [jacobiModeDeriv]
    rw [hJ, hD]
    refine ⟨by simp, by simp, ?_, by simp [hessKernel]⟩
    intro t
    constructor
    · simpa using (hasDerivAt_id' t).mul_const v
    · simpa using hasDerivAt_const t v
  · have hs := Real.sinh_ne_zero.mpr h
    have hJ : jacobiMode ω v = (fun t => sinh (ω * t) / sinh ω * v) := by
      funext t
      simp [jacobiMode, h]
    have hD : jacobiModeDeriv ω v = (fun t => ω * cosh (ω * t) / sinh ω * v) := by
      funext t
      simp [jacobiModeDeriv, h]
    rw [hJ, hD]
    refine ⟨by simp, by simp [hs], ?_, by simp [hessKernel, h]⟩
    intro t
    have hl : HasDerivAt (fun t : ℝ => ω * t) ω t := by
      simpa using (hasDerivAt_id' t).const_mul ω
    constructor
    · have hd := (hl.sinh.div_const (sinh ω)).mul_const v
      convert hd using 1 <;> first | rfl | ring
    · have hd := ((hl.cosh.const_mul ω).div_const (sinh ω)).mul_const v
      convert hd using 1 <;> first | rfl | ring

lemma kernel_even (u : ℝ) : hessKernel (-u) = hessKernel u := by
  by_cases h : u = 0
  · simp [h]
  · simp [hessKernel, h, Real.cosh_neg, Real.sinh_neg]

lemma kernel_positive (u : ℝ) (hu : 0 < u) :
    1 < hessKernel u ∧ hessKernel u ≤ 1 + u := by
  have hm : StrictMonoOn (fun t : ℝ => t * cosh t - sinh t) (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
    · exact ((continuous_id.mul continuous_cosh).sub continuous_sinh).continuousOn
    · intro t ht
      rw [interior_Ici, mem_Ioi] at ht
      have hd := ((hasDerivAt_id' t).mul (hasDerivAt_cosh t)).sub (hasDerivAt_sinh t)
      change 0 < deriv (((fun x : ℝ => x) * cosh) - sinh) t
      rw [hd.deriv]
      have hp := mul_pos ht (sinh_pos_iff.mpr ht)
      linarith
  have hl := hm (show (0 : ℝ) ∈ Ici (0 : ℝ) from mem_Ici.mpr le_rfl)
    (show u ∈ Ici (0 : ℝ) from mem_Ici.mpr hu.le) hu
  simp only [zero_mul, sinh_zero, sub_zero, zero_sub, neg_zero] at hl
  have hs := sinh_pos_iff.mpr hu
  have hes : exp (-u) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have haux := mul_le_mul_of_nonneg_left hes hu.le
  rw [← cosh_sub_sinh] at haux
  have hsu := self_le_sinh_iff.mpr hu.le
  simp only [hessKernel, if_neg hu.ne']
  constructor
  · apply (lt_div_iff₀ hs).2
    linarith
  · apply (div_le_iff₀ hs).2
    nlinarith

lemma kernel_bounds (u : ℝ) :
    hessKernel (-u) = hessKernel u ∧ 1 ≤ hessKernel u ∧
    (hessKernel u = 1 ↔ u = 0) ∧ hessKernel u ≤ 1 + |u| := by
  refine ⟨kernel_even u, ?_⟩
  rcases lt_trichotomy u 0 with h | h | h
  · have H := kernel_positive (-u) (by linarith)
    rw [kernel_even] at H
    exact ⟨H.1.le, ⟨fun he => False.elim (H.1.ne he.symm), fun he => False.elim (h.ne he)⟩,
      by simpa [abs_of_neg h] using H.2⟩
  · simp [h, hessKernel]
  · have H := kernel_positive u h
    exact ⟨H.1.le, ⟨fun he => False.elim (H.1.ne he.symm), fun he => False.elim (h.ne' he)⟩,
      by simpa [abs_of_pos h] using H.2⟩

lemma quad (n d : Nat) (hn : 0 < n)
    (lam : Fin n → Fin d → ℝ) (V : Fin n → Fin d → Fin d → ℝ) (normSq Dmax : ℝ)
    (hV : ∀ i : Fin n, ∑ j : Fin d, ∑ k : Fin d, (V i j k)^2 = normSq)
    (hD : ∀ i j k, |lam i j - lam i k| / 2 ≤ Dmax) (hD0 : 0 ≤ Dmax) :
    2 * normSq ≤ karcherHessQuad lam V ∧
    karcherHessQuad lam V ≤ 2 * (1 + Dmax) * normSq ∧
    ((∀ i j k, lam i j = lam i k) → karcherHessQuad lam V = 2 * normSq) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsum : (∑ i : Fin n, ∑ j : Fin d, ∑ k : Fin d, (V i j k)^2) = n * normSq := by
    simp [hV]
  have hlo : (∑ i : Fin n, ∑ j : Fin d, ∑ k : Fin d, (V i j k)^2) ≤
      ∑ i : Fin n, ∑ j : Fin d, ∑ k : Fin d, hessKernel ((lam i j - lam i k)/2) * (V i j k)^2 := by
    iterate 3 apply Finset.sum_le_sum; intro _ _
    exact le_mul_of_one_le_left (sq_nonneg _) (kernel_bounds _).2.1
  have hhi : (∑ i : Fin n, ∑ j : Fin d, ∑ k : Fin d, hessKernel ((lam i j - lam i k)/2) * (V i j k)^2) ≤
      ∑ i : Fin n, ∑ j : Fin d, ∑ k : Fin d, (1 + Dmax) * (V i j k)^2 := by
    apply Finset.sum_le_sum; intro i _
    apply Finset.sum_le_sum; intro j _
    apply Finset.sum_le_sum; intro k _
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact (kernel_bounds _).2.2.2.trans (by simpa [abs_div] using add_le_add_left (hD i j k) 1)
  simp only [← Finset.mul_sum, hsum] at hhi
  rw [hsum] at hlo
  unfold karcherHessQuad
  refine ⟨?_, ?_, ?_⟩
  · calc
      2 * normSq = (2 / (n : ℝ)) * (n * normSq) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hlo (by positivity)
  · calc
      _ ≤ (2 / (n : ℝ)) * ((1 + Dmax) * (n * normSq)) :=
        mul_le_mul_of_nonneg_left hhi (by positivity)
      _ = _ := by field_simp
  · intro h
    have hdif : ∀ i j k, lam i j - lam i k = 0 := fun i j k => sub_eq_zero.mpr (h i j k)
    simp [hdif, hessKernel, hV]
    field_simp

lemma log_geo (a x w t : ℝ) (ha : a ≠ 0) (hx : x ≠ 0) :
    log (a / (x * exp (t*w))) = log a - log x - t*w := by
  rw [log_div ha (mul_ne_zero hx (exp_ne_zero _)), log_mul hx (exp_ne_zero _), log_exp]
  ring

lemma log_geo_rev (a x w t : ℝ) (ha : a ≠ 0) (hx : x ≠ 0) :
    log (x * exp (t*w) / a) = log x - log a + t*w := by
  rw [log_div (mul_ne_zero hx (exp_ne_zero _)) ha, log_mul hx (exp_ne_zero _), log_exp]
  ring

lemma scalar (n : Nat) (hn : 0 < n) (A : Fin n → ℝ) (ha : ∀ i, 0 < A i)
    (x v : ℝ) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => karcher1D A (x * exp (t * (v / x))))
        ((2 / (n : ℝ)) * (∑ i : Fin n, log (x / A i)) * (v / x)) 0 ∧
    HasDerivAt (fun t : ℝ => (2 / (n : ℝ)) *
        (∑ i : Fin n, log (x * exp (t * (v / x)) / A i)) * (v / x))
        (2 * (v / x)^2) 0 ∧
    ((∑ i : Fin n, log (x / A i) = 0) ↔
        x = exp ((1 / (n : ℝ)) * ∑ i : Fin n, log (A i))) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hlog : ∀ i, log (x / A i) = log x - log (A i) :=
    fun i => log_div hx.ne' (ha i).ne'
  have hd : HasDerivAt (fun t : ℝ => t * (v/x)) (v/x) 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).mul_const (v/x)
  have h1 (i : Fin n) : HasDerivAt
      (fun t : ℝ => (log (A i) - log x - t * (v/x))^2)
      (2 * (log x - log (A i)) * (v/x)) 0 := by
    have hh : HasDerivAt (fun t : ℝ => log (A i) - log x - t * (v/x)) (0 - v/x) 0 :=
      (hasDerivAt_const (0 : ℝ) (log (A i) - log x)).sub hd
    convert hh.fun_pow 2 using 1 <;> first | rfl | (simp; ring) | ring
  have h2 (i : Fin n) : HasDerivAt
      (fun t : ℝ => log x - log (A i) + t * (v/x)) (v/x) 0 := by
    have hh : HasDerivAt (fun t : ℝ => log x - log (A i) + t * (v/x)) (0 + v/x) 0 :=
      (hasDerivAt_const (0 : ℝ) (log x - log (A i))).add hd
    rw [zero_add] at hh
    exact hh
  refine ⟨?_, ?_, ?_⟩
  · simp only [karcher1D, log_geo _ _ _ _ (ha _).ne' hx.ne', hlog]
    convert (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => h1 i)).const_mul (1 / (n : ℝ)) using 1
    all_goals first | rfl | (simp only [← Finset.sum_mul, ← Finset.mul_sum]; ring) | ring
  · simp only [log_geo_rev _ _ _ _ (ha _).ne' hx.ne']
    convert ((HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => h2 i)).const_mul (2 / (n : ℝ))).mul_const (v/x) using 1
    all_goals try rfl
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp <;> ring
  · simp only [hlog, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have he : (x = exp ((1 / (n : ℝ)) * ∑ i : Fin n, log (A i))) ↔
        log x = (1 / (n : ℝ)) * ∑ i : Fin n, log (A i) := by
      constructor
      · intro he
        rw [he, log_exp]
      · intro he
        rw [← he, exp_log hx]
    rw [he]
    constructor <;> intro h <;> field_simp at * <;> linarith

end OMA.P_mo_457970

open OMA.P_mo_457970

theorem OMA.solution : type_of% @OMA.S_mo_457970.main := by
  exact ⟨jacobi, kernel_bounds, quad, scalar⟩
