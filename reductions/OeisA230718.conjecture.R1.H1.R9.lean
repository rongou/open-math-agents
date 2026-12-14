import OMAReductions.R_OeisA230718_conjecture_R1
import Mathlib

/-! A logarithmic endpoint window for long A230718 suffixes. The normalized
consecutive powers are squeezed between two geometric progressions. A
quantitative Bernoulli bound turns the geometric tail into an integer
endpoint restriction. -/

namespace OMA.R_OeisA230718_conjecture_R1_H1_R9

open Finset

private noncomputable def step (N : ℕ) : ℝ := ((N:ℝ)-1)/N
private noncomputable def ratio (N j : ℕ) : ℝ := ((N:ℝ)-j)/N

private theorem ratio_nonneg {N j : ℕ} (hj : j ≤ N) : 0 ≤ ratio N j := by
  exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast hj)) (by positivity)

private theorem step_nonneg {N : ℕ} (hN : 1 ≤ N) : 0 ≤ step N := by
  simpa [ratio,step] using (ratio_nonneg (j := 1) hN)

private theorem step_pos {N : ℕ} (hN : 2 ≤ N) : 0 < step N := by
  unfold step
  exact div_pos (sub_pos.mpr (by exact_mod_cast (show 1 < N by omega))) (by positivity)

private theorem step_lt_one {N : ℕ} (hN : 0 < N) : step N < 1 := by
  unfold step
  apply (div_lt_iff₀ (by positivity : 0 < (N:ℝ))).mpr
  linarith

private theorem ratio_gap (N M j : ℕ) (hN : 0 < N) (hM : 0 < M) :
    ratio N (j+1) - ratio N j * step M = ((N:ℝ)-j-M)/((N:ℝ)*M) := by
  unfold ratio step
  push_cast
  field_simp
  ring

private theorem ratio_upper {N : ℕ} (hN : 0 < N) (j : ℕ) : ratio N j ≤ step N ^ j := by
  induction j with
  | zero => simp [ratio, Nat.ne_of_gt hN]
  | succ j ih =>
    rw [pow_succ]
    have hg := ratio_gap N N j hN hN
    have hh : ((N:ℝ)-j-N)/((N:ℝ)*N) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    exact (by linarith : ratio N (j+1) ≤ ratio N j * step N).trans
      (mul_le_mul_of_nonneg_right ih (step_nonneg hN))

private theorem ratio_lower {N M : ℕ} (hN : 0 < N) (hM : 1 ≤ M)
    (j : ℕ) (hj : M+j ≤ N+1) : step M ^ j ≤ ratio N j := by
  induction j with
  | zero => simp [ratio, Nat.ne_of_gt hN]
  | succ j ih =>
    rw [pow_succ]
    have hg := ratio_gap N M j hN hM
    have hcast : ((j:ℝ)+M) ≤ N := by exact_mod_cast (show j+M ≤ N by omega)
    have hh : 0 ≤ ((N:ℝ)-j-M)/((N:ℝ)*M) :=
      div_nonneg (by linarith) (by positivity)
    exact (mul_le_mul_of_nonneg_right (ih (by omega)) (step_nonneg hM)).trans
      (by linarith)

private theorem geom_identity (r : ℝ) (L : ℕ) :
    (1-r)*(∑ j ∈ range L, r^(j+1)) = r-r^(L+1) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ, mul_add, ih, pow_succ r (L+1)]
    ring

private theorem normalized_sum {n k N : ℕ} (hN : 0 < N) (hk : k ≤ N)
    (hs : (∑ i ∈ Ico k N, i^n) = N^n) :
    (∑ j ∈ range (N-k), ratio N (j+1)^n) = 1 := by
  have hnz : (N:ℝ)^n ≠ 0 := by positivity
  have hsR : (∑ i ∈ Ico k N, (i:ℝ)^n) = (N:ℝ)^n := by exact_mod_cast hs
  have hrev : (∑ j ∈ range (N-k), ((N:ℝ)-(j+1:ℕ))^n) = (N:ℝ)^n := by
    rw [← hsR, sum_Ico_eq_sum_range, ← sum_range_reflect]
    apply sum_congr rfl
    intro j hj
    have h := mem_range.mp hj
    have he : N-(N-k-1-j+1) = k+j := by omega
    congr 1
    rw [← Nat.cast_sub (by omega : N-k-1-j+1 ≤ N), he]
  unfold ratio
  simp only [div_pow, ← sum_div, hrev, div_self hnz]

/-- An endpoint crosses the half-power threshold when its final summand
exceeds half the endpoint power. -/
private def Crosses (n N : ℕ) : Prop := 2*(N-1)^n > N^n

private theorem crosses_iff {n N : ℕ} (hN : 0 < N) :
    Crosses n N ↔ 1 < 2*step N^n := by
  have hNp : 0 < (N:ℝ)^n := by positivity
  unfold Crosses step
  rw [div_pow, ← mul_div_assoc, lt_div_iff₀ hNp, one_mul]
  have hval : ((N:ℝ)-1) = ((N-1:ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ N)]
    norm_num
  rw [hval]
  exact_mod_cast (show N^n < 2*(N-1)^n ↔ N^n < 2*(N-1)^n from Iff.rfl)

/-- Every solution lies above the half-power threshold, independently of
the exponent's parity or any congruence restrictions. -/
theorem crosses_of_eq {n k N : ℕ} (hN : 2 ≤ N) (hk : k ≤ N)
    (hs : (∑ i ∈ Ico k N, i^n) = N^n) : Crosses n N := by
  let r := step N^n
  have hr : 0 < r := pow_pos (step_pos hN) _
  have hrle : r ≤ 1 := pow_le_one₀ (step_pos hN).le (step_lt_one (by omega)).le
  have hsum : 1 ≤ ∑ j ∈ range (N-k), r^(j+1) := by
    rw [← normalized_sum (by omega) hk hs]
    apply sum_le_sum
    intro j hj
    have h := mem_range.mp hj
    have hu := pow_le_pow_left₀ (ratio_nonneg (show j+1 ≤ N by omega))
      (ratio_upper (by omega : 0 < N) (j+1)) n
    simpa [r, ← pow_mul, Nat.mul_comm] using hu
  have hh := mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hrle)
  rw [geom_identity, mul_one] at hh
  have hpos := pow_pos hr (N-k+1)
  exact (crosses_iff (by omega)).mpr (by change 1 < 2*r; linarith)

/-- The universal lower bound N > n / log 2, without a length hypothesis. -/
theorem logarithmic_endpoint_lower {n k N : ℕ} (hN : 2 ≤ N) (hk : k ≤ N)
    (hs : (∑ i ∈ Ico k N, i^n) = N^n) : (n:ℝ) < (N:ℝ)*Real.log 2 := by
  have hc := (crosses_iff (by omega)).mp (crosses_of_eq hN hk hs)
  have he : step N ≤ Real.exp (-(1/(N:ℝ))) := by
    have hh := Real.add_one_le_exp (-(1/(N:ℝ)))
    have hh' : step N = 1-1/(N:ℝ) := by
      unfold step
      field_simp
    linarith
  have hh := pow_le_pow_left₀ (step_pos hN).le he n
  rw [← Real.exp_nat_mul] at hh
  have hhalf : Real.exp (-Real.log 2) = 1/2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ)<2)]
    norm_num
  have hl := Real.exp_lt_exp.mp (show Real.exp (-Real.log 2) <
      Real.exp ((n:ℝ)*(-(1/(N:ℝ)))) from by rw [hhalf]; linarith)
  have hl' : (n:ℝ)/(N:ℝ) < Real.log 2 := by rw [mul_neg, mul_one_div] at hl; linarith
  simpa [mul_comm] using (div_lt_iff₀ (by positivity : 0 < (N:ℝ))).mp hl'

private theorem step_pow_le_three_fourths {n M : ℕ}
    (hM : 2 ≤ M) (hbound : M ≤ 3*n) : step M^n ≤ 3/4 := by
  have hden : 0 < (M:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < M by omega))
  have hr : 0 < step M^n := pow_pos (step_pos hM) _
  have h1 : (1:ℝ)/3 ≤ (n:ℝ)/((M:ℝ)-1) := by
    apply (le_div_iff₀ hden).mpr
    have hm : (M:ℝ) ≤ 3*(n:ℝ) := by exact_mod_cast hbound
    linarith
  have hnon : 0 ≤ (1:ℝ)/((M:ℝ)-1) := by positivity
  have hb := one_add_mul_le_pow (by linarith : (-2:ℝ) ≤ 1/((M:ℝ)-1)) n
  rw [show (1:ℝ)+1/((M:ℝ)-1) = (step M)⁻¹ by
    unfold step; rw [inv_div]; field_simp; ring, inv_pow] at hb
  have hfac : (4:ℝ)/3 ≤ 1+(n:ℝ)*(1/((M:ℝ)-1)) := by rwa [mul_one_div, show (4:ℝ)/3 = 1+1/3 by norm_num, add_le_add_iff_left]
  have hh := (le_inv_mul_iff₀ hr).mp (by simpa [one_div] using hfac.trans hb :
    (4:ℝ)/3 ≤ (step M^n)⁻¹ * 1)
  linarith

private theorem geometric_lower_at_shift {n k N J : ℕ} (hN : 0 < N) (hk : k ≤ N)
    (hJ : J ≤ N-k) (_hJp : 0 < J) (hs : (∑ i ∈ Ico k N, i^n) = N^n) :
    let M := N-J+1
    2*step M^n - 1 ≤ (step M^n)^(J+1) := by
  let M := N-J+1
  let r := step M^n
  change 2*r-1 ≤ r^(J+1)
  have hrle : r ≤ 1 := pow_le_one₀ (step_nonneg (by dsimp [M]; omega))
    (step_lt_one (by dsimp [M]; omega)).le
  have hsum : (∑ j ∈ range J, r^(j+1)) ≤ 1 := by
    rw [← normalized_sum hN hk hs]
    calc
      _ ≤ ∑ j ∈ range J, ratio N (j+1)^n := by
        apply sum_le_sum
        intro j hj
        have h := mem_range.mp hj
        have hu := pow_le_pow_left₀ (pow_nonneg (step_nonneg (by dsimp [M]; omega : 1 ≤ M)) _)
          (ratio_lower hN (by dsimp [M]; omega) (j+1) (by dsimp [M]; omega)) n
        simpa [r, ← pow_mul, Nat.mul_comm] using hu
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono hJ)
        (fun j hj _ => pow_nonneg (ratio_nonneg (by have := mem_range.mp hj; omega)) _)
  have hh := mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hrle)
  rw [geom_identity, mul_one] at hh
  linarith

private theorem threshold_growth {n B M : ℕ}
    (hn : 0 < n) (hB : 2 ≤ B) (hBM : B < M) (hMn : M ≤ 3*n)
    (hcross : Crosses n B) : 1/(9*(n:ℝ)) < 2*step M^n-1 := by
  let z : ℝ := ((M:ℝ)-B)/((M:ℝ)*((B:ℝ)-1))
  have hB1 : 0 < (B:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < B by omega))
  have hM0 : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hn0 : 0 < (n:ℝ) := by positivity
  have hz0 : 0 ≤ z := div_nonneg
    (sub_nonneg.mpr (by exact_mod_cast hBM.le)) (mul_nonneg hM0.le hB1.le)
  have hz : step M = step B * (1+z) := by
    dsimp [step,z]
    field_simp
    ring
  have hB' := (crosses_iff (by omega)).mp hcross
  have hbern := one_add_mul_le_pow (by linarith : (-2:ℝ) ≤ z) n
  have hpos : 0 < (1+z)^n := pow_pos (by linarith) _
  have hmul := mul_lt_mul_of_pos_right hB' hpos
  have hgap : (n:ℝ)*z < 2*step M^n-1 := by
    rw [hz,mul_pow]
    nlinarith only [hbern, hmul]
  have hden : (M:ℝ)*((B:ℝ)-1) ≤ (3*(n:ℝ))*(3*(n:ℝ)) := by
    have hm : (M:ℝ) ≤ 3*(n:ℝ) := by exact_mod_cast hMn
    have hb : (B:ℝ) ≤ 3*(n:ℝ) := by exact_mod_cast (show B ≤ 3*n by omega)
    exact mul_le_mul hm (by linarith) hB1.le (by positivity)
  have hnum : (1:ℝ) ≤ (M:ℝ)-B := by
    have hh : ((B+1:ℕ):ℝ) ≤ M := by exact_mod_cast (show B+1 ≤ M by omega)
    push_cast at hh
    linarith
  have hcore : 1/(9*(n:ℝ)) ≤ (n:ℝ)*z := by
    dsimp [z]
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (mul_pos hM0 hB1)).mpr
    rw [div_mul_eq_mul_div, one_mul]
    apply (div_le_iff₀ (by positivity : 0 < 9*(n:ℝ))).mpr
    have hmul₂ := mul_le_mul_of_nonneg_right hnum (show 0 ≤ (n:ℝ)*(9*(n:ℝ)) by positivity)
    nlinarith only [hden,hmul₂]
  exact hcore.trans_lt hgap

/-- An explicit finite-length endpoint window around any earlier threshold
crossing. In particular it applies at the very first crossing. -/
theorem endpoint_window {n k N B J : ℕ} (hn : 0 < n) (hN : 3 ≤ N)
    (hk : k ≤ N) (hp : (N-1)^n + (N-2)^n ≤ N^n)
    (hs : (∑ i ∈ Ico k N, i^n) = N^n)
    (hB : 2 ≤ B) (hcross : Crosses n B)
    (hj : 0 < J) (hlen : J ≤ N-k) (hsmall : (3/4:ℝ)^(J+1) ≤ 1/(9*(n:ℝ))) :
    N < B+J := by
  by_contra! h
  let M := N-J+1
  have hBM : B < M := by dsimp [M]; omega
  have hbound := OMA.R_OeisA230718_conjecture_R1.endpoint_bound hn (by omega) hp
  have hMbound : M ≤ 3*n := by dsimp [M]; omega
  have hr := step_pow_le_three_fourths (by omega : 2 ≤ M) hMbound
  have hu := geometric_lower_at_shift (by omega) hk hlen hj hs
  change 2*step M^n-1 ≤ (step M^n)^(J+1) at hu
  exact (not_le_of_gt (threshold_growth hn hB hBM hMbound hcross))
    ((hu.trans (pow_le_pow_left₀ (pow_nonneg (step_nonneg (by omega)) _) hr _)).trans hsmall)

/-- A sufficient length, logarithmic in the exponent, for the explicit window. -/
private def windowSize (n : ℕ) : ℕ := 3*(Nat.log 2 (9*n)+1)

private theorem small_at_windowSize {n : ℕ} (hn : 0 < n) :
    (3/4:ℝ)^(windowSize n+1) ≤ 1/(9*(n:ℝ)) := by
  let v := Nat.log 2 (9*n)+1
  have hv : (9:ℝ)*n < (2:ℝ)^v := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (9*n))
  have h₁ : (3/4:ℝ)^(windowSize n+1) ≤ (3/4:ℝ)^(3*v) := by
    rw [show windowSize n = 3*v by rfl, pow_succ]
    nlinarith only [pow_nonneg (by norm_num : (0:ℝ) ≤ 3/4) (3*v)]
  have h₂ : (3/4:ℝ)^(3*v) ≤ (1/2:ℝ)^v := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h₃ : (1/2:ℝ)^v ≤ 1/(9*(n:ℝ)) := by
    rw [div_pow, one_pow]
    exact one_div_le_one_div_of_le (by positivity) hv.le
  exact h₁.trans (h₂.trans h₃)

/-- A witness with a sufficiently long suffix must lie in the logarithmic
window above the first half-power threshold. -/
theorem logarithmic_endpoint_window {n k N : ℕ} (hn : 0 < n) (hN : 3 ≤ N)
    (hk : k ≤ N) (hp : (N-1)^n + (N-2)^n ≤ N^n)
    (hs : (∑ i ∈ Ico k N, i^n) = N^n) :
    ∃ B ≤ N, Crosses n B ∧ (∀ b < B, ¬ Crosses n b) ∧
      (windowSize n ≤ N-k → N < B+windowSize n) := by
  classical
  have hc := crosses_of_eq (by omega) hk hs
  let ex : ∃ B, Crosses n B := ⟨N,hc⟩
  let B := Nat.find ex
  have hb : Crosses n B := Nat.find_spec ex
  have hB : 2 ≤ B := by
    by_contra! hl
    have h : B = 0 ∨ B = 1 := by omega
    rcases h with hz|ho
    · simp [Crosses,hz,zero_pow hn.ne'] at hb
    · simp [Crosses,ho,zero_pow hn.ne'] at hb
  refine ⟨B,Nat.find_min' ex hc,hb,fun b h => Nat.find_min ex h,fun h => ?_⟩
  exact endpoint_window hn hN hk hp hs hB hb (by unfold windowSize; omega) h (small_at_windowSize hn)

private def WindowObstruction : Prop :=
  ∀ n k N : ℕ, 3 < n → 3 ≤ N → k ∈ Icc 1 (N-2) →
    (N-1)^n+(N-2)^n ≤ N^n → (∑ i ∈ Ico k N, i^n) = N^n →
    (n:ℝ) < (N:ℝ)*Real.log 2 ∧
    ∃ B ≤ N, Crosses n B ∧ (∀ b < B, ¬ Crosses n b) ∧
      (windowSize n ≤ N-k → N < B+windowSize n)

def H1 : Prop := WindowObstruction

theorem window_test : H1 := by
  intro n k N hn hN hk hp hs
  have hh := (mem_Icc.mp hk).2
  exact ⟨logarithmic_endpoint_lower (by omega) (by omega) hs,
    logarithmic_endpoint_window (by omega) hN (by omega) hp hs⟩

def H2 : Prop :=
  WindowObstruction →
  ∃ n N k : ℕ, 3 < n ∧ 3 ≤ N ∧ k ∈ Icc 1 (N-2) ∧
    (N-1)^n + (N-2)^n ≤ N^n ∧ (∑ i ∈ Ico k N, i^n) = N^n ∧
    (n:ℝ) < (N:ℝ)*Real.log 2 ∧
    ∃ B ≤ N, Crosses n B ∧ (∀ b < B, ¬ Crosses n b) ∧
      (windowSize n ≤ N-k → N < B+windowSize n)

-- Parent endpoint bound and divisibility reduction: @ArtemCherbaev.
theorem main : H1 → H2 → OMA.R_OeisA230718_conjecture_R1.H1 := by
  intro htest hsearch
  obtain ⟨n,N,k,hn,hN,hk,hp,he,_⟩ := hsearch htest
  refine ⟨n,N,k,hn,hN,hk,hp,?_⟩
  intro p hmem
  obtain ⟨hp',_,hN0⟩ := Nat.mem_primeFactors.mp hmem
  rw [he]
  apply (hp'.pow_dvd_iff_le_factorization (pow_ne_zero _ hN0)).mpr
  rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]

/-- With the parent prefix bound, already proved separately, the restriction
does not discard any possible solution. -/
theorem restricted_witness_iff (hprefix : OMA.R_OeisA230718_conjecture_R1.H2) :
    H2 ↔ OMA.R_OeisA230718_conjecture_R1.H1 := by
  refine ⟨main window_test, ?_⟩
  rintro ⟨n,N,k,hn,hN,hk,hpair,hd⟩ htest
  let S := ∑ i ∈ Ico k N, i^n
  have ⟨hlo,hhi⟩ := mem_Icc.mp hk
  have hpos : 0 < S := lt_of_lt_of_le (pow_pos (by omega : 0 < k) n)
    (single_le_sum (fun i _ => Nat.zero_le (i^n)) (mem_Ico.mpr ⟨le_rfl, by omega⟩))
  have hbound := OMA.R_OeisA230718_conjecture_R1.endpoint_bound (by omega) (by omega) hpair
  have hpre : S ≤ ∑ i ∈ range N, i^n := by
    exact sum_le_sum_of_subset_of_nonneg (fun i hi => mem_range.mpr (mem_Ico.mp hi).2)
      (fun i _ _ => Nat.zero_le (i^n))
  have hslt := hpre.trans_lt (hprefix n N hn hN hbound hpair)
  have hdiv : N^n ∣ S := by
    apply (Nat.factorization_prime_le_iff_dvd (pow_ne_zero n (by omega)) hpos.ne').mp
    intro p hp
    by_cases hpd : p ∣ N
    · have h := hd p (Nat.mem_primeFactors.mpr ⟨hp,hpd,by omega⟩)
      simpa [Nat.factorization_pow,S] using (hp.pow_dvd_iff_le_factorization hpos.ne').mp h
    · simp [Nat.factorization_pow, Nat.factorization_eq_zero_of_not_dvd hpd]
  obtain ⟨q,hq⟩ := hdiv
  have hq1 : q = 1 := by
    by_contra hq1
    have hq0 : q ≠ 0 := by intro hh; simp [hh] at hq; omega
    have hh := Nat.mul_le_mul_left (N^n) (show 2 ≤ q by omega)
    rw [Nat.mul_comm (N^n) 2] at hh
    omega
  have he : S = N^n := by simpa [hq1] using hq
  exact ⟨n,N,k,hn,hN,hk,hpair,he,htest n k N hn hN hk hpair he⟩

end OMA.R_OeisA230718_conjecture_R1_H1_R9
