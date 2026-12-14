import OMAReductions.R_OeisA117027_conjecture_R1

-- Credit: @anywheredoor

/-!
# Reduce determinant-ratio convergence to outer-gap comparisons

Write one prime block as p, p+u, p+u+v, p+u+v+w. If w>u but its determinant
is nonpositive, then p ≤ u(u+v). Each such block contributes at least 1/3 to
the increase of the square-root prime sequence across that block. These
increments telescope. Chebyshev's lower bound on the prime count makes the
number of exceptions negligible relative to the total number of blocks.

The first hypothesis gives a comparison frequency. The second puts a
positive lower bound on the complementary proportion, which keeps the
denominator away from zero when taking the ratio limit.
-/

namespace OMA.R_OeisA117027_conjecture_R1_H1_R1

open Filter OeisA117027
open scoped Topology Classical

/-- The proportion of blocks whose last gap exceeds their first gap converges. -/
def H1 : Prop :=
  let p (i : ℕ) : ℤ := Nat.nth Nat.Prime i
  let longer (n : ℕ) := p (4*n+1) - p (4*n) < p (4*n+3) - p (4*n+2)
  ∃ L : ℝ, Tendsto
    (fun N : ℕ => (((List.range N).countP longer : ℕ) : ℝ) / N) atTop (𝓝 L)

/-- A positive fraction of blocks have last gap at most their first gap. -/
def H2 : Prop :=
  let p (i : ℕ) : ℤ := Nat.nth Nat.Prime i
  let longer (n : ℕ) := p (4*n+1) - p (4*n) < p (4*n+3) - p (4*n+2)
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℕ in atTop,
    (((List.range N).countP longer : ℕ) : ℝ) / N ≤ 1 - δ

theorem main : H1 → H2 → OMA.R_OeisA117027_conjecture_R1.H1 := by
  classical
  intro hlimit hupper
  let primeAt (i : ℕ) : ℕ := Nat.nth Nat.Prime i

  have primeAt_mono : Monotone primeAt :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone

  let primeInt (i : ℕ) : ℤ := primeAt i

  have primeInt_mono : Monotone primeInt := by
    intro x y h
    simp only [primeInt]
    exact_mod_cast primeAt_mono h

  let Longer (n : ℕ) : Prop :=
    primeInt (4*n+1) - primeInt (4*n) < primeInt (4*n+3) - primeInt (4*n+2)

  let longerCount (N : ℕ) : ℕ := by
    classical
    exact (List.range N).countP Longer

  have det_eq (n : ℕ) :
      a (n+1) = primeInt (4*n)*primeInt (4*n+3) - primeInt (4*n+1)*primeInt (4*n+2) := by
    have h0 : 4*(n+1)-4 = 4*n := by omega
    have h1 : 4*(n+1)-3 = 4*n+1 := by omega
    have h2 : 4*(n+1)-2 = 4*n+2 := by omega
    have h3 : 4*(n+1)-1 = 4*n+3 := by omega
    simp only [a, if_pos (Nat.succ_pos n), h0, h1, h2, h3, primeInt, primeAt]

  have positive_det_longer {p q r s : ℤ} (hp : 0 ≤ p) (hpq : p ≤ q)
      (hqr : q ≤ r) (hd : 0 < p*s-q*r) : q-p < s-r := by
    by_contra! h
    have h1 : 0 ≤ (q-p)*(r-p) := mul_nonneg (by omega) (by omega)
    have h2 : p*((s-r)-(q-p)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp (by omega)
    nlinarith only [h1, h2, hd]

  have mismatch_increment {p q r s t : ℤ} (hp : 1 ≤ p) (hpq : p ≤ q)
      (hqr : q ≤ r) (hrt : r ≤ t) (hgap : q-p < s-r) (hd : p*s-q*r ≤ 0) :
      1/3 ≤ Real.sqrt (t : ℝ) - Real.sqrt (p : ℝ) := by
    have hu : 1 ≤ (s-r)-(q-p) := by omega
    have h1 : p*1 ≤ p*((s-r)-(q-p)) := mul_le_mul_of_nonneg_left hu (by omega)
    have h2 : (q-p)*(r-p) ≤ (r-p)*(r-p) :=
      mul_le_mul_of_nonneg_right (by omega) (by omega)
    have hsq : p ≤ (r-p)^2 := by nlinarith only [h1,h2,hd]
    have hreal : (p : ℝ) ≤ ((r : ℝ) - (p : ℝ))^2 := by exact_mod_cast hsq
    have hp' : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hr' : (p : ℝ) ≤ (r : ℝ) := by exact_mod_cast hpq.trans hqr
    have hrt' : (r : ℝ) ≤ (t : ℝ) := by exact_mod_cast hrt
    have hp0 : 0 ≤ (p : ℝ) := by linarith
    have hroot : Real.sqrt (p : ℝ) ≤ (r : ℝ) - (p : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨sub_nonneg.mpr hr', hreal⟩
    have hone : 1 ≤ Real.sqrt (p : ℝ) :=
      Real.le_sqrt_of_sq_le (by simpa using hp')
    have hbig : (Real.sqrt (p : ℝ) + 1/3)^2 ≤ (t : ℝ) := by
      nlinarith only [Real.sq_sqrt hp0, hone, hroot, hrt']
    linarith only [Real.le_sqrt_of_sq_le hbig]

  let blockRoot (n : ℕ) : ℝ :=
    Real.sqrt (primeAt (4*n) : ℝ)

  have blockRoot_step (n : ℕ) : blockRoot n ≤ blockRoot (n+1) :=
    Real.sqrt_le_sqrt (by exact_mod_cast primeAt_mono (show 4*n ≤ 4*(n+1) by omega))

  have primeAt_one (n : ℕ) : 1 ≤ primeInt n := by
    have h := Nat.add_two_le_nth_prime n
    simp only [primeInt]
    exact_mod_cast (show 1 ≤ primeAt n from (show 1 ≤ n+2 by omega).trans h)

  have a_pos_longer (n : ℕ) (h : 0 < a (n+1)) : Longer n := by
    rw [det_eq] at h
    exact positive_det_longer ((zero_le_one : (0:ℤ) ≤ 1).trans (primeAt_one _))
      (primeInt_mono (by omega)) (primeInt_mono (by omega)) h

  have block_error (n : ℕ) (hL : Longer n) (hA : ¬ 0 < a (n+1)) :
      1/3 ≤ blockRoot (n+1) - blockRoot n := by
    rw [det_eq] at hA
    simpa [blockRoot, primeInt] using mismatch_increment (primeAt_one (4*n))
      (primeInt_mono (show 4*n ≤ 4*n+1 by omega))
      (primeInt_mono (show 4*n+1 ≤ 4*n+2 by omega))
      (primeInt_mono (show 4*n+2 ≤ 4*(n+1) by omega)) hL (le_of_not_gt hA)

  have count_error (N : ℕ) :
      (positiveCount N : ℝ) ≤ longerCount N ∧
        (longerCount N : ℝ) ≤ positiveCount N + 3 * (blockRoot N - blockRoot 0) := by
    classical
    induction N with
    | zero => simp [positiveCount, longerCount]
    | succ n ih =>
      have hnext := blockRoot_step n
      have hA : positiveCount (n+1) =
          positiveCount n + if 0 < a (n+1) then 1 else 0 := by
        unfold positiveCount
        rw [List.range_succ, List.countP_append]
        by_cases h : 0 < a (n+1) <;> simp [h]
      have hL : longerCount (n+1) = longerCount n + if Longer n then 1 else 0 := by
        simp only [longerCount]
        rw [List.range_succ, List.countP_append]
        by_cases h : Longer n <;> simp [h]
      rw [hA, hL]
      by_cases hpos : 0 < a (n+1)
      · have hlong := a_pos_longer n hpos
        rw [if_pos hpos, if_pos hlong]
        push_cast
        constructor <;> linarith only [ih.1, ih.2, hnext]
      · rw [if_neg hpos]
        by_cases hlong : Longer n
        · rw [if_pos hlong]
          push_cast
          have herror := block_error n hlong hpos
          constructor <;> linarith only [ih.1, ih.2, herror]
        · rw [if_neg hlong, add_zero, add_zero]
          exact ⟨ih.1, ih.2.trans (by linarith only [hnext])⟩

  have chebyshev_block (N : ℕ) (hN : 1 ≤ N) :
      blockRoot N / (N : ℝ) ≤
        (7 / Real.log 2) * (Real.log (primeAt (4*N) : ℝ) / blockRoot N) := by
    let p := primeAt (4*N)
    have hp : 2 ≤ p := (show 2 ≤ 4*N+2 by omega).trans (Nat.add_two_le_nth_prime _)
    have hp' : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast hp
    have hp0 : 0 < (p:ℝ) := by linarith
    have hlog : 0 < Real.log (p:ℝ) := Real.log_pos (by linarith)
    have hln2 : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
    have hpcount : Nat.primeCounting p = 4*N+1 :=
      Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime (4*N)
    have hcount := Chebyshev.pi_ge p
    rw [hpcount] at hcount
    have hcount' := (div_le_iff₀ hlog).mp hcount
    have hlogp1 : Real.log ((p:ℝ)+1) ≤ 2 * Real.log (p:ℝ) := by
      rw [← show Real.log ((p:ℝ)^2) = 2 * Real.log (p:ℝ) by push_cast [Real.log_pow]; norm_num]
      exact Real.log_le_log (by positivity) (by nlinarith)
    have hNp : (0:ℝ) < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hcoef : (4*(N:ℝ)+3) ≤ 7*(N:ℝ) := by
      have : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
      linarith
    have hbound := mul_le_mul_of_nonneg_right hcoef hlog.le
    push_cast at hcount'
    have hfinal : (p:ℝ)*Real.log 2 ≤ 7*(N:ℝ)*Real.log (p:ℝ) := by
      nlinarith only [hcount', hlogp1, hbound]
    change Real.sqrt (p:ℝ) / (N:ℝ) ≤ (7 / Real.log 2) * (Real.log (p:ℝ) / Real.sqrt (p:ℝ))
    rw [div_mul_div_comm, div_le_div_iff₀ hNp
      (mul_pos hln2 (Real.sqrt_pos.mpr hp0))]
    calc
      _ = (Real.sqrt (p:ℝ))^2 * Real.log 2 := by ring
      _ = (p:ℝ) * Real.log 2 := by rw [Real.sq_sqrt hp0.le]
      _ ≤ 7*(N:ℝ)*Real.log (p:ℝ) := hfinal
      _ = _ := by ring

  have blockRoot_div_tendsto :
      Tendsto (fun n : ℕ => blockRoot n / (n:ℝ)) atTop (𝓝 0) := by
    have hp : Tendsto (fun n : ℕ => (primeAt (4*n) : ℝ)) atTop atTop := by
      refine tendsto_atTop_mono (fun n : ℕ => ?_) tendsto_natCast_atTop_atTop
      exact_mod_cast (show n ≤ primeAt (4*n) from
        (show n ≤ 4*n+2 by omega).trans (Nat.add_two_le_nth_prime _))
    have hl : Tendsto (fun x : ℝ => Real.log x / Real.sqrt x) atTop (𝓝 0) := by
      simpa only [Real.sqrt_eq_rpow] using
        (isLittleO_log_rpow_atTop (by norm_num : 0 < (1/2:ℝ))).tendsto_div_nhds_zero
    have hupper : Tendsto (fun n : ℕ => (7 / Real.log 2) *
        (Real.log (primeAt (4*n) : ℝ) / blockRoot n)) atTop (𝓝 0) := by
      simpa [blockRoot] using (hl.comp hp).const_mul (7 / Real.log 2)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall (fun n => div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg n)))
      ((eventually_ge_atTop 1).mono chebyshev_block)

  have normalized_count_error_tendsto :
      Tendsto (fun N : ℕ => ((longerCount N : ℝ) - positiveCount N) / N) atTop (𝓝 0) := by
    have hu : Tendsto (fun N : ℕ => 3 * (blockRoot N / (N : ℝ))) atTop (𝓝 0) := by
      simpa using blockRoot_div_tendsto.const_mul 3
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    · intro N
      exact div_nonneg (sub_nonneg.mpr (count_error N).1) (Nat.cast_nonneg _)
    · intro N
      dsimp only
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      have hh := (count_error N).2
      have h0 : 0 ≤ blockRoot 0 := Real.sqrt_nonneg _
      linarith

  have longer_proportion_tendsto_iff {L : ℝ} :
      Tendsto (fun N : ℕ => (longerCount N : ℝ) / N) atTop (𝓝 L) ↔
        Tendsto (fun N : ℕ => (positiveCount N : ℝ) / N) atTop (𝓝 L) := by
    constructor
    · intro h
      have hsub := h.sub normalized_count_error_tendsto
      rw [sub_zero] at hsub
      apply hsub.congr' (Eventually.of_forall (fun N => ?_))
      rw [← sub_div]
      congr 1
      ring
    · intro h
      have hadd := h.add normalized_count_error_tendsto
      rw [add_zero] at hadd
      apply hadd.congr' (Eventually.of_forall (fun N => ?_))
      rw [← add_div]
      congr 1
      ring

  have a_ne_zero (n : ℕ) : a (n+1) ≠ 0 := by
    intro hz
    rw [det_eq, sub_eq_zero] at hz
    have heq : primeAt (4*n)*primeAt (4*n+3) = primeAt (4*n+1)*primeAt (4*n+2) := by
      simp only [primeInt] at hz
      exact_mod_cast hz
    have hp : ∀ i, (primeAt i).Prime := Nat.prime_nth_prime
    have hmono : StrictMono primeAt := Nat.nth_strictMono Nat.infinite_setOfPred_prime
    have hdvd : primeAt (4*n) ∣ primeAt (4*n+1)*primeAt (4*n+2) := by
      rw [← heq]
      exact dvd_mul_right _ _
    rcases ((hp (4*n)).dvd_mul).mp hdvd with h | h
    · have he := (Nat.dvd_prime_two_le (hp (4*n+1)) (hp (4*n)).two_le).mp h
      exact (hmono (by omega : 4*n < 4*n+1)).ne he
    · have he := (Nat.dvd_prime_two_le (hp (4*n+2)) (hp (4*n)).two_le).mp h
      exact (hmono (by omega : 4*n < 4*n+2)).ne he

  have total_counts (N : ℕ) : positiveCount N + negativeCount N = N := by
    induction N with
    | zero => simp [positiveCount, negativeCount]
    | succ n ih =>
      have hn := a_ne_zero n
      unfold positiveCount negativeCount at ih ⊢
      rw [List.range_succ, List.countP_append, List.countP_append]
      by_cases hpos : 0 < a (n+1)
      · have hneg : ¬ a (n+1) < 0 := by omega
        simp [hpos,hneg]
        omega
      · have hneg : a (n+1) < 0 := by omega
        simp [hpos,hneg]
        omega

  have negativeCount_pos {N : ℕ} (hN : 0 < N) : 0 < negativeCount N := by
    unfold negativeCount
    exact List.countP_pos_iff.mpr ⟨0, List.mem_range.mpr hN, by simp [a_1]⟩

  have ratio_nonneg (N : ℕ) : 0 ≤ ratioSeq N := by
    unfold ratioSeq
    split_ifs <;> positivity

  have ratio_eq_proportion (N : ℕ) (hN : 0 < N) :
      ratioSeq N = ((positiveCount N : ℝ)/N) / (1 - (positiveCount N : ℝ)/N) := by
    have hN' : (N : ℝ) ≠ 0 := by positivity
    have htotal : (positiveCount N : ℝ) + (negativeCount N : ℝ) = (N : ℝ) := by
      exact_mod_cast total_counts N
    have hden : 1 - (positiveCount N : ℝ)/N = (negativeCount N : ℝ)/N := by
      field_simp
      linarith
    rw [hden, div_div_div_cancel_right₀ hN']
    simp [ratioSeq, (negativeCount_pos hN).ne']

  have proportion_eq_ratio (N : ℕ) (hN : 0 < N) :
      (positiveCount N : ℝ)/N = ratioSeq N / (1 + ratioSeq N) := by
    have htotal : (positiveCount N : ℝ) + (negativeCount N : ℝ) = (N : ℝ) := by
      exact_mod_cast total_counts N
    have hn := negativeCount_pos hN
    have hn' : 0 < (negativeCount N : ℝ) := by exact_mod_cast hn
    have hN' : (N : ℝ) ≠ 0 := by positivity
    have hrd : 0 < (1 + (positiveCount N : ℝ) / (negativeCount N : ℝ)) := by positivity
    rw [ratioSeq, if_neg hn.ne']
    field_simp
    nlinarith only [htotal]

  have ratio_limit_of_outer_proportion {L : ℝ} (hL : L < 1)
      (h : Tendsto (fun N : ℕ => (longerCount N : ℝ)/N) atTop (𝓝 L)) :
      Tendsto ratioSeq atTop (𝓝 (L/(1-L))) := by
    have hp := longer_proportion_tendsto_iff.mp h
    have hd : Tendsto (fun N : ℕ => 1 - (positiveCount N : ℝ)/N) atTop (𝓝 (1-L)) :=
      tendsto_const_nhds.sub hp
    exact (hp.div hd (by linarith)).congr' ((eventually_gt_atTop 0).mono
      (fun N hN => (ratio_eq_proportion N hN).symm))

  change (∃ L : ℝ, Tendsto (fun N : ℕ => (longerCount N : ℝ) / N) atTop (𝓝 L)) at hlimit
  change (∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℕ in atTop, (longerCount N : ℝ) / N ≤ 1 - δ) at hupper
  obtain ⟨L, hL⟩ := hlimit
  obtain ⟨δ, hδ, hδupper⟩ := hupper
  have hLupper : L ≤ 1 - δ := le_of_tendsto hL hδupper
  exact ⟨L / (1-L), ratio_limit_of_outer_proportion (by linarith) hL⟩

end OMA.R_OeisA117027_conjecture_R1_H1_R1
