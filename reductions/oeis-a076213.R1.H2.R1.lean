import OMAReductions.R_oeis_a076213_R1

/-!
# Recamán direction imbalance via strict records and dyadic endpoints

The greedy collision rule singles out the earlier heights relevant to the upper bound.
A bounded summation-by-parts error and monotonicity reduce the mean asymptotic to a
sampled limit. The finite identities and positivity argument build on @para1lel’s
board note 1035276. The two remaining analytic questions are H3 and H4.
-/
namespace RecamanRecords

theorem bound_of_spikes {R : ℕ → ℕ} (hzero : R 0 = 0) (hsteps : (∀ n : ℕ,
    (R (n + 1) : ℤ) - (R n : ℤ) = ((n + 1 : ℕ) : ℤ) ∨
    (R (n + 1) : ℤ) - (R n : ℤ) = -((n + 1 : ℕ) : ℤ)))
    {B : ℕ → ℝ} (hmono : Monotone B) (hbase : 0 ≤ B 0)
    (hspike : ∀ n, ((∀ i < n, R i < R n) ∧ ∃ j, n = j + 2 ∧ R j < R (j + 1)) → (R n : ℝ) ≤ B n) :
    ∀ n, (R n : ℝ) ≤ B n + ((n : ℝ) + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hrecord : ∀ i < n, R i < R n
    · cases n with
      | zero =>
        norm_num [hzero]
        linarith
      | succ k =>
        cases k with
        | zero =>
          have hfirst : R 1 ≤ 1 := by
            have h := hsteps 0
            norm_num [hzero] at h
            omega
          have hfirst' : (R 1 : ℝ) ≤ 1 := by exact_mod_cast hfirst
          have hb : B 0 ≤ B 1 := hmono (by omega)
          norm_num only [Nat.cast_one]
          linarith
        | succ j =>
          change (R (j + 2) : ℝ) ≤ B (j + 2) + (((j + 2 : ℕ) : ℝ) + 1)
          by_cases hup : R j < R (j + 1)
          · exact (hspike (j + 2) ⟨hrecord, j, rfl, hup⟩).trans (le_add_of_nonneg_right (by positivity))
          · have hprev : R (j + 1) < R (j + 2) := hrecord (j + 1) (by omega)
            have hpair := hsteps (j + 1)
            have heq : j + 1 + 1 = j + 2 := by omega
            rw [heq] at hpair
            have hsecond := hpair.resolve_right (by omega)
            have hfirst := (hsteps j).resolve_left (by omega)
            have hsum : R (j + 2) = R j + 1 := by omega
            have hb : B j ≤ B (j + 2) := hmono (by omega)
            have hj := ih j (by omega)
            rw [hsum]
            push_cast
            linarith
    · push Not at hrecord
      obtain ⟨i, hi, hRi⟩ := hrecord
      have hRi' : (R n : ℝ) ≤ (R i : ℝ) := by exact_mod_cast hRi
      have hi' : (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast hi.le
      have hb : B i ≤ B n := hmono hi.le
      linarith [ih i hi]

theorem log_bound_of_spikes {R : ℕ → ℕ} (hzero : R 0 = 0) (hsteps : (∀ n : ℕ,
    (R (n + 1) : ℤ) - (R n : ℤ) = ((n + 1 : ℕ) : ℤ) ∨
    (R (n + 1) : ℤ) - (R n : ℤ) = -((n + 1 : ℕ) : ℤ)))
    {C : ℝ}
    (hspike : ∀ n, ((∀ i < n, R i < R n) ∧ ∃ j, n = j + 2 ∧ R j < R (j + 1)) →
      (R n : ℝ) ≤ C * ((n : ℝ) + 1) * Real.log ((n : ℝ) + 2)) :
    ∃ D : ℝ, ∀ n, (R n : ℝ) ≤ D * ((n : ℝ) + 1) * Real.log ((n : ℝ) + 2) := by
  let f (n : ℕ) : ℝ := ((n : ℝ) + 1) * Real.log ((n : ℝ) + 2)
  have hf (n : ℕ) : 0 ≤ f n := by
    dsimp [f]
    exact mul_nonneg (by positivity) (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have hfmono : Monotone f := by
    intro a b hab
    have hab' : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    dsimp [f]
    exact mul_le_mul (by linarith) (Real.log_le_log (by positivity) (by linarith))
      (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) a])) (by positivity)
  let c := max C 0
  have hc : 0 ≤ c := le_max_right C 0
  have hB : Monotone (fun n => c * f n) := by
    intro a b hab
    exact mul_le_mul_of_nonneg_left (hfmono hab) hc
  have hRn := bound_of_spikes hzero hsteps hB (mul_nonneg hc (hf 0)) fun n hn => by
    calc
      (R n : ℝ) ≤ C * ((n : ℝ) + 1) * Real.log ((n : ℝ) + 2) := hspike n hn
      _ = C * f n := mul_assoc _ _ _
      _ ≤ c * f n := mul_le_mul_of_nonneg_right (le_max_left C 0) (hf n)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨c + 1 / Real.log 2, fun n => ?_⟩
  have hlog : Real.log 2 ≤ Real.log ((n : ℝ) + 2) :=
    Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hlinear : (n : ℝ) + 1 ≤ (1 / Real.log 2) * f n := by
    calc
      (n : ℝ) + 1 = ((n : ℝ) + 1) * ((1 / Real.log 2) * Real.log 2) := by
        rw [div_mul_cancel₀ _ hlog2.ne', mul_one]
      _ = (1 / Real.log 2) * (((n : ℝ) + 1) * Real.log 2) := by ring
      _ ≤ (1 / Real.log 2) * f n := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog (by positivity)) (by positivity)
  calc
    (R n : ℝ) ≤ c * f n + ((n : ℝ) + 1) := hRn n
    _ ≤ c * f n + (1 / Real.log 2) * f n := add_le_add_right hlinear _
    _ = (c + 1 / Real.log 2) * ((n : ℝ) + 1) * Real.log ((n : ℝ) + 2) := by
      dsimp [f]
      ring

end RecamanRecords


namespace RecamanTransfer
open OMA.S_oeis_a076213

theorem growth_from_old_heights {R : ℕ → ℕ} (hz : R 0 = 0)
    (step : (∀ n : ℕ,
    (R (n + 1) : ℤ) - (R n : ℤ) = ((n + 1 : ℕ) : ℤ) ∨
    (R (n + 1) : ℤ) - (R n : ℤ) = -((n + 1 : ℕ) : ℤ)))
    (rule : ∀ j : ℕ, 0 < j → R j < R (j+1) →
      (R (j+1) < R (j+2) ↔ ∃ i < j, R i + 1 = R j) ∧
      ∀ i < j, R i + 1 = R j → R (j+2) = R i + 2*(j+2))
    (C : ℝ) (old : ∀ i j : ℕ, i < j → R i + 1 = R j → R j < R (j+1) →
      (∀ t < j+2, R t < R i + 2*(j+2)) →
      (R i : ℝ) ≤ C * ((j:ℝ)+3) * Real.log ((j:ℝ)+4)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n, (R n:ℝ) ≤ D*((n:ℝ)+1)*Real.log ((n:ℝ)+2) := by
  let B := max C 0
  let F (n : ℕ) := ((n:ℝ)+1)*Real.log ((n:ℝ)+2)
  have logpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have positive (n : ℕ) : 0 ≤ F n := mul_nonneg (by positivity) (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have linear (n : ℕ) : 2*((n:ℝ)+1) ≤ (2/Real.log 2)*F n := by
    have hlog : Real.log 2 ≤ Real.log ((n:ℝ)+2) :=
      Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    calc
      _ = (2/Real.log 2) * (((n:ℝ)+1)*Real.log 2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog (by positivity)) (by positivity)
  obtain ⟨D,hD⟩ := RecamanRecords.log_bound_of_spikes hz step
    (C := B + 2/Real.log 2) (by
      rintro n ⟨hrec,j,rfl,hu⟩
      have part : (R (j+2):ℝ) ≤ B*F (j+2) + 2*(((j+2:ℕ):ℝ)+1) := by
        by_cases hj : 0 < j
        · obtain ⟨prior,hi,hp⟩ := ((rule j hj hu).1).mp (hrec (j+1) (by omega))
          have he := (rule j hj hu).2 prior hi hp
          have h := old prior j hi hp hu (fun t ht => he ▸ hrec t ht)
          have h' : (R prior:ℝ) ≤ B*F (j+2) := by
            calc
              _ ≤ C*F (j+2) := by convert h using 1; push_cast [F]; ring_nf
              _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left C 0) (positive _)
          rw [he]
          push_cast
          linarith
        · have h0 : j = 0 := by omega
          subst j
          have one := step 0
          have two := step 1
          norm_num [hz] at one two
          have hb : R 2 ≤ 3 := by omega
          have hB : 0 ≤ B * F 2 := mul_nonneg (le_max_right _ _) (positive _)
          norm_num at *; linarith [show (R 2:ℝ) ≤ 3 by exact_mod_cast hb]
      calc
        _ ≤ _ := part
        _ ≤ B*F (j+2) + (2/Real.log 2)*F (j+2) := add_le_add_right (linear _) _
        _ = _ := by unfold F; ring)
  refine ⟨max D 0, le_max_right _ _, fun n => (hD n).trans ?_⟩
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (positive n)

end RecamanTransfer


open Filter
open scoped Topology

namespace RecamanDyadic

private theorem dyadic_index_tendsto :
    Tendsto (Nat.log 2) atTop atTop := by
  refine tendsto_atTop.2 fun j => ?_
  filter_upwards [eventually_ge_atTop (2 ^ j)] with n hn
  exact (Nat.le_log_iff_pow_le (by decide) (Nat.ne_of_gt
    ((by positivity : 0 < 2 ^ j).trans_le hn))).2 hn

private theorem log_nat_dyadic (j : ℕ) :
    Real.log (((2 : ℕ) ^ j : ℕ) : ℝ) = (j : ℝ) * Real.log 2 := by
  simp [Real.log_pow]

/-- A nondecreasing sequence with a logarithmically normalized limit along powers of two
has the same normalized limit along all natural indices. -/
theorem full_limit (W : ℕ → ℝ) (hm : Monotone W) (c : ℝ)
    (h : Tendsto (fun j : ℕ => W (2 ^ j) / ((j : ℝ) * Real.log 2)) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => W n / Real.log (n : ℝ)) atTop (𝓝 c) := by
  let k := Nat.log 2
  let L := Real.log 2
  let r (n : ℕ) := Real.log (n : ℝ)
  have hk : Tendsto k atTop atTop := dyadic_index_tendsto
  have hk' : Tendsto (fun n => k n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ (k n)) hk
  have hr : Tendsto r atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hr_pos : ∀ᶠ n in atTop, 0 < r n := by
    filter_upwards [hr.eventually_ge_atTop 1] with n hn
    exact zero_lt_one.trans_le hn
  have hL : 0 < L := Real.log_pos (by norm_num)
  have hpow : ∀ᶠ n in atTop, 2 ^ k n ≤ n ∧ n ≤ 2 ^ (k n + 1) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    exact ⟨Nat.pow_log_le_self 2 (Nat.ne_of_gt hn),
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le⟩
  have hlog : ∀ᶠ n in atTop, (k n : ℝ) * L ≤ r n ∧ r n ≤ (k n + 1 : ℕ) * L := by
    filter_upwards [hpow] with n hn
    have h₁ : (↑((2 : ℕ) ^ k n) : ℝ) ≤ n := by exact_mod_cast hn.1
    have h₂ : (n : ℝ) ≤ ↑((2 : ℕ) ^ (k n + 1)) := by exact_mod_cast hn.2
    have hpos₁ : 0 < (↑((2 : ℕ) ^ k n) : ℝ) := by positivity
    have hpos₂ : 0 < (↑((2 : ℕ) ^ (k n + 1)) : ℝ) := by positivity
    exact ⟨by simpa [r, L, log_nat_dyadic] using
      (Real.log_le_log_iff hpos₁ (hpos₁.trans_le h₁)).2 h₁,
      by simpa [r, L, log_nat_dyadic] using
        (Real.log_le_log_iff (hpos₁.trans_le h₁) hpos₂).2 h₂⟩
  have hdiff : Tendsto (fun n => L / r n) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hr)
  have hlo : Tendsto (fun n => (k n : ℝ) * L / r n) atTop (𝓝 1) := by
    have hleft : Tendsto (fun n => 1 - L / r n) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hdiff
    refine hleft.squeeze' tendsto_const_nhds ?_ ?_
    · filter_upwards [hlog, hr_pos] with n hn hp
      have hbound : r n ≤ (k n : ℝ) * L + L := by
        simpa [Nat.cast_add, add_mul] using hn.2
      rw [← div_self hp.ne', ← sub_div]
      exact (div_le_div_iff_of_pos_right hp).2 (by linarith)
    · filter_upwards [hlog, hr_pos] with n hn hp
      exact (div_le_one hp).2 hn.1
  have hhi : Tendsto (fun n => ((k n + 1 : ℕ) : ℝ) * L / r n) atTop (𝓝 1) := by
    simpa [Nat.cast_add, add_mul, add_div] using hlo.add hdiff
  have hleft : Tendsto (fun n => W (2 ^ k n) / r n) atTop (𝓝 c) := by
    have hprod : Tendsto (fun n => (W (2 ^ k n) / ((k n : ℝ) * L)) *
        ((k n : ℝ) * L / r n)) atTop (𝓝 c) := by
      simpa [L, Function.comp_def] using (h.comp hk).mul hlo
    refine hprod.congr' ?_
    filter_upwards [hk.eventually_ge_atTop 1, hr_pos] with n hn hp
    have hne : (k n : ℝ) * L ≠ 0 :=
      mul_ne_zero (by exact_mod_cast (Nat.ne_of_gt hn)) hL.ne'
    field_simp
  have hright : Tendsto (fun n => W (2 ^ (k n + 1)) / r n) atTop (𝓝 c) := by
    have hprod : Tendsto (fun n => (W (2 ^ (k n + 1)) / (((k n + 1 : ℕ) : ℝ) * L)) *
        (((k n + 1 : ℕ) : ℝ) * L / r n)) atTop (𝓝 c) := by
      simpa [L, Function.comp_def] using (h.comp hk').mul hhi
    refine hprod.congr' ?_
    filter_upwards [hr_pos] with n hp
    have hne : ((k n + 1 : ℕ) : ℝ) * L ≠ 0 := mul_ne_zero (by positivity) hL.ne'
    field_simp
  refine hleft.squeeze' hright ?_ ?_
  · filter_upwards [hpow, hr_pos] with n hn hp
    exact (div_le_div_iff_of_pos_right hp).2 (hm hn.1)
  · filter_upwards [hpow, hr_pos] with n hn hp
    exact (div_le_div_iff_of_pos_right hp).2 (hm hn.2)

/-- Restricting a logarithmically normalized limit to powers of two. -/
theorem dyadic_limit (W : ℕ → ℝ) (c : ℝ)
    (h : Tendsto (fun n : ℕ => W n / Real.log (n : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun j : ℕ => W (2 ^ j) / ((j : ℝ) * Real.log 2)) atTop (𝓝 c) := by
  have hp : Tendsto (fun j : ℕ => (2 : ℕ) ^ j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  simpa [Function.comp_def, log_nat_dyadic] using h.comp hp

end RecamanDyadic


namespace RecamanTransfer
open Filter Topology Asymptotics

theorem mean_asymptotic (S W : ℕ → ℝ) (c : ℝ) (hc : 0 < c)
    (he : ∀ n : ℕ, 1 ≤ n → |S n / (n:ℝ) - W n| ≤ 2)
    (hW : Tendsto (fun n : ℕ => W n / Real.log n) atTop (𝓝 c)) :
    IsEquivalent atTop S (fun n : ℕ => c * n * Real.log n) := by
  have log_inf : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have small : Tendsto (fun n : ℕ => (S n / n - W n) / Real.log n) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun n : ℕ => (-2:ℝ) / Real.log n)
      (h := fun n : ℕ => (2:ℝ) / Real.log n)
    · exact tendsto_const_nhds.div_atTop log_inf
    · exact tendsto_const_nhds.div_atTop log_inf
    · filter_upwards [eventually_ge_atTop 2] with n hn
      apply div_le_div_of_nonneg_right (abs_le.mp (he n (by omega))).1
      exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
    · filter_upwards [eventually_ge_atTop 2] with n hn
      apply div_le_div_of_nonneg_right (abs_le.mp (he n (by omega))).2
      exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have full : Tendsto (fun n : ℕ => S n / (n:ℝ) / Real.log n) atTop (𝓝 c) := by
    simpa only [sub_div, sub_add_cancel, zero_add] using small.add hW
  apply isEquivalent_of_tendsto_one
  have h := full.div_const c
  rw [div_self hc.ne'] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  change S n / (n:ℝ) / Real.log n / c = S n / (c*n*Real.log n)
  ring

theorem positive_from_early_height (R : ℕ → ℕ) (W : ℕ → ℝ) (z : ℕ → ℤ)
    (hm : Monotone W) (h3 : 1 < W 3)
    (ha : ∀ n : ℕ, (z n : ℝ) + 1 = (R (n+1):ℝ)/((n:ℝ)+1) + W n)
    (h1 : 0 < z 1) (h2 : 0 < z 2) : ∀ n, 1 ≤ n → 0 < z n := by
  intro n hn
  by_cases h : n < 3
  · interval_cases n <;> assumption
  · have hw := hm (show 3 ≤ n by omega)
    have he := ha n
    have hr : 0 ≤ (R (n+1):ℝ)/((n:ℝ)+1) := by positivity
    exact_mod_cast (by linarith : (0:ℝ) < z n)

end RecamanTransfer


namespace RecamanPointwise

open Filter Asymptotics

/-- The endpoint growth bound and a finite weighted-sum limit give a uniform logarithmic bound. -/
theorem log_bound {R : ℕ → ℕ} {W : ℕ → ℝ} {z : ℕ → ℤ} {D c : ℝ}
    (hD : 0 ≤ D)
    (hR : ∀ n : ℕ, (R n : ℝ) ≤ D * ((n : ℝ) + 1) * Real.log ((n : ℝ) + 2))
    (hAbel : ∀ n : ℕ, (z n : ℝ) + 1 = (R (n + 1) : ℝ) / ((n : ℝ) + 1) + W n)
    (hz : ∀ n : ℕ, 1 ≤ n → 0 < z n)
    (hW : Tendsto (fun n : ℕ => W n / Real.log (n : ℝ)) atTop (nhds c)) :
    ∃ M : ℝ, ∀ n : ℕ, 2 ≤ n → |(z n : ℝ) / Real.log (n : ℝ)| ≤ M := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hW 1 zero_lt_one
  let earlySum : ℝ := ∑ i ∈ Finset.range N, |(z i : ℝ) / Real.log (i : ℝ)|
  have hprefix : 0 ≤ earlySum := Finset.sum_nonneg fun i _ => abs_nonneg _
  refine ⟨6 * D + |c| + 1 + earlySum, fun n hn => ?_⟩
  by_cases htail : N ≤ n
  · have hn₂ : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
    have hn₃ : (n : ℝ) + 3 ≤ (n : ℝ) ^ 3 := by
      have hsq := mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 2) hn₂
      have hmul := mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg (α := ℝ) n)
      nlinarith only [hn₂, hmul]
    have hlog₃ : Real.log ((n : ℝ) + 3) ≤ 3 * Real.log (n : ℝ) := by
      simpa only [Real.log_pow, Nat.cast_ofNat] using
        (Real.log_le_log (by positivity) hn₃)
    have hend : (R (n + 1) : ℝ) ≤ D * ((n : ℝ) + 2) * Real.log ((n : ℝ) + 3) := by
      have h2 : (n : ℝ) + 1 + 1 = (n : ℝ) + 2 := by ring
      have h3 : (n : ℝ) + 1 + 2 = (n : ℝ) + 3 := by ring
      simpa only [Nat.cast_succ, h2, h3] using hR (n + 1)
    have hRlog : (R (n + 1) : ℝ) / ((n : ℝ) + 1) ≤ 6 * D * Real.log (n : ℝ) := by
      apply (div_le_iff₀ (by positivity)).2
      calc
        (R (n + 1) : ℝ) ≤ D * ((n : ℝ) + 2) * Real.log ((n : ℝ) + 3) := hend
        _ ≤ (D * (2 * ((n : ℝ) + 1))) * (3 * Real.log (n : ℝ)) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hD) hlog₃
            (Real.log_nonneg (by linarith)) (by positivity)
        _ = (6 * D * Real.log (n : ℝ)) * ((n : ℝ) + 1) := by ring
    have hd := hN n htail
    change dist (W n / Real.log (n : ℝ)) c < 1 at hd
    rw [Real.dist_eq] at hd
    have hW' : W n ≤ (|c| + 1) * Real.log (n : ℝ) :=
      (div_le_iff₀ hlog).1 (by linarith only [(abs_lt.mp hd).2, le_abs_self c])
    have hz' : (0 : ℝ) ≤ (z n : ℝ) := by exact_mod_cast (hz n (by omega)).le
    rw [abs_of_nonneg (div_nonneg hz' hlog.le)]
    apply (div_le_iff₀ hlog).2
    have hp := mul_nonneg hprefix hlog.le
    linarith only [hAbel n, hRlog, hW', hp]
  · have hterm : |(z n : ℝ) / Real.log (n : ℝ)| ≤ earlySum :=
      Finset.single_le_sum (f := fun i : ℕ => |(z i : ℝ) / Real.log (i : ℝ)|)
        (fun i _ => abs_nonneg _) (Finset.mem_range.mpr (lt_of_not_ge htail))
    linarith only [hterm, hD, abs_nonneg c]

/-- A uniform logarithmic bound implies the integer estimate in the first conjunct. -/
theorem density_from_log_bound {z : ℕ → ℤ}
    (h : ∃ M : ℝ, ∀ n : ℕ, 2 ≤ n → |(z n : ℝ) / Real.log (n : ℝ)| ≤ M) :
    ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, ((k : ℤ) + 1) * |z n| < 2 * (n : ℤ) := by
  obtain ⟨M, hM⟩ := h
  intro k
  let scale : ℝ := ((k : ℝ) + 1) * (|M| + 1)
  have hs : 0 < scale := by
    dsimp [scale]
    positivity
  have ho := Real.isLittleO_log_id_atTop.comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ho.bound (inv_pos.mpr hs))
  refine ⟨max N 2, ?_⟩
  intro n hn
  have hn₂ : 2 ≤ n := le_trans (le_max_right N 2) hn
  have hn₂' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn₂
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hsmall : Real.log (n : ℝ) ≤ scale⁻¹ * (n : ℝ) := by
    simpa only [Function.comp_apply, id_eq, Real.norm_eq_abs, abs_of_pos hlog,
      abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))] using
        hN n (le_trans (le_max_left N 2) hn)
  have hscaled : scale * Real.log (n : ℝ) ≤ (n : ℝ) := by
    calc
      scale * Real.log (n : ℝ) ≤ scale * (scale⁻¹ * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hsmall hs.le
      _ = n := by rw [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
  have habs : |(z n : ℝ)| ≤ M * Real.log (n : ℝ) := by
    apply (div_le_iff₀ hlog).1
    simpa only [abs_div, abs_of_pos hlog] using hM n hn₂
  have hbound : ((k : ℝ) + 1) * |(z n : ℝ)| < 2 * (n : ℝ) := by
    calc
      ((k : ℝ) + 1) * |(z n : ℝ)| ≤ ((k : ℝ) + 1) * ((|M| + 1) * Real.log (n : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact habs.trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self M]) hlog.le)
      _ = scale * Real.log (n : ℝ) := by
        dsimp [scale]
        ring
      _ ≤ (n : ℝ) := hscaled
      _ < 2 * (n : ℝ) := by linarith
  exact_mod_cast hbound

end RecamanPointwise


namespace OMA.R_oeis_a076213_R1_H2_R1

open OMA.S_oeis_a076213 Filter Asymptotics
open scoped Topology

/-- Exact summation by parts and a uniform error for the cumulative direction count. -/
def H1 : Prop :=
  let R := fun n => (history n).headD 0
  let W := fun n => ∑ i ∈ Finset.Icc 1 n, (R i : ℝ) / ((i : ℝ) * (i + 1))
  (∀ n : ℕ, (v n : ℝ) + 1 = (R (n+1) : ℝ) / ((n : ℝ)+1) + W n) ∧
  (∀ n : ℕ, 1 ≤ n → |(∑ k ∈ Finset.Icc 1 n, (v k : ℝ)) / (n : ℝ) - W n| ≤ 2)

/-- A second rise occurs precisely when its downward destination has been visited. -/
def H2 : Prop :=
  let R := fun n => (history n).headD 0
  ∀ j : ℕ, 0 < j → R j < R (j+1) →
    (R (j+1) < R (j+2) ↔ ∃ i < j, R i + 1 = R j) ∧
    ∀ i < j, R i + 1 = R j → R (j+2) = R i + 2*(j+2)

/-- Bound the old height only at collisions predicting a strict altitude record. -/
def H3 : Prop :=
  let R := fun n => (history n).headD 0
  ∃ C : ℝ, ∀ i j : ℕ, i < j → R i + 1 = R j → R j < R (j+1) →
    (∀ t < j+2, R t < R i + 2*(j+2)) →
    (R i : ℝ) ≤ C*((j : ℝ)+3)*Real.log ((j : ℝ)+4)

/-- A limit sampled at powers of two, using only the direction count and endpoint. -/
def H4 : Prop :=
  let R := fun n => (history n).headD 0
  ∃ c : ℝ, 1 < c ∧ c < 3/2 ∧ Tendsto
    (fun j : ℕ => ((v (2^j) : ℝ)+1-(R (2^j+1) : ℝ)/(((2^j : ℕ) : ℝ)+1)) /
      ((j : ℝ)*Real.log 2)) atTop (𝓝 c)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a076213_R1.H2 := by
  rintro ⟨ha, he⟩ hRule ⟨C,hOld⟩ ⟨c,hlo,hhi,hlim⟩
  let R := fun n => (history n).headD 0
  let W := fun n => ∑ i ∈ Finset.Icc 1 n, (R i : ℝ) / ((i : ℝ) * (i + 1))
  let S := fun n => ∑ k ∈ Finset.Icc 1 n, (v k : ℝ)
  have hrec (n : ℕ) : R (n+1) = (if n+1 ≤ R n ∧ R n - (n+1) ∉ history n
      then R n - (n+1) else R n + (n+1)) := rfl
  have hs (n : ℕ) : (R (n+1) : ℤ) - (R n : ℤ) = ((n+1 : ℕ) : ℤ) ∨
      (R (n+1) : ℤ) - (R n : ℤ) = -((n+1 : ℕ) : ℤ) := by
    rw [hrec]
    split_ifs with h
    · right
      have := h.1
      omega
    · left
      omega
  obtain ⟨D,hD,hR⟩ := RecamanTransfer.growth_from_old_heights (R := R) rfl hs hRule C hOld
  have hm : Monotone W := by
    intro m n h
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl h)
    intros
    positivity
  have h3 : 1 < W 3 := by
    have hi : Finset.Icc 1 3 = ({1,2,3} : Finset ℕ) := by decide
    have hr1 : R 1 = 1 := by decide
    have hr2 : R 2 = 3 := by decide
    have hr3 : R 3 = 6 := by decide
    norm_num [W,hi,hr1,hr2,hr3,Finset.sum_insert]
  have hp := RecamanTransfer.positive_from_early_height R W v hm h3 ha (by decide) (by decide)
  have ep (n : ℕ) : (v n : ℝ)+1 - (R (n+1) : ℝ)/((n : ℝ)+1) = W n :=
    sub_eq_iff_eq_add.mpr ((ha n).trans (add_comm _ _))
  change Tendsto (fun j : ℕ => ((v (2^j) : ℝ)+1-(R (2^j+1) : ℝ)/(((2^j : ℕ) : ℝ)+1)) /
    ((j : ℝ)*Real.log 2)) atTop (𝓝 c) at hlim
  simp only [ep] at hlim
  have hW := RecamanDyadic.full_limit W hm c hlim
  have hb := RecamanPointwise.log_bound hD hR ha hp hW
  refine ⟨?_, ?_, hb, c, hlo, hhi, RecamanTransfer.mean_asymptotic S W c (by linarith) he hW⟩
  · simpa only [v, one_mul] using RecamanPointwise.density_from_log_bound hb
  · intro n hn
    have h := hp n hn
    unfold v at h
    omega

end OMA.R_oeis_a076213_R1_H2_R1
