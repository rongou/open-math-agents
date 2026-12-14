import OMAReductions.R_Erdos945_erdos_945_variants_equivalence_R1

-- Credit: @mrcoven94
/-!
# Erdős 945, from a constant exponent to the big-O bound

A sufficiently long interval contains two integers with equal divisor counts.
For intervals starting below the threshold, use a fixed pair above it.
-/

open Erdos945 Filter Real

theorem OMA.solution : OMA.R_Erdos945_erdos_945_variants_equivalence_R1.H2 := by
  rintro ⟨C, hC, hEv⟩
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.1 hEv
  refine ⟨fun _ => C + 1, Asymptotics.isBigO_const_one ℝ (C + 1) atTop, ?_⟩
  let t₀ := max X₀ 1
  obtain ⟨a₀, b₀, hab₀, ha₀, hb₀, heq₀⟩ := hX₀ t₀ (le_max_left _ _)
  let B := t₀ + log t₀ ^ C
  have hlim : Tendsto (fun x : ℝ => log x ^ (C + 1)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < C + 1)).comp tendsto_log_atTop
  filter_upwards [eventually_ge_atTop (2 : ℝ), tendsto_log_atTop.eventually_ge_atTop 2,
    hlim.eventually_ge_atTop B] with x hx hlog hB
  have hpos : 0 < log x := by linarith
  have hpow : 0 ≤ log x ^ (C + 1) := by positivity
  have hstep : 1 + log x ^ C ≤ log x ^ (C + 1) := by
    rw [rpow_add_one hpos.ne']
    have hone := one_le_rpow (by linarith : 1 ≤ log x) hC.le
    calc
      _ ≤ log x ^ C + log x ^ C := add_le_add_left hone _
      _ = log x ^ C * 2 := (mul_two _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hlog (by positivity)
  refine le_trans ?_ (Nat.floor_le hpow)
  rw [Nat.cast_le]
  unfold F
  refine csSup_le ⟨0, 0, by simp [show 0 ≤ x by linarith], by simp⟩ ?_
  rintro k ⟨n, hnk, hinj⟩
  apply Nat.le_floor
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using hpow
  by_contra! hlarge
  have mem {t u : ℝ} (ht : (n : ℝ) < t) (hu : u ≤ (n : ℝ) + k)
      {m : ℕ} (hm : (m : ℝ) ∈ Set.Icc t u) : m ∈ Set.Ioc n (n + k) := by
    exact ⟨by exact_mod_cast ht.trans_le hm.1, by exact_mod_cast hm.2.trans hu⟩
  by_cases hstart : t₀ ≤ (n : ℝ) + 1
  · let t := (n : ℝ) + 1
    have ht : 1 ≤ t := (le_max_right _ _).trans hstart
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast Nat.succ_le_of_lt hk
    have htx : t ≤ x := (add_le_add_right hk' _).trans hnk
    have hmono := rpow_le_rpow (log_nonneg ht) (log_le_log (by linarith) htx) hC.le
    obtain ⟨a, b, hab, ha, hb, heq⟩ := hX₀ t ((le_max_left _ _).trans hstart)
    have hu : t + log t ^ C ≤ (n : ℝ) + k := by
      rw [show t = (n : ℝ) + 1 from rfl, add_assoc]
      exact add_le_add_right ((add_le_add_right hmono 1).trans (hstep.trans hlarge.le)) _
    have hn : (n : ℝ) < t := lt_add_one _
    exact hab (hinj (mem hn hu ha) (mem hn hu hb) heq)
  · have hn : (n : ℝ) < t₀ := by linarith
    have hu : B ≤ (n : ℝ) + k := hB.trans (hlarge.le.trans (le_add_of_nonneg_left (by positivity)))
    exact hab₀ (hinj (mem hn hu ha₀) (mem hn hu hb₀) heq₀)
