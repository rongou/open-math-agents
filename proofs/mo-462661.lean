import OMAStatements.S_mo_462661
import Mathlib
-- Shorter proof of mo-462661. Credit: @AssamTx

open Filter Topology Asymptotics OMA.S_mo_462661

namespace OMA462661Proof

open Classical in
/-- Indicator of the natural primes, viewed inside the reals. -/
noncomputable def P (x : ℝ) : ℝ := if ∃ q : ℕ, q.Prime ∧ (q : ℝ) = x then 1 else 0

lemma P_nonneg (x : ℝ) : 0 ≤ P x := by
  unfold P; split_ifs <;> norm_num

lemma P_le_one (x : ℝ) : P x ≤ 1 := by
  unfold P; split_ifs <;> norm_num

lemma P_prime {p : ℕ} (hp : p.Prime) : P (p : ℝ) = 1 := by
  unfold P; rw [if_pos ⟨p, hp, rfl⟩]

lemma P_div_eq_zero {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) (hkp : k < p) :
    P ((p : ℝ) / (k : ℝ)) = 0 := by
  unfold P
  rw [if_neg]
  rintro ⟨q, _, hqe⟩
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have h : (q : ℝ) * k = p := by rw [hqe]; field_simp
  have h' : q * k = p := by exact_mod_cast h
  have hdvd : k ∣ p := ⟨q, by rw [← h', mul_comm]⟩
  rcases hp.eq_one_or_self_of_dvd k hdvd with h1 | h1 <;> omega

/-- `G c x = (1 + (1 + c·[x prime]) / (2 + log x)) · x / log x`. -/
noncomputable def G (c : ℝ) (x : ℝ) : ℝ :=
  (1 + (1 + c * P x) / (2 + Real.log x)) * x / Real.log x

lemma ratio_eq (c : ℝ) {x : ℝ} (hx : 1 < x) :
    G c x * Real.log x / x = 1 + (1 + c * P x) / (2 + Real.log x) := by
  have hL : 0 < Real.log x := Real.log_pos hx
  have hx0 : 0 < x := by linarith
  unfold G
  field_simp

lemma cond1 {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ∀ x : ℝ, 1 < x → 1 < G c x * Real.log x / x ∧ G c x * Real.log x / x < 2 := by
  intro x hx
  have hL : 0 < Real.log x := Real.log_pos hx
  rw [ratio_eq c hx]
  have h0 : 0 ≤ c * P x := mul_nonneg hc0 (P_nonneg x)
  have h1 : c * P x ≤ 1 := by nlinarith [P_nonneg x, P_le_one x]
  constructor
  · have : 0 < (1 + c * P x) / (2 + Real.log x) := div_pos (by linarith) (by linarith)
    linarith
  · have : (1 + c * P x) / (2 + Real.log x) < 1 := by
      rw [div_lt_one (by linarith)]; linarith
    linarith

lemma cond2 {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    Tendsto (fun x : ℝ => G c x * Real.log x / x) atTop (𝓝 1) := by
  have hden : Tendsto (fun x : ℝ => 2 + Real.log x) atTop atTop :=
    tendsto_atTop_mono (fun x => by linarith) Real.tendsto_log_atTop
  have hup : Tendsto (fun x : ℝ => 2 / (2 + Real.log x)) atTop (𝓝 0) :=
    hden.const_div_atTop 2
  have hsq : Tendsto (fun x : ℝ => (1 + c * P x) / (2 + Real.log x)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      have hL : 0 < Real.log x := Real.log_pos hx
      exact div_nonneg (by nlinarith [P_nonneg x]) (by linarith)
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      have hL : 0 < Real.log x := Real.log_pos hx
      apply div_le_div_of_nonneg_right _ (by linarith)
      nlinarith [P_nonneg x, P_le_one x]
  have hlim : Tendsto (fun x : ℝ => 1 + (1 + c * P x) / (2 + Real.log x)) atTop (𝓝 1) := by
    simpa using hsq.const_add 1
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  exact (ratio_eq c hx).symm

lemma diff_eq (α : ℕ → ℝ) (n : ℕ) :
    S α (G 1) n - S α (G 0) n =
      ∑ k ∈ Finset.Icc 1 ⌊α n⌋₊, ((ArithmeticFunction.moebius k : ℤ) : ℝ) *
        (P ((n : ℝ) / (k : ℝ)) / (2 + Real.log ((n : ℝ) / (k : ℝ))) * ((n : ℝ) / (k : ℝ)) /
          Real.log ((n : ℝ) / (k : ℝ))) := by
  unfold S
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  unfold G
  ring

end OMA462661Proof

open OMA462661Proof in
theorem OMA.solution : type_of% @OMA.S_mo_462661.main := by
  intro α hα _
  by_contra hcon
  have H {c : ℝ} (a : 0 ≤ c) (b : c ≤ 1) : IsEquivalent atTop (S α (G c)) claimedAsymptotic :=
    not_not.1 fun h => hcon ⟨G c, cond1 a b, cond2 a b, h⟩
  have hb := ((H zero_le_one le_rfl).isLittleO.sub (H le_rfl zero_le_one).isLittleO).bound (show (0 : ℝ) < 1 by norm_num)
  have hT : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hE2 := hT.eventually ((Real.isLittleO_pow_log_id_atTop (n := 3)).bound
    (show (0 : ℝ) < 1 / 32 by norm_num))
  have hE3 : ∀ᶠ n : ℕ in atTop, Real.exp 1 ≤ Real.log (Real.sqrt n) :=
    (Real.tendsto_log_atTop.comp hT).eventually (eventually_ge_atTop _)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hα.and (hb.and (hE2.and (hE3.and (eventually_ge_atTop 4)))))
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes N
  obtain ⟨⟨hαlo, hαhi⟩, hbp, h2p, h3p, h4p⟩ := hN p hpN
  have hs0 : 0 ≤ Real.sqrt (p : ℝ) := Real.sqrt_nonneg _
  have hsq : Real.sqrt (p : ℝ) ^ 2 = (p : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hlogp : Real.log (p : ℝ) = 2 * Real.log (Real.sqrt (p : ℝ)) := by
    rw [Real.log_sqrt (Nat.cast_nonneg _)]; ring
  set s := Real.sqrt (p : ℝ) with hs_def
  set ℓ := Real.log s with hℓ_def
  have hp4 : (4 : ℝ) ≤ p := by exact_mod_cast h4p
  have hs2 : 2 ≤ s := by nlinarith
  have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hℓ1 : 1 ≤ ℓ := le_trans he1 h3p
  have hlogℓ : 1 ≤ Real.log ℓ := by
    have := Real.log_le_log (Real.exp_pos 1) h3p
    rwa [Real.log_exp] at this
  have hm1 : 1 ≤ ⌊α p⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hmp : ⌊α p⌋₊ < p := (Nat.floor_lt (by linarith)).mpr (by nlinarith)
  have hdiff : S α (G 1) p - S α (G 0) p =
      P p / (2 + Real.log p) * p / Real.log p := by
    rw [diff_eq, Finset.sum_eq_single_of_mem 1 (Finset.mem_Icc.mpr ⟨le_rfl, hm1⟩)]
    · simp
    · intro k hk hk1
      have hk' := Finset.mem_Icc.mp hk
      rw [P_div_eq_zero hp (by omega) (by omega)]
      ring
  simp only [Pi.sub_apply, sub_sub_sub_cancel_right, one_mul, Real.norm_eq_abs] at hbp
  rw [hdiff, P_prime hp, hlogp] at hbp
  simp only [claimedAsymptotic] at hbp
  rw [← hs_def, ← hℓ_def, ← hsq] at hbp
  have hspos : 0 < s := by linarith
  have hℓ0 : 0 < ℓ := by linarith
  have hlogℓ0 : 0 < Real.log ℓ := by linarith
  have hA : 0 < 1 / (2 + 2 * ℓ) * s ^ 2 / (2 * ℓ) :=
    div_pos (mul_pos (div_pos one_pos (by linarith)) (pow_pos hspos 2)) (by linarith)
  have hB : 0 < 2 * s * ℓ / Real.log ℓ :=
    div_pos (mul_pos (mul_pos two_pos hspos) hℓ0) hlogℓ0
  rw [abs_of_pos hA, abs_of_pos hB] at hbp
  have hT_le : 2 * s * ℓ / Real.log ℓ ≤ 2 * s * ℓ :=
    div_le_self (mul_pos (mul_pos two_pos hspos) hℓ0).le hlogℓ
  have key2 := le_trans hbp hT_le
  have hℓne : ℓ ≠ 0 := hℓ0.ne'
  have h22 : 2 + 2 * ℓ ≠ 0 := by linarith
  have e : 1 / (2 + 2 * ℓ) * s ^ 2 / (2 * ℓ) = s ^ 2 / ((2 + 2 * ℓ) * (2 * ℓ)) := by
    field_simp
  rw [e, div_le_iff₀ (mul_pos (by linarith) (by linarith))] at key2
  have h2' : ℓ ^ 3 ≤ 1 / 32 * s := by
    have h := h2p
    simp only [id, Real.norm_eq_abs] at h
    rwa [abs_of_nonneg (pow_nonneg hℓ0.le 3), abs_of_nonneg hs0] at h
  have h5 : s ≤ 8 * ℓ ^ 2 * (1 + ℓ) :=
    le_of_mul_le_mul_left (by nlinarith [key2]) hspos
  have h6 : 8 * ℓ ^ 2 * (1 + ℓ) ≤ 16 * ℓ ^ 3 := by
    nlinarith [mul_nonneg (sq_nonneg ℓ) (sub_nonneg.mpr hℓ1)]
  linarith
