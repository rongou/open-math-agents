import OMAStatements.S_mo_219587

open OMA.S_mo_219587 Finset Filter Real
open scoped BigOperators Topology

namespace OMA219587

lemma beta_le_card (n : ℕ) (α : ℝ) : beta n α ≤ n.divisors.card := by
  classical
  unfold beta
  by_cases h : ({k : ℕ | ∃ a : ℝ, 1 < a ∧ a < (n : ℝ) - (n : ℝ) ^ (1 / α) ∧ k = sigmaA a n α} : Set ℕ).Nonempty
  · apply csSup_le h
    rintro k ⟨a, _, _, rfl⟩
    exact card_filter_le _ _
  · rw [Set.not_nonempty_iff_eq_empty.mp h]
    simp

lemma sigma_le_gamma {N n : ℕ} {α a : ℝ} (hn : n < N) (ha : 1 < a)
    (hb : a < (n : ℝ) - (n : ℝ) ^ (1 / α)) : sigmaA a n α ≤ gamma N α := by
  have hbdd : BddAbove {k : ℕ | ∃ a : ℝ, 1 < a ∧ a < (n : ℝ) - (n : ℝ) ^ (1 / α) ∧ k = sigmaA a n α} := by
    classical
    refine ⟨n.divisors.card, ?_⟩
    rintro k ⟨b, _, _, rfl⟩
    exact card_filter_le _ _
  exact (le_csSup hbdd ⟨a, ha, hb, rfl⟩).trans (Finset.le_sup (f := fun m => beta m α) (mem_range.mpr hn))

lemma factor_log {n : ℕ} (hn : n ≠ 0) :
    ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * log p = log n := by
  have h : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := (Nat.prod_factorization_pow_eq_self hn).symm
  conv_rhs => rw [h]
  simp only [Nat.cast_prod, Nat.cast_pow]
  rw [Real.log_prod (fun p hp => pow_ne_zero _ (by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.ne_zero))]
  simp_rw [Real.log_pow]

lemma log_card_bound {n : ℕ} {L : ℝ} (hn : n ≠ 0) (hL : log n ≤ L) (hL1 : 1 < L) :
    log (n.divisors.card : ℝ) ≤ √L * log (1 + L / log 2) + 2 * L / log L := by
  classical
  rw [Nat.card_divisors hn, Nat.cast_prod, Real.log_prod (fun p hp => by positivity)]
  let s := n.primeFactors
  let S := s.filter (fun p : ℕ => (p : ℝ) < √L)
  let T := s.filter (fun p : ℕ => ¬ (p : ℝ) < √L)
  let g := fun p : ℕ => log (↑(n.factorization p + 1 : ℕ) : ℝ)
  change ∑ p ∈ s, g p ≤ _
  have hsplit : (∑ p ∈ S, g p) + ∑ p ∈ T, g p = ∑ p ∈ s, g p := sum_filter_add_sum_filter_not _ _ _
  rw [← hsplit]
  have hl2 : 0 < log 2 := Real.log_pos (by norm_num)
  have hp2 (p : ℕ) (hp : p ∈ s) : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le
  have hnon (p : ℕ) (hp : p ∈ s) : 0 ≤ (n.factorization p : ℝ) * log p :=
    mul_nonneg (by positivity) (Real.log_nonneg (by linarith [hp2 p hp]))
  have hsingle (p : ℕ) (hp : p ∈ s) : (n.factorization p : ℝ) ≤ L / log 2 := by
    apply (le_div_iff₀ hl2).2
    calc
      _ ≤ (n.factorization p : ℝ) * log p := by gcongr; exact hp2 p hp
      _ ≤ ∑ q ∈ s, (n.factorization q : ℝ) * log q := single_le_sum hnon hp
      _ ≤ L := (factor_log hn).trans_le hL
  have hS : (S.card : ℝ) ≤ √L := by
    have hsub : S ⊆ Icc 1 ⌊√L⌋₊ := by
      intro p hp
      have hp' := mem_filter.mp hp
      exact mem_Icc.mpr ⟨by have := hp2 p hp'.1; exact_mod_cast (show (1:ℝ) ≤ p by linarith), Nat.le_floor hp'.2.le⟩
    have hh : S.card ≤ ⌊√L⌋₊ := by simpa using card_le_card hsub
    exact (Nat.cast_le.mpr hh).trans (Nat.floor_le (sqrt_nonneg L))
  have hgS (p : ℕ) (hp : p ∈ S) : g p ≤ log (1 + L / log 2) := by
    have hps := (mem_filter.mp hp).1
    change log (↑(n.factorization p + 1 : ℕ) : ℝ) ≤ _
    apply Real.log_le_log (by positivity)
    push_cast
    linarith [hsingle p hps]
  have hgT (p : ℕ) (hp : p ∈ T) : g p ≤ (n.factorization p : ℝ) := by
    dsimp only [g]
    push_cast
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < (n.factorization p : ℝ) + 1 by positivity)]
  have hlog : 0 < log L := Real.log_pos hL1
  have hT : (∑ p ∈ T, (n.factorization p : ℝ)) ≤ 2 * L / log L := by
    apply (le_div_iff₀ hlog).2
    rw [sum_mul]
    have key : ∑ p ∈ T, (n.factorization p : ℝ) * (log L / 2) ≤ L := by
      calc
        _ ≤ ∑ p ∈ T, (n.factorization p : ℝ) * log p := by
          apply sum_le_sum
          intro p hp
          have hpY : √L ≤ (p : ℝ) := le_of_not_gt (mem_filter.mp hp).2
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [← Real.log_sqrt (by linarith : 0 ≤ L)]
          exact log_le_log (sqrt_pos.mpr (by linarith)) hpY
        _ ≤ ∑ p ∈ s, (n.factorization p : ℝ) * log p :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p hp _ => hnon p hp)
        _ ≤ L := (factor_log hn).trans_le hL
    simp_rw [← mul_div_assoc, ← sum_div] at key
    linarith
  apply add_le_add
  · calc
      _ ≤ ∑ _p ∈ S, log (1 + L / log 2) := sum_le_sum hgS
      _ = (S.card : ℝ) * log (1 + L / log 2) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hS (Real.log_nonneg (by linarith [div_nonneg (show 0 ≤ L by linarith) hl2.le]))
  · exact (sum_le_sum hgT).trans hT

lemma upper_error : ∀ᶠ L : ℝ in atTop, 1 < L ∧ √L * log (1 + L / log 2) ≤ L / log L := by
  have h : Tendsto (fun L : ℝ => log L ^ (2:ℝ) / L ^ (1/2:ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  filter_upwards [(tendsto_order.1 h).2 (1/2) (by norm_num), eventually_ge_atTop (2+1/log 2)] with L hsmall hL
  have hL1 : 1 < L := by linarith [div_nonneg (show (0:ℝ) ≤ 1 by norm_num) hl2.le]
  have hL0 : 0 < L := by linarith
  have hll := log_pos hL1
  have hsqrt := sqrt_pos.mpr hL0
  have hlog : log (1+L/log 2) ≤ 2*log L := by
    have he : log (L^2) = 2*log L := by simp [log_pow]
    rw [← he]
    apply log_le_log (by positivity)
    calc
      _ ≤ L + L/log 2 := by linarith only [hL1]
      _ = (1+1/log 2)*L := by ring
      _ ≤ L*L := mul_le_mul_of_nonneg_right (by linarith) hL0.le
      _ = _ := by ring
  rw [← sqrt_eq_rpow, show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast] at hsmall
  have hs := (div_lt_iff₀ hsqrt).1 hsmall
  refine ⟨hL1, (le_div_iff₀ hll).2 ?_⟩
  calc
    √L * log (1+L/log 2) * log L ≤ √L * (2*log L) * log L := by gcongr
    _ = √L * (2 * (log L)^2) := by ring
    _ ≤ √L * √L := mul_le_mul_of_nonneg_left (by linarith) hsqrt.le
    _ = L := Real.mul_self_sqrt hL0.le

lemma gamma_le_floor {N : ℕ} {α U : ℝ}
    (hU : 0 ≤ U) (h : ∀ n < N, (n.divisors.card : ℝ) ≤ U) : (gamma N α : ℝ) ≤ U := by
  apply (Nat.cast_le.mpr ?_).trans (Nat.floor_le hU)
  unfold gamma
  apply Finset.sup_le
  intro n hn
  exact (beta_le_card n α).trans (Nat.le_floor (h n (mem_range.mp hn)))

lemma upper_at (α : ℝ) : ∀ᶠ N : ℕ in atTop, (gamma N α : ℝ) ≤ (N : ℝ) ^ ((3:ℝ) / log (log N)) := by
  have hcast : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [(Real.tendsto_log_atTop.comp hcast).eventually upper_error,
    eventually_gt_atTop (0:ℕ)] with N hN hN0
  let L := log (N:ℝ)
  have hL : 1 < L := hN.1
  have herr : √L * log (1+L/log 2) ≤ L/log L := hN.2
  have hx : (0:ℝ) < N := by exact_mod_cast hN0
  apply gamma_le_floor (by positivity)
  intro n hn
  by_cases hn0 : n = 0
  · simp [hn0]
    positivity
  have hd : (0:ℝ) < n.divisors.card := by
    exact_mod_cast card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn0⟩
  have hLn : log n ≤ L := log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hn0) (by exact_mod_cast hn.le)
  apply (log_le_log_iff hd (by positivity)).1
  rw [log_rpow hx]
  change log (n.divisors.card : ℝ) ≤ (3/log L)*L
  have h := log_card_bound hn0 hLn hL
  linarith only [h, herr, show L/log L + 2*L/log L = (3/log L)*L by ring]

lemma products_lower {α t Y : ℝ} {N m : ℕ} (ht : t = 1 / α) (ht0 : 0 < t)
    (ht1 : t ≤ 1/2) (hx : 16 ≤ (N : ℝ)) (hY : 1 ≤ Y) (hm : m ≤ (⌊Y⌋₊ : ℕ).primeCounting)
    (hm0 : 0 < m) (hprod : Y^m ≤ ((N : ℝ)/4)^t) : 2^(m-1) ≤ gamma N α := by
  classical
  let x : ℝ := N
  change 16 ≤ x at hx
  change Y^m ≤ (x/4)^t at hprod
  rw [← Nat.primesLE_card_eq_primeCounting] at hm
  obtain ⟨S, hSY, hSm⟩ := exists_subset_card_eq hm
  let D : ℕ := ∏ p ∈ S, p
  have hp (p : ℕ) (h : p ∈ S) : p.Prime := Nat.prime_of_mem_primesLE (hSY h)
  have hpY (p : ℕ) (h : p ∈ S) : (p : ℝ) ≤ Y := by
    have hle := Nat.le_of_mem_primesLE (hSY h)
    exact (Nat.cast_le.mpr hle).trans (Nat.floor_le (by linarith))
  have hD : 0 < D := prod_pos (fun p h => (hp p h).pos)
  have hDt : (D : ℝ) ≤ (x/4)^t := by
    change (↑(∏ p ∈ S, p) : ℝ) ≤ _
    rw [Nat.cast_prod]
    exact (prod_le_prod (fun _ _ => by positivity) hpY).trans (by simpa [hSm] using hprod)
  have hcastD : (D : ℝ) ≤ x/4 := hDt.trans (by
    simpa using Real.rpow_le_rpow_of_exponent_le (show 1 ≤ x/4 by linarith) (show t ≤ 1 by linarith))
  let Q : ℕ := ⌊x / (2 * (D : ℝ))⌋₊
  let n : ℕ := Q * D
  have hnd : x/4 ≤ (n : ℝ) := by
    have h := Nat.lt_floor_add_one (x / (2 * (D : ℝ)))
    have h1 := (div_lt_iff₀ (show 0 < 2*(D:ℝ) by positivity)).1 h
    change x < ((Q : ℝ) + 1) * (2 * (D : ℝ)) at h1
    change x/4 ≤ (Q * D : ℕ)
    push_cast
    nlinarith
  have hnx : (n : ℝ) < (N : ℝ) := by
    have hQ : (Q : ℝ) ≤ x / (2*(D:ℝ)) := Nat.floor_le (by positivity)
    have hL := (le_div_iff₀ (show 0 < 2*(D:ℝ) by positivity)).1 hQ
    change (n : ℝ) < x
    simp only [n, Nat.cast_mul]
    nlinarith
  have hn4 : (4 : ℝ) ≤ n := by linarith
  have hn0 : 0 < n := by exact_mod_cast (show (0:ℝ) < n by linarith)
  have ha : (3/2 : ℝ) < (n : ℝ) - (n : ℝ)^t := by
    have h := Real.rpow_le_rpow_of_exponent_le (by linarith : (1:ℝ) ≤ n) ht1
    rw [← Real.sqrt_eq_rpow] at h
    have hsq := Real.sq_sqrt (by linarith : 0 ≤ (n:ℝ))
    have hg : √(n:ℝ) ≤ (n:ℝ)/2 := by nlinarith [Real.sqrt_nonneg (n:ℝ)]
    linarith
  have hcount : 2^m - 1 ≤ sigmaA (3/2) n α := by
    rw [sigmaA, ← ht]
    have hcard : (S.powerset.erase ∅).card = 2^m - 1 := by
      rw [card_erase_of_mem (empty_mem_powerset _), card_powerset, hSm]
    rw [← hcard]
    refine card_le_card_of_injOn (fun A : Finset ℕ => (∏ p ∈ A, p : ℕ)) ?_ ?_
    · intro A hA
      have hsub := mem_powerset.mp (mem_erase.mp hA).2
      have hpr (p : ℕ) (h : p ∈ A) : p.Prime := hp p (hsub h)
      have hAD : (∏ p ∈ A, p) ∣ D := prod_dvd_prod_of_subset A S id hsub
      have hA1 : 2 ≤ ∏ p ∈ A, p := by
        obtain ⟨p, hpA⟩ := nonempty_iff_ne_empty.mpr (mem_erase.mp hA).1
        exact (hpr p hpA).two_le.trans (Nat.le_of_dvd (prod_pos (fun q h => (hpr q h).pos)) (dvd_prod_of_mem _ hpA))
      have hA2 : (↑(∏ p ∈ A, p) : ℝ) ≤ (n : ℝ)^t := by
        have hd := Nat.le_of_dvd hD hAD
        exact ((Nat.cast_le.mpr hd).trans hDt).trans (Real.rpow_le_rpow (by positivity) hnd ht0.le)
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hAD.trans (dvd_mul_left D Q), hn0.ne'⟩, by
        have hh : (2:ℝ) ≤ ↑(∏ p ∈ A, p) := by exact_mod_cast hA1
        constructor <;> linarith⟩
    · intro A hA B hB heq
      have pA := Nat.primeFactors_prod (fun p hpA => hp p ((mem_powerset.mp (mem_erase.mp hA).2) hpA))
      have pB := Nat.primeFactors_prod (fun p hpB => hp p ((mem_powerset.mp (mem_erase.mp hB).2) hpB))
      exact pA.symm.trans ((congrArg Nat.primeFactors heq).trans pB)
  have hpow : 2^(m-1) ≤ (2:ℕ)^m - 1 := by
    have e : m = (m-1)+1 := by omega
    calc
      2^(m-1) ≤ 2^(m-1)*2-1 := by
        have hpos : 0 < (2:ℕ)^(m-1) := by positivity
        omega
      _ = _ := by rw [← pow_succ, ← e]
  rw [ht] at ha
  exact hpow.trans (hcount.trans (sigma_le_gamma (by exact_mod_cast hnx) (by norm_num) ha))

lemma log_div_vanish : Tendsto (fun L : ℝ => log L / L) atTop (𝓝 0) := by
  simpa using (isLittleO_log_rpow_atTop (show (0:ℝ) < 1 by norm_num)).tendsto_div_nhds_zero

lemma scale_top : Tendsto (fun L : ℝ => L / log L) atTop atTop := by
  have h' : Tendsto (fun L : ℝ => log L / L) atTop (𝓝[Set.Ioi 0] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨log_div_vanish, ?_⟩
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with L hL using div_pos (Real.log_pos hL) (by linarith)
  simpa only [Function.comp_def, inv_div] using tendsto_inv_nhdsGT_zero.comp h'

lemma supply : ∀ᶠ L : ℝ in atTop, L ≤ ((⌊L^2⌋₊ : ℕ).primeCounting : ℝ) := by
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  filter_upwards [(tendsto_order.1 log_div_vanish).2 (log 2 / 16) (by positivity), eventually_ge_atTop (3:ℝ)] with L hS hL
  let n : ℕ := ⌊L^2⌋₊
  change L ≤ (n.primeCounting : ℝ)
  have hfloor : L^2 < (n:ℝ) + 1 := Nat.lt_floor_add_one _
  have hn' : (4:ℝ) ≤ n := by nlinarith [sq_nonneg (L-3)]
  have hn0 : (0:ℝ) < n := by linarith
  have hln : log n ≤ 2 * log L := calc
    log n ≤ log (L^2) := log_le_log hn0 (Nat.floor_le (by positivity))
    _ = _ := by simp [log_pow]
  have hhalf : L^2 ≤ 2 * (n : ℝ) := by linarith
  have hmain : L * log n ≤ log 2 / 4 * (n : ℝ) := calc
    L * log n ≤ L * (2*log L) := mul_le_mul_of_nonneg_left hln (by linarith)
    _ ≤ log 2 / 8 * L^2 := by
      have h := (div_lt_iff₀ (show 0 < L by linarith)).1 hS
      nlinarith [mul_le_mul_of_nonneg_right h.le (show 0 ≤ L by linarith)]
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hhalf (show 0 ≤ log 2 / 8 by positivity)]
  have hlogn : log ((n:ℝ)+1) ≤ log 2 + log n := by
    rw [← log_mul (by norm_num : (2:ℝ) ≠ 0) hn0.ne']
    exact log_le_log (by positivity) (by linarith)
  have hln0 : 0 ≤ log n := log_nonneg (by linarith)
  have hψ := (Chebyshev.psi_ge n).trans (Chebyshev.psi_le_primeCounting_mul_log n)
  apply le_of_mul_le_mul_right _ (Real.log_pos (by linarith : (1:ℝ) < n))
  nlinarith [mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ L by linarith) hln0,
    mul_le_mul_of_nonneg_left hn' hl2.le]

lemma lower_at {α t : ℝ} (ht : t = 1/α) (ht0 : 0 < t) (ht1 : t ≤ 1/2) :
    ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (t * log 2 / 8 / log (log N)) ≤ (gamma N α : ℝ) := by
  have hcast : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLtop := Real.tendsto_log_atTop.comp hcast
  have hlogtop := Real.tendsto_log_atTop.comp hLtop
  have hAtop := (scale_top.comp hLtop).const_mul_atTop (show 0 < t/4 by positivity)
  filter_upwards [hLtop.eventually supply, hLtop.eventually_ge_atTop (2 * log 4),
    hlogtop.eventually_ge_atTop 1, hAtop.eventually_ge_atTop 4, hcast.eventually_ge_atTop 16]
    with N hsup hSlack hlg1 hm4 hx
  let L := log (N:ℝ)
  let A := L / log L
  let m : ℕ := ⌊(t/4) * A⌋₊
  change L ≤ (⌊L^2⌋₊.primeCounting : ℝ) at hsup
  change 2 * log 4 ≤ L at hSlack
  change 1 ≤ log L at hlg1
  change 4 ≤ (t/4) * A at hm4
  have hx0 : (0:ℝ) < N := by linarith
  have hL0 : 0 < L := log_pos (by linarith)
  have hL : 1 < L := by
    by_contra! h
    linarith [log_nonpos hL0.le h]
  have hlg : 0 < log L := by linarith
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hfloor : (t/4) * A < (m:ℝ) + 1 := Nat.lt_floor_add_one _
  have hm0 : 0 < m := by exact_mod_cast (show (0:ℝ) < m by linarith)
  have hmle : (m:ℝ) ≤ (t/4) * A := Nat.floor_le (by positivity)
  have hmL : (m:ℝ) ≤ L := by
    refine (hmle.trans (mul_le_of_le_one_left hA (by linarith))).trans ?_
    exact (div_le_iff₀ hlg).2 (by nlinarith)
  have hprod : (L^2)^m ≤ ((N : ℝ)/4)^t := by
    apply (log_le_log_iff (by positivity : (0:ℝ) < (L^2)^m) (by positivity : (0:ℝ) < ((N : ℝ)/4)^t)).1
    rw [log_pow, log_pow, log_rpow (by positivity), log_div hx0.ne' (by norm_num)]
    push_cast
    calc
      _ ≤ (t/4 * A) * (2 * log L) := mul_le_mul_of_nonneg_right hmle (by positivity)
      _ = t * (L/2) := by dsimp [A]; field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by change L/2 ≤ L - log 4; linarith) ht0.le
  have hbin := products_lower ht ht0 ht1 hx (Y := L^2) (by nlinarith)
    (Nat.cast_le.mp (hmL.trans hsup)) hm0 hprod
  have hmlo : t/8 * A ≤ ((m-1:ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    linarith
  have hcompare : (N:ℝ)^(t*log 2/8 / log L) ≤ (2:ℝ)^(m-1:ℕ) := by
    apply (log_le_log_iff (by positivity) (by positivity)).1
    rw [log_rpow hx0, log_pow]
    calc
      _ = (t/8*A)*log 2 := by dsimp [A, L]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hmlo (log_nonneg (by norm_num))
  exact hcompare.trans (by exact_mod_cast hbin)

end OMA219587

theorem OMA.solution : type_of% @OMA.S_mo_219587.main := by
  intro α hα
  let t : ℝ := 1/α
  have hα0 : 0 < α := by linarith
  have ht0 : 0 < t := by dsimp [t]; positivity
  have ht1 : t ≤ 1/2 := (div_le_iff₀ hα0).2 (by linarith)
  have hc : 0 < t * log 2 / 8 := by positivity
  have h := (OMA219587.lower_at (α := α) rfl ht0 ht1).and (OMA219587.upper_at α)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 h
  exact ⟨t * log 2 / 8, 3, hc, by norm_num, N₁, hN₁⟩