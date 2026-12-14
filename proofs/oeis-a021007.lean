import OMAStatements.S_oeis_a021007

open Filter MeasureTheory OMA.S_oeis_a021007
open scoped Topology

namespace OMA.A021007Proof

private def Twin (p : ℕ) : Prop := p.Prime ∧ (p + 2).Prime

private instance : DecidablePred Twin := fun p => by
  unfold Twin
  infer_instance

private lemma index_count (p : ℕ) : twinIndex p = Nat.count Twin p := by
  rw [Nat.count_eq_card_filter_range]
  rfl

private lemma count_succ (p : ℕ) : twinPairCount p = Nat.count Twin (p + 1) := by
  rw [Nat.count_eq_card_filter_range]
  rfl

-- adapted from `tprod_pos` in proofs/HardyLittlewood.not_first_and_secondHardyLittlewoodConjecture.lean
private lemma constant_pos : 0 < twinPrimeConstant := by
  let f : {p : ℕ // p.Prime ∧ 2 < p} → ℝ :=
    fun p => 1 - 1 / ((p.val : ℝ) - 1) ^ 2
  have hbase (p : {p : ℕ // p.Prime ∧ 2 < p}) : (2 : ℝ) ≤ (p.val : ℝ) - 1 := by
    have hp : 3 ≤ p.val := p.property.2
    exact le_sub_iff_add_le.mpr (by exact_mod_cast hp)
  have hpos (p) : 0 < f p := by
    dsimp [f]
    have hp := hbase p
    rw [sub_pos, div_lt_one (by positivity)]
    nlinarith [sq_nonneg ((p.val : ℝ) - 2)]
  have hs : Summable fun p => f p - 1 := by
    have h : Summable (fun n : ℕ => (1 / (n : ℝ) ^ 2)) :=
      Real.summable_one_div_nat_pow.mpr one_lt_two
    have hinj : Function.Injective (fun p : {p : ℕ // p.Prime ∧ 2 < p} => p.val - 1) := by
      intro p q hpq
      apply Subtype.ext
      change p.val - 1 = q.val - 1 at hpq
      have hp := p.property.2
      have hq := q.property.2
      omega
    refine ((h.comp_injective hinj).neg).congr fun p => ?_
    have hp : 1 ≤ p.val := by have := p.property.2; omega
    simp [f, Nat.cast_sub hp]
  have hlog : Summable fun p => Real.log (f p) :=
    (Real.summable_log_one_add_of_summable hs).congr fun p => by rw [add_sub_cancel]
  change 0 < ∏' p, f p
  rw [← Real.rexp_tsum_eq_tprod hpos hlog]
  exact Real.exp_pos _

private noncomputable def root (x : ℝ) : ℝ := x ^ (1 / 8 : ℝ)

private lemma root_pow {x : ℝ} (hx : 0 ≤ x) : root x ^ 8 = x := by
  unfold root
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

private lemma log_le_root (x : ℝ) (hx : 0 ≤ x) : Real.log x ≤ 8 * root x := by
  simpa [root, div_eq_mul_inv, mul_comm] using Real.log_le_rpow_div hx (by norm_num : (0 : ℝ) < 1/8)

private lemma tendsto_root : Tendsto root atTop atTop :=
  tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)

private lemma li_lower (n : ℕ) (hn : 4 ≤ n) :
    root (n : ℝ) ^ 6 / 128 ≤ liTwo n := by
  let x : ℝ := n
  have hx : 4 ≤ x := by dsimp [x]; exact_mod_cast hn
  let t := root x
  have ht₀ : 0 < t := Real.rpow_pos_of_pos (by linarith) _
  have ht₈ : t ^ 8 = x := root_pow (by linarith)
  have h₂x : (2 : ℝ) ≤ x := by linarith
  have hi : IntervalIntegrable (fun u : ℝ => 1 / Real.log u ^ 2) volume 2 x := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le h₂x]
    refine continuousOn_const.div (Real.continuousOn_log.mono ?_ |>.pow 2) ?_
    · intro u hu
      exact Set.mem_compl_singleton_iff.mpr (by linarith [hu.1] : 0 < u).ne'
    · intro u hu
      exact pow_ne_zero _ (Real.log_pos (by linarith [hu.1])).ne'
  have hcmp : (∫ _ : ℝ in (2 : ℝ)..x, 1 / (64 * t ^ 2)) ≤
      ∫ u in (2 : ℝ)..x, 1 / Real.log u ^ 2 := by
    refine intervalIntegral.integral_mono_on h₂x intervalIntegrable_const hi fun u hu => ?_
    have hl₀ : 0 < Real.log u := Real.log_pos (by linarith [hu.1])
    have hl := (Real.log_le_log (by linarith [hu.1]) hu.2).trans (log_le_root x (by linarith))
    apply one_div_le_one_div_of_le (by positivity)
    calc
      Real.log u ^ 2 ≤ (8 * t) ^ 2 := by gcongr
      _ = 64 * t ^ 2 := by ring
  rw [intervalIntegral.integral_const, smul_eq_mul] at hcmp
  unfold liTwo
  change t ^ 6 / 128 ≤ ∫ u in (2 : ℝ)..max 2 x, 1 / Real.log u ^ 2
  rw [max_eq_right h₂x]
  refine le_trans ?_ hcmp
  have hden : 0 < 64 * t ^ 2 := by positivity
  rw [← mul_div_assoc, le_div_iff₀ hden]
  nlinarith

private lemma count_lower (h : HardyLittlewoodTwin) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c * root (n : ℝ) ^ 6 ≤ twinPairCount n := by
  obtain ⟨φ, hφ, hEq⟩ := Asymptotics.IsEquivalent.exists_eq_mul h
  refine ⟨twinPrimeConstant / 128, by positivity [constant_pos], ?_⟩
  have hφ' : ∀ᶠ n in atTop, (1 / 2 : ℝ) < φ n :=
    hφ.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  filter_upwards [hEq, hφ', eventually_ge_atTop 4] with n hn hφn h4
  change (twinPairCount n : ℝ) = φ n * ((2 * twinPrimeConstant) * liTwo n) at hn
  have hC : 0 ≤ twinPrimeConstant := constant_pos.le
  have hli := li_lower n h4
  have hli₀ : 0 ≤ liTwo n := (by positivity : 0 ≤ root (n : ℝ) ^ 6 / 128).trans hli
  rw [hn]
  calc
    twinPrimeConstant / 128 * root (n : ℝ) ^ 6 = twinPrimeConstant * (root (n : ℝ) ^ 6 / 128) := by ring
    _ ≤ twinPrimeConstant * liTwo n := by gcongr
    _ = (1 / 2 : ℝ) * ((2 * twinPrimeConstant) * liTwo n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hφn.le (by positivity)

private lemma infinite_twins {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ n : ℕ in atTop, c * root (n : ℝ) ^ 6 ≤ twinPairCount n) :
    (Set.ofPred Twin).Infinite := by
  have hroot : Tendsto (fun n : ℕ => root (n : ℝ)) atTop atTop :=
    tendsto_root.comp tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => c * root (n : ℝ) ^ 6) atTop atTop :=
    (tendsto_const_mul_pow_atTop (by decide : 6 ≠ 0) hc).comp hroot
  have ht : Tendsto (fun n => (twinPairCount n : ℝ)) atTop atTop :=
    tendsto_atTop_mono' _ h hl
  by_contra! hf
  obtain ⟨n, hn⟩ := (ht.eventually_gt_atTop (hf.toFinset.card : ℝ)).exists
  have hle := Nat.count_le_card hf (n + 1)
  rw [← count_succ] at hle
  exact hn.not_ge (by exact_mod_cast hle)

private def pairProduct (p : ℕ) : ℕ := p * (p + 2)

private lemma log_product_le (x : ℝ) (hx : 2 ≤ x) (ht : 1 ≤ root x) :
    Real.log (x * (x + 2)) ≤ 17 * root x := by
  have hx₀ : 0 < x := by linarith
  have h := Real.log_le_log (show 0 < x + 2 by positivity) (show x + 2 ≤ 2 * x by linarith)
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hx₀.ne'] at h
  rw [Real.log_mul hx₀.ne' (by positivity : x + 2 ≠ 0)]
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2), log_le_root x hx₀.le]

private lemma log_product_diff_le {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    (y - x) / y ≤ Real.log (y * (y + 2)) - Real.log (x * (x + 2)) := by
  have hy : 0 < y := hx.trans_le hxy
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne', inv_div] at h
  rw [Real.log_mul hy.ne' (by positivity : y + 2 ≠ 0),
    Real.log_mul hx.ne' (by positivity : x + 2 ≠ 0), sub_div, div_self hy.ne']
  linarith [Real.log_le_log (show 0 < x + 2 by positivity)
    (show x + 2 ≤ y + 2 by linarith)]

-- The monotone logarithmic differences bound the last difference by the preceding sum.
private lemma log_diff_bound (L : ℕ → ℝ) (N : ℕ) (hL : ∀ n, 0 ≤ L n)
    (hconc : ∀ n ≥ N, L (n + 2) - L (n + 1) ≤ L (n + 1) - L n)
    (n : ℕ) (hn : N ≤ n) :
    ((n : ℝ) - N) * (L (n + 1) - L n) ≤ L n := by
  induction n, hn using Nat.le_induction with
  | base => simpa using hL N
  | succ n hn ih =>
    have hcoeff : (0 : ℝ) ≤ (n : ℝ) + 1 - (N : ℝ) := by
      have : (N : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    push_cast
    calc
      _ ≤ ((n : ℝ) + 1 - (N : ℝ)) * (L (n + 1) - L n) :=
        mul_le_mul_of_nonneg_left (hconc n hn) hcoeff
      _ = ((n : ℝ) - N) * (L (n + 1) - L n) + (L (n + 1) - L n) := by ring
      _ ≤ _ := by linarith

private lemma small_gaps (p : ℕ → ℕ) (hp : StrictMono p) (hp₂ : ∀ n, 2 ≤ p n)
    (N : ℕ) (hconc : ∀ n ≥ N, pairProduct (p n) * pairProduct (p (n + 2)) <
      pairProduct (p (n + 1)) ^ 2)
    {c : ℝ} (hc : 0 < c)
    (hcount : ∀ᶠ n : ℕ in atTop, c * root (p n : ℝ) ^ 6 ≤ (n : ℝ) + 1) :
    ∀ᶠ n in atTop, (p (n + 1) - p n) ^ 2 ≤ p n := by
  let Q (n : ℕ) : ℝ := (p n : ℝ) * ((p n : ℝ) + 2)
  let L (n : ℕ) := Real.log (Q n)
  have hp₂r (n : ℕ) : (2 : ℝ) ≤ p n := by exact_mod_cast hp₂ n
  have hQ (n : ℕ) : 0 < Q n := by unfold Q; have := hp₂r n; positivity
  have hL (n : ℕ) : 0 ≤ L n := by
    apply Real.log_nonneg
    dsimp [Q]
    nlinarith [hp₂r n, sq_nonneg ((p n : ℝ) - 1)]
  have hdiff (n : ℕ) (hn : N ≤ n) : L (n + 2) - L (n + 1) ≤ L (n + 1) - L n := by
    have hq : Q n * Q (n + 2) < Q (n + 1) ^ 2 := by
      unfold Q
      exact_mod_cast hconc n hn
    have hl := Real.log_le_log (mul_pos (hQ n) (hQ (n + 2))) hq.le
    rw [Real.log_mul (hQ n).ne' (hQ (n + 2)).ne', Real.log_pow] at hl
    change L n + L (n + 2) ≤ (2 : ℕ) * L (n + 1) at hl
    norm_num at hl
    linarith
  have hr : Tendsto (fun n : ℕ => root (p n : ℝ)) atTop atTop :=
    tendsto_root.comp (tendsto_natCast_atTop_atTop.comp hp.tendsto_atTop)
  filter_upwards [hcount, eventually_ge_atTop N,
    hr.eventually_ge_atTop (max 1 ((36 + (N : ℝ)) / c))] with n hcnt hn ht
  let x : ℝ := p n
  let y : ℝ := p (n + 1)
  let t := root x
  have hx : 2 ≤ x := hp₂r n
  have hxy : x ≤ y := by dsimp [x, y]; exact_mod_cast hp.monotone (Nat.le_succ n)
  have ht₁ : 1 ≤ t := (le_max_left ..).trans ht
  have ht₈ : t ^ 8 = x := root_pow (by linarith)
  have hn₀ : 0 ≤ (n : ℝ) - N := sub_nonneg.mpr (by exact_mod_cast hn)
  have ht₄ : 1 ≤ t ^ 4 := one_le_pow₀ ht₁
  have ht₅ : 1 ≤ t ^ 5 := one_le_pow₀ ht₁
  by_contra! hgap
  have hg : x < (y - x) ^ 2 := by
    have hg' : (p n : ℝ) < ((p (n + 1) - p n : ℕ) : ℝ) ^ 2 := by exact_mod_cast hgap
    rwa [Nat.cast_sub (hp.monotone (Nat.le_succ n))] at hg'
  have hd : t ^ 4 ≤ y - x := by
    by_contra! hd
    have h := pow_le_pow_left₀ (sub_nonneg.mpr hxy) hd.le 2
    have ht₄₂ : (t ^ 4) ^ 2 = x := by rw [← pow_mul]; exact ht₈
    rw [ht₄₂] at h
    exact hg.not_ge h
  have hratio : 1 / (t ^ 4 + 1) ≤ (y - x) / y := by
    have hy : 0 < y := by linarith
    rw [div_le_div_iff₀ (by linarith) hy, one_mul]
    have hm := mul_le_mul_of_nonneg_left hd (show 0 ≤ t ^ 4 by linarith)
    nlinarith only [hm, ht₈]
  have hstep : (y - x) / y ≤ L (n + 1) - L n :=
    log_product_diff_le (by linarith) hxy
  have hb := (mul_le_mul_of_nonneg_left (hratio.trans hstep) hn₀).trans
    (log_diff_bound L N hL hdiff n hn)
  rw [mul_one_div, div_le_iff₀ (show 0 < t ^ 4 + 1 by linarith)] at hb
  have hupper : (n : ℝ) - N ≤ 34 * t ^ 5 := calc
    _ ≤ L n * (t ^ 4 + 1) := hb
    _ ≤ (17 * t) * (2 * t ^ 4) :=
      mul_le_mul (log_product_le x hx ht₁) (by linarith) (by linarith) (by linarith)
    _ = _ := by ring
  have hct : 36 + (N : ℝ) ≤ c * t := by
    have hle : (36 + (N : ℝ)) / c ≤ t := (le_max_right ..).trans ht
    exact mul_comm t c ▸ (div_le_iff₀ hc).mp hle
  have hc' : (36 + (N : ℝ)) * t ^ 5 ≤ c * t ^ 6 := calc
    _ ≤ (c * t) * t ^ 5 := mul_le_mul_of_nonneg_right hct (by linarith)
    _ = _ := by ring
  have hn' : (n : ℝ) + 1 < (36 + (N : ℝ)) * t ^ 5 := by
    nlinarith only [hupper, ht₅, mul_nonneg (Nat.cast_nonneg N) (sub_nonneg.mpr ht₅)]
  exact hn'.not_ge (hc'.trans hcnt)

-- An increase of the integer gaps would reverse the product inequality.
private lemma gap_le {a b c : ℕ} (hab : a ≤ b) (hsmall : (b - a) ^ 2 ≤ a)
    (hconc : pairProduct a * pairProduct c < pairProduct b ^ 2) :
    c - b ≤ b - a := by
  by_contra! hgap
  let d := b - a
  have hc : a + 2 * d + 1 ≤ c := by omega
  have hprod (u : ℕ) : (b + u) ^ 2 ≤ (a + u) * (c + u) := calc
    _ = (a + u) * (a + u + 2 * d) + d ^ 2 := by
      rw [show b = a + d by omega]
      ring
    _ ≤ (a + u) * (a + u + 2 * d) + (a + u) :=
      Nat.add_le_add_left (hsmall.trans (Nat.le_add_right a u)) _
    _ = (a + u) * (a + u + 2 * d + 1) := by ring
    _ ≤ (a + u) * (c + u) := Nat.mul_le_mul_left _ (by omega)
  have hh := Nat.mul_le_mul (hprod 0) (hprod 2)
  simp only [Nat.add_zero] at hh
  rw [← mul_pow, mul_mul_mul_comm a c (a + 2) (c + 2)] at hh
  exact hconc.not_ge hh

-- adapted from `OMA.solution` in proofs/MaximalPrimeGap.infinite_maximalPrimeGapIndex.lean
private lemma exists_gap_gt (h : (Set.ofPred Twin).Infinite) (N M : ℕ) :
    ∃ n ≥ N, M < Nat.nth Twin (n + 1) - Nat.nth Twin n := by
  let p := Nat.nth Twin
  let F := (p N + M + 2).factorial
  have hF : 0 < F := Nat.factorial_pos _
  have hNF : p N ≤ F :=
    (by omega : p N ≤ p N + M + 2).trans (Nat.self_le_factorial _)
  let k := Nat.count Twin (F + 2)
  have hhi : F + 2 ≤ p k := Nat.le_nth_count h _
  have hk : N < k := (Nat.nth_lt_nth h).mp (show p N < p k by omega)
  have hlo : p (k - 1) < F + 2 := Nat.nth_lt_of_lt_count (show k - 1 < k by omega)
  have hfar : F + M + 1 < p k := by
    by_contra! htop
    let d := p k - F
    have hd : d ∣ p k := by
      rw [show p k = F + d by omega]
      exact (Nat.dvd_factorial (by omega) (by omega)).add dvd_rfl
    exact Nat.not_prime_of_dvd_of_lt hd (by omega) (by omega) (Nat.nth_mem_of_infinite h k).1
  refine ⟨k - 1, by omega, ?_⟩
  change M < p (k - 1 + 1) - p (k - 1)
  rw [show k - 1 + 1 = k by omega]
  omega

end OMA.A021007Proof

open OMA.A021007Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a021007.main := by
  intro h
  obtain ⟨c, hc, hcount⟩ := count_lower h
  have hinf := infinite_twins hc hcount
  let p := Nat.nth Twin
  have hp : StrictMono p := Nat.nth_strictMono hinf
  have hTwin (n : ℕ) : Twin (p n) := Nat.nth_mem_of_infinite hinf n
  have hindex (n : ℕ) : twinIndex (p n) = n := by
    rw [index_count]
    exact Nat.count_nth_of_infinite hinf n
  have huniq {x n : ℕ} (hx : Twin x) (hi : twinIndex x = n) : x = p n := by
    rw [index_count] at hi
    rw [← hi]
    exact (Nat.nth_count hx).symm
  have hcount' : ∀ᶠ n : ℕ in atTop, c * root (p n : ℝ) ^ 6 ≤ (n : ℝ) + 1 := by
    refine (hp.tendsto_atTop.eventually hcount).mono fun n hn => ?_
    have heq : twinPairCount (p n) = n + 1 := by
      rw [count_succ]
      exact Nat.count_nth_succ_of_infinite hinf n
    change c * root (p n : ℝ) ^ 6 ≤ twinPairCount (p n) at hn
    simpa [heq] using hn
  rw [Set.infinite_iff_exists_gt]
  by_contra! hbounded
  obtain ⟨N, hN⟩ := hbounded
  have hconc (n : ℕ) (hn : N ≤ n) : pairProduct (p n) * pairProduct (p (n + 2)) <
      pairProduct (p (n + 1)) ^ 2 := by
    have hmem : IsA021007 (p (n + 1) + 2) := by
      by_contra hnot
      have hb := hN (p (n + 1)) ⟨(hTwin _).1, (hTwin _).2, hnot⟩
      have hl : n + 1 ≤ p (n + 1) := hp.id_le (n + 1)
      omega
    obtain ⟨x, _, _, hx, hmid⟩ := hmem
    have heq : x = p (n + 1) := Nat.add_right_cancel hx
    subst x
    obtain ⟨l, r, hl₁, hl₂, hli, hr₁, hr₂, hri, hlt⟩ :=
      hmid 1 (by decide) (by rw [hindex]; omega)
    rw [hindex, show n + 1 - 1 = n by omega] at hli
    rw [hindex] at hri
    rw [huniq ⟨hl₁, hl₂⟩ hli, huniq ⟨hr₁, hr₂⟩ hri] at hlt
    exact hlt
  have hsmall := small_gaps p hp (fun n => (hTwin n).1.two_le) N hconc hc hcount'
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hsmall.and (eventually_ge_atTop N))
  let gap (n : ℕ) := p (n + 1) - p n
  have hdec (n : ℕ) (hn : K ≤ n) : gap (n + 1) ≤ gap n :=
    gap_le (hp.monotone (Nat.le_succ n)) (hK n hn).1 (hconc n (hK n hn).2)
  have hle (n : ℕ) (hn : K ≤ n) : gap n ≤ gap K := by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih => exact (hdec n hn).trans ih
  obtain ⟨n, hn, hg⟩ := exists_gap_gt hinf K (gap K)
  exact hg.not_ge (hle n hn)
