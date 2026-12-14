import FormalConjectures.ErdosProblems.«945»

open Finset Filter Real Erdos945

namespace OMA.E945

private abbrev vals (H T : ℕ) : Finset ℕ :=
  (univ : Finset ((Fin T → Fin (H + 1)) × Fin ((H + 1) ^ T + 1))).image fun w =>
    (∏ j : Fin T, (j.val + 1) ^ (w.1 j).val) * w.2.val

private lemma mem_vals {m N : ℕ} (hm : 2 ≤ m) (hN : N ≠ 0) (hmax : N ≤ 2 ^ (m ^ 8))
    (hgood : ∀ q ∈ Ioc 1 (2 ^ (m ^ 2)), ¬ q ^ 2 ∣ N) : τ N ∈ vals (m ^ 8) (m ^ 3) := by
  classical
  let H := m ^ 8; let T := m ^ 3; let e := N.factorization; let S := N.primeFactors
  let lo := S.filter fun p => e p < T; let hi := S.filter fun p => ¬ e p < T
  have hT : 2 ≤ T := by dsimp [T]; nlinarith [sq_nonneg (m - 2 : ℤ)]
  have hprod : ∏ p ∈ S, p ^ e p = N := (Nat.prod_primeFactors_pow_factorization hN).symm
  have hp {p} (h : p ∈ S) := (Nat.mem_primeFactors.mp h).1
  have hepos {p} (h : p ∈ S) : 1 ≤ e p := ((hp h).dvd_iff_one_le_factorization hN).mp (Nat.mem_primeFactors.mp h).2.1
  have hcard : S.card ≤ H := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp <| calc
    2 ^ S.card = ∏ _ ∈ S, 2 := by simp
    _ ≤ ∏ p ∈ S, p ^ e p := prod_le_prod' fun p h => (hp h).two_le.trans (Nat.le_self_pow (by have := hepos h; omega) _)
    _ ≤ 2 ^ H := hprod.le.trans hmax
  have hval {p} (h : p ∈ S) : e p ≤ H := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp <|
    (Nat.pow_le_pow_left (hp h).two_le _).trans ((Nat.le_of_dvd (Nat.pos_of_ne_zero hN) (Nat.ordProj_dvd _ _)).trans hmax)
  have hhi : hi.card ≤ T := by
    have ha (p) (h : p ∈ hi) : 2 ^ (m ^ 2 * T) ≤ p ^ e p := by
      obtain ⟨hpS, hpt⟩ := mem_filter.mp h
      have hbig : 2 ^ (m ^ 2) ≤ p := by_contra fun h => hgood p (mem_Ioc.mpr ⟨(hp hpS).one_lt, (not_le.mp h).le⟩)
        (((hp hpS).pow_dvd_iff_le_factorization hN).mpr (show 2 ≤ e p by omega))
      rw [pow_mul]; exact (Nat.pow_le_pow_left hbig T).trans (Nat.pow_le_pow_right (hp hpS).pos (by omega))
    have hpow : 2 ^ (m ^ 2 * T * hi.card) ≤ 2 ^ H := calc
      _ = ∏ _ ∈ hi, 2 ^ (m ^ 2 * T) := by rw [prod_const, pow_mul]
      _ ≤ ∏ p ∈ hi, p ^ e p := prod_le_prod' ha
      _ ≤ ∏ p ∈ S, p ^ e p := prod_le_prod_of_subset_of_one_le (filter_subset _ _) (fun _ _ => Nat.zero_le _)
          fun p h _ => Nat.one_le_pow _ _ (hp h).pos
      _ ≤ 2 ^ H := hprod.le.trans hmax
    have hh := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
    rw [show H = m ^ 2 * T * T by dsimp [H, T]; ring] at hh
    exact Nat.le_of_mul_le_mul_left hh (by dsimp [T]; positivity)
  let c (j : ℕ) := (lo.filter fun p => e p = j).card
  have hc (j) : c j ≤ H := (card_le_card (filter_subset _ _)).trans ((card_le_card (filter_subset _ _)).trans hcard)
  let v := ∏ p ∈ hi, (e p + 1)
  have hv : v ≤ (H + 1) ^ T := (prod_le_prod' fun p h => Nat.succ_le_succ (hval (mem_filter.mp h).1)).trans <| by
    rw [prod_const]; exact Nat.pow_le_pow_right (by omega) hhi
  refine mem_image.mpr ⟨(fun j : Fin T => ⟨c j, by have := hc j; omega⟩, (⟨v, by omega⟩ : Fin ((H + 1) ^ T + 1))), mem_univ _, ?_⟩
  change (∏ j : Fin T, (j.val + 1) ^ c j.val) * v = τ N
  rw [Fin.prod_univ_eq_prod_range fun j => (j + 1) ^ c j]
  have hlow := prod_fiberwise_of_maps_to' (s := lo) (t := range T) (g := e)
    (fun p h => mem_range.mpr (mem_filter.mp h).2) (· + 1)
  simp only [prod_const] at hlow
  rw [show (∏ j ∈ range T, (j + 1) ^ c j) = ∏ p ∈ lo, (e p + 1) from hlow, Erdos945.τ, Nat.card_divisors hN]
  exact prod_filter_mul_prod_filter_not _ _ _

private lemma global_bnd {x m : ℕ} (hm : 2 ≤ m) (hx : x ≤ 2 ^ (m ^ 8)) : F x ≤ 12 * ((m ^ 8 + 1) ^ (m ^ 3)) ^ 2 := by
  classical
  refine csSup_le ⟨0, 0, by simp, by simp⟩ fun k ⟨n, hn, hinj⟩ => ?_
  have hn' : n + k ≤ 2 ^ (m ^ 8) := (by exact_mod_cast hn : n + k ≤ x).trans hx
  let Y := 2 ^ (m ^ 2); let A := (m ^ 8 + 1) ^ (m ^ 3)
  let badq (q : ℕ) := (range k).filter fun t => q ^ 2 ∣ t + (n + 1)
  let bad := (Ioc 1 Y).biUnion badq; let good := range k \ bad
  have hsq : ∑ q ∈ Ioc 1 Y, ((q : ℝ) ^ 2)⁻¹ ≤ 3 / 4 := by
    have hY2 : 2 ≤ Y := Nat.le_self_pow (by positivity) _
    rw [show Ioc 1 Y = insert 2 (Ioc 2 Y) by ext q; simp; omega, sum_insert (by simp)]
    have h := sum_Ioc_inv_sq_le_sub (α := ℝ) (k := 2) (n := Y) (by decide) hY2
    norm_num at h ⊢; linarith [inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) Y)]
  have hb : (bad.card : ℝ) ≤ (k : ℝ) * (3 / 4) + Y := by
    have hq (q : ℕ) : ((badq q).card : ℝ) ≤ (k : ℝ) * ((q : ℝ) ^ 2)⁻¹ + 1 := by
      have h1 : (badq q).card ≤ k / q ^ 2 + 1 := by
        simpa using card_le_card_of_injOn (s := badq q) (t := range (k / q ^ 2 + 1)) (· / q ^ 2)
          (fun t ht => mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp (mem_filter.mp ht).1).le)))
          fun u hu v hv he => by
            have hm := (Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp hu).2).trans (Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp hv).2).symm
            have hr : u % q ^ 2 = v % q ^ 2 := Nat.ModEq.add_right_cancel' (n + 1) hm
            have h1 := Nat.div_add_mod u (q ^ 2); have h2 := Nat.div_add_mod v (q ^ 2)
            change u / q ^ 2 = v / q ^ 2 at he; rw [he, hr] at h1; omega
      exact (Nat.cast_le.mpr h1).trans (by push_cast; rw [← div_eq_mul_inv]; gcongr; exact_mod_cast Nat.cast_div_le (α := ℝ) (m := k) (n := q ^ 2))
    calc (bad.card : ℝ) ≤ ∑ q ∈ Ioc 1 Y, ((badq q).card : ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ ∑ q ∈ Ioc 1 Y, ((k : ℝ) * ((q : ℝ) ^ 2)⁻¹ + 1) := sum_le_sum fun q _ => hq q
      _ ≤ (k : ℝ) * (3 / 4) + Y := by
          rw [sum_add_distrib, ← mul_sum]; simp only [sum_const, nsmul_eq_mul, mul_one, Nat.card_Ioc]
          exact add_le_add (mul_le_mul_of_nonneg_left hsq (by positivity)) (by exact_mod_cast Nat.sub_le Y 1)
  have hg : good.card ≤ (vals (m ^ 8) (m ^ 3)).card := card_le_card_of_injOn (fun t => τ (t + (n + 1)))
    (fun t ht => let ⟨ht1, ht2⟩ := mem_sdiff.mp ht; have := mem_range.mp ht1
      mem_vals hm (by omega) (by omega) fun q hq hd => ht2 (mem_biUnion.mpr ⟨q, hq, mem_filter.mpr ⟨ht1, hd⟩⟩))
    fun t ht u hu he => by
      have := mem_range.mp (mem_sdiff.mp ht).1; have := mem_range.mp (mem_sdiff.mp hu).1
      have := hinj (x₁ := t + (n + 1)) ⟨by omega, by omega⟩ (x₂ := u + (n + 1)) ⟨by omega, by omega⟩ he; omega
  have hcard : (vals (m ^ 8) (m ^ 3)).card ≤ A * (A + 1) :=
    card_image_le.trans_eq (by simp [A])
  have hr : (k : ℝ) ≤ (A : ℝ) * (A + 1) + bad.card := by
    have hp := card_le_card_sdiff_add_card (s := range k) (t := bad)
    rw [card_range] at hp; exact_mod_cast hp.trans (Nat.add_le_add_right (hg.trans hcard) _)
  have hk : k ≤ 4 * (A * (A + 1) + Y) := by exact_mod_cast (show (k : ℝ) ≤ 4 * ((A : ℝ) * (A + 1) + Y) by linarith)
  have hA : 1 ≤ A := Nat.one_le_pow _ _ (by omega)
  have hm8 : 0 < m ^ 8 := pow_pos (by omega) _
  have hY : Y ≤ A := (Nat.pow_le_pow_left (show 2 ≤ m ^ 8 + 1 by omega) _).trans
    (Nat.pow_le_pow_right (by positivity) (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 3)))
  change k ≤ 12 * A ^ 2; nlinarith

end OMA.E945

theorem OMA.solution : type_of% @Erdos945.erdos_945.variants.upper_bound := by
  refine Asymptotics.IsBigO.of_bound 30000 ?_
  filter_upwards [eventually_ge_atTop (16 : ℕ)] with x hx
  have hx0 : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hx16 : (16 : ℝ) ≤ x := by exact_mod_cast hx
  have hex : ∃ m : ℕ, x ≤ 2 ^ (m ^ 8) :=
    ⟨x, Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_self_pow (by decide) _))⟩
  let m := Nat.find hex
  have hmmax : x ≤ 2 ^ (m ^ 8) := Nat.find_spec hex
  have hm : 2 ≤ m := by by_contra! hh; interval_cases m <;> norm_num at hmmax <;> omega
  have hprev : 2 ^ ((m - 1) ^ 8) < x := lt_of_not_ge (Nat.find_min hex (show m - 1 < m by omega))
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hlogm := Real.log_pos (by linarith : 1 < (m : ℝ))
  have hlogx := Real.log_pos (by linarith : 1 < (x : ℝ))
  have hlog2 : 1 / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2' : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hsmall : log x ≤ (m : ℝ) ^ 8 := by
    have h := Real.log_le_log hx0 (show (x : ℝ) ≤ (2 : ℝ) ^ (m ^ 8) by exact_mod_cast hmmax)
    rw [log_pow, Nat.cast_pow] at h; nlinarith [mul_le_mul_of_nonneg_left hlog2' (show 0 ≤ (m : ℝ) ^ 8 by positivity)]
  have hlarge : (m : ℝ) ^ 4 ≤ 32 * √(log x) := by
    have h := Real.log_lt_log (by positivity : 0 < (2 : ℝ) ^ ((m - 1) ^ 8)) (show (2 : ℝ) ^ ((m - 1) ^ 8) < x by exact_mod_cast hprev)
    rw [log_pow, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at h
    have ht : ((m : ℝ) / 2) ^ 8 ≤ ((m : ℝ) - 1) ^ 8 := pow_le_pow_left₀ (by positivity) (by linarith) _
    exact (sq_le_sq₀ (by positivity) (by positivity)).mp <| by
      nlinarith only [ht, h, mul_le_mul_of_nonneg_left hlog2 (show 0 ≤ ((m : ℝ) - 1) ^ 8 by positivity), Real.sq_sqrt hlogx.le, hlogx]
  have hll : log (log x) ≤ 8 * log m := by simpa only [log_pow, Nat.cast_ofNat] using Real.log_le_log hlogx hsmall
  have hlpos : 0 < log (log x) := Real.log_pos <| by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16; have h16 := Real.log_pow (2 : ℝ) 4; norm_num at h16; linarith
  have hsq : (log m) ^ 2 ≤ 4 * (m : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (by linarith : (0 : ℝ) < m))
    rw [Real.log_sqrt (by linarith)] at h
    have := pow_le_pow_left₀ hlogm.le (by linarith : log m ≤ 2 * √(m : ℝ)) 2; nlinarith [Real.sq_sqrt (by linarith : (0 : ℝ) ≤ m)]
  have hhF : log (F x) ≤ 22 * (m : ℝ) ^ 3 * log m := by
    by_cases h0 : F x = 0
    · simp only [h0, Nat.cast_zero, Real.log_zero]; positivity
    have h := Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero h0 : (0 : ℝ) < F x)
      (show (F x : ℝ) ≤ 12 * (((m : ℝ) ^ 8 + 1) ^ (m ^ 3)) ^ 2 by exact_mod_cast OMA.E945.global_bnd hm hmmax)
    rw [log_mul (by norm_num) (by positivity), log_pow, log_pow, Nat.cast_pow] at h
    have h9 := Real.log_le_log (by positivity) (show (m : ℝ) ^ 8 + 1 ≤ (m : ℝ) ^ 9 by
      have : 1 ≤ (m : ℝ) ^ 8 := one_le_pow₀ (by linarith); nlinarith [mul_le_mul_of_nonneg_right hm2 (show 0 ≤ (m : ℝ) ^ 8 by positivity)])
    rw [log_pow] at h9
    have h12 : log 12 ≤ 4 * log m := by
      simpa only [log_pow, Nat.cast_ofNat] using Real.log_le_log (by norm_num)
        ((by norm_num : (12 : ℝ) ≤ 2 ^ 4).trans (pow_le_pow_left₀ (by norm_num) hm2 _))
    have h1 : 1 ≤ (m : ℝ) ^ 3 := one_le_pow₀ (by linarith)
    norm_num at h h9; nlinarith [mul_le_mul_of_nonneg_left h9 (show 0 ≤ (m : ℝ) ^ 3 by positivity), mul_le_mul_of_nonneg_right h1 hlogm.le]
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.log_natCast_nonneg (F x)), abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hlpos.le)]
  rw [← mul_div_assoc]; refine (le_div_iff₀ hlpos).2 ?_
  have := mul_le_mul hhF hll hlpos.le (by positivity)
  nlinarith [Real.sqrt_nonneg (log x), mul_le_mul_of_nonneg_left hsq (show 0 ≤ (m : ℝ) ^ 3 by positivity)]
