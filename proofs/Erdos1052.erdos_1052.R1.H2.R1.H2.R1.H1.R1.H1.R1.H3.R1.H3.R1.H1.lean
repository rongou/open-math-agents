import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1

/-! Completes the odd-exponent minimum case of PR #41991. The proof excludes every possible minimum using the unitary product and ordinary-prime successor inequalities. The finite descent and collision lemma of @Pixelstorm44 are used in the lower-prime part. -/

/-
# The three remaining least odd repeated primes in the thick 991 branch

H1 reduces the six bases of PR #41991 to 7927, 8191 and 16381. At the three
remaining bases H2, H3 and H4 ask for uniform bounds on the binary exponent.
Their maximum gives one bound for every one of the six original bases.
The structural H1 is separately proved from the physical component equations.
-/

/- Structural H1 of the least odd repeated prime reduction. The source uses the Graham predecessor bounds and smooth leaf sums from the registered C7/C11/C16 reductions. The lower-prime descent and collision argument are due to @Pixelstorm44, PR #41991. -/

namespace OMA.OddMinimumCompletion
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C9
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C16
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.Erdos1052C17

/- Dyadic leaf products at the minimum 8191 and the exceptionally small seed 13313. -/

private def raw (u : ℕ) : ℚ :=
  if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)

private theorem raw_nonneg {u : ℕ} (h : 3 ≤ u) : 0 ≤ raw u := by
  have hu : (3 : ℚ) ≤ u := by exact_mod_cast h
  unfold raw; split_ifs <;> exact div_nonneg (by norm_num) (by linarith)

private theorem prod_small_card {N : Finset ℕ} {c k : ℕ} (hc : 2 ≤ c)
    (lo : ∀ z ∈ N, c ≤ z) (hk : N.card ≤ k) :
    (∏ z ∈ N, ((z : ℚ) / (z - 1))) ≤ ((c : ℚ) / (c - 1)) ^ k := by
  have hcq : (2 : ℚ) ≤ c := by exact_mod_cast hc
  calc _ ≤ ∏ _z ∈ N, ((c : ℚ) / (c - 1)) := prod_le_prod
          (fun z hz => by have : (c : ℚ) ≤ z := (by exact_mod_cast lo z hz); exact div_nonneg (by linarith) (by linarith))
          (fun z hz => by have : (c : ℚ) ≤ z := (by exact_mod_cast lo z hz); rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith)
       _ = ((c : ℚ) / (c - 1)) ^ N.card := prod_const _
       _ ≤ _ := pow_le_pow_right₀ (by rw [le_div_iff₀ (by linarith)]; linarith) hk

private theorem prod_large_card {N : Finset ℕ} {c k : ℕ} {t : ℚ} (hc : 2 ≤ c)
    (pr : ∀ z ∈ N, z.Prime ∧ c ≤ z) (geom : ∀ z ∈ N, N.card + 3 ≤ z)
    (adm : (∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ)))) ≤ 2101 / 2097)
    (hk : k ≤ N.card) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hct : (c : ℚ) ≤ t * ((k + 3 : ℕ) : ℚ) * ((c : ℚ) - 1)) :
    (∏ z ∈ N, ((z : ℚ) / (z - 1))) ≤ 1 + t * (2101 / 2097 - 1) := by
  have hcq : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have total : (∏ z ∈ N, (1 + ((k + 3 : ℕ) : ℚ) / (z : ℚ))) ≤ 2101 / 2097 := by
    refine (prod_le_prod (fun z _ => by positivity) (fun z hz => ?_)).trans adm
    have g : (N.card : ℚ) + 3 ≤ z := by exact_mod_cast geom z hz
    have cnt : (k : ℚ) ≤ N.card := by exact_mod_cast hk
    have zp : (0 : ℚ) < z := by exact_mod_cast (pr z hz).1.pos
    rw [le_div_iff₀ (by linarith)]; field_simp; push_cast
    nlinarith [mul_nonneg (sub_nonneg.mpr cnt) zp.le]
  have scaled := prod_one_add_mul_le N (fun z => ((k + 3 : ℕ) : ℚ) / (z : ℚ)) t ht0 ht1 (fun _ _ => by positivity)
  have pre : (∏ z ∈ N, ((z : ℚ) / (z - 1))) ≤ ∏ z ∈ N, (1 + t * (((k + 3 : ℕ) : ℚ) / (z : ℚ))) := by
    refine prod_le_prod
      (fun z hz => by have : (c : ℚ) ≤ z := (by exact_mod_cast (pr z hz).2); exact div_nonneg (by linarith) (by linarith))
      (fun z hz => ?_)
    have h : (c : ℚ) ≤ z := by exact_mod_cast (pr z hz).2
    have hz1 : 0 < (z : ℚ) - 1 := by linarith
    have hz0 : (0 : ℚ) < z := by linarith
    rw [div_le_iff₀ hz1]; field_simp
    have hdiff : 0 ≤ t * ((k + 3 : ℕ) : ℚ) - 1 := by
      have : 1 * ((c : ℚ) - 1) < (c : ℚ) := by linarith
      nlinarith
    nlinarith [mul_nonneg hdiff (sub_nonneg.mpr h)]
  have hmul := mul_le_mul_of_nonneg_left (sub_le_sub_right total 1) ht0
  linarith

private theorem smooth_low {N U : Finset ℕ} {c : ℕ} (pr : ∀ z ∈ N, z.Prime ∧ c ≤ z)
    (smooth : ∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r, r.Prime → r ∣ u → r ∈ N) {u : ℕ} (hu : u ∈ U) : c ≤ u := by
  obtain ⟨nz, one, fac⟩ := smooth u hu
  exact (pr _ (fac _ (Nat.minFac_prime one) (Nat.minFac_dvd u))).2.trans (Nat.minFac_le (Nat.pos_of_ne_zero nz))

private theorem weighted_mass_raw {N : Finset ℕ} {c k : ℕ} {t B D : ℚ} (hc : 10 ≤ c)
    (pr : ∀ z ∈ N, z.Prime ∧ c ≤ z) (geom : ∀ z ∈ N, N.card + 3 ≤ z)
    (adm : (∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ)))) ≤ 2101 / 2097)
    (hsm : ((c : ℚ) / (c - 1)) ^ k ≤ 1 + B)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hct : (c : ℚ) ≤ t * ((k + 4 : ℕ) : ℚ) * ((c : ℚ) - 1))
    (hlg : t * (2101 / 2097 - 1) ≤ B)
    (hBD : 4 / 3 * (3 * (c : ℚ) / (3 * (c : ℚ) - 4)) * B ≤ D)
    (U : Finset ℕ) (smooth : ∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r, r.Prime → r ∣ u → r ∈ N) :
    ∑ u ∈ U, raw u ≤ D := by
  have bound : (∏ z ∈ N, ((z : ℚ) / (z - 1))) ≤ 1 + B := by
    by_cases card : N.card ≤ k
    · exact (prod_small_card (by omega) (fun z hz => (pr z hz).2) card).trans hsm
    · exact (prod_large_card (by omega) pr geom adm (by omega : k + 1 ≤ N.card) ht0 ht1 hct).trans (by linarith)
  have each := sum_le_sum (s := U) (fun u hu => xw_le (c := c) (by omega) (smooth_low pr smooth hu))
  rw [← Finset.mul_sum] at each
  have one : 1 ∉ U := fun h => (smooth 1 h).2.1 rfl
  have recips := smooth_recip N (fun z hz => (pr z hz).1) (insert 1 U) (fun u hu => by
    rcases mem_insert.mp hu with rfl | hu
    · exact ⟨one_ne_zero, fun r rp h => (rp.not_dvd_one h).elim⟩
    · exact ⟨(smooth u hu).1, (smooth u hu).2.2⟩)
  rw [sum_insert one] at recips
  have sum : (∑ u ∈ U, 1 / (u : ℚ)) ≤ B := by
    norm_num only [Nat.cast_one, div_one] at recips; linarith
  have hcq : (10 : ℚ) ≤ c := by exact_mod_cast hc
  exact each.trans ((mul_le_mul_of_nonneg_left sum (mul_nonneg (by norm_num) (div_nonneg (by linarith) (by linarith)))).trans hBD)

/- The registered C11 Graham path inequality with the 8191 and 13313 prime-fiber
bounds. The outer coefficients, 8191 weight, path comparison and equation
are those of Erdos1052C11.masterU. The leaf argument follows Forest7927. -/

private theorem mersenne_refined (β : ℕ → ℚ) (L : Finset ℕ) (hLp : ∀ q ∈ L, q.Prime)
    (hLm : ∀ q ∈ L, ∃ k, q + 1 = 2 ^ k)
    (hLβ : ∀ q ∈ L, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127) (h8 : 1 ≤ β 8191) :
    ∏ q ∈ L, β q ≤ (β 3 * β 7 * β 31 * β 127) * (β 8191 * (1 + 4 / 196604)) := by
  have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => q < 8191) β
  have hsmall : ∏ q ∈ L.filter (fun q => q < 8191), β q ≤ β 3 * β 7 * β 31 * β 127 := by
    have hsub : L.filter (fun q => q < 8191) ⊆ ({3, 7, 31, 127} : Finset ℕ) := by
      intro q hq; obtain ⟨hqL, hlt⟩ := Finset.mem_filter.mp hq; obtain ⟨k, hk⟩ := hLm q hqL
      simpa only [Finset.mem_insert, Finset.mem_singleton] using mersenne_small (hLp q hqL) hk hlt
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun i hi => (hLβ i (Finset.mem_filter.mp hi).1).1.le) (fun i hi _ => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact h1.1
      · exact h1.2.1
      · exact h1.2.2.1
      · exact h1.2.2.2)
    have e : ∏ q ∈ ({3, 7, 31, 127} : Finset ℕ), β q = β 3 * β 7 * β 31 * β 127 := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_singleton]; ring
    rwa [e] at h
  have hmemT : ∀ q ∈ L.filter (fun q => ¬ q < 8191), q ∈ L ∧ 8191 ≤ q := fun q hq => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hq; exact ⟨h1, by omega⟩
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (L.filter (fun q => ¬ q < 8191)) (fun q => q < 131071) β
  have hmid : ∏ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => q < 131071), β q ≤ β 8191 := by
    have hsub : (L.filter (fun q => ¬ q < 8191)).filter (fun q => q < 131071) ⊆ {8191} := by
      intro q hq; obtain ⟨hqL2, hlt⟩ := Finset.mem_filter.mp hq; obtain ⟨hqL, hge⟩ := hmemT q hqL2
      obtain ⟨k, hk⟩ := hLm q hqL; have := mersenne_small7 (hLp q hqL) hk hlt
      rw [Finset.mem_singleton]; omega
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun i hi => (hLβ i (hmemT i (Finset.mem_filter.mp hi).1).1).1.le)
      (fun i hi _ => by rw [Finset.mem_singleton.mp hi]; exact h8)
    rwa [Finset.prod_singleton] at h
  have htail : ∏ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => ¬ q < 131071), β q ≤ 1 + 4 / 196604 := by
    have hmemT2 : ∀ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => ¬ q < 131071), q ∈ L ∧ 131071 ≤ q := fun q hq => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hq; exact ⟨(hmemT q h1).1, by omega⟩
    have hle := Finset.prod_le_prod (fun q hq => (hLβ q (hmemT2 q hq).1).1.le) (fun q hq => (hLβ q (hmemT2 q hq).1).2)
    have htb := fiber3 (u := 65536) (by decide) (by decide) _ (fun q hq => by
      obtain ⟨hqL, hge⟩ := hmemT2 q hq; obtain ⟨k, hk⟩ := hLm q hqL; have prime := hLp q hqL
      have h3 : ¬ 3 ∣ q + 1 := by rw [hk]; exact fun hd => (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd)
      have h3q : ¬ 3 ∣ q := fun d => (Nat.ne_of_lt ((by decide : 3 < 131071).trans_le hge)) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp d)
      have k17 : 17 ≤ k := by
        by_contra! bad; have small := Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ 16 by omega)
        norm_num at small; omega
      refine ⟨by omega, k - 16, by omega, ?_⟩
      calc q + 1 = 2 ^ (k - 16 + 16) := by rwa [Nat.sub_add_cancel (by omega : 16 ≤ k)]
           _ = 2 ^ (k - 16) * 65536 := by rw [pow_add]; norm_num)
    exact hle.trans (htb.trans (by norm_num))
  have hnnA : (0 : ℚ) ≤ ∏ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => q < 131071), β q :=
    Finset.prod_nonneg fun q hq => (hLβ q (hmemT q (Finset.mem_filter.mp hq).1).1).1.le
  have hnnB : (0 : ℚ) ≤ ∏ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => ¬ q < 131071), β q :=
    Finset.prod_nonneg fun q hq => (hLβ q (hmemT q (Finset.mem_filter.mp hq).1).1).1.le
  have hM : (0 : ℚ) ≤ β 3 * β 7 * β 31 * β 127 := by
    obtain ⟨a, b, c, d⟩ := h1; positivity
  rw [← hsplit, ← hsplit2]
  exact mul_le_mul hsmall (mul_le_mul hmid htail hnnB (by linarith)) (mul_nonneg hnnA hnnB) hM

private theorem nleaf_gen (w : ℕ → ℚ) (hw0 : ∀ u, 3 ≤ u → 0 ≤ w u)
    (hfiber : ∀ {u}, 3 ≤ u → u % 3 ≠ 0 → ∀ Q : Finset ℕ,
      (∀ q ∈ Q, q.Prime ∧ (q + 1) % 3 = 2 ∧ ∃ k, 1 ≤ k ∧ q + 1 = 2 ^ k * u) →
      ∏ q ∈ Q, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 1 + w u)
    {N : Finset ℕ} (hN : ∀ z ∈ N, z.Prime ∧ 2100 ≤ z) (D : ℚ) (hD1 : D < 1)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) → ∑ u ∈ U, w u ≤ D)
    (L : Finset ℕ) (hprime : ∀ q ∈ L, q.Prime)
    (hL : ∀ q ∈ L, 2 ∣ q + 1 ∧ (q + 1) % 3 = 2 ∧ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) :
    ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 1 / (1 - D) := by
  have hu : ∀ q ∈ L, (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 0 ∧
      ¬ 2 ∣ (q + 1) / 2 ^ (q + 1).factorization 2 ∧ 1 ≤ (q + 1).factorization 2 ∧
      q + 1 = 2 ^ (q + 1).factorization 2 * ((q + 1) / 2 ^ (q + 1).factorization 2) := fun q hq => by
    obtain ⟨h2, _, _, _⟩ := hL q hq; have hN0 : q + 1 ≠ 0 := by omega
    exact ⟨(Nat.ordCompl_pos 2 hN0).ne', Nat.not_dvd_ordCompl Nat.prime_two hN0,
      Nat.prime_two.factorization_pos_of_dvd hN0 h2, (Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2).symm⟩
  rw [← Finset.prod_fiberwise_of_maps_to (g := fun q => (q + 1) / 2 ^ (q + 1).factorization 2)
    (t := L.image (fun q => (q + 1) / 2 ^ (q + 1).factorization 2)) (fun x hx => Finset.mem_image_of_mem _ hx)]
  obtain ⟨U, hU⟩ : ∃ U : Finset ℕ, U = L.image (fun q => (q + 1) / 2 ^ (q + 1).factorization 2) := ⟨_, rfl⟩
  rw [← hU]
  have h3 : ∀ u ∈ U, 3 ≤ u ∧ u % 3 ≠ 0 ∧ (u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) := fun u hu' => by
    rw [hU] at hu'; obtain ⟨q, hq, hqu⟩ := Finset.mem_image.mp hu'
    obtain ⟨h0, hodd, hk, he⟩ := hu q hq; obtain ⟨h2, _, hne1, hc⟩ := hL q hq
    have hdvd : u ∣ q + 1 := hqu ▸ Nat.ordCompl_dvd (q + 1) 2
    rw [hqu] at h0 hodd hne1
    have hr : ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N := fun r hr hrd => hc r hr (fun h2' => hodd (h2' ▸ hrd)) (hrd.trans hdvd)
    refine ⟨by omega, fun h30 => ?_, h0, hne1, hr⟩
    have := (hN 3 (hr 3 (by norm_num) (Nat.dvd_of_mod_eq_zero h30))).2; omega
  have hx0 : ∀ u ∈ U, (0 : ℚ) ≤ w u := fun u hu' => hw0 u (h3 u hu').1
  refine (Finset.prod_le_prod (g := fun u : ℕ => 1 + w u)
    (fun u _ => Finset.prod_nonneg fun x hx => by
      have : (1 : ℚ) ≤ x := by exact_mod_cast (hprime x (Finset.mem_filter.mp hx).1).one_le
      exact div_nonneg (by linarith) (by linarith))
    (fun u hu' => hfiber (h3 u hu').1 (h3 u hu').2.1 _ (fun q hq => by
      obtain ⟨hqL, hqu⟩ := Finset.mem_filter.mp hq; obtain ⟨_, _, hk, he⟩ := hu q hqL
      exact ⟨hprime q hqL, (hL q hqL).2.1, _, hk, by rw [← hqu]; exact he⟩))).trans ?_
  have hσ := hD U (fun u hu' => (h3 u hu').2.2)
  have hL1 := one_sub_sum_mul_prod_le U w hx0
  have hP0 : (0 : ℚ) ≤ ∏ u ∈ U, (1 + w u) := Finset.prod_nonneg fun u hu' => by linarith [hx0 u hu']
  rw [le_div_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right (show (1 : ℚ) - D ≤ 1 - ∑ u ∈ U, w u by linarith) hP0]

private theorem master_gen (w : ℕ → ℚ) (hw0 : ∀ u, 3 ≤ u → 0 ≤ w u)
    (hfiber : ∀ {u}, 3 ≤ u → u % 3 ≠ 0 → ∀ Q : Finset ℕ,
      (∀ q ∈ Q, q.Prime ∧ (q + 1) % 3 = 2 ∧ ∃ k, 1 ≤ k ∧ q + 1 = 2 ^ k * u) →
      ∏ q ∈ Q, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 1 + w u)
    {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N) (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100))
    (hNb : ∀ z ∈ N, 2100 ≤ z) (D : ℚ) (hD1 : D < 1)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) → ∑ u ∈ U, w u ≤ D)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (β : ℕ → ℚ)
    (hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127) (h8 : 1 ≤ β 8191)
    (hfin : 1048577 / 1048576 * (β 3 * β 7 * β 31 * β 127) * (β 8191 * (1 + 4 / 196604)) *
      ((1 + 1 / (2097 * 2100)) * (1 / (1 - D))) < 2) : False := by
  obtain ⟨S1, -, S2, -, -, -, -, -⟩ := facts hP hK E
  obtain ⟨g, hg⟩ := exists_child N
  have hK0 : 0 < K := K_pos hN hK
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by have : (0 : ℚ) ≤ 1 / (p : ℚ) := (by positivity); linarith [(hB p hp).1]
  have hg1 : ∀ p ∈ P, g p ∈ P → g p ≠ 1 := fun p _ h h1 => Nat.not_prime_one (h1 ▸ (hP _ h).1)
  have hgP : ∀ p ∈ P, g p ≠ 1 → g p ∈ P := fun p hp h =>
    S1 _ ((hg p).2.2.1 h).1 ((hg p).2.2.1 h).2.1 ((hg p).2.2.1 h).2.2 p hp (hg p).1
  have hpath := path_bound g β P.card P rfl hpos
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      have := two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1
      have := hc.1.two_le; omega)
    (fun p hp p' hp' h he => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      exact S2 _ hc.1 hc.2.1 hc.2.2 p hp p' hp' (hg p).1 (he ▸ (hg p').1))
    (fun p hp => (hB p hp).1)
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      by_cases hsp : β (g p) = (((g p : ℕ) : ℚ) + 1) / (((g p : ℕ) : ℚ) - 1)
      · rw [hsp]
        exact (mul_le_mul_of_nonneg_left (hB p hp).2 (by positivity)).trans
          (B_step hc.1.two_le (two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1))
      · exact h4 p hp (g p) h (hg p).1 (hg p).2.2.2 hsp)
  -- a path starts at a prime q such that every odd prime factor of q + 1 lies in N
  have hleaf : ∀ q ∈ P.filter (fun q => g q ∉ P), ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N := fun q hq => by
    obtain ⟨hqP, hgq⟩ := Finset.mem_filter.mp hq
    by_cases h : g q = 1
    · exact (hg q).2.1 h
    · exact absurd (hgP q hqP h) hgq
  have hLP : ∀ q ∈ P.filter (fun q => g q ∉ P), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hsplit := Finset.prod_filter_mul_prod_filter_not (P.filter (fun q => g q ∉ P))
    (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1) β
  have hzleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
      (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤ 1 / (1 - D) := by
    refine (Finset.prod_le_prod (fun q hq => (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le)
      (fun q hq => (hB q (hLP q (Finset.mem_filter.mp hq).1)).2)).trans ?_
    refine nleaf_gen w hw0 hfiber (fun z hz => ⟨(hN z hz).1, hNb z hz⟩) D hD1 hD _
      (fun q hq => (hP q (hLP _ (Finset.mem_filter.mp hq).1)).1) (fun q hq => ?_)
    obtain ⟨hqL, hne⟩ := Finset.mem_filter.mp hq; have hqP := hP q (hLP q hqL)
    have h2 : 2 ∣ q + 1 := by
      rcases hqP.1.eq_two_or_odd with h | h
      · exact absurd h hqP.2
      · omega
    have hn3 : ¬ 3 ∣ q + 1 := fun h3 => by have := hNb 3 (hleaf q hqL 3 (by norm_num) (by norm_num) h3); omega
    have hq3 : ¬ 3 ∣ q := fun h3 => by
      have hq3' : q = 3 := ((Nat.prime_dvd_prime_iff_eq (by norm_num) hqP.1).mp h3).symm
      apply hne; subst hq3'
      have hd : (3 + 1) / 2 ^ (3 + 1).factorization 2 ∣ 4 := Nat.ordCompl_dvd 4 2
      have hodd : ¬ 2 ∣ (3 + 1) / 2 ^ (3 + 1).factorization 2 := Nat.not_dvd_ordCompl Nat.prime_two (by norm_num)
      have hle := Nat.le_of_dvd (by norm_num) hd
      generalize (3 + 1) / 2 ^ (3 + 1).factorization 2 = d at hd hodd hle
      interval_cases d <;> omega
    exact ⟨h2, by omega, hne, hleaf q hqL⟩
  have hmleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
      (fun q => ¬ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      (β 3 * β 7 * β 31 * β 127) * (β 8191 * (1 + 4 / 196604)) := by
    refine mersenne_refined β _ (fun q hq => (hP q (hLP q (Finset.mem_filter.mp hq).1)).1) (fun q hq => ?_)
      (fun q hq => ⟨hβpos q (hLP q (Finset.mem_filter.mp hq).1), (hB q (hLP q (Finset.mem_filter.mp hq).1)).2⟩) h1 h8
    obtain ⟨hqL, hzd⟩ := Finset.mem_filter.mp hq
    have hmul := Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
    rw [not_not.mp hzd, mul_one] at hmul; exact ⟨(q + 1).factorization 2, hmul.symm⟩
  have hprodL : ∏ q ∈ P.filter (fun q => g q ∉ P), β q ≤
      (1 / (1 - D)) * ((β 3 * β 7 * β 31 * β 127) * (β 8191 * (1 + 4 / 196604))) := by
    rw [← hsplit]
    exact mul_le_mul hzleaves hmleaves (Finset.prod_nonneg fun q hq => (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le)
      (div_nonneg zero_le_one (by linarith))
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hEq : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
    have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => (by exact_mod_cast hpos p hp)
    have hcast : ((2 : ℚ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℚ) := by
      have h := congrArg (Nat.cast : ℕ → ℚ) E; push_cast at h; exact h
    have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
      rw [← Finset.prod_div_distrib]
      exact Finset.prod_congr rfl fun p hp => by have : (0 : ℚ) < p := (by exact_mod_cast hpos p hp); field_simp
    have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
    rw [e]; field_simp; rw [pow_succ] at hcast; linarith
  have hT : 1 + 1 / (2 : ℚ) ^ m ≤ 1048577 / 1048576 := by
    have : 1 / (2 : ℚ) ^ m ≤ 1 / (2 : ℚ) ^ 20 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hm)
    norm_num at this ⊢; linarith
  have hA := mul_le_mul hT hKr (div_nonneg (Nat.cast_nonneg _) hKq.le) (by norm_num)
  have hC := mul_le_mul hA (hpath.trans hprodL) (Finset.prod_nonneg fun p _ => by positivity) (by norm_num)
  rw [hEq] at hC
  have e2 : 1048577 / 1048576 * (1 + 1 / (2097 * 2100)) *
      ((1 / (1 - D)) * ((β 3 * β 7 * β 31 * β 127) * (β 8191 * (1 + 4 / 196604)))) =
      1048577 / 1048576 * (β 3 * β 7 * β 31 * β 127) * (β 8191 * (1 + 4 / 196604)) *
      ((1 + 1 / (2097 * 2100)) * (1 / (1 - D))) := by ring
  rw [e2] at hC; linarith

/- Graham weights in the presence of a repeated factor 8191. -/

private def mkBeta (v19 v991 v7927 v8191 : ℚ) (p : ℕ) : ℚ :=
  match p with
  | 3 => 4 / 3 * (6 / 5 * v19)
  | 5 => 6 / 5 * v19
  | 19 => v19
  | 7 => 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228222)))
  | 223 => 224 / 223 * (1784 / 1783 * (228224 / 228222))
  | 1783 => 1784 / 1783 * (228224 / 228222)
  | 31 => 32 / 31 * v991
  | 991 => v991
  | 7927 => v7927
  | 8191 => v8191
  | 16381 => 16382 / 16381 * (1048384 / 1048382)
  | 127 => 1
  | _ => ((p : ℚ) + 1) / ((p : ℚ) - 1)

private theorem mkBeta_default {v19 v991 v7927 v8191 : ℚ} {c : ℕ}
    (h : c ≠ 3 ∧ c ≠ 5 ∧ c ≠ 19 ∧ c ≠ 7 ∧ c ≠ 223 ∧ c ≠ 1783 ∧ c ≠ 31 ∧ c ≠ 991 ∧ c ≠ 7927 ∧ c ≠ 8191 ∧ c ≠ 16381 ∧ c ≠ 127) :
    mkBeta v19 v991 v7927 v8191 c = ((c : ℚ) + 1) / ((c : ℚ) - 1) := by
  obtain ⟨e3, e5, e19, e7, e223, e1783, e31, e991, e7927, e8191, e16381, e127⟩ := h
  unfold mkBeta; split <;> first | rfl | omega

private theorem mkBeta_default_ge {v19 v991 v7927 v8191 : ℚ} {c : ℕ} (h : 16382 ≤ c) :
    mkBeta v19 v991 v7927 v8191 c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
  mkBeta_default ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem exclude_with_beta (w : ℕ → ℚ) (hw0 : ∀ u, 3 ≤ u → 0 ≤ w u)
    (hfiber : ∀ {u}, 3 ≤ u → u % 3 ≠ 0 → ∀ Q : Finset ℕ,
      (∀ q ∈ Q, q.Prime ∧ (q + 1) % 3 = 2 ∧ ∃ k, 1 ≤ k ∧ q + 1 = 2 ^ k * u) →
      ∏ q ∈ Q, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 1 + w u)
    {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N) (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100))
    (hNb : ∀ z ∈ N, 2100 ≤ z) (D : ℚ) (hD1 : D < 1)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) → ∑ u ∈ U, w u ≤ D)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223) (T31 : ∀ p ∈ P, 31 ∣ p + 1 → p = 991)
    (T223 : ∀ p ∈ P, 223 ∣ p + 1 → p = 1783) (h127 : 127 ∉ P)
    (v19 v991 v7927 v8191 : ℚ)
    (hv19 : 20 / 19 ≤ v19 ∧ v19 ≤ 20 / 18)
    (hv991 : 992 / 991 ≤ v991 ∧ v991 ≤ 992 / 990)
    (hv7927 : 7928 / 7927 ≤ v7927 ∧ v7927 ≤ 7928 / 7926)
    (hv8191_1 : 1 ≤ v8191)
    (hv8191 : 8191 ∈ P → 8192 / 8191 ≤ v8191 ∧ v8191 ≤ 8192 / 8190)
    (hs19 : ∀ p ∈ P, 19 ∣ p + 1 → (∀ c', c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → 19 ≤ c') →
      (20 / 19 : ℚ) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ v19)
    (hs991 : ∀ p ∈ P, 991 ∣ p + 1 → (∀ c', c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → 991 ≤ c') →
      (992 / 991 : ℚ) * mkBeta v19 v991 v7927 v8191 p ≤ v991)
    (hs7927 : v7927 ≠ 7928 / 7926 → ∀ p ∈ P, 7927 ∣ p + 1 →
      (∀ c', c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → 7927 ≤ c') →
      (7928 / 7927 : ℚ) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ v7927)
    (hs8191 : ∀ p ∈ P, 8191 ∈ P → 8191 ∣ p + 1 →
      (∀ c', c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → 8191 ≤ c') →
      (8192 / 8191 : ℚ) * mkBeta v19 v991 v7927 v8191 p ≤ v8191)
    (hfin : 1048577 / 1048576 * ((4 / 3 * (6 / 5 * v19)) * (8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228222)))) * (32 / 31 * v991) * 1) *
      (v8191 * (1 + 4 / 196604)) * ((1 + 1 / (2097 * 2100)) * (1 / (1 - D))) < 2) : False := by
  obtain ⟨_, _, _, _, _, S4b, _, _⟩ := facts hP hK E
  let β := mkBeta v19 v991 v7927 v8191
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases h : p = 3 ∨ p = 5 ∨ p = 19 ∨ p = 7 ∨ p = 223 ∨ p = 1783 ∨ p = 31 ∨ p = 991 ∨ p = 7927 ∨ p = 8191 ∨ p = 16381 ∨ p = 127
    · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · dsimp [β, mkBeta]; norm_num; constructor <;> linarith
      · dsimp [β, mkBeta]; norm_num; constructor <;> linarith
      · dsimp [β, mkBeta]; norm_num; constructor <;> linarith
      · dsimp [β, mkBeta]; norm_num
      · dsimp [β, mkBeta]; norm_num
      · dsimp [β, mkBeta]; norm_num
      · dsimp [β, mkBeta]; norm_num; constructor <;> linarith
      · dsimp [β, mkBeta]; norm_num; constructor <;> linarith
      · dsimp [β, mkBeta]; norm_num; constructor <;> linarith
      · dsimp [β, mkBeta]; have := hv8191 hp; norm_num; constructor <;> linarith
      · dsimp [β, mkBeta]; norm_num
      · exact absurd hp h127
    · push Not at h; dsimp [β]; rw [mkBeta_default h]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  -- every odd prime factor of p + 1 that is not in N is at least c, and the ones in N are ≥ 2100
  have hmin2100 : ∀ p ∈ P, ∀ c : ℕ, 2100 ≤ c →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r := fun _ _ c hc hmin r hr hr2 hrd =>
    if hrN : r ∈ N then hNb r hrN else le_trans hc (hmin r hr hr2 hrN hrd)
  refine master_gen w hw0 hfiber hP hN hK hKr hNb D hD1 hD E hm β hB ?_ ?_ hv8191_1 hfin
  · intro p hp c hc hd hmin hne
    by_cases h : c = 3 ∨ c = 5 ∨ c = 19 ∨ c = 7 ∨ c = 223 ∨ c = 1783 ∨ c = 31 ∨ c = 991 ∨ c = 7927 ∨ c = 8191 ∨ c = 16381 ∨ c = 127
    · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · obtain rfl := T3 p hp hd; dsimp [β, mkBeta]; norm_num
      · obtain rfl := T5 p hp hd; dsimp [β, mkBeta]; norm_num
      · dsimp [β, mkBeta]
        refine (mul_le_mul_of_nonneg_left (hB p hp).2 (by norm_num)).trans ?_
        have h19 := hs19 p hp hd hmin; norm_num at h19 ⊢; exact h19
      · obtain rfl := T7 p hp hd; dsimp [β, mkBeta]; norm_num
      · obtain rfl := T223 p hp hd; dsimp [β, mkBeta]; norm_num
      · have hge : 228223 ≤ p := T1783w (hP p hp).1 hd
          (S4b 1783 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
          (fun r hr hr2 hrd => if hrN : r ∈ N then by have := hNb r hrN; omega else hmin r hr hr2 hrN hrd)
        dsimp [β, mkBeta]; exact step_ge (t := 228223) (by norm_num) hge (hB p hp).2 (by norm_num)
      · obtain rfl := T31 p hp hd; dsimp [β, mkBeta]; norm_num
      · change (1 + 1 / (991 : ℚ)) * mkBeta v19 v991 v7927 v8191 p ≤ v991
        have h9 := hs991 p hp hd hmin; norm_num at h9 ⊢; exact h9
      · dsimp [β, mkBeta] at hne ⊢
        have hne' : v7927 ≠ 7928 / 7926 := fun e => hne (by rw [e]; norm_num)
        refine (mul_le_mul_of_nonneg_left (hB p hp).2 (by norm_num)).trans ?_
        have h7 := hs7927 hne' p hp hd hmin; norm_num at h7 ⊢; exact h7
      · change (1 + 1 / (8191 : ℚ)) * mkBeta v19 v991 v7927 v8191 p ≤ v8191
        have h8 := hs8191 p hp hc hd hmin; norm_num at h8 ⊢; exact h8
      · have hge : 1048383 ≤ p := T16381z (hP p hp).1 hd (hmin2100 p hp 16381 (by norm_num) hmin)
        dsimp [β, mkBeta]; exact step_ge (t := 1048383) (by norm_num) hge (hB p hp).2 (by norm_num)
      · exact absurd hc h127
    · push Not at h; exact absurd (mkBeta_default h) hne
  · dsimp [β, mkBeta]; norm_num; refine ⟨by linarith, by linarith⟩

private theorem step_le {a : ℚ} {t p : ℕ} {b x : ℚ} (ht : 2 ≤ t) (hge : t ≤ p)
    (hx : x ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1)) (ha : 0 ≤ a)
    (hb : a * (((t : ℚ) + 1) / ((t : ℚ) - 1)) ≤ b) : a * x ≤ b := by
  have htq : (2 : ℚ) ≤ t := by exact_mod_cast ht
  have hpq : (t : ℚ) ≤ p := by exact_mod_cast hge
  have hfrac : ((p : ℚ) + 1) / ((p : ℚ) - 1) ≤ ((t : ℚ) + 1) / ((t : ℚ) - 1) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
  exact (mul_le_mul_of_nonneg_left (hx.trans hfrac) ha).trans hb

private theorem step8191_std {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hNb : ∀ z ∈ N, 2100 ≤ z)
    {v19 v991 v7927 : ℚ} {p : ℕ} (hp : p ∈ P) (hd : 8191 ∣ p + 1)
    (hmin : ∀ c', c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → 8191 ≤ c') :
    (8192 / 8191 : ℚ) * mkBeta v19 v991 v7927 (8192 / 8191 * (16382 / 16381 * (1048384 / 1048382))) p ≤
      8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) := by
  have hm : ∀ r, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r := fun r hr hr2 hrd =>
    if hrN : r ∈ N then hNb r hrN else le_trans (by decide) (hmin r hr hr2 hrN hrd)
  rcases T8191z (hP p hp).1 hd hm with rfl | rfl | hge
  · dsimp [mkBeta]; norm_num
  · rw [mkBeta_default (by decide)]; norm_num
  · have hle : mkBeta v19 v991 v7927 (8192 / 8191 * (16382 / 16381 * (1048384 / 1048382))) p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
      rw [mkBeta_default_ge (by omega)]
    exact step_le (t := 524223) (by decide) hge hle (by norm_num) (by norm_num)

private theorem step7927_std {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N) (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hN7 : ∀ z ∈ N, 7927 ≤ z) (h7927N : 7927 ∉ N) {p : ℕ} (hp : p ∈ P) (hd : 7927 ∣ p + 1)
    (hmin : ∀ c', c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → 7927 ≤ c') :
    (7928 / 7927 : ℚ) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ 7928 / 7927 * (1014656 / 1014654) := by
  have S4b := (facts hP hK E).2.2.2.2.2.1
  have hge : 1014655 ≤ p := T7927w (hP p hp).1 hd (S4b 7927 (by norm_num) (by norm_num) h7927N p hp)
    (fun r hr hr2 hrd => if hrN : r ∈ N then hN7 r hrN else hmin r hr hr2 hrN hrd)
  exact step_le (t := 1014655) (by decide) hge le_rfl (by norm_num) (by norm_num)

/- Physical connection to the least-odd-repeated-prime child of PR 41991.
The two-component collision argument is the one used by @Pixelstorm44 in PR 41991. -/

private theorem collision {n z p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z ∈ n.primeFactors) (hp : p ∈ n.primeFactors) (hne : z ≠ p)
    (he : n.factorization p = 1) (hq : q.Prime) (hq2 : q ≠ 2)
    (hqs : ¬ q ^ 2 ∣ n) (hqp : q ∣ p + 1) : ¬ q ∣ z ^ n.factorization z + 1 := by
  intro hd
  have sub : ({z, p} : Finset ℕ) ⊆ n.primeFactors := by
    intro t ht; simp only [mem_insert, mem_singleton] at ht; rcases ht with rfl | rfl <;> assumption
  have hprod := prod_dvd_prod_of_subset ({z, p} : Finset ℕ) n.primeFactors (fun t : ℕ => 1 + t ^ n.factorization t) sub
  rw [prod_pair hne, he, pow_one, prod_eq_two_mul hn] at hprod
  have hdiv : q ^ 2 ∣ 2 * n := by
    rw [pow_two]
    exact (Nat.mul_dvd_mul (by simpa [Nat.add_comm] using hd : q ∣ 1 + z ^ n.factorization z)
      (by simpa [Nat.add_comm] using hqp : q ∣ 1 + p)).trans hprod
  exact hqs (((Nat.coprime_primes hq Nat.prime_two).mpr hq2).pow_left 2 |>.dvd_of_dvd_mul_left hdiv)

private theorem local_sieve {n z : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (zmem : z ∈ n.primeFactors) (zlo : 1899 ≤ z)
    (hbig : ∀ t ∈ S, 2622 ≤ t)
    (hs : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n) (h223 : 223 ∣ n) (h991 : 991 ∣ n) (h1783 : 1783 ∣ n) :
    ∀ q : ℕ, q.Prime → q ≠ 2 → q < 1899 → q ∣ z ^ n.factorization z + 1 →
      (q = 19 ∨ q = 991 ∨ q = 1783) ∧ ¬ q ^ 2 ∣ z ^ n.factorization z + 1 := by
  have nz := hn.2.ne'
  have small {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (hlt : q < 2622) : ¬ q ^ 2 ∣ n :=
    fun hd => Nat.not_le_of_gt hlt (hbig q ((hS q).mpr ⟨hq, h2, hd⟩))
  have clashes {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hlt : p < 1899) (hpdiv : p ∣ n)
      (hq : q.Prime) (hq2 : q ≠ 2) (hqlt : q < 2622) (hsuc : q ∣ p + 1) : ¬ q ∣ z ^ n.factorization z + 1 := by
    have he := hp.factorization_pos_of_dvd nz hpdiv
    have hne := small hp hp2 (hlt.trans (by decide : 1899 < 2622))
    rw [hp.pow_dvd_iff_le_factorization nz] at hne
    exact collision hn zmem (Nat.mem_primeFactors.mpr ⟨hp, hpdiv, nz⟩)
      (ne_of_gt (hlt.trans_le zlo)) (by clear * - he hne; omega) hq hq2 (small hq hq2 hqlt) hsuc
  have component : z ^ n.factorization z + 1 ∣ 2 * n := by
    rw [← prod_eq_two_mul hn, Nat.add_comm (z ^ n.factorization z) 1]
    exact dvd_prod_of_mem _ zmem
  intro q hq hq2 hlt hd
  have hcop : q.Coprime 2 := (Nat.coprime_primes hq Nat.prime_two).mpr hq2
  have hqn := hcop.dvd_of_dvd_mul_left (hd.trans component)
  refine ⟨?_, fun h => small hq hq2 (hlt.trans (by decide : 1899 < 2622)) ((hcop.pow_left 2).dvd_of_dvd_mul_left (h.trans component))⟩
  rcases hs q hq hqn hlt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · contradiction
  · exact (clashes (by norm_num) (by decide) (by decide) h5 hq hq2 (by decide) (by decide) hd).elim
  · exact (clashes (by norm_num) (by decide) (by decide) h19 hq hq2 (by decide) (by decide) hd).elim
  · exact (clashes (by norm_num) (by decide) (by decide) h223 hq hq2 (by decide) (by decide) hd).elim
  · simp
  · exact (clashes (by norm_num) (by decide) (by decide) h991 hq hq2 (by decide) (by decide) hd).elim
  · exact (clashes (by norm_num) (by decide) (by decide) h1783 hq hq2 (by decide) (by decide) hd).elim
  · simp
  · simp

private theorem odd_parts : ∀ t ∈ ({19, 991, 1783, 7927, 8191, 16381, 37657, 131071, 228223} : Finset ℕ).powerset,
    (∏ q ∈ t, q) ≤ 250100 → (∏ q ∈ t, q) ∈ ({1, 19, 991, 1783, 7927, 8191, 16381, 18829, 33877, 37657, 131071, 150613, 155629, 228223} : Finset ℕ) := by
  decide +kernel

private theorem next_primes : ∀ v ∈ ({1, 19, 991, 1783, 7927, 8191, 16381, 18829, 33877, 37657, 131071, 150613, 155629, 228223} : Finset ℕ), ∀ j ∈ Finset.range 18,
    let p := 2 ^ j * v - 1
    1899 ≤ p → p < 250100 → p ∈ ({7927, 8191, 16381, 37657, 131071, 228223} : Finset ℕ) ∨
      ∃ d ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 71, 83, 167, 181, 317} : Finset ℕ), 1 < d ∧ d < p ∧ d ∣ p := by
  decide +kernel

private theorem closed_step {p : ℕ} (hp : p.Prime) (hlo : 1899 ≤ p) (hhi : p < 250100)
    (hodd : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p + 1 → q ∈ ({19, 991, 1783, 7927, 8191, 16381, 37657, 131071, 228223} : Finset ℕ) ∧ ¬ q ^ 2 ∣ p + 1) :
    p ∈ ({7927, 8191, 16381, 37657, 131071, 228223} : Finset ℕ) := by
  obtain ⟨j, v, hv, hj⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero p)
  change p + 1 = 2 ^ j * v at hj
  have vdiv : v ∣ p + 1 := by rw [hj]; exact dvd_mul_left ..
  have sub : v.primeFactors ⊆ ({19, 991, 1783, 7927, 8191, 16381, 37657, 131071, 228223} : Finset ℕ) := fun q hq => by
    obtain ⟨qp, qd, _⟩ := Nat.mem_primeFactors.mp hq
    exact (hodd q qp (fun he => hv.not_two_dvd_nat (he ▸ qd)) (qd.trans vdiv)).1
  have sq : Squarefree v := Nat.squarefree_iff_prime_squarefree.mpr fun q qp qsq => by
    have qd := (dvd_mul_right q q).trans qsq
    exact (hodd q qp (fun he => hv.not_two_dvd_nat (he ▸ qd)) (qd.trans vdiv)).2 (by simpa [pow_two] using qsq.trans vdiv)
  have vin := odd_parts _ (mem_powerset.mpr sub)
  rw [Nat.prod_primeFactors_of_squarefree sq] at vin
  have jlt : j < 18 := by
    by_contra! h; have htwo := Nat.pow_le_pow_right (by decide : 0 < 2) h
    have hbound := Nat.le_of_dvd (Nat.succ_pos p) (by rw [hj]; exact dvd_mul_right .. : 2 ^ j ∣ p + 1)
    norm_num at htwo; omega
  have hh := next_primes v (vin ((Nat.le_of_dvd (Nat.succ_pos p) vdiv).trans hhi)) j (mem_range.mpr jlt)
  dsimp only at hh; rw [show 2 ^ j * v - 1 = p by omega] at hh
  rcases hh hlo hhi with hout | ⟨d, _, h1, h2, hd⟩
  · exact hout
  · rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega

private theorem descent {n z : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hbig : ∀ t ∈ S, 2622 ≤ t) (hmin : ∀ t ∈ S, z ≤ t) (hzb : z < 250100)
    (hs : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n) (h223 : 223 ∣ n) (h991 : 991 ∣ n) (h1783 : 1783 ∣ n) :
    ∀ p : ℕ, p.Prime → p ∣ n → 1899 ≤ p → p ≤ z → Odd (n.factorization p) →
      p ∈ ({7927, 8191, 16381, 37657, 131071, 228223} : Finset ℕ) := by
  have nz := hn.2.ne'
  intro p; induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp hpn hlo hpz he
    have pm := Nat.mem_primeFactors.mpr ⟨hp, hpn, nz⟩
    have ls := local_sieve hn hS pm hlo hbig hs h5 h19 h223 h991 h1783
    have suc : p + 1 ∣ p ^ n.factorization p + 1 := by simpa using he.nat_add_dvd_pow_add_pow p 1
    have comp : p ^ n.factorization p + 1 ∣ 2 * n := by
      rw [← prod_eq_two_mul hn, Nat.add_comm (p ^ n.factorization p) 1]; exact dvd_prod_of_mem _ pm
    apply closed_step hp hlo (hpz.trans_lt hzb)
    intro q hq h2 hd
    have cop : q.Coprime 2 := (Nat.coprime_primes hq Nat.prime_two).mpr h2
    have hqn := cop.dvd_of_dvd_mul_left ((hd.trans suc).trans comp)
    have po := Nat.odd_iff.mp (hp.odd_of_ne_two (ne_of_gt (lt_of_lt_of_le (by decide : 2 < 1899) hlo)))
    have qo := Nat.odd_iff.mp (hq.odd_of_ne_two h2)
    have qle := Nat.le_of_dvd (Nat.succ_pos p) hd
    have qne : q ≠ p := by
      rintro rfl; exact (Nat.not_le_of_gt hq.one_lt) (Nat.le_of_dvd (by decide : 0 < 1) ((Nat.dvd_add_right (dvd_refl q)).mp hd))
    have qlt : q < p := by clear * - qle po qo qne; omega
    have sq : ¬ q ^ 2 ∣ n := fun h => (Nat.not_le_of_gt (qlt.trans_le hpz)) (hmin q ((hS q).mpr ⟨hq, h2, h⟩))
    refine ⟨?_, fun hh => sq ((cop.pow_left 2).dvd_of_dvd_mul_left ((hh.trans suc).trans comp))⟩
    by_cases small : q < 1899
    · rcases (ls q hq h2 small (hd.trans suc)).1 with rfl | rfl | rfl <;> decide
    · have qe := hq.factorization_pos_of_dvd nz hqn
      rw [hq.pow_dvd_iff_le_factorization nz] at sq
      have mem := ih q qlt hq hqn (Nat.le_of_not_gt small) (qlt.le.trans hpz) ((show n.factorization q = 1 by clear * - qe sq; omega) ▸ odd_one)
      exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem mem))

private theorem donor_sieve {M B : ℕ} {A V D : Finset ℕ} {P_ex : ℕ → Prop}
    (hMB : M < 38 * B) (hM20 : M ≤ 2 ^ 20)
    (hopt : ∀ t ∈ A.powerset, 19 ∈ t → (∏ r ∈ t, r) ≤ M → (∏ r ∈ t, r) ∈ V)
    (hcomp : ∀ v ∈ V, ∀ k ∈ Finset.range 20, let p := 2 ^ k * v - 1; 1899 ≤ p → p < M →
      P_ex p ∨ ∃ t ∈ D, 1 < t ∧ t < p ∧ t ∣ p)
    {p : ℕ} (pp : p.Prime) (pl : 1899 ≤ p) (edge : 19 ∣ p + 1)
    (allowed : ∀ r : ℕ, r.Prime → r ≠ 2 → r < B → r ∣ p + 1 → r ∈ A ∧ ¬ r ^ 2 ∣ p + 1) :
    P_ex p ∨ M ≤ p := by
  by_cases short : p < M
  swap; · exact Or.inr (Nat.le_of_not_gt short)
  apply Or.inl
  obtain ⟨k, v, vo, ke⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero p)
  change p + 1 = 2 ^ k * v at ke
  have vdiv : v ∣ p + 1 := by rw [ke]; exact dvd_mul_left ..
  have both : 2 * 19 ∣ p + 1 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide)
    (by have := Nat.odd_iff.mp (pp.odd_of_ne_two (by omega)); omega) edge
  have rlow {r : ℕ} (rp : r.Prime) (r2 : r ≠ 2) (rd : r ∣ p + 1) : r < B := by
    by_cases ex : r = 19
    · omega
    have cp : r.Coprime (2 * 19) :=
      ((Nat.coprime_primes rp Nat.prime_two).mpr r2).mul_right ((Nat.coprime_primes rp (by decide : Nat.Prime 19)).mpr ex)
    have dv := Nat.le_of_dvd (Nat.succ_pos p) (cp.mul_dvd_of_dvd_of_dvd rd both)
    omega
  have valid (r : ℕ) (rp : r.Prime) (rd : r ∣ v) :=
    allowed r rp (fun e => vo.not_two_dvd_nat (e ▸ rd))
      (rlow rp (fun e => vo.not_two_dvd_nat (e ▸ rd)) (rd.trans vdiv)) (rd.trans vdiv)
  have sub : v.primeFactors ⊆ A := fun r hr => by obtain ⟨rp, rd, _⟩ := Nat.mem_primeFactors.mp hr; exact (valid r rp rd).1
  have square : Squarefree v := Nat.squarefree_iff_prime_squarefree.mpr fun r rp sq =>
    (valid r rp ((dvd_mul_right r r).trans sq)).2 (by simpa [pow_two] using sq.trans vdiv)
  have nineteen : 19 ∣ v := by
    rw [ke] at edge
    rcases (show Nat.Prime 19 by decide).dvd_mul.mp edge with pow | vd
    · exact ((by decide : ¬ 19 ∣ 2) ((show Nat.Prime 19 by decide).dvd_of_dvd_pow pow)).elim
    · exact vd
  have opts := hopt _ (mem_powerset.mpr sub)
    (Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 19), nineteen, (by obtain ⟨t, h⟩ := vo; omega)⟩)
  rw [Nat.prod_primeFactors_of_squarefree square] at opts
  have vk := opts ((Nat.le_of_dvd (Nat.succ_pos p) vdiv).trans short)
  have kl : k < 20 := by
    by_contra! big; have bound := Nat.pow_le_pow_right (by decide : 0 < 2) big
    have le := Nat.le_of_dvd (Nat.succ_pos p) (by rw [ke]; exact dvd_mul_right .. : 2 ^ k ∣ p + 1)
    omega
  have h := hcomp _ vk _ (mem_range.mpr kl)
  dsimp only at h; rw [show 2 ^ k * v - 1 = p by omega] at h
  rcases h pl short with good | ⟨t, _, one, lt, div⟩
  · exact good
  · rcases (Nat.dvd_prime pp).mp div with e | e <;> omega

private theorem consumed_by_odd {n z : ℕ} {S P : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (mem : ∀ p, p ∈ P ↔ p.Prime ∧ p ≠ 2 ∧ p ∣ n ∧ p ∉ S)
    (zm : z ∈ S) (lo : ∀ x ∈ S, 2100 ≤ x) (odd : Odd (n.factorization z))
    (q : ℕ) (qp : q.Prime) (q2 : q ≠ 2) (lt : q < 2100) (hit : q ∣ z + 1) :
    ∀ p ∈ P, ¬ q ∣ p + 1 := by
  intro p hp edge
  obtain ⟨pp, p2, pd, out⟩ := (mem p).mp hp
  have zmem : z ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨((hS z).mp zm).1, (dvd_pow_self z (by decide : 2 ≠ 0)).trans ((hS z).mp zm).2.2, hn.2.ne'⟩
  have pn : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨pp, pd, hn.2.ne'⟩
  have hp0 := pp.factorization_pos_of_dvd hn.2.ne' pd
  have hp1 := (pp.pow_dvd_iff_le_factorization hn.2.ne').not.mp (fun h => out ((hS p).mpr ⟨pp, p2, h⟩))
  have qs : ¬ q ^ 2 ∣ n := fun h => (Nat.not_le_of_gt lt) (lo q ((hS q).mpr ⟨qp, q2, h⟩))
  have root : z + 1 ∣ z ^ n.factorization z + 1 := by simpa using odd.nat_add_dvd_pow_add_pow z 1
  exact collision hn zmem pn (fun eq => out (eq ▸ zm)) (by clear * - hp0 hp1; omega) qp q2 qs edge (hit.trans root)

/- Case z = 37657 -/

private theorem case_37657 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (geom : ∀ z ∈ S, S.card + 3 ≤ z)
    (adm : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hm : 20 ≤ padicValNat 2 n) (h5 : 5 ∣ n) (h19 : 19 ∣ n) (h223 : 223 ∣ n) (h991 : 991 ∣ n) (h1783 : 1783 ∣ n)
    (small : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (zm : 37657 ∈ S) (lo : ∀ z ∈ S, 37657 ≤ z) (odd : Odd (n.factorization 37657)) : False := by
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat ((by decide : 1 ≤ 20).trans hm)
  have large (z : ℕ) (hz : z ∈ S) := And.intro ((hS z).mp hz).1 (lo z hz)
  have ad (z : ℕ) (hz : z ∈ S) : z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := ⟨(large z hz).1, (by decide : 128 ≤ 37657).trans (lo z hz), geom z hz⟩
  have low (z : ℕ) (hz : z ∈ S) : 2100 ≤ z := (by decide : 2100 ≤ 37657).trans (lo z hz)
  obtain ⟨K, K', P, pr, pK, _, ratio, E, mem⟩ := setup7 hn hS h2
  have upper := ratio.trans (kk_bound subset_rfl low (adm_hY ad adm))
  have ns (q : ℕ) (hq : q < 2100) : q ∉ S := fun h => (Nat.not_le_of_gt hq) (low q h)
  have uniq := (facts pr pK E).2.2.1
  have fixed (q t : ℕ) (qp : q.Prime) (tp : t.Prime) (q2 : q ≠ 2) (t2 : t ≠ 2) (ql : q < 2100) (tl : t < 2100) (tn : t ∣ n) (edge : q ∣ t + 1) :
      ∀ p ∈ P, q ∣ p + 1 → p = t := fun p hp h => uniq q qp q2 (ns q ql) p hp t ((mem t).mpr ⟨tp, t2, tn, ns t tl⟩) h edge
  have h127 : 127 ∉ P := fun h => by have hs := small 127 (pr 127 h).1 ((mem 127).mp h).2.2.1 (by decide); clear * - hs; omega
  have cons := consumed_by_odd hn hS mem zm low odd
  exact exclude_with_beta raw (fun _ => raw_nonneg) (fun hu h3 Q hQ => fiber3 hu h3 Q (fun q hq => (hQ q hq).2))
    pr ad pK upper low (1 / 3500) (by norm_num)
    (weighted_mass_raw (c := 37657) (k := 8) (t := 1 / 11) (B := 1 / 4700) (by decide) large geom adm (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    E hm
    (fixed 3 5 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) h5 (by decide))
    (fixed 5 19 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) h19 (by decide))
    (fixed 7 223 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) h223 (by decide))
    (fixed 31 991 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) h991 (by decide))
    (fixed 223 1783 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) h1783 (by decide))
    h127 (20 / 19) (992 / 991) (7928 / 7926) (8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun _ => by norm_num)
    (fun p hp hd _ => (cons 19 (by norm_num) (by decide) (by decide) (by decide) p hp hd).elim)
    (fun p hp hd _ => (cons 991 (by norm_num) (by decide) (by decide) (by decide) p hp hd).elim)
    (fun h => (h rfl).elim)
    (fun p hp _ hd hmin => step8191_std pr low hp hd hmin)
    (by norm_num)

/- Case z ≥ 131071 -/

private theorem case_high {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (geom : ∀ z ∈ S, S.card + 3 ≤ z)
    (adm : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hm : 20 ≤ padicValNat 2 n) (h5 : 5 ∣ n) (h19 : 19 ∣ n) (h223 : 223 ∣ n) (h991 : 991 ∣ n) (h1783 : 1783 ∣ n)
    (small : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (lo : ∀ p ∈ S, 131071 ≤ p) : False := by
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat ((by decide : 1 ≤ 20).trans hm)
  have large (z : ℕ) (hz : z ∈ S) := And.intro ((hS z).mp hz).1 (lo z hz)
  have ad (z : ℕ) (hz : z ∈ S) : z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := ⟨(large z hz).1, (by decide : 128 ≤ 131071).trans (lo z hz), geom z hz⟩
  have low (z : ℕ) (hz : z ∈ S) : 2100 ≤ z := (by decide : 2100 ≤ 131071).trans (lo z hz)
  obtain ⟨K, K', P, pr, pK, _, ratio, E, mem⟩ := setup7 hn hS h2
  have upper := ratio.trans (kk_bound subset_rfl low (adm_hY ad adm))
  have ns (q : ℕ) (hq : q < 2100) : q ∉ S := fun h => (Nat.not_le_of_gt hq) (low q h)
  have uniq := (facts pr pK E).2.2.1
  have fixed (q t : ℕ) (qp : q.Prime) (tp : t.Prime) (q2 : q ≠ 2) (t2 : t ≠ 2) (ql : q < 2100) (tl : t < 2100) (tn : t ∣ n) (edge : q ∣ t + 1) :
      ∀ p ∈ P, q ∣ p + 1 → p = t := fun p hp h => uniq q qp q2 (ns q ql) p hp t ((mem t).mpr ⟨tp, t2, tn, ns t tl⟩) h edge
  have t3 := fixed 3 5 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) h5 (by decide)
  have t5 := fixed 5 19 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) h19 (by decide)
  have t7 := fixed 7 223 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) h223 (by decide)
  have t31 := fixed 31 991 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) h991 (by decide)
  have t223 := fixed 223 1783 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) h1783 (by decide)
  have h127 : 127 ∉ P := fun h => by have hs := small 127 (pr 127 h).1 ((mem 127).mp h).2.2.1 (by decide); clear * - hs; omega
  have simple (p : ℕ) (hp : p ∈ P) : n.factorization p = 1 := by
    obtain ⟨pp, p2, pd, out⟩ := (mem p).mp hp
    have a := pp.factorization_pos_of_dvd hn.2.ne' pd
    have b := (pp.pow_dvd_iff_le_factorization hn.2.ne').not.mp (fun h => out ((hS p).mpr ⟨pp, p2, h⟩))
    clear * - a b; omega
  have down := descent (z := 131071) hn hS (fun x h => (by decide : 2622 ≤ 131071).trans (lo x h)) lo (by decide) small h5 h19 h223 h991 h1783
  let candidates : Finset ℕ := {2, 3, 5, 7, 19, 31, 223, 991, 1783, 7927, 8191, 16381, 37657}
  have roster (p : ℕ) (hp : p ∈ P) (below : p < 131071) : p ∈ candidates := by
    obtain ⟨pp, _, pd, _⟩ := (mem p).mp hp
    by_cases lt : p < 1899
    · rcases small p pp pd lt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · have opts := down p pp pd (Nat.le_of_not_gt lt) below.le (simple p hp ▸ odd_one)
      simp only [mem_insert, mem_singleton] at opts
      rcases opts with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | decide | (exfalso; clear * - below; omega)
  have part19 : ∀ p ∈ candidates, 19 ∣ p + 1 → p = 37657 := by decide +kernel
  have part991 : ∀ p ∈ candidates, 991 ∣ p + 1 → p = 7927 ∨ p = 37657 := by decide +kernel
  have hmass := weighted_mass_raw (c := 131071) (k := 15) (t := 1 / 18) (B := 1 / 8700) (D := 1 / 6500)
    (by decide) large geom adm (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases inc : 7927 ∈ P
  · have all991 : ∀ p ∈ P, 991 ∣ p + 1 → p = 7927 := fun p hp h =>
      uniq 991 (by norm_num) (by decide) (ns _ (by decide)) p hp 7927 inc h (by decide)
    exact exclude_with_beta raw (fun _ => raw_nonneg) (fun hu h3 Q hQ => fiber3 hu h3 Q (fun q hq => (hQ q hq).2))
      pr ad pK upper low (1 / 6500) (by norm_num) hmass E hm t3 t5 t7 t31 t223 h127
      (20 / 19 * (131072 / 131070)) (992 / 991 * (7928 / 7927 * (1014656 / 1014654)))
      (7928 / 7927 * (1014656 / 1014654)) (8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun _ => by norm_num)
      (fun p hp hd _ => by
        have hge : 131071 ≤ p := by
          by_contra! lowP; have eq := part19 p (roster p hp lowP) hd
          have other := all991 p hp (eq ▸ (by decide : 991 ∣ 37657 + 1))
          exact (by decide : (37657 : ℕ) ≠ 7927) (eq.symm.trans other)
        exact step_le (t := 131071) (by decide) hge le_rfl (by norm_num) (by norm_num))
      (fun p hp hd _ => by obtain rfl := all991 p hp hd; dsimp [mkBeta]; norm_num)
      (fun _ p hp hd hmin => step7927_std pr pK E (fun x hx => (by decide : 7927 ≤ 131071).trans (lo x hx))
        (fun h => (by decide : ¬ 131071 ≤ 7927) (lo 7927 h)) hp hd hmin)
      (fun p hp _ hd hmin => step8191_std pr low hp hd hmin)
      (by norm_num)
  · exact exclude_with_beta raw (fun _ => raw_nonneg) (fun hu h3 Q hQ => fiber3 hu h3 Q (fun q hq => (hQ q hq).2))
      pr ad pK upper low (1 / 6500) (by norm_num) hmass E hm t3 t5 t7 t31 t223 h127
      (20 / 19 * (37658 / 37656)) (992 / 991 * (37658 / 37656))
      (7928 / 7926) (8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun _ => by norm_num)
      (fun p hp hd _ => by
        have hge : 37657 ≤ p := by by_contra! lt; exact (Nat.ne_of_lt lt) (part19 p (roster p hp (lt.trans (by decide))) hd)
        exact step_le (t := 37657) (by decide) hge le_rfl (by norm_num) (by norm_num))
      (fun p hp hd _ => by
        have hge : 37657 ≤ p := by
          by_contra! lt; rcases part991 p (roster p hp (lt.trans (by decide))) hd with rfl | rfl
          · exact inc hp
          · exact Nat.lt_irrefl _ lt
        have hle : mkBeta (20 / 19 * (37658 / 37656)) (992 / 991 * (37658 / 37656)) (7928 / 7926)
            (8192 / 8191 * (16382 / 16381 * (1048384 / 1048382))) p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
          rw [mkBeta_default_ge (by clear * - hge; omega)]
        exact step_le (t := 37657) (by decide) hge hle (by norm_num) (by norm_num))
      (fun h => (h rfl).elim)
      (fun p hp _ hd hmin => step8191_std pr low hp hd hmin)
      (by norm_num)

/- The least repeated odd prime 7927 cannot have odd valuation in the physical
hypotheses of H2. This specializes the Graham forest of the registered C7/C11/C16
modules and uses the component collision from @Pixelstorm44 in PR 41991. -/

private def w7927 (u : ℕ) : ℚ := if u = 7927 then 1 / 300000 else raw u

private theorem fiber7927 {u : ℕ} (hu : 3 ≤ u) (h3 : u % 3 ≠ 0) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, q.Prime ∧ (q + 1) % 3 = 2 ∧ ∃ k, 1 ≤ k ∧ q + 1 = 2 ^ k * u) :
    ∏ q ∈ Q, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 1 + w7927 u := by
  by_cases special : u = 7927
  · subst u
    have comp : ∀ k ∈ Finset.range 7, 1 ≤ k → ∃ d ∈ ({3, 5, 29, 83} : Finset ℕ), 1 < d ∧ d < 2 ^ k * 7927 - 1 ∧ d ∣ 2 ^ k * 7927 - 1 := by
      decide +kernel
    have tail := fiber3 (u := 64 * 7927) (by decide) (by decide) Q (fun q hq => by
      obtain ⟨prime, res, k, hk, e⟩ := hQ q hq
      have hk7 : 7 ≤ k := by
        by_contra! lt; obtain ⟨d, _, one, hlt, hit⟩ := comp k (mem_range.mpr lt) hk
        rcases (Nat.dvd_prime ((show q = 2 ^ k * 7927 - 1 by omega) ▸ prime)).mp hit with h | h <;> omega
      refine ⟨res, k - 6, by omega, ?_⟩
      calc q + 1 = 2 ^ (k - 6 + 6) * 7927 := by rwa [show k - 6 + 6 = k by omega]
           _ = 2 ^ (k - 6) * (64 * 7927) := by rw [pow_add]; ring)
    exact tail.trans (by norm_num [w7927])
  · simpa [w7927, raw, special] using fiber3 hu h3 Q (fun q hq => (hQ q hq).2)

private theorem mass7927 {N : Finset ℕ} (member : 7927 ∈ N) (pr : ∀ z ∈ N, z.Prime ∧ 7927 ≤ z)
    (geom : ∀ z ∈ N, N.card + 3 ≤ z) (adm : (∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ)))) ≤ 2101 / 2097)
    (U : Finset ℕ) (smooth : ∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r, r.Prime → r ∣ u → r ∈ N) :
    ∑ u ∈ U, w7927 u ≤ 1 / 3800 := by
  let T := U.erase 7927
  have only (u : ℕ) (hu : u ∈ T) : u ≠ 7927 ∧ u ∈ U := mem_erase.mp hu
  have one : 1 ∉ T := fun h => (smooth 1 (only 1 h).2).2.1 rfl
  have absent : 7927 ∉ T := notMem_erase _ _
  have recips := smooth_recip N (fun z hz => (pr z hz).1) (insert 1 (insert 7927 T)) (fun u hu => by
    rcases mem_insert.mp hu with rfl | rest
    · exact ⟨one_ne_zero, fun _ rp h => (rp.not_dvd_one h).elim⟩
    rcases mem_insert.mp rest with rfl | h
    · exact ⟨by decide, fun r rp hits => ((Nat.prime_dvd_prime_iff_eq rp (pr 7927 member).1).mp hits) ▸ member⟩
    · exact ⟨(smooth u (only u h).2).1, (smooth u (only u h).2).2.2⟩)
  have cap : (∏ z ∈ N, ((z : ℚ) / (z - 1))) ≤ 1 + 1 / 3130 := by
    by_cases card : N.card ≤ 2
    · exact (prod_small_card (by decide) (fun z hz => (pr z hz).2) card).trans (by norm_num)
    · exact (prod_large_card (by decide) pr geom adm (by omega : 3 ≤ N.card) (t := 167 / 1000) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)
  rw [sum_insert (by simp [one]), sum_insert absent] at recips
  norm_num only [Nat.cast_one, div_one, Nat.cast_ofNat] at recips
  have each : (∑ u ∈ T, w7927 u) ≤ ∑ u ∈ T, 4 / 3 * (3 * (7927 : ℚ) / (3 * 7927 - 4)) * (1 / (u : ℚ)) :=
    sum_le_sum fun u hu => by
      rw [show w7927 u = raw u by simp [w7927, (only u hu).1]]
      unfold raw
      exact xw_le (c := 7927) (by decide) (smooth_low pr smooth (only u hu).2)
  rw [← mul_sum] at each
  have both : (∑ u ∈ U, w7927 u) ≤ 1 / 300000 + ∑ u ∈ T, w7927 u := by
    by_cases h : 7927 ∈ U
    · rw [← add_sum_erase U w7927 h]; simp [w7927, T]
    · simp [T, erase_eq_of_notMem h]
  have mass : (∑ u ∈ T, 1 / (u : ℚ)) ≤ 1 / 3130 - 1 / 7927 := by linarith
  linarith

private theorem donor19_floor {p : ℕ} (hp : p.Prime) (low : 1899 ≤ p) (hd : 19 ∣ p + 1)
    (hsq : ¬ 19 * 19 ∣ p + 1) (gap : ∀ r : ℕ, r.Prime → r ≠ 2 → r < 1783 → r ∣ p + 1 → r = 19) : 65000 ≤ p := by
  by_contra! top
  obtain ⟨e, m, odd, form⟩ := split_odd hp (by omega) (by decide) hd
  by_cases unit : m = 1
  · subst m; rw [mul_one] at form
    have e11 : e < 11 := by
      by_contra! large; have h := Nat.pow_le_pow_right (by decide : 0 < 2) large; change 2048 ≤ 2 ^ e at h; omega
    have tab : ∀ k ∈ Finset.range 11, 1899 ≤ 38 * 2 ^ k - 1 →
        ∃ d ∈ ({3, 11, 71, 167} : Finset ℕ), 1 < d ∧ d < 38 * 2 ^ k - 1 ∧ d ∣ 38 * 2 ^ k - 1 := by decide +kernel
    have hit := tab e (mem_range.mpr e11); rw [show 38 * 2 ^ e - 1 = p by omega] at hit
    obtain ⟨d, _, one, lt, div⟩ := hit low
    rcases (Nat.dvd_prime hp).mp div with h | h <;> omega
  · obtain ⟨r, k, rp, r2, rfl, hk⟩ := odd_prime_factor odd unit
    have div : r ∣ p + 1 := ⟨2 * 19 * 2 ^ e * k, by rw [form]; ring⟩
    have rle : r ≤ 2 ^ e * (r * k) := le_trans (Nat.le_mul_of_pos_right r hk) (Nat.le_mul_of_pos_left _ Nat.one_le_two_pow)
    have rsmall : r < 1783 := by generalize 2 ^ e * (r * k) = j at rle form; omega
    have eq := gap r rp r2 rsmall div; subst r
    exact hsq ⟨2 * 2 ^ e * k, by rw [form]; ring⟩

/- An odd exponent at the repeated minimum 7927 consumes the simple prime 991.
The statement uses the original unitary balance and only the indicated branch data. -/
private theorem case_7927 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (geom : ∀ z ∈ S, S.card + 3 ≤ z)
    (adm : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hm : 20 ≤ padicValNat 2 n) (h5 : 5 ∣ n) (h19 : 19 ∣ n) (h223 : 223 ∣ n) (h991 : 991 ∣ n) (h1783 : 1783 ∣ n)
    (small : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (zm : 7927 ∈ S) (lo : ∀ z ∈ S, 7927 ≤ z) (odd : Odd (n.factorization 7927)) : False := by
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat ((by decide : 1 ≤ 20).trans hm)
  have large (z : ℕ) (hz : z ∈ S) := And.intro ((hS z).mp hz).1 (lo z hz)
  have ad (z : ℕ) (hz : z ∈ S) : z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := ⟨(large z hz).1, (by decide : 128 ≤ 7927).trans (lo z hz), geom z hz⟩
  have low (z : ℕ) (hz : z ∈ S) : 2100 ≤ z := (by decide : 2100 ≤ 7927).trans (lo z hz)
  obtain ⟨K, K', P, pr, pK, _, ratio, E, mem⟩ := setup7 hn hS h2
  have upper := ratio.trans (kk_bound subset_rfl low (adm_hY ad adm))
  have ns (q : ℕ) (hq : q < 2100) : q ∉ S := fun h => (Nat.not_le_of_gt hq) (low q h)
  obtain ⟨closure, _, uniq, _, _, nosquare, _, _⟩ := facts pr pK E
  have fixed (q t : ℕ) (qp : q.Prime) (tp : t.Prime) (q2 : q ≠ 2) (t2 : t ≠ 2) (ql : q < 2100) (tl : t < 2100) (tn : t ∣ n) (edge : q ∣ t + 1) :
      ∀ p ∈ P, q ∣ p + 1 → p = t := fun p hp h => uniq q qp q2 (ns q ql) p hp t ((mem t).mpr ⟨tp, t2, tn, ns t tl⟩) h edge
  have t3 := fixed 3 5 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) h5 (by decide)
  have t5 := fixed 5 19 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) h19 (by decide)
  have t7 := fixed 7 223 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) h223 (by decide)
  have t31 := fixed 31 991 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) h991 (by decide)
  have t223 := fixed 223 1783 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) h1783 (by decide)
  have h127 : 127 ∉ P := fun h => by have hs := small 127 (pr 127 h).1 ((mem 127).mp h).2.2.1 (by decide); clear * - hs; omega
  have free991 := consumed_by_odd hn hS mem zm low odd 991 (by norm_num) (by decide) (by decide) (by decide)
  exact exclude_with_beta w7927 (fun u hu => by
      unfold w7927; split_ifs
      · norm_num
      · exact raw_nonneg hu)
    fiber7927 pr ad pK upper low (1 / 3800) (by norm_num) (mass7927 zm large geom adm)
    E hm t3 t5 t7 t31 t223 h127
    (20 / 19 * (65001 / 64999)) (992 / 991) (7928 / 7926) (8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun _ => by norm_num)
    (fun p hp hd _ => by
      have p1899 : 1899 ≤ p := by
        by_contra! lowP; rcases small p (pr _ hp).1 ((mem p).mp hp).2.2.1 lowP with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at hd
      have hge : 65000 ≤ p := donor19_floor (pr _ hp).1 p1899 hd (nosquare 19 (by decide) (by decide) (ns _ (by decide)) p hp) fun r rp r2 rsmall hit => by
        have rm := closure r rp r2 (ns r (rsmall.trans (by decide : 1783 < 2100))) p hp hit
        rcases small r rp ((mem r).mp rm).2.2.1 (rsmall.trans (by decide : 1783 < 1899)) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact (r2 rfl).elim
        · have eq := t3 p hp hit; clear * - p1899 eq; omega
        · have eq := t5 p hp hit; clear * - p1899 eq; omega
        · have eq := t7 p hp hit; clear * - p1899 eq; omega
        · rfl
        · have eq := t31 p hp hit; clear * - p1899 eq; omega
        · have eq := t223 p hp hit; clear * - p1899 eq; omega
        · exact (free991 p hp hit).elim
        · clear * - rsmall; omega
      exact step_le (t := 65000) (by decide) hge le_rfl (by norm_num) (by norm_num))
    (fun p hp hd _ => (free991 p hp hd).elim)
    (fun h => (h rfl).elim)
    (fun p hp _ hd hmin => step8191_std pr low hp hd hmin)
    (by norm_num)

/- Solves the entire 8191 minimum case using the unitary balance and prime-leaf bounds. The finite descent argument comes from @Pixelstorm44 in PR #41991. -/

private def w8191 (u : ℕ) : ℚ :=
  if u = 8191 then 1 / 7550 else if u = 13313 then 1 / 100000 else raw u

private theorem w8191_le_raw (u : ℕ) : w8191 u ≤ raw u := by
  unfold w8191; split_ifs with h1 h2
  · subst h1; norm_num [raw]
  · subst h2; norm_num [raw]
  · exact le_rfl

private theorem w8191_nonneg {u : ℕ} (h : 3 ≤ u) : 0 ≤ w8191 u := by
  unfold w8191; split_ifs
  · norm_num
  · norm_num
  · exact raw_nonneg h

private theorem tail4 {u : ℕ} (large : 3 ≤ 16 * u) (res : (16 * u) % 3 ≠ 0) (Q : Finset ℕ)
    (hq : ∀ q ∈ Q, (q + 1) % 3 = 2 ∧ ∃ k, 5 ≤ k ∧ q + 1 = 2 ^ k * u) :
    ∏ q ∈ Q, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 1 + raw (16 * u) := by
  apply fiber3 large res; intro q h; obtain ⟨h3, k, hk, e⟩ := hq q h
  refine ⟨h3, k - 4, by omega, ?_⟩
  calc q + 1 = 2 ^ (k - 4 + 4) * u := by rwa [show k - 4 + 4 = k by omega]
       _ = 2 ^ (k - 4) * (16 * u) := by rw [pow_add]; ring

private theorem fiber8191 {u : ℕ} (hu : 3 ≤ u) (h3 : u % 3 ≠ 0) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, q.Prime ∧ (q + 1) % 3 = 2 ∧ ∃ k, 1 ≤ k ∧ q + 1 = 2 ^ k * u) :
    ∏ q ∈ Q, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 1 + w8191 u := by
  by_cases first : u = 8191
  · subst u
    have comp : ∀ k ∈ range 5, 1 ≤ k → k ≠ 1 → ∃ d ∈ ({3, 7} : Finset ℕ), 1 < d ∧ d < 2 ^ k * 8191 - 1 ∧ d ∣ 2 ^ k * 8191 - 1 := by
      decide +kernel
    have tail := tail4 (u := 8191) (by norm_num) (by norm_num) (Q.erase 16381) (fun q hm => by
      obtain ⟨off, mem⟩ := mem_erase.mp hm; obtain ⟨pr, res, k, hk, eq⟩ := hQ q mem
      refine ⟨res, k, ?_, eq⟩
      by_contra! short
      have ne : k ≠ 1 := by rintro rfl; omega
      obtain ⟨d, _, lo, hi, dv⟩ := comp k (mem_range.mpr short) hk ne
      rcases (Nat.dvd_prime ((show q = 2 ^ k * 8191 - 1 by omega) ▸ pr)).mp dv with h | h <;> omega)
    by_cases mem : 16381 ∈ Q
    · rw [← mul_prod_erase Q (fun q : ℕ => ((q : ℚ) + 1) / ((q : ℚ) - 1)) mem]
      exact (mul_le_mul_of_nonneg_left tail (by norm_num : 0 ≤ (((16381 : ℚ) + 1) / (16381 - 1)))).trans (by norm_num [w8191, raw])
    · rw [erase_eq_of_notMem mem] at tail; exact tail.trans (by norm_num [w8191, raw])
  by_cases small : u = 13313
  · subst u
    have comp : ∀ k ∈ range 5, 1 ≤ k → ∃ d ∈ ({3, 11, 53} : Finset ℕ), 1 < d ∧ d < 2 ^ k * 13313 - 1 ∧ d ∣ 2 ^ k * 13313 - 1 := by
      decide +kernel
    have tail := tail4 (u := 13313) (by decide) (by decide) Q (fun q hm => by
      obtain ⟨pr, res, k, hk, eq⟩ := hQ q hm; refine ⟨res, k, ?_, eq⟩
      by_contra! short; obtain ⟨d, _, lo, hi, dv⟩ := comp k (mem_range.mpr short) hk
      have prime : (2 ^ k * 13313 - 1).Prime := (show q = 2 ^ k * 13313 - 1 by clear * - eq; omega) ▸ pr
      rcases (Nat.dvd_prime prime).mp dv with h | h <;> (clear * - lo hi h; omega))
    exact tail.trans (by norm_num [w8191, raw])
  simpa [w8191, first, small, raw] using fiber3 hu h3 Q (fun q hq => (hQ q hq).2)

/- The three possible small binary witnesses above 8191 for a multiple of 128. -/

private def token (j : ℕ) : ℕ :=
  ([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,106,10,122,37,77,14,10,202,89,23,95,10,14,0,107,55,10,62,119,14,125,10,82,34,26,0,10,22,149,0,155,10,74,14,167,94,10,26,22,91,14,10,46,38,302,25,10,14,62,22,26,10,221,106,14,118,10,34,239,121,22,10,38,26,134,46,10,158,14,74,275,10,281,0][j]?).getD 0

private theorem table8191 : ∀ j : Fin 95, let w := 384 * (j : ℕ) + 257
    let c := token j
    8191 ≤ w → w < 36353 →
    w = 13313 ∨ w = 17921 ∨ w = 19457 ∨ (1 < c / 2 ∧ c / 2 < w ∧ c / 2 ∣ w) ∨ (c % 2 = 1 ∧ (2 ^ 128) ^ c % w = 1) := by
  decide +kernel

private theorem first_gap8191 {a w : ℕ} (wp : w.Prime) (lo : 8191 ≤ w)
    (three : w % 3 = 2) (dyad : 128 ∣ a) (seed : w ∣ 2 ^ a + 1) : w = 13313 ∨ 17921 ≤ w := by
  by_cases far : 36353 ≤ w
  · exact Or.inr (by omega)
  have h128 := mod128 wp (by omega) (dvd_trans (by decide : 64 ∣ 128) dyad) seed
  have row := table8191 ⟨w / 384, by omega⟩
  dsimp only at row; simp only [show 384 * (w / 384) + 257 = w by omega] at row
  rcases row lo (by omega) with h | h | h | ⟨gt, lt, fac⟩ | ⟨odd, period⟩
  · exact Or.inl h
  · exact Or.inr (by omega)
  · exact Or.inr (by omega)
  · rcases wp.eq_one_or_self_of_dvd _ fac with one | self <;> omega
  · exact (no_div (by omega) (Nat.odd_iff.mpr odd) period dyad seed).elim

/- Bounds for the smooth reciprocal sum with the two certified dyadic fiber weights. -/
/- Direct mass and forest bounds from the binary seed in the 8191 case. -/

private theorem mass_split_seed {N U : Finset ℕ} {z0 s : ℕ} {w : ℕ → ℚ} {wz C : ℚ}
    (pr : ∀ z ∈ N, z.Prime ∧ z0 ≤ z) (hz0 : 3 ≤ z0) (hz0m : z0 % 3 ≠ 2)
    (member : z0 ∈ N) (seed : s ∈ N) (res : s % 3 = 2)
    (smooth : ∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r, r.Prime → r ∣ u → r ∈ N)
    (hw0 : ∀ u, 3 ≤ u → 0 ≤ w u) (hwz : w z0 = wz)
    (hwu : ∀ u, z0 ≤ u → u ≠ z0 → u ≠ s → w u ≤ C * (1 / (u : ℚ))) :
    ∃ V : Finset ℕ, (∑ u ∈ U, w u) ≤ wz + w s + C * (∑ u ∈ V, 1 / (u : ℚ)) ∧
      1 + (1 / (z0 : ℚ) + (1 / (s : ℚ) + ∑ u ∈ V, 1 / (u : ℚ))) ≤ ∏ z ∈ N, ((z : ℚ) / (z - 1)) := by
  let V := (U.erase z0).erase s
  have sd : s ≠ z0 := fun eq => hz0m (eq ▸ res)
  have vz : z0 ∉ V := fun h => (mem_erase.mp (mem_erase.mp h).2).1 rfl
  have vs : s ∉ V := notMem_erase _ _
  have sub : ∀ u ∈ V, u ∈ U := fun u hu => (mem_erase.mp (mem_erase.mp hu).2).2
  have lo {u : ℕ} (hu : u ∈ U) : z0 ≤ u := smooth_low pr smooth hu
  have one : 1 ∉ V := fun h => (smooth 1 (sub 1 h)).2.1 rfl
  have sOne : s ≠ 1 := by have := (pr s seed).2; omega
  have safe (p : ℕ) (pm : p ∈ N) (r : ℕ) (rp : r.Prime) (rd : r ∣ p) : r ∈ N :=
    ((Nat.prime_dvd_prime_iff_eq rp (pr p pm).1).mp rd) ▸ pm
  have recips := smooth_recip N (fun z hz => (pr z hz).1) (insert 1 (insert z0 (insert s V))) (fun u hu => by
    rcases mem_insert.mp hu with rfl | hu
    · exact ⟨one_ne_zero, fun _ rp h => (rp.not_dvd_one h).elim⟩
    rcases mem_insert.mp hu with rfl | hu
    · exact ⟨by omega, safe _ member⟩
    rcases mem_insert.mp hu with rfl | hu
    · exact ⟨(pr _ seed).1.ne_zero, safe _ seed⟩
    · exact ⟨(smooth u (sub u hu)).1, (smooth u (sub u hu)).2.2⟩)
  have znot : z0 ∉ insert s V := by simp [sd.symm, vz]
  have onenot : 1 ∉ insert z0 (insert s V) := by
    simp only [mem_insert, not_or]; exact ⟨by omega, sOne.symm, one⟩
  rw [sum_insert onenot, sum_insert znot, sum_insert vs] at recips
  norm_num only [Nat.cast_one, div_one] at recips
  have hsub : U ⊆ insert z0 (insert s V) := fun u hu => by
    by_cases ez : u = z0
    · exact mem_insert.mpr (Or.inl ez)
    by_cases es : u = s
    · exact mem_insert_of_mem (mem_insert.mpr (Or.inl es))
    · exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨es, mem_erase.mpr ⟨ez, hu⟩⟩))
  have total := sum_le_sum_of_subset_of_nonneg (f := w) hsub (fun u hu _ => by
    apply hw0
    rcases mem_insert.mp hu with rfl | hu
    · exact hz0
    rcases mem_insert.mp hu with rfl | hu
    · exact hz0.trans (pr _ seed).2
    · exact hz0.trans (lo (sub u hu)))
  rw [sum_insert znot, sum_insert vs, hwz] at total
  have rest := sum_le_sum (s := V) (fun u hu =>
    hwu u (lo (sub u hu)) (mem_erase.mp (mem_erase.mp hu).2).1 (mem_erase.mp hu).1)
  rw [← mul_sum] at rest
  exact ⟨V, by linarith, recips⟩

private theorem mass8191 {N : Finset ℕ} {a s : ℕ}
    (pr : ∀ z ∈ N, z.Prime ∧ 8191 ≤ z) (geom : ∀ z ∈ N, N.card + 3 ≤ z)
    (adm : (∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ)))) ≤ 2101 / 2097)
    (member : 8191 ∈ N) (seed : s ∈ N) (res : s % 3 = 2) (dyad : 128 ∣ a) (divides : s ∣ 2 ^ a + 1)
    (U : Finset ℕ) (smooth : ∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r, r.Prime → r ∣ u → r ∈ N) :
    ∑ u ∈ U, w8191 u ≤ 1 / 3000 := by
  let C : ℚ := 4 / 3 * (3 * (8191 : ℚ) / (3 * 8191 - 4))
  have val (u : ℕ) (ul : 8191 ≤ u) : w8191 u ≤ C * (1 / (u : ℚ)) :=
    (w8191_le_raw u).trans (by simpa [raw, C] using xw_le (c := 8191) (by decide) ul)
  obtain ⟨V, htot, hrec⟩ := mass_split_seed (z0 := 8191) (w := w8191) (wz := 1 / 7550) (C := C)
    pr (by decide) (by decide) member seed res smooth (fun _ => w8191_nonneg) (by norm_num [w8191]) (fun u hu _ _ => val u hu)
  have sq : (8191 : ℚ) ≤ s := by exact_mod_cast (pr s seed).2
  by_cases card : N.card ≤ 3
  · have cnt : (N.erase s).card ≤ 2 := by rw [card_erase_of_mem seed]; omega
    have prd : (∏ z ∈ N.erase s, ((z : ℚ) / (z - 1))) ≤ (8191 / 8190 : ℚ) ^ 2 := by
      have h := prod_small_card (c := 8191) (k := 2) (by decide) (fun z hz => (pr z (mem_erase.mp hz).2).2) cnt
      convert h using 1; norm_num
    have upper : (∏ z ∈ N, ((z : ℚ) / (z - 1))) ≤ (s : ℚ) / (s - 1) * (8191 / 8190 : ℚ) ^ 2 := by
      rw [← mul_prod_erase _ _ seed]; exact mul_le_mul_of_nonneg_left prd (div_nonneg (by linarith) (by linarith))
    have ex : (s : ℚ) / (s - 1) * (8191 / 8190 : ℚ) ^ 2 ≤ (8191 / 8190) ^ 2 + 1 / s + 1 / 10000000 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; field_simp [show (0 : ℚ) < s by linarith]
      nlinarith [mul_nonneg (sub_nonneg.mpr sq) (sub_nonneg.mpr sq)]
    have ws : w8191 s ≤ 2 / (3 * (17921 : ℚ) - 2) := by
      rcases first_gap8191 (pr s seed).1 (pr s seed).2 res dyad divides with rfl | high
      · norm_num [w8191]
      · have hq : (17921 : ℚ) ≤ s := by exact_mod_cast high
        exact (w8191_le_raw s).trans (by rw [raw, if_neg (by omega), div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
    dsimp [C] at htot; linarith
  · have hlg := prod_large_card (c := 8191) (k := 4) (t := 8191 / (8190 * 7)) (by decide) pr geom adm
      (by omega) (by norm_num) (by norm_num) (by norm_num)
    have ws := val s (pr s seed).2
    dsimp [C] at htot ws; linarith

private theorem donor_options8191 :
    ∀ t ∈ ({19, 991, 1783, 7927} : Finset ℕ).powerset, 19 ∈ t → (∏ r ∈ t, r) ≤ 311257 →
      (∏ r ∈ t, r) ∈ ({19, 18829, 33877, 150613} : Finset ℕ) := by decide +kernel

private theorem donor_composite8191 : ∀ v ∈ ({19, 18829, 33877, 150613} : Finset ℕ), ∀ k ∈ Finset.range 20,
    let p := 2 ^ k * v - 1
    1899 ≤ p → p < 311257 → p = 37657 ∨ ∃ t ∈ ({2, 3, 5, 7, 11, 13, 71, 167, 317} : Finset ℕ), 1 < t ∧ t < p ∧ t ∣ p := by
  decide +kernel

/- The original 8191 child is empty. The physical argument does not require the parity of its exponent. -/
private theorem case_8191 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (geom : ∀ p ∈ S, S.card + 3 ≤ p)
    (adm : (∏ p ∈ S, (((p : ℚ) + 1) / ((p : ℚ) - 2 - (S.card : ℚ)))) ≤ 2101 / 2097)
    (hm : 20 ≤ padicValNat 2 n) (dyad : 128 ∣ padicValNat 2 n)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n) (h223 : 223 ∣ n) (h991 : 991 ∣ n) (h1783 : 1783 ∣ n)
    (small : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (zm : 8191 ∈ S) (lo : ∀ p ∈ S, 8191 ≤ p)
    {s : ℕ} (seed : s ∈ S) (divides : s ∣ 2 ^ padicValNat 2 n + 1) (res : s % 3 = 2) : False := by
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat ((by decide : 1 ≤ 20).trans hm)
  have large (z : ℕ) (hz : z ∈ S) := And.intro ((hS z).mp hz).1 (lo z hz)
  have ad (z : ℕ) (hz : z ∈ S) : z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := ⟨(large z hz).1, (by decide : 128 ≤ 8191).trans (lo z hz), geom z hz⟩
  have low (z : ℕ) (hz : z ∈ S) : 2100 ≤ z := (by decide : 2100 ≤ 8191).trans (lo z hz)
  obtain ⟨K, K', P, pr, pK, _, ratio, E, mem⟩ := setup7 hn hS h2
  have upper := ratio.trans (kk_bound subset_rfl low (adm_hY ad adm))
  have ns (q : ℕ) (lt : q < 8191) : q ∉ S := fun h => (Nat.not_le_of_gt lt) (lo q h)
  obtain ⟨s1, _, uniq, _, _, nosq, _, _⟩ := facts pr pK E
  have simple (p : ℕ) (hp : p ∈ P) : n.factorization p = 1 := by
    obtain ⟨pp, p2, pd, notin⟩ := (mem p).mp hp
    have a := pp.factorization_pos_of_dvd hn.2.ne' pd
    have b := (pp.pow_dvd_iff_le_factorization hn.2.ne').not.mp (fun h => notin ((hS p).mpr ⟨pp, p2, h⟩))
    clear * - a b; omega
  have fixed (q t : ℕ) (qp : q.Prime) (tp : t.Prime) (q2 : q ≠ 2) (t2 : t ≠ 2) (ql : q < 8191) (tl : t < 8191) (tn : t ∣ n) (edge : q ∣ t + 1) :
      ∀ p ∈ P, q ∣ p + 1 → p = t := fun p hp h => uniq q qp q2 (ns q ql) p hp t ((mem t).mpr ⟨tp, t2, tn, ns t tl⟩) h edge
  have t3 := fixed 3 5 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) h5 (by decide)
  have t5 := fixed 5 19 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) h19 (by decide)
  have t7 := fixed 7 223 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) h223 (by decide)
  have t31 := fixed 31 991 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) h991 (by decide)
  have t223 := fixed 223 1783 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) h1783 (by decide)
  have no8191 : 8191 ∉ P := fun h => ((mem 8191).mp h).2.2.2 zm
  have h127 : 127 ∉ P := fun h => by have hs := small 127 (pr 127 h).1 ((mem 127).mp h).2.2.1 (by decide); clear * - hs; omega
  have down := descent (z := 8191) hn hS (fun x hx => (by decide : 2622 ≤ 8191).trans (lo x hx)) lo (by decide) small h5 h19 h223 h991 h1783
  have donors (p : ℕ) (hp : p ∈ P) (d : 19 ∣ p + 1) : p = 37657 ∨ 311257 ≤ p := by
    have pl : 1899 ≤ p := by
      by_contra! lt; rcases small p (pr p hp).1 ((mem p).mp hp).2.2.1 lt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at d
    exact donor_sieve (M := 311257) (B := 8191) (P_ex := fun p => p = 37657) (by decide) (by decide) donor_options8191 donor_composite8191 (pr p hp).1 pl d fun r rp r2 rl rd => by
      have rin := s1 r rp r2 (ns r rl) p hp rd
      refine ⟨?_, by simpa [pow_two] using nosq r rp r2 (ns r rl) p hp⟩
      have rn := ((mem r).mp rin).2.2.1
      by_cases tiny : r < 1899
      · rcases small r rp rn tiny with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact (r2 rfl).elim
        · have := t3 p hp rd; subst this; norm_num at d
        · have := t5 p hp rd; subst this; norm_num at d
        · have := t7 p hp rd; subst this; norm_num at d
        · decide
        · have := t31 p hp rd; subst this; norm_num at d
        · have := t223 p hp rd; subst this; norm_num at d
        · decide
        · decide
      · have opts := down r rp rn (Nat.le_of_not_gt tiny) rl.le (simple r rin ▸ odd_one)
        simp only [mem_insert, mem_singleton] at opts
        rcases opts with rfl | rfl | rfl | rfl | rfl | rfl
        · decide
        all_goals (clear * - rl; omega)
  have hmass := mass8191 large geom adm zm seed res dyad divides
  by_cases inc : 7927 ∈ P
  · have only (p : ℕ) (hp : p ∈ P) (edge : 991 ∣ p + 1) : p = 7927 :=
      uniq 991 (by norm_num) (by decide) (ns _ (by decide)) p hp 7927 inc edge (by decide)
    exact exclude_with_beta w8191 (fun _ => w8191_nonneg) fiber8191 pr ad pK upper low (1 / 3000) (by norm_num) hmass
      E hm t3 t5 t7 t31 t223 h127
      (20 / 19 * (311258 / 311256)) (992 / 991 * (7928 / 7927 * (1014656 / 1014654)))
      (7928 / 7927 * (1014656 / 1014654)) 1
      (by norm_num) (by norm_num) (by norm_num) le_rfl (fun h => (no8191 h).elim)
      (fun p hp hd _ => by
        have hge : 311257 ≤ p := by
          rcases donors p hp hd with rfl | b
          · exact ((by decide : (37657 : ℕ) ≠ 7927) (only 37657 hp (by decide))).elim
          · exact b
        exact step_le (t := 311257) (by decide) hge le_rfl (by norm_num) (by norm_num))
      (fun p hp hd _ => by obtain rfl := only p hp hd; dsimp [mkBeta]; norm_num)
      (fun _ p hp hd hmin => step7927_std pr pK E (fun x hx => (by decide : 7927 ≤ 8191).trans (lo x hx)) (ns _ (by decide)) hp hd hmin)
      (fun _ _ hc _ _ => (no8191 hc).elim)
      (by norm_num)
  · exact exclude_with_beta w8191 (fun _ => w8191_nonneg) fiber8191 pr ad pK upper low (1 / 3000) (by norm_num) hmass
      E hm t3 t5 t7 t31 t223 h127
      (20 / 19 * (37658 / 37656)) (992 / 991 * (126848 / 126846)) (7928 / 7926) 1
      (by norm_num) (by norm_num) (by norm_num) le_rfl (fun h => (no8191 h).elim)
      (fun p hp hd _ => by
        have hge : 37657 ≤ p := by
          rcases donors p hp hd with rfl | b
          · exact le_rfl
          · exact (by decide : 37657 ≤ 311257).trans b
        exact step_le (t := 37657) (by decide) hge le_rfl (by norm_num) (by norm_num))
      (fun p hp hd hmin => by
        have hge := T991c (pr p hp).1 hd (nosq 991 (by norm_num) (by decide) (ns _ (by decide)) p hp)
          (fun r hr hr2 hrd => if hrN : r ∈ S then by have := lo r hrN; clear * - this; omega else hmin r hr hr2 hrN hrd)
          (fun e => inc (e ▸ hp))
        have hle : mkBeta (20 / 19 * (37658 / 37656)) (992 / 991 * (126848 / 126846)) (7928 / 7926) 1 p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
          rw [mkBeta_default_ge (by clear * - hge; omega)]
        exact step_le (t := 126847) (by decide) hge hle (by norm_num) (by norm_num))
      (fun h => (h rfl).elim)
      (fun _ _ hc _ _ => (no8191 hc).elim)
      (by norm_num)

/-
The least repeated prime 16381 with odd exponent supplies 8191, terminating
that Mersenne path. Its own non-Mersenne leaf fibre skips the first five
binary shifts. When 7927 occurs, the first ordinary supplier of 19 is at
least 622477. An explicit bound for the remaining smooth reciprocal mass
then contradicts the physical product equation in both cases.
The smooth-mass and predecessor arguments use the registered Erdos1052C7,
C9, C11 and C16 reductions. The small-prime descent is adapted from
@Pixelstorm44's PR 41991. This proof uses the full original H4 quantifiers.
-/

private def w16381 (u : ℕ) : ℚ := if u = 16381 then 2 / 1572574 else raw u

private theorem fiber16381 {u : ℕ} (hu : 3 ≤ u) (h3 : u % 3 ≠ 0) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, q.Prime ∧ (q + 1) % 3 = 2 ∧ ∃ k, 1 ≤ k ∧ q + 1 = 2 ^ k * u) :
    ∏ q ∈ Q, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 1 + w16381 u := by
  by_cases eq : u = 16381
  · subst u
    have tab : ∀ k ∈ Finset.range 6, 1 ≤ k → ¬ (2 ^ k * 16381 - 1).Prime := fun i hi _ => by
      have lim := mem_range.mp hi; interval_cases i <;> norm_num
    have shifted := fiber3 (u := 524192) (by decide) (by decide) Q (fun q hq => by
      obtain ⟨prime, res, k, hk, div⟩ := hQ q hq
      have k6 : 6 ≤ k := by by_contra! bad; exact tab k (mem_range.mpr bad) hk ((show 2 ^ k * 16381 - 1 = q by omega) ▸ prime)
      refine ⟨res, k - 5, by omega, ?_⟩
      calc q + 1 = 2 ^ (k - 5 + 5) * 16381 := by rwa [show k - 5 + 5 = k by omega]
           _ = 2 ^ (k - 5) * 524192 := by rw [pow_add]; ring)
    exact shifted.trans (by norm_num [w16381])
  · simpa [w16381, raw, eq] using fiber3 hu h3 Q (fun q hq => (hQ q hq).2)

private theorem mass16381 {N : Finset ℕ} (pr : ∀ z ∈ N, z.Prime ∧ 16381 ≤ z)
    (geom : ∀ z ∈ N, N.card + 3 ≤ z) (adm : (∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ)))) ≤ 2101 / 2097)
    (inside : 16381 ∈ N) {s : ℕ} (seed : s ∈ N) (res : s % 3 = 2)
    (U : Finset ℕ) (smooth : ∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r, r.Prime → r ∣ u → r ∈ N) :
    ∑ u ∈ U, w16381 u ≤ 1 / 4180 := by
  let C : ℚ := 4 / 3 * (49143 / 49139)
  obtain ⟨V, htot, hrec⟩ := mass_split_seed (z0 := 16381) (w := w16381) (wz := 2 / 1572574) (C := C)
    pr (by decide) (by decide) inside seed res smooth
    (fun u hu => by
      unfold w16381; split_ifs
      · norm_num
      · exact raw_nonneg hu)
    (by norm_num [w16381])
    (fun u hu hne _ => by
      rw [show w16381 u = raw u by simp [w16381, hne]]
      unfold raw
      have x := xw_le (c := 16381) (by decide) hu; convert x using 1; norm_num [C])
  have sd : s ≠ 16381 := fun eq => (by decide : (16381 : ℕ) % 3 ≠ 2) (eq ▸ res)
  have sq : (16381 : ℚ) ≤ s := by exact_mod_cast (pr s seed).2
  have spval : w16381 s = 2 / (3 * (s : ℚ) - 2) := by simp [w16381, raw, sd, res]
  rw [spval] at htot
  by_cases card : N.card ≤ 4
  · have ecard : (N.erase s).card ≤ 3 := by rw [card_erase_of_mem seed]; omega
    have prd : (∏ z ∈ N.erase s, ((z : ℚ) / (z - 1))) ≤ (16381 / 16380 : ℚ) ^ 3 := by
      have h := prod_small_card (c := 16381) (k := 3) (by decide) (fun z hz => (pr z (mem_erase.mp hz).2).2) ecard
      convert h using 1; norm_num
    have prd' : (∏ z ∈ N, ((z : ℚ) / (z - 1))) ≤ (s : ℚ) / (s - 1) * (16381 / 16380 : ℚ) ^ 3 := by
      rw [← mul_prod_erase _ _ seed]; exact mul_le_mul_of_nonneg_left prd (div_nonneg (by linarith) (by linarith))
    have ex : (s : ℚ) / (s - 1) * (16381 / 16380 : ℚ) ^ 3 ≤ (16381 / 16380) ^ 3 + 1 / s + 1 / 40000000 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; field_simp [show (0 : ℚ) < s by linarith]
      nlinarith [mul_nonneg (sub_nonneg.mpr sq) (sub_nonneg.mpr sq)]
    have ss : 2 / (3 * (s : ℚ) - 2) ≤ 2 / (3 * 16381 - 2 : ℚ) := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    dsimp [C] at htot; linarith
  · have hlg := prod_large_card (c := 16381) (k := 5) (t := 10001 / 80000) (by decide) pr geom adm
      (by omega) (by norm_num) (by norm_num) (by norm_num)
    have ss : 2 / (3 * (s : ℚ) - 2) ≤ C * (1 / s) :=
      (show 2 / (3 * (s : ℚ) - 2) ≤ 1 / s by rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith).trans
        (le_mul_of_one_le_left (by positivity) (by norm_num [C]))
    dsimp [C] at htot ss; linarith

private theorem donor_options16381 :
    ∀ t ∈ ({19, 1783, 7927} : Finset ℕ).powerset, 19 ∈ t → (∏ r ∈ t, r) ≤ 622477 →
      (∏ r ∈ t, r) ∈ ({19, 33877, 150613} : Finset ℕ) := by decide +kernel

private theorem donor_composite16381 : ∀ v ∈ ({19, 33877, 150613} : Finset ℕ), ∀ k ∈ Finset.range 20,
    let p := 2 ^ k * v - 1
    1899 ≤ p → p < 622477 → False ∨ ∃ t ∈ ({2, 3, 5, 7, 11, 71, 167, 317} : Finset ℕ), 1 < t ∧ t < p ∧ t ∣ p := by
  decide +kernel

private theorem case_16381 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (geom : ∀ p ∈ S, S.card + 3 ≤ p)
    (adm : (∏ p ∈ S, (((p : ℚ) + 1) / ((p : ℚ) - 2 - (S.card : ℚ)))) ≤ 2101 / 2097)
    (hm : 20 ≤ padicValNat 2 n) (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n)
    (h19 : 19 ∣ n) (h31 : 31 ∣ n) (h223 : 223 ∣ n) (h991 : 991 ∣ n) (h1783 : 1783 ∣ n)
    (small : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (zm : 16381 ∈ S) (lo : ∀ p ∈ S, 16381 ≤ p) (odd : Odd (n.factorization 16381))
    {s : ℕ} (seed : s ∈ S) (res : s % 3 = 2) : False := by
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat ((by decide : 1 ≤ 20).trans hm)
  have large (z : ℕ) (hz : z ∈ S) := And.intro ((hS z).mp hz).1 (lo z hz)
  have ad (z : ℕ) (hz : z ∈ S) : z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := ⟨(large z hz).1, (by decide : 128 ≤ 16381).trans (lo z hz), geom z hz⟩
  have low (z : ℕ) (hz : z ∈ S) : 2100 ≤ z := (by decide : 2100 ≤ 16381).trans (lo z hz)
  obtain ⟨K, K', P, pr, pK, kk, ratio, E, mem⟩ := setup7 hn hS h2
  have upper := ratio.trans (kk_bound subset_rfl low (adm_hY ad adm))
  have ns (q : ℕ) (lt : q < 16381) : q ∉ S := fun h => (Nat.not_le_of_gt lt) (lo q h)
  have inside {q : ℕ} (qp : q.Prime) (d : q ∣ n) (lt : q < 16381) (q2 : q ≠ 2) : q ∈ P := (mem q).mpr ⟨qp, q2, d, ns q lt⟩
  obtain ⟨s1, _, uniq, _, _, nosq, _, _⟩ := facts pr pK E
  have simple (p : ℕ) (hp : p ∈ P) : n.factorization p = 1 := by
    obtain ⟨pp, p2, pd, notin⟩ := (mem p).mp hp
    have a := pp.factorization_pos_of_dvd hn.2.ne' pd
    have b := (pp.pow_dvd_iff_le_factorization hn.2.ne').not.mp (fun h => notin ((hS p).mpr ⟨pp, p2, h⟩))
    clear * - a b; omega
  have no8191 : ∀ p ∈ P, ¬ 8191 ∣ p + 1 := fun p hp supply => by
    have zsq := ((hS 16381).mp zm).2.2
    have zin : 16381 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨((hS 16381).mp zm).1, (dvd_pow_self 16381 (by decide : 2 ≠ 0)).trans zsq, hn.2.ne'⟩
    have edge := (show 8191 ∣ 16381 + 1 by decide).trans (by simpa using odd.nat_add_dvd_pow_add_pow 16381 1)
    have qs : ¬ 8191 ^ 2 ∣ n := fun h => (by decide : ¬ 16381 ≤ 8191) (lo _ ((hS 8191).mpr ⟨by norm_num, by decide, h⟩))
    exact collision hn zin (Nat.mem_primeFactors.mpr ⟨(pr p hp).1, ((mem p).mp hp).2.2.1, hn.2.ne'⟩)
      (fun eq => ((mem p).mp hp).2.2.2 (eq ▸ zm)) (simple p hp) (by norm_num) (by decide) qs supply edge
  have fixed (q t : ℕ) (qp : q.Prime) (tp : t.Prime) (q2 : q ≠ 2) (t2 : t ≠ 2) (ql : q < 16381) (tl : t < 16381) (tn : t ∣ n) (edge : q ∣ t + 1) :
      ∀ p ∈ P, q ∣ p + 1 → p = t := fun p hp h => uniq q qp q2 (ns q ql) p hp t (inside tp tn tl t2) h edge
  have t3 := fixed 3 5 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) h5 (by decide)
  have t5 := fixed 5 19 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) h19 (by decide)
  have t7 := fixed 7 223 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) h223 (by decide)
  have t31 := fixed 31 991 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) h991 (by decide)
  have t223 := fixed 223 1783 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) h1783 (by decide)
  have h127 : 127 ∉ P := fun h => by have hs := small 127 (pr 127 h).1 ((mem 127).mp h).2.2.1 (by decide); clear * - hs; omega
  have hmass := mass16381 large geom adm zm seed res
  have hw0 : ∀ u, 3 ≤ u → 0 ≤ w16381 u := fun u hu => by
    unfold w16381; split_ifs
    · norm_num
    · exact raw_nonneg hu
  by_cases inc : 7927 ∈ P
  · have t991 (p : ℕ) (hp : p ∈ P) (d : 991 ∣ p + 1) : p = 7927 :=
      uniq 991 (by norm_num) (by decide) (ns _ (by decide)) p hp 7927 inc d (by decide)
    have down := descent (z := 16381) hn hS (fun x hx => (by decide : 2622 ≤ 16381).trans (lo x hx)) lo (by decide) small h5 h19 h223 h991 h1783
    have big (p : ℕ) (hp : p ∈ P) (d : 19 ∣ p + 1) : 622477 ≤ p := by
      have pl : 1899 ≤ p := by
        by_contra! lt; rcases small p (pr p hp).1 ((mem p).mp hp).2.2.1 lt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at d
      rcases donor_sieve (M := 622477) (B := 16381) (P_ex := fun _ => False) (by decide) (by decide) donor_options16381 donor_composite16381 (pr p hp).1 pl d fun r rp r2 rl rd => by
        have rin := s1 r rp r2 (ns r rl) p hp rd
        refine ⟨?_, by simpa [pow_two] using nosq r rp r2 (ns r rl) p hp⟩
        have rn := ((mem r).mp rin).2.2.1
        by_cases tiny : r < 1899
        · rcases small r rp rn tiny with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact (r2 rfl).elim
          · have := t3 p hp rd; subst this; norm_num at d
          · have := t5 p hp rd; subst this; norm_num at d
          · have := t7 p hp rd; subst this; norm_num at d
          · decide
          · have := t31 p hp rd; subst this; norm_num at d
          · have := t223 p hp rd; subst this; norm_num at d
          · have := t991 p hp rd; subst this; norm_num at d
          · decide
        · have opts := down r rp rn (Nat.le_of_not_gt tiny) rl.le (simple r rin ▸ odd_one)
          simp only [mem_insert, mem_singleton] at opts
          rcases opts with rfl | rfl | rfl | rfl | rfl | rfl
          · decide
          · exact (no8191 p hp rd).elim
          all_goals (clear * - rl; omega)
      with h | h
      · exact h.elim
      · exact h
    exact exclude_with_beta w16381 hw0 fiber16381 pr ad pK upper low (1 / 4180) (by norm_num) hmass
      E hm t3 t5 t7 t31 t223 h127
      (20 / 19 * (622478 / 622476)) (992 / 991 * (7928 / 7927 * (1014656 / 1014654)))
      (7928 / 7927 * (1014656 / 1014654)) (8192 / 8191)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun _ => by norm_num)
      (fun p hp hd _ => step_le (t := 622477) (by decide) (big p hp hd) le_rfl (by norm_num) (by norm_num))
      (fun p hp hd _ => by obtain rfl := t991 p hp hd; dsimp [mkBeta]; norm_num)
      (fun _ p hp hd hmin => step7927_std pr pK E (fun x hx => (by decide : 7927 ≤ 16381).trans (lo x hx)) (ns _ (by decide)) hp hd hmin)
      (fun p hp _ hd _ => (no8191 p hp hd).elim)
      (by norm_num)
  · have hA : ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ) ⊆ P := fun x hx => by
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact inside (by norm_num) h3 (by decide) (by decide)
      · exact inside (by norm_num) h5 (by decide) (by decide)
      · exact inside (by norm_num) h7 (by decide) (by decide)
      · exact inside (by norm_num) h19 (by decide) (by decide)
      · exact inside (by norm_num) h31 (by decide) (by decide)
      · exact inside (by norm_num) h223 (by decide) (by decide)
      · exact inside (by norm_num) h991 (by decide) (by decide)
      · exact inside (by norm_num) h1783 (by decide) (by decide)
    have gap : ∀ q ∈ P, q ≠ 3 → q ≠ 5 → q ≠ 7 → q ≠ 19 → q ≠ 31 → q ≠ 223 → 920 ≤ q := fun q hq e3 e5 e7 e19 e31 e223 => by
      by_cases e991 : q = 991; · subst e991; decide
      by_cases e1783 : q = 1783; · subst e1783; decide
      have hqA : q ∉ ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ) := by simp only [mem_insert, mem_singleton]; tauto
      have h := S_abund pr (K_pos ad pK) kk E (insert_subset hq hA)
      rw [prod_insert hqA, prod_insert hqA] at h
      have e1 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ), (p + 1) = 48711975567360 := by decide
      have e2 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ), p = 24368817447555 := by decide
      rw [e1, e2] at h; clear * - h; omega
    -- an odd prime factor r of p + 1 (p ∈ P): either r ∈ N (so r ≥ 2100) or r ∈ P
    have no607 : 607 ∉ P := fun h => by have hs := small 607 (pr 607 h).1 ((mem 607).mp h).2.2.1 (by decide); clear * - hs; omega
    exact exclude_with_beta w16381 hw0 fiber16381 pr ad pK upper low (1 / 4180) (by norm_num) hmass
      E hm t3 t5 t7 t31 t223 h127
      (20 / 19 * (34960 / 34958)) (992 / 991 * (126848 / 126846)) (7928 / 7926) (8192 / 8191)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun _ => by norm_num)
      (fun p hp hd hmin => by
        have hge : 34959 ≤ p := T19a (pr p hp).1 hd (nosq 19 (by norm_num) (by decide) (ns _ (by decide)) p hp)
          (fun r hr hr2 hrd => by
            by_cases hrN : r ∈ S
            · exact Or.inr (Or.inr ((by decide : 920 ≤ 2100).trans (low r hrN)))
            · have hrP := s1 r hr hr2 hrN p hp hrd
              have h19r := hmin r hr hr2 hrN hrd
              by_cases e19 : r = 19; · exact Or.inl e19
              by_cases e31 : r = 31; · subst e31; have := t31 p hp hrd; subst this; norm_num at hd
              by_cases e223 : r = 223; · exact Or.inr (Or.inl e223)
              exact Or.inr (Or.inr (gap r hrP (by clear * - h19r; omega) (by clear * - h19r; omega) (by clear * - h19r; omega) e19 e31 e223)))
          (by by_contra hlt; rcases small p (pr p hp).1 ((mem p).mp hp).2.2.1 (by clear * - hlt; omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at hd)
          (fun h => no607 (h ▸ hp))
        exact step_le (t := 34959) (by decide) hge le_rfl (by norm_num) (by norm_num))
      (fun p hp hd hmin => by
        have hge := T991c (pr p hp).1 hd (nosq 991 (by norm_num) (by decide) (ns _ (by decide)) p hp)
          (fun r hr hr2 hrd => if hrN : r ∈ S then by have := low r hrN; clear * - this; omega else hmin r hr hr2 hrN hrd)
          (fun h => inc (h ▸ hp))
        have hle : mkBeta (20 / 19 * (34960 / 34958)) (992 / 991 * (126848 / 126846)) (7928 / 7926) (8192 / 8191) p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
          rw [mkBeta_default_ge (by clear * - hge; omega)]
        exact step_le (t := 126847) (by decide) hge hle (by norm_num) (by norm_num))
      (fun h => (h rfl).elim)
      (fun p hp _ hd _ => (no8191 p hp hd).elim)
      (by norm_num)

end OMA.OddMinimumCompletion

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro z
  refine ⟨0, fun n zp zl zh cand test hn sq S reps geo adm h4 d3 d5 d7 d19 ext h16 mod64 d31 small d223 d991 d1783 ha thick card h128 card20 mem low odd => ?_⟩
  have geometry (x : ℕ) (xm : x ∈ S) := (geo x xm).2
  have a20 : 20 ≤ padicValNat 2 n := (by decide : 20 ≤ 48).trans ha
  simp only [Finset.mem_insert, Finset.mem_singleton] at cand
  rcases cand with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (OMA.OddMinimumCompletion.case_7927 hn reps geometry adm a20 d5 d19 d223 d991 d1783 small mem low odd).elim
  · obtain ⟨s, seed, divides, res⟩ := (ext S Finset.Subset.rfl (fun p hp => ⟨((reps p).mp hp).1, geo p hp⟩) adm).1
    exact (OMA.OddMinimumCompletion.case_8191 hn reps geometry adm a20 h128 d5 d19 d223 d991 d1783 small mem low seed divides res).elim
  · obtain ⟨s, seed, _, res⟩ := (ext S Finset.Subset.rfl (fun p hp => ⟨((reps p).mp hp).1, geo p hp⟩) adm).1
    exact (OMA.OddMinimumCompletion.case_16381 hn reps geometry adm a20 d3 d5 d7 d19 d31 d223 d991 d1783 small mem low odd seed res).elim
  · exact (OMA.OddMinimumCompletion.case_37657 hn reps geometry adm a20 d5 d19 d223 d991 d1783 small mem low odd).elim
  · exact (OMA.OddMinimumCompletion.case_high hn reps geometry adm a20 d5 d19 d223 d991 d1783 small low).elim
  · exact (OMA.OddMinimumCompletion.case_high hn reps geometry adm a20 d5 d19 d223 d991 d1783 small (fun p hp => (by decide : 131071 ≤ 228223).trans (low p hp))).elim
