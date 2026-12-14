import OMAReductions.R_oeis_a234569_R1

/-!
Proof of `oeis-a234569.R1.H1`: `a 5 = 367 ∧ a 6 = 499` for A234569 (primes `p` with `P(p - 1)`
prime, where `P(m) = Fintype.card (Nat.Partition m)`).

1. Combines Mathlib's `PowerSeries.coeff_prod_one_sub_X_pow_eventually_eq` (Euler's pentagonal
   number theorem) and `Nat.Partition.hasProd_genFun` to prove the pentagonal recurrence for
   `P(m)` and certify all 499 values `P(0..498)` in 25 verified chunks of 20.
2. Certifies primality of `P(366) = 790738119649411319` and `P(498) = 2058791472042884901563`
   via `lucas_primality` (Pratt certificates with 24-bit chunked modular exponentiation).
3. Certifies that every other `p < 500` is either composite or has composite `P(p - 1)` via
   explicit divisor witnesses, showing `{p < 500 | p ∈ S} = {3, 5, 7, 37, 367, 499}`,
   and concludes via `Nat.nth_count`.
-/

open Finset PowerSeries OMA.S_oeis_a234569
open scoped PowerSeries.WithPiTopology

/-! ### Part 1: Euler's pentagonal recurrence for `P(m) = Fintype.card (Nat.Partition m)` -/

private lemma genFun_one_coeff (n : ℕ) :
    (Nat.Partition.genFun (fun _ _ => (1 : ℤ))).coeff n = (P n : ℤ) := by
  rw [Nat.Partition.coeff_genFun]
  simp [P]

private lemma one_sub_X_pow_mul_geom (i : ℕ) :
    ((1 : PowerSeries ℤ) - X ^ (i + 1)) *
      (1 + ∑' j : ℕ, (1 : ℤ) • (X : PowerSeries ℤ) ^ ((i + 1) * (j + 1))) = 1 := by
  let g : PowerSeries ℤ := 1 + ∑' j : ℕ, (1 : ℤ) • (X : PowerSeries ℤ) ^ ((i + 1) * (j + 1))
  have hg_coeff : ∀ n : ℕ, g.coeff n = if (i + 1) ∣ n then 1 else 0 := by
    intro n
    dsimp [g]
    have htsum :
        (coeff n) (∑' j : ℕ, (1 : ℤ) • (X : PowerSeries ℤ) ^ ((i + 1) * (j + 1))) =
          ∑' j : ℕ, (coeff n) ((1 : ℤ) • (X : PowerSeries ℤ) ^ ((i + 1) * (j + 1))) :=
      (Nat.Partition.summable_genFun_term (fun _ _ => (1 : ℤ)) i).map_tsum (coeff n)
        (PowerSeries.WithPiTopology.continuous_coeff ℤ n)
    rw [map_add, htsum]
    by_cases hn : n = 0
    · subst hn
      simp
    · rw [PowerSeries.coeff_one, if_neg hn, zero_add]
      by_cases hdvd : (i + 1) ∣ n
      · rw [if_pos hdvd]
        obtain ⟨k, hk⟩ := hdvd
        have hkpos : 0 < k := by
          rcases Nat.eq_zero_or_pos k with rfl | h
          · simp at hk; exact absurd hk hn
          · exact h
        rw [tsum_eq_single (k - 1)]
        · rw [map_smul, PowerSeries.coeff_X_pow, Nat.sub_add_cancel hkpos, if_pos hk]
          simp
        · intro j hj
          rw [map_smul, PowerSeries.coeff_X_pow, if_neg, smul_zero]
          intro heq
          have : k = j + 1 := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos i) (hk.symm.trans heq)
          omega
      · rw [if_neg hdvd]
        have hz : ∀ j : ℕ, ((1 : ℤ) • (X : PowerSeries ℤ) ^ ((i + 1) * (j + 1))).coeff n = 0 := by
          intro j
          rw [map_smul, PowerSeries.coeff_X_pow, if_neg, smul_zero]
          intro heq
          exact hdvd ⟨j + 1, heq⟩
        simp only [hz, tsum_zero]
  ext n
  rw [mul_comm, mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_one]
  change g.coeff n - (if i + 1 ≤ n then g.coeff (n - (i + 1)) else 0) = if n = 0 then 1 else 0
  rw [hg_coeff n]
  by_cases hn : n = 0
  · subst hn; simp
  · rw [if_neg hn]
    by_cases hle : i + 1 ≤ n
    · rw [if_pos hle, hg_coeff (n - (i + 1))]
      have hiff : (i + 1) ∣ n ↔ (i + 1) ∣ n - (i + 1) := by
        constructor
        · rintro ⟨k, hk⟩
          cases k with
          | zero => simp at hk; exact absurd hk hn
          | succ k => exact ⟨k, by simp [Nat.mul_succ] at hk; omega⟩
        · rintro ⟨k, hk⟩
          exact ⟨k + 1, by simp [Nat.mul_succ]; omega⟩
      by_cases hdvd : (i + 1) ∣ n
      · rw [if_pos hdvd, if_pos (hiff.mp hdvd), sub_self]
      · rw [if_neg hdvd, if_neg (fun h => hdvd (hiff.mpr h)), sub_self]
    · rw [if_neg hle, sub_zero, if_neg]
      rintro ⟨k, hk⟩
      cases k with
      | zero => simp at hk; exact absurd hk hn
      | succ k => simp [Nat.mul_succ] at hk; omega

private lemma pentagonal_mul_P_coeff (n : ℕ) :
    (PowerSeries.pentagonalSeries ℤ * Nat.Partition.genFun (fun _ _ => (1 : ℤ))).coeff n =
      if n = 0 then 1 else 0 := by
  have h1 : ∀ᶠ s : Finset ℕ in Filter.atTop,
      ∀ d ≤ n, (∏ i ∈ s, ((1 : PowerSeries ℤ) - X ^ (i + 1))).coeff d =
        (PowerSeries.pentagonalSeries ℤ).coeff d := by
    have hall : ∀ d ∈ Finset.range (n + 1), ∀ᶠ s : Finset ℕ in Filter.atTop,
        (∏ i ∈ s, ((1 : PowerSeries ℤ) - X ^ (i + 1))).coeff d =
          (PowerSeries.pentagonalSeries ℤ).coeff d :=
      fun d _ => PowerSeries.coeff_prod_one_sub_X_pow_eventually_eq ℤ d
    filter_upwards [(Finset.eventually_all (Finset.range (n + 1))).mpr hall] with s hs d hd
    exact hs d (Finset.mem_range.mpr (by omega))
  have h2 : ∀ᶠ s : Finset ℕ in Filter.atTop,
      ∀ d ≤ n, (∏ i ∈ s, ((1 : PowerSeries ℤ) +
          ∑' j : ℕ, (1 : ℤ) • (X : PowerSeries ℤ) ^ ((i + 1) * (j + 1)))).coeff d =
        (Nat.Partition.genFun (fun _ _ => (1 : ℤ))).coeff d := by
    have hprod := Nat.Partition.hasProd_genFun (fun _ _ => (1 : ℤ))
    rw [HasProd, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto] at hprod
    have hall : ∀ d ∈ Finset.range (n + 1), ∀ᶠ s : Finset ℕ in Filter.atTop,
        (∏ i ∈ s, ((1 : PowerSeries ℤ) +
            ∑' j : ℕ, (1 : ℤ) • (X : PowerSeries ℤ) ^ ((i + 1) * (j + 1)))).coeff d =
          (Nat.Partition.genFun (fun _ _ => (1 : ℤ))).coeff d := by
      intro d _
      have hd := hprod d
      rw [nhds_discrete, Filter.tendsto_pure] at hd
      exact hd
    filter_upwards [(Finset.eventually_all (Finset.range (n + 1))).mpr hall] with s hs d hd
    exact hs d (Finset.mem_range.mpr (by omega))
  obtain ⟨s, hs1, hs2⟩ := (h1.and h2).exists
  have hmul : (∏ i ∈ s, ((1 : PowerSeries ℤ) - X ^ (i + 1))) *
      (∏ i ∈ s, ((1 : PowerSeries ℤ) +
        ∑' j : ℕ, (1 : ℤ) • (X : PowerSeries ℤ) ^ ((i + 1) * (j + 1)))) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one (fun i _ => one_sub_X_pow_mul_geom i)
  have hc := congr_arg (PowerSeries.coeff n) hmul
  rw [PowerSeries.coeff_one, PowerSeries.coeff_mul] at hc
  rw [PowerSeries.coeff_mul]
  rw [← hc]
  refine Finset.sum_congr rfl (fun x hx => ?_)
  have hsum : x.1 + x.2 = n := by simpa using hx
  rw [hs1 x.1 (by omega), hs2 x.2 (by omega)]

private lemma P_pentagonal_recurrence (n : ℕ) (hn : 1 ≤ n) (hle : n ≤ 498) :
    (P n : ℤ) =
      ∑ k ∈ Finset.Icc 1 18,
        (if k % 2 = 1 then (1 : ℤ) else -1) *
          ((if k * (3 * k - 1) / 2 ≤ n then (P (n - k * (3 * k - 1) / 2) : ℤ) else 0) +
           (if k * (3 * k + 1) / 2 ≤ n then (P (n - k * (3 * k + 1) / 2) : ℤ) else 0)) := by
  have hc := pentagonal_mul_P_coeff n
  rw [if_neg (by omega), PowerSeries.coeff_mul] at hc
  have hterm : ∀ x ∈ HasAntidiagonal.antidiagonal n,
      (PowerSeries.pentagonalSeries ℤ).coeff x.1 * (Nat.Partition.genFun (fun _ _ => (1 : ℤ))).coeff x.2 =
        (PowerSeries.pentagonalSeries ℤ).coeff x.1 * (P x.2 : ℤ) :=
    fun x _ => by rw [genFun_one_coeff]
  rw [Finset.sum_congr rfl hterm] at hc
  have hpent_le : ∀ k : ℤ, pentagonal k ≤ n → k ∈ Finset.Icc (-18 : ℤ) 18 := by
    intro k hk
    rw [Finset.mem_Icc]
    have h2 := two_mul_natCast_pentagonal k
    have hkn : (pentagonal k : ℤ) ≤ 498 := by omega
    have hbound : k * (3 * k - 1) ≤ 996 := by linarith
    constructor <;> nlinarith
  have hsum_pent :
      (∑ x ∈ HasAntidiagonal.antidiagonal n, (PowerSeries.pentagonalSeries ℤ).coeff x.1 * (P x.2 : ℤ)) =
      ∑ k ∈ Finset.Icc (-18 : ℤ) 18,
        if pentagonal k ≤ n then (Int.negOnePow k : ℤ) * (P (n - pentagonal k) : ℤ) else 0 := by
    rw [← Finset.sum_filter_ne_zero]
    symm
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun k _ => (pentagonal k, n - pentagonal k)) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter] at hk ⊢
      have hk_le : pentagonal k ≤ n := hk.2
      refine ⟨by simpa using Nat.add_sub_of_le hk_le, ?_⟩
      rw [PowerSeries.coeff_pentagonalSeries_pentagonal, Int.cast_id]
      have hPpos : 0 < P (n - pentagonal k) := by
        unfold P
        exact Fintype.card_pos_iff.mpr ⟨Nat.Partition.indiscrete _⟩
      exact mul_ne_zero (Units.ne_zero _) (by positivity)
    · intro k₁ _ k₂ _ heq
      exact pentagonal_injective (congr_arg Prod.fst heq)
    · intro x hx
      simp only [Finset.mem_filter] at hx
      have hsum : x.1 + x.2 = n := by simpa using hx.1
      have hne0 : (PowerSeries.pentagonalSeries ℤ).coeff x.1 ≠ 0 := left_ne_zero_of_mul hx.2
      have hmem_range : x.1 ∈ Set.range pentagonal := by
        by_contra hnot
        exact hne0 (PowerSeries.coeff_pentagonalSeries_eq_zero ℤ hnot)
      obtain ⟨k, hk⟩ := hmem_range
      refine ⟨k, ?_, ?_⟩
      · simp only [Finset.mem_filter]
        exact ⟨hpent_le k (by omega), by omega⟩
      · ext <;> dsimp only <;> omega
    · intro k _
      dsimp only
      rw [PowerSeries.coeff_pentagonalSeries_pentagonal, Int.cast_id]
  rw [hsum_pent] at hc
  have hsplit :
      (∑ k ∈ Finset.Icc (-18 : ℤ) 18,
        if pentagonal k ≤ n then (Int.negOnePow k : ℤ) * (P (n - pentagonal k) : ℤ) else 0) =
      (P n : ℤ) +
      ∑ k ∈ Finset.Icc (1 : ℕ) 18,
        ((if pentagonal (k : ℤ) ≤ n then (Int.negOnePow (k : ℤ) : ℤ) * (P (n - pentagonal (k : ℤ)) : ℤ) else 0) +
         (if pentagonal (-(k : ℤ)) ≤ n then (Int.negOnePow (-(k : ℤ)) : ℤ) * (P (n - pentagonal (-(k : ℤ))) : ℤ) else 0)) := by
    have hIcc : Finset.Icc (-18 : ℤ) 18 =
        insert (0 : ℤ) ((Finset.Icc 1 18).image (fun k : ℕ => (k : ℤ)) ∪
          (Finset.Icc 1 18).image (fun k : ℕ => -(k : ℤ))) := by
      decide
    rw [hIcc, Finset.sum_insert (by decide)]
    have h0 : pentagonal (0 : ℤ) = 0 := by decide
    rw [h0, if_pos (Nat.zero_le n), Nat.sub_zero]
    simp only [Int.negOnePow_zero, Units.val_one, one_mul]
    congr 1
    have hdisj : Disjoint ((Finset.Icc 1 18).image (fun k : ℕ => (k : ℤ)))
        ((Finset.Icc 1 18).image (fun k : ℕ => -(k : ℤ))) := by decide
    have hsum1 : (∑ x ∈ (Finset.Icc (1 : ℕ) 18).image (fun k : ℕ => (k : ℤ)),
        if pentagonal x ≤ n then (Int.negOnePow x : ℤ) * (P (n - pentagonal x) : ℤ) else 0) =
        ∑ k ∈ Finset.Icc (1 : ℕ) 18,
        if pentagonal (k : ℤ) ≤ n then (Int.negOnePow (k : ℤ) : ℤ) * (P (n - pentagonal (k : ℤ)) : ℤ) else 0 :=
      Finset.sum_image (by intro a _ b _ h; exact Int.ofNat.inj h)
    have hsum2 : (∑ x ∈ (Finset.Icc (1 : ℕ) 18).image (fun k : ℕ => -(k : ℤ)),
        if pentagonal x ≤ n then (Int.negOnePow x : ℤ) * (P (n - pentagonal x) : ℤ) else 0) =
        ∑ k ∈ Finset.Icc (1 : ℕ) 18,
        if pentagonal (-(k : ℤ)) ≤ n then (Int.negOnePow (-(k : ℤ)) : ℤ) * (P (n - pentagonal (-(k : ℤ))) : ℤ) else 0 :=
      Finset.sum_image (by intro a _ b _ h; exact Int.ofNat.inj (neg_inj.mp h))
    rw [Finset.sum_union hdisj, hsum1, hsum2, ← Finset.sum_add_distrib]
  rw [hsplit] at hc
  have hterm_eq : ∀ k ∈ Finset.Icc (1 : ℕ) 18,
      ((if pentagonal (k : ℤ) ≤ n then (Int.negOnePow (k : ℤ) : ℤ) * (P (n - pentagonal (k : ℤ)) : ℤ) else 0) +
       (if pentagonal (-(k : ℤ)) ≤ n then (Int.negOnePow (-(k : ℤ)) : ℤ) * (P (n - pentagonal (-(k : ℤ))) : ℤ) else 0)) =
      -((if k % 2 = 1 then (1 : ℤ) else -1) *
        ((if k * (3 * k - 1) / 2 ≤ n then (P (n - k * (3 * k - 1) / 2) : ℤ) else 0) +
         (if k * (3 * k + 1) / 2 ≤ n then (P (n - k * (3 * k + 1) / 2) : ℤ) else 0))) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk18 : k ≤ 18 := (Finset.mem_Icc.mp hk).2
    have hp1 : pentagonal (k : ℤ) = k * (3 * k - 1) / 2 := by
      have h2 := two_mul_natCast_pentagonal (k : ℤ)
      have hcast : ((k * (3 * k - 1) : ℕ) : ℤ) = (k : ℤ) * (3 * (k : ℤ) - 1) := by
        have : 1 ≤ 3 * k := by omega
        push_cast [Nat.cast_sub this]; ring
      omega
    have hp2 : pentagonal (-(k : ℤ)) = k * (3 * k + 1) / 2 := by
      have h2 := two_mul_natCast_pentagonal_neg (k : ℤ)
      have hcast : ((k * (3 * k + 1) : ℕ) : ℤ) = (k : ℤ) * (3 * (k : ℤ) + 1) := by
        push_cast; ring
      omega
    have hsign : (Int.negOnePow (k : ℤ) : ℤ) = -(if k % 2 = 1 then (1 : ℤ) else -1) := by
      interval_cases k <;> decide
    have hsign_neg : (Int.negOnePow (-(k : ℤ)) : ℤ) = (Int.negOnePow (k : ℤ) : ℤ) := by
      rw [Int.negOnePow_neg]
    rw [hp1, hp2, hsign_neg, hsign]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm_eq, Finset.sum_neg_distrib] at hc
  linarith

/-! ### Part 2: Verified 2-level table of `P(0..498)` (25 chunks × 20 entries) -/

private def pTable : Array (Array ℕ) := #[
  #[1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490],
  #[627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185],
  #[37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820],
  #[966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205, 5392783, 6185689, 7089500, 8118264, 9289091, 10619863, 12132164, 13848650],
  #[15796476, 18004327, 20506255, 23338469, 26543660, 30167357, 34262962, 38887673, 44108109, 49995925, 56634173, 64112359, 72533807, 82010177, 92669720, 104651419, 118114304, 133230930, 150198136, 169229875],
  #[190569292, 214481126, 241265379, 271248950, 304801365, 342325709, 384276336, 431149389, 483502844, 541946240, 607163746, 679903203, 761002156, 851376628, 952050665, 1064144451, 1188908248, 1327710076, 1482074143, 1653668665],
  #[1844349560, 2056148051, 2291320912, 2552338241, 2841940500, 3163127352, 3519222692, 3913864295, 4351078600, 4835271870, 5371315400, 5964539504, 6620830889, 7346629512, 8149040695, 9035836076, 10015581680, 11097645016, 12292341831, 13610949895],
  #[15065878135, 16670689208, 18440293320, 20390982757, 22540654445, 24908858009, 27517052599, 30388671978, 33549419497, 37027355200, 40853235313, 45060624582, 49686288421, 54770336324, 60356673280, 66493182097, 73232243759, 80630964769, 88751778802, 97662728555],
  #[107438159466, 118159068427, 129913904637, 142798995930, 156919475295, 172389800255, 189334822579, 207890420102, 228204732751, 250438925115, 274768617130, 301384802048, 330495499613, 362326859895, 397125074750, 435157697830, 476715857290, 522115831195, 571701605655, 625846753120],
  #[684957390936, 749474411781, 819876908323, 896684817527, 980462880430, 1071823774337, 1171432692373, 1280011042268, 1398341745571, 1527273599625, 1667727404093, 1820701100652, 1987276856363, 2168627105469, 2366022741845, 2580840212973, 2814570987591, 3068829878530, 3345365983698, 3646072432125],
  #[3972999029388, 4328363658647, 4714566886083, 5134205287973, 5590088317495, 6085253859260, 6622987708040, 7206841706490, 7840656226137, 8528581302375, 9275102575355, 10085065885767, 10963707205259, 11916681236278, 12950095925895, 14070545699287, 15285151248481, 16601598107914, 18028182516671, 19573856161145],
  #[21248279009367, 23061871173849, 25025873760111, 27152408925615, 29454549941750, 31946390696157, 34643126322519, 37561133582570, 40718063627362, 44132934884255, 47826239745920, 51820051838712, 56138148670947, 60806135438329, 65851585970275, 71304185514919, 77195892663512, 83561103925871, 90436839668817, 97862933703585],
  #[105882246722733, 114540884553038, 123888443077259, 133978259344888, 144867692496445, 156618412527946, 169296722391554, 182973889854026, 197726516681672, 213636919820625, 230793554364681, 249291451168559, 269232701252579, 290726957916112, 313891991306665, 338854264248680, 365749566870782, 394723676655357, 425933084409356, 459545750448675],
  #[495741934760846, 534715062908609, 576672674947168, 621837416509615, 670448123060170, 722760953690372, 779050629562167, 839611730366814, 904760108316360, 974834369944625, 1050197489931117, 1131238503938606, 1218374349844333, 1312051800816215, 1412749565173450, 1520980492851175, 1637293969337171, 1762278433057269, 1896564103591584, 2040825852575075],
  #[2195786311682516, 2362219145337711, 2540952590045698, 2732873183547535, 2938929793929555, 3160137867148997, 3397584011986773, 3652430836071053, 3925922161489422, 4219388528587095, 4534253126900886, 4872038056472084, 5234371069753672, 5622992691950605, 6039763882095515, 6486674127079088, 6965850144195831, 7479565078510584, 8030248384943040, 8620496275465025],
  #[9253082936723602, 9930972392403501, 10657331232548839, 11435542077822104, 12269218019229465, 13162217895057704, 14118662665280005, 15142952738857194, 16239786535829663, 17414180133147295, 18671488299600364, 20017426762576945, 21458096037352891, 23000006655487337, 24650106150830490, 26415807633566326, 28305020340996003, 30326181989842964, 32488293351466654, 34800954869440830],
  #[37274405776748077, 39919565526999991, 42748078035954696, 45772358543578028, 49005643635237875, 52462044228828641, 56156602112874289, 60105349839666544, 64325374609114550, 68834885946073850, 73653287861850339, 78801255302666615, 84300815636225119, 90175434980549623, 96450110192202760, 103151466321735325, 110307860425292772, 117949491546113972, 126108517833796355, 134819180623301520],
  #[144117936527873832, 154043597379576030, 164637479165761044, 175943559810422753, 188008647052292980, 200882556287683159, 214618299743286299, 229272286871217150, 244904537455382406, 261578907351144125, 279363328483702152, 298330063062758076, 318555973788329084, 340122810048577428, 363117512048110005, 387632532919029223, 413766180933342362, 441622981929358437, 471314064268398780, 502957566506000020],
  #[536679070310691121, 572612058898037559, 610898403751884101, 651688879997206959, 695143713458946040, 741433159884081684, 790738119649411319, 843250788562528427, 899175348396088349, 958728697912338045, 1022141228367345362, 1089657644424399782, 1161537834849962850, 1238057794119125085, 1319510599727473500, 1406207446561484054, 1498478743590581081, 1596675274490756791, 1701169427975813525, 1812356499739472950],
  #[1930656072350465812, 2056513475336633805, 2190401332423765131, 2332821198543892336, 2484305294265418180, 2645418340688763701, 2816759503217942792, 2998964447736452194, 3192707518433532826, 3398704041358160275, 3617712763867604423, 3850538434667429186, 4098034535626594791, 4361106170762284114, 4640713124699623515, 4937873096788191655, 5253665124416975163, 5589233202595404488, 5945790114707874597, 6324621482504294325],
  #[6727090051741041926, 7154640222653942321, 7608802843339879269, 8091200276484465581, 8603551759348655060, 9147679068859117602, 9725512513742021729, 10339097267123947241, 10990600063775926994, 11682316277192317780, 12416677403151190382, 13196258966925435702, 14023788883518847344, 14902156290309948968, 15834420884488187770, 16823822787139235544, 17873792969689876004, 18987964267331664557, 20170183018805933659, 21424521360255636320],
  #[22755290216580025259, 24167053021441363961, 25664640213837714846, 27253164546230421739, 28938037257084798150, 30724985147095051099, 32620068617410232189, 34629700713903575934, 36760667241831527309, 39020148000237259665, 41415739207102358378, 43955477170518116534, 46647863284229267991, 49501890409405150715, 52527070729108240605, 55733465144636286656, 59131714309169618645, 62733071376043079215, 66549436566966297367, 70593393646562135510],
  #[74878248419470886233, 79418069346443402240, 84227730407729499781, 89322956321353645667, 94720370257893471820, 100437544171752847604, 106493051905239118581, 112906525199196103354, 119698712782720205954, 126891542690981418000, 134508188001572923840, 142573136155347404229, 151112262071917313678, 160152905244553715585, 169723951046458040965, 179855916453958267598, 190581040442651931034, 201933379285114688629, 213948907032733069132, 226665621435831345565],
  #[240123655613925192081, 254365395758574199975, 269435605212954994471, 285381555241961986287, 302253162872576636605, 320103136152993290544, 338987127249525432549, 358963893768162876613, 380095468763120598477, 402447339861711475160, 426088638015652413417, 451092336355096099864, 477535459708164115593, 505499305314204629558, 535069675351607262125, 566337121865805599675, 599397204782301852926, 634350763653787028583, 671304203896731807232, 710369798236628238005],
  #[751666004194993125591, 795317798414758232180, 841457028742823649455, 890222784951928088294, 941761789114997698055, 996228806608573411012, 1053787078862455346513, 1114608778936426484248, 1178875491155735802646, 1246778716001272919665, 1318520401612270233223, 1394313503224447816939, 1474382572040363953132, 1558964374994977806173, 1648308547066172438760, 1742678277747760981187, 1842351033503159891466, 1947619317987658064007, 2058791472042884901563, 0]
]

private def pGet (n : ℕ) : ℕ := (pTable[n / 20]!)[n % 20]!

private def pentStep (n : ℕ) : ℤ :=
  (List.range 18).foldl (fun acc i =>
    let k := i + 1
    let g1 := k * (3 * k - 1) / 2
    let g2 := k * (3 * k + 1) / 2
    let s : ℤ := if k % 2 = 1 then 1 else -1
    let t1 : ℤ := if g1 ≤ n then (pGet (n - g1) : ℤ) else 0
    let t2 : ℤ := if g2 ≤ n then (pGet (n - g2) : ℤ) else 0
    acc + s * (t1 + t2)) 0

private def checkPChunk (a : ℕ) : Bool :=
  (List.range 20).all (fun b =>
    let n := 20 * a + b
    n == 0 || n == 499 || ((pGet n : ℤ) == pentStep n))

private lemma pGet_zero : pGet 0 = 1 := by decide
private lemma checkPChunk_0 : checkPChunk 0 = true := by decide
private lemma checkPChunk_1 : checkPChunk 1 = true := by decide
private lemma checkPChunk_2 : checkPChunk 2 = true := by decide
private lemma checkPChunk_3 : checkPChunk 3 = true := by decide
private lemma checkPChunk_4 : checkPChunk 4 = true := by decide
private lemma checkPChunk_5 : checkPChunk 5 = true := by decide
private lemma checkPChunk_6 : checkPChunk 6 = true := by decide
private lemma checkPChunk_7 : checkPChunk 7 = true := by decide
private lemma checkPChunk_8 : checkPChunk 8 = true := by decide
private lemma checkPChunk_9 : checkPChunk 9 = true := by decide
private lemma checkPChunk_10 : checkPChunk 10 = true := by decide
private lemma checkPChunk_11 : checkPChunk 11 = true := by decide
private lemma checkPChunk_12 : checkPChunk 12 = true := by decide
private lemma checkPChunk_13 : checkPChunk 13 = true := by decide
private lemma checkPChunk_14 : checkPChunk 14 = true := by decide
private lemma checkPChunk_15 : checkPChunk 15 = true := by decide
private lemma checkPChunk_16 : checkPChunk 16 = true := by decide
private lemma checkPChunk_17 : checkPChunk 17 = true := by decide
private lemma checkPChunk_18 : checkPChunk 18 = true := by decide
private lemma checkPChunk_19 : checkPChunk 19 = true := by decide
private lemma checkPChunk_20 : checkPChunk 20 = true := by decide
private lemma checkPChunk_21 : checkPChunk 21 = true := by decide
private lemma checkPChunk_22 : checkPChunk 22 = true := by decide
private lemma checkPChunk_23 : checkPChunk 23 = true := by decide
private lemma checkPChunk_24 : checkPChunk 24 = true := by decide

private lemma checkPChunk_all (a : ℕ) (ha : a < 25) : checkPChunk a = true := by
  interval_cases a
  · exact checkPChunk_0
  · exact checkPChunk_1
  · exact checkPChunk_2
  · exact checkPChunk_3
  · exact checkPChunk_4
  · exact checkPChunk_5
  · exact checkPChunk_6
  · exact checkPChunk_7
  · exact checkPChunk_8
  · exact checkPChunk_9
  · exact checkPChunk_10
  · exact checkPChunk_11
  · exact checkPChunk_12
  · exact checkPChunk_13
  · exact checkPChunk_14
  · exact checkPChunk_15
  · exact checkPChunk_16
  · exact checkPChunk_17
  · exact checkPChunk_18
  · exact checkPChunk_19
  · exact checkPChunk_20
  · exact checkPChunk_21
  · exact checkPChunk_22
  · exact checkPChunk_23
  · exact checkPChunk_24

private lemma pentStep_eq_sum (n : ℕ) :
    pentStep n =
      ∑ k ∈ Finset.Icc 1 18,
        (if k % 2 = 1 then (1 : ℤ) else -1) *
          ((if k * (3 * k - 1) / 2 ≤ n then (pGet (n - k * (3 * k - 1) / 2) : ℤ) else 0) +
           (if k * (3 * k + 1) / 2 ≤ n then (pGet (n - k * (3 * k + 1) / 2) : ℤ) else 0)) := by
  let f : ℕ → ℤ := fun k =>
    (if k % 2 = 1 then (1 : ℤ) else -1) *
      ((if k * (3 * k - 1) / 2 ≤ n then (pGet (n - k * (3 * k - 1) / 2) : ℤ) else 0) +
       (if k * (3 * k + 1) / 2 ≤ n then (pGet (n - k * (3 * k + 1) / 2) : ℤ) else 0))
  have hfold : ∀ (L : List ℕ) (init : ℤ),
      L.foldl (fun acc i => acc + f (i + 1)) init = init + (L.map (fun i => f (i + 1))).sum := by
    intro L
    induction L with
    | nil => intro init; simp
    | cons a t ih => intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; ring
  change (List.range 18).foldl (fun acc i => acc + f (i + 1)) 0 = ∑ k ∈ Finset.Icc 1 18, f k
  rw [hfold, zero_add]
  have hIcc : Finset.Icc 1 18 = ((List.range 18).map (· + 1)).toFinset := by decide
  rw [hIcc, List.sum_toFinset _ (by decide), List.map_map]
  rfl

private lemma P_eq_pGet (n : ℕ) (hn : n ≤ 498) : P n = pGet n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      rw [pGet_zero]
      unfold P
      have huniq : Unique (Nat.Partition 0) :=
        ⟨⟨Nat.Partition.indiscrete 0⟩, fun p => by
          have hemp : p.parts = 0 := Multiset.sum_eq_zero_iff.mp p.parts_sum |> fun h =>
            Multiset.eq_zero_iff_forall_notMem.mpr fun a ha => (p.parts_pos ha).ne' (h a ha)
          ext
          rw [hemp]
          simp [Nat.Partition.indiscrete]⟩
      exact Fintype.card_unique
    | succ m =>
      have hrec := P_pentagonal_recurrence (m + 1) (by omega) hn
      have hchunk := checkPChunk_all ((m + 1) / 20) (by omega)
      unfold checkPChunk at hchunk
      have hstep0 := List.all_eq_true.mp hchunk ((m + 1) % 20) (List.mem_range.mpr (by omega))
      rw [show 20 * ((m + 1) / 20) + (m + 1) % 20 = m + 1 by omega] at hstep0
      simp only [Bool.or_eq_true, beq_iff_eq] at hstep0
      have hstep : (pGet (m + 1) : ℤ) = pentStep (m + 1) := by
        rcases hstep0 with (h | h) | h
        · omega
        · omega
        · exact h
      rw [pentStep_eq_sum] at hstep
      have heq_sum :
          (∑ k ∈ Finset.Icc 1 18,
            (if k % 2 = 1 then (1 : ℤ) else -1) *
              ((if k * (3 * k - 1) / 2 ≤ m + 1 then (P (m + 1 - k * (3 * k - 1) / 2) : ℤ) else 0) +
               (if k * (3 * k + 1) / 2 ≤ m + 1 then (P (m + 1 - k * (3 * k + 1) / 2) : ℤ) else 0))) =
          ∑ k ∈ Finset.Icc 1 18,
            (if k % 2 = 1 then (1 : ℤ) else -1) *
              ((if k * (3 * k - 1) / 2 ≤ m + 1 then (pGet (m + 1 - k * (3 * k - 1) / 2) : ℤ) else 0) +
               (if k * (3 * k + 1) / 2 ≤ m + 1 then (pGet (m + 1 - k * (3 * k + 1) / 2) : ℤ) else 0)) := by
        refine Finset.sum_congr rfl (fun k hk => ?_)
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hg1 : 1 ≤ k * (3 * k - 1) / 2 := by
          have : 2 ≤ k * (3 * k - 1) :=
            le_trans (show 2 = 1 * 2 by rfl).le (Nat.mul_le_mul hk1 (by omega))
          omega
        have hg2 : 1 ≤ k * (3 * k + 1) / 2 := by
          have : 2 ≤ k * (3 * k + 1) :=
            le_trans (show 2 = 1 * 2 by rfl).le (Nat.mul_le_mul hk1 (by omega))
          omega
        congr 1
        congr 1
        · split_ifs with h
          · rw [ih (m + 1 - k * (3 * k - 1) / 2) (by omega) (by omega)]
          · rfl
        · split_ifs with h
          · rw [ih (m + 1 - k * (3 * k + 1) / 2) (by omega) (by omega)]
          · rfl
      rw [heq_sum, ← hstep] at hrec
      exact Int.ofNat.inj hrec

/-! ### Part 3: Chunked modular exponentiation and Pratt primality certificates -/

private def mulBit (acc base bit m : ℕ) : ℕ :=
  if bit = 1 then (acc * base) % m else acc

private lemma mulBit_lt (acc base bit m : ℕ) (hacc : acc < m) (hm : 0 < m) :
    mulBit acc base bit m < m := by
  unfold mulBit; split_ifs; exact Nat.mod_lt _ hm; exact hacc

private lemma mulBit_cast (acc base bit m : ℕ) :
    (mulBit acc base bit m : ZMod m) =
      (acc : ZMod m) * (base : ZMod m) ^ (if bit = 1 then 1 else 0) := by
  unfold mulBit
  split_ifs <;> simp [ZMod.natCast_mod]

private def powMod16 : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | k + 1, a, e, m =>
    if e = 0 then 1 % m
    else
      let q := powMod16 k a (e / 16) m
      let q2 := (q * q) % m
      let q4 := (q2 * q2) % m
      let q8 := (q4 * q4) % m
      let q16 := (q8 * q8) % m
      let r := e % 16
      let a1 := a % m
      let a2 := (a1 * a1) % m
      let a4 := (a2 * a2) % m
      let a8 := (a4 * a4) % m
      let p1 := mulBit q16 a1 (r % 2) m
      let p2 := mulBit p1 a2 ((r / 2) % 2) m
      let p4 := mulBit p2 a4 ((r / 4) % 2) m
      mulBit p4 a8 ((r / 8) % 2) m

private lemma powMod16_lt (k a e m : ℕ) (hm : 0 < m) : powMod16 k a e m < m := by
  cases k with
  | zero => exact Nat.mod_lt _ hm
  | succ k =>
    unfold powMod16
    split_ifs
    · exact Nat.mod_lt _ hm
    · exact mulBit_lt _ _ _ _ (mulBit_lt _ _ _ _ (mulBit_lt _ _ _ _
        (mulBit_lt _ _ _ _ (Nat.mod_lt _ hm) hm) hm) hm) hm

private lemma powMod16_cast (k : ℕ) :
    ∀ a e m : ℕ, e < 16 ^ k → (powMod16 k a e m : ZMod m) = (a : ZMod m) ^ e := by
  induction k with
  | zero =>
    intro a e m he
    have he0 : e = 0 := by omega
    subst he0; simp [powMod16]
  | succ k ih =>
    intro a e m he
    unfold powMod16
    by_cases he0 : e = 0
    · subst he0; simp
    · rw [if_neg he0]
      have hdiv : e / 16 < 16 ^ k := by
        rw [pow_succ'] at he; omega
      have hq := ih a (e / 16) m hdiv
      dsimp only
      rw [mulBit_cast, mulBit_cast, mulBit_cast, mulBit_cast]
      simp only [ZMod.natCast_mod, Nat.cast_mul, hq]
      set x : ZMod m := (a : ZMod m)
      have hx2 : x * x = x ^ 2 := by ring
      have hq16 : ((((x ^ (e / 16) * x ^ (e / 16)) * (x ^ (e / 16) * x ^ (e / 16))) *
          ((x ^ (e / 16) * x ^ (e / 16)) * (x ^ (e / 16) * x ^ (e / 16)))) *
          (((x ^ (e / 16) * x ^ (e / 16)) * (x ^ (e / 16) * x ^ (e / 16))) *
          ((x ^ (e / 16) * x ^ (e / 16)) * (x ^ (e / 16) * x ^ (e / 16))))) =
          x ^ (16 * (e / 16)) := by
        rw [show 16 * (e / 16) = (e / 16) * 16 by ring, pow_mul]; ring
      rw [hq16]
      have ha2 : x * x = x ^ 2 := hx2
      have ha4 : (x * x) * (x * x) = x ^ 4 := by ring
      have ha8 : ((x * x) * (x * x)) * ((x * x) * (x * x)) = x ^ 8 := by ring
      rw [ha8, ha4, ha2]
      simp only [← pow_mul, ← pow_add]
      congr 1
      have hr : e % 16 < 16 := Nat.mod_lt e (by omega)
      set r := e % 16
      have hbits : (if r % 2 = 1 then 1 else 0) + 2 * (if r / 2 % 2 = 1 then 1 else 0) +
          4 * (if r / 4 % 2 = 1 then 1 else 0) + 8 * (if r / 8 % 2 = 1 then 1 else 0) = r := by
        interval_cases r <;> decide
      omega

private def sq6 (x m : ℕ) : ℕ :=
  let x := (x * x) % m
  let x := (x * x) % m
  let x := (x * x) % m
  let x := (x * x) % m
  let x := (x * x) % m
  (x * x) % m

private lemma sq6_cast (x m : ℕ) : (sq6 x m : ZMod m) = (x : ZMod m) ^ 64 := by
  unfold sq6
  simp only [ZMod.natCast_mod, Nat.cast_mul]
  ring

private def sq24 (x m : ℕ) : ℕ :=
  sq6 (sq6 (sq6 (sq6 x m) m) m) m

private lemma sq24_cast (x m : ℕ) : (sq24 x m : ZMod m) = (x : ZMod m) ^ (2 ^ 24) := by
  unfold sq24
  rw [sq6_cast, sq6_cast, sq6_cast, sq6_cast, ← pow_mul, ← pow_mul, ← pow_mul]
  congr 1

private lemma zmod_pow_split3 (a e m e2 e1 e0 r2 r2s r1 r1s r0 : ℕ)
    (he : e = (2 ^ 24 * 2 ^ 24) * e2 + 2 ^ 24 * e1 + e0)
    (he2 : e2 < 16 ^ 6) (he1 : e1 < 16 ^ 6) (he0 : e0 < 16 ^ 6)
    (h2 : powMod16 6 a e2 m = r2)
    (h2s : sq24 r2 m = r2s)
    (h1 : powMod16 6 a e1 m = r1)
    (h1s : sq24 ((r2s * r1) % m) m = r1s)
    (h0 : powMod16 6 a e0 m = r0) :
    (a : ZMod m) ^ e = (((r1s * r0) % m : ℕ) : ZMod m) := by
  have c2 : (a : ZMod m) ^ e2 = (r2 : ZMod m) := by rw [← h2, powMod16_cast 6 a e2 m he2]
  have c2s : (r2 : ZMod m) ^ (2 ^ 24) = (r2s : ZMod m) := by rw [← h2s, sq24_cast]
  have c1 : (a : ZMod m) ^ e1 = (r1 : ZMod m) := by rw [← h1, powMod16_cast 6 a e1 m he1]
  have c1s : ((r2s : ZMod m) * (r1 : ZMod m)) ^ (2 ^ 24) = (r1s : ZMod m) := by
    rw [← h1s, sq24_cast, ZMod.natCast_mod, Nat.cast_mul]
  have c0 : (a : ZMod m) ^ e0 = (r0 : ZMod m) := by rw [← h0, powMod16_cast 6 a e0 m he0]
  generalize (2 ^ 24 : ℕ) = B at he c2s c1s
  rw [he, ZMod.natCast_mod, Nat.cast_mul, ← c0, ← c1s, ← c1, ← c2s, ← c2,
    ← pow_mul, ← pow_add, ← pow_mul, ← pow_add]
  exact congrArg ((a : ZMod m) ^ ·) (by ring)

private lemma zmod_pow_eq_one_split3 (a e m e2 e1 e0 r2 r2s r1 r1s r0 : ℕ)
    (he : e = (2 ^ 24 * 2 ^ 24) * e2 + 2 ^ 24 * e1 + e0)
    (he2 : e2 < 16 ^ 6) (he1 : e1 < 16 ^ 6) (he0 : e0 < 16 ^ 6)
    (h2 : powMod16 6 a e2 m = r2)
    (h2s : sq24 r2 m = r2s)
    (h1 : powMod16 6 a e1 m = r1)
    (h1s : sq24 ((r2s * r1) % m) m = r1s)
    (h0 : powMod16 6 a e0 m = r0)
    (hres : (r1s * r0) % m = 1) :
    (a : ZMod m) ^ e = 1 := by
  rw [zmod_pow_split3 a e m e2 e1 e0 r2 r2s r1 r1s r0 he he2 he1 he0 h2 h2s h1 h1s h0, hres]
  simp

private lemma zmod_pow_ne_one_split3 (a e m e2 e1 e0 r2 r2s r1 r1s r0 res : ℕ)
    (hm : 2 ≤ m)
    (he : e = (2 ^ 24 * 2 ^ 24) * e2 + 2 ^ 24 * e1 + e0)
    (he2 : e2 < 16 ^ 6) (he1 : e1 < 16 ^ 6) (he0 : e0 < 16 ^ 6)
    (h2 : powMod16 6 a e2 m = r2)
    (h2s : sq24 r2 m = r2s)
    (h1 : powMod16 6 a e1 m = r1)
    (h1s : sq24 ((r2s * r1) % m) m = r1s)
    (h0 : powMod16 6 a e0 m = r0)
    (hres : (r1s * r0) % m = res)
    (hlt : res < m) (hne : res ≠ 1) :
    (a : ZMod m) ^ e ≠ 1 := by
  have : NeZero m := ⟨by omega⟩
  have : Fact (1 < m) := ⟨by omega⟩
  rw [zmod_pow_split3 a e m e2 e1 e0 r2 r2s r1 r1s r0 he he2 he1 he0 h2 h2s h1 h1s h0, hres]
  intro h1'
  have hval := congr_arg ZMod.val h1'
  rw [ZMod.val_natCast_of_lt hlt, ZMod.val_one] at hval
  exact hne hval

private lemma prime_of_pratt_small (p a : ℕ) (qs : List ℕ) (hp : 2 ≤ p) (hfuel : p - 1 < 16 ^ 10)
    (hprod : ∀ q : ℕ, q.Prime → q ∣ p - 1 → q ∈ qs)
    (hpow1 : powMod16 10 a (p - 1) p = 1)
    (hpow_ne : ∀ q ∈ qs, powMod16 10 a ((p - 1) / q) p ≠ 1) : p.Prime := by
  have : NeZero p := ⟨by omega⟩
  have : Fact (1 < p) := ⟨by omega⟩
  apply lucas_primality p (a : ZMod p)
  · rw [← powMod16_cast 10 a (p - 1) p hfuel, hpow1]; simp
  · intro q hq hdvd h1
    have hmem := hprod q hq hdvd
    have hdiv_lt : (p - 1) / q < 16 ^ 10 := lt_of_le_of_lt (Nat.div_le_self _ _) hfuel
    rw [← powMod16_cast 10 a ((p - 1) / q) p hdiv_lt] at h1
    have hlt := powMod16_lt 10 a ((p - 1) / q) p (by omega)
    have hval := congr_arg ZMod.val h1
    rw [ZMod.val_natCast_of_lt hlt, ZMod.val_one] at hval
    exact hpow_ne q hmem hval

private lemma dvd_prime_list_aux {qs : List ℕ}
    (hprime : ∀ r ∈ qs, r.Prime) {q : ℕ} (hq : q.Prime) (hdvd : q ∣ qs.prod) : q ∈ qs := by
  induction qs with
  | nil => simp at hdvd; exact absurd hdvd hq.ne_one
  | cons r rs ih =>
    rw [List.prod_cons] at hdvd
    rcases hq.dvd_mul.mp hdvd with hqr | hqrs
    · have : q = r := (Nat.prime_dvd_prime_iff_eq hq (hprime r List.mem_cons_self)).mp hqr
      subst this; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih (fun x hx => hprime x (List.mem_cons_of_mem _ hx)) hqrs)

private lemma dvd_prime_list {n : ℕ} {qs : List ℕ} (h : n = qs.prod)
    (hprime : ∀ r ∈ qs, r.Prime) {q : ℕ} (hq : q.Prime) (hdvd : q ∣ n) : q ∈ qs := by
  rw [h] at hdvd
  exact dvd_prime_list_aux hprime hq hdvd

private lemma prime_357377 : Nat.Prime 357377 := by
  apply prime_of_pratt_small 357377 3 [2, 349] (by omega) (by decide)
  · intro q hq hdvd
    have hm := dvd_prime_list (qs := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 349]) (by decide)
      (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> norm_num) hq hdvd
    simp at hm ⊢; exact hm
  · decide
  · decide

private lemma prime_7935913663 : Nat.Prime 7935913663 := by
  apply prime_of_pratt_small 7935913663 3 [2, 3, 3701, 357377] (by omega) (by decide)
  · intro q hq hdvd
    exact dvd_prime_list (qs := [2, 3, 3701, 357377]) (by decide)
      (by intro r hr; simp at hr
          rcases hr with rfl | rfl | rfl | rfl
          · norm_num
          · norm_num
          · norm_num
          · exact prime_357377) hq hdvd
  · decide
  · decide

private lemma prime_190461927913 : Nat.Prime 190461927913 := by
  apply prime_of_pratt_small 190461927913 5 [2, 3, 7935913663] (by omega) (by decide)
  · intro q hq hdvd
    have hm := dvd_prime_list (qs := [2, 2, 2, 3, 7935913663]) (by decide)
      (by intro r hr; simp at hr
          rcases hr with rfl | rfl | rfl
          · norm_num
          · norm_num
          · exact prime_7935913663) hq hdvd
    simp at hm ⊢; exact hm
  · decide
  · decide

private lemma prime_P366 : Nat.Prime 790738119649411319 := by
  apply lucas_primality 790738119649411319 (7 : ZMod 790738119649411319)
  · exact zmod_pow_eq_one_split3 7 790738119649411318 790738119649411319 2809 4464988 1065206 178764885248524343 674473585176359101 402296162103367857 540620399871267625 678305707732404223 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro q hq hdvd
    have hm := dvd_prime_list (qs := [2, 7, 11, 26959, 190461927913]) (by decide)
      (by intro r hr; simp at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl
          · norm_num
          · norm_num
          · norm_num
          · norm_num
          · exact prime_190461927913) hq hdvd
    simp at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · exact zmod_pow_ne_one_split3 7 395369059824705659 790738119649411319 1404 10621102 532603 622338921693089810 449512256571093684 725388745617371209 287143914095204233 180988026991264256 790738119649411318 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact zmod_pow_ne_one_split3 7 112962588521344474 790738119649411319 401 5431345 12135898 567209470026586740 188361148179475610 36535022539520113 462174141004211729 671552782611128043 73418717678513185 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact zmod_pow_ne_one_split3 7 71885283604491938 790738119649411319 255 6506713 13823650 97850247948161396 685044135061746874 720467244337122224 437919099113906886 282853181738212687 376765252142785475 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact zmod_pow_ne_one_split3 7 29331136898602 790738119649411319 0 1748271 16705066 1 1 465288348450673676 272528692173765517 614199215293404872 289413408749857399 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact zmod_pow_ne_one_split3 7 4151686 790738119649411319 0 0 4151686 1 1 1 1 46690691971402799 46690691971402799 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma prime_1158011 : Nat.Prime 1158011 := by
  apply prime_of_pratt_small 1158011 2 [2, 5, 7, 71, 233] (by omega) (by decide)
  · intro q hq hdvd
    exact dvd_prime_list (qs := [2, 5, 7, 71, 233]) (by decide)
      (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> norm_num) hq hdvd
  · decide
  · decide

private lemma prime_4784593081 : Nat.Prime 4784593081 := by
  apply prime_of_pratt_small 4784593081 13 [2, 3, 5, 103, 521, 743] (by omega) (by decide)
  · intro q hq hdvd
    have hm := dvd_prime_list (qs := [2, 2, 2, 3, 5, 103, 521, 743]) (by decide)
      (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) hq hdvd
    simp at hm ⊢; exact hm
  · decide
  · decide

private lemma prime_P498 : Nat.Prime 2058791472042884901563 := by
  apply lucas_primality 2058791472042884901563 (2 : ZMod 2058791472042884901563)
  · exact zmod_pow_eq_one_split3 2 2058791472042884901562 2058791472042884901563 7314296 10477783 11971258 1260662255860474551220 321887243752812450851 1973308190855479667760 1666387143532599004416 1399634442594523353936 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro q hq hdvd
    have hm := dvd_prime_list (qs := [2, 47, 59, 67, 1158011, 4784593081]) (by decide)
      (by intro r hr; simp at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
          · norm_num
          · norm_num
          · norm_num
          · norm_num
          · exact prime_1158011
          · exact prime_4784593081) hq hdvd
    simp at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    · exact zmod_pow_ne_one_split3 2 1029395736021442450781 2058791472042884901563 3657148 5238891 14374237 1679569094108155953881 1350293870860256527524 537535927327279437476 1344355502208849048458 25947138823399600133 2058791472042884901562 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact zmod_pow_ne_one_split3 2 43804073873252870246 2058791472042884901563 155623 5577362 3467366 555577078061364257446 1190015486449639725267 1172530296106115153700 1472314351352635604669 1248943510717879691777 1129468619260982536851 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact zmod_pow_ne_one_split3 2 34894770712591269518 2058791472042884901563 123971 2168106 11861646 1598254027353168432418 1323098550924676798952 171812843009116273435 747764882866910152954 2049459368134565240144 1990384339288636419859 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact zmod_pow_ne_one_split3 2 30728230926013207486 2058791472042884901563 109168 10172633 3183550 291287166855959277639 304006959154590491169 800317282342398525118 1245868799772070342537 1333008038772528195447 515984283343725491863 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact zmod_pow_ne_one_split3 2 1777868666224142 2058791472042884901563 6 5305934 5160462 64 368219675478085145386 751088713835148072850 579003603130435022278 1089955750608199206086 1545536928886466839199 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact zmod_pow_ne_one_split3 2 430296043402 2058791472042884901563 0 25647 10784650 1 1 6279477659947378557 91211577718674242719 2013078278534872320397 1597627038695331282290 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-! ### Part 4: Composite witnesses for all other `p < 500` -/

private def compWits : Array (Array (ℕ × ℕ)) := #[
  #[(0, 0), (0, 0), (0, 0), (0, 0), (2, 0), (0, 0), (2, 0), (0, 0), (2, 0), (3, 0), (2, 0), (0, 2), (2, 0), (0, 7), (2, 0), (3, 0), (2, 0), (0, 3), (2, 0), (0, 5)],
  #[(2, 0), (3, 0), (2, 0), (0, 2), (2, 0), (5, 0), (2, 0), (3, 0), (2, 0), (0, 2), (2, 0), (0, 2), (2, 0), (3, 0), (2, 0), (5, 0), (2, 0), (0, 0), (2, 0), (3, 0)],
  #[(2, 0), (0, 2), (2, 0), (0, 2), (2, 0), (3, 0), (2, 0), (0, 2), (2, 0), (7, 0), (2, 0), (3, 0), (2, 0), (0, 3), (2, 0), (5, 0), (2, 0), (3, 0), (2, 0), (0, 2)],
  #[(2, 0), (0, 17), (2, 0), (3, 0), (2, 0), (5, 0), (2, 0), (0, 2), (2, 0), (3, 0), (2, 0), (0, 2), (2, 0), (0, 11), (2, 0), (3, 0), (2, 0), (7, 0), (2, 0), (0, 2)],
  #[(2, 0), (3, 0), (2, 0), (0, 5), (2, 0), (5, 0), (2, 0), (3, 0), (2, 0), (0, 3), (2, 0), (7, 0), (2, 0), (3, 0), (2, 0), (5, 0), (2, 0), (0, 2), (2, 0), (3, 0)],
  #[(2, 0), (0, 2), (2, 0), (0, 3), (2, 0), (3, 0), (2, 0), (0, 2), (2, 0), (0, 2), (2, 0), (3, 0), (2, 0), (0, 2), (2, 0), (5, 0), (2, 0), (3, 0), (2, 0), (7, 0)],
  #[(2, 0), (11, 0), (2, 0), (3, 0), (2, 0), (5, 0), (2, 0), (0, 2), (2, 0), (3, 0), (2, 0), (0, 2), (2, 0), (7, 0), (2, 0), (3, 0), (2, 0), (0, 2), (2, 0), (0, 3)],
  #[(2, 0), (3, 0), (2, 0), (11, 0), (2, 0), (5, 0), (2, 0), (3, 0), (2, 0), (0, 11), (2, 0), (0, 11), (2, 0), (3, 0), (2, 0), (5, 0), (2, 0), (0, 463), (2, 0), (3, 0)],
  #[(2, 0), (7, 0), (2, 0), (0, 3), (2, 0), (3, 0), (2, 0), (0, 7), (2, 0), (13, 0), (2, 0), (3, 0), (2, 0), (0, 103), (2, 0), (5, 0), (2, 0), (3, 0), (2, 0), (0, 3)],
  #[(2, 0), (0, 2), (2, 0), (3, 0), (2, 0), (5, 0), (2, 0), (11, 0), (2, 0), (3, 0), (2, 0), (0, 317), (2, 0), (0, 23), (2, 0), (3, 0), (2, 0), (0, 3), (2, 0), (0, 2)],
  #[(2, 0), (3, 0), (2, 0), (7, 0), (2, 0), (5, 0), (2, 0), (3, 0), (2, 0), (11, 0), (2, 0), (0, 5), (2, 0), (3, 0), (2, 0), (5, 0), (2, 0), (7, 0), (2, 0), (3, 0)],
  #[(2, 0), (13, 0), (2, 0), (0, 3), (2, 0), (3, 0), (2, 0), (0, 3), (2, 0), (0, 2), (2, 0), (3, 0), (2, 0), (0, 3), (2, 0), (5, 0), (2, 0), (3, 0), (2, 0), (0, 3)],
  #[(2, 0), (0, 3), (2, 0), (3, 0), (2, 0), (5, 0), (2, 0), (13, 0), (2, 0), (3, 0), (2, 0), (0, 3), (2, 0), (11, 0), (2, 0), (3, 0), (2, 0), (0, 2), (2, 0), (7, 0)],
  #[(2, 0), (3, 0), (2, 0), (0, 2), (2, 0), (5, 0), (2, 0), (3, 0), (2, 0), (0, 2), (2, 0), (0, 3), (2, 0), (3, 0), (2, 0), (5, 0), (2, 0), (0, 167), (2, 0), (3, 0)],
  #[(2, 0), (0, 2), (2, 0), (0, 2), (2, 0), (3, 0), (2, 0), (7, 0), (2, 0), (17, 0), (2, 0), (3, 0), (2, 0), (0, 2), (2, 0), (5, 0), (2, 0), (3, 0), (2, 0), (13, 0)],
  #[(2, 0), (7, 0), (2, 0), (3, 0), (2, 0), (5, 0), (2, 0), (0, 5), (2, 0), (3, 0), (2, 0), (0, 2), (2, 0), (0, 7), (2, 0), (3, 0), (2, 0), (0, 3), (2, 0), (11, 0)],
  #[(2, 0), (3, 0), (2, 0), (17, 0), (2, 0), (5, 0), (2, 0), (3, 0), (2, 0), (7, 0), (2, 0), (0, 3), (2, 0), (3, 0), (2, 0), (5, 0), (2, 0), (0, 2), (2, 0), (3, 0)],
  #[(2, 0), (11, 0), (2, 0), (7, 0), (2, 0), (3, 0), (2, 0), (0, 7), (2, 0), (0, 2), (2, 0), (3, 0), (2, 0), (0, 2), (2, 0), (5, 0), (2, 0), (3, 0), (2, 0), (0, 2)],
  #[(2, 0), (19, 0), (2, 0), (3, 0), (2, 0), (5, 0), (2, 0), (0, 0), (2, 0), (3, 0), (2, 0), (7, 0), (2, 0), (0, 2), (2, 0), (3, 0), (2, 0), (13, 0), (2, 0), (0, 5)],
  #[(2, 0), (3, 0), (2, 0), (0, 3), (2, 0), (5, 0), (2, 0), (3, 0), (2, 0), (0, 2), (2, 0), (17, 0), (2, 0), (3, 0), (2, 0), (5, 0), (2, 0), (0, 3), (2, 0), (3, 0)],
  #[(2, 0), (0, 2), (2, 0), (13, 0), (2, 0), (3, 0), (2, 0), (11, 0), (2, 0), (0, 2), (2, 0), (3, 0), (2, 0), (7, 0), (2, 0), (5, 0), (2, 0), (3, 0), (2, 0), (0, 7)],
  #[(2, 0), (0, 23), (2, 0), (3, 0), (2, 0), (5, 0), (2, 0), (7, 0), (2, 0), (3, 0), (2, 0), (0, 2), (2, 0), (0, 3), (2, 0), (3, 0), (2, 0), (19, 0), (2, 0), (0, 903500267)],
  #[(2, 0), (3, 0), (2, 0), (0, 17), (2, 0), (5, 0), (2, 0), (3, 0), (2, 0), (0, 2), (2, 0), (11, 0), (2, 0), (3, 0), (2, 0), (5, 0), (2, 0), (0, 2), (2, 0), (3, 0)],
  #[(2, 0), (0, 3), (2, 0), (0, 7), (2, 0), (3, 0), (2, 0), (0, 3), (2, 0), (7, 0), (2, 0), (3, 0), (2, 0), (11, 0), (2, 0), (5, 0), (2, 0), (3, 0), (2, 0), (0, 2)],
  #[(2, 0), (13, 0), (2, 0), (3, 0), (2, 0), (5, 0), (2, 0), (0, 13), (2, 0), (3, 0), (2, 0), (0, 7), (2, 0), (17, 0), (2, 0), (3, 0), (2, 0), (7, 0), (2, 0), (0, 0)]
]

private def witGet (p : ℕ) : ℕ × ℕ := (compWits[p / 20]!)[p % 20]!

private def checkCompWits : Bool :=
  (List.range 25).all (fun a =>
    (List.range 20).all (fun b =>
      let p := 20 * a + b
      let w := witGet p
      let v := pGet (p - 1)
      p == 0 || p == 1 || p == 2 || p == 3 || p == 5 || p == 7 || p == 37 || p == 367 || p == 499 ||
      (1 < w.1 && w.1 < p && p % w.1 == 0) ||
      (1 < w.2 && w.2 < v && v % w.2 == 0)))

private lemma checkCompWits_ok : checkCompWits = true := by decide

private lemma mem_S_iff_lt_500 (p : ℕ) (hp : p < 500) :
    p ∈ S ↔ p ∈ ({3, 5, 7, 37, 367, 499} : Finset ℕ) := by
  constructor
  · intro hS
    rcases hS with ⟨hprime, hPprime⟩
    by_contra hnot
    have hne : p ≠ 3 ∧ p ≠ 5 ∧ p ≠ 7 ∧ p ≠ 37 ∧ p ≠ 367 ∧ p ≠ 499 := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      exact ⟨hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2.1, hnot.2.2.2.2.1, hnot.2.2.2.2.2⟩
    have hp2_ge : 2 ≤ p := hprime.two_le
    by_cases hp2 : p = 2
    · subst hp2
      have hP1 : P 1 = 1 := by rw [P_eq_pGet 1 (by omega)]; decide
      rw [show 2 - 1 = 1 by rfl, hP1] at hPprime
      exact Nat.not_prime_one hPprime
    · have hck := List.all_eq_true.mp checkCompWits_ok (p / 20) (List.mem_range.mpr (by omega))
      have hck2 := List.all_eq_true.mp hck (p % 20) (List.mem_range.mpr (by omega))
      rw [show 20 * (p / 20) + p % 20 = p by omega] at hck2
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hck2
      have hcases : (1 < (witGet p).1 ∧ (witGet p).1 < p ∧ p % (witGet p).1 = 0) ∨
          (1 < (witGet p).2 ∧ (witGet p).2 < pGet (p - 1) ∧ pGet (p - 1) % (witGet p).2 = 0) := by
        rcases hck2 with (((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
        · omega
        · omega
        · exact absurd h hp2
        · exact absurd h hne.1
        · exact absurd h hne.2.1
        · exact absurd h hne.2.2.1
        · exact absurd h hne.2.2.2.1
        · exact absurd h hne.2.2.2.2.1
        · exact absurd h hne.2.2.2.2.2
        · exact Or.inl ⟨h.1.1, h.1.2, h.2⟩
        · exact Or.inr ⟨h.1.1, h.1.2, h.2⟩
      rcases hcases with ⟨hd1, hdp, hmod⟩ | ⟨hd1, hdv, hmod⟩
      · have hdvd : (witGet p).1 ∣ p := Nat.dvd_of_mod_eq_zero hmod
        rcases hprime.eq_one_or_self_of_dvd _ hdvd with h1 | hself <;> omega
      · rw [P_eq_pGet (p - 1) (by omega)] at hPprime
        have hdvd : (witGet p).2 ∣ pGet (p - 1) := Nat.dvd_of_mod_eq_zero hmod
        rcases hPprime.eq_one_or_self_of_dvd _ hdvd with h1 | hself <;> omega
  · intro hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨by norm_num, ?_⟩
      rw [show 3 - 1 = 2 by rfl, P_eq_pGet 2 (by omega)]
      have : pGet 2 = 2 := by decide
      rw [this]; norm_num
    · refine ⟨by norm_num, ?_⟩
      rw [show 5 - 1 = 4 by rfl, P_eq_pGet 4 (by omega)]
      have : pGet 4 = 5 := by decide
      rw [this]; norm_num
    · refine ⟨by norm_num, ?_⟩
      rw [show 7 - 1 = 6 by rfl, P_eq_pGet 6 (by omega)]
      have : pGet 6 = 11 := by decide
      rw [this]; norm_num
    · refine ⟨by norm_num, ?_⟩
      rw [show 37 - 1 = 36 by rfl, P_eq_pGet 36 (by omega)]
      have : pGet 36 = 17977 := by decide
      rw [this]; norm_num
    · refine ⟨by norm_num, ?_⟩
      rw [show 367 - 1 = 366 by rfl, P_eq_pGet 366 (by omega)]
      have : pGet 366 = 790738119649411319 := by decide
      rw [this]; exact prime_P366
    · refine ⟨by norm_num, ?_⟩
      rw [show 499 - 1 = 498 by rfl, P_eq_pGet 498 (by omega)]
      have : pGet 498 = 2058791472042884901563 := by decide
      rw [this]; exact prime_P498

theorem OMA.solution : OMA.R_oeis_a234569_R1.H1 := by
  classical
  have h367 : 367 ∈ S := (mem_S_iff_lt_500 367 (by omega)).mpr (by decide)
  have h499 : 499 ∈ S := (mem_S_iff_lt_500 499 (by omega)).mpr (by decide)
  have hcnt367 : Nat.count (· ∈ S) 367 = 4 := by
    rw [Nat.count_eq_card_filter_range]
    have hfilt : (Finset.range 367).filter (· ∈ S) = {3, 5, 7, 37} := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hlt, hS⟩
        have hm := (mem_S_iff_lt_500 p (by omega)).mp hS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        omega
      · rintro (rfl | rfl | rfl | rfl) <;>
          exact ⟨by omega, (mem_S_iff_lt_500 _ (by omega)).mpr (by decide)⟩
    rw [hfilt]; decide
  have hcnt499 : Nat.count (· ∈ S) 499 = 5 := by
    rw [Nat.count_eq_card_filter_range]
    have hfilt : (Finset.range 499).filter (· ∈ S) = {3, 5, 7, 37, 367} := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hlt, hS⟩
        have hm := (mem_S_iff_lt_500 p (by omega)).mp hS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        omega
      · rintro (rfl | rfl | rfl | rfl | rfl) <;>
          exact ⟨by omega, (mem_S_iff_lt_500 _ (by omega)).mpr (by decide)⟩
    rw [hfilt]; decide
  constructor
  · change Nat.nth (· ∈ S) 4 = 367
    rw [← hcnt367]
    exact Nat.nth_count h367
  · change Nat.nth (· ∈ S) 5 = 499
    rw [← hcnt499]
    exact Nat.nth_count h499
