import OMAReductions.R_Erdos542_erdos_542_variants_one_add_little_o_R1_H2_R1_H1_R1

-- Credit: @trnrhx
/-! Erdős 542, prime p = 7: weighted multiples j*a (j at most 6) avoiding multiples of 7 give a sum of reciprocals at most 1 for n at least 10^6. -/
open Finset

namespace OMA.P7

lemma inv_le_log_sub {c : ℕ} (hc : 2 ≤ c) :
    (1 : ℝ) / c ≤ Real.log c - Real.log ((c : ℝ) - 1) := by
  have hc1 : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have hpos : (0 : ℝ) < (c : ℝ) - 1 := by linarith
  have hcpos : (0 : ℝ) < c := by linarith
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((c : ℝ) - 1) / c by positivity)
  rw [Real.log_div hpos.ne' hcpos.ne'] at h
  have e : ((c : ℝ) - 1) / c - 1 = -(1 / c) := by field_simp; ring
  linarith

lemma tail_le_log (m : ℕ) (_hm : 1 ≤ m) (n : ℕ) (hmn : m ≤ n) :
    ∑ c ∈ Ioc m n, (1 : ℝ) / c ≤ Real.log n - Real.log m := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [Finset.sum_Ioc_succ_top hmn]
    have h := inv_le_log_sub (c := n + 1) (by omega)
    push_cast at h ⊢
    have e : ((n : ℝ) + 1 - 1) = n := by ring
    rw [e] at h
    linarith

lemma log_succ_sub_le_inv {k : ℕ} (hk : 1 ≤ k) :
    Real.log ((k : ℝ) + 1) - Real.log k ≤ 1 / k := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((k : ℝ) + 1) / k by positivity)
  rw [Real.log_div (by linarith) hkpos.ne'] at h
  have e : ((k : ℝ) + 1) / k - 1 = 1 / k := by field_simp; ring
  linarith

lemma log_le_tail (x y : ℕ) (_hx : 1 ≤ x) (hxy : x ≤ y) :
    Real.log ((y : ℝ) + 1) - Real.log ((x : ℝ) + 1) ≤ ∑ k ∈ Ioc x y, (1 : ℝ) / k := by
  induction y, hxy using Nat.le_induction with
  | base => simp
  | succ y hxy ih =>
    rw [Finset.sum_Ioc_succ_top hxy]
    have h := log_succ_sub_le_inv (k := y + 1) (by omega)
    push_cast at h ⊢
    linarith

lemma not_dvd_seven_tail (a b : ℕ) (ha : 7 ≤ a) (hab : a ≤ b) :
    ∑ m ∈ (Ioc a b).filter (fun m => m % 7 ≠ 0), (1 : ℝ) / m ≤
      (6 / 7) * (Real.log b - Real.log a) + 1 / a := by
  have hsplit :
      ∑ m ∈ (Ioc a b).filter (fun m => m % 7 ≠ 0), (1 : ℝ) / m +
        ∑ m ∈ (Ioc a b).filter (fun m => ¬ (m % 7 ≠ 0)), (1 : ℝ) / m =
      ∑ m ∈ Ioc a b, (1 : ℝ) / m :=
    Finset.sum_filter_add_sum_filter_not (Ioc a b) (fun m => m % 7 ≠ 0) (fun m => (1 : ℝ) / m)
  have htot := tail_le_log a (by omega) b hab
  have hfilt : (Ioc a b).filter (fun m => ¬ (m % 7 ≠ 0)) =
      (Ioc (a / 7) (b / 7)).image (fun k => 7 * k) := by
    ext m
    simp only [mem_filter, mem_Ioc, mem_image, not_not]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨m / 7, ⟨?_, ?_⟩, ?_⟩ <;> omega
    · rintro ⟨k, ⟨h1, h2⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, ?_⟩ <;> omega
  have hsum7 : ∑ m ∈ (Ioc a b).filter (fun m => ¬ (m % 7 ≠ 0)), (1 : ℝ) / m =
      (1 / 7 : ℝ) * ∑ k ∈ Ioc (a / 7) (b / 7), (1 : ℝ) / k := by
    rw [hfilt, Finset.sum_image]
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      push_cast
      ring
    · intro k _ k' _ h
      dsimp only at h
      omega
  have hlow := log_le_tail (a / 7) (b / 7) (by omega) (Nat.div_le_div_right hab)
  have hapos : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have hbpos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have ha7 : ((a / 7 : ℕ) : ℝ) + 1 ≤ ((a : ℝ) + 7) / 7 := by
    have h1 : 7 * (a / 7) ≤ a := Nat.mul_div_le a 7
    have h1R : (7 : ℝ) * (a / 7 : ℕ) ≤ a := by exact_mod_cast h1
    linarith
  have hb7 : (b : ℝ) / 7 ≤ ((b / 7 : ℕ) : ℝ) + 1 := by
    have h1 : b < 7 * (b / 7 + 1) := Nat.lt_mul_div_succ b (by omega)
    have h1R : (b : ℝ) < 7 * ((b / 7 : ℕ) + 1) := by exact_mod_cast h1
    linarith
  have hlogb : Real.log ((b : ℝ) / 7) ≤ Real.log (((b / 7 : ℕ) : ℝ) + 1) :=
    Real.log_le_log (by positivity) hb7
  have hloga : Real.log (((a / 7 : ℕ) : ℝ) + 1) ≤ Real.log (((a : ℝ) + 7) / 7) :=
    Real.log_le_log (by positivity) ha7
  rw [Real.log_div hbpos.ne' (by norm_num)] at hlogb
  rw [Real.log_div (by linarith) (by norm_num)] at hloga
  have hlog_err : Real.log ((a : ℝ) + 7) - Real.log a ≤ 7 / a := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((a : ℝ) + 7) / a by positivity)
    rw [Real.log_div (by linarith) hapos.ne'] at h
    have e : ((a : ℝ) + 7) / a - 1 = 7 / a := by field_simp; ring
    linarith
  have hsum7_low : (1 / 7 : ℝ) * (Real.log (((b / 7 : ℕ) : ℝ) + 1) - Real.log (((a / 7 : ℕ) : ℝ) + 1)) ≤
      ∑ m ∈ (Ioc a b).filter (fun m => ¬ (m % 7 ≠ 0)), (1 : ℝ) / m := by
    rw [hsum7]
    linarith
  have h7_ge : (1 / 7 : ℝ) * (Real.log b - Real.log a) - 1 / a ≤
      ∑ m ∈ (Ioc a b).filter (fun m => ¬ (m % 7 ≠ 0)), (1 : ℝ) / m := by
    have h1 : Real.log b - Real.log a - 7 / a ≤
        Real.log (((b / 7 : ℕ) : ℝ) + 1) - Real.log (((a / 7 : ℕ) : ℝ) + 1) := by linarith
    calc (1 / 7 : ℝ) * (Real.log b - Real.log a) - 1 / a
        = (1 / 7 : ℝ) * (Real.log b - Real.log a - 7 / a) := by ring
      _ ≤ (1 / 7 : ℝ) * (Real.log (((b / 7 : ℕ) : ℝ) + 1) - Real.log (((a / 7 : ℕ) : ℝ) + 1)) := by linarith
      _ ≤ ∑ m ∈ (Ioc a b).filter (fun m => ¬ (m % 7 ≠ 0)), (1 : ℝ) / m := hsum7_low
  linarith

lemma log_div_bound (x y : ℕ) (c : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hc : 0 < c)
    (hxy : (x : ℝ) ≤ c * ((y : ℝ) + 1)) :
    Real.log x - Real.log y ≤ Real.log c + 1 / y := by
  have hxpos : (0 : ℝ) < x := by exact_mod_cast hx
  have h1 : Real.log x ≤ Real.log c + Real.log ((y : ℝ) + 1) := by
    rw [← Real.log_mul hc.ne' (by positivity)]
    exact Real.log_le_log hxpos hxy
  have h2 := log_succ_sub_le_inv hy
  linarith

lemma piece (N p q : ℕ) (hp : 0 < p) (hpq : p < q) (hq : q ≤ N) :
    Real.log ((N / p : ℕ) : ℝ) - Real.log ((N / q : ℕ) : ℝ) ≤
      Real.log ((q : ℝ) / p) + 1 / ((N / q : ℕ) : ℝ) := by
  have hy : 1 ≤ N / q := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hx : 1 ≤ N / p := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  apply log_div_bound (N / p) (N / q) _ hx hy
    (div_pos (by exact_mod_cast (by omega : 0 < q)) (by exact_mod_cast hp))
  have h1 : p * (N / p) ≤ N := Nat.mul_div_le N p
  have h2 : N < q * (N / q + 1) := Nat.lt_mul_div_succ N (by omega)
  have h3 : (p : ℝ) * ((N / p : ℕ) : ℝ) < q * (((N / q : ℕ) : ℝ) + 1) := by
    exact_mod_cast (by omega : p * (N / p) < q * (N / q + 1))
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  rw [div_mul_eq_mul_div, le_div_iff₀ hpR]
  linarith

lemma log_6_5 : Real.log (6 / 5 : ℝ) < 18233 / 100000 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 18233 / 100000 by norm_num) 8
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

lemma log_7_6 : Real.log (7 / 6 : ℝ) < 15416 / 100000 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 15416 / 100000 by norm_num) 8
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

lemma log_10_7 : Real.log (10 / 7 : ℝ) < 35668 / 100000 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 35668 / 100000 by norm_num) 8
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

lemma log_15_14 : Real.log (15 / 14 : ℝ) < 6900 / 100000 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 6900 / 100000 by norm_num) 8
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

lemma log_25_21 : Real.log (25 / 21 : ℝ) < 17436 / 100000 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 17436 / 100000 by norm_num) 8
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

/-- Weight coefficient, indexed by `k = 5n / m`. -/
noncomputable def cw (k : ℕ) : ℝ :=
  if k < 5 then 0 else if k < 6 then 1 else if k < 7 then 3 / 2 else if k < 10 then 1
  else if k < 12 then 1 / 2 else if k < 14 then 1 / 4 else if k < 15 then 1 / 2
  else if k < 18 then 1 / 6 else if k < 21 then 0 else if k < 25 then 1 / 6
  else if k < 30 then 0 else if k < 35 then 1 / 30 else 0

lemma cw_zero_of_ge (k : ℕ) (hk : 35 ≤ k) : cw k = 0 := by
  unfold cw; simp only [show ¬ k < 35 by omega, show ¬ k < 30 by omega, show ¬ k < 25 by omega,
    show ¬ k < 21 by omega, show ¬ k < 18 by omega, show ¬ k < 15 by omega, show ¬ k < 14 by omega,
    show ¬ k < 12 by omega, show ¬ k < 10 by omega, show ¬ k < 7 by omega, show ¬ k < 6 by omega,
    show ¬ k < 5 by omega, if_false]

lemma cw_nonneg (k : ℕ) : 0 ≤ cw k := by
  by_cases hk : k < 35
  · interval_cases k <;> norm_num [cw]
  · rw [cw_zero_of_ge k (by omega)]

lemma cw_zero_of_lt (k : ℕ) (hk : k < 5) : cw k = 0 := by
  unfold cw; rw [if_pos hk]

lemma cover_k (k : ℕ) (h5 : 5 ≤ k) (h35 : k < 35) :
    1 ≤ ∑ j ∈ Icc 1 6, (if 5 * j ≤ k then cw (k / j) / j else 0) := by
  rw [show (Icc 1 6 : Finset ℕ) = {1, 2, 3, 4, 5, 6} from rfl]
  interval_cases k <;> norm_num [cw]

set_option maxHeartbeats 2000000 in
lemma seven_mem_le_one (n : ℕ) (hn : 1000000 ≤ n) (A : Finset ℕ)
    (hA : Erdos542.IsLcmFree n A) (h7 : 7 ∈ A) : ∑ a ∈ A, (1 : ℝ) / a ≤ 1 := by
  obtain ⟨hAsub, hpair⟩ := hA
  have hmem : ∀ a ∈ A, 1 ≤ a ∧ a ≤ n := fun a ha => mem_Icc.mp (hAsub ha)
  have hprop : ∀ a ∈ A.erase 7, 1 ≤ a ∧ a ≤ n ∧ a % 7 ≠ 0 ∧ n < 7 * a := by
    intro a ha
    rw [mem_erase] at ha
    obtain ⟨hne, haA⟩ := ha
    obtain ⟨ha1, haN⟩ := hmem a haA
    have hlcm : n < Nat.lcm 7 a := hpair h7 haA (Ne.symm hne)
    have hndvd : ¬ 7 ∣ a := by
      intro hd
      have h1 : Nat.lcm 7 a ∣ a := Nat.lcm_dvd hd dvd_rfl
      have h2 := Nat.le_of_dvd (by omega) h1
      omega
    have hd7 : Nat.lcm 7 a ∣ 7 * a := Nat.lcm_dvd (dvd_mul_right 7 a) (dvd_mul_left a 7)
    have hle7 := Nat.le_of_dvd (by omega) hd7
    omega
  set N := 5 * n with hN
  let w : ℕ → ℝ := fun m => cw (N / m) / m
  have hw_nonneg : ∀ m, 0 ≤ w m := fun m => div_nonneg (cw_nonneg _) (Nat.cast_nonneg _)
  let M : ℕ → Finset ℕ := fun a => ((Icc 1 6).filter (fun j => j * a ≤ n)).image (fun j => j * a)
  have hM_sub : ∀ a ∈ A.erase 7, M a ⊆ (Icc 1 n).filter (fun m => m % 7 ≠ 0) := by
    intro a ha m hm
    obtain ⟨ha1, _, ha7, _⟩ := hprop a ha
    simp only [M, mem_filter, mem_image, mem_Icc] at hm
    obtain ⟨j, ⟨⟨hj1, hj6⟩, hjn⟩, rfl⟩ := hm
    rw [mem_filter, mem_Icc]
    refine ⟨⟨Nat.mul_pos (by omega) (by omega), hjn⟩, ?_⟩
    have hjmod : j % 7 ≠ 0 := by omega
    intro hmod
    have hd : 7 ∣ j * a := Nat.dvd_of_mod_eq_zero hmod
    rcases (by norm_num : Nat.Prime 7).dvd_mul.mp hd with h | h <;> omega
  have hM_disj : (A.erase 7 : Set ℕ).PairwiseDisjoint M := by
    intro a ha b hb hab
    change Disjoint (M a) (M b)
    rw [Finset.disjoint_left]
    intro m hma hmb
    simp only [M, mem_image, mem_filter, mem_Icc] at hma hmb
    obtain ⟨ja, ⟨⟨hja1, _⟩, hjan⟩, rfl⟩ := hma
    obtain ⟨jb, ⟨⟨hjb1, _⟩, _⟩, hjb⟩ := hmb
    have haA : a ∈ A := (mem_erase.mp ha).2
    have hbA : b ∈ A := (mem_erase.mp hb).2
    have hpos : 0 < ja * a := Nat.mul_pos (by omega) (hmem a haA).1
    have hd : Nat.lcm a b ∣ ja * a :=
      Nat.lcm_dvd (dvd_mul_left a ja) (hjb ▸ dvd_mul_left b jb)
    have hle := Nat.le_of_dvd hpos hd
    have hlcm := hpair haA hbA hab
    omega
  have hM_cover : ∀ a ∈ A.erase 7, (1 : ℝ) / a ≤ ∑ m ∈ M a, w m := by
    intro a ha
    obtain ⟨ha1, haN, _, ha7⟩ := hprop a ha
    set k := N / a with hk
    have hk5 : 5 ≤ k := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hk35 : k < 35 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
    have hsum : ∑ m ∈ M a, w m = ∑ j ∈ (Icc 1 6).filter (fun j => j * a ≤ n), w (j * a) :=
      Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_right (by omega) h)
    rw [hsum, Finset.sum_filter]
    have hterm : ∀ j ∈ Icc 1 6, (if j * a ≤ n then w (j * a) else 0) =
        (1 / (a : ℝ)) * (if 5 * j ≤ k then cw (k / j) / j else 0) := by
      intro j hj
      have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
      have hiff : j * a ≤ n ↔ 5 * j ≤ k := by
        rw [hk, Nat.le_div_iff_mul_le (by omega)]
        constructor <;> intro h <;> nlinarith
      by_cases h : j * a ≤ n
      · rw [if_pos h, if_pos (hiff.mp h)]
        have hdiv : N / (j * a) = k / j := by
          rw [hk, Nat.div_div_eq_div_mul, mul_comm a j]
        simp only [w, hdiv]
        rw [Nat.cast_mul, div_mul_div_comm, one_mul, mul_comm ((a : ℕ) : ℝ)]
      · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h')), mul_zero]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    exact le_mul_of_one_le_right (by positivity) (cover_k k hk5 hk35)
  have hbiUnion : (A.erase 7).biUnion M ⊆ (Icc 1 n).filter (fun m => m % 7 ≠ 0) :=
    Finset.biUnion_subset.mpr hM_sub
  have hsum_erase : ∑ a ∈ A.erase 7, (1 : ℝ) / a ≤
      ∑ m ∈ (Icc 1 n).filter (fun m => m % 7 ≠ 0), w m := by
    calc ∑ a ∈ A.erase 7, (1 : ℝ) / a
        ≤ ∑ a ∈ A.erase 7, ∑ m ∈ M a, w m := Finset.sum_le_sum hM_cover
      _ = ∑ m ∈ (A.erase 7).biUnion M, w m := (Finset.sum_biUnion hM_disj).symm
      _ ≤ ∑ m ∈ (Icc 1 n).filter (fun m => m % 7 ≠ 0), w m :=
          Finset.sum_le_sum_of_subset_of_nonneg hbiUnion (fun m _ _ => hw_nonneg m)
  have hfib : ∑ m ∈ (Icc 1 n).filter (fun m => m % 7 ≠ 0), w m =
      ∑ k ∈ range (N + 1),
        ∑ m ∈ ((Icc 1 n).filter (fun m => m % 7 ≠ 0)).filter (fun m => N / m = k), w m :=
    (Finset.sum_fiberwise_of_maps_to
      (fun m _ => mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_self N m))) w).symm
  set L : ℕ → ℝ := fun k => Real.log ((N / k : ℕ) : ℝ) with hL
  have hfiber : ∀ k ∈ range (N + 1),
      ∑ m ∈ ((Icc 1 n).filter (fun m => m % 7 ≠ 0)).filter (fun m => N / m = k), w m ≤
        cw k * ((6 / 7) * (L k - L (k + 1)) + 1 / 100000) := by
    intro k _
    by_cases hk : 5 ≤ k ∧ k < 35
    · obtain ⟨hk5, hk35⟩ := hk
      have hsub : ((Icc 1 n).filter (fun m => m % 7 ≠ 0)).filter (fun m => N / m = k) ⊆
          (Ioc (N / (k + 1)) (N / k)).filter (fun m => m % 7 ≠ 0) := by
        intro m hm
        rw [mem_filter, mem_filter, mem_Icc] at hm
        obtain ⟨⟨⟨hm1, _⟩, hm7⟩, hmk⟩ := hm
        rw [mem_filter, mem_Ioc]
        refine ⟨⟨?_, ?_⟩, hm7⟩
        · rw [Nat.div_lt_iff_lt_mul (by omega)]
          have h1 := Nat.lt_mul_div_succ N (show 0 < m by omega)
          rw [hmk] at h1
          exact h1
        · rw [Nat.le_div_iff_mul_le (by omega)]
          have h1 := Nat.div_mul_le_self N m
          rw [hmk] at h1
          rw [mul_comm]
          exact h1
      have heq : ∑ m ∈ ((Icc 1 n).filter (fun m => m % 7 ≠ 0)).filter (fun m => N / m = k), w m =
          cw k * ∑ m ∈ ((Icc 1 n).filter (fun m => m % 7 ≠ 0)).filter (fun m => N / m = k), (1 : ℝ) / m := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m hm
        have h1 := (mem_filter.mp hm).2
        simp only [w, h1]
        ring
      rw [heq]
      apply mul_le_mul_of_nonneg_left _ (cw_nonneg k)
      have h1 : 7 ≤ N / (k + 1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      have h2 : N / (k + 1) ≤ N / k := Nat.div_le_div_left (by omega) (by omega)
      have htail := not_dvd_seven_tail (N / (k + 1)) (N / k) h1 h2
      have hk100k : 100000 ≤ N / (k + 1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      have hinv : 1 / ((N / (k + 1) : ℕ) : ℝ) ≤ 1 / 100000 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hk100k)
      calc ∑ m ∈ ((Icc 1 n).filter (fun m => m % 7 ≠ 0)).filter (fun m => N / m = k), (1 : ℝ) / m
          ≤ ∑ m ∈ (Ioc (N / (k + 1)) (N / k)).filter (fun m => m % 7 ≠ 0), (1 : ℝ) / m :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => by positivity)
        _ ≤ (6 / 7) * (L k - L (k + 1)) + 1 / ((N / (k + 1) : ℕ) : ℝ) := htail
        _ ≤ (6 / 7) * (L k - L (k + 1)) + 1 / 100000 := by linarith
    · have hc0 : cw k = 0 := by
        rcases not_and_or.mp hk with h | h
        · exact cw_zero_of_lt k (by omega)
        · exact cw_zero_of_ge k (by omega)
      rw [hc0, zero_mul]
      apply le_of_eq
      apply Finset.sum_eq_zero
      intro m hm
      simp only [w, (mem_filter.mp hm).2, hc0, zero_div]
  have hrange : ∑ k ∈ range (N + 1), cw k * ((6 / 7) * (L k - L (k + 1)) + 1 / 100000) =
      ∑ k ∈ Ico 5 35, cw k * ((6 / 7) * (L k - L (k + 1)) + 1 / 100000) := by
    symm
    apply Finset.sum_subset
    · intro k hk
      rw [mem_Ico] at hk
      rw [mem_range]
      omega
    · intro k _ hk
      rw [mem_Ico] at hk
      have h0 : cw k = 0 := by
        by_cases h : k < 5
        · exact cw_zero_of_lt k h
        · exact cw_zero_of_ge k (by omega)
      rw [h0, zero_mul]
  have hexp : ∑ k ∈ Ico 5 35, cw k * ((6 / 7) * (L k - L (k + 1)) + 1 / 100000) =
      (6 / 7) * ((L 5 - L 6) + 3 / 2 * (L 6 - L 7) + (L 7 - L 10) + 1 / 2 * (L 10 - L 12)
        + 1 / 4 * (L 12 - L 14) + 1 / 2 * (L 14 - L 15) + 1 / 6 * (L 15 - L 18)
        + 1 / 6 * (L 21 - L 25) + 1 / 30 * (L 30 - L 35)) + (53 / 6) * (1 / 100000) := by
    rw [Finset.sum_Ico_eq_sum_range]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [cw]
    ring
  have p1 : L 5 - L 6 ≤ Real.log (((6 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)) + 1 / ((N / 6 : ℕ) : ℝ) :=
    piece N 5 6 (by norm_num) (by norm_num) (by omega)
  have p2 : L 6 - L 7 ≤ Real.log (((7 : ℕ) : ℝ) / ((6 : ℕ) : ℝ)) + 1 / ((N / 7 : ℕ) : ℝ) :=
    piece N 6 7 (by norm_num) (by norm_num) (by omega)
  have p3 : L 7 - L 10 ≤ Real.log (((10 : ℕ) : ℝ) / ((7 : ℕ) : ℝ)) + 1 / ((N / 10 : ℕ) : ℝ) :=
    piece N 7 10 (by norm_num) (by norm_num) (by omega)
  have p4 : L 10 - L 12 ≤ Real.log (((12 : ℕ) : ℝ) / ((10 : ℕ) : ℝ)) + 1 / ((N / 12 : ℕ) : ℝ) :=
    piece N 10 12 (by norm_num) (by norm_num) (by omega)
  have p5 : L 12 - L 14 ≤ Real.log (((14 : ℕ) : ℝ) / ((12 : ℕ) : ℝ)) + 1 / ((N / 14 : ℕ) : ℝ) :=
    piece N 12 14 (by norm_num) (by norm_num) (by omega)
  have p6 : L 14 - L 15 ≤ Real.log (((15 : ℕ) : ℝ) / ((14 : ℕ) : ℝ)) + 1 / ((N / 15 : ℕ) : ℝ) :=
    piece N 14 15 (by norm_num) (by norm_num) (by omega)
  have p7 : L 15 - L 18 ≤ Real.log (((18 : ℕ) : ℝ) / ((15 : ℕ) : ℝ)) + 1 / ((N / 18 : ℕ) : ℝ) :=
    piece N 15 18 (by norm_num) (by norm_num) (by omega)
  have p8 : L 21 - L 25 ≤ Real.log (((25 : ℕ) : ℝ) / ((21 : ℕ) : ℝ)) + 1 / ((N / 25 : ℕ) : ℝ) :=
    piece N 21 25 (by norm_num) (by norm_num) (by omega)
  have p9 : L 30 - L 35 ≤ Real.log (((35 : ℕ) : ℝ) / ((30 : ℕ) : ℝ)) + 1 / ((N / 35 : ℕ) : ℝ) :=
    piece N 30 35 (by norm_num) (by norm_num) (by omega)
  have e6 : 1 / ((N / 6 : ℕ) : ℝ) ≤ 1 / 100000 := one_div_le_one_div_of_le (by norm_num)
    (by exact_mod_cast ((Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega) : 100000 ≤ N / 6))
  have e7 : 1 / ((N / 7 : ℕ) : ℝ) ≤ 1 / 100000 := one_div_le_one_div_of_le (by norm_num)
    (by exact_mod_cast ((Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega) : 100000 ≤ N / 7))
  have e10 : 1 / ((N / 10 : ℕ) : ℝ) ≤ 1 / 100000 := one_div_le_one_div_of_le (by norm_num)
    (by exact_mod_cast ((Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega) : 100000 ≤ N / 10))
  have e12 : 1 / ((N / 12 : ℕ) : ℝ) ≤ 1 / 100000 := one_div_le_one_div_of_le (by norm_num)
    (by exact_mod_cast ((Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega) : 100000 ≤ N / 12))
  have e14 : 1 / ((N / 14 : ℕ) : ℝ) ≤ 1 / 100000 := one_div_le_one_div_of_le (by norm_num)
    (by exact_mod_cast ((Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega) : 100000 ≤ N / 14))
  have e15 : 1 / ((N / 15 : ℕ) : ℝ) ≤ 1 / 100000 := one_div_le_one_div_of_le (by norm_num)
    (by exact_mod_cast ((Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega) : 100000 ≤ N / 15))
  have e18 : 1 / ((N / 18 : ℕ) : ℝ) ≤ 1 / 100000 := one_div_le_one_div_of_le (by norm_num)
    (by exact_mod_cast ((Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega) : 100000 ≤ N / 18))
  have e25 : 1 / ((N / 25 : ℕ) : ℝ) ≤ 1 / 100000 := one_div_le_one_div_of_le (by norm_num)
    (by exact_mod_cast ((Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega) : 100000 ≤ N / 25))
  have e35 : 1 / ((N / 35 : ℕ) : ℝ) ≤ 1 / 100000 := one_div_le_one_div_of_le (by norm_num)
    (by exact_mod_cast ((Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega) : 100000 ≤ N / 35))
  have q1 : Real.log (((6 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)) < 18233 / 100000 := by
    norm_num; linarith [log_6_5]
  have q2 : Real.log (((7 : ℕ) : ℝ) / ((6 : ℕ) : ℝ)) < 15416 / 100000 := by
    norm_num; linarith [log_7_6]
  have q3 : Real.log (((10 : ℕ) : ℝ) / ((7 : ℕ) : ℝ)) < 35668 / 100000 := by
    norm_num; linarith [log_10_7]
  have q4 : Real.log (((12 : ℕ) : ℝ) / ((10 : ℕ) : ℝ)) < 18233 / 100000 := by
    norm_num; linarith [log_6_5]
  have q5 : Real.log (((14 : ℕ) : ℝ) / ((12 : ℕ) : ℝ)) < 15416 / 100000 := by
    norm_num; linarith [log_7_6]
  have q6 : Real.log (((15 : ℕ) : ℝ) / ((14 : ℕ) : ℝ)) < 6900 / 100000 := by
    norm_num; linarith [log_15_14]
  have q7 : Real.log (((18 : ℕ) : ℝ) / ((15 : ℕ) : ℝ)) < 18233 / 100000 := by
    norm_num; linarith [log_6_5]
  have q8 : Real.log (((25 : ℕ) : ℝ) / ((21 : ℕ) : ℝ)) < 17436 / 100000 := by
    norm_num; linarith [log_25_21]
  have q9 : Real.log (((35 : ℕ) : ℝ) / ((30 : ℕ) : ℝ)) < 15416 / 100000 := by
    norm_num; linarith [log_7_6]
  have hle := Finset.sum_le_sum hfiber
  rw [← hfib, hrange, hexp] at hle
  have hsplitA : ∑ a ∈ A, (1 : ℝ) / a = 1 / 7 + ∑ a ∈ A.erase 7, (1 : ℝ) / a := by
    rw [← Finset.add_sum_erase A _ h7]
    norm_num
  linarith

end OMA.P7

theorem OMA.solution : OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R1_H2_R1_H1_R1.H1 := by
  refine ⟨fun n => if n < 1000000 then (n : ℝ) else 0, ?_, ?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1000000] with n hn
    simp [show ¬ n < 1000000 by omega]
  · intro n A hA h7
    by_cases hn : n < 1000000
    · simp only [hn, if_true]
      have hcard : A.card ≤ n := by
        have := card_le_card hA.1
        simpa using this
      have hterm : ∀ a ∈ A, (1 : ℝ) / a ≤ 1 := by
        intro a ha
        have h1 : (1 : ℝ) ≤ a := by exact_mod_cast (mem_Icc.mp (hA.1 ha)).1
        rw [div_le_one (by linarith)]
        exact h1
      have hs := sum_le_sum hterm
      simp only [sum_const, nsmul_eq_mul, mul_one] at hs
      have hc : (A.card : ℝ) ≤ n := by exact_mod_cast hcard
      linarith
    · simp only [hn, if_false, add_zero]
      exact OMA.P7.seven_mem_le_one n (by omega) A hA h7
