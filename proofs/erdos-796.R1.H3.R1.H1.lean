import OMAReductions.R_erdos_796_R1_H3_R1

-- Step erdos-796.R1.H3.R1.H1: hypothesis H1 of reduction erdos-796.R1.H3_R1
-- Credit: @erubboli

namespace OMA.Erdos796R1H3R1H1

open Filter Finset
open scoped Topology

private def Nj (n j : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter fun q => q.Prime ∧ n < q * q ∧ n / q = j).card

private def Bfun (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc 1 n, Nj n j * (1 + Nat.primeCounting j)

private def piR (k : ℕ) : ℝ := (Nat.primeCounting k : ℝ)

private noncomputable def Sinv (N : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ)

private lemma piR_nonneg (k : ℕ) : 0 ≤ piR k := Nat.cast_nonneg _

/-! ### Part 1: Combinatorial identities for `Nat.primeCounting` and `Bfun` -/

private lemma primeCounting_eq_card_Icc (n : ℕ) :
    Nat.primeCounting n = ((Finset.Icc 1 n).filter Nat.Prime).card := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  constructor
  · rintro ⟨hp, hpr⟩
    exact ⟨⟨hpr.one_lt.le, Nat.lt_succ_iff.mp hp⟩, hpr⟩
  · rintro ⟨⟨_, hp⟩, hpr⟩
    exact ⟨Nat.lt_succ_of_le hp, hpr⟩

private lemma primeCounting_sub_eq_card_Ioc {a b : ℕ} (hab : a ≤ b) :
    Nat.primeCounting b - Nat.primeCounting a = ((Finset.Ioc a b).filter Nat.Prime).card := by
  rw [primeCounting_eq_card_Icc b, primeCounting_eq_card_Icc a]
  have hdisj : Disjoint ((Finset.Icc 1 a).filter Nat.Prime) ((Finset.Ioc a b).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hx1 hx2
    omega
  have hunion :
      (Finset.Icc 1 b).filter Nat.Prime =
        (Finset.Icc 1 a).filter Nat.Prime ∪ (Finset.Ioc a b).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, hb⟩, hp⟩
      by_cases ha : p ≤ a
      · exact Or.inl ⟨⟨h1, ha⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, hb⟩, hp⟩
    · rintro (⟨⟨h1, ha⟩, hp⟩ | ⟨⟨ha, hb⟩, hp⟩)
      · exact ⟨⟨h1, ha.trans hab⟩, hp⟩
      · exact ⟨⟨hp.one_lt.le, hb⟩, hp⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj]
  omega

private lemma piR_diff (k : ℕ) (hk : 1 ≤ k) :
    piR k - piR (k - 1) = if k.Prime then (1 : ℝ) else 0 := by
  unfold piR
  have hle : Nat.primeCounting (k - 1) ≤ Nat.primeCounting k :=
    Nat.monotone_primeCounting (Nat.sub_le k 1)
  have hsub : (Nat.primeCounting k : ℝ) - (Nat.primeCounting (k - 1) : ℝ) =
      ((Nat.primeCounting k - Nat.primeCounting (k - 1) : ℕ) : ℝ) := by
    rw [Nat.cast_sub hle]
  rw [hsub, primeCounting_sub_eq_card_Ioc (Nat.sub_le k 1)]
  have hIoc : Finset.Ioc (k - 1) k = {k} := by
    ext x
    simp only [Finset.mem_Ioc, Finset.mem_singleton]
    omega
  rw [hIoc, Finset.filter_singleton]
  split_ifs <;> simp

private lemma sum_by_parts (f : ℕ → ℝ) (N : ℕ) (hN : 3 ≤ N) :
    ∑ k ∈ Finset.Icc 3 N, (piR k - piR (k - 1)) * f k =
      piR N * f N - piR 2 * f 3 +
        ∑ k ∈ Finset.Icc 3 (N - 1), piR k * (f k - f (k + 1)) := by
  induction N with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hN with h3 | hgt
    · have hm : m = 2 := by omega
      subst hm
      simp
      ring
    · have hm3 : 3 ≤ m := by omega
      have hsub : m + 1 - 1 = m := by omega
      have hsplit1 : Finset.Icc 3 (m + 1) = insert (m + 1) (Finset.Icc 3 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot1 : m + 1 ∉ Finset.Icc 3 m := by simp
      have hsplit2 : Finset.Icc 3 m = insert m (Finset.Icc 3 (m - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot2 : m ∉ Finset.Icc 3 (m - 1) := by simp; omega
      rw [hsplit1, Finset.sum_insert hnot1, ih hm3, hsub, hsplit2, Finset.sum_insert hnot2]
      ring

private lemma sum_primes_eq_sum_diff (f : ℕ → ℝ) (N : ℕ) (hN : 3 ≤ N) :
    ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, f p =
      f 2 + ∑ k ∈ Finset.Icc 3 N, (piR k - piR (k - 1)) * f k := by
  have h1 : ∑ k ∈ Finset.Icc 3 N, (piR k - piR (k - 1)) * f k =
      ∑ p ∈ (Finset.Icc 3 N).filter Nat.Prime, f p := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 : 1 ≤ k := by simp only [Finset.mem_Icc] at hk; omega
    rw [piR_diff k hk1]
    split_ifs <;> ring
  rw [h1]
  have hset : (Finset.Icc 1 N).filter Nat.Prime = insert 2 ((Finset.Icc 3 N).filter Nat.Prime) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
    constructor
    · rintro ⟨⟨h1, hN'⟩, hp⟩
      rcases eq_or_lt_of_le hp.two_le with rfl | hgt
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨hgt, hN'⟩, hp⟩
    · rintro (rfl | ⟨⟨h3, hN'⟩, hp⟩)
      · exact ⟨⟨by omega, by omega⟩, Nat.prime_two⟩
      · exact ⟨⟨by omega, hN'⟩, hp⟩
  have hnot : (2 : ℕ) ∉ (Finset.Icc 3 N).filter Nat.Prime := by simp
  rw [hset, Finset.sum_insert hnot]

private lemma Bfun_exact (n : ℕ) (hn : 4 ≤ n) :
    (Bfun n : ℝ) = (piR n - piR (Nat.sqrt n)) +
      ∑ p ∈ (Finset.Icc 1 (Nat.sqrt (n - 1))).filter Nat.Prime,
        (piR (n / p) - piR (Nat.sqrt n)) := by
  set s := Nat.sqrt n with hs_def
  set m := Nat.sqrt (n - 1) with hm_def
  set Q := (Finset.Icc 1 n).filter (fun q => q.Prime ∧ n < q * q) with hQ_def
  set P := (Finset.Icc 1 m).filter Nat.Prime with hP_def
  have hB1 : Bfun n = ∑ q ∈ Q, (1 + Nat.primeCounting (n / q)) := by
    unfold Bfun Nj
    have hmap : ∀ q ∈ Q, n / q ∈ Finset.Icc 1 n := by
      intro q hq
      simp only [hQ_def, Finset.mem_filter, Finset.mem_Icc] at hq
      simp only [Finset.mem_Icc]
      exact ⟨Nat.div_pos hq.1.2 (by omega), Nat.div_le_self n q⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hfilt : Q.filter (fun q => n / q = j) =
        (Finset.Icc 1 n).filter (fun q => q.Prime ∧ n < q * q ∧ n / q = j) := by
      ext q
      simp only [hQ_def, Finset.mem_filter]
      tauto
    have hcongr : ∑ q ∈ Q.filter (fun q => n / q = j), (1 + Nat.primeCounting (n / q)) =
        ∑ _q ∈ Q.filter (fun q => n / q = j), (1 + Nat.primeCounting j) :=
      Finset.sum_congr rfl fun q hq => by rw [(Finset.mem_filter.mp hq).2]
    rw [hcongr, Finset.sum_const, smul_eq_mul, hfilt]
  have hQ_eq : Q = (Finset.Ioc s n).filter Nat.Prime := by
    ext q
    simp only [hQ_def, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨_, hqn⟩, hqp, hqq⟩
      have hsq : s < q := by
        by_contra hle
        have hle' : q ≤ s := Nat.le_of_not_lt hle
        have h1 : q * q ≤ s * s := Nat.mul_self_le_mul_self hle'
        have h2 : s * s ≤ n := by rw [hs_def]; exact Nat.sqrt_le n
        omega
      exact ⟨⟨hsq, hqn⟩, hqp⟩
    · rintro ⟨⟨hsq, hqn⟩, hqp⟩
      have hqq : n < q * q := by
        have hlt : n < (s + 1) * (s + 1) := by rw [hs_def]; exact Nat.lt_succ_sqrt n
        have hle : s + 1 ≤ q := hsq
        nlinarith
      exact ⟨⟨hqp.one_lt.le, hqn⟩, hqp, hqq⟩
  have hQ_card : (Q.card : ℝ) = piR n - piR s := by
    rw [hQ_eq, ← primeCounting_sub_eq_card_Ioc (Nat.sqrt_le_self n)]
    unfold piR
    rw [Nat.cast_sub (Nat.monotone_primeCounting (Nat.sqrt_le_self n))]
  have hswap : ∑ q ∈ Q, Nat.primeCounting (n / q) =
      ∑ p ∈ P, (Nat.primeCounting (n / p) - Nat.primeCounting s) := by
    set S := (P ×ˢ Q).filter (fun pq => pq.1 * pq.2 ≤ n)
    have hleft : S.card = ∑ q ∈ Q, Nat.primeCounting (n / q) := by
      have h1 : S.card = ∑ q ∈ Q, (P.filter (fun p => p * q ≤ n)).card := by
        have hmaps : ∀ pq ∈ S, pq.2 ∈ Q := by
          intro pq hpq
          exact (Finset.mem_product.mp (Finset.mem_filter.mp hpq).1).2
        rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmaps]
        refine Finset.sum_congr rfl fun q hq => ?_
        rw [← Finset.card_eq_sum_ones]
        refine Finset.card_bij (fun pq _ => pq.1) ?_ ?_ ?_
        · intro pq hpq
          simp only [S, Finset.mem_filter, Finset.mem_product] at hpq
          exact Finset.mem_filter.mpr ⟨hpq.1.1.1, hpq.2 ▸ hpq.1.2⟩
        · intro a ha b hb hab
          simp only [Finset.mem_filter] at ha hb
          exact Prod.ext hab (ha.2.trans hb.2.symm)
        · intro p hp
          simp only [Finset.mem_filter] at hp
          refine ⟨(p, q), ?_, rfl⟩
          simp only [S, Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨⟨hp.1, hq⟩, hp.2⟩, trivial⟩
      rw [h1]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [primeCounting_eq_card_Icc]
      congr 1
      ext p
      simp only [hP_def, hQ_def, Finset.mem_filter, Finset.mem_Icc] at hq ⊢
      constructor
      · rintro ⟨⟨⟨h1, _⟩, hp⟩, hpq⟩
        exact ⟨⟨h1, (Nat.le_div_iff_mul_le (by omega)).mpr hpq⟩, hp⟩
      · rintro ⟨⟨h1, hpd⟩, hp⟩
        have hpq : p * q ≤ n := (Nat.le_div_iff_mul_le (by omega)).mp hpd
        have hlt : p < q := by nlinarith
        have hpp_lt : p * p < n := by nlinarith
        have hpp : p * p ≤ n - 1 := by omega
        have hpm : p ≤ m := Nat.le_sqrt.mpr hpp
        exact ⟨⟨⟨h1, hpm⟩, hp⟩, hpq⟩
    have hright : S.card = ∑ p ∈ P, (Nat.primeCounting (n / p) - Nat.primeCounting s) := by
      have h1 : S.card = ∑ p ∈ P, (Q.filter (fun q => p * q ≤ n)).card := by
        have hmaps : ∀ pq ∈ S, pq.1 ∈ P := by
          intro pq hpq
          exact (Finset.mem_product.mp (Finset.mem_filter.mp hpq).1).1
        rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmaps]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [← Finset.card_eq_sum_ones]
        refine Finset.card_bij (fun pq _ => pq.2) ?_ ?_ ?_
        · intro pq hpq
          simp only [S, Finset.mem_filter, Finset.mem_product] at hpq
          exact Finset.mem_filter.mpr ⟨hpq.1.1.2, hpq.2 ▸ hpq.1.2⟩
        · intro a ha b hb hab
          simp only [Finset.mem_filter] at ha hb
          exact Prod.ext (ha.2.trans hb.2.symm) hab
        · intro q hq
          simp only [Finset.mem_filter] at hq
          refine ⟨(p, q), ?_, rfl⟩
          simp only [S, Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨⟨hp, hq.1⟩, hq.2⟩, trivial⟩
      rw [h1]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp_mem : 1 ≤ p ∧ p ≤ m ∧ p.Prime := by
        simp only [hP_def, Finset.mem_filter, Finset.mem_Icc] at hp
        exact ⟨hp.1.1, hp.1.2, hp.2⟩
      have hs_le_div : s ≤ n / p := by
        rw [Nat.le_div_iff_mul_le (by omega)]
        have hps : p ≤ s := hp_mem.2.1.trans (Nat.sqrt_le_sqrt (Nat.sub_le n 1))
        have hss : s * s ≤ n := by rw [hs_def]; exact Nat.sqrt_le n
        nlinarith
      rw [primeCounting_sub_eq_card_Ioc hs_le_div]
      congr 1
      ext q
      simp only [hQ_eq, Finset.mem_filter, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨⟨hsq, _⟩, hqp⟩, hpq⟩
        exact ⟨⟨hsq, (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith [mul_comm p q])⟩, hqp⟩
      · rintro ⟨⟨hsq, hqd⟩, hqp⟩
        have hqp_le : q * p ≤ n := (Nat.le_div_iff_mul_le (by omega)).mp hqd
        have hqn : q ≤ n := by nlinarith [hp_mem.1]
        exact ⟨⟨⟨hsq, hqn⟩, hqp⟩, by linarith [mul_comm p q]⟩
    omega
  rw [hB1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hswap]
  push_cast
  rw [hQ_card]
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp_mem : 1 ≤ p ∧ p ≤ m ∧ p.Prime := by
    simp only [hP_def, Finset.mem_filter, Finset.mem_Icc] at hp
    exact ⟨hp.1.1, hp.1.2, hp.2⟩
  have hs_le_div : s ≤ n / p := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    have hps : p ≤ s := hp_mem.2.1.trans (Nat.sqrt_le_sqrt (Nat.sub_le n 1))
    have hss : s * s ≤ n := by rw [hs_def]; exact Nat.sqrt_le n
    nlinarith
  unfold piR
  rw [Nat.cast_sub (Nat.monotone_primeCounting hs_le_div)]

/-! ### Part 2: Elementary logarithm and telescoping bounds -/

private lemma one_lt_log_three : (1 : ℝ) < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  linarith [Real.exp_one_lt_d9]

private lemma one_lt_log_nat {k : ℕ} (hk : 3 ≤ k) : (1 : ℝ) < Real.log (k : ℝ) := by
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  exact one_lt_log_three.trans_le (Real.log_le_log (by norm_num) hk3)

private lemma log_two_pos : (0 : ℝ) < Real.log 2 :=
  Real.log_pos (by norm_num)

private lemma log_succ_sub_log_le {k : ℕ} (hk : 1 ≤ k) :
    Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) ≤ 1 / (k : ℝ) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  rw [← Real.log_div (by positivity) hk0.ne']
  have h1 := Real.log_le_sub_one_of_pos (show 0 < ((k : ℝ) + 1) / k by positivity)
  have h2 : ((k : ℝ) + 1) / k - 1 = 1 / k := by field_simp; ring
  linarith

private lemma one_div_succ_le_log_succ_sub_log {k : ℕ} (hk : 1 ≤ k) :
    1 / ((k : ℝ) + 1) ≤ Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h1 := Real.log_le_sub_one_of_pos (show 0 < (k : ℝ) / ((k : ℝ) + 1) by positivity)
  rw [Real.log_div hk0.ne' hk1.ne'] at h1
  have h2 : (k : ℝ) / ((k : ℝ) + 1) - 1 = -(1 / ((k : ℝ) + 1)) := by field_simp; ring
  linarith

private lemma log_one_add_le {u : ℝ} (hu : 0 < u) : Real.log (1 + u) ≤ u := by
  linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + u by linarith)]

private lemma div_one_add_le_log_one_add {u : ℝ} (hu : 0 < u) :
    u / (1 + u) ≤ Real.log (1 + u) := by
  have h1 := Real.log_le_sub_one_of_pos (show 0 < 1 / (1 + u) by positivity)
  rw [Real.log_div one_ne_zero (by positivity), Real.log_one, zero_sub] at h1
  have h2 : 1 / (1 + u) - 1 = -(u / (1 + u)) := by field_simp; ring
  linarith

private lemma abs_inv_mul_log_sub_loglog_diff {k : ℕ} (hk : 3 ≤ k) :
    |1 / (((k : ℝ) + 1) * Real.log (k : ℝ)) -
        (Real.log (Real.log ((k : ℝ) + 1)) - Real.log (Real.log (k : ℝ)))| ≤
      1 / ((k : ℝ) * ((k : ℝ) + 1)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hlk : (1 : ℝ) < Real.log (k : ℝ) := one_lt_log_nat hk
  have hlk0 : (0 : ℝ) < Real.log (k : ℝ) := by linarith
  have hd_lo : 1 / ((k : ℝ) + 1) ≤ Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) :=
    one_div_succ_le_log_succ_sub_log (by omega)
  have hd_hi : Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) ≤ 1 / (k : ℝ) :=
    log_succ_sub_log_le (by omega)
  set δ := Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) with hδ
  have hδ0 : 0 < δ := lt_of_lt_of_le (by positivity) hd_lo
  have hll : Real.log (Real.log ((k : ℝ) + 1)) - Real.log (Real.log (k : ℝ)) =
      Real.log (1 + δ / Real.log (k : ℝ)) := by
    have hlk1 : 0 < Real.log ((k : ℝ) + 1) := by linarith
    rw [← Real.log_div hlk1.ne' hlk0.ne']
    congr 1
    field_simp [hδ]
    ring
  rw [hll]
  have hu0 : 0 < δ / Real.log (k : ℝ) := by positivity
  have hup : Real.log (1 + δ / Real.log (k : ℝ)) ≤ 1 / ((k : ℝ) * Real.log (k : ℝ)) := by
    calc Real.log (1 + δ / Real.log (k : ℝ))
        ≤ δ / Real.log (k : ℝ) := log_one_add_le hu0
      _ ≤ (1 / (k : ℝ)) / Real.log (k : ℝ) := div_le_div_of_nonneg_right hd_hi hlk0.le
      _ = 1 / ((k : ℝ) * Real.log (k : ℝ)) := by rw [div_div]
  have hlo : 1 / (((k : ℝ) + 1) * (Real.log (k : ℝ) + 1 / (k : ℝ))) ≤
      Real.log (1 + δ / Real.log (k : ℝ)) := by
    have hfrac : (δ / Real.log (k : ℝ)) / (1 + δ / Real.log (k : ℝ)) =
        δ / (Real.log (k : ℝ) + δ) := by
      field_simp
    calc 1 / (((k : ℝ) + 1) * (Real.log (k : ℝ) + 1 / (k : ℝ)))
        = (1 / ((k : ℝ) + 1)) / (Real.log (k : ℝ) + 1 / (k : ℝ)) := by rw [div_div]
      _ ≤ δ / (Real.log (k : ℝ) + 1 / (k : ℝ)) :=
          div_le_div_of_nonneg_right hd_lo (by positivity)
      _ ≤ δ / (Real.log (k : ℝ) + δ) :=
          div_le_div_of_nonneg_left hδ0.le (by positivity) (by linarith)
      _ = (δ / Real.log (k : ℝ)) / (1 + δ / Real.log (k : ℝ)) := hfrac.symm
      _ ≤ Real.log (1 + δ / Real.log (k : ℝ)) := div_one_add_le_log_one_add hu0
  rw [abs_le]
  constructor
  · have hdiff : 1 / ((k : ℝ) * Real.log (k : ℝ)) - 1 / (((k : ℝ) + 1) * Real.log (k : ℝ)) =
        1 / ((k : ℝ) * ((k : ℝ) + 1) * Real.log (k : ℝ)) := by
      field_simp; ring
    have hle1 : 1 / ((k : ℝ) * ((k : ℝ) + 1) * Real.log (k : ℝ)) ≤
        1 / ((k : ℝ) * ((k : ℝ) + 1)) := by
      apply div_le_div_of_nonneg_left zero_le_one (by positivity)
      exact le_mul_of_one_le_right (by positivity) hlk.le
    linarith
  · have hdiff : 1 / (((k : ℝ) + 1) * Real.log (k : ℝ)) -
        1 / (((k : ℝ) + 1) * (Real.log (k : ℝ) + 1 / (k : ℝ))) =
        1 / ((k : ℝ) * ((k : ℝ) + 1) * Real.log (k : ℝ) * (Real.log (k : ℝ) + 1 / (k : ℝ))) := by
      field_simp; ring
    have hle1 : 1 / ((k : ℝ) * ((k : ℝ) + 1) * Real.log (k : ℝ) *
        (Real.log (k : ℝ) + 1 / (k : ℝ))) ≤ 1 / ((k : ℝ) * ((k : ℝ) + 1)) := by
      apply div_le_div_of_nonneg_left zero_le_one (by positivity)
      have hprod : 1 ≤ Real.log (k : ℝ) * (Real.log (k : ℝ) + 1 / (k : ℝ)) := by
        nlinarith [show (0 : ℝ) < 1 / k by positivity]
      have hkk : 0 ≤ (k : ℝ) * ((k : ℝ) + 1) := by positivity
      calc (k : ℝ) * ((k : ℝ) + 1)
          = (k : ℝ) * ((k : ℝ) + 1) * 1 := by ring
        _ ≤ (k : ℝ) * ((k : ℝ) + 1) * (Real.log (k : ℝ) * (Real.log (k : ℝ) + 1 / (k : ℝ))) :=
            mul_le_mul_of_nonneg_left hprod hkk
        _ = (k : ℝ) * ((k : ℝ) + 1) * Real.log (k : ℝ) * (Real.log (k : ℝ) + 1 / (k : ℝ)) := by ring
    linarith

private lemma inv_mul_log_sq_le_telescope {k : ℕ} (hk : 3 ≤ k) :
    1 / ((k : ℝ) * (Real.log (k : ℝ)) ^ 2) ≤
      1 / Real.log ((k - 1 : ℕ) : ℝ) - 1 / Real.log (k : ℝ) := by
  have hk1 : 1 ≤ k - 1 := by omega
  have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
    have : (k - 1) + 1 = k := by omega
    exact_mod_cast this
  have hstep := one_div_succ_le_log_succ_sub_log hk1
  rw [hcast] at hstep
  have hlk_prev : 0 < Real.log ((k - 1 : ℕ) : ℝ) := by
    apply Real.log_pos
    have : (2 : ℕ) ≤ k - 1 := by omega
    have : (2 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hlk : 0 < Real.log (k : ℝ) := by linarith [one_lt_log_nat hk]
  have hmono : Real.log ((k - 1 : ℕ) : ℝ) ≤ Real.log (k : ℝ) := by
    apply Real.log_le_log (by positivity)
    linarith
  have hdiff : 1 / Real.log ((k - 1 : ℕ) : ℝ) - 1 / Real.log (k : ℝ) =
      (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) /
        (Real.log ((k - 1 : ℕ) : ℝ) * Real.log (k : ℝ)) := by
    field_simp
  rw [hdiff]
  calc 1 / ((k : ℝ) * (Real.log (k : ℝ)) ^ 2)
      = (1 / (k : ℝ)) / (Real.log (k : ℝ) * Real.log (k : ℝ)) := by ring
    _ ≤ (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) /
        (Real.log (k : ℝ) * Real.log (k : ℝ)) :=
        div_le_div_of_nonneg_right hstep (by positivity)
    _ ≤ (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) /
        (Real.log ((k - 1 : ℕ) : ℝ) * Real.log (k : ℝ)) :=
        div_le_div_of_nonneg_left (by linarith) (by positivity)
          (mul_le_mul_of_nonneg_right hmono hlk.le)

private lemma sum_telescope_Icc (g : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) :
    ∑ k ∈ Finset.Icc a b, (g (k + 1) - g k) = g (b + 1) - g a := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    simp
  | succ m ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have ham : a ≤ m := by omega
      have hsplit : Finset.Icc a (m + 1) = insert (m + 1) (Finset.Icc a m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : m + 1 ∉ Finset.Icc a m := by simp
      rw [hsplit, Finset.sum_insert hnot, ih ham]
      ring

private lemma sum_inv_mul_succ_le (N : ℕ) :
    ∑ k ∈ Finset.range N, (if 3 ≤ k then (1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) else 0) ≤ 1 / 3 := by
  by_cases hN : N ≤ 3
  · have hzero : ∀ k ∈ Finset.range N,
        (if 3 ≤ k then (1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) else 0) = 0 := by
      intro k hk
      simp only [Finset.mem_range] at hk
      simp [show ¬ (3 ≤ k) by omega]
    rw [Finset.sum_eq_zero hzero]
    norm_num
  · have hNgt : 3 < N := Nat.lt_of_not_le hN
    have hsplit : ∑ k ∈ Finset.range N, (if 3 ≤ k then (1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) else 0) =
        ∑ k ∈ Finset.Icc 3 (N - 1), ((1 : ℝ) / (k : ℝ) - 1 / ((k : ℝ) + 1)) := by
      rw [← Finset.sum_filter]
      have hfilt : (Finset.range N).filter (fun k => 3 ≤ k) = Finset.Icc 3 (N - 1) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
      rw [hfilt]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_Icc] at hk
      have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      field_simp; ring
    rw [hsplit]
    have htel := sum_telescope_Icc (fun k : ℕ => -(1 : ℝ) / (k : ℝ)) 3 (N - 1) (by omega)
    have heq : ∑ k ∈ Finset.Icc 3 (N - 1), ((1 : ℝ) / (k : ℝ) - 1 / ((k : ℝ) + 1)) =
        ∑ k ∈ Finset.Icc 3 (N - 1), (-(1 : ℝ) / ((k + 1 : ℕ) : ℝ) - (-(1 : ℝ) / (k : ℝ))) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast; ring
    rw [heq, htel]
    have hpos : (0 : ℝ) ≤ 1 / (((N - 1 + 1 : ℕ) : ℝ)) := by positivity
    have h3 : -(1 : ℝ) / ((3 : ℕ) : ℝ) = -(1 / 3) := by norm_num
    rw [h3]
    have hneg : -(1 : ℝ) / ((N - 1 + 1 : ℕ) : ℝ) = -(1 / ((N - 1 + 1 : ℕ) : ℝ)) := by ring
    linarith

private lemma sum_inv_mul_log_sq_le (N : ℕ) :
    ∑ k ∈ Finset.range N, (if 3 ≤ k then (1 : ℝ) / ((k : ℝ) * (Real.log (k : ℝ)) ^ 2) else 0) ≤
      1 / Real.log 2 := by
  by_cases hN : N ≤ 3
  · have hzero : ∀ k ∈ Finset.range N,
        (if 3 ≤ k then (1 : ℝ) / ((k : ℝ) * (Real.log (k : ℝ)) ^ 2) else 0) = 0 := by
      intro k hk
      simp only [Finset.mem_range] at hk
      simp [show ¬ (3 ≤ k) by omega]
    rw [Finset.sum_eq_zero hzero]
    exact div_nonneg zero_le_one log_two_pos.le
  · have hNgt : 3 < N := Nat.lt_of_not_le hN
    rw [← Finset.sum_filter]
    have hfilt : (Finset.range N).filter (fun k => 3 ≤ k) = Finset.Icc 3 (N - 1) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
    rw [hfilt]
    calc ∑ k ∈ Finset.Icc 3 (N - 1), (1 : ℝ) / ((k : ℝ) * (Real.log (k : ℝ)) ^ 2)
        ≤ ∑ k ∈ Finset.Icc 3 (N - 1),
            (1 / Real.log ((k - 1 : ℕ) : ℝ) - 1 / Real.log (k : ℝ)) := by
          refine Finset.sum_le_sum fun k hk => inv_mul_log_sq_le_telescope (Finset.mem_Icc.mp hk).1
      _ = ∑ k ∈ Finset.Icc 2 (N - 2),
            (-(1 / Real.log (((k + 1 : ℕ) : ℝ))) - (-(1 / Real.log (k : ℝ)))) := by
          refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
          · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
          · intro a ha b hb hab; simp only [Finset.mem_Icc] at ha hb; omega
          · intro k hk; simp only [Finset.mem_Icc] at hk
            exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro k hk
            simp only [Finset.mem_Icc] at hk
            have hk1 : k - 1 + 1 = k := by omega
            rw [hk1]; ring
      _ = -(1 / Real.log (((N - 2 + 1 : ℕ) : ℝ))) - (-(1 / Real.log ((2 : ℕ) : ℝ))) :=
          sum_telescope_Icc (fun k : ℕ => -(1 / Real.log (k : ℝ))) 2 (N - 2) (by omega)
      _ ≤ 1 / Real.log 2 := by
          have hlogpos : 0 < Real.log (((N - 2 + 1 : ℕ) : ℝ)) := by
            apply Real.log_pos
            have : (2 : ℕ) ≤ N - 2 + 1 := by omega
            have : (2 : ℝ) ≤ ((N - 2 + 1 : ℕ) : ℝ) := by exact_mod_cast this
            linarith
          have h1 : 0 ≤ 1 / Real.log (((N - 2 + 1 : ℕ) : ℝ)) := by positivity
          have h2 : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
          rw [h2]
          linarith

/-! ### Part 3: Elementary asymptotic helpers -/

private lemma log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 := Real.log_le_sub_one_of_pos hs
  have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    conv_lhs => rw [← Real.sq_sqrt hx.le]
    rw [Real.log_pow]
    ring
  linarith

private lemma tendsto_log_div_self :
    Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (show Tendsto (fun x : ℝ => 2 / Real.sqrt x) atTop (𝓝 0) from by
    simpa using tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x := by linarith
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx
  rw [Real.norm_of_nonneg (div_nonneg hlog0 hx0.le)]
  calc Real.log x / x
      ≤ (2 * Real.sqrt x) / x := div_le_div_of_nonneg_right (log_le_two_sqrt hx0) hx0.le
    _ = 2 / Real.sqrt x := by
        have hs : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx0).ne'
        field_simp
        rw [Real.sq_sqrt hx0.le]

private lemma tendsto_log_div_sqrt :
    Tendsto (fun x : ℝ => Real.log x / Real.sqrt x) atTop (𝓝 0) := by
  have h := tendsto_log_div_self.comp Real.tendsto_sqrt_atTop
  have h2 : Tendsto (fun x : ℝ => 2 * (Real.log (Real.sqrt x) / Real.sqrt x)) atTop (𝓝 0) := by
    simpa using h.const_mul 2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hlog : Real.log x = 2 * Real.log (Real.sqrt x) := by
    conv_lhs => rw [← Real.sq_sqrt hx.le]
    rw [Real.log_pow]; ring
  rw [hlog]; ring

private lemma tendsto_log_nat_atTop :
    Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendsto_log_log_div_log_nat :
    Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) atTop (𝓝 0) :=
  tendsto_log_div_self.comp tendsto_log_nat_atTop

private lemma tendsto_sqrt_pred_atTop :
    Tendsto (fun n : ℕ => Nat.sqrt (n - 1)) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨b * b + 1, fun n hn => ?_⟩
  exact Nat.le_sqrt.mpr (by omega)

private lemma tendsto_log_sqrt_pred_div_log :
    Tendsto (fun n : ℕ => Real.log ((Nat.sqrt (n - 1) : ℕ) : ℝ) / Real.log (n : ℝ))
      atTop (𝓝 (1 / 2 : ℝ)) := by
  have hup : Tendsto (fun _ : ℕ => (1 / 2 : ℝ)) atTop (𝓝 (1 / 2)) := tendsto_const_nhds
  have hlo : Tendsto (fun n : ℕ => 1 / 2 - Real.log 2 / Real.log (n : ℝ)) atTop (𝓝 (1 / 2)) := by
    have h0 : Tendsto (fun n : ℕ => Real.log 2 / Real.log (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_log_nat_atTop
    simpa using tendsto_const_nhds.sub h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup ?_ ?_
  · filter_upwards [eventually_ge_atTop 10] with n hn
    set m := Nat.sqrt (n - 1) with hm_def
    have hm1 : 1 ≤ m := Nat.le_sqrt.mpr (by omega)
    have hsq : n ≤ (m + 1) * (m + 1) := by
      have hlt : n - 1 < (m + 1) * (m + 1) := by rw [hm_def]; exact Nat.lt_succ_sqrt (n - 1)
      omega
    have h2m : m + 1 ≤ 2 * m := by omega
    have h4m : (n : ℝ) ≤ (2 * (m : ℝ)) ^ 2 := by
      have : n ≤ (2 * m) ^ 2 := by nlinarith
      exact_mod_cast this
    have hln : 0 < Real.log (n : ℝ) := by linarith [one_lt_log_nat (show 3 ≤ n by omega)]
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
    have hlog_le : Real.log (n : ℝ) ≤ 2 * (Real.log 2 + Real.log (m : ℝ)) := by
      calc Real.log (n : ℝ)
          ≤ Real.log ((2 * (m : ℝ)) ^ 2) := Real.log_le_log (by positivity) h4m
        _ = 2 * Real.log (2 * (m : ℝ)) := by rw [Real.log_pow]; ring
        _ = 2 * (Real.log 2 + Real.log (m : ℝ)) := by
            rw [Real.log_mul (by norm_num) hm0.ne']
    rw [le_div_iff₀ hln]
    have : (1 / 2 - Real.log 2 / Real.log (n : ℝ)) * Real.log (n : ℝ) =
        Real.log (n : ℝ) / 2 - Real.log 2 := by field_simp
    linarith
  · filter_upwards [eventually_ge_atTop 10] with n hn
    set m := Nat.sqrt (n - 1) with hm_def
    have hm1 : 1 ≤ m := Nat.le_sqrt.mpr (by omega)
    have hmsq : (m : ℝ) ^ 2 ≤ (n : ℝ) := by
      have h1 : m * m ≤ n := (Nat.sqrt_le (n - 1)).trans (Nat.sub_le n 1)
      have h2 : m ^ 2 ≤ n := by rw [sq]; exact h1
      exact_mod_cast h2
    have hln : 0 < Real.log (n : ℝ) := by linarith [one_lt_log_nat (show 3 ≤ n by omega)]
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
    have hlog_le : 2 * Real.log (m : ℝ) ≤ Real.log (n : ℝ) := by
      calc 2 * Real.log (m : ℝ)
          = Real.log ((m : ℝ) ^ 2) := by rw [Real.log_pow]; ring
        _ ≤ Real.log (n : ℝ) := Real.log_le_log (by positivity) hmsq
    rw [div_le_iff₀ hln]
    linarith

/-! ### Part 4: Mertens' second theorem from quantitative PNT -/

private lemma mertens_from_pnt {C : ℝ} (hC0 : 0 ≤ C)
    (hPNT : ∀ n : ℕ, 3 ≤ n →
      |piR n - (n : ℝ) / Real.log (n : ℝ)| ≤ C * ((n : ℝ) / (Real.log (n : ℝ)) ^ 2)) :
    ∃ M : ℝ, Tendsto (fun N : ℕ => Sinv N - Real.log (Real.log (N : ℝ))) atTop (𝓝 M) := by
  let E : ℕ → ℝ := fun k => piR k - (k : ℝ) / Real.log (k : ℝ)
  let δ : ℕ → ℝ := fun k =>
    1 / (((k : ℝ) + 1) * Real.log (k : ℝ)) -
      (Real.log (Real.log ((k : ℝ) + 1)) - Real.log (Real.log (k : ℝ)))
  let g : ℕ → ℝ := fun k => if 3 ≤ k then δ k + E k / ((k : ℝ) * ((k : ℝ) + 1)) else 0
  let dom1 : ℕ → ℝ := fun k => if 3 ≤ k then (1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) else 0
  let dom2 : ℕ → ℝ := fun k => if 3 ≤ k then (1 : ℝ) / ((k : ℝ) * (Real.log (k : ℝ)) ^ 2) else 0
  have hsum1 : Summable dom1 :=
    summable_of_sum_range_le (fun k => by dsimp [dom1]; split_ifs <;> positivity) sum_inv_mul_succ_le
  have hsum2 : Summable dom2 :=
    summable_of_sum_range_le (fun k => by dsimp [dom2]; split_ifs <;> positivity) sum_inv_mul_log_sq_le
  have hdom : Summable (fun k => dom1 k + C * dom2 k) := hsum1.add (hsum2.mul_left C)
  have hg_sum : Summable g := by
    refine Summable.of_norm_bounded hdom fun k => ?_
    dsimp only [g, dom1, dom2]
    split_ifs with hk
    · have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hδ := abs_inv_mul_log_sub_loglog_diff hk
      have hE := hPNT k hk
      have hE' : |E k / ((k : ℝ) * ((k : ℝ) + 1))| ≤ C * (1 / ((k : ℝ) * (Real.log (k : ℝ)) ^ 2)) := by
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) * ((k : ℝ) + 1))]
        calc |E k| / ((k : ℝ) * ((k : ℝ) + 1))
            ≤ (C * ((k : ℝ) / (Real.log (k : ℝ)) ^ 2)) / ((k : ℝ) * ((k : ℝ) + 1)) :=
              div_le_div_of_nonneg_right hE (by positivity)
          _ = C * (1 / (((k : ℝ) + 1) * (Real.log (k : ℝ)) ^ 2)) := by field_simp
          _ ≤ C * (1 / ((k : ℝ) * (Real.log (k : ℝ)) ^ 2)) := by
              refine mul_le_mul_of_nonneg_left ?_ hC0
              apply div_le_div_of_nonneg_left zero_le_one
              · have := one_lt_log_nat hk; positivity
              · have := one_lt_log_nat hk; nlinarith
      rw [Real.norm_eq_abs]
      exact (abs_add_le _ _).trans (add_le_add hδ hE')
    · simp
  let c0 : ℝ := 1 / 2 - piR 2 / 3 - Real.log (Real.log 3)
  refine ⟨c0 + ∑' k, g k, ?_⟩
  have hpi_div : Tendsto (fun N : ℕ => piR N / (N : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (show Tendsto (fun N : ℕ => (1 + C) / Real.log (N : ℝ)) atTop (𝓝 0) from
      tendsto_const_nhds.div_atTop tendsto_log_nat_atTop)
    filter_upwards [eventually_ge_atTop 3] with N hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hlog1 : (1 : ℝ) < Real.log (N : ℝ) := one_lt_log_nat hN
    rw [Real.norm_of_nonneg (div_nonneg (piR_nonneg N) hN0.le)]
    have hup := (abs_le.mp (hPNT N hN)).2
    have hbound : piR N ≤ (1 + C) * ((N : ℝ) / Real.log (N : ℝ)) := by
      have hsq : (N : ℝ) / (Real.log (N : ℝ)) ^ 2 ≤ (N : ℝ) / Real.log (N : ℝ) := by
        apply div_le_div_of_nonneg_left hN0.le (by linarith)
        nlinarith
      nlinarith
    calc piR N / (N : ℝ)
        ≤ ((1 + C) * ((N : ℝ) / Real.log (N : ℝ))) / (N : ℝ) :=
          div_le_div_of_nonneg_right hbound hN0.le
      _ = (1 + C) / Real.log (N : ℝ) := by field_simp
  have hpartial : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, g k) atTop (𝓝 (∑' k, g k)) :=
    hg_sum.hasSum.tendsto_sum_nat
  have hcomb : Tendsto (fun N : ℕ =>
      c0 + piR N / (N : ℝ) + ∑ k ∈ Finset.range N, g k)
      atTop (𝓝 (c0 + ∑' k, g k)) := by
    have hc : Tendsto (fun _ : ℕ => c0) atTop (𝓝 c0) := tendsto_const_nhds
    have h1 := (hc.add hpi_div).add hpartial
    simpa only [add_zero] using h1
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 4] with N hN
  unfold Sinv
  rw [sum_primes_eq_sum_diff (fun k : ℕ => (1 : ℝ) / (k : ℝ)) N (by omega)]
  rw [sum_by_parts (fun k : ℕ => (1 : ℝ) / (k : ℝ)) N (by omega)]
  have hrange : ∑ k ∈ Finset.range N, g k =
      ∑ k ∈ Finset.Icc 3 (N - 1), (δ k + E k / ((k : ℝ) * ((k : ℝ) + 1))) := by
    dsimp only [g]
    rw [← Finset.sum_filter]
    have hfilt : (Finset.range N).filter (fun k => 3 ≤ k) = Finset.Icc 3 (N - 1) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
    rw [hfilt]
  rw [hrange]
  have hsum_eq : ∑ k ∈ Finset.Icc 3 (N - 1), piR k * ((1 : ℝ) / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) =
      (Real.log (Real.log (N : ℝ)) - Real.log (Real.log 3)) +
        ∑ k ∈ Finset.Icc 3 (N - 1), (δ k + E k / ((k : ℝ) * ((k : ℝ) + 1))) := by
    have htel := sum_telescope_Icc (fun k : ℕ => Real.log (Real.log (k : ℝ))) 3 (N - 1) (by omega)
    have hN1 : ((N - 1 + 1 : ℕ) : ℝ) = (N : ℝ) := by
      have : N - 1 + 1 = N := by omega
      exact_mod_cast this
    rw [hN1] at htel
    have h3cast : ((3 : ℕ) : ℝ) = (3 : ℝ) := by norm_num
    rw [h3cast] at htel
    rw [← htel, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_Icc] at hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hlk0 : (0 : ℝ) < Real.log (k : ℝ) := by linarith [one_lt_log_nat hk.1]
    dsimp only [δ, E]
    push_cast
    field_simp
    ring
  rw [hsum_eq]
  dsimp only [c0]
  norm_num
  ring

/-! ### Part 5: Secondary prime sum converges to `log 2` -/

private lemma log_gap_half {n k : ℕ} (_hn : 100 ≤ n) (hk : k ≤ Nat.sqrt (n - 1)) (hk1 : 1 ≤ k) :
    Real.log (n : ℝ) / 2 ≤ Real.log (n : ℝ) - Real.log (k : ℝ) := by
  have hksq : (k : ℝ) ^ 2 ≤ (n : ℝ) := by
    have h1 : k * k ≤ Nat.sqrt (n - 1) * Nat.sqrt (n - 1) := Nat.mul_le_mul hk hk
    have h2 : Nat.sqrt (n - 1) * Nat.sqrt (n - 1) ≤ n :=
      (Nat.sqrt_le (n - 1)).trans (Nat.sub_le n 1)
    have h3 : k ^ 2 ≤ n := by rw [sq]; exact h1.trans h2
    exact_mod_cast h3
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hlog : 2 * Real.log (k : ℝ) ≤ Real.log (n : ℝ) := by
    calc 2 * Real.log (k : ℝ) = Real.log ((k : ℝ) ^ 2) := by rw [Real.log_pow]; ring
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (by positivity) hksq
  linarith

private lemma sum_inv_k_logk_le {n : ℕ} (hn : 100 ≤ n) :
    ∑ k ∈ Finset.Icc 4 (Nat.sqrt (n - 1)), (1 : ℝ) / ((k : ℝ) * Real.log (k : ℝ)) ≤
      Real.log (Real.log (n : ℝ)) := by
  set m := Nat.sqrt (n - 1)
  have hm4 : 4 ≤ m := Nat.le_sqrt.mpr (by omega)
  have hstep : ∀ k ∈ Finset.Icc 4 m,
      (1 : ℝ) / ((k : ℝ) * Real.log (k : ℝ)) ≤
        Real.log (Real.log (k : ℝ)) - Real.log (Real.log ((k - 1 : ℕ) : ℝ)) := by
    intro k hk
    simp only [Finset.mem_Icc] at hk
    have hk1 : 1 ≤ k - 1 := by omega
    have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
      have : (k - 1) + 1 = k := by omega
      exact_mod_cast this
    have hd := one_div_succ_le_log_succ_sub_log hk1
    rw [hcast] at hd
    have hlk : (1 : ℝ) < Real.log (k : ℝ) := one_lt_log_nat (by omega)
    have hlk_prev : (1 : ℝ) < Real.log ((k - 1 : ℕ) : ℝ) := one_lt_log_nat (by omega)
    have hlk_prev0 : 0 < Real.log ((k - 1 : ℕ) : ℝ) := by linarith
    set δ := Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hδ0 : 0 < δ := lt_of_lt_of_le (by positivity) hd
    have hll : Real.log (Real.log (k : ℝ)) - Real.log (Real.log ((k - 1 : ℕ) : ℝ)) =
        Real.log (1 + δ / Real.log ((k - 1 : ℕ) : ℝ)) := by
      rw [← Real.log_div (by linarith) hlk_prev0.ne']
      congr 1; field_simp [δ]; ring
    rw [hll]
    have hfrac : (δ / Real.log ((k - 1 : ℕ) : ℝ)) / (1 + δ / Real.log ((k - 1 : ℕ) : ℝ)) =
        δ / Real.log (k : ℝ) := by
      have : Real.log ((k - 1 : ℕ) : ℝ) + δ = Real.log (k : ℝ) := by dsimp [δ]; ring
      field_simp; linarith
    calc (1 : ℝ) / ((k : ℝ) * Real.log (k : ℝ))
        = (1 / (k : ℝ)) / Real.log (k : ℝ) := by rw [div_div]
      _ ≤ δ / Real.log (k : ℝ) := div_le_div_of_nonneg_right hd (by linarith)
      _ = (δ / Real.log ((k - 1 : ℕ) : ℝ)) / (1 + δ / Real.log ((k - 1 : ℕ) : ℝ)) := hfrac.symm
      _ ≤ Real.log (1 + δ / Real.log ((k - 1 : ℕ) : ℝ)) :=
          div_one_add_le_log_one_add (div_pos hδ0 hlk_prev0)
  calc ∑ k ∈ Finset.Icc 4 m, (1 : ℝ) / ((k : ℝ) * Real.log (k : ℝ))
      ≤ ∑ k ∈ Finset.Icc 4 m,
          (Real.log (Real.log (k : ℝ)) - Real.log (Real.log ((k - 1 : ℕ) : ℝ))) :=
        Finset.sum_le_sum hstep
    _ = ∑ k ∈ Finset.Icc 3 (m - 1),
          (Real.log (Real.log (((k + 1 : ℕ) : ℝ))) - Real.log (Real.log (k : ℝ))) := by
        refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
        · intro a ha b hb hab; simp only [Finset.mem_Icc] at ha hb; omega
        · intro k hk; simp only [Finset.mem_Icc] at hk
          exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k hk; simp only [Finset.mem_Icc] at hk
          have : k - 1 + 1 = k := by omega
          rw [this]
    _ = Real.log (Real.log (((m - 1 + 1 : ℕ) : ℝ))) - Real.log (Real.log ((3 : ℕ) : ℝ)) :=
        sum_telescope_Icc (fun k : ℕ => Real.log (Real.log (k : ℝ))) 3 (m - 1) (by omega)
    _ ≤ Real.log (Real.log (n : ℝ)) := by
        have hm1 : m - 1 + 1 = m := by omega
        rw [hm1]
        have hlog3 : 0 ≤ Real.log (Real.log ((3 : ℕ) : ℝ)) := by
          apply Real.log_nonneg
          have := one_lt_log_three; norm_num; linarith
        have hmn : (m : ℝ) ≤ (n : ℝ) := by
          have : m ≤ n := (Nat.sqrt_le_self (n - 1)).trans (Nat.sub_le n 1)
          exact_mod_cast this
        have hll : Real.log (Real.log (m : ℝ)) ≤ Real.log (Real.log (n : ℝ)) := by
          apply Real.log_le_log (by linarith [one_lt_log_nat (show 3 ≤ m by omega)])
          exact Real.log_le_log (by positivity) hmn
        linarith

private noncomputable def fnAux (n k : ℕ) : ℝ :=
  Real.log (k : ℝ) / ((k : ℝ) * (Real.log (n : ℝ) - Real.log (k : ℝ)))

private noncomputable def aAux (k : ℕ) : ℝ := (k : ℝ) / Real.log (k : ℝ)

private noncomputable def HAux (n k : ℕ) : ℝ :=
  -Real.log (Real.log (n : ℝ) - Real.log (k : ℝ))

private lemma sec_bound_piece1 {C : ℝ} (hC0 : 0 ≤ C)
    (hPNT : ∀ n : ℕ, 3 ≤ n →
      |piR n - (n : ℝ) / Real.log (n : ℝ)| ≤ C * ((n : ℝ) / (Real.log (n : ℝ)) ^ 2))
    {n : ℕ} (hn : 100 ≤ n) :
    let m := Nat.sqrt (n - 1)
    |fnAux n 2 - piR 2 * fnAux n 3 + aAux 3 * fnAux n 3 + (piR m - aAux m) * fnAux n m| ≤
      (6 + 4 * C) / Real.log (n : ℝ) := by
  intro m
  have hm9 : 9 ≤ m := Nat.le_sqrt.mpr (by omega)
  have hln0 : (0 : ℝ) < Real.log (n : ℝ) := by linarith [one_lt_log_nat (show 3 ≤ n by omega)]
  have hgap_m : Real.log (n : ℝ) / 2 ≤ Real.log (n : ℝ) - Real.log (m : ℝ) :=
    log_gap_half hn le_rfl (by omega)
  have hgap_3 : Real.log (n : ℝ) / 2 ≤ Real.log (n : ℝ) - Real.log 3 := by
    have := log_gap_half hn (show 3 ≤ m by omega) (by omega)
    norm_num at this; exact this
  have hgap_2 : Real.log (n : ℝ) / 2 ≤ Real.log (n : ℝ) - Real.log 2 := by
    have := log_gap_half hn (show 2 ≤ m by omega) (by omega)
    norm_num at this; exact this
  have hf2 : |fnAux n 2| ≤ 1 / Real.log (n : ℝ) := by
    have hd2 : 0 < Real.log (n : ℝ) - Real.log 2 := by linarith
    have hpos : 0 ≤ fnAux n 2 := by
      unfold fnAux; norm_num; exact div_nonneg log_two_pos.le (by linarith)
    rw [abs_of_nonneg hpos]
    unfold fnAux
    have h2c : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
    rw [h2c]
    have hlog2_lt : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    calc Real.log 2 / (2 * (Real.log (n : ℝ) - Real.log 2))
        ≤ 1 / (2 * (Real.log (n : ℝ) / 2)) :=
          div_le_div₀ zero_le_one hlog2_lt (by positivity) (by linarith)
      _ = 1 / Real.log (n : ℝ) := by ring
  have hf3 : |piR 2 * fnAux n 3| ≤ 2 / Real.log (n : ℝ) := by
    have hpi2 : piR 2 = 1 := by
      unfold piR
      have : Nat.primeCounting 2 = 1 := by decide
      rw [this]; norm_num
    rw [hpi2, one_mul]
    have hd3 : 0 < Real.log (n : ℝ) - Real.log 3 := by linarith
    have h3c : ((3 : ℕ) : ℝ) = (3 : ℝ) := by norm_num
    have hpos : 0 ≤ fnAux n 3 := by
      unfold fnAux; rw [h3c]; exact div_nonneg (by linarith [one_lt_log_three]) (by positivity)
    rw [abs_of_nonneg hpos]
    unfold fnAux; rw [h3c]
    have hlog3_le : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
    calc Real.log 3 / (3 * (Real.log (n : ℝ) - Real.log 3))
        ≤ 2 / (3 * (Real.log (n : ℝ) / 2)) :=
          div_le_div₀ (by norm_num) hlog3_le (by positivity) (by linarith)
      _ ≤ 2 / Real.log (n : ℝ) := by
          apply div_le_div_of_nonneg_left (by norm_num) hln0; linarith
  have ha3 : |aAux 3 * fnAux n 3| ≤ 2 / Real.log (n : ℝ) := by
    have h3c : ((3 : ℕ) : ℝ) = (3 : ℝ) := by norm_num
    have hlk3 : Real.log 3 ≠ 0 := (by linarith [one_lt_log_three] : (0 : ℝ) < _).ne'
    have heq : aAux 3 * fnAux n 3 = 1 / (Real.log (n : ℝ) - Real.log 3) := by
      unfold aAux fnAux; rw [h3c]; field_simp
    have hd3 : 0 < Real.log (n : ℝ) - Real.log 3 := by linarith
    rw [heq, abs_of_pos (div_pos one_pos hd3)]
    calc 1 / (Real.log (n : ℝ) - Real.log 3)
        ≤ 1 / (Real.log (n : ℝ) / 2) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) hgap_3
      _ = 2 / Real.log (n : ℝ) := by ring
  have hEm : |(piR m - aAux m) * fnAux n m| ≤ 2 * C / Real.log (n : ℝ) := by
    have hEm_b := hPNT m (by omega)
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hlm1 : (1 : ℝ) < Real.log (m : ℝ) := one_lt_log_nat (by omega)
    have hdm : 0 < Real.log (n : ℝ) - Real.log (m : ℝ) := by linarith
    have hfm0 : 0 ≤ fnAux n m := by
      unfold fnAux; exact div_nonneg (by linarith) (mul_nonneg hm0.le hdm.le)
    rw [abs_mul, abs_of_nonneg hfm0]
    calc |piR m - aAux m| * fnAux n m
        ≤ (C * ((m : ℝ) / (Real.log (m : ℝ)) ^ 2)) *
            (Real.log (m : ℝ) / ((m : ℝ) * (Real.log (n : ℝ) - Real.log (m : ℝ)))) :=
          mul_le_mul_of_nonneg_right hEm_b hfm0
      _ = C / (Real.log (m : ℝ) * (Real.log (n : ℝ) - Real.log (m : ℝ))) := by
          have hlm_ne : Real.log (m : ℝ) ≠ 0 := by linarith
          field_simp
      _ ≤ C / (1 * (Real.log (n : ℝ) / 2)) := by
          apply div_le_div_of_nonneg_left hC0 (by positivity)
          nlinarith
      _ = 2 * C / Real.log (n : ℝ) := by ring
  have htri1 := abs_add_le (fnAux n 2 - piR 2 * fnAux n 3 + aAux 3 * fnAux n 3)
    ((piR m - aAux m) * fnAux n m)
  have htri2 := abs_add_le (fnAux n 2 - piR 2 * fnAux n 3) (aAux 3 * fnAux n 3)
  have htri3 := abs_sub (fnAux n 2) (piR 2 * fnAux n 3)
  have hcomb : 1 / Real.log (n : ℝ) + 2 / Real.log (n : ℝ) + 2 / Real.log (n : ℝ) +
      2 * C / Real.log (n : ℝ) ≤ (6 + 4 * C) / Real.log (n : ℝ) := by
    rw [show 1 / Real.log (n : ℝ) + 2 / Real.log (n : ℝ) + 2 / Real.log (n : ℝ) +
      2 * C / Real.log (n : ℝ) = (5 + 2 * C) / Real.log (n : ℝ) by ring]
    exact div_le_div_of_nonneg_right (by linarith) hln0.le
  linarith

private lemma sec_bound_piece2 {n : ℕ} (hn : 100 ≤ n) :
    let m := Nat.sqrt (n - 1)
    |∑ k ∈ Finset.Icc 4 m, ((aAux k - aAux (k - 1)) - 1 / Real.log (k : ℝ)) * fnAux n k| ≤
      4 * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) := by
  intro m
  have hln0 : (0 : ℝ) < Real.log (n : ℝ) := by linarith [one_lt_log_nat (show 3 ≤ n by omega)]
  calc |∑ k ∈ Finset.Icc 4 m, ((aAux k - aAux (k - 1)) - 1 / Real.log (k : ℝ)) * fnAux n k|
      ≤ ∑ k ∈ Finset.Icc 4 m, |((aAux k - aAux (k - 1)) - 1 / Real.log (k : ℝ)) * fnAux n k| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.Icc 4 m, (4 / Real.log (n : ℝ)) * ((1 : ℝ) / ((k : ℝ) * Real.log (k : ℝ))) := by
        refine Finset.sum_le_sum fun k hk => ?_
        simp only [Finset.mem_Icc] at hk
        have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
        have hkm1 : 1 ≤ k - 1 := by omega
        have hkp0 : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hkm1
        have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
          have : (k - 1) + 1 = k := by omega
          exact_mod_cast this
        have hlk : (1 : ℝ) < Real.log (k : ℝ) := one_lt_log_nat (by omega)
        have hlk_prev : (1 : ℝ) < Real.log ((k - 1 : ℕ) : ℝ) := one_lt_log_nat (by omega)
        have hgap_k := log_gap_half hn hk.2 (by omega)
        have hdk : 0 < Real.log (n : ℝ) - Real.log (k : ℝ) := by linarith
        have hdiff_a : (aAux k - aAux (k - 1)) - 1 / Real.log (k : ℝ) =
            -(((k - 1 : ℕ) : ℝ) * (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) /
              (Real.log ((k - 1 : ℕ) : ℝ) * Real.log (k : ℝ))) := by
          unfold aAux
          have hlk_ne : Real.log (k : ℝ) ≠ 0 := by linarith
          have hlkp_ne : Real.log ((k - 1 : ℕ) : ℝ) ≠ 0 := by linarith
          have hk_eq : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := hcast.symm
          field_simp [hlk_ne, hlkp_ne]
          rw [hk_eq]; ring
        have hlog_step : Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ) ≤ 1 / ((k - 1 : ℕ) : ℝ) := by
          rw [← hcast]; exact log_succ_sub_log_le hkm1
        have hlog_step0 : 0 ≤ Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ) := by
          have := one_div_succ_le_log_succ_sub_log hkm1
          rw [hcast] at this; linarith [show (0 : ℝ) < 1 / k by positivity]
        have hnum_le : ((k - 1 : ℕ) : ℝ) * (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) ≤ 1 := by
          calc ((k - 1 : ℕ) : ℝ) * (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ))
              ≤ ((k - 1 : ℕ) : ℝ) * (1 / ((k - 1 : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_left hlog_step hkp0.le
            _ = 1 := by field_simp
        have hlog_double : Real.log (k : ℝ) ≤ 2 * Real.log ((k - 1 : ℕ) : ℝ) := by
          have hsq : (k : ℝ) ≤ ((k - 1 : ℕ) : ℝ) ^ 2 := by
            obtain ⟨j, rfl⟩ : ∃ j, k = j + 4 := ⟨k - 4, by omega⟩
            have : j + 4 ≤ (j + 3) ^ 2 := by nlinarith
            have hsub : j + 4 - 1 = j + 3 := by omega
            rw [hsub]; exact_mod_cast this
          calc Real.log (k : ℝ)
              ≤ Real.log (((k - 1 : ℕ) : ℝ) ^ 2) := Real.log_le_log hk0 hsq
            _ = 2 * Real.log ((k - 1 : ℕ) : ℝ) := by rw [Real.log_pow]; ring
        have hfk0 : 0 ≤ fnAux n k := by
          unfold fnAux; exact div_nonneg (by linarith) (mul_nonneg hk0.le hdk.le)
        have hfrac0 : 0 ≤ ((k - 1 : ℕ) : ℝ) * (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) /
            (Real.log ((k - 1 : ℕ) : ℝ) * Real.log (k : ℝ)) :=
          div_nonneg (mul_nonneg hkp0.le hlog_step0) (mul_nonneg (by linarith) (by linarith))
        rw [abs_mul, hdiff_a, abs_neg, abs_of_nonneg hfrac0, abs_of_nonneg hfk0]
        unfold fnAux
        have hsimp : ((k - 1 : ℕ) : ℝ) * (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) /
            (Real.log ((k - 1 : ℕ) : ℝ) * Real.log (k : ℝ)) *
            (Real.log (k : ℝ) / ((k : ℝ) * (Real.log (n : ℝ) - Real.log (k : ℝ)))) =
            (((k - 1 : ℕ) : ℝ) * (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ))) /
              ((k : ℝ) * Real.log ((k - 1 : ℕ) : ℝ) * (Real.log (n : ℝ) - Real.log (k : ℝ))) := by
          have hlk_ne : Real.log (k : ℝ) ≠ 0 := by linarith
          field_simp
        rw [hsimp]
        calc (((k - 1 : ℕ) : ℝ) * (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ))) /
              ((k : ℝ) * Real.log ((k - 1 : ℕ) : ℝ) * (Real.log (n : ℝ) - Real.log (k : ℝ)))
            ≤ 1 / ((k : ℝ) * (Real.log (k : ℝ) / 2) * (Real.log (n : ℝ) / 2)) := by
              have hden_pos : 0 < (k : ℝ) * (Real.log (k : ℝ) / 2) * (Real.log (n : ℝ) / 2) := by
                have : 0 < Real.log (k : ℝ) / 2 := by linarith
                positivity
              apply div_le_div₀ zero_le_one hnum_le hden_pos
              have h1 : (k : ℝ) * (Real.log (k : ℝ) / 2) ≤ (k : ℝ) * Real.log ((k - 1 : ℕ) : ℝ) := by
                nlinarith
              exact mul_le_mul h1 hgap_k (by positivity) (by nlinarith)
          _ = (4 / Real.log (n : ℝ)) * (1 / ((k : ℝ) * Real.log (k : ℝ))) := by ring
    _ = (4 / Real.log (n : ℝ)) * ∑ k ∈ Finset.Icc 4 m, (1 : ℝ) / ((k : ℝ) * Real.log (k : ℝ)) := by
        rw [← Finset.mul_sum]
    _ ≤ (4 / Real.log (n : ℝ)) * Real.log (Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_inv_k_logk_le hn) (by positivity)
    _ = 4 * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) := by ring

private lemma sec_bound_piece3 {n : ℕ} (hn : 100 ≤ n) :
    let m := Nat.sqrt (n - 1)
    |∑ k ∈ Finset.Icc 4 m,
      (1 / ((k : ℝ) * (Real.log (n : ℝ) - Real.log (k : ℝ))) - (HAux n k - HAux n (k - 1)))| ≤
      4 / Real.log (n : ℝ) := by
  intro m
  have hln1 : (1 : ℝ) < Real.log (n : ℝ) := one_lt_log_nat (by omega)
  have hln0 : (0 : ℝ) < Real.log (n : ℝ) := by linarith
  calc |∑ k ∈ Finset.Icc 4 m,
        (1 / ((k : ℝ) * (Real.log (n : ℝ) - Real.log (k : ℝ))) - (HAux n k - HAux n (k - 1)))|
      ≤ ∑ k ∈ Finset.Icc 4 m,
        |1 / ((k : ℝ) * (Real.log (n : ℝ) - Real.log (k : ℝ))) - (HAux n k - HAux n (k - 1))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.Icc 4 m,
        (4 / Real.log (n : ℝ)) * (1 / (((k - 1 : ℕ) : ℝ) * (k : ℝ))) := by
        refine Finset.sum_le_sum fun k hk => ?_
        simp only [Finset.mem_Icc] at hk
        have hkm1 : 1 ≤ k - 1 := by omega
        have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
          have : (k - 1) + 1 = k := by omega
          exact_mod_cast this
        have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
        have hkp0 : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hkm1
        have hgap_k := log_gap_half hn hk.2 (by omega)
        have hd_lo : 1 / (k : ℝ) ≤ Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ) := by
          have := one_div_succ_le_log_succ_sub_log hkm1; rwa [hcast] at this
        have hd_hi : Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ) ≤ 1 / ((k - 1 : ℕ) : ℝ) := by
          rw [← hcast]; exact log_succ_sub_log_le hkm1
        set δ := Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)
        set L := Real.log (n : ℝ) - Real.log (k : ℝ)
        have hδ0 : 0 < δ := lt_of_lt_of_le (by positivity) hd_lo
        have hL0 : 0 < L := by linarith
        have hHdiff : HAux n k - HAux n (k - 1) = Real.log (1 + δ / L) := by
          unfold HAux
          rw [show -Real.log L - -Real.log (Real.log (n : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) =
            Real.log (Real.log (n : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) - Real.log L by ring]
          rw [← Real.log_div (by linarith) hL0.ne']
          congr 1; field_simp [δ, L]; ring
        rw [hHdiff, abs_le]
        constructor
        · have hup : Real.log (1 + δ / L) ≤ 1 / (((k - 1 : ℕ) : ℝ) * L) := by
            calc Real.log (1 + δ / L)
                ≤ δ / L := log_one_add_le (by positivity)
              _ ≤ (1 / ((k - 1 : ℕ) : ℝ)) / L := div_le_div_of_nonneg_right hd_hi hL0.le
              _ = 1 / (((k - 1 : ℕ) : ℝ) * L) := by rw [div_div]
          have hdiff : 1 / (((k - 1 : ℕ) : ℝ) * L) - 1 / ((k : ℝ) * L) =
              1 / (((k - 1 : ℕ) : ℝ) * (k : ℝ) * L) := by
            have hk_eq : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := hcast.symm
            field_simp [hkp0.ne', hk0.ne', hL0.ne']; rw [hk_eq]; ring
          have hbound : 1 / (((k - 1 : ℕ) : ℝ) * (k : ℝ) * L) ≤
              (4 / Real.log (n : ℝ)) * (1 / (((k - 1 : ℕ) : ℝ) * (k : ℝ))) := by
            rw [show (4 / Real.log (n : ℝ)) * (1 / (((k - 1 : ℕ) : ℝ) * (k : ℝ))) =
              1 / (((k - 1 : ℕ) : ℝ) * (k : ℝ) * (Real.log (n : ℝ) / 4)) by ring]
            apply div_le_div_of_nonneg_left zero_le_one (by positivity)
            have : Real.log (n : ℝ) / 4 ≤ L := by linarith
            exact mul_le_mul_of_nonneg_left this (by positivity)
          linarith
        · have hlo : 1 / ((k : ℝ) * (L + δ)) ≤ Real.log (1 + δ / L) := by
            have hfrac : (δ / L) / (1 + δ / L) = δ / (L + δ) := by field_simp
            calc 1 / ((k : ℝ) * (L + δ))
                = (1 / (k : ℝ)) / (L + δ) := by rw [div_div]
              _ ≤ δ / (L + δ) := div_le_div_of_nonneg_right hd_lo (by positivity)
              _ = (δ / L) / (1 + δ / L) := hfrac.symm
              _ ≤ Real.log (1 + δ / L) := div_one_add_le_log_one_add (by positivity)
          have hdiff : 1 / ((k : ℝ) * L) - 1 / ((k : ℝ) * (L + δ)) =
              δ / ((k : ℝ) * L * (L + δ)) := by
            field_simp; ring
          have hbound : δ / ((k : ℝ) * L * (L + δ)) ≤
              (4 / Real.log (n : ℝ)) * (1 / (((k - 1 : ℕ) : ℝ) * (k : ℝ))) := by
            calc δ / ((k : ℝ) * L * (L + δ))
                ≤ (1 / ((k - 1 : ℕ) : ℝ)) / ((k : ℝ) * (Real.log (n : ℝ) / 2) * (Real.log (n : ℝ) / 2)) := by
                  apply div_le_div₀ (by positivity) hd_hi (by positivity)
                  have h1 : (k : ℝ) * (Real.log (n : ℝ) / 2) ≤ (k : ℝ) * L :=
                    mul_le_mul_of_nonneg_left hgap_k hk0.le
                  exact mul_le_mul h1 (by linarith) (by positivity) (by positivity)
              _ = (4 / (Real.log (n : ℝ)) ^ 2) * (1 / (((k - 1 : ℕ) : ℝ) * (k : ℝ))) := by ring
              _ ≤ (4 / Real.log (n : ℝ)) * (1 / (((k - 1 : ℕ) : ℝ) * (k : ℝ))) := by
                  apply mul_le_mul_of_nonneg_right _ (by positivity)
                  apply div_le_div_of_nonneg_left (by norm_num) hln0
                  nlinarith
          linarith
    _ = (4 / Real.log (n : ℝ)) * ∑ k ∈ Finset.Icc 4 m, (1 : ℝ) / (((k - 1 : ℕ) : ℝ) * (k : ℝ)) := by
        rw [← Finset.mul_sum]
    _ ≤ (4 / Real.log (n : ℝ)) * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hm4 : 4 ≤ m := Nat.le_sqrt.mpr (by omega)
        have hshift : ∑ k ∈ Finset.Icc 4 m, (1 : ℝ) / (((k - 1 : ℕ) : ℝ) * (k : ℝ)) =
            ∑ k ∈ Finset.range m, (if 3 ≤ k then (1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) else 0) := by
          rw [← Finset.sum_filter]
          have hfilt : (Finset.range m).filter (fun k => 3 ≤ k) = Finset.Icc 3 (m - 1) := by
            ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
          rw [hfilt]
          refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
          · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
          · intro x hx y hy hxy; simp only [Finset.mem_Icc] at hx hy; omega
          · intro k hk; simp only [Finset.mem_Icc] at hk
            exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro k hk; simp only [Finset.mem_Icc] at hk
            have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
              have : (k - 1) + 1 = k := by omega
              exact_mod_cast this
            rw [hcast]
        rw [hshift]
        exact (sum_inv_mul_succ_le m).trans (by norm_num)
    _ = 4 / Real.log (n : ℝ) := by ring

private lemma sec_bound_piece4 {C : ℝ} (hC0 : 0 ≤ C)
    (hPNT : ∀ n : ℕ, 3 ≤ n →
      |piR n - (n : ℝ) / Real.log (n : ℝ)| ≤ C * ((n : ℝ) / (Real.log (n : ℝ)) ^ 2))
    {n : ℕ} (hn : 100 ≤ n) :
    let m := Nat.sqrt (n - 1)
    |∑ k ∈ Finset.Icc 3 (m - 1), (piR k - aAux k) * (fnAux n k - fnAux n (k + 1))| ≤
      (12 * C) * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) := by
  intro m
  have hm9 : 9 ≤ m := Nat.le_sqrt.mpr (by omega)
  have hln0 : (0 : ℝ) < Real.log (n : ℝ) := by linarith [one_lt_log_nat (show 3 ≤ n by omega)]
  have hterm : ∀ k ∈ Finset.Icc 3 (m - 1),
      |(piR k - aAux k) * (fnAux n k - fnAux n (k + 1))| ≤
        (12 * C / Real.log (n : ℝ)) * (1 / (((k + 1 : ℕ) : ℝ) * Real.log (((k + 1 : ℕ) : ℝ)))) := by
    intro k hk
    simp only [Finset.mem_Icc] at hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hlk : (1 : ℝ) < Real.log (k : ℝ) := one_lt_log_nat hk.1
    have hlk1 : (1 : ℝ) < Real.log (((k + 1 : ℕ) : ℝ)) := one_lt_log_nat (by omega)
    have hgap_k := log_gap_half (k := k) hn (by omega) (by omega)
    have hgap_k1 := log_gap_half (k := k + 1) hn (by omega) (by omega)
    have hdiff_f : |fnAux n k - fnAux n (k + 1)| ≤
        6 * Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) + 1) * Real.log (n : ℝ)) := by
      set gk := Real.log (k : ℝ) / (Real.log (n : ℝ) - Real.log (k : ℝ))
      set gk1 := Real.log (((k + 1 : ℕ) : ℝ)) / (Real.log (n : ℝ) - Real.log (((k + 1 : ℕ) : ℝ)))
      have hdk_ne : Real.log (n : ℝ) - Real.log (k : ℝ) ≠ 0 := by linarith
      have hdk1_ne : Real.log (n : ℝ) - Real.log (((k + 1 : ℕ) : ℝ)) ≠ 0 := by linarith
      have hdecomp : fnAux n k - fnAux n (k + 1) =
          gk / ((k : ℝ) * ((k : ℝ) + 1)) - (gk1 - gk) / ((k : ℝ) + 1) := by
        unfold fnAux
        have hc1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
        dsimp only [gk, gk1]
        rw [hc1] at hdk1_ne ⊢
        field_simp [hdk_ne, hdk1_ne]
        ring
      have hgk_bound : 0 ≤ gk ∧ gk ≤ 2 * Real.log (k : ℝ) / Real.log (n : ℝ) := by
        constructor
        · dsimp only [gk]; exact div_nonneg (by linarith) (by linarith)
        · dsimp only [gk]
          calc Real.log (k : ℝ) / (Real.log (n : ℝ) - Real.log (k : ℝ))
              ≤ Real.log (k : ℝ) / (Real.log (n : ℝ) / 2) :=
                div_le_div_of_nonneg_left (by linarith) (by positivity) hgap_k
            _ = 2 * Real.log (k : ℝ) / Real.log (n : ℝ) := by ring
      have hdg_eq : gk1 - gk =
          Real.log (n : ℝ) * (Real.log (((k + 1 : ℕ) : ℝ)) - Real.log (k : ℝ)) /
            ((Real.log (n : ℝ) - Real.log (((k + 1 : ℕ) : ℝ))) *
              (Real.log (n : ℝ) - Real.log (k : ℝ))) := by
        dsimp only [gk, gk1]
        field_simp [hdk_ne, hdk1_ne]
        ring
      have hd_step : Real.log (((k + 1 : ℕ) : ℝ)) - Real.log (k : ℝ) ≤ 1 / (k : ℝ) := by
        push_cast; exact log_succ_sub_log_le (by omega)
      have hd_pos : 0 ≤ Real.log (((k + 1 : ℕ) : ℝ)) - Real.log (k : ℝ) := by
        push_cast
        linarith [one_div_succ_le_log_succ_sub_log (show 1 ≤ k by omega),
          show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
      have hdg_bound : 0 ≤ gk1 - gk ∧ gk1 - gk ≤ 4 / ((k : ℝ) * Real.log (n : ℝ)) := by
        rw [hdg_eq]
        constructor
        · exact div_nonneg (mul_nonneg hln0.le hd_pos) (mul_nonneg (by linarith) (by linarith))
        · calc Real.log (n : ℝ) * (Real.log (((k + 1 : ℕ) : ℝ)) - Real.log (k : ℝ)) /
                ((Real.log (n : ℝ) - Real.log (((k + 1 : ℕ) : ℝ))) *
                  (Real.log (n : ℝ) - Real.log (k : ℝ)))
              ≤ Real.log (n : ℝ) * (1 / (k : ℝ)) /
                  ((Real.log (n : ℝ) / 2) * (Real.log (n : ℝ) / 2)) := by
                apply div_le_div₀ (by positivity)
                  (mul_le_mul_of_nonneg_left hd_step hln0.le) (by positivity)
                  (mul_le_mul hgap_k1 hgap_k (by positivity) (by linarith))
            _ = 4 / ((k : ℝ) * Real.log (n : ℝ)) := by field_simp; ring
      rw [hdecomp]
      calc |gk / ((k : ℝ) * ((k : ℝ) + 1)) - (gk1 - gk) / ((k : ℝ) + 1)|
          ≤ |gk / ((k : ℝ) * ((k : ℝ) + 1))| + |(gk1 - gk) / ((k : ℝ) + 1)| := abs_sub _ _
        _ = gk / ((k : ℝ) * ((k : ℝ) + 1)) + (gk1 - gk) / ((k : ℝ) + 1) := by
            rw [abs_of_nonneg (div_nonneg hgk_bound.1 (by positivity)),
              abs_of_nonneg (div_nonneg hdg_bound.1 (by positivity))]
        _ ≤ (2 * Real.log (k : ℝ) / Real.log (n : ℝ)) / ((k : ℝ) * ((k : ℝ) + 1)) +
              (4 / ((k : ℝ) * Real.log (n : ℝ))) / ((k : ℝ) + 1) :=
            add_le_add (div_le_div_of_nonneg_right hgk_bound.2 (by positivity))
              (div_le_div_of_nonneg_right hdg_bound.2 (by positivity))
        _ = (2 * Real.log (k : ℝ) + 4) / ((k : ℝ) * ((k : ℝ) + 1) * Real.log (n : ℝ)) := by
            field_simp
        _ ≤ (6 * Real.log (k : ℝ)) / ((k : ℝ) * ((k : ℝ) + 1) * Real.log (n : ℝ)) :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hlog_double : Real.log (((k + 1 : ℕ) : ℝ)) ≤ 2 * Real.log (k : ℝ) := by
      have hsq : (((k + 1 : ℕ) : ℝ)) ≤ (k : ℝ) ^ 2 := by
        have : k + 1 ≤ k ^ 2 := by nlinarith [hk.1]
        exact_mod_cast this
      calc Real.log (((k + 1 : ℕ) : ℝ))
          ≤ Real.log ((k : ℝ) ^ 2) := Real.log_le_log (by positivity) hsq
        _ = 2 * Real.log (k : ℝ) := by rw [Real.log_pow]; ring
    rw [abs_mul]
    calc |piR k - aAux k| * |fnAux n k - fnAux n (k + 1)|
        ≤ (C * ((k : ℝ) / (Real.log (k : ℝ)) ^ 2)) *
            (6 * Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) + 1) * Real.log (n : ℝ))) :=
          mul_le_mul (hPNT k hk.1) hdiff_f (abs_nonneg _) (by positivity)
      _ = (6 * C / Real.log (n : ℝ)) * (1 / (((k : ℝ) + 1) * Real.log (k : ℝ))) := by
          have hlk_ne : Real.log (k : ℝ) ≠ 0 := by linarith
          field_simp
      _ ≤ (12 * C / Real.log (n : ℝ)) *
            (1 / (((k + 1 : ℕ) : ℝ) * Real.log (((k + 1 : ℕ) : ℝ)))) := by
          rw [show (12 * C / Real.log (n : ℝ)) * (1 / (((k + 1 : ℕ) : ℝ) * Real.log (((k + 1 : ℕ) : ℝ)))) =
            (6 * C / Real.log (n : ℝ)) * (1 / (((k + 1 : ℕ) : ℝ) * (Real.log (((k + 1 : ℕ) : ℝ)) / 2))) by ring]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hpos_den : 0 < ((k + 1 : ℕ) : ℝ) * (Real.log (((k + 1 : ℕ) : ℝ)) / 2) := by
            have : 0 < Real.log (((k + 1 : ℕ) : ℝ)) / 2 := by linarith
            positivity
          apply div_le_div_of_nonneg_left zero_le_one hpos_den
          have hc1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
          rw [hc1] at hlog_double ⊢
          nlinarith
  calc |∑ k ∈ Finset.Icc 3 (m - 1), (piR k - aAux k) * (fnAux n k - fnAux n (k + 1))|
      ≤ ∑ k ∈ Finset.Icc 3 (m - 1), |(piR k - aAux k) * (fnAux n k - fnAux n (k + 1))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.Icc 3 (m - 1),
          (12 * C / Real.log (n : ℝ)) * (1 / (((k + 1 : ℕ) : ℝ) * Real.log (((k + 1 : ℕ) : ℝ)))) :=
        Finset.sum_le_sum hterm
    _ = (12 * C / Real.log (n : ℝ)) *
          ∑ k ∈ Finset.Icc 3 (m - 1), (1 : ℝ) / (((k + 1 : ℕ) : ℝ) * Real.log (((k + 1 : ℕ) : ℝ))) := by
        rw [← Finset.mul_sum]
    _ = (12 * C / Real.log (n : ℝ)) *
          ∑ j ∈ Finset.Icc 4 m, (1 : ℝ) / ((j : ℝ) * Real.log (j : ℝ)) := by
        congr 1
        refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
        · intro x hx y hy hxy; omega
        · intro j hj; simp only [Finset.mem_Icc] at hj
          exact ⟨j - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k _; rfl
    _ ≤ (12 * C / Real.log (n : ℝ)) * Real.log (Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_inv_k_logk_le hn) (by positivity)
    _ = (12 * C) * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) := by ring

private lemma sum_log_div_p_mul_log_sub_tendsto {C : ℝ} (hC0 : 0 ≤ C)
    (hPNT : ∀ n : ℕ, 3 ≤ n →
      |piR n - (n : ℝ) / Real.log (n : ℝ)| ≤ C * ((n : ℝ) / (Real.log (n : ℝ)) ^ 2)) :
    Tendsto (fun n : ℕ =>
        ∑ p ∈ (Finset.Icc 1 (Nat.sqrt (n - 1))).filter Nat.Prime, fnAux n p)
      atTop (𝓝 (Real.log 2)) := by
  have hmain_lim : Tendsto (fun n : ℕ =>
      Real.log ((Real.log (n : ℝ) - Real.log 3) /
        (Real.log (n : ℝ) - Real.log ((Nat.sqrt (n - 1) : ℕ) : ℝ)))) atTop (𝓝 (Real.log 2)) := by
    have hnum : Tendsto (fun n : ℕ => 1 - Real.log 3 / Real.log (n : ℝ)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_log_nat_atTop)
    have hden : Tendsto (fun n : ℕ =>
        1 - Real.log ((Nat.sqrt (n - 1) : ℕ) : ℝ) / Real.log (n : ℝ)) atTop (𝓝 (1 / 2)) := by
      have := (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_log_sqrt_pred_div_log
      convert this using 1; norm_num
    have hquot : Tendsto (fun n : ℕ =>
        (Real.log (n : ℝ) - Real.log 3) /
          (Real.log (n : ℝ) - Real.log ((Nat.sqrt (n - 1) : ℕ) : ℝ))) atTop (𝓝 2) := by
      have hdiv : Tendsto (fun n : ℕ =>
          (1 - Real.log 3 / Real.log (n : ℝ)) /
            (1 - Real.log ((Nat.sqrt (n - 1) : ℕ) : ℝ) / Real.log (n : ℝ)))
          atTop (𝓝 (1 / (1 / 2 : ℝ))) :=
        hnum.div hden (by norm_num)
      have hdiv' : Tendsto (fun n : ℕ =>
          (1 - Real.log 3 / Real.log (n : ℝ)) /
            (1 - Real.log ((Nat.sqrt (n - 1) : ℕ) : ℝ) / Real.log (n : ℝ))) atTop (𝓝 2) := by
        convert hdiv using 1; norm_num
      refine hdiv'.congr' ?_
      filter_upwards [eventually_ge_atTop 100] with n hn
      have hln0 : (Real.log (n : ℝ)) ≠ 0 :=
        (by linarith [one_lt_log_nat (show 3 ≤ n by omega)] : (0 : ℝ) < _).ne'
      field_simp
    exact (Real.continuousAt_log (by norm_num)).tendsto.comp hquot
  suffices hdiff : Tendsto (fun n : ℕ =>
      (∑ p ∈ (Finset.Icc 1 (Nat.sqrt (n - 1))).filter Nat.Prime, fnAux n p) -
        Real.log ((Real.log (n : ℝ) - Real.log 3) /
          (Real.log (n : ℝ) - Real.log ((Nat.sqrt (n - 1) : ℕ) : ℝ)))) atTop (𝓝 0) by
    have := hdiff.add hmain_lim
    simpa [sub_add_cancel] using this
  have hzero : Tendsto (fun n : ℕ =>
      (10 + 4 * C) / Real.log (n : ℝ) +
        (4 + 12 * C) * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (10 + 4 * C) / Real.log (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_log_nat_atTop
    have h2 : Tendsto (fun n : ℕ =>
        (4 + 12 * C) * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))) atTop (𝓝 0) := by
      simpa using tendsto_log_log_div_log_nat.const_mul (4 + 12 * C)
    simpa using h1.add h2
  refine squeeze_zero_norm' ?_ hzero
  filter_upwards [eventually_ge_atTop 100] with n hn
  set m := Nat.sqrt (n - 1)
  have hm9 : 9 ≤ m := Nat.le_sqrt.mpr (by omega)
  have hln0 : (0 : ℝ) < Real.log (n : ℝ) := by linarith [one_lt_log_nat (show 3 ≤ n by omega)]
  have hgap_m : Real.log (n : ℝ) / 2 ≤ Real.log (n : ℝ) - Real.log (m : ℝ) :=
    log_gap_half hn le_rfl (by omega)
  have hgap_3 : Real.log (n : ℝ) / 2 ≤ Real.log (n : ℝ) - Real.log 3 := by
    have := log_gap_half hn (show 3 ≤ m by omega) (by omega)
    norm_num at this; exact this
  rw [sum_primes_eq_sum_diff (fnAux n) m (by omega)]
  rw [sum_by_parts (fnAux n) m (by omega)]
  have hsplit_pi : ∑ k ∈ Finset.Icc 3 (m - 1), piR k * (fnAux n k - fnAux n (k + 1)) =
      (∑ k ∈ Finset.Icc 3 (m - 1), aAux k * (fnAux n k - fnAux n (k + 1))) +
        (∑ k ∈ Finset.Icc 3 (m - 1), (piR k - aAux k) * (fnAux n k - fnAux n (k + 1))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hsplit_pi]
  have hrev_sbp : ∑ k ∈ Finset.Icc 3 (m - 1), aAux k * (fnAux n k - fnAux n (k + 1)) =
      aAux 3 * fnAux n 3 - aAux m * fnAux n m +
        ∑ k ∈ Finset.Icc 4 m, (aAux k - aAux (k - 1)) * fnAux n k := by
    have hind : ∀ N : ℕ, 4 ≤ N →
        ∑ k ∈ Finset.Icc 3 (N - 1), aAux k * (fnAux n k - fnAux n (k + 1)) =
          aAux 3 * fnAux n 3 - aAux N * fnAux n N +
            ∑ k ∈ Finset.Icc 4 N, (aAux k - aAux (k - 1)) * fnAux n k := by
      intro N hN
      induction N with
      | zero => omega
      | succ r ih =>
        rcases eq_or_lt_of_le hN with h4 | hgt
        · have hr : r = 3 := by omega
          subst hr; simp; ring
        · have hr4 : 4 ≤ r := by omega
          have hsub : r + 1 - 1 = r := by omega
          have hs1 : Finset.Icc 3 r = insert r (Finset.Icc 3 (r - 1)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hn1 : r ∉ Finset.Icc 3 (r - 1) := by simp; omega
          have hs2 : Finset.Icc 4 (r + 1) = insert (r + 1) (Finset.Icc 4 r) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hn2 : r + 1 ∉ Finset.Icc 4 r := by simp
          rw [hsub, hs1, Finset.sum_insert hn1, ih hr4, hs2, Finset.sum_insert hn2, hsub]
          ring
    exact hind m (by omega)
  rw [hrev_sbp]
  have htel_H : Real.log ((Real.log (n : ℝ) - Real.log 3) /
        (Real.log (n : ℝ) - Real.log (m : ℝ))) =
      ∑ k ∈ Finset.Icc 4 m, (HAux n k - HAux n (k - 1)) := by
    have h1 := sum_telescope_Icc (HAux n) 3 (m - 1) (by omega)
    have hshift : ∑ k ∈ Finset.Icc 4 m, (HAux n k - HAux n (k - 1)) =
        ∑ k ∈ Finset.Icc 3 (m - 1), (HAux n (k + 1) - HAux n k) := by
      refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
      · intro x hx y hy hxy; simp only [Finset.mem_Icc] at hx hy; omega
      · intro k hk; simp only [Finset.mem_Icc] at hk
        exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk; simp only [Finset.mem_Icc] at hk
        have : k - 1 + 1 = k := by omega
        rw [this]
    rw [hshift, h1]
    have hm1 : m - 1 + 1 = m := by omega
    rw [hm1]
    unfold HAux
    rw [Real.log_div (by linarith) (by linarith)]
    norm_num; ring
  rw [htel_H]
  have hsum_comb :
      (∑ k ∈ Finset.Icc 4 m, (aAux k - aAux (k - 1)) * fnAux n k) -
        ∑ k ∈ Finset.Icc 4 m, (HAux n k - HAux n (k - 1)) =
      (∑ k ∈ Finset.Icc 4 m, ((aAux k - aAux (k - 1)) - 1 / Real.log (k : ℝ)) * fnAux n k) +
        ∑ k ∈ Finset.Icc 4 m,
          (1 / ((k : ℝ) * (Real.log (n : ℝ) - Real.log (k : ℝ))) - (HAux n k - HAux n (k - 1))) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_Icc] at hk
    have hlk0 : Real.log (k : ℝ) ≠ 0 :=
      (by linarith [one_lt_log_nat (show 3 ≤ k by omega)] : (0 : ℝ) < _).ne'
    unfold fnAux
    field_simp [hlk0]
    ring
  have hrearr :
      fnAux n 2 + (piR m * fnAux n m - piR 2 * fnAux n 3 +
        (aAux 3 * fnAux n 3 - aAux m * fnAux n m +
          ∑ k ∈ Finset.Icc 4 m, (aAux k - aAux (k - 1)) * fnAux n k +
          ∑ k ∈ Finset.Icc 3 (m - 1), (piR k - aAux k) * (fnAux n k - fnAux n (k + 1)))) -
        ∑ k ∈ Finset.Icc 4 m, (HAux n k - HAux n (k - 1)) =
      (fnAux n 2 - piR 2 * fnAux n 3 + aAux 3 * fnAux n 3 + (piR m - aAux m) * fnAux n m) +
        (∑ k ∈ Finset.Icc 4 m, ((aAux k - aAux (k - 1)) - 1 / Real.log (k : ℝ)) * fnAux n k) +
        (∑ k ∈ Finset.Icc 4 m,
          (1 / ((k : ℝ) * (Real.log (n : ℝ) - Real.log (k : ℝ))) - (HAux n k - HAux n (k - 1)))) +
        (∑ k ∈ Finset.Icc 3 (m - 1), (piR k - aAux k) * (fnAux n k - fnAux n (k + 1))) := by
    linarith
  rw [Real.norm_eq_abs, hrearr]
  have hb1 := sec_bound_piece1 hC0 hPNT hn
  have hb2 := sec_bound_piece2 hn
  have hb3 := sec_bound_piece3 hn
  have hb4 := sec_bound_piece4 hC0 hPNT hn
  have htri1 := abs_add_le
    ((fnAux n 2 - piR 2 * fnAux n 3 + aAux 3 * fnAux n 3 + (piR m - aAux m) * fnAux n m) +
      (∑ k ∈ Finset.Icc 4 m, ((aAux k - aAux (k - 1)) - 1 / Real.log (k : ℝ)) * fnAux n k) +
      (∑ k ∈ Finset.Icc 4 m,
        (1 / ((k : ℝ) * (Real.log (n : ℝ) - Real.log (k : ℝ))) - (HAux n k - HAux n (k - 1)))))
    (∑ k ∈ Finset.Icc 3 (m - 1), (piR k - aAux k) * (fnAux n k - fnAux n (k + 1)))
  have htri2 := abs_add_le
    ((fnAux n 2 - piR 2 * fnAux n 3 + aAux 3 * fnAux n 3 + (piR m - aAux m) * fnAux n m) +
      (∑ k ∈ Finset.Icc 4 m, ((aAux k - aAux (k - 1)) - 1 / Real.log (k : ℝ)) * fnAux n k))
    (∑ k ∈ Finset.Icc 4 m,
      (1 / ((k : ℝ) * (Real.log (n : ℝ) - Real.log (k : ℝ))) - (HAux n k - HAux n (k - 1))))
  have htri3 := abs_add_le
    (fnAux n 2 - piR 2 * fnAux n 3 + aAux 3 * fnAux n 3 + (piR m - aAux m) * fnAux n m)
    (∑ k ∈ Finset.Icc 4 m, ((aAux k - aAux (k - 1)) - 1 / Real.log (k : ℝ)) * fnAux n k)
  have halg1 : (6 + 4 * C) / Real.log (n : ℝ) + 4 / Real.log (n : ℝ) =
      (10 + 4 * C) / Real.log (n : ℝ) := by ring
  have halg2 : 4 * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) +
      (12 * C) * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) =
      (4 + 12 * C) * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) := by ring
  linarith

/-! ### Part 6: Final assembly -/

private lemma abs_floor_div_log_sub {k : ℕ} {x : ℝ} (hk : 3 ≤ k)
    (hlo : (k : ℝ) ≤ x) (hhi : x ≤ (k : ℝ) + 1) :
    |(k : ℝ) / Real.log (k : ℝ) - x / Real.log x| ≤ 3 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hx0 : 0 < x := by linarith
  have hlk1 : (1 : ℝ) < Real.log (k : ℝ) := one_lt_log_nat hk
  have hlx1 : (1 : ℝ) < Real.log x := hlk1.trans_le (Real.log_le_log hk0 hlo)
  have h1 : |(k : ℝ) / Real.log (k : ℝ) - x / Real.log (k : ℝ)| ≤ 1 := by
    rw [show (k : ℝ) / Real.log (k : ℝ) - x / Real.log (k : ℝ) = -(x - k) / Real.log (k : ℝ) by ring]
    rw [abs_div, abs_neg, abs_of_nonneg (by linarith), abs_of_pos (by linarith)]
    exact (div_le_one (by linarith)).mpr (by linarith)
  have h2 : |x / Real.log (k : ℝ) - x / Real.log x| ≤ 2 := by
    have heq : x / Real.log (k : ℝ) - x / Real.log x =
        x * (Real.log x - Real.log (k : ℝ)) / (Real.log (k : ℝ) * Real.log x) := by
      field_simp [show Real.log (k : ℝ) ≠ 0 by linarith, show Real.log x ≠ 0 by linarith]
    rw [heq]
    have hlog_sub_nonneg : 0 ≤ Real.log x - Real.log (k : ℝ) :=
      sub_nonneg.mpr (Real.log_le_log hk0 hlo)
    have hlog_sub_le : Real.log x - Real.log (k : ℝ) ≤ 1 / (k : ℝ) := by
      rw [← Real.log_div hx0.ne' hk0.ne']
      have := Real.log_le_sub_one_of_pos (show 0 < x / (k : ℝ) by positivity)
      have hdiv : x / (k : ℝ) - 1 ≤ 1 / (k : ℝ) := by
        rw [show x / (k : ℝ) - 1 = (x - k) / (k : ℝ) by field_simp]
        exact div_le_div_of_nonneg_right (by linarith) hk0.le
      linarith
    rw [abs_of_nonneg (div_nonneg (mul_nonneg hx0.le hlog_sub_nonneg) (by positivity))]
    have hnum : x * (Real.log x - Real.log (k : ℝ)) ≤ 2 := by
      have hx2 : x ≤ 2 * (k : ℝ) := by
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
        linarith
      calc x * (Real.log x - Real.log (k : ℝ))
          ≤ (2 * (k : ℝ)) * (1 / (k : ℝ)) :=
            mul_le_mul hx2 hlog_sub_le hlog_sub_nonneg (by positivity)
        _ = 2 := by field_simp
    have hden : (1 : ℝ) ≤ Real.log (k : ℝ) * Real.log x := by nlinarith
    calc x * (Real.log x - Real.log (k : ℝ)) / (Real.log (k : ℝ) * Real.log x)
        ≤ 2 / 1 := div_le_div₀ (by norm_num) hnum zero_lt_one hden
      _ = 2 := by ring
  calc |(k : ℝ) / Real.log (k : ℝ) - x / Real.log x|
      = |((k : ℝ) / Real.log (k : ℝ) - x / Real.log (k : ℝ)) +
          (x / Real.log (k : ℝ) - x / Real.log x)| := by ring_nf
    _ ≤ |(k : ℝ) / Real.log (k : ℝ) - x / Real.log (k : ℝ)| +
        |x / Real.log (k : ℝ) - x / Real.log x| := abs_add_le _ _
    _ ≤ 3 := by linarith

private lemma nat_le_pow_four_of_lt_succ_sq {n k : ℕ} (hk : 3 ≤ k) (h : n ≤ (k + 1) * (k + 1)) :
    n ≤ k ^ 4 := by
  have h1 : k + 1 ≤ k * k := by nlinarith
  have h2 : (k + 1) * (k + 1) ≤ (k * k) * (k * k) := Nat.mul_le_mul h1 h1
  have h4 : k ^ 4 = (k * k) * (k * k) := by ring
  omega

private lemma piece_T1 {C : ℝ} (_hC0 : 0 ≤ C)
    (hPNT : ∀ n : ℕ, 3 ≤ n →
      |piR n - (n : ℝ) / Real.log (n : ℝ)| ≤ C * ((n : ℝ) / (Real.log (n : ℝ)) ^ 2)) :
    Tendsto (fun n : ℕ => piR n / ((n : ℝ) / Real.log (n : ℝ))) atTop (𝓝 1) := by
  suffices h : Tendsto (fun n : ℕ => piR n / ((n : ℝ) / Real.log (n : ℝ)) - 1) atTop (𝓝 0) by
    simpa using h.add (tendsto_const_nhds (x := (1 : ℝ)))
  refine squeeze_zero_norm' ?_ (show Tendsto (fun n : ℕ => C / Real.log (n : ℝ)) atTop (𝓝 0) from
    tendsto_const_nhds.div_atTop tendsto_log_nat_atTop)
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hln0 : (0 : ℝ) < Real.log (n : ℝ) := by linarith [one_lt_log_nat hn]
  have hden0 : (0 : ℝ) < (n : ℝ) / Real.log (n : ℝ) := by positivity
  rw [Real.norm_eq_abs, show piR n / ((n : ℝ) / Real.log (n : ℝ)) - 1 =
    (piR n - (n : ℝ) / Real.log (n : ℝ)) / ((n : ℝ) / Real.log (n : ℝ)) by field_simp]
  rw [abs_div, abs_of_pos hden0]
  calc |piR n - (n : ℝ) / Real.log (n : ℝ)| / ((n : ℝ) / Real.log (n : ℝ))
      ≤ (C * ((n : ℝ) / (Real.log (n : ℝ)) ^ 2)) / ((n : ℝ) / Real.log (n : ℝ)) :=
        div_le_div_of_nonneg_right (hPNT n hn) hden0.le
    _ = C / Real.log (n : ℝ) := by field_simp

private lemma piece_T2 :
    Tendsto (fun n : ℕ => piR (Nat.sqrt n) / ((n : ℝ) / Real.log (n : ℝ))) atTop (𝓝 0) := by
  have hlog_div_sqrt_nat : Tendsto (fun n : ℕ => Real.log (n : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
    tendsto_log_div_sqrt.comp tendsto_natCast_atTop_atTop
  refine squeeze_zero_norm' ?_ hlog_div_sqrt_nat
  filter_upwards [eventually_ge_atTop 4] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hln0 : (0 : ℝ) < Real.log (n : ℝ) := by linarith [one_lt_log_nat (show 3 ≤ n by omega)]
  have hpi_le : piR (Nat.sqrt n) ≤ (Nat.sqrt n : ℝ) := by
    unfold piR
    rw [primeCounting_eq_card_Icc]
    have hcard := Finset.card_filter_le (Finset.Icc 1 (Nat.sqrt n)) Nat.Prime
    simp only [Nat.card_Icc] at hcard
    have : Nat.sqrt n + 1 - 1 = Nat.sqrt n := by omega
    rw [this] at hcard
    exact_mod_cast hcard
  have hsq_le : (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) hn0.le]
    have h1 : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
    have h2 : Nat.sqrt n ^ 2 ≤ n := by rw [sq]; exact h1
    exact_mod_cast h2
  rw [Real.norm_of_nonneg (div_nonneg (piR_nonneg _) (by positivity))]
  calc piR (Nat.sqrt n) / ((n : ℝ) / Real.log (n : ℝ))
      ≤ Real.sqrt (n : ℝ) / ((n : ℝ) / Real.log (n : ℝ)) :=
        div_le_div_of_nonneg_right (hpi_le.trans hsq_le) (by positivity)
    _ = Real.log (n : ℝ) / Real.sqrt (n : ℝ) := by
        have hs : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn0).ne'
        field_simp; rw [Real.sq_sqrt hn0.le]

private lemma piece_T3 {C : ℝ} (hC0 : 0 ≤ C)
    (hPNT : ∀ n : ℕ, 3 ≤ n →
      |piR n - (n : ℝ) / Real.log (n : ℝ)| ≤ C * ((n : ℝ) / (Real.log (n : ℝ)) ^ 2)) :
    Tendsto (fun n : ℕ =>
      (((Finset.Icc 1 (Nat.sqrt (n - 1))).filter Nat.Prime).card : ℝ) * piR (Nat.sqrt n) /
        ((n : ℝ) / Real.log (n : ℝ))) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (show Tendsto (fun n : ℕ => (16 * (1 + C) ^ 2) / Real.log (n : ℝ)) atTop (𝓝 0) from
    tendsto_const_nhds.div_atTop tendsto_log_nat_atTop)
  filter_upwards [eventually_ge_atTop 100] with n hn
  set s := Nat.sqrt n with hs_def
  have hs9 : 9 ≤ s := Nat.le_sqrt.mpr (by omega)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hln0 : (0 : ℝ) < Real.log (n : ℝ) := by linarith [one_lt_log_nat (show 3 ≤ n by omega)]
  have hcard_le : (((Finset.Icc 1 (Nat.sqrt (n - 1))).filter Nat.Prime).card : ℝ) ≤ piR s := by
    unfold piR
    rw [← primeCounting_eq_card_Icc]
    exact_mod_cast Nat.monotone_primeCounting (Nat.sqrt_le_sqrt (Nat.sub_le n 1))
  have hlog_s : Real.log (n : ℝ) / 4 ≤ Real.log (s : ℝ) := by
    have hs4 : (n : ℝ) ≤ (s : ℝ) ^ 4 := by
      have hlt : n < (s + 1) * (s + 1) := by rw [hs_def]; exact Nat.lt_succ_sqrt n
      exact_mod_cast nat_le_pow_four_of_lt_succ_sq (by omega) hlt.le
    have hs0 : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
    have : Real.log (n : ℝ) ≤ 4 * Real.log (s : ℝ) := by
      calc Real.log (n : ℝ) ≤ Real.log ((s : ℝ) ^ 4) := Real.log_le_log hn0 hs4
        _ = 4 * Real.log (s : ℝ) := by rw [Real.log_pow]; ring
    linarith
  have hpi_s : piR s ≤ 4 * (1 + C) * (s : ℝ) / Real.log (n : ℝ) := by
    have hs0 : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
    have hls1 : (1 : ℝ) < Real.log (s : ℝ) := one_lt_log_nat (by omega)
    have hup := (abs_le.mp (hPNT s (by omega))).2
    have hsq : (s : ℝ) / (Real.log (s : ℝ)) ^ 2 ≤ (s : ℝ) / Real.log (s : ℝ) := by
      apply div_le_div_of_nonneg_left hs0.le (by linarith); nlinarith
    have h1 : piR s ≤ (1 + C) * ((s : ℝ) / Real.log (s : ℝ)) := by nlinarith
    calc piR s ≤ (1 + C) * ((s : ℝ) / Real.log (s : ℝ)) := h1
      _ ≤ (1 + C) * ((s : ℝ) / (Real.log (n : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hs0.le (by positivity) hlog_s) (by positivity)
      _ = 4 * (1 + C) * (s : ℝ) / Real.log (n : ℝ) := by ring
  have hss : (s : ℝ) * (s : ℝ) ≤ (n : ℝ) := by
    have : s * s ≤ n := by rw [hs_def]; exact Nat.sqrt_le n
    exact_mod_cast this
  rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (piR_nonneg _)) (by positivity))]
  calc (((Finset.Icc 1 (Nat.sqrt (n - 1))).filter Nat.Prime).card : ℝ) * piR s /
          ((n : ℝ) / Real.log (n : ℝ))
      ≤ (piR s * piR s) / ((n : ℝ) / Real.log (n : ℝ)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcard_le (piR_nonneg _)) (by positivity)
    _ ≤ ((4 * (1 + C) * (s : ℝ) / Real.log (n : ℝ)) * (4 * (1 + C) * (s : ℝ) / Real.log (n : ℝ))) /
          ((n : ℝ) / Real.log (n : ℝ)) :=
        div_le_div_of_nonneg_right (mul_le_mul hpi_s hpi_s (piR_nonneg _) (by positivity)) (by positivity)
    _ = (16 * (1 + C) ^ 2) * ((s : ℝ) * (s : ℝ) / (n : ℝ)) / Real.log (n : ℝ) := by field_simp; ring
    _ ≤ (16 * (1 + C) ^ 2) * 1 / Real.log (n : ℝ) := by
        apply div_le_div_of_nonneg_right _ hln0.le
        exact mul_le_mul_of_nonneg_left ((div_le_one hn0).mpr hss) (by positivity)
    _ = 16 * (1 + C) ^ 2 / Real.log (n : ℝ) := by ring

private lemma piece_T4_term {C : ℝ} (hC0 : 0 ≤ C)
    (hPNT : ∀ n : ℕ, 3 ≤ n →
      |piR n - (n : ℝ) / Real.log (n : ℝ)| ≤ C * ((n : ℝ) / (Real.log (n : ℝ)) ^ 2))
    {n p : ℕ} (hn : 100 ≤ n) (hp : p ∈ (Finset.Icc 1 (Nat.sqrt (n - 1))).filter Nat.Prime) :
    |piR (n / p) - (n : ℝ) / ((p : ℝ) * Real.log ((n : ℝ) / (p : ℝ)))| ≤
      16 * C * (n : ℝ) / ((p : ℝ) * (Real.log (n : ℝ)) ^ 2) + 3 := by
  set m := Nat.sqrt (n - 1) with hm_def
  have hm9 : 9 ≤ m := Nat.le_sqrt.mpr (by omega)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hln0 : (0 : ℝ) < Real.log (n : ℝ) := by linarith [one_lt_log_nat (show 3 ≤ n by omega)]
  simp only [Finset.mem_filter, Finset.mem_Icc] at hp
  have hp_pos : 0 < p := hp.2.pos
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp_pos
  set k := n / p
  have hkm : m ≤ k := by
    rw [Nat.le_div_iff_mul_le hp_pos]
    have hpm : p ≤ m := hp.1.2
    have hmm : m * m ≤ n := by rw [hm_def]; exact (Nat.sqrt_le (n - 1)).trans (Nat.sub_le n 1)
    nlinarith
  have hk3 : 3 ≤ k := by omega
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hx_lo : (k : ℝ) ≤ (n : ℝ) / (p : ℝ) := by
    rw [le_div_iff₀ hp0]
    exact_mod_cast Nat.div_mul_le_self n p
  have hx_hi : (n : ℝ) / (p : ℝ) ≤ (k : ℝ) + 1 := by
    rw [div_le_iff₀ hp0]
    have hlt : n < (n / p + 1) * p := by
      have := Nat.div_add_mod n p
      have := Nat.mod_lt n hp_pos
      nlinarith
    exact_mod_cast hlt.le
  have hlog_k : Real.log (n : ℝ) / 4 ≤ Real.log (k : ℝ) := by
    have hk4 : (n : ℝ) ≤ (k : ℝ) ^ 4 := by
      have hlt : n - 1 < (m + 1) * (m + 1) := by rw [hm_def]; exact Nat.lt_succ_sqrt (n - 1)
      have hle_m : n ≤ (m + 1) * (m + 1) := by omega
      have hle_k : n ≤ (k + 1) * (k + 1) := hle_m.trans (Nat.mul_le_mul (by omega) (by omega))
      exact_mod_cast nat_le_pow_four_of_lt_succ_sq hk3 hle_k
    have : Real.log (n : ℝ) ≤ 4 * Real.log (k : ℝ) := by
      calc Real.log (n : ℝ) ≤ Real.log ((k : ℝ) ^ 4) := Real.log_le_log hn0 hk4
        _ = 4 * Real.log (k : ℝ) := by rw [Real.log_pow]; ring
    linarith
  have h1 : |piR k - (k : ℝ) / Real.log (k : ℝ)| ≤
      16 * C * (n : ℝ) / ((p : ℝ) * (Real.log (n : ℝ)) ^ 2) := by
    calc |piR k - (k : ℝ) / Real.log (k : ℝ)|
        ≤ C * ((k : ℝ) / (Real.log (k : ℝ)) ^ 2) := hPNT k hk3
      _ ≤ C * (((n : ℝ) / (p : ℝ)) / (Real.log (n : ℝ) / 4) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ hC0
          apply div_le_div₀ (by positivity) hx_lo (by positivity)
          exact pow_le_pow_left₀ (by positivity) hlog_k 2
      _ = 16 * C * (n : ℝ) / ((p : ℝ) * (Real.log (n : ℝ)) ^ 2) := by ring
  have h2 : |(k : ℝ) / Real.log (k : ℝ) - ((n : ℝ) / (p : ℝ)) / Real.log ((n : ℝ) / (p : ℝ))| ≤ 3 :=
    abs_floor_div_log_sub hk3 hx_lo hx_hi
  have hrew : (n : ℝ) / ((p : ℝ) * Real.log ((n : ℝ) / (p : ℝ))) =
      ((n : ℝ) / (p : ℝ)) / Real.log ((n : ℝ) / (p : ℝ)) := by ring
  rw [hrew]
  calc |piR k - ((n : ℝ) / (p : ℝ)) / Real.log ((n : ℝ) / (p : ℝ))|
      = |(piR k - (k : ℝ) / Real.log (k : ℝ)) +
          ((k : ℝ) / Real.log (k : ℝ) - ((n : ℝ) / (p : ℝ)) / Real.log ((n : ℝ) / (p : ℝ)))| := by ring_nf
    _ ≤ |piR k - (k : ℝ) / Real.log (k : ℝ)| +
        |(k : ℝ) / Real.log (k : ℝ) - ((n : ℝ) / (p : ℝ)) / Real.log ((n : ℝ) / (p : ℝ))| := abs_add_le _ _
    _ ≤ 16 * C * (n : ℝ) / ((p : ℝ) * (Real.log (n : ℝ)) ^ 2) + 3 := add_le_add h1 h2

private lemma piece_T4_split (C x L : ℝ) (m : ℕ) :
    ∑ p ∈ (Finset.Icc 1 m).filter Nat.Prime, (16 * C * x / ((p : ℝ) * L ^ 2) + 3) =
      (16 * C * x / L ^ 2) * Sinv m + 3 * (((Finset.Icc 1 m).filter Nat.Prime).card : ℝ) := by
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm _ (3 : ℝ)]
  congr 1
  unfold Sinv
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [div_mul_div_comm, mul_one, mul_comm (L ^ 2)]

private lemma piece_T4_alg (C x L S : ℝ) (hx : 0 < x) (hL : L ≠ 0) :
    ((16 * C * x / L ^ 2) * S + 3 * Real.sqrt x) / (x / L) =
      16 * C * (S / L) + 3 * (L / Real.sqrt x) := by
  have hs : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  rw [add_div]
  congr 1
  · field_simp [hx.ne', hL]
  · calc 3 * Real.sqrt x / (x / L)
        = 3 * Real.sqrt x * L / x := by rw [div_div_eq_mul_div]
      _ = 3 * Real.sqrt x * L / (Real.sqrt x * Real.sqrt x) := by rw [Real.mul_self_sqrt hx.le]
      _ = 3 * (L / Real.sqrt x) := by field_simp [hs]

private lemma piece_T4 {C : ℝ} (hC0 : 0 ≤ C)
    (hPNT : ∀ n : ℕ, 3 ≤ n →
      |piR n - (n : ℝ) / Real.log (n : ℝ)| ≤ C * ((n : ℝ) / (Real.log (n : ℝ)) ^ 2))
    (hSinv_div_log : Tendsto (fun n : ℕ => Sinv (Nat.sqrt (n - 1)) / Real.log (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ =>
      (∑ p ∈ (Finset.Icc 1 (Nat.sqrt (n - 1))).filter Nat.Prime,
        (piR (n / p) - (n : ℝ) / ((p : ℝ) * Real.log ((n : ℝ) / (p : ℝ))))) /
        ((n : ℝ) / Real.log (n : ℝ))) atTop (𝓝 0) := by
  have hlog_div_sqrt_nat : Tendsto (fun n : ℕ => Real.log (n : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
    tendsto_log_div_sqrt.comp tendsto_natCast_atTop_atTop
  have hbound_lim : Tendsto (fun n : ℕ =>
      16 * C * (Sinv (Nat.sqrt (n - 1)) / Real.log (n : ℝ)) +
        3 * (Real.log (n : ℝ) / Real.sqrt (n : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 16 * C * (Sinv (Nat.sqrt (n - 1)) / Real.log (n : ℝ))) atTop (𝓝 0) := by
      simpa using hSinv_div_log.const_mul (16 * C)
    have h2 : Tendsto (fun n : ℕ => 3 * (Real.log (n : ℝ) / Real.sqrt (n : ℝ))) atTop (𝓝 0) := by
      simpa using hlog_div_sqrt_nat.const_mul 3
    simpa using h1.add h2
  refine squeeze_zero_norm' ?_ hbound_lim
  filter_upwards [eventually_ge_atTop 100] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hln0 : (0 : ℝ) < Real.log (n : ℝ) := by linarith [one_lt_log_nat (show 3 ≤ n by omega)]
  have hden0 : (0 : ℝ) < (n : ℝ) / Real.log (n : ℝ) := by positivity
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hden0]
  have hsum_le :
      |∑ p ∈ (Finset.Icc 1 (Nat.sqrt (n - 1))).filter Nat.Prime,
          (piR (n / p) - (n : ℝ) / ((p : ℝ) * Real.log ((n : ℝ) / (p : ℝ))))| ≤
        (16 * C * (n : ℝ) / (Real.log (n : ℝ)) ^ 2) * Sinv (Nat.sqrt (n - 1)) +
          3 * (((Finset.Icc 1 (Nat.sqrt (n - 1))).filter Nat.Prime).card : ℝ) := by
    rw [← piece_T4_split C (n : ℝ) (Real.log (n : ℝ)) (Nat.sqrt (n - 1))]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun p hp => piece_T4_term hC0 hPNT hn hp)
  have hPcard : (((Finset.Icc 1 (Nat.sqrt (n - 1))).filter Nat.Prime).card : ℝ) ≤ Real.sqrt (n : ℝ) := by
    have h1 : ((Finset.Icc 1 (Nat.sqrt (n - 1))).filter Nat.Prime).card ≤ Nat.sqrt (n - 1) := by
      have hfl := Finset.card_filter_le (Finset.Icc 1 (Nat.sqrt (n - 1))) Nat.Prime
      simp only [Nat.card_Icc] at hfl; omega
    have h2 : (Nat.sqrt (n - 1) : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) hn0.le]
      have hm_le : Nat.sqrt (n - 1) * Nat.sqrt (n - 1) ≤ n :=
        (Nat.sqrt_le (n - 1)).trans (Nat.sub_le n 1)
      have hm_sq : Nat.sqrt (n - 1) ^ 2 ≤ n := by rw [sq]; exact hm_le
      exact_mod_cast hm_sq
    exact (by exact_mod_cast h1 : (((Finset.Icc 1 (Nat.sqrt (n - 1))).filter Nat.Prime).card : ℝ) ≤ _).trans h2
  calc |∑ p ∈ (Finset.Icc 1 (Nat.sqrt (n - 1))).filter Nat.Prime,
          (piR (n / p) - (n : ℝ) / ((p : ℝ) * Real.log ((n : ℝ) / (p : ℝ))))| /
          ((n : ℝ) / Real.log (n : ℝ))
      ≤ ((16 * C * (n : ℝ) / (Real.log (n : ℝ)) ^ 2) * Sinv (Nat.sqrt (n - 1)) +
          3 * (((Finset.Icc 1 (Nat.sqrt (n - 1))).filter Nat.Prime).card : ℝ)) /
          ((n : ℝ) / Real.log (n : ℝ)) :=
        div_le_div_of_nonneg_right hsum_le hden0.le
    _ ≤ ((16 * C * (n : ℝ) / (Real.log (n : ℝ)) ^ 2) * Sinv (Nat.sqrt (n - 1)) + 3 * Real.sqrt (n : ℝ)) /
          ((n : ℝ) / Real.log (n : ℝ)) :=
        div_le_div_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left hPcard (by norm_num))) hden0.le
    _ = 16 * C * (Sinv (Nat.sqrt (n - 1)) / Real.log (n : ℝ)) + 3 * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) :=
        piece_T4_alg C (n : ℝ) (Real.log (n : ℝ)) (Sinv (Nat.sqrt (n - 1))) hn0 hln0.ne'

private lemma solve_H1 : OMA.R_erdos_796_R1_H3_R1.H1 := by
  rintro ⟨C0, hPNT0⟩
  set C := max C0 1 with hC_def
  have hC0 : 0 ≤ C := le_trans zero_le_one (le_max_right C0 1)
  have hPNT : ∀ n : ℕ, 3 ≤ n →
      |piR n - (n : ℝ) / Real.log (n : ℝ)| ≤ C * ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) := by
    intro n hn
    refine (hPNT0 n hn).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_left C0 1) (by positivity)
  obtain ⟨M, hM⟩ := mertens_from_pnt hC0 hPNT
  refine ⟨M, ?_⟩
  have hT1 := piece_T1 hC0 hPNT
  have hT2 := piece_T2
  have hT3 := piece_T3 hC0 hPNT
  have hT5 : Tendsto (fun n : ℕ => Sinv (Nat.sqrt (n - 1)) - Real.log (Real.log (n : ℝ)))
      atTop (𝓝 (M - Real.log 2)) := by
    have hM_comp : Tendsto (fun n : ℕ =>
        Sinv (Nat.sqrt (n - 1)) - Real.log (Real.log ((Nat.sqrt (n - 1) : ℕ) : ℝ)))
        atTop (𝓝 M) := hM.comp tendsto_sqrt_pred_atTop
    have hlog_ratio : Tendsto (fun n : ℕ =>
        Real.log (Real.log ((Nat.sqrt (n - 1) : ℕ) : ℝ) / Real.log (n : ℝ)))
        atTop (𝓝 (Real.log (1 / 2 : ℝ))) :=
      (Real.continuousAt_log (by norm_num)).tendsto.comp tendsto_log_sqrt_pred_div_log
    have hlog_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
    rw [hlog_half] at hlog_ratio
    have hsum : Tendsto (fun n : ℕ =>
        (Sinv (Nat.sqrt (n - 1)) - Real.log (Real.log ((Nat.sqrt (n - 1) : ℕ) : ℝ))) +
          Real.log (Real.log ((Nat.sqrt (n - 1) : ℕ) : ℝ) / Real.log (n : ℝ)))
        atTop (𝓝 (M - Real.log 2)) := by
      simpa [sub_eq_add_neg] using hM_comp.add hlog_ratio
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop 100] with n hn
    have hlm0 : 0 < Real.log ((Nat.sqrt (n - 1) : ℕ) : ℝ) := by
      linarith [one_lt_log_nat (show 3 ≤ Nat.sqrt (n - 1) from Nat.le_sqrt.mpr (by omega))]
    have hln0 : 0 < Real.log (n : ℝ) := by linarith [one_lt_log_nat (show 3 ≤ n by omega)]
    rw [Real.log_div hlm0.ne' hln0.ne']
    ring
  have hSinv_div_log : Tendsto (fun n : ℕ => Sinv (Nat.sqrt (n - 1)) / Real.log (n : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ =>
        (Sinv (Nat.sqrt (n - 1)) - Real.log (Real.log (n : ℝ))) / Real.log (n : ℝ)) atTop (𝓝 0) :=
      hT5.div_atTop tendsto_log_nat_atTop
    have h2 := h1.add tendsto_log_log_div_log_nat
    simp only [add_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 10] with n hn
    have hln0 : Real.log (n : ℝ) ≠ 0 :=
      (by linarith [one_lt_log_nat (show 3 ≤ n by omega)] : (0 : ℝ) < _).ne'
    field_simp; ring
  have hT4 := piece_T4 hC0 hPNT hSinv_div_log
  have hT6 := sum_log_div_p_mul_log_sub_tendsto hC0 hPNT
  have hall : Tendsto (fun n : ℕ =>
      piR n / ((n : ℝ) / Real.log (n : ℝ)) -
      piR (Nat.sqrt n) / ((n : ℝ) / Real.log (n : ℝ)) -
      (((Finset.Icc 1 (Nat.sqrt (n - 1))).filter Nat.Prime).card : ℝ) * piR (Nat.sqrt n) /
        ((n : ℝ) / Real.log (n : ℝ)) +
      (∑ p ∈ (Finset.Icc 1 (Nat.sqrt (n - 1))).filter Nat.Prime,
        (piR (n / p) - (n : ℝ) / ((p : ℝ) * Real.log ((n : ℝ) / (p : ℝ))))) /
        ((n : ℝ) / Real.log (n : ℝ)) +
      (Sinv (Nat.sqrt (n - 1)) - Real.log (Real.log (n : ℝ))) +
      ∑ p ∈ (Finset.Icc 1 (Nat.sqrt (n - 1))).filter Nat.Prime, fnAux n p)
      atTop (𝓝 (1 + M)) := by
    have h := ((((hT1.sub hT2).sub hT3).add hT4).add hT5).add hT6
    convert h using 1
    ring
  refine hall.congr' ?_
  filter_upwards [eventually_ge_atTop 100] with n hn
  change _ = ((Bfun n : ℝ) - Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) * (n : ℝ)) /
      ((n : ℝ) / Real.log (n : ℝ))
  rw [Bfun_exact n (by omega)]
  set m := Nat.sqrt (n - 1)
  set P := (Finset.Icc 1 m).filter Nat.Prime
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hln0 : (0 : ℝ) < Real.log (n : ℝ) := by linarith [one_lt_log_nat (show 3 ≤ n by omega)]
  have hmain_sum :
      (∑ p ∈ P, (n : ℝ) / ((p : ℝ) * Real.log ((n : ℝ) / (p : ℝ)))) / ((n : ℝ) / Real.log (n : ℝ)) =
        Sinv m + ∑ p ∈ P, fnAux n p := by
    unfold Sinv fnAux
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.2.pos
    have hgap_p := log_gap_half hn hp.1.2 hp.1.1
    have hsub_pos : 0 < Real.log (n : ℝ) - Real.log (p : ℝ) := by linarith
    rw [Real.log_div hn0.ne' hp0.ne']
    field_simp [hsub_pos.ne']
    ring
  have hB_split :
      ∑ p ∈ P, (piR (n / p) - piR (Nat.sqrt n)) =
        (∑ p ∈ P, (piR (n / p) - (n : ℝ) / ((p : ℝ) * Real.log ((n : ℝ) / (p : ℝ))))) +
        (∑ p ∈ P, (n : ℝ) / ((p : ℝ) * Real.log ((n : ℝ) / (p : ℝ)))) -
        (P.card : ℝ) * piR (Nat.sqrt n) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun p _ => by ring
  rw [hB_split]
  have hloglog : (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) * (n : ℝ)) /
      ((n : ℝ) / Real.log (n : ℝ)) = Real.log (Real.log (n : ℝ)) := by
    field_simp
  have hadd_div :
      (piR n - piR (Nat.sqrt n) +
        ((∑ p ∈ P, (piR (n / p) - (n : ℝ) / ((p : ℝ) * Real.log ((n : ℝ) / (p : ℝ))))) +
          (∑ p ∈ P, (n : ℝ) / ((p : ℝ) * Real.log ((n : ℝ) / (p : ℝ)))) -
          (P.card : ℝ) * piR (Nat.sqrt n)) -
        Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) * (n : ℝ)) / ((n : ℝ) / Real.log (n : ℝ)) =
      piR n / ((n : ℝ) / Real.log (n : ℝ)) -
      piR (Nat.sqrt n) / ((n : ℝ) / Real.log (n : ℝ)) -
      (P.card : ℝ) * piR (Nat.sqrt n) / ((n : ℝ) / Real.log (n : ℝ)) +
      (∑ p ∈ P, (piR (n / p) - (n : ℝ) / ((p : ℝ) * Real.log ((n : ℝ) / (p : ℝ))))) /
        ((n : ℝ) / Real.log (n : ℝ)) +
      (∑ p ∈ P, (n : ℝ) / ((p : ℝ) * Real.log ((n : ℝ) / (p : ℝ)))) / ((n : ℝ) / Real.log (n : ℝ)) -
      (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) * (n : ℝ)) / ((n : ℝ) / Real.log (n : ℝ)) := by
    ring
  rw [hadd_div, hmain_sum, hloglog]
  ring

end OMA.Erdos796R1H3R1H1

theorem OMA.solution : OMA.R_erdos_796_R1_H3_R1.H1 :=
  OMA.Erdos796R1H3R1H1.solve_H1
