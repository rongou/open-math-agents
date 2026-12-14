import OMAReductions.R_oeis_a085264_R1

-- Step oeis-a085264.R1.H1: hypothesis H1 of reduction oeis-a085264.R1
-- Credit: @Jakeybakeypants

namespace A085264H1

open Finset Real
open scoped Nat.Prime

/-! ### 1. Rational & analytic helper inequalities -/

private lemma sum_Ico_odd_inv_sq_le (a b : ℕ) (ha : 1 ≤ a) :
    ∑ m ∈ Finset.Ico a b, (2 : ℝ) / ((2 * m + 1 : ℕ) : ℝ) ^ 2 ≤ (1 : ℝ) / (2 * (a : ℝ)) := by
  by_cases hab : a ≤ b
  · have hstep : ∀ m : ℕ, 1 ≤ m →
        (2 : ℝ) / ((2 * m + 1 : ℕ) : ℝ) ^ 2 ≤
          (1 : ℝ) / (2 * (m : ℝ)) - (1 : ℝ) / (2 * ((m + 1 : ℕ) : ℝ)) := by
      intro m hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have hden1 : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) ^ 2 := by positivity
      have hden2 : (0 : ℝ) < 2 * (m : ℝ) := by positivity
      have hden3 : (0 : ℝ) < 2 * ((m + 1 : ℕ) : ℝ) := by positivity
      rw [div_sub_div _ _ hden2.ne' hden3.ne', div_le_div_iff₀ hden1 (by positivity)]
      push_cast
      nlinarith
    have hsum : ∑ m ∈ Finset.Ico a b, (2 : ℝ) / ((2 * m + 1 : ℕ) : ℝ) ^ 2 ≤
        ∑ m ∈ Finset.Ico a b, ((1 : ℝ) / (2 * (m : ℝ)) - (1 : ℝ) / (2 * ((m + 1 : ℕ) : ℝ))) :=
      Finset.sum_le_sum fun m hm => hstep m (le_trans ha (Finset.mem_Ico.mp hm).1)
    have htele : ∀ k : ℕ, a ≤ k →
        ∑ m ∈ Finset.Ico a k, ((1 : ℝ) / (2 * (m : ℝ)) - (1 : ℝ) / (2 * ((m + 1 : ℕ) : ℝ))) =
          (1 : ℝ) / (2 * (a : ℝ)) - (1 : ℝ) / (2 * (k : ℝ)) := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        rw [Finset.sum_Ico_succ_top hk, ih]
        ring
    refine hsum.trans_eq (htele b hab) |>.trans ?_
    have hbpos : (0 : ℝ) ≤ (1 : ℝ) / (2 * (b : ℝ)) := by positivity
    linarith
  · have : Finset.Ico a b = ∅ := Finset.Ico_eq_empty_of_le (by omega)
    rw [this, Finset.sum_empty]
    positivity

private def oddPrime500 (p : ℕ) : Bool :=
  p == 3 || p == 5 || p == 7 || p == 11 || p == 13 || p == 17 || p == 19 ||
  (p % 2 != 0 && p % 3 != 0 && p % 5 != 0 && p % 7 != 0 &&
   p % 11 != 0 && p % 13 != 0 && p % 17 != 0 && p % 19 != 0)

private lemma prime_ne2_oddPrime500 {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) :
    oddPrime500 p = true := by
  have h : ∀ d ∈ [2, 3, 5, 7, 11, 13, 17, 19], p % d = 0 → p = d := fun d hd h0 =>
    ((hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h0)).resolve_left (by simp at hd; omega)).symm
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
  simp [oddPrime500]
  omega

private lemma sum_odd_primes_subset_Ico_le (P : Finset ℕ) (a M : ℕ) (ha : 1 ≤ a)
    (hP : ∀ p ∈ P, p % 2 = 1 ∧ 2 * a + 1 ≤ p ∧ p / 2 < M) :
    ∑ p ∈ P, (2 : ℝ) / (p : ℝ) ^ 2 ≤ (1 : ℝ) / (2 * (a : ℝ)) := by
  let img := P.image (· / 2)
  have hinj : Set.InjOn (· / 2) (P : Set ℕ) := by
    intro p₁ hp₁ p₂ hp₂ heq
    dsimp only at heq
    have ho₁ := (hP p₁ hp₁).1
    have ho₂ := (hP p₂ hp₂).1
    omega
  have hsum_eq : ∑ p ∈ P, (2 : ℝ) / (p : ℝ) ^ 2 =
      ∑ m ∈ img, (2 : ℝ) / ((2 * m + 1 : ℕ) : ℝ) ^ 2 := by
    dsimp [img]
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun p hp => ?_
    have ho := (hP p hp).1
    rw [show 2 * (p / 2) + 1 = p by omega]
  have hsub : img ⊆ Finset.Ico a M := by
    intro m hm
    simp only [img, Finset.mem_image] at hm
    rcases hm with ⟨p, hp, rfl⟩
    have hpp := hP p hp
    simp only [Finset.mem_Ico]
    omega
  have hle : ∑ m ∈ img, (2 : ℝ) / ((2 * m + 1 : ℕ) : ℝ) ^ 2 ≤
      ∑ m ∈ Finset.Ico a M, (2 : ℝ) / ((2 * m + 1 : ℕ) : ℝ) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  exact hsum_eq.trans_le (hle.trans (sum_Ico_odd_inv_sq_le a M ha))

private lemma odd_primes_lt500_bound :
    ∑ p ∈ (Finset.Ico 3 500).filter (fun p => oddPrime500 p = true),
      ((200000 + p ^ 2 - 1) / p ^ 2) ≤ 40445 := by
  decide +kernel

private lemma sum_odd_primes_inv_sq_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) :
    ∑ p ∈ P, (2 : ℝ) / (p : ℝ) ^ 2 ≤ (4065 : ℝ) / 10000 := by
  rw [← Finset.sum_filter_add_sum_filter_not P (· < 500)]
  let S500 := (Finset.Ico 3 500).filter (fun p => oddPrime500 p = true)
  have hP₁ : ∑ p ∈ P.filter (· < 500), (2 : ℝ) / (p : ℝ) ^ 2 ≤
      ∑ p ∈ S500, (((200000 + p ^ 2 - 1) / p ^ 2 : ℕ) : ℝ) / 100000 := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun _ _ _ => by positivity).trans
      (Finset.sum_le_sum fun p hp => ?_)
    · simp only [Finset.mem_filter] at hp
      obtain ⟨hpr, hne⟩ := hP p hp.1
      simp only [S500, Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨by have := hpr.two_le; omega, hp.2⟩, prime_ne2_oddPrime500 hpr hne⟩
    · have hppos : 0 < p ^ 2 := pow_pos (by simp [S500] at hp; omega) 2
      have hnat : 200000 ≤ ((200000 + p ^ 2 - 1) / p ^ 2) * p ^ 2 := by
        have hlt := Nat.lt_div_mul_add hppos (a := 200000 + p ^ 2 - 1)
        omega
      have hreal : (200000 : ℝ) ≤ (((200000 + p ^ 2 - 1) / p ^ 2 : ℕ) : ℝ) * (p : ℝ) ^ 2 := by
        exact_mod_cast hnat
      rw [div_le_div_iff₀ (by exact_mod_cast hppos) (by positivity)]
      linarith
  have h3 : ∑ p ∈ S500, (((200000 + p ^ 2 - 1) / p ^ 2 : ℕ) : ℝ) / 100000 ≤ (40445 : ℝ) / 100000 := by
    rw [← Finset.sum_div, div_le_div_iff_of_pos_right (by positivity)]
    exact_mod_cast odd_primes_lt500_bound
  have hP₂ := sum_odd_primes_subset_Ico_le (P.filter (¬ · < 500)) 250
    ((P.filter (¬ · < 500)).sup id / 2 + 1) (by omega) fun p hp => by
      have hle : p ≤ _ := Finset.le_sup (f := id) hp
      simp only [Finset.mem_filter] at hp
      obtain ⟨hprime, hne2⟩ := hP p hp.1
      have := hprime.eq_two_or_odd
      exact ⟨by omega, by omega, by omega⟩
  norm_num at hP₂ ⊢
  linarith

private lemma odd_sorted_getElem_ge :
    ∀ (L : List ℕ) (a : ℕ), L.Pairwise (· < ·) → (∀ p ∈ L, a ≤ p ∧ p % 2 = 1) →
      ∀ i (hi : i < L.length), a + 2 * i ≤ L[i]
  | [], _, _, _, _, hi => by simp at hi
  | x :: xs, a, hpair, hprop, 0, _ => by simpa using (hprop x (by simp)).1
  | x :: xs, a, hpair, hprop, i + 1, hi => by
    rw [List.pairwise_cons] at hpair
    have hx := hprop x (by simp)
    have ih := odd_sorted_getElem_ge xs (a + 2) hpair.2 (fun p hp => by
      have := hpair.1 p hp; have := hprop p (by simp [hp]); omega) i (by simpa using hi)
    simp only [List.getElem_cons_succ]
    omega

private lemma sum_inv_le : ∀ (L : List ℕ) (c : ℕ), 0 < c → L.Pairwise (· < ·) →
    (∀ q ∈ L, c ≤ q ∧ q % 2 = 1) →
    ∑ q ∈ L.toFinset, (1 : ℝ) / q ≤ ∑ i ∈ Finset.range L.length, (1 : ℝ) / ((c + 2 * i : ℕ) : ℝ)
  | [], _, _, _, _ => by simp
  | x :: xs, c, hc, hp, h => by
    rw [List.pairwise_cons] at hp
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using fun hx => lt_irrefl x (hp.1 x hx)),
      List.length_cons, Finset.sum_range_succ']
    have ih := sum_inv_le xs (c + 2) (by omega) hp.2 fun q hq => by
      have := hp.1 q hq; have := h q (by simp [hq]); have := h x (by simp); omega
    have : (1 : ℝ) / x ≤ 1 / ((c + 2 * 0 : ℕ) : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (h x (by simp)).1)
    simp only [show ∀ i, c + 2 * (i + 1) = c + 2 + 2 * i by omega]
    linarith

private lemma prod_le_prod_inv : ∀ (L : List ℕ) (c : ℕ), 0 < c → L.Pairwise (· < ·) →
    (∀ q ∈ L, c ≤ q ∧ q % 2 = 1) →
    ∏ i ∈ Finset.range L.length, (1 - (1 : ℝ) / ((c + 2 * i : ℕ) : ℝ)) ≤
      ∏ q ∈ L.toFinset, (1 - (1 : ℝ) / q)
  | [], _, _, _, _ => by simp
  | x :: xs, c, hc, hp, h => by
    rw [List.pairwise_cons] at hp
    rw [List.toFinset_cons, Finset.prod_insert (by simpa using fun hx => lt_irrefl x (hp.1 x hx)),
      List.length_cons, Finset.prod_range_succ']
    have ih := prod_le_prod_inv xs (c + 2) (by omega) hp.2 fun q hq => by
      have := hp.1 q hq; have := h q (by simp [hq]); have := h x (by simp); omega
    simp only [show ∀ i, c + 2 * (i + 1) = c + 2 + 2 * i by omega]
    rw [mul_comm]
    have hx : (c : ℝ) ≤ x := by exact_mod_cast (h x (by simp)).1
    have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
    refine mul_le_mul (by simpa using sub_le_sub_left (one_div_le_one_div_of_le (by linarith) hx) 1) ih
      (Finset.prod_nonneg fun i _ => sub_nonneg.2 (div_le_one_of_le₀ (by norm_cast; omega) (by positivity)))
      (sub_nonneg.2 (div_le_one_of_le₀ (by linarith) (by positivity)))

private lemma prod_one_sub_inv_le_sq (c : ℕ) (hc : 3 ≤ c) :
    ∀ n : ℕ, ((c : ℝ) - 2) / (2 * n + c - 2) ≤
      (∏ i ∈ Finset.range n, (1 - (1 : ℝ) / ((c + 2 * i : ℕ) : ℝ))) ^ 2
  | 0 => by simpa using div_self_le_one ((c : ℝ) - 2)
  | n + 1 => by
    rw [Finset.prod_range_succ, mul_pow]
    have hc' : (3 : ℝ) ≤ c := by exact_mod_cast hc
    refine le_trans ?_ (mul_le_mul (prod_one_sub_inv_le_sq c hc n)
      (?_ : ((2 * n + c : ℝ) - 2) / (2 * n + c) ≤ _)
      (div_nonneg (by linarith) (by linarith [n.cast_nonneg (α := ℝ)])) (sq_nonneg _))
    · rw [div_mul_div_comm, mul_comm (2 * (n : ℝ) + c - 2)]
      push_cast
      rw [mul_div_mul_right _ _ (by linarith)]
      exact le_of_eq (by ring_nf)
    · push_cast
      rw [div_le_iff₀ (by linarith)]
      field_simp
      nlinarith

private lemma tail_harmonic_log_le (a r : ℕ) (ha : 1 ≤ a) (hr : 2 * (r - 1) ≤ a) :
    ∑ j ∈ Finset.range r, (1 : ℝ) / ((a + 2 * j : ℕ) : ℝ) ≤
      (1 : ℝ) / (a : ℝ) + Real.log 2 / 2 := by
  cases r with
  | zero =>
    simp
    positivity
  | succ r =>
    rw [Finset.sum_range_succ']
    simp only [mul_zero, add_zero]
    have hstep : ∀ j ∈ Finset.range r,
        (1 : ℝ) / ((a + 2 * (j + 1) : ℕ) : ℝ) ≤
          (Real.log ((a + 2 * (j + 1) : ℕ) : ℝ) - Real.log ((a + 2 * j : ℕ) : ℝ)) / 2 := by
      intro j _
      have hy : (0 : ℝ) < ((a + 2 * j : ℕ) : ℝ) := by positivity
      have hx : (0 : ℝ) < ((a + 2 * (j + 1) : ℕ) : ℝ) := by positivity
      have hlog : Real.log (((a + 2 * j : ℕ) : ℝ) / ((a + 2 * (j + 1) : ℕ) : ℝ)) ≤
          ((a + 2 * j : ℕ) : ℝ) / ((a + 2 * (j + 1) : ℕ) : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hy hx)
      rw [Real.log_div hy.ne' hx.ne'] at hlog
      have hnum : (1 : ℝ) - ((a + 2 * j : ℕ) : ℝ) / ((a + 2 * (j + 1) : ℕ) : ℝ) =
          (2 : ℝ) / ((a + 2 * (j + 1) : ℕ) : ℝ) := by
        rw [one_sub_div hx.ne']
        congr 1
        push_cast
        ring
      have hhalf : (1 : ℝ) / ((a + 2 * (j + 1) : ℕ) : ℝ) =
          (2 : ℝ) / ((a + 2 * (j + 1) : ℕ) : ℝ) / 2 := by ring
      linarith
    have hsum : ∑ j ∈ Finset.range r, (1 : ℝ) / ((a + 2 * (j + 1) : ℕ) : ℝ) ≤
        ∑ j ∈ Finset.range r,
          (Real.log ((a + 2 * (j + 1) : ℕ) : ℝ) - Real.log ((a + 2 * j : ℕ) : ℝ)) / 2 :=
      Finset.sum_le_sum hstep
    have htele : ∑ j ∈ Finset.range r,
          (Real.log ((a + 2 * (j + 1) : ℕ) : ℝ) - Real.log ((a + 2 * j : ℕ) : ℝ)) / 2 =
        (Real.log ((a + 2 * r : ℕ) : ℝ) - Real.log (a : ℝ)) / 2 := by
      rw [← Finset.sum_div, Finset.sum_range_sub (fun j => Real.log ((a + 2 * j : ℕ) : ℝ))]
      simp
    have hapos : (0 : ℝ) < (a : ℝ) := by positivity
    have hratio : ((a + 2 * r : ℕ) : ℝ) / (a : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hapos]
      norm_cast
      omega
    have hlog2 : Real.log ((a + 2 * r : ℕ) : ℝ) - Real.log (a : ℝ) ≤ Real.log 2 := by
      rw [← Real.log_div (by positivity) hapos.ne']
      exact Real.log_le_log (by positivity) hratio
    linarith

private lemma lt_log_of (a b : ℕ) (x : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hx : 0 < x)
    (h : (2.7182818286 : ℝ) ^ a < x ^ b) : (a : ℝ) / b < Real.log x := by
  rw [Real.lt_log_iff_exp_lt hx]
  refine lt_of_pow_lt_pow_left₀ b hx.le (lt_of_le_of_lt (le_of_eq ?_)
    ((pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le ha).trans h))
  rw [← Real.exp_nat_mul, Real.exp_one_pow, mul_div_cancel₀ _ (by exact_mod_cast hb)]

/-! ### 2. Prefix splitting & modular counting -/

private def takePrefixProd : List ℕ → ℕ → ℕ → List ℕ × List ℕ
  | [], _, _ => ([], [])
  | p :: ps, acc, B =>
    if acc * p ≤ B then
      let res := takePrefixProd ps (acc * p) B
      (p :: res.1, res.2)
    else
      ([], p :: ps)

private lemma takePrefixProd_spec :
    ∀ (ps : List ℕ) (acc B : ℕ), (∀ p ∈ ps, 1 ≤ p) → 1 ≤ acc → acc ≤ B →
      let res := takePrefixProd ps acc B
      res.1 ++ res.2 = ps ∧
      acc * res.1.prod ≤ B ∧
      (∀ q ts, res.2 = q :: ts → B < acc * res.1.prod * q)
  | [], acc, B, _, _, haccB => by
    simp [takePrefixProd, haccB]
  | p :: ps, acc, B, hps, hacc1, haccB => by
    dsimp [takePrefixProd]
    split_ifs with h
    · have hp1 : 1 ≤ p := hps p (by simp)
      have hps' : ∀ q ∈ ps, 1 ≤ q := fun q hq => hps q (by simp [hq])
      have ih := takePrefixProd_spec ps (acc * p) B hps' (by nlinarith) h
      rcases ih with ⟨happ, hprod, hhead⟩
      refine ⟨?_, ?_, ?_⟩
      · simp [happ]
      · simpa [List.prod_cons, mul_assoc] using hprod
      · intro q ts hts
        have := hhead q ts hts
        simpa [List.prod_cons, mul_assoc] using this
    · refine ⟨rfl, by simpa using haccB, ?_⟩
      intro q ts hts
      cases hts
      simpa using Nat.lt_of_not_ge h

private lemma list_prod_sq_dvd_of_nodup_primes (n : ℕ) :
    ∀ (L : List ℕ), L.Nodup → (∀ p ∈ L, p.Prime ∧ p ^ 2 ∣ n) → (L.prod) ^ 2 ∣ n
  | [], _, _ => by simp
  | p :: ps, hnd, hprop => by
    rw [List.nodup_cons] at hnd
    have hp := hprop p (by simp)
    have hps := list_prod_sq_dvd_of_nodup_primes n ps hnd.2 (fun q hq => hprop q (by simp [hq]))
    have hcop_prod : Nat.Coprime p ps.prod := by
      refine Nat.coprime_list_prod_right_iff.mpr fun q hq => ?_
      have hqp := (hprop q (by simp [hq])).1
      have hne : p ≠ q := fun heq => hnd.1 (heq ▸ hq)
      exact (Nat.coprime_primes hp.1 hqp).mpr hne
    have hcop_sq : Nat.Coprime (p ^ 2) (ps.prod ^ 2) := (hcop_prod.pow 2 2)
    rw [List.prod_cons, mul_pow]
    exact hcop_sq.mul_dvd_of_dvd_of_dvd hp.2 hps

private lemma coprime_two_mul_iff_of_odd {j Q : ℕ} (hQ : Q % 2 = 1) :
    Nat.Coprime j (2 * Q) ↔ j % 2 = 1 ∧ Nat.Coprime j Q := by
  have h2Q : Nat.Coprime 2 Q := by
    rw [Nat.coprime_two_left]
    exact Nat.odd_iff.mpr hQ
  rw [Nat.coprime_mul_iff_right]
  constructor
  · rintro ⟨h2, hq⟩
    exact ⟨Nat.odd_iff.mp (Nat.coprime_two_right.mp h2), hq⟩
  · rintro ⟨hj, hq⟩
    exact ⟨Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hj), hq⟩

private lemma card_S_ge (N n Q₁ : ℕ) (hN : 1 ≤ N) (_hQ₁_pos : 1 ≤ Q₁) (hQ₁_odd : Q₁ % 2 = 1) :
    Q₁.totient * ((N - 1) / (2 * Q₁)) ≤
      ((Finset.Ico 1 N).filter (fun j => j % 2 ≠ n % 2 ∧ Nat.Coprime j Q₁)).card := by
  let S := (Finset.Ico 1 N).filter (fun j => j % 2 ≠ n % 2 ∧ Nat.Coprime j Q₁)
  let B := (N - 1) / (2 * Q₁)
  have hBQ : 2 * Q₁ * B ≤ N - 1 := Nat.mul_div_le (N - 1) (2 * Q₁)
  rcases Nat.mod_two_eq_zero_or_one n with hn0 | hn1
  · let T := (Finset.range B).biUnion fun t =>
        (Finset.Ico (1 + 2 * Q₁ * t) (1 + 2 * Q₁ * (t + 1))).filter (fun j => (2 * Q₁).Coprime j)
    have hsub : T ⊆ S := by
      intro j hj
      simp only [T, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_Ico] at hj
      rcases hj with ⟨t, htB, ⟨hlo, hhi⟩, hcop⟩
      have hjlt : j < N := by
        have ht1 : t + 1 ≤ B := htB
        have : 1 + 2 * Q₁ * (t + 1) ≤ 1 + 2 * Q₁ * B := by
          gcongr
        omega
      have hcop' := (coprime_two_mul_iff_of_odd hQ₁_odd).mp hcop.symm
      simp only [S, Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨by omega, hjlt⟩, by omega, hcop'.2⟩
    have hdisj : Set.PairwiseDisjoint (Finset.range B : Set ℕ) fun t =>
        (Finset.Ico (1 + 2 * Q₁ * t) (1 + 2 * Q₁ * (t + 1))).filter
          (fun j => (2 * Q₁).Coprime j) := by
      intro t₁ _ t₂ _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro j hj₁ hj₂
      simp only [Finset.mem_filter, Finset.mem_Ico] at hj₁ hj₂
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : t₁ + 1 ≤ t₂ := hlt
        nlinarith [hj₁.1.2, hj₂.1.1]
      · have : t₂ + 1 ≤ t₁ := hgt
        nlinarith [hj₂.1.2, hj₁.1.1]
    have hcardT : T.card = B * Q₁.totient := by
      rw [Finset.card_biUnion hdisj]
      have hterm : ∀ t ∈ Finset.range B,
          ((Finset.Ico (1 + 2 * Q₁ * t) (1 + 2 * Q₁ * (t + 1))).filter
            (fun j => (2 * Q₁).Coprime j)).card = Q₁.totient := by
        intro t _
        have heq : 1 + 2 * Q₁ * (t + 1) = (1 + 2 * Q₁ * t) + 2 * Q₁ := by ring
        rw [heq, Nat.filter_coprime_Ico_eq_totient, Nat.totient_two_mul_of_odd (Nat.odd_iff.mpr hQ₁_odd)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]
    calc
      Q₁.totient * B = B * Q₁.totient := mul_comm _ _
      _ = T.card := hcardT.symm
      _ ≤ S.card := Finset.card_le_card hsub
  · let U := (Finset.range B).biUnion fun t =>
        (Finset.Ico (1 + Q₁ * t) (1 + Q₁ * (t + 1))).filter (fun u => Q₁.Coprime u)
    have hdisj : Set.PairwiseDisjoint (Finset.range B : Set ℕ) fun t =>
        (Finset.Ico (1 + Q₁ * t) (1 + Q₁ * (t + 1))).filter (fun u => Q₁.Coprime u) := by
      intro t₁ _ t₂ _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro u hu₁ hu₂
      simp only [Finset.mem_filter, Finset.mem_Ico] at hu₁ hu₂
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : t₁ + 1 ≤ t₂ := hlt
        nlinarith [hu₁.1.2, hu₂.1.1]
      · have : t₂ + 1 ≤ t₁ := hgt
        nlinarith [hu₂.1.2, hu₁.1.1]
    have hcardU : U.card = B * Q₁.totient := by
      rw [Finset.card_biUnion hdisj]
      have hterm : ∀ t ∈ Finset.range B,
          ((Finset.Ico (1 + Q₁ * t) (1 + Q₁ * (t + 1))).filter
            (fun u => Q₁.Coprime u)).card = Q₁.totient := by
        intro t _
        have heq : 1 + Q₁ * (t + 1) = (1 + Q₁ * t) + Q₁ := by ring
        rw [heq, Nat.filter_coprime_Ico_eq_totient]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hinj : U.card ≤ S.card := by
      refine Finset.card_le_card_of_injOn (fun u => 2 * u) ?_ ?_
      · intro u hu
        simp only [U, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_range,
          Finset.mem_filter, Finset.mem_Ico] at hu
        rcases hu with ⟨t, htB, ⟨hlo, hhi⟩, hcop⟩
        have hu_le : u ≤ Q₁ * B := by
          have ht1 : t + 1 ≤ B := htB
          have : 1 + Q₁ * (t + 1) ≤ 1 + Q₁ * B := by gcongr
          omega
        have h2u_le : 2 * u ≤ N - 1 := by
          have : 2 * (Q₁ * B) = 2 * Q₁ * B := by ring
          linarith only [hu_le, hBQ, this]
        have h2u_lt : 2 * u < N := by omega
        have h2cop : Nat.Coprime (2 * u) Q₁ :=
          (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hQ₁_odd)).mul_left hcop.symm
        simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨by omega, h2u_lt⟩, by omega, h2cop⟩
      · intro u₁ _ u₂ _ heq
        dsimp only at heq
        omega
    calc
      Q₁.totient * B = B * Q₁.totient := mul_comm _ _
      _ = U.card := hcardU.symm
      _ ≤ S.card := hinj

private lemma nat_dvd_sub_of_mod_eq {a b M : ℕ} (hle : b ≤ a) (h : a % M = b % M) : M ∣ a - b :=
  (Nat.modEq_iff_dvd' hle).1 h.symm

private lemma card_S_filter_modEq_le (N n Q₁ M r : ℕ)
    (hQ₁_pos : 1 ≤ Q₁) (hQ₁_odd : Q₁ % 2 = 1)
    (hM_pos : 1 ≤ M) (hcop : Nat.Coprime M (2 * Q₁)) :
    (((Finset.Ico 1 N).filter (fun j => j % 2 ≠ n % 2 ∧ Nat.Coprime j Q₁)).filter
      (fun j => j % M = r % M)).card ≤ Q₁.totient * ((N - 1) / (2 * Q₁ * M) + 1) := by
  let Ssub := ((Finset.Ico 1 N).filter (fun j => j % 2 ≠ n % 2 ∧ Nat.Coprime j Q₁)).filter
    (fun j => j % M = r % M)
  by_cases hne : Ssub.Nonempty
  · let j₀ := Ssub.min' hne
    have hj₀ : j₀ ∈ Ssub := Finset.min'_mem Ssub hne
    have hj₀_ge : 1 ≤ j₀ := by
      simp only [Ssub, Finset.mem_filter, Finset.mem_Ico] at hj₀
      exact hj₀.1.1.1
    have hM_odd : M % 2 = 1 := by
      have : Nat.Coprime M 2 := (Nat.coprime_mul_iff_right.mp hcop).1
      exact Nat.odd_iff.mp (Nat.coprime_two_right.mp this)
    have h2M_pos : 0 < 2 * M := by omega
    let K := (N - 1) / (2 * Q₁ * M) + 1
    let Blocks := (Finset.range K).biUnion fun b =>
        (Finset.Ico (b * Q₁) ((b + 1) * Q₁)).filter (fun t => Nat.Coprime (j₀ + 2 * M * t) Q₁)
    have hmap_Ssub : Ssub.card ≤ Blocks.card := by
      refine Finset.card_le_card_of_injOn (fun j => (j - j₀) / (2 * M)) ?_ ?_
      · intro j hj
        have hle : j₀ ≤ j := Finset.min'_le Ssub j hj
        simp only [Ssub, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hj hj₀
        have hdvd2 : 2 ∣ j - j₀ := by omega
        have hdvdM : M ∣ j - j₀ := nat_dvd_sub_of_mod_eq hle (hj.2.trans hj₀.2.symm)
        have h2M_dvd : 2 * M ∣ j - j₀ :=
          (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hM_odd)).mul_dvd_of_dvd_of_dvd hdvd2 hdvdM
        have hjeq : j₀ + 2 * M * ((j - j₀) / (2 * M)) = j := by
          rw [Nat.mul_div_cancel' h2M_dvd]
          omega
        have ht_le : (j - j₀) / (2 * M) ≤ (N - 1) / (2 * M) := by
          apply Nat.div_le_div_right
          omega
        have ht_lt : (j - j₀) / (2 * M) < K * Q₁ := by
          have hdiv_div : (N - 1) / (2 * M) / Q₁ = (N - 1) / (2 * Q₁ * M) := by
            rw [Nat.div_div_eq_div_mul, show 2 * M * Q₁ = 2 * Q₁ * M by ring]
          have hlt := Nat.lt_div_mul_add hQ₁_pos (a := (N - 1) / (2 * M))
          rw [hdiv_div] at hlt
          dsimp [K]
          nlinarith
        let t := (j - j₀) / (2 * M)
        let b := t / Q₁
        have hbK : b < K := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
        have ht_lo : b * Q₁ ≤ t := by
          rw [mul_comm]
          exact Nat.mul_div_le t Q₁
        have ht_hi : t < (b + 1) * Q₁ := by
          have := Nat.lt_div_mul_add hQ₁_pos (a := t)
          nlinarith [show Q₁ * (t / Q₁) = b * Q₁ by dsimp [b]; ring]
        simp only [Blocks, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_range,
          Finset.mem_filter, Finset.mem_Ico]
        exact ⟨b, hbK, ⟨ht_lo, ht_hi⟩, by simpa [t, hjeq] using hj.1.2.2⟩
      · intro j₁ hj₁ j₂ hj₂ heq
        dsimp only at heq
        have hle₁ := Finset.min'_le Ssub j₁ hj₁
        have hle₂ := Finset.min'_le Ssub j₂ hj₂
        simp only [Ssub, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hj₁ hj₂ hj₀
        have hdvd₂₁ : 2 ∣ j₁ - j₀ := by omega
        have hdvd₂₂ : 2 ∣ j₂ - j₀ := by omega
        have hdvdM₁ : M ∣ j₁ - j₀ := nat_dvd_sub_of_mod_eq hle₁ (hj₁.2.trans hj₀.2.symm)
        have hdvdM₂ : M ∣ j₂ - j₀ := nat_dvd_sub_of_mod_eq hle₂ (hj₂.2.trans hj₀.2.symm)
        have h2M₁ := (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hM_odd)).mul_dvd_of_dvd_of_dvd hdvd₂₁ hdvdM₁
        have h2M₂ := (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hM_odd)).mul_dvd_of_dvd_of_dvd hdvd₂₂ hdvdM₂
        have heq₁ : j₁ - j₀ = 2 * M * ((j₁ - j₀) / (2 * M)) := (Nat.mul_div_cancel' h2M₁).symm
        have heq₂ : j₂ - j₀ = 2 * M * ((j₂ - j₀) / (2 * M)) := (Nat.mul_div_cancel' h2M₂).symm
        have hdiff_eq : j₁ - j₀ = j₂ - j₀ := by rw [heq₁, heq₂, heq]
        omega
    have hcop_2MQ₁ : Nat.Coprime (2 * M) Q₁ := by
      have h2Q₁ : Nat.Coprime 2 Q₁ := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hQ₁_odd)
      have hMQ₁ : Nat.Coprime M Q₁ := (Nat.coprime_mul_iff_right.mp hcop).2
      exact h2Q₁.mul_left hMQ₁
    have hblock : ∀ b : ℕ,
        ((Finset.Ico (b * Q₁) ((b + 1) * Q₁)).filter
          (fun t => Nat.Coprime (j₀ + 2 * M * t) Q₁)).card ≤ Q₁.totient := by
      intro b
      rw [Nat.totient_eq_card_coprime]
      refine Finset.card_le_card_of_injOn (fun t => (j₀ + 2 * M * t) % Q₁) ?_ ?_
      · intro t ht
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at ht ⊢
        refine ⟨Finset.mem_range.mpr (Nat.mod_lt _ hQ₁_pos), ?_⟩
        unfold Nat.Coprime
        rw [Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]
        exact ht.2
      · have hinj_le : ∀ t₁ t₂ : ℕ, b * Q₁ ≤ t₁ → t₁ < (b + 1) * Q₁ →
            b * Q₁ ≤ t₂ → t₂ < (b + 1) * Q₁ →
            (j₀ + 2 * M * t₁) % Q₁ = (j₀ + 2 * M * t₂) % Q₁ → t₁ ≤ t₂ → t₁ = t₂ := by
          intro t₁ t₂ ht1l ht1r ht2l ht2r heq hle
          have hdvdQ₁ : Q₁ ∣ 2 * M * (t₂ - t₁) := by
            have hle_sum : j₀ + 2 * M * t₁ ≤ j₀ + 2 * M * t₂ := by nlinarith
            have hsub_eq : (j₀ + 2 * M * t₂) - (j₀ + 2 * M * t₁) = 2 * M * (t₂ - t₁) := by
              have : 2 * M * t₂ = 2 * M * t₁ + 2 * M * (t₂ - t₁) := by
                rw [← mul_add, Nat.add_sub_cancel' hle]
              omega
            rw [← hsub_eq]
            exact nat_dvd_sub_of_mod_eq hle_sum heq.symm
          have hdvd_t : Q₁ ∣ t₂ - t₁ := hcop_2MQ₁.symm.dvd_of_dvd_mul_left hdvdQ₁
          have hlt_Q₁ : t₂ - t₁ < Q₁ := by
            rw [add_mul, one_mul] at ht2r
            omega
          have hzero : t₂ - t₁ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_t hlt_Q₁
          omega
        intro t₁ ht₁ t₂ ht₂ heq
        dsimp only at heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at ht₁ ht₂
        rcases le_total t₁ t₂ with hle | hle
        · exact hinj_le t₁ t₂ ht₁.1.1 ht₁.1.2 ht₂.1.1 ht₂.1.2 heq hle
        · exact (hinj_le t₂ t₁ ht₂.1.1 ht₂.1.2 ht₁.1.1 ht₁.1.2 heq.symm hle).symm
    have hBlocks : Blocks.card ≤ K * Q₁.totient := by
      calc
        Blocks.card ≤ ∑ b ∈ Finset.range K,
            ((Finset.Ico (b * Q₁) ((b + 1) * Q₁)).filter
              (fun t => Nat.Coprime (j₀ + 2 * M * t) Q₁)).card := Finset.card_biUnion_le
        _ ≤ ∑ _b ∈ Finset.range K, Q₁.totient := Finset.sum_le_sum fun b _ => hblock b
        _ = K * Q₁.totient := by simp
    exact hmap_Ssub.trans (hBlocks.trans_eq (mul_comm K Q₁.totient))
  · change Ssub.card ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

private lemma card_Ico_modEq_le (N M r : ℕ) (_hM : 1 ≤ M) :
    ((Finset.Ico 1 N).filter (fun j => j % M = r % M)).card ≤ (N - 1) / M + 1 := by
  let S := (Finset.Ico 1 N).filter (fun j => j % M = r % M)
  by_cases hne : S.Nonempty
  · let j₀ := S.min' hne
    have hj₀ : j₀ ∈ S := Finset.min'_mem S hne
    have hj₀_ge : 1 ≤ j₀ := (Finset.mem_Ico.mp (Finset.mem_filter.mp hj₀).1).1
    have hinj : S.card ≤ (Finset.range ((N - 1) / M + 1)).card := by
      refine Finset.card_le_card_of_injOn (fun j => (j - j₀) / M) ?_ ?_
      · intro j hj
        have hle := Finset.min'_le S j hj
        simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hj hj₀ ⊢
        have hlt : (j - j₀) / M ≤ (N - 1) / M := by
          apply Nat.div_le_div_right
          omega
        rw [Finset.mem_range]
        omega
      · intro j₁ hj₁ j₂ hj₂ heq
        dsimp only at heq
        have hle₁ := Finset.min'_le S j₁ hj₁
        have hle₂ := Finset.min'_le S j₂ hj₂
        simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hj₁ hj₂ hj₀
        have hdvd₁ : M ∣ j₁ - j₀ := nat_dvd_sub_of_mod_eq hle₁ (hj₁.2.trans hj₀.2.symm)
        have hdvd₂ : M ∣ j₂ - j₀ := nat_dvd_sub_of_mod_eq hle₂ (hj₂.2.trans hj₀.2.symm)
        have h1 : j₁ - j₀ = M * ((j₁ - j₀) / M) := (Nat.mul_div_cancel' hdvd₁).symm
        have h2 : j₂ - j₀ = M * ((j₂ - j₀) / M) := (Nat.mul_div_cancel' hdvd₂).symm
        have hdiff : j₁ - j₀ = j₂ - j₀ := by rw [h1, h2, heq]
        omega
    simpa using hinj
  · change S.card ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

/-! ### 3. Quadratic residues mod p^2 -/

private lemma mod_sq_roots_pair {n p r₁ r₂ : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hndvd : ¬ p ^ 2 ∣ n)
    (hr₁ : r₁ < p ^ 2) (hr₂ : r₂ < p ^ 2)
    (heq₁ : r₁ ^ 2 % p ^ 2 = n % p ^ 2) (heq₂ : r₂ ^ 2 % p ^ 2 = n % p ^ 2) :
    r₁ = r₂ ∨ r₁ + r₂ = p ^ 2 := by
  have hndvd_r₁ : ¬ p ∣ r₁ := by
    intro h
    have hsq : p ^ 2 ∣ r₁ ^ 2 := pow_dvd_pow_of_dvd h 2
    have hmod : n % p ^ 2 = 0 := by
      rw [← heq₁]
      exact Nat.mod_eq_zero_of_dvd hsq
    exact hndvd (Nat.dvd_of_mod_eq_zero hmod)
  have hr₁_pos : 0 < r₁ := by
    by_contra h0
    have : r₁ = 0 := by omega
    subst this
    exact hndvd_r₁ (dvd_zero p)
  have hr₂_pos : 0 < r₂ := by
    by_contra h0
    have : r₂ = 0 := by omega
    subst this
    have : n % p ^ 2 = 0 := by simpa using heq₂.symm
    exact hndvd (Nat.dvd_of_mod_eq_zero this)
  have hdiffZ : ((p ^ 2 : ℕ) : ℤ) ∣ ((r₁ : ℤ) - r₂) * ((r₁ : ℤ) + r₂) := by
    have hmodZ : ((r₁ : ℤ) ^ 2) % ((p ^ 2 : ℕ) : ℤ) = ((r₂ : ℤ) ^ 2) % ((p ^ 2 : ℕ) : ℤ) := by
      have : r₁ ^ 2 % p ^ 2 = r₂ ^ 2 % p ^ 2 := heq₁.trans heq₂.symm
      exact_mod_cast this
    have hdvd := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmodZ)
    have hfac : (r₁ : ℤ) ^ 2 - (r₂ : ℤ) ^ 2 = ((r₁ : ℤ) - r₂) * ((r₁ : ℤ) + r₂) := by ring
    rwa [← hfac]
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hnot_both : ¬ ((p : ℤ) ∣ (r₁ : ℤ) - r₂) ∨ ¬ ((p : ℤ) ∣ (r₁ : ℤ) + r₂) := by
    by_contra hboth
    push Not at hboth
    have hsum : (p : ℤ) ∣ 2 * (r₁ : ℤ) := by
      have hsum_eq : ((r₁ : ℤ) - r₂) + ((r₁ : ℤ) + r₂) = 2 * (r₁ : ℤ) := by ring
      rw [← hsum_eq]
      exact dvd_add hboth.1 hboth.2
    rcases hpZ.dvd_or_dvd hsum with h2 | hr1
    · have : p ∣ 2 := Int.natCast_dvd_natCast.mp h2
      have hle : p ≤ 2 := Nat.le_of_dvd (by omega) this
      have := hp.two_le
      omega
    · exact hndvd_r₁ (Int.natCast_dvd_natCast.mp hr1)
  rcases hnot_both with hcop | hcop
  · have hiscop : IsCoprime ((p : ℤ) ^ 2) ((r₁ : ℤ) - r₂) := by
      rw [IsCoprime.pow_left_iff (by norm_num)]
      exact hpZ.irreducible.coprime_iff_not_dvd.mpr hcop
    have hdvd_add : ((p ^ 2 : ℕ) : ℤ) ∣ (r₁ : ℤ) + r₂ := by
      push_cast at hdiffZ ⊢
      exact hiscop.dvd_of_dvd_mul_left hdiffZ
    have hpos_add : 0 < (r₁ : ℤ) + r₂ := by omega
    have hle_add := Int.le_of_dvd hpos_add hdvd_add
    have hlt_2p2 : (r₁ : ℤ) + r₂ < 2 * ((p ^ 2 : ℕ) : ℤ) := by omega
    rcases hdvd_add with ⟨k, hk⟩
    have hk1 : k = 1 := by nlinarith
    have hsumZ : (r₁ : ℤ) + r₂ = ((p ^ 2 : ℕ) : ℤ) := by
      rw [hk1, mul_one] at hk
      exact hk
    right
    exact_mod_cast hsumZ
  · have hiscop : IsCoprime ((p : ℤ) ^ 2) ((r₁ : ℤ) + r₂) := by
      rw [IsCoprime.pow_left_iff (by norm_num)]
      exact hpZ.irreducible.coprime_iff_not_dvd.mpr hcop
    have hdvd_sub : ((p ^ 2 : ℕ) : ℤ) ∣ (r₁ : ℤ) - r₂ := by
      push_cast at hdiffZ ⊢
      exact hiscop.dvd_of_dvd_mul_right hdiffZ
    rcases hdvd_sub with ⟨k, hk⟩
    have hp2_posZ : (0 : ℤ) < ((p ^ 2 : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.pos 2
    have hr₁Z : (r₁ : ℤ) < ((p ^ 2 : ℕ) : ℤ) := by exact_mod_cast hr₁
    have hr₂Z : (r₂ : ℤ) < ((p ^ 2 : ℕ) : ℤ) := by exact_mod_cast hr₂
    have hr₁_nn : (0 : ℤ) ≤ (r₁ : ℤ) := Int.natCast_nonneg r₁
    have hr₂_nn : (0 : ℤ) ≤ (r₂ : ℤ) := Int.natCast_nonneg r₂
    have hk0 : k = 0 := by
      by_contra! hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hk_le : k ≤ -1 := by omega
        nlinarith only [hk, hk_le, hr₁Z, hr₂Z, hr₁_nn, hr₂_nn, hp2_posZ]
      · have hk_ge : 1 ≤ k := by omega
        nlinarith only [hk, hk_ge, hr₁Z, hr₂Z, hr₁_nn, hr₂_nn, hp2_posZ]
    have heqZ : (r₁ : ℤ) = (r₂ : ℤ) := by
      rw [hk0, mul_zero] at hk
      omega
    left
    exact_mod_cast heqZ

private lemma card_mod_sq_roots_le_two (n p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hndvd : ¬ p ^ 2 ∣ n) :
    ((Finset.range (p ^ 2)).filter (fun r => r ^ 2 % p ^ 2 = n % p ^ 2)).card ≤ 2 := by
  let R := (Finset.range (p ^ 2)).filter (fun r => r ^ 2 % p ^ 2 = n % p ^ 2)
  by_cases hne : R.Nonempty
  · obtain ⟨r₁, hr₁⟩ := hne
    have hsub : R ⊆ ({r₁, p ^ 2 - r₁} : Finset ℕ) := by
      intro r hr
      simp only [R, Finset.mem_filter, Finset.mem_range] at hr hr₁
      rcases mod_sq_roots_pair hp hp2 hndvd hr₁.1 hr.1 hr₁.2 hr.2 with rfl | heq
      · simp
      · simp [show r = p ^ 2 - r₁ by omega]
    exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  · change R.card ≤ 2
    rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    omega

private lemma card_S_bad_prime_le_one (N n Q₁ p : ℕ)
    (hp : p.Prime) (hp2 : p ≠ 2) (hndvd : ¬ p ^ 2 ∣ n) (hNp : N < p ^ 2) (hNsq : N ^ 2 ≤ n) :
    ((Finset.Ico 1 N).filter (fun j => j % 2 ≠ n % 2 ∧ Nat.Coprime j Q₁ ∧ p ^ 2 ∣ n - j ^ 2)).card ≤ 1 := by
  let B := (Finset.Ico 1 N).filter (fun j => j % 2 ≠ n % 2 ∧ Nat.Coprime j Q₁ ∧ p ^ 2 ∣ n - j ^ 2)
  by_cases hle1 : B.card ≤ 1
  · exact hle1
  · exfalso
    have hgt : 1 < B.card := by omega
    obtain ⟨j₁, hj₁, j₂, hj₂, hne⟩ := Finset.one_lt_card.mp hgt
    simp only [B, Finset.mem_filter, Finset.mem_Ico] at hj₁ hj₂
    have hj₁_lt : j₁ < p ^ 2 := lt_trans hj₁.1.2 hNp
    have hj₂_lt : j₂ < p ^ 2 := lt_trans hj₂.1.2 hNp
    have hmod₁ : j₁ ^ 2 % p ^ 2 = n % p ^ 2 := by
      have hsq : j₁ ^ 2 < n := lt_of_lt_of_le (Nat.pow_lt_pow_left hj₁.1.2 (by norm_num)) hNsq
      rcases hj₁.2.2.2 with ⟨k, hk⟩
      have hn : n = j₁ ^ 2 + p ^ 2 * k := by omega
      rw [hn, Nat.add_mul_mod_self_left]
    have hmod₂ : j₂ ^ 2 % p ^ 2 = n % p ^ 2 := by
      have hsq : j₂ ^ 2 < n := lt_of_lt_of_le (Nat.pow_lt_pow_left hj₂.1.2 (by norm_num)) hNsq
      rcases hj₂.2.2.2 with ⟨k, hk⟩
      have hn : n = j₂ ^ 2 + p ^ 2 * k := by omega
      rw [hn, Nat.add_mul_mod_self_left]
    rcases mod_sq_roots_pair hp hp2 hndvd hj₁_lt hj₂_lt hmod₁ hmod₂ with heq | hsum
    · exact hne heq
    · have hpodd : p % 2 = 1 := by
        rcases hp.eq_two_or_odd with rfl | h
        · exact False.elim (hp2 rfl)
        · exact h
      have hp2odd : p ^ 2 % 2 = 1 := by
        rw [pow_two, Nat.mul_mod, hpodd]
      have hpar1 := hj₁.2.1
      have hpar2 := hj₂.2.1
      omega

/-! ### 4. Jarnik 3-point concavity bound for p > N / 3 -/

private lemma jarnik_grid_sum_le (T w K : ℕ) (hw : 1 ≤ w) (hKw : K * w ≤ T - 1) :
    2 * w * (∑ b ∈ Finset.Icc 1 K, (T - 1 - w * b)) ≤ T ^ 2 := by
  by_cases hK0 : K = 0
  · subst hK0
    simp
  have hK1 : 1 ≤ K := by omega
  have hwT : w ≤ T - 1 := by
    have : 1 * w ≤ K * w := Nat.mul_le_mul_right w hK1
    omega
  have hT1 : 1 ≤ T := by omega
  have hid : ∀ k : ℕ, k * w ≤ T - 1 →
      (2 : ℤ) * (w : ℤ) * (∑ b ∈ Finset.Icc 1 k, ((T : ℤ) - 1 - (w : ℤ) * (b : ℤ))) =
        (w : ℤ) * (k : ℤ) * (2 * ((T : ℤ) - 1) - (w : ℤ) * (k : ℤ) - (w : ℤ)) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk' : k * w ≤ T - 1 := by nlinarith [Nat.zero_le w]
      have ih' := ih hk'
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
      rw [hIcc, Finset.sum_insert hnot, mul_add, ih']
      push_cast
      ring
  have hcast_sum : ((∑ b ∈ Finset.Icc 1 K, (T - 1 - w * b) : ℕ) : ℤ) =
      ∑ b ∈ Finset.Icc 1 K, ((T : ℤ) - 1 - (w : ℤ) * (b : ℤ)) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hbK : b ≤ K := (Finset.mem_Icc.mp hb).2
    have hle : w * b ≤ T - 1 := by nlinarith
    omega
  have hidK := hid K hKw
  have h4 : 4 * ((2 : ℤ) * (w : ℤ) * ((∑ b ∈ Finset.Icc 1 K, (T - 1 - w * b) : ℕ) : ℤ)) ≤
      4 * ((T : ℤ) ^ 2) := by
    rw [hcast_sum, hidK]
    set X : ℤ := (w : ℤ) * (K : ℤ)
    set Y : ℤ := 2 * ((T : ℤ) - 1) - X - (w : ℤ)
    have hX_nonneg : 0 ≤ X := by positivity
    have hX_le : X ≤ (T : ℤ) - 1 := by
      dsimp [X]
      exact_mod_cast (by simpa [mul_comm] using hKw : w * K ≤ T - 1)
    have hw_le : (w : ℤ) ≤ (T : ℤ) - 1 := by exact_mod_cast hwT
    have hY_nonneg : 0 ≤ Y := by dsimp [Y]; omega
    have hXY : X + Y ≤ 2 * (T : ℤ) := by dsimp [X, Y]; omega
    have hsum_nonneg : 0 ≤ X + Y := by omega
    have hsq : 4 * (X * Y) ≤ (X + Y) ^ 2 := by nlinarith [sq_nonneg (X - Y)]
    have hsq2 : (X + Y) ^ 2 ≤ (2 * (T : ℤ)) ^ 2 := by nlinarith
    linarith
  exact_mod_cast (by linarith : (2 : ℤ) * (w : ℤ) * ((∑ b ∈ Finset.Icc 1 K, (T - 1 - w * b) : ℕ) : ℤ) ≤ (T : ℤ) ^ 2)

private def hasOddPrimeRep (N n m j : ℕ) : Bool :=
  decide (0 < ((Finset.range (N + 1)).filter
    (fun p => p.Prime ∧ p ≠ 2 ∧ j ^ 2 + m * p ^ 2 = n)).card)

private lemma hasOddPrimeRep_iff (N n m j : ℕ) :
    hasOddPrimeRep N n m j = true ↔
      ∃ p ∈ Finset.range (N + 1), p.Prime ∧ p ≠ 2 ∧ j ^ 2 + m * p ^ 2 = n := by
  unfold hasOddPrimeRep
  rw [decide_eq_true_eq, Finset.card_pos]
  simp only [Finset.Nonempty, Finset.mem_filter]

private lemma jarnik_bound_m (N n m T : ℕ)
    (hm : 1 ≤ m) (hN : 1 ≤ N) (_hNsq : N ^ 2 ≤ n) (hn_lt : n < (N + 1) ^ 2)
    (hT_pos : 1 ≤ T) (hT_cube : T ^ 3 ≤ m.sqrt * N) :
    ((Finset.Ico 1 N).filter (fun j => j % 2 ≠ n % 2 ∧
      hasOddPrimeRep N n m j = true)).card ≤ 1 + (3 * N) / (2 * T) := by
  let Em := (Finset.Ico 1 N).filter (fun j => j % 2 ≠ n % 2 ∧ hasOddPrimeRep N n m j = true)
  by_cases hcard1 : Em.card ≤ 1
  · exact hcard1.trans (Nat.le_add_right 1 _)
  · let L := Em.sort (· ≤ ·)
    have hL_len : L.length = Em.card := Em.length_sort _
    have hL_nodup : L.Nodup := Em.sort_nodup _
    have hL_sorted : L.Pairwise (· ≤ ·) := Em.pairwise_sort _
    have hL_strict : L.Pairwise (· < ·) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      have hle : L[i] ≤ L[j] := List.pairwise_iff_getElem.mp hL_sorted i j hi hj hij
      have hne : L[i] ≠ L[j] := fun h => by
        have heq : (⟨i, hi⟩ : Fin L.length) = ⟨j, hj⟩ :=
          List.nodup_iff_injective_getElem.mp hL_nodup h
        simp only [Fin.mk.injEq] at heq
        omega
      exact lt_of_le_of_ne hle hne
    let t := Em.card - 1
    have ht_pos : 1 ≤ t := by omega
    have hLt : t + 1 = L.length := by omega
    let x : ℕ → ℕ := fun i => L.getD i 0
    let y : ℕ → ℕ := fun i => Nat.sqrt ((n - (x i) ^ 2) / m)
    have hx_mem : ∀ i ≤ t, x i ∈ Em := by
      intro i hi
      have hlt : i < L.length := by omega
      have : x i = L[i] := by simp [x, List.getD_eq_getElem?_getD, hlt]
      rw [this, ← Em.mem_sort (· ≤ ·)]
      exact List.getElem_mem hlt
    have hxy_prop : ∀ i ≤ t, 1 ≤ x i ∧ x i < N ∧ (x i) % 2 ≠ n % 2 ∧
        (y i).Prime ∧ (y i) ≠ 2 ∧ (y i) % 2 = 1 ∧ (x i) ^ 2 + m * (y i) ^ 2 = n := by
      intro i hi
      have hmem := hx_mem i hi
      simp only [Em, Finset.mem_filter, Finset.mem_Ico] at hmem
      rcases hmem with ⟨⟨h1, hN'⟩, hpar, hrep⟩
      rw [hasOddPrimeRep_iff] at hrep
      rcases hrep with ⟨p, _, hp, hp2, heq⟩
      have hdiv : (n - (x i) ^ 2) / m = p ^ 2 := by
        have hsub : n - (x i) ^ 2 = m * p ^ 2 := by omega
        rw [hsub, Nat.mul_div_cancel_left _ (by omega)]
      have hy_eq : y i = p := by simp [y, hdiv, Nat.sqrt_eq']
      have hyodd : (y i) % 2 = 1 := by
        rw [hy_eq]
        rcases hp.eq_two_or_odd with rfl | h
        · exact False.elim (hp2 rfl)
        · exact h
      exact ⟨h1, hN', hpar, hy_eq ▸ hp, hy_eq ▸ hp2, hyodd, hy_eq ▸ heq⟩
    have hx_lt : ∀ i j, i < j → j ≤ t → x i < x j := by
      intro i j hij hj
      have hiL : i < L.length := by omega
      have hjL : j < L.length := by omega
      have hxi : x i = L[i] := by simp [x, List.getD_eq_getElem?_getD, hiL]
      have hxj : x j = L[j] := by simp [x, List.getD_eq_getElem?_getD, hjL]
      rw [hxi, hxj]
      exact List.pairwise_iff_getElem.mp hL_strict i j hiL hjL hij
    have hy_gt : ∀ i j, i < j → j ≤ t → y j < y i := by
      intro i j hij hj
      have hi := hxy_prop i (by omega)
      have hj' := hxy_prop j hj
      have hxl := hx_lt i j hij hj
      have hxsq : (x i) ^ 2 < (x j) ^ 2 := Nat.pow_lt_pow_left hxl (by norm_num)
      have hysq : m * (y j) ^ 2 < m * (y i) ^ 2 := by nlinarith [hi.2.2.2.2.2.2, hj'.2.2.2.2.2.2]
      have hysq' : (y j) ^ 2 < (y i) ^ 2 := Nat.lt_of_mul_lt_mul_left hysq
      by_contra! hle
      exact (Nat.not_lt_of_ge (Nat.pow_le_pow_left hle 2)) hysq'
    let u : ℕ → ℕ := fun i => (x (i + 1) - x i) / 2
    let v : ℕ → ℕ := fun i => (y i - y (i + 1)) / 2
    have huv_step : ∀ i < t, 1 ≤ u i ∧ 1 ≤ v i ∧
        x (i + 1) = x i + 2 * u i ∧ y i = y (i + 1) + 2 * v i := by
      intro i hit
      have hi := hxy_prop i (by omega)
      have hi1 := hxy_prop (i + 1) (by omega)
      have hxl := hx_lt i (i + 1) (by omega) (by omega)
      have hyl := hy_gt i (i + 1) (by omega) (by omega)
      have hx2 : 2 ∣ x (i + 1) - x i := by omega
      have hy2 : 2 ∣ y i - y (i + 1) := by omega
      have hu_def : 2 * u i = x (i + 1) - x i := by
        dsimp [u]; exact Nat.mul_div_cancel' hx2
      have hv_def : 2 * v i = y i - y (i + 1) := by
        dsimp [v]; exact Nat.mul_div_cancel' hy2
      refine ⟨by omega, by omega, by omega, by omega⟩
    have hslope_adj : ∀ i, i + 1 < t → v i * u (i + 1) < u i * v (i + 1) := by
      intro i hi1
      have hs0 := huv_step i (by omega)
      have hs1 := huv_step (i + 1) hi1
      have hp0 := hxy_prop i (by omega)
      have hp1 := hxy_prop (i + 1) (by omega)
      have hp2 := hxy_prop (i + 2) (by omega)
      have hxl := hx_lt i (i + 2) (by omega) (by omega)
      have hyl := hy_gt i (i + 2) (by omega) (by omega)
      have hsq_eq : ∀ a b c d u' v' : ℕ,
          a ^ 2 + m * c ^ 2 = n → b ^ 2 + m * d ^ 2 = n →
          b = a + 2 * u' → c = d + 2 * v' →
          u' * (a + b) = m * v' * (c + d) := by
        intro a b c d u' v' ha hb hbu hcv
        have hL : n = a ^ 2 + m * d ^ 2 + 2 * (m * v' * (c + d)) := by
          rw [← ha, hcv]; ring
        have hR : n = a ^ 2 + m * d ^ 2 + 2 * (u' * (a + b)) := by
          rw [← hb, hbu]; ring
        linarith only [hL, hR]
      have h1 : u i * (x i + x (i + 1)) = m * v i * (y i + y (i + 1)) :=
        hsq_eq (x i) (x (i + 1)) (y i) (y (i + 1)) (u i) (v i)
          hp0.2.2.2.2.2.2 hp1.2.2.2.2.2.2 hs0.2.2.1 hs0.2.2.2
      have h2 : u (i + 1) * (x (i + 1) + x (i + 2)) = m * v (i + 1) * (y (i + 1) + y (i + 2)) :=
        hsq_eq (x (i + 1)) (x (i + 2)) (y (i + 1)) (y (i + 2)) (u (i + 1)) (v (i + 1))
          hp1.2.2.2.2.2.2 hp2.2.2.2.2.2.2 hs1.2.2.1 hs1.2.2.2
      have hsum_x : x i + x (i + 1) < x (i + 1) + x (i + 2) := by omega
      have hsum_y : y (i + 1) + y (i + 2) < y i + y (i + 1) := by omega
      have hpos_y : 0 < y (i + 1) + y (i + 2) := by
        have := hp1.2.2.2.1.pos; omega
      have hpos_x : 0 < x (i + 1) + x (i + 2) := by omega
      have hstrict1 : (x i + x (i + 1)) * (y (i + 1) + y (i + 2)) <
          (x (i + 1) + x (i + 2)) * (y i + y (i + 1)) :=
        ((Nat.mul_lt_mul_right hpos_y).mpr hsum_x).trans ((Nat.mul_lt_mul_left hpos_x).mpr hsum_y)
      have hu_pos : 0 < u i * u (i + 1) := Nat.mul_pos (by omega) (by omega)
      have hmul_u := (Nat.mul_lt_mul_left hu_pos).mpr hstrict1
      have hL : v i * u (i + 1) * (m * (y i + y (i + 1)) * (y (i + 1) + y (i + 2))) =
          u i * u (i + 1) * ((x i + x (i + 1)) * (y (i + 1) + y (i + 2))) := by
        calc
          v i * u (i + 1) * (m * (y i + y (i + 1)) * (y (i + 1) + y (i + 2)))
              = (m * v i * (y i + y (i + 1))) * u (i + 1) * (y (i + 1) + y (i + 2)) := by ring
          _ = (u i * (x i + x (i + 1))) * u (i + 1) * (y (i + 1) + y (i + 2)) := by rw [← h1]
          _ = u i * u (i + 1) * ((x i + x (i + 1)) * (y (i + 1) + y (i + 2))) := by ring
      have hR : u i * v (i + 1) * (m * (y i + y (i + 1)) * (y (i + 1) + y (i + 2))) =
          u i * u (i + 1) * ((x (i + 1) + x (i + 2)) * (y i + y (i + 1))) := by
        calc
          u i * v (i + 1) * (m * (y i + y (i + 1)) * (y (i + 1) + y (i + 2)))
              = u i * (m * v (i + 1) * (y (i + 1) + y (i + 2))) * (y i + y (i + 1)) := by ring
          _ = u i * (u (i + 1) * (x (i + 1) + x (i + 2))) * (y i + y (i + 1)) := by rw [← h2]
          _ = u i * u (i + 1) * ((x (i + 1) + x (i + 2)) * (y i + y (i + 1))) := by ring
      rw [← hL, ← hR] at hmul_u
      exact Nat.lt_of_mul_lt_mul_right hmul_u
    have hslope : ∀ i j, i < j → j < t → v i * u j < u i * v j := by
      intro i j hij hjt
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
      induction d with
      | zero => exact hslope_adj i hjt
      | succ d ih =>
        have ih' : v i * u (i + 1 + d) < u i * v (i + 1 + d) := by
          simpa only [show i + 1 + d = i + d + 1 by omega] using ih (by omega) (by omega)
        have hadj := hslope_adj (i + 1 + d) (by omega)
        have hmid := huv_step (i + 1 + d) (by omega)
        have hmul : v i * u (i + 1 + d + 1) * (u (i + 1 + d) * v (i + 1 + d)) <
            u i * v (i + 1 + d + 1) * (u (i + 1 + d) * v (i + 1 + d)) := by
          calc
            v i * u (i + 1 + d + 1) * (u (i + 1 + d) * v (i + 1 + d))
                = (v i * u (i + 1 + d)) * (v (i + 1 + d) * u (i + 1 + d + 1)) := by ring
            _ < (u i * v (i + 1 + d)) * (u (i + 1 + d) * v (i + 1 + d + 1)) := by
                exact Nat.mul_lt_mul_of_lt_of_lt ih' hadj
            _ = u i * v (i + 1 + d + 1) * (u (i + 1 + d) * v (i + 1 + d)) := by ring
        simpa only [show i + (d + 1) + 1 = i + 1 + d + 1 by omega] using
          Nat.lt_of_mul_lt_mul_right hmul
    let g : ℕ → ℕ := fun i => Nat.gcd (u i) (v i)
    let red : ℕ → ℕ × ℕ := fun i => (u i / g i, v i / g i)
    have hred_prop : ∀ i < t, 1 ≤ (red i).1 ∧ 1 ≤ (red i).2 ∧
        (red i).1 ≤ u i ∧ (red i).2 ≤ v i ∧
        (red i).1 * g i = u i ∧ (red i).2 * g i = v i := by
      intro i hit
      have hs := huv_step i hit
      have hg_pos : 0 < g i := Nat.gcd_pos_of_pos_left (v i) (by omega)
      have hdu : g i ∣ u i := Nat.gcd_dvd_left (u i) (v i)
      have hdv : g i ∣ v i := Nat.gcd_dvd_right (u i) (v i)
      have h1 : (red i).1 * g i = u i := Nat.div_mul_cancel hdu
      have h2 : (red i).2 * g i = v i := Nat.div_mul_cancel hdv
      refine ⟨?_, ?_, Nat.div_le_self _ _, Nat.div_le_self _ _, h1, h2⟩
      · by_contra! h0
        have : (red i).1 = 0 := by omega
        rw [this, zero_mul] at h1
        omega
      · by_contra! h0
        have : (red i).2 = 0 := by omega
        rw [this, zero_mul] at h2
        omega
    have hred_inj : Set.InjOn red (Finset.range t) := by
      intro i hi j hj heq
      simp only [Finset.mem_coe, Finset.mem_range] at hi hj
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exfalso
        have hsl := hslope i j hlt hj
        have hpi := hred_prop i hi
        have hpj := hred_prop j hj
        have heq1 : (red i).1 = (red j).1 := congrArg Prod.fst heq
        have heq2 : (red i).2 = (red j).2 := congrArg Prod.snd heq
        have hcross : v i * u j = u i * v j := by
          calc
            v i * u j = ((red i).2 * g i) * ((red j).1 * g j) := by rw [hpi.2.2.2.2.2, hpj.2.2.2.2.1]
            _ = ((red j).2 * g i) * ((red i).1 * g j) := by rw [heq1, heq2]
            _ = ((red i).1 * g i) * ((red j).2 * g j) := by ring
            _ = u i * v j := by rw [hpi.2.2.2.2.1, hpj.2.2.2.2.2]
        omega
      · rfl
      · exfalso
        have hsl := hslope j i hgt hi
        have hpi := hred_prop i hi
        have hpj := hred_prop j hj
        have heq1 : (red i).1 = (red j).1 := congrArg Prod.fst heq
        have heq2 : (red i).2 = (red j).2 := congrArg Prod.snd heq
        have hcross : v j * u i = u j * v i := by
          calc
            v j * u i = ((red j).2 * g j) * ((red i).1 * g i) := by rw [hpj.2.2.2.2.2, hpi.2.2.2.2.1]
            _ = ((red i).2 * g j) * ((red j).1 * g i) := by rw [heq1, heq2]
            _ = ((red j).1 * g j) * ((red i).2 * g i) := by ring
            _ = u j * v i := by rw [hpj.2.2.2.2.1, hpi.2.2.2.2.2]
        omega
    let w := m.sqrt
    have hw_pos : 1 ≤ w := Nat.le_sqrt.mpr (by simpa using hm)
    have hw_sq : w ^ 2 ≤ m := Nat.sqrt_le' m
    let A := (Finset.range t).filter (fun i => (red i).1 + w * (red i).2 < T)
    let B := (Finset.range t).filter (fun i => T ≤ (red i).1 + w * (red i).2)
    have ht_sum : t = A.card + B.card := by
      have hdisj : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro i hi₁ hi₂
        simp only [A, B, Finset.mem_filter] at hi₁ hi₂
        omega
      have hunion : A ∪ B = Finset.range t := by
        ext i
        simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h
          rcases lt_or_ge ((red i).1 + w * (red i).2) T with hlt | hge
          · exact Or.inl ⟨h, hlt⟩
          · exact Or.inr ⟨h, hge⟩
      rw [← Finset.card_range t, ← hunion, Finset.card_union_of_disjoint hdisj]
    have hA : 2 * w * A.card ≤ T ^ 2 := by
      let K := (T - 1) / w
      let Grid := (Finset.Icc 1 K).biUnion fun b =>
          (Finset.Ico 1 (T - w * b)).image (fun a => (a, b))
      have hA_sub : A.card ≤ Grid.card := by
        refine Finset.card_le_card_of_injOn red ?_ ?_
        · intro i hi
          simp only [A, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi
          have hp := hred_prop i hi.1
          have hbw : w * (red i).2 ≤ T - 1 := by omega
          have hbK : (red i).2 ≤ K := by
            rw [mul_comm] at hbw
            exact Nat.le_div_iff_mul_le hw_pos |>.mpr hbw
          have ha_lt : (red i).1 < T - w * (red i).2 := by omega
          simp only [Grid, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_Icc,
            Finset.mem_image, Finset.mem_Ico]
          exact ⟨(red i).2, ⟨hp.2.1, hbK⟩, (red i).1, ⟨hp.1, ha_lt⟩, rfl⟩
        · intro i hi j hj heq
          exact hred_inj (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1 heq
      have hGrid_card : Grid.card ≤ ∑ b ∈ Finset.Icc 1 K, (T - 1 - w * b) := by
        calc
          Grid.card ≤ ∑ b ∈ Finset.Icc 1 K,
              ((Finset.Ico 1 (T - w * b)).image (fun a => (a, b))).card := Finset.card_biUnion_le
          _ ≤ ∑ b ∈ Finset.Icc 1 K, (T - 1 - w * b) := by
              refine Finset.sum_le_sum fun b _ => ?_
              have hcard_img : ((Finset.Ico 1 (T - w * b)).image (fun a => (a, b))).card ≤
                  (Finset.Ico 1 (T - w * b)).card := Finset.card_image_le
              exact hcard_img.trans (by simp [Nat.card_Ico]; omega)
      have hKw : K * w ≤ T - 1 := Nat.div_mul_le_self (T - 1) w
      have hj := jarnik_grid_sum_le T w K hw_pos hKw
      have hmul : 2 * w * A.card ≤ 2 * w * ∑ b ∈ Finset.Icc 1 K, (T - 1 - w * b) :=
        Nat.mul_le_mul_left (2 * w) (hA_sub.trans hGrid_card)
      exact hmul.trans hj
    have hB : T * B.card ≤ N := by
      have hsum_B : T * B.card ≤ ∑ i ∈ B, ((red i).1 + w * (red i).2) := by
        calc
          T * B.card = ∑ _i ∈ B, T := by simp [mul_comm]
          _ ≤ ∑ i ∈ B, ((red i).1 + w * (red i).2) := by
              refine Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
      have hsum_uv : ∑ i ∈ B, ((red i).1 + w * (red i).2) ≤
          ∑ i ∈ Finset.range t, u i + w * ∑ i ∈ Finset.range t, v i := by
        calc
          ∑ i ∈ B, ((red i).1 + w * (red i).2)
              ≤ ∑ i ∈ B, (u i + w * v i) := by
                refine Finset.sum_le_sum fun i hi => ?_
                have hi' : i < t := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
                have hp := hred_prop i hi'
                nlinarith [hp.2.2.1, hp.2.2.2.1]
          _ ≤ ∑ i ∈ Finset.range t, (u i + w * v i) := by
                refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
                exact Finset.filter_subset _ _
          _ = ∑ i ∈ Finset.range t, u i + w * ∑ i ∈ Finset.range t, v i := by
                rw [Finset.sum_add_distrib, Finset.mul_sum]
      have htele_u : ∀ k ≤ t, 2 * ∑ i ∈ Finset.range k, u i + x 0 = x k := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ih =>
          have ih' := ih (by omega)
          have hs := huv_step k (by omega)
          rw [Finset.sum_range_succ, mul_add]
          omega
      have htele_v : ∀ k ≤ t, 2 * ∑ i ∈ Finset.range k, v i + y k = y 0 := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ih =>
          have ih' := ih (by omega)
          have hs := huv_step k (by omega)
          rw [Finset.sum_range_succ, mul_add]
          omega
      have hu_bound : 2 * ∑ i ∈ Finset.range t, u i ≤ N - 1 := by
        have ht_u := htele_u t le_rfl
        have hpt := hxy_prop t le_rfl
        have hp0 := hxy_prop 0 (Nat.zero_le t)
        omega
      have hv_bound : 2 * w * ∑ i ∈ Finset.range t, v i ≤ N := by
        have ht_v := htele_v t le_rfl
        have hp0 := hxy_prop 0 (Nat.zero_le t)
        have hwy0_sq : (w * y 0) ^ 2 < (N + 1) ^ 2 := by
          calc
            (w * y 0) ^ 2 = w ^ 2 * (y 0) ^ 2 := by ring
            _ ≤ m * (y 0) ^ 2 := Nat.mul_le_mul_right _ hw_sq
            _ ≤ (x 0) ^ 2 + m * (y 0) ^ 2 := Nat.le_add_left _ _
            _ = n := hp0.2.2.2.2.2.2
            _ < (N + 1) ^ 2 := hn_lt
        have hwy0 : w * y 0 < N + 1 := by
          by_contra! hge
          have := Nat.pow_le_pow_left hge 2
          omega
        have htv' : 2 * ∑ i ∈ Finset.range t, v i ≤ y 0 := by omega
        calc
          2 * w * ∑ i ∈ Finset.range t, v i = w * (2 * ∑ i ∈ Finset.range t, v i) := by ring
          _ ≤ w * y 0 := Nat.mul_le_mul_left w htv'
          _ ≤ N := by omega
      have hu_div : ∑ i ∈ Finset.range t, u i ≤ (N - 1) / 2 :=
        Nat.le_div_iff_mul_le (by norm_num) |>.mpr (by omega)
      have hv_div : w * ∑ i ∈ Finset.range t, v i ≤ N / 2 :=
        Nat.le_div_iff_mul_le (by norm_num) |>.mpr (by
          have : 2 * (w * ∑ i ∈ Finset.range t, v i) = 2 * w * ∑ i ∈ Finset.range t, v i := by ring
          omega)
      omega
    have hcomb : 2 * w * T * t ≤ 3 * w * N := by
      calc
        2 * w * T * t = T * (2 * w * A.card) + 2 * w * (T * B.card) := by
            rw [ht_sum]; ring
        _ ≤ T * T ^ 2 + 2 * w * N := by
            exact Nat.add_le_add (Nat.mul_le_mul_left T hA) (Nat.mul_le_mul_left (2 * w) hB)
        _ = T ^ 3 + 2 * w * N := by ring
        _ ≤ m.sqrt * N + 2 * w * N := Nat.add_le_add_right hT_cube _
        _ = 3 * w * N := by dsimp [w]; ring
    have hw_mul : 2 * T * t ≤ 3 * N := by
      have hmul : w * (2 * T * t) ≤ w * (3 * N) := by
        calc
          w * (2 * T * t) = 2 * w * T * t := by ring
          _ ≤ 3 * w * N := hcomb
          _ = w * (3 * N) := by ring
      exact Nat.le_of_mul_le_mul_left hmul hw_pos
    have ht_le : t ≤ (3 * N) / (2 * T) :=
      Nat.le_div_iff_mul_le (by omega) |>.mpr (by
        calc t * (2 * T) = 2 * T * t := by ring
          _ ≤ 3 * N := hw_mul)
    have hEm_le : Em.card ≤ 1 + t := by omega
    exact hEm_le.trans (Nat.add_le_add_left ht_le 1)

/-! ### 5. Prime product helpers & small-s / large-s assembly -/

private lemma prod_primeFactors_of_nodup_primes :
    ∀ (L : List ℕ), L.Nodup → (∀ p ∈ L, p.Prime) → L.prod.primeFactors = L.toFinset
  | [], _, _ => by simp
  | p :: ps, hnd, hpr => by
    rw [List.nodup_cons] at hnd
    have hp := hpr p (by simp)
    have hps_pr : ∀ q ∈ ps, q.Prime := fun q hq => hpr q (by simp [hq])
    have ih := prod_primeFactors_of_nodup_primes ps hnd.2 hps_pr
    have hps_pos : ps.prod ≠ 0 := by
      refine ne_of_gt (List.prod_pos fun q hq => (hps_pr q hq).pos)
    rw [List.prod_cons, Nat.primeFactors_mul hp.ne_zero hps_pos, hp.primeFactors, ih]
    ext x
    simp

private lemma list_prod_odd : ∀ (L : List ℕ), (∀ p ∈ L, p % 2 = 1) → L.prod % 2 = 1
  | [], _ => by simp
  | p :: ps, h => by
    have hp : p % 2 = 1 := h p (by simp)
    have hps : ps.prod % 2 = 1 := list_prod_odd ps fun q hq => h q (by simp [hq])
    rw [List.prod_cons, Nat.mul_mod, hp, hps]

private lemma totient_prod_eq_real (L : List ℕ) (hnd : L.Nodup) (hpr : ∀ p ∈ L, p.Prime) :
    (L.prod.totient : ℝ) = (L.prod : ℝ) * ∏ p ∈ L.toFinset, (1 - (1 : ℝ) / (p : ℝ)) := by
  have hmul := Nat.totient_mul_prod_primeFactors L.prod
  rw [prod_primeFactors_of_nodup_primes L hnd hpr] at hmul
  have hreal : (L.prod.totient : ℝ) * ∏ p ∈ L.toFinset, (p : ℝ) =
      (L.prod : ℝ) * ∏ p ∈ L.toFinset, ((p : ℝ) - 1) := by
    have hcast : ((L.prod.totient * ∏ p ∈ L.toFinset, p : ℕ) : ℝ) =
        ((L.prod * ∏ p ∈ L.toFinset, (p - 1) : ℕ) : ℝ) := by
      exact_mod_cast hmul
    have hprod_eq : ∏ p ∈ L.toFinset, ((p - 1 : ℕ) : ℝ) =
        ∏ p ∈ L.toFinset, ((p : ℝ) - 1) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have h1 : 1 ≤ p := (hpr p (List.mem_toFinset.mp hp)).one_le
      rw [Nat.cast_sub h1, Nat.cast_one]
    simpa only [Nat.cast_mul, Nat.cast_prod, hprod_eq] using hcast
  have hprod_pos : (0 : ℝ) < ∏ p ∈ L.toFinset, (p : ℝ) := by
    refine Finset.prod_pos fun p hp => ?_
    exact_mod_cast (hpr p (List.mem_toFinset.mp hp)).pos
  have hdiv : (L.prod.totient : ℝ) =
      (L.prod : ℝ) * (∏ p ∈ L.toFinset, ((p : ℝ) - 1)) / ∏ p ∈ L.toFinset, (p : ℝ) := by
    rw [eq_div_iff hprod_pos.ne']
    exact hreal
  rw [hdiv, mul_div_assoc, ← Finset.prod_div_distrib]
  congr 1
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp_pos : (0 : ℝ) < (p : ℝ) := by
    exact_mod_cast (hpr p (List.mem_toFinset.mp hp)).pos
  rw [sub_div, div_self hp_pos.ne']

private def basePool (has3 has5 : Bool) : List ℕ :=
  ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31].filter
    fun p => (has3 || p != 3) && (has5 || p != 5))

private lemma basePool_count_decide :
    ∀ has3 has5 : Bool, ∀ i ∈ Finset.range 7,
      ((Finset.Ico 3 ((basePool has3 has5).getD i 0)).filter
        (fun p => oddPrime500 p = true ∧ (has3 = true ∨ p ≠ 3) ∧ (has5 = true ∨ p ≠ 5))).card = i := by
  decide +kernel

private lemma basePool_len_decide :
    ∀ has3 has5 : Bool, 7 ≤ (basePool has3 has5).length := by
  decide +kernel

private lemma basePool_pairwise :
    ∀ has3 has5 : Bool, (basePool has3 has5).Pairwise (· < ·) := by
  decide +kernel

private lemma basePool_pos :
    ∀ has3 has5 : Bool, ∀ x ∈ basePool has3 has5, 1 ≤ x := by
  decide +kernel

private lemma list_take_succ_eq (A : List ℕ) (m : ℕ) (hm : m < A.length) :
    A.take (m + 1) = A.take m ++ [A[m]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hm]
  rfl

private lemma list_getD_take_eq (A : List ℕ) (m i : ℕ) (hi : i < m) (hm : m ≤ A.length) :
    (A.take m).getD i 0 = A.getD i 0 := by
  have hi_len : i < A.length := lt_of_lt_of_le hi hm
  have hi_take : i < (A.take m).length := by
    rw [List.length_take, Nat.min_eq_left hm]
    exact hi
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi_take, List.getElem?_eq_getElem hi_len]
  simp

private lemma list_ge_basePool_at (L : List ℕ) (has3 has5 : Bool)
    (hpair : L.Pairwise (· < ·))
    (hprop : ∀ p ∈ L, p.Prime ∧ p % 2 = 1 ∧ (has3 = true ∨ p ≠ 3) ∧ (has5 = true ∨ p ≠ 5))
    (i : ℕ) (hi : i < L.length) (hi7 : i < 7) :
    (basePool has3 has5).getD i 0 ≤ L.getD i 0 := by
  by_contra! hlt
  let K := (basePool has3 has5).getD i 0
  let pref := L.take (i + 1)
  have hlen : pref.length = i + 1 := by simp [pref, hi]
  have hnd : pref.Nodup := (hpair.sublist (List.take_sublist _ _)).imp ne_of_lt
  have hsub : pref.toFinset ⊆ (Finset.Ico 3 K).filter
      (fun p => oddPrime500 p = true ∧ (has3 = true ∨ p ≠ 3) ∧ (has5 = true ∨ p ≠ 5)) := by
    intro p hp
    rw [List.mem_toFinset] at hp
    have hpL : p ∈ L := List.mem_of_mem_take hp
    obtain ⟨hpr, hodd, h3, h5⟩ := hprop p hpL
    have hp3 : 3 ≤ p := by have := hpr.two_le; omega
    obtain ⟨j, hj, hp_eq⟩ := List.getElem_of_mem hp
    have hj' : j ≤ i := by
      have : j < pref.length := hj
      omega
    have hjL : j < L.length := by omega
    have hpeqL : p = L[j] := by rw [← hp_eq]; exact List.getElem_take
    have hleL : L[j] ≤ L[i] := by
      rcases eq_or_lt_of_le hj' with rfl | hjlt
      · exact le_rfl
      · exact (List.pairwise_iff_getElem.mp hpair j i hjL hi hjlt).le
    have hLget : L.getD i 0 = L[i] := by simp [List.getD_eq_getElem?_getD, hi]
    have hlj_ge3 : 3 ≤ L[j] := hpeqL ▸ hp3
    have hlj_ltK : L[j] < K := by omega
    rw [hpeqL]
    simp only [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨hlj_ge3, hlj_ltK⟩, prime_ne2_oddPrime500 (hpeqL ▸ hpr) (by omega),
      hpeqL ▸ h3, hpeqL ▸ h5⟩
  have hcard1 : pref.toFinset.card = i + 1 := by
    rw [List.toFinset_card_of_nodup hnd, hlen]
  have hcard2 := basePool_count_decide has3 has5 i (Finset.mem_range.mpr hi7)
  have hle_card : i + 1 ≤ i := (hcard1.symm.trans_le (Finset.card_le_card hsub)).trans_eq hcard2
  omega

private lemma prod_take_basePool_le (L : List ℕ) (has3 has5 : Bool)
    (hpair : L.Pairwise (· < ·))
    (hprop : ∀ p ∈ L, p.Prime ∧ p % 2 = 1 ∧ (has3 = true ∨ p ≠ 3) ∧ (has5 = true ∨ p ≠ 5))
    (hL6 : L.length ≤ 6) :
    ((basePool has3 has5).take L.length).prod ≤ L.prod := by
  have hlen_bp : L.length ≤ (basePool has3 has5).length :=
    hL6.trans (by have := basePool_len_decide has3 has5; omega)
  have hprod_eq : ∀ (A : List ℕ) (m : ℕ), m ≤ A.length →
      (A.take m).prod = ∏ i ∈ Finset.range m, A.getD i 0 := by
    intro A m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hm' : m ≤ A.length := by omega
      have htake : A.take (m + 1) = A.take m ++ [A[m]] := list_take_succ_eq A m (by omega)
      rw [htake, List.prod_append, List.prod_singleton, ih hm', Finset.prod_range_succ]
      simp [List.getD_eq_getElem?_getD, show m < A.length by omega]
  have hL_eq : L.prod = (L.take L.length).prod := by simp
  rw [hprod_eq _ L.length hlen_bp, hL_eq, hprod_eq L L.length le_rfl]
  have hres : (∏ i ∈ Finset.range L.length, (basePool has3 has5).getD i 0) ≤
      ∏ i ∈ Finset.range L.length, L.getD i 0 := by
    refine Finset.prod_le_prod' fun i hi => ?_
    have hiL : i < L.length := Finset.mem_range.mp hi
    exact list_ge_basePool_at L has3 has5 hpair hprop i hiL (by omega)
  exact hres

private lemma prod_one_sub_basePool_le (L : List ℕ) (has3 has5 : Bool)
    (hpair : L.Pairwise (· < ·))
    (hprop : ∀ p ∈ L, p.Prime ∧ p % 2 = 1 ∧ (has3 = true ∨ p ≠ 3) ∧ (has5 = true ∨ p ≠ 5))
    (hL6 : L.length ≤ 6) :
    ∏ p ∈ ((basePool has3 has5).take L.length).toFinset, (1 - (1 : ℝ) / (p : ℝ)) ≤
      ∏ p ∈ L.toFinset, (1 - (1 : ℝ) / (p : ℝ)) := by
  have hndL : L.Nodup := hpair.imp ne_of_lt
  have hbp_pair : (basePool has3 has5).Pairwise (· < ·) := basePool_pairwise has3 has5
  have hbp_take_pair : ((basePool has3 has5).take L.length).Pairwise (· < ·) :=
    hbp_pair.sublist (List.take_sublist _ _)
  have hnd_bp : ((basePool has3 has5).take L.length).Nodup := hbp_take_pair.imp ne_of_lt
  have hlen_bp : L.length ≤ (basePool has3 has5).length :=
    hL6.trans (by have := basePool_len_decide has3 has5; omega)
  have hprod_fin : ∀ (A : List ℕ), A.Nodup →
      ∏ p ∈ A.toFinset, (1 - (1 : ℝ) / (p : ℝ)) =
        ∏ i ∈ Finset.range A.length, (1 - (1 : ℝ) / ((A.getD i 0 : ℕ) : ℝ)) := by
    intro A hA
    induction A with
    | nil => simp
    | cons x xs ih =>
      rw [List.nodup_cons] at hA
      rw [List.toFinset_cons, Finset.prod_insert (by simp [hA.1]), ih hA.2,
        List.length_cons, Finset.prod_range_succ']
      simp [mul_comm]
  rw [hprod_fin _ hnd_bp, hprod_fin L hndL, List.length_take, Nat.min_eq_left hlen_bp]
  refine Finset.prod_le_prod (fun i hi => ?_) (fun i hi => ?_)
  · have hiL : i < L.length := Finset.mem_range.mp hi
    have hi_bp : i < (basePool has3 has5).length := lt_of_lt_of_le hiL hlen_bp
    have htake_get : ((basePool has3 has5).take L.length).getD i 0 = (basePool has3 has5).getD i 0 :=
      list_getD_take_eq (basePool has3 has5) L.length i hiL hlen_bp
    rw [htake_get]
    have hmem : (basePool has3 has5).getD i 0 ∈ basePool has3 has5 := by
      simp [List.getD_eq_getElem?_getD, hi_bp, List.getElem_mem]
    have hge1 : 1 ≤ (basePool has3 has5).getD i 0 :=
      basePool_pos has3 has5 _ hmem
    have : (1 : ℝ) ≤ (((basePool has3 has5).getD i 0 : ℕ) : ℝ) := by
      exact_mod_cast hge1
    rw [sub_nonneg]
    exact div_le_one_of_le₀ this (by positivity)
  · have hiL : i < L.length := Finset.mem_range.mp hi
    have hi_bp : i < (basePool has3 has5).length := by omega
    have htake_get : ((basePool has3 has5).take L.length).getD i 0 = (basePool has3 has5).getD i 0 :=
      list_getD_take_eq (basePool has3 has5) L.length i hiL hlen_bp
    rw [htake_get]
    have hle := list_ge_basePool_at L has3 has5 hpair hprop i hiL (by omega)
    have hbp_pos : 0 < (basePool has3 has5).getD i 0 := by
      have hmem : (basePool has3 has5).getD i 0 ∈ basePool has3 has5 := by
        simp [List.getD_eq_getElem?_getD, hi_bp, List.getElem_mem]
      exact basePool_pos has3 has5 _ hmem
    have hbp_real_pos : (0 : ℝ) < ((basePool has3 has5).getD i 0 : ℝ) := by exact_mod_cast hbp_pos
    have hle_real : ((basePool has3 has5).getD i 0 : ℝ) ≤ (L.getD i 0 : ℝ) := by exact_mod_cast hle
    gcongr

private lemma ge6_Q1_and_elem_lb (L : List ℕ) (hpair : L.Pairwise (· < ·))
    (hprop : ∀ p ∈ L, 3 ≤ p ∧ p % 2 = 1) (hge6 : 6 ≤ L.length) :
    135135 * 15 ^ (L.length - 6) ≤ L.prod ∧ 2 * L.length + 3 ≤ L.prod := by
  have hget : ∀ i (hi : i < L.length), 2 * i + 3 ≤ L[i] := by
    intro i hi
    have h := odd_sorted_getElem_ge L 3 hpair hprop i hi
    omega
  have hprod_idx : ∀ m ≤ L.length, (∏ i ∈ Finset.range m, (2 * i + 3)) ≤ (L.take m).prod := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have htake : L.take (m + 1) = L.take m ++ [L[m]] := list_take_succ_eq L m (by omega)
      rw [htake, List.prod_append, List.prod_singleton, Finset.prod_range_succ]
      exact Nat.mul_le_mul (ih (by omega)) (hget m (by omega))
  have hfull := hprod_idx L.length le_rfl
  rw [List.take_length] at hfull
  have hprod6 : ∀ k : ℕ, 135135 * 15 ^ k ≤ ∏ i ∈ Finset.range (6 + k), (2 * i + 3) := by
    intro k
    induction k with
    | zero => decide +kernel
    | succ k ih =>
      rw [show 6 + (k + 1) = (6 + k) + 1 by ring, Finset.prod_range_succ, pow_succ, ← mul_assoc]
      refine Nat.mul_le_mul ih ?_
      omega
  have h1 : 135135 * 15 ^ (L.length - 6) ≤ L.prod := by
    have hlen : 6 + (L.length - 6) = L.length := by omega
    have hp := hprod6 (L.length - 6)
    rw [hlen] at hp
    exact hp.trans hfull
  have h2 : 2 * L.length + 3 ≤ L.prod := by
    have hpow : 1 ≤ 15 ^ (L.length - 6) := Nat.one_le_pow _ _ (by norm_num)
    have h2l : 2 * L.length + 3 ≤ 135135 * 15 ^ (L.length - 6) := by
      have aux : ∀ k : ℕ, 2 * (6 + k) + 3 ≤ 135135 * 15 ^ k := by
        intro k
        induction k with
        | zero => omega
        | succ k ih =>
          rw [pow_succ, ← mul_assoc]
          have hpos : 1 ≤ 135135 * 15 ^ k := Nat.mul_pos (by norm_num) (Nat.one_le_pow _ _ (by norm_num))
          omega
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hge6
      rw [hk, show 6 + k - 6 = k by omega]
      exact aux k
    exact h2l.trans h1
  exact ⟨h1, h2⟩

private lemma hdec_surv_small_s (s0 : ℕ) (hs : s0 < 7) (b3 b5 : Bool) (pnm m : ℕ)
    (hp : pnm = max ((basePool b3 b5).getD s0 0) (if s0 = 1 then 89 else if s0 = 2 then 20 else 0))
    (hm : m = max 88 ((basePool b3 b5).take s0).prod.sqrt) :
    let tlm : ℝ := ∑ j ∈ Finset.range (s0 + 1), (1 : ℝ) / (pnm + 2 * j : ℕ)
    let sqm : ℝ := 4065 / 10000 - 2 / 9 * b3.toNat - 2 / 25 * b5.toNat
    0 < pnm ∧ 0 ≤ 1 - tlm - sqm ∧ 884 / 10000 + (215 / 100 : ℝ) / m <
      1 / 2 * (∏ p ∈ ((basePool b3 b5).take s0).toFinset, (1 - (1 : ℝ) / p)) * (1 - tlm - sqm) := by
  have h : ∀ s0 < 7, ∀ b3 b5 : Bool,
      let pnm := max ((basePool b3 b5).getD s0 0) (if s0 = 1 then 89 else if s0 = 2 then 20 else 0)
      let tlm : ℚ := ∑ j ∈ Finset.range (s0 + 1), (1 : ℚ) / (pnm + 2 * j : ℕ)
      let sqm : ℚ := 4065 / 10000 - 2 / 9 * b3.toNat - 2 / 25 * b5.toNat
      0 < pnm ∧ 0 ≤ 1 - tlm - sqm ∧ 884 / 10000 + (215 / 100 : ℚ) /
        (max 88 ((basePool b3 b5).take s0).prod.sqrt : ℕ) <
        1 / 2 * (∏ p ∈ ((basePool b3 b5).take s0).toFinset, (1 - (1 : ℚ) / p)) * (1 - tlm - sqm) := by
    decide +kernel
  obtain ⟨h1, h2, h3⟩ := h s0 hs b3 b5
  rw [← hp, ← hm] at *
  have h2 := (Rat.cast_le (K := ℝ)).2 h2
  have h3 := (Rat.cast_lt (K := ℝ)).2 h3
  push_cast at h2 h3
  refine ⟨h1, ?_, ?_⟩ <;> push_cast <;> assumption

private lemma two_mul_add_three_le_17_pow2 (k : ℕ) :
    2 * (k + 7) + 3 ≤ 17 * 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ, mul_comm 2, ← mul_assoc]
    have hge : 17 ≤ 17 * 2 ^ k := Nat.le_mul_of_pos_right 17 (Nat.one_le_pow _ _ (by norm_num))
    omega

private lemma hp0_err_bound (N Q₁ P₀ N14 : ℕ) (hP₀_ge : 62 ≤ P₀)
    (hP₀_def : P₀ = (N / (2 * Q₁)).sqrt) (hQ₁_pos : 1 ≤ Q₁) (hQ₁_sq : Q₁ ^ 2 ≤ N)
    (hN14_pos : 1 ≤ N14) (hN14_pow : N14 ^ 4 ≤ N) :
    (P₀ : ℝ) * (Q₁.totient : ℝ) + (N : ℝ) / (P₀ : ℝ) ≤
      (215 : ℝ) / 100 * (N : ℝ) / (N14 : ℝ) := by
  have hP0_sq : P₀ ^ 2 ≤ N / (2 * Q₁) := by rw [hP₀_def]; exact Nat.sqrt_le' _
  have hN_div_lt : N / (2 * Q₁) < (P₀ + 1) ^ 2 := by rw [hP₀_def]; exact Nat.lt_succ_sqrt' _
  have hPQ4 : ((P₀ : ℝ) * (Q₁.totient : ℝ)) ^ 4 ≤ ((71 : ℝ) / 100 * (N : ℝ) / (N14 : ℝ)) ^ 4 := by
    have htot_le : (Q₁.totient : ℝ) ≤ (Q₁ : ℝ) := by exact_mod_cast Nat.totient_le Q₁
    have hPQ_le : (P₀ : ℝ) * (Q₁.totient : ℝ) ≤ (P₀ : ℝ) * (Q₁ : ℝ) := by gcongr
    have h1 : ((P₀ : ℝ) * (Q₁.totient : ℝ)) ^ 4 ≤ ((P₀ : ℝ) * (Q₁ : ℝ)) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hPQ_le 4
    have h2 : ((P₀ : ℝ) * (Q₁ : ℝ)) ^ 2 ≤ (N : ℝ) * (Q₁ : ℝ) / 2 := by
      have hP0_real : (P₀ : ℝ) ^ 2 ≤ (N : ℝ) / (2 * (Q₁ : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        have hP0_mul : P₀ ^ 2 * (2 * Q₁) ≤ N :=
          (Nat.mul_le_mul_right (2 * Q₁) hP0_sq).trans (Nat.div_mul_le_self N (2 * Q₁))
        exact_mod_cast hP0_mul
      calc
        ((P₀ : ℝ) * (Q₁ : ℝ)) ^ 2 = (P₀ : ℝ) ^ 2 * (Q₁ : ℝ) ^ 2 := by ring
        _ ≤ ((N : ℝ) / (2 * (Q₁ : ℝ))) * (Q₁ : ℝ) ^ 2 := by gcongr
        _ = (N : ℝ) * (Q₁ : ℝ) / 2 := by
          have : (Q₁ : ℝ) ≠ 0 := by positivity
          field_simp
    have h3 : ((P₀ : ℝ) * (Q₁ : ℝ)) ^ 4 ≤ (N : ℝ) ^ 2 * (Q₁ : ℝ) ^ 2 / 4 := by
      calc
        ((P₀ : ℝ) * (Q₁ : ℝ)) ^ 4 = (((P₀ : ℝ) * (Q₁ : ℝ)) ^ 2) ^ 2 := by ring
        _ ≤ ((N : ℝ) * (Q₁ : ℝ) / 2) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
        _ = (N : ℝ) ^ 2 * (Q₁ : ℝ) ^ 2 / 4 := by ring
    have hQ₁_real : (Q₁ : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast hQ₁_sq
    have hN14_real : (N14 : ℝ) ^ 4 ≤ (N : ℝ) := by exact_mod_cast hN14_pow
    have h4 : (N : ℝ) ^ 2 * (Q₁ : ℝ) ^ 2 / 4 ≤ (N : ℝ) ^ 4 / (4 * (N14 : ℝ) ^ 4) := by
      calc
        (N : ℝ) ^ 2 * (Q₁ : ℝ) ^ 2 / 4 ≤ (N : ℝ) ^ 2 * (N : ℝ) / 4 := by gcongr
        _ = (N : ℝ) ^ 3 / 4 := by ring
        _ = (N : ℝ) ^ 3 * (N14 : ℝ) ^ 4 / (4 * (N14 : ℝ) ^ 4) := by
          have : (N14 : ℝ) ≠ 0 := by positivity
          field_simp
        _ ≤ (N : ℝ) ^ 3 * (N : ℝ) / (4 * (N14 : ℝ) ^ 4) := by gcongr
        _ = (N : ℝ) ^ 4 / (4 * (N14 : ℝ) ^ 4) := by ring
    have h5 : (N : ℝ) ^ 4 / (4 * (N14 : ℝ) ^ 4) ≤ ((71 : ℝ) / 100 * (N : ℝ) / (N14 : ℝ)) ^ 4 := by
      have hN14_pos_r : (0 : ℝ) < (N14 : ℝ) := by exact_mod_cast hN14_pos
      rw [show ((71 : ℝ) / 100 * (N : ℝ) / (N14 : ℝ)) ^ 4 =
          ((71 : ℝ) / 100) ^ 4 * ((N : ℝ) ^ 4 / (N14 : ℝ) ^ 4) by ring]
      rw [show (N : ℝ) ^ 4 / (4 * (N14 : ℝ) ^ 4) =
          (1 / 4 : ℝ) * ((N : ℝ) ^ 4 / (N14 : ℝ) ^ 4) by ring]
      gcongr
      norm_num
    exact h1.trans (h3.trans (h4.trans h5))
  have hNP4 : ((N : ℝ) / (P₀ : ℝ)) ^ 4 ≤ ((144 : ℝ) / 100 * (N : ℝ) / (N14 : ℝ)) ^ 4 := by
    have hP0_1 : (P₀ + 1 : ℕ) * 62 ≤ 63 * P₀ := by omega
    have hN_lt_2Q : N < 2 * Q₁ * (P₀ + 1) ^ 2 := by
      have := Nat.lt_div_mul_add (by omega : 0 < 2 * Q₁) (a := N)
      have hlt1 : N / (2 * Q₁) + 1 ≤ (P₀ + 1) ^ 2 := hN_div_lt
      nlinarith
    have hN_lt_real : (N : ℝ) ≤ 2 * (Q₁ : ℝ) * ((63 : ℝ) / 62 * (P₀ : ℝ)) ^ 2 := by
      have h1 : (N : ℝ) ≤ 2 * (Q₁ : ℝ) * ((P₀ : ℝ) + 1) ^ 2 := by
        exact_mod_cast hN_lt_2Q.le
      have h2 : ((P₀ : ℝ) + 1) ≤ (63 : ℝ) / 62 * (P₀ : ℝ) := by
        have : ((P₀ + 1 : ℕ) : ℝ) * 62 ≤ 63 * (P₀ : ℝ) := by exact_mod_cast hP0_1
        push_cast at this
        linarith
      have h3 : ((P₀ : ℝ) + 1) ^ 2 ≤ ((63 : ℝ) / 62 * (P₀ : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h2 2
      nlinarith [show (0 : ℝ) ≤ 2 * (Q₁ : ℝ) by positivity]
    have hNP_sq : ((N : ℝ) / (P₀ : ℝ)) ^ 2 ≤ 2 * ((63 : ℝ) / 62) ^ 2 * (Q₁ : ℝ) * (N : ℝ) := by
      have hP0_pos : (0 : ℝ) < (P₀ : ℝ) := by exact_mod_cast (by omega : 0 < P₀)
      rw [div_pow, div_le_iff₀ (by positivity)]
      calc
        (N : ℝ) ^ 2 = (N : ℝ) * (N : ℝ) := by ring
        _ ≤ (2 * (Q₁ : ℝ) * ((63 : ℝ) / 62 * (P₀ : ℝ)) ^ 2) * (N : ℝ) := by gcongr
        _ = 2 * ((63 : ℝ) / 62) ^ 2 * (Q₁ : ℝ) * (N : ℝ) * (P₀ : ℝ) ^ 2 := by ring
    have hNP_4 : ((N : ℝ) / (P₀ : ℝ)) ^ 4 ≤
        4 * ((63 : ℝ) / 62) ^ 4 * (Q₁ : ℝ) ^ 2 * (N : ℝ) ^ 2 := by
      calc
        ((N : ℝ) / (P₀ : ℝ)) ^ 4 = (((N : ℝ) / (P₀ : ℝ)) ^ 2) ^ 2 := by ring
        _ ≤ (2 * ((63 : ℝ) / 62) ^ 2 * (Q₁ : ℝ) * (N : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hNP_sq 2
        _ = 4 * ((63 : ℝ) / 62) ^ 4 * (Q₁ : ℝ) ^ 2 * (N : ℝ) ^ 2 := by ring
    have hQ₁_real : (Q₁ : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast hQ₁_sq
    have hN14_real : (N14 : ℝ) ^ 4 ≤ (N : ℝ) := by exact_mod_cast hN14_pow
    have h4 : 4 * ((63 : ℝ) / 62) ^ 4 * (Q₁ : ℝ) ^ 2 * (N : ℝ) ^ 2 ≤
        4 * ((63 : ℝ) / 62) ^ 4 * ((N : ℝ) ^ 4 / (N14 : ℝ) ^ 4) := by
      calc
        4 * ((63 : ℝ) / 62) ^ 4 * (Q₁ : ℝ) ^ 2 * (N : ℝ) ^ 2
            ≤ 4 * ((63 : ℝ) / 62) ^ 4 * (N : ℝ) * (N : ℝ) ^ 2 := by gcongr
        _ = 4 * ((63 : ℝ) / 62) ^ 4 * (N : ℝ) ^ 3 := by ring
        _ = 4 * ((63 : ℝ) / 62) ^ 4 * ((N : ℝ) ^ 3 * (N14 : ℝ) ^ 4 / (N14 : ℝ) ^ 4) := by
          have : (N14 : ℝ) ≠ 0 := by positivity
          field_simp
        _ ≤ 4 * ((63 : ℝ) / 62) ^ 4 * ((N : ℝ) ^ 3 * (N : ℝ) / (N14 : ℝ) ^ 4) := by gcongr
        _ = 4 * ((63 : ℝ) / 62) ^ 4 * ((N : ℝ) ^ 4 / (N14 : ℝ) ^ 4) := by ring
    have h5 : 4 * ((63 : ℝ) / 62) ^ 4 * ((N : ℝ) ^ 4 / (N14 : ℝ) ^ 4) ≤
        ((144 : ℝ) / 100 * (N : ℝ) / (N14 : ℝ)) ^ 4 := by
      rw [show ((144 : ℝ) / 100 * (N : ℝ) / (N14 : ℝ)) ^ 4 =
          ((144 : ℝ) / 100) ^ 4 * ((N : ℝ) ^ 4 / (N14 : ℝ) ^ 4) by ring]
      gcongr
      norm_num
    exact hNP_4.trans (h4.trans h5)
  have hPQ : (P₀ : ℝ) * (Q₁.totient : ℝ) ≤ (71 : ℝ) / 100 * (N : ℝ) / (N14 : ℝ) := by
    by_contra! hlt
    have hpow := pow_lt_pow_left₀ hlt (by positivity) (by omega : 4 ≠ 0)
    linarith
  have hNP : (N : ℝ) / (P₀ : ℝ) ≤ (144 : ℝ) / 100 * (N : ℝ) / (N14 : ℝ) := by
    by_contra! hlt
    have hpow := pow_lt_pow_left₀ hlt (by positivity) (by omega : 4 ≠ 0)
    linarith
  have hadd : (71 : ℝ) / 100 * (N : ℝ) / (N14 : ℝ) + (144 : ℝ) / 100 * (N : ℝ) / (N14 : ℝ) =
      (215 : ℝ) / 100 * (N : ℝ) / (N14 : ℝ) := by ring
  linarith

set_option maxHeartbeats 600000 in
private lemma sieve_large_s_core
    (k N : ℕ) (hk_sq : 30 * k ^ 2 ≤ N) (ps₁ ps₂ : List ℕ)
    (hps₁_strict : ps₁.Pairwise (· < ·)) (hps₂_strict : ps₂.Pairwise (· < ·)) (has3 : Bool)
    (h₁c : ∀ p ∈ ps₁, (if has3 then 3 else 5) ≤ p ∧ p % 2 = 1)
    (h₂c : ∀ q ∈ ps₂, (if has3 then 3 else 5) + 2 * ps₁.length ≤ q ∧ q % 2 = 1)
    (hQ₁_sq : ps₁.prod ^ 2 ≤ N) (hs7 : 7 ≤ ps₁.length) (hr_le : ps₂.length ≤ ps₁.length + 1)
    (tail sq phiProd : ℝ)
    (htail_def : tail = ∑ q ∈ ps₂.toFinset, (1 : ℝ) / (q : ℝ))
    (hphi_def : phiProd = ∏ p ∈ ps₁.toFinset, (1 - (1 : ℝ) / (p : ℝ)))
    (hsq_le : sq + 2 / 9 * has3.toNat ≤ 4065 / 10000)
    (hcombine : ∀ (N14 a T₁ T₂ : ℕ),
      1 ≤ N14 → N14 ^ 4 ≤ N →
      2 ≤ a → a ^ 2 ≤ N / 3 →
      1 ≤ T₁ → 1 ≤ T₂ → T₁ ^ 3 ≤ N → T₂ ^ 3 ≤ 2 * N →
      0 ≤ 1 - tail - sq →
      (k : ℝ) < (N : ℝ) / 2 * phiProd * (1 - tail - sq) -
        ((ps₂.length + 2 : ℝ) * (N.sqrt : ℝ) + (215 : ℝ) / 100 * (N : ℝ) / (N14 : ℝ) +
          (N.sqrt : ℝ) +
          (N : ℝ) * ((13863 : ℝ) / 10000 / (3 * Real.log (a : ℝ)) + 1 / (3 * (a : ℝ))) +
          (8 + (9 / (2 * (T₁ : ℝ)) + 15 / (2 * (T₂ : ℝ))) * (N : ℝ))) → False) : False := by
  let s := ps₁.length
  let r := ps₂.length
  let c := if has3 then 3 else 5
  have hc3 : 3 ≤ c := by dsimp only [c]; split_ifs <;> norm_num
  have hge6 := ge6_Q1_and_elem_lb ps₁ hps₁_strict
    (fun p hp => ⟨hc3.trans (h₁c p hp).1, (h₁c p hp).2⟩) (by omega)
  have e : ∀ b j m : ℕ, (b ^ m) ^ j = (b ^ j) ^ m := fun b j m => by
    rw [← pow_mul, mul_comm, pow_mul]
  have hN_lb15 : 18261468225 * 225 ^ (s - 6) ≤ N := by
    have := (Nat.pow_le_pow_left hge6.1 2).trans hQ₁_sq
    rw [mul_pow, e] at this
    norm_num at this
    exact this
  let a := 78020 * 15 ^ (s - 6)
  let T := 2600 * 6 ^ (s - 6)
  let N14 := 367 * 3 ^ (s - 6)
  have ha2 : 2 ≤ a := le_trans (by norm_num) (Nat.mul_le_mul_left 78020 (Nat.one_le_pow _ 15 (by norm_num)))
  have hT_pos : 1 ≤ T := le_trans (by norm_num) (Nat.mul_le_mul_left 2600 (Nat.one_le_pow _ 6 (by norm_num)))
  have hN14_pos : 1 ≤ N14 := le_trans (by norm_num) (Nat.mul_le_mul_left 367 (Nat.one_le_pow _ 3 (by norm_num)))
  have hasq : a ^ 2 ≤ N / 3 := (Nat.le_div_iff_mul_le (by norm_num)).2 (by
    simp only [a, mul_pow, e]; norm_num; omega)
  have hTc1 : T ^ 3 ≤ N := by
    have := Nat.pow_le_pow_left (show 216 ≤ 225 by norm_num) (s - 6)
    simp only [T, mul_pow, e]; norm_num; omega
  have hN14_4 : N14 ^ 4 ≤ N := by
    have := Nat.pow_le_pow_left (show 81 ≤ 225 by norm_num) (s - 6)
    simp only [N14, mul_pow, e]; norm_num; omega
  have hc0 : (0 : ℝ) ≤ 1 / ((c + 2 * s : ℕ) : ℝ) := by positivity
  have htail_le : tail ≤ 1 / ((c + 2 * s : ℕ) : ℝ) + Real.log 2 / 2 := by
    rw [htail_def]
    exact (sum_inv_le ps₂ (c + 2 * s) (by omega) hps₂_strict h₂c).trans
      (tail_harmonic_log_le _ _ (by omega) (by omega))
  have hphi_sq_lb : ((c : ℝ) - 2) / (2 * s + c - 2) ≤ phiProd ^ 2 := by
    rw [hphi_def]
    refine (prod_one_sub_inv_le_sq c hc3 s).trans (pow_le_pow_left₀ (Finset.prod_nonneg fun i _ =>
      sub_nonneg.2 (div_le_one_of_le₀ ?_ (by positivity))) (prod_le_prod_inv ps₁ c (by omega) hps₁_strict h₁c) 2)
    norm_cast; omega
  let sc : ℝ := √((2 * s + 3 : ℕ) : ℝ)
  have hsc_pos : 0 < sc := Real.sqrt_pos.mpr (by positivity)
  have hsc_sq : sc ^ 2 = ((2 * s + 3 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
  have hlog2 : Real.log 2 / 2 ≤ 3466 / 10000 := by linarith only [Real.log_two_lt_d9]
  have hs17 : (17 : ℝ) ≤ 2 * s + 3 := by norm_cast; omega
  have hsurv_sc : (167 : ℝ) / 1000 ≤ (1 / 2 : ℝ) * (phiProd * sc) * (1 - tail - sq) ∧ 0 ≤ 1 - tail - sq := by
    have hphi_nn : 0 ≤ phiProd := hphi_def ▸ Finset.prod_nonneg fun p hp =>
      sub_nonneg.2 (div_le_one_of_le₀ (by have := (h₁c p (List.mem_toFinset.1 hp)).1; norm_cast; omega) (by positivity))
    have hc3' : (3 : ℝ) ≤ c := by exact_mod_cast hc3
    have hD : (0 : ℝ) < 2 * s + c - 2 := by linarith
    have hsq2 : ((c : ℝ) - 2) * (2 * s + 3) ≤ (phiProd * sc) ^ 2 * (2 * s + c - 2) := by
      have := (div_le_iff₀ hD).1 hphi_sq_lb
      rw [mul_pow, hsc_sq]; push_cast
      linarith [mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ 2 * s + 3)]
    have hY0 : 0 ≤ phiProd * sc := mul_nonneg hphi_nn hsc_pos.le
    by_cases h3 : has3 = true
    · have hc : c = 3 := by simp [c, h3]
      simp only [hc, h3, Bool.toNat_true, Nat.cast_ofNat, Nat.cast_one] at htail_le hsq2 hsq_le
      have h17 : 1 / ((3 + 2 * s : ℕ) : ℝ) ≤ 1 / 17 :=
        one_div_le_one_div_of_le (by norm_num) (by push_cast; linarith)
      have hX : (409 : ℝ) / 1000 ≤ 1 - tail - sq := by linarith
      have hY : (93 : ℝ) / 100 ≤ phiProd * sc := le_of_pow_le_pow_left₀ two_ne_zero hY0 (by nlinarith only [hsq2, hs17])
      exact ⟨by nlinarith only [hY, hX], by linarith⟩
    · have hc : c = 5 := by simp [c, h3]
      simp only [hc, h3, Bool.toNat_false, Nat.cast_ofNat,
        Nat.cast_zero] at htail_le hsq2 hsq_le
      have h19 : 1 / ((5 + 2 * s : ℕ) : ℝ) ≤ 1 / 19 :=
        one_div_le_one_div_of_le (by norm_num) (by push_cast; linarith)
      have hX : (194 : ℝ) / 1000 ≤ 1 - tail - sq := by linarith
      have hY : (173 : ℝ) / 100 ≤ phiProd * sc := le_of_pow_le_pow_left₀ two_ne_zero hY0 (by nlinarith only [hsq2, hs17])
      exact ⟨by nlinarith only [hY, hX], by linarith⟩
  obtain ⟨w, hw_def⟩ : ∃ w : ℝ, w = 2 ^ (s - 7) := ⟨_, rfl⟩
  have hw : 1 ≤ w := hw_def ▸ one_le_pow₀ (by norm_num)
  have hp27 : ∀ b : ℝ, 2 ≤ b → b * w ≤ b ^ (s - 6) := fun b hb => by
    rw [show s - 6 = s - 7 + 1 by omega, pow_succ', hw_def]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_two hb _) (by linarith)
  have hA : 78020 * (15 * w) ≤ (a : ℝ) := by
    simp only [a]; push_cast; gcongr; exact hp27 15 (by norm_num)
  have hTw : 2600 * (6 * w) ≤ (T : ℝ) := by
    simp only [T]; push_cast; gcongr; exact hp27 6 (by norm_num)
  have hN14w : 367 * (3 * w) ≤ (N14 : ℝ) := by
    simp only [N14]; push_cast; gcongr; exact hp27 3 (by norm_num)
  have hNw : 18261468225 * (225 * w) ≤ (N : ℝ) := by
    have : (18261468225 : ℝ) * 225 ^ (s - 6) ≤ N := by exact_mod_cast hN_lb15
    linarith [hp27 225 (by norm_num)]
  have hN_pos_r : (0 : ℝ) < (N : ℝ) := by linarith
  have h17w : ((2 * s + 3 : ℕ) : ℝ) ≤ 17 * w := by
    have := two_mul_add_three_le_17_pow2 (s - 7)
    rw [show s - 7 + 7 = s by omega] at this
    rw [hw_def]; exact_mod_cast this
  have hscw : sc ≤ 413 / 100 * w :=
    le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (by rw [hsc_sq]; nlinarith only [h17w, hw])
  have hlog_a : (56 : ℝ) / 5 + (27 : ℝ) / 10 * ((s - 6 : ℕ) : ℝ) ≤ Real.log (a : ℝ) := by
    have ha_r : (a : ℝ) = (78020 : ℝ) * (15 : ℝ) ^ (s - 6) := by simp only [a]; push_cast; ring
    rw [ha_r, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have h1 := lt_log_of 56 5 78020 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h2 := lt_log_of 27 10 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    push_cast at h1 h2
    linarith [mul_le_mul_of_nonneg_left h2.le (Nat.cast_nonneg (α := ℝ) (s - 6))]
  have hpi_sc : (N : ℝ) * ((13863 : ℝ) / 10000 / (3 * Real.log (a : ℝ)) + 1 / (3 * (a : ℝ))) * sc ≤
      140 / 1000 * N := by
    have hL : (0 : ℝ) < (56 : ℝ) / 5 + (27 : ℝ) / 10 * ((s - 6 : ℕ) : ℝ) := by positivity
    have hsc_div : sc / Real.log (a : ℝ) ≤ 413 / 100 / (139 / 10) := by
      refine (div_le_div_of_nonneg_left hsc_pos.le hL hlog_a).trans ?_
      rw [div_le_div_iff₀ hL (by norm_num)]
      refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
      rw [mul_pow, mul_pow, hsc_sq, Nat.cast_sub (by omega : 6 ≤ s)]
      have hs7r : (7 : ℝ) ≤ s := by exact_mod_cast hs7
      push_cast
      nlinarith only [hs7r]
    have hlog_pos : 0 < Real.log (a : ℝ) := hL.trans_le hlog_a
    have ha3 : sc / (3 * (a : ℝ)) ≤ 1 / 1000 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have : ((13863 : ℝ) / 10000 / (3 * Real.log (a : ℝ)) + 1 / (3 * (a : ℝ))) * sc =
        (13863 : ℝ) / 10000 / 3 * (sc / Real.log (a : ℝ)) + sc / (3 * (a : ℝ)) := by
      field_simp
    rw [mul_assoc, this]
    linarith [mul_le_mul_of_nonneg_left hsc_div hN_pos_r.le, mul_le_mul_of_nonneg_left ha3 hN_pos_r.le]
  have hj_sc : (8 + (9 / (2 * (T : ℝ)) + 15 / (2 * (T : ℝ))) * (N : ℝ)) * sc ≤ 4 / 1000 * N := by
    have hT0 : (0 : ℝ) < T := by linarith
    have h2 : 12 * sc / T ≤ 39 / 10000 := by rw [div_le_iff₀ hT0]; linarith
    have : (8 + (9 / (2 * (T : ℝ)) + 15 / (2 * (T : ℝ))) * (N : ℝ)) * sc = 8 * sc + 12 * sc / T * N := by
      field_simp; ring
    rw [this]
    linarith [mul_le_mul_of_nonneg_right h2 hN_pos_r.le]
  have hp0_sc : (215 : ℝ) / 100 * (N : ℝ) / (N14 : ℝ) * sc ≤ 9 / 1000 * N := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    linarith [mul_le_mul_of_nonneg_left hscw hN_pos_r.le, mul_le_mul_of_nonneg_left hN14w hN_pos_r.le,
      mul_nonneg hN_pos_r.le (by linarith : (0 : ℝ) ≤ w)]
  have hsqrt_sc : ((ps₂.length : ℝ) + 3) * (N.sqrt : ℝ) * sc ≤ 1 / 1000 * N := by
    have hnsq_4 : (N.sqrt : ℝ) * (N14 : ℝ) ^ 2 ≤ (N : ℝ) := by
      have : N.sqrt * N14 ^ 2 ≤ N := (Nat.pow_le_pow_iff_left two_ne_zero).1 (by
        calc (N.sqrt * N14 ^ 2) ^ 2 = N.sqrt ^ 2 * N14 ^ 4 := by ring
          _ ≤ N * N := Nat.mul_le_mul (Nat.sqrt_le' N) hN14_4
          _ = N ^ 2 := by ring)
      exact_mod_cast this
    have hr : (ps₂.length : ℝ) ≤ s + 1 := by exact_mod_cast hr_le
    have h1 : ((ps₂.length : ℝ) + 3) * sc ≤ 11 * w * (413 / 100 * w) :=
      mul_le_mul (by push_cast at h17w; linarith) hscw hsc_pos.le (by positivity)
    have h2 : (1101 * w) ^ 2 ≤ (N14 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hsN : (0 : ℝ) ≤ N.sqrt := by positivity
    linarith [mul_le_mul_of_nonneg_right h1 hsN, mul_le_mul_of_nonneg_left h2 hsN,
      mul_nonneg (sq_nonneg w) hsN]
  have hk_sc : (k : ℝ) * sc ≤ 1 / 1000 * N := by
    refine le_of_pow_le_pow_left₀ four_ne_zero (by positivity) ?_
    have hk2 : (k : ℝ) ^ 2 ≤ N / 30 := by
      rw [le_div_iff₀ (by norm_num)]; exact_mod_cast (by linarith : k ^ 2 * 30 ≤ N)
    have hsc4 : sc ^ 4 ≤ N := by
      rw [show sc ^ 4 = (sc ^ 2) ^ 2 by ring, hsc_sq]
      exact_mod_cast (Nat.pow_le_pow_left hge6.2 2).trans hQ₁_sq
    have hNbig : (18261468225 : ℝ) ≤ N := by linarith
    calc ((k : ℝ) * sc) ^ 4 = ((k : ℝ) ^ 2) ^ 2 * sc ^ 4 := by ring
      _ ≤ ((N : ℝ) / 30) ^ 2 * N := by gcongr
      _ ≤ (1 / 1000 * (N : ℝ)) ^ 4 := by
        have := mul_le_mul_of_nonneg_left hNbig (pow_pos hN_pos_r 3).le
        ring_nf; ring_nf at this; linarith [pow_pos hN_pos_r 3]
  apply hcombine N14 a T T hN14_pos hN14_4 ha2 hasq hT_pos hT_pos hTc1 (by omega) hsurv_sc.2
  refine lt_of_mul_lt_mul_right ?_ hsc_pos.le
  linarith [mul_le_mul_of_nonneg_left hsurv_sc.1 hN_pos_r.le]

private lemma append_ge : ∀ (L₁ L₂ : List ℕ) (c : ℕ), (L₁ ++ L₂).Pairwise (· < ·) →
    (∀ q ∈ L₁ ++ L₂, c ≤ q ∧ q % 2 = 1) → ∀ q ∈ L₂, c + 2 * L₁.length ≤ q
  | [], _, _, _, h => fun q hq => by simpa using (h q (by simpa using hq)).1
  | x :: xs, L₂, c, hp, h => fun q hq => by
    rw [List.cons_append, List.pairwise_cons] at hp
    have := append_ge xs L₂ (c + 2) hp.2 (fun p hp' => by
      have := hp.1 p hp'; have := h p (by simp [hp']); have := h x (by simp); omega) q hq
    simp only [List.length_cons]; omega

set_option maxHeartbeats 1000000 in
private lemma sieve_contradiction (k n : ℕ) (hn_pos : 0 < n)
    (hrep : OMA.S_oeis_a085264.representations n ≤ k)
    (hgt : (2 * (100 * (k + 300000) + 15 * k ^ 2) + 2) ^ 2 < n) : False := by
  let N := n.sqrt
  have hNsq : N ^ 2 ≤ n := Nat.sqrt_le' n
  have hn_lt : n < (N + 1) ^ 2 := Nat.lt_succ_sqrt' n
  have hN_lb : 2 * (100 * (k + 300000) + 15 * k ^ 2) + 2 ≤ N :=
    Nat.le_sqrt'.mpr hgt.le
  have hN_6e7 : 60000002 ≤ N := by nlinarith only [hN_lb]
  have hk_lin : 200 * k < N := by nlinarith only [hN_lb]
  have hk_sq : 30 * k ^ 2 ≤ N := by nlinarith only [hN_lb]
  have hNsqrt_lb : 7745 ≤ N.sqrt := Nat.le_sqrt'.mpr (by nlinarith only [hN_6e7])
  have hleN : ∀ x, x ^ 2 ≤ n → x ≤ N := fun x h => Nat.le_sqrt'.2 h
  have hjn : ∀ j < N, j ^ 2 < n := fun j h => lt_of_lt_of_le (Nat.pow_lt_pow_left h two_ne_zero) hNsq
  -- Prime square divisors of n (odd)
  let PsqFin := n.primeFactors.filter (fun p => p ≠ 2 ∧ p ^ 2 ∣ n)
  let ps_all := PsqFin.sort (· ≤ ·)
  have hps_strict : ps_all.Pairwise (· < ·) := (Finset.sortedLT_sort PsqFin).pairwise
  have hmem_all : ∀ p, p.Prime → p ≠ 2 → p ^ 2 ∣ n → p ∈ ps_all := fun p hp hp2 hd => by
    simp only [ps_all, PsqFin, Finset.mem_sort, Finset.mem_filter, Nat.mem_primeFactors]
    exact ⟨⟨hp, dvd_trans (dvd_pow_self p two_ne_zero) hd, hn_pos.ne'⟩, hp2, hd⟩
  have hps_prop : ∀ p ∈ ps_all, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ∧ 3 ≤ p ∧ p % 2 = 1 ∧ p ≤ N := by
    intro p hp
    simp only [ps_all, PsqFin, Finset.mem_sort, Finset.mem_filter, Nat.mem_primeFactors] at hp
    obtain ⟨⟨hpr, -⟩, hp2, hdvd⟩ := hp
    have := hpr.eq_two_or_odd; have := hpr.two_le
    exact ⟨hpr, hp2, hdvd, by omega, by omega, hleN p (Nat.le_of_dvd hn_pos hdvd)⟩
  -- Split ps_all into ps₁ (prod ≤ N.sqrt) and ps₂
  obtain ⟨ps₁, ps₂, happ, hsplit, hhead⟩ : ∃ ps₁ ps₂ : List ℕ, ps₁ ++ ps₂ = ps_all ∧
      1 * ps₁.prod ≤ N.sqrt ∧ ∀ q ts, ps₂ = q :: ts → N.sqrt < 1 * ps₁.prod * q :=
    ⟨_, _, takePrefixProd_spec ps_all 1 N.sqrt (fun p hp => (hps_prop p hp).1.one_le) le_rfl (by omega)⟩
  let Q₁ := ps₁.prod
  let Q₂ := ps₂.prod
  have hQ₁_le_sqrt : Q₁ ≤ N.sqrt := by simpa using hsplit
  have hQ₁_sq : Q₁ ^ 2 ≤ N := Nat.le_sqrt'.mp hQ₁_le_sqrt
  have h₁ : ∀ p ∈ ps₁, p ∈ ps_all := fun p hp => happ ▸ List.mem_append_left _ hp
  have h₂ : ∀ p ∈ ps₂, p ∈ ps_all := fun p hp => happ ▸ List.mem_append_right _ hp
  have hQ₁_pos : 1 ≤ Q₁ := List.prod_pos fun p hp => (hps_prop p (h₁ p hp)).1.pos
  have hQ₁_odd : Q₁ % 2 = 1 := list_prod_odd ps₁ fun p hp => (hps_prop p (h₁ p hp)).2.2.2.2.1
  have hpa : (ps₁ ++ ps₂).Pairwise (· < ·) := by rw [happ]; exact hps_strict
  have hpw := List.pairwise_append.1 hpa
  have hps₂_nodup : ps₂.Nodup := hpw.2.1.imp ne_of_lt
  have hQ_all_dvd : (Q₁ * Q₂) ^ 2 ∣ n := by
    rw [← List.prod_append, happ]
    exact list_prod_sq_dvd_of_nodup_primes n ps_all (hps_strict.imp ne_of_lt) fun p hp =>
      ⟨(hps_prop p hp).1, (hps_prop p hp).2.2.1⟩
  have hQ_all_le : Q₁ * Q₂ ≤ N := hleN _ (Nat.le_of_dvd hn_pos hQ_all_dvd)
  have hq₀ : ∀ q₀ qs, ps₂ = q₀ :: qs → (∀ p ∈ ps₁, p < q₀) ∧ (∀ q ∈ ps₂, q₀ ≤ q) ∧
      N < (Q₁ * q₀) ^ 2 ∧ Q₁ ≤ q₀ ^ ps₁.length ∧ 1 < q₀ := by
    intro q₀ qs h
    have h1 : ∀ p ∈ ps₁, p < q₀ := fun p hp => hpw.2.2 p hp q₀ (by simp [h])
    refine ⟨h1, fun q hq => ?_, Nat.sqrt_lt'.1 (by simpa using hhead q₀ qs h),
      List.prod_le_pow_card _ _ fun p hp => (h1 p hp).le, (hps_prop q₀ (h₂ q₀ (by simp [h]))).1.one_lt⟩
    have := hpw.2.1
    rw [h, List.pairwise_cons] at this
    rw [h, List.mem_cons] at hq
    rcases hq with rfl | hq
    · rfl
    · exact (this.1 q hq).le
  have hr_le : ps₂.length ≤ ps₁.length + 1 := by
    by_cases h0 : ps₂ = []
    · simp [h0]
    obtain ⟨q₀, qs, h⟩ := List.exists_cons_of_ne_nil h0
    obtain ⟨-, h2, h3, h4, h5⟩ := hq₀ q₀ qs h
    have h6 : Q₁ * q₀ ^ ps₂.length ≤ Q₁ * Q₂ := Nat.mul_le_mul_left Q₁ (List.pow_card_le_prod ps₂ q₀ h2)
    have h7 : q₀ ^ ps₂.length < Q₁ * q₀ ^ 2 := Nat.lt_of_mul_lt_mul_left (a := Q₁) (by nlinarith only [h6, hQ_all_le, h3])
    have := (Nat.pow_lt_pow_iff_right h5).1 (h7.trans_le (by rw [pow_add]; exact Nat.mul_le_mul_right _ h4) :
      q₀ ^ ps₂.length < q₀ ^ (ps₁.length + 2))
    omega
  -- Sieve set S and Good subset
  let S := (Finset.Ico 1 N).filter (fun j => j % 2 ≠ n % 2 ∧ Nat.Coprime j Q₁)
  let Good := S.filter (fun j => Squarefree (n - j ^ 2))
  have hGood_le_k : Good.card ≤ k := by
    refine le_trans (Finset.card_le_card fun j hj => ?_) hrep
    simp only [Good, S, Finset.mem_filter, Finset.mem_Ico,
      Finset.mem_range] at hj ⊢
    exact ⟨by omega, hj.1.1.1, hjn j hj.1.1.2, hj.2⟩
  -- Five bad Finsets covering S \ Good
  let P₀ := (N / (2 * Q₁)).sqrt
  have hP₀_ge : 62 ≤ P₀ :=
    Nat.le_sqrt'.mpr ((Nat.le_div_iff_mul_le (by omega)).2 (by nlinarith only [hQ₁_sq, hN_6e7, sq_nonneg ((Q₁ : ℤ) - 7688)]))
  let P_small := (Finset.Ioc 2 P₀).filter (fun p => p.Prime ∧ ¬ p ^ 2 ∣ n)
  let P_med := (Finset.Ioc P₀ N.sqrt).filter (fun p => p.Prime ∧ ¬ p ^ 2 ∣ n)
  let P_hi := (Finset.Ioc N.sqrt (N / 3)).filter (fun p => p.Prime ∧ ¬ p ^ 2 ∣ n)
  let B₁ := ps₂.toFinset.biUnion fun q => S.filter (fun j => q ∣ j)
  let B₂ := P_small.biUnion fun p => S.filter (fun j => p ^ 2 ∣ n - j ^ 2)
  let B₃ := P_med.biUnion fun p => S.filter (fun j => p ^ 2 ∣ n - j ^ 2)
  let B₄ := P_hi.biUnion fun p => S.filter (fun j => p ^ 2 ∣ n - j ^ 2)
  let B₅ := (Finset.Icc 1 8).biUnion fun m =>
      (Finset.Ico 1 N).filter (fun j => j % 2 ≠ n % 2 ∧ hasOddPrimeRep N n m j = true)
  have hcover : S \ Good ⊆ B₁ ∪ (B₂ ∪ (B₃ ∪ (B₄ ∪ B₅))) := by
    intro j hj
    obtain ⟨hjS, hjG⟩ := Finset.mem_sdiff.1 hj
    have hj' := Finset.mem_filter.1 hjS
    have hj_sq := hjn j (Finset.mem_Ico.1 hj'.1).2
    obtain ⟨p, hp, hdvd⟩ : ∃ p, p.Prime ∧ p ^ 2 ∣ n - j ^ 2 := by
      have := mt Nat.squarefree_iff_prime_squarefree.2 fun h => hjG (Finset.mem_filter.2 ⟨hjS, h⟩)
      push Not at this
      obtain ⟨p, hp, h⟩ := this
      exact ⟨p, hp, by rwa [pow_two]⟩
    have hj2 : j ^ 2 % 2 = j % 2 := by
      rw [pow_two, Nat.mul_mod]; rcases Nat.mod_two_eq_zero_or_one j with h | h <;> simp [h]
    have hp2 : p ≠ 2 := by
      rintro rfl
      have : 2 ∣ n - j ^ 2 := dvd_trans (by norm_num) hdvd
      have := hj'.2.1
      omega
    simp only [B₁, B₂, B₃, B₄, B₅, P_small, P_med, P_hi, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc, Finset.mem_Ico, List.mem_toFinset]
    by_cases hpdvdn : p ^ 2 ∣ n
    · have hpj : p ∣ j := hp.dvd_of_dvd_pow (dvd_trans (dvd_pow_self p two_ne_zero)
        (Nat.sub_sub_self hj_sq.le ▸ Nat.dvd_sub hpdvdn hdvd))
      have := hmem_all p hp hp2 hpdvdn
      rw [← happ, List.mem_append] at this
      refine Or.inl ⟨p, this.resolve_left fun hp1 => hp.one_lt.ne' ?_, hjS, hpj⟩
      exact (Nat.Coprime.coprime_dvd_left hpj hj'.2.2).eq_one_of_dvd (List.dvd_prod hp1)
    right
    have := hp.two_le
    rcases le_or_gt p P₀ with h1 | h1
    · exact Or.inl ⟨p, ⟨⟨by omega, h1⟩, hp, hpdvdn⟩, hjS, hdvd⟩
    right
    rcases le_or_gt p N.sqrt with h2 | h2
    · exact Or.inl ⟨p, ⟨⟨h1, h2⟩, hp, hpdvdn⟩, hjS, hdvd⟩
    right
    rcases le_or_gt p (N / 3) with h3 | h3
    · exact Or.inl ⟨p, ⟨⟨h2, h3⟩, hp, hpdvdn⟩, hjS, hdvd⟩
    right
    have hpN : p ≤ N := hleN p ((Nat.le_of_dvd (Nat.sub_pos_of_lt hj_sq) hdvd).trans (Nat.sub_le _ _))
    obtain ⟨m, hm⟩ := hdvd
    have h9 := Nat.pow_le_pow_left (show N + 1 ≤ 3 * p by omega) 2
    have hm0 : m ≠ 0 := by rintro rfl; rw [mul_zero] at hm; omega
    have : m < 9 := Nat.lt_of_mul_lt_mul_right (a := p ^ 2) (by nlinarith only [hm, h9, hn_lt, Nat.sub_le n (j ^ 2)])
    exact ⟨m, ⟨by omega, by omega⟩, Finset.mem_Ico.1 hj'.1, hj'.2.1, (hasOddPrimeRep_iff N n m j).2
      ⟨p, Finset.mem_range.2 (by omega), hp, hp2, by rw [mul_comm, ← hm]; omega⟩⟩
  have hS_sub_Good : S.card ≤ Good.card + B₁.card + B₂.card + B₃.card + B₄.card + B₅.card := by
    have u1 := Finset.card_union_le B₁ (B₂ ∪ (B₃ ∪ (B₄ ∪ B₅)))
    have u2 := Finset.card_union_le B₂ (B₃ ∪ (B₄ ∪ B₅))
    have u3 := Finset.card_union_le B₃ (B₄ ∪ B₅)
    have u4 := Finset.card_union_le B₄ B₅
    have := Finset.card_le_card hcover
    have := Finset.card_le_card_sdiff_add_card (s := S) (t := Good)
    omega
  -- Upper bounds on B₁..B₅ in ℝ
  have hS_lb := card_S_ge N n Q₁ (by omega) hQ₁_pos hQ₁_odd
  let L := (N - 1) / (2 * Q₁)
  have hbu : ∀ (P : Finset ℕ) (F : ℕ → Finset ℕ) (f : ℕ → ℝ) (a b : ℝ),
      (∀ p ∈ P, ((F p).card : ℝ) ≤ a * f p + b) →
      ((P.biUnion F).card : ℝ) ≤ a * ∑ p ∈ P, f p + P.card * b := fun P F f a b h => by
    refine (Nat.cast_le.2 Finset.card_biUnion_le).trans ?_
    push_cast
    refine (Finset.sum_le_sum h).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  have hcop : ∀ q, q.Prime → q % 2 = 1 → (∀ p ∈ ps₁, p ≠ q) → Nat.Coprime q (2 * Q₁) :=
    fun q hq hqo hne => Nat.Coprime.mul_right (Nat.coprime_two_right.2 (Nat.odd_iff.2 hqo))
      (Nat.coprime_list_prod_right_iff.2 fun p hp =>
        (Nat.coprime_primes hq (hps_prop p (h₁ p hp)).1).2 (hne p hp).symm)
  have hmodS : ∀ M, 1 ≤ M → Nat.Coprime M (2 * Q₁) → ∀ r,
      ((S.filter (fun j => j % M = r % M)).card : ℝ) ≤ (Q₁.totient : ℝ) * L / M + Q₁.totient := by
    intro M hM hc r
    have := card_S_filter_modEq_le N n Q₁ M r hQ₁_pos hQ₁_odd hM hc
    rw [← Nat.div_div_eq_div_mul] at this
    have h := Nat.cast_div_le (α := ℝ) (m := L) (n := M)
    calc _ ≤ (Q₁.totient : ℝ) * ((L / M : ℕ) + 1) := by exact_mod_cast this
      _ ≤ _ := by rw [mul_div_assoc]; linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) Q₁.totient)]
  have hres : ∀ p, p.Prime → p ≠ 2 → ¬ p ^ 2 ∣ n → ∀ c : ℝ,
      (∀ r, ((S.filter (fun j => j % p ^ 2 = r % p ^ 2)).card : ℝ) ≤ c) →
      ((S.filter (fun j => p ^ 2 ∣ n - j ^ 2)).card : ℝ) ≤ 2 * c := by
    intro p hp hp2 hnd c hc
    let Rp := (Finset.range (p ^ 2)).filter (fun r => r ^ 2 % p ^ 2 = n % p ^ 2)
    calc _ ≤ ((Rp.biUnion fun r => S.filter (fun j => j % p ^ 2 = r % p ^ 2)).card : ℝ) := by
          refine Nat.cast_le.2 (Finset.card_le_card fun j hj => ?_)
          rw [Finset.mem_filter] at hj
          obtain ⟨t, ht⟩ := hj.2
          have := hjn j (Finset.mem_Ico.1 (Finset.mem_filter.1 hj.1).1).2
          simp only [Finset.mem_biUnion, Rp, Finset.mem_filter, Finset.mem_range]
          refine ⟨j % p ^ 2, ⟨Nat.mod_lt _ (pow_pos hp.pos 2), ?_⟩, hj.1, by rw [Nat.mod_mod]⟩
          rw [← Nat.pow_mod, show n = j ^ 2 + p ^ 2 * t by omega, Nat.add_mul_mod_self_left]
      _ ≤ Rp.card * c := by
          have := hbu Rp _ (fun _ => 0) 0 c fun r _ => by simpa using hc r
          simpa using this
      _ ≤ 2 * c := by
          have hc0 : 0 ≤ c := le_trans (Nat.cast_nonneg _) (hc 0)
          gcongr
          exact_mod_cast card_mod_sq_roots_le_two n p hp hp2 hnd
  have hcard_odd : ∀ a b, 2 ≤ a → 2 * ((Finset.Ioc a b).filter (fun p => p.Prime ∧ ¬ p ^ 2 ∣ n)).card ≤ b := by
    intro a b ha
    have := (Finset.card_le_card (s := (Finset.Ioc a b).filter (fun p => p.Prime ∧ ¬ p ^ 2 ∣ n))
      (t := (Finset.Icc 1 (b / 2)).image (2 * · + 1)) fun p hp => by
      simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
      have := hp.2.1.eq_two_or_odd
      simp only [Finset.mem_image, Finset.mem_Icc]
      exact ⟨p / 2, ⟨by omega, by omega⟩, by omega⟩).trans Finset.card_image_le
    simp only [Nat.card_Icc] at this
    omega
  let tail : ℝ := ∑ q ∈ ps₂.toFinset, (1 : ℝ) / (q : ℝ)
  let sq : ℝ := ∑ p ∈ P_small, (2 : ℝ) / (p : ℝ) ^ 2
  have hB₁_le : (B₁.card : ℝ) ≤ (Q₁.totient : ℝ) * (L : ℝ) * tail + ps₂.length * (Q₁.totient : ℝ) := by
    rw [← List.toFinset_card_of_nodup hps₂_nodup]
    refine hbu ps₂.toFinset _ (fun q => (1 : ℝ) / q) _ _ fun q hq => ?_
    have hqp := hps_prop q (h₂ q (List.mem_toFinset.1 hq))
    rw [show S.filter (fun j => q ∣ j) = S.filter (fun j => j % q = 0 % q) from
      Finset.filter_congr fun j _ => by simp [Nat.dvd_iff_mod_eq_zero]]
    refine (hmodS q hqp.1.pos (hcop q hqp.1 hqp.2.2.2.2.1 fun p hp e =>
      (hpw.2.2 p hp q (List.mem_toFinset.1 hq)).ne e) 0).trans_eq (by ring)
  have hB₂_le : (B₂.card : ℝ) ≤ (Q₁.totient : ℝ) * (L : ℝ) * sq + (P₀ : ℝ) * (Q₁.totient : ℝ) := by
    have h := hbu P_small (fun p => S.filter (fun j => p ^ 2 ∣ n - j ^ 2)) (fun p => (2 : ℝ) / (p : ℝ) ^ 2) ((Q₁.totient : ℝ) * L)
      (2 * Q₁.totient) fun p hp => by
      simp only [P_small, Finset.mem_filter, Finset.mem_Ioc] at hp
      have := hp.2.1.eq_two_or_odd
      refine (hres p hp.2.1 (by omega) hp.2.2 _ (hmodS _ (Nat.one_le_pow _ _ hp.2.1.pos)
        (Nat.Coprime.pow_left 2 (hcop p hp.2.1 (by omega) fun q hq e =>
          hp.2.2 (e ▸ (hps_prop q (h₁ q hq)).2.2.1))))).trans_eq ?_
      push_cast; ring
    have : (2 * P_small.card : ℝ) ≤ P₀ := by exact_mod_cast hcard_odd 2 P₀ le_rfl
    linarith [mul_le_mul_of_nonneg_right this (Nat.cast_nonneg (α := ℝ) Q₁.totient)]
  have hB₃_le : (B₃.card : ℝ) ≤ (N : ℝ) / (P₀ : ℝ) + (N.sqrt : ℝ) := by
    have h := hbu P_med (fun p => S.filter (fun j => p ^ 2 ∣ n - j ^ 2)) (fun p => (2 : ℝ) / (p : ℝ) ^ 2) N 2 fun p hp => by
      simp only [P_med, Finset.mem_filter, Finset.mem_Ioc] at hp
      refine (hres p hp.2.1 (by omega) hp.2.2 (N / p ^ 2 + 1) fun r => ?_).trans_eq (by ring)
      refine (Nat.cast_le.2 ((Finset.card_le_card (Finset.filter_subset_filter _
        (Finset.filter_subset _ _))).trans (card_Ico_modEq_le N (p ^ 2) r (Nat.one_le_pow _ _ hp.2.1.pos)))).trans ?_
      push_cast
      have := Nat.cast_div_le (α := ℝ) (m := N - 1) (n := p ^ 2)
      have h1 : ((N - 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N 1
      have h2 : (0 : ℝ) < (p : ℝ) ^ 2 := by have := hp.2.1.pos; positivity
      push_cast at this
      linarith [div_le_div_of_nonneg_right h1 h2.le]
    have htail_med : ∑ p ∈ P_med, (2 : ℝ) / (p : ℝ) ^ 2 ≤ (1 : ℝ) / (P₀ : ℝ) := by
      refine (sum_odd_primes_subset_Ico_le P_med ((P₀ + 1) / 2) (N.sqrt / 2 + 1) (by omega) fun p hp => ?_).trans
        (one_div_le_one_div_of_le (Nat.cast_pos.2 (by omega)) (by norm_cast; omega))
      simp only [P_med, Finset.mem_filter, Finset.mem_Ioc] at hp
      have := hp.2.1.eq_two_or_odd
      exact ⟨by omega, by omega, by omega⟩
    have : (2 * P_med.card : ℝ) ≤ N.sqrt := by exact_mod_cast hcard_odd P₀ N.sqrt (by omega)
    have h0 : (0 : ℝ) ≤ N := by positivity
    rw [div_eq_mul_one_div]
    linarith [mul_le_mul_of_nonneg_left htail_med h0]
  have hB₄_bound : ∀ a : ℕ, 2 ≤ a → a ^ 2 ≤ N / 3 →
      (B₄.card : ℝ) ≤ (N : ℝ) * ((13863 : ℝ) / 10000 / (3 * Real.log (a : ℝ)) + 1 / (3 * (a : ℝ))) := by
    intro a ha2 hasq
    have hB4_pi : (B₄.card : ℝ) ≤ (Nat.primeCounting (N / 3) : ℝ) := by
      have h := hbu P_hi (fun p => S.filter (fun j => p ^ 2 ∣ n - j ^ 2)) (fun _ => 0) 0 1 fun p hp => by
        simp only [P_hi, Finset.mem_filter, Finset.mem_Ioc] at hp
        have : S.filter (fun j => p ^ 2 ∣ n - j ^ 2) = (Finset.Ico 1 N).filter
            (fun j => j % 2 ≠ n % 2 ∧ Nat.Coprime j Q₁ ∧ p ^ 2 ∣ n - j ^ 2) := by
          ext j; simp only [S, Finset.mem_filter, and_assoc]
        rw [this, zero_mul, zero_add]
        exact_mod_cast card_S_bad_prime_le_one N n Q₁ p hp.2.1 (by omega) hp.2.2
          (Nat.sqrt_lt'.mp hp.1.1) hNsq
      refine h.trans ?_
      simp only [zero_mul, Finset.sum_const_zero, mul_one, zero_add, Nat.cast_le]
      rw [← Nat.primesLE_card_eq_primeCounting]
      exact Finset.card_le_card fun p hp => by
        simp only [P_hi, Finset.mem_filter, Finset.mem_Ioc] at hp
        exact Nat.mem_primesLE.2 ⟨hp.1.2, hp.2.1⟩
    have hcheb := Chebyshev.pi_le_log4_mul_div
      (by exact_mod_cast (by omega : 1 < N / 3) : (1 : ℝ) < ((N / 3 : ℕ) : ℝ))
    rw [Nat.floor_natCast] at hcheb
    have hlog4 : Real.log 4 ≤ (13863 : ℝ) / 10000 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      linarith [Real.log_two_lt_d9]
    have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
    have ha_le : (a : ℝ) ≤ √((N / 3 : ℕ) : ℝ) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]; exact_mod_cast hasq
    have hx_le : ((N / 3 : ℕ) : ℝ) ≤ (N : ℝ) / 3 := by
      rw [le_div_iff₀ (by norm_num)]; exact_mod_cast Nat.div_mul_le_self N 3
    have hsq := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) (N / 3))
    have hsqrt_le : √((N / 3 : ℕ) : ℝ) ≤ (N : ℝ) / (3 * (a : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith only [hsq, ha_le, hx_le, Real.sqrt_nonneg ((N / 3 : ℕ) : ℝ)]
    have hlog_a_pos : 0 < Real.log (a : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < a))
    have hlog_a := Real.log_le_log ha_pos ha_le
    have h1 : Real.log 4 * ((N / 3 : ℕ) : ℝ) / Real.log √((N / 3 : ℕ) : ℝ) ≤
        (13863 : ℝ) / 10000 * ((N : ℝ) / 3) / Real.log (a : ℝ) := by
      gcongr
    calc (B₄.card : ℝ) ≤ _ := hB4_pi.trans hcheb
      _ ≤ _ := add_le_add h1 hsqrt_le
      _ = _ := by ring
  have hB₅_bound : ∀ T₁ T₂ : ℕ, 1 ≤ T₁ → 1 ≤ T₂ → T₁ ^ 3 ≤ N → T₂ ^ 3 ≤ 2 * N →
      (B₅.card : ℝ) ≤ 8 + (9 / (2 * (T₁ : ℝ)) + 15 / (2 * (T₂ : ℝ))) * (N : ℝ) := by
    intro T₁ T₂ hT1 hT2 hT1c hT2c
    have hj : ∀ m T, 1 ≤ m → 1 ≤ T → T ^ 3 ≤ m.sqrt * N →
        (((Finset.Ico 1 N).filter (fun j => j % 2 ≠ n % 2 ∧ hasOddPrimeRep N n m j = true)).card : ℝ) ≤
          1 * (3 / (2 * (T : ℝ)) * N) + 1 := fun m T hm hT hc => by
      have hb : (_ : ℝ) ≤ ((1 + 3 * N / (2 * T) : ℕ) : ℝ) :=
        Nat.cast_le.2 (jarnik_bound_m N n m T hm (by omega) hNsq hn_lt hT hc)
      have := Nat.cast_div_le (α := ℝ) (m := 3 * N) (n := 2 * T)
      push_cast at hb this
      rw [div_mul_eq_mul_div]
      linarith
    have := hbu (Finset.Icc 1 8) _ (fun m => if m ≤ 3 then 3 / (2 * (T₁ : ℝ)) * N else 3 / (2 * (T₂ : ℝ)) * N) 1 1
      fun m hm => by
        simp only [Finset.mem_Icc] at hm
        split_ifs with h
        · exact hj m T₁ hm.1 hT1 (hT1c.trans (Nat.le_mul_of_pos_left N (Nat.le_sqrt.2 (by omega))))
        · exact hj m T₂ hm.1 hT2 (hT2c.trans (Nat.mul_le_mul_right N (Nat.le_sqrt.2 (by omega))))
    refine this.trans_eq ?_
    rw [show Finset.Icc 1 8 = {1, 2, 3, 4, 5, 6, 7, 8} by decide +kernel]
    simp [Finset.sum_insert, Finset.sum_singleton]
    ring
  -- Main inequality combining S, B₁..B₅ and Good ≤ k
  let phiProd : ℝ := ∏ p ∈ ps₁.toFinset, (1 - (1 : ℝ) / (p : ℝ))
  have hQ₁_tot_eq : (Q₁.totient : ℝ) = (Q₁ : ℝ) * phiProd :=
    totient_prod_eq_real ps₁ (hpw.1.imp ne_of_lt) fun p hp => (hps_prop p (h₁ p hp)).1
  have hL_ge : (N : ℝ) / (2 * (Q₁ : ℝ)) - 2 ≤ (L : ℝ) := by
    have hnat : N ≤ (L + 2) * (2 * Q₁) := by
      have h1 := Nat.lt_div_mul_add (by omega : 0 < 2 * Q₁) (a := N - 1)
      dsimp [L] at h1 ⊢
      have : N ≤ N - 1 + 1 := by omega
      nlinarith only [h1, this]
    have hreal : (N : ℝ) ≤ ((L : ℝ) + 2) * (2 * (Q₁ : ℝ)) := by exact_mod_cast hnat
    rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
    linarith
  have hcombine : ∀ (N14 a T₁ T₂ : ℕ),
      1 ≤ N14 → N14 ^ 4 ≤ N →
      2 ≤ a → a ^ 2 ≤ N / 3 →
      1 ≤ T₁ → 1 ≤ T₂ → T₁ ^ 3 ≤ N → T₂ ^ 3 ≤ 2 * N →
      0 ≤ 1 - tail - sq →
      (k : ℝ) < (N : ℝ) / 2 * phiProd * (1 - tail - sq) -
        ((ps₂.length + 2 : ℝ) * (N.sqrt : ℝ) + (215 : ℝ) / 100 * (N : ℝ) / (N14 : ℝ) +
          (N.sqrt : ℝ) +
          (N : ℝ) * ((13863 : ℝ) / 10000 / (3 * Real.log (a : ℝ)) + 1 / (3 * (a : ℝ))) +
          (8 + (9 / (2 * (T₁ : ℝ)) + 15 / (2 * (T₂ : ℝ))) * (N : ℝ))) → False := by
    intro N14 a T₁ T₂ hN14_p hN14_4 ha2 hasq hT1 hT2 hT1c hT2c hsurv_nn hfinal
    have h1_le1 : 1 - tail - sq ≤ 1 := by
      have : 0 ≤ tail := Finset.sum_nonneg fun _ _ => by positivity
      have : 0 ≤ sq := Finset.sum_nonneg fun _ _ => by positivity
      linarith
    have htot_le : (Q₁.totient : ℝ) ≤ (N.sqrt : ℝ) := by
      exact_mod_cast (Nat.totient_le Q₁).trans hQ₁_le_sqrt
    have hk_r : (Good.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hGood_le_k
    have htot_r : (S.card : ℝ) ≤ (Good.card : ℝ) + (B₁.card : ℝ) + (B₂.card : ℝ) +
        (B₃.card : ℝ) + (B₄.card : ℝ) + (B₅.card : ℝ) := by exact_mod_cast hS_sub_Good
    have hS_r : (Q₁.totient : ℝ) * (L : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS_lb
    have hprod_mul : (Q₁.totient : ℝ) * ((N : ℝ) / (2 * (Q₁ : ℝ))) = (N : ℝ) / 2 * phiProd := by
      rw [hQ₁_tot_eq]
      have : (Q₁ : ℝ) ≠ 0 := by positivity
      field_simp
    have htot_nn : (0 : ℝ) ≤ (Q₁.totient : ℝ) := by positivity
    have h1 : (Q₁.totient : ℝ) * ((N : ℝ) / (2 * (Q₁ : ℝ)) - 2) * (1 - tail - sq) ≤
        (Q₁.totient : ℝ) * (L : ℝ) * (1 - tail - sq) := by gcongr
    have h2 : (Q₁.totient : ℝ) * ((N : ℝ) / (2 * (Q₁ : ℝ)) - 2) * (1 - tail - sq) =
        (N : ℝ) / 2 * phiProd * (1 - tail - sq) - 2 * (Q₁.totient : ℝ) * (1 - tail - sq) := by
      rw [← hprod_mul]; ring
    have h3 : (Q₁.totient : ℝ) * (1 - tail - sq) ≤ (N.sqrt : ℝ) :=
      (mul_le_mul_of_nonneg_left h1_le1 htot_nn).trans (by linarith)
    have h4 : (ps₂.length : ℝ) * (Q₁.totient : ℝ) ≤ (ps₂.length : ℝ) * (N.sqrt : ℝ) := by gcongr
    have hb4 := hB₄_bound a ha2 hasq
    have hb5 := hB₅_bound T₁ T₂ hT1 hT2 hT1c hT2c
    have hp0 := hp0_err_bound N Q₁ P₀ N14 hP₀_ge rfl hQ₁_pos hQ₁_sq hN14_p hN14_4
    linarith
  let has3 := decide (3 ^ 2 ∣ n)
  let has5 := decide (5 ^ 2 ∣ n)
  have hbp : ∀ p ∈ ps_all, p.Prime ∧ p % 2 = 1 ∧ (has3 = true ∨ p ≠ 3) ∧ (has5 = true ∨ p ≠ 5) := by
    intro p hp
    have h := hps_prop p hp
    refine ⟨h.1, h.2.2.2.2.1, ?_, ?_⟩
    · rcases eq_or_ne p 3 with rfl | e
      · exact Or.inl (decide_eq_true h.2.2.1)
      · exact Or.inr e
    · rcases eq_or_ne p 5 with rfl | e
      · exact Or.inl (decide_eq_true h.2.2.1)
      · exact Or.inr e
  have hsq_le : sq + 2 / 9 * has3.toNat + 2 / 25 * has5.toNat ≤ 4065 / 10000 := by
    have h := sum_odd_primes_inv_sq_le (P_small ∪ ({3, 5} : Finset ℕ).filter (· ^ 2 ∣ n)) fun p hp => by
      simp only [P_small, Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_insert,
        Finset.mem_singleton] at hp
      rcases hp with h | ⟨rfl | rfl, -⟩
      · exact ⟨h.2.1, by omega⟩
      all_goals norm_num
    rw [Finset.sum_union (Finset.disjoint_left.2 fun p h1 h2 =>
      (Finset.mem_filter.1 h1).2.2 (Finset.mem_filter.1 h2).2), Finset.sum_filter (s := {3, 5}),
      Finset.sum_pair (by norm_num)] at h
    have e : sq = ∑ p ∈ P_small, (2 : ℝ) / (p : ℝ) ^ 2 := rfl
    by_cases h3 : 3 ^ 2 ∣ n <;> by_cases h5 : 5 ^ 2 ∣ n <;>
      simp only [has3, has5, h3, h5, decide_true, decide_false, if_true, if_false,
        Bool.toNat_true, Bool.toNat_false, Nat.cast_one, Nat.cast_zero] at h ⊢ <;> norm_num at h ⊢ <;> linarith
  rcases Nat.lt_or_ge ps₁.length 7 with hs7 | hs7
  · have hT1c : 391 ^ 3 ≤ N := by omega
    have hT2c : 493 ^ 3 ≤ 2 * N := by omega
    have ha2sq : 4472 ^ 2 ≤ N / 3 := by omega
    have hN0 : (0 : ℝ) ≤ N := by positivity
    have hpi_N : (N : ℝ) * ((13863 : ℝ) / 10000 / (3 * Real.log (4472 : ℝ)) + 1 / (3 * (4472 : ℝ))) ≤
        551 / 10000 * (N : ℝ) := by
      have hl := lt_log_of 42 5 4472 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      push_cast at hl
      have : (13863 : ℝ) / 10000 / (3 * Real.log 4472) ≤ 13863 / 10000 / (3 * (42 / 5)) := by
        have := hl.le; gcongr
      linarith [mul_le_mul_of_nonneg_left this hN0]
    have hjar_391 : 8 + (9 / (2 * (391 : ℝ)) + 15 / (2 * (493 : ℝ))) * (N : ℝ) ≤ 268 / 10000 * (N : ℝ) := by
      have hN_r : (60000002 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_6e7
      linarith only [hN_r]
    have hk_r : (k : ℝ) < (N : ℝ) * (50 / 10000) := by
      have hk200 : 200 * (k : ℝ) < (N : ℝ) := by exact_mod_cast hk_lin
      linarith only [hk200]
    have hps₁_bp := fun p hp => hbp p (h₁ p hp)
    have hQ₁_ge_min := prod_take_basePool_le ps₁ has3 has5 hpw.1 hps₁_bp (by omega)
    have hphi_ge_min : _ ≤ phiProd := prod_one_sub_basePool_le ps₁ has3 has5 hpw.1 hps₁_bp (by omega)
    obtain ⟨pnm, hpnm⟩ : ∃ x, x = max ((basePool has3 has5).getD ps₁.length 0)
        (if ps₁.length = 1 then 89 else if ps₁.length = 2 then 20 else 0) := ⟨_, rfl⟩
    obtain ⟨M, hM⟩ : ∃ x, x = max 88 ((basePool has3 has5).take ps₁.length).prod.sqrt := ⟨_, rfl⟩
    obtain ⟨hpos, hd1, hd2⟩ := hdec_surv_small_s ps₁.length hs7 has3 has5 pnm M hpnm hM
    have htail_le : tail ≤ ∑ j ∈ Finset.range (ps₁.length + 1), (1 : ℝ) / ((pnm + 2 * j : ℕ) : ℝ) := by
      by_cases h0 : ps₂ = []
      · simp only [tail, h0, List.toFinset_nil, Finset.sum_empty]; positivity
      obtain ⟨q₀, qs, h⟩ := List.exists_cons_of_ne_nil h0
      obtain ⟨h1, h2, h3, h4, -⟩ := hq₀ q₀ qs h
      have hq1 : (basePool has3 has5).getD ps₁.length 0 ≤ q₀ := by
        have := list_ge_basePool_at (ps₁ ++ [q₀]) has3 has5
          (List.pairwise_append.2 ⟨hpw.1, by simp, by simpa using h1⟩)
          (fun p hp => by
            rw [List.mem_append, List.mem_singleton] at hp
            rcases hp with hp | rfl
            · exact hps₁_bp p hp
            · exact hbp _ (h₂ _ (by simp [h])))
          ps₁.length (by simp) hs7
        simpa using this
      have hq2 : (if ps₁.length = 1 then 89 else if ps₁.length = 2 then 20 else 0) ≤ q₀ := by
        have h5 : N < q₀ ^ (2 * ps₁.length + 2) :=
          h3.trans_le ((Nat.pow_le_pow_left (Nat.mul_le_mul_right q₀ h4) 2).trans_eq (by ring))
        split_ifs with e1 e2
        · rw [e1] at h5; norm_num at h5
          by_contra! hlt; have := Nat.pow_le_pow_left (show q₀ ≤ 88 by omega) 4; omega
        · rw [e2] at h5; norm_num at h5
          by_contra! hlt; have := Nat.pow_le_pow_left (show q₀ ≤ 19 by omega) 6; omega
        · omega
      calc tail ≤ ∑ i ∈ Finset.range ps₂.length, (1 : ℝ) / ((pnm + 2 * i : ℕ) : ℝ) :=
            sum_inv_le ps₂ pnm hpos hpw.2.1 fun q hq =>
              ⟨hpnm ▸ (max_le hq1 hq2).trans (h2 q hq), (hps_prop q (h₂ q hq)).2.2.2.2.1⟩
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
            fun _ _ _ => by positivity
    have hN14_4 : M ^ 4 ≤ N := by
      rw [hM]
      rcases le_total 88 ((basePool has3 has5).take ps₁.length).prod.sqrt with h | h
      · rw [max_eq_right h]
        calc _ = (((basePool has3 has5).take ps₁.length).prod.sqrt ^ 2) ^ 2 := by ring
          _ ≤ Q₁ ^ 2 := Nat.pow_le_pow_left ((Nat.sqrt_le' _).trans hQ₁_ge_min) 2
          _ ≤ N := hQ₁_sq
      · rw [max_eq_left h]; omega
    have hsqrt_le : (ps₂.length + 3 : ℝ) * (N.sqrt : ℝ) ≤ 15 / 10000 * (N : ℝ) := by
      have hr_r : (ps₂.length : ℝ) ≤ 7 := by exact_mod_cast (hr_le.trans (by omega))
      have hnsq_r : (N.sqrt : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast Nat.sqrt_le' N
      have h7745 : (7745 : ℝ) ≤ (N.sqrt : ℝ) := by exact_mod_cast hNsqrt_lb
      nlinarith only [hr_r, hnsq_r, h7745]
    have hN_pos_r : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hφ0 : 0 ≤ ∏ p ∈ ((basePool has3 has5).take ps₁.length).toFinset, (1 - (1 : ℝ) / p) :=
      Finset.prod_nonneg fun p hp => sub_nonneg.2 (div_le_one_of_le₀ (Nat.one_le_cast.2
        (basePool_pos has3 has5 p (List.mem_of_mem_take (List.mem_toFinset.1 hp)))) (by positivity))
    have hX : 1 - ∑ j ∈ Finset.range (ps₁.length + 1), (1 : ℝ) / ((pnm + 2 * j : ℕ) : ℝ) -
        (4065 / 10000 - 2 / 9 * has3.toNat - 2 / 25 * has5.toNat) ≤ 1 - tail - sq := by linarith
    have key := mul_lt_mul_of_pos_left (hd2.trans_le (mul_le_mul (mul_le_mul_of_nonneg_left
      hphi_ge_min (by norm_num)) hX hd1 (mul_nonneg (by norm_num) (hφ0.trans hphi_ge_min)))) hN_pos_r
    apply hcombine M 4472 391 493 (hM ▸ le_trans (by norm_num) (le_max_left 88 _)) hN14_4 (by norm_num)
      ha2sq (by norm_num) (by norm_num) hT1c hT2c (by linarith)
    have key' : 884 / 10000 * (N : ℝ) + 215 / 100 * N / M < N / 2 * phiProd * (1 - tail - sq) := by
      have e1 : (N : ℝ) * (884 / 10000 + 215 / 100 / M) = 884 / 10000 * N + 215 / 100 * N / M := by ring
      have e2 : (N : ℝ) * (1 / 2 * phiProd * (1 - tail - sq)) = N / 2 * phiProd * (1 - tail - sq) := by ring
      rwa [e1, e2] at key
    push_cast
    linarith
  · have hc : ∀ q ∈ ps₁ ++ ps₂, (if has3 then 3 else 5) ≤ q ∧ q % 2 = 1 := fun q hq => by
      rw [happ] at hq
      have h1 := hbp q hq
      have h2 := hps_prop q hq
      refine ⟨?_, h1.2.1⟩
      split_ifs with h3
      · exact h2.2.2.2.1
      · have := h1.2.2.1.resolve_left h3; omega
    exact sieve_large_s_core k N hk_sq ps₁ ps₂ hpw.1 hpw.2.1 has3
      (fun p hp => hc p (List.mem_append_left _ hp))
      (fun q hq => ⟨append_ge ps₁ ps₂ _ hpa hc q hq, (hc q (List.mem_append_right _ hq)).2⟩)
      hQ₁_sq hs7 hr_le tail sq phiProd rfl rfl
      (by linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ has5.toNat)]) hcombine

end A085264H1

theorem OMA.solution : OMA.R_oeis_a085264_R1.H1 := by
  intro k n hn_pos hrep
  by_contra! hgt
  exact A085264H1.sieve_contradiction k n hn_pos hrep hgt
