import OMAReductions.R_mo_45511_R1

-- Step mo-45511.R1.H2: hypothesis H2 of reduction mo-45511.R1
-- Credit: @mrcoven94

open Finset
open scoped ArithmeticFunction.vonMangoldt

noncomputable section
namespace QuadraticCount

variable {d : ℕ}

def chi (d k : ℕ) : ℝ :=
  if Odd k then (jacobiSym (-(d : ℤ)) k : ℝ) else 0

lemma chi_mul (d a b : ℕ) : chi d (a * b) = chi d a * chi d b := by
  by_cases ha : Odd a
  · by_cases hb : Odd b
    · have ha' : a ≠ 0 := by obtain ⟨k, hk⟩ := ha; omega
      have hb' : b ≠ 0 := by obtain ⟨k, hk⟩ := hb; omega
      simp [chi, ha, hb, ha.mul hb, jacobiSym.mul_right' _ ha' hb']
    · simp [chi, Nat.odd_mul, hb]
  · simp [chi, Nat.odd_mul, ha]

lemma chi_cases (d n : ℕ) : chi d n = 0 ∨ chi d n = 1 ∨ chi d n = -1 := by
  unfold chi
  split
  · exact_mod_cast jacobiSym.trichotomy (-(d : ℤ)) n
  · exact .inl rfl

lemma chi_mod {a b : ℕ} (h : a % (4 * d) = b % (4 * d)) : chi d a = chi d b := by
  have ho : Odd a ↔ Odd b := by
    have ht := congrArg (· % 2) h
    rw [Nat.mod_mod_of_dvd _ (by omega : 2 ∣ 4 * d),
      Nat.mod_mod_of_dvd _ (by omega : 2 ∣ 4 * d)] at ht
    simp [Nat.odd_iff, ht]
  by_cases hb : Odd b
  · have ha := ho.mpr hb
    simp only [chi, if_pos ha, if_pos hb]
    rw [jacobiSym.mod_right _ ha, jacobiSym.mod_right _ hb]
    simp [h]
  · simp [chi, ho, hb]

-- Since 4d is congruent to 1 modulo 4d - 1, reflection negates the character.
lemma chi_minus (hd : 0 < d) : chi d (4 * d - 1) = -1 := by
  have ho : Odd (4 * d - 1) := Nat.odd_iff.mpr (by omega)
  have he : -(d : ℤ) * 4 = -1 - ((4 * d - 1 : ℕ) : ℤ) := by omega
  rw [chi, if_pos ho, ← mul_one (jacobiSym _ _), ← jacobiSym.at_four ho,
    ← jacobiSym.mul_left, he, jacobiSym.mod_left' (Int.sub_emod_right _ _),
    jacobiSym.at_neg_one ho, ZMod.χ₄_nat_three_mod_four (by omega)]
  norm_num

lemma chi_period (hd : 0 < d) : ∑ n ∈ range (4 * d), chi d n = 0 := by
  have hz : chi d (4 * d) = 0 := if_neg (by rw [Nat.odd_iff]; omega)
  have h : (∑ n ∈ range (4 * d + 1), chi d n) = -∑ n ∈ range (4 * d + 1), chi d n := by
    conv_lhs => rw [← sum_range_reflect]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun n hn => ?_
    have hn' := mem_range.mp hn
    rw [Nat.add_sub_cancel]
    have hm : chi d (4 * d - n) = chi d ((4 * d - 1) * n) := by
      apply chi_mod
      rcases n with _ | n
      · simp
      · rw [show (4 * d - 1) * (n + 1) = 4 * d - (n + 1) + 4 * d * n by
              rw [Nat.sub_mul, one_mul, Nat.mul_succ]; omega, Nat.add_mul_mod_self_left]
    rw [hm, chi_mul, chi_minus hd, neg_one_mul]
  rw [sum_range_succ, hz, add_zero] at h
  linarith

lemma chi_bound (hd : 0 < d) (N : ℕ) : ∑ k ∈ Icc 1 N, chi d k ≤ 4 * (d : ℝ) := by
  have aux (n : ℕ) : ∑ k ∈ range n, chi d k ≤ 4 * (d : ℝ) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < 4 * d
      · calc
          _ ≤ ∑ _k ∈ range n, (1 : ℝ) := by
            refine sum_le_sum fun k _ => ?_
            rcases chi_cases d k with h | h | h <;> simp [h]
          _ ≤ _ := by simpa using (show (n : ℝ) ≤ 4 * d by exact_mod_cast hn.le)
      · have eq : range n = range (4 * d + (n - 4 * d)) := by rw [Nat.add_sub_of_le (by omega)]
        rw [eq, sum_range_add, chi_period hd, zero_add]
        refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) (ih (n - 4 * d) (by omega))
        exact chi_mod (Nat.add_mod_left _ _)
  have h := aux (N + 1)
  have eq : range (N + 1) = insert 0 (Icc 1 N) := by ext; simp; omega
  rw [eq, sum_insert (by simp)] at h
  simpa [show chi d 0 = 0 by simp [chi]] using h

lemma weighted (hd : 0 < d) (N : ℕ) :
    ∑ k ∈ Icc 1 N, chi d k / k ≤ 4 * (d : ℝ) := by
  let B : ℝ := 4 * d
  have aux (n : ℕ) :
      (∑ k ∈ Icc 1 n, chi d k / k) + (B - ∑ k ∈ Icc 1 n, chi d k) / (n + 1) ≤ B := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega), Nat.cast_succ]
      have h := chi_bound hd (n + 1)
      rw [sum_Icc_succ_top (by omega)] at h
      have e := div_le_div_of_nonneg_left (sub_nonneg.mpr (show _ ≤ B from h))
        (by positivity : (0 : ℝ) < n + 1) (by linarith : (n : ℝ) + 1 ≤ n + 1 + 1)
      simp only [sub_add_eq_sub_sub, sub_div] at e
      rw [sub_div] at ih
      rw [sub_add_eq_sub_sub, sub_div, sub_div]
      linarith
  exact le_trans (le_add_of_nonneg_right
    (div_nonneg (sub_nonneg.mpr (chi_bound hd N)) (by positivity))) (aux N)

lemma conv (N : ℕ) (F : ℕ → ℕ → ℝ) :
    (∑ m ∈ Icc 1 N, ∑ a ∈ m.divisors, F a (m / a)) =
    ∑ b ∈ Icc 1 N, ∑ a ∈ Icc 1 (N / b), F a b := by
  simp_rw [← Nat.sum_divisorsAntidiagonal F]
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun x _ => ⟨x.2.2, x.2.1⟩) (fun x _ => ⟨x.2 * x.1, x.2, x.1⟩)
    ?_ ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
  · rintro ⟨m, a, b⟩ hx
    simp only [mem_sigma, mem_Icc, Nat.mem_divisorsAntidiagonal] at hx ⊢
    rcases hx with ⟨⟨hm, hN⟩, rfl, _⟩
    have ha : 0 < a := Nat.pos_of_mul_pos_right hm
    have hb : 0 < b := Nat.pos_of_mul_pos_left hm
    exact ⟨⟨hb, (Nat.le_of_dvd hm (dvd_mul_left b a)).trans hN⟩,
      ha, (Nat.le_div_iff_mul_le hb).mpr hN⟩
  · rintro ⟨b, a⟩ hx
    simp only [mem_sigma, mem_Icc, Nat.mem_divisorsAntidiagonal] at hx ⊢
    obtain ⟨⟨hb, _⟩, ha, h⟩ := hx
    exact ⟨⟨Nat.mul_pos ha hb, (Nat.le_div_iff_mul_le hb).mp h⟩, trivial, by positivity⟩
  · rintro ⟨m, a, b⟩ hx
    simp only [mem_sigma, Nat.mem_divisorsAntidiagonal] at hx
    simp [hx.2.1]

lemma chi_pow (d p k : ℕ) : chi d (p ^ k) = chi d p ^ k := by
  induction k with
  | zero => simp [chi]
  | succ k ih => rw [pow_succ, chi_mul, ih, pow_succ]

lemma divisor_sum_nonneg (d n : ℕ) : 0 ≤ ∑ a ∈ n.divisors, chi d a := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p k hp =>
    rw [Nat.sum_divisors_prime_pow hp]
    simp_rw [chi_pow]
    rcases chi_cases d p with h | h | h
    · rw [h]; exact sum_nonneg fun _ _ => by positivity
    · rw [h]; exact sum_nonneg fun _ _ => by positivity
    · rw [h]
      have e := geom_sum_mul (-1 : ℝ) (k + 1)
      rcases Nat.even_or_odd (k + 1) with he | he
      · rw [he.neg_one_pow] at e; linarith
      · rw [he.neg_one_pow] at e; linarith
  | coprime a b _ _ hab ha hb =>
    rw [hab.divisors_mul, sum_map]
    change 0 ≤ ∑ i ∈ (a.divisors ×ˢ b.divisors).attach, chi d (i.val.1 * i.val.2)
    rw [sum_attach _ (fun i : ℕ × ℕ => chi d (i.1 * i.2)), sum_product]
    simp_rw [chi_mul, ← mul_sum, ← sum_mul]
    exact mul_nonneg ha hb

def SplitOnly (d n : ℕ) := ∀ p : ℕ, p.Prime → p ∣ n → chi d p = 1

lemma split_dvd {a b : ℕ} (h : SplitOnly d b) (e : a ∣ b) : SplitOnly d a :=
  fun p hp ha => h p hp (ha.trans e)

lemma split_mul {a b : ℕ} (ha : SplitOnly d a) (hb : SplitOnly d b) : SplitOnly d (a * b) :=
  fun p hp h => (hp.dvd_mul.mp h).elim (ha p hp) (hb p hp)

lemma chi_of_split {n : ℕ} (hn : 0 < n) (h : SplitOnly d n) : chi d n = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases he : n = 1
    · simp [he, chi]
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd he
    obtain ⟨k, rfl⟩ := hd
    have hk := Nat.pos_of_mul_pos_left hn
    rw [chi_mul, h p hp (dvd_mul_right _ _), one_mul]
    exact ih k (by nlinarith [hp.one_lt]) hk (split_dvd h (dvd_mul_left _ _))

open scoped Classical in
def pool (d N : ℕ) := (Icc 1 N).filter (SplitOnly d)

lemma in_pool {n N : ℕ} : n ∈ pool d N ↔ (1 ≤ n ∧ n ≤ N) ∧ SplitOnly d n := by
  simp [pool]

def H (d N : ℕ) := ∑ a ∈ pool d N, (1 : ℝ) / a

lemma H_nonneg (d N : ℕ) : 0 ≤ H d N := sum_nonneg fun _ _ => by positivity

lemma H_mono {n N : ℕ} (h : n ≤ N) : H d n ≤ H d N :=
  sum_le_sum_of_subset_of_nonneg
    (fun _ ha => in_pool.mpr ⟨⟨(in_pool.mp ha).1.1, (in_pool.mp ha).1.2.trans h⟩,
      (in_pool.mp ha).2⟩) (fun _ _ _ => by positivity)

-- For a product of two split integers every divisor has character 1.
-- On the other integers the divisor sum is nonnegative. Thus it majorizes
-- the multiplicities in the square of H, and we can sum by the complementary divisor.
lemma H_bound (hd : 0 < d) (N : ℕ) :
    H d N ^ 2 ≤ 4 * (d : ℝ) * (1 + Real.log ((N : ℝ) ^ 2)) := by
  classical
  let F (a b : ℕ) : ℝ := if SplitOnly d (a * b) then 1 / ((a : ℝ) * b) else 0
  have hf (a b) : 0 ≤ F a b := by unfold F; split <;> positivity
  calc
    _ = ∑ b ∈ pool d N, ∑ a ∈ pool d N, F a b := by
      rw [sq, H, sum_mul_sum]
      refine sum_congr rfl fun b hb => sum_congr rfl fun a ha => ?_
      rw [show F a b = _ from if_pos (split_mul (in_pool.mp ha).2 (in_pool.mp hb).2)]
      ring
    _ ≤ ∑ b ∈ Icc 1 (N ^ 2), ∑ a ∈ Icc 1 (N ^ 2 / b), F a b := by
      have sub : pool d N ⊆ Icc 1 (N ^ 2) := by
        intro b hb
        obtain ⟨⟨hb, h⟩, _⟩ := in_pool.mp hb
        exact mem_Icc.mpr ⟨hb, by nlinarith⟩
      refine le_trans (sum_le_sum fun b hb => ?_)
        (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sum_nonneg fun _ _ => hf _ _))
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hf _ _)
      intro a ha
      obtain ⟨⟨hb, hb'⟩, _⟩ := in_pool.mp hb
      obtain ⟨⟨ha, ha'⟩, _⟩ := in_pool.mp ha
      exact mem_Icc.mpr ⟨ha, (Nat.le_div_iff_mul_le hb).mpr (by rw [sq]; gcongr)⟩
    _ ≤ ∑ m ∈ Icc 1 (N ^ 2), ∑ a ∈ m.divisors, (chi d a / a) * (1 / ((m / a : ℕ) : ℝ)) := by
      rw [← conv]
      refine sum_le_sum fun m _ => ?_
      have eq : (∑ a ∈ m.divisors, (chi d a / a) * (1 / ((m / a : ℕ) : ℝ))) =
          (∑ a ∈ m.divisors, chi d a) / m := by
        rw [sum_div]
        refine sum_congr rfl fun a ha => ?_
        rw [div_mul_div_comm, mul_one, ← Nat.cast_mul, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)]
      rw [eq]
      by_cases hm : SplitOnly d m
      · rw [sum_div]
        refine sum_le_sum fun a ha => ?_
        have e := Nat.dvd_of_mem_divisors ha
        simp [F, Nat.mul_div_cancel' e, hm, ← Nat.cast_mul,
          chi_of_split (Nat.pos_of_mem_divisors ha) (split_dvd hm e)]
      · refine le_trans (le_of_eq ?_) (div_nonneg (divisor_sum_nonneg d m) (Nat.cast_nonneg m))
        exact sum_eq_zero fun a ha => if_neg (by rwa [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)])
    _ ≤ 4 * (d : ℝ) * (harmonic (N ^ 2) : ℝ) := by
      rw [conv _ (fun a b => (chi d a / a) * (1 / (b : ℝ))), harmonic_eq_sum_Icc]
      push_cast
      rw [mul_sum]
      refine sum_le_sum fun b _ => ?_
      rw [← sum_mul, one_div]
      exact mul_le_mul_of_nonneg_right (weighted hd _) (by positivity)
    _ ≤ _ := by
      have hh := harmonic_le_one_add_log (N ^ 2)
      push_cast at hh
      exact mul_le_mul_of_nonneg_left hh (by positivity)

-- Logarithmic weighting converts the reciprocal sum to a counting bound.
def C : ℝ := Real.log 4 + 4

lemma C_nonneg : 0 ≤ C := by
  unfold C
  linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]

lemma logSum (d N : ℕ) :
    ∑ a ∈ pool d N, Real.log a ≤ C * N * H d N := by
  classical
  let F (a b : ℕ) : ℝ := if SplitOnly d (a * b) then Λ a else 0
  calc
    _ = ∑ m ∈ Icc 1 N, ∑ a ∈ m.divisors, F a (m / a) := by
      unfold pool
      rw [sum_filter]
      refine sum_congr rfl fun m _ => ?_
      by_cases hm : SplitOnly d m
      · rw [if_pos hm, ← ArithmeticFunction.vonMangoldt_sum]
        refine sum_congr rfl fun a ha => ?_
        simp [F, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha), hm]
      · rw [if_neg hm]
        exact (sum_eq_zero fun a ha => if_neg (by rwa [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)])).symm
    _ ≤ ∑ b ∈ pool d N, C * N * (1 / (b : ℝ)) := by
      rw [conv, pool, sum_filter]
      refine sum_le_sum fun b _ => ?_
      by_cases hb : SplitOnly d b
      · rw [if_pos hb]
        calc
          _ ≤ ∑ a ∈ Icc 1 (N / b), Λ a := by
            refine sum_le_sum fun a _ => ?_
            unfold F
            split
            · exact le_rfl
            · exact ArithmeticFunction.vonMangoldt_nonneg
          _ ≤ C * ((N / b : ℕ) : ℝ) := by
            simpa [Chebyshev.psi, ← Icc_add_one_left_eq_Ioc, C] using
              Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg (N / b))
          _ ≤ C * ((N : ℝ) / b) := mul_le_mul_of_nonneg_left Nat.cast_div_le C_nonneg
          _ = _ := by ring
      · rw [if_neg hb]
        exact le_of_eq (sum_eq_zero fun a _ => if_neg fun h =>
          hb (split_dvd h (dvd_mul_left _ _)))
    _ = _ := by rw [H, mul_sum]

def pairs (d N : ℕ) :=
  ((pool d N) ×ˢ (Icc 1 N)).filter fun x => x.1 * x.2 ^ 2 ≤ N

def T := ∑' i : ℕ, (1 : ℝ) / i ^ 2

-- Split log N into log a and log (N/a) on the pairs with a b² ≤ N.
-- Sum the first term over a using Chebyshev, then sum the second over b.
lemma sumFirst (d N : ℕ) :
    ∑ x ∈ pairs d N, Real.log x.1 ≤ C * N * H d N * T := by
  rw [pairs, sum_filter, sum_product, sum_comm]
  calc
    _ ≤ ∑ b ∈ Icc 1 N, C * N * H d N * (1 / (b : ℝ) ^ 2) := by
      refine sum_le_sum fun b hb => ?_
      have hb' : 0 < b ^ 2 := pow_pos (mem_Icc.mp hb).1 _
      have eq : (pool d N).filter (fun a => a * b ^ 2 ≤ N) = pool d (N / b ^ 2) := by
        ext a
        rw [mem_filter, in_pool, in_pool, ← Nat.le_div_iff_mul_le hb']
        have := Nat.div_le_self N (b ^ 2)
        grind
      change (∑ a ∈ pool d N, if a * b ^ 2 ≤ N then Real.log a else 0) ≤ _
      rw [← sum_filter, eq]
      apply (logSum d _).trans
      calc
        _ ≤ C * ((N : ℝ) / (↑(b ^ 2 : ℕ))) * H d N := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left Nat.cast_div_le C_nonneg)
            (H_mono (Nat.div_le_self _ _)) (H_nonneg _ _) (mul_nonneg C_nonneg (by positivity))
        _ = _ := by push_cast; ring
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).sum_le_tsum _
          (fun _ _ => by positivity)) (mul_nonneg (mul_nonneg C_nonneg (by positivity)) (H_nonneg _ _))

lemma sumRest (d N : ℕ) :
    ∑ x ∈ pairs d N, (Real.log N - Real.log x.1) ≤ 2 * N * H d N := by
  rw [pairs, sum_filter, sum_product, H, mul_sum]
  refine sum_le_sum fun a ha => ?_
  obtain ⟨⟨ha, ha'⟩, _⟩ := in_pool.mp ha
  let s := (Icc 1 N).filter fun b => a * b ^ 2 ≤ N
  have sub : s ⊆ Icc 1 (N / a).sqrt := by
    intro b hb
    obtain ⟨hb, he⟩ := mem_filter.mp hb
    rw [mem_Icc, Nat.le_sqrt, ← sq, Nat.le_div_iff_mul_le ha, mul_comm]
    exact ⟨(mem_Icc.mp hb).1, he⟩
  have hcard : (s.card : ℝ) ≤ Real.sqrt (N / a : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    apply le_trans _ (Nat.cast_div_le (m := N) (n := a))
    have hh := card_le_card sub
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hh
    rw [sq]
    exact_mod_cast (Nat.mul_le_mul hh hh).trans (Nat.sqrt_le _)
  change (∑ b ∈ Icc 1 N, if a * b ^ 2 ≤ N then Real.log N - Real.log a else 0) ≤ _
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hn : 0 < N := lt_of_lt_of_le ha ha'
  have h : Real.log N - Real.log a ≤ 2 * Real.sqrt (N / a : ℝ) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    have e := Real.log_le_self (Real.sqrt_nonneg (N / a : ℝ))
    rw [Real.log_sqrt (by positivity)] at e
    linarith
  apply le_trans (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg s.card))
  apply le_trans (mul_le_mul_of_nonneg_right hcard (by positivity))
  rw [← mul_assoc, mul_comm _ (2 : ℝ), mul_assoc, ← sq, Real.sq_sqrt (by positivity)]
  exact le_of_eq (by ring)

def bound (d : ℕ) := (C * T + 2) * Real.sqrt (12 * d)

lemma pair_bound (hd : 0 < d) {N : ℕ} (hN : 1 ≤ Real.log N) :
    ((pairs d N).card : ℝ) * Real.sqrt (Real.log N) ≤ bound d * N := by
  have h : (pairs d N).card * Real.log N ≤ (C * T + 2) * N * H d N := by
    have hr := sumRest d N
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at hr
    linarith only [hr, sumFirst d N]
  have hl : 0 < Real.log N := by linarith
  have hh : H d N ≤ Real.sqrt (12 * d) * Real.sqrt (Real.log N) := by
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.le_sqrt_of_sq_le
    apply (H_bound hd N).trans
    rw [Real.log_pow]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have ht : 0 ≤ T := tsum_nonneg fun _ => by positivity
  have hc := C_nonneg
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr hl)
  rw [mul_assoc, ← sq, Real.sq_sqrt hl.le]
  apply h.trans
  unfold bound
  exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (C * T + 2) * N)).trans_eq (by ring)

lemma bad_prime {p : ℕ} (hp : p.Prime) (h : chi d p = 0) : p ∣ 2 * d := by
  by_cases ht : p = 2
  · exact ht ▸ dvd_mul_right _ _
  rw [chi, if_pos (hp.odd_of_ne_two ht), Int.cast_eq_zero, jacobiSym.eq_zero_iff] at h
  have h' : ¬p.Coprime d := by
    rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one]
    simpa [Int.gcd] using h.2
  exact dvd_mul_of_dvd_right (not_not.mp (hp.coprime_iff_not_dvd.not.mp h')) _

def Factors (d n : ℕ) :=
  ∃ a b c : ℕ, SplitOnly d a ∧ c ∣ 2 * d ∧ n = a * b ^ 2 * c

lemma factors_sq {p n : ℕ} (h : Factors d n) : Factors d (p ^ 2 * n) := by
  obtain ⟨a, b, c, ha, hc, rfl⟩ := h
  exact ⟨a, p * b, c, ha, hc, by ring⟩

-- Primes dividing 2d contribute a square and a divisor of 2d.
lemma free_factors {n : ℕ} (hn : 0 < n)
    (h : ∀ p : ℕ, p.Prime → p ∣ n → chi d p ≠ -1) : Factors d n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases he : SplitOnly d n
    · exact ⟨n, 1, 1, he, one_dvd _, by simp⟩
    unfold SplitOnly at he
    push Not at he
    obtain ⟨p, hp, hpn, hpc⟩ := he
    have h0 := ((chi_cases d p).resolve_right (not_or.mpr ⟨hpc, h p hp hpn⟩))
    have sub (k : ℕ) (hk : k ∣ n) (hlt : k < n) : Factors d k :=
      ih k hlt (Nat.pos_of_dvd_of_pos hk hn) fun q hq e => h q hq (e.trans hk)
    by_cases hs : p ^ 2 ∣ n
    · rw [← Nat.mul_div_cancel' hs]
      exact factors_sq (sub _ (Nat.div_dvd_of_dvd hs)
        (Nat.div_lt_self hn (one_lt_pow₀ hp.one_lt (by decide))))
    obtain ⟨a, b, c, ha, hc, he⟩ := sub _ (Nat.div_dvd_of_dvd hpn) (Nat.div_lt_self hn hp.one_lt)
    have e : n = p * (a * b ^ 2 * c) := by rw [← he, Nat.mul_div_cancel' hpn]
    have hpc' : p.Coprime c := by
      apply hp.coprime_iff_not_dvd.mpr
      rintro ⟨t, ht⟩
      exact hs ⟨a * b ^ 2 * t, by rw [e, ht]; ring⟩
    exact ⟨a, b, p * c, ha, hpc'.mul_dvd_of_dvd_of_dvd (bad_prime hp h0) hc, by rw [e]; ring⟩

-- An inert prime dividing the form divides both coordinates.
lemma represented {n : ℕ} (hn : 0 < n) (x y : ℤ)
    (he : (n : ℤ) = x ^ 2 + d * y ^ 2) : Factors d n := by
  induction n using Nat.strong_induction_on generalizing x y with
  | h n ih =>
    by_cases hf : ∀ p : ℕ, p.Prime → p ∣ n → chi d p ≠ -1
    · exact free_factors hn hf
    push Not at hf
    obtain ⟨p, hp, hpn, hc⟩ := hf
    have : Fact p.Prime := ⟨hp⟩
    have hj : jacobiSym (-(d : ℤ)) p = -1 := by
      unfold chi at hc
      split at hc
      · exact_mod_cast hc
      · norm_num at hc
    have e : (p : ℤ) ∣ x ^ 2 - (-(d : ℤ)) * y ^ 2 := by
      rw [neg_mul, sub_neg_eq_add, ← he]
      exact_mod_cast hpn
    obtain ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩ := jacobiSym.prime_dvd_of_eq_neg_one hj e
    have eq : (n : ℤ) = (p : ℤ) ^ 2 * (u ^ 2 + d * v ^ 2) := by rw [he]; ring
    have hd : p ^ 2 ∣ n := by
      exact_mod_cast (show (p : ℤ) ^ 2 ∣ (n : ℤ) from ⟨_, eq⟩)
    have hpr := hp.pos
    obtain ⟨k, rfl⟩ := hd
    have hk := Nat.pos_of_mul_pos_left hn
    push_cast at eq
    apply factors_sq
    have hlt : 1 < p ^ 2 := one_lt_pow₀ hp.one_lt (by decide)
    exact ih k (by nlinarith) hk u v
      (mul_left_cancel₀ (by positivity : (p : ℤ) ^ 2 ≠ 0) eq)

def cover (d N : ℕ) :=
  insert 0 (((pairs d N) ×ˢ (2 * d).divisors).image fun x => x.1.1 * x.1.2 ^ 2 * x.2)

lemma in_cover (hd : 0 < d) {n N : ℕ} (h : n ≤ N) (x y : ℤ)
    (he : (n : ℤ) = x ^ 2 + d * y ^ 2) : n ∈ cover d N := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact mem_insert_self _ _
  obtain ⟨a, b, c, ha, hc, rfl⟩ := represented hn x y he
  have hp := Nat.pos_of_mul_pos_right hn
  have ha' := Nat.pos_of_mul_pos_right hp
  have hb : 0 < b := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hn
  have hab := (Nat.le_of_dvd hn (dvd_mul_right _ _)).trans h
  have haN := (Nat.le_of_dvd hp (dvd_mul_right _ _)).trans hab
  have hbN := (Nat.le_of_dvd hp (dvd_mul_of_dvd_right (dvd_pow_self b (by decide : 2 ≠ 0)) a)).trans hab
  apply mem_insert_of_mem
  refine mem_image.mpr ⟨((a, b), c), mem_product.mpr ⟨?_, Nat.mem_divisors.mpr ⟨hc, by positivity⟩⟩, rfl⟩
  exact mem_filter.mpr ⟨mem_product.mpr ⟨in_pool.mpr ⟨⟨ha', haN⟩, ha⟩, mem_Icc.mpr ⟨hb, hbN⟩⟩, hab⟩

lemma cover_bound (hd : 0 < d) {N : ℕ} (hN : 1 ≤ Real.log N) :
    ((cover d N).card : ℝ) * Real.sqrt (Real.log N) ≤
      (bound d * (2 * d).divisors.card + 1) * N := by
  have hcard : (cover d N).card ≤ (pairs d N).card * (2 * d).divisors.card + 1 := by
    unfold cover
    apply (card_insert_le _ _).trans
    rw [← card_product]
    exact Nat.add_le_add_right card_image_le _
  have hs : Real.sqrt (Real.log N) ≤ N := by
    rw [Real.sqrt_le_iff]
    have ht := Real.log_le_self (Nat.cast_nonneg N)
    exact ⟨by positivity, by nlinarith⟩
  have hh : ((cover d N).card : ℝ) ≤
      ((pairs d N).card : ℝ) * (2 * d).divisors.card + 1 := by exact_mod_cast hcard
  apply (mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg _)).trans
  linarith only [hs, mul_le_mul_of_nonneg_right (pair_bound hd hN)
    (Nat.cast_nonneg (α := ℝ) (2 * d).divisors.card)]

open OMA.S_mo_45511

variable {f : MvPolynomial (Fin 2) ℚ}

-- Interpolation at six lattice points clears all denominators with a factor of two.
set_option maxHeartbeats 800000 in
lemma interpolate (hf : f.totalDegree = 2) (x y : ℚ) :
    let g := fun u v : ℚ => MvPolynomial.eval ![u, v] f
    2 * g x y =
      (g 1 0 + g (-1) 0 - 2 * g 0 0) * x ^ 2 +
      2 * (g 1 1 - g 1 0 - g 0 1 + g 0 0) * x * y +
      (g 0 1 + g 0 (-1) - 2 * g 0 0) * y ^ 2 +
      (g 1 0 - g (-1) 0) * x + (g 0 1 - g 0 (-1)) * y + 2 * g 0 0 := by
  simp only [MvPolynomial.eval_eq', Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_sum, ← sum_add_distrib, ← sum_sub_distrib, sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have h := MvPolynomial.le_totalDegree hi
  rw [hf, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at h
  have hx : i 0 ≤ 2 := by omega
  have hy : i 1 ≤ 2 := by omega
  interval_cases i 0 <;> interval_cases i 1 <;> first | omega | ring

lemma coefficients (hf : ∀ x y : ℤ, ∃ m : ℕ, evalAt f x y = (m : ℚ))
    (hd : f.totalDegree = 2) :
    ∃ A B G D E F : ℤ, (A ≠ 0 ∨ B ≠ 0 ∨ G ≠ 0 ∨ D ≠ 0 ∨ E ≠ 0) ∧
      ∀ x y : ℤ, 2 * evalAt f x y =
        ((A * x ^ 2 + B * x * y + G * y ^ 2 + D * x + E * y + F : ℤ) : ℚ) := by
  obtain ⟨a, ha⟩ := hf 1 0
  obtain ⟨b, hb⟩ := hf (-1) 0
  obtain ⟨c, hc⟩ := hf 0 1
  obtain ⟨d, hd'⟩ := hf 0 (-1)
  obtain ⟨e, he⟩ := hf 1 1
  obtain ⟨z, hz⟩ := hf 0 0
  simp [evalAt] at ha hb hc hd' he hz
  let A : ℤ := (a : ℤ) + b - 2 * z
  let B : ℤ := 2 * ((e : ℤ) - a - c + z)
  let G : ℤ := (c : ℤ) + d - 2 * z
  let D : ℤ := (a : ℤ) - b
  let E : ℤ := (c : ℤ) - d
  have h (x y : ℚ) : 2 * MvPolynomial.eval ![x, y] f =
      A * x ^ 2 + B * x * y + G * y ^ 2 + D * x + E * y + 2 * z := by
    simpa [A, B, G, D, E, ha, hb, hc, hd', he, hz] using interpolate hd x y
  refine ⟨A, B, G, D, E, 2 * z, ?_, fun x y => ?_⟩
  · by_contra! h0
    obtain ⟨hA, hB, hG, hD, hE⟩ := h0
    have eq : f = MvPolynomial.C (z : ℚ) := by
      apply MvPolynomial.funext
      intro w
      have hw : ![w 0, w 1] = w := by ext i; fin_cases i <;> rfl
      have ht := h (w 0) (w 1)
      rw [hw, hA, hB, hG, hD, hE] at ht
      rw [MvPolynomial.eval_C]
      simp at ht
      linarith
    rw [eq, MvPolynomial.totalDegree_C] at hd
    contradiction
  · unfold evalAt
    push_cast
    exact h _ _

lemma leading {a b c : ℤ} (h : ∀ t : ℤ, 0 ≤ a * t ^ 2 + b * t + c) :
    0 < a ∨ (a = 0 ∧ b = 0) := by
  have hc := h 0
  simp at hc
  have hp := h (c + 1)
  have hn := h (-(c + 1))
  rcases lt_trichotomy a 0 with ha | ha | ha
  · have he := mul_le_mul_of_nonneg_right (show a ≤ -1 by omega) (sq_nonneg (c + 1))
    nlinarith
  · right
    refine ⟨ha, ?_⟩
    rw [ha] at hp hn
    by_contra hb
    rcases lt_or_gt_of_ne hb with e | e
    · nlinarith [mul_le_mul_of_nonneg_right (show b ≤ -1 by omega) (by omega : 0 ≤ c + 1)]
    · nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ b by omega) (by omega : 0 ≤ c + 1)]
  · exact .inl ha

lemma transform (hf : ∀ x y : ℤ, ∃ m : ℕ, evalAt f x y = (m : ℚ))
    (hd : f.totalDegree = 2) :
    ∃ (K L : ℤ) (d : ℕ), 0 < K ∧ 0 < d ∧
      ∀ m : ℕ, (∃ x y : ℤ, evalAt f x y = (m : ℚ)) →
        ∃ u v : ℤ, K * m + L = u ^ 2 + d * v ^ 2 := by
  obtain ⟨A, B, G, D, E, F, hne, h⟩ := coefficients hf hd
  let Q (x y : ℤ) := A * x ^ 2 + B * x * y + G * y ^ 2 + D * x + E * y + F
  have eq (x y : ℤ) (m : ℕ) (hm : evalAt f x y = (m : ℚ)) : Q x y = 2 * m := by
    have e := h x y
    rw [hm] at e
    unfold Q
    exact_mod_cast e.symm
  have pos (x y : ℤ) : 0 ≤ Q x y := by
    obtain ⟨m, hm⟩ := hf x y
    rw [eq x y m hm]
    positivity
  rcases leading (a := A) (b := D) (c := F) (fun t => by simpa [Q] using pos t 0)
      with hA | ⟨hA, hD⟩
  · let r := 4 * A * G - B ^ 2
    let s := 2 * A * E - B * D
    -- Along (-Bt, 2At) the first square is constant.
    have line (t : ℤ) : 0 ≤ (A * r) * t ^ 2 + s * t + F := by
      convert pos (-B * t) (2 * A * t) using 1
      unfold Q r s
      ring
    rcases leading line with hr | ⟨hr, hs⟩
    · have hr' : 0 < r := pos_of_mul_pos_right hr hA.le
      refine ⟨8 * A * r, s ^ 2 - r * (4 * A * F - D ^ 2), r.toNat, by positivity, by omega, ?_⟩
      rintro m ⟨x, y, hm⟩
      refine ⟨r * y + s, 2 * A * x + B * y + D, ?_⟩
      rw [Int.toNat_of_nonneg hr'.le]
      calc
        _ = 4 * A * r * Q x y + (s ^ 2 - r * (4 * A * F - D ^ 2)) := by rw [eq x y m hm]; ring
        _ = _ := by unfold Q r s; ring
    · have hr' := (mul_eq_zero.mp hr).resolve_left hA.ne'
      refine ⟨8 * A, D ^ 2 - 4 * A * F, 1, by positivity, by decide, ?_⟩
      rintro m ⟨x, y, hm⟩
      refine ⟨2 * A * x + B * y + D, 0, ?_⟩
      calc
        _ = 4 * A * Q x y + (D ^ 2 - 4 * A * F) := by rw [eq x y m hm]; ring
        _ = (2 * A * x + B * y + D) ^ 2 + r * y ^ 2 + 2 * s * y := by unfold Q r s; ring
        _ = _ := by simp [hr', hs]
  · have hB : B = 0 := by
      have hl := leading (a := 0) (b := B) (c := G + E + F) (fun t => by
        convert pos t 1 using 1
        unfold Q
        rw [hA, hD]
        ring)
      omega
    have hG : 0 < G := by
      have hl := leading (a := G) (b := E) (c := F) (fun t => by simpa [Q] using pos 0 t)
      omega
    refine ⟨8 * G, E ^ 2 - 4 * G * F, 1, by positivity, by decide, ?_⟩
    rintro m ⟨x, y, hm⟩
    refine ⟨2 * G * y + E, 0, ?_⟩
    calc
      _ = 4 * G * Q x y + (E ^ 2 - 4 * G * F) := by rw [eq x y m hm]; ring
      _ = _ := by unfold Q; rw [hA, hB, hD]; ring

-- The affine map into the cover is injective on attained values.
lemma compare_count {K L : ℤ} (hK : 0 < K) (hd : 0 < d)
    (he : ∀ m : ℕ, (∃ x y : ℤ, evalAt f x y = (m : ℚ)) →
      ∃ u v : ℤ, K * m + L = u ^ 2 + d * v ^ 2) {n : ℕ} (hn : 1 ≤ n) :
    valueCount f n ≤ (cover d ((K.toNat + L.toNat) * n)).card := by
  let V := {m : ℕ // m ≤ n ∧ ∃ x y : ℤ, evalAt f x y = (m : ℚ)}
  let g (m : V) := (K * m.val + L).toNat
  have eg (m : V) : (g m : ℤ) = K * m.val + L := by
    apply Int.toNat_of_nonneg
    obtain ⟨u, v, h⟩ := he m.val m.property.2
    rw [h]
    positivity
  have mem (m : V) : g m ∈ cover d ((K.toNat + L.toNat) * n) := by
    obtain ⟨u, v, h⟩ := he m.val m.property.2
    refine in_cover hd ?_ u v ((eg m).trans h)
    have h₁ := mul_le_mul_of_nonneg_left
      (Int.ofNat_le.mpr m.property.1) hK.le
    have h₂ := Nat.le_mul_of_pos_right L.toNat hn
    rw [add_mul]
    apply Int.ofNat_le.mp
    rw [eg, Int.natCast_add, Int.natCast_mul, Int.toNat_of_nonneg hK.le]
    omega
  let j : V → ↥(cover d ((K.toNat + L.toNat) * n)) := fun m => ⟨g m, mem m⟩
  have inj : Function.Injective j := by
    intro a b hab
    have e : g a = g b := congrArg Subtype.val hab
    have e' := congrArg (Nat.cast : ℕ → ℤ) e
    rw [eg, eg] at e'
    exact Subtype.ext (Int.ofNat_inj.mp (mul_left_cancel₀ hK.ne' (add_right_cancel e')))
  simpa only [valueCount, V, Nat.card_eq_fintype_card, Fintype.card_coe] using
    Nat.card_le_card_of_injective j inj

end QuadraticCount
end

open QuadraticCount Filter

theorem OMA.solution : OMA.R_mo_45511_R1.H2 := by
  intro f hf hdeg
  obtain ⟨K, L, d, hK, hd, he⟩ := transform hf hdeg
  let R := K.toNat + L.toNat
  have hR : 0 < R := by unfold R; omega
  refine Asymptotics.IsBigO.of_bound ((bound d * (2 * d).divisors.card + 1) * R) ?_
  have ht : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, ht.eventually (eventually_ge_atTop 1)] with n hn hl
  change 1 ≤ Real.log n at hl
  have hp : 0 < Real.log n := by linarith
  have hlog : Real.log n ≤ Real.log (↑(R * n : ℕ)) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_mul_of_pos_left n hR)
  have hcard : (OMA.S_mo_45511.valueCount f n : ℝ) ≤ (cover d (R * n)).card := by
    exact_mod_cast compare_count hK hd he hn
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity),
    ← mul_div_assoc, le_div_iff₀ (Real.sqrt_pos.mpr hp)]
  apply (mul_le_mul hcard (Real.sqrt_le_sqrt hlog) (by positivity) (by positivity)).trans
  apply (cover_bound hd (hl.trans hlog)).trans_eq
  rw [Nat.cast_mul, mul_assoc]
