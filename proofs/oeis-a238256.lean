import OMAStatements.S_oeis_a238256

namespace OMA.A238256P
open OMA.S_oeis_a238256 Finset

def Integ (r : ℕ) (y : ℚ) : Prop := ¬ r ∣ y.den

lemma integ_add {r : ℕ} (hr : r.Prime) {x y : ℚ} (hx : Integ r x) (hy : Integ r y) :
    Integ r (x + y) := fun h =>
  ((Nat.Prime.dvd_mul hr).1 (h.trans (Rat.add_den_dvd x y))).elim hx hy

lemma integ_mul {r : ℕ} (hr : r.Prime) {x y : ℚ} (hx : Integ r x) (hy : Integ r y) :
    Integ r (x * y) := fun h =>
  ((Nat.Prime.dvd_mul hr).1 (h.trans (Rat.mul_den_dvd x y))).elim hx hy

lemma integ_neg {r : ℕ} {x : ℚ} (hx : Integ r x) : Integ r (-x) := by
  unfold Integ; rwa [Rat.den_neg_eq_den]

lemma integ_sub {r : ℕ} (hr : r.Prime) {x y : ℚ} (hx : Integ r x) (hy : Integ r y) :
    Integ r (x - y) := by
  rw [sub_eq_add_neg]; exact integ_add hr hx (integ_neg hy)

lemma integ_int {r : ℕ} (hr : r.Prime) (z : ℤ) : Integ r (z : ℚ) := by
  unfold Integ; simpa using hr.ne_one

lemma integ_sum {r : ℕ} (hr : r.Prime) {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (h : ∀ i ∈ s, Integ r (f i)) : Integ r (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using integ_int hr 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact integ_add hr (h a (by simp)) (ih fun i hi => h i (by simp [hi]))

lemma den_int_div_prime {r : ℕ} (hr : r.Prime) (c : ℤ) (hc : ¬ (r : ℤ) ∣ c) :
    ((c : ℚ) / r).den = r := by
  have hcop : Nat.Coprime c.natAbs (r : ℤ).natAbs := by
    rw [Int.natAbs_natCast, Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hr]
    intro h; exact hc (Int.natCast_dvd.2 h)
  have := Rat.den_div_eq_of_coprime (a := c) (b := r) (by exact_mod_cast hr.pos) hcop
  exact_mod_cast this

lemma integ_inv_prime {r s : ℕ} (hr : r.Prime) (hs : s.Prime) (hne : s ≠ r) :
    Integ r ((1 : ℚ) / s) := by
  unfold Integ
  have : ((1 : ℚ) / s).den = s := by
    have := den_int_div_prime hs 1 (by
      intro h; exact hs.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h))
    simpa using this
  rw [this]
  intro h
  exact hne ((Nat.prime_dvd_prime_iff_eq hr hs).1 h).symm

lemma T_formula (i j : ℕ) :
    T i j = (-1 : ℚ) ^ i * ∑ k ∈ range (i + 1), (-1 : ℚ) ^ k * (i.choose k : ℚ) * bernoulli' (j + k) := by
  induction i generalizing j with
  | zero => simp [T]
  | succ i ih =>
    rw [T, ih, ih]
    set f : ℕ → ℚ := fun k => bernoulli' (j + k) with hf
    have h1 : ∀ k, bernoulli' (j + 1 + k) = f (k + 1) := fun k => by simp only [hf]; ring_nf
    have h0 : ∀ k, bernoulli' (j + k) = f k := fun k => rfl
    simp only [h1, h0]
    have e1 := Finset.sum_range_succ' (fun k => (-1 : ℚ)^k * ((i+1).choose k : ℚ) * f k) (i+1)
    have e2 := Finset.sum_range_succ' (fun k => (-1 : ℚ)^k * (i.choose k : ℚ) * f k) i
    have e3 := Finset.sum_range_succ (fun k => (-1 : ℚ)^k * (i.choose (k+1) : ℚ) * f (k+1)) i
    simp only [Nat.choose_succ_succ, Nat.cast_add, mul_add, add_mul, Finset.sum_add_distrib,
      Nat.choose_succ_self, Nat.cast_zero, mul_zero, zero_mul, add_zero, Nat.choose_zero_right,
      pow_zero, pow_succ] at e1 e2 e3 ⊢
    rw [e1, e2]
    simp only [Finset.sum_neg_distrib, mul_neg, neg_mul, mul_one] at *
    rw [e3]
    have : ∀ s : ℚ, s = s := fun _ => rfl
    ring

lemma vsc (r : ℕ) (hr : r.Prime) (hr3 : 3 ≤ r) (j : ℕ) (hj : 2 ≤ j) :
    Integ r (bernoulli' j + if (r - 1) ∣ j then (1 : ℚ) / r else 0) := by
  rcases Nat.even_or_odd j with ⟨m, rfl⟩ | hodd
  · obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen m
    have h2 : m + m = 2 * m := by ring
    rw [h2, bernoulli'_eq_bernoulli, Even.neg_one_pow ⟨m, by ring⟩, one_mul]
    have hB : bernoulli (2 * m) = z - ∑ p ∈ range (2 * m + 2) with p.Prime ∧ (p - 1) ∣ 2 * m,
      (1 : ℚ) / p := by rw [hz]; ring
    rw [hB]
    set S := (range (2 * m + 2)).filter (fun p => p.Prime ∧ (p - 1) ∣ 2 * m)
    have hsplit : ∑ p ∈ S, (1 : ℚ) / p = (∑ p ∈ S.filter (· ≠ r), (1 : ℚ) / p) +
        ∑ p ∈ S.filter (fun p => ¬ p ≠ r), (1 : ℚ) / p :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hrest : Integ r (∑ p ∈ S.filter (· ≠ r), (1 : ℚ) / p) := by
      apply integ_sum hr
      intro p hp
      simp only [S, Finset.mem_filter] at hp
      exact integ_inv_prime hr hp.1.2.1 hp.2
    have hlast : ∑ p ∈ S.filter (fun p => ¬ p ≠ r), (1 : ℚ) / p =
        if (r - 1) ∣ 2 * m then (1 : ℚ) / r else 0 := by
      split_ifs with hd
      · have : S.filter (fun p => ¬ p ≠ r) = {r} := by
          ext p; simp only [S, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, not_not]
          constructor
          · intro h; exact h.2
          · rintro rfl
            refine ⟨⟨?_, hr, hd⟩, rfl⟩
            have := Nat.le_of_dvd (by omega) hd; omega
        rw [this, Finset.sum_singleton]
      · rw [Finset.sum_eq_zero]
        intro p hp
        simp only [S, Finset.mem_filter, not_not] at hp
        exact absurd (hp.2 ▸ hp.1.2.2) hd
    rw [hsplit, hlast]
    have : (z : ℚ) - ((∑ p ∈ S.filter (· ≠ r), (1 : ℚ) / p) +
        if (r - 1) ∣ 2 * m then (1 : ℚ) / r else 0) +
        (if (r - 1) ∣ 2 * m then (1 : ℚ) / r else 0) =
        z - ∑ p ∈ S.filter (· ≠ r), (1 : ℚ) / p := by
      ring
    rw [this]
    exact integ_sub hr (integ_int hr z) hrest
  · rw [bernoulli'_eq_zero_of_odd hodd (by omega)]
    have : ¬ (r - 1) ∣ j := by
      intro h
      have h2 : 2 ∣ r - 1 := by
        rcases hr.eq_two_or_odd with h' | h'
        · omega
        · exact Nat.dvd_of_mod_eq_zero (by omega)
      have := Nat.odd_iff.1 hodd
      have := h2.trans h
      omega
    simp only [this, if_false, add_zero]
    simpa using integ_int hr 0


lemma cond_iff {n r k : ℕ} (hn : 3 ≤ n) (hr : n < r) (hk : k ≤ n) :
    (r - 1) ∣ (n - 1 + k) ↔ (r ≤ 2 * n ∧ k = r - n) := by
  constructor
  · rintro ⟨c, hc⟩
    rcases c with _ | _ | c
    · omega
    · omega
    · have : (r - 1) * (c + 1 + 1) ≥ (r - 1) * 2 := Nat.mul_le_mul_left _ (by omega)
      omega
  · rintro ⟨h1, rfl⟩
    exact ⟨1, by omega⟩

lemma key_G (n r : ℕ) (hn : 3 ≤ n) (hr : r.Prime) (hr3 : 3 ≤ r) (hnr : n < r) :
    Integ r (T n (n - 1) + (((-1 : ℤ) ^ n * (if r ≤ 2 * n then (-1 : ℤ) ^ (r - n) *
      (n.choose (r - n) : ℤ) else 0) : ℤ) : ℚ) / r) := by
  rw [T_formula]
  set e : ℕ → ℚ := fun k => if (r - 1) ∣ (n - 1 + k) then (1 : ℚ) / r else 0 with he
  have hsum : (∑ k ∈ range (n + 1), (-1 : ℚ) ^ k * (n.choose k : ℚ) * e k) =
      (((if r ≤ 2 * n then (-1 : ℤ) ^ (r - n) * (n.choose (r - n) : ℤ) else 0) : ℤ) : ℚ) / r := by
    have : ∀ k ∈ range (n + 1), (-1 : ℚ) ^ k * (n.choose k : ℚ) * e k =
        if (r ≤ 2 * n ∧ k = r - n) then (-1 : ℚ) ^ k * (n.choose k : ℚ) / r else 0 := by
      intro k hk
      rw [Finset.mem_range] at hk
      simp only [he, cond_iff hn hnr (Nat.lt_succ_iff.1 hk)]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl this]
    split_ifs with h2
    · simp only [h2, true_and]
      rw [Finset.sum_ite_eq' (range (n + 1)) (r - n)]
      rw [if_pos (by rw [Finset.mem_range]; omega)]
      push_cast; ring
    · simp [h2]
  have : (-1 : ℚ) ^ n * ∑ k ∈ range (n + 1), (-1 : ℚ) ^ k * (n.choose k : ℚ) *
      bernoulli' (n - 1 + k) + (((-1 : ℤ) ^ n * (if r ≤ 2 * n then (-1 : ℤ) ^ (r - n) *
      (n.choose (r - n) : ℤ) else 0) : ℤ) : ℚ) / r =
      (-1 : ℚ) ^ n * ∑ k ∈ range (n + 1), (-1 : ℚ) ^ k * (n.choose k : ℚ) *
      (bernoulli' (n - 1 + k) + e k) := by
    simp only [mul_add, Finset.sum_add_distrib, hsum]
    push_cast; ring
  rw [this]
  have hu : ∀ m : ℕ, Integ r ((-1 : ℚ) ^ m) := fun m => by
    simpa using integ_int hr ((-1 : ℤ) ^ m)
  have hc : ∀ m k : ℕ, Integ r ((m.choose k : ℕ) : ℚ) := fun m k => by
    simpa using integ_int hr ((m.choose k : ℕ) : ℤ)
  refine integ_mul hr (hu n) (integ_sum hr _ _ fun k hk => ?_)
  refine integ_mul hr (integ_mul hr (hu k) (hc n k)) ?_
  exact vsc r hr hr3 (n - 1 + k) (by omega)

lemma key_H {r : ℕ} (hr : r.Prime) (x : ℚ) (c : ℤ) (hc : ¬ (r : ℤ) ∣ c)
    (h : Integ r (x + (c : ℚ) / r)) : r ∣ x.den ∧ ¬ r * r ∣ x.den := by
  have hr0 : (r : ℚ) ≠ 0 := by exact_mod_cast hr.ne_zero
  constructor
  · by_contra hx
    have := integ_sub hr h hx
    rw [add_sub_cancel_left] at this
    exact this (by rw [den_int_div_prime hr c hc])
  · intro hd
    have h1 : Integ r ((r : ℚ) * x) := by
      have := integ_sub hr (integ_mul hr (integ_int hr r) h) (integ_int hr c)
      convert this using 1
      push_cast; field_simp; ring
    have h2 : x.den ∣ ((r : ℚ) * x).den * r := by
      have := Rat.mul_den_dvd ((r : ℚ) * x) ((1 : ℚ) / r)
      have e : (r : ℚ) * x * (1 / r) = x := by field_simp
      rw [e] at this
      have e2 : ((1 : ℚ) / r).den = r := by
        have := den_int_div_prime hr 1 (by
          intro h; exact hr.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h))
        simpa using this
      rwa [e2] at this
    exact h1 (Nat.dvd_of_mul_dvd_mul_right hr.pos (hd.trans h2))

section RealPart
open Real

theorem real_ineq2 {x : ℝ} (x_large : (512 : ℝ) ≤ x) :
    x * (2 * x) * (2 * x) ^ √(2 * x) * 4 ^ (2 * x / 3) ≤ 4 ^ x := by
  let f : ℝ → ℝ := fun x => log x + log (2 * x) + √(2 * x) * log (2 * x) - log 4 / 3 * x
  have hf' : ∀ x, 0 < x → 0 < x * (2 * x) * (2 * x) ^ √(2 * x) / 4 ^ (x / 3) := fun x h =>
    div_pos (mul_pos (mul_pos h (mul_pos two_pos h)) (rpow_pos_of_pos (mul_pos two_pos h) _))
      (rpow_pos_of_pos four_pos _)
  have hf : ∀ x, 0 < x → f x = log (x * (2 * x) * (2 * x) ^ √(2 * x) / 4 ^ (x / 3)) := by
    intro x h5
    have h6 := mul_pos (zero_lt_two' ℝ) h5
    have h7 := rpow_pos_of_pos h6 (√(2 * x))
    rw [log_div (mul_pos (mul_pos h5 h6) h7).ne' (rpow_pos_of_pos four_pos _).ne',
      log_mul (mul_pos h5 h6).ne' h7.ne', log_mul h5.ne' h6.ne',
      log_rpow h6, log_rpow zero_lt_four, ← mul_div_right_comm, ← mul_div, mul_comm x]
  have h5 : 0 < x := lt_of_lt_of_le (by norm_num1) x_large
  rw [← div_le_one (rpow_pos_of_pos four_pos x), ← div_div_eq_mul_div, ← rpow_sub four_pos, ←
    mul_div 2 x, mul_div_left_comm, ← mul_one_sub, (by norm_num1 : (1 : ℝ) - 2 / 3 = 1 / 3),
    mul_one_div, ← log_nonpos_iff (hf' x h5).le, ← hf x h5]
  have hlog : ConcaveOn ℝ (Set.Ioi 0.5) log :=
    strictConcaveOn_log_Ioi.concaveOn.subset (Set.Ioi_subset_Ioi (by norm_num)) (convex_Ioi 0.5)
  have h : ConcaveOn ℝ (Set.Ioi 0.5) f := by
    apply ConcaveOn.sub
    · apply ConcaveOn.add
      · apply ConcaveOn.add hlog
        have : ConcaveOn ℝ (Set.Ioi 0.5) (fun x : ℝ => log x + log 2) := hlog.add_const (log 2)
        refine this.congr ?_
        intro y hy
        simp only [Set.mem_Ioi] at hy
        show log y + log 2 = log (2 * y)
        rw [log_mul (by norm_num) (by linarith), add_comm]
      convert!
        ((strictConcaveOn_sqrt_mul_log_Ioi.concaveOn.comp_linearMap ((2 : ℝ) • LinearMap.id)))
        using 1
      ext x
      simp only [Set.mem_Ioi, Set.mem_preimage, LinearMap.smul_apply,
        LinearMap.id_coe, id_eq, smul_eq_mul]
      rw [← mul_lt_mul_iff_right₀ (two_pos)]
      norm_num1
      rfl
    apply ConvexOn.smul
    · refine div_nonneg (log_nonneg (by norm_num1)) (by norm_num1)
    · exact convexOn_id (convex_Ioi (0.5 : ℝ))
  suffices ∃ x1 x2, 0.5 < x1 ∧ x1 < x2 ∧ x2 ≤ x ∧ 0 ≤ f x1 ∧ f x2 ≤ 0 by
    obtain ⟨x1, x2, h1, h2, h0, h3, h4⟩ := this
    exact (h.right_le_of_le_left'' h1 ((h1.trans h2).trans_le h0) h2 h0 (h4.trans h3)).trans h4
  refine ⟨18, 512, by norm_num1, by norm_num1, x_large, ?_, ?_⟩
  · have : √(2 * 18 : ℝ) = 6 := (sqrt_eq_iff_mul_self_eq_of_pos (by norm_num1)).mpr (by norm_num1)
    rw [hf _ (by norm_num1), log_nonneg_iff (by positivity), this, one_le_div (by norm_num1)]
    norm_num1
  · have : √(2 * 512) = 32 :=
      (sqrt_eq_iff_mul_self_eq_of_pos (by norm_num1)).mpr (by norm_num1)
    rw [hf _ (by norm_num1), log_nonpos_iff (hf' _ (by norm_num1)).le, this,
        div_le_one (by positivity)]
    conv in 32 => rw [← Nat.cast_ofNat]
    rw [rpow_natCast]
    calc _ ≤ (4:ℝ)^(170:ℕ) := by norm_num
      _ = (4:ℝ)^((170:ℕ):ℝ) := (rpow_natCast _ _).symm
      _ ≤ _ := rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)

end RealPart

section NatPart
open Nat

theorem nat_ineq2 {n : ℕ} (n_large : 512 ≤ n) :
    n * (2 * n) * (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) ≤ 4 ^ n := by
  rw [← @cast_le ℝ]
  simp only [cast_mul, cast_pow, ← Real.rpow_natCast, cast_ofNat]
  refine _root_.trans ?_ (real_ineq2 (by exact_mod_cast n_large))
  gcongr
  · have n2_pos : 0 < 2 * n := by positivity
    exact mod_cast n2_pos
  · exact_mod_cast Real.nat_sqrt_le_real_sqrt
  · norm_num1
  · exact cast_div_le.trans (by norm_cast)

theorem small_prod_le (n : ℕ) (n_pos : 0 < n) :
    ∏ x ∈ Finset.range (2 * n / 3 + 1), x ^ n.centralBinom.factorization x ≤
      (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) := by
  have n2_pos : 1 ≤ 2 * n := mul_pos (zero_lt_two' ℕ) n_pos
  let S := {p ∈ Finset.range (2 * n / 3 + 1) | Nat.Prime p}
  let f x := x ^ n.centralBinom.factorization x
  have : ∏ x ∈ S, f x = ∏ x ∈ Finset.range (2 * n / 3 + 1), f x := by
    refine Finset.prod_filter_of_ne fun p _ h => ?_
    contrapose h; dsimp only [f]
    rw [factorization_eq_zero_of_not_prime n.centralBinom h, _root_.pow_zero]
  change ∏ x ∈ Finset.range (2 * n / 3 + 1), f x ≤ _
  rw [← this, ← Finset.prod_filter_mul_prod_filter_not S (· ≤ Nat.sqrt (2 * n))]
  apply mul_le_mul'
  · refine (Finset.prod_le_prod' fun p _ => (?_ : f p ≤ 2 * n)).trans ?_
    · exact pow_factorization_choose_le (mul_pos two_pos n_pos)
    have : (Finset.Icc 1 (Nat.sqrt (2 * n))).card = Nat.sqrt (2 * n) := by rw [card_Icc, Nat.add_sub_cancel]
    rw [Finset.prod_const]
    refine pow_right_mono₀ n2_pos ((Finset.card_le_card fun x hx => ?_).trans this.le)
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.1 h1).2.one_lt.le, h2⟩
  · refine le_trans ?_ (primorial_le_four_pow (2 * n / 3))
    refine (Finset.prod_le_prod' fun p hp => (?_ : f p ≤ p)).trans ?_
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
      refine (pow_right_mono₀ (Finset.mem_filter.1 h1).2.one_lt.le ?_).trans (pow_one p).le
      exact Nat.factorization_choose_le_one (sqrt_lt'.mp <| not_le.1 h2)
    refine Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _) ?_
    exact fun p hp _ => (Finset.mem_filter.1 hp).2.one_lt.le

theorem cb_le (n : ℕ) (n_large : 2 < n) (p0 : ℕ) (hp0 : n < p0) (hp0' : p0 ≤ 2 * n)
    (h : ∀ p : ℕ, p.Prime → n < p → p ≤ 2 * n → p = p0) :
    centralBinom n ≤ (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) * (2 * n) := by
  have n_pos : 0 < n := by omega
  let f x := x ^ n.centralBinom.factorization x
  have hsub : Finset.range (2 * n / 3 + 1) ∪ {p0} ⊆ Finset.range (2 * n + 1) := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton] at hx ⊢
    omega
  have e : centralBinom n = ∏ x ∈ Finset.range (2 * n / 3 + 1) ∪ {p0}, f x := by
    rw [← n.prod_pow_factorization_centralBinom]
    symm
    apply Finset.prod_subset hsub
    intro x hx h2x
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton, not_or] at hx h2x
    by_cases hxp : x.Prime
    · by_cases hxn : x ≤ n
      · dsimp only [f]
        rw [factorization_centralBinom_of_two_mul_self_lt_three_mul n_large hxn (by omega),
          Nat.pow_zero]
      · exact absurd (h x hxp (by omega) (by omega)) h2x.2
    · dsimp only [f]
      rw [factorization_eq_zero_of_not_prime n.centralBinom hxp, Nat.pow_zero]
  rw [e, Finset.prod_union (by simp; omega), Finset.prod_singleton]
  exact mul_le_mul' (small_prod_le n n_pos) (pow_factorization_choose_le (by omega))

theorem two_primes_eventually (n : ℕ) (n_large : 512 ≤ n) :
    ∃ q p : ℕ, q.Prime ∧ p.Prime ∧ n < q ∧ q < p ∧ p ≤ 2 * n := by
  obtain ⟨p0, hp0, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  by_contra hcon
  have h : ∀ p : ℕ, p.Prime → n < p → p ≤ 2 * n → p = p0 := by
    intro p hp hnp hp2
    rcases lt_trichotomy p p0 with hlt | heq | hgt
    · exact absurd ⟨p, p0, hp, hp0, hnp, hlt, h2⟩ hcon
    · exact heq
    · exact absurd ⟨p0, p, hp0, hp, h1, hgt, hp2⟩ hcon
  have hb := cb_le n (by omega) p0 h1 h2 h
  have h4 : 4 ^ n < n * n.centralBinom :=
    Nat.four_pow_lt_mul_centralBinom n (le_trans (by norm_num1) n_large)
  have h5 := nat_ineq2 n_large
  have : n * n.centralBinom ≤ n * ((2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) * (2 * n)) :=
    Nat.mul_le_mul_left _ hb
  have e : n * ((2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) * (2 * n)) =
    n * (2 * n) * (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) := by ring
  omega

theorem two_primes_step {n : ℕ} (a b c : ℕ) (hb : b.Prime) (hc : c.Prime) (hbc : b < c)
    (hca : c ≤ 2 * a)
    (H : n < a → ∃ q p : ℕ, q.Prime ∧ p.Prime ∧ n < q ∧ q < p ∧ p ≤ 2 * n) (hn : n < b) :
    ∃ q p : ℕ, q.Prime ∧ p.Prime ∧ n < q ∧ q < p ∧ p ≤ 2 * n := by
  by_cases h : n < a
  · exact H h
  · exact ⟨b, c, hb, hc, hn, hbc, by omega⟩

theorem two_primes (n : ℕ) (hn : 6 ≤ n) :
    ∃ q p : ℕ, q.Prime ∧ p.Prime ∧ n < q ∧ q < p ∧ p ≤ 2 * n := by
  rcases le_or_gt 512 n with h | h
  · exact two_primes_eventually n h
  refine two_primes_step 317 547 631 (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ (by omega)
  intro h
  refine two_primes_step 277 317 547 (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ h
  intro h
  refine two_primes_step 163 277 317 (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ h
  intro h
  refine two_primes_step 139 163 277 (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ h
  intro h
  refine two_primes_step 83 139 163 (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ h
  intro h
  refine two_primes_step 73 83 139 (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ h
  intro h
  refine two_primes_step 43 73 83 (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ h
  intro h
  refine two_primes_step 37 43 73 (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ h
  intro h
  refine two_primes_step 23 37 43 (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ h
  intro h
  refine two_primes_step 19 23 37 (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ h
  intro h
  refine two_primes_step 13 19 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ h
  intro h
  refine two_primes_step 11 13 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ h
  intro h
  refine two_primes_step 7 11 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ h
  intro h
  exact ⟨7, 11, by norm_num, by norm_num, by omega, by norm_num, by omega⟩

end NatPart

lemma A060308_spec (k : ℕ) (hk : 1 ≤ k) : (A060308 k).Prime ∧ A060308 k ≤ 2 * k ∧
    ∀ s, s.Prime → s ≤ 2 * k → s ≤ A060308 k := by
  have hne : {p : ℕ | p.Prime ∧ p ≤ 2 * k}.Nonempty := ⟨2, Nat.prime_two, by omega⟩
  have hbdd : BddAbove {p : ℕ | p.Prime ∧ p ≤ 2 * k} := ⟨2 * k, fun p hp => hp.2⟩
  have := Nat.sSup_mem hne hbdd
  exact ⟨this.1, this.2, fun s hs hs2 => le_csSup hbdd ⟨hs, hs2⟩⟩

lemma image_eq (n : ℕ) (hn : 1 ≤ n) :
    (Icc 1 n).image A060308 = (range (2 * n + 1)).filter Nat.Prime := by
  ext s
  simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨k, ⟨hk1, hkn⟩, rfl⟩
    obtain ⟨h1, h2, _⟩ := A060308_spec k hk1
    exact ⟨by omega, h1⟩
  · rintro ⟨hs, hsp⟩
    have h2 := hsp.two_le
    have hs' := hsp.eq_two_or_odd
    refine ⟨(s + 1) / 2, ⟨by omega, by omega⟩, ?_⟩
    obtain ⟨h1, h2, h3⟩ := A060308_spec ((s + 1) / 2) (by omega)
    have := h3 s hsp (by omega)
    have := h1.eq_two_or_odd
    omega

lemma a_eq (n : ℕ) (hn : 1 ≤ n) : a n = noncomposite (Nat.count Nat.Prime (2 * n + 1)) := by
  unfold a; rw [image_eq n hn, Nat.count_eq_card_filter_range]

lemma gr {S : Set ℕ} {m : ℕ} (h1 : m ∈ S) (h2 : ∀ x ∈ S, x ≤ m) : sSup S = m :=
  IsGreatest.csSup_eq ⟨h1, h2⟩

lemma not_dvd_coef (n r : ℕ) (hr : r.Prime) (hnr : n < r) (h2 : r ≤ 2 * n) :
    ¬ (r : ℤ) ∣ (-1 : ℤ) ^ n * ((-1 : ℤ) ^ (r - n) * (n.choose (r - n) : ℤ)) := by
  rw [← mul_assoc, IsUnit.dvd_mul_left ((isUnit_one.neg.pow _).mul (isUnit_one.neg.pow _))]
  rw [Int.natCast_dvd_natCast]
  intro h
  have e := Nat.choose_mul_factorial_mul_factorial (show r - n ≤ n by omega)
  have : r ∣ n.factorial := by
    rw [← e]; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right h _) _
  have := (Nat.Prime.dvd_factorial hr).1 this
  omega

theorem core (n : ℕ) (hn : 3 ≤ n) (q p : ℕ) (hq : q.Prime) (hp : p.Prime) (hnq : n < q)
    (hqp : q < p) (hp2 : p ≤ 2 * n) (hmax : ∀ s, s.Prime → s ≤ 2 * n → s = p ∨ s ≤ q) :
    a n = sSup {d : ℕ | d ∣ A238691 (n - 1) ∧ (d = 1 ∨ d.Prime)} := by
  -- left side
  have hcount : Nat.count Nat.Prime (2 * n + 1) = Nat.count Nat.Prime q + 2 := by
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    have : (range (2 * n + 1)).filter Nat.Prime =
        insert p (insert q ((range q).filter Nat.Prime)) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
      constructor
      · rintro ⟨hs, hsp⟩
        rcases hmax s hsp (by omega) with h | h
        · exact Or.inl h
        · rcases Nat.lt_or_ge s q with h' | h'
          · exact Or.inr (Or.inr ⟨h', hsp⟩)
          · exact Or.inr (Or.inl (by omega))
      · rintro (rfl | rfl | ⟨h1, h2⟩)
        · exact ⟨by omega, hp⟩
        · exact ⟨by omega, hq⟩
        · exact ⟨by omega, h2⟩
    rw [this, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem]
    · simp
    · simp [Finset.mem_filter, Finset.mem_range]; omega
  have hL : a n = q := by
    rw [a_eq n (by omega), hcount]
    unfold noncomposite
    rw [if_neg (by omega), show Nat.count Nat.Prime q + 2 - 2 = Nat.count Nat.Prime q by omega]
    exact Nat.nth_count hq
  rw [hL]
  -- right side
  set x := T n (n - 1) with hx
  have hA190 : A190339 (n - 1) = x.den := by
    unfold A190339; rw [Nat.sub_add_cancel (by omega)]
  have hbig : ∀ r, r.Prime → 2 * n < r → ¬ r ∣ x.den := by
    intro r hr hr2
    have := key_G n r hn hr (by omega) (by omega)
    rw [if_neg (by omega)] at this
    simp only [mul_zero, Int.cast_zero, zero_div, add_zero] at this
    exact this
  have hmid : ∀ r, r.Prime → n < r → r ≤ 2 * n → r ∣ x.den ∧ ¬ r * r ∣ x.den := by
    intro r hr hnr hr2
    have G := key_G n r hn hr (by omega) hnr
    rw [if_pos hr2] at G
    exact key_H hr _ _ (not_dvd_coef n r hr hnr hr2) G
  obtain ⟨hpD, hppD⟩ := hmid p hp (by omega) hp2
  obtain ⟨hqD, -⟩ := hmid q hq hnq (by omega)
  have hA224 : A224911 (n - 1) = p := by
    unfold A224911; rw [hA190]
    refine gr ⟨hp, hpD⟩ ?_
    rintro r ⟨hr, hrD⟩
    by_cases h : r ≤ 2 * n
    · rcases hmax r hr h with h' | h' <;> omega
    · exact absurd hrD (hbig r hr (by omega))
  have hA238 : A238691 (n - 1) = x.den / p := by
    unfold A238691; rw [hA190, hA224]
  rw [hA238]
  symm
  refine gr ⟨?_, Or.inr hq⟩ ?_
  · apply Nat.dvd_div_of_mul_dvd
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes hp hq).2 (by omega)) hpD hqD
  · rintro d ⟨hd, hd1 | hdp⟩
    · subst hd1; exact hq.one_lt.le
    · have hdD : d ∣ x.den := hd.trans (Nat.div_dvd_of_dvd hpD)
      by_cases h : d ≤ 2 * n
      · rcases hmax d hdp h with h' | h'
        · subst h'; exact absurd (Nat.mul_dvd_of_dvd_div hpD hd) hppD
        · exact h'
      · exact absurd hdD (hbig d hdp (by omega))

lemma den_of (c : ℤ) (D : ℕ) (hD : 0 < D) (hcop : Nat.Coprime c.natAbs D) :
    ((c : ℚ) / (D : ℚ)).den = D := by
  have := Rat.den_div_eq_of_coprime (a := c) (b := D) (by exact_mod_cast hD) (by simpa using hcop)
  exact_mod_cast this

lemma small (n D p m : ℕ) (c : ℤ) (hn : 1 ≤ n) (hT : T n (n - 1) = (c : ℚ) / (D : ℚ))
    (hD : 0 < D) (hcop : Nat.Coprime c.natAbs D)
    (hp : sSup {r : ℕ | r.Prime ∧ r ∣ D} = p)
    (hm : sSup {d : ℕ | d ∣ D / p ∧ (d = 1 ∨ d.Prime)} = m) :
    sSup {d : ℕ | d ∣ A238691 (n - 1) ∧ (d = 1 ∨ d.Prime)} = m := by
  have hA190 : A190339 (n - 1) = D := by
    unfold A190339; rw [Nat.sub_add_cancel hn, hT, den_of c D hD hcop]
  unfold A238691 A224911; rw [hA190, hp, hm]

lemma b6 : bernoulli' 6 = 1 / 42 := by
  rw [bernoulli'_def]
  simp [Finset.sum_range_succ, bernoulli'_zero, bernoulli'_one, bernoulli'_two, bernoulli'_three,
    bernoulli'_four, bernoulli'_eq_zero_of_odd (show Odd 5 by decide) (by norm_num)]
  norm_num [Nat.choose]

lemma b8 : bernoulli' 8 = -1 / 30 := by
  rw [bernoulli'_def]
  simp [Finset.sum_range_succ, bernoulli'_zero, bernoulli'_one, bernoulli'_two, bernoulli'_three,
    bernoulli'_four, b6, bernoulli'_eq_zero_of_odd (show Odd 5 by decide) (by norm_num),
    bernoulli'_eq_zero_of_odd (show Odd 7 by decide) (by norm_num)]
  norm_num [Nat.choose]

lemma divs_bound {D m : ℕ} (L : Finset ℕ) (hL : Nat.divisors D = L) (hD : D ≠ 0)
    (h : ∀ d ∈ L, d = 1 ∨ d.Prime → d ≤ m) :
    ∀ d, d ∣ D → (d = 1 ∨ d.Prime) → d ≤ m := by
  intro d hd h1
  have : d ∈ Nat.divisors D := Nat.mem_divisors.2 ⟨hd, hD⟩
  rw [hL] at this
  exact h d this h1

theorem main_proof : ∀ n : ℕ, 1 ≤ n →
    a n = sSup {d : ℕ | d ∣ A238691 (n - 1) ∧ (d = 1 ∨ d.Prime)} := by
  intro n hn
  by_cases h6 : 6 ≤ n
  · obtain ⟨q0, p0, hq0, hp0, h1, h2, h3⟩ := two_primes n h6
    set p := Nat.findGreatest Nat.Prime (2 * n) with hpdef
    set q := Nat.findGreatest Nat.Prime (p - 1) with hqdef
    have hp0le : p0 ≤ p := Nat.le_findGreatest h3 hp0
    have hpP : p.Prime := Nat.findGreatest_spec h3 hp0
    have hp2 : p ≤ 2 * n := Nat.findGreatest_le _
    have hq0le : q0 ≤ q := Nat.le_findGreatest (by omega) hq0
    have hqP : q.Prime := Nat.findGreatest_spec (show q0 ≤ p - 1 by omega) hq0
    have hqp : q ≤ p - 1 := Nat.findGreatest_le _
    refine core n (by omega) q p hqP hpP (by omega) (by omega) hp2 ?_
    intro s hs hs2
    have hsp : s ≤ p := Nat.le_findGreatest hs2 hs
    rcases Nat.eq_or_lt_of_le hsp with h | h
    · exact Or.inl h
    · exact Or.inr (Nat.le_findGreatest (by omega) hs)
  · have : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl
    · rw [a_eq 1 le_rfl, show Nat.count Nat.Prime (2 * 1 + 1) = 1 by decide]
      rw [small 1 2 2 1 (-1) le_rfl (by rw [T_formula]; simp [Finset.sum_range_succ]; norm_num)
        (by norm_num) (by decide)]
      · simp [noncomposite]
      · refine gr ⟨Nat.prime_two, dvd_rfl⟩ ?_
        rintro d ⟨hd, hdd⟩; exact Nat.le_of_dvd (by norm_num) hdd
      · refine gr ⟨dvd_rfl, Or.inl rfl⟩ ?_
        rintro d ⟨hd, -⟩; exact Nat.le_of_dvd (by norm_num) hd
    · rw [a_eq 2 (by norm_num), show Nat.count Nat.Prime (2 * 2 + 1) = 2 by decide]
      rw [small 2 6 3 2 1 (by norm_num) (by
          rw [T_formula]; simp [Finset.sum_range_succ, bernoulli'_three]; norm_num [Nat.choose])
        (by norm_num) (by decide)]
      · simp [noncomposite]
      · refine gr ⟨Nat.prime_three, by norm_num⟩ ?_
        rintro d ⟨hd, hdd⟩
        refine divs_bound {1, 2, 3, 6} (by decide) (by norm_num) ?_ d hdd (Or.inr hd)
        intro d hd' h1; simp at hd'; rcases hd' with h | h | h | h <;> subst h <;>
          first | omega | (rcases h1 with h1 | h1 <;> norm_num at h1)
      · refine gr ⟨by norm_num, Or.inr Nat.prime_two⟩ ?_
        rintro d ⟨hd, -⟩; exact Nat.le_of_dvd (by norm_num) hd
    · rw [a_eq 3 (by norm_num), show Nat.count Nat.Prime (2 * 3 + 1) = 3 by decide]
      rw [small 3 15 5 3 (-1) (by norm_num) (by
          rw [T_formula]
          simp [Finset.sum_range_succ, bernoulli'_three, bernoulli'_four,
            bernoulli'_eq_zero_of_odd (show Odd 5 by decide) (by norm_num)]
          norm_num [Nat.choose])
        (by norm_num) (by decide)]
      · simp [noncomposite]
      · refine gr ⟨Nat.prime_five, by norm_num⟩ ?_
        rintro d ⟨hd, hdd⟩
        refine divs_bound {1, 3, 5, 15} (by decide) (by norm_num) ?_ d hdd (Or.inr hd)
        intro d hd' h1; simp at hd'; rcases hd' with h | h | h | h <;> subst h <;>
          first | omega | (rcases h1 with h1 | h1 <;> norm_num at h1)
      · refine gr ⟨by norm_num, Or.inr Nat.prime_three⟩ ?_
        rintro d ⟨hd, -⟩; exact Nat.le_of_dvd (by norm_num) hd
    · refine core 4 (by norm_num) 5 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) ?_
      intro s hs hs2
      by_contra hc
      have : s = 6 ∨ s = 8 := by omega
      rcases this with rfl | rfl <;> norm_num at hs
    · rw [a_eq 5 (by norm_num), show Nat.count Nat.Prime (2 * 5 + 1) = 4 by decide]
      rw [small 5 105 7 5 (-4) (by norm_num) (by
          rw [T_formula]
          simp [Finset.sum_range_succ, bernoulli'_four, b6, b8,
            bernoulli'_eq_zero_of_odd (show Odd 5 by decide) (by norm_num),
            bernoulli'_eq_zero_of_odd (show Odd 7 by decide) (by norm_num),
            bernoulli'_eq_zero_of_odd (show Odd 9 by decide) (by norm_num)]
          norm_num [Nat.choose])
        (by norm_num) (by decide)]
      · simp [noncomposite]
      · refine gr ⟨by norm_num, by norm_num⟩ ?_
        rintro d ⟨hd, hdd⟩
        refine divs_bound {1, 3, 5, 7, 15, 21, 35, 105} (by decide) (by norm_num) ?_ d hdd
          (Or.inr hd)
        intro d hd' h1; simp at hd'
        rcases hd' with h | h | h | h | h | h | h | h <;> subst h <;>
          first | omega | (rcases h1 with h1 | h1 <;> norm_num at h1)
      · refine gr ⟨by norm_num, Or.inr Nat.prime_five⟩ ?_
        rintro d ⟨hd, hdd⟩
        refine divs_bound (D := 15) {1, 3, 5, 15} (by decide) (by norm_num) ?_ d
          (by norm_num at hd; exact hd) hdd
        intro d hd' h1; simp at hd'; rcases hd' with h | h | h | h <;> subst h <;>
          first | omega | (rcases h1 with h1 | h1 <;> norm_num at h1)

end OMA.A238256P

theorem OMA.solution : type_of% @OMA.S_oeis_a238256.main := by
  exact OMA.A238256P.main_proof
