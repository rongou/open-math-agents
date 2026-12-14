import OMAReductions.R_oeis_a093811_R1_H2_R1

/- For Garry Taulu (@garrytaulu) with OpenAI Codex throughout.
   Target by @IbnouT. Sequence by Jason Earls. Conjectures by M. F. Hasler.
   Substantial reuse of @seionwon's proof of oeis-a093811.R1.H4.R2.H1
   (blob 268c02f032a0be8e0a7ab77db9d9355b620bda6a). The digit lemmas, tail
   argument and division into two cases below come from that proof.
   Here the constants are explicit, the score is charged at the exact
   decimal boundary and the exceptional pairs are excluded. -/
namespace A093811.Window

open Finset Filter OMA.S_oeis_a093811

private def dp (m : ℕ) : ℕ := (Nat.digits 10 m).prod

private noncomputable def fp (m : ℕ) : ℝ :=
  ((Nat.digits 10 m).map (fun d : ℕ => (9 - (d : ℝ)) / 9)).prod

private noncomputable def scoreFn (A b : ℕ) : ℝ :=
  ∑ q ∈ (A.gcd b).divisors,
    ((dp (A / q - 1) : ℕ) : ℝ) / (A : ℝ) ^ Real.logb 10 9 * fp (b / q - 1)

/-! ### Part 1: Elementary bounds for digit products and nine-complement products -/

private lemma dp_zero : dp 0 = 1 := by
  simp [dp]

private lemma fp_zero : fp 0 = 1 := by
  simp [fp]

private lemma dp_pos_rec {m : ℕ} (hm : 0 < m) : dp m = (m % 10) * dp (m / 10) := by
  dsimp only [dp]
  rw [Nat.digits_of_two_le_of_pos (by decide : 2 ≤ 10) hm, List.prod_cons]

private lemma dp_le_nine_mul_div (m : ℕ) : dp m ≤ 9 * dp (m / 10) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · decide
  · rw [dp_pos_rec hm]
    exact Nat.mul_le_mul_right _ (by omega)

private lemma dp_le_mul_pow (w m : ℕ) : dp m ≤ 9 ^ w * dp (m / 10 ^ w) := by
  induction w generalizing m with
  | zero => simp
  | succ w ih =>
    calc
      dp m ≤ 9 * dp (m / 10) := dp_le_nine_mul_div m
      _ ≤ 9 * (9 ^ w * dp ((m / 10) / 10 ^ w)) := Nat.mul_le_mul_left 9 (ih _)
      _ = 9 ^ (w + 1) * dp (m / 10 ^ (w + 1)) := by
        rw [Nat.div_div_eq_div_mul, pow_succ, pow_succ]; ring_nf

private lemma dp_le_pow_of_lt {L m : ℕ} (hm : m < 10 ^ L) : dp m ≤ 9 ^ L := by
  have h1 := dp_le_mul_pow L m
  rw [Nat.div_eq_of_lt hm, dp_zero, mul_one] at h1
  exact h1

private lemma mod_ten_pow_succ (m k : ℕ) :
    m % 10 ^ (k + 1) = m % 10 + 10 * ((m / 10) % 10 ^ k) := by
  have h1 : m = m % 10 + 10 * (m / 10) := (Nat.mod_add_div m 10).symm
  have h2 : m / 10 = (m / 10) % 10 ^ k + 10 ^ k * ((m / 10) / 10 ^ k) :=
    (Nat.mod_add_div (m / 10) (10 ^ k)).symm
  have hlt : m % 10 + 10 * ((m / 10) % 10 ^ k) < 10 ^ (k + 1) := by
    have hlt1 : m % 10 < 10 := Nat.mod_lt m (by decide)
    have hlt2 : (m / 10) % 10 ^ k < 10 ^ k := Nat.mod_lt _ (by positivity)
    rw [pow_succ']
    omega
  have heq : m = (m % 10 + 10 * ((m / 10) % 10 ^ k)) + 10 ^ (k + 1) * ((m / 10) / 10 ^ k) := by
    calc
      m = m % 10 + 10 * ((m / 10) % 10 ^ k + 10 ^ k * ((m / 10) / 10 ^ k)) := by
        conv_lhs => rw [h1, h2]
      _ = (m % 10 + 10 * ((m / 10) % 10 ^ k)) + 10 ^ (k + 1) * ((m / 10) / 10 ^ k) := by
        rw [pow_succ']; ring
  conv_lhs => rw [heq]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

private lemma dp_le_block_lt_nines_succ (k : ℕ) :
    ∀ m : ℕ, m % 10 ^ (k + 1) < 10 ^ (k + 1) - 1 →
      9 * dp m ≤ 8 * 9 ^ (k + 1) * dp (m / 10 ^ (k + 1)) := by
  induction k with
  | zero =>
    intro m hmod
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [dp_zero]
    · rw [dp_pos_rec hm]
      have hd : m % 10 ≤ 8 := by simp at hmod; omega
      have hmul : (m % 10) * dp (m / 10) ≤ 8 * dp (m / 10) := Nat.mul_le_mul_right _ hd
      have h9 := Nat.mul_le_mul_left 9 hmul
      calc
        9 * (m % 10 * dp (m / 10)) ≤ 9 * (8 * dp (m / 10)) := h9
        _ = 8 * 9 ^ 1 * dp (m / 10 ^ 1) := by simp [pow_one]; ring
  | succ k ih =>
    intro m hmod
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [dp_zero, Nat.zero_div, mul_one]
      have hpos : 1 ≤ 9 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
      have : 9 ^ (k + 2) = 9 * 9 ^ (k + 1) := by rw [pow_succ]; ring
      omega
    · rw [dp_pos_rec hm]
      by_cases h9d : m % 10 ≤ 8
      · have hsub := dp_le_mul_pow (k + 1) (m / 10)
        rw [Nat.div_div_eq_div_mul, ← pow_succ'] at hsub
        have hstep : (m % 10) * dp (m / 10) ≤ 8 * (9 ^ (k + 1) * dp (m / 10 ^ (k + 2))) :=
          Nat.mul_le_mul h9d hsub
        have hmul := Nat.mul_le_mul_left 9 hstep
        calc
          9 * ((m % 10) * dp (m / 10)) ≤ 9 * (8 * (9 ^ (k + 1) * dp (m / 10 ^ (k + 2)))) := hmul
          _ = 8 * 9 ^ (k + 2) * dp (m / 10 ^ (k + 2)) := by rw [pow_succ]; ring
      · have hd9 : m % 10 = 9 := by have := Nat.mod_lt m (by decide : 0 < 10); omega
        have hmod' : (m / 10) % 10 ^ (k + 1) < 10 ^ (k + 1) - 1 := by
          rw [mod_ten_pow_succ, hd9] at hmod
          have hpow : 10 ^ (k + 2) = 10 * 10 ^ (k + 1) := by rw [pow_succ']
          have hpos : 1 ≤ 10 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
          omega
        have hsub := ih (m / 10) hmod'
        rw [Nat.div_div_eq_div_mul, ← pow_succ'] at hsub
        rw [hd9]
        calc
          9 * (9 * dp (m / 10)) = 9 * (9 * dp (m / 10)) := rfl
          _ ≤ 9 * (8 * 9 ^ (k + 1) * dp (m / 10 ^ (k + 2))) := Nat.mul_le_mul_left 9 hsub
          _ = 8 * 9 ^ (k + 2) * dp (m / 10 ^ (k + 2)) := by rw [pow_succ]; ring

private lemma dp_le_block_lt_nines {w : ℕ} (hw : 1 ≤ w) (m : ℕ)
    (hmod : m % 10 ^ w < 10 ^ w - 1) :
    9 * dp m ≤ 8 * 9 ^ w * dp (m / 10 ^ w) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : w ≠ 0)
  exact dp_le_block_lt_nines_succ k m hmod

private lemma dp_blocks_bound {w : ℕ} (hw : 1 ≤ w) (t : ℕ) (m : ℕ)
    (hblocks : ∀ i < t, (m / 10 ^ (i * w)) % 10 ^ w < 10 ^ w - 1) :
    9 ^ t * dp m ≤ 8 ^ t * 9 ^ (t * w) * dp (m / 10 ^ (t * w)) := by
  induction t generalizing m with
  | zero => simp
  | succ t ih =>
    have h0 : m % 10 ^ w < 10 ^ w - 1 := by
      have := hblocks 0 (Nat.succ_pos t)
      simpa using this
    have hfirst := dp_le_block_lt_nines hw m h0
    have hrest : ∀ i < t, ((m / 10 ^ w) / 10 ^ (i * w)) % 10 ^ w < 10 ^ w - 1 := by
      intro i hi
      rw [Nat.div_div_eq_div_mul, ← pow_add, show w + i * w = (i + 1) * w by ring]
      exact hblocks (i + 1) (Nat.succ_lt_succ hi)
    have hih := ih (m / 10 ^ w) hrest
    rw [Nat.div_div_eq_div_mul, ← pow_add, show w + t * w = (t + 1) * w by ring] at hih
    calc
      9 ^ (t + 1) * dp m = 9 ^ t * (9 * dp m) := by rw [pow_succ]; ring
      _ ≤ 9 ^ t * (8 * 9 ^ w * dp (m / 10 ^ w)) := Nat.mul_le_mul_left _ hfirst
      _ = 8 * 9 ^ w * (9 ^ t * dp (m / 10 ^ w)) := by ring
      _ ≤ 8 * 9 ^ w * (8 ^ t * 9 ^ (t * w) * dp (m / 10 ^ ((t + 1) * w))) :=
        Nat.mul_le_mul_left _ hih
      _ = 8 ^ (t + 1) * 9 ^ ((t + 1) * w) * dp (m / 10 ^ ((t + 1) * w)) := by
        rw [pow_succ (8 : ℕ), show (t + 1) * w = w + t * w by ring, pow_add]; ring

private lemma dp_window_blocks_bound {d L r w t : ℕ} (hd : d < 10 ^ L) (hw : 1 ≤ w)
    (hfit : r + t * w ≤ L)
    (hblocks : ∀ i < t, (d / 10 ^ (r + i * w)) % 10 ^ w < 10 ^ w - 1) :
    ((dp d : ℕ) : ℝ) ≤ (8 / 9 : ℝ) ^ t * (9 : ℝ) ^ L := by
  have h1 : dp d ≤ 9 ^ r * dp (d / 10 ^ r) := dp_le_mul_pow r d
  have hblocks' : ∀ i < t, ((d / 10 ^ r) / 10 ^ (i * w)) % 10 ^ w < 10 ^ w - 1 := by
    intro i hi
    rw [Nat.div_div_eq_div_mul, ← pow_add]
    exact hblocks i hi
  have h2 := dp_blocks_bound hw t (d / 10 ^ r) hblocks'
  rw [Nat.div_div_eq_div_mul, ← pow_add] at h2
  have hlt : d / 10 ^ (r + t * w) < 10 ^ (L - (r + t * w)) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity : 0 < 10 ^ (r + t * w)), ← pow_add,
      Nat.sub_add_cancel hfit]
    exact hd
  have h3 : dp (d / 10 ^ (r + t * w)) ≤ 9 ^ (L - (r + t * w)) := dp_le_pow_of_lt hlt
  have hnat : 9 ^ t * dp d ≤ 8 ^ t * 9 ^ L := by
    calc
      9 ^ t * dp d ≤ 9 ^ t * (9 ^ r * dp (d / 10 ^ r)) := Nat.mul_le_mul_left _ h1
      _ = 9 ^ r * (9 ^ t * dp (d / 10 ^ r)) := by ring
      _ ≤ 9 ^ r * (8 ^ t * 9 ^ (t * w) * dp (d / 10 ^ (r + t * w))) := Nat.mul_le_mul_left _ h2
      _ ≤ 9 ^ r * (8 ^ t * 9 ^ (t * w) * 9 ^ (L - (r + t * w))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h3)
      _ = 8 ^ t * (9 ^ r * 9 ^ (t * w) * 9 ^ (L - (r + t * w))) := by ring
      _ = 8 ^ t * 9 ^ L := by
        rw [← pow_add, ← pow_add, Nat.add_sub_of_le hfit]
  have hreal : (9 : ℝ) ^ t * (dp d : ℝ) ≤ (8 : ℝ) ^ t * (9 : ℝ) ^ L := by
    exact_mod_cast hnat
  have hpos : (0 : ℝ) < (9 : ℝ) ^ t := by positivity
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ hpos]
  linarith

private lemma fp_nonneg (m : ℕ) : 0 ≤ fp m := by
  dsimp only [fp]
  apply List.prod_nonneg
  intro x hx
  rcases List.mem_map.mp hx with ⟨d, hd, rfl⟩
  have hdlt : d < 10 := Nat.digits_lt_base (by decide) hd
  have hdle : (d : ℝ) ≤ 9 := by exact_mod_cast (show d ≤ 9 by omega)
  linarith

private lemma scoreFn_nonneg (A b : ℕ) : 0 ≤ scoreFn A b := by
  dsimp only [scoreFn]
  apply Finset.sum_nonneg
  intro q _
  have hfp := fp_nonneg (b / q - 1)
  have hdiv : 0 ≤ ((dp (A / q - 1) : ℕ) : ℝ) / (A : ℝ) ^ Real.logb 10 9 := by positivity
  exact mul_nonneg hdiv hfp

private lemma fp_step (c : ℕ) :
    fp c = ((9 - ((c % 10 : ℕ) : ℝ)) / 9) * fp (c / 10) := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · norm_num [fp_zero]
  · dsimp only [fp]
    rw [Nat.digits_of_two_le_of_pos (by decide : 2 ≤ 10) hc, List.map_cons, List.prod_cons]

private lemma dp_ten_mul_add_nine (a : ℕ) : dp (10 * a + 9) = 9 * dp a := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · decide
  · dsimp only [dp]
    rw [Nat.add_comm, Nat.digits_add 10 (by decide) 9 a (by decide) (Or.inr ha.ne'), List.prod_cons]

private lemma dp_complement_pos (k : ℕ) :
    ∀ x c : ℕ, 0 < x → c < 10 ^ k →
      ((dp (x * 10 ^ k + (10 ^ k - 1 - c)) : ℕ) : ℝ) =
        ((dp x : ℕ) : ℝ) * (9 : ℝ) ^ k * fp c := by
  induction k with
  | zero =>
    intro x c _ hc
    have hc0 : c = 0 := by omega
    subst hc0
    simp [fp_zero]
  | succ k ih =>
    intro x c hx hc
    have hcq : c / 10 < 10 ^ k := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 10)]
      simpa [pow_succ] using hc
    have hcr : c % 10 < 10 := Nat.mod_lt c (by decide)
    have hpow : 10 ^ (k + 1) = 10 * 10 ^ k := by rw [pow_succ']
    have h10k : 1 ≤ 10 ^ k := Nat.one_le_pow _ _ (by decide)
    let M : ℕ := x * 10 ^ k + (10 ^ k - 1 - c / 10)
    have hMpos : 0 < M := by
      have : 0 < x * 10 ^ k := Nat.mul_pos hx (by positivity)
      omega
    have hdecomp : x * 10 ^ (k + 1) + (10 ^ (k + 1) - 1 - c) = 10 * M + (9 - c % 10) := by
      have hdivmod : c = 10 * (c / 10) + c % 10 := (Nat.div_add_mod c 10).symm
      dsimp only [M]
      rw [hpow, show x * (10 * 10 ^ k) = 10 * (x * 10 ^ k) by ring]
      omega
    have hdpM : dp (10 * M + (9 - c % 10)) = (9 - c % 10) * dp M := by
      dsimp only [dp]
      rw [Nat.add_comm, Nat.digits_add 10 (by decide) (9 - c % 10) M (by omega) (Or.inr hMpos.ne'),
        List.prod_cons]
    rw [hdecomp, hdpM, Nat.cast_mul, ih x (c / 10) hx hcq, fp_step c]
    have hcast : ((9 - c % 10 : ℕ) : ℝ) = 9 - ((c % 10 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : c % 10 ≤ 9)]
      norm_num
    rw [hcast, pow_succ]
    ring

private lemma dp_complement_exact {a c k : ℕ} (hc : c < 10 ^ k) :
    ((dp (a * 10 ^ (k + 1) + (10 ^ (k + 1) - 1 - c)) : ℕ) : ℝ) =
      ((dp a : ℕ) : ℝ) * (9 : ℝ) ^ (k + 1) * fp c := by
  have h10k : 1 ≤ 10 ^ k := Nat.one_le_pow _ _ (by decide)
  have hrew : a * 10 ^ (k + 1) + (10 ^ (k + 1) - 1 - c) =
      (10 * a + 9) * 10 ^ k + (10 ^ k - 1 - c) := by
    have hpow : 10 ^ (k + 1) = 10 * 10 ^ k := by rw [pow_succ']
    rw [hpow, show (10 * a + 9) * 10 ^ k = a * (10 * 10 ^ k) + 9 * 10 ^ k by ring]
    omega
  rw [hrew, dp_complement_pos k (10 * a + 9) c (by omega) hc, dp_ten_mul_add_nine a, Nat.cast_mul]
  rw [pow_succ]
  push_cast
  ring

/-! ### Part 2: Large-cofactor tail bound (decade-band method) -/

private def dpMass (size : ℕ) : ℕ := ∑ v ∈ Finset.range size, dp v

private def cofBand (n decade : ℕ) : Finset ℕ :=
  n.divisors.filter fun d => 10 ^ decade ≤ n / d ∧ n / d < 10 ^ (decade + 1)

private lemma dp_block_mass (head : ℕ) (hp : 0 < head) :
    (∑ digit ∈ Finset.range 10, dp (10 * head + digit)) = 45 * dp head := by
  calc
    (∑ digit ∈ Finset.range 10, dp (10 * head + digit))
        = ∑ digit ∈ Finset.range 10, digit * dp head := by
      apply Finset.sum_congr rfl
      intro digit hd
      dsimp only [dp]
      rw [Nat.add_comm, Nat.digits_add 10 (by decide) digit head (Finset.mem_range.mp hd)
        (Or.inr hp.ne'), List.prod_cons]
    _ = (∑ digit ∈ Finset.range 10, digit) * dp head := (Finset.sum_mul ..).symm
    _ = 45 * dp head := by norm_num [Finset.sum_range_succ]

private lemma dpMass_ten (size : ℕ) (hs : 0 < size) :
    dpMass (10 * size) = 45 * dpMass size + 1 := by
  induction size with
  | zero => omega
  | succ size ih =>
    cases size with
    | zero => decide
    | succ prev =>
      have hi := ih (Nat.succ_pos prev)
      dsimp only [dpMass] at hi ⊢
      rw [show 10 * (prev + 1 + 1) = 10 * (prev + 1) + 10 by ring, Finset.sum_range_add,
        dp_block_mass _ (Nat.succ_pos prev), hi, Finset.sum_range_succ (f := dp) (prev + 1)]
      ring

private lemma dpMass_power (width : ℕ) : 44 * dpMass (10 ^ width) + 1 = 45 ^ (width + 1) := by
  induction width with
  | zero => decide
  | succ width ih =>
    rw [pow_succ (10 : ℕ), Nat.mul_comm (10 ^ width) 10, dpMass_ten _ (by positivity),
      pow_succ (45 : ℕ)]
    omega

private lemma divisor_separation {n d1 d2 q1 q2 ceil step : ℕ}
    (h1 : d1 * q1 = n) (h2 : d2 * q2 = n) (hq1 : 0 < q1)
    (hlt : d1 < d2) (hc1 : q1 ≤ ceil) (hc2 : q2 ≤ ceil)
    (hstep : step * (ceil * ceil) ≤ n) : d1 + step ≤ d2 := by
  have hrev : q2 < q1 := by
    by_contra! hn
    have hmul := Nat.mul_lt_mul_of_pos_right hlt hq1
    have hle := Nat.mul_le_mul_left d2 hn
    omega
  obtain ⟨gap, he⟩ := Nat.exists_eq_add_of_le hlt.le
  rw [he] at h2 ⊢
  have hle := Nat.mul_le_mul_left d1 (show q2 + 1 ≤ q1 by omega)
  have hfg : d1 ≤ gap * q2 := by nlinarith only [hle, h1, h2]
  have hbound : n ≤ gap * (ceil * ceil) := calc
    n = d1 * q1 := h1.symm
    _ ≤ (gap * q2) * q1 := Nat.mul_le_mul_right _ hfg
    _ ≤ (gap * ceil) * ceil := Nat.mul_le_mul (Nat.mul_le_mul_left gap hc2) hc1
    _ = gap * (ceil * ceil) := by ring
  have hg : step ≤ gap := by
    by_contra! bad
    have hcp : 0 < ceil := by omega
    have := Nat.mul_lt_mul_of_pos_right bad (show 0 < ceil * ceil by positivity)
    omega
  omega

private lemma cofBand_prefix_mass {n decade tail width : ℕ}
    (hsize : n < 10 ^ (tail + width) * 10 ^ decade)
    (hsep : tail = 0 ∨ 10 ^ tail * (10 ^ (decade + 1) * 10 ^ (decade + 1)) ≤ n) :
    (∑ d ∈ cofBand n decade, dp d) ≤ 9 ^ tail * dpMass (10 ^ width) := by
  let pref := fun d : ℕ => d / 10 ^ tail
  have facts : ∀ {d}, d ∈ cofBand n decade →
      d * (n / d) = n ∧ 10 ^ decade ≤ n / d ∧ n / d < 10 ^ (decade + 1) := by
    intro d hd
    obtain ⟨hm, hl, hh⟩ := Finset.mem_filter.mp hd
    exact ⟨Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hm), hl, hh⟩
  have hrange : (cofBand n decade).image pref ⊆ Finset.range (10 ^ width) := by
    intro blk hb
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨he, hlo, _⟩ := facts hd
    apply Finset.mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < (10 : ℕ) ^ tail)).mpr
    by_contra! hbad
    have hh := Nat.mul_le_mul hbad hlo
    rw [he] at hh
    rw [pow_add, Nat.mul_comm (10 ^ tail) (10 ^ width)] at hsize
    omega
  have strictly : ∀ {d1 d2}, d1 ∈ cofBand n decade → d2 ∈ cofBand n decade →
      d1 < d2 → pref d1 < pref d2 := by
    intro d1 d2 h1 h2 hlt
    rcases hsep with rfl | hspacing
    · simpa [pref] using hlt
    · obtain ⟨he1, hl1, hh1⟩ := facts h1
      obtain ⟨he2, _, hh2⟩ := facts h2
      have hpos : 0 < n / d1 := lt_of_lt_of_le (by positivity : 0 < (10 : ℕ) ^ decade) hl1
      have hg := divisor_separation he1 he2 hpos hlt hh1.le hh2.le hspacing
      have he := Nat.div_le_div_right (c := 10 ^ tail) hg
      rw [Nat.add_div_right _ (by positivity)] at he
      exact he
  have hinj : Set.InjOn pref (↑(cofBand n decade) : Set ℕ) := by
    intro d1 h1 d2 h2 he
    rcases lt_trichotomy d1 d2 with hlt | hsame | hgt
    · exact ((strictly h1 h2 hlt).ne he).elim
    · exact hsame
    · exact ((strictly h2 h1 hgt).ne he.symm).elim
  calc
    (∑ d ∈ cofBand n decade, dp d)
        ≤ ∑ d ∈ cofBand n decade, 9 ^ tail * dp (pref d) :=
      Finset.sum_le_sum fun d _ => dp_le_mul_pow tail d
    _ = 9 ^ tail * ∑ d ∈ cofBand n decade, dp (pref d) := (Finset.mul_sum ..).symm
    _ = 9 ^ tail * ∑ blk ∈ (cofBand n decade).image pref, dp blk := by rw [Finset.sum_image hinj]
    _ ≤ 9 ^ tail * dpMass (10 ^ width) := Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset hrange)

private lemma cofBand_geometric {n width : ℕ} (hlo : 10 ^ (width - 1) ≤ n)
    (hhi : n < 10 ^ width) (decade : ℕ) :
    44 * 9 ^ decade * (∑ d ∈ cofBand n decade, dp d) ≤ 5625 * 5 ^ decade * 9 ^ width := by
  have scale_mass : ∀ {tail w : ℕ},
      (∑ d ∈ cofBand n decade, dp d) ≤ 9 ^ tail * dpMass (10 ^ w) →
      44 * 9 ^ decade * (∑ d ∈ cofBand n decade, dp d) ≤ 9 ^ decade * 9 ^ tail * 45 ^ (w + 1) := by
    intro tail w hb
    have hm := dpMass_power w
    calc
      44 * 9 ^ decade * (∑ d ∈ cofBand n decade, dp d)
          ≤ 44 * 9 ^ decade * (9 ^ tail * dpMass (10 ^ w)) := Nat.mul_le_mul_left _ hb
      _ = 9 ^ decade * 9 ^ tail * (44 * dpMass (10 ^ w)) := by ring
      _ ≤ 9 ^ decade * 9 ^ tail * 45 ^ (w + 1) := Nat.mul_le_mul_left _ (by omega)
  by_cases hwide : 2 * decade + 3 ≤ width
  · obtain ⟨tail, ht⟩ := Nat.exists_eq_add_of_le hwide
    have size : n < 10 ^ (tail + (decade + 3)) * 10 ^ decade := by
      rw [← pow_add, show tail + (decade + 3) + decade = width by omega]; exact hhi
    have sep : 10 ^ tail * (10 ^ (decade + 1) * 10 ^ (decade + 1)) ≤ n := by
      rw [← pow_add, ← pow_add, show tail + (decade + 1 + (decade + 1)) = width - 1 by omega]
      exact hlo
    calc
      44 * 9 ^ decade * (∑ d ∈ cofBand n decade, dp d)
          ≤ 9 ^ decade * 9 ^ tail * 45 ^ (decade + 3 + 1) :=
        scale_mass (cofBand_prefix_mass size (Or.inr sep))
      _ = 5625 * 5 ^ decade * 9 ^ width := by
        rw [show width = decade + decade + tail + 3 by omega, show (45 : ℕ) = 5 * 9 by decide]
        simp only [pow_add, mul_pow]; ring
  · by_cases hj : decade ≤ width
    · obtain ⟨extra, he⟩ := Nat.exists_eq_add_of_le hj
      have size : n < 10 ^ (0 + extra) * 10 ^ decade := by
        rw [← pow_add, show 0 + extra + decade = width by omega]; exact hhi
      have hpow : (5 : ℕ) ^ extra ≤ 5 ^ (decade + 3) := Nat.pow_le_pow_right (by decide) (by omega)
      calc
        44 * 9 ^ decade * (∑ d ∈ cofBand n decade, dp d)
            ≤ 9 ^ decade * 9 ^ 0 * 45 ^ (extra + 1) :=
          scale_mass (cofBand_prefix_mass size (Or.inl rfl))
        _ = 45 * 5 ^ extra * 9 ^ width := by
          rw [he, show (45 : ℕ) = 5 * 9 by decide]; simp only [pow_add, mul_pow]; ring
        _ ≤ 45 * 5 ^ (decade + 3) * 9 ^ width := by gcongr
        _ = 5625 * 5 ^ decade * 9 ^ width := by rw [pow_add]; ring
    · have hemp : cofBand n decade = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro d hd
        have hq := (Finset.mem_filter.mp hd).2.1
        have hbig : (10 : ℕ) ^ width ≤ 10 ^ decade := Nat.pow_le_pow_right (by decide) (by omega)
        have hsmall := Nat.div_le_self n d
        omega
      simp [hemp]

private lemma cofTail_bound {n width : ℕ} (hlo : 10 ^ (width - 1) ≤ n)
    (hhi : n < 10 ^ width) (cut : ℕ) :
    176 * 9 ^ cut * (∑ d ∈ n.divisors.filter (fun d => 10 ^ cut ≤ n / d), dp d) ≤
      50625 * 5 ^ cut * 9 ^ width := by
  let tailW := fun k : ℕ => ∑ d ∈ n.divisors.filter (fun d => 10 ^ k ≤ n / d), dp d
  have tail_split : ∀ k, tailW k = (∑ d ∈ cofBand n k, dp d) + tailW (k + 1) := by
    intro k
    let rem := n.divisors.filter (fun d => 10 ^ k ≤ n / d)
    have hlt : rem.filter (fun d => n / d < 10 ^ (k + 1)) = cofBand n k := by
      ext d; simp [rem, cofBand, and_assoc]
    have hge : rem.filter (fun d => ¬ n / d < 10 ^ (k + 1)) =
        n.divisors.filter (fun d => 10 ^ (k + 1) ≤ n / d) := by
      have hg : (10 : ℕ) ^ k ≤ 10 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      ext d
      simp only [rem, Finset.mem_filter, not_lt]
      constructor
      · intro h; exact ⟨h.1.1, h.2⟩
      · intro h; exact ⟨⟨h.1, le_trans hg h.2⟩, h.2⟩
    dsimp only [tailW]
    change (∑ d ∈ rem, dp d) = _
    rw [← Finset.sum_filter_add_sum_filter_not rem (fun d => n / d < 10 ^ (k + 1)) dp, hlt, hge]
  have induct : ∀ depth start, width ≤ start + depth →
      176 * 9 ^ start * tailW start ≤ 50625 * 5 ^ start * 9 ^ width := by
    intro depth
    induction depth with
    | zero =>
      intro start hcov
      have hbig : (10 : ℕ) ^ width ≤ 10 ^ start := Nat.pow_le_pow_right (by decide) (by omega)
      have hemp : n.divisors.filter (fun d => 10 ^ start ≤ n / d) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro d hd
        have hlow := (Finset.mem_filter.mp hd).2
        have hup := Nat.div_le_self n d
        omega
      simp [tailW, hemp]
    | succ depth ih =>
      intro start hcov
      have hrest := ih (start + 1) (by omega)
      have hhead := cofBand_geometric hlo hhi start
      rw [pow_succ (9 : ℕ), pow_succ (5 : ℕ)] at hrest
      rw [tail_split start]
      nlinarith only [hhead, hrest]
  exact induct width cut (by omega)

private lemma nine_pow_logb_le_div {n : ℕ} (hn : 0 < n) :
    (9 : ℝ) ^ (Nat.log 10 n + 1) / (9 : ℝ) ^ Real.logb 10 n ≤ 9 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h10 : (10 : ℝ) ^ Nat.log 10 n ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 10 hn.ne'
  have hlog : (Nat.log 10 n : ℝ) ≤ Real.logb 10 (n : ℝ) := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 10) (by positivity) h10
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 10), mul_one] at h
  have h9le : (9 : ℝ) ^ Nat.log 10 n ≤ (9 : ℝ) ^ Real.logb 10 (n : ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 9) hlog
  have hpos1 : (0 : ℝ) < (9 : ℝ) ^ Nat.log 10 n := by positivity
  have hpos2 : (0 : ℝ) < (9 : ℝ) ^ Real.logb 10 (n : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  rw [div_le_iff₀ hpos2, pow_succ]
  nlinarith

private lemma normalized_tail_bound {n cut : ℕ} (hn : 0 < n) :
    ((∑ d ∈ n.divisors.filter (fun d => 10 ^ cut ≤ n / d), dp d : ℕ) : ℝ) /
      (9 : ℝ) ^ Real.logb 10 n ≤ (455625 / 176 : ℝ) * (5 / 9 : ℝ) ^ cut := by
  let L := Nat.log 10 n + 1
  have hlo : 10 ^ (L - 1) ≤ n := Nat.pow_log_le_self 10 hn.ne'
  have hhi : n < 10 ^ L := Nat.lt_pow_succ_log_self (by decide) n
  have hnat := cofTail_bound hlo hhi cut
  have hreal : (176 : ℝ) * (9 : ℝ) ^ cut *
      ((∑ d ∈ n.divisors.filter (fun d => 10 ^ cut ≤ n / d), dp d : ℕ) : ℝ) ≤
      (50625 : ℝ) * (5 : ℝ) ^ cut * (9 : ℝ) ^ L := by
    exact_mod_cast hnat
  have hpos9c : (0 : ℝ) < 176 * (9 : ℝ) ^ cut := by positivity
  have hposS : (0 : ℝ) < (9 : ℝ) ^ Real.logb 10 (n : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have h1 : ((∑ d ∈ n.divisors.filter (fun d => 10 ^ cut ≤ n / d), dp d : ℕ) : ℝ) ≤
      (50625 / 176 : ℝ) * (5 / 9 : ℝ) ^ cut * (9 : ℝ) ^ L := by
    rw [div_pow]
    have : ((∑ d ∈ n.divisors.filter (fun d => 10 ^ cut ≤ n / d), dp d : ℕ) : ℝ) ≤
        ((50625 : ℝ) * (5 : ℝ) ^ cut * (9 : ℝ) ^ L) / (176 * (9 : ℝ) ^ cut) := by
      rw [le_div_iff₀ hpos9c]; linarith
    convert this using 1
    ring
  have hratio := nine_pow_logb_le_div hn
  have hnn : 0 ≤ (50625 / 176 : ℝ) * (5 / 9 : ℝ) ^ cut := by positivity
  calc
    ((∑ d ∈ n.divisors.filter (fun d => 10 ^ cut ≤ n / d), dp d : ℕ) : ℝ) /
        (9 : ℝ) ^ Real.logb 10 (n : ℝ)
        ≤ ((50625 / 176 : ℝ) * (5 / 9 : ℝ) ^ cut * (9 : ℝ) ^ L) /
            (9 : ℝ) ^ Real.logb 10 (n : ℝ) :=
      div_le_div_of_nonneg_right h1 hposS.le
    _ = (50625 / 176 : ℝ) * (5 / 9 : ℝ) ^ cut *
          ((9 : ℝ) ^ L / (9 : ℝ) ^ Real.logb 10 (n : ℝ)) := by ring
    _ ≤ (50625 / 176 : ℝ) * (5 / 9 : ℝ) ^ cut * 9 :=
      mul_le_mul_of_nonneg_left hratio hnn
    _ = (455625 / 176 : ℝ) * (5 / 9 : ℝ) ^ cut := by ring

/-! ### Part 3: Carry-block lemmas and run-of-nines decomposition -/

private lemma nine_block_identity {d j k : ℕ}
    (hblock : (d / 10 ^ j) % 10 ^ k = 10 ^ k - 1) :
    d + (10 ^ j - d % 10 ^ j) = (d / 10 ^ (j + k) + 1) * 10 ^ (j + k) := by
  have h1 : d = (d / 10 ^ j) * 10 ^ j + d % 10 ^ j := by
    rw [Nat.mul_comm]; exact (Nat.div_add_mod d (10 ^ j)).symm
  have h2 : d / 10 ^ j = (d / 10 ^ j / 10 ^ k) * 10 ^ k + (d / 10 ^ j) % 10 ^ k := by
    rw [Nat.mul_comm]; exact (Nat.div_add_mod (d / 10 ^ j) (10 ^ k)).symm
  rw [Nat.div_div_eq_div_mul, ← pow_add, hblock] at h2
  have h10k : 1 ≤ 10 ^ k := Nat.one_le_pow _ _ (by decide)
  have hrem : d % 10 ^ j < 10 ^ j := Nat.mod_lt d (by positivity)
  have hpow : 10 ^ (j + k) = 10 ^ k * 10 ^ j := by rw [pow_add, mul_comm]
  calc
    d + (10 ^ j - d % 10 ^ j)
        = (d / 10 ^ j) * 10 ^ j + d % 10 ^ j + (10 ^ j - d % 10 ^ j) := by rw [← h1]
    _ = (d / 10 ^ j + 1) * 10 ^ j := by rw [Nat.add_mul, one_mul]; omega
    _ = ((d / 10 ^ (j + k) + 1) * 10 ^ k) * 10 ^ j := by
      congr 1; rw [h2, Nat.add_mul, one_mul]; omega
    _ = (d / 10 ^ (j + k) + 1) * 10 ^ (j + k) := by rw [hpow]; ring

private lemma carry_block_nines {n q d H h j : ℕ} (hn : q * d = n)
    (hq1 : 1 ≤ q) (hq2 : q < 10 ^ h) (_hH : 1 ≤ H)
    (hd : (d / 10 ^ j) % 10 ^ (H + h) = 10 ^ (H + h) - 1) :
    (n / 10 ^ (j + h)) % 10 ^ H = 10 ^ H - 1 := by
  have hid := nine_block_identity hd
  set u := d / 10 ^ (j + (H + h))
  set R := q * (10 ^ j - d % 10 ^ j)
  have hrem : d % 10 ^ j < 10 ^ j := Nat.mod_lt d (by positivity)
  have hR1 : 1 ≤ R := Nat.mul_pos hq1 (by omega)
  have hR2 : R < 10 ^ (j + h) := by
    have h1 : 10 ^ j - d % 10 ^ j ≤ 10 ^ j := by omega
    have h2 : R ≤ q * 10 ^ j := Nat.mul_le_mul_left q h1
    have h3 : q * 10 ^ j < 10 ^ h * 10 ^ j := Nat.mul_lt_mul_of_pos_right hq2 (by positivity)
    rw [pow_add, mul_comm (10 ^ j) (10 ^ h)]
    omega
  have hmul : n + R = q * (u + 1) * 10 ^ (j + (H + h)) := by
    have := congrArg (fun x => q * x) hid
    dsimp only [R, u]
    rw [Nat.mul_add, hn, ← mul_assoc] at this
    exact this
  set M := q * (u + 1)
  have hM1 : 1 ≤ M := Nat.mul_pos hq1 (Nat.succ_pos u)
  have h10H : 1 ≤ 10 ^ H := Nat.one_le_pow _ _ (by decide)
  have hpow : 10 ^ (j + (H + h)) = 10 ^ H * 10 ^ (j + h) := by
    rw [← pow_add, show H + (j + h) = j + (H + h) by omega]
  have hdecomp : n = ((M - 1) * 10 ^ H + (10 ^ H - 1)) * 10 ^ (j + h) + (10 ^ (j + h) - R) := by
    have hMexp : M * 10 ^ (j + (H + h)) =
        ((M - 1) * 10 ^ H + (10 ^ H - 1)) * 10 ^ (j + h) + 10 ^ (j + h) := by
      rw [hpow]
      have h1 : (M - 1) * 10 ^ H + (10 ^ H - 1) + 1 = M * 10 ^ H := by
        have hM : M = (M - 1) + 1 := (Nat.sub_add_cancel hM1).symm
        conv_rhs => rw [hM, Nat.add_mul, one_mul]
        omega
      calc
        M * (10 ^ H * 10 ^ (j + h)) = (M * 10 ^ H) * 10 ^ (j + h) := by ring
        _ = ((M - 1) * 10 ^ H + (10 ^ H - 1) + 1) * 10 ^ (j + h) := by rw [← h1]
        _ = ((M - 1) * 10 ^ H + (10 ^ H - 1)) * 10 ^ (j + h) + 10 ^ (j + h) := by ring
    omega
  have hdiv : n / 10 ^ (j + h) = (M - 1) * 10 ^ H + (10 ^ H - 1) := by
    conv_lhs => rw [hdecomp]
    rw [Nat.mul_comm _ (10 ^ (j + h)), Nat.mul_add_div (by positivity : 0 < 10 ^ (j + h)),
      Nat.div_eq_of_lt (by omega : 10 ^ (j + h) - R < 10 ^ (j + h)), add_zero]
  rw [hdiv, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : 10 ^ H - 1 < 10 ^ H)]

private lemma non_dvd_block_lt_nines {n A b q d h r m' j : ℕ}
    (hn : q * d = n) (hAb : n + b = A * 10 ^ m')
    (hq1 : 1 ≤ q) (hq2 : q < 10 ^ h) (hh : 1 ≤ h)
    (hb1 : 1 ≤ b) (hb2 : b ≤ 10 ^ r) (hrj : r ≤ j) (hjm : j + h ≤ m')
    (hndvd : ¬ (q ∣ b)) :
    (d / 10 ^ j) % 10 ^ h < 10 ^ h - 1 := by
  by_contra hge
  have hlt10 : (d / 10 ^ j) % 10 ^ h < 10 ^ h := Nat.mod_lt _ (by positivity)
  have heq : (d / 10 ^ j) % 10 ^ h = 10 ^ h - 1 := by omega
  have hid := nine_block_identity heq
  set R := q * (10 ^ j - d % 10 ^ j)
  set K1 := q * (d / 10 ^ (j + h) + 1)
  set K2 := A * 10 ^ (m' - (j + h))
  have hrem : d % 10 ^ j < 10 ^ j := Nat.mod_lt d (by positivity)
  have hR1 : 1 ≤ R := Nat.mul_pos hq1 (by omega)
  have hR2 : R < 10 ^ (j + h) := by
    have h1 : 10 ^ j - d % 10 ^ j ≤ 10 ^ j := by omega
    have h2 : R ≤ q * 10 ^ j := Nat.mul_le_mul_left q h1
    have h3 : q * 10 ^ j < 10 ^ h * 10 ^ j := Nat.mul_lt_mul_of_pos_right hq2 (by positivity)
    rw [pow_add, mul_comm (10 ^ j) (10 ^ h)]
    omega
  have hb_lt : b < 10 ^ (j + h) := by
    have h1 : 10 ^ r ≤ 10 ^ j := Nat.pow_le_pow_right (by decide) hrj
    have h2 : 10 ^ j < 10 ^ (j + h) := Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  have heq1 : n + R = K1 * 10 ^ (j + h) := by
    have := congrArg (fun x => q * x) hid
    dsimp only [R, K1]
    rw [Nat.mul_add, hn, ← mul_assoc] at this
    exact this
  have heq2 : n + b = K2 * 10 ^ (j + h) := by
    dsimp only [K2]
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hjm]
    exact hAb
  have hKeq : K1 = K2 := by
    rcases lt_trichotomy K1 K2 with hlt | he | hgt
    · have h1 : (K1 + 1) * 10 ^ (j + h) ≤ K2 * 10 ^ (j + h) :=
        Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hlt)
      rw [Nat.add_mul, one_mul, ← heq1, ← heq2] at h1
      omega
    · exact he
    · have h1 : (K2 + 1) * 10 ^ (j + h) ≤ K1 * 10 ^ (j + h) :=
        Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hgt)
      rw [Nat.add_mul, one_mul, ← heq1, ← heq2] at h1
      omega
  have hRb : R = b := by rw [hKeq] at heq1; omega
  exact hndvd ⟨10 ^ j - d % 10 ^ j, hRb.symm⟩

private lemma dvd_of_dvd_mul_ten_pow {q k h m' : ℕ} (hq1 : 1 ≤ q) (hq2 : q < 10 ^ h)
    (hk : 0 < k) (hdvd : q ∣ (k * 10 ^ (4 * h)) * 10 ^ m') :
    q ∣ k * 10 ^ (4 * h) := by
  set A := k * 10 ^ (4 * h)
  have hA0 : A ≠ 0 := by positivity
  have hq0 : q ≠ 0 := by omega
  have h10m : (10 ^ m' : ℕ) ≠ 0 := by positivity
  rw [← Nat.factorization_le_iff_dvd hq0 hA0]
  intro p
  have hle : q.factorization p ≤ (A * 10 ^ m').factorization p :=
    (Nat.factorization_le_iff_dvd hq0 (mul_ne_zero hA0 h10m)).mpr hdvd p
  rw [Nat.factorization_mul hA0 h10m, Finsupp.add_apply] at hle
  by_cases hp : p.Prime
  · by_cases hp2 : p = 2
    · subst hp2
      have h2q : 2 ^ q.factorization 2 ≤ q :=
        Nat.le_of_dvd (by omega) (Nat.ordProj_dvd q 2)
      have h10 : 10 ^ h ≤ 2 ^ (4 * h) := by
        rw [pow_mul]
        exact Nat.pow_le_pow_left (by decide : 10 ≤ 2 ^ 4) h
      have hlt : 2 ^ q.factorization 2 < 2 ^ (4 * h) := lt_of_le_of_lt h2q (lt_of_lt_of_le hq2 h10)
      have hfq : q.factorization 2 < 4 * h := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
      have h2A : 2 ^ (4 * h) ∣ A := by
        dsimp only [A]
        have h210 : 2 ^ (4 * h) ∣ 10 ^ (4 * h) := pow_dvd_pow_of_dvd (by decide) _
        exact dvd_mul_of_dvd_right h210 k
      have h4h : 4 * h ≤ A.factorization 2 :=
        (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hA0).mp h2A
      omega
    · by_cases hp5 : p = 5
      · subst hp5
        have h5q : 5 ^ q.factorization 5 ≤ q :=
          Nat.le_of_dvd (by omega) (Nat.ordProj_dvd q 5)
        have h10 : 10 ^ h ≤ 5 ^ (4 * h) := by
          rw [pow_mul]
          exact Nat.pow_le_pow_left (by decide : 10 ≤ 5 ^ 4) h
        have hlt : 5 ^ q.factorization 5 < 5 ^ (4 * h) :=
          lt_of_le_of_lt h5q (lt_of_lt_of_le hq2 h10)
        have hfq : q.factorization 5 < 4 * h :=
          (Nat.pow_lt_pow_iff_right (by decide : 1 < 5)).mp hlt
        have h5A : 5 ^ (4 * h) ∣ A := by
          dsimp only [A]
          have h510 : 5 ^ (4 * h) ∣ 10 ^ (4 * h) := pow_dvd_pow_of_dvd (by decide) _
          exact dvd_mul_of_dvd_right h510 k
        have h4h : 4 * h ≤ A.factorization 5 :=
          (Nat.Prime.pow_dvd_iff_le_factorization (by decide : Nat.Prime 5) hA0).mp h5A
        omega
      · have hnd10 : ¬ (p ∣ 10) := by
          intro h10
          have h10eq : (10 : ℕ) = 2 * 5 := by decide
          rw [h10eq] at h10
          rcases hp.dvd_mul.mp h10 with h2 | h5
          · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
          · exact hp5 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp h5)
        have hz : (10 ^ m').factorization p = 0 := by
          rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
            Nat.factorization_eq_zero_of_not_dvd hnd10, mul_zero]
        omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private lemma card_small_cof_le (n h : ℕ) :
    (n.divisors.filter (fun d => n / d < 10 ^ h)).card ≤ 10 ^ h := by
  let S := n.divisors.filter (fun d => n / d < 10 ^ h)
  have hinj : Set.InjOn (fun d => n / d) (↑S : Set ℕ) := by
    intro d1 h1 d2 h2 heq
    dsimp only at heq
    have hm1 := (Finset.mem_filter.mp h1).1
    have hm2 := (Finset.mem_filter.mp h2).1
    have hmul1 : d1 * (n / d1) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hm1)
    have hmul2 : d2 * (n / d2) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hm2)
    have hn0 : n ≠ 0 := (Nat.mem_divisors.mp hm1).2
    have hqpos : 0 < n / d1 :=
      Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.dvd_of_mem_divisors hm1))
        (Nat.pos_of_mem_divisors hm1)
    rw [heq] at hmul1 hqpos
    exact Nat.eq_of_mul_eq_mul_right hqpos (hmul1.trans hmul2.symm)
  have hsub : S.image (fun d => n / d) ⊆ Finset.range (10 ^ h) := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨d, hd, rfl⟩
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hd).2
  calc
    S.card = (S.image (fun d => n / d)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (10 ^ h)).card := Finset.card_le_card hsub
    _ = 10 ^ h := Finset.card_range _

private lemma case_no_nines {n h H T : ℕ} {ε : ℝ}
    (hn : 0 < n) (hh : 1 ≤ h) (hH : 1 ≤ H) (he : 0 < ε)
    (htail : (455625 / 176 : ℝ) * (5 / 9 : ℝ) ^ h ≤ ε / 3)
    (hsmall : (10 ^ h : ℝ) * 9 * (8 / 9 : ℝ) ^ T ≤ ε / 3)
    (hL : T * (H + h) ≤ Nat.log 10 n + 1)
    (hno : ∀ j : ℕ, (n / 10 ^ j) % 10 ^ H ≠ 10 ^ H - 1) :
    (digitProductSum n : ℝ) / (9 : ℝ) ^ Real.logb 10 n ≤ ε := by
  let L := Nat.log 10 n + 1
  have hhi : n < 10 ^ L := Nat.lt_pow_succ_log_self (by decide) n
  let S_tail := n.divisors.filter (fun d => 10 ^ h ≤ n / d)
  let S_small := n.divisors.filter (fun d => n / d < 10 ^ h)
  have hsplit : digitProductSum n = (∑ d ∈ S_small, dp d) + (∑ d ∈ S_tail, dp d) := by
    dsimp only [digitProductSum, dp, S_small, S_tail]
    have hnot : n.divisors.filter (fun d => ¬ n / d < 10 ^ h) =
        n.divisors.filter (fun d => 10 ^ h ≤ n / d) := by
      ext d; simp [not_lt]
    rw [← hnot]
    exact (Finset.sum_filter_add_sum_filter_not n.divisors (fun d => n / d < 10 ^ h) dp).symm
  have hsmall_term : ∀ d ∈ S_small, ((dp d : ℕ) : ℝ) ≤ (8 / 9 : ℝ) ^ T * (9 : ℝ) ^ L := by
    intro d hd
    obtain ⟨hmem, hqlt⟩ := Finset.mem_filter.mp hd
    have hmul : (n / d) * d = n := by
      rw [mul_comm]; exact Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hmem)
    have hqpos : 1 ≤ n / d :=
      Nat.div_pos (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hmem)) (Nat.pos_of_mem_divisors hmem)
    have hdlt : d < 10 ^ L := lt_of_le_of_lt (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hmem)) hhi
    have hblocks : ∀ i < T, (d / 10 ^ (0 + i * (H + h))) % 10 ^ (H + h) < 10 ^ (H + h) - 1 := by
      intro i _
      by_contra hge
      have hlt10 : (d / 10 ^ (0 + i * (H + h))) % 10 ^ (H + h) < 10 ^ (H + h) :=
        Nat.mod_lt _ (by positivity)
      have heq : (d / 10 ^ (0 + i * (H + h))) % 10 ^ (H + h) = 10 ^ (H + h) - 1 := by omega
      exact hno (0 + i * (H + h) + h) (carry_block_nines hmul hqpos hqlt hH heq)
    exact dp_window_blocks_bound hdlt (by omega) (by simpa using hL) hblocks
  have hsmall_sum : ((∑ d ∈ S_small, dp d : ℕ) : ℝ) / (9 : ℝ) ^ Real.logb 10 (n : ℝ) ≤ ε / 3 := by
    have hposS : (0 : ℝ) < (9 : ℝ) ^ Real.logb 10 (n : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    have hsum1 : ((∑ d ∈ S_small, dp d : ℕ) : ℝ) ≤
        (S_small.card : ℝ) * ((8 / 9 : ℝ) ^ T * (9 : ℝ) ^ L) := by
      rw [Nat.cast_sum]
      calc
        ∑ d ∈ S_small, ((dp d : ℕ) : ℝ) ≤ ∑ _d ∈ S_small, ((8 / 9 : ℝ) ^ T * (9 : ℝ) ^ L) :=
          Finset.sum_le_sum hsmall_term
        _ = (S_small.card : ℝ) * ((8 / 9 : ℝ) ^ T * (9 : ℝ) ^ L) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : (S_small.card : ℝ) ≤ (10 ^ h : ℝ) := by
      exact_mod_cast card_small_cof_le n h
    have hsum2 : ((∑ d ∈ S_small, dp d : ℕ) : ℝ) ≤
        (10 ^ h : ℝ) * (8 / 9 : ℝ) ^ T * (9 : ℝ) ^ L := by
      have : (S_small.card : ℝ) * ((8 / 9 : ℝ) ^ T * (9 : ℝ) ^ L) ≤
          (10 ^ h : ℝ) * ((8 / 9 : ℝ) ^ T * (9 : ℝ) ^ L) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      linarith
    have hratio := nine_pow_logb_le_div hn
    calc
      ((∑ d ∈ S_small, dp d : ℕ) : ℝ) / (9 : ℝ) ^ Real.logb 10 (n : ℝ)
          ≤ ((10 ^ h : ℝ) * (8 / 9 : ℝ) ^ T * (9 : ℝ) ^ L) / (9 : ℝ) ^ Real.logb 10 (n : ℝ) :=
        div_le_div_of_nonneg_right hsum2 hposS.le
      _ = (10 ^ h : ℝ) * (8 / 9 : ℝ) ^ T * ((9 : ℝ) ^ L / (9 : ℝ) ^ Real.logb 10 (n : ℝ)) := by
        ring
      _ ≤ (10 ^ h : ℝ) * (8 / 9 : ℝ) ^ T * 9 :=
        mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = (10 ^ h : ℝ) * 9 * (8 / 9 : ℝ) ^ T := by ring
      _ ≤ ε / 3 := hsmall
  have htail_sum : ((∑ d ∈ S_tail, dp d : ℕ) : ℝ) / (9 : ℝ) ^ Real.logb 10 (n : ℝ) ≤ ε / 3 :=
    le_trans (normalized_tail_bound hn) htail
  rw [hsplit, Nat.cast_add, add_div]
  linarith
private lemma case_with_nines {n h H T r : ℕ} {ε : ℝ}
    (hn : 0 < n) (hh : 1 ≤ h) (he : 0 < ε)
    (htail : (455625 / 176 : ℝ) * (5 / 9 : ℝ) ^ h ≤ ε / 3)
    (hsmall : (10 ^ h : ℝ) * 9 * (8 / 9 : ℝ) ^ T ≤ ε / 3)
    (hH1 : 4 * h + 2 ≤ H)
    (hHT : T * h ≤ H - 4 * h)
    (hrun : (n / 10 ^ r) % 10 ^ H = 10 ^ H - 1) :
    ∃ m A b : ℕ, 0 < A ∧ 0 < b ∧ n+b=A*10^m ∧ b≤10^m ∧ m≤Nat.log 10 n+1 ∧
      (digitProductSum n : ℝ) ≤
        (A : ℝ)^Real.logb 10 9 * scoreFn A b * 9^m + ε * 9^Real.logb 10 n := by
  let L := Nat.log 10 n + 1
  have hhi : n < 10 ^ L := Nat.lt_pow_succ_log_self (by decide) n
  let s := 4 * h
  let m := r + H
  let m' := r + (H - s)
  let k := n / 10 ^ m + 1
  let A := k * 10 ^ s
  let b := 10 ^ r - n % 10 ^ r
  have hApos : 0 < A := by positivity
  have hrem : n % 10 ^ r < 10 ^ r := Nat.mod_lt n (by positivity)
  have hbpos : 0 < b := by dsimp only [b]; omega
  have hble : b ≤ 10 ^ r := by dsimp only [b]; omega
  have hAb : n + b = A * 10 ^ m' := by
    have hid := nine_block_identity hrun
    have hm'eq : s + m' = m := by dsimp only [s, m, m']; omega
    calc
      n + b = k * 10 ^ m := hid
      _ = k * (10 ^ s * 10 ^ m') := by rw [← pow_add, hm'eq]
      _ = A * 10 ^ m' := by dsimp only [A]; ring
  have hmle : m ≤ L := by
    by_contra hgt
    have h10H : 10 ^ (H - 1) ≤ 10 ^ H - 1 := by
      have h1 : 10 ^ H = 10 * 10 ^ (H - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ H)]
      have h2 : 1 ≤ 10 ^ (H - 1) := Nat.one_le_pow _ _ (by decide)
      omega
    have hdiv : 10 ^ H - 1 ≤ n / 10 ^ r := by
      have := Nat.mod_le (n / 10 ^ r) (10 ^ H)
      omega
    have hmul : (10 ^ H - 1) * 10 ^ r ≤ n := by
      calc
        (10 ^ H - 1) * 10 ^ r ≤ (n / 10 ^ r) * 10 ^ r := Nat.mul_le_mul_right _ hdiv
        _ ≤ n := Nat.div_mul_le_self n (10 ^ r)
    have hpow : 10 ^ L ≤ 10 ^ (r + (H - 1)) := Nat.pow_le_pow_right (by decide) (by omega)
    have hge : 10 ^ (r + (H - 1)) ≤ n := by
      rw [pow_add, mul_comm]
      exact le_trans (Nat.mul_le_mul_right _ h10H) hmul
    omega
  have hbm : b ≤ 10^m' := hble.trans (Nat.pow_le_pow_right (by decide) (by dsimp [m']; omega))
  have hml : m' ≤ L := le_trans (by dsimp [m',m]; omega) hmle
  refine ⟨m', A, b, hApos, hbpos, hAb, hbm, hml, ?_⟩
  let S_tail := n.divisors.filter (fun d => 10 ^ h ≤ n / d)
  let S_small := n.divisors.filter (fun d => n / d < 10 ^ h)
  let S_good := S_small.filter (fun d => (n / d) ∣ b)
  let S_bad := S_small.filter (fun d => ¬ (n / d) ∣ b)
  have hsplit : digitProductSum n =
      (∑ d ∈ S_good, dp d) + (∑ d ∈ S_bad, dp d) + (∑ d ∈ S_tail, dp d) := by
    have h1 : digitProductSum n = (∑ d ∈ S_small, dp d) + (∑ d ∈ S_tail, dp d) := by
      dsimp only [digitProductSum, dp, S_small, S_tail]
      have hnot : n.divisors.filter (fun d => ¬ n / d < 10 ^ h) =
          n.divisors.filter (fun d => 10 ^ h ≤ n / d) := by
        ext d; simp [not_lt]
      rw [← hnot]
      exact (Finset.sum_filter_add_sum_filter_not n.divisors (fun d => n / d < 10 ^ h) dp).symm
    have h2 : (∑ d ∈ S_small, dp d) = (∑ d ∈ S_good, dp d) + (∑ d ∈ S_bad, dp d) :=
      (Finset.sum_filter_add_sum_filter_not S_small (fun d => (n / d) ∣ b) dp).symm
    omega
  have htail_sum : ((∑ d ∈ S_tail, dp d : ℕ) : ℝ) / (9 : ℝ) ^ Real.logb 10 (n : ℝ) ≤ ε / 3 :=
    le_trans (normalized_tail_bound hn) htail
  have hbad_sum : ((∑ d ∈ S_bad, dp d : ℕ) : ℝ) / (9 : ℝ) ^ Real.logb 10 (n : ℝ) ≤ ε / 3 := by
    have hterm : ∀ d ∈ S_bad, ((dp d : ℕ) : ℝ) ≤ (8 / 9 : ℝ) ^ T * (9 : ℝ) ^ L := by
      intro d hd
      obtain ⟨hsm, hndvd⟩ := Finset.mem_filter.mp hd
      obtain ⟨hmem, hqlt⟩ := Finset.mem_filter.mp hsm
      have hmul : (n / d) * d = n := by
        rw [mul_comm]; exact Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hmem)
      have hqpos : 1 ≤ n / d :=
        Nat.div_pos (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hmem)) (Nat.pos_of_mem_divisors hmem)
      have hdlt : d < 10 ^ L :=
        lt_of_le_of_lt (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hmem)) hhi
      have hblocks : ∀ i < T, (d / 10 ^ (r + i * h)) % 10 ^ h < 10 ^ h - 1 := by
        intro i hi
        have hjm : r + i * h + h ≤ m' := by
          have : (i + 1) * h ≤ T * h := Nat.mul_le_mul_right h (Nat.succ_le_of_lt hi)
          dsimp only [m', s]
          nlinarith
        exact non_dvd_block_lt_nines hmul hAb hqpos hqlt hh hbpos hble (by omega) hjm hndvd
      have hfit : r + T * h ≤ L := by dsimp only [m, s] at *; omega
      exact dp_window_blocks_bound hdlt hh hfit hblocks
    have hposS : (0 : ℝ) < (9 : ℝ) ^ Real.logb 10 (n : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    have hcard : (S_bad.card : ℝ) ≤ (10 ^ h : ℝ) := by
      have hle1 : S_bad.card ≤ S_small.card := Finset.card_le_card (Finset.filter_subset _ _)
      have hle2 : S_small.card ≤ 10 ^ h := card_small_cof_le n h
      exact_mod_cast le_trans hle1 hle2
    have hsum1 : ((∑ d ∈ S_bad, dp d : ℕ) : ℝ) ≤
        (10 ^ h : ℝ) * (8 / 9 : ℝ) ^ T * (9 : ℝ) ^ L := by
      rw [Nat.cast_sum]
      calc
        ∑ d ∈ S_bad, ((dp d : ℕ) : ℝ) ≤ ∑ _d ∈ S_bad, ((8 / 9 : ℝ) ^ T * (9 : ℝ) ^ L) :=
          Finset.sum_le_sum hterm
        _ = (S_bad.card : ℝ) * ((8 / 9 : ℝ) ^ T * (9 : ℝ) ^ L) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (10 ^ h : ℝ) * ((8 / 9 : ℝ) ^ T * (9 : ℝ) ^ L) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = (10 ^ h : ℝ) * (8 / 9 : ℝ) ^ T * (9 : ℝ) ^ L := by ring
    have hratio := nine_pow_logb_le_div hn
    calc
      ((∑ d ∈ S_bad, dp d : ℕ) : ℝ) / (9 : ℝ) ^ Real.logb 10 (n : ℝ)
          ≤ ((10 ^ h : ℝ) * (8 / 9 : ℝ) ^ T * (9 : ℝ) ^ L) / (9 : ℝ) ^ Real.logb 10 (n : ℝ) :=
        div_le_div_of_nonneg_right hsum1 hposS.le
      _ = (10 ^ h : ℝ) * (8 / 9 : ℝ) ^ T * ((9 : ℝ) ^ L / (9 : ℝ) ^ Real.logb 10 (n : ℝ)) := by
        ring
      _ ≤ (10 ^ h : ℝ) * (8 / 9 : ℝ) ^ T * 9 :=
        mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = (10 ^ h : ℝ) * 9 * (8 / 9 : ℝ) ^ T := by ring
      _ ≤ ε / 3 := hsmall
  let R := (9:ℝ) ^ Real.logb 10 (n:ℝ)
  have rp : 0 < R := by unfold R; positivity
  let C := (A:ℝ)^Real.logb 10 9 * (9:ℝ)^m' / R
  have cp : 0 ≤ C := by unfold C; positivity
  have hscale : (9:ℝ)^m' / (9:ℝ)^Real.logb 10 (n:ℝ) ≤ C / (A:ℝ)^Real.logb 10 9 := by
    change (9:ℝ)^m' / R ≤ _
    unfold C
    apply le_of_eq
    field_simp
  have hgood_sum : ((∑ d ∈ S_good, dp d : ℕ) : ℝ) / (9 : ℝ) ^ Real.logb 10 (n : ℝ) ≤
      C * scoreFn A b := by
    let term := fun q : ℕ =>
      ((dp (A / q - 1) : ℕ) : ℝ) / (A : ℝ) ^ Real.logb 10 9 * fp (b / q - 1)
    have hterm_le : ∀ d ∈ S_good,
        ((dp d : ℕ) : ℝ) / (9 : ℝ) ^ Real.logb 10 (n : ℝ) ≤ C * term (n / d) := by
      intro d hd
      obtain ⟨hsm, hqb⟩ := Finset.mem_filter.mp hd
      obtain ⟨hmem, hqlt⟩ := Finset.mem_filter.mp hsm
      set q := n / d
      have hmul : q * d = n := by
        rw [mul_comm]; exact Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hmem)
      have hqpos : 1 ≤ q :=
        Nat.div_pos (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hmem)) (Nat.pos_of_mem_divisors hmem)
      have hqAm : q ∣ A * 10 ^ m' := by
        rw [← hAb]
        exact dvd_add ⟨d, hmul.symm⟩ hqb
      have hqA : q ∣ A := dvd_of_dvd_mul_ten_pow hqpos hqlt (Nat.succ_pos _) hqAm
      have hAq1 : 1 ≤ A / q := Nat.div_pos (Nat.le_of_dvd hApos hqA) hqpos
      have hbq1 : 1 ≤ b / q := Nat.div_pos (Nat.le_of_dvd hbpos hqb) hqpos
      have hbq_le : b / q ≤ 10 ^ r := le_trans (Nat.div_le_self b q) hble
      have hd_eq : d + b / q = (A / q) * 10 ^ m' := by
        have h1 : q * (d + b / q) = q * ((A / q) * 10 ^ m') := by
          rw [Nat.mul_add, hmul, Nat.mul_div_cancel' hqb, hAb, ← mul_assoc,
            Nat.mul_div_cancel' hqA]
        exact Nat.eq_of_mul_eq_mul_left hqpos h1
      have hm'pos : 1 ≤ m' := by dsimp only [m', s]; omega
      have hclt : b / q - 1 < 10 ^ (m' - 1) := by
        have h1 : 10 ^ r ≤ 10 ^ (m' - 1) :=
          Nat.pow_le_pow_right (by decide) (by dsimp only [m', s]; omega)
        omega
      have hd_form : d = (A / q - 1) * 10 ^ m' + (10 ^ m' - 1 - (b / q - 1)) := by
        have h10m : 10 ^ r ≤ 10 ^ m' := Nat.pow_le_pow_right (by decide) (by dsimp only [m']; omega)
        have hAq_exp : (A / q) * 10 ^ m' = (A / q - 1) * 10 ^ m' + 10 ^ m' := by
          have : A / q = (A / q - 1) + 1 := (Nat.sub_add_cancel hAq1).symm
          conv_lhs => rw [this, Nat.add_mul, one_mul]
        omega
      have hdp_exact : ((dp d : ℕ) : ℝ) =
          ((dp (A / q - 1) : ℕ) : ℝ) * (9 : ℝ) ^ m' * fp (b / q - 1) := by
        have := dp_complement_exact (a := A / q - 1) hclt
        rw [Nat.sub_add_cancel hm'pos] at this
        rw [← hd_form] at this
        exact this
      rw [hdp_exact]
      have hnn : 0 ≤ ((dp (A / q - 1) : ℕ) : ℝ) * fp (b / q - 1) :=
        mul_nonneg (Nat.cast_nonneg _) (fp_nonneg _)
      calc
        (((dp (A / q - 1) : ℕ) : ℝ) * (9 : ℝ) ^ m' * fp (b / q - 1)) /
            (9 : ℝ) ^ Real.logb 10 (n : ℝ)
            = (((dp (A / q - 1) : ℕ) : ℝ) * fp (b / q - 1)) *
                ((9 : ℝ) ^ m' / (9 : ℝ) ^ Real.logb 10 (n : ℝ)) := by ring
        _ ≤ (((dp (A / q - 1) : ℕ) : ℝ) * fp (b / q - 1)) *
              (C / (A : ℝ) ^ Real.logb 10 9) :=
          mul_le_mul_of_nonneg_left hscale hnn
        _ = C * term q := by dsimp only [term]; ring
    have hinj : Set.InjOn (fun d => n / d) (↑S_good : Set ℕ) := by
      intro d1 h1 d2 h2 heq
      dsimp only at heq
      have hm1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1
      have hm2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1
      have hmul1 : d1 * (n / d1) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hm1)
      have hmul2 : d2 * (n / d2) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hm2)
      have hqpos : 0 < n / d1 :=
        Nat.div_pos (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hm1)) (Nat.pos_of_mem_divisors hm1)
      rw [heq] at hmul1 hqpos
      exact Nat.eq_of_mul_eq_mul_right hqpos (hmul1.trans hmul2.symm)
    have hsub : S_good.image (fun d => n / d) ⊆ (A.gcd b).divisors := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨d, hd, rfl⟩
      obtain ⟨hsm, hqb⟩ := Finset.mem_filter.mp hd
      obtain ⟨hmem, hqlt⟩ := Finset.mem_filter.mp hsm
      have hmul : (n / d) * d = n := by
        rw [mul_comm]; exact Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hmem)
      have hqpos : 1 ≤ n / d :=
        Nat.div_pos (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hmem)) (Nat.pos_of_mem_divisors hmem)
      have hqAm : (n / d) ∣ A * 10 ^ m' := by
        rw [← hAb]
        exact dvd_add ⟨d, hmul.symm⟩ hqb
      have hqA : (n / d) ∣ A := dvd_of_dvd_mul_ten_pow hqpos hqlt (Nat.succ_pos _) hqAm
      exact Nat.mem_divisors.mpr ⟨Nat.dvd_gcd hqA hqb, (Nat.gcd_pos_of_pos_left b hApos).ne'⟩
    have hterm_nn : ∀ q ∈ (A.gcd b).divisors, 0 ≤ term q := by
      intro q _
      dsimp only [term]
      exact mul_nonneg (by positivity) (fp_nonneg _)
    calc
      ((∑ d ∈ S_good, dp d : ℕ) : ℝ) / (9 : ℝ) ^ Real.logb 10 (n : ℝ)
          = ∑ d ∈ S_good, ((dp d : ℕ) : ℝ) / (9 : ℝ) ^ Real.logb 10 (n : ℝ) := by
        rw [Nat.cast_sum, Finset.sum_div]
      _ ≤ ∑ d ∈ S_good, C * term (n / d) := Finset.sum_le_sum hterm_le
      _ = C * ∑ d ∈ S_good, term (n / d) := (Finset.mul_sum ..).symm
      _ = C * ∑ q ∈ S_good.image (fun d => n / d), term q := by
        rw [Finset.sum_image hinj]
      _ ≤ C * ∑ q ∈ (A.gcd b).divisors, term q :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun q hq _ => hterm_nn q hq) cp
      _ = C * scoreFn A b := rfl
  have htot : (digitProductSum n : ℝ) / R ≤ C * scoreFn A b + ε := by
    rw [hsplit, Nat.cast_add, Nat.cast_add, add_div, add_div]
    unfold R
    linarith only [htail_sum,hbad_sum,hgood_sum,he]
  apply le_trans ((div_le_iff₀ rp).mp htot)
  rw [add_mul]
  apply le_of_eq
  change C * scoreFn A b * R + ε * R = _ + ε * R
  unfold C
  field_simp

private lemma small_input {K n L : ℕ} (hn : n < 10^L) (hk : 3*L ≤ K) :
    (digitProductSum n : ℝ) ≤ 9^K := by
  have hh : digitProductSum n ≤ (10:ℕ)^L * 9^L := by
    change (∑ d ∈ n.divisors, dp d) ≤ _
    calc
      _ ≤ ∑ _ ∈ n.divisors, 9^L := by
        apply sum_le_sum
        intro d hd
        exact dp_le_pow_of_lt ((Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2)
          (Nat.dvd_of_mem_divisors hd)).trans_lt hn)
      _ = n.divisors.card * 9^L := by simp
      _ ≤ _ := by
        apply Nat.mul_le_mul_right
        apply le_trans (Finset.card_le_card (show n.divisors ⊆ range (10^L) from ?_))
        · exact le_of_eq (card_range _)
        intro d hd
        exact mem_range.mpr ((Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2)
          (Nat.dvd_of_mem_divisors hd)).trans_lt hn)
  have q : (10:ℕ)^L * 9^L ≤ 9^K := by
    rw [← mul_pow]
    exact le_trans (Nat.pow_le_pow_left (by decide : 10*9 ≤ 9^3) L)
      (by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) hk)
  exact_mod_cast hh.trans q

private lemma matchBoundary (n A b m K : ℕ) (hn : n < 10^K)
    (hn2 : n ≠ 10^K-2) (hn4 : n ≠ 10^K-4) (hm : m ≤ K)
    (eq : n+b=A*10^m) (hb : b ≤ 10^m) :
    A ≤ 10^(K-m) ∧ (A=10^(K-m) → b≠2 ∧ b≠4) := by
  have power : (10:ℕ)^(K-m) * 10^m = 10^K := by rw [← pow_add, Nat.sub_add_cancel hm]
  constructor
  · by_contra! he
    have e := Nat.mul_le_mul_right (10^m) (show 10^(K-m)+1 ≤ A from he)
    rw [add_mul,one_mul,power] at e
    omega
  · intro h
    rw [h,power] at eq
    omega

private lemma normAtK (n K : ℕ) (hp : 0 < n) (hn : n < 10^K) :
    (9:ℝ)^Real.logb 10 n ≤ (9:ℝ)^K := by
  have a : Real.logb 10 (n:ℝ) ≤ (K:ℝ) := by
    have l : (n:ℝ) ≤ (10:ℝ)^K := by exact_mod_cast hn.le
    have le := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<10)
      (by exact_mod_cast hp) l
    simpa only [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1:ℝ)<10), mul_one] using le
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) a

private lemma atBoundary (K m : ℕ) (hm : m ≤ K) (x : ℝ) :
    x * 9^m = x / 9^(K-m) * 9^K := by
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff (by positivity : (9:ℝ)^(K-m) ≠ 0)).mpr
  rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hm]

/-- A finite run length replaces the eventual quantifiers. -/
theorem window (K n : ℕ) (hk : 26136000 ≤ K)
    (hn : n<10^K) (hn2 : n ≠ 10^K-2) (hn4 : n ≠ 10^K-4) :
    (digitProductSum n:ℝ)≤9^K ∨ ∃ s A b : ℕ, 0<A ∧ 0<b ∧ A≤10^s ∧
      (A=10^s → b≠2 ∧ b≠4) ∧ (digitProductSum n:ℝ)≤
      ((A:ℝ)^Real.logb 10 9*scoreFn A b/9^s+3/250)*9^K := by
  obtain ⟨a,H,T,ha1,hH1,hHT,ht,hs,ws⟩ :
      ∃ a H T : ℕ, 1 ≤ a ∧ 4*a+2 ≤ H ∧ T*a ≤ H-4*a ∧
      (455625/176:ℝ)*(5/9:ℝ)^a ≤ (3/250:ℝ)/3 ∧
      ((10:ℝ)^a)*9*(8/9:ℝ)^T ≤ (3/250:ℝ)/3 ∧ 3*(T*(H+a)) ≤ K := by
    refine ⟨24,14496,600,by decide,by decide,by decide,by norm_num,?_,hk⟩
    have piece : (8/9:ℝ)^100 ≤ 1/100000 := by norm_num
    rw [show (600:ℕ) = 100*6 from rfl, pow_mul]
    have p := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (8/9:ℝ)^100) piece 6
    exact (mul_le_mul_of_nonneg_left p (by norm_num : (0:ℝ) ≤ 10^24*9)).trans (by norm_num)
  let W := T*(H+a)
  by_cases sm : n < 10^W
  · exact Or.inl (small_input sm ws)
  have hpos : 0<n := lt_of_lt_of_le (by positivity : 0 < (10:ℕ)^W) (le_of_not_gt sm)
  have logle : Nat.log 10 n + 1 ≤ K := by
    exact Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow hpos.ne' hn)
  have np := normAtK n K hpos hn
  by_cases hr : ∃ r : ℕ, (n/10^r)%10^H=10^H-1
  · obtain ⟨r,hr⟩ := hr
    obtain ⟨m,A,b,ha,hb,eq,bl,ml,h⟩ :=
      case_with_nines (H:=H) (h:=a) (T:=T) hpos ha1 (by norm_num : (0:ℝ)<3/250)
        ht hs hH1 hHT hr
    have hm := ml.trans logle
    obtain ⟨ca,cb⟩ := matchBoundary n A b m K hn hn2 hn4 hm eq bl
    right
    refine ⟨K-m,A,b,ha,hb,ca,cb,?_⟩
    rw [add_mul]
    rw [atBoundary K m hm] at h
    exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left np (by norm_num)))
  · push Not at hr
    have hlog : T*(H+a) ≤ Nat.log 10 n :=
      Nat.le_log_of_pow_le (by decide) (le_of_not_gt sm)
    have h := case_no_nines (H:=H) (h:=a) (T:=T) hpos ha1 (by omega)
      (by norm_num : (0:ℝ)<3/250) ht hs (by omega) hr
    left
    have h' := (div_le_iff₀ (by positivity : (0:ℝ)<9^Real.logb 10 n)).mp h
    exact h'.trans ((mul_le_of_le_one_left (by positivity) (by norm_num)).trans np)

end A093811.Window

theorem OMA.solution : OMA.R_oeis_a093811_R1_H2_R1.H3 := by
  intro K n hK hn h2 h4
  exact A093811.Window.window K n (by omega) hn h2 h4
