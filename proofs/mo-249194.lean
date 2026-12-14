import OMAStatements.S_mo_249194

namespace OMAProof_mo_249194

open scoped BigOperators

/-- Joint recursion defining `(e_n, P_n)` so that `s_n = P_n / 2^(e_n)` satisfies
`e_{n+1} = ⌊s_n * e_n⌋` and `s_{n+1} = s_n + 2^(-e_{n+1})`. -/
def seqPair : ℕ → ℕ × ℕ
  | 0 => (10, 3 * 2 ^ 10 + 1)
  | n + 1 =>
    let p := seqPair n
    let e' := (p.2 * p.1) / 2 ^ p.1
    (e', p.2 * 2 ^ (e' - p.1) + 1)

def eSeq (n : ℕ) : ℕ := (seqPair n).1
def pSeq (n : ℕ) : ℕ := (seqPair n).2

noncomputable def sSeq (n : ℕ) : ℝ := (pSeq n : ℝ) / (2 : ℝ) ^ (eSeq n)

lemma eSeq_zero : eSeq 0 = 10 := rfl
lemma pSeq_zero : pSeq 0 = 3 * 2 ^ 10 + 1 := rfl

lemma eSeq_succ (n : ℕ) : eSeq (n + 1) = (pSeq n * eSeq n) / 2 ^ (eSeq n) := rfl

lemma pSeq_succ (n : ℕ) :
    pSeq (n + 1) = pSeq n * 2 ^ (eSeq (n + 1) - eSeq n) + 1 := rfl

lemma eSeq_pSeq_props :
    ∀ n : ℕ, 10 ≤ eSeq n ∧ 3 * 2 ^ (eSeq n) < pSeq n ∧ Odd (pSeq n) := by
  intro n
  induction n with
  | zero =>
    refine ⟨le_rfl, ?_, ?_⟩
    · norm_num [pSeq_zero, eSeq_zero]
    · exact ⟨3 * 2 ^ 9, by norm_num [pSeq_zero]⟩
  | succ n ih =>
    rcases ih with ⟨he, hp, _hodd⟩
    have he1 : 3 * eSeq n ≤ eSeq (n + 1) := by
      rw [eSeq_succ]
      exact (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero (by positivity))).2 (by
        have hmul : (3 * 2 ^ eSeq n) * eSeq n ≤ pSeq n * eSeq n :=
          Nat.mul_le_mul_right _ (le_of_lt hp)
        linarith)
    have hdiff_pos : 1 ≤ eSeq (n + 1) - eSeq n := by omega
    have hpow_split : 2 ^ (eSeq n) * 2 ^ (eSeq (n + 1) - eSeq n) = 2 ^ (eSeq (n + 1)) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    refine ⟨by omega, ?_, ?_⟩
    · rw [pSeq_succ]
      have h1 : 3 * 2 ^ (eSeq n) * 2 ^ (eSeq (n + 1) - eSeq n) <
          pSeq n * 2 ^ (eSeq (n + 1) - eSeq n) :=
        Nat.mul_lt_mul_of_pos_right hp (by positivity)
      rw [mul_assoc, hpow_split] at h1
      omega
    · rw [pSeq_succ]
      have h2 : 2 ∣ 2 ^ (eSeq (n + 1) - eSeq n) := dvd_pow_self 2 (by omega)
      rcases h2 with ⟨k, hk⟩
      exact ⟨pSeq n * k, by rw [hk]; ring⟩

lemma eSeq_ge_ten (n : ℕ) : 10 ≤ eSeq n := (eSeq_pSeq_props n).1

lemma eSeq_pos (n : ℕ) : 0 < eSeq n := by
  have := eSeq_ge_ten n; omega

lemma pow_eSeq_pos (n : ℕ) : (0 : ℝ) < (2 : ℝ) ^ (eSeq n) := by positivity

lemma pow_eSeq_inv_pos (n : ℕ) : (0 : ℝ) < ((2 : ℝ) ^ (eSeq n))⁻¹ := by positivity

lemma pSeq_gt (n : ℕ) : 3 * 2 ^ (eSeq n) < pSeq n := (eSeq_pSeq_props n).2.1

lemma pSeq_odd (n : ℕ) : Odd (pSeq n) := (eSeq_pSeq_props n).2.2

lemma eSeq_succ_ge_three_mul (n : ℕ) : 3 * eSeq n ≤ eSeq (n + 1) := by
  rw [eSeq_succ]
  have hp := pSeq_gt n
  exact (Nat.le_div_iff_mul_le (by positivity)).2 (by
    have hmul : (3 * 2 ^ eSeq n) * eSeq n ≤ pSeq n * eSeq n :=
      Nat.mul_le_mul_right _ (le_of_lt hp)
    linarith)

lemma pow_three_eSeq_le (n : ℕ) : (2 : ℝ) ^ (3 * eSeq n) ≤ (2 : ℝ) ^ (eSeq (n + 1)) :=
  pow_le_pow_right₀ (by norm_num) (eSeq_succ_ge_three_mul n)

lemma eSeq_strictMono : StrictMono eSeq :=
  strictMono_nat_of_lt_succ fun n => by
    have h1 := eSeq_succ_ge_three_mul n
    have h2 := eSeq_pos n
    omega

lemma eSeq_add_ge (n k : ℕ) : eSeq n + k ≤ eSeq (n + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : eSeq (n + k) < eSeq (n + (k + 1)) := by
      have h := eSeq_strictMono (Nat.lt_succ_self (n + k))
      simpa [Nat.add_assoc] using h
    omega

lemma eSeq_ge_add_ten (n : ℕ) : 10 + n ≤ eSeq n := by
  have h := eSeq_add_ge 0 n
  simpa [eSeq_zero] using h

lemma sSeq_succ (n : ℕ) : sSeq (n + 1) = sSeq n + ((2 : ℝ) ^ (eSeq (n + 1)))⁻¹ := by
  unfold sSeq
  rw [pSeq_succ]
  have hle : eSeq n ≤ eSeq (n + 1) := le_of_lt (eSeq_strictMono (Nat.lt_succ_self n))
  have hpow : (2 : ℝ) ^ (eSeq (n + 1)) = (2 : ℝ) ^ (eSeq n) * (2 : ℝ) ^ (eSeq (n + 1) - eSeq n) := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  push_cast
  rw [hpow]
  field_simp

lemma sSeq_eq_sum (n : ℕ) :
    sSeq n = 3 + ∑ k ∈ Finset.range (n + 1), ((2 : ℝ) ^ (eSeq k))⁻¹ := by
  induction n with
  | zero =>
    unfold sSeq
    rw [pSeq_zero, eSeq_zero]
    simp [eSeq_zero]
    norm_num
  | succ n ih =>
    rw [sSeq_succ, ih, Finset.sum_range_succ _ (n + 1), add_assoc]

lemma term_le_geom (k : ℕ) : ((2 : ℝ) ^ (eSeq k))⁻¹ ≤ (1 / 2 : ℝ) ^ k := by
  have hk : k ≤ eSeq k := by have := eSeq_ge_add_ten k; omega
  rw [one_div, inv_pow]
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hk)

lemma summable_term : Summable (fun k : ℕ => ((2 : ℝ) ^ (eSeq k))⁻¹) :=
  Summable.of_nonneg_of_le (fun _ => by positivity) term_le_geom
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))

noncomputable def theta : ℝ := 3 + ∑' k : ℕ, ((2 : ℝ) ^ (eSeq k))⁻¹

lemma theta_sub_sSeq (n : ℕ) :
    theta - sSeq n = ∑' k : ℕ, ((2 : ℝ) ^ (eSeq (n + 1 + k)))⁻¹ := by
  unfold theta
  rw [sSeq_eq_sum]
  have hsplit := summable_term.sum_add_tsum_nat_add (n + 1)
  have hsub : ∑' k : ℕ, ((2 : ℝ) ^ (eSeq k))⁻¹ -
      ∑ k ∈ Finset.range (n + 1), ((2 : ℝ) ^ (eSeq k))⁻¹ =
      ∑' k : ℕ, ((2 : ℝ) ^ (eSeq (k + (n + 1))))⁻¹ := by
    linarith
  have hcomm : (fun k : ℕ => ((2 : ℝ) ^ (eSeq (k + (n + 1))))⁻¹) =
      (fun k : ℕ => ((2 : ℝ) ^ (eSeq (n + 1 + k)))⁻¹) := by
    ext k; rw [add_comm]
  linarith [hsub, congrArg tsum hcomm]

lemma summable_tail (n : ℕ) :
    Summable (fun k : ℕ => ((2 : ℝ) ^ (eSeq (n + 1 + k)))⁻¹) := by
  have h := (summable_nat_add_iff (n + 1)).2 summable_term
  simpa [add_comm] using h

lemma theta_sub_sSeq_gt (n : ℕ) :
    ((2 : ℝ) ^ (eSeq (n + 1)))⁻¹ < theta - sSeq n := by
  rw [theta_sub_sSeq]
  have hs := summable_tail n
  have h1 := hs.sum_add_tsum_nat_add 2
  have htail_nonneg : 0 ≤ ∑' k : ℕ, ((2 : ℝ) ^ (eSeq (n + 1 + (k + 2))))⁻¹ :=
    tsum_nonneg fun _ => by positivity
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h1
  have hpos := pow_eSeq_inv_pos (n + 1 + 1)
  simp only [add_zero] at h1
  linarith

lemma theta_sub_sSeq_lt (n : ℕ) :
    theta - sSeq n < 2 * ((2 : ℝ) ^ (eSeq (n + 1)))⁻¹ := by
  rw [theta_sub_sSeq]
  have hs := summable_tail n
  have hge : ∀ k : ℕ, ((2 : ℝ) ^ (eSeq (n + 1 + k)))⁻¹ ≤
      ((2 : ℝ) ^ (eSeq (n + 1)))⁻¹ * (1 / 2 : ℝ) ^ k := by
    intro k
    have h1 : eSeq (n + 1) + k ≤ eSeq (n + 1 + k) := eSeq_add_ge (n + 1) k
    have h2 : (2 : ℝ) ^ (eSeq (n + 1)) * (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (eSeq (n + 1 + k)) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) h1
    rw [one_div, inv_pow, ← mul_inv]
    exact inv_anti₀ (by positivity) h2
  have hstrict : ((2 : ℝ) ^ (eSeq (n + 1 + 1)))⁻¹ <
      ((2 : ℝ) ^ (eSeq (n + 1)))⁻¹ * (1 / 2 : ℝ) ^ 1 := by
    have h3 : 3 * eSeq (n + 1) ≤ eSeq (n + 1 + 1) := eSeq_succ_ge_three_mul (n + 1)
    have hpos : 10 ≤ eSeq (n + 1) := eSeq_ge_ten (n + 1)
    have hlt : eSeq (n + 1) + 1 < eSeq (n + 1 + 1) := by omega
    have hpow : (2 : ℝ) ^ (eSeq (n + 1)) * (2 : ℝ) ^ 1 < (2 : ℝ) ^ (eSeq (n + 1 + 1)) := by
      rw [← pow_add]
      exact pow_lt_pow_right₀ (by norm_num) hlt
    rw [one_div, inv_pow, ← mul_inv]
    exact inv_strictAnti₀ (by positivity) hpow
  have hsum_geom : Summable (fun k : ℕ => ((2 : ℝ) ^ (eSeq (n + 1)))⁻¹ * (1 / 2 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have htsum_lt : ∑' k : ℕ, ((2 : ℝ) ^ (eSeq (n + 1 + k)))⁻¹ <
      ∑' k : ℕ, ((2 : ℝ) ^ (eSeq (n + 1)))⁻¹ * (1 / 2 : ℝ) ^ k :=
    hs.tsum_lt_tsum (i := 1) hge hstrict hsum_geom
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at htsum_lt
  linarith

lemma abs_theta_sub_sSeq_lt (n : ℕ) :
    |theta - sSeq n| < 2 * ((2 : ℝ) ^ (eSeq (n + 1)))⁻¹ := by
  have hgt := theta_sub_sSeq_gt n
  have hp := pow_eSeq_inv_pos (n + 1)
  rw [abs_of_pos (by linarith)]
  exact theta_sub_sSeq_lt n


lemma one_div_le_abs_sub_sSeq (p : ℤ) (q : ℕ) (n : ℕ) (hq : 0 < q)
    (hne : (p : ℝ) / (q : ℝ) ≠ sSeq n) :
    1 / ((q : ℝ) * (2 : ℝ) ^ (eSeq n)) ≤ |sSeq n - (p : ℝ) / (q : ℝ)| := by
  have hq' : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hne_int : (pSeq n : ℤ) * (q : ℤ) - p * (2 ^ (eSeq n) : ℤ) ≠ 0 := by
    intro h0
    apply hne
    unfold sSeq
    rw [div_eq_div_iff hq'.ne' (by positivity)]
    have h0' : (pSeq n : ℤ) * (q : ℤ) = p * (2 ^ (eSeq n) : ℤ) := sub_eq_zero.mp h0
    have h0r : (pSeq n : ℝ) * (q : ℝ) = (p : ℝ) * (2 : ℝ) ^ (eSeq n) := by exact_mod_cast h0'
    linarith
  have habs : (1 : ℝ) ≤ |(pSeq n : ℝ) * (q : ℝ) - (p : ℝ) * (2 : ℝ) ^ (eSeq n)| := by
    have h1 : (1 : ℤ) ≤ |(pSeq n : ℤ) * (q : ℤ) - p * (2 ^ (eSeq n) : ℤ)| := Int.one_le_abs hne_int
    exact_mod_cast h1
  unfold sSeq
  have hden : (0 : ℝ) < (q : ℝ) * (2 : ℝ) ^ (eSeq n) := by positivity
  have hdiff : (pSeq n : ℝ) / (2 : ℝ) ^ (eSeq n) - (p : ℝ) / (q : ℝ) =
      ((pSeq n : ℝ) * (q : ℝ) - (p : ℝ) * (2 : ℝ) ^ (eSeq n)) /
        ((q : ℝ) * (2 : ℝ) ^ (eSeq n)) := by
    field_simp
  rw [hdiff, abs_div, abs_of_pos hden]
  exact div_le_div_of_nonneg_right habs hden.le


lemma inv_2048_le {q : ℝ} {n : ℕ} (hq : 0 < q)
    (h : 2 * q * (2 : ℝ) ^ (eSeq n) ≤ 2048 * q ^ theta) :
    (1 : ℝ) / 2048 / q ^ theta ≤ 1 / (2 * q * (2 : ℝ) ^ (eSeq n)) := by
  rw [div_div]
  exact one_div_le_one_div_of_le (by positivity) h

lemma sSeq_gt_three (n : ℕ) : (3 : ℝ) < sSeq n := by
  unfold sSeq
  have h := pSeq_gt n
  have hpos := pow_eSeq_pos n
  rw [lt_div_iff₀ hpos]
  have hcast : (3 * 2 ^ (eSeq n) : ℝ) < (pSeq n : ℝ) := by exact_mod_cast h
  linarith

lemma theta_gt_three : (3 : ℝ) < theta := by
  have h1 := sSeq_gt_three 0
  have h2 := theta_sub_sSeq_gt 0
  have hpos := pow_eSeq_inv_pos 1
  linarith

lemma eSeq_succ_le_sSeq_mul (n : ℕ) : (eSeq (n + 1) : ℝ) ≤ sSeq n * (eSeq n : ℝ) := by
  unfold sSeq
  have hdiv : eSeq (n + 1) * 2 ^ (eSeq n) ≤ pSeq n * eSeq n := by
    rw [eSeq_succ]
    exact Nat.div_mul_le_self _ _
  have hpos := pow_eSeq_pos n
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
  exact_mod_cast hdiv

lemma eSeq_succ_lt_theta_mul (n : ℕ) : (eSeq (n + 1) : ℝ) < theta * (eSeq n : ℝ) := by
  have h1 := eSeq_succ_le_sSeq_mul n
  have h2 : sSeq n < theta := by
    have := theta_sub_sSeq_gt n
    have := pow_eSeq_inv_pos (n + 1)
    linarith
  have he : (0 : ℝ) < (eSeq n : ℝ) := by exact_mod_cast eSeq_pos n
  nlinarith

lemma sSeq_mul_sub_one_lt_eSeq_succ (n : ℕ) :
    sSeq n * (eSeq n : ℝ) - 1 < (eSeq (n + 1) : ℝ) := by
  unfold sSeq
  have hdiv : pSeq n * eSeq n < (eSeq (n + 1) + 1) * 2 ^ (eSeq n) := by
    rw [eSeq_succ]
    have hrem := Nat.lt_div_mul_add (a := pSeq n * eSeq n) (b := 2 ^ (eSeq n)) (by positivity)
    linarith
  have hpos := pow_eSeq_pos n
  have hcast : (pSeq n : ℝ) * (eSeq n : ℝ) < ((eSeq (n + 1) : ℝ) + 1) * (2 : ℝ) ^ (eSeq n) := by
    exact_mod_cast hdiv
  have hdiv' : (pSeq n : ℝ) / (2 : ℝ) ^ (eSeq n) * (eSeq n : ℝ) < (eSeq (n + 1) : ℝ) + 1 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hpos]
    exact hcast
  linarith

lemma two_mul_lt_two_pow_three_mul (k : ℕ) (hk : 1 ≤ k) : (2 * k : ℝ) < (2 : ℝ) ^ (3 * k) := by
  have hnat : 2 * k < 2 ^ (3 * k) := by
    induction k with
    | zero => omega
    | succ m ih =>
      by_cases hm : m = 0
      · subst hm; norm_num
      · have ihm := ih (by omega)
        have : 2 ^ (3 * (m + 1)) = 8 * 2 ^ (3 * m) := by
          rw [show 3 * (m + 1) = 3 * m + 3 by omega, pow_add]
          ring
        omega
  exact_mod_cast hnat

lemma theta_mul_sub_two_lt_eSeq_succ (n : ℕ) :
    theta * (eSeq n : ℝ) - 2 < (eSeq (n + 1) : ℝ) := by
  have h1 := sSeq_mul_sub_one_lt_eSeq_succ n
  have h2 := theta_sub_sSeq_lt n
  have he_pos : (0 : ℝ) < (eSeq n : ℝ) := by exact_mod_cast eSeq_pos n
  have h3 : (theta - sSeq n) * (eSeq n : ℝ) < 1 := by
    have h3a : (theta - sSeq n) * (eSeq n : ℝ) <
        2 * ((2 : ℝ) ^ (eSeq (n + 1)))⁻¹ * (eSeq n : ℝ) :=
      mul_lt_mul_of_pos_right h2 he_pos
    have hpow : (2 : ℝ) ^ (3 * eSeq n) ≤ (2 : ℝ) ^ (eSeq (n + 1)) :=
      pow_le_pow_right₀ (by norm_num) (eSeq_succ_ge_three_mul n)
    have hlt := two_mul_lt_two_pow_three_mul (eSeq n) (by have := eSeq_pos n; omega)
    have hinv : 2 * ((2 : ℝ) ^ (eSeq (n + 1)))⁻¹ * (eSeq n : ℝ) < 1 := by
      have hp := pow_eSeq_pos (n + 1)
      calc 2 * ((2 : ℝ) ^ (eSeq (n + 1)))⁻¹ * (eSeq n : ℝ)
          = (2 * (eSeq n : ℝ)) / (2 : ℝ) ^ (eSeq (n + 1)) := by ring
        _ < (2 : ℝ) ^ (3 * eSeq n) / (2 : ℝ) ^ (eSeq (n + 1)) :=
            div_lt_div_of_pos_right hlt hp
        _ ≤ 1 := (div_le_one hp).2 hpow
    linarith
  linarith

lemma theta_irrational : Irrational theta := by
  intro ⟨r, hr⟩
  have hq_pos : 0 < r.den := r.den_pos
  -- Pick n so that 2^(2 * eSeq n) > 2 * r.den
  have hex : ∃ n : ℕ, 2 * r.den < 2 ^ (2 * eSeq n) := by
    refine ⟨r.den, ?_⟩
    have h1 : 2 * r.den < 2 ^ (2 * r.den + 20) := by
      have hlt := Nat.lt_two_pow_self (n := 2 * r.den + 20)
      omega
    have h2 : 2 * r.den + 20 ≤ 2 * eSeq r.den := by
      have := eSeq_ge_add_ten r.den; omega
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) h2)
  rcases hex with ⟨n, hn⟩
  have hne : (r : ℝ) ≠ sSeq n := by
    rw [hr]
    have h := theta_sub_sSeq_gt n
    have hp := pow_eSeq_inv_pos (n + 1)
    linarith
  have hlow : (1 : ℝ) / ((r.den : ℝ) * (2 : ℝ) ^ (eSeq n)) ≤ |theta - sSeq n| := by
    rw [← hr, Rat.cast_def, abs_sub_comm]
    exact one_div_le_abs_sub_sSeq r.num r.den n hq_pos (by rwa [Rat.cast_def] at hne)
  have hup := abs_theta_sub_sSeq_lt n
  have hpow := pow_three_eSeq_le n
  have hup2 : 2 * ((2 : ℝ) ^ (eSeq (n + 1)))⁻¹ ≤ 2 / (2 : ℝ) ^ (3 * eSeq n) := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hpow) (by norm_num)
  have hcomb : (1 : ℝ) / ((r.den : ℝ) * (2 : ℝ) ^ (eSeq n)) < 2 / (2 : ℝ) ^ (3 * eSeq n) :=
    lt_of_le_of_lt hlow (lt_of_lt_of_le hup hup2)
  have hcross : (2 : ℝ) ^ (3 * eSeq n) < 2 * ((r.den : ℝ) * (2 : ℝ) ^ (eSeq n)) := by
    have h1 := (div_lt_div_iff₀ (by positivity) (by positivity)).1 hcomb
    linarith
  have hsplit : (2 : ℝ) ^ (3 * eSeq n) = (2 : ℝ) ^ (2 * eSeq n) * (2 : ℝ) ^ (eSeq n) := by
    rw [← pow_add, show 2 * eSeq n + eSeq n = 3 * eSeq n by omega]
  rw [hsplit] at hcross
  have hfinal : (2 : ℝ) ^ (2 * eSeq n) < 2 * (r.den : ℝ) := by
    have hp := pow_eSeq_pos n
    nlinarith
  have hn_r : (2 * r.den : ℝ) < (2 : ℝ) ^ (2 * eSeq n) := by exact_mod_cast hn
  linarith

lemma theta_le_of_mem_admissible {m : ℝ}
    (hm : m ∈ OMA.S_mo_249194.AdmissibleExponents theta) : theta ≤ m := by
  by_contra hlt
  push Not at hlt
  rcases hm with ⟨C, hC, hbound⟩
  have hδ : 0 < theta - m := sub_pos.mpr hlt
  -- Find n such that (theta - m) * eSeq n > 2 + log_2(2 / C), or using 2^k > 8 / C
  have hex : ∃ n : ℕ, (8 / C) < (2 : ℝ) ^ ((theta - m) * (eSeq n : ℝ)) := by
    obtain ⟨K, hK⟩ := exists_nat_gt (Real.log (max 1 (8 / C)) / Real.log 2 + 1)
    -- Pick n so that (theta - m) * eSeq n >= K
    obtain ⟨N, hN⟩ := exists_nat_gt ((K : ℝ) / (theta - m))
    refine ⟨N, ?_⟩
    have heN : (N : ℝ) ≤ (eSeq N : ℝ) := by
      have := eSeq_ge_add_ten N
      exact_mod_cast (show N ≤ eSeq N by omega)
    have hmul : (K : ℝ) < (theta - m) * (eSeq N : ℝ) := by
      have h1 : (K : ℝ) < (N : ℝ) * (theta - m) := (div_lt_iff₀ hδ).1 hN
      nlinarith
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog_lt : Real.log (max 1 (8 / C)) < ((theta - m) * (eSeq N : ℝ)) * Real.log 2 := by
      have h1 : Real.log (max 1 (8 / C)) / Real.log 2 < (K : ℝ) := by linarith
      have h2 := (div_lt_iff₀ hlog2).1 h1
      nlinarith
    have hexp := Real.exp_lt_exp.mpr hlog_lt
    rw [Real.exp_log (by positivity)] at hexp
    have hrpow : Real.exp (((theta - m) * (eSeq N : ℝ)) * Real.log 2) =
        (2 : ℝ) ^ ((theta - m) * (eSeq N : ℝ)) := by
      rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
    rw [hrpow] at hexp
    exact lt_of_le_of_lt (le_max_right 1 (8 / C)) hexp
  rcases hex with ⟨n, hn⟩
  have hqpos : 0 < 2 ^ (eSeq n) := by positivity
  have hlo := hbound (pSeq n : ℤ) (2 ^ (eSeq n)) hqpos
  have hcast : ((pSeq n : ℤ) : ℝ) / ((2 ^ (eSeq n) : ℕ) : ℝ) = sSeq n := by
    unfold sSeq; push_cast; rfl
  rw [hcast] at hlo
  have hup := abs_theta_sub_sSeq_lt n
  have hcomb : C / ((2 ^ (eSeq n) : ℕ) : ℝ) ^ m < 2 * ((2 : ℝ) ^ (eSeq (n + 1)))⁻¹ :=
    lt_of_le_of_lt hlo hup
  have hrpow_q : ((2 ^ (eSeq n) : ℕ) : ℝ) ^ m = (2 : ℝ) ^ (m * (eSeq n : ℝ)) := by
    push_cast
    rw [← Real.rpow_natCast (2 : ℝ) (eSeq n), ← Real.rpow_mul (by norm_num), mul_comm]
  have hrpow_e : (2 : ℝ) ^ (eSeq (n + 1)) = (2 : ℝ) ^ ((eSeq (n + 1) : ℝ)) :=
    (Real.rpow_natCast (2 : ℝ) (eSeq (n + 1))).symm
  rw [hrpow_q, hrpow_e] at hcomb
  have hpow_ge : (2 : ℝ) ^ (theta * (eSeq n : ℝ) - 2) ≤ (2 : ℝ) ^ ((eSeq (n + 1) : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_of_lt (theta_mul_sub_two_lt_eSeq_succ n))
  have hcomb2 : C / (2 : ℝ) ^ (m * (eSeq n : ℝ)) <
      2 * ((2 : ℝ) ^ (theta * (eSeq n : ℝ) - 2))⁻¹ := by
    exact lt_of_lt_of_le hcomb
      (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hpow_ge) (by norm_num))
  have hpos1 : (0 : ℝ) < (2 : ℝ) ^ (m * (eSeq n : ℝ)) := by positivity
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (theta * (eSeq n : ℝ) - 2) := by positivity
  rw [div_lt_iff₀ hpos1] at hcomb2
  have hcomb3 : C * (2 : ℝ) ^ (theta * (eSeq n : ℝ) - 2) <
      2 * (2 : ℝ) ^ (m * (eSeq n : ℝ)) := by
    have h := mul_lt_mul_of_pos_right hcomb2 hpos2
    have hsimp : 2 * ((2 : ℝ) ^ (theta * (eSeq n : ℝ) - 2))⁻¹ *
        (2 : ℝ) ^ (m * (eSeq n : ℝ)) * (2 : ℝ) ^ (theta * (eSeq n : ℝ) - 2) =
        2 * (2 : ℝ) ^ (m * (eSeq n : ℝ)) := by
      field_simp
    linarith
  have hsplit : (2 : ℝ) ^ (theta * (eSeq n : ℝ) - 2) =
      (2 : ℝ) ^ ((theta - m) * (eSeq n : ℝ)) * (2 : ℝ) ^ (m * (eSeq n : ℝ)) / 4 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h4, ← Real.rpow_add (by norm_num), ← Real.rpow_sub (by norm_num)]
    congr 1; ring
  rw [hsplit] at hcomb3
  have hcomb4 : C * (2 : ℝ) ^ ((theta - m) * (eSeq n : ℝ)) < 8 := by
    nlinarith
  have hcomb5 : (2 : ℝ) ^ ((theta - m) * (eSeq n : ℝ)) < 8 / C :=
    (lt_div_iff₀ hC).2 (by linarith)
  linarith

lemma theta_mem_admissible : theta ∈ OMA.S_mo_249194.AdmissibleExponents theta := by
  refine ⟨(1 : ℝ) / 2048, by norm_num, ?_⟩
  intro p q hq
  have hq_ge_one : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  -- There exists n such that 4 * q ≤ 2 ^ (eSeq (n + 1) - eSeq n)
  have hex : ∃ n : ℕ, 4 * q ≤ 2 ^ (eSeq (n + 1) - eSeq n) := by
    refine ⟨4 * q, ?_⟩
    have h1 : 2 * eSeq (4 * q) ≤ eSeq (4 * q + 1) - eSeq (4 * q) := by
      have := eSeq_succ_ge_three_mul (4 * q); omega
    have h2 : 4 * q ≤ eSeq (4 * q) := by
      have := eSeq_ge_add_ten (4 * q); omega
    have h3 : 4 * q ≤ 2 ^ (4 * q) := le_of_lt (Nat.lt_two_pow_self)
    exact le_trans h3 (Nat.pow_le_pow_right (by norm_num) (by omega))
  classical
  let n := Nat.find hex
  have hn_spec : 4 * q ≤ 2 ^ (eSeq (n + 1) - eSeq n) := Nat.find_spec hex
  have htail_bound : 2 * ((2 : ℝ) ^ (eSeq (n + 1)))⁻¹ ≤
      1 / (2 * (q : ℝ) * (2 : ℝ) ^ (eSeq n)) := by
    have hle : eSeq n ≤ eSeq (n + 1) := le_of_lt (eSeq_strictMono (Nat.lt_succ_self n))
    have hpow : (2 : ℝ) ^ (eSeq (n + 1)) =
        (2 : ℝ) ^ (eSeq n) * (2 : ℝ) ^ (eSeq (n + 1) - eSeq n) := by
      rw [← pow_add, Nat.add_sub_of_le hle]
    have h4q : (4 : ℝ) * (q : ℝ) ≤ (2 : ℝ) ^ (eSeq (n + 1) - eSeq n) := by exact_mod_cast hn_spec
    have h2pos := pow_eSeq_pos n
    have hden : 2 * (2 * (q : ℝ) * (2 : ℝ) ^ (eSeq n)) ≤
        (2 : ℝ) ^ (eSeq n) * (2 : ℝ) ^ (eSeq (n + 1) - eSeq n) := by nlinarith
    have hposA : (0 : ℝ) < (2 : ℝ) ^ (eSeq n) * (2 : ℝ) ^ (eSeq (n + 1) - eSeq n) := by positivity
    have hposB : (0 : ℝ) < 2 * (q : ℝ) * (2 : ℝ) ^ (eSeq n) := by positivity
    rw [← div_eq_mul_inv, hpow, div_le_div_iff₀ hposA hposB]
    linarith
  by_cases heq : (p : ℝ) / (q : ℝ) = sSeq n
  · -- Case 1: p / q = sSeq n, so oddness of pSeq n forces 2^(eSeq n) ≤ q
    have hmul_eq : (p : ℝ) * (2 : ℝ) ^ (eSeq n) = (pSeq n : ℝ) * (q : ℝ) := by
      unfold sSeq at heq
      exact (div_eq_div_iff hq_pos.ne' (by positivity)).1 heq
    have hmul_int : p * (2 ^ (eSeq n) : ℤ) = (pSeq n : ℤ) * (q : ℤ) := by
      exact_mod_cast hmul_eq
    have hp_pos : 0 < p := by
      have hp0 : 0 < pSeq n := by
        have := pSeq_gt n
        have : 0 < 2 ^ (eSeq n) := by positivity
        omega
      have h1 : (0 : ℤ) < (pSeq n : ℤ) * (q : ℤ) :=
        mul_pos (by exact_mod_cast hp0) (by exact_mod_cast hq)
      have h2 : (0 : ℤ) < (2 ^ (eSeq n) : ℤ) := by positivity
      nlinarith
    have hmul_nat : p.toNat * 2 ^ (eSeq n) = pSeq n * q := by
      have hp_eq : (p.toNat : ℤ) = p := Int.toNat_of_nonneg (le_of_lt hp_pos)
      have h3 : ((p.toNat * 2 ^ (eSeq n) : ℕ) : ℤ) = ((pSeq n * q : ℕ) : ℤ) := by
        push_cast; rw [hp_eq]; exact hmul_int
      exact_mod_cast h3
    have hdvd : 2 ^ (eSeq n) ∣ pSeq n * q := ⟨p.toNat, by linarith⟩
    have hcop : Nat.Coprime (2 ^ (eSeq n)) (pSeq n) :=
      (Nat.coprime_two_left.mpr (pSeq_odd n)).pow_left (eSeq n)
    have hdvd_q : 2 ^ (eSeq n) ∣ q := hcop.dvd_of_dvd_mul_left hdvd
    have hq_ge_pow : (2 : ℝ) ^ (eSeq n) ≤ (q : ℝ) := by
      exact_mod_cast Nat.le_of_dvd hq hdvd_q
    have hgt := theta_sub_sSeq_gt n
    rw [heq, abs_of_pos (lt_trans (by positivity) hgt)]
    have h1 : ((q : ℝ) ^ theta)⁻¹ ≤ (((2 : ℝ) ^ (eSeq n)) ^ theta)⁻¹ :=
      inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hq_ge_pow (by linarith [theta_gt_three]))
    have h2 : (((2 : ℝ) ^ (eSeq n)) ^ theta)⁻¹ ≤ ((2 : ℝ) ^ (eSeq (n + 1)))⁻¹ := by
      rw [← Real.rpow_natCast (2 : ℝ) (eSeq n), ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast (2 : ℝ) (eSeq (n + 1))]
      exact inv_anti₀ (by positivity)
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
          rw [mul_comm]; exact le_of_lt (eSeq_succ_lt_theta_mul n)))
    have h3 : (1 : ℝ) / 2048 / (q : ℝ) ^ theta ≤ ((q : ℝ) ^ theta)⁻¹ := by
      rw [div_eq_mul_inv]
      have : (0 : ℝ) ≤ ((q : ℝ) ^ theta)⁻¹ := by positivity
      linarith
    linarith
  · -- Case 2: p / q ≠ sSeq n
    have hsep := one_div_le_abs_sub_sSeq p q n hq heq
    have htri : |sSeq n - (p : ℝ) / (q : ℝ)| - |theta - sSeq n| ≤ |theta - (p : ℝ) / (q : ℝ)| := by
      have h := abs_sub_le (sSeq n) theta ((p : ℝ) / (q : ℝ))
      rw [abs_sub_comm (sSeq n) theta] at h
      linarith
    have htail_lt := abs_theta_sub_sSeq_lt n
    have hhalf : 1 / (2 * (q : ℝ) * (2 : ℝ) ^ (eSeq n)) ≤ |theta - (p : ℝ) / (q : ℝ)| := by
      have hsplit : 1 / ((q : ℝ) * (2 : ℝ) ^ (eSeq n)) - 1 / (2 * (q : ℝ) * (2 : ℝ) ^ (eSeq n)) =
          1 / (2 * (q : ℝ) * (2 : ℝ) ^ (eSeq n)) := by
        have h1 : (q : ℝ) ≠ 0 := hq_pos.ne'
        have h2 : (2 : ℝ) ^ (eSeq n) ≠ 0 := by positivity
        field_simp; ring
      linarith
    -- Now bound 2 * q * 2^(eSeq n) ≤ 2048 * q^theta
    have hq_cube : (q : ℝ) ^ (3 : ℕ) ≤ (q : ℝ) ^ theta := by
      rw [← Real.rpow_natCast (q : ℝ) 3]
      have h3 : ((3 : ℕ) : ℝ) ≤ theta := by push_cast; exact le_of_lt theta_gt_three
      exact Real.rpow_le_rpow_of_exponent_le hq_ge_one h3
    by_cases hn0 : n = 0
    · have hden_le : 2 * (q : ℝ) * (2 : ℝ) ^ (eSeq n) ≤ 2048 * (q : ℝ) ^ theta := by
        rw [hn0, eSeq_zero]
        norm_num
        have hq_one : (q : ℝ) ^ (1 : ℝ) ≤ (q : ℝ) ^ theta :=
          Real.rpow_le_rpow_of_exponent_le hq_ge_one (by linarith [theta_gt_three])
        simp only [Real.rpow_one] at hq_one
        linarith
      have hfinal := inv_2048_le hq_pos hden_le
      linarith
    · have hmin := Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hn0) Nat.one_pos)
      push Not at hmin
      have hprev : n - 1 + 1 = n := Nat.sub_add_cancel (Nat.pos_of_ne_zero hn0)
      rw [hprev] at hmin
      have he_le : eSeq n ≤ 2 * (eSeq n - eSeq (n - 1)) := by
        have h3 := eSeq_succ_ge_three_mul (n - 1)
        rw [hprev] at h3
        omega
      have hpow_le : 2 ^ (eSeq n) ≤ (2 ^ (eSeq n - eSeq (n - 1))) ^ 2 := by
        rw [← pow_mul, mul_comm]
        exact Nat.pow_le_pow_right (by norm_num) he_le
      have hpow_lt : 2 ^ (eSeq n) < (4 * q) ^ 2 :=
        lt_of_le_of_lt hpow_le (Nat.pow_lt_pow_left hmin (by norm_num))
      have hpow_r : (2 : ℝ) ^ (eSeq n) ≤ 16 * (q : ℝ) ^ 2 := by
        have hcast : ((2 ^ (eSeq n) : ℕ) : ℝ) < (((4 * q) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hpow_lt
        push_cast at hcast
        nlinarith
      have hden_le : 2 * (q : ℝ) * (2 : ℝ) ^ (eSeq n) ≤ 2048 * (q : ℝ) ^ theta := by
        have h1 : 2 * (q : ℝ) * (2 : ℝ) ^ (eSeq n) ≤ 32 * (q : ℝ) ^ (3 : ℕ) := by
          have : 2 * (q : ℝ) * (16 * (q : ℝ) ^ 2) = 32 * (q : ℝ) ^ (3 : ℕ) := by ring
          nlinarith
        have h2 : (0 : ℝ) ≤ (q : ℝ) ^ theta := by positivity
        linarith
      have hfinal := inv_2048_le hq_pos hden_le
      linarith

end OMAProof_mo_249194

theorem OMA.solution : type_of% @OMA.S_mo_249194.main := by
  refine ⟨OMAProof_mo_249194.theta, OMAProof_mo_249194.theta_irrational, ?_⟩
  exact IsLeast.isGLB ⟨OMAProof_mo_249194.theta_mem_admissible,
    fun _ hm => OMAProof_mo_249194.theta_le_of_mem_admissible hm⟩
