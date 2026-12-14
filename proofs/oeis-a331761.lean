import OMAStatements.S_oeis_a331761

/-! a(n) = sum over d of mu(d) * S_d(n)^2 (Moebius inversion of gcd(i,j) = 2), where
S_d(n) = sum of (n+1-i) over multiples i of 2d, |S_d(n) - n^2/(4d)| <= n. With the harmonic
bound this gives a(n)/n^4 -> L/16, L = sum mu(d)/d^2 = 1/zeta(2) = 6/Pi^2, so C = 3/8. -/

namespace A331761Aux
open Finset Real

noncomputable def mr (d : ℕ) : ℝ := (ArithmeticFunction.moebius d : ℝ)

lemma mr_abs (d : ℕ) : |mr d| ≤ 1 := by
  unfold mr
  have := ArithmeticFunction.abs_moebius_le_one (n := d)
  exact_mod_cast this

lemma summ : Summable (fun d : ℕ => mr d / (d : ℝ) ^ 2) := by
  refine Summable.of_norm_bounded (g := fun d : ℕ => 1 / (d : ℝ) ^ 2) hasSum_zeta_two.summable ?_
  intro d
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (by positivity : (0:ℝ) ≤ (d:ℝ)^2)]
  exact div_le_div_of_nonneg_right (mr_abs d) (by positivity)

noncomputable def L : ℝ := ∑' d : ℕ, mr d / (d : ℝ) ^ 2

lemma L_eq : L = 6 / π ^ 2 := by
  have h1 := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius (s := 2) (by norm_num)
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta (by norm_num), riemannZeta_two] at h1
  have h2 : LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) 2 = ((L : ℝ) : ℂ) := by
    unfold LSeries L
    rw [Complex.ofReal_tsum]
    congr 1; funext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [LSeries.term, mr]
    · rw [LSeries.term_of_ne_zero (by omega)]
      simp only [mr]
      push_cast
      congr 1
      exact_mod_cast (Complex.cpow_natCast (n : ℂ) 2)
  rw [h2] at h1
  have hpi : (π : ℂ) ^ 2 ≠ 0 := by
    have := Real.pi_pos; exact_mod_cast (pow_ne_zero 2 this.ne')
  have h3 : ((L : ℝ) : ℂ) = ((6 / π ^ 2 : ℝ) : ℂ) := by
    push_cast
    field_simp at h1 ⊢
    linear_combination h1
  exact_mod_cast h3


noncomputable def w (n i : ℕ) : ℝ := (n : ℝ) + 1 - i

noncomputable def S (n d : ℕ) : ℝ := ∑ i ∈ Icc 1 n, if 2 * d ∣ i then w n i else 0

lemma divsum (h : ℕ) (hh : 1 ≤ h) (n : ℕ) (hn : h ≤ n) :
    ∑ d ∈ Icc 1 n, (if d ∣ h then mr d else 0) = if h = 1 then 1 else 0 := by
  rw [← Finset.sum_filter]
  have e : (Icc 1 n).filter (· ∣ h) = h.divisors := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨_, hd⟩; exact ⟨hd, by omega⟩
    · rintro ⟨hd, _⟩
      have := Nat.le_of_dvd (by omega) hd
      have := Nat.pos_of_dvd_of_pos hd (by omega)
      exact ⟨⟨by omega, by omega⟩, hd⟩
  rw [e]
  have h1 := congrArg (fun f : ArithmeticFunction ℤ => (f h : ℝ))
    (ArithmeticFunction.moebius_mul_coe_zeta)
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h1
  push_cast at h1
  simp only [mr]
  rw [h1]

lemma indic (n i j : ℕ) (hi : i ∈ Icc 1 n) (hj : j ∈ Icc 1 n) :
    ∑ d ∈ Icc 1 n, mr d * ((if 2 * d ∣ i then 1 else 0) * (if 2 * d ∣ j then 1 else 0)) =
      (if Nat.gcd i j = 2 then (1 : ℝ) else 0) := by
  rw [Finset.mem_Icc] at hi hj
  have hg : 1 ≤ Nat.gcd i j := Nat.gcd_pos_of_pos_left _ (by omega)
  have hgn : Nat.gcd i j ≤ n := le_trans (Nat.gcd_le_left _ (by omega)) hi.2
  have e1 : ∀ d, ((if 2 * d ∣ i then (1:ℝ) else 0) * (if 2 * d ∣ j then 1 else 0)) =
      if 2 * d ∣ Nat.gcd i j then 1 else 0 := by
    intro d
    by_cases h1 : 2 * d ∣ i <;> by_cases h2 : 2 * d ∣ j <;> simp [h1, h2, Nat.dvd_gcd_iff]
  simp only [e1, mul_ite, mul_one, mul_zero]
  by_cases h2 : 2 ∣ Nat.gcd i j
  · obtain ⟨h, hh⟩ := h2
    have e2 : ∀ d, (2 * d ∣ Nat.gcd i j ↔ d ∣ h) := by
      intro d; rw [hh]; exact Nat.mul_dvd_mul_iff_left (by norm_num)
    simp only [e2]
    rw [divsum h (by omega) n (by omega)]
    rw [hh]
    by_cases h3 : h = 1 <;> simp [h3]
  · have e2 : ∀ d, ¬ (2 * d ∣ Nat.gcd i j) := fun d hd => h2 (dvd_trans (dvd_mul_right 2 d) hd)
    simp only [e2, if_false, Finset.sum_const_zero]
    rw [if_neg]
    intro h; rw [h] at h2; exact h2 dvd_rfl

lemma a_eq (n : ℕ) : (OMA.S_oeis_a331761.a n : ℝ) = ∑ d ∈ Icc 1 n, mr d * (S n d) ^ 2 := by
  unfold OMA.S_oeis_a331761.a
  push_cast
  have e : ∀ i ∈ Icc 1 n, ∀ j ∈ Icc 1 n,
      (if Nat.gcd i j = 2 then ((n + 1 - i : ℕ) : ℝ) * ((n + 1 - j : ℕ) : ℝ) else 0) =
      ∑ d ∈ Icc 1 n, mr d * ((if 2 * d ∣ i then w n i else 0) * (if 2 * d ∣ j then w n j else 0)) := by
    intro i hi j hj
    have h := indic n i j hi hj
    rw [Finset.mem_Icc] at hi hj
    have hw : ((n + 1 - i : ℕ) : ℝ) * ((n + 1 - j : ℕ) : ℝ) = w n i * w n j := by
      unfold w; push_cast [Nat.cast_sub (by omega : i ≤ n + 1), Nat.cast_sub (by omega : j ≤ n + 1)]
      ring
    have e3 : ∀ d ∈ Icc 1 n, mr d * ((if 2 * d ∣ i then w n i else 0) * (if 2 * d ∣ j then w n j else 0)) =
        (mr d * ((if 2 * d ∣ i then 1 else 0) * (if 2 * d ∣ j then 1 else 0))) * (w n i * w n j) := by
      intro d _; split_ifs <;> ring
    rw [Finset.sum_congr rfl e3, ← Finset.sum_mul, h, hw]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj => e i hi j hj))]
  have r : ∀ d ∈ Icc 1 n, mr d * S n d ^ 2 = ∑ i ∈ Icc 1 n, ∑ j ∈ Icc 1 n,
      mr d * ((if 2 * d ∣ i then w n i else 0) * (if 2 * d ∣ j then w n j else 0)) := by
    intro d _
    rw [sq, S, Finset.sum_mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl r]
  symm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]


lemma reidx (c n : ℕ) (hc : 0 < c) (g : ℕ → ℝ) :
    ∑ i ∈ Icc 1 n, (if c ∣ i then g i else 0) = ∑ k ∈ Icc 1 (n / c), g (c * k) := by
  rw [← Finset.sum_filter]
  have e : (Icc 1 n).filter (c ∣ ·) = (Icc 1 (n / c)).image (c * ·) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨k, rfl⟩⟩
      refine ⟨k, ⟨?_, ?_⟩, rfl⟩
      · rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp at h1
        · exact hk
      · rw [Nat.le_div_iff_mul_le hc]; linarith [mul_comm c k]
    · rintro ⟨k, ⟨h1, h2⟩, rfl⟩
      rw [Nat.le_div_iff_mul_le hc] at h2
      refine ⟨⟨?_, by linarith [mul_comm c k]⟩, dvd_mul_right c k⟩
      nlinarith
  rw [e, Finset.sum_image]
  intro x _ y _ hxy
  exact Nat.eq_of_mul_eq_mul_left hc hxy

lemma closed (n d K : ℕ) :
    ∑ k ∈ Icc 1 K, w n (2 * d * k) = (K : ℝ) * (n + 1) - d * K * (K + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    unfold w; push_cast; ring

lemma S_eq (n d : ℕ) (hd : 0 < d) :
    S n d = ((n / (2 * d) : ℕ) : ℝ) * (n + 1) - d * (n / (2 * d) : ℕ) * ((n / (2 * d) : ℕ) + 1) := by
  unfold S
  rw [reidx (2 * d) n (by omega), closed]

lemma S_bound (n d : ℕ) (hd : 1 ≤ d) (hdn : d ≤ n) :
    |S n d - (n : ℝ) ^ 2 / (4 * d)| ≤ (n : ℝ) := by
  rw [S_eq n d (by omega)]
  set K := n / (2 * d) with hK
  have h1 : 2 * d * K ≤ n := Nat.mul_div_le n (2 * d)
  have h2 : n < 2 * d * (K + 1) := by
    rw [hK]; exact Nat.lt_mul_div_succ n (show 0 < 2 * d by omega)
  have r1 : (2 * d * K : ℝ) ≤ n := by exact_mod_cast h1
  have r2 : (n : ℝ) < 2 * d * (K + 1) := by exact_mod_cast h2
  have rd : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have rdn : (d : ℝ) ≤ n := by exact_mod_cast hdn
  have rK : (0 : ℝ) ≤ K := by positivity
  rw [abs_le]
  have hd4 : (0 : ℝ) < 4 * d := by positivity
  constructor
  · rw [← sub_nonneg]
    have : (K : ℝ) * (n + 1) - d * K * (K + 1) - n ^ 2 / (4 * d) - -n =
        ((4 * d) * (K * (n + 1) - d * K * (K + 1) + n) - n ^ 2) / (4 * d) := by
      field_simp; ring
    rw [this]; apply div_nonneg _ hd4.le
    nlinarith [mul_nonneg rK (sub_nonneg.2 rd), mul_nonneg (sub_nonneg.2 r1) (sub_nonneg.2 r1),
      mul_nonneg (sub_nonneg.2 r1) (sub_nonneg.2 r2.le)]
  · rw [← sub_nonneg]
    have : (n : ℝ) - ((K : ℝ) * (n + 1) - d * K * (K + 1) - n ^ 2 / (4 * d)) =
        ((4 * d) * (n - (K * (n + 1) - d * K * (K + 1))) + n ^ 2) / (4 * d) := by
      field_simp; ring
    rw [this]; apply div_nonneg _ hd4.le
    nlinarith [mul_nonneg rK (sub_nonneg.2 rd), mul_nonneg (sub_nonneg.2 r1) (sub_nonneg.2 r1),
      mul_nonneg (sub_nonneg.2 r1) (sub_nonneg.2 r2.le)]


lemma sq_diff (n d : ℕ) (hd : 1 ≤ d) (hdn : d ≤ n) :
    |mr d * (S n d ^ 2 - ((n : ℝ) ^ 2 / (4 * d)) ^ 2)| ≤ (n : ℝ) ^ 3 / 2 * (1 / d) + (n : ℝ) ^ 2 := by
  have hb := S_bound n d hd hdn
  set y := (n : ℝ) ^ 2 / (4 * d) with hy
  have hy0 : 0 ≤ y := by positivity
  have hS : |S n d + y| ≤ n + 2 * y := by
    calc |S n d + y| = |(S n d - y) + 2 * y| := by ring_nf
      _ ≤ |S n d - y| + |2 * y| := abs_add_le _ _
      _ ≤ n + 2 * y := by rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * y)]; linarith
  have e : S n d ^ 2 - y ^ 2 = (S n d - y) * (S n d + y) := by ring
  rw [abs_mul, e, abs_mul]
  have hm := mr_abs d
  have h0 : (0 : ℝ) ≤ n := by positivity
  have hp : |S n d - y| * |S n d + y| ≤ n * (n + 2 * y) :=
    mul_le_mul hb hS (abs_nonneg _) h0
  have rd : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have e2 : (n : ℝ) * (n + 2 * y) = (n : ℝ) ^ 3 / 2 * (1 / d) + (n : ℝ) ^ 2 := by
    rw [hy]; field_simp; ring
  rw [← e2]
  calc |mr d| * (|S n d - y| * |S n d + y|) ≤ 1 * (n * (n + 2 * y)) :=
        mul_le_mul hm hp (by positivity) zero_le_one
    _ = _ := one_mul _

noncomputable def P (n : ℕ) : ℝ := ∑ d ∈ Icc 1 n, mr d / (d : ℝ) ^ 2

lemma est (n : ℕ) :
    |(OMA.S_oeis_a331761.a n : ℝ) - (n : ℝ) ^ 4 / 16 * P n| ≤
      (n : ℝ) ^ 3 / 2 * (1 + Real.log n) + (n : ℝ) ^ 3 := by
  rw [a_eq, P, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have e : ∀ d ∈ Icc 1 n, mr d * S n d ^ 2 - (n : ℝ) ^ 4 / 16 * (mr d / (d : ℝ) ^ 2) =
      mr d * (S n d ^ 2 - ((n : ℝ) ^ 2 / (4 * d)) ^ 2) := by
    intro d hd
    rw [Finset.mem_Icc] at hd
    have h1 : (1:ℝ) ≤ d := by exact_mod_cast hd.1
    have : (d : ℝ) ≠ 0 := by linarith
    field_simp; ring
  rw [Finset.sum_congr rfl e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hle : ∀ d ∈ Icc 1 n, |mr d * (S n d ^ 2 - ((n : ℝ) ^ 2 / (4 * d)) ^ 2)| ≤
      (n : ℝ) ^ 3 / 2 * (1 / d) + (n : ℝ) ^ 2 := by
    intro d hd
    rw [Finset.mem_Icc] at hd
    exact sq_diff n d hd.1 hd.2
  refine (Finset.sum_le_sum hle).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc]
  have hH : ∑ d ∈ Icc 1 n, (1 / (d : ℝ)) ≤ 1 + Real.log n := by
    have h := harmonic_le_one_add_log n
    rw [harmonic_eq_sum_Icc] at h
    push_cast at h
    simpa [one_div] using h
  have h0 : (0 : ℝ) ≤ (n : ℝ) ^ 3 / 2 := by positivity
  have := mul_le_mul_of_nonneg_left hH h0
  simp only [nsmul_eq_mul]
  have e3 : ((n + 1 - 1 : ℕ) : ℝ) * (n : ℝ) ^ 2 = (n : ℝ) ^ 3 := by
    simp; ring
  rw [e3]; linarith


lemma Icc_range (g : ℕ → ℝ) (h0 : g 0 = 0) (n : ℕ) :
    ∑ d ∈ Icc 1 n, g d = ∑ d ∈ range (n + 1), g d := by
  induction n with
  | zero => simp [h0]
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ _ (n + 1)]

lemma P_tendsto : Filter.Tendsto P Filter.atTop (nhds L) := by
  have h := summ.hasSum.tendsto_sum_nat
  have h2 := h.comp (Filter.tendsto_add_atTop_nat 1)
  refine h2.congr (fun n => ?_)
  simp only [Function.comp, P]
  rw [Icc_range _ (by simp [mr]) n]

lemma logdiv : Filter.Tendsto (fun n : ℕ => Real.log n / n) Filter.atTop (nhds 0) := by
  have h := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  exact h.comp tendsto_natCast_atTop_atTop

lemma ratio_tendsto : Filter.Tendsto (fun n : ℕ => (OMA.S_oeis_a331761.a n : ℝ) / (n : ℝ) ^ 4)
    Filter.atTop (nhds (L / 16)) := by
  have hQ : Filter.Tendsto (fun n : ℕ => (OMA.S_oeis_a331761.a n : ℝ) / (n : ℝ) ^ 4 - P n / 16)
      Filter.atTop (nhds 0) := by
    have hb : Filter.Tendsto (fun n : ℕ => (3 / 2) * (1 / (n : ℝ)) + (1 / 2) * (Real.log n / n))
        Filter.atTop (nhds 0) := by
      have h1 := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (3 / 2 : ℝ)
      have h2 := logdiv.const_mul (1 / 2 : ℝ)
      simpa using h1.add h2
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall (fun n => norm_nonneg _)) ?_ hb
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hpos : (0 : ℝ) < (n : ℝ) ^ 4 := by positivity
    have e := est n
    rw [Real.norm_eq_abs]
    have e2 : (OMA.S_oeis_a331761.a n : ℝ) / (n : ℝ) ^ 4 - P n / 16 =
        ((OMA.S_oeis_a331761.a n : ℝ) - (n : ℝ) ^ 4 / 16 * P n) / (n : ℝ) ^ 4 := by
      field_simp
    rw [e2, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    have e3 : ((3 / 2) * (1 / (n : ℝ)) + (1 / 2) * (Real.log n / n)) * (n : ℝ) ^ 4 =
        (n : ℝ) ^ 3 / 2 * (1 + Real.log n) + (n : ℝ) ^ 3 := by
      field_simp; ring
    rw [e3]; exact e
  have := hQ.add (P_tendsto.div_const 16)
  simpa using this

end A331761Aux

open A331761Aux in
theorem OMA.solution : type_of% @OMA.S_oeis_a331761.main := by
  refine ⟨3 / 8, by norm_num, by norm_num, ?_⟩
  apply Asymptotics.isEquivalent_of_tendsto_one
  have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_pos.ne'
  have h := ratio_tendsto.const_mul (8 * Real.pi ^ 2 / 3)
  rw [L_eq] at h
  have e : 8 * Real.pi ^ 2 / 3 * (6 / Real.pi ^ 2 / 16) = 1 := by field_simp; ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn' : (n : ℝ) ≠ 0 := by have : (1 : ℝ) ≤ n := by exact_mod_cast hn
                               linarith
  simp only [Pi.div_apply]
  field_simp

-- The statement statements/oeis-a331761.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).
