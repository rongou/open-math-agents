import OMAReductions.R_oeis_a249061_R1

-- Reduction oeis-a249061.R1.H2.R2 of step oeis-a249061.R1.H2
-- Credit: @Eloitor

namespace OMA.R_oeis_a249061_R1_H2_R2
open Filter Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/- Write k = 8j+r, F(j) = n + k(k+1)/2. Choose a residue on which F
is 3 modulo 4. At scale N = t^10, split the von Mangoldt divisor sum
at t. Counting complete periods costs at most t^3 in total error.
All composite prime powers together carry weight at most t^9 for large t.
The two inputs below then force a prime value. -/

/-- Positivity of a local sum involving only square roots of the
discriminant modulo odd d. It is independent of the chosen shift r. -/
def H1 : Prop :=
  ∀ n : ℕ, 999 < n →
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ t : ℕ in atTop,
      δ ≤ ∑ d ∈ Icc 1 t with Odd d, (-(μ d : ℝ) * Real.log d) *
        (((range d).filter fun x => x^2 + 8*n ≡ 1 [MOD d]).card : ℝ) / d

/-- One-sided cancellation for the complementary divisors. Only one
residue class and arbitrarily large scales are needed for each n. -/
def H2 : Prop :=
  ∀ n : ℕ, 999 < n → ∃ r ∈ Icc 1 8, (n + r * (r+1) / 2) % 4 = 3 ∧
    ∀ ε : ℝ, 0 < ε → ∃ᶠ t : ℕ in atTop,
      (∑ j ∈ range (t^10), ∑ d ∈ (32*j^2 + (8*r+4)*j + (n + r*(r+1)/2)).divisors
        with t < d, (μ d : ℝ) * Real.log d) ≤ ε * (t : ℝ)^10

lemma shift (n : ℕ) : ∃ r ∈ Icc 1 8, (n + r*(r+1)/2) % 4 = 3 := by
  have hn := Nat.mod_lt n (by decide : 0 < 4)
  interval_cases h : n % 4
  · exact ⟨2, by decide, by omega⟩
  · exact ⟨3, by decide, by omega⟩
  · exact ⟨1, by decide, by omega⟩
  · exact ⟨7, by decide, by omega⟩

lemma shift_eq (n r j : ℕ) :
    n + (8*j+r) * (8*j+r+1) / 2 = 32*j^2 + (8*r+4)*j + (n + r*(r+1)/2) := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [mul_add, Nat.mul_div_cancel' (Nat.two_dvd_mul_add_one _), mul_add 2,
    mul_add 2 n, Nat.mul_div_cancel' (Nat.two_dvd_mul_add_one _)]
  ring


/-- The second difference is 64. Thus only 2 could divide all values,
and this is excluded by the choice of the constant coefficient. -/
lemma avoids_one (b c p : ℕ) (hc : c % 4 = 3) (hp : p.Prime) :
    ∃ j : ℕ, ¬p ∣ 32*j^2 + b*j + c := by
  by_contra! h
  have hc' : p ∣ c := by simpa using h 0
  have hd : p ∣ 64 := by
    have hu := dvd_add (h 2) hc'
    rw [show 32*2^2 + b*2 + c + c = 64 + 2*(32*1^2+b*1+c) by ring] at hu
    exact (Nat.dvd_add_left (dvd_mul_of_dvd_right (h 1) 2)).mp hu
  have h2 := hp.dvd_of_dvd_pow (show p ∣ 2^6 from hd)
  have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
  subst p
  omega

/-- No finite collection of primes can cover the triangular shifts:
even in a class excluding squares one can avoid every prime dividing M. -/
lemma avoid_finite (n M : ℕ) (hM : M ≠ 0) :
    ∃ k : ℕ, 0 < k ∧ (n + k*(k+1)/2) % 4 = 3 ∧ M.Coprime (n + k*(k+1)/2) := by
  obtain ⟨r, hr, hc⟩ := shift n
  let b := 8*r+4
  let c := n + r*(r+1)/2
  have ha (p : ℕ) : ∃ j : ℕ, p.Prime → ¬p ∣ 32*j^2 + b*j + c := by
    by_cases hp : p.Prime
    · obtain ⟨j, hj⟩ := avoids_one b c p hc hp
      exact ⟨j, fun _ => hj⟩
    · exact ⟨0, fun h => (hp h).elim⟩
  choose a ha' using ha
  obtain ⟨j, hj⟩ := Nat.chineseRemainderOfFinset a (fun p => p) M.primeFactors
    (fun p h => (Nat.prime_of_mem_primeFactors h).ne_zero)
    (fun _ hp _ hq hne => (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hne)
  have hr1 := (mem_Icc.mp hr).1
  refine ⟨8*j+r, by omega, ?_⟩
  rw [shift_eq]
  constructor
  · rw [show 32*j^2 + (8*r+4)*j + (n+r*(r+1)/2) = 4*(8*j^2 + (2*r+1)*j) + (n+r*(r+1)/2) by ring]
    omega
  · refine Nat.coprime_of_dvd (fun p hp hpm hdiv => ha' p hp ?_)
    have e : j ≡ a p [MOD p] := hj p (Nat.mem_primeFactors.mpr ⟨hp, hpm, hM⟩)
    exact ((((e.pow 2).mul_left 32).add (e.mul_left b)).add_right c).dvd_iff (dvd_refl p) |>.mp hdiv

/-- Completing the square gives an affine bijection between the local
roots for any shift and the square roots of 1 - 8n at every odd modulus. -/
lemma root_count (n r d : ℕ) (hd : Odd d) :
    ((range d).filter fun j => d ∣ 32*j^2 + (8*r+4)*j + (n + r*(r+1)/2)).card =
    ((range d).filter fun x => x^2 + 8*n ≡ 1 [MOD d]).card := by
  let f := fun j : ℕ => (16*j+(2*r+1)) % d
  have hc : d.Coprime 2 := Nat.coprime_two_right.mpr hd
  have h8 : d.Coprime 8 := hc.pow_right 3
  have h16 : d.Coprime 16 := hc.pow_right 4
  have hmap : Set.MapsTo f (range d) (range d) :=
    fun _ _ => mem_range.mpr (Nat.mod_lt _ hd.pos)
  have hinj : Set.InjOn f (range d) := by
    intro i hi j hj hij
    have e : 16*i+(2*r+1) ≡ 16*j+(2*r+1) [MOD d] := hij
    exact (Nat.ModEq.cancel_left_of_coprime h16 (e.add_right_cancel' _)).eq_of_lt_of_lt
      (mem_range.mp hi) (mem_range.mp hj)
  have hsur := surjOn_of_injOn_of_card_le f hmap hinj le_rfl
  have he (j : ℕ) :
      d ∣ 32*j^2 + (8*r+4)*j + (n + r*(r+1)/2) ↔ f j ^ 2 + 8*n ≡ 1 [MOD d] := by
    have h := ((Nat.mod_modEq (16*j+(2*r+1)) d).pow 2).add_right (8*n)
    have hsq : (16*j+(2*r+1))^2 + 8*n =
        8*(32*j^2 + (8*r+4)*j + (n + r*(r+1)/2)) + 1 := by
      have htri := Nat.mul_div_cancel' (Nat.two_dvd_mul_add_one r)
      linarith
    rw [hsq] at h
    refine ⟨fun hdiv => h.trans (Nat.add_modEq_right_iff.mpr (dvd_mul_of_dvd_right hdiv 8)),
      fun hroot => ?_⟩
    exact h8.dvd_of_dvd_mul_left
      (Nat.add_modEq_right_iff.mp (h.symm.trans hroot))
  refine card_bij (fun j _ => f j) ?_ ?_ ?_
  · intro j hj
    obtain ⟨hjd, hjp⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨hmap hjd, (he j).mp hjp⟩
  · intro i hi j hj e
    exact hinj (mem_filter.mp hi).1 (mem_filter.mp hj).1 e
  · intro x hx
    obtain ⟨hxd, hxp⟩ := mem_filter.mp hx
    obtain ⟨j, hj, rfl⟩ := hsur hxd
    exact ⟨j, mem_filter.mpr ⟨hj, (he j).mpr hxp⟩, rfl⟩

lemma local_roots (n r t : ℕ) (hc : (n + r*(r+1)/2) % 4 = 3) :
    (∑ d ∈ Icc 1 t, (-(μ d : ℝ) * Real.log d) *
      (((range d).filter fun j => d ∣ 32*j^2 + (8*r+4)*j + (n + r*(r+1)/2)).card : ℝ) / d) =
    ∑ d ∈ Icc 1 t with Odd d, (-(μ d : ℝ) * Real.log d) *
      (((range d).filter fun x => x^2 + 8*n ≡ 1 [MOD d]).card : ℝ) / d := by
  rw [sum_filter]
  apply sum_congr rfl
  intro d _
  by_cases hd : Odd d
  · rw [if_pos hd, root_count n r d hd]
  · have h2 : 2 ∣ d := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hd)
    have he : ((range d).filter fun j => d ∣ 32*j^2 + (8*r+4)*j + (n + r*(r+1)/2)) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro j hj
      have hh := h2.trans (mem_filter.mp hj).2
      rw [show 32*j^2 + (8*r+4)*j + (n+r*(r+1)/2) =
        4*(8*j^2+(2*r+1)*j) + (n+r*(r+1)/2) by ring] at hh
      omega
    rw [if_neg hd, he]
    simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/oeis-a305211.lean#L594-L615 (via LTS Wiki)
lemma count_periodic (Pr : ℕ → Prop) [DecidablePred Pr] (T : ℕ) (hper : ∀ k, Pr (k + T) ↔ Pr k)
    (t : ℕ) : ((range (T * t)).filter Pr).card = t * ((range T).filter Pr).card := by
  have hshift : ∀ t k, Pr (T * t + k) ↔ Pr k := by
    intro t
    induction t with
    | zero => intro k; simp
    | succ t ih =>
      intro k
      rw [show T * (t + 1) + k = (T * t + k) + T by ring, hper, ih]
  induction t with
  | zero => simp
  | succ t ih =>
    have e : ((range (T * t + T)).filter Pr).card
        = ((range (T * t)).filter Pr).card + ((range T).filter Pr).card := by
      rw [Finset.card_filter, Finset.sum_range_add, Finset.card_filter Pr (range (T * t)),
        Finset.card_filter Pr (range T)]
      congr 1
      apply Finset.sum_congr rfl
      intro x _
      simp only [hshift t x]
    rw [show T * (t + 1) = T * t + T by ring, e, ih]
    ring

lemma period_error (P : ℕ → Prop) [DecidablePred P] (d N : ℕ) (hd : 0 < d)
    (hp : ∀ j, P (j+d) ↔ P j) :
    |(((range N).filter P).card : ℝ) - (N:ℝ) * ((range d).filter P).card / d| ≤ d := by
  let q := N / d
  let a := ((range d).filter P).card
  let b := ((range N).filter P).card
  have ha : a ≤ d := (card_filter_le _ _).trans (card_range _).le
  have hlo : d * q ≤ N := by have := Nat.div_add_mod N d; unfold q; omega
  have hhi : N ≤ d * (q+1) := by
    rw [mul_add, mul_one]
    have := Nat.div_add_mod N d
    have := Nat.mod_lt N hd
    unfold q
    omega
  have hl : q * a ≤ b := by
    rw [show q * a = _ from (count_periodic P d hp q).symm]
    exact card_le_card (filter_subset_filter _ (range_mono hlo))
  have hu : b ≤ (q+1) * a := by
    rw [show (q+1) * a = _ from (count_periodic P d hp (q+1)).symm]
    exact card_le_card (filter_subset_filter _ (range_mono hhi))
  change |(b:ℝ) - N * (a:ℝ) / d| ≤ d
  have hd' : 0 < (d:ℝ) := by positivity
  have l : (q:ℝ) * a ≤ (N:ℝ) * a / d := by
    rw [le_div_iff₀ hd', mul_right_comm, mul_comm (q:ℝ)]
    exact_mod_cast Nat.mul_le_mul_right a hlo
  have u : (N:ℝ) * a / d ≤ ((q:ℝ)+1) * a := by
    rw [div_le_iff₀ hd', mul_right_comm, mul_comm ((q:ℝ)+1)]
    exact_mod_cast Nat.mul_le_mul_right a hhi
  have hl' : (q:ℝ) * a ≤ b := by exact_mod_cast hl
  have hu' : (b:ℝ) ≤ ((q:ℝ)+1)*a := by exact_mod_cast hu
  have ha' : (a:ℝ) ≤ d := by exact_mod_cast ha
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- In the nonsquare class three modulo four we can count all the
possible composite prime powers just by their bases and exponents. -/
lemma power_bound (t : ℕ) (ht : t^21 < 2^t) (S : Finset ℕ)
    (hS : ∀ m ∈ S, m ≤ t^21 ∧ m % 4 = 3 ∧ ¬m.Prime) :
    ∑ m ∈ S, vonMangoldt m ≤ (t:ℝ)^9 := by
  let U := S.filter IsPrimePow
  have sub : U ⊆ ((Icc 1 (t^7) ×ˢ range t).image fun x : ℕ × ℕ => x.1 ^ x.2) := by
    intro m hm
    obtain ⟨hs, hp⟩ := mem_filter.mp hm
    obtain ⟨hmle, hm4, hnp⟩ := hS m hs
    obtain ⟨p, e, pp, he, rfl⟩ := (isPrimePow_nat_iff m).mp hp
    have h3 : 3 ≤ e := by
      by_contra! h
      interval_cases e
      · exact hnp (by simpa using pp)
      · have hmod : p^2 % 4 = (p % 4) ^ 2 % 4 := Nat.pow_mod p 2 4
        have := Nat.mod_lt p (by decide : 0 < 4)
        interval_cases hres : p % 4 <;> norm_num at hmod <;> omega
    have hb : p ≤ t^7 := by
      apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
      rw [← pow_mul]
      exact (Nat.pow_le_pow_right pp.pos h3).trans hmle
    have he' : e < t := by
      by_contra! h
      exact ht.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) h).trans
        ((Nat.pow_le_pow_left pp.two_le e).trans hmle))
    exact mem_image.mpr ⟨(p,e), mem_product.mpr ⟨mem_Icc.mpr ⟨pp.pos, hb⟩, mem_range.mpr he'⟩, rfl⟩
  have hcard : U.card ≤ t^7 * t := by
    apply (card_le_card sub).trans
    apply card_image_le.trans
    simp [card_product, Nat.card_Icc]
  have hsum : ∑ m ∈ U, vonMangoldt m = ∑ m ∈ S, vonMangoldt m := by
    apply sum_subset (filter_subset _ _)
    intro m hm hn
    exact vonMangoldt_eq_zero_iff.mpr (fun hp => hn (mem_filter.mpr ⟨hm, hp⟩))
  rw [← hsum]
  calc
    _ ≤ U.card • (t:ℝ) := by
      apply sum_le_card_nsmul
      intro m hm
      obtain ⟨hs, hp⟩ := mem_filter.mp hm
      have hm2 := (hS m hs).1.trans ht.le
      have hm0 : 0 < (m:ℝ) := by exact_mod_cast hp.pos
      refine vonMangoldt_le_log.trans ((Real.log_le_log hm0
        (show (m:ℝ) ≤ 2^t by exact_mod_cast hm2)).trans ?_)
      rw [Real.log_pow]
      nlinarith [Real.log_two_lt_d9, Nat.cast_nonneg (α := ℝ) t]
    _ ≤ ((t:ℝ)^7 * t) * t := by
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = _ := by ring

lemma split_weight (m t : ℕ) (hm : m ≠ 0) :
    vonMangoldt m + (∑ d ∈ m.divisors with t < d, (μ d : ℝ) * Real.log d) =
      ∑ d ∈ Icc 1 t, if d ∣ m then -(μ d : ℝ) * Real.log d else 0 := by
  have he : (m.divisors.filter fun d => ¬t < d) = ((Icc 1 t).filter fun d => d ∣ m) := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, mem_Icc, not_lt, hm, ne_eq, not_false_eq_true,
      and_true]
    exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 (Nat.pos_of_ne_zero hm), h.2⟩, h.1⟩,
      fun h => ⟨h.2, h.1.2⟩⟩
  have h := sum_filter_add_sum_filter_not m.divisors (fun d => t < d)
    (fun d => (μ d : ℝ) * Real.log d)
  have hlog : (∑ d ∈ m.divisors, (μ d : ℝ) * Real.log d) = -vonMangoldt m :=
    sum_moebius_mul_log_eq
  rw [he, hlog] at h
  rw [← sum_filter]
  simp only [neg_mul, sum_neg_distrib]
  linarith

lemma split_sum (F : ℕ → ℕ) (hF : ∀ j, F j ≠ 0) (t N : ℕ) :
    (∑ j ∈ range N, vonMangoldt (F j)) +
      (∑ j ∈ range N, ∑ d ∈ (F j).divisors with t < d, (μ d : ℝ) * Real.log d) =
      ∑ d ∈ Icc 1 t, (-(μ d : ℝ) * Real.log d) *
        (((range N).filter fun j => d ∣ F j).card : ℝ) := by
  rw [← sum_add_distrib]
  simp_rw [split_weight _ t (hF _)]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

lemma local_error (F : ℕ → ℕ) (hper : ∀ d j, d ∣ F (j+d) ↔ d ∣ F j) (t N : ℕ) :
    |(∑ d ∈ Icc 1 t, (-(μ d : ℝ) * Real.log d) *
      (((range N).filter fun j => d ∣ F j).card : ℝ)) -
    (N : ℝ) * (∑ d ∈ Icc 1 t, (-(μ d : ℝ) * Real.log d) *
      (((range d).filter fun j => d ∣ F j).card : ℝ) / d)| ≤ (t:ℝ)^3 := by
  rw [mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_card_nsmul _ _ ((t:ℝ)^2) ?_).trans ?_
  · intro d hd
    obtain ⟨hd1, hdt⟩ := mem_Icc.mp hd
    have hm : |-(μ d : ℝ)| ≤ 1 := by
      rw [abs_neg]
      exact_mod_cast (abs_moebius_le_one (n := d))
    have hl : |Real.log d| ≤ t := by
      rw [abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hd1))]
      exact (Real.log_le_self (by positivity)).trans (by exact_mod_cast hdt)
    have he := period_error (fun j => d ∣ F j) d N hd1 (hper d)
    let w := -(μ d : ℝ) * Real.log d
    let a := (((range N).filter fun j => d ∣ F j).card : ℝ)
    let b := (((range d).filter fun j => d ∣ F j).card : ℝ)
    change |w * a - N * (w * b / d)| ≤ _
    rw [show w * a - N * (w * b / d) = w * (a - N * b / d) by ring, abs_mul]
    have hw : |w| ≤ t := by
      unfold w
      rw [abs_mul]
      simpa using mul_le_mul hm hl (abs_nonneg _) zero_le_one
    rw [sq]
    exact mul_le_mul hw (he.trans (by exact_mod_cast hdt)) (abs_nonneg _) (by positivity)
  · simp only [nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
    exact le_of_eq (by ring)

lemma quadratic_bound (b c j t : ℕ) (ht : 32 + b + c ≤ t) (hj : j < t^10) :
    32*j^2 + b*j + c ≤ t^21 := by
  have ht0 : 0 < t := by omega
  have hj2 : j^2 ≤ t^20 := by
    have := Nat.pow_le_pow_left hj.le 2
    rwa [← pow_mul] at this
  have hj1 : j ≤ t^20 := hj.le.trans (Nat.pow_le_pow_right ht0 (by decide))
  calc
    _ ≤ 32*t^20 + b*t^20 + c*t^20 := by
      exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hj2)
        (Nat.mul_le_mul_left _ hj1)) (Nat.le_mul_of_pos_right _ (by positivity))
    _ = (32+b+c)*t^20 := by ring
    _ ≤ t*t^20 := Nat.mul_le_mul_right _ ht
    _ = _ := by ring

lemma exp_bound : ∀ᶠ t : ℕ in atTop, t^21 < 2^t := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 21 (show (1:ℝ) < 2 by norm_num)
  filter_upwards [h.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t ht
  change (t:ℝ)^21 / 2^t < 1 at ht
  rw [div_lt_iff₀ (by positivity), one_mul] at ht
  exact_mod_cast ht

lemma mass_gap (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ t : ℕ in atTop, (t:ℝ)^9 + δ/2 * (t:ℝ)^10 + (t:ℝ)^3 < (t:ℝ)^10 * δ := by
  filter_upwards [eventually_ge_atTop (1:ℕ),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop (4/δ))] with t ht ht'
  have ht1 : (1:ℝ) ≤ t := by exact_mod_cast ht
  have h3 : (t:ℝ)^3 ≤ (t:ℝ)^9 := pow_le_pow_right₀ ht1 (by decide)
  have he : 4 < (t:ℝ)*δ := (div_lt_iff₀ hd).mp ht'
  have hp : 0 < (t:ℝ) := by linarith
  linarith [mul_lt_mul_of_pos_left he (show 0 < (t:ℝ)^9 by positivity)]

theorem main : H1 → H2 → OMA.R_oeis_a249061_R1.H2 := by
  intro hlocal htail n hn
  obtain ⟨r, hr, hres, hlarge⟩ := htail n hn
  obtain ⟨δ, hd, hsmall⟩ := hlocal n hn
  let b := 8*r+4
  let c := n + r*(r+1)/2
  let F := fun j : ℕ => 32*j^2 + b*j + c
  have hnz : ∀ j, F j ≠ 0 := by
    intro j
    unfold F c
    omega
  have hper : ∀ d j, d ∣ F (j+d) ↔ d ∣ F j := by
    intro d j
    have hj : j+d ≡ j [MOD d] := Nat.add_modEq_right
    exact ((((hj.pow 2).mul_left 32).add (hj.mul_left b)).add_right c).dvd_iff (dvd_refl d)
  have hinj : Function.Injective F := by
    have hmono : StrictMono F := by
      intro i j hij
      unfold F
      have hh := Nat.pow_le_pow_left hij.le 2
      have hb := Nat.mul_lt_mul_of_pos_left hij (show 0 < b by unfold b; omega)
      omega
    exact hmono.injective
  obtain ⟨t, htail', hlocal', hexp, hgap, hsize⟩ :=
    ((hlarge (δ/2) (by positivity)).and_eventually
      (hsmall.and (exp_bound.and ((mass_gap δ hd).and (eventually_ge_atTop (32+b+c)))))).exists
  by_contra hnone
  have hub : ∑ j ∈ range (t^10), vonMangoldt (F j) ≤ (t:ℝ)^9 := by
    rw [← sum_image hinj.injOn]
    apply power_bound t hexp
    intro m hm
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hm
    refine ⟨quadratic_bound b c j t hsize (mem_range.mp hj), ?_, ?_⟩
    · change (32*j^2 + (8*r+4)*j + c) % 4 = 3
      rw [show 32*j^2 + (8*r+4)*j + c = 4*(8*j^2 + (2*r+1)*j) + c by ring]
      change c % 4 = 3 at hres
      omega
    · intro hp
      have hr1 := (mem_Icc.mp hr).1
      exact hnone ⟨8*j+r, by omega, by rw [shift_eq]; exact hp⟩
  have he := (abs_le.mp (local_error F hper t (t^10))).1
  rw [← split_sum F hnz, Nat.cast_pow] at he
  rw [← local_roots n r t hres] at hlocal'
  have hl := mul_le_mul_of_nonneg_left hlocal' (show 0 ≤ (t:ℝ)^10 by positivity)
  dsimp only [F, b, c] at hub he
  linarith only [he, hl, hub, htail', hgap]

end OMA.R_oeis_a249061_R1_H2_R2
