import OMAReductions.R_OeisA34693_exists_k_stronger_R3

/-!
Bounds the composite von Mangoldt mass in the residue class 1. Square roots are counted
by complementary divisors of the modulus. Nonsquare prime powers are grouped by their
prime base, where only odd exponents at least three contribute.
-/

open Finset

namespace MangSquare

private def leftFactor (n t : ℕ) := n.gcd (t - 1)

private def rightFactor (n t : ℕ) := n / leftFactor n t

private theorem factor_mul (n t : ℕ) :
    leftFactor n t * rightFactor n t = n :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_left n (t - 1))

private theorem factor_specs {n t : ℕ} (hn : 0 < n) (ht : t ^ 2 % n = 1) :
    leftFactor n t ∣ t - 1 ∧ rightFactor n t ∣ t + 1 := by
  have ht1 : 1 ≤ t := by
    by_contra! h
    interval_cases t
    simp at ht
  have hn1 : 1 < n := ht ▸ Nat.mod_lt _ hn
  have hsq : 1 ≡ t^2 [MOD n] := by
    change 1 % n = t^2 % n
    rw [ht, Nat.mod_eq_of_lt hn1]
  have hmul : n ∣ (t - 1) * (t + 1) := by
    have h := (Nat.modEq_iff_dvd' (b := t^2) (by nlinarith : 1 ≤ t^2)).mp hsq
    convert h using 1
    zify [ht1, (show 1 ≤ t^2 by nlinarith)]
    ring
  have hcong : (t - 1) * (t + 1) ≡ (t - 1) * 0 [MOD n] := by
    simpa using hmul.modEq_zero_nat
  exact ⟨Nat.gcd_dvd_right _ _, (hcong.cancel_left_div_gcd hn).symm.dvd'⟩

theorem factors_determine_double {n t u : ℕ} (hn : 0 < n)
    (ht : t ^ 2 % n = 1) (hu : u ^ 2 % n = 1)
    (hd : leftFactor n t = leftFactor n u) :
    2*t ≡ 2*u [MOD n] := by
  obtain ⟨htd, hte⟩ := factor_specs hn ht
  obtain ⟨hud, hue⟩ := factor_specs hn hu
  have he : rightFactor n t = rightFactor n u := by simp [rightFactor, hd]
  rw [← hd] at hud
  rw [← he] at hue
  have ht1 : t - 1 + 1 = t := by
    have : t ≠ 0 := by rintro rfl; simp at ht
    omega
  have hu1 : u - 1 + 1 = u := by
    have : u ≠ 0 := by rintro rfl; simp at hu
    omega
  have hdl : t ≡ u [MOD leftFactor n t] := by
    simpa [ht1, hu1] using (htd.modEq_zero_nat.trans hud.modEq_zero_nat.symm).add_right 1
  have hel : t ≡ u [MOD rightFactor n t] :=
    Nat.ModEq.add_right_cancel' 1 (hte.modEq_zero_nat.trans hue.modEq_zero_nat.symm)
  let g := (leftFactor n t).gcd (rightFactor n t)
  have hg2 : g ∣ 2 := by
    have h1 := (Nat.gcd_dvd_left (leftFactor n t) (rightFactor n t)).trans htd
    have h2 := (Nat.gcd_dvd_right (leftFactor n t) (rightFactor n t)).trans hte
    convert Nat.dvd_sub h2 h1 using 1
    omega
  have hg : g * (leftFactor n t).lcm (rightFactor n t) = n :=
    (Nat.gcd_mul_lcm _ _).trans (factor_mul n t)
  obtain ⟨k, hk⟩ := hg2
  have h := (Nat.mod_lcm hdl hel).mul_left' g
  rw [hg] at h
  rw [hk, mul_comm g k, mul_assoc, mul_assoc]
  exact h.mul_left k

private def encode (n t : ℕ) : ℕ × Bool × ℕ :=
  if leftFactor n t ≤ n.sqrt then (leftFactor n t, false, (2*t)/n)
  else (rightFactor n t, true, (2*t)/n)

private theorem encode_injOn (n : ℕ) (hn : 0 < n) :
    (((range n).filter (fun t => t^2 % n = 1) : Finset ℕ) : Set ℕ).InjOn (encode n) := by
  intro t ht u hu htu
  obtain ⟨htn, htroot⟩ := mem_filter.mp (show t ∈ (range n).filter _ from ht)
  obtain ⟨hun, huroot⟩ := mem_filter.mp (show u ∈ (range n).filter _ from hu)
  have hleft : leftFactor n t = leftFactor n u := by
    by_cases ht' : leftFactor n t ≤ n.sqrt <;> by_cases hu' : leftFactor n u ≤ n.sqrt
    · simpa [encode, ht', hu'] using congrArg Prod.fst htu
    · have hh := congrArg (fun x : ℕ × Bool × ℕ => x.2.1) htu
      simp [encode, ht', hu'] at hh
    · have hh := congrArg (fun x : ℕ × Bool × ℕ => x.2.1) htu
      simp [encode, ht', hu'] at hh
    · have heq : rightFactor n t = rightFactor n u := by
        simpa [encode, ht', hu'] using congrArg Prod.fst htu
      have hmul := (factor_mul n t).trans (factor_mul n u).symm
      rw [← heq] at hmul
      have hepos : 0 < rightFactor n t := by
        by_contra! hh
        simp [show rightFactor n t = 0 by omega] at hmul
        have hh' := factor_mul n t
        simp [show rightFactor n t = 0 by omega] at hh'
        omega
      exact Nat.eq_of_mul_eq_mul_right hepos hmul
  have hquot : (2*t)/n = (2*u)/n := by
    have hh := congrArg (fun x : ℕ × Bool × ℕ => x.2.2) htu
    simpa only [encode, apply_ite, ite_self] using hh
  have hm := factors_determine_double hn htroot huroot hleft
  have heq := (Nat.modEq_iff_eq_of_div_eq hquot).1 hm
  omega

private theorem encode_mem (n : ℕ) (hn : 0 < n) {t : ℕ} (htn : t < n) :
    encode n t ∈ (Icc 1 n.sqrt) ×ˢ ((univ : Finset Bool) ×ˢ range 2) := by
  have hquot : (2*t)/n < 2 := (Nat.div_lt_iff_lt_mul hn).2 (by omega)
  have hdpos : 0 < leftFactor n t := Nat.gcd_pos_of_pos_left _ hn
  have hepos : 0 < rightFactor n t := by
    by_contra! hh
    have hez : rightFactor n t = 0 := by omega
    have hm := factor_mul n t
    simp [hez] at hm
    omega
  have hs := Nat.le_sqrt_of_eq_mul (factor_mul n t).symm
  by_cases h : leftFactor n t ≤ n.sqrt
  · simp [encode, h, hquot, show 1 ≤ leftFactor n t by omega]
  · simp [encode, h, hquot, show 1 ≤ rightFactor n t by omega, hs.resolve_left h]

theorem card_square_roots_le (n : ℕ) (hn : 0 < n) :
    ((range n).filter (fun t => t^2 % n = 1)).card ≤ 4 * n.sqrt := by
  let codomain := (Icc 1 n.sqrt) ×ˢ ((univ : Finset Bool) ×ˢ range 2)
  have hcard : codomain.card = 4 * n.sqrt := by
    simp [codomain, Finset.card_product, Nat.card_Icc]
    omega
  rw [← hcard]
  apply card_le_card_of_injOn (encode n) _ (encode_injOn n hn)
  intro t ht
  exact encode_mem n hn (mem_range.mp (mem_filter.mp (show t ∈ (range n).filter _ from ht)).1)

end MangSquare

open Finset ArithmeticFunction
open scoped BigOperators

namespace MangOdd

private theorem power_data {X n : ℕ} (hn : n ≤ X) (hprime : ¬ n.Prime)
    (hsq : ¬ IsSquare n) (hw : vonMangoldt n ≠ 0) :
    n.minFac.Prime ∧ n.minFac ≤ Nat.nthRoot 3 X ∧
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ Nat.log n.minFac X / 2 ∧
        n = n.minFac ^ (2 * k + 1) ∧ Nat.log n.minFac n / 2 = k := by
  obtain ⟨p, e, hp, he, rfl⟩ := (isPrimePow_nat_iff n).mp (vonMangoldt_ne_zero_iff.mp hw)
  rw [hp.pow_minFac (by omega)]
  have he1 : e ≠ 1 := by
    intro h
    subst e
    exact hprime (by simpa using hp)
  have heodd : e % 2 = 1 := by
    by_contra h
    have heven : e = (e / 2) * 2 := by omega
    apply hsq
    refine ⟨p ^ (e / 2), ?_⟩
    calc
      p ^ e = p ^ ((e / 2) * 2) := congrArg (p ^ ·) heven
      _ = _ := by rw [pow_mul, pow_two]
  refine ⟨hp, (Nat.le_nthRoot_iff (by decide)).mpr ?_, e / 2, by omega, ?_, ?_, ?_⟩
  · exact (Nat.pow_le_pow_right hp.pos (by omega)).trans hn
  · have := Nat.le_log_of_pow_le hp.one_lt hn
    omega
  · congr 1
    omega
  · rw [Nat.log_pow hp.one_lt]

private theorem prime_card_le (N : ℕ) :
    #((range (N + 1)).filter Nat.Prime) ≤ N / 2 + 1 := by
  classical
  rw [← card_range (N / 2 + 1)]
  apply card_le_card_of_injOn (fun p => if p = 2 then 0 else p / 2)
  · intro p hmem
    have hp := (mem_filter.mp (mem_coe.mp hmem)).1
    simp only [mem_range] at hp
    simp only [mem_coe, mem_range]
    split <;> omega
  · intro p hp q hq heq
    have hpp := (mem_filter.mp (mem_coe.mp hp)).2
    have hqp := (mem_filter.mp (mem_coe.mp hq)).2
    have hp2 := hpp.two_le
    have hq2 := hqp.two_le
    change (if p = 2 then 0 else p / 2) = (if q = 2 then 0 else q / 2) at heq
    rcases hpp.eq_two_or_odd with h | h <;> rcases hqp.eq_two_or_odd with j | j <;>
      split at heq <;> (try split at heq) <;> omega

private theorem log_budget {X p : ℕ} (hX : 2 ≤ X) (hp : p.Prime) :
    ((Nat.log p X / 2 : ℕ) : ℝ) * Real.log (p : ℝ) ≤ Real.log (X : ℝ) / 2 := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.two_le.trans' (by decide : 1 ≤ 2)
  have hlog := Real.log_nonneg hp1
  have hpow := Nat.pow_log_le_self p (show X ≠ 0 by omega)
  have hpowpos : 0 < (p : ℝ) ^ Nat.log p X := pow_pos (by positivity) _
  have h := Real.log_le_log hpowpos (show (p : ℝ) ^ Nat.log p X ≤ (X : ℝ) by exact_mod_cast hpow)
  rw [Real.log_pow] at h
  have hdiv : 2 * ((Nat.log p X / 2 : ℕ) : ℝ) ≤ (Nat.log p X : ℕ) := by
    exact_mod_cast (show 2 * (Nat.log p X / 2) ≤ Nat.log p X by omega)
  nlinarith [mul_le_mul_of_nonneg_right hdiv hlog]

theorem sum_vonMangoldt_nonsquare_nonprime_le (X : ℕ) (hX : 2 ≤ X)
    (s : Finset ℕ) (hs : ∀ n ∈ s, n ≤ X ∧ ¬ n.Prime ∧ ¬ IsSquare n) :
    ∑ n ∈ s, vonMangoldt n ≤ ((Nat.nthRoot 3 X : ℕ) + 2 : ℝ) * Real.log (X : ℝ) / 4 := by
  classical
  let t := s.filter fun n => vonMangoldt n ≠ 0
  let ps := (range (Nat.nthRoot 3 X + 1)).filter Nat.Prime
  have hdata (n : ℕ) (hn : n ∈ t) :=
    power_data (hs n (mem_filter.mp hn).1).1 (hs n (mem_filter.mp hn).1).2.1
      (hs n (mem_filter.mp hn).1).2.2 (mem_filter.mp hn).2
  have hmaps (n : ℕ) (hn : n ∈ t) : n.minFac ∈ ps := by
    exact mem_filter.mpr ⟨mem_range.mpr (by have := (hdata n hn).2.1; omega), (hdata n hn).1⟩
  have hsum : ∑ n ∈ t, vonMangoldt n = ∑ n ∈ s, vonMangoldt n := by
    simp only [t, sum_filter]
    apply sum_congr rfl
    intro n hn
    split
    · rfl
    · rename_i hzero
      exact (not_ne_iff.mp hzero).symm
  rw [← hsum, ← sum_fiberwise_of_maps_to hmaps vonMangoldt]
  calc
    _ ≤ ∑ p ∈ ps, Real.log (X : ℝ) / 2 := by
      apply sum_le_sum
      intro p hp
      have hprime := (mem_filter.mp hp).2
      let fiber := t.filter fun n => n.minFac = p
      have hexp (n : ℕ) (hn : n ∈ fiber) :
          ∃ k : ℕ, 1 ≤ k ∧ k ≤ Nat.log p X / 2 ∧
            n = p ^ (2 * k + 1) ∧ Nat.log p n / 2 = k := by
        obtain ⟨hnt, heq⟩ := mem_filter.mp hn
        simpa only [heq] using (hdata n hnt).2.2
      have hcard : #fiber ≤ Nat.log p X / 2 := by
        rw [← card_range (Nat.log p X / 2)]
        apply card_le_card_of_injOn (fun n => Nat.log p n / 2 - 1)
        · intro n hn
          obtain ⟨k, hk, hk', _, heq⟩ := hexp n (mem_coe.mp hn)
          simp only [mem_coe, mem_range, heq]
          omega
        · intro n hn m hm heq
          obtain ⟨k, hk, _, hnk, hlogn⟩ := hexp n (mem_coe.mp hn)
          obtain ⟨l, hl, _, hml, hlogm⟩ := hexp m (mem_coe.mp hm)
          change Nat.log p n / 2 - 1 = Nat.log p m / 2 - 1 at heq
          rw [hlogn, hlogm] at heq
          have : k = l := by omega
          rw [hnk, hml, this]
      change ∑ n ∈ fiber, vonMangoldt n ≤ _
      calc
        _ = ∑ _n ∈ fiber, Real.log (p : ℝ) := by
          apply sum_congr rfl
          intro n hn
          obtain ⟨k, _, _, hnk, _⟩ := hexp n hn
          rw [hnk, vonMangoldt_apply_pow (by omega), vonMangoldt_apply_prime hprime]
        _ = (#fiber : ℝ) * Real.log (p : ℝ) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ _ := (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
          (Real.log_nonneg (by exact_mod_cast hprime.one_lt.le))).trans (log_budget hX hprime)
    _ = (#ps : ℝ) * (Real.log (X : ℝ) / 2) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      have hcard := prime_card_le (Nat.nthRoot 3 X)
      have hcard' : 2 * #ps ≤ Nat.nthRoot 3 X + 2 := by
        change #ps ≤ Nat.nthRoot 3 X / 2 + 1 at hcard
        omega
      have hcast : 2 * (#ps : ℝ) ≤ (Nat.nthRoot 3 X : ℝ) + 2 := by exact_mod_cast hcard'
      have hlog : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
      nlinarith [mul_le_mul_of_nonneg_right hcast hlog]

end MangOdd

open Finset ArithmeticFunction
open scoped BigOperators

namespace MangSquareWeight

private theorem sqrt_sq_of_isSquare {m : ℕ} (hm : IsSquare m) : m.sqrt ^ 2 = m := by
  obtain ⟨t, rfl⟩ := hm
  rw [Nat.sqrt_eq, pow_two]

theorem sum_vonMangoldt_square_nonprime_le (n X : ℕ) (hn : 1 < n) (hX : X < n ^ 2) :
    (∑ m ∈ (range (X + 1)).filter (fun m => m % n = 1 ∧ ¬ m.Prime ∧ IsSquare m),
      vonMangoldt m) ≤
      (((range n).filter (fun t => t ^ 2 % n = 1)).card : ℝ) * Real.log n := by
  classical
  let s := (range (X + 1)).filter (fun m => m % n = 1 ∧ ¬ m.Prime ∧ IsSquare m)
  let r := (range n).filter (fun t => t ^ 2 % n = 1)
  have hroot (m : ℕ) (hm : m ∈ s) : m.sqrt ^ 2 = m :=
    sqrt_sq_of_isSquare (mem_filter.mp hm).2.2.2
  have hmem (m : ℕ) (hm : m ∈ s) : m.sqrt ∈ r := by
    obtain ⟨hmX, hmod, _, _⟩ := mem_filter.mp hm
    have hle : m ≤ X := Nat.lt_succ_iff.mp (mem_range.mp hmX)
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.sqrt_lt'.mpr (hle.trans_lt hX)),
      by rwa [hroot m hm]⟩
  have hcard : s.card ≤ r.card := by
    apply card_le_card_of_injOn Nat.sqrt
    · exact hmem
    · intro a ha b hb hab
      rw [← hroot a ha, ← hroot b hb, hab]
  change (∑ m ∈ s, vonMangoldt m) ≤ (r.card : ℝ) * Real.log n
  calc
    (∑ m ∈ s, vonMangoldt m) ≤ ∑ _m ∈ s, Real.log (n : ℝ) := by
      apply sum_le_sum
      intro m hm
      have ht : 0 < m.sqrt := by
        by_contra! hz
        have he : m.sqrt = 0 := by omega
        have hmod := (mem_filter.mp hm).2.1
        rw [← hroot m hm, he] at hmod
        simp at hmod
      rw [← hroot m hm, vonMangoldt_apply_pow (by decide : 2 ≠ 0)]
      exact vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast ht) (by
        exact_mod_cast (mem_range.mp (mem_filter.mp (hmem m hm)).1).le))
    _ = (s.card : ℝ) * Real.log n := by simp
    _ ≤ (r.card : ℝ) * Real.log n :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
        (Real.log_nonneg (by exact_mod_cast hn.le))

theorem sum_vonMangoldt_nonprime_eq_square_add_nonsquare (n X : ℕ) :
    (∑ m ∈ (range (X + 1)).filter (fun m => m % n = 1 ∧ ¬ m.Prime), vonMangoldt m) =
      (∑ m ∈ (range (X + 1)).filter (fun m => m % n = 1 ∧ ¬ m.Prime ∧ IsSquare m),
        vonMangoldt m) +
      (∑ m ∈ (range (X + 1)).filter (fun m => m % n = 1 ∧ ¬ m.Prime ∧ ¬ IsSquare m),
        vonMangoldt m) := by
  classical
  simpa only [filter_filter, and_assoc] using
    (sum_filter_add_sum_filter_not
      ((range (X + 1)).filter (fun m => m % n = 1 ∧ ¬ m.Prime))
      (fun m : ℕ => IsSquare m) (fun m => vonMangoldt m)).symm

end MangSquareWeight

namespace MangAnalytic
open Real
private theorem pow12 (x : ℝ) (hx : 0 ≤ x) : (x ^ (1/12 : ℝ)) ^ (12 : ℕ) = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

theorem estimates (n : ℕ) (hn : 10^9 < n) :
    let X := n * (Nat.nthRoot 4 (n^3-1) + 1) + 1
    X < n^2 ∧
    4 * (Nat.sqrt n : ℝ) * Real.log n +
      ((Nat.nthRoot 3 X : ℝ) + 2) * Real.log X / 4 < (4/5 : ℝ) * (n:ℝ)^(3/4:ℝ) := by
  let X := n * (Nat.nthRoot 4 (n^3-1) + 1) + 1
  let t := (n : ℝ) ^ (1/12:ℝ)
  have ht : 0 < t := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < n by omega)) _
  have ht12 : t^12 = n := pow12 _ (by positivity)
  have ht0 : (28/5 : ℝ) ≤ t := by
    by_contra! hc
    have := pow_lt_pow_left₀ hc ht.le (by decide : 12 ≠ 0)
    have hn' : (10^9:ℝ) < n := by exact_mod_cast hn
    rw [ht12] at this
    norm_num at this
    linarith
  have htwo : 2 ≤ t := by linarith
  have hp (i : ℕ) : 1 ≤ t^i := one_le_pow₀ (by linarith : (1:ℝ) ≤ t)
  have ht7 : 200 ≤ t^7 := by
    calc (200:ℝ) ≤ (28/5:ℝ)^7 := by norm_num
         _ ≤ _ := pow_le_pow_left₀ (by norm_num) ht0 _
  have ht9 : 200 ≤ t^9 := by
    calc (200:ℝ) ≤ (28/5:ℝ)^9 := by norm_num
         _ ≤ _ := pow_le_pow_left₀ (by norm_num) ht0 _
  have h4 : (Nat.nthRoot 4 (n^3-1) : ℝ) ≤ t^9 := by
    apply le_of_not_gt
    intro hc
    have hh := pow_lt_pow_left₀ hc (by positivity) (by decide : 4 ≠ 0)
    have hnat : (Nat.nthRoot 4 (n^3-1))^4 ≤ n^3 :=
      (Nat.pow_nthRoot_le (Or.inl (by decide))).trans (Nat.sub_le _ _)
    have hh' : (Nat.nthRoot 4 (n^3-1) : ℝ)^4 ≤ (n:ℝ)^3 := by exact_mod_cast hnat
    rw [← ht12] at hh'
    linarith only [hh', show (t^12)^3 = (t^9)^4 by ring, hh]
  have hX : (X:ℝ) ≤ 101/100*t^21 := by
    dsimp [X]
    push_cast
    calc
      _ ≤ (n:ℝ)*(t^9+1)+1 := by gcongr
      _ ≤ 101/100*t^21 := by
        rw [← ht12]
        nlinarith only [mul_nonneg (sub_nonneg.mpr ht9) (show 0 ≤ t^12 by positivity), hp 12,
          show t^12*t^9=t^21 by ring]
  have hXpos : 0 < (X:ℝ) := by dsimp [X]; positivity
  have hsmall : X < n^2 := by
    have h3 : 2 ≤ t^3 := by nlinarith only [htwo, hp 2, mul_nonneg (sub_nonneg.mpr (hp 2)) ht.le]
    have : (X:ℝ) < (n:ℝ)^2 := by
      rw [← ht12]
      nlinarith only [hX, mul_nonneg (sub_nonneg.mpr h3) (show 0 ≤ t^21 by positivity),
        show 0 < t^21 by positivity, show t^21*t^3=(t^12)^2 by ring]
    exact_mod_cast this
  have hroot : (Nat.nthRoot 3 X : ℝ) ≤ 101/100*t^7 := by
    by_contra! hc
    have hh := pow_lt_pow_left₀ hc (by positivity) (by decide : 3 ≠ 0)
    have hb : (Nat.nthRoot 3 X : ℝ)^3 ≤ (X:ℝ) := by
      exact_mod_cast (Nat.pow_nthRoot_le (n := 3) (a := X) (Or.inl (by decide)))
    nlinarith only [hh, hb, hX, show (t^7)^3=t^21 by ring, show 0 ≤ t^21 by positivity]
  have hsqrt : (Nat.sqrt n : ℝ) ≤ t^6 := by
    by_contra! hc
    have hh := pow_lt_pow_left₀ hc (by positivity) (by decide : 2 ≠ 0)
    have hb : (Nat.sqrt n : ℝ)^2 ≤ n := by exact_mod_cast Nat.sqrt_le' n
    rw [← ht12] at hb
    linarith only [hh,hb,show (t^6)^2=t^12 by ring]
  have hlogn : Real.log n ≤ 2/3*t^2 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < t^2/32 by positivity)
    rw [Real.log_div (by positivity) (by norm_num), Real.log_pow,
      show (32:ℝ) = 2^5 by norm_num, Real.log_pow] at h
    rw [← ht12, Real.log_pow]
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 28/5) ht0 2
    nlinarith only [h,Real.log_two_lt_d9,hh]
  have hlogX : Real.log X ≤ 6/5*t^2 := by
    have h := Real.log_le_log hXpos (hX.trans (by nlinarith only [show 0 ≤ t^21 by positivity] : 101/100*t^21 ≤ 2*t^21))
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h
    rw [← ht12, Real.log_pow] at hlogn
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 28/5) ht0 2
    norm_num1 at h hlogn hh
    linarith only [h,hlogn,Real.log_two_lt_d9,hh]
  have htout : (n:ℝ)^(3/4:ℝ) = t^9 := by
    dsimp [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  change X < n^2 ∧ _
  refine ⟨hsmall, ?_⟩
  change 4 * (Nat.sqrt n : ℝ) * Real.log n + ((Nat.nthRoot 3 X : ℝ)+2)*Real.log X/4 < _
  have c1 : 4 * (Nat.sqrt n : ℝ) * Real.log n ≤ 4*t^6*(2/3*t^2) := by gcongr
  have c2 : ((Nat.nthRoot 3 X : ℝ)+2)*Real.log X ≤ (102/100*t^7)*(6/5*t^2) := by
    apply mul_le_mul _ hlogX (Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by dsimp [X]; omega))) (by positivity)
    linarith
  rw [htout]
  nlinarith only [c1,c2,mul_nonneg (sub_nonneg.mpr ht0) (show 0 ≤ t^8 by positivity), show 0 < t^8 by positivity]
end MangAnalytic

open Finset ArithmeticFunction

theorem OMA.solution : OMA.R_OeisA34693_exists_k_stronger_R3.H3 := by
  intro n hn
  let X := n * (Nat.nthRoot 4 (n^3-1) + 1) + 1
  have hn' : 1 < n := by omega
  have hx : 2 ≤ X := by
    dsimp [X]
    nlinarith [Nat.zero_le (Nat.nthRoot 4 (n^3-1))]
  obtain ⟨hsmall, hbound⟩ := MangAnalytic.estimates n hn
  change (∑ m ∈ ((range (X+1)).filter (fun m => m % n = 1)).filter (fun m => ¬ m.Prime), vonMangoldt m) < _
  rw [filter_filter, MangSquareWeight.sum_vonMangoldt_nonprime_eq_square_add_nonsquare]
  let s := (range (X+1)).filter (fun m => m % n = 1 ∧ ¬ m.Prime ∧ ¬ IsSquare m)
  have hnonsq := MangOdd.sum_vonMangoldt_nonsquare_nonprime_le X hx s (by
    intro m hm
    obtain ⟨hmX, _, hp, hs⟩ := mem_filter.mp hm
    exact ⟨Nat.lt_succ_iff.mp (mem_range.mp hmX), hp, hs⟩)
  have hsquare := MangSquareWeight.sum_vonMangoldt_square_nonprime_le n X hn' hsmall
  have hcount : ((((range n).filter (fun t => t^2 % n = 1)).card : ℕ) : ℝ) ≤ 4 * (Nat.sqrt n : ℝ) := by
    exact_mod_cast MangSquare.card_square_roots_le n (by omega)
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn'.le)
  exact lt_of_le_of_lt (add_le_add (hsquare.trans (mul_le_mul_of_nonneg_right hcount hlog)) hnonsq) hbound
