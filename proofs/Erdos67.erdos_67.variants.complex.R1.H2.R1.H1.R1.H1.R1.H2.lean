import OMAReductions.R_Erdos67_erdos_67_variants_complex_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-! The minor-arc estimate follows from the Kátai method. Weight the short sums
by the number of divisors in a fixed set of small primes, then use Cauchy–Schwarz
and geometric-sum cancellation between distinct prime dilations. -/

open Finset

noncomputable section

namespace OMA.MinorArcs

private def phase (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))

private lemma phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  simp [phase, mul_add, Complex.exp_add]

private lemma phase_norm (x : ℝ) : ‖phase x‖ = 1 := by
  unfold phase
  rw [show (2 * Real.pi * Complex.I * (x : ℂ)) =
    ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma phase_star (x : ℝ) : star (phase x) = phase (-x) := by
  rw [phase, Complex.star_def, ← Complex.exp_conj, phase]
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  congr 1
  ring

private lemma phase_int (k : ℤ) : phase k = 1 := by
  unfold phase
  rw [← Complex.exp_int_mul_two_pi_mul_I k]
  push_cast
  ring_nf

private lemma phase_nat_mul (x : ℝ) (k : ℕ) : phase (x * k) = phase x ^ k := by
  induction k with
  | zero => simp [phase]
  | succ k ih => rw [Nat.cast_succ, mul_add, mul_one, phase_add, ih, pow_succ]

private lemma phase_gap (x : ℝ) : 4 * |x - (round x : ℤ)| ≤ ‖phase x - 1‖ := by
  let y : ℝ := x - (round x : ℤ)
  have hy : |y| ≤ 1 / 2 := abs_sub_round x
  have he : phase x = phase y := by
    calc phase x = phase (y + (round x : ℤ)) := by congr 1; dsimp [y]; ring
      _ = phase y := by rw [phase_add, phase_int, mul_one]
  rw [he, phase]
  rw [show (2 * Real.pi * Complex.I * (y : ℂ)) = Complex.I * ((2 * Real.pi * y : ℝ) : ℂ)
    by push_cast; ring, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]
  rw [show 2 * Real.pi * y / 2 = Real.pi * y by ring, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have h := Real.mul_abs_le_abs_sin (x := Real.pi * y) (by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    linarith [mul_le_mul_of_nonneg_left hy Real.pi_pos.le])
  rw [abs_mul, abs_of_pos Real.pi_pos, ← mul_assoc, div_mul_cancel₀ _ Real.pi_pos.ne'] at h
  change 4 * |y| ≤ _
  linarith

private lemma minor_phase_gap (α : ℝ) (a d : ℤ) (q : ℕ) (hq : 0 < q)
    (hcop : Int.gcd a q = 1) (hd : d ≠ 0) (hdq : d.natAbs < q)
    (happrox : |(q : ℝ) * α - a| ≤ 1 / q) (hsmall : 2 * d.natAbs ≤ q) :
    2 / (q : ℝ) ≤ ‖phase (α * d) - 1‖ := by
  let b := round (α * (d : ℝ))
  have hi : d * a - b * q ≠ 0 := by
    intro he
    have hh : (q : ℤ) ∣ d * a := ⟨b, by linarith⟩
    have hg : Int.gcd q a = 1 := (Int.gcd_comm (q : ℤ) a).trans hcop
    have hz := Int.dvd_of_dvd_mul_left_of_gcd_one hh hg
    have hn : q ∣ d.natAbs := by
      simpa using Int.natAbs_dvd_natAbs.mpr hz
    exact (Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr hd) hdq) hn
  have hi' : (1 : ℝ) ≤ |(d : ℝ) * a - (b : ℝ) * q| := by
    exact_mod_cast Int.one_le_abs hi
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hdle : (2 : ℝ) * |(d : ℝ)| ≤ q := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast hsmall
  have herror : |(d : ℝ) * ((q : ℝ) * α - a)| ≤ 1 / 2 := by
    rw [abs_mul]
    calc _ ≤ |(d : ℝ)| * (1 / q) := by gcongr
      _ ≤ 1 / 2 := by
        rw [mul_one_div, div_le_iff₀ hqr]
        linarith
  have heq : (d : ℝ) * a - (b : ℝ) * q =
      (q : ℝ) * (α * d - b) - d * ((q : ℝ) * α - a) := by ring
  have hdist : (1 : ℝ) / 2 ≤ (q : ℝ) * |α * d - (b : ℝ)| := by
    rw [heq] at hi'
    have h := abs_sub_le ((q : ℝ) * (α * d - b)) (0 : ℝ) (d * ((q : ℝ) * α - a))
    rw [sub_zero, abs_sub_comm (0 : ℝ), sub_zero, abs_mul (q : ℝ), abs_of_pos hqr] at h
    linarith
  apply le_trans _ (phase_gap (α * d))
  rw [div_le_iff₀ hqr]
  change 2 ≤ 4 * |α * d - (b : ℝ)| * q
  linarith only [hdist, show 4 * |α * d - (b : ℝ)| * q = 4 * (q * |α * d - (b : ℝ)|) by ring]

private lemma phase_sum_Ioc (x : ℝ) (A B : ℕ) (Q : ℝ) (hQ : 0 < Q)
    (hx : 2 / Q ≤ ‖phase x - 1‖) :
    ‖∑ k ∈ Ioc A B, phase (x * k)‖ ≤ Q := by
  have hI : Ioc A B = Ico (A + 1) (B + 1) := by
    ext k
    simp only [mem_Ioc, mem_Ico]
    omega
  rw [hI, sum_Ico_eq_sum_range]
  have hex : ∀ k : ℕ, phase (x * ((A + 1 + k : ℕ) : ℝ)) =
      phase (x * ((A + 1 : ℕ) : ℝ)) * phase x ^ k := by
    intro k
    rw [Nat.cast_add, mul_add, phase_add, phase_nat_mul x k]
  simp only [hex]
  rw [← mul_sum, norm_mul, phase_norm, one_mul]
  let S := ∑ k ∈ range (B + 1 - (A + 1)), phase x ^ k
  have hgeom := congrArg norm (geom_sum_mul (phase x) (B + 1 - (A + 1)))
  change ‖S * (phase x - 1)‖ = _ at hgeom
  rw [norm_mul] at hgeom
  have h2 : ‖S‖ * ‖phase x - 1‖ ≤ 2 := by
    rw [hgeom]
    calc _ ≤ ‖phase x ^ (B + 1 - (A + 1))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, phase_norm, one_pow, norm_one]; norm_num
  have h3 := (mul_le_mul_of_nonneg_left hx (norm_nonneg S)).trans h2
  rw [← mul_div_assoc, div_le_iff₀ hQ] at h3
  linarith

private lemma exists_prime_sum (M : ℝ) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime) ∧ M < ∑ p ∈ P, (1 : ℝ) / p := by
  by_contra! h
  apply not_summable_one_div_on_primes
  refine summable_of_sum_le (c := M) (fun n => Set.indicator_nonneg (fun _ _ => by positivity) _) ?_
  intro s
  rw [Finset.sum_indicator_eq_sum_filter]
  exact h (s.filter Nat.Prime) (fun p hp => (mem_filter.mp hp).2)

private def divIndicator (p m : ℕ) : ℝ := if p ∣ m then 1 else 0

private def primeCount (P : Finset ℕ) (m : ℕ) : ℝ :=
  ∑ p ∈ P, divIndicator p m

private def primeMass (P : Finset ℕ) : ℝ :=
  ∑ p ∈ P, (1 : ℝ) / p

private lemma sum_multiples {A : Type*} [AddCommMonoid A] (p R : ℕ) (hp : 0 < p) (f : ℕ → A) :
    ∑ m ∈ (Icc 1 R).filter (p ∣ ·), f m = ∑ k ∈ Icc 1 (R / p), f (p * k) := by
  apply Finset.sum_nbij' (· / p) (p * ·)
  · intro m hm
    simp only [mem_filter, mem_Icc] at hm ⊢
    have hcancel := Nat.div_mul_cancel hm.2
    refine ⟨?_, Nat.div_le_div_right hm.1.2⟩
    by_contra! hn
    have hz : m / p = 0 := Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp hn)
    rw [hz, zero_mul] at hcancel
    omega
  · intro k hk
    simp only [mem_filter, mem_Icc] at hk ⊢
    exact ⟨⟨Nat.mul_pos hp hk.1, by simpa [mul_comm] using (Nat.le_div_iff_mul_le hp).mp hk.2⟩,
      dvd_mul_right _ _⟩
  · intro m hm
    exact Nat.mul_div_cancel' (mem_filter.mp hm).2
  · intro k _
    exact Nat.mul_div_cancel_left k hp
  · intro m hm
    rw [Nat.mul_div_cancel' (mem_filter.mp hm).2]

private lemma sum_divIndicator (p R : ℕ) (hp : 0 < p) (hdiv : p ∣ R) :
    ∑ m ∈ Icc 1 R, divIndicator p m = (R : ℝ) / p := by
  simp only [divIndicator, ← sum_filter]
  rw [sum_multiples p R hp, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  exact Nat.cast_div hdiv (by positivity)

private lemma primeCount_variance (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (R : ℕ)
    (hR : ∀ p ∈ P, ∀ r ∈ P, p * r ∣ R) :
    ∑ m ∈ Icc 1 R, (primeCount P m - primeMass P) ^ 2 ≤ R * primeMass P := by
  let μ := primeMass P
  have hdiv : ∀ p ∈ P, p ∣ R := fun p hp => (dvd_mul_right p p).trans (hR p hp p hp)
  have hmean : ∑ m ∈ Icc 1 R, primeCount P m = (R : ℝ) * μ := by
    unfold μ
    simp only [primeCount, primeMass, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun p hp => by
      rw [sum_divIndicator p R (hP p hp).pos (hdiv p hp), mul_one_div]
  have hpair : ∀ p ∈ P, ∀ r ∈ P,
      ∑ m ∈ Icc 1 R, divIndicator p m * divIndicator r m ≤
        (R : ℝ) * (1 / p) * (1 / r) + (if p = r then (R : ℝ) * (1 / p) else 0) := by
    intro p hp r hr
    by_cases he : p = r
    · subst r
      simp only [if_true]
      have hsq : ∀ m : ℕ, divIndicator p m * divIndicator p m = divIndicator p m := by
        intro m
        simp only [divIndicator]
        split_ifs <;> norm_num
      simp_rw [hsq, sum_divIndicator p R (hP p hp).pos (hdiv p hp), mul_one_div]
      linarith [show (0 : ℝ) ≤ R / p / p by positivity]
    · have hpr := (Nat.coprime_primes (hP p hp) (hP r hr)).2 he
      have hprod : ∀ m : ℕ, divIndicator p m * divIndicator r m = divIndicator (p * r) m := by
        intro m
        have hd : p * r ∣ m ↔ p ∣ m ∧ r ∣ m :=
          ⟨fun h => ⟨(dvd_mul_right p r).trans h, (dvd_mul_left r p).trans h⟩,
            fun h => hpr.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
        simp only [divIndicator, hd]
        split_ifs <;> simp_all
      simp_rw [hprod, sum_divIndicator _ R (Nat.mul_pos (hP p hp).pos (hP r hr).pos) (hR p hp r hr)]
      simp [he, Nat.cast_mul, div_eq_mul_inv, mul_assoc, mul_comm (↑r : ℝ)⁻¹ (↑p : ℝ)⁻¹]
  have hsecond : ∑ m ∈ Icc 1 R, primeCount P m ^ 2 ≤ (R : ℝ) * μ ^ 2 + R * μ := by
    conv_lhs => simp only [primeCount, pow_two, sum_mul_sum]
    rw [sum_comm]
    simp_rw [sum_comm (s := Icc 1 R)]
    calc
      _ ≤ ∑ p ∈ P, ∑ r ∈ P, (R * (1 / (p : ℝ)) * (1 / (r : ℝ)) +
          (if p = r then (R : ℝ) * (1 / p) else 0)) :=
        sum_le_sum fun p hp => sum_le_sum fun r hr => hpair p hp r hr
      _ = (R : ℝ) * μ ^ 2 + R * μ := by
        have hd : ∀ p ∈ P, ∑ r ∈ P, (if p = r then (R : ℝ) * (1 / p) else 0) =
            (R : ℝ) * (1 / p) := by
          intro p hp
          rw [sum_eq_single p] <;> simp_all [eq_comm]
        simp_rw [sum_add_distrib, ← mul_sum]
        rw [sum_congr rfl hd, ← mul_sum]
        change (∑ p ∈ P, (R : ℝ) * (1 / (p : ℝ)) * μ) + R * μ = R * μ ^ 2 + R * μ
        rw [← sum_mul, ← mul_sum]
        change (R : ℝ) * μ * μ + R * μ = _
        ring
  change ∑ m ∈ Icc 1 R, (primeCount P m - μ) ^ 2 ≤ R * μ
  have ht : ∑ m ∈ Icc 1 R, 2 * primeCount P m * μ = 2 * (R : ℝ) * μ ^ 2 := by
    rw [← sum_mul, ← mul_sum, hmean]
    ring
  -- Subtracting the squared mean leaves only the diagonal excess.
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, Nat.card_Icc,
    Nat.add_sub_cancel, nsmul_eq_mul, ht]
  linarith only [hsecond]


private def window (Y H : ℕ) (b : ℕ → ℂ) (m : ℕ) : ℂ :=
  ∑ n ∈ (Ico Y (2 * Y)).filter (fun n => n < m ∧ m ≤ n + H), b n

private lemma window_norm (Y H : ℕ) (b : ℕ → ℂ) (hb : ∀ n, ‖b n‖ ≤ 1) (m : ℕ) :
    ‖window Y H b m‖ ≤ H := by
  let S := (Ico Y (2 * Y)).filter (fun n => n < m ∧ m ≤ n + H)
  have hsub : S ⊆ Ico (m - H) m := by
    intro n hn
    have hn' := (mem_filter.mp hn).2
    exact mem_Ico.mpr ⟨by omega, hn'.1⟩
  have hc : S.card ≤ H := by
    calc S.card ≤ (Ico (m - H) m).card := card_le_card hsub
      _ ≤ H := by rw [Nat.card_Ico]; omega
  calc ‖window Y H b m‖ ≤ ∑ n ∈ S, ‖b n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ S, (1 : ℝ) := sum_le_sum fun n _ => hb n
    _ ≤ (H : ℝ) := by
      rw [sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast hc

private lemma window_eq_zero (Y H : ℕ) (b : ℕ → ℂ) {m : ℕ} (hm : 2 * Y + H < m) :
    window Y H b m = 0 := by
  unfold window
  refine sum_eq_zero fun n hn => ?_
  simp only [mem_filter, mem_Ico] at hn
  omega

private lemma norm_sum_mul_sq_le {ι : Type*} (S : Finset ι) (u v : ι → ℂ)
    (hu : ∀ i ∈ S, ‖u i‖ ≤ 1) :
    ‖∑ i ∈ S, u i * v i‖ ^ 2 ≤ S.card * ∑ i ∈ S, ‖v i‖ ^ 2 := by
  have h : ‖∑ i ∈ S, u i * v i‖ ≤ ∑ i ∈ S, ‖v i‖ := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
    rw [norm_mul]
    simpa using mul_le_mul_of_nonneg_right (hu i hi) (norm_nonneg (v i))
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (sq_sum_le_card_mul_sum_sq (s := S))

private lemma expand_correlation {ι κ κ' : Type*} (K : Finset ι) (S : Finset κ)
    (T : Finset κ') (u : κ → ι → ℂ) (v : κ' → ι → ℂ) :
    ∑ k ∈ K, (∑ s ∈ S, u s k) * star (∑ t ∈ T, v t k) =
      ∑ s ∈ S, ∑ t ∈ T, ∑ k ∈ K, u s k * star (v t k) := by
  simp only [star_sum, sum_mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun s _ => sum_comm

private def dilation (Y H : ℕ) (b : ℕ → ℂ) (α : ℝ) (p k : ℕ) : ℂ :=
  phase (α * ((p * k : ℕ) : ℝ)) * window Y H b (p * k)

private def overlap (R H p r n n' : ℕ) : Finset ℕ :=
  Ioc (max (n / p) (n' / r)) (min (min ((n + H) / p) ((n' + H) / r)) R)

private lemma mem_overlap {R H p r n n' k : ℕ} (hp : 0 < p) (hr : 0 < r) :
    k ∈ overlap R H p r n n' ↔
      k ∈ Icc 1 R ∧ (n < p * k ∧ p * k ≤ n + H) ∧ (n' < r * k ∧ r * k ≤ n' + H) := by
  simp only [overlap, mem_Ioc, mem_Icc, max_lt_iff, le_min_iff,
    Nat.div_lt_iff_lt_mul hp, Nat.div_lt_iff_lt_mul hr, Nat.le_div_iff_mul_le hp,
    Nat.le_div_iff_mul_le hr, mul_comm k p, mul_comm k r]
  constructor
  · intro h
    refine ⟨⟨?_, h.2.2⟩, ⟨h.1.1, h.2.1.1⟩, ⟨h.1.2, h.2.1.2⟩⟩
    by_contra! hz
    have : k = 0 := by omega
    simp [this] at h
  · intro h
    exact ⟨⟨h.2.1.1, h.2.2.1⟩, ⟨h.2.1.2, h.2.2.2⟩, h.1.2⟩

private lemma overlap_support {R H p r n n' : ℕ} (hp : 0 < p) (hr : 0 < r)
    (h : (overlap R H p r n n').Nonempty) :
    n' ∈ Ico (r * (n / p) - H) (r * ((n + H) / p)) := by
  obtain ⟨k, hk⟩ := h
  have ho := (mem_overlap hp hr).mp hk
  have hlow : n / p ≤ k :=
    ((Nat.div_lt_iff_lt_mul hp).2 (by simpa [mul_comm] using ho.2.1.1)).le
  have hhi : k ≤ (n + H) / p :=
    (Nat.le_div_iff_mul_le hp).2 (by simpa [mul_comm] using ho.2.1.2)
  have hlow' := Nat.mul_le_mul_left r hlow
  have hhi' := Nat.mul_le_mul_left r hhi
  exact mem_Ico.mpr ⟨by omega, ho.2.2.1.trans_le hhi'⟩

private lemma overlap_support_card (H p r n : ℕ) (hp : 0 < p) :
    (Ico (r * (n / p) - H) (r * ((n + H) / p))).card ≤ (r + 1) * H := by
  have hmono : (n + H) / p ≤ n / p + H := by
    rw [← Nat.add_mul_div_left n H hp]
    exact Nat.div_le_div_right (Nat.add_le_add_left (Nat.le_mul_of_pos_left H hp) n)
  have h := Nat.mul_le_mul_left r hmono
  rw [Nat.mul_add] at h
  rw [Nat.card_Ico, Nat.add_mul, one_mul]
  omega

private lemma correlation_expand (Y H R p r : ℕ) (hp : 0 < p) (hr : 0 < r) (b : ℕ → ℂ) (α : ℝ) :
    ∑ k ∈ Icc 1 R, dilation Y H b α p k * star (dilation Y H b α r k) =
      ∑ n ∈ Ico Y (2 * Y), ∑ n' ∈ Ico Y (2 * Y),
        (b n * star (b n')) *
          ∑ k ∈ overlap R H p r n n', phase ((α * ((p : ℝ) - r)) * k) := by
  have hDil : ∀ s k : ℕ,
      dilation Y H b α s k = ∑ n ∈ Ico Y (2 * Y),
        if n < s * k ∧ s * k ≤ n + H then phase (α * ((s * k : ℕ) : ℝ)) * b n else 0 := by
    intro s k
    unfold dilation window
    rw [mul_sum, sum_filter]
  simp only [hDil]
  rw [expand_correlation]
  refine sum_congr rfl fun n _ => sum_congr rfl fun n' _ => ?_
  have hfilter : overlap R H p r n n' = (Icc 1 R).filter
      (fun k => (n < p * k ∧ p * k ≤ n + H) ∧ (n' < r * k ∧ r * k ≤ n' + H)) := by
    ext k
    rw [mem_overlap hp hr, mem_filter]
  rw [hfilter, mul_sum, sum_filter]
  refine sum_congr rfl fun k _ => ?_
  by_cases h₁ : n < p * k ∧ p * k ≤ n + H <;>
    by_cases h₂ : n' < r * k ∧ r * k ≤ n' + H <;> simp only [h₁, h₂, and_self, and_false, false_and,
      if_true, if_false, star_zero, zero_mul, mul_zero]
  rw [star_mul', phase_star]
  have he : phase ((α * ((p : ℝ) - r)) * k) =
      phase (α * ((p * k : ℕ) : ℝ)) * phase (-(α * ((r * k : ℕ) : ℝ))) := by
    rw [← phase_add]
    congr 1
    push_cast
    ring
  rw [he]
  ring

private lemma correlation_offdiag (Y H R p r : ℕ) (hp : 0 < p) (hr : 0 < r)
    (b : ℕ → ℂ) (hb : ∀ n, ‖b n‖ ≤ 1) (α Q : ℝ) (hQ : 0 < Q)
    (hphase : 2 / Q ≤ ‖phase (α * ((p : ℝ) - r)) - 1‖) :
    ‖∑ k ∈ Icc 1 R, dilation Y H b α p k * star (dilation Y H b α r k)‖ ≤
      Y * ((r : ℝ) + 1) * H * Q := by
  rw [correlation_expand Y H R p r hp hr]
  refine (norm_sum_le _ _).trans ?_
  have hinner : ∀ n : ℕ, ‖∑ n' ∈ Ico Y (2 * Y),
      (b n * star (b n')) * ∑ k ∈ overlap R H p r n n', phase ((α * ((p : ℝ) - r)) * k)‖ ≤
      ((r : ℝ) + 1) * H * Q := by
    intro n
    let T := Ico (r * (n / p) - H) (r * ((n + H) / p))
    have hterm : ∀ n' : ℕ,
        ‖(b n * star (b n')) * ∑ k ∈ overlap R H p r n n', phase ((α * ((p : ℝ) - r)) * k)‖ ≤
          if n' ∈ T then Q else 0 := by
      intro n'
      split_ifs with h
      · rw [norm_mul, norm_mul, norm_star]
        have h1 : ‖b n‖ * ‖b n'‖ ≤ 1 := by
          simpa using mul_le_mul (hb n) (hb n') (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
        have h2 := phase_sum_Ioc _ (max (n / p) (n' / r))
          (min (min ((n + H) / p) ((n' + H) / r)) R) Q hQ hphase
        have h3 := mul_le_mul h1 h2 (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
        simpa [overlap] using h3
      · have he : overlap R H p r n n' = ∅ := by
          by_contra hne
          exact h (overlap_support hp hr (nonempty_iff_ne_empty.mpr hne))
        simp [he]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun n' _ => hterm n').trans ?_)
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hc : ((Ico Y (2 * Y)).filter (· ∈ T)).card ≤ (r + 1) * H :=
      (card_le_card fun _ h => (mem_filter.mp h).2).trans (overlap_support_card H p r n hp)
    have hc' : (((Ico Y (2 * Y)).filter (· ∈ T)).card : ℝ) ≤ ((r : ℝ) + 1) * H := by exact_mod_cast hc
    exact mul_le_mul_of_nonneg_right hc' hQ.le
  refine (sum_le_sum fun n _ => hinner n).trans ?_
  rw [sum_const, Nat.card_Ico, show 2 * Y - Y = Y by omega, nsmul_eq_mul]
  ring_nf
  exact le_rfl


private lemma dilation_eq_zero (Y H R p : ℕ) (hp : 0 < p) (hR : 2 * Y + H ≤ R)
    (b : ℕ → ℂ) (α : ℝ) {k : ℕ} (hk : R / p < k) :
    dilation Y H b α p k = 0 := by
  have h := (Nat.div_lt_iff_lt_mul hp).mp hk
  unfold dilation
  rw [window_eq_zero Y H b (hR.trans_lt (by simpa [mul_comm] using h)), mul_zero]

private lemma correlation_diag (Y H R p : ℕ) (hp : 0 < p) (hR : 2 * Y + H ≤ R)
    (b : ℕ → ℂ) (hb : ∀ n, ‖b n‖ ≤ 1) (α : ℝ) :
    ‖∑ k ∈ Icc 1 R, dilation Y H b α p k * star (dilation Y H b α p k)‖ ≤
      (R : ℝ) / p * (H : ℝ) ^ 2 := by
  have hsub : Icc 1 (R / p) ⊆ Icc 1 R := by
    intro k hk
    exact mem_Icc.mpr ⟨(mem_Icc.mp hk).1, (mem_Icc.mp hk).2.trans (Nat.div_le_self _ _)⟩
  rw [← sum_subset hsub (fun k hk hk' => by
    have hlt : R / p < k := by
      have := (mem_Icc.mp hk).1
      simp only [mem_Icc, this, true_and, not_le] at hk'
      exact hk'
    rw [dilation_eq_zero Y H R p hp hR b α hlt, zero_mul])]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _k ∈ Icc 1 (R / p), (H : ℝ) ^ 2 := by
      refine sum_le_sum fun k _ => ?_
      rw [norm_mul, norm_star, ← sq, dilation, norm_mul, phase_norm, one_mul]
      exact pow_le_pow_left₀ (norm_nonneg _) (window_norm Y H b hb _) 2
    _ ≤ (R : ℝ) / p * (H : ℝ) ^ 2 := by
      rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right Nat.cast_div_le (sq_nonneg _)

private lemma norm_sq_eq_re (z : ℂ) : ‖z‖ ^ 2 = (z * star z).re := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

private lemma dilation_energy (P : Finset ℕ) (B Y H R : ℕ) (hP : ∀ p ∈ P, 0 < p)
    (hB : ∀ p ∈ P, p ≤ B) (hR : 2 * Y + H ≤ R) (g b : ℕ → ℂ)
    (hg : ∀ p, ‖g p‖ ≤ 1) (hb : ∀ n, ‖b n‖ ≤ 1)
    (α Q : ℝ) (hQ : 0 < Q)
    (hphase : ∀ p ∈ P, ∀ r ∈ P, p ≠ r → 2 / Q ≤ ‖phase (α * ((p : ℝ) - r)) - 1‖) :
    ∑ k ∈ Icc 1 R, ‖∑ p ∈ P, g p * dilation Y H b α p k‖ ^ 2 ≤
      (R : ℝ) * (H : ℝ) ^ 2 * primeMass P + (P.card : ℝ) ^ 2 * (B + 1) * Y * H * Q := by
  let D := dilation Y H b α
  let A : ℝ := ((B : ℝ) + 1) * Y * H * Q
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hex : ∑ k ∈ Icc 1 R, ‖∑ p ∈ P, g p * D p k‖ ^ 2 =
      (∑ p ∈ P, ∑ r ∈ P, (g p * star (g r)) * (∑ k ∈ Icc 1 R, D p k * star (D r k))).re := by
    simp only [norm_sq_eq_re]
    rw [← Complex.re_sum, expand_correlation]
    congr 1
    refine sum_congr rfl fun p _ => sum_congr rfl fun r _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun _ _ => ?_
    rw [star_mul']
    ring
  change ∑ k ∈ Icc 1 R, ‖∑ p ∈ P, g p * D p k‖ ^ 2 ≤ _
  rw [hex]
  refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  have hpair : ∀ p ∈ P, ∀ r ∈ P, ‖(g p * star (g r)) * (∑ k ∈ Icc 1 R, D p k * star (D r k))‖ ≤
      (if p = r then (R : ℝ) / p * (H : ℝ) ^ 2 else 0) + A := by
    intro p hp r hr
    rw [norm_mul, norm_mul, norm_star]
    have hgr : ‖g p‖ * ‖g r‖ ≤ 1 := by
      simpa using mul_le_mul (hg p) (hg r) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    refine (mul_le_of_le_one_left (norm_nonneg _) hgr).trans ?_
    by_cases h : p = r
    · subst r
      simp only [if_true]
      exact (correlation_diag Y H R p (hP p hp) hR b hb α).trans (le_add_of_nonneg_right hA)
    · simp only [if_neg h, zero_add]
      refine (correlation_offdiag Y H R p r (hP p hp) (hP r hr) b hb α Q hQ
        (hphase p hp r hr h)).trans ?_
      have hrB : (r : ℝ) ≤ B := by exact_mod_cast hB r hr
      dsimp [A]
      calc (Y : ℝ) * (r + 1) * H * Q ≤ Y * (B + 1) * H * Q := by gcongr
        _ = _ := by ring
  calc
    _ ≤ ∑ p ∈ P, ∑ r ∈ P, ‖(g p * star (g r)) * (∑ k ∈ Icc 1 R, D p k * star (D r k))‖ :=
      sum_le_sum fun _ _ => norm_sum_le _ _
    _ ≤ ∑ p ∈ P, ∑ r ∈ P, ((if p = r then (R : ℝ) / p * (H : ℝ) ^ 2 else 0) + A) :=
      sum_le_sum fun p hp => sum_le_sum fun r hr => hpair p hp r hr
    _ = _ := by
      have hd : ∀ p ∈ P, ∑ r ∈ P, (if p = r then (R : ℝ) / p * (H : ℝ) ^ 2 else 0) =
          (R : ℝ) / p * (H : ℝ) ^ 2 := by
        intro p hp
        rw [sum_eq_single p] <;> simp_all [eq_comm]
      simp_rw [sum_add_distrib, sum_const, nsmul_eq_mul]
      rw [sum_congr rfl hd, ← sum_mul]
      simp only [div_eq_mul_inv, ← mul_sum, primeMass, A]
      ring

private lemma weighted_reindex (P : Finset ℕ) (hP : ∀ p ∈ P, 0 < p) (g b : ℕ → ℂ)
    (hmul : ∀ m n, g (m * n) = g m * g n) (α : ℝ)
    (Y H R : ℕ) (hR : 2 * Y + H ≤ R) :
    ∑ m ∈ Icc 1 R, (primeCount P m : ℂ) * (g m * phase (α * m) * window Y H b m) =
      ∑ k ∈ Icc 1 R, g k * ∑ p ∈ P, g p * dilation Y H b α p k := by
  let f : ℕ → ℂ := fun m => g m * phase (α * m) * window Y H b m
  change ∑ m ∈ Icc 1 R, (primeCount P m : ℂ) * f m = _
  simp only [primeCount, Complex.ofReal_sum, sum_mul]
  rw [sum_comm]
  simp_rw [mul_sum]
  rw [sum_comm (s := Icc 1 R)]
  refine sum_congr rfl fun p hp => ?_
  have hdiv : ∀ m : ℕ, (divIndicator p m : ℂ) * f m = if p ∣ m then f m else 0 := by
    intro m
    simp only [divIndicator]
    split_ifs <;> simp
  simp only [hdiv]
  rw [← sum_filter, sum_multiples p R (hP p hp)]
  have hsub : Icc 1 (R / p) ⊆ Icc 1 R := by
    intro k hk
    exact mem_Icc.mpr ⟨(mem_Icc.mp hk).1, (mem_Icc.mp hk).2.trans (Nat.div_le_self _ _)⟩
  calc
    _ = ∑ k ∈ Icc 1 (R / p), g k * (g p * dilation Y H b α p k) := by
      refine sum_congr rfl fun k _ => ?_
      dsimp only [f, dilation]
      rw [hmul]
      ring
    _ = _ := by
      refine sum_subset hsub fun k hk hk' => ?_
      have hklt : R / p < k := by
        have := (mem_Icc.mp hk).1
        simp only [mem_Icc, this, true_and, not_le] at hk'
        exact hk'
      rw [dilation_eq_zero Y H R p (hP p hp) hR b α hklt, mul_zero, mul_zero]


private lemma sum_window (Y H R : ℕ) (hR : 2 * Y + H ≤ R) (b f : ℕ → ℂ) :
    ∑ m ∈ Icc 1 R, f m * window Y H b m =
      ∑ n ∈ Ico Y (2 * Y), b n * ∑ j ∈ Icc 1 H, f (n + j) := by
  simp only [window, sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun n hn => ?_
  rw [← sum_filter]
  apply Finset.sum_nbij' (· - n) (n + ·)
  · intro m hm
    simp only [mem_filter, mem_Icc] at hm ⊢
    omega
  · intro j hj
    simp only [mem_filter, mem_Icc] at hj ⊢
    have := (mem_Ico.mp hn).2
    omega
  · intro m hm
    simp only [mem_filter] at hm
    omega
  · intro j _
    simp
  · intro m hm
    simp only [mem_filter] at hm
    rw [Nat.add_sub_of_le hm.2.1.le, mul_comm]

private lemma exists_phase_dual (T : ℕ → ℂ) :
    ∃ b : ℕ → ℂ, (∀ n, ‖b n‖ ≤ 1) ∧ ∀ n, b n * T n = (‖T n‖ : ℂ) := by
  let b : ℕ → ℂ := fun n => if T n = 0 then 0 else star (T n) / (‖T n‖ : ℂ)
  have hn : ∀ n, T n ≠ 0 → 0 < ‖T n‖ := fun n h => norm_pos_iff.mpr h
  refine ⟨b, ?_, ?_⟩
  · intro n
    by_cases h : T n = 0
    · simp [b, h]
    · simp [b, h, Complex.norm_real]
  · intro n
    by_cases h : T n = 0
    · simp [b, h]
    · have hnorm : (‖T n‖ : ℂ) ≠ 0 := by
        exact_mod_cast (hn n h).ne'
      simp only [b, if_neg h]
      apply (div_mul_eq_mul_div _ _ _).trans
      rw [mul_comm (star (T n)), Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow]
      field_simp

private lemma primeCount_error (P : Finset ℕ) (R H : ℕ) (f : ℕ → ℂ)
    (hf : ∀ m, ‖f m‖ ≤ H) (hP : ∀ p ∈ P, p.Prime)
    (hdiv : ∀ p ∈ P, ∀ r ∈ P, p * r ∣ R) :
    ‖∑ m ∈ Icc 1 R, ((primeMass P - primeCount P m : ℝ) : ℂ) * f m‖ ≤
      H * R * Real.sqrt (primeMass P) := by
  let μ := primeMass P
  have hμ : 0 ≤ μ := sum_nonneg fun _ _ => by positivity
  have ht : ∑ m ∈ Icc 1 R, |μ - primeCount P m| ≤ R * Real.sqrt μ := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
    have hcs := sq_sum_le_card_mul_sum_sq (s := Icc 1 R)
      (f := fun m => |μ - primeCount P m|)
    simp only [sq_abs, Nat.card_Icc, Nat.add_sub_cancel] at hcs
    calc
      _ ≤ (R : ℝ) * (∑ m ∈ Icc 1 R, (μ - primeCount P m) ^ 2) := hcs
      _ = (R : ℝ) * (∑ m ∈ Icc 1 R, (primeCount P m - μ) ^ 2) := by
        congr 1
        exact sum_congr rfl fun _ _ => by ring
      _ ≤ (R : ℝ) * (R * μ) :=
        mul_le_mul_of_nonneg_left (primeCount_variance P hP R hdiv) (by positivity)
      _ = _ := by rw [mul_pow, Real.sq_sqrt hμ]; ring
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ ∑ m ∈ Icc 1 R, |μ - primeCount P m| * (H : ℝ) :=
      sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (hf m) (abs_nonneg _)
    _ = (∑ m ∈ Icc 1 R, |μ - primeCount P m|) * (H : ℝ) := by rw [sum_mul]
    _ ≤ (R * Real.sqrt μ) * H := mul_le_mul_of_nonneg_right ht (by positivity)
    _ = _ := by ring

/-- An estimate for the weighted short sums with a fixed set of primes. -/
private lemma short_sum_estimate (P : Finset ℕ) (B Y H R : ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hB : ∀ p ∈ P, p ≤ B) (hR : 2 * Y + H ≤ R) (hR' : R ≤ 4 * Y)
    (hdiv : ∀ p ∈ P, ∀ r ∈ P, p * r ∣ R) (hμ : 1 ≤ primeMass P)
    (g : ℕ → ℂ) (hg : ∀ n, ‖g n‖ ≤ 1) (hmul : ∀ m n, g (m * n) = g m * g n)
    (α Q : ℝ) (hQ : 0 < Q)
    (hphase : ∀ p ∈ P, ∀ r ∈ P, p ≠ r → 2 / Q ≤ ‖phase (α * ((p : ℝ) - r)) - 1‖)
    (hoff : (P.card : ℝ) ^ 2 * (B + 1) * Q ≤ H) :
    primeMass P * (∑ n ∈ Ico Y (2 * Y), ‖∑ j ∈ Icc 1 H, g (n + j) * phase (α * j)‖) ≤
      9 * H * Y * Real.sqrt (primeMass P) := by
  let μ := primeMass P
  have hμ0 : 0 ≤ μ := by linarith
  let T : ℕ → ℂ := fun n => ∑ j ∈ Icc 1 H, g (n + j) * phase (α * ((n + j : ℕ) : ℝ))
  obtain ⟨b, hb, hbT⟩ := exists_phase_dual T
  have hT : ∀ n, ‖T n‖ = ‖∑ j ∈ Icc 1 H, g (n + j) * phase (α * j)‖ := by
    intro n
    have he : T n = phase (α * n) * ∑ j ∈ Icc 1 H, g (n + j) * phase (α * j) := by
      unfold T
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [Nat.cast_add, mul_add, phase_add]
      ring
    rw [he, norm_mul, phase_norm, one_mul]
  let F : ℕ → ℂ := fun m => g m * phase (α * m) * window Y H b m
  have hF : ∀ m, ‖F m‖ ≤ H := by
    intro m
    dsimp only [F]
    rw [norm_mul, norm_mul, phase_norm, mul_one]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hg m)).trans (window_norm Y H b hb m)
  have hS : ∑ m ∈ Icc 1 R, F m =
      ((∑ n ∈ Ico Y (2 * Y), ‖∑ j ∈ Icc 1 H, g (n + j) * phase (α * j)‖ : ℝ) : ℂ) := by
    unfold F
    rw [sum_window Y H R hR b (fun m => g m * phase (α * m)), Complex.ofReal_sum]
    simp only [← hT, ← hbT, T]
  let U : ℂ := ∑ m ∈ Icc 1 R, (primeCount P m : ℂ) * F m
  let E : ℂ := ∑ m ∈ Icc 1 R, ((μ - primeCount P m : ℝ) : ℂ) * F m
  have hsplit : (μ : ℂ) * (∑ m ∈ Icc 1 R, F m) = U + E := by
    unfold U E
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun m _ => ?_
    push_cast
    ring
  have hr : (R : ℝ) ≤ 4 * Y := by exact_mod_cast hR'
  have hE : ‖E‖ ≤ 4 * H * Y * Real.sqrt μ := by
    calc ‖E‖ ≤ H * R * Real.sqrt μ := primeCount_error P R H F hF hP hdiv
      _ ≤ (H : ℝ) * (4 * Y) * Real.sqrt μ := by gcongr
      _ = _ := by ring
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).pos
  have hU : ‖U‖ ≤ 5 * H * Y * Real.sqrt μ := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
    have hUeq : U = ∑ k ∈ Icc 1 R, g k * ∑ p ∈ P, g p * dilation Y H b α p k :=
      weighted_reindex P hpos g b hmul α Y H R hR
    rw [hUeq]
    have hcs := norm_sum_mul_sq_le (Icc 1 R) g (fun k => ∑ p ∈ P, g p * dilation Y H b α p k)
      (fun k _ => hg k)
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hcs
    have henergy := dilation_energy P B Y H R hpos hB hR g b hg hb α Q hQ hphase
    have hdiag : (R : ℝ) * (H : ℝ) ^ 2 * μ ≤ 4 * Y * (H : ℝ) ^ 2 * μ := by gcongr
    have hOff : (P.card : ℝ) ^ 2 * (B + 1) * Y * H * Q ≤ Y * (H : ℝ) ^ 2 * μ := by
      calc _ = ((P.card : ℝ) ^ 2 * (B + 1) * Q) * (Y * H) := by ring
        _ ≤ (H : ℝ) * (Y * H) := mul_le_mul_of_nonneg_right hoff (by positivity)
        _ ≤ (H : ℝ) * (Y * H) * μ := le_mul_of_one_le_right (by positivity) hμ
        _ = _ := by ring
    have henergy' : ∑ k ∈ Icc 1 R, ‖∑ p ∈ P, g p * dilation Y H b α p k‖ ^ 2 ≤
        5 * Y * (H : ℝ) ^ 2 * μ := by
      change _ ≤ (R : ℝ) * (H : ℝ) ^ 2 * μ + _ at henergy
      linarith only [henergy, hdiag, hOff]
    calc
      _ ≤ (R : ℝ) * ∑ k ∈ Icc 1 R, ‖∑ p ∈ P, g p * dilation Y H b α p k‖ ^ 2 := hcs
      _ ≤ (R : ℝ) * (5 * Y * (H : ℝ) ^ 2 * μ) := by gcongr
      _ ≤ (4 * (Y : ℝ)) * (5 * Y * (H : ℝ) ^ 2 * μ) := by gcongr
      _ ≤ _ := by
        rw [mul_pow, Real.sq_sqrt hμ0]
        nlinarith only [show (0 : ℝ) ≤ H ^ 2 * Y ^ 2 * μ by positivity]
  have hnorm : ‖(μ : ℂ) * (∑ m ∈ Icc 1 R, F m)‖ ≤ 9 * H * Y * Real.sqrt μ := by
    rw [hsplit]
    linarith only [norm_add_le U E, hU, hE]
  have hS0 : 0 ≤ ∑ n ∈ Ico Y (2 * Y), ‖∑ j ∈ Icc 1 H, g (n + j) * phase (α * j)‖ :=
    sum_nonneg fun _ _ => norm_nonneg _
  rw [hS, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg hμ0, abs_of_nonneg hS0] at hnorm
  exact hnorm


private theorem minor_arcs : OMA.R_Erdos67_erdos_67_variants_complex_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro ε hε
  obtain ⟨P, hP, hμ⟩ := exists_prime_sum (max 1 ((10 / ε) ^ 2))
  let μ := primeMass P
  change max 1 ((10 / ε) ^ 2) < μ at hμ
  have hμ1 : 1 ≤ μ := (le_max_left _ _).trans hμ.le
  have hμ0 : 0 ≤ μ := zero_le_one.trans hμ1
  let B := P.sup id
  have hB : ∀ p ∈ P, p ≤ B := fun p hp => Finset.le_sup (f := id) hp
  let C : ℝ := max (2 * B + 1) ((P.card : ℝ) ^ 2 * (B + 1))
  have hev : ∀ᶠ h : ℝ in Filter.atTop, max 1 C ≤ Real.log h :=
    Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop _)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually hev)
  refine ⟨max N 1, fun H hH => ?_⟩
  have hH1 : 1 ≤ H := (le_max_right _ _).trans hH
  have hH0 : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  let W := Real.log (H : ℝ) ^ (3 / 2 : ℝ)
  have hL : max 1 C ≤ Real.log (H : ℝ) := hN H ((le_max_left _ _).trans hH)
  have hL1 : 1 ≤ Real.log (H : ℝ) := (le_max_left _ _).trans hL
  have hLW : Real.log (H : ℝ) ≤ W := by
    calc Real.log (H : ℝ) = Real.log (H : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ W := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hW : 0 < W := zero_lt_one.trans_le (hL1.trans hLW)
  have hCW : C ≤ W := ((le_max_right _ _).trans hL).trans hLW
  let D := (∏ p ∈ P, p) ^ 2
  have hD : 0 < D := pow_pos (Finset.prod_pos fun p hp => (hP p hp).pos) 2
  refine ⟨max H D, ?_⟩
  intro Y hY g _ hmul hg α a q hcop hWq hqH happrox
  have hYH : H ≤ Y := (le_max_left _ _).trans hY
  have hYD : D ≤ Y := (le_max_right _ _).trans hY
  let R := (3 * Y / D + 1) * D
  have hR : 2 * Y + H ≤ R := by
    have := Nat.lt_div_mul_add (a := 3 * Y) hD
    dsimp only [R]
    rw [add_mul, one_mul]
    omega
  have hR' : R ≤ 4 * Y := by
    have := Nat.div_mul_le_self (3 * Y) D
    dsimp only [R]
    rw [add_mul, one_mul]
    omega
  have hdiv : ∀ p ∈ P, ∀ r ∈ P, p * r ∣ R := by
    intro p hp r hr
    have h : p * r ∣ D := by
      unfold D
      rw [pow_two]
      exact mul_dvd_mul (Finset.dvd_prod_of_mem id hp) (Finset.dvd_prod_of_mem id hr)
    exact h.trans (dvd_mul_left _ _)
  have hq0r : (0 : ℝ) < q := hW.trans hWq
  have hq0 : 0 < q := by exact_mod_cast hq0r
  have hQW : (q : ℝ) * W ≤ H := (le_div_iff₀ hW).mp hqH
  have happrox' : |(q : ℝ) * α - a| ≤ 1 / (q : ℝ) := by
    refine happrox.trans ?_
    rw [div_le_div_iff₀ hH0 hq0r]
    simpa [mul_comm] using hQW
  have hphase : ∀ p ∈ P, ∀ r ∈ P, p ≠ r → 2 / (q : ℝ) ≤ ‖phase (α * ((p : ℝ) - r)) - 1‖ := by
    intro p hp r hr hne
    let d : ℤ := (p : ℤ) - r
    have hd : d ≠ 0 := by
      dsimp only [d]
      omega
    have hdr : (d : ℝ) = (p : ℝ) - r := by simp [d]
    have hpB : (p : ℝ) ≤ B := by exact_mod_cast hB p hp
    have hrB : (r : ℝ) ≤ B := by exact_mod_cast hB r hr
    have hBq : (2 * B : ℕ) < q := by
      have hh : (2 * B + 1 : ℝ) ≤ W := (le_max_left _ _).trans hCW
      exact_mod_cast (show (2 * B : ℝ) < q by linarith)
    have hdB : d.natAbs ≤ B := by
      have h : |(d : ℝ)| ≤ B := by
        rw [hdr, abs_le]
        constructor <;> linarith [Nat.cast_nonneg p (α := ℝ), Nat.cast_nonneg r (α := ℝ)]
      rw [← Int.cast_abs, ← Nat.cast_natAbs] at h
      exact_mod_cast h
    have hdq : d.natAbs < q := by omega
    have hdq' : 2 * d.natAbs ≤ q := (Nat.mul_le_mul_left 2 hdB).trans hBq.le
    rw [← hdr]
    exact minor_phase_gap α a d q hq0 hcop hd hdq happrox' hdq'
  have hoff : (P.card : ℝ) ^ 2 * (B + 1) * q ≤ H := by
    calc _ ≤ W * q := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hCW) hq0r.le
      _ ≤ H := by simpa [mul_comm] using hQW
  have hest := short_sum_estimate P B Y H R hP hB hR hR' hdiv hμ1 g hg hmul α q hq0r hphase hoff
  have hroot : 10 / ε ≤ Real.sqrt μ := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt hμ0]
    exact (le_max_right _ _).trans hμ.le
  have hεroot : 9 ≤ ε * Real.sqrt μ := by
    have := (div_le_iff₀ hε).mp hroot
    linarith
  have hbound : 9 * (H : ℝ) * Y * Real.sqrt μ ≤ μ * (ε * H * Y) := by
    calc _ ≤ (ε * Real.sqrt μ) * (H * Y * Real.sqrt μ) := by
          simpa only [mul_assoc] using
            mul_le_mul_of_nonneg_right hεroot (by positivity : 0 ≤ (H : ℝ) * Y * Real.sqrt μ)
      _ = _ := by
        calc _ = ε * H * Y * (Real.sqrt μ) ^ 2 := by ring
          _ = _ := by rw [Real.sq_sqrt hμ0]; ring
  have hμpos : 0 < μ := zero_lt_one.trans_le hμ1
  apply le_of_mul_le_mul_left _ hμpos
  simpa only [phase, Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc] using hest.trans hbound

end OMA.MinorArcs

/-- The minor-arc bound for short exponential sums of a bounded completely multiplicative function. -/
theorem OMA.solution : OMA.R_Erdos67_erdos_67_variants_complex_R1_H2_R1_H1_R1_H1_R1.H2 :=
  OMA.MinorArcs.minor_arcs
