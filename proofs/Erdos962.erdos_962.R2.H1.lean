import OMAReductions.R_Erdos962_erdos_962_R2
import Mathlib

/-!
# Counting smooth integers in a dyadic interval

Multiply each product of distinct odd primes by a power of two to put it in the interval.
The odd prime divisors recover the input subset.
-/

namespace Erdos962SeedMass

open scoped BigOperators Classical

private theorem exists_dyadic_scale (X n : ℕ) (hn : 0 < n) (hnX : n ≤ X) :
    ∃ k : ℕ, X ≤ n * 2 ^ k ∧ n * 2 ^ k ≤ 2 * X := by
  have hex : ∃ k : ℕ, X ≤ n * 2 ^ k := by
    refine ⟨X, (Nat.lt_pow_self (by decide : 1 < 2)).le.trans ?_⟩
    simpa using Nat.mul_le_mul_right (2 ^ X) (Nat.succ_le_of_lt hn)
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases hk : Nat.find hex with _ | k
  · simp only [pow_zero, mul_one]
    omega
  · have hprev : n * 2 ^ k < X := by
      apply Nat.lt_of_not_ge
      exact Nat.find_min hex (by omega)
    rw [pow_succ, ← mul_assoc]
    omega

private theorem primeFactors_two_pow_subset (k : ℕ) :
    (2 ^ k : ℕ).primeFactors ⊆ {2} := by
  intro p hp
  obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
  exact Finset.mem_singleton.mpr
    ((Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp (hprime.dvd_of_dvd_pow hdvd))

/-- Each subset of d odd primes at most y yields a distinct H-smooth seed in [X, 2X]. -/
theorem choose_le_smooth_interval (X H y d : ℕ) (hX : 0 < X) (hH : 2 ≤ H) (hy : y ≤ H)
    (hprod : y ^ d ≤ X) :
    ((Nat.primesLE y).erase 2).card.choose d ≤
      ((Finset.Icc X (2 * X)).filter (fun u => ∀ p : ℕ, p.Prime → p ∣ u → p ≤ H)).card := by
  let P := (Nat.primesLE y).erase 2
  let T := P.powersetCard d
  let S := (Finset.Icc X (2 * X)).filter (fun u => ∀ p : ℕ, p.Prime → p ∣ u → p ≤ H)
  have hmem (t : T) {p : ℕ} (hp : p ∈ t.val) : p ≠ 2 ∧ p ≤ y ∧ p.Prime := by
    have ht : t.val ⊆ P := (Finset.mem_powersetCard.mp t.property).1
    obtain ⟨hodd, hprime⟩ := Finset.mem_erase.mp (ht hp)
    exact ⟨hodd, Nat.mem_primesLE.mp hprime⟩
  have hnonzero (t : T) : t.val.prod id ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ hp => (hmem t hp).2.2.ne_zero
  have hscale (t : T) : ∃ k : ℕ, X ≤ t.val.prod id * 2 ^ k ∧
      t.val.prod id * 2 ^ k ≤ 2 * X := by
    apply exists_dyadic_scale X _ (Nat.pos_of_ne_zero (hnonzero t))
    have hcard : t.val.card = d := (Finset.mem_powersetCard.mp t.property).2
    calc
      t.val.prod id ≤ y ^ t.val.card :=
        Finset.prod_le_pow_card _ _ _ (fun _ hp => (hmem t hp).2.1)
      _ ≤ X := hcard ▸ hprod
  choose k hlower hupper using hscale
  let f (t : T) : ℕ := t.val.prod id * 2 ^ k t
  have hfac (t : T) : (f t).primeFactors = t.val ∪ (2 ^ k t : ℕ).primeFactors := by
    have ht : (t.val.prod id).primeFactors = t.val :=
      Nat.primeFactors_prod (fun _ hp => (hmem t hp).2.2)
    dsimp [f]
    rw [Nat.primeFactors_mul (hnonzero t) (pow_ne_zero _ (by decide)), ht]
  have hrecovers (t : T) : (f t).primeFactors.erase 2 = t.val := by
    rw [hfac]
    ext p
    simp only [Finset.mem_erase, Finset.mem_union]
    constructor
    · rintro ⟨hodd, hp | hp⟩
      · exact hp
      · exact (hodd (Finset.mem_singleton.mp (primeFactors_two_pow_subset _ hp))).elim
    · intro hp
      exact ⟨(hmem t hp).1, Or.inl hp⟩
  have hf (t : T) : f t ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlower t, hupper t⟩, ?_⟩
    intro p hp hd
    have hpd : p ∈ (f t).primeFactors :=
      hp.mem_primeFactors hd (hX.trans_le (hlower t)).ne'
    rw [hfac] at hpd
    rcases Finset.mem_union.mp hpd with ht | htwo
    · exact (hmem t ht).2.1.trans hy
    · have hp2 := Finset.mem_singleton.mp (primeFactors_two_pow_subset _ htwo)
      exact hp2.trans_le hH
  let g (t : T) : S := ⟨f t, hf t⟩
  have hg : Function.Injective g := by
    intro t u h
    have he : f t = f u := congrArg Subtype.val h
    apply Subtype.ext
    rw [← hrecovers t, ← hrecovers u, he]
  calc
    P.card.choose d = T.card := (Finset.card_powersetCard d P).symm
    _ ≤ S.card := Finset.card_le_card_of_injective hg

end Erdos962SeedMass

/- The Chebyshev lower bound and the binomial estimate used for the smooth seeds. -/

open Filter Finset
open scoped Topology Asymptotics

namespace Erdos962SeedMass

theorem oddPrimeCount_eventually : ∀ᶠ Y : ℝ in atTop,
    1 < Y ∧ Y / (8 * Real.log Y) ≤ (((Nat.primesLE ⌊Y⌋₊).erase 2).card : ℝ) := by
  have slow := (isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).bound
    (show (0 : ℝ) < 1 / 64 by norm_num)
  filter_upwards [slow, eventually_ge_atTop (8 : ℝ)] with Y hslow hY
  have hY1 : 1 < Y := by linarith
  have hYpos : 0 < Y := by linarith
  have hlog := Real.log_pos hY1
  have hsqrt : 0 ≤ Real.sqrt Y := Real.sqrt_nonneg _
  have hsq : (Real.sqrt Y) ^ 2 = Y := Real.sq_sqrt hYpos.le
  have hsp : 1 ≤ Real.sqrt Y := Real.le_sqrt_of_sq_le (by linarith)
  rw [Real.norm_of_nonneg hlog.le, ← Real.sqrt_eq_rpow,
    Real.norm_of_nonneg hsqrt] at hslow
  have hsqrtlog : Real.sqrt Y * Real.log Y ≤ Y / 64 := by
    calc
      _ ≤ Real.sqrt Y * (1 / 64 * Real.sqrt Y) :=
        mul_le_mul_of_nonneg_left hslow hsqrt
      _ = Y / 64 := by nlinarith only [hsq]
  have hlogY2 : Real.log (Y + 2) ≤ 2 * Real.log Y := by
    have hprod := mul_nonneg hYpos.le (show 0 ≤ Y - 2 by linarith)
    have hpow : Y + 2 ≤ Y ^ 2 := by nlinarith [hprod]
    have hmono := Real.log_le_log (by linarith : 0 < Y + 2) hpow
    simpa only [Real.log_pow, Nat.cast_ofNat] using hmono
  have hlogsmall : Real.log Y ≤ Y / 64 :=
    (le_mul_of_one_le_left hlog.le hsp).trans hsqrtlog
  have htheta := Chebyshev.theta_ge' (le_of_lt hY1)
  have hlog2lo : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2hi : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hlower : Y / 8 + Real.log 2 ≤ Chebyshev.theta Y := by
    linarith only [mul_le_mul_of_nonneg_left hlog2lo (sub_nonneg.mpr hY1.le),
      hlog2hi, htheta, hlogY2, hlogsmall, hsqrtlog, hY]
  let P := Nat.primesLE ⌊Y⌋₊
  have htwo : 2 ∈ P := Nat.mem_primesLE.mpr
    ⟨Nat.le_floor (by linarith : (2 : ℝ) ≤ Y), Nat.prime_two⟩
  have hthetaSum : Chebyshev.theta Y = ∑ p ∈ P, Real.log p := by
    rw [Chebyshev.theta_eq_theta_coe_floor, Chebyshev.theta_eq_sum_primesLE_log]
  have hthetaBound : Chebyshev.theta Y ≤ ((P.erase 2).card : ℝ) * Real.log Y + Real.log 2 := by
    rw [hthetaSum, ← Finset.sum_erase_add _ _ htwo]
    simp only [Nat.cast_ofNat]
    apply add_le_add_left
    calc
      _ ≤ ∑ _p ∈ P.erase 2, Real.log Y := by
        apply Finset.sum_le_sum
        intro p hp
        have hmem := Nat.mem_primesLE.mp (Finset.mem_of_mem_erase hp)
        have hpFloor : (p : ℝ) ≤ (⌊Y⌋₊ : ℕ) := by exact_mod_cast hmem.1
        exact Real.log_le_log (by exact_mod_cast hmem.2.pos)
          (hpFloor.trans (Nat.floor_le hYpos.le))
      _ = _ := by simp
  refine ⟨hY1, (div_le_iff₀ (by positivity : 0 < 8 * Real.log Y)).mpr ?_⟩
  change Y ≤ ((P.erase 2).card : ℝ) * (8 * Real.log Y)
  calc
    Y ≤ 8 * (((P.erase 2).card : ℝ) * Real.log Y) := by linarith [hlower.trans hthetaBound]
    _ = _ := by ring

theorem pow_le_choose_of_mul_le {c : ℝ} {n d : ℕ}
    (hc : 1 ≤ c) (h : 2 * c * (d : ℝ) ≤ n) : c ^ d ≤ (n.choose d : ℝ) := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hcd : (d : ℝ) ≤ c * d := le_mul_of_one_le_left hd hc
  have hdn : d ≤ n + 1 := by
    exact_mod_cast (show (d : ℝ) ≤ (n : ℝ) + 1 by linarith)
  have hbase : c * (d : ℝ) ≤ (↑(n + 1 - d : ℕ) : ℝ) := by
    rw [Nat.cast_sub hdn, Nat.cast_add, Nat.cast_one]
    linarith
  have hf : (d.factorial : ℝ) ≤ (d : ℝ) ^ d := by
    exact_mod_cast Nat.factorial_le_pow d
  refine le_trans ?_ (Nat.pow_le_choose (α := ℝ) d n)
  rw [le_div_iff₀ (by positivity)]
  calc
    c ^ d * (d.factorial : ℝ) ≤ c ^ d * (d : ℝ) ^ d :=
      mul_le_mul_of_nonneg_left hf (by positivity)
    _ = (c * (d : ℝ)) ^ d := (mul_pow _ _ _).symm
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hbase _

end Erdos962SeedMass

/- Uniform power and logarithm comparisons for the prescribed shell width. -/

open Filter
open scoped Topology Asymptotics

namespace Erdos962SeedMass

theorem scales_for_every_cell (s : ℝ) (hs : 1 / 2 < s) (hs' : s ≤ 3 / 4) :
    ∀ᶠ j : ℕ in atTop,
      let t := (j : ℝ) + 1
      let H : ℕ := 2 ^ ⌊t ^ s⌋₊
      ∀ a : ℕ, 2 ^ j ≤ a * H → a * H ≤ 2 ^ (j + 1) + H →
        ∃ d : ℕ, ∃ Y : ℝ, 2 ≤ H ∧ 0 < d ∧ (d : ℝ) ≤ 5 * t ∧
          128 * t ^ 2 ≤ Y ∧ Real.log Y ≤ t ∧ Y ≤ (H : ℝ) ∧
          Y ^ d = ((a + 1 : ℕ) : ℝ) ∧ 2 * (128 * t ^ 2) ^ d ≤ Real.sqrt (H : ℝ) := by
  have hs0 : 0 < s := by linarith
  have hs1 : s < 1 := by linarith
  have hdiff : 0 < 2 * s - 1 := by linarith
  have htends : Tendsto (fun j : ℕ => (j : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun j => le_add_of_nonneg_right (zero_le_one : (0 : ℝ) ≤ 1))
      tendsto_natCast_atTop_atTop
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have slow := (isLittleO_log_rpow_atTop hdiff).bound
    (show 0 < Real.log 2 / 256 by positivity)
  have grow := (tendsto_rpow_atTop hs0).comp htends
  have growComp := (tendsto_rpow_atTop (sub_pos.mpr hs1)).comp htends
  filter_upwards [eventually_ge_atTop (3 : ℕ), grow.eventually_ge_atTop (2 : ℝ),
    growComp.eventually_ge_atTop (4 : ℝ), htends.eventually slow] with j hj hgrow hcomp hslow
  let t : ℝ := (j : ℝ) + 1
  let ell : ℕ := ⌊t ^ s⌋₊
  let H : ℕ := 2 ^ ell
  let d : ℕ := (j + 2) / ell + 1
  change 2 ≤ t ^ s at hgrow
  change 4 ≤ t ^ (1 - s) at hcomp
  change ‖Real.log t‖ ≤ Real.log 2 / 256 * ‖t ^ (2 * s - 1)‖ at hslow
  have hjt : (j : ℝ) = t - 1 := by dsimp [t]; ring
  have ht4 : 4 ≤ t := by
    have hjR : (3 : ℝ) ≤ j := by exact_mod_cast hj
    linarith
  have ht1 : 1 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  have hlogt := Real.log_nonneg ht1
  have hlog2t : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) (by linarith)
  rw [Real.norm_of_nonneg hlogt, Real.norm_of_nonneg (by positivity)] at hslow
  have hpow_id : t ^ (1 - s) * t ^ s = t := by
    rw [← Real.rpow_add ht0, sub_add_cancel, Real.rpow_one]
  have hpow_merge : t ^ (1 - s) * t ^ (2 * s - 1) = t ^ s := by
    rw [← Real.rpow_add ht0, show 1 - s + (2 * s - 1) = s by ring]
  have hsmall : t ^ s ≤ t / 4 := by
    have hm := mul_le_mul_of_nonneg_right hcomp (show 0 ≤ t ^ s by positivity)
    rw [hpow_id] at hm
    linarith
  have hell_hi : (ell : ℝ) ≤ t ^ s := Nat.floor_le (by positivity)
  have hell_lo : t ^ s / 2 ≤ (ell : ℝ) := by
    have hf : t ^ s < (ell : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hell0 : 0 < ell := by
    exact_mod_cast (show 0 < (ell : ℝ) by linarith)
  have hellj : ell ≤ j := by
    exact_mod_cast (show (ell : ℝ) ≤ (j : ℝ) by linarith)
  have hH2 : 2 ≤ H := by
    simpa only [H, pow_one] using
      Nat.pow_le_pow_right (by norm_num : 0 < (2 : ℕ)) hell0
  have hHpos : 0 < (H : ℝ) := by positivity
  have hd0 : 0 < d := Nat.succ_pos _
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd0
  have hdecomp : (j + 2) / ell * ell + (j + 2) % ell = j + 2 := by
    rw [mul_comm ((j + 2) / ell)]
    exact Nat.div_add_mod (j + 2) ell
  have hdmin : j + 2 ≤ d * ell := by
    dsimp only [d]
    rw [Nat.add_mul, one_mul]
    have hmod := Nat.mod_lt (j + 2) hell0
    omega
  have hdiv : (d : ℝ) * (ell : ℝ) ≤ t + 1 + (ell : ℝ) := by
    have hn : d * ell ≤ j + 2 + ell := by
      dsimp only [d]
      rw [Nat.add_mul, one_mul]
      exact Nat.add_le_add_right (Nat.div_mul_le_self (j + 2) ell) _
    have hc : (d : ℝ) * (ell : ℝ) ≤ (j : ℝ) + 2 + (ell : ℝ) := by
      exact_mod_cast hn
    linarith only [hc, hjt]
  have hdPow : (d : ℝ) ≤ 5 * t ^ (1 - s) := by
    apply (mul_le_mul_iff_right₀ (show 0 < t ^ s by positivity)).mp
    calc
      t ^ s * (d : ℝ) ≤ 2 * ((d : ℝ) * (ell : ℝ)) := by
        linarith only [mul_le_mul_of_nonneg_left hell_lo hdR.le]
      _ ≤ 5 * t := by linarith only [hdiv, hell_hi, hsmall, ht4]
      _ = t ^ s * (5 * t ^ (1 - s)) := by
        rw [mul_comm (t ^ s), mul_assoc, hpow_id]
  have hdSmall : (d : ℝ) ≤ 5 * t := by
    have htbound := Real.rpow_le_rpow_of_exponent_le ht1 (show 1 - s ≤ 1 by linarith)
    rw [Real.rpow_one] at htbound
    exact hdPow.trans (mul_le_mul_of_nonneg_left htbound (by norm_num))
  have hlogH : Real.log (H : ℝ) = (ell : ℝ) * Real.log 2 := by
    simp [H, Real.log_pow]
  let D : ℝ := 128 * t ^ 2
  have hDpos : 0 < D := by dsimp [D]; positivity
  have hlogD : Real.log D ≤ 9 * Real.log t := by
    have heq : Real.log D = 7 * Real.log 2 + 2 * Real.log t := by
      dsimp [D]
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
        show (128 : ℝ) = (2 : ℝ) ^ (7 : ℕ) by norm_num, Real.log_pow]
      norm_num
    linarith only [heq, hlog2t]
  have hbudget : 2 * D ^ d ≤ Real.sqrt (H : ℝ) := by
    apply (Real.log_le_log_iff (by positivity) (Real.sqrt_pos.2 hHpos)).mp
    calc
      Real.log (2 * D ^ d) = Real.log 2 + (d : ℝ) * Real.log D := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      _ ≤ 46 * t ^ (1 - s) * Real.log t := by
        have h1 := mul_le_mul_of_nonneg_left hlogD hdR.le
        have h2 := mul_le_mul_of_nonneg_right hdPow (show 0 ≤ 9 * Real.log t by positivity)
        have h3 := le_mul_of_one_le_left hlogt (show 1 ≤ t ^ (1 - s) by linarith)
        linarith only [h1, h2, h3, hlog2t]
      _ ≤ 46 * t ^ (1 - s) * (Real.log 2 / 256 * t ^ (2 * s - 1)) :=
        mul_le_mul_of_nonneg_left hslow (by positivity)
      _ = (46 / 256 : ℝ) * Real.log 2 * t ^ s := by
        calc
          _ = (46 / 256 : ℝ) * Real.log 2 * (t ^ (1 - s) * t ^ (2 * s - 1)) := by ring
          _ = _ := by rw [hpow_merge]
      _ ≤ (Real.log 2 / 4) * t ^ s := by
        have hc : (46 / 256 : ℝ) ≤ 1 / 4 := by norm_num
        linarith only [mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hc hlog2.le) (show 0 ≤ t ^ s by positivity)]
      _ ≤ Real.log (Real.sqrt (H : ℝ)) := by
        rw [Real.sqrt_eq_rpow, Real.log_rpow hHpos, hlogH]
        linarith only [mul_le_mul_of_nonneg_right hell_lo hlog2.le]
  change ∀ a : ℕ, 2 ^ j ≤ a * H → a * H ≤ 2 ^ (j + 1) + H → _
  intro a ha hb
  let x : ℕ := a + 1
  have hx0 : 0 < (x : ℝ) := by dsimp [x]; positivity
  have hxhi : x ≤ 2 ^ (j + 2) := by
    have hHle : H ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hellj
    have hm : a ≤ a * H := by
      simpa only [mul_one] using Nat.mul_le_mul_left a (show 1 ≤ H by omega)
    have hjpos : 0 < (2 : ℕ) ^ j := by positivity
    dsimp only [x]
    rw [pow_succ] at hb
    rw [pow_add]
    norm_num
    omega
  have hlogxlo : t / 2 * Real.log 2 ≤ Real.log (x : ℝ) := by
    have hn : 2 ^ j ≤ x * H :=
      ha.trans (Nat.mul_le_mul_right H (Nat.le_succ a))
    have hnR : (2 : ℝ) ^ j ≤ (x : ℝ) * (H : ℝ) := by exact_mod_cast hn
    have hl := Real.log_le_log (by positivity) hnR
    rw [Real.log_pow, Real.log_mul hx0.ne' hHpos.ne', hlogH] at hl
    have hrem : t / 2 ≤ (j : ℝ) - (ell : ℝ) := by
      linarith only [hell_hi, hsmall, ht4, hjt]
    linarith only [mul_le_mul_of_nonneg_right hrem hlog2.le, hl]
  have hlogxhi : Real.log (x : ℝ) ≤ ((d : ℝ) * (ell : ℝ)) * Real.log 2 := by
    have hxhiR : (x : ℝ) ≤ (2 : ℝ) ^ (j + 2) := by exact_mod_cast hxhi
    have hl := Real.log_le_log hx0 hxhiR
    rw [Real.log_pow] at hl
    exact hl.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hdmin) hlog2.le)
  let Y : ℝ := (x : ℝ) ^ (1 / (d : ℝ))
  have hY0 : 0 < Y := by dsimp [Y]; positivity
  have hlogY : Real.log Y = Real.log (x : ℝ) / (d : ℝ) := by
    dsimp [Y]
    rw [Real.log_rpow hx0]
    ring
  have hlogYhi : Real.log Y ≤ (ell : ℝ) * Real.log 2 := by
    rw [hlogY, div_le_iff₀ hdR]
    linarith only [hlogxhi]
  have hlogYlo : Real.log 2 / 10 * t ^ s ≤ Real.log Y := by
    rw [hlogY, le_div_iff₀ hdR]
    calc
      _ ≤ (Real.log 2 / 10 * t ^ s) * (5 * t ^ (1 - s)) :=
        mul_le_mul_of_nonneg_left hdPow (by positivity)
      _ = t / 2 * Real.log 2 := by
        calc
          _ = Real.log 2 / 2 * (t ^ (1 - s) * t ^ s) := by ring
          _ = _ := by rw [hpow_id]; ring
      _ ≤ _ := hlogxlo
  have hDY : D ≤ Y := by
    apply (Real.log_le_log_iff hDpos hY0).mp
    have hpow_le := Real.rpow_le_rpow_of_exponent_le ht1 (show 2 * s - 1 ≤ s by linarith)
    calc
      Real.log D ≤ 9 * Real.log t := hlogD
      _ ≤ 9 * (Real.log 2 / 256 * t ^ (2 * s - 1)) :=
        mul_le_mul_of_nonneg_left hslow (by norm_num)
      _ ≤ 9 * (Real.log 2 / 256 * t ^ s) := by gcongr
      _ ≤ Real.log 2 / 10 * t ^ s := by
        linarith only [show 0 ≤ Real.log 2 * t ^ s by positivity]
      _ ≤ _ := hlogYlo
  have hYH : Y ≤ (H : ℝ) :=
    (Real.log_le_log_iff hY0 hHpos).mp (hlogH ▸ hlogYhi)
  have hlogYt : Real.log Y ≤ t := by
    have hlog2one : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have h := mul_le_mul_of_nonneg_left hlog2one (Nat.cast_nonneg ell)
    linarith only [h, hlogYhi, hell_hi, hsmall, ht4]
  have hYpow : Y ^ d = (x : ℝ) := by
    calc
      _ = (x : ℝ) ^ ((1 / (d : ℝ)) * (d : ℝ)) := by
        dsimp [Y]
        rw [Real.rpow_mul hx0.le, Real.rpow_natCast]
      _ = _ := by rw [div_mul_cancel₀ _ hdR.ne', Real.rpow_one]
  exact ⟨d, Y, hH2, hd0, hdSmall, hDY, hlogYt, hYH, hYpow, hbudget⟩

end Erdos962SeedMass

namespace Erdos962SeedMass

open Filter Finset

theorem harmonic_lower_of_card {X H : ℕ} {D : ℝ} {d : ℕ}
    (hX : 0 < X) (hH : 0 < H) (hD : 0 < D)
    (hbudget : 2 * D ^ d ≤ Real.sqrt (H : ℝ))
    (S : Finset ℕ) (hS : S ⊆ Finset.Icc X (2 * X))
    (hcard : (X : ℝ) / D ^ d ≤ (S.card : ℝ)) :
    Real.sqrt (H : ℝ) ≤ ∑ u ∈ S, (H : ℝ) / (u : ℝ) := by
  have hXr : 0 < (X : ℝ) := by exact_mod_cast hX
  have hHr : 0 < (H : ℝ) := by exact_mod_cast hH
  have hsqrt : 0 < Real.sqrt (H : ℝ) := Real.sqrt_pos.2 hHr
  calc
    Real.sqrt (H : ℝ) = (H : ℝ) / Real.sqrt (H : ℝ) := by
      apply (eq_div_iff hsqrt.ne').mpr
      simpa only [pow_two] using Real.sq_sqrt hHr.le
    _ ≤ (H : ℝ) / (2 * D ^ d) :=
      div_le_div_of_nonneg_left hHr.le (by positivity) hbudget
    _ = ((X : ℝ) / D ^ d) * ((H : ℝ) / (2 * (X : ℝ))) := by
      field_simp
    _ ≤ (S.card : ℝ) * ((H : ℝ) / (2 * (X : ℝ))) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = ∑ _u ∈ S, (H : ℝ) / (2 * (X : ℝ)) := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro u hu
      obtain ⟨huLo, huHi⟩ := Finset.mem_Icc.mp (hS hu)
      have huPos : 0 < (u : ℝ) := by exact_mod_cast hX.trans_le huLo
      have huHiR : (u : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast huHi
      exact div_le_div_of_nonneg_left hHr.le huPos huHiR

end Erdos962SeedMass

open Filter Finset Erdos962SeedMass

/-- H1 of the harmonic-mass and signed-remainder criterion from PR #116359. -/
theorem OMA.solution : OMA.R_Erdos962_erdos_962_R2.H1 := by
  classical
  intro ε hε hquarter
  obtain ⟨Y₀, hprime⟩ := eventually_atTop.mp oddPrimeCount_eventually
  have htends : Tendsto (fun j : ℕ => (j : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun j => le_add_of_nonneg_right (zero_le_one : (0 : ℝ) ≤ 1))
      tendsto_natCast_atTop_atTop
  obtain ⟨J, hJ⟩ := eventually_atTop.mp
    ((scales_for_every_cell (1 / 2 + ε) (by linarith) (by linarith)).and
      (htends.eventually_ge_atTop Y₀))
  refine ⟨J, ?_⟩
  intro j hj
  let t : ℝ := (j : ℝ) + 1
  let H : ℕ := 2 ^ ⌊t ^ (1 / 2 + ε : ℝ)⌋₊
  change ∀ a : ℕ, 2 ^ j ≤ a * H → a * H ≤ 2 ^ (j + 1) + H → _
  intro a ha hb
  let X : ℕ := a + 1
  let D : ℝ := 128 * t ^ 2
  let S := (Finset.Icc X (2 * X)).filter (fun u => ∀ p : ℕ, p.Prime → p ∣ u → p ≤ H)
  obtain ⟨d, Y, hH, hd, hdt, hDY, hlogY, hYH, hpowY, hbudget⟩ := (hJ j hj).1 a ha hb
  have ht1 : 1 ≤ t := by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) j]
  have ht0 : 0 < t := by linarith
  have hD0 : 0 < D := by dsimp [D]; positivity
  have hDt : t ≤ D := by
    have hsq := mul_nonneg ht0.le (sub_nonneg.mpr ht1)
    dsimp [D]
    nlinarith only [hsq, ht1]
  have hY0 : 0 < Y := hD0.trans_le hDY
  have hfloorH : ⌊Y⌋₊ ≤ H := Nat.cast_le.mp ((Nat.floor_le hY0.le).trans hYH)
  have hfloorPow : ⌊Y⌋₊ ^ d ≤ X := by
    have hx := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) ⌊Y⌋₊) (Nat.floor_le hY0.le) d
    rw [hpowY] at hx
    exact_mod_cast hx
  let N := ((Nat.primesLE ⌊Y⌋₊).erase 2).card
  have hY₀ : Y₀ ≤ Y := (hJ j hj).2.trans (hDt.trans hDY)
  obtain ⟨hone, hNlog⟩ := hprime Y hY₀
  have hlogPos := Real.log_pos hone
  have hN : Y / (8 * t) ≤ (N : ℝ) :=
    (div_le_div_of_nonneg_left hY0.le (by positivity : 0 < 8 * Real.log Y)
      (mul_le_mul_of_nonneg_left hlogY (by norm_num))).trans hNlog
  have hratio : 2 * (d : ℝ) / D ≤ 1 / (8 * t) := by
    apply (div_le_div_iff₀ hD0 (by positivity)).mpr
    dsimp [D]
    nlinarith only [mul_le_mul_of_nonneg_right hdt ht0.le, sq_nonneg t]
  have hNmul : 2 * (Y / D) * (d : ℝ) ≤ (N : ℝ) := by
    calc
      _ = Y * (2 * (d : ℝ) / D) := by ring
      _ ≤ Y * (1 / (8 * t)) := mul_le_mul_of_nonneg_left hratio hY0.le
      _ = Y / (8 * t) := by ring
      _ ≤ _ := hN
  have hbino : (Y / D) ^ d ≤ (N.choose d : ℝ) :=
    pow_le_choose_of_mul_le ((one_le_div hD0).2 hDY) hNmul
  have hX : 0 < X := by dsimp [X]; omega
  have hchoose : (N.choose d : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast choose_le_smooth_interval X H ⌊Y⌋₊ d hX hH hfloorH hfloorPow
  have htotal : (X : ℝ) / D ^ d ≤ (S.card : ℝ) := by
    calc
      _ = (Y / D) ^ d := by rw [div_pow, hpowY]
      _ ≤ _ := hbino.trans hchoose
  exact harmonic_lower_of_card hX (by omega) hD0 hbudget S (Finset.filter_subset _ _) htotal
