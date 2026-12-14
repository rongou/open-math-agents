import FormalConjectures.GreensOpenProblems.«43»
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The bounded-overlap case of Green's linear sieve bound

Double-count the incidences between primes and the integers they cover. At multiplicity
at most two, the union contains at least half the incidences. The rounding loss is at
most one per prime, and the required reciprocal mass follows from Chebyshev bounds on
successive intervals `(x, 16 * x]`. The only remaining hypothesis is the uniform bound
for families with a triple overlap.
-/

namespace OMA.R_Green43_green_43_variants_range_N051_N052_linear_R2

open Filter Topology Finset Green43
open scoped BigOperators

-- Credit: @bigdegenenergy.

/-- With reciprocal prime mass at least 1/1000, multiplicity at most two suffices. -/
def H1 : Prop :=
  ∀ᶠ N : ℕ in atTop,
    let lo := (N : ℝ) ^ (0.51 : ℝ)
    let hi := (N : ℝ) ^ (0.52 : ℝ)
    let P := (Icc 1 ⌊hi⌋₊).filter (fun p : ℕ => p.Prime ∧ lo ≤ (p : ℝ) ∧ (p : ℝ) < hi)
    (1 / 1000 : ℝ) ≤ ∑ p ∈ P, (p : ℝ)⁻¹ →
    ∀ a : ℕ → ℤ,
      (∀ n ∈ Icc (1 : ℤ) (N : ℤ), (P.filter (fun p : ℕ => (p : ℤ) ∣ n - a p)).card ≤ 2) →
      (1 / 10000 : ℝ) * N ≤ sievedCard N a lo hi

/-- The open remainder: a uniform linear lower bound when a triple overlap occurs. -/
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
    let lo := (N : ℝ) ^ (0.51 : ℝ)
    let hi := (N : ℝ) ^ (0.52 : ℝ)
    let P := (Icc 1 ⌊hi⌋₊).filter (fun p : ℕ => p.Prime ∧ lo ≤ (p : ℝ) ∧ (p : ℝ) < hi)
    ∀ a : ℕ → ℤ,
      (∃ n ∈ Icc (1 : ℤ) (N : ℤ), 3 ≤ (P.filter (fun p : ℕ => (p : ℤ) ∣ n - a p)).card) →
      c * N ≤ sievedCard N a lo hi

lemma mem_window {lo hi : ℝ} (hhi : 0 ≤ hi) {p : ℕ} :
    p ∈ (Icc 1 ⌊hi⌋₊).filter (fun p : ℕ => p.Prime ∧ lo ≤ (p : ℝ) ∧ (p : ℝ) < hi) ↔
      p.Prime ∧ lo ≤ (p : ℝ) ∧ (p : ℝ) < hi := by
  rw [Finset.mem_filter, Finset.mem_Icc]
  refine ⟨And.right, fun h => ⟨⟨h.1.pos, ?_⟩, h⟩⟩
  exact (Nat.le_floor_iff hhi).2 h.2.2.le

private lemma class_lower (N p : ℕ) (a : ℤ) (hp : 0 < p) :
    (N : ℝ) / p - 1 ≤ ((Icc (1 : ℤ) (N : ℤ)).filter
      (fun n => (p : ℤ) ∣ n - a)).card := by
  have heq : Icc (1 : ℤ) (N : ℤ) = Ioc (0 : ℤ) (N : ℤ) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [heq]
  have hfilter : ((Ioc (0 : ℤ) (N : ℤ)).filter (fun n => (p : ℤ) ∣ n - a)) =
      (Ioc (0 : ℤ) (N : ℤ)).filter (fun n => n ≡ a [ZMOD (p : ℤ)]) := by
    ext n
    simp only [Finset.mem_filter]
    have h : ((p : ℤ) ∣ n - a) ↔ n ≡ a [ZMOD (p : ℤ)] :=
      ⟨fun hd => (Int.modEq_iff_dvd.mpr hd).symm,
        fun hm => Int.modEq_iff_dvd.mp hm.symm⟩
    rw [h]
  rw [hfilter]
  have hnat := Int.Ioc_filter_modEq_card (a := 0) (b := (N : ℤ)) (r := (p : ℤ))
    (by exact_mod_cast hp) a
  have hreal := congrArg (fun z : ℤ => (z : ℝ)) hnat
  rw [Int.cast_natCast] at hreal
  rw [hreal]
  let b : ℚ := (((N : ℤ) : ℚ) - (a : ℚ)) / ((p : ℤ) : ℚ)
  let d : ℚ := (((0 : ℤ) : ℚ) - (a : ℚ)) / ((p : ℤ) : ℚ)
  change (N : ℝ) / p - 1 ≤ (↑(max (⌊b⌋ - ⌊d⌋) 0) : ℝ)
  have hb := Int.lt_floor_add_one b
  have hd := Int.floor_le d
  have hq : (N : ℚ) / p - 1 ≤ (↑(max (⌊b⌋ - ⌊d⌋) 0) : ℚ) := by
    have hm : ((⌊b⌋ : ℤ) : ℚ) - (⌊d⌋ : ℚ) ≤ (↑(max (⌊b⌋ - ⌊d⌋) 0) : ℚ) := by
      exact_mod_cast le_max_left (⌊b⌋ - ⌊d⌋) (0 : ℤ)
    have he : b - d = (N : ℚ) / p := by dsimp [b, d]; push_cast; ring
    linarith
  have hr : ((↑((N : ℚ) / p - 1)) : ℝ) ≤ (↑((↑(max (⌊b⌋ - ⌊d⌋) 0)) : ℚ) : ℝ) :=
    Rat.cast_le.mpr hq
  push_cast at hr ⊢
  exact hr

private lemma overlap_bound (N : ℕ) (a : ℕ → ℤ) (lo hi : ℝ)
    (P : Finset ℕ) (hp : ∀ p, p ∈ P ↔ p.Prime ∧ lo ≤ (p : ℝ) ∧ (p : ℝ) < hi)
    (hover : ∀ n ∈ Icc (1 : ℤ) (N : ℤ), (P.filter (fun p : ℕ => (p : ℤ) ∣ n - a p)).card ≤ 2) :
    (N : ℝ) * (∑ p ∈ P, (p : ℝ)⁻¹) - P.card ≤ 2 * (sievedCard N a lo hi : ℝ) := by
  classical
  let B := Icc (1 : ℤ) (N : ℤ)
  let Q := sievedSet N a lo hi
  let r := fun n : ℤ => (P.filter (fun p : ℕ => (p : ℤ) ∣ n - a p)).card
  have hcount : (∑ p ∈ P, (B.filter (fun n => (p : ℤ) ∣ n - a p)).card) = ∑ n ∈ B, r n := by
    simp only [Finset.card_filter, r]
    exact Finset.sum_comm
  have hup : (∑ n ∈ B, r n) ≤ 2 * Q.card := by
    have hpt : ∀ n ∈ B, r n ≤ if n ∈ Q then 2 else 0 := by
      intro n hn
      split_ifs with h
      · exact hover n hn
      · have hempty : (P.filter (fun p : ℕ => (p : ℤ) ∣ n - a p)) = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro p hm
          obtain ⟨hpP, hd⟩ := Finset.mem_filter.mp hm
          obtain ⟨hpp, hl, hu⟩ := (hp p).mp hpP
          apply h
          exact Finset.mem_filter.mpr ⟨hn, p, hpp, hl, hu, hd⟩
        simp [r, hempty]
    calc
      _ ≤ ∑ n ∈ B, (if n ∈ Q then 2 else 0) := Finset.sum_le_sum hpt
      _ = 2 * Q.card := by
        rw [← Finset.sum_filter]
        have he : B.filter (fun n => n ∈ Q) = Q := by
          ext n
          simp only [Finset.mem_filter, and_iff_right_iff_imp]
          intro hn
          exact (Finset.mem_filter.mp (show n ∈ sievedSet N a lo hi from hn)).1
        rw [he, Finset.sum_const, smul_eq_mul, mul_comm]
  have hlo : (N : ℝ) * (∑ p ∈ P, (p : ℝ)⁻¹) - P.card ≤
      ∑ p ∈ P, ((B.filter (fun n => (p : ℤ) ∣ n - a p)).card : ℝ) := by
    have he : (∑ _p ∈ P, (1 : ℝ)) = (P.card : ℝ) := by simp
    rw [Finset.mul_sum, ← he, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun p hpP => by
      rw [← div_eq_mul_inv]
      exact class_lower N p (a p) ((hp p).mp hpP).1.pos
  have hupr : ((∑ n ∈ B, r n : ℕ) : ℝ) ≤ 2 * (sievedCard N a lo hi : ℝ) := by
    change ((∑ n ∈ B, r n : ℕ) : ℝ) ≤ 2 * (Q.card : ℝ)
    exact_mod_cast hup
  rw [← Nat.cast_sum, hcount] at hlo
  exact hlo.trans hupr

lemma bounded_overlap : H1 := by
  have hlim : Tendsto (fun N : ℕ => (N : ℝ) ^ (0.48 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.48)).comp tendsto_natCast_atTop_atTop
  have hpos : ∀ᶠ N : ℕ in atTop, 1 ≤ N := eventually_ge_atTop 1
  filter_upwards [hlim.eventually_ge_atTop (2000 : ℝ), hpos] with N hN hNpos
  dsimp only
  intro hm a hmult
  let lo := (N : ℝ) ^ (0.51 : ℝ)
  let hi := (N : ℝ) ^ (0.52 : ℝ)
  let P := (Icc 1 ⌊hi⌋₊).filter (fun p : ℕ => p.Prime ∧ lo ≤ (p : ℝ) ∧ (p : ℝ) < hi)
  have hhi : 0 ≤ hi := by dsimp [hi]; positivity
  have hcard : (P.card : ℝ) ≤ hi := by
    refine le_trans ?_ (Nat.floor_le hhi)
    exact_mod_cast (show P.card ≤ ⌊hi⌋₊ by
      simpa [P, Nat.card_Icc] using
        (Finset.card_filter_le (s := Icc 1 ⌊hi⌋₊)
          (fun p : ℕ => p.Prime ∧ lo ≤ (p : ℝ) ∧ (p : ℝ) < hi)))
  have hround : 2000 * hi ≤ (N : ℝ) := by
    calc
      _ ≤ (N : ℝ) ^ (0.48 : ℝ) * hi := mul_le_mul_of_nonneg_right hN hhi
      _ = (N : ℝ) := by
        dsimp [hi]
        rw [← Real.rpow_add (by exact_mod_cast (show 0 < N by omega)),
          show (0.48 : ℝ) + 0.52 = 1 by norm_num, Real.rpow_one]
  have hcnt := overlap_bound N a lo hi P (fun _ => mem_window hhi) hmult
  have hmass : (N : ℝ) * (1 / 1000) ≤ (N : ℝ) * ∑ p ∈ P, (p : ℝ)⁻¹ :=
    mul_le_mul_of_nonneg_left hm (by positivity)
  change (1 / 10000 : ℝ) * N ≤ (sievedCard N a lo hi : ℝ)
  linarith

private lemma eventually_theta_lower : ∀ᶠ x : ℝ in atTop, x / 3 ≤ Chebyshev.theta x := by
  have hh := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1/2)).bound
    (show (0 : ℝ) < 1/40 by norm_num)
  filter_upwards [hh, eventually_ge_atTop (120 : ℝ)] with x hx hxlarge
  have hx1 : 1 ≤ x := by linarith
  have hxs : 0 ≤ Real.sqrt x := Real.sqrt_nonneg _
  have hxsq := Real.sq_sqrt (show 0 ≤ x by linarith)
  have hlog : Real.log x ≤ (1 / 40) * Real.sqrt x := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, ← Real.sqrt_eq_rpow,
      abs_of_nonneg (Real.log_nonneg hx1), abs_of_nonneg hxs] at hx
    exact hx
  have hsqle : Real.sqrt x ≤ x := by nlinarith [sq_nonneg (Real.sqrt x - 1)]
  have he1 := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 2 * Real.sqrt x by positivity)
  have he2 : Real.log (x + 2) ≤ 1 + Real.log x := by
    calc
      _ ≤ Real.log (2 * x) := Real.log_le_log (by linarith) (by linarith)
      _ ≤ _ := by
        rw [Real.log_mul (by norm_num) (by linarith)]
        linarith [Real.log_two_lt_d9]
  have hbase := mul_le_mul_of_nonneg_left (show (1/2 : ℝ) ≤ Real.log 2 by
    linarith [Real.log_two_gt_d9]) (show 0 ≤ x - 1 by linarith)
  linarith [Chebyshev.theta_ge' hx1]

private lemma slice_mass {x U : ℝ} (hx : 0 < x) (hU : 1 < U) (hxu : 16 * x ≤ U)
    (hl : 16 * x / 3 ≤ Chebyshev.theta (16 * x)) :
    (1 / 5 : ℝ) / Real.log U ≤
      ∑ p ∈ Nat.primesLE ⌊16*x⌋₊ \ Nat.primesLE ⌊x⌋₊, (p : ℝ)⁻¹ := by
  let A := Nat.primesLE ⌊x⌋₊
  let B := Nat.primesLE ⌊16*x⌋₊
  have hAB : A ⊆ B := Nat.primesLE_mono (Nat.floor_mono (by linarith))
  have hlog4 : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    push_cast
    linarith [Real.log_two_lt_d9]
  have hu : Chebyshev.theta x ≤ 2 * x :=
    (Chebyshev.theta_le_log4_mul_x hx.le).trans (mul_le_mul_of_nonneg_right hlog4 hx.le)
  have hs : (∑ p ∈ B \ A, Real.log p) + Chebyshev.theta x = Chebyshev.theta (16 * x) := by
    rw [Chebyshev.theta_eq_sum_primesLE, Chebyshev.theta_eq_sum_primesLE]
    exact Finset.sum_sdiff hAB
  have hlog := Real.log_pos hU
  have hsum : (∑ p ∈ B \ A, Real.log p) ≤
      (16 * x * Real.log U) * (∑ p ∈ B \ A, (p : ℝ)⁻¹) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    obtain ⟨hpB, _⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hp_le, hpp⟩ := Nat.mem_primesLE.mp hpB
    have hp0 : 0 < (p : ℝ) := by exact_mod_cast hpp.pos
    have hpx : (p : ℝ) ≤ 16 * x := (Nat.le_floor_iff (by positivity)).mp hp_le
    have hpl := Real.log_le_log hp0 (hpx.trans hxu)
    rw [← div_eq_mul_inv, le_div_iff₀ hp0]
    calc
      Real.log p * p ≤ Real.log U * p := mul_le_mul_of_nonneg_right hpl hp0.le
      _ ≤ Real.log U * (16 * x) := mul_le_mul_of_nonneg_left hpx hlog.le
      _ = 16 * x * Real.log U := mul_comm _ _
  have hscaled : (1 / 5 : ℝ) * (16 * x) ≤
      (16 * x) * (Real.log U * ∑ p ∈ B \ A, (p : ℝ)⁻¹) := by
    rw [← mul_assoc]
    linarith
  have hd := (mul_le_mul_iff_right₀ (show 0 < 16 * x by positivity)).mp
    (show 16 * x * (1 / 5) ≤ 16 * x * (Real.log U * ∑ p ∈ B \ A, (p : ℝ)⁻¹) by
      simpa only [mul_comm (16 * x) (1 / 5)] using hscaled)
  exact (div_le_iff₀ hlog).2 (by simpa only [mul_comm (Real.log U)] using hd)

private lemma prime_mass :
    ∀ᶠ N : ℕ in atTop,
      let lo := (N : ℝ) ^ (0.51 : ℝ)
      let hi := (N : ℝ) ^ (0.52 : ℝ)
      (1 / 1000 : ℝ) ≤ ∑ p ∈ (Icc 1 ⌊hi⌋₊).filter
        (fun p : ℕ => p.Prime ∧ lo ≤ (p : ℝ) ∧ (p : ℝ) < hi), (p : ℝ)⁻¹ := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp eventually_theta_lower
  have hlo : Tendsto (fun N : ℕ => (N : ℝ) ^ (0.51 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.51)).comp tendsto_natCast_atTop_atTop
  have hloglim := Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hlo.eventually_ge_atTop T, hloglim.eventually_ge_atTop (4000 : ℝ),
    (eventually_ge_atTop (2 : ℕ))] with N hloT hlogN hN
  change (4000 : ℝ) ≤ Real.log N at hlogN
  dsimp only
  let x := (N : ℝ) ^ (0.51 : ℝ)
  let U := (N : ℝ) ^ (0.52 : ℝ)
  let P := (Icc 1 ⌊U⌋₊).filter (fun p : ℕ => p.Prime ∧ x ≤ (p : ℝ) ∧ (p : ℝ) < U)
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hx : 0 < x := by dsimp [x]; positivity
  have hU : 1 < U := Real.one_lt_rpow hN1 (by norm_num)
  have hlogU : Real.log U = 0.52 * Real.log N := Real.log_rpow (by positivity) _
  have hlogx : Real.log x = 0.51 * Real.log N := Real.log_rpow (by positivity) _
  let m : ℕ := ⌊Real.log N / 320⌋₊
  have hmup : (m : ℝ) ≤ Real.log N / 320 := Nat.floor_le (by linarith)
  have hmdown : Real.log N / 350 ≤ (m : ℝ) := by
    have hh := Nat.lt_floor_add_one (Real.log N / 320)
    change _ < (m : ℝ) + 1 at hh
    linarith
  have hlog16 : Real.log 16 ≤ 3 := by
    rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]
    push_cast
    linarith [Real.log_two_lt_d9]
  let t := fun j : ℕ => x * (16 : ℝ) ^ j
  have ht0 : t 0 = x := by simp [t]
  have hts (j : ℕ) : t (j+1) = 16 * t j := by simp [t, pow_succ]; ring
  have htpos (j : ℕ) : 0 < t j := by dsimp [t]; positivity
  have htmono : Monotone t := monotone_nat_of_le_succ fun j => by
    rw [hts]; linarith [htpos j]
  have htlt : t m < U := by
    apply (Real.log_lt_log_iff (htpos m) (by linarith)).mp
    rw [show t m = x * (16 : ℝ)^m from rfl, Real.log_mul hx.ne' (by positivity),
      Real.log_pow, hlogU, hlogx]
    have hmul := mul_le_mul_of_nonneg_left hlog16 (show 0 ≤ (m : ℝ) by positivity)
    linarith
  let A := fun j : ℕ => Nat.primesLE ⌊t j⌋₊
  let S := fun j : ℕ => ∑ p ∈ A j, (p : ℝ)⁻¹
  have hAm (i j : ℕ) (hij : i ≤ j) : A i ⊆ A j :=
    Nat.primesLE_mono (Nat.floor_mono (htmono hij))
  have hstep : ∀ j < m, (1/5 : ℝ) / Real.log U ≤ S (j+1) - S j := by
    intro j hj
    have hle : t (j+1) ≤ U := (htmono (by omega)).trans htlt.le
    have hlow : t (j+1) / 3 ≤ Chebyshev.theta (t (j+1)) :=
      hT _ ((show T ≤ x from hloT).trans (ht0 ▸ htmono (Nat.zero_le (j+1))))
    rw [hts] at hle hlow
    have hslice := slice_mass (htpos j) hU hle hlow
    have heq : (∑ p ∈ A (j+1) \ A j, (p : ℝ)⁻¹) + S j = S (j+1) :=
      Finset.sum_sdiff (hAm j (j+1) (by omega))
    rw [← hts] at hslice
    change (1/5 : ℝ) / Real.log U ≤ ∑ p ∈ A (j+1) \ A j, (p : ℝ)⁻¹ at hslice
    linarith
  have htel : ∀ j ≤ m, (j : ℝ) * ((1/5 : ℝ) / Real.log U) ≤ S j - S 0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := hstep j (by omega)
      push_cast
      linarith
  have hsub : A m \ A 0 ⊆ P := by
    intro p hp
    obtain ⟨hpM, hpZ⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hp_le, hpp⟩ := Nat.mem_primesLE.mp hpM
    have hpl : x ≤ (p : ℝ) := by
      by_contra! h
      apply hpZ
      exact Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff (htpos 0).le).2
        (by rw [ht0]; exact h.le), hpp⟩
    exact (mem_window (show 0 ≤ U by linarith)).2
      ⟨hpp, hpl, ((Nat.le_floor_iff (htpos m).le).mp hp_le).trans_lt htlt⟩
  have hcomp : (∑ p ∈ A m \ A 0, (p : ℝ)⁻¹) ≤ ∑ p ∈ P, (p : ℝ)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have heq : (∑ p ∈ A m \ A 0, (p : ℝ)⁻¹) + S 0 = S m :=
    Finset.sum_sdiff (hAm 0 m (Nat.zero_le _))
  have hbig : (1 / 1000 : ℝ) ≤ (m : ℝ) * ((1 / 5 : ℝ) / Real.log U) := by
    rw [← mul_div_assoc, le_div_iff₀ (Real.log_pos hU), hlogU]
    linarith
  change (1 / 1000 : ℝ) ≤ ∑ p ∈ P, (p : ℝ)⁻¹
  linarith [htel m le_rfl]

theorem main : H1 → H2 → type_of% @Green43.green_43.variants.range_N051_N052_linear := by
  intro h1 h2
  obtain ⟨c, hc, h2⟩ := h2
  refine ⟨min (1 / 10000 : ℝ) c, lt_min (by norm_num) hc, ?_⟩
  filter_upwards [h1, h2, prime_mass] with N hb ht hm
  intro a
  by_cases h : ∀ n ∈ Icc (1 : ℤ) (N : ℤ),
    (((Icc 1 ⌊(N : ℝ) ^ (0.52 : ℝ)⌋₊).filter (fun p : ℕ =>
      p.Prime ∧ (N : ℝ) ^ (0.51 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < (N : ℝ) ^ (0.52 : ℝ))).filter
        (fun p : ℕ => (p : ℤ) ∣ n - a p)).card ≤ 2
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans (hb hm a h)
  · push Not at h
    obtain ⟨n, hn, h⟩ := h
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans
      (ht a ⟨n, hn, h⟩)

end OMA.R_Green43_green_43_variants_range_N051_N052_linear_R2
