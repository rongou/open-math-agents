import OMAStatements.S_oeis_a338751
import Mathlib
open OMA.S_oeis_a338751
open Filter Asymptotics
open scoped Topology

private noncomputable abbrev primeAt (n : ℕ) : ℕ := Nat.nth Nat.Prime n

private lemma primeAt_strict : StrictMono primeAt := by
  exact Nat.nth_strictMono Nat.infinite_setOfPred_prime

private lemma primeAt_tendsto : Tendsto (fun n => (primeAt n : ℝ)) atTop atTop := by
  exact tendsto_natCast_atTop_atTop.comp primeAt_strict.tendsto_atTop

private lemma log_small : (fun x : ℝ => Real.log x ^ 2) =o[atTop] (fun x => x ^ (1 / 2 : ℝ)) := by
  have h := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).pow
    (show 0 < (2 : ℕ) by decide)
  apply h.congr' (Eventually.of_forall fun _ => rfl)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  congr 1
  norm_num

private lemma eventual_gap (hc : CramerConjecture) :
    ∀ᶠ n in atTop, (primeAt (n + 1) : ℝ) - primeAt n ≤ Real.sqrt (primeAt n) / 4 := by
  have h := hc.trans_isLittleO (log_small.comp_tendsto primeAt_tendsto)
  filter_upwards [h.bound (show (0 : ℝ) < 1 / 4 by norm_num)] with n hn
  change ‖(primeAt (n + 1) : ℝ) - primeAt n‖ ≤ 1 / 4 * ‖(primeAt n : ℝ) ^ (1 / 2 : ℝ)‖ at hn
  rw [← Real.sqrt_eq_rpow, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs] at hn
  linarith [le_abs_self ((primeAt (n + 1) : ℝ) - primeAt n)]

private lemma residues (p q r s : ℤ) :
    p * s ≡ -((q - p) * ((r - q) + (s - r))) [ZMOD q] ∧
    p * s ≡ -(((q - p) + (r - q)) * (s - r)) [ZMOD r] := by
  constructor
  · rw [Int.modEq_iff_dvd]
    use q - p - s
    ring
  · rw [Int.modEq_iff_dvd]
    use r - p - s
    ring

private lemma neg_emod_of_lt {a m : ℤ} (ha : 0 < a) (hm : a < m) :
    (-a) % m = m - a := by
  calc
    (-a) % m = (m - a) % m := by
      change (-a) ≡ m - a [ZMOD m]
      rw [Int.modEq_iff_dvd]
      use 1
      ring
    _ = m - a := Int.emod_eq_of_lt (by omega) (by omega)

private lemma gap_products {p q r s : ℝ} (hpq : p ≤ q) (hqr : q ≤ r) (hrs : r ≤ s)
    (hr : 1 ≤ r)
    (h₁ : q - p ≤ Real.sqrt p / 4) (h₂ : r - q ≤ Real.sqrt q / 4)
    (h₃ : s - r ≤ Real.sqrt r / 4) :
    (q - p) * ((r - q) + (s - r)) < q ∧
      ((q - p) + (r - q)) * (s - r) < r := by
  let t := Real.sqrt r / 4
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have h₁' : q - p ≤ t := h₁.trans (by
    dsimp [t]
    gcongr
    exact hpq.trans hqr)
  have h₂' : r - q ≤ t := h₂.trans (by
    dsimp [t]
    gcongr)
  have h₃' : s - r ≤ t := h₃
  have hsqrt : Real.sqrt r ≤ r := by
    have h := Real.sqrt_le_sqrt hr
    rw [Real.sqrt_one] at h
    nlinarith [Real.sq_sqrt (show 0 ≤ r by linarith),
      mul_nonneg (Real.sqrt_nonneg r) (sub_nonneg.mpr h)]
  have hqt : r / 8 < q := by
    dsimp [t] at h₂'
    linarith
  have hrt : r / 8 < r := by linarith
  have he : t * (t + t) = r / 8 := by
    dsimp [t]
    nlinarith [Real.sq_sqrt (show 0 ≤ r by linarith)]
  constructor
  · calc
      _ ≤ t * (t + t) :=
        mul_le_mul h₁' (add_le_add h₂' h₃') (by linarith) ht
      _ = r / 8 := he
      _ < q := hqt
  · calc
      _ ≤ (t + t) * t :=
        mul_le_mul (add_le_add h₁' h₂') h₃' (by linarith) (by linarith)
      _ = r / 8 := by rw [mul_comm, he]
      _ < r := hrt

private lemma primeAt_lt {i j : ℕ} (h : i < j) : primeAt i < primeAt j :=
  primeAt_strict h

private lemma finite_failures (hc : CramerConjecture) :
    {p : ℕ | ∃ q r s : ℕ, ConsecutivePrimes p q r s ∧
      ¬ (((q : ℤ) - p) * (((r : ℤ) - q) + ((s : ℤ) - r)) < (q : ℤ) ∧
        (((q : ℤ) - p) + ((r : ℤ) - q)) * ((s : ℤ) - r) < (r : ℤ))}.Finite := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventual_gap hc)
  apply ((Set.finite_Iio N).image primeAt).subset
  rintro p ⟨q, r, s, ⟨n, rfl, rfl, rfl, rfl⟩, hbad⟩
  refine ⟨n, ?_, rfl⟩
  change n < N
  by_contra! h
  have hpq := primeAt_lt (show n < n + 1 by omega)
  have hqr := primeAt_lt (show n + 1 < n + 2 by omega)
  have hrs := primeAt_lt (show n + 2 < n + 3 by omega)
  have hr : 1 ≤ primeAt (n + 2) := by omega
  have hg := gap_products (by exact_mod_cast hpq.le) (by exact_mod_cast hqr.le)
    (by exact_mod_cast hrs.le) (by exact_mod_cast hr) (hN n h)
    (hN (n + 1) (by omega)) (hN (n + 2) (by omega))
  exact hbad ⟨by exact_mod_cast hg.1, by exact_mod_cast hg.2⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a338751.main := by
  refine ⟨?_, finite_failures, ?_⟩
  · intro p q r s _
    dsimp only
    exact ⟨by ring, residues p q r s⟩
  · intro p q r s h
    dsimp only
    intro hq hr
    have ⟨hqMod, hrMod⟩ := residues p q r s
    obtain ⟨n, hp, hq', hr', hs⟩ := h
    have h₁ : (0 : ℤ) < q - p := sub_pos.mpr (by
      exact_mod_cast (show p < q by rw [hp, hq']; exact primeAt_lt (by omega)))
    have h₂ : (0 : ℤ) < r - q := sub_pos.mpr (by
      exact_mod_cast (show q < r by rw [hq', hr']; exact primeAt_lt (by omega)))
    have h₃ : (0 : ℤ) < s - r := sub_pos.mpr (by
      exact_mod_cast (show r < s by rw [hr', hs]; exact primeAt_lt (by omega)))
    have eqQ : (p : ℤ) * s % q =
        q - ((q : ℤ) - p) * (((r : ℤ) - q) + ((s : ℤ) - r)) :=
      Eq.trans hqMod (neg_emod_of_lt (mul_pos h₁ (add_pos h₂ h₃)) hq)
    have eqR : (p : ℤ) * s % r =
        r - (((q : ℤ) - p) + ((r : ℤ) - q)) * ((s : ℤ) - r) :=
      Eq.trans hrMod (neg_emod_of_lt (mul_pos (add_pos h₁ h₂) h₃) hr)
    refine ⟨by rw [eqR, eqQ], by ring, ?_⟩
    intro hg₂ hg₃
    rw [eqR, eqQ]
    calc
      _ = ((r : ℤ) - q) * (((q : ℤ) - p) - ((s : ℤ) - r) + 1) := by ring
      _ = 2 := by rw [hg₂, hg₃]; ring
