import OMAReductions.R_mse_470527_R1
import Mathlib

/-!
# mse-470527, step R1.H2: the dyadic spacing lemma

Write `t(q) = q α - round(q α)`. For `q` in the dyadic block `[2^j, 2^(j+1))` the hypothesis
gives `|t(q)| ≥ δ_j := c (2^(1-ν))^(j+1)`, and for `q1 < q2` in the same block
`|t(q2) - t(q1)| ≥ ‖(q2 - q1) α‖ ≥ δ_j`. So `q ↦ (j, ⌊t(q)/δ_j⌋)` is injective.
With `k = ⌊t(q)/δ_j⌋ ≠ 0` we have `δ_j |k| ≤ 2 |t(q)| ≤ 1`. Put `p = (ν+1)/(2(ν-1)) > 1`.
Then `(δ_j |k|)^p ≤ δ_j |k|`, so
`1/(q^2 |t(q)|) ≤ 2 / (4^j δ_j^p) * |k|^(-p)`.
The majorant is a product of a geometric series of ratio `1/(4 · 2^((1-ν)p)) < 1`
(because `(ν-1)p = (ν+1)/2 < 2`) and the summable series `∑ |k|^(-p)`.

The helper lemmas and the injectivity argument are adapted from the proof of
`FlintCooksonHills.flint_hills_series_converges.R1.H2` on main (credit @ivillar).
-/

namespace OMA.MSE470527

lemma sep (α c ν : ℝ)
    (h : ∀ q : ℕ, 0 < q → c * (q : ℝ) ^ (1 - ν) ≤ |(q : ℝ) * α - (round ((q : ℝ) * α) : ℝ)|)
    (q1 q2 : ℕ) (hlt : q1 < q2) :
    c * ((q2 - q1 : ℕ) : ℝ) ^ (1 - ν) ≤
      |((q2 : ℝ) * α - (round ((q2 : ℝ) * α) : ℝ)) - ((q1 : ℝ) * α - (round ((q1 : ℝ) * α) : ℝ))| := by
  refine (h (q2 - q1) (by omega)).trans ?_
  rw [Nat.cast_sub hlt.le]
  refine (round_le (((q2 : ℝ) - q1) * α) (round ((q2 : ℝ) * α) - round ((q1 : ℝ) * α))).trans ?_
  apply le_of_eq
  congr 1
  push_cast
  ring

lemma blk (c ν : ℝ) (hc : 0 < c) (hν : 1 < ν) (j m : ℕ) (hm : 0 < m) (hmj : m ≤ 2 ^ (j + 1)) :
    c * ((2 : ℝ) ^ (1 - ν)) ^ (j + 1) ≤ c * (m : ℝ) ^ (1 - ν) := by
  apply mul_le_mul_of_nonneg_left _ hc.le
  rw [Real.rpow_pow_comm (by norm_num)]
  apply Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hm) (by exact_mod_cast hmj) (by linarith)

lemma floor_close (a b δ : ℝ) (hδ : 0 < δ) (h : ⌊a / δ⌋ = ⌊b / δ⌋) : |b - a| < δ := by
  have h1 := Int.floor_le (a / δ)
  have h2 := Int.lt_floor_add_one (a / δ)
  have h3 := Int.floor_le (b / δ)
  have h4 := Int.lt_floor_add_one (b / δ)
  rw [h] at h1 h2
  have h5 : |b / δ - a / δ| < 1 := by rw [abs_lt]; constructor <;> linarith
  rwa [← sub_div, abs_div, abs_of_pos hδ, div_lt_one hδ] at h5

lemma floor_bound (t δ : ℝ) (hδ : 0 < δ) (ht : δ ≤ |t|) :
    (⌊t / δ⌋ : ℝ) ≠ 0 ∧ δ * |(⌊t / δ⌋ : ℝ)| ≤ 2 * |t| := by
  have h1 := Int.floor_le (t / δ)
  have h2 := Int.lt_floor_add_one (t / δ)
  have hq : 1 ≤ |t| / δ := by rwa [le_div_iff₀ hδ, one_mul]
  have habs : |t / δ| = |t| / δ := by rw [abs_div, abs_of_pos hδ]
  have hle : t / δ ≤ |t| / δ := habs ▸ le_abs_self _
  have hge : -(|t| / δ) ≤ t / δ := habs ▸ neg_abs_le _
  constructor
  · intro h0
    rw [h0] at h1 h2
    have : |t / δ| < 1 := by rw [abs_lt]; constructor <;> linarith
    linarith
  · have hk : |(⌊t / δ⌋ : ℝ)| ≤ 2 * (|t| / δ) := by
      rw [abs_le]; constructor <;> linarith
    calc δ * |(⌊t / δ⌋ : ℝ)| ≤ δ * (2 * (|t| / δ)) := mul_le_mul_of_nonneg_left hk hδ.le
      _ = 2 * |t| := by field_simp

end OMA.MSE470527

open OMA.MSE470527 in
theorem OMA.solution : OMA.R_mse_470527_R1.H2 := by
  intro α c ν hc hν1 hν2 h
  set p : ℝ := (ν + 1) / (2 * (ν - 1)) with hp
  have hp1 : 1 < p := by
    rw [hp, lt_div_iff₀ (by linarith)]
    linarith
  have hpν : (ν - 1) * p = (ν + 1) / 2 := by
    rw [hp]
    field_simp
    exact div_self (ne_of_gt (by linarith))
  set r : ℝ := (2 : ℝ) ^ (1 - ν) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  set δ : ℕ → ℝ := fun j => c * r ^ (j + 1) with hδdef
  have hδ : ∀ j, 0 < δ j := fun j => mul_pos hc (pow_pos hr0 _)
  set T : ℕ → ℝ := fun q => (q : ℝ) * α - (round ((q : ℝ) * α) : ℝ) with hT
  set J : ℕ → ℕ := fun n => Nat.log 2 (n + 1) with hJ
  set key : ℕ → ℕ × ℤ := fun n => (J n, ⌊T (n + 1) / δ (J n)⌋) with hkey
  set a : ℕ → ℝ := fun j => 2 / ((2 : ℝ) ^ (2 * j) * (δ j) ^ p) with ha
  set b : ℤ → ℝ := fun k => |(k : ℝ)| ^ (-p) with hb
  have hJ1 : ∀ n, 2 ^ (J n) ≤ n + 1 := fun n => Nat.pow_log_le_self 2 (by omega)
  have hJ2 : ∀ n, n + 1 < 2 ^ (J n + 1) := fun n => Nat.lt_pow_succ_log_self (by norm_num) _
  have hlow : ∀ j m : ℕ, 0 < m → m ≤ 2 ^ (j + 1) → δ j ≤ c * (m : ℝ) ^ (1 - ν) :=
    fun j m hm hmj => blk c ν hc hν1 j m hm hmj
  have hTlow : ∀ n, δ (J n) ≤ |T (n + 1)| := fun n =>
    (hlow _ _ (by omega) (hJ2 n).le).trans (h (n + 1) (by omega))
  -- the key map is injective
  have hinj : Function.Injective key := by
    have one : ∀ n1 n2 : ℕ, n1 < n2 → key n1 = key n2 → False := by
      intro n1 n2 hlt hk
      simp only [hkey, Prod.mk.injEq] at hk
      obtain ⟨hj, hfl⟩ := hk
      rw [hj] at hfl
      have hc1 := floor_close _ _ _ (hδ (J n2)) hfl
      have hs := sep α c ν h (n1 + 1) (n2 + 1) (by omega)
      have hd : δ (J n2) ≤ c * (((n2 + 1) - (n1 + 1) : ℕ) : ℝ) ^ (1 - ν) :=
        hlow _ _ (by omega) (by have := hJ2 n2; omega)
      have : δ (J n2) ≤ |T (n2 + 1) - T (n1 + 1)| := hd.trans hs
      linarith
    intro n1 n2 hk
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact one n1 n2 hlt hk
    · exact one n2 n1 hlt hk.symm
  -- termwise bound
  have hbound : ∀ n : ℕ, 1 / (((n + 1 : ℕ) : ℝ) ^ 2 *
      |((n + 1 : ℕ) : ℝ) * α - (round (((n + 1 : ℕ) : ℝ) * α) : ℝ)|)
      ≤ (fun p : ℕ × ℤ => a p.1 * b p.2) (key n) := by
    intro n
    obtain ⟨hk0, hk⟩ := floor_bound (T (n + 1)) (δ (J n)) (hδ _) (hTlow n)
    have ht1 : |T (n + 1)| ≤ 1 / 2 := abs_sub_round _
    simp only [hkey, ha, hb]
    set k : ℝ := (⌊T (n + 1) / δ (J n)⌋ : ℝ) with hkdef
    set t : ℝ := T (n + 1) with htdef
    set d : ℝ := δ (J n) with hd
    have hd0 : 0 < d := hδ _
    have hK0 : 0 < |k| := abs_pos.mpr hk0
    have hdK1 : d * |k| ≤ 1 := by linarith
    have hpow : (d * |k|) ^ p ≤ d * |k| := by
      calc (d * |k|) ^ p = (d * |k|) ^ ((1 : ℝ) + (p - 1)) := by ring_nf
        _ = (d * |k|) ^ (1 : ℝ) * (d * |k|) ^ (p - 1) := Real.rpow_add (by positivity) _ _
        _ ≤ (d * |k|) * 1 := by
            rw [Real.rpow_one]
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_one (by positivity) hdK1 (by linarith)) (by positivity)
        _ = d * |k| := mul_one _
    rw [Real.mul_rpow hd0.le (abs_nonneg k)] at hpow
    have hq2 : (2 : ℝ) ^ (2 * J n) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
      rw [pow_mul']
      have : ((2 : ℝ) ^ (J n)) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hJ1 n
      exact pow_le_pow_left₀ (by positivity) this 2
    change 1 / (((n + 1 : ℕ) : ℝ) ^ 2 * |t|) ≤ 2 / ((2 : ℝ) ^ (2 * J n) * d ^ p) * |k| ^ (-p)
    have hdp : 0 < d ^ p := Real.rpow_pos_of_pos hd0 _
    have hkp : 0 < |k| ^ p := Real.rpow_pos_of_pos hK0 _
    have ht0 : 0 < |t| := lt_of_lt_of_le hd0 (hTlow n)
    rw [Real.rpow_neg (abs_nonneg k), ← div_eq_mul_inv, div_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    calc 1 * ((2 : ℝ) ^ (2 * J n) * d ^ p * |k| ^ p)
        = (2 : ℝ) ^ (2 * J n) * (d ^ p * |k| ^ p) := by ring
      _ ≤ ((n + 1 : ℕ) : ℝ) ^ 2 * (2 * |t|) :=
          mul_le_mul hq2 (hpow.trans hk) (by positivity) (by positivity)
      _ = 2 * (((n + 1 : ℕ) : ℝ) ^ 2 * |t|) := by ring
  -- summability of the majorant
  have hR : 1 < 4 * r ^ p := by
    have e : 4 * r ^ p = (2 : ℝ) ^ ((2 : ℝ) + (1 - ν) * p) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_mul (by norm_num), hr]
      norm_num
    rw [e]
    have : (1 - ν) * p = -((ν - 1) * p) := by ring
    exact Real.one_lt_rpow (by norm_num) (by rw [this, hpν]; linarith)
  have hrp : 0 < r ^ p := Real.rpow_pos_of_pos hr0 _
  have hcp : 0 < c ^ p := Real.rpow_pos_of_pos hc _
  have hasum : Summable a := by
    have e : a = fun j => (2 / (c ^ p * r ^ p)) * ((4 * r ^ p)⁻¹) ^ j := by
      funext j
      simp only [ha, hδdef]
      rw [Real.mul_rpow hc.le (by positivity), ← Real.rpow_pow_comm hr0.le p (j + 1),
        pow_mul, inv_pow, mul_pow, pow_succ]
      set R := r ^ p
      set C := c ^ p
      have hRj : 0 < R ^ j := pow_pos hrp j
      field_simp
      ring
    rw [e]
    exact (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hR)).mul_left _
  have hbsum : Summable b := by
    simpa [hb] using Real.summable_abs_int_rpow hp1
  have hgsum : Summable (fun p : ℕ × ℤ => a p.1 * b p.2) :=
    hasum.mul_of_nonneg hbsum (fun j => by simp only [ha]; have := hδ j; positivity)
      (fun k => by simp only [hb]; positivity)
  have hF : Summable (fun n : ℕ => 1 / (((n + 1 : ℕ) : ℝ) ^ 2 *
      |((n + 1 : ℕ) : ℝ) * α - (round (((n + 1 : ℕ) : ℝ) * α) : ℝ)|)) :=
    Summable.of_nonneg_of_le (fun n => by positivity) hbound (hgsum.comp_injective hinj)
  exact (summable_nat_add_iff 1).mp hF
