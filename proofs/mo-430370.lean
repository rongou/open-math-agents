import OMAStatements.S_mo_430370
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Proof for `mo-430370`: Anisotropic Calderón–Zygmund Decomposition for Arbitrary `p > 0`

Source: https://mathoverflow.net/questions/430370

We prove `OMA.S_mo_430370.main` by constructing an explicit nested anisotropic dyadic tree on
`ℝ^d × ℝ` with spatial side length `2^{-k}` and time height `2^{-⌊p k⌋}` at generation `k : ℤ`.

## Proof Outline
1. **1D and space-time anisotropic dyadic grid**:
   For `p > 0`, `k ↦ ⌊p k⌋` is monotone with step `⌊p(k+1)⌋ - ⌊p k⌋ ∈ {⌊p⌋, ⌊p⌋ + 1}`. Hence
   the cylinders `dyadicCyl d p k m n` with spatial side `2^{-k}` and time height `2^{-⌊p k⌋}`
   form an exact nested tree with uniform parent-to-child volume ratio `≤ 2^{d + ⌊p⌋ + 1}` and
   anisotropic scaling `r_k^p ≤ h_k ≤ 2 r_k^p`. Each is contained in an exact `(R, R^p)` cylinder
   with `R = 2^{1/p} r_k` and volume ratio `≤ 2^{d/p + 1}`.
2. **Anisotropic dyadic maximal inequality and differentiation theorem**:
   Using the exact tree nesting of `dyadicCyl`, the maximal stopping-time family at threshold
   `λ > 0` yields the weak-`(1,1)` bound `volume {M_dyad h > λ} ≤ (1/λ) ‖h‖_{L^1}`. Combining
   this with `Integrable.exists_hasCompactSupport_integral_sub_le` gives anisotropic dyadic
   Lebesgue differentiation: `(1/|Q_k(z)|) ∫_{Q_k(z)} |f| → |f(z)|` as `k → +∞` for a.e. `z`.
3. **Stopping-time Calderón–Zygmund selection**:
   Pick a coarse starting generation `k₀ : ℤ` so that every generation-`k₀` cylinder has average
   of `|f|` at most `α`. Select all minimal-generation (`k ≥ k₀`) bad cylinders where the average
   of `|f|` exceeds `α`. By tree nesting they are pairwise disjoint and countable, and every
   property (1)–(5) follows directly.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace OMA.P_mo_430370

open OMA.S_mo_430370

/-! ### Section 1: Basic measure properties of `AnisoCylinder` and 1D dyadic intervals -/

private lemma _root_.OMA.S_mo_430370.AnisoCylinder.measurableSet {d : ℕ} (Q : AnisoCylinder d) :
    MeasurableSet Q.toSet :=
  (MeasurableSet.univ_pi fun _ => measurableSet_Ico).prod measurableSet_Ico

private lemma _root_.OMA.S_mo_430370.AnisoCylinder.volume_eq {d : ℕ} (Q : AnisoCylinder d) :
    volume Q.toSet = ENNReal.ofReal (Q.rx ^ d * Q.rt) := by
  unfold AnisoCylinder.toSet
  rw [Measure.volume_eq_prod, Measure.prod_prod, volume_pi_pi]
  simp only [Real.volume_Ico, add_sub_cancel_left, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [← ENNReal.ofReal_pow Q.rx_pos.le, ← ENNReal.ofReal_mul (pow_nonneg Q.rx_pos.le d)]

private lemma _root_.OMA.S_mo_430370.AnisoCylinder.volume_real_eq {d : ℕ} (Q : AnisoCylinder d) :
    volume.real Q.toSet = Q.rx ^ d * Q.rt := by
  rw [measureReal_def, Q.volume_eq, ENNReal.toReal_ofReal (by positivity [Q.rx_pos, Q.rt_pos])]

private lemma _root_.OMA.S_mo_430370.AnisoCylinder.volume_real_pos {d : ℕ} (Q : AnisoCylinder d) :
    0 < volume.real Q.toSet := by
  rw [Q.volume_real_eq]
  have h1 : 0 < Q.rx := Q.rx_pos
  have h2 : 0 < Q.rt := Q.rt_pos
  positivity

/-- 1D dyadic half-open interval `[m * 2^{-k}, (m + 1) * 2^{-k})`. -/
def dyadicIco (k m : ℤ) : Set ℝ :=
  Ico ((m : ℝ) * (2 : ℝ) ^ (-k)) (((m : ℝ) + 1) * (2 : ℝ) ^ (-k))

lemma mem_dyadicIco_iff {k m : ℤ} {x : ℝ} :
    x ∈ dyadicIco k m ↔ m = Int.floor (x * (2 : ℝ) ^ k) := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos k
  have hneg : (2 : ℝ) ^ (-k) = ((2 : ℝ) ^ k)⁻¹ := zpow_neg 2 k
  unfold dyadicIco
  rw [mem_Ico, hneg, ← div_eq_mul_inv, ← div_eq_mul_inv, div_le_iff₀ hpow, lt_div_iff₀ hpow]
  constructor
  · intro ⟨h1, h2⟩
    exact (Int.floor_eq_iff.mpr ⟨h1, h2⟩).symm
  · rintro rfl
    exact Int.floor_eq_iff.mp rfl

/-- Exact 1D dyadic nesting: if `k₁ ≤ k₂` and `dyadicIco k₁ m₁ ∩ dyadicIco k₂ m₂` is nonempty,
then `dyadicIco k₂ m₂ ⊆ dyadicIco k₁ m₁`. -/
lemma dyadicIco_subset_of_inter_nonempty {k₁ k₂ m₁ m₂ : ℤ} (hk : k₁ ≤ k₂)
    (hinter : (dyadicIco k₁ m₁ ∩ dyadicIco k₂ m₂).Nonempty) :
    dyadicIco k₂ m₂ ⊆ dyadicIco k₁ m₁ := by
  rcases hinter with ⟨y, hy₁, hy₂⟩
  rw [mem_dyadicIco_iff] at hy₁ hy₂
  let d : ℕ := (k₂ - k₁).toNat
  have hd : (d : ℤ) = k₂ - k₁ := Int.toNat_of_nonneg (sub_nonneg.mpr hk)
  have hpow_mul : (2 : ℝ) ^ k₂ = (2 : ℝ) ^ k₁ * (2 : ℝ) ^ (d : ℤ) := by
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), hd, add_sub_cancel]
  -- Key integer relation: `m₁ * 2^d ≤ m₂ < (m₁ + 1) * 2^d`.
  have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ (d : ℤ) := zpow_pos two_pos _
  have h2k₁_pos : (0 : ℝ) < (2 : ℝ) ^ k₁ := zpow_pos two_pos _
  have h2k₂_pos : (0 : ℝ) < (2 : ℝ) ^ k₂ := zpow_pos two_pos _
  have hlo : (m₁ : ℝ) * (2 : ℝ) ^ (d : ℤ) ≤ (m₂ : ℝ) := by
    have h1 : (m₁ : ℝ) ≤ y * (2 : ℝ) ^ k₁ := by rw [hy₁]; exact Int.floor_le _
    have h2 : y * (2 : ℝ) ^ k₂ < (m₂ : ℝ) + 1 := by rw [hy₂]; exact Int.lt_floor_add_one _
    have h3 : (m₁ : ℝ) * (2 : ℝ) ^ (d : ℤ) < (m₂ : ℝ) + 1 := by
      have : y * (2 : ℝ) ^ k₂ = (y * (2 : ℝ) ^ k₁) * (2 : ℝ) ^ (d : ℤ) := by rw [hpow_mul]; ring
      nlinarith
    have hcast : ((m₁ * (2 : ℤ) ^ d : ℤ) : ℝ) < ((m₂ + 1 : ℤ) : ℝ) := by
      simpa [zpow_natCast] using h3
    have hint : m₁ * (2 : ℤ) ^ d < m₂ + 1 := Int.cast_lt.mp hcast
    have hint_le : m₁ * (2 : ℤ) ^ d ≤ m₂ := Int.lt_add_one_iff.mp hint
    have hcast_le : ((m₁ * (2 : ℤ) ^ d : ℤ) : ℝ) ≤ (m₂ : ℝ) := Int.cast_le.mpr hint_le
    simpa [zpow_natCast] using hcast_le
  have hhi : (m₂ : ℝ) + 1 ≤ ((m₁ : ℝ) + 1) * (2 : ℝ) ^ (d : ℤ) := by
    have h1 : (m₂ : ℝ) ≤ y * (2 : ℝ) ^ k₂ := by rw [hy₂]; exact Int.floor_le _
    have h2 : y * (2 : ℝ) ^ k₁ < (m₁ : ℝ) + 1 := by rw [hy₁]; exact Int.lt_floor_add_one _
    have h3 : (m₂ : ℝ) < ((m₁ : ℝ) + 1) * (2 : ℝ) ^ (d : ℤ) := by
      have : y * (2 : ℝ) ^ k₂ = (y * (2 : ℝ) ^ k₁) * (2 : ℝ) ^ (d : ℤ) := by rw [hpow_mul]; ring
      nlinarith
    have hcast : ((m₂ : ℤ) : ℝ) < (((m₁ + 1) * (2 : ℤ) ^ d : ℤ) : ℝ) := by
      simpa [zpow_natCast] using h3
    have hint : m₂ < (m₁ + 1) * (2 : ℤ) ^ d := Int.cast_lt.mp hcast
    have hint_le : m₂ + 1 ≤ (m₁ + 1) * (2 : ℤ) ^ d := Int.add_one_le_iff.mpr hint
    have hcast_le : ((m₂ + 1 : ℤ) : ℝ) ≤ (((m₁ + 1) * (2 : ℤ) ^ d : ℤ) : ℝ) := Int.cast_le.mpr hint_le
    simpa [zpow_natCast] using hcast_le
  intro x hx
  rw [mem_dyadicIco_iff] at hx ⊢
  have hx1 : (m₂ : ℝ) ≤ x * (2 : ℝ) ^ k₂ := by rw [hx]; exact Int.floor_le _
  have hx2 : x * (2 : ℝ) ^ k₂ < (m₂ : ℝ) + 1 := by rw [hx]; exact Int.lt_floor_add_one _
  have hprod : x * (2 : ℝ) ^ k₂ = (x * (2 : ℝ) ^ k₁) * (2 : ℝ) ^ (d : ℤ) := by rw [hpow_mul]; ring
  have hle' : (m₁ : ℝ) ≤ x * (2 : ℝ) ^ k₁ := by nlinarith
  have hlt' : x * (2 : ℝ) ^ k₁ < (m₁ : ℝ) + 1 := by nlinarith
  exact (Int.floor_eq_iff.mpr ⟨hle', hlt'⟩).symm

/-! ### Section 2: Anisotropic dyadic cylinders on `ℝ^d × ℝ` -/

/-- Index type of anisotropic dyadic cylinders: `(k, m, n)` where `k : ℤ` is the generation,
`m : Fin d → ℤ` is the spatial cell index, and `n : ℤ` is the time cell index. -/
abbrev DyadicIdx (d : ℕ) : Type := ℤ × (Fin d → ℤ) × ℤ

/-- Time generation `⌊p k⌋` corresponding to spatial generation `k`. -/
noncomputable def timeGen (p : ℝ) (k : ℤ) : ℤ :=
  Int.floor (p * (k : ℝ))

lemma timeGen_mono {p : ℝ} (hp : 0 < p) {k₁ k₂ : ℤ} (hk : k₁ ≤ k₂) :
    timeGen p k₁ ≤ timeGen p k₂ := by
  unfold timeGen
  exact Int.floor_mono (mul_le_mul_of_nonneg_left (Int.cast_le.mpr hk) hp.le)

lemma timeGen_succ_sub_le {p : ℝ} (hp : 0 < p) (k : ℤ) :
    timeGen p (k + 1) - timeGen p k ≤ (Nat.floor p + 1 : ℕ) := by
  unfold timeGen
  have h1 : (Int.floor (p * ((k + 1 : ℤ) : ℝ)) : ℝ) ≤ p * ((k : ℝ) + 1) := by
    simpa [Int.cast_add, Int.cast_one] using Int.floor_le (p * ((k + 1 : ℤ) : ℝ))
  have h2 : p * (k : ℝ) - 1 < (Int.floor (p * (k : ℝ)) : ℝ) := Int.sub_one_lt_floor _
  have h3 : p < (Nat.floor p : ℝ) + 1 := Nat.lt_floor_add_one p
  have hlt : ((Int.floor (p * ((k + 1 : ℤ) : ℝ)) - Int.floor (p * (k : ℝ)) : ℤ) : ℝ) <
      (((Nat.floor p + 1 : ℕ) : ℤ) : ℝ) + 1 := by
    push_cast at h1 ⊢
    linarith
  have hint : Int.floor (p * ((k + 1 : ℤ) : ℝ)) - Int.floor (p * (k : ℝ)) <
      ((Nat.floor p + 1 : ℕ) : ℤ) + 1 := by
    exact_mod_cast hlt
  exact Int.lt_add_one_iff.mp hint

/-- The anisotropic dyadic cylinder at index `(k, m, n)` with spatial side `2^{-k}` and
time height `2^{-⌊p k⌋}`. -/
noncomputable def dyadicCyl (d : ℕ) (p : ℝ) (idx : DyadicIdx d) : AnisoCylinder d where
  x0 := fun j => (idx.2.1 j : ℝ) * (2 : ℝ) ^ (-idx.1)
  t0 := (idx.2.2 : ℝ) * (2 : ℝ) ^ (-timeGen p idx.1)
  rx := (2 : ℝ) ^ (-idx.1)
  rt := (2 : ℝ) ^ (-timeGen p idx.1)
  rx_pos := zpow_pos two_pos _
  rt_pos := zpow_pos two_pos _

/-- The unique generation-`k` anisotropic dyadic index containing `z = (x, t)`. -/
noncomputable def dyadicIdxAt (d : ℕ) (p : ℝ) (k : ℤ) (z : SpaceTime d) : DyadicIdx d :=
  (k, fun j => Int.floor (z.1 j * (2 : ℝ) ^ k), Int.floor (z.2 * (2 : ℝ) ^ (timeGen p k)))

lemma mem_dyadicCyl_iff {d : ℕ} {p : ℝ} {idx : DyadicIdx d} {z : SpaceTime d} :
    z ∈ (dyadicCyl d p idx).toSet ↔ idx = dyadicIdxAt d p idx.1 z := by
  unfold AnisoCylinder.toSet dyadicCyl dyadicIdxAt
  simp only [mem_prod, Set.mem_pi, mem_univ, true_implies]
  constructor
  · intro ⟨hx, ht⟩
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · ext j
      have hj := hx j
      rw [show (idx.2.1 j : ℝ) * (2 : ℝ) ^ (-idx.1) + (2 : ℝ) ^ (-idx.1) =
          ((idx.2.1 j : ℝ) + 1) * (2 : ℝ) ^ (-idx.1) by ring] at hj
      exact mem_dyadicIco_iff.mp hj
    · rw [show (idx.2.2 : ℝ) * (2 : ℝ) ^ (-timeGen p idx.1) + (2 : ℝ) ^ (-timeGen p idx.1) =
          ((idx.2.2 : ℝ) + 1) * (2 : ℝ) ^ (-timeGen p idx.1) by ring] at ht
      exact mem_dyadicIco_iff.mp ht
  · intro heq
    have hm : ∀ j, idx.2.1 j = Int.floor (z.1 j * (2 : ℝ) ^ idx.1) := fun j =>
      congr_fun (congr_arg (fun q : DyadicIdx d => q.2.1) heq) j
    have hn : idx.2.2 = Int.floor (z.2 * (2 : ℝ) ^ (timeGen p idx.1)) :=
      congr_arg (fun q : DyadicIdx d => q.2.2) heq
    constructor
    · intro j
      have hj := mem_dyadicIco_iff.mpr (hm j)
      simpa [dyadicIco, add_mul, one_mul] using hj
    · have ht := mem_dyadicIco_iff.mpr hn
      simpa [dyadicIco, add_mul, one_mul] using ht

lemma mem_dyadicCyl_at (d : ℕ) (p : ℝ) (k : ℤ) (z : SpaceTime d) :
    z ∈ (dyadicCyl d p (dyadicIdxAt d p k z)).toSet :=
  mem_dyadicCyl_iff.mpr rfl

/-- Exact tree nesting for anisotropic dyadic cylinders: if `idx₁.1 ≤ idx₂.1` and their sets
intersect, then `(dyadicCyl d p idx₂).toSet ⊆ (dyadicCyl d p idx₁).toSet`. -/
lemma dyadicCyl_subset_of_inter_nonempty {d : ℕ} {p : ℝ} (hp : 0 < p)
    {idx₁ idx₂ : DyadicIdx d} (hk : idx₁.1 ≤ idx₂.1)
    (hinter : ((dyadicCyl d p idx₁).toSet ∩ (dyadicCyl d p idx₂).toSet).Nonempty) :
    (dyadicCyl d p idx₂).toSet ⊆ (dyadicCyl d p idx₁).toSet := by
  rcases hinter with ⟨⟨x, t⟩, h1, h2⟩
  intro ⟨x', t'⟩ h'
  unfold AnisoCylinder.toSet dyadicCyl at h1 h2 h' ⊢
  simp only [mem_prod, Set.mem_pi, mem_univ, true_implies] at h1 h2 h' ⊢
  constructor
  · intro j
    have hj1 : x j ∈ dyadicIco idx₁.1 (idx₁.2.1 j) := by
      simpa [dyadicIco, add_mul, one_mul] using h1.1 j
    have hj2 : x j ∈ dyadicIco idx₂.1 (idx₂.2.1 j) := by
      simpa [dyadicIco, add_mul, one_mul] using h2.1 j
    have hj' : x' j ∈ dyadicIco idx₂.1 (idx₂.2.1 j) := by
      simpa [dyadicIco, add_mul, one_mul] using h'.1 j
    have hsub := dyadicIco_subset_of_inter_nonempty hk ⟨x j, hj1, hj2⟩ hj'
    simpa [dyadicIco, add_mul, one_mul] using hsub
  · have ht1 : t ∈ dyadicIco (timeGen p idx₁.1) idx₁.2.2 := by
      simpa [dyadicIco, add_mul, one_mul] using h1.2
    have ht2 : t ∈ dyadicIco (timeGen p idx₂.1) idx₂.2.2 := by
      simpa [dyadicIco, add_mul, one_mul] using h2.2
    have ht' : t' ∈ dyadicIco (timeGen p idx₂.1) idx₂.2.2 := by
      simpa [dyadicIco, add_mul, one_mul] using h'.2
    have hsub := dyadicIco_subset_of_inter_nonempty (timeGen_mono hp hk) ⟨t, ht1, ht2⟩ ht'
    simpa [dyadicIco, add_mul, one_mul] using hsub

/-- Anisotropic scaling of `dyadicCyl`: `rx ^ p ≤ rt ≤ 2 * rx ^ p`. -/
lemma dyadicCyl_scaling (d : ℕ) {p : ℝ} (idx : DyadicIdx d) :
    (dyadicCyl d p idx).rx ^ p ≤ (dyadicCyl d p idx).rt ∧
    (dyadicCyl d p idx).rt ≤ 2 * (dyadicCyl d p idx).rx ^ p := by
  dsimp only [dyadicCyl]
  have hrx_rpow : ((2 : ℝ) ^ (-idx.1)) ^ p = (2 : ℝ) ^ (-(p * (idx.1 : ℝ))) := by
    rw [← Real.rpow_intCast, ← Real.rpow_mul two_pos.le]
    congr 1; push_cast; ring
  have hrt_rpow : (2 : ℝ) ^ (-timeGen p idx.1) = (2 : ℝ) ^ (-(timeGen p idx.1 : ℝ)) := by
    rw [← Real.rpow_intCast]; push_cast; rfl
  rw [hrx_rpow, hrt_rpow]
  have hfl1 : (timeGen p idx.1 : ℝ) ≤ p * (idx.1 : ℝ) := Int.floor_le _
  have hfl2 : p * (idx.1 : ℝ) - 1 < (timeGen p idx.1 : ℝ) := Int.sub_one_lt_floor _
  constructor
  · exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  · have h2mul : 2 * (2 : ℝ) ^ (-(p * (idx.1 : ℝ))) = (2 : ℝ) ^ (1 - p * (idx.1 : ℝ)) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (2 : ℝ)]
      rw [← Real.rpow_add two_pos]
      ring_nf
    rw [h2mul]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- Every anisotropic dyadic cylinder is contained in an exact `(R, R^p)` cylinder with
volume ratio at most `2^{d/p + 1}`. -/
lemma dyadicCyl_exact_cover (d : ℕ) {p : ℝ} (hp : 0 < p) (idx : DyadicIdx d) :
    ∃ Q_exact : AnisoCylinder d,
      Q_exact.rt = Q_exact.rx ^ p ∧
      (dyadicCyl d p idx).toSet ⊆ Q_exact.toSet ∧
      volume.real Q_exact.toSet ≤ (2 : ℝ) ^ ((d : ℝ) / p + 1) * volume.real (dyadicCyl d p idx).toSet := by
  let Q := dyadicCyl d p idx
  let R : ℝ := (2 : ℝ) ^ (1 / p) * Q.rx
  have hR_pos : 0 < R := mul_pos (Real.rpow_pos_of_pos two_pos _) Q.rx_pos
  have hRp : R ^ p = 2 * Q.rx ^ p := by
    dsimp only [R]
    rw [Real.mul_rpow (Real.rpow_nonneg two_pos.le _) Q.rx_pos.le,
      ← Real.rpow_mul two_pos.le, one_div_mul_cancel hp.ne', Real.rpow_one]
  let Q_exact : AnisoCylinder d :=
    { x0 := Q.x0, t0 := Q.t0, rx := R, rt := R ^ p,
      rx_pos := hR_pos, rt_pos := Real.rpow_pos_of_pos hR_pos p }
  have hQ_scale := dyadicCyl_scaling d (p := p) idx
  have hR_ge : Q.rx ≤ R := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (1 / p) := Real.one_le_rpow (by norm_num) (by positivity)
    have := mul_le_mul_of_nonneg_right h1 Q.rx_pos.le
    simpa [R] using this
  have hRp_ge : Q.rt ≤ R ^ p := by rw [hRp]; exact hQ_scale.2
  refine ⟨Q_exact, rfl, ?_, ?_⟩
  · intro ⟨x, t⟩ ⟨hx, ht⟩
    refine ⟨fun j _ => ⟨(hx j (mem_univ j)).1, lt_of_lt_of_le (hx j (mem_univ j)).2 (by linarith)⟩,
      ⟨ht.1, lt_of_lt_of_le ht.2 (by linarith)⟩⟩
  · rw [Q_exact.volume_real_eq, Q.volume_real_eq]
    dsimp only [Q_exact]
    rw [hRp]
    have hRd : R ^ d = (2 : ℝ) ^ ((d : ℝ) / p) * Q.rx ^ d := by
      dsimp only [R]
      rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul two_pos.le]
      congr 2; ring
    rw [hRd]
    have h2pow : (2 : ℝ) ^ ((d : ℝ) / p + 1) = (2 : ℝ) ^ ((d : ℝ) / p) * 2 := by
      rw [Real.rpow_add two_pos, Real.rpow_one]
    rw [h2pow]
    have hmul := mul_le_mul_of_nonneg_left hQ_scale.1
      (show 0 ≤ (2 : ℝ) ^ ((d : ℝ) / p) * 2 * Q.rx ^ d by have := Q.rx_pos; positivity)
    linarith

/-- Parent-to-child volume ratio bound: for `k' = k + 1`,
`volume.real (dyadicCyl d p (k, ...)) ≤ 2^{d + ⌊p⌋ + 1} * volume.real (dyadicCyl d p (k + 1, ...))`. -/
lemma dyadicCyl_parent_volume_le (d : ℕ) {p : ℝ} (hp : 0 < p) (k : ℤ)
    (m₁ m₂ : Fin d → ℤ) (n₁ n₂ : ℤ) :
    volume.real (dyadicCyl d p (k, m₁, n₁)).toSet ≤
      (2 : ℝ) ^ (d + Nat.floor p + 1) * volume.real (dyadicCyl d p (k + 1, m₂, n₂)).toSet := by
  rw [(dyadicCyl d p (k, m₁, n₁)).volume_real_eq, (dyadicCyl d p (k + 1, m₂, n₂)).volume_real_eq]
  dsimp only [dyadicCyl]
  have hrx : ((2 : ℝ) ^ (-k)) ^ d = (2 : ℝ) ^ d * ((2 : ℝ) ^ (-(k + 1))) ^ d := by
    rw [← mul_pow]
    congr 1
    rw [show -(k + 1) = -k + (-1) by ring, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num; ring
  have hrt : (2 : ℝ) ^ (-timeGen p k) ≤
      (2 : ℝ) ^ (Nat.floor p + 1) * (2 : ℝ) ^ (-timeGen p (k + 1)) := by
    have hstep := timeGen_succ_sub_le hp k
    rw [← zpow_natCast (2 : ℝ), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  rw [hrx]
  have hpow_split : (2 : ℝ) ^ (d + Nat.floor p + 1) = (2 : ℝ) ^ d * (2 : ℝ) ^ (Nat.floor p + 1) := by
    rw [← pow_add, add_assoc]
  rw [hpow_split]
  have hnn : 0 ≤ (2 : ℝ) ^ d * ((2 : ℝ) ^ (-(k + 1))) ^ d := by positivity
  nlinarith

/-! ### Section 3: Anisotropic dyadic stopping-time selection and weak-(1,1) maximal bound -/

/-- Average of `|h|` on a cylinder `Q`. -/
noncomputable def cylAvg {d : ℕ} (h : SpaceTime d → ℝ) (Q : AnisoCylinder d) : ℝ :=
  (∫ w in Q.toSet, |h w|) / volume.real Q.toSet

/-- Stopping-time selection: given `k₀ : ℤ`, `h ∈ L^1`, and `λ > 0`, `isMaxBad d p k₀ h λ idx`
holds iff `idx.1 ≥ k₀`, `cylAvg h (dyadicCyl d p idx) > λ`, and for every strict ancestor
`k' ∈ [k₀, idx.1)`, the average on the ancestor cylinder is `≤ λ`. -/
def isMaxBad (d : ℕ) (p : ℝ) (k₀ : ℤ) (h : SpaceTime d → ℝ) (lam : ℝ) (idx : DyadicIdx d) : Prop :=
  k₀ ≤ idx.1 ∧
  lam < cylAvg h (dyadicCyl d p idx) ∧
  ∀ (k' : ℤ) (z : SpaceTime d), k₀ ≤ k' → k' < idx.1 → z ∈ (dyadicCyl d p idx).toSet →
    cylAvg h (dyadicCyl d p (dyadicIdxAt d p k' z)) ≤ lam

lemma isMaxBad_pairwise_disjoint {d : ℕ} {p : ℝ} (hp : 0 < p) {k₀ : ℤ}
    {h : SpaceTime d → ℝ} {lam : ℝ} :
    Pairwise (fun i j : {idx : DyadicIdx d // isMaxBad d p k₀ h lam idx} =>
      Disjoint (dyadicCyl d p i.1).toSet (dyadicCyl d p j.1).toSet) := by
  intro ⟨idx₁, h₁⟩ ⟨idx₂, h₂⟩ hne
  rw [Set.disjoint_iff_inter_eq_empty]
  by_contra hne_int
  have hinter : ((dyadicCyl d p idx₁).toSet ∩ (dyadicCyl d p idx₂).toSet).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr hne_int
  rcases lt_trichotomy idx₁.1 idx₂.1 with hlt | heq | hgt
  · rcases hinter with ⟨z, hz1, hz2⟩
    have hidx1 : idx₁ = dyadicIdxAt d p idx₁.1 z := mem_dyadicCyl_iff.mp hz1
    have hle := h₂.2.2 idx₁.1 z h₁.1 hlt hz2
    rw [← hidx1] at hle
    linarith [h₁.2.1]
  · rcases hinter with ⟨z, hz1, hz2⟩
    have h1' : idx₁ = dyadicIdxAt d p idx₁.1 z := mem_dyadicCyl_iff.mp hz1
    have h2' : idx₂ = dyadicIdxAt d p idx₂.1 z := mem_dyadicCyl_iff.mp hz2
    rw [← heq] at h2'
    exact hne (Subtype.ext (h1'.trans h2'.symm))
  · rcases hinter with ⟨z, hz1, hz2⟩
    have hidx2 : idx₂ = dyadicIdxAt d p idx₂.1 z := mem_dyadicCyl_iff.mp hz2
    have hle := h₁.2.2 idx₂.1 z h₂.1 hgt hz1
    rw [← hidx2] at hle
    linarith [h₂.2.1]

/-- Clean version of `mem_iUnion_isMaxBad_of_exists` with `hp : 0 < p`. -/
lemma mem_iUnion_isMaxBad {d : ℕ} {p : ℝ} (hp : 0 < p) {k₀ : ℤ} {h : SpaceTime d → ℝ} {lam : ℝ}
    {z : SpaceTime d} (hex : ∃ k : ℤ, k₀ ≤ k ∧ lam < cylAvg h (dyadicCyl d p (dyadicIdxAt d p k z))) :
    z ∈ ⋃ i : {idx : DyadicIdx d // isMaxBad d p k₀ h lam idx}, (dyadicCyl d p i.1).toSet := by
  classical
  have hex_nat : ∃ n : ℕ, lam < cylAvg h (dyadicCyl d p (dyadicIdxAt d p (k₀ + (n : ℤ)) z)) := by
    rcases hex with ⟨k, hk, hlt⟩
    refine ⟨(k - k₀).toNat, ?_⟩
    have : k₀ + ((k - k₀).toNat : ℤ) = k := by omega
    rwa [this]
  let n₀ : ℕ := Nat.find hex_nat
  let k_star : ℤ := k₀ + (n₀ : ℤ)
  let idx_star : DyadicIdx d := dyadicIdxAt d p k_star z
  have hspec : lam < cylAvg h (dyadicCyl d p idx_star) := Nat.find_spec hex_nat
  have hidx_star_1 : idx_star.1 = k₀ + (n₀ : ℤ) := rfl
  have hmax : isMaxBad d p k₀ h lam idx_star := by
    refine ⟨by omega, hspec, ?_⟩
    intro k' z' hk' hlt hz'
    have hmin_not : ¬ lam < cylAvg h (dyadicCyl d p (dyadicIdxAt d p k' z)) := by
      have hn' : (k' - k₀).toNat < n₀ := by omega
      have hmin := Nat.find_min hex_nat hn'
      have : k₀ + ((k' - k₀).toNat : ℤ) = k' := by omega
      rwa [this] at hmin
    have hsub : (dyadicCyl d p idx_star).toSet ⊆ (dyadicCyl d p (dyadicIdxAt d p k' z)).toSet :=
      dyadicCyl_subset_of_inter_nonempty hp hlt.le
        ⟨z, mem_dyadicCyl_at d p k' z, mem_dyadicCyl_at d p k_star z⟩
    have hz'_in : z' ∈ (dyadicCyl d p (dyadicIdxAt d p k' z)).toSet := hsub hz'
    have hsame : dyadicIdxAt d p k' z = dyadicIdxAt d p k' z' := mem_dyadicCyl_iff.mp hz'_in
    rw [← hsame]
    exact not_lt.mp hmin_not
  exact Set.mem_iUnion.mpr ⟨⟨idx_star, hmax⟩, mem_dyadicCyl_at d p k_star z⟩

/-- Weak-`(1,1)` measure bound for the union of maximal bad cylinders. -/
lemma volume_iUnion_isMaxBad_le {d : ℕ} {p : ℝ} (hp : 0 < p) {k₀ : ℤ}
    {h : SpaceTime d → ℝ} (hh : Integrable h volume) {lam : ℝ} (hlam : 0 < lam) :
    volume (⋃ i : {idx : DyadicIdx d // isMaxBad d p k₀ h lam idx}, (dyadicCyl d p i.1).toSet) ≤
      ENNReal.ofReal ((∫ z, |h z|) / lam) := by
  let ι := {idx : DyadicIdx d // isMaxBad d p k₀ h lam idx}
  have hdisj : Pairwise (fun i j : ι => Disjoint (dyadicCyl d p i.1).toSet (dyadicCyl d p j.1).toSet) :=
    isMaxBad_pairwise_disjoint hp
  have hmeas : ∀ i : ι, MeasurableSet (dyadicCyl d p i.1).toSet :=
    fun i => (dyadicCyl d p i.1).measurableSet
  rw [measure_iUnion hdisj hmeas]
  -- Bound each `volume (Q i) ≤ ENNReal.ofReal ((∫_{Q i} |h|) / lam)`.
  have hstep : ∀ i : ι, volume (dyadicCyl d p i.1).toSet ≤
      ENNReal.ofReal ((∫ z in (dyadicCyl d p i.1).toSet, |h z|) / lam) := by
    intro i
    have hvol_pos : 0 < volume.real (dyadicCyl d p i.1).toSet :=
      (dyadicCyl d p i.1).volume_real_pos
    have havg : lam < (∫ z in (dyadicCyl d p i.1).toSet, |h z|) / volume.real (dyadicCyl d p i.1).toSet :=
      i.2.2.1
    have hle : volume.real (dyadicCyl d p i.1).toSet ≤
        (∫ z in (dyadicCyl d p i.1).toSet, |h z|) / lam := by
      have h1 : lam * volume.real (dyadicCyl d p i.1).toSet < ∫ z in (dyadicCyl d p i.1).toSet, |h z| :=
        (lt_div_iff₀ hvol_pos).mp havg
      exact (le_div_iff₀ hlam).mpr (by linarith)
    have hfin : volume (dyadicCyl d p i.1).toSet ≠ ⊤ := by
      rw [(dyadicCyl d p i.1).volume_eq]; exact ENNReal.ofReal_ne_top
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal hle
  -- Sum over `i : ι` using `lintegral` additivity on disjoint sets.
  have hsum_le : ∑' i : ι, ENNReal.ofReal ((∫ z in (dyadicCyl d p i.1).toSet, |h z|) / lam) ≤
      ENNReal.ofReal ((∫ z, |h z|) / lam) := by
    have h1 : ∀ i : ι, ENNReal.ofReal ((∫ z in (dyadicCyl d p i.1).toSet, |h z|) / lam) =
        ENNReal.ofReal (lam⁻¹) * ∫⁻ z in (dyadicCyl d p i.1).toSet, ENNReal.ofReal |h z| := by
      intro i
      rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hlam.le)]
      congr 1
      rw [ofReal_integral_eq_lintegral_ofReal (hh.abs.integrableOn)
        (Filter.Eventually.of_forall fun _ => abs_nonneg _)]
    simp_rw [h1]
    rw [ENNReal.tsum_mul_left, ← lintegral_iUnion hmeas hdisj,
      div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hlam.le),
      ofReal_integral_eq_lintegral_ofReal hh.abs (Filter.Eventually.of_forall fun _ => abs_nonneg _)]
    gcongr
    exact Measure.restrict_le_self
  exact (ENNReal.tsum_le_tsum hstep).trans hsum_le

/-! ### Section 4: Anisotropic dyadic Lebesgue differentiation theorem -/

/-- For a continuous function `φ`, its anisotropic dyadic averages converge to `φ z` at every `z`. -/
lemma tendsto_cylAvg_continuous {d : ℕ} {p : ℝ} (hp : 0 < p) {φ : SpaceTime d → ℝ}
    (hφ : Continuous φ) (z : SpaceTime d) :
    Tendsto (fun k : ℕ => cylAvg φ (dyadicCyl d p (dyadicIdxAt d p (k : ℤ) z)))
      atTop (𝓝 |φ z|) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hcont_abs : ContinuousAt (fun w => |φ w|) z := (continuous_abs.comp hφ).continuousAt
  rw [Metric.continuousAt_iff] at hcont_abs
  rcases hcont_abs (ε / 2) (half_pos hε) with ⟨δ, hδ, hδ_lt⟩
  -- Pick `K : ℕ` large enough that `2^{-K} < δ` and `2^{-⌊p K⌋} < δ`.
  have hx_lim : Tendsto (fun k : ℕ => (2 : ℝ) ^ (-(k : ℤ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => ((1 / 2 : ℝ)) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    convert h1 using 1
    ext k; rw [zpow_neg, zpow_natCast, one_div, inv_pow]
  have ht_lim : Tendsto (fun k : ℕ => (2 : ℝ) ^ (-timeGen p (k : ℤ))) atTop (𝓝 0) := by
    have hle : ∀ k : ℕ, (2 : ℝ) ^ (-timeGen p (k : ℤ)) ≤ 2 * ((2 : ℝ) ^ (-(k : ℤ))) ^ p :=
      fun k => (dyadicCyl_scaling d (dyadicIdxAt d p (k : ℤ) z)).2
    have hrhs : Tendsto (fun k : ℕ => 2 * ((2 : ℝ) ^ (-(k : ℤ))) ^ p) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ => ((2 : ℝ) ^ (-(k : ℤ))) ^ p) atTop (𝓝 ((0 : ℝ) ^ p)) :=
        (Real.continuous_rpow_const hp.le).continuousAt.tendsto.comp hx_lim
      rw [Real.zero_rpow hp.ne'] at h1
      simpa using h1.const_mul 2
    exact squeeze_zero (fun k => (zpow_pos two_pos _).le) hle hrhs
  have hev_x : ∀ᶠ k : ℕ in atTop, (2 : ℝ) ^ (-(k : ℤ)) < δ := hx_lim.eventually (Iio_mem_nhds hδ)
  have hev_t : ∀ᶠ k : ℕ in atTop, (2 : ℝ) ^ (-timeGen p (k : ℤ)) < δ := ht_lim.eventually (Iio_mem_nhds hδ)
  rcases (hev_x.and hev_t).exists_forall_of_atTop with ⟨K, hK⟩
  refine ⟨K, fun k hk => ?_⟩
  have ⟨hkx, hkt⟩ := hK k hk
  let Q := dyadicCyl d p (dyadicIdxAt d p (k : ℤ) z)
  have hz_mem : z ∈ Q.toSet := mem_dyadicCyl_at d p (k : ℤ) z
  have hQrx : Q.rx = (2 : ℝ) ^ (-(k : ℤ)) := rfl
  have hQrt : Q.rt = (2 : ℝ) ^ (-timeGen p (k : ℤ)) := rfl
  have hpt : ∀ w ∈ Q.toSet, |(|φ w| - |φ z|)| ≤ ε / 2 := by
    intro w hw
    have hdist : dist w z < δ := by
      rw [Prod.dist_eq, max_lt_iff]
      constructor
      · rw [dist_pi_lt_iff hδ]
        intro j
        have hwj := hw.1 j (mem_univ j)
        have hzj := hz_mem.1 j (mem_univ j)
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hwj.1, hwj.2, hzj.1, hzj.2, hQrx, hkx]
      · rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hw.2.1, hw.2.2, hz_mem.2.1, hz_mem.2.2, hQrt, hkt]
    have hlt := hδ_lt hdist
    rw [Real.dist_eq] at hlt
    exact hlt.le
  have hvol_pos : 0 < volume.real Q.toSet := Q.volume_real_pos
  have hint_φ : IntegrableOn (fun w => |φ w|) Q.toSet := by
    have hsub : Q.toSet ⊆ (Set.univ.pi fun j => Icc (Q.x0 j) (Q.x0 j + Q.rx)) ×ˢ Icc Q.t0 (Q.t0 + Q.rt) :=
      Set.prod_mono (Set.pi_mono fun _ _ => Ico_subset_Icc_self) Ico_subset_Icc_self
    have hcomp : IsCompact ((Set.univ.pi fun j => Icc (Q.x0 j) (Q.x0 j + Q.rx)) ×ˢ Icc Q.t0 (Q.t0 + Q.rt)) :=
      (isCompact_univ_pi fun _ => isCompact_Icc).prod isCompact_Icc
    exact (continuous_abs.comp hφ).continuousOn.integrableOn_compact hcomp |>.mono_set hsub
  have hint_c : IntegrableOn (fun _ => |φ z|) Q.toSet := by
    refine integrableOn_const ?_
    rw [Q.volume_eq]; exact ENNReal.ofReal_lt_top.ne
  have hsub : cylAvg φ Q - |φ z| = (∫ w in Q.toSet, (|φ w| - |φ z|)) / volume.real Q.toSet := by
    unfold cylAvg
    rw [integral_sub hint_φ hint_c, setIntegral_const, smul_eq_mul, sub_div,
      mul_div_cancel_left₀ _ hvol_pos.ne']
  rw [Real.dist_eq, hsub, abs_div, abs_of_pos hvol_pos]
  have habs_int : |∫ w in Q.toSet, (|φ w| - |φ z|)| ≤ (ε / 2) * volume.real Q.toSet := by
    calc |∫ w in Q.toSet, (|φ w| - |φ z|)|
        ≤ ∫ w in Q.toSet, |(|φ w| - |φ z|)| := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (f := fun w => |φ w| - |φ z|) (μ := volume.restrict Q.toSet)
      _ ≤ ∫ _w in Q.toSet, (ε / 2) := by
          refine setIntegral_mono_on (hint_φ.sub hint_c).abs
            (integrableOn_const (by rw [Q.volume_eq]; exact ENNReal.ofReal_lt_top.ne))
            Q.measurableSet hpt
      _ = (ε / 2) * volume.real Q.toSet := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hdiv_le : |∫ w in Q.toSet, (|φ w| - |φ z|)| / volume.real Q.toSet ≤ ε / 2 :=
    (div_le_iff₀ hvol_pos).mpr habs_int
  linarith

/-- Anisotropic dyadic Lebesgue differentiation consequence: if `z ∉ ⋃_{k ≥ k₀} {cylAvg f Q_k > α}`,
then `|f z| ≤ α` for a.e. such `z`. -/
lemma ae_abs_le_of_not_mem_bad {d : ℕ} {p : ℝ} (hp : 0 < p) {k₀ : ℤ} {α : ℝ}
    {f : SpaceTime d → ℝ} (hf : Integrable f volume) :
    ∀ᵐ z ∂volume,
      (∀ k : ℤ, k₀ ≤ k → cylAvg f (dyadicCyl d p (dyadicIdxAt d p k z)) ≤ α) → |f z| ≤ α := by
  -- Show for every `m : ℕ`, the set `E_m = {z | (∀ k ≥ k₀, avg ≤ α) ∧ |f z| > α + 1 / (m + 1)}` has volume `0`.
  have hzero : ∀ m : ℕ, volume {z : SpaceTime d |
      (∀ k : ℤ, k₀ ≤ k → cylAvg f (dyadicCyl d p (dyadicIdxAt d p k z)) ≤ α) ∧
      α + 1 / ((m : ℝ) + 1) < |f z|} = 0 := by
    intro m
    let ε : ℝ := 1 / ((m : ℝ) + 1)
    have hε : 0 < ε := by positivity
    -- Show `volume E ≤ ENNReal.ofReal δ` for every `δ > 0`.
    suffices hle : ∀ δ : ℝ, 0 < δ → volume {z : SpaceTime d |
        (∀ k : ℤ, k₀ ≤ k → cylAvg f (dyadicCyl d p (dyadicIdxAt d p k z)) ≤ α) ∧
        α + ε < |f z|} ≤ ENNReal.ofReal δ by
      by_contra hne
      have hpos : 0 < volume {z : SpaceTime d |
          (∀ k : ℤ, k₀ ≤ k → cylAvg f (dyadicCyl d p (dyadicIdxAt d p k z)) ≤ α) ∧
          α + ε < |f z|} := pos_iff_ne_zero.mpr hne
      -- Wait: use `δ = min 1 (r.toReal)` if `r < ⊤`!
      have h1 := hle 1 zero_lt_one
      have hfin : volume {z : SpaceTime d |
          (∀ k : ℤ, k₀ ≤ k → cylAvg f (dyadicCyl d p (dyadicIdxAt d p k z)) ≤ α) ∧
          α + ε < |f z|} ≠ ⊤ := ne_of_lt (lt_of_le_of_lt h1 ENNReal.ofReal_lt_top)
      have hpos_r : 0 < volume.real {z : SpaceTime d |
          (∀ k : ℤ, k₀ ≤ k → cylAvg f (dyadicCyl d p (dyadicIdxAt d p k z)) ≤ α) ∧
          α + ε < |f z|} := ENNReal.toReal_pos hne hfin
      have h2 := hle (volume.real _ / 2) (half_pos hpos_r)
      have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h2
      rw [ENNReal.toReal_ofReal (half_pos hpos_r).le, ← measureReal_def] at h3
      linarith
    intro δ hδ
    let η : ℝ := ε * δ / 6
    have hη : 0 < η := by positivity
    rcases hf.exists_hasCompactSupport_integral_sub_le hη with ⟨φ, _, hφ_dist, hφ_cont, hφ_int⟩
    have hsub_int : Integrable (fun w => f w - φ w) volume := hf.sub hφ_int
    -- Cover the bad set by `{|f - φ| > ε/3}` ∪ `⋃_{isMaxBad (f - φ) (ε/3)} Q`.
    let A : Set (SpaceTime d) := {z | ε / 3 < |f z - φ z|}
    let B : Set (SpaceTime d) :=
      ⋃ i : {idx : DyadicIdx d // isMaxBad d p k₀ (fun w => f w - φ w) (ε / 3) idx},
        (dyadicCyl d p i.1).toSet
    have hcov : {z : SpaceTime d |
        (∀ k : ℤ, k₀ ≤ k → cylAvg f (dyadicCyl d p (dyadicIdxAt d p k z)) ≤ α) ∧
        α + ε < |f z|} ⊆ A ∪ B := by
      intro z ⟨havg_le, hfz⟩
      by_cases hA : z ∈ A
      · exact Or.inl hA
      · right
        have hdiff_le : |f z - φ z| ≤ ε / 3 := not_lt.mp hA
        have hφz_gt : α + 2 * ε / 3 < |φ z| := by
          have : |f z| ≤ |φ z| + |f z - φ z| := by
            have := abs_add_le (φ z) (f z - φ z)
            simpa using this
          linarith
        have htend := tendsto_cylAvg_continuous hp hφ_cont z
        have hev1 : ∀ᶠ k : ℕ in atTop, α + ε / 3 < cylAvg φ (dyadicCyl d p (dyadicIdxAt d p (k : ℤ) z)) :=
          htend.eventually (Ioi_mem_nhds (by linarith))
        have hev2 : ∀ᶠ k : ℕ in atTop, k₀ ≤ (k : ℤ) :=
          Filter.eventually_atTop.mpr ⟨k₀.toNat, fun k hk => by omega⟩
        rcases (hev1.and hev2).exists with ⟨k, hφ_avg, hk₀⟩
        refine mem_iUnion_isMaxBad hp ⟨(k : ℤ), hk₀, ?_⟩
        -- Triangle inequality: `cylAvg φ Q ≤ cylAvg f Q + cylAvg (f - φ) Q`.
        let Q := dyadicCyl d p (dyadicIdxAt d p (k : ℤ) z)
        have htri : cylAvg φ Q ≤ cylAvg f Q + cylAvg (fun w => f w - φ w) Q := by
          unfold cylAvg
          rw [← add_div]
          refine div_le_div_of_nonneg_right ?_ Q.volume_real_pos.le
          rw [← integral_add hf.abs.integrableOn hsub_int.abs.integrableOn]
          refine setIntegral_mono_on hφ_int.abs.integrableOn
            (hf.abs.integrableOn.add hsub_int.abs.integrableOn) Q.measurableSet fun w _ => ?_
          have h1 := abs_add_le (f w) (φ w - f w)
          rw [add_sub_cancel, abs_sub_comm] at h1
          exact h1
        have hf_avg := havg_le (k : ℤ) hk₀
        linarith
    have hvolA : volume A ≤ ENNReal.ofReal ((∫ z, |f z - φ z|) / (ε / 3)) := by
      have hmarkov := mul_meas_ge_le_lintegral₀ hsub_int.abs.aestronglyMeasurable.aemeasurable.ennreal_ofReal
        (ENNReal.ofReal (ε / 3))
      have hsubA : A ⊆ {z | ENNReal.ofReal (ε / 3) ≤ ENNReal.ofReal |f z - φ z|} :=
        fun z hz => ENNReal.ofReal_le_ofReal (le_of_lt hz)
      have h1 : ENNReal.ofReal (ε / 3) * volume A ≤ ∫⁻ z, ENNReal.ofReal |f z - φ z| :=
        (by gcongr : ENNReal.ofReal (ε / 3) * volume A ≤ _).trans hmarkov
      rw [← ofReal_integral_eq_lintegral_ofReal hsub_int.abs
        (Filter.Eventually.of_forall fun _ => abs_nonneg _)] at h1
      have hε3 : (0 : ℝ) < ε / 3 := by positivity
      have h1' : volume A * ENNReal.ofReal (ε / 3) ≤ ENNReal.ofReal (∫ z, |f z - φ z|) := by
        rwa [mul_comm]
      have h2 : volume A ≤ ENNReal.ofReal (∫ z, |f z - φ z|) / ENNReal.ofReal (ε / 3) :=
        (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hε3).ne')
          (Or.inl ENNReal.ofReal_ne_top)).mpr h1'
      rw [← ENNReal.ofReal_div_of_pos hε3] at h2
      exact h2
    have hvolB : volume B ≤ ENNReal.ofReal ((∫ z, |f z - φ z|) / (ε / 3)) :=
      volume_iUnion_isMaxBad_le hp hsub_int (by positivity)
    have hnorm_le : ∫ z, |f z - φ z| ≤ η := by
      simpa [Real.norm_eq_abs] using hφ_dist
    calc volume {z : SpaceTime d |
            (∀ k : ℤ, k₀ ≤ k → cylAvg f (dyadicCyl d p (dyadicIdxAt d p k z)) ≤ α) ∧
            α + ε < |f z|}
        ≤ volume (A ∪ B) := measure_mono hcov
      _ ≤ volume A + volume B := measure_union_le A B
      _ ≤ ENNReal.ofReal ((∫ z, |f z - φ z|) / (ε / 3)) +
          ENNReal.ofReal ((∫ z, |f z - φ z|) / (ε / 3)) := add_le_add hvolA hvolB
      _ = ENNReal.ofReal (2 * ((∫ z, |f z - φ z|) / (ε / 3))) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), two_mul]
      _ ≤ ENNReal.ofReal δ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : 2 * ((∫ z, |f z - φ z|) / (ε / 3)) ≤ 2 * (η / (ε / 3)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnorm_le (by positivity)) (by norm_num)
          have h2 : 2 * (η / (ε / 3)) = δ := by dsimp only [η]; field_simp [hε.ne']; ring
          linarith
  have hunion_zero : volume (⋃ m : ℕ, {z : SpaceTime d |
      (∀ k : ℤ, k₀ ≤ k → cylAvg f (dyadicCyl d p (dyadicIdxAt d p k z)) ≤ α) ∧
      α + 1 / ((m : ℝ) + 1) < |f z|}) = 0 :=
    measure_iUnion_null hzero
  rw [ae_iff]
  refine measure_mono_null ?_ hunion_zero
  intro z hz
  simp only [mem_setOf_eq, Classical.not_imp, not_le] at hz
  rcases exists_nat_one_div_lt (sub_pos.mpr hz.2) with ⟨m, hm⟩
  exact Set.mem_iUnion.mpr ⟨m, hz.1, by linarith⟩

/-! ### Section 5: Assemble the full anisotropic Calderón–Zygmund decomposition -/

/-- Clean version of `exists_coarse_gen` taking `hf : Integrable f volume`. -/
lemma exists_coarse_gen_of_integrable (d : ℕ) {p α : ℝ} (hd : 0 < d) (hp : 0 < p) (hα : 0 < α)
    {f : SpaceTime d → ℝ} (hf : Integrable f volume) :
    ∃ k₀ : ℤ, ∀ (m : Fin d → ℤ) (n : ℤ),
      cylAvg f (dyadicCyl d p (k₀, m, n)) ≤ α := by
  let I : ℝ := ∫ z, |f z|
  have hI_nn : 0 ≤ I := integral_nonneg fun _ => abs_nonneg _
  let K : ℕ := Nat.ceil (I / α + 1)
  refine ⟨-(K : ℤ), fun m n => ?_⟩
  unfold cylAvg
  rw [div_le_iff₀ (dyadicCyl d p (-(K : ℤ), m, n)).volume_real_pos]
  have hvol_ge : (2 : ℝ) ^ (d * K) ≤ volume.real (dyadicCyl d p (-(K : ℤ), m, n)).toSet := by
    rw [(dyadicCyl d p (-(K : ℤ), m, n)).volume_real_eq]
    dsimp only [dyadicCyl]
    have hrx : ((2 : ℝ) ^ (-(-(K : ℤ)))) ^ d = (2 : ℝ) ^ (d * K) := by
      simp only [neg_neg, zpow_natCast, ← pow_mul, mul_comm]
    have hrt : (1 : ℝ) ≤ (2 : ℝ) ^ (-timeGen p (-(K : ℤ))) := by
      have htg : timeGen p (-(K : ℤ)) ≤ 0 := by
        unfold timeGen
        exact Int.floor_le_iff.mpr (by
          have : p * (-(K : ℤ) : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp.le (by simp)
          push_cast at this ⊢
          linarith)
      exact one_le_zpow₀ (by norm_num) (by omega)
    rw [hrx]
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (d * K)]
  have h2pow : I / α + 1 ≤ (2 : ℝ) ^ (d * K) := by
    have h1 : I / α + 1 ≤ (K : ℝ) := Nat.le_ceil _
    have h2 : (K : ℝ) ≤ ((d * K : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_left K hd
    have h3 : ((d * K : ℕ) : ℝ) ≤ (2 : ℝ) ^ (d * K) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := d * K)).le
    linarith
  have hint_le : ∫ w in (dyadicCyl d p (-(K : ℤ), m, n)).toSet, |f w| ≤ I :=
    setIntegral_le_integral hf.abs (Filter.Eventually.of_forall fun _ => abs_nonneg _)
  have hI_le : I ≤ α * volume.real (dyadicCyl d p (-(K : ℤ), m, n)).toSet := by
    have h1 : I / α ≤ volume.real (dyadicCyl d p (-(K : ℤ), m, n)).toSet := by linarith
    exact (div_le_iff₀ hα).mp h1 |>.trans (by rw [mul_comm])
  exact hint_le.trans hI_le

/-- Complete proof of `OMA.S_mo_430370.main`. -/
theorem main_proof :
    ∀ (d : ℕ) (p α : ℝ), 0 < d → 0 < p → 0 < α →
      ∀ (f : SpaceTime d → ℝ), Integrable f volume →
        ∃ (ι : Type) (_ : Countable ι) (Q : ι → AnisoCylinder d)
          (g : SpaceTime d → ℝ) (b : ι → SpaceTime d → ℝ),
          Pairwise (fun i j => Disjoint (Q i).toSet (Q j).toSet) ∧
          (∀ i, (Q i).rx ^ p ≤ (Q i).rt ∧ (Q i).rt ≤ 2 * (Q i).rx ^ p) ∧
          (∀ i, ∃ Q_exact : AnisoCylinder d,
            Q_exact.rt = Q_exact.rx ^ p ∧
            (Q i).toSet ⊆ Q_exact.toSet ∧
            volume.real Q_exact.toSet ≤ (2 : ℝ) ^ ((d : ℝ) / p + 1) * volume.real (Q i).toSet) ∧
          (∀ z, f z = g z + ∑' i, b i z) ∧
          Integrable g volume ∧
          (∀ᵐ z ∂volume, |g z| ≤ (2 : ℝ) ^ (d + Nat.floor p + 1) * α) ∧
          (∫ z, |g z| ≤ ∫ z, |f z|) ∧
          (∀ i, Function.support (b i) ⊆ (Q i).toSet) ∧
          (∀ i, Integrable (b i) volume) ∧
          (∀ i, ∫ z, b i z = 0) ∧
          (∀ i, α * volume.real (Q i).toSet < ∫ z in (Q i).toSet, |f z| ∧
            ∫ z in (Q i).toSet, |f z| ≤ (2 : ℝ) ^ (d + Nat.floor p + 1) * α * volume.real (Q i).toSet) ∧
          (∀ i, ∫ z, |b i z| ≤ 2 * ∫ z in (Q i).toSet, |f z|) ∧
          (∑' i, ∫ z, |b i z| ≤ 2 * ∫ z, |f z|) ∧
          (volume (⋃ i, (Q i).toSet) ≤ ENNReal.ofReal ((∫ z, |f z|) / α)) := by
  classical
  intro d p α hd hp hα f hf
  rcases exists_coarse_gen_of_integrable d hd hp hα hf with ⟨k₀, hk₀_avg⟩
  let ι : Type := {idx : DyadicIdx d // isMaxBad d p k₀ f α idx}
  haveI : Countable ι := Subtype.countable
  let Q : ι → AnisoCylinder d := fun i => dyadicCyl d p i.1
  let avg (i : ι) : ℝ := (∫ w in (Q i).toSet, f w) / volume.real (Q i).toSet
  let U : Set (SpaceTime d) := ⋃ i : ι, (Q i).toSet
  let g : SpaceTime d → ℝ := fun z =>
    if h : ∃ i : ι, z ∈ (Q i).toSet then avg h.choose else f z
  let b : ι → SpaceTime d → ℝ := fun i =>
    (Q i).toSet.indicator (fun w => f w - avg i)
  have hdisj : Pairwise (fun i j : ι => Disjoint (Q i).toSet (Q j).toSet) :=
    isMaxBad_pairwise_disjoint hp
  have hmeasQ : ∀ i : ι, MeasurableSet (Q i).toSet := fun i => (Q i).measurableSet
  have hmeasU : MeasurableSet U := MeasurableSet.iUnion hmeasQ
  -- Average bounds on each `Q i`.
  have havg_bounds : ∀ i : ι,
      α * volume.real (Q i).toSet < ∫ z in (Q i).toSet, |f z| ∧
      ∫ z in (Q i).toSet, |f z| ≤ (2 : ℝ) ^ (d + Nat.floor p + 1) * α * volume.real (Q i).toSet := by
    intro i
    have hvol_pos : 0 < volume.real (Q i).toSet := (Q i).volume_real_pos
    constructor
    · exact (lt_div_iff₀ hvol_pos).mp i.2.2.1
    · -- Since `cylAvg f Q > α` while at `k₀` every cylinder has `avg ≤ α`, we must have `k₀ < i.1.1`.
      have hgt : k₀ < i.1.1 := by
        rcases eq_or_lt_of_le i.2.1 with heq | hlt
        · exfalso
          have hle := hk₀_avg i.1.2.1 i.1.2.2
          have hsame : dyadicCyl d p (k₀, i.1.2.1, i.1.2.2) = Q i := by
            dsimp only [Q]; congr 1; exact Prod.ext heq rfl
          rw [hsame] at hle
          linarith [i.2.2.1]
        · exact hlt
      -- Pick a point `z ∈ Q i` and look at its parent at generation `i.1.1 - 1 ≥ k₀`.
      let z : SpaceTime d := ((Q i).x0, (Q i).t0)
      have hz_mem : z ∈ (Q i).toSet := by
        refine ⟨fun j _ => ⟨le_rfl, by linarith [(Q i).rx_pos]⟩, ⟨le_rfl, by linarith [(Q i).rt_pos]⟩⟩
      let par := dyadicIdxAt d p (i.1.1 - 1) z
      have hpar_avg : cylAvg f (dyadicCyl d p par) ≤ α :=
        i.2.2.2 (i.1.1 - 1) z (by omega) (by omega) hz_mem
      have hpar1 : par.1 = i.1.1 - 1 := rfl
      have hsub : (Q i).toSet ⊆ (dyadicCyl d p par).toSet :=
        dyadicCyl_subset_of_inter_nonempty hp (by omega) ⟨z, mem_dyadicCyl_at d p (i.1.1 - 1) z, hz_mem⟩
      have hpar_vol : volume.real (dyadicCyl d p par).toSet ≤
          (2 : ℝ) ^ (d + Nat.floor p + 1) * volume.real (Q i).toSet := by
        have h := dyadicCyl_parent_volume_le d hp (i.1.1 - 1) par.2.1 i.1.2.1 par.2.2 i.1.2.2
        have h1 : (i.1.1 - 1) + 1 = i.1.1 := by omega
        have hpar_eq : (i.1.1 - 1, par.2.1, par.2.2) = par := rfl
        have hi_eq : (i.1.1, i.1.2.1, i.1.2.2) = i.1 := rfl
        rw [h1, hpar_eq, hi_eq] at h
        exact h
      calc ∫ w in (Q i).toSet, |f w|
          ≤ ∫ w in (dyadicCyl d p par).toSet, |f w| :=
            setIntegral_mono_set hf.abs.integrableOn
              (Filter.Eventually.of_forall fun _ => abs_nonneg _) (Filter.Eventually.of_forall hsub)
        _ ≤ α * volume.real (dyadicCyl d p par).toSet :=
            (div_le_iff₀ (dyadicCyl d p par).volume_real_pos).mp hpar_avg
        _ ≤ α * ((2 : ℝ) ^ (d + Nat.floor p + 1) * volume.real (Q i).toSet) :=
            mul_le_mul_of_nonneg_left hpar_vol hα.le
        _ = (2 : ℝ) ^ (d + Nat.floor p + 1) * α * volume.real (Q i).toSet := by ring
  -- Pointwise decomposition `f z = g z + ∑' i, b i z`.
  have hdecomp : ∀ z, f z = g z + ∑' i, b i z := by
    intro z
    by_cases hz : ∃ i : ι, z ∈ (Q i).toSet
    · let i₀ := hz.choose
      have hi₀ : z ∈ (Q i₀).toSet := hz.choose_spec
      have hg_z : g z = avg i₀ := dif_pos hz
      have hb_tsum : ∑' i, b i z = b i₀ z := by
        refine tsum_eq_single i₀ fun i hi => ?_
        have hnot : z ∉ (Q i).toSet := fun hmem =>
          Set.disjoint_left.mp (hdisj hi) hmem hi₀
        exact Set.indicator_of_notMem hnot _
      rw [hg_z, hb_tsum]
      simp only [b, Set.indicator_of_mem hi₀]
      ring
    · have hg_z : g z = f z := dif_neg hz
      have hb_zero : ∀ i, b i z = 0 := fun i =>
        Set.indicator_of_notMem (fun hmem => hz ⟨i, hmem⟩) _
      simp [hg_z, hb_zero]
  -- Properties of `b i`.
  have hb_supp : ∀ i, Function.support (b i) ⊆ (Q i).toSet := fun i =>
    Set.support_indicator_subset
  have hb_int : ∀ i, Integrable (b i) volume := by
    intro i
    refine (hf.integrableOn.sub (integrableOn_const ?_)).integrable_indicator (hmeasQ i)
    rw [(Q i).volume_eq]; exact ENNReal.ofReal_lt_top.ne
  have hb_zero_mean : ∀ i, ∫ z, b i z = 0 := by
    intro i
    rw [integral_indicator (hmeasQ i),
      integral_sub hf.integrableOn (integrableOn_const (by rw [(Q i).volume_eq]; exact ENNReal.ofReal_lt_top.ne)),
      setIntegral_const, smul_eq_mul]
    dsimp only [avg]
    rw [mul_div_cancel₀ _ (Q i).volume_real_pos.ne', sub_self]
  have hb_L1 : ∀ i, ∫ z, |b i z| ≤ 2 * ∫ z in (Q i).toSet, |f z| := by
    intro i
    have habs_ind : (fun z => |b i z|) = (Q i).toSet.indicator (fun w => |f w - avg i|) := by
      ext z; dsimp only [b]; by_cases h : z ∈ (Q i).toSet <;> simp [h]
    rw [habs_ind, integral_indicator (hmeasQ i)]
    have havg_le : |avg i| ≤ (∫ w in (Q i).toSet, |f w|) / volume.real (Q i).toSet := by
      dsimp only [avg]
      rw [abs_div, abs_of_pos (Q i).volume_real_pos]
      refine div_le_div_of_nonneg_right ?_ (Q i).volume_real_pos.le
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (f := f) (μ := volume.restrict (Q i).toSet)
    have hconst_int : IntegrableOn (fun _ => |avg i|) (Q i).toSet :=
      integrableOn_const (by rw [(Q i).volume_eq]; exact ENNReal.ofReal_lt_top.ne)
    calc ∫ w in (Q i).toSet, |f w - avg i|
        ≤ ∫ w in (Q i).toSet, (|f w| + |avg i|) := by
          refine setIntegral_mono_on (hf.integrableOn.sub (integrableOn_const
              (by rw [(Q i).volume_eq]; exact ENNReal.ofReal_lt_top.ne))).abs
            (hf.abs.integrableOn.add hconst_int) (hmeasQ i) fun w _ => abs_sub _ _
      _ = (∫ w in (Q i).toSet, |f w|) + volume.real (Q i).toSet * |avg i| := by
          rw [integral_add hf.abs.integrableOn hconst_int, setIntegral_const, smul_eq_mul]
      _ ≤ (∫ w in (Q i).toSet, |f w|) + ∫ w in (Q i).toSet, |f w| := by
          have hmul := mul_le_mul_of_nonneg_left havg_le (Q i).volume_real_pos.le
          rw [mul_div_cancel₀ _ (Q i).volume_real_pos.ne'] at hmul
          linarith
      _ = 2 * ∫ w in (Q i).toSet, |f w| := by ring
  -- Sum of `L^1` norms of `b i`.
  have hb_tsum_L1 : ∑' i, ∫ z, |b i z| ≤ 2 * ∫ z, |f z| := by
    have hsum_f : Summable (fun i : ι => ∫ z in (Q i).toSet, |f z|) := by
      have hlin := lintegral_iUnion (μ := volume) hmeasQ hdisj (fun z => ENNReal.ofReal |f z|)
      have hfin : ∑' i : ι, ENNReal.ofReal (∫ z in (Q i).toSet, |f z|) < ⊤ := by
        have h1 : ∀ i : ι, ENNReal.ofReal (∫ z in (Q i).toSet, |f z|) =
            ∫⁻ z in (Q i).toSet, ENNReal.ofReal |f z| := fun i =>
          ofReal_integral_eq_lintegral_ofReal hf.abs.integrableOn
            (Filter.Eventually.of_forall fun _ => abs_nonneg _)
        simp_rw [h1, ← hlin]
        calc ∫⁻ z in U, ENNReal.ofReal |f z|
            ≤ ∫⁻ z, ENNReal.ofReal |f z| := setLIntegral_le_lintegral _ _
          _ = ENNReal.ofReal (∫ z, |f z|) :=
              (ofReal_integral_eq_lintegral_ofReal hf.abs
                (Filter.Eventually.of_forall fun _ => abs_nonneg _)).symm
          _ < ⊤ := ENNReal.ofReal_lt_top
      exact (ENNReal.summable_toReal hfin.ne).congr fun i => ENNReal.toReal_ofReal (integral_nonneg fun _ => abs_nonneg _)
    have hsum_le_f : ∑' i : ι, ∫ z in (Q i).toSet, |f z| ≤ ∫ z, |f z| := by
      have h1 : ENNReal.ofReal (∑' i : ι, ∫ z in (Q i).toSet, |f z|) ≤ ENNReal.ofReal (∫ z, |f z|) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun i => integral_nonneg fun _ => abs_nonneg _) hsum_f]
        have h2 : ∀ i : ι, ENNReal.ofReal (∫ z in (Q i).toSet, |f z|) =
            ∫⁻ z in (Q i).toSet, ENNReal.ofReal |f z| := fun i =>
          ofReal_integral_eq_lintegral_ofReal hf.abs.integrableOn
            (Filter.Eventually.of_forall fun _ => abs_nonneg _)
        simp_rw [h2, ← lintegral_iUnion hmeasQ hdisj]
        rw [ofReal_integral_eq_lintegral_ofReal hf.abs (Filter.Eventually.of_forall fun _ => abs_nonneg _)]
        exact setLIntegral_le_lintegral _ _
      exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ => abs_nonneg _)).mp h1
    have hsum_b : Summable (fun i : ι => ∫ z, |b i z|) :=
      Summable.of_nonneg_of_le (fun i => integral_nonneg fun _ => abs_nonneg _) hb_L1
        (hsum_f.mul_left 2)
    calc ∑' i, ∫ z, |b i z|
        ≤ ∑' i, 2 * ∫ z in (Q i).toSet, |f z| := hsum_b.tsum_le_tsum hb_L1 (hsum_f.mul_left 2)
      _ = 2 * ∑' i, ∫ z in (Q i).toSet, |f z| := tsum_mul_left
      _ ≤ 2 * ∫ z, |f z| := mul_le_mul_of_nonneg_left hsum_le_f (by norm_num)
  -- `g` integrability and `L^1` bound.
  have hg_piece : ∀ z, g z = Uᶜ.indicator f z + ∑' i : ι, (Q i).toSet.indicator (fun _ => avg i) z := by
    intro z
    by_cases hz : ∃ i : ι, z ∈ (Q i).toSet
    · have hzU : z ∈ U := Set.mem_iUnion.mpr hz
      let i₀ := hz.choose
      have hi₀ : z ∈ (Q i₀).toSet := hz.choose_spec
      have hts : ∑' i : ι, (Q i).toSet.indicator (fun _ => avg i) z = avg i₀ := by
        rw [tsum_eq_single i₀]
        · exact Set.indicator_of_mem hi₀ _
        · intro i hi
          exact Set.indicator_of_notMem (fun hmem => Set.disjoint_left.mp (hdisj hi) hmem hi₀) _
      dsimp only [g]
      rw [dif_pos hz, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hzU), zero_add, hts]
    · have hzU : z ∉ U := fun h => hz (Set.mem_iUnion.mp h)
      have hts : ∑' i : ι, (Q i).toSet.indicator (fun _ => avg i) z = 0 := by
        have hzero : ∀ i : ι, (Q i).toSet.indicator (fun _ => avg i) z = 0 := fun i =>
          Set.indicator_of_notMem (fun hmem => hz ⟨i, hmem⟩) _
        simp only [hzero, tsum_zero]
      dsimp only [g]
      rw [dif_neg hz, Set.indicator_of_mem (Set.mem_compl hzU), hts, add_zero]
  have hg_aestrongly : AEStronglyMeasurable g volume := by
    have heq : g = fun z => Uᶜ.indicator f z + ∑' i : ι, (Q i).toSet.indicator (fun _ => avg i) z :=
      funext hg_piece
    rw [heq]
    refine (hf.aestronglyMeasurable.indicator hmeasU.compl).add ?_
    exact AEStronglyMeasurable.tsum fun i => aestronglyMeasurable_const.indicator (hmeasQ i)
  have hg_lintegral : ∫⁻ z, ENNReal.ofReal |g z| ≤ ∫⁻ z, ENNReal.ofReal |f z| := by
    have hsplit : ∫⁻ z, ENNReal.ofReal |g z| =
        (∫⁻ z in Uᶜ, ENNReal.ofReal |g z|) + ∫⁻ z in U, ENNReal.ofReal |g z| := by
      rw [← lintegral_add_compl _ hmeasU, add_comm]
    rw [hsplit]
    have hUc : ∫⁻ z in Uᶜ, ENNReal.ofReal |g z| = ∫⁻ z in Uᶜ, ENNReal.ofReal |f z| := by
      refine setLIntegral_congr_fun hmeasU.compl fun z hz => ?_
      have hnot : ¬ ∃ i : ι, z ∈ (Q i).toSet := fun h => hz (Set.mem_iUnion.mpr h)
      simp [g, hnot]
    have hU : ∫⁻ z in U, ENNReal.ofReal |g z| ≤ ∫⁻ z in U, ENNReal.ofReal |f z| := by
      rw [lintegral_iUnion hmeasQ hdisj, lintegral_iUnion hmeasQ hdisj]
      refine ENNReal.tsum_le_tsum fun i => ?_
      have hgi : ∫⁻ z in (Q i).toSet, ENNReal.ofReal |g z| =
          ENNReal.ofReal |avg i| * volume (Q i).toSet := by
        have hcongr : ∫⁻ z in (Q i).toSet, ENNReal.ofReal |g z| =
            ∫⁻ _z in (Q i).toSet, ENNReal.ofReal |avg i| := by
          refine setLIntegral_congr_fun (hmeasQ i) fun z hz => ?_
          have hex : ∃ j : ι, z ∈ (Q j).toSet := ⟨i, hz⟩
          have hchoose : hex.choose = i := by
            by_contra hne
            exact Set.disjoint_left.mp (hdisj hne) hex.choose_spec hz
          simp [g, dif_pos hex, hchoose]
        rw [hcongr, setLIntegral_const]
      rw [hgi, ← ofReal_integral_eq_lintegral_ofReal hf.abs.integrableOn
        (Filter.Eventually.of_forall fun _ => abs_nonneg _)]
      have hfin : volume (Q i).toSet ≠ ⊤ := by
        rw [(Q i).volume_eq]; exact ENNReal.ofReal_ne_top
      rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul (abs_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp only [avg]
      rw [abs_div, abs_of_pos (Q i).volume_real_pos, ← measureReal_def,
        div_mul_cancel₀ _ (Q i).volume_real_pos.ne']
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (f := f) (μ := volume.restrict (Q i).toSet)
    rw [hUc]
    calc (∫⁻ z in Uᶜ, ENNReal.ofReal |f z|) + ∫⁻ z in U, ENNReal.ofReal |g z|
        ≤ (∫⁻ z in Uᶜ, ENNReal.ofReal |f z|) + ∫⁻ z in U, ENNReal.ofReal |f z| :=
          by gcongr
      _ = ∫⁻ z, ENNReal.ofReal |f z| := by rw [add_comm, lintegral_add_compl _ hmeasU]
  have hg_int : Integrable g volume := by
    refine ⟨hg_aestrongly, ?_⟩
    change (∫⁻ z, ‖g z‖ₑ) < ⊤
    have h1 : (∫⁻ z, ‖g z‖ₑ) ≤ ∫⁻ z, ‖f z‖ₑ := by
      simpa only [Real.enorm_eq_ofReal_abs] using hg_lintegral
    exact lt_of_le_of_lt h1 hf.hasFiniteIntegral
  have hg_L1 : ∫ z, |g z| ≤ ∫ z, |f z| := by
    have h1 : ENNReal.ofReal (∫ z, |g z|) ≤ ENNReal.ofReal (∫ z, |f z|) := by
      rw [ofReal_integral_eq_lintegral_ofReal hg_int.abs (Filter.Eventually.of_forall fun _ => abs_nonneg _),
        ofReal_integral_eq_lintegral_ofReal hf.abs (Filter.Eventually.of_forall fun _ => abs_nonneg _)]
      exact hg_lintegral
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ => abs_nonneg _)).mp h1
  -- `g` a.e. `L^∞` bound!
  have hg_ae_Linf : ∀ᵐ z ∂volume, |g z| ≤ (2 : ℝ) ^ (d + Nat.floor p + 1) * α := by
    filter_upwards [ae_abs_le_of_not_mem_bad (k₀ := k₀) (α := α) hp hf] with z hz
    by_cases hmem : ∃ i : ι, z ∈ (Q i).toSet
    · dsimp only [g]
      rw [dif_pos hmem]
      let i := hmem.choose
      dsimp only [avg]
      rw [abs_div, abs_of_pos (Q i).volume_real_pos, div_le_iff₀ (Q i).volume_real_pos]
      have h1 : |∫ w in (Q i).toSet, f w| ≤ ∫ w in (Q i).toSet, |f w| := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (f := f) (μ := volume.restrict (Q i).toSet)
      exact h1.trans (havg_bounds i).2
    · dsimp only [g]
      rw [dif_neg hmem]
      have hall : ∀ k : ℤ, k₀ ≤ k → cylAvg f (dyadicCyl d p (dyadicIdxAt d p k z)) ≤ α := by
        intro k hk
        by_contra hgt
        push_neg at hgt
        exact hmem (Set.mem_iUnion.mp (mem_iUnion_isMaxBad hp ⟨k, hk, hgt⟩))
      have hfz : |f z| ≤ α := hz hall
      have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (d + Nat.floor p + 1) := one_le_pow₀ (by norm_num)
      nlinarith
  exact ⟨ι, inferInstance, Q, g, b,
    hdisj,
    fun i => dyadicCyl_scaling d i.1,
    fun i => dyadicCyl_exact_cover d hp i.1,
    hdecomp,
    hg_int,
    hg_ae_Linf,
    hg_L1,
    hb_supp,
    hb_int,
    hb_zero_mean,
    havg_bounds,
    hb_L1,
    hb_tsum_L1,
    volume_iUnion_isMaxBad_le hp hf hα⟩

end OMA.P_mo_430370

/-- Main theorem establishing `OMA.S_mo_430370.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_430370.main :=
  OMA.P_mo_430370.main_proof
