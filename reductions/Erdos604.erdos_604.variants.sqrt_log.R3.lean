import FormalConjectures.ErdosProblems.«604»
import Mathlib

/-!
# Erdős Problem 604 (√log variant) — Collinearity Spectrum Reduction

-- Credit: @bigdegenenergy

This reduction decomposes the sharp pinned distinct distance problem
`n / √(log n) =O[atTop] pinnedDistinctDistances n` across the collinearity spectrum
`max { #S : S ⊆ A, Collinear ℝ (S : Set ℝ²) }` of an `n`-point planar configuration `A`:

1. **Low-collinearity / general-position regime (`H1`, provable special case)**:
   For any finite set `A ⊂ ℝ²` in which every collinear subset has size at most `k`,
   Cauchy–Schwarz on distance fibers combined with collinearity of perpendicular bisectors
   yields `A.card - 1 ≤ (k + 1) * A.sup (distinctDistancesFrom A)`.
   Setting `k = ⌊√(log n)⌋₊` settles the sharp `n / √(log n)` bound for all configurations
   with no more than `√(log n)` collinear points (subsuming all `NonTrilinear` and convex-position
   configurations, where `k ≤ 2` gives `(n - 1) / 3`).

2. **High-collinearity regime (`collinear_pin_bound`, proved directly below)**:
   If `A` contains a collinear subset `S` of size `> n / √(log n) + 1`, choosing a pin `x ∈ S`
   and parameterizing the line through `x` shows that at most two points of `S \ {x}` lie at any
   given distance from `x`, yielding `S.card - 1 ≤ 2 * A.sup (distinctDistancesFrom A)`.

3. **Intermediate-collinearity / grid regime (`H2`, complementary open remainder)**:
   The remaining open case consists strictly of configurations whose maximum collinear subset
   size lies in the window `(√(log n), n / √(log n) + 1]`, which contains the extremal
   `√n × √n` integer grid (`max #S = √n`).
-/

open Filter
open scoped EuclideanGeometry Finset

namespace OMA.R_Erdos604_erdos_604_variants_sqrt_log_R3

/-- Any collinear subset `S ⊆ A` forces some pin `x ∈ S ⊆ A` to determine at least
`(S.card - 1) / 2` distinct distances in `A`, since every circle centered at `x` meets
the line through `S` in at most two points. -/
lemma collinear_pin_bound (A S : Finset ℝ²) (hSA : S ⊆ A) (hcol : Collinear ℝ (S : Set ℝ²)) :
    S.card - 1 ≤ 2 * A.sup (distinctDistancesFrom A) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  have hxA : x ∈ A := hSA hx
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (Finset.mem_coe.mpr hx)).mp hcol
  have hfiber : ∀ r : ℝ, ((S.erase x).filter (fun y => dist y x = r)).card ≤ 2 := by
    intro r
    by_cases hv0 : v = 0
    · have hempty : (S.erase x).filter (fun y => dist y x = r) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro y hy
        obtain ⟨hyE, -⟩ := Finset.mem_filter.mp hy
        obtain ⟨hyne, hyS⟩ := Finset.mem_erase.mp hyE
        obtain ⟨t, rfl⟩ := hv y (Finset.mem_coe.mpr hyS)
        simp [hv0] at hyne
      simp [hempty]
    · have hvn : (‖v‖ : ℝ) ≠ 0 := norm_ne_zero_iff.mpr hv0
      let t0 : ℝ := r / ‖v‖
      have hsub : (S.erase x).filter (fun y => dist y x = r) ⊆
          ({t0 • v +ᵥ x, (-t0) • v +ᵥ x} : Finset ℝ²) := by
        intro y hy
        obtain ⟨hyE, hd⟩ := Finset.mem_filter.mp hy
        obtain ⟨-, hyS⟩ := Finset.mem_erase.mp hyE
        obtain ⟨t, rfl⟩ := hv y (Finset.mem_coe.mpr hyS)
        have hnorm : |t| * ‖v‖ = r := by
          simpa [vadd_eq_add, dist_eq_norm, norm_smul, Real.norm_eq_abs] using hd
        have habs : |t| = t0 := by
          dsimp [t0]
          exact eq_div_of_mul_eq hvn hnorm
        rcases eq_or_eq_neg_of_abs_eq habs with rfl | rfl <;> simp
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
  let D : Finset ℝ := (A.erase x).image (fun y => dist y x)
  have hsubE : S.erase x ⊆ A.erase x := Finset.erase_subset_erase x hSA
  have hmaps : ∀ y ∈ S.erase x, dist y x ∈ D :=
    fun y hy => Finset.mem_image_of_mem _ (hsubE hy)
  have hcard : S.card - 1 = (S.erase x).card := (Finset.card_erase_of_mem hx).symm
  have hd : D.card = distinctDistancesFrom A x := by
    unfold distinctDistancesFrom
    congr 1
    ext z
    simp [D]
  rw [hcard]
  calc
    (S.erase x).card = ∑ r ∈ D, ((S.erase x).filter (fun y => dist y x = r)).card :=
      Finset.card_eq_sum_card_fiberwise hmaps
    _ ≤ ∑ _r ∈ D, 2 := Finset.sum_le_sum (fun r _ => hfiber r)
    _ = 2 * distinctDistancesFrom A x := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm, hd]
    _ ≤ 2 * A.sup (distinctDistancesFrom A) :=
      Nat.mul_le_mul_left 2 (Finset.le_sup hxA)

/-- General-position and bounded-collinearity pinned distance bound: if every collinear subset
of a finite planar set `A` has size at most `k`, then some point of `A` determines at least
`(A.card - 1) / (k + 1)` distinct distances to the remaining points of `A`. -/
def H1 : Prop :=
  ∀ A : Finset ℝ², ∀ k : ℕ,
    (∀ S : Finset ℝ², S ⊆ A → Collinear ℝ (S : Set ℝ²) → S.card ≤ k) →
    A.card - 1 ≤ (k + 1) * A.sup (distinctDistancesFrom A)

/-- Complementary intermediate-collinearity pinned distance bound: for sufficiently large `n`,
every `n`-point planar set `A` whose maximum collinear subset size lies in the intermediate
window `(√(log n), n / √(log n) + 1]` satisfies `A.sup (distinctDistancesFrom A) ≫ n / √(log n)`. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℝ², A.card = n →
    (∃ S : Finset ℝ², S ⊆ A ∧ Collinear ℝ (S : Set ℝ²) ∧ (n : ℝ).log.sqrt < (S.card : ℝ)) →
    (∀ S : Finset ℝ², S ⊆ A → Collinear ℝ (S : Set ℝ²) →
      (S.card : ℝ) ≤ (n : ℝ) / (n : ℝ).log.sqrt + 1) →
    C * ((n : ℝ) / (n : ℝ).log.sqrt) ≤ ((A.sup (distinctDistancesFrom A) : ℕ) : ℝ)

theorem main :
    H1 → H2 → type_of% @Erdos604.erdos_604.variants.sqrt_log := by
  classical
  intro hlow
  rintro ⟨C, hC, hinter⟩
  let c : ℝ := min C (1 / 4)
  have hc : 0 < c := lt_min hC (by norm_num)
  refine Asymptotics.isBigO_iff.mpr ⟨c⁻¹, ?_⟩
  filter_upwards [hinter, eventually_ge_atTop (3 : ℕ)] with n hn hn3
  obtain ⟨X, hX⟩ := Infinite.exists_subset_card_eq ℝ² n
  have hnonempty :
      {m : ℕ | ∃ A : Finset ℝ², A.card = n ∧ A.sup (distinctDistancesFrom A) = m}.Nonempty :=
    ⟨_, X, hX, rfl⟩
  have hminimum : ∃ A : Finset ℝ², A.card = n ∧
      A.sup (distinctDistancesFrom A) = Erdos604.pinnedDistinctDistances n :=
    Nat.sInf_mem hnonempty
  obtain ⟨A, hA, hsup⟩ := hminimum
  have hn_real : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  have hlog3 : (1 : ℝ) < Real.log 3 := by linarith [Real.log_three_gt_d9]
  have hlog_ge_one : (1 : ℝ) ≤ (n : ℝ).log :=
    hlog3.le.trans (Real.log_le_log (by norm_num) hn_real)
  have hsqrt_ge_one : (1 : ℝ) ≤ (n : ℝ).log.sqrt := Real.one_le_sqrt.mpr hlog_ge_one
  have hsqrt_pos : 0 < (n : ℝ).log.sqrt := by linarith
  let scale : ℝ := (n : ℝ) / (n : ℝ).log.sqrt
  have hscale_nonneg : 0 ≤ scale := by dsimp [scale]; positivity
  let M : ℕ := A.sup (distinctDistancesFrom A)
  have hM_eq : (M : ℝ) = (Erdos604.pinnedDistinctDistances n : ℝ) := by simp [M, hsup]
  have hbound : c * scale ≤ (M : ℝ) := by
    by_cases hsome :
        ∃ S : Finset ℝ², S ⊆ A ∧ Collinear ℝ (S : Set ℝ²) ∧ (n : ℝ).log.sqrt < (S.card : ℝ)
    · by_cases hcap : ∀ S : Finset ℝ², S ⊆ A → Collinear ℝ (S : Set ℝ²) →
          (S.card : ℝ) ≤ scale + 1
      · calc
          c * scale ≤ C * scale := mul_le_mul_of_nonneg_right (min_le_left _ _) hscale_nonneg
          _ ≤ (M : ℝ) := hn A hA hsome hcap
      · simp only [not_forall, not_le] at hcap
        obtain ⟨S, hSA, hcolS, hbig⟩ := hcap
        have hScard_gt_one : (1 : ℝ) < (S.card : ℝ) := by linarith
        have hScard_ge_one : 1 ≤ S.card := by
          have : 0 < S.card := by exact_mod_cast (show (0 : ℝ) < (S.card : ℝ) by linarith)
          omega
        have hpin_nat : S.card - 1 ≤ 2 * M := collinear_pin_bound A S hSA hcolS
        have hpin_real : (S.card : ℝ) - 1 ≤ 2 * (M : ℝ) := by
          have hcast : ((S.card - 1 : ℕ) : ℝ) ≤ ((2 * M : ℕ) : ℝ) := by exact_mod_cast hpin_nat
          rw [Nat.cast_sub hScard_ge_one, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at hcast
          exact hcast
        have hhalf : (1 / 2 : ℝ) * scale ≤ (M : ℝ) := by linarith
        have hc_le_half : c ≤ 1 / 2 := (min_le_right C (1 / 4)).trans (by norm_num)
        exact (mul_le_mul_of_nonneg_right hc_le_half hscale_nonneg).trans hhalf
    · let k : ℕ := ⌊(n : ℝ).log.sqrt⌋₊
      have hk_bound : ∀ S : Finset ℝ², S ⊆ A → Collinear ℝ (S : Set ℝ²) → S.card ≤ k := by
        intro S hSA hcolS
        have hle : (S.card : ℝ) ≤ (n : ℝ).log.sqrt :=
          not_lt.mp (fun hlt => hsome ⟨S, hSA, hcolS, hlt⟩)
        exact Nat.le_floor hle
      have hlow_nat : n - 1 ≤ (k + 1) * M := by
        simpa [hA, M] using hlow A k hk_bound
      have hn_ge_one : 1 ≤ n := by omega
      have hlow_real : (n : ℝ) - 1 ≤ ((k : ℝ) + 1) * (M : ℝ) := by
        have hcast : ((n - 1 : ℕ) : ℝ) ≤ (((k + 1) * M : ℕ) : ℝ) := by exact_mod_cast hlow_nat
        rw [Nat.cast_sub hn_ge_one, Nat.cast_one, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hcast
        exact hcast
      have hk_le : (k : ℝ) ≤ (n : ℝ).log.sqrt := Nat.floor_le hsqrt_pos.le
      have hk1_le : (k : ℝ) + 1 ≤ 2 * (n : ℝ).log.sqrt := by linarith
      have hn_half : (n : ℝ) / 2 ≤ (n : ℝ) - 1 := by linarith
      have hmul : (n : ℝ) / 2 ≤ (2 * (n : ℝ).log.sqrt) * (M : ℝ) := by
        calc
          (n : ℝ) / 2 ≤ (n : ℝ) - 1 := hn_half
          _ ≤ ((k : ℝ) + 1) * (M : ℝ) := hlow_real
          _ ≤ (2 * (n : ℝ).log.sqrt) * (M : ℝ) :=
            mul_le_mul_of_nonneg_right hk1_le (Nat.cast_nonneg M)
      have hquarter : (1 / 4 : ℝ) * scale ≤ (M : ℝ) := by
        dsimp [scale]
        rw [show (1 / 4 : ℝ) * ((n : ℝ) / (n : ℝ).log.sqrt) =
            ((n : ℝ) / 2) / (2 * (n : ℝ).log.sqrt) by ring]
        exact (div_le_iff₀ (by positivity)).mpr (by linarith)
      calc
        c * scale ≤ (1 / 4 : ℝ) * scale :=
          mul_le_mul_of_nonneg_right (min_le_right C (1 / 4)) hscale_nonneg
        _ ≤ (M : ℝ) := hquarter
  rw [hM_eq] at hbound
  simp only [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ (n : ℝ) / (n : ℝ).log.sqrt by positivity),
    abs_of_nonneg (show 0 ≤ (Erdos604.pinnedDistinctDistances n : ℝ) by positivity)]
  calc
    (n : ℝ) / (n : ℝ).log.sqrt ≤ (Erdos604.pinnedDistinctDistances n : ℝ) / c :=
      (le_div_iff₀ hc).2 (by simpa only [mul_comm c] using hbound)
    _ = c⁻¹ * (Erdos604.pinnedDistinctDistances n : ℝ) := by rw [div_eq_mul_inv, mul_comm]

end OMA.R_Erdos604_erdos_604_variants_sqrt_log_R3
