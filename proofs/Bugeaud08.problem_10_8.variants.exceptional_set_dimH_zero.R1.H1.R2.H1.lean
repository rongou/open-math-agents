import OMAReductions.R_Bugeaud08_problem_10_8_variants_exceptional_set_dimH_zero_R1_H1_R2
import Mathlib.Data.Int.GCD
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.ProperSpace

/-!
# Proof of `Bugeaud08.problem_10_8.variants.exceptional_set_dimH_zero.R1.H1.R2.H1`

We prove S-arithmetic Mahler compactness for the cone orbits `orbitPoint p ξ m r hr`
avoiding `HasShortLocalizedVector p δ ξ`:
1. Right-multiplying `(g_∞, g_p)` by `γ₀ = diag(p^m, p^(-m)) ∈ SL₂(ℤ[1/p])` cancels the
   `p`-adic factor `g_p` to `1` and sends `g_∞` to `h = [[r⁻¹, 0], [r p^(2m) ξ, r]]`.
2. Choosing `k : ℕ` with `(p : ℝ) ^ (-k) < δ`, any nonzero integer vector `(u, -v)` with
   `‖h (u, -v)‖_∞ < ε := δ * p^(-k)` yields a short localized vector `(q, b) = (p^(2m+k) u, p^k v)`.
   Hence `h(ℤ² \ {0})` avoids the `L∞`-ball of radius `ε`.
3. By 1D Dirichlet pigeonhole on `α = p^(2m) ξ` with `N = ⌊r⌋₊ ≥ 1`, there is a primitive
   integer vector `(u₁, -v₁)` with `‖h (u₁, -v₁)‖₂ ≤ √2`. Completing to `γ̃ ∈ SL₂(ℤ)` via Bézout
   and shifting the second column by `n ∈ ℤ` gives `γ₁ ∈ SL₂(ℤ)` such that every entry of
   `h γ₁` has absolute value at most `B := max 2 (2 / ε)`, while `γ₁ ∈ SL₂(ℤ_p)`.
4. Thus `orbitPoint p ξ m r hr` lies in the compact image `QuotientGroup.mk '' (C_δ ×ˢ K_p)`.
-/

namespace Bugeaud08R2H1

open scoped MatrixGroups
open Matrix.SpecialLinearGroup

local instance (F : Type) [CommRing F] [TopologicalSpace F] : TopologicalSpace SL(2, F) :=
  inferInstanceAs (TopologicalSpace {M : Matrix (Fin 2) (Fin 2) F // M.det = 1})

/-- Dirichlet's 1D approximation theorem by Finset pigeonhole. -/
private lemma dirichlet_approx (α : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    ∃ (u : ℕ) (v : ℤ), 1 ≤ u ∧ u ≤ N ∧ |α * (u : ℝ) - (v : ℝ)| < 1 / (N : ℝ) := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  let f : ℕ → ℕ := fun j => ⌊(N : ℝ) * Int.fract (α * (j : ℝ))⌋₊
  have hmaps : ∀ j ∈ Finset.range (N + 1), f j ∈ Finset.range N := by
    intro j _
    rw [Finset.mem_range]
    apply (Nat.floor_lt' (by omega)).mpr
    have hlt : Int.fract (α * (j : ℝ)) < 1 := Int.fract_lt_one _
    nlinarith
  have hcard : (Finset.range N).card < (Finset.range (N + 1)).card := by
    simp
  obtain ⟨j₁, hj₁, j₂, hj₂, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have hj₁' : j₁ ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₁)
  have hj₂' : j₂ ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₂)
  wlog hlt : j₁ < j₂ generalizing j₁ j₂
  · exact this j₂ hj₂ j₁ hj₁ hne.symm heq.symm hj₂' hj₁' (by omega)
  let u : ℕ := j₂ - j₁
  let v : ℤ := ⌊α * (j₂ : ℝ)⌋ - ⌊α * (j₁ : ℝ)⌋
  have hu1 : 1 ≤ u := by omega
  have huN : u ≤ N := by omega
  have hdiff : α * (u : ℝ) - (v : ℝ) = Int.fract (α * (j₂ : ℝ)) - Int.fract (α * (j₁ : ℝ)) := by
    have hcast : (u : ℝ) = (j₂ : ℝ) - (j₁ : ℝ) := by
      exact_mod_cast Nat.cast_sub hlt.le
    dsimp [v]
    rw [hcast, Int.fract, Int.fract]
    push_cast
    ring
  have hfr1 : 0 ≤ (N : ℝ) * Int.fract (α * (j₁ : ℝ)) :=
    mul_nonneg hNpos.le (Int.fract_nonneg _)
  have hfr2 : 0 ≤ (N : ℝ) * Int.fract (α * (j₂ : ℝ)) :=
    mul_nonneg hNpos.le (Int.fract_nonneg _)
  have hlo1 : (f j₁ : ℝ) ≤ (N : ℝ) * Int.fract (α * (j₁ : ℝ)) := Nat.floor_le hfr1
  have hhi1 : (N : ℝ) * Int.fract (α * (j₁ : ℝ)) < (f j₁ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hlo2 : (f j₂ : ℝ) ≤ (N : ℝ) * Int.fract (α * (j₂ : ℝ)) := Nat.floor_le hfr2
  have hhi2 : (N : ℝ) * Int.fract (α * (j₂ : ℝ)) < (f j₂ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hfeq : (f j₁ : ℝ) = (f j₂ : ℝ) := by exact_mod_cast heq
  have habs : |(N : ℝ) * (Int.fract (α * (j₂ : ℝ)) - Int.fract (α * (j₁ : ℝ)))| < 1 := by
    rw [abs_lt]
    constructor <;> nlinarith
  refine ⟨u, v, hu1, huN, ?_⟩
  rw [hdiff]
  rw [abs_mul, abs_of_pos hNpos] at habs
  exact (lt_div_iff₀' hNpos).mpr habs

/-- Compactness of the real box `{M ∈ SL(2, ℝ) | ∀ i j, |M i j| ≤ B}`. -/
lemma isCompact_realBox (B : ℝ) :
    IsCompact {M : SL(2, ℝ) | ∀ i j : Fin 2, M.1 i j ∈ Set.Icc (-B) B} := by
  let S : Set (Matrix (Fin 2) (Fin 2) ℝ) :=
    Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.Icc (-B) B
  have hS : IsCompact S :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hdet : IsClosed {M : Matrix (Fin 2) (Fin 2) ℝ | M.det = 1} :=
    isClosed_eq (continuous_id.matrix_det) continuous_const
  have hsub : IsCompact (S ∩ {M : Matrix (Fin 2) (Fin 2) ℝ | M.det = 1}) :=
    hS.inter_right hdet
  have hval : (Subtype.val : SL(2, ℝ) → Matrix (Fin 2) (Fin 2) ℝ) ⁻¹'
      (S ∩ {M : Matrix (Fin 2) (Fin 2) ℝ | M.det = 1}) =
      {M : SL(2, ℝ) | ∀ i j : Fin 2, M.1 i j ∈ Set.Icc (-B) B} := by
    ext M
    constructor
    · intro h i j
      exact h.1 i (Set.mem_univ _) j (Set.mem_univ _)
    · intro h
      exact ⟨fun i _ j _ => h i j, M.2⟩
  rw [← hval]
  exact Topology.IsInducing.subtypeVal.isCompact_preimage' hsub (fun M hM => ⟨⟨M, hM.2⟩, rfl⟩)

/-- Compactness of `SL(2, ℤ_p)` inside `SL(2, ℚ_[p])`. -/
lemma isCompact_padicBox (p : ℕ) [Fact p.Prime] :
    IsCompact {M : SL(2, ℚ_[p]) | ∀ i j : Fin 2, ‖M.1 i j‖ ≤ 1} := by
  have hZ : IsCompact {x : ℚ_[p] | ‖x‖ ≤ 1} := by
    have hEq : {x : ℚ_[p] | ‖x‖ ≤ 1} = Metric.closedBall (0 : ℚ_[p]) 1 := by
      ext x
      simp [Metric.mem_closedBall, dist_zero_right]
    rw [hEq]
    exact isCompact_closedBall (0 : ℚ_[p]) 1
  let S : Set (Matrix (Fin 2) (Fin 2) ℚ_[p]) :=
    Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => {x : ℚ_[p] | ‖x‖ ≤ 1}
  have hS : IsCompact S :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => hZ
  have hdet : IsClosed {M : Matrix (Fin 2) (Fin 2) ℚ_[p] | M.det = 1} :=
    isClosed_eq (continuous_id.matrix_det) continuous_const
  have hsub : IsCompact (S ∩ {M : Matrix (Fin 2) (Fin 2) ℚ_[p] | M.det = 1}) :=
    hS.inter_right hdet
  have hval : (Subtype.val : SL(2, ℚ_[p]) → Matrix (Fin 2) (Fin 2) ℚ_[p]) ⁻¹'
      (S ∩ {M : Matrix (Fin 2) (Fin 2) ℚ_[p] | M.det = 1}) =
      {M : SL(2, ℚ_[p]) | ∀ i j : Fin 2, ‖M.1 i j‖ ≤ 1} := by
    ext M
    constructor
    · intro h i j
      exact h.1 i (Set.mem_univ _) j (Set.mem_univ _)
    · intro h
      exact ⟨fun i _ j _ => h i j, M.2⟩
  rw [← hval]
  exact Topology.IsInducing.subtypeVal.isCompact_preimage' hsub (fun M hM => ⟨⟨M, hM.2⟩, rfl⟩)

private lemma abs_le_of_sq_le {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : |x| ≤ y := by
  nlinarith [sq_abs x, abs_nonneg x]

set_option maxHeartbeats 800000 in
/-- 2D Gauss-Lagrange reduction for `h = [[r⁻¹, 0], [r * α, r]]` with `r ≥ 1` and
no nonzero integer vector in `h(ℤ²)` of `L∞`-norm `< ε`. -/
lemma reduce_sl2 (r α ε : ℝ) (hr : 1 ≤ r) (hε : 0 < ε)
    (havoid : ∀ u v : ℤ, (u ≠ 0 ∨ v ≠ 0) →
      ¬ (|(u : ℝ) / r| < ε ∧ |r * (α * (u : ℝ) - (v : ℝ))| < ε)) :
    ∃ γ : SL(2, ℤ),
      let h : Matrix (Fin 2) (Fin 2) ℝ := !![r⁻¹, 0; r * α, r]
      let M := h * (γ.1.map (Int.cast : ℤ → ℝ))
      ∀ i j : Fin 2, M i j ∈ Set.Icc (-(max 2 (2 / ε))) (max 2 (2 / ε)) := by
  have hrpos : 0 < r := zero_lt_one.trans_le hr
  let N : ℕ := ⌊r⌋₊
  have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast hr)
  have hNr : (N : ℝ) ≤ r := Nat.floor_le hrpos.le
  have hrN : r < (N : ℝ) + 1 := Nat.lt_floor_add_one r
  obtain ⟨u₀, v₀, hu₀1, hu₀N, happrox⟩ := dirichlet_approx α N hN1
  -- Divide `(u₀, v₀)` by `g = gcd(u₀, v₀)` to get a primitive vector `(u₁, v₁)`
  let g : ℕ := Int.gcd (u₀ : ℤ) v₀
  have hgpos : 0 < g := by
    have hu0 : (u₀ : ℤ) ≠ 0 := by omega
    exact Int.gcd_pos_of_ne_zero_left v₀ hu0
  have hg_dvd_u : (g : ℤ) ∣ (u₀ : ℤ) := Int.gcd_dvd_left (u₀ : ℤ) v₀
  have hg_dvd_v : (g : ℤ) ∣ v₀ := Int.gcd_dvd_right (u₀ : ℤ) v₀
  obtain ⟨u₁, hu₁⟩ := hg_dvd_u
  obtain ⟨v₁, hv₁⟩ := hg_dvd_v
  have hgR : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hgpos
  have hu₁_ne : u₁ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hu₁
    omega
  have hcop : IsCoprime u₁ v₁ := by
    have hgcd1 : Int.gcd u₁ v₁ = 1 := by
      have h1 : Int.gcd ((g : ℤ) * u₁) ((g : ℤ) * v₁) = g := by
        rw [← hu₁, ← hv₁]
      rw [Int.gcd_mul_left] at h1
      have hgabs : (g : ℤ).natAbs = g := Int.natAbs_natCast g
      rw [hgabs] at h1
      exact Nat.eq_of_mul_eq_mul_left hgpos (h1.trans (mul_one g).symm)
    exact Int.isCoprime_iff_gcd_eq_one.mpr hgcd1
  -- Bézout completion: `u₁ * d₁ - (-v₁) * c₁ = 1`
  obtain ⟨d₁, c₁, hbez⟩ := hcop
  -- `d₁ * u₁ + c₁ * v₁ = 1`, so `det !![u₁, c₁; -v₁, d₁] = u₁ * d₁ - c₁ * (-v₁) = 1`
  let γ₀ : Matrix (Fin 2) (Fin 2) ℤ := !![u₁, c₁; -v₁, d₁]
  have hdet0 : γ₀.det = 1 := by
    simp only [γ₀, Matrix.det_fin_two_of]
    linarith
  let w₁x : ℝ := (u₁ : ℝ) / r
  let w₁y : ℝ := r * (α * (u₁ : ℝ) - (v₁ : ℝ))
  have hw₁x_le : |w₁x| ≤ 1 := by
    have hu₀r : |(u₀ : ℝ)| / r ≤ 1 := by
      rw [abs_of_nonneg (Nat.cast_nonneg u₀), div_le_one hrpos]
      exact (Nat.cast_le.mpr hu₀N).trans hNr
    have heq : |(u₀ : ℝ)| = (g : ℝ) * |(u₁ : ℝ)| := by
      have : (u₀ : ℝ) = (g : ℝ) * (u₁ : ℝ) := by exact_mod_cast hu₁
      rw [this, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < g)]
    dsimp [w₁x]
    rw [abs_div, abs_of_pos hrpos]
    have hle : |(u₁ : ℝ)| ≤ |(u₀ : ℝ)| := by nlinarith [abs_nonneg (u₁ : ℝ)]
    exact (div_le_div_of_nonneg_right hle hrpos.le).trans hu₀r
  have hw₁y_le : |w₁y| ≤ 2 := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have hmul : r * |α * (u₀ : ℝ) - (v₀ : ℝ)| < 2 := by
      have h1 : r / (N : ℝ) < 2 := by
        rw [div_lt_iff₀ hNpos]
        have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
        linarith
      calc r * |α * (u₀ : ℝ) - (v₀ : ℝ)|
          < r * (1 / (N : ℝ)) := mul_lt_mul_of_pos_left happrox hrpos
        _ = r / (N : ℝ) := by ring
        _ < 2 := h1
    have heq : α * (u₀ : ℝ) - (v₀ : ℝ) = (g : ℝ) * (α * (u₁ : ℝ) - (v₁ : ℝ)) := by
      have hu' : (u₀ : ℝ) = (g : ℝ) * (u₁ : ℝ) := by exact_mod_cast hu₁
      have hv' : (v₀ : ℝ) = (g : ℝ) * (v₁ : ℝ) := by exact_mod_cast hv₁
      rw [hu', hv']
      ring
    dsimp [w₁y]
    rw [abs_mul, abs_of_pos hrpos]
    rw [heq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < g)] at hmul
    nlinarith [abs_nonneg (α * (u₁ : ℝ) - (v₁ : ℝ))]
  have hw₁_sq_le : w₁x ^ 2 + w₁y ^ 2 ≤ 5 := by
    have h1 : w₁x ^ 2 ≤ 1 := by nlinarith [sq_abs w₁x, abs_nonneg w₁x]
    have h2 : w₁y ^ 2 ≤ 4 := by nlinarith [sq_abs w₁y, abs_nonneg w₁y]
    linarith
  have hw₁_sq_ge : ε ^ 2 ≤ w₁x ^ 2 + w₁y ^ 2 := by
    have hnot := havoid u₁ v₁ (Or.inl hu₁_ne)
    rw [not_and_or, not_lt, not_lt] at hnot
    rcases hnot with hx | hy
    · have : ε ^ 2 ≤ w₁x ^ 2 := by nlinarith [sq_abs w₁x]
      nlinarith [sq_nonneg w₁y]
    · have : ε ^ 2 ≤ w₁y ^ 2 := by nlinarith [sq_abs w₁y]
      nlinarith [sq_nonneg w₁x]
  have hw₁_sq_pos : 0 < w₁x ^ 2 + w₁y ^ 2 := lt_of_lt_of_le (sq_pos_of_pos hε) hw₁_sq_ge
  -- Second column of `h * γ₀`
  let w₂x₀ : ℝ := (c₁ : ℝ) / r
  let w₂y₀ : ℝ := r * (α * (c₁ : ℝ) + (d₁ : ℝ))
  let t : ℝ := (w₁x * w₂x₀ + w₁y * w₂y₀) / (w₁x ^ 2 + w₁y ^ 2)
  let n : ℤ := -round t
  let U : Matrix (Fin 2) (Fin 2) ℤ := !![1, n; 0, 1]
  have hdetU : U.det = 1 := by simp [U]
  let γMat : Matrix (Fin 2) (Fin 2) ℤ := γ₀ * U
  have hdetγ : γMat.det = 1 := by
    rw [Matrix.det_mul, hdet0, hdetU, mul_one]
  refine ⟨⟨γMat, hdetγ⟩, ?_⟩
  dsimp only
  let w₂x : ℝ := w₂x₀ + (n : ℝ) * w₁x
  let w₂y : ℝ := w₂y₀ + (n : ℝ) * w₁y
  have hdot : |w₁x * w₂x + w₁y * w₂y| ≤ (w₁x ^ 2 + w₁y ^ 2) / 2 := by
    have h1 : w₁x * w₂x + w₁y * w₂y = (t - (round t : ℝ)) * (w₁x ^ 2 + w₁y ^ 2) := by
      dsimp [w₂x, w₂y, n, t]
      push_cast
      field_simp [hw₁_sq_pos.ne']
      ring
    rw [h1, abs_mul, abs_of_pos hw₁_sq_pos]
    have htr : |t - (round t : ℝ)| ≤ 1 / 2 := abs_sub_round t
    nlinarith
  have hdet_w : w₁x * w₂y - w₁y * w₂x = 1 := by
    have hbezR : (d₁ : ℝ) * (u₁ : ℝ) + (c₁ : ℝ) * (v₁ : ℝ) = 1 := by exact_mod_cast hbez
    dsimp [w₁x, w₁y, w₂x, w₂y, w₂x₀, w₂y₀]
    field_simp [hrpos.ne']
    linarith
  have hlagrange : (w₁x ^ 2 + w₁y ^ 2) * (w₂x ^ 2 + w₂y ^ 2) =
      (w₁x * w₂x + w₁y * w₂y) ^ 2 + (w₁x * w₂y - w₁y * w₂x) ^ 2 := by ring
  have hw₂_sq_le : w₂x ^ 2 + w₂y ^ 2 ≤ (max 2 (2 / ε)) ^ 2 := by
    have hdot_sq : (w₁x * w₂x + w₁y * w₂y) ^ 2 ≤ (w₁x ^ 2 + w₁y ^ 2) ^ 2 / 4 := by
      have : |w₁x * w₂x + w₁y * w₂y| ^ 2 ≤ ((w₁x ^ 2 + w₁y ^ 2) / 2) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hdot 2
      rw [sq_abs] at this
      linarith
    have hprod : (w₁x ^ 2 + w₁y ^ 2) * (w₂x ^ 2 + w₂y ^ 2) ≤ (w₁x ^ 2 + w₁y ^ 2) ^ 2 / 4 + 1 := by
      rw [hlagrange, hdet_w, one_pow]
      linarith
    have hdiv : w₂x ^ 2 + w₂y ^ 2 ≤ (w₁x ^ 2 + w₁y ^ 2) / 4 + 1 / (w₁x ^ 2 + w₁y ^ 2) := by
      rw [← mul_le_mul_iff_right₀ hw₁_sq_pos]
      calc (w₁x ^ 2 + w₁y ^ 2) * (w₂x ^ 2 + w₂y ^ 2)
          ≤ (w₁x ^ 2 + w₁y ^ 2) ^ 2 / 4 + 1 := hprod
        _ = (w₁x ^ 2 + w₁y ^ 2) * ((w₁x ^ 2 + w₁y ^ 2) / 4 + 1 / (w₁x ^ 2 + w₁y ^ 2)) := by
            field_simp [hw₁_sq_pos.ne']
    have hinv : 1 / (w₁x ^ 2 + w₁y ^ 2) ≤ 1 / ε ^ 2 :=
      one_div_le_one_div_of_le (sq_pos_of_pos hε) hw₁_sq_ge
    have h54 : w₂x ^ 2 + w₂y ^ 2 ≤ 5 / 4 + 1 / ε ^ 2 := by linarith
    by_cases hε1 : ε ≤ 1
    · have h1 : 5 / 4 + 1 / ε ^ 2 ≤ (2 / ε) ^ 2 := by
        rw [div_pow]
        have hε2 : ε ^ 2 ≤ 1 := by nlinarith
        have hε2p : 0 < ε ^ 2 := sq_pos_of_pos hε
        rw [le_div_iff₀ hε2p]
        have hcancel : (5 / 4 + 1 / ε ^ 2) * ε ^ 2 = 5 / 4 * ε ^ 2 + 1 := by
          field_simp [hε2p.ne']
        nlinarith
      exact h54.trans (h1.trans (pow_le_pow_left₀ (by positivity) (le_max_right _ _) 2))
    · push Not at hε1
      have h1 : 1 / ε ^ 2 ≤ 1 := by
        rw [div_le_one (sq_pos_of_pos hε)]
        nlinarith
      have h2 : 5 / 4 + 1 / ε ^ 2 ≤ (2 : ℝ) ^ 2 := by linarith
      exact h54.trans (h2.trans (pow_le_pow_left₀ (by positivity) (le_max_left _ _) 2))
  intro i j
  -- Compute entries of `M = h * γMat`
  have hM00 : (!![r⁻¹, 0; r * α, r] * γMat.map (Int.cast : ℤ → ℝ)) 0 0 = w₁x := by
    simp [γMat, γ₀, U, Matrix.mul_apply, Fin.sum_univ_two, w₁x, div_eq_inv_mul]
  have hM10 : (!![r⁻¹, 0; r * α, r] * γMat.map (Int.cast : ℤ → ℝ)) 1 0 = w₁y := by
    simp [γMat, γ₀, U, Matrix.mul_apply, Fin.sum_univ_two, w₁y]
    ring
  have hM01 : (!![r⁻¹, 0; r * α, r] * γMat.map (Int.cast : ℤ → ℝ)) 0 1 = w₂x := by
    simp [γMat, γ₀, U, Matrix.mul_apply, Fin.sum_univ_two, w₂x, w₂x₀, w₁x, div_eq_inv_mul]
    ring
  have hM11 : (!![r⁻¹, 0; r * α, r] * γMat.map (Int.cast : ℤ → ℝ)) 1 1 = w₂y := by
    simp [γMat, γ₀, U, Matrix.mul_apply, Fin.sum_univ_two, w₂y, w₂y₀, w₁y]
    ring
  match i, j with
  | 0, 0 =>
    rw [hM00, Set.mem_Icc]
    have h1 : |w₁x| ≤ max 2 (2 / ε) := hw₁x_le.trans (by linarith [le_max_left (2 : ℝ) (2 / ε)])
    exact abs_le.mp h1
  | 0, 1 =>
    rw [hM01, Set.mem_Icc]
    exact abs_le.mp (abs_le_of_sq_le (by linarith [le_max_left (2 : ℝ) (2 / ε)])
      ((le_add_of_nonneg_right (sq_nonneg _)).trans hw₂_sq_le))
  | 1, 0 =>
    rw [hM10, Set.mem_Icc]
    have h1 : |w₁y| ≤ max 2 (2 / ε) := hw₁y_le.trans (le_max_left (2 : ℝ) (2 / ε))
    exact abs_le.mp h1
  | 1, 1 =>
    rw [hM11, Set.mem_Icc]
    exact abs_le.mp (abs_le_of_sq_le (by linarith [le_max_left (2 : ℝ) (2 / ε)])
      ((le_add_of_nonneg_left (sq_nonneg _)).trans hw₂_sq_le))

lemma padicNorm_pow_p (p : ℕ) [Fact p.Prime] (n : ℕ) :
    padicNorm p ((p : ℚ) ^ n) = ((p : ℚ)⁻¹) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, padicNorm.mul, ih, padicNorm.padicNorm_p_of_prime]

end Bugeaud08R2H1

private lemma abs_le_of_sq_le {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : |x| ≤ y := by
  nlinarith [sq_abs x, abs_nonneg x]

set_option maxHeartbeats 800000 in
theorem OMA.solution :
    OMA.R_Bugeaud08_problem_10_8_variants_exceptional_set_dimH_zero_R1_H1_R2.H1 := by
  intro p hp δ hδ0 hδ1
  -- Pick `k : ℕ` such that `(p : ℝ) ^ (-k) < δ`
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hp0 : (0 : ℝ) < (p : ℝ) := zero_lt_one.trans hp1
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hδ0 (inv_lt_one_of_one_lt₀ hp1)
  let ε : ℝ := δ * ((p : ℝ)⁻¹) ^ k
  have hε : 0 < ε := by dsimp [ε]; positivity
  let B : ℝ := max 2 (2 / ε)
  let C : Set (Matrix.SpecialLinearGroup (Fin 2) ℝ) :=
    {M | ∀ i j : Fin 2, M.1 i j ∈ Set.Icc (-B) B}
  let Kp : Set (Matrix.SpecialLinearGroup (Fin 2) ℚ_[p]) :=
    {M | ∀ i j : Fin 2, ‖M.1 i j‖ ≤ 1}
  refine ⟨QuotientGroup.mk '' (C ×ˢ Kp), ?_, ?_⟩
  · exact ((Bugeaud08R2H1.isCompact_realBox B).prod (Bugeaud08R2H1.isCompact_padicBox p)).image
      continuous_quotient_mk'
  · intro ξ hξ hNoShort m r hr
    have hrpos : 0 < r := zero_lt_one.trans_le hr
    have havoid : ∀ u v : ℤ, (u ≠ 0 ∨ v ≠ 0) →
        ¬ (|(u : ℝ) / r| < ε ∧ |r * ((p : ℝ) ^ (2 * m) * ξ * (u : ℝ) - (v : ℝ))| < ε) := by
      intro u v huv ⟨h1, h2⟩
      apply hNoShort
      let q : ℚ := ((p : ℤ) ^ (2 * m + k) * u : ℤ)
      let b : ℚ := ((p : ℤ) ^ k * v : ℤ)
      have hpZ : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
      have hqb_ne : q ≠ 0 ∨ b ≠ 0 := by
        rcases huv with hu | hv
        · left
          dsimp [q]
          exact_mod_cast mul_ne_zero (pow_ne_zero _ hpZ) hu
        · right
          dsimp [b]
          exact_mod_cast mul_ne_zero (pow_ne_zero _ hpZ) hv
      have hqLoc : ∃ (a : ℤ) (d : ℕ), q = (a : ℚ) / (p : ℚ) ^ d :=
        ⟨(p : ℤ) ^ (2 * m + k) * u, 0, by simp [q]⟩
      have hbLoc : ∃ (a : ℤ) (d : ℕ), b = (a : ℚ) / (p : ℚ) ^ d :=
        ⟨(p : ℤ) ^ k * v, 0, by simp [b]⟩
      have hp_pow_pos : (0 : ℝ) < (p : ℝ) ^ k := pow_pos hp0 k
      have h1' : |(q : ℝ)| / (r * (p : ℝ) ^ (2 * m)) < δ := by
        have hqR : (q : ℝ) = (p : ℝ) ^ (2 * m) * (p : ℝ) ^ k * (u : ℝ) := by
          dsimp [q]; push_cast; rw [pow_add]
        rw [hqR, abs_mul, abs_mul, abs_of_pos (pow_pos hp0 _), abs_of_pos hp_pow_pos]
        have hEq : (p : ℝ) ^ (2 * m) * (p : ℝ) ^ k * |(u : ℝ)| / (r * (p : ℝ) ^ (2 * m)) =
            (p : ℝ) ^ k * |(u : ℝ) / r| := by
          rw [abs_div, abs_of_pos hrpos]
          field_simp [hrpos.ne', (pow_pos hp0 (2 * m)).ne']
        rw [hEq]
        calc (p : ℝ) ^ k * |(u : ℝ) / r|
            < (p : ℝ) ^ k * (δ * ((p : ℝ)⁻¹) ^ k) := mul_lt_mul_of_pos_left h1 hp_pow_pos
          _ = δ := by rw [inv_pow]; field_simp [hp_pow_pos.ne']
      have h2' : r * |(q : ℝ) * ξ - (b : ℝ)| < δ := by
        have hEq : (q : ℝ) * ξ - (b : ℝ) = (p : ℝ) ^ k * ((p : ℝ) ^ (2 * m) * ξ * (u : ℝ) - (v : ℝ)) := by
          dsimp [q, b]; push_cast; rw [pow_add]; ring
        rw [hEq, abs_mul, abs_of_pos hp_pow_pos]
        have hEq2 : r * ((p : ℝ) ^ k * |(p : ℝ) ^ (2 * m) * ξ * (u : ℝ) - (v : ℝ)|) =
            (p : ℝ) ^ k * |r * ((p : ℝ) ^ (2 * m) * ξ * (u : ℝ) - (v : ℝ))| := by
          rw [abs_mul, abs_of_pos hrpos]; ring
        rw [hEq2]
        calc (p : ℝ) ^ k * |r * ((p : ℝ) ^ (2 * m) * ξ * (u : ℝ) - (v : ℝ))|
            < (p : ℝ) ^ k * (δ * ((p : ℝ)⁻¹) ^ k) := mul_lt_mul_of_pos_left h2 hp_pow_pos
          _ = δ := by rw [inv_pow]; field_simp [hp_pow_pos.ne']
      have h3' : (p : ℝ) ^ (2 * m) * (padicNorm p q : ℝ) < δ := by
        have hpn : (padicNorm p q : ℝ) ≤ ((p : ℝ)⁻¹) ^ (2 * m + k) := by
          have hmul : padicNorm p q = padicNorm p ((p : ℚ) ^ (2 * m + k)) * padicNorm p (u : ℚ) := by
            dsimp [q]; push_cast; exact padicNorm.mul _ _
          have hpow : padicNorm p ((p : ℚ) ^ (2 * m + k)) = ((p : ℚ)⁻¹) ^ (2 * m + k) :=
            Bugeaud08R2H1.padicNorm_pow_p p (2 * m + k)
          have hu1 : padicNorm p (u : ℚ) ≤ 1 := padicNorm.of_int u
          have hle : padicNorm p q ≤ ((p : ℚ)⁻¹) ^ (2 * m + k) := by
            rw [hmul, hpow]
            exact mul_le_of_le_one_right (by positivity) hu1
          have hleR := (Rat.cast_le (K := ℝ)).mpr hle
          simpa using hleR
        calc (p : ℝ) ^ (2 * m) * (padicNorm p q : ℝ)
            ≤ (p : ℝ) ^ (2 * m) * ((p : ℝ)⁻¹) ^ (2 * m + k) :=
              mul_le_mul_of_nonneg_left hpn (pow_nonneg hp0.le _)
          _ = ((p : ℝ)⁻¹) ^ k := by
              rw [pow_add, inv_pow, inv_pow]
              field_simp [(pow_pos hp0 (2 * m)).ne']
          _ < δ := hk
      have h4' : (padicNorm p b : ℝ) < δ := by
        have hpn : (padicNorm p b : ℝ) ≤ ((p : ℝ)⁻¹) ^ k := by
          have hmul : padicNorm p b = padicNorm p ((p : ℚ) ^ k) * padicNorm p (v : ℚ) := by
            dsimp [b]; push_cast; exact padicNorm.mul _ _
          have hpow : padicNorm p ((p : ℚ) ^ k) = ((p : ℚ)⁻¹) ^ k :=
            Bugeaud08R2H1.padicNorm_pow_p p k
          have hv1 : padicNorm p (v : ℚ) ≤ 1 := padicNorm.of_int v
          have hle : padicNorm p b ≤ ((p : ℚ)⁻¹) ^ k := by
            rw [hmul, hpow]
            exact mul_le_of_le_one_right (by positivity) hv1
          have hleR := (Rat.cast_le (K := ℝ)).mpr hle
          simpa using hleR
        exact hpn.trans_lt hk
      exact ⟨m, q, b, r, hqb_ne, hqLoc, hbLoc, hr, h1', h2', h3', h4'⟩
    obtain ⟨γ, hγ⟩ := Bugeaud08R2H1.reduce_sl2 r ((p : ℝ) ^ (2 * m) * ξ) ε hr hε havoid
    -- Build `γ₀ = diag(p^m, p^(-m))` in `SL(2, Localization.Away (p : ℤ))`
    let A := Localization.Away (p : ℤ)
    let pA : A := algebraMap ℤ A (p : ℤ)
    have hpA_unit : IsUnit pA := IsLocalization.Away.algebraMap_isUnit (p : ℤ)
    let uA : Aˣ := hpA_unit.unit ^ m
    let γ₀Mat : Matrix (Fin 2) (Fin 2) A := !![(uA : A), 0; 0, ((uA⁻¹ : Aˣ) : A)]
    have hγ₀det : γ₀Mat.det = 1 := by
      simp [γ₀Mat, Matrix.det_fin_two_of]
    let γ₀ : Matrix.SpecialLinearGroup (Fin 2) A := ⟨γ₀Mat, hγ₀det⟩
    let γLoc : Matrix.SpecialLinearGroup (Fin 2) A :=
      γ₀ * Matrix.SpecialLinearGroup.map (algebraMap ℤ A) γ
    let realEmbedding : A →+* ℝ :=
      IsLocalization.Away.lift (p : ℤ) (g := Int.castRingHom ℝ) (by
        apply isUnit_iff_ne_zero.mpr
        simpa using (show (p : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr hp.out.ne_zero))
    let padicEmbedding : A →+* ℚ_[p] :=
      IsLocalization.Away.lift (p : ℤ) (g := Int.castRingHom ℚ_[p]) (by
        apply isUnit_iff_ne_zero.mpr
        simpa using (show (p : ℚ_[p]) ≠ 0 from Nat.cast_ne_zero.mpr hp.out.ne_zero))
    have hreal_comp : realEmbedding.comp (algebraMap ℤ A) = Int.castRingHom ℝ := by
      ext x; simp [realEmbedding]
    have hpadic_comp : padicEmbedding.comp (algebraMap ℤ A) = Int.castRingHom ℚ_[p] := by
      ext x; simp [padicEmbedding]
    have hreal_uA : realEmbedding (uA : A) = (p : ℝ) ^ m := by
      change realEmbedding ((hpA_unit.unit : A) ^ m) = (p : ℝ) ^ m
      rw [map_pow]
      congr 1
      have : (hpA_unit.unit : A) = algebraMap ℤ A (p : ℤ) := rfl
      rw [this]
      simp [realEmbedding]
    have hreal_uA_inv : realEmbedding ((uA⁻¹ : Aˣ) : A) = ((p : ℝ) ^ m)⁻¹ := by
      have hmul : realEmbedding (uA : A) * realEmbedding ((uA⁻¹ : Aˣ) : A) = 1 := by
        rw [← map_mul, Units.mul_inv, map_one]
      rw [hreal_uA] at hmul
      exact eq_inv_of_mul_eq_one_right hmul
    have hpadic_uA : padicEmbedding (uA : A) = (p : ℚ_[p]) ^ m := by
      change padicEmbedding ((hpA_unit.unit : A) ^ m) = (p : ℚ_[p]) ^ m
      rw [map_pow]
      congr 1
      have : (hpA_unit.unit : A) = algebraMap ℤ A (p : ℤ) := rfl
      rw [this]
      simp [padicEmbedding]
    have hpadic_uA_inv : padicEmbedding ((uA⁻¹ : Aˣ) : A) = ((p : ℚ_[p]) ^ m)⁻¹ := by
      have hmul : padicEmbedding (uA : A) * padicEmbedding ((uA⁻¹ : Aˣ) : A) = 1 := by
        rw [← map_mul, Units.mul_inv, map_one]
      rw [hpadic_uA] at hmul
      exact eq_inv_of_mul_eq_one_right hmul
    -- Construct the coset representative `(MR, Mp) ∈ C ×ˢ Kp`
    let hMat : Matrix (Fin 2) (Fin 2) ℝ := !![r⁻¹, 0; r * ((p : ℝ) ^ (2 * m) * ξ), r]
    have hhdet : hMat.det = 1 := by
      simp [hMat, Matrix.det_fin_two_of, hrpos.ne']
    let MR : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
      ⟨hMat, hhdet⟩ * Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ
    let Mp : Matrix.SpecialLinearGroup (Fin 2) ℚ_[p] :=
      Matrix.SpecialLinearGroup.map (Int.castRingHom ℚ_[p]) γ
    have hMR : MR ∈ C := by
      intro i j
      exact hγ i j
    have hMp : Mp ∈ Kp := by
      intro i j
      change ‖(γ.1 i j : ℚ_[p])‖ ≤ 1
      exact Padic.norm_int_le_one (γ.1 i j)
    refine ⟨(MR, Mp), ⟨hMR, hMp⟩, ?_⟩
    symm
    apply QuotientGroup.eq.mpr
    refine ⟨γLoc, ?_⟩
    apply Prod.ext
    · -- Real component: `g_∞⁻¹ * MR = map realEmbedding γLoc`, i.e., `g_∞ * map realEmbedding γLoc = MR`
      simp only [Prod.fst_mul, Prod.fst_inv, MonoidHom.prod_apply]
      rw [eq_inv_mul_iff_mul_eq]
      have hpm : (p : ℝ) ^ m ≠ 0 := (pow_pos hp0 m).ne'
      have h2m : (p : ℝ) ^ (2 * m) = (p : ℝ) ^ m * (p : ℝ) ^ m := by
        rw [two_mul, pow_add]
      have hmapγ : Matrix.SpecialLinearGroup.map realEmbedding
          (Matrix.SpecialLinearGroup.map (algebraMap ℤ A) γ) =
          Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ := by
        apply Subtype.ext
        ext a b
        exact RingHom.congr_fun hreal_comp (γ.1 a b)
      have hmul_loc : Matrix.SpecialLinearGroup.map realEmbedding γLoc =
          Matrix.SpecialLinearGroup.map realEmbedding γ₀ *
          Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ := by
        rw [map_mul, hmapγ]
      rw [hmul_loc, ← mul_assoc]
      congr 1
      apply Subtype.ext
      ext a b
      simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.map_apply_coe,
        Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases a <;> fin_cases b <;>
        simp [Matrix.SpecialLinearGroup.diag2, Matrix.SpecialLinearGroup.diag2n,
          Matrix.SpecialLinearGroup.transvection, Matrix.transvection,
          γ₀, γ₀Mat, hMat, hreal_uA, hreal_uA_inv, h2m] <;>
        field_simp [hrpos.ne', hpm]
    · -- `p`-adic component: `g_p⁻¹ * Mp = map padicEmbedding γLoc`, i.e., `g_p * map padicEmbedding γLoc = Mp`
      simp only [Prod.snd_mul, Prod.snd_inv, MonoidHom.prod_apply]
      rw [eq_inv_mul_iff_mul_eq]
      have hpQ : (p : ℚ_[p]) ^ m ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr hp.out.ne_zero)
      have hmapγ : Matrix.SpecialLinearGroup.map padicEmbedding
          (Matrix.SpecialLinearGroup.map (algebraMap ℤ A) γ) = Mp := by
        apply Subtype.ext
        ext a b
        exact RingHom.congr_fun hpadic_comp (γ.1 a b)
      have hmul_loc : Matrix.SpecialLinearGroup.map padicEmbedding γLoc =
          Matrix.SpecialLinearGroup.map padicEmbedding γ₀ * Mp := by
        rw [map_mul, hmapγ]
      rw [hmul_loc, ← mul_assoc]
      have hid : Matrix.SpecialLinearGroup.diag2 ((p : ℚ_[p]) ^ m)⁻¹ (inv_ne_zero hpQ) *
          Matrix.SpecialLinearGroup.map padicEmbedding γ₀ = 1 := by
        apply Subtype.ext
        ext a b
        simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one,
          Matrix.SpecialLinearGroup.map_apply_coe, Matrix.mul_apply, Fin.sum_univ_two]
        fin_cases a <;> fin_cases b <;>
          simp [Matrix.SpecialLinearGroup.diag2, Matrix.SpecialLinearGroup.diag2n,
            γ₀, γ₀Mat, hpadic_uA, hpadic_uA_inv, hpQ]
      rw [hid, one_mul]
