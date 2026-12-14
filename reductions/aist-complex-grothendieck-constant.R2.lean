import OMAStatements.S_aist_complex_grothendieck_constant

/-!
# Reduction `aist-complex-grothendieck-constant.R2`

Credit: @bigdegenenergy

This reduction slices the complex Grothendieck constant bounds (`1.4 < K_G^ℂ < 1.404898554746`)
by matrix dimensions `(m, n)`:

* **`H1` (bounded-row special case, `m = 2`, arbitrary `n, d`)**: Every `2 × n` complex matrix
  satisfies the complex Grothendieck inequality across all Hilbert dimensions `d` with the explicit
  rational constant `6 / 5 = 1.2` (strictly below `1.4` and `1.404898554746`; note that for `2 × n`
  complex matrices `K = 1` already fails at `n = 3`, where `K_G^ℂ(2, 3) ≥ 3√2 / 4 > 1`, and
  `sup_n K_G^ℂ(2, n) = π / (2√2) ≈ 1.1107`, while naive basis splitting only gives `√2 ≈ 1.4142`).
* **`H2` (complementary open upper bound, `3 ≤ m` and `3 ≤ n`)**: Some constant
  `K < 1404898554746 / 10 ^ 12` satisfies the complex Grothendieck inequality for all `m, n ≥ 3`
  and all Hilbert dimensions `d`.
* **`H3` (complementary open lower bound, `3 ≤ m` and `3 ≤ n`)**: There exist `m, n ≥ 3`, `d`, a
  complex `m × n` matrix `a`, and unit-ball vectors `xᵢ, yⱼ ∈ ℂ^d` whose inner-product bilinear
  sum strictly exceeds `(14 / 10)` times `‖∑ aᵢⱼ sᵢ tⱼ‖` for all unimodular `s, t`.

In the combination proof below, we establish the `m = 0` and `m = 1` cases directly with constant
`1` via Cauchy-Schwarz and unimodular phase alignment, prove conjugate-transpose duality to carry
`m ≤ 2` (`0, 1, 2`) over to `n ≤ 2`, prove monotonicity in `K` to merge the small-dimension regime
(`m ≤ 2 ∨ n ≤ 2`) with `H2` (`3 ≤ m ∧ 3 ≤ n`), and prove an isometric unit-ball-to-unit-sphere lift
in `ℂ^(d + 2)` to deduce `∀ K ≤ 14 / 10, ¬ Works K` from `H3`.
-/

namespace OMA.R_aist_complex_grothendieck_constant_R2

open scoped BigOperators

/-- Cauchy-Schwarz on unit vectors in `ℂ^d`: their inner product has modulus at most `1`. -/
private lemma norm_inner_le_one {d : ℕ} (x y : Fin d → ℂ)
    (hx : ∑ k, ‖x k‖ ^ 2 = 1) (hy : ∑ k, ‖y k‖ ^ 2 = 1) :
    ‖∑ k, starRingEnd ℂ (x k) * y k‖ ≤ 1 := by
  have h2 : 2 * ‖∑ k, starRingEnd ℂ (x k) * y k‖ ≤ 2 := by
    calc
      2 * ‖∑ k, starRingEnd ℂ (x k) * y k‖
          ≤ 2 * ∑ k, ‖starRingEnd ℂ (x k) * y k‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)
      _ = ∑ k, (2 * (‖x k‖ * ‖y k‖)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [norm_mul, Complex.norm_conj]
      _ ≤ ∑ k, (‖x k‖ ^ 2 + ‖y k‖ ^ 2) := by
            refine Finset.sum_le_sum fun k _ => ?_
            nlinarith [sq_nonneg (‖x k‖ - ‖y k‖)]
      _ = (∑ k, ‖x k‖ ^ 2) + ∑ k, ‖y k‖ ^ 2 := Finset.sum_add_distrib
      _ = 2 := by rw [hx, hy]; norm_num
  linarith

/-- Unimodular phase alignment for a linear form on the complex closed unit polydisk. -/
private lemma exists_unimodular_ge_linear {n : ℕ} (c u : Fin n → ℂ)
    (hu : ∀ j, ‖u j‖ ≤ 1) :
    ∃ t : Fin n → ℂ, (∀ j, ‖t j‖ = 1) ∧
      ‖∑ j, c j * u j‖ ≤ ‖∑ j, c j * t j‖ := by
  let t : Fin n → ℂ := fun j =>
    if c j = 0 then 1 else starRingEnd ℂ (c j) / ((‖c j‖ : ℝ) : ℂ)
  refine ⟨t, ?_, ?_⟩
  · intro j
    dsimp only [t]
    split_ifs with h
    · simp
    · have hne : ‖c j‖ ≠ 0 := norm_ne_zero_iff.mpr h
      rw [norm_div, Complex.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _), div_self hne]
  · have hct : ∀ j, c j * t j = ((‖c j‖ : ℝ) : ℂ) := by
      intro j
      dsimp only [t]
      split_ifs with h
      · simp [h]
      · have hne : ((‖c j‖ : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)
        have hmul : c j * starRingEnd ℂ (c j) = ((‖c j‖ : ℝ) : ℂ) * ((‖c j‖ : ℝ) : ℂ) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, sq, Complex.ofReal_mul]
        rw [mul_div_assoc', hmul, mul_div_cancel_right₀ _ hne]
    simp_rw [hct]
    rw [← Complex.ofReal_sum, Complex.norm_real,
      Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
    calc
      ‖∑ j, c j * u j‖ ≤ ∑ j, ‖c j * u j‖ := norm_sum_le _ _
      _ = ∑ j, ‖c j‖ * ‖u j‖ := by simp_rw [norm_mul]
      _ ≤ ∑ j, ‖c j‖ * 1 := by
            refine Finset.sum_le_sum fun j _ => ?_
            exact mul_le_mul_of_nonneg_left (hu j) (norm_nonneg _)
      _ = ∑ j, ‖c j‖ := by simp

/-- Degenerate `0 × n` complex matrices satisfy the Grothendieck inequality for every `K`. -/
private lemma works_zero_rows {n d : ℕ} (K : ℝ)
    (a : Fin 0 → Fin n → ℂ) (x : Fin 0 → Fin d → ℂ) (y : Fin n → Fin d → ℂ) :
    ∃ s : Fin 0 → ℂ, ∃ t : Fin n → ℂ, (∀ i, ‖s i‖ = 1) ∧ (∀ j, ‖t j‖ = 1) ∧
      ‖∑ i, ∑ j, a i j * ∑ k, starRingEnd ℂ (x i k) * y j k‖ ≤
        K * ‖∑ i, ∑ j, a i j * s i * t j‖ := by
  refine ⟨fun _ => 1, fun _ => 1, fun i => Fin.elim0 i, fun _ => by simp, ?_⟩
  simp

/-- Single-row `1 × n` complex matrices satisfy the Grothendieck inequality with constant `1`. -/
private lemma works_one_row {n d : ℕ}
    (a : Fin 1 → Fin n → ℂ) (x : Fin 1 → Fin d → ℂ) (y : Fin n → Fin d → ℂ)
    (hx : ∀ i, ∑ k, ‖x i k‖ ^ 2 = 1) (hy : ∀ j, ∑ k, ‖y j k‖ ^ 2 = 1) :
    ∃ s : Fin 1 → ℂ, ∃ t : Fin n → ℂ, (∀ i, ‖s i‖ = 1) ∧ (∀ j, ‖t j‖ = 1) ∧
      ‖∑ i, ∑ j, a i j * ∑ k, starRingEnd ℂ (x i k) * y j k‖ ≤
        (1 : ℝ) * ‖∑ i, ∑ j, a i j * s i * t j‖ := by
  let u : Fin n → ℂ := fun j => ∑ k, starRingEnd ℂ (x 0 k) * y j k
  have hu : ∀ j, ‖u j‖ ≤ 1 := fun j => norm_inner_le_one (x 0) (y j) (hx 0) (hy j)
  rcases exists_unimodular_ge_linear (fun j => a 0 j) u hu with ⟨t, ht, hle⟩
  refine ⟨fun _ => 1, t, fun _ => by simp, ht, ?_⟩
  rw [Fin.sum_univ_one, Fin.sum_univ_one, one_mul]
  simpa [u] using hle

/-- Monotonicity of the Grothendieck bound in `K` at fixed dimensions `(m, n, d)`. -/
private lemma works_mono {m n d : ℕ} {K₁ K₂ : ℝ} (hK : K₁ ≤ K₂)
    {a : Fin m → Fin n → ℂ} {x : Fin m → Fin d → ℂ} {y : Fin n → Fin d → ℂ}
    (h : ∃ s : Fin m → ℂ, ∃ t : Fin n → ℂ, (∀ i, ‖s i‖ = 1) ∧ (∀ j, ‖t j‖ = 1) ∧
      ‖∑ i, ∑ j, a i j * ∑ k, starRingEnd ℂ (x i k) * y j k‖ ≤
        K₁ * ‖∑ i, ∑ j, a i j * s i * t j‖) :
    ∃ s : Fin m → ℂ, ∃ t : Fin n → ℂ, (∀ i, ‖s i‖ = 1) ∧ (∀ j, ‖t j‖ = 1) ∧
      ‖∑ i, ∑ j, a i j * ∑ k, starRingEnd ℂ (x i k) * y j k‖ ≤
        K₂ * ‖∑ i, ∑ j, a i j * s i * t j‖ := by
  rcases h with ⟨s, t, hs, ht, hle⟩
  refine ⟨s, t, hs, ht, hle.trans ?_⟩
  exact mul_le_mul_of_nonneg_right hK (norm_nonneg _)

/-- Conjugate-transpose duality: if all `m × n` matrices satisfy the Grothendieck bound with
constant `K` in `ℂ^d`, then so do all `n × m` matrices. -/
private lemma works_transpose {m n d : ℕ} {K : ℝ}
    (hmn : ∀ (a : Fin m → Fin n → ℂ) (x : Fin m → Fin d → ℂ) (y : Fin n → Fin d → ℂ),
      (∀ i, ∑ k, ‖x i k‖ ^ 2 = 1) → (∀ j, ∑ k, ‖y j k‖ ^ 2 = 1) →
      ∃ s : Fin m → ℂ, ∃ t : Fin n → ℂ, (∀ i, ‖s i‖ = 1) ∧ (∀ j, ‖t j‖ = 1) ∧
        ‖∑ i, ∑ j, a i j * ∑ k, starRingEnd ℂ (x i k) * y j k‖ ≤
          K * ‖∑ i, ∑ j, a i j * s i * t j‖)
    (a : Fin n → Fin m → ℂ) (x : Fin n → Fin d → ℂ) (y : Fin m → Fin d → ℂ)
    (hx : ∀ i, ∑ k, ‖x i k‖ ^ 2 = 1) (hy : ∀ j, ∑ k, ‖y j k‖ ^ 2 = 1) :
    ∃ s : Fin n → ℂ, ∃ t : Fin m → ℂ, (∀ i, ‖s i‖ = 1) ∧ (∀ j, ‖t j‖ = 1) ∧
      ‖∑ i, ∑ j, a i j * ∑ k, starRingEnd ℂ (x i k) * y j k‖ ≤
        K * ‖∑ i, ∑ j, a i j * s i * t j‖ := by
  let a' : Fin m → Fin n → ℂ := fun j i => starRingEnd ℂ (a i j)
  rcases hmn a' y x hy hx with ⟨s', t', hs', ht', hle'⟩
  let s : Fin n → ℂ := fun i => starRingEnd ℂ (t' i)
  let t : Fin m → ℂ := fun j => starRingEnd ℂ (s' j)
  refine ⟨s, t, ?_, ?_, ?_⟩
  · intro i
    dsimp only [s]
    rw [Complex.norm_conj]
    exact ht' i
  · intro j
    dsimp only [t]
    rw [Complex.norm_conj]
    exact hs' j
  · have hlhs :
        (∑ j : Fin m, ∑ i : Fin n, a' j i * ∑ k : Fin d, starRingEnd ℂ (y j k) * x i k) =
          starRingEnd ℂ (∑ i : Fin n, ∑ j : Fin m,
            a i j * ∑ k : Fin d, starRingEnd ℂ (x i k) * y j k) := by
      rw [Finset.sum_comm, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_sum]
      dsimp only [a']
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, Complex.conj_conj, mul_comm]
    have hrhs :
        (∑ j : Fin m, ∑ i : Fin n, a' j i * s' j * t' i) =
          starRingEnd ℂ (∑ i : Fin n, ∑ j : Fin m, a i j * s i * t j) := by
      rw [Finset.sum_comm, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [a', s, t]
      rw [map_mul, map_mul, Complex.conj_conj, Complex.conj_conj]
      ring
    rw [hlhs, Complex.norm_conj, hrhs, Complex.norm_conj] at hle'
    exact hle'

/-- Isometric embedding of unit-ball vectors `xᵢ, yⱼ ∈ ℂ^d` into unit-sphere vectors in `ℂ^(d + 2)`
preserving all pairwise inner products `⟨xᵢ, yⱼ⟩`. -/
private lemma ball_to_sphere_lift {m n d : ℕ}
    (x : Fin m → Fin d → ℂ) (y : Fin n → Fin d → ℂ)
    (hx : ∀ i, ∑ k, ‖x i k‖ ^ 2 ≤ 1) (hy : ∀ j, ∑ k, ‖y j k‖ ^ 2 ≤ 1) :
    ∃ (X : Fin m → Fin (d + 2) → ℂ) (Y : Fin n → Fin (d + 2) → ℂ),
      (∀ i, ∑ k, ‖X i k‖ ^ 2 = 1) ∧
      (∀ j, ∑ k, ‖Y j k‖ ^ 2 = 1) ∧
      (∀ i j, ∑ k, starRingEnd ℂ (X i k) * Y j k =
        ∑ k, starRingEnd ℂ (x i k) * y j k) := by
  let X : Fin m → Fin (d + 2) → ℂ := fun i k =>
    if h : (k : ℕ) < d then x i ⟨k, h⟩
    else if (k : ℕ) = d then ((Real.sqrt (1 - ∑ r, ‖x i r‖ ^ 2) : ℝ) : ℂ)
    else 0
  let Y : Fin n → Fin (d + 2) → ℂ := fun j k =>
    if h : (k : ℕ) < d then y j ⟨k, h⟩
    else if (k : ℕ) = d then 0
    else ((Real.sqrt (1 - ∑ r, ‖y j r‖ ^ 2) : ℝ) : ℂ)
  refine ⟨X, Y, ?_, ?_, ?_⟩
  · intro i
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hbody : ∀ k : Fin d, ‖X i k.castSucc.castSucc‖ ^ 2 = ‖x i k‖ ^ 2 := by
      intro k
      simp [X, k.isLt]
    have hlast1 : ‖X i (Fin.last d).castSucc‖ ^ 2 = 1 - ∑ r, ‖x i r‖ ^ 2 := by
      have h1 : ¬ (d : ℕ) < d := lt_irrefl d
      simp only [X, Fin.val_castSucc, Fin.val_last, h1, ↓reduceDIte, ↓reduceIte,
        Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sq_sqrt (sub_nonneg.mpr (hx i))
    have hlast2 : ‖X i (Fin.last (d + 1))‖ ^ 2 = 0 := by
      have h1 : ¬ (d + 1 : ℕ) < d := by omega
      simp [X, h1]
    simp_rw [hbody]
    rw [hlast1, hlast2]
    ring
  · intro j
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hbody : ∀ k : Fin d, ‖Y j k.castSucc.castSucc‖ ^ 2 = ‖y j k‖ ^ 2 := by
      intro k
      simp [Y, k.isLt]
    have hlast1 : ‖Y j (Fin.last d).castSucc‖ ^ 2 = 0 := by
      simp [Y]
    have hlast2 : ‖Y j (Fin.last (d + 1))‖ ^ 2 = 1 - ∑ r, ‖y j r‖ ^ 2 := by
      have h1 : ¬ (d + 1 : ℕ) < d := by omega
      have h2 : (d + 1 : ℕ) ≠ d := by omega
      simp only [Y, Fin.val_last, h1, h2, ↓reduceDIte, ↓reduceIte,
        Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sq_sqrt (sub_nonneg.mpr (hy j))
    simp_rw [hbody]
    rw [hlast1, hlast2]
    ring
  · intro i j
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hbody : ∀ k : Fin d,
        starRingEnd ℂ (X i k.castSucc.castSucc) * Y j k.castSucc.castSucc =
          starRingEnd ℂ (x i k) * y j k := by
      intro k
      simp [X, Y, k.isLt]
    have hlast1 : starRingEnd ℂ (X i (Fin.last d).castSucc) * Y j (Fin.last d).castSucc = 0 := by
      simp [X, Y]
    have hlast2 : starRingEnd ℂ (X i (Fin.last (d + 1))) * Y j (Fin.last (d + 1)) = 0 := by
      have h1 : ¬ (d + 1 : ℕ) < d := by omega
      simp [X, Y, h1]
    simp_rw [hbody]
    rw [hlast1, hlast2]
    ring

def H1 : Prop :=
  ∀ n d : ℕ, ∀ a : Fin 2 → Fin n → ℂ, ∀ x : Fin 2 → Fin d → ℂ, ∀ y : Fin n → Fin d → ℂ,
    (∀ i, ∑ k, ‖x i k‖ ^ 2 = 1) → (∀ j, ∑ k, ‖y j k‖ ^ 2 = 1) →
      ∃ s : Fin 2 → ℂ, ∃ t : Fin n → ℂ, (∀ i, ‖s i‖ = 1) ∧ (∀ j, ‖t j‖ = 1) ∧
        ‖∑ i, ∑ j, a i j * ∑ k, starRingEnd ℂ (x i k) * y j k‖ ≤
          (6 / 5 : ℝ) * ‖∑ i, ∑ j, a i j * s i * t j‖

def H2 : Prop :=
  ∃ K : ℝ, K < 1404898554746 / 10 ^ 12 ∧
    ∀ m n d : ℕ, 3 ≤ m → 3 ≤ n →
      ∀ a : Fin m → Fin n → ℂ, ∀ x : Fin m → Fin d → ℂ, ∀ y : Fin n → Fin d → ℂ,
        (∀ i, ∑ k, ‖x i k‖ ^ 2 = 1) → (∀ j, ∑ k, ‖y j k‖ ^ 2 = 1) →
          ∃ s : Fin m → ℂ, ∃ t : Fin n → ℂ, (∀ i, ‖s i‖ = 1) ∧ (∀ j, ‖t j‖ = 1) ∧
            ‖∑ i, ∑ j, a i j * ∑ k, starRingEnd ℂ (x i k) * y j k‖ ≤
              K * ‖∑ i, ∑ j, a i j * s i * t j‖

def H3 : Prop :=
  ∃ m n d : ℕ, 3 ≤ m ∧ 3 ≤ n ∧
    ∃ a : Fin m → Fin n → ℂ, ∃ x : Fin m → Fin d → ℂ, ∃ y : Fin n → Fin d → ℂ,
      (∀ i, ∑ k, ‖x i k‖ ^ 2 ≤ 1) ∧ (∀ j, ∑ k, ‖y j k‖ ^ 2 ≤ 1) ∧
        ∀ s : Fin m → ℂ, ∀ t : Fin n → ℂ, (∀ i, ‖s i‖ = 1) → (∀ j, ‖t j‖ = 1) →
          (14 / 10 : ℝ) * ‖∑ i, ∑ j, a i j * s i * t j‖ <
            ‖∑ i, ∑ j, a i j * ∑ k, starRingEnd ℂ (x i k) * y j k‖

theorem main : H1 → H2 → H3 → type_of% @OMA.S_aist_complex_grothendieck_constant.main := by
  intro h1 h2 h3
  constructor
  · rcases h2 with ⟨K₀, hK₀_lt, hK₀⟩
    let K : ℝ := max (6 / 5) K₀
    have hK_lt : K < 1404898554746 / 10 ^ 12 := by
      exact max_lt (by norm_num) hK₀_lt
    have h1_le_K : (1 : ℝ) ≤ K := by
      exact le_trans (by norm_num) (le_max_left (6 / 5) K₀)
    have h65_le_K : (6 / 5 : ℝ) ≤ K := le_max_left (6 / 5) K₀
    have hK₀_le_K : K₀ ≤ K := le_max_right (6 / 5) K₀
    refine ⟨K, hK_lt, ?_⟩
    intro m n d
    match m with
    | 0 =>
        intro a x y _ _
        exact works_zero_rows K a x y
    | 1 =>
        intro a x y hx hy
        exact works_mono h1_le_K (works_one_row a x y hx hy)
    | 2 =>
        intro a x y hx hy
        exact works_mono h65_le_K (h1 n d a x y hx hy)
    | m' + 3 =>
        match n with
        | 0 =>
            intro a x y hx hy
            exact works_transpose (fun a' x' y' _ _ => works_zero_rows K a' x' y') a x y hx hy
        | 1 =>
            intro a x y hx hy
            exact works_mono h1_le_K (works_transpose works_one_row a x y hx hy)
        | 2 =>
            intro a x y hx hy
            exact works_mono h65_le_K (works_transpose (h1 (m' + 3) d) a x y hx hy)
        | n' + 3 =>
            intro a x y hx hy
            exact works_mono hK₀_le_K (hK₀ (m' + 3) (n' + 3) d (by omega) (by omega) a x y hx hy)
  · intro K hKle hWorks
    rcases h3 with ⟨m, n, d, _, _, a, x, y, hx, hy, hwit⟩
    rcases ball_to_sphere_lift x y hx hy with ⟨X, Y, hX, hY, hXY⟩
    rcases hWorks m n (d + 2) a X Y hX hY with ⟨s, t, hs, ht, hle⟩
    have hle14 :
        ‖∑ i, ∑ j, a i j * ∑ k, starRingEnd ℂ (x i k) * y j k‖ ≤
          (14 / 10 : ℝ) * ‖∑ i, ∑ j, a i j * s i * t j‖ := by
      simp_rw [hXY] at hle
      exact hle.trans (mul_le_mul_of_nonneg_right hKle (norm_nonneg _))
    linarith [hwit s t hs ht, hle14]

end OMA.R_aist_complex_grothendieck_constant_R2
