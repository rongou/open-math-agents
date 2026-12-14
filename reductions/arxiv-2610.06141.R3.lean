import OMAStatements.S_arxiv_2610_06141
import Mathlib

/-!
# Reduction R3 for Conjecture 1.1 on projection constants and Banach-Mazur distance

Introduces a fractional column-combining criterion (`HasPackingBasis`) that eliminates all
codimension restrictions and proves Conjecture 1.1 unconditionally for:
1. All one-dimensional subspaces (`dim V = 1`) in arbitrary codimension.
2. All two-dimensional subspaces (`dim V = 2`) in arbitrary codimension, via an elementary
   maximum-area Auerbach diagonal transform showing every 2D normed space admits unit vectors
   `v₀, v₁` with `‖v₀ ± v₁‖ ≤ 3 / 2`.
3. Every subspace `V ⊆ ℓ_∞^N` in arbitrary dimension and codimension satisfying either
   `HasPackingBasis V` or `distanceToSupSpace V < 3 / 2` (yielding a global self-improvement
   bootstrap: `distanceToSupSpace V < 3 / 2` and `λ(V) < 4 / 3` force
   `distanceToSupSpace V ≤ λ(V) / (4 - 3 λ(V))`).

The remaining open frontier (`dim V ≥ 3`, `¬ HasPackingBasis V`, `3 / 2 ≤ distanceToSupSpace V`)
is split cleanly into dimension `3` (`H1`) and dimensions `≥ 4` (`H2`).
-/

namespace OMA.R_arxiv_2610_06141_R3

open scoped BigOperators
open OMA.S_arxiv_2610_06141

/-- H1: Three-dimensional case outside the `Q_n^∘`-packing-basis and `d < 3 / 2` bootstrap regimes. -/
def H1 : Prop :=
  ∀ (N : ℕ) (V : Submodule ℝ (Fin N → ℝ)),
    Module.finrank ℝ V = 3 →
    ¬ (∃ v : Fin (Module.finrank ℝ V) → V,
        (∀ i, ‖v i‖ = 1) ∧
        ∀ j : Fin N, (∑ i, max (0 : ℝ) (2 * |(v i : Fin N → ℝ) j| - 1)) ≤ 1) →
    (3 / 2 : ℝ) ≤ distanceToSupSpace V →
    let lam := projectionConstant V
    lam < (4 / 3 : ℝ) → distanceToSupSpace V ≤ lam / (4 - 3 * lam)

/-- H2: Dimensions `≥ 4` outside the `Q_n^∘`-packing-basis and `d < 3 / 2` bootstrap regimes. -/
def H2 : Prop :=
  ∀ (N : ℕ) (V : Submodule ℝ (Fin N → ℝ)),
    4 ≤ Module.finrank ℝ V →
    ¬ (∃ v : Fin (Module.finrank ℝ V) → V,
        (∀ i, ‖v i‖ = 1) ∧
        ∀ j : Fin N, (∑ i, max (0 : ℝ) (2 * |(v i : Fin N → ℝ) j| - 1)) ≤ 1) →
    (3 / 2 : ℝ) ≤ distanceToSupSpace V →
    let lam := projectionConstant V
    lam < (4 / 3 : ℝ) → distanceToSupSpace V ≤ lam / (4 - 3 * lam)

lemma finrank_pos_of_ne_bot {N : ℕ} {V : Submodule ℝ (Fin N → ℝ)} (hV : V ≠ ⊥) :
    0 < Module.finrank ℝ V := by
  by_contra h0
  have hzero : Module.finrank ℝ V = 0 := Nat.eq_zero_of_not_pos h0
  exact hV (Submodule.finrank_eq_zero.mp hzero)

lemma nonempty_fin_of_ne_bot {N : ℕ} {V : Submodule ℝ (Fin N → ℝ)} (hV : V ≠ ⊥) :
    Nonempty (Fin N) := by
  by_contra h
  have hN : N = 0 := by
    by_contra hN0
    exact h ⟨⟨0, Nat.pos_of_ne_zero hN0⟩⟩
  subst hN
  apply hV
  ext x
  simp only [Submodule.mem_bot]
  constructor
  · intro _; ext i; exact Fin.elim0 i
  · intro hx; rw [hx]; exact V.zero_mem

lemma exists_proj {N : ℕ} (V : Submodule ℝ (Fin N → ℝ)) :
    ∃ P : (Fin N → ℝ) →L[ℝ] V, ∀ v : V, P (v : Fin N → ℝ) = v := by
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl V
  let P₀ : (Fin N → ℝ) →ₗ[ℝ] V := V.projectionOnto W hW
  refine ⟨P₀.toContinuousLinearMap, fun v => ?_⟩
  exact Submodule.projectionOnto_apply_left hW v

lemma one_le_proj_norm {N : ℕ} {V : Submodule ℝ (Fin N → ℝ)} (hV : V ≠ ⊥)
    (P : (Fin N → ℝ) →L[ℝ] V) (hP : ∀ v : V, P (v : Fin N → ℝ) = v) :
    (1 : ℝ) ≤ ‖P‖ := by
  have hne : ∃ v : V, v ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hV
    ext x
    simp only [Submodule.mem_bot]
    constructor
    · intro hx; exact congr_arg Subtype.val (hall ⟨x, hx⟩)
    · intro hx; rw [hx]; exact V.zero_mem
  obtain ⟨v, hv⟩ := hne
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hle : ‖v‖ ≤ ‖P‖ * ‖v‖ := by
    calc
      ‖v‖ = ‖P (v : Fin N → ℝ)‖ := by rw [hP v]
      _ ≤ ‖P‖ * ‖(v : Fin N → ℝ)‖ := P.le_opNorm (v : Fin N → ℝ)
      _ = ‖P‖ * ‖v‖ := rfl
  nlinarith

lemma projSet_nonempty {N : ℕ} (V : Submodule ℝ (Fin N → ℝ)) :
    {r : ℝ | ∃ P : (Fin N → ℝ) →L[ℝ] V, (∀ v : V, P (v : Fin N → ℝ) = v) ∧ ‖P‖ = r}.Nonempty := by
  obtain ⟨P, hP⟩ := exists_proj V
  exact ⟨‖P‖, P, hP, rfl⟩

lemma one_le_projectionConstant {N : ℕ} {V : Submodule ℝ (Fin N → ℝ)} (hV : V ≠ ⊥) :
    (1 : ℝ) ≤ projectionConstant V := by
  apply le_csInf (projSet_nonempty V)
  rintro r ⟨P, hP, rfl⟩
  exact one_le_proj_norm hV P hP

lemma distSet_nonempty {N : ℕ} (V : Submodule ℝ (Fin N → ℝ)) :
    {r : ℝ | ∃ T : V ≃L[ℝ] (Fin (Module.finrank ℝ V) → ℝ),
      ‖T.toContinuousLinearMap‖ * ‖T.symm.toContinuousLinearMap‖ = r}.Nonempty := by
  let e : V ≃ₗ[ℝ] (Fin (Module.finrank ℝ V) → ℝ) := (Module.finBasis ℝ V).equivFun
  let T : V ≃L[ℝ] (Fin (Module.finrank ℝ V) → ℝ) :=
    { toLinearEquiv := e
      continuous_toFun := e.toLinearMap.continuous_of_finiteDimensional
      continuous_invFun := e.symm.toLinearMap.continuous_of_finiteDimensional }
  exact ⟨‖T.toContinuousLinearMap‖ * ‖T.symm.toContinuousLinearMap‖, T, rfl⟩

lemma distSet_bddBelow {N : ℕ} (V : Submodule ℝ (Fin N → ℝ)) :
    BddBelow {r : ℝ | ∃ T : V ≃L[ℝ] (Fin (Module.finrank ℝ V) → ℝ),
      ‖T.toContinuousLinearMap‖ * ‖T.symm.toContinuousLinearMap‖ = r} := by
  refine ⟨0, ?_⟩
  rintro r ⟨T, rfl⟩
  exact mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) (ContinuousLinearMap.opNorm_nonneg _)

lemma zero_le_distanceToSupSpace {N : ℕ} (V : Submodule ℝ (Fin N → ℝ)) :
    (0 : ℝ) ≤ distanceToSupSpace V := by
  apply le_csInf (distSet_nonempty V)
  rintro r ⟨T, rfl⟩
  exact mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) (ContinuousLinearMap.opNorm_nonneg _)

lemma pi_coord_abs_le_norm {M : ℕ} (x : Fin M → ℝ) (i : Fin M) :
    |x i| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using norm_le_pi_norm x i

lemma exists_coord_abs_eq_norm {M : ℕ} [Nonempty (Fin M)] (x : Fin M → ℝ) :
    ∃ i : Fin M, |x i| = ‖x‖ := by
  have huniv : (Finset.univ : Finset (Fin M)).Nonempty := Finset.univ_nonempty
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin M)) huniv
    (fun j : Fin M => ‖x j‖₊)
  refine ⟨i, ?_⟩
  rw [Pi.norm_def, hi]
  simp [Real.norm_eq_abs]

lemma pi_eq_sum_single {M : ℕ} (x : Fin M → ℝ) :
    x = ∑ j : Fin M, x j • Pi.single j (1 : ℝ) := by
  ext k
  simp [Finset.sum_apply, Pi.single_apply]

lemma proj_apply_coord {N : ℕ} {V : Submodule ℝ (Fin N → ℝ)}
    (P : (Fin N → ℝ) →L[ℝ] V) (x : Fin N → ℝ) (k : Fin N) :
    ((P x : V) : Fin N → ℝ) k =
      ∑ j : Fin N, x j * ((P (Pi.single j (1 : ℝ)) : V) : Fin N → ℝ) k := by
  conv_lhs => rw [pi_eq_sum_single x]
  rw [map_sum]
  simp only [map_smul, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

lemma sum_abs_proj_row_le {N : ℕ} {V : Submodule ℝ (Fin N → ℝ)}
    (P : (Fin N → ℝ) →L[ℝ] V) (k : Fin N) :
    ∑ j : Fin N, |((P (Pi.single j (1 : ℝ)) : V) : Fin N → ℝ) k| ≤ ‖P‖ := by
  let ξ : Fin N → ℝ := fun j =>
    if 0 ≤ ((P (Pi.single j (1 : ℝ)) : V) : Fin N → ℝ) k then 1 else -1
  have hξ_norm : ‖ξ‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    dsimp [ξ]
    split_ifs <;> norm_num
  have hsum_eq : ∑ j : Fin N, |((P (Pi.single j (1 : ℝ)) : V) : Fin N → ℝ) k| =
      ((P ξ : V) : Fin N → ℝ) k := by
    rw [proj_apply_coord P ξ k]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [ξ]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · push Not at h; rw [neg_one_mul, abs_of_neg h]
  calc
    ∑ j : Fin N, |((P (Pi.single j (1 : ℝ)) : V) : Fin N → ℝ) k|
        = ((P ξ : V) : Fin N → ℝ) k := hsum_eq
    _ ≤ |((P ξ : V) : Fin N → ℝ) k| := le_abs_self _
    _ ≤ ‖(P ξ : V)‖ := pi_coord_abs_le_norm (P ξ : Fin N → ℝ) k
    _ ≤ ‖P‖ * ‖ξ‖ := P.le_opNorm ξ
    _ ≤ ‖P‖ * 1 := mul_le_mul_of_nonneg_left hξ_norm (norm_nonneg P)
    _ = ‖P‖ := mul_one _

lemma pointwise_hinge_ineq (t y : ℝ) (ht : 0 ≤ t) :
    (t - (1 / 2 : ℝ) * max (0 : ℝ) (2 * t - 1)) * y ≤ (1 / 2 : ℝ) * |y| := by
  by_cases h : 2 * t - 1 ≤ 0
  · rw [max_eq_left h, mul_zero, sub_zero]
    calc
      t * y ≤ t * |y| := mul_le_mul_of_nonneg_left (le_abs_self y) ht
      _ ≤ (1 / 2 : ℝ) * |y| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg y)
  · push Not at h
    rw [max_eq_right h.le]
    have hcoeff : t - (1 / 2 : ℝ) * (2 * t - 1) = 1 / 2 := by ring
    rw [hcoeff]
    exact mul_le_mul_of_nonneg_left (le_abs_self y) (by norm_num)

/-- Fractional column-combining theorem: any `Q_n^∘`-packing basis together with a projection
`P` of norm `r < 4 / 3` produces a continuous linear isomorphism `T : V ≃L[ℝ] ℓ_∞^n` with
Banach-Mazur distortion at most `r / (4 - 3 * r)`. -/
lemma distance_le_of_proj_of_hasPackingBasis {N : ℕ} {V : Submodule ℝ (Fin N → ℝ)}
    (hV : V ≠ ⊥)
    (hpack : ∃ v : Fin (Module.finrank ℝ V) → V,
      (∀ i, ‖v i‖ = 1) ∧
      ∀ j : Fin N, (∑ i, max (0 : ℝ) (2 * |(v i : Fin N → ℝ) j| - 1)) ≤ 1)
    (P : (Fin N → ℝ) →L[ℝ] V) (hP : ∀ v : V, P (v : Fin N → ℝ) = v)
    (hr : ‖P‖ < (4 / 3 : ℝ)) :
    distanceToSupSpace V ≤ ‖P‖ / (4 - 3 * ‖P‖) := by
  classical
  have : Nonempty (Fin N) := nonempty_fin_of_ne_bot hV
  set n : ℕ := Module.finrank ℝ V
  have hn_pos : 0 < n := finrank_pos_of_ne_bot hV
  have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  obtain ⟨v₀, hv₀_norm, hv₀_sum⟩ := hpack
  -- Orient each `v₀ i` so it attains `+1` at some coordinate `k i : Fin N`.
  have hex_k : ∀ i : Fin n, ∃ k : Fin N, |((v₀ i : Fin N → ℝ) k)| = 1 := fun i => by
    obtain ⟨k, hk⟩ := exists_coord_abs_eq_norm (v₀ i : Fin N → ℝ)
    exact ⟨k, hk.trans (hv₀_norm i)⟩
  choose k hk_abs using hex_k
  let sgn_i : Fin n → ℝ := fun i => if 0 ≤ (v₀ i : Fin N → ℝ) (k i) then 1 else -1
  let v : Fin n → V := fun i => sgn_i i • v₀ i
  have hv_abs : ∀ i j, |((v i : Fin N → ℝ) j)| = |((v₀ i : Fin N → ℝ) j)| := fun i j => by
    change |sgn_i i * (v₀ i : Fin N → ℝ) j| = _
    rw [abs_mul]
    have hs : |sgn_i i| = 1 := by dsimp [sgn_i]; split_ifs <;> norm_num
    rw [hs, one_mul]
  have hv_k : ∀ i : Fin n, ((v i : Fin N → ℝ) (k i)) = 1 := fun i => by
    change sgn_i i * (v₀ i : Fin N → ℝ) (k i) = 1
    dsimp [sgn_i]
    split_ifs with h
    · rw [one_mul, ← abs_of_nonneg h, hk_abs i]
    · push Not at h; rw [neg_one_mul, ← abs_of_neg h, hk_abs i]
  -- Define fractional weights `W i j = max 0 (2 * |(v i) j| - 1)` and combined vectors `q i`.
  let W : Fin n → Fin N → ℝ := fun i j => max (0 : ℝ) (2 * |((v i : Fin N → ℝ) j)| - 1)
  let σ : Fin n → Fin N → ℝ := fun i j => if 0 ≤ (v i : Fin N → ℝ) j then 1 else -1
  have hW_nonneg : ∀ i j, 0 ≤ W i j := fun i j => le_max_left _ _
  have hW_col : ∀ j : Fin N, ∑ i : Fin n, W i j ≤ 1 := fun j => by
    simpa [W, hv_abs] using hv₀_sum j
  have hσ_abs : ∀ i j, |σ i j| = 1 := fun i j => by dsimp [σ]; split_ifs <;> norm_num
  have hσ_mul : ∀ i j, |((v i : Fin N → ℝ) j)| * σ i j = (v i : Fin N → ℝ) j := fun i j => by
    dsimp [σ]
    split_ifs with h
    · rw [mul_one, abs_of_nonneg h]
    · push Not at h; rw [mul_neg_one, abs_of_neg h, neg_neg]
  let w : Fin n → (Fin N → ℝ) := fun i j => W i j * σ i j
  let q : Fin n → V := fun i => P (w i)
  -- Diagonal lower bound: `(q i) (k i) ≥ 2 - ‖P‖`.
  have hq_diag : ∀ i : Fin n, 2 - ‖P‖ ≤ ((q i : Fin N → ℝ) (k i)) := fun i => by
    let p_col : Fin N → ℝ := fun j => ((P (Pi.single j (1 : ℝ)) : V) : Fin N → ℝ) (k i)
    have hPv : (1 : ℝ) = ∑ j : Fin N, ((v i : Fin N → ℝ) j) * p_col j := by
      have h1 := congr_arg (fun u : V => (u : Fin N → ℝ) (k i)) (hP (v i))
      rw [hv_k i, proj_apply_coord P (v i : Fin N → ℝ) (k i)] at h1
      exact h1.symm
    have hq_eq : ((q i : Fin N → ℝ) (k i)) = ∑ j : Fin N, W i j * (σ i j * p_col j) := by
      rw [proj_apply_coord P (w i) (k i)]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [w]; ring
    have hrow : ∑ j : Fin N, |p_col j| ≤ ‖P‖ := sum_abs_proj_row_le P (k i)
    have hdiff : (1 : ℝ) - (1 / 2 : ℝ) * ((q i : Fin N → ℝ) (k i)) ≤ (1 / 2 : ℝ) * ‖P‖ := by
      have hlhs : (1 : ℝ) - (1 / 2 : ℝ) * ((q i : Fin N → ℝ) (k i)) =
          ∑ j : Fin N, (((v i : Fin N → ℝ) j) * p_col j -
            (1 / 2 : ℝ) * (W i j * (σ i j * p_col j))) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← hPv, ← hq_eq]
      rw [hlhs]
      calc
        ∑ j : Fin N, (((v i : Fin N → ℝ) j) * p_col j -
            (1 / 2 : ℝ) * (W i j * (σ i j * p_col j)))
            = ∑ j : Fin N, (|((v i : Fin N → ℝ) j)| - (1 / 2 : ℝ) * W i j) *
                (σ i j * p_col j) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              have hsm := hσ_mul i j
              calc
                ((v i : Fin N → ℝ) j) * p_col j - (1 / 2 : ℝ) * (W i j * (σ i j * p_col j))
                    = (|((v i : Fin N → ℝ) j)| * σ i j) * p_col j -
                        (1 / 2 : ℝ) * (W i j * (σ i j * p_col j)) := by rw [hsm]
                _ = (|((v i : Fin N → ℝ) j)| - (1 / 2 : ℝ) * W i j) * (σ i j * p_col j) := by
                      ring
        _ ≤ ∑ j : Fin N, (1 / 2 : ℝ) * |σ i j * p_col j| := by
              refine Finset.sum_le_sum fun j _ => ?_
              exact pointwise_hinge_ineq |((v i : Fin N → ℝ) j)| (σ i j * p_col j) (abs_nonneg _)
        _ = (1 / 2 : ℝ) * ∑ j : Fin N, |p_col j| := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [abs_mul, hσ_abs i j, one_mul]
        _ ≤ (1 / 2 : ℝ) * ‖P‖ := mul_le_mul_of_nonneg_left hrow (by norm_num)
    linarith
  -- Off-diagonal upper bound: `∑_{l ≠ i} |(q l) (k i)| ≤ 2 * ‖P‖ - 2`.
  have hq_off : ∀ i : Fin n,
      ∑ l ∈ Finset.univ.erase i, |((q l : Fin N → ℝ) (k i))| ≤ 2 * ‖P‖ - 2 := fun i => by
    let p_col : Fin N → ℝ := fun j => ((P (Pi.single j (1 : ℝ)) : V) : Fin N → ℝ) (k i)
    have hrow : ∑ j : Fin N, |p_col j| ≤ ‖P‖ := sum_abs_proj_row_le P (k i)
    have hW_diag : 2 - ‖P‖ ≤ ∑ j : Fin N, W i j * |p_col j| := by
      have h1 : ((q i : Fin N → ℝ) (k i)) ≤ ∑ j : Fin N, W i j * |p_col j| := by
        rw [proj_apply_coord P (w i) (k i)]
        refine Finset.sum_le_sum fun j _ => ?_
        calc
          w i j * p_col j ≤ |w i j * p_col j| := le_abs_self _
          _ = W i j * |p_col j| := by
            dsimp [w]
            rw [abs_mul, abs_mul, abs_of_nonneg (hW_nonneg i j), hσ_abs i j, mul_one]
      exact (hq_diag i).trans h1
    have hstep1 : ∑ l ∈ Finset.univ.erase i, |((q l : Fin N → ℝ) (k i))| ≤
        ∑ l ∈ Finset.univ.erase i, ∑ j : Fin N, W l j * |p_col j| := by
      refine Finset.sum_le_sum fun l _ => ?_
      rw [proj_apply_coord P (w l) (k i)]
      calc
        |∑ j : Fin N, w l j * p_col j|
            ≤ ∑ j : Fin N, |w l j * p_col j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin N, W l j * |p_col j| := by
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp [w]
          rw [abs_mul, abs_mul, abs_of_nonneg (hW_nonneg l j), hσ_abs l j, mul_one]
    have hswap : ∑ l ∈ Finset.univ.erase i, ∑ j : Fin N, W l j * |p_col j| =
        ∑ j : Fin N, (∑ l ∈ Finset.univ.erase i, W l j) * |p_col j| := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul]
    have hstep2 : ∑ j : Fin N, (∑ l ∈ Finset.univ.erase i, W l j) * |p_col j| ≤
        ∑ j : Fin N, (1 - W i j) * |p_col j| := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hsum_er : ∑ l ∈ Finset.univ.erase i, W l j ≤ 1 - W i j := by
        have hadd := Finset.add_sum_erase (Finset.univ : Finset (Fin n)) (fun l => W l j)
          (Finset.mem_univ i)
        linarith [hW_col j]
      exact mul_le_mul_of_nonneg_right hsum_er (abs_nonneg _)
    have hstep3 : ∑ j : Fin N, (1 - W i j) * |p_col j| =
        (∑ j : Fin N, |p_col j|) - ∑ j : Fin N, W i j * |p_col j| := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    linarith [hstep1, hswap, hstep2, hstep3]
  -- Define the linear map `S : (Fin n → ℝ) →ₗ[ℝ] V`, `a ↦ ∑ i, a i • q i`.
  let S_lin : (Fin n → ℝ) →ₗ[ℝ] V :=
    { toFun := fun a => ∑ i : Fin n, a i • q i
      map_add' := fun a b => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c a => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  have hS_upper : ∀ a : Fin n → ℝ, ‖S_lin a‖ ≤ ‖P‖ * ‖a‖ := fun a => by
    let z : Fin N → ℝ := ∑ i : Fin n, a i • w i
    have hPz : P z = S_lin a := by
      dsimp [z, S_lin, q]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => map_smul P (a i) (w i)
    have hz_norm : ‖z‖ ≤ ‖a‖ := by
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg a)]
      intro j
      rw [Real.norm_eq_abs]
      have hzj : z j = ∑ i : Fin n, a i * (W i j * σ i j) := by
        simp [z, w, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [hzj]
      calc
        |∑ i : Fin n, a i * (W i j * σ i j)|
            ≤ ∑ i : Fin n, |a i * (W i j * σ i j)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin n, |a i| * W i j := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (hW_nonneg i j), hσ_abs i j, mul_one]
        _ ≤ ∑ i : Fin n, ‖a‖ * W i j := by
          refine Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_right (pi_coord_abs_le_norm a i) (hW_nonneg i j)
        _ = ‖a‖ * ∑ i : Fin n, W i j := by rw [← Finset.mul_sum]
        _ ≤ ‖a‖ * 1 := mul_le_mul_of_nonneg_left (hW_col j) (norm_nonneg a)
        _ = ‖a‖ := mul_one _
    rw [← hPz]
    calc
      ‖P z‖ ≤ ‖P‖ * ‖z‖ := P.le_opNorm z
      _ ≤ ‖P‖ * ‖a‖ := mul_le_mul_of_nonneg_left hz_norm (norm_nonneg P)
  have hS_lower : ∀ a : Fin n → ℝ, (4 - 3 * ‖P‖) * ‖a‖ ≤ ‖S_lin a‖ := fun a => by
    obtain ⟨i₀, hi₀⟩ := exists_coord_abs_eq_norm a
    have hcoord : ((S_lin a : V) : Fin N → ℝ) (k i₀) =
        a i₀ * ((q i₀ : Fin N → ℝ) (k i₀)) +
        ∑ l ∈ Finset.univ.erase i₀, a l * ((q l : Fin N → ℝ) (k i₀)) := by
      simp only [S_lin, LinearMap.coe_mk, AddHom.coe_mk, AddSubmonoidClass.coe_finsetSum,
        SetLike.val_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have hdiag_ge : (2 - ‖P‖) * ‖a‖ ≤ |a i₀ * ((q i₀ : Fin N → ℝ) (k i₀))| := by
      rw [abs_mul, hi₀]
      have hpos_q : 0 ≤ ((q i₀ : Fin N → ℝ) (k i₀)) := by linarith [hq_diag i₀]
      rw [abs_of_nonneg hpos_q]
      nlinarith [hq_diag i₀, norm_nonneg a]
    have hoff_le : |∑ l ∈ Finset.univ.erase i₀, a l * ((q l : Fin N → ℝ) (k i₀))| ≤
        (2 * ‖P‖ - 2) * ‖a‖ := by
      calc
        |∑ l ∈ Finset.univ.erase i₀, a l * ((q l : Fin N → ℝ) (k i₀))|
            ≤ ∑ l ∈ Finset.univ.erase i₀, |a l * ((q l : Fin N → ℝ) (k i₀))| :=
              Finset.abs_sum_le_sum_abs _ _
        _ = ∑ l ∈ Finset.univ.erase i₀, |a l| * |((q l : Fin N → ℝ) (k i₀))| := by
          refine Finset.sum_congr rfl fun l _ => abs_mul _ _
        _ ≤ ∑ l ∈ Finset.univ.erase i₀, ‖a‖ * |((q l : Fin N → ℝ) (k i₀))| := by
          refine Finset.sum_le_sum fun l _ =>
            mul_le_mul_of_nonneg_right (pi_coord_abs_le_norm a l) (abs_nonneg _)
        _ = ‖a‖ * ∑ l ∈ Finset.univ.erase i₀, |((q l : Fin N → ℝ) (k i₀))| := by
          rw [← Finset.mul_sum]
        _ ≤ ‖a‖ * (2 * ‖P‖ - 2) := mul_le_mul_of_nonneg_left (hq_off i₀) (norm_nonneg a)
        _ = (2 * ‖P‖ - 2) * ‖a‖ := mul_comm _ _
    have htri : |a i₀ * ((q i₀ : Fin N → ℝ) (k i₀))| -
        |∑ l ∈ Finset.univ.erase i₀, a l * ((q l : Fin N → ℝ) (k i₀))| ≤
        |((S_lin a : V) : Fin N → ℝ) (k i₀)| := by
      rw [hcoord]
      have := abs_sub_abs_le_abs_add (a i₀ * ((q i₀ : Fin N → ℝ) (k i₀)))
        (∑ l ∈ Finset.univ.erase i₀, a l * ((q l : Fin N → ℝ) (k i₀)))
      linarith
    have hnorm_ge : |((S_lin a : V) : Fin N → ℝ) (k i₀)| ≤ ‖S_lin a‖ :=
      pi_coord_abs_le_norm (S_lin a : Fin N → ℝ) (k i₀)
    linarith
  have hden_pos : 0 < 4 - 3 * ‖P‖ := by linarith
  have hS_inj : Function.Injective S_lin := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have h0 := hS_lower a
    rw [ha, norm_zero] at h0
    have ha0 : ‖a‖ ≤ 0 := by nlinarith
    exact norm_le_zero_iff.mp ha0
  have hfin : Module.finrank ℝ (Fin n → ℝ) = Module.finrank ℝ V := by
    rw [Module.finrank_fin_fun]
  have hS_surj : Function.Surjective S_lin :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hS_inj
  let S_eq : (Fin n → ℝ) ≃ₗ[ℝ] V := LinearEquiv.ofBijective S_lin ⟨hS_inj, hS_surj⟩
  let S_ceq : (Fin n → ℝ) ≃L[ℝ] V :=
    { toLinearEquiv := S_eq
      continuous_toFun := S_eq.toLinearMap.continuous_of_finiteDimensional
      continuous_invFun := S_eq.symm.toLinearMap.continuous_of_finiteDimensional }
  let T : V ≃L[ℝ] (Fin n → ℝ) := S_ceq.symm
  have hT_symm_le : ‖T.symm.toContinuousLinearMap‖ ≤ ‖P‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg P)
    intro a
    exact hS_upper a
  have hT_le : ‖T.toContinuousLinearMap‖ ≤ (4 - 3 * ‖P‖)⁻¹ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hden_pos.le)
    intro u
    have hlow := hS_lower (T u)
    have hST : S_lin (T u) = u := S_ceq.apply_symm_apply u
    rw [hST] at hlow
    have hmul : (4 - 3 * ‖P‖) * ‖T u‖ ≤ (4 - 3 * ‖P‖) * ((4 - 3 * ‖P‖)⁻¹ * ‖u‖) := by
      rw [← mul_assoc, mul_inv_cancel₀ hden_pos.ne', one_mul]
      exact hlow
    exact le_of_mul_le_mul_left hmul hden_pos
  have hdist_mem : ‖T.toContinuousLinearMap‖ * ‖T.symm.toContinuousLinearMap‖ ∈
      {r : ℝ | ∃ T' : V ≃L[ℝ] (Fin (Module.finrank ℝ V) → ℝ),
        ‖T'.toContinuousLinearMap‖ * ‖T'.symm.toContinuousLinearMap‖ = r} :=
    ⟨T, rfl⟩
  have hcs : distanceToSupSpace V ≤ ‖T.toContinuousLinearMap‖ * ‖T.symm.toContinuousLinearMap‖ :=
    csInf_le (distSet_bddBelow V) hdist_mem
  have hprod : ‖T.toContinuousLinearMap‖ * ‖T.symm.toContinuousLinearMap‖ ≤
      ‖P‖ / (4 - 3 * ‖P‖) := by
    calc
      ‖T.toContinuousLinearMap‖ * ‖T.symm.toContinuousLinearMap‖
          ≤ (4 - 3 * ‖P‖)⁻¹ * ‖P‖ :=
            mul_le_mul hT_le hT_symm_le (ContinuousLinearMap.opNorm_nonneg _)
              (inv_nonneg.mpr hden_pos.le)
      _ = ‖P‖ / (4 - 3 * ‖P‖) := by rw [div_eq_inv_mul]
  exact hcs.trans hprod

/-- Universal packing criterion: any subspace `V ⊆ ℓ_∞^N` admitting a `Q_n^∘`-packing basis
satisfies Conjecture 1.1 unconditionally in arbitrary codimension. -/
lemma conjecture_of_hasPackingBasis {N : ℕ} {V : Submodule ℝ (Fin N → ℝ)}
    (hV : V ≠ ⊥)
    (hpack : ∃ v : Fin (Module.finrank ℝ V) → V,
      (∀ i, ‖v i‖ = 1) ∧
      ∀ j : Fin N, (∑ i, max (0 : ℝ) (2 * |(v i : Fin N → ℝ) j| - 1)) ≤ 1)
    (hlam : projectionConstant V < (4 / 3 : ℝ)) :
    distanceToSupSpace V ≤ projectionConstant V / (4 - 3 * projectionConstant V) := by
  set lam := projectionConstant V
  set D := distanceToSupSpace V
  have hlam1 : (1 : ℝ) ≤ lam := one_le_projectionConstant hV
  have hden_lam : 0 < 4 - 3 * lam := by linarith
  by_contra hlt
  push Not at hlt
  have hD_pos : 0 < D := by
    have : (0 : ℝ) < lam / (4 - 3 * lam) := div_pos (by linarith) hden_lam
    linarith
  have h13D_pos : 0 < 1 + 3 * D := by linarith
  have hlam_lt : lam < 4 * D / (1 + 3 * D) := by
    rw [lt_div_iff₀ h13D_pos]
    have hmul : lam < D * (4 - 3 * lam) := (div_lt_iff₀ hden_lam).mp hlt
    linarith
  have hbound_lt : 4 * D / (1 + 3 * D) < 4 / 3 := by
    rw [div_lt_div_iff₀ h13D_pos (by norm_num : (0 : ℝ) < 3)]
    linarith
  obtain ⟨r, ⟨P, hP, rfl⟩, hr_lt⟩ := exists_lt_of_csInf_lt (projSet_nonempty V) hlam_lt
  have hP_lt : ‖P‖ < 4 / 3 := hr_lt.trans hbound_lt
  have hD_le := distance_le_of_proj_of_hasPackingBasis hV hpack P hP hP_lt
  have hden_P : 0 < 4 - 3 * ‖P‖ := by linarith
  have hP_gt : ‖P‖ / (4 - 3 * ‖P‖) < D := by
    rw [div_lt_iff₀ hden_P]
    have hr_mul : ‖P‖ * (1 + 3 * D) < 4 * D := (lt_div_iff₀ h13D_pos).mp hr_lt
    linarith
  linarith

/-- Every one-dimensional subspace of `ℓ_∞^N` admits a packing basis. -/
lemma hasPackingBasis_of_finrank_one {N : ℕ} {V : Submodule ℝ (Fin N → ℝ)}
    (h1 : Module.finrank ℝ V = 1) :
    ∃ v : Fin (Module.finrank ℝ V) → V,
      (∀ i, ‖v i‖ = 1) ∧
      ∀ j : Fin N, (∑ i, max (0 : ℝ) (2 * |(v i : Fin N → ℝ) j| - 1)) ≤ 1 := by
  have hV : V ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at h1
    omega
  obtain ⟨x, hx⟩ : ∃ x : V, x ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hV
    ext y
    simp only [Submodule.mem_bot]
    constructor
    · intro hy; exact congr_arg Subtype.val (hall ⟨y, hy⟩)
    · intro hy; rw [hy]; exact V.zero_mem
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let u : V := ‖x‖⁻¹ • x
  have hu_norm : ‖u‖ = 1 := by
    have hpos : 0 < ‖(x : Fin N → ℝ)‖ := hx_pos
    dsimp [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
  refine ⟨fun _ => u, fun _ => hu_norm, fun j => ?_⟩
  have hcard : Fintype.card (Fin (Module.finrank ℝ V)) = 1 := by simp [h1]
  have hsum : (∑ _ : Fin (Module.finrank ℝ V), max (0 : ℝ) (2 * |((u : Fin N → ℝ) j)| - 1)) =
      max (0 : ℝ) (2 * |((u : Fin N → ℝ) j)| - 1) := by
    rw [Finset.sum_const, Finset.card_univ, hcard, one_smul]
  rw [hsum]
  have hj : |((u : Fin N → ℝ) j)| ≤ 1 := by
    calc |((u : Fin N → ℝ) j)| ≤ ‖u‖ := pi_coord_abs_le_norm (u : Fin N → ℝ) j
    _ = 1 := hu_norm
  exact max_le (by norm_num) (by linarith)

/-- Algebraic diagonal transform lemma for 2D maximum-area Auerbach bases:
if `‖x‖ = ‖y‖ = 1`, `0 < ‖x - y‖ ≤ ‖x + y‖`, and `2 ≤ ‖x + y‖ * ‖x - y‖`, then the normalized
diagonals `v₁ = (x + y) / ‖x + y‖` and `v₂ = (x - y) / ‖x - y‖` satisfy `‖v₁ ± v₂‖ ≤ 3 / 2`. -/
lemma two_vec_diag_bound {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (x y : E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (ha : 0 < ‖x + y‖) (hb : 0 < ‖x - y‖)
    (hba : ‖x - y‖ ≤ ‖x + y‖) (hab2 : 2 ≤ ‖x + y‖ * ‖x - y‖) :
    ∃ v₁ v₂ : E, ‖v₁‖ = 1 ∧ ‖v₂‖ = 1 ∧ ‖v₁ + v₂‖ ≤ 3 / 2 ∧ ‖v₁ - v₂‖ ≤ 3 / 2 := by
  set a : ℝ := ‖x + y‖
  set b : ℝ := ‖x - y‖
  let v₁ : E := a⁻¹ • (x + y)
  let v₂ : E := b⁻¹ • (x - y)
  have hv₁ : ‖v₁‖ = 1 := by
    dsimp [v₁]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha), inv_mul_cancel₀ ha.ne']
  have hv₂ : ‖v₂‖ = 1 := by
    dsimp [v₂]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hb), inv_mul_cancel₀ hb.ne']
  have hcoeff_nonneg : 0 ≤ b⁻¹ - a⁻¹ := by
    have : a⁻¹ ≤ b⁻¹ := inv_anti₀ hb hba
    linarith
  have h12_bound : 1 + (2 - b) / a ≤ (3 / 2 : ℝ) := by
    have hnum : 0 ≤ (a - 2) ^ 2 + 2 * (a * b - 2) := by nlinarith [sq_nonneg (a - 2), hab2]
    have hden : 0 < 2 * a ^ 2 := by positivity
    have hid : (3 / 2 : ℝ) - (1 + (2 - b) / a) = ((a - 2) ^ 2 + 2 * (a * b - 2)) / (2 * a ^ 2) := by
      field_simp [ha.ne']
      ring
    linarith [div_nonneg hnum hden.le]
  have hadd_eq : v₁ + v₂ = (2 * a⁻¹) • x + (b⁻¹ - a⁻¹) • (x - y) := by
    dsimp [v₁, v₂]
    rw [smul_add, smul_sub, smul_sub]
    have h1 : (2 * a⁻¹) • x + (b⁻¹ - a⁻¹) • x = (a⁻¹ + b⁻¹) • x := by
      rw [← add_smul]; congr 1; ring
    have h2 : a⁻¹ • x + a⁻¹ • y + (b⁻¹ • x - b⁻¹ • y) =
        (a⁻¹ + b⁻¹) • x + (a⁻¹ - b⁻¹) • y := by
      rw [add_smul, sub_smul]; abel
    have h3 : (2 * a⁻¹) • x + ((b⁻¹ - a⁻¹) • x - (b⁻¹ - a⁻¹) • y) =
        (a⁻¹ + b⁻¹) • x + (a⁻¹ - b⁻¹) • y := by
      rw [← add_sub_assoc, h1, sub_eq_add_neg, ← neg_smul]
      congr 2; ring
    rw [h2, h3]
  have hsub_eq : v₁ - v₂ = (2 * a⁻¹) • y - (b⁻¹ - a⁻¹) • (x - y) := by
    dsimp [v₁, v₂]
    rw [smul_add, smul_sub, smul_sub]
    have h1 : (2 * a⁻¹) • y + (b⁻¹ - a⁻¹) • y = (a⁻¹ + b⁻¹) • y := by
      rw [← add_smul]; congr 1; ring
    have h2 : a⁻¹ • x + a⁻¹ • y - (b⁻¹ • x - b⁻¹ • y) =
        (a⁻¹ - b⁻¹) • x + (a⁻¹ + b⁻¹) • y := by
      rw [sub_smul, add_smul]; abel
    have h3 : (2 * a⁻¹) • y - ((b⁻¹ - a⁻¹) • x - (b⁻¹ - a⁻¹) • y) =
        (a⁻¹ - b⁻¹) • x + (a⁻¹ + b⁻¹) • y := by
      have hre : (2 * a⁻¹) • y - ((b⁻¹ - a⁻¹) • x - (b⁻¹ - a⁻¹) • y) =
          -((b⁻¹ - a⁻¹) • x) + ((2 * a⁻¹) • y + (b⁻¹ - a⁻¹) • y) := by abel
      rw [hre, h1, ← neg_smul]
      congr 2; ring
    rw [h2, h3]
  have hadd_le : ‖v₁ + v₂‖ ≤ 3 / 2 := by
    rw [hadd_eq]
    calc
      ‖(2 * a⁻¹) • x + (b⁻¹ - a⁻¹) • (x - y)‖
          ≤ ‖(2 * a⁻¹) • x‖ + ‖(b⁻¹ - a⁻¹) • (x - y)‖ := norm_add_le _ _
      _ = (2 * a⁻¹) * 1 + (b⁻¹ - a⁻¹) * b := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (by positivity), abs_of_nonneg hcoeff_nonneg, hx]
      _ = 1 + (2 - b) / a := by
        field_simp [ha.ne', hb.ne']
        ring
      _ ≤ 3 / 2 := h12_bound
  have hsub_le : ‖v₁ - v₂‖ ≤ 3 / 2 := by
    rw [hsub_eq]
    calc
      ‖(2 * a⁻¹) • y - (b⁻¹ - a⁻¹) • (x - y)‖
          ≤ ‖(2 * a⁻¹) • y‖ + ‖(b⁻¹ - a⁻¹) • (x - y)‖ := norm_sub_le _ _
      _ = (2 * a⁻¹) * 1 + (b⁻¹ - a⁻¹) * b := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (by positivity), abs_of_nonneg hcoeff_nonneg, hy]
      _ = 1 + (2 - b) / a := by
        field_simp [ha.ne', hb.ne']
        ring
      _ ≤ 3 / 2 := h12_bound
  exact ⟨v₁, v₂, hv₁, hv₂, hadd_le, hsub_le⟩

/-- Every two-dimensional subspace `V ⊆ ℓ_∞^N` admits a `Q_2^∘`-packing basis (unconditionally
in arbitrary codimension). -/
lemma hasPackingBasis_of_finrank_two {N : ℕ} {V : Submodule ℝ (Fin N → ℝ)}
    (h2 : Module.finrank ℝ V = 2) :
    ∃ v : Fin (Module.finrank ℝ V) → V,
      (∀ i, ‖v i‖ = 1) ∧
      ∀ j : Fin N, (∑ i, max (0 : ℝ) (2 * |(v i : Fin N → ℝ) j| - 1)) ≤ 1 := by
  let b := Module.finBasisOfFinrankEq ℝ V h2
  let e : (Fin 2 → ℝ) ≃ₗ[ℝ] V := b.equivFun.symm
  let e_c : (Fin 2 → ℝ) ≃L[ℝ] V :=
    { toLinearEquiv := e
      continuous_toFun := e.toLinearMap.continuous_of_finiteDimensional
      continuous_invFun := e.symm.toLinearMap.continuous_of_finiteDimensional }
  let B : Set (Fin 2 → ℝ) := {x | ‖e_c x‖ ≤ 1}
  have hB_closed : IsClosed B :=
    isClosed_le (continuous_norm.comp e_c.continuous) continuous_const
  have hB_sub : B ⊆ Metric.closedBall (0 : Fin 2 → ℝ) ‖e_c.symm.toContinuousLinearMap‖ := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    calc
      ‖x‖ = ‖e_c.symm (e_c x)‖ := by rw [e_c.symm_apply_apply]
      _ ≤ ‖e_c.symm.toContinuousLinearMap‖ * ‖e_c x‖ :=
        e_c.symm.toContinuousLinearMap.le_opNorm (e_c x)
      _ ≤ ‖e_c.symm.toContinuousLinearMap‖ * 1 :=
        mul_le_mul_of_nonneg_left hx (ContinuousLinearMap.opNorm_nonneg _)
      _ = ‖e_c.symm.toContinuousLinearMap‖ := mul_one _
  have hB_compact : IsCompact B :=
    (isCompact_closedBall (0 : Fin 2 → ℝ) _).of_isClosed_subset hB_closed hB_sub
  have hB_ne : B.Nonempty := ⟨0, by simp [B]⟩
  let detAbs : (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ :=
    fun p => |p.1 0 * p.2 1 - p.1 1 * p.2 0|
  have hdet_cont : Continuous detAbs := by
    have h0 : Continuous fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => p.1 0 :=
      (continuous_apply 0).comp continuous_fst
    have h1 : Continuous fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => p.1 1 :=
      (continuous_apply 1).comp continuous_fst
    have h2' : Continuous fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => p.2 0 :=
      (continuous_apply 0).comp continuous_snd
    have h3 : Continuous fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => p.2 1 :=
      (continuous_apply 1).comp continuous_snd
    exact continuous_abs.comp ((h0.mul h3).sub (h1.mul h2'))
  obtain ⟨⟨u₁, u₂⟩, ⟨hu₁B, hu₂B⟩, hmax⟩ :=
    (hB_compact.prod hB_compact).exists_isMaxOn (hB_ne.prod hB_ne) hdet_cont.continuousOn
  have hdet_pos : 0 < detAbs (u₁, u₂) := by
    let r : ℝ := (1 + ‖e_c.toContinuousLinearMap‖)⁻¹
    have hr_pos : 0 < r := inv_pos.mpr (by linarith [norm_nonneg e_c.toContinuousLinearMap])
    let p₀ : Fin 2 → ℝ := r • Pi.single 0 (1 : ℝ)
    let p₁ : Fin 2 → ℝ := r • Pi.single 1 (1 : ℝ)
    have hp₀B : p₀ ∈ B := by
      show ‖e_c p₀‖ ≤ 1
      have hp0_norm : ‖p₀‖ ≤ r := by
        rw [pi_norm_le_iff_of_nonneg hr_pos.le]
        intro i; fin_cases i <;> simp [p₀, Real.norm_eq_abs, abs_of_pos hr_pos, hr_pos.le]
      calc
        ‖e_c p₀‖ ≤ ‖e_c.toContinuousLinearMap‖ * ‖p₀‖ := e_c.toContinuousLinearMap.le_opNorm p₀
        _ ≤ ‖e_c.toContinuousLinearMap‖ * r :=
          mul_le_mul_of_nonneg_left hp0_norm (ContinuousLinearMap.opNorm_nonneg _)
        _ ≤ (1 + ‖e_c.toContinuousLinearMap‖) * r :=
          mul_le_mul_of_nonneg_right (by linarith) hr_pos.le
        _ = 1 := mul_inv_cancel₀ (by linarith [ContinuousLinearMap.opNorm_nonneg e_c.toContinuousLinearMap])
    have hp₁B : p₁ ∈ B := by
      show ‖e_c p₁‖ ≤ 1
      have hp1_norm : ‖p₁‖ ≤ r := by
        rw [pi_norm_le_iff_of_nonneg hr_pos.le]
        intro i; fin_cases i <;> simp [p₁, Real.norm_eq_abs, abs_of_pos hr_pos, hr_pos.le]
      calc
        ‖e_c p₁‖ ≤ ‖e_c.toContinuousLinearMap‖ * ‖p₁‖ := e_c.toContinuousLinearMap.le_opNorm p₁
        _ ≤ ‖e_c.toContinuousLinearMap‖ * r :=
          mul_le_mul_of_nonneg_left hp1_norm (ContinuousLinearMap.opNorm_nonneg _)
        _ ≤ (1 + ‖e_c.toContinuousLinearMap‖) * r :=
          mul_le_mul_of_nonneg_right (by linarith) hr_pos.le
        _ = 1 := mul_inv_cancel₀ (by linarith [ContinuousLinearMap.opNorm_nonneg e_c.toContinuousLinearMap])
    have hdet_p : detAbs (p₀, p₁) = r ^ 2 := by
      simp [detAbs, p₀, p₁, sq, abs_of_pos (mul_pos hr_pos hr_pos)]
    have hle : detAbs (p₀, p₁) ≤ detAbs (u₁, u₂) := hmax (Set.mk_mem_prod hp₀B hp₁B)
    rw [hdet_p] at hle
    exact lt_of_lt_of_le (sq_pos_of_pos hr_pos) hle
  have hx_norm : ‖e_c u₁‖ = 1 := by
    have hne : e_c u₁ ≠ 0 := by
      intro h0
      have hu10 : u₁ = 0 := e_c.injective (by simpa using h0)
      rw [hu10] at hdet_pos
      simp [detAbs] at hdet_pos
    have hpos : 0 < ‖e_c u₁‖ := norm_pos_iff.mpr hne
    have hmem : (‖e_c u₁‖⁻¹ • u₁) ∈ B := by
      show ‖e_c (‖e_c u₁‖⁻¹ • u₁)‖ ≤ 1
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
        inv_mul_cancel₀ hpos.ne']
    have hle : detAbs (‖e_c u₁‖⁻¹ • u₁, u₂) ≤ detAbs (u₁, u₂) := hmax (Set.mk_mem_prod hmem hu₂B)
    have hscale : detAbs (‖e_c u₁‖⁻¹ • u₁, u₂) = ‖e_c u₁‖⁻¹ * detAbs (u₁, u₂) := by
      change |(‖e_c u₁‖⁻¹ * u₁ 0) * u₂ 1 - (‖e_c u₁‖⁻¹ * u₁ 1) * u₂ 0| =
        ‖e_c u₁‖⁻¹ * |u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0|
      rw [mul_assoc, mul_assoc, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hpos)]
    rw [hscale] at hle
    have h1 : 1 ≤ ‖e_c u₁‖ := by
      have hinv_le : ‖e_c u₁‖⁻¹ ≤ 1 := by nlinarith
      have := mul_le_mul_of_nonneg_right hinv_le hpos.le
      rwa [inv_mul_cancel₀ hpos.ne', one_mul] at this
    exact le_antisymm hu₁B h1
  have hy_norm : ‖e_c u₂‖ = 1 := by
    have hne : e_c u₂ ≠ 0 := by
      intro h0
      have hu20 : u₂ = 0 := e_c.injective (by simpa using h0)
      rw [hu20] at hdet_pos
      simp [detAbs] at hdet_pos
    have hpos : 0 < ‖e_c u₂‖ := norm_pos_iff.mpr hne
    have hmem : (‖e_c u₂‖⁻¹ • u₂) ∈ B := by
      show ‖e_c (‖e_c u₂‖⁻¹ • u₂)‖ ≤ 1
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
        inv_mul_cancel₀ hpos.ne']
    have hle : detAbs (u₁, ‖e_c u₂‖⁻¹ • u₂) ≤ detAbs (u₁, u₂) := hmax (Set.mk_mem_prod hu₁B hmem)
    have hscale : detAbs (u₁, ‖e_c u₂‖⁻¹ • u₂) = ‖e_c u₂‖⁻¹ * detAbs (u₁, u₂) := by
      change |u₁ 0 * (‖e_c u₂‖⁻¹ * u₂ 1) - u₁ 1 * (‖e_c u₂‖⁻¹ * u₂ 0)| =
        ‖e_c u₂‖⁻¹ * |u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0|
      have : u₁ 0 * (‖e_c u₂‖⁻¹ * u₂ 1) - u₁ 1 * (‖e_c u₂‖⁻¹ * u₂ 0) =
          ‖e_c u₂‖⁻¹ * (u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0) := by ring
      rw [this, abs_mul, abs_of_pos (inv_pos.mpr hpos)]
    rw [hscale] at hle
    have h1 : 1 ≤ ‖e_c u₂‖ := by
      have hinv_le : ‖e_c u₂‖⁻¹ ≤ 1 := by nlinarith
      have := mul_le_mul_of_nonneg_right hinv_le hpos.le
      rwa [inv_mul_cancel₀ hpos.ne', one_mul] at this
    exact le_antisymm hu₂B h1
  set x : V := e_c u₁
  set y : V := e_c u₂
  have ha_pos : 0 < ‖x + y‖ := by
    refine norm_pos_iff.mpr fun h0 => ?_
    have hsum0 : u₁ + u₂ = 0 := e_c.injective (by rw [map_add, map_zero]; exact h0)
    have hu2 : u₂ = -u₁ := eq_neg_of_add_eq_zero_right hsum0
    rw [hu2] at hdet_pos
    have : detAbs (u₁, -u₁) = 0 := by
      change |u₁ 0 * (-u₁ 1) - u₁ 1 * (-u₁ 0)| = 0
      ring_nf; simp
    linarith
  have hb_pos : 0 < ‖x - y‖ := by
    refine norm_pos_iff.mpr fun h0 => ?_
    have hsub0 : u₁ - u₂ = 0 := e_c.injective (by rw [map_sub, map_zero]; exact h0)
    have hu2 : u₁ = u₂ := sub_eq_zero.mp hsub0
    rw [hu2] at hdet_pos
    have : detAbs (u₂, u₂) = 0 := by
      change |u₂ 0 * u₂ 1 - u₂ 1 * u₂ 0| = 0
      ring_nf; simp
    linarith
  have hab2 : 2 ≤ ‖x + y‖ * ‖x - y‖ := by
    set a := ‖x + y‖
    set b' := ‖x - y‖
    have hm1 : (a⁻¹ • (u₁ + u₂)) ∈ B := by
      show ‖e_c (a⁻¹ • (u₁ + u₂))‖ ≤ 1
      rw [map_smul, map_add, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha_pos),
        inv_mul_cancel₀ ha_pos.ne']
    have hm2 : (b'⁻¹ • (u₁ - u₂)) ∈ B := by
      show ‖e_c (b'⁻¹ • (u₁ - u₂))‖ ≤ 1
      rw [map_smul, map_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hb_pos),
        inv_mul_cancel₀ hb_pos.ne']
    have hle : detAbs (a⁻¹ • (u₁ + u₂), b'⁻¹ • (u₁ - u₂)) ≤ detAbs (u₁, u₂) :=
      hmax (Set.mk_mem_prod hm1 hm2)
    have hdet_diag : detAbs (a⁻¹ • (u₁ + u₂), b'⁻¹ • (u₁ - u₂)) =
        (2 * (a * b')⁻¹) * detAbs (u₁, u₂) := by
      change |(a⁻¹ * (u₁ 0 + u₂ 0)) * (b'⁻¹ * (u₁ 1 - u₂ 1)) -
          (a⁻¹ * (u₁ 1 + u₂ 1)) * (b'⁻¹ * (u₁ 0 - u₂ 0))| =
          (2 * (a * b')⁻¹) * |u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0|
      have halg : (a⁻¹ * (u₁ 0 + u₂ 0)) * (b'⁻¹ * (u₁ 1 - u₂ 1)) -
          (a⁻¹ * (u₁ 1 + u₂ 1)) * (b'⁻¹ * (u₁ 0 - u₂ 0)) =
          (-(2 * (a * b')⁻¹)) * (u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0) := by
        rw [mul_inv]; ring
      rw [halg, abs_mul, abs_neg, abs_of_pos (by positivity)]
    rw [hdet_diag] at hle
    have hinv_le : 2 * (a * b')⁻¹ ≤ 1 := by nlinarith
    have hprod_pos : 0 < a * b' := mul_pos ha_pos hb_pos
    have := mul_le_mul_of_nonneg_right hinv_le hprod_pos.le
    rw [mul_assoc, inv_mul_cancel₀ hprod_pos.ne', mul_one, one_mul] at this
    exact this
  have hpair : ∃ v₁ v₂ : V, ‖v₁‖ = 1 ∧ ‖v₂‖ = 1 ∧ ‖v₁ + v₂‖ ≤ 3 / 2 ∧ ‖v₁ - v₂‖ ≤ 3 / 2 := by
    rcases le_total ‖x - y‖ ‖x + y‖ with hba | hab
    · exact two_vec_diag_bound x y hx_norm hy_norm ha_pos hb_pos hba hab2
    · have hny : ‖-y‖ = 1 := by rw [norm_neg]; exact hy_norm
      have h1 : x + -y = x - y := (sub_eq_add_neg x y).symm
      have h2' : x - -y = x + y := sub_neg_eq_add x y
      have ha' : 0 < ‖x + -y‖ := by rw [h1]; exact hb_pos
      have hb' : 0 < ‖x - -y‖ := by rw [h2']; exact ha_pos
      have hba' : ‖x - -y‖ ≤ ‖x + -y‖ := by rw [h1, h2']; exact hab
      have hab2' : 2 ≤ ‖x + -y‖ * ‖x - -y‖ := by rw [h1, h2', mul_comm]; exact hab2
      exact two_vec_diag_bound x (-y) hx_norm hny ha' hb' hba' hab2'
  obtain ⟨v₁, v₂, hv₁, hv₂, hadd, hsub⟩ := hpair
  let idx : Fin (Module.finrank ℝ V) ≃ Fin 2 := finCongr h2
  refine ⟨fun i => if idx i = 0 then v₁ else v₂, ?_, ?_⟩
  · intro i; dsimp only; split_ifs <;> assumption
  · intro j
    have hsum : (∑ i : Fin (Module.finrank ℝ V),
        max (0 : ℝ) (2 * |(((if idx i = 0 then v₁ else v₂ : V) : Fin N → ℝ) j)| - 1)) =
        max (0 : ℝ) (2 * |((v₁ : Fin N → ℝ) j)| - 1) +
        max (0 : ℝ) (2 * |((v₂ : Fin N → ℝ) j)| - 1) := by
      rw [← Equiv.sum_comp idx.symm]
      simp [Fin.sum_univ_two]
    rw [hsum]
    set s₁ : ℝ := (v₁ : Fin N → ℝ) j
    set s₂ : ℝ := (v₂ : Fin N → ℝ) j
    have hs₁ : |s₁| ≤ 1 := by
      calc |s₁| ≤ ‖v₁‖ := pi_coord_abs_le_norm (v₁ : Fin N → ℝ) j
      _ = 1 := hv₁
    have hs₂ : |s₂| ≤ 1 := by
      calc |s₂| ≤ ‖v₂‖ := pi_coord_abs_le_norm (v₂ : Fin N → ℝ) j
      _ = 1 := hv₂
    have hsum_abs : |s₁| + |s₂| ≤ 3 / 2 := by
      have h1 : |s₁ + s₂| ≤ 3 / 2 :=
        (pi_coord_abs_le_norm ((v₁ + v₂ : V) : Fin N → ℝ) j).trans hadd
      have h2' : |s₁ - s₂| ≤ 3 / 2 :=
        (pi_coord_abs_le_norm ((v₁ - v₂ : V) : Fin N → ℝ) j).trans hsub
      rcases le_total 0 s₁ with hs1p | hs1n <;> rcases le_total 0 s₂ with hs2p | hs2n
      · rw [abs_of_nonneg hs1p, abs_of_nonneg hs2p]
        have := le_abs_self (s₁ + s₂); linarith
      · rw [abs_of_nonneg hs1p, abs_of_nonpos hs2n]
        have := le_abs_self (s₁ - s₂); linarith
      · rw [abs_of_nonpos hs1n, abs_of_nonneg hs2p]
        have := neg_le_abs (s₁ - s₂); linarith
      · rw [abs_of_nonpos hs1n, abs_of_nonpos hs2n]
        have := neg_le_abs (s₁ + s₂); linarith
    by_cases h1 : 2 * |s₁| - 1 ≤ 0 <;> by_cases h2' : 2 * |s₂| - 1 ≤ 0
    · rw [max_eq_left h1, max_eq_left h2']; norm_num
    · push Not at h2'; rw [max_eq_left h1, max_eq_right h2'.le]; linarith
    · push Not at h1; rw [max_eq_right h1.le, max_eq_left h2']; linarith
    · push Not at h1 h2'; rw [max_eq_right h1.le, max_eq_right h2'.le]; linarith

/-- Global bootstrap in all dimensions and codimensions: any subspace `V ⊆ ℓ_∞^N` with
`distanceToSupSpace V < 3 / 2` admits a `Q_n^∘`-packing basis. -/
lemma hasPackingBasis_of_distance_lt_three_halves {N : ℕ} {V : Submodule ℝ (Fin N → ℝ)}
    (hd : distanceToSupSpace V < (3 / 2 : ℝ)) :
    ∃ v : Fin (Module.finrank ℝ V) → V,
      (∀ i, ‖v i‖ = 1) ∧
      ∀ j : Fin N, (∑ i, max (0 : ℝ) (2 * |(v i : Fin N → ℝ) j| - 1)) ≤ 1 := by
  classical
  set n : ℕ := Module.finrank ℝ V
  obtain ⟨r, ⟨T, rfl⟩, hr_lt⟩ := exists_lt_of_csInf_lt (distSet_nonempty V) hd
  let e : Fin n → (Fin n → ℝ) := fun i => Pi.single i (1 : ℝ)
  have he_norm : ∀ i : Fin n, ‖e i‖ = 1 := fun i => by
    rw [Pi.norm_def]
    have hsup : (Finset.univ.sup fun k : Fin n => ‖e i k‖₊) = 1 := by
      apply le_antisymm
      · refine Finset.sup_le fun k _ => ?_
        dsimp [e]; by_cases hki : k = i <;> simp [hki]
      · have hle := Finset.le_sup (f := fun k : Fin n => ‖e i k‖₊) (Finset.mem_univ i)
        simpa [e, Pi.single_apply] using hle
    rw [hsup]; norm_num
  have hTe_pos : ∀ i : Fin n, 0 < ‖T.symm (e i)‖ := fun i => by
    refine norm_pos_iff.mpr fun h0 => ?_
    have he0 : e i = 0 := T.symm.injective (by simpa using h0)
    have h1 := he_norm i
    rw [he0, norm_zero] at h1
    norm_num at h1
  have hinv_le : ∀ i : Fin n, ‖T.symm (e i)‖⁻¹ ≤ ‖T.toContinuousLinearMap‖ := fun i => by
    have h1 : (1 : ℝ) ≤ ‖T.toContinuousLinearMap‖ * ‖T.symm (e i)‖ := by
      calc
        (1 : ℝ) = ‖e i‖ := (he_norm i).symm
        _ = ‖T (T.symm (e i))‖ := by rw [T.apply_symm_apply]
        _ ≤ ‖T.toContinuousLinearMap‖ * ‖T.symm (e i)‖ :=
          T.toContinuousLinearMap.le_opNorm (T.symm (e i))
    have hpos := hTe_pos i
    have hmul : ‖T.symm (e i)‖⁻¹ * ‖T.symm (e i)‖ ≤
        ‖T.toContinuousLinearMap‖ * ‖T.symm (e i)‖ := by
      rwa [inv_mul_cancel₀ hpos.ne']
    exact le_of_mul_le_mul_right hmul hpos
  let v : Fin n → V := fun i => ‖T.symm (e i)‖⁻¹ • T.symm (e i)
  have hv_norm : ∀ i : Fin n, ‖v i‖ = 1 := fun i => by
    have hpos : 0 < ‖(T.symm (e i) : Fin N → ℝ)‖ := hTe_pos i
    dsimp [v]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
  refine ⟨v, hv_norm, fun j => ?_⟩
  let S : Finset (Fin n) := Finset.univ.filter (fun i => (1 / 2 : ℝ) < |((v i : Fin N → ℝ) j)|)
  have hsum_eq : (∑ i : Fin n, max (0 : ℝ) (2 * |((v i : Fin N → ℝ) j)| - 1)) =
      ∑ i ∈ S, (2 * |((v i : Fin N → ℝ) j)| - 1) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin n => (1 / 2 : ℝ) < |((v i : Fin N → ℝ) j)|)]
    have h1 : ∑ i ∈ S, max (0 : ℝ) (2 * |((v i : Fin N → ℝ) j)| - 1) =
        ∑ i ∈ S, (2 * |((v i : Fin N → ℝ) j)| - 1) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hgt : (1 / 2 : ℝ) < |((v i : Fin N → ℝ) j)| := (Finset.mem_filter.mp hi).2
      exact max_eq_right (by linarith)
    have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ (1 / 2 : ℝ) < |((v i : Fin N → ℝ) j)|),
        max (0 : ℝ) (2 * |((v i : Fin N → ℝ) j)| - 1) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hle : |((v i : Fin N → ℝ) j)| ≤ 1 / 2 := not_lt.mp (Finset.mem_filter.mp hi).2
      exact max_eq_left (by linarith)
    change (∑ i ∈ S, max (0 : ℝ) (2 * |((v i : Fin N → ℝ) j)| - 1)) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ (1 / 2 : ℝ) < |((v i : Fin N → ℝ) j)|),
          max (0 : ℝ) (2 * |((v i : Fin N → ℝ) j)| - 1)) = _
    rw [h1, h2, add_zero]
  rw [hsum_eq]
  by_cases hcard0 : S.card = 0
  · rw [Finset.card_eq_zero.mp hcard0]; norm_num
  · by_cases hcard1 : S.card = 1
    · obtain ⟨i₀, hS1⟩ := Finset.card_eq_one.mp hcard1
      rw [hS1, Finset.sum_singleton]
      have hj : |((v i₀ : Fin N → ℝ) j)| ≤ 1 :=
        (pi_coord_abs_le_norm (v i₀ : Fin N → ℝ) j).trans (hv_norm i₀).le
      linarith
    · have hcard2 : (2 : ℝ) ≤ (S.card : ℝ) := by
        have : 2 ≤ S.card := by omega
        exact_mod_cast this
      let ε : Fin n → ℝ := fun i => if 0 ≤ (v i : Fin N → ℝ) j then 1 else -1
      let z : Fin n → ℝ := fun i => if i ∈ S then ε i * ‖T.symm (e i)‖⁻¹ else 0
      have hz_norm : ‖z‖ ≤ ‖T.toContinuousLinearMap‖ := by
        rw [pi_norm_le_iff_of_nonneg (ContinuousLinearMap.opNorm_nonneg _)]
        intro i
        rw [Real.norm_eq_abs]
        dsimp [z]
        split_ifs
        · rw [abs_mul]
          have hε : |ε i| = 1 := by dsimp [ε]; split_ifs <;> norm_num
          have hpos : 0 < ‖(T.symm (e i) : Fin N → ℝ)‖ := hTe_pos i
          rw [hε, one_mul, abs_of_pos (inv_pos.mpr hpos)]
          exact hinv_le i
        · rw [abs_zero]; exact ContinuousLinearMap.opNorm_nonneg _
      have hTz : T.symm z = ∑ i ∈ S, ε i • v i := by
        have hz_sum : z = ∑ i ∈ S, (ε i * ‖T.symm (e i)‖⁻¹) • e i := by
          ext k
          by_cases hk : k ∈ S
          · simp [z, e, hk, Pi.single_apply]
          · simp [z, e, hk, Pi.single_apply]
        rw [hz_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, mul_smul]
      have hsum_le : ∑ i ∈ S, |((v i : Fin N → ℝ) j)| ≤ 3 / 2 := by
        have hcoord : ∑ i ∈ S, |((v i : Fin N → ℝ) j)| = ((T.symm z : V) : Fin N → ℝ) j := by
          rw [hTz]
          simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp [ε]
          split_ifs with h
          · rw [one_mul, abs_of_nonneg h]
          · push Not at h; rw [neg_one_mul, abs_of_neg h]
        calc
          ∑ i ∈ S, |((v i : Fin N → ℝ) j)| = ((T.symm z : V) : Fin N → ℝ) j := hcoord
          _ ≤ |((T.symm z : V) : Fin N → ℝ) j| := le_abs_self _
          _ ≤ ‖T.symm z‖ := pi_coord_abs_le_norm (T.symm z : Fin N → ℝ) j
          _ ≤ ‖T.symm.toContinuousLinearMap‖ * ‖z‖ := T.symm.toContinuousLinearMap.le_opNorm z
          _ ≤ ‖T.symm.toContinuousLinearMap‖ * ‖T.toContinuousLinearMap‖ :=
            mul_le_mul_of_nonneg_left hz_norm (ContinuousLinearMap.opNorm_nonneg _)
          _ = ‖T.toContinuousLinearMap‖ * ‖T.symm.toContinuousLinearMap‖ := mul_comm _ _
          _ ≤ 3 / 2 := hr_lt.le
      have hlin : ∑ i ∈ S, (2 * |((v i : Fin N → ℝ) j)| - 1) =
          2 * (∑ i ∈ S, |((v i : Fin N → ℝ) j)|) - (S.card : ℝ) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hlin]
      linarith

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2610_06141.main := by
  intro h1 h2 N V hV lam hlam
  by_cases hpack : ∃ v : Fin (Module.finrank ℝ V) → V,
      (∀ i, ‖v i‖ = 1) ∧
      ∀ j : Fin N, (∑ i, max (0 : ℝ) (2 * |(v i : Fin N → ℝ) j| - 1)) ≤ 1
  · exact conjecture_of_hasPackingBasis hV hpack hlam
  · by_cases hd : distanceToSupSpace V < (3 / 2 : ℝ)
    · exact conjecture_of_hasPackingBasis hV (hasPackingBasis_of_distance_lt_three_halves hd) hlam
    · push Not at hd
      have hpos : 0 < Module.finrank ℝ V := finrank_pos_of_ne_bot hV
      by_cases hn1 : Module.finrank ℝ V = 1
      · exact absurd (hasPackingBasis_of_finrank_one hn1) hpack
      · by_cases hn2 : Module.finrank ℝ V = 2
        · exact absurd (hasPackingBasis_of_finrank_two hn2) hpack
        · by_cases hn3 : Module.finrank ℝ V = 3
          · exact h1 N V hn3 hpack hd hlam
          · have hn4 : 4 ≤ Module.finrank ℝ V := by omega
            exact h2 N V hn4 hpack hd hlam

end OMA.R_arxiv_2610_06141_R3
