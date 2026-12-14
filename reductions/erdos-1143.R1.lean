import OMAStatements.S_erdos_1143
import Mathlib

/-!
# Erdős Problem 1143 — Reduction R1 (Dissociated vs. Additively Dependent Prime Sets)

Credit: @bigdegenenergy

Erdős Problem 1143 (in the form of Green–Ruzsa Conjecture 1.5, arXiv:1712.02108, originating from
Erdős–Selfridge [Er78, §6]) asks for an exponent loss `γ α → 0` as `α → ∞` such that, for every
`α > 2` and every nonempty finite set `P` of primes with largest prime `p_u`, every interval of
`⌊α p_u⌋` consecutive positive integers contains `≫_α |P|^(1 - γ α)` multiples of elements of `P`.

Ruzsa (1995) and Green–Ruzsa (2017) showed that an exponent loss `γ α > 0` is forced only because
prime sets `P` can carry rich additive dependencies (e.g. Freiman-homomorphic projections of
high-dimensional grids `ℤ^d`, creating many overlapping cycles among differences in `P`). Even for
four primes `{101, 103, 107, 109}` with `101 + 109 = 103 + 107`, a single 4-cycle of multiples drops
`F_{⌊α p_u⌋}(P)` from `|P| + 1 = 5` down to `|P| = 4`.

By contrast, when `P` is *dissociated* in the classical additive-combinatorial sense — i.e.,
distinct subsets of `P` have distinct sums (`∀ A B ⊆ P, A.sum id = B.sum id → A = B`) — no cycle of
prime-step differences can close without repeating an edge, and the unattenuated Erdős–Selfridge
linear lower bound `|P| + 1 ≤ F_{⌊α p_u⌋}(P)` holds unconditionally for all `α > 2` (with exponent
loss `0` and constant `1`, and arbitrarily large dissociated sets of primes exist even inside dyadic
intervals `[p_u / 2, p_u]`).

This reduction splits Erdős Problem 1143 into:
* `H1`: the sharp unconditional linear lower bound `|P| + 1 ≤ F ⌊α * p_u⌋₊ P` for all `α > 2` and
  all nonempty dissociated finite sets `P` of primes (provable now via acyclicity of the
  consecutive-multiple difference graph);
* `H2`: the open Green–Ruzsa sublinear power-saving bound `c * |P|^(1 - γ α) ≤ F ⌊α * p_u⌋₊ P`
  with `γ α → 0` restricted to nonempty finite sets `P` of primes possessing a nontrivial
  subset-sum collision (`∃ A B ⊆ P, A.sum id = B.sum id ∧ A ≠ B`).

To combine `H1` and `H2` into the full conjecture, one cannot use `γ` directly (since `γ α` from
`H2` could take negative values where `|P|^(1 - γ α)` exceeds the linear regime `|P| + 1` of `H1`);
replacing `γ α` by `max (γ α) 0` preserves `Tendsto · atTop (𝓝 0)` while `min c 1` and monotonicity
of `Real.rpow` on `[1, ∞)` unify both regimes.
-/

namespace OMA.R_erdos_1143_R1

open Filter
open scoped Topology

/-- `H1` (dissociated special case): for every `α > 2` and every nonempty finite set `P` of primes
with distinct subset sums, every interval of `⌊α p_u⌋₊` consecutive positive integers contains at
least `|P| + 1` multiples of elements of `P`. -/
def H1 : Prop :=
  ∀ α : ℝ, 2 < α →
    ∀ (P : Finset ℕ) (hP : P.Nonempty), (∀ p ∈ P, p.Prime) →
      (∀ A B : Finset ℕ, A ⊆ P → B ⊆ P → A.sum id = B.sum id → A = B) →
      P.card + 1 ≤ OMA.S_erdos_1143.F ⌊α * (P.max' hP : ℝ)⌋₊ P

/-- `H2` (additively dependent remainder): the Green–Ruzsa power-saving lower bound for nonempty
finite sets `P` of primes possessing a nontrivial subset-sum collision. -/
def H2 : Prop :=
  ∃ γ : ℝ → ℝ, Tendsto γ atTop (𝓝 0) ∧
    ∀ α : ℝ, 2 < α → ∃ c : ℝ, 0 < c ∧
      ∀ (P : Finset ℕ) (hP : P.Nonempty), (∀ p ∈ P, p.Prime) →
        (∃ A B : Finset ℕ, A ⊆ P ∧ B ⊆ P ∧ A.sum id = B.sum id ∧ A ≠ B) →
        c * (P.card : ℝ) ^ (1 - γ α) ≤ (OMA.S_erdos_1143.F ⌊α * (P.max' hP : ℝ)⌋₊ P : ℝ)

lemma tendsto_max_zero {γ : ℝ → ℝ} (hγ : Tendsto γ atTop (𝓝 0)) :
    Tendsto (fun α => max (γ α) 0) atTop (𝓝 0) := by
  simpa using hγ.sup_nhds (tendsto_const_nhds (x := (0 : ℝ)))

lemma rpow_bound_of_linear {m f : ℕ} (hm : 1 ≤ m) {c g : ℝ} (hlin : m + 1 ≤ f) :
    min c 1 * (m : ℝ) ^ (1 - max g 0) ≤ (f : ℝ) := by
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := by positivity
  have hexp : 1 - max g 0 ≤ 1 := by linarith [le_max_right g 0]
  have hrpow_nonneg : 0 ≤ (m : ℝ) ^ (1 - max g 0) := Real.rpow_nonneg hm_nonneg _
  have hrpow_le : (m : ℝ) ^ (1 - max g 0) ≤ (m : ℝ) := by
    calc
      (m : ℝ) ^ (1 - max g 0) ≤ (m : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hm_real hexp
      _ = (m : ℝ) := Real.rpow_one (m : ℝ)
  have hmul_le : min c 1 * (m : ℝ) ^ (1 - max g 0) ≤ 1 * (m : ℝ) ^ (1 - max g 0) :=
    mul_le_mul_of_nonneg_right (min_le_right c 1) hrpow_nonneg
  have hf_real : (m : ℝ) + 1 ≤ (f : ℝ) := by exact_mod_cast hlin
  linarith

lemma rpow_bound_of_sublinear {m f : ℕ} (hm : 1 ≤ m) {c g : ℝ} (hc : 0 < c)
    (hsub : c * (m : ℝ) ^ (1 - g) ≤ (f : ℝ)) :
    min c 1 * (m : ℝ) ^ (1 - max g 0) ≤ (f : ℝ) := by
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := by positivity
  have hexp : 1 - max g 0 ≤ 1 - g := by linarith [le_max_left g 0]
  have hrpow_nonneg : 0 ≤ (m : ℝ) ^ (1 - max g 0) := Real.rpow_nonneg hm_nonneg _
  have hrpow_le : (m : ℝ) ^ (1 - max g 0) ≤ (m : ℝ) ^ (1 - g) :=
    Real.rpow_le_rpow_of_exponent_le hm_real hexp
  calc
    min c 1 * (m : ℝ) ^ (1 - max g 0) ≤ c * (m : ℝ) ^ (1 - max g 0) :=
      mul_le_mul_of_nonneg_right (min_le_left c 1) hrpow_nonneg
    _ ≤ c * (m : ℝ) ^ (1 - g) :=
      mul_le_mul_of_nonneg_left hrpow_le hc.le
    _ ≤ (f : ℝ) := hsub

theorem main : H1 → H2 → type_of% @OMA.S_erdos_1143.main := by
  intro h1 h2
  rcases h2 with ⟨γ, hγ, h2_bound⟩
  refine ⟨fun α => max (γ α) 0, tendsto_max_zero hγ, ?_⟩
  intro α hα
  rcases h2_bound α hα with ⟨c, hc, hc_bound⟩
  refine ⟨min c 1, lt_min hc zero_lt_one, ?_⟩
  intro P hP hPrime
  have hcard : 1 ≤ P.card := Finset.Nonempty.card_pos hP
  by_cases hDiss : ∀ A B : Finset ℕ, A ⊆ P → B ⊆ P → A.sum id = B.sum id → A = B
  · exact rpow_bound_of_linear hcard (h1 α hα P hP hPrime hDiss)
  · push Not at hDiss
    rcases hDiss with ⟨A, B, hA, hB, hsum, hne⟩
    exact rpow_bound_of_sublinear hcard hc (hc_bound P hP hPrime ⟨A, B, hA, hB, hsum, hne⟩)

end OMA.R_erdos_1143_R1
