import OMAStatements.S_mo_55737
import Mathlib.Order.SuccPred.Archimedean
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-!
# Reduction of MO-55737: Deterministic Two-Sided Bounds vs Positive-Density Regime

Credit: @bigdegenenergy

We decompose MO-55737 into:
* `H1`: Deterministic two-sided bounds on `attainable n` valid at every length `n` —
  an explicit linear lower bound `2 * (n + 1)` (attained e.g. by torus-knot presentations
  `⟨a, b | a^p = b^q⟩` with `p + q = n + 1`, resolving the entire subexponential and
  critical-threshold regime `ε ≥ 1 / 2`) together with the sharp Moore / birthday-paradox
  prefix-uniqueness upper bound `4 * 3 ^ ((n + 1) / 2)`.
* `H2`: The complementary positive-density Gromov-Ollivier regime (`0 < d < 1 / 2`),
  asserting eventual existence of normal subgroups avoiding short relations with at least
  `3 ^ (d * n)` relations of length `n + 1`.
-/

namespace OMA.R_mo_55737_R2

open OMA.S_mo_55737 Classical Filter

-- Classical deterministic sandwich on attainable shortest-relation counts for all n:
-- explicit presentations give at least 2 * (n + 1) relations of length n + 1, while
-- prefix uniqueness gives the sharp birthday-paradox upper bound 4 * 3 ^ ((n + 1) / 2).
def H1 : Prop :=
  ∀ n : ℕ, (∃ m ∈ attainable n, 2 * (n + 1) ≤ m) ∧
    ∀ m ∈ attainable n, m ≤ 4 * 3 ^ ((n + 1) / 2)

-- Gromov-Ollivier positive-density lower bound: for every density 0 < d < 1 / 2,
-- eventually there exists an attainable count at length n + 1 of size at least 3 ^ (d * n).
def H2 : Prop :=
  ∀ d : ℝ, 0 < d → d < 1 / 2 → ∀ᶠ n : ℕ in Filter.atTop,
    ∃ m ∈ attainable n, (3 : ℝ) ^ (d * n) ≤ (m : ℝ)

lemma exists_extremizer_with_linear_lower (h1 : H1) (n : ℕ) :
    ∃ K : Subgroup F, K.Normal ∧ noShort K n ∧
      IsGreatest (attainable n) (relationCount K n) ∧
      2 * (n + 1) ≤ relationCount K n := by
  obtain ⟨⟨m₀, hm₀_mem, hm₀_ge⟩, hub⟩ := h1 n
  have hbdd : BddAbove (attainable n) := ⟨4 * 3 ^ ((n + 1) / 2), hub⟩
  obtain ⟨M, hM⟩ := hbdd.exists_isGreatest_of_nonempty ⟨m₀, hm₀_mem⟩
  obtain ⟨K, hK_norm, hK_short, hK_cnt⟩ := hM.1
  refine ⟨K, hK_norm, hK_short, hK_cnt.symm ▸ hM, ?_⟩
  rw [hK_cnt]
  exact hm₀_ge.trans (hM.2 hm₀_mem)

lemma tendsto_subexponential_regime (f : ℕ → ℕ)
    (hf : ∀ n, 2 * (n + 1) ≤ f n) {ε : ℝ} (hε : 1 / 2 ≤ ε) :
    Tendsto (fun n : ℕ => (f n : ℝ) / (3 : ℝ) ^ (((1 : ℝ) / 2 - ε) * n))
      atTop atTop := by
  have hlin : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  refine tendsto_atTop_mono (fun n => ?_) hlin
  have hexp_nonpos : ((1 : ℝ) / 2 - ε) * (n : ℝ) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg n)
  have hpow_pos : 0 < (3 : ℝ) ^ (((1 : ℝ) / 2 - ε) * n) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hpow_le_one : (3 : ℝ) ^ (((1 : ℝ) / 2 - ε) * n) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) hexp_nonpos
  have hfn : (n : ℝ) ≤ (f n : ℝ) := by
    have hnat : n ≤ f n := by
      have := hf n
      omega
    exact_mod_cast hnat
  exact (le_div_iff₀ hpow_pos).2 (by nlinarith)

lemma tendsto_positive_density_regime (f : ℕ → ℕ)
    (hmax : ∀ n, IsGreatest (attainable n) (f n)) (h2 : H2)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1 / 2) :
    Tendsto (fun n : ℕ => (f n : ℝ) / (3 : ℝ) ^ (((1 : ℝ) / 2 - ε) * n))
      atTop atTop := by
  let d : ℝ := (1 : ℝ) / 2 - ε / 2
  have hd_pos : 0 < d := by dsimp [d]; linarith
  have hd_lt : d < 1 / 2 := by dsimp [d]; linarith
  have harg : Tendsto (fun n : ℕ => (ε / 2) * (n : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop
  have hexp : Tendsto (fun n : ℕ => (3 : ℝ) ^ ((ε / 2) * n)) atTop atTop :=
    (tendsto_rpow_atTop_of_base_gt_one 3 (by norm_num)).comp harg
  refine tendsto_atTop_mono' atTop ?_ hexp
  filter_upwards [h2 d hd_pos hd_lt] with n ⟨m, hm_mem, hm_ge⟩
  have hm_le : (m : ℝ) ≤ (f n : ℝ) := by
    exact_mod_cast (hmax n).2 hm_mem
  have hfn_ge : (3 : ℝ) ^ (d * n) ≤ (f n : ℝ) := hm_ge.trans hm_le
  have hpow_pos : 0 < (3 : ℝ) ^ (((1 : ℝ) / 2 - ε) * n) :=
    Real.rpow_pos_of_pos (by norm_num) _
  rw [le_div_iff₀ hpow_pos, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
  have hexp_eq : (ε / 2) * (n : ℝ) + ((1 : ℝ) / 2 - ε) * n = d * n := by
    dsimp [d]
    ring
  rw [hexp_eq]
  exact hfn_ge

theorem main : H1 → H2 → type_of% @OMA.S_mo_55737.main := by
  intro h1 h2
  choose K hK using exists_extremizer_with_linear_lower h1
  refine ⟨K, fun n => ⟨(hK n).1, (hK n).2.1, (hK n).2.2.1⟩, ?_⟩
  intro ε hε
  rcases le_or_gt ((1 : ℝ) / 2) ε with hge | hlt
  · exact tendsto_subexponential_regime (fun n => relationCount (K n) n)
      (fun n => (hK n).2.2.2) hge
  · exact tendsto_positive_density_regime (fun n => relationCount (K n) n)
      (fun n => (hK n).2.2.1) h2 hε hlt

end OMA.R_mo_55737_R2
