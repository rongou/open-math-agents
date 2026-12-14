import OMAReductions.R_Erdos142_erdos_142_variants_lower_R50_H2_R2
import Mathlib.Combinatorics.Pigeonhole

namespace OMA.R_Erdos142_erdos_142_variants_lower_R50_H2_R2_H2_R1

open Filter Real Finset

/-- Quasipolynomial density bound, with constants depending on the length. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ C c e : ℝ, 0 < C ∧ 0 < c ∧ 0 < e ∧
    ∀ᶠ N : ℕ in atTop, ∀ S : Finset ℕ, S ⊆ Icc 1 N →
      C * exp (-c * (log N) ^ e) * N < S.card →
      ∃ a d : ℕ, 0 < d ∧ ∀ j < k, a + j * d ∈ S

/-- Stretched exponential decay dominates any fixed polynomial. -/
def H2 : Prop :=
  ∀ C c e : ℝ, 0 < C → 0 < c → 0 < e → ∀ m : ℕ,
    ∀ᶠ x : ℝ in atTop, x ^ m * (C * exp (-c * x ^ e)) < 1

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R50_H2_R2.H2 := by
  classical
  intro density decay k hk _
  obtain ⟨C, c, e, hC, hc, he, hdensity⟩ := density k hk
  have hlog : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hdensity, hlog.eventually (decay C c e hC hc he 4),
    eventually_ge_atTop (1 : ℕ)] with N hN hsmall hpos
  intro q hq color
  let B := C * exp (-c * (log N) ^ e)
  change (log N) ^ 4 * B < 1 at hsmall
  have hB : 0 ≤ B := mul_nonneg hC.le (exp_pos _).le
  have hqB := (mul_le_mul_of_nonneg_right hq hB).trans_lt hsmall
  have hp : 0 < (N : ℝ) := by exact_mod_cast hpos
  have htotal : (univ : Finset (Fin q)).card • (B * (N : ℝ)) <
      ((Icc 1 N).card : ℝ) := by
    simpa [nsmul_eq_mul, Nat.card_Icc, ← mul_assoc] using
      (mul_lt_mul_of_pos_right hqB hp)
  obtain ⟨i, _, hi⟩ := Finset.exists_lt_card_fiber_of_nsmul_lt_card_of_maps_to
    (fun x (_ : x ∈ Icc 1 N) => mem_univ (color x)) htotal
  obtain ⟨a, d, hd, h⟩ := hN _ (filter_subset _ _) hi
  have ha : color a = i := by simpa using (mem_filter.mp (h 0 (by omega))).2
  refine ⟨a, d, hd, fun j hj => ?_⟩
  obtain ⟨hm, hi'⟩ := mem_filter.mp (h j hj)
  exact ⟨hm, hi'.trans ha.symm⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R50_H2_R2_H2_R1
