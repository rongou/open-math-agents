import OMAReductions.R_Erdos142_erdos_142_variants_lower_R7_H1_R3_H2_R1

/-! Transfer the sparse interval bound to progression counting in cyclic groups. -/
namespace OMA.R_Erdos142_erdos_142_variants_lower_R7_H1_R3_H2_R1_H2_R1

open Erdos142 Filter Finset
open scoped Topology

/-- Embed an extremal interval set in a cyclic group of four times its length.
Every modular progression in the image has zero common difference. -/
def H1 : Prop :=
  ∀ k N : ℕ, 3 ≤ k → 0 < N →
    ∃ A : Finset (ZMod (4 * N)), A.card = r k N ∧
      ∀ a d : ZMod (4 * N), (∀ i : Fin k, a + (i.val : ZMod (4 * N)) * d ∈ A) → d = 0

/-- At inverse-square logarithmic density, the total number of progressions,
including constant ones, eventually exceeds the group order. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
    let M := 4 * 2 ^ n
    ∀ A : Finset (ZMod M), δ * (M : ℝ) ≤ (n : ℝ) ^ 2 * A.card →
      ∃ P : Finset (ZMod M × ZMod M), M < P.card ∧
        ∀ p ∈ P, ∀ i : Fin k, p.1 + (i.val : ZMod M) * p.2 ∈ A

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R7_H1_R3_H2_R1.H2 := by
  intro embed count k hk
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨B, hB⟩ := eventually_atTop.1 (count k hk (ε / 4) (by positivity))
  refine ⟨B, fun j hj => ?_⟩
  let n := 2 ^ j
  let N := 2 ^ n
  have hn : B ≤ n := hj.trans (Nat.le_of_lt (Nat.lt_two_pow_self))
  have hN : 0 < N := by dsimp [N]; positivity
  obtain ⟨A, hA, hfree⟩ := embed k N hk hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  change (n : ℝ) ^ 2 * ((r k N : ℝ) / (2 : ℝ) ^ n) < ε
  have hcast : (N : ℝ) = (2 : ℝ) ^ n := by simp [N]
  rw [← hcast, ← mul_div_assoc]
  apply (div_lt_iff₀ (show 0 < (N : ℝ) by exact_mod_cast hN)).2
  by_contra! h
  have hd : ε / 4 * ((4 * N : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 * A.card := by
    rw [hA, Nat.cast_mul, Nat.cast_ofNat]
    linarith
  obtain ⟨P, hP, hall⟩ := hB n hn A hd
  haveI : NeZero (4 * N) := ⟨by omega⟩
  have hinj : Set.InjOn Prod.fst (↑P : Set (ZMod (4 * N) × ZMod (4 * N))) := by
    intro p hp q hq heq
    exact Prod.ext heq ((hfree _ _ (hall p hp)).trans (hfree _ _ (hall q hq)).symm)
  have hcard := Finset.card_le_card_of_injOn Prod.fst (t := (univ : Finset (ZMod (4 * N))))
    (fun _ _ => mem_univ _) hinj
  simp only [card_univ, ZMod.card] at hcard
  exact (Nat.not_lt_of_ge hcard) hP

end OMA.R_Erdos142_erdos_142_variants_lower_R7_H1_R3_H2_R1_H2_R1
