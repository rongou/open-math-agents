import OMAReductions.R_Erdos396_erdos_396_R2_H2_R5_H2_R3

/-! Extend smooth windows one offset at a time using a lower correlation estimate. -/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R5_H2_R3_H1_R1

open Finset
open scoped Classical

/-- One affine form has a positive density of smooth values. -/
def H1 : Prop := ∀ i : ℕ, ∃ A : ℕ, 0 < A ∧ ∀ M : ℕ, i + 1 < M →
  ∃ T₀ : ℕ, ∀ T ≥ T₀, T ≤ A * ((range T).filter (fun t =>
    ∀ p : ℕ, p.Prime → p ∣ M * (t + 1) - 1 - i → p * p ≤ 2 * (M * (t + 1) - 1))).card

/-- The joint frequency of a smooth prefix and its next smooth offset is
bounded below by a fixed multiple of the product of their frequencies. -/
def H2 : Prop := ∀ k : ℕ, ∃ C : ℕ, 0 < C ∧ ∀ M : ℕ, k + 2 < M →
  ∃ T₀ : ℕ, ∀ T ≥ T₀,
    let P := fun (i t : ℕ) => ∀ p : ℕ, p.Prime → p ∣ M * (t + 1) - 1 - i →
      p * p ≤ 2 * (M * (t + 1) - 1)
    ((range T).filter (fun t => ∀ i ≤ k, P i t)).card *
      ((range T).filter (P (k + 1))).card ≤
      C * T * ((range T).filter (fun t => (∀ i ≤ k, P i t) ∧ P (k + 1) t)).card

lemma combine_counts {T A B C x y z : ℕ} (ht : 0 < T)
    (hx : T ≤ B * x) (hy : T ≤ A * y) (hz : x * y ≤ C * T * z) :
    T ≤ B * A * C * z := by
  apply Nat.le_of_mul_le_mul_left _ ht
  calc T * T ≤ (B * x) * (A * y) := Nat.mul_le_mul hx hy
       _ = (B * A) * (x * y) := by ring
       _ ≤ (B * A) * (C * T * z) := Nat.mul_le_mul_left _ hz
       _ = T * (B * A * C * z) := by ring

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R5_H2_R3.H1 := by
  classical
  intro single corr k
  let P := fun (M i t : ℕ) => ∀ p : ℕ, p.Prime → p ∣ M * (t + 1) - 1 - i →
    p * p ≤ 2 * (M * (t + 1) - 1)
  have density : ∃ D : ℕ, 0 < D ∧ ∀ M : ℕ, k + 1 < M → ∃ N : ℕ, ∀ T ≥ N,
      T ≤ D * ((range T).filter (fun t => ∀ i ≤ k, P M i t)).card := by
    induction k with
    | zero =>
      obtain ⟨A, hA, ha⟩ := single 0
      exact ⟨A, hA, by simpa [P] using ha⟩
    | succ k ih =>
      obtain ⟨B, hB, hb⟩ := ih
      obtain ⟨A, hA, ha⟩ := single (k + 1)
      obtain ⟨C, hC, hc⟩ := corr k
      refine ⟨B * A * C, by positivity, fun M hm => ?_⟩
      obtain ⟨N, hn⟩ := hb M (by omega)
      obtain ⟨L, hl⟩ := ha M hm
      obtain ⟨K, hk⟩ := hc M hm
      refine ⟨N + L + K + 1, fun T ht => ?_⟩
      have join := hk T (by omega)
      have eqv (t : ℕ) : ((∀ i ≤ k, P M i t) ∧ P M (k + 1) t) ↔
          (∀ i ≤ k + 1, P M i t) := by
        constructor
        · rintro ⟨h, hlast⟩ i hi
          rcases Nat.lt_or_eq_of_le hi with hlt | rfl
          · exact h i (by omega)
          · exact hlast
        · intro h
          exact ⟨fun i hi => h i (by omega), h _ le_rfl⟩
      change _ * _ ≤ C * T *
        ((range T).filter (fun t => (∀ i ≤ k, P M i t) ∧ P M (k + 1) t)).card at join
      simp only [eqv] at join
      exact combine_counts (by omega) (hn T (by omega)) (hl T (by omega)) join
  obtain ⟨D, hD, hd⟩ := density
  refine ⟨D, hD, fun M hm s => ?_⟩
  obtain ⟨N, hn⟩ := hd M hm
  refine ⟨N, fun T ht => (hn T ht).trans (Nat.mul_le_mul_left _ (card_le_card ?_))⟩
  intro t ht
  obtain ⟨ht, h⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨ht, fun i hi p hp _ hdvd => h i hi p hp hdvd⟩

end OMA.R_Erdos396_erdos_396_R2_H2_R5_H2_R3_H1_R1
