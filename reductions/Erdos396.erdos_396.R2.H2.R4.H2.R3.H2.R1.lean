import OMAReductions.R_Erdos396_erdos_396_R2_H2_R4_H2_R3

namespace OMA.R_Erdos396_erdos_396_R2_H2_R4_H2_R3_H2_R1

open Finset
open scoped Classical

/-- A uniform positive lower density for each individual residue. -/
def H1 : Prop :=
  ∃ D : ℕ, 1 ≤ D ∧ ∀ B M r i : ℕ, i + 1 < M → 2 * i + 2 ≤ B → 1 ≤ r →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ N : ℕ, ∀ T ≥ N, T ≤ D * ((range T).filter fun t =>
      ∀ p : ℕ, p.Prime → B < p → T < p ^ (r + 1) →
        (M * (t + 1) - 1) % p = i →
          ∃ j : ℕ, 2 ≤ j ∧ p ^ j ≤ 2 * ((M * (t + 1) - 1) % p ^ j)).card

/-- For the finite family of shifts, an intersection lower bound in terms
of the product of its marginal counts, with a factor two loss per shift. -/
def H2 : Prop :=
  ∀ k B M r : ℕ, k + 1 < M → 2 * k + 2 ≤ B → 1 ≤ r →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ N : ℕ, ∀ T ≥ N,
    let A := fun i : ℕ => ((range T).filter fun t =>
      ∀ p : ℕ, p.Prime → B < p → T < p ^ (r + 1) →
        (M * (t + 1) - 1) % p = i →
          ∃ j : ℕ, 2 ≤ j ∧ p ^ j ≤ 2 * ((M * (t + 1) - 1) % p ^ j))
    (∏ i ∈ range (k + 1), (A i).card) ≤
      2 ^ (k + 1) * T ^ k *
        ((range T).filter fun t => ∀ i ≤ k, t ∈ A i).card

/-- Choose scales at which the floor, square-root and geometric losses
fit inside any prescribed positive density. -/
def H3 : Prop :=
  ∀ k L : ℕ, 0 < L → ∃ B : ℕ, 2 * k + 2 ≤ B ∧
    ∀ M : ℕ, ∃ r : ℕ, 1 ≤ r ∧ ∃ N : ℕ, ∀ T ≥ N,
      (((k + 1) * (T / B + Nat.sqrt (M * T) + 1) : ℕ) : ℚ) +
        12 * (k + 1) * T * (2 / 3 : ℚ) ^ r < T / (L : ℚ)

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R2_H2_R4_H2_R3.H2 := by
  intro hSingle hJoint hScale k
  obtain ⟨D, hD, hSingle⟩ := hSingle
  let L := D ^ (k + 1) * 2 ^ (k + 1)
  have hL : 0 < L := by dsimp [L]; positivity
  obtain ⟨B, hB, hScale⟩ := hScale k L hL
  refine ⟨B, hB, ?_⟩
  intro M hM hSmooth
  obtain ⟨r, hr, N, hN⟩ := hScale M
  obtain ⟨J, hJ⟩ := hJoint k B M r hM hB hr hSmooth
  have hs (i : Fin (k + 1)) := hSingle B M r i.val (by omega) (by omega) hr hSmooth
  choose bound hb using hs
  let T := 1 + N + J + ∑ i : Fin (k + 1), bound i
  have hT : 0 < T := by dsimp [T]; omega
  let A := fun i : ℕ => ((range T).filter fun t =>
      ∀ p : ℕ, p.Prime → B < p → T < p ^ (r + 1) →
        (M * (t + 1) - 1) % p = i →
          ∃ j : ℕ, 2 ≤ j ∧ p ^ j ≤ 2 * ((M * (t + 1) - 1) % p ^ j))
  let G := (range T).filter fun t => ∀ i ≤ k, t ∈ A i
  have hprod : T ^ (k + 1) ≤ D ^ (k + 1) * ∏ i ∈ range (k + 1), (A i).card := by
    calc
      _ = ∏ _i ∈ range (k + 1), T := by simp
      _ ≤ ∏ i ∈ range (k + 1), (D * (A i).card) := by
        apply prod_le_prod'
        intro i hi
        let a : Fin (k + 1) := ⟨i, mem_range.mp hi⟩
        have hx := single_le_sum (f := bound) (fun _ _ => Nat.zero_le _) (mem_univ a)
        exact hb a T (by dsimp [T]; omega)
      _ = _ := by simp [prod_mul_distrib]
  have hJoint' : (∏ i ∈ range (k + 1), (A i).card) ≤
      2 ^ (k + 1) * T ^ k * G.card := hJ T (by dsimp [T]; omega)
  have hcancel : T ^ k * T ≤ T ^ k * (L * G.card) := by
    calc
      _ = T ^ (k + 1) := (pow_succ _ _).symm
      _ ≤ _ := hprod.trans (Nat.mul_le_mul_left _ hJoint')
      _ = _ := by dsimp [L]; ring
  have hcount := Nat.le_of_mul_le_mul_left hcancel (pow_pos hT k)
  refine ⟨r, T, hr, G, filter_subset _ _, (hN T (by dsimp [T]; omega)).trans_le ?_, ?_⟩
  · apply (div_le_iff₀ (by exact_mod_cast hL : (0 : ℚ) < L)).2
    rw [mul_comm]
    exact_mod_cast hcount
  · intro t ht p hp hpB hpT n hn
    have ha := (mem_filter.mp ht).2 (n % p) hn
    exact (mem_filter.mp ha).2 p hp hpB hpT rfl

end OMA.R_Erdos396_erdos_396_R2_H2_R4_H2_R3_H2_R1
