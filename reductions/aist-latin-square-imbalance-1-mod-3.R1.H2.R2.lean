import OMAReductions.R_aist_latin_square_imbalance_1_mod_3_R1
import Mathlib

/-!
This reduction constructs an order-55 Latin square attaining the proposed minimum.
A cyclic square is determined by a permutation of the column labels. For the explicit
permutation below, every nonzero shift has distance 1026 or 1028 and the exact imbalance
is 1320. The arithmetic checks use the finite shift table and its row totals.

Xia, Gomes, Selman and Szeider, arXiv:2603.08322, Theorems 3 and 6, give the lower bound
and establish attainment at the admissible orders through 52. The witness here extends
the range by one order. The reduction leaves the already known small orders and the
unresolved larger orders as its two hypotheses.
-/

namespace LatinCyclicWitness

open OMA.S_aist_latin_square_imbalance_1_mod_3

theorem latin {n : ℕ} [NeZero n] (p : Fin n ≃ Fin n) : IsLatin (fun r c => r + p.symm c) := by
  constructor
  · intro r
    exact (AddGroup.addLeft_bijective r).comp p.symm.bijective
  · intro c
    exact AddGroup.addRight_bijective (p.symm c)

theorem row_dist {n : ℕ} [NeZero n] (p : Fin n ≃ Fin n) (r₁ r₂ : Fin n) :
    rowDist (fun r c => r + p.symm c) r₁ r₂ =
      ∑ a : Fin n, |((p a : ℕ) : ℤ) - ((p (a+(r₁-r₂)) : ℕ) : ℤ)| := by
  classical
  unfold rowDist
  rw [← Equiv.sum_comp p]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  have heq : ∀ c₂ : Fin n,
      r₁ + p.symm (p a) = r₂ + p.symm c₂ ↔ c₂ = p (a+(r₁-r₂)) := by
    intro c₂
    simp only [Equiv.symm_apply_apply]
    constructor
    · intro h
      apply p.symm.injective
      rw [Equiv.symm_apply_apply]
      calc
        p.symm c₂ = r₂ + p.symm c₂ - r₂ := by abel
        _ = r₁ + a - r₂ := by rw [← h]
        _ = a + (r₁-r₂) := by abel
    · rintro rfl
      rw [Equiv.symm_apply_apply]
      abel
  simp_rw [heq]
  rw [Finset.sum_eq_single (p (a+(r₁-r₂)))]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

theorem imbalance_from_table {n : ℕ} [NeZero n] (p : Fin n ≃ Fin n)
    (table : Fin n → ℤ)
    (ht : ∀ t : Fin n, (∑ a : Fin n, |((p a : ℕ) : ℤ) - ((p (a+t) : ℕ) : ℤ)|) = table t)
    (s : ℤ)
    (hs : (∑ r₁ : Fin n, ∑ r₂ : Fin n,
        if r₁ < r₂ then |3 * table (r₁-r₂) - (n : ℤ) * (n+1)| else 0) = s) :
    imbalance (fun r c => r + p.symm c) = (s : ℚ) / 3 := by
  unfold imbalance
  simp_rw [row_dist p, ht]
  have hcast : (∑ r₁ : Fin n, ∑ r₂ : Fin n,
      if r₁ < r₂ then (|3 * table (r₁-r₂) - (n : ℤ) * (n+1)| : ℚ) else 0) =
      ((∑ r₁ : Fin n, ∑ r₂ : Fin n,
        if r₁ < r₂ then |3 * table (r₁-r₂) - (n : ℤ) * (n+1)| else 0 : ℤ) : ℚ) := by
    push_cast
    apply Finset.sum_congr rfl
    intro r₁ _
    apply Finset.sum_congr rfl
    intro r₂ _
    split_ifs <;> simp
  rw [hcast, hs]
  ring

set_option maxRecDepth 14000 in
set_option maxHeartbeats 4500000 in
theorem optimal55 :
    ∃ L : Fin 55 → Fin 55 → Fin 55, IsLatin L ∧
      imbalance L = (4 * 55 * (55 - 1) / 9 : ℚ) := by
  let raw (i : Fin 55) : Fin 55 :=
    ⟨(#[38, 30, 48, 24, 17, 53, 34, 27, 10, 6, 35, 41, 51, 31, 15, 54, 1, 5, 28, 40, 36, 19, 25, 20, 14, 18, 26, 44, 21, 32, 23, 50, 47, 11, 29, 16, 12, 42, 0, 3, 4, 22, 2, 43, 39, 9, 49, 37, 45, 7, 33, 13, 52, 8, 46].getD i.val 0) % 55, Nat.mod_lt _ (by decide)⟩
  let inverse (i : Fin 55) : Fin 55 :=
    ⟨(#[38, 16, 42, 39, 40, 17, 9, 49, 53, 45, 8, 33, 36, 51, 24, 14, 35, 4, 25, 21, 23, 28, 41, 30, 3, 22, 26, 7, 18, 34, 1, 13, 29, 50, 6, 10, 20, 47, 0, 44, 19, 11, 37, 43, 27, 48, 54, 32, 2, 46, 31, 12, 52, 5, 15].getD i.val 0) % 55, Nat.mod_lt _ (by decide)⟩
  let table (i : Fin 55) : ℤ := #[0, 1026, 1026, 1028, 1026, 1026, 1026, 1026, 1026, 1026, 1028, 1026, 1026, 1028, 1026, 1026, 1028, 1028, 1026, 1028, 1028, 1026, 1028, 1026, 1026, 1028, 1026, 1026, 1026, 1026, 1028, 1026, 1026, 1028, 1026, 1028, 1028, 1026, 1028, 1028, 1026, 1026, 1028, 1026, 1026, 1028, 1026, 1026, 1026, 1026, 1026, 1026, 1028, 1026, 1026].getD i.val 0
  have hLeft : Function.LeftInverse inverse raw := by
    intro t
    fin_cases t <;> decide +kernel
  have hRight : Function.RightInverse inverse raw := by
    intro t
    fin_cases t <;> decide +kernel
  let p : Fin 55 ≃ Fin 55 := ⟨raw, inverse, hLeft, hRight⟩
  have htable : ∀ t : Fin 55,
      (∑ a : Fin 55, |((raw a : ℕ) : ℤ) - ((raw (a+t) : ℕ) : ℤ)|) = table t := by
    intro t
    fin_cases t <;> decide +kernel
  let rowValue (r : Fin 55) : ℤ := ∑ s : Fin 55,
    if r < s then |3 * table (r-s) - (55 : ℤ) * (55+1)| else 0
  let rowTable (r : Fin 55) : ℤ := #[144, 142, 140, 136, 134, 132, 130, 128, 126, 124, 120, 118, 116, 112, 110, 108, 104, 100, 98, 94, 90, 88, 84, 82, 80, 76, 74, 72, 70, 68, 64, 62, 60, 56, 54, 50, 46, 44, 40, 36, 34, 32, 28, 26, 24, 20, 18, 16, 14, 12, 10, 8, 4, 2, 0].getD r.val 0
  have hrows : ∀ r, rowValue r = rowTable r := by
    intro r
    fin_cases r <;> decide +kernel
  have hsum : (∑ r : Fin 55, rowValue r) = 3960 := by
    simp_rw [hrows]
    decide +kernel
  refine ⟨fun r c => r + p.symm c, latin p, ?_⟩
  calc
    _ = (3960 : ℚ) / 3 := imbalance_from_table p table htable 3960 hsum
    _ = _ := by norm_num

end LatinCyclicWitness

namespace OMA.R_aist_latin_square_imbalance_1_mod_3_R1_H2_R2

open OMA.S_aist_latin_square_imbalance_1_mod_3

def H1 : Prop :=
  ∀ n : ℕ, n % 3 = 1 → n ≤ 52 → ∃ L : Fin n → Fin n → Fin n,
    IsLatin L ∧ imbalance L = (4 * n * (n - 1) / 9 : ℚ)

def H2 : Prop :=
  ∀ n : ℕ, n % 3 = 1 → 58 ≤ n → ∃ L : Fin n → Fin n → Fin n,
    IsLatin L ∧ imbalance L = (4 * n * (n - 1) / 9 : ℚ)

theorem main : H1 → H2 → OMA.R_aist_latin_square_imbalance_1_mod_3_R1.H2 := by
  intro hsmall hlarge n hmod
  by_cases h55 : n = 55
  · subst n
    exact LatinCyclicWitness.optimal55
  by_cases h52 : n ≤ 52
  · exact hsmall n hmod h52
  · exact hlarge n hmod (by omega)

end OMA.R_aist_latin_square_imbalance_1_mod_3_R1_H2_R2
