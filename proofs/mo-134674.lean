import OMAStatements.S_mo_134674
import Mathlib

namespace OMA.P_mo_134674

open OMA.S_mo_134674
open Finset

noncomputable def cnt {n : ℕ} (g : Fin n → Fin 3) (b : Fin 3) : ℕ :=
  (univ.filter (fun i => g i = b)).card

theorem count_pairs {n : ℕ} (g : Fin n → Fin 3) :
    (∑ i, ∑ j, if g i = g j then 1 else 0 : ℕ) = ∑ b, (cnt g b)^2 := by
  have h (i : Fin n) : (∑ j, if g i = g j then 1 else 0 : ℕ) = cnt g (g i) := by
    simp [cnt, eq_comm]
  simp_rw [h]
  have h2 (i : Fin n) : cnt g (g i) = ∑ b : Fin 3, if g i = b then cnt g b else 0 := by
    simp
  simp_rw [h2]
  rw [sum_comm]
  apply sum_congr rfl
  intro b hb
  simp [cnt, pow_two, sum_ite,]

theorem count_ineq {n : ℕ} (g : Fin n → Fin 3) (L : Fin n → Fin n → Fin n)
    (hr : ∀ i, Function.Injective (L i))
    (hc : ∀ j, Function.Injective (fun i => L i j))
    (hn : ∀ i j, ¬ (g i = g j ∧ g j = g (L i j))) :
    3 * (∑ b, (cnt g b)^2) ≤ n^2 := by
  let P : ℕ := ∑ i, ∑ j, if g i = g j then 1 else 0
  let R : ℕ := ∑ i, ∑ j, if g i = g (L i j) then 1 else 0
  let C : ℕ := ∑ i, ∑ j, if g j = g (L i j) then 1 else 0
  have hR : R = P := by
    dsimp [R, P]
    apply sum_congr rfl
    intro i hi
    let e : Fin n ≃ Fin n := Equiv.ofBijective (L i) ⟨hr i, Finite.injective_iff_surjective.1 (hr i)⟩
    exact e.sum_comp (fun j => if g i = g j then 1 else 0)
  have hC : C = P := by
    dsimp [C, P]
    rw [sum_comm]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro j hj
    let e : Fin n ≃ Fin n := Equiv.ofBijective (fun i => L i j) ⟨hc j, Finite.injective_iff_surjective.1 (hc j)⟩
    calc
      _ = ∑ i : Fin n, if g j = g i then 1 else 0 := e.sum_comp _
      _ = _ := by apply sum_congr rfl; intro i hi; split_ifs <;> simp_all
  have hpoint (i j : Fin n) :
      (if g i = g j then 1 else 0) + (if g i = g (L i j) then 1 else 0) +
      (if g j = g (L i j) then 1 else 0) ≤ (1 : ℕ) := by
    have h := hn i j
    split_ifs <;> simp_all
  have ht : P + R + C ≤ n^2 := by
    dsimp [P, R, C]
    rw [← sum_add_distrib, ← sum_add_distrib]
    calc
      _ = ∑ i : Fin n, ∑ j : Fin n, ((if g i = g j then 1 else 0) +
          (if g i = g (L i j) then 1 else 0) + (if g j = g (L i j) then 1 else 0)) := by simp [sum_add_distrib]
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, (1 : ℕ) := by
        exact sum_le_sum fun i _ => sum_le_sum fun j _ => hpoint i j
      _ = n^2 := by simp [pow_two]
  rw [hR, hC] at ht
  have hp : P = ∑ b, (cnt g b)^2 := count_pairs g
  omega

theorem count_total {n : ℕ} (g : Fin n → Fin 3) :
    (∑ b, cnt g b) = n := by
  have h (b : Fin 3) : cnt g b = ∑ i : Fin n, if g i = b then 1 else 0 := by simp [cnt]
  simp_rw [h]
  rw [sum_comm]
  simp


theorem count_zero {n : ℕ} (hn : 2 ≤ n) : cnt (block (n := n)) 0 = n / 3 + 1 := by
  have hk : n / 3 + 1 < n := by omega
  let k : Fin n := ⟨n / 3 + 1, hk⟩
  have heq : univ.filter (fun i : Fin n => block i = 0) = Iio k := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_Iio]
    change block x = 0 ↔ x.val < n / 3 + 1
    simp only [block]
    split_ifs <;> simp_all
  rw [cnt, heq, Fin.card_Iio]

theorem result (n : ℕ) (hn : 0 < n) (L : Fin n → Fin n → Fin n)
    (hr : ∀ i, Function.Injective (L i))
    (hc : ∀ j, Function.Injective (fun i => L i j)) :
    ∃ i j, block i = block j ∧ block j = block (L i j) := by
  by_cases hsmall : n = 1
  · subst n
    refine ⟨0, 0, ?_⟩
    have h : L 0 0 = 0 := Subsingleton.elim _ _
    simp [h]
  · have htwo : 2 ≤ n := by omega
    by_contra H
    push Not at H
    have hi := count_ineq (block (n := n)) L hr hc (fun i j h => H i j h.1 h.2)
    have ht := count_total (block (n := n))
    have hz := count_zero htwo
    simp only [Fin.sum_univ_three] at hi ht
    have hk : n < 3 * (n / 3 + 1) := by omega
    let a : ℤ := cnt (block (n := n)) 0
    let b : ℤ := cnt (block (n := n)) 1
    let c : ℤ := cnt (block (n := n)) 2
    have hi' : 3 * (a^2 + b^2 + c^2) ≤ (n : ℤ)^2 := by dsimp [a, b, c]; exact_mod_cast hi
    have ht' : a + b + c = (n : ℤ) := by dsimp [a, b, c]; exact_mod_cast ht
    have hz' : a = (n / 3 + 1 : ℕ) := by dsimp [a]; exact_mod_cast hz
    have hk' : (n : ℤ) < 3 * a := by dsimp [a]; exact_mod_cast (hz ▸ hk)
    nlinarith [sq_nonneg (b - c), sq_nonneg (2*a - b - c)]

end OMA.P_mo_134674

theorem OMA.solution : type_of% @OMA.S_mo_134674.main := by
  exact OMA.P_mo_134674.result
