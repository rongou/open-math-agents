import OMAStatements.S_arxiv_2403_03754
import Mathlib

namespace OMA.S_arxiv_2403_03754
open Polynomial Matrix
open scoped Matrix
private noncomputable def cycleM (n k : ℕ) := ((List.range k).map (fun a => sigma n (a+1))).prod
private noncomputable def wt {n : ℕ} : Fin n → ℤ[X] := fun j => X ^ (j : ℕ) * (1-X)
private lemma cycle_succ (n k : ℕ) : cycleM n (k+1) = cycleM n k * sigma n (k+1) := by
  simp [cycleM, List.range_succ]
private noncomputable def unitRow {n : ℕ} (i : Fin n) : Fin n → ℤ[X] := fun j => if i = j then 1 else 0
private lemma single_act {n : ℕ} (i : Fin n) (A : Matrix (Fin n) (Fin n) ℤ[X]) : unitRow i ᵥ* A = A i := by
  classical
  funext j
  simp [vecMul, dotProduct, unitRow, ite_mul]

private lemma column_rule {n k : ℕ} (hk : k+1 < n) (v : Fin n → ℤ[X]) (j : Fin n) :
    (v ᵥ* sigma n (k+1)) j = if j.val = k then v ⟨k, by omega⟩ * (1-X) + v ⟨k+1,hk⟩ else if j.val = k+1 then v ⟨k,by omega⟩ * X else v j := by
  classical
  let a : Fin n := ⟨k,by omega⟩
  let b : Fin n := ⟨k+1,hk⟩
  by_cases h : j.val = k
  · have he : ∀ i : Fin n, sigma n (k+1) i j = (if i = a then 1-X else 0) + (if i = b then 1 else 0) := by
      intro i
      simp [sigma, h, a, b, Fin.ext_iff]
      split_ifs <;> first | (exfalso; omega) | ring
    simp [vecMul, dotProduct, he, mul_add, Finset.sum_add_distrib, mul_ite, h, a, b]
  · by_cases h' : j.val = k+1
    · have he : ∀ i : Fin n, sigma n (k+1) i j = if i = a then X else 0 := by
        intro i
        simp [sigma, h', a, Fin.ext_iff]
        split_ifs <;> first | (exfalso; omega) | rfl
      simp [vecMul, dotProduct, he, mul_ite, h, h', a]
    · have he : ∀ i : Fin n, sigma n (k+1) i j = if i = j then 1 else 0 := by
        intro i
        simp [sigma, Fin.ext_iff, h, h'] <;> split_ifs <;> first | (exfalso; omega) | rfl
      simp [vecMul, dotProduct, he, mul_ite, h, h']

private lemma wt_cycle {n k : ℕ} (hk : k < n) : (wt ᵥ* cycleM n k) = wt := by
  induction k with
  | zero => simp [cycleM]
  | succ k ih =>
    rw [cycle_succ, ← vecMul_vecMul, ih (by omega)]
    funext j
    rw [column_rule hk]
    split_ifs with h h' <;> simp [wt, *, pow_succ] <;> ring

set_option maxHeartbeats 4000000 in
private lemma cycle_entry {n k : ℕ} (hk : k < n) (i j : Fin n) : cycleM n k i j =
    if i.val = 0 then (if j.val < k then wt j else if j.val = k then X^k else 0)
    else if i.val ≤ k then (if j.val + 1 = i.val then 1 else 0) else unitRow i j := by
  induction k generalizing j with
  | zero =>
    simp only [cycleM, List.range_zero, List.map_nil, List.prod_nil, Matrix.one_apply, unitRow, Fin.ext_iff, not_lt_zero, if_false, pow_zero]
    split_ifs <;> first | (exfalso; omega) | rfl
  | succ k ih =>
    rw [cycle_succ]
    change ((cycleM n k i) ᵥ* sigma n (k+1)) j = _
    rw [column_rule hk]
    simp only [ih (by omega), unitRow, Fin.ext_iff, wt, Fin.val_mk]
    split_ifs <;> first | (exfalso; omega) | rfl | (try simp_all only [pow_succ]; ring)

private lemma step_pos {n : ℕ} (i : Fin n) (hi : 0 < i.val) :
    unitRow i ᵥ* cycleM n (n-1) = unitRow ⟨i.val-1, by omega⟩ := by
  rw [single_act]
  funext j
  rw [cycle_entry (by omega)]
  simp only [if_neg (by omega : ¬i.val = 0), if_pos (by omega : i.val ≤ n-1), unitRow, Fin.ext_iff, Fin.val_mk]
  split_ifs <;> first | rfl | (exfalso; omega)

set_option maxRecDepth 10000 in
private lemma step_zero {n : ℕ} (i : Fin n) (hi : i.val = 0) :
    unitRow i ᵥ* cycleM n (n-1) = wt + (X^n : ℤ[X]) • unitRow ⟨n-1, by omega⟩ := by
  rw [single_act]
  funext j
  rw [cycle_entry (by omega)]
  simp only [hi, if_true, Pi.add_apply, Pi.smul_apply, smul_eq_mul, unitRow, Fin.ext_iff, Fin.val_mk, wt]
  have hn : n = n-1+1 := by omega
  have hp : (X:ℤ[X])^n = X^(n-1)*X := by conv_lhs => rw [hn, pow_succ]
  by_cases hj : j.val = n-1
  · rw [hj, if_neg (lt_irrefl _), if_pos rfl, if_pos rfl, hp]; ring
  · rw [if_pos (by omega : j.val < n-1), if_neg (by omega : ¬ n-1 = j.val)]; ring

private lemma iterate_row {n : ℕ} (i : Fin n) (k : ℕ) (hk : k ≤ n) :
    unitRow i ᵥ* (cycleM n (n-1))^k = if h : k ≤ i.val then unitRow ⟨i.val-k,by omega⟩ else wt + (X^n : ℤ[X]) • unitRow ⟨n+i.val-k,by omega⟩ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← vecMul_vecMul, ih (by omega)]
    by_cases h : k ≤ i.val
    · rw [dif_pos h]
      by_cases hh : k+1 ≤ i.val
      · rw [dif_pos hh, step_pos _ (by dsimp; omega)]
        congr 1
      · rw [dif_neg hh, step_zero _ (by dsimp; omega)]
        have he : n-1 = n+i.val-(k+1) := by omega
        simp only [he]
    · rw [dif_neg h, dif_neg (by omega : ¬ k+1 ≤ i.val), add_vecMul, smul_vecMul, wt_cycle (by omega), step_pos _ (by dsimp; omega)]
      rfl

end OMA.S_arxiv_2403_03754

open OMA.S_arxiv_2403_03754 Polynomial Matrix in
theorem OMA.solution : type_of% @OMA.S_arxiv_2403_03754.main := by
  intro n hn i j
  have h := iterate_row i n (le_refl _)
  rw [dif_neg (by omega : ¬ n ≤ i.val), single_act] at h
  have he : n+i.val-n = i.val := by omega
  have hh := congrFun h j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, unitRow, Fin.ext_iff, Fin.val_mk, he, wt] at hh
  change (cycleM n (n-1)^n) i j = _
  rw [hh]
  by_cases hij : i = j
  · subst j
    simp only [if_true]
    have hs0 := Finset.sum_erase_add Finset.univ (fun m : Fin n => (X:ℤ[X])^m.val) (Finset.mem_univ i)
    have hs : (∑ m ∈ Finset.univ.erase i, (X:ℤ[X])^m.val) + X^i.val =
        ∑ k ∈ Finset.range n, (X:ℤ[X])^k := by
      simpa [Fin.sum_univ_eq_sum_range] using hs0
    have hg0 := mul_geom_sum (X:ℤ[X]) n
    have hg : (1-X) * (∑ k ∈ Finset.range n, (X:ℤ[X])^k) = 1-X^n := by
      linear_combination -hg0
    rw [← hs] at hg
    linear_combination hg
  ·
    have hv : ¬ i.val = j.val := by
      intro e
      exact hij (Fin.ext e)
    simp [hv, hij]
