import OMAStatements.S_mo_401834
import Mathlib

namespace OMA.W209B

def TT : List (List ℤ) :=
  [[-3, -2, -1, -1, -1, 0, 0, 0],
    [-2, -3, -1, -1, 0, -1, 0, 0],
    [-3, 2, -1, 1, -1, 0, 0, 0],
    [2, -3, 1, -1, 0, -1, 0, 0],
    [-1, 1, 2, -3, 0, 0, 0, -1],
    [1, -1, -3, 2, 0, 0, -1, 0],
    [-1, -1, 2, 3, 0, 0, 0, 1],
    [-1, -1, 3, 2, 0, 0, 1, 0],
    [0, 0, 0, 1, 1, -1, 2, -3],
    [0, 0, 1, 0, -1, 1, -3, 2],
    [0, 0, 0, -1, 1, 1, 2, 3],
    [0, 0, -1, 0, 1, 1, 3, 2],
    [1, 0, 0, 0, -3, -2, 1, 1],
    [0, 1, 0, 0, -2, -3, 1, 1],
    [1, 0, 0, 0, -3, 2, 1, -1],
    [0, 1, 0, 0, 2, -3, -1, 1]]

def tt (i k : ℕ) : ℤ := (TT.getD i []).getD k 0

def DD (i j : ℕ) : ℤ :=
  tt i 0 * tt j 0 + tt i 1 * tt j 1 + tt i 2 * tt j 2 + tt i 3 * tt j 3 +
    tt i 4 * tt j 4 + tt i 5 * tt j 5 + tt i 6 * tt j 6 + tt i 7 * tt j 7

noncomputable def vv (i : Fin (2 * 8)) : EuclideanSpace ℝ (Fin 8) :=
  WithLp.toLp 2 (fun k : Fin 8 => ((tt i.val k.val : ℤ) : ℝ) / 4)

theorem inner_vv (i j : Fin (2 * 8)) :
    inner ℝ (vv i) (vv j) = ((DD i.val j.val : ℤ) : ℝ) / 16 := by
  rw [PiLp.inner_apply, Fin.sum_univ_eight]
  simp only [vv, DD]
  push_cast
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, RCLike.inner_apply, conj_trivial]
  norm_num
  ring

theorem tri : ∀ i j k : Fin 16, i ≠ j → j ≠ k → i ≠ k →
    DD i.val j.val = 0 ∨ DD j.val k.val = 0 ∨ DD i.val k.val = 0 := by decide

theorem diag : ∀ i : Fin 16, DD i.val i.val = 16 := by decide

theorem inj : ∀ i j : Fin 16, DD i.val j.val = 16 → i = j := by decide

theorem cyc : ∀ b : Fin 5 → Bool, ∃ k : Fin 5, b k = b (k + 1) := by decide

def cy : Fin 5 → Fin (2 * 8) := ![0, 1, 3, 7, 15]

theorem cyne : ∀ k : Fin 5, cy k ≠ cy (k + 1) ∧ DD (cy k).val (cy (k + 1)).val ≠ 0 := by decide

end OMA.W209B

open OMA.W209B in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_401834.main) := by
  intro h
  have hinj : Function.Injective vv := by
    intro i j hij
    have h1 := inner_vv i j
    rw [← hij, inner_vv] at h1
    have h3 : ((DD i.val i.val : ℤ) : ℝ) = ((DD i.val j.val : ℤ) : ℝ) := by linarith
    have h2 : DD i.val i.val = DD i.val j.val := by exact_mod_cast h3
    exact inj i j (by rw [← h2]; exact diag i)
  have hnorm : ∀ i, ‖vv i‖ = 1 := by
    intro i
    have h1 := inner_vv i i
    rw [real_inner_self_eq_norm_sq, diag i] at h1
    norm_num at h1
    have := norm_nonneg (vv i)
    rcases h1 with h1 | h1
    · exact h1
    · linarith
  have htri : OMA.S_mo_401834.OrthogonalPairInTriples vv := by
    intro i j k hij hjk hik
    rcases tri i j k hij hjk hik with h1 | h1 | h1
    · left; rw [inner_vv, h1]; simp
    · right; left; rw [inner_vv, h1]; simp
    · right; right; rw [inner_vv, h1]; simp
  obtain ⟨S, -, hS, hSc⟩ := h 8 vv hinj hnorm htri
  obtain ⟨k, hk⟩ := cyc (fun k => decide (cy k ∈ S))
  obtain ⟨hne, hD⟩ := cyne k
  have hI : inner ℝ (vv (cy k)) (vv (cy (k + 1))) ≠ 0 := by
    rw [inner_vv]
    exact div_ne_zero (by exact_mod_cast hD) (by norm_num)
  by_cases hm : cy k ∈ S
  · have hm2 : cy (k + 1) ∈ S := by simpa [hm] using hk.symm
    exact hI (hS _ hm _ hm2 hne)
  · have hm2 : cy (k + 1) ∉ S := by simpa [hm] using hk.symm
    exact hI (hSc _ hm _ hm2 hne)
