import OMAReductions.R_opg_wide_partition_conjecture_R1
import Mathlib

open OMA.S_opg_wide_partition_conjecture

private lemma mod_eq_self_or_sub {a M : ℕ} (ha : a < 2 * M) :
    (a < M ∧ a % M = a) ∨ (M ≤ a ∧ a % M = a - M) := by
  by_cases h : a < M
  · exact Or.inl ⟨h, Nat.mod_eq_of_lt h⟩
  · right
    have hle : M ≤ a := Nat.le_of_not_lt h
    refine ⟨hle, ?_⟩
    rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt (by omega)]

private lemma col_ne_of_lt {m : Multiset ℕ} (hwide : ∀ p ∈ m, Multiset.card m ≤ p)
    {i i' j : ℕ} (hlt : i < i') (hj' : j < rowLen m i') :
    (i + j) % rowLen m i + 1 ≠ (i' + j) % rowLen m i' + 1 := by
  set s := sortedParts m with hs_def
  set k := Multiset.card m with hk_def
  have hs_len : s.length = k := Multiset.length_sort (· ≥ ·)
  have hi' : i' < s.length := by
    by_contra h
    have hge : s.length ≤ i' := Nat.le_of_not_lt h
    have hzero : rowLen m i' = 0 := by
      simp [rowLen, ← hs_def, List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
    omega
  have hi : i < s.length := lt_trans hlt hi'
  have hL : rowLen m i = s[i] := by
    simp [rowLen, ← hs_def, hi]
  have hL' : rowLen m i' = s[i'] := by
    simp [rowLen, ← hs_def, hi']
  have hs_pw : s.Pairwise (· ≥ ·) := Multiset.pairwise_sort m (· ≥ ·)
  have hle_L : s[i'] ≤ s[i] := List.pairwise_iff_getElem.mp hs_pw i i' hi hi' hlt
  have hmem : s[i'] ∈ m := (Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem hi')
  have hk_le : k ≤ s[i'] := hwide s[i'] hmem
  intro heq
  rcases mod_eq_self_or_sub (a := i + j) (M := rowLen m i) (by omega) with ⟨_, h1⟩ | ⟨_, h1⟩ <;>
  rcases mod_eq_self_or_sub (a := i' + j) (M := rowLen m i') (by omega) with ⟨_, h2⟩ | ⟨_, h2⟩ <;>
  omega

theorem OMA.solution : OMA.R_opg_wide_partition_conjecture_R1.H2 := by
  intro n lam hwide
  refine ⟨fun i j => (i + j) % rowLen lam.parts i + 1, ?_, ?_⟩
  · intro i
    refine ⟨?_, ?_⟩
    · intro j hj
      dsimp only
      rw [Finset.mem_Icc]
      have hmod : (i + j) % rowLen lam.parts i < rowLen lam.parts i :=
        Nat.mod_lt _ (by omega)
      omega
    · intro j₁ hj₁ j₂ hj₂ heq
      dsimp only at heq
      change j₁ < rowLen lam.parts i at hj₁
      change j₂ < rowLen lam.parts i at hj₂
      set L := rowLen lam.parts i
      set r := i % L
      have hr : r < L := Nat.mod_lt i (by omega)
      have h1 : (i + j₁) % L = (r + j₁) % L := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt hj₁]
      have h2 : (i + j₂) % L = (r + j₂) % L := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt hj₂]
      rcases mod_eq_self_or_sub (a := r + j₁) (M := L) (by omega) with ⟨_, hm1⟩ | ⟨_, hm1⟩ <;>
      rcases mod_eq_self_or_sub (a := r + j₂) (M := L) (by omega) with ⟨_, hm2⟩ | ⟨_, hm2⟩ <;>
      omega
  · intro i i' j hne hj hj'
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact col_ne_of_lt hwide hlt hj'
    · exact Ne.symm (col_ne_of_lt hwide hgt hj)
