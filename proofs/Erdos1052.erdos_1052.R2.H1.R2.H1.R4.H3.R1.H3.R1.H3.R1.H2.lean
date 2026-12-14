import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H3_R1_H3_R1_H3_R1
import Mathlib.Order.WellQuasiOrder

private lemma fixed_bound (n : ℕ) : ∃ M : ℕ, ∀ x : Fin n → ℕ,
    (∏ i, (x i + 1)) = 2 * ∏ i, x i → (∏ i, x i) ≤ M := by
  classical
  let S : Set (Fin n → ℕ) := {x | (∏ i, (x i + 1)) = 2 * ∏ i, x i}
  have ha : IsAntichain (· ≤ ·) S := by
    intro x hx y hy hne hle
    change (∏ i, (x i + 1)) = 2 * ∏ i, x i at hx
    change (∏ i, (y i + 1)) = 2 * ∏ i, y i at hy
    have hp : 0 < ∏ i, (x i + 1) := Finset.prod_pos fun _ _ => Nat.succ_pos _
    have hpos (i : Fin n) : 0 < x i := by
      by_contra! h
      have hz : (∏ j, x j) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by omega)
      omega
    have hstrict : ∃ i, x i < y i := by
      by_contra! h
      exact hne (funext fun i => le_antisymm (hle i) (h i))
    obtain ⟨i, hi⟩ := hstrict
    have hlt : (∏ j, x j * (y j + 1)) < ∏ j, (x j + 1) * y j := by
      apply Finset.prod_lt_prod
      · intro j _
        exact Nat.mul_pos (hpos j) (Nat.succ_pos _)
      · intro j _
        simpa [Nat.mul_add, Nat.add_mul] using Nat.add_le_add_left (hle j) (x j * y j)
      · exact ⟨i, Finset.mem_univ i, by simpa [Nat.mul_add, Nat.add_mul] using hi⟩
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hx, hy] at hlt
    nlinarith
  have hf := WellQuasiOrderedLE.finite_of_isAntichain ha
  exact ⟨hf.toFinset.sup (fun x => ∏ i, x i), fun x hx =>
    Finset.le_sup (f := fun x => ∏ i, x i) (hf.mem_toFinset.mpr hx)⟩

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H3_R1_H3_R1_H3_R1.H2 := by
  classical
  intro k
  choose B hB using fixed_bound
  refine ⟨(Finset.range (k + 1)).sup B, ?_⟩
  intro s a hk he
  let e := Fintype.equivFinOfCardEq (show Fintype.card s = s.card by simp)
  have transport (f : ℕ → ℕ) : (∏ i : Fin s.card, f (e.symm i)) = ∏ i ∈ s, f i := by
    rw [← Finset.prod_coe_sort (s := s) (f := f)]
    exact Fintype.prod_equiv e.symm _ _ fun _ => rfl
  have h := hB s.card (fun i => a (e.symm i))
  rw [transport (fun i => a i + 1), transport a] at h
  exact (h he).trans (Finset.le_sup (f := B) (Finset.mem_range.mpr (by omega)))
