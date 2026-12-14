import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2
import Mathlib.Order.WellQuasiOrder

/-! Finiteness of prime-power tuples by Dickson’s lemma. -/

open scoped BigOperators

private lemma tupleBound (k : ℕ) : ∃ M : ℕ, ∀ x : Fin k → ℕ,
    (∀ i, 0 < x i) → (∏ i, (1 + x i)) = 2 * ∏ i, x i → (∏ i, x i) ≤ M := by
  classical
  let S : Set (Fin k → ℕ) := {x | (∀ i, 0 < x i) ∧ (∏ i, (1 + x i)) = 2 * ∏ i, x i}
  have ha : IsAntichain (· ≤ ·) S := by
    rintro x ⟨hx, ex⟩ y ⟨hy, ey⟩ hne hle
    obtain ⟨j, hj⟩ : ∃ j, x j ≠ y j := Function.ne_iff.mp hne
    have hlt : x j < y j := lt_of_le_of_ne (hle j) hj
    have h := Finset.prod_lt_prod (s := Finset.univ)
      (f := fun i => x i * (1 + y i)) (g := fun i => (1 + x i) * y i)
      (fun i _ => Nat.mul_pos (hx i) (by omega))
      (fun i _ => by simpa only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.add_le_add_iff_right] using hle i)
      ⟨j, Finset.mem_univ _, by simpa only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.add_lt_add_iff_right] using hlt⟩
    simp only [Finset.prod_mul_distrib, ex, ey] at h
    exact (Nat.ne_of_lt h) (Nat.mul_left_comm _ _ _ |>.trans (Nat.mul_assoc _ _ _).symm)
  obtain ⟨M, hM⟩ := ((WellQuasiOrderedLE.finite_of_isAntichain ha).image
    (fun x => ∏ i, x i)).bddAbove
  exact ⟨M, fun x hx he => hM ⟨x, ⟨hx, he⟩, rfl⟩⟩

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2.H2 := by
  classical
  intro k
  choose B hB using tupleBound
  refine ⟨(Finset.range (k+1)).sup B, ?_⟩
  intro n hn hk
  by_cases hn0 : n = 0
  · simp [hn0]
  let e := n.primeFactors.equivFin.symm
  let x := fun i => (e i).val ^ n.factorization (e i).val
  have reindex (f : ℕ → ℕ) :
      (∏ i, f (e i).val) = ∏ p ∈ n.primeFactors, f p := by
    rw [e.prod_comp (fun p => f p.val)]
    exact (Finset.prod_subtype _ (fun _ => Iff.rfl) _).symm
  have hx : (∏ i, x i) = n := (reindex _).trans (Nat.prod_primeFactors_pow_factorization hn0).symm
  have he : (∏ i, (1 + x i)) = 2 * ∏ i, x i := by
    rw [hx]
    exact (reindex (fun p => 1 + p ^ n.factorization p)).trans
      ((OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hn0).symm.trans
        (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn).2)
  have hb := hB _ x (fun i => pow_pos (Nat.mem_primeFactors.mp (e i).property).1.pos _) he
  rw [hx] at hb
  exact hb.trans (Finset.le_sup (f := B) (Finset.mem_range.mpr (by omega)))
