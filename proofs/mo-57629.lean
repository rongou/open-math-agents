import OMAStatements.S_mo_57629
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

open OMA.S_mo_57629

private lemma card_perm_eval_eq {n : ℕ} (hn : 1 ≤ n) (i j : Fin n) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ i = j).card = (n - 1).factorial := by
  have heq : ∀ j₁ j₂ : Fin n,
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ i = j₁).card =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ i = j₂).card := by
    intro j₁ j₂
    refine Finset.card_bij (fun σ _ => Equiv.swap j₁ j₂ * σ) ?_ ?_ ?_
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      simp [Equiv.Perm.mul_apply, hσ]
    · intro σ₁ _ σ₂ _ h
      exact mul_left_cancel h
    · intro τ hτ
      refine ⟨Equiv.swap j₁ j₂ * τ, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
        simp [Equiv.Perm.mul_apply, hτ]
      · simp [← mul_assoc]
  have hsum : ∑ k : Fin n, (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ i = k).card =
      n.factorial := by
    have hfib := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Equiv.Perm (Fin n)))) (t := (Finset.univ : Finset (Fin n)))
      (f := fun σ : Equiv.Perm (Fin n) => σ i) (fun _ _ => Finset.mem_univ _)
    rw [← hfib, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  have hconst : ∑ k : Fin n, (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ i = k).card =
      n * (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ i = j).card := by
    calc ∑ k : Fin n, (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ i = k).card
        = ∑ _k : Fin n, (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ i = j).card :=
          Finset.sum_congr rfl fun k _ => heq k j
      _ = n * (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ i = j).card := by
          simp [Finset.sum_const, Finset.card_univ]
  have hfac : n.factorial = n * (n - 1).factorial := by
    cases n with
    | zero => omega
    | succ m => simp [Nat.factorial_succ]
  rw [hconst, hfac] at hsum
  exact Nat.eq_of_mul_eq_mul_left (by omega) hsum

theorem OMA.solution : type_of% @OMA.S_mo_57629.main := by
  intro n hn A
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hfib : ∑ σ : Equiv.Perm (Fin n), A i (σ i) =
      ∑ j : Fin n, ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ i = j),
        A i (σ i) := by
    symm
    exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
  rw [hfib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hinner : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ i = j), A i (σ i) =
      ∑ _σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ i = j), A i j :=
    Finset.sum_congr rfl fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2]
  rw [hinner, Finset.sum_const, card_perm_eval_eq hn i j, nsmul_eq_mul]
