import OMAStatements.S_oeis_a092967
import Mathlib

open OMA.S_oeis_a092967 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a092967.main) := by
  intro h
  have max_p p (hp : IsCandidate 5 p) : p ≤ 31 := by
    have sub : (p-1).primeFactors ⊆ ({2,3,5} : Finset ℕ) := by
      intro q e
      have P := Nat.prime_of_mem_primeFactors e
      exact (by decide : ∀ j≤5, j.Prime → j ∈ ({2,3,5} : Finset ℕ))
        q (hp.2.2 q P (Nat.dvd_of_mem_primeFactors e)) P
    have D : (∏ q ∈ (p-1).primeFactors,q) ∣ ∏ q ∈ ({2,3,5} : Finset ℕ),q :=
      Finset.prod_dvd_prod_of_subset _ _ _ sub
    rw [Nat.prod_primeFactors_of_squarefree hp.2.1] at D
    change p-1 ∣ 30 at D
    have := Nat.le_of_dvd (by decide) D
    omega
  have sf : Squarefree (31-1 : ℕ) := by
    change Squarefree (2*3*5 : ℕ)
    rw [Nat.squarefree_mul (by decide),Nat.squarefree_mul (by decide : Nat.Coprime 2 3)]
    exact ⟨⟨Nat.prime_two.squarefree,Nat.prime_three.squarefree⟩,Nat.prime_five.squarefree⟩
  have t := h 5 31 (by decide) ⟨by decide,sf,?_⟩ max_p
  · have e : Nat.nth Nat.Prime 4 = 11 := Nat.nth_count (n := 11) (by decide : Nat.Prime 11)
    rw [e] at t
    exact (by decide : (30 : ℕ).divisors.card ≠ 10) t
  intro q P D
  exact (by decide : ∀ j≤30, j.Prime → j∣30 → j≤5) q (Nat.le_of_dvd (by decide) D) P D
