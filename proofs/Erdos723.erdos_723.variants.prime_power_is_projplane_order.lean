import FormalConjectures.ErdosProblems.«723»

/-! Count points in the projectivization of a three-dimensional vector space. -/

open Configuration
open scoped LinearAlgebra.Projectivization

theorem OMA.solution : type_of% @Erdos723.erdos_723.variants.prime_power_is_projplane_order := by
  classical
  intro n hn
  obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff n).mp hn
  let : Fact p.Prime := ⟨hp⟩
  let K := GaloisField p k
  let P := ℙ K (Fin 3 → K)
  let : Fintype P := Fintype.ofFinite P
  refine ⟨P, P, ?_, ?_, ?_, ?_, ?_⟩ <;> try infer_instance
  have h : Nat.card P = (p^k)^2+p^k+1 := by
    simpa [K, Finset.sum_range_succ, GaloisField.card p k hk.ne', add_comm, add_left_comm,
      add_assoc] using Projectivization.card_of_finrank K (Fin 3 → K) (n := 3) (by simp)
  rw [Nat.card_eq_fintype_card, ProjectivePlane.card_points P P] at h
  exact (strictMono_nat_of_lt_succ
    (f := fun q => q ^ 2 + q + 1) (fun q => by nlinarith)).injective h
