import OMAReductions.R_mo_171776_R1

-- Step mo-171776.R1.H1: hypothesis H1 of reduction mo-171776.R1
-- Credit: @MatEE404
-- H1 := ∀ p : ℕ, p.Prime → ∀ r s : FreeGroup (Fin 3),     Nontrivial (TwoRelatorProduct (fun _ => p) r s)

open Matrix

namespace S2Aux

/-- Abelianize mod `p`: two relators give two linear conditions on `(ZMod p)^3`, so a nonzero
functional `c` kills both; it gives a homomorphism to `ℤ/p` that kills every relator but not
the generator `i` with `c i ≠ 0`. -/
theorem key (p : ℕ) (hp : p.Prime) (r s : FreeGroup (Fin 3)) :
    Nontrivial (PresentedGroup
      (Set.range (fun i : Fin 3 => FreeGroup.of i ^ (fun _ => p) i) ∪ {r, s})) := by
  haveI : Fact p.Prime := ⟨hp⟩
  let Φ : FreeGroup (Fin 3) →* Multiplicative (Fin 3 → ZMod p) :=
    FreeGroup.lift (fun i => Multiplicative.ofAdd (Pi.single i 1))
  let R : Fin 3 → ZMod p := Multiplicative.toAdd (Φ r)
  let S : Fin 3 → ZMod p := Multiplicative.toAdd (Φ s)
  let A : Matrix (Fin 2) (Fin 3) (ZMod p) := Matrix.of ![R, S]
  have hker : LinearMap.ker (Matrix.mulVecLin A) ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨c, hc, hc0⟩ := (Submodule.ne_bot_iff _).mp hker
  have hAc : A *ᵥ c = 0 := hc
  have hR : c ⬝ᵥ R = 0 := by
    have h := congrFun hAc 0
    rw [dotProduct_comm]
    simpa [A, Matrix.mulVec] using h
  have hS : c ⬝ᵥ S = 0 := by
    have h := congrFun hAc 1
    rw [dotProduct_comm]
    simpa [A, Matrix.mulVec] using h
  let Dadd : (Fin 3 → ZMod p) →+ ZMod p :=
    { toFun := fun x => c ⬝ᵥ x
      map_zero' := by simp
      map_add' := fun x y => dotProduct_add c x y }
  let ψ : FreeGroup (Fin 3) →* Multiplicative (ZMod p) :=
    (AddMonoidHom.toMultiplicative Dadd).comp Φ
  have hψ : FreeGroup.lift (fun i => ψ (FreeGroup.of i)) = ψ :=
    FreeGroup.lift.apply_symm_apply ψ
  have hpow : ∀ x : Multiplicative (ZMod p), x ^ p = 1 := by
    intro x
    apply Multiplicative.toAdd.injective
    simp
  have hrel : ∀ w ∈ (Set.range (fun i : Fin 3 => FreeGroup.of i ^ (fun _ => p) i) ∪ {r, s}),
      FreeGroup.lift (fun i => ψ (FreeGroup.of i)) w = 1 := by
    intro w hw
    rw [hψ]
    rcases hw with ⟨i, rfl⟩ | hw
    · rw [map_pow]
      exact hpow _
    · rcases hw with rfl | hw
      · exact congrArg Multiplicative.ofAdd hR
      · rw [Set.mem_singleton_iff] at hw
        subst hw
        exact congrArg Multiplicative.ofAdd hS
  obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hc0 (funext h)
  have hψi : ψ (FreeGroup.of i) = Multiplicative.ofAdd (c i) := by
    simp [ψ, Φ, Dadd, dotProduct_single]
  refine ⟨⟨PresentedGroup.of i, 1, fun h => hi ?_⟩⟩
  have h2 := congrArg (PresentedGroup.toGroup hrel) h
  rw [PresentedGroup.toGroup.of, map_one, hψi] at h2
  exact Multiplicative.ofAdd.injective (h2.trans ofAdd_zero.symm)

end S2Aux

theorem OMA.solution : OMA.R_mo_171776_R1.H1 := by
  intro p hp r s
  exact S2Aux.key p hp r s
