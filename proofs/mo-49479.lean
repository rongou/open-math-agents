import OMAStatements.S_mo_49479

private def unip {R : Type} [CommRing R] (a : R) : Matrix.SpecialLinearGroup (Fin 2) R :=
  ⟨!![1, a; 0, 1], by simp [Matrix.det_fin_two]⟩

private lemma unip_mul {R : Type} [CommRing R] (a b : R) :
    unip a * unip b = unip (a + b) := by
  apply Subtype.ext
  change ((unip a : Matrix (Fin 2) (Fin 2) R) * (unip b : Matrix (Fin 2) (Fin 2) R)) =
    (unip (a + b) : Matrix (Fin 2) (Fin 2) R)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [unip, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

private lemma unip_zero {R : Type} [CommRing R] : unip (0 : R) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [unip]

theorem OMA.solution : type_of% @OMA.S_mo_49479.main := by
  constructor
  · intro R _
    let φ : Multiplicative R →* Matrix.SpecialLinearGroup (Fin 2) R := {
      toFun := fun x => unip (Multiplicative.toAdd x)
      map_one' := unip_zero
      map_mul' := fun x y => (unip_mul (Multiplicative.toAdd x) (Multiplicative.toAdd y)).symm
    }
    refine ⟨φ, ?_, fun _ => rfl, ?_⟩
    · intro x y hxy
      have h01 : ((φ x : Matrix (Fin 2) (Fin 2) R) 0 1) = ((φ y : Matrix (Fin 2) (Fin 2) R) 0 1) :=
        congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) R => (M : Matrix (Fin 2) (Fin 2) R) 0 1) hxy
      simp only [φ, unip] at h01
      exact Multiplicative.toAdd.injective h01
    · intro a n
      have hpow : φ (Multiplicative.ofAdd a) ^ n = φ (Multiplicative.ofAdd ((n : R) * a)) := by
        rw [← map_pow]
        congr 1
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ, ih, ← ofAdd_add, Nat.cast_succ, add_mul, one_mul]
      rw [hpow]
      rfl
  · intro G R _ _ ψ
    constructor
    · rintro ⟨ρ, hρ⟩
      constructor
      · have h1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M 0 1)
          ((hρ 1).symm.trans (by rw [map_one]))
        simpa using h1
      · intro g h
        have hmul : (ρ (g * h) : Matrix (Fin 2) (Fin 2) R) =
            (ρ g : Matrix (Fin 2) (Fin 2) R) * (ρ h : Matrix (Fin 2) (Fin 2) R) := by
          rw [map_mul]
          exact Matrix.SpecialLinearGroup.coe_mul (ρ g) (ρ h)
        rw [hρ (g * h), hρ g, hρ h] at hmul
        have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M 0 1) hmul
        simpa [Matrix.mul_apply, Fin.sum_univ_two, add_comm] using h01
    · rintro ⟨h1, hmul⟩
      refine ⟨{
        toFun := fun g => unip (ψ g)
        map_one' := by rw [h1]; exact unip_zero
        map_mul' := fun g h => by rw [hmul g h, unip_mul]
      }, fun _ => rfl⟩
