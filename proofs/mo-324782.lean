import OMAStatements.S_mo_324782

open OMA.S_mo_324782

namespace OMA.P_mo_324782

lemma expand_sq {A : Type*} [Ring A] (a b : A) :
    (a+b)*(a+b) = a*a+b*b+(a*b+b*a) := by noncomm_ring

lemma differential_nonzero :
    KaehlerDifferential.D ℚ S (SymmetricAlgebra.ι ℚ G (Matrix.single 0 1 1)) ≠ 0 := by
  let l : G →ₗ[ℚ] Polynomial ℚ :=
    (Matrix.entryLinearMap ℚ ℚ 0 1).smulRight Polynomial.X
  let φ : S →ₐ[ℚ] Polynomial ℚ := SymmetricAlgebra.lift l
  letI : Algebra S (Polynomial ℚ) := φ.toAlgebra
  letI : IsScalarTower ℚ S (Polynomial ℚ) := IsScalarTower.of_algebraMap_eq
    (fun x => (φ.commutes x).symm)
  let δ : Derivation ℚ S (Polynomial ℚ) :=
    (Polynomial.derivative' (R := ℚ)).compAlgebraMap S
  intro h
  have hh := congrArg δ.liftKaehlerDifferential h
  rw [Derivation.liftKaehlerDifferential_comp_D, map_zero] at hh
  change Polynomial.derivative (φ (SymmetricAlgebra.ι ℚ G (Matrix.single 0 1 1))) = 0 at hh
  have hφ : φ (SymmetricAlgebra.ι ℚ G (Matrix.single 0 1 1)) = Polynomial.X := by
    change SymmetricAlgebra.lift l (SymmetricAlgebra.ι ℚ G _) = _
    rw [SymmetricAlgebra.lift_ι_apply]
    simp [l]
  rw [hφ, Polynomial.derivative_X] at hh
  exact one_ne_zero hh

end OMA.P_mo_324782

open OMA.P_mo_324782

theorem OMA.solution : type_of% @OMA.S_mo_324782.main := by
  intro sym hs
  rintro ⟨d, hd⟩
  let f := sym.symm
  let i := SymmetricAlgebra.ι ℚ G
  letI : LieRing U := LieRing.ofAssociativeRing
  letI : LieAlgebra ℚ U := LieAlgebra.ofAssociativeAlgebra
  let j : G →ₗ⁅ℚ⁆ U := UniversalEnvelopingAlgebra.ι ℚ
  let D := KaehlerDifferential.D ℚ S
  let T : U →ₗ[ℚ] OneForms := D.toLinearMap.comp f.toLinearMap
  have hT : ∀ u, T u = D (f u) := fun _ => rfl
  have h1 : f 1 = 1 := by
    simpa [f] using congrArg sym.symm (hs 0 0).symm
  have hgen : ∀ g, f (j g) = i g := by
    intro g
    simpa [f, i, j] using congrArg sym.symm (hs g 1).symm
  have hgen2 : ∀ g, f (j g * j g) = i g * i g := by
    intro g
    simpa [f, i, j, pow_two] using congrArg sym.symm (hs g 2).symm
  have hj : ∀ x y, f (j x * j y + j y * j x) = i x * i y + i y * i x := by
    intro x y
    have h := hgen2 (x+y)
    simp only [map_add] at h
    rw [expand_sq (j x) (j y), expand_sq (i x) (i y), map_add, map_add,
      hgen2 x, hgen2 y] at h
    exact add_left_cancel h
  have hsq : ∀ b, T (b*b) = D (f b * f b) := by
    intro b
    have halt : (exteriorPower.ιMulti S 2) ![D (f b), D (f b)] = 0 :=
      AlternatingMap.map_eq_zero_of_eq _ _ (i := 0) (j := 1) (by simp) (by decide)
    have h := hd 1 b b
    change d ((1 / 2 : ℚ) • (f 1 • (exteriorPower.ιMulti S 2) ![D (f b), D (f b)])) =
      f (1*b) • D (f b) - f 1 • D (f (b*b)) + f (b*1) • D (f b) at h
    simp only [halt, smul_zero, map_zero, h1, one_mul, mul_one, one_smul] at h
    rw [hT, Derivation.leibniz, ← sub_eq_zero]
    calc
      D (f (b*b)) - (f b • D (f b) + f b • D (f b)) =
        -(f b • D (f b) - D (f (b*b)) + f b • D (f b)) := by abel
      _ = 0 := by rw [← h, neg_zero]
  have hJ : ∀ a b, T (a*b+b*a) = D (f a*f b+f b*f a) := by
    intro a b
    have h := hsq (a+b)
    rw [map_add f, expand_sq a b, expand_sq (f a) (f b), map_add, map_add,
      map_add D, map_add D, hsq a, hsq b] at h
    exact add_left_cancel h
  let x : G := Matrix.single 0 0 1
  let y : G := Matrix.single 0 1 1
  let a := j x
  let b := j y
  let A := i x
  let B := i y
  have ha : f a = A := hgen x
  have hb : f b = B := hgen y
  have ha2 : f (a*a) = A*A := hgen2 x
  have hab : f (a*b+b*a) = A*B+B*A := hj x y
  have H1 := hJ (a*a) b
  have H2 := hJ a (a*b+b*a)
  rw [ha2, hb] at H1
  rw [ha, hab] at H2
  have H3 : T ((a*a*b+b*(a*a))+(a*a*b+b*(a*a)) -
      (a*(a*b+b*a)+(a*b+b*a)*a)) = 0 := by
    rw [map_sub, map_add T, H1, H2, ← map_add D, ← map_sub D]
    suffices (A*A*B+B*(A*A))+(A*A*B+B*(A*A)) -
      (A*(A*B+B*A)+(A*B+B*A)*A) = 0 by rw [this, map_zero]
    ring
  have hxy : ⁅x,y⁆ = y := by
    change x*y-y*x = y
    have hn : (1 : Fin 3) ≠ 0 := by decide
    simp [x, y, hn]
  have hjxy : a*b-b*a = b := by
    have h := j.map_lie x y
    rw [hxy] at h
    exact h.symm
  have he : (a*a*b+b*(a*a))+(a*a*b+b*(a*a)) -
      (a*(a*b+b*a)+(a*b+b*a)*a) = b := by
    calc
      _ = a*(a*b-b*a)-(a*b-b*a)*a := by noncomm_ring
      _ = b := by rw [hjxy, hjxy]
  rw [he, hT, hb] at H3
  exact differential_nonzero H3
