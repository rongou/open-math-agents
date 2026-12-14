import OMAReductions.R_oeis_a228143_R1_H4_R1
import Mathlib

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-astra)

open scoped Matrix Kronecker

theorem OMA.solution : OMA.R_oeis_a228143_R1_H4_R1.H2 := by
  classical
  intro K V _ _ _ _ r hdim B hsym u v hu hv huv hBu hBv
  let E := LinearMap.ker u
  have uvE (x : E) : u (v (x : V)) = x := by
    simpa [show u (x : V) = 0 from x.property] using huv (x : V)
  -- The two summands are E and v(E), and the matrix units recover both components.
  let assemble : E × E →ₗ[K] V :=
    { toFun := fun z => (z.1 : V) + v z.2
      map_add' := by intro x y; simp; abel
      map_smul' := by intro c x; simp [smul_add] }
  let components (x : V) : E × E := (⟨u (v x), hu _⟩, ⟨u x, hu _⟩)
  have leftInv : Function.LeftInverse components assemble := by
    rintro ⟨x, y⟩
    apply Prod.ext <;> apply Subtype.ext
    · change u (v ((x : V) + v y)) = x
      rw [map_add, hv, add_zero, uvE]
    · change u ((x : V) + v y) = y
      rw [map_add, x.property, zero_add, uvE]
  have rightInv : Function.RightInverse components assemble := fun x => huv x
  let iso := LinearEquiv.ofBijective assemble ⟨leftInv.injective, rightInv.surjective⟩
  have halfDim : Module.finrank K E = r := by
    have h := iso.finrank_eq
    rw [Module.finrank_prod, hdim] at h
    omega
  let a := Module.finBasisOfFinrankEq K E halfDim
  let idx : Fin r ⊕ Fin r ≃ Fin 2 × Fin r :=
    { toFun := Sum.elim (fun i => (0, i)) (fun i => (1, i))
      invFun := fun j => if j.1 = 0 then Sum.inl j.2 else Sum.inr j.2
      left_inv := by rintro (i | i) <;> simp
      right_inv := by rintro ⟨i, j⟩; fin_cases i <;> rfl }
  let basis := ((a.prod a).map iso).reindex idx
  have iso_apply (x y : E) : iso (x, y) = (x : V) + v y := rfl
  have first (i : Fin r) : basis (0, i) = (a i : V) := by
    simp [basis, idx, Module.Basis.map_apply, Module.Basis.prod_apply, iso_apply]
  have second (i : Fin r) : basis (1, i) = v (a i : V) := by
    simp [basis, idx, Module.Basis.map_apply, Module.Basis.prod_apply, iso_apply]
  have isoE (x y : E) : B (x : V) (y : V) = 0 := by
    calc
      B (x : V) (y : V) = B (u (v x)) (y : V) := by rw [uvE]
      _ = -B (v x) (u y) := hBu _ _
      _ = 0 := by rw [show u (y : V) = 0 from y.property]; simp
  have isoV (x y : E) : B (v x) (v y) = 0 := by rw [hBv, hv]; simp
  let C : Matrix (Fin r) (Fin r) K := Matrix.of fun i j => B (a i : V) (v (a j : V))
  refine ⟨basis, C, ?_, ?_⟩
  · ext i j
    change B (a j : V) (v (a i : V)) = -B (a i : V) (v (a j : V))
    exact (hsym.eq _ _).trans (hBv _ _)
  · apply Matrix.ext
    rintro ⟨i, k⟩ ⟨j, l⟩
    rw [LinearMap.BilinForm.toMatrix_apply]
    change B (basis (i, k)) (basis (j, l)) =
      (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) K) i j * C k l
    fin_cases i <;> fin_cases j <;> simp [first, second, isoE, isoV, hBv, C]
