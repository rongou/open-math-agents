import OMAStatements.S_mo_503305

/-!
Disproof of Question 1 of https://mathoverflow.net/questions/503305 (the claim is false).

Counterexample: `U0 = [[1,2,2],[0,1,2],[0,0,1]]`, the Cartan matrix of the radical square zero
algebra of the quiver with two arrows `1 → 2`, two arrows `2 → 3` and two arrows `1 → 3`.
Then `U0⁻¹ = [[1,-2,2],[0,1,-2],[0,0,1]]`, and `M = (U0⁻¹ + (U0⁻¹)ᵀ)/2` is the rank one matrix
`v vᵀ` with `v = (1,-1,1)`. The Coxeter matrix is `C = [[-1,2,-2],[-2,3,-2],[-2,2,-1]]` and
`C² = 1`, so `C` has finite order. But `s_1 s_2 = [[3,-2,2],[2,-1,2],[0,0,1]]` and
`(s_1 s_2)^k = [[2k+1,-2k,2k],[2k,1-2k,2k],[0,0,1]]` (induction on `k`), so the powers
`(s_1 s_2)^k` are pairwise distinct elements of `G_A`, which is therefore infinite.
`controls_product` checks that `s_1 s_2 s_3 = C` for this algebra.
-/

open scoped Matrix

namespace OMA.P_mo_503305

open OMA.S_mo_503305

/-- Cartan matrix of the radical square zero algebra of the quiver with two arrows `1 → 2`,
two arrows `2 → 3` and two arrows `1 → 3`. -/
def U0 : Matrix (Fin 3) (Fin 3) ℕ := !![1, 2, 2; 0, 1, 2; 0, 0, 1]

/-- Its inverse. -/
def V0 : Matrix (Fin 3) (Fin 3) ℝ := !![1, -2, 2; 0, 1, -2; 0, 0, 1]

theorem cart_U0 : IsCartanOfAcyclic U0 := by
  refine ⟨fun i => ?_, fun i j h => ?_⟩
  · fin_cases i <;> rfl
  · fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert h; decide)

theorem cartan_U0 : cartan U0 = !![1, 2, 2; 0, 1, 2; 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cartan, U0]

theorem mul_V0 : cartan U0 * V0 = 1 := by
  rw [cartan_U0]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [V0, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

theorem inv_U0 : (cartan U0)⁻¹ = V0 := Matrix.inv_eq_right_inv mul_V0

theorem gram_U0 : gram U0 = !![1, -1, 1; -1, 1, -1; 1, -1, 1] := by
  unfold gram
  rw [inv_U0]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [V0] <;> norm_num

theorem coxeter_U0 : coxeterMatrix U0 = !![-1, 2, -2; -2, 3, -2; -2, 2, -1] := by
  unfold coxeterMatrix
  rw [inv_U0, cartan_U0]
  ext i j
  simp only [Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;> simp [V0] <;> norm_num

theorem coxeter_sq : coxeterMatrix U0 ^ 2 = 1 := by
  rw [coxeter_U0, sq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

theorem fin_U0 : IsOfFinOrder (coxeterMatrix U0) :=
  isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by norm_num, coxeter_sq⟩

/-- The three reflections of `U0` written out. -/
def r0 (x : Fin 3 → ℝ) : Fin 3 → ℝ := ![-x 0 + 2 * x 1 - 2 * x 2, x 1, x 2]
def r1 (x : Fin 3 → ℝ) : Fin 3 → ℝ := ![x 0, 2 * x 0 - x 1 + 2 * x 2, x 2]
theorem sp0 (x : Fin 3 → ℝ) : scalarProd U0 x (stdVec 0) = x 0 - x 1 + x 2 := by
  simp [scalarProd, gram_U0, stdVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    Pi.single_apply] <;> ring

theorem sp1 (x : Fin 3 → ℝ) : scalarProd U0 x (stdVec 1) = -x 0 + x 1 - x 2 := by
  simp [scalarProd, gram_U0, stdVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    Pi.single_apply] <;> ring

theorem sRefl0 : sRefl U0 0 = r0 := by
  funext x j
  simp only [sRefl, sp0]
  fin_cases j <;> simp [r0, stdVec] <;> ring

theorem sRefl1 : sRefl U0 1 = r1 := by
  funext x j
  simp only [sRefl, sp1]
  fin_cases j <;> simp [r1, stdVec] <;> ring

theorem r0_inv : Function.Involutive r0 := by
  intro x
  funext j
  fin_cases j <;> simp [r0] <;> ring

theorem r1_inv : Function.Involutive r1 := by
  intro x
  funext j
  fin_cases j <;> simp [r1] <;> ring

noncomputable def σ0 : Equiv.Perm (Fin 3 → ℝ) := Function.Involutive.toPerm r0 r0_inv
noncomputable def σ1 : Equiv.Perm (Fin 3 → ℝ) := Function.Involutive.toPerm r1 r1_inv

theorem σ0_apply (x) : σ0 x = r0 x := rfl

theorem σ1_apply (x) : σ1 x = r1 x := rfl

theorem σ0_mem : σ0 ∈ reflGroup U0 :=
  Subgroup.subset_closure ⟨0, by rw [sRefl0]; rfl⟩

theorem σ1_mem : σ1 ∈ reflGroup U0 :=
  Subgroup.subset_closure ⟨1, by rw [sRefl1]; rfl⟩

/-- Closed form of the powers of `s_1 s_2`. -/
def pk (k : ℕ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![(2 * k + 1) * x 0 - 2 * k * x 1 + 2 * k * x 2,
    2 * k * x 0 + (1 - 2 * k) * x 1 + 2 * k * x 2, x 2]

theorem pow_apply (k : ℕ) (x : Fin 3 → ℝ) : ((σ0 * σ1) ^ k) x = pk k x := by
  induction k with
  | zero =>
    funext j
    fin_cases j <;> simp [pk]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    show σ0 (σ1 (pk k x)) = pk (k + 1) x
    funext j
    fin_cases j <;> simp [pk, σ0_apply, σ1_apply, r0, r1] <;> ring

theorem pow_inj : Function.Injective (fun k : ℕ => (σ0 * σ1) ^ k) := by
  intro k l h
  have h1 := congrArg (fun σ : Equiv.Perm (Fin 3 → ℝ) => σ ![1, 0, 0] 0) h
  have h2 : (2 * (k : ℝ) + 1) = 2 * (l : ℝ) + 1 := by
    simpa [pk, pow_apply] using h1
  have h3 : (k : ℝ) = l := by linarith
  exact_mod_cast h3

theorem not_fin : ¬ Finite (reflGroup U0) := by
  intro _
  have hmem : ∀ k : ℕ, (σ0 * σ1) ^ k ∈ reflGroup U0 :=
    fun k => Subgroup.pow_mem _ (Subgroup.mul_mem _ σ0_mem σ1_mem) k
  have : Infinite (reflGroup U0) :=
    Infinite.of_injective (fun k : ℕ => ⟨(σ0 * σ1) ^ k, hmem k⟩)
      (fun k l h => pow_inj (congrArg Subtype.val h))
  exact not_finite (reflGroup U0)

end OMA.P_mo_503305

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_503305.main) := by
  intro h
  exact OMA.P_mo_503305.not_fin
    ((h 3 OMA.P_mo_503305.U0 OMA.P_mo_503305.cart_U0).mpr OMA.P_mo_503305.fin_U0)
