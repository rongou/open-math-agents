import OMAStatements.S_mo_51449
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv

namespace OMA.P_mo_51449

open Filter Topology

private lemma upper_pow_succ (a b : ℝ) (k : ℕ) :
    (!![a, b; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) ^ (k + 1) =
      a ^ k • (!![a, b; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, smul_mul_assoc, pow_succ, mul_smul]
    congr 1
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma exp_upper_entries (a b : ℝ) (ha : a ≠ 0) :
    NormedSpace.exp (!![a, b; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) =
      !![Real.exp a, (Real.exp a - 1) * (b / a); 0, 1] := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![a, b; 0, 0]
  have hentry : ∀ i j : Fin 2,
      HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹ • M ^ k) i j) ((NormedSpace.exp M) i j) := by
    intro i j
    letI := Matrix.frobeniusNormedRing (m := Fin 2) (α := ℝ)
    letI := Matrix.frobeniusNormedAlgebra (m := Fin 2) (R := ℝ) (α := ℝ)
    letI : NormedAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℝ) :=
      NormedAlgebra.restrictScalars ℚ ℝ (Matrix (Fin 2) (Fin 2) ℝ)
    have hsum := NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) M
    let L : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] ℝ :=
      { toFun := fun X => X i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hL := hsum.map L.toAddMonoidHom L.continuous_of_finiteDimensional
    change HasSum (fun k : ℕ => ((NormedSpace.expSeries ℝ (Matrix (Fin 2) (Fin 2) ℝ) k) fun _ => M) i j)
      ((NormedSpace.exp M) i j) at hL
    simpa [NormedSpace.expSeries_apply_eq] using hL
  have hexp_a : HasSum (fun k : ℕ => (k.factorial : ℝ)⁻¹ * a ^ k) (Real.exp a) := by
    have h := NormedSpace.expSeries_div_hasSum_exp a
    rw [← Real.exp_eq_exp_ℝ] at h
    simpa [div_eq_inv_mul] using h
  ext i j
  fin_cases i <;> fin_cases j
  · have h00 : (fun k : ℕ => ((k.factorial : ℝ)⁻¹ • M ^ k) 0 0) =
        fun k : ℕ => (k.factorial : ℝ)⁻¹ * a ^ k := by
      ext k
      cases k with
      | zero => simp [M]
      | succ k =>
        rw [upper_pow_succ a b k]
        simp [pow_succ]
    have h := hentry 0 0
    rw [h00] at h
    exact h.unique hexp_a
  · have h01 : HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹ • M ^ k) 0 1)
        ((Real.exp a - 1) * (b / a)) := by
      rw [← hasSum_nat_add_iff' 1]
      have hterm : (fun k : ℕ => (((k + 1).factorial : ℝ)⁻¹ • M ^ (k + 1)) 0 1) =
          fun k : ℕ => (((k + 1).factorial : ℝ)⁻¹ * a ^ (k + 1)) * (b / a) := by
        ext k
        rw [upper_pow_succ a b k]
        simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, smul_eq_mul, pow_succ]
        field_simp [ha]
      rw [hterm]
      have hshift : HasSum (fun k : ℕ => ((k + 1).factorial : ℝ)⁻¹ * a ^ (k + 1)) (Real.exp a - 1) := by
        have h := (hasSum_nat_add_iff' 1).mpr hexp_a
        simpa using h
      simpa [M] using hshift.mul_right (b / a)
    exact (hentry 0 1).unique h01
  · have h10 : (fun k : ℕ => ((k.factorial : ℝ)⁻¹ • M ^ k) 1 0) = fun _ => 0 := by
      ext k
      cases k with
      | zero => simp [M]
      | succ k => rw [upper_pow_succ a b k]; simp
    have h := hentry 1 0
    rw [h10] at h
    exact h.unique hasSum_zero
  · have h11 : HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹ • M ^ k) 1 1) 1 := by
      rw [← hasSum_nat_add_iff' 1]
      have hterm : (fun k : ℕ => (((k + 1).factorial : ℝ)⁻¹ • M ^ (k + 1)) 1 1) = fun _ => 0 := by
        ext k; rw [upper_pow_succ a b k]; simp
      rw [hterm]
      simp [M, hasSum_zero]
    exact (hentry 1 1).unique h11

end OMA.P_mo_51449

theorem OMA.solution : type_of% @OMA.S_mo_51449.main := by
  open Filter Topology in
  constructor
  · intro 𝔸 _ _ _ A B w t w' hAB hw
    letI : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
    have hcomm : Commute A B := hAB
    have hsplit : (fun s : ℝ => NormedSpace.exp (s • A + w s • B)) =
        fun s : ℝ => NormedSpace.exp (s • A) * NormedSpace.exp (w s • B) := by
      ext s
      exact NormedSpace.exp_add_of_commute ((hcomm.smul_left s).smul_right (w s))
    rw [hsplit]
    have h1 : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • A)) (A * NormedSpace.exp (t • A)) t := by
      simpa [mul_comm] using hasDerivAt_exp_smul_const' A t
    have h2 : HasDerivAt (fun s : ℝ => NormedSpace.exp (w s • B))
        (w' • (B * NormedSpace.exp (w t • B))) t := by
      have hB := hasDerivAt_exp_smul_const' B (w t)
      exact hB.scomp t hw
    have hprod := h1.mul h2
    refine hprod.congr_deriv ?_
    have hcomm_exp : Commute (NormedSpace.exp (t • A)) B :=
      (hcomm.smul_left t).exp_left
    have hadd : NormedSpace.exp (t • A + w t • B) =
        NormedSpace.exp (t • A) * NormedSpace.exp (w t • B) :=
      NormedSpace.exp_add_of_commute ((hcomm.smul_left t).smul_right (w t))
    rw [hadd, add_mul, smul_mul_assoc, mul_smul_comm, ← mul_assoc, ← mul_assoc, hcomm_exp.eq]
    simp only [mul_assoc]
  · dsimp only
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
    constructor
    · intro hEq
      have h01 := congr_fun (congr_fun hEq 0) 1
      simp [Matrix.mul_apply, Fin.sum_univ_two] at h01
    · have hM : ∀ s : ℝ, s • A + (s ^ 2) • B = !![s ^ 2, s; 0, 0] := by
        intro s
        ext i j; fin_cases i <;> fin_cases j <;> simp [A, B]
      have hev : (fun s : ℝ => (NormedSpace.exp (s • A + (s ^ 2) • B)) 0 1) =ᶠ[𝓝 (1 : ℝ)]
          fun s : ℝ => (Real.exp (s ^ 2) - 1) / s := by
        filter_upwards [Ioi_mem_nhds one_pos] with s hs
        have hs0 : 0 < s := hs
        rw [hM s, OMA.P_mo_51449.exp_upper_entries (s ^ 2) s (sq_pos_of_pos hs0).ne']
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp [hs0.ne']
      have hderiv_val : deriv (fun s : ℝ => (NormedSpace.exp (s • A + (s ^ 2) • B)) 0 1) 1 =
          Real.exp 1 + 1 := by
        rw [hev.deriv_eq]
        have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * (1 : ℝ)) 1 := by
          simpa using hasDerivAt_pow 2 (1 : ℝ)
        have hnum : HasDerivAt (fun s : ℝ => Real.exp (s ^ 2) - 1) (Real.exp 1 * 2) 1 := by
          simpa using (hsq.exp).sub_const (1 : ℝ)
        have hdiv := hnum.fun_div (hasDerivAt_id (1 : ℝ)) one_ne_zero
        have hd := hdiv.deriv
        simp only [id_eq, one_pow, mul_one, div_one] at hd
        linarith
      have hrhs : ((A + (2 : ℝ) • B) * NormedSpace.exp ((1 : ℝ) • A + (1 : ℝ) • B)) 0 1 =
          2 * Real.exp 1 - 1 := by
        have h1 : (1 : ℝ) • A + (1 : ℝ) • B = !![1, 1; 0, 0] := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [A, B]
        rw [h1, OMA.P_mo_51449.exp_upper_entries 1 1 one_ne_zero]
        simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
        ring
      rw [hderiv_val, hrhs]
      intro hEq
      have he2 : Real.exp 1 = 2 := by linarith
      have hge : (5 / 2 : ℝ) ≤ Real.exp 1 := by
        have h := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) zero_le_one 3
        simp [Finset.sum_range_succ, Nat.factorial] at h
        linarith
      linarith
