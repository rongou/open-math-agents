import OMAStatements.S_mo_121944

-- Original proof by @cclyles. Previous shortening by @rodolfoquint.
-- Shortest-proof record via direct Cayley-Hamilton projection against a cyclic Krylov dual basis.
-- Credit: @whomewhat

open Polynomial Matrix OMA.S_mo_121944

theorem OMA.solution : type_of% @OMA.S_mo_121944.main := by
  let A := givenMatrix
  set p := A.charpoly
  let Q : Matrix (Fin 8) (Fin 8) ℚ := (1/64 : ℚ) •
    !![-64,-64,64,64,-64,-64,64,64;-64,0,0,64,0,-64,64,0;0,0,-32,32,32,-32,0,0;
       16,-16,-16,16,0,0,0,0;8,8,-8,-8,0,0,0,0;0,0,4,4,-4,-4,0,0;
       0,4,-2,2,2,2,0,0;1,-1,1,-1,0,0,0,0]
  let c : Fin 8 → ℚ := ![-256,-128,64,32,16,-8,4,2]
  let e : Fin 8 → ℚ := Pi.single 7 1
  have hp : ∀ i : Fin 8, Q *ᵥ (A ^ i.1 *ᵥ e) = Pi.single i 1 := by decide +kernel
  have h8 : Q *ᵥ (A ^ 8 *ᵥ e) = c := by decide +kernel
  have hd : p.natDegree = 8 := by simp [p]
  have hl : p.coeff 8 = 1 := hd ▸ A.charpoly_monic.coeff_natDegree
  have h : Q *ᵥ (aeval A p *ᵥ e) = 0 := by rw [aeval_self_charpoly A, zero_mulVec, mulVec_zero]
  rw [aeval_eq_sum_range, hd, sum_mulVec, Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range,
    mulVec_add, mulVec_sum] at h
  simp only [smul_mulVec, mulVec_smul, hp, h8, hl, one_smul] at h
  have hc (i : Fin 8) : p.coeff i = -c i := by
    simpa [Finset.sum_apply, Pi.single_apply, add_eq_zero_iff_eq_neg] using congrFun h i
  rw [p.as_sum_range_C_mul_X_pow, hd, Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range,
    hl, map_one, one_mul]
  simp only [hc]
  simp [Fin.sum_univ_eight, c, C_ofNat]; ring
