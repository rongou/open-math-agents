import OMAStatements.S_mo_488827

open MvPolynomial
open OMA.S_mo_488827

private lemma pderiv_comm_local (i j : Fin 4) (f : MvPolynomial (Fin 4) ℝ) :
    pderiv i (pderiv j f) = pderiv j (pderiv i f) := by
  induction f using MvPolynomial.induction_on' with
  | monomial m c =>
    by_cases hij : i = j
    · subst hij; rfl
    · simp only [pderiv_monomial]
      have hsub : m - Finsupp.single j 1 - Finsupp.single i 1 =
                  m - Finsupp.single i 1 - Finsupp.single j 1 := by
        ext k; exact tsub_right_comm
      rw [hsub]
      congr 1
      simp [hij, Ne.symm hij]
      ring
  | add p q hp hq =>
    simp only [map_add, hp, hq]

set_option maxHeartbeats 800000 in
private lemma sklyanin_jacobi (f g h : MvPolynomial (Fin 4) ℝ) :
    sklyaninBracket f (sklyaninBracket g h) +
    sklyaninBracket g (sklyaninBracket h f) +
    sklyaninBracket h (sklyaninBracket f g) = 0 := by
  have hp2 : ∀ i : Fin 4, pderiv i (2 : MvPolynomial (Fin 4) ℝ) = 0 := fun i => by
    rw [← map_ofNat C 2, pderiv_C]
  unfold sklyaninBracket
  dsimp only
  simp only [map_add, map_sub, Derivation.leibniz, pderiv_X, Pi.single_apply, hp2,
    Fin.isValue, ↓reduceIte, Fin.reduceEq]
  have h01f := pderiv_comm_local 1 0 f
  have h02f := pderiv_comm_local 2 0 f
  have h03f := pderiv_comm_local 3 0 f
  have h12f := pderiv_comm_local 2 1 f
  have h13f := pderiv_comm_local 3 1 f
  have h23f := pderiv_comm_local 3 2 f
  have h01g := pderiv_comm_local 1 0 g
  have h02g := pderiv_comm_local 2 0 g
  have h03g := pderiv_comm_local 3 0 g
  have h12g := pderiv_comm_local 2 1 g
  have h13g := pderiv_comm_local 3 1 g
  have h23g := pderiv_comm_local 3 2 g
  have h01h := pderiv_comm_local 1 0 h
  have h02h := pderiv_comm_local 2 0 h
  have h03h := pderiv_comm_local 3 0 h
  have h12h := pderiv_comm_local 2 1 h
  have h13h := pderiv_comm_local 3 1 h
  have h23h := pderiv_comm_local 3 2 h
  rw [h01f, h02f, h03f, h12f, h13f, h23f,
      h01g, h02g, h03g, h12g, h13g, h23g,
      h01h, h02h, h03h, h12h, h13h, h23h]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_488827.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨!![2, 0; 0, 0], !![0, 2; 0, 0], !![0, 0; 0, -1], !![0, 0; 1, 0], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Fintype.linearIndependent_iff]
      intro c hc
      have h00 := congr_fun (congr_fun hc 0) 0
      have h01 := congr_fun (congr_fun hc 0) 1
      have h10 := congr_fun (congr_fun hc 1) 0
      have h11 := congr_fun (congr_fun hc 1) 1
      simp [Fin.sum_univ_four] at h00 h01 h10 h11
      intro i
      fin_cases i <;> simp_all
    · ext i j; fin_cases i <;> fin_cases j <;> simp
    · ext i j; fin_cases i <;> fin_cases j <;> simp
    · ext i j; fin_cases i <;> fin_cases j <;> simp
    · ext i j; fin_cases i <;> fin_cases j <;> simp
    · ext i j; fin_cases i <;> fin_cases j <;> simp
    · ext i j; fin_cases i <;> fin_cases j <;> simp
  · intro f g
    unfold sklyaninBracket
    ring
  · intro f g h
    unfold sklyaninBracket
    simp only [Derivation.leibniz]
    ring
  · exact sklyanin_jacobi
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [prodSklyaninBracket, sklyaninBracket, matMulCoord, pderiv_X, bind₁_X_right, map_ofNat] <;>
      ring
