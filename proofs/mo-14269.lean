import OMAStatements.S_mo_14269
import Mathlib
namespace OMA.S_mo_14269
open Complex

theorem pa0 : pauli 0 = !![0, 1; 1, 0] := rfl
theorem pa1 : pauli 1 = !![0, -I; I, 0] := rfl
theorem pa2 : pauli 2 = !![1, 0; 0, -1] := rfl

theorem dS_eq (ξ : Fin 3 → ℝ) : diracSymbol ξ =
    !![(ξ 2 : ℂ), (ξ 0 : ℂ) - I * ξ 1; (ξ 0 : ℂ) + I * ξ 1, -(ξ 2 : ℂ)] := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [diracSymbol, Fin.sum_univ_three, pa0, pa1, pa2] <;> ring

theorem dS_sq (ξ : Fin 3 → ℝ) : diracSymbol ξ * diracSymbol ξ =
    ((ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [dS_eq]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff, pow_two] <;> (try constructor) <;> ring

theorem dS_herm (ξ : Fin 3 → ℝ) : Matrix.conjTranspose (diracSymbol ξ) = diracSymbol ξ := by
  rw [dS_eq]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Complex.ext_iff]

theorem one_mv (s : ℂ) (v : Fin 2 → ℂ) :
    Matrix.mulVec (s • (1 : Matrix (Fin 2) (Fin 2) ℂ)) v = s • v := by
  funext b; fin_cases b <;> simp [Matrix.mulVec, dotProduct, Matrix.one_apply]

theorem hupd (x : Fin 3 → ℝ) (j j' : Fin 3) :
    HasDerivAt (fun t => Function.update x j t j') ((Pi.single j (1 : ℝ) : Fin 3 → ℝ) j') (x j) :=
  (hasDerivAt_pi.1 (hasDerivAt_update x j (x j))) j'

theorem four_pd (k : Fin 3 → ℤ) (v : Fin 2 → ℂ) (x : Fin 3 → ℝ) (j : Fin 3) :
    partialDeriv j (fourierSpinor k v) x = (I * (k j : ℂ)) • fourierSpinor k v x := by
  funext b
  simp only [partialDeriv, fourierSpinor, Pi.smul_apply, smul_eq_mul]
  have hs : HasDerivAt (fun t => ∑ j' : Fin 3, (((k j' : ℝ) : ℂ) * ((Function.update x j t j' : ℝ) : ℂ)))
      (∑ j' : Fin 3, (((k j' : ℝ) : ℂ) * (((Pi.single j (1 : ℝ) : Fin 3 → ℝ) j' : ℝ) : ℂ))) (x j) :=
    by
      convert HasDerivAt.sum (u := Finset.univ) (fun j' _ => ((hupd x j j').ofReal_comp).const_mul
        (((k j' : ℝ) : ℂ))) using 1
      all_goals rfl
  have hs' : (∑ j' : Fin 3, (((k j' : ℝ) : ℂ) * (((Pi.single j (1 : ℝ) : Fin 3 → ℝ) j' : ℝ) : ℂ)))
      = (k j : ℂ) := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro c _ hc; simp [hc]
    · simp
  rw [hs'] at hs
  have h := ((hs.const_mul I).cexp).mul_const (v b)
  rw [h.deriv, Function.update_eq_self]
  ring

theorem part1 :
    ((∀ j : Fin 3, Matrix.conjTranspose (pauli j) = pauli j ∧ pauli j * pauli j = 1) ∧
      pauli 0 * pauli 1 = Complex.I • pauli 2 ∧
      pauli 1 * pauli 2 = Complex.I • pauli 0 ∧
      pauli 2 * pauli 0 = Complex.I • pauli 1 ∧
      pauli 0 * pauli 1 = -(pauli 1 * pauli 0) ∧
      pauli 1 * pauli 2 = -(pauli 2 * pauli 1) ∧
      pauli 2 * pauli 0 = -(pauli 0 * pauli 2) ∧
      (∀ ξ : Fin 3 → ℝ,
        Matrix.conjTranspose (diracSymbol ξ) = diracSymbol ξ ∧
        diracSymbol ξ * diracSymbol ξ =
          ((ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))) := by
  refine ⟨fun j => ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun ξ => ⟨dS_herm ξ, dS_sq ξ⟩⟩
  · fin_cases j <;> constructor <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [pa0, pa1, pa2, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals (ext a b; fin_cases a <;> fin_cases b <;>
      simp [pa0, pa1, pa2, Matrix.mul_apply, Fin.sum_univ_two])

theorem pdE0 (k1 k2 : ℤ) (w : ℝ → Fin 2 → ℂ) (w' : Fin 2 → ℂ) (y : Fin 3 → ℝ)
    (hw : ∀ b, HasDerivAt (fun s => w s b) (w' b) (y 0)) :
    partialDeriv 0 (fun z => Complex.exp (I * ((k1 : ℂ) * (z 1 : ℂ) + (k2 : ℂ) * (z 2 : ℂ))) • w (z 0)) y =
      Complex.exp (I * ((k1 : ℂ) * (y 1 : ℂ) + (k2 : ℂ) * (y 2 : ℂ))) • w' := by
  funext b
  simp only [partialDeriv, Pi.smul_apply, smul_eq_mul]
  refine HasDerivAt.deriv ?_
  refine ((hw b).const_mul _).congr_of_eventuallyEq ?_
  filter_upwards with t
  simp

theorem pdE1 (k1 k2 : ℤ) (w : ℝ → Fin 2 → ℂ) (y : Fin 3 → ℝ) :
    partialDeriv 1 (fun z => Complex.exp (I * ((k1 : ℂ) * (z 1 : ℂ) + (k2 : ℂ) * (z 2 : ℂ))) • w (z 0)) y =
      (I * (k1 : ℂ)) • (Complex.exp (I * ((k1 : ℂ) * (y 1 : ℂ) + (k2 : ℂ) * (y 2 : ℂ))) • w (y 0)) := by
  funext b
  simp only [partialDeriv, Pi.smul_apply, smul_eq_mul]
  refine HasDerivAt.deriv ?_
  have hlin : HasDerivAt (fun t : ℝ => I * ((k1 : ℂ) * (t : ℂ) + (k2 : ℂ) * (y 2 : ℂ))) (I * k1) (y 1) := by
    have := ((((hasDerivAt_id (y 1)).ofReal_comp).const_mul (k1 : ℂ)).add_const
      ((k2 : ℂ) * (y 2 : ℂ))).const_mul I
    simpa using this
  have hm := hlin.cexp.mul_const (w (y 0) b)
  refine (hm.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards with t
    simp
  · ring

theorem pdE2 (k1 k2 : ℤ) (w : ℝ → Fin 2 → ℂ) (y : Fin 3 → ℝ) :
    partialDeriv 2 (fun z => Complex.exp (I * ((k1 : ℂ) * (z 1 : ℂ) + (k2 : ℂ) * (z 2 : ℂ))) • w (z 0)) y =
      (I * (k2 : ℂ)) • (Complex.exp (I * ((k1 : ℂ) * (y 1 : ℂ) + (k2 : ℂ) * (y 2 : ℂ))) • w (y 0)) := by
  funext b
  simp only [partialDeriv, Pi.smul_apply, smul_eq_mul]
  refine HasDerivAt.deriv ?_
  have hlin : HasDerivAt (fun t : ℝ => I * ((k1 : ℂ) * (y 1 : ℂ) + (k2 : ℂ) * (t : ℂ))) (I * k2) (y 2) := by
    have := ((((hasDerivAt_id (y 2)).ofReal_comp).const_mul (k2 : ℂ)).const_add
      ((k1 : ℂ) * (y 1 : ℂ))).const_mul I
    simpa using this
  have hm := hlin.cexp.mul_const (w (y 0) b)
  refine (hm.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards with t
    simp
  · ring

theorem DE (f g : ℝ → ℝ) (k1 k2 : ℤ) (w : ℝ → Fin 2 → ℂ) (w' : Fin 2 → ℂ) (y : Fin 3 → ℝ)
    (hw : ∀ b, HasDerivAt (fun s => w s b) (w' b) (y 0)) :
    spinCDirac (fun z => ![0, f (z 0), g (z 0)])
      (fun z => Complex.exp (I * ((k1 : ℂ) * (z 1 : ℂ) + (k2 : ℂ) * (z 2 : ℂ))) • w (z 0)) y =
    Complex.exp (I * ((k1 : ℂ) * (y 1 : ℂ) + (k2 : ℂ) * (y 2 : ℂ))) •
      (Matrix.mulVec (pauli 0) ((-I) • w') +
        Matrix.mulVec (pauli 1) (((k1 : ℂ) + (f (y 0) : ℂ)) • w (y 0)) +
        Matrix.mulVec (pauli 2) (((k2 : ℂ) + (g (y 0) : ℂ)) • w (y 0))) := by
  simp only [spinCDirac, Fin.sum_univ_three, pdE0 k1 k2 w w' y hw, pdE1 k1 k2 w y, pdE2 k1 k2 w y]
  generalize Complex.exp (I * ((k1 : ℂ) * (y 1 : ℂ) + (k2 : ℂ) * (y 2 : ℂ))) = e
  funext b
  fin_cases b <;>
    simp [dotProduct, Fin.sum_univ_two, pa0, pa1, pa2, Complex.ext_iff] <;>
    (try constructor) <;> ring

end OMA.S_mo_14269

open Complex OMA.S_mo_14269 in
/-- Pauli algebra and the Dirac symbol squaring to |ξ|², plane waves diagonalize the constant-potential Dirac operator with eigenvalues ±|ξ|, gauge covariance under ψ ↦ e^{-iφ}ψ, and the Lichnerowicz-type formula for the square in a magnetic field depending on x₀. -/
theorem OMA.solution : type_of% @OMA.S_mo_14269.main := by
  refine ⟨part1, ⟨fun a k v x => ?_, fun ξ => ?_⟩, ?_, ?_⟩
  · simp only [spinCDirac, four_pd, fourierSpinor, dS_eq]
    funext b
    fin_cases b <;>
      simp [dotProduct, Fin.sum_univ_two, Fin.sum_univ_three, pa0, pa1, pa2] <;>
      ring_nf <;> simp <;> ring
  · intro r
    have hr2 : r ^ 2 = ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2 := Real.sq_sqrt (by positivity)
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    refine ⟨fun c v hv h => ?_, ?_⟩
    · have h2 : Matrix.mulVec (diracSymbol ξ) (Matrix.mulVec (diracSymbol ξ) v) = (c ^ 2) • v := by
        rw [h, Matrix.mulVec_smul, h, smul_smul, sq]
      rw [Matrix.mulVec_mulVec, dS_sq, one_mv] at h2
      have h3 : (((ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2 : ℝ) : ℂ) - c ^ 2) • v = 0 := by
        rw [sub_smul, h2, sub_self]
      have h4 := (smul_eq_zero.1 h3).resolve_right hv
      rw [← hr2, sub_eq_zero] at h4
      push_cast at h4
      exact sq_eq_sq_iff_eq_or_eq_neg.1 h4.symm
    · rw [dS_eq]
      by_cases h01 : ξ 0 = 0 ∧ ξ 1 = 0
      · obtain ⟨h0, h1⟩ := h01
        have hr : r = |ξ 2| := by
          rw [← Real.sqrt_sq_eq_abs]; simp only [r, h0, h1]; ring_nf
        rcases le_or_gt 0 (ξ 2) with hp | hn
        · rw [abs_of_nonneg hp] at hr
          refine ⟨![1, 0], ![0, 1], ?_, ?_, ?_, ?_, ?_⟩
          · intro h; have := congrFun h 0; simp at this
          · intro h; have := congrFun h 1; simp at this
          · simp
          · funext b; fin_cases b <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0, h1, hr]
          · funext b; fin_cases b <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0, h1, hr]
        · rw [abs_of_neg hn] at hr
          refine ⟨![0, 1], ![1, 0], ?_, ?_, ?_, ?_, ?_⟩
          · intro h; have := congrFun h 1; simp at this
          · intro h; have := congrFun h 0; simp at this
          · simp
          · funext b; fin_cases b <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0, h1, hr]
          · funext b; fin_cases b <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0, h1, hr]
      · have hw : ((ξ 0 : ℂ) - I * ξ 1) ≠ 0 := by
          intro h
          apply h01
          have hre := congrArg Complex.re h
          have him := congrArg Complex.im h
          simp at hre him
          exact ⟨hre, him⟩
        refine ⟨![(ξ 0 : ℂ) - I * ξ 1, (r : ℂ) - ξ 2], ![(ξ 0 : ℂ) - I * ξ 1, -(r : ℂ) - ξ 2],
          ?_, ?_, ?_, ?_, ?_⟩
        · intro h; exact hw (by simpa using congrFun h 0)
        · intro h; exact hw (by simpa using congrFun h 0)
        · simp [Complex.ext_iff]; constructor <;> nlinarith [hr2]
        · funext b; fin_cases b <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Complex.ext_iff] <;>
            constructor <;> nlinarith [hr2]
        · funext b; fin_cases b <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Complex.ext_iff] <;>
            constructor <;> nlinarith [hr2]
  · intro α φ dφ ψ x hφ hψ
    have hpd : ∀ j : Fin 3, partialDeriv j (fun y => Complex.exp (-I * (φ y : ℂ)) • ψ y) x =
        (-I * (dφ j : ℂ) * Complex.exp (-I * (φ x : ℂ))) • ψ x +
          Complex.exp (-I * (φ x : ℂ)) • partialDeriv j ψ x := by
      intro j
      funext b
      simp only [partialDeriv, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      have he := (((hφ j).ofReal_comp).const_mul (-I)).cexp
      have hp := he.mul (hψ j b).hasDerivAt
      have h3 := hp.deriv
      simp only [Function.update_eq_self] at h3
      rw [show (fun t => cexp (-I * ↑(φ (Function.update x j t))) * ψ (Function.update x j t) b) =
        ((fun x_1 => cexp (-I * ↑(φ (Function.update x j x_1)))) *
          fun t => ψ (Function.update x j t) b) from rfl, h3]
      ring
    simp only [spinCDirac, hpd]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Matrix.mulVec_smul]
    congr 1
    funext b
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    linear_combination (dφ j * Complex.exp (-I * (φ x : ℂ)) * ψ x b) * Complex.I_sq
  · intro f g f' g' k1 k2 u u' u'' x hf hg hu hu''
    dsimp only
    refine ⟨?_, ⟨fun h => ?_, fun h => ?_⟩, ?_⟩
    · ext a b
      fin_cases a <;> fin_cases b <;> simp [pa1, pa2]
    · have h00 := congrFun (congrFun h 0) 0
      have h01 := congrFun (congrFun h 0) 1
      simp [pa1, pa2] at h00 h01
      exact ⟨by simpa using h00, by simpa using h01⟩
    · obtain ⟨h1, h2⟩ := h
      subst h1; subst h2; simp
    · have hD1 : spinCDirac (fun y => ![0, f (y 0), g (y 0)])
          (fun y => Complex.exp (I * ((k1 : ℂ) * (y 1 : ℂ) + (k2 : ℂ) * (y 2 : ℂ))) • u (y 0)) =
          fun y => Complex.exp (I * ((k1 : ℂ) * (y 1 : ℂ) + (k2 : ℂ) * (y 2 : ℂ))) •
            (Matrix.mulVec (pauli 0) ((-I) • u' (y 0)) +
              Matrix.mulVec (pauli 1) (((k1 : ℂ) + (f (y 0) : ℂ)) • u (y 0)) +
              Matrix.mulVec (pauli 2) (((k2 : ℂ) + (g (y 0) : ℂ)) • u (y 0))) :=
        funext fun y => DE f g k1 k2 u (u' (y 0)) y (fun b => hu (y 0) b)
      rw [hD1]
      have hF : HasDerivAt (fun s : ℝ => (f s : ℂ)) (f' : ℂ) (x 0) := hf.ofReal_comp
      have hG : HasDerivAt (fun s : ℝ => (g s : ℂ)) (g' : ℂ) (x 0) := hg.ofReal_comp
      have hW : ∀ b, HasDerivAt (fun s => (Matrix.mulVec (pauli 0) ((-I) • u' s) +
              Matrix.mulVec (pauli 1) (((k1 : ℂ) + (f s : ℂ)) • u s) +
              Matrix.mulVec (pauli 2) (((k2 : ℂ) + (g s : ℂ)) • u s)) b)
          ((Matrix.mulVec (pauli 0) ((-I) • u'' (x 0)) +
              Matrix.mulVec (pauli 1) ((f' : ℂ) • u (x 0) + ((k1 : ℂ) + (f (x 0) : ℂ)) • u' (x 0)) +
              Matrix.mulVec (pauli 2) ((g' : ℂ) • u (x 0) + ((k2 : ℂ) + (g (x 0) : ℂ)) • u' (x 0))) b)
          (x 0) := by
        intro b
        fin_cases b
        · have h1 := (((hu'' 1).const_mul (-I)).add
            (((hF.const_add (k1 : ℂ)).mul (hu (x 0) 1)).const_mul (-I))).add
            ((hG.const_add (k2 : ℂ)).mul (hu (x 0) 0))
          refine (h1.congr_of_eventuallyEq ?_).congr_deriv ?_
          · filter_upwards with s
            simp [dotProduct, Fin.sum_univ_two, pa0, pa1, pa2] <;> ring
          · simp [dotProduct, Fin.sum_univ_two, pa0, pa1, pa2] <;> ring
        · have h1 := (((hu'' 0).const_mul (-I)).add
            (((hF.const_add (k1 : ℂ)).mul (hu (x 0) 0)).const_mul I)).sub
            ((hG.const_add (k2 : ℂ)).mul (hu (x 0) 1))
          refine (h1.congr_of_eventuallyEq ?_).congr_deriv ?_
          · filter_upwards with s
            simp [dotProduct, Fin.sum_univ_two, pa0, pa1, pa2] <;> ring
          · simp [dotProduct, Fin.sum_univ_two, pa0, pa1, pa2] <;> ring
      refine (DE f g k1 k2 _ _ x hW).trans ?_
      congr 1
      funext b
      fin_cases b <;>
        simp [dotProduct, Fin.sum_univ_two, pa0, pa1, pa2, Complex.ext_iff,
          pow_two, Matrix.vecHead, Matrix.vecTail] <;>
        (try constructor) <;> ring
