import OMAStatements.S_mo_420573
import Mathlib
open OMA.S_mo_420573 MvPolynomial Matrix
private theorem obstruction {k : Type} [Field k] [Infinite k] (S : Set (PrimeSpectrum (MvPolynomial (Fin 2) k))) (hS : IsLocallyClosed S) (hs : ∀ v : Fin 2 → k, point v ∈ S ↔ ∃ z, v 0 * z = v 1) : False := by
  classical
  obtain ⟨U,Z,hU,hZ,rfl⟩ := hS
  obtain ⟨I,rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus _).mp hZ
  have allZ (v : Fin 2 → k) : point v ∈ PrimeSpectrum.zeroLocus I := by
    intro f hf
    have h : X (0 : Fin 2) * f = 0 := MvPolynomial.funext fun w => by
      simp only [map_mul, eval_X, map_zero]
      by_cases hw : w 0 = 0
      · simp [hw]
      · exact mul_eq_zero_of_right _ (((hs w).2 ⟨w 1 / w 0, by field_simp⟩).2 hf)
    simp [(mul_eq_zero.mp h).resolve_left (X_ne_zero _)]
  obtain ⟨J,hJ⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus _).mp hU.isClosed_compl
  have hn : ¬ point (0 : Fin 2 → k) ∈ PrimeSpectrum.zeroLocus J := by
    rw [← hJ]
    exact fun h => h ((hs 0).2 ⟨0, by simp⟩).1
  rw [PrimeSpectrum.mem_zeroLocus, Set.not_subset] at hn
  obtain ⟨f,hf,hn⟩ := hn
  let g := bind₁ (fun j : Fin 2 => if j = 0 then 0 else X (1 : Fin 2)) f
  have hg (v : Fin 2 → k) : eval v g = eval (fun j : Fin 2 => if j = 0 then 0 else v 1) f := by
    change eval₂Hom (RingHom.id k) v _ = _
    rw [eval₂Hom_bind₁]
    apply eval₂Hom_congr rfl _ rfl
    funext j
    split <;> simp_all
  have hzero : X (1 : Fin 2) * g = 0 := MvPolynomial.funext fun v => by
    simp only [map_mul, eval_X, map_zero, hg]
    by_cases hv : v 1 = 0
    · simp [hv]
    · let w : Fin 2 → k := fun j => if j = 0 then 0 else v 1
      have hnU : point w ∉ U := by
        intro h
        obtain ⟨z,hz⟩ := (hs w).1 ⟨h, allZ w⟩
        exact hv (by simpa [w] using hz.symm)
      exact mul_eq_zero_of_right _ ((hJ ▸ hnU : point w ∈ PrimeSpectrum.zeroLocus J) hf)
  exact hn (by simpa [point, (mul_eq_zero.mp hzero).resolve_left (X_ne_zero _)] using (hg 0).symm)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_420573.main) := by
  classical
  intro H
  let k := AlgebraicClosure ℚ
  let R := MvPolynomial (Fin 2) k
  let A : Matrix (Fin 2) (Fin 2) R := !![0,X 0; 0,0]
  let u : Fin 2 → R := ![-X 1,0]
  have hA : A * A = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have hu : A.mulVec u = 0 := by
    ext i
    fin_cases i <;> simp [A,u,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  obtain ⟨S,hS,hs⟩ := H k 2 A u hA hu
  apply obstruction S hS
  intro v
  rw [hs]
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨z 1, by simpa [A,u,Matrix.mulVec,dotProduct,Fin.sum_univ_two,← sub_eq_add_neg,sub_eq_zero] using congrFun hz 0⟩
  · rintro ⟨z,hz⟩
    refine ⟨![0,z], funext fun i => ?_⟩
    fin_cases i <;> simp [A,u,Matrix.mulVec,dotProduct,Fin.sum_univ_two,hz]
