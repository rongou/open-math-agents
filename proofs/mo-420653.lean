import OMAStatements.S_mo_420653
import Mathlib

-- Problem: mo-420653
-- Upstream: https://mathoverflow.net/questions/420653
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux420653

open MvPolynomial OMA.S_mo_420653

theorem v_lt (R : Type) [CommRing R] (n : ℕ) (l k : Fin n) (h : l < k) : vMat R n l k = 0 := by
  have h1 : ¬ k < l := not_lt.mpr h.le
  have h2 : l ≠ k := h.ne
  simp [vMat, h1, h2]

theorem v_self (R : Type) [CommRing R] (n : ℕ) (k : Fin n) : vMat R n k k = 1 := by
  simp [vMat]

theorem u_gt (R : Type) [CommRing R] (n : ℕ) (l k : Fin n) (h : k < l) : uMat R n l k = 0 := by
  have h1 : ¬ l < k := not_lt.mpr h.le
  have h2 : l ≠ k := h.ne'
  simp [uMat, h1, h2]

theorem u_self (R : Type) [CommRing R] (n : ℕ) (k : Fin n) : uMat R n k k = 1 := by
  simp [uMat]

theorem det_u (R : Type) [CommRing R] (n : ℕ) : (uMat R n).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [u_self]
  · intro i j hij
    exact u_gt R n i j hij

theorem det_v (R : Type) [CommRing R] (n : ℕ) : (vMat R n).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · simp [v_self]
  · intro i j hij
    exact v_lt R n i j hij

theorem u_eq (R : Type) [CommRing R] (n : ℕ) (i k : Fin n) :
    uMat R n i k = (uMat R n * vMat R n) i k -
      ∑ l, if k < l then uMat R n i l * vMat R n l k else 0 := by
  rw [eq_sub_iff_add_eq, Matrix.mul_apply]
  have h : ∀ l, uMat R n i l * vMat R n l k =
      (if l = k then uMat R n i k else 0) +
        (if k < l then uMat R n i l * vMat R n l k else 0) := by
    intro l
    rcases lt_trichotomy l k with h | h | h
    · have h1 : ¬ k < l := not_lt.mpr h.le
      simp [v_lt R n l k h, h.ne, h1]
    · subst h
      simp [v_self]
    · simp [h, h.ne']
  rw [Finset.sum_congr rfl (fun l _ => h l), Finset.sum_add_distrib]
  simp

theorem v_eq (R : Type) [CommRing R] (n : ℕ) (i k : Fin n) :
    vMat R n k i = (uMat R n * vMat R n) k i -
      ∑ l, if k < l then uMat R n k l * vMat R n l i else 0 := by
  rw [eq_sub_iff_add_eq, Matrix.mul_apply]
  have h : ∀ l, uMat R n k l * vMat R n l i =
      (if l = k then vMat R n k i else 0) +
        (if k < l then uMat R n k l * vMat R n l i else 0) := by
    intro l
    rcases lt_trichotomy l k with h | h | h
    · have h1 : ¬ k < l := not_lt.mpr h.le
      simp [u_gt R n k l h, h.ne, h1]
    · subst h
      simp [u_self]
    · simp [h, h.ne']
  rw [Finset.sum_congr rfl (fun l _ => h l), Finset.sum_add_distrib]
  simp

theorem key (R : Type) [CommRing R] (n : ℕ) (A : Subring (MvPolynomial (Idx n) R))
    (hA : ∀ i j, (uMat R n * vMat R n) i j ∈ A) :
    ∀ d : ℕ, ∀ k : Fin n, n - k.val ≤ d → ∀ i : Fin n, uMat R n i k ∈ A ∧ vMat R n k i ∈ A := by
  intro d
  induction d with
  | zero =>
    intro k hk
    have := k.isLt
    omega
  | succ d ih =>
    intro k hk i
    have hl : ∀ l : Fin n, k < l → ∀ j, uMat R n j l ∈ A ∧ vMat R n l j ∈ A := by
      intro l hkl j
      apply ih l
      have : k.val < l.val := hkl
      omega
    constructor
    · rw [u_eq]
      refine A.sub_mem (hA _ _) (A.sum_mem fun l _ => ?_)
      split_ifs with h
      · exact A.mul_mem (hl l h i).1 (hl l h k).2
      · exact A.zero_mem
    · rw [v_eq]
      refine A.sub_mem (hA _ _) (A.sum_mem fun l _ => ?_)
      split_ifs with h
      · exact A.mul_mem (hl l h k).1 (hl l h i).2
      · exact A.zero_mem

theorem surj (R : Type) [CommRing R] (n : ℕ) (A : Subring (MvPolynomial (Idx n) R))
    (hC : ∀ r : R, (C r : MvPolynomial (Idx n) R) ∈ A)
    (hA : ∀ i j, (uMat R n * vMat R n) i j ∈ A) : ∀ p, p ∈ A := by
  intro p
  induction p using MvPolynomial.induction_on with
  | C a => exact hC a
  | add p q hp hq => exact A.add_mem hp hq
  | mul_X p x hp =>
    refine A.mul_mem hp ?_
    rcases x with ⟨⟨i, j⟩, h⟩ | ⟨⟨i, j⟩, h⟩
    · have := (key R n A hA (n - j.val) j le_rfl i).1
      have e : uMat R n i j = X (Sum.inl ⟨(i, j), h⟩) := by
        have h' : i < j := h
        simp [uMat, h']
      rwa [e] at this
    · have := (key R n A hA (n - i.val) i le_rfl j).2
      have e : vMat R n i j = X (Sum.inr ⟨(i, j), h⟩) := by
        have h' : j < i := h
        simp [vMat, h']
      rwa [e] at this

end OMA.Aux420653

open MvPolynomial OMA.S_mo_420653 OMA.Aux420653 in
theorem OMA.solution : type_of% @OMA.S_mo_420653.main := by
  intro R _ n S _ _ _
  constructor
  · let ψ : MvPolynomial (Fin n × Fin n) R →+* MvPolynomial (Idx n) R :=
      eval₂Hom C (fun p => (uMat R n * vMat R n) p.1 p.2)
    have hdet : ψ (Matrix.det (Matrix.of fun i j : Fin n =>
        (X (i, j) : MvPolynomial (Fin n × Fin n) R))) = 1 := by
      rw [RingHom.map_det]
      have : ψ.mapMatrix (Matrix.of fun i j : Fin n =>
          (X (i, j) : MvPolynomial (Fin n × Fin n) R)) = uMat R n * vMat R n := by
        ext i j
        simp [ψ]
      rw [this, Matrix.det_mul, det_u, det_v, mul_one]
    have hu : IsUnit (ψ (Matrix.det (Matrix.of fun i j : Fin n =>
        (X (i, j) : MvPolynomial (Fin n × Fin n) R)))) := by
      rw [hdet]; exact isUnit_one
    refine ⟨IsLocalization.Away.lift _ hu, ?_, ?_⟩
    · intro r
      rw [IsLocalization.Away.lift_eq]
      simp [ψ]
    · intro i j
      rw [IsLocalization.Away.lift_eq]
      simp [ψ]
  · intro φ h1 h2
    have hs : Function.Surjective φ := by
      intro p
      have := surj R n φ.range (fun r => ⟨_, h1 r⟩) (fun i j => ⟨_, h2 i j⟩) p
      exact this
    exact ⟨hs, AlgebraicGeometry.IsClosedImmersion.spec_of_surjective _ hs⟩
