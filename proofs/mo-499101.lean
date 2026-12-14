-- Upstream: statements/mo-499101.lean (declaration OMA.S_mo_499101.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_499101
import Mathlib

open OMA.S_mo_499101

namespace SB499101

variable {R : Type*} [CommRing R]

lemma pf (x : Fin 4 → R) : pentaForm x 0 = x 0 ∧ pentaForm x 1 = x 1 ∧ pentaForm x 2 = x 2 ∧
    pentaForm x 3 = x 3 ∧ pentaForm x 4 = -(x 0 + x 1 + x 2 + x 3) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

lemma det4_eq (M : Fin 4 → Fin 4 → R) : det4 M =
    M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) - M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1)
      + M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1))
    - M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) - M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0)
      + M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0))
    + M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) - M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0)
      + M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0))
    - M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) - M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)
      + M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
  simp [det4, cofactor4, minorIdx, det3]
  ring

lemma adj_mul (M : Fin 4 → Fin 4 → R) (i j : Fin 4) :
    mul4 M (adj4 M) i j = if i = j then det4 M else 0 := by
  rw [det4_eq]
  fin_cases i <;> fin_cases j <;> simp [mul4, adj4, cofactor4, minorIdx, det3] <;> ring

lemma det_mul (A B : Fin 4 → Fin 4 → R) : det4 (mul4 A B) = det4 A * det4 B := by
  simp only [det4_eq, mul4]
  ring

lemma det_tr (A : Fin 4 → Fin 4 → R) : det4 (transpose4 A) = det4 A := by
  simp only [det4_eq, transpose4]
  ring

lemma k2 (w : Fin 5 → R) (p q : Fin 5) (hpq : p < q) (hp : w p = 0) (hq : w q = 0) :
    w 1 * w 2 * w 3 * w 4 + w 0 * w 2 * w 3 * w 4 + w 0 * w 1 * w 3 * w 4 +
      w 0 * w 1 * w 2 * w 4 + w 0 * w 1 * w 2 * w 3 = 0 := by
  fin_cases p <;> fin_cases q <;> simp_all

lemma k3 (w : Fin 5 → R) (p q r : Fin 5) (hpq : p < q) (hqr : q < r) (hp : w p = 0)
    (hq : w q = 0) (hr : w r = 0) :
    w 1 * w 2 * w 3 + w 0 * w 2 * w 3 + w 0 * w 1 * w 3 + w 0 * w 1 * w 2 = 0 ∧
    w 2 * w 3 * w 4 + w 1 * w 3 * w 4 + w 1 * w 2 * w 4 + w 1 * w 2 * w 3 = 0 ∧
    w 2 * w 3 * w 4 + w 0 * w 3 * w 4 + w 0 * w 2 * w 4 + w 0 * w 2 * w 3 = 0 ∧
    w 1 * w 3 * w 4 + w 0 * w 3 * w 4 + w 0 * w 1 * w 4 + w 0 * w 1 * w 3 = 0 ∧
    w 1 * w 2 * w 4 + w 0 * w 2 * w 4 + w 0 * w 1 * w 4 + w 0 * w 1 * w 2 = 0 := by
  fin_cases p <;> fin_cases q <;> fin_cases r <;> simp_all

lemma qr (u : Fin 5 → R) (t : R) :
    quinticResolvent u t = (t - u 0) * (t - u 1) * (t - u 2) * (t - u 3) * (t - u 4) := by
  simp only [quinticResolvent]; ring

lemma qr_root (u : Fin 5 → R) (k : Fin 5) : quinticResolvent u (u k) = 0 := by
  rw [qr]; fin_cases k <;> simp

lemma qr_swap (u : Fin 5 → R) (a b : Fin 5) (t : R) :
    quinticResolvent (fun k => if k = a then u b else if k = b then u a else u k) t =
      quinticResolvent u t := by
  rw [qr, qr]; fin_cases a <;> fin_cases b <;> simp <;> ring

lemma hdet (lam : Fin 5 → R) (x : Fin 4 → R) :
    det4 (sylvesterHessian lam x) = sylvesterHessianPoly lam x := by
  obtain ⟨p0, p1, p2, p3, p4⟩ := pf x
  rw [det4_eq]
  simp [sylvesterHessian, sylvesterHessianPoly, p0, p1, p2, p3, p4]
  ring

end SB499101

open SB499101 in
theorem OMA.solution : type_of% @OMA.S_mo_499101.main := by
  refine ⟨fun lam x => ?_, fun lam x => ⟨fun p q hpq hp hq => ?_, fun p q r hpq hqr hp hq hr => ?_⟩,
    fun P lam y => ⟨?_, ?_⟩, fun h6 lam mu => ?_, fun lam x t => ?_⟩
  · intro A B
    refine ⟨hdet lam x, adj_mul A, ?_⟩
    obtain ⟨p0, p1, p2, p3, p4⟩ := pf x
    simp [A, B, entrywiseSum4, adj4, cofactor4, minorIdx, det3, det4_eq, sylvesterHessian]
    ring
  · rw [hdet]
    have := k2 (fun k => lam k * pentaForm x k) p q hpq (by simp [hp]) (by simp [hq])
    simp only [sylvesterHessianPoly]
    linear_combination 1296 * this
  · obtain ⟨e1, e2, e3, e4, e5⟩ :=
      k3 (fun k => lam k * pentaForm x k) p q r hpq hqr (by simp [hp]) (by simp [hq]) (by simp [hr])
    refine ⟨?_, fun i => ?_⟩
    · rw [hdet]
      have := k2 (fun k => lam k * pentaForm x k) p q hpq (by simp [hp]) (by simp [hq])
      simp only [sylvesterHessianPoly]
      linear_combination 1296 * this
    · fin_cases i <;> simp only [hessianGrad]
      · linear_combination (1296 * lam 0) * e2 - (1296 * lam 4) * e1
      · linear_combination (1296 * lam 1) * e3 - (1296 * lam 4) * e1
      · linear_combination (1296 * lam 2) * e4 - (1296 * lam 4) * e1
      · linear_combination (1296 * lam 3) * e5 - (1296 * lam 4) * e1
  · obtain ⟨p0, p1, p2, p3, p4⟩ := pf (applyMat4 P y)
    rw [p0, p1, p2, p3, p4]; ring
  · rw [det_mul, det_mul, det_tr]; ring
  · have hc : ∀ (l : type_of% lam) (k : Fin 5), recoverLam (sylvesterCubic l) k = l k := by
      intro l k
      have s0 : sylvesterCubic l (stdBasis 0) = l 0 - l 4 := by
        obtain ⟨p0, p1, p2, p3, p4⟩ := pf (stdBasis 0 : Fin 4 → type_of% (lam 0))
        simp [sylvesterCubic, p0, p1, p2, p3, p4, stdBasis]; ring
      have s1 : sylvesterCubic l (stdBasis 1) = l 1 - l 4 := by
        obtain ⟨p0, p1, p2, p3, p4⟩ := pf (stdBasis 1 : Fin 4 → type_of% (lam 0))
        simp [sylvesterCubic, p0, p1, p2, p3, p4, stdBasis]; ring
      have s2 : sylvesterCubic l (stdBasis 2) = l 2 - l 4 := by
        obtain ⟨p0, p1, p2, p3, p4⟩ := pf (stdBasis 2 : Fin 4 → type_of% (lam 0))
        simp [sylvesterCubic, p0, p1, p2, p3, p4, stdBasis]; ring
      have s3 : sylvesterCubic l (stdBasis 3) = l 3 - l 4 := by
        obtain ⟨p0, p1, p2, p3, p4⟩ := pf (stdBasis 3 : Fin 4 → type_of% (lam 0))
        simp [sylvesterCubic, p0, p1, p2, p3, p4, stdBasis]; ring
      have s01 : sylvesterCubic l (fun j : Fin 4 => if j = 0 ∨ j = 1 then 1 else 0) =
          l 0 + l 1 - 8 * l 4 := by
        obtain ⟨p0, p1, p2, p3, p4⟩ := pf (fun j : Fin 4 => if j = 0 ∨ j = 1 then (1 : type_of% (lam 0)) else 0)
        simp [sylvesterCubic, p0, p1, p2, p3, p4]
        ring
      have l4 : (sylvesterCubic l (stdBasis 0) + sylvesterCubic l (stdBasis 1) -
          sylvesterCubic l (fun j : Fin 4 => if j = 0 ∨ j = 1 then 1 else 0)) / 6 = l 4 := by
        rw [s0, s1, s01]; field_simp; ring
      have r0 : recoverLam (sylvesterCubic l) 0 = l 0 := by
        show sylvesterCubic l (stdBasis 0) + (sylvesterCubic l (stdBasis 0) + sylvesterCubic l (stdBasis 1) - sylvesterCubic l (fun j : Fin 4 => if j = 0 ∨ j = 1 then 1 else 0)) / 6 = l 0
        rw [l4, s0]; ring
      have r1 : recoverLam (sylvesterCubic l) 1 = l 1 := by
        show sylvesterCubic l (stdBasis 1) + (sylvesterCubic l (stdBasis 0) + sylvesterCubic l (stdBasis 1) - sylvesterCubic l (fun j : Fin 4 => if j = 0 ∨ j = 1 then 1 else 0)) / 6 = l 1
        rw [l4, s1]; ring
      have r2 : recoverLam (sylvesterCubic l) 2 = l 2 := by
        show sylvesterCubic l (stdBasis 2) + (sylvesterCubic l (stdBasis 0) + sylvesterCubic l (stdBasis 1) - sylvesterCubic l (fun j : Fin 4 => if j = 0 ∨ j = 1 then 1 else 0)) / 6 = l 2
        rw [l4, s2]; ring
      have r3 : recoverLam (sylvesterCubic l) 3 = l 3 := by
        show sylvesterCubic l (stdBasis 3) + (sylvesterCubic l (stdBasis 0) + sylvesterCubic l (stdBasis 1) - sylvesterCubic l (fun j : Fin 4 => if j = 0 ∨ j = 1 then 1 else 0)) / 6 = l 3
        rw [l4, s3]; ring
      have r4 : recoverLam (sylvesterCubic l) 4 = l 4 := by
        show (sylvesterCubic l (stdBasis 0) + sylvesterCubic l (stdBasis 1) - sylvesterCubic l (fun j : Fin 4 => if j = 0 ∨ j = 1 then 1 else 0)) / 6 = l 4
        rw [l4]
      fin_cases k
      · exact r0
      · exact r1
      · exact r2
      · exact r3
      · exact r4
    refine ⟨hc lam, fun h k => ?_⟩
    have e : sylvesterCubic lam = sylvesterCubic mu := funext h
    rw [← hc lam k, ← hc mu k, e]
  · intro u
    exact ⟨qr u t, fun k => qr_root u k, rfl, fun a b => qr_swap u a b t⟩
