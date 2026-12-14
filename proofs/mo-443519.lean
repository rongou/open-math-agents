import OMAStatements.S_mo_443519
import Mathlib

-- Problem: mo-443519
-- Upstream: https://mathoverflow.net/questions/443519
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_443519

open OMA.S_mo_443519

abbrev ringOf (F : FieldCharNe2) : CommRing F.K :=
  letI : Add F.K := ⟨F.add⟩
  letI : Mul F.K := ⟨F.mul⟩
  letI : Neg F.K := ⟨F.neg⟩
  letI : Zero F.K := ⟨F.zero⟩
  letI : One F.K := ⟨F.one⟩
  CommRing.ofMinimalAxioms F.add_assoc F.zero_add
    (fun a => (F.add_comm (F.neg a) a).trans (F.add_neg a))
    F.mul_assoc F.mul_comm F.one_mul F.left_distrib

theorem diff_cancel (D : TangentDiffData) (u v : D.TX) :
    D.addX (D.addX u (D.negX v)) v = u := by
  rw [D.addX_assoc, D.addX_comm (D.negX v) v, D.addX_neg,
    D.addX_comm u D.zX, D.zero_addX]

theorem orbit_sound (D : TangentDiffData) (u v : D.TX) (h : OrbitRel D u v) :
    D.dPhi u = D.dPhi v := by
  have hz : D.dPhi (D.addX u (D.negX v)) = D.zW := D.dPhi_orbit_zero _ h
  calc
    D.dPhi u = D.dPhi (D.addX (D.addX u (D.negX v)) v) := by rw [diff_cancel]
    _ = D.addW (D.dPhi (D.addX u (D.negX v))) (D.dPhi v) := D.dPhi_add _ _
    _ = D.dPhi v := by rw [hz, D.zero_addW]

theorem double_injective (F : FieldCharNe2) :
    Function.Injective (fun a : F.K => F.mul (F.add F.one F.one) a) := by
  let : CommRing F.K := ringOf F
  intro a b h
  change (1 + 1 : F.K) * a = (1 + 1 : F.K) * b at h
  have hh : F.half * (1 + 1 : F.K) = 1 :=
    (mul_comm _ _).trans F.two_mul_half
  calc
    a = F.half * ((1 + 1 : F.K) * a) := by rw [← mul_assoc, hh, one_mul]
    _ = F.half * ((1 + 1 : F.K) * b) := by rw [h]
    _ = b := by rw [← mul_assoc, hh, one_mul]

end OMA.Aux_mo_443519

open OMA.S_mo_443519 OMA.Aux_mo_443519

theorem OMA.solution : type_of% @OMA.S_mo_443519.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro D
    refine ⟨Quot.lift D.dPhi (orbit_sound D), ?_, ?_, ?_, ?_⟩
    · intro u
      rfl
    · intro bar' h
      funext x
      induction x using Quot.ind with
      | mk u => exact h u
    · intro hk x y
      induction x using Quot.ind with
      | mk u =>
        induction y using Quot.ind with
        | mk v =>
          intro h
          change D.dPhi u = D.dPhi v at h
          apply Quot.sound
          apply hk
          rw [D.dPhi_add, D.dPhi_neg, h, D.addW_neg]
    · intro hs w
      obtain ⟨u, hu⟩ := hs w
      exact ⟨Quot.mk (OrbitRel D) u, hu⟩
  · intro dimX dimO dimKer rankD dimW dimTW hO hX hW hTW
    omega
  · intro F
    let : CommRing F.K := ringOf F
    have hHalf : (1 + 1 : F.K) * F.half = 1 := F.two_mul_half
    have hf (p : F.K × F.K) :
        dPhiA2 F (F.one, F.zero) p = ((1 + 1 : F.K) * p.1, p.2, 0) := by
      change (((1 + 1 : F.K) * 1) * p.1, 0 * p.1 + 1 * p.2,
        ((1 + 1 : F.K) * 0) * p.2) = _
      simp
    have hg (dq : F.K × F.K × F.K) :
        dConeEq F (phiA2 F (F.one, F.zero)) dq = dq.2.2 := by
      change (0 * 0 : F.K) * dq.1 + (1 * 1 : F.K) * dq.2.2 +
        -(((1 + 1 : F.K) * (1 * 0)) * dq.2.1) = _
      simp
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨u, v⟩
      change ((-u) * (-u), (-u) * (-v), (-v) * (-v)) = (u * u, u * v, v * v)
      simp
    · rintro ⟨u, v⟩
      change u * u * (v * v) + -(u * v * (u * v)) = 0
      ring
    · intro dp
      change (((1 + 1 : F.K) * 0) * dp.1, 0 * dp.1 + 0 * dp.2,
        ((1 + 1 : F.K) * 0) * dp.2) = (0, 0, 0)
      simp
    · intro dq
      change 0 * dq.1 + 0 * dq.2.2 + -(((1 + 1 : F.K) * 0) * dq.2.1) = 0
      simp
    · intro dp
      rw [hg, hf]
      rfl
    · intro dp₁ dp₂ h
      rw [hf, hf] at h
      have h₁ := congrArg Prod.fst h
      have h₂ := congrArg (fun x : F.K × F.K × F.K => x.2.1) h
      exact Prod.ext (double_injective F h₁) h₂
    · intro dq h
      rw [hg] at h
      refine ⟨(F.half * dq.1, dq.2.1), ?_⟩
      rw [hf]
      change ((1 + 1 : F.K) * (F.half * dq.1), dq.2.1, 0) = dq
      rw [← mul_assoc, hHalf, one_mul]
      exact Prod.ext rfl (Prod.ext rfl h.symm)
  · intro F
    let : CommRing F.K := ringOf F
    have hHalf : (1 + 1 : F.K) * F.half = 1 := F.two_mul_half
    have hz (a : F.K) : dPhiA1 F F.zero a = F.zero := by
      change ((1 + 1 : F.K) * 0) * a = 0
      simp
    have ho (a : F.K) : dPhiA1 F F.one a = (1 + 1 : F.K) * a := by
      change ((1 + 1 : F.K) * 1) * a = _
      simp
    refine ⟨?_, hz, ?_, ?_, ?_⟩
    · intro u
      change (-u) * (-u) = u * u
      simp
    · intro h
      obtain ⟨a, ha⟩ := h F.one
      rw [hz] at ha
      exact F.one_ne_zero ha.symm
    · intro a b h
      rw [ho, ho] at h
      exact double_injective F h
    · intro w
      refine ⟨F.half * w, ?_⟩
      rw [ho, ← mul_assoc, hHalf, one_mul]
