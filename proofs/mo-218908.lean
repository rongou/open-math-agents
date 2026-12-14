import OMAStatements.S_mo_218908
import Mathlib

-- Problem: mo-218908
-- Upstream: https://mathoverflow.net/questions/218908
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_218908
open OMA.S_mo_218908

def nsm {R : Type} (Rg : RingData R) (n : ℕ) (x : R) : R :=
  Nat.rec Rg.zero (fun _ acc => Rg.add acc x) n

def zsm {R : Type} (Rg : RingData R) (z : ℤ) (x : R) : R :=
  match z with
  | Int.ofNat n => nsm Rg n x
  | Int.negSucc n => Rg.neg (nsm Rg (n + 1) x)

abbrev toCommRing {R : Type} (Rg : RingData R) (h : IsCommRing Rg) : CommRing R where
  add := Rg.add
  zero := Rg.zero
  neg := Rg.neg
  mul := Rg.mul
  one := Rg.one
  add_assoc := h.1
  zero_add := h.2.1
  add_zero := h.2.2.1
  add_comm := h.2.2.2.1
  neg_add_cancel := fun x => by
    show Rg.add (Rg.neg x) x = Rg.zero
    rw [h.2.2.2.1]; exact h.2.2.2.2.1 x
  mul_assoc := h.2.2.2.2.2.1
  one_mul := h.2.2.2.2.2.2.1
  mul_one := fun x => by
    show Rg.mul x Rg.one = x
    rw [h.2.2.2.2.2.2.2.2.1]; exact h.2.2.2.2.2.2.1 x
  mul_zero := h.2.2.2.2.2.2.2.1
  zero_mul := fun x => by
    show Rg.mul Rg.zero x = Rg.zero
    rw [h.2.2.2.2.2.2.2.2.1]; exact h.2.2.2.2.2.2.2.1 x
  mul_comm := h.2.2.2.2.2.2.2.2.1
  right_distrib := h.2.2.2.2.2.2.2.2.2
  left_distrib := fun x y z => by
    show Rg.mul x (Rg.add y z) = Rg.add (Rg.mul x y) (Rg.mul x z)
    rw [h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2, h.2.2.2.2.2.2.2.2.1 y,
      h.2.2.2.2.2.2.2.2.1 z]
  nsmul := nsm Rg
  zsmul := zsm Rg
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl

end OMA.Aux_mo_218908

theorem OMA.solution : type_of% @OMA.S_mo_218908.main := by
  open OMA.S_mo_218908 OMA.Aux_mo_218908 in
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro x y
    simp only [fDual, dualAdd, dualMul, dualNeg, intRing]
    constructor <;> ring
  · intro x y
    constructor
    · rintro ⟨h1, h2⟩
      constructor
      · have : x * x = 0 := by linarith
        exact mul_self_eq_zero.mp this
      · linarith
    · rintro ⟨rfl, rfl⟩
      simp
  · intro t0 x y ht hf ⟨h1, h2⟩
    have hx : x = 0 := mul_self_eq_zero.mp (by linarith)
    have hy : y = 0 := by linarith
    subst hx hy
    simp [fMap, intRing] at hf
    exact ht hf.symm
  · intro R Rg hR h3
    let _ := toCommRing Rg hR
    have hadd : ∀ a b : R, Rg.add a b = a + b := fun _ _ => rfl
    have hmul : ∀ a b : R, Rg.mul a b = a * b := fun _ _ => rfl
    have hneg : ∀ a : R, Rg.neg a = -a := fun _ => rfl
    have hzero : Rg.zero = (0 : R) := rfl
    have hone : Rg.one = (1 : R) := rfl
    have h3' : ∀ z : R, z + z + z = 0 := h3
    simp only [fDual, dualAdd, dualMul, dualNeg, fMap, hadd, hmul, hneg, hzero, hone]
    refine ⟨fun x y => ⟨?_, ?_⟩, ?_, fun a => ⟨?_, ?_, ?_⟩⟩
    · linear_combination -(h3' (x * x))
    · ring
    · intro h1 h2
      apply h1
      linear_combination -h2
    · ring
    · linear_combination -(h3' (a * a))
    · ring
  · intro h
    refine ⟨?_, ?_⟩ <;>
    · simp only [cubeCoeff2F3]
      generalize h 0 = a
      generalize h 1 = b
      generalize h 2 = c
      revert a b c
      decide
  · intro R Rg hR h2
    let _ := toCommRing Rg hR
    have hadd : ∀ a b : R, Rg.add a b = a + b := fun _ _ => rfl
    have hmul : ∀ a b : R, Rg.mul a b = a * b := fun _ _ => rfl
    have hneg : ∀ a : R, Rg.neg a = -a := fun _ => rfl
    have hzero : Rg.zero = (0 : R) := rfl
    have hone : Rg.one = (1 : R) := rfl
    have h2' : ∀ z : R, z + z = 0 := h2
    simp only [fDual, dualAdd, dualMul, dualNeg, fMap, hadd, hmul, hneg, hzero, hone]
    refine ⟨fun x y => ⟨?_, ?_⟩, fun b => ⟨?_, ?_, ?_⟩⟩
    · linear_combination -(h2' (x * x))
    · linear_combination h2' y
    · ring
    · ring
    · linear_combination h2' b
  · intro h
    refine ⟨?_, ?_⟩ <;>
    · simp only [sqCoeff3F2]
      generalize h 0 = a
      generalize h 1 = b
      generalize h 2 = c
      generalize h 3 = d
      revert a b c d
      decide
