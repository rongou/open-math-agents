import OMAStatements.S_mo_245448
import Mathlib

namespace OMA.Sol245448

open OMA.S_mo_245448

theorem neg_zero' (G : AbGroup) : G.neg G.zero = G.zero := by
  have h := G.add_left_neg G.zero
  rw [G.add_comm, G.zero_add] at h
  exact h

theorem eq_of_add_neg (G : AbGroup) (a b : G.ty) (h : G.add a (G.neg b) = G.zero) : a = b := by
  calc a = G.add G.zero a := (G.zero_add a).symm
    _ = G.add a G.zero := G.add_comm _ _
    _ = G.add a (G.add (G.neg b) b) := by rw [G.add_left_neg]
    _ = G.add (G.add a (G.neg b)) b := (G.add_assoc _ _ _).symm
    _ = G.add G.zero b := by rw [h]
    _ = b := G.zero_add b

theorem add_neg_self (G : AbGroup) (a : G.ty) : G.add a (G.neg a) = G.zero := by
  rw [G.add_comm, G.add_left_neg]

theorem part1 (A B : GradedMinimalAInf) (φ : GradedAInfIso A B) (x y z : A.G.ty)
    (h1 : A.m2 x y = A.G.zero) (h2 : A.m2 y z = A.G.zero)
    (h3 : B.m2 (φ.f1.val x) (φ.f2 y z) = B.G.zero)
    (h4 : B.m2 (φ.f2 x y) (φ.f1.val z) = B.G.zero) :
    φ.f1.val (A.m3 x y z) = B.m3 (φ.f1.val x) (φ.f1.val y) (φ.f1.val z) := by
  apply eq_of_add_neg
  rw [φ.stasheff x y z, h1, h2, h3, h4, φ.f2_zero_left, φ.f2_zero_right, neg_zero', B.G.zero_add, B.G.zero_add]

def idIso (A : GradedMinimalAInf) : GradedAInfIso A A where
  f1 := ⟨fun x => x, rfl, fun _ _ => rfl⟩
  f1_iso := ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩
  f1_deg := fun _ _ h => h
  f1_one := rfl
  f1_m2 := fun _ _ => rfl
  f2 := fun _ _ => A.G.zero
  f2_zero_left := fun _ => rfl
  f2_zero_right := fun _ => rfl
  f2_deg := fun _ _ _ _ _ _ => A.zero_deg _
  stasheff := by
    intro x y z
    change A.G.add (A.m3 x y z) (A.G.neg (A.m3 x y z)) =
      A.G.add (A.G.add A.G.zero (A.G.neg A.G.zero))
        (A.G.add (A.m2 x A.G.zero) (A.G.neg (A.m2 A.G.zero z)))
    rw [add_neg_self, A.m2_zero_left, A.m2_zero_right, neg_zero', A.G.zero_add, A.G.zero_add]

abbrev BG : AbGroup where
  ty := Bool
  zero := false
  add := xor
  neg := fun b => b
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_left_neg := by decide

abbrev DM : DerivedModel where
  Obj := Bool
  zeroObj := false
  hom := fun _ _ _ => BG
  isCompact := fun _ => True

theorem part3 : ∃ D : DerivedModel, ∃ H : Int → AbGroup, ∃ T : D.Obj,
    T ≠ D.zeroObj ∧ IsKellerMoritaWitness D H T := by
  refine ⟨DM, fun _ => BG, true, by decide, ?_, trivial, ?_⟩
  · intro i
    exact ⟨⟨fun x => x, rfl, fun _ _ => rfl⟩, fun _ _ h => h, fun y => ⟨y, rfl⟩⟩
  · intro N h
    have h1 : true = false := h 0 true
    exact absurd h1 (by decide)

abbrev ZG : AbGroup where
  ty := ℤ
  zero := 0
  add := fun a b => a + b
  neg := fun a => -a
  add_assoc := fun x y z => Int.add_assoc x y z
  add_comm := fun x y => Int.add_comm x y
  zero_add := fun x => Int.zero_add x
  add_left_neg := fun x => Int.add_left_neg x

abbrev ZA (c : ℤ) : GradedMinimalAInf where
  G := ZG
  isDeg := fun _ _ => True
  zero_deg := fun _ => trivial
  one := (1 : ℤ)
  one_deg := trivial
  m2 := fun (a b : ℤ) => a * b
  m2_zero_left := fun y => Int.zero_mul y
  m2_zero_right := fun x => Int.mul_zero x
  m2_one_left := fun x => Int.one_mul x
  m2_one_right := fun x => Int.mul_one x
  m2_assoc := fun x y z => Int.mul_assoc x y z
  m2_deg := fun _ _ _ _ _ _ => trivial
  m3 := fun _ _ _ => c
  m3_deg := fun _ _ _ _ _ _ _ _ _ => trivial

theorem nsmul_ZG (n : ℕ) (x : ℤ) : nsmulAb ZG n x = (n : ℤ) * x := by
  induction n with
  | zero => simp [nsmulAb]
  | succ k ih =>
    change x + nsmulAb ZG k x = ((k + 1 : ℕ) : ℤ) * x
    rw [ih]
    push_cast
    ring

theorem charZero (c : ℤ) : HasCharZero (ZA c) := by
  intro n hn
  change nsmulAb ZG n (1 : ℤ) ≠ (0 : ℤ)
  rw [nsmul_ZG]
  simpa using hn

theorem part4 : ∃ A B : GradedMinimalAInf,
    HasCharZero A ∧ HasCharZero B ∧ Nonempty (GradedAlgIso A B) ∧
    (∃ x y z : B.G.ty, B.m3 x y z ≠ B.G.zero) ∧ (GradedAInfIso A B → False) := by
  refine ⟨ZA 0, ZA 1, charZero 0, charZero 1, ⟨?_⟩, ⟨(0 : ℤ), (0 : ℤ), (0 : ℤ), ?_⟩, ?_⟩
  · exact
      { f1 := ⟨fun x => x, rfl, fun _ _ => rfl⟩
        f1_iso := ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩
        f1_deg := fun _ _ h => h
        f1_one := rfl
        f1_m2 := fun _ _ => rfl }
  · change (1 : ℤ) ≠ 0
    decide
  · intro φ
    have h := φ.stasheff (0 : ℤ) (0 : ℤ) (0 : ℤ)
    have hf0 : φ.f1.val (0 : ℤ) = (0 : ℤ) := φ.f1.property.1
    have hz : φ.f2 (0 : ℤ) (0 : ℤ) = (0 : ℤ) := φ.f2_zero_left 0
    change φ.f1.val (0 : ℤ) + -(1 : ℤ) =
      (φ.f2 ((0 : ℤ) * 0) 0 + -(φ.f2 0 ((0 : ℤ) * 0))) +
        (φ.f1.val (0 : ℤ) * φ.f2 0 0 + -(φ.f2 0 0 * φ.f1.val (0 : ℤ))) at h
    rw [Int.mul_zero, hf0, hz] at h
    have h' : (0 : ℤ) + -(1 : ℤ) = ((0 : ℤ) + -(0 : ℤ)) + ((0 : ℤ) * 0 + -((0 : ℤ) * 0)) := h
    omega

end OMA.Sol245448

theorem OMA.solution : type_of% @OMA.S_mo_245448.main :=
  ⟨OMA.Sol245448.part1, fun A => ⟨OMA.Sol245448.idIso A⟩, OMA.Sol245448.part3,
    OMA.Sol245448.part4⟩
