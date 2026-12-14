import OMAReductions.R_Erdos1160_erdos_1160_R1_H2_R1_H1_R1_H3_R1
import Mathlib

-- Step Erdos1160.erdos_1160.R1.H2.R1.H1.R1.H3.R1.H2: hypothesis H2 of reduction Erdos1160.erdos_1160.R1.H2.R1.H1.R1.H3.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open Equiv
open Equiv
open DihedralGroup QuaternionGroup
open DihedralGroup QuaternionGroup
open Equiv QuaternionGroup DihedralGroup

namespace OMA.AuxStep
section Construction
variable {A B : Type} [Group A] [Group B]
def makeAction (f : B → A → A)
    (h1 : ∀ a, f 1 a = a)
    (hm : ∀ b c a, f (b*c) a = f b (f c a))
    (ha : ∀ b x y, f b (x*y) = f b x * f b y) : B →* MulAut A where
  toFun b := {
    toFun := f b
    invFun := f b⁻¹
    left_inv := fun x => by rw [← hm, inv_mul_cancel, h1]
    right_inv := fun x => by rw [← hm, mul_inv_cancel, h1]
    map_mul' := ha b }
  map_one' := MulEquiv.ext h1
  map_mul' b c := MulEquiv.ext (hm b c)
end Construction

instance semiFintype {A B : Type} [Group A] [Group B] [Fintype A] [Fintype B]
    {φ : B →* MulAut A} : Fintype (SemidirectProduct A B φ) :=
  Fintype.ofEquiv (A × B) SemidirectProduct.equivProd.symm

def C (n : ℕ) := Multiplicative (ZMod n)
instance (n : ℕ) : CommGroup (C n) := inferInstanceAs (CommGroup (Multiplicative (ZMod n)))
instance (n : ℕ) [NeZero n] : Fintype (C n) := inferInstanceAs (Fintype (ZMod n))
instance (n : ℕ) : DecidableEq (C n) := inferInstanceAs (DecidableEq (ZMod n))
def cval {n : ℕ} (x : C n) : ℕ := (Multiplicative.toAdd x).val
def ccast {n : ℕ} (k : ℕ) : C n := Multiplicative.ofAdd (k : ZMod n)

noncomputable def tCount (k : ℕ) (G : Type) [Group G] := Nat.card { x : G // x ^ k = 1 }

section Center
variable {A B : Type} [CommGroup A] [CommGroup B] (φ : B →* MulAut A)

noncomputable def zCount (G : Type) [Group G] :=
  Nat.card {x : G // ∀ y : G, x*y = y*x}
noncomputable def zTwoCount (G : Type) [Group G] :=
  Nat.card {x : G // x^2 = 1 ∧ ∀ y : G, x*y = y*x}

lemma center_iff (x : SemidirectProduct A B φ) :
    (∀ y : SemidirectProduct A B φ, x*y = y*x) ↔
      (∀ b : B, φ b x.left = x.left) ∧ (∀ a : A, φ x.right a = a) := by
  constructor
  · intro h
    constructor
    · intro b
      have hb := congrArg SemidirectProduct.left (h ⟨1,b⟩)
      simpa only [SemidirectProduct.mul_left, map_one, mul_one, one_mul] using hb.symm
    · intro a
      have ha := congrArg SemidirectProduct.left (h ⟨a,1⟩)
      change x.left * φ x.right a = a * φ 1 x.left at ha
      rw [map_one, MulAut.one_apply, mul_comm a] at ha
      exact mul_left_cancel ha
  · rintro ⟨h₁,h₂⟩ y
    ext
    · simp only [SemidirectProduct.mul_left, h₁, h₂, mul_comm]
    · exact mul_comm _ _

lemma zCount_formula :
    zCount (SemidirectProduct A B φ) =
      Nat.card {x : A // ∀ b : B, φ b x = x} *
      Nat.card {y : B // ∀ a : A, φ y a = a} := by
  rw [← Nat.card_prod]
  apply Nat.card_congr
  exact {
    toFun := fun x => (⟨x.1.left, ((center_iff φ x.1).mp x.2).1⟩,
      ⟨x.1.right, ((center_iff φ x.1).mp x.2).2⟩)
    invFun := fun p => ⟨⟨p.1.1, p.2.1⟩, (center_iff φ _).mpr ⟨p.1.2,p.2.2⟩⟩
    left_inv := fun x => by cases x; rfl
    right_inv := fun p => by rcases p with ⟨⟨_,_⟩,⟨_,_⟩⟩; rfl }

lemma square_of_fixed (x : SemidirectProduct A B φ)
    (h : ∀ b : B, φ b x.left = x.left) :
    x ^ 2 = 1 ↔ x.left ^ 2 = 1 ∧ x.right ^ 2 = 1 := by
  rw [pow_two, pow_two, pow_two]
  constructor
  · intro hx
    exact ⟨by simpa [h] using congrArg SemidirectProduct.left hx,
      congrArg SemidirectProduct.right hx⟩
  · rintro ⟨hl, hr⟩
    ext
    · simp [h, hl]
    · exact hr

lemma zTwoCount_formula :
    zTwoCount (SemidirectProduct A B φ) =
      Nat.card {x : A // x^2 = 1 ∧ ∀ b : B, φ b x = x} *
      Nat.card {y : B // y^2 = 1 ∧ ∀ a : A, φ y a = a} := by
  rw [← Nat.card_prod]
  apply Nat.card_congr
  exact {
    toFun := fun x => by
      have hc := (center_iff φ x.1).mp x.2.2
      have hs := (square_of_fixed φ x.1 hc.1).mp x.2.1
      exact (⟨x.1.left, hs.1, hc.1⟩, ⟨x.1.right, hs.2, hc.2⟩)
    invFun := fun p => by
      let x : SemidirectProduct A B φ := ⟨p.1.1, p.2.1⟩
      exact ⟨x, (square_of_fixed φ x p.1.2.2).mpr ⟨p.1.2.1,p.2.2.1⟩,
        (center_iff φ x).mpr ⟨p.1.2.2,p.2.2.2⟩⟩
    left_inv := fun x => by cases x; rfl
    right_inv := fun p => by rcases p with ⟨⟨_,_⟩,⟨_,_⟩⟩; rfl }

end Center


noncomputable def signature (G : Type) [Group G] : ℕ × ℕ × ℕ × ℕ :=
  (tCount 2 G, tCount 4 G, zCount G, zTwoCount G)

lemma tCount_eq {G H : Type} [Group G] [Group H] (e : G ≃* H) (k : ℕ) :
    tCount k G = tCount k H := by
  apply Nat.card_congr
  refine Equiv.subtypeEquiv e.toEquiv (fun x => ?_)
  change x ^ k = 1 ↔ e x ^ k = 1
  rw [← map_pow, ← map_one e]
  exact e.injective.eq_iff.symm

lemma centEquiv {G H : Type} [Group G] [Group H] (e : G ≃* H) (x : G) :
    (∀ y : G, x*y = y*x) ↔ (∀ y : H, e x*y = y*e x) := by
  constructor
  · intro h y
    obtain ⟨z,rfl⟩ := e.surjective y
    rw [← map_mul, ← map_mul, h]
  · intro h y
    apply e.injective
    simp only [map_mul]
    exact h (e y)

lemma zCount_eq {G H : Type} [Group G] [Group H] (e : G ≃* H) :
    zCount G = zCount H :=
  Nat.card_congr (Equiv.subtypeEquiv e.toEquiv (centEquiv e))

lemma zTwoCount_eq {G H : Type} [Group G] [Group H] (e : G ≃* H) :
    zTwoCount G = zTwoCount H := by
  apply Nat.card_congr
  refine Equiv.subtypeEquiv e.toEquiv (fun x => ?_)
  change (x ^ 2 = 1 ∧ _) ↔ (e x ^ 2 = 1 ∧ _)
  rw [centEquiv e, ← map_pow, ← map_one e]
  exact and_congr_left (fun _ => e.injective.eq_iff.symm)

lemma signature_eq {G H : Type} [Group G] [Group H] (e : G ≃* H) :
    signature G = signature H := by
  simp only [signature, tCount_eq e, zCount_eq e, zTwoCount_eq e]

lemma cardSemi {A B : Type} [Group A] [Group B] (φ : B →* MulAut A) :
    Nat.card (SemidirectProduct A B φ) = Nat.card A * Nat.card B := by
  rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod]

lemma cardC (n : ℕ) : Nat.card (C n) = n := Nat.card_zmod n

def act0 : (C 8) →* MulAut (C 8) := 1

abbrev G0 := SemidirectProduct (C 8) (C 8) act0

lemma card0 : Nat.card G0 = 64 := by
  rw [cardSemi]
  simp only [cardC]

lemma t2_0 : tCount 2 G0 = 4 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma t4_0 : tCount 4 G0 = 16 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z_0 : zCount G0 = 64 := by
  rw [zCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z2_0 : zTwoCount G0 = 4 := by
  rw [zTwoCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma sig0 : signature G0 = (4, 16, 64, 4) := by
  simp only [signature, t2_0, t4_0, z_0, z2_0]

def f1 (b : C 8) (a : C 8) : C 8 :=
  let aidx := cval a
  let bidx := cval b
  let v := (4211642325673924126479183540831878392364960393086201677448 >>> (3 * (bidx * 8 + aidx))) % 8
  ccast (v)

def act1 : (C 8) →* MulAut (C 8) :=
  makeAction f1 (by decide) (by decide) (by decide)

abbrev G1 := SemidirectProduct (C 8) (C 8) act1

lemma card1 : Nat.card G1 = 64 := by
  rw [cardSemi]
  simp only [cardC]

lemma t2_1 : tCount 2 G1 = 4 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma t4_1 : tCount 4 G1 = 16 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z_1 : zCount G1 = 8 := by
  rw [zCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z2_1 : zTwoCount G1 = 4 := by
  rw [zTwoCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma sig1 : signature G1 = (4, 16, 8, 4) := by
  simp only [signature, t2_1, t4_1, z_1, z2_1]

def f2 (b : C 8) (a : C 8) : C 8 :=
  let aidx := cval a
  let bidx := cval b
  let v := (2962185541322406185065037856825999154476753461081448040072 >>> (3 * (bidx * 8 + aidx))) % 8
  ccast (v)

def act2 : (C 8) →* MulAut (C 8) :=
  makeAction f2 (by decide) (by decide) (by decide)

abbrev G2 := SemidirectProduct (C 8) (C 8) act2

lemma card2 : Nat.card G2 = 64 := by
  rw [cardSemi]
  simp only [cardC]

lemma t2_2 : tCount 2 G2 = 4 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma t4_2 : tCount 4 G2 = 16 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z_2 : zCount G2 = 16 := by
  rw [zCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z2_2 : zTwoCount G2 = 4 := by
  rw [zTwoCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma sig2 : signature G2 = (4, 16, 16, 4) := by
  simp only [signature, t2_2, t4_2, z_2, z2_2]

def f3 (b : C 4) (a : C 16) : C 16 :=
  let aidx := cval a
  let bidx := cval b
  let v := (41140359064146335351710932516395781809599850661439607367059407328002027303440 >>> (4 * (bidx * 16 + aidx))) % 16
  ccast (v)

def act3 : (C 4) →* MulAut (C 16) :=
  makeAction f3 (by decide) (by decide) (by decide)

abbrev G3 := SemidirectProduct (C 16) (C 4) act3

lemma card3 : Nat.card G3 = 64 := by
  rw [cardSemi]
  simp only [cardC]

lemma t2_3 : tCount 2 G3 = 4 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma t4_3 : tCount 4 G3 = 24 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z_3 : zCount G3 = 2 := by
  rw [zCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z2_3 : zTwoCount G3 = 2 := by
  rw [zTwoCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma sig3 : signature G3 = (4, 24, 2, 2) := by
  simp only [signature, t2_3, t4_3, z_3, z2_3]

def f4 (b : C 4) (a : C 16) : C 16 :=
  let aidx := cval a
  let bidx := cval b
  let v := (24702194580710803248256736858667530879593416410128841824808437430355183809040 >>> (4 * (bidx * 16 + aidx))) % 16
  ccast (v)

def act4 : (C 4) →* MulAut (C 16) :=
  makeAction f4 (by decide) (by decide) (by decide)

abbrev G4 := SemidirectProduct (C 16) (C 4) act4

lemma card4 : Nat.card G4 = 64 := by
  rw [cardSemi]
  simp only [cardC]

lemma t2_4 : tCount 2 G4 = 4 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma t4_4 : tCount 4 G4 = 16 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z_4 : zCount G4 = 4 := by
  rw [zCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z2_4 : zTwoCount G4 = 2 := by
  rw [zTwoCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma sig4 : signature G4 = (4, 16, 4, 2) := by
  simp only [signature, t2_4, t4_4, z_4, z2_4]

def f5 (b : C 4) (a : C 16) : C 16 :=
  let aidx := cval a
  let bidx := cval b
  let v := (66357192027364942429042564211699285245840160496243399305579957037170819346960 >>> (4 * (bidx * 16 + aidx))) % 16
  ccast (v)

def act5 : (C 4) →* MulAut (C 16) :=
  makeAction f5 (by decide) (by decide) (by decide)

abbrev G5 := SemidirectProduct (C 16) (C 4) act5

lemma card5 : Nat.card G5 = 64 := by
  rw [cardSemi]
  simp only [cardC]

lemma t2_5 : tCount 2 G5 = 4 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma t4_5 : tCount 4 G5 = 40 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z_5 : zCount G5 = 4 := by
  rw [zCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z2_5 : zTwoCount G5 = 4 := by
  rw [zTwoCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma sig5 : signature G5 = (4, 40, 4, 4) := by
  simp only [signature, t2_5, t4_5, z_5, z2_5]

def act6 : (C 32) →* MulAut (C 2) := 1

abbrev G6 := SemidirectProduct (C 2) (C 32) act6

lemma card6 : Nat.card G6 = 64 := by
  rw [cardSemi]
  simp only [cardC]

lemma t2_6 : tCount 2 G6 = 4 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma t4_6 : tCount 4 G6 = 8 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z_6 : zCount G6 = 64 := by
  rw [zCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z2_6 : zTwoCount G6 = 4 := by
  rw [zTwoCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma sig6 : signature G6 = (4, 8, 64, 4) := by
  simp only [signature, t2_6, t4_6, z_6, z2_6]

def f7 (b : C 8) (a : C 4 × C 2) : C 4 × C 2 :=
  let aidx := cval a.1 * 2 + cval a.2
  let bidx := cval b
  let v := (2962185541322406185065037856825999154476753461081448040072 >>> (3 * (bidx * 8 + aidx))) % 8
  (ccast (v / 2), ccast (v % 2))

def act7 : (C 8) →* MulAut (C 4 × C 2) :=
  makeAction f7 (by decide) (by decide) (by decide)

abbrev G7 := SemidirectProduct (C 4 × C 2) (C 8) act7

lemma card7 : Nat.card G7 = 64 := by
  rw [cardSemi]
  simp only [Nat.card_prod, cardC]

lemma t2_7 : tCount 2 G7 = 8 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma t4_7 : tCount 4 G7 = 32 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z_7 : zCount G7 = 16 := by
  rw [zCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z2_7 : zTwoCount G7 = 4 := by
  rw [zTwoCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma sig7 : signature G7 = (8, 32, 16, 4) := by
  simp only [signature, t2_7, t4_7, z_7, z2_7]

def f8 (b : C 8) (a : C 4 × C 2) : C 4 × C 2 :=
  let aidx := cval a.1 * 2 + cval a.2
  let bidx := cval b
  let v := (5021021254342392479277135643300461999219271402580050888328 >>> (3 * (bidx * 8 + aidx))) % 8
  (ccast (v / 2), ccast (v % 2))

def act8 : (C 8) →* MulAut (C 4 × C 2) :=
  makeAction f8 (by decide) (by decide) (by decide)

abbrev G8 := SemidirectProduct (C 4 × C 2) (C 8) act8

lemma card8 : Nat.card G8 = 64 := by
  rw [cardSemi]
  simp only [Nat.card_prod, cardC]

lemma t2_8 : tCount 2 G8 = 8 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma t4_8 : tCount 4 G8 = 32 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z_8 : zCount G8 = 4 := by
  rw [zCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z2_8 : zTwoCount G8 = 4 := by
  rw [zTwoCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma sig8 : signature G8 = (8, 32, 4, 4) := by
  simp only [signature, t2_8, t4_8, z_8, z2_8]

def f9 (b : C 4 × C 2) (a : C 8) : C 8 :=
  let aidx := cval a
  let bidx := cval b.1 * 2 + cval b.2
  let v := (4211642325673924126479183540831878392364960393086201677448 >>> (3 * (bidx * 8 + aidx))) % 8
  ccast (v)

def act9 : (C 4 × C 2) →* MulAut (C 8) :=
  makeAction f9 (by decide) (by decide) (by decide)

abbrev G9 := SemidirectProduct (C 8) (C 4 × C 2) act9

lemma card9 : Nat.card G9 = 64 := by
  rw [cardSemi]
  simp only [Nat.card_prod, cardC]

lemma t2_9 : tCount 2 G9 = 12 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma t4_9 : tCount 4 G9 = 48 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z_9 : zCount G9 = 8 := by
  rw [zCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z2_9 : zTwoCount G9 = 4 := by
  rw [zTwoCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma sig9 : signature G9 = (12, 48, 8, 4) := by
  simp only [signature, t2_9, t4_9, z_9, z2_9]

def f10 (b : C 4 × C 2) (a : C 8) : C 8 :=
  let aidx := cval a
  let bidx := cval b.1 * 2 + cval b.2
  let v := (1024829821064709938447329924819297782598782133068040423048 >>> (3 * (bidx * 8 + aidx))) % 8
  ccast (v)

def act10 : (C 4 × C 2) →* MulAut (C 8) :=
  makeAction f10 (by decide) (by decide) (by decide)

abbrev G10 := SemidirectProduct (C 8) (C 4 × C 2) act10

lemma card10 : Nat.card G10 = 64 := by
  rw [cardSemi]
  simp only [Nat.card_prod, cardC]

lemma t2_10 : tCount 2 G10 = 20 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma t4_10 : tCount 4 G10 = 48 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z_10 : zCount G10 = 8 := by
  rw [zCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z2_10 : zTwoCount G10 = 4 := by
  rw [zTwoCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma sig10 : signature G10 = (20, 48, 8, 4) := by
  simp only [signature, t2_10, t4_10, z_10, z2_10]

def f11 (b : C 4 × C 2) (a : C 8) : C 8 :=
  let aidx := cval a
  let bidx := cval b.1 * 2 + cval b.2
  let v := (4211642210198531499818726036028083565891789517694655186568 >>> (3 * (bidx * 8 + aidx))) % 8
  ccast (v)

def act11 : (C 4 × C 2) →* MulAut (C 8) :=
  makeAction f11 (by decide) (by decide) (by decide)

abbrev G11 := SemidirectProduct (C 8) (C 4 × C 2) act11

lemma card11 : Nat.card G11 = 64 := by
  rw [cardSemi]
  simp only [Nat.card_prod, cardC]

lemma t2_11 : tCount 2 G11 = 8 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma t4_11 : tCount 4 G11 = 48 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z_11 : zCount G11 = 8 := by
  rw [zCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z2_11 : zTwoCount G11 = 8 := by
  rw [zTwoCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma sig11 : signature G11 = (8, 48, 8, 8) := by
  simp only [signature, t2_11, t4_11, z_11, z2_11]

def f12 (b : C 4 × C 2) (a : C 8) : C 8 :=
  let aidx := cval a
  let bidx := cval b.1 * 2 + cval b.2
  let v := (1024829705589317311786872420015502956125611257676493932168 >>> (3 * (bidx * 8 + aidx))) % 8
  ccast (v)

def act12 : (C 4 × C 2) →* MulAut (C 8) :=
  makeAction f12 (by decide) (by decide) (by decide)

abbrev G12 := SemidirectProduct (C 8) (C 4 × C 2) act12

lemma card12 : Nat.card G12 = 64 := by
  rw [cardSemi]
  simp only [Nat.card_prod, cardC]

lemma t2_12 : tCount 2 G12 = 8 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma t4_12 : tCount 4 G12 = 48 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z_12 : zCount G12 = 4 := by
  rw [zCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z2_12 : zTwoCount G12 = 4 := by
  rw [zTwoCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma sig12 : signature G12 = (8, 48, 4, 4) := by
  simp only [signature, t2_12, t4_12, z_12, z2_12]

def f13 (b : C 4 × C 2) (a : C 8) : C 8 :=
  let aidx := cval a
  let bidx := cval b.1 * 2 + cval b.2
  let v := (2962185425846999792664244228242720688580135193119576213128 >>> (3 * (bidx * 8 + aidx))) % 8
  ccast (v)

def act13 : (C 4 × C 2) →* MulAut (C 8) :=
  makeAction f13 (by decide) (by decide) (by decide)

abbrev G13 := SemidirectProduct (C 8) (C 4 × C 2) act13

lemma card13 : Nat.card G13 = 64 := by
  rw [cardSemi]
  simp only [Nat.card_prod, cardC]

lemma t2_13 : tCount 2 G13 = 20 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma t4_13 : tCount 4 G13 = 48 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z_13 : zCount G13 = 4 := by
  rw [zCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z2_13 : zTwoCount G13 = 4 := by
  rw [zTwoCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma sig13 : signature G13 = (20, 48, 4, 4) := by
  simp only [signature, t2_13, t4_13, z_13, z2_13]

def f14 (b : C 4 × C 2) (a : C 8) : C 8 :=
  let aidx := cval a
  let bidx := cval b.1 * 2 + cval b.2
  let v := (1024829631115893957275271152074102866558623694863141095048 >>> (3 * (bidx * 8 + aidx))) % 8
  ccast (v)

def act14 : (C 4 × C 2) →* MulAut (C 8) :=
  makeAction f14 (by decide) (by decide) (by decide)

abbrev G14 := SemidirectProduct (C 8) (C 4 × C 2) act14

lemma card14 : Nat.card G14 = 64 := by
  rw [cardSemi]
  simp only [Nat.card_prod, cardC]

lemma t2_14 : tCount 2 G14 = 12 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma t4_14 : tCount 4 G14 = 48 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z_14 : zCount G14 = 4 := by
  rw [zCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z2_14 : zTwoCount G14 = 4 := by
  rw [zTwoCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma sig14 : signature G14 = (12, 48, 4, 4) := by
  simp only [signature, t2_14, t4_14, z_14, z2_14]

def f15 (b : C 16) (a : C 2 × C 2) : C 2 × C 2 :=
  let aidx := cval a.1 * 2 + cval a.2
  let bidx := cval b
  let v := (288301489904908632720537296147730192612 >>> (2 * (bidx * 4 + aidx))) % 4
  (ccast (v / 2), ccast (v % 2))

def act15 : (C 16) →* MulAut (C 2 × C 2) :=
  makeAction f15 (by decide) (by decide) (by decide)

abbrev G15 := SemidirectProduct (C 2 × C 2) (C 16) act15

lemma card15 : Nat.card G15 = 64 := by
  rw [cardSemi]
  simp only [Nat.card_prod, cardC]

lemma t2_15 : tCount 2 G15 = 8 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma t4_15 : tCount 4 G15 = 16 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z_15 : zCount G15 = 16 := by
  rw [zCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z2_15 : zTwoCount G15 = 4 := by
  rw [zTwoCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma sig15 : signature G15 = (8, 16, 16, 4) := by
  simp only [signature, t2_15, t4_15, z_15, z2_15]

def act16 : (C 4 × C 4) →* MulAut (C 4) := 1

abbrev G16 := SemidirectProduct (C 4) (C 4 × C 4) act16

lemma card16 : Nat.card G16 = 64 := by
  rw [cardSemi]
  simp only [Nat.card_prod, cardC]

lemma t2_16 : tCount 2 G16 = 8 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma t4_16 : tCount 4 G16 = 64 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z_16 : zCount G16 = 64 := by
  rw [zCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z2_16 : zTwoCount G16 = 8 := by
  rw [zTwoCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma sig16 : signature G16 = (8, 64, 64, 8) := by
  simp only [signature, t2_16, t4_16, z_16, z2_16]

def f17 (b : C 4 × C 4) (a : C 4) : C 4 :=
  let aidx := cval a
  let bidx := cval b.1 * 4 + cval b.2
  let v := (144742675826475632982452591085190671588 >>> (2 * (bidx * 4 + aidx))) % 4
  ccast (v)

def act17 : (C 4 × C 4) →* MulAut (C 4) :=
  makeAction f17 (by decide) (by decide) (by decide)

abbrev G17 := SemidirectProduct (C 4) (C 4 × C 4) act17

lemma card17 : Nat.card G17 = 64 := by
  rw [cardSemi]
  simp only [Nat.card_prod, cardC]

lemma t2_17 : tCount 2 G17 = 8 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma t4_17 : tCount 4 G17 = 64 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z_17 : zCount G17 = 16 := by
  rw [zCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z2_17 : zTwoCount G17 = 8 := by
  rw [zTwoCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma sig17 : signature G17 = (8, 64, 16, 8) := by
  simp only [signature, t2_17, t4_17, z_17, z2_17]

def f18 (b : C 8 × C 2) (a : C 4) : C 4 :=
  let aidx := cval a
  let bidx := cval b.1 * 2 + cval b.2
  let v := (144122034092459387453070348996481705188 >>> (2 * (bidx * 4 + aidx))) % 4
  ccast (v)

def act18 : (C 8 × C 2) →* MulAut (C 4) :=
  makeAction f18 (by decide) (by decide) (by decide)

abbrev G18 := SemidirectProduct (C 4) (C 8 × C 2) act18

lemma card18 : Nat.card G18 = 64 := by
  rw [cardSemi]
  simp only [Nat.card_prod, cardC]

lemma t2_18 : tCount 2 G18 = 8 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma t4_18 : tCount 4 G18 = 32 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z_18 : zCount G18 = 16 := by
  rw [zCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z2_18 : zTwoCount G18 = 8 := by
  rw [zTwoCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma sig18 : signature G18 = (8, 32, 16, 8) := by
  simp only [signature, t2_18, t4_18, z_18, z2_18]

def f19 (b : C 4) (a : C 4 × C 4) : C 4 × C 4 :=
  let aidx := cval a.1 * 4 + cval a.2
  let bidx := cval b
  let v := (113735330080455710607250633334617815395111195513983620282416089978363125707280 >>> (4 * (bidx * 16 + aidx))) % 16
  (ccast (v / 4), ccast (v % 4))

def act19 : (C 4) →* MulAut (C 4 × C 4) :=
  makeAction f19 (by decide) (by decide) (by decide)

abbrev G19 := SemidirectProduct (C 4 × C 4) (C 4) act19

lemma card19 : Nat.card G19 = 64 := by
  rw [cardSemi]
  simp only [Nat.card_prod, cardC]

lemma t2_19 : tCount 2 G19 = 8 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma t4_19 : tCount 4 G19 = 48 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z_19 : zCount G19 = 8 := by
  rw [zCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z2_19 : zTwoCount G19 = 4 := by
  rw [zTwoCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma sig19 : signature G19 = (8, 48, 8, 4) := by
  simp only [signature, t2_19, t4_19, z_19, z2_19]

def f20 (b : C 4) (a : C 4 × C 4) : C 4 × C 4 :=
  let aidx := cval a.1 * 4 + cval a.2
  let bidx := cval b
  let v := (52461073859674817541345739693125254845217380087053950174439755086397120459280 >>> (4 * (bidx * 16 + aidx))) % 16
  (ccast (v / 4), ccast (v % 4))

def act20 : (C 4) →* MulAut (C 4 × C 4) :=
  makeAction f20 (by decide) (by decide) (by decide)

abbrev G20 := SemidirectProduct (C 4 × C 4) (C 4) act20

lemma card20 : Nat.card G20 = 64 := by
  rw [cardSemi]
  simp only [Nat.card_prod, cardC]

lemma t2_20 : tCount 2 G20 = 12 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma t4_20 : tCount 4 G20 = 64 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z_20 : zCount G20 = 2 := by
  rw [zCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z2_20 : zTwoCount G20 = 2 := by
  rw [zTwoCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma sig20 : signature G20 = (12, 64, 2, 2) := by
  simp only [signature, t2_20, t4_20, z_20, z2_20]

def f21 (b : C 4) (a : C 4 × C 4) : C 4 × C 4 :=
  let aidx := cval a.1 * 4 + cval a.2
  let bidx := cval b
  let v := (98296620432016793036690633212094704222578234019335407187282752988457148363280 >>> (4 * (bidx * 16 + aidx))) % 16
  (ccast (v / 4), ccast (v % 4))

def act21 : (C 4) →* MulAut (C 4 × C 4) :=
  makeAction f21 (by decide) (by decide) (by decide)

abbrev G21 := SemidirectProduct (C 4 × C 4) (C 4) act21

lemma card21 : Nat.card G21 = 64 := by
  rw [cardSemi]
  simp only [Nat.card_prod, cardC]

lemma t2_21 : tCount 2 G21 = 20 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma t4_21 : tCount 4 G21 = 64 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z_21 : zCount G21 = 2 := by
  rw [zCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z2_21 : zTwoCount G21 = 2 := by
  rw [zTwoCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma sig21 : signature G21 = (20, 64, 2, 2) := by
  simp only [signature, t2_21, t4_21, z_21, z2_21]

def f22 (b : C 4) (a : C 4 × C 4) : C 4 × C 4 :=
  let aidx := cval a.1 * 4 + cval a.2
  let bidx := cval b
  let v := (37022364211235899978650506685222622827317748547683068755253327531113526342160 >>> (4 * (bidx * 16 + aidx))) % 16
  (ccast (v / 4), ccast (v % 4))

def act22 : (C 4) →* MulAut (C 4 × C 4) :=
  makeAction f22 (by decide) (by decide) (by decide)

abbrev G22 := SemidirectProduct (C 4 × C 4) (C 4) act22

lemma card22 : Nat.card G22 = 64 := by
  rw [cardSemi]
  simp only [Nat.card_prod, cardC]

lemma t2_22 : tCount 2 G22 = 8 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma t4_22 : tCount 4 G22 = 48 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z_22 : zCount G22 = 4 := by
  rw [zCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z2_22 : zTwoCount G22 = 2 := by
  rw [zTwoCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma sig22 : signature G22 = (8, 48, 4, 2) := by
  simp only [signature, t2_22, t4_22, z_22, z2_22]

def f23 (b : C 4) (a : C 4 × C 4) : C 4 × C 4 :=
  let aidx := cval a.1 * 4 + cval a.2
  let bidx := cval b
  let v := (41835805770577109329321453763393056558459059240235708876572168079475301691920 >>> (4 * (bidx * 16 + aidx))) % 16
  (ccast (v / 4), ccast (v % 4))

def act23 : (C 4) →* MulAut (C 4 × C 4) :=
  makeAction f23 (by decide) (by decide) (by decide)

abbrev G23 := SemidirectProduct (C 4 × C 4) (C 4) act23

lemma card23 : Nat.card G23 = 64 := by
  rw [cardSemi]
  simp only [Nat.card_prod, cardC]

lemma t2_23 : tCount 2 G23 = 8 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma t4_23 : tCount 4 G23 = 64 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z_23 : zCount G23 = 8 := by
  rw [zCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z2_23 : zTwoCount G23 = 8 := by
  rw [zTwoCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma sig23 : signature G23 = (8, 64, 8, 8) := by
  simp only [signature, t2_23, t4_23, z_23, z2_23]

def f24 (b : C 4) (a : C 8 × C 2) : C 8 × C 2 :=
  let aidx := cval a.1 * 2 + cval a.2
  let bidx := cval b
  let v := (104647943596164340067973118312845367808437946013869403418776910639660642087440 >>> (4 * (bidx * 16 + aidx))) % 16
  (ccast (v / 2), ccast (v % 2))

def act24 : (C 4) →* MulAut (C 8 × C 2) :=
  makeAction f24 (by decide) (by decide) (by decide)

abbrev G24 := SemidirectProduct (C 8 × C 2) (C 4) act24

lemma card24 : Nat.card G24 = 64 := by
  rw [cardSemi]
  simp only [Nat.card_prod, cardC]

lemma t2_24 : tCount 2 G24 = 8 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma t4_24 : tCount 4 G24 = 32 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z_24 : zCount G24 = 4 := by
  rw [zCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z2_24 : zTwoCount G24 = 2 := by
  rw [zTwoCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma sig24 : signature G24 = (8, 32, 4, 2) := by
  simp only [signature, t2_24, t4_24, z_24, z2_24]

def f25 (b : C 2 × C 2) (a : C 16) : C 16 :=
  let aidx := cval a
  let bidx := cval b.1 * 2 + cval b.2
  let v := (66357192027364942429042564211699285245840160496243399305579957037170819346960 >>> (4 * (bidx * 16 + aidx))) % 16
  ccast (v)

def act25 : (C 2 × C 2) →* MulAut (C 16) :=
  makeAction f25 (by decide) (by decide) (by decide)

abbrev G25 := SemidirectProduct (C 16) (C 2 × C 2) act25

lemma card25 : Nat.card G25 = 64 := by
  rw [cardSemi]
  simp only [Nat.card_prod, cardC]

lemma t2_25 : tCount 2 G25 = 20 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma t4_25 : tCount 4 G25 = 40 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z_25 : zCount G25 = 4 := by
  rw [zCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z2_25 : zTwoCount G25 = 4 := by
  rw [zTwoCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma sig25 : signature G25 = (20, 40, 4, 4) := by
  simp only [signature, t2_25, t4_25, z_25, z2_25]

def f26 (b : C 2 × C 2) (a : C 16) : C 16 :=
  let aidx := cval a
  let bidx := cval b.1 * 2 + cval b.2
  let v := (8234104123542484906572010032064808850718318245784331698272870145757067620880 >>> (4 * (bidx * 16 + aidx))) % 16
  ccast (v)

def act26 : (C 2 × C 2) →* MulAut (C 16) :=
  makeAction f26 (by decide) (by decide) (by decide)

abbrev G26 := SemidirectProduct (C 16) (C 2 × C 2) act26

lemma card26 : Nat.card G26 = 64 := by
  rw [cardSemi]
  simp only [Nat.card_prod, cardC]

lemma t2_26 : tCount 2 G26 = 36 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma t4_26 : tCount 4 G26 = 40 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z_26 : zCount G26 = 4 := by
  rw [zCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z2_26 : zTwoCount G26 = 4 := by
  rw [zTwoCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma sig26 : signature G26 = (36, 40, 4, 4) := by
  simp only [signature, t2_26, t4_26, z_26, z2_26]

def f27 (b : C 2 × C 2) (a : C 16) : C 16 :=
  let aidx := cval a
  let bidx := cval b.1 * 2 + cval b.2
  let v := (8234104123542484903920037114418523249958890537477686586370905452476781310480 >>> (4 * (bidx * 16 + aidx))) % 16
  ccast (v)

def act27 : (C 2 × C 2) →* MulAut (C 16) :=
  makeAction f27 (by decide) (by decide) (by decide)

abbrev G27 := SemidirectProduct (C 16) (C 2 × C 2) act27

lemma card27 : Nat.card G27 = 64 := by
  rw [cardSemi]
  simp only [Nat.card_prod, cardC]

lemma t2_27 : tCount 2 G27 = 28 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma t4_27 : tCount 4 G27 = 40 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z_27 : zCount G27 = 2 := by
  rw [zCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z2_27 : zTwoCount G27 = 2 := by
  rw [zTwoCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma sig27 : signature G27 = (28, 40, 2, 2) := by
  simp only [signature, t2_27, t4_27, z_27, z2_27]

def act28 : (C 8 × C 4) →* MulAut (C 2) := 1

abbrev G28 := SemidirectProduct (C 2) (C 8 × C 4) act28

lemma card28 : Nat.card G28 = 64 := by
  rw [cardSemi]
  simp only [Nat.card_prod, cardC]

lemma t2_28 : tCount 2 G28 = 8 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma t4_28 : tCount 4 G28 = 32 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z_28 : zCount G28 = 64 := by
  rw [zCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z2_28 : zTwoCount G28 = 8 := by
  rw [zTwoCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma sig28 : signature G28 = (8, 32, 64, 8) := by
  simp only [signature, t2_28, t4_28, z_28, z2_28]

def act29 : (C 16 × C 2) →* MulAut (C 2) := 1

abbrev G29 := SemidirectProduct (C 2) (C 16 × C 2) act29

lemma card29 : Nat.card G29 = 64 := by
  rw [cardSemi]
  simp only [Nat.card_prod, cardC]

lemma t2_29 : tCount 2 G29 = 8 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma t4_29 : tCount 4 G29 = 16 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z_29 : zCount G29 = 64 := by
  rw [zCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z2_29 : zTwoCount G29 = 8 := by
  rw [zTwoCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma sig29 : signature G29 = (8, 16, 64, 8) := by
  simp only [signature, t2_29, t4_29, z_29, z2_29]

def f30 (b : C 8) (a : C 2 × C 2 × C 2) : C 2 × C 2 × C 2 :=
  let aidx := cval a.1 * 4 + cval a.2.1 * 2 + cval a.2.2
  let bidx := cval b
  let v := (5912113715655349150489329123197635618983826086848102057608 >>> (3 * (bidx * 8 + aidx))) % 8
  (ccast (v / 4), ccast (v / 2 % 2), ccast (v % 2))

def act30 : (C 8) →* MulAut (C 2 × C 2 × C 2) :=
  makeAction f30 (by decide) (by decide) (by decide)

abbrev G30 := SemidirectProduct (C 2 × C 2 × C 2) (C 8) act30

lemma card30 : Nat.card G30 = 64 := by
  rw [cardSemi]
  simp only [Nat.card_prod, cardC]

lemma t2_30 : tCount 2 G30 = 16 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma t4_30 : tCount 4 G30 = 32 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z_30 : zCount G30 = 4 := by
  rw [zCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z2_30 : zTwoCount G30 = 4 := by
  rw [zTwoCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma sig30 : signature G30 = (16, 32, 4, 4) := by
  simp only [signature, t2_30, t4_30, z_30, z2_30]

def f31 (b : C 4 × C 2) (a : C 4 × C 2) : C 4 × C 2 :=
  let aidx := cval a.1 * 2 + cval a.2
  let bidx := cval b.1 * 2 + cval b.2
  let v := (2962185541322406185065037856825999154476753461081448040072 >>> (3 * (bidx * 8 + aidx))) % 8
  (ccast (v / 2), ccast (v % 2))

def act31 : (C 4 × C 2) →* MulAut (C 4 × C 2) :=
  makeAction f31 (by decide) (by decide) (by decide)

abbrev G31 := SemidirectProduct (C 4 × C 2) (C 4 × C 2) act31

lemma card31 : Nat.card G31 = 64 := by
  rw [cardSemi]
  simp only [Nat.card_prod, cardC]

lemma t2_31 : tCount 2 G31 = 16 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma t4_31 : tCount 4 G31 = 64 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z_31 : zCount G31 = 16 := by
  rw [zCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z2_31 : zTwoCount G31 = 4 := by
  rw [zTwoCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma sig31 : signature G31 = (16, 64, 16, 4) := by
  simp only [signature, t2_31, t4_31, z_31, z2_31]

def f32 (b : C 4 × C 2) (a : C 4 × C 2) : C 4 × C 2 :=
  let aidx := cval a.1 * 2 + cval a.2
  let bidx := cval b.1 * 2 + cval b.2
  let v := (2618990158569520635279321713199466663678175309127990560392 >>> (3 * (bidx * 8 + aidx))) % 8
  (ccast (v / 2), ccast (v % 2))

def act32 : (C 4 × C 2) →* MulAut (C 4 × C 2) :=
  makeAction f32 (by decide) (by decide) (by decide)

abbrev G32 := SemidirectProduct (C 4 × C 2) (C 4 × C 2) act32

lemma card32 : Nat.card G32 = 64 := by
  rw [cardSemi]
  simp only [Nat.card_prod, cardC]

lemma t2_32 : tCount 2 G32 = 16 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma t4_32 : tCount 4 G32 = 64 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z_32 : zCount G32 = 4 := by
  rw [zCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z2_32 : zTwoCount G32 = 4 := by
  rw [zTwoCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma sig32 : signature G32 = (16, 64, 4, 4) := by
  simp only [signature, t2_32, t4_32, z_32, z2_32]

def f33 (b : C 4 × C 2) (a : C 4 × C 2) : C 4 × C 2 :=
  let aidx := cval a.1 * 2 + cval a.2
  let bidx := cval b.1 * 2 + cval b.2
  let v := (5462272385991883378844245631589895670660890356070292833928 >>> (3 * (bidx * 8 + aidx))) % 8
  (ccast (v / 2), ccast (v % 2))

def act33 : (C 4 × C 2) →* MulAut (C 4 × C 2) :=
  makeAction f33 (by decide) (by decide) (by decide)

abbrev G33 := SemidirectProduct (C 4 × C 2) (C 4 × C 2) act33

lemma card33 : Nat.card G33 = 64 := by
  rw [cardSemi]
  simp only [Nat.card_prod, cardC]

lemma t2_33 : tCount 2 G33 = 16 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma t4_33 : tCount 4 G33 = 64 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z_33 : zCount G33 = 16 := by
  rw [zCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z2_33 : zTwoCount G33 = 16 := by
  rw [zTwoCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma sig33 : signature G33 = (16, 64, 16, 16) := by
  simp only [signature, t2_33, t4_33, z_33, z2_33]

def f34 (b : C 4 × C 2) (a : C 4 × C 2) : C 4 × C 2 :=
  let aidx := cval a.1 * 2 + cval a.2
  let bidx := cval b.1 * 2 + cval b.2
  let v := (2618990307586297945961729960986281815459290494114369029768 >>> (3 * (bidx * 8 + aidx))) % 8
  (ccast (v / 2), ccast (v % 2))

def act34 : (C 4 × C 2) →* MulAut (C 4 × C 2) :=
  makeAction f34 (by decide) (by decide) (by decide)

abbrev G34 := SemidirectProduct (C 4 × C 2) (C 4 × C 2) act34

lemma card34 : Nat.card G34 = 64 := by
  rw [cardSemi]
  simp only [Nat.card_prod, cardC]

lemma t2_34 : tCount 2 G34 = 16 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma t4_34 : tCount 4 G34 = 64 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z_34 : zCount G34 = 8 := by
  rw [zCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z2_34 : zTwoCount G34 = 8 := by
  rw [zTwoCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma sig34 : signature G34 = (16, 64, 8, 8) := by
  simp only [signature, t2_34, t4_34, z_34, z2_34]

def f35 (b : C 4 × C 4) (a : C 2 × C 2) : C 2 × C 2 :=
  let aidx := cval a.1 * 2 + cval a.2
  let bidx := cval b.1 * 4 + cval b.2
  let v := (304190160730202498913574977730966247652 >>> (2 * (bidx * 4 + aidx))) % 4
  (ccast (v / 2), ccast (v % 2))

def act35 : (C 4 × C 4) →* MulAut (C 2 × C 2) :=
  makeAction f35 (by decide) (by decide) (by decide)

abbrev G35 := SemidirectProduct (C 2 × C 2) (C 4 × C 4) act35

lemma card35 : Nat.card G35 = 64 := by
  rw [cardSemi]
  simp only [Nat.card_prod, cardC]

lemma t2_35 : tCount 2 G35 = 16 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma t4_35 : tCount 4 G35 = 64 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z_35 : zCount G35 = 16 := by
  rw [zCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z2_35 : zTwoCount G35 = 8 := by
  rw [zTwoCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma sig35 : signature G35 = (16, 64, 16, 8) := by
  simp only [signature, t2_35, t4_35, z_35, z2_35]

def act36 : (C 4 × C 4) →* MulAut (C 2 × C 2) := 1

abbrev G36 := SemidirectProduct (C 2 × C 2) (C 4 × C 4) act36

lemma card36 : Nat.card G36 = 64 := by
  rw [cardSemi]
  simp only [Nat.card_prod, cardC]

lemma t2_36 : tCount 2 G36 = 16 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma t4_36 : tCount 4 G36 = 64 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z_36 : zCount G36 = 64 := by
  rw [zCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z2_36 : zTwoCount G36 = 16 := by
  rw [zTwoCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma sig36 : signature G36 = (16, 64, 64, 16) := by
  simp only [signature, t2_36, t4_36, z_36, z2_36]

def f37 (b : C 8 × C 2) (a : C 2 × C 2) : C 2 × C 2 :=
  let aidx := cval a.1 * 2 + cval a.2
  let bidx := cval b.1 * 2 + cval b.2
  let v := (304189918295724518272722693618679732452 >>> (2 * (bidx * 4 + aidx))) % 4
  (ccast (v / 2), ccast (v % 2))

def act37 : (C 8 × C 2) →* MulAut (C 2 × C 2) :=
  makeAction f37 (by decide) (by decide) (by decide)

abbrev G37 := SemidirectProduct (C 2 × C 2) (C 8 × C 2) act37

lemma card37 : Nat.card G37 = 64 := by
  rw [cardSemi]
  simp only [Nat.card_prod, cardC]

lemma t2_37 : tCount 2 G37 = 12 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma t4_37 : tCount 4 G37 = 32 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z_37 : zCount G37 = 16 := by
  rw [zCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z2_37 : zTwoCount G37 = 4 := by
  rw [zTwoCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma sig37 : signature G37 = (12, 32, 16, 4) := by
  simp only [signature, t2_37, t4_37, z_37, z2_37]

def f38 (b : C 8 × C 2) (a : C 2 × C 2) : C 2 × C 2 :=
  let aidx := cval a.1 * 2 + cval a.2
  let bidx := cval b.1 * 2 + cval b.2
  let v := (288239425731507008167599071938859295972 >>> (2 * (bidx * 4 + aidx))) % 4
  (ccast (v / 2), ccast (v % 2))

def act38 : (C 8 × C 2) →* MulAut (C 2 × C 2) :=
  makeAction f38 (by decide) (by decide) (by decide)

abbrev G38 := SemidirectProduct (C 2 × C 2) (C 8 × C 2) act38

lemma card38 : Nat.card G38 = 64 := by
  rw [cardSemi]
  simp only [Nat.card_prod, cardC]

lemma t2_38 : tCount 2 G38 = 16 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma t4_38 : tCount 4 G38 = 32 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z_38 : zCount G38 = 16 := by
  rw [zCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z2_38 : zTwoCount G38 = 8 := by
  rw [zTwoCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma sig38 : signature G38 = (16, 32, 16, 8) := by
  simp only [signature, t2_38, t4_38, z_38, z2_38]

def act39 : (C 8 × C 2) →* MulAut (C 2 × C 2) := 1

abbrev G39 := SemidirectProduct (C 2 × C 2) (C 8 × C 2) act39

lemma card39 : Nat.card G39 = 64 := by
  rw [cardSemi]
  simp only [Nat.card_prod, cardC]

lemma t2_39 : tCount 2 G39 = 16 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma t4_39 : tCount 4 G39 = 32 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z_39 : zCount G39 = 64 := by
  rw [zCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z2_39 : zTwoCount G39 = 16 := by
  rw [zTwoCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma sig39 : signature G39 = (16, 32, 64, 16) := by
  simp only [signature, t2_39, t4_39, z_39, z2_39]

def f40 (b : C 4) (a : C 4 × C 2 × C 2) : C 4 × C 2 × C 2 :=
  let aidx := cval a.1 * 4 + cval a.2.1 * 2 + cval a.2.2
  let bidx := cval b
  let v := (49071038032141976822525697540880651727253045847977592415375093248038813315600 >>> (4 * (bidx * 16 + aidx))) % 16
  (ccast (v / 4), ccast (v / 2 % 2), ccast (v % 2))

def act40 : (C 4) →* MulAut (C 4 × C 2 × C 2) :=
  makeAction f40 (by decide) (by decide) (by decide)

abbrev G40 := SemidirectProduct (C 4 × C 2 × C 2) (C 4) act40

lemma card40 : Nat.card G40 = 64 := by
  rw [cardSemi]
  simp only [Nat.card_prod, cardC]

lemma t2_40 : tCount 2 G40 = 12 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma t4_40 : tCount 4 G40 = 48 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z_40 : zCount G40 = 2 := by
  rw [zCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z2_40 : zTwoCount G40 = 2 := by
  rw [zTwoCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma sig40 : signature G40 = (12, 48, 2, 2) := by
  simp only [signature, t2_40, t4_40, z_40, z2_40]

def f41 (b : C 4) (a : C 4 × C 2 × C 2) : C 4 × C 2 × C 2 :=
  let aidx := cval a.1 * 4 + cval a.2.1 * 2 + cval a.2.2
  let bidx := cval b
  let v := (50582423426533889446231441012597575470840800567673323484139612177768545268240 >>> (4 * (bidx * 16 + aidx))) % 16
  (ccast (v / 4), ccast (v / 2 % 2), ccast (v % 2))

def act41 : (C 4) →* MulAut (C 4 × C 2 × C 2) :=
  makeAction f41 (by decide) (by decide) (by decide)

abbrev G41 := SemidirectProduct (C 4 × C 2 × C 2) (C 4) act41

lemma card41 : Nat.card G41 = 64 := by
  rw [cardSemi]
  simp only [Nat.card_prod, cardC]

lemma t2_41 : tCount 2 G41 = 16 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma t4_41 : tCount 4 G41 = 64 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z_41 : zCount G41 = 4 := by
  rw [zCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z2_41 : zTwoCount G41 = 2 := by
  rw [zTwoCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma sig41 : signature G41 = (16, 64, 4, 2) := by
  simp only [signature, t2_41, t4_41, z_41, z2_41]

def f42 (b : C 2 × C 2) (a : C 4 × C 4) : C 4 × C 4 :=
  let aidx := cval a.1 * 4 + cval a.2
  let bidx := cval b.1 * 2 + cval b.2
  let v := (115277457729594790117189312463467204501723261295563981158124606470917398475280 >>> (4 * (bidx * 16 + aidx))) % 16
  (ccast (v / 4), ccast (v % 4))

def act42 : (C 2 × C 2) →* MulAut (C 4 × C 4) :=
  makeAction f42 (by decide) (by decide) (by decide)

abbrev G42 := SemidirectProduct (C 4 × C 4) (C 2 × C 2) act42

lemma card42 : Nat.card G42 = 64 := by
  rw [cardSemi]
  simp only [Nat.card_prod, cardC]

lemma t2_42 : tCount 2 G42 = 16 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma t4_42 : tCount 4 G42 = 48 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z_42 : zCount G42 = 8 := by
  rw [zCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z2_42 : zTwoCount G42 = 4 := by
  rw [zTwoCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma sig42 : signature G42 = (16, 48, 8, 4) := by
  simp only [signature, t2_42, t4_42, z_42, z2_42]

def f43 (b : C 2 × C 2) (a : C 4 × C 4) : C 4 × C 4 :=
  let aidx := cval a.1 * 4 + cval a.2
  let bidx := cval b.1 * 2 + cval b.2
  let v := (39104927090725819254760743443634342051695069516731643227064295850719099236880 >>> (4 * (bidx * 16 + aidx))) % 16
  (ccast (v / 4), ccast (v % 4))

def act43 : (C 2 × C 2) →* MulAut (C 4 × C 4) :=
  makeAction f43 (by decide) (by decide) (by decide)

abbrev G43 := SemidirectProduct (C 4 × C 4) (C 2 × C 2) act43

lemma card43 : Nat.card G43 = 64 := by
  rw [cardSemi]
  simp only [Nat.card_prod, cardC]

lemma t2_43 : tCount 2 G43 = 28 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma t4_43 : tCount 4 G43 = 48 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z_43 : zCount G43 = 2 := by
  rw [zCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z2_43 : zTwoCount G43 = 2 := by
  rw [zTwoCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma sig43 : signature G43 = (28, 48, 2, 2) := by
  simp only [signature, t2_43, t4_43, z_43, z2_43]

def f44 (b : C 2 × C 2) (a : C 4 × C 4) : C 4 × C 4 :=
  let aidx := cval a.1 * 4 + cval a.2
  let bidx := cval b.1 * 2 + cval b.2
  let v := (37930301883719203164625782171088871667177304810299499058576104168389183025680 >>> (4 * (bidx * 16 + aidx))) % 16
  (ccast (v / 4), ccast (v % 4))

def act44 : (C 2 × C 2) →* MulAut (C 4 × C 4) :=
  makeAction f44 (by decide) (by decide) (by decide)

abbrev G44 := SemidirectProduct (C 4 × C 4) (C 2 × C 2) act44

lemma card44 : Nat.card G44 = 64 := by
  rw [cardSemi]
  simp only [Nat.card_prod, cardC]

lemma t2_44 : tCount 2 G44 = 20 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma t4_44 : tCount 4 G44 = 48 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z_44 : zCount G44 = 2 := by
  rw [zCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z2_44 : zTwoCount G44 = 2 := by
  rw [zTwoCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma sig44 : signature G44 = (20, 48, 2, 2) := by
  simp only [signature, t2_44, t4_44, z_44, z2_44]

def f45 (b : C 2 × C 2) (a : C 4 × C 4) : C 4 × C 4 :=
  let aidx := cval a.1 * 4 + cval a.2
  let bidx := cval b.1 * 2 + cval b.2
  let v := (110742621294439232172604333887817732743285324840833851001914840110102264164880 >>> (4 * (bidx * 16 + aidx))) % 16
  (ccast (v / 4), ccast (v % 4))

def act45 : (C 2 × C 2) →* MulAut (C 4 × C 4) :=
  makeAction f45 (by decide) (by decide) (by decide)

abbrev G45 := SemidirectProduct (C 4 × C 4) (C 2 × C 2) act45

lemma card45 : Nat.card G45 = 64 := by
  rw [cardSemi]
  simp only [Nat.card_prod, cardC]

lemma t2_45 : tCount 2 G45 = 16 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma t4_45 : tCount 4 G45 = 48 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z_45 : zCount G45 = 4 := by
  rw [zCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z2_45 : zTwoCount G45 = 2 := by
  rw [zTwoCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma sig45 : signature G45 = (16, 48, 4, 2) := by
  simp only [signature, t2_45, t4_45, z_45, z2_45]

def f46 (b : C 2 × C 2) (a : C 4 × C 4) : C 4 × C 4 :=
  let aidx := cval a.1 * 4 + cval a.2
  let bidx := cval b.1 * 2 + cval b.2
  let v := (41835805770577109329321453763393056558459059240235708876572168079475301691920 >>> (4 * (bidx * 16 + aidx))) % 16
  (ccast (v / 4), ccast (v % 4))

def act46 : (C 2 × C 2) →* MulAut (C 4 × C 4) :=
  makeAction f46 (by decide) (by decide) (by decide)

abbrev G46 := SemidirectProduct (C 4 × C 4) (C 2 × C 2) act46

lemma card46 : Nat.card G46 = 64 := by
  rw [cardSemi]
  simp only [Nat.card_prod, cardC]

lemma t2_46 : tCount 2 G46 = 24 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma t4_46 : tCount 4 G46 = 64 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z_46 : zCount G46 = 8 := by
  rw [zCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z2_46 : zTwoCount G46 = 8 := by
  rw [zTwoCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma sig46 : signature G46 = (24, 64, 8, 8) := by
  simp only [signature, t2_46, t4_46, z_46, z2_46]

def f47 (b : C 2 × C 2) (a : C 4 × C 4) : C 4 × C 4 :=
  let aidx := cval a.1 * 4 + cval a.2
  let bidx := cval b.1 * 2 + cval b.2
  let v := (39104927090725819254844342351006669739006068027912117946048424052938333499920 >>> (4 * (bidx * 16 + aidx))) % 16
  (ccast (v / 4), ccast (v % 4))

def act47 : (C 2 × C 2) →* MulAut (C 4 × C 4) :=
  makeAction f47 (by decide) (by decide) (by decide)

abbrev G47 := SemidirectProduct (C 4 × C 4) (C 2 × C 2) act47

lemma card47 : Nat.card G47 = 64 := by
  rw [cardSemi]
  simp only [Nat.card_prod, cardC]

lemma t2_47 : tCount 2 G47 = 40 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma t4_47 : tCount 4 G47 = 64 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z_47 : zCount G47 = 8 := by
  rw [zCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z2_47 : zTwoCount G47 = 8 := by
  rw [zTwoCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma sig47 : signature G47 = (40, 64, 8, 8) := by
  simp only [signature, t2_47, t4_47, z_47, z2_47]

def f48 (b : C 2 × C 2) (a : C 8 × C 2) : C 8 × C 2 :=
  let aidx := cval a.1 * 2 + cval a.2
  let bidx := cval b.1 * 2 + cval b.2
  let v := (57154369825772332594802357191205055793921419059471383574642696436609465987600 >>> (4 * (bidx * 16 + aidx))) % 16
  (ccast (v / 2), ccast (v % 2))

def act48 : (C 2 × C 2) →* MulAut (C 8 × C 2) :=
  makeAction f48 (by decide) (by decide) (by decide)

abbrev G48 := SemidirectProduct (C 8 × C 2) (C 2 × C 2) act48

lemma card48 : Nat.card G48 = 64 := by
  rw [cardSemi]
  simp only [Nat.card_prod, cardC]

lemma t2_48 : tCount 2 G48 = 16 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma t4_48 : tCount 4 G48 = 32 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z_48 : zCount G48 = 16 := by
  rw [zCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z2_48 : zTwoCount G48 = 4 := by
  rw [zTwoCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma sig48 : signature G48 = (16, 32, 16, 4) := by
  simp only [signature, t2_48, t4_48, z_48, z2_48]

def f49 (b : C 2 × C 2) (a : C 8 × C 2) : C 8 × C 2 :=
  let aidx := cval a.1 * 2 + cval a.2
  let bidx := cval b.1 * 2 + cval b.2
  let v := (84280362136769217790675127502517984508145197940193055595711041325009820987920 >>> (4 * (bidx * 16 + aidx))) % 16
  (ccast (v / 2), ccast (v % 2))

def act49 : (C 2 × C 2) →* MulAut (C 8 × C 2) :=
  makeAction f49 (by decide) (by decide) (by decide)

abbrev G49 := SemidirectProduct (C 8 × C 2) (C 2 × C 2) act49

lemma card49 : Nat.card G49 = 64 := by
  rw [cardSemi]
  simp only [Nat.card_prod, cardC]

lemma t2_49 : tCount 2 G49 = 24 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma t4_49 : tCount 4 G49 = 48 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z_49 : zCount G49 = 8 := by
  rw [zCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z2_49 : zTwoCount G49 = 8 := by
  rw [zTwoCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma sig49 : signature G49 = (24, 48, 8, 8) := by
  simp only [signature, t2_49, t4_49, z_49, z2_49]

def f50 (b : C 2 × C 2) (a : C 8 × C 2) : C 8 × C 2 :=
  let aidx := cval a.1 * 2 + cval a.2
  let bidx := cval b.1 * 2 + cval b.2
  let v := (26609587081424714364909340296375777225392850363010726777145618971864224510480 >>> (4 * (bidx * 16 + aidx))) % 16
  (ccast (v / 2), ccast (v % 2))

def act50 : (C 2 × C 2) →* MulAut (C 8 × C 2) :=
  makeAction f50 (by decide) (by decide) (by decide)

abbrev G50 := SemidirectProduct (C 8 × C 2) (C 2 × C 2) act50

lemma card50 : Nat.card G50 = 64 := by
  rw [cardSemi]
  simp only [Nat.card_prod, cardC]

lemma t2_50 : tCount 2 G50 = 24 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma t4_50 : tCount 4 G50 = 48 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z_50 : zCount G50 = 8 := by
  rw [zCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z2_50 : zTwoCount G50 = 4 := by
  rw [zTwoCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma sig50 : signature G50 = (24, 48, 8, 4) := by
  simp only [signature, t2_50, t4_50, z_50, z2_50]

def f51 (b : C 2 × C 2) (a : C 8 × C 2) : C 8 × C 2 :=
  let aidx := cval a.1 * 2 + cval a.2
  let bidx := cval b.1 * 2 + cval b.2
  let v := (22764876106264515665725747203449589257276944663442602719494980490517445620240 >>> (4 * (bidx * 16 + aidx))) % 16
  (ccast (v / 2), ccast (v % 2))

def act51 : (C 2 × C 2) →* MulAut (C 8 × C 2) :=
  makeAction f51 (by decide) (by decide) (by decide)

abbrev G51 := SemidirectProduct (C 8 × C 2) (C 2 × C 2) act51

lemma card51 : Nat.card G51 = 64 := by
  rw [cardSemi]
  simp only [Nat.card_prod, cardC]

lemma t2_51 : tCount 2 G51 = 40 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma t4_51 : tCount 4 G51 = 48 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z_51 : zCount G51 = 8 := by
  rw [zCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z2_51 : zTwoCount G51 = 8 := by
  rw [zTwoCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma sig51 : signature G51 = (40, 48, 8, 8) := by
  simp only [signature, t2_51, t4_51, z_51, z2_51]

def f52 (b : C 2 × C 2) (a : C 8 × C 2) : C 8 × C 2 :=
  let aidx := cval a.1 * 2 + cval a.2
  let bidx := cval b.1 * 2 + cval b.2
  let v := (26609587081424714361758481387531264603374776432541838037705973643041335161360 >>> (4 * (bidx * 16 + aidx))) % 16
  (ccast (v / 2), ccast (v % 2))

def act52 : (C 2 × C 2) →* MulAut (C 8 × C 2) :=
  makeAction f52 (by decide) (by decide) (by decide)

abbrev G52 := SemidirectProduct (C 8 × C 2) (C 2 × C 2) act52

lemma card52 : Nat.card G52 = 64 := by
  rw [cardSemi]
  simp only [Nat.card_prod, cardC]

lemma t2_52 : tCount 2 G52 = 24 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma t4_52 : tCount 4 G52 = 48 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z_52 : zCount G52 = 2 := by
  rw [zCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z2_52 : zTwoCount G52 = 2 := by
  rw [zTwoCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma sig52 : signature G52 = (24, 48, 2, 2) := by
  simp only [signature, t2_52, t4_52, z_52, z2_52]

def f53 (b : C 2 × C 2) (a : C 8 × C 2) : C 8 × C 2 :=
  let aidx := cval a.1 * 2 + cval a.2
  let bidx := cval b.1 * 2 + cval b.2
  let v := (111432739852688246231312716193303244863506963218521566941758797473330731692560 >>> (4 * (bidx * 16 + aidx))) % 16
  (ccast (v / 2), ccast (v % 2))

def act53 : (C 2 × C 2) →* MulAut (C 8 × C 2) :=
  makeAction f53 (by decide) (by decide) (by decide)

abbrev G53 := SemidirectProduct (C 8 × C 2) (C 2 × C 2) act53

lemma card53 : Nat.card G53 = 64 := by
  rw [cardSemi]
  simp only [Nat.card_prod, cardC]

lemma t2_53 : tCount 2 G53 = 16 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma t4_53 : tCount 4 G53 = 32 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z_53 : zCount G53 = 4 := by
  rw [zCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z2_53 : zTwoCount G53 = 2 := by
  rw [zTwoCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma sig53 : signature G53 = (16, 32, 4, 2) := by
  simp only [signature, t2_53, t4_53, z_53, z2_53]

def f54 (b : C 2 × C 2) (a : C 8 × C 2) : C 8 × C 2 :=
  let aidx := cval a.1 * 2 + cval a.2
  let bidx := cval b.1 * 2 + cval b.2
  let v := (80887957108340628001419699298473966294977065294065434713398637546593934651920 >>> (4 * (bidx * 16 + aidx))) % 16
  (ccast (v / 2), ccast (v % 2))

def act54 : (C 2 × C 2) →* MulAut (C 8 × C 2) :=
  makeAction f54 (by decide) (by decide) (by decide)

abbrev G54 := SemidirectProduct (C 8 × C 2) (C 2 × C 2) act54

lemma card54 : Nat.card G54 = 64 := by
  rw [cardSemi]
  simp only [Nat.card_prod, cardC]

lemma t2_54 : tCount 2 G54 = 32 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma t4_54 : tCount 4 G54 = 48 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z_54 : zCount G54 = 2 := by
  rw [zCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z2_54 : zTwoCount G54 = 2 := by
  rw [zTwoCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma sig54 : signature G54 = (32, 48, 2, 2) := by
  simp only [signature, t2_54, t4_54, z_54, z2_54]

def f55 (b : C 2 × C 2) (a : C 8 × C 2) : C 8 × C 2 :=
  let aidx := cval a.1 * 2 + cval a.2
  let bidx := cval b.1 * 2 + cval b.2
  let v := (77495565880245311627151627350944602862379575649400603284551847549197683536400 >>> (4 * (bidx * 16 + aidx))) % 16
  (ccast (v / 2), ccast (v % 2))

def act55 : (C 2 × C 2) →* MulAut (C 8 × C 2) :=
  makeAction f55 (by decide) (by decide) (by decide)

abbrev G55 := SemidirectProduct (C 8 × C 2) (C 2 × C 2) act55

lemma card55 : Nat.card G55 = 64 := by
  rw [cardSemi]
  simp only [Nat.card_prod, cardC]

lemma t2_55 : tCount 2 G55 = 24 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma t4_55 : tCount 4 G55 = 48 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z_55 : zCount G55 = 4 := by
  rw [zCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z2_55 : zTwoCount G55 = 4 := by
  rw [zTwoCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma sig55 : signature G55 = (24, 48, 4, 4) := by
  simp only [signature, t2_55, t4_55, z_55, z2_55]

def f56 (b : C 2 × C 2) (a : C 8 × C 2) : C 8 × C 2 :=
  let aidx := cval a.1 * 2 + cval a.2
  let bidx := cval b.1 * 2 + cval b.2
  let v := (46977175442566181828800030920197755292409385742387545994574528717718704894480 >>> (4 * (bidx * 16 + aidx))) % 16
  (ccast (v / 2), ccast (v % 2))

def act56 : (C 2 × C 2) →* MulAut (C 8 × C 2) :=
  makeAction f56 (by decide) (by decide) (by decide)

abbrev G56 := SemidirectProduct (C 8 × C 2) (C 2 × C 2) act56

lemma card56 : Nat.card G56 = 64 := by
  rw [cardSemi]
  simp only [Nat.card_prod, cardC]

lemma t2_56 : tCount 2 G56 = 16 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma t4_56 : tCount 4 G56 = 32 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z_56 : zCount G56 = 8 := by
  rw [zCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z2_56 : zTwoCount G56 = 4 := by
  rw [zTwoCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma sig56 : signature G56 = (16, 32, 8, 4) := by
  simp only [signature, t2_56, t4_56, z_56, z2_56]

def f57 (b : C 2 × C 2) (a : C 8 × C 2) : C 8 × C 2 :=
  let aidx := cval a.1 * 2 + cval a.2
  let bidx := cval b.1 * 2 + cval b.2
  let v := (15980079849740609502202247051876207611511322372650150408335786714705308168720 >>> (4 * (bidx * 16 + aidx))) % 16
  (ccast (v / 2), ccast (v % 2))

def act57 : (C 2 × C 2) →* MulAut (C 8 × C 2) :=
  makeAction f57 (by decide) (by decide) (by decide)

abbrev G57 := SemidirectProduct (C 8 × C 2) (C 2 × C 2) act57

lemma card57 : Nat.card G57 = 64 := by
  rw [cardSemi]
  simp only [Nat.card_prod, cardC]

lemma t2_57 : tCount 2 G57 = 32 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma t4_57 : tCount 4 G57 = 48 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z_57 : zCount G57 = 4 := by
  rw [zCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z2_57 : zTwoCount G57 = 4 := by
  rw [zTwoCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma sig57 : signature G57 = (32, 48, 4, 4) := by
  simp only [signature, t2_57, t4_57, z_57, z2_57]

def f58 (b : C 2 × C 2) (a : C 8 × C 2) : C 8 × C 2 :=
  let aidx := cval a.1 * 2 + cval a.2
  let bidx := cval b.1 * 2 + cval b.2
  let v := (80887957108340627999763863307997994501765562295150189679332395026448861377040 >>> (4 * (bidx * 16 + aidx))) % 16
  (ccast (v / 2), ccast (v % 2))

def act58 : (C 2 × C 2) →* MulAut (C 8 × C 2) :=
  makeAction f58 (by decide) (by decide) (by decide)

abbrev G58 := SemidirectProduct (C 8 × C 2) (C 2 × C 2) act58

lemma card58 : Nat.card G58 = 64 := by
  rw [cardSemi]
  simp only [Nat.card_prod, cardC]

lemma t2_58 : tCount 2 G58 = 24 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma t4_58 : tCount 4 G58 = 48 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z_58 : zCount G58 = 4 := by
  rw [zCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z2_58 : zTwoCount G58 = 2 := by
  rw [zTwoCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma sig58 : signature G58 = (24, 48, 4, 2) := by
  simp only [signature, t2_58, t4_58, z_58, z2_58]

def f59 (b : C 4 × C 2) (a : C 2 × C 2 × C 2) : C 2 × C 2 × C 2 :=
  let aidx := cval a.1 * 4 + cval a.2.1 * 2 + cval a.2.2
  let bidx := cval b.1 * 2 + cval b.2
  let v := (5912113730845010545318329181243480548012725216509899228808 >>> (3 * (bidx * 8 + aidx))) % 8
  (ccast (v / 4), ccast (v / 2 % 2), ccast (v % 2))

def act59 : (C 4 × C 2) →* MulAut (C 2 × C 2 × C 2) :=
  makeAction f59 (by decide) (by decide) (by decide)

abbrev G59 := SemidirectProduct (C 2 × C 2 × C 2) (C 4 × C 2) act59

lemma card59 : Nat.card G59 = 64 := by
  rw [cardSemi]
  simp only [Nat.card_prod, cardC]

lemma t2_59 : tCount 2 G59 = 24 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma t4_59 : tCount 4 G59 = 64 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z_59 : zCount G59 = 4 := by
  rw [zCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z2_59 : zTwoCount G59 = 4 := by
  rw [zTwoCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma sig59 : signature G59 = (24, 64, 4, 4) := by
  simp only [signature, t2_59, t4_59, z_59, z2_59]

def f60 (b : C 4 × C 2) (a : C 2 × C 2 × C 2) : C 2 × C 2 × C 2 :=
  let aidx := cval a.1 * 4 + cval a.2.1 * 2 + cval a.2.2
  let bidx := cval b.1 * 2 + cval b.2
  let v := (6148997835526752973277652936038991202671519031178814998152 >>> (3 * (bidx * 8 + aidx))) % 8
  (ccast (v / 4), ccast (v / 2 % 2), ccast (v % 2))

def act60 : (C 4 × C 2) →* MulAut (C 2 × C 2 × C 2) :=
  makeAction f60 (by decide) (by decide) (by decide)

abbrev G60 := SemidirectProduct (C 2 × C 2 × C 2) (C 4 × C 2) act60

lemma card60 : Nat.card G60 = 64 := by
  rw [cardSemi]
  simp only [Nat.card_prod, cardC]

lemma t2_60 : tCount 2 G60 = 24 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma t4_60 : tCount 4 G60 = 64 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z_60 : zCount G60 = 16 := by
  rw [zCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z2_60 : zTwoCount G60 = 8 := by
  rw [zTwoCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma sig60 : signature G60 = (24, 64, 16, 8) := by
  simp only [signature, t2_60, t4_60, z_60, z2_60]

def f61 (b : C 4 × C 2) (a : C 2 × C 2 × C 2) : C 2 × C 2 × C 2 :=
  let aidx := cval a.1 * 4 + cval a.2.1 * 2 + cval a.2.2
  let bidx := cval b.1 * 2 + cval b.2
  let v := (2618990138113494647209480826829966874118989532298680649352 >>> (3 * (bidx * 8 + aidx))) % 8
  (ccast (v / 4), ccast (v / 2 % 2), ccast (v % 2))

def act61 : (C 4 × C 2) →* MulAut (C 2 × C 2 × C 2) :=
  makeAction f61 (by decide) (by decide) (by decide)

abbrev G61 := SemidirectProduct (C 2 × C 2 × C 2) (C 4 × C 2) act61

lemma card61 : Nat.card G61 = 64 := by
  rw [cardSemi]
  simp only [Nat.card_prod, cardC]

lemma t2_61 : tCount 2 G61 = 32 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma t4_61 : tCount 4 G61 = 64 := by
  simp only [tCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z_61 : zCount G61 = 16 := by
  rw [zCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma z2_61 : zTwoCount G61 = 16 := by
  rw [zTwoCount_formula]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma sig61 : signature G61 = (32, 64, 16, 16) := by
  simp only [signature, t2_61, t4_61, z_61, z2_61]

def grp (i : Fin 62) : FiniteGrp.{0} :=
  match i.val with
  | 0 => FiniteGrp.of G0
  | 1 => FiniteGrp.of G1
  | 2 => FiniteGrp.of G2
  | 3 => FiniteGrp.of G3
  | 4 => FiniteGrp.of G4
  | 5 => FiniteGrp.of G5
  | 6 => FiniteGrp.of G6
  | 7 => FiniteGrp.of G7
  | 8 => FiniteGrp.of G8
  | 9 => FiniteGrp.of G9
  | 10 => FiniteGrp.of G10
  | 11 => FiniteGrp.of G11
  | 12 => FiniteGrp.of G12
  | 13 => FiniteGrp.of G13
  | 14 => FiniteGrp.of G14
  | 15 => FiniteGrp.of G15
  | 16 => FiniteGrp.of G16
  | 17 => FiniteGrp.of G17
  | 18 => FiniteGrp.of G18
  | 19 => FiniteGrp.of G19
  | 20 => FiniteGrp.of G20
  | 21 => FiniteGrp.of G21
  | 22 => FiniteGrp.of G22
  | 23 => FiniteGrp.of G23
  | 24 => FiniteGrp.of G24
  | 25 => FiniteGrp.of G25
  | 26 => FiniteGrp.of G26
  | 27 => FiniteGrp.of G27
  | 28 => FiniteGrp.of G28
  | 29 => FiniteGrp.of G29
  | 30 => FiniteGrp.of G30
  | 31 => FiniteGrp.of G31
  | 32 => FiniteGrp.of G32
  | 33 => FiniteGrp.of G33
  | 34 => FiniteGrp.of G34
  | 35 => FiniteGrp.of G35
  | 36 => FiniteGrp.of G36
  | 37 => FiniteGrp.of G37
  | 38 => FiniteGrp.of G38
  | 39 => FiniteGrp.of G39
  | 40 => FiniteGrp.of G40
  | 41 => FiniteGrp.of G41
  | 42 => FiniteGrp.of G42
  | 43 => FiniteGrp.of G43
  | 44 => FiniteGrp.of G44
  | 45 => FiniteGrp.of G45
  | 46 => FiniteGrp.of G46
  | 47 => FiniteGrp.of G47
  | 48 => FiniteGrp.of G48
  | 49 => FiniteGrp.of G49
  | 50 => FiniteGrp.of G50
  | 51 => FiniteGrp.of G51
  | 52 => FiniteGrp.of G52
  | 53 => FiniteGrp.of G53
  | 54 => FiniteGrp.of G54
  | 55 => FiniteGrp.of G55
  | 56 => FiniteGrp.of G56
  | 57 => FiniteGrp.of G57
  | 58 => FiniteGrp.of G58
  | 59 => FiniteGrp.of G59
  | 60 => FiniteGrp.of G60
  | 61 => FiniteGrp.of G61
  | _ => FiniteGrp.of G0

def sigs (i : Fin 62) : ℕ × ℕ × ℕ × ℕ :=
  match i.val with
  | 0 => (4, 16, 64, 4)
  | 1 => (4, 16, 8, 4)
  | 2 => (4, 16, 16, 4)
  | 3 => (4, 24, 2, 2)
  | 4 => (4, 16, 4, 2)
  | 5 => (4, 40, 4, 4)
  | 6 => (4, 8, 64, 4)
  | 7 => (8, 32, 16, 4)
  | 8 => (8, 32, 4, 4)
  | 9 => (12, 48, 8, 4)
  | 10 => (20, 48, 8, 4)
  | 11 => (8, 48, 8, 8)
  | 12 => (8, 48, 4, 4)
  | 13 => (20, 48, 4, 4)
  | 14 => (12, 48, 4, 4)
  | 15 => (8, 16, 16, 4)
  | 16 => (8, 64, 64, 8)
  | 17 => (8, 64, 16, 8)
  | 18 => (8, 32, 16, 8)
  | 19 => (8, 48, 8, 4)
  | 20 => (12, 64, 2, 2)
  | 21 => (20, 64, 2, 2)
  | 22 => (8, 48, 4, 2)
  | 23 => (8, 64, 8, 8)
  | 24 => (8, 32, 4, 2)
  | 25 => (20, 40, 4, 4)
  | 26 => (36, 40, 4, 4)
  | 27 => (28, 40, 2, 2)
  | 28 => (8, 32, 64, 8)
  | 29 => (8, 16, 64, 8)
  | 30 => (16, 32, 4, 4)
  | 31 => (16, 64, 16, 4)
  | 32 => (16, 64, 4, 4)
  | 33 => (16, 64, 16, 16)
  | 34 => (16, 64, 8, 8)
  | 35 => (16, 64, 16, 8)
  | 36 => (16, 64, 64, 16)
  | 37 => (12, 32, 16, 4)
  | 38 => (16, 32, 16, 8)
  | 39 => (16, 32, 64, 16)
  | 40 => (12, 48, 2, 2)
  | 41 => (16, 64, 4, 2)
  | 42 => (16, 48, 8, 4)
  | 43 => (28, 48, 2, 2)
  | 44 => (20, 48, 2, 2)
  | 45 => (16, 48, 4, 2)
  | 46 => (24, 64, 8, 8)
  | 47 => (40, 64, 8, 8)
  | 48 => (16, 32, 16, 4)
  | 49 => (24, 48, 8, 8)
  | 50 => (24, 48, 8, 4)
  | 51 => (40, 48, 8, 8)
  | 52 => (24, 48, 2, 2)
  | 53 => (16, 32, 4, 2)
  | 54 => (32, 48, 2, 2)
  | 55 => (24, 48, 4, 4)
  | 56 => (16, 32, 8, 4)
  | 57 => (32, 48, 4, 4)
  | 58 => (24, 48, 4, 2)
  | 59 => (24, 64, 4, 4)
  | 60 => (24, 64, 16, 8)
  | 61 => (32, 64, 16, 16)
  | _ => (4, 16, 64, 4)

lemma sig_grp (i : Fin 62) : signature ↥(grp i) = sigs i := by
  fin_cases i
  · exact sig0
  · exact sig1
  · exact sig2
  · exact sig3
  · exact sig4
  · exact sig5
  · exact sig6
  · exact sig7
  · exact sig8
  · exact sig9
  · exact sig10
  · exact sig11
  · exact sig12
  · exact sig13
  · exact sig14
  · exact sig15
  · exact sig16
  · exact sig17
  · exact sig18
  · exact sig19
  · exact sig20
  · exact sig21
  · exact sig22
  · exact sig23
  · exact sig24
  · exact sig25
  · exact sig26
  · exact sig27
  · exact sig28
  · exact sig29
  · exact sig30
  · exact sig31
  · exact sig32
  · exact sig33
  · exact sig34
  · exact sig35
  · exact sig36
  · exact sig37
  · exact sig38
  · exact sig39
  · exact sig40
  · exact sig41
  · exact sig42
  · exact sig43
  · exact sig44
  · exact sig45
  · exact sig46
  · exact sig47
  · exact sig48
  · exact sig49
  · exact sig50
  · exact sig51
  · exact sig52
  · exact sig53
  · exact sig54
  · exact sig55
  · exact sig56
  · exact sig57
  · exact sig58
  · exact sig59
  · exact sig60
  · exact sig61

lemma card_grp (i : Fin 62) : Nat.card ↥(grp i) = 64 := by
  fin_cases i
  · exact card0
  · exact card1
  · exact card2
  · exact card3
  · exact card4
  · exact card5
  · exact card6
  · exact card7
  · exact card8
  · exact card9
  · exact card10
  · exact card11
  · exact card12
  · exact card13
  · exact card14
  · exact card15
  · exact card16
  · exact card17
  · exact card18
  · exact card19
  · exact card20
  · exact card21
  · exact card22
  · exact card23
  · exact card24
  · exact card25
  · exact card26
  · exact card27
  · exact card28
  · exact card29
  · exact card30
  · exact card31
  · exact card32
  · exact card33
  · exact card34
  · exact card35
  · exact card36
  · exact card37
  · exact card38
  · exact card39
  · exact card40
  · exact card41
  · exact card42
  · exact card43
  · exact card44
  · exact card45
  · exact card46
  · exact card47
  · exact card48
  · exact card49
  · exact card50
  · exact card51
  · exact card52
  · exact card53
  · exact card54
  · exact card55
  · exact card56
  · exact card57
  · exact card58
  · exact card59
  · exact card60
  · exact card61

lemma sigs_inj : Function.Injective sigs := by
  decide

end OMA.AuxStep

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_R1_H2_R1_H1_R1_H3_R1.H2 := by
  unfold OMA.R_Erdos1160_erdos_1160_R1_H2_R1_H1_R1_H3_R1.H2
  classical
  let q : Fin 62 → Quotient (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) :=
    fun i => Quotient.mk _ (OMA.AuxStep.grp i)
  have hinj : Function.Injective q := by
    intro i j hij
    have hiso : Nonempty (OMA.AuxStep.grp i ≅ OMA.AuxStep.grp j) := Quotient.exact hij
    obtain ⟨iso⟩ := hiso
    obtain ⟨e⟩ := OMA.R_Erdos1160_erdos_1160_R1.mulEquiv_of_finiteGrp_iso iso
    have hs : OMA.AuxStep.sigs i = OMA.AuxStep.sigs j := by
      rw [← OMA.AuxStep.sig_grp i, ← OMA.AuxStep.sig_grp j]
      exact OMA.AuxStep.signature_eq e
    exact OMA.AuxStep.sigs_inj hs
  have hsub : Set.range q ⊆
      Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
        {G : FiniteGrp.{0} | Nat.card G = 64} := by
    rintro _ ⟨i, rfl⟩
    exact ⟨OMA.AuxStep.grp i, OMA.AuxStep.card_grp i, rfl⟩
  have hncard : (Set.range q).ncard = 62 := by
    rw [Set.ncard_range_of_injective hinj]
    simp
  rw [← hncard]
  exact Set.ncard_le_ncard hsub (OMA.R_Erdos1160_erdos_1160_R1.finite_groups_of_order 64)
