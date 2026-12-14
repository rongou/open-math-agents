import Mathlib.Algebra.Group.Defs

/-
Formalization of MathOverflow 311144: Derived functors and derivatives.

We formalize the two complementary mathematical answers to the analogy between
derived functors and derivatives in abelian categories (instantiated concretely
on abelian groups):

1. Abelian Functor Calculus (Eilenberg-MacLane / Johnson-McCarthy):
   For arbitrary (not necessarily additive) contravariant functors F on AbGrp,
   the first cross-effect cr1 F and directional derivative D1 F(A; V) govern
   failure of constancy and additivity:
   - First-order Taylor splitting: F(A) ≃ F(0) × cr1 F(A).
   - Constancy characterization: F is constant iff cr1 F vanishes identically.
   - Directional derivative splitting: D1 F(A; V) ≃ cr1 F(V) × cr2 F(A, V).
   - Linearity characterization: a reduced functor F is additive iff cr2 F = 0.
   - Degree hierarchy benchmarks: constant functors (deg 0), linear dual
     Hom(-, ℤ) (deg 1), and bilinear forms Bilin(-, -; ℤ) (strictly deg 2,
     with nonzero cr2 and identically vanishing cr3).

2. Cohomological delta-functors, critical (acyclic) objects, and infinitesimal
   neighborhoods:
   For any cohomological delta-functor T = (T^n, delta^n) on AbGrp:
   - Exactness obstruction: T^0 is exact on 0 -> A -> B -> C -> 0 iff delta^0 = 0.
   - Critical (acyclic) objects: if T^1(A) = 0, then T^0 is exact on every
     short exact sequence starting at A.
   - Infinitesimal neighborhoods (effaceability): for 0 -> A -> I -> Q -> 0
     with T^1(I) = 0, delta^0 : T^0(Q) -> T^1(A) is surjective with kernel
     im(T^0(I) -> T^0(Q)), recovering T^1(A) as the exact cokernel obstruction.
   - Dimension shifting: for n >= 1, if T^n(I) = 0 and T^(n+1)(I) = 0, then
     delta^n : T^n(Q) -> T^(n+1)(A) is bijective.

3. Concrete realization:
   We realize T^0(A) = A[2] = Hom(ℤ/2ℤ, A) and T^1(A) = A/2A = Ext^1(ℤ/2ℤ, A)
   as a cohomological delta-functor on AbGrp, prove non-exactness on
   0 -> ℤ ->(·2) ℤ -> ℤ/2ℤ -> 0 via nonzero delta^0, and exhibit ℤ/3ℤ as a
   nontrivial critical (acyclic) object.
-/

namespace OMA.S_mo_311144

/-- A concrete abelian group in Type 0. -/
structure AbGrp where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  neg_add_cancel : ∀ a, add (neg a) a = zero

/-- Group homomorphism between abelian groups. -/
structure AbHom (A B : AbGrp) where
  toFun : A.Carrier → B.Carrier
  map_add : ∀ x y, toFun (A.add x y) = B.add (toFun x) (toFun y)

/-- Identity homomorphism. -/
def AbHom.id (A : AbGrp) : AbHom A A where
  toFun a := a
  map_add _ _ := rfl

/-- Composition of homomorphisms. -/
def AbHom.comp {A B C : AbGrp} (g : AbHom B C) (f : AbHom A B) : AbHom A C where
  toFun a := g.toFun (f.toFun a)
  map_add x y := by
    rw [f.map_add, g.map_add]

/-- Zero homomorphism. -/
def AbHom.zero (A B : AbGrp) : AbHom A B where
  toFun _ := B.zero
  map_add _ _ := (B.zero_add B.zero).symm

/-- Pointwise sum of homomorphisms. -/
def AbHom.add {A B : AbGrp} (f g : AbHom A B) : AbHom A B where
  toFun a := B.add (f.toFun a) (g.toFun a)
  map_add x y := by
    rw [f.map_add, g.map_add]
    rw [B.add_assoc, B.add_assoc]
    congr 1
    rw [← B.add_assoc (f.toFun y), B.add_comm (f.toFun y) (g.toFun x), B.add_assoc]

/-- Isomorphism of abelian groups. -/
structure AbIso (A B : AbGrp) where
  toHom : AbHom A B
  invHom : AbHom B A
  left_inv : ∀ a, invHom.toFun (toHom.toFun a) = a
  right_inv : ∀ b, toHom.toFun (invHom.toFun b) = b

/-- Triviality predicate for an abelian group. -/
def IsTrivialAb (A : AbGrp) : Prop :=
  ∀ a : A.Carrier, a = A.zero

/-- Nontriviality predicate for an abelian group. -/
def IsNontrivialAb (A : AbGrp) : Prop :=
  ∃ a : A.Carrier, a ≠ A.zero

/-- The zero abelian group. -/
def zeroGrp : AbGrp where
  Carrier := PUnit
  zero := PUnit.unit
  add _ _ := PUnit.unit
  neg _ := PUnit.unit
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_comm _ _ := rfl
  neg_add_cancel _ := rfl

/-- Direct sum (biproduct) of two abelian groups. -/
def biproduct (A B : AbGrp) : AbGrp where
  Carrier := A.Carrier × B.Carrier
  zero := (A.zero, B.zero)
  add x y := (A.add x.1 y.1, B.add x.2 y.2)
  neg x := (A.neg x.1, B.neg x.2)
  add_assoc x y z := Prod.ext (A.add_assoc x.1 y.1 z.1) (B.add_assoc x.2 y.2 z.2)
  zero_add x := Prod.ext (A.zero_add x.1) (B.zero_add x.2)
  add_comm x y := Prod.ext (A.add_comm x.1 y.1) (B.add_comm x.2 y.2)
  neg_add_cancel x := Prod.ext (A.neg_add_cancel x.1) (B.neg_add_cancel x.2)

/-- First inclusion into a biproduct. -/
def biproductInl (A B : AbGrp) : AbHom A (biproduct A B) where
  toFun a := (a, B.zero)
  map_add _ _ := Prod.ext rfl (B.zero_add B.zero).symm

/-- Second inclusion into a biproduct. -/
def biproductInr (A B : AbGrp) : AbHom B (biproduct A B) where
  toFun b := (A.zero, b)
  map_add _ _ := Prod.ext (A.zero_add A.zero).symm rfl

/-- Kernel of a homomorphism as an abelian group. -/
def kerSubgrp {A B : AbGrp} (f : AbHom A B) : AbGrp where
  Carrier := { a : A.Carrier // f.toFun a = B.zero }
  zero := ⟨A.zero, by
    have h : B.add (f.toFun A.zero) (f.toFun A.zero) = f.toFun A.zero := by
      rw [← f.map_add, A.zero_add]
    have h2 := congrArg (B.add (B.neg (f.toFun A.zero))) h
    rw [← B.add_assoc, B.neg_add_cancel, B.zero_add] at h2
    exact h2⟩
  add x y := ⟨A.add x.1 y.1, by rw [f.map_add, x.2, y.2, B.zero_add]⟩
  neg x := ⟨A.neg x.1, by
    have h0 : f.toFun A.zero = B.zero := by
      have h : B.add (f.toFun A.zero) (f.toFun A.zero) = f.toFun A.zero := by
        rw [← f.map_add, A.zero_add]
      have h2 := congrArg (B.add (B.neg (f.toFun A.zero))) h
      rw [← B.add_assoc, B.neg_add_cancel, B.zero_add] at h2
      exact h2
    have h1 : B.add (f.toFun (A.neg x.1)) (f.toFun x.1) = B.zero := by
      rw [← f.map_add, A.neg_add_cancel, h0]
    rw [x.2, B.add_comm, B.zero_add] at h1
    exact h1⟩
  add_assoc x y z := Subtype.ext (A.add_assoc x.1 y.1 z.1)
  zero_add x := Subtype.ext (A.zero_add x.1)
  add_comm x y := Subtype.ext (A.add_comm x.1 y.1)
  neg_add_cancel x := Subtype.ext (A.neg_add_cancel x.1)

/-- Intersection of two kernels as an abelian group. -/
def interKerSubgrp {A B C : AbGrp} (f : AbHom A B) (g : AbHom A C) : AbGrp where
  Carrier := { a : A.Carrier // f.toFun a = B.zero ∧ g.toFun a = C.zero }
  zero := ⟨A.zero, (kerSubgrp f).zero.2, (kerSubgrp g).zero.2⟩
  add x y := ⟨A.add x.1 y.1,
    by rw [f.map_add, x.2.1, y.2.1, B.zero_add],
    by rw [g.map_add, x.2.2, y.2.2, C.zero_add]⟩
  neg x := ⟨A.neg x.1,
    ((kerSubgrp f).neg ⟨x.1, x.2.1⟩).2,
    ((kerSubgrp g).neg ⟨x.1, x.2.2⟩).2⟩
  add_assoc x y z := Subtype.ext (A.add_assoc x.1 y.1 z.1)
  zero_add x := Subtype.ext (A.zero_add x.1)
  add_comm x y := Subtype.ext (A.add_comm x.1 y.1)
  neg_add_cancel x := Subtype.ext (A.neg_add_cancel x.1)

/-- Intersection of three kernels as an abelian group. -/
def tripleInterKerSubgrp {A B C D : AbGrp}
    (f : AbHom A B) (g : AbHom A C) (h : AbHom A D) : AbGrp where
  Carrier := { a : A.Carrier // f.toFun a = B.zero ∧ g.toFun a = C.zero ∧ h.toFun a = D.zero }
  zero := ⟨A.zero, (kerSubgrp f).zero.2, (kerSubgrp g).zero.2, (kerSubgrp h).zero.2⟩
  add x y := ⟨A.add x.1 y.1,
    by rw [f.map_add, x.2.1, y.2.1, B.zero_add],
    by rw [g.map_add, x.2.2.1, y.2.2.1, C.zero_add],
    by rw [h.map_add, x.2.2.2, y.2.2.2, D.zero_add]⟩
  neg x := ⟨A.neg x.1,
    ((kerSubgrp f).neg ⟨x.1, x.2.1⟩).2,
    ((kerSubgrp g).neg ⟨x.1, x.2.2.1⟩).2,
    ((kerSubgrp h).neg ⟨x.1, x.2.2.2⟩).2⟩
  add_assoc x y z := Subtype.ext (A.add_assoc x.1 y.1 z.1)
  zero_add x := Subtype.ext (A.zero_add x.1)
  add_comm x y := Subtype.ext (A.add_comm x.1 y.1)
  neg_add_cancel x := Subtype.ext (A.neg_add_cancel x.1)

/-- Standard abelian group of integers `ℤ`. -/
def intGrp : AbGrp where
  Carrier := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_comm := Int.add_comm
  neg_add_cancel := Int.add_left_neg

/-- Cyclic group `ℤ/2ℤ`. -/
def zmod2Grp : AbGrp where
  Carrier := Bool
  zero := false
  add := xor
  neg b := b
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_add a := by cases a <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  neg_add_cancel a := by cases a <;> rfl

/-- Cyclic group `ℤ/3ℤ`. -/
def zmod3Grp : AbGrp where
  Carrier := Fin 3
  zero := ⟨0, by decide⟩
  add x y := ⟨(x.val + y.val) % 3, Nat.mod_lt _ (by decide)⟩
  neg x := ⟨(3 - x.val) % 3, Nat.mod_lt _ (by decide)⟩
  add_assoc x y z := by
    rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩; rcases z with ⟨z, hz⟩
    apply Fin.ext
    change ((x + y) % 3 + z) % 3 = (x + (y + z) % 3) % 3
    omega
  zero_add x := by
    rcases x with ⟨x, hx⟩
    apply Fin.ext
    change (0 + x) % 3 = x
    omega
  add_comm x y := by
    rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩
    apply Fin.ext
    change (x + y) % 3 = (y + x) % 3
    omega
  neg_add_cancel x := by
    rcases x with ⟨x, hx⟩
    apply Fin.ext
    change ((3 - x) % 3 + x) % 3 = 0
    omega

/-! ### Part 1: Abelian Functor Calculus (Cross-Effects and Directional Derivatives) -/

/-- A contravariant functor `AbGrpᵒᵖ → AbGrp`, not assumed additive. -/
structure ContraAbFunctor where
  obj : AbGrp → AbGrp
  map : ∀ {A B : AbGrp}, AbHom A B → AbHom (obj B) (obj A)
  map_id : ∀ A, map (AbHom.id A) = AbHom.id (obj A)
  map_comp : ∀ {A B C : AbGrp} (g : AbHom B C) (f : AbHom A B),
    map (AbHom.comp g f) = AbHom.comp (map f) (map g)

/-- First cross-effect `cr₁ F(A) = ker(F(A) → F(0))`, measuring failure of constancy. -/
def cr1 (F : ContraAbFunctor) (A : AbGrp) : AbGrp :=
  kerSubgrp (F.map (AbHom.zero zeroGrp A))

/-- Directional derivative `D₁ F(A; V) = ker(F(A ⊕ V) → F(A))` along `V`. -/
def dirDeriv (F : ContraAbFunctor) (A V : AbGrp) : AbGrp :=
  kerSubgrp (F.map (biproductInl A V))

/-- Second cross-effect `cr₂ F(A, B) = ker(F(A ⊕ B) → F(A)) ∩ ker(F(A ⊕ B) → F(B))`. -/
def cr2 (F : ContraAbFunctor) (A B : AbGrp) : AbGrp :=
  interKerSubgrp (F.map (biproductInl A B)) (F.map (biproductInr A B))

/-- Inclusion `A ⊕ B → (A ⊕ B) ⊕ C`. -/
def tripleIncAB (A B C : AbGrp) : AbHom (biproduct A B) (biproduct (biproduct A B) C) :=
  biproductInl (biproduct A B) C

/-- Inclusion `A ⊕ C → (A ⊕ B) ⊕ C`. -/
def tripleIncAC (A B C : AbGrp) : AbHom (biproduct A C) (biproduct (biproduct A B) C) where
  toFun x := ((x.1, B.zero), x.2)
  map_add _ _ := Prod.ext (Prod.ext rfl (B.zero_add B.zero).symm) rfl

/-- Inclusion `B ⊕ C → (A ⊕ B) ⊕ C`. -/
def tripleIncBC (A B C : AbGrp) : AbHom (biproduct B C) (biproduct (biproduct A B) C) where
  toFun x := ((A.zero, x.1), x.2)
  map_add _ _ := Prod.ext (Prod.ext (A.zero_add A.zero).symm rfl) rfl

/-- Third cross-effect `cr₃ F(A, B, C)` inside `F((A ⊕ B) ⊕ C)`. -/
def cr3 (F : ContraAbFunctor) (A B C : AbGrp) : AbGrp :=
  tripleInterKerSubgrp
    (F.map (tripleIncAB A B C))
    (F.map (tripleIncAC A B C))
    (F.map (tripleIncBC A B C))

/-- A contravariant functor is constant if every morphism factors through `F(0)`. -/
def IsConstantContra (F : ContraAbFunctor) : Prop :=
  ∀ {A B : AbGrp} (f : AbHom A B),
    F.map f = AbHom.comp (F.map (AbHom.zero A zeroGrp)) (F.map (AbHom.zero zeroGrp B))

/-- A contravariant functor is reduced if `F(0) = 0`. -/
def IsReducedContra (F : ContraAbFunctor) : Prop :=
  IsTrivialAb (F.obj zeroGrp)

/-- A contravariant functor is additive (degree ≤ 1) if `F(f + g) = F(f) + F(g)`. -/
def IsAdditiveContra (F : ContraAbFunctor) : Prop :=
  ∀ {A B : AbGrp} (f g : AbHom A B), F.map (AbHom.add f g) = AbHom.add (F.map f) (F.map g)

/-- Degree-0 benchmark: constant functor with value `K`. -/
def constContra (K : AbGrp) : ContraAbFunctor where
  obj _ := K
  map _ := AbHom.id K
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Group of homomorphisms `Hom(A, ℤ)`. -/
def dualIntGrp (A : AbGrp) : AbGrp where
  Carrier := AbHom A intGrp
  zero := AbHom.zero A intGrp
  add := AbHom.add
  neg f := { toFun := fun a => Int.neg (f.toFun a)
             map_add := fun x y => by
               rw [f.map_add]
               let fx : Int := f.toFun x
               let fy : Int := f.toFun y
               change -(fx + fy) = -fx + -fy
               omega }
  add_assoc f g h := by
    cases f; cases g; cases h
    simp only [AbHom.add, intGrp]
    congr 1; funext a; exact Int.add_assoc _ _ _
  zero_add f := by
    cases f
    simp only [AbHom.add, AbHom.zero, intGrp]
    congr 1; funext a; exact Int.zero_add _
  add_comm f g := by
    cases f; cases g
    simp only [AbHom.add, intGrp]
    congr 1; funext a; exact Int.add_comm _ _
  neg_add_cancel f := by
    cases f
    simp only [AbHom.add, AbHom.zero, intGrp]
    congr 1; funext a; exact Int.add_left_neg _

/-- Degree-1 benchmark: linear dual functor `A ↦ Hom(A, ℤ)`. -/
def dualIntFunctor : ContraAbFunctor where
  obj := dualIntGrp
  map f := { toFun := fun φ => AbHom.comp φ f
             map_add := fun _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Bilinear forms `A × A → ℤ`. -/
structure BilinInt (A : AbGrp) where
  eval : A.Carrier → A.Carrier → Int
  add_left : ∀ x y z, eval (A.add x y) z = eval x z + eval y z
  add_right : ∀ x y z, eval x (A.add y z) = eval x y + eval x z

/-- Abelian group of bilinear forms `Bilin(A, A; ℤ)`. -/
def bilinIntGrp (A : AbGrp) : AbGrp where
  Carrier := BilinInt A
  zero := { eval := fun _ _ => 0
            add_left := fun _ _ _ => rfl
            add_right := fun _ _ _ => rfl }
  add β γ := { eval := fun x y => β.eval x y + γ.eval x y
               add_left := fun x y z => by rw [β.add_left, γ.add_left]; omega
               add_right := fun x y z => by rw [β.add_right, γ.add_right]; omega }
  neg β := { eval := fun x y => -β.eval x y
             add_left := fun x y z => by rw [β.add_left]; omega
             add_right := fun x y z => by rw [β.add_right]; omega }
  add_assoc β γ δ := by
    cases β; cases γ; cases δ
    congr; funext x y; exact Int.add_assoc _ _ _
  zero_add β := by
    cases β
    congr; funext x y; exact Int.zero_add _
  add_comm β γ := by
    cases β; cases γ
    congr; funext x y; exact Int.add_comm _ _
  neg_add_cancel β := by
    cases β
    congr; funext x y; exact Int.add_left_neg _

/-- Degree-2 benchmark: quadratic bilinear-form functor `A ↦ Bilin(A, A; ℤ)`. -/
def bilinIntFunctor : ContraAbFunctor where
  obj := bilinIntGrp
  map f :=
    { toFun := fun β =>
        { eval := fun x y => β.eval (f.toFun x) (f.toFun y)
          add_left := fun x y z => by rw [f.map_add, β.add_left]
          add_right := fun x y z => by rw [f.map_add, β.add_right] }
      map_add := fun _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-! ### Part 2: Cohomological delta-Functors, Acyclic Critical Objects, and Neighborhoods -/

/-- A covariant additive functor `AbGrp → AbGrp`. -/
structure AddFunctor where
  obj : AbGrp → AbGrp
  map : ∀ {A B : AbGrp}, AbHom A B → AbHom (obj A) (obj B)
  map_id : ∀ A, map (AbHom.id A) = AbHom.id (obj A)
  map_comp : ∀ {A B C : AbGrp} (g : AbHom B C) (f : AbHom A B),
    map (AbHom.comp g f) = AbHom.comp (map g) (map f)
  map_add_hom : ∀ {A B : AbGrp} (f g : AbHom A B),
    map (AbHom.add f g) = AbHom.add (map f) (map g)

/-- A short exact sequence `0 → A → B → C → 0` of abelian groups. -/
structure ShortExactSeq (A B C : AbGrp) where
  i : AbHom A B
  p : AbHom B C
  i_inj : ∀ a₁ a₂, i.toFun a₁ = i.toFun a₂ → a₁ = a₂
  p_surj : ∀ c, ∃ b, p.toFun b = c
  exact : ∀ b, p.toFun b = C.zero ↔ ∃ a, i.toFun a = b

/-- A cohomological delta-functor `T = (Tⁿ, δⁿ)` on `AbGrp`. -/
structure DeltaFunctor where
  obj : Nat → AddFunctor
  delta : ∀ (n : Nat) {A B C : AbGrp},
    ShortExactSeq A B C → AbHom ((obj n).obj C) ((obj (n + 1)).obj A)
  left_exact_zero : ∀ {A B C : AbGrp} (ses : ShortExactSeq A B C) a₁ a₂,
    ((obj 0).map ses.i).toFun a₁ = ((obj 0).map ses.i).toFun a₂ → a₁ = a₂
  exact_mid : ∀ (n : Nat) {A B C : AbGrp} (ses : ShortExactSeq A B C) b,
    ((obj n).map ses.p).toFun b = ((obj n).obj C).zero ↔
      ∃ a, ((obj n).map ses.i).toFun a = b
  exact_right : ∀ (n : Nat) {A B C : AbGrp} (ses : ShortExactSeq A B C) c,
    (delta n ses).toFun c = ((obj (n + 1)).obj A).zero ↔
      ∃ b, ((obj n).map ses.p).toFun b = c
  exact_left : ∀ (n : Nat) {A B C : AbGrp} (ses : ShortExactSeq A B C) a,
    ((obj (n + 1)).map ses.i).toFun a = ((obj (n + 1)).obj B).zero ↔
      ∃ c, (delta n ses).toFun c = a

/-! ### Part 3: Concrete Realization `Hom(ℤ/2ℤ, -) = (-)[2]` and `Ext¹(ℤ/2ℤ, -) = (-)/2(-)` -/

/-- The 2-torsion subgroup `A[2] = {a ∈ A | a + a = 0}`. -/
def twoTorsionGrp (A : AbGrp) : AbGrp :=
  kerSubgrp (AbHom.add (AbHom.id A) (AbHom.id A))

/-- Equivalence relation `x ~ y ↔ ∃ z, x - y = z + z` for `A / 2A`. -/
def modTwoRel (A : AbGrp) (x y : A.Carrier) : Prop :=
  ∃ z : A.Carrier, A.add x (A.neg y) = A.add z z

/-- The quotient group `A / 2A` constructed directly via `Quot`. -/
def modTwoSetoid (A : AbGrp) : Setoid A.Carrier where
  r := modTwoRel A
  iseqv :=
    { refl := fun x => ⟨A.zero, by
        rw [A.add_comm, A.neg_add_cancel, A.zero_add]⟩
      symm := fun {x y} ⟨z, hz⟩ => ⟨A.neg z, by
        have hneg : A.neg (A.add x (A.neg y)) = A.add y (A.neg x) := by
          have h1 : A.add (A.add y (A.neg x)) (A.add x (A.neg y)) = A.zero := by
            rw [A.add_assoc, ← A.add_assoc (A.neg x), A.neg_add_cancel, A.zero_add,
                A.add_comm y, A.neg_add_cancel]
          have h2 := congrArg (fun u => A.add u (A.neg (A.add x (A.neg y)))) h1
          rw [A.add_assoc, A.add_comm (A.add x (A.neg y)), A.neg_add_cancel,
              A.add_comm _ A.zero, A.zero_add, A.zero_add] at h2
          exact h2.symm
        have hnegz : A.neg (A.add z z) = A.add (A.neg z) (A.neg z) := by
          have h1 : A.add (A.add (A.neg z) (A.neg z)) (A.add z z) = A.zero := by
            rw [A.add_assoc, ← A.add_assoc (A.neg z) z, A.neg_add_cancel, A.zero_add,
                A.neg_add_cancel]
          have h2 := congrArg (fun u => A.add u (A.neg (A.add z z))) h1
          rw [A.add_assoc, A.add_comm (A.add z z), A.neg_add_cancel,
              A.add_comm _ A.zero, A.zero_add, A.zero_add] at h2
          exact h2.symm
        rw [← hneg, hz, hnegz]⟩
      trans := fun {x y w} ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ => ⟨A.add z₁ z₂, by
        have hsum : A.add (A.add x (A.neg y)) (A.add y (A.neg w)) = A.add x (A.neg w) := by
          rw [A.add_assoc, ← A.add_assoc (A.neg y) y, A.neg_add_cancel, A.zero_add]
        rw [← hsum, hz₁, hz₂]
        rw [A.add_assoc, A.add_assoc]
        congr 1
        rw [← A.add_assoc z₁ z₂, A.add_comm z₁ z₂, A.add_assoc, A.add_comm z₁ z₂]⟩ }

/-- Helper: `A / 2A` as an `AbGrp`. -/
def modTwoGrp (A : AbGrp) : AbGrp where
  Carrier := Quotient (modTwoSetoid A)
  zero := Quotient.mk (modTwoSetoid A) A.zero
  add := Quotient.lift₂
    (fun x y => Quotient.mk (modTwoSetoid A) (A.add x y))
    (fun x₁ y₁ x₂ y₂ ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ => Quotient.sound ⟨A.add z₁ z₂, by
      have hneg : A.neg (A.add x₂ y₂) = A.add (A.neg x₂) (A.neg y₂) := by
        have h1 : A.add (A.add (A.neg x₂) (A.neg y₂)) (A.add x₂ y₂) = A.zero := by
          rw [A.add_assoc, ← A.add_assoc (A.neg y₂) x₂, A.add_comm (A.neg y₂) x₂,
              A.add_assoc x₂ (A.neg y₂) y₂, A.neg_add_cancel, A.add_comm _ A.zero, A.zero_add, A.neg_add_cancel]
        have h2 := congrArg (fun u => A.add u (A.neg (A.add x₂ y₂))) h1
        rw [A.add_assoc, A.add_comm (A.add x₂ y₂), A.neg_add_cancel,
            A.add_comm _ A.zero, A.zero_add, A.zero_add] at h2
        exact h2.symm
      rw [hneg]
      have hrearr : A.add (A.add x₁ y₁) (A.add (A.neg x₂) (A.neg y₂)) =
          A.add (A.add x₁ (A.neg x₂)) (A.add y₁ (A.neg y₂)) := by
        rw [A.add_assoc, A.add_assoc]
        congr 1
        rw [← A.add_assoc y₁, A.add_comm y₁ (A.neg x₂), A.add_assoc]
      rw [hrearr, hz₁, hz₂, A.add_assoc, A.add_assoc]
      congr 1
      rw [← A.add_assoc z₁ z₂, A.add_comm z₁ z₂, A.add_assoc, A.add_comm z₁ z₂]⟩)
  neg := Quotient.lift
    (fun x => Quotient.mk (modTwoSetoid A) (A.neg x))
    (fun x y ⟨z, hz⟩ => Quotient.sound ⟨A.neg z, by
      have hnn : A.neg (A.neg y) = y := by
        have h1 := A.neg_add_cancel (A.neg y)
        have h2 := congrArg (fun u => A.add u y) h1
        rw [A.add_assoc, A.neg_add_cancel, A.add_comm _ A.zero, A.zero_add, A.zero_add] at h2
        exact h2
      have hneg : A.neg (A.add x (A.neg y)) = A.add (A.neg x) y := by
        have h1 : A.add (A.add (A.neg x) y) (A.add x (A.neg y)) = A.zero := by
          rw [A.add_assoc, ← A.add_assoc y x, A.add_comm y x, A.add_assoc x y,
              A.add_comm y (A.neg y), A.neg_add_cancel, A.add_comm _ A.zero, A.zero_add, A.neg_add_cancel]
        have h2 := congrArg (fun u => A.add u (A.neg (A.add x (A.neg y)))) h1
        rw [A.add_assoc, A.add_comm (A.add x (A.neg y)), A.neg_add_cancel,
            A.add_comm _ A.zero, A.zero_add, A.zero_add] at h2
        exact h2.symm
      have hnegz : A.neg (A.add z z) = A.add (A.neg z) (A.neg z) := by
        have h1 : A.add (A.add (A.neg z) (A.neg z)) (A.add z z) = A.zero := by
          rw [A.add_assoc, ← A.add_assoc (A.neg z) z, A.neg_add_cancel, A.zero_add,
              A.neg_add_cancel]
        have h2 := congrArg (fun u => A.add u (A.neg (A.add z z))) h1
        rw [A.add_assoc, A.add_comm (A.add z z), A.neg_add_cancel,
            A.add_comm _ A.zero, A.zero_add, A.zero_add] at h2
        exact h2.symm
      rw [hnn, ← hneg, hz, hnegz]⟩)
  add_assoc a b c := Quotient.inductionOn₃ a b c (fun x y z =>
    congrArg (Quotient.mk (modTwoSetoid A)) (A.add_assoc x y z))
  zero_add a := Quotient.inductionOn a (fun x =>
    congrArg (Quotient.mk (modTwoSetoid A)) (A.zero_add x))
  add_comm a b := Quotient.inductionOn₂ a b (fun x y =>
    congrArg (Quotient.mk (modTwoSetoid A)) (A.add_comm x y))
  neg_add_cancel a := Quotient.inductionOn a (fun x =>
    congrArg (Quotient.mk (modTwoSetoid A)) (A.neg_add_cancel x))

/-- The multiplication-by-2 short exact sequence `0 → ℤ →(·2) ℤ → ℤ/2ℤ → 0`. -/
def doubleIntSES : ShortExactSeq intGrp intGrp zmod2Grp where
  i := { toFun := fun (n : Int) => n + n
         map_add := fun (x y : Int) => by change (x + y) + (x + y) = (x + x) + (y + y); omega }
  p := { toFun := fun (n : Int) => decide (n % 2 ≠ 0)
         map_add := fun (x y : Int) => by
           change decide ((x + y) % 2 ≠ 0) = xor (decide (x % 2 ≠ 0)) (decide (y % 2 ≠ 0))
           have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
           have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
           rcases hx with hx | hx <;> rcases hy with hy | hy
           · have hxy : (x + y) % 2 = 0 := by omega
             simp [hx, hy, hxy]
           · have hxy : (x + y) % 2 = 1 := by omega
             simp [hx, hy, hxy]
           · have hxy : (x + y) % 2 = 1 := by omega
             simp [hx, hy, hxy]
           · have hxy : (x + y) % 2 = 0 := by omega
             simp [hx, hy, hxy] }
  i_inj := fun (a₁ a₂ : Int) h => by change a₁ + a₁ = a₂ + a₂ at h; change a₁ = a₂; omega
  p_surj := fun c => by
    cases c
    · exact ⟨(0 : Int), rfl⟩
    · exact ⟨(1 : Int), rfl⟩
  exact := fun (b : Int) => by
    constructor
    · intro h
      have h0 : b % 2 = 0 := by
        change decide (b % 2 ≠ 0) = false at h
        have hnot : ¬ (b % 2 ≠ 0) := of_decide_eq_false h
        have hcases : b % 2 = 0 ∨ b % 2 = 1 := by omega
        rcases hcases with h1 | h1
        · exact h1
        · exact False.elim (hnot (by omega))
      exact ⟨(b / 2 : Int), by change b / 2 + b / 2 = b; omega⟩
    · rintro ⟨(a : Int), h⟩
      change a + a = b at h
      subst h
      change decide ((a + a) % 2 ≠ 0) = false
      have : (a + a) % 2 = 0 := by omega
      simp [this]

/-- Main theorem for MO-311144 (Derived functors and derivatives):
    1. Abelian functor calculus on `AbGrp` (Taylor splitting, constancy iff `cr₁ = 0`,
       directional derivative decomposition, additivity iff `cr₂ = 0`, and degree-0/1/2
       benchmarks culminating in `Bilin(-, -; ℤ)` having nonzero `cr₂` and vanishing `cr₃`).
    2. Cohomological delta-functors: exactness iff `δ⁰ = 0`, critical (acyclic) objects
       guarantee exactness, effaceable neighborhoods recover `T¹(A)` as the cokernel
       obstruction, and dimension shifting gives `Tⁿ(Q) ≃ Tⁿ⁺¹(A)` for `n ≥ 1`.
    3. Concrete realization `T⁰(A) = A[2]` and `T¹(A) = A/2A` witnessing both
       non-exactness on `0 → ℤ →(·2) ℤ → ℤ/2ℤ → 0` and nontrivial acyclicity of `ℤ/3ℤ`. -/
theorem main :
    -- Part 1: Abelian functor calculus (cross-effects & directional derivatives)
    (∀ (F : ContraAbFunctor) (A : AbGrp),
      Nonempty (AbIso (F.obj A) (biproduct (F.obj zeroGrp) (cr1 F A)))) ∧
    (∀ (F : ContraAbFunctor),
      IsConstantContra F ↔ ∀ A : AbGrp, IsTrivialAb (cr1 F A)) ∧
    (∀ (F : ContraAbFunctor) (A V : AbGrp),
      Nonempty (AbIso (dirDeriv F A V) (biproduct (cr1 F V) (cr2 F A V)))) ∧
    (∀ (F : ContraAbFunctor),
      IsReducedContra F →
        (IsAdditiveContra F ↔ ∀ A B : AbGrp, IsTrivialAb (cr2 F A B))) ∧
    (∀ (K A : AbGrp), IsTrivialAb (cr1 (constContra K) A)) ∧
    (IsNontrivialAb (cr1 dualIntFunctor intGrp) ∧
      ∀ A B : AbGrp, IsTrivialAb (cr2 dualIntFunctor A B)) ∧
    (IsNontrivialAb (cr2 bilinIntFunctor intGrp intGrp) ∧
      ∀ A B C : AbGrp, IsTrivialAb (cr3 bilinIntFunctor A B C)) ∧
    -- Part 2: Cohomological delta-functors, critical objects, and infinitesimal neighborhoods
    (∀ (T : DeltaFunctor) {A B C : AbGrp} (ses : ShortExactSeq A B C),
      (∀ c : ((T.obj 0).obj C).Carrier,
        ∃ b : ((T.obj 0).obj B).Carrier, ((T.obj 0).map ses.p).toFun b = c) ↔
      (∀ c : ((T.obj 0).obj C).Carrier,
        (T.delta 0 ses).toFun c = ((T.obj 1).obj A).zero)) ∧
    (∀ (T : DeltaFunctor) (A : AbGrp),
      IsTrivialAb ((T.obj 1).obj A) →
        ∀ {B C : AbGrp} (ses : ShortExactSeq A B C) (c : ((T.obj 0).obj C).Carrier),
          ∃ b : ((T.obj 0).obj B).Carrier, ((T.obj 0).map ses.p).toFun b = c) ∧
    (∀ (T : DeltaFunctor) {A I Q : AbGrp} (ses : ShortExactSeq A I Q),
      IsTrivialAb ((T.obj 1).obj I) →
        (∀ a : ((T.obj 1).obj A).Carrier,
          ∃ q : ((T.obj 0).obj Q).Carrier, (T.delta 0 ses).toFun q = a) ∧
        (∀ q : ((T.obj 0).obj Q).Carrier,
          (T.delta 0 ses).toFun q = ((T.obj 1).obj A).zero ↔
            ∃ x : ((T.obj 0).obj I).Carrier, ((T.obj 0).map ses.p).toFun x = q)) ∧
    (∀ (T : DeltaFunctor) (n : Nat) {A I Q : AbGrp} (ses : ShortExactSeq A I Q),
      IsTrivialAb ((T.obj n).obj I) →
      IsTrivialAb ((T.obj (n + 1)).obj I) →
        (∀ q₁ q₂ : ((T.obj n).obj Q).Carrier,
          (T.delta n ses).toFun q₁ = (T.delta n ses).toFun q₂ → q₁ = q₂) ∧
        (∀ a : ((T.obj (n + 1)).obj A).Carrier,
          ∃ q : ((T.obj n).obj Q).Carrier, (T.delta n ses).toFun q = a)) ∧
    -- Part 3: Concrete realization (A[2], A/2A) with non-exactness and critical object ℤ/3ℤ
    (∃ T : DeltaFunctor,
      (∀ A : AbGrp, (T.obj 0).obj A = twoTorsionGrp A ∧ (T.obj 1).obj A = modTwoGrp A) ∧
      (∃ c : ((T.obj 0).obj zmod2Grp).Carrier,
        (T.delta 0 doubleIntSES).toFun c ≠ ((T.obj 1).obj intGrp).zero) ∧
      (IsNontrivialAb zmod3Grp ∧ IsTrivialAb ((T.obj 1).obj zmod3Grp))) := by
  sorry

end OMA.S_mo_311144
