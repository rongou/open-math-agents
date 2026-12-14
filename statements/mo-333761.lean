import Mathlib

/-!
# (Stable) Auslander algebras in a specific example

Source: https://mathoverflow.net/questions/333761
Asker: Mare
Credit: @evnsnclr

This states the non-isomorphism in Question 1. Over a field of characteristic two,
the Auslander algebras of the two presented quiver algebras are not isomorphic.
Alex Dugas gives an argument at https://mathoverflow.net/a/333790.

In the sentence specifying the arrows, the direction 2 → 1 is printed twice.
Chapter VII, Exercise 2(e) of Auslander, Reiten and Smalø refers to the two
presentations in Chapter III, Exercise 8, where the arrows between the two
vertices point in opposite directions. We use left-to-right path multiplication,
so the relation ab = c² at vertex 2 puts a : 2 → 1 and b : 1 → 2. The loop c is at
vertex 2. The idempotent e₂ represents the stationary path at vertex 2 and
1 - e₂ represents the stationary path at vertex 1. The two displayed sets of
relations generate two-sided ideals. https://djvu.online/file/HFlp0OD1Of31l

In the sentence defining M₁ and M₂, all indecomposable modules means one
representative of each isomorphism class of finitely generated left modules, as
in the Auslander algebra construction in Chapter VI of the cited book. We use
module endomorphisms with composition as multiplication. Isomorphism of the
Auslander algebras is taken over the ground field k.

Not stated here: The equality of Auslander–Reiten quivers is given as a
consequence of socle equivalence in Question 1. Questions 2 and 3 ask separately
about derived or stable equivalence and about stable Auslander algebras.

Controls: Over F₂ and F₃, row reduction in the path algebra truncated above
length four gave dimension 10 for both corrected presentations. All length-four
paths vanished in these quotients. Using the printed parallel arrows gave
dimension 7 for both. In the corrected presentations we enumerated substitutions
a ↦ a + u ca, b ↦ b + v bc, c ↦ c + s c² + t c³ and checked ab = c² and ba = 0.
The counts for A₁ and A₂ were 8 and 0 over F₂ and 9 and 9 over F₃. These checks
concern the base algebra presentations.
-/

namespace OMA.S_mo_333761

open scoped DirectSum

universe u

inductive Generator
  | e₂ | a | b | c

section PathAlgebra

variable (k : Type u) [Field k]

abbrev freeGenerator := FreeAlgebra.ι k (X := Generator)

/-- Incidence relations for left-to-right multiplication in the path algebra. -/
def incidence : TwoSidedIdeal (FreeAlgebra k Generator) :=
  let e₂ := freeGenerator k .e₂
  let a := freeGenerator k .a
  let b := freeGenerator k .b
  let c := freeGenerator k .c
  TwoSidedIdeal.span
    {e₂ ^ 2 - e₂, e₂ * a - a, a * e₂, e₂ * b, b * e₂ - b, e₂ * c - c, c * e₂ - c}

abbrev PathAlgebra := (incidence k).ringCon.Quotient

def arrow (g : Generator) : PathAlgebra k :=
  (incidence k).ringCon.mk' (freeGenerator k g)

def I₁ : TwoSidedIdeal (PathAlgebra k) :=
  let a := arrow k .a
  let b := arrow k .b
  let c := arrow k .c
  TwoSidedIdeal.span {a * b - c ^ 2, b * a}

def I₂ : TwoSidedIdeal (PathAlgebra k) :=
  let a := arrow k .a
  let b := arrow k .b
  let c := arrow k .c
  TwoSidedIdeal.span {a * b - c ^ 2, c ^ 4, b * a - b * c * a}

abbrev A₁ := (I₁ k).ringCon.Quotient
abbrev A₂ := (I₂ k).ringCon.Quotient

end PathAlgebra

section AuslanderAlgebra

variable (A : Type u) [Ring A]

abbrev IndecomposableModule :=
  {M : FGModuleCat.{u} A // CategoryTheory.Indecomposable M.obj}

def indecomposableSetoid : Setoid (IndecomposableModule A) where
  r M N := Nonempty (M.val ≃ₗ[A] N.val)
  iseqv :=
    ⟨fun _ => ⟨LinearEquiv.refl A _⟩,
      fun ⟨e⟩ => ⟨e.symm⟩,
      fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

noncomputable def representative (i : Quotient (indecomposableSetoid A)) : FGModuleCat.{u} A :=
  i.out.val

abbrev AuslanderModule :=
  ⨁ i : Quotient (indecomposableSetoid A), representative A i

abbrev AuslanderAlgebra := Module.End A (AuslanderModule A)

noncomputable instance (k : Type u) [Field k] [Algebra k A] :
    Algebra k (AuslanderAlgebra A) :=
  letI := Module.restrictScalars k A (AuslanderModule A)
  letI := IsScalarTower.restrictScalars k A (AuslanderModule A)
  Module.End.instAlgebra k A (AuslanderModule A)

end AuslanderAlgebra

theorem main : ∀ (k : Type u) [Field k] [CharP k 2],
    ¬ Nonempty (AuslanderAlgebra (A₁ k) ≃ₐ[k] AuslanderAlgebra (A₂ k)) := by
  sorry

end OMA.S_mo_333761
