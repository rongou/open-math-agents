import Mathlib

/-!
# Posets whose homotopy type can be efficiently studied without fibrant replacement?
https://mathoverflow.net/questions/434159

A Dowker reduction: take the poset of nonempty finite-side faces of an
incidence relation (sets of vertices with a common witness). Instead one
can study the complex on the witness set, often much smaller. The two face
posets, with the witness order reversed, admit explicit order homotopy
inverse maps. Pointwise inequalities give natural transformations and hence
homotopies on nerves. Reversing a face order does not change its order complex.
-/
namespace OMA.S_mo_434159

def Faces {A B : Type*} (R : A → B → Prop) :=
  {s : Set A // s.Nonempty ∧ ∃ b, ∀ a ∈ s, R a b}

instance {A B : Type*} (R : A → B → Prop) : PartialOrder (Faces R) :=
  inferInstanceAs (PartialOrder (Subtype _))

theorem main : ∀ {A B : Type*} [Finite A] [Finite B] (R : A → B → Prop),
    ∃ (f : Faces R →o (Faces (fun b a => R a b))ᵒᵈ)
      (g : (Faces (fun b a => R a b))ᵒᵈ →o Faces R),
      (∀ x, x ≤ g (f x)) ∧ (∀ y, f (g y) ≤ y) := by sorry
end OMA.S_mo_434159
