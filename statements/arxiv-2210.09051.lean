import Mathlib

/-!
# The twisting isomorphism on the nonidentity SL₂ cell

Minh-Tâm Quang Trinh, *Unipotent Elements and Twisting in Link Homology*,
Section 3.2, equations (3.2)–(3.4) and the ensuing isomorphism.
https://arxiv.org/abs/2210.09051

On the longest Weyl element cell, the source and target are the determinant-one
matrices with upper-left entry zero and lower-right entries one and two, respectively.
The conjugation in (3.2) restricts to an isomorphism of these affine varieties, given
by adding one to the lower-right entry, with inverse given by subtracting one.
-/

namespace OMA.S_arxiv_2210_09051

abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

def cell (d : ℂ) : Set Mat :=
  {A | A 0 0 = 0 ∧ A 1 1 = d ∧ A.det = 1}

def upper (b : ℂ) : Mat := !![1, b; 0, 1]

def lower (x : ℂ) : Mat := !![1, 0; x, 1]

def corner : Mat := !![0, 0; 0, 1]

def twist (A : Mat) : Mat := A + corner

def untwist (A : Mat) : Mat := A - corner

theorem main :
    Set.MapsTo twist (cell 1) (cell 2) ∧
    Set.MapsTo untwist (cell 2) (cell 1) ∧
    Set.LeftInvOn untwist twist (cell 1) ∧
    Set.RightInvOn untwist twist (cell 2) ∧
    ∀ b x : ℂ, upper b * lower x ∈ cell 1 →
      twist (upper b * lower x) = upper b * lower x * upper (-b) := by
  sorry

end OMA.S_arxiv_2210_09051
