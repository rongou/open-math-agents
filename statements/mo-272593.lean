import Mathlib
/-! # Description of flop as graded algebra
https://mathoverflow.net/questions/272593

The balanced rank-one determinantal flop, in homogeneous equations and standard
affine charts. X=Spec A; take relative Proj of Model entries and Model (entries
transposed). Variables in Model have degree one. `inc` is the incidence ideal's
zero functor. A normalized chart is A^2 times A^3 (two free entries of u, three
of v); its zero section is P^2 of codimension three. The chart change swapping
the pivot with s sends (s,t,v) to (1/s,t/s,s*v); `jac` is its Jacobian.
The constant determinant (up to chart ordering) gives the nowhere-zero volume
form: use cyclic order on the three indices, so the permutation restoring
cyclic order cancels the minus sign. This is the crepancy check on the two
small resolutions. The last identity gives inverse hyperplane classes on the
common open: their product transition is the coboundary of the units x_ij.
-/
namespace OMA.S_mo_272593
open MvPolynomial
abbrev I := Fin 3
abbrev Mat (R : Type*) := I → I → R
abbrev P := MvPolynomial (I × I) ℚ
noncomputable def minors : Ideal P := Ideal.span {p | ∃ a b c d : I, p = X (a,c)*X (b,d)-X (a,d)*X (b,c)}
abbrev A := P ⧸ minors
noncomputable def entries : Mat A := fun a c => Ideal.Quotient.mk minors (X (a,c))
noncomputable def rel {R : Type} [CommRing R] (x : Mat R) (a b c : I) : MvPolynomial I R := C (x a c)*X b-C (x b c)*X a
noncomputable def relations {R : Type} [CommRing R] (x : Mat R) := Ideal.span {p | ∃ a b c, p = rel x a b c}
abbrev Model (x : Mat A) := MvPolynomial I A ⧸ relations x
def cone {R : Type} [CommRing R] (x : Mat R) := ∀ a b c d, x a c * x b d = x a d * x b c
def inc {R : Type} [CommRing R] (x : Mat R) (u : I → R) := ∀ a b c, x a c * u b = x b c * u a
def jac {R : Type} [CommRing R] (s q t : R) (v : I → R) : Matrix (Fin 5) (Fin 5) R :=
  !![-q*q,0,0,0,0; -t*q*q,q,0,0,0; v 0,0,s,0,0; v 1,0,0,s,0; v 2,0,0,0,s]
theorem main : cone entries ∧ ∀ (R : Type) [CommRing R], ∀ x : Mat R,
  (∀ a b c, (rel x a b c).IsHomogeneous 1) ∧
  (∀ u, relations x ≤ RingHom.ker (eval u) ↔ inc x u) ∧
  (cone x ↔ cone (fun i j => x j i)) ∧
  (∀ i (u : I → R), u i = 1 → ((cone x ∧ inc x u) ↔ ∃! v : I → R, ∀ a c, x a c = u a * v c)) ∧
  (∀ i j, cone x → IsUnit (x i j) → ∃! u : I → R, u i = 1 ∧ inc x u) ∧
  (∀ i j k u, u k = 1 → inc x u → IsUnit (x i j) → IsUnit (u i)) ∧
  (∀ u : I → R, inc (fun _ _ => (0:R)) u) ∧
  (∀ (s q t : R) (v : I → R), s*q=1 → (jac s q t v).det = -1) ∧
  (∀ i j u w, u i = 1 → w j = 1 → inc x u → inc (fun a b => x b a) w → ∀ k l, x k l = x i j * (u k * w l)) := by sorry
end OMA.S_mo_272593
