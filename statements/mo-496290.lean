import Mathlib

/-!
# Projective planes of Lenz-Barlotti type I.6

Source: https://mathoverflow.net/questions/496290

The source asks for the current status of the open cases of the Lenz-Barlotti classification of
projective planes, singling out the existence of projective planes of Lenz-Barlotti class I.6
(Ghinelli-Merola, 2005). Finite planes of type I.6 do not exist (Hering-Kantor, 1971, after
Yaqub, Jonsson, Luneburg and Cofman), and the existence of any projective plane of type I.6 is a
long-standing open problem, posed as Problem 50.6.1 of T. Banakh, Linear Geometry and Algebra,
arXiv:2506.14060 (see also Remark 34.9.17 there):

**Question.** Is there a projective plane of Lenz-Barlotti type I.6?

`main` states yes: some projective plane has Lenz-Barlotti type I.6. A disproof shows that no
projective plane is of type I.6.

Formalization, following Section 34 of Banakh's book. A projective plane is Mathlib's
`Configuration.ProjectivePlane P L`, with points `P`, lines `L` and incidence `∈`. An automorphism
is a pair of bijections of points and of lines preserving incidence in both directions. For a
point `p` and a line `A` the plane is `(p, A)`-transitive if for all points `x`, `y` not on `A`,
different from `p`, with `p`, `x`, `y` collinear, some automorphism with centre `p` (every line
through `p` is mapped to itself) and axis `A` (every point of `A` is fixed) maps `x` to `y`. The
Lenz-Barlotti figure is the set of all pairs `(p, A)` for which the plane is `(p, A)`-transitive.
The plane has type I.6 if, for some line `A` and point `c` on `A`, the Lenz-Barlotti figure is the
graph of a bijection `F` from the points of `A` other than `c` onto the lines through `c` other
than `A`. The planes are taken in `Type`.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_496290

def IsCollineation {P L : Type} [Membership P L] (σ : P ≃ P) (τ : L ≃ L) : Prop :=
  ∀ (x : P) (M : L), σ x ∈ τ M ↔ x ∈ M

def IsTransitivePair {P L : Type} [Membership P L] (p : P) (A : L) : Prop :=
  ∀ x y : P, x ≠ p → x ∉ A → y ≠ p → y ∉ A → (∃ M : L, p ∈ M ∧ x ∈ M ∧ y ∈ M) →
    ∃ (σ : P ≃ P) (τ : L ≃ L), IsCollineation σ τ ∧ (∀ z : P, z ∈ A → σ z = z) ∧
      (∀ M : L, p ∈ M → τ M = M) ∧ σ x = y

def IsLenzBarlottiTypeI6 (P L : Type) [Membership P L] : Prop :=
  ∃ (A : L) (c : P) (F : P → L), c ∈ A ∧
    (∀ x y : P, x ∈ A → y ∈ A → x ≠ c → y ≠ c → F x = F y → x = y) ∧
    (∀ x : P, x ∈ A → x ≠ c → c ∈ F x ∧ F x ≠ A) ∧
    (∀ M : L, c ∈ M → M ≠ A → ∃ x : P, x ∈ A ∧ x ≠ c ∧ F x = M) ∧
    ∀ (p : P) (M : L), IsTransitivePair p M ↔ (p ∈ A ∧ p ≠ c ∧ M = F p)

theorem main : ∃ (P L : Type) (_ : Membership P L) (_ : Configuration.ProjectivePlane P L),
    IsLenzBarlottiTypeI6 P L := by
  sorry

end OMA.S_mo_496290
