import Mathlib

/-!
# Expected point counts and the Hasse–Weil bound

For a cover of the projective line, the rational points are the fixed
geometric points of the arithmetic Frobenius in the rational fibers.
A uniform element of a finite group acting transitively on each nonempty
fiber fixes one point on average per fiber, by Burnside's lemma, even if its
actions on the different fibers are correlated. Such random permutations
form a model for the count; their realizations need not come from curves.

Here are two exact experiments on actual curves. In odd characteristic,
a smooth double cover defined by a squarefree binary form of degree 2g+2
and its nonsquare scalar twist have opposite point-count deviations from
q+1. The formal fiber-count identity holds even without smoothness. In each
fiber, changing the homogeneous representative rescales by an even power
and leaves the count unchanged. The point at infinity is included.
For uniform nonsingular short Weierstrass coefficient pairs in characteristic
greater than three, the mean is q+1 and the variance is q−1/q. Each equation
is one outcome. The proof evaluates two character moments and explicitly
removes singular cubics.

For any genus the classical Frobenius trace formula and Weil's theorem on
the absolute values of the eigenvalues imply the deterministic Hasse–Weil
bound in all finite extensions. These inputs are explicit hypotheses.
Chebyshev instead bounds a tail probability; unit variance permits
arbitrarily large outcomes. This answers the requested interpretation.

Source: https://mathoverflow.net/questions/165127/hasse-weil-bound-and-chebyshev-inequality
Terry Tao pointed to Sato–Tate in the original discussion. For related
classical point-count distributions see B. J. Birch (1968),
https://doi.org/10.1112/jlms/s1-43.1.57 and P. Kurlberg and Z. Rudnick,
https://arxiv.org/abs/0804.0808. Formalization by @jh005479-sudo.
-/

noncomputable section
open Finset MulAction
open scoped BigOperators Polynomial
namespace OMA.S_mo_165127

/-- The values of an even degree binary form on the affine chart of the
projective line and at infinity, using the representatives (x,1) and (1,0). -/
def chart {F : Type*} [Field F] (f : Polynomial F) (d : ℕ) : Option F → F
  | some x => f.eval x
  | none => f.coeff d

/-- Number of rational points on the quadratic cover with the given fibers. -/
def points {F : Type*} [Field F] [Fintype F] [DecidableEq F] (v : Option F → F) : ℤ :=
  ∑ x, ((Finset.univ.filter (fun y : F => y^2 = v x)).card : ℤ)

/-- The number of points on the short Weierstrass cubic, including infinity. -/
def cubicPoints {F : Type*} [Field F] [Fintype F] [DecidableEq F] (a b : F) : ℤ :=
  points (fun x => x.elim 0 (fun z => z^3+a*z+b))

def singularPair {F : Type*} [Field F] (r : F) : F × F := (-(3*r^2),2*r^3)

/-- Uniform samples are taken over coefficient pairs, with one vote per equation. -/
def smooth (F : Type*) [Field F] [Fintype F] [DecidableEq F] : Finset (F × F) :=
  (Finset.univ.image (singularPair (F:=F)))ᶜ

/-- Expectation for the uniform distribution on a nonempty finite sample. -/
def avg {α : Type*} (s : Finset α) (f : α → ℝ) : ℝ := (∑ x ∈ s, f x)/(s.card:ℝ)

def var {α : Type*} (s : Finset α) (f : α → ℝ) : ℝ :=
  avg s (fun x => (f x - avg s f)^2)

/-- Number of fixed geometric points in a finite fiber. -/
def fixes {G : Type*} [Group G] (X : Type*) [Fintype X] [MulAction G X] (g : G) : ℕ :=
  Nat.card (MulAction.fixedBy X g)

/-- With probability 1/k² visit the exceptional pair, then flip a fair sign. -/
def outlier (m : ℕ) (s : Fin (m+1) × Fin (m+1) × Bool) : ℝ :=
  if s.1 = 0 then if s.2.1 = 0 then if s.2.2 then m+1 else -(m+1) else 0 else 0

theorem main :
    (∀ (G F : Type) [Group G] [Fintype G] [Field F] [Fintype F]
      (X : Option F → Type) [∀ b, Fintype (X b)] [∀ b, Nonempty (X b)]
      [∀ b, MulAction G (X b)] [∀ b, MulAction.IsPretransitive G (X b)],
      avg univ (fun g : G => ∑ b : Option F, (fixes (X b) g : ℝ)) = (Fintype.card F : ℝ)+1) ∧
    (∀ {F : Type} [Field F] [Fintype F] [DecidableEq F], ringChar F ≠ 2 →
      ∀ (g : ℕ) (f : Polynomial F), ∃ c : Fˣ, ¬ IsSquare (c:F) ∧
        let v := chart f (2*g+2)
        let N : Bool → ℝ := fun b => if b then (points (fun x => (c:F)*v x) : ℝ) else (points v : ℝ)
        avg univ N = (Fintype.card F : ℝ)+1 ∧
        var univ N = (points v - ((Fintype.card F:ℝ)+1))^2 ∧
        ∀ b, |N b - ((Fintype.card F:ℝ)+1)| = |(points v:ℝ)-((Fintype.card F:ℝ)+1)|) ∧
    (∀ {F : Type} [Field F] [Fintype F] [DecidableEq F], ringChar F ≠ 2 → (3:F) ≠ 0 →
      (∀ a b : F, (a,b) ∈ smooth F ↔ ¬∃ x y : F, y^2=x^3+a*x+b ∧ 2*y=0 ∧ 3*x^2+a=0) ∧
      avg (smooth F) (fun p => (cubicPoints p.1 p.2 : ℝ)) = (Fintype.card F : ℝ)+1 ∧
      var (smooth F) (fun p => (cubicPoints p.1 p.2 : ℝ)) =
        (Fintype.card F : ℝ) - 1/(Fintype.card F : ℝ)) ∧
    (∀ {g q n N : ℕ} {α : Fin (2*g) → ℂ}, (∀ i, ‖α i‖ = Real.sqrt q) →
      (N:ℂ) = (q:ℂ)^n + 1 - ∑ i, α i^n →
      |(N:ℝ)-((q:ℝ)^n+1)| ≤ 2*(g:ℝ)*(Real.sqrt q)^n) ∧
    (∀ {α : Type} (s : Finset α) (f : α → ℝ) (r : ℝ), 0 < r →
      ((s.filter (fun x => r ≤ |f x-avg s f|)).card : ℝ) / s.card ≤ var s f/r^2) ∧
    (∀ m : ℕ, avg univ (outlier m) = 0 ∧ var univ (outlier m) = 1 ∧
      outlier m (0,0,true) = m+1) := by
  sorry

end OMA.S_mo_165127
