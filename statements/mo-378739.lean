import Mathlib

/-!
# Degenerate second-order Lagrangians

Source: https://mathoverflow.net/questions/378739
Credit: @evnsnclr
-/

namespace OMA.S_mo_378739

open scoped ContDiff

abbrev Point (m n : ℕ) := (Fin m → ℝ) × (Fin n → ℝ)

-- One coordinate per field and multiset of r base indices.
abbrev Layer (m n r : ℕ) := Fin n → Sym (Fin m) r → ℝ

abbrev Jet1 (m n : ℕ) := Point m n × (Fin n → Fin m → ℝ)
abbrev Jet2 (m n : ℕ) := Jet1 m n × Layer m n 2
abbrev Jet3 (m n : ℕ) := Jet2 m n × Layer m n 3
abbrev Jet4 (m n : ℕ) := Jet3 m n × Layer m n 4

variable {m n : ℕ}

def jetDomain (U : Set (Point m n)) : Set (Jet2 m n) :=
  {z | z.1.1 ∈ U}

def pairIndex (i j : Fin m) : Sym (Fin m) 2 :=
  Sym.cons i (Sym.cons j Sym.nil)

noncomputable def partialY (σ : Fin n) (L : Jet2 m n → ℝ) (z : Jet2 m n) : ℝ :=
  lineDeriv ℝ L z (((0, Pi.single σ 1), 0), 0)

noncomputable def partialP (σ : Fin n) (i : Fin m) (L : Jet2 m n → ℝ) (z : Jet2 m n) : ℝ :=
  lineDeriv ℝ L z ((0, Pi.single σ (Pi.single i 1)), 0)

-- A mixed coordinate occurs twice in the ordered sum over i and j.
noncomputable def partialQ (σ : Fin n) (i j : Fin m) (L : Jet2 m n → ℝ) (z : Jet2 m n) : ℝ :=
  lineDeriv ℝ L z (0, Pi.single σ (Pi.single (pairIndex i j) (if i = j then 1 else 1 / 2)))

-- At (x,y,p,q,r) the direction on the second jet is (eᵢ,pᵢ,qᵢₖ,rᵢₖₗ).
noncomputable def totalDirection (i : Fin m) (z : Jet3 m n) : Jet2 m n :=
  (((Pi.single i 1, fun σ => z.1.1.2 σ i),
    fun σ k => z.1.2 σ (pairIndex i k)),
    fun σ I => z.2 σ (Sym.cons i I))

noncomputable def total2 (i : Fin m) (f : Jet2 m n → ℝ) (z : Jet3 m n) : ℝ :=
  lineDeriv ℝ f z.1 (totalDirection i z)

noncomputable def total3 (i : Fin m) (f : Jet3 m n → ℝ) (z : Jet4 m n) : ℝ :=
  lineDeriv ℝ f z.1 (totalDirection i z.1, fun σ I => z.2 σ (Sym.cons i I))

noncomputable def euler (L : Jet2 m n → ℝ) (σ : Fin n) (z : Jet4 m n) : ℝ :=
  partialY σ L z.1.1 - (∑ i, total2 i (partialP σ i L) z.1) +
    ∑ i, ∑ j, total3 i (total2 j (partialQ σ i j L)) z

def OrderAtMostTwo (S : Set (Jet2 m n)) (L : Jet2 m n → ℝ) : Prop :=
  ∀ z ∈ S, ∀ (σ : Fin n) (r r' : Layer m n 3) (s s' : Layer m n 4),
    euler L σ ((z, r), s) = euler L σ ((z, r'), s')

def GMS (S : Set (Jet2 m n)) (L : Jet2 m n → ℝ) : Prop :=
  ∀ z ∈ S, ∀ σ τ : Fin n,
    (∀ i j k l : Fin m, partialQ σ i j (partialQ τ k l L) z = 0) ∧
    (∀ i j k : Fin m, partialP σ i (partialQ τ j k L) z =
      partialP τ j (partialQ σ i k L) z)

/--
Degenerate second-order Lagrangians, asked by Bence Racskó
at https://mathoverflow.net/questions/378739.

This is the proposed answer to the first question, which asks for necessary and
sufficient conditions, and is the subject of the summary question ‘Are GMS correct?’
For every smooth second-order Lagrangian, do its Euler–Lagrange equations have order
at most two if and only if both GMS identities hold everywhere?
Identity (1) says that the Hessian in the second derivatives vanishes. Identity (2)
equates the mixed derivatives obtained by exchanging the field and base index pairs
(σ,i) and (τ,j) while keeping k fixed.

‘Let us write generic fibred coordinates as (xⁱ,yᵅ)’ gives an arbitrary open chart
image U, with m base and n fibre coordinates indexed by Fin m and Fin n. Both sides
can be tested chart by chart, and any such U projects submersively onto its open
base image. In ‘a second-order Lagrangian of the local form λ = L(xⁱ,yᵅ,yᵅᵢ,yᵅᵢⱼ)ν’,
L is the smooth coefficient of the coordinate volume form. Its values outside the
open jet domain over U are immaterial. The induced coordinates listed for JʳE give
the successive tuples (x,y,p,q,r,s) through order four. As in ‘the derivative
coordinates are all independent’, each layer varies freely subject to symmetry.

‘The summation is automatically nondecreasing’ for multi-indices gives one coordinate
per multiset. For individual indices the symmetrized delta formula ‘including the
factor of (r!)⁻¹’ gives weight 1 on diagonal entries of q and 1/2 on mixed entries.
‘Einstein summation convention is in use unless otherwise stated’ gives unrestricted
sums in Eσ = (∂σ − dᵢ∂ⁱσ + dᵢdⱼ∂ⁱʲσ)L. Each total derivative dᵢ differentiates
x along eᵢ and each field coordinate yᵅ_I along yᵅ_{iI}.

The question defines Qσ as ‘the collection of all terms that are at most second
order’ and tests for vanishing fourth- and third-order terms. Thus Eσ must be
unchanged by varying r and s at fixed (x,y,p,q). This includes zero equations.

Not stated here: the separate first-order equivalence problem, alternative tests and
the request for references, since this treats only the proposed criterion for order.

Numerical controls used centered differences with step 10⁻¹² and 90-digit arithmetic
in two base variables, varying the third and fourth jets three ways at fixed lower jets.
For one field, Bryant's curvature density gave |E| below 2 × 10⁻²³. For
det(q) + |p|²/2, E agreed with −tr(q) while the 11,22 entry in (1) was 1.
For x₁y + |p|²/2 + y q₁₂ both identities held and E agreed with x₁ − tr(q) + 2q₁₂.
For q₁₂²/2, E matched s₁₁₂₂. With two fields, p¹₁ q²₁₂ gave (−r²₁₁₂,r¹₁₁₂)
and a difference of 1/2 in (2).
-/
theorem main :
    ∀ (m n : ℕ) (U : Set (Point m n)), IsOpen U →
    ∀ L : Jet2 m n → ℝ, ContDiffOn ℝ ∞ L (jetDomain U) →
      (OrderAtMostTwo (jetDomain U) L ↔ GMS (jetDomain U) L) := by
  sorry

end OMA.S_mo_378739

