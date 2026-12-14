import Mathlib
/-! # Separable extension
https://mathoverflow.net/questions/146793

A sufficient condition: the ideal I has a complementary two-sided ideal J, with the splitting idempotent in B (write 1=e+(1-e) with e in I and B, 1-e in J), and the complementary quotient A/J is separable over the image of B. Images under quotient maps represent B/(B ∩ I) and B/(B ∩ J). -/
namespace OMA.S_mo_146793
universe u

def Balanced {A : Type u} [Ring A] (B : Subring A) {G : Type u} [AddCommGroup G] (f : A → A → G) : Prop :=
  (∀ x y z, f (x+y) z = f x z + f y z) ∧ (∀ x y z, f x (y+z) = f x y + f x z) ∧
  ∀ (b : B) x y, f (x*b) y = f x (b*y)

/-- A normalized separability element, with its centrality in the balanced tensor product tested by the universal property. -/
def Sep {A : Type u} [Ring A] (B : Subring A) : Prop :=
  ∃ l : List (A × A), (l.map (fun p => p.1 * p.2)).sum = 1 ∧
    ∀ (a : A) (G : Type u) [AddCommGroup G] (f : A → A → G), Balanced B f →
      (l.map (fun p => f (a*p.1) p.2)).sum = (l.map (fun p => f p.1 (p.2*a))).sum

theorem main : ∀ {A : Type u} [Ring A] (B : Subring A) (I J : Ideal A) [I.IsTwoSided] [J.IsTwoSided],
  I ⊓ J = ⊥ → ∀ e ∈ B, e ∈ I → 1-e ∈ J →
  Sep (B.map (Ideal.Quotient.mk J)) → Sep (B.map (Ideal.Quotient.mk I)) → Sep B := by sorry
end OMA.S_mo_146793
