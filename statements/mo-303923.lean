import Mathlib

/-!
# Density for the action of the extended formal torus

MathOverflow 303923, https://mathoverflow.net/questions/303923
Andreatta and Iovita, arXiv:1708.02785v1, §3.3.1 and the proof of Theorem 4.6.

Work locally with a generator β of the marking ideal. The extended torus
is covered by the charts t = u(1 + β X), u a constant p-adic unit.
The formula for β in §3 gives β ∣ p^N. Take R to be the coordinate
ring on a p-torsion-free formal affine chart of the space of marked
vectors, so the section of W is a function there. For the weight test,
F is the pullback of this function by the action, G its product with
the specified weight factor. Their difference on each chart is a
function of the formal affine line, i.e. a restricted power series.
The expansion hypothesis spells out the evaluation of this series:
modulo each p^m all sufficiently long truncations give the value.
Indeed this is the coordinate description of a formal function on
Spf R⟨X⟩ = Spf (lim (R/p^m)[X]), applied to the two pullbacks on the
product of the torus chart and the marked-vector chart. Translation
by u includes the change of Igusa level structure in the action;
there is no assumption that u acts only on the vector coordinates.

We prove the test for arbitrary such functions. Equality on constant
units over R detects every coefficient and is equivalent to equality
on the entire extended torus after arbitrary p-separated base change.
This is schematic density, with no assertion of pointwise topological
density. The argument does not require the test rings to be flat.
-/

namespace OMA.S_mo_303923

open scoped Padic

def SeparatedAt (p : ℕ) (S : Type) [CommRing S] : Prop :=
  ∀ z : S, (∀ m : ℕ, (p : S) ^ m ∣ z) → z = 0

abbrev Family (R : Type) [CommRing R] :=
  ∀ (S : Type) [CommRing S], (R →+* S) → S → S

theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] (ι : ℤ_[p] →+* R)
      (β : R) (N : ℕ), β ∣ (p : R) ^ N →
      SeparatedAt p R → Function.Injective (fun z : R => (p : R) * z) →
      ∀ (F G : Family R) (a : ℤ_[p]ˣ → ℕ → R),
      (∀ (S : Type) [CommRing S], SeparatedAt p S →
        ∀ (φ : R →+* S) (u : ℤ_[p]ˣ) (x : S) (m : ℕ), ∃ L : ℕ, ∀ l ≥ L,
          let t := φ (ι u) * (1 + φ β * x)
          (p : S) ^ m ∣ (F S φ t - G S φ t) -
            ∑ i ∈ Finset.range l, φ (a u i) * x ^ i) →
      ((∀ u : ℤ_[p]ˣ, F R (RingHom.id R) (ι u) = G R (RingHom.id R) (ι u)) ↔
       ((∀ (u : ℤ_[p]ˣ) (i : ℕ), a u i = 0) ∧
        ∀ (S : Type) [CommRing S], SeparatedAt p S →
          ∀ (φ : R →+* S) (t : S),
            (∃ (u : ℤ_[p]ˣ) (x : S), t = φ (ι u) * (1 + φ β * x)) →
            F S φ t = G S φ t)) := by
  sorry

end OMA.S_mo_303923
