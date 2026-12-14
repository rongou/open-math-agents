import Mathlib

/-!
# morphism flat and relations

Source: https://mathoverflow.net/questions/151545
Credit: @evnsnclr
-/

namespace OMA.S_mo_151545

open scoped BigOperators

universe u

abbrev Ambient (K : Type u) [Field K] (n m : ℕ) :=
  MvPolynomial (Fin n ⊕ Fin m) K

noncomputable def specializeAtOrigin (K : Type u) [Field K] (n m : ℕ) :
    Ambient K n m →+* MvPolynomial (Fin n) K :=
  MvPolynomial.eval₂Hom MvPolynomial.C (Sum.elim MvPolynomial.X fun _ => 0)

noncomputable def projectionMap {K : Type u} [Field K] {n m : ℕ}
    (I : Ideal (Ambient K n m)) : MvPolynomial (Fin m) K →+* Ambient K n m ⧸ I :=
  (Ideal.Quotient.mk I).comp (MvPolynomial.rename Sum.inr).toRingHom

/-- Mike asks whether the projection of the closed subscheme cut out by the given
polynomials is flat over the origin exactly when every polynomial relation among
their specializations at the origin lifts to a polynomial relation among the
original generators with the prescribed specialization.

Source: https://mathoverflow.net/questions/151545

In the sentence defining `I = ⟨f₁, …, fᵣ⟩` and `π : V(I) → Kᵐ`, `K` is a field,
the finite variable and generator lists are indexed by `Fin`, and `V(I)` is read
as the closed subscheme with coordinate ring `K[x,t]/I`. The rule `π(x,t)=t`
gives the ring map sending each parameter variable to its class modulo `I`.
The phrase `flat (at t=0)` means flat on local rings at every scheme point above
the origin, whose prime ideal is the kernel of evaluation of all parameters at zero.
The phrase `extends to a relation g(x,t)` means equality of the coefficients upon
setting every parameter to zero, as in the displayed relation among the `fᵢ(x,0)`.

Not stated here: the conditional request for additional hypotheses and the request
for a proof. The statement is the proposed equivalence.

Controls: over `𝔽₅` with two variables `x,y` and two parameters `t,s`, exact
polynomial computations compared the fiber syzygy generator `(-y,1)` with the
specialized total syzygy generators. For `(x,x(y+t))` the specialized generator is
`(-y,1)` and the quotient is free over `𝔽₅[t,s]`. For `(x,x(y+t)+t)` the specialized
generator is `x(-y,1)` and the quotient has `t`-torsion at the origin. Gröbner
bases `(x)` and `(x,t)` verified the respective quotient ideals.
-/
theorem main :
    ∀ (K : Type u) [Field K] (n m r : ℕ) (f : Fin r → Ambient K n m),
      let I := Ideal.span (Set.range f)
      let π := projectionMap I
      let origin := RingHom.ker (MvPolynomial.eval (fun _ : Fin m => (0 : K)))
      let specialize := specializeAtOrigin K n m
      (∀ p : PrimeSpectrum (Ambient K n m ⧸ I),
        p.asIdeal.comap π = origin →
          RingHom.Flat (R := Localization.AtPrime (p.asIdeal.comap π))
            (S := Localization.AtPrime p.asIdeal)
            (Localization.localRingHom (p.asIdeal.comap π) p.asIdeal π rfl)) ↔
      ∀ g : Fin r → MvPolynomial (Fin n) K,
        (∑ i, g i * specialize (f i)) = 0 →
        ∃ G : Fin r → Ambient K n m,
          (∑ i, G i * f i) = 0 ∧ ∀ i, specialize (G i) = g i := by
  sorry

end OMA.S_mo_151545

