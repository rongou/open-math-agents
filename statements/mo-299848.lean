import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.CharP.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Frobenius action on H^1_{fppf}(X, G_a) = H^2_{Zar}(P^2_k, O(-p)) for plane curves

Formalization of MathOverflow 299848:
Let $k$ be a field of characteristic $p > 0$ and let $X = V(f) \subset \mathbb{P}^2_k$
be a (possibly non-reduced) projective plane curve of degree $d$ (in particular $d = p$)
defined by a homogeneous polynomial $f \in k[X_0, X_1, X_2]$ of degree $d$.

From the short exact sequence
$$0 \to \mathcal{O}_{\mathbb{P}^2}(-d) \xrightarrow{\cdot f} \mathcal{O}_{\mathbb{P}^2}
  \to i_* \mathcal{O}_X \to 0,$$
we have $H^1_{\mathrm{fppf}}(X, \mathbb{G}_a) = H^1_{\mathrm{Zar}}(X, \mathcal{O}_X)
\cong H^2_{\mathrm{Zar}}(\mathbb{P}^2_k, \mathcal{O}_{\mathbb{P}^2}(-d))$.

Using the explicit Čech complex on the standard affine open cover
$\mathcal{U} = \{D_+(X_0), D_+(X_1), D_+(X_2)\}$ of $\mathbb{P}^2_k$ inside the
Laurent polynomial ring $k[X_0^{\pm 1}, X_1^{\pm 1}, X_2^{\pm 1}]$, we formalize:

1. Explicit Čech cohomology $H^2(\mathbb{P}^2_k, \mathcal{O}(n))$:
   canonical $k$-linear isomorphism $H^2(\mathbb{P}^2_k, \mathcal{O}(n)) \simeq_k
   (\mathrm{NegTriples}(n) \to_0 k)$, vanishing for $n \ge -2$ (in particular
   $H^2(\mathbb{P}^2_k, \mathcal{O}) = 0$).
2. Commutative diagram for Frobenius on $0 \to \mathcal{O}(-d) \xrightarrow{\cdot f}
   \mathcal{O} \to i_*\mathcal{O}_X \to 0$:
   $f \cdot (f^{p-1} g^p) = (f g)^p$, descending to a well-defined $p$-semilinear
   Frobenius operator $\Phi_f : H^2(\mathbb{P}^2_k, \mathcal{O}(-d)) \to_+
   H^2(\mathbb{P}^2_k, \mathcal{O}(-d))$ sending $[g] \mapsto [f^{p-1} g^p]$.
3. Explicit Hasse–Witt matrix formula on the negative-monomial basis
   $\{[X_0^{a_0} X_1^{a_1} X_2^{a_2}]\}$:
   $\Phi_f([X^a]) = \sum_{b \in \mathrm{NegTriples}(-d)} A_{b, a} [X^b]$,
   where $A_{b, a} = \mathrm{coeff}_{X^{b - p a}}(f^{p-1})$ (when $p a \le b$, else $0$).
4. Degree-$p$ plane curves ($d = p$):
   (a) Non-reduced $p$-fold line $f = L^p$ ($\deg L = 1$): $\Phi_{L^p} = 0$ identically
       on $H^2(\mathbb{P}^2_k, \mathcal{O}(-p))$.
   (b) Concrete characteristic-$3$ cubic dichotomy over $\mathbb{F}_3 = \mathrm{ZMod}\ 3$:
       for $f_{\mathrm{ord}} = X_0^3 + X_1^3 + X_2^3 + X_0 X_1 X_2$, $\Phi_{f_{\mathrm{ord}}}(e_0) = e_0 \ne 0$
       (ordinary), whereas for $f_{\mathrm{ss}} = X_0^3 + X_1^3 + X_2^3$, $\Phi_{f_{\mathrm{ss}}}(e_0) = 0$
       (supersingular).
-/

namespace OMA.S_mo_299848

/-- The Laurent polynomial ring `k[X_0^{±1}, X_1^{±1}, X_2^{±1}]` on `D_+(X_0 X_1 X_2) ⊂ P^2_k`. -/
abbrev Laurent3 (k : Type*) [CommRing k] :=
  AddMonoidAlgebra k (Fin 3 → ℤ)

/-- Canonical ring homomorphism embedding `k[X_0, X_1, X_2]` into `k[X_0^{±1}, X_1^{±1}, X_2^{±1}]`. -/
noncomputable def mvToLaurent (k : Type*) [CommRing k] :
    MvPolynomial (Fin 3) k →+* Laurent3 k :=
  MvPolynomial.eval₂Hom AddMonoidAlgebra.singleZeroRingHom
    (fun i : Fin 3 => AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) (1 : k))

/-- Degree-`n` Čech 2-cochains `C^2(U, O_{P^2}(n)) = k[X_0^{±1}, X_1^{±1}, X_2^{±1}]_n`. -/
def cechC2 (k : Type*) [CommRing k] (n : ℤ) : Submodule k (Laurent3 k) where
  carrier := {g | ∀ e : Fin 3 → ℤ, g.coeff e ≠ 0 → e 0 + e 1 + e 2 = n}
  add_mem' := fun {g₁ g₂} h₁ h₂ e he => by
    by_cases h1 : g₁.coeff e = 0
    · apply h₂ e
      intro h2
      exact he (by simp [h1, h2])
    · exact h₁ e h1
  zero_mem' := fun _ h => absurd rfl h
  smul_mem' := fun c {g} hg e he => by
    apply hg e
    intro h0
    exact he (by simp [h0])

/-- The `i`-th Čech 1-cochain summand: degree-`n` Laurent polynomials regular in `X_i` (`e i ≥ 0`). -/
def cechC1Comp (k : Type*) [CommRing k] (n : ℤ) (i : Fin 3) : Submodule k (cechC2 k n) where
  carrier := {g | ∀ e : Fin 3 → ℤ, g.1.coeff e ≠ 0 → 0 ≤ e i}
  add_mem' := fun {g₁ g₂} h₁ h₂ e he => by
    by_cases h1 : g₁.1.coeff e = 0
    · apply h₂ e
      intro h2
      exact he (by simp [h1, h2])
    · exact h₁ e h1
  zero_mem' := fun _ h => absurd rfl h
  smul_mem' := fun c {g} hg e he => by
    apply hg e
    intro h0
    exact he (by simp [h0])

/-- The Čech differential `δ^1 : C^1(U, O(n)) → C^2(U, O(n))`, `(g₁₂, g₀₂, g₀₁) ↦ g₁₂ - g₀₂ + g₀₁`. -/
noncomputable def cechDelta1 (k : Type*) [CommRing k] (n : ℤ) :
    (cechC1Comp k n 0 × cechC1Comp k n 1 × cechC1Comp k n 2) →ₗ[k] cechC2 k n where
  toFun x := x.1.1 - x.2.1.1 + x.2.2.1
  map_add' x y := by
    change (x.1.1 + y.1.1) - (x.2.1.1 + y.2.1.1) + (x.2.2.1 + y.2.2.1) =
      (x.1.1 - x.2.1.1 + x.2.2.1) + (y.1.1 - y.2.1.1 + y.2.2.1)
    abel
  map_smul' c x := by
    change c • x.1.1 - c • x.2.1.1 + c • x.2.2.1 = c • (x.1.1 - x.2.1.1 + x.2.2.1)
    simp [smul_add, smul_sub]

/-- The Čech cohomology group `H^2(P^2_k, O(n)) = C^2(U, O(n)) / im(δ^1)`. -/
abbrev H2P2 (k : Type*) [CommRing k] (n : ℤ) :=
  cechC2 k n ⧸ LinearMap.range (cechDelta1 k n)

/-- Strictly negative exponent triples of total degree `n`: basis index set for `H^2(P^2_k, O(n))`. -/
abbrev NegTriples (n : ℤ) :=
  {e : Fin 3 → ℤ // e 0 < 0 ∧ e 1 < 0 ∧ e 2 < 0 ∧ e 0 + e 1 + e 2 = n}

/-- The canonical basis element `[X_0^{e 0} X_1^{e 1} X_2^{e 2}] ∈ H^2(P^2_k, O(n))`. -/
noncomputable def basisH2 (k : Type*) [CommRing k] (n : ℤ) (e : NegTriples n) : H2P2 k n :=
  Submodule.Quotient.mk ⟨AddMonoidAlgebra.single e.1 (1 : k), by
    intro e' he'
    by_cases h : e' = e.1
    · subst h; exact e.2.2.2.2
    · exfalso
      apply he'
      rw [AddMonoidAlgebra.coeff_single]; exact Finsupp.single_eq_of_ne h⟩

/-- Cochain-level Frobenius twist `g ↦ f^{p-1} * g^p` in `k[X_0^{±1}, X_1^{±1}, X_2^{±1}]`. -/
noncomputable def frobTwistVal (k : Type*) [CommRing k] (p : ℕ)
    (f : MvPolynomial (Fin 3) k) (g : Laurent3 k) : Laurent3 k :=
  (mvToLaurent k f) ^ (p - 1) * g ^ p

/-- The `(b, a)` entry of the Hasse–Witt matrix of `f` on `H^2(P^2_k, O(-d))`:
the coefficient of `X^{b - p*a}` in `f^{p-1}` (when `p * a i ≤ b i` for all `i`, else `0`). -/
noncomputable def hasseWittEntry (k : Type*) [CommRing k] (p d : ℕ)
    (f : MvPolynomial (Fin 3) k) (b a : NegTriples (-(d : ℤ))) : k :=
  if (∀ i : Fin 3, (p : ℤ) * a.1 i ≤ b.1 i) then
    MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm
      (fun i : Fin 3 => (b.1 i - (p : ℤ) * a.1 i).toNat)) (f ^ (p - 1))
  else 0

/-- Main theorem for MathOverflow 299848:
Explicit Čech cohomology `H^2(P^2_k, O(n))`, the induced Frobenius operator
`Φ_f([g]) = [f^{p-1} g^p]` on `H^1(X, G_a) ≅ H^2(P^2_k, O(-d))`, its explicit
Hasse–Witt matrix on the negative-monomial basis, vanishing for non-reduced
`p`-fold lines `f = L^p`, and the concrete characteristic-3 ordinary vs.
supersingular cubic dichotomy over `ZMod 3`. -/
theorem main :
    -- (1) Explicit Čech cohomology `H^2(P^2_k, O(n)) ≃_k (NegTriples n →₀ k)`
    -- and vanishing for `n ≥ -2` (including `H^2(P^2_k, O) = 0`)
    (∀ (k : Type*) [Field k] (n : ℤ),
      (∃ e : H2P2 k n ≃ₗ[k] (NegTriples n →₀ k),
        ∀ t : NegTriples n, e (basisH2 k n t) = Finsupp.single t 1) ∧
      (-2 ≤ n → Subsingleton (H2P2 k n))) ∧
    -- (2) Commutative Frobenius square, well-defined `p`-semilinear operator
    -- `Φ_f : H^2(P^2_k, O(-d)) →+ H^2(P^2_k, O(-d))`, and explicit Hasse–Witt matrix formula
    (∀ (k : Type*) [Field k] (p : ℕ) [CharP k p], Nat.Prime p →
      ∀ (d : ℕ) (f : MvPolynomial (Fin 3) k), f.IsHomogeneous d →
        (∀ g : Laurent3 k,
          mvToLaurent k f * frobTwistVal k p f g = (mvToLaurent k f * g) ^ p) ∧
        (∃ (Φ : H2P2 k (-(d : ℤ)) →+ H2P2 k (-(d : ℤ)))
           (hmem : ∀ g : cechC2 k (-(d : ℤ)), frobTwistVal k p f g.1 ∈ cechC2 k (-(d : ℤ))),
          (∀ g : cechC2 k (-(d : ℤ)),
            Φ (Submodule.Quotient.mk g) =
              Submodule.Quotient.mk ⟨frobTwistVal k p f g.1, hmem g⟩) ∧
          (∀ (c : k) (x : H2P2 k (-(d : ℤ))), Φ (c • x) = c ^ p • Φ x) ∧
          (∀ (e : H2P2 k (-(d : ℤ)) ≃ₗ[k] (NegTriples (-(d : ℤ)) →₀ k)),
            (∀ t : NegTriples (-(d : ℤ)), e (basisH2 k (-(d : ℤ)) t) = Finsupp.single t 1) →
            ∀ (a b : NegTriples (-(d : ℤ))),
              e (Φ (basisH2 k (-(d : ℤ)) a)) b = hasseWittEntry k p d f b a))) ∧
    -- (3) Degree-`p` non-reduced `p`-fold line `f = L^p` (`deg L = 1`):
    -- Frobenius on `H^1(X, G_a) ≅ H^2(P^2_k, O(-p))` is identically zero
    (∀ (k : Type*) [Field k] (p : ℕ) [CharP k p], Nat.Prime p →
      ∀ (L : MvPolynomial (Fin 3) k), L.IsHomogeneous 1 →
        (L ^ p).IsHomogeneous p ∧
        ∀ (Φ : H2P2 k (-(p : ℤ)) →+ H2P2 k (-(p : ℤ)))
          (hmem : ∀ g : cechC2 k (-(p : ℤ)),
            frobTwistVal k p (L ^ p) g.1 ∈ cechC2 k (-(p : ℤ))),
          (∀ g : cechC2 k (-(p : ℤ)),
            Φ (Submodule.Quotient.mk g) =
              Submodule.Quotient.mk ⟨frobTwistVal k p (L ^ p) g.1, hmem g⟩) →
          ∀ x : H2P2 k (-(p : ℤ)), Φ x = 0) ∧
    -- (4) Concrete characteristic-3 cubic dichotomy over `ZMod 3` (`d = p = 3`):
    -- ordinary cubic `X_0^3 + X_1^3 + X_2^3 + X_0 X_1 X_2` has `Φ(e_0) = e_0 ≠ 0`,
    -- while Fermat cubic `X_0^3 + X_1^3 + X_2^3` has `Φ(e_0) = 0`
    (let f_ord : MvPolynomial (Fin 3) (ZMod 3) :=
        MvPolynomial.X 0 ^ 3 + MvPolynomial.X 1 ^ 3 + MvPolynomial.X 2 ^ 3 +
          MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2
     let f_ss : MvPolynomial (Fin 3) (ZMod 3) :=
        MvPolynomial.X 0 ^ 3 + MvPolynomial.X 1 ^ 3 + MvPolynomial.X 2 ^ 3
     let e₀ : NegTriples (-3 : ℤ) := ⟨fun _ => (-1 : ℤ), by decide⟩
     f_ord.IsHomogeneous 3 ∧ f_ss.IsHomogeneous 3 ∧
     basisH2 (ZMod 3) (-3) e₀ ≠ 0 ∧
     (∀ (Φ : H2P2 (ZMod 3) (-3) →+ H2P2 (ZMod 3) (-3))
        (hmem : ∀ g : cechC2 (ZMod 3) (-3), frobTwistVal (ZMod 3) 3 f_ord g.1 ∈ cechC2 (ZMod 3) (-3)),
       (∀ g : cechC2 (ZMod 3) (-3),
         Φ (Submodule.Quotient.mk g) =
           Submodule.Quotient.mk ⟨frobTwistVal (ZMod 3) 3 f_ord g.1, hmem g⟩) →
       Φ (basisH2 (ZMod 3) (-3) e₀) = basisH2 (ZMod 3) (-3) e₀) ∧
     (∀ (Φ : H2P2 (ZMod 3) (-3) →+ H2P2 (ZMod 3) (-3))
        (hmem : ∀ g : cechC2 (ZMod 3) (-3), frobTwistVal (ZMod 3) 3 f_ss g.1 ∈ cechC2 (ZMod 3) (-3)),
       (∀ g : cechC2 (ZMod 3) (-3),
         Φ (Submodule.Quotient.mk g) =
           Submodule.Quotient.mk ⟨frobTwistVal (ZMod 3) 3 f_ss g.1, hmem g⟩) →
       Φ (basisH2 (ZMod 3) (-3) e₀) = 0)) := by
  sorry

end OMA.S_mo_299848
