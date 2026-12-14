import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.CharP.Frobenius

/-!
# Generalizations and limitations of Quillen's F-isomorphism theorem
(MathOverflow 125329)

We formalize both the positive structural theory and the sharp limitations/counterexamples
of Quillen's F-isomorphism theorem:
1. **Quillen's Spectrum Theorem**: Any F-isomorphism `φ : R →+* S` between commutative rings
   of prime characteristic `p` induces an inclusion-preserving bijection on prime ideals.
2. **Stability under composition and finite products**: F-isomorphisms are closed under
   composition and arbitrary finite products (`Fin n`).
3. **Quillen category `A_p(G)` positive case & torsion-free reduction**:
   - If `G` is an elementary abelian `p`-group and `res ⊤` is bijective, the Quillen
     restriction map `quillenRes : H →+* lim_{E ∈ A_p(G)} Q(E)` is bijective.
   - If `G` is `p`-torsion-free, `quillenRes` is an F-isomorphism if and only if
     `res ⊥` is an F-isomorphism (failing whenever `ker (res ⊥)` contains a non-nilpotent
     element).
4. **Counterexample 1 (unbounded nilpotency exponent)**: Each `F_p[X]/(X^{p^{n+1}}) → F_p`
   is an F-isomorphism, yet their infinite product over `n : ℕ` is not an F-isomorphism.
5. **Counterexample 2 (unbounded `p`-power surjectivity exponent)**: Each Frobenius power
   inclusion `F_p[Y] → F_p[X]`, `Y ↦ X^{p^{n+1}}`, is an F-isomorphism, yet their infinite
   product over `n : ℕ` is not an F-isomorphism.
-/

namespace OMA.S_mo_125329

/-- Quillen's F-isomorphism at a prime `p`: a ring homomorphism whose kernel consists of
`p`-power nilpotent elements and such that every element of the codomain has a `p^n`-th
power in the image. -/
def IsFIsomorphism (p : ℕ) {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) : Prop :=
  (∀ x : R, φ x = 0 → ∃ n : ℕ, x ^ (p ^ n) = 0) ∧
  (∀ y : S, ∃ n : ℕ, ∃ x : R, φ x = y ^ (p ^ n))

/-- A subgroup `E ≤ G` is an elementary abelian `p`-subgroup if it is abelian and every
element has order dividing `p`. -/
def IsElemAbelian (p : ℕ) {G : Type} [Group G] (E : Subgroup G) : Prop :=
  (∀ x ∈ E, ∀ y ∈ E, x * y = y * x) ∧ (∀ x ∈ E, x ^ p = 1)

/-- A contravariant commutative-ring-valued cohomology system on the Quillen category
`A_p(G)` of elementary abelian `p`-subgroups of `G`, equipped with restriction maps from a
global cohomology ring `H`. -/
structure QuillenSystem (p : ℕ) (G : Type) [Group G] where
  H : Type
  commRingH : CommRing H
  obj : {E : Subgroup G // IsElemAbelian p E} → Type
  commRingObj : ∀ E, CommRing (obj E)
  incl : ∀ {E₁ E₂ : {E : Subgroup G // IsElemAbelian p E}}, E₁.1 ≤ E₂.1 →
    letI := commRingObj E₂; letI := commRingObj E₁
    obj E₂ →+* obj E₁
  incl_id : ∀ (E : {E : Subgroup G // IsElemAbelian p E}) (x : obj E),
    incl (le_refl E.1) x = x
  conj : ∀ (g : G) (E E' : {E : Subgroup G // IsElemAbelian p E}),
    (∀ x, x ∈ E'.1 ↔ g * x * g⁻¹ ∈ E.1) →
    letI := commRingObj E; letI := commRingObj E'
    obj E →+* obj E'
  conj_eq_id : ∀ (g : G) (E : {E : Subgroup G // IsElemAbelian p E})
    (h : ∀ x, x ∈ E.1 ↔ g * x * g⁻¹ ∈ E.1),
    (∀ x ∈ E.1, g * x * g⁻¹ = x) → ∀ x : obj E, conj g E E h x = x
  res : ∀ E : {E : Subgroup G // IsElemAbelian p E},
    letI := commRingH; letI := commRingObj E
    H →+* obj E
  res_incl : ∀ {E₁ E₂ : {E : Subgroup G // IsElemAbelian p E}} (h : E₁.1 ≤ E₂.1) (x : H),
    incl h (res E₂ x) = res E₁ x
  res_conj : ∀ (g : G) (E E' : {E : Subgroup G // IsElemAbelian p E})
    (h : ∀ x, x ∈ E'.1 ↔ g * x * g⁻¹ ∈ E.1) (x : H),
    conj g E E' h (res E x) = res E' x

/-- The inverse limit `lim_{E ∈ A_p(G)} Q(E)` over all elementary abelian `p`-subgroups of
`G` with respect to inclusions and conjugations. -/
def QuillenLimit {p : ℕ} {G : Type} [Group G] (Q : QuillenSystem p G) :
    letI := Q.commRingObj
    Subring (∀ E : {E : Subgroup G // IsElemAbelian p E}, Q.obj E) :=
  letI := Q.commRingObj
  { carrier := {f | (∀ E₁ E₂ (h : E₁.1 ≤ E₂.1), Q.incl h (f E₂) = f E₁) ∧
      (∀ g E E' (h : ∀ x, x ∈ E'.1 ↔ g * x * g⁻¹ ∈ E.1), Q.conj g E E' h (f E) = f E')}
    mul_mem' := by
      intro f₁ f₂ hf₁ hf₂
      refine ⟨fun E₁ E₂ h => ?_, fun g E E' h => ?_⟩
      · change Q.incl h (f₁ E₂ * f₂ E₂) = f₁ E₁ * f₂ E₁
        rw [map_mul, hf₁.1 E₁ E₂ h, hf₂.1 E₁ E₂ h]
      · change Q.conj g E E' h (f₁ E * f₂ E) = f₁ E' * f₂ E'
        rw [map_mul, hf₁.2 g E E' h, hf₂.2 g E E' h]
    one_mem' := by
      refine ⟨fun E₁ E₂ h => ?_, fun g E E' h => ?_⟩
      · exact map_one (Q.incl h)
      · exact map_one (Q.conj g E E' h)
    add_mem' := by
      intro f₁ f₂ hf₁ hf₂
      refine ⟨fun E₁ E₂ h => ?_, fun g E E' h => ?_⟩
      · change Q.incl h (f₁ E₂ + f₂ E₂) = f₁ E₁ + f₂ E₁
        rw [map_add, hf₁.1 E₁ E₂ h, hf₂.1 E₁ E₂ h]
      · change Q.conj g E E' h (f₁ E + f₂ E) = f₁ E' + f₂ E'
        rw [map_add, hf₁.2 g E E' h, hf₂.2 g E E' h]
    zero_mem' := by
      refine ⟨fun E₁ E₂ h => ?_, fun g E E' h => ?_⟩
      · exact map_zero (Q.incl h)
      · exact map_zero (Q.conj g E E' h)
    neg_mem' := by
      intro f hf
      refine ⟨fun E₁ E₂ h => ?_, fun g E E' h => ?_⟩
      · change Q.incl h (-f E₂) = -f E₁
        rw [map_neg, hf.1 E₁ E₂ h]
      · change Q.conj g E E' h (-f E) = -f E'
        rw [map_neg, hf.2 g E E' h] }

/-- The Quillen restriction homomorphism `H →+* lim_{E ∈ A_p(G)} Q(E)`. -/
def quillenRes {p : ℕ} {G : Type} [Group G] (Q : QuillenSystem p G) :
    letI := Q.commRingH; letI := Q.commRingObj
    Q.H →+* QuillenLimit Q :=
  letI := Q.commRingH; letI := Q.commRingObj
  { toFun := fun x => ⟨fun E => Q.res E x,
      ⟨fun _ _ h => Q.res_incl h x, fun g E E' h => Q.res_conj g E E' h x⟩⟩
    map_one' := by
      apply Subtype.ext; funext E
      exact map_one (Q.res E)
    map_mul' := fun x y => by
      apply Subtype.ext; funext E
      exact map_mul (Q.res E) x y
    map_zero' := by
      apply Subtype.ext; funext E
      exact map_zero (Q.res E)
    map_add' := fun x y => by
      apply Subtype.ext; funext E
      exact map_add (Q.res E) x y }

/-- The truncated polynomial ring `F_p[X] / (X^{p^{n+1}})`. -/
abbrev truncPolyQuot (p n : ℕ) : Type :=
  Polynomial (ZMod p) ⧸
    Ideal.span ({(Polynomial.X : Polynomial (ZMod p)) ^ (p ^ (n + 1))} :
      Set (Polynomial (ZMod p)))

/-- Evaluation at `0` on `F_p[X] / (X^{p^{n+1}})` for prime `p`. -/
noncomputable def evalZeroQuot (p n : ℕ) (hp : p.Prime) : truncPolyQuot p n →+* ZMod p :=
  Ideal.Quotient.lift
    (Ideal.span ({(Polynomial.X : Polynomial (ZMod p)) ^ (p ^ (n + 1))} :
      Set (Polynomial (ZMod p))))
    (Polynomial.eval₂RingHom (RingHom.id (ZMod p)) 0) (by
      intro a ha
      rw [Ideal.mem_span_singleton] at ha
      rcases ha with ⟨q, rfl⟩
      rw [map_mul, map_pow]
      have hX : Polynomial.eval₂RingHom (RingHom.id (ZMod p)) 0 Polynomial.X = 0 := by
        simp [Polynomial.eval₂RingHom]
      rw [hX, zero_pow (pow_ne_zero _ hp.ne_zero), zero_mul])

/-- Frobenius-power substitution `F_p[Y] → F_p[X]`, sending `Y ↦ X^{p^{n+1}}`. -/
noncomputable def powSubHom (p n : ℕ) : Polynomial (ZMod p) →+* Polynomial (ZMod p) :=
  Polynomial.eval₂RingHom Polynomial.C
    ((Polynomial.X : Polynomial (ZMod p)) ^ (p ^ (n + 1)))

/-- Main theorem for MO 125329:
1. Quillen's Spectrum Theorem: any F-isomorphism in characteristic `p` induces an
   inclusion-preserving bijection on prime ideals.
2. Closure of F-isomorphisms under composition and finite products.
3. Positive terminal-object case for elementary abelian `p`-groups and exact reduction
   for `p`-torsion-free groups on the Quillen category `A_p(G)`.
4. Explicit counterexample of an infinite product of surjective F-isomorphisms with
   unbounded nilpotency exponents failing to be an F-isomorphism.
5. Explicit counterexample of an infinite product of injective F-isomorphisms with
   unbounded `p`-power surjectivity exponents failing to be an F-isomorphism. -/
theorem main :
    (∀ (p : ℕ) (_ : p.Prime) (R S : Type) [CommRing R] [CommRing S]
      [CharP R p] [CharP S p] (φ : R →+* S),
      IsFIsomorphism p φ →
      (∀ P : Ideal R, P.IsPrime →
        ∃! Q : Ideal S, Q.IsPrime ∧ Ideal.comap φ Q = P) ∧
      (∀ Q₁ Q₂ : Ideal S, Q₁.IsPrime → Q₂.IsPrime →
        (Ideal.comap φ Q₁ ≤ Ideal.comap φ Q₂ ↔ Q₁ ≤ Q₂))) ∧
    (∀ (p : ℕ) (R S T : Type) [CommRing R] [CommRing S] [CommRing T]
      (φ : R →+* S) (ψ : S →+* T),
      IsFIsomorphism p φ → IsFIsomorphism p ψ → IsFIsomorphism p (ψ.comp φ)) ∧
    (∀ (p : ℕ) (_ : p.Prime) (n : ℕ) (R S : Fin n → Type)
      [∀ i, CommRing (R i)] [∀ i, CommRing (S i)]
      (φ : ∀ i, R i →+* S i),
      (∀ i, IsFIsomorphism p (φ i)) →
      IsFIsomorphism p (RingHom.pi (fun i => (φ i).comp (Pi.evalRingHom R i)))) ∧
    (∀ (p : ℕ) (G : Type) [Group G] (Q : QuillenSystem p G),
      (∀ htop : IsElemAbelian p (⊤ : Subgroup G),
        letI := Q.commRingH; letI := Q.commRingObj
        Function.Bijective (Q.res ⟨⊤, htop⟩) →
        Function.Bijective (quillenRes Q)) ∧
      ((∀ g : G, g ^ p = 1 → g = 1) →
        ∀ hbot : IsElemAbelian p (⊥ : Subgroup G),
          letI := Q.commRingH; letI := Q.commRingObj
          IsFIsomorphism p (quillenRes Q) ↔ IsFIsomorphism p (Q.res ⟨⊥, hbot⟩))) ∧
    (∀ (p : ℕ) (hp : p.Prime),
      (∀ n : ℕ, IsFIsomorphism p (evalZeroQuot p n hp)) ∧
      ¬ IsFIsomorphism p
        (RingHom.pi (fun n => (evalZeroQuot p n hp).comp (Pi.evalRingHom (truncPolyQuot p) n)))) ∧
    (∀ (p : ℕ), p.Prime →
      (∀ n : ℕ, IsFIsomorphism p (powSubHom p n)) ∧
      ¬ IsFIsomorphism p
        (RingHom.pi (fun n =>
          (powSubHom p n).comp (Pi.evalRingHom (fun _ => Polynomial (ZMod p)) n)))) := by
  sorry

end OMA.S_mo_125329
