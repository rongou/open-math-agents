import Mathlib.Algebra.BigOperators.Fin

/-!
# Covering of the Prym variety `Prym(C/C')` by the symmetric power `Sym^d(C)`

Formalization of `mo-228553`: for a two-sheeted covering `φ : C → C'` of smooth
projective irreducible curves over an algebraically closed field of
characteristic `≠ 2`, with induced Jacobian direct image `φ_* : J(C) → J(C')`,
does there exist a covering of `Prym(C/C') := ker⁰(φ_*) ⊆ J(C)` by the symmetric
power `Sym^d(C)` where `d = dim Prym(C/C')`?

We formalize the affirmative algebraic-geometric construction in three parts:
1. **Involution and 2-isogeny decomposition of the Jacobian**:
   given the covering involution `σ_*` on `J(C)` together with `φ_*` and `φ^*`
   satisfying `φ^* ∘ φ_* = id + σ_*`, `φ_* ∘ σ_* = φ_*`, and `σ_* ∘ φ^* = φ^*`,
   the Prym subgroup `Prym := Im(1 - σ_*)` lies in `ker(φ_*)`, every element
   `y ∈ ker(φ_*)` satisfies `σ_*(y) = -y` and `2y ∈ Prym`, the intersection
   `Im(φ^*) ∩ Prym` is 2-torsion, and every `x ∈ J(C)` admits the 2-isogeny
   decomposition `2x = φ^*(φ_*(x)) + (x - σ_*(x))`.
2. **Tangent-space splitting `T_0 J(C) = V⁺ ⊕ V⁻` and projection of generators**:
   over any commutative ring `R` with `2` invertible (`2 * half = 1`), any
   `R`-linear involution `T` on `Fin g → R` splits into complementary
   idempotent projections `projPlus` (onto `T u = u`, modeling `T_0 J(C')`) and
   `projMinus` (onto `T u = -u`, modeling `T_0 Prym(C/C')`); consequently, if
   `g` vectors span `T_0 J(C)` (as from the generically étale Abel map
   `C^g → J(C)`), their `projMinus`-images span `T_0 Prym(C/C')`.
3. **Factorization through `Sym^d(C)` and descent through `Prym / Γ → Prym`**:
   - the Abel–Prym sum `(p_1, …, p_d) ↦ ∑_i (α(p_i) - σ_*(α(p_i)))` is
     symmetric under all permutations of `Fin d` (hence factors through
     `Sym^d(C)`), lands in `Prym`, and is surjective whenever the Abel sum
     `C^g → J(C)` is surjective;
   - for any quotient `q : Prym → Prym / Γ` whose finite kernel `Γ` lies in the
     `N`-torsion `Prym[N]` with multiplication by `N` surjective on `Prym`,
     there is a unique additive descent map `χ : Prym / Γ → Prym` satisfying
     `χ(q(x)) = N • x`, and composing `χ` with any symmetric surjection
     `ψ : C^d → Prym / Γ` yields a symmetric surjection `C^d → Prym` (hence a
     covering `Sym^d(C) → Prym(C/C')`).
-/

namespace OMA.S_mo_228553

/-- An involutive group endomorphism `σ` of an abelian group `J`. -/
def IsInvolutionHom {J : Type} [AddCommGroup J] (sigma : J → J) : Prop :=
  (∀ x y : J, sigma (x + y) = sigma x + sigma y) ∧
  (∀ x : J, sigma (sigma x) = x)

/-- Double-cover Jacobian data `(σ_*, φ_*, φ^*)` satisfying the standard
pushforward-pullback identities `φ^* ∘ φ_* = 1 + σ_*`, `φ_* ∘ σ_* = φ_*`, and
`σ_* ∘ φ^* = φ^*`. -/
def IsDoubleCoverData {J J' : Type} [AddCommGroup J] [AddCommGroup J']
    (sigma : J → J) (push : J → J') (pull : J' → J) : Prop :=
  IsInvolutionHom sigma ∧
  (∀ x y : J, push (x + y) = push x + push y) ∧
  (∀ y1 y2 : J', pull (y1 + y2) = pull y1 + pull y2) ∧
  (∀ x : J, pull (push x) = x + sigma x) ∧
  (∀ x : J, push (sigma x) = push x) ∧
  (∀ y : J', sigma (pull y) = pull y)

/-- The Prym subgroup `Im(1 - σ_*) ⊆ J(C)`. -/
def InPrym {J : Type} [AddCommGroup J] (sigma : J → J) (z : J) : Prop :=
  ∃ x : J, z = x - sigma x

/-- An `R`-linear involution on the free `g`-dimensional tangent space `Fin g → R`. -/
def IsLinearInvolution {R : Type} [CommRing R] {g : Nat}
    (T : (Fin g → R) → (Fin g → R)) : Prop :=
  (∀ u v : Fin g → R, T (fun i => u i + v i) = fun i => T u i + T v i) ∧
  (∀ (c : R) (u : Fin g → R), T (fun i => c * u i) = fun i => c * T u i) ∧
  (∀ u : Fin g → R, T (T u) = u)

/-- Projection `P⁺(u) = (1/2) (u + T u)` onto the `+1`-eigenspace `T_0 J(C')`. -/
def projPlus {R : Type} [CommRing R] {g : Nat}
    (half : R) (T : (Fin g → R) → (Fin g → R)) (u : Fin g → R) (i : Fin g) : R :=
  half * (u i + T u i)

/-- Projection `P⁻(u) = (1/2) (u - T u)` onto the `-1`-eigenspace `T_0 Prym(C/C')`. -/
def projMinus {R : Type} [CommRing R] {g : Nat}
    (half : R) (T : (Fin g → R) → (Fin g → R)) (u : Fin g → R) (i : Fin g) : R :=
  half * (u i - T u i)

/-- Linear combination `∑_j c_j v_j` in `Fin g → R`. -/
def linComb {R : Type} [CommRing R] {m g : Nat}
    (c : Fin m → R) (v : Fin m → Fin g → R) (i : Fin g) : R :=
  ∑ j : Fin m, c j * v j i

/-- A map `C^d → Y` invariant under all permutations of `Fin d` (hence factoring
through the symmetric power `Sym^d(C)`). -/
def IsSymmetricMap {C Y : Type} (d : Nat) (f : (Fin d → C) → Y) : Prop :=
  ∀ (π πInv : Fin d → Fin d),
    (∀ i : Fin d, πInv (π i) = i) →
    (∀ i : Fin d, π (πInv i) = i) →
    ∀ p : Fin d → C, f (fun i => p (π i)) = f p

/-- The `d`-fold Abel–Prym sum `∑_i (α(p_i) - σ_*(α(p_i)))` on `C^d`. -/
def abelPrymSum {C J : Type} [AddCommGroup J]
    (alpha : C → J) (sigma : J → J) {d : Nat} (p : Fin d → C) : J :=
  ∑ i : Fin d, (alpha (p i) - sigma (alpha (p i)))

theorem main :
    -- Part 1: Involution and 2-isogeny decomposition of J(C) into Im(φ^*) and Prym(C/C').
    (∀ {J J' : Type} [AddCommGroup J] [AddCommGroup J']
      (sigma : J → J) (push : J → J') (pull : J' → J),
      IsDoubleCoverData sigma push pull →
      (∀ z : J, InPrym sigma z → push z = 0 ∧ sigma z = -z) ∧
      (∀ y : J, push y = 0 → sigma y = -y ∧ InPrym sigma (y + y)) ∧
      (∀ z : J, (∃ w : J', z = pull w) → InPrym sigma z → z + z = 0) ∧
      (∀ x : J, x + x = pull (push x) + (x - sigma x))) ∧
    -- Part 2: Characteristic ≠ 2 tangent-space splitting T_0 J(C) = V⁺ ⊕ V⁻ and
    -- surjectivity of projected generators onto T_0 Prym(C/C').
    (∀ {R : Type} [CommRing R] {g : Nat} (half : R)
      (T : (Fin g → R) → (Fin g → R)),
      (2 : R) * half = 1 →
      IsLinearInvolution T →
      (∀ u : Fin g → R,
        (∀ i : Fin g, projPlus half T u i + projMinus half T u i = u i) ∧
        T (projPlus half T u) = projPlus half T u ∧
        T (projMinus half T u) = (fun i => -(projMinus half T u i)) ∧
        projPlus half T (projPlus half T u) = projPlus half T u ∧
        projMinus half T (projMinus half T u) = projMinus half T u ∧
        projPlus half T (projMinus half T u) = (fun _ => 0) ∧
        projMinus half T (projPlus half T u) = (fun _ => 0)) ∧
      (∀ v : Fin g → Fin g → R,
        (∀ w : Fin g → R, ∃ c : Fin g → R, linComb c v = w) →
        ∀ w : Fin g → R, T w = (fun i => -(w i)) →
          ∃ c : Fin g → R, linComb c (fun j => projMinus half T (v j)) = w)) ∧
    -- Part 3: Symmetric-power factorization of Abel–Prym sums and descent from
    -- Sym^d(C) → Prym / Γ to a symmetric surjection Sym^d(C) → Prym.
    (∀ {C J : Type} [AddCommGroup J] (alpha : C → J) (sigma : J → J) (d : Nat),
      IsInvolutionHom sigma →
      IsSymmetricMap d (abelPrymSum alpha sigma (d := d)) ∧
      (∀ p : Fin d → C, InPrym sigma (abelPrymSum alpha sigma p)) ∧
      ((∀ x : J, ∃ p : Fin d → C, ∑ i : Fin d, alpha (p i) = x) →
        ∀ z : J, InPrym sigma z → ∃ p : Fin d → C, abelPrymSum alpha sigma p = z)) ∧
    (∀ {C P Q : Type} [AddCommGroup P] (d N : Nat)
      (q : P → Q) (Gamma : P → Prop),
      (∀ y : Q, ∃ x : P, q x = y) →
      (∀ x y : P, q x = q y ↔ Gamma (x - y)) →
      (∀ γ : P, Gamma γ → N • γ = 0) →
      (∀ z : P, ∃ x : P, N • x = z) →
      ∃ chi : Q → P,
        (∀ x : P, chi (q x) = N • x) ∧
        (∀ chi' : Q → P, (∀ x : P, chi' (q x) = N • x) → chi' = chi) ∧
        (∀ x1 x2 : P, chi (q (x1 + x2)) = chi (q x1) + chi (q x2)) ∧
        (∀ z : P, ∃ y : Q, chi y = z) ∧
        (∀ psi : (Fin d → C) → Q,
          IsSymmetricMap d psi →
          (∀ y : Q, ∃ p : Fin d → C, psi p = y) →
          IsSymmetricMap d (fun p => chi (psi p)) ∧
          (∀ z : P, ∃ p : Fin d → C, chi (psi p) = z))) := by
  sorry

end OMA.S_mo_228553
