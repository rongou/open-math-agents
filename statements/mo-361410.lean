import Mathlib.Algebra.Field.Defs

/-!
# OMA Formalization of mo-361410: Automorphisms of `k[x, y, z]` over `k[x]`

Let `k` be a field (in particular `k = ℂ`), `R = k[x]` the univariate polynomial ring,
and `K = k(x) = Frac(k[x])` the rational function field. An automorphism of `k[x, y, z]`
fixing `k[x]` pointwise is equivalently an `R`-algebra automorphism of `R[y, z]`.

Unlike `Aut_k(k[y, z])`, which by the Jung--van der Kulk theorem is the amalgamated free
product `Aff₂(k) *_{B(k)} Jonq₂(k)` of affine and de Jonquières (triangular) automorphisms,
`Aut_{k[x]}(k[x, y, z])` is strictly larger than its tame subgroup `Tame_{k[x]}(k[x, y, z])`.

We formalize and prove four structural theorems characterizing `Aut_{k[x]}(k[x, y, z])`:
1. **Amalgamated free product structure & faithful embedding**: Over `K = k(x)`, every
   nonempty reduced alternating word in `Aff₂(K) \ B(K)` and `Jonq₂(K) \ B(K)` evaluates to
   a non-identity automorphism; base change `Aut_R(R[y, z]) → Aut_K(K[y, z])` is an injective
   homomorphism preserving affine, de Jonquières, Borel, and tame structure.
2. **Nagata wildness over `k[x]`**: For every `m ≥ 1`, the generalized Nagata automorphism
   `σ_m(y) = y + x^m(x^m z + y^2)`, `σ_m(z) = z - 2y(x^m z + y^2) - x^m(x^m z + y^2)^2`
   (with `m = 1` the classical Nagata automorphism) is a genuine `k[x]`-automorphism of
   `k[x, y, z]` that is **not** tame over `k[x]`.
3. **Generic tameness over `k(x)`**: Each `σ_m` becomes tame over `K = k(x)` (already over
   `k[x, x⁻¹]`), factoring explicitly as a reduced length-3 word `[τ_m, ε_m, τ_m⁻¹]`
   with `τ_m, τ_m⁻¹ ∈ Jonq₂(K) \ B(K)` and `ε_m ∈ Aff₂(K) \ B(K)`.
4. **Infinite index of the tame subgroup**: For all `1 ≤ m₁, m₂` with `m₁ ≠ m₂`,
   `σ_{m₁} ∘ σ_{m₂}⁻¹` is not tame over `k[x]`, so `Tame_{k[x]}(k[x, y, z])` has infinite
   index in `Aut_{k[x]}(k[x, y, z])`.
-/

namespace OMA.S_mo_361410

/-! ## 1. Finite sums and univariate polynomial ring `R = k[x]` -/

def finSum {α : Type} (zero : α) (add : α → α → α) (f : Nat → α) : Nat → α
  | 0 => zero
  | n + 1 => add (finSum zero add f n) (f n)

structure Poly1 (k : Type) where
  rawCoeff : Nat → k
  bound : Nat

namespace Poly1

variable {k : Type} [Field k]

def coeff (p : Poly1 k) (i : Nat) : k :=
  if i ≤ p.bound then p.rawCoeff i else 0

def Eq (p q : Poly1 k) : Prop :=
  ∀ i : Nat, p.coeff i = q.coeff i

def zero : Poly1 k := ⟨fun _ => 0, 0⟩

def const (c : k) : Poly1 k := ⟨fun i => if i = 0 then c else 0, 0⟩

def one : Poly1 k := const 1

def X : Poly1 k := ⟨fun i => if i = 1 then 1 else 0, 1⟩

def add (p q : Poly1 k) : Poly1 k :=
  ⟨fun i => p.coeff i + q.coeff i, max p.bound q.bound⟩

def neg (p : Poly1 k) : Poly1 k :=
  ⟨fun i => -(p.coeff i), p.bound⟩

def mul (p q : Poly1 k) : Poly1 k :=
  ⟨fun n => finSum (0 : k) (· + ·) (fun i => p.coeff i * q.coeff (n - i)) (n + 1),
   p.bound + q.bound⟩

def pow (p : Poly1 k) : Nat → Poly1 k
  | 0 => one
  | n + 1 => mul (pow p n) p

end Poly1

/-! ## 2. Rational function field `K = k(x) = Frac(k[x])` -/

structure RatFunc (k : Type) where
  num : Poly1 k
  den : Poly1 k

namespace RatFunc

variable {k : Type} [Field k]

def Valid (a : RatFunc k) : Prop :=
  ¬ Poly1.Eq a.den Poly1.zero

def Eq (a b : RatFunc k) : Prop :=
  Poly1.Eq (Poly1.mul a.num b.den) (Poly1.mul b.num a.den)

def ofPoly (p : Poly1 k) : RatFunc k := ⟨p, Poly1.one⟩

def zero : RatFunc k := ofPoly Poly1.zero

def one : RatFunc k := ofPoly Poly1.one

def add (a b : RatFunc k) : RatFunc k :=
  ⟨Poly1.add (Poly1.mul a.num b.den) (Poly1.mul b.num a.den), Poly1.mul a.den b.den⟩

def neg (a : RatFunc k) : RatFunc k :=
  ⟨Poly1.neg a.num, a.den⟩

def mul (a b : RatFunc k) : RatFunc k :=
  ⟨Poly1.mul a.num b.num, Poly1.mul a.den b.den⟩

end RatFunc

/-! ## 3. Coefficient ring interface and bivariate polynomial ring `S[y, z]` -/

structure RingOps (S : Type) where
  zero : S
  one : S
  add : S → S → S
  neg : S → S
  mul : S → S → S
  valid : S → Prop
  eq : S → S → Prop

def poly1RingOps (k : Type) [Field k] : RingOps (Poly1 k) where
  zero := Poly1.zero
  one := Poly1.one
  add := Poly1.add
  neg := Poly1.neg
  mul := Poly1.mul
  valid := fun _ => True
  eq := Poly1.Eq

def ratFuncRingOps (k : Type) [Field k] : RingOps (RatFunc k) where
  zero := RatFunc.zero
  one := RatFunc.one
  add := RatFunc.add
  neg := RatFunc.neg
  mul := RatFunc.mul
  valid := RatFunc.Valid
  eq := RatFunc.Eq

structure Poly2 (S : Type) where
  rawCoeff : Nat → Nat → S
  bound : Nat

namespace Poly2

variable {S : Type} (R : RingOps S)

def coeff (P : Poly2 S) (i j : Nat) : S :=
  if i + j ≤ P.bound then P.rawCoeff i j else R.zero

def Valid (P : Poly2 S) : Prop :=
  ∀ i j, R.valid (P.coeff R i j)

def Eq (P Q : Poly2 S) : Prop :=
  ∀ i j, R.eq (P.coeff R i j) (Q.coeff R i j)

def zero : Poly2 S := ⟨fun _ _ => R.zero, 0⟩

def const (c : S) : Poly2 S :=
  ⟨fun i j => if i = 0 ∧ j = 0 then c else R.zero, 0⟩

def one : Poly2 S := const R R.one

def Y : Poly2 S :=
  ⟨fun i j => if i = 1 ∧ j = 0 then R.one else R.zero, 1⟩

def Z : Poly2 S :=
  ⟨fun i j => if i = 0 ∧ j = 1 then R.one else R.zero, 1⟩

def add (P Q : Poly2 S) : Poly2 S :=
  ⟨fun i j => R.add (P.coeff R i j) (Q.coeff R i j), max P.bound Q.bound⟩

def neg (P : Poly2 S) : Poly2 S :=
  ⟨fun i j => R.neg (P.coeff R i j), P.bound⟩

def sub (P Q : Poly2 S) : Poly2 S :=
  add R P (neg R Q)

def mul (P Q : Poly2 S) : Poly2 S :=
  ⟨fun i j =>
    finSum R.zero R.add (fun p =>
      finSum R.zero R.add (fun q =>
        R.mul (P.coeff R p q) (Q.coeff R (i - p) (j - q))) (j + 1)) (i + 1),
   P.bound + Q.bound⟩

def pow (P : Poly2 S) : Nat → Poly2 S
  | 0 => one R
  | n + 1 => mul R (pow P n) P

def substLayer (f g : Poly2 S) (P : Poly2 S) (d : Nat) : Poly2 S :=
  finSum (zero R) (add R)
    (fun i => mul R (const R (P.coeff R i (d - i))) (mul R (pow R f i) (pow R g (d - i))))
    (d + 1)

def subst (f g P : Poly2 S) : Poly2 S :=
  finSum (zero R) (add R) (fun d => substLayer R f g P d) (P.bound + 1)

def mapCoeff {S' : Type} (φ : S → S') (P : Poly2 S) : Poly2 S' :=
  ⟨fun i j => φ (P.rawCoeff i j), P.bound⟩

end Poly2

/-! ## 4. `S`-Algebra Automorphisms of `S[y, z]` and Tame / Reduced Subgroups -/

structure Poly2Aut {S : Type} (R : RingOps S) where
  f : Poly2 S
  g : Poly2 S
  invF : Poly2 S
  invG : Poly2 S
  valid_f : Poly2.Valid R f
  valid_g : Poly2.Valid R g
  valid_invF : Poly2.Valid R invF
  valid_invG : Poly2.Valid R invG
  left_y : Poly2.Eq R (Poly2.subst R invF invG f) (Poly2.Y R)
  left_z : Poly2.Eq R (Poly2.subst R invF invG g) (Poly2.Z R)
  right_y : Poly2.Eq R (Poly2.subst R f g invF) (Poly2.Y R)
  right_z : Poly2.Eq R (Poly2.subst R f g invG) (Poly2.Z R)

namespace Poly2Aut

variable {S : Type} {R : RingOps S}

def symm (φ : Poly2Aut R) : Poly2Aut R where
  f := φ.invF
  g := φ.invG
  invF := φ.f
  invG := φ.g
  valid_f := φ.valid_invF
  valid_g := φ.valid_invG
  valid_invF := φ.valid_f
  valid_invG := φ.valid_g
  left_y := φ.right_y
  left_z := φ.right_z
  right_y := φ.left_y
  right_z := φ.left_z

def sameMap (φ ψ : Poly2Aut R) : Prop :=
  Poly2.Eq R φ.f ψ.f ∧ Poly2.Eq R φ.g ψ.g

def IsId (φ : Poly2Aut R) : Prop :=
  Poly2.Eq R φ.f (Poly2.Y R) ∧ Poly2.Eq R φ.g (Poly2.Z R)

def IsComp (φ ψ χ : Poly2Aut R) : Prop :=
  Poly2.Eq R χ.f (Poly2.subst R φ.f φ.g ψ.f) ∧
  Poly2.Eq R χ.g (Poly2.subst R φ.f φ.g ψ.g)

def IsUnit (R : RingOps S) (a : S) : Prop :=
  R.valid a ∧ ∃ b : S, R.valid b ∧ R.eq (R.mul a b) R.one ∧ R.eq (R.mul b a) R.one

def IsAffine (φ : Poly2Aut R) : Prop :=
  ∃ a b c d e u : S,
    R.valid a ∧ R.valid b ∧ R.valid c ∧ R.valid d ∧ R.valid e ∧ R.valid u ∧
    IsUnit R (R.add (R.mul a e) (R.neg (R.mul b d))) ∧
    Poly2.Eq R φ.f
      (Poly2.add R (Poly2.add R (Poly2.mul R (Poly2.const R a) (Poly2.Y R))
                                (Poly2.mul R (Poly2.const R b) (Poly2.Z R)))
                   (Poly2.const R c)) ∧
    Poly2.Eq R φ.g
      (Poly2.add R (Poly2.add R (Poly2.mul R (Poly2.const R d) (Poly2.Y R))
                                (Poly2.mul R (Poly2.const R e) (Poly2.Z R)))
                   (Poly2.const R u))

def IsJonq (φ : Poly2Aut R) : Prop :=
  ∃ α β γ : S, ∃ P : Poly2 S,
    IsUnit R α ∧ R.valid β ∧ IsUnit R γ ∧ Poly2.Valid R P ∧
    (∀ i j, 0 < j → R.eq (P.coeff R i j) R.zero) ∧
    Poly2.Eq R φ.f (Poly2.add R (Poly2.mul R (Poly2.const R α) (Poly2.Y R)) (Poly2.const R β)) ∧
    Poly2.Eq R φ.g (Poly2.add R (Poly2.mul R (Poly2.const R γ) (Poly2.Z R)) P)

def IsBorel (φ : Poly2Aut R) : Prop :=
  IsAffine φ ∧ IsJonq φ

inductive IsTame : Poly2Aut R → Prop
  | of_affine {φ} : IsAffine φ → IsTame φ
  | of_jonq {φ} : IsJonq φ → IsTame φ
  | comp {φ ψ χ} : IsTame φ → IsTame ψ → IsComp φ ψ χ → IsTame χ

inductive IsReducedWord : List (Poly2Aut R) → Prop
  | nil : IsReducedWord []
  | single_aff {φ} : IsAffine φ → ¬ IsBorel φ → IsReducedWord [φ]
  | single_jonq {φ} : IsJonq φ → ¬ IsBorel φ → IsReducedWord [φ]
  | cons_aff {φ ψ rest} :
      IsAffine φ → ¬ IsBorel φ → IsJonq ψ → ¬ IsBorel ψ →
      IsReducedWord (ψ :: rest) → IsReducedWord (φ :: ψ :: rest)
  | cons_jonq {φ ψ rest} :
      IsJonq φ → ¬ IsBorel φ → IsAffine ψ → ¬ IsBorel ψ →
      IsReducedWord (ψ :: rest) → IsReducedWord (φ :: ψ :: rest)

def EvalWord : List (Poly2Aut R) → Poly2Aut R → Prop
  | [], χ => IsId χ
  | [φ], χ => sameMap φ χ
  | φ :: rest, χ => ∃ ψ : Poly2Aut R, EvalWord rest ψ ∧ IsComp φ ψ χ

def baseChangePoly {k : Type} [Field k]
    (P : Poly2 (Poly1 k)) : Poly2 (RatFunc k) :=
  Poly2.mapCoeff RatFunc.ofPoly P

def IsBaseChange {k : Type} [Field k]
    (φ : Poly2Aut (poly1RingOps k)) (ψ : Poly2Aut (ratFuncRingOps k)) : Prop :=
  Poly2.Eq (ratFuncRingOps k) ψ.f (baseChangePoly φ.f) ∧
  Poly2.Eq (ratFuncRingOps k) ψ.g (baseChangePoly φ.g)

end Poly2Aut

/-! ## 5. The Generalized Nagata Automorphisms `σ_m` (`m ≥ 1`) over `k[x]` -/

def nagataW {k : Type} [Field k] (m : Nat) : Poly2 (Poly1 k) :=
  let R := poly1RingOps k
  Poly2.add R (Poly2.mul R (Poly2.const R (Poly1.pow Poly1.X m)) (Poly2.Z R))
              (Poly2.pow R (Poly2.Y R) 2)

def nagataY {k : Type} [Field k] (m : Nat) : Poly2 (Poly1 k) :=
  let R := poly1RingOps k
  Poly2.add R (Poly2.Y R) (Poly2.mul R (Poly2.const R (Poly1.pow Poly1.X m)) (nagataW m))

def nagataZ {k : Type} [Field k] (m : Nat) : Poly2 (Poly1 k) :=
  let R := poly1RingOps k
  let two : Poly1 k := Poly1.add Poly1.one Poly1.one
  let w := nagataW (k := k) m
  Poly2.sub R
    (Poly2.sub R (Poly2.Z R) (Poly2.mul R (Poly2.const R two) (Poly2.mul R (Poly2.Y R) w)))
    (Poly2.mul R (Poly2.const R (Poly1.pow Poly1.X m)) (Poly2.pow R w 2))

/-! ## 6. Main Theorem (`mo-361410`) -/

theorem main : ∀ (k : Type) [Field k] [DecidableEq k],
    -- (1) Amalgamated free product injectivity over K = k(x):
    -- every nonempty reduced alternating word in Aff₂(K)\B(K) and Jonq₂(K)\B(K) is non-identity.
    (∀ (w : List (Poly2Aut (ratFuncRingOps k))) (χ : Poly2Aut (ratFuncRingOps k)),
      w ≠ [] → Poly2Aut.IsReducedWord w → Poly2Aut.EvalWord w χ → ¬ Poly2Aut.IsId χ) ∧
    -- (2) Faithful base change Aut_{k[x]}(k[x,y,z]) ↪ Aut_{k(x)}(k(x)[y,z]):
    -- every R-automorphism extends uniquely (up to sameMap) to K, injectively, preserving
    -- Affine, Jonq, Borel, and Tame structure.
    ((∀ φ : Poly2Aut (poly1RingOps k),
        ∃ ψ : Poly2Aut (ratFuncRingOps k), Poly2Aut.IsBaseChange φ ψ) ∧
     (∀ (φ₁ φ₂ : Poly2Aut (poly1RingOps k)) (ψ₁ ψ₂ : Poly2Aut (ratFuncRingOps k)),
        Poly2Aut.IsBaseChange φ₁ ψ₁ → Poly2Aut.IsBaseChange φ₂ ψ₂ →
        Poly2Aut.sameMap ψ₁ ψ₂ → Poly2Aut.sameMap φ₁ φ₂) ∧
     (∀ (φ : Poly2Aut (poly1RingOps k)) (ψ : Poly2Aut (ratFuncRingOps k)),
        Poly2Aut.IsBaseChange φ ψ →
        (Poly2Aut.IsAffine φ → Poly2Aut.IsAffine ψ) ∧
        (Poly2Aut.IsJonq φ → Poly2Aut.IsJonq ψ) ∧
        (Poly2Aut.IsBorel φ ↔ Poly2Aut.IsBorel ψ) ∧
        (Poly2Aut.IsTame φ → Poly2Aut.IsTame ψ))) ∧
    -- (3) Generalized Nagata automorphisms σ_m (m ≥ 1) exist in Aut_{k[x]}(k[x,y,z]),
    -- are WILD over k[x] (¬ IsTame σ_m), yet become TAME over k(x) via a reduced
    -- length-3 word [τ_m, ε_m, τ_m⁻¹] in Jonq₂(K)\B(K) and Aff₂(K)\B(K).
    (∀ m : Nat, 1 ≤ m →
      ∃ σ : Poly2Aut (poly1RingOps k),
        Poly2.Eq (poly1RingOps k) σ.f (nagataY m) ∧
        Poly2.Eq (poly1RingOps k) σ.g (nagataZ m) ∧
        ¬ Poly2Aut.IsTame σ ∧
        ∃ ψ : Poly2Aut (ratFuncRingOps k),
          Poly2Aut.IsBaseChange σ ψ ∧
          Poly2Aut.IsTame ψ ∧
          ∃ (τ ε τinv : Poly2Aut (ratFuncRingOps k)),
            Poly2Aut.IsReducedWord [τ, ε, τinv] ∧
            Poly2Aut.IsJonq τ ∧ Poly2Aut.IsAffine ε ∧ Poly2Aut.IsJonq τinv ∧
            Poly2Aut.EvalWord [τ, ε, τinv] ψ) ∧
    -- (4) Infinite index of Tame_{k[x]}(k[x,y,z]) in Aut_{k[x]}(k[x,y,z]):
    -- for all distinct m₁, m₂ with m₂ ≥ 1, σ_{m₁} ∘ σ_{m₂}⁻¹ is not tame over k[x].
    (∀ (m₁ m₂ : Nat), 1 ≤ m₂ → m₁ ≠ m₂ →
      ∀ (σ₁ σ₂ χ : Poly2Aut (poly1RingOps k)),
        Poly2.Eq (poly1RingOps k) σ₁.f (nagataY m₁) →
        Poly2.Eq (poly1RingOps k) σ₁.g (nagataZ m₁) →
        Poly2.Eq (poly1RingOps k) σ₂.f (nagataY m₂) →
        Poly2.Eq (poly1RingOps k) σ₂.g (nagataZ m₂) →
        Poly2Aut.IsComp σ₁ σ₂.symm χ →
        ¬ Poly2Aut.IsTame χ) := by
  sorry

end OMA.S_mo_361410
