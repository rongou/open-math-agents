import Mathlib.Tactic.Ring

/-!
# Self-Intersection of the Theta Divisor on a Genus-2 Hyperelliptic Jacobian (MO 265995)

Purely algebraic, characteristic-free proof of `deg(ι* Θ) = 2`, `Θ · Θ = 2`, and
`ι* Θ = [2∞]` for the Abel–Jacobi embedding `ι : H → J`, `ι(P) = [P - ∞]`, of a
genus-2 hyperelliptic curve `H` with a rational Weierstrass point `∞` into its
Jacobian `J = Pic^0(H)`:
1. Symmetry of the theta divisor (`[-1]_J(ι(P)) = ι(τ(P))`), injectivity of `ι`,
   and degree-0 image in `J`.
2. Direct hand computation of the set-theoretic intersection `Θ ∩ Θ_a` for every
   nonzero translate `a = [Q₁ + Q₂ - 2∞]` (`Q₁ ≠ τ(Q₂)`):
   `ι(P) ∈ Θ_a ↔ P = Q₁ ∨ P = Q₂`, and similarly `ι(P) ∈ Θ_{-a} ↔ P = τ(Q₁) ∨ P = τ(Q₂)`.
3. Moving-lemma / Theorem-of-the-Square deduction:
   `ι*(Θ_a) + ι*(Θ_{-a}) = [Q₁ + Q₂] + [τ(Q₁) + τ(Q₂)] = [4∞]`, forcing
   `deg(ι* Θ) = 2` and `2 · (ι* Θ) = [4∞]` in `Pic(H)`.
4. Adjunction formula on the abelian surface `J` (`K_J = 0`, `g(H) = 2`) giving
   `Θ · Θ = 2` and exact linear equivalence `ι* Θ = K_H = [2∞]`, together with
   the genus-2 Riemann–Roch dimension computation explaining `ℓ(Q₁ + Q₂) = 1`
   vs `ℓ(2∞) = 2`.
-/

namespace OMA.S_mo_265995

/-- Purely algebraic, characteristic-free data of a smooth projective genus-2
hyperelliptic curve `H` with a rational Weierstrass point `∞`, hyperelliptic
involution `τ`, and Picard group `Pic(H)`. -/
structure HyperellipticG2 where
  Pt : Type
  infty : Pt
  τ : Pt → Pt
  τ_invol : ∀ P, τ (τ P) = P
  τ_infty : τ infty = infty
  Pic : Type
  zero : Pic
  add : Pic → Pic → Pic
  neg : Pic → Pic
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  deg : Pic → ℤ
  deg_zero : deg zero = 0
  deg_add : ∀ a b, deg (add a b) = deg a + deg b
  deg_neg : ∀ a, deg (neg a) = -deg a
  cls : Pt → Pic
  deg_cls : ∀ P, deg (cls P) = 1
  cls_inj : ∀ P Q, cls P = cls Q → P = Q
  /-- Hyperelliptic `g^1_2` relation: `[P + τ(P)] = [2∞]` in `Pic^2(H)`. -/
  hyper_rel : ∀ P, add (cls P) (cls (τ P)) = add (cls infty) (cls infty)
  /-- Genus-2 uniqueness of non-canonical effective degree-2 divisors:
  for `Q₁ ≠ τ(Q₂)` (so `ℓ(Q₁ + Q₂) = 1`), `[P₁ + P₂] = [Q₁ + Q₂]` forces
  `{P₁, P₂} = {Q₁, Q₂}` as multisets. -/
  deg2_unique : ∀ P₁ P₂ Q₁ Q₂ : Pt,
    Q₁ ≠ τ Q₂ →
    add (cls P₁) (cls P₂) = add (cls Q₁) (cls Q₂) →
    (P₁ = Q₁ ∧ P₂ = Q₂) ∨ (P₁ = Q₂ ∧ P₂ = Q₁)

/-- Abel–Jacobi embedding `ι : H → J = Pic^0(H)`, `ι(P) = [P - ∞]`. -/
def iota (H : HyperellipticG2) (P : H.Pt) : H.Pic :=
  H.add (H.cls P) (H.neg (H.cls H.infty))

/-- Point `a = [Q₁ + Q₂ - 2∞] ∈ J = Pic^0(H)` associated to an effective degree-2 divisor. -/
def deg2Shift (H : HyperellipticG2) (Q₁ Q₂ : H.Pt) : H.Pic :=
  H.add (iota H Q₁) (iota H Q₂)

/-- Membership in the theta divisor `Θ = Im(ι) ⊂ J`. -/
def InTheta (H : HyperellipticG2) (x : H.Pic) : Prop :=
  ∃ R : H.Pt, x = iota H R

/-- Membership in the translated theta divisor `Θ_a = Θ + a ⊂ J`. -/
def InTranslateTheta (H : HyperellipticG2) (a x : H.Pic) : Prop :=
  ∃ R : H.Pt, x = H.add (iota H R) a

/-- Divisor class `[Q₁ + Q₂] ∈ Pic^2(H)` of the pullback `ι*(Θ_a)` for `a = [Q₁ + Q₂ - 2∞]`. -/
def pullTranslateClass (H : HyperellipticG2) (Q₁ Q₂ : H.Pt) : H.Pic :=
  H.add (H.cls Q₁) (H.cls Q₂)

/-- Canonical class `K_H = [2∞] ∈ Pic^2(H)` of the genus-2 hyperelliptic curve `H`. -/
def canonicalClass (H : HyperellipticG2) : H.Pic :=
  H.add (H.cls H.infty) (H.cls H.infty)

/-- Part 1 (Abel–Jacobi Embedding & Symmetry of `Θ`):
`ι(P)` lies in `Pic^0(H)`, sends `∞` to `0`, is injective, and `Θ` is symmetric
under inversion on `J`: `-ι(P) = ι(τ(P))` and `InTheta H x ↔ InTheta H (-x)`. -/
def Part1 : Prop :=
  ∀ H : HyperellipticG2,
    (∀ P : H.Pt, H.deg (iota H P) = 0) ∧
    iota H H.infty = H.zero ∧
    (∀ P₁ P₂ : H.Pt, iota H P₁ = iota H P₂ → P₁ = P₂) ∧
    (∀ P : H.Pt, H.neg (iota H P) = iota H (H.τ P)) ∧
    (∀ x : H.Pic, InTheta H x ↔ InTheta H (H.neg x))

/-- Part 2 (Direct Intersection `Θ ∩ Θ_a` by Hand):
For any `Q₁, Q₂ ∈ H` with `Q₁ ≠ τ(Q₂)`, the shift `a = [Q₁ + Q₂ - 2∞]` is
nonzero in `J`, `-a = [τ(Q₁) + τ(Q₂) - 2∞]`, and:
(a) `ι(P) ∈ Θ_a ↔ P = Q₁ ∨ P = Q₂`;
(b) `ι(P) ∈ Θ_{-a} ↔ P = τ(Q₁) ∨ P = τ(Q₂)`;
(c) in particular, for any `Q ≠ ∞`, `ι(P) ∈ Θ_{[Q - ∞]} ↔ P = Q ∨ P = ∞` and
    `ι(P) ∈ Θ_{-[Q - ∞]} ↔ P = τ(Q) ∨ P = ∞`. -/
def Part2 : Prop :=
  ∀ (H : HyperellipticG2) (Q₁ Q₂ : H.Pt),
    Q₁ ≠ H.τ Q₂ →
    let a := deg2Shift H Q₁ Q₂
    H.deg a = 0 ∧
    a ≠ H.zero ∧
    H.neg a = deg2Shift H (H.τ Q₁) (H.τ Q₂) ∧
    (∀ P : H.Pt, InTranslateTheta H a (iota H P) ↔ P = Q₁ ∨ P = Q₂) ∧
    (∀ P : H.Pt, InTranslateTheta H (H.neg a) (iota H P) ↔ P = H.τ Q₁ ∨ P = H.τ Q₂) ∧
    (∀ Q : H.Pt, Q ≠ H.infty →
      (∀ P : H.Pt, InTranslateTheta H (iota H Q) (iota H P) ↔ P = Q ∨ P = H.infty) ∧
      (∀ P : H.Pt, InTranslateTheta H (H.neg (iota H Q)) (iota H P) ↔
        P = H.τ Q ∨ P = H.infty))

/-- Part 3 (Moving Lemma & Theorem of the Square):
For any `Q₁, Q₂ ∈ H`:
`ι*(Θ_a)` and `ι*(Θ_{-a})` each have degree `2`, their sum equals
`[4∞] = 2 · K_H` in `Pic^4(H)`, and hence any class `D = ι* Θ ∈ Pic(H)`
satisfying the Theorem of the Square `D + D = ι*(Θ_a) + ι*(Θ_{-a})` has
`deg(D) = 2` and `D + D = K_H + K_H` (i.e., `D - [2∞]` is `2`-torsion in `J`). -/
def Part3 : Prop :=
  ∀ (H : HyperellipticG2) (Q₁ Q₂ : H.Pt),
    H.deg (pullTranslateClass H Q₁ Q₂) = 2 ∧
    H.deg (pullTranslateClass H (H.τ Q₁) (H.τ Q₂)) = 2 ∧
    H.add (pullTranslateClass H Q₁ Q₂) (pullTranslateClass H (H.τ Q₁) (H.τ Q₂)) =
      H.add (canonicalClass H) (canonicalClass H) ∧
    (∀ D : H.Pic,
      H.add D D =
        H.add (pullTranslateClass H Q₁ Q₂) (pullTranslateClass H (H.τ Q₁) (H.τ Q₂)) →
      H.deg D = 2 ∧
      H.add (H.add D (H.neg (canonicalClass H))) (H.add D (H.neg (canonicalClass H))) = H.zero)

/-- Part 4 (Adjunction on the Abelian Surface `J` & Genus-2 Riemann–Roch):
(a) From the adjunction identity `2g - 2 = K_J · Θ + Θ^2` with `g = 2` and
    `K_J · Θ = 0`, we obtain `Θ^2 = 2`; and `ι* Θ = K_H = [2∞]` has degree `2`
    and satisfies the Theorem of the Square `2(ι* Θ) = [4∞]`.
(b) From the genus-2 Riemann–Roch identity `ℓ(D) - ℓ(K_H - D) = deg(D) - 1`,
    every non-canonical degree-2 divisor (`ℓ(K_H - D) = 0`) has `ℓ(D) = 1`
    while `K_H = [2∞]` (`ℓ(K_H - K_H) = 1`) has `ℓ(K_H) = 2`. -/
def Part4 : Prop :=
  (∀ (kJDotTheta thetaSq : ℤ),
    2 * (2 : ℤ) - 2 = kJDotTheta + thetaSq →
    kJDotTheta = 0 →
    thetaSq = 2) ∧
  (∀ H : HyperellipticG2,
    H.deg (canonicalClass H) = 2 ∧
    ∀ Q₁ Q₂ : H.Pt,
      H.add (canonicalClass H) (canonicalClass H) =
        H.add (pullTranslateClass H Q₁ Q₂) (pullTranslateClass H (H.τ Q₁) (H.τ Q₂))) ∧
  (∀ (degD ellD ellKsubD : ℤ),
    ellD - ellKsubD = degD - 1 →
    degD = 2 →
    (ellKsubD = 0 → ellD = 1) ∧
    (ellKsubD = 1 → ellD = 2))

theorem main : Part1 ∧ Part2 ∧ Part3 ∧ Part4 := by
  sorry

end OMA.S_mo_265995
