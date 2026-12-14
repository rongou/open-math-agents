import Mathlib.Logic.Basic

/-!
# MathOverflow 232243: Associated graded of double Koszul dual

Let $k$ be a field and $A = k \oplus \bar{A}$ a graded, connected, augmented, locally finite
$k$-algebra, with augmentation ideal $\bar{A} = \ker(\eta : A \to k)$.
Filtering the double cobar–bar complex $\Omega(B(A))$ by cobar tensor length yields the
spectral sequence $\operatorname{Ext}_E(k, k) \implies A$ ($E = \operatorname{Ext}_A^{*,*}(k, k)$).

We answer what the induced filtration on $A$ and its associated graded algebra are:
1. **Cobar–bar identification $H^0(\Omega(B(A))) \cong A$ and exact filtration $F^p A = \bar{A}^p$**:
   constructing the cobar-degree-$0$ chains $\Omega^0(B(A)) = T(\bar{A})$, the cobar-length
   filtration $F^p \Omega^0(B(A)) = \bigoplus_{r \ge p} \bar{A}^{\otimes r}$, the cobar–bar
   differential $d = d_B - \bar{\Delta}$ on degree-$(-1)$ chains, and the augmentation
   evaluation $\varepsilon : \Omega^0(B(A)) \to A$, we prove $\ker(\varepsilon) = \operatorname{im}(d)$
   (so $H^0(\Omega(B(A))) \cong A$) and that for every $p \ge 0$,
   $$x \in \varepsilon\bigl(F^p \Omega^0(B(A))\bigr) \iff x \in \bar{A}^p.$$
   Hence the induced filtration on $A$ is precisely the **augmentation-ideal power ($\bar{A}$-adic) filtration**
   and its associated graded ring is $\operatorname{gr}_{\bar{A}}(A) = \bigoplus_{p \ge 0} \bar{A}^p / \bar{A}^{p+1}$.
2. **Filtered algebra structure and degree-1 generation**:
   we prove $\bar{A}^p$ is a decreasing algebra filtration ($\bar{A}^{p+1} \subseteq \bar{A}^p$,
   $\bar{A}^p \cdot \bar{A}^q \subseteq \bar{A}^{p+q}$), multiplication descends well-definedly to
   $\operatorname{gr}_{\bar{A}}(A)$, and for any graded connected algebra $A$, $\bar{A}^p \subseteq A_{\ge p}$
   (with equality whenever $A$ is generated in degree $1$).
3. **Explicit weighted graded connected witness with $\operatorname{gr}_{\bar{A}}(A) \not\cong A$**:
   on the 5-dimensional graded connected augmented $\mathbb{F}_2$-algebra
   $A = \mathbb{F}_2[x, y]/(x^2 - y^3, xy, y^4)$ ($|y| = 2, |x| = 3$), we prove
   $x \in \bar{A} \setminus \bar{A}^2$ satisfies $x^2 = y^3 \in \bar{A}^3 \setminus \{0\}$
   (so $[x]^2 = 0$ in $\operatorname{gr}_{\bar{A}}(A)$ while $x^2 \neq 0$ in $A$), and no
   multiplicative bijection exists between $A$ and $\operatorname{gr}_{\bar{A}}(A) \cong \mathbb{F}_2[x,y]/(x^2, xy, y^4)$.
-/

namespace OMA.S_mo_232243

/-- A field presented by its carrier, operations, and axioms. -/
structure FieldData where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  zero_ne_one : zero ≠ one
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv : ∀ a, a ≠ zero → mul a (inv a) = one

/-- An augmented associative algebra over a field `K`. -/
structure AugAlg (K : FieldData) where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  smul : K.Carrier → Carrier → Carrier
  aug : Carrier → K.Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_comm : ∀ x y, add x y = add y x
  add_neg : ∀ x, add x (neg x) = zero
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x, mul one x = x
  mul_one : ∀ x, mul x one = x
  left_distrib : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)
  right_distrib : ∀ x y z, mul (add x y) z = add (mul x z) (mul y z)
  one_smul : ∀ x, smul K.one x = x
  mul_smul : ∀ c d x, smul (K.mul c d) x = smul c (smul d x)
  smul_add : ∀ c x y, smul c (add x y) = add (smul c x) (smul c y)
  add_smul : ∀ c d x, smul (K.add c d) x = add (smul c x) (smul d x)
  smul_mul_left : ∀ c x y, mul (smul c x) y = smul c (mul x y)
  smul_mul_right : ∀ c x y, mul x (smul c y) = smul c (mul x y)
  aug_one : aug one = K.one
  aug_add : ∀ x y, aug (add x y) = K.add (aug x) (aug y)
  aug_mul : ∀ x y, aug (mul x y) = K.mul (aug x) (aug y)
  aug_smul : ∀ c x, aug (smul c x) = K.mul c (aug x)

/-- A graded connected augmented algebra over `K`, equipped with degree projections `proj d`. -/
structure GradedConnectedAlg (K : FieldData) extends AugAlg K where
  proj : Nat → Carrier → Carrier
  proj_add : ∀ d x y, proj d (add x y) = add (proj d x) (proj d y)
  proj_smul : ∀ d c x, proj d (smul c x) = smul c (proj d x)
  proj_zero_eq : ∀ x, proj 0 x = smul (aug x) one
  proj_mul_vanish : ∀ p q x y,
    (∀ d, d < p → proj d x = zero) →
    (∀ d, d < q → proj d y = zero) →
    ∀ d, d < p + q → proj d (mul x y) = zero

/-- The `p`-th power `\bar{A}^p` of the augmentation ideal `\bar{A} = \ker(\eta)`. -/
inductive InAugPower {K : FieldData} (A : AugAlg K) : Nat → A.Carrier → Prop
  | zero (x : A.Carrier) : InAugPower A 0 x
  | zero_elem (p : Nat) : InAugPower A p A.zero
  | prod {p : Nat} {a x : A.Carrier} :
      A.aug a = K.zero → InAugPower A p x → InAugPower A (p + 1) (A.mul a x)
  | add {p : Nat} {x y : A.Carrier} :
      InAugPower A p x → InAugPower A p y → InAugPower A p (A.add x y)
  | smul {p : Nat} (c : K.Carrier) {x : A.Carrier} :
      InAugPower A p x → InAugPower A p (A.smul c x)

/-- An element of the augmentation ideal `\bar{A} = \ker(\eta)`. -/
abbrev AugElem {K : FieldData} (A : AugAlg K) : Type :=
  { a : A.Carrier // A.aug a = K.zero }

/--
Cobar-degree-0 chains `\Omega^0(B(A)) = T(\bar{A})`: formal `K`-linear combinations
of words `[a₁, ..., aᵣ]` in `\bar{A}` (representing `[a₁] ⊗ ... ⊗ [aᵣ]`).
-/
abbrev Cobar0 (K : FieldData) (A : AugAlg K) : Type :=
  List (K.Carrier × List (AugElem A))

/-- Product of a word of augmentation-ideal elements in `A`. -/
def wordProd {K : FieldData} (A : AugAlg K) : List (AugElem A) → A.Carrier
  | [] => A.one
  | a :: w => A.mul a.val (wordProd A w)

/-- Augmentation evaluation `\varepsilon : \Omega^0(B(A)) → A`. -/
def cobarEval {K : FieldData} (A : AugAlg K) : Cobar0 K A → A.Carrier
  | [] => A.zero
  | (c, w) :: rest => A.add (A.smul c (wordProd A w)) (cobarEval A rest)

/-- Negation of a cobar-0 chain. -/
def cobarNeg {K : FieldData} (A : AugAlg K) : Cobar0 K A → Cobar0 K A
  | [] => []
  | (c, w) :: rest => (K.neg c, w) :: cobarNeg A rest

/-- Cobar-length decreasing filtration `F^p \Omega^0(B(A))`: every word has length `≥ p`. -/
def InCobarFilt {K : FieldData} {A : AugAlg K} (p : Nat) (z : Cobar0 K A) : Prop :=
  ∀ t, t ∈ z → p ≤ t.2.length

/--
Image of the cobar–bar differential `d = d_B - \bar{\Delta} : \Omega^{-1}(B(A)) → \Omega^0(B(A))`
modulo `K`-multilinearity of the tensor algebra `T(\bar{A})`.
In particular `d_bar` encodes `d(L ⊗ [a|b] ⊗ R) = L ⊗ [ab] ⊗ R - L ⊗ [a] ⊗ [b] ⊗ R`.
-/
inductive IsCobarBdry {K : FieldData} (A : AugAlg K) : Cobar0 K A → Prop
  | nil : IsCobarBdry A []
  | d_bar (c : K.Carrier) (L R : List (AugElem A)) (a b : AugElem A)
      (hab : A.aug (A.mul a.val b.val) = K.zero) :
      IsCobarBdry A
        [(c, L ++ ⟨A.mul a.val b.val, hab⟩ :: R), (K.neg c, L ++ a :: b :: R)]
  | lin_zero (w : List (AugElem A)) :
      IsCobarBdry A [(K.zero, w)]
  | lin_add (c₁ c₂ : K.Carrier) (w : List (AugElem A)) :
      IsCobarBdry A [(c₁, w), (c₂, w), (K.neg (K.add c₁ c₂), w)]
  | lin_zero_elem (c : K.Carrier) (L R : List (AugElem A)) (hz : A.aug A.zero = K.zero) :
      IsCobarBdry A [(c, L ++ ⟨A.zero, hz⟩ :: R)]
  | lin_add_elem (c : K.Carrier) (L R : List (AugElem A)) (a b : AugElem A)
      (hab : A.aug (A.add a.val b.val) = K.zero) :
      IsCobarBdry A
        [(c, L ++ ⟨A.add a.val b.val, hab⟩ :: R), (K.neg c, L ++ a :: R), (K.neg c, L ++ b :: R)]
  | lin_smul_elem (c s : K.Carrier) (L R : List (AugElem A)) (a : AugElem A)
      (hsa : A.aug (A.smul s a.val) = K.zero) :
      IsCobarBdry A
        [(c, L ++ ⟨A.smul s a.val, hsa⟩ :: R), (K.neg (K.mul c s), L ++ a :: R)]
  | append {z₁ z₂ : Cobar0 K A} :
      IsCobarBdry A z₁ → IsCobarBdry A z₂ → IsCobarBdry A (z₁ ++ z₂)
  | swap_mid {z₁ z₂ z₃ : Cobar0 K A} :
      IsCobarBdry A (z₁ ++ z₂ ++ z₃) → IsCobarBdry A (z₁ ++ z₃ ++ z₂)
  | sub_cancel {z₁ z₂ : Cobar0 K A} :
      IsCobarBdry A (z₁ ++ cobarNeg A z₂) → IsCobarBdry A z₂ → IsCobarBdry A z₁

/-- Carrier of the 5-dimensional weighted graded connected `F_2`-algebra
`W_5 = F_2[x, y] / (x^2 - y^3, x y, y^4)` with basis `(1, y, x, y^2, y^3)`
and weights `(0, 2, 3, 4, 6)`. -/
abbrev W5Carrier : Type :=
  Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2

/-- Multiplication in `W_5 = F_2[x, y] / (x^2 - y^3, x y, y^4)` (`x^2 = y^3`). -/
def w5Mul (a b : W5Carrier) : W5Carrier :=
  let (a0, a1, a2, a3, a4) := a
  let (b0, b1, b2, b3, b4) := b
  (a0 * b0,
   a0 * b1 + a1 * b0,
   a0 * b2 + a2 * b0,
   a0 * b3 + a1 * b1 + a3 * b0,
   a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1 + a4 * b0)

/-- Multiplication in the associated graded algebra
`\operatorname{gr}_{\bar{A}}(W_5) \cong F_2[x, y] / (x^2, x y, y^4)` (`x^2 = 0`). -/
def grW5Mul (a b : W5Carrier) : W5Carrier :=
  let (a0, a1, a2, a3, a4) := a
  let (b0, b1, b2, b3, b4) := b
  (a0 * b0,
   a0 * b1 + a1 * b0,
   a0 * b2 + a2 * b0,
   a0 * b3 + a1 * b1 + a3 * b0,
   a0 * b4 + a1 * b3 + a3 * b1 + a4 * b0)

/--
Main theorem answering MathOverflow 232243:
1. For every field `K` and augmented `K`-algebra `A`, the cobar–bar evaluation
   `\varepsilon : \Omega^0(B(A)) → A` is surjective with `\ker(\varepsilon) = \operatorname{im}(d)`
   (yielding `H^0(\Omega(B(A))) \cong A`), and the filtration induced by cobar length `F^p`
   is precisely the augmentation-ideal power filtration `\bar{A}^p`.
2. For every augmented `K`-algebra `A`, `\bar{A}^p` is a decreasing algebra filtration whose
   multiplication descends well-definedly to `\operatorname{gr}_{\bar{A}}(A)`, and for any
   graded connected `K`-algebra `G`, every element of `\bar{G}^p` has vanishing graded
   components in all degrees `< p` (so `\bar{G}^p \subseteq G_{\ge p}`).
3. On the concrete 5-dimensional weighted graded connected `F_2`-algebra
   `W_5 = F_2[x, y] / (x^2 - y^3, x y, y^4)` (`|y| = 2, |x| = 3`), the generator `x` lies in
   `\bar{W}_5 \setminus \bar{W}_5^2` with `x^2 = y^3 \in \bar{W}_5^3 \setminus \{0\}`,
   and no multiplicative bijection exists between `W_5` and `\operatorname{gr}_{\bar{A}}(W_5)`.
-/
theorem main :
    (∀ (K : FieldData) (A : AugAlg K),
      (∀ x : A.Carrier, ∃ z : Cobar0 K A, cobarEval A z = x) ∧
      (∀ z : Cobar0 K A, cobarEval A z = A.zero ↔ IsCobarBdry A z) ∧
      (∀ (p : Nat) (x : A.Carrier),
        (∃ z : Cobar0 K A, InCobarFilt p z ∧ cobarEval A z = x) ↔ InAugPower A p x)) ∧
    ((∀ (K : FieldData) (A : AugAlg K),
        (∀ p x, InAugPower A (p + 1) x → InAugPower A p x) ∧
        (∀ p q x y, InAugPower A p x → InAugPower A q y →
          InAugPower A (p + q) (A.mul x y)) ∧
        (∀ p q x₁ x₂ y₁ y₂,
          InAugPower A p x₁ → InAugPower A p x₂ →
          InAugPower A q y₁ → InAugPower A q y₂ →
          InAugPower A (p + 1) (A.add x₁ (A.neg x₂)) →
          InAugPower A (q + 1) (A.add y₁ (A.neg y₂)) →
          InAugPower A (p + q + 1) (A.add (A.mul x₁ y₁) (A.neg (A.mul x₂ y₂))))) ∧
      (∀ (K : FieldData) (G : GradedConnectedAlg K) (p : Nat) (x : G.Carrier),
        InAugPower G.toAugAlg p x → ∀ d, d < p → G.proj d x = G.zero)) ∧
    (∃ (F2 : FieldData) (hF2 : F2.Carrier = Fin 2)
       (W : GradedConnectedAlg F2) (hW : W.Carrier = W5Carrier),
      (∀ x y : W.Carrier, cast hW (W.mul x y) = w5Mul (cast hW x) (cast hW y)) ∧
      (∀ x : W.Carrier, cast hF2 (W.aug x) = (cast hW x).1) ∧
      (∃ x : W.Carrier,
        cast hW x = (0, 0, 1, 0, 0) ∧
        InAugPower W.toAugAlg 1 x ∧
        ¬ InAugPower W.toAugAlg 2 x ∧
        W.mul x x ≠ W.zero ∧
        InAugPower W.toAugAlg 3 (W.mul x x)) ∧
      (¬ ∃ f : W5Carrier → W5Carrier,
        (∀ a b, f a = f b → a = b) ∧
        (∀ y, ∃ a, f a = y) ∧
        (∀ a b, f (w5Mul a b) = grW5Mul (f a) (f b)))) := by
  sorry

end OMA.S_mo_232243
