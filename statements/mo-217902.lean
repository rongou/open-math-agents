import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Algebra.Ring.Subring.Defs

/-!
# Relationship between the conductor of an order and the conductor of a number field extension

Formalizes the algebraic and class-field-theoretic relationship between the conductor ideal
$\mathfrak{f}_{\mathcal{O}} = (\mathcal{O} : R)$ of an order $\mathcal{O} \subseteq R$ and
the defining moduli / conductor $\mathfrak{f}_{H_{\mathcal{O}}/K}$ of the associated ring class
extension (MathOverflow 217902, including Franz Lemmermeyer's strict-divisibility example
$\mathbb{Z}[2i] \subset \mathbb{Z}[i]$ and the complete classification for Gaussian orders
$\mathbb{Z}[fi] \subset \mathbb{Z}[i]$):

1. **Order conductor universal property**: $\mathfrak{f}_{\mathcal{O}} = (\mathcal{O} : R)$ is the
   largest ideal of $R$ contained in $\mathcal{O}$, equals $(1)$ iff $\mathcal{O} = R$, and the
   ring-class congruence predicate $\exists u \in R^\times,\, u x \in \mathcal{O}$ depends only on
   the residue class of $x$ modulo $\mathfrak{f}_{\mathcal{O}}$.
2. **Class-field-theoretic conductor divisibility ($\mathfrak{f}(H_{\mathcal{O}}/K) \mid \mathfrak{f}_{\mathcal{O}}$)**:
   $\mathfrak{f}_{\mathcal{O}}$ is always a defining modulus for the ring-class congruence subgroup
   $P_{K,\mathcal{O}}(\mathfrak{f}_{\mathcal{O}})$, defining moduli are downward-closed under ideal
   inclusion (upward-closed under divisibility), and the CFT conductor is trivial ($(1)$) iff every
   element of $R$ coprime to $\mathfrak{f}_{\mathcal{O}}$ is a unit-multiple of an element of
   $\mathcal{O}$.
3. **Complete classification for Gaussian orders $\mathcal{O}_f = \mathbb{Z}[fi] \subset \mathbb{Z}[i]$**:
   for every $f \ge 1$, $\mathfrak{f}_{\mathcal{O}_f} = (f)$, $z \in \mathbb{Z}[i]^\times \cdot \mathcal{O}_f$
   iff $f \mid \operatorname{Re}(z)$ or $f \mid \operatorname{Im}(z)$, and $(1)$ is a defining
   modulus for $\mathcal{O}_f$ iff $f \in \{1, 2\}$.
4. **Strict divisibility vs. exact equality**:
   - For $f = 2$, $\mathfrak{f}_{\mathbb{Z}[2i]} = (2) \neq (1)$ yet $(1)$ is a defining modulus
     (strict divisibility $\mathfrak{f}(H_{\mathbb{Z}[2i]}/\mathbb{Q}(i)) = (1) \subsetneq (2)$).
   - For $f = 3$, $(3)$ is a maximal ideal of $\mathbb{Z}[i]$ and is the unique defining modulus
     dividing $(3)$ (exact equality $\mathfrak{f}(H_{\mathbb{Z}[3i]}/\mathbb{Q}(i)) = (3)$).
-/

namespace OMA.S_mo_217902

/-- The conductor ideal `(O : R) = {x ∈ R | ∀ r ∈ R, x * r ∈ O}` of a subring (order) `O ⊆ R`. -/
def orderConductor {R : Type} [CommRing R] (O : Subring R) : Ideal R where
  carrier := {x : R | ∀ r : R, x * r ∈ O}
  add_mem' {a b} ha hb r := by
    rw [add_mul]
    exact O.add_mem (ha r) (hb r)
  zero_mem' r := by
    rw [zero_mul]
    exact O.zero_mem
  smul_mem' c {x} hx r := by
    show (c * x) * r ∈ O
    rw [mul_comm c x, mul_assoc]
    exact hx (c * r)

/-- The principal ideal `(a) = {r * a | r ∈ R}` in a commutative ring `R`. -/
def principalIdeal {R : Type} [CommRing R] (a : R) : Ideal R where
  carrier := {x : R | ∃ r : R, x = r * a}
  add_mem' {x y} hx hy := by
    obtain ⟨r, rfl⟩ := hx
    obtain ⟨s, rfl⟩ := hy
    exact ⟨r + s, (add_mul r s a).symm⟩
  zero_mem' := ⟨0, (zero_mul a).symm⟩
  smul_mem' c {x} hx := by
    obtain ⟨r, rfl⟩ := hx
    exact ⟨c * r, (mul_assoc c r a).symm⟩

/-- An ideal `M` of `R` is a defining modulus for the ring-class congruence subgroup of `O ⊆ R`
if every element `x ∈ R` coprime to the order conductor `orderConductor O` that satisfies
`x ≡ 1 (mod M)` generates a principal ideal with a generator in `O` (i.e. `u * x ∈ O` for some
global unit `u : Rˣ`). -/
def IsDefiningModulus {R : Type} [CommRing R] (O : Subring R) (M : Ideal R) : Prop :=
  ∀ x : R, IsUnit (Ideal.Quotient.mk (orderConductor O) x) →
    Ideal.Quotient.mk M x = 1 → ∃ u : Rˣ, (u : R) * x ∈ O

/-- An ideal `I` of `R` is maximal if `I ≠ (1)` and the only ideals containing `I` are `I` and `(1)`. -/
def IsMaximalIdeal {R : Type} [CommRing R] (I : Ideal R) : Prop :=
  I ≠ principalIdeal (1 : R) ∧ ∀ J : Ideal R, I ≤ J → J = I ∨ J = principalIdeal (1 : R)

/-- The ring of Gaussian integers `ℤ[i] = {a + b i | a, b ∈ ℤ}`. -/
structure GaussInt where
  re : Int
  im : Int

namespace GaussInt

instance : Zero GaussInt := ⟨⟨0, 0⟩⟩
instance : One GaussInt := ⟨⟨1, 0⟩⟩
instance : Add GaussInt := ⟨fun z w => ⟨z.re + w.re, z.im + w.im⟩⟩
instance : Neg GaussInt := ⟨fun z => ⟨-z.re, -z.im⟩⟩
instance : Sub GaussInt := ⟨fun z w => ⟨z.re - w.re, z.im - w.im⟩⟩
instance : Mul GaussInt := ⟨fun z w => ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩⟩

instance : CommRing GaussInt where
  add_assoc a b c := by
    cases a; cases b; cases c
    exact congrArg₂ GaussInt.mk (Int.add_assoc _ _ _) (Int.add_assoc _ _ _)
  zero_add a := by
    cases a
    exact congrArg₂ GaussInt.mk (Int.zero_add _) (Int.zero_add _)
  add_zero a := by
    cases a
    exact congrArg₂ GaussInt.mk (Int.add_zero _) (Int.add_zero _)
  nsmul n a := ⟨(n : Int) * a.re, (n : Int) * a.im⟩
  nsmul_zero a := by
    cases a
    exact congrArg₂ GaussInt.mk (Int.zero_mul _) (Int.zero_mul _)
  nsmul_succ n a := by
    cases a with | mk r i =>
    refine congrArg₂ GaussInt.mk ?_ ?_
    · show ((n + 1 : Nat) : Int) * r = (n : Int) * r + r
      rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
    · show ((n + 1 : Nat) : Int) * i = (n : Int) * i + i
      rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
  zsmul n a := ⟨n * a.re, n * a.im⟩
  zsmul_zero' a := by
    cases a
    exact congrArg₂ GaussInt.mk (Int.zero_mul _) (Int.zero_mul _)
  zsmul_succ' n a := by
    cases a with | mk r i =>
    refine congrArg₂ GaussInt.mk ?_ ?_
    · show (↑(n + 1) : Int) * r = (↑n : Int) * r + r
      rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
    · show (↑(n + 1) : Int) * i = (↑n : Int) * i + i
      rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
  zsmul_neg' n a := by
    cases a with | mk r i =>
    refine congrArg₂ GaussInt.mk ?_ ?_
    · show Int.negSucc n * r = -(((n + 1 : Nat) : Int) * r)
      rw [Int.negSucc_eq, Int.neg_mul, Int.natCast_add, Int.natCast_one]
    · show Int.negSucc n * i = -(((n + 1 : Nat) : Int) * i)
      rw [Int.negSucc_eq, Int.neg_mul, Int.natCast_add, Int.natCast_one]
  sub_eq_add_neg a b := by
    cases a; cases b
    exact congrArg₂ GaussInt.mk Int.sub_eq_add_neg Int.sub_eq_add_neg
  neg_add_cancel a := by
    cases a
    exact congrArg₂ GaussInt.mk (Int.add_left_neg _) (Int.add_left_neg _)
  add_comm a b := by
    cases a; cases b
    exact congrArg₂ GaussInt.mk (Int.add_comm _ _) (Int.add_comm _ _)
  mul_assoc a b c := by
    cases a with | mk a1 a2 =>
    cases b with | mk b1 b2 =>
    cases c with | mk c1 c2 =>
    refine congrArg₂ GaussInt.mk ?_ ?_
    · show (a1 * b1 - a2 * b2) * c1 - (a1 * b2 + a2 * b1) * c2 =
        a1 * (b1 * c1 - b2 * c2) - a2 * (b1 * c2 + b2 * c1)
      rw [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add]
      rw [Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
      omega
    · show (a1 * b1 - a2 * b2) * c2 + (a1 * b2 + a2 * b1) * c1 =
        a1 * (b1 * c2 + b2 * c1) + a2 * (b1 * c1 - b2 * c2)
      rw [Int.sub_mul, Int.add_mul, Int.mul_add, Int.mul_sub]
      rw [Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
      omega
  one_mul a := by
    cases a with | mk r i =>
    refine congrArg₂ GaussInt.mk ?_ ?_
    · show 1 * r - 0 * i = r; rw [Int.one_mul, Int.zero_mul, Int.sub_zero]
    · show 1 * i + 0 * r = i; rw [Int.one_mul, Int.zero_mul, Int.add_zero]
  mul_one a := by
    cases a with | mk r i =>
    refine congrArg₂ GaussInt.mk ?_ ?_
    · show r * 1 - i * 0 = r; rw [Int.mul_one, Int.mul_zero, Int.sub_zero]
    · show r * 0 + i * 1 = i; rw [Int.mul_zero, Int.mul_one, Int.zero_add]
  left_distrib a b c := by
    cases a with | mk a1 a2 =>
    cases b with | mk b1 b2 =>
    cases c with | mk c1 c2 =>
    refine congrArg₂ GaussInt.mk ?_ ?_
    · show a1 * (b1 + c1) - a2 * (b2 + c2) = (a1 * b1 - a2 * b2) + (a1 * c1 - a2 * c2)
      rw [Int.mul_add, Int.mul_add]; omega
    · show a1 * (b2 + c2) + a2 * (b1 + c1) = (a1 * b2 + a2 * b1) + (a1 * c2 + a2 * c1)
      rw [Int.mul_add, Int.mul_add]; omega
  right_distrib a b c := by
    cases a with | mk a1 a2 =>
    cases b with | mk b1 b2 =>
    cases c with | mk c1 c2 =>
    refine congrArg₂ GaussInt.mk ?_ ?_
    · show (a1 + b1) * c1 - (a2 + b2) * c2 = (a1 * c1 - a2 * c2) + (b1 * c1 - b2 * c2)
      rw [Int.add_mul, Int.add_mul]; omega
    · show (a1 + b1) * c2 + (a2 + b2) * c1 = (a1 * c2 + a2 * c1) + (b1 * c2 + b2 * c1)
      rw [Int.add_mul, Int.add_mul]; omega
  zero_mul a := by
    cases a with | mk r i =>
    refine congrArg₂ GaussInt.mk ?_ ?_
    · show 0 * r - 0 * i = 0; rw [Int.zero_mul, Int.zero_mul, Int.sub_self]
    · show 0 * i + 0 * r = 0; rw [Int.zero_mul, Int.zero_mul, Int.add_zero]
  mul_zero a := by
    cases a with | mk r i =>
    refine congrArg₂ GaussInt.mk ?_ ?_
    · show r * 0 - i * 0 = 0; rw [Int.mul_zero, Int.mul_zero, Int.sub_self]
    · show r * 0 + i * 0 = 0; rw [Int.mul_zero, Int.mul_zero, Int.add_zero]
  mul_comm a b := by
    cases a with | mk a1 a2 =>
    cases b with | mk b1 b2 =>
    refine congrArg₂ GaussInt.mk ?_ ?_
    · show a1 * b1 - a2 * b2 = b1 * a1 - b2 * a2
      rw [Int.mul_comm a1 b1, Int.mul_comm a2 b2]
    · show a1 * b2 + a2 * b1 = b1 * a2 + b2 * a1
      rw [Int.mul_comm a1 b2, Int.mul_comm a2 b1, Int.add_comm]

end GaussInt

/-- The quadratic order `𝒪_f = ℤ[f i] = {a + b i ∈ ℤ[i] | f ∣ b}` of conductor `f` in `ℤ[i]`. -/
def gaussOrder (f : Nat) : Subring GaussInt where
  carrier := {z : GaussInt | (f : Int) ∣ z.im}
  mul_mem' {a b} ha hb := by
    obtain ⟨k, hk⟩ := ha
    obtain ⟨l, hl⟩ := hb
    refine ⟨a.re * l + k * b.re, ?_⟩
    show a.re * b.im + a.im * b.re = (f : Int) * (a.re * l + k * b.re)
    rw [hk, hl]
    calc a.re * ((f : Int) * l) + (f : Int) * k * b.re
        = (f : Int) * (a.re * l) + (f : Int) * (k * b.re) := by
          rw [← Int.mul_assoc, Int.mul_comm a.re (f : Int), Int.mul_assoc, Int.mul_assoc]
      _ = (f : Int) * (a.re * l + k * b.re) := (Int.mul_add _ _ _).symm
  one_mem' := ⟨0, (Int.mul_zero _).symm⟩
  add_mem' {a b} ha hb := by
    obtain ⟨k, hk⟩ := ha
    obtain ⟨l, hl⟩ := hb
    exact ⟨k + l, by show a.im + b.im = (f : Int) * (k + l); rw [hk, hl, Int.mul_add]⟩
  zero_mem' := ⟨0, (Int.mul_zero _).symm⟩
  neg_mem' {a} ha := by
    obtain ⟨k, hk⟩ := ha
    exact ⟨-k, by show -a.im = (f : Int) * (-k); rw [hk, Int.mul_neg]⟩

/-- **Main Theorem (MathOverflow 217902)**:
Complete characterization of the relationship between the conductor ideal `orderConductor O`
of an order `O ⊆ R` and the class-field-theoretic defining moduli of its ring-class congruence
subgroup, together with the full classification for all Gaussian orders `ℤ[f i] ⊂ ℤ[i]`,
Franz Lemmermeyer's strict-divisibility witness `f = 2`, and the exact-equality witness `f = 3`. -/
theorem main :
    -- (1) Universal property, maximality, and mod-conductor invariance of `orderConductor O`
    (∀ (R : Type) [CommRing R] (O : Subring R),
      (∀ I : Ideal R, I ≤ orderConductor O ↔ ∀ x ∈ I, x ∈ O) ∧
      (orderConductor O = principalIdeal (1 : R) ↔ ∀ r : R, r ∈ O) ∧
      (∀ x y : R,
        Ideal.Quotient.mk (orderConductor O) x = Ideal.Quotient.mk (orderConductor O) y →
        ((∃ u : Rˣ, (u : R) * x ∈ O) ↔ (∃ u : Rˣ, (u : R) * y ∈ O)))) ∧
    -- (2) CFT conductor divisibility: `orderConductor O` is always a defining modulus
    (∀ (R : Type) [CommRing R] (O : Subring R),
      IsDefiningModulus O (orderConductor O) ∧
      (∀ M₁ M₂ : Ideal R, M₂ ≤ M₁ → IsDefiningModulus O M₁ → IsDefiningModulus O M₂) ∧
      (IsDefiningModulus O (principalIdeal (1 : R)) ↔
        ∀ x : R, IsUnit (Ideal.Quotient.mk (orderConductor O) x) →
          ∃ u : Rˣ, (u : R) * x ∈ O)) ∧
    -- (3) Complete classification for Gaussian orders `𝒪_f = ℤ[f i] ⊂ ℤ[i]` (`f ≥ 1`)
    (∀ f : Nat, 1 ≤ f →
      orderConductor (gaussOrder f) = principalIdeal (⟨(f : Int), 0⟩ : GaussInt) ∧
      (∀ z : GaussInt,
        (∃ u : GaussIntˣ, (u : GaussInt) * z ∈ gaussOrder f) ↔
          ((f : Int) ∣ z.re ∨ (f : Int) ∣ z.im)) ∧
      (IsDefiningModulus (gaussOrder f) (principalIdeal (1 : GaussInt)) ↔ (f = 1 ∨ f = 2))) ∧
    -- (4) Strict divisibility at `f = 2` vs. exact equality at `f = 3`
    (orderConductor (gaussOrder 2) ≠ principalIdeal (1 : GaussInt) ∧
      IsDefiningModulus (gaussOrder 2) (principalIdeal (1 : GaussInt))) ∧
    (IsMaximalIdeal (principalIdeal (⟨3, 0⟩ : GaussInt)) ∧
      ∀ M : Ideal GaussInt, orderConductor (gaussOrder 3) ≤ M →
        (IsDefiningModulus (gaussOrder 3) M ↔ M = orderConductor (gaussOrder 3))) := by
  sorry

end OMA.S_mo_217902
