import Mathlib

/-!
# An explicit primitive for a vanishing Kummer cup
https://mathoverflow.net/questions/333668

We work directly in the continuous inhomogeneous cochain model. Write the
discrete coefficient group A = μ_p additively (scalar multiplication is
raising to a power). Its action is trivial since the roots are rational.
Thus degree-one cocycles are characters, degree-one boundaries vanish,
and the cup representative is (x,y) ↦ u(x) • v(y), with v representing η.
Its class is zero precisely when it lies in the image of the differential
below.

The last sentence of the live post asks for an explicit coboundary when
the cup vanishes. Its v denotes η. By the invariant pairing stated there,
the arithmetic input is precisely eval a = 0. For nonzero u take E fixed
by ker u. In mixed characteristic, in additive notation B is the multiplicative group of the
algebraic closure, j includes the rational roots of unity, and readRoot
reads their coordinates (its values elsewhere never matter). The orbit
maps are locally constant. Take a = p • r in K with j(v g) = g r - r.
The only local class field theory input is the norm subgroup theorem
for E/K: on K units (all nonzero field elements), the kernel of u after
reciprocity equals the image of the norm. This is stated uniformly for
all base elements, independently of η and of any cochain.

Choose any z in E of norm a and any p-th root s of z. The formula below
uses only conjugates of s and their Galois translates. We prove that the
ratios lie in μ_p, that their sum recovers v, and that their negative
first moment gives the required continuous primitive, including at p = 2.
Restricting it to ker u and extending by zero gives L directly.
In equal characteristic p the geometric group of p-th roots is trivial,
so the zero-v clause suffices without any Kummer isomorphism.
The separate character criterion remains valid even without field data.
-/

namespace OMA.S_mo_333668
variable {G A : Type*} [Group G] [TopologicalSpace G] [AddCommGroup A]
  {p : ℕ} [Fact p.Prime] [Module (ZMod p) A]

def CharMap {B : Type*} [AddCommGroup B] (f : G → B) : Prop :=
  IsLocallyConstant f ∧ ∀ x y, f (x * y) = f x + f y

def Primitive (u : G → ZMod p) (v b : G → A) : Prop :=
  IsLocallyConstant b ∧ ∀ x y, b y - b (x * y) + b x = u x • v y

def correction (v : G → A) (t : G) (n : ℕ) : A :=
  -∑ i ∈ Finset.range n, v (t ^ i)

def Test (u : G → ZMod p) (v : G → A) (t : G) (L : G → A) : Prop :=
  IsLocallyConstant L ∧ (∀ x, u x ≠ 0 → L x = 0) ∧
  (∀ x y, u x = 0 → u y = 0 → L (x * y) = L x + L y) ∧
  (∀ h, u h = 0 → L (t * h * t⁻¹) = L h - v h) ∧
  L (t ^ p) = correction v t p

def formula (u : G → ZMod p) (v : G → A) (t : G) (L : G → A) (g : G) : A :=
  L (g * (t ^ (u g).val)⁻¹) + correction v t (u g).val

variable {B : Type*} [AddCommGroup B] [DistribMulAction G B]

def NormFiber (u : G → ZMod p) (t : G) (a z : B) : Prop :=
  (∀ h, u h = 0 → h • z = z) ∧ (∑ i : ZMod p, (t ^ i.val) • z) = a

def ratio (u : G → ZMod p) (t : G) (s : B) (g : G) (i : ZMod p) : B :=
  g • ((t ^ (i - u g).val) • s) - (t ^ i.val) • s

def moment (u : G → ZMod p) (t : G) (readRoot : B → A) (s : B) (g : G) : A :=
  -∑ i : ZMod p, i • readRoot (ratio u t s g i)

theorem main : ∀ {G A : Type*} [Group G] [TopologicalSpace G] [AddCommGroup A]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) A] [IsTopologicalGroup G]
    (u : G → ZMod p) (v : G → A)
    (hu : CharMap u) (hv : CharMap v),
    ((∀ g, u g = 0) → Primitive u v (fun _ => 0)) ∧
    ((∀ g, v g = 0) → Primitive u v (fun _ => 0)) ∧
    (¬ (∀ g, u g = 0) → ∃ t, u t = 1) ∧
    ∀ t, u t = 1 →
      ((∃ b, Primitive u v b) ↔ ∃ L, Test u v t L) ∧
      (∀ L, Test u v t L → Primitive u v (formula u v t L)) ∧
      ∀ {B : Type*} [AddCommGroup B] [DistribMulAction G B]
        (j : A →+ B) (readRoot : B → A)
        (_ : ∀ x, p • x = (0 : B) → j (readRoot x) = x)
        (_ : Function.Injective j) (_ : ∀ (g : G) x, g • j x = j x)
        (_ : ∀ x : B, IsLocallyConstant (fun g : G => g • x))
        (_ : ∀ z : B, ∃ s : B, p • s = z)
        (eval : B → ZMod p)
        (_ : ∀ a : B, (∀ g : G, g • a = a) →
          (eval a = 0 ↔ ∃ z, NormFiber u t a z))
        (r : B) (_ : ∀ g : G, j (v g) = g • r - r),
        eval (p • r) = 0 →
        (∃ z s : B, NormFiber u t (p • r) z ∧ p • s = z) ∧
        ∀ z s : B, NormFiber u t (p • r) z → p • s = z →
          (∀ g i, j (readRoot (ratio u t s g i)) = ratio u t s g i) ∧
          (∀ g, ∑ i : ZMod p, readRoot (ratio u t s g i) = v g) ∧
          Primitive u v (moment u t readRoot s) ∧
          Test u v t (fun g => if u g = 0 then moment u t readRoot s g else 0) := by sorry

end OMA.S_mo_333668
