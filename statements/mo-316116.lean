import Mathlib

/-!
# The proposed basepoint construction of Steenrod squares

Source: https://mathoverflow.net/questions/316116
Credit: Igor Sikora (problem)

Both questions have negative answers for the displayed construction.
May's equivariant structure map (trivial action on the target) must
respect simultaneous transposition, equivalently the balancing relation
for the tensor product over the group ring. The post also needs descent
explicitly to define its D operations. We test both requirements on the
whole bidegree (q,q) with the sphere input in degree zero, for every q.
Failure here rules out the maps on the entire complexes, before passing
to cohomology. This does not concern constructions using sphere chains
and a different structure map.

We use ordinary unnormalized singular cochains. In degree zero a singular
simplex is just a point, so all functions on the sphere are allowed.
The sphere is the union of the finite coordinate unit spheres. Its
topology is immaterial for zero cochains.
-/

namespace OMA.S_mo_316116

noncomputable section
open scoped TensorProduct

abbrev K := ZMod 2

abbrev SphereInf := {x : ℕ → ℝ // (Function.support x).Finite ∧ ∑' i, (x i)^2 = 1}

def antipode (x : SphereInf) : SphereInf :=
  ⟨fun i => -x.val i, by
    constructor
    · simpa [Function.support] using x.property.1
    · simpa only [neg_sq] using x.property.2⟩

abbrev W := SphereInf → K
abbrev Δ (n : ℕ) := stdSimplex ℝ (Fin (n+1))
abbrev Co (X : Type) [TopologicalSpace X] (n : ℕ) := C(Δ n, X) → K

def face {m n : ℕ} (f : Fin (m+1) → Fin (n+1)) : C(Δ m, Δ n) :=
  ⟨stdSimplex.map f, stdSimplex.continuous_map f⟩

variable {X : Type} [TopologicalSpace X] {q : ℕ}

/-- Alexander–Whitney exterior product in degrees (0,q,q). -/
def exterior (w : W) (a c : Co X q) :
    Co (SphereInf × X × X) (q+q) :=
  fun s => w (s (stdSimplex.vertex 0)).1 *
    a ((ContinuousMap.fst.comp (ContinuousMap.snd.comp s)).comp
      (face (fun i => ⟨i.val, by omega⟩))) *
    c ((ContinuousMap.snd.comp (ContinuousMap.snd.comp s)).comp (face (fun i => ⟨q+i.val, by omega⟩)))

/-- Pull back along x ↦ (b,x,x), the composite in the question. -/
def theta (b : SphereInf) (w : W) (a c : Co X q) : Co X (q+q) :=
  fun s => exterior w a c ((ContinuousMap.const _ b).prodMk (s.prodMk s))

abbrev Triple (X : Type) [TopologicalSpace X] (q : ℕ) :=
  W ⊗[K] (Co X q ⊗[K] Co X q)

def pureInput (w : W) (a c : Co X q) : Triple X q :=
  w ⊗ₜ[K] (a ⊗ₜ[K] c)

/-- Relations for tensoring over F₂[Σ₂]. The transposition generates Σ₂. -/
def relations (X : Type) [TopologicalSpace X] (q : ℕ) : Submodule K (Triple X q) :=
  Submodule.span K {z | ∃ (w : W) (a c : Co X q),
    z = pureInput (w ∘ antipode) a c - pureInput w c a}

def balancedInput (w : W) (a c : Co X q) :=
  (relations X q).mkQ (pureInput w a c)

/-!
The live post ends with “Is that construction correct? And does it fit to
the Peter May's framework?” It asks about this construction, not an
existence or uniqueness theorem for other constructions. There is a
second error even granting the proposed Künneth expansion: restriction
to the point is evaluation at zero, not extraction of a positive coefficient.

For comparison use the periodic cellular chain resolution. Each term is
one copy of the regular representation with basis e and its translate.
In characteristic two both alternating differentials are the norm.
We check exactness, including the augmentation, and identify all
invariant cochains with their values on e. For an equivariant family
on the tensor square, contraction against x tensor x gives just such a
cochain. B stands for the total coefficient algebra (e.g. H*(X; F₂)).
This comparison is algebraic on the proposed expansion; it does not
postulate that the invalid theta gives any such family.
-/

abbrev Cell := K × K
def gen : Cell := (1, 0)
def act : Cell →ₗ[K] Cell := LinearEquiv.prodComm K K K |>.toLinearMap
def aug : Cell →ₗ[K] K := LinearMap.fst K K K + LinearMap.snd K K K
def boundary : Cell →ₗ[K] Cell := LinearMap.id + act

variable {A B : Type} [AddCommGroup A] [Module K A] [CommRing B] [Algebra K B]

abbrev Family (A B : Type) [AddCommGroup A] [Module K A] [CommRing B] [Algebra K B] :=
  ℕ → Cell →ₗ[K] (A ⊗[K] A) →ₗ[K] B

def Equivariant (F : Family A B) : Prop :=
  ∀ n r x y, F n (act r) (x ⊗ₜ[K] y) = F n r (y ⊗ₜ[K] x)

def contract (F : Family A B) (x : A) (n : ℕ) : Cell →ₗ[K] B :=
  (F n).flip (x ⊗ₜ[K] x)

def mayD (F : Family A B) (x : A) (i : ℤ) : B :=
  if i < 0 then 0 else F i.toNat gen (x ⊗ₜ[K] x)

def maySq (F : Family A B) (x : A) (q k : ℕ) : B :=
  mayD F x ((q : ℤ) - k)

open Polynomial

/-- Encode the cellular components in total degree 2q, using the
translated lift of each cell. Invariance must make this choice immaterial. -/
def expansion (F : Family A B) (x : A) (q : ℕ) : B[X] :=
  ∑ i ∈ Finset.range (2*q+1), monomial i (contract F x i (act gen))

def coefficientSq (p : B[X]) (q k : ℕ) : B :=
  if k ≤ q then p.coeff (q-k) else 0

/-- On the Künneth polynomial algebra, inclusion of a point on the
first factor fixes constants and sends the degree-one class to zero. -/
def restrictPoint (p : B[X]) : B := p.eval 0

def proposedSq (p : B[X]) (q k : ℕ) : B :=
  if k ≤ q then restrictPoint (monomial (q-k) (p.coeff (q-k))) else 0

end

theorem main :
    (Function.Surjective aug ∧
      (∀ r : Cell, r = r.1 • gen + r.2 • act gen) ∧
      (∀ r, act (act r) = r ∧ boundary (act r) = act (boundary r) ∧ aug (act r) = aug r) ∧
      LinearMap.range boundary = LinearMap.ker aug ∧
      LinearMap.range boundary = LinearMap.ker boundary) ∧
    (∀ (B : Type) [CommRing B] [Algebra K B] (f : Cell →ₗ[K] B),
      (∀ r, f (act r) = f r) ↔
        (∀ r, f r = aug r • f gen) ∧ (∀ r, f (boundary r) = 0)) ∧
    (∀ (B : Type) [CommRing B] (p : Polynomial B) (q k : ℕ),
      (∀ ρ : Polynomial B →+* B, (∀ a, ρ (Polynomial.C a) = a) → ρ Polynomial.X = 0 →
        ρ p = restrictPoint p) ∧
      restrictPoint p = p.coeff 0 ∧
      (0 < q → ∀ x : B, x ≠ 0 → proposedSq p q 0 ≠ x) ∧
      proposedSq p q k = (if k = q then coefficientSq p q k else 0) ∧
      (proposedSq p q k = coefficientSq p q k ↔ k = q ∨ coefficientSq p q k = 0)) ∧
    (∀ (A B : Type) [AddCommGroup A] [Module K A] [CommRing B] [Algebra K B]
        (F : Family A B), Equivariant F → ∀ (x : A) (q k : ℕ),
      (∀ i r, contract F x i r = aug r • mayD F x i ∧ contract F x i (boundary r) = 0) ∧
      coefficientSq (expansion F x q) q k = maySq F x q k ∧
      restrictPoint (expansion F x q) = maySq F x q q ∧
      (k < q → maySq F x q k ≠ 0 → proposedSq (expansion F x q) q k ≠ maySq F x q k)) ∧
    Nonempty SphereInf ∧ Function.Involutive antipode ∧
    ∀ (X : Type) [TopologicalSpace X] [Nonempty X] (q : ℕ) (b : SphereInf),
      (∀ (w : W) (a c : Co X q) (s : C(Δ (q+q), X)),
        theta b w a c s = w b * a (s.comp (face (fun i => ⟨i.val, by omega⟩))) *
          c (s.comp (face (fun i => ⟨q+i.val, by omega⟩)))) ∧
      (∀ F : Triple X q →ₗ[K] Co X (q+q),
        (∀ (w : W) (a c : Co X q),
          F (pureInput (w ∘ antipode) c a) = F (pureInput w a c)) ↔
        ∃ T : (Triple X q ⧸ relations X q) →ₗ[K] Co X (q+q),
          ∀ z, T ((relations X q).mkQ z) = F z) ∧
      (¬ ∀ (w : W) (a c : Co X q), theta b (w ∘ antipode) c a = theta b w a c) ∧
      ¬ ∃ T : (Triple X q ⧸ relations X q) → Co X (q+q),
        ∀ (w : W) (a c : Co X q), T (balancedInput w a c) = theta b w a c := by
  sorry

end OMA.S_mo_316116
