import Mathlib

namespace OMA.S_mo_103813

open scoped BigOperators TensorProduct

abbrev Scalars := RatFunc ℚ
abbrev Lattice (n : ℕ) := Fin n → ℤ

structure Cartan (n : ℕ) where
  entries : Fin n → Fin n → ℤ
  symmetrizer : Fin n → ℕ
  diagonal : ∀ i, entries i i = 2
  offDiagonal : ∀ i j, i ≠ j → entries i j ≤ 0
  positive : ∀ i, 0 < symmetrizer i
  symmetric : ∀ i j,
    (symmetrizer i : ℤ) * entries i j = (symmetrizer j : ℤ) * entries j i
  finiteType : ∀ x : Fin n → ℚ, x ≠ 0 →
    0 < ∑ i, ∑ j, x i * ((symmetrizer i : ℚ) * (entries i j : ℚ)) * x j
  normalized : ∀ i, ∃ j, symmetrizer j = 1 ∧
    Relation.ReflTransGen (fun a b => entries a b ≠ 0) i j

variable {n : ℕ}

def simpleRoot (i : Fin n) : Lattice n := fun j => if j = i then 1 else 0

def gram (C : Cartan n) (a b : Lattice n) : ℤ :=
  ∑ i, ∑ j, a i * ((C.symmetrizer i : ℤ) * C.entries i j) * b j

noncomputable def parameter : Scalars := RatFunc.X ^ 2

noncomputable def rootParameter (C : Cartan n) (i : Fin n) : Scalars :=
  parameter ^ C.symmetrizer i

noncomputable def quantumFactorial (v : Scalars) (r : ℕ) : Scalars :=
  ∏ k ∈ Finset.range r, (v ^ (k + 1) - v⁻¹ ^ (k + 1)) / (v - v⁻¹)

inductive Generator (n : ℕ) where
  | e : Fin n → Generator n
  | f : Fin n → Generator n
  | k : Lattice n → Generator n

abbrev Free (n : ℕ) := FreeAlgebra Scalars (Generator n)

noncomputable def generator (g : Generator n) : Free n := FreeAlgebra.ι Scalars g

noncomputable def serre (C : Cartan n) (g : Fin n → Free n) (i j : Fin n) : Free n :=
  let m := (1 - C.entries i j).toNat
  let v := rootParameter C i
  ∑ r ∈ Finset.range (m + 1),
    ((-1 : Scalars) ^ r *
      (quantumFactorial v (m - r) * quantumFactorial v r)⁻¹) •
      (g i ^ (m - r) * g j * g i ^ r)

inductive QuantumRelations (C : Cartan n) : Free n → Free n → Prop where
  | torusOne : QuantumRelations C (generator (.k 0)) 1
  | torusMul (a b : Lattice n) : QuantumRelations C
      (generator (.k a) * generator (.k b)) (generator (.k (a + b)))
  | torusE (a : Lattice n) (i : Fin n) : QuantumRelations C
      (generator (.k a) * generator (.e i))
      (parameter ^ gram C a (simpleRoot i) • (generator (.e i) * generator (.k a)))
  | torusF (a : Lattice n) (i : Fin n) : QuantumRelations C
      (generator (.k a) * generator (.f i))
      (parameter ^ (-gram C a (simpleRoot i)) • (generator (.f i) * generator (.k a)))
  | commutator (i j : Fin n) : QuantumRelations C
      (generator (.e i) * generator (.f j) - generator (.f j) * generator (.e i))
      (if i = j then (rootParameter C i - (rootParameter C i)⁻¹)⁻¹ •
        (generator (.k (simpleRoot i)) - generator (.k (-simpleRoot i))) else 0)
  | serreE (i j : Fin n) (h : i ≠ j) :
      QuantumRelations C (serre C (generator ∘ Generator.e) i j) 0
  | serreF (i j : Fin n) (h : i ≠ j) :
      QuantumRelations C (serre C (generator ∘ Generator.f) i j) 0

abbrev Quantum (C : Cartan n) := RingQuot (QuantumRelations C)

noncomputable def image (C : Cartan n) (g : Generator n) : Quantum C :=
  RingQuot.mkAlgHom (S := Scalars) (QuantumRelations C) (generator g)

noncomputable def dividedPower (C : Cartan n) (g : Fin n → Generator n)
    (i : Fin n) (r : ℕ) : Quantum C :=
  (quantumFactorial (rootParameter C i) r)⁻¹ • image C (g i) ^ r

noncomputable def integralForm (C : Cartan n) : Subalgebra ℤ (Quantum C) :=
  Algebra.adjoin ℤ
    ({algebraMap Scalars (Quantum C) parameter, algebraMap Scalars (Quantum C) parameter⁻¹} ∪
      Set.range (fun a => image C (.k a)) ∪
      Set.range (fun p : Fin n × ℕ => dividedPower C Generator.e p.1 p.2) ∪
      Set.range (fun p : Fin n × ℕ => dividedPower C Generator.f p.1 p.2))

noncomputable def integralParameter (C : Cartan n) : integralForm C :=
  ⟨algebraMap Scalars (Quantum C) parameter, Algebra.subset_adjoin (by simp)⟩

noncomputable def integralTorus (C : Cartan n) (a : Lattice n) : integralForm C :=
  ⟨image C (.k a), Algebra.subset_adjoin (by simp)⟩

noncomputable def integralE (C : Cartan n) (i : Fin n) : integralForm C :=
  ⟨dividedPower C .e i 1, Algebra.subset_adjoin
    (by simp only [Set.mem_union, Set.mem_range]; exact Or.inl (Or.inr ⟨(i, 1), rfl⟩))⟩

noncomputable def integralF (C : Cartan n) (i : Fin n) : integralForm C :=
  ⟨dividedPower C .f i 1, Algebra.subset_adjoin
    (by simp only [Set.mem_union, Set.mem_range]; exact Or.inr ⟨(i, 1), rfl⟩)⟩

inductive ClassicalRelations (C : Cartan n) : integralForm C → integralForm C → Prop where
  | parameterOne : ClassicalRelations C (integralParameter C) 1
  | torusOne (a : Lattice n) : ClassicalRelations C (integralTorus C a) 1

abbrev Classical (C : Cartan n) := ℂ ⊗[ℤ] RingQuot (ClassicalRelations C)

noncomputable def specialize (C : Cartan n) (x : integralForm C) : Classical C :=
  Algebra.TensorProduct.includeRight (R := ℤ) (A := ℂ)
    (RingQuot.mkRingHom (ClassicalRelations C) x)

abbrev BorelWord (n : ℕ) := List (Fin n ⊕ Lattice n)

def coproductWords (positive : Bool) (w : BorelWord n) :
    List (BorelWord n × BorelWord n) :=
  w.foldr (fun g rest =>
    let terms : List (BorelWord n × BorelWord n) :=
      match g with
      | .inr a => [([.inr a], [.inr a])]
      | .inl i =>
        if positive then [([.inl i], [.inr (simpleRoot i)]), ([], [.inl i])]
        else [([.inl i], []), ([.inr (-simpleRoot i)], [.inl i])]
    terms.flatMap fun (l, r) => rest.map fun (x, y) => (l ++ x, r ++ y)) [([], [])]

noncomputable def counitWord (w : BorelWord n) : Scalars :=
  if w.any (fun g => match g with | .inl _ => true | .inr _ => false) then 0 else 1

def IsDrinfeldPairing (C : Cartan n) (τ : BorelWord n → BorelWord n → Scalars) : Prop :=
  (∀ a b, τ [.inr a] [.inr b] = parameter ^ (-gram C a b)) ∧
  (∀ i a, τ [.inl i] [.inr a] = 0 ∧ τ [.inr a] [.inl i] = 0) ∧
  (∀ i j, τ [.inl i] [.inl j] =
    if i = j then -(rootParameter C i - (rootParameter C i)⁻¹)⁻¹ else 0) ∧
  (∀ w, τ w [] = counitWord w ∧ τ [] w = counitWord w) ∧
  (∀ x y z, τ (x ++ y) z =
    ((coproductWords false z).map (fun (l, r) => τ x l * τ y r)).sum) ∧
  (∀ x y z, τ x (y ++ z) =
    ((coproductWords true x).map (fun (l, r) => τ l z * τ r y)).sum)

noncomputable def negativeWord (C : Cartan n) (w : List (Fin n)) : Quantum C :=
  (w.map (fun i => image C (.f i))).prod

noncomputable def antipodeWord (C : Cartan n) (inverse : Bool)
    (w : List (Fin n)) : Quantum C :=
  (w.reverse.map fun i =>
    let e := image C (.e i)
    let k := image C (.k (-simpleRoot i))
    if inverse then -(k * e) else -(e * k)).prod

abbrev Bilinear (R V : Type) [CommSemiring R] [AddCommMonoid V] [Module R V] :=
  V →ₗ[R] V →ₗ[R] R

def IsRossoForm (C : Cartan n) (B : Bilinear Scalars (Quantum C)) : Prop :=
  ∃ τ, IsDrinfeldPairing C τ ∧
    ∀ (xNeg yNeg xPos yPos : List (Fin n)) (a b : Lattice n),
      B (negativeWord C xNeg * image C (.k a) * antipodeWord C true xPos)
        (negativeWord C yNeg * image C (.k b) * antipodeWord C false yPos) =
        (RatFunc.X : Scalars) ^ gram C a b *
          τ (xPos.map Sum.inl) (yNeg.map Sum.inl) *
          τ (yPos.map Sum.inl) (xNeg.map Sum.inl)

def AdInvariant (C : Cartan n) (B : Bilinear ℂ (Classical C)) : Prop :=
  ∀ i (z : Classical C),
    z = specialize C (integralE C i) ∨ z = specialize C (integralF C i) →
    ∀ x y, B (z * x - x * z) y + B x (z * y - y * z) = 0

def SpecializesAtOne (f : Scalars) (c : ℂ) : Prop :=
  f.denom.eval 1 ≠ 0 ∧ c = algebraMap ℚ ℂ (f.num.eval 1 / f.denom.eval 1)

def RossoExists : Prop :=
  ∀ (n : ℕ) (C : Cartan n), ∃ B : Bilinear Scalars (Quantum C), IsRossoForm C B

/--
MathOverflow 103813, asked by Chuck Hague.
https://mathoverflow.net/questions/103813

The complex part of the base-change question asks whether the Rosso–Tanisaki form
specializes on the classical enveloping algebra to an adjoint-invariant bilinear form
for every semisimple type, encoded by its finite-type Cartan matrix with the
symmetrizer normalized on each connected component.

The reference to Tanisaki and Jantzen fixes the quantum form. Its defining pairing
is given by the Drinfeld pairing rules and the antipode formula in section 2.2 of
https://doi.org/10.1007/s00220-024-05172-7. The existence of a generic bilinear form with
that formula is taken from the named result as an explicit hypothesis.

The question obtains the complex enveloping algebra from an appropriate Laurent
integer subalgebra. The standard divided-power integral form is used with the root
lattice torus. Its classical specialization sets q and the toral group-like elements
to 1 and extends scalars to the complex numbers. Writing q = s² allows the half
powers in the toral pairing. Specialization of a scalar requires regularity at s = 1.
Adjoint invariance is tested on the specialized simple positive and negative
generators, which generate the classical Lie algebra under brackets.

Not stated here: the positive-characteristic hyperalgebra specialization is a separate
target, and the possible direct construction is a separate question.

In type A₁ the formula on the integral pair (−K⁻¹E, F) gives −s²/(s⁴−1).
The two expressions −1/(q−q⁻¹) and −s²/(s⁴−1) were compared in exact rational
arithmetic at s = 1/2, 3/2, and 2 and gave 4/15, −36/65, and −4/15, respectively.
At s = 1 the numerator is −1 and the denominator is 0. The first divided powers
are E and F, and K⁻¹ belongs to the integral torus.
-/
theorem main : RossoExists →
    ∀ (n : ℕ) (C : Cartan n) (B : Bilinear Scalars (Quantum C)), IsRossoForm C B →
      ∃ B₁ : Bilinear ℂ (Classical C), AdInvariant C B₁ ∧
        ∀ x y : integralForm C,
          SpecializesAtOne (B x.1 y.1) (B₁ (specialize C x) (specialize C y)) := by
  sorry

end OMA.S_mo_103813
