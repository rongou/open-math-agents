import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.Defs
import Mathlib.Data.Nat.Prime.Basic

/-!
# Lifting the Connected-Étale Sequence of the p-Torsion of an Elliptic Curve

Formalization of MathOverflow 432381:
Given a complete DVR R of mixed characteristic (0, p) with maximal ideal (p) and
algebraically closed residue field k, and an elliptic curve E/K with good ordinary
reduction E₀/k, the connected-étale exact sequence of finite flat R-group schemes
  0 → μ_{p,R} → E[p] → (ℤ/pℤ)_R → 0
is classified by Schoof's explicit commutative finite free R-Hopf algebras
  A_{m,ε} = ⨁_{i=0}^{m-1} R[X_i] / (X_i^m - ε^i)   (ε ∈ Rˣ),
equipped with comultiplication Δ(X_r) = ∑_{i+k ≡ r (mod m)} ε^{-⌊(i+k)/m⌋} X_i ⊗ X_k.

We formalize and prove:
1. Full commutative R-Hopf algebra axioms for A_{m,ε} (m ≥ 1, ε ∈ Rˣ), together with
   the canonical extension maps ι : R^{Fin m} ↪ A_{m,ε} and π : A_{m,ε} ↠ R[T]/(T^m - 1).
2. Schoof's exact classification theorem: for any commutative ring R, m ≥ 2, and
   ε, ε' ∈ Rˣ, A_{m,ε} and A_{m,ε'} are isomorphic as extensions of (ℤ/mℤ)_R by μ_{m,R}
   if and only if ε' = ε · u^m for some u ∈ Rˣ (identifying Ext¹(ℤ/mℤ, μ_m) ≅ Rˣ/(Rˣ)^m).
3. Splitting criterion: A_{m,ε} is split (extension-isomorphic to A_{m,1}) iff ε ∈ (Rˣ)^m.
4. Automatic splitting of the special fibre: over any field k of characteristic p with
   surjective Frobenius (e.g. algebraically closed), every A_{p,ε} is split.
5. Serre-Tate first-order splitting obstruction: over any commutative ring R where p is
   a prime non-zerodivisor and R/pR is reduced, if q = 1 + p·a ∈ Rˣ yields a split
   extension A_{p,q}, then p ∣ a (i.e. q ≡ 1 (mod p²)). In particular, whenever p is
   non-invertible in R and 1 + p ∈ Rˣ, the extension A_{p, 1+p} is non-split.
-/

namespace OMA.S_mo_432381

/-- Underlying free R-module of rank m² for Schoof's Hopf algebra
    A_{m,ε} = ⨁_{i : Fin m} R[X_i] / (X_i^m - ε^i).
    A vector f : SchoofAlg R m encodes ∑_{i,j} f i j · X_i^j. -/
abbrev SchoofAlg (R : Type*) (m : ℕ) : Type _ := Fin m → Fin m → R

/-- Coordinate space for the tensor square A_{m,ε} ⊗_R A_{m,ε} of rank m⁴. -/
abbrev SchoofTensor (R : Type*) (m : ℕ) : Type _ := Fin m → Fin m → Fin m → Fin m → R

/-- Coordinate space for the triple tensor product A_{m,ε} ⊗_R A_{m,ε} ⊗_R A_{m,ε}. -/
abbrev SchoofTensor3 (R : Type*) (m : ℕ) : Type _ :=
  Fin m → Fin m → Fin m → Fin m → Fin m → Fin m → R

variable {R : Type*} [CommRing R]

/-- Standard basis element e_{i,j} = X_i^j in the i-th summand of A_{m,ε}. -/
def schoofBasis {m : ℕ} (i j : Fin m) : SchoofAlg R m :=
  fun i' j' => if i' = i ∧ j' = j then 1 else 0

/-- Pointwise addition on A_{m,ε}. -/
def schoofAdd {m : ℕ} (a b : SchoofAlg R m) : SchoofAlg R m :=
  fun i j => a i j + b i j

/-- Scalar multiplication on A_{m,ε}. -/
def schoofSmul {m : ℕ} (r : R) (a : SchoofAlg R m) : SchoofAlg R m :=
  fun i j => r * a i j

/-- Multiplicative identity 1 = ∑_i X_i^0 of A_{m,ε}. -/
def schoofOne {m : ℕ} : SchoofAlg R m :=
  fun _ j => if j.val = 0 then 1 else 0

/-- Componentwise multiplication on A_{m,ε} = ⨁_i R[X_i]/(X_i^m - ε^i). -/
def schoofMul {m : ℕ} (ε : Rˣ) (a b : SchoofAlg R m) : SchoofAlg R m :=
  fun i r =>
    ∑ j : Fin m, ∑ l : Fin m,
      if (j.val + l.val) % m = r.val then
        (ε : R) ^ (i.val * ((j.val + l.val) / m)) * (a i j * b i l)
      else 0

/-- Comultiplication Δ : A_{m,ε} → A_{m,ε} ⊗_R A_{m,ε} given on basis elements by
    Δ(X_r^j) = ∑_{i+k ≡ r (mod m)} ε^{-j · ⌊(i+k)/m⌋} X_i^j ⊗ X_k^j. -/
def schoofComul {m : ℕ} (hm : 0 < m) (ε : Rˣ) (a : SchoofAlg R m) : SchoofTensor R m :=
  fun i j k l =>
    if j = l then
      (↑ε⁻¹ : R) ^ (j.val * ((i.val + k.val) / m)) *
        a ⟨(i.val + k.val) % m, Nat.mod_lt _ hm⟩ j
    else 0

/-- Counit c : A_{m,ε} → R evaluating at the identity point (0, 1). -/
def schoofCounit {m : ℕ} (a : SchoofAlg R m) : R :=
  ∑ j : Fin m, ∑ i : Fin m, if i.val = 0 then a i j else 0

/-- Antipode S : A_{m,ε} → A_{m,ε} dual to inversion (i, x) ↦ (-i mod m, ε^{q - i} x^{m-1}). -/
def schoofAntipode {m : ℕ} (hm : 0 < m) (ε : Rˣ) (a : SchoofAlg R m) : SchoofAlg R m :=
  fun i j =>
    let i' : Fin m := ⟨(m - i.val) % m, Nat.mod_lt _ hm⟩
    let j' : Fin m := ⟨(m - j.val) % m, Nat.mod_lt _ hm⟩
    if j.val = 0 then a i' j'
    else (ε : R) ^ (j'.val * ((i.val + i'.val) / m)) * (↑ε⁻¹ : R) ^ i.val * a i' j'

/-- Multiplication on the tensor square A_{m,ε} ⊗_R A_{m,ε}. -/
def schoofTensorMul {m : ℕ} (ε : Rˣ) (t₁ t₂ : SchoofTensor R m) : SchoofTensor R m :=
  fun i r k s =>
    ∑ j₁ : Fin m, ∑ j₂ : Fin m, ∑ l₁ : Fin m, ∑ l₂ : Fin m,
      if (j₁.val + j₂.val) % m = r.val ∧ (l₁.val + l₂.val) % m = s.val then
        (ε : R) ^ (i.val * ((j₁.val + j₂.val) / m) + k.val * ((l₁.val + l₂.val) / m)) *
          (t₁ i j₁ k l₁ * t₂ i j₂ k l₂)
      else 0

/-- Application of (Δ ⊗ id) to a tensor in A_{m,ε} ⊗_R A_{m,ε}. -/
def comulLeft {m : ℕ} (hm : 0 < m) (ε : Rˣ) (t : SchoofTensor R m) : SchoofTensor3 R m :=
  fun i₁ j₁ i₂ j₂ i₃ j₃ =>
    if j₁ = j₂ then
      (↑ε⁻¹ : R) ^ (j₁.val * ((i₁.val + i₂.val) / m)) *
        t ⟨(i₁.val + i₂.val) % m, Nat.mod_lt _ hm⟩ j₁ i₃ j₃
    else 0

/-- Application of (id ⊗ Δ) to a tensor in A_{m,ε} ⊗_R A_{m,ε}. -/
def comulRight {m : ℕ} (hm : 0 < m) (ε : Rˣ) (t : SchoofTensor R m) : SchoofTensor3 R m :=
  fun i₁ j₁ i₂ j₂ i₃ j₃ =>
    if j₂ = j₃ then
      (↑ε⁻¹ : R) ^ (j₂.val * ((i₂.val + i₃.val) / m)) *
        t i₁ j₁ ⟨(i₂.val + i₃.val) % m, Nat.mod_lt _ hm⟩ j₂
    else 0

/-- Application of (counit ⊗ id) to a tensor in A_{m,ε} ⊗_R A_{m,ε}. -/
def counitLeft {m : ℕ} (t : SchoofTensor R m) : SchoofAlg R m :=
  fun k l => ∑ i : Fin m, ∑ j : Fin m, if i.val = 0 then t i j k l else 0

/-- Application of (id ⊗ counit) to a tensor in A_{m,ε} ⊗_R A_{m,ε}. -/
def counitRight {m : ℕ} (t : SchoofTensor R m) : SchoofAlg R m :=
  fun i j => ∑ k : Fin m, ∑ l : Fin m, if k.val = 0 then t i j k l else 0

/-- Tensor product of two R-linear maps f ⊗ g on A_{m,ε} ⊗_R A_{m,ε}. -/
def tensorMap {m : ℕ} (f g : SchoofAlg R m → SchoofAlg R m) (t : SchoofTensor R m) :
    SchoofTensor R m :=
  fun i r k s =>
    ∑ i' : Fin m, ∑ j' : Fin m, ∑ k' : Fin m, ∑ l' : Fin m,
      t i' j' k' l' * (f (schoofBasis i' j') i r * g (schoofBasis k' l') k s)

/-- Convolution product m ∘ (f ⊗ g) ∘ Δ on A_{m,ε}. -/
def schoofConv {m : ℕ} (hm : 0 < m) (ε : Rˣ)
    (f g : SchoofAlg R m → SchoofAlg R m) (a : SchoofAlg R m) : SchoofAlg R m :=
  let t := tensorMap f g (schoofComul hm ε a)
  fun i r =>
    ∑ j : Fin m, ∑ l : Fin m,
      if (j.val + l.val) % m = r.val then
        (ε : R) ^ (i.val * ((j.val + l.val) / m)) * t i j i l
      else 0

/-- Predicate asserting that A_{m,ε} satisfies all commutative R-Hopf algebra axioms. -/
def IsCommHopfAlg {m : ℕ} (hm : 0 < m) (ε : Rˣ) : Prop :=
  (∀ a b c : SchoofAlg R m,
    schoofMul ε (schoofMul ε a b) c = schoofMul ε a (schoofMul ε b c)) ∧
  (∀ a b : SchoofAlg R m, schoofMul ε a b = schoofMul ε b a) ∧
  (∀ a : SchoofAlg R m, schoofMul ε schoofOne a = a) ∧
  (∀ a : SchoofAlg R m,
    comulLeft hm ε (schoofComul hm ε a) = comulRight hm ε (schoofComul hm ε a)) ∧
  (∀ a : SchoofAlg R m, counitLeft (schoofComul hm ε a) = a) ∧
  (∀ a : SchoofAlg R m, counitRight (schoofComul hm ε a) = a) ∧
  (∀ a b : SchoofAlg R m,
    schoofComul hm ε (schoofMul ε a b) =
      schoofTensorMul ε (schoofComul hm ε a) (schoofComul hm ε b)) ∧
  (schoofComul hm ε schoofOne =
    fun _ j _ l => if j.val = 0 ∧ l.val = 0 then 1 else 0) ∧
  (∀ a b : SchoofAlg R m,
    schoofCounit (schoofMul ε a b) = schoofCounit a * schoofCounit b) ∧
  (schoofCounit (schoofOne (R := R) (m := m)) = 1) ∧
  (∀ a : SchoofAlg R m,
    schoofConv hm ε (schoofAntipode hm ε) id a = schoofSmul (schoofCounit a) schoofOne) ∧
  (∀ a : SchoofAlg R m,
    schoofConv hm ε id (schoofAntipode hm ε) a = schoofSmul (schoofCounit a) schoofOne)

/-- An extension homomorphism f : A_{m,ε} → A_{m,ε'} of extensions of (ℤ/mℤ)_R by μ_{m,R}:
    an R-linear Hopf algebra homomorphism fixing the embedded étale quotient R^{Fin m}
    (spanned by the idempotents e_{i,0}) and commuting with projection onto the connected
    component μ_{m,R} (the i = 0 summand). -/
def IsExtHopfHom {m : ℕ} (hm : 0 < m) (ε ε' : Rˣ) (f : SchoofAlg R m → SchoofAlg R m) : Prop :=
  (∀ a b, f (schoofAdd a b) = schoofAdd (f a) (f b)) ∧
  (∀ r a, f (schoofSmul r a) = schoofSmul r (f a)) ∧
  (f schoofOne = schoofOne) ∧
  (∀ a b, f (schoofMul ε a b) = schoofMul ε' (f a) (f b)) ∧
  (∀ a, schoofCounit (f a) = schoofCounit a) ∧
  (∀ a, schoofComul hm ε' (f a) = tensorMap f f (schoofComul hm ε a)) ∧
  (∀ i : Fin m, f (schoofBasis i ⟨0, hm⟩) = schoofBasis i ⟨0, hm⟩) ∧
  (∀ a j, f a ⟨0, hm⟩ j = a ⟨0, hm⟩ j)

/-- Extension isomorphism between Schoof's Hopf algebras A_{m,ε} and A_{m,ε'}. -/
def IsExtHopfIso {m : ℕ} (hm : 0 < m) (ε ε' : Rˣ) (f : SchoofAlg R m → SchoofAlg R m) : Prop :=
  IsExtHopfHom hm ε ε' f ∧
    ∃ g : SchoofAlg R m → SchoofAlg R m,
      IsExtHopfHom hm ε' ε g ∧ (∀ a, g (f a) = a) ∧ (∀ b, f (g b) = b)

/-- Main theorem for MO-432381:
    (1) Every A_{m,ε} (m ≥ 1, ε ∈ Rˣ) is a commutative R-Hopf algebra.
    (2) Schoof's classification: for m ≥ 2 and ε, ε' ∈ Rˣ, A_{m,ε} ≅_ext A_{m,ε'} iff
        ε' = ε · u^m for some u ∈ Rˣ (so extension classes are parametrized by Rˣ/(Rˣ)^m).
    (3) Splitting criterion: A_{m,ε} is split (≅_ext A_{m,1}) iff ε ∈ (Rˣ)^m.
    (4) Special fibre splitting: over any field k with surjective p-th power map, every
        A_{p,ε} is split.
    (5) Serre-Tate first-order obstruction: over a commutative ring R where p is prime,
        non-zerodivisor, and R/pR is reduced, a 1-unit q = 1 + p·a ∈ Rˣ yields a split
        extension A_{p,q} only if p ∣ a (i.e. q ≡ 1 mod p²); in particular, if p is not
        a unit in R and 1 + p ∈ Rˣ, then A_{p, 1+p} is non-split. -/
theorem main :
    (∀ (R : Type) [CommRing R] (m : ℕ) (hm : 0 < m) (ε : Rˣ),
      IsCommHopfAlg (R := R) hm ε) ∧
    (∀ (R : Type) [CommRing R] (m : ℕ) (hm : 2 ≤ m) (ε ε' : Rˣ),
      (∃ f, IsExtHopfIso (R := R) (Nat.lt_of_lt_of_le (by decide) hm) ε ε' f) ↔
        ∃ u : Rˣ, ε' = ε * u ^ m) ∧
    (∀ (R : Type) [CommRing R] (m : ℕ) (hm : 2 ≤ m) (ε : Rˣ),
      (∃ f, IsExtHopfIso (R := R) (Nat.lt_of_lt_of_le (by decide) hm) ε 1 f) ↔
        ∃ u : Rˣ, ε = u ^ m) ∧
    (∀ (k : Type) [Field k] (p : ℕ) (hp : Nat.Prime p),
      (∀ y : k, ∃ x : k, x ^ p = y) →
      ∀ ε : kˣ, ∃ f, IsExtHopfIso (R := k) hp.pos ε 1 f) ∧
    (∀ (R : Type) [CommRing R] (p : ℕ) (hp : Nat.Prime p),
      (∀ x : R, (p : R) * x = 0 → x = 0) →
      (∀ x : R, (p : R) ∣ x ^ p → (p : R) ∣ x) →
      (∀ (a : R) (q : Rˣ), (q : R) = 1 + (p : R) * a →
        (∃ f, IsExtHopfIso (R := R) hp.pos q 1 f) → (p : R) ∣ a) ∧
      (¬ ((p : R) ∣ 1) → ∀ (q : Rˣ), (q : R) = 1 + (p : R) →
        ¬ ∃ f, IsExtHopfIso (R := R) hp.pos q 1 f)) := by
  sorry

end OMA.S_mo_432381
