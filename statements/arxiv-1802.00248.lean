import Mathlib

/-!
# Homogeneous (4,7) supergravity with a non-generic invariant flux

Source: https://arxiv.org/abs/1802.00248
Alekseevsky, Chrysikos and Taghavi-Chabert, "Decomposable (4,7) solutions in
eleven-dimensional supergravity", abstract, Proposition 2.8 and Sections 4–5.

The open existence question is for a compact connected homogeneous internal
7-manifold with a nonzero non-generic invariant 3-form of Type IIIβ (f ≠ 0),
satisfying both the Maxwell and Einstein equations. We use the homogeneous-space
description of Section 4.1, not just the specific cosets of Section 5.

Every compact Lie group has a faithful orthogonal matrix representation.
A compact connected matrix group G and a closed subgroup H specify the compact
homogeneous space G/H. Their Lie algebras are described by the one-parameter
subgroups exp(tX). A basis b of the Lie algebra of G consists of a basis of h
and an Ad(H)-invariant complement m with seven basis vectors, orthonormal for
the chosen invariant metric. A choice of ordered basis of m specifies orientation.
Thus the group, the metric, and the flux are not restricted to particular examples.
Almost effectivity can be obtained by quotienting by the kernel of the action.

The invariant exterior derivative is the alternating bracket formula.
The Hodge star and contractions use the orthonormal frame. Ricci is computed
by the Nomizu formula for the invariant Levi-Civita connection. These formulas
evaluate the tensor equations at the identity coset, which suffices by invariance.
The Lorentzian factor is eliminable by Proposition 2.8: its required negative
Einstein constant is -(2 f² + |φ|²)/6, realizable by a scaled homogeneous
Lorentzian space of constant negative curvature.
-/

namespace OMA.S_arxiv_1802_00248

open scoped BigOperators Matrix

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev Form (k : ℕ) := (Fin k → Fin 7) → ℝ

/-- A closed subgroup of the real orthogonal matrix group. -/
def ClosedOrthogonalGroup {n : ℕ} (G : Set (Mat n)) : Prop :=
  IsClosed G ∧ 1 ∈ G ∧
  ∀ A ∈ G, A.transpose * A = 1 ∧ A.transpose ∈ G ∧
    ∀ B ∈ G, A * B ∈ G

/-- The Lie algebra of a closed matrix group, by one-parameter subgroups. -/
def LieAlgebraMember {n : ℕ} (G : Set (Mat n)) (X : Mat n) : Prop :=
  ∀ t : ℝ, NormedSpace.exp (t • X) ∈ G

def signR {k : ℕ} (s : Equiv.Perm (Fin k)) : ℝ :=
  ((Equiv.Perm.sign s : ℤ) : ℝ)

/-- Alternating components in the fixed basis. -/
def IsAlternating {k : ℕ} (w : Form k) : Prop :=
  (∀ a, ¬ Function.Injective a → w a = 0) ∧
  ∀ a (s : Equiv.Perm (Fin k)), w (a ∘ s) = signR s * w a

/-- Pullback of a form by a linear map on the seven-dimensional complement. -/
noncomputable def pullback {k : ℕ} (A : Mat 7) (w : Form k) : Form k :=
  fun a => ∑ b : Fin k → Fin 7, w b * ∏ i, A (b i) (a i)

/-- Components of the exterior product of three coordinate covectors. -/
noncomputable def triple (i j k : Fin 7) : Form 3 :=
  fun a => (Matrix.of (fun r s : Fin 3 => if (![i,j,k] : Fin 3 → Fin 7) r = a s
    then (1 : ℝ) else 0)).det

/-- The canonical generic 3-form from equation (3.1), with indices starting at zero. -/
noncomputable def canonical : Form 3 :=
  fun a => triple 0 1 6 a + triple 2 3 6 a + triple 4 5 6 a +
    triple 0 2 4 a - triple 1 3 4 a - triple 0 3 5 a - triple 1 2 5 a

/-- The open GL(7,ℝ)-orbit with compact G₂ stabilizer (Definition 3.1). -/
def IsGeneric (w : Form 3) : Prop :=
  ∃ A : Mat 7, A.det ≠ 0 ∧ w = pullback A canonical

/-- Oriented volume form, in the orthonormal basis of m. -/
noncomputable def epsilon (a : Fin 7 → Fin 7) : ℝ :=
  (Matrix.of (fun i j : Fin 7 => if i = a j then (1 : ℝ) else 0)).det

/-- Hodge star on 3-forms in an oriented orthonormal basis. -/
noncomputable def star3 (w : Form 3) : Form 4 :=
  fun a => (∑ b : Fin 3 → Fin 7, epsilon (Fin.append b a) * w b) / 6

/-- The invariant exterior derivative on a reductive homogeneous space.
The input c is the m-component of the Lie bracket. Antisymmetrizing the
bracket term and dividing by 2 k! gives d on (k+1)-forms. -/
noncomputable def differential {k : ℕ} (c : Fin 7 → Fin 7 → Fin 7 → ℝ)
    (w : Form (k + 1)) : Form (k + 2) :=
  fun a => -(∑ s : Equiv.Perm (Fin (k + 2)), signR s *
    ∑ j : Fin 7, c (a (s 0)) (a (s 1)) j *
      w (Fin.cons j (fun r : Fin k => a (s ⟨r.val + 2, by omega⟩)))) /
    (2 * (Nat.factorial k : ℝ))

noncomputable def normSq (w : Form 3) : ℝ :=
  (∑ a : Fin 3 → Fin 7, w a ^ 2) / 6

noncomputable def contraction (w : Form 3) (i j : Fin 7) : ℝ :=
  (∑ a : Fin 2 → Fin 7, w (Fin.cons i a) * w (Fin.cons j a)) / 2

/-- Bracket coefficients with respect to h ⊕ m. -/
abbrev Coeff (d : ℕ) := (Fin d ⊕ Fin 7) → (Fin d ⊕ Fin 7) → (Fin d ⊕ Fin 7) → ℝ

def mBracket {d : ℕ} (C : Coeff d) (i j k : Fin 7) : ℝ :=
  C (Sum.inr i) (Sum.inr j) (Sum.inr k)

/-- Levi-Civita connection coefficients in the reductive complement. -/
noncomputable def connection {d : ℕ} (C : Coeff d) (i j k : Fin 7) : ℝ :=
  (mBracket C i j k - mBracket C j k i + mBracket C k i j) / 2

/-- Trace of R(e_i,e_j)e_k. The final term is the isotropy action of [e_i,e_j]_h. -/
noncomputable def ricci {d : ℕ} (C : Coeff d) (j k : Fin 7) : ℝ :=
  ∑ i : Fin 7,
    ((∑ l : Fin 7, (connection C j k l * connection C i l i -
      connection C i k l * connection C j l i -
      mBracket C i j l * connection C l k i)) -
    (∑ a : Fin d, C (Sum.inr i) (Sum.inr j) (Sum.inl a) *
      C (Sum.inl a) (Sum.inr k) (Sum.inr i)))

/-- Existence of a compact homogeneous Type IIIβ decomposable supergravity background. -/
theorem main :
    ∃ (n d : ℕ) (G H : Set (Mat n)) (b : Fin d ⊕ Fin 7 → Mat n)
      (C : Coeff d) (w : Form 3) (f : ℝ),
      ClosedOrthogonalGroup G ∧ IsCompact G ∧ IsConnected G ∧
      ClosedOrthogonalGroup H ∧ H ⊆ G ∧
      LinearIndependent ℝ b ∧
      (∀ X, LieAlgebraMember G X ↔ X ∈ Submodule.span ℝ (Set.range b)) ∧
      (∀ X, LieAlgebraMember H X ↔
        X ∈ Submodule.span ℝ (Set.range (fun i : Fin d => b (Sum.inl i)))) ∧
      (∀ i j, b i * b j - b j * b i = ∑ k, C i j k • b k) ∧
      IsAlternating w ∧ w ≠ 0 ∧ ¬ IsGeneric w ∧ f ≠ 0 ∧
      (∀ h ∈ H, ∃ A : Mat 7, A.transpose * A = 1 ∧ A.det = 1 ∧
        (∀ j : Fin 7, h * b (Sum.inr j) * h.transpose =
          ∑ i : Fin 7, A i j • b (Sum.inr i)) ∧ pullback A w = w) ∧
      (∀ a, differential (mBracket C) w a = f * star3 w a) ∧
      (∀ a, differential (mBracket C) (star3 w) a = 0) ∧
      (∀ i j : Fin 7, ricci C i j =
        (f ^ 2 + 2 * normSq w) / 6 * (if i = j then 1 else 0) -
        contraction w i j / 2) := by
  sorry

end OMA.S_arxiv_1802_00248
