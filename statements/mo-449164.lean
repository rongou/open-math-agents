import Mathlib

/-!
# Counting planar bipartite graphs with given color classes

Source: https://mathoverflow.net/questions/449164 .
Graphs are finite and simple, on two distinguished color classes. Labeled graphs
are counted first, then color-preserving isomorphism classes. We use Wagner's
forbidden-minor characterization of planarity (K5 and K3,3). The inclusion-
exclusion sums count edge subsets and unions of edge orbits, respectively.
These are exact finite enumeration formulas for every m and n.
-/
namespace OMA.S_mo_449164
open scoped Classical
open Equiv
abbrev Edge (m n : ℕ) := Fin m × Fin n
abbrev Vertex (m n : ℕ) := Fin m ⊕ Fin n
abbrev Relabel (m n : ℕ) := Perm (Fin m) × Perm (Fin n)

def rename (m n : ℕ) : Relabel m n →* Perm (Edge m n) where
  toFun g := g.1.prodCongr g.2
  map_one' := by apply Equiv.ext; intro e; rfl
  map_mul' g h := by apply Equiv.ext; intro e; rfl

def adj {m n : ℕ} (A : Finset (Edge m n)) : Vertex m n → Vertex m n → Prop
  | .inl i, .inr j => (i,j) ∈ A
  | .inr j, .inl i => (i,j) ∈ A
  | _, _ => False

/-- Nonempty, disjoint connected branch sets, with at least one edge for
each adjacency of the pattern graph. This is the usual minor model. -/
def minorModel {U V : Type*} (pattern : U → U → Prop) (host : V → V → Prop) : Prop :=
  ∃ b : U → Set V,
    (∀ i, (b i).Nonempty) ∧
    (∀ i j, i ≠ j → Disjoint (b i) (b j)) ∧
    (∀ i x, x ∈ b i → ∀ y, y ∈ b i →
      Relation.ReflTransGen (fun v w => v ∈ b i ∧ w ∈ b i ∧ host v w) x y) ∧
    (∀ i j, pattern i j → ∃ x ∈ b i, ∃ y ∈ b j, host x y)

def obstructed {m n : ℕ} (A : Finset (Edge m n)) : Prop :=
  minorModel (fun x y : Fin 5 => x ≠ y) (adj A) ∨
  minorModel (fun x y : Fin 6 => (x.val < 3 ∧ 3 ≤ y.val) ∨ (y.val < 3 ∧ 3 ≤ x.val)) (adj A)

def minimalObstruction {m n : ℕ} (A : Finset (Edge m n)) : Prop :=
  obstructed A ∧ ∀ B ⊂ A, ¬ obstructed B

/-- List every labeled copy of every minimal forbidden edge set. -/
noncomputable def forbidden (m n : ℕ) : Finset (Finset (Edge m n)) := by
  classical
  exact Finset.univ.filter fun B => ∃ (g : Relabel m n) (A : Finset (Edge m n)),
    minimalObstruction A ∧ B = A.map ((rename m n g).toEmbedding)

/-- Wagner's forbidden-minor characterization of finite simple planar graphs. -/
def admissible {m n : ℕ} (B : Finset (Edge m n)) := ∀ A ∈ forbidden m n, ¬ A ⊆ B


abbrev EdgeOrbit {m n : ℕ} (g : Relabel m n) :=
  Quotient (Equiv.Perm.SameCycle.setoid (rename m n g))

noncomputable def projected {m n : ℕ} (g : Relabel m n) :
    Finset (Finset (EdgeOrbit g)) :=
  (forbidden m n).image (fun A => A.image (fun e => Quotient.mk _ e))

noncomputable def countSum {α : Type*} [Fintype α] (F : Finset (Finset α)) : ℤ :=
  ∑ T ∈ F.powerset, (-1 : ℤ)^T.card * 2^(Fintype.card α - (T.biUnion id).card)

theorem main : ∀ m n : ℕ,
    (∀ B : Finset (Edge m n), admissible B ↔ ¬ obstructed B) ∧
    (((Finset.univ.filter fun B : Finset (Edge m n) => ¬ obstructed B).card : ℤ) =
      countSum (forbidden m n)) ∧
    (∃ S : Setoid {B : Finset (Edge m n) // admissible B},
      (∀ B C, S.r B C ↔ ∃ g : Relabel m n,
        C.val.map (rename m n g).toEmbedding = B.val) ∧
      (Nat.card (Quotient S) : ℤ) * (Nat.factorial m * Nat.factorial n : ℕ) =
        ∑ g : Relabel m n, countSum (projected g)) := by
  sorry

end OMA.S_mo_449164
