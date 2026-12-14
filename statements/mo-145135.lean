import Mathlib

namespace OMA.S_mo_145135

open Set
universe u

def PIdeal {X : Type u} (J : Set (Set X)) : Prop :=
  (∀ a ∈ J, a.Countable) ∧
  (∀ a : Set X, a.Finite → a ∈ J) ∧
  (∀ a b : Set X, a ⊆ b → b ∈ J → a ∈ J) ∧
  (∀ a ∈ J, ∀ b ∈ J, a ∪ b ∈ J) ∧
  (∀ s : ℕ → Set X, (∀ n, s n ∈ J) →
    ∃ a ∈ J, ∀ n, (s n \ a).Finite)

def PID : Prop :=
  ∀ (X : Type u) (J : Set (Set X)), PIdeal J →
    (∃ D : Set X, ¬ D.Countable ∧ ∀ a : Set X, a.Countable → a ⊆ D → a ∈ J) ∨
    (∃ s : ℕ → Set X, (⋃ n, s n) = univ ∧
      ∀ n, ∀ a ∈ J, (s n ∩ a).Finite)

def Coherent {X : Type u} {J : Set (Set X)}
    (f : ∀ a : J, {x // x ∈ (a : Set X)} → ℕ) : Prop :=
  ∀ (a b : J), {x : X | ∃ (ha : x ∈ (a : Set X)) (hb : x ∈ (b : Set X)),
    f a ⟨x, ha⟩ ≠ f b ⟨x, hb⟩}.Finite

def HandbookClaim : Prop :=
  ∀ (X : Type u) (J : Set (Set X)), PIdeal J →
    ∀ f : ∀ a : J, {x // x ∈ (a : Set X)} → ℕ, Coherent f →
      (∃ D : Set X, ¬ D.Countable ∧
        ∀ (a : J) (k : ℕ), {x : X | x ∈ D ∧
          ∃ h : x ∈ (a : Set X), f a ⟨x, h⟩ = k}.Finite) ∨
      (∃ g : X → ℕ, ∀ a : J,
        {x : X | ∃ h : x ∈ (a : Set X), g x ≠ f a ⟨x, h⟩}.Finite)

-- These conditions characterize order type ω₁ among well-orders.
def OmegaOneOrder (X : Type u) [LinearOrder X] : Prop :=
  Uncountable X ∧ ∀ a : X, (Iio a).Countable

-- The second coordinate records the inputs on which a node has value 1.
abbrev Node (X : Type u) := X × Set X

def Extends {X : Type u} [LinearOrder X] (m n : Node X) : Prop :=
  n.1 ≤ m.1 ∧ n.2 = m.2 ∩ Iio n.1

def Diff {X : Type u} (s t : Set X) : Set X :=
  (s \ t) ∪ (t \ s)

def BinaryTree {X : Type u} [LinearOrder X] (T : Set (Node X)) : Prop :=
  (∀ n ∈ T, n.2 ⊆ Iio n.1) ∧
  (∀ a : X, ∃ s : Set X, (a, s) ∈ T) ∧
  (∀ m ∈ T, ∀ n : Node X, Extends m n → n ∈ T) ∧
  (∀ m ∈ T, ∀ n ∈ T, (Diff m.2 n.2 ∩ (Iio m.1 ∩ Iio n.1)).Finite) ∧
  (∀ a : X, ∀ s t : Set X, (a, s) ∈ T → t ⊆ Iio a →
    (Diff s t).Finite → (a, t) ∈ T)

def HasBranch {X : Type u} [LinearOrder X] (T : Set (Node X)) : Prop :=
  ∃ b : Set X, ∀ a : X, (a, b ∩ Iio a) ∈ T

def Suslin {X : Type u} [LinearOrder X] (T : Set (Node X)) : Prop :=
  ¬ HasBranch T ∧
  ∀ A : Set (Node X), A ⊆ T →
    (∀ m ∈ A, ∀ n ∈ A, m ≠ n → ¬ Extends m n) → A.Countable

def BranchClaim : Prop :=
  ∀ (X : Type u) [LinearOrder X] [WellFoundedLT X], OmegaOneOrder X →
    ∀ T : Set (Node X), BinaryTree T → HasBranch T

def SuslinClaim : Prop :=
  ∀ (X : Type u) [LinearOrder X] [WellFoundedLT X], OmegaOneOrder X →
    ∀ T : Set (Node X), BinaryTree T → Suslin T ∨ HasBranch T

theorem main : (PID.{u} → ¬ HandbookClaim.{u}) ∧
    (PID.{u} → ¬ BranchClaim.{u}) ∧ ¬ SuslinClaim.{u} := by sorry

end OMA.S_mo_145135
