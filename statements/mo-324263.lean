import Mathlib.Topology.Homotopy.Contractible

namespace OMA.S_mo_324263

def OrderComplex (P : Type*) [Fintype P] [PartialOrder P] : Set (P → ℝ) :=
  {x | (∀ p, 0 ≤ x p) ∧
       (∑ p : P, x p = 1) ∧
       IsChain (· ≤ ·) {p : P | x p ≠ 0}}

noncomputable def orderComplexFun {P Q : Type*} [Fintype P] [PartialOrder P]
    [Fintype Q] [PartialOrder Q] (f : P →o Q) (x : P → ℝ) : Q → ℝ :=
  open Classical in
  fun q => ∑ p ∈ Finset.univ.filter (fun p => f p = q), x p

def IsBeatPoint {P : Type*} [PartialOrder P] (x : P) : Prop :=
  (∃ m : P, x < m ∧ ∀ y : P, x < y → m ≤ y) ∨
  (∃ m : P, m < x ∧ ∀ y : P, y < x → y ≤ m)

def IsConeSubcomplex {P : Type*} [Fintype P] [PartialOrder P] (K : Set (P → ℝ)) : Prop :=
  open Classical in
  K ⊆ OrderComplex P ∧
  ∃ p₀ : P,
    (fun q => if q = p₀ then (1 : ℝ) else 0) ∈ K ∧
    ∀ x ∈ K, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      (fun q => (1 - t) * x q + t * (if q = p₀ then 1 else 0)) ∈ K

theorem main :
    (∀ (P Q : Type*) [Fintype P] [PartialOrder P] [Fintype Q] [PartialOrder Q]
        (f g : P →o Q), f ≤ g →
      ∃ (F G : C(OrderComplex P, OrderComplex Q)),
        (∀ x, (F x : Q → ℝ) = orderComplexFun f x.1) ∧
        (∀ x, (G x : Q → ℝ) = orderComplexFun g x.1) ∧
        ContinuousMap.Homotopic F G) ∧
    (∀ (P : Type*) [Fintype P] [PartialOrder P] (f : P →o P) (p₀ : P),
      ((∀ x, x ≤ f x ∧ p₀ ≤ f x) ∨ (∀ x, f x ≤ x ∧ f x ≤ p₀)) →
      ContractibleSpace (OrderComplex P)) ∧
    (∀ (P : Type*) [Fintype P] [PartialOrder P],
      ((∃ t : P, ∀ x, x ≤ t) ∨ (∃ b : P, ∀ x, b ≤ x)) →
      ContractibleSpace (OrderComplex P)) ∧
    (∀ (P : Type*) [Fintype P] [PartialOrder P] [DecidableEq P] (x : P),
      IsBeatPoint x →
      Nonempty (ContinuousMap.HomotopyEquiv (OrderComplex P) (OrderComplex {y : P // y ≠ x}))) ∧
    (∀ (P : Type*) [Fintype P] [PartialOrder P] (K : Set (P → ℝ)),
      IsConeSubcomplex K → ContractibleSpace K) ∧
    (∃ (P : Type) (_ : Fintype P) (_ : PartialOrder P),
      Fintype.card P = 2 ∧ ¬ ContractibleSpace (OrderComplex P)) := by
  sorry

end OMA.S_mo_324263
