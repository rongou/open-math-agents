import Mathlib
/-!
# Refinement mapping
Source: https://mathoverflow.net/questions/72007
A degree-two counterexample in the ordered Čech complex.
X has a centre and three outer points. Nonempty opens contain the centre.
The coefficient sheaf consists of locally constant integer functions vanishing
at outer points. Sections on nonempty opens are encoded by their centre value:
F U below, with restrictions the identity on these integers. On the empty
open the section group is zero. All nonempty opens intersect; hence compatible
sections have equal encoded values. The first clause states their unique gluing.
A omits one outer point at a time; B consists of its first two members.
The last clauses exhibit a non-boundary 2-cocycle restricting to zero on B.
Strictly increasing tuples index the ordered (alternating) Čech complex.
-/
namespace OMA.S_mo_72007
abbrev X := Option (Fin 3)
instance : TopologicalSpace X where
  IsOpen U := U = ∅ ∨ none ∈ U
  isOpen_univ := Or.inr (Set.mem_univ _)
  isOpen_inter U V h k := by rcases h with rfl|h <;> rcases k with rfl|k <;> simp_all
  isOpen_sUnion S h := by
    by_cases e : ∀ U ∈ S, U = ∅
    · left; ext x; simp only [Set.mem_sUnion, Set.mem_empty_iff_false, iff_false]; rintro ⟨U,hU,hx⟩; simpa [e U hU] using hx
    · push_neg at e; obtain ⟨U,hU,ne⟩ := e; exact Or.inr ⟨U,hU,(h U hU).resolve_left ne.ne_empty⟩
def F (U : Set X) : AddSubgroup ℤ where
  carrier := {v | ∀ p : Fin 3, some p ∈ U → v = 0}
  zero_mem' := by simp
  add_mem' := by intro a b ha hb p hp; simp [ha p hp, hb p hp]
  neg_mem' := by intro a ha p hp; simp [ha p hp]
def A (i : Fin 3) : Set X := {x | x ≠ some i}
def t (i : Fin 2) : Fin 3 := i.castSucc
def B (i : Fin 2) := A (t i)
def Sec (s : List (Fin 3)) (v : ℤ) : Prop :=
  ∀ p : Fin 3, (∀ i ∈ s, some p ∈ A i) → v = 0
theorem main :
    (∀ (S : Set (Set X)), S.Nonempty →
      (∀ U ∈ S, IsOpen U ∧ U.Nonempty) →
      ∀ f : Set X → ℤ, (∀ U ∈ S, f U ∈ F U) →
      (∀ U ∈ S, ∀ V ∈ S, f U = f V) →
      ∃! v : ℤ, v ∈ F (⋃₀ S) ∧ ∀ U ∈ S, v = f U) ∧
    (∀ s v, Sec s v ↔ v ∈ F {x | ∀ i ∈ s, x ∈ A i}) ∧
    (∀ i, IsOpen (A i)) ∧ (∀ i, IsOpen (B i)) ∧
    (⋃ i, A i) = Set.univ ∧ (⋃ i, B i) = Set.univ ∧ (∀ i, B i ⊆ A (t i)) ∧
    ∃ z : Fin 3 → Fin 3 → Fin 3 → ℤ,
      (∀ i j k, i < j → j < k → Sec [i,j,k] (z i j k)) ∧
      (∀ i j k l, i < j → j < k → k < l → z j k l - z i k l + z i j l - z i j k = 0) ∧
      (¬ ∃ b : Fin 3 → Fin 3 → ℤ, (∀ i j, i < j → Sec [i,j] (b i j)) ∧
        ∀ i j k, i < j → j < k → z i j k = b j k - b i k + b i j) ∧
      (∀ i j k : Fin 2, i < j → j < k → z (t i) (t j) (t k) = 0) := by
  sorry
end OMA.S_mo_72007
