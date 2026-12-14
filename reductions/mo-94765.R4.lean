import OMAStatements.S_mo_94765

/-! The original question is by MathOverflow user6976. The first case asks for a bounded
multiplier for all normalized decimal strings written with zeros and ones.
It is solved by a membership reconstruction using pair and triple shifts.
The second case is the remaining question with at least one other digit. -/

namespace OMA.R_mo_94765_R4
open OMA.S_mo_94765

def H1 : Prop := ∀ S T : Finset ℕ, 0∈S → 0∈T → (∑ i ∈ S, (10:ℕ)^i) < (∑ i ∈ T, (10:ℕ)^i) →
  ∃ n : ℕ, 0 < n ∧ n < (∑ i ∈ T, (10:ℕ)^i) ∧ digitSum (n*(∑ i ∈ S, (10:ℕ)^i)) ≠ digitSum (n*(∑ i ∈ T, (10:ℕ)^i))

def H2 : Prop := ∀ a b : ℕ, a < b → a%10 ≠ 0 → b%10 ≠ 0 →
  ¬(∃ S T : Finset ℕ, 0∈S ∧ 0∈T ∧ (∑ i ∈ S, (10:ℕ)^i)=a ∧ (∑ i ∈ T, (10:ℕ)^i)=b) →
  ∃ n : ℕ, 0 < n ∧ n < b ∧ digitSum (n*a) ≠ digitSum (n*b)

theorem main : H1 → H2 → type_of% @OMA.S_mo_94765.main := by
  intro binary remaining a b hab ha hb
  by_cases h : ∃ S T : Finset ℕ, 0∈S ∧ 0∈T ∧ (∑ i ∈ S, (10:ℕ)^i)=a ∧ (∑ i ∈ T, (10:ℕ)^i)=b
  · obtain ⟨S,T,hS,hT,rfl,rfl⟩ := h
    exact binary S T hS hT hab
  · exact remaining a b hab ha hb h

end OMA.R_mo_94765_R4
