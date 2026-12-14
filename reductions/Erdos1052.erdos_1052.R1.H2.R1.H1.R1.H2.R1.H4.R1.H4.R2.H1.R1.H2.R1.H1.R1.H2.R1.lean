import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H1_R1_H2_R1_H1_R1

-- Credit: @PianothShaveck
/-! The support certificate in H1 uses the dyadic search of @aroth01 and @cristian-frunze
as implemented by @ChristFollower873461 (#60813), adapted to the 17-core in #100752.
The starting primes and gaps are from @sarrazola (#78946). -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H1_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=17) →
    256 ∣ n.factorization 17 → padicValNat 2 n % 4 = 2 →
    (∀ c ∈ ([3,5,7,13,67,2311,4621] : List ℕ), c∣n) → (¬127∣n) →
    (∀ p : ℕ, p.Prime → p≠2 → p≠17 → p∣n → ¬13∣p+1) →
    (∀ p : ℕ, p.Prime → p≠2 → p≠17 → p∣n → p∉([3,5,7,13,67,2311,4621] : List ℕ) → 24937≤p) →
    (∀ q ∈ ([67,2311] : List ℕ), ∃! p : ℕ, p.Prime ∧ p≠2 ∧ p≠17 ∧ p∣n ∧ q∣p+1) →
    (∃! p : ℕ, p.Prime ∧ p≠2 ∧ p≠17 ∧ p∣n ∧ 4621∣p+1 ∧ 314227≤p) →
    30 ≤ padicValNat 2 n → 34303∣n ∧ (131071∣n ∨ 274423∣n)

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=17) →
    256 ∣ n.factorization 17 → padicValNat 2 n % 4 = 2 →
    (∀ c ∈ ([3,5,7,13,67,2311,4621,34303,131071] : List ℕ), c∣n) → (¬127∣n) →
    (∀ p : ℕ, p.Prime → p≠2 → p≠17 → p∣n → ¬13∣p+1) →
    (∀ p : ℕ, p.Prime → p≠2 → p≠17 → p∣n → p∉([3,5,7,13,67,2311,4621] : List ℕ) → 24937≤p) →
    (∀ q ∈ ([67,2311] : List ℕ), ∃! p : ℕ, p.Prime ∧ p≠2 ∧ p≠17 ∧ p∣n ∧ q∣p+1) →
    (∃! p : ℕ, p.Prime ∧ p≠2 ∧ p≠17 ∧ p∣n ∧ 4621∣p+1 ∧ 314227≤p) →
    ∀ u : ℕ, 1<u → padicValNat 2 n=6*u →
      (∀ r : ℕ, r.Prime → r∣u → 283≤r ∧ (r%8=1 ∨ r%8=3)) → padicValNat 2 n≤A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=17) →
    256 ∣ n.factorization 17 → padicValNat 2 n % 4 = 2 →
    (∀ c ∈ ([3,5,7,13,67,2311,4621,34303,274423] : List ℕ), c∣n) → (¬127∣n) →
    (∀ p : ℕ, p.Prime → p≠2 → p≠17 → p∣n → ¬13∣p+1) →
    (∀ p : ℕ, p.Prime → p≠2 → p≠17 → p∣n → p∉([3,5,7,13,67,2311,4621] : List ℕ) → 24937≤p) →
    (∀ q ∈ ([67,2311] : List ℕ), ∃! p : ℕ, p.Prime ∧ p≠2 ∧ p≠17 ∧ p∣n ∧ q∣p+1) →
    (∃! p : ℕ, p.Prime ∧ p≠2 ∧ p≠17 ∧ p∣n ∧ 4621∣p+1 ∧ 314227≤p) →
    ∀ u : ℕ, 1<u → padicValNat 2 n=6*u →
      (∀ r : ℕ, r.Prime → r∣u → 283≤r ∧ (r%8=1 ∨ r%8=3)) → padicValNat 2 n≤A

set_option maxRecDepth 8192 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H1_R1_H2_R1_H1_R1.H2 := by
  classical
  rintro hsupp ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max 30 (max A B), ?_⟩
  intro n h uniq ex hmod hX h127 no13 gap su sup u hu hm6 hr
  by_cases small : padicValNat 2 n ≤ 30
  · exact small.trans (le_max_left _ _)
  obtain ⟨d34303, ha | hb⟩ := hsupp n h uniq ex hmod hX h127 no13 gap su sup (by omega)
  · apply le_trans _ ((le_max_left A B).trans (le_max_right 30 _))
    apply hA n h uniq ex hmod _ h127 no13 gap su sup u hu hm6 hr
    intro c hc
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact hX _ (by decide) | assumption
  · apply le_trans _ ((le_max_right A B).trans (le_max_right 30 _))
    apply hB n h uniq ex hmod _ h127 no13 gap su sup u hu hm6 hr
    intro c hc
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact hX _ (by decide) | assumption

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H1_R1_H2_R1_H1_R1_H2_R1
