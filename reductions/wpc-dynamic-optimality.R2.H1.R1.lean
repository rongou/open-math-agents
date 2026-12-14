import OMAReductions.R_wpc_dynamic_optimality_R2

open OMA.S_wpc_dynamic_optimality

namespace OMA.R_wpc_dynamic_optimality_R2_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n →
    ∀ o o' : OMA.S_wpc_dynamic_optimality.Tree (Fin n), IsBST o → IsBST o' →
      ∃ (m : ℕ) (O : ℕ → OMA.S_wpc_dynamic_optimality.Tree (Fin n)),
        m ≤ 2 * n ∧ O 0 = o ∧ O m = o' ∧
        (∀ i ≤ m, IsBST (O i)) ∧
        (∀ i < m, Rotation (O i) (O (i + 1)))

def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, 4 ≤ n →
    ∀ s s' o : OMA.S_wpc_dynamic_optimality.Tree (Fin n), IsBST s → IsBST s' → IsBST o →
      ∃ (m : ℕ) (S O : ℕ → OMA.S_wpc_dynamic_optimality.Tree (Fin n)) (b : ℕ → ℕ),
        S 0 = s ∧ O 0 = o ∧ S m = s' ∧ O m = o ∧
        (∀ i ≤ m, IsBST (S i) ∧ IsBST (O i)) ∧
        (∀ i < m,
          (S (i + 1) = S i ∧ Rotation (O i) (O (i + 1)) ∧ b i = 1) ∨
          (∃ (k : Fin n) (hs ho : SearchHit (Fin n)),
            search k (S i) [] = some hs ∧ search k (O i) [] = some ho ∧
            S (i + 1) = splayUp hs.key hs.left hs.right hs.ancestors ∧
            O (i + 1) = O i ∧ b i = 1 + ho.ancestors.length)) ∧
        (∑ i ∈ Finset.range m, b i) ≤ B * n

theorem main : H1 → H2 → OMA.R_wpc_dynamic_optimality_R2.H1 := by
  intro h1 h2
  rcases h2 with ⟨B, hB⟩
  refine ⟨B + 2, ?_⟩
  intro n hn s o s' o' hs ho hs' ho'
  rcases hB n hn s s' o hs hs' ho with
    ⟨m₁, S₁, O₁, b₁, hS₁0, hO₁0, hS₁m, hO₁m, hBST₁, hstep₁, hcost₁⟩
  rcases h1 n hn o o' ho ho' with
    ⟨m₂, O₂, hm₂, hO₂0, hO₂m, hBST₂, hrot₂⟩
  refine ⟨m₁ + m₂,
    fun i => if i ≤ m₁ then S₁ i else s',
    fun i => if i ≤ m₁ then O₁ i else O₂ (i - m₁),
    fun i => if i < m₁ then b₁ i else 1,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hS₁0]
  · simp [hO₁0]
  · by_cases h0 : m₂ = 0
    · subst h0
      simp [hS₁m]
    · have hgt : ¬ m₁ + m₂ ≤ m₁ := by omega
      simp [hgt]
  · by_cases h0 : m₂ = 0
    · subst h0
      simp [hO₁m, ← hO₂0, hO₂m]
    · have hgt : ¬ m₁ + m₂ ≤ m₁ := by omega
      simp [hgt, hO₂m]
  · intro i hi
    by_cases hle : i ≤ m₁
    · simp only [hle, ↓reduceIte]
      exact hBST₁ i hle
    · simp only [hle, ↓reduceIte]
      exact ⟨hs', hBST₂ (i - m₁) (by omega)⟩
  · intro i hi
    by_cases hlt : i < m₁
    · have hle : i ≤ m₁ := by omega
      have hle1 : i + 1 ≤ m₁ := by omega
      simp only [hle, hle1, hlt, ↓reduceIte]
      exact hstep₁ i hlt
    · left
      have hgt1 : ¬ i + 1 ≤ m₁ := by omega
      have hS_eq : (if i + 1 ≤ m₁ then S₁ (i + 1) else s') =
          (if i ≤ m₁ then S₁ i else s') := by
        by_cases heq : i = m₁
        · subst heq
          simp [hgt1, hS₁m]
        · have hgt : ¬ i ≤ m₁ := by omega
          simp [hgt, hgt1]
      have hO_eq : (if i ≤ m₁ then O₁ i else O₂ (i - m₁)) = O₂ (i - m₁) := by
        by_cases heq : i = m₁
        · subst heq
          simp [hO₁m, hO₂0]
        · have hgt : ¬ i ≤ m₁ := by omega
          simp [hgt]
      have hidx : i + 1 - m₁ = (i - m₁) + 1 := by omega
      refine ⟨hS_eq, ?_, ?_⟩
      · simp only [hO_eq, hgt1, ↓reduceIte, hidx]
        exact hrot₂ (i - m₁) (by omega)
      · simp [hlt]
  · rw [Finset.sum_range_add]
    have hsum1 :
        ∑ i ∈ Finset.range m₁, (if i < m₁ then b₁ i else 1) =
          ∑ i ∈ Finset.range m₁, b₁ i := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      have hlt : i < m₁ := Finset.mem_range.mp hi
      simp [hlt]
    have hsum2 :
        ∑ i ∈ Finset.range m₂, (if m₁ + i < m₁ then b₁ (m₁ + i) else 1) = m₂ := by
      have h1s :
          ∑ i ∈ Finset.range m₂, (if m₁ + i < m₁ then b₁ (m₁ + i) else 1) =
            ∑ _i ∈ Finset.range m₂, 1 := by
        refine Finset.sum_congr rfl ?_
        intro i _
        have hnot : ¬ m₁ + i < m₁ := by omega
        simp [hnot]
      rw [h1s]
      simp
    rw [hsum1, hsum2]
    have hmul : (B + 2) * n = B * n + 2 * n := by ring
    omega

end OMA.R_wpc_dynamic_optimality_R2_H1_R1
