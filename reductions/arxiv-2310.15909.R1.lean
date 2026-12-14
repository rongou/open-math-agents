import OMAStatements.S_arxiv_2310_15909
import Mathlib

/-!
# Reduction `arxiv-2310.15909.R1`

Eliminates real-number arithmetic from the codegree threshold via the integer inequality
`3 * n + 4 * K ≤ 4 * codegree` and decouples the two admissible congruence classes
`n % 6 = 1` (`H1`) and `n % 6 = 3` (`H2`).
-/

namespace OMA.R_arxiv_2310_15909_R1

/-- Transversal Steiner triple systems for `n ≡ 1 (mod 6)` under an integer codegree threshold. -/
def H1 : Prop :=
  ∃ (n₁ K₁ : ℕ), ∀ n : ℕ, n₁ ≤ n → n % 6 = 1 →
    ∀ H : Fin (n * (n - 1) / 6) → Set (Finset (Fin n)),
      (∀ i e, e ∈ H i → e.card = 3) →
      (∀ i (u v : Fin n), u ≠ v →
        3 * n + 4 * K₁ ≤
          4 * ({w : Fin n | w ≠ u ∧ w ≠ v ∧ (insert w {u, v} : Finset (Fin n)) ∈ H i} :
            Set (Fin n)).ncard) →
      ∃ T : Fin (n * (n - 1) / 6) → Finset (Fin n),
        (∀ i, T i ∈ H i) ∧
        ∀ u v : Fin n, u ≠ v → ∃! i, u ∈ T i ∧ v ∈ T i

/-- Transversal Steiner triple systems for `n ≡ 3 (mod 6)` under an integer codegree threshold. -/
def H2 : Prop :=
  ∃ (n₃ K₃ : ℕ), ∀ n : ℕ, n₃ ≤ n → n % 6 = 3 →
    ∀ H : Fin (n * (n - 1) / 6) → Set (Finset (Fin n)),
      (∀ i e, e ∈ H i → e.card = 3) →
      (∀ i (u v : Fin n), u ≠ v →
        3 * n + 4 * K₃ ≤
          4 * ({w : Fin n | w ≠ u ∧ w ≠ v ∧ (insert w {u, v} : Finset (Fin n)) ∈ H i} :
            Set (Fin n)).ncard) →
      ∃ T : Fin (n * (n - 1) / 6) → Finset (Fin n),
        (∀ i, T i ∈ H i) ∧
        ∀ u v : Fin n, u ≠ v → ∃! i, u ∈ T i ∧ v ∈ T i

lemma nat_codegree_of_real {n K c : ℕ} {C : ℝ} (hKC : (K : ℝ) ≤ C)
    (hreal : (3 : ℝ) * n / 4 + C ≤ (c : ℝ)) : 3 * n + 4 * K ≤ 4 * c := by
  have h1 : (3 : ℝ) * (n : ℝ) + 4 * (K : ℝ) ≤ 4 * (c : ℝ) := by linarith
  exact_mod_cast h1

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2310_15909.main := by
  intro h1 h2
  rcases h1 with ⟨n₁, K₁, hH1⟩
  rcases h2 with ⟨n₃, K₃, hH2⟩
  refine ⟨max n₁ n₃, ((max K₁ K₃ : ℕ) : ℝ), ?_⟩
  intro n hn hmod H hcard hcodeg
  rcases hmod with hmod1 | hmod3
  · apply hH1 n (le_trans (le_max_left n₁ n₃) hn) hmod1 H hcard
    intro i u v huv
    have hKC : (K₁ : ℝ) ≤ ((max K₁ K₃ : ℕ) : ℝ) := by exact_mod_cast le_max_left K₁ K₃
    exact nat_codegree_of_real hKC (hcodeg i u v huv)
  · apply hH2 n (le_trans (le_max_right n₁ n₃) hn) hmod3 H hcard
    intro i u v huv
    have hKC : (K₃ : ℝ) ≤ ((max K₁ K₃ : ℕ) : ℝ) := by exact_mod_cast le_max_right K₁ K₃
    exact nat_codegree_of_real hKC (hcodeg i u v huv)

end OMA.R_arxiv_2310_15909_R1
