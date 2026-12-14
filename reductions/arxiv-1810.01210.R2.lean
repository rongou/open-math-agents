import OMAStatements.S_arxiv_1810_01210

/-!
Reduction of Grytczuk's (k+2)-conjecture on k-Thue sequences (arXiv:1810.01210).
Credit: @bigdegenenergy

H1 (special case, provable now): k = 1, i.e. Thue's classical theorem that there are
square-free ternary words of every length (e.g. via the Thue / Thue–Morse morphism).
H2 (open remainder): every k ≥ 2 (the cited paper settles 2 ≤ k ≤ 8; k ≥ 9 is open).
Combination: case split on k = 1 versus k ≥ 2.
-/

namespace OMA.R_arxiv_1810_01210_R2

/-- k = 1: arbitrarily long square-free words over three symbols (Thue). -/
def H1 : Prop :=
  ∀ n : ℕ, ∃ x : ℕ → Fin 3, OMA.S_arxiv_1810_01210.IsKThue 1 n x

/-- Open remainder: k + 2 symbols suffice for k-Thue sequences whenever k ≥ 2. -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ n : ℕ, ∃ x : ℕ → Fin (k + 2), OMA.S_arxiv_1810_01210.IsKThue k n x

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1810_01210.main := by
  intro h1 h2 k hk n
  rcases Nat.lt_or_ge k 2 with hlt | hge
  · have hk1 : k = 1 := by omega
    subst hk1
    exact h1 n
  · exact h2 k hge n

end OMA.R_arxiv_1810_01210_R2
