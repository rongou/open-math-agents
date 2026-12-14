import OMAStatements.S_arxiv_2507_03676

/-!
Reduction R1 for arxiv-2507.03676 (extension threshold, Conjecture 9.1).
Credit: @bigdegenenergy.

H1 (provable now, classical): the case Δ = 1, where H is a matching plus isolated
vertices. The threshold is exactly 1/2.
* Upper bound: if δ(G) ≥ (1/2 + γ)n, first place the partners of the prescribed
  vertices greedily (each image has ≥ (1/2+γ)n neighbours, at most 2ηn are used).
  The leftover host graph then has minimum degree above half its order, so by
  Dirac it is Hamiltonian, and it contains any matching on the leftover vertices.
* Lower bound: for d < 1/2, take G to be two disjoint cliques of equal odd size,
  H a perfect matching, and S = ∅. Then G has no perfect matching.

H2 (open remainder): the conjecture for every Δ ≥ 2.

Combination: for Δ > 0, either Δ = 1 (use H1, since (1:ℝ)/(1+1) = 1/2) or
Δ ≥ 2 (use H2).
-/

namespace OMA.R_arxiv_2507_03676_R1

def H1 : Prop :=
  IsLeast {d : ℝ | OMA.S_arxiv_2507_03676.ExtensionAt 1 d} ((1 : ℝ) / 2)

def H2 : Prop :=
  ∀ Δ : ℕ, 2 ≤ Δ →
    IsLeast {d : ℝ | OMA.S_arxiv_2507_03676.ExtensionAt Δ d} ((Δ : ℝ) / (Δ + 1))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2507_03676.main := by
  intro h1 h2 Δ hΔ
  rcases Nat.lt_or_ge Δ 2 with h | h
  · have hΔ1 : Δ = 1 := by omega
    subst hΔ1
    have e : ((1 : ℕ) : ℝ) / ((1 : ℕ) + 1) = (1 : ℝ) / 2 := by norm_num
    rw [e]
    exact h1
  · exact h2 Δ h

end OMA.R_arxiv_2507_03676_R1
