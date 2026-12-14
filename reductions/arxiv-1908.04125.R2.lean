import OMAStatements.S_arxiv_1908_04125

/-!
# Reduction R2 for arxiv-1908.04125 (MLS conjecture)

Credit: @bigdegenenergy (reduction), @faddat (statement).

Split by solvability.
* H1 (the known case): every finite solvable group has a minimal logarithmic signature.
  This is the classical theorem of Magliveras et al. The proof goes by induction on |G|. Take a
  normal subgroup N whose quotient G/N has prime order. Concatenate a lifted transversal
  signature of G/N with an MLS of N; the lengths then add up to Σ βⱼ pⱼ.
* H2 (the open remainder): every finite non-solvable group has an MLS. Through
  extension-closure this comes down to the nonabelian simple groups, which is the open core.

Combination: every finite group is either solvable or not, so H1 and H2 together give the
statement.
-/

namespace OMA.R_arxiv_1908_04125_R2

def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], IsSolvable G →
    ∃ α : List (Finset G), OMA.S_arxiv_1908_04125.IsLogSignature α ∧
      (α.map Finset.card).sum = (Nat.card G).factorization.sum (fun p β => β * p)

def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], ¬ IsSolvable G →
    ∃ α : List (Finset G), OMA.S_arxiv_1908_04125.IsLogSignature α ∧
      (α.map Finset.card).sum = (Nat.card G).factorization.sum (fun p β => β * p)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1908_04125.main := by
  intro h1 h2 G _ _
  by_cases hs : IsSolvable G
  · exact h1 G hs
  · exact h2 G hs

end OMA.R_arxiv_1908_04125_R2
