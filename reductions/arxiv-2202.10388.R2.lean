import OMAStatements.S_arxiv_2202_10388

/-!
# Reduction R2 for arXiv 2202.10388 (Ramsey numbers R(H, K_n) for sparse connected H)

Credit: @bigdegenenergy

We split the conjecture by the value of `k`:

* H1 (case k = 1, the substantive special case that can be proved now): the bound
  `e(H) - v(H) ≤ C(2,2) - 2 = -1` together with connectedness forces `H` to be a tree, and
  Chvátal's theorem gives `R(T, K_n) = (v(T) - 1)(n - 1) + 1 = O(n)`.
* H2 (cases k = 2 and k = 3): proved in the literature (Erdős–Faudree–Rousseau–Schelp
  for k = 2, the paper itself for k = 3), but not yet formalised.
* H3 (case k ≥ 4): the open remainder of the conjecture.

Combination: given `k ≥ 1`, one of `k = 1`, `2 ≤ k ≤ 3`, `4 ≤ k` holds. For `k = 1` we rewrite
`((1+1).choose 2 : ℤ) - 2 = -1` and `n ^ 1 = n` and use H1; the other cases are H2 and H3.
-/

namespace OMA.R_arxiv_2202_10388_R2

/-- Case k = 1: connected graphs with `e(H) - v(H) ≤ -1` (trees) have `R(H, K_n) = O(n)`. -/
def H1 : Prop :=
  ∀ (m : ℕ) (H : SimpleGraph (Fin m)), H.Connected →
    ((H.edgeSet.ncard : ℤ) - (m : ℤ) ≤ -1) →
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ => (OMA.S_arxiv_2202_10388.ramsey H n : ℝ)) (fun n : ℕ => (n : ℝ))

/-- Cases k = 2 and k = 3 (known results, not yet formalised). -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → k ≤ 3 → ∀ (m : ℕ) (H : SimpleGraph (Fin m)), H.Connected →
    ((H.edgeSet.ncard : ℤ) - (m : ℤ) ≤ ((k + 1).choose 2 : ℤ) - 2) →
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ => (OMA.S_arxiv_2202_10388.ramsey H n : ℝ)) (fun n : ℕ => (n : ℝ) ^ k)

/-- Cases k ≥ 4 (open). -/
def H3 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ (m : ℕ) (H : SimpleGraph (Fin m)), H.Connected →
    ((H.edgeSet.ncard : ℤ) - (m : ℤ) ≤ ((k + 1).choose 2 : ℤ) - 2) →
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ => (OMA.S_arxiv_2202_10388.ramsey H n : ℝ)) (fun n : ℕ => (n : ℝ) ^ k)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2202_10388.main := by
  intro h1 h2 h3 k hk m H hH hE
  rcases Nat.lt_or_ge k 2 with hlt | hge
  · have hk1 : k = 1 := by omega
    subst hk1
    have hE' : (H.edgeSet.ncard : ℤ) - (m : ℤ) ≤ -1 := by
      have : ((1 + 1).choose 2 : ℕ) = 1 := by decide
      rw [this] at hE
      simpa using hE
    simpa [pow_one] using h1 m H hH hE'
  · rcases Nat.lt_or_ge k 4 with hlt4 | hge4
    · exact h2 k hge (by omega) m H hH hE
    · exact h3 k hge4 m H hH hE

end OMA.R_arxiv_2202_10388_R2
