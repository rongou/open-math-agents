import OMAStatements.S_arxiv_2008_00561

namespace OMA.R_arxiv_2008_00561_R1

open OMA.S_arxiv_2008_00561

/-- The five-vertex path supplies a common base case for all shorter paths. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), ¬ HasPathPivotMinor G 5 →
    ∃ o : Equiv.Perm (Fin n), ∀ j ≤ n, cutRank G o j ≤ 32

/-- Bound the modular-prime members of each remaining path exclusion class. -/
def H2 : Prop :=
  ∀ k : ℕ, 6 ≤ k → ∃ p : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    ¬ HasPathPivotMinor G k →
    (∀ M : Set (Fin n), (∀ z, z ∉ M → ∀ x ∈ M, ∀ y ∈ M, G.Adj z x ↔ G.Adj z y) →
      M = Set.univ ∨ M.Subsingleton) →
    ∃ o : Equiv.Perm (Fin n), ∀ j ≤ n, cutRank G o j ≤ p

/-- Lift a bound on the prime induced subgraphs in the exclusion class to the host. -/
def H3 : Prop :=
  ∀ (k : ℕ), 6 ≤ k → ∀ (p n : ℕ) (G : SimpleGraph (Fin n)), ¬ HasPathPivotMinor G k →
    (∀ (a : ℕ) (K : SimpleGraph (Fin a)), (K ↪g G) → ¬ HasPathPivotMinor K k →
      (∀ M : Set (Fin a), (∀ z, z ∉ M → ∀ x ∈ M, ∀ y ∈ M, K.Adj z x ↔ K.Adj z y) →
        M = Set.univ ∨ M.Subsingleton) →
      ∃ o : Equiv.Perm (Fin a), ∀ j ≤ a, cutRank K o j ≤ p) →
    ∃ o : Equiv.Perm (Fin n), ∀ j ≤ n, cutRank G o j ≤ (2*k-1)*(p+3)

private theorem shorter_path {n k : ℕ} {G : SimpleGraph (Fin n)} (hk : k ≤ 5)
    (h : HasPathPivotMinor G 5) : HasPathPivotMinor G k := by
  obtain ⟨H, chain, f, path⟩ := h
  let first := Fin.castLEEmb hk
  exact ⟨H, chain, first.trans f, fun i j => path (first i) (first j)⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2008_00561.main := by
  intro small prime lift k _
  by_cases hk : k ≤ 5
  · exact ⟨32, fun n G hn => small n G (fun h => hn (shorter_path hk h))⟩
  · have large : 6 ≤ k := by omega
    obtain ⟨p, hp⟩ := prime k large
    exact ⟨(2*k-1)*(p+3), fun n G hn =>
      lift k large p n G hn (fun a K _ ex pr => hp a K ex pr)⟩

end OMA.R_arxiv_2008_00561_R1
