import OMAStatements.S_arxiv_2503_01665

/-!
Reduction of Lew, Nevo, Peled, and Raz, arXiv:2503.01665, Conjecture 9.
Credit: @bigdegenenergy
-/

namespace OMA.R_arxiv_2503_01665_R1

open scoped BigOperators

/-- Universal Rado-Hall upper bound: for every dimension d >= 3, face dimension 1 <= k <= d - 1,
and k-dimensional simplicial complex X on n >= d + 2 vertices, the generic k-volume rigidity rank
(via the Cayley-Menger determinant) is at most the maximum size of a generically d-independent
edge set admitting an injective incidence assignment into the k-faces. -/
def H1 : Prop :=
  ∀ (d k n : ℕ), 3 ≤ d → 1 ≤ k → k ≤ d - 1 → d + 2 ≤ n →
    ∀ X : Finset (Finset (Fin n)),
      (∀ v : Fin n, {v} ∈ X) →
      (∀ A ∈ X, ∀ B ⊆ A, B ∈ X) →
      (∀ A ∈ X, A.card ≤ k + 1) →
      (∃ A ∈ X, A.card = k + 1) →
      let squaredDistance (p : Fin n → Fin d → ℝ) (u v : Fin n) : ℝ :=
        ∑ j : Fin d, (p u j - p v j) ^ 2
      let squaredEdgeLength (p : Fin n → Fin d → ℝ) (edge : Finset (Fin n)) : ℝ :=
        ∑ u ∈ edge, ∑ v ∈ edge, if u < v then squaredDistance p u v else 0
      let cayleyMenger (p : Fin n → Fin d → ℝ) (face : Finset (Fin n)) : ℝ :=
        Matrix.det (fun
          | none, none => 0
          | none, some _ => 1
          | some _, none => 1
          | some u, some v => squaredDistance p u.val v.val :
          Matrix (Option ↥face) (Option ↥face) ℝ)
      let genericRank (rows : Finset (Finset (Fin n)))
          (invariant : (Fin n → Fin d → ℝ) → Finset (Fin n) → ℝ) : ℕ :=
        sSup (Set.range fun p : Fin n → Fin d → ℝ =>
          Matrix.rank (fun (row : ↥rows) (col : Fin n × Fin d) =>
            fderiv ℝ (fun q : Fin n → Fin d → ℝ => invariant q row.val) p
              (Pi.single col.1 (Pi.single col.2 1))))
      let edges := X.filter fun A => A.card = 2
      let faces := X.filter fun A => A.card = k + 1
      let independentMatchingRank : ℕ :=
        sSup {m | ∃ chosen : Finset (Finset (Fin n)),
          chosen ⊆ edges ∧ chosen.card = m ∧
          genericRank chosen squaredEdgeLength = m ∧
          ∃ assign : ↥chosen → ↥faces,
            Function.Injective assign ∧ ∀ e : ↥chosen, e.val ⊆ (assign e).val}
      genericRank faces cayleyMenger ≤ independentMatchingRank

/-- Classical k = 1 lower bound: for 1-dimensional simplicial complexes in R^d (d >= 3, n >= d + 2),
the independent edge-matching rank is at most the generic 1-volume (Cayley-Menger) rigidity rank. -/
def H2 : Prop :=
  ∀ (d n : ℕ), 3 ≤ d → d + 2 ≤ n →
    ∀ X : Finset (Finset (Fin n)),
      (∀ v : Fin n, {v} ∈ X) →
      (∀ A ∈ X, ∀ B ⊆ A, B ∈ X) →
      (∀ A ∈ X, A.card ≤ 2) →
      (∃ A ∈ X, A.card = 2) →
      let squaredDistance (p : Fin n → Fin d → ℝ) (u v : Fin n) : ℝ :=
        ∑ j : Fin d, (p u j - p v j) ^ 2
      let squaredEdgeLength (p : Fin n → Fin d → ℝ) (edge : Finset (Fin n)) : ℝ :=
        ∑ u ∈ edge, ∑ v ∈ edge, if u < v then squaredDistance p u v else 0
      let cayleyMenger (p : Fin n → Fin d → ℝ) (face : Finset (Fin n)) : ℝ :=
        Matrix.det (fun
          | none, none => 0
          | none, some _ => 1
          | some _, none => 1
          | some u, some v => squaredDistance p u.val v.val :
          Matrix (Option ↥face) (Option ↥face) ℝ)
      let genericRank (rows : Finset (Finset (Fin n)))
          (invariant : (Fin n → Fin d → ℝ) → Finset (Fin n) → ℝ) : ℕ :=
        sSup (Set.range fun p : Fin n → Fin d → ℝ =>
          Matrix.rank (fun (row : ↥rows) (col : Fin n × Fin d) =>
            fderiv ℝ (fun q : Fin n → Fin d → ℝ => invariant q row.val) p
              (Pi.single col.1 (Pi.single col.2 1))))
      let edges := X.filter fun A => A.card = 2
      let independentMatchingRank : ℕ :=
        sSup {m | ∃ chosen : Finset (Finset (Fin n)),
          chosen ⊆ edges ∧ chosen.card = m ∧
          genericRank chosen squaredEdgeLength = m ∧
          ∃ assign : ↥chosen → ↥edges,
            Function.Injective assign ∧ ∀ e : ↥chosen, e.val ⊆ (assign e).val}
      independentMatchingRank ≤ genericRank edges cayleyMenger

/-- Higher-dimensional sufficiency lower bound (open core of Conjecture 9 of Lew, Nevo, Peled,
and Raz): for 2 <= k <= d - 1 and n >= d + 2, the independent edge-matching rank is at most
the generic k-volume rigidity rank. -/
def H3 : Prop :=
  ∀ (d k n : ℕ), 3 ≤ d → 2 ≤ k → k ≤ d - 1 → d + 2 ≤ n →
    ∀ X : Finset (Finset (Fin n)),
      (∀ v : Fin n, {v} ∈ X) →
      (∀ A ∈ X, ∀ B ⊆ A, B ∈ X) →
      (∀ A ∈ X, A.card ≤ k + 1) →
      (∃ A ∈ X, A.card = k + 1) →
      let squaredDistance (p : Fin n → Fin d → ℝ) (u v : Fin n) : ℝ :=
        ∑ j : Fin d, (p u j - p v j) ^ 2
      let squaredEdgeLength (p : Fin n → Fin d → ℝ) (edge : Finset (Fin n)) : ℝ :=
        ∑ u ∈ edge, ∑ v ∈ edge, if u < v then squaredDistance p u v else 0
      let cayleyMenger (p : Fin n → Fin d → ℝ) (face : Finset (Fin n)) : ℝ :=
        Matrix.det (fun
          | none, none => 0
          | none, some _ => 1
          | some _, none => 1
          | some u, some v => squaredDistance p u.val v.val :
          Matrix (Option ↥face) (Option ↥face) ℝ)
      let genericRank (rows : Finset (Finset (Fin n)))
          (invariant : (Fin n → Fin d → ℝ) → Finset (Fin n) → ℝ) : ℕ :=
        sSup (Set.range fun p : Fin n → Fin d → ℝ =>
          Matrix.rank (fun (row : ↥rows) (col : Fin n × Fin d) =>
            fderiv ℝ (fun q : Fin n → Fin d → ℝ => invariant q row.val) p
              (Pi.single col.1 (Pi.single col.2 1))))
      let edges := X.filter fun A => A.card = 2
      let faces := X.filter fun A => A.card = k + 1
      let independentMatchingRank : ℕ :=
        sSup {m | ∃ chosen : Finset (Finset (Fin n)),
          chosen ⊆ edges ∧ chosen.card = m ∧
          genericRank chosen squaredEdgeLength = m ∧
          ∃ assign : ↥chosen → ↥faces,
            Function.Injective assign ∧ ∀ e : ↥chosen, e.val ⊆ (assign e).val}
      independentMatchingRank ≤ genericRank faces cayleyMenger

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2503_01665.main := by
  intro h1 h2 h3 d k n hd hk hkd hn X hv hdown hle hex
  apply Nat.le_antisymm
  · exact h1 d k n hd hk hkd hn X hv hdown hle hex
  · rcases hk.eq_or_lt with h1k | hk2
    · subst h1k
      exact h2 d n hd hn X hv hdown hle hex
    · exact h3 d k n hd hk2 hkd hn X hv hdown hle hex

end OMA.R_arxiv_2503_01665_R1
