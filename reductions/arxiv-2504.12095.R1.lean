import OMAStatements.S_arxiv_2504_12095

/-!
Reduction for Conjecture 1.1 of Abreu, Goedgebeur, Jooken, Romaniello and
Van den Eede (arXiv:2504.12095), the 2-factor Hamiltonian conjecture of Funk,
Jackson, Labbate and Sheehan (2003).
Credit: @bigdegenenergy

We prove the complete degree `k ≤ 2` classification directly here (every
connected 2-regular graph on `Fin n` is isomorphic to `SimpleGraph.cycleGraph n`,
and no graph of degree `k ≤ 1` is two-factor Hamiltonian), and reduce the
remaining `k ≥ 3` regime to:
- `H1`: the classical Funk–Jackson–Labbate–Sheehan parity obstruction ruling out
  all `k`-regular (`k ≥ 3`) bipartite two-factor Hamiltonian graphs when
  `n % 4 ≠ 2`;
- `H2`: the open `n % 4 = 2`, `k ≥ 3` characterization (`k = 3` and `Built G`).
-/

namespace OMA.R_arxiv_2504_12095_R1

/-- The Funk–Jackson–Labbate–Sheehan parity obstruction: for `n % 4 ≠ 2` and
`3 ≤ k`, no `k`-regular bipartite graph on `Fin n` is two-factor Hamiltonian. -/
def H1 : Prop :=
  ∀ (n k : ℕ) (G : SimpleGraph (Fin n)),
    n % 4 ≠ 2 → 3 ≤ k → G.IsBipartite →
    (∀ v, (G.neighborSet v).ncard = k) →
    ¬ OMA.S_arxiv_2504_12095.TwoFactorHamiltonian G

/-- The open characterization on `n ≡ 2 (mod 4)` vertices: every `k`-regular
bipartite two-factor Hamiltonian graph on `Fin n` with `n % 4 = 2` and `3 ≤ k`
is cubic and obtained from `K_{3,3}` and the Heawood graph by star products. -/
def H2 : Prop :=
  ∀ (n k : ℕ) (G : SimpleGraph (Fin n)),
    n % 4 = 2 → 3 ≤ k → G.IsBipartite →
    (∀ v, (G.neighborSet v).ncard = k) →
    OMA.S_arxiv_2504_12095.TwoFactorHamiltonian G →
    k = 3 ∧ OMA.S_arxiv_2504_12095.Built G

lemma ncard_neighborSet_eq_degree {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (v : Fin n) :
    (G.neighborSet v).ncard = G.degree v := by
  calc
    (G.neighborSet v).ncard = ((G.neighborFinset v : Finset (Fin n)) : Set (Fin n)).ncard := by
      rw [G.coe_neighborFinset]
    _ = (G.neighborFinset v).card := Set.ncard_coe_finset _
    _ = G.degree v := SimpleGraph.card_neighborFinset_eq_degree G v

lemma connected_two_regular_iso_cycleGraph {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hconn : G.Connected) (hreg : G.IsRegularOfDegree 2) :
    Nonempty (G ≃g SimpleGraph.cycleGraph n) := by
  obtain ⟨v₀⟩ := hconn.nonempty
  have hn3 : 3 ≤ n := by
    have hcard : (insert v₀ (G.neighborFinset v₀)).card = 3 := by
      simp [SimpleGraph.card_neighborFinset_eq_degree, hreg v₀]
    have hle : (insert v₀ (G.neighborFinset v₀)).card ≤ (Finset.univ : Finset (Fin n)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    simpa [hcard] using hle
  have hnt : Nontrivial (Fin n) := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩
  have hnotAcyc : ¬ G.IsAcyclic := by
    intro hAcyc
    have hTree : G.IsTree := ⟨hconn, hAcyc⟩
    obtain ⟨v, hv⟩ := hTree.exists_vert_degree_one_of_nontrivial
    have h2 := hreg v
    omega
  rw [SimpleGraph.isAcyclic_iff_free_cycleGraph] at hnotAcyc
  push Not at hnotAcyc
  obtain ⟨m, hm3, ⟨f⟩⟩ := hnotAcyc
  have hdeg_cycle : ∀ i : Fin m, ((SimpleGraph.cycleGraph m).neighborSet i).ncard = 2 := by
    intro i
    obtain ⟨m', rfl⟩ : ∃ m' : ℕ, m = m' + 3 := ⟨m - 3, by omega⟩
    rw [ncard_neighborSet_eq_degree, SimpleGraph.cycleGraph_degree_three_le]
  have hinj : Function.Injective f := f.injective
  have hnbhd : ∀ i : Fin m, G.neighborSet (f i) = f '' (SimpleGraph.cycleGraph m).neighborSet i := by
    intro i
    have hsub : f '' (SimpleGraph.cycleGraph m).neighborSet i ⊆ G.neighborSet (f i) := by
      rintro _ ⟨j, hj, rfl⟩
      exact f.toHom.map_adj hj
    have hcard_im : (f '' (SimpleGraph.cycleGraph m).neighborSet i).ncard = 2 := by
      rw [Set.ncard_image_of_injective _ hinj, hdeg_cycle i]
    have hcard_G : (G.neighborSet (f i)).ncard = 2 := by
      rw [ncard_neighborSet_eq_degree, hreg (f i)]
    exact (Set.eq_of_subset_of_ncard_le hsub (by omega)).symm
  have hclosed : ∀ u v : Fin n, u ∈ Set.range f → G.Adj u v → v ∈ Set.range f := by
    rintro _ v ⟨i, rfl⟩ hadj
    have hv : v ∈ G.neighborSet (f i) := hadj
    rw [hnbhd i] at hv
    rcases hv with ⟨j, _, rfl⟩
    exact ⟨j, rfl⟩
  have hsurj : Function.Surjective f := by
    intro u
    obtain ⟨w⟩ := hconn (f ⟨0, by omega⟩) u
    have hwalk : ∀ {a b : Fin n} (p : G.Walk a b), a ∈ Set.range f → b ∈ Set.range f := by
      intro a b p ha
      induction p with
      | nil => exact ha
      | cons hadj _ ih => exact ih (hclosed _ _ ha hadj)
    exact hwalk w ⟨⟨0, by omega⟩, rfl⟩
  have hbij : Function.Bijective f := ⟨f.injective, hsurj⟩
  have hmn : m = n := by
    simpa using Fintype.card_eq.mpr ⟨Equiv.ofBijective f hbij⟩
  subst hmn
  have hadj_iff : ∀ {i j : Fin m}, G.Adj (f i) (f j) ↔ (SimpleGraph.cycleGraph m).Adj i j := by
    intro i j
    constructor
    · intro hadj
      have hj : f j ∈ G.neighborSet (f i) := hadj
      rw [hnbhd i] at hj
      rcases hj with ⟨r, hr, hfr⟩
      cases f.injective hfr
      exact hr
    · exact fun hadj => f.toHom.map_adj hadj
  exact ⟨(RelIso.mk (Equiv.ofBijective f hbij) hadj_iff).symm⟩

lemma degree_le_two_case {n k : ℕ} (G : SimpleGraph (Fin n)) (hk : k ≤ 2)
    (hReg : ∀ v, (G.neighborSet v).ncard = k)
    (hTFH : OMA.S_arxiv_2504_12095.TwoFactorHamiltonian G) :
    k = 2 ∧ Nonempty (G ≃g SimpleGraph.cycleGraph n) := by
  classical
  obtain ⟨⟨F, hFG, hFreg⟩, hFall⟩ := hTFH
  have hFconn : F.Connected := hFall F hFG hFreg
  obtain ⟨v₀⟩ := hFconn.nonempty
  have hFcard : ∀ v : Fin n, (F.neighborSet v).ncard = 2 := by
    intro v
    rw [ncard_neighborSet_eq_degree, hFreg v]
  have h2le : 2 ≤ k := by
    have hle : (F.neighborSet v₀).ncard ≤ (G.neighborSet v₀).ncard :=
      Set.ncard_le_ncard (SimpleGraph.neighborSet_mono hFG v₀)
    rw [hFcard v₀, hReg v₀] at hle
    exact hle
  have hk2 : k = 2 := by omega
  have hFG_eq : F = G := by
    ext u v
    change v ∈ F.neighborSet u ↔ v ∈ G.neighborSet u
    have h_eq : F.neighborSet u = G.neighborSet u :=
      Set.eq_of_subset_of_ncard_le (SimpleGraph.neighborSet_mono hFG u)
        (by rw [hReg u, hFcard u, hk2])
    rw [h_eq]
  subst hFG_eq
  exact ⟨hk2, connected_two_regular_iso_cycleGraph F hFconn hFreg⟩

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2504_12095.main := by
  intro h1 h2 n k G hBip hReg hTFH
  by_cases hk : k ≤ 2
  · exact Or.inl (degree_le_two_case G hk hReg hTFH)
  · have hk3 : 3 ≤ k := by omega
    by_cases hmod : n % 4 = 2
    · exact Or.inr (h2 n k G hmod hk3 hBip hReg hTFH)
    · exact False.elim (h1 n k G hmod hk3 hBip hReg hTFH)

end OMA.R_arxiv_2504_12095_R1
