import OMAStatements.S_arxiv_2504_03562

/-!
# Reduction of arxiv-2504.03562 (Sobolev regularity of the ∂̄-Neumann problem, DF index one)

The target says that on a bounded connected pseudoconvex domain with Diederich–Fornæss index
one, for every form degree 1 ≤ q ≤ n and Sobolev order s ≥ 0, there is C > 0 such that every
square-integrable (0,q)-form f with Sobolev bound B has a ∂̄-Neumann solution u with Sobolev
bound C·B.

It splits into the two classical ingredients:

* H1 (L² existence, Hörmander): on such a domain every square-integrable (0,q)-form f has a
  solution u of the ∂̄-Neumann problem □u = f.
* H2 (global regularity, the content of the paper): there is C > 0 such that *every*
  ∂̄-Neumann solution of a datum with Sobolev bound B has Sobolev bound C·B.

The main theorem takes C from H2 and the solution from H1.
-/

namespace OMA.R_arxiv_2504_03562_R1

open Set MeasureTheory OMA.S_arxiv_2504_03562
open scoped ContDiff SchwartzMap ComplexConjugate

/-- L² existence for the ∂̄-Neumann problem on bounded pseudoconvex domains. -/
def H1 : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ Ω : Set (E n), IsOpen Ω → IsConnected Ω → Bornology.IsBounded Ω →
    pseudoconvex Ω → dfIndexOne Ω → ∀ q : ℕ, 1 ≤ q → q ≤ n →
      ∀ f : Form n, squareIntegrableForm Ω q f → ∃ u : Form n, neumannSolution Ω q f u

/-- Global Sobolev regularity: an a priori bound for every ∂̄-Neumann solution. -/
def H2 : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ Ω : Set (E n), IsOpen Ω → IsConnected Ω → Bornology.IsBounded Ω →
    pseudoconvex Ω → dfIndexOne Ω → ∀ q : ℕ, 1 ≤ q → q ≤ n → ∀ s : ℝ, 0 ≤ s →
      ∃ C : ℝ, 0 < C ∧ ∀ (f : Form n) (B : ℝ), squareIntegrableForm Ω q f → 0 < B →
        sobolevBound Ω s f B → ∀ u : Form n, neumannSolution Ω q f u →
          sobolevBound Ω s u (C * B)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2504_03562.main := by
  intro h1 h2 n hn Ω hO hc hb hp hdf q hq1 hqn s hs
  obtain ⟨C, hC, hreg⟩ := h2 n hn Ω hO hc hb hp hdf q hq1 hqn s hs
  refine ⟨C, hC, fun f B hf hB hfs => ?_⟩
  obtain ⟨u, hu⟩ := h1 n hn Ω hO hc hb hp hdf q hq1 hqn f hf
  exact ⟨u, hu, hreg f B hf hB hfs u hu⟩

end OMA.R_arxiv_2504_03562_R1
