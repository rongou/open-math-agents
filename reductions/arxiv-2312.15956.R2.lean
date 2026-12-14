import OMAStatements.S_arxiv_2312_15956
/-!
# Rainbow Turán densities via finite upper bounds

Credit: @Deldor14. Source: arXiv:2312.15956, Section 1.1.
This reduction treats the full loopless multigraph convention in the catalogue.
The two private definitions are restated transparently. Desk note 1809546
points out why averaging the minimum of colour densities does not suffice.
The finite comparison here allows a summable squared error from deletion.
The residual arithmetic question is the algebraicity of an explicit infimum.
-/
open Filter
open scoped Topology
namespace OMA.R_arxiv_2312_15956_R2

/-- Quantitative comparison across arbitrary finite orders. -/
def H1 : Prop :=
  ∀ {v m : ℕ} (left right : Fin m → Fin v), 0 < m →
    (∀ e, left e ≠ right e) → ∀ k : ℕ, 0 < k →
    let d : ℕ → ℝ := fun n =>
      ((sSup {r : ℕ | ∃ G : Fin k → SimpleGraph (Fin n),
        ¬ (∃ (place : Fin v ↪ Fin n) (color : Fin m ↪ Fin k),
          ∀ e, (G (color e)).Adj (place (left e)) (place (right e))) ∧
        ∀ i, r ≤ (G i).edgeSet.ncard} : ℕ) : ℝ) / n.choose 2
    ∀ n N : ℕ, 2 ≤ n → n ≤ N →
      d N ≤ d n + Real.sqrt (4 * (k : ℝ) / n)

/-- An infimum of explicit finite expressions, without any convergence assumption. -/
def H2 : Prop :=
  ∀ {v m : ℕ} (left right : Fin m → Fin v), 0 < m →
    (∀ e, left e ≠ right e) → ∀ k : ℕ, 0 < k →
    let d : ℕ → ℝ := fun n =>
      ((sSup {r : ℕ | ∃ G : Fin k → SimpleGraph (Fin n),
        ¬ (∃ (place : Fin v ↪ Fin n) (color : Fin m ↪ Fin k),
          ∀ e, (G (color e)).Adj (place (left e)) (place (right e))) ∧
        ∀ i, r ≤ (G i).edgeSet.ncard} : ℕ) : ℝ) / n.choose 2
    IsAlgebraic ℚ (sInf ({x : ℝ | ∃ n : ℕ, 2 ≤ n ∧ x = d n + Real.sqrt (4 * (k : ℝ) / n)}))

lemma convergence (d : ℕ → ℝ) (k : ℕ) (nn : ∀ n, 0 ≤ d n)
    (h : ∀ n N : ℕ, 2 ≤ n → n ≤ N → d N ≤ d n + Real.sqrt (4 * (k : ℝ) / n)) :
    Tendsto d atTop (𝓝 (sInf ({x : ℝ | ∃ n : ℕ, 2 ≤ n ∧ x = d n + Real.sqrt (4 * (k : ℝ) / n)}))) := by
  have bb : BddBelow ({x : ℝ | ∃ n : ℕ, 2 ≤ n ∧ x = d n + Real.sqrt (4 * (k : ℝ) / n)}) := by
    refine ⟨0,?_⟩
    rintro _ ⟨n,_,rfl⟩
    exact add_nonneg (nn n) (Real.sqrt_nonneg _)
  have ne : ({x : ℝ | ∃ n : ℕ, 2 ≤ n ∧ x = d n + Real.sqrt (4 * (k : ℝ) / n)}).Nonempty := ⟨_,2,le_rfl,rfl⟩
  have hz : Tendsto (fun n : ℕ => Real.sqrt (4 * (k : ℝ) / n)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := 4 * (k : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ)) |>.sqrt
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [eventually_ge_atTop 2, hz.eventually (gt_mem_nhds (sub_pos.mpr ha))] with n hn he
    have := csInf_le bb (show d n + Real.sqrt (4 * (k : ℝ) / n) ∈ {x : ℝ | ∃ n : ℕ, 2 ≤ n ∧ x = d n + Real.sqrt (4 * (k : ℝ) / n)} from ⟨n,hn,rfl⟩)
    change Real.sqrt (4 * (k : ℝ) / n) < _ at he
    linarith
  · intro b hb
    obtain ⟨x,⟨n,hn,rfl⟩,lt⟩ := exists_lt_of_csInf_lt ne hb
    exact (eventually_ge_atTop n).mono fun N hN => (h n N hn hN).trans_lt lt

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2312_15956.main := by
  intro finite_bound algebraic v m left right hm hne k hk
  let d : ℕ → ℝ := fun n =>
    ((sSup {r : ℕ | ∃ G : Fin k → SimpleGraph (Fin n),
      ¬ (∃ (place : Fin v ↪ Fin n) (color : Fin m ↪ Fin k),
        ∀ e, (G (color e)).Adj (place (left e)) (place (right e))) ∧
      ∀ i, r ≤ (G i).edgeSet.ncard} : ℕ) : ℝ) / n.choose 2
  refine ⟨sInf ({x : ℝ | ∃ n : ℕ, 2 ≤ n ∧ x = d n + Real.sqrt (4 * (k : ℝ) / n)}),algebraic left right hm hne k hk,?_⟩
  exact convergence d k (fun n => by unfold d; positivity)
    (finite_bound left right hm hne k hk)
end OMA.R_arxiv_2312_15956_R2
