import OMAStatements.S_opg_star_chromatic_index_of_cubic_graphs

/-!
Reduction of `opg-star-chromatic-index-of-cubic-graphs`:
1. Unconditionally discharges all graphs with `m ≤ 6` edges by assigning each edge its own
   distinct color via `Fin.castLE`.
2. Splits remaining subcubic multigraphs (`7 ≤ m`) into strictly subcubic graphs having a
   vertex of degree at most two (`H1`) and 3-regular cubic multigraphs (`H2`).
-/

namespace OMA.R_opg_star_chromatic_index_of_cubic_graphs_R2

open OMA.S_opg_star_chromatic_index_of_cubic_graphs

/-- Subcubic loopless multigraphs with `7 ≤ m` edges and at least one vertex of degree ≤ 2. -/
def H1 : Prop :=
  ∀ (n m : ℕ) (G : Graph (Fin n) (Fin m)), 7 ≤ m → G.Loopless →
    (∀ v, (G.incidenceSet v).ncard ≤ 3) →
    (∃ v, (G.incidenceSet v).ncard ≤ 2) →
    ∃ col : G.edgeSet → Fin 6, IsStarEdgeColoring G col

/-- 3-regular cubic loopless multigraphs with `7 ≤ m` edges. -/
def H2 : Prop :=
  ∀ (n m : ℕ) (G : Graph (Fin n) (Fin m)), 7 ≤ m → G.Loopless →
    (∀ v, (G.incidenceSet v).ncard = 3) →
    ∃ col : G.edgeSet → Fin 6, IsStarEdgeColoring G col

lemma injective_isStarEdgeColoring {n m : ℕ} (G : Graph (Fin n) (Fin m))
    (col : G.edgeSet → Fin 6) (hinj : Function.Injective col) :
    IsStarEdgeColoring G col := by
  refine ⟨?_, ?_, ?_⟩
  · intro e f hef _
    exact fun h => hef (hinj h)
  · intro v e hv hlink
    have he_inj : Function.Injective e := by
      intro i j hij
      have hi := hlink i
      have hj := hlink j
      rw [hij] at hi
      have hpair := hi.eq_and_eq_or_eq_and_eq hj
      rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have := hv h1
        exact Fin.ext (by simpa using congrArg Fin.val this)
      · have h1' := hv h1
        have h2' := hv h2
        have hval1 := congrArg Fin.val h1'
        have hval2 := congrArg Fin.val h2'
        simp only [Fin.val_castSucc, Fin.val_succ] at hval1 hval2
        omega
    have hcomp : Function.Injective (col ∘ e) := hinj.comp he_inj
    have hcard : (Set.range (col ∘ e)).ncard = 4 := by
      rw [Set.ncard_range_of_injective hcomp]
      simp
    omega
  · intro v e hv hlink
    have he_inj : Function.Injective e := by
      intro i j hij
      have hi := hlink i
      have hj := hlink j
      rw [hij] at hi
      have hpair := hi.eq_and_eq_or_eq_and_eq hj
      rcases hpair with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact hv h1
      · have h1' := hv h1
        have h2' := hv h2
        have h2step : j + 1 + 1 = j := by rw [← h1', h2']
        fin_cases j <;> simp at h2step
    have hcomp : Function.Injective (col ∘ e) := hinj.comp he_inj
    have hcard : (Set.range (col ∘ e)).ncard = 4 := by
      rw [Set.ncard_range_of_injective hcomp]
      simp
    omega

theorem main : H1 → H2 → type_of% @OMA.S_opg_star_chromatic_index_of_cubic_graphs.main := by
  intro h1 h2 n m G hloop hdeg
  by_cases hm6 : m ≤ 6
  · refine ⟨fun e => Fin.castLE hm6 e.1, injective_isStarEdgeColoring G _ ?_⟩
    intro e f h
    exact Subtype.ext (Fin.ext (by simpa using congrArg Fin.val h))
  · have hm7 : 7 ≤ m := by omega
    by_cases hsub : ∃ v, (G.incidenceSet v).ncard ≤ 2
    · exact h1 n m G hm7 hloop hdeg hsub
    · refine h2 n m G hm7 hloop fun v => ?_
      have hle := hdeg v
      have hgt : ¬ (G.incidenceSet v).ncard ≤ 2 := fun h => hsub ⟨v, h⟩
      omega

end OMA.R_opg_star_chromatic_index_of_cubic_graphs_R2
