import OMAStatements.S_mo_115849

/-! The counterexample to https://mathoverflow.net/questions/115849
uses the four indicators in the earlier formal disproof by @MMexicann. -/

open OMA.S_mo_115849

namespace OMA.Levinson

private theorem vectorFourThree {α : Type*} (a b c d : α) :
    (![a, b, c, d] : Fin 4 → α) 3 = d := rfl

private theorem vectorFiveTwo {α : Type*} (a b c d e : α) :
    (![a, b, c, d, e] : Fin 5 → α) 2 = c := rfl

private theorem vectorFiveThree {α : Type*} (a b c d e : α) :
    (![a, b, c, d, e] : Fin 5 → α) 3 = d := rfl

def A : Finset (Fin 5) := {0, 1}
def B : Finset (Fin 5) := {2, 3}
def C : Finset (Fin 5) := {0, 2}
def D : Finset (Fin 5) := {1, 3}

def S : Finset (Finset (Fin 5)) := {A, B}
def SC : Finset (Finset (Fin 5)) := insert C S
def SD : Finset (Finset (Fin 5)) := insert D S
def SCD : Finset (Finset (Fin 5)) := insert C SD

noncomputable def probe (k : Fin 3) : levinsonSimplex 5 :=
  ⟨![![1 / 100, 1 / 100, 1 / 100, 1 / 100, 71 / 100],
      ![1 / 10, 1 / 100, 1 / 10, 1 / 100, 53 / 100],
      ![1 / 100, 1 / 10, 1 / 100, 1 / 10, 53 / 100]] k,
    by
      constructor
      · intro i
        fin_cases k <;> fin_cases i <;> norm_num [Fin.ext_iff]
      · fin_cases k <;> norm_num [Fin.sum_univ_succ]⟩

noncomputable abbrev small := probe 0
noncomputable abbrev probeC := probe 1
noncomputable abbrev probeD := probe 2

theorem feasible {T : Finset (Finset (Fin 5))} (hT : T ⊆ SCD) :
    levinsonIndicator T ∈ levinsonFeasible 5 := by
  refine ⟨T, ?_, ⟨small, ?_⟩, rfl⟩
  · have hcard : ∀ E ∈ SCD, E.card = 2 := by decide +kernel
    intro E hE F hF hsub
    exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard E (hT hE), hcard F (hT hF)])
  · have hall : ∀ E ∈ SCD, levinsonFacet E small := by
      norm_num [SCD, SD, S, A, B, C, D, levinsonFacet, small, probe, Fin.sum_univ_succ,
        Finset.forall_mem_insert, Finset.sum_insert, Fin.ext_iff, vectorFiveTwo, vectorFiveThree]
    classical
    have h : ∀ E ∈ T, levinsonFacet E small := fun E hE => hall E (hT hE)
    unfold levinsonIndicator
    rw [if_pos h]

theorem balance_facets {x : levinsonSimplex 5} (hA : levinsonFacet A x)
    (hB : levinsonFacet B x) : levinsonFacet C x ∨ levinsonFacet D x := by
  by_contra! hn
  simp [levinsonFacet, A, B, C, D, Finset.sum_insert, Fin.ext_iff] at hA hB hn
  linarith [hn.1, hn.2]

open Classical in
theorem indicator_insert (E : Finset (Fin 5)) (T : Finset (Finset (Fin 5)))
    (x : levinsonSimplex 5) :
    levinsonIndicator (insert E T) x =
      if levinsonFacet E x then levinsonIndicator T x else 0 := by
  by_cases hE : levinsonFacet E x <;> simp [levinsonIndicator, hE]

/-- Inclusion-exclusion gives a relation because C or D holds wherever S holds. -/
theorem relation (x : levinsonSimplex 5) :
    levinsonIndicator S x - levinsonIndicator SC x - levinsonIndicator SD x +
      levinsonIndicator SCD x = 0 := by
  simp only [SC, SD, SCD, indicator_insert]
  by_cases hC : levinsonFacet C x <;> by_cases hD : levinsonFacet D x <;> simp [hC, hD]
  have hS : ¬ ∀ E ∈ S, levinsonFacet E x := by
    intro hs
    exact (balance_facets (hs A (by simp [S])) (hs B (by simp [S]))).elim hC hD
  simp [levinsonIndicator, hS]

noncomputable def family : Fin 4 → levinsonFeasible 5 :=
  ![⟨levinsonIndicator S, feasible (by decide +kernel)⟩,
    ⟨levinsonIndicator SC, feasible (by decide +kernel)⟩,
    ⟨levinsonIndicator SD, feasible (by decide +kernel)⟩,
    ⟨levinsonIndicator SCD, feasible (by decide +kernel)⟩]

theorem probe_values (i : Fin 4) :
    (family i).val probeC = (![1, 0, 1, 0] : Fin 4 → ℂ) i ∧
    (family i).val probeD = (![1, 1, 0, 0] : Fin 4 → ℂ) i := by
  fin_cases i <;>
    norm_num [family, levinsonIndicator, levinsonFacet, SCD, SC, SD, S, A, B, C, D,
      probeC, probeD, probe, -Matrix.cons_val', Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, vectorFourThree, Fin.sum_univ_succ,
      Finset.forall_mem_insert,
      Finset.sum_insert, Fin.ext_iff, vectorFiveTwo, vectorFiveThree]

theorem family_injective : Function.Injective family := by
  intro i j he
  have hC := congrArg (fun f : levinsonFeasible 5 => f.val probeC) he
  have hD := congrArg (fun f : levinsonFeasible 5 => f.val probeD) he
  rw [(probe_values i).1, (probe_values j).1] at hC
  rw [(probe_values i).2, (probe_values j).2] at hD
  fin_cases i <;> fin_cases j <;> norm_num [Fin.ext_iff] at hC <;>
    norm_num [Fin.ext_iff] at hD <;> norm_num [Fin.ext_iff]

end OMA.Levinson

open OMA.Levinson

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_115849.main) := by
  intro h
  have hi : LinearIndependent ℂ (fun i => (family i).val) := (h 5).comp family family_injective
  let c : Fin 4 → ℂ := ![1, -1, -1, 1]
  have hsum : ∑ i, c i • (family i).val = 0 := by
    funext x
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Pi.add_apply, Pi.smul_apply,
      Pi.zero_apply, smul_eq_mul]
    change 1 * levinsonIndicator S x +
      ((-1) * levinsonIndicator SC x +
        ((-1) * levinsonIndicator SD x + 1 * levinsonIndicator SCD x)) = 0
    linear_combination relation x
  have hc := (linearIndependent_iff'.1 hi) Finset.univ c hsum 0 (Finset.mem_univ 0)
  norm_num [c] at hc
