import OMAStatements.S_arxiv_2610_28446
/- References:
Hao Yu, Geometric chains of orbifolds with corners and singular homology, Lemma 4.1.1, 2026, https://arxiv.org/abs/2610.28446
-/

open OMA.S_arxiv_2610_28446

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_28446.main := by
  classical
  intro ι r T invol fixed choice
  let R := orientationRelations r
  let gen (i : ι) := R.mkQ (Finsupp.single i 1)
  have rel (i : ι) : gen i + gen (r i) = 0 := by
    change R.mkQ _ + R.mkQ _ = 0
    rw [← map_add]
    apply (Submodule.Quotient.mk_eq_zero R).2
    exact Submodule.subset_span ⟨i, rfl⟩
  have vanishes (i : ι) (h : r i = i) : gen i = 0 := by
    have hz := rel i
    rw [h] at hz
    have hz' : (2 : ℚ) • gen i = 0 := by simpa [two_smul] using hz
    simpa [smul_smul] using congrArg (fun x => (2 : ℚ)⁻¹ • x) hz'
  let pos (i : ι) : T →₀ ℚ := if h : i ∈ T then Finsupp.single ⟨i,h⟩ 1 else 0
  let coord (i : ι) := pos i - pos (r i)
  let f := Finsupp.linearCombination ℚ coord
  have ker : R ≤ f.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change f (_ + _) = 0
    simp [f, Finsupp.linearCombination_single, coord, invol i]
  let F := R.liftQ f ker
  let G := Finsupp.linearCombination ℚ (fun t : T => gen t.val)
  have fg (i : ι) : F (gen i) = coord i := by
    change f (Finsupp.single i 1) = _
    simp [f, Finsupp.linearCombination_single]
  have representative (t : T) : coord t.val = Finsupp.single t 1 := by
    have ne : r t.val ≠ t.val := fun h => fixed _ h t.property
    have hr := (choice _ ne).mp t.property
    simp [coord, pos, t.property, hr]
  have back (t : T) : G (Finsupp.single t 1) = gen t.val := by
    simp [G, Finsupp.linearCombination_single]
  refine ⟨LinearEquiv.ofLinearMap F G ?_ ?_, ?_, vanishes⟩
  · apply Finsupp.basisSingleOne.ext
    intro t
    change F (G (Finsupp.single t 1)) = Finsupp.single t 1
    rw [back, fg, representative]
  · apply R.linearMap_qext
    apply Finsupp.basisSingleOne.ext
    intro i
    change G (F (gen i)) = gen i
    rw [fg]
    by_cases hi : i ∈ T
    · rw [representative ⟨i,hi⟩, back]
    · by_cases he : r i = i
      · simp [coord, he, vanishes i he]
      · have hr : r i ∈ T := by by_contra hn; exact hi ((choice i he).mpr hn)
        have hc : coord i = -Finsupp.single (⟨r i, hr⟩ : T) 1 := by
          simp [coord, pos, hi, hr]
        rw [hc, map_neg, back]
        exact (eq_neg_of_add_eq_zero_left (rel i)).symm
  · intro t
    exact (fg t.val).trans (representative t)
