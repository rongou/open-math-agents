import OMAStatements.S_mo_140686
import Mathlib

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_140686.main := by
  intro Ω _ P _ n k X hX hInd c
  have hE : {ω | ∀ j, (Finset.univ.filter fun i => X i ω = j).card = c j} =
      ⋃ a ∈ Finset.univ.filter
        (fun a : Fin n → Fin k => ∀ j, (Finset.univ.filter fun i => a i = j).card = c j),
        {ω | ∀ i, X i ω = a i} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      exists_prop]
    constructor
    · intro h; exact ⟨fun i => X i ω, h, fun i => rfl⟩
    · rintro ⟨a, ha, hx⟩
      have : (fun i => X i ω) = a := funext hx
      intro j
      simpa [← this] using ha j
  rw [hE, measure_biUnion_finset]
  · refine Finset.sum_congr rfl fun a _ => ?_
    have h := hInd.measure_inter_preimage_eq_mul Finset.univ
      (sets := fun i => ({a i} : Set (Fin k))) (fun i _ => measurableSet_singleton _)
    rw [show {ω | ∀ i, X i ω = a i} = ⋂ i ∈ Finset.univ, X i ⁻¹' {a i} by ext; simp, h]
    rfl
  · intro a _ b _ hab
    simp only [Function.onFun]
    rw [Set.disjoint_left]
    intro ω ha hb
    apply hab
    funext i
    exact (ha i).symm.trans (hb i)
  · intro a _
    have : {ω | ∀ i, X i ω = a i} = ⋂ i, X i ⁻¹' {a i} := by ext; simp
    rw [this]
    exact MeasurableSet.iInter fun i => hX i (measurableSet_singleton _)

