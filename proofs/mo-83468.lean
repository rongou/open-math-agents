import OMAStatements.S_mo_83468
import Mathlib

private lemma computable_mem_finset (s : Finset ℕ) :
    Computable (fun n : ℕ => decide (n ∈ s)) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using (Computable.const false : Computable (fun _ : ℕ => false))
  | insert a s _ ih =>
    have heq : (fun n : ℕ => decide (n ∈ insert a s)) =
        fun n => decide (n = a) || decide (n ∈ s) := by
      funext n
      simp
    rw [heq]
    have h1 : Computable (fun n : ℕ => decide (n = a)) :=
      (Primrec.eq.comp Primrec.id (Primrec.const a)).computablePred.decide
    exact Primrec.or.to_comp.comp h1 ih

private lemma rePred_finset (s : Finset ℕ) : REPred (fun n : ℕ => n ∈ s) :=
  (Computable.computablePred (computable_mem_finset s)).to_re

private lemma rePred_or {p q : ℕ → Prop} (hp : REPred p) (hq : REPred q) :
    REPred (fun n => p n ∨ q n) := by
  rcases Partrec.merge' hp hq with ⟨h, hpart, hdom⟩
  refine (Partrec.dom_re hpart).of_eq fun n => ?_
  simpa [Part.assert] using (hdom n).2

theorem OMA.solution : type_of% @OMA.S_mo_83468.main := by
  classical
  intro Provable Refutable Truth hP hR hPT hRT hnotComp hfin
  let s : Finset ℕ := hfin.toFinset
  let sT : Finset ℕ := s.filter (fun n => n ∈ Truth)
  let sF : Finset ℕ := s.filter (fun n => n ∉ Truth)
  have hT_re : REPred (fun n => n ∈ Truth) := by
    refine (rePred_or hP (rePred_finset sT)).of_eq fun n => ?_
    constructor
    · rintro (hn | hn)
      · exact hPT hn
      · exact (Finset.mem_filter.mp hn).2
    · intro hn
      by_cases hPR : n ∈ Provable ∪ Refutable
      · rcases hPR with hPn | hRn
        · exact Or.inl hPn
        · exact False.elim (hRT hRn hn)
      · refine Or.inr (Finset.mem_filter.mpr ⟨?_, hn⟩)
        exact hfin.mem_toFinset.mpr hPR
  have hF_re : REPred (fun n => n ∉ Truth) := by
    refine (rePred_or hR (rePred_finset sF)).of_eq fun n => ?_
    constructor
    · rintro (hn | hn)
      · exact hRT hn
      · exact (Finset.mem_filter.mp hn).2
    · intro hn
      by_cases hPR : n ∈ Provable ∪ Refutable
      · rcases hPR with hPn | hRn
        · exact False.elim (hn (hPT hPn))
        · exact Or.inl hRn
      · refine Or.inr (Finset.mem_filter.mpr ⟨?_, hn⟩)
        exact hfin.mem_toFinset.mpr hPR
  exact hnotComp (ComputablePred.computable_iff_re_compl_re'.mpr ⟨hT_re, hF_re⟩)
