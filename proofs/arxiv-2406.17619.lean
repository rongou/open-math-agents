import OMAStatements.S_arxiv_2406_17619
import Mathlib

open Set MeasureTheory ProbabilityTheory
open OMA.S_arxiv_2406_17619

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_17619.main := by
  intro Ω _ P _ T m hT hm ψ hψ1 hψ U hU hind hlaw
  have hfac : ∀ i, 1 ≤ i → i ≤ T → 0 ≤ 1 - ψ i ∧ 1 - ψ i ≤ 1 := by
    intro i hi hiT
    rcases eq_or_lt_of_le hi with h | h
    · subst h
      rw [hψ1]
      norm_num
    · have := hψ i h hiT
      constructor <;> linarith [this.1, this.2]
  have hnonneg : ∀ v, 0 ≤ tailMass ψ T v := by
    intro v
    unfold tailMass
    apply Finset.prod_nonneg
    intro i hi
    rw [Finset.mem_Ioc] at hi
    exact (hfac i (by omega) hi.2).1
  have hpos : ∀ v, 1 ≤ v → 0 < tailMass ψ T v := by
    intro v hv
    unfold tailMass
    apply Finset.prod_pos
    intro i hi
    rw [Finset.mem_Ioc] at hi
    have := hψ i (by omega) hi.2
    linarith [this.2]
  have hstep : ∀ v, v < T → tailMass ψ T v = (1 - ψ (v+1)) * tailMass ψ T (v+1) := by
    intro v hv
    have h : Finset.Ioc v T = insert (v+1) (Finset.Ioc (v+1) T) := by
      ext x
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    unfold tailMass
    rw [h, Finset.prod_insert (by simp)]
  have hmono : Monotone (tailMass ψ T) := by
    apply monotone_nat_of_le_succ
    intro v
    by_cases hv : v < T
    · rw [hstep v hv]
      have h := hfac (v+1) (by omega) (by omega)
      exact mul_le_of_le_one_left (hnonneg _) h.2
    · have h1 : Finset.Ioc v T = ∅ := Finset.Ioc_eq_empty (by omega)
      have h2 : Finset.Ioc (v+1) T = ∅ := Finset.Ioc_eq_empty (by omega)
      unfold tailMass
      rw [h1, h2]
  have hpre : ∀ n, endpoint (tailMass ψ T) ⁻¹' {n+1}
      = Ico (tailMass ψ T n) (tailMass ψ T (n+1)) := by
    intro n
    classical
    ext x
    simp only [mem_preimage, mem_singleton_iff]
    unfold endpoint
    constructor
    · intro h
      split_ifs at h with hx
      have hn : Nat.find hx = n := by omega
      have := Nat.find_spec hx
      rw [hn] at this
      exact this
    · intro h
      have hx : ∃ i : ℕ, x ∈ Ico (tailMass ψ T i) (tailMass ψ T (i + 1)) := ⟨n, h⟩
      rw [dif_pos hx]
      have : Nat.find hx = n := by
        rw [Nat.find_eq_iff]
        refine ⟨h, ?_⟩
        intro i hi hmem
        have h1 : tailMass ψ T (i+1) ≤ tailMass ψ T n := hmono (by omega)
        have h2 := hmem.2
        have h3 := h.1
        linarith
      omega
  have hpre0 : endpoint (tailMass ψ T) ⁻¹' {0}
      = (⋃ i, Ico (tailMass ψ T i) (tailMass ψ T (i+1)))ᶜ := by
    classical
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_iUnion]
    unfold endpoint
    constructor
    · intro h hx
      rw [dif_pos hx] at h
      omega
    · intro h
      rw [dif_neg h]
  have hmeas : Measurable (endpoint (tailMass ψ T)) := by
    apply measurable_to_countable'
    intro n
    cases n with
    | zero =>
      rw [hpre0]
      exact (MeasurableSet.iUnion (fun i => measurableSet_Ico)).compl
    | succ n =>
      rw [hpre n]
      exact measurableSet_Ico
  refine ⟨?_, ?_⟩
  · exact hind.comp (fun _ => endpoint (tailMass ψ T)) (fun _ => hmeas)
  · intro e v hv hve
    have het := e.1.2
    obtain ⟨n, rfl⟩ : ∃ n, v = n + 1 := ⟨v - 1, by omega⟩
    rw [preimage_comp, hpre n, ← Measure.map_apply (hU e) measurableSet_Ico, hlaw e,
      cond_apply measurableSet_Ico]
    have hsub : Ico (tailMass ψ T n) (tailMass ψ T (n+1))
        ⊆ Ico 0 (tailMass ψ T (e.1.val - 1)) :=
      Ico_subset_Ico (hnonneg n) (hmono (by omega))
    rw [inter_eq_right.mpr hsub, Real.volume_Ico, Real.volume_Ico, sub_zero]
    have hdiff : tailMass ψ T (n+1) - tailMass ψ T n = ψ (n+1) * tailMass ψ T (n+1) := by
      rw [hstep n (by omega)]
      ring
    have hA : 0 < tailMass ψ T (e.1.val - 1) := hpos _ (by omega)
    rw [hdiff, ENNReal.ofReal_div_of_pos hA, ENNReal.div_eq_inv_mul]
