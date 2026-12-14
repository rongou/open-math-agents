import OMAStatements.S_mo_307078
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

open OMA.S_mo_307078 Polynomial

private lemma exists_root_of_odd_nonneg {P : Polynomial ℝ} (hodd : Odd P.natDegree)
    (hlc : 0 ≤ P.leadingCoeff) : ∃ x : ℝ, P.eval x = 0 := by
  have hdeg_pos : 0 < P.natDegree := by
    rcases hodd with ⟨k, hk⟩; omega
  have hdeg : 0 < P.degree := by
    rw [Polynomial.degree_eq_natDegree (by intro h; simp [h] at hdeg_pos)]
    exact_mod_cast hdeg_pos
  have htop : Filter.Tendsto (fun x : ℝ => P.eval x) Filter.atTop Filter.atTop :=
    Polynomial.tendsto_atTop_of_leadingCoeff_nonneg P hdeg hlc
  obtain ⟨B, hB⟩ := (Filter.tendsto_atTop.mp htop 0).exists_forall_of_atTop
  let Q : Polynomial ℝ := P.comp (-X)
  have hQdeg_nat : Q.natDegree = P.natDegree := by
    simp [Q, Polynomial.natDegree_comp]
  have hQdeg : 0 < Q.degree := by
    rw [Polynomial.degree_eq_natDegree (by intro h; simp [h] at hQdeg_nat; omega)]
    rw [hQdeg_nat]
    exact_mod_cast hdeg_pos
  have hQlc : Q.leadingCoeff ≤ 0 := by
    have hlc_eq : Q.leadingCoeff = P.leadingCoeff * (-1 : ℝ) ^ P.natDegree := by
      simp [Q, Polynomial.leadingCoeff_comp]
    rw [hlc_eq, Odd.neg_one_pow hodd]
    linarith
  have hbot : Filter.Tendsto (fun x : ℝ => Q.eval x) Filter.atTop Filter.atBot :=
    Polynomial.tendsto_atBot_of_leadingCoeff_nonpos Q hQdeg hQlc
  obtain ⟨A, hA⟩ := (Filter.tendsto_atBot.mp hbot 0).exists_forall_of_atTop
  let b : ℝ := max B 0
  let a : ℝ := max A 0
  have hb_eval : 0 ≤ P.eval b := hB b (le_max_left B 0)
  have ha_eval : P.eval (-a) ≤ 0 := by
    have := hA a (le_max_left A 0)
    simpa [Q, Polynomial.eval_comp] using this
  have hab : -a ≤ b := by
    have : 0 ≤ a := le_max_right A 0
    have : 0 ≤ b := le_max_right B 0
    linarith
  have hmem : (0 : ℝ) ∈ Set.Icc (P.eval (-a)) (P.eval b) := ⟨ha_eval, hb_eval⟩
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc hab P.continuous.continuousOn hmem
  exact ⟨x, hx⟩

theorem OMA.solution : type_of% @OMA.S_mo_307078.main := by
  refine ⟨?_, ?_⟩
  · intro P hodd
    rcases le_total 0 P.leadingCoeff with hlc | hlc
    · exact exists_root_of_odd_nonneg hodd hlc
    · have hodd' : Odd (-P).natDegree := by simpa [Polynomial.natDegree_neg] using hodd
      have hlc' : 0 ≤ (-P).leadingCoeff := by
        rw [Polynomial.leadingCoeff_neg]; linarith
      obtain ⟨x, hx⟩ := exists_root_of_odd_nonneg hodd' hlc'
      exact ⟨x, by simpa using hx⟩
  · intro R _ _ _ P hP ⟨x₀, hx₀⟩
    classical
    let S : Finset R := P.roots.toFinset
    have hne : S.Nonempty := by
      refine ⟨x₀, ?_⟩
      simp [S, Polynomial.mem_roots hP, hx₀]
    let r : R := S.min' hne
    have hr_mem : r ∈ S := Finset.min'_mem S hne
    have hr_root : P.eval r = 0 := by
      simpa [S, Polynomial.mem_roots hP] using hr_mem
    have hr_min : ∀ x : R, P.eval x = 0 → r ≤ x := by
      intro x hx
      apply Finset.min'_le
      simp [S, Polynomial.mem_roots hP, hx]
    refine ⟨r, ⟨hr_root, hr_min⟩, ?_⟩
    rintro r' ⟨hr'_root, hr'_min⟩
    exact le_antisymm (hr'_min r hr_root) (hr_min r' hr'_root)
