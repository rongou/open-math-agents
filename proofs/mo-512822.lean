import OMAStatements.S_mo_512822
import Mathlib.Data.Finset.Lattice.Fold

open OMA.S_mo_512822

private lemma initSeg_total {x y : Finset ℕ} {X : ℕ → Bool}
    (hx : IsInitSegOf x X) (hy : IsInitSegOf y X) :
    IsInitSeg x y ∨ IsInitSeg y x := by
  by_cases hsub : x ⊆ y
  · left
    exact ⟨hsub, fun a ha b hb hba => hx.2 a ha b (hy.1 b hb) hba⟩
  · right
    rw [Finset.not_subset] at hsub
    obtain ⟨b₀, hb₀x, hb₀y⟩ := hsub
    refine ⟨?_, fun a ha b hb hba => hy.2 a ha b (hx.1 b hb) hba⟩
    intro a ha
    have hab₀ : a < b₀ := by
      by_contra hle
      have hba : b₀ ≤ a := Nat.le_of_not_lt hle
      rcases Nat.eq_or_lt_of_le hba with rfl | hlt
      · exact hb₀y ha
      · exact hb₀y (hy.2 a ha b₀ (hx.1 b₀ hb₀x) hlt)
    exact hx.2 b₀ hb₀x a (hy.1 a ha) hab₀

private lemma inducedIndicator_eq_iff {α : Finset ℕ → Finset ℕ}
    (hα : ∀ x y : Finset ℕ, IsInitSeg x y → IsInitSeg (α x) (α y))
    {Y : ℕ → Bool} {x₀ : Finset ℕ} {n m : ℕ}
    (hx₀ : IsInitSegOf x₀ Y) (hm : m ∈ α x₀) (hnm : n < m) :
    inducedIndicator α Y n = true ↔ n ∈ α x₀ := by
  classical
  simp only [inducedIndicator, decide_eq_true_eq]
  constructor
  · rintro ⟨x, hx, hnx⟩
    rcases initSeg_total hx hx₀ with h | h
    · exact (hα x x₀ h).1 hnx
    · exact (hα x₀ x h).2 m hm n hnx hnm
  · intro hn
    exact ⟨x₀, hx₀, hn⟩

theorem OMA.solution : type_of% @OMA.S_mo_512822.main := by
  intro α hα hinf
  refine Continuous.subtype_mk ?_ _
  rw [continuous_pi_iff]
  intro n
  rw [continuous_iff_continuousAt]
  intro X
  have hXinf : {m : ℕ | inducedIndicator α X.1 m = true}.Infinite := hinf X
  have hex_gt : ∃ m, inducedIndicator α X.1 m = true ∧ n < m := by
    by_contra h
    push Not at h
    exact hXinf (((Finset.range (n + 1)).finite_toSet).subset fun m hm =>
      Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le (h m hm))))
  obtain ⟨m, hm, hnm⟩ := hex_gt
  have hm' : ∃ x₀ : Finset ℕ, IsInitSegOf x₀ X.1 ∧ m ∈ α x₀ := by
    classical
    simpa [inducedIndicator] using hm
  obtain ⟨x₀, hx₀, hmx₀⟩ := hm'
  set M := x₀.sup id + 1
  have hU_open : IsOpen {Y : InfSub | ∀ k ∈ Finset.range M, Y.1 k = X.1 k} := by
    have heq : {Y : InfSub | ∀ k ∈ Finset.range M, Y.1 k = X.1 k} =
        ⋂ k ∈ Finset.range M, {Y : InfSub | Y.1 k = X.1 k} := by
      ext Y
      simp
    rw [heq]
    refine isOpen_biInter_finset fun k _ => ?_
    have hcont : Continuous (fun Y : InfSub => Y.1 k) :=
      (continuous_apply k).comp continuous_subtype_val
    exact isOpen_discrete {X.1 k} |>.preimage hcont
  have hXU : X ∈ {Y : InfSub | ∀ k ∈ Finset.range M, Y.1 k = X.1 k} := by
    intro k _
    rfl
  rw [ContinuousAt, nhds_discrete (α := Bool), Filter.tendsto_pure]
  refine Filter.mem_of_superset (hU_open.mem_nhds hXU) ?_
  intro Y hY
  have hx₀Y : IsInitSegOf x₀ Y.1 := by
    constructor
    · intro a ha
      have haM : a < M := Nat.lt_succ_of_le (Finset.le_sup (f := id) ha)
      rw [hY a (Finset.mem_range.mpr haM)]
      exact hx₀.1 a ha
    · intro a ha b hb hba
      have hbM : b < M := lt_trans hba (Nat.lt_succ_of_le (Finset.le_sup (f := id) ha))
      have hbX : X.1 b = true := by
        rw [← hY b (Finset.mem_range.mpr hbM)]
        exact hb
      exact hx₀.2 a ha b hbX hba
  have hiffX := inducedIndicator_eq_iff hα hx₀ hmx₀ hnm
  have hiffY := inducedIndicator_eq_iff hα hx₀Y hmx₀ hnm
  cases hYval : inducedIndicator α Y.1 n <;> cases hXval : inducedIndicator α X.1 n
  · exact hYval
  · exfalso
    have h1 : n ∈ α x₀ := hiffX.mp hXval
    have h2 : inducedIndicator α Y.1 n = true := hiffY.mpr h1
    rw [hYval] at h2
    exact Bool.false_ne_true h2
  · exfalso
    have h1 : n ∈ α x₀ := hiffY.mp hYval
    have h2 : inducedIndicator α X.1 n = true := hiffX.mpr h1
    rw [hXval] at h2
    exact Bool.false_ne_true h2
  · exact hYval
