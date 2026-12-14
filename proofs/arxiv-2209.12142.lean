import OMAStatements.S_arxiv_2209_12142

open OMA.S_arxiv_2209_12142

namespace OMA.P_arxiv_2209_12142

def zeroGame : Game 0 where
  graph := ⊥
  regulatorAdjacent := fun i => i.elim0
  input := fun _ => 0
  running := fun i => i.elim0
  terminal := fun i => i.elim0
  runningSymm := fun i => i.elim0
  terminalSymm := fun i => i.elim0
  horizon := 1
  horizonPos := by norm_num

lemma zeroGame_assumptionOne : zeroGame.assumptionOne := by
  refine ⟨fun i => i.elim0, ?_⟩
  intro initial u _
  refine ⟨fun _ i => i.elim0, fun t _ => Real.exp t * initial 0, ?_, ?_⟩
  · ext v
    have hv : v = 0 := Fin.eq_zero v
    subst hv
    simp
  · refine ⟨fun i => i.elim0, ?_, fun i => i.elim0⟩
    intro t ht v
    have hderiv : HasDerivWithinAt (fun s => Real.exp s * initial 0)
        (Real.exp t * initial 0) (Set.Icc 0 zeroGame.horizon) t := by
      simpa using ((Real.hasDerivAt_exp t).mul_const (initial 0)).hasDerivWithinAt
    simpa [zeroGame] using hderiv

lemma zeroGame_not_controllable : ¬ zeroGame.controllable := by
  intro hctrl
  obtain ⟨u, a, x, _, hx0, hx1, _, hdyn, _⟩ := hctrl (fun _ => 0) (fun _ => 1)
  have hf : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s => x s 0) (x t 0) (Set.Icc (0 : ℝ) 1) t := by
    intro t ht
    simpa [zeroGame] using hdyn t ht 0
  have hh : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s => Real.exp (-s) * x s 0) 0 (Set.Icc (0 : ℝ) 1) t := by
    intro t ht
    have hexp : HasDerivWithinAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t))
        (Set.Icc (0 : ℝ) 1) t := by
      have h1 : HasDerivAt (fun s : ℝ => -s) (-1) t := (hasDerivAt_id t).neg
      have h2 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
        (Real.hasDerivAt_exp (-t)).comp t h1
      simpa using h2.hasDerivWithinAt
    have hmul := hexp.mul (hf t ht)
    rwa [neg_mul, neg_add_cancel] at hmul
  have hcont : ContinuousOn (fun s => Real.exp (-s) * x s 0) (Set.Icc (0 : ℝ) 1) :=
    fun t ht => (hh t ht).continuousWithinAt
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun s => Real.exp (-s) * x s 0) 0 t := by
    intro t ht
    exact (hh t (Set.Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (fun s => Real.exp (-s) * x s 0)
    (fun _ => (0 : ℝ)) (by norm_num : (0 : ℝ) < 1) hcont hderiv
  have hx0' : x 0 0 = 0 := congrFun hx0 0
  have hx1' : x 1 0 = 1 := congrFun hx1 0
  simp [hx0', hx1'] at hc
  exact (Real.exp_pos (-1)).ne hc

lemma zeroGame_not_obstruction : ¬ zeroGame.obstruction := by
  rintro ⟨p, _, v, w, hne, _, _⟩
  exact hne (by rw [Fin.eq_zero v, Fin.eq_zero w])

end OMA.P_arxiv_2209_12142

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2209_12142.main) := by
  intro h
  exact OMA.P_arxiv_2209_12142.zeroGame_not_obstruction
    (h 0 OMA.P_arxiv_2209_12142.zeroGame
      OMA.P_arxiv_2209_12142.zeroGame_assumptionOne
      OMA.P_arxiv_2209_12142.zeroGame_not_controllable)
