import OMAStatements.S_mo_287690

open OMA.S_mo_287690

namespace OMA.P_mo_287690

theorem local_runs {step : List (ℝ × ℝ) → (ℝ × ℝ) ⊕ ℝ} {g : ℝ → ℝ} {h : List (ℝ × ℝ)}
    {p : ℝ × ℝ} (hR : Returns step g h p) :
    ∃ M : ℝ, ∀ g' : ℝ → ℝ, (∀ y, y ≤ M → g' y = g y) → Returns step g' h p := by
  induction hR with
  | done hs => exact ⟨0, fun g' _ => Returns.done hs⟩
  | @query h p q hs _ ih =>
    obtain ⟨M, hM⟩ := ih
    refine ⟨max M q, fun g' hg' => ?_⟩
    have hq : g' q = g q := hg' q (le_max_right _ _)
    have hsub := hM g' (fun y hy => hg' y (le_trans hy (le_max_left _ _)))
    rw [← hq] at hsub
    exact Returns.query hs hsub

theorem runs_unique {step : List (ℝ × ℝ) → (ℝ × ℝ) ⊕ ℝ} {g : ℝ → ℝ} {h : List (ℝ × ℝ)}
    {p : ℝ × ℝ} (hR : Returns step g h p) :
    ∀ p', Returns step g h p' → p' = p := by
  induction hR with
  | done hs =>
    intro p' hR'
    cases hR' with
    | done hs' => rw [hs] at hs'; exact (Sum.inl.inj hs').symm
    | query hs' _ => rw [hs] at hs'; cases hs'
  | query hs _ ih =>
    intro p' hR'
    cases hR' with
    | done hs' => rw [hs] at hs'; cases hs'
    | query hs' hsub =>
      rw [hs] at hs'
      cases hs'
      exact ih p' hsub

end OMA.P_mo_287690

theorem OMA.solution : type_of% @OMA.S_mo_287690.main := by
  intro ε hε hex
  obtain ⟨step, hstep⟩ := hex
  obtain ⟨p, hR, -⟩ := hstep (fun _ => 0)
  obtain ⟨M, hM⟩ := OMA.P_mo_287690.local_runs hR
  set N : ℝ := max M (p.1 * (ε + 1) + p.2) with hN
  let g : ℝ → ℝ := fun y => if y ≤ N then 0 else y - N
  have hRg : Returns step g [] p := by
    apply hM g
    intro y hy
    have : y ≤ N := le_trans hy (le_max_left _ _)
    simp [g, this]
  obtain ⟨p', hR', hp'⟩ := hstep g
  have hpp : p' = p := OMA.P_mo_287690.runs_unique hRg p' hR'
  subst hpp
  have hEB : ErrorBound g 1 N 0 := by
    intro x hx
    have : ¬ (1 * x + N ≤ N) := by linarith
    simp only [g, if_neg this]
    norm_num
  have hbad := hp' 1 N 0 hEB (ε + 1) (by linarith)
  have hle : p'.1 * (ε + 1) + p'.2 ≤ N := le_max_right _ _
  simp only [g, if_pos hle] at hbad
  rw [abs_of_pos (by linarith)] at hbad
  linarith
