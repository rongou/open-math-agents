import OMAStatements.S_arxiv_2002_03615
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2002_03615.main := by
  intro X _ _ f ⟨b, hb0, hb1, hcov⟩ ε hε
  obtain ⟨C, hC, hS⟩ := hcov (ε/2) (by positivity)
  have hex : ∃ n : ℕ, 0 < n ∧ C * (n:ℝ)^b < n := by
    have h := tendsto_rpow_atTop (show 0 < 1 - b by linarith)
    have h2 := h.comp tendsto_natCast_atTop_atTop
    obtain ⟨n, hn1, hn2⟩ :=
      ((h2.eventually_gt_atTop C).and (Filter.eventually_gt_atTop 0)).exists
    refine ⟨n, hn2, ?_⟩
    have hnpos : (0:ℝ) < n := by exact_mod_cast hn2
    have e : (n:ℝ) = (n:ℝ)^(1-b) * (n:ℝ)^b := by
      rw [← Real.rpow_add hnpos]; simp
    calc C * (n:ℝ)^b < (n:ℝ)^(1-b) * (n:ℝ)^b :=
          mul_lt_mul_of_pos_right hn1 (Real.rpow_pos_of_pos hnpos b)
      _ = n := e.symm
  obtain ⟨n, hn, hCn⟩ := hex
  obtain ⟨S, hScov, hScard⟩ := hS n hn
  refine ⟨n, hn, fun x => ?_⟩
  have hc : ∀ i : Fin n, ∃ s ∈ S, ∀ k < n,
      dist (f^[k] (f^[i] (f.symm^[n-1] x))) (f^[k] s) < ε/2 := by
    intro i
    obtain ⟨s, hs, hrel⟩ := hScov (Set.mem_univ (f^[i] (f.symm^[n-1] x)))
    exact ⟨s, hs, fun k hk => Dynamics.mem_dynEntourage.1 hrel k hk⟩
  choose c hcS hcd using hc
  have hx : f^[n-1] (f.symm^[n-1] x) = x :=
    (Function.RightInverse.iterate f.right_inv (n-1)) x
  have key : ∀ i i' : Fin n, i < i' → c i = c i' →
      ∃ j : ℕ, 0 < j ∧ j ≤ n ∧ dist x (f^[j] x) ≤ ε := by
    intro i i' hlt heq
    have hi : (i:ℕ) < i' := hlt
    have hi' : (i':ℕ) < n := i'.2
    refine ⟨i' - i, by omega, by omega, ?_⟩
    have d1 := hcd i (n-1-i) (by omega)
    have d2 := hcd i' (n-1-i) (by omega)
    rw [← Function.iterate_add_apply] at d1 d2
    have e1 : n - 1 - (i:ℕ) + i = n - 1 := by omega
    have e2 : n - 1 - (i:ℕ) + i' = (i' - i) + (n - 1) := by omega
    rw [e1, hx] at d1
    rw [e2, Function.iterate_add_apply, hx, ← heq] at d2
    have := dist_triangle_right x (f^[i' - i] x) (f^[n-1-i] (c i))
    linarith
  have hlt : S.card < Fintype.card (Fin n) := by
    rw [Fintype.card_fin]; exact_mod_cast lt_of_le_of_lt hScard hCn
  obtain ⟨i, i', hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin n => (⟨c i, hcS i⟩ : S)) (by simpa using hlt)
  have heq' : c i = c i' := congrArg Subtype.val heq
  rcases lt_or_gt_of_ne hne with h | h
  · exact key i i' h heq'
  · exact key i' i h heq'.symm
