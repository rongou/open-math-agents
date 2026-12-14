import OMAReductions.R_Erdos624_erdos_624_R1

/-! The singleton subsets supply every color at the threshold `n`. Then any
non-surjectivity witness at the least threshold contradicts its defining property. -/

open Filter Finset Erdos624

private theorem threshold_nonempty {n : ℕ} (hn : 0 < n) :
    {m : ℕ | ExistsEventuallySurjective n m}.Nonempty := by
  classical
  let f (A : Finset (Fin n)) : Fin n :=
    if h : A.Nonempty then A.min' h else ⟨0, hn⟩
  refine ⟨n, f, fun Y hY => ?_⟩
  rw [eq_univ_of_card Y (by simpa using le_antisymm (by simpa using card_le_univ Y) hY)]
  ext x
  exact ⟨fun _ => mem_univ x, fun _ =>
    mem_image.mpr ⟨{x}, mem_powerset.mpr (subset_univ _), by simp [f]⟩⟩

theorem OMA.solution : OMA.R_Erdos624_erdos_624_R1.H1 := by
  intro h
  rw [tendsto_atTop_atTop]
  intro B
  obtain ⟨k, hk⟩ := exists_nat_ge B
  obtain ⟨N, hN⟩ := h k
  refine ⟨max N 1, fun n hn => hk.trans ?_⟩
  have hn₁ : 0 < n := (le_max_right N 1).trans hn
  have hm : ExistsEventuallySurjective n (H n) := by
    simpa [H, hn₁] using Nat.sInf_mem (threshold_nonempty hn₁)
  obtain ⟨f, hf⟩ := hm
  have hpow : n * 2 ^ k ≤ 2 ^ H n := by
    by_contra! hlt
    obtain ⟨Y, hY, x, hx⟩ := hN n ((le_max_left N 1).trans hn) (H n) hlt f
    have hmem : x ∈ Y.powerset.image f := by rw [hf Y hY]; exact mem_univ x
    obtain ⟨A, hA, hAx⟩ := mem_image.mp hmem
    exact hx A (mem_powerset.mp hA) hAx
  have hp : (n : ℝ) * (2 : ℝ) ^ k ≤ 2 ^ H n := by exact_mod_cast hpow
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hp
  rw [Real.logb_mul (by positivity) (by positivity)] at hlog
  simp only [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2),
    mul_one] at hlog
  linarith
