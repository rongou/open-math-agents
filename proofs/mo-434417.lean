import OMAStatements.S_mo_434417

open OMA.S_mo_434417

namespace OMA.P_mo_434417

theorem fwd {n : ℕ} (G : SimpleGraph (Fin n)) (h : HasIntervals G) : HasRowCutoffs G := by
  classical
  obtain ⟨l, R, hlR, hadj⟩ := h
  have hmono : Monotone (l ∘ Tuple.sort l) := Tuple.monotone_sort l
  let e := Tuple.sort l
  let S : Fin n → Finset (Fin n) := fun i => Finset.univ.filter (fun j => l (e j) ≤ R (e i))
  have hS : ∀ i, (S i).Nonempty := fun i => ⟨i, by simp [S, hlR]⟩
  refine ⟨e, fun i => (S i).max' (hS i), ?_, ?_⟩
  · intro i
    exact Finset.le_max' _ _ (by simp [S, hlR])
  · intro i j hij
    rw [hadj (e i) (e j) (fun h => (ne_of_lt hij) (e.injective h))]
    constructor
    · rintro ⟨_, h2⟩
      exact Finset.le_max' _ _ (by simp [S, h2])
    · intro hj
      have hm := Finset.max'_mem (S i) (hS i)
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      have h1 : l (e i) ≤ l (e j) := hmono hij.le
      have h2 : l (e j) ≤ l (e ((S i).max' (hS i))) := hmono hj
      exact ⟨le_trans h1 (hlR _), le_trans h2 hm⟩

theorem bwd {n : ℕ} (G : SimpleGraph (Fin n)) (h : HasRowCutoffs G) : HasIntervals G := by
  obtain ⟨e, r, hr, hadj⟩ := h
  refine ⟨fun v => (((e.symm v : Fin n) : ℕ) : ℝ), fun v => (((r (e.symm v) : Fin n) : ℕ) : ℝ), ?_, ?_⟩
  · intro v
    have := hr (e.symm v)
    rw [Fin.le_def] at this
    show (((e.symm v : Fin n) : ℕ) : ℝ) ≤ (((r (e.symm v) : Fin n) : ℕ) : ℝ)
    exact Nat.cast_le.mpr this
  · intro u v huv
    obtain ⟨i, rfl⟩ := e.surjective u
    obtain ⟨j, rfl⟩ := e.surjective v
    simp only [Equiv.symm_apply_apply, Nat.cast_le]
    have hri := hr i
    have hrj := hr j
    rw [Fin.le_def] at hri hrj
    have hij : i ≠ j := fun h => huv (by rw [h])
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · rw [hadj i j hlt, Fin.le_def]
      rw [Fin.lt_def] at hlt
      constructor
      · intro h; exact ⟨by omega, h⟩
      · intro h; exact h.2
    · rw [G.adj_comm, hadj j i hlt, Fin.le_def]
      rw [Fin.lt_def] at hlt
      constructor
      · intro h; exact ⟨h, by omega⟩
      · intro h; exact h.1

end OMA.P_mo_434417

theorem OMA.solution : type_of% @OMA.S_mo_434417.main := by
  intro n G
  exact ⟨OMA.P_mo_434417.fwd G, OMA.P_mo_434417.bwd G⟩
