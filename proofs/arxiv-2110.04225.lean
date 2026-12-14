import OMAStatements.S_arxiv_2110_04225

open OMA.S_arxiv_2110_04225

theorem OMA.solution : type_of% @OMA.S_arxiv_2110_04225.main := by
  intro r hr g hg a b c ha hb hc
  unfold IsColor at ha hb hc
  unfold Admissible ColorBounds
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    have hb2 : b % 2 = 0 := by omega
    have par : ∀ i, i ≤ g → c i % 2 = c 0 % 2 := by
      intro i
      induction i with
      | zero => intro _; rfl
      | succ n ih =>
        intro hn
        have e1 := h5 n (by omega)
        have e2 := ih (by omega)
        omega
    refine ⟨by omega, hb2, ?_, by omega, ?_, ?_⟩
    · have h0 : c 0 % 2 = 0 ∨ c 0 % 2 = 1 := by omega
      rcases h0 with h0 | h0
      · left
        intro i hi
        have := par i hi
        omega
      · right
        intro i hi
        have := par i hi
        omega
    · intro i hi
      have e5 := h5 i hi
      have e7 := h7 i hi
      by_cases hlt : i + 1 < g
      · have e6 := h6 (i + 1) hlt
        omega
      · have hig : i + 1 = g := by omega
        have e3 := h3
        rw [← hig] at e3
        omega
    · have e6 := h6 0 (by omega)
      omega
  · rintro ⟨ha2, hb2, hpar, hab, h5, h6⟩
    have hcb : ∀ i, i ≤ g → b ≤ 2 * c i ∧ 2 * c i ≤ 2 * (r - 2) - b := by
      intro i hi
      cases i with
      | zero => exact h6.1
      | succ n => exact (h5 n (by omega)).1
    have hp : ∀ i, i ≤ g → ∀ j, j ≤ g → (c i + c j) % 2 = 0 := by
      intro i hi j hj
      rcases hpar with hp | hp
      · have := hp i hi
        have := hp j hj
        omega
      · have := hp i hi
        have := hp j hj
        omega
    have cg := hcb g le_rfl
    have c0 := hcb 0 (by omega)
    have pg0 := hp g le_rfl 0 (by omega)
    have pgg := hp g le_rfl g le_rfl
    refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_⟩
    · intro i hi
      have e := h5 i hi
      have p := hp i (by omega) (i + 1) (by omega)
      omega
    · intro i hi
      have e := hcb i (by omega)
      have p := hp i (by omega) i (by omega)
      omega
    · intro i hi
      have e := h5 i hi
      have e1 := hcb i (by omega)
      have e2 := hcb (i + 1) (by omega)
      have p := hp i (by omega) (i + 1) (by omega)
      omega
