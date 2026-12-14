import OMAStatements.S_mo_439586

open OMA.S_mo_439586

theorem OMA.solution : type_of% @OMA.S_mo_439586.main := by
  classical
  intro G ι X _ _ _ chart N Ω hchart _ hΩ hN
  have hsub : ∀ v w, sector chart w ⊆ sector chart v ↔ ∀ i, v i ≤ w i := by
    intro v w
    constructor
    · intro h i
      by_contra hle
      have hi : w i < v i := lt_of_not_ge hle
      let x : ι → ℝ := Function.update (fun j => w j + 1) i (v i)
      have hx : ∀ j, w j < x j := by
        intro j
        by_cases hj : j = i
        · subst j
          simpa [x] using hi
        · simp [x, Function.update_of_ne hj]
      obtain ⟨y, hy, heq⟩ := h (show chart x ∈ sector chart w from ⟨x, hx, rfl⟩)
      have hyv : ∀ j, v j < y j := hy
      have hyi := hyv i
      rw [hchart heq] at hyi
      simpa [x] using hyi
    · intro h x hx
      obtain ⟨y, hy, rfl⟩ := hx
      have hyw : ∀ i, w i < y i := hy
      exact ⟨y, fun i => lt_of_le_of_lt (h i) (hyw i), rfl⟩
  have hdir : ∀ v (b : G), b ∈ directionFixers chart ↔
      ∃ w, sector chart w ⊆ sector chart v ∧ b ∈ fixer (sector chart w) := by
    intro v b
    change b ∈ (⋃ u, fixer (sector chart u)) ↔ _
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨u, hu⟩
      let w := fun i => max (v i) (u i)
      have hwu : sector chart w ⊆ sector chart u :=
        (hsub u w).2 fun i => le_max_right _ _
      exact ⟨w, (hsub v w).2 fun i => le_max_left _ _, fun x hx => hu x (hwu hx)⟩
    · rintro ⟨w, _, hw⟩
      exact ⟨w, hw⟩
  refine ⟨hsub, hdir, ?_⟩
  intro hprod C hC
  obtain ⟨⟨g, v⟩, rfl⟩ := hC
  obtain ⟨p, hp, n, hn, b, hb, hg⟩ := hprod g
  obtain ⟨w, hw, hfix⟩ := (hdir v b).1 hb
  refine ⟨translate p (Set.range chart), ⟨p, rfl⟩, ?_,
    translate g (sector chart w), ⟨(g, w), rfl⟩, ?_, ?_⟩
  · intro x hx
    exact ⟨x, hΩ hx, hp x hx⟩
  · rintro x ⟨y, hy, rfl⟩
    exact ⟨y, hw hy, rfl⟩
  · rintro x ⟨y, hy, rfl⟩
    have hyr : y ∈ Set.range chart := by
      obtain ⟨z, _, rfl⟩ := hy
      exact ⟨z, rfl⟩
    have hny : n • y ∈ Set.range chart := by
      rw [← hN n hn]
      exact ⟨y, hyr, rfl⟩
    refine ⟨n • y, hny, ?_⟩
    change p • (n • y) = g • y
    rw [hg, mul_smul, mul_smul, hfix y hy]
