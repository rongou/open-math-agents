import OMAStatements.S_mo_487180

/-! The four-function counterexample is due to @Solfanbtc, PR #16447.
The carries in x+x and x+2x take values in {0,1}. After subtracting the common
term 4⌊x⌋+2⌊2x⌋, the four values are the two carries and their doubles. -/
open OMA.S_mo_487180

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_487180.main) := by
  classical
  intro h
  let a := floorSum [1, 1, 1, 2, 3]
  let b := floorSum [1, 1, 2, 2, 2]
  let c := floorSum [1, 1, 3, 3]
  let d := floorSum [2, 2, 2, 2]
  let S : Finset (ℝ → ℤ) := {a, b, c, d}
  obtain ⟨x, _, f, w, u⟩ := h S (by simp [S]) (by
    intro g y
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at y
    rcases y with rfl | rfl | rfl | rfl <;> refine ⟨_, ?_, rfl⟩ <;> decide)
  have k (p q : ℝ) := And.intro (Int.le_floor_add p q) (Int.le_floor_add_floor p q)
  have m := k x x
  have n := k x (2 * x)
  rw [← two_mul x] at m
  rw [show x + 2 * x = 3 * x by ring] at n
  have g (g : ℝ → ℤ) (z : g ∈ S) :
      f x < g x ∨ (f (1/3) = g (1/3) ∧ f (1/2) = g (1/2)) := by
    by_cases i : g = f
    · simp [i]
    · exact Or.inl (u g z i)
  have p := g a (by simp [S])
  have q := g b (by simp [S])
  have r := g c (by simp [S])
  have t := g d (by simp [S])
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at w
  rcases w with rfl | rfl | rfl | rfl <;>
    norm_num [a, b, c, d, floorSum] at p q r t <;> omega
