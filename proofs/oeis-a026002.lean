import OMAStatements.S_oeis_a026002

open OMA.S_oeis_a026002

private theorem b i : D i 0 = 1 ∧ D i 1 = 2 * i + 1 ∧ D i 2 = 2 * i * i + 2 * i + 1 := by
  induction i with
  | zero => simp [D]
  | succ i ih =>
    obtain ⟨e, f, g⟩ := ih
    simp [D, e, f, g]
    constructor <;> ring

private theorem c : ∀ i j, D i j = D j i
  | 0, j | j, 0 => by simp [D, (b j).1]
  | i + 1, j + 1 => by
    rw [D, D, c i (j + 1), c i j, c (i + 1) j]
    omega

private theorem d : ∀ i j, 2 * mm i j = D i (j + 2) + D (i + 2) j
  | i, 0 => by rw [mm, (b i).2.2, (b _).1]; ring
  | 0, j + 1 => by rw [mm, c 2, (b _).2.2, D]; ring
  | i + 1, j + 1 => by
    rw [mm, D.eq_3 i (j + 2), D.eq_3 (i + 2) j]
    linear_combination d (i + 1) j + d i j + d i (j + 1)

theorem OMA.solution : type_of% @OMA.S_oeis_a026002.main := by
  rintro (_ | k) i
  · omega
  have h := d k k
  rw [c (k + 2)] at h
  simpa [m, a] using (by omega : mm k k = D k (k + 2))

