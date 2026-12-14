import OMAStatements.S_mo_378452

open OMA.S_mo_378452

theorem num_succ' (Q : QModel) (n : ℕ) : num Q (n + 1) = Q.succ (num Q n) := rfl

theorem add_num (Q : QModel) (a b : ℕ) : Q.add (num Q a) (num Q b) = num Q (a + b) := by
  induction b with
  | zero => exact Q.az _
  | succ b ih =>
    rw [num_succ', Q.asu, ih]
    rfl

theorem mul_num (Q : QModel) (a b : ℕ) : Q.mul (num Q a) (num Q b) = num Q (a * b) := by
  induction b with
  | zero => exact Q.mz _
  | succ b ih =>
    rw [num_succ', Q.msu, ih, add_num]
    congr 1

theorem num_inj (Q : QModel) : ∀ a b : ℕ, num Q a = num Q b → a = b := by
  intro a
  induction a with
  | zero =>
    intro b h
    cases b with
    | zero => rfl
    | succ b => exact absurd h.symm (Q.nz _)
  | succ a ih =>
    intro b h
    cases b with
    | zero => exact absurd h (Q.nz _)
    | succ b => rw [ih b (Q.inj h)]

theorem add_std (Q : QModel) (n : ℕ) : ∀ x y : Q.M, Q.add x y = num Q n →
    ∃ a b : ℕ, x = num Q a ∧ y = num Q b ∧ a + b = n := by
  induction n with
  | zero =>
    intro x y h
    rcases Q.pred y with rfl | ⟨y', rfl⟩
    · rw [Q.az] at h
      exact ⟨0, 0, h, rfl, rfl⟩
    · rw [Q.asu] at h
      exact absurd h (Q.nz _)
  | succ m ih =>
    intro x y h
    rcases Q.pred y with rfl | ⟨y', rfl⟩
    · rw [Q.az] at h
      exact ⟨m + 1, 0, h, rfl, rfl⟩
    · rw [Q.asu, num_succ'] at h
      obtain ⟨a, b, hx, hy, hab⟩ := ih x y' (Q.inj h)
      exact ⟨a, b + 1, hx, by rw [hy]; rfl, by omega⟩

theorem mul_std (Q : QModel) (n : ℕ) (x : Q.M) (h : Q.mul x x = num Q n) :
    ∃ a : ℕ, x = num Q a := by
  rcases Q.pred x with rfl | ⟨x', rfl⟩
  · exact ⟨0, rfl⟩
  · rw [Q.msu] at h
    obtain ⟨_, b, _, hb, _⟩ := add_std Q n _ _ h
    exact ⟨b, hb⟩

theorem OMA.solution : type_of% @OMA.S_mo_378452.main := by
  intro Q n
  have part1 : ∀ x y, represents Q n x y →
      ∃ a b : ℕ, x = num Q a ∧ y = num Q b ∧ a ^ 2 + b ^ 2 = n := by
    intro x y h
    obtain ⟨u, v, hu, hv, huv⟩ := add_std Q n _ _ h
    obtain ⟨a, rfl⟩ := mul_std Q u x hu
    obtain ⟨b, rfl⟩ := mul_std Q v y hv
    refine ⟨a, b, rfl, rfl, ?_⟩
    rw [mul_num] at hu hv
    have h1 : a * a = u := num_inj Q _ _ hu
    have h2 : b * b = v := num_inj Q _ _ hv
    rw [← huv, ← h1, ← h2]
    ring
  refine ⟨part1, ?_⟩
  rw [← Nat.eq_sq_add_sq_iff]
  constructor
  · rintro ⟨x, y, h⟩
    obtain ⟨a, b, -, -, hab⟩ := part1 x y h
    exact ⟨a, b, hab.symm⟩
  · rintro ⟨a, b, hab⟩
    refine ⟨num Q a, num Q b, ?_⟩
    unfold represents
    rw [mul_num, mul_num, add_num, hab]
    congr 1
    ring
