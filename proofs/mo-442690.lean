import OMAStatements.S_mo_442690

open OMA.S_mo_442690 Finset

theorem c : ∀ i S, Reach i S → S.card ≤ 2 ^ i := by
  intro i S h
  induction h with
  | zero => simp
  | step f _ _ ih =>
    calc _ ≤ _ + _ := card_union_le _ _
      _ ≤ _ + _ := Nat.add_le_add_left card_image_le _
      _ ≤ 2 ^ _ + 2 ^ _ := Nat.add_le_add ih ih
      _ = _ := by ring

theorem s {i : ℕ} {S T : Finset (ℤ × ℤ)} (f : ℤ × ℤ → ℤ × ℤ) (h : Reach i S)
    (ha : ∀ p ∈ S, |(f p).1 - p.1| + |(f p).2 - p.2| = 1) (hT : S ∪ S.image f = T) :
    Reach (i + 1) T := by
  subst hT
  exact Reach.step f h ha

def a (p : ℤ × ℤ) : ℤ × ℤ := (p.1 + 1, p.2)
def b (p : ℤ × ℤ) : ℤ × ℤ := (p.1, p.2 + 1)
def d (p : ℤ × ℤ) : ℤ × ℤ := if p.2 = 0 then (p.1, p.2 - 1) else (p.1, p.2 + 1)
def e (p : ℤ × ℤ) : ℤ × ℤ := if p.1 = 0 then (p.1 - 1, p.2) else (p.1 + 1, p.2)

theorem o : Reach 1 {(0, 0), (1, 0)} :=
  s a Reach.zero (by decide) (by decide)

theorem p : Reach 2 {(0, 0), (1, 0), (0, 1), (1, 1)} :=
  s b o (by decide) (by decide)

theorem q : Reach 3 {(0, -1), (1, -1), (0, 0), (1, 0), (0, 1), (1, 1), (0, 2), (1, 2)} :=
  s d p (by decide) (by decide)

theorem t : Reach 4 {(-1, -1), (0, -1), (1, -1), (2, -1), (-1, 0), (0, 0), (1, 0), (2, 0),
    (-1, 1), (0, 1), (1, 1), (2, 1), (-1, 2), (0, 2), (1, 2), (2, 2)} :=
  s e q (by decide) (by decide)

theorem OMA.solution : type_of% @OMA.S_mo_442690.main := by
  intro i hi
  simp only [mem_insert, mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl
  · exact ⟨⟨_, o, by decide⟩, c 1⟩
  · exact ⟨⟨_, p, by decide⟩, c 2⟩
  · exact ⟨⟨_, q, by decide⟩, c 3⟩
  · exact ⟨⟨_, t, by decide⟩, c 4⟩

