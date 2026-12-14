import OMAStatements.S_mo_340082
import Mathlib

def OMA.rl340082S (n i : ℕ) : ℕ := if n % 2 = 1 ∨ 2 * i < n then i else i + 1

def OMA.rl340082G (n i j : ℕ) : ℕ :=
  if j + OMA.rl340082S n i < n then j + OMA.rl340082S n i else j + OMA.rl340082S n i - n

theorem OMA.rl340082_lt (a n i j : ℕ) (ha : a < n) (hi : i < a) (hj : j < n) :
    OMA.rl340082G n i j < n := by
  simp only [OMA.rl340082G, OMA.rl340082S]
  split_ifs <;> omega

theorem OMA.rl340082_row (a n i j j' : ℕ) (ha : a < n) (hi : i < a) (hj : j < n) (hj' : j' < n)
    (h : OMA.rl340082G n i j = OMA.rl340082G n i j') : j = j' := by
  simp only [OMA.rl340082G, OMA.rl340082S] at h
  split_ifs at h <;> omega

theorem OMA.rl340082_col (a n i i' j : ℕ) (ha : a < n) (hi : i < a) (hi' : i' < a) (hj : j < n)
    (h : OMA.rl340082G n i j = OMA.rl340082G n i' j) : i = i' := by
  simp only [OMA.rl340082G, OMA.rl340082S] at h
  split_ifs at h <;> omega

theorem OMA.rl340082_diag (a n k k' : ℕ) (ha : a < n) (hk : k < a) (hk' : k' < a)
    (h : OMA.rl340082G n k k = OMA.rl340082G n k' k') : k = k' := by
  simp only [OMA.rl340082G, OMA.rl340082S] at h
  split_ifs at h <;> omega

theorem OMA.solution : type_of% @OMA.S_mo_340082.main := by
  intro m n p hm hn hne hp
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · refine ⟨fun i j => ⟨OMA.rl340082G n i.val j.val, by
      have := OMA.rl340082_lt m n i.val j.val hlt i.isLt j.isLt
      have := le_max_right m n
      omega⟩, ?_, ?_, ?_⟩
    · intro i j j' h
      have h' := congrArg Fin.val h
      exact Fin.ext (OMA.rl340082_row m n i.val j.val j'.val hlt i.isLt j.isLt j'.isLt h')
    · intro j i i' h
      have h' := congrArg Fin.val h
      exact Fin.ext (OMA.rl340082_col m n i.val i'.val j.val hlt i.isLt i'.isLt j.isLt h')
    · intro k k' h
      have h' := congrArg Fin.val h
      simp only [Fin.val_castLE] at h'
      have hk := k.isLt
      have hk' := k'.isLt
      exact Fin.ext (OMA.rl340082_diag m n k.val k'.val hlt (by omega) (by omega) h')
  · refine ⟨fun i j => ⟨OMA.rl340082G m j.val i.val, by
      have := OMA.rl340082_lt n m j.val i.val hlt j.isLt i.isLt
      have := le_max_left m n
      omega⟩, ?_, ?_, ?_⟩
    · intro i j j' h
      have h' := congrArg Fin.val h
      exact Fin.ext (OMA.rl340082_col n m j.val j'.val i.val hlt j.isLt j'.isLt i.isLt h')
    · intro j i i' h
      have h' := congrArg Fin.val h
      exact Fin.ext (OMA.rl340082_row n m j.val i.val i'.val hlt j.isLt i.isLt i'.isLt h')
    · intro k k' h
      have h' := congrArg Fin.val h
      simp only [Fin.val_castLE] at h'
      have hk := k.isLt
      have hk' := k'.isLt
      exact Fin.ext (OMA.rl340082_diag n m k.val k'.val hlt (by omega) (by omega) h')
