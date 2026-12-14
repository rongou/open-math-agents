import OMAStatements.S_mo_487393
import Mathlib.SetTheory.Ordinal.Rank
import Mathlib.Order.WellFounded

open OMA.S_mo_487393

private lemma prefix_trans_chain {α : Type} {T : Set (List α)} {g : ℕ → T}
    (hg : ∀ n, StrictExt T (g (n + 1)) (g n)) :
    ∀ m n, m ≤ n → (g m).1 <+: (g n).1 := by
  intro m n hmn
  induction hmn with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (hg _).1

private lemma length_ge_of_chain {α : Type} {T : Set (List α)} {g : ℕ → T}
    (hg : ∀ n, StrictExt T (g (n + 1)) (g n)) :
    ∀ n, n ≤ (g n).1.length := by
  intro n
  induction n with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hpref := (hg k).1
    have hne := (hg k).2
    have hle : (g k).1.length ≤ (g (k + 1)).1.length := hpref.length_le
    have hlt : (g k).1.length < (g (k + 1)).1.length := by
      refine lt_of_le_of_ne hle fun heq => hne ?_
      obtain ⟨l, hl⟩ := hpref
      have hl0 : l = [] := by
        have hlen := congrArg List.length hl
        rw [List.length_append, heq] at hlen
        exact List.eq_nil_of_length_eq_zero (by omega)
      rw [hl0, List.append_nil] at hl
      exact hl
    omega

private lemma prefix_getElem {α : Type} {s t : List α} (h : s <+: t) {i : ℕ}
    (hi : i < s.length) :
    t[i]'(lt_of_lt_of_le hi h.length_le) = s[i] := by
  obtain ⟨l, rfl⟩ := h
  exact List.getElem_append_left hi

private lemma map_range_prefix_of_getElem {α : Type} (f : ℕ → α) (l : List α)
    (n : ℕ) (hn : n ≤ l.length)
    (heq : ∀ (k : ℕ) (hk : k < n), l[k]'(lt_of_lt_of_le hk hn) = f k) :
    (List.range n).map f <+: l := by
  refine ⟨l.drop n, ?_⟩
  apply List.ext_getElem
  · simp [hn]
  · intro i h1 h2
    by_cases hi : i < n
    · rw [List.getElem_append_left (by simp [hi])]
      simp only [List.getElem_map, List.getElem_range]
      exact (heq i hi).symm
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_map, List.length_range, List.getElem_drop]
      congr 1
      omega

theorem OMA.solution : type_of% @OMA.S_mo_487393.main := by
  intro α T hT
  constructor
  · constructor
    · intro hno
      rw [wellFounded_iff_isEmpty_descending_chain]
      constructor
      intro ⟨g, hg⟩
      have hlen := length_ge_of_chain hg
      let f : ℕ → α := fun k => (g (k + 1)).1[k]'(by have := hlen (k + 1); omega)
      apply hno
      refine ⟨f, fun n => ?_⟩
      have hpref : (List.range n).map f <+: (g n).1 := by
        refine map_range_prefix_of_getElem f (g n).1 n (hlen n) fun k hk => ?_
        have hkn : k + 1 ≤ n := hk
        have hsub : (g (k + 1)).1 <+: (g n).1 := prefix_trans_chain hg (k + 1) n hkn
        exact prefix_getElem hsub (by have := hlen (k + 1); omega)
      exact hT _ _ hpref (g n).2
    · intro hwf ⟨f, hf⟩
      rw [wellFounded_iff_isEmpty_descending_chain] at hwf
      refine hwf.false ⟨fun n => ⟨(List.range n).map f, hf n⟩, fun n => ?_⟩
      constructor
      · refine ⟨[f n], ?_⟩
        simp [List.range_succ]
      · intro heq
        have hlen := congrArg List.length heq
        simp at hlen
  · constructor
    · intro hwf
      have : IsWellFounded T (StrictExt T) := ⟨hwf⟩
      exact ⟨IsWellFounded.rank (StrictExt T), fun _ _ h => IsWellFounded.rank_lt_of_rel h⟩
    · rintro ⟨r, hr⟩
      exact Subrelation.wf (r := InvImage (· < ·) r)
        (fun h => hr _ _ h) (InvImage.wf r Ordinal.lt_wf)
