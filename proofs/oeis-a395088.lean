import OMAStatements.S_oeis_a395088
open OMA.S_oeis_a395088
namespace O

lemma e (u v : List Bool) : expand (u++v) = expand u ++ expand v := by
  simp [expand]

lemma g (t : ℕ) : ∃ c cs, stage (t+1) = stage t ++ c :: cs := by
  induction t with
  | zero => exact ⟨true, [true], rfl⟩
  | succ t ih =>
    obtain ⟨c, cs, h⟩ := ih
    change ∃ b bs, expand (stage (t+1)) = expand (stage t) ++ b :: bs
    rw [h, e]
    cases c <;> exact ⟨false, _, rfl⟩

lemma y {u : List Bool} (hu : LimitPrefix u) :
    ∃ b, LimitPrefix (u ++ [b]) := by
  obtain ⟨t, v, hv⟩ := hu
  obtain ⟨b, bs, hb⟩ := g t
  cases v with
  | nil =>
    simp at hv
    exact ⟨b, t+1, bs, by simp [hb, ← hv]⟩
  | cons c cs => exact ⟨c, t, cs, by simpa using hv⟩

lemma d (u : List Bool) :
    expand (expand u) ++ [false, true, true] = predicted u := by
  induction u with
  | nil => rfl
  | cons b bs ih =>
    rw [show b :: bs = [b] ++ bs from rfl, e]
    rw [e, List.append_assoc, ih]
    cases b <;> rfl

lemma p {u : List Bool} (hu : LimitPrefix u) :
    LimitPrefix (predicted u) := by
  obtain ⟨b, t, v, hv⟩ := y hu
  refine ⟨t+2, ?_⟩
  change predicted u <+: expand (expand (stage t))
  rw [← hv, e, e, e, e, ← d]
  cases b
  · exact ⟨[false, false] ++ expand (expand v), by simp [expand]⟩
  · exact ⟨expand (expand v), by simp [expand]⟩

theorem s :
    (∀ n : ℕ, ∃ u : List Bool, u.length = n ∧ LimitPrefix u) ∧
    (∀ u : List Bool, LimitPrefix u → LimitPrefix (predicted u)) := by
  refine ⟨?_, fun _ => p⟩
  intro n
  induction n with
  | zero => exact ⟨[], rfl, 0, [false], rfl⟩
  | succ n ih =>
    obtain ⟨u, hl, hu⟩ := ih
    obtain ⟨b, hb⟩ := y hu
    exact ⟨u++[b], by simp [hl], hb⟩

end O

theorem OMA.solution : type_of% @OMA.S_oeis_a395088.main :=
  O.s
