import OMAStatements.S_mo_280449

section

open Classical

private lemma exists_fundamental_seq (lam : Ordinal)
    (hcard : lam < (Cardinal.aleph 1).ord) (hlim : Order.IsSuccLimit lam) :
    ∃ g : ℕ → Ordinal, StrictMono g ∧ (∀ n, g n < lam) ∧ (∀ β < lam, ∃ n, β < g n) := by
  have hmk : Cardinal.mk (Set.Iio lam) ≤ Cardinal.aleph0 := by
    rw [Cardinal.mk_Iio_ordinal]
    have hlt : lam.card < Cardinal.aleph 1 := Cardinal.lt_ord.mp hcard
    rw [show (1 : Ordinal) = 0 + 1 from (zero_add 1).symm, ← Cardinal.succ_aleph,
      Cardinal.aleph_zero] at hlt
    have hle : lam.card ≤ Cardinal.aleph0 := Order.lt_succ_iff.mp hlt
    rwa [Cardinal.lift_le_aleph0]
  have hcnt : Countable (Set.Iio lam) := Cardinal.mk_le_aleph0_iff.mp hmk
  have hne : Nonempty (Set.Iio lam) := ⟨⟨0, hlim.bot_lt⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (Set.Iio lam)
  let g : ℕ → Ordinal := Nat.rec (e 0).1 (fun n gn => max (Order.succ gn) (e (n + 1)).1)
  have hg_lt : ∀ n, g n < lam := by
    intro n
    induction n with
    | zero => exact (e 0).2
    | succ n ih => exact max_lt (hlim.succ_lt ih) (e (n + 1)).2
  have hg_mono : StrictMono g := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    exact lt_of_lt_of_le (Order.lt_succ (g n)) (le_max_left _ _)
  have hg_cof : ∀ β < lam, ∃ n, β < g n := by
    intro β hβ
    obtain ⟨k, hk⟩ := he ⟨β, hβ⟩
    refine ⟨k + 1, lt_of_le_of_lt ?_ (hg_mono (Nat.lt_succ_self k))⟩
    cases k with
    | zero => exact le_of_eq (congrArg Subtype.val hk).symm
    | succ m =>
      have : (e (m + 1)).1 = β := congrArg Subtype.val hk
      rw [← this]
      exact le_max_right _ _
  exact ⟨g, hg_mono, hg_lt, hg_cof⟩

theorem OMA.solution : type_of% @OMA.S_mo_280449.main := by
  let s : Ordinal → ℕ → Ordinal := fun lam =>
    if h : lam < (Cardinal.aleph 1).ord ∧ Order.IsSuccLimit lam then
      Classical.choose (exists_fundamental_seq lam h.1 h.2)
    else fun _ => 0
  have hs_spec : ∀ lam, lam < (Cardinal.aleph 1).ord → Order.IsSuccLimit lam →
      StrictMono (s lam) ∧ (∀ n, s lam n < lam) ∧ (∀ β < lam, ∃ n, β < s lam n) := by
    intro lam h1 h2
    simp only [s, dif_pos (And.intro h1 h2)]
    exact Classical.choose_spec (exists_fundamental_seq lam h1 h2)
  let F : ∀ α : Ordinal, (∀ β < α, ℕ → ℕ) → ℕ → ℕ := fun α rec =>
    if h0 : α = 0 then fun n => n + 1
    else if hs : ∃ β, α = Order.succ β then
      have hlt : Classical.choose hs < α :=
        lt_of_lt_of_eq (Order.lt_succ (Classical.choose hs)) (Classical.choose_spec hs).symm
      fun n => (rec (Classical.choose hs) hlt)^[n] n
    else if hl : α < (Cardinal.aleph 1).ord ∧ Order.IsSuccLimit α then
      fun n => rec (s α n) ((hs_spec α hl.1 hl.2).2.1 n) n
    else fun _ => 0
  let f : Ordinal → ℕ → ℕ := WellFounded.fix (wellFounded_lt (α := Ordinal)) F
  refine ⟨s, f, hs_spec, ?_, ?_, ?_⟩
  · intro n
    change WellFounded.fix (wellFounded_lt (α := Ordinal)) F 0 n = n + 1
    rw [WellFounded.fix_eq]
    simp [F]
  · intro α _ n
    change WellFounded.fix (wellFounded_lt (α := Ordinal)) F (Order.succ α) n = (f α)^[n] n
    rw [WellFounded.fix_eq]
    have hne0 : Order.succ α ≠ 0 := by
      intro h
      exact (Order.lt_succ α).not_ge (h ▸ bot_le)
    have hex : ∃ β, Order.succ α = Order.succ β := ⟨α, rfl⟩
    simp only [F, dif_neg hne0, dif_pos hex]
    have hch : Classical.choose hex = α :=
      Order.succ_injective (Classical.choose_spec hex).symm
    change (f (Classical.choose hex))^[n] n = (f α)^[n] n
    rw [hch]
  · intro lam h1 h2 n
    change WellFounded.fix (wellFounded_lt (α := Ordinal)) F lam n = f (s lam n) n
    rw [WellFounded.fix_eq]
    have hne0 : lam ≠ 0 := h2.ne_bot
    have hns : ¬ ∃ β, lam = Order.succ β := by
      rintro ⟨β, rfl⟩
      exact Order.not_isSuccPrelimit_succ β h2.isSuccPrelimit
    simp only [F, dif_neg hne0, dif_neg hns, dif_pos (And.intro h1 h2)]
    rfl

end
