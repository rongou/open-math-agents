import OMAStatements.S_mo_355222

namespace MO355222Proof

open Filter Topology OMA.S_mo_355222

lemma mono_tendsto (g : ℕ → ℝ) (A : Set ℕ) (hA : A.Infinite) (N : ℕ) (C : ℝ)
    (hC : ∀ n, |g n| ≤ C) (hm : MonotoneOn g (A ∩ Set.Ici N)) :
    ∃ l, Tendsto g (atTop ⊓ 𝓟 A) (𝓝 l) := by
  set S := A ∩ Set.Ici N
  have hSne : S.Nonempty := by
    obtain ⟨n, hn, hnN⟩ := hA.exists_gt N
    exact ⟨n, hn, le_of_lt hnN⟩
  have hbdd : BddAbove (g '' S) := ⟨C, by rintro _ ⟨n, _, rfl⟩; exact (abs_le.1 (hC n)).2⟩
  refine ⟨sSup (g '' S), tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩⟩
  · obtain ⟨_, ⟨s0, hs0, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup (hSne.image g) ha
    rw [eventually_inf_principal]
    filter_upwards [eventually_ge_atTop s0] with n hn hnA
    exact lt_of_lt_of_le hlt (hm hs0 ⟨hnA, le_trans hs0.2 hn⟩ hn)
  · rw [eventually_inf_principal]
    filter_upwards [eventually_ge_atTop N] with n hn hnA
    exact lt_of_le_of_lt (le_csSup hbdd ⟨n, ⟨hnA, hn⟩, rfl⟩) hb

lemma part1 (κ : Type) (hM : M κ) : BW κ := by
  intro f hf
  obtain ⟨A, hA, hmono⟩ := hM f
  refine ⟨A, hA, fun α => ?_⟩
  obtain ⟨C, hC⟩ := hf α
  obtain ⟨N, h | h⟩ := hmono α
  · exact mono_tendsto (fun n => f n α) A hA N C hC h
  · obtain ⟨l, hl⟩ := mono_tendsto (fun n => -f n α) A hA N C (fun n => by simpa using hC n)
      (fun a ha b hb hab => neg_le_neg (h ha hb hab))
    exact ⟨-l, by simpa using hl.neg⟩

lemma M_unit : M Unit := by
  intro f
  obtain ⟨g, hg⟩ := exists_increasing_or_nonincreasing_subseq (· ≤ ·) (fun n => f n ())
  refine ⟨Set.range g, Set.infinite_range_of_injective g.injective, fun α => ⟨0, ?_⟩⟩
  rcases hg with hg | hg
  · left
    rintro _ ⟨⟨i, rfl⟩, -⟩ _ ⟨⟨j, rfl⟩, -⟩ hij
    rcases lt_or_eq_of_le (g.le_iff_le.1 hij) with h | h
    · exact hg i j h
    · subst h; exact le_rfl
  · right
    rintro _ ⟨⟨i, rfl⟩, -⟩ _ ⟨⟨j, rfl⟩, -⟩ hij
    rcases lt_or_eq_of_le (g.le_iff_le.1 hij) with h | h
    · exact le_of_lt (not_le.1 (hg i j h))
    · subst h; exact le_rfl

lemma part2 : ¬ (∀ κ : Type, M κ → BWGloss κ) := by
  intro h
  obtain ⟨A, hA, hconv⟩ := h Unit M_unit (fun n _ => (n : ℝ))
    (fun n => ⟨n, fun _ => by simp⟩)
  obtain ⟨l, hl⟩ := hconv ()
  have : NeBot (atTop ⊓ 𝓟 A) := by
    rw [← frequently_mem_iff_neBot, Nat.frequently_atTop_iff_infinite]
    exact hA
  have hinf : Tendsto (fun n : ℕ => (n : ℝ)) (atTop ⊓ 𝓟 A) atTop :=
    tendsto_natCast_atTop_atTop.mono_left inf_le_left
  exact hinf.not_tendsto (disjoint_nhds_atTop l).symm hl

theorem solve : (∀ κ : Type, M κ → BW κ) ∧ ¬ (∀ κ : Type, M κ → BWGloss κ) :=
  ⟨part1, part2⟩

end MO355222Proof

theorem OMA.solution : type_of% @OMA.S_mo_355222.main := MO355222Proof.solve
