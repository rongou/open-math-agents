import OMAReductions.R_oeis_a400792_R1
import Mathlib

-- Step oeis-a400792.R1.H2: hypothesis H2 of reduction oeis-a400792.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_oeis_a400792

namespace OMA.AuxStep

open OMA.S_oeis_a400792

theorem exists_eligible (s : Finset ℕ) (h1 : 1 ∈ s) :
    ∃ k, eligible s k := by
  let n := s.sup id + 3
  let k := n.factorial
  have hn : 3 ≤ n := by dsimp [n]; omega
  have hnk : n < k := Nat.lt_factorial_self hn
  have hlarge : ∀ x ∈ s, x < k := by
    intro x hx
    have hx' : x ≤ s.sup id := Finset.le_sup (f := id) hx
    dsimp [n] at hnk
    omega
  have hk1 : 1 < k := by omega
  have hg : good s k = 1 := by
    unfold good
    have hf : (s.filter fun x => x < k ∧ Nat.Coprime x k) = {1} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hx, _, hc⟩
        have hx0 : 0 < x := by
          by_contra hh
          have : x = 0 := by omega
          subst x
          have : k = 1 := by simpa using hc
          omega
        have hx' : x ≤ s.sup id := Finset.le_sup (f := id) hx
        have hdiv : x ∣ k := Nat.dvd_factorial hx0 (by dsimp [n]; omega)
        have hself : Nat.Coprime x x := hc.of_dvd_right hdiv
        simpa using hself
      · rintro rfl
        exact ⟨h1, hk1, Nat.coprime_one_left k⟩
    rw [hf, Finset.card_singleton]
  have hb : bad s k = 0 := by
    unfold bad
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hs, hkx, _⟩ := Finset.mem_filter.mp hx
    exact (not_lt_of_ge (hlarge x hs).le) hkx
  refine ⟨k, ?_, ?_, ?_⟩
  · omega
  · intro hk
    exact (lt_irrefl k) (hlarge k hk)
  · rw [hg, hb]

theorem one_mem_seen (t : ℕ) : 1 ∈ seen t := by
  induction t with
  | zero => simp [seen]
  | succ t ih =>
    rw [seen]
    exact Finset.mem_insert_of_mem ih

theorem pick_eligible (t : ℕ) : eligible (seen t) (pick (seen t)) := by
  unfold pick
  exact Nat.sInf_mem (exists_eligible (seen t) (one_mem_seen t))

theorem mem_seen_of_le {i j : ℕ} (h : i ≤ j) : a i ∈ seen j := by
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    subst i
    simp [a, seen]
  | succ j ih =>
    by_cases hij : i ≤ j
    · rw [seen]
      exact Finset.mem_insert_of_mem (ih hij)
    · have he : i = j + 1 := by omega
      subst i
      simp [a, seen]

theorem a_ne_of_lt {i j : ℕ} (h : i < j) : a i ≠ a j := by
  cases j with
  | zero => omega
  | succ j =>
    intro he
    have hm := mem_seen_of_le (show i ≤ j by omega)
    rw [he, a] at hm
    exact (pick_eligible j).2.1 hm


theorem a_injective : Function.Injective a := by
  intro i j h
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact a_ne_of_lt hlt h
  · exact a_ne_of_lt hlt h.symm

theorem a_pos (t : ℕ) : 0 < a t := by
  cases t with
  | zero => simp [a]
  | succ t => exact (pick_eligible t).1

theorem pick_le_of_eligible {t k : ℕ} (hk : eligible (seen t) k) :
    pick (seen t) ≤ k := by
  unfold pick
  exact Nat.sInf_le hk

theorem a_one : a 1 = 2 := by
  have h2 : eligible (seen 0) 2 := by
    change eligible {1} 2
    unfold eligible good bad
    decide
  have hh := pick_le_of_eligible h2
  have hp := pick_eligible 0
  have hn : pick (seen 0) ≠ 1 := by
    intro h
    exact hp.2.1 (h.symm ▸ one_mem_seen 0)
  change pick (seen 0) = 2
  have hpos := hp.1
  omega

theorem seen_mono : Monotone seen := by
  apply monotone_nat_of_le_succ
  intro n
  rw [seen]
  exact Finset.subset_insert _ _

theorem mem_seen_to_index {x t : ℕ} (h : x ∈ seen t) :
    ∃ i ≤ t, a i = x := by
  induction t with
  | zero =>
    refine ⟨0, le_rfl, ?_⟩
    simpa [a, seen, eq_comm] using h
  | succ t ih =>
    rw [seen, Finset.mem_insert] at h
    rcases h with h | h
    · exact ⟨t + 1, le_rfl, h.symm⟩
    · obtain ⟨i, hi, he⟩ := ih h
      exact ⟨i, by omega, he⟩

theorem good_mono (k : ℕ) : Monotone (fun t => good (seen t) k) := by
  intro i j hij
  exact Finset.card_le_card (Finset.filter_subset_filter _ (seen_mono hij))

theorem missing_bound (k : ℕ) (hk : 1 < k) (t : ℕ) (hm : k ∉ seen t) :
    bad (seen t) k + 1 ≤ good (seen t) k := by
  induction t with
  | zero =>
    have hg : good (seen 0) k = 1 := by
      simp only [seen, good, Finset.filter_singleton,
        if_pos (show 1 < k ∧ Nat.Coprime 1 k from ⟨hk, Nat.coprime_one_left k⟩),
        Finset.card_singleton]
    have hb : bad (seen 0) k = 0 := by
      have hn : ¬ (k < 1 ∧ ¬ Nat.Coprime 1 k) := by omega
      simp only [seen, bad, Finset.filter_singleton, if_neg hn, Finset.card_empty]
    omega
  | succ t ih =>
    have hprev : k ∉ seen t := fun h => hm (seen_mono (Nat.le_succ t) h)
    have hi := ih hprev
    have hg : good (seen t) k ≤ good (seen (t+1)) k := good_mono k (Nat.le_succ t)
    have hp : pick (seen t) ∉ seen t := (pick_eligible t).2.1
    by_cases h : k < pick (seen t) ∧ ¬ Nat.Coprime (pick (seen t)) k
    · have hne : good (seen t) k ≠ bad (seen t) k + 1 := by
        intro he
        have hh := pick_le_of_eligible (t := t) (k := k)
          ⟨by omega, hprev, he⟩
        omega
      have hcard : bad (seen (t+1)) k = bad (seen t) k + 1 := by
        rw [seen, bad, Finset.filter_insert, if_pos h, Finset.card_insert_of_notMem]
        · rfl
        · simp [hp]
      omega
    · have hcard : bad (seen (t+1)) k = bad (seen t) k := by
        rw [seen, bad, Finset.filter_insert, if_neg h]
        rfl
      omega

theorem good_le (s : Finset ℕ) (k : ℕ) : good s k ≤ k := by
  unfold good
  calc
    _ ≤ (Finset.range k).card := Finset.card_le_card (by
      intro x hx
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2.1)
    _ = k := Finset.card_range k

theorem mem_range_of_unbounded_bad {k : ℕ} (hk : 1 < k)
    (h : ∀ B : ℕ, ∃ x ∈ Set.range a, B < x ∧ ¬ Nat.Coprime x k) :
    k ∈ Set.range a := by
  by_contra hm
  have hmissing : ∀ t, k ∉ seen t := by
    intro t ht
    obtain ⟨i, _, hi⟩ := mem_seen_to_index ht
    exact hm ⟨i, hi⟩
  have hbd : BddAbove (Set.range (fun t => bad (seen t) k)) := by
    refine ⟨k, ?_⟩
    rintro _ ⟨t, rfl⟩
    change bad (seen t) k ≤ k
    have h1 := missing_bound k hk t (hmissing t)
    have h2 := good_le (seen t) k
    omega
  obtain ⟨t, ht⟩ := Nat.sSup_mem (Set.range_nonempty _) hbd
  change bad (seen t) k = _ at ht
  obtain ⟨x, ⟨u, hu⟩, hx, hnc⟩ := h (max k ((seen t).sup id))
  let v := max t u
  have hs : (seen t).filter (fun x => k < x ∧ ¬ Nat.Coprime x k) ⊆
      (seen v).filter (fun x => k < x ∧ ¬ Nat.Coprime x k) :=
    Finset.filter_subset_filter _ (seen_mono (le_max_left t u))
  have hcard : bad (seen v) k ≤ bad (seen t) k := by
    rw [ht]
    exact le_csSup hbd ⟨v, rfl⟩
  have heq := Finset.eq_of_subset_of_card_le hs hcard
  have hv : x ∈ (seen v).filter (fun x => k < x ∧ ¬ Nat.Coprime x k) := by
    refine Finset.mem_filter.mpr ⟨?_, ?_, hnc⟩
    · rw [← hu]
      exact mem_seen_of_le (le_max_right t u)
    · omega
  rw [← heq] at hv
  have hle : x ≤ (seen t).sup id := Finset.le_sup (f := id) (Finset.mem_filter.mp hv).1
  omega

theorem unbounded_even (B : ℕ) : ∃ x ∈ Set.range a, B < x ∧ 2 ∣ x := by
  classical
  obtain ⟨x, ⟨i, hi⟩, hxi⟩ :=
    (Set.infinite_range_of_injective a_injective).exists_gt (max B 2)
  have hex : ∃ n, max B 2 < a n := ⟨i, hi ▸ hxi⟩
  have hf := Nat.find_spec hex
  have hprev : ∀ j < Nat.find hex, a j ≤ max B 2 := by
    intro j hj
    exact le_of_not_gt (Nat.find_min hex hj)
  generalize hn : Nat.find hex = n at hf hprev
  cases n with
  | zero =>
    simp [a] at hf
  | succ t =>
    have ht : 1 ≤ t := by
      by_contra hh
      have hz : t = 0 := by omega
      subst t
      rw [a_one] at hf
      omega
    have hrec : ∀ y ∈ seen t, y < a (t+1) := by
      intro y hy
      obtain ⟨j, hj, he⟩ := mem_seen_to_index hy
      have hle := hprev j (by omega)
      omega
    have hbad : bad (seen t) (a (t+1)) = 0 := by
      unfold bad
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨hys, hlt, _⟩ := Finset.mem_filter.mp hy
      exact (not_lt_of_ge (hrec y hys).le) hlt
    have hg : good (seen t) (a (t+1)) = 1 := by
      have he : good (seen t) (a (t+1)) = bad (seen t) (a (t+1)) + 1 :=
        (pick_eligible t).2.2
      omega
    have h1 : 1 ∈ (seen t).filter (fun y => y < a (t+1) ∧ Nat.Coprime y (a (t+1))) :=
      Finset.mem_filter.mpr ⟨one_mem_seen t, hrec 1 (one_mem_seen t), Nat.coprime_one_left _⟩
    have h2 : 2 ∈ seen t := by
      rw [← a_one]
      exact mem_seen_of_le ht
    have hnc : ¬ Nat.Coprime 2 (a (t+1)) := by
      intro hc
      have h2' : 2 ∈ (seen t).filter (fun y => y < a (t+1) ∧ Nat.Coprime y (a (t+1))) :=
        Finset.mem_filter.mpr ⟨h2, hrec 2 h2, hc⟩
      have hcard : 1 < good (seen t) (a (t+1)) :=
        Finset.one_lt_card.mpr ⟨1, h1, 2, h2', by decide⟩
      omega
    refine ⟨a (t+1), ⟨t+1, rfl⟩, by omega, ?_⟩
    by_contra hnd
    exact hnc (Nat.prime_two.coprime_iff_not_dvd.mpr hnd)

theorem even_mem_range {k : ℕ} (hk : 0 < k) (he : 2 ∣ k) : k ∈ Set.range a := by
  have hk1 : 1 < k := by
    obtain ⟨n, rfl⟩ := he
    omega
  apply mem_range_of_unbounded_bad hk1
  intro B
  obtain ⟨x, hx, hxb, hxe⟩ := unbounded_even B
  exact ⟨x, hx, hxb, Nat.not_coprime_of_dvd_of_dvd (by decide) hxe he⟩

end OMA.AuxStep

theorem OMA.solution : OMA.R_oeis_a400792_R1.H2 := by
  unfold OMA.R_oeis_a400792_R1.H2
  open OMA.S_oeis_a400792 OMA.AuxStep in
  ext k
  constructor
  · rintro ⟨i, rfl⟩
    exact a_pos i
  · intro hk
    have hkp : 0 < k := hk
    by_cases h : k = 1
    · exact ⟨0, h.symm⟩
    have hk1 : 1 < k := by omega
    apply mem_range_of_unbounded_bad hk1
    intro B
    let x := 2 * (k * (B + 1))
    have hle : B + 1 ≤ k * (B + 1) := Nat.le_mul_of_pos_left _ hkp
    have hx : B < x := by dsimp [x]; omega
    have hxpos : 0 < x := by omega
    have he : 2 ∣ x := Nat.dvd_mul_right _ _
    have hd : k ∣ x := by
      refine ⟨2 * (B+1), ?_⟩
      dsimp [x]
      ring
    exact ⟨x, even_mem_range hxpos he, hx,
      Nat.not_coprime_of_dvd_of_dvd hk1 hd (dvd_refl k)⟩
