import OMAStatements.S_oeis_a291712

/-!
The prefix interface follows CubeJerry's checked desk note #620053.
The recurrence proof formalizes CubeJerry's finite-block argument in note #620343.
The two-orientation obstruction credits i-kacba, desk note #657310.
The reduction proves all diagonal pairs and at least one orientation of
each unordered pair. The remaining question is whether the observed
transition relation is closed under reversal.
-/

open OMA.S_oeis_a291712
namespace OMA.R_oeis_a291712_R1

lemma getD_le_sum (l : List ℕ) (i : ℕ) : l.getD i 0 ≤ l.sum := by
  induction l generalizing i with
  | nil => simp
  | cons x xs ih =>
      cases i with
      | zero => simp
      | succ i =>
          simp only [List.getD_cons_succ, List.sum_cons]
          exact (ih i).trans (Nat.le_add_left _ _)

lemma ok_exists (l : List ℕ) : ∃ m, Ok l m := by
  refine ⟨l.sum + 1, ?_, ?_, ?_⟩
  · omega
  · intro i hi heq
    have h := congrArg Prod.snd heq
    have hle := getD_le_sum l (i + 1)
    change l.getD (i + 1) 0 = l.sum + 1 at h
    omega
  · intro i hi heq hlast
    have hle := getD_le_sum l i
    omega

lemma tab_succ (n : ℕ) : tab (n + 1) = tab n ++ [sInf {m : ℕ | Ok (tab n) m}] := rfl

@[simp] lemma tab_length (n : ℕ) : (tab n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tab_succ, ih]

private lemma tab_entry {i N : ℕ} (h : i < N) :
    (tab N).getD i 0 = sInf {m : ℕ | Ok (tab i) m} := by
  induction N with
  | zero => omega
  | succ N ih =>
      by_cases hi : i < N
      · rw [tab_succ, List.getD_append _ _ _ _ (by simpa using hi)]
        exact ih hi
      · have heq : i = N := by omega
        subst i
        rw [tab_succ, List.getD_append_right _ _ _ _ (by simp), tab_length]
        simp

private lemma a_succ (n : ℕ) : a (n + 1) = sInf {m : ℕ | Ok (tab n) m} := by
  unfold a
  simpa using tab_entry (i := n) (N := n + 1) (by omega)

private lemma tab_getD {i N : ℕ} (h : i < N) : (tab N).getD i 0 = a (i + 1) := by
  rw [a_succ]
  exact tab_entry h

private lemma tab_last (n : ℕ) : (tab (n + 1)).getLastD 0 = a (n + 1) := by
  simp [a_succ, tab_succ, List.getLastD_eq_getLast?]

private lemma b_ok (n : ℕ) : Ok (tab n) (a (n + 1)) := by
  rw [a_succ]
  exact Nat.sInf_mem (ok_exists _)

private lemma b_pos (n : ℕ) : 1 ≤ a (n + 1) := (b_ok n).1

private lemma b_le_of_ok {n m : ℕ} (h : Ok (tab n) m) : a (n + 1) ≤ m := by
  rw [a_succ]
  exact Nat.sInf_le h

lemma pair_ne {i j : ℕ} (h : i < j) : (a (i + 1), a (i + 1 + 1)) ≠ (a (j + 1), a (j + 1 + 1)) := by
  have hi : i + 1 < (tab (j + 1)).length := by simp; omega
  have hpair := (b_ok (j + 1)).2.1 i hi
  rw [tab_getD (by omega), tab_getD (by omega), tab_last] at hpair
  exact hpair

lemma alternate {i j : ℕ} (hij : i < j) (heq : a (i + 1) = a (j + 1))
    (hbetween : ∀ k, i < k → k < j → a (k + 1) ≠ a (j + 1)) : i % 2 ≠ j % 2 := by
  have hi : i < (tab j).length := by simpa using hij
  have hb := (b_ok j).2.2 i hi
  rw [tab_getD hij, tab_length] at hb
  apply hb heq
  intro k hik hkj
  rw [tab_getD hkj]
  exact hbetween k hik hkj

lemma greedy {n m : ℕ} (hm : 1 ≤ m)
    (hedges : ∀ i, i < n → (a (i + 1), a (i + 1 + 1)) ≠ (a (n + 1), m))
    (hparity : ∀ i, i ≤ n → a (i + 1) = m →
      (∀ j, i < j → j ≤ n → a (j + 1) ≠ m) → i % 2 ≠ (n + 1) % 2) :
    a (n + 1 + 1) ≤ m := by
  apply b_le_of_ok (n := n + 1) (m := m)
  refine ⟨hm, ?_, ?_⟩
  · intro i hi
    have hin : i < n := by simpa using hi
    rw [tab_getD (by omega), tab_getD (by omega), tab_last]
    exact hedges i hin
  · intro i hi heq hlast
    have hin : i ≤ n := by simpa using hi
    rw [tab_getD (by omega)] at heq
    simp only [tab_length]
    apply hparity i hin heq
    intro j hij hjn
    have hj : j < (tab (n + 1)).length := by simp; omega
    have h := hlast j hij hj
    rw [tab_getD (by omega)] at h
    exact h

lemma pair_injective : Function.Injective (fun i => (a (i + 1), a (i + 1 + 1))) := by
  intro i j h
  rcases lt_trichotomy i j with hij | hij | hij
  · exact False.elim (pair_ne hij h)
  · exact hij
  · exact False.elim (pair_ne hij h.symm)

private lemma lastAt (x t : ℕ) (h : ∃ i ≤ t, a (i + 1) = x) :
    ∃ i ≤ t, a (i + 1) = x ∧ ∀ j, i < j → j ≤ t → a (j + 1) ≠ x := by
  classical
  let s := (Finset.range (t + 1)).filter (fun i => a (i + 1) = x)
  have hs : s.Nonempty := by
    obtain ⟨i, hi, hx⟩ := h
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hx⟩⟩
  obtain ⟨hi, hx⟩ := Finset.mem_filter.mp (s.max'_mem hs)
  refine ⟨s.max' hs, by simpa [Nat.lt_succ_iff] using Finset.mem_range.mp hi, hx, ?_⟩
  intro j hj hjt he
  exact (not_le_of_gt hj) (s.le_max' _ (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), he⟩))

private lemma afterFinite {S : Set ℕ} (h : S.Finite) :
    ∃ N : ℕ, ∀ i ≥ N, i ∉ S := by
  obtain ⟨B, hB⟩ := h.bddAbove
  exact ⟨B + 1, fun i hi hS => (show ¬ i ≤ B by omega) (hB hS)⟩

private lemma finiteInner (F : Finset ℕ) :
    {i : ℕ | a (i + 1) ∈ F ∧ a (i + 1 + 1) ∈ F}.Finite := by
  apply Set.Finite.of_injOn (f := fun i : ℕ => (a (i + 1), a (i + 1 + 1)))
    (t := (F : Set ℕ) ×ˢ (F : Set ℕ))
  · intro i hi
    exact hi
  · exact pair_injective.injOn
  · exact F.finite_toSet.prod F.finite_toSet

private lemma nextOccurrence (x N : ℕ) (h : ∃ i, N ≤ i ∧ a (i + 1) = x) :
    ∃ i, N ≤ i ∧ a (i + 1) = x ∧ ∀ j, N ≤ j → j < i → a (j + 1) ≠ x := by
  classical
  obtain ⟨hi, hx⟩ := Nat.find_spec h
  exact ⟨Nat.find h, hi, hx, fun j hj hj' hval => Nat.find_min h hj' ⟨hj, hval⟩⟩

private lemma recurring (x : ℕ) (hx : 1 ≤ x) (N : ℕ) :
    ∃ i, N ≤ i ∧ a (i + 1) = x := by
  classical
  by_contra! stop
  let F := ((Finset.range N).image (fun n : ℕ => a (n + 1))) ∪ Finset.Icc 1 x
  obtain ⟨M, hM⟩ := afterFinite (finiteInner F)
  have hpar : ∃ p < 2, ∀ i, N ≤ i → i % 2 = p →
      ∀ j, j ≤ i → a (j + 1) = x → (∀ k, j < k → k ≤ i → a (k + 1) ≠ x) →
        j % 2 ≠ (i + 1) % 2 := by
    by_cases he : ∃ j ≤ N, a (j + 1) = x
    · obtain ⟨j, hj, hv, hlast⟩ := lastAt x N he
      refine ⟨j % 2, Nat.mod_lt _ (by decide), ?_⟩
      intro i hi hp k hki hkv hk
      have hkj : k = j := by
        have hkn : k < N := by by_contra! hh; exact stop k hh hkv
        rcases lt_trichotomy k j with hh | hh | hh
        · exact False.elim (hk j hh (hj.trans hi) hv)
        · exact hh
        · exact False.elim (hlast k hh hkn.le hkv)
      subst k
      omega
    · refine ⟨0, by decide, ?_⟩
      intro i hi hp j hj hjx _
      by_cases hjN : j ≤ N
      · exact False.elim (he ⟨j, hjN, hjx⟩)
      · exact False.elim (stop j (by omega) hjx)
  obtain ⟨p, hp, hpar⟩ := hpar
  have hmeet (i : ℕ) (hi : N ≤ i) (hip : i % 2 = p) :
      a (i + 1) ∈ F ∨ a (i + 1 + 1) ∈ F := by
    by_cases he : a (i + 1) ∈ F
    · exact Or.inl he
    · have hbound : a (i + 1 + 1) ≤ x := greedy hx (fun j hj hp => by
        have hlast : a (j + 1 + 1) = x := congrArg Prod.snd hp
        have hjN : j + 1 < N := by by_contra! hh; exact stop (j + 1) hh hlast
        have hf : a (i + 1) ∈ (Finset.range N).image (fun n : ℕ => a (n + 1)) := Finset.mem_image.mpr
          ⟨j, Finset.mem_range.mpr (by omega), congrArg Prod.fst hp⟩
        exact he (Finset.mem_union_left _ hf)) (hpar i hi hip)
      exact Or.inr (Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨b_pos _, hbound⟩))
  let start := 2 * (N + M) + p
  let block := fun t : ℕ => start + 2 * t
  have cover (t : ℕ) : a (block t + 1) ∈ F ∨ a (block t + 1 + 1) ∈ F :=
    hmeet _ (by dsimp [block, start]; omega) (by dsimp [block, start]; omega)
  have noAdjacent (t : ℕ) : ¬ (a (block t + 1) ∈ F ∧ a (block t + 1 + 1) ∈ F) :=
    hM _ (by dsimp [block, start]; omega)
  have one_way (t : ℕ) (h : a (block (t + 1) + 1) ∈ F) : a (block t + 1) ∈ F := by
    rcases cover t with h₁ | h₂
    · exact h₁
    · have hnext : block (t + 1) = (block t + 1) + 1 := by dsimp [block]; omega
      rw [hnext] at h
      exact False.elim (hM _ (by dsimp [block, start]; omega) ⟨h₂, h⟩)
  have stable : ∃ (T d : ℕ), d < 2 ∧ ∀ t, T ≤ t →
      a (block t + d + 1) ∈ F ∧ a (block t + (1 - d) + 1) ∉ F := by
    by_cases hall : ∀ t, a (block t + 1) ∈ F
    · refine ⟨0, 0, by decide, ?_⟩
      intro t _
      simpa using And.intro (hall t) (fun h => noAdjacent t ⟨hall t, h⟩)
    · push Not at hall
      obtain ⟨T, hT⟩ := hall
      have all_false : ∀ t, T ≤ t → a (block t + 1) ∉ F := by
        intro t ht
        induction t, ht using Nat.le_induction with
        | base => exact hT
        | succ t ht ih => exact fun h => ih (one_way t h)
      exact ⟨T, 1, by decide, fun t ht => by
        simpa using And.intro ((cover t).resolve_left (all_false t ht)) (all_false t ht)⟩
  obtain ⟨T, d, hd, hstable⟩ := stable
  have sameParity (i : ℕ) (hi : block T ≤ i) (hf : a (i + 1) ∈ F) :
      i % 2 = (start + d) % 2 := by
    let t := (i - start) / 2
    have ht : T ≤ t := by dsimp [block, t] at *; omega
    have hcases : i = block t ∨ i = block t + 1 := by dsimp [block, t] at *; omega
    have he : i = block t + d := by
      have hout := (hstable t ht).2
      rcases hcases with h | h <;> (have hcases : d = 0 ∨ d = 1 := by omega
                                    rcases hcases with rfl | rfl)
      · omega
      · exfalso
        exact hout (by simpa [h] using hf)
      · exfalso
        exact hout (by simpa [h] using hf)
      · omega
    rw [he]
    dsimp [block]
    omega
  have different (i j : ℕ) (hi : block T ≤ i ∧ a (i + 1) ∈ F)
      (hlt : i < j) : a (j + 1) ≠ a (i + 1) := by
    intro hj
    have hx : ∃ k, i + 1 ≤ k ∧ a (k + 1) = a (i + 1) := ⟨j, by omega, hj⟩
    obtain ⟨k, hk, he, hbetween⟩ := nextOccurrence (a (i + 1)) (i + 1) hx
    have hAlt := alternate (show i < k by omega) he.symm (fun l hl hlk => by
      rw [he]
      exact hbetween l (by omega) hlk)
    exact hAlt ((sameParity i hi.1 hi.2).trans
      (sameParity k (by omega) (he.symm ▸ hi.2)).symm)
  have hInj : Set.InjOn (fun n : ℕ => a (n + 1)) {i : ℕ | block T ≤ i ∧ a (i + 1) ∈ F} := by
    intro i hi j hj hij
    rcases lt_trichotomy i j with h | h | h
    · exact False.elim (different i j hi h hij.symm)
    · exact h
    · exact False.elim (different j i hj h hij)
  have hfin : {i : ℕ | block T ≤ i ∧ a (i + 1) ∈ F}.Finite :=
    Set.Finite.of_injOn (fun _ h => h.2) hInj F.finite_toSet
  obtain ⟨K, hK⟩ := afterFinite hfin
  have hTK : T ≤ T + K := by omega
  exact hK (block (T + K) + d) (by dsimp [block, start]; omega)
    ⟨by dsimp [block, start]; omega, (hstable _ hTK).1⟩

private lemma blockedTail (x y : ℕ) (hy : 1 ≤ y)
    (missing : ∀ i, a (i + 1) = x → a (i + 1 + 1) ≠ y) :
    ∃ N : ℕ, ∀ i ≥ N, a (i + 1) = x →
      ∃ j ≤ i, a (j + 1) = y ∧ (∀ k, j < k → k ≤ i → a (k + 1) ≠ y) ∧
        j % 2 = (i + 1) % 2 := by
  have finite : {i : ℕ | a (i + 1) = x ∧ a (i + 1 + 1) < y}.Finite := by
    apply Set.Finite.of_injOn (f := fun i : ℕ => a (i + 1 + 1)) (t := {j | j < y})
    · exact fun _ h => h.2
    · intro i hi j hj h
      exact pair_injective (Prod.ext (hi.1.trans hj.1.symm) h)
    · exact Set.finite_lt_nat _
  obtain ⟨N, hN⟩ := afterFinite finite
  refine ⟨N, ?_⟩
  intro i hi hix
  by_contra! unblocked
  have hmin := greedy hy (fun j _ h => missing j (congrArg Prod.fst h |>.trans hix)
    (congrArg Prod.snd h)) unblocked
  exact hN i hi ⟨hix, lt_of_le_of_ne hmin (missing i hix)⟩

private lemma loops (x : ℕ) (hx : 1 ≤ x) : ∃ i, a (i + 1) = x ∧ a (i + 1 + 1) = x := by
  by_contra! missing
  obtain ⟨N, hN⟩ := blockedTail x x hx missing
  obtain ⟨i, hi, hix⟩ := recurring x hx N
  obtain ⟨j, hj, _, hlast, hp⟩ := hN i hi hix
  have : j = i := by
    by_contra! hne
    exact hlast i (by omega) le_rfl hix
  omega

private lemma uniqueLast {x t i j : ℕ}
    (hi : i ≤ t) (hj : j ≤ t) (hxi : a (i + 1) = x) (hxj : a (j + 1) = x)
    (hli : ∀ k, i < k → k ≤ t → a (k + 1) ≠ x)
    (hlj : ∀ k, j < k → k ≤ t → a (k + 1) ≠ x) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim (hli j h hj hxj)
  · exact h
  · exact False.elim (hlj i h hi hxi)

private lemma eitherDirection (x y : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    (∃ i, a (i + 1) = x ∧ a (i + 1 + 1) = y) ∨ (∃ i, a (i + 1) = y ∧ a (i + 1 + 1) = x) := by
  by_cases hxy : x = y
  · subst y
    exact Or.inl (loops x hx)
  by_contra! missing
  obtain ⟨A, hA⟩ := blockedTail x y hy missing.1
  obtain ⟨B, hB⟩ := blockedTail y x hx missing.2
  obtain ⟨i, hi, hix⟩ := recurring x hx (A + B)
  obtain ⟨j, hj, hjy, hlast, hpar⟩ := hA i (by omega) hix
  have next : ∃ r, i < r ∧ (a (r + 1) = x ∨ a (r + 1) = y) := by
    obtain ⟨r, hr, hrx⟩ := recurring x hx (i + 1)
    exact ⟨r, by omega, Or.inl hrx⟩
  let r := Nat.find next
  obtain ⟨hir, hrxy⟩ := Nat.find_spec next
  have between (k : ℕ) (hik : i < k) (hkr : k < r) : a (k + 1) ≠ x ∧ a (k + 1) ≠ y := by
    exact ⟨fun h => Nat.find_min next hkr ⟨hik, Or.inl h⟩,
      fun h => Nat.find_min next hkr ⟨hik, Or.inr h⟩⟩
  have hir' : i < r := hir
  change a (r + 1) = x ∨ a (r + 1) = y at hrxy
  rcases hrxy with hrx | hry
  · have halt := alternate hir' (hix.trans hrx.symm) (fun k hik hkr => by
      rw [hrx]; exact (between k hik hkr).1)
    obtain ⟨u, hu, huy, hul, hup⟩ := hA r (by omega) hrx
    have hjlast : ∀ k, j < k → k ≤ r → a (k + 1) ≠ y := by
      intro k hjk hkr
      by_cases hki : k ≤ i
      · exact hlast k hjk hki
      · by_cases h : k < r
        · exact (between k (by omega) h).2
        · have : k = r := by omega
          subst k
          rw [hrx]
          exact hxy
    have hju := uniqueLast (show j ≤ r by omega) hu hjy huy hjlast hul
    omega
  · have halt := alternate (show j < r by omega) (hjy.trans hry.symm)
      (fun k hjk hkr => by
        rw [hry]
        by_cases hki : k ≤ i
        · exact hlast k hjk hki
        · exact (between k (by omega) hkr).2)
    obtain ⟨u, hu, hux, hul, hup⟩ := hB r (by omega) hry
    have hilast : ∀ k, i < k → k ≤ r → a (k + 1) ≠ x := by
      intro k hik hkr
      by_cases h : k < r
      · exact (between k hik h).1
      · have : k = r := by omega
        subst k
        rw [hry]
        exact fun h => hxy h.symm
    have hiu := uniqueLast (show i ≤ r by omega) hu hix hux hilast hul
    omega


/-- A strictly increasing observed edge can be traversed in the opposite direction. -/
def H1 : Prop :=
  ∀ i : ℕ, 1 ≤ i → a i < a (i + 1) →
    ∃ j : ℕ, 1 ≤ j ∧ a j = a (i + 1) ∧ a (j + 1) = a i

/-- A strictly decreasing observed edge can be traversed in the opposite direction. -/
def H2 : Prop :=
  ∀ i : ℕ, 1 ≤ i → a (i + 1) < a i →
    ∃ j : ℕ, 1 ≤ j ∧ a j = a (i + 1) ∧ a (j + 1) = a i

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a291712.main := by
  intro upward downward x y hx hy
  have existsPair : ∃ i, 1 ≤ i ∧ a i = x ∧ a (i + 1) = y := by
    rcases eitherDirection x y hx hy with ⟨i, hi, hi'⟩ | ⟨i, hi, hi'⟩
    · exact ⟨i + 1, by omega, hi, hi'⟩
    · rcases lt_trichotomy y x with h | h | h
      · obtain ⟨j, hj, hja, hjb⟩ := upward (i + 1) (by omega) (by simpa [hi, hi'] using h)
        exact ⟨j, hj, hja.trans hi', hjb.trans hi⟩
      · exact ⟨i + 1, by omega, hi.trans h, hi'.trans h.symm⟩
      · obtain ⟨j, hj, hja, hjb⟩ := downward (i + 1) (by omega) (by simpa [hi, hi'] using h)
        exact ⟨j, hj, hja.trans hi', hjb.trans hi⟩
  obtain ⟨i, hi, hix, hiy⟩ := existsPair
  refine ⟨i, ⟨hi, hix, hiy⟩, ?_⟩
  rintro j ⟨hj, hjx, hjy⟩
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  have : r = t := pair_injective (Prod.ext (hix.trans hjx.symm) (hiy.trans hjy.symm))
  omega

/-- The two reversal hypotheses are necessary as well as sufficient. -/
theorem reversal_iff : (H1 ∧ H2) ↔ type_of% @OMA.S_oeis_a291712.main := by
  refine ⟨fun h => main h.1 h.2, ?_⟩
  intro h
  have positive (n : ℕ) (hn : 1 ≤ n) : 1 ≤ a n := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    exact b_pos k
  have reverse (i : ℕ) (hi : 1 ≤ i) : ∃ j : ℕ, 1 ≤ j ∧
      a j = a (i + 1) ∧ a (j + 1) = a i := by
    obtain ⟨j, hj, _⟩ := h (a (i + 1)) (a i) (positive _ (by omega)) (positive _ hi)
    exact ⟨j, hj⟩
  exact ⟨fun i hi _ => reverse i hi, fun i hi _ => reverse i hi⟩

end OMA.R_oeis_a291712_R1
