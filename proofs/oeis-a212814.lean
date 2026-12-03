import OMAStatements.S_oeis_a212814

-- Problem: A212814: a(n) = number of integers k >= 7 such that A212813(k) = n.
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a212814.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace A212814
open OMA.S_oeis_a212814

def Good (low : ℕ) (l : List ℕ) : Prop :=
  l.Pairwise (· ≤ ·) ∧ ∀ p ∈ l, low ≤ p ∧ Nat.Prime p

theorem good_nil (a : ℕ) : Good a [] := by simp [Good]

theorem good_cons {a p : ℕ} {l : List ℕ} :
    Good a (p :: l) ↔ (a ≤ p ∧ p.Prime) ∧ Good p l := by
  simp only [Good, List.pairwise_cons, List.forall_mem_cons]
  constructor
  · rintro ⟨⟨h, ht⟩, hp, hl⟩
    exact ⟨hp, ht, fun x hx => ⟨h x hx, (hl x hx).2⟩⟩
  · rintro ⟨hp, ht, hl⟩
    exact ⟨⟨fun x hx => (hl x hx).1, ht⟩, hp,
      fun x hx => ⟨hp.1.trans (hl x hx).1, (hl x hx).2⟩⟩

theorem sum_zero_good {a : ℕ} {l : List ℕ} :
    l.sum = 0 ∧ Good a l ↔ l = [] := by
  cases l with
  | nil => simp [good_nil]
  | cons p l =>
    simp only [good_cons, List.sum_cons, List.cons_ne_nil, iff_false]
    rintro ⟨h, ⟨_, hp⟩, _⟩
    have := hp.pos
    omega

theorem primeLists_zero (f a : ℕ) : primeLists f 0 a = [[]] := by
  cases f <;> simp [primeLists]

theorem primeLists_spec (f w a : ℕ) (l : List ℕ) (B : w ≤ f) :
    l ∈ primeLists f w a ↔ l.sum = w ∧ Good a l := by
  induction f generalizing w a l with
  | zero =>
    have : w = 0 := by omega
    subst w
    simp [primeLists_zero, sum_zero_good]
  | succ f ih =>
    by_cases hw : w = 0
    · subst w
      simp [primeLists_zero, sum_zero_good]
    rw [primeLists, if_neg hw, List.mem_flatMap]
    constructor
    · rintro ⟨p, hr, hm⟩
      split at hm
      next hp =>
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hm
        have hle : p ≤ w := by simpa using List.mem_range.mp hr
        have hpos := hp.2.pos
        obtain ⟨hs, hg⟩ := (ih (w-p) p t (by omega)).mp ht
        exact ⟨by simp only [List.sum_cons]; omega, good_cons.mpr ⟨hp, hg⟩⟩
      next => simp at hm
    · rintro ⟨hs, hg⟩
      cases l with
      | nil => simp_all
      | cons p t =>
        obtain ⟨hp, ht⟩ := good_cons.mp hg
        simp only [List.sum_cons] at hs
        refine ⟨p, List.mem_range.mpr (by omega), ?_⟩
        rw [if_pos hp, List.mem_map]
        have := hp.2.pos
        exact ⟨t, (ih (w-p) p t (by omega)).mpr ⟨by omega, ht⟩, rfl⟩

theorem mem_parts {w : ℕ} {l : List ℕ} :
    l ∈ primePartitions w ↔ l.sum = w ∧ Good 2 l := by
  simpa only [primePartitions, List.mem_toFinset] using primeLists_spec w w 2 l le_rfl

theorem factors_good (n : ℕ) : Good 2 n.primeFactorsList :=
  ⟨(Nat.primeFactorsList_sorted n).pairwise, fun _ h =>
    ⟨(Nat.prime_of_mem_primeFactorsList h).two_le, Nat.prime_of_mem_primeFactorsList h⟩⟩

theorem factors_prod {l : List ℕ} (h : Good 2 l) : l.prod.primeFactorsList = l := by
  have hp := Nat.primeFactorsList_unique (n := l.prod) rfl (fun p hx => (h.2 p hx).2)
  exact hp.symm.eq_of_pairwise' (Nat.primeFactorsList_sorted _).pairwise h.1

def fiber (m : ℕ) : Finset ℕ := (primePartitions (m-1)).image List.prod

theorem mem_fiber {m n : ℕ} (hm : 2 ≤ m) : n ∈ fiber m ↔ advance n = m := by
  unfold fiber
  rw [Finset.mem_image]
  constructor
  · rintro ⟨l, hl, rfl⟩
    obtain ⟨hs, hg⟩ := mem_parts.mp hl
    unfold advance
    rw [factors_prod hg, hs]
    omega
  · intro hn
    unfold advance at hn
    have hn0 : n ≠ 0 := by
      rintro rfl
      simp at hn
      omega
    exact ⟨n.primeFactorsList, mem_parts.mpr ⟨by omega, factors_good n⟩,
      Nat.prod_primeFactorsList hn0⟩

theorem card_fiber (m : ℕ) : (fiber m).card = (primePartitions (m-1)).card := by
  apply Finset.card_image_of_injOn
  intro l hl k hk he
  rw [← factors_prod (mem_parts.mp hl).2, ← factors_prod (mem_parts.mp hk).2, he]

def predecessors (s : Finset ℕ) : Finset ℕ := s.biUnion fiber

theorem mem_pred {s : Finset ℕ} (hs : ∀ m ∈ s, 2 ≤ m) (n : ℕ) :
    n ∈ predecessors s ↔ advance n ∈ s := by
  simp only [predecessors, Finset.mem_biUnion]
  constructor
  · rintro ⟨m, hm, hn⟩
    rwa [(mem_fiber (hs m hm)).mp hn]
  · intro hn
    exact ⟨_, hn, (mem_fiber (hs _ hn)).mpr rfl⟩

def excludeEarly (s : Finset ℕ) : Finset ℕ :=
  s.filter (fun n => 7 ≤ n ∧ n ≠ 8)

theorem one_mem (n : ℕ) : firstArrival 1 n ↔ n ∈ oneStep := by
  have h : excludeEarly (fiber 8) = oneStep := by decide
  rw [← h]
  simp only [excludeEarly, Finset.mem_filter, mem_fiber (m := 8) (by decide)]
  change (7 ≤ n ∧ n ≠ 8 ∧ advance n = 8) ↔ _
  tauto

theorem one_lb (m : ℕ) (h : m ∈ oneStep) : 2 ≤ m := by
  simp only [oneStep, Finset.mem_insert, Finset.mem_singleton] at h
  omega

theorem two_mem (n : ℕ) : firstArrival 2 n ↔ n ∈ twoSteps := by
  have h : excludeEarly (predecessors oneStep) = twoSteps := by decide
  rw [← h]
  simp only [excludeEarly, Finset.mem_filter, mem_pred one_lb]
  change (7 ≤ n ∧ n ≠ 8 ∧ firstArrival 1 (advance n)) ↔ _
  rw [one_mem]
  tauto

theorem two_lb (m : ℕ) (h : m ∈ twoSteps) : 2 ≤ m := by
  simp only [twoSteps, Finset.mem_insert, Finset.mem_singleton] at h
  omega

theorem third_set : {n : ℕ | firstArrival 3 n} = (predecessors twoSteps : Set ℕ) := by
  ext n
  change (7 ≤ n ∧ n ≠ 8 ∧ firstArrival 2 (advance n)) ↔ n ∈ predecessors twoSteps
  rw [two_mem, mem_pred two_lb]
  have small : ∀ k : Fin 9, advance k.val ∉ twoSteps := by
    intro k
    fin_cases k <;> norm_num [advance, twoSteps, Nat.primeFactorsList]
  constructor
  · exact fun h => h.2.2
  · intro h
    have hn : 8 < n := by
      by_contra! hle
      exact small ⟨n, by omega⟩ h
    exact ⟨by omega, by omega, h⟩

theorem third_count : ({n : ℕ | firstArrival 3 n}).ncard =
    ∑ m ∈ twoSteps, (primePartitions (m-1)).card := by
  rw [third_set, Set.ncard_coe_finset, predecessors, Finset.card_biUnion]
  · simp only [card_fiber]
  · intro m hm k hk hmk
    apply Finset.disjoint_left.mpr
    intro n hnm hnk
    exact hmk (((mem_fiber (two_lb m hm)).mp hnm).symm.trans
      ((mem_fiber (two_lb k hk)).mp hnk))

end A212814

namespace A212814
open OMA.S_oeis_a212814

theorem lists_nodup (f w a : ℕ) : (primeLists f w a).Nodup := by
  induction f generalizing w a with
  | zero => by_cases hw : w = 0 <;> simp [primeLists, hw]
  | succ f ih =>
    by_cases hw : w = 0
    · simp [primeLists, hw]
    rw [primeLists, if_neg hw, List.nodup_flatMap]
    constructor
    · intro p _
      split
      · exact (ih _ _).map (fun _ _ h => List.cons.inj h |>.2)
      · exact List.nodup_nil
    · apply (show (List.range (w + 1)).Nodup from List.nodup_range).imp
      intro p q hpq s hs ht
      by_cases hp : a ≤ p ∧ Nat.Prime p
      swap
      · simp [hp] at hs
      by_cases hq : a ≤ q ∧ Nat.Prime q
      swap
      · simp [hq] at ht
      simp only [if_pos hp] at hs
      simp only [if_pos hq] at ht
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hs
      obtain ⟨u, _, he⟩ := List.mem_map.mp ht
      exact hpq (List.cons.inj he).1.symm

def partitionCount : ℕ → ℕ → ℕ → ℕ
  | 0, w, _ => if w = 0 then 1 else 0
  | f + 1, w, a => if w = 0 then 1 else
      ((List.range (w + 1)).map fun p =>
        if a ≤ p ∧ Nat.Prime p then partitionCount f (w - p) p else 0).sum

theorem count_length (f w a : ℕ) : (primeLists f w a).length = partitionCount f w a := by
  induction f generalizing w a with
  | zero => by_cases hw : w = 0 <;> simp [primeLists, partitionCount, hw]
  | succ f ih =>
    by_cases hw : w = 0
    · simp [primeLists, partitionCount, hw]
    simp only [primeLists, partitionCount, if_neg hw, List.length_flatMap]
    congr 1
    apply List.map_congr_left
    intro p _
    split <;> simp [ih]

theorem card_count (w : ℕ) : (primePartitions w).card = partitionCount w w 2 :=
  (List.toFinset_card_of_nodup (lists_nodup w w 2)).trans (count_length w w 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem count_two : (∑ n ∈ twoSteps, (primePartitions (n - 1)).card) = 2632 := by
  simp only [card_count]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem count_one : (∑ n ∈ oneStep, (primePartitions (n - 1)).card) = 12 := by
  simp only [card_count]
  decide +kernel

end A212814

theorem OMA.solution : type_of% @OMA.S_oeis_a212814.main := by
  exact ⟨Set.ext A212814.one_mem, Set.ext A212814.two_mem, A212814.third_count,
    A212814.count_two, A212814.count_one⟩
