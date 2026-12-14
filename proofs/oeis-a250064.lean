import OMAStatements.S_oeis_a250064

/-!
Proof of the g.f. and the recurrence for A250064 (arrays of length 10 with entries in 0..n in
which no 7 consecutive entries have the maximum of some two of them equal to the minimum of the
other five).

* Window condition. For seven values `y`, the max/min condition holds iff no threshold `w` has
  exactly two values `≤ w` (`window_iff`). So it fails iff the number of values `< v` never jumps
  from at most one to at least three when `v` increases by one (`not_cy_iff`).
* Strict threshold sets. With `Lt x v` the set of positions where `x < v`, `x` is good iff every
  consecutive pair `Lt x v`, `Lt x (v+1)` (`v ≤ n`) is compatible in each window (`good_iff`).
* Chains. Counting arrays by the top set `Lt x n` gives a linear recursion `G` on 10-bit codes
  (`M_succ`, `M_eq_G`). Its values for `n ≤ 11` are certified against packed tables, one step
  of the recursion at a time and in chunks of codes (`G_eq_T`); from the tables, `(1-x)^11`
  annihilates `G` entrywise at `m = 0`, hence for every `m`. The recurrence and the generating
  function follow.
-/

namespace OMA.Helpers

open OMA.S_oeis_a250064 Finset

/-! ### The window condition -/

/-- The condition of the statement on 7 values (without the bound on `v`). -/
def Cy (y : Fin 7 → ℕ) : Prop :=
  ∃ S ∈ (univ : Finset (Fin 7)).powersetCard 2, ∃ v, (∀ t ∈ S, y t ≤ v) ∧ (∃ t ∈ S, y t = v) ∧
    (∀ t ∉ S, v ≤ y t) ∧ (∃ t ∉ S, y t = v)

theorem cy_to (y : Fin 7 → ℕ) (h : Cy y) (w : ℕ) : (univ.filter (fun t => y t ≤ w)).card ≠ 2 := by
  obtain ⟨S, hS, v, h1, ⟨s, hs, hsv⟩, h3, ⟨t0, ht0, ht0v⟩⟩ := h
  have hc : S.card = 2 := (Finset.mem_powersetCard.1 hS).2
  by_cases hw : w < v
  · have hsub : univ.filter (fun t => y t ≤ w) ⊆ S.erase s := by
      intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      have htS : t ∈ S := by
        by_contra hn
        have := h3 t hn
        omega
      refine Finset.mem_erase.2 ⟨?_, htS⟩
      rintro rfl
      omega
    have h1' := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hs, hc] at h1'
    omega
  · have hsub : insert t0 S ⊆ univ.filter (fun t => y t ≤ w) := by
      intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases Finset.mem_insert.1 ht with rfl | ht'
      · omega
      · have := h1 t ht'
        omega
    have h1' := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem ht0, hc] at h1'
    omega

theorem cy_of (y : Fin 7 → ℕ) (h : ∀ w : ℕ, (univ.filter (fun t => y t ≤ w)).card ≠ 2) :
    Cy y := by
  set U := univ.filter (fun s => 2 ≤ (univ.filter (fun t => y t ≤ y s)).card) with hU
  have hUne : U.Nonempty := by
    obtain ⟨m, _, hm⟩ := Finset.exists_max_image (univ : Finset (Fin 7)) y Finset.univ_nonempty
    refine ⟨m, ?_⟩
    rw [hU, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have : univ.filter (fun t => y t ≤ y m) = univ := by
      apply Finset.filter_true_of_mem
      intro t _
      exact hm t (Finset.mem_univ t)
    rw [this]
    simp
  obtain ⟨s, hsU, hmin⟩ := Finset.exists_min_image U y hUne
  have hs2 : 2 ≤ (univ.filter (fun t => y t ≤ y s)).card := by
    rw [hU, Finset.mem_filter] at hsU
    exact hsU.2
  have hs3 : 3 ≤ (univ.filter (fun t => y t ≤ y s)).card := by
    have := h (y s)
    omega
  set L := univ.filter (fun t => y t < y s) with hL
  set E := univ.filter (fun t => y t = y s) with hE
  have hLc : L.card ≤ 1 := by
    by_cases hLne : L.Nonempty
    · obtain ⟨l, hl, hlmax⟩ := Finset.exists_max_image L y hLne
      have hyl : y l < y s := by
        rw [hL, Finset.mem_filter] at hl
        exact hl.2
      have hlU : l ∉ U := by
        intro hlU
        have := hmin l hlU
        omega
      have hcl : (univ.filter (fun t => y t ≤ y l)).card ≤ 1 := by
        rw [hU, Finset.mem_filter] at hlU
        have : ¬ 2 ≤ (univ.filter (fun t => y t ≤ y l)).card :=
          fun h2 => hlU ⟨Finset.mem_univ _, h2⟩
        omega
      have hsub : L ⊆ univ.filter (fun t => y t ≤ y l) := by
        intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hlmax t ht
      exact le_trans (Finset.card_le_card hsub) hcl
    · rw [Finset.not_nonempty_iff_eq_empty.mp hLne]
      simp
  have hsplit : (univ.filter (fun t => y t ≤ y s)) ⊆ L ∪ E := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    rw [Finset.mem_union, hL, hE, Finset.mem_filter, Finset.mem_filter]
    rcases Nat.lt_or_ge (y t) (y s) with h' | h'
    · exact Or.inl ⟨Finset.mem_univ _, h'⟩
    · exact Or.inr ⟨Finset.mem_univ _, by omega⟩
  have hcard := le_trans (Finset.card_le_card hsplit) (Finset.card_union_le L E)
  have hsE : s ∈ E := by
    rw [hE, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, rfl⟩
  have hnotL : ∀ t, ¬ y t < y s → t ∉ L := by
    intro t ht htL
    rw [hL, Finset.mem_filter] at htL
    exact ht htL.2
  rcases Nat.lt_or_ge 0 L.card with hpos | hzero
  · -- one value below `y s`
    obtain ⟨l, hLl⟩ := Finset.card_eq_one.1 (by omega : L.card = 1)
    have hlL : l ∈ L := by rw [hLl]; exact Finset.mem_singleton_self l
    have hyl : y l < y s := by
      rw [hL, Finset.mem_filter] at hlL
      exact hlL.2
    have hE1 : 1 ≤ (E.erase s).card := by
      rw [Finset.card_erase_of_mem hsE]
      omega
    obtain ⟨e, he⟩ := Finset.card_pos.1 (by omega : 0 < (E.erase s).card)
    have hes : e ≠ s := (Finset.mem_erase.1 he).1
    have hye : y e = y s := by
      have := (Finset.mem_erase.1 he).2
      rw [hE, Finset.mem_filter] at this
      exact this.2
    have hls : l ≠ s := by
      rintro rfl
      omega
    refine ⟨{l, s}, ?_, y s, ?_, ⟨s, by simp, rfl⟩, ?_, ⟨e, ?_, hye⟩⟩
    · rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, Finset.card_pair hls⟩
    · intro t ht
      rcases Finset.mem_insert.1 ht with rfl | ht'
      · omega
      · rw [Finset.mem_singleton.1 ht']
    · intro t ht
      by_contra hlt
      rw [not_le] at hlt
      have htL : t ∈ L := by
        rw [hL, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hlt⟩
      rw [hLl, Finset.mem_singleton] at htL
      apply ht
      rw [htL]
      exact Finset.mem_insert_self l {s}
    · intro he'
      rcases Finset.mem_insert.1 he' with rfl | he''
      · omega
      · exact hes (Finset.mem_singleton.1 he'')
  · -- no value below `y s`
    have hL0 : L.card = 0 := by omega
    have hE3 : 3 ≤ E.card := by omega
    have hE2 : 1 < (E.erase s).card := by
      rw [Finset.card_erase_of_mem hsE]
      omega
    obtain ⟨e1, he1, e2, he2, he12⟩ := Finset.one_lt_card.1 hE2
    have he1s : e1 ≠ s := (Finset.mem_erase.1 he1).1
    have he2s : e2 ≠ s := (Finset.mem_erase.1 he2).1
    have hye1 : y e1 = y s := by
      have := (Finset.mem_erase.1 he1).2
      rw [hE, Finset.mem_filter] at this
      exact this.2
    have hye2 : y e2 = y s := by
      have := (Finset.mem_erase.1 he2).2
      rw [hE, Finset.mem_filter] at this
      exact this.2
    have hLempty : L = ∅ := Finset.card_eq_zero.1 hL0
    refine ⟨{s, e1}, ?_, y s, ?_, ⟨s, by simp, rfl⟩, ?_, ⟨e2, ?_, hye2⟩⟩
    · rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, Finset.card_pair he1s.symm⟩
    · intro t ht
      rcases Finset.mem_insert.1 ht with rfl | ht'
      · exact le_rfl
      · rw [Finset.mem_singleton.1 ht', hye1]
    · intro t _
      by_contra hlt
      rw [not_le] at hlt
      have htL : t ∈ L := by
        rw [hL, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hlt⟩
      rw [hLempty] at htL
      exact Finset.notMem_empty t htL
    · intro he'
      rcases Finset.mem_insert.1 he' with h' | h'
      · exact he2s h'
      · exact he12 (Finset.mem_singleton.1 h').symm

theorem window_iff (y : Fin 7 → ℕ) :
    Cy y ↔ ∀ v : ℕ, (univ.filter (fun t => y t ≤ v)).card ≠ 2 :=
  ⟨cy_to y, cy_of y⟩

/-! ### Negated window condition as a condition on consecutive strict threshold counts -/

theorem not_cy_iff (y : Fin 7 → ℕ) :
    ¬ Cy y ↔ ∀ v : ℕ, ¬ ((univ.filter (fun t => y t < v)).card ≤ 1 ∧
      3 ≤ (univ.filter (fun t => y t < v + 1)).card) := by
  rw [window_iff, not_forall]
  simp only [ne_eq, not_not]
  constructor
  · rintro ⟨w, hw⟩ v ⟨h1, h3⟩
    rcases Nat.lt_or_ge w v with h | h
    · have hsub : univ.filter (fun t => y t ≤ w) ⊆ univ.filter (fun t => y t < v) := by
        intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        omega
      have := Finset.card_le_card hsub
      omega
    · have hsub : univ.filter (fun t => y t < v + 1) ⊆ univ.filter (fun t => y t ≤ w) := by
        intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        omega
      have := Finset.card_le_card hsub
      omega
  · intro h
    by_contra hne
    simp only [not_exists] at hne
    have key : ∀ v, (univ.filter (fun t => y t < v)).card ≤ 1 := by
      intro v
      induction v with
      | zero => simp
      | succ v ih =>
        have h1 := h v
        have h2 := hne v
        have e : univ.filter (fun t => y t < v + 1) = univ.filter (fun t => y t ≤ v) := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        rw [e] at h1 ⊢
        by_contra hc
        exact h1 ⟨ih, by omega⟩
    have hall : univ.filter (fun t => y t < univ.sup y + 1) = univ := by
      apply Finset.filter_true_of_mem
      intro t _
      have := Finset.le_sup (f := y) (Finset.mem_univ t)
      omega
    have := key (univ.sup y + 1)
    rw [hall] at this
    simp at this

/-! ### Strict threshold sets -/

/-- Entry `k` of a set of positions (`false` past the end). -/
def fget (f : Fin 10 → Bool) (k : ℕ) : Bool := if h : k < 10 then f ⟨k, h⟩ else false

/-- Number of positions of window `i` lying in the set `f`. -/
def cntW (f : Fin 10 → Bool) (i : ℕ) : ℕ :=
  (univ.filter (fun t : Fin 7 => fget f (i + t) = true)).card

/-- Two consecutive strict threshold sets: no window goes from at most one position to at least
three positions. -/
def Comp (S T : Fin 10 → Bool) : Prop := ∀ i < (4 : ℕ), ¬ (cntW S i ≤ 1 ∧ 3 ≤ cntW T i)

instance decComp (S T : Fin 10 → Bool) : Decidable (Comp S T) := by
  unfold Comp
  infer_instance

/-- The positions where `x` is below `v`. -/
def Lt {n : ℕ} (x : Fin 10 → Fin (n + 1)) (v : ℕ) : Fin 10 → Bool :=
  fun p => decide ((x p : ℕ) < v)

theorem get_le {n : ℕ} (x : Fin 10 → Fin (n + 1)) (k : ℕ) : OMA.S_oeis_a250064.get x k ≤ n := by
  unfold OMA.S_oeis_a250064.get
  split_ifs
  · have := (x ⟨k, by assumption⟩).isLt
    omega
  · omega

theorem cnt_univ : ∀ i < (4 : ℕ), cntW (fun _ => true) i = 7 := by
  decide

theorem good_iff {n : ℕ} (x : Fin 10 → Fin (n + 1)) :
    good x = true ↔ ∀ v ≤ n, Comp (Lt x v) (Lt x (v + 1)) := by
  have step1 : good x = true ↔
      ∀ i < (4 : ℕ), ¬ Cy (fun t : Fin 7 => OMA.S_oeis_a250064.get x (i + t)) := by
    unfold good
    rw [decide_eq_true_iff]
    refine forall_congr' fun i => imp_congr_right fun _ => not_congr ?_
    constructor
    · rintro ⟨S, hS, v, _, h1, h2, h3, h4⟩
      exact ⟨S, hS, v, h1, h2, h3, h4⟩
    · rintro ⟨S, hS, v, h1, ⟨t, ht, htv⟩, h3, h4⟩
      refine ⟨S, hS, v, ?_, h1, ⟨t, ht, htv⟩, h3, h4⟩
      rw [← htv]
      exact Nat.lt_succ_of_le (get_le x _)
  have step2 : ∀ i < (4 : ℕ), ∀ v : ℕ,
      (univ.filter (fun t : Fin 7 => OMA.S_oeis_a250064.get x (i + t) < v)).card = cntW (Lt x v) i := by
    intro i hi v
    unfold cntW
    congr 1
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have ht : i + (t : ℕ) < 10 := by have := t.isLt; omega
    unfold OMA.S_oeis_a250064.get fget Lt
    rw [dif_pos ht, dif_pos ht, decide_eq_true_iff]
  have hfull : ∀ w, n < w → Lt x w = fun _ => true := by
    intro w hw
    funext p
    unfold Lt
    have := (x p).isLt
    simp only [decide_eq_true_iff]
    omega
  rw [step1]
  constructor
  · intro h v _ i hi
    have := (not_cy_iff _).1 (h i hi) v
    simp only [step2 i hi v, step2 i hi (v + 1)] at this
    exact this
  · intro h i hi
    rw [not_cy_iff]
    intro v
    simp only [step2 i hi v, step2 i hi (v + 1)]
    by_cases hv : v ≤ n
    · exact h v hv i hi
    · rw [hfull v (by omega), cnt_univ i hi]
      omega

/-! ### Chains of strict threshold sets -/

/-- Arrays with entries in `0..n` whose consecutive strict threshold sets are compatible, with
`Lt x n ⊆ T` and `Lt x n` compatible with `T`. -/
noncomputable def M (n : ℕ) (T : Fin 10 → Bool) : ℕ := by
  classical
  exact ((univ : Finset (Fin 10 → Fin (n + 1))).filter
    (fun x => (∀ p, Lt x n p = true → T p = true) ∧ (∀ v < n, Comp (Lt x v) (Lt x (v + 1))) ∧
      Comp (Lt x n) T)).card

theorem Lt_zero {n : ℕ} (x : Fin 10 → Fin (n + 1)) : Lt x 0 = fun _ => false := by
  funext p
  unfold Lt
  simp

theorem M_zero (T : Fin 10 → Bool) : M 0 T = if Comp (fun _ => false) T then 1 else 0 := by
  classical
  unfold M
  split_ifs with h
  · rw [Finset.filter_true_of_mem]
    · simp
    · intro x _
      refine ⟨fun p hp => ?_, fun v hv => absurd hv (Nat.not_lt_zero _), ?_⟩
      · rw [Lt_zero] at hp
        exact absurd hp (by simp)
      · rw [Lt_zero]
        exact h
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ hx
    apply h
    rw [← Lt_zero x]
    exact hx.2.2

/-- Restriction of an array with entries in `0..n+1` to entries in `0..n`. -/
def lower {n : ℕ} (x : Fin 10 → Fin (n + 2)) : Fin 10 → Fin (n + 1) :=
  fun p => ⟨min (x p : ℕ) n, by omega⟩

/-- Extension of an array with entries in `0..n` by the top value `n + 1` outside `S`. -/
def raise {n : ℕ} (S : Fin 10 → Bool) (x : Fin 10 → Fin (n + 1)) : Fin 10 → Fin (n + 2) :=
  fun p => if S p = true then ⟨x p, by omega⟩ else ⟨n + 1, by omega⟩

theorem Lt_lower {n : ℕ} (x : Fin 10 → Fin (n + 2)) (v : ℕ) (hv : v ≤ n) :
    Lt (lower x) v = Lt x v := by
  funext p
  show decide (min (x p : ℕ) n < v) = decide ((x p : ℕ) < v)
  rw [decide_eq_decide]
  constructor <;> intro h <;> omega

theorem raise_val {n : ℕ} (S : Fin 10 → Bool) (x : Fin 10 → Fin (n + 1)) (p : Fin 10) :
    ((raise S x p : Fin (n + 2)) : ℕ) = if S p = true then (x p : ℕ) else n + 1 := by
  unfold raise
  split_ifs <;> rfl

theorem M_succ (n : ℕ) (T : Fin 10 → Bool) :
    M (n + 1) T = ∑ S : Fin 10 → Bool,
      if Comp S T ∧ (∀ p, S p = true → T p = true) then M n S else 0 := by
  classical
  unfold M
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x => Lt x (n + 1)) (t := univ)
    (fun x _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.filter_filter]
  split_ifs with hS
  · apply Finset.card_bij' (fun x _ => lower x) (fun x _ => raise S x)
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      obtain ⟨⟨_, h2, _⟩, h3⟩ := hx
      refine ⟨fun p hp => ?_, fun v hv => ?_, ?_⟩
      · rw [Lt_lower x n le_rfl] at hp
        rw [← h3]
        have hp' : (x p : ℕ) < n := of_decide_eq_true hp
        exact decide_eq_true (by omega)
      · rw [Lt_lower x v (by omega), Lt_lower x (v + 1) (by omega)]
        exact h2 v (by omega)
      · rw [Lt_lower x n le_rfl, ← h3]
        exact h2 n (by omega)
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      obtain ⟨h1, h2, h3⟩ := hx
      have hTS : Lt (raise S x) (n + 1) = S := by
        funext p
        show decide (((raise S x p : Fin (n + 2)) : ℕ) < n + 1) = S p
        rw [raise_val]
        by_cases hp : S p = true
        · rw [if_pos hp, hp]
          have := (x p).isLt
          exact decide_eq_true (by omega)
        · rw [if_neg hp]
          simp only [Bool.not_eq_true] at hp
          rw [hp]
          exact decide_eq_false (by omega)
      have hlow : ∀ v ≤ n, Lt (raise S x) v = Lt x v := by
        intro v hv
        funext p
        show decide (((raise S x p : Fin (n + 2)) : ℕ) < v) = decide ((x p : ℕ) < v)
        rw [raise_val]
        split_ifs with hp
        · rfl
        · have hxp : ¬ (x p : ℕ) < n := fun h => hp (h1 p (decide_eq_true h))
          rw [decide_eq_decide]
          omega
      refine ⟨⟨?_, fun v hv => ?_, ?_⟩, hTS⟩
      · rw [hTS]
        exact hS.2
      · rcases Nat.lt_or_ge v n with hv' | hv'
        · rw [hlow v (by omega), hlow (v + 1) (by omega)]
          exact h2 v hv'
        · obtain rfl : v = n := by omega
          rw [hlow v le_rfl, hTS]
          exact h3
      · rw [hTS]
        exact hS.1
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      obtain ⟨_, h3⟩ := hx
      funext p
      apply Fin.ext
      rw [raise_val]
      have hiff : S p = true ↔ (x p : ℕ) < n + 1 := by
        rw [← h3]
        exact decide_eq_true_iff
      split_ifs with hp
      · show min (x p : ℕ) n = x p
        have := hiff.1 hp
        omega
      · have : ¬ (x p : ℕ) < n + 1 := fun h => hp (hiff.2 h)
        have := (x p).isLt
        omega
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      obtain ⟨h1, _⟩ := hx
      funext p
      apply Fin.ext
      show min ((raise S x p : Fin (n + 2)) : ℕ) n = x p
      rw [raise_val]
      split_ifs with hp
      · have := (x p).isLt
        omega
      · have hxp : ¬ (x p : ℕ) < n := fun h => hp (h1 p (decide_eq_true h))
        have := (x p).isLt
        omega
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _
    rintro ⟨⟨h1, _, h3⟩, h4⟩
    apply hS
    rw [← h4]
    exact ⟨h3, h1⟩

/-! ### Codes -/

/-- The set of positions with code `u`: position `p` is in it iff bit `p` of `u` is set. -/
def row (u : Fin 1024) : Fin 10 → Bool := fun p => Nat.testBit u.val p.val

/-- The code of a set of positions. -/
def code (f : Fin 10 → Bool) : ℕ := ∑ p : Fin 10, if f p = true then 2 ^ p.val else 0

theorem code_row : ∀ u : Fin 1024, code (row u) = u.val := by
  decide +kernel

theorem row_injective : Function.Injective row := by
  intro a b h
  apply Fin.ext
  rw [← code_row a, ← code_row b, h]

theorem row_bijective : Function.Bijective row := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨row_injective, by simp⟩

/-- Number of set bits among the low 10 bits. -/
def pcb (m : ℕ) : ℕ :=
  m % 2 + m / 2 % 2 + m / 4 % 2 + m / 8 % 2 + m / 16 % 2 + m / 32 % 2 + m / 64 % 2 + m / 128 % 2 + m / 256 % 2 + m / 512 % 2

theorem cnt_row : ∀ u : Fin 1024, cntW (row u) 0 = pcb (u.val &&& 127) ∧
    cntW (row u) 1 = pcb (u.val &&& 254) ∧
    cntW (row u) 2 = pcb (u.val &&& 508) ∧
    cntW (row u) 3 = pcb (u.val &&& 1016) := by
  decide +kernel

/-- `Comp` on codes. -/
def compc (s t : ℕ) : Bool :=
  decide (¬ (pcb (s &&& 127) ≤ 1 ∧ 3 ≤ pcb (t &&& 127)) ∧
    ¬ (pcb (s &&& 254) ≤ 1 ∧ 3 ≤ pcb (t &&& 254)) ∧
    ¬ (pcb (s &&& 508) ≤ 1 ∧ 3 ≤ pcb (t &&& 508)) ∧
    ¬ (pcb (s &&& 1016) ≤ 1 ∧ 3 ≤ pcb (t &&& 1016)))

theorem forall_lt_nw (P : ℕ → Prop) : (∀ i < (4 : ℕ), P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := by
  constructor
  · intro h
    exact ⟨h 0 (by norm_num), h 1 (by norm_num), h 2 (by norm_num), h 3 (by norm_num)⟩
  · rintro ⟨h0, h1, h2, h3⟩ i hi
    interval_cases i <;> assumption

theorem compc_iff (s t : Fin 1024) : Comp (row s) (row t) ↔ compc s.val t.val = true := by
  obtain ⟨a0, a1, a2, a3⟩ := cnt_row s
  obtain ⟨b0, b1, b2, b3⟩ := cnt_row t
  unfold Comp compc
  refine (forall_lt_nw _).trans ?_
  rw [decide_eq_true_iff, a0, a1, a2, a3, b0, b1, b2, b3]

theorem sub_iff (w u : Fin 1024) : (∀ p, row w p = true → row u p = true) ↔
    (w.val &&& u.val == w.val) = true := by
  rw [beq_iff_eq]
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_land]
    by_cases hi : i < 10
    · have := h ⟨i, hi⟩
      unfold row at this
      cases hw : w.val.testBit i <;> simp_all
    · have hw : w.val.testBit i = false := by
        apply Nat.testBit_eq_false_of_lt
        have h1 : (1024 : ℕ) ≤ 2 ^ i := by
          calc (1024 : ℕ) = 2 ^ 10 := by norm_num
            _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
        have := w.isLt
        omega
      simp [hw]
  · intro h p hp
    unfold row at hp ⊢
    rw [← h, Nat.testBit_land] at hp
    simp only [Bool.and_eq_true] at hp
    exact hp.2

/-- The codes of the subsets of the set with code `u`. -/
def subs (u : Fin 1024) : Finset (Fin 1024) :=
  univ.filter (fun w : Fin 1024 => (w.val &&& u.val == w.val) = true)

/-- The chain recursion on codes. -/
def G : ℕ → Fin 1024 → ℕ
  | 0, u => if compc 0 u.val = true then 1 else 0
  | n + 1, u => ∑ w ∈ subs u, if compc w.val u.val = true then G n w else 0

theorem row_zero : row 0 = fun _ => false := by
  funext p
  simp [row]

theorem M_eq_G (n : ℕ) : ∀ u : Fin 1024, M n (row u) = G n u := by
  induction n with
  | zero =>
    intro u
    rw [M_zero, ← row_zero, G]
    exact if_congr (compc_iff 0 u) rfl rfl
  | succ n ih =>
    intro u
    rw [M_succ, ← row_bijective.sum_comp]
    simp only [G, subs]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [ih w]
    by_cases h1 : (w.val &&& u.val == w.val) = true
    · rw [if_pos h1]
      exact if_congr ((and_iff_left ((sub_iff w u).2 h1)).trans (compc_iff w u)) rfl rfl
    · rw [if_neg h1, if_neg (fun h => h1 ((sub_iff w u).1 h.2))]

theorem row_full : ∀ p, row 1023 p = true := by
  decide

theorem a_eq_G (n : ℕ) : a n = (G n 1023 : ℤ) := by
  classical
  have h1 : (univ.filter (fun x : Fin 10 → Fin (n + 1) => good x)) =
      univ.filter (fun x => (∀ p, Lt x n p = true → row 1023 p = true) ∧
        (∀ v < n, Comp (Lt x v) (Lt x (v + 1))) ∧ Comp (Lt x n) (row 1023)) := by
    apply Finset.filter_congr
    intro x _
    rw [good_iff]
    have hr : row 1023 = fun _ => true := funext row_full
    have hn : Lt x (n + 1) = row 1023 := by
      rw [hr]
      funext p
      unfold Lt
      have := (x p).isLt
      simp only [decide_eq_true_iff]
      omega
    constructor
    · intro h
      refine ⟨fun p _ => row_full p, fun v hv => h v (by omega), ?_⟩
      rw [← hn]
      exact h n le_rfl
    · rintro ⟨_, h2, h3⟩ v hv
      rcases Nat.lt_or_ge v n with h | h
      · exact h2 v h
      · obtain rfl : v = n := by omega
        rw [hn]
        exact h3
  unfold a
  rw [h1, ← M_eq_G]
  unfold M
  congr 2

/-! ### The recurrence -/

theorem G_succ (n : ℕ) (u : Fin 1024) :
    G (n + 1) u = ∑ w ∈ subs u, if compc w.val u.val = true then G n w else 0 :=
  rfl

/-! ### Certified tables of `G` -/

/-- Entry `w` of a packed table with 36-bit slots. -/
def tb (b T w : ℕ) : ℕ := (T >>> (b * w)) % 2 ^ b

/-- Slot width of the packed tables: entry `w` of table `n` occupies bits `W n * w` to `W n * (w+1)`. -/
def W : ℕ → ℕ
  | 0 => 1
  | 1 => 5
  | 2 => 12
  | 3 => 18
  | 4 => 21
  | 5 => 24
  | 6 => 27
  | 7 => 29
  | 8 => 31
  | 9 => 32
  | 10 => 34
  | 11 => 35
  | _ => 0

/-- The tables of `G n` (`n ≤ 11`), packed with `W n`-bit slots. -/
def tabT : ℕ → ℕ
  | 0 => 0x7F0000000000000000000000000000003F0000000000000017000000170017177F0000000000000000000000000000000F0000000000000007000000070007077F0000000000000003000000030003033F0000000100010117000101170117177F
  | 1 => 0xABDEA7A9467A946518C37A946518C3518C330C637A946518C3518C330C63518C330C6330C6318CC37A946518C3518C330C63518C330C6330C6318CC3518C330C6330C6318CC330C6318CC318CC3618C37BD4A528C6528C631863528C6318633186318C63528C6318633186318C633186318C6318C63298C3528C6318633186318C633186318C6318C63298C33186318C6318C63298C318C63298C364208821047A9EA519465194630CC35194630CC330CC3184635194630CC330CC31846330CC3184631846318CC35194630CC330CC31846330CC3184631846318CC330CC3184631846318CC31846318CC331A08821045294A318C6318C618C63318C618C6318C6318C63318C618C6318C6318C6318C6318C63318C832104318C618C6318C6318C6318C6318C63318C83210418C6318C63318C832104318C83210432104410827A9467A946518C3518C3518C3518C330C6130C63518C3518C330C6130C6330C6130C631842118CC3518C3518C330C6130C6330C6130C631842118CC330C6130C631842118CC31842118CC318CC382104528C6528C63186331863318633186318C2118C63318633186318C2118C6318C2118C6318C6332104318633186318C2118C6318C2118C6318C633210418C2118C6318C633210418C63321043210441082519465194630CC330CC330CC330CC3184611846330CC330CC3184611846318461184631846318D0430CC330CC3184611846318461184631846318D0418461184631846318D041846318D0418D0441082318C6318C618C6318C6318C6318C6318C6318C6418C6318C6318C6318C6418C6318C6418C641908218C6318C6318C6318C6418C6318C6418C641908218C6318C6418C641908218C64190821908220841
  | 2 => 0xFBE6986C02C26E42D62EE12663928B2A31052B811111D06363928B2A31052B811111D06328D0FF10B05B11506106503363928B2A31052B811111D06328D0FF10B05B11506106503328D0FF10B05B11506106503311206006403306703505101B63928B2A31052B811111D06328D0FF10B05B11506106503328D0FF10B05B11506106503311206006403306703505101B28D0FF10B05B11506106503311206006403306703505101B11206006403306703505101B06C03805701D08702D02D00F6E43812D61722EA17E1260962B816711108D11A0930630332B816711108D11A09306303311509206103306303503501B2B816711108D11A09306303311509206103306303503501B11509206103306303503501B06703803801D04D02D02D00F2B816711108D11A09306303311509206103306303503501B11509206103306303503501B06703803801D04D02D02D00F11509206103306303503501B06703803801D04D02D02D00F06703803801D04D02D02D00F08705105101B05101B01B0096C02CC3811722D612617E0962A311116708D1110690930332A311116708D11106909303310B06709203306102103501B2A311116708D11106909303310B06709203306102103501B10B06709203306102103501B06402203801D03801D02D00F2A311116708D11106909303310B06709203306102103501B10B06709203306102103501B06402203801D03801D02D00F10B06709203306102103501B06402203801D03801D02D00F06402203801D03801D02D00F05702D05101B05101B01B0092EE17E17E0C612609609604E11D09309304E06303303301B11D09309304E06303303301B06503503501D03501D01D00F11D09309304E06303303301B06503503501D03501D01D00F06503503501D03501D01D00F05102D02D01B02D01B01B00911D09309304E06303303301B06503503501D03501D01D00F06503503501D03501D01D00F05102D02D01B02D01B01B00906503503501D03501D01D00F05102D02D01B02D01B01B00905102D02D01B02D01B01B00902D01B01B00901B0090090036982B52CC11E38117217E09628B10211106616708D09303328B10211106616708D0930330FF05E06702109203303501B28B10211106616708D0930330FF05E06702109203303501B0FF05E06702109203303501B06001D02201103801D02D00F28B10211106616708D0930330FF05E06702109203303501B0FF05E06702109203303501B06001D02201103801D02D00F0FF05E06702109203303501B06001D02201103801D02D00F06001D02201103801D02D00F03801D02D00F05101B01B0092D617212609617E0C609604E11108D06903609304E03301B11108D06903609304E03301B06103302101103501D01D00F11108D06903609304E03301B06103302101103501D01D00F06103302101103501D01D00F03501D01D00F02D01B01B00911108D06903609304E03301B06103302101103501D01D00F06103302101103501D01D00F03501D01D00F02D01B01B00906103302101103501D01D00F03501D01D00F02D01B01B00903501D01D00F02D01B01B00902D01B01B00901B0090090032C211E1720961720960C604E10506608D03608D03604E01B10506608D03608D03604E01B05B02103301103301101D00F10506608D03608D03604E01B05B02103301103301101D00F05B02103301103301101D00F03301101D00F01D00F01B00910506608D03608D03604E01B05B02103301103301101D00F05B02103301103301101D00F03301101D00F01D00F01B00905B02103301103301101D00F03301101D00F01D00F01B00903301101D00F01D00F01B00901D00F01B00901B00900900312609609604E09604E04E02A06303303301B03301B01B00F06303303301B03301B01B00F03301B01B00F01B00F00F00906303303301B03301B01B00F03301B01B00F01B00F00F00903301B01B00F01B00F00F00901B00F00F00900F00900900306303303301B03301B01B00F03301B01B00F01B00F00F00903301B01B00F01B00F00F00901B00F00F00900F00900900303301B01B00F01B00F00F00901B00F00F00900F00900900301B00F00F00900F00900900300F009009003009003003001
  | 3 => 0x80F589A69276582E30280FC2F540C2000DC824B402B380B2340C990B6900D140363C038A24B402B380B2340C990B6900D140363C038A0ACB00C590339803580355C038A00EC0013E24B402B380B2340C990B6900D140363C038A0ACB00C590339803580355C038A00EC0013E0ACB00C590339803580355C038A00EC0013E034E0038200EBC014000F48015000720007224B402B380B2340C990B6900D140363C038A0ACB00C590339803580355C038A00EC0013E0ACB00C590339803580355C038A00EC0013E034E0038200EBC014000F4801500072000720ACB00C590339803580355C038A00EC0013E034E0038200EBC014000F480150007200072034E0038200EBC014000F480150007200072010080162007A0007A00A8000A8002A0002A280FC370E0BDE010500C1B010C0037B004C80B6900FE0034A4048F0361804BF00E70013E0B6900FE0034A4048F0361804BF00E70013E0355C04B800E50014000EA801500054000720B6900FE0034A4048F0361804BF00E70013E0355C04B800E50014000EA801500054000720355C04B800E50014000EA8015000540007200F48016200588007A006F800A8002A0002A0B6900FE0034A4048F0361804BF00E70013E0355C04B800E50014000EA801500054000720355C04B800E50014000EA8015000540007200F48016200588007A006F800A8002A0002A0355C04B800E50014000EA8015000540007200F48016200588007A006F800A8002A0002A00F48016200588007A006F800A8002A0002A00A800100004000040004000040001000010276582F370DC3810500BDE00E000430004C80B2340D2C03F80048F034A403C9012FC013E0B2340D2C03F80048F034A403C9012FC013E0339803BB012E0014000E5000F80054000720B2340D2C03F80048F034A403C9012FC013E0339803BB012E0014000E5000F80054000720339803BB012E0014000E5000F800540007200EBC010000588007A00588007A002A0002A0B2340D2C03F80048F034A403C9012FC013E0339803BB012E0014000E5000F80054000720339803BB012E0014000E5000F800540007200EBC010000588007A00588007A002A0002A0339803BB012E0014000E5000F800540007200EBC010000588007A00588007A002A0002A00EBC010000588007A00588007A002A0002A007A000A80040000400040000400010000100C20010C00430005DC037B004D40135001B00363C04BF012FC01B000E7001440051000720363C04BF012FC01B000E70014400510007200EC0015000540007A00540007A001E8002A0363C04BF012FC01B000E70014400510007200EC0015000540007A00540007A001E8002A00EC0015000540007A00540007A001E8002A0072000A8002A00040002A000400010000100363C04BF012FC01B000E70014400510007200EC0015000540007A00540007A001E8002A00EC0015000540007A00540007A001E8002A0072000A8002A00040002A0004000100001000EC0015000540007A00540007A001E8002A0072000A8002A00040002A000400010000100072000A8002A00040002A00040001000010002A00040001000010001000010000400004269A42DD60BCDC0DBC0DC3810500430004C80ACE00C8C034B003AE03F80048F012FC013E0ACE00C8C034B003AE03F80048F012FC013E03164037000EEC00F2012E001400054000720ACE00C8C034B003AE03F80048F012FC013E03164037000EEC00F2012E0014000540007203164037000EEC00F2012E0014000540007200E0800DE00400005600588007A002A0002A0ACE00C8C034B003AE03F80048F012FC013E03164037000EEC00F2012E0014000540007203164037000EEC00F2012E0014000540007200E0800DE00400005600588007A002A0002A03164037000EEC00F2012E0014000540007200E0800DE00400005600588007A002A0002A00E0800DE00400005600588007A002A0002A00588007A002A0002A0040000400010000100BD5010500380004D40430005DC0135001B003450048F00F240150012FC01B000510007203450048F00F240150012FC01B000510007200E280140003E0005600540007A001E8002A03450048F00F240150012FC01B000510007200E280140003E0005600540007A001E8002A00E280140003E0005600540007A001E8002A00540007A001E8002A002A0004000100001003450048F00F240150012FC01B000510007200E280140003E0005600540007A001E8002A00E280140003E0005600540007A001E8002A00540007A001E8002A002A0004000100001000E280140003E0005600540007A001E8002A00540007A001E8002A002A0004000100001000540007A001E8002A002A00040001000010002A000400010000100010000100004000040B8C00DBC0414004D40414004D40177001B00326403AE0123C01500123C0150006C000720326403AE0123C01500123C0150006C0007200D6000F2005000056005000056001E8002A0326403AE0123C01500123C0150006C0007200D6000F2005000056005000056001E8002A00D6000F2005000056005000056001E8002A005000056001E8002A001E8002A0010000100326403AE0123C01500123C0150006C0007200D6000F2005000056005000056001E8002A00D6000F2005000056005000056001E8002A005000056001E8002A001E8002A00100001000D6000F2005000056005000056001E8002A005000056001E8002A001E8002A001000010005000056001E8002A001E8002A001000010001E8002A0010000100010000100004000040372004C80132001B00132001B0006C0009C00E28013E004F80072004F80072001C8002A00E28013E004F80072004F80072001C8002A004F80072001C8002A001C8002A000A8001000E28013E004F80072004F80072001C8002A004F80072001C8002A001C8002A000A80010004F80072001C8002A001C8002A000A80010001C8002A000A80010000A8001000040000400E28013E004F80072004F80072001C8002A004F80072001C8002A001C8002A000A80010004F80072001C8002A001C8002A000A80010001C8002A000A80010000A80010000400004004F80072001C8002A001C8002A000A80010001C8002A000A80010000A80010000400004001C8002A000A80010000A80010000400004000A80010000400004000400004000100001
  | 4 => 0xDBBB41989F0CFDE217B1834AF7860D0031588057A83112D05A0E82E30A051F90BC6E01527C0AE5A0122A3112D05A0E82E30A051F90BC6E01527C0AE5A0122A0B40F0143480A7EA0117802B3380495002614004CE3112D05A0E82E30A051F90BC6E01527C0AE5A0122A0B40F0143480A7EA0117802B3380495002614004CE0B40F0143480A7EA0117802B3380495002614004CE02ADF0048C80262A004D8009E200145000CE40014A3112D05A0E82E30A051F90BC6E01527C0AE5A0122A0B40F0143480A7EA0117802B3380495002614004CE0B40F0143480A7EA0117802B3380495002614004CE02ADF0048C80262A004D8009E200145000CE40014A0B40F0143480A7EA0117802B3380495002614004CE02ADF0048C80262A004D8009E200145000CE40014A02ADF0048C80262A004D8009E200145000CE40014A00A5000154000DAC0015E00465000708003840005A34AF786D20830AD0064980C5B6019B800B250016F80BC6E0189D80AADC0162902BAD005BD40255C004CE0BC6E0189D80AADC0162902BAD005BD40255C004CE02B33805B6002538004D80098500145000A280014A0BC6E0189D80AADC0162902BAD005BD40255C004CE02B33805B6002538004D80098500145000A280014A02B33805B6002538004D80098500145000A280014A009E200154000AA00015E0032F000708003840005A0BC6E0189D80AADC0162902BAD005BD40255C004CE02B33805B6002538004D80098500145000A280014A02B33805B6002538004D80098500145000A280014A009E200154000AA00015E0032F000708003840005A02B33805B6002538004D80098500145000A280014A009E200154000AA00015E0032F000708003840005A009E200154000AA00015E0032F000708003840005A004650009C4004E20007D001388001F4000FA0001933F788611E436904064980C2B40167200CDC0016F80B8C28156000C4EC0162902AB7004D7C02DEA004CE0B8C28156000C4EC0162902AB7004D7C02DEA004CE029FA804C9402DB0004D80094E00104000A280014A0B8C28156000C4EC0162902AB7004D7C02DEA004CE029FA804C9402DB0004D80094E00104000A280014A029FA804C9402DB0004D80094E00104000A280014A0098A8010B800AA00015E002A8000578003840005A0B8C28156000C4EC0162902AB7004D7C02DEA004CE029FA804C9402DB0004D80094E00104000A280014A029FA804C9402DB0004D80094E00104000A280014A0098A8010B800AA00015E002A8000578003840005A029FA804C9402DB0004D80094E00104000A280014A0098A8010B800AA00015E002A8000578003840005A0098A8010B800AA00015E002A8000578003840005A0036B000708004E20007D001388001F4000FA000190C562019B800CDC001B0402C94005D3002E980061802B96805BD402DEA00618009570013B0009D80014A02B96805BD402DEA00618009570013B0009D80014A0098500145000A280015E0028A000578002BC0005A02B96805BD402DEA00618009570013B0009D80014A0098500145000A280015E0028A000578002BC0005A0098500145000A280015E0028A000578002BC0005A00339000708003840007D000E10001F4000FA0001902B96805BD402DEA00618009570013B0009D80014A0098500145000A280015E0028A000578002BC0005A0098500145000A280015E0028A000578002BC0005A00339000708003840007D000E10001F4000FA000190098500145000A280015E0028A000578002BC0005A00339000708003840007D000E10001F4000FA0001900339000708003840007D000E10001F4000FA00019000E10001F4000FA000190003E80006400032000053313E05E9D0308F2058640DA410192600CDC0016F80B41D0148180AB00012E40313B0058A402DEA004CE0B41D0148180AB00012E40313B0058A402DEA004CE028690047780264A003F200B6C00136000A280014A0B41D0148180AB00012E40313B0058A402DEA004CE028690047780264A003F200B6C00136000A280014A028690047780264A003F200B6C00136000A280014A00919000ED80085C0010E002A8000578003840005A0B41D0148180AB00012E40313B0058A402DEA004CE028690047780264A003F200B6C00136000A280014A028690047780264A003F200B6C00136000A280014A00919000ED80085C0010E002A8000578003840005A028690047780264A003F200B6C00136000A280014A00919000ED80085C0010E002A8000578003840005A00919000ED80085C0010E002A8000578003840005A002A8000578003840005A001388001F4000FA000190C1A00192600B3900174C03370006C1002E980061802A4F8058A4026BE0050A00B7A801860009D80014A02A4F8058A4026BE0050A00B7A801860009D80014A0092A001360008200010E0028A000578002BC0005A02A4F8058A4026BE0050A00B7A801860009D80014A0092A001360008200010E0028A000578002BC0005A0092A001360008200010E0028A000578002BC0005A0028A000578002BC0005A000E10001F4000FA0001902A4F8058A4026BE0050A00B7A801860009D80014A0092A001360008200010E0028A000578002BC0005A0092A001360008200010E0028A000578002BC0005A0028A000578002BC0005A000E10001F4000FA000190092A001360008200010E0028A000578002BC0005A0028A000578002BC0005A000E10001F4000FA000190028A000578002BC0005A000E10001F4000FA00019000E10001F4000FA000190003E80006400032000050BD8C0161900C9300174C0324C005D300360800618028FC804B9002C520050A00B1480142800C300014A028FC804B9002C520050A00B1480142800C300014A008BC000FC8009B00010E0026C000438002BC0005A028FC804B9002C520050A00B1480142800C300014A008BC000FC8009B00010E0026C000438002BC0005A008BC000FC8009B00010E0026C000438002BC0005A0026C000438002BC0005A000AF000168000FA00019028FC804B9002C520050A00B1480142800C300014A008BC000FC8009B00010E0026C000438002BC0005A008BC000FC8009B00010E0026C000438002BC0005A0026C000438002BC0005A000AF000168000FA00019008BC000FC8009B00010E0026C000438002BC0005A0026C000438002BC0005A000AF000168000FA000190026C000438002BC0005A000AF000168000FA00019000AF000168000FA000190003E800064000320000502BD4005BE002DF00061800B7C00186000C30001A4009150013380099C0014A00267000528002940005A009150013380099C0014A00267000528002940005A00267000528002940005A000A5000168000B400019009150013380099C0014A00267000528002940005A00267000528002940005A000A5000168000B40001900267000528002940005A000A5000168000B400019000A5000168000B4000190002D0000640003200005009150013380099C0014A00267000528002940005A00267000528002940005A000A5000168000B40001900267000528002940005A000A5000168000B400019000A5000168000B4000190002D000064000320000500267000528002940005A000A5000168000B400019000A5000168000B4000190002D0000640003200005000A5000168000B4000190002D00006400032000050002D00006400032000050000C8000140000A00001
  | 5 => 0xDD21AB29F1D82A93D707EE722B140C0814FE083622017E9E289E97079E5A07C98F016B2D07EAF8017550017ECB004245289E97079E5A07C98F016B2D07EAF8017550017ECB004245079FC601678B0173A6004067017CE7004319004573000E01289E97079E5A07C98F016B2D07EAF8017550017ECB004245079FC601678B0173A6004067017CE7004319004573000E01079FC601678B0173A6004067017CE7004319004573000E01017A620042B10045B0000E1F0047F9000EBF0011EE0002FD289E97079E5A07C98F016B2D07EAF8017550017ECB004245079FC601678B0173A6004067017CE7004319004573000E01079FC601678B0173A6004067017CE7004319004573000E01017A620042B10045B0000E1F0047F9000EBF0011EE0002FD079FC601678B0173A6004067017CE7004319004573000E01017A620042B10045B0000E1F0047F9000EBF0011EE0002FD017A620042B10045B0000E1F0047F9000EBF0011EE0002FD004AB5000F550012DE0003250017340003DE0003DE0000A52B140C08ED6D08237A01AE22083DA601B69201865A00504607EAF801A6DA01795B004E0F01806C00507F00444F000E0107EAF801A6DA01795B004E0F01806C00507F00444F000E01017CE7005026004433000E1F0045A5000EBF000EBF0002FD07EAF801A6DA01795B004E0F01806C00507F00444F000E01017CE7005026004433000E1F0045A5000EBF000EBF0002FD017CE7005026004433000E1F0045A5000EBF000EBF0002FD0047F9000F55000F550003250011CB0003DE0003DE0000A507EAF801A6DA01795B004E0F01806C00507F00444F000E01017CE7005026004433000E1F0045A5000EBF000EBF0002FD017CE7005026004433000E1F0045A5000EBF000EBF0002FD0047F9000F55000F550003250011CB0003DE0003DE0000A5017CE7005026004433000E1F0045A5000EBF000EBF0002FD0047F9000F55000F550003250011CB0003DE0003DE0000A50047F9000F55000F550003250011CB0003DE0003DE0000A50017340005100005100000D80005100000D80000D80000242A93D70820C308ED6D01AE2208237A01891E01B69200504607C98F01799A01A6DA004E0F01795B00464A00507F000E0107C98F01799A01A6DA004E0F01795B00464A00507F000E010173A6004598005026000E1F004433000C5D000EBF0002FD07C98F01799A01A6DA004E0F01795B00464A00507F000E010173A6004598005026000E1F004433000C5D000EBF0002FD0173A6004598005026000E1F004433000C5D000EBF0002FD0045B0000CAD000F55000325000F550003250003DE0000A507C98F01799A01A6DA004E0F01795B00464A00507F000E010173A6004598005026000E1F004433000C5D000EBF0002FD0173A6004598005026000E1F004433000C5D000EBF0002FD0045B0000CAD000F55000325000F550003250003DE0000A50173A6004598005026000E1F004433000C5D000EBF0002FD0045B0000CAD000F55000325000F550003250003DE0000A50045B0000CAD000F55000325000F550003250003DE0000A50012DE0003DE0005100000D80005100000D80000D800002408362201B69201B692005BE601865A00518A00518A0010FE017ECB00507F00507F0010FE00444F000E5B000E5B0002FD017ECB00507F00507F0010FE00444F000E5B000E5B0002FD004573000EBF000EBF000325000EBF0003250003250000A5017ECB00507F00507F0010FE00444F000E5B000E5B0002FD004573000EBF000EBF000325000EBF0003250003250000A5004573000EBF000EBF000325000EBF0003250003250000A50011EE0003DE0003DE0000D80003DE0000D80000D8000024017ECB00507F00507F0010FE00444F000E5B000E5B0002FD004573000EBF000EBF000325000EBF0003250003250000A5004573000EBF000EBF000325000EBF0003250003250000A50011EE0003DE0003DE0000D80003DE0000D80000D8000024004573000EBF000EBF000325000EBF0003250003250000A50011EE0003DE0003DE0000D80003DE0000D80000D80000240011EE0003DE0003DE0000D80003DE0000D80000D80000240003DE0000D80000D80000240000D800002400002400000629F1D807F1340820C30183DA08ED6D01AE2201B692005046079E5A016C4A01799A0044C101A6DA004E0F00507F000E01079E5A016C4A01799A0044C101A6DA004E0F00507F000E0101678B00419F004598000C03005026000E1F000EBF0002FD079E5A016C4A01799A0044C101A6DA004E0F00507F000E0101678B00419F004598000C03005026000E1F000EBF0002FD01678B00419F004598000C03005026000E1F000EBF0002FD0042B1000B77000CAD00028F000F550003250003DE0000A5079E5A016C4A01799A0044C101A6DA004E0F00507F000E0101678B00419F004598000C03005026000E1F000EBF0002FD01678B00419F004598000C03005026000E1F000EBF0002FD0042B1000B77000CAD00028F000F550003250003DE0000A501678B00419F004598000C03005026000E1F000EBF0002FD0042B1000B77000CAD00028F000F550003250003DE0000A50042B1000B77000CAD00028F000F550003250003DE0000A5000F550003250003DE0000A50005100000D80000D80000240814FE01AE2201891E00518A01B692005BE600518A0010FE017550004E0F00464A000E9700507F0010FE000E5B0002FD017550004E0F00464A000E9700507F0010FE000E5B0002FD004319000E1F000C5D00028F000EBF0003250003250000A5017550004E0F00464A000E9700507F0010FE000E5B0002FD004319000E1F000C5D00028F000EBF0003250003250000A5004319000E1F000C5D00028F000EBF0003250003250000A5000EBF0003250003250000A50003DE0000D80000D8000024017550004E0F00464A000E9700507F0010FE000E5B0002FD004319000E1F000C5D00028F000EBF0003250003250000A5004319000E1F000C5D00028F000EBF0003250003250000A5000EBF0003250003250000A50003DE0000D80000D8000024004319000E1F000C5D00028F000EBF0003250003250000A5000EBF0003250003250000A50003DE0000D80000D8000024000EBF0003250003250000A50003DE0000D80000D80000240003DE0000D80000D80000240000D800002400002400000607EE720183DA01AE2200518A01AE2200518A005BE60010FE016B2D0044C1004E0F000E97004E0F000E970010FE0002FD016B2D0044C1004E0F000E97004E0F000E970010FE0002FD004067000C03000E1F00028F000E1F00028F0003250000A5016B2D0044C1004E0F000E97004E0F000E970010FE0002FD004067000C03000E1F00028F000E1F00028F0003250000A5004067000C03000E1F00028F000E1F00028F0003250000A5000E1F00028F0003250000A50003250000A50000D8000024016B2D0044C1004E0F000E97004E0F000E970010FE0002FD004067000C03000E1F00028F000E1F00028F0003250000A5004067000C03000E1F00028F000E1F00028F0003250000A5000E1F00028F0003250000A50003250000A50000D8000024004067000C03000E1F00028F000E1F00028F0003250000A5000E1F00028F0003250000A50003250000A50000D8000024000E1F00028F0003250000A50003250000A50000D80000240003250000A50000D80000240000D8000024000024000006017E9E0050460050460010FE0050460010FE0010FE0003A2004245000E01000E010002FD000E010002FD0002FD0000A5004245000E01000E010002FD000E010002FD0002FD0000A5000E010002FD0002FD0000A50002FD0000A50000A5000024004245000E01000E010002FD000E010002FD0002FD0000A5000E010002FD0002FD0000A50002FD0000A50000A5000024000E010002FD0002FD0000A50002FD0000A50000A50000240002FD0000A50000A50000240000A5000024000024000006004245000E01000E010002FD000E010002FD0002FD0000A5000E010002FD0002FD0000A50002FD0000A50000A5000024000E010002FD0002FD0000A50002FD0000A50000A50000240002FD0000A50000A50000240000A5000024000024000006000E010002FD0002FD0000A50002FD0000A50000A50000240002FD0000A50000A50000240000A50000240000240000060002FD0000A50000A50000240000A50000240000240000060000A5000024000024000006000024000006000006000001
  | 6 => 0x9C8A42C3219D1865891A81FF50219A4F3A081FDD810789D00513DE1865B2E07BB5140FC368004DE3803FF7C4013F2F0028C50000C1051865B2E07BB5140FC368004DE3803FF7C4013F2F0028C50000C10503DF0E6013543C027CC8000BCCF00A2A240030E940064E980021E11865B2E07BB5140FC368004DE3803FF7C4013F2F0028C50000C10503DF0E6013543C027CC8000BCCF00A2A240030E940064E980021E103DF0E6013543C027CC8000BCCF00A2A240030E940064E980021E100A1AF00030A8800654B8002227001A1360008E140014F580005FD1865B2E07BB5140FC368004DE3803FF7C4013F2F0028C50000C10503DF0E6013543C027CC8000BCCF00A2A240030E940064E980021E103DF0E6013543C027CC8000BCCF00A2A240030E940064E980021E100A1AF00030A8800654B8002227001A1360008E140014F580005FD03DF0E6013543C027CC8000BCCF00A2A240030E940064E980021E100A1AF00030A8800654B8002227001A1360008E140014F580005FD00A1AF00030A8800654B8002227001A1360008E140014F580005FD001AF2800093000015EA800064300068820001DDC0003BB800011119A4F3A08D8C4C105F830059F520422FAC016E0980297B7000E2E603FF7C40162D54028576800DDD000A3F080038F8800637680021E103FF7C40162D54028576800DDD000A3F080038F8800637680021E100A2A240038C080063688002227001954A0008E140011C280005FD03FF7C40162D54028576800DDD000A3F080038F8800637680021E100A2A240038C080063688002227001954A0008E140011C280005FD00A2A240038C080063688002227001954A0008E140011C280005FD001A1360009300001260000064300053660001DDC0003BB800011103FF7C40162D54028576800DDD000A3F080038F8800637680021E100A2A240038C080063688002227001954A0008E140011C280005FD00A2A240038C080063688002227001954A0008E140011C280005FD001A1360009300001260000064300053660001DDC0003BB800011100A2A240038C080063688002227001954A0008E140011C280005FD001A1360009300001260000064300053660001DDC0003BB8000111001A1360009300001260000064300053660001DDC0003BB8000111000688200025840004B0800015700012C2000055C0000AB8000031196246A082E00C11B1898059F520417E0C014E19802DC13000E2E603F0DA00142E5402C5AA800DDD000A15DA0032E680071F100021E103F0DA00142E5402C5AA800DDD000A15DA0032E680071F100021E1009F320003276800718100022270018DA20007AD40011C280005FD03F0DA00142E5402C5AA800DDD000A15DA0032E680071F100021E1009F320003276800718100022270018DA20007AD40011C280005FD009F320003276800718100022270018DA20007AD40011C280005FD001952E0007D9000126000006430004980000190C0003BB800011103F0DA00142E5402C5AA800DDD000A15DA0032E680071F100021E1009F320003276800718100022270018DA20007AD40011C280005FD009F320003276800718100022270018DA20007AD40011C280005FD001952E0007D9000126000006430004980000190C0003BB8000111009F320003276800718100022270018DA20007AD40011C280005FD001952E0007D9000126000006430004980000190C0003BB8000111001952E0007D9000126000006430004980000190C0003BB800011100057AA0001DDC0004B0800015700012C2000055C0000AB8000031041E274016E09802DC13000FECA00A5EDC0039A0800734100027DE00A31400038F880071F100027DE0018DDA0008ACC00115980005FD00A31400038F880071F100027DE0018DDA0008ACC00115980005FD00193A60008E140011C28000643000470A000190C000321800011100A31400038F880071F100027DE0018DDA0008ACC00115980005FD00193A60008E140011C28000643000470A000190C000321800011100193A60008E140011C28000643000470A000190C000321800011100053D60001DDC0003BB80001570000EEE000055C0000AB800003100A31400038F880071F100027DE0018DDA0008ACC00115980005FD00193A60008E140011C28000643000470A000190C000321800011100193A60008E140011C28000643000470A000190C000321800011100053D60001DDC0003BB80001570000EEE000055C0000AB800003100193A60008E140011C28000643000470A000190C000321800011100053D60001DDC0003BB80001570000EEE000055C0000AB800003100053D60001DDC0003BB80001570000EEE000055C0000AB80000310000EEE000055C0000AB800003100002AE00000C40000188000007190CE8C0803474105C01805288A046C6260167D4802DC13000E2E603DDA8A0138E500285CA800C7AA00B16AA00377400071F100021E103DDA8A0138E500285CA800C7AA00B16AA00377400071F100021E1009AA1E002FF600064ED0001DE3001C604000889C0011C280005FD03DDA8A0138E500285CA800C7AA00B16AA00377400071F100021E1009AA1E002FF600064ED0001DE3001C604000889C0011C280005FD009AA1E002FF600064ED0001DE3001C604000889C0011C280005FD0018544000732C000FB200005470004980000190C0003BB800011103DDA8A0138E500285CA800C7AA00B16AA00377400071F100021E1009AA1E002FF600064ED0001DE3001C604000889C0011C280005FD009AA1E002FF600064ED0001DE3001C604000889C0011C280005FD0018544000732C000FB200005470004980000190C0003BB8000111009AA1E002FF600064ED0001DE3001C604000889C0011C280005FD0018544000732C000FB200005470004980000190C0003BB80001110018544000732C000FB200005470004980000190C0003BB80001110004980000190C0003BB800011100012C2000055C0000AB8000031040FEEC0167D48029C33000E68200B704C003FB2800734100027DE009F97800377400065CD000231C001C7C40009F7800115980005FD009F97800377400065CD000231C001C7C40009F7800115980005FD001874A000889C000F5A8000547000470A000190C0003218000111009F97800377400065CD000231C001C7C40009F7800115980005FD001874A000889C000F5A8000547000470A000190C0003218000111001874A000889C000F5A8000547000470A000190C0003218000111000470A000190C00032180001110000EEE000055C0000AB8000031009F97800377400065CD000231C001C7C40009F7800115980005FD001874A000889C000F5A8000547000470A000190C0003218000111001874A000889C000F5A8000547000470A000190C0003218000111000470A000190C00032180001110000EEE000055C0000AB8000031001874A000889C000F5A8000547000470A000190C0003218000111000470A000190C00032180001110000EEE000055C0000AB8000031000470A000190C00032180001110000EEE000055C0000AB80000310000EEE000055C0000AB800003100002AE00000C4000018800000703FEA04014A22802CFA9000E68200B3EA40039A08007F6500027DE009BC700031EA8006EE8000231C001BBA00008C700013EF00005FD009BC700031EA8006EE8000231C001BBA00008C700013EF00005FD001799E000778C0011138000547000444E000151C0003218000111009BC700031EA8006EE8000231C001BBA00008C700013EF00005FD001799E000778C0011138000547000444E000151C0003218000111001799E000778C0011138000547000444E000151C0003218000111000444E000151C00032180001110000C8600004440000AB8000031009BC700031EA8006EE8000231C001BBA00008C700013EF00005FD001799E000778C0011138000547000444E000151C0003218000111001799E000778C0011138000547000444E000151C0003218000111000444E000151C00032180001110000C8600004440000AB8000031001799E000778C0011138000547000444E000151C0003218000111000444E000151C00032180001110000C8600004440000AB8000031000444E000151C00032180001110000C8600004440000AB80000310000C8600004440000AB800003100002AE00000C4000018800000700A27BC0038B9800717300027DE001C5CC0009F780013EF000070E001820A00087840010F080005FD00043C200017F40002FE8000111001820A00087840010F080005FD00043C200017F40002FE800011100043C200017F40002FE80001110000BFA00004440000888000031001820A00087840010F080005FD00043C200017F40002FE800011100043C200017F40002FE80001110000BFA0000444000088800003100043C200017F40002FE80001110000BFA000044400008880000310000BFA00004440000888000031000022200000C40000188000007001820A00087840010F080005FD00043C200017F40002FE800011100043C200017F40002FE80001110000BFA0000444000088800003100043C200017F40002FE80001110000BFA000044400008880000310000BFA00004440000888000031000022200000C4000018800000700043C200017F40002FE80001110000BFA000044400008880000310000BFA00004440000888000031000022200000C400001880000070000BFA00004440000888000031000022200000C40000188000007000022200000C400001880000070000062000001C0000038000001
  | 7 => 0xAC5923E0BEAC6D86078C68069169018566A101AAC0A00D7ECE000E6D60174F15C0198FA000D002EC00DEDE6034AAF00038EE0001D0274001DF64174F15C0198FA000D002EC00DEDE6034AAF00038EE0001D0274001DF6403336DC003767F801C6D98001D6F80073DFD000797D0003E7B000047DC174F15C0198FA000D002EC00DEDE6034AAF00038EE0001D0274001DF6403336DC003767F801C6D98001D6F80073DFD000797D0003E7B000047DC03336DC003767F801C6D98001D6F80073DFD000797D0003E7B000047DC007344800078F10003EB84000486800101A200012C20000AD400000AD4174F15C0198FA000D002EC00DEDE6034AAF00038EE0001D0274001DF6403336DC003767F801C6D98001D6F80073DFD000797D0003E7B000047DC03336DC003767F801C6D98001D6F80073DFD000797D0003E7B000047DC007344800078F10003EB84000486800101A200012C20000AD400000AD403336DC003767F801C6D98001D6F80073DFD000797D0003E7B000047DC007344800078F10003EB84000486800101A200012C20000AD400000AD4007344800078F10003EB84000486800101A200012C20000AD400000AD4001094A00013550000B4400000B440003480000034800001A4000001A418566A101CBBD700D70C0000FCA10036411C004020C001D76F00022740034AAF0003E6B4001CC6BC0021CEA0074B320008A828003DB0000047DC034AAF0003E6B4001CC6BC0021CEA0074B320008A828003DB0000047DC0073DFD0008A080003DB000004868000FB1200012C2000096100000AD4034AAF0003E6B4001CC6BC0021CEA0074B320008A828003DB0000047DC0073DFD0008A080003DB000004868000FB1200012C2000096100000AD40073DFD0008A080003DB000004868000FB1200012C2000096100000AD400101A2000135500009AA80000B440002B26000034800001A4000001A4034AAF0003E6B4001CC6BC0021CEA0074B320008A828003DB0000047DC0073DFD0008A080003DB000004868000FB1200012C2000096100000AD40073DFD0008A080003DB000004868000FB1200012C2000096100000AD400101A2000135500009AA80000B440002B26000034800001A4000001A40073DFD0008A080003DB000004868000FB1200012C2000096100000AD400101A2000135500009AA80000B440002B26000034800001A4000001A400101A2000135500009AA80000B440002B26000034800001A4000001A40003480000040000002000000020000008000000080000004000000040181E31A01ADD4E80E5DEB800FCA10035C300003B4D400201060002274003400BB0039936001F35A00021CEA00731AF0007DCB8004541400047DC03400BB0039936001F35A00021CEA00731AF0007DCB8004541400047DC0071B660007CD6800450400004868000F6C00001092000096100000AD403400BB0039936001F35A00021CEA00731AF0007DCB8004541400047DC0071B660007CD6800450400004868000F6C00001092000096100000AD40071B660007CD6800450400004868000F6C00001092000096100000AD4000FAE100010E600009AA80000B4400026AA00002D100001A4000001A403400BB0039936001F35A00021CEA00731AF0007DCB8004541400047DC0071B660007CD6800450400004868000F6C00001092000096100000AD40071B660007CD6800450400004868000F6C00001092000096100000AD4000FAE100010E600009AA80000B4400026AA00002D100001A4000001A40071B660007CD6800450400004868000F6C00001092000096100000AD4000FAE100010E600009AA80000B4400026AA00002D100001A4000001A4000FAE100010E600009AA80000B4400026AA00002D100001A4000001A40002D10000034800002000000020000008000000080000004000000040035FB38004020C0020106000262180075DBC0008BF200045F9000052B0007409D0008A828004541400052B0000F6C00001260000093000000AD4007409D0008A828004541400052B0000F6C00001260000093000000AD4000F9EC00012C2000096100000B44000258400002D10000168800001A4007409D0008A828004541400052B0000F6C00001260000093000000AD4000F9EC00012C2000096100000B44000258400002D10000168800001A4000F9EC00012C2000096100000B44000258400002D10000168800001A40002B50000034800001A40000020000006900000080000004000000040007409D0008A828004541400052B0000F6C00001260000093000000AD4000F9EC00012C2000096100000B44000258400002D10000168800001A4000F9EC00012C2000096100000B44000258400002D10000168800001A40002B50000034800001A40000020000006900000080000004000000040000F9EC00012C2000096100000B44000258400002D10000168800001A40002B50000034800001A400000200000069000000800000040000000400002B50000034800001A40000020000006900000080000004000000040000069000000800000040000000400000100000001000000080000000817D58DB01A5F0500D6EA7400EAAD803977AE003F2840020106000227400331F400037FD6001CC9B0001EE7C007CD68000873A8004541400047DC0331F400037FD6001CC9B0001EE7C007CD68000873A8004541400047DC006ECFF00077620003E6B400040A40011410000121A000096100000AD40331F400037FD6001CC9B0001EE7C007CD68000873A8004541400047DC006ECFF00077620003E6B400040A40011410000121A000096100000AD4006ECFF00077620003E6B400040A40011410000121A000096100000AD4000F1E20000FAB0000873000009BC00026AA00002D100001A4000001A40331F400037FD6001CC9B0001EE7C007CD68000873A8004541400047DC006ECFF00077620003E6B400040A40011410000121A000096100000AD4006ECFF00077620003E6B400040A40011410000121A000096100000AD4000F1E20000FAB0000873000009BC00026AA00002D100001A4000001A4006ECFF00077620003E6B400040A40011410000121A000096100000AD4000F1E20000FAB0000873000009BC00026AA00002D100001A4000001A4000F1E20000FAB0000873000009BC00026AA00002D100001A4000001A400026AA00002D100001A4000001A4000080000000800000040000000400355814003F284001DA6A00022FC80080418000988600045F9000052B00071DC0000873A8003EE5C0004A28001150500014AC000093000000AD40071DC0000873A8003EE5C0004A28001150500014AC000093000000AD4000F2FA000121A0000849000009BC000258400002D10000168800001A40071DC0000873A8003EE5C0004A28001150500014AC000093000000AD4000F2FA000121A0000849000009BC000258400002D10000168800001A4000F2FA000121A0000849000009BC000258400002D10000168800001A4000258400002D10000168800001A4000069000000800000040000000400071DC0000873A8003EE5C0004A28001150500014AC000093000000AD4000F2FA000121A0000849000009BC000258400002D10000168800001A4000F2FA000121A0000849000009BC000258400002D10000168800001A4000258400002D10000168800001A400006900000080000004000000040000F2FA000121A0000849000009BC000258400002D10000168800001A4000258400002D10000168800001A400006900000080000004000000040000258400002D10000168800001A40000690000008000000400000004000006900000080000004000000040000010000000100000008000000080348B48003AAB6001F94200022FC8007E5080008BF20004C43000052B0006F6F30007B9F000439D40004A280010E75000128A0000A5600000AD4006F6F30007B9F000439D40004A280010E75000128A0000A5600000AD4000EB7C0001029000090D000009BC0002434000026F0000168800001A4006F6F30007B9F000439D40004A280010E75000128A0000A5600000AD4000EB7C0001029000090D000009BC0002434000026F0000168800001A4000EB7C0001029000090D000009BC0002434000026F0000168800001A40002434000026F0000168800001A400005A20000069000004000000040006F6F30007B9F000439D40004A280010E75000128A0000A5600000AD4000EB7C0001029000090D000009BC0002434000026F0000168800001A4000EB7C0001029000090D000009BC0002434000026F0000168800001A40002434000026F0000168800001A400005A20000069000004000000040000EB7C0001029000090D000009BC0002434000026F0000168800001A40002434000026F0000168800001A400005A200000690000040000000400002434000026F0000168800001A400005A2000006900000400000004000005A200000690000040000000400000100000001000000080000000800736B000089D000044E8000052B000113A000014AC0000A5600000C78000EFB200011F700008FB80000AD400023EE00002B5000015A800001A4000EFB200011F700008FB80000AD400023EE00002B5000015A800001A400023EE00002B5000015A800001A4000056A0000069000003480000040000EFB200011F700008FB80000AD400023EE00002B5000015A800001A400023EE00002B5000015A800001A4000056A000006900000348000004000023EE00002B5000015A800001A4000056A0000069000003480000040000056A000006900000348000004000000D20000010000000800000008000EFB200011F700008FB80000AD400023EE00002B5000015A800001A400023EE00002B5000015A800001A4000056A000006900000348000004000023EE00002B5000015A800001A4000056A0000069000003480000040000056A000006900000348000004000000D2000001000000080000000800023EE00002B5000015A800001A4000056A0000069000003480000040000056A000006900000348000004000000D20000010000000800000008000056A000006900000348000004000000D2000001000000080000000800000D2000001000000080000000800000200000002000000100000001
  | 8 => 0x9D262C40263FF3404D52A5F0128D3C0137D2AB404B3B4C00980F640023DD2012C2E7880487BC9009336570022CDEE025393E0008DF0A80120B5B000421A412C2E7880487BC9009336570022CDEE025393E0008DF0A80120B5B000421A402450898008A9C30011BB9F00041238004822440010BF0000225D200008A3C12C2E7880487BC9009336570022CDEE025393E0008DF0A80120B5B000421A402450898008A9C30011BB9F00041238004822440010BF0000225D200008A3C02450898008A9C30011BB9F00041238004822440010BF0000225D200008A3C0047CAA80010ADF000227DF00008B380008D5A000023F4000051A20000122412C2E7880487BC9009336570022CDEE025393E0008DF0A80120B5B000421A402450898008A9C30011BB9F00041238004822440010BF0000225D200008A3C02450898008A9C30011BB9F00041238004822440010BF0000225D200008A3C0047CAA80010ADF000227DF00008B380008D5A000023F4000051A20000122402450898008A9C30011BB9F00041238004822440010BF0000225D200008A3C0047CAA80010ADF000227DF00008B380008D5A000023F4000051A2000012240047CAA80010ADF000227DF00008B380008D5A000023F4000051A2000012240009120000024F000005496000012CC00018348000056100000AC200000264137D2AB405060010097A2200026E2C002636DF0009DB2400124D100004ABE0025393E00099FAB0011EE12000498AE004898B80012C9180021F9600008A3C025393E00099FAB0011EE12000498AE004898B80012C9180021F9600008A3C004822440012BA000021FC000008B380008A1C800023F4000047E800001224025393E00099FAB0011EE12000498AE004898B80012C9180021F9600008A3C004822440012BA000021FC000008B380008A1C800023F4000047E800001224004822440012BA000021FC000008B380008A1C800023F4000047E8000012240008D5A000024F0000049E0000012CC00014598000056100000AC200000264025393E00099FAB0011EE12000498AE004898B80012C9180021F9600008A3C004822440012BA000021FC000008B380008A1C800023F4000047E800001224004822440012BA000021FC000008B380008A1C800023F4000047E8000012240008D5A000024F0000049E0000012CC00014598000056100000AC200000264004822440012BA000021FC000008B380008A1C800023F4000047E8000012240008D5A000024F0000049E0000012CC00014598000056100000AC2000002640008D5A000024F0000049E0000012CC00014598000056100000AC20000026400018348000066840000CD0800002D90000334200000B64000016C800000511354A97C04BC7A580A0C0020026E2C0025E888000934500013B6480004ABE0024CD95C008F7C600133F56000498AE0047B84800114588002592300008A3C024CD95C008F7C600133F56000498AE0047B84800114588002592300008A3C0046EE7C00112758002574000008B3800087F000002046000047E800001224024CD95C008F7C600133F56000498AE0047B84800114588002592300008A3C0046EE7C00112758002574000008B3800087F000002046000047E8000012240046EE7C00112758002574000008B3800087F000002046000047E80000122400089F7C00020D9000049E0000012CC0001278000004B300000AC200000264024CD95C008F7C600133F56000498AE0047B84800114588002592300008A3C0046EE7C00112758002574000008B3800087F000002046000047E8000012240046EE7C00112758002574000008B3800087F000002046000047E80000122400089F7C00020D9000049E0000012CC0001278000004B300000AC2000002640046EE7C00112758002574000008B3800087F000002046000047E80000122400089F7C00020D9000049E0000012CC0001278000004B300000AC20000026400089F7C00020D9000049E0000012CC0001278000004B300000AC20000026400015258000056100000CD0800002D90000334200000B64000016C8000005102603D90009DB240013B64800051CA8004934400012F6600025ECC00009C6000482D6C0012C918002592300009C6000087E58000234C000046980000122400482D6C0012C918002592300009C6000087E58000234C00004698000012240008974800023F4000047E8000012CC00011FA000004B3000009660000026400482D6C0012C918002592300009C6000087E58000234C00004698000012240008974800023F4000047E8000012CC00011FA000004B300000966000002640008974800023F4000047E8000012CC00011FA000004B3000009660000026400014688000056100000AC2000002D900002B0800000B64000016C8000005100482D6C0012C918002592300009C6000087E58000234C00004698000012240008974800023F4000047E8000012CC00011FA000004B300000966000002640008974800023F4000047E8000012CC00011FA000004B3000009660000026400014688000056100000AC2000002D900002B0800000B64000016C800000510008974800023F4000047E8000012CC00011FA000004B3000009660000026400014688000056100000AC2000002D900002B0800000B64000016C8000005100014688000056100000AC2000002D900002B0800000B64000016C8000005100002B0800000B64000016C80000051000005B200000144000002880000009131FF9A004A847C00978F4B0024760802830008009B8B00013B6480004ABE00243DE48008BEED0011EF8C00044028004CFD58001262B8002592300008A3C0243DE48008BEED0011EF8C00044028004CFD58001262B8002592300008A3C00454E1800107C1000224EB00007E2400095D0000022CE000047E8000012240243DE48008BEED0011EF8C00044028004CFD58001262B8002592300008A3C00454E1800107C1000224EB00007E2400095D0000022CE000047E80000122400454E1800107C1000224EB00007E2400095D0000022CE000047E800001224000856F80001EB7000041B20000108C0001278000004B300000AC2000002640243DE48008BEED0011EF8C00044028004CFD58001262B8002592300008A3C00454E1800107C1000224EB00007E2400095D0000022CE000047E80000122400454E1800107C1000224EB00007E2400095D0000022CE000047E800001224000856F80001EB7000041B20000108C0001278000004B300000AC20000026400454E1800107C1000224EB00007E2400095D0000022CE000047E800001224000856F80001EB7000041B20000108C0001278000004B300000AC200000264000856F80001EB7000041B20000108C0001278000004B300000AC2000002640001278000004B300000AC2000002640000334200000B64000016C800000510259DA60009B8B0001268A00004BD98004ED920001472A00025ECC00009C600046F854001262B800228B100008E2C0009648C000271800004698000012240046F854001262B800228B100008E2C0009648C0002718000046980000122400085F8000022CE0000408C0000108C00011FA000004B300000966000002640046F854001262B800228B100008E2C0009648C0002718000046980000122400085F8000022CE0000408C0000108C00011FA000004B3000009660000026400085F8000022CE0000408C0000108C00011FA000004B3000009660000026400011FA000004B3000009660000026400002B0800000B64000016C800000510046F854001262B800228B100008E2C0009648C0002718000046980000122400085F8000022CE0000408C0000108C00011FA000004B3000009660000026400085F8000022CE0000408C0000108C00011FA000004B3000009660000026400011FA000004B3000009660000026400002B0800000B64000016C8000005100085F8000022CE0000408C0000108C00011FA000004B3000009660000026400011FA000004B3000009660000026400002B0800000B64000016C8000005100011FA000004B3000009660000026400002B0800000B64000016C8000005100002B0800000B64000016C80000051000005B2000001440000028800000090251A7800091D82001371600004BD98004DC5800012F6600028E5400009C6000459BDC001100A00024C5700008E2C0009315C000238B00004E300000122400459BDC001100A00024C5700008E2C0009315C000238B00004E3000001224000824700001F890000459C0000108C000116700000423000009660000026400459BDC001100A00024C5700008E2C0009315C000238B00004E3000001224000824700001F890000459C0000108C0001167000004230000096600000264000824700001F890000459C0000108C000116700000423000009660000026400011670000042300000966000002640000259800000990000016C8000005100459BDC001100A00024C5700008E2C0009315C000238B00004E3000001224000824700001F890000459C0000108C0001167000004230000096600000264000824700001F890000459C0000108C000116700000423000009660000026400011670000042300000966000002640000259800000990000016C80000051000824700001F890000459C0000108C000116700000423000009660000026400011670000042300000966000002640000259800000990000016C8000005100011670000042300000966000002640000259800000990000016C800000510000259800000990000016C80000051000005B2000001440000028800000090047BA400012AF8000255F000009C60000957C0000271800004E300000148800084348000228F0000451E00001224000114780000489000009120000026400084348000228F0000451E0000122400011478000048900000912000002640001147800004890000091200000264000024480000099000001320000005100084348000228F0000451E00001224000114780000489000009120000026400011478000048900000912000002640000244800000990000013200000051000114780000489000009120000026400002448000009900000132000000510000244800000990000013200000051000004C80000014400000288000000900084348000228F0000451E00001224000114780000489000009120000026400011478000048900000912000002640000244800000990000013200000051000114780000489000009120000026400002448000009900000132000000510000244800000990000013200000051000004C800000144000002880000009000114780000489000009120000026400002448000009900000132000000510000244800000990000013200000051000004C8000001440000028800000090000244800000990000013200000051000004C800000144000002880000009000004C800000144000002880000009000000A200000024000000480000001
  | 9 => 0xF78B70B11AE4054D1B27924F02E91F0A1B5B3C7D02F2867202F9BB2A00505FE61A713C4702DA01FA02E44528004E4E1802EBEA06004FB1AA0050E9EC000851971A713C4702DA01FA02E44528004E4E1802EBEA06004FB1AA0050E9EC0008519702DB8AE2004E0804004FB07E000837330050E82400086CDF0008A04B0000F69F1A713C4702DA01FA02E44528004E4E1802EBEA06004FB1AA0050E9EC0008519702DB8AE2004E0804004FB07E000837330050E82400086CDF0008A04B0000F69F02DB8AE2004E0804004FB07E000837330050E82400086CDF0008A04B0000F69F00508E4E0008652F0008A8310000F8430008D9FF0000FFC300011E8600001CA71A713C4702DA01FA02E44528004E4E1802EBEA06004FB1AA0050E9EC0008519702DB8AE2004E0804004FB07E000837330050E82400086CDF0008A04B0000F69F02DB8AE2004E0804004FB07E000837330050E82400086CDF0008A04B0000F69F00508E4E0008652F0008A8310000F8430008D9FF0000FFC300011E8600001CA702DB8AE2004E0804004FB07E000837330050E82400086CDF0008A04B0000F69F00508E4E0008652F0008A8310000F8430008D9FF0000FFC300011E8600001CA700508E4E0008652F0008A8310000F8430008D9FF0000FFC300011E8600001CA7000910D700010617000127E600001D9700014DFC0000216600002166000003571B5B3C7D0320C2CB02F841BA00567CEA02FDBDA20057938A0051F76E0009483602EBEA060055BA1A00507FE4000926F40051611A00095514000889B30000F69F02EBEA060055BA1A00507FE4000926F40051611A00095514000889B30000F69F0050E82400094E3600088ABB0000F8430008AAD70000FFC30000FFC300001CA702EBEA060055BA1A00507FE4000926F40051611A00095514000889B30000F69F0050E82400094E3600088ABB0000F8430008AAD70000FFC30000FFC300001CA70050E82400094E3600088ABB0000F8430008AAD70000FFC30000FFC300001CA70008D9FF000106170001061700001D9700011DE100002166000021660000035702EBEA060055BA1A00507FE4000926F40051611A00095514000889B30000F69F0050E82400094E3600088ABB0000F8430008AAD70000FFC30000FFC300001CA70050E82400094E3600088ABB0000F8430008AAD70000FFC30000FFC300001CA70008D9FF000106170001061700001D9700011DE10000216600002166000003570050E82400094E3600088ABB0000F8430008AAD70000FFC30000FFC300001CA70008D9FF000106170001061700001D9700011DE10000216600002166000003570008D9FF000106170001061700001D9700011DE100002166000021660000035700014DFC0000271000002710000003E800002710000003E8000003E8000000641B27924F02F7F1F80320C2CB00567CEA02F841BA00526A460057938A0009483602E445280050854E0055BA1A000926F400507FE40008A98D000955140000F69F02E445280050854E0055BA1A000926F400507FE40008A98D000955140000F69F004FB07E00089BD100094E360000F84300088ABB0000E8710000FFC300001CA702E445280050854E0055BA1A000926F400507FE40008A98D000955140000F69F004FB07E00089BD100094E360000F84300088ABB0000E8710000FFC300001CA7004FB07E00089BD100094E360000F84300088ABB0000E8710000FFC300001CA70008A8310000EC310001061700001D970001061700001D97000021660000035702E445280050854E0055BA1A000926F400507FE40008A98D000955140000F69F004FB07E00089BD100094E360000F84300088ABB0000E8710000FFC300001CA7004FB07E00089BD100094E360000F84300088ABB0000E8710000FFC300001CA70008A8310000EC310001061700001D970001061700001D970000216600000357004FB07E00089BD100094E360000F84300088ABB0000E8710000FFC300001CA70008A8310000EC310001061700001D970001061700001D9700002166000003570008A8310000EC310001061700001D970001061700001D970000216600000357000127E60000216600002710000003E800002710000003E8000003E80000006402F9BB2A0057938A0057938A000A10E20051F76E000969AE000969AE000113460050E9EC000955140009551400011346000889B30000FB8B0000FB8B00001CA70050E9EC000955140009551400011346000889B30000FB8B0000FB8B00001CA70008A04B0000FFC30000FFC300001D970000FFC300001D9700001D97000003570050E9EC000955140009551400011346000889B30000FB8B0000FB8B00001CA70008A04B0000FFC30000FFC300001D970000FFC300001D9700001D97000003570008A04B0000FFC30000FFC300001D970000FFC300001D9700001D970000035700011E860000216600002166000003E800002166000003E8000003E8000000640050E9EC000955140009551400011346000889B30000FB8B0000FB8B00001CA70008A04B0000FFC30000FFC300001D970000FFC300001D9700001D97000003570008A04B0000FFC30000FFC300001D970000FFC300001D9700001D970000035700011E860000216600002166000003E800002166000003E8000003E8000000640008A04B0000FFC30000FFC300001D970000FFC300001D9700001D970000035700011E860000216600002166000003E800002166000003E8000003E80000006400011E860000216600002166000003E800002166000003E8000003E80000006400002166000003E8000003E800000064000003E800000064000000640000000A1AE4054D02EC608602F7F1F80051AF6E0320C2CB00567CEA0057938A0009483602DA01FA004EB62E0050854E00088A1F0055BA1A000926F4000955140000F69F02DA01FA004EB62E0050854E00088A1F0055BA1A000926F4000955140000F69F004E080400084E4300089BD10000E38500094E360000F8430000FFC300001CA702DA01FA004EB62E0050854E00088A1F0055BA1A000926F4000955140000F69F004E080400084E4300089BD10000E38500094E360000F8430000FFC300001CA7004E080400084E4300089BD10000E38500094E360000F8430000FFC300001CA70008652F0000DE5D0000EC3100001A6D0001061700001D97000021660000035702DA01FA004EB62E0050854E00088A1F0055BA1A000926F4000955140000F69F004E080400084E4300089BD10000E38500094E360000F8430000FFC300001CA7004E080400084E4300089BD10000E38500094E360000F8430000FFC300001CA70008652F0000DE5D0000EC3100001A6D0001061700001D970000216600000357004E080400084E4300089BD10000E38500094E360000F8430000FFC300001CA70008652F0000DE5D0000EC3100001A6D0001061700001D9700002166000003570008652F0000DE5D0000EC3100001A6D0001061700001D9700002166000003570001061700001D97000021660000035700002710000003E8000003E80000006402F2867200567CEA00526A46000969AE0057938A000A10E2000969AE00011346004FB1AA000926F40008A98D0000FCF300095514000113460000FB8B00001CA7004FB1AA000926F40008A98D0000FCF300095514000113460000FB8B00001CA700086CDF0000F8430000E87100001A6D0000FFC300001D9700001D9700000357004FB1AA000926F40008A98D0000FCF300095514000113460000FB8B00001CA700086CDF0000F8430000E87100001A6D0000FFC300001D9700001D970000035700086CDF0000F8430000E87100001A6D0000FFC300001D9700001D97000003570000FFC300001D9700001D970000035700002166000003E8000003E800000064004FB1AA000926F40008A98D0000FCF300095514000113460000FB8B00001CA700086CDF0000F8430000E87100001A6D0000FFC300001D9700001D970000035700086CDF0000F8430000E87100001A6D0000FFC300001D9700001D97000003570000FFC300001D9700001D970000035700002166000003E8000003E80000006400086CDF0000F8430000E87100001A6D0000FFC300001D9700001D97000003570000FFC300001D9700001D970000035700002166000003E8000003E8000000640000FFC300001D9700001D970000035700002166000003E8000003E80000006400002166000003E8000003E800000064000003E800000064000000640000000A02E91F0A0051AF6E00567CEA000969AE00567CEA000969AE000A10E200011346004E4E1800088A1F000926F40000FCF3000926F40000FCF30001134600001CA7004E4E1800088A1F000926F40000FCF3000926F40000FCF30001134600001CA7000837330000E3850000F84300001A6D0000F84300001A6D00001D9700000357004E4E1800088A1F000926F40000FCF3000926F40000FCF30001134600001CA7000837330000E3850000F84300001A6D0000F84300001A6D00001D9700000357000837330000E3850000F84300001A6D0000F84300001A6D00001D97000003570000F84300001A6D00001D970000035700001D9700000357000003E800000064004E4E1800088A1F000926F40000FCF3000926F40000FCF30001134600001CA7000837330000E3850000F84300001A6D0000F84300001A6D00001D9700000357000837330000E3850000F84300001A6D0000F84300001A6D00001D97000003570000F84300001A6D00001D970000035700001D9700000357000003E800000064000837330000E3850000F84300001A6D0000F84300001A6D00001D97000003570000F84300001A6D00001D970000035700001D9700000357000003E8000000640000F84300001A6D00001D970000035700001D9700000357000003E80000006400001D9700000357000003E800000064000003E800000064000000640000000A00505FE600094836000948360001134600094836000113460001134600001FFE000851970000F69F0000F69F00001CA70000F69F00001CA700001CA700000357000851970000F69F0000F69F00001CA70000F69F00001CA700001CA7000003570000F69F00001CA700001CA70000035700001CA7000003570000035700000064000851970000F69F0000F69F00001CA70000F69F00001CA700001CA7000003570000F69F00001CA700001CA70000035700001CA70000035700000357000000640000F69F00001CA700001CA70000035700001CA700000357000003570000006400001CA70000035700000357000000640000035700000064000000640000000A000851970000F69F0000F69F00001CA70000F69F00001CA700001CA7000003570000F69F00001CA700001CA70000035700001CA70000035700000357000000640000F69F00001CA700001CA70000035700001CA700000357000003570000006400001CA70000035700000357000000640000035700000064000000640000000A0000F69F00001CA700001CA70000035700001CA700000357000003570000006400001CA70000035700000357000000640000035700000064000000640000000A00001CA70000035700000357000000640000035700000064000000640000000A0000035700000064000000640000000A000000640000000A0000000A00000001
  | 10 => 0xAD7438078440BDA54112A37EB806A67ED211481E80806BA42A601B24DA9800A5D74610C262A540687E50F01A759CA400A2101701AB564F000A4B0FB0029BECFC000F93B710C262A540687E50F01A759CA400A2101701AB564F000A4B0FB0029BECFC000F93B701A2DCFA400A1997F00292F044000F68EB0029C184C000FC47100040748400019E6F10C262A540687E50F01A759CA400A2101701AB564F000A4B0FB0029BECFC000F93B701A2DCFA400A1997F00292F044000F68EB0029C184C000FC47100040748400019E6F01A2DCFA400A1997F00292F044000F68EB0029C184C000FC47100040748400019E6F002996D18000FB76C00040ACB80001A10300042039C0001AC9D000076C1400002B2F10C262A540687E50F01A759CA400A2101701AB564F000A4B0FB0029BECFC000F93B701A2DCFA400A1997F00292F044000F68EB0029C184C000FC47100040748400019E6F01A2DCFA400A1997F00292F044000F68EB0029C184C000FC47100040748400019E6F002996D18000FB76C00040ACB80001A10300042039C0001AC9D000076C1400002B2F01A2DCFA400A1997F00292F044000F68EB0029C184C000FC47100040748400019E6F002996D18000FB76C00040ACB80001A10300042039C0001AC9D000076C1400002B2F002996D18000FB76C00040ACB80001A10300042039C0001AC9D000076C1400002B2F0004379700001B64800007A4CC00002C790000887AC000031A100000C6840000048311481E8080719DEE501B1BB39800B1554201B48F08800B3609E002A3EE980011322601AB564F000AFF2A3002991C240010FB9F0029FAD98001149BD0003FDADC00019E6F01AB564F000AFF2A3002991C240010FB9F0029FAD98001149BD0003FDADC00019E6F0029C184C00113E020003FE4240001A10300040C1DC0001AC9D00006B27400002B2F01AB564F000AFF2A3002991C240010FB9F0029FAD98001149BD0003FDADC00019E6F0029C184C00113E020003FE4240001A10300040C1DC0001AC9D00006B27400002B2F0029C184C00113E020003FE4240001A10300040C1DC0001AC9D00006B27400002B2F00042039C0001B64800006D92000002C790000768A4000031A100000C6840000048301AB564F000AFF2A3002991C240010FB9F0029FAD98001149BD0003FDADC00019E6F0029C184C00113E020003FE4240001A10300040C1DC0001AC9D00006B27400002B2F0029C184C00113E020003FE4240001A10300040C1DC0001AC9D00006B27400002B2F00042039C0001B64800006D92000002C790000768A4000031A100000C684000004830029C184C00113E020003FE4240001A10300040C1DC0001AC9D00006B27400002B2F00042039C0001B64800006D92000002C790000768A4000031A100000C6840000048300042039C0001B64800006D92000002C790000768A4000031A100000C684000004830000887AC0000393100000E4C40000053300000E4C4000005330000014CC00000079112A37EB806C64D0E01C677B9400B1554201B1BB39800A9D856002CD82780011322601A759CA400A65051002BFCA8C0010FB9F002991C2400102B4F0004526F400019E6F01A759CA400A65051002BFCA8C0010FB9F002991C2400102B4F0004526F400019E6F00292F044001013D900044F8080001A1030003FE4240001896100006B27400002B2F01A759CA400A65051002BFCA8C0010FB9F002991C2400102B4F0004526F400019E6F00292F044001013D900044F8080001A1030003FE4240001896100006B27400002B2F00292F044001013D900044F8080001A1030003FE4240001896100006B27400002B2F00040ACB800018F2E00006D92000002C7900006D92000002C7900000C6840000048301A759CA400A65051002BFCA8C0010FB9F002991C2400102B4F0004526F400019E6F00292F044001013D900044F8080001A1030003FE4240001896100006B27400002B2F00292F044001013D900044F8080001A1030003FE4240001896100006B27400002B2F00040ACB800018F2E00006D92000002C7900006D92000002C7900000C6840000048300292F044001013D900044F8080001A1030003FE4240001896100006B27400002B2F00040ACB800018F2E00006D92000002C7900006D92000002C7900000C6840000048300040ACB800018F2E00006D92000002C7900006D92000002C7900000C6840000048300007A4CC000031A100000E4C40000053300000E4C4000005330000014CC0000007901B24DA9800B3609E002CD8278001282AE002A3EE9800116CEE00045B3B80001C99E0029BECFC001149BD0004526F40001C99E0003FDADC0001A62B0000698AC00002B2F0029BECFC001149BD0004526F40001C99E0003FDADC0001A62B0000698AC00002B2F0004074840001AC9D00006B27400002C7900006B27400002C7900000B1E4000004830029BECFC001149BD0004526F40001C99E0003FDADC0001A62B0000698AC00002B2F0004074840001AC9D00006B27400002C7900006B27400002C7900000B1E4000004830004074840001AC9D00006B27400002C7900006B27400002C7900000B1E400000483000076C14000031A100000C6840000053300000C684000005330000014CC000000790029BECFC001149BD0004526F40001C99E0003FDADC0001A62B0000698AC00002B2F0004074840001AC9D00006B27400002C7900006B27400002C7900000B1E4000004830004074840001AC9D00006B27400002C7900006B27400002C7900000B1E400000483000076C14000031A100000C6840000053300000C684000005330000014CC000000790004074840001AC9D00006B27400002C7900006B27400002C7900000B1E400000483000076C14000031A100000C6840000053300000C684000005330000014CC00000079000076C14000031A100000C6840000053300000C684000005330000014CC0000007900000C684000005330000014CC000000790000014CC000000790000001E40000000B1102F695006AE048D01B19343800A8759601C677B9400B15542002CD82780011322601A1F943C00A2E56E002994144000FF58E002BFCA8C0010FB9F0004526F400019E6F01A1F943C00A2E56E002994144000FF58E002BFCA8C0010FB9F0004526F400019E6F0028665FC000F8FFA000404F64000181A500044F8080001A10300006B27400002B2F01A1F943C00A2E56E002994144000FF58E002BFCA8C0010FB9F0004526F400019E6F0028665FC000F8FFA000404F64000181A500044F8080001A10300006B27400002B2F0028665FC000F8FFA000404F64000181A500044F8080001A10300006B27400002B2F0003EDDB0000179E9000063CB80000282D00006D92000002C7900000C6840000048301A1F943C00A2E56E002994144000FF58E002BFCA8C0010FB9F0004526F400019E6F0028665FC000F8FFA000404F64000181A500044F8080001A10300006B27400002B2F0028665FC000F8FFA000404F64000181A500044F8080001A10300006B27400002B2F0003EDDB0000179E9000063CB80000282D00006D92000002C7900000C684000004830028665FC000F8FFA000404F64000181A500044F8080001A10300006B27400002B2F0003EDDB0000179E9000063CB80000282D00006D92000002C7900000C684000004830003EDDB0000179E9000063CB80000282D00006D92000002C7900000C6840000048300006D92000002C7900000C6840000048300000E4C4000005330000014CC0000007901AE90A9800B15542002A7615800116CEE002CD8278001282AE00045B3B80001C99E00292C3EC0010FB9F00040AD3C0001A81A0004526F40001C99E0000698AC00002B2F00292C3EC0010FB9F00040AD3C0001A81A0004526F40001C99E0000698AC00002B2F0003F11C40001A1030000625840000282D00006B27400002C7900000B1E40000048300292C3EC0010FB9F00040AD3C0001A81A0004526F40001C99E0000698AC00002B2F0003F11C40001A1030000625840000282D00006B27400002C7900000B1E4000004830003F11C40001A1030000625840000282D00006B27400002C7900000B1E40000048300006B27400002C7900000B1E40000048300000C684000005330000014CC0000007900292C3EC0010FB9F00040AD3C0001A81A0004526F40001C99E0000698AC00002B2F0003F11C40001A1030000625840000282D00006B27400002C7900000B1E4000004830003F11C40001A1030000625840000282D00006B27400002C7900000B1E40000048300006B27400002C7900000B1E40000048300000C684000005330000014CC000000790003F11C40001A1030000625840000282D00006B27400002C7900000B1E40000048300006B27400002C7900000B1E40000048300000C684000005330000014CC0000007900006B27400002C7900000B1E40000048300000C684000005330000014CC0000007900000C684000005330000014CC000000790000014CC000000790000001E40000000B01A99FB4800A87596002C5550800116CEE002C5550800116CEE0004A0AB80001C99E00288405C000FF58E00043EE7C0001A81A00043EE7C0001A81A00007267800002B2F00288405C000FF58E00043EE7C0001A81A00043EE7C0001A81A00007267800002B2F0003DA3AC000181A500006840C0000282D00006840C0000282D00000B1E40000048300288405C000FF58E00043EE7C0001A81A00043EE7C0001A81A00007267800002B2F0003DA3AC000181A500006840C0000282D00006840C0000282D00000B1E4000004830003DA3AC000181A500006840C0000282D00006840C0000282D00000B1E40000048300006840C0000282D00000B1E40000048300000B1E4000004830000014CC0000007900288405C000FF58E00043EE7C0001A81A00043EE7C0001A81A00007267800002B2F0003DA3AC000181A500006840C0000282D00006840C0000282D00000B1E4000004830003DA3AC000181A500006840C0000282D00006840C0000282D00000B1E40000048300006840C0000282D00000B1E40000048300000B1E4000004830000014CC000000790003DA3AC000181A500006840C0000282D00006840C0000282D00000B1E40000048300006840C0000282D00000B1E40000048300000B1E4000004830000014CC0000007900006840C0000282D00000B1E40000048300000B1E4000004830000014CC0000007900000B1E4000004830000014CC000000790000014CC000000790000001E40000000B002975D180011322600044C8980001C99E00044C8980001C99E00007267800002FB20003E4EDC00019E6F0000679BC00002B2F0000679BC00002B2F00000ACBC000004830003E4EDC00019E6F0000679BC00002B2F0000679BC00002B2F00000ACBC000004830000679BC00002B2F00000ACBC0000048300000ACBC0000048300000120C000000790003E4EDC00019E6F0000679BC00002B2F0000679BC00002B2F00000ACBC000004830000679BC00002B2F00000ACBC0000048300000ACBC0000048300000120C000000790000679BC00002B2F00000ACBC0000048300000ACBC0000048300000120C0000007900000ACBC0000048300000120C0000007900000120C000000790000001E40000000B0003E4EDC00019E6F0000679BC00002B2F0000679BC00002B2F00000ACBC000004830000679BC00002B2F00000ACBC0000048300000ACBC0000048300000120C000000790000679BC00002B2F00000ACBC0000048300000ACBC0000048300000120C0000007900000ACBC0000048300000120C0000007900000120C000000790000001E40000000B0000679BC00002B2F00000ACBC0000048300000ACBC0000048300000120C0000007900000ACBC0000048300000120C0000007900000120C000000790000001E40000000B00000ACBC0000048300000120C0000007900000120C000000790000001E40000000B00000120C000000790000001E40000000B0000001E40000000B00000002C00000001
  | 11 => 0xDCF19B664277EB80DC4FA5EF1500E128420140976552038E4D9F0072B18E80013FE288137BED9B003761CD6007013BD5801395BC701C42FF08004F826D000A10B608001B7F0E137BED9B003761CD6007013BD5801395BC701C42FF08004F826D000A10B608001B7F0E01BBFE348004E273FC009F18510001B3CA0002847C920006F4378000E30EC00002975A137BED9B003761CD6007013BD5801395BC701C42FF08004F826D000A10B608001B7F0E01BBFE348004E273FC009F18510001B3CA0002847C920006F4378000E30EC00002975A01BBFE348004E273FC009F18510001B3CA0002847C920006F4378000E30EC00002975A0028219D00006EEF98000E3CAC800029B380003A0A6C0000AB1A0000177E4000003EA6137BED9B003761CD6007013BD5801395BC701C42FF08004F826D000A10B608001B7F0E01BBFE348004E273FC009F18510001B3CA0002847C920006F4378000E30EC00002975A01BBFE348004E273FC009F18510001B3CA0002847C920006F4378000E30EC00002975A0028219D00006EEF98000E3CAC800029B380003A0A6C0000AB1A0000177E4000003EA601BBFE348004E273FC009F18510001B3CA0002847C920006F4378000E30EC00002975A0028219D00006EEF98000E3CAC800029B380003A0A6C0000AB1A0000177E4000003EA60028219D00006EEF98000E3CAC800029B380003A0A6C0000AB1A0000177E4000003EA60003B38EC0000AEA580001823400000405E00006ABC0000011CA0000023940000005EE14097655203BC7D5A80729810C001543CC001CD19EC80055F6B4000A2D5720001E166801C42FF0800547664000A079D78001DC0F100287AEF400078FB04000E11E600002975A01C42FF0800547664000A079D78001DC0F100287AEF400078FB04000E11E600002975A002847C9200078AEE0000E1422000029B380003905DC0000AB1A000015634000003EA601C42FF0800547664000A079D78001DC0F100287AEF400078FB04000E11E600002975A002847C9200078AEE0000E1422000029B380003905DC0000AB1A000015634000003EA6002847C9200078AEE0000E1422000029B380003905DC0000AB1A000015634000003EA60003A0A6C0000AEA5800015D4B00000405E00005DD54000011CA0000023940000005EE01C42FF0800547664000A079D78001DC0F100287AEF400078FB04000E11E600002975A002847C9200078AEE0000E1422000029B380003905DC0000AB1A000015634000003EA6002847C9200078AEE0000E1422000029B380003905DC0000AB1A000015634000003EA60003A0A6C0000AEA5800015D4B00000405E00005DD54000011CA0000023940000005EE002847C9200078AEE0000E1422000029B380003905DC0000AB1A000015634000003EA60003A0A6C0000AEA5800015D4B00000405E00005DD54000011CA0000023940000005EE0003A0A6C0000AEA5800015D4B00000405E00005DD54000011CA0000023940000005EE00006ABC0000014400000028800000006C000000A200000001B000000036000000009013E97BC540394746A40778FAB5001543CC001CA604300051CE1C000ABED680001E166801C04EF56005040B1000A8ECC80001DC0F100281E75E00071DABC000F1F6080002975A01C04EF56005040B1000A8ECC80001DC0F100281E75E00071DABC000F1F6080002975A0027C6144000714274000F15DC000029B3800038508800009E4C000015634000003EA601C04EF56005040B1000A8ECC80001DC0F100281E75E00071DABC000F1F6080002975A0027C6144000714274000F15DC000029B3800038508800009E4C000015634000003EA60027C6144000714274000F15DC000029B3800038508800009E4C000015634000003EA600038F2B20000A072000015D4B00000405E00005752C000010178000023940000005EE01C04EF56005040B1000A8ECC80001DC0F100281E75E00071DABC000F1F6080002975A0027C6144000714274000F15DC000029B3800038508800009E4C000015634000003EA60027C6144000714274000F15DC000029B3800038508800009E4C000015634000003EA600038F2B20000A072000015D4B00000405E00005752C000010178000023940000005EE0027C6144000714274000F15DC000029B3800038508800009E4C000015634000003EA600038F2B20000A072000015D4B00000405E00005752C000010178000023940000005EE00038F2B20000A072000015D4B00000405E00005752C000010178000023940000005EE0000608D0000011CA0000028800000006C000000A200000001B000000036000000009001CAC63A00055F6B4000ABED680002030340028B55C800079DF70000F3BEE00002D600002842D8200078FB04000F1F6080002D6000003847980000A8BD00001517A000003EA6002842D8200078FB04000F1F6080002D6000003847980000A8BD00001517A000003EA600038C3B00000AB1A00001563400000405E0000558D00000101780000202F0000005EE002842D8200078FB04000F1F6080002D6000003847980000A8BD00001517A000003EA600038C3B00000AB1A00001563400000405E0000558D00000101780000202F0000005EE00038C3B00000AB1A00001563400000405E0000558D00000101780000202F0000005EE00005DF90000011CA0000023940000006C0000008E50000001B0000000360000000090002842D8200078FB04000F1F6080002D6000003847980000A8BD00001517A000003EA600038C3B00000AB1A00001563400000405E0000558D00000101780000202F0000005EE00038C3B00000AB1A00001563400000405E0000558D00000101780000202F0000005EE00005DF90000011CA0000023940000006C0000008E50000001B000000036000000009000038C3B00000AB1A00001563400000405E0000558D00000101780000202F0000005EE00005DF90000011CA0000023940000006C0000008E50000001B000000036000000009000005DF90000011CA0000023940000006C0000008E50000001B0000000360000000090000008E50000001B0000000360000000090000000D800000002400000004800000000C13BF5C06E0388952E80728E8D480144BF1401DE3EAD400550F30000ABED680001E166801BB0E6B0004EBBE9000A081620001C1F6A002A3B3200007703C4000F1F6080002975A01BB0E6B0004EBBE9000A081620001C1F6A002A3B3200007703C4000F1F6080002975A0027139FE0006DEE20000E284E800026D960003C57700000A6CE000015634000003EA601BB0E6B0004EBBE9000A081620001C1F6A002A3B3200007703C4000F1F6080002975A0027139FE0006DEE20000E284E800026D960003C57700000A6CE000015634000003EA60027139FE0006DEE20000E284E800026D960003C57700000A6CE000015634000003EA60003777CC0000989A8000140E4000003AB200005752C000010178000023940000005EE01BB0E6B0004EBBE9000A081620001C1F6A002A3B3200007703C4000F1F6080002975A0027139FE0006DEE20000E284E800026D960003C57700000A6CE000015634000003EA60027139FE0006DEE20000E284E800026D960003C57700000A6CE000015634000003EA60003777CC0000989A8000140E4000003AB200005752C000010178000023940000005EE0027139FE0006DEE20000E284E800026D960003C57700000A6CE000015634000003EA60003777CC0000989A8000140E4000003AB200005752C000010178000023940000005EE0003777CC0000989A8000140E4000003AB200005752C000010178000023940000005EE00005752C000010178000023940000005EE00000A200000001B000000036000000009001C726CF800550F30000A39C380001E77DC002AFB5A000080C0D0000F3BEE00002D6000027C13680007703C4000E3B5780002A5880003C7D820000B58000001517A000003EA60027C13680007703C4000E3B5780002A5880003C7D820000B58000001517A000003EA600037A1BC0000A6CE000013C98000003AB20000558D00000101780000202F0000005EE0027C13680007703C4000E3B5780002A5880003C7D820000B58000001517A000003EA600037A1BC0000A6CE000013C98000003AB20000558D00000101780000202F0000005EE00037A1BC0000A6CE000013C98000003AB20000558D00000101780000202F0000005EE0000558D00000101780000202F0000005EE000008E50000001B00000003600000000900027C13680007703C4000E3B5780002A5880003C7D820000B58000001517A000003EA600037A1BC0000A6CE000013C98000003AB20000558D00000101780000202F0000005EE00037A1BC0000A6CE000013C98000003AB20000558D00000101780000202F0000005EE0000558D00000101780000202F0000005EE000008E50000001B000000036000000009000037A1BC0000A6CE000013C98000003AB20000558D00000101780000202F0000005EE0000558D00000101780000202F0000005EE000008E50000001B00000003600000000900000558D00000101780000202F0000005EE000008E50000001B0000000360000000090000008E50000001B0000000360000000090000000D800000002400000004800000000C01C25084000512FC5000AA1E600001E77DC002A8798000079DF700010181A00002D60000272B78E000707DA8000EE07880002A5880003B81E20000A962000016B00000003EA600272B78E000707DA8000EE07880002A5880003B81E20000A962000016B00000003EA600036794000009B65800014D9C000003AB200005367000000EAC80000202F0000005EE00272B78E000707DA8000EE07880002A5880003B81E20000A962000016B00000003EA600036794000009B65800014D9C000003AB200005367000000EAC80000202F0000005EE00036794000009B65800014D9C000003AB200005367000000EAC80000202F0000005EE00005367000000EAC80000202F0000005EE0000080BC0000017B80000036000000009000272B78E000707DA8000EE07880002A5880003B81E20000A962000016B00000003EA600036794000009B65800014D9C000003AB200005367000000EAC80000202F0000005EE00036794000009B65800014D9C000003AB200005367000000EAC80000202F0000005EE00005367000000EAC80000202F0000005EE0000080BC0000017B80000036000000009000036794000009B65800014D9C000003AB200005367000000EAC80000202F0000005EE00005367000000EAC80000202F0000005EE0000080BC0000017B80000036000000009000005367000000EAC80000202F0000005EE0000080BC0000017B8000003600000000900000080BC0000017B800000360000000090000000D800000002400000004800000000C0027FC5100007859A0000F0B3400002D6000003C2CD00000B580000016B0000000449400036FE1C0000A5D6800014BAD000003EA6000052EB400000FA9800001F530000005EE00036FE1C0000A5D6800014BAD000003EA6000052EB400000FA9800001F530000005EE000052EB400000FA9800001F530000005EE000007D4C0000017B8000002F700000009000036FE1C0000A5D6800014BAD000003EA6000052EB400000FA9800001F530000005EE000052EB400000FA9800001F530000005EE000007D4C0000017B8000002F7000000090000052EB400000FA9800001F530000005EE000007D4C0000017B8000002F7000000090000007D4C0000017B8000002F7000000090000000BDC0000002400000004800000000C00036FE1C0000A5D6800014BAD000003EA6000052EB400000FA9800001F530000005EE000052EB400000FA9800001F530000005EE000007D4C0000017B8000002F7000000090000052EB400000FA9800001F530000005EE000007D4C0000017B8000002F7000000090000007D4C0000017B8000002F7000000090000000BDC0000002400000004800000000C000052EB400000FA9800001F530000005EE000007D4C0000017B8000002F7000000090000007D4C0000017B8000002F7000000090000000BDC0000002400000004800000000C000007D4C0000017B8000002F7000000090000000BDC0000002400000004800000000C000000BDC0000002400000004800000000C00000012000000003000000006000000001
  | _ => 0

theorem base_T : ∀ u : Fin 1024, G 0 u = tb (W 0) (tabT 0) u.val := by
  decide +kernel

theorem chunk_0 : ∀ u : Fin 1024, u.val / 64 = 0 → ∀ n < (11 : ℕ),
    (∑ w ∈ subs u, if compc w.val u.val = true then tb (W n) (tabT n) w.val else 0) =
      tb (W (n + 1)) (tabT (n + 1)) u.val := by
  decide +kernel

theorem chunk_1 : ∀ u : Fin 1024, u.val / 64 = 1 → ∀ n < (11 : ℕ),
    (∑ w ∈ subs u, if compc w.val u.val = true then tb (W n) (tabT n) w.val else 0) =
      tb (W (n + 1)) (tabT (n + 1)) u.val := by
  decide +kernel

theorem chunk_2 : ∀ u : Fin 1024, u.val / 64 = 2 → ∀ n < (11 : ℕ),
    (∑ w ∈ subs u, if compc w.val u.val = true then tb (W n) (tabT n) w.val else 0) =
      tb (W (n + 1)) (tabT (n + 1)) u.val := by
  decide +kernel

theorem chunk_3 : ∀ u : Fin 1024, u.val / 64 = 3 → ∀ n < (11 : ℕ),
    (∑ w ∈ subs u, if compc w.val u.val = true then tb (W n) (tabT n) w.val else 0) =
      tb (W (n + 1)) (tabT (n + 1)) u.val := by
  decide +kernel

theorem chunk_4 : ∀ u : Fin 1024, u.val / 64 = 4 → ∀ n < (11 : ℕ),
    (∑ w ∈ subs u, if compc w.val u.val = true then tb (W n) (tabT n) w.val else 0) =
      tb (W (n + 1)) (tabT (n + 1)) u.val := by
  decide +kernel

theorem chunk_5 : ∀ u : Fin 1024, u.val / 64 = 5 → ∀ n < (11 : ℕ),
    (∑ w ∈ subs u, if compc w.val u.val = true then tb (W n) (tabT n) w.val else 0) =
      tb (W (n + 1)) (tabT (n + 1)) u.val := by
  decide +kernel

theorem chunk_6 : ∀ u : Fin 1024, u.val / 64 = 6 → ∀ n < (11 : ℕ),
    (∑ w ∈ subs u, if compc w.val u.val = true then tb (W n) (tabT n) w.val else 0) =
      tb (W (n + 1)) (tabT (n + 1)) u.val := by
  decide +kernel

theorem chunk_7 : ∀ u : Fin 1024, u.val / 64 = 7 → ∀ n < (11 : ℕ),
    (∑ w ∈ subs u, if compc w.val u.val = true then tb (W n) (tabT n) w.val else 0) =
      tb (W (n + 1)) (tabT (n + 1)) u.val := by
  decide +kernel

theorem chunk_8 : ∀ u : Fin 1024, u.val / 64 = 8 → ∀ n < (11 : ℕ),
    (∑ w ∈ subs u, if compc w.val u.val = true then tb (W n) (tabT n) w.val else 0) =
      tb (W (n + 1)) (tabT (n + 1)) u.val := by
  decide +kernel

theorem chunk_9 : ∀ u : Fin 1024, u.val / 64 = 9 → ∀ n < (11 : ℕ),
    (∑ w ∈ subs u, if compc w.val u.val = true then tb (W n) (tabT n) w.val else 0) =
      tb (W (n + 1)) (tabT (n + 1)) u.val := by
  decide +kernel

theorem chunk_10 : ∀ u : Fin 1024, u.val / 64 = 10 → ∀ n < (11 : ℕ),
    (∑ w ∈ subs u, if compc w.val u.val = true then tb (W n) (tabT n) w.val else 0) =
      tb (W (n + 1)) (tabT (n + 1)) u.val := by
  decide +kernel

theorem chunk_11 : ∀ u : Fin 1024, u.val / 64 = 11 → ∀ n < (11 : ℕ),
    (∑ w ∈ subs u, if compc w.val u.val = true then tb (W n) (tabT n) w.val else 0) =
      tb (W (n + 1)) (tabT (n + 1)) u.val := by
  decide +kernel

theorem chunk_12 : ∀ u : Fin 1024, u.val / 64 = 12 → ∀ n < (11 : ℕ),
    (∑ w ∈ subs u, if compc w.val u.val = true then tb (W n) (tabT n) w.val else 0) =
      tb (W (n + 1)) (tabT (n + 1)) u.val := by
  decide +kernel

theorem chunk_13 : ∀ u : Fin 1024, u.val / 64 = 13 → ∀ n < (11 : ℕ),
    (∑ w ∈ subs u, if compc w.val u.val = true then tb (W n) (tabT n) w.val else 0) =
      tb (W (n + 1)) (tabT (n + 1)) u.val := by
  decide +kernel

theorem chunk_14 : ∀ u : Fin 1024, u.val / 64 = 14 → ∀ n < (11 : ℕ),
    (∑ w ∈ subs u, if compc w.val u.val = true then tb (W n) (tabT n) w.val else 0) =
      tb (W (n + 1)) (tabT (n + 1)) u.val := by
  decide +kernel

theorem chunk_15 : ∀ u : Fin 1024, u.val / 64 = 15 → ∀ n < (11 : ℕ),
    (∑ w ∈ subs u, if compc w.val u.val = true then tb (W n) (tabT n) w.val else 0) =
      tb (W (n + 1)) (tabT (n + 1)) u.val := by
  decide +kernel

theorem step_all (n : ℕ) (hn : n < 11) (u : Fin 1024) :
    (∑ w ∈ subs u, if compc w.val u.val = true then tb (W n) (tabT n) w.val else 0) =
      tb (W (n + 1)) (tabT (n + 1)) u.val := by
  have hu := u.isLt
  obtain ⟨c, hc⟩ : ∃ c, u.val / 64 = c := ⟨_, rfl⟩
  have hc2 : c < 16 := by omega
  interval_cases c
  · exact chunk_0 u hc n hn
  · exact chunk_1 u hc n hn
  · exact chunk_2 u hc n hn
  · exact chunk_3 u hc n hn
  · exact chunk_4 u hc n hn
  · exact chunk_5 u hc n hn
  · exact chunk_6 u hc n hn
  · exact chunk_7 u hc n hn
  · exact chunk_8 u hc n hn
  · exact chunk_9 u hc n hn
  · exact chunk_10 u hc n hn
  · exact chunk_11 u hc n hn
  · exact chunk_12 u hc n hn
  · exact chunk_13 u hc n hn
  · exact chunk_14 u hc n hn
  · exact chunk_15 u hc n hn

theorem G_eq_T (n : ℕ) (hn : n ≤ 11) : ∀ u : Fin 1024, G n u = tb (W n) (tabT n) u.val := by
  induction n with
  | zero => exact base_T
  | succ n ih =>
    intro u
    rw [G_succ]
    have ih' := ih (by omega)
    simp only [ih']
    exact step_all n (by omega) u

theorem tab_base : ∀ u : Fin 1024,
    tb (W 11) (tabT 11) u.val + 55 * tb (W 9) (tabT 9) u.val + 330 * tb (W 7) (tabT 7) u.val + 462 * tb (W 5) (tabT 5) u.val + 165 * tb (W 3) (tabT 3) u.val + 11 * tb (W 1) (tabT 1) u.val =
      11 * tb (W 10) (tabT 10) u.val + 165 * tb (W 8) (tabT 8) u.val + 462 * tb (W 6) (tabT 6) u.val + 330 * tb (W 4) (tabT 4) u.val + 55 * tb (W 2) (tabT 2) u.val + tb (W 0) (tabT 0) u.val := by
  decide +kernel

theorem G_base : ∀ u : Fin 1024,
    G 11 u + 55 * G 9 u + 330 * G 7 u + 462 * G 5 u + 165 * G 3 u + 11 * G 1 u =
      11 * G 10 u + 165 * G 8 u + 462 * G 6 u + 330 * G 4 u + 55 * G 2 u + G 0 u := by
  intro u
  rw [G_eq_T 11 (by norm_num) u, G_eq_T 10 (by norm_num) u, G_eq_T 9 (by norm_num) u, G_eq_T 8 (by norm_num) u, G_eq_T 7 (by norm_num) u, G_eq_T 6 (by norm_num) u, G_eq_T 5 (by norm_num) u, G_eq_T 4 (by norm_num) u, G_eq_T 3 (by norm_num) u, G_eq_T 2 (by norm_num) u, G_eq_T 1 (by norm_num) u, G_eq_T 0 (by norm_num) u]
  exact tab_base u

theorem G_rec (m : ℕ) : ∀ u : Fin 1024,
    G (m + 11) u + 55 * G (m + 9) u + 330 * G (m + 7) u + 462 * G (m + 5) u + 165 * G (m + 3) u + 11 * G (m + 1) u =
      11 * G (m + 10) u + 165 * G (m + 8) u + 462 * G (m + 6) u + 330 * G (m + 4) u + 55 * G (m + 2) u + G m u := by
  induction m with
  | zero => exact G_base
  | succ m ih =>
    intro u
    rw [show m + 1 + 2 = (m + 2) + 1 by omega, show m + 1 + 3 = (m + 3) + 1 by omega, show m + 1 + 4 = (m + 4) + 1 by omega, show m + 1 + 5 = (m + 5) + 1 by omega, show m + 1 + 6 = (m + 6) + 1 by omega, show m + 1 + 7 = (m + 7) + 1 by omega, show m + 1 + 8 = (m + 8) + 1 by omega, show m + 1 + 9 = (m + 9) + 1 by omega, show m + 1 + 10 = (m + 10) + 1 by omega, show m + 1 + 11 = (m + 11) + 1 by omega]
    rw [G_succ (m + 11), G_succ (m + 9), G_succ (m + 7), G_succ (m + 5), G_succ (m + 3), G_succ (m + 1), G_succ (m + 10), G_succ (m + 8), G_succ (m + 6), G_succ (m + 4), G_succ (m + 2), G_succ m]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs
    · exact ih w
    · rfl

theorem a_rec (m : ℕ) :
    a (m + 11) + 55 * a (m + 9) + 330 * a (m + 7) + 462 * a (m + 5) + 165 * a (m + 3) + 11 * a (m + 1) =
      11 * a (m + 10) + 165 * a (m + 8) + 462 * a (m + 6) + 330 * a (m + 4) + 55 * a (m + 2) + a m := by
  simp only [a_eq_G]
  exact_mod_cast G_rec m 1023

theorem G_vals : G 1 1023 = 21 ∧ G 2 1023 = 4030 ∧ G 3 1023 = 132054 ∧ G 4 1023 = 1800040 ∧ G 5 1023 = 14492075 ∧ G 6 1023 = 82072086 ∧ G 7 1023 = 361440380 ∧ G 8 1023 = 1318262304 ∧ G 9 1023 = 4153110705 ∧ G 10 1023 = 11640299550 ∧ G 11 1023 = 29654571826 := by
  rw [G_eq_T 1 (by norm_num), G_eq_T 2 (by norm_num), G_eq_T 3 (by norm_num), G_eq_T 4 (by norm_num), G_eq_T 5 (by norm_num), G_eq_T 6 (by norm_num), G_eq_T 7 (by norm_num), G_eq_T 8 (by norm_num), G_eq_T 9 (by norm_num), G_eq_T 10 (by norm_num), G_eq_T 11 (by norm_num)]
  decide +kernel

theorem a_vals : a 1 = 21 ∧ a 2 = 4030 ∧ a 3 = 132054 ∧ a 4 = 1800040 ∧ a 5 = 14492075 ∧ a 6 = 82072086 ∧ a 7 = 361440380 ∧ a 8 = 1318262304 ∧ a 9 = 4153110705 ∧ a 10 = 11640299550 ∧ a 11 = 29654571826 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := G_vals
  simp only [a_eq_G, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
  norm_num

theorem recurrence (n : ℕ) (hn : 12 ≤ n) :
    (a n : ℚ) = 11 * a (n - 1) - 55 * a (n - 2) + 165 * a (n - 3) - 330 * a (n - 4) + 462 * a (n - 5) - 462 * a (n - 6) + 330 * a (n - 7) - 165 * a (n - 8) + 55 * a (n - 9) - 11 * a (n - 10) + a (n - 11) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 11 := ⟨n - 11, by omega⟩
  have h := a_rec m
  have hq : ((a (m + 11) + 55 * a (m + 9) + 330 * a (m + 7) + 462 * a (m + 5) + 165 * a (m + 3) + 11 * a (m + 1) : ℤ) : ℚ) =
      ((11 * a (m + 10) + 165 * a (m + 8) + 462 * a (m + 6) + 330 * a (m + 4) + 55 * a (m + 2) + a m : ℤ) : ℚ) := by
    rw [h]
  push_cast at hq
  rw [show m + 11 - 1 = (m + 10) by omega, show m + 11 - 2 = (m + 9) by omega, show m + 11 - 3 = (m + 8) by omega, show m + 11 - 4 = (m + 7) by omega, show m + 11 - 5 = (m + 6) by omega, show m + 11 - 6 = (m + 5) by omega, show m + 11 - 7 = (m + 4) by omega, show m + 11 - 8 = (m + 3) by omega, show m + 11 - 9 = (m + 2) by omega, show m + 11 - 10 = (m + 1) by omega, show m + 11 - 11 = m by omega]
  linarith

open PowerSeries in
theorem gen_fun :
    PowerSeries.mk (fun n => if n < 1 then 0 else (a n : ℚ)) * ((1 - X) ^ 11 : PowerSeries ℚ) =
      X * (21 + 3799 * X + 88879 * X ^ 2 + 565631 * X ^ 3 + 1296585 * X ^ 4 + 1192749 * X ^ 5 + 430621 * X ^ 6 + 49661 * X ^ 7 + 854 * X ^ 8) := by
  set F : ℕ → ℚ := fun n => if n < 1 then 0 else (a n : ℚ) with hF
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11⟩ := a_vals
  have key : PowerSeries.mk F * (1 - X) ^ 11 =
      C 1 * (PowerSeries.mk F * X ^ 0) - C 11 * (PowerSeries.mk F * X ^ 1) + C 55 * (PowerSeries.mk F * X ^ 2) - C 165 * (PowerSeries.mk F * X ^ 3) + C 330 * (PowerSeries.mk F * X ^ 4) - C 462 * (PowerSeries.mk F * X ^ 5) + C 462 * (PowerSeries.mk F * X ^ 6) - C 330 * (PowerSeries.mk F * X ^ 7) + C 165 * (PowerSeries.mk F * X ^ 8) - C 55 * (PowerSeries.mk F * X ^ 9) + C 11 * (PowerSeries.mk F * X ^ 10) - C 1 * (PowerSeries.mk F * X ^ 11) := by
    simp only [map_one, map_ofNat]
    ring
  have hrhs : (X * (21 + 3799 * X + 88879 * X ^ 2 + 565631 * X ^ 3 + 1296585 * X ^ 4 + 1192749 * X ^ 5 + 430621 * X ^ 6 + 49661 * X ^ 7 + 854 * X ^ 8) : ℚ⟦X⟧) =
      C 21 * X ^ 1 + C 3799 * X ^ 2 + C 88879 * X ^ 3 + C 565631 * X ^ 4 + C 1296585 * X ^ 5 + C 1192749 * X ^ 6 + C 430621 * X ^ 7 + C 49661 * X ^ 8 + C 854 * X ^ 9 := by
    simp only [map_ofNat, map_one]
    ring
  rw [key, hrhs]
  ext k
  simp only [map_sub, map_add, coeff_C_mul_X_pow]
  simp only [coeff_C_mul, coeff_mul_X_pow', coeff_mk]
  by_cases hk : k < 12
  · interval_cases k <;> norm_num [hF, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 12 := ⟨k - 12, by omega⟩
    have hr := recurrence (j + 12) (by omega)
    simp only [show j + 12 - 1 = j + 11 by omega, show j + 12 - 2 = j + 10 by omega, show j + 12 - 3 = j + 9 by omega, show j + 12 - 4 = j + 8 by omega, show j + 12 - 5 = j + 7 by omega, show j + 12 - 6 = j + 6 by omega, show j + 12 - 7 = j + 5 by omega, show j + 12 - 8 = j + 4 by omega, show j + 12 - 9 = j + 3 by omega, show j + 12 - 10 = j + 2 by omega, show j + 12 - 11 = j + 1 by omega] at hr
    simp only [show 0 ≤ j + 12 by omega,
      show 1 ≤ j + 12 by omega,
      show 2 ≤ j + 12 by omega,
      show 3 ≤ j + 12 by omega,
      show 4 ≤ j + 12 by omega,
      show 5 ≤ j + 12 by omega,
      show 6 ≤ j + 12 by omega,
      show 7 ≤ j + 12 by omega,
      show 8 ≤ j + 12 by omega,
      show 9 ≤ j + 12 by omega,
      show 10 ≤ j + 12 by omega,
      show 11 ≤ j + 12 by omega,
      show j + 12 - 0 = j + 12 by omega,
      show j + 12 - 1 = j + 11 by omega,
      show j + 12 - 2 = j + 10 by omega,
      show j + 12 - 3 = j + 9 by omega,
      show j + 12 - 4 = j + 8 by omega,
      show j + 12 - 5 = j + 7 by omega,
      show j + 12 - 6 = j + 6 by omega,
      show j + 12 - 7 = j + 5 by omega,
      show j + 12 - 8 = j + 4 by omega,
      show j + 12 - 9 = j + 3 by omega,
      show j + 12 - 10 = j + 2 by omega,
      show j + 12 - 11 = j + 1 by omega,
      show ¬ (j + 12 = 1) by omega,
      show ¬ (j + 12 = 2) by omega,
      show ¬ (j + 12 = 3) by omega,
      show ¬ (j + 12 = 4) by omega,
      show ¬ (j + 12 = 5) by omega,
      show ¬ (j + 12 = 6) by omega,
      show ¬ (j + 12 = 7) by omega,
      show ¬ (j + 12 = 8) by omega,
      show ¬ (j + 12 = 9) by omega,
      show ¬ (j + 12 < 1) by omega,
      show ¬ (j + 11 < 1) by omega,
      show ¬ (j + 10 < 1) by omega,
      show ¬ (j + 9 < 1) by omega,
      show ¬ (j + 8 < 1) by omega,
      show ¬ (j + 7 < 1) by omega,
      show ¬ (j + 6 < 1) by omega,
      show ¬ (j + 5 < 1) by omega,
      show ¬ (j + 4 < 1) by omega,
      show ¬ (j + 3 < 1) by omega,
      show ¬ (j + 2 < 1) by omega,
      show ¬ (j + 1 < 1) by omega,
      if_true, if_false, hF]
    linarith

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a250064.main :=
  ⟨OMA.Helpers.gen_fun, OMA.Helpers.recurrence⟩

