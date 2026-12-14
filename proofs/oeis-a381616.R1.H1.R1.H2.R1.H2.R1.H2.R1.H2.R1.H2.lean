import OMAReductions.R_oeis_a381616_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a381616.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @Zac0dev

namespace A381616Certificate

open OMA.S_oeis_a381616

def Eligible (history : List ℕ) (m : ℕ) : Prop :=
  0 < m ∧ m ∉ history ∧
    ∀ i < min m history.length, Nat.Coprime m (history.getD i 0)

/-- The last one-based position occupied by a multiple of each prime, or zero. -/
def LastFactors (history : List ℕ) (last : ℕ → ℕ) : Prop :=
  ∀ p : ℕ, p.Prime →
    (∀ i < history.length, p ∣ history.getD i 0 → history.length - i ≤ last p) ∧
    (last p = 0 ∨ ∃ i < history.length, p ∣ history.getD i 0 ∧ last p = history.length - i)

theorem LastFactors.congr_prime {history : List ℕ} {a b : ℕ → ℕ}
    (valid : LastFactors history a) (agree : ∀ p : ℕ, p.Prime → a p = b p) :
    LastFactors history b := by
  intro p hp
  rw [← agree p hp]
  exact valid p hp

theorem eligible_iff_deadline {history : List ℕ} {last : ℕ → ℕ} (h : LastFactors history last)
    (m : ℕ) : Eligible history m ↔
      0 < m ∧ m ∉ history ∧ ∀ p : ℕ, p.Prime → p ∣ m → last p = 0 ∨ last p + m ≤ history.length := by
  constructor
  · rintro ⟨hm, hu, hc⟩
    refine ⟨hm, hu, fun p hp hd => ?_⟩
    rcases (h p hp).2 with hz | ⟨i, hi, hdiv, he⟩
    · exact Or.inl hz
    · right
      by_contra! hlate
      have hit : i < min m history.length := by apply lt_min <;> omega
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hd, hdiv⟩) (hc i hit)
  · rintro ⟨hm, hu, hcheck⟩
    refine ⟨hm, hu, fun i hi => ?_⟩
    by_contra hc
    obtain ⟨p, hp, hd, hdiv⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hl := (lt_min_iff.mp hi).2
    have hlast := (h p hp).1 i hl hdiv
    rcases hcheck p hp hd with hz | htime <;> omega

theorem lastFactors_cons {history : List ℕ} {last : ℕ → ℕ} (h : LastFactors history last)
    (value : ℕ) : LastFactors (value :: history)
      (fun p => if p ∣ value then history.length + 1 else last p) := by
  intro p hp
  by_cases hv : p ∣ value
  · simp only [hv, if_true, List.length_cons]
    exact ⟨fun i _ _ => Nat.sub_le _ _, Or.inr ⟨0, by omega, by simpa using hv, by simp⟩⟩
  · simp only [hv, if_false, List.length_cons]
    constructor
    · intro i hi hd
      cases i with
      | zero => exact (hv (by simpa using hd)).elim
      | succ i =>
        have hl := (h p hp).1 i (by omega) (by simpa using hd)
        omega
    · rcases (h p hp).2 with hz | ⟨i, hi, hd, he⟩
      · exact Or.inl hz
      · exact Or.inr ⟨i + 1, by omega, by simpa using hd, by omega⟩

/-- A candidate is prohibited until the indexed history entry leaves its window. -/
def BlockedUntil (history : List ℕ) (m deadline : ℕ) : Prop :=
  ∀ newer : List ℕ, (newer ++ history).length < deadline → ¬ Eligible (newer ++ history) m

theorem blockedUntil_of_index {history : List ℕ} {m i : ℕ} (hi : i < history.length)
    (hc : ¬ Nat.Coprime m (history.getD i 0)) : BlockedUntil history m (history.length - i + m) := by
  intro newer ht hel
  rw [List.length_append] at ht
  have hidx : newer.length + i < min m (newer ++ history).length := by
    rw [List.length_append]
    apply lt_min <;> omega
  have hd := hel.2.2 (newer.length + i) hidx
  rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left] at hd
  exact hc hd

theorem BlockedUntil.cons {history : List ℕ} {m deadline : ℕ} (h : BlockedUntil history m deadline)
    (value : ℕ) : BlockedUntil (value :: history) m deadline := by
  intro newer ht
  simpa only [List.append_assoc, List.singleton_append] using h (newer ++ [value]) (by
    simpa only [List.append_assoc, List.singleton_append] using ht)

theorem build_succ_of_least {n m : ℕ} (h : Eligible (build n) m)
    (least : ∀ k < m, ¬ Eligible (build n) k) : build (n + 1) = m :: build n := by
  change sInf {x | Eligible (build n) x} :: build n = m :: build n
  congr 1
  apply le_antisymm (Nat.sInf_le h)
  by_contra! hlt
  exact least _ hlt (Nat.sInf_mem (s := {x | Eligible (build n) x}) ⟨m, h⟩)

/-- All smaller positive candidates can be discharged by use or by a live deadline. -/
theorem build_succ_of_classified {n m : ℕ} (h : Eligible (build n) m)
    (classified : ∀ k, 0 < k → k < m → k ∈ build n ∨
      ∃ deadline, (build n).length < deadline ∧ BlockedUntil (build n) k deadline) :
    build (n + 1) = m :: build n := by
  apply build_succ_of_least h
  intro k hk hel
  rcases classified k hel.1 hk with used | ⟨deadline, htime, hblocked⟩
  · exact hel.2.1 used
  · exact hblocked [] (by simpa using htime) (by simpa using hel)

/-- Every positive integer below the frontier is used or has a recorded deadline.
An expired deadline remains a valid record but cannot justify skipping a candidate. -/
def Covered (history : List ℕ) (frontier : ℕ) (due : ℕ → ℕ) : Prop :=
  ∀ k, 0 < k → k < frontier → k ∈ history ∨ BlockedUntil history k (due k)

theorem covered_one (history : List ℕ) (due : ℕ → ℕ) : Covered history 1 due := by
  intro k hk hf
  omega

theorem Covered.defer {history : List ℕ} {frontier m deadline : ℕ} {due : ℕ → ℕ}
    (h : Covered history frontier due) (hm : m ≤ frontier)
    (blocked : BlockedUntil history m deadline) :
    Covered history (max frontier (m + 1)) (Function.update due m deadline) := by
  intro k hk hf
  by_cases he : k = m
  · subst k
    exact Or.inr (by simpa using blocked)
  · have hlt : k < frontier := by omega
    simpa [Function.update_of_ne he] using h k hk hlt

theorem Covered.take {history : List ℕ} {frontier m : ℕ} {due : ℕ → ℕ}
    (h : Covered history frontier due) (hm : m ≤ frontier) :
    Covered (m :: history) (max frontier (m + 1)) due := by
  intro k hk hf
  by_cases he : k = m
  · subst k
    exact Or.inl List.mem_cons_self
  · have hlt : k < frontier := by omega
    rcases h k hk hlt with used | blocked
    · exact Or.inl (List.mem_cons_of_mem _ used)
    · exact Or.inr (blocked.cons m)

theorem build_succ_of_covered {n m frontier : ℕ} {due : ℕ → ℕ}
    (h : Eligible (build n) m) (covered : Covered (build n) frontier due)
    (hm : m ≤ frontier)
    (live : ∀ k, 0 < k → k < m → k ∉ build n → (build n).length < due k) :
    build (n + 1) = m :: build n := by
  apply build_succ_of_classified h
  intro k hk hkm
  rcases covered k hk (lt_of_lt_of_le hkm hm) with used | blocked
  · exact Or.inl used
  · by_cases used : k ∈ build n
    · exact Or.inl used
    · exact Or.inr ⟨due k, live k hk hkm used, blocked⟩

/-- Deadlines on a power-of-two interval, with uniform subintervals compressed. -/
inductive DeadlineTree where
  | uniform (due : ℕ)
  | split (least : ℕ) (left right : DeadlineTree)
  deriving DecidableEq

namespace DeadlineTree

def least : DeadlineTree → ℕ
  | .uniform due => due
  | .split due _ _ => due

def lookup : ℕ → DeadlineTree → ℕ → ℕ
  | _, .uniform due, _ => due
  | 0, .split due _ _, _ => due
  | depth + 1, .split _ left right, i =>
    if i < 2 ^ depth then left.lookup depth i else right.lookup depth (i - 2 ^ depth)

def Valid : ℕ → DeadlineTree → Prop
  | _, .uniform _ => True
  | 0, .split _ _ _ => False
  | depth + 1, .split due left right =>
    due = min left.least right.least ∧ left.Valid depth ∧ right.Valid depth

def first : ℕ → DeadlineTree → ℕ → ℕ
  | depth, .uniform due, time => if due ≤ time then 0 else 2 ^ depth
  | 0, .split due _ _, time => if due ≤ time then 0 else 1
  | depth + 1, .split _ left right, time =>
    if left.least ≤ time then left.first depth time
    else 2 ^ depth + right.first depth time

theorem least_le_lookup {depth : ℕ} {tree : DeadlineTree} (valid : tree.Valid depth) (i : ℕ) :
    tree.least ≤ tree.lookup depth i := by
  induction depth generalizing tree i with
  | zero => cases tree <;> simp [Valid, least, lookup] at *
  | succ depth ih =>
    cases tree with
    | uniform => simp [least, lookup]
    | split due left right =>
      obtain ⟨rfl, hl, hr⟩ := valid
      change min left.least right.least ≤ (if i < 2 ^ depth then left.lookup depth i
        else right.lookup depth (i - 2 ^ depth))
      split
      · exact le_trans (min_le_left _ _) (ih hl i)
      · exact le_trans (min_le_right _ _) (ih hr (i - 2 ^ depth))

theorem first_le_size {depth : ℕ} {tree : DeadlineTree} (valid : tree.Valid depth) (time : ℕ) :
    tree.first depth time ≤ 2 ^ depth := by
  induction depth generalizing tree with
  | zero =>
    cases tree with
    | uniform => simp only [first]; split <;> simp
    | split => exact False.elim valid
  | succ depth ih =>
    cases tree with
    | uniform => simp only [first]; split <;> simp
    | split due left right =>
      obtain ⟨_, hl, hr⟩ := valid
      simp only [first, pow_succ]
      split
      · have := ih hl
        omega
      · have := ih hr
        omega

theorem before_first {depth : ℕ} {tree : DeadlineTree} (valid : tree.Valid depth) {i time : ℕ}
    (hi : i < tree.first depth time) : time < tree.lookup depth i := by
  induction depth generalizing tree i with
  | zero =>
    cases tree with
    | uniform due =>
      by_cases h : due ≤ time <;> simp_all [first, lookup]
    | split => exact False.elim valid
  | succ depth ih =>
    cases tree with
    | uniform due =>
      by_cases h : due ≤ time <;> simp_all [first, lookup]
    | split due left right =>
      obtain ⟨_, hl, hr⟩ := valid
      simp only [first] at hi
      simp only [lookup]
      split at hi
      · rw [if_pos (lt_of_lt_of_le hi (first_le_size hl time))]
        exact ih hl hi
      · split
        · exact lt_of_lt_of_le (Nat.lt_of_not_ge (by assumption)) (least_le_lookup hl i)
        · exact ih hr (by omega)

private def children : DeadlineTree → DeadlineTree × DeadlineTree
  | .uniform due => (.uniform due, .uniform due)
  | .split _ left right => (left, right)

private def join (left right : DeadlineTree) : DeadlineTree :=
  .split (min left.least right.least) left right

private theorem lookup_children (tree : DeadlineTree) (depth i : ℕ) :
    tree.lookup (depth + 1) i =
      if i < 2 ^ depth then tree.children.1.lookup depth i
      else tree.children.2.lookup depth (i - 2 ^ depth) := by
  cases tree <;> simp [lookup, children]

private theorem valid_children {tree : DeadlineTree} {depth : ℕ}
    (valid : tree.Valid (depth + 1)) :
    tree.children.1.Valid depth ∧ tree.children.2.Valid depth := by
  cases tree with
  | uniform => cases depth <;> simp [Valid, children]
  | split => exact valid.2

def set : ℕ → DeadlineTree → ℕ → ℕ → DeadlineTree
  | 0, _, _, due => .uniform due
  | depth + 1, tree, i, due =>
    if i < 2 ^ depth then join (tree.children.1.set depth i due) tree.children.2
    else join tree.children.1 (tree.children.2.set depth (i - 2 ^ depth) due)

theorem valid_set {depth : ℕ} {tree : DeadlineTree} (valid : tree.Valid depth) (i due : ℕ) :
    (tree.set depth i due).Valid depth := by
  induction depth generalizing tree i with
  | zero => trivial
  | succ depth ih =>
    obtain ⟨hl, hr⟩ := valid_children valid
    simp only [set]
    split
    · exact ⟨rfl, ih hl i, hr⟩
    · exact ⟨rfl, hl, ih hr (i - 2 ^ depth)⟩

theorem lookup_set {depth : ℕ} (tree : DeadlineTree) {i j : ℕ}
    (hi : i < 2 ^ depth) (hj : j < 2 ^ depth) (due : ℕ) :
    (tree.set depth i due).lookup depth j = if j = i then due else tree.lookup depth j := by
  induction depth generalizing tree i j with
  | zero =>
    simp at hi hj
    simp [hi, hj, set, lookup]
  | succ depth ih =>
    rw [lookup_children tree]
    simp only [set]
    by_cases hil : i < 2 ^ depth <;> by_cases hjl : j < 2 ^ depth
    · simp [hil, hjl, join, lookup, ih _ hil hjl]
    · have hne : j ≠ i := by omega
      simp [hil, hjl, hne, join, lookup]
    · have hne : j ≠ i := by omega
      simp [hil, hjl, hne, join, lookup]
    · rw [pow_succ] at hi hj
      have hir : i - 2 ^ depth < 2 ^ depth := by omega
      have hjr : j - 2 ^ depth < 2 ^ depth := by omega
      have he : j - 2 ^ depth = i - 2 ^ depth ↔ j = i := by omega
      simp [hil, hjl, join, lookup, ih _ hir hjr, he]

theorem first_lt_size_of_ready {depth : ℕ} {tree : DeadlineTree} (valid : tree.Valid depth)
    {time : ℕ} (ready : tree.least ≤ time) : tree.first depth time < 2 ^ depth := by
  induction depth generalizing tree with
  | zero => cases tree <;> simp_all [Valid, least, first]
  | succ depth ih =>
    cases tree with
    | uniform due => simp_all [least, first]
    | split due left right =>
      obtain ⟨rfl, hl, hr⟩ := valid
      change min left.least right.least ≤ time at ready
      simp only [first, pow_succ]
      split
      · have := ih hl (by assumption)
        omega
      · have hright : right.least ≤ time := (min_le_iff.mp ready).resolve_left (by assumption)
        have := ih hr hright
        omega

theorem first_ready {depth : ℕ} {tree : DeadlineTree} (valid : tree.Valid depth) {time : ℕ}
    (inside : tree.first depth time < 2 ^ depth) :
    tree.lookup depth (tree.first depth time) ≤ time := by
  induction depth generalizing tree with
  | zero =>
    cases tree with
    | uniform due =>
      by_cases h : due ≤ time <;> simp_all [first, lookup]
    | split => exact False.elim valid
  | succ depth ih =>
    cases tree with
    | uniform due =>
      by_cases h : due ≤ time <;> simp_all [first, lookup]
    | split due left right =>
      obtain ⟨_, hl, hr⟩ := valid
      simp only [first] at inside ⊢
      by_cases h : left.least ≤ time
      · rw [if_pos h] at inside ⊢
        have hex := first_lt_size_of_ready hl h
        simpa [lookup, hex] using ih hl hex
      · rw [if_neg h] at inside ⊢
        have hex : right.first depth time < 2 ^ depth := by
          rw [pow_succ] at inside
          omega
        have hidx : ¬ 2 ^ depth + right.first depth time < 2 ^ depth := by omega
        simpa [lookup, hidx] using ih hr hex

/-- Return the first ready index and an update that uses the same search path. -/
def prepare : ℕ → DeadlineTree → ℕ → ℕ × (ℕ → DeadlineTree)
  | depth, .uniform due, time =>
    (if due ≤ time then 0 else 2 ^ depth, fun value => set depth (.uniform due) 0 value)
  | 0, .split due left right, time =>
    (if due ≤ time then 0 else 1, fun value => set 0 (.split due left right) 0 value)
  | depth + 1, .split _ left right, time =>
    if left.least ≤ time then
      let ready := left.prepare depth time
      (ready.1, fun value => join (ready.2 value) right)
    else
      let ready := right.prepare depth time
      (2 ^ depth + ready.1, fun value => join left (ready.2 value))

theorem prepare_first (tree : DeadlineTree) (depth time : ℕ) :
    (tree.prepare depth time).1 = tree.first depth time := by
  induction depth generalizing tree with
  | zero => cases tree <;> rfl
  | succ depth ih =>
    cases tree with
    | uniform => rfl
    | split due left right =>
      simp only [prepare, first]
      split <;> simp only [ih]

theorem prepare_update {tree : DeadlineTree} {depth time : ℕ} (valid : tree.Valid depth)
    (ready : tree.first depth time < 2 ^ depth) :
    (tree.prepare depth time).2 = tree.set depth (tree.first depth time) := by
  funext value
  induction depth generalizing tree with
  | zero =>
    cases tree with
    | uniform => rfl
    | split => exact False.elim valid
  | succ depth ih =>
    cases tree with
    | uniform due =>
      have h : due ≤ time := by by_contra hn; simp [first, hn] at ready
      simp only [prepare, first, if_pos h]
    | split due left right =>
      obtain ⟨_, hl, hr⟩ := valid
      by_cases h : left.least ≤ time
      · have hi := first_lt_size_of_ready hl h
        simp only [prepare, first, if_pos h, set, children, if_pos hi]
        rw [ih hl hi]
      · have hi : right.first depth time < 2 ^ depth := by
          simp only [first, if_neg h, pow_succ] at ready
          omega
        have hn : ¬ 2 ^ depth + right.first depth time < 2 ^ depth := by omega
        simp only [prepare, first, if_neg h, set, children, if_neg hn, Nat.add_sub_cancel_left]
        rw [ih hr hi]

/-- The mask identifies nonzero leaves. Saturated leaves use the limit without
consuming a digit, and the remaining leaves store offsets in a fixed radix. -/
private def unpackSnapshot (offset limit radix : ℕ) : ℕ → ℕ → ℕ → ℕ → DeadlineTree × ℕ
  | 0, mask, saturated, word =>
    if mask = 0 then (.uniform 0, word)
    else if saturated ≠ 0 then (.uniform limit, word)
    else (.uniform (offset + word % radix), word / radix)
  | depth + 1, mask, saturated, word =>
    if mask = 0 then (.uniform 0, word)
    else
      let half := 2 ^ (2 ^ depth)
      let left := unpackSnapshot offset limit radix depth (mask % half) (saturated % half) word
      let right := unpackSnapshot offset limit radix depth (mask / half) (saturated / half) left.2
      (join left.1 right.1, right.2)

def snapshotBlock (depth packed : ℕ) : DeadlineTree :=
  let radix := 2 ^ (2 ^ depth)
  (unpackSnapshot 0 0 262144 depth (packed % radix) 0 (packed / radix)).1

def boundedSnapshotBlock (depth packed offset limit digitRadix : ℕ) : DeadlineTree :=
  let radix := 2 ^ (2 ^ depth)
  (unpackSnapshot offset limit digitRadix depth (packed % radix)
    (packed / radix % radix) (packed / radix / radix)).1

private theorem unpackSnapshot_valid (offset limit radix depth mask saturated word : ℕ) :
    (unpackSnapshot offset limit radix depth mask saturated word).1.Valid depth := by
  induction depth generalizing mask saturated word with
  | zero =>
    simp only [unpackSnapshot]
    split <;> try trivial
    split <;> trivial
  | succ depth ih =>
    simp only [unpackSnapshot]
    split
    · trivial
    · exact ⟨rfl, ih _ _ _, ih _ _ _⟩

theorem snapshotBlock_valid (depth packed : ℕ) : (snapshotBlock depth packed).Valid depth :=
  unpackSnapshot_valid _ _ _ _ _ _ _

/-- A decoded block paired with kernel evidence for the original packed word. -/
def ComputedSnapshotBlock (depth packed : ℕ) :=
  { tree : DeadlineTree // snapshotBlock depth packed = tree }

theorem ComputedSnapshotBlock.valid {depth packed : ℕ} (block : ComputedSnapshotBlock depth packed) :
    block.val.Valid depth := block.property ▸ snapshotBlock_valid depth packed

end DeadlineTree

theorem build_succ_of_tree {n m depth : ℕ} {tree : DeadlineTree}
    (valid : tree.Valid depth) (h : Eligible (build n) m)
    (ready : m - 1 = tree.first depth (build n).length)
    (covered : Covered (build n) m (fun k => tree.lookup depth (k - 1))) :
    build (n + 1) = m :: build n := by
  apply build_succ_of_covered h covered le_rfl
  intro k hk hkm _
  apply DeadlineTree.before_first valid
  omega

/-- Index zero represents candidate one. Used values carry a deadline at least
as large as the replay limit. Untested values start with deadline zero. -/
def ReplayValid (depth limit : ℕ) (history : List ℕ) (tree : DeadlineTree) : Prop :=
  tree.Valid depth ∧ ∀ i < 2 ^ depth,
    (i + 1 ∈ history → limit ≤ tree.lookup depth i) ∧
    (i + 1 ∉ history → BlockedUntil history (i + 1) (tree.lookup depth i))

theorem replay_empty (depth limit : ℕ) : ReplayValid depth limit [] (.uniform 0) := by
  constructor
  · cases depth <;> trivial
  · intro i hi
    constructor
    · simp
    · intro _ newer ht
      cases depth <;> simp [DeadlineTree.lookup] at ht

theorem ReplayValid.defer {depth limit i deadline : ℕ} {history : List ℕ}
    {tree : DeadlineTree} (valid : ReplayValid depth limit history tree)
    (hi : i < 2 ^ depth) (unused : i + 1 ∉ history)
    (blocked : BlockedUntil history (i + 1) deadline) :
    ReplayValid depth limit history (tree.set depth i deadline) := by
  refine ⟨tree.valid_set valid.1 i deadline, fun j hj => ?_⟩
  rw [tree.lookup_set hi hj]
  by_cases he : j = i
  · subst j
    simp [unused, blocked]
  · simpa [he] using valid.2 j hj

theorem ReplayValid.take {depth limit i : ℕ} {history : List ℕ} {tree : DeadlineTree}
    (valid : ReplayValid depth limit history tree) (hi : i < 2 ^ depth) :
    ReplayValid depth limit ((i + 1) :: history) (tree.set depth i limit) := by
  refine ⟨tree.valid_set valid.1 i limit, fun j hj => ?_⟩
  rw [tree.lookup_set hi hj]
  by_cases he : j = i
  · subst j
    simp
  · have hne : j + 1 ≠ i + 1 := by omega
    rw [if_neg he, List.mem_cons, or_iff_right hne]
    exact ⟨(valid.2 j hj).1, fun h => ((valid.2 j hj).2 h).cons (i + 1)⟩

theorem ReplayValid.first_unused {depth limit : ℕ} {history : List ℕ} {tree : DeadlineTree}
    (valid : ReplayValid depth limit history tree) (ht : history.length < limit)
    (hi : tree.first depth history.length < 2 ^ depth) :
    tree.first depth history.length + 1 ∉ history := by
  intro used
  have hd := (valid.2 _ hi).1 used
  have hr := DeadlineTree.first_ready valid.1 hi
  omega

theorem ReplayValid.build_succ {depth limit n i : ℕ} {tree : DeadlineTree}
    (valid : ReplayValid depth limit (build n) tree) (hi : i < 2 ^ depth)
    (first : i = tree.first depth (build n).length) (eligible : Eligible (build n) (i + 1)) :
    build (n + 1) = (i + 1) :: build n := by
  apply build_succ_of_tree valid.1 eligible (by simpa using first)
  intro k hk hki
  by_cases h : k ∈ build n
  · exact Or.inl h
  · have hidx : k - 1 < 2 ^ depth := by omega
    have he : k - 1 + 1 = k := by omega
    exact Or.inr (by simpa only [he] using (valid.2 (k - 1) hidx).2 (by simpa only [he] using h))

theorem blockedUntil_of_lastFactor {history : List ℕ} {last : ℕ → ℕ} {p m : ℕ}
    (h : LastFactors history last) (hp : p.Prime) (hm : p ∣ m) (seen : last p ≠ 0) :
    BlockedUntil history m (last p + m) := by
  rcases (h p hp).2 with hz | ⟨i, hi, hd, he⟩
  · exact (seen hz).elim
  · rw [he]
    exact blockedUntil_of_index hi (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hm, hd⟩)

/-- The factor list may contain repeated primes, so its product is the candidate. -/
def Factors (m : ℕ) (ps : List ℕ) : Prop :=
  ps.prod = m ∧ ∀ p ∈ ps, Nat.Prime p

theorem Factors.mem_iff {m p : ℕ} {ps : List ℕ} (h : Factors m ps) (hp : p.Prime) :
    p ∈ ps ↔ p ∣ m := by
  rw [← h.1]
  refine ⟨List.dvd_prod, ?_⟩
  have hall := h.2
  clear h
  induction ps with
  | nil => simp [hp.not_dvd_one]
  | cons q qs ih =>
    intro hd
    rcases hp.dvd_mul.mp hd with hd | hd
    · have hq := hall q List.mem_cons_self
      exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd))
    · exact List.mem_cons_of_mem q (ih (fun r hr => hall r (List.mem_cons_of_mem q hr)) hd)

def blocker (last : ℕ → ℕ) (time m : ℕ) (ps : List ℕ) : Option ℕ :=
  ps.find? fun p => last p != 0 && time < last p + m

theorem eligible_of_no_blocker {history : List ℕ} {last : ℕ → ℕ} {m : ℕ} {ps : List ℕ}
    (h : LastFactors history last) (factors : Factors m ps)
    (positive : 0 < m) (unused : m ∉ history)
    (ready : blocker last history.length m ps = none) : Eligible history m := by
  apply (eligible_iff_deadline h m).mpr
  refine ⟨positive, unused, fun p hp hd => ?_⟩
  have hn := List.find?_eq_none.mp ready p ((factors.mem_iff hp).mpr hd)
  by_cases hz : last p = 0
  · exact Or.inl hz
  · exact Or.inr (by simpa [hz] using hn)

theorem blocked_of_blocker {history : List ℕ} {last : ℕ → ℕ} {m p : ℕ} {ps : List ℕ}
    (h : LastFactors history last) (factors : Factors m ps)
    (found : blocker last history.length m ps = some p) :
    BlockedUntil history m (last p + m) ∧ history.length < last p + m := by
  have hp := factors.2 p (List.mem_of_find?_eq_some found)
  have ht : last p ≠ 0 ∧ history.length < last p + m := by
    simpa using List.find?_some found
  exact ⟨blockedUntil_of_lastFactor h hp ((factors.mem_iff hp).mp (List.mem_of_find?_eq_some found))
    ht.1, ht.2⟩

/-- The first five primes block most deferred candidates. Test them before factoring. -/
def smallBlocker (last : ℕ → ℕ) (time m : ℕ) : Option ℕ :=
  [2, 3, 5, 7, 11].find? fun p => m % p == 0 && last p != 0 && time < last p + m

def candidateBlocker (last : ℕ → ℕ) (time m : ℕ) (factor : ℕ → List ℕ) : Option ℕ :=
  match smallBlocker last time m with
  | some p => some p
  | none => blocker last time m (factor m)

theorem candidateBlocker_none {last : ℕ → ℕ} {time m : ℕ} {factor : ℕ → List ℕ}
    (h : candidateBlocker last time m factor = none) : blocker last time m (factor m) = none := by
  unfold candidateBlocker at h
  split at h
  · contradiction
  · exact h

theorem blocked_of_candidateBlocker {history : List ℕ} {last : ℕ → ℕ} {m p : ℕ}
    {factor : ℕ → List ℕ} (h : LastFactors history last) (factors : Factors m (factor m))
    (found : candidateBlocker last history.length m factor = some p) :
    BlockedUntil history m (last p + m) := by
  unfold candidateBlocker at found
  split at found
  · rename_i q hq
    cases found
    have mem : p ∈ [2, 3, 5, 7, 11] := List.mem_of_find?_eq_some hq
    have prime : p.Prime := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl <;> decide
    have hb : (m % p = 0 ∧ last p ≠ 0) ∧ history.length < last p + m := by
      simpa using List.find?_some hq
    exact blockedUntil_of_lastFactor h prime (Nat.dvd_of_mod_eq_zero hb.1.1) hb.1.2
  · exact (blocked_of_blocker h factors found).1

theorem lastFactors_empty : LastFactors [] (fun _ => 0) := by
  intro p hp
  simp

/-- Write the new position only to the listed prime factors. -/
def markFactors (position : ℕ) (ps : List ℕ) (last : ℕ → ℕ) : ℕ → ℕ :=
  fun p => if ps.contains p then position else last p

theorem lastFactors_mark {history : List ℕ} {last : ℕ → ℕ} {m : ℕ} {ps : List ℕ}
    (h : LastFactors history last) (factors : Factors m ps) :
    LastFactors (m :: history) (markFactors (history.length + 1) ps last) := by
  intro p hp
  simpa only [markFactors, List.contains_iff_mem, factors.mem_iff hp] using lastFactors_cons h m p hp

def lastAt (depth : ℕ) (tree : DeadlineTree) (p : ℕ) : ℕ :=
  if 0 < p ∧ p ≤ 2 ^ depth then tree.lookup depth (p - 1) else 0

def writeFactors (depth position : ℕ) : List ℕ → DeadlineTree → DeadlineTree
  | [], tree => tree
  | p :: ps, tree => writeFactors depth position ps (tree.set depth (p - 1) position)

theorem lastAt_writeFactors {depth position : ℕ} {ps : List ℕ} (tree : DeadlineTree)
    (bounds : ∀ q ∈ ps, 0 < q ∧ q ≤ 2 ^ depth) (p : ℕ) :
    lastAt depth (writeFactors depth position ps tree) p =
      markFactors position ps (lastAt depth tree) p := by
  induction ps generalizing tree with
  | nil => simp [writeFactors, markFactors]
  | cons q qs ih =>
    have hq := bounds q List.mem_cons_self
    have hqs : ∀ r ∈ qs, 0 < r ∧ r ≤ 2 ^ depth :=
      fun r hr => bounds r (List.mem_cons_of_mem q hr)
    rw [writeFactors, ih _ hqs]
    by_cases h : p ∈ qs
    · simp [markFactors, h]
    · by_cases he : p = q
      · subst p
        have hi : q - 1 < 2 ^ depth := by omega
        simp [markFactors, h, lastAt, hq, tree.lookup_set hi hi]
      · by_cases hp : 0 < p ∧ p ≤ 2 ^ depth
        · have hi : q - 1 < 2 ^ depth := by omega
          have hj : p - 1 < 2 ^ depth := by omega
          have hne : p - 1 ≠ q - 1 := by omega
          simp [markFactors, h, he, lastAt, hp, tree.lookup_set hi hj, hne]
        · simp [markFactors, h, he, lastAt, hp]

structure ReplayState where
  history : List ℕ
  deadlines : DeadlineTree
  lastPositions : DeadlineTree
  deriving DecidableEq

def ReplayState.initial : ReplayState := ⟨[], .uniform 0, .uniform 0⟩

def ReplayState.Sound (depth limit n : ℕ) (state : ReplayState) : Prop :=
  state.history = build n ∧ ReplayValid depth limit state.history state.deadlines ∧
  LastFactors state.history (lastAt depth state.lastPositions)

theorem initial_sound (depth limit : ℕ) : ReplayState.initial.Sound depth limit 0 := by
  refine ⟨rfl, replay_empty depth limit, ?_⟩
  have he : lastAt depth (.uniform 0) = fun _ => 0 := by
    funext p
    cases depth <;> simp [lastAt, DeadlineTree.lookup]
  simpa only [ReplayState.initial, he] using lastFactors_empty

theorem build_length (n : ℕ) : (build n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [build, List.length_cons, ih]

/-- Process the first candidate with an expired deadline, if one exists. -/
private def ReplayState.stepAt (depth limit : ℕ) (factor : ℕ → List ℕ) (time i : ℕ)
    (record : ℕ → DeadlineTree) (state : ReplayState) : Option (Bool × ReplayState) :=
  if i < 2 ^ depth then
    let m := i + 1
    let last := lastAt depth state.lastPositions
    match candidateBlocker last time m factor with
    | some p =>
      some (false, { state with deadlines := record (last p + m) })
    | none =>
      some (true, ⟨m :: state.history, record limit,
        writeFactors depth (time + 1) (factor m) state.lastPositions⟩)
  else none

def ReplayState.step (depth limit : ℕ) (factor : ℕ → List ℕ) (time : ℕ)
    (state : ReplayState) : Option (Bool × ReplayState) :=
  let ready := state.deadlines.prepare depth time
  state.stepAt depth limit factor time ready.1 ready.2

theorem ReplayState.step_sound {depth limit n : ℕ} {factor : ℕ → List ℕ}
    {state next : ReplayState} {taken : Bool} (sound : state.Sound depth limit n)
    (ht : n < limit) (hf : ∀ m, 0 < m → m ≤ 2 ^ depth → Factors m (factor m))
    (step : state.step depth limit factor n = some (taken, next)) :
    next.Sound depth limit (if taken then n + 1 else n) := by
  obtain ⟨history, valid, last⟩ := sound
  have hlen : state.history.length = n := history ▸ build_length n
  have htHistory := hlen.symm ▸ ht
  let i := state.deadlines.first depth state.history.length
  have hs : state.step depth limit factor state.history.length = some (taken, next) := by simpa only [hlen] using step
  unfold ReplayState.step ReplayState.stepAt at hs
  dsimp only at hs
  rw [DeadlineTree.prepare_first] at hs
  change (if i < 2 ^ depth then _ else none) = some (taken, next) at hs
  split at hs
  · rename_i hi
    rw [DeadlineTree.prepare_update valid.1 hi] at hs
    have factors := hf (i + 1) (by omega) (by omega)
    have unused := valid.first_unused htHistory hi
    split at hs
    · rename_i p hp
      cases hs
      exact ⟨history, valid.defer hi unused (blocked_of_candidateBlocker last factors hp), last⟩
    · rename_i hp
      cases hs
      have eligible := eligible_of_no_blocker last factors (by omega) unused (candidateBlocker_none hp)
      have greedy : build (n + 1) = (i + 1) :: state.history := by
        rw [history] at valid eligible ⊢
        exact valid.build_succ hi (by simp only [i, history]) eligible
      refine ⟨greedy.symm, valid.take hi, ?_⟩
      have bounds : ∀ q ∈ factor (i + 1), 0 < q ∧ q ≤ 2 ^ depth := by
        intro q hq
        have prime := factors.2 q hq
        exact ⟨prime.pos, le_trans (Nat.le_of_dvd (by omega) ((factors.mem_iff prime).mp hq))
          (by omega)⟩
      have he := funext (lastAt_writeFactors (position := state.history.length + 1)
        state.lastPositions bounds)
      exact he ▸ lastFactors_mark last factors
  · simp at hs

/-- A lane contains increasing candidate values. When all values in the lane
share a prime, its last occurrence supplies a cutoff for the whole lane. -/
def laneFirst (depth time lastPosition : ℕ) (tree : DeadlineTree) (value : ℕ → ℕ) : ℕ :=
  let first := tree.first depth time
  if first < 2 ^ depth ∧ (lastPosition = 0 ∨ lastPosition + value first ≤ time)
    then first
    else 2 ^ depth

theorem before_laneFirst {depth time lastPosition i : ℕ} {tree : DeadlineTree}
    {value : ℕ → ℕ} (valid : tree.Valid depth) (ordered : Monotone value)
    (inside : i < 2 ^ depth) (before : i < laneFirst depth time lastPosition tree value) :
    time < tree.lookup depth i ∨ (lastPosition ≠ 0 ∧ time < lastPosition + value i) := by
  let first := tree.first depth time
  by_cases earlier : i < first
  · exact Or.inl (DeadlineTree.before_first valid earlier)
  · unfold laneFirst at before
    change i < (if first < 2 ^ depth ∧ (lastPosition = 0 ∨ lastPosition + value first ≤ time)
      then first else 2 ^ depth) at before
    have rejected : ¬ (first < 2 ^ depth ∧ (lastPosition = 0 ∨ lastPosition + value first ≤ time)) :=
      fun h => earlier (by simpa only [if_pos h] using before)
    have hfirst : first < 2 ^ depth := (le_of_not_gt earlier).trans_lt inside
    have rejectedTime := not_or.mp (fun h => rejected ⟨hfirst, h⟩)
    have hle := ordered (le_of_not_gt earlier)
    exact Or.inr ⟨rejectedTime.1, by omega⟩

theorem laneFirst_ready {depth time lastPosition : ℕ} {tree : DeadlineTree}
    {value : ℕ → ℕ} (valid : tree.Valid depth)
    (ready : laneFirst depth time lastPosition tree value < 2 ^ depth) :
    tree.lookup depth (laneFirst depth time lastPosition tree value) ≤ time ∧
      (lastPosition = 0 ∨ lastPosition + value (laneFirst depth time lastPosition tree value) ≤ time) := by
  unfold laneFirst at ready ⊢
  dsimp only at ready ⊢
  split at ready
  · rename_i h
    rw [if_pos h]
    exact ⟨DeadlineTree.first_ready valid ready, h.2⟩
  · exact (Nat.lt_irrefl _ ready).elim

theorem lanePrime_blocked {history : List ℕ} {last : ℕ → ℕ} {m p : ℕ}
    (valid : LastFactors history last) (prime : p.Prime) (divides : p ∣ m)
    (seen : last p ≠ 0) (blocked : history.length < last p + m) :
    ¬ Eligible history m := by
  have h := blockedUntil_of_lastFactor valid prime divides seen
  simpa only [List.nil_append] using h [] (by simpa only [List.nil_append] using blocked)

inductive ResidueLane where
  | even
  | oddMultipleOfThree
  | coprimeToSix
  deriving DecidableEq

def ResidueLane.value : ResidueLane → ℕ → ℕ
  | .even, i => 2 * (i + 1)
  | .oddMultipleOfThree, i => 6 * i + 3
  | .coprimeToSix, i => 3 * i + i % 2 + 1

def ResidueLane.ofCandidate (m : ℕ) : ResidueLane :=
  if m % 2 = 0 then .even
  else if m % 3 = 0 then .oddMultipleOfThree
  else .coprimeToSix

def ResidueLane.index (lane : ResidueLane) (m : ℕ) : ℕ :=
  match lane with
  | .even => m / 2 - 1
  | .oddMultipleOfThree => m / 6
  | .coprimeToSix => m / 3

theorem ResidueLane.value_index {m : ℕ} (hm : 0 < m) :
    (ofCandidate m).value ((ofCandidate m).index m) = m := by
  unfold ofCandidate
  split
  · simp only [value, index]
    omega
  · split <;> simp only [value, index] <;> omega

theorem ResidueLane.index_lt_size {m depth : ℕ} (hm : 0 < m) (bound : m ≤ 2 ^ (depth + 1)) :
    (ofCandidate m).index m < 2 ^ depth := by
  rw [pow_succ] at bound
  unfold ofCandidate
  split
  · simp only [index]
    have hpos : 0 < 2 ^ depth := by positivity
    omega
  · split <;> simp only [index] <;> omega

theorem ResidueLane.ofCandidate_value (lane : ResidueLane) (i : ℕ) :
    ofCandidate (lane.value i) = lane := by
  cases lane with
  | even =>
    have h : 2 * (i + 1) % 2 = 0 := by omega
    simp [ofCandidate, value, h]
  | oddMultipleOfThree =>
    have h₂ : (6 * i + 3) % 2 ≠ 0 := by omega
    have h₃ : (6 * i + 3) % 3 = 0 := by omega
    simp [ofCandidate, value, h₂, h₃]
  | coprimeToSix =>
    have h₂ : (3 * i + i % 2 + 1) % 2 ≠ 0 := by omega
    have h₃ : (3 * i + i % 2 + 1) % 3 ≠ 0 := by omega
    simp [ofCandidate, value, h₂, h₃]

theorem ResidueLane.index_value (lane : ResidueLane) (i : ℕ) :
    lane.index (lane.value i) = i := by
  cases lane <;> simp only [index, value] <;> omega

theorem ResidueLane.value_inj {a b : ResidueLane} {i j : ℕ} (same : a.value i = b.value j) :
    a = b ∧ i = j := by
  have lane : a = b := by
    simpa only [ofCandidate_value] using congrArg ofCandidate same
  subst b
  exact ⟨rfl, by simpa only [index_value] using congrArg (a.index) same⟩

theorem ResidueLane.ordered (lane : ResidueLane) : Monotone lane.value := by
  intro i j h
  rcases Nat.eq_or_lt_of_le h with rfl | lt
  · rfl
  · cases lane <;> simp only [value] <;> omega

def ResidueLane.lastPosition (last : ℕ → ℕ) : ResidueLane → ℕ
  | .even => last 2
  | .oddMultipleOfThree => last 3
  | .coprimeToSix => 0

theorem ResidueLane.cutoff_blocked {history : List ℕ} {last : ℕ → ℕ}
    (valid : LastFactors history last) (lane : ResidueLane) (i : ℕ)
    (seen : lane.lastPosition last ≠ 0)
    (late : history.length < lane.lastPosition last + lane.value i) :
    ¬ Eligible history (lane.value i) := by
  cases lane with
  | even =>
    exact lanePrime_blocked valid Nat.prime_two (dvd_mul_right 2 (i + 1)) seen late
  | oddMultipleOfThree =>
    have hd : 3 ∣ 6 * i + 3 := ⟨2 * i + 1, by omega⟩
    exact lanePrime_blocked valid Nat.prime_three hd seen late
  | coprimeToSix => exact (seen rfl).elim

def LaneCoverage (depth : ℕ) (history : List ℕ) (trees : ResidueLane → DeadlineTree) : Prop :=
  ∀ (lane : ResidueLane) i, i < 2 ^ depth → lane.value i ∈ history ∨
    BlockedUntil history (lane.value i) ((trees lane).lookup depth i)

theorem build_succ_of_lanes {n m depth : ℕ} {last : ℕ → ℕ} {trees : ResidueLane → DeadlineTree}
    (h : Eligible (build n) m) (hm : m ≤ 2 ^ (depth + 1))
    (lastValid : LastFactors (build n) last)
    (valid : ∀ lane, (trees lane).Valid depth)
    (covered : LaneCoverage depth (build n) trees)
    (least : ∀ (lane : ResidueLane), m ≤ lane.value
      (laneFirst depth (build n).length (lane.lastPosition last) (trees lane) lane.value)) :
    build (n + 1) = m :: build n := by
  apply build_succ_of_least h
  intro k hk heligible
  let lane := ResidueLane.ofCandidate k
  let i := lane.index k
  have he : lane.value i = k := ResidueLane.value_index heligible.1
  have inside : i < 2 ^ depth :=
    ResidueLane.index_lt_size heligible.1 (lt_of_lt_of_le hk hm).le
  have before : i < laneFirst depth (build n).length (lane.lastPosition last)
      (trees lane) lane.value := by
    by_contra! hle
    have hu := lane.ordered hle
    have hl := least lane
    omega
  have hki : Eligible (build n) (lane.value i) := he ▸ heligible
  rcases before_laneFirst (valid lane) lane.ordered inside before with deadline | ⟨seen, late⟩
  · rcases covered lane i inside with used | blocked
    · exact hki.2.1 used
    · exact blocked [] (by simpa only [List.nil_append] using deadline)
        (by simpa only [List.nil_append] using hki)
  · exact lane.cutoff_blocked lastValid i seen late hki

theorem LaneCoverage.defer {depth : ℕ} {history : List ℕ} {trees : ResidueLane → DeadlineTree}
    (covered : LaneCoverage depth history trees) (lane : ResidueLane) {i deadline : ℕ}
    (inside : i < 2 ^ depth) (blocked : BlockedUntil history (lane.value i) deadline) :
    LaneCoverage depth history (Function.update trees lane ((trees lane).set depth i deadline)) := by
  intro l j hj
  by_cases hl : l = lane
  · subst l
    rw [Function.update_self, DeadlineTree.lookup_set _ inside hj]
    by_cases h : j = i
    · subst j
      exact Or.inr (by simpa using blocked)
    · simpa only [if_neg h] using covered lane j hj
  · simpa only [Function.update_of_ne hl] using covered l j hj

theorem LaneCoverage.take {depth limit : ℕ} {history : List ℕ} {trees : ResidueLane → DeadlineTree}
    (covered : LaneCoverage depth history trees) (lane : ResidueLane) {i : ℕ}
    (inside : i < 2 ^ depth) :
    LaneCoverage depth (lane.value i :: history)
      (Function.update trees lane ((trees lane).set depth i limit)) := by
  intro l j hj
  have old := covered l j hj
  by_cases hl : l = lane
  · subst l
    rw [Function.update_self, DeadlineTree.lookup_set _ inside hj]
    by_cases h : j = i
    · subst j
      exact Or.inl List.mem_cons_self
    · rw [if_neg h]
      exact old.elim (fun used => Or.inl (List.mem_cons_of_mem _ used)) (fun blocked => Or.inr (blocked.cons _))
  · rw [Function.update_of_ne hl]
    exact old.elim (fun used => Or.inl (List.mem_cons_of_mem _ used)) (fun blocked => Or.inr (blocked.cons _))

structure LaneTrees where
  evens : DeadlineTree
  oddMultiples : DeadlineTree
  coprime : DeadlineTree
  deriving DecidableEq

def LaneTrees.get (trees : LaneTrees) : ResidueLane → DeadlineTree
  | .even => trees.evens
  | .oddMultipleOfThree => trees.oddMultiples
  | .coprimeToSix => trees.coprime

def LaneTrees.initial : LaneTrees := ⟨.uniform 0, .uniform 0, .uniform 0⟩

def LaneTrees.set (trees : LaneTrees) (lane : ResidueLane) (tree : DeadlineTree) : LaneTrees :=
  match lane with
  | .even => { trees with evens := tree }
  | .oddMultipleOfThree => { trees with oddMultiples := tree }
  | .coprimeToSix => { trees with coprime := tree }

theorem LaneTrees.get_set (trees : LaneTrees) (lane : ResidueLane) (tree : DeadlineTree) :
    (trees.set lane tree).get = Function.update trees.get lane tree := by
  funext k
  cases lane <;> cases k <;> simp [LaneTrees.set, LaneTrees.get, Function.update]

def LaneTrees.headIndex (trees : LaneTrees) (depth time : ℕ) (last : ℕ → ℕ)
    (lane : ResidueLane) : ℕ :=
  laneFirst depth time (lane.lastPosition last) (trees.get lane) lane.value

def chooseLane (head : ResidueLane → ℕ) : ResidueLane × ℕ :=
  let twice := head .even
  let thrice := head .oddMultipleOfThree
  let rest := head .coprimeToSix
  let a := ResidueLane.even.value twice
  let b := ResidueLane.oddMultipleOfThree.value thrice
  let c := ResidueLane.coprimeToSix.value rest
  if a ≤ b ∧ a ≤ c then (.even, twice)
  else if b ≤ c then (.oddMultipleOfThree, thrice)
  else (.coprimeToSix, rest)

def LaneTrees.pick (trees : LaneTrees) (depth time : ℕ) (last : ℕ → ℕ) : ResidueLane × ℕ :=
  chooseLane (trees.headIndex depth time last)

theorem LaneTrees.pick_spec (trees : LaneTrees) (depth time : ℕ) (last : ℕ → ℕ) :
    let pick := trees.pick depth time last
    pick.2 = trees.headIndex depth time last pick.1 ∧
      ∀ (lane : ResidueLane), pick.1.value pick.2 ≤ lane.value (trees.headIndex depth time last lane) := by
  unfold pick chooseLane
  dsimp only
  split
  · rename_i h
    refine ⟨rfl, ?_⟩
    intro lane
    cases lane <;> dsimp only
    · exact le_rfl
    · exact h.1
    · exact h.2
  · rename_i h
    split
    · rename_i hbc
      refine ⟨rfl, ?_⟩
      intro lane
      cases lane <;> dsimp only
      · omega
      · exact le_rfl
      · exact hbc
    · rename_i hbc
      refine ⟨rfl, ?_⟩
      intro lane
      cases lane <;> dsimp only
      · omega
      · omega
      · exact le_rfl

def LaneValid (depth limit : ℕ) (history : List ℕ) (trees : LaneTrees) : Prop :=
  (∀ lane, (trees.get lane).Valid depth) ∧ LaneCoverage depth history trees.get ∧
  ∀ (lane : ResidueLane) i, i < 2 ^ depth → lane.value i ∈ history →
    limit ≤ (trees.get lane).lookup depth i

theorem LaneValid.initial (depth limit : ℕ) : LaneValid depth limit [] LaneTrees.initial := by
  refine ⟨?_, ?_, by simp⟩
  · intro lane
    cases lane <;> cases depth <;> trivial
  · intro lane i hi
    right
    intro newer ht
    cases lane <;> cases depth <;> simp [LaneTrees.initial, LaneTrees.get, DeadlineTree.lookup] at ht

theorem LaneValid.defer {depth limit i deadline : ℕ} {history : List ℕ} {trees : LaneTrees}
    (valid : LaneValid depth limit history trees) (lane : ResidueLane) (inside : i < 2 ^ depth)
    (unused : lane.value i ∉ history) (blocked : BlockedUntil history (lane.value i) deadline) :
    LaneValid depth limit history (trees.set lane ((trees.get lane).set depth i deadline)) := by
  unfold LaneValid
  rw [LaneTrees.get_set]
  refine ⟨?_, valid.2.1.defer lane inside blocked, ?_⟩
  · intro l
    by_cases h : l = lane
    · subst l
      simpa only [Function.update_self] using DeadlineTree.valid_set (valid.1 lane) i deadline
    · simpa only [Function.update_of_ne h] using valid.1 l
  · intro l j hj used
    by_cases hl : l = lane
    · subst l
      rw [Function.update_self, DeadlineTree.lookup_set _ inside hj]
      have he : j ≠ i := fun h => unused (h ▸ used)
      simpa only [if_neg he] using valid.2.2 lane j hj used
    · simpa only [Function.update_of_ne hl] using valid.2.2 l j hj used

theorem LaneValid.take {depth limit i : ℕ} {history : List ℕ} {trees : LaneTrees}
    (valid : LaneValid depth limit history trees) (lane : ResidueLane) (inside : i < 2 ^ depth) :
    LaneValid depth limit (lane.value i :: history) (trees.set lane ((trees.get lane).set depth i limit)) := by
  unfold LaneValid
  rw [LaneTrees.get_set]
  refine ⟨?_, valid.2.1.take lane inside, ?_⟩
  · intro l
    by_cases h : l = lane
    · subst l
      simpa only [Function.update_self] using DeadlineTree.valid_set (valid.1 lane) i limit
    · simpa only [Function.update_of_ne h] using valid.1 l
  · intro l j hj used
    rcases List.mem_cons.mp used with eq | old
    · obtain ⟨rfl, rfl⟩ := ResidueLane.value_inj eq
      rw [Function.update_self, DeadlineTree.lookup_set _ inside hj, if_pos rfl]
    · by_cases hl : l = lane
      · subst l
        rw [Function.update_self, DeadlineTree.lookup_set _ inside hj]
        split
        · exact le_rfl
        · exact valid.2.2 lane j hj old
      · simpa only [Function.update_of_ne hl] using valid.2.2 l j hj old

theorem LaneValid.unused {depth limit : ℕ} {history : List ℕ} {trees : LaneTrees} {last : ℕ → ℕ}
    (valid : LaneValid depth limit history trees) (ht : history.length < limit)
    (lane : ResidueLane) (h : trees.headIndex depth history.length last lane < 2 ^ depth) :
    lane.value (trees.headIndex depth history.length last lane) ∉ history := by
  intro used
  have hd := valid.2.2 lane _ h used
  have hr := (laneFirst_ready (valid.1 lane) h).1
  unfold LaneTrees.headIndex at hd
  omega

structure LaneReplayState where
  history : List ℕ
  queues : LaneTrees
  lastPositions : DeadlineTree
  deriving DecidableEq

def LaneReplayState.initial : LaneReplayState := ⟨[], LaneTrees.initial, .uniform 0⟩

def LaneReplayState.Sound (depth limit n : ℕ) (state : LaneReplayState) : Prop :=
  state.history = build n ∧ LaneValid depth limit state.history state.queues ∧
  LastFactors state.history (lastAt (depth + 1) state.lastPositions)

theorem LaneReplayState.initial_sound (depth limit : ℕ) :
    LaneReplayState.initial.Sound depth limit 0 :=
  ⟨rfl, LaneValid.initial depth limit, (A381616Certificate.initial_sound (depth + 1) limit).2.2⟩

def LaneReplayState.step (depth limit : ℕ) (factor : ℕ → List ℕ) (time : ℕ)
    (state : LaneReplayState) : Option (Bool × LaneReplayState) :=
  let last := lastAt (depth + 1) state.lastPositions
  let chosen := state.queues.pick depth time last
  let lane := chosen.1
  let i := chosen.2
  let m := lane.value i
  if i < 2 ^ depth ∧ m ≤ 2 ^ (depth + 1) then
    let tree := state.queues.get lane
    match candidateBlocker last time m factor with
    | some p =>
      some (false, { state with queues := state.queues.set lane (tree.set depth i (last p + m)) })
    | none =>
      some (true, ⟨m :: state.history, state.queues.set lane (tree.set depth i limit),
        writeFactors (depth + 1) (time + 1) (factor m) state.lastPositions⟩)
  else none

theorem LaneReplayState.step_sound {depth limit n : ℕ} {factor : ℕ → List ℕ}
    {state next : LaneReplayState} {taken : Bool} (sound : state.Sound depth limit n)
    (ht : n < limit) (hf : ∀ m, 0 < m → m ≤ 2 ^ (depth + 1) → Factors m (factor m))
    (step : state.step depth limit factor n = some (taken, next)) :
    next.Sound depth limit (if taken then n + 1 else n) := by
  obtain ⟨history, valid, lastValid⟩ := sound
  have hlen : state.history.length = n := history ▸ build_length n
  let last := lastAt (depth + 1) state.lastPositions
  let chosen := state.queues.pick depth state.history.length last
  let lane := chosen.1
  let i := chosen.2
  let m := lane.value i
  have spec := state.queues.pick_spec depth state.history.length last
  have head : i = state.queues.headIndex depth state.history.length last lane := spec.1
  have hs : state.step depth limit factor state.history.length = some (taken, next) := by
    simpa only [hlen] using step
  unfold LaneReplayState.step at hs
  dsimp only at hs
  change (if i < 2 ^ depth ∧ m ≤ 2 ^ (depth + 1) then _ else none) = some (taken, next) at hs
  split at hs
  · rename_i hbounds
    have positive : 0 < m := by
      change 0 < lane.value i
      cases lane <;> simp [ResidueLane.value]
    have factors := hf m positive hbounds.2
    have unused : m ∉ state.history := by
      have hh := valid.unused (last := last) (hlen.symm ▸ ht) lane (head ▸ hbounds.1)
      simpa only [m, ← head] using hh
    split at hs
    · rename_i p hp
      cases hs
      exact ⟨history, valid.defer lane hbounds.1 unused (blocked_of_candidateBlocker lastValid factors hp),
        lastValid⟩
    · rename_i hp
      cases hs
      have eligible := eligible_of_no_blocker lastValid factors positive unused (candidateBlocker_none hp)
      have least : ∀ (l : ResidueLane), m ≤ l.value
          (laneFirst depth state.history.length (l.lastPosition last) (state.queues.get l) l.value) :=
        spec.2
      have greedy : build (n + 1) = m :: state.history := by
        rw [history] at eligible lastValid valid least ⊢
        exact build_succ_of_lanes eligible hbounds.2 lastValid valid.1 valid.2.1 least
      refine ⟨greedy.symm, valid.take lane hbounds.1, ?_⟩
      have bounds : ∀ q ∈ factor m, 0 < q ∧ q ≤ 2 ^ (depth + 1) := by
        intro q hq
        have prime := factors.2 q hq
        exact ⟨prime.pos, (Nat.le_of_dvd positive ((factors.mem_iff prime).mp hq)).trans hbounds.2⟩
      have he := funext (lastAt_writeFactors (position := state.history.length + 1)
        state.lastPositions bounds)
      exact he ▸ lastFactors_mark lastValid factors
  · simp at hs

def LaneReplayState.run (depth limit : ℕ) (factor : ℕ → List ℕ) :
    ℕ → ℕ → LaneReplayState → ℕ × LaneReplayState
  | 0, n, state => (n, state)
  | fuel + 1, n, state =>
    if n < limit then
      match state.step depth limit factor n with
      | none => (n, state)
      | some (taken, next) => run depth limit factor fuel (if taken then n + 1 else n) next
    else (n, state)

theorem LaneReplayState.run_sound {depth limit : ℕ} {factor : ℕ → List ℕ}
    (hf : ∀ m, 0 < m → m ≤ 2 ^ (depth + 1) → Factors m (factor m))
    (fuel n : ℕ) (state : LaneReplayState) (sound : state.Sound depth limit n) :
    let result := state.run depth limit factor fuel n
    result.2.Sound depth limit result.1 := by
  induction fuel generalizing n state with
  | zero => exact sound
  | succ fuel ih =>
    simp only [run]
    split
    · rename_i ht
      split
      · exact sound
      · exact ih _ _ (step_sound sound ht hf (by assumption))
    · exact sound

/-- Verify a saved tree's minima and check every nonzero leaf. -/
def DeadlineTree.checkLeaves (check : ℕ → ℕ → Bool) : ℕ → ℕ → DeadlineTree → Bool
  | depth, start, .uniform due =>
      due == 0 || (depth == 0 && check start due)
  | 0, _, .split _ _ _ => false
  | depth + 1, start, .split due left right =>
      due == min left.least right.least && left.checkLeaves check depth start &&
        right.checkLeaves check depth (start + 2 ^ depth)

theorem DeadlineTree.checkLeaves_sound {check : ℕ → ℕ → Bool} {depth start : ℕ}
    {tree : DeadlineTree} (checked : tree.checkLeaves check depth start = true) :
    tree.Valid depth ∧
      ∀ i < 2 ^ depth, tree.lookup depth i = 0 ∨ check (start + i) (tree.lookup depth i) = true := by
  induction depth generalizing start tree with
  | zero =>
    cases tree with
    | uniform due =>
      have h : due = 0 ∨ check start due = true := by simpa [checkLeaves] using checked
      refine ⟨trivial, fun i hi => ?_⟩
      have hz : i = 0 := by simpa using hi
      simpa [hz, lookup] using h
    | split => simp [checkLeaves] at checked
  | succ depth ih =>
    cases tree with
    | uniform due =>
      have hz : due = 0 := by simpa [checkLeaves] using checked
      exact ⟨trivial, fun i _ => Or.inl (by simpa [lookup] using hz)⟩
    | split due left right =>
      simp only [checkLeaves, Bool.and_eq_true, beq_iff_eq] at checked
      obtain ⟨⟨minimum, hl⟩, hr⟩ := checked
      obtain ⟨vl, fl⟩ := ih hl
      obtain ⟨vr, fr⟩ := ih hr
      refine ⟨⟨minimum, vl, vr⟩, fun i hi => ?_⟩
      by_cases h : i < 2 ^ depth
      · simpa only [lookup, if_pos h] using fl i h
      · rw [lookup, if_neg h]
        have inside : i - 2 ^ depth < 2 ^ depth := by rw [pow_succ] at hi; omega
        have offset : start + 2 ^ depth + (i - 2 ^ depth) = start + i := by omega
        simpa only [offset] using fr (i - 2 ^ depth) inside

def checkSavedDeadline (time : ℕ) (used : ℕ → Bool) (last : ℕ → ℕ)
    (factor : ℕ → List ℕ) (m due : ℕ) : Bool :=
  decide (due ≤ time) || used m ||
    (factor m).any (fun p => last p != 0 && due ≤ last p + m)

theorem savedDeadline_sound {history : List ℕ} {used : ℕ → Bool} {last : ℕ → ℕ}
    {factor : ℕ → List ℕ} {m due : ℕ}
    (usedSound : ∀ k, used k = true → k ∈ history) (lastValid : LastFactors history last)
    (factors : Factors m (factor m))
    (checked : checkSavedDeadline history.length used last factor m due = true) :
    m ∈ history ∨ BlockedUntil history m due := by
  simp only [checkSavedDeadline, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at checked
  rcases checked with (expired | usedYes) | ⟨p, mem, ready⟩
  · right
    intro newer ht
    simp only [List.length_append] at ht
    omega
  · exact Or.inl (usedSound _ usedYes)
  · have hp := factors.2 p mem
    have includes := (factors.mem_iff hp).mp mem
    have hs : last p ≠ 0 ∧ due ≤ last p + m := by simpa using ready
    right
    intro newer ht
    exact blockedUntil_of_lastFactor lastValid hp includes hs.1 newer (ht.trans_le hs.2)

def savedQueuesProtected (depth limit : ℕ) (history : List ℕ) (trees : LaneTrees) : Bool :=
  history.all fun m =>
    let lane := ResidueLane.ofCandidate m
    let i := lane.index m
    i < 2 ^ depth && limit ≤ (trees.get lane).lookup depth i

theorem savedQueuesProtected_append (depth limit : ℕ) (left right : List ℕ)
    (trees : LaneTrees) :
    savedQueuesProtected depth limit (left ++ right) trees =
      (savedQueuesProtected depth limit left trees && savedQueuesProtected depth limit right trees) := by
  simp only [savedQueuesProtected, List.all_append]

theorem LaneValid.of_saved {depth limit : ℕ} {history : List ℕ} {trees : LaneTrees}
    {used : ℕ → Bool} {last : ℕ → ℕ} {factor : ℕ → List ℕ}
    (usedSound : ∀ k, used k = true → k ∈ history) (lastValid : LastFactors history last)
    (factors : ∀ m, 0 < m → Factors m (factor m))
    (checks : ∀ lane, (trees.get lane).checkLeaves
      (fun i d => checkSavedDeadline history.length used last factor (lane.value i) d) depth 0 = true)
    (checkedUsed : savedQueuesProtected depth limit history trees = true) :
    LaneValid depth limit history trees := by
  have sound := fun lane => DeadlineTree.checkLeaves_sound (checks lane)
  refine ⟨fun lane => (sound lane).1, ?_, ?_⟩
  · intro lane i hi
    rcases (sound lane).2 i hi with zero | checked
    · exact Or.inr (fun newer ht => by rw [zero] at ht; omega)
    · apply savedDeadline_sound usedSound lastValid (factors _ ?_) (by simpa using checked)
      cases lane <;> simp [ResidueLane.value]
  · intro lane i hi used
    have h := List.all_eq_true.mp checkedUsed (lane.value i) used
    simp only [ResidueLane.ofCandidate_value, ResidueLane.index_value,
      Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.2

structure HistoryIndex where
  size : ℕ
  lastPositions : DeadlineTree
  used : DeadlineTree

def HistoryIndex.contains (depth : ℕ) (index : HistoryIndex) (m : ℕ) : Bool :=
  lastAt depth index.used m != 0

def HistoryIndex.extend (depth : ℕ) (factor : ℕ → List ℕ) :
    List ℕ → HistoryIndex → HistoryIndex
  | [], index => index
  | m :: history, index =>
    let tail := extend depth factor history index
    ⟨tail.size + 1, writeFactors depth (tail.size + 1) (factor m) tail.lastPositions,
      writeFactors depth 1 [m] tail.used⟩

def indexHistory (depth : ℕ) (factor : ℕ → List ℕ) (history : List ℕ) : HistoryIndex :=
  HistoryIndex.extend depth factor history ⟨0, .uniform 0, .uniform 0⟩

theorem HistoryIndex.extend_append (depth : ℕ) (factor : ℕ → List ℕ)
    (newer older : List ℕ) (index : HistoryIndex) :
    HistoryIndex.extend depth factor (newer ++ older) index =
      HistoryIndex.extend depth factor newer (HistoryIndex.extend depth factor older index) := by
  induction newer with
  | nil => rfl
  | cons m newer ih => simp only [List.cons_append, HistoryIndex.extend, ih]

theorem indexHistory_append (depth : ℕ) (factor : ℕ → List ℕ)
    (newer older : List ℕ) :
    indexHistory depth factor (newer ++ older) =
      HistoryIndex.extend depth factor newer (indexHistory depth factor older) :=
  HistoryIndex.extend_append depth factor newer older _

def ComputedHistoryIndex (depth : ℕ) (factor : ℕ → List ℕ)
    (terms : List ℕ) (previous : HistoryIndex) :=
  { next : HistoryIndex // HistoryIndex.extend depth factor terms previous = next }

theorem ComputedHistoryIndex.index_eq {depth : ℕ} {factor : ℕ → List ℕ}
    {terms older : List ℕ} {previous : HistoryIndex}
    (checked : ComputedHistoryIndex depth factor terms previous)
    (olderEq : indexHistory depth factor older = previous) :
    indexHistory depth factor (terms ++ older) = checked.val := by
  rw [indexHistory_append, olderEq]
  exact checked.property

theorem indexHistory_sound {depth : ℕ} {factor : ℕ → List ℕ} {history : List ℕ}
    (bounds : ∀ m ∈ history, 0 < m ∧ m ≤ 2 ^ depth)
    (factors : ∀ m ∈ history, 0 < m → Factors m (factor m)) :
    let index := indexHistory depth factor history
    index.size = history.length ∧ LastFactors history (lastAt depth index.lastPositions) ∧
      ∀ m, index.contains depth m = true ↔ m ∈ history := by
  induction history with
  | nil =>
    refine ⟨rfl, (initial_sound depth 1).2.2, fun m => ?_⟩
    cases depth <;> simp [HistoryIndex.contains, indexHistory, HistoryIndex.extend, lastAt, DeadlineTree.lookup]
  | cons m history ih =>
    have head := bounds m List.mem_cons_self
    have tailBounds : ∀ a ∈ history, 0 < a ∧ a ≤ 2 ^ depth :=
      fun a ha => bounds a (List.mem_cons_of_mem _ ha)
    have tailFactors : ∀ a ∈ history, 0 < a → Factors a (factor a) :=
      fun a ha => factors a (List.mem_cons_of_mem _ ha)
    obtain ⟨size, lastValid, usedValid⟩ := ih tailBounds tailFactors
    have mFactors := factors m List.mem_cons_self head.1
    have factorBounds : ∀ p ∈ factor m, 0 < p ∧ p ≤ 2 ^ depth := by
      intro p hp
      have prime := mFactors.2 p hp
      exact ⟨prime.pos, (Nat.le_of_dvd head.1 ((mFactors.mem_iff prime).mp hp)).trans head.2⟩
    change ((indexHistory depth factor history).size + 1 = history.length + 1) ∧ _
    simp only [size, true_and]
    refine ⟨?_, ?_⟩
    · change LastFactors (m :: history) (lastAt depth (writeFactors depth
        ((indexHistory depth factor history).size + 1) (factor m)
        (indexHistory depth factor history).lastPositions))
      rw [size]
      have eq := funext (lastAt_writeFactors
        (position := history.length + 1) (indexHistory depth factor history).lastPositions factorBounds)
      exact eq ▸ lastFactors_mark lastValid mFactors
    · intro a
      change (lastAt depth (writeFactors depth 1 [m] (indexHistory depth factor history).used) a != 0) = true ↔ _
      rw [lastAt_writeFactors _ (ps := [m]) (by simpa using head)]
      by_cases eq : a = m
      · subst a
        simp [markFactors]
      · simpa only [markFactors, List.contains_iff_mem, List.mem_singleton, if_neg eq,
          List.mem_cons, or_iff_right eq, List.not_mem_nil, if_false, HistoryIndex.contains] using usedValid a

theorem LaneReplayState.sound_of_saved_index {depth limit n : ℕ} {state : LaneReplayState}
    {factor historyFactor : ℕ → List ℕ} {index : HistoryIndex}
    (history : state.history = build n)
    (bounds : ∀ m ∈ state.history, 0 < m ∧ m ≤ 2 ^ (depth + 1))
    (factors : ∀ m, 0 < m → Factors m (factor m))
    (historyFactors : ∀ m ∈ state.history, 0 < m → Factors m (historyFactor m))
    (indexEq : indexHistory (depth + 1) historyFactor state.history = index)
    (lastEq : state.lastPositions = index.lastPositions)
    (checks : ∀ lane, (state.queues.get lane).checkLeaves
      (fun i d => checkSavedDeadline state.history.length
        (index.contains (depth + 1))
        (lastAt (depth + 1) state.lastPositions) factor (lane.value i) d) depth 0 = true)
    (checkedUsed : savedQueuesProtected depth limit state.history state.queues = true) :
    state.Sound depth limit n := by
  have indexSound := indexHistory_sound bounds historyFactors
  rw [indexEq] at indexSound
  obtain ⟨_, lastValid, usedValid⟩ := indexSound
  have indexed : LastFactors state.history (lastAt (depth + 1) state.lastPositions) := by
    simpa only [lastEq] using lastValid
  exact ⟨history, LaneValid.of_saved (fun k => (usedValid k).mp) indexed factors checks checkedUsed,
    indexed⟩

theorem LaneReplayState.sound_of_saved {depth limit n : ℕ} {state : LaneReplayState}
    {factor : ℕ → List ℕ}
    (history : state.history = build n)
    (bounds : ∀ m ∈ state.history, 0 < m ∧ m ≤ 2 ^ (depth + 1))
    (factors : ∀ m, 0 < m → Factors m (factor m))
    (lastEq : state.lastPositions = (indexHistory (depth + 1) factor state.history).lastPositions)
    (checks : ∀ lane, (state.queues.get lane).checkLeaves
      (fun i d => checkSavedDeadline state.history.length
        ((indexHistory (depth + 1) factor state.history).contains (depth + 1))
        (lastAt (depth + 1) state.lastPositions) factor (lane.value i) d) depth 0 = true)
    (checkedUsed : savedQueuesProtected depth limit state.history state.queues = true) :
    state.Sound depth limit n :=
  sound_of_saved_index history bounds factors (fun m _ => factors m) rfl lastEq checks checkedUsed

theorem factors_primeFactorsList {m : ℕ} (hm : 0 < m) : Factors m m.primeFactorsList :=
  ⟨Nat.prod_primeFactorsList hm.ne', fun _ => Nat.prime_of_mem_primeFactorsList⟩

def ReplayState.run (depth limit : ℕ) (factor : ℕ → List ℕ) :
    ℕ → ℕ → ReplayState → ℕ × ReplayState
  | 0, n, state => (n, state)
  | fuel + 1, n, state =>
    if n < limit then
      match state.step depth limit factor n with
      | none => (n, state)
      | some (taken, next) => run depth limit factor fuel (if taken then n + 1 else n) next
    else (n, state)

theorem ReplayState.run_sound {depth limit : ℕ} {factor : ℕ → List ℕ}
    (hf : ∀ m, 0 < m → m ≤ 2 ^ depth → Factors m (factor m))
    (fuel n : ℕ) (state : ReplayState) (sound : state.Sound depth limit n) :
    let result := state.run depth limit factor fuel n
    result.2.Sound depth limit result.1 := by
  induction fuel generalizing n state with
  | zero => exact sound
  | succ fuel ih =>
    simp only [run]
    split
    · rename_i ht
      split
      · exact sound
      · exact ih _ _ (step_sound sound ht hf (by assumption))
    · exact sound

/-- Run from a checkpoint without separately passing its index and state. -/
def advance (depth limit : ℕ) (factor : ℕ → List ℕ) (fuel : ℕ)
    (prior : ℕ × ReplayState) : ℕ × ReplayState :=
  prior.2.run depth limit factor fuel prior.1

theorem advance_add (depth limit : ℕ) (factor : ℕ → List ℕ) (a b : ℕ)
    (prior : ℕ × ReplayState) :
    advance depth limit factor (a + b) prior =
      advance depth limit factor b (advance depth limit factor a prior) := by
  induction a generalizing prior with
  | zero =>
    cases prior
    simp [advance, ReplayState.run]
  | succ a ih =>
    rcases prior with ⟨index, state⟩
    simp only [advance, Nat.succ_add, ReplayState.run]
    split
    · rename_i h
      split
      · rename_i hn
        cases b <;> simp [ReplayState.run, h, hn]
      · rename_i taken next hs
        exact ih (if taken then index + 1 else index, next)
    · rename_i ht
      cases b <;> simp [ReplayState.run, ht]

theorem ReplayState.checkpoint {depth limit fuel n nextIndex : ℕ} {factor : ℕ → List ℕ}
    {state next : ReplayState}
    (hf : ∀ m, 0 < m → m ≤ 2 ^ depth → Factors m (factor m))
    (sound : state.Sound depth limit n)
    (computed : state.run depth limit factor fuel n = (nextIndex, next)) :
    next.Sound depth limit nextIndex := by
  simpa only [computed] using run_sound hf fuel n state sound

def ComputedLaneCheckpoint (depth limit fuel : ℕ) (prior : ℕ × LaneReplayState) :=
  { next : ℕ × LaneReplayState //
    prior.2.run depth limit Nat.primeFactorsList fuel prior.1 = next }

def ComputedLaneCheckpoint.Valid {depth limit fuel : ℕ} {prior : ℕ × LaneReplayState}
    (checked : ComputedLaneCheckpoint depth limit fuel prior) : Prop :=
  checked.val.2.Sound depth limit checked.val.1

theorem ComputedLaneCheckpoint.sound {depth limit fuel : ℕ} {prior : ℕ × LaneReplayState}
    (checked : ComputedLaneCheckpoint depth limit fuel prior)
    (previous : prior.2.Sound depth limit prior.1) : checked.Valid := by
  obtain ⟨⟨index, state⟩, h⟩ := checked
  have sound := LaneReplayState.run_sound (fun _ hm _ => factors_primeFactorsList hm)
    fuel prior.1 prior.2 previous
  change state.Sound depth limit index
  simpa only [h] using sound

/-- A concrete next state paired with a kernel-checked reduction from its predecessor. -/
def ComputedCheckpoint (depth limit fuel : ℕ) (prior : ℕ × ReplayState) :=
  { next : ℕ × ReplayState //
    prior.2.run depth limit Nat.primeFactorsList fuel prior.1 = next }

def ComputedCheckpoint.Valid {depth limit fuel : ℕ} {prior : ℕ × ReplayState}
    (checked : ComputedCheckpoint depth limit fuel prior) : Prop :=
  checked.val.2.Sound depth limit checked.val.1

theorem ComputedCheckpoint.sound {depth limit fuel : ℕ} {prior : ℕ × ReplayState}
    (checked : ComputedCheckpoint depth limit fuel prior)
    (previous : prior.2.Sound depth limit prior.1) :
    checked.Valid := by
  obtain ⟨⟨index, state⟩, h⟩ := checked
  exact ReplayState.checkpoint (fun _ hm _ => factors_primeFactorsList hm) previous h

theorem term_of_build {j n : ℕ} (hj : 0 < j) (hn : j ≤ n) :
    (build n).getD (n - j) 0 = A j := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : j = n + 1
    · subst j
      simp [A, build, List.getD]
    · have hle : j ≤ n := by omega
      have hidx : n + 1 - j = (n - j) + 1 := by omega
      rw [hidx, build]
      simpa using ih hle

/-- Test divisors from the square root down to two. -/
def noDivisors (n : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => n % (k + 2) != 0 && noDivisors n k

theorem noDivisors_spec (n count : ℕ) :
    noDivisors n count = true ↔ ∀ d, 2 ≤ d → d ≤ count + 1 → ¬ d ∣ n := by
  induction count with
  | zero =>
    simp only [noDivisors, true_iff]
    intro d hlo hhi
    omega
  | succ k ih =>
    simp only [noDivisors, Bool.and_eq_true, bne_iff_ne, ih]
    constructor
    · rintro ⟨last, earlier⟩ d hlo hhi
      by_cases h : d = k + 2
      · subst d
        exact fun hd => last (Nat.mod_eq_zero_of_dvd hd)
      · exact earlier d hlo (by omega)
    · intro h
      refine ⟨?_, fun d hlo hhi => h d hlo (by omega)⟩
      exact fun he => h (k + 2) (by omega) (by omega) (Nat.dvd_of_mod_eq_zero he)

def primeTest (n : ℕ) : Bool :=
  decide (2 ≤ n) && noDivisors n (n.sqrt - 1)

theorem primeTest_spec (n : ℕ) : primeTest n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [primeTest, Bool.and_eq_true, decide_eq_true_eq, noDivisors_spec]
  constructor
  · rintro ⟨h, check⟩
    exact ⟨h, fun d hlo hhi => check d hlo (by omega)⟩
  · rintro ⟨h, check⟩
    exact ⟨h, fun d hlo hhi => check d hlo (by omega)⟩

theorem build_cons (n : ℕ) : build (n + 1) = A (n + 1) :: build n := rfl

private theorem next_eligible_and_closed (n : ℕ) :
    Eligible (build n) (A (n + 1)) ∧
    (∀ a ∈ build (n + 1), 0 < a) ∧
    ∀ a ∈ build (n + 1), ∀ d, d ∣ a → d ∈ build (n + 1) := by
  induction n with
  | zero =>
    have h : Eligible (build 0) 1 := by simp [Eligible, build]
    have he := build_succ_of_least h (fun k hk hk' => by have := hk'.1; omega)
    rw [build_cons] at he
    have head : A 1 = 1 := (List.cons.inj he).1
    refine ⟨head.symm ▸ h, ?_⟩
    rw [build_cons, he]
    simp [build, Nat.dvd_one]
  | succ n ih =>
    let history := build (n + 1)
    obtain ⟨p, hlarge, prime⟩ := Nat.exists_infinite_primes (history.sum + 1)
    have small : ∀ a ∈ history, a < p := fun a ha =>
      lt_of_lt_of_le (Nat.lt_succ_of_le (List.le_sum_of_mem ha)) hlarge
    have hp : Eligible history p := by
      refine ⟨prime.pos, fun hm => (Nat.lt_irrefl _) (small _ hm), fun i hi => ?_⟩
      have hi' := lt_of_lt_of_le hi (min_le_right _ _)
      rw [List.getD_eq_getElem _ _ hi']
      exact prime.coprime_iff_not_dvd.mpr fun hd =>
        (not_le_of_gt (small _ (List.getElem_mem hi'))) (Nat.le_of_dvd (ih.2.1 _ (List.getElem_mem hi')) hd)
    have chosen : Eligible history (A (n + 2)) :=
      Nat.sInf_mem (s := {m | Eligible history m}) ⟨p, hp⟩
    refine ⟨chosen, ?_⟩
    rw [build_cons]
    constructor
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact chosen.1
      · exact ih.2.1 _ ha
    · intro a ha d hd
      rcases List.mem_cons.mp ha with rfl | ha
      · by_cases eq : d = A (n + 2)
        · exact List.mem_cons.mpr (.inl eq)
        · by_cases used : d ∈ history
          · exact List.mem_cons.mpr (.inr used)
          · have lt : d < A (n + 2) := lt_of_le_of_ne (Nat.le_of_dvd chosen.1 hd) eq
            have hdEligible : Eligible history d :=
              ⟨Nat.pos_of_dvd_of_pos hd chosen.1, used, fun i hi =>
                (chosen.2.2 i (hi.trans_le (min_le_min_right _ lt.le))).of_dvd_left hd⟩
            exact (not_le_of_gt lt (Nat.sInf_le (s := {m | Eligible history m}) hdEligible)).elim
      · exact List.mem_cons_of_mem _ (ih.2.2 a ha d hd)

private theorem unused_prime_eligible {n p : ℕ} (prime : p.Prime) (unused : p ∉ build n) :
    Eligible (build n) p := by
  refine ⟨prime.pos, unused, ?_⟩
  cases n with
  | zero => simp [build]
  | succ n =>
    intro i hi
    have hi' := lt_of_lt_of_le hi (min_le_right _ _)
    rw [List.getD_eq_getElem _ _ hi']
    exact prime.coprime_iff_not_dvd.mpr fun divides =>
      unused ((next_eligible_and_closed n).2.2 _ (List.getElem_mem hi') _ divides)

/-- A composite below the next unused prime is blocked if its window covers
the full history: its least prime factor has already occurred. -/
theorem large_composite_blocked {n p m : ℕ}
    (least : ∀ q : ℕ, q.Prime → q ∉ build n → p ≤ q)
    (two : 2 ≤ m) (composite : ¬ m.Prime) (below : m < p) (window : n ≤ m) :
    ¬ Eligible (build n) m := by
  intro candidate
  have factorPrime := Nat.minFac_prime (show m ≠ 1 by omega)
  have factorBelow := (Nat.not_prime_iff_minFac_lt two).mp composite
  have used : m.minFac ∈ build n := by
    by_contra absent
    exact (not_le_of_gt (factorBelow.trans below)) (least _ factorPrime absent)
  obtain ⟨i, inside, occurrence⟩ := List.mem_iff_getElem.mp used
  have near : i < min m (build n).length := by
    rw [min_eq_right ((build_length n).le.trans window)]
    exact inside
  have coprime := candidate.2.2 i near
  rw [List.getD_eq_getElem _ _ inside, occurrence] at coprime
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨m.minFac, factorPrime, Nat.minFac_dvd m, dvd_rfl⟩) coprime

theorem one_mem_build_succ (n : ℕ) : 1 ∈ build (n + 1) := by
  induction n with
  | zero =>
    have eligible : Eligible (build 0) 1 := by simp [Eligible, build]
    rw [build_succ_of_least eligible (fun k lower h => by have := h.1; omega)]
    exact List.mem_cons_self
  | succ n ih =>
    rw [build_cons]
    exact List.mem_cons_of_mem _ ih

/-- Once 1 is used, only smaller composites with short windows can prevent
an eligible candidate at or below the next unused prime from being chosen. -/
theorem build_succ_of_small_composites {n p m : ℕ} (started : 0 < n)
    (least : ∀ q : ℕ, q.Prime → q ∉ build n → p ≤ q)
    (chosen : Eligible (build n) m) (bound : m ≤ p)
    (checked : ∀ k, 2 ≤ k → k < m → k < n → ¬ k.Prime → ¬ Eligible (build n) k) :
    build (n + 1) = m :: build n := by
  apply build_succ_of_least chosen
  intro k smaller candidate
  by_cases one : k = 1
  · subst k
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero started.ne'
    exact candidate.2.1 (one_mem_build_succ n)
  have two : 2 ≤ k := by have positive := candidate.1; omega
  by_cases prime : k.Prime
  · exact (not_le_of_gt (smaller.trans_le bound)) (least k prime candidate.2.1)
  by_cases short : k < n
  · exact checked k two smaller short prime candidate
  · exact large_composite_blocked least two prime (smaller.trans_le bound) (by omega) candidate

/-- Large primes cannot divide a smaller candidate. Replace them by 1
while retaining their positions for the candidate's lookback window. -/
def shortHistory (cap : ℕ) (history : List ℕ) : List ℕ :=
  history.map (fun m => if cap < m then 1 else m)

theorem eligible_shortHistory {cap m : ℕ} {history : List ℕ}
    (two : 2 ≤ m) (small : m ≤ cap)
    (large : ∀ a ∈ history, cap < a → a.Prime) :
    Eligible (shortHistory cap history) m ↔ Eligible history m := by
  have lengthEq : (shortHistory cap history).length = history.length := by simp [shortHistory]
  have membership : m ∈ shortHistory cap history ↔ m ∈ history := by
    unfold shortHistory
    constructor
    · intro present
      obtain ⟨a, ha, value⟩ := List.mem_map.mp present
      by_cases aboveCap : cap < a
      · simp [aboveCap] at value
        omega
      · rw [if_neg aboveCap] at value
        exact value ▸ ha
    · intro present
      exact List.mem_map.mpr ⟨m, present, if_neg (not_lt_of_ge small)⟩
  have entries (i : ℕ) (inside : i < history.length) :
      Nat.Coprime m ((shortHistory cap history).getD i 0) ↔
        Nat.Coprime m (history.getD i 0) := by
    rw [List.getD_eq_getElem _ _ (by simpa only [lengthEq] using inside),
      List.getD_eq_getElem _ _ inside]
    simp only [shortHistory, List.getElem_map]
    split
    · rename_i aboveCap
      have prime := large _ (List.getElem_mem inside) aboveCap
      have notDivides : ¬ history[i] ∣ m := by
        intro divides
        have le := Nat.le_of_dvd (show 0 < m by omega) divides
        omega
      exact iff_of_true (Nat.coprime_one_right _) (prime.coprime_iff_not_dvd.mpr notDivides).symm
    · rfl
  unfold Eligible
  rw [lengthEq, membership]
  constructor
  · intro h
    exact ⟨h.1, h.2.1, fun i near => (entries i ((lt_min_iff.mp near).2)).mp (h.2.2 i near)⟩
  · intro h
    exact ⟨h.1, h.2.1, fun i near => (entries i ((lt_min_iff.mp near).2)).mpr (h.2.2 i near)⟩

/-- A position known to be prime is determined by the unused primes in the prefix. -/
theorem prime_step_of_least_unused {n p : ℕ} (chosenPrime : (A (n + 1)).Prime)
    (prime : p.Prime) (unused : p ∉ build n)
    (least : ∀ q : ℕ, q.Prime → q ∉ build n → p ≤ q) :
    build (n + 1) = p :: build n := by
  rw [build_cons]
  congr 1
  apply le_antisymm
  · exact Nat.sInf_le (s := {m | Eligible (build n) m}) (unused_prime_eligible prime unused)
  · exact least _ chosenPrime (next_eligible_and_closed n).1.2.1

/-- The nonprime table specifies a value at each marked position. Unmarked
positions must contain primes. -/
def PrefixProfile (label : ℕ → Option ℕ) (n : ℕ) : Prop :=
  ∀ i, 1 ≤ i → i ≤ n →
    match label i with
    | some m => A i = m
    | none => (A i).Prime

/-- Each inferred prime is the least prime absent from the preceding terms. -/
inductive PrefixTrace (label : ℕ → Option ℕ) : ℕ → List ℕ → Prop where
  | empty : PrefixTrace label 0 []
  | marked {n m : ℕ} {history : List ℕ} :
      PrefixTrace label n history → label (n + 1) = some m →
      PrefixTrace label (n + 1) (m :: history)
  | prime {n p : ℕ} {history : List ℕ} :
      PrefixTrace label n history → label (n + 1) = none →
      p.Prime → p ∉ history → (∀ q : ℕ, q.Prime → q ∉ history → p ≤ q) →
      PrefixTrace label (n + 1) (p :: history)

theorem PrefixTrace.build_eq {label : ℕ → Option ℕ} {n : ℕ} {history : List ℕ}
    (trace : PrefixTrace label n history) (profile : PrefixProfile label n) :
    build n = history := by
  induction trace with
  | empty => rfl
  | @marked n m _ step mark ih =>
    have old := ih (fun i hi hn => profile i hi (by omega))
    have value := profile (n + 1) (by omega) le_rfl
    rw [mark] at value
    rw [build_cons, value, old]
  | @prime n p _ step mark prime unused least ih =>
    have old := ih (fun i hi hn => profile i hi (by omega))
    have value := profile (n + 1) (by omega) le_rfl
    rw [mark] at value
    rw [prime_step_of_least_unused value prime (old ▸ unused) (old ▸ least), old]

theorem PrefixTrace.profile {label : ℕ → Option ℕ} {n : ℕ} {history : List ℕ}
    (trace : PrefixTrace label n history) (correct : build n = history) :
    PrefixProfile label n := by
  induction trace with
  | empty => intro i hi hn; omega
  | @marked n m _ _ mark ih =>
    rw [build_cons] at correct
    obtain ⟨this, old⟩ := List.cons.inj correct
    intro i hi hn
    by_cases h : i = n + 1
    · subst i
      simpa only [mark] using this
    · exact ih old i hi (by omega)
  | @prime n p _ _ mark prime _ _ ih =>
    rw [build_cons] at correct
    obtain ⟨this, old⟩ := List.cons.inj correct
    intro i hi hn
    by_cases h : i = n + 1
    · subst i
      simpa only [mark, this] using prime
    · exact ih old i hi (by omega)

theorem PrefixTrace.large_prime {label : ℕ → Option ℕ} {n cut : ℕ} {history : List ℕ}
    (trace : PrefixTrace label n history) (small : ∀ i m, label i = some m → m ≤ cut) :
    ∀ x ∈ history, cut < x → x.Prime := by
  induction trace with
  | empty => simp
  | @marked n m _ step mark ih =>
    intro x hx larger
    rcases List.mem_cons.mp hx with rfl | old
    · exact (not_lt_of_ge (small _ _ mark) larger).elim
    · exact ih x old larger
  | @prime n p _ step mark prime unused least ih =>
    intro x hx larger
    rcases List.mem_cons.mp hx with rfl | old
    · exact prime
    · exact ih x old larger

/-- Only marked nonprime values need to be factored when indexing a known prefix. -/
def historyFactors (cut m : ℕ) : List ℕ :=
  if cut < m then [m] else m.primeFactorsList

theorem historyFactors_spec {cut m : ℕ} (positive : 0 < m) (large : cut < m → m.Prime) :
    Factors m (historyFactors cut m) := by
  unfold historyFactors
  split
  · rename_i h
    exact ⟨by simp, by simpa using large h⟩
  · exact factors_primeFactorsList positive

theorem PrefixTrace.historyIndex {label : ℕ → Option ℕ} {n depth cut : ℕ} {history : List ℕ}
    (trace : PrefixTrace label n history) (small : ∀ i m, label i = some m → m ≤ cut)
    (bounds : ∀ m ∈ history, 0 < m ∧ m ≤ 2 ^ depth) :
    let index := indexHistory depth (historyFactors cut) history
    index.size = history.length ∧ LastFactors history (lastAt depth index.lastPositions) ∧
      ∀ m, index.contains depth m = true ↔ m ∈ history :=
  indexHistory_sound bounds (fun m mem pos => historyFactors_spec pos (trace.large_prime small m mem))

def PrimePool (bound : ℕ) (history primes : List ℕ) : Prop :=
  primes.Pairwise (· < ·) ∧
  ∀ p : ℕ, p ∈ primes ↔ p.Prime ∧ p ≤ bound ∧ p ∉ history

def initialPrimes (bound : ℕ) : List ℕ := (List.range (bound + 1)).filter primeTest

theorem initialPrimes_spec (bound : ℕ) : PrimePool bound [] (initialPrimes bound) := by
  refine ⟨List.pairwise_lt_range.filter _, fun p => ?_⟩
  simp only [initialPrimes, List.mem_filter, List.mem_range, primeTest_spec, List.not_mem_nil,
    not_false_eq_true, and_true, Nat.lt_succ_iff]
  exact and_comm

/-- Trial division with a shared table of small primes. -/
def primeTestUsing (basis : List ℕ) (n : ℕ) : Bool :=
  decide (2 ≤ n) && basis.all fun p => n == p || n % p != 0

theorem primeTestUsing_spec {basis : List ℕ} {bound n : ℕ}
    (complete : ∀ p : ℕ, p ∈ basis ↔ p.Prime ∧ p ≤ bound) (within : n.sqrt ≤ bound) :
    primeTestUsing basis n = true ↔ n.Prime := by
  simp only [primeTestUsing, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    beq_iff_eq, bne_iff_ne]
  constructor
  · intro h
    apply Nat.prime_def_le_sqrt.mpr
    refine ⟨h.1, fun d hd hsmall divides => ?_⟩
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
    have hle : p ≤ d := Nat.le_of_dvd (by omega) hpd
    have mem := (complete p).mpr ⟨hp, hle.trans (hsmall.trans within)⟩
    rcases h.2 p mem with same | rejects
    · have hpWithin : p ≤ n.sqrt := hle.trans hsmall
      rw [← same] at hpWithin
      exact (not_le_of_gt (Nat.sqrt_lt_self (by omega : 1 < n))) hpWithin
    · exact rejects (Nat.mod_eq_zero_of_dvd (hpd.trans divides))
  · intro prime
    refine ⟨prime.two_le, fun p hp => ?_⟩
    by_cases divides : p ∣ n
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq (complete p |>.mp hp).1 prime).mp divides).symm
    · exact Or.inr fun h => divides (Nat.dvd_of_mod_eq_zero h)

/-- Decode proposed prime positions. Each interval is checked independently
against `primeSegment`; the gaps alone carry no primality claim. -/
def unpackPrimeGaps (radix : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | count + 1, start, packed =>
    let next := start + packed % radix
    next :: unpackPrimeGaps radix count next (packed / radix)

def primeSegment (basis : List ℕ) (start count : ℕ) : List ℕ :=
  (List.range' start count).filter (primeTestUsing basis)

theorem primeSegment_append (basis : List ℕ) (start left right : ℕ) :
    primeSegment basis start (left + right) =
      primeSegment basis start left ++ primeSegment basis (start + left) right := by
  unfold primeSegment
  rw [← List.filter_append]
  congr 1
  apply List.range'_eq_append_iff.mpr
  exact ⟨left, by omega, rfl, by simp⟩

theorem primeSegment_pool {basis : List ℕ} {basisBound bound : ℕ}
    (complete : ∀ p : ℕ, p ∈ basis ↔ p.Prime ∧ p ≤ basisBound)
    (within : bound.sqrt ≤ basisBound) :
    PrimePool bound [] (primeSegment basis 0 (bound + 1)) := by
  have eq : primeSegment basis 0 (bound + 1) = initialPrimes bound := by
    unfold primeSegment initialPrimes
    rw [← List.range_eq_range']
    apply List.filter_congr
    intro n hn
    apply Bool.eq_iff_iff.mpr
    have le : n ≤ bound := Nat.lt_succ_iff.mp (List.mem_range.mp hn)
    exact (primeTestUsing_spec complete ((Nat.sqrt_le_sqrt le).trans within)).trans
      (primeTest_spec n).symm
  rw [eq]
  exact initialPrimes_spec bound

/-- Each row gives the interval length and exactly the primes in that interval. -/
def PrimeChunks (basis : List ℕ) : ℕ → List (ℕ × List ℕ) → Prop
  | _, [] => True
  | start, (size, primes) :: rest =>
    primeSegment basis start size = primes ∧ PrimeChunks basis (start + size) rest

theorem PrimeChunks.concat {basis : List ℕ} {start : ℕ} {chunks : List (ℕ × List ℕ)}
    (checked : PrimeChunks basis start chunks) :
    primeSegment basis start (chunks.map Prod.fst).sum = chunks.flatMap Prod.snd := by
  induction chunks generalizing start with
  | nil => simp [primeSegment]
  | cons chunk chunks ih =>
    rcases chunk with ⟨size, primes⟩
    obtain ⟨first, rest⟩ := checked
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons]
    rw [primeSegment_append, first, ih rest]

theorem PrimeChunks.pool {basis : List ℕ} {basisBound bound : ℕ} {chunks : List (ℕ × List ℕ)}
    (complete : ∀ p : ℕ, p ∈ basis ↔ p.Prime ∧ p ≤ basisBound)
    (within : bound.sqrt ≤ basisBound) (size : (chunks.map Prod.fst).sum = bound + 1)
    (checked : PrimeChunks basis 0 chunks) :
    PrimePool bound [] (chunks.flatMap Prod.snd) := by
  rw [← checked.concat, size]
  exact primeSegment_pool complete within

private theorem PrimePool.marked {bound m : ℕ} {history primes : List ℕ}
    (pool : PrimePool bound history primes) (composite : ¬ m.Prime) :
    PrimePool bound (m :: history) primes := by
  refine ⟨pool.1, fun p => ?_⟩
  simp only [pool.2, List.mem_cons, not_or]
  constructor
  · intro h
    exact ⟨h.1, h.2.1, fun eq => composite (eq ▸ h.1), h.2.2⟩
  · intro h
    exact ⟨h.1, h.2.1, h.2.2.2⟩

private theorem PrimePool.take {bound p : ℕ} {history rest : List ℕ}
    (pool : PrimePool bound history (p :: rest)) :
    p.Prime ∧ p ∉ history ∧ (∀ q : ℕ, q.Prime → q ∉ history → p ≤ q) ∧
      PrimePool bound (p :: history) rest := by
  have hp := (pool.2 p).mp List.mem_cons_self
  obtain ⟨lower, ordered⟩ := List.pairwise_cons.mp pool.1
  refine ⟨hp.1, hp.2.2, ?_, ordered, fun q => ?_⟩
  · intro q hq unused
    by_cases hbound : q ≤ bound
    · rcases List.mem_cons.mp ((pool.2 q).mpr ⟨hq, hbound, unused⟩) with rfl | inRest
      · exact le_rfl
      · exact (lower q inRest).le
    · exact hp.2.1.trans (lt_of_not_ge hbound).le
  · constructor
    · intro inRest
      have hq := (pool.2 q).mp (List.mem_cons_of_mem _ inRest)
      exact ⟨hq.1, hq.2.1, fun used => (List.mem_cons.mp used).elim
        (fun eq => (ne_of_lt (lower q inRest)) eq.symm) hq.2.2⟩
    · rintro ⟨hq, hqBound, unused⟩
      rcases List.mem_cons.mp ((pool.2 q).mpr ⟨hq, hqBound,
        fun old => unused (List.mem_cons_of_mem _ old)⟩) with eq | inRest
      · exact (unused (List.mem_cons.mpr (.inl eq))).elim
      · exact inRest

/-- Append the requested prefix positions, using the next unused prime at
every unmarked position. A marked prime or exhausted pool is rejected. -/
def reconstructPrefix (label : ℕ → Option ℕ) :
    ℕ → ℕ → List ℕ → List ℕ → Option (List ℕ × List ℕ)
  | 0, _, history, primes => some (history, primes)
  | fuel + 1, n, history, primes =>
    match label (n + 1) with
    | some m =>
      if primeTest m then none else reconstructPrefix label fuel (n + 1) (m :: history) primes
    | none =>
      match primes with
      | [] => none
      | p :: rest => reconstructPrefix label fuel (n + 1) (p :: history) rest

theorem reconstructPrefix_sound {label : ℕ → Option ℕ} {bound fuel n : ℕ}
    {history primes next rest : List ℕ} (trace : PrefixTrace label n history)
    (pool : PrimePool bound history primes)
    (result : reconstructPrefix label fuel n history primes = some (next, rest)) :
    PrefixTrace label (n + fuel) next ∧ PrimePool bound next rest := by
  induction fuel generalizing n history primes with
  | zero =>
    simp only [reconstructPrefix, Option.some.injEq, Prod.mk.injEq] at result
    obtain ⟨rfl, rfl⟩ := result
    exact ⟨trace, pool⟩
  | succ fuel ih =>
    simp only [reconstructPrefix] at result
    rw [show n + (fuel + 1) = n + 1 + fuel by omega]
    split at result
    · rename_i m mark
      split at result
      · contradiction
      · rename_i hn
        have hcomposite : ¬ m.Prime := fun hp => hn ((primeTest_spec m).mpr hp)
        exact ih (trace.marked mark) (pool.marked hcomposite) result
    · rename_i mark
      split at result
      · contradiction
      · obtain ⟨prime, unused, least, more⟩ := pool.take
        exact ih (trace.prime mark prime unused least) more result

/-- The scan retains precisely the future part of the ordered nonprime table. -/
def MarkCursor (label : ℕ → Option ℕ) (n : ℕ) (marks : List (ℕ × ℕ)) : Prop :=
  marks.Pairwise (fun a b => a.1 < b.1) ∧
  (∀ entry ∈ marks, n < entry.1) ∧
  ∀ i, n < i → marks.lookup i = label i

private theorem lookup_none_before {marks : List (ℕ × ℕ)} {i : ℕ}
    (above : ∀ entry ∈ marks, i < entry.1) : marks.lookup i = none := by
  induction marks with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨index, value⟩ := entry
    have ne : i ≠ index := (above _ List.mem_cons_self).ne
    have no : (i == index) = false := Bool.eq_false_iff.mpr (fun h => ne (beq_iff_eq.mp h))
    simp [List.lookup, no, ih (fun a ha => above a (List.mem_cons_of_mem _ ha))]

def nextMark (i : ℕ) (marks : List (ℕ × ℕ)) : Option ℕ × List (ℕ × ℕ) :=
  match marks with
  | [] => (none, [])
  | (index, value) :: rest =>
    if i = index then (some value, rest) else (none, marks)

theorem MarkCursor.next {label : ℕ → Option ℕ} {n : ℕ} {marks : List (ℕ × ℕ)}
    (cursor : MarkCursor label n marks) :
    (nextMark (n + 1) marks).1 = label (n + 1) ∧
      MarkCursor label (n + 1) (nextMark (n + 1) marks).2 := by
  obtain ⟨ordered, later, lookup⟩ := cursor
  cases marks with
  | nil =>
    exact ⟨lookup _ (by omega), .nil, by simp [nextMark], fun i hi => lookup i (by omega)⟩
  | cons entry rest =>
    obtain ⟨index, value⟩ := entry
    obtain ⟨before, orderRest⟩ := List.pairwise_cons.mp ordered
    have nextLe : n + 1 ≤ index := later _ List.mem_cons_self
    by_cases h : n + 1 = index
    · simp only [nextMark, if_pos h]
      refine ⟨?_, orderRest, ?_, ?_⟩
      · simpa only [h, List.lookup_cons_self] using lookup (n + 1) (by omega)
      · intro entry mem
        exact h.symm ▸ before entry mem
      · intro i hi
        have ne : i ≠ index := by omega
        have no : (i == index) = false := Bool.eq_false_iff.mpr (fun he => ne (beq_iff_eq.mp he))
        simpa [List.lookup, no] using lookup i (by omega)
    · simp only [nextMark, if_neg h]
      have allLater : ∀ entry ∈ (index, value) :: rest, n + 1 < entry.1 := by
        intro entry mem
        rcases List.mem_cons.mp mem with rfl | inRest
        · exact lt_of_le_of_ne nextLe h
        · exact (lt_of_le_of_ne nextLe h).trans (before entry inRest)
      refine ⟨?_, ordered, allLater, fun i hi => lookup i (by omega)⟩
      simpa only [lookup_none_before allLater] using lookup (n + 1) (by omega)

/-- Check proposed terms in forward order. Both the marked positions and
the unused prime table are consumed by a single scan. -/
def verifyPrefix : ℕ → List ℕ → List (ℕ × ℕ) → List ℕ →
    Option (List (ℕ × ℕ) × List ℕ)
  | _, [], marks, primes => some (marks, primes)
  | n, m :: terms, marks, primes =>
    let (mark, more) := nextMark (n + 1) marks
    match mark with
    | some expected =>
      if m == expected && !primeTest m then verifyPrefix (n + 1) terms more primes else none
    | none =>
      match primes with
      | [] => none
      | p :: rest => if m == p then verifyPrefix (n + 1) terms more rest else none

theorem verifyPrefix_append (n : ℕ) (front back : List ℕ)
    (marks : List (ℕ × ℕ)) (primes : List ℕ) :
    verifyPrefix n (front ++ back) marks primes =
      (verifyPrefix n front marks primes).bind
        (fun (more, rest) => verifyPrefix (n + front.length) back more rest) := by
  induction front generalizing n marks primes with
  | nil => simp [verifyPrefix]
  | cons m front ih =>
    simp only [List.cons_append, List.length_cons, verifyPrefix]
    rw [show n + (front.length + 1) = n + 1 + front.length by omega]
    cases (nextMark (n + 1) marks).1 with
    | some expected =>
      by_cases good : (m == expected && !primeTest m) = true
      · simp [good, ih]
      · simp [good]
    | none =>
      cases primes with
      | nil => simp
      | cons p rest =>
        by_cases good : (m == p) = true
        · simp [good, ih]
        · simp [good]

theorem verifyPrefix_sound {label : ℕ → Option ℕ} {bound n : ℕ}
    {terms history primes remaining : List ℕ} {marks unmarked : List (ℕ × ℕ)}
    (trace : PrefixTrace label n history) (pool : PrimePool bound history primes)
    (cursor : MarkCursor label n marks)
    (checked : verifyPrefix n terms marks primes = some (unmarked, remaining)) :
    PrefixTrace label (n + terms.length) (terms.reverse ++ history) ∧
      PrimePool bound (terms.reverse ++ history) remaining ∧
      MarkCursor label (n + terms.length) unmarked := by
  induction terms generalizing n history primes marks with
  | nil =>
    simp only [verifyPrefix, Option.some.injEq, Prod.mk.injEq] at checked
    obtain ⟨rfl, rfl⟩ := checked
    simpa using And.intro trace (And.intro pool cursor)
  | cons m terms ih =>
    have step := cursor.next
    have checked' := checked
    simp only [verifyPrefix] at checked'
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      show n + (terms.length + 1) = n + 1 + terms.length by omega]
    split at checked'
    · rename_i expected specified
      split at checked'
      · rename_i ok
        have ok' : m = expected ∧ ¬ m.Prime := by
          simpa [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, primeTest_spec] using ok
        have point : label (n + 1) = some m := step.1.symm.trans (specified.trans (congrArg some ok'.1.symm))
        exact ih (trace.marked point) (pool.marked ok'.2) step.2 checked'
      · contradiction
    · rename_i unspecified
      have point : label (n + 1) = none := step.1.symm.trans unspecified
      split at checked'
      · contradiction
      · rename_i p rest
        split at checked'
        · rename_i eq
          have hm : m = p := by simpa using eq
          subst m
          obtain ⟨prime, unused, least, restPool⟩ := pool.take
          exact ih (trace.prime point prime unused least) restPool step.2 checked'
        · contradiction

theorem verifyPrefix_trace {bound : ℕ} {terms primes : List ℕ} {marks : List (ℕ × ℕ)}
    (pool : PrimePool bound [] primes)
    (ordered : marks.Pairwise (fun a b => a.1 < b.1))
    (positive : ∀ entry ∈ marks, 0 < entry.1)
    (checked : (verifyPrefix 0 terms marks primes).isSome = true) :
    PrefixTrace (fun i => marks.lookup i) terms.length terms.reverse := by
  cases h : verifyPrefix 0 terms marks primes with
  | none => simp [h] at checked
  | some pair =>
    obtain ⟨unmarked, remaining⟩ := pair
    have cursor : MarkCursor (fun i => marks.lookup i) 0 marks :=
      ⟨ordered, positive, fun _ _ => rfl⟩
    simpa using (verifyPrefix_sound .empty pool cursor h).1

private theorem history_lt_unused_prime {n p : ℕ} (prime : p.Prime) (unused : p ∉ build n) :
    ∀ a ∈ build n, a < p := by
  induction n with
  | zero => simp [build]
  | succ n ih =>
    rw [build_cons] at unused ⊢
    intro a ha
    have oldUnused : p ∉ build n := fun h => unused (List.mem_cons_of_mem _ h)
    rcases List.mem_cons.mp ha with rfl | ha
    · exact lt_of_le_of_ne
        (Nat.sInf_le (s := {m | Eligible (build n) m}) (unused_prime_eligible prime oldUnused))
        (fun he => unused (List.mem_cons.mpr (.inl he.symm)))
    · exact ih oldUnused _ ha

theorem link_iff_prime_pair {j : ℕ} (hj : 0 < j) : Link j ↔ (A j).Prime ∧ (A (j + 1)).Prime := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  constructor
  · exact fun h => ⟨h.1, h.2.1⟩
  · rintro ⟨prime, nextPrime⟩
    have unused := (next_eligible_and_closed n).1.2.1
    have nextUnused := (next_eligible_and_closed (n + 1)).1.2.1
    refine ⟨prime, nextPrime, history_lt_unused_prime nextPrime nextUnused _ ?_, ?_⟩
    · rw [build_cons]
      exact List.mem_cons_self
    · intro q low high qp
      have qUnused : q ∉ build (n + 1) := by
        rw [build_cons]
        rintro h
        rcases List.mem_cons.mp h with eq | old
        · exact (ne_of_lt low eq.symm).elim
        · exact (not_lt_of_ge low.le) (history_lt_unused_prime prime unused q old)
      exact (not_le_of_gt high) (Nat.sInf_le (s := {m | Eligible (build (n + 1)) m})
        (unused_prime_eligible qp qUnused))

def primePair (a b : ℕ) : Bool := primeTest a && primeTest b

def replayTerm (history : List ℕ) (j : ℕ) : ℕ :=
  history.getD (history.length - j) 0

def replayLink (history : List ℕ) (j : ℕ) : Bool :=
  primePair (replayTerm history j) (replayTerm history (j + 1))

theorem replayTerm_spec {j n : ℕ} (hj : 0 < j) (hn : j ≤ n) :
    replayTerm (build n) j = A j := by
  rw [replayTerm, build_length]
  exact term_of_build hj hn

theorem replayLink_spec {j n : ℕ} (hj : 0 < j) (hn : j + 1 ≤ n) :
    replayLink (build n) j = true ↔ Link j := by
  rw [replayLink, replayTerm_spec hj (by omega), replayTerm_spec (by omega) hn]
  simpa only [primePair, Bool.and_eq_true, primeTest_spec] using (link_iff_prime_pair hj).symm

def runBy (term : ℕ → ℕ) (len j : ℕ) : Bool :=
  let link := fun i => primePair (term i) (term (i + 1))
  primeTest (term j) &&
    (j == 1 || !link (j - 1)) &&
    (List.range (len - 1)).all (fun i => link (j + i)) &&
    !link (j + len - 1)

def replayRun (history : List ℕ) (len j : ℕ) : Bool :=
  runBy (replayTerm history) len j

theorem replayRun_sound {len j n : ℕ} (hlen : 0 < len) (hj : 0 < j) (hn : j + len ≤ n)
    (h : replayRun (build n) len j = true) : IsRunStart len j := by
  simp only [replayRun, runBy, Bool.and_eq_true] at h
  change ((primeTest (replayTerm (build n) j) = true ∧
      (j == 1 || !replayLink (build n) (j - 1)) = true) ∧
      (List.range (len - 1)).all (fun i => replayLink (build n) (j + i)) = true) ∧
      (!replayLink (build n) (j + len - 1)) = true at h
  obtain ⟨⟨⟨hprime, hprev⟩, hlinks⟩, hnext⟩ := h
  have negLink : ∀ k, 0 < k → k + 1 ≤ n → (!replayLink (build n) k) = true → ¬ Link k := by
    intro k hk hkn hno hlink
    have he := (replayLink_spec hk hkn).mpr hlink
    simp [he] at hno
  refine ⟨?_, ?_, ?_, negLink _ (by omega) (by omega) hnext⟩
  · rw [replayTerm_spec hj (by omega)] at hprime
    exact (primeTest_spec _).mp hprime
  · intro htwo
    have hne : j ≠ 1 := by omega
    exact negLink _ (by omega) (by omega) (by simpa [hne] using hprev)
  · intro i hi
    have hmem : i ∈ List.range (len - 1) := List.mem_range.mpr (by omega)
    exact (replayLink_spec (by omega) (by omega)).mp (List.all_eq_true.mp hlinks _ hmem)

theorem runBy_congr {f g : ℕ → ℕ} {len j : ℕ} (hj : 0 < j) (hlen : 0 < len)
    (same : ∀ i, j - 1 ≤ i → i ≤ j + len → f i = g i) : runBy f len j = runBy g len j := by
  have links : ∀ i, j - 1 ≤ i → i + 1 ≤ j + len →
      primePair (f i) (f (i + 1)) = primePair (g i) (g (i + 1)) := by
    intro i hlo hi
    rw [same i hlo (by omega), same (i + 1) (by omega) hi]
  have middle :
      (List.range (len - 1)).all (fun i => primePair (f (j + i)) (f (j + i + 1))) =
      (List.range (len - 1)).all (fun i => primePair (g (j + i)) (g (j + i + 1))) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, List.mem_range]
    refine ⟨fun h i hi => ?_, fun h i hi => ?_⟩
    · rw [← links (j + i) (by omega) (by omega)]
      exact h i hi
    · rw [links (j + i) (by omega) (by omega)]
      exact h i hi
  simp only [runBy]
  rw [same j (by omega) (by omega), links (j - 1) le_rfl (by omega), middle,
    links (j + len - 1) (by omega) (by omega)]

private theorem getD_drop_nat (history : List ℕ) (offset i : ℕ) :
    (history.drop offset).getD i 0 = history.getD (offset + i) 0 := by
  induction offset generalizing history with
  | zero => simp
  | succ offset ih =>
    cases history with
    | nil => simp
    | cons x xs =>
      simpa only [List.drop_succ_cons, Nat.succ_add, List.getD_cons_succ] using ih xs

private theorem getD_take_nat (history : List ℕ) {size i : ℕ} (hi : i < size) :
    (history.take size).getD i 0 = history.getD i 0 := by
  induction size generalizing history i with
  | zero => omega
  | succ size ih =>
    cases history with
    | nil => simp
    | cons x xs =>
      cases i with
      | zero => simp
      | succ i =>
        simpa only [List.take_succ_cons, List.getD_cons_succ] using ih xs (by omega : i < size)

def witnessSlice (history : List ℕ) (tick len j : ℕ) : List ℕ :=
  (history.drop (tick - (j + len))).take (len + 2)

def sliceRun (window : List ℕ) (len j : ℕ) : Bool :=
  runBy (fun i => window.getD (j + len - i) 0) len j

def windowRun (history : List ℕ) (tick len j : ℕ) : Bool :=
  sliceRun (witnessSlice history tick len j) len j

theorem windowRun_sound {history : List ℕ} {tick len j : ℕ}
    (correct : history = build tick) (hj : 0 < j) (hlen : 0 < len) (bound : j + len ≤ tick)
    (checked : windowRun history tick len j = true) : IsRunStart len j := by
  rw [correct] at checked
  apply replayRun_sound hlen hj bound
  unfold windowRun sliceRun witnessSlice at checked
  rw [runBy_congr hj hlen (g := replayTerm (build tick))] at checked
  · exact checked
  · intro i hlo hi
    rw [getD_take_nat _ (by omega), getD_drop_nat, replayTerm, build_length]
    congr 1
    omega

theorem sliceRun_sound {history window : List ℕ} {tick len j : ℕ}
    (correct : history = build tick) (hj : 0 < j) (hlen : 0 < len) (bound : j + len ≤ tick)
    (slice : witnessSlice history tick len j = window)
    (checked : sliceRun window len j = true) : IsRunStart len j := by
  apply windowRun_sound correct hj hlen bound
  simpa only [windowRun, slice] using checked

end A381616Certificate


namespace A381616Certificate

def HistoryIndex.extendShort (depth cap : ℕ) : List ℕ → HistoryIndex → HistoryIndex
  | [], index => index
  | m :: history, index =>
    let prior := extendShort depth cap history index
    let pos := prior.size + 1
    if cap < m then { prior with size := pos }
    else ⟨pos, writeFactors depth pos m.primeFactorsList prior.lastPositions,
      writeFactors depth 1 [m] prior.used⟩

def shortHistoryIndex (depth cap : ℕ) (history : List ℕ) : HistoryIndex :=
  HistoryIndex.extendShort depth cap history ⟨0, .uniform 0, .uniform 0⟩

theorem shortHistoryIndex_sound {depth cap : ℕ} {history : List ℕ}
    (capBound : cap ≤ 2 ^ depth) (positive : ∀ m ∈ history, 0 < m) :
    let index := shortHistoryIndex depth cap history
    index.size = history.length ∧
      LastFactors (shortHistory cap history) (lastAt depth index.lastPositions) ∧
      ∀ m, 2 ≤ m → m ≤ cap → (index.contains depth m = true ↔ m ∈ history) := by
  induction history with
  | nil =>
    refine ⟨rfl, (initial_sound depth 1).2.2, fun m _ _ => ?_⟩
    cases depth <;> simp [HistoryIndex.contains, shortHistoryIndex,
      HistoryIndex.extendShort, lastAt, DeadlineTree.lookup]
  | cons m history ih =>
    let prior := shortHistoryIndex depth cap history
    obtain ⟨size, lastValid, usedValid⟩ := ih (fun a ha => positive a (List.mem_cons_of_mem _ ha))
    have head := positive m List.mem_cons_self
    by_cases large : cap < m
    · simp only [shortHistoryIndex, HistoryIndex.extendShort, if_pos large]
      refine ⟨congrArg (· + 1) size, ?_, ?_⟩
      · change LastFactors (shortHistory cap (m :: history)) (lastAt depth prior.lastPositions)
        have retained := (lastFactors_cons lastValid 1).congr_prime
          (b := lastAt depth (shortHistoryIndex depth cap history).lastPositions)
          (fun p hp => by simp [hp.not_dvd_one])
        simpa only [shortHistory, List.map_cons, if_pos large] using retained
      · intro a ha bound
        have different : a ≠ m := by omega
        change (prior.contains depth a = true ↔ a ∈ m :: history)
        simpa only [List.mem_cons, or_iff_right different] using usedValid a ha bound
    · simp only [shortHistoryIndex, HistoryIndex.extendShort, if_neg large]
      have mBound : m ≤ 2 ^ depth := (le_of_not_gt large).trans capBound
      have factorBounds : ∀ p ∈ m.primeFactorsList, 0 < p ∧ p ≤ 2 ^ depth := by
        intro p hp
        exact ⟨(Nat.prime_of_mem_primeFactorsList hp).pos,
          (Nat.le_of_dvd head (Nat.dvd_of_mem_primeFactorsList hp)).trans mBound⟩
      refine ⟨congrArg (· + 1) size, ?_, ?_⟩
      · change LastFactors (shortHistory cap (m :: history)) (lastAt depth
          (writeFactors depth (prior.size + 1) m.primeFactorsList prior.lastPositions))
        have lengthEq : (shortHistory cap history).length = history.length := by simp [shortHistory]
        rw [show prior.size = history.length from size, ← lengthEq]
        have eq := funext (lastAt_writeFactors
          (position := (shortHistory cap history).length + 1) prior.lastPositions factorBounds)
        have marked := eq ▸ lastFactors_mark lastValid (factors_primeFactorsList head)
        simpa only [shortHistory, List.map_cons, if_neg large] using marked
      · intro a ha bound
        change (lastAt depth (writeFactors depth 1 [m] prior.used) a != 0) = true ↔ _
        rw [lastAt_writeFactors _ (ps := [m]) (by simpa using And.intro head mBound)]
        by_cases eq : a = m
        · subst a
          simp [markFactors]
        · simpa only [markFactors, List.contains_iff_mem, List.mem_singleton, if_neg eq,
            List.mem_cons, or_iff_right eq, List.not_mem_nil, if_false, HistoryIndex.contains]
            using usedValid a ha bound


theorem HistoryIndex.extendShort_append (depth cap : ℕ)
    (newer older : List ℕ) (index : HistoryIndex) :
    HistoryIndex.extendShort depth cap (newer ++ older) index =
      HistoryIndex.extendShort depth cap newer (HistoryIndex.extendShort depth cap older index) := by
  induction newer with
  | nil => rfl
  | cons m newer ih => simp only [List.cons_append, HistoryIndex.extendShort, ih]

def ComputedShortHistoryIndex (depth cap : ℕ)
    (terms : List ℕ) (prior : HistoryIndex) :=
  { next : HistoryIndex // HistoryIndex.extendShort depth cap terms prior = next }

theorem ComputedShortHistoryIndex.index_eq {depth cap : ℕ} {terms older : List ℕ}
    {prior : HistoryIndex} (checked : ComputedShortHistoryIndex depth cap terms prior)
    (olderEq : shortHistoryIndex depth cap older = prior) :
    shortHistoryIndex depth cap (terms ++ older) = checked.val := by
  unfold shortHistoryIndex at *
  rw [HistoryIndex.extendShort_append, olderEq]
  exact checked.property

end A381616Certificate


open A381616Certificate
def emptyIndex := shortHistoryIndex 14 12111 []

def indexTerms1 : List ℕ := [613, 607, 601, 599, 593, 22, 587, 577, 571, 569, 563, 557, 547, 541, 523, 21, 521, 509, 503, 499, 491, 487, 479, 467, 463, 461, 457, 449, 20, 443, 439, 433, 431, 421, 419, 409, 401, 27, 397, 389, 383, 379, 373, 367, 359, 353, 349, 347, 337, 14, 331, 317, 313, 311, 307, 293, 283, 281, 277, 271, 269, 263, 257, 251, 16, 15, 241, 239, 233, 229, 227, 223, 211, 49, 199, 197, 193, 191, 181, 179, 173, 10, 167, 163, 157, 151, 149, 139, 137, 131, 127, 113, 12, 109, 107, 103, 101, 97, 25, 89, 83, 79, 73, 71, 67, 6, 61, 59, 53, 47, 43, 41, 8, 37, 31, 9, 29, 23, 19, 17, 13, 4, 11, 7, 5, 3, 2, 1]
def indexHistory1 := indexTerms1 ++ []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint1 : ComputedShortHistoryIndex 14 12111 indexTerms1 emptyIndex := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState1 : HistoryIndex := indexCheckpoint1.val
theorem indexEq1 : shortHistoryIndex 14 12111 indexHistory1 = indexState1 :=
  indexCheckpoint1.index_eq rfl

def indexTerms2 : List ℕ := [32, 1453, 1451, 1447, 1439, 1433, 1429, 1427, 1423, 1409, 1399, 1381, 1373, 1367, 1361, 1327, 1321, 1319, 1307, 1303, 1301, 85, 1297, 1291, 1289, 1283, 1279, 1277, 1259, 1249, 1237, 1231, 1229, 26, 1223, 1217, 1213, 1201, 1193, 1187, 1181, 1171, 1163, 1153, 1151, 1129, 1123, 1117, 1109, 1103, 1097, 1093, 1091, 1087, 1069, 33, 1063, 1061, 1051, 1049, 28, 1039, 1033, 1031, 1021, 1019, 1013, 1009, 997, 991, 983, 977, 971, 967, 953, 947, 941, 937, 169, 929, 919, 911, 907, 887, 883, 881, 877, 863, 859, 24, 857, 853, 839, 829, 827, 823, 821, 811, 809, 797, 787, 773, 769, 761, 757, 751, 743, 35, 739, 733, 727, 719, 709, 701, 18, 691, 683, 677, 673, 661, 659, 653, 647, 643, 641, 631, 619, 617]
def indexHistory2 := indexTerms2 ++ indexHistory1
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint2 : ComputedShortHistoryIndex 14 12111 indexTerms2 indexState1 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState2 : HistoryIndex := indexCheckpoint2.val
theorem indexEq2 : shortHistoryIndex 14 12111 indexHistory2 = indexState2 :=
  indexCheckpoint2.index_eq indexEq1

def indexTerms3 : List ℕ := [2371, 2357, 51, 2351, 2347, 2341, 2339, 2333, 2311, 2309, 2297, 2293, 2287, 2281, 2273, 2269, 2267, 2251, 2243, 2239, 38, 2237, 2221, 2213, 2207, 2203, 2179, 2161, 2153, 2143, 2141, 2137, 2131, 2129, 2113, 2111, 2099, 2089, 55, 2087, 2083, 2081, 2069, 2063, 2053, 2039, 2029, 2027, 2017, 2011, 2003, 1999, 1997, 1993, 39, 1987, 1979, 1973, 1951, 34, 1949, 1933, 1931, 1913, 1907, 1901, 1889, 1879, 1877, 1873, 1871, 1867, 1861, 1847, 1831, 1823, 1811, 1801, 1789, 1787, 1783, 1777, 1759, 1753, 1747, 1741, 1733, 1723, 1721, 1709, 1699, 1697, 1693, 1669, 30, 1667, 1663, 1657, 1637, 1627, 1621, 1619, 1613, 1609, 1607, 77, 1601, 1597, 1583, 1579, 1571, 1567, 1559, 1553, 1549, 1543, 1531, 1523, 1511, 1499, 1493, 1489, 1487, 1483, 1481, 57, 1471, 1459]
def indexHistory3 := indexTerms3 ++ indexHistory2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint3 : ComputedShortHistoryIndex 14 12111 indexTerms3 indexState2 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState3 : HistoryIndex := indexCheckpoint3.val
theorem indexEq3 : shortHistoryIndex 14 12111 indexHistory3 = indexState3 :=
  indexCheckpoint3.index_eq indexEq2

def indexTerms4 : List ℕ := [3359, 3347, 3343, 3331, 3329, 3323, 3319, 3313, 3307, 3301, 3299, 3271, 3259, 3257, 3253, 3251, 3229, 3221, 3217, 3209, 3203, 3191, 3187, 3181, 65, 3169, 3167, 42, 3163, 3137, 3121, 3119, 3109, 3089, 3083, 3079, 3067, 3061, 3049, 3041, 3037, 3023, 3019, 3011, 121, 3001, 2999, 2971, 2969, 2963, 2957, 2953, 2939, 2927, 2917, 2909, 2903, 2897, 2887, 2879, 2861, 2857, 2851, 2843, 2837, 2833, 2819, 2803, 2801, 2797, 36, 2791, 2789, 2777, 2767, 2753, 2749, 2741, 2731, 2729, 2719, 2713, 2711, 2707, 2699, 2693, 2689, 2687, 2683, 2677, 91, 2671, 2663, 2659, 2657, 2647, 2633, 2621, 2617, 2609, 2593, 2591, 2579, 2557, 2551, 2549, 2543, 40, 2539, 2531, 2521, 2503, 2477, 2473, 2467, 2459, 2447, 2441, 2437, 2423, 2417, 2411, 2399, 2393, 2389, 2383, 2381, 2377]
def indexHistory4 := indexTerms4 ++ indexHistory3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint4 : ComputedShortHistoryIndex 14 12111 indexTerms4 indexState3 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState4 : HistoryIndex := indexCheckpoint4.val
theorem indexEq4 : shortHistoryIndex 14 12111 indexHistory4 = indexState4 :=
  indexCheckpoint4.index_eq indexEq3

def indexTerms5 : List ℕ := [4349, 4339, 4337, 4327, 4297, 4289, 4283, 4273, 4271, 95, 46, 4261, 4259, 4253, 4243, 4241, 4231, 4229, 4219, 4217, 4211, 4201, 4177, 4159, 4157, 4153, 4139, 4133, 4129, 4127, 4111, 4099, 4093, 4091, 4079, 119, 4073, 4057, 4051, 4049, 4027, 4021, 4019, 4013, 4007, 4003, 4001, 3989, 3967, 3947, 3943, 3931, 3929, 3923, 3919, 3917, 3911, 48, 3907, 3889, 3881, 3877, 3863, 3853, 3851, 3847, 3833, 3823, 3821, 3803, 3797, 3793, 3779, 3769, 3767, 3761, 3739, 3733, 3727, 3719, 3709, 3701, 3697, 3691, 3677, 3673, 3671, 3659, 3643, 3637, 3631, 3623, 3617, 3613, 3607, 3593, 3583, 3581, 3571, 529, 3559, 3557, 3547, 3541, 3539, 3533, 45, 3529, 3527, 3517, 44, 3511, 3499, 3491, 3469, 3467, 3463, 3461, 3457, 3449, 3433, 3413, 3407, 3391, 3389, 3373, 3371, 3361]
def indexHistory5 := indexTerms5 ++ indexHistory4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint5 : ComputedShortHistoryIndex 14 12111 indexTerms5 indexState4 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState5 : HistoryIndex := indexCheckpoint5.val
theorem indexEq5 : shortHistoryIndex 14 12111 indexHistory5 = indexState5 :=
  indexCheckpoint5.index_eq indexEq4

def indexTerms6 : List ℕ := [5431, 5419, 5417, 5413, 5407, 5399, 5393, 5387, 5381, 5351, 5347, 5333, 5323, 5309, 5303, 5297, 5281, 5279, 5273, 5261, 5237, 5233, 5231, 5227, 5209, 5197, 5189, 5179, 5171, 5167, 5153, 5147, 5119, 52, 5113, 5107, 5101, 5099, 5087, 63, 5081, 5077, 5059, 5051, 5039, 5023, 5021, 5011, 5009, 5003, 4999, 4993, 4987, 4973, 4969, 4967, 4957, 4951, 4943, 4937, 4933, 4931, 4919, 4909, 4903, 4889, 4877, 4871, 4861, 4831, 4817, 4813, 4801, 4799, 4793, 4789, 4787, 4783, 4759, 4751, 4733, 4729, 4723, 4721, 4703, 4691, 50, 4679, 4673, 4663, 4657, 4651, 4649, 4643, 143, 4639, 4637, 4621, 4603, 4597, 4591, 4583, 4567, 81, 4561, 4549, 4547, 4523, 4519, 4517, 4513, 4507, 4493, 4483, 4481, 4463, 4457, 4451, 4447, 4441, 4423, 4421, 4409, 4397, 4391, 4373, 4363, 4357]
def indexHistory6 := indexTerms6 ++ indexHistory5
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint6 : ComputedShortHistoryIndex 14 12111 indexTerms6 indexState5 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState6 : HistoryIndex := indexCheckpoint6.val
theorem indexEq6 : shortHistoryIndex 14 12111 indexHistory6 = indexState6 :=
  indexCheckpoint6.index_eq indexEq5

def indexTerms7 : List ℕ := [6469, 6451, 6449, 6427, 6421, 6397, 6389, 6379, 6373, 6367, 6361, 6359, 6353, 6343, 6337, 6329, 6323, 6317, 6311, 6301, 6299, 6287, 6277, 6271, 6269, 6263, 6257, 6247, 69, 6229, 6221, 6217, 6211, 6203, 187, 6199, 6197, 6173, 6163, 6151, 6143, 6133, 841, 6131, 6121, 6113, 6101, 6091, 6089, 56, 6079, 6073, 6067, 6053, 6047, 6043, 6037, 6029, 6011, 6007, 5987, 5981, 5953, 5939, 5927, 5923, 5903, 5897, 5881, 5879, 5869, 5867, 5861, 5857, 5851, 5849, 5843, 5839, 5827, 5821, 5813, 5807, 5801, 5791, 5783, 5779, 5749, 5743, 5741, 5737, 5717, 5711, 5701, 5693, 5689, 5683, 5669, 5659, 115, 5657, 5653, 5651, 5647, 5641, 5639, 5623, 54, 5591, 5581, 5573, 5569, 5563, 5557, 5531, 5527, 5521, 5519, 5507, 5503, 5501, 5483, 5479, 5477, 5471, 5449, 5443, 5441, 5437]
def indexHistory7 := indexTerms7 ++ indexHistory6
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint7 : ComputedShortHistoryIndex 14 12111 indexTerms7 indexState6 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState7 : HistoryIndex := indexCheckpoint7.val
theorem indexEq7 : shortHistoryIndex 14 12111 indexHistory7 = indexState7 :=
  indexCheckpoint7.index_eq indexEq6

def indexTerms8 : List ℕ := [7577, 7573, 7561, 7559, 7549, 7547, 7541, 7537, 7529, 7523, 7517, 7507, 7499, 7489, 7487, 7481, 7477, 7459, 7457, 7451, 7433, 7417, 7411, 7393, 7369, 7351, 7349, 7333, 7331, 7321, 7309, 7307, 7297, 7283, 7253, 7247, 7243, 7237, 7229, 7219, 7213, 7211, 7207, 133, 7193, 7187, 7177, 7159, 7151, 64, 7129, 7127, 7121, 7109, 7103, 7079, 7069, 7057, 7043, 7039, 7027, 7019, 7013, 7001, 6997, 6991, 6983, 6977, 87, 6971, 6967, 6961, 6959, 6949, 6947, 6917, 6911, 6907, 6899, 6883, 6871, 6869, 6863, 6857, 6841, 6833, 6829, 6827, 6823, 6803, 6793, 6791, 6781, 6779, 6763, 6761, 6737, 6733, 6719, 6709, 125, 6703, 6701, 6691, 6689, 6679, 6673, 6661, 6659, 6653, 6637, 6619, 6607, 6599, 62, 6581, 6577, 6571, 6569, 6563, 6553, 6551, 6547, 6529, 6521, 6491, 6481, 6473]
def indexHistory8 := indexTerms8 ++ indexHistory7
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint8 : ComputedShortHistoryIndex 14 12111 indexTerms8 indexState7 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState8 : HistoryIndex := indexCheckpoint8.val
theorem indexEq8 : shortHistoryIndex 14 12111 indexHistory8 = indexState8 :=
  indexCheckpoint8.index_eq indexEq7

def indexTerms9 : List ℕ := [8707, 8699, 8693, 8689, 8681, 8677, 8669, 8663, 8647, 8641, 8629, 8627, 8623, 8609, 8599, 8597, 8581, 8573, 8563, 8543, 8539, 8537, 8527, 8521, 8513, 8501, 8467, 8461, 8447, 8443, 253, 8431, 8429, 8423, 8419, 8389, 8387, 8377, 8369, 8363, 8353, 8329, 8317, 8311, 8297, 8293, 8291, 8287, 8273, 8269, 8263, 8243, 8237, 8233, 8231, 8221, 8219, 60, 8209, 8191, 8179, 8171, 8167, 8161, 8147, 8123, 8117, 8111, 221, 8101, 8093, 8089, 8087, 8081, 8069, 8059, 8053, 8039, 8017, 8011, 8009, 7993, 7963, 7951, 7949, 7937, 7933, 7927, 7919, 7907, 7901, 7883, 7879, 7877, 7873, 7867, 7853, 7841, 7829, 7823, 7817, 7793, 7789, 7759, 7757, 7753, 7741, 7727, 7723, 7717, 7703, 7699, 7691, 7687, 7681, 7673, 7669, 7649, 58, 7643, 75, 7639, 7621, 7607, 7603, 7591, 7589, 7583]
def indexHistory9 := indexTerms9 ++ indexHistory8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint9 : ComputedShortHistoryIndex 14 12111 indexTerms9 indexState8 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState9 : HistoryIndex := indexCheckpoint9.val
theorem indexEq9 : shortHistoryIndex 14 12111 indexHistory9 = indexState9 :=
  indexCheckpoint9.index_eq indexEq8

def indexTerms10 : List ℕ := [9811, 9803, 9791, 9787, 9781, 9769, 9767, 9749, 9743, 9739, 9733, 9721, 9719, 9697, 9689, 9679, 9677, 9661, 9649, 9643, 9631, 9629, 9623, 9619, 9613, 9601, 9587, 9551, 9547, 9539, 9533, 9521, 9511, 9497, 9491, 9479, 9473, 9467, 9463, 9461, 9439, 9437, 9433, 9431, 9421, 70, 9419, 9413, 9403, 9397, 9391, 9377, 9371, 9349, 9343, 9341, 9337, 9323, 9319, 9311, 9293, 9283, 9281, 9277, 9257, 9241, 9239, 9227, 9221, 9209, 9203, 9199, 9187, 9181, 9173, 9161, 9157, 9151, 9137, 9133, 9127, 9109, 9103, 9091, 9067, 9059, 9049, 9043, 9041, 9029, 9013, 93, 9011, 9007, 9001, 8999, 8971, 8969, 8963, 8951, 8941, 8933, 8929, 8923, 8893, 8887, 8867, 8863, 8861, 8849, 8839, 8837, 8831, 8821, 8819, 8807, 68, 8803, 8783, 8779, 8761, 8753, 8747, 8741, 8737, 8731, 8719, 8713]
def indexHistory10 := indexTerms10 ++ indexHistory9
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint10 : ComputedShortHistoryIndex 14 12111 indexTerms10 indexState9 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState10 : HistoryIndex := indexCheckpoint10.val
theorem indexEq10 : shortHistoryIndex 14 12111 indexHistory10 = indexState10 :=
  indexCheckpoint10.index_eq indexEq9

def indexTerms11 : List ℕ := [10973, 10957, 10949, 10939, 10937, 10909, 10903, 10891, 10889, 10883, 10867, 161, 10861, 10859, 10853, 10847, 10837, 10831, 10799, 10789, 10781, 10771, 10753, 10739, 10733, 10729, 10723, 145, 10711, 10709, 10691, 66, 10687, 10667, 10663, 10657, 10651, 10639, 10631, 10627, 10613, 10607, 10601, 10597, 10589, 10567, 10559, 10531, 10529, 10513, 10501, 10499, 10487, 10477, 10463, 10459, 10457, 10453, 10433, 10429, 10427, 10399, 10391, 10369, 10357, 10343, 10337, 10333, 10331, 10321, 10313, 10303, 10301, 10289, 10273, 10271, 247, 10267, 10259, 10253, 10247, 10243, 10223, 10211, 10193, 10181, 10177, 10169, 10163, 10159, 10151, 10141, 10139, 10133, 10111, 10103, 10099, 10093, 74, 10091, 10079, 10069, 10067, 10061, 10039, 10037, 10009, 10007, 9973, 9967, 9949, 9941, 9931, 9929, 9923, 9907, 9901, 9887, 9883, 99, 9871, 9859, 9857, 9851, 9839, 9833, 9829, 9817]
def indexHistory11 := indexTerms11 ++ indexHistory10
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint11 : ComputedShortHistoryIndex 14 12111 indexTerms11 indexState10 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState11 : HistoryIndex := indexCheckpoint11.val
theorem indexEq11 : shortHistoryIndex 14 12111 indexHistory11 = indexState11 :=
  indexCheckpoint11.index_eq indexEq10

def indexTerms12 : List ℕ := [12163, 12161, 12157, 12149, 12143, 12119, 12113, 12109, 12107, 76, 12101, 12097, 12073, 12071, 12049, 12043, 12041, 12037, 12011, 12007, 11987, 11981, 11971, 11969, 11959, 11953, 11941, 11939, 11933, 11927, 11923, 11909, 11903, 11897, 11887, 11867, 11863, 11839, 11833, 11831, 11827, 11821, 11813, 11807, 11801, 11789, 11783, 11779, 11777, 11743, 11731, 11719, 11717, 11701, 11699, 11689, 11681, 11677, 11657, 11633, 11621, 11617, 11597, 11593, 11587, 11579, 11551, 11549, 11527, 11519, 11503, 11497, 11491, 11489, 11483, 11471, 11467, 11447, 11443, 11437, 11423, 11411, 289, 11399, 11393, 11383, 72, 11369, 11353, 11351, 11329, 11321, 11317, 11311, 11299, 11287, 11279, 11273, 11261, 11257, 11251, 11243, 11239, 11213, 11197, 11177, 11173, 11171, 11161, 11159, 11149, 11131, 11119, 11117, 11113, 11093, 11087, 11083, 11071, 11069, 11059, 11057, 11047, 11027, 11003, 10993, 10987, 10979]
def indexHistory12 := indexTerms12 ++ indexHistory11
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint12 : ComputedShortHistoryIndex 14 12111 indexTerms12 indexState11 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState12 : HistoryIndex := indexCheckpoint12.val
theorem indexEq12 : shortHistoryIndex 14 12111 indexHistory12 = indexState12 :=
  indexCheckpoint12.index_eq indexEq11

def indexTerms13 : List ℕ := [13313, 13309, 13297, 13291, 13267, 13259, 13249, 13241, 13229, 13219, 13217, 13187, 13183, 13177, 13171, 13163, 13159, 13151, 13147, 13127, 13121, 13109, 13103, 13099, 13093, 13063, 13049, 13043, 13037, 13033, 13009, 13007, 13003, 13001, 12983, 12979, 12973, 12967, 12959, 12953, 12941, 12923, 12919, 12917, 12911, 12907, 12899, 12893, 12889, 12853, 12841, 12829, 12823, 12821, 82, 12809, 12799, 12791, 12781, 12763, 12757, 12743, 12739, 203, 12721, 12713, 12703, 12697, 12689, 12671, 12659, 12653, 12647, 12641, 12637, 12619, 12613, 12611, 12601, 12589, 12583, 12577, 12569, 12553, 12547, 12541, 12539, 12527, 12517, 12511, 12503, 12497, 12491, 12487, 12479, 12473, 12457, 12451, 12437, 12433, 12421, 12413, 111, 12409, 12401, 12391, 12379, 12377, 12373, 12347, 12343, 12329, 12323, 12301, 12289, 12281, 12277, 12269, 12263, 12253, 12251, 12241, 12239, 12227, 12211, 12203, 12197, 155]
def indexHistory13 := indexTerms13 ++ indexHistory12
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint13 : ComputedShortHistoryIndex 14 12111 indexTerms13 indexState12 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState13 : HistoryIndex := indexCheckpoint13.val
theorem indexEq13 : shortHistoryIndex 14 12111 indexHistory13 = indexState13 :=
  indexCheckpoint13.index_eq indexEq12

def indexTerms14 : List ℕ := [14551, 14549, 14543, 14537, 14533, 14519, 14503, 14489, 14479, 14461, 14449, 14447, 14437, 14431, 14423, 14419, 14411, 14407, 14401, 14389, 14387, 14369, 78, 14347, 14341, 14327, 14323, 14321, 14303, 14293, 14281, 14251, 14249, 14243, 14221, 14207, 14197, 14177, 14173, 14159, 14153, 14149, 14143, 14107, 14087, 14083, 14081, 14071, 14057, 14051, 14033, 14029, 14011, 14009, 13999, 209, 13997, 13967, 13963, 13933, 13931, 13921, 13913, 13907, 13903, 13901, 13883, 13879, 13877, 13873, 13859, 13841, 13831, 13829, 13807, 13799, 13789, 13781, 13763, 13759, 13757, 13751, 13729, 13723, 13721, 13711, 13709, 13697, 13693, 13691, 13687, 13681, 13679, 13669, 13649, 13633, 13627, 13619, 13613, 13597, 13591, 80, 13577, 13567, 13553, 13537, 13523, 13513, 13499, 13487, 13477, 13469, 117, 13463, 13457, 13451, 13441, 13421, 13417, 13411, 13399, 13397, 13381, 13367, 13339, 13337, 13331, 13327]
def indexHistory14 := indexTerms14 ++ indexHistory13
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint14 : ComputedShortHistoryIndex 14 12111 indexTerms14 indexState13 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState14 : HistoryIndex := indexCheckpoint14.val
theorem indexEq14 : shortHistoryIndex 14 12111 indexHistory14 = indexState14 :=
  indexCheckpoint14.index_eq indexEq13

def indexTerms15 : List ℕ := [15667, 15661, 15649, 15647, 15643, 15641, 15629, 15619, 15607, 15601, 15583, 15581, 15569, 15559, 15551, 15541, 15527, 15511, 15497, 15493, 15473, 15467, 15461, 15451, 15443, 15439, 123, 15427, 15413, 15401, 15391, 15383, 15377, 15373, 15361, 15359, 15349, 15331, 15329, 15319, 15313, 15307, 15299, 185, 15289, 15287, 15277, 15271, 15269, 15263, 15259, 15241, 15233, 15227, 15217, 15199, 15193, 15187, 15173, 15161, 15149, 15139, 15137, 86, 15131, 15121, 15107, 15101, 15091, 15083, 15077, 15073, 15061, 15053, 391, 15031, 15017, 15013, 14983, 14969, 14957, 14951, 14947, 14939, 14929, 14923, 14897, 14891, 14887, 14879, 14869, 14867, 14851, 14843, 14831, 14827, 14821, 14813, 14797, 14783, 14779, 217, 14771, 14767, 14759, 14753, 14747, 14741, 14737, 14731, 14723, 14717, 14713, 14699, 14683, 14669, 14657, 14653, 14639, 14633, 14629, 14627, 14621, 14593, 14591, 14563, 14561, 14557]
def indexHistory15 := indexTerms15 ++ indexHistory14
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint15 : ComputedShortHistoryIndex 14 12111 indexTerms15 indexState14 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState15 : HistoryIndex := indexCheckpoint15.val
theorem indexEq15 : shortHistoryIndex 14 12111 indexHistory15 = indexState15 :=
  indexCheckpoint15.index_eq indexEq14

def indexTerms16 : List ℕ := [16931, 16927, 16921, 16903, 16901, 16889, 16883, 16879, 16871, 92, 16843, 16831, 16829, 16823, 16811, 16787, 16763, 16759, 16747, 16741, 16729, 16703, 16699, 16693, 16691, 16673, 16661, 16657, 16651, 16649, 16633, 16631, 16619, 16607, 16603, 16573, 16567, 16561, 16553, 16547, 16529, 16519, 16493, 16487, 16481, 16477, 16453, 16451, 105, 16447, 16433, 16427, 16421, 16417, 16411, 16381, 16369, 16363, 16361, 16349, 16339, 16333, 16319, 16301, 16273, 16267, 16253, 16249, 16231, 16229, 16223, 16217, 16193, 16189, 16187, 16183, 16141, 16139, 16127, 16111, 16103, 16097, 16091, 16087, 16073, 16069, 16067, 16063, 16061, 16057, 16033, 16007, 16001, 15991, 15973, 15971, 15959, 15937, 15923, 15919, 15913, 15907, 88, 15901, 15889, 15887, 15881, 15877, 15859, 15823, 15817, 15809, 15803, 15797, 15791, 15787, 15773, 15767, 15761, 15749, 15739, 15737, 15733, 15731, 15727, 15683, 15679, 15671]
def indexHistory16 := indexTerms16 ++ indexHistory15
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint16 : ComputedShortHistoryIndex 14 12111 indexTerms16 indexState15 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState16 : HistoryIndex := indexCheckpoint16.val
theorem indexEq16 : shortHistoryIndex 14 12111 indexHistory16 = indexState16 :=
  indexCheckpoint16.index_eq indexEq15

def indexTerms17 : List ℕ := [18131, 18127, 18121, 18119, 18097, 18089, 18077, 18061, 18059, 18049, 18047, 18043, 18041, 18013, 17989, 17987, 17981, 17977, 17971, 17959, 17957, 17939, 17929, 17923, 17921, 17911, 17909, 17903, 377, 17891, 17881, 17863, 17851, 17839, 17837, 17827, 17807, 17791, 17789, 17783, 17761, 17749, 17747, 17737, 17729, 17713, 17707, 17683, 17681, 17669, 17659, 17657, 84, 17627, 17623, 17609, 17599, 17597, 17581, 17579, 17573, 17569, 17551, 17539, 17519, 17509, 17497, 17491, 17489, 17483, 17477, 17471, 17467, 17449, 17443, 17431, 17419, 361, 17417, 17401, 17393, 17389, 17387, 17383, 17377, 17359, 17351, 17341, 17333, 17327, 17321, 17317, 17299, 17293, 17291, 17257, 17239, 17231, 17209, 17207, 17203, 17191, 17189, 17183, 17167, 17159, 17137, 17123, 17117, 17107, 17099, 17093, 17077, 17053, 17047, 17041, 17033, 17029, 17027, 17021, 17011, 16993, 16987, 16981, 16979, 16963, 16943, 16937]
def indexHistory17 := indexTerms17 ++ indexHistory16
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint17 : ComputedShortHistoryIndex 14 12111 indexTerms17 indexState16 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState17 : HistoryIndex := indexCheckpoint17.val
theorem indexEq17 : shortHistoryIndex 14 12111 indexHistory17 = indexState17 :=
  indexCheckpoint17.index_eq indexEq16

def indexTerms18 : List ℕ := [19429, 19427, 19423, 19421, 19417, 19403, 19391, 19387, 19381, 19379, 19373, 19333, 19319, 19309, 19301, 19289, 341, 19273, 19267, 19259, 19249, 19237, 19231, 19219, 19213, 19211, 19207, 19183, 19181, 19163, 19157, 19141, 19139, 19121, 19087, 19081, 19079, 19073, 19069, 19051, 19037, 19031, 19013, 19009, 19001, 18979, 18973, 18959, 18947, 18919, 129, 18917, 18913, 18911, 18899, 18869, 18859, 18839, 18803, 18797, 18793, 18787, 18773, 18757, 18749, 18743, 18731, 18719, 18713, 18701, 18691, 18679, 18671, 18661, 18637, 18617, 18593, 18587, 18583, 18553, 18541, 18539, 18523, 18521, 18517, 94, 18503, 18493, 18481, 18461, 18457, 18451, 18443, 18439, 18433, 18427, 18413, 18401, 205, 18397, 18379, 18371, 18367, 18353, 18341, 18329, 18313, 18311, 18307, 18301, 18289, 18287, 18269, 18257, 18253, 18251, 18233, 18229, 18223, 18217, 18211, 18199, 18191, 18181, 18169, 18149, 18143, 18133]
def indexHistory18 := indexTerms18 ++ indexHistory17
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint18 : ComputedShortHistoryIndex 14 12111 indexTerms18 indexState17 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState18 : HistoryIndex := indexCheckpoint18.val
theorem indexEq18 : shortHistoryIndex 14 12111 indexHistory18 = indexState18 :=
  indexCheckpoint18.index_eq indexEq17

def indexTerms19 : List ℕ := [20639, 20627, 20611, 20599, 20593, 20563, 20551, 20549, 323, 104, 20543, 20533, 20521, 20509, 20507, 20483, 20479, 20477, 20443, 20441, 20431, 20411, 20407, 20399, 20393, 20389, 20369, 20359, 20357, 20353, 20347, 20341, 20333, 20327, 20323, 20297, 20287, 20269, 20261, 20249, 20233, 20231, 135, 20219, 20201, 20183, 20177, 20173, 20161, 20149, 20147, 20143, 20129, 20123, 20117, 20113, 20107, 20101, 20089, 20071, 20063, 20051, 20047, 20029, 20023, 20021, 20011, 19997, 19993, 19991, 19979, 19973, 19963, 19961, 19949, 19937, 19927, 19919, 19913, 19891, 19889, 19867, 19861, 19853, 19843, 19841, 19819, 19813, 19801, 19793, 19777, 19763, 19759, 19753, 19751, 19739, 19727, 19717, 19709, 19699, 19697, 19687, 19681, 19661, 19609, 19603, 19597, 19583, 19577, 19571, 19559, 19553, 19543, 19541, 98, 19531, 19507, 19501, 19489, 19483, 19477, 19471, 19469, 19463, 19457, 19447, 19441, 19433]
def indexHistory19 := indexTerms19 ++ indexHistory18
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint19 : ComputedShortHistoryIndex 14 12111 indexTerms19 indexState18 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState19 : HistoryIndex := indexCheckpoint19.val
theorem indexEq19 : shortHistoryIndex 14 12111 indexHistory19 = indexState19 :=
  indexCheckpoint19.index_eq indexEq18

def indexTerms20 : List ℕ := [21863, 21859, 21851, 21841, 21839, 21821, 21817, 21803, 21799, 21787, 21773, 21767, 21757, 21751, 21739, 21737, 21727, 21713, 21701, 21683, 21673, 21661, 21649, 21647, 21617, 21613, 21611, 21601, 21599, 21589, 21587, 21577, 21569, 21563, 21559, 21557, 21529, 21523, 21521, 21517, 21503, 21499, 21493, 21491, 21487, 21481, 90, 21467, 21433, 21419, 21407, 21401, 21397, 21391, 21383, 21379, 21377, 21347, 21341, 21323, 21319, 21317, 21313, 21283, 21277, 21269, 21247, 21227, 21221, 21211, 21193, 21191, 21187, 21179, 21169, 21163, 21157, 21149, 21143, 21139, 21121, 21107, 21101, 21089, 21067, 21061, 21059, 21031, 21023, 21019, 21017, 21013, 21011, 21001, 20983, 20981, 20963, 20959, 20947, 20939, 20929, 20921, 20903, 20899, 20897, 20887, 20879, 20873, 20857, 20849, 20809, 20807, 20789, 20773, 20771, 20759, 20753, 20749, 20747, 20743, 20731, 20719, 20717, 20707, 20693, 20681, 20663, 20641]
def indexHistory20 := indexTerms20 ++ indexHistory19
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint20 : ComputedShortHistoryIndex 14 12111 indexTerms20 indexState19 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState20 : HistoryIndex := indexCheckpoint20.val
theorem indexEq20 : shortHistoryIndex 14 12111 indexHistory20 = indexState20 :=
  indexCheckpoint20.index_eq indexEq19

def indexTerms21 : List ℕ := [23081, 23071, 23063, 23059, 23057, 23053, 23041, 23039, 23029, 23027, 23021, 23017, 23011, 23003, 22993, 22973, 22963, 22961, 22943, 22937, 22921, 22907, 22901, 22877, 22871, 22861, 22859, 22853, 22817, 22811, 22807, 22787, 22783, 22777, 22769, 22751, 22741, 22739, 22727, 22721, 22717, 22709, 22699, 22697, 22691, 22679, 22669, 22651, 22643, 22639, 22637, 22621, 22619, 22613, 22573, 22571, 22567, 22549, 22543, 22541, 22531, 22511, 22501, 22483, 22481, 22469, 22453, 22447, 22441, 22433, 22409, 22397, 22391, 22381, 22369, 22367, 22349, 96, 22343, 22307, 319, 22303, 22291, 22283, 22279, 22277, 22273, 22271, 22259, 22247, 22229, 22193, 22189, 22171, 22159, 22157, 22153, 22147, 22133, 22129, 22123, 22111, 22109, 22093, 22091, 22079, 22073, 22067, 22063, 22051, 259, 22039, 22037, 22031, 22027, 22013, 22003, 21997, 21991, 21977, 21961, 21943, 21937, 21929, 21911, 21893, 21881, 21871]
def indexHistory21 := indexTerms21 ++ indexHistory20
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint21 : ComputedShortHistoryIndex 14 12111 indexTerms21 indexState20 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState21 : HistoryIndex := indexCheckpoint21.val
theorem indexEq21 : shortHistoryIndex 14 12111 indexHistory21 = indexState21 :=
  indexCheckpoint21.index_eq indexEq20

def indexTerms22 : List ℕ := [24337, 24329, 24317, 24281, 24251, 24247, 24239, 24229, 24223, 24203, 24197, 24181, 24179, 24169, 24151, 24137, 24133, 24121, 24113, 24109, 24107, 24103, 24097, 24091, 24083, 24077, 24071, 24061, 24049, 24043, 24029, 24023, 24019, 24007, 24001, 23993, 23981, 23977, 23971, 23957, 23929, 23917, 23911, 23909, 23899, 23893, 23887, 23879, 23873, 23869, 23857, 23833, 23831, 23827, 23819, 23813, 23801, 23789, 23773, 23767, 23761, 23753, 23747, 141, 23743, 23741, 23719, 23689, 23687, 23677, 23671, 23669, 23663, 23633, 23629, 23627, 23623, 23609, 23603, 23599, 23593, 23581, 23567, 23563, 23561, 23557, 23549, 23539, 23537, 23531, 23509, 23497, 23473, 299, 23459, 23447, 23431, 23417, 23399, 23371, 23369, 23357, 23339, 23333, 100, 23327, 23321, 23311, 23297, 23293, 23291, 23279, 23269, 23251, 23227, 23209, 23203, 23201, 23197, 23189, 23173, 23167, 23159, 23143, 23131, 23117, 23099, 23087]
def indexHistory22 := indexTerms22 ++ indexHistory21
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint22 : ComputedShortHistoryIndex 14 12111 indexTerms22 indexState21 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState22 : HistoryIndex := indexCheckpoint22.val
theorem indexEq22 : shortHistoryIndex 14 12111 indexHistory22 = indexState22 :=
  indexCheckpoint22.index_eq indexEq21

def indexTerms23 : List ℕ := [25657, 25643, 25639, 25633, 25621, 25609, 25603, 25601, 116, 25589, 25583, 25579, 25577, 25561, 25541, 25537, 215, 25523, 25471, 25469, 25463, 25457, 25453, 25447, 25439, 25423, 25411, 25409, 25391, 25373, 25367, 25357, 25349, 25343, 25339, 25321, 25309, 153, 25307, 25303, 25301, 25261, 25253, 25247, 25243, 25237, 25229, 25219, 25189, 25183, 25171, 25169, 25163, 25153, 25147, 25127, 25121, 25117, 25111, 25097, 25087, 25073, 25057, 25037, 25033, 25031, 25013, 24989, 24979, 24977, 24971, 24967, 24953, 24943, 24923, 24919, 24917, 24907, 287, 24889, 24877, 24859, 24851, 24847, 24841, 24821, 24809, 24799, 24793, 24781, 24767, 24763, 24749, 24733, 24709, 24697, 24691, 24683, 24677, 24671, 24659, 24631, 24623, 24611, 24593, 24571, 24551, 24547, 24533, 24527, 24517, 24509, 24499, 24481, 24473, 24469, 24443, 24439, 24421, 24419, 24413, 24407, 24391, 24379, 24373, 106, 24371, 24359]
def indexHistory23 := indexTerms23 ++ indexHistory22
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint23 : ComputedShortHistoryIndex 14 12111 indexTerms23 indexState22 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState23 : HistoryIndex := indexCheckpoint23.val
theorem indexEq23 : shortHistoryIndex 14 12111 indexHistory23 = indexState23 :=
  indexCheckpoint23.index_eq indexEq22

def indexTerms24 : List ℕ := [26893, 26891, 26881, 26879, 26863, 26861, 26849, 26839, 26833, 26821, 26813, 26801, 26783, 26777, 26759, 26737, 26731, 26729, 26723, 26717, 26713, 26711, 26701, 26699, 26693, 26687, 26683, 26681, 26669, 26647, 26641, 26633, 26627, 102, 26597, 26591, 26573, 26561, 26557, 26539, 26513, 26501, 26497, 26489, 26479, 26459, 26449, 26437, 26431, 26423, 26417, 26407, 26399, 26393, 26387, 26371, 407, 26357, 589, 26347, 26339, 26321, 26317, 26309, 26297, 26293, 26267, 26263, 26261, 26251, 26249, 26237, 26227, 26209, 26203, 26189, 26183, 26177, 26171, 26161, 26153, 26141, 26119, 26113, 26111, 26107, 26099, 26083, 26053, 26041, 26029, 26021, 26017, 26003, 25999, 25997, 25981, 25969, 25951, 25943, 25939, 25933, 25931, 25919, 25913, 25903, 25889, 25873, 25867, 25849, 25847, 25841, 25819, 25801, 25799, 25793, 25771, 25763, 25759, 25747, 25741, 25733, 25717, 25703, 25693, 25679, 25673, 25667]
def indexHistory24 := indexTerms24 ++ indexHistory23
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint24 : ComputedShortHistoryIndex 14 12111 indexTerms24 indexState23 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState24 : HistoryIndex := indexCheckpoint24.val
theorem indexEq24 : shortHistoryIndex 14 12111 indexHistory24 = indexState24 :=
  indexCheckpoint24.index_eq indexEq23

def indexTerms25 : List ℕ := [28229, 28219, 28211, 28201, 28183, 28181, 28163, 28151, 28123, 28111, 28109, 28099, 28097, 28087, 28081, 28069, 28057, 28051, 28031, 28027, 28019, 28001, 27997, 27983, 27967, 27961, 27953, 27947, 27943, 27941, 27919, 27917, 27901, 27893, 27883, 27851, 27847, 27827, 27823, 27817, 27809, 27803, 27799, 27793, 27791, 27779, 27773, 27767, 27763, 27751, 27749, 27743, 108, 27739, 27737, 27733, 27701, 27697, 27691, 27689, 27673, 27653, 27647, 27631, 27617, 27611, 27583, 27581, 27551, 27541, 27539, 27529, 27527, 27509, 27487, 27481, 27479, 27457, 27449, 27437, 27431, 27427, 27409, 27407, 27397, 27367, 27361, 27337, 27329, 27299, 27283, 27281, 27277, 27271, 27259, 27253, 175, 27241, 27239, 27211, 27197, 27191, 27179, 27143, 27127, 27109, 27107, 27103, 27091, 27077, 27073, 27067, 27061, 27059, 27043, 27031, 27017, 27011, 26993, 26987, 26981, 26959, 26953, 26951, 26947, 26927, 26921, 26903]
def indexHistory25 := indexTerms25 ++ indexHistory24
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint25 : ComputedShortHistoryIndex 14 12111 indexTerms25 indexState24 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState25 : HistoryIndex := indexCheckpoint25.val
theorem indexEq25 : shortHistoryIndex 14 12111 indexHistory25 = indexState25 :=
  indexCheckpoint25.index_eq indexEq24

def indexTerms26 : List ℕ := [29483, 29473, 29453, 29443, 29437, 29429, 29423, 29411, 29401, 29399, 29389, 29387, 29383, 29363, 29347, 29339, 29333, 29327, 29311, 29303, 29297, 29287, 29269, 29251, 29243, 29231, 29221, 29209, 29207, 29201, 29191, 29179, 147, 29173, 29167, 29153, 29147, 29137, 29131, 29129, 29123, 29101, 29077, 29063, 29059, 29033, 29027, 29023, 29021, 29017, 29009, 28979, 28961, 28949, 28933, 28927, 28921, 28909, 28901, 28879, 28871, 28867, 28859, 28843, 28837, 28817, 28813, 28807, 28793, 110, 28789, 28771, 28759, 28753, 28751, 28729, 28723, 28711, 28703, 28697, 28687, 28669, 28663, 28661, 28657, 28649, 28643, 28631, 28627, 28621, 28619, 28607, 28603, 28597, 28591, 28579, 28573, 28571, 28559, 28549, 28547, 28541, 28537, 28517, 28513, 28499, 28493, 28477, 28463, 28447, 28439, 28433, 28429, 28411, 28409, 28403, 28393, 28387, 28351, 28349, 28319, 28309, 28307, 28297, 28289, 28283, 28279, 28277]
def indexHistory26 := indexTerms26 ++ indexHistory25
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint26 : ComputedShortHistoryIndex 14 12111 indexTerms26 indexState25 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState26 : HistoryIndex := indexCheckpoint26.val
theorem indexEq26 : shortHistoryIndex 14 12111 indexHistory26 = indexState26 :=
  indexCheckpoint26.index_eq indexEq25

def indexTerms27 : List ℕ := [159, 30853, 30851, 30841, 437, 30839, 30829, 30817, 30809, 30803, 30781, 30773, 30763, 30757, 30727, 30713, 30707, 30703, 30697, 30689, 30677, 30671, 30661, 30649, 30643, 30637, 30631, 30593, 30577, 30559, 30557, 30553, 30539, 30529, 30517, 30509, 30497, 30493, 30491, 30469, 30467, 30449, 30431, 30427, 30403, 30391, 30389, 30367, 30347, 30341, 30323, 30319, 30313, 30307, 30293, 30271, 30269, 30259, 30253, 30241, 30223, 30211, 30203, 30197, 30187, 30181, 30169, 30161, 30139, 30137, 30133, 30119, 30113, 30109, 30103, 30097, 30091, 30089, 118, 30071, 30059, 30047, 30029, 30013, 30011, 29989, 29983, 29959, 29947, 29927, 29921, 611, 29917, 29881, 29879, 29873, 29867, 29863, 29851, 29837, 29833, 29819, 29803, 29789, 29761, 29759, 29753, 29741, 29723, 29717, 29683, 29671, 29669, 29663, 29641, 29633, 29629, 29611, 29599, 29587, 29581, 29573, 29569, 29567, 29537, 29531, 29527, 29501]
def indexHistory27 := indexTerms27 ++ indexHistory26
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint27 : ComputedShortHistoryIndex 14 12111 indexTerms27 indexState26 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState27 : HistoryIndex := indexCheckpoint27.val
theorem indexEq27 : shortHistoryIndex 14 12111 indexHistory27 = indexState27 :=
  indexCheckpoint27.index_eq indexEq26

def indexTerms28 : List ℕ := [32183, 32173, 32159, 32143, 32141, 32119, 32117, 32099, 32089, 32083, 32077, 32069, 32063, 32059, 32057, 32051, 32029, 32027, 32009, 32003, 31991, 31981, 31973, 31963, 31957, 31907, 31891, 31883, 31873, 31859, 31849, 31847, 31817, 31799, 31793, 31771, 31769, 31751, 31741, 31729, 31727, 31723, 31721, 31699, 31687, 31667, 31663, 31657, 31649, 275, 31643, 493, 31627, 31607, 31601, 31583, 31573, 31567, 31547, 31543, 31541, 31531, 31517, 31513, 31511, 31489, 31481, 31477, 31469, 31397, 31393, 31391, 31387, 31379, 31357, 31337, 31333, 31327, 31321, 31319, 31307, 31277, 31271, 31267, 31259, 31253, 31249, 31247, 31237, 31231, 31223, 31219, 31193, 112, 31189, 31183, 31181, 31177, 31159, 31153, 31151, 31147, 31139, 31123, 31121, 31091, 31081, 31079, 31069, 31063, 31051, 31039, 31033, 31019, 31013, 30983, 30977, 30971, 30949, 30941, 30937, 30931, 30911, 30893, 30881, 30871, 30869, 30859]
def indexHistory28 := indexTerms28 ++ indexHistory27
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint28 : ComputedShortHistoryIndex 14 12111 indexTerms28 indexState27 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState28 : HistoryIndex := indexCheckpoint28.val
theorem indexEq28 : shortHistoryIndex 14 12111 indexHistory28 = indexState28 :=
  indexCheckpoint28.index_eq indexEq27

def indexTerms29 : List ℕ := [33413, 33409, 33403, 33391, 33377, 33359, 33353, 33349, 33347, 33343, 33331, 33329, 33317, 33311, 33301, 33289, 33287, 33247, 33223, 33211, 33203, 33199, 33191, 33181, 33179, 33161, 33151, 33149, 33119, 33113, 33107, 33091, 33083, 33073, 33071, 33053, 33049, 33037, 33029, 33023, 33013, 32999, 32993, 32987, 32983, 32971, 32969, 32957, 32941, 32939, 32933, 32917, 32911, 32909, 32887, 32869, 32843, 32839, 32833, 32831, 32803, 32801, 32797, 32789, 32783, 32779, 32771, 32749, 32719, 32717, 32713, 32707, 32693, 32687, 32653, 32647, 32633, 32621, 32611, 32609, 32603, 32587, 32579, 32573, 32569, 32563, 32561, 32537, 32533, 32531, 32507, 32503, 32497, 32491, 32479, 32467, 32443, 32441, 32429, 32423, 32413, 32411, 32401, 32381, 32377, 32371, 114, 32369, 32363, 32359, 32353, 32341, 32327, 32323, 32321, 32309, 32303, 32299, 32297, 32261, 32257, 32251, 32237, 32233, 32213, 32203, 32191, 32189]
def indexHistory29 := indexTerms29 ++ indexHistory28
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint29 : ComputedShortHistoryIndex 14 12111 indexTerms29 indexState28 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState29 : HistoryIndex := indexCheckpoint29.val
theorem indexEq29 : shortHistoryIndex 14 12111 indexHistory29 = indexState29 :=
  indexCheckpoint29.index_eq indexEq28

def indexTerms30 : List ℕ := [34673, 34667, 34651, 34649, 34631, 34613, 34607, 34603, 34591, 34589, 34583, 34549, 34543, 34537, 34519, 34513, 34511, 34501, 34499, 34487, 34483, 34471, 34469, 34457, 34439, 34429, 34421, 34403, 34381, 34369, 34367, 34361, 34351, 34337, 34327, 34319, 34313, 34303, 34301, 34297, 34283, 34273, 34267, 34261, 34259, 34253, 34231, 301, 34217, 34213, 34211, 34183, 34171, 34159, 34157, 34147, 34141, 34129, 34127, 34123, 34061, 34057, 34039, 34033, 34031, 34019, 33997, 33967, 33961, 33941, 33937, 403, 33931, 33923, 33911, 33893, 33889, 33871, 33863, 33857, 33851, 33829, 33827, 33811, 33809, 33797, 33791, 33773, 33769, 33767, 33757, 33751, 33749, 33739, 33721, 33713, 3721, 33703, 33679, 33647, 33641, 33637, 33629, 33623, 33619, 33617, 33613, 33601, 33599, 33589, 33587, 33581, 33577, 120, 33569, 33563, 33547, 33533, 33529, 33521, 33503, 33493, 33487, 33479, 33469, 33461, 33457, 33427]
def indexHistory30 := indexTerms30 ++ indexHistory29
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint30 : ComputedShortHistoryIndex 14 12111 indexTerms30 indexState29 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState30 : HistoryIndex := indexCheckpoint30.val
theorem indexEq30 : shortHistoryIndex 14 12111 indexHistory30 = indexState30 :=
  indexCheckpoint30.index_eq indexEq29

def indexTerms31 : List ℕ := [36037, 36017, 36013, 36011, 36007, 35999, 35993, 35983, 35977, 35969, 35963, 35951, 35933, 35923, 35911, 35899, 35897, 35879, 35869, 35863, 35851, 35839, 35837, 35831, 35809, 35803, 35801, 35797, 35771, 35759, 35753, 35747, 35731, 35729, 35677, 35671, 35617, 35603, 35597, 35593, 35591, 35573, 35569, 35543, 35537, 35533, 35531, 35527, 35521, 35509, 35507, 35491, 35461, 35449, 35447, 35437, 35423, 35419, 35407, 35401, 35393, 35381, 35363, 35353, 35339, 35327, 35323, 35317, 35311, 35291, 35281, 35279, 35267, 35257, 35251, 165, 35227, 35221, 35201, 35171, 35159, 35153, 35149, 35141, 35129, 35117, 35111, 35107, 35099, 35089, 35083, 35081, 35069, 35059, 35053, 35051, 35027, 35023, 34981, 34963, 34961, 34949, 34939, 34919, 34913, 34897, 34883, 34877, 34871, 34849, 34847, 34843, 128, 34841, 34819, 34807, 34781, 34763, 34759, 34757, 34747, 34739, 34729, 34721, 34703, 34693, 34687, 34679]
def indexHistory31 := indexTerms31 ++ indexHistory30
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint31 : ComputedShortHistoryIndex 14 12111 indexTerms31 indexState30 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState31 : HistoryIndex := indexCheckpoint31.val
theorem indexEq31 : shortHistoryIndex 14 12111 indexHistory31 = indexState31 :=
  indexCheckpoint31.index_eq indexEq30

def indexTerms32 : List ℕ := [37357, 37339, 37337, 37321, 37313, 37309, 37307, 37277, 37273, 37253, 37243, 37223, 37217, 37201, 37199, 37189, 37181, 37171, 37159, 37139, 37123, 37117, 37097, 37087, 37061, 37057, 37049, 37039, 37021, 37019, 37013, 171, 37003, 36997, 36979, 36973, 36947, 36943, 36931, 36929, 36923, 36919, 36913, 36901, 36899, 36887, 36877, 36871, 36857, 36847, 36833, 36821, 36809, 36793, 36791, 36787, 36781, 36779, 36767, 36761, 36749, 36739, 36721, 36713, 36709, 36697, 36691, 36683, 36677, 36671, 36653, 36643, 36637, 36629, 36607, 36599, 36587, 36583, 36571, 36563, 36559, 36551, 36541, 36529, 36527, 36523, 36497, 36493, 36479, 36473, 36469, 36467, 36457, 36451, 36433, 36389, 36383, 36373, 36353, 36343, 36341, 36319, 36313, 36307, 36299, 36293, 36277, 36269, 36263, 36251, 36241, 36229, 36217, 36209, 36191, 36187, 36161, 122, 36151, 36137, 36131, 36109, 36107, 36097, 36083, 36073, 36067, 36061]
def indexHistory32 := indexTerms32 ++ indexHistory31
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint32 : ComputedShortHistoryIndex 14 12111 indexTerms32 indexState31 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState32 : HistoryIndex := indexCheckpoint32.val
theorem indexEq32 : shortHistoryIndex 14 12111 indexHistory32 = indexState32 :=
  indexCheckpoint32.index_eq indexEq31

def indexTerms33 : List ℕ := [38707, 38699, 38693, 38677, 38671, 38669, 38653, 38651, 38639, 38629, 38611, 38609, 38603, 38593, 38569, 38567, 38561, 38557, 38543, 38501, 38461, 38459, 38453, 667, 38449, 38447, 38431, 38393, 38377, 38371, 38351, 38333, 38329, 38327, 38321, 38317, 38303, 38299, 38287, 38281, 38273, 38261, 38239, 38237, 38231, 38219, 38201, 38197, 38189, 38183, 38177, 38167, 38153, 38149, 38119, 38113, 38083, 38069, 38053, 38047, 38039, 629, 38011, 37997, 37993, 265, 37991, 37987, 37967, 37963, 37957, 37951, 37907, 37897, 37889, 37879, 37871, 37861, 37853, 37847, 37831, 37813, 37811, 37799, 37783, 37781, 37747, 37717, 37699, 37693, 37691, 37663, 37657, 37649, 37643, 37633, 37619, 37607, 37591, 37589, 37579, 329, 37573, 37571, 37567, 37561, 37549, 37547, 37537, 37529, 37517, 37511, 37507, 37501, 37493, 37489, 37483, 37463, 37447, 37441, 124, 37423, 37409, 37397, 37379, 37369, 37363, 37361]
def indexHistory33 := indexTerms33 ++ indexHistory32
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint33 : ComputedShortHistoryIndex 14 12111 indexTerms33 indexState32 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState33 : HistoryIndex := indexCheckpoint33.val
theorem indexEq33 : shortHistoryIndex 14 12111 indexHistory33 = indexState33 :=
  indexCheckpoint33.index_eq indexEq32

def indexTerms34 : List ℕ := [40009, 39989, 39983, 39979, 39971, 39953, 39937, 39929, 39901, 39887, 39883, 39877, 39869, 39863, 39857, 39847, 39841, 39839, 39829, 39827, 39821, 39799, 39791, 39779, 39769, 39761, 39749, 39733, 39727, 39719, 39709, 39703, 39679, 39671, 39667, 39659, 39631, 39623, 39619, 39607, 39581, 39569, 39563, 39551, 39541, 39521, 39511, 39509, 39503, 533, 39499, 39461, 39451, 39443, 39439, 39419, 39409, 39397, 39383, 39373, 39371, 39367, 39359, 39343, 39341, 39323, 39317, 39313, 39301, 39293, 39251, 39241, 39239, 39233, 39229, 39227, 39217, 39209, 39199, 39191, 39181, 39163, 39161, 39157, 39139, 39133, 39119, 39113, 39107, 39103, 39097, 39089, 39079, 39047, 39043, 39041, 39023, 39019, 38993, 38977, 38971, 38959, 38953, 38933, 38923, 38921, 38917, 38903, 38891, 38873, 38867, 38861, 38851, 38839, 38833, 132, 38821, 38803, 38791, 38783, 38767, 38749, 38747, 38737, 38729, 38723, 38713, 38711]
def indexHistory34 := indexTerms34 ++ indexHistory33
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint34 : ComputedShortHistoryIndex 14 12111 indexTerms34 indexState33 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState34 : HistoryIndex := indexCheckpoint34.val
theorem indexEq34 : shortHistoryIndex 14 12111 indexHistory34 = indexState34 :=
  indexCheckpoint34.index_eq indexEq33

def indexTerms35 : List ℕ := [41387, 41381, 41357, 41351, 41341, 41333, 41299, 41281, 41269, 41263, 41257, 41243, 41233, 41231, 41227, 41221, 41213, 41203, 41201, 41189, 41183, 41179, 41177, 41161, 41149, 41143, 41141, 41131, 41117, 41113, 41081, 41077, 41057, 41051, 41047, 41039, 41023, 41017, 41011, 40993, 40973, 40961, 40949, 40939, 40933, 40927, 40903, 40897, 40883, 40879, 40867, 40853, 40849, 40847, 40841, 40829, 40823, 40819, 40813, 40801, 40787, 40771, 40763, 40759, 40751, 40739, 40709, 40699, 40697, 40693, 40639, 40637, 40627, 40609, 40597, 40591, 40583, 40577, 40559, 40543, 40531, 40529, 40519, 40507, 40499, 235, 40493, 40487, 40483, 40471, 40459, 40433, 40429, 40427, 40423, 40387, 40361, 40357, 40351, 40343, 40289, 40283, 40277, 40253, 40241, 40237, 40231, 40213, 40193, 40189, 40177, 40169, 40163, 40153, 40151, 40129, 126, 40127, 40123, 40111, 40099, 40093, 40087, 40063, 40039, 40037, 40031, 40013]
def indexHistory35 := indexTerms35 ++ indexHistory34
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint35 : ComputedShortHistoryIndex 14 12111 indexTerms35 indexState34 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState35 : HistoryIndex := indexCheckpoint35.val
theorem indexEq35 : shortHistoryIndex 14 12111 indexHistory35 = indexState35 :=
  indexCheckpoint35.index_eq indexEq34

def indexTerms36 : List ℕ := [42641, 42611, 42589, 42577, 42571, 42569, 42557, 42533, 42509, 42499, 42491, 42487, 42473, 42467, 42463, 42461, 42457, 42451, 42443, 42437, 42433, 42409, 42407, 42403, 42397, 42391, 42379, 42373, 42359, 42349, 42337, 42331, 42323, 42307, 42299, 42293, 42283, 42281, 42257, 42239, 42227, 42223, 42221, 42209, 42197, 42193, 42187, 42181, 42179, 42169, 42157, 42139, 42131, 42101, 42089, 42083, 42073, 42071, 42061, 42043, 42023, 42019, 42017, 42013, 41999, 41983, 177, 41981, 41969, 41959, 41957, 41953, 41947, 41941, 41927, 41911, 41903, 41897, 41893, 41887, 41879, 41863, 41851, 41849, 41843, 41813, 41809, 41801, 41777, 41771, 41761, 41759, 41737, 41729, 41719, 41687, 41681, 41669, 41659, 41651, 41647, 41641, 41627, 41621, 41617, 41611, 41609, 41603, 41597, 134, 41593, 41579, 41549, 41543, 41539, 41521, 41519, 41513, 41507, 41491, 41479, 41467, 41453, 41443, 41413, 41411, 41399, 41389]
def indexHistory36 := indexTerms36 ++ indexHistory35
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint36 : ComputedShortHistoryIndex 14 12111 indexTerms36 indexState35 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState36 : HistoryIndex := indexCheckpoint36.val
theorem indexEq36 : shortHistoryIndex 14 12111 indexHistory36 = indexState36 :=
  indexCheckpoint36.index_eq indexEq35

def indexTerms37 : List ℕ := [43997, 43991, 43987, 43973, 43969, 43963, 43961, 43951, 43943, 43933, 183, 43913, 43891, 43889, 43867, 43853, 43801, 43793, 43789, 43787, 43783, 43781, 43777, 43759, 43753, 473, 43721, 43717, 343, 43711, 43691, 43669, 43661, 43651, 43649, 43633, 43627, 43613, 43609, 43607, 43597, 43591, 43579, 43577, 43573, 527, 43543, 43541, 43517, 43499, 43487, 43481, 43457, 43451, 43441, 43427, 43411, 43403, 43399, 43397, 43391, 43331, 43321, 43319, 43313, 43291, 43283, 43271, 43261, 43237, 43223, 43207, 43201, 43189, 43177, 43159, 43151, 43133, 43117, 43103, 43093, 43067, 43063, 43051, 43049, 43037, 43019, 43013, 43003, 42989, 42979, 42967, 42961, 42953, 42943, 42937, 42929, 42923, 42901, 42899, 42863, 42859, 42853, 42841, 42839, 42829, 130, 42821, 42797, 42793, 42787, 42773, 42767, 42751, 42743, 42737, 42727, 42719, 42709, 42703, 42701, 42697, 42689, 42683, 42677, 42667, 42649, 42643]
def indexHistory37 := indexTerms37 ++ indexHistory36
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint37 : ComputedShortHistoryIndex 14 12111 indexTerms37 indexState36 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState37 : HistoryIndex := indexCheckpoint37.val
theorem indexEq37 : shortHistoryIndex 14 12111 indexHistory37 = indexState37 :=
  indexCheckpoint37.index_eq indexEq36

def indexTerms38 : List ℕ := [45341, 45337, 45329, 45319, 45317, 45307, 45293, 45289, 45281, 45263, 45259, 45247, 45233, 45197, 45191, 45181, 45179, 45161, 45139, 45137, 45131, 45127, 45121, 45119, 45083, 45077, 45061, 45053, 45013, 45007, 44987, 44983, 44971, 44963, 44959, 44953, 44939, 44927, 44917, 44909, 44893, 44887, 44879, 44867, 44851, 44843, 44839, 44819, 44809, 44797, 44789, 44777, 44773, 44771, 44753, 44741, 44729, 44711, 44701, 44699, 44687, 44683, 44657, 44651, 44647, 44641, 44633, 44623, 44621, 44617, 44587, 44579, 44563, 44549, 44543, 44537, 44533, 44531, 44519, 44507, 44501, 44497, 44491, 44483, 44453, 44449, 44417, 44389, 44383, 44381, 44371, 142, 44357, 44351, 44293, 44281, 44279, 44273, 44269, 44267, 44263, 44257, 44249, 44221, 44207, 44203, 44201, 44189, 44179, 44171, 44159, 551, 44131, 44129, 44123, 44119, 44111, 44101, 44089, 44087, 44071, 44059, 44053, 44041, 44029, 44027, 44021, 44017]
def indexHistory38 := indexTerms38 ++ indexHistory37
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint38 : ComputedShortHistoryIndex 14 12111 indexTerms38 indexState37 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState38 : HistoryIndex := indexCheckpoint38.val
theorem indexEq38 : shortHistoryIndex 14 12111 indexHistory38 = indexState38 :=
  indexCheckpoint38.index_eq indexEq37

def indexTerms39 : List ℕ := [46747, 46727, 46723, 46703, 46691, 46687, 46681, 46679, 46663, 46649, 46643, 46639, 46633, 46619, 46601, 46591, 46589, 46573, 46567, 46559, 46549, 46523, 46511, 46507, 46499, 46489, 46477, 46471, 46457, 46451, 46447, 46441, 46439, 46411, 46399, 46381, 46351, 46349, 46337, 46327, 46309, 46307, 46301, 46279, 46273, 46271, 46261, 46237, 46229, 46219, 46199, 46187, 46183, 46181, 46171, 46153, 46147, 46141, 46133, 46103, 46099, 46093, 46091, 46073, 46061, 46051, 295, 46049, 46027, 46021, 45989, 45979, 45971, 45959, 45953, 45949, 189, 45943, 45893, 45887, 45869, 45863, 136, 45853, 45841, 45833, 45827, 45823, 45821, 45817, 45779, 45767, 45763, 45757, 45751, 45737, 45707, 45697, 45691, 45677, 45673, 45667, 45659, 45641, 45631, 45613, 45599, 45589, 45587, 45569, 45557, 45553, 45541, 45533, 45523, 45503, 45497, 45491, 45481, 45439, 45433, 45427, 45413, 45403, 45389, 45377, 45361, 45343]
def indexHistory39 := indexTerms39 ++ indexHistory38
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint39 : ComputedShortHistoryIndex 14 12111 indexTerms39 indexState38 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState39 : HistoryIndex := indexCheckpoint39.val
theorem indexEq39 : shortHistoryIndex 14 12111 indexHistory39 = indexState39 :=
  indexCheckpoint39.index_eq indexEq38

def indexTerms40 : List ℕ := [48119, 48109, 201, 48091, 48079, 48073, 48049, 48029, 48023, 48017, 47981, 47977, 47969, 47963, 47951, 47947, 47939, 47933, 47917, 47911, 47903, 47881, 47869, 47857, 47843, 47837, 47819, 47809, 47807, 47797, 47791, 47779, 47777, 47743, 47741, 47737, 47717, 47713, 47711, 47701, 47699, 47681, 47659, 47657, 47653, 47639, 47629, 47623, 47609, 47599, 47591, 47581, 47569, 47563, 47543, 47533, 47527, 47521, 47513, 47507, 47501, 47497, 47491, 146, 47459, 47441, 47431, 851, 47419, 47417, 47407, 47389, 47387, 47381, 47363, 47353, 47351, 47339, 47317, 47309, 47303, 47297, 47293, 47287, 47279, 47269, 47251, 47237, 47221, 47207, 47189, 47161, 47149, 47147, 47143, 47137, 47129, 47123, 47119, 47111, 47093, 47087, 47059, 47057, 47051, 47041, 47017, 46997, 46993, 46957, 46933, 46919, 46901, 46889, 46877, 46867, 46861, 46853, 46831, 46829, 46819, 46817, 46811, 46807, 46771, 46769, 46757, 46751]
def indexHistory40 := indexTerms40 ++ indexHistory39
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint40 : ComputedShortHistoryIndex 14 12111 indexTerms40 indexState39 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState40 : HistoryIndex := indexCheckpoint40.val
theorem indexEq40 : shortHistoryIndex 14 12111 indexHistory40 = indexState40 :=
  indexCheckpoint40.index_eq indexEq39

def indexTerms41 : List ℕ := [49433, 49429, 49417, 49411, 49409, 49393, 49391, 49369, 49367, 49363, 49339, 49333, 49331, 49307, 49297, 49279, 49277, 49261, 49253, 49223, 49211, 49207, 49201, 49199, 49193, 49177, 49171, 49169, 49157, 49139, 49123, 49121, 49117, 49109, 49103, 49081, 49069, 49057, 49043, 49037, 49033, 49031, 148, 49019, 49009, 49003, 48991, 48989, 48973, 48953, 48947, 48907, 48889, 48883, 48871, 48869, 48859, 48857, 48847, 48823, 48821, 48817, 48809, 48799, 48787, 48781, 48779, 48767, 48761, 48757, 48751, 48733, 48731, 48679, 48677, 48673, 245, 48661, 48649, 48647, 48623, 48619, 48611, 48593, 48589, 451, 48571, 48563, 48541, 48539, 48533, 48527, 48523, 48497, 48491, 48487, 48481, 48479, 48473, 48463, 48449, 48437, 48413, 48409, 48407, 48397, 48383, 48371, 48353, 48341, 48337, 48313, 48311, 48299, 48281, 48271, 48259, 48247, 48239, 48221, 48197, 48193, 48187, 48179, 48163, 48157, 48131, 48121]
def indexHistory41 := indexTerms41 ++ indexHistory40
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint41 : ComputedShortHistoryIndex 14 12111 indexTerms41 indexState40 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState41 : HistoryIndex := indexCheckpoint41.val
theorem indexEq41 : shortHistoryIndex 14 12111 indexHistory41 = indexState41 :=
  indexCheckpoint41.index_eq indexEq40

def indexTerms42 : List ℕ := [50821, 50789, 50777, 50773, 50767, 50753, 50741, 50723, 50707, 50683, 50671, 50651, 50647, 50627, 50599, 50593, 50591, 50587, 50581, 50551, 50549, 50543, 50539, 50527, 50513, 50503, 50497, 50461, 50459, 140, 50441, 50423, 50417, 50411, 50387, 50383, 50377, 50363, 50359, 50341, 50333, 50329, 50321, 50311, 50291, 50287, 50273, 50263, 50261, 50231, 207, 50227, 50221, 50207, 50177, 50159, 50153, 50147, 50131, 50129, 50123, 50119, 50111, 50101, 50093, 50087, 50077, 50069, 50053, 50051, 50047, 50033, 50023, 50021, 49999, 49993, 49991, 49957, 49943, 49939, 49937, 49927, 49921, 49919, 49891, 49877, 49871, 49853, 49843, 49831, 49823, 49811, 49807, 49801, 49789, 49787, 49783, 49757, 49747, 49741, 49739, 49727, 49711, 49697, 49681, 559, 49669, 49667, 49663, 49639, 49633, 49627, 49613, 49603, 49597, 49559, 49549, 49547, 49537, 49531, 49529, 49523, 49499, 49481, 49477, 49463, 49459, 49451]
def indexHistory42 := indexTerms42 ++ indexHistory41
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint42 : ComputedShortHistoryIndex 14 12111 indexTerms42 indexState41 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState42 : HistoryIndex := indexCheckpoint42.val
theorem indexEq42 : shortHistoryIndex 14 12111 indexHistory42 = indexState42 :=
  indexCheckpoint42.index_eq indexEq41

def indexTerms43 : List ℕ := [52153, 52147, 52127, 52121, 52103, 52081, 52069, 52067, 52057, 52051, 52027, 52021, 52009, 51991, 51977, 51973, 51971, 51949, 138, 51941, 51929, 51913, 51907, 51899, 51893, 51871, 51869, 51859, 51853, 51839, 51829, 51827, 51817, 51803, 51797, 51787, 51769, 51767, 51749, 51721, 51719, 51713, 51691, 51683, 51679, 51673, 51659, 51647, 51637, 51631, 51613, 51607, 51599, 51593, 51581, 51577, 51563, 51551, 51539, 51521, 51517, 51511, 51503, 51487, 51481, 51479, 51473, 51461, 51449, 51439, 51437, 51431, 51427, 51421, 51419, 51413, 51407, 51383, 51361, 51349, 51347, 51343, 51341, 51329, 51307, 51287, 51283, 51263, 51257, 51241, 51239, 51229, 51217, 51203, 51199, 51197, 51193, 51169, 51157, 51151, 51137, 51133, 51131, 51109, 51071, 51061, 51059, 51047, 51043, 51031, 51001, 50993, 50989, 50971, 50969, 50957, 50951, 50929, 50923, 50909, 50893, 50891, 50873, 50867, 50857, 50849, 50839, 50833]
def indexHistory43 := indexTerms43 ++ indexHistory42
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint43 : ComputedShortHistoryIndex 14 12111 indexTerms43 indexState42 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState43 : HistoryIndex := indexCheckpoint43.val
theorem indexEq43 : shortHistoryIndex 14 12111 indexHistory43 = indexState43 :=
  indexCheckpoint43.index_eq indexEq42

def indexTerms44 : List ℕ := [53591, 144, 53569, 53551, 53549, 53527, 53507, 53503, 53479, 53453, 53441, 53437, 53419, 53411, 53407, 53401, 53381, 53377, 53359, 53353, 53327, 53323, 53309, 53299, 53281, 53279, 53269, 53267, 53239, 53233, 53231, 53201, 53197, 53189, 53173, 53171, 53161, 53149, 53147, 53129, 53117, 53113, 53101, 53093, 53089, 53087, 53077, 53069, 53051, 53047, 53017, 53003, 52999, 52981, 52973, 52967, 52963, 52957, 52951, 52937, 52919, 52903, 52901, 52889, 52883, 52879, 52861, 52859, 52837, 52817, 52813, 52807, 52783, 52769, 52757, 52747, 52733, 52727, 52721, 52711, 52709, 52697, 52691, 52673, 52667, 52639, 52631, 52627, 52609, 52583, 52579, 52571, 52567, 52561, 52553, 52543, 52541, 52529, 52517, 52511, 52501, 52489, 52457, 52453, 52433, 52391, 52387, 52379, 52369, 52363, 52361, 52321, 52313, 52301, 52291, 52289, 52267, 52259, 52253, 52249, 52237, 52223, 52201, 52189, 52183, 52181, 52177, 52163]
def indexHistory44 := indexTerms44 ++ indexHistory43
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint44 : ComputedShortHistoryIndex 14 12111 indexTerms44 indexState43 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState44 : HistoryIndex := indexCheckpoint44.val
theorem indexEq44 : shortHistoryIndex 14 12111 indexHistory44 = indexState44 :=
  indexCheckpoint44.index_eq indexEq43

def indexTerms45 : List ℕ := [54907, 54881, 54877, 54869, 54851, 54833, 54829, 481, 54799, 54787, 54779, 54773, 54767, 54751, 54727, 54721, 54713, 54709, 54679, 54673, 54667, 54647, 54631, 54629, 54623, 54617, 54601, 54583, 54581, 54577, 54563, 54559, 54547, 54541, 54539, 54521, 54517, 54503, 54499, 54497, 54493, 371, 54469, 54449, 54443, 54437, 54421, 54419, 54413, 54409, 54403, 54401, 54377, 54371, 54367, 54361, 54347, 54331, 54323, 54319, 54311, 54293, 54287, 54277, 54269, 54251, 54217, 54193, 54181, 54167, 54163, 54151, 54139, 54133, 54121, 54101, 54091, 54083, 54059, 54049, 54037, 54013, 54011, 54001, 53993, 53987, 53959, 53951, 53939, 53927, 53923, 53917, 53899, 53897, 53891, 53887, 53881, 53861, 53857, 53849, 53831, 53819, 53813, 53791, 53783, 53777, 899, 305, 53773, 53759, 53731, 53719, 53717, 893, 53699, 53693, 53681, 53657, 53653, 53639, 53633, 53629, 53623, 53617, 53611, 53609, 53597, 53593]
def indexHistory45 := indexTerms45 ++ indexHistory44
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint45 : ComputedShortHistoryIndex 14 12111 indexTerms45 indexState44 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState45 : HistoryIndex := indexCheckpoint45.val
theorem indexEq45 : shortHistoryIndex 14 12111 indexHistory45 = indexState45 :=
  indexCheckpoint45.index_eq indexEq44

def indexTerms46 : List ℕ := [56249, 56239, 56237, 56209, 56207, 56197, 56179, 56171, 56167, 56149, 56131, 56123, 56113, 56101, 56099, 56093, 56087, 56081, 56053, 56041, 56039, 56009, 56003, 55997, 55987, 55967, 55949, 697, 55933, 55931, 55927, 55921, 55903, 55901, 55897, 55889, 55871, 55849, 55843, 55837, 55829, 55823, 55819, 213, 55817, 55813, 55807, 55799, 55793, 55787, 55763, 55733, 55721, 55717, 55711, 55697, 55691, 55681, 55673, 55667, 55663, 55661, 55639, 55633, 55631, 55621, 55619, 55609, 55603, 55589, 55579, 55547, 55541, 55529, 55511, 649, 55501, 55487, 55469, 55457, 55441, 55439, 55411, 55399, 55381, 55373, 55351, 55343, 55339, 55337, 55333, 55331, 55313, 55291, 55259, 55249, 55243, 55229, 158, 55219, 55217, 55213, 55207, 55201, 55171, 55163, 55147, 55127, 55117, 55109, 55103, 55079, 55073, 55061, 55057, 55051, 55049, 55021, 55009, 55001, 54983, 54979, 54973, 54959, 54949, 54941, 54919, 54917]
def indexHistory46 := indexTerms46 ++ indexHistory45
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint46 : ComputedShortHistoryIndex 14 12111 indexTerms46 indexState45 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState46 : HistoryIndex := indexCheckpoint46.val
theorem indexEq46 : shortHistoryIndex 14 12111 indexHistory46 = indexState46 :=
  indexCheckpoint46.index_eq indexEq45

def indexTerms47 : List ℕ := [57559, 57557, 57529, 57527, 57503, 57493, 57487, 57467, 57457, 57427, 57413, 57397, 57389, 57383, 57373, 57367, 57349, 57347, 57331, 57329, 57301, 57287, 57283, 57271, 57269, 57259, 57251, 335, 57241, 57223, 57221, 57203, 57193, 57191, 57179, 57173, 57163, 57149, 57143, 57139, 57131, 57119, 57107, 57097, 57089, 57077, 57073, 57059, 57047, 57041, 57037, 56999, 56993, 56989, 56983, 56963, 56957, 56951, 56941, 56929, 56923, 56921, 56911, 56909, 56897, 56893, 56891, 56873, 56857, 56843, 56827, 56821, 56813, 152, 56809, 56807, 56783, 56779, 56773, 56767, 56747, 56737, 56731, 56713, 56711, 56701, 56687, 56681, 56671, 56663, 56659, 56633, 56629, 56611, 56599, 56597, 56591, 56569, 56543, 56533, 56531, 56527, 56519, 56509, 56503, 56501, 56489, 56479, 56477, 56473, 56467, 56453, 56443, 56437, 56431, 56417, 56401, 56393, 56383, 56377, 56369, 56359, 56333, 56311, 56299, 56269, 56267, 56263]
def indexHistory47 := indexTerms47 ++ indexHistory46
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint47 : ComputedShortHistoryIndex 14 12111 indexTerms47 indexState46 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState47 : HistoryIndex := indexCheckpoint47.val
theorem indexEq47 : shortHistoryIndex 14 12111 indexHistory47 = indexState47 :=
  indexCheckpoint47.index_eq indexEq46

def indexTerms48 : List ℕ := [58943, 58937, 58921, 58913, 58909, 58907, 58901, 58897, 58889, 58831, 58789, 58787, 58771, 58763, 58757, 58741, 58733, 58727, 58711, 58699, 58693, 58687, 58679, 58661, 58657, 58631, 58613, 58603, 58601, 58579, 58573, 58567, 58549, 58543, 58537, 58511, 58481, 58477, 58453, 58451, 58441, 58439, 58427, 58417, 58411, 58403, 154, 58393, 58391, 58379, 58369, 58367, 58363, 58337, 58321, 58313, 58309, 58271, 58243, 58237, 58231, 58229, 58217, 58211, 58207, 58199, 58193, 58189, 58171, 58169, 58153, 58151, 58147, 58129, 58111, 58109, 58099, 58073, 58067, 219, 58061, 58057, 58049, 58043, 58031, 58027, 58013, 57991, 57977, 57973, 57947, 57943, 57923, 57917, 57901, 57899, 57881, 57859, 57853, 57847, 57839, 57829, 57809, 57803, 57793, 57791, 57787, 57781, 57773, 57751, 57737, 57731, 57727, 57719, 57713, 57709, 57697, 57689, 57679, 57667, 57653, 57649, 57641, 57637, 57601, 57593, 57587, 57571]
def indexHistory48 := indexTerms48 ++ indexHistory47
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint48 : ComputedShortHistoryIndex 14 12111 indexTerms48 indexState47 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState48 : HistoryIndex := indexCheckpoint48.val
theorem indexEq48 : shortHistoryIndex 14 12111 indexHistory48 = indexState48 :=
  indexCheckpoint48.index_eq indexEq47

def indexTerms49 : List ℕ := [60293, 60289, 60271, 60259, 60257, 60251, 60223, 60217, 60209, 60169, 60167, 60161, 60149, 60139, 60133, 60127, 60107, 60103, 60101, 60091, 60089, 60083, 60077, 150, 60041, 60037, 60029, 60017, 60013, 59999, 59981, 59971, 59957, 59951, 59929, 59921, 59887, 59879, 59863, 59833, 59809, 59797, 59791, 59779, 59771, 59753, 59747, 59743, 59729, 59723, 59707, 59699, 59693, 59671, 59669, 59663, 59659, 59651, 59629, 59627, 59621, 59617, 59611, 59581, 59567, 59561, 59557, 59539, 59513, 59509, 59497, 59473, 59471, 59467, 59453, 59447, 59443, 59441, 59419, 59417, 59407, 59399, 59393, 59387, 59377, 59369, 59359, 59357, 59351, 59341, 59333, 59281, 59273, 59263, 59243, 59239, 59233, 59221, 59219, 59209, 59207, 59197, 59183, 59167, 59159, 59149, 59141, 59123, 59119, 59113, 59107, 59093, 59083, 59077, 59069, 59063, 59053, 59051, 59029, 59023, 59021, 59011, 59009, 58997, 58991, 58979, 58967, 58963]
def indexHistory49 := indexTerms49 ++ indexHistory48
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint49 : ComputedShortHistoryIndex 14 12111 indexTerms49 indexState48 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState49 : HistoryIndex := indexCheckpoint49.val
theorem indexEq49 : shortHistoryIndex 14 12111 indexHistory49 = indexState49 :=
  indexCheckpoint49.index_eq indexEq48

def indexTerms50 : List ℕ := [61729, 61723, 61717, 61703, 61687, 61681, 61673, 61667, 61657, 61651, 61643, 61637, 61631, 61627, 61613, 61609, 61603, 61583, 61561, 61559, 61553, 61547, 61543, 61519, 61511, 61507, 61493, 61487, 61483, 61471, 61469, 61463, 713, 61441, 61417, 61409, 61403, 61381, 61379, 61363, 61357, 61343, 61339, 61333, 61331, 61297, 61291, 61283, 61261, 61253, 61231, 61223, 61211, 61169, 61153, 61151, 61141, 61129, 61121, 61099, 61091, 61057, 61051, 61043, 61031, 61027, 61007, 61001, 60961, 60953, 60943, 60937, 60923, 60919, 60917, 60913, 60901, 60899, 60889, 60887, 60869, 60859, 60821, 60811, 60793, 60779, 60773, 60763, 60761, 60757, 60737, 60733, 60727, 60719, 60703, 60689, 60679, 60661, 60659, 60649, 60647, 60637, 60631, 60623, 60617, 60611, 60607, 60601, 60589, 60539, 60527, 60521, 60509, 60497, 60493, 60457, 60449, 60443, 60427, 60413, 60397, 60383, 60373, 60353, 60343, 60337, 60331, 60317]
def indexHistory50 := indexTerms50 ++ indexHistory49
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint50 : ComputedShortHistoryIndex 14 12111 indexTerms50 indexState49 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState50 : HistoryIndex := indexCheckpoint50.val
theorem indexEq50 : shortHistoryIndex 14 12111 indexHistory50 = indexState50 :=
  indexCheckpoint50.index_eq indexEq49

def indexTerms51 : List ℕ := [63247, 63241, 63211, 63199, 63197, 63179, 63149, 63131, 63127, 63113, 63103, 63097, 63079, 63073, 63067, 63059, 413, 63031, 63029, 62989, 62987, 62983, 62981, 62971, 62969, 62939, 62929, 62927, 62921, 62903, 62897, 62873, 62869, 62861, 62851, 62827, 62819, 62801, 62791, 62773, 62761, 62753, 62743, 62731, 62723, 62701, 62687, 62683, 62659, 62653, 62639, 62633, 62627, 62617, 62603, 62597, 62591, 62581, 62563, 62549, 62539, 62533, 62507, 62501, 62497, 62483, 62477, 62473, 62467, 62459, 62423, 62417, 62401, 62383, 62351, 62347, 62327, 62323, 62311, 62303, 62299, 62297, 62273, 62233, 62219, 62213, 62207, 62201, 62191, 62189, 62171, 62143, 62141, 62137, 62131, 62129, 62119, 62099, 62081, 62071, 62057, 62053, 62047, 62039, 62017, 62011, 62003, 61991, 61987, 61981, 61979, 61967, 61961, 61949, 61933, 61927, 61909, 61879, 61871, 61861, 61843, 61837, 156, 61819, 61813, 61781, 61757, 61751]
def indexHistory51 := indexTerms51 ++ indexHistory50
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint51 : ComputedShortHistoryIndex 14 12111 indexTerms51 indexState50 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState51 : HistoryIndex := indexCheckpoint51.val
theorem indexEq51 : shortHistoryIndex 14 12111 indexHistory51 = indexState51 :=
  indexCheckpoint51.index_eq indexEq50

def indexTerms52 : List ℕ := [64609, 64601, 64591, 64579, 64577, 64567, 64553, 64513, 64499, 703, 64489, 64483, 237, 64453, 64451, 64439, 64433, 64403, 64399, 64381, 64373, 64333, 64327, 64319, 64303, 64301, 64283, 64279, 64271, 64237, 64231, 64223, 64217, 64189, 64187, 64171, 64157, 64153, 64151, 64123, 517, 64109, 64091, 64081, 64067, 64063, 64037, 64033, 64019, 64013, 64007, 63997, 63977, 63949, 63929, 63913, 63907, 63901, 63863, 63857, 63853, 63841, 63839, 731, 63823, 63809, 63803, 63799, 63793, 63781, 63773, 63761, 63743, 63737, 63727, 63719, 63709, 63703, 63697, 63691, 63689, 63671, 63667, 63659, 63649, 63647, 63629, 63617, 63611, 160, 63607, 63601, 63599, 63589, 63587, 63577, 63559, 63541, 63533, 63527, 63521, 63499, 63493, 63487, 63473, 63467, 63463, 63443, 63439, 63421, 63419, 63409, 63397, 63391, 63389, 63377, 63367, 63361, 63353, 63347, 63337, 63331, 63317, 63313, 63311, 63299, 63281, 63277]
def indexHistory52 := indexTerms52 ++ indexHistory51
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint52 : ComputedShortHistoryIndex 14 12111 indexTerms52 indexState51 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState52 : HistoryIndex := indexCheckpoint52.val
theorem indexEq52 : shortHistoryIndex 14 12111 indexHistory52 = indexState52 :=
  indexCheckpoint52.index_eq indexEq51

def indexTerms53 : List ℕ := [65963, 65957, 65951, 65929, 65927, 65921, 65899, 65881, 65867, 65851, 65843, 65839, 65837, 65831, 65827, 65809, 65789, 65777, 65761, 65731, 65729, 65719, 65717, 65713, 65707, 65701, 65699, 65687, 65677, 65657, 65651, 65647, 65633, 65629, 65617, 65609, 65599, 65587, 65581, 65579, 65563, 65557, 65551, 65543, 65539, 65537, 65521, 65519, 65497, 65479, 65449, 65447, 164, 65437, 65423, 65419, 65413, 65407, 65393, 65381, 65371, 65357, 65353, 65327, 65323, 65309, 65293, 65287, 65269, 65267, 65257, 65239, 65213, 65203, 65183, 65179, 65173, 65171, 65167, 65147, 65141, 65129, 65123, 65119, 65111, 65101, 65099, 65089, 65071, 65063, 65053, 65033, 65029, 65027, 65011, 65003, 64997, 64969, 64951, 64937, 64927, 64921, 64919, 64901, 64891, 64879, 64877, 64871, 64853, 64849, 64817, 64811, 64793, 64783, 64781, 64763, 64747, 64717, 64709, 64693, 64679, 64667, 64663, 64661, 64633, 64627, 64621, 64613]
def indexHistory53 := indexTerms53 ++ indexHistory52
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint53 : ComputedShortHistoryIndex 14 12111 indexTerms53 indexState52 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState53 : HistoryIndex := indexCheckpoint53.val
theorem indexEq53 : shortHistoryIndex 14 12111 indexHistory53 = indexState53 :=
  indexCheckpoint53.index_eq indexEq52

def indexTerms54 : List ℕ := [67411, 67409, 67399, 67391, 67369, 67349, 67343, 67339, 67307, 67289, 67273, 67271, 67261, 166, 67247, 67231, 67219, 67217, 67213, 67211, 67189, 67187, 67181, 67169, 67157, 67153, 67141, 67139, 67129, 67121, 67103, 67079, 67073, 67061, 67057, 67049, 67043, 67033, 67021, 67003, 66977, 66973, 66959, 66949, 66947, 66943, 66931, 66923, 66919, 66889, 66883, 66877, 66863, 66853, 66851, 66841, 66821, 66809, 66797, 66791, 66763, 66751, 66749, 66739, 66733, 66721, 66713, 66701, 66697, 66683, 66653, 66643, 195, 66629, 66617, 66601, 66593, 66587, 66571, 66569, 66553, 66541, 66533, 66529, 66523, 66509, 66499, 66491, 66467, 66463, 66457, 66449, 66431, 66413, 66403, 66383, 66377, 66373, 66361, 66359, 66347, 66343, 66337, 66301, 66293, 66271, 66239, 66221, 66191, 66179, 66173, 66169, 66161, 66137, 66109, 66107, 66103, 66089, 66083, 66071, 66067, 66047, 66041, 66037, 66029, 65993, 65983, 65981]
def indexHistory54 := indexTerms54 ++ indexHistory53
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint54 : ComputedShortHistoryIndex 14 12111 indexTerms54 indexState53 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState54 : HistoryIndex := indexCheckpoint54.val
theorem indexEq54 : shortHistoryIndex 14 12111 indexHistory54 = indexState54 :=
  indexCheckpoint54.index_eq indexEq53

def indexTerms55 : List ℕ := [68821, 68819, 68813, 68791, 68777, 68771, 68767, 68749, 68743, 68737, 68729, 68713, 68711, 68699, 68687, 68683, 68669, 68659, 68639, 68633, 68611, 68597, 68581, 68567, 68543, 68539, 68531, 68521, 68507, 68501, 68491, 68489, 68483, 68477, 68473, 68449, 68447, 68443, 68437, 68399, 68389, 68371, 68351, 68329, 68311, 68281, 68279, 68261, 68239, 68227, 68219, 68213, 68209, 68207, 68171, 68161, 68147, 68141, 68113, 68111, 68099, 68087, 68071, 68059, 68053, 68041, 68023, 67993, 67987, 67979, 67967, 67961, 67957, 67943, 67939, 67933, 67931, 67927, 67901, 67891, 67883, 67867, 67853, 67843, 67829, 67819, 67807, 67801, 67789, 67783, 67777, 67763, 67759, 67757, 67751, 67741, 67733, 67723, 67709, 67699, 427, 67679, 67651, 67631, 67619, 67607, 67601, 67589, 67579, 67577, 67567, 67559, 67547, 67537, 67531, 67523, 67511, 67499, 67493, 67489, 67481, 67477, 67453, 67447, 67433, 67429, 67427, 67421]
def indexHistory55 := indexTerms55 ++ indexHistory54
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint55 : ComputedShortHistoryIndex 14 12111 indexTerms55 indexState54 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState55 : HistoryIndex := indexCheckpoint55.val
theorem indexEq55 : shortHistoryIndex 14 12111 indexHistory55 = indexState55 :=
  indexCheckpoint55.index_eq indexEq54

def indexTerms56 : List ℕ := [70297, 70289, 325, 70271, 70249, 70241, 70237, 70229, 70223, 70207, 70201, 70199, 70183, 70181, 70177, 70163, 70157, 70141, 70139, 70123, 70121, 70117, 70111, 70099, 70079, 70067, 70061, 70051, 70039, 70019, 70009, 70003, 70001, 69997, 69991, 69959, 69941, 69931, 69929, 69911, 69899, 69877, 69859, 69857, 69847, 69833, 69829, 69827, 69821, 69809, 69779, 69767, 69763, 69761, 69739, 69737, 69709, 69697, 69691, 69677, 69661, 69653, 69623, 69593, 69557, 69539, 69499, 69497, 69493, 69491, 69481, 69473, 69467, 69463, 69457, 69439, 69431, 69427, 69403, 69401, 69389, 69383, 69379, 69371, 69341, 69337, 69317, 69313, 69263, 69259, 69257, 69247, 69239, 69233, 69221, 69203, 69197, 69193, 69191, 69163, 69151, 69149, 69143, 69127, 69119, 69109, 162, 69073, 69067, 69061, 69031, 69029, 69019, 69011, 69001, 68993, 68963, 68947, 68927, 68917, 68909, 68903, 68899, 68897, 68891, 68881, 68879, 68863]
def indexHistory56 := indexTerms56 ++ indexHistory55
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint56 : ComputedShortHistoryIndex 14 12111 indexTerms56 indexState55 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState56 : HistoryIndex := indexCheckpoint56.val
theorem indexEq56 : shortHistoryIndex 14 12111 indexHistory56 = indexState56 :=
  indexCheckpoint56.index_eq indexEq55

def indexTerms57 : List ℕ := [71647, 71633, 71597, 71593, 71569, 71563, 71551, 71549, 71537, 71527, 71503, 71483, 71479, 71473, 71471, 71453, 71443, 71437, 71429, 71419, 71413, 71411, 71399, 71389, 71387, 71363, 71359, 71353, 71347, 71341, 71339, 71333, 71329, 71327, 71317, 71293, 71287, 71263, 71261, 71257, 71249, 71237, 71233, 71209, 71191, 71171, 71167, 71161, 71153, 71147, 71143, 71129, 71119, 71089, 71081, 71069, 71059, 71039, 71023, 71011, 70999, 70997, 70991, 70981, 70979, 168, 70969, 70957, 70951, 70949, 70937, 70921, 70919, 70913, 70901, 70891, 70879, 70877, 70867, 70853, 70849, 70843, 70841, 70823, 70793, 70783, 70769, 70753, 70729, 70717, 70709, 70687, 70667, 70663, 70657, 70639, 583, 70627, 70621, 70619, 70607, 70589, 70583, 70573, 70571, 70549, 70537, 70529, 70507, 70501, 70489, 70487, 70481, 70459, 70457, 70451, 70439, 70429, 70423, 70393, 70381, 70379, 70373, 70351, 70327, 70321, 70313, 70309]
def indexHistory57 := indexTerms57 ++ indexHistory56
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint57 : ComputedShortHistoryIndex 14 12111 indexTerms57 indexState56 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState57 : HistoryIndex := indexCheckpoint57.val
theorem indexEq57 : shortHistoryIndex 14 12111 indexHistory57 = indexState57 :=
  indexCheckpoint57.index_eq indexEq56

def indexTerms58 : List ℕ := [73009, 72997, 72977, 72973, 72959, 72953, 72949, 72937, 72931, 72923, 72911, 72907, 72901, 72893, 72889, 72883, 72871, 72869, 72859, 72823, 72817, 72797, 170, 72767, 72763, 72739, 72733, 72727, 72719, 72707, 72701, 72689, 72679, 72673, 72671, 72661, 72649, 72647, 72643, 72623, 72617, 72613, 72577, 72559, 72551, 72547, 72533, 72503, 72497, 72493, 72481, 72469, 72467, 72461, 72431, 72421, 72383, 72379, 72367, 72353, 72341, 72337, 72313, 72307, 72287, 72277, 72271, 72269, 72253, 72251, 72229, 72227, 72223, 72221, 72211, 72173, 72169, 72167, 72161, 72139, 72109, 72103, 72101, 72091, 72089, 72077, 72073, 72053, 72047, 72043, 72031, 72019, 71999, 71993, 961, 71987, 71983, 71971, 71963, 71947, 71941, 71933, 71917, 71909, 71899, 71887, 71881, 71879, 71867, 71861, 71849, 71843, 71837, 71821, 71809, 71807, 71789, 71777, 71761, 71741, 71719, 71713, 71711, 71707, 71699, 71693, 71671, 71663]
def indexHistory58 := indexTerms58 ++ indexHistory57
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint58 : ComputedShortHistoryIndex 14 12111 indexTerms58 indexState57 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState58 : HistoryIndex := indexCheckpoint58.val
theorem indexEq58 : shortHistoryIndex 14 12111 indexHistory58 = indexState58 :=
  indexCheckpoint58.index_eq indexEq57

def indexTerms59 : List ℕ := [74453, 74449, 74441, 74419, 74413, 74411, 74383, 74381, 74377, 74363, 74357, 74353, 74323, 74317, 74311, 74297, 74293, 74287, 74279, 74257, 74231, 74219, 74209, 74203, 74201, 74197, 74189, 74177, 74167, 74161, 74159, 74149, 74143, 74131, 74101, 74099, 74093, 74077, 74071, 74051, 74047, 74027, 74021, 74017, 73999, 73973, 73961, 73951, 73943, 73939, 73907, 73897, 73883, 73877, 73867, 73859, 73849, 73847, 73823, 73819, 73783, 73771, 73757, 73751, 73727, 73721, 73709, 73699, 73693, 73681, 73679, 73673, 73651, 73643, 73637, 73613, 73609, 73607, 73597, 73589, 73583, 73571, 73561, 73553, 73547, 73529, 73523, 817, 73517, 231, 73483, 73477, 73471, 73459, 73453, 73433, 73421, 73417, 73387, 73379, 73369, 73363, 73361, 73351, 73331, 73327, 73309, 73303, 73291, 73277, 73259, 73243, 73237, 73189, 73181, 73141, 73133, 73127, 73121, 73091, 73079, 73063, 73061, 73043, 73039, 73037, 73019, 73013]
def indexHistory59 := indexTerms59 ++ indexHistory58
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint59 : ComputedShortHistoryIndex 14 12111 indexTerms59 indexState58 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState59 : HistoryIndex := indexCheckpoint59.val
theorem indexEq59 : shortHistoryIndex 14 12111 indexHistory59 = indexState59 :=
  indexCheckpoint59.index_eq indexEq58

def indexTerms60 : List ℕ := [75833, 75821, 75797, 75793, 943, 75787, 75781, 75773, 75767, 75743, 75731, 75721, 75709, 75707, 75703, 75689, 75683, 75679, 75659, 75653, 75641, 75629, 75619, 75617, 75611, 75583, 75577, 75571, 75557, 75553, 75541, 75539, 75533, 75527, 75521, 75511, 75503, 75479, 75437, 75431, 75407, 75403, 75401, 75391, 75389, 75377, 75367, 75353, 75347, 75337, 75329, 75323, 75307, 75289, 75277, 75269, 75253, 75239, 75227, 75223, 75217, 75211, 75209, 75193, 75181, 75169, 75167, 75161, 75149, 75133, 75109, 75083, 75079, 75041, 75037, 75029, 75017, 75013, 75011, 74959, 74941, 74933, 74929, 74923, 74903, 74897, 74891, 74887, 74873, 74869, 74861, 74857, 74843, 74831, 74827, 74821, 74797, 74779, 74771, 178, 74761, 74759, 74747, 74731, 74729, 74719, 74717, 74713, 74707, 74699, 74687, 74653, 74623, 74611, 74609, 74597, 74587, 74573, 74567, 74561, 74551, 74531, 74527, 74521, 74509, 74507, 74489, 74471]
def indexHistory60 := indexTerms60 ++ indexHistory59
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint60 : ComputedShortHistoryIndex 14 12111 indexTerms60 indexState59 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState60 : HistoryIndex := indexCheckpoint60.val
theorem indexEq60 : shortHistoryIndex 14 12111 indexHistory60 = indexState60 :=
  indexCheckpoint60.index_eq indexEq59

def indexTerms61 : List ℕ := [77317, 77291, 77279, 77269, 77267, 77263, 77261, 77249, 77243, 77239, 77237, 77213, 77201, 77191, 77171, 77167, 77153, 77141, 77137, 77101, 77093, 77081, 77069, 77047, 77041, 77029, 77023, 77017, 77003, 76991, 76963, 76961, 76949, 76943, 76919, 76913, 76907, 76883, 76873, 76871, 76847, 76837, 76831, 76829, 76819, 76801, 76781, 76777, 76771, 76757, 76753, 76733, 76717, 76697, 172, 76679, 76673, 76667, 76651, 76649, 76631, 76607, 76603, 76597, 76579, 76561, 76543, 76541, 76537, 76519, 76511, 76507, 76493, 76487, 76481, 76471, 76463, 76441, 76423, 76421, 76403, 76387, 76379, 76369, 76367, 76343, 76333, 1073, 76303, 76289, 76283, 76261, 76259, 76253, 76249, 76243, 76231, 76213, 76207, 76163, 76159, 76157, 76147, 76129, 76123, 76103, 76099, 76091, 76081, 76079, 76039, 76031, 76003, 76001, 75997, 75991, 75989, 75983, 75979, 225, 75967, 75941, 75937, 75931, 75913, 75883, 75869, 75853]
def indexHistory61 := indexTerms61 ++ indexHistory60
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint61 : ComputedShortHistoryIndex 14 12111 indexTerms61 indexState60 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState61 : HistoryIndex := indexCheckpoint61.val
theorem indexEq61 : shortHistoryIndex 14 12111 indexHistory61 = indexState61 :=
  indexCheckpoint61.index_eq indexEq60

def indexTerms62 : List ℕ := [78707, 78697, 78691, 469, 78653, 78649, 78643, 174, 78623, 78607, 78593, 78583, 78577, 78571, 78569, 78553, 78541, 78539, 78517, 78511, 78509, 78497, 78487, 78479, 78467, 78439, 78437, 78427, 78401, 78367, 78347, 78341, 78317, 78311, 78307, 78301, 78283, 78277, 78259, 78241, 78233, 78229, 78203, 78193, 78191, 78179, 689, 78173, 78167, 78163, 78157, 78139, 78137, 78121, 78101, 78079, 78059, 78049, 78041, 78031, 78017, 78007, 77999, 77983, 77977, 77969, 77951, 77933, 77929, 77899, 77893, 77867, 77863, 77849, 77839, 77813, 77801, 77797, 77783, 77773, 77761, 77747, 77743, 77731, 77723, 77719, 77713, 77711, 77699, 77689, 77687, 77681, 77659, 77647, 77641, 77621, 77617, 77611, 77591, 77587, 77573, 77569, 77563, 77557, 77551, 77549, 77543, 77527, 77521, 77513, 77509, 77491, 77489, 77479, 77477, 77471, 77447, 77431, 77419, 77417, 77383, 77377, 77369, 77359, 77351, 77347, 77339, 77323]
def indexHistory62 := indexTerms62 ++ indexHistory61
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint62 : ComputedShortHistoryIndex 14 12111 indexTerms62 indexState61 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState62 : HistoryIndex := indexCheckpoint62.val
theorem indexEq62 : shortHistoryIndex 14 12111 indexHistory62 = indexState62 :=
  indexCheckpoint62.index_eq indexEq61

def indexTerms63 : List ℕ := [79427, 79423, 79411, 79399, 79397, 79393, 79379, 79367, 79357, 79349, 79337, 79333, 79319, 79309, 79301, 79283, 79279, 79273, 79259, 79241, 79231, 79229, 79201, 79193, 79187, 79181, 79159, 79153, 79151, 79147, 79139, 79133, 79111, 79103, 79087, 79063, 79043, 79039, 79031, 78989, 78979, 78977, 78941, 78929, 78919, 78901, 78893, 78889, 78887, 78877, 78857, 78853, 78839, 78823, 78809, 78803, 78797, 78791, 78787, 78781, 78779, 78737, 78721, 78713]
def indexHistory63 := indexTerms63 ++ indexHistory62
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexCheckpoint63 : ComputedShortHistoryIndex 14 12111 indexTerms63 indexState62 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def indexState63 : HistoryIndex := indexCheckpoint63.val
theorem indexEq63 : shortHistoryIndex 14 12111 indexHistory63 = indexState63 :=
  indexCheckpoint63.index_eq indexEq62

def indexedPrefix : List ℕ := indexHistory63
def verifiedIndex : HistoryIndex := indexState63
theorem verifiedIndex_eq : shortHistoryIndex 14 12111 indexedPrefix = verifiedIndex :=
  indexEq63

namespace A381616Certificate

open OMA.S_oeis_a381616

theorem LaneValid.prepend_used {depth limit u : ℕ} {history : List ℕ}
    {trees : LaneTrees} (valid : LaneValid depth limit history trees) (used : u ∈ history) :
    LaneValid depth limit (u :: history) trees := by
  refine ⟨valid.1, ?_, ?_⟩
  · intro lane i inside
    exact (valid.2.1 lane i inside).elim
      (fun old => Or.inl (List.mem_cons_of_mem _ old))
      (fun blocked => Or.inr (blocked.cons _))
  · intro lane i inside present
    exact valid.2.2 lane i inside ((List.mem_cons.mp present).elim (fun eq => eq ▸ used) id)

theorem LaneValid.not_eligible_below_heads {depth limit k : ℕ}
    {history : List ℕ} {trees : LaneTrees} {last : ℕ → ℕ}
    (valid : LaneValid depth limit history trees) (factors : LastFactors history last)
    (bound : k ≤ 2 ^ (depth + 1))
    (below : ∀ lane : ResidueLane, k < lane.value (trees.headIndex depth history.length last lane)) :
    ¬ Eligible history k := by
  intro candidate
  let lane := ResidueLane.ofCandidate k
  let i := lane.index k
  have represents : lane.value i = k := ResidueLane.value_index candidate.1
  have inside : i < 2 ^ depth := ResidueLane.index_lt_size candidate.1 bound
  have earlier : i < trees.headIndex depth history.length last lane := by
    by_contra! h
    exact (not_le_of_gt (below lane)) (represents ▸ lane.ordered h)
  have eligible : Eligible history (lane.value i) := represents ▸ candidate
  rcases before_laneFirst (valid.1 lane) lane.ordered inside earlier with due | ⟨seen, late⟩
  · rcases valid.2.1 lane i inside with used | blocked
    · exact eligible.2.1 used
    · exact blocked [] (by simpa only [List.nil_append] using due)
        (by simpa only [List.nil_append] using eligible)
  · exact lane.cutoff_blocked factors i seen late eligible

structure ShortReplayState where
  history : List ℕ
  queues : LaneTrees
  lastPositions : DeadlineTree
  primes : List ℕ

def ShortReplayState.Sound (depth limit primeBound n : ℕ) (state : ShortReplayState) : Prop :=
  state.history = build n ∧ 0 < n ∧
  LaneValid depth limit (shortHistory limit state.history) state.queues ∧
  LastFactors (shortHistory limit state.history) (lastAt (depth + 1) state.lastPositions) ∧
  PrimePool primeBound state.history state.primes ∧
  (∀ a ∈ state.history, limit < a → a.Prime)

def ShortReplayState.take (depth limit time m : ℕ) (factor : ℕ → List ℕ)
    (state : ShortReplayState) (primes : List ℕ) : ShortReplayState :=
  if m ≤ limit then
    let lane := ResidueLane.ofCandidate m
    let i := lane.index m
    ⟨m :: state.history, state.queues.set lane ((state.queues.get lane).set depth i limit),
      writeFactors (depth + 1) (time + 1) (factor m) state.lastPositions, primes⟩
  else { state with history := m :: state.history, primes := primes }

theorem ShortReplayState.take_sound {depth limit primeBound n m : ℕ} {factor : ℕ → List ℕ}
    {state : ShortReplayState} {primes : List ℕ}
    (sound : state.Sound depth limit primeBound n)
    (cap : limit ≤ 2 ^ (depth + 1))
    (positive : 0 < m) (largePrime : limit < m → m.Prime)
    (factors : m ≤ limit → Factors m (factor m))
    (greedy : build (n + 1) = m :: state.history)
    (pool : PrimePool primeBound (m :: state.history) primes) :
    (state.take depth limit n m factor primes).Sound depth limit primeBound (n + 1) := by
  obtain ⟨history, started, valid, lastValid, _, large⟩ := sound
  have large' : ∀ a ∈ m :: state.history, limit < a → a.Prime := by
    intro a ha above
    rcases List.mem_cons.mp ha with rfl | earlier
    · exact largePrime above
    · exact large a earlier above
  unfold take
  split
  · rename_i small
    let lane := ResidueLane.ofCandidate m
    let i := lane.index m
    have represents : lane.value i = m := ResidueLane.value_index positive
    have inside : i < 2 ^ depth := ResidueLane.index_lt_size positive (small.trans cap)
    refine ⟨greedy.symm, Nat.succ_pos _, ?_, ?_, pool, large'⟩
    · simpa only [shortHistory, List.map_cons, if_neg (not_lt_of_ge small), represents, lane, i]
        using valid.take lane inside
    · have factorBounds : ∀ q ∈ factor m, 0 < q ∧ q ≤ 2 ^ (depth + 1) := by
        intro q hq
        have prime := (factors small).2 q hq
        exact ⟨prime.pos,
          (Nat.le_of_dvd positive (((factors small).mem_iff prime).mp hq)).trans (small.trans cap)⟩
      have clock : (shortHistory limit state.history).length = n := by
        simpa [shortHistory, history] using build_length n
      have eq := funext (lastAt_writeFactors (position := n + 1) state.lastPositions factorBounds)
      change LastFactors (shortHistory limit (m :: state.history))
        (lastAt (depth + 1) (writeFactors (depth + 1) (n + 1) (factor m) state.lastPositions))
      rw [eq]
      have marked := lastFactors_mark lastValid (factors small)
      rw [clock] at marked
      simpa only [shortHistory, List.map_cons, if_neg (not_lt_of_ge small)] using marked
  · rename_i largeValue
    have one : 1 ∈ shortHistory limit state.history := by
      have original : 1 ∈ state.history := by
        rw [history]
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero started.ne'
        exact one_mem_build_succ k
      exact List.mem_map.mpr ⟨1, original, by split <;> rfl⟩
    refine ⟨greedy.symm, Nat.succ_pos _, ?_, ?_, pool, large'⟩
    · simpa only [shortHistory, List.map_cons, if_pos (lt_of_not_ge largeValue)]
        using valid.prepend_used one
    · have extended := (lastFactors_cons lastValid 1).congr_prime
        (b := lastAt (depth + 1) state.lastPositions) (fun p hp => by simp [hp.not_dvd_one])
      simpa only [shortHistory, List.map_cons, if_pos (lt_of_not_ge largeValue)] using extended


private theorem shortHistory_one {limit n : ℕ} (started : 0 < n) :
    1 ∈ shortHistory limit (build n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero started.ne'
  exact List.mem_map.mpr ⟨1, one_mem_build_succ k, by split <;> rfl⟩

private theorem ResidueLane.positive_value (lane : ResidueLane) (i : ℕ) :
    0 < lane.value i := by
  cases lane <;> simp [value]

private theorem ResidueLane.inside_of_value_le {lane : ResidueLane} {i depth : ℕ}
    (bounded : lane.value i ≤ 2 ^ (depth + 1)) : i < 2 ^ depth := by
  simpa only [ofCandidate_value, index_value] using
    (index_lt_size (lane.positive_value i) bounded)

def ShortReplayState.step (depth limit n : ℕ) (factor : ℕ → List ℕ)
    (state : ShortReplayState) : Option (Bool × ShortReplayState) :=
  match state.primes with
  | [] => none
  | p :: rest =>
    let last := lastAt (depth + 1) state.lastPositions
    let choice := state.queues.pick depth n last
    let lane := choice.1
    let i := choice.2
    let m := lane.value i
    if m < n ∧ m < p then
      match candidateBlocker last n m factor with
      | none => some (true, state.take depth limit n m factor state.primes)
      | some q =>
        let updated := (state.queues.get lane).set depth i (last q + m)
        some (false, { state with queues := state.queues.set lane updated })
    else some (true, state.take depth limit n p factor rest)

theorem ShortReplayState.step_sound {depth limit primeBound n : ℕ} {factor : ℕ → List ℕ}
    {state next : ShortReplayState} {taken : Bool} (sound : state.Sound depth limit primeBound n)
    (cap : limit ≤ 2 ^ (depth + 1)) (time : n < limit)
    (factorSpec : ∀ m, 0 < m → m ≤ limit → Factors m (factor m))
    (stepEq : state.step depth limit n factor = some (taken, next)) :
    next.Sound depth limit primeBound (if taken then n + 1 else n) := by
  have initialSound := sound
  obtain ⟨history, started, valid, lastValid, pool, large⟩ := sound
  have clock : (shortHistory limit state.history).length = n := by
    simpa [shortHistory, history] using build_length n
  let last := lastAt (depth + 1) state.lastPositions
  let choice := state.queues.pick depth n last
  let lane := choice.1
  let i := choice.2
  let m := lane.value i
  have spec := state.queues.pick_spec depth n last
  have head : i = state.queues.headIndex depth n last lane := spec.1
  have belowHeads {k : ℕ} (small : 2 ≤ k) (short : k < n) (earlier : k < m) :
      ¬ Eligible (build n) k := by
    rw [← history, ← eligible_shortHistory small (short.trans time).le large]
    exact valid.not_eligible_below_heads lastValid ((short.trans time).le.trans cap)
      (fun l => by rw [clock]; exact earlier.trans_le (spec.2 l))
  unfold ShortReplayState.step at stepEq
  cases current : state.primes with
  | nil => simp [current] at stepEq
  | cons p rest =>
    obtain ⟨prime, unused, least, restPool⟩ := (current ▸ pool).take
    have leastBuild : ∀ q : ℕ, q.Prime → q ∉ build n → p ≤ q := by
      simpa only [history] using least
    have primeEligible : Eligible (build n) p := unused_prime_eligible prime (history ▸ unused)
    simp only [current] at stepEq
    change (if m < n ∧ m < p then _ else _) = some (taken, next) at stepEq
    split at stepEq
    · rename_i smaller
      rw [← current] at stepEq
      have positive : 0 < m := lane.positive_value i
      have fits : m ≤ limit := (smaller.1.trans time).le
      have inside : i < 2 ^ depth := ResidueLane.inside_of_value_le (fits.trans cap)
      have unusedShort : m ∉ shortHistory limit state.history := by
        have h : state.queues.headIndex depth (shortHistory limit state.history).length last lane < 2 ^ depth := by
          rw [clock, ← head]
          exact inside
        simpa only [clock, ← head, m] using valid.unused (clock.symm ▸ time) lane h
      have two : 2 ≤ m := by
        by_contra! h
        have one : m = 1 := by omega
        exact unusedShort (one.symm ▸ (history.symm ▸ shortHistory_one (limit := limit) started))
      have factors := factorSpec m positive fits
      split at stepEq
      · rename_i ready
        cases stepEq
        have eligible : Eligible (build n) m := by
          rw [← history, ← eligible_shortHistory two fits large]
          apply eligible_of_no_blocker lastValid factors positive unusedShort
          rw [clock]
          exact candidateBlocker_none ready
        have composite : ¬ m.Prime := by
          intro h
          exact (not_le_of_gt smaller.2) (leastBuild m h eligible.2.1)
        have actual : build (n + 1) = m :: state.history := by
          rw [history]
          exact build_succ_of_small_composites started leastBuild eligible smaller.2.le
            (fun _ small earlier short _ => belowHeads small short earlier)
        exact take_sound initialSound cap positive (fun h => (not_lt_of_ge fits h).elim)
          (fun _ => factors) actual (pool.marked composite)
      · rename_i q blocked
        cases stepEq
        have proof : BlockedUntil (shortHistory limit state.history) m (last q + m) := by
          apply blocked_of_candidateBlocker lastValid factors
          rw [clock]
          exact blocked
        exact ⟨history, started, valid.defer lane inside unusedShort proof, lastValid, pool, large⟩
    · rename_i later
      cases stepEq
      have actual : build (n + 1) = p :: state.history := by
        rw [history]
        apply build_succ_of_small_composites started leastBuild primeEligible le_rfl
        intro k small earlier short _
        apply belowHeads small short
        omega
      exact take_sound initialSound cap prime.pos (fun _ => prime)
        (fun h => factorSpec _ prime.pos h) actual restPool


def ShortReplayState.run (depth limit : ℕ) (factor : ℕ → List ℕ) :
    ℕ → ℕ → ShortReplayState → ℕ × ShortReplayState
  | 0, n, state => (n, state)
  | fuel + 1, n, state =>
    if n < limit then
      match state.step depth limit n factor with
      | none => (n, state)
      | some (taken, next) => run depth limit factor fuel (if taken then n + 1 else n) next
    else (n, state)

theorem ShortReplayState.run_sound {depth limit bound : ℕ} {factor : ℕ → List ℕ}
    (cap : limit ≤ 2 ^ (depth + 1)) (factorSpec : ∀ m, 0 < m → m ≤ limit → Factors m (factor m))
    (fuel n : ℕ) (state : ShortReplayState) (sound : state.Sound depth limit bound n) :
    let result := state.run depth limit factor fuel n
    result.2.Sound depth limit bound result.1 := by
  induction fuel generalizing state n with
  | zero => exact sound
  | succ fuel ih =>
    simp only [run]
    split
    · rename_i ht
      split
      · exact sound
      · exact ih _ _ (step_sound sound cap ht factorSpec (by assumption))
    · exact sound


def ShortReplayState.initial (depth limit : ℕ) (primes : List ℕ) : ShortReplayState :=
  ⟨[1], LaneTrees.initial.set .coprimeToSix ((DeadlineTree.uniform 0).set depth 0 limit),
    .uniform 0, primes⟩

theorem ShortReplayState.initial_sound {depth limit bound : ℕ} {primes : List ℕ}
    (positive : 0 < limit) (pool : PrimePool bound [] primes) : (initial depth limit primes).Sound depth limit bound 1 := by
  have eligible : Eligible (build 0) 1 := by simp [Eligible, build]
  have first := build_succ_of_least eligible (fun k lower h => by have := h.1; omega)
  have short : shortHistory limit [1] = [1] := by simp [shortHistory]
  refine ⟨first.symm, by decide, ?_, ?_, pool.marked (by decide), ?_⟩
  · have take := (LaneValid.initial depth limit).take .coprimeToSix (i := 0) (by positivity)
    simpa only [initial, LaneTrees.initial, LaneTrees.get, ResidueLane.value,
      Nat.mul_zero, Nat.zero_mod, Nat.zero_add, short] using take
  · have zero := (A381616Certificate.initial_sound (depth + 1) limit).2.2
    have extended := (lastFactors_cons zero 1).congr_prime
      (b := lastAt (depth + 1) (.uniform 0)) (fun p hp => by
        simp [hp.not_dvd_one, ReplayState.initial])
    simpa only [initial, short, ReplayState.initial] using extended
  · intro a ha above
    have eq : a = 1 := by simpa [initial] using ha
    subst a
    omega


theorem verifyPrefix_remaining {bound : ℕ} {terms primes rest : List ℕ}
    {marks remaining : List (ℕ × ℕ)}
    (pool : PrimePool bound [] primes)
    (ordered : marks.Pairwise (fun a b => a.1 < b.1))
    (positive : ∀ entry ∈ marks, 0 < entry.1)
    (checked : verifyPrefix 0 terms marks primes = some (remaining, rest)) :
    PrimePool bound terms.reverse rest := by
  have cursor : MarkCursor (fun i => marks.lookup i) 0 marks :=
    ⟨ordered, positive, fun _ _ => rfl⟩
  simpa using (verifyPrefix_sound .empty pool cursor checked).2.1

def HistoryIndex.usedShort (depth limit : ℕ) (index : HistoryIndex) (m : ℕ) : Bool :=
  m == 1 || (decide (2 ≤ m ∧ m ≤ limit) && index.contains depth m)

theorem ShortReplayState.sound_of_saved_short {depth limit bound n : ℕ} {state : ShortReplayState}
    {index : HistoryIndex}
    (correct : state.history = build n) (started : 0 < n)
    (cap : limit ≤ 2 ^ (depth + 1))
    (positive : ∀ a ∈ state.history, 0 < a)
    (large : ∀ a ∈ state.history, limit < a → a.Prime)
    (pool : PrimePool bound state.history state.primes)
    (indexEq : shortHistoryIndex (depth + 1) limit state.history = index)
    (lastEq : state.lastPositions = index.lastPositions)
    (guards : ∀ lane, (state.queues.get lane).checkLeaves
      (fun i d => checkSavedDeadline (shortHistory limit state.history).length
        (index.usedShort (depth + 1) limit) (lastAt (depth + 1) state.lastPositions)
        Nat.primeFactorsList (lane.value i) d) depth 0 = true)
    (usedGuard : savedQueuesProtected depth limit (shortHistory limit state.history) state.queues = true) :
    state.Sound depth limit bound n := by
  have indexSound := shortHistoryIndex_sound cap positive
  rw [indexEq] at indexSound
  obtain ⟨_, lastValid, usedValid⟩ := indexSound
  have indexed : LastFactors (shortHistory limit state.history) (lastAt (depth + 1) state.lastPositions) :=
    lastEq.symm ▸ lastValid
  have used : ∀ m, index.usedShort (depth + 1) limit m = true → m ∈ shortHistory limit state.history := by
    intro m marked
    simp only [HistoryIndex.usedShort, Bool.or_eq_true, beq_iff_eq,
      Bool.and_eq_true, decide_eq_true_eq] at marked
    rcases marked with rfl | ⟨small, stored⟩
    · exact correct.symm ▸ shortHistory_one started
    · exact List.mem_map.mpr ⟨m, (usedValid m small.1 small.2).mp stored, if_neg (not_lt_of_ge small.2)⟩
  exact ⟨correct, started, LaneValid.of_saved used indexed (fun _ => factors_primeFactorsList)
    guards usedGuard, indexed, pool, large⟩

def ComputedShortCheckpoint (depth limit fuel : ℕ) (prior : ℕ × ShortReplayState) :=
  { next : ℕ × ShortReplayState //
      prior.2.run depth limit Nat.primeFactorsList fuel prior.1 = next }

theorem ComputedShortCheckpoint.sound {depth limit fuel bound : ℕ} {prior : ℕ × ShortReplayState}
    (checked : ComputedShortCheckpoint depth limit fuel prior)
    (cap : limit ≤ 2 ^ (depth + 1)) (sound : prior.2.Sound depth limit bound prior.1) :
    checked.val.2.Sound depth limit bound checked.val.1 := by
  have result := ShortReplayState.run_sound cap (fun _ positive _ => factors_primeFactorsList positive)
    fuel prior.1 prior.2 sound
  change (prior.2.run depth limit Nat.primeFactorsList fuel prior.1).2.Sound depth limit bound
    (prior.2.run depth limit Nat.primeFactorsList fuel prior.1).1 at result
  rw [checked.property] at result
  exact result

end A381616Certificate
namespace A381616Certificate

namespace Packed

private def sextet (c : Char) : Option ℕ :=
  let n := c.toNat
  if 65 ≤ n ∧ n ≤ 90 then some (n - 65)
  else if 97 ≤ n ∧ n ≤ 122 then some (n - 97 + 26)
  else if 48 ≤ n ∧ n ≤ 57 then some (n - 48 + 52)
  else if c = '+' then some 62
  else if c = '/' then some 63
  else none

private def base64Groups : List Char → List ℕ → Option (List ℕ)
  | [], bytes => some bytes.reverse
  | a :: b :: c :: d :: rest, bytes => do
    let x ← sextet a
    let y ← sextet b
    let first := x * 4 + y / 16
    if c = '=' then
      if d = '=' && rest.isEmpty && y % 16 == 0 then some (first :: bytes).reverse
      else none
    else
      let z ← sextet c
      let second := y % 16 * 16 + z / 4
      if d = '=' then
        if rest.isEmpty && z % 4 == 0 then some (second :: first :: bytes).reverse
        else none
      else
        let w ← sextet d
        let third := z % 4 * 64 + w
        base64Groups rest (third :: second :: first :: bytes)
  | _, _ => none

def base64 (s : String) : Option (List ℕ) :=
  base64Groups s.toList []

private inductive WordTrie where
  | empty
  | value (word : ℕ)
  | branch (left right : WordTrie)

private def WordTrie.put : ℕ → WordTrie → ℕ → ℕ → WordTrie
  | 0, _, _, word => .value word
  | depth + 1, tree, index, word =>
    let (left, right) := match tree with
      | .branch left right => (left, right)
      | _ => (.empty, .empty)
    if index % 2 == 0 then .branch (left.put depth (index / 2) word) right
    else .branch left (right.put depth (index / 2) word)

private def WordTrie.read : WordTrie → ℕ → ℕ
  | .empty, _ => 0
  | .value word, _ => word
  | .branch left right, index =>
    if index % 2 == 0 then left.read (index / 2) else right.read (index / 2)

/-- Finished 64-byte words in the trie, plus the partially written word. -/
private structure Buffer where
  size : ℕ := 0
  trie : WordTrie := .empty
  word : ℕ := 0
  reversed : List ℕ := []

private def Buffer.push (out : Buffer) (depth byte : ℕ) : Buffer :=
  let word := out.word * 256 + byte
  if out.size % 64 == 63 then
    ⟨out.size + 1, out.trie.put depth (out.size / 64) word, 0, byte :: out.reversed⟩
  else
    ⟨out.size + 1, out.trie, word, byte :: out.reversed⟩

private def Buffer.read (out : Buffer) (index : ℕ) : ℕ :=
  if index / 64 == out.size / 64 then
    out.word / (256 ^ (out.size % 64 - 1 - index % 64)) % 256
  else
    out.trie.read (index / 64) / (256 ^ (63 - index % 64)) % 256

private def literals (depth : ℕ) : ℕ → List ℕ → Buffer → Option (List ℕ × Buffer)
  | 0, input, out => some (input, out)
  | n + 1, byte :: input, out => literals depth n input (out.push depth byte)
  | _ + 1, [], _ => none

private def backwardCopy (depth distance : ℕ) : ℕ → Buffer → Buffer
  | 0, out => out
  | n + 1, out =>
    let byte := out.read (out.size - distance)
    backwardCopy depth distance n (out.push depth byte)

private def inflateSteps (depth : ℕ) : ℕ → List ℕ → Buffer → Option (List ℕ)
  | _, [], out => some out.reversed.reverse
  | 0, _ :: _, _ => none
  | fuel + 1, op :: input, out => do
    if op < 128 then
      if op == 0 then none
      else
        let (remaining, out) ← literals depth op input out
        inflateSteps depth fuel remaining out
    else
      match input with
      | lo :: hi :: remaining =>
        let distance := lo + 256 * hi
        if distance == 0 || out.size < distance then none
        else
          let out := backwardCopy depth distance (op - 128 + 4) out
          inflateSteps depth fuel remaining out
      | _ => none

def decode (s : String) : Option (List ℕ) := do
  let bytes ← base64 s
  let depth := Nat.log2 (bytes.length * 131 / 64) + 1
  inflateSteps depth bytes.length bytes {}

/-- The patch format needs at most three bytes per natural. -/
private def varintFrom (place : ℕ) : ℕ → List ℕ → Option (ℕ × List ℕ)
  | fuel + 1, byte :: rest =>
    if byte < 128 then some (byte * place, rest)
    else do
      let (tail, remaining) ← varintFrom (128 * place) fuel rest
      pure (byte % 128 * place + tail, remaining)
  | _, _ => none

private def varint := varintFrom 1 3

private def prependTerms : ℕ → List ℕ → List ℕ → Option (List ℕ × List ℕ)
  | 0, bytes, history => some (history, bytes)
  | n + 1, bytes, history => do
    let (value, rest) ← varint bytes
    prependTerms n rest (value :: history)

private def applyPoints (depth : ℕ) (valueAt : ℕ → ℕ → ℕ) :
    ℕ → ℕ → List ℕ → List ℕ → DeadlineTree → Option (DeadlineTree × List ℕ × List ℕ)
  | 0, _, keys, values, tree => some (tree, keys, values)
  | n + 1, base, keys, values, tree => do
    let (gap, keys) ← varint keys
    let (value, values) ← varint values
    let index := base + gap
    if index < 2 ^ depth then
      applyPoints depth valueAt n (index + 1) keys values
        (tree.set depth index (valueAt index value))
    else none

structure Cursor where
  history : List ℕ
  deadlineKeys : List ℕ
  deadlineValues : List ℕ
  lastKeys : List ℕ
  lastValues : List ℕ

def Cursor.decode (history deadlineKeys deadlineValues lastKeys lastValues : String) :
    Option Cursor := do
  pure ⟨← Packed.decode history, ← Packed.decode deadlineKeys, ← Packed.decode deadlineValues,
    ← Packed.decode lastKeys, ← Packed.decode lastValues⟩

def Cursor.apply (depth limit tick : ℕ) (state : ReplayState) (cursor : Cursor) :
    Option ((ℕ × ReplayState) × Cursor) := do
  let (termCount, terms) ← varint cursor.history
  let (history, terms) ← prependTerms termCount terms state.history
  let (deadlineCount, deadlineKeys) ← varint cursor.deadlineKeys
  let (deadlines, deadlineKeys, deadlineValues) ←
    applyPoints depth (fun index value => if value == 0 then limit else index + value)
      deadlineCount 0 deadlineKeys cursor.deadlineValues state.deadlines
  let (lastCount, lastKeys) ← varint cursor.lastKeys
  let (lastPositions, lastKeys, lastValues) ←
    applyPoints depth (fun _ value => tick + value)
      lastCount 0 lastKeys cursor.lastValues state.lastPositions
  pure ((tick + termCount, ⟨history, deadlines, lastPositions⟩),
    ⟨terms, deadlineKeys, deadlineValues, lastKeys, lastValues⟩)

/-- A patch is usable only if the independent verified runner agrees with its state. -/
def Cursor.check (depth limit fuel tick : ℕ) (state : ReplayState) (cursor : Cursor) : Bool :=
  match cursor.apply depth limit tick state with
  | none => false
  | some (result, _) => decide (state.run depth limit Nat.primeFactorsList fuel tick = result)

theorem Cursor.apply_sound {depth limit fuel tick nextTick : ℕ} {state next : ReplayState}
    {cursor rest : Cursor} (sound : state.Sound depth limit tick)
    (applied : cursor.apply depth limit tick state = some ((nextTick, next), rest))
    (checked : cursor.check depth limit fuel tick state = true) :
    next.Sound depth limit nextTick := by
  simp only [Cursor.check, applied, decide_eq_true_eq] at checked
  exact ReplayState.checkpoint (fun _ hm _ => factors_primeFactorsList hm) sound checked

end Packed

end A381616Certificate

namespace A381616Certificate

inductive SnapshotBlock where
  | absolute (depth packed : ℕ)
  | bounded (depth packed offset limit digitRadix : ℕ)

def SnapshotBlock.decode : SnapshotBlock → DeadlineTree
  | .absolute depth packed => DeadlineTree.snapshotBlock depth packed
  | .bounded depth packed offset limit digitRadix =>
    DeadlineTree.boundedSnapshotBlock depth packed offset limit digitRadix

/-- A saved subtree stays encoded until an operation needs its interior. -/
inductive PackedDeadlineTree where
  | plain (tree : DeadlineTree)
  | split (least : ℕ) (left right : PackedDeadlineTree)
  | block (encoded : SnapshotBlock) (least : ℕ) (minimum : encoded.decode.least = least)

namespace PackedDeadlineTree

def expand : PackedDeadlineTree → DeadlineTree
  | .plain tree => tree
  | .split minimum left right => .split minimum left.expand right.expand
  | .block encoded _ _ => encoded.decode

def least : PackedDeadlineTree → ℕ
  | .plain tree => tree.least
  | .split minimum _ _ => minimum
  | .block _ minimum _ => minimum

theorem least_expand (tree : PackedDeadlineTree) : tree.least = tree.expand.least := by
  cases tree with
  | plain => rfl
  | split => rfl
  | block _ _ minimum => exact minimum.symm

def lookup : ℕ → PackedDeadlineTree → ℕ → ℕ
  | depth, .plain tree, i => tree.lookup depth i
  | depth, .block encoded _ _, i => encoded.decode.lookup depth i
  | 0, .split minimum _ _, _ => minimum
  | depth + 1, .split _ left right, i =>
    if i < 2 ^ depth then left.lookup depth i else right.lookup depth (i - 2 ^ depth)

def first : ℕ → PackedDeadlineTree → ℕ → ℕ
  | depth, .plain tree, time => tree.first depth time
  | depth, .block encoded _ _, time => encoded.decode.first depth time
  | 0, .split minimum _ _, time => if minimum ≤ time then 0 else 1
  | depth + 1, .split _ left right, time =>
    if left.least ≤ time then left.first depth time else 2 ^ depth + right.first depth time

private def join (left right : PackedDeadlineTree) : PackedDeadlineTree :=
  .split (min left.least right.least) left right

def set : ℕ → PackedDeadlineTree → ℕ → ℕ → PackedDeadlineTree
  | depth, .plain tree, i, due => .plain (tree.set depth i due)
  | depth, .block encoded _ _, i, due =>
    .plain (encoded.decode.set depth i due)
  | 0, .split _ _ _, _, due => .plain (.uniform due)
  | depth + 1, .split _ left right, i, due =>
    if i < 2 ^ depth then join (left.set depth i due) right
    else join left (right.set depth (i - 2 ^ depth) due)

theorem lookup_expand (depth : ℕ) (tree : PackedDeadlineTree) (i : ℕ) :
    tree.lookup depth i = tree.expand.lookup depth i := by
  induction depth generalizing tree i with
  | zero => cases tree <;> rfl
  | succ depth ih =>
    cases tree with
    | plain => rfl
    | block => rfl
    | split => simp only [lookup, expand, DeadlineTree.lookup, ih]

theorem first_expand (depth : ℕ) (tree : PackedDeadlineTree) (time : ℕ) :
    tree.first depth time = tree.expand.first depth time := by
  induction depth generalizing tree with
  | zero => cases tree <;> rfl
  | succ depth ih =>
    cases tree with
    | plain => rfl
    | block => rfl
    | split => simp only [first, expand, DeadlineTree.first, least_expand, ih]

private theorem join_expand (left right : PackedDeadlineTree) :
    (join left right).expand = DeadlineTree.join left.expand right.expand := by
  simp only [join, expand, DeadlineTree.join, least_expand]

theorem set_expand (depth : ℕ) (tree : PackedDeadlineTree) (i due : ℕ) :
    (tree.set depth i due).expand = tree.expand.set depth i due := by
  induction depth generalizing tree i with
  | zero => cases tree <;> rfl
  | succ depth ih =>
    cases tree with
    | plain => rfl
    | block => rfl
    | split =>
      simp only [set, expand, DeadlineTree.set, DeadlineTree.children]
      split <;> rw [join_expand, ih]

/-- Check each saved block independently, using cached minima at joins. -/
def checkLeaves (check : ℕ → ℕ → Bool) : ℕ → ℕ → PackedDeadlineTree → Bool
  | depth, start, .plain tree => tree.checkLeaves check depth start
  | depth, start, .block encoded _ _ =>
      encoded.decode.checkLeaves check depth start
  | 0, _, .split _ _ _ => false
  | depth + 1, start, .split due left right =>
      due == min left.least right.least && left.checkLeaves check depth start &&
        right.checkLeaves check depth (start + 2 ^ depth)

theorem checkLeaves_expand (check : ℕ → ℕ → Bool) (depth start : ℕ)
    (tree : PackedDeadlineTree) :
    tree.checkLeaves check depth start = tree.expand.checkLeaves check depth start := by
  induction depth generalizing tree start with
  | zero => cases tree <;> rfl
  | succ depth ih =>
    cases tree with
    | plain => rfl
    | block => rfl
    | split => simp only [checkLeaves, expand, DeadlineTree.checkLeaves, least_expand, ih]

theorem checkLeaves_split {check : ℕ → ℕ → Bool} {depth start due : ℕ}
    {left right : PackedDeadlineTree}
    (minimum : due = min left.least right.least)
    (checkedLeft : left.checkLeaves check depth start = true)
    (checkedRight : right.checkLeaves check depth (start + 2 ^ depth) = true) :
    (PackedDeadlineTree.split due left right).checkLeaves check (depth + 1) start = true := by
  simp [checkLeaves, minimum, checkedLeft, checkedRight]

end PackedDeadlineTree

end A381616Certificate

namespace A381616Certificate

def PackedDeadlineTree.lastAt (depth : ℕ) (tree : PackedDeadlineTree) (p : ℕ) : ℕ :=
  if 0 < p ∧ p ≤ 2 ^ depth then tree.lookup depth (p - 1) else 0

theorem PackedDeadlineTree.lastAt_expand (depth : ℕ) (tree : PackedDeadlineTree) :
    tree.lastAt depth = A381616Certificate.lastAt depth tree.expand := by
  funext p
  simp only [PackedDeadlineTree.lastAt, A381616Certificate.lastAt, PackedDeadlineTree.lookup_expand]

def PackedDeadlineTree.mark (depth position : ℕ) : List ℕ → PackedDeadlineTree → PackedDeadlineTree
  | [], tree => tree
  | p :: ps, tree => mark depth position ps (tree.set depth (p - 1) position)

theorem PackedDeadlineTree.mark_expand (depth position : ℕ) (ps : List ℕ) (tree : PackedDeadlineTree) :
    (tree.mark depth position ps).expand = writeFactors depth position ps tree.expand := by
  induction ps generalizing tree with
  | nil => rfl
  | cons p ps ih => simp only [mark, writeFactors, ih, set_expand]

structure PackedLaneTrees where
  evens : PackedDeadlineTree
  oddMultiples : PackedDeadlineTree
  coprime : PackedDeadlineTree

def PackedLaneTrees.expand (trees : PackedLaneTrees) : LaneTrees :=
  ⟨trees.evens.expand, trees.oddMultiples.expand, trees.coprime.expand⟩

def PackedLaneTrees.get (trees : PackedLaneTrees) : ResidueLane → PackedDeadlineTree
  | .even => trees.evens
  | .oddMultipleOfThree => trees.oddMultiples
  | .coprimeToSix => trees.coprime

theorem PackedLaneTrees.get_expand (trees : PackedLaneTrees) (lane : ResidueLane) :
    (trees.get lane).expand = trees.expand.get lane := by
  cases lane <;> rfl

def PackedLaneTrees.set (trees : PackedLaneTrees) (lane : ResidueLane) (tree : PackedDeadlineTree) :
    PackedLaneTrees :=
  match lane with
  | .even => { trees with evens := tree }
  | .oddMultipleOfThree => { trees with oddMultiples := tree }
  | .coprimeToSix => { trees with coprime := tree }

theorem PackedLaneTrees.set_expand (trees : PackedLaneTrees) (lane : ResidueLane)
    (tree : PackedDeadlineTree) :
    (trees.set lane tree).expand = trees.expand.set lane tree.expand := by
  cases lane <;> rfl

def PackedLaneTrees.headIndex (trees : PackedLaneTrees) (depth time : ℕ) (last : ℕ → ℕ)
    (lane : ResidueLane) : ℕ :=
  let first := (trees.get lane).first depth time
  let pos := lane.lastPosition last
  if first < 2 ^ depth ∧ (pos = 0 ∨ pos + lane.value first ≤ time)
    then first
    else 2 ^ depth

theorem PackedLaneTrees.headIndex_expand (trees : PackedLaneTrees) (depth time : ℕ)
    (last : ℕ → ℕ) :
    trees.headIndex depth time last = trees.expand.headIndex depth time last := by
  funext lane
  simp only [headIndex, LaneTrees.headIndex, laneFirst, PackedDeadlineTree.first_expand, get_expand]

structure PackedLaneState where
  history : List ℕ
  queues : PackedLaneTrees
  lastPositions : PackedDeadlineTree

def PackedLaneState.expand (state : PackedLaneState) : LaneReplayState :=
  ⟨state.history, state.queues.expand, state.lastPositions.expand⟩

def PackedLaneState.step (depth limit : ℕ) (factor : ℕ → List ℕ) (time : ℕ)
    (state : PackedLaneState) : Option (Bool × PackedLaneState) :=
  let last := state.lastPositions.lastAt (depth + 1)
  let chosen := chooseLane (state.queues.headIndex depth time last)
  let lane := chosen.1
  let i := chosen.2
  let m := lane.value i
  if i < 2 ^ depth ∧ m ≤ 2 ^ (depth + 1) then
    let tree := state.queues.get lane
    match candidateBlocker last time m factor with
    | some p =>
      some (false, { state with queues := state.queues.set lane (tree.set depth i (last p + m)) })
    | none =>
      some (true, ⟨m :: state.history, state.queues.set lane (tree.set depth i limit),
        state.lastPositions.mark (depth + 1) (time + 1) (factor m)⟩)
  else none

theorem PackedLaneState.step_expand (depth limit : ℕ) (factor : ℕ → List ℕ) (time : ℕ)
    (state : PackedLaneState) :
    (state.step depth limit factor time).map (fun (taken, next) => (taken, next.expand)) =
      state.expand.step depth limit factor time := by
  unfold step LaneReplayState.step
  dsimp only [expand, LaneTrees.pick]
  simp only [PackedDeadlineTree.lastAt_expand, PackedLaneTrees.headIndex_expand]
  split
  · split
    · simp [PackedLaneTrees.set_expand, PackedDeadlineTree.set_expand, PackedLaneTrees.get_expand]
    · simp [PackedLaneTrees.set_expand, PackedDeadlineTree.set_expand,
        PackedLaneTrees.get_expand, PackedDeadlineTree.mark_expand]
  · rfl

def PackedLaneState.run (depth limit : ℕ) (factor : ℕ → List ℕ) :
    ℕ → ℕ → PackedLaneState → ℕ × PackedLaneState
  | 0, n, state => (n, state)
  | fuel + 1, n, state =>
    if n < limit then
      match state.step depth limit factor n with
      | none => (n, state)
      | some (taken, next) => run depth limit factor fuel (if taken then n + 1 else n) next
    else (n, state)

theorem PackedLaneState.run_expand (depth limit : ℕ) (factor : ℕ → List ℕ) (fuel n : ℕ)
    (state : PackedLaneState) :
    let result := state.run depth limit factor fuel n
    (result.1, result.2.expand) = state.expand.run depth limit factor fuel n := by
  induction fuel generalizing state n with
  | zero => rfl
  | succ fuel ih =>
    simp only [run, LaneReplayState.run]
    split
    · rw [← step_expand]
      cases state.step depth limit factor n with
      | none => rfl
      | some pair =>
        obtain ⟨taken, next⟩ := pair
        exact ih _ _
    · rfl

def ComputedPackedCheckpoint (depth limit fuel : ℕ) (prior : ℕ × PackedLaneState) :=
  { next : ℕ × PackedLaneState //
    prior.2.run depth limit Nat.primeFactorsList fuel prior.1 = next }

theorem ComputedPackedCheckpoint.sound {depth limit fuel : ℕ} {prior : ℕ × PackedLaneState}
    (checked : ComputedPackedCheckpoint depth limit fuel prior)
    (sound : prior.2.expand.Sound depth limit prior.1) :
    checked.val.2.expand.Sound depth limit checked.val.1 := by
  have refines := PackedLaneState.run_expand depth limit Nat.primeFactorsList fuel prior.1 prior.2
  have runs := LaneReplayState.run_sound (fun _ hm _ => factors_primeFactorsList hm)
    fuel prior.1 prior.2.expand sound
  rw [← refines, checked.property] at runs
  exact runs

end A381616Certificate

namespace A381616Certificate

structure PackedShortReplayState where
  added : List ℕ
  queues : PackedLaneTrees
  lastPositions : PackedDeadlineTree
  primes : List ℕ

def PackedShortReplayState.expand (state : PackedShortReplayState) (base : List ℕ) : ShortReplayState :=
  ⟨state.added ++ base, state.queues.expand, state.lastPositions.expand, state.primes⟩

def PackedShortReplayState.take (depth limit n m : ℕ) (factor : ℕ → List ℕ)
    (state : PackedShortReplayState) (primes : List ℕ) : PackedShortReplayState :=
  if m ≤ limit then
    let lane := ResidueLane.ofCandidate m
    let i := lane.index m
    ⟨m :: state.added, state.queues.set lane ((state.queues.get lane).set depth i limit),
      state.lastPositions.mark (depth + 1) (n + 1) (factor m), primes⟩
  else { state with added := m :: state.added, primes := primes }

theorem PackedShortReplayState.take_expand (depth limit n m : ℕ) (factor : ℕ → List ℕ)
    (state : PackedShortReplayState) (primes base : List ℕ) :
    (state.take depth limit n m factor primes).expand base =
      (state.expand base).take depth limit n m factor primes := by
  unfold take ShortReplayState.take
  split
  · simp [expand, PackedLaneTrees.set_expand, PackedLaneTrees.get_expand,
      PackedDeadlineTree.set_expand, PackedDeadlineTree.mark_expand]
  · rfl

def PackedShortReplayState.step (depth limit n : ℕ) (factor : ℕ → List ℕ)
    (state : PackedShortReplayState) : Option (Bool × PackedShortReplayState) :=
  match state.primes with
  | [] => none
  | p :: rest =>
    let last := state.lastPositions.lastAt (depth + 1)
    let choice := chooseLane (state.queues.headIndex depth n last)
    let lane := choice.1
    let i := choice.2
    let m := lane.value i
    if m < n ∧ m < p then
      match candidateBlocker last n m factor with
      | none => some (true, state.take depth limit n m factor state.primes)
      | some q =>
        let updated := (state.queues.get lane).set depth i (last q + m)
        some (false, { state with queues := state.queues.set lane updated })
    else some (true, state.take depth limit n p factor rest)

theorem PackedShortReplayState.step_expand (depth limit n : ℕ) (factor : ℕ → List ℕ)
    (state : PackedShortReplayState) (base : List ℕ) :
    (state.step depth limit n factor).map (fun (taken, next) => (taken, next.expand base)) =
      (state.expand base).step depth limit n factor := by
  have primes_eq : (state.expand base).primes = state.primes := rfl
  have queues_eq : (state.expand base).queues = state.queues.expand := rfl
  have last_eq : (state.expand base).lastPositions = state.lastPositions.expand := rfl
  unfold step ShortReplayState.step
  simp only [primes_eq, queues_eq, last_eq, LaneTrees.pick, PackedDeadlineTree.lastAt_expand,
    PackedLaneTrees.headIndex_expand]
  cases current : state.primes with
  | nil => rfl
  | cons p rest =>
    simp only [current]
    split
    · split
      · simp only [Option.map_some, take_expand]
      · simp [expand, PackedLaneTrees.set_expand, PackedLaneTrees.get_expand,
          PackedDeadlineTree.set_expand, current]
    · simp only [Option.map_some, take_expand]

def PackedShortReplayState.run (depth limit : ℕ) (factor : ℕ → List ℕ) :
    ℕ → ℕ → PackedShortReplayState → ℕ × PackedShortReplayState
  | 0, n, state => (n, state)
  | fuel + 1, n, state =>
    if n < limit then
      match state.step depth limit n factor with
      | none => (n, state)
      | some (taken, next) => run depth limit factor fuel (if taken then n + 1 else n) next
    else (n, state)

theorem PackedShortReplayState.run_expand (depth limit : ℕ) (factor : ℕ → List ℕ) (fuel n : ℕ)
    (state : PackedShortReplayState) (base : List ℕ) :
    let result := state.run depth limit factor fuel n
    (result.1, result.2.expand base) = (state.expand base).run depth limit factor fuel n := by
  induction fuel generalizing state n with
  | zero => rfl
  | succ fuel ih =>
    simp only [run, ShortReplayState.run]
    split
    · rw [← step_expand]
      cases state.step depth limit n factor with
      | none => rfl
      | some pair =>
        obtain ⟨taken, next⟩ := pair
        exact ih _ _
    · rfl

def ComputedPackedShortCheckpoint (depth limit fuel : ℕ) (prior : ℕ × PackedShortReplayState) :=
  { next : ℕ × PackedShortReplayState //
      prior.2.run depth limit Nat.primeFactorsList fuel prior.1 = next }

theorem ComputedPackedShortCheckpoint.sound {depth limit fuel bound : ℕ}
    {prior : ℕ × PackedShortReplayState}
    (checked : ComputedPackedShortCheckpoint depth limit fuel prior)
    (cap : limit ≤ 2 ^ (depth + 1))
    {base : List ℕ}
    (sound : (prior.2.expand base).Sound depth limit bound prior.1) :
    (checked.val.2.expand base).Sound depth limit bound checked.val.1 := by
  have refines := PackedShortReplayState.run_expand depth limit Nat.primeFactorsList fuel prior.1 prior.2 base
  have result := ShortReplayState.run_sound cap (fun _ positive _ => factors_primeFactorsList positive)
    fuel prior.1 (prior.2.expand base) sound
  rw [← refines, checked.property] at result
  exact result

end A381616Certificate

open A381616Certificate
def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359]
theorem smallPrimesEq : smallPrimes = initialPrimes 359 := by decide +kernel
theorem smallPrimesComplete (p : ℕ) : p ∈ smallPrimes ↔ p.Prime ∧ p ≤ 359 := by
  rw [smallPrimesEq]
  simpa using (initialPrimes_spec 359).2 p

def primeValues0 : List ℕ := unpackPrimeGaps 32 172 0 0x1188c320c6238c62214825082238822394220942629c4410c8218c85214831182318825304431846328c231946909862208861044418861284a41106218c83104a33882239422184631942310446304412846310c6128462388220888310c22184631044308c41104410822
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck0 : primeSegment smallPrimes 0 1024 = primeValues0 := by
  decide +kernel

def primeValues1 : List ℕ := unpackPrimeGaps 64 137 1024 0xa08a18810210620658240248618c28210210639020c28c08419218618828230a08460210650a18218408610e10810818418c20c30610210228c18210818408438a48818688608c10210608610248a306086184308186288282586188186102112182282286087
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck1 : primeSegment smallPrimes 1024 1024 = primeValues1 := by
  decide +kernel

def primeValues2 : List ℕ := unpackPrimeGaps 32 130 2048 0xcc411c44285c118c47314831948910c8311d0110c2629c44284a308883104431904129cc22202658c23110a96886430c4718cc310c2219c621846b098431904141041410626248508861404c5088261945
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck2 : primeSegment smallPrimes 2048 1024 = primeValues2 := by
  decide +kernel

def primeValues3 : List ℕ := unpackPrimeGaps 32 125 3072 0x261a06158c23188265a84608c411892411ca111ca148c472846b18c8520867104c818c8310ce5094c128c23104a33116110444428680a0250984608c4318c2e3044159044198433044d404aa1887
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck3 : primeSegment smallPrimes 3072 1024 = primeValues3 := by
  decide +kernel

def primeValues4 : List ℕ := unpackPrimeGaps 32 121 4096 0x63184c312486404a1188633882519062098a33986579c4608c411308910c293186518c231050918c881982c104433942918c43484c61a4a3214257906509423284a1284656242238c414183
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck4 : primeSegment smallPrimes 4096 1024 = primeValues4 := by
  decide +kernel

def primeValues5 : List ℕ := unpackPrimeGaps 64 116 5120 0x28228830a08a18638610621211419c38c11419008a08610608610c18818628811e18211418a20418e28210210609080a20418668418230409210219618210630210620618678438a38619008631810211230828810e19b
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck5 : primeSegment smallPrimes 5120 1024 = primeValues5 := by
  decide +kernel

def primeValues6 : List ℕ := unpackPrimeGaps 32 115 6144 0x22c2330d8531c4620cc21906310c250bc62220c118d041044a284a14058239461284a3304684988910c232844923ca41242b1b08518c611946418c65098a308c65490432082c2987
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck6 : primeSegment smallPrimes 6144 1024 = primeValues6 := by
  decide +kernel

def primeValues7 : List ℕ := unpackPrimeGaps 32 112 7168 0x62086760c65208233146758c287982610c861a44110ce630c6c13c2231c43388821904a1892711823188c12846220c6521423124234a06962428094c129de310c85184471949
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck7 : primeSegment smallPrimes 7168 1024 = primeValues7 := by
  decide +kernel

def primeValues8 : List ℕ := unpackPrimeGaps 64 114 8192 0x18430620c10638419218c60828608c40210609c08630a20419e19410230a08628230450448818610630618818420420640630210e28240829410228620c88638430218478228818a60c18e10210e106506102282291
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck8 : primeSegment smallPrimes 8192 1024 = primeValues8 := by
  decide +kernel

def primeValues9 : List ℕ := unpackPrimeGaps 64 112 9216 0x31230420610828219620418230a08658270288648828219018e10c30218c18430620c10630248610630258828240c18c08610630e90420630a38630618409608408a08628618e19618210e10848a08451008c185
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck9 : primeSegment smallPrimes 9216 1024 = primeValues9 := by
  decide +kernel

def primeValues10 : List ℕ := unpackPrimeGaps 64 108 10240 0x10620469050408a08a48c08450610c08a08a51828620640828270630219018218628680a20a48e18418c09211410618c20438618421621c09030230a38408450409c21630e18408a20a08c402108186103
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck10 : primeSegment smallPrimes 10240 1024 = primeValues10 := by
  decide +kernel

def primeValues11 : List ℕ := unpackPrimeGaps 64 107 11264 0x420628228231020688210819818408611809618211a11418a08a18c08618438618a50460608418818630610288c30240228811460c11410621c09621018608630450418e30c18a39009620418c308189
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck11 : primeSegment smallPrimes 11264 1024 = primeValues11 := by
  decide +kernel

def primeValues12 : List ℕ := unpackPrimeGaps 64 111 12288 0xc19820a20c28278418620420450630610678e18611808409210618818c48408610818490c30608c28829218e11220a18848c18618448608a30618840618230a18818610819018e10c20420a30211a10e196301
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck12 : primeSegment smallPrimes 12288 1024 = primeValues12 := by
  decide +kernel

def primeValues13 : List ℕ := unpackPrimeGaps 64 101 13312 0x409228c78219638a50438610691410228e19211208a09e11e08a20610248408439228258828848408658608a08c10210608a51018819018e28e40e28e30a20618629410630240e702184381
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck13 : primeSegment smallPrimes 13312 1024 = primeValues13 := by
  decide +kernel

def primeValues14 : List ℕ := unpackPrimeGaps 32 113 14336 0xa90946321425184624906548c67318a1194e3290623116713ce6188851b4622142821843220e22088318c4320c4741cc238c411b82e0886118c4741ca9304a3208821982958c5
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck14 : primeSegment smallPrimes 14336 1024 = primeValues14 := by
  decide +kernel

def primeValues15 : List ℕ := unpackPrimeGaps 64 106 15360 0x30608c286392706384482186604084a8231020618438408408461a18a48231638418618c08611290620618610e18630a084084b0420418c08408c28c19208c28828e40e11418628810c38c288184301
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck15 : primeSegment smallPrimes 15360 1024 = primeValues15 := by
  decide +kernel

def primeValues16 : List ℕ := unpackPrimeGaps 64 102 16384 0x20408419220a2061844860a248858210c08640858e18a20641818620408629218609050618419208c18421c30218c61810c18c68418248c10609008c30478618819229a18611808438618419b
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck16 : primeSegment smallPrimes 16384 1024 = primeValues16 := by
  decide +kernel

def primeValues17 : List ℕ := unpackPrimeGaps 32 108 17408 0x73092411cc640443305261052218c66214ca1942218564320250882e604621982928c2508cc5498c12a9011acc129103604c50bc472850118926514c308c63124663049
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck17 : primeSegment smallPrimes 17408 1024 = primeValues17 := by
  decide +kernel

def primeValues18 : List ℕ := unpackPrimeGaps 64 95 18432 0x620408408438c106086a0e28831018828c18c18211809219009288608611238648421618e31c08408c78a52418418e40818c30630a30829851818478c09008438a314106204181
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck18 : primeSegment smallPrimes 18432 1024 = primeValues18 := by
  decide +kernel

def primeValues19 : List ℕ := unpackPrimeGaps 64 107 19456 0x288229410818450a08418620611a29220c40231248610c30210e18610618c48830448608a38408c18a08c30a20658258620a09618c21038418230c28828228653418638618c18a08a606306186086181
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck19 : primeSegment smallPrimes 19456 1024 = primeValues19 := by
  decide +kernel

def primeValues20 : List ℕ := unpackPrimeGaps 64 101 20480 0x41821063a238c18418810278648408478621650629208420a18620611238631618270810210229209210c20a21210228819022809240230610210c30228e31258231030678c08628c302603
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck20 : primeSegment smallPrimes 20480 1024 = primeValues20 := by
  decide +kernel

def primeValues21 : List ℕ := unpackPrimeGaps 64 104 21504 0x29208c40618860c18a30248690430810210230c4a411230210638418c09008c18610c30218438a18639048621248c28810828248438430e18a18c08a38c48a30c09e10228228228818409c18210d
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck21 : primeSegment smallPrimes 21504 1024 = primeValues21 := by
  decide +kernel

def primeValues22 : List ℕ := unpackPrimeGaps 64 101 22528 0xa08658c60e31039270231218618a38408c29261218210840621030e48c18a20408430228218418829428248640e19818a08690611410621228230610828218c292204090086a02112182283
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck22 : primeSegment smallPrimes 22528 1024 = primeValues22 := by
  decide +kernel

def primeValues23 : List ℕ := unpackPrimeGaps 64 107 23552 0x1410e18a20a48811a11208619030608c58832478420a19419008a48e10c20408418620618a30638610c18830418e70c18228618818431808420630c40618818409678228608678408438610630e102105
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck23 : primeSegment smallPrimes 23552 1024 = primeValues23 := by
  decide +kernel

def primeValues24 : List ℕ := unpackPrimeGaps 64 93 24576 0x610241410ed0218610621030249218a206112302102a0818418829e18c08628650610638a39050409260a08610e29410229231220419430a18c38439060c18818631c20c491
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck24 : primeSegment smallPrimes 24576 1024 = primeValues24 := by
  decide +kernel

def primeValues25 : List ℕ := unpackPrimeGaps 32 100 25600 0x349849698442a8a61906520c6839489110c268825098a919c631948658c22221e6310471050649043098653a06908d6908d641186441ca718ca710cc61841
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck25 : primeSegment smallPrimes 25600 1024 = primeValues25 := by
  decide +kernel

def primeValues26 : List ℕ := unpackPrimeGaps 64 98 26624 0x40e19c09e28228249618258830611208a78660879008418c18c09c38632441208430e10618240c38648619618211419228228240230a18c20c486496182186102282186102316188183
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck26 : primeSegment smallPrimes 26624 1024 = primeValues26 := by
  decide +kernel

def primeValues27 : List ℕ := unpackPrimeGaps 64 108 27648 0x18210818c10608c10618c18230a08611410e19039020611208628690278a08a206102c0a20a48248c70c08a08a18c30650421210e4062061025824082a011410620610608c18610c086102120106090505
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck27 : primeSegment smallPrimes 27648 1024 = primeValues27 := by
  decide +kernel

def primeValues28 : List ℕ := unpackPrimeGaps 32 97 28672 0xc11ac82498c32082f189a92a8a320cc509422520831a0832a524314c1194c319c651846b61c4d1882223d2640c6622c822206a10ce24986158cc4194f
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck28 : primeSegment smallPrimes 28672 1024 = primeValues28 := by
  decide +kernel

def primeValues29 : List ℕ := unpackPrimeGaps 64 93 29696 0x610620c18a30618699048210e28c20c10258249211830259419210618e58228631230818a18c21608438610618609230c49009619831418490218610c38439039c086312195
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck29 : primeSegment smallPrimes 29696 1024 = primeValues29 := by
  decide +kernel

def primeValues30 : List ℕ := unpackPrimeGaps 128 100 30720 0x18082022c30a040c20310281890a0c5020214382022c2020890101041058a040c1810c3c182080c1010a0c2021a08181042418104104011e1408506183030e0c783062c20206284860a0428302140850c1018b081418f07
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck30 : primeSegment smallPrimes 30720 1024 = primeValues30 := by
  decide +kernel

def primeValues31 : List ℕ := unpackPrimeGaps 64 98 31744 0x78210638688638c28219020610609810260418630c60230628229410608610630e10230610290418e11428c08628e40258248a18620610219609218c288286c9020a38a09e486582487
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck31 : primeSegment smallPrimes 31744 1024 = primeValues31 := by
  decide +kernel

def primeValues32 : List ℕ := unpackPrimeGaps 64 107 32768 0x1210228608a48829880610818408430228218420640e10848a18828811e38418c39218408430230628c0a860c20420a09228278619020a09210c20628e18610c08c402190182592684182702108184203
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck32 : primeSegment smallPrimes 32768 1024 = primeValues32 := by
  decide +kernel

def primeValues33 : List ℕ := unpackPrimeGaps 64 97 33792 0x1a48408a20a21228620619009248610c08688619218228230430231228849630218a38a20628210e28618219638409c30c08a18c084f8448608c59e19410620c484488186582402305
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck33 : primeSegment smallPrimes 33792 1024 = primeValues33 := by
  decide +kernel

def primeValues34 : List ℕ := unpackPrimeGaps 64 92 34816 0x8658608468c186402d06d8e18409211a18408418c09078c08a38430620c48a38c10619428230a19819478c18420c30610828608c28609812a48230a50640e186582102583
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck34 : primeSegment smallPrimes 34816 1024 = primeValues34 := by
  decide +kernel

def primeValues35 : List ℕ := unpackPrimeGaps 64 100 35840 0x28e30c40210608c18c29220430620619228621620c10c20420a30211a10e18408a192b0629428258618819020630a30c21211a28e19608a38a18661410210818a18818c48a30c09228630b
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck35 : primeSegment smallPrimes 35840 1024 = primeValues35 := by
  decide +kernel

def primeValues36 : List ℕ := unpackPrimeGaps 64 98 36864 0x20a20641208c40289e48609c18818a38c40228608418c08a20c18418810651019238c48a18211209020409e11429419008a20a31440650a68420a48218a19219a10c08610630230a187
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck36 : primeSegment smallPrimes 36864 1024 = primeValues36 := by
  decide +kernel

def primeValues37 : List ℕ := unpackPrimeGaps 64 92 37888 0x31218628c18c48c21048228818a08420640609008c29208629808610eaa808610242640651210218438430620c58218c48420618a38478678e40621c384084504186b0a201
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck37 : primeSegment smallPrimes 37888 1024 = primeValues37 := by
  decide +kernel

def primeValues38 : List ℕ := unpackPrimeGaps 64 99 38912 0x1c38418818628608a08658830a20c40620a19820421c20431a30630a50a08612628811428c38a084210092184308a8a0861022882882920844863861841882a010248469018c194282105
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck38 : primeSegment smallPrimes 38912 1024 = primeValues38 := by
  decide +kernel

def primeValues39 : List ℕ := unpackPrimeGaps 64 91 39936 0xa18660638430e10218c18418c39020420c78a084d8229230620649030228c20618430c68408491a10623618660c10649410c20628258210c306198602192114184212401
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck39 : primeSegment smallPrimes 39936 1024 = primeValues39 := by
  decide +kernel

def primeValues40 : List ℕ := unpackPrimeGaps 64 103 40960 0x230a08418639020610621030219e1086062825882a018c28810638610608618439e18448218640c30e29e08c28219818a22248c18638a08418828230610240c18228e120114184210186494301
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck40 : primeSegment smallPrimes 40960 1024 = primeValues40 := by
  decide +kernel

def primeValues41 : List ℕ := unpackPrimeGaps 64 104 41984 0x38a30620a1881960a410630228860418e19020628828608420618a48609e58c18231860a20438610210620611808418630638a30621020628261230408c30418608a31221e30628229250408438f
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck41 : primeSegment smallPrimes 41984 1024 = primeValues41 := by
  decide +kernel

def primeValues42 : List ℕ := unpackPrimeGaps 64 88 43008 0x8611418438418228829458258ed081021021121a010651620a09018e10228630211e09848c19818a390204086f0a08658830a60e40630c48849038a684302312185
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck42 : primeSegment smallPrimes 43008 1024 = primeValues42 := by
  decide +kernel

def primeValues43 : List ℕ := unpackPrimeGaps 64 95 44032 0x2819410c20418e30a21018831020450a30830409230c48a08c11a18418828211e21038618408c30610621e12070608a386e8c08610210621c38408c28831c08610828c090306309
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck43 : primeSegment smallPrimes 44032 1024 = primeValues43 := by
  decide +kernel

def primeValues44 : List ℕ := unpackPrimeGaps 64 89 45056 0xc28258680a20c1841b219218a30818408498c10618e78a18e10621229238a0923043082941862aa18638a38c41208420a08a38421210c3a418a092582184182906405
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck44 : primeSegment smallPrimes 45056 1024 = primeValues44 := by
  decide +kernel

def primeValues45 : List ℕ := unpackPrimeGaps 64 91 46080 0x670218a61412460e48c30a18858228218490230611411430418240e18418e48a09018829a30420a30638610609c31278230a48219618229820a50c10229218621e10608b
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck45 : primeSegment smallPrimes 46080 1024 = primeValues45 := by
  decide +kernel

def primeValues46 : List ℕ := unpackPrimeGaps 64 98 47104 0x8a48c1985061a410818c10819018858c30e19228228630288211410228249608438a18e28828c19428618818610681228c08a48219228231620618418829239039270c084188184207
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck46 : primeSegment smallPrimes 47104 1024 = primeValues46 := by
  decide +kernel

def primeValues47 : List ℕ := unpackPrimeGaps 64 95 48128 0x1008420658c30e18408c2863024141a848630228229808420a30608c1841920b408430c09810848448858218611a18418218a38c60408a38c48c11808c48a30c212604188406683
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck47 : primeSegment smallPrimes 48128 1024 = primeValues47 := by
  decide +kernel

def primeValues48 : List ℕ := unpackPrimeGaps 64 101 49152 0x619008610828818a21008438a09618288e10228609c38648a30830418c08468a18231039030211818638a1a628228608661210e10848430609009608460609829209021e304182190182305
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck48 : primeSegment smallPrimes 49152 1024 = primeValues48 := by
  decide +kernel

def primeValues49 : List ℕ := unpackPrimeGaps 64 87 50176 0x211830638409698a08c10c78811208c19618e40248628828632030418e31241831411470608419e08610c38a1a409248619810638448810829410e28278418e781
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck49 : primeSegment smallPrimes 50176 1024 = primeValues49 := by
  decide +kernel

def primeValues50 : List ℕ := unpackPrimeGaps 32 100 51200 0xb30c223946a1a5660946c1992710564320641ac2519ca129c654852e08d6410ce628d2320cc2398c910c88184663142310c231b166088265a84a1a02531c3
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck50 : primeSegment smallPrimes 51200 1024 = primeValues50 := by
  decide +kernel

def primeValues51 : List ℕ := unpackPrimeGaps 64 93 52224 0x609e10840228c09230430810228848478e11220610618e49008c18448259410660e30a38618a08c19219c20449a10810620a08c30628c80452a1082860a820c28258818430d
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck51 : primeSegment smallPrimes 52224 1024 = primeValues51 := by
  decide +kernel

def primeValues52 : List ℕ := unpackPrimeGaps 64 88 53248 0x4a260c38430c18c50a21828c60228819c20c30419208610650421230658818439c30248631810e18418618230409648259411868c11220419411219a10e29208a093
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck52 : primeSegment smallPrimes 53248 1024 = primeValues52 := by
  decide +kernel

def primeValues53 : List ℕ := unpackPrimeGaps 64 96 54272 0x80a18e28210619e21050a20660630418270c21210638a21608a68421248478c20619060620478619440218641208438430609210e10211850619008610609818418e408108486285
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck53 : primeSegment smallPrimes 54272 1024 = primeValues53 := by
  decide +kernel

def primeValues54 : List ℕ := unpackPrimeGaps 64 95 55296 0xc78210e28270229220449220a30218619c30278618a51240210648210849618620610210620619878c10638628818409618228228638a80631228e48c40270c488588102102491
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck54 : primeSegment smallPrimes 55296 1024 = primeValues54 := by
  decide +kernel

def primeValues55 : List ℕ := unpackPrimeGaps 64 103 56320 0x270e10c08a20a48248a08c18a38610830c28830438c18498610650618a30608a08c10249039018810260418650a19208a38628811a11230219668a08420a18230a08418e28618e40828620a68d
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck55 : primeSegment smallPrimes 56320 1024 = primeValues55 := by
  decide +kernel

def primeValues56 : List ℕ := unpackPrimeGaps 64 94 57344 0x11a40812670618230610818448240211248229a18610818c10e58e11a11419009258618829418a08418858e18420610c20a30e10812420640c09c09828650a78e40818a192083
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck56 : primeSegment smallPrimes 57344 1024 = primeValues56 := by
  decide +kernel

def primeValues57 : List ℕ := unpackPrimeGaps 64 95 58368 0xa20a086288d0829410630228228e40828848418638a18818a09618228230630c114190204086108eaa09020640819030618848469228258619218669e11808a08c28620a08c281
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck57 : primeSegment smallPrimes 58368 1024 = primeValues57 := by
  decide +kernel

def primeValues58 : List ℕ := unpackPrimeGaps 64 91 59392 0x1038a50a18639811230219c188a0218c28619410228218690420c10e48a38658888841e60c18c21218438640819608610858218419e386112684318084386102582288181
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck58 : primeSegment smallPrimes 59392 1024 = primeValues58 := by
  decide +kernel

def primeValues59 : List ℕ := unpackPrimeGaps 64 85 60416 0x819609018e1060a218858858832a40228c216222188304506a0828638408430228248a98a48e18a08450418840e29208a08a18818610633230630c12420640b
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck59 : primeSegment smallPrimes 60416 1024 = primeValues59 := by
  decide +kernel

def primeValues60 : List ℕ := unpackPrimeGaps 64 91 61440 0x241904a011410c204098a0e18618a09270210608a51228e1062161883041823063101927882921921a060658618e40620628620618438419458218611820438610c086581
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck60 : primeSegment smallPrimes 61440 1024 = primeValues60 := by
  decide +kernel

def primeValues61 : List ℕ := unpackPrimeGaps 64 93 62464 0xe18450448228c18230a18818a18e10231211e19e30249e48438a19218621c0a808408a09e28219219810829821229230828c21638460638618a38618a48e28668610e184183
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck61 : primeSegment smallPrimes 62464 1024 = primeValues61 := by
  decide +kernel

def primeValues62 : List ℕ := unpackPrimeGaps 64 90 63488 0x286782306784488a0621009210888620670240e10270e48a38468438618a51c51018698610c09038610630831218a20a18618248420a09230610608a08a492206196185
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck62 : primeSegment smallPrimes 63488 1024 = primeValues62 := by
  decide +kernel

def primeValues63 : List ℕ := unpackPrimeGaps 64 89 64512 0x259278228e10618e30a38468439019208a49a29410608450630610828229220a50409020671238a18248a30219212019228249078840e30409c18620420a30228ea01
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck63 : primeSegment smallPrimes 64512 1024 = primeValues63 := by
  decide +kernel

def primeValues64 : List ℕ := unpackPrimeGaps 64 94 65536 0x30810638a21810621248a50610c08c1069085a049e30610861c08438630450610890a09218658219648e40810218449431078228210618230a50610e10c20a306090186204081
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck64 : primeSegment smallPrimes 65536 1024 = primeValues64 := by
  decide +kernel

def primeValues65 : List ℕ := unpackPrimeGaps 64 98 66560 0x8a20c28620c30610811818e10218a08a21650612049008a39030210258218c30430228849818c10818a31268438a08430811e18638a08a50c30670c08a18c20c10e78a38c408190089
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck65 : primeSegment smallPrimes 66560 1024 = primeValues65 := by
  decide +kernel

def primeValues66 : List ℕ := unpackPrimeGaps 64 86 67584 0x40e60420a3862821861180841a629251649e09258c20610290a38670230c40c18c49e18830610e10608468a21038a38a30630618e10218a20a38a51c50c306305
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck66 : primeSegment smallPrimes 67584 1024 = primeValues66 := by
  decide +kernel

def primeValues67 : List ℕ := unpackPrimeGaps 64 86 68608 0x7a44a808408a20610648811808c18421e11413210228818c48610270c0864082a418678228828879050a20610218a090a8219638611218621008c30438a506583
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck67 : primeSegment smallPrimes 68608 1024 = primeValues67 := by
  decide +kernel

def primeValues68 : List ℕ := unpackPrimeGaps 64 93 69632 0xc18231218a09630858630219608630a19e30219660620430849620420640609008438640240210631430628c50a18210681228248c59208a38408631e30409609c306390215
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck68 : primeSegment smallPrimes 69632 1024 = primeValues68 := by
  decide +kernel

def primeValues69 : List ℕ := unpackPrimeGaps 64 96 70656 0x2103a411818c08c29850418248a18828608c28260418618218408a60660210830461250418818438a78830a51030c08628228c18231008630a30228e10609278a39060c216504181
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck69 : primeSegment smallPrimes 70656 1024 = primeValues69 := by
  decide +kernel

def primeValues70 : List ℕ := unpackPrimeGaps 64 95 71680 0xc28608a30211418491220439e18430c08678a98430e30460650a1824025821022a610219678608a08c11418430c50618430840621020a30608c18c18640c09231051618210818d
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck70 : primeSegment smallPrimes 71680 1024 = primeValues70 := by
  decide +kernel

def primeValues71 : List ℕ := unpackPrimeGaps 64 91 72704 0x630a18c08658819810228818c28819218688618c19430478828608a50448630e4901b022820619e31009210248610c50438610c1883041881063022a4194784606188303
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck71 : primeSegment smallPrimes 72704 1024 = primeValues71 := by
  decide +kernel

def primeValues72 : List ℕ := unpackPrimeGaps 64 90 73728 0x40228210620c89e30230a38618a50418c09249210858609c08438611e18638418859a30a18210830a18228631e08640650450611268c28812028e18a20a09812430e197
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck72 : primeSegment smallPrimes 73728 1024 = primeValues72 := by
  decide +kernel

def primeValues73 : List ℕ := unpackPrimeGaps 64 94 74752 0x19830a30210e18450630c28219c18638430218618a218a8660408a08c28e18a20641230840e30418609030c08631061a1261083040b448810650618438420438c10661220a087
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck73 : primeSegment smallPrimes 74752 1024 = primeValues73 := by
  decide +kernel

def primeValues74 : List ℕ := unpackPrimeGaps 64 85 75776 0x418e11441448619009260419249208448810e18628859209240828260a78e1960861063121ac102292194108282a0870210608610c68419278e414318106185
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck74 : primeSegment smallPrimes 75776 1024 = primeValues74 := by
  decide +kernel

def primeValues75 : List ℕ := unpackPrimeGaps 64 99 76800 0xc10e28c38430810608c28219630650419410e10618608640620448228219840c0a218828810840668c28210230610260c29410e30490830c58630618e31c08c19818660a09828608a481
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck75 : primeSegment smallPrimes 76800 1024 = primeValues75 := by
  decide +kernel

def primeValues76 : List ℕ := unpackPrimeGaps 64 84 77824 0x40e186184182a9020628698419440e28618240c09618230a20c70229a89419818419219248811a28230618419209051650a20a38a21018849211e19a10e28f
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck76 : primeSegment smallPrimes 77824 1024 = primeValues76 := by
  decide +kernel

def primeValues77 : List ℕ := unpackPrimeGaps 64 91 78848 0x638408c18610229820ce8210211231808418810830a48228c1a631e48610c30210e30a20c10e28848418e48a09c206196182108196210614108a8a0a430a488102294105
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck77 : primeSegment smallPrimes 78848 1024 = primeValues77 := by
  decide +kernel

def primeValues78 : List ℕ := unpackPrimeGaps 64 91 79872 0xe40230a18e18409030229830e10210608c19608628812029428e58240258249651219018c30858818a30c18228c09038418e10219e11e19431258228818660480408c401
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck78 : primeSegment smallPrimes 79872 1024 = primeValues78 := by
  decide +kernel

def primeValues79 : List ℕ := unpackPrimeGaps 64 94 80896 0x48240e40621649a10830c29410230c184482288288a86106084386288b86492308702306106318206282a8629410240828668c48438619608408a20408430c68a504186182301
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck79 : primeSegment smallPrimes 80896 1024 = primeValues79 := by
  decide +kernel

def primeValues80 : List ℕ := unpackPrimeGaps 64 94 81920 0x68a3021a429808c1861921027021025aa19238610829410608a48258818610c0861a470638c2822a019630650418810228e10630828c08ae0640c08628810211e08438a186089
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck80 : primeSegment smallPrimes 81920 1024 = primeValues80 := by
  decide +kernel

def primeValues81 : List ℕ := unpackPrimeGaps 64 84 82944 0x18c28831210c38a51638431848240c68a30248420c18c402114a1418c28618620628608a19a40270c68408a38a0841823046a8510204306204318386190493
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck81 : primeSegment smallPrimes 82944 1024 = primeValues81 := by
  decide +kernel

def primeValues82 : List ℕ := unpackPrimeGaps 64 90 83968 0x30228639c1aa08a09e40240668a3863063041923861120a878848a08c18448e10620618628e18a08c70270210622440828608a308282414186106816182186786604381
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck82 : primeSegment smallPrimes 83968 1024 = primeValues82 := by
  decide +kernel

def primeValues83 : List ℕ := unpackPrimeGaps 64 86 84992 0x308e825863a418418608a09831e49018831608648430608c18450659220611a49008420a09078c18270248a1a630418818a3021a230e30c18a08419430c286311
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck83 : primeSegment smallPrimes 84992 1024 = primeValues83 := by
  decide +kernel

def primeValues84 : List ℕ := unpackPrimeGaps 64 90 86016 0x60248c30a20c28213620418819878c10e28e28848433009c30818c58609620a38a18831228e28828230408a48c38408448618818478810e10829218638409c188a02281
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck84 : primeSegment smallPrimes 86016 1024 = primeValues84 := by
  decide +kernel

def primeValues85 : List ℕ := unpackPrimeGaps 32 95 87040 0x4984129c460a0c71b0622214b20c4d410490a4432088b184a1195811302218c2818c29291e518ce253167188e3309420b82560c2e0a0c1309465901
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck85 : primeSegment smallPrimes 87040 1024 = primeValues85 := by
  decide +kernel

def primeValues86 : List ℕ := unpackPrimeGaps 64 82 88064 0x10c08c18a50420618461239240638a18620a602102106086112606308a0e1021062220900aa60a3865821a410c392a0228650c70248438c888a0c60e285
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck86 : primeSegment smallPrimes 88064 1024 = primeValues86 := by
  decide +kernel

def primeValues87 : List ℕ := unpackPrimeGaps 128 97 89088 0x1220082080c584040418206181830e085080610281063048506180850c1c106080d0040a0428104281880808083180808e060c0830c143890a0c307041c18306142110c1c28a0410603041c1030e48407040c1830d
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck87 : primeSegment smallPrimes 89088 1024 = primeValues87 := by
  decide +kernel

def primeValues88 : List ℕ := unpackPrimeGaps 64 85 90112 0x21960900ae38a30830661038610639840620a09228699258619209230628c09242438408430c48811e09e102112182306a1820a21020c28e10218438a396189
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck88 : primeSegment smallPrimes 90112 1024 = primeValues88 := by
  decide +kernel

def primeValues89 : List ℕ := unpackPrimeGaps 64 87 91136 0xa60811819a28860619c08610620448c90668438a08419428e11458831288829e20610278c40e19e10211428c3841862040a458618621e10618878629410608a083
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck89 : primeSegment smallPrimes 91136 1024 = primeValues89 := by
  decide +kernel

def primeValues90 : List ℕ := unpackPrimeGaps 64 101 92160 0xa48c18248a1881864861ae20670218a38658668408421228c20a08a30621038628818a08a08c28608c11e30c08a1ac10e28c18270c18c08c10210818610639018e71220610618240e28210d
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck90 : primeSegment smallPrimes 92160 1024 = primeValues90 := by
  decide +kernel

def primeValues91 : List ℕ := unpackPrimeGaps 64 87 93184 0x681009e10608a51018841808a38420448810e2822881024146100966025944024ae21619448408460650610210609090831818688818431410248610228229e303
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck91 : primeSegment smallPrimes 93184 1024 = primeValues91 := by
  decide +kernel

def primeValues92 : List ℕ := unpackPrimeGaps 64 93 94208 0xc18a30231828c50418810210c22418c1841a028241a10e41808610e1084842041985043901a409c20a18e28c08c10228241e18e40608618658249c08630418c09048c21828b
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck92 : primeSegment smallPrimes 94208 1024 = primeValues92 := by
  decide +kernel

def primeValues93 : List ℕ := unpackPrimeGaps 64 91 95232 0xa08a31208c28832849418a68430c09030229218619428810c98628228218a68a188184186c9210810e19030830a20451810810648230a18c20a39e30a198206186112181
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck93 : primeSegment smallPrimes 95232 1024 = primeValues93 := by
  decide +kernel

def primeValues94 : List ℕ := unpackPrimeGaps 64 86 96256 0x48a49a28608a08660a39622248e10210828638659410e90611410258228828618828219c19a1064aa30219811a29410620a20418830c49861018219e108306103
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck94 : primeSegment smallPrimes 96256 1024 = primeValues94 := by
  decide +kernel

def primeValues95 : List ℕ := unpackPrimeGaps 64 82 97280 0x9c30660620672438659460a19818258e18648c10890420a08a08408c41808a1aa4983960a410260408628810260c28290418c30668a1821840a8602483
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck95 : primeSegment smallPrimes 97280 1024 = primeValues95 := by
  decide +kernel

def primeValues96 : List ℕ := unpackPrimeGaps 64 94 98304 0x70c48218a20a80a21828210230a18e18468c48610e18c48a18828240228210638409231c08658690608c10259419608c19860a09228e31030618818a38a20448228859410210d
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck96 : primeSegment smallPrimes 98304 1024 = primeValues96 := by
  decide +kernel

def primeValues97 : List ℕ := unpackPrimeGaps 64 85 99328 0xa51018c20479818e10639009650688c20661030248a80640650418c50610618840650670c08610248a30649430468418810858211a292788588106386112093
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck97 : primeSegment smallPrimes 99328 1024 = primeValues97 := by
  decide +kernel

def primeValues98 : List ℕ := unpackPrimeGaps 64 90 100352 0x10c18829e1860861ae30210638a30228858210211221231818c28c198386184386d8648630a08c49618878419411470811280a08a38408628828e28c78620a08c402105
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck98 : primeSegment smallPrimes 100352 1024 = primeValues98 := by
  decide +kernel

def primeValues99 : List ℕ := unpackPrimeGaps 64 97 101376 0x1e21620c4021a218228810c38408629430a48e10258218a09030810630230a38648a20468c18419808468a21258218438448831228c39020448831810210e28230618a494288310181
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck99 : primeSegment smallPrimes 101376 1024 = primeValues99 := by
  decide +kernel

def primeValues100 : List ℕ := unpackPrimeGaps 64 81 102400 0x230a18211e21038c402d063a218679260608420a0921a419240e58240278418c48c48e118182f1608418e18480438660420420629410241428e118087
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck100 : primeSegment smallPrimes 102400 1024 = primeValues100 := by
  decide +kernel

def primeValues101 : List ℕ := unpackPrimeGaps 64 85 103424 0x1218a08c59410c08c28698418261810630c09810619209c18638c30618408a08a08432018a39660211808a392b9410c18c30621819620610618811449c30e19b
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck101 : primeSegment smallPrimes 103424 1024 = primeValues101 := by
  decide +kernel

def primeValues102 : List ℕ := unpackPrimeGaps 64 91 104448 0x1231e18420a18618248418812a20628230a09031a19819e29a88620450c40c18639019430a48248460230a18c09038618610620a08448831068439228218628e58c18230b
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck102 : primeSegment smallPrimes 104448 1024 = primeValues102 := by
  decide +kernel

def primeValues103 : List ℕ := unpackPrimeGaps 64 89 105472 0x2208a20628638648610621228230418630210c4980841920864a218230643608c19038618438a39018840c22233008629219a288286384786186986408102288184213
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck103 : primeSegment smallPrimes 105472 1024 = primeValues103 := by
  decide +kernel

def primeValues104 : List ℕ := unpackPrimeGaps 128 85 106496 0x244187041100a06082080e3c18212104090808386221c1090214303021810a0c383880208206101c10d0608181063c5870404583020820606241030c1818104103050604718020818f05
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck104 : primeSegment smallPrimes 106496 1024 = primeValues104 := by
  decide +kernel

def primeValues105 : List ℕ := unpackPrimeGaps 64 88 107520 0x20430e102882112488316092304a8810240840e28618828210849620448248a49410e28210848a50a38450640818a38408a90e10c38658210e1864181943061124ab
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck105 : primeSegment smallPrimes 107520 1024 = primeValues105 := by
  decide +kernel

def primeValues106 : List ℕ := unpackPrimeGaps 64 92 108544 0x50611208a68a09008a20a68610830419a28828648c39848a09c08a30608630a20660a38c60c29410608a08438618a3861021081a419210609620a30c48279c1861ac40e109
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck106 : primeSegment smallPrimes 108544 1024 = primeValues106 := by
  decide +kernel

def primeValues107 : List ℕ := unpackPrimeGaps 64 83 109568 0x620408418e28660228c09248418cf1440229428810828e10c99680a90e18420c40679a48648628618828e28210228228c38498a504b0a09648228c20610b
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck107 : primeSegment smallPrimes 109568 1024 = primeValues107 := by
  decide +kernel

def primeValues108 : List ℕ := unpackPrimeGaps 64 86 110592 0x30630498630c30408451810811291a18438641e08629808a194126190182286326106302a0c21210818610210829209039c08619e19211209279e106306386185
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck108 : primeSegment smallPrimes 110592 1024 = primeValues108 := by
  decide +kernel

def primeValues109 : List ℕ := unpackPrimeGaps 64 89 111616 0x1208c18610231090651679a1a208c28218460618229220408610e28621248a38a20a20629208678c59410e18478651608618a38408658828218641208a61e206304387
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck109 : primeSegment smallPrimes 111616 1024 = primeValues109 := by
  decide +kernel

def primeValues110 : List ℕ := unpackPrimeGaps 64 87 112640 0xa60279829209830421639052208a204090302a08b8638450c10210608610210c20619210609230a08c10210639231030c18218421849031820c40c090c84606383
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck110 : primeSegment smallPrimes 112640 1024 = primeValues110 := by
  decide +kernel

def primeValues111 : List ℕ := unpackPrimeGaps 64 85 113664 0x828228609810c086406486d8620619080c78670e28831210829e20438408468610e79818610660229230c18e18628e30c18423019228c38409008a488102893
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck111 : primeSegment smallPrimes 113664 1024 = primeValues111 := by
  decide +kernel

def primeValues112 : List ℕ := unpackPrimeGaps 64 84 114688 0x39019419228210848a20660a39c08a7885a409218610608a18259428c38c29250a09218419250c18490218c11819a70c30660c38648a090204204206796081
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck112 : primeSegment smallPrimes 114688 1024 = primeValues112 := by
  decide +kernel

def primeValues113 : List ℕ := unpackPrimeGaps 64 91 115712 0xc3120864864ae39e28210261020c28e10638c60628c20a32438610c38498a08c28848a4861822aa18e49618241e09c08a20408430218430620c10e28210608618628818f
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck113 : primeSegment smallPrimes 115712 1024 = primeValues113 := by
  decide +kernel

def primeValues114 : List ℕ := unpackPrimeGaps 64 89 116736 0x650418c18258608c4180a818858228c188102d8618439840228858228c68c28828240e18a09811e18828879228210e19810830a19410210c2163924062101860aa185
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck114 : primeSegment smallPrimes 116736 1024 = primeValues114 := by
  decide +kernel

def primeValues115 : List ℕ := unpackPrimeGaps 64 86 117760 0x18421621210620421c30240e18c5863a458818460630228c384212b9410e18409c18259208641488c504188184a8228210e59418c28608468a08658230a206283
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck115 : primeSegment smallPrimes 117760 1024 = primeValues115 := by
  decide +kernel

def primeValues116 : List ℕ := unpackPrimeGaps 64 86 118784 0x38a08c30a39608a08a18c08450628651618618241428ea9228271a12628c08409860610690810639c09618228210e30a2061b61a410e18408419231230c482303
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck116 : primeSegment smallPrimes 118784 1024 = primeValues116 := by
  decide +kernel

def primeValues117 : List ℕ := unpackPrimeGaps 64 89 119808 0x618680c10e28240811208c18a38648431428818618c7087aa10e30418831648c50628678e28e28630e10691218630229208660648a08a20a60609e28c48228810e101
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck117 : primeSegment smallPrimes 119808 1024 = primeValues117 := by
  decide +kernel

def primeValues118 : List ℕ := unpackPrimeGaps 64 91 120832 0xad8262418a38a69810228c09030218c18640840620649018609249828228608628618811220c1087a820a08c18c42a38409648218618451e10210828228828c188304381
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck118 : primeSegment smallPrimes 120832 1024 = primeValues118 := by
  decide +kernel

def primeValues119 : List ℕ := unpackPrimeGaps 64 92 121856 0x8630a18621e31020a09648878a0a808a09248460648608420c192106a8218409841410259418610c50c28210270648240e49231008a08610218a38468430230628c50640b
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck119 : primeSegment smallPrimes 121856 1024 = primeValues119 := by
  decide +kernel

def primeValues120 : List ℕ := unpackPrimeGaps 64 87 122880 0x1829410810e30479410210830660a18840631220a09c08450a38418231620a18620c18448212048c11250a50a30818c59a40621620648a48e28678818438a21e107
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck120 : primeSegment smallPrimes 122880 1024 = primeValues120 := by
  decide +kernel

def primeValues121 : List ℕ := unpackPrimeGaps 64 88 123904 0x2822ac19811418a08418228639210e10638611a2a060a19208c41410c18c30e102f0430218409c18210639c09048e18a08a48620628260a52e50420610650c288307
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck121 : primeSegment smallPrimes 123904 1024 = primeValues121 := by
  decide +kernel

def primeValues122 : List ℕ := unpackPrimeGaps 64 87 124928 0x810219608a62a20a30231828618e18438610e2882823061141a830c48229a48c30640830431238a48810c48848c28230610e88828c08418621e29830e304182717
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck122 : primeSegment smallPrimes 124928 1024 = primeValues122 := by
  decide +kernel

def primeValues123 : List ℕ := unpackPrimeGaps 64 19 125952 0x830450a48c5061062041822a6107
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem primeCheck123 : primeSegment smallPrimes 125952 200 = primeValues123 := by
  decide +kernel

def primeBlocks123 : List (ℕ × List ℕ) := (200, primeValues123) :: []
theorem primeCertificate123 : PrimeChunks smallPrimes 125952 primeBlocks123 :=
  ⟨primeCheck123, trivial⟩

def primeBlocks122 : List (ℕ × List ℕ) := (1024, primeValues122) :: primeBlocks123
theorem primeCertificate122 : PrimeChunks smallPrimes 124928 primeBlocks122 :=
  ⟨primeCheck122, primeCertificate123⟩

def primeBlocks121 : List (ℕ × List ℕ) := (1024, primeValues121) :: primeBlocks122
theorem primeCertificate121 : PrimeChunks smallPrimes 123904 primeBlocks121 :=
  ⟨primeCheck121, primeCertificate122⟩

def primeBlocks120 : List (ℕ × List ℕ) := (1024, primeValues120) :: primeBlocks121
theorem primeCertificate120 : PrimeChunks smallPrimes 122880 primeBlocks120 :=
  ⟨primeCheck120, primeCertificate121⟩

def primeBlocks119 : List (ℕ × List ℕ) := (1024, primeValues119) :: primeBlocks120
theorem primeCertificate119 : PrimeChunks smallPrimes 121856 primeBlocks119 :=
  ⟨primeCheck119, primeCertificate120⟩

def primeBlocks118 : List (ℕ × List ℕ) := (1024, primeValues118) :: primeBlocks119
theorem primeCertificate118 : PrimeChunks smallPrimes 120832 primeBlocks118 :=
  ⟨primeCheck118, primeCertificate119⟩

def primeBlocks117 : List (ℕ × List ℕ) := (1024, primeValues117) :: primeBlocks118
theorem primeCertificate117 : PrimeChunks smallPrimes 119808 primeBlocks117 :=
  ⟨primeCheck117, primeCertificate118⟩

def primeBlocks116 : List (ℕ × List ℕ) := (1024, primeValues116) :: primeBlocks117
theorem primeCertificate116 : PrimeChunks smallPrimes 118784 primeBlocks116 :=
  ⟨primeCheck116, primeCertificate117⟩

def primeBlocks115 : List (ℕ × List ℕ) := (1024, primeValues115) :: primeBlocks116
theorem primeCertificate115 : PrimeChunks smallPrimes 117760 primeBlocks115 :=
  ⟨primeCheck115, primeCertificate116⟩

def primeBlocks114 : List (ℕ × List ℕ) := (1024, primeValues114) :: primeBlocks115
theorem primeCertificate114 : PrimeChunks smallPrimes 116736 primeBlocks114 :=
  ⟨primeCheck114, primeCertificate115⟩

def primeBlocks113 : List (ℕ × List ℕ) := (1024, primeValues113) :: primeBlocks114
theorem primeCertificate113 : PrimeChunks smallPrimes 115712 primeBlocks113 :=
  ⟨primeCheck113, primeCertificate114⟩

def primeBlocks112 : List (ℕ × List ℕ) := (1024, primeValues112) :: primeBlocks113
theorem primeCertificate112 : PrimeChunks smallPrimes 114688 primeBlocks112 :=
  ⟨primeCheck112, primeCertificate113⟩

def primeBlocks111 : List (ℕ × List ℕ) := (1024, primeValues111) :: primeBlocks112
theorem primeCertificate111 : PrimeChunks smallPrimes 113664 primeBlocks111 :=
  ⟨primeCheck111, primeCertificate112⟩

def primeBlocks110 : List (ℕ × List ℕ) := (1024, primeValues110) :: primeBlocks111
theorem primeCertificate110 : PrimeChunks smallPrimes 112640 primeBlocks110 :=
  ⟨primeCheck110, primeCertificate111⟩

def primeBlocks109 : List (ℕ × List ℕ) := (1024, primeValues109) :: primeBlocks110
theorem primeCertificate109 : PrimeChunks smallPrimes 111616 primeBlocks109 :=
  ⟨primeCheck109, primeCertificate110⟩

def primeBlocks108 : List (ℕ × List ℕ) := (1024, primeValues108) :: primeBlocks109
theorem primeCertificate108 : PrimeChunks smallPrimes 110592 primeBlocks108 :=
  ⟨primeCheck108, primeCertificate109⟩

def primeBlocks107 : List (ℕ × List ℕ) := (1024, primeValues107) :: primeBlocks108
theorem primeCertificate107 : PrimeChunks smallPrimes 109568 primeBlocks107 :=
  ⟨primeCheck107, primeCertificate108⟩

def primeBlocks106 : List (ℕ × List ℕ) := (1024, primeValues106) :: primeBlocks107
theorem primeCertificate106 : PrimeChunks smallPrimes 108544 primeBlocks106 :=
  ⟨primeCheck106, primeCertificate107⟩

def primeBlocks105 : List (ℕ × List ℕ) := (1024, primeValues105) :: primeBlocks106
theorem primeCertificate105 : PrimeChunks smallPrimes 107520 primeBlocks105 :=
  ⟨primeCheck105, primeCertificate106⟩

def primeBlocks104 : List (ℕ × List ℕ) := (1024, primeValues104) :: primeBlocks105
theorem primeCertificate104 : PrimeChunks smallPrimes 106496 primeBlocks104 :=
  ⟨primeCheck104, primeCertificate105⟩

def primeBlocks103 : List (ℕ × List ℕ) := (1024, primeValues103) :: primeBlocks104
theorem primeCertificate103 : PrimeChunks smallPrimes 105472 primeBlocks103 :=
  ⟨primeCheck103, primeCertificate104⟩

def primeBlocks102 : List (ℕ × List ℕ) := (1024, primeValues102) :: primeBlocks103
theorem primeCertificate102 : PrimeChunks smallPrimes 104448 primeBlocks102 :=
  ⟨primeCheck102, primeCertificate103⟩

def primeBlocks101 : List (ℕ × List ℕ) := (1024, primeValues101) :: primeBlocks102
theorem primeCertificate101 : PrimeChunks smallPrimes 103424 primeBlocks101 :=
  ⟨primeCheck101, primeCertificate102⟩

def primeBlocks100 : List (ℕ × List ℕ) := (1024, primeValues100) :: primeBlocks101
theorem primeCertificate100 : PrimeChunks smallPrimes 102400 primeBlocks100 :=
  ⟨primeCheck100, primeCertificate101⟩

def primeBlocks99 : List (ℕ × List ℕ) := (1024, primeValues99) :: primeBlocks100
theorem primeCertificate99 : PrimeChunks smallPrimes 101376 primeBlocks99 :=
  ⟨primeCheck99, primeCertificate100⟩

def primeBlocks98 : List (ℕ × List ℕ) := (1024, primeValues98) :: primeBlocks99
theorem primeCertificate98 : PrimeChunks smallPrimes 100352 primeBlocks98 :=
  ⟨primeCheck98, primeCertificate99⟩

def primeBlocks97 : List (ℕ × List ℕ) := (1024, primeValues97) :: primeBlocks98
theorem primeCertificate97 : PrimeChunks smallPrimes 99328 primeBlocks97 :=
  ⟨primeCheck97, primeCertificate98⟩

def primeBlocks96 : List (ℕ × List ℕ) := (1024, primeValues96) :: primeBlocks97
theorem primeCertificate96 : PrimeChunks smallPrimes 98304 primeBlocks96 :=
  ⟨primeCheck96, primeCertificate97⟩

def primeBlocks95 : List (ℕ × List ℕ) := (1024, primeValues95) :: primeBlocks96
theorem primeCertificate95 : PrimeChunks smallPrimes 97280 primeBlocks95 :=
  ⟨primeCheck95, primeCertificate96⟩

def primeBlocks94 : List (ℕ × List ℕ) := (1024, primeValues94) :: primeBlocks95
theorem primeCertificate94 : PrimeChunks smallPrimes 96256 primeBlocks94 :=
  ⟨primeCheck94, primeCertificate95⟩

def primeBlocks93 : List (ℕ × List ℕ) := (1024, primeValues93) :: primeBlocks94
theorem primeCertificate93 : PrimeChunks smallPrimes 95232 primeBlocks93 :=
  ⟨primeCheck93, primeCertificate94⟩

def primeBlocks92 : List (ℕ × List ℕ) := (1024, primeValues92) :: primeBlocks93
theorem primeCertificate92 : PrimeChunks smallPrimes 94208 primeBlocks92 :=
  ⟨primeCheck92, primeCertificate93⟩

def primeBlocks91 : List (ℕ × List ℕ) := (1024, primeValues91) :: primeBlocks92
theorem primeCertificate91 : PrimeChunks smallPrimes 93184 primeBlocks91 :=
  ⟨primeCheck91, primeCertificate92⟩

def primeBlocks90 : List (ℕ × List ℕ) := (1024, primeValues90) :: primeBlocks91
theorem primeCertificate90 : PrimeChunks smallPrimes 92160 primeBlocks90 :=
  ⟨primeCheck90, primeCertificate91⟩

def primeBlocks89 : List (ℕ × List ℕ) := (1024, primeValues89) :: primeBlocks90
theorem primeCertificate89 : PrimeChunks smallPrimes 91136 primeBlocks89 :=
  ⟨primeCheck89, primeCertificate90⟩

def primeBlocks88 : List (ℕ × List ℕ) := (1024, primeValues88) :: primeBlocks89
theorem primeCertificate88 : PrimeChunks smallPrimes 90112 primeBlocks88 :=
  ⟨primeCheck88, primeCertificate89⟩

def primeBlocks87 : List (ℕ × List ℕ) := (1024, primeValues87) :: primeBlocks88
theorem primeCertificate87 : PrimeChunks smallPrimes 89088 primeBlocks87 :=
  ⟨primeCheck87, primeCertificate88⟩

def primeBlocks86 : List (ℕ × List ℕ) := (1024, primeValues86) :: primeBlocks87
theorem primeCertificate86 : PrimeChunks smallPrimes 88064 primeBlocks86 :=
  ⟨primeCheck86, primeCertificate87⟩

def primeBlocks85 : List (ℕ × List ℕ) := (1024, primeValues85) :: primeBlocks86
theorem primeCertificate85 : PrimeChunks smallPrimes 87040 primeBlocks85 :=
  ⟨primeCheck85, primeCertificate86⟩

def primeBlocks84 : List (ℕ × List ℕ) := (1024, primeValues84) :: primeBlocks85
theorem primeCertificate84 : PrimeChunks smallPrimes 86016 primeBlocks84 :=
  ⟨primeCheck84, primeCertificate85⟩

def primeBlocks83 : List (ℕ × List ℕ) := (1024, primeValues83) :: primeBlocks84
theorem primeCertificate83 : PrimeChunks smallPrimes 84992 primeBlocks83 :=
  ⟨primeCheck83, primeCertificate84⟩

def primeBlocks82 : List (ℕ × List ℕ) := (1024, primeValues82) :: primeBlocks83
theorem primeCertificate82 : PrimeChunks smallPrimes 83968 primeBlocks82 :=
  ⟨primeCheck82, primeCertificate83⟩

def primeBlocks81 : List (ℕ × List ℕ) := (1024, primeValues81) :: primeBlocks82
theorem primeCertificate81 : PrimeChunks smallPrimes 82944 primeBlocks81 :=
  ⟨primeCheck81, primeCertificate82⟩

def primeBlocks80 : List (ℕ × List ℕ) := (1024, primeValues80) :: primeBlocks81
theorem primeCertificate80 : PrimeChunks smallPrimes 81920 primeBlocks80 :=
  ⟨primeCheck80, primeCertificate81⟩

def primeBlocks79 : List (ℕ × List ℕ) := (1024, primeValues79) :: primeBlocks80
theorem primeCertificate79 : PrimeChunks smallPrimes 80896 primeBlocks79 :=
  ⟨primeCheck79, primeCertificate80⟩

def primeBlocks78 : List (ℕ × List ℕ) := (1024, primeValues78) :: primeBlocks79
theorem primeCertificate78 : PrimeChunks smallPrimes 79872 primeBlocks78 :=
  ⟨primeCheck78, primeCertificate79⟩

def primeBlocks77 : List (ℕ × List ℕ) := (1024, primeValues77) :: primeBlocks78
theorem primeCertificate77 : PrimeChunks smallPrimes 78848 primeBlocks77 :=
  ⟨primeCheck77, primeCertificate78⟩

def primeBlocks76 : List (ℕ × List ℕ) := (1024, primeValues76) :: primeBlocks77
theorem primeCertificate76 : PrimeChunks smallPrimes 77824 primeBlocks76 :=
  ⟨primeCheck76, primeCertificate77⟩

def primeBlocks75 : List (ℕ × List ℕ) := (1024, primeValues75) :: primeBlocks76
theorem primeCertificate75 : PrimeChunks smallPrimes 76800 primeBlocks75 :=
  ⟨primeCheck75, primeCertificate76⟩

def primeBlocks74 : List (ℕ × List ℕ) := (1024, primeValues74) :: primeBlocks75
theorem primeCertificate74 : PrimeChunks smallPrimes 75776 primeBlocks74 :=
  ⟨primeCheck74, primeCertificate75⟩

def primeBlocks73 : List (ℕ × List ℕ) := (1024, primeValues73) :: primeBlocks74
theorem primeCertificate73 : PrimeChunks smallPrimes 74752 primeBlocks73 :=
  ⟨primeCheck73, primeCertificate74⟩

def primeBlocks72 : List (ℕ × List ℕ) := (1024, primeValues72) :: primeBlocks73
theorem primeCertificate72 : PrimeChunks smallPrimes 73728 primeBlocks72 :=
  ⟨primeCheck72, primeCertificate73⟩

def primeBlocks71 : List (ℕ × List ℕ) := (1024, primeValues71) :: primeBlocks72
theorem primeCertificate71 : PrimeChunks smallPrimes 72704 primeBlocks71 :=
  ⟨primeCheck71, primeCertificate72⟩

def primeBlocks70 : List (ℕ × List ℕ) := (1024, primeValues70) :: primeBlocks71
theorem primeCertificate70 : PrimeChunks smallPrimes 71680 primeBlocks70 :=
  ⟨primeCheck70, primeCertificate71⟩

def primeBlocks69 : List (ℕ × List ℕ) := (1024, primeValues69) :: primeBlocks70
theorem primeCertificate69 : PrimeChunks smallPrimes 70656 primeBlocks69 :=
  ⟨primeCheck69, primeCertificate70⟩

def primeBlocks68 : List (ℕ × List ℕ) := (1024, primeValues68) :: primeBlocks69
theorem primeCertificate68 : PrimeChunks smallPrimes 69632 primeBlocks68 :=
  ⟨primeCheck68, primeCertificate69⟩

def primeBlocks67 : List (ℕ × List ℕ) := (1024, primeValues67) :: primeBlocks68
theorem primeCertificate67 : PrimeChunks smallPrimes 68608 primeBlocks67 :=
  ⟨primeCheck67, primeCertificate68⟩

def primeBlocks66 : List (ℕ × List ℕ) := (1024, primeValues66) :: primeBlocks67
theorem primeCertificate66 : PrimeChunks smallPrimes 67584 primeBlocks66 :=
  ⟨primeCheck66, primeCertificate67⟩

def primeBlocks65 : List (ℕ × List ℕ) := (1024, primeValues65) :: primeBlocks66
theorem primeCertificate65 : PrimeChunks smallPrimes 66560 primeBlocks65 :=
  ⟨primeCheck65, primeCertificate66⟩

def primeBlocks64 : List (ℕ × List ℕ) := (1024, primeValues64) :: primeBlocks65
theorem primeCertificate64 : PrimeChunks smallPrimes 65536 primeBlocks64 :=
  ⟨primeCheck64, primeCertificate65⟩

def primeBlocks63 : List (ℕ × List ℕ) := (1024, primeValues63) :: primeBlocks64
theorem primeCertificate63 : PrimeChunks smallPrimes 64512 primeBlocks63 :=
  ⟨primeCheck63, primeCertificate64⟩

def primeBlocks62 : List (ℕ × List ℕ) := (1024, primeValues62) :: primeBlocks63
theorem primeCertificate62 : PrimeChunks smallPrimes 63488 primeBlocks62 :=
  ⟨primeCheck62, primeCertificate63⟩

def primeBlocks61 : List (ℕ × List ℕ) := (1024, primeValues61) :: primeBlocks62
theorem primeCertificate61 : PrimeChunks smallPrimes 62464 primeBlocks61 :=
  ⟨primeCheck61, primeCertificate62⟩

def primeBlocks60 : List (ℕ × List ℕ) := (1024, primeValues60) :: primeBlocks61
theorem primeCertificate60 : PrimeChunks smallPrimes 61440 primeBlocks60 :=
  ⟨primeCheck60, primeCertificate61⟩

def primeBlocks59 : List (ℕ × List ℕ) := (1024, primeValues59) :: primeBlocks60
theorem primeCertificate59 : PrimeChunks smallPrimes 60416 primeBlocks59 :=
  ⟨primeCheck59, primeCertificate60⟩

def primeBlocks58 : List (ℕ × List ℕ) := (1024, primeValues58) :: primeBlocks59
theorem primeCertificate58 : PrimeChunks smallPrimes 59392 primeBlocks58 :=
  ⟨primeCheck58, primeCertificate59⟩

def primeBlocks57 : List (ℕ × List ℕ) := (1024, primeValues57) :: primeBlocks58
theorem primeCertificate57 : PrimeChunks smallPrimes 58368 primeBlocks57 :=
  ⟨primeCheck57, primeCertificate58⟩

def primeBlocks56 : List (ℕ × List ℕ) := (1024, primeValues56) :: primeBlocks57
theorem primeCertificate56 : PrimeChunks smallPrimes 57344 primeBlocks56 :=
  ⟨primeCheck56, primeCertificate57⟩

def primeBlocks55 : List (ℕ × List ℕ) := (1024, primeValues55) :: primeBlocks56
theorem primeCertificate55 : PrimeChunks smallPrimes 56320 primeBlocks55 :=
  ⟨primeCheck55, primeCertificate56⟩

def primeBlocks54 : List (ℕ × List ℕ) := (1024, primeValues54) :: primeBlocks55
theorem primeCertificate54 : PrimeChunks smallPrimes 55296 primeBlocks54 :=
  ⟨primeCheck54, primeCertificate55⟩

def primeBlocks53 : List (ℕ × List ℕ) := (1024, primeValues53) :: primeBlocks54
theorem primeCertificate53 : PrimeChunks smallPrimes 54272 primeBlocks53 :=
  ⟨primeCheck53, primeCertificate54⟩

def primeBlocks52 : List (ℕ × List ℕ) := (1024, primeValues52) :: primeBlocks53
theorem primeCertificate52 : PrimeChunks smallPrimes 53248 primeBlocks52 :=
  ⟨primeCheck52, primeCertificate53⟩

def primeBlocks51 : List (ℕ × List ℕ) := (1024, primeValues51) :: primeBlocks52
theorem primeCertificate51 : PrimeChunks smallPrimes 52224 primeBlocks51 :=
  ⟨primeCheck51, primeCertificate52⟩

def primeBlocks50 : List (ℕ × List ℕ) := (1024, primeValues50) :: primeBlocks51
theorem primeCertificate50 : PrimeChunks smallPrimes 51200 primeBlocks50 :=
  ⟨primeCheck50, primeCertificate51⟩

def primeBlocks49 : List (ℕ × List ℕ) := (1024, primeValues49) :: primeBlocks50
theorem primeCertificate49 : PrimeChunks smallPrimes 50176 primeBlocks49 :=
  ⟨primeCheck49, primeCertificate50⟩

def primeBlocks48 : List (ℕ × List ℕ) := (1024, primeValues48) :: primeBlocks49
theorem primeCertificate48 : PrimeChunks smallPrimes 49152 primeBlocks48 :=
  ⟨primeCheck48, primeCertificate49⟩

def primeBlocks47 : List (ℕ × List ℕ) := (1024, primeValues47) :: primeBlocks48
theorem primeCertificate47 : PrimeChunks smallPrimes 48128 primeBlocks47 :=
  ⟨primeCheck47, primeCertificate48⟩

def primeBlocks46 : List (ℕ × List ℕ) := (1024, primeValues46) :: primeBlocks47
theorem primeCertificate46 : PrimeChunks smallPrimes 47104 primeBlocks46 :=
  ⟨primeCheck46, primeCertificate47⟩

def primeBlocks45 : List (ℕ × List ℕ) := (1024, primeValues45) :: primeBlocks46
theorem primeCertificate45 : PrimeChunks smallPrimes 46080 primeBlocks45 :=
  ⟨primeCheck45, primeCertificate46⟩

def primeBlocks44 : List (ℕ × List ℕ) := (1024, primeValues44) :: primeBlocks45
theorem primeCertificate44 : PrimeChunks smallPrimes 45056 primeBlocks44 :=
  ⟨primeCheck44, primeCertificate45⟩

def primeBlocks43 : List (ℕ × List ℕ) := (1024, primeValues43) :: primeBlocks44
theorem primeCertificate43 : PrimeChunks smallPrimes 44032 primeBlocks43 :=
  ⟨primeCheck43, primeCertificate44⟩

def primeBlocks42 : List (ℕ × List ℕ) := (1024, primeValues42) :: primeBlocks43
theorem primeCertificate42 : PrimeChunks smallPrimes 43008 primeBlocks42 :=
  ⟨primeCheck42, primeCertificate43⟩

def primeBlocks41 : List (ℕ × List ℕ) := (1024, primeValues41) :: primeBlocks42
theorem primeCertificate41 : PrimeChunks smallPrimes 41984 primeBlocks41 :=
  ⟨primeCheck41, primeCertificate42⟩

def primeBlocks40 : List (ℕ × List ℕ) := (1024, primeValues40) :: primeBlocks41
theorem primeCertificate40 : PrimeChunks smallPrimes 40960 primeBlocks40 :=
  ⟨primeCheck40, primeCertificate41⟩

def primeBlocks39 : List (ℕ × List ℕ) := (1024, primeValues39) :: primeBlocks40
theorem primeCertificate39 : PrimeChunks smallPrimes 39936 primeBlocks39 :=
  ⟨primeCheck39, primeCertificate40⟩

def primeBlocks38 : List (ℕ × List ℕ) := (1024, primeValues38) :: primeBlocks39
theorem primeCertificate38 : PrimeChunks smallPrimes 38912 primeBlocks38 :=
  ⟨primeCheck38, primeCertificate39⟩

def primeBlocks37 : List (ℕ × List ℕ) := (1024, primeValues37) :: primeBlocks38
theorem primeCertificate37 : PrimeChunks smallPrimes 37888 primeBlocks37 :=
  ⟨primeCheck37, primeCertificate38⟩

def primeBlocks36 : List (ℕ × List ℕ) := (1024, primeValues36) :: primeBlocks37
theorem primeCertificate36 : PrimeChunks smallPrimes 36864 primeBlocks36 :=
  ⟨primeCheck36, primeCertificate37⟩

def primeBlocks35 : List (ℕ × List ℕ) := (1024, primeValues35) :: primeBlocks36
theorem primeCertificate35 : PrimeChunks smallPrimes 35840 primeBlocks35 :=
  ⟨primeCheck35, primeCertificate36⟩

def primeBlocks34 : List (ℕ × List ℕ) := (1024, primeValues34) :: primeBlocks35
theorem primeCertificate34 : PrimeChunks smallPrimes 34816 primeBlocks34 :=
  ⟨primeCheck34, primeCertificate35⟩

def primeBlocks33 : List (ℕ × List ℕ) := (1024, primeValues33) :: primeBlocks34
theorem primeCertificate33 : PrimeChunks smallPrimes 33792 primeBlocks33 :=
  ⟨primeCheck33, primeCertificate34⟩

def primeBlocks32 : List (ℕ × List ℕ) := (1024, primeValues32) :: primeBlocks33
theorem primeCertificate32 : PrimeChunks smallPrimes 32768 primeBlocks32 :=
  ⟨primeCheck32, primeCertificate33⟩

def primeBlocks31 : List (ℕ × List ℕ) := (1024, primeValues31) :: primeBlocks32
theorem primeCertificate31 : PrimeChunks smallPrimes 31744 primeBlocks31 :=
  ⟨primeCheck31, primeCertificate32⟩

def primeBlocks30 : List (ℕ × List ℕ) := (1024, primeValues30) :: primeBlocks31
theorem primeCertificate30 : PrimeChunks smallPrimes 30720 primeBlocks30 :=
  ⟨primeCheck30, primeCertificate31⟩

def primeBlocks29 : List (ℕ × List ℕ) := (1024, primeValues29) :: primeBlocks30
theorem primeCertificate29 : PrimeChunks smallPrimes 29696 primeBlocks29 :=
  ⟨primeCheck29, primeCertificate30⟩

def primeBlocks28 : List (ℕ × List ℕ) := (1024, primeValues28) :: primeBlocks29
theorem primeCertificate28 : PrimeChunks smallPrimes 28672 primeBlocks28 :=
  ⟨primeCheck28, primeCertificate29⟩

def primeBlocks27 : List (ℕ × List ℕ) := (1024, primeValues27) :: primeBlocks28
theorem primeCertificate27 : PrimeChunks smallPrimes 27648 primeBlocks27 :=
  ⟨primeCheck27, primeCertificate28⟩

def primeBlocks26 : List (ℕ × List ℕ) := (1024, primeValues26) :: primeBlocks27
theorem primeCertificate26 : PrimeChunks smallPrimes 26624 primeBlocks26 :=
  ⟨primeCheck26, primeCertificate27⟩

def primeBlocks25 : List (ℕ × List ℕ) := (1024, primeValues25) :: primeBlocks26
theorem primeCertificate25 : PrimeChunks smallPrimes 25600 primeBlocks25 :=
  ⟨primeCheck25, primeCertificate26⟩

def primeBlocks24 : List (ℕ × List ℕ) := (1024, primeValues24) :: primeBlocks25
theorem primeCertificate24 : PrimeChunks smallPrimes 24576 primeBlocks24 :=
  ⟨primeCheck24, primeCertificate25⟩

def primeBlocks23 : List (ℕ × List ℕ) := (1024, primeValues23) :: primeBlocks24
theorem primeCertificate23 : PrimeChunks smallPrimes 23552 primeBlocks23 :=
  ⟨primeCheck23, primeCertificate24⟩

def primeBlocks22 : List (ℕ × List ℕ) := (1024, primeValues22) :: primeBlocks23
theorem primeCertificate22 : PrimeChunks smallPrimes 22528 primeBlocks22 :=
  ⟨primeCheck22, primeCertificate23⟩

def primeBlocks21 : List (ℕ × List ℕ) := (1024, primeValues21) :: primeBlocks22
theorem primeCertificate21 : PrimeChunks smallPrimes 21504 primeBlocks21 :=
  ⟨primeCheck21, primeCertificate22⟩

def primeBlocks20 : List (ℕ × List ℕ) := (1024, primeValues20) :: primeBlocks21
theorem primeCertificate20 : PrimeChunks smallPrimes 20480 primeBlocks20 :=
  ⟨primeCheck20, primeCertificate21⟩

def primeBlocks19 : List (ℕ × List ℕ) := (1024, primeValues19) :: primeBlocks20
theorem primeCertificate19 : PrimeChunks smallPrimes 19456 primeBlocks19 :=
  ⟨primeCheck19, primeCertificate20⟩

def primeBlocks18 : List (ℕ × List ℕ) := (1024, primeValues18) :: primeBlocks19
theorem primeCertificate18 : PrimeChunks smallPrimes 18432 primeBlocks18 :=
  ⟨primeCheck18, primeCertificate19⟩

def primeBlocks17 : List (ℕ × List ℕ) := (1024, primeValues17) :: primeBlocks18
theorem primeCertificate17 : PrimeChunks smallPrimes 17408 primeBlocks17 :=
  ⟨primeCheck17, primeCertificate18⟩

def primeBlocks16 : List (ℕ × List ℕ) := (1024, primeValues16) :: primeBlocks17
theorem primeCertificate16 : PrimeChunks smallPrimes 16384 primeBlocks16 :=
  ⟨primeCheck16, primeCertificate17⟩

def primeBlocks15 : List (ℕ × List ℕ) := (1024, primeValues15) :: primeBlocks16
theorem primeCertificate15 : PrimeChunks smallPrimes 15360 primeBlocks15 :=
  ⟨primeCheck15, primeCertificate16⟩

def primeBlocks14 : List (ℕ × List ℕ) := (1024, primeValues14) :: primeBlocks15
theorem primeCertificate14 : PrimeChunks smallPrimes 14336 primeBlocks14 :=
  ⟨primeCheck14, primeCertificate15⟩

def primeBlocks13 : List (ℕ × List ℕ) := (1024, primeValues13) :: primeBlocks14
theorem primeCertificate13 : PrimeChunks smallPrimes 13312 primeBlocks13 :=
  ⟨primeCheck13, primeCertificate14⟩

def primeBlocks12 : List (ℕ × List ℕ) := (1024, primeValues12) :: primeBlocks13
theorem primeCertificate12 : PrimeChunks smallPrimes 12288 primeBlocks12 :=
  ⟨primeCheck12, primeCertificate13⟩

def primeBlocks11 : List (ℕ × List ℕ) := (1024, primeValues11) :: primeBlocks12
theorem primeCertificate11 : PrimeChunks smallPrimes 11264 primeBlocks11 :=
  ⟨primeCheck11, primeCertificate12⟩

def primeBlocks10 : List (ℕ × List ℕ) := (1024, primeValues10) :: primeBlocks11
theorem primeCertificate10 : PrimeChunks smallPrimes 10240 primeBlocks10 :=
  ⟨primeCheck10, primeCertificate11⟩

def primeBlocks9 : List (ℕ × List ℕ) := (1024, primeValues9) :: primeBlocks10
theorem primeCertificate9 : PrimeChunks smallPrimes 9216 primeBlocks9 :=
  ⟨primeCheck9, primeCertificate10⟩

def primeBlocks8 : List (ℕ × List ℕ) := (1024, primeValues8) :: primeBlocks9
theorem primeCertificate8 : PrimeChunks smallPrimes 8192 primeBlocks8 :=
  ⟨primeCheck8, primeCertificate9⟩

def primeBlocks7 : List (ℕ × List ℕ) := (1024, primeValues7) :: primeBlocks8
theorem primeCertificate7 : PrimeChunks smallPrimes 7168 primeBlocks7 :=
  ⟨primeCheck7, primeCertificate8⟩

def primeBlocks6 : List (ℕ × List ℕ) := (1024, primeValues6) :: primeBlocks7
theorem primeCertificate6 : PrimeChunks smallPrimes 6144 primeBlocks6 :=
  ⟨primeCheck6, primeCertificate7⟩

def primeBlocks5 : List (ℕ × List ℕ) := (1024, primeValues5) :: primeBlocks6
theorem primeCertificate5 : PrimeChunks smallPrimes 5120 primeBlocks5 :=
  ⟨primeCheck5, primeCertificate6⟩

def primeBlocks4 : List (ℕ × List ℕ) := (1024, primeValues4) :: primeBlocks5
theorem primeCertificate4 : PrimeChunks smallPrimes 4096 primeBlocks4 :=
  ⟨primeCheck4, primeCertificate5⟩

def primeBlocks3 : List (ℕ × List ℕ) := (1024, primeValues3) :: primeBlocks4
theorem primeCertificate3 : PrimeChunks smallPrimes 3072 primeBlocks3 :=
  ⟨primeCheck3, primeCertificate4⟩

def primeBlocks2 : List (ℕ × List ℕ) := (1024, primeValues2) :: primeBlocks3
theorem primeCertificate2 : PrimeChunks smallPrimes 2048 primeBlocks2 :=
  ⟨primeCheck2, primeCertificate3⟩

def primeBlocks1 : List (ℕ × List ℕ) := (1024, primeValues1) :: primeBlocks2
theorem primeCertificate1 : PrimeChunks smallPrimes 1024 primeBlocks1 :=
  ⟨primeCheck1, primeCertificate2⟩

def primeBlocks0 : List (ℕ × List ℕ) := (1024, primeValues0) :: primeBlocks1
theorem primeCertificate0 : PrimeChunks smallPrimes 0 primeBlocks0 :=
  ⟨primeCheck0, primeCertificate1⟩

def verifiedPrimes : List ℕ := primeBlocks0.flatMap Prod.snd
set_option maxRecDepth 10000 in
theorem verifiedPrimePool : PrimePool 126151 [] verifiedPrimes :=
  PrimeChunks.pool smallPrimesComplete (Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by decide)))
    (by decide +kernel) primeCertificate0

open OMA.S_oeis_a381616
def proposedTerms0 := indexedPrefix.reverse

def prefixTable : List (ℕ × ℕ) := [(1, 1), (7, 4), (13, 9), (16, 8), (23, 6), (30, 25), (36, 12), (47, 10), (55, 49), (63, 15), (64, 16), (79, 14), (91, 27), (100, 20), (113, 21), (123, 22), (142, 18), (149, 35), (167, 24), (178, 169), (196, 28), (201, 33), (223, 26), (235, 85), (256, 32), (259, 57), (279, 77), (290, 30), (325, 34), (330, 39), (346, 55), (364, 38), (382, 51), (405, 40), (422, 91), (442, 36), (468, 121), (485, 42), (488, 65), (530, 44), (534, 45), (541, 529), (583, 48), (605, 119), (630, 46), (631, 95), (665, 81), (674, 143), (682, 50), (729, 63), (735, 52), (790, 54), (798, 115), (847, 56), (854, 841), (862, 187), (868, 69), (910, 62), (924, 125), (956, 87), (975, 64), (981, 133), (1032, 75), (1034, 58), (1084, 221), (1095, 60), (1122, 253), (1164, 68), (1189, 93), (1235, 70), (1289, 99), (1310, 74), (1332, 247), (1377, 66), (1381, 145), (1397, 161), (1450, 72), (1454, 289), (1527, 76), (1537, 155), (1562, 111), (1601, 203), (1610, 82), (1680, 117), (1691, 80), (1737, 209), (1770, 78), (1819, 217), (1846, 391), (1857, 86), (1877, 185), (1894, 123), (1946, 88), (2000, 105), (2039, 92), (2099, 361), (2124, 84), (2148, 377), (2206, 205), (2219, 94), (2254, 129), (2288, 341), (2318, 98), (2390, 135), (2423, 104), (2424, 323), (2514, 90), (2578, 259), (2608, 319), (2611, 96), (2712, 100), (2723, 299), (2753, 141), (2819, 106), (2866, 287), (2907, 153), (2928, 215), (2936, 116), (3014, 589), (3016, 407), (3039, 102), (3104, 175), (3148, 108), (3259, 110), (3296, 147), (3365, 611), (3378, 118), (3452, 437), (3456, 159), (3491, 112), (3533, 493), (3535, 275), (3606, 114), (3727, 120), (3744, 3721), (3769, 403), (3793, 301), (3856, 128), (3893, 165), (3979, 122), (4065, 171), (4104, 124), (4123, 329), (4159, 265), (4163, 629), (4201, 667), (4237, 132), (4303, 533), (4364, 126), (4395, 235), (4499, 134), (4542, 177), (4630, 130), (4691, 527), (4708, 343), (4711, 473), (4726, 183), (4753, 551), (4773, 142), (4910, 136), (4916, 189), (4926, 295), (5053, 851), (5057, 146), (5118, 201), (5163, 451), (5172, 245), (5206, 148), (5271, 559), (5326, 207), (5347, 140), (5486, 138), (5631, 144), (5647, 893), (5653, 305), (5654, 899), (5719, 371), (5753, 481), (5790, 158), (5813, 649), (5845, 213), (5861, 697), (5943, 152), (5989, 335), (6065, 219), (6098, 154), (6249, 150), (6368, 713), (6406, 156), (6512, 413), (6567, 160), (6593, 731), (6616, 517), (6644, 237), (6647, 703), (6732, 164), (6840, 195), (6899, 166), (6940, 427), (7062, 162), (7166, 325), (7200, 583), (7231, 168), (7330, 961), (7402, 170), (7463, 231), (7465, 817), (7581, 178), (7676, 943), (7689, 225), (7721, 1073), (7754, 172), (7890, 689), (7929, 174), (7933, 469)]
def packedTable : List (ℕ × ℕ) :=
  let data : ℕ := 0xeafbf42bbdf2563ed20acf25218f8a4387c1275fdfc0b2ece998f4a439fa4e155cea3c1e5105470fc91f84028bbfe0a2dcb0d5ec7029b5e6187ab80a4d2615fe7dc3b73e840b9d82dbce0850669c6772e01399062c9c7004b61a426afa41b77b114fbb284c5cdcae6dca1ab6d5289b5a84f5a78786cf22e7657383b0b098d854df6c1e1215ff08aab7046538c33e99c45f497094a2b07ad0d070e8561933fe0929e09a9cef449e67c17b3340889970474a9489e52216f2761d99338abc99083e4a61052160b18df043464c3ae2560fd10c2158678424234a6e0d24eb04310981f8a4c06c1f2010156fe107a7c5852bcd4201e2025aed119375cf44ba801e1d1e0e4e161136e78f6b7341c1b4613ed801b56be03b34c898da4a126ce006e65d83631302bd8400ccbdf1975e4126af181d16f01aeb700995ad88facc81a960611aac112b5518322a6018146627ea3010350902d274850d2f00d09770874ab03124385551e01028ce05e455866a2785e50c80a884c16941982e1fdc1a4fa00b079a07b3b305c9d54158e8230e7360d938d8271ba8344d920a069b075348029192832cc820de61a09b30082617dc484b5c0905aa0a12ba8489594108ac21ee53404a28f03194241189a60ba4a504424607e91880f088e1ba43c03a20502590202147aa0803cf0571de03e8e700f871c08a3640bb1af1a48d580e069e0e631e03618b01a0b7c0fc5b20642aa08f1510288a6417c4ee05c27607712e818091c84443a05a21602c10902087a00a83ca0f21d40240dd02d86980a032a06617e0260b601b856809c29404414501e091026845c0e420604010005507580d037c0841920380c40a905900c029c08c12a02408e01603d80a81c40500c803605b00e027808010003c07e06203700a017806009006403c00c017008008004803401000e002001
  (List.range 215).map fun k =>
    let word := data / (2 ^ (25 * k))
    (word % 8192, word / 8192 % 4096)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem marksEq : packedTable = prefixTable := by decide +kernel

def prefixRemainingPrimes : List ℕ := unpackPrimeGaps 128 4050 79427 0x40c085051218503040c20206042930424202020c5810a30a840a1808618141830e0c107060838508140860608503281830902146890c181880818106121c2890808309082430502181820e442050c0410306107851818386040c08e20140852c0c602140c281040c085061c4820e0818706086852030283120430814083030c183820278106020c1011c0c082061c70110243830a042890610185023028a2e28104060818a0c14206183028a04101070c0878a04041040c0c60506104030c2420502380821414382060430b081418308181821204110121810914145050c101861634403082c20312144870a0c7840608385083c109020c305060c20f0c20205022c4841e1409402140891208603120c0820818189040ca81060808c1028101162818304185060a041011c0c481101c4890c20085020c10106143821a083010c0c286140c4070a6c08c240c2870a34602021430110180830c0c18808201840624403060448918140850604185060c2021210302083ca040a043030c20a870404589020c1830428782020820502142050c0c206041c103060c806041c281101010902181850e0c4820c28284060c1861c10795041c302061030b12185030a0c7870a1c2830c1c10324241830c04289020c60312140850814603023c2861204284041c1060e140860c1438b02140850618082140c283142c183060440a0a1ca890a0470d044c286020808c180c10324101030e3808b0604281041c305080c19b0648107060808206243090c184810c3c182082c209040c2020838301101c186160c3921610182180c3010a183820824b8a041c18202381811624083102888614081840608a810a0410716281860a0c0821a140831604305080c28306281030c0c08b06043081804a03082c0850c0c202026c183041c608021420b021430d0c1420502203830a046021e0c205083c485020838318082060a0c5020208304161c48806104030604a830a18309020c483125c38f0a0410118202060a1c1030e186030a182050c48383041838226140860a10485120c1810a54187122c181103c08e02142020208301060830308181070a04103020c1830a101910e2018a06242810410485080c6050e380851e105920224183040c085060458a0a183860a24505022418206245060608901061810c06347060c0c6060e0c485022020208082031e2c085081408506046020c04188062419b0610183104030f063838508184820814784041c10104341820e3c603060818c02144860c0c38306143860c0c104300c4850c1c101100428908080911a146011e302890230302082c388144408508080880c04a042e0c3821418101040c0830404106080c189040c0890c1408604041030e243080c18181060820c122030c08184060220c82180c38b12043030608086104818a163c6832204305020c10c060c0851210101060838506104890a1c2840a10185120418f0c2c5020e0c10f0628581060c287040418b081408306204810a3078406181070c18186044c1860c18101042860208084921a0c107062078106146010a0c502260c403021418626081860250304120820306080820814481101c701060c7831208481123c7820618187060c2830808082061c283180428602244820618f0a100428a0a101040a1c106262c805241c18208184031e34483120c28306102870a041010a042860e089851408b05022c4810a18203041850304240851a1408802142051a0c1040c0818d0a10283121838c121408e0214303020c305080c6050e186060a2810302140820e0c1850e0c10104101920624103022c2050c184811e38183065840704182020c1c1012204109121030b02243022a1010110104070a0c1840a04104122c202120448512281070a0410412145050e0850310101850e08085241c1060e0c581041c183103018a0c0c109126c091061c1044028182082038f060848410242020e1888704240850c0c086042830e0e2008208184070434182060418f161c101160c0820818189040c30606041040c141811c60082063c39102142030a0c383120c10308242810c081830c041061230082062408312441810c0c41b02181880e0c1820e1438806104060844318020c28906342840a0c3821e0c183260c4040404284060820c12187830410283060c089040c2022a1018502182811018683180c7851a4418404283080c0c187100c5060a2408904300860a0c301101c18306081840a04109081840d041c485020c1850e2c3030218a89061408616281060218283260818118301030c1808c040c18902381830e18303060808502140820c401850e2c60104300850e24b8a04181860c0c20c062c203040c184042848e0c1c18e02182830208784101c3080268187220c18f12301810410281120c903122038b022008f040c3090c24382180c09e16041030e0c110041c18c0410104061450202205050e086010a3c20b081840106441810a101060e080830a28305121c10116041850220304040c3010c1438312142021a1818206300821a1420916041820e084840c242860e20202121030c04041070a04303061448a0a10308061c106061028f060c083065c301040c3850c04284160410104242090c301860a1818c0e0c1820e0cd83120c305021848b0610782062810a1c1010920140850e080830a102870a18783081408610041070a284030c1010f180c382061c40116281910c1018c10180890a4018806281030c28182060c208062818e0c04182022428606245060434103080820b0208685123c20b080818706084811e38309020c2840a40284181408202182830e0c10d0c241820e0c3090a0c2050220085020818704044861c0418b06481810c0808b140c5810c0c60c0a044850e18406060c2030a1c2840424085082c50202084811c1818c061018e241c18b1430283180c08b0e0c1890c0821204102810a041010c206010a0ca89181c581240808c0404185080808c0c14092040c3060634283020c101283008918242891a141810a0418c0a1c58422243820208205061c18b14083920608502022c085081418308140831c0c6820624a86020c6021a145020610284040c2060c2460c100c0831e082060608685021430902182840c5048a06146820c180880c04289060c18a0a10106260c2810a041851a1418406081833224104041c1880c10305080850c0410103120430506182050e3c3050630203060c10906043030a18086181430a040c2020208304240c303040c80502206820e2060106083820824104040c60a041c40324047040a0c3850c0430202140881e0c3880604183062c0891c04186040c30110243041814303202008f040c085142018410300850e0820212101070a04284040440a182008b180458a1004497082c18a1208082180c503040410302209040c3018322101820c28101120c1010a0428f0c102890c0c0890a0c20306241832e1018e020c287062c18d040410412143040a04286061040706142030a042810c141810c087860c042832c083850c0c08e0c0c3010c08082080c182061c4030e38484060818302203850208505181010c0634284180c18e020c1030808486240c6820e14082062828704285840c248840a3c2030404786101c18f040410a0a18382060c2020248583060c20f040c1841e0c28a040c085021408316044012e1c286081818c101c182061c60806102811214193122c18312044860614301122090704041060c242021e0478202084830218194181028410103050e08083041c287160c3891004104062c202020c1030c0c1870428403081408318242830c042860e0830406802050214082140c404040418c040470306041860a1c48506183820e0c1830a108860e1450208301820e081872420382060c18704180860614502080c1821824389100c385060c2051804101040c08304246030c10a070404103084408802546050e0c58106481060e24a010a0c5061c044820e1888428186070a40486040428704180880c1c18c0608208142c20304344040424089040c202082c1810a04185180410c0208183022018302242841e141830e0850c161c1820e0c302140808e021460302380880c04302141858404300890c182840c140823610103080c60f0c083850e142090418c011c182030c2c18116102870a0c2061214385081408604042890c1c1010424183080c10f08083820814483061c1011c0c2140214186087408b061c903040c1810a046061e24403081858106241060604303042818b12101821a244010410281103c30302380890a0c986040c2030a1808322183860c0c281040c5060c141861218085061c7032a042811e2008806342870618186040c4870608481283c2090a043030424382061018306143830a0430e0238082061090808141810a1820502205030608190160c083063c18c041c7830c1420612083070a285870418609022030d0a1808904103030c2008214505030c14183061018506042831a2008e0c341010a1c281040c0860434a0a10101060610106181c183102460d0a1808324146010c0c183120808e020808b2a0c487060820514081810a2408b080c1820c0418324381870c14085200c586062810308080850e0818608143010a701880c0418508080821e041070a0c1810a240880e201841624682081830514080860c0c1090214205085418206041070614217062448608380860608186181018502541851408088081418d0c24107060c581040428404041060c3428a040c18302188871004305061c18202203010a303070404103021818b020c284044028a0a1c5811004581122c50906201860c10584061430606042860220382061c101063c10f06283091604284060c6022008086100c18704043030608085181031d02080821218601040c20208182890214303261878906

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedPrefixExact :
    verifyPrefix 0 proposedTerms0 prefixTable verifiedPrimes = some ([], prefixRemainingPrimes) := by
  decide +kernel

theorem checkedPrefix : (verifyPrefix 0 proposedTerms0 prefixTable verifiedPrimes).isSome = true := by
  rw [checkedPrefixExact]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem prefixTrace : PrefixTrace (fun i => prefixTable.lookup i) 8000 proposedTerms0.reverse := by
  have ht := verifyPrefix_trace verifiedPrimePool (marks := prefixTable) (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp
      (show prefixTable.all (fun e => 0 < e.1) = true by decide) e he)) checkedPrefix
  rw [show proposedTerms0.length = 8000 by decide +kernel] at ht
  exact ht

theorem fromPackedProfile (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    build 8000 = proposedTerms0.reverse := by
  rw [marksEq] at known
  exact prefixTrace.build_eq known

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def startPackedQueues : PackedLaneTrees := ⟨(.split 0 (.split 0 (.split 0 (.split 0 (.split 0 (.split 8105 (.block (.bounded 7 0x5c82dc1720b305882bc15a0ab05482ac14a0a3050827c13a09b04e825c12a093048823c11a08f044821c10a08304081fc10207b03c81dc0ea07303881cc0da06900000000017fffffffffffffffffffffffffffffffffffffffffffffffffffff 8000 12111 8192) 8105 (by decide +kernel)) (.block (.bounded 7 0xdc86dc36a1b30da86bc35a1ab0d4869c34a1a70d0867c33a19b0cc865c3321930c8863c31a18b0c4862c30a1830c085fc2fa17b0be85dc2ea1730b885bc2da16f0b4859c2ca1630b0857c2c215b0ac855c2aa1530a8854c29a14f0a4851c28a1430a284fc27a13b09c84dc26a13709884bc25a12b094849c252123090847c23a11b08c846c22a113088843c21a10b086841c20a10308083fc1fa0ff07c83dc1ea0f307883bc1e20eb074839c1ca0e3070838c1ba0db06c835c1aa0d306a833c19a0cb064831c1920c706082fc17a0bb00000000000000000000000000000000ffffffffffffffffffffffffffffffff 8000 12111 8192) 8187 (by decide +kernel))) (.split 0 (.block (.bounded 7 0x108883c41a20b104881c41220310087fc3fa1fb0fc87ec3ea1f30f887bc3da1eb0f6879c3ca1e30f0877c3ba1df0ec875c3aa1d30ea873c3a21cb0e4871c38a1c30e0870c37a1bb00000000000000000000000000000000000000000000000000000fffffffffff 8000 12111 8192) 0 (by decide +kernel)) (.plain (.uniform 0)))) (.plain (.uniform 0))) (.plain (.uniform 0))) (.plain (.uniform 0))) (.plain (.uniform 0))), (.split 0 (.split 0 (.split 0 (.split 0 (.split 0 (.split 0 (.block (.bounded 7 0x10708204041fc0fb07d03d41e40ef07603a41cc0e507003741b40d706a03441a00cb06403141840bf05e02ec16c0b305802b41540a7053028413c09b04c0254124091046022410c08304001f40f807703a01c40dc06b034019c0c405f02e01640ac0000000000000000000000ffffffffff0000000fffffffffffffffffffffffff 8000 12111 8192) 0 (by decide +kernel)) (.plain (.uniform 0))) (.plain (.uniform 0))) (.plain (.uniform 0))) (.plain (.uniform 0))) (.plain (.uniform 0))) (.plain (.uniform 0))), (.split 0 (.split 0 (.split 8044 (.split 8044 (.split 8044 (.split 8044 (.block (.bounded 7 0x6c02cfdbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8000 12111 8192) 8044 (by decide +kernel)) (.block (.bounded 7 0x29115c06f05541b214f0a3851c25d14006002ec26404309582b023a0a204e845812610808082100fe0f303a83b00e006606f01841ae057029030808603901a00a813e34dcb76b5be67dbd6ed3f2ddbf6fdbf6ffffffffffffffffffffffffffffffff 8000 12111 8192) 8084 (by decide +kernel))) (.split 8201 (.block (.bounded 7 0x3641a110c886033812a109049432411f0f8c8103fa17a8f2467a2121ef0ba05bc3d00db8e545943b41c0865474c2ac1738a8846038a1470df05083471380d8050c32d1a905e04a43171240cd86503240a608a86182df1060bf83f02e208503245562d40ed03d038e1d08152bc36659b14ad2f24caf0f99f6243ffffffffffffffffffffffffffffffff 8000 12111 8192) 8201 (by decide +kernel)) (.block (.bounded 7 0x2640f8097c5ac26b111879459e1e315a4b0448c2a79208ae83132370e20ab054a28d914065a44621b8d70a5c5011aa10c8a4042822114308124142820cb88142e926693d887e31a25f8fb09664da2660f3896c3b32580ee88fe3b0251126058428323292188aa4781308df852c37422f11705003602270d584e0417488be45cbc2412a0058f6e0916b12a49ffffffffffffffffffffffffffffffff 8000 12111 8192) 8609 (by decide +kernel)))) (.split 8825 (.split 8825 (.block (.bounded 7 0x56832218c4aac7263181314e2c7183091b54df84e73219470ddc5142fa121cbd44c52ea9b48d425d636217309d06872dc1aa0d445ae2f69a6890259a2da1640cfc4a622f99c0cd057231c93e0ca855e2a6952cc906462321500c0a41b31517f489c51d30e17aca306002fa1504be44fa20916dc9cc5d626e1720b845ba2a27d084891d055262701d025bb0ccb4ffffffffffffffffffffffffffffffff 8000 12111 8192) 9042 (by decide +kernel)) (.block (.bounded 7 0x22f0dc88ac3db21e51406394491ee8f3085b3c721d8ee665d3bd21a0ee03392fda09ceb884c33a1d48ee083e407a034cbc73e30c9cd104464c40a1c58c647d93ff1fe0e0461c37c1fa8fb46e43001f38f885f03e01aecd8c78b36e1768f486ef3b89e58d3c5ae3451de8d005983b61cf4e7658e3361988ea8750391990ce8452b35384e12c041276189e290994f4a0618ffffffffffffffffffffffffffffffff 8000 12111 8192) 8825 (by decide +kernel))) (.split 9389 (.block (.bounded 7 0x51b24f102e9fb50d210923c83a506245105892c4a4a4013e08f640a238d3c49ad47127391b076f4e31ec4fd49934dc22e91e678f4ce2298f7c89c4c7257d10e8813d4222129a7a24b925152d89644ad21650c077c379a52109891149d210905e75649023dd23c8244882040ffa847372a3d11868e63f41b0d1527cf37c2328fa87cad4e423218816c9040348b0a8b742da06ffffffffffffffffffffffffffffffff 8000 12111 8192) 9731 (by decide +kernel)) (.block (.bounded 7 0x2ba1584bb05c0abdd39c98d5522e516cea9a5c32a05242a8653e29b56d4b644c82631666b5c52f25d9632b40525249d480b32595295144aaf550dac595ca93458428395fca04565a478e1eaec4f82b793cc8c147c23c93a4ac24e42ad9516ab453ea6a9336a982b6a1f55148b049229f14f0a4953725e12dca60517a5692eca445130c9806b0892a4834b0876243265cbffffffffffffffffffffffffffffffff 8000 12111 8192) 9389 (by decide +kernel))))) (.split 9953 (.split 9953 (.split 9953 (.block (.bounded 7 0xc4869c341d6b4b586951ffd83ec2a5a233b5840d0e603acc989ed006012b8552ab186722fb97c8cd655fb27cf42cc065d295d958bb25d42f198d6ac064829ed90cb946412e298a2a595bb31996c6b6c619b1614fcb5860ead39878b394edb0b94a4b305273049824b1c585b029664c045a6af3d33abc957f2fa1420bb55ec2f69404ae04fd2b5935ebbe210286198c6d5804781328d1c021902cffffffffffffffffffffffffffffffff 8000 12111 8192) 9953 (by decide +kernel)) (.block (.bounded 7 0xce6746bac9bfacd07523731ce6da674831e5d10d926573621cf4e4571fb5d191cd6172f3221b04e506ab353126ac6271a34e1c4ce2270e37c5878d1a7053545baecfd6fe30819f8c166f137819aedd26d1a7ad9a8cee5d6b6d9b12cfb65b36a1794d9c6513631aaad7e65235b98f4b1169db58970cc663e4b5518b8c4d260b09a05593438854b426465b94481fffffffffffffffffffffffffffffffff 8000 12111 8192) 9993 (by decide +kernel))) (.split 10701 (.block (.bounded 7 0x3cedcb8ff97962a35fdaeb479f3c61eaae308013bfdfe8fec77d3ba5de0fd87d5bb45db8fca76937b9b56fb477fbeb9d68f777d03625a7eea074b3d75f08dac7553de1eece786c93d69cc8f2972d3d31c8ee4579f35b1e1ed237303cc1e5cd54791330dc50e1e78338295e0ef8700337dd82d126f63b71d5ede265ebb39b9cdbd6f21070b8458a1605ae2040c6ec1309cffffffffffffffffffffffffffffffff 8000 12111 8192) 10701 (by decide +kernel)) (.block (.bounded 7 0x3ea5f98f87633be99ef4f216a0bcd2010f227ff3f95fbefea75dbbd9dd0fc2800b31df5cfa476138dd606f897c83e19d3ce557b93e21bf2e767faf7dfff7fbeff72e9e7a75856b9b6fffffffffffffffffffffffffffffffff 8000 12111 8192) 10819 (by decide +kernel)))) (.split 10886 (.split 10886 (.block (.bounded 7 0xed46c0babda46fab674bff9edafe8fffffffeffffdfbfffffbffffefdff76ffffffffffffffffffffffffffffffff 8000 12111 8192) 11305 (by decide +kernel)) (.block (.bounded 7 0x3509eaecb074dbe8d68ce3dfffefbffffffffff7ffff7ffff7eefffffffffffffffffffffffffffffffffff 8000 12111 8192) 10886 (by decide +kernel))) (.split 12111 (.block (.bounded 7 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8000 12111 8192) 12111 (by decide +kernel)) (.block (.bounded 7 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8000 12111 8192) 12111 (by decide +kernel)))))) (.split 0 (.split 12111 (.split 12111 (.split 12111 (.block (.bounded 7 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8000 12111 8192) 12111 (by decide +kernel)) (.block (.bounded 7 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8000 12111 8192) 12111 (by decide +kernel))) (.split 12111 (.block (.bounded 7 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8000 12111 8192) 12111 (by decide +kernel)) (.block (.bounded 7 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8000 12111 8192) 12111 (by decide +kernel)))) (.split 12111 (.split 12111 (.block (.bounded 7 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8000 12111 8192) 12111 (by decide +kernel)) (.block (.bounded 7 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8000 12111 8192) 12111 (by decide +kernel))) (.split 12111 (.block (.bounded 7 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8000 12111 8192) 12111 (by decide +kernel)) (.block (.bounded 7 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8000 12111 8192) 12111 (by decide +kernel))))) (.split 0 (.split 9440 (.split 9440 (.block (.bounded 7 0x5a0fffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffff 8000 12111 8192) 9440 (by decide +kernel)) (.block (.bounded 7 0x725fffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffff 8000 12111 8192) 9829 (by decide +kernel))) (.split 10024 (.block (.bounded 7 0x11727e8fffffffffffffefffffffffffffffffbffffffffffffffffffffffffffffffff 8000 12111 8192) 10024 (by decide +kernel)) (.block (.bounded 7 0x52928c130896dfffffffffffeffeffffffffffffff7f7ffffffffffffffffffffffffffffffff 8000 12111 8192) 10413 (by decide +kernel)))) (.split 0 (.split 10841 (.block (.bounded 7 0x5f7af9176cb19fffffffffddfffdffffffffffffbffffffffffffffffffffffffffffffffffff 8000 12111 8192) 10841 (by decide +kernel)) (.block (.bounded 7 0x366daf4cbefffffeffefffffffffffffffbfffffffffffffffffffffffffffffffffffffff 8000 12111 8192) 11262 (by decide +kernel))) (.split 0 (.block (.bounded 7 0x3d31ce4e5cfeffffffffffffffffff7f7fffffffffffffffffffffffffffffffffffffffff 8000 12111 8192) 11676 (by decide +kernel)) (.block (.bounded 7 0x1fffffffffffffffff000000000000001fffffffffffffffff 8000 12111 8192) 0 (by decide +kernel))))))) (.plain (.uniform 0)))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def startPackedLast : PackedDeadlineTree := (.split 0 (.split 0 (.split 0 (.split 0 (.split 0 (.split 0 (.split 0 (.block (.absolute 7 0x2600094002300088002100080001f076741af3067d017b105b541efd06c70197007b4819d8079281dfc078a41ca207be41dfc074a41cea07b481d2707bf41e0907be41ef940011451010441441410451050451456) 0 (by decide +kernel)) (.block (.absolute 7 0x41000f8003d000f0003b000e80039000e00036000d40034000cc0032000c40030000b8002d000b0002b000a80029000a0002704014114400400514014104410500504) 0 (by decide +kernel))) (.split 0 (.block (.absolute 7 0x160005700158005500150005300148005100140004e00134004c0012c004a0012400480011c00460011400440010c004244104041140104001144001005105041) 0 (by decide +kernel)) (.block (.absolute 7 0x6f001b8006d001b0006b001a80069001a000670019800650018c00620018400600017c005e00174005c00168005910440440400451010441401401011010) 0 (by decide +kernel)))) (.split 0 (.split 0 (.block (.absolute 7 0x20c0082002040080001fc007e001f4007c001e80079001e00077001d80075001d00073001c8007000400510414104010504100410000500) 0 (by decide +kernel)) (.block (.absolute 7 0x26400980025c009600250009300248009100240008f00234008c0022c008a0022400880021c008600214008401104044104040101004041100141045) 0 (by decide +kernel))) (.split 0 (.block (.absolute 7 0xad002b000ab002a800a9002a000a60029400a40028c00a20028400a00027c009e00274009c0026c009a00451000451000401450050010040011) 0 (by decide +kernel)) (.block (.absolute 7 0x30000bf002f800bd002f000bb002e800b9002e000b7002d800b5002d000b3002c400b0002bc00ae14110010404104400104110100404400) 0 (by decide +kernel))))) (.split 0 (.split 0 (.split 0 (.block (.absolute 7 0x35000d30034800d10034000cf0033800cd0033000cb0032800c80031c00c60031400c30030800c140000104101041144000105005004140) 0 (by decide +kernel)) (.block (.absolute 7 0xe60039400e40038c00e20038400e00037800dd0037000db0036800d90036000d70035800d550000401001050411001010410040401) 0 (by decide +kernel))) (.split 0 (.block (.absolute 7 0xf6003d400f4003cc00f2003c400f0003bc00ee003b400ec003a800e9003a000e700400010104100000000414004510504) 0 (by decide +kernel)) (.block (.absolute 7 0x430010b0042801090042001070041801050041001020040400ff003f800fd003f000fb003e800f9003e000f704040040041145004004144041144001) 0 (by decide +kernel)))) (.split 0 (.split 0 (.block (.absolute 7 0x1200047c011e00474011c0046c011a00464011800458011500450011300448011100440010f00438010d41000010041411411000440440411040) 0 (by decide +kernel)) (.block (.absolute 7 0x132004c40130004bc012e004b4012c004ac012a004a401280049c01260049401240048c012114410000410410100500100510000014) 0 (by decide +kernel))) (.split 0 (.block (.absolute 7 0x14100500013f004f8013d004f0013b004e80139004e00137004d80135004d0013301041001005144100040004040040100) 0 (by decide +kernel)) (.block (.absolute 7 0x54c01520054401500053c014e00534014c0052c01490052001470051801440050c014200401401040451040410000050001400) 0 (by decide +kernel)))))) (.split 0 (.split 0 (.split 0 (.split 0 (.block (.absolute 7 0x16500590016300588016100580015f00578015d00570015b0056401580055c015600554015400010100510500014004014500104010) 0 (by decide +kernel)) (.block (.absolute 7 0x5d80175005d00173005c80171005c0016f005b8016d005ac016a005a401680059c016601104101140004045000101044000004) 0 (by decide +kernel))) (.split 0 (.block (.absolute 7 0x62401880061c01860061401840060c0182006040180005fc017d005f0017b005e80179005e0017700410400411051040010441410000050) 0 (by decide +kernel)) (.block (.absolute 7 0x1990066001970065801940064c01920064401900063c018e00634018c0062c018a10504404010000400000110404004110) 0 (by decide +kernel)))) (.split 0 (.split 0 (.block (.absolute 7 0x1a9006a001a70069401a40068c01a20068401a00067c019e00674019c0066c019a44104045004001001101000140040000) 0 (by decide +kernel)) (.block (.absolute 7 0x1bd006f001bb006e401b8006dc01b6006d401b4006cc01b2006c401b0006bc01ae006b401ac006ac01aa00051050010040011010050041440411) 0 (by decide +kernel))) (.split 0 (.block (.absolute 7 0x1cc0072c01ca0072401c80071c01c60071401c40070c01c20070401c0006fc01be04004010104100404000110404110004) 0 (by decide +kernel)) (.block (.absolute 7 0x1dc0076c01da0076401d80075c01d60075401d30074801d10074001cf0073801cd04100101100044040140000005041100) 0 (by decide +kernel))))) (.split 0 (.split 0 (.split 0 (.block (.absolute 7 0x1eb007a801e90079c01e60079001e30078801e10078001df0077801dd00441001440000010001401000010440) 0 (by decide +kernel)) (.block (.absolute 7 0x7ec01fa007e401f8007dc01f6007d401f4007cc01f2007c401f0007bc01ee007b401ec04410414000000400514000010110104) 0 (by decide +kernel))) (.split 0 (.block (.absolute 7 0x82402080081c02060081402040080c0202008040200007fc01fe007f401fc01000100001040005000140140044005) 0 (by decide +kernel)) (.block (.absolute 7 0x880021f00878021c0086c021a0086402180085c02150085002130084402100083c020e00834020c0082c020a50040050041411401040040400001451) 0 (by decide +kernel)))) (.split 0 (.split 0 (.block (.absolute 7 0x8c0022f008b8022d008b0022b008a80229008a0022700898022500890022300888022110110400114004000410404110400100) 0 (by decide +kernel)) (.block (.absolute 7 0x8f8023d008f0023b008e80239008e00237008d80235008d00233008c8023101005000041100040141000004104040) 0 (by decide +kernel))) (.split 0 (.block (.absolute 7 0x2500093c024e00934024c0092c024a00924024800918024500910024300908024100900023f40000440050450440001011000401440) 0 (by decide +kernel)) (.block (.absolute 7 0x2600097c025e00970025b00968025900960025700958025500950025300948025114004100010500000414104500100000) 0 (by decide +kernel))))))) (.split 0 (.split 0 (.split 0 (.split 0 (.split 0 (.block (.absolute 7 0x9b8026d009b0026b009a80269009a0026700998026500990026300988026105040100000100005100041140004004) 0 (by decide +kernel)) (.block (.absolute 7 0xa00027f009f8027d009f0027b009e80279009e00275009d00273009c80271009c0026f10050040000001010401401410050050) 0 (by decide +kernel))) (.split 0 (.block (.absolute 7 0x28d00a30028b00a28028900a20028700a18028500a10028300a08028100004104410000500100104000100410) 0 (by decide +kernel)) (.block (.absolute 7 0xa78029d00a70029b00a68029800a5c029600a54029400a4c029200a44029000a3c028e04104040004100140000045104001005) 0 (by decide +kernel)))) (.split 0 (.split 0 (.block (.absolute 7 0xac002af00ab802ad00ab002ab00aa402a800a9c02a600a9402a400a8c02a100a80029f11050000400400410041050450001000) 0 (by decide +kernel)) (.block (.absolute 7 0xaf002bb00ae802b900ae002b700ad802b500ad002b300ac802b110000000400110014114400000404000) 0 (by decide +kernel))) (.split 0 (.block (.absolute 7 0xb3002cb00b2802c900b2002c700b1802c500b1002c300b0802c100b0002bf00af802bd04001140104041140040104001001040) 0 (by decide +kernel)) (.block (.absolute 7 0xb8002de00b7402dc00b6c02da00b6002d700b5802d500b5002d300b4802d100b4002cf00b3802cd41041400411000040400400050050441) 0 (by decide +kernel))))) (.split 0 (.split 0 (.split 0 (.block (.absolute 7 0xbb002eb00ba802e900ba002e700b9802e500b9002e300b8802e100114400010010100404400104000000) 0 (by decide +kernel)) (.block (.absolute 7 0x2f700bd802f500bd002f300bc802f100bc002ef00bb802ed00000044001004001041000141001000) 0 (by decide +kernel))) (.split 0 (.block (.absolute 7 0x30a00c24030800c1c030600c14030400c0c030200c04030000bfc02fe00bf402fc00bec02fa00be402f850000450400001051040051040410410) 0 (by decide +kernel)) (.block (.absolute 7 0xc5c031500c50031300c48031100c40030f00c38030d00c30030b00400000004010110410000004414004) 0 (by decide +kernel)))) (.split 0 (.split 0 (.block (.absolute 7 0xca8032900ca0032700c98032500c90032300c88032100c80031f00c74031c00c6c031a00c64031800105100001040101104001005144140) 0 (by decide +kernel)) (.block (.absolute 7 0xcf0033b00ce8033900ce0033700cd8033500cd0033300cc8033100cc0032f00cb8032d00cb0032b01401411050440041010410040440000) 0 (by decide +kernel))) (.split 0 (.block (.absolute 7 0xd18034500d10034300d08034100d00033f00cf8033d04400004100000010004004400004100) 0 (by decide +kernel)) (.block (.absolute 7 0xd60035700d54035400d4c035200d44035000d38034d00d30034b00d28034900d20034740140101001005004104001044101000) 0 (by decide +kernel)))))) (.split 0 (.split 0 (.split 0 (.split 0 (.block (.absolute 7 0x36900da0036700d98036500d8c036200d84036000d7c035d00d70035b00d68035950410040001011040450000010040040) 0 (by decide +kernel)) (.block (.absolute 7 0xdec037a00de4037800ddc037600dd4037400dcc037200dc4037000dbc036e00db4036c00dac036a10100410414100410104104014004010) 0 (by decide +kernel))) (.split 0 (.block (.absolute 7 0x38400e0c038200e04038000dfc037e00df4037c01000000040101100005000004100000) 0 (by decide +kernel)) (.block (.absolute 7 0xe4c039200e44039000e3c038d00e30038b00e28038900e20038700e18038510001000040040400011050401440001) 0 (by decide +kernel)))) (.split 0 (.split 0 (.block (.absolute 7 0xe9003a300e8803a100e80039f00e78039d00e6c039a00e64039800e5c039600e54039414000500000110004010500500410014) 0 (by decide +kernel)) (.block (.absolute 7 0xed003b300ec803b100ec003af00eb803ad00eb003ab00ea803a900ea003a700e9803a544040004005041000101144000040140) 0 (by decide +kernel))) (.split 0 (.block (.absolute 7 0xf1403c400f0c03c200f0403c000efc03be00ef403bb00ee803b900ee003b700ed803b540040410011040410441401400000010) 0 (by decide +kernel)) (.block (.absolute 7 0x3d100f4003ce00f3403cc00f2c03ca00f2403c800f1c03c600404000014100104000004010010004) 0 (by decide +kernel))))) (.split 0 (.split 0 (.split 0 (.block (.absolute 7 0x3df00f7803dd00f7003db00f6803d900f6003d700f5803d400f4c03d200040000001044101004144001040100) 0 (by decide +kernel)) (.block (.absolute 7 0xfac03ea00fa403e800f9c03e600f9403e400f8c03e200f8403e001040001000001000050001401001401) 0 (by decide +kernel))) (.split 0 (.block (.absolute 7 0x3fc00fec03fa00fe403f800fdc03f600fd403f400fcc03f200fc403f000fbc03ee00fb403ec14110104100404014110000504000100) 0 (by decide +kernel)) (.block (.absolute 7 0x40d01030040b0102404070101804050101004030100804010100003ff00ff803fd01100001044000100044005041100140) 0 (by decide +kernel)))) (.split 0 (.split 0 (.block (.absolute 7 0x106c041a0106404180105c04160105404140104c04120104404100103c040e00011000000051001000441000440441) 0 (by decide +kernel)) (.block (.absolute 7 0x42a010a404280109c04260109404240108c04220108404200107c041e01074041c10404004100004510400100100104100) 0 (by decide +kernel))) (.split 0 (.block (.absolute 7 0x435010d00433010c80431010c0042f010b8042d010b0042b04100040000105000100000004005001) 0 (by decide +kernel)) (.block (.absolute 7 0x44501110044301108044101100043f010f8043d010ec043a010e40438010dc043640040441000400000410401011410010) 0 (by decide +kernel)))))))) (.split 0 (.split 0 (.split 0 (.split 0 (.split 0 (.split 0 (.block (.absolute 7 0x1158045501150045301148045101140044f01138044d01130044b01128044901120044610400114400110400004114014010000) 0 (by decide +kernel)) (.block (.absolute 7 0x4640118c046101180045f01178045d01170045b01168045901160045744005044000000140101040100000100) 0 (by decide +kernel))) (.split 0 (.block (.absolute 7 0x46f011b8046d011b0046b011a80469011a0046701198046510040000450041010010000000041000) 0 (by decide +kernel)) (.block (.absolute 7 0x11fc047e011f4047c011ec047a011e40478011dc0476011d40474011cc0472011c4047004110110104000410014400100500010) 0 (by decide +kernel)))) (.split 0 (.split 0 (.block (.absolute 7 0x1240048f01238048d0122c048a0122404880121c04860121404840120c048201204048040140044000044000101041104004104) 0 (by decide +kernel)) (.block (.absolute 7 0x49d01270049b01268049901260049701258049501250049301248049100401011040000001040000450010050) 0 (by decide +kernel))) (.split 0 (.block (.absolute 7 0x12b004ab012a804a9012a004a70129804a40128c04a20128404a00127c049e00000404010500100014414000000504) 0 (by decide +kernel)) (.block (.absolute 7 0x4bb012e804b9012e004b7012d804b5012d004b3012c804b1012c004af012b804ad01044004101001104001104000104004) 0 (by decide +kernel))))) (.split 0 (.split 0 (.split 0 (.block (.absolute 7 0x4ca0132404c80131c04c60131404c40130c04c20130404c0012fc04be012f404bc51000440400010051000010001400410) 0 (by decide +kernel)) (.block (.absolute 7 0x136c04da0136404d80135c04d60135404d40134804d10134004cf0133804cd0133004cb04500000514014100410400104000010) 0 (by decide +kernel))) (.split 0 (.block (.absolute 7 0x4e60139404e40138c04e20138404e00137c04de0137404dc00040000000044041001004001040041) 0 (by decide +kernel)) (.block (.absolute 7 0x4f5013d004f3013c804f1013c004ef013b804ed013b004eb013a804e9013a004e701400001010050001001040050441001) 0 (by decide +kernel)))) (.split 0 (.split 0 (.block (.absolute 7 0x141405040140c0502014040500013fc04fe013f404fc013ec04fa013e404f8013dc04f604004110010404004410014000104410) 0 (by decide +kernel)) (.block (.absolute 7 0x1450051301448051101440050f01438050d01430050b0142805080141c050600104000101005040004100044004005) 0 (by decide +kernel))) (.split 0 (.block (.absolute 7 0x5220148405200147c051d01470051b01468051901460051701458051540441400401410000050000001400000) 0 (by decide +kernel)) (.block (.absolute 7 0x14b8052d014b0052b014a80529014a0052701498052501490052300004004000100110104404014100000) 0 (by decide +kernel)))))) (.split 0 (.split 0 (.split 0 (.split 0 (.block (.absolute 7 0x540014fc053e014f4053c014ec053a014e40538014dc0536014d40533014c80531014c0052f00100041140101005001000144041044) 0 (by decide +kernel)) (.block (.absolute 7 0x1530054b01528054901520054701518054501510054301508054100401000451000011400000040400001) 0 (by decide +kernel))) (.split 0 (.block (.absolute 7 0x1560055701558055501550055301548055101540054f01538054d00104110100000404000000500010014) 0 (by decide +kernel)) (.block (.absolute 7 0x569015a005670159805640158c056201580055f01578055d01570055b01568055900041104005000044000044104004044) 0 (by decide +kernel)))) (.split 0 (.split 0 (.block (.absolute 7 0x15d80574015cc0572015c40570015bc056e015b4056c015ac056a00041410401040000000401010040001) 0 (by decide +kernel)) (.block (.absolute 7 0x1610058301608058101600057f015f8057d015f0057b015e80579015e0057704010404100010100500000010400504) 0 (by decide +kernel))) (.split 0 (.block (.absolute 7 0x59101640058f01638058d01630058b01628058901620058701618058504005100001044005005004000040000) 0 (by decide +kernel)) (.block (.absolute 7 0x59e01674059c0166c059a0166405980165c05960165405940164c059211040440000010001000011401401000) 0 (by decide +kernel))))) (.split 0 (.split 0 (.split 0 (.block (.absolute 7 0x16ac05a9016a005a70169805a50169005a30168805a101680059f00400100014000010110400400404100) 0 (by decide +kernel)) (.block (.absolute 7 0x5bb016e805b9016e005b7016d805b5016d005b3016c805b1016c005af016b405ac40004105040044000044100040040041) 0 (by decide +kernel))) (.split 0 (.block (.absolute 7 0x171405c40170c05c20170405c0016fc05be016f405bc00010011000011040400000050000040) 0 (by decide +kernel)) (.block (.absolute 7 0x173c05ce0173405cc0172c05ca0172405c80171c05c600000000400400500014010110000100) 0 (by decide +kernel)))) (.split 0 (.split 0 (.block (.absolute 7 0x5e00177c05de0177405dc0176c05da0176405d80175c05d60175405d40174c05d20174405d041004000044000004144101041001045) 0 (by decide +kernel)) (.block (.absolute 7 0x17b805ed017b005eb017a805e9017a005e70179805e50179005e30178805e100000440000410050041001410440010) 0 (by decide +kernel))) (.split 0 (.block (.absolute 7 0x17e405f8017d805f5017d005f3017c805f1017c005ef00000000000014110000014000010510) 0 (by decide +kernel)) (.plain (.uniform 0))))))) (.plain (.uniform 0))))
def startQueues := startPackedQueues.expand
def startLast := startPackedLast.expand
def startPacked : PackedShortReplayState :=
  ⟨[], startPackedQueues, startPackedLast, prefixRemainingPrimes⟩
def startState : ShortReplayState := startPacked.expand indexedPrefix

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem startLastEq : startLast = verifiedIndex.lastPositions := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem startPool : PrimePool 126151 indexedPrefix prefixRemainingPrimes := by
  have pool := verifyPrefix_remaining verifiedPrimePool (marks := prefixTable) (by decide)
    (fun e he => of_decide_eq_true (List.all_eq_true.mp
      (show prefixTable.all (fun e => 0 < e.1) = true by decide) e he)) checkedPrefixExact
  simpa only [proposedTerms0, List.reverse_reverse] using pool

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem startGuard (lane : ResidueLane) : (startQueues.get lane).checkLeaves
    (fun i d => checkSavedDeadline (shortHistory 12111 indexedPrefix).length
      (verifiedIndex.usedShort 14 12111) (lastAt 14 startLast)
      Nat.primeFactorsList (lane.value i) d) 13 0 = true := by
  cases lane <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem startProtected : savedQueuesProtected 13 12111
    (shortHistory 12111 indexedPrefix) startQueues = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem startPositive : ∀ a ∈ indexedPrefix, 0 < a := by
  have check : indexedPrefix.all (fun a => decide (0 < a)) = true := by decide +kernel
  exact fun a h => of_decide_eq_true (List.all_eq_true.mp check a h)

theorem startLarge (a : ℕ) (member : a ∈ indexedPrefix) (above : 12111 < a) : a.Prime := by
  have trace : PrefixTrace (fun i => prefixTable.lookup i) 8000 indexedPrefix := by
    simpa only [proposedTerms0, List.reverse_reverse] using prefixTrace
  have markBound (i m : ℕ) (mark : prefixTable.lookup i = some m) : m ≤ 12111 := by
    obtain ⟨earlier, later, eq, _⟩ := List.lookup_eq_some_iff.mp mark
    have mem : (i, m) ∈ prefixTable := by rw [eq]; simp
    have checked : prefixTable.all (fun e => decide (e.2 ≤ 12111)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp checked _ mem)
  exact trace.large_prime markBound a member above

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem startSound (profile : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    startState.Sound 13 12111 126151 8000 := by
  have eq : indexedPrefix = build 8000 := by
    symm
    simpa only [proposedTerms0, List.reverse_reverse] using fromPackedProfile profile
  exact ShortReplayState.sound_of_saved_short eq (by decide) (by decide) startPositive startLarge
    startPool verifiedIndex_eq startLastEq startGuard startProtected

def rangeState0 : ℕ × PackedShortReplayState := (8000, startPacked)
theorem rangeSound0 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState0.2.expand indexedPrefix).Sound 13 12111 126151 rangeState0.1 :=
  startSound known

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint1 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState0 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState1 : ℕ × PackedShortReplayState := rangeCheckpoint1.val
theorem rangeSound1 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState1.2.expand indexedPrefix).Sound 13 12111 126151 rangeState1.1 :=
  rangeCheckpoint1.sound (by decide) (rangeSound0 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint2 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState1 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState2 : ℕ × PackedShortReplayState := rangeCheckpoint2.val
theorem rangeSound2 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState2.2.expand indexedPrefix).Sound 13 12111 126151 rangeState2.1 :=
  rangeCheckpoint2.sound (by decide) (rangeSound1 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint3 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState2 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState3 : ℕ × PackedShortReplayState := rangeCheckpoint3.val
theorem rangeSound3 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState3.2.expand indexedPrefix).Sound 13 12111 126151 rangeState3.1 :=
  rangeCheckpoint3.sound (by decide) (rangeSound2 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint4 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState3 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState4 : ℕ × PackedShortReplayState := rangeCheckpoint4.val
theorem rangeSound4 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState4.2.expand indexedPrefix).Sound 13 12111 126151 rangeState4.1 :=
  rangeCheckpoint4.sound (by decide) (rangeSound3 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint5 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState4 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState5 : ℕ × PackedShortReplayState := rangeCheckpoint5.val
theorem rangeSound5 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState5.2.expand indexedPrefix).Sound 13 12111 126151 rangeState5.1 :=
  rangeCheckpoint5.sound (by decide) (rangeSound4 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint6 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState5 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState6 : ℕ × PackedShortReplayState := rangeCheckpoint6.val
theorem rangeSound6 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState6.2.expand indexedPrefix).Sound 13 12111 126151 rangeState6.1 :=
  rangeCheckpoint6.sound (by decide) (rangeSound5 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint7 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState6 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState7 : ℕ × PackedShortReplayState := rangeCheckpoint7.val
theorem rangeSound7 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState7.2.expand indexedPrefix).Sound 13 12111 126151 rangeState7.1 :=
  rangeCheckpoint7.sound (by decide) (rangeSound6 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint8 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState7 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState8 : ℕ × PackedShortReplayState := rangeCheckpoint8.val
theorem rangeSound8 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState8.2.expand indexedPrefix).Sound 13 12111 126151 rangeState8.1 :=
  rangeCheckpoint8.sound (by decide) (rangeSound7 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint9 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState8 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState9 : ℕ × PackedShortReplayState := rangeCheckpoint9.val
theorem rangeSound9 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState9.2.expand indexedPrefix).Sound 13 12111 126151 rangeState9.1 :=
  rangeCheckpoint9.sound (by decide) (rangeSound8 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint10 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState9 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState10 : ℕ × PackedShortReplayState := rangeCheckpoint10.val
theorem rangeSound10 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState10.2.expand indexedPrefix).Sound 13 12111 126151 rangeState10.1 :=
  rangeCheckpoint10.sound (by decide) (rangeSound9 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint11 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState10 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState11 : ℕ × PackedShortReplayState := rangeCheckpoint11.val
theorem rangeSound11 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState11.2.expand indexedPrefix).Sound 13 12111 126151 rangeState11.1 :=
  rangeCheckpoint11.sound (by decide) (rangeSound10 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint12 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState11 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState12 : ℕ × PackedShortReplayState := rangeCheckpoint12.val
theorem rangeSound12 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState12.2.expand indexedPrefix).Sound 13 12111 126151 rangeState12.1 :=
  rangeCheckpoint12.sound (by decide) (rangeSound11 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint13 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState12 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState13 : ℕ × PackedShortReplayState := rangeCheckpoint13.val
theorem rangeSound13 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState13.2.expand indexedPrefix).Sound 13 12111 126151 rangeState13.1 :=
  rangeCheckpoint13.sound (by decide) (rangeSound12 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint14 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState13 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState14 : ℕ × PackedShortReplayState := rangeCheckpoint14.val
theorem rangeSound14 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState14.2.expand indexedPrefix).Sound 13 12111 126151 rangeState14.1 :=
  rangeCheckpoint14.sound (by decide) (rangeSound13 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint15 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState14 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState15 : ℕ × PackedShortReplayState := rangeCheckpoint15.val
theorem rangeSound15 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState15.2.expand indexedPrefix).Sound 13 12111 126151 rangeState15.1 :=
  rangeCheckpoint15.sound (by decide) (rangeSound14 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint16 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState15 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState16 : ℕ × PackedShortReplayState := rangeCheckpoint16.val
theorem rangeSound16 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState16.2.expand indexedPrefix).Sound 13 12111 126151 rangeState16.1 :=
  rangeCheckpoint16.sound (by decide) (rangeSound15 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint17 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState16 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState17 : ℕ × PackedShortReplayState := rangeCheckpoint17.val
theorem rangeSound17 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState17.2.expand indexedPrefix).Sound 13 12111 126151 rangeState17.1 :=
  rangeCheckpoint17.sound (by decide) (rangeSound16 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint18 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState17 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState18 : ℕ × PackedShortReplayState := rangeCheckpoint18.val
theorem rangeSound18 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState18.2.expand indexedPrefix).Sound 13 12111 126151 rangeState18.1 :=
  rangeCheckpoint18.sound (by decide) (rangeSound17 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint19 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState18 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState19 : ℕ × PackedShortReplayState := rangeCheckpoint19.val
theorem rangeSound19 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState19.2.expand indexedPrefix).Sound 13 12111 126151 rangeState19.1 :=
  rangeCheckpoint19.sound (by decide) (rangeSound18 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint20 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState19 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState20 : ℕ × PackedShortReplayState := rangeCheckpoint20.val
theorem rangeSound20 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState20.2.expand indexedPrefix).Sound 13 12111 126151 rangeState20.1 :=
  rangeCheckpoint20.sound (by decide) (rangeSound19 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint21 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState20 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState21 : ℕ × PackedShortReplayState := rangeCheckpoint21.val
theorem rangeSound21 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState21.2.expand indexedPrefix).Sound 13 12111 126151 rangeState21.1 :=
  rangeCheckpoint21.sound (by decide) (rangeSound20 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint22 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState21 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState22 : ℕ × PackedShortReplayState := rangeCheckpoint22.val
theorem rangeSound22 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState22.2.expand indexedPrefix).Sound 13 12111 126151 rangeState22.1 :=
  rangeCheckpoint22.sound (by decide) (rangeSound21 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint23 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState22 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState23 : ℕ × PackedShortReplayState := rangeCheckpoint23.val
theorem rangeSound23 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState23.2.expand indexedPrefix).Sound 13 12111 126151 rangeState23.1 :=
  rangeCheckpoint23.sound (by decide) (rangeSound22 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint24 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState23 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState24 : ℕ × PackedShortReplayState := rangeCheckpoint24.val
theorem rangeSound24 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState24.2.expand indexedPrefix).Sound 13 12111 126151 rangeState24.1 :=
  rangeCheckpoint24.sound (by decide) (rangeSound23 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint25 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState24 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState25 : ℕ × PackedShortReplayState := rangeCheckpoint25.val
theorem rangeSound25 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState25.2.expand indexedPrefix).Sound 13 12111 126151 rangeState25.1 :=
  rangeCheckpoint25.sound (by decide) (rangeSound24 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint26 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState25 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState26 : ℕ × PackedShortReplayState := rangeCheckpoint26.val
theorem rangeSound26 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState26.2.expand indexedPrefix).Sound 13 12111 126151 rangeState26.1 :=
  rangeCheckpoint26.sound (by decide) (rangeSound25 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint27 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState26 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState27 : ℕ × PackedShortReplayState := rangeCheckpoint27.val
theorem rangeSound27 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState27.2.expand indexedPrefix).Sound 13 12111 126151 rangeState27.1 :=
  rangeCheckpoint27.sound (by decide) (rangeSound26 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint28 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState27 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState28 : ℕ × PackedShortReplayState := rangeCheckpoint28.val
theorem rangeSound28 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState28.2.expand indexedPrefix).Sound 13 12111 126151 rangeState28.1 :=
  rangeCheckpoint28.sound (by decide) (rangeSound27 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint29 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState28 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState29 : ℕ × PackedShortReplayState := rangeCheckpoint29.val
theorem rangeSound29 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState29.2.expand indexedPrefix).Sound 13 12111 126151 rangeState29.1 :=
  rangeCheckpoint29.sound (by decide) (rangeSound28 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint30 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState29 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState30 : ℕ × PackedShortReplayState := rangeCheckpoint30.val
theorem rangeSound30 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState30.2.expand indexedPrefix).Sound 13 12111 126151 rangeState30.1 :=
  rangeCheckpoint30.sound (by decide) (rangeSound29 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint31 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState30 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState31 : ℕ × PackedShortReplayState := rangeCheckpoint31.val
theorem rangeSound31 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState31.2.expand indexedPrefix).Sound 13 12111 126151 rangeState31.1 :=
  rangeCheckpoint31.sound (by decide) (rangeSound30 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint32 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState31 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState32 : ℕ × PackedShortReplayState := rangeCheckpoint32.val
theorem rangeSound32 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState32.2.expand indexedPrefix).Sound 13 12111 126151 rangeState32.1 :=
  rangeCheckpoint32.sound (by decide) (rangeSound31 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint33 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState32 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState33 : ℕ × PackedShortReplayState := rangeCheckpoint33.val
theorem rangeSound33 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState33.2.expand indexedPrefix).Sound 13 12111 126151 rangeState33.1 :=
  rangeCheckpoint33.sound (by decide) (rangeSound32 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint34 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState33 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState34 : ℕ × PackedShortReplayState := rangeCheckpoint34.val
theorem rangeSound34 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState34.2.expand indexedPrefix).Sound 13 12111 126151 rangeState34.1 :=
  rangeCheckpoint34.sound (by decide) (rangeSound33 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint35 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState34 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState35 : ℕ × PackedShortReplayState := rangeCheckpoint35.val
theorem rangeSound35 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState35.2.expand indexedPrefix).Sound 13 12111 126151 rangeState35.1 :=
  rangeCheckpoint35.sound (by decide) (rangeSound34 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint36 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState35 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState36 : ℕ × PackedShortReplayState := rangeCheckpoint36.val
theorem rangeSound36 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState36.2.expand indexedPrefix).Sound 13 12111 126151 rangeState36.1 :=
  rangeCheckpoint36.sound (by decide) (rangeSound35 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint37 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState36 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState37 : ℕ × PackedShortReplayState := rangeCheckpoint37.val
theorem rangeSound37 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState37.2.expand indexedPrefix).Sound 13 12111 126151 rangeState37.1 :=
  rangeCheckpoint37.sound (by decide) (rangeSound36 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint38 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState37 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState38 : ℕ × PackedShortReplayState := rangeCheckpoint38.val
theorem rangeSound38 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState38.2.expand indexedPrefix).Sound 13 12111 126151 rangeState38.1 :=
  rangeCheckpoint38.sound (by decide) (rangeSound37 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint39 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState38 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState39 : ℕ × PackedShortReplayState := rangeCheckpoint39.val
theorem rangeSound39 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState39.2.expand indexedPrefix).Sound 13 12111 126151 rangeState39.1 :=
  rangeCheckpoint39.sound (by decide) (rangeSound38 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint40 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState39 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState40 : ℕ × PackedShortReplayState := rangeCheckpoint40.val
theorem rangeSound40 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState40.2.expand indexedPrefix).Sound 13 12111 126151 rangeState40.1 :=
  rangeCheckpoint40.sound (by decide) (rangeSound39 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint41 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState40 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState41 : ℕ × PackedShortReplayState := rangeCheckpoint41.val
theorem rangeSound41 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState41.2.expand indexedPrefix).Sound 13 12111 126151 rangeState41.1 :=
  rangeCheckpoint41.sound (by decide) (rangeSound40 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint42 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState41 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState42 : ℕ × PackedShortReplayState := rangeCheckpoint42.val
theorem rangeSound42 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState42.2.expand indexedPrefix).Sound 13 12111 126151 rangeState42.1 :=
  rangeCheckpoint42.sound (by decide) (rangeSound41 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint43 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState42 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState43 : ℕ × PackedShortReplayState := rangeCheckpoint43.val
theorem rangeSound43 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState43.2.expand indexedPrefix).Sound 13 12111 126151 rangeState43.1 :=
  rangeCheckpoint43.sound (by decide) (rangeSound42 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint44 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState43 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState44 : ℕ × PackedShortReplayState := rangeCheckpoint44.val
theorem rangeSound44 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState44.2.expand indexedPrefix).Sound 13 12111 126151 rangeState44.1 :=
  rangeCheckpoint44.sound (by decide) (rangeSound43 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint45 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState44 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState45 : ℕ × PackedShortReplayState := rangeCheckpoint45.val
theorem rangeSound45 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState45.2.expand indexedPrefix).Sound 13 12111 126151 rangeState45.1 :=
  rangeCheckpoint45.sound (by decide) (rangeSound44 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint46 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState45 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState46 : ℕ × PackedShortReplayState := rangeCheckpoint46.val
theorem rangeSound46 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState46.2.expand indexedPrefix).Sound 13 12111 126151 rangeState46.1 :=
  rangeCheckpoint46.sound (by decide) (rangeSound45 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint47 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState46 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState47 : ℕ × PackedShortReplayState := rangeCheckpoint47.val
theorem rangeSound47 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState47.2.expand indexedPrefix).Sound 13 12111 126151 rangeState47.1 :=
  rangeCheckpoint47.sound (by decide) (rangeSound46 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint48 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState47 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState48 : ℕ × PackedShortReplayState := rangeCheckpoint48.val
theorem rangeSound48 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState48.2.expand indexedPrefix).Sound 13 12111 126151 rangeState48.1 :=
  rangeCheckpoint48.sound (by decide) (rangeSound47 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint49 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState48 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState49 : ℕ × PackedShortReplayState := rangeCheckpoint49.val
theorem rangeSound49 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState49.2.expand indexedPrefix).Sound 13 12111 126151 rangeState49.1 :=
  rangeCheckpoint49.sound (by decide) (rangeSound48 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint50 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState49 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState50 : ℕ × PackedShortReplayState := rangeCheckpoint50.val
theorem rangeSound50 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState50.2.expand indexedPrefix).Sound 13 12111 126151 rangeState50.1 :=
  rangeCheckpoint50.sound (by decide) (rangeSound49 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint51 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState50 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState51 : ℕ × PackedShortReplayState := rangeCheckpoint51.val
theorem rangeSound51 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState51.2.expand indexedPrefix).Sound 13 12111 126151 rangeState51.1 :=
  rangeCheckpoint51.sound (by decide) (rangeSound50 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint52 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState51 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState52 : ℕ × PackedShortReplayState := rangeCheckpoint52.val
theorem rangeSound52 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState52.2.expand indexedPrefix).Sound 13 12111 126151 rangeState52.1 :=
  rangeCheckpoint52.sound (by decide) (rangeSound51 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint53 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState52 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState53 : ℕ × PackedShortReplayState := rangeCheckpoint53.val
theorem rangeSound53 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState53.2.expand indexedPrefix).Sound 13 12111 126151 rangeState53.1 :=
  rangeCheckpoint53.sound (by decide) (rangeSound52 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint54 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState53 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState54 : ℕ × PackedShortReplayState := rangeCheckpoint54.val
theorem rangeSound54 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState54.2.expand indexedPrefix).Sound 13 12111 126151 rangeState54.1 :=
  rangeCheckpoint54.sound (by decide) (rangeSound53 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint55 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState54 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState55 : ℕ × PackedShortReplayState := rangeCheckpoint55.val
theorem rangeSound55 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState55.2.expand indexedPrefix).Sound 13 12111 126151 rangeState55.1 :=
  rangeCheckpoint55.sound (by decide) (rangeSound54 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint56 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState55 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState56 : ℕ × PackedShortReplayState := rangeCheckpoint56.val
theorem rangeSound56 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState56.2.expand indexedPrefix).Sound 13 12111 126151 rangeState56.1 :=
  rangeCheckpoint56.sound (by decide) (rangeSound55 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint57 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState56 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState57 : ℕ × PackedShortReplayState := rangeCheckpoint57.val
theorem rangeSound57 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState57.2.expand indexedPrefix).Sound 13 12111 126151 rangeState57.1 :=
  rangeCheckpoint57.sound (by decide) (rangeSound56 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint58 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState57 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState58 : ℕ × PackedShortReplayState := rangeCheckpoint58.val
theorem rangeSound58 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState58.2.expand indexedPrefix).Sound 13 12111 126151 rangeState58.1 :=
  rangeCheckpoint58.sound (by decide) (rangeSound57 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint59 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState58 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState59 : ℕ × PackedShortReplayState := rangeCheckpoint59.val
theorem rangeSound59 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState59.2.expand indexedPrefix).Sound 13 12111 126151 rangeState59.1 :=
  rangeCheckpoint59.sound (by decide) (rangeSound58 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint60 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState59 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState60 : ℕ × PackedShortReplayState := rangeCheckpoint60.val
theorem rangeSound60 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState60.2.expand indexedPrefix).Sound 13 12111 126151 rangeState60.1 :=
  rangeCheckpoint60.sound (by decide) (rangeSound59 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint61 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState60 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState61 : ℕ × PackedShortReplayState := rangeCheckpoint61.val
theorem rangeSound61 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState61.2.expand indexedPrefix).Sound 13 12111 126151 rangeState61.1 :=
  rangeCheckpoint61.sound (by decide) (rangeSound60 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint62 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState61 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState62 : ℕ × PackedShortReplayState := rangeCheckpoint62.val
theorem rangeSound62 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState62.2.expand indexedPrefix).Sound 13 12111 126151 rangeState62.1 :=
  rangeCheckpoint62.sound (by decide) (rangeSound61 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint63 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState62 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState63 : ℕ × PackedShortReplayState := rangeCheckpoint63.val
theorem rangeSound63 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState63.2.expand indexedPrefix).Sound 13 12111 126151 rangeState63.1 :=
  rangeCheckpoint63.sound (by decide) (rangeSound62 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint64 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState63 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState64 : ℕ × PackedShortReplayState := rangeCheckpoint64.val
theorem rangeSound64 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState64.2.expand indexedPrefix).Sound 13 12111 126151 rangeState64.1 :=
  rangeCheckpoint64.sound (by decide) (rangeSound63 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint65 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState64 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState65 : ℕ × PackedShortReplayState := rangeCheckpoint65.val
theorem rangeSound65 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState65.2.expand indexedPrefix).Sound 13 12111 126151 rangeState65.1 :=
  rangeCheckpoint65.sound (by decide) (rangeSound64 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint66 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState65 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState66 : ℕ × PackedShortReplayState := rangeCheckpoint66.val
theorem rangeSound66 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState66.2.expand indexedPrefix).Sound 13 12111 126151 rangeState66.1 :=
  rangeCheckpoint66.sound (by decide) (rangeSound65 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint67 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState66 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState67 : ℕ × PackedShortReplayState := rangeCheckpoint67.val
theorem rangeSound67 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState67.2.expand indexedPrefix).Sound 13 12111 126151 rangeState67.1 :=
  rangeCheckpoint67.sound (by decide) (rangeSound66 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint68 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState67 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState68 : ℕ × PackedShortReplayState := rangeCheckpoint68.val
theorem rangeSound68 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState68.2.expand indexedPrefix).Sound 13 12111 126151 rangeState68.1 :=
  rangeCheckpoint68.sound (by decide) (rangeSound67 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint69 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState68 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState69 : ℕ × PackedShortReplayState := rangeCheckpoint69.val
theorem rangeSound69 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState69.2.expand indexedPrefix).Sound 13 12111 126151 rangeState69.1 :=
  rangeCheckpoint69.sound (by decide) (rangeSound68 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint70 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState69 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState70 : ℕ × PackedShortReplayState := rangeCheckpoint70.val
theorem rangeSound70 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState70.2.expand indexedPrefix).Sound 13 12111 126151 rangeState70.1 :=
  rangeCheckpoint70.sound (by decide) (rangeSound69 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint71 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState70 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState71 : ℕ × PackedShortReplayState := rangeCheckpoint71.val
theorem rangeSound71 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState71.2.expand indexedPrefix).Sound 13 12111 126151 rangeState71.1 :=
  rangeCheckpoint71.sound (by decide) (rangeSound70 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint72 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState71 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState72 : ℕ × PackedShortReplayState := rangeCheckpoint72.val
theorem rangeSound72 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState72.2.expand indexedPrefix).Sound 13 12111 126151 rangeState72.1 :=
  rangeCheckpoint72.sound (by decide) (rangeSound71 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint73 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState72 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState73 : ℕ × PackedShortReplayState := rangeCheckpoint73.val
theorem rangeSound73 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState73.2.expand indexedPrefix).Sound 13 12111 126151 rangeState73.1 :=
  rangeCheckpoint73.sound (by decide) (rangeSound72 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint74 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState73 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState74 : ℕ × PackedShortReplayState := rangeCheckpoint74.val
theorem rangeSound74 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState74.2.expand indexedPrefix).Sound 13 12111 126151 rangeState74.1 :=
  rangeCheckpoint74.sound (by decide) (rangeSound73 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint75 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState74 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState75 : ℕ × PackedShortReplayState := rangeCheckpoint75.val
theorem rangeSound75 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState75.2.expand indexedPrefix).Sound 13 12111 126151 rangeState75.1 :=
  rangeCheckpoint75.sound (by decide) (rangeSound74 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint76 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState75 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState76 : ℕ × PackedShortReplayState := rangeCheckpoint76.val
theorem rangeSound76 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState76.2.expand indexedPrefix).Sound 13 12111 126151 rangeState76.1 :=
  rangeCheckpoint76.sound (by decide) (rangeSound75 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint77 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState76 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState77 : ℕ × PackedShortReplayState := rangeCheckpoint77.val
theorem rangeSound77 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState77.2.expand indexedPrefix).Sound 13 12111 126151 rangeState77.1 :=
  rangeCheckpoint77.sound (by decide) (rangeSound76 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint78 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState77 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState78 : ℕ × PackedShortReplayState := rangeCheckpoint78.val
theorem rangeSound78 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState78.2.expand indexedPrefix).Sound 13 12111 126151 rangeState78.1 :=
  rangeCheckpoint78.sound (by decide) (rangeSound77 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint79 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState78 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState79 : ℕ × PackedShortReplayState := rangeCheckpoint79.val
theorem rangeSound79 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState79.2.expand indexedPrefix).Sound 13 12111 126151 rangeState79.1 :=
  rangeCheckpoint79.sound (by decide) (rangeSound78 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint80 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState79 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState80 : ℕ × PackedShortReplayState := rangeCheckpoint80.val
theorem rangeSound80 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState80.2.expand indexedPrefix).Sound 13 12111 126151 rangeState80.1 :=
  rangeCheckpoint80.sound (by decide) (rangeSound79 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint81 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState80 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState81 : ℕ × PackedShortReplayState := rangeCheckpoint81.val
theorem rangeSound81 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState81.2.expand indexedPrefix).Sound 13 12111 126151 rangeState81.1 :=
  rangeCheckpoint81.sound (by decide) (rangeSound80 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint82 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState81 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState82 : ℕ × PackedShortReplayState := rangeCheckpoint82.val
theorem rangeSound82 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState82.2.expand indexedPrefix).Sound 13 12111 126151 rangeState82.1 :=
  rangeCheckpoint82.sound (by decide) (rangeSound81 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint83 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState82 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState83 : ℕ × PackedShortReplayState := rangeCheckpoint83.val
theorem rangeSound83 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState83.2.expand indexedPrefix).Sound 13 12111 126151 rangeState83.1 :=
  rangeCheckpoint83.sound (by decide) (rangeSound82 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint84 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState83 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState84 : ℕ × PackedShortReplayState := rangeCheckpoint84.val
theorem rangeSound84 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState84.2.expand indexedPrefix).Sound 13 12111 126151 rangeState84.1 :=
  rangeCheckpoint84.sound (by decide) (rangeSound83 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint85 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState84 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState85 : ℕ × PackedShortReplayState := rangeCheckpoint85.val
theorem rangeSound85 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState85.2.expand indexedPrefix).Sound 13 12111 126151 rangeState85.1 :=
  rangeCheckpoint85.sound (by decide) (rangeSound84 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint86 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState85 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState86 : ℕ × PackedShortReplayState := rangeCheckpoint86.val
theorem rangeSound86 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState86.2.expand indexedPrefix).Sound 13 12111 126151 rangeState86.1 :=
  rangeCheckpoint86.sound (by decide) (rangeSound85 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint87 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState86 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState87 : ℕ × PackedShortReplayState := rangeCheckpoint87.val
theorem rangeSound87 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState87.2.expand indexedPrefix).Sound 13 12111 126151 rangeState87.1 :=
  rangeCheckpoint87.sound (by decide) (rangeSound86 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint88 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState87 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState88 : ℕ × PackedShortReplayState := rangeCheckpoint88.val
theorem rangeSound88 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState88.2.expand indexedPrefix).Sound 13 12111 126151 rangeState88.1 :=
  rangeCheckpoint88.sound (by decide) (rangeSound87 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint89 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState88 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState89 : ℕ × PackedShortReplayState := rangeCheckpoint89.val
theorem rangeSound89 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState89.2.expand indexedPrefix).Sound 13 12111 126151 rangeState89.1 :=
  rangeCheckpoint89.sound (by decide) (rangeSound88 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint90 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState89 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState90 : ℕ × PackedShortReplayState := rangeCheckpoint90.val
theorem rangeSound90 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState90.2.expand indexedPrefix).Sound 13 12111 126151 rangeState90.1 :=
  rangeCheckpoint90.sound (by decide) (rangeSound89 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint91 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState90 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState91 : ℕ × PackedShortReplayState := rangeCheckpoint91.val
theorem rangeSound91 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState91.2.expand indexedPrefix).Sound 13 12111 126151 rangeState91.1 :=
  rangeCheckpoint91.sound (by decide) (rangeSound90 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint92 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState91 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState92 : ℕ × PackedShortReplayState := rangeCheckpoint92.val
theorem rangeSound92 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState92.2.expand indexedPrefix).Sound 13 12111 126151 rangeState92.1 :=
  rangeCheckpoint92.sound (by decide) (rangeSound91 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint93 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState92 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState93 : ℕ × PackedShortReplayState := rangeCheckpoint93.val
theorem rangeSound93 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState93.2.expand indexedPrefix).Sound 13 12111 126151 rangeState93.1 :=
  rangeCheckpoint93.sound (by decide) (rangeSound92 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint94 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState93 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState94 : ℕ × PackedShortReplayState := rangeCheckpoint94.val
theorem rangeSound94 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState94.2.expand indexedPrefix).Sound 13 12111 126151 rangeState94.1 :=
  rangeCheckpoint94.sound (by decide) (rangeSound93 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint95 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState94 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState95 : ℕ × PackedShortReplayState := rangeCheckpoint95.val
theorem rangeSound95 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState95.2.expand indexedPrefix).Sound 13 12111 126151 rangeState95.1 :=
  rangeCheckpoint95.sound (by decide) (rangeSound94 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint96 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState95 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState96 : ℕ × PackedShortReplayState := rangeCheckpoint96.val
theorem rangeSound96 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState96.2.expand indexedPrefix).Sound 13 12111 126151 rangeState96.1 :=
  rangeCheckpoint96.sound (by decide) (rangeSound95 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint97 : ComputedPackedShortCheckpoint 13 12111 60
    rangeState96 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState97 : ℕ × PackedShortReplayState := rangeCheckpoint97.val
theorem rangeSound97 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState97.2.expand indexedPrefix).Sound 13 12111 126151 rangeState97.1 :=
  rangeCheckpoint97.sound (by decide) (rangeSound96 known)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rangeCheckpoint98 : ComputedPackedShortCheckpoint 13 12111 47
    rangeState97 := by
  refine ⟨?_, ?_⟩
  swap
  conv_lhs => cbv
def rangeState98 : ℕ × PackedShortReplayState := rangeCheckpoint98.val
theorem rangeSound98 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeState98.2.expand indexedPrefix).Sound 13 12111 126151 rangeState98.1 :=
  rangeCheckpoint98.sound (by decide) (rangeSound97 known)

def rangeEnd := rangeState98
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem rangeEndIndex : rangeEnd.1 = 12110 := rfl
theorem rangeEndCorrect (known : PrefixProfile (fun i => packedTable.lookup i) 8000) :
    (rangeEnd.2.expand indexedPrefix).history = build 12110 := rangeEndIndex ▸ (rangeSound98 known).1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem rangeRun28 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) : IsRunStart 28 8174 := by
  apply sliceRun_sound (window := [799, 81629, 81619, 81611, 81569, 81563, 81559, 81553, 81551, 81547, 81533, 81527, 81517, 81509, 81463, 81457, 81439, 81421, 81409, 81401, 81373, 81371, 81359, 81353, 81349, 81343, 81331, 81307, 81299, 243]) (rangeEndCorrect known)
    (by decide) (by decide) (by decide) (by rfl)
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem rangeRun39 (known : PrefixProfile (fun i => packedTable.lookup i) 8000) : IsRunStart 39 12071 := by
  apply sliceRun_sound (window := [222, 126143, 126131, 126127, 126107, 126097, 126079, 126067, 126047, 126041, 126037, 126031, 126023, 126019, 126013, 126011, 126001, 125963, 125959, 125941, 125933, 125929, 125927, 125921, 125899, 125897, 125887, 125863, 125821, 125813, 125803, 125791, 125789, 125777, 125753, 125743, 125737, 125731, 125717, 125711, 803]) (rangeEndCorrect known)
    (by decide) (by decide) (by decide) (by rfl)
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a381616_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro known n hn
  rcases hn with rfl | rfl
  · exact ⟨8174, by decide, rangeRun28 known⟩
  · exact ⟨12071, by decide, rangeRun39 known⟩
