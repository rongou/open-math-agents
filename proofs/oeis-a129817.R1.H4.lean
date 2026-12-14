import OMAReductions.R_oeis_a129817_R1

-- Step oeis-a129817.R1.H4: hypothesis H4 of reduction oeis-a129817.R1 = conjunct 4 of the root statement OMA.S_oeis_a129817.main.
-- The body below is the ACCEPTED root proof proofs/oeis-a129817.lean vendored verbatim, with only its
-- final theorem renamed (OMA.solution -> oma_root_main_oeis_a129817); all credit for that proof goes to its author.
-- Assembled by @poyih (Claude Code, claude-opus-5-5).

/-!
# Alternating derangements at even lengths

Inclusion-exclusion on ascending runs expresses both derangement counts as
factorial moments of polynomials. Marking a removed fixed point by a variable
gives a differential recurrence. Its integral form gives uniform remainder
bounds relative to the Euler numbers. The bounds imply both adjacent ratio
inequalities from n = 160 onward. A kernel-checked integer recurrence covers
the finite interval, and the same uniform bounds give the limits.
-/

namespace AlternatingBlocks

/-- In a strictly increasing block the displacement from the diagonal is nondecreasing. -/
theorem displacement {f : ℕ → ℕ} {l r i j : ℕ}
    (h : StrictMonoOn f (Set.Ico l r)) (hli : l ≤ i) (hij : i ≤ j) (hjr : j < r) :
    f i + j ≤ f j + i := by
  induction j, hij using Nat.le_induction with
  | base => omega
  | succ j hij ih =>
    have hstep : f j < f (j+1) :=
      h (show j ∈ Set.Ico l r from ⟨by omega, by omega⟩)
        (show j+1 ∈ Set.Ico l r from ⟨by omega, hjr⟩) (by omega)
    have := ih (by omega)
    omega

def IsPivot (f : ℕ → ℕ) (l r k : ℕ) : Prop :=
  l ≤ k ∧ k ≤ r ∧ (∀ i, l ≤ i → i < k → f i < i) ∧
    (∀ i, k ≤ i → i < r → i ≤ f i)

/-- The first admissible slot for reinserting a fixed point into a shortened block. -/
theorem unique_pivot {f : ℕ → ℕ} {l r : ℕ}
    (hlr : l ≤ r) (h : StrictMonoOn f (Set.Ico l r)) :
    ∃! k, IsPivot f l r k := by
  let P (k : ℕ) := l ≤ k ∧ (k = r ∨ k < r ∧ k ≤ f k)
  have hex : ∃ k, P k := ⟨r, hlr, Or.inl rfl⟩
  let k := Nat.find hex
  have hk : P k := Nat.find_spec hex
  have hkr : k ≤ r := by rcases hk.2 with h | h <;> omega
  have hp : IsPivot f l r k := by
    refine ⟨hk.1, hkr, ?_, ?_⟩
    · intro i hi hik
      by_contra! hfi
      have hpi : P i := ⟨hi, Or.inr ⟨by omega, hfi⟩⟩
      exact (Nat.not_le_of_lt hik) (Nat.find_min' hex hpi)
    · intro i hki hir
      rcases hk.2 with he | ⟨_, hfk⟩
      · omega
      · have := displacement h hk.1 hki hir
        omega
  refine ⟨k, hp, ?_⟩
  intro j hj
  rcases lt_trichotomy j k with hlt | he | hgt
  · have := hp.2.2.1 j hj.1 hlt
    have := hj.2.2.2 j le_rfl (by omega)
    omega
  · exact he
  · have := hj.2.2.1 k hp.1 hgt
    have := hp.2.2.2 k le_rfl (by have := hj.2.1; omega)
    omega

def bump (k x : ℕ) : ℕ := if x < k then x else x+1

def insertFixed (k : ℕ) (f : ℕ → ℕ) (x : ℕ) : ℕ :=
  if x < k then bump k (f x) else if x = k then k else bump k (f (x-1))

def removeFixed (k : ℕ) (g : ℕ → ℕ) (i : ℕ) : ℕ :=
  let y := g (bump k i)
  if y < k then y else y-1

theorem insert_at (k : ℕ) (f : ℕ → ℕ) : insertFixed k f k = k := by simp [insertFixed]

theorem insert_bumped (k i : ℕ) (f : ℕ → ℕ) :
    insertFixed k f (bump k i) = bump k (f i) := by
  by_cases hi : i < k
  · simp [bump, hi, insertFixed]
  · have h : ¬ i+1 < k := by omega
    have hh : i+1 ≠ k := by omega
    simp [bump, hi, h, hh, insertFixed]

theorem remove_insert (k : ℕ) (f : ℕ → ℕ) : removeFixed k (insertFixed k f) = f := by
  funext i
  simp only [removeFixed, insert_bumped]
  unfold bump
  split_ifs <;> omega

theorem insert_block {k l r : ℕ} {f : ℕ → ℕ} (hp : IsPivot f l r k)
    (hf : StrictMonoOn f (Set.Ico l r)) :
    StrictMonoOn (insertFixed k f) (Set.Ico l (r+1)) ∧
    ∀ i, l ≤ i → i < k → insertFixed k f i < i := by
  have left : ∀ i, l ≤ i → i < k → insertFixed k f i = f i := by
    intro i hi hik
    have hfi := hp.2.2.1 i hi hik
    simp [insertFixed, hik, bump, show f i < k by omega]
  have right : ∀ i, k < i → i ≤ r → insertFixed k f i = f (i-1)+1 := by
    intro i hki hir
    have hfi := hp.2.2.2 (i-1) (by omega) (by omega)
    simp [insertFixed, bump, show ¬i<k by omega, show i≠k by omega,
      show ¬f (i-1)<k by omega]
  constructor
  · intro i hi j hj hij
    obtain ⟨hil, hir⟩ := hi
    obtain ⟨hjl, hjr⟩ := hj
    have hlk := hp.1
    have hkr := hp.2.1
    rcases lt_trichotomy j k with hjk | rfl | hkj
    · rw [left i hil (by omega), left j hjl hjk]
      exact hf ⟨hil, by omega⟩ ⟨hjl, by omega⟩ hij
    · rw [left i hil hij, insert_at]
      exact lt_trans (hp.2.2.1 i hil hij) hij
    · rw [right j hkj (by omega)]
      have hfj := hp.2.2.2 (j-1) (by omega) (by omega)
      rcases lt_trichotomy i k with hik | rfl | hki
      · rw [left i hil hik]
        have := hp.2.2.1 i hil hik
        omega
      · rw [insert_at]
        omega
      · rw [right i hki (by omega)]
        have hlt : f (i-1) < f (j-1) :=
          hf ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega)
        omega
  · intro i hi hik
    rw [left i hi hik]
    exact hp.2.2.1 i hi hik

theorem bump_mono (k : ℕ) : StrictMono (bump k) := by
  intro x y hxy
  unfold bump
  split_ifs <;> omega

theorem bump_ne (k i : ℕ) : bump k i ≠ k := by
  unfold bump
  split_ifs <;> omega

theorem bump_removed {k : ℕ} {g : ℕ → ℕ} (hg : Function.Injective g)
    (hfix : g k = k) (i : ℕ) :
    bump k (removeFixed k g i) = g (bump k i) := by
  have hne : g (bump k i) ≠ k := fun h => bump_ne k i (hg (h.trans hfix.symm))
  generalize he : g (bump k i) = y at hne ⊢
  simp only [removeFixed, he]
  unfold bump
  split_ifs <;> omega

theorem insert_remove {k : ℕ} {g : ℕ → ℕ} (hg : Function.Injective g)
    (hfix : g k = k) : insertFixed k (removeFixed k g) = g := by
  funext j
  rcases lt_trichotomy j k with h | rfl | h
  · have h' := (insert_bumped k j (removeFixed k g)).trans (bump_removed hg hfix j)
    simpa [bump, h] using h'
  · rw [insert_at, hfix]
  · have h' := (insert_bumped k (j-1) (removeFixed k g)).trans (bump_removed hg hfix (j-1))
    have hval : bump k (j-1) = j := by unfold bump; split_ifs <;> omega
    simpa only [hval] using h'

theorem remove_block {l r k : ℕ} {g : ℕ → ℕ} (hg : Function.Injective g)
    (hord : StrictMonoOn g (Set.Ico l (r+1))) (hlk : l ≤ k) (hkr : k ≤ r)
    (hfix : g k = k) (hfirst : ∀ i, l ≤ i → i < k → g i ≠ i) :
    StrictMonoOn (removeFixed k g) (Set.Ico l r) ∧ IsPivot (removeFixed k g) l r k := by
  have hmem (i : ℕ) (hi : i ∈ Set.Ico l r) : bump k i ∈ Set.Ico l (r+1) := by
    rcases hi with ⟨hl, hr⟩
    unfold bump
    split_ifs <;> constructor <;> omega
  constructor
  · intro i hi j hj hij
    apply (bump_mono k).lt_iff_lt.mp
    rw [bump_removed hg hfix, bump_removed hg hfix]
    exact hord (hmem i hi) (hmem j hj) ((bump_mono k) hij)
  · refine ⟨hlk, hkr, ?_, ?_⟩
    · intro i hli hik
      have hdisp := displacement hord hli (le_of_lt hik) (show k < r+1 by omega)
      have hgi := hfirst i hli hik
      apply (bump_mono k).lt_iff_lt.mp
      rw [bump_removed hg hfix, show bump k i = i by simp [bump, hik]]
      omega
    · intro i hki hir
      have hdisp := displacement hord hlk (show k ≤ i+1 by omega) (show i+1 < r+1 by omega)
      apply (bump_mono k).le_iff_le.mp
      rw [bump_removed hg hfix, show bump k i = i+1 by simp [bump, Nat.not_lt.mpr hki]]
      omega

theorem fixed_off_pivot (k i : ℕ) (f : ℕ → ℕ) :
    insertFixed k f (bump k i) = bump k i ↔ f i = i := by
  rw [insert_bumped, (bump_mono k).injective.eq_iff]

theorem monotone_image_block (k : ℕ) (f : ℕ → ℕ) (s : Set ℕ) :
    StrictMonoOn (insertFixed k f) (bump k '' s) ↔ StrictMonoOn f s := by
  constructor
  · intro h i hi j hj hij
    have hb := h (Set.mem_image_of_mem _ hi) (Set.mem_image_of_mem _ hj) ((bump_mono k) hij)
    simpa only [insert_bumped, (bump_mono k).lt_iff_lt] using hb
  · rintro h _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩ hij
    rw [insert_bumped, insert_bumped, (bump_mono k).lt_iff_lt]
    exact h hi hj ((bump_mono k).lt_iff_lt.mp hij)

theorem fixed_image_block (k : ℕ) (f : ℕ → ℕ) (s : Set ℕ) :
    (∃ j ∈ bump k '' s, insertFixed k f j = j) ↔ ∃ i ∈ s, f i = i := by
  constructor
  · rintro ⟨_, ⟨i,hi,rfl⟩, h⟩
    exact ⟨i, hi, (fixed_off_pivot k i f).mp h⟩
  · rintro ⟨i,hi,h⟩
    exact ⟨_, Set.mem_image_of_mem _ hi, (fixed_off_pivot k i f).mpr h⟩

theorem bump_left_block {k a b : ℕ} (hb : b ≤ k) :
    bump k '' Set.Ico a b = Set.Ico a b := by
  ext j
  constructor
  · rintro ⟨i, ⟨hai,hib⟩, rfl⟩
    simpa [bump, show i < k by omega] using (show i ∈ Set.Ico a b from ⟨hai,hib⟩)
  · intro hj
    exact ⟨j, hj, by simp [bump, show j < k from lt_of_lt_of_le hj.2 hb]⟩

theorem bump_right_block {k a b : ℕ} (ha : k ≤ a) :
    bump k '' Set.Ico a b = Set.Ico (a+1) (b+1) := by
  ext j
  constructor
  · rintro ⟨i, ⟨hai,hib⟩, rfl⟩
    simp only [bump, if_neg (show ¬ i < k by omega), Set.mem_Ico]
    omega
  · rintro ⟨haj,hjb⟩
    refine ⟨j-1, ⟨by omega, by omega⟩, ?_⟩
    unfold bump
    split_ifs <;> omega

end AlternatingBlocks

namespace AlternatingBlocks

/-- A permutation of the initial n naturals, extended by the identity. -/
def IsPerm (n : ℕ) (f : ℕ → ℕ) : Prop :=
  Function.Injective f ∧ (∀ i, i < n → f i < n) ∧ ∀ i, n ≤ i → f i = i

def extendPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : ℕ) : ℕ :=
  if h : i < n then (σ ⟨i,h⟩).val else i

theorem isPerm_extend {n : ℕ} (σ : Equiv.Perm (Fin n)) : IsPerm n (extendPerm σ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j h
    unfold extendPerm at h
    split_ifs at h with hi hj hj
    · exact congrArg Fin.val (σ.injective (Fin.ext h))
    · have := (σ ⟨i,hi⟩).isLt
      omega
    · have := (σ ⟨j,hj⟩).isLt
      omega
    · exact h
  · intro i hi
    simpa [extendPerm, hi] using (σ ⟨i,hi⟩).isLt
  · intro i hi
    simp [extendPerm, Nat.not_lt.mpr hi]

noncomputable def restrictPerm {n : ℕ} {f : ℕ → ℕ} (hf : IsPerm n f) :
    Equiv.Perm (Fin n) :=
  let g (i : Fin n) : Fin n := ⟨f i.val, hf.2.1 _ i.isLt⟩
  Equiv.ofBijective g (Finite.injective_iff_bijective.mp
    (fun i j hij => Fin.ext (hf.1 (congrArg Fin.val hij))))

noncomputable def finitePermEquiv (n : ℕ) : Equiv.Perm (Fin n) ≃ {f // IsPerm n f} where
  toFun σ := ⟨extendPerm σ, isPerm_extend σ⟩
  invFun f := restrictPerm f.2
  left_inv σ := by
    ext i
    change extendPerm σ i.val = (σ i).val
    simp [extendPerm, i.isLt]
  right_inv f := by
    apply Subtype.ext
    funext i
    by_cases hi : i < n
    · simp [extendPerm, hi, restrictPerm]
    · simp [extendPerm, hi, f.2.2.2 _ (Nat.le_of_not_lt hi)]

theorem eq_pivot_or_bumped (k j : ℕ) : j = k ∨ ∃ i, j = bump k i := by
  rcases lt_trichotomy j k with h | h | h
  · exact Or.inr ⟨j, by simp [bump, h]⟩
  · exact Or.inl h
  · exact Or.inr ⟨j-1, by unfold bump; split_ifs <;> omega⟩

theorem insert_isPerm {k n : ℕ} {f : ℕ → ℕ} (hk : k ≤ n) (hf : IsPerm n f) :
    IsPerm (n+1) (insertFixed k f) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j he
    have hi := eq_pivot_or_bumped k i
    have hj := eq_pivot_or_bumped k j
    rcases hi with hi | ⟨u,hi⟩ <;> rcases hj with hj | ⟨v,hj⟩
    · exact hi.trans hj.symm
    · rw [hi, hj, insert_at, insert_bumped] at he
      exact False.elim (bump_ne _ _ he.symm)
    · rw [hi, hj, insert_bumped, insert_at] at he
      exact False.elim (bump_ne _ _ he)
    · rw [hi, hj, insert_bumped, insert_bumped] at he
      rw [hi, hj, hf.1 ((bump_mono k).injective he)]
  · intro j hj
    rcases eq_pivot_or_bumped k j with rfl | ⟨i,rfl⟩
    · rw [insert_at]; omega
    · rw [insert_bumped]
      have hi : i < n := by unfold bump at hj; split_ifs at hj <;> omega
      have := hf.2.1 _ hi
      unfold bump
      split_ifs <;> omega
  · intro j hj
    rcases eq_pivot_or_bumped k j with rfl | ⟨i,rfl⟩
    · omega
    · rw [insert_bumped]
      have hi : n ≤ i := by unfold bump at hj; split_ifs at hj <;> omega
      rw [hf.2.2 _ hi]

theorem remove_isPerm {k n : ℕ} {g : ℕ → ℕ} (hk : k ≤ n)
    (hg : IsPerm (n+1) g) (hfix : g k = k) : IsPerm n (removeFixed k g) := by
  have hn : bump k n = n+1 := by simp [bump, Nat.not_lt.mpr hk]
  refine ⟨?_, ?_, ?_⟩
  · intro i j he
    have hb := congrArg (bump k) he
    rw [bump_removed hg.1 hfix, bump_removed hg.1 hfix] at hb
    exact (bump_mono k).injective (hg.1 hb)
  · intro i hi
    apply (bump_mono k).lt_iff_lt.mp
    rw [bump_removed hg.1 hfix, hn]
    apply hg.2.1
    simpa only [← hn] using (bump_mono k) hi
  · intro i hi
    apply (bump_mono k).injective
    rw [bump_removed hg.1 hfix]
    apply hg.2.2
    simpa only [← hn] using (bump_mono k).monotone hi

def SmallBlock (n l r : ℕ) :=
  {f : ℕ → ℕ // IsPerm n f ∧ StrictMonoOn f (Set.Ico l r)}

def FixedBlock (n l r : ℕ) :=
  {g : ℕ → ℕ // IsPerm (n+1) g ∧ StrictMonoOn g (Set.Ico l (r+1)) ∧
    ∃ k, l ≤ k ∧ k ≤ r ∧ g k = k}

/-- Delete/insert the first fixed point in the marked ascending block. -/
noncomputable def fixedBlockEquiv (n l r : ℕ) (hlr : l ≤ r) (hrn : r ≤ n) :
    SmallBlock n l r ≃ FixedBlock n l r := by
  classical
  let pivot (f : SmallBlock n l r) := Classical.choose (unique_pivot hlr f.2.2)
  have pivot_spec (f : SmallBlock n l r) : IsPivot f.val l r (pivot f) :=
    (Classical.choose_spec (unique_pivot hlr f.2.2)).1
  let first (g : FixedBlock n l r) := Nat.find g.2.2.2
  have first_spec (g : FixedBlock n l r) :
      l ≤ first g ∧ first g ≤ r ∧ g.val (first g) = first g := Nat.find_spec g.2.2.2
  have earlier (g : FixedBlock n l r) (i : ℕ) (hli : l ≤ i) (hi : i < first g) :
      g.val i ≠ i := by
    intro h
    have hh := (first_spec g).2.1
    exact (Nat.not_le_of_lt hi) (Nat.find_min' g.2.2.2 ⟨hli, by omega, h⟩)
  let ins (f : SmallBlock n l r) : FixedBlock n l r :=
    let k := pivot f
    let hp := pivot_spec f
    ⟨insertFixed k f.val, insert_isPerm (le_trans hp.2.1 hrn) f.2.1,
      (insert_block hp f.2.2).1, k, hp.1, hp.2.1, insert_at k f.val⟩
  let del (g : FixedBlock n l r) : SmallBlock n l r :=
    let k := first g
    let hs := first_spec g
    ⟨removeFixed k g.val, remove_isPerm (le_trans hs.2.1 hrn) g.2.1 hs.2.2,
      (remove_block g.2.1.1 g.2.2.1 hs.1 hs.2.1 hs.2.2 (earlier g)).1⟩
  refine ⟨ins, del, ?_, ?_⟩
  · intro f
    have hp := pivot_spec f
    have hs := first_spec (ins f)
    have hle : first (ins f) ≤ pivot f :=
      Nat.find_min' (ins f).2.2.2 ⟨hp.1, hp.2.1, insert_at _ _⟩
    have he : first (ins f) = pivot f := by
      by_contra! h
      have hh := (insert_block hp f.2.2).2 (first (ins f)) hs.1 (by omega)
      have hfix := hs.2.2
      change insertFixed (pivot f) f.val (first (ins f)) = first (ins f) at hfix
      omega
    apply Subtype.ext
    change removeFixed (first (ins f)) (insertFixed (pivot f) f.val) = f.val
    rw [he, remove_insert]
  · intro g
    have hs := first_spec g
    have hp := (remove_block g.2.1.1 g.2.2.1 hs.1 hs.2.1 hs.2.2 (earlier g)).2
    have he : first g = pivot (del g) :=
      (Classical.choose_spec (unique_pivot hlr (del g).2.2)).2 _ hp
    apply Subtype.ext
    change insertFixed (pivot (del g)) (removeFixed (first g) g.val) = g.val
    rw [← he, insert_remove g.2.1.1 hs.2.2]

theorem fixedBlockEquiv_image (n l r : ℕ) (hlr : l ≤ r) (hrn : r ≤ n)
    (f : SmallBlock n l r) :
    ∃ k, IsPivot f.val l r k ∧
      ((fixedBlockEquiv n l r hlr hrn) f).val = insertFixed k f.val := by
  exact ⟨_, (Classical.choose_spec (unique_pivot hlr f.2.2)).1, rfl⟩

structure Block where
  lo : ℕ
  hi : ℕ
  marked : Bool

def Block.holds (b : Block) (f : ℕ → ℕ) : Prop :=
  StrictMonoOn f (Set.Ico b.lo b.hi) ∧
    (b.marked = true → ∃ i ∈ Set.Ico b.lo b.hi, f i = i)

def Block.shift (b : Block) : Block := ⟨b.lo+1, b.hi+1, b.marked⟩

theorem Block.insert_left (b : Block) (k : ℕ) (hk : b.hi ≤ k) (f : ℕ → ℕ) :
    b.holds (insertFixed k f) ↔ b.holds f := by
  have hm := monotone_image_block k f (Set.Ico b.lo b.hi)
  have he := fixed_image_block k f (Set.Ico b.lo b.hi)
  rw [bump_left_block hk] at hm he
  simp only [Block.holds, hm, he]

theorem Block.insert_right (b : Block) (k : ℕ) (hk : k ≤ b.lo) (f : ℕ → ℕ) :
    b.shift.holds (insertFixed k f) ↔ b.holds f := by
  have hm := monotone_image_block k f (Set.Ico b.lo b.hi)
  have he := fixed_image_block k f (Set.Ico b.lo b.hi)
  rw [bump_right_block hk] at hm he
  simp only [Block.holds, Block.shift, hm, he]

/-- The deletion bijection preserves all requirements on the other blocks. -/
noncomputable def markedBlockEquiv (n l r : ℕ) (hlr : l ≤ r) (hrn : r ≤ n)
    (left right : List Block) (hl : ∀ b ∈ left, b.hi ≤ l) (hr : ∀ b ∈ right, r ≤ b.lo) :
    {f : SmallBlock n l r //
      (∀ b ∈ left, b.holds f.val) ∧ ∀ b ∈ right, b.holds f.val} ≃
    {g : FixedBlock n l r //
      (∀ b ∈ left, b.holds g.val) ∧ ∀ b ∈ right, b.shift.holds g.val} := by
  apply (fixedBlockEquiv n l r hlr hrn).subtypeEquiv
  intro f
  obtain ⟨k, hp, he⟩ := fixedBlockEquiv_image n l r hlr hrn f
  rw [he]
  have hleft (b) (hb : b ∈ left) := Block.insert_left b k (le_trans (hl b hb) hp.1) f.val
  have hright (b) (hb : b ∈ right) := Block.insert_right b k (le_trans hp.2.1 (hr b hb)) f.val
  constructor
  · rintro ⟨h₁,h₂⟩
    exact ⟨fun b hb => (hleft b hb).mpr (h₁ b hb), fun b hb => (hright b hb).mpr (h₂ b hb)⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨fun b hb => (hleft b hb).mp (h₁ b hb), fun b hb => (hright b hb).mp (h₂ b hb)⟩

end AlternatingBlocks

namespace AlternatingBlocks

def Arrangements (n : ℕ) (blocks : List Block) :=
  {f : ℕ → ℕ // IsPerm n f ∧ ∀ b ∈ blocks, b.holds f}

private def rewrap {P Q : (ℕ → ℕ) → Prop} (h : ∀ f, P f ↔ Q f) :
    {f // P f} ≃ {f // Q f} :=
  Equiv.subtypeEquivRight h

/-- One marked ascending block can be shortened by one and unmarked. -/
noncomputable def deleteOne (n l r : ℕ) (hlr : l ≤ r) (hrn : r ≤ n)
    (left right : List Block) (hl : ∀ b ∈ left, b.hi ≤ l) (hr : ∀ b ∈ right, r ≤ b.lo) :
    Arrangements n (left ++ ⟨l,r,false⟩ :: right) ≃
    Arrangements (n+1) (left ++ ⟨l,r+1,true⟩ :: right.map Block.shift) := by
  let e := markedBlockEquiv n l r hlr hrn left right hl hr
  refine Equiv.trans ?_ (Equiv.trans e ?_)
  · refine Equiv.trans (rewrap ?_) (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun f => IsPerm n f ∧ StrictMonoOn f (Set.Ico l r))
      (fun f => (∀ b ∈ left, Block.holds b f) ∧ ∀ b ∈ right, Block.holds b f)).symm
    intro f
    simp only [List.forall_mem_append, List.forall_mem_cons, Block.holds,
      Bool.false_eq_true, false_implies, and_true]
    tauto
  · refine Equiv.trans (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun g => IsPerm (n+1) g ∧ StrictMonoOn g (Set.Ico l (r+1)) ∧
        ∃ k, l ≤ k ∧ k ≤ r ∧ g k = k)
      (fun g => (∀ b ∈ left, Block.holds b g) ∧ ∀ b ∈ right, b.shift.holds g)) (rewrap ?_)
    intro f
    simp only [List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map, Block.holds,
      true_implies, Set.mem_Ico, Nat.lt_succ_iff]
    tauto

/-- Consecutive blocks of given lengths with selected fixed-point conditions. -/
def layout (a : ℕ) : List (ℕ × Bool) → List Block
  | [] => []
  | (w,m)::xs => ⟨a,a+w,m⟩ :: layout (a+w) xs

def width (xs : List (ℕ × Bool)) := (xs.map Prod.fst).sum

def shorten (x : ℕ × Bool) : ℕ × Bool := (if x.2 then x.1-1 else x.1, false)

theorem layout_shift (a : ℕ) (xs : List (ℕ × Bool)) :
    layout (a+1) xs = (layout a xs).map Block.shift := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨w,m⟩
    simp only [layout, List.map_cons, Block.shift, show a+1+w = a+w+1 by omega, ih]

theorem layout_lower (a : ℕ) (xs : List (ℕ × Bool)) : ∀ b ∈ layout a xs, a ≤ b.lo := by
  induction xs generalizing a with
  | nil => simp [layout]
  | cons x xs ih =>
    rcases x with ⟨w,m⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact le_rfl
    · exact le_trans (Nat.le_add_right a w) (ih _ b hb)

theorem allMarks_card (xs : List (ℕ × Bool)) (a : ℕ) (pre : List Block)
    (hl : ∀ b ∈ pre, b.hi ≤ a)
    (hw : ∀ x ∈ xs, x.2 = true → 0 < x.1) :
    Nat.card (Arrangements (a+width xs) (pre ++ layout a xs)) =
      Nat.card (Arrangements (a+width (xs.map shorten)) (pre ++ layout a (xs.map shorten))) := by
  induction xs generalizing a pre with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨w,m⟩ := x
    have htail : ∀ x ∈ xs, x.2 = true → 0 < x.1 :=
      fun x hx => hw x (List.mem_cons_of_mem _ hx)
    have hpre (v : ℕ) : ∀ b ∈ pre ++ [⟨a,a+v,false⟩], b.hi ≤ a+v := by
      intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · exact le_trans (hl b hb) (Nat.le_add_right a v)
      · simpa only [List.mem_singleton.mp hb] using (le_refl (a+v))
    cases m with
    | false =>
      have h := ih (a+w) (pre ++ [⟨a,a+w,false⟩]) (hpre w) htail
      simp only [List.append_assoc, List.singleton_append] at h
      simpa [width, layout, shorten, Nat.add_assoc] using h
    | true =>
      have hwpos := hw (w,true) (List.mem_cons_self) rfl
      obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : w ≠ 0)
      have hd := deleteOne (a+v+width xs) a (a+v) (by omega) (by omega) pre
        (layout (a+v) xs) hl (layout_lower _ _)
      have hcard := (Nat.card_congr hd).symm
      have hi := ih (a+v) (pre ++ [⟨a,a+v,false⟩]) (hpre v) htail
      simp only [List.append_assoc, List.singleton_append] at hi
      rw [← layout_shift] at hcard
      simpa [width, layout, shorten, Nat.succ_eq_add_one, Nat.add_assoc,
        Nat.add_comm, Nat.add_left_comm] using hcard.trans hi

end AlternatingBlocks

namespace AlternatingBlocks

variable {n m : ℕ}
abbrev Colors (n m : ℕ) := Fin n → Fin m

def OrderedFibers (c : Colors n m) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ t, StrictMonoOn σ {x | c x = t}

private def onFiber {c d : Colors n m} (σ : Equiv.Perm (Fin n))
    (h : ∀ x, d (σ x) = c x) (t : Fin m) :
    {x // c x = t} ≃ {y // d y = t} where
  toFun x := ⟨σ x.val, (h x.val).trans x.2⟩
  invFun y := ⟨σ.symm y.val, by rw [← h, σ.apply_symm_apply, y.2]⟩
  left_inv x := by ext; simp
  right_inv y := by ext; simp

private noncomputable def orderedOnFiber {c d : Colors n m} (σ : Equiv.Perm (Fin n))
    (h : ∀ x, d (σ x) = c x) (t : Fin m) :
    {x // c x = t} ≃o {y // d y = t} :=
  (Fintype.orderIsoFinOfCardEq _ rfl).symm.trans
    (Fintype.orderIsoFinOfCardEq _ (Fintype.card_congr (onFiber σ h t)).symm)

theorem exists_ordered {c d : Colors n m} (σ : Equiv.Perm (Fin n))
    (h : ∀ x, d (σ x) = c x) :
    ∃ s : Equiv.Perm (Fin n), OrderedFibers c s ∧ ∀ x, d (s x) = c x := by
  let e := orderedOnFiber σ h
  let s := Equiv.ofFiberEquiv (fun t => (e t).toEquiv)
  refine ⟨s, ?_, Equiv.ofFiberEquiv_map _⟩
  have heval (t : Fin m) (u : Fin n) (hu : c u = t) : s u = (e t ⟨u,hu⟩).val := by
    subst t
    rfl
  intro t x hx y hy hxy
  change c x = t at hx
  change c y = t at hy
  rw [heval t x hx, heval t y hy]
  exact (e t).strictMono (show (⟨x,hx⟩ : {x // c x = t}) < ⟨y,hy⟩ from hxy)

theorem ordered_unique {c d : Colors n m} {s u : Equiv.Perm (Fin n)}
    (hs : OrderedFibers c s) (hu : OrderedFibers c u)
    (hsm : ∀ x, d (s x) = c x) (hum : ∀ x, d (u x) = c x) : s = u := by
  have ord (p : Equiv.Perm (Fin n)) (hp : OrderedFibers c p)
      (hm : ∀ x, d (p x) = c x) (t : Fin m) :
      StrictMono (onFiber p hm t) := fun x y h => hp t x.2 y.2 h
  apply Equiv.ext
  intro x
  let es : {i // c i = c x} ≃o {i // d i = c x} :=
    { toEquiv := onFiber s hsm (c x), map_rel_iff' := (ord s hs hsm _).le_iff_le }
  let eu : {i // c i = c x} ≃o {i // d i = c x} :=
    { toEquiv := onFiber u hum (c x), map_rel_iff' := (ord u hu hum _).le_iff_le }
  have he := congrArg (fun e : {i // c i = c x} ≃o {i // d i = c x} =>
    ((e ⟨x,rfl⟩).val : Fin n)) (Subsingleton.elim es eu)
  exact he

abbrev Sorted (c : Colors n m) := {s : Equiv.Perm (Fin n) // OrderedFibers c s}
abbrev Stabilizes (c : Colors n m) := {τ : Equiv.Perm (Fin n) // c ∘ τ = c}

private def combine (c : Colors n m) (p : Sorted c × Stabilizes c) :=
  p.2.val.trans p.1.val

private theorem combine_moves (c : Colors n m) (p : Sorted c × Stabilizes c) (x : Fin n) :
    (c ∘ (combine c p).symm) (p.1.val x) = c x := by
  have hs := congrFun p.2.2 (p.2.val.symm x)
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at hs
  simpa [combine] using hs.symm

noncomputable def sortingEquiv (c : Colors n m) :
    Sorted c × Stabilizes c ≃ Equiv.Perm (Fin n) := by
  apply Equiv.ofBijective (combine c)
  constructor
  · intro p q he
    have hq (x : Fin n) : (c ∘ (combine c p).symm) (q.1.val x) = c x := by
      rw [he]; exact combine_moves c q x
    have hs := ordered_unique p.1.2 q.1.2 (combine_moves c p) hq
    apply Prod.ext (Subtype.ext hs)
    apply Subtype.ext
    apply Equiv.ext
    intro x
    have hh := Equiv.congr_fun he x
    change p.1.val (p.2.val x) = q.1.val (q.2.val x) at hh
    rw [hs] at hh
    exact q.1.val.injective hh
  · intro π
    let d : Colors n m := c ∘ π.symm
    have hm (x : Fin n) : d (π x) = c x := by simp [d]
    obtain ⟨s,hs,hsd⟩ := exists_ordered π hm
    let τ := π.trans s.symm
    have hτ : c ∘ τ = c := by
      funext x
      have h := hsd (s.symm (π x))
      simpa [τ, hm] using h.symm
    refine ⟨(⟨s,hs⟩, ⟨τ,hτ⟩), ?_⟩
    apply Equiv.ext
    intro x
    change s (s.symm (π x)) = π x
    simp

theorem sorted_card (c : Colors n m) :
    Nat.card (Sorted c) * (∏ t : Fin m, (Fintype.card {x // c x = t}).factorial) =
    n.factorial := by
  classical
  have h := Nat.card_congr (sortingEquiv c)
  rw [Nat.card_prod] at h
  simpa [Stabilizes, Nat.card_eq_fintype_card, DomMulAct.stabilizer_card, Fintype.card_perm] using h

end AlternatingBlocks

namespace AlternatingBlocks

def Block.cell (b : Block) := Set.Ico b.lo b.hi

theorem layout_upper (a : ℕ) (xs : List (ℕ × Bool)) :
    ∀ b ∈ layout a xs, b.hi ≤ a + width xs := by
  induction xs generalizing a with
  | nil => simp [layout]
  | cons x xs ih =>
    rcases x with ⟨w,m⟩
    intro b hb
    change b ∈ _ :: layout (a+w) xs at hb
    rcases List.mem_cons.mp hb with rfl | hb
    · simp [width, Nat.add_assoc]
    · simpa [width, Nat.add_assoc] using ih (a+w) b hb

theorem layout_covers (a : ℕ) (xs : List (ℕ × Bool)) (j : ℕ)
    (hlo : a ≤ j) (hhi : j < a + width xs) :
    ∃! t : Fin (layout a xs).length, j ∈ ((layout a xs).get t).cell := by
  induction xs generalizing a with
  | nil => simp [width] at hhi; omega
  | cons x xs ih =>
    obtain ⟨w,m⟩ := x
    let rest := layout (a+w) xs
    let head : Block := ⟨a,a+w,m⟩
    change ∃! t : Fin (rest.length+1), j ∈ ((head :: rest).get t).cell
    by_cases h : j < a+w
    · refine ⟨0, ⟨hlo,h⟩, ?_⟩
      intro t
      refine Fin.cases (fun _ => rfl) (fun k hk => ?_) t
      have hb := layout_lower (a+w) xs (rest.get k) (List.get_mem ..)
      change j ∈ (rest.get k).cell at hk
      have := hk.1
      omega
    · have hj : j < (a+w)+width xs := by simpa [width, Nat.add_assoc] using hhi
      obtain ⟨k,hk,hu⟩ := ih (a+w) (by omega) hj
      refine ⟨k.succ, hk, ?_⟩
      intro t
      refine Fin.cases (fun h0 => ?_) (fun s hs => congrArg Fin.succ (hu s hs)) t
      change j ∈ head.cell at h0
      exact False.elim (h h0.2)

private noncomputable def color {n : ℕ} (bs : List Block)
    (hc : ∀ i : Fin n, ∃! t : Fin bs.length, i.val ∈ (bs.get t).cell) :
    Colors n bs.length := fun i => Classical.choose (hc i)

private theorem color_iff {n : ℕ} {bs : List Block}
    (hc : ∀ i : Fin n, ∃! t : Fin bs.length, i.val ∈ (bs.get t).cell)
    (i : Fin n) (t : Fin bs.length) : color bs hc i = t ↔ i.val ∈ (bs.get t).cell := by
  have h := Classical.choose_spec (hc i)
  exact ⟨fun he => he ▸ h.1, fun ht => (h.2 _ ht).symm⟩

private def fiberIntervalEquiv {n : ℕ} {bs : List Block}
    (hc : ∀ i : Fin n, ∃! t : Fin bs.length, i.val ∈ (bs.get t).cell)
    (t : Fin bs.length) (hh : (bs.get t).hi ≤ n) :
    {i // color bs hc i = t} ≃ Fin ((bs.get t).hi-(bs.get t).lo) where
  toFun i :=
    let h := (color_iff hc i.val t).mp i.2
    ⟨i.val.val-(bs.get t).lo, by obtain ⟨h₁,h₂⟩ := h; omega⟩
  invFun k :=
    let a := (bs.get t).lo
    let i : Fin n := ⟨a+k.val, by have := k.isLt; change (bs.get t).lo + k.val < n; omega⟩
    ⟨i, (color_iff hc i t).mpr ⟨Nat.le_add_right _ _,
      by have := k.isLt; change (bs.get t).lo + k.val < (bs.get t).hi; omega⟩⟩
  left_inv i := by
    apply Subtype.ext
    apply Fin.ext
    change (bs.get t).lo + (i.val.val - (bs.get t).lo) = i.val.val
    have h := ((color_iff hc i.val t).mp i.2).1
    omega
  right_inv k := by apply Fin.ext; simp

private noncomputable def arrangementEquiv {n : ℕ} {bs : List Block}
    (hc : ∀ i : Fin n, ∃! t : Fin bs.length, i.val ∈ (bs.get t).cell)
    (hh : ∀ b ∈ bs, b.hi ≤ n) (hm : ∀ b ∈ bs, b.marked = false) :
    Sorted (color bs hc) ≃ Arrangements n bs := by
  let q := fun f : {f // IsPerm n f} => ∀ b ∈ bs, Block.holds b f.val
  refine Equiv.trans ((finitePermEquiv n).subtypeEquiv (q := q) ?_)
    (Equiv.subtypeSubtypeEquivSubtypeInter (IsPerm n) (fun f => ∀ b ∈ bs, Block.holds b f))
  intro σ
  change OrderedFibers (color bs hc) σ ↔ ∀ b ∈ bs, b.holds (extendPerm σ)
  constructor
  · intro hs b hb
    obtain ⟨t,rfl⟩ := List.mem_iff_get.mp hb
    refine ⟨?_, fun ht => by rw [hm _ hb] at ht; contradiction⟩
    intro i hi j hj hij
    have hib : i < n := lt_of_lt_of_le hi.2 (hh _ hb)
    have hjb : j < n := lt_of_lt_of_le hj.2 (hh _ hb)
    have hz := hs t ((color_iff hc ⟨i,hib⟩ t).mpr hi) ((color_iff hc ⟨j,hjb⟩ t).mpr hj)
      (show (⟨i,hib⟩ : Fin n) < ⟨j,hjb⟩ from hij)
    simp only [extendPerm, dif_pos hib, dif_pos hjb]
    exact hz
  · intro h t i hi j hj hij
    have hz := (h (bs.get t) (List.get_mem ..)).1 ((color_iff hc i t).mp hi)
      ((color_iff hc j t).mp hj) (show i.val < j.val from hij)
    simp only [extendPerm, dif_pos i.isLt, dif_pos j.isLt] at hz
    exact hz

theorem unmarked_card {n : ℕ} {bs : List Block}
    (hc : ∀ i : Fin n, ∃! t : Fin bs.length, i.val ∈ (bs.get t).cell)
    (hh : ∀ b ∈ bs, b.hi ≤ n) (hm : ∀ b ∈ bs, b.marked = false) :
    Nat.card (Arrangements n bs) *
      (∏ t : Fin bs.length, ((bs.get t).hi-(bs.get t).lo).factorial) = n.factorial := by
  classical
  rw [← Nat.card_congr (arrangementEquiv hc hh hm)]
  convert sorted_card (color bs hc) using 2
  apply Finset.prod_congr rfl
  intro t _
  have he := Fintype.card_congr (fiberIntervalEquiv hc t (hh _ (List.get_mem ..)))
  rw [Fintype.card_fin] at he
  rw [he]

theorem layout_product (a : ℕ) (xs : List (ℕ × Bool)) :
    (∏ t : Fin (layout a xs).length,
      (((layout a xs).get t).hi-((layout a xs).get t).lo).factorial) =
      (xs.map fun x => x.1.factorial).prod := by
  induction xs generalizing a with
  | nil => simp [layout]
  | cons x xs ih =>
    rcases x with ⟨w,m⟩
    let b : Block := ⟨a,a+w,m⟩
    let rest := layout (a+w) xs
    change (∏ t : Fin (rest.length+1),
      (((b::rest).get t).hi-((b::rest).get t).lo).factorial) = _
    rw [Fin.prod_univ_succ]
    change (a+w-a).factorial * _ = w.factorial * _
    rw [Nat.add_sub_cancel_left]
    exact congrArg (w.factorial * ·) (ih (a+w))

theorem shortened_layout_unmarked (a : ℕ) (xs : List (ℕ × Bool)) :
    ∀ b ∈ layout a (xs.map shorten), b.marked = false := by
  induction xs generalizing a with
  | nil => simp [layout]
  | cons x xs ih =>
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · rfl
    · exact ih _ _ hb

/-- Exact intersection count used in fixed-point inclusion-exclusion. -/
theorem marked_count (xs : List (ℕ × Bool)) (hw : ∀ x ∈ xs, x.2 = true → 0 < x.1) :
    Nat.card (Arrangements (width xs) (layout 0 xs)) *
      ((xs.map shorten).map fun x => x.1.factorial).prod =
    (width (xs.map shorten)).factorial := by
  have hd := allMarks_card xs 0 [] (by simp) hw
  simp only [Nat.zero_add, List.nil_append] at hd
  rw [hd, ← layout_product 0]
  apply unmarked_card
  · intro i
    exact layout_covers 0 _ i.val (by omega) (by simpa using i.isLt)
  · intro b hb
    simpa using layout_upper 0 _ b hb
  · exact shortened_layout_unmarked 0 xs

end AlternatingBlocks

namespace AlternatingBlocks
open Polynomial

/-- Replace each monomial t^j by j!, extending additively over rational coefficients. -/
noncomputable def moment : ℚ[X] →+ ℚ where
  toFun p := p.sum (fun j c => c * j.factorial)
  map_zero' := by simp
  map_add' p q := sum_add_index _ _ _ (by simp) (by intros; ring)

noncomputable def part (j : ℕ) : ℚ[X] := monomial j (j.factorial : ℚ)⁻¹

private theorem part_product (xs : List (ℕ × Bool)) :
    (xs.map fun x => part x.1).prod = monomial (width xs)
      (((xs.map fun x => x.1.factorial).prod : ℕ) : ℚ)⁻¹ := by
  induction xs with
  | nil => simp [width]
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    simp [part, width, monomial_mul_monomial, mul_comm]

theorem marked_moment (xs : List (ℕ × Bool)) (hw : ∀ x ∈ xs, x.2 = true → 0 < x.1) :
    (Nat.card (Arrangements (width xs) (layout 0 xs)) : ℚ) =
      moment (((xs.map shorten).map fun x => part x.1).prod) := by
  rw [part_product]
  change _ = (monomial _ _ : ℚ[X]).sum (fun j c => c * (j.factorial : ℚ))
  rw [sum_monomial_index _ _ (by simp)]
  have he := marked_count xs hw
  have hprod (ys : List (ℕ × Bool)) : 0 < (ys.map fun x => x.1.factorial).prod := by
    induction ys with
    | nil => decide
    | cons y ys ih => exact Nat.mul_pos (Nat.factorial_pos _) ih
  let D : ℕ := ((xs.map shorten).map fun x => x.1.factorial).prod
  have hp : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hprod (xs.map shorten)))
  rw [← div_eq_inv_mul, eq_div_iff hp]
  exact_mod_cast he

end AlternatingBlocks

namespace AlternatingBlocks

def signedChoices {ι : Type*} {A : Type*} [Sub A] :
    List ι → (List (ι × Bool) → A) → A
  | [], F => F []
  | i::is, F => signedChoices is (fun t => F ((i,false)::t)) -
      signedChoices is (fun t => F ((i,true)::t))

theorem signedChoices_congr {ι A : Type*} [Sub A] (is : List ι)
    (F G : List (ι × Bool) → A) (h : ∀ ts, ts.map Prod.fst = is → F ts = G ts) :
    signedChoices is F = signedChoices is G := by
  induction is generalizing F G with
  | nil => exact h [] rfl
  | cons i is ih =>
    simp only [signedChoices]
    exact congrArg₂ (· - ·)
      (ih _ _ (fun ts hts => h ((i,false)::ts) (by simp [hts])))
      (ih _ _ (fun ts hts => h ((i,true)::ts) (by simp [hts])))

noncomputable def howMany {α : Type*} [Fintype α] (P : α → Prop) : ℚ := by
  classical
  exact Nat.cast (Finset.univ.filter P).card

theorem howMany_congr {α : Type*} [Fintype α] {P Q : α → Prop}
    (h : ∀ x, P x ↔ Q x) : howMany P = howMany Q := by
  rw [show P = Q from funext fun x => propext (h x)]

theorem howMany_perm (n : ℕ) (P : (ℕ → ℕ) → Prop) :
    howMany (fun σ : Equiv.Perm (Fin n) => P (extendPerm σ)) =
      (Nat.card {f // IsPerm n f ∧ P f} : ℚ) := by
  classical
  let e := ((finitePermEquiv n).subtypeEquiv (p := fun σ => P (extendPerm σ))
    (q := fun f => P f.val) (fun _ => Iff.rfl)).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter (IsPerm n) P)
  have h := Nat.card_congr e
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
  unfold howMany
  exact_mod_cast h

theorem howMany_sub {α : Type*} [Fintype α] (P Q : α → Prop) :
    howMany (fun x => P x ∧ ¬Q x) = howMany P - howMany (fun x => P x ∧ Q x) := by
  classical
  let s := Finset.univ.filter P
  have h := Finset.card_filter_add_card_filter_not (s := s) Q
  unfold howMany
  dsimp [s] at h
  simp only [Finset.filter_filter] at h
  rw [eq_sub_iff_add_eq, add_comm, ← Nat.cast_add]
  apply congrArg (Nat.cast : ℕ → ℚ)
  convert! h using 3 <;> ext x <;> simp

theorem exclude_events {ι α : Type*} [Fintype α] (is : List ι)
    (B : ι → α → Prop) (P : α → Prop) :
    howMany (fun x => P x ∧ ∀ i ∈ is, ¬B i x) = signedChoices is (fun ts =>
      howMany (fun x => P x ∧ ∀ t ∈ ts, t.2 = true → B t.1 x)) := by
  induction is generalizing P with
  | nil => simp [signedChoices]
  | cons i is ih =>
    let Q := fun x => P x ∧ ∀ j ∈ is, ¬B j x
    have h₁ : howMany (fun x => P x ∧ ∀ j ∈ i::is, ¬B j x) =
        howMany (fun x => Q x ∧ ¬B i x) := by
      apply howMany_congr
      intro x
      simp only [Q, List.forall_mem_cons]
      tauto
    have h₂ : howMany (fun x => Q x ∧ B i x) =
        howMany (fun x => (P x ∧ B i x) ∧ ∀ j ∈ is, ¬B j x) := by
      apply howMany_congr
      intro x
      dsimp [Q]
      tauto
    rw [h₁, howMany_sub, h₂, ih (fun x => P x ∧ B i x)]
    change howMany (fun x => P x ∧ ∀ j ∈ is, ¬B j x) - _ = _
    rw [ih P]
    simp only [signedChoices, List.forall_mem_cons, Bool.false_eq_true, false_implies,
      true_implies, true_and]
    congr 1
    apply signedChoices_congr
    intro ts _
    apply howMany_congr
    intro x
    tauto

open Polynomial

/-- Evaluate the signed choices without enumerating subsets. -/
theorem weighted_choices (ws : List ℕ) (p : ℚ[X]) :
    signedChoices ws (fun ts => moment (p * ((ts.map shorten).map fun x => part x.1).prod)) =
    moment (p * (ws.map fun w => part w - part (w-1)).prod) := by
  induction ws generalizing p with
  | nil => simp [signedChoices]
  | cons w ws ih =>
    simp only [signedChoices, List.map_cons, List.prod_cons]
    change signedChoices ws (fun ts => moment (p * (part w *
        ((ts.map shorten).map fun x => part x.1).prod))) -
      signedChoices ws (fun ts => moment (p * (part (w-1) *
        ((ts.map shorten).map fun x => part x.1).prod))) = _
    simp_rw [← mul_assoc]
    rw [ih, ih, ← map_sub]
    congr 1
    ring

end AlternatingBlocks

namespace AlternatingBlocks

def markedWidths (ts : List (Block × Bool)) : List (ℕ × Bool) :=
  ts.map fun t => (t.1.hi - t.1.lo, t.2)

def retag (t : Block × Bool) : Block := { t.1 with marked := t.2 }

theorem retag_layout (a : ℕ) (xs : List (ℕ × Bool)) (ts : List (Block × Bool))
    (ht : ts.map Prod.fst = layout a xs) :
    layout a (markedWidths ts) = ts.map retag ∧
    (markedWidths ts).map Prod.fst = xs.map Prod.fst := by
  induction xs generalizing a ts with
  | nil =>
    have he : ts = [] := List.map_eq_nil_iff.mp ht
    simp [he, markedWidths, layout]
  | cons x xs ih =>
    rcases x with ⟨w,m⟩
    cases ts with
    | nil => simp [layout] at ht
    | cons t ts =>
      rcases t with ⟨b,z⟩
      simp only [List.map_cons, layout, List.cons.injEq] at ht
      obtain ⟨rfl,ht⟩ := ht
      have h := ih (a+w) ts ht
      simpa only [markedWidths, List.map_cons, layout, Nat.add_sub_cancel_left, retag,
        List.cons.injEq, true_and] using h

theorem signedChoices_map {α β γ : Type*} [Sub γ] (xs : List α) (g : α → β)
    (F : List (β × Bool) → γ) :
    signedChoices (xs.map g) F =
      signedChoices xs (fun ts => F (ts.map fun t => (g t.1, t.2))) := by
  induction xs generalizing F with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, signedChoices]
    rw [ih, ih]

def HasFixedIn (b : Block) (f : ℕ → ℕ) : Prop := ∃ i ∈ b.cell, f i = i

theorem tagged_conditions (ts : List (Block × Bool)) (f : ℕ → ℕ) :
    ((∀ b ∈ ts.map Prod.fst, StrictMonoOn f b.cell) ∧
      ∀ t ∈ ts, t.2 = true → HasFixedIn t.1 f) ↔
    ∀ b ∈ ts.map retag, b.holds f := by
  simp only [List.forall_mem_map, retag, Block.holds, Block.cell, HasFixedIn, forall_and]

open Polynomial

set_option maxHeartbeats 1800000 in
/-- Count permutations with no fixed point and with ascents within each prescribed run. -/
theorem deranged_runs (ws : List ℕ) (hpos : ∀ w ∈ ws, 0 < w) :
    let xs := ws.map fun w => (w,false)
    let bs := layout 0 xs
    let n := width xs
    howMany (fun σ : Equiv.Perm (Fin n) =>
      (∀ b ∈ bs, StrictMonoOn (extendPerm σ) b.cell) ∧
      ∀ b ∈ bs, ¬ HasFixedIn b (extendPerm σ)) =
    moment ((ws.map fun w => part w - part (w-1)).prod) := by
  intro xs bs n
  let P := fun σ : Equiv.Perm (Fin n) => ∀ b ∈ bs, StrictMonoOn (extendPerm σ) b.cell
  let B := fun b (σ : Equiv.Perm (Fin n)) => HasFixedIn b (extendPerm σ)
  change howMany (fun σ => P σ ∧ ∀ b ∈ bs, ¬B b σ) = _
  rw [exclude_events bs B P]
  have hbase : xs.map Prod.fst = ws := by simp [xs, List.map_map, Function.comp_def]
  have hwidths : bs.map (fun b => b.hi-b.lo) = ws := by
    have ht : (bs.map fun b => (b,false)).map Prod.fst = layout 0 xs := by
      simp [bs, List.map_map, Function.comp_def]
    have := (retag_layout 0 xs _ ht).2.trans hbase
    simpa [markedWidths, List.map_map, Function.comp_def] using this
  calc
    _ = signedChoices bs (fun ts => moment
        ((((markedWidths ts).map shorten).map fun x => part x.1).prod)) := by
      apply signedChoices_congr
      intro ts ht
      have ht' : ts.map Prod.fst = layout 0 xs := ht
      obtain ⟨hc, hw⟩ := retag_layout 0 xs ts ht'
      have hsize : width (markedWidths ts) = n := congrArg List.sum hw
      have hpos' (x) (hx : x ∈ markedWidths ts) (_ : x.2 = true) : 0 < x.1 := by
        apply hpos
        rw [← hbase, ← hw]
        exact List.mem_map_of_mem hx
      rw [← marked_moment (markedWidths ts) hpos', hsize, hc]
      calc
        _ = howMany (fun σ : Equiv.Perm (Fin n) => ∀ b ∈ ts.map retag, b.holds (extendPerm σ)) := by
          apply howMany_congr
          intro σ
          simpa only [P,B,ht] using tagged_conditions ts (extendPerm σ)
        _ = _ := howMany_perm n (fun f => ∀ b ∈ ts.map retag, b.holds f)
    _ = _ := by
      have hm := signedChoices_map bs (fun b => b.hi-b.lo)
        (fun ts => moment (((ts.map shorten).map fun x => part x.1).prod))
      rw [hwidths] at hm
      exact hm.symm.trans (by simpa using weighted_choices ws 1)

end AlternatingBlocks

namespace AlternatingBlocks

/-- A failed descent between consecutive ascending runs merges the two runs. -/
theorem merge_ascending {f : ℕ → ℕ} {l k r : ℕ} (hl : l < k) (hr : k < r) :
    StrictMonoOn f (Set.Ico l r) ↔ StrictMonoOn f (Set.Ico l k) ∧
      StrictMonoOn f (Set.Ico k r) ∧ f (k-1) < f k := by
  constructor
  · intro h
    refine ⟨h.mono (fun i hi => ⟨hi.1, lt_trans hi.2 hr⟩),
      h.mono (fun i hi => ⟨le_trans hl.le hi.1, hi.2⟩), ?_⟩
    exact h (show k-1 ∈ Set.Ico l r from ⟨by omega, by omega⟩) ⟨hl.le, hr⟩ (by omega)
  · rintro ⟨hleft,hright,hcross⟩ i hi j hj hij
    by_cases hjk : j < k
    · exact hleft ⟨hi.1, lt_trans hij hjk⟩ ⟨hj.1,hjk⟩ hij
    by_cases hki : k ≤ i
    · exact hright ⟨hki,hi.2⟩ ⟨by omega,hj.2⟩ hij
    have h₁ := hleft.monotoneOn (show i ∈ Set.Ico l k from ⟨hi.1, by omega⟩)
      (show k-1 ∈ Set.Ico l k from ⟨by omega, by omega⟩) (show i ≤ k-1 by omega)
    have h₂ := hright.monotoneOn (show k ∈ Set.Ico k r from ⟨le_rfl,hr⟩)
      (show j ∈ Set.Ico k r from ⟨by omega,hj.2⟩) (show k ≤ j by omega)
    exact lt_of_le_of_lt h₁ (lt_of_lt_of_le hcross h₂)

def ascRuns (f : ℕ → ℕ) (a : ℕ) : List ℕ → Prop
  | [] => True
  | w::ws => StrictMonoOn f (Set.Ico a (a+w)) ∧ ascRuns f (a+w) ws

/-- Descents at precisely the separators that still require one. -/
def boundaryDescents (f : ℕ → ℕ) (a w : ℕ) : List ℕ → Prop
  | [] => True
  | v::vs => f (a+w) < f (a+w-1) ∧ boundaryDescents f (a+w) v vs

def normalizedRuns (f : ℕ → ℕ) (pre : List ℕ) (w : ℕ) (ws : List ℕ) : Prop :=
  ascRuns f 0 (pre ++ w::ws) ∧ boundaryDescents f pre.sum w ws

theorem ascRuns_append (f : ℕ → ℕ) (a : ℕ) (xs ys : List ℕ) :
    ascRuns f a (xs ++ ys) ↔ ascRuns f a xs ∧ ascRuns f (a+xs.sum) ys := by
  induction xs generalizing a with
  | nil => simp [ascRuns]
  | cons x xs ih => simp [ascRuns, ih, Nat.add_assoc, and_assoc]

theorem missing_boundary {f : ℕ → ℕ} (hf : Function.Injective f) (pre : List ℕ)
    {w v : ℕ} (hw : 0 < w) (hv : 0 < v) (vs : List ℕ) :
    normalizedRuns f (pre ++ [w]) v vs ∧ ¬ (f (pre.sum+w) < f (pre.sum+w-1)) ↔
      normalizedRuns f pre (w+v) vs := by
  let k := pre.sum+w
  have hne : f k ≠ f (k-1) := fun he => (show k ≠ k-1 by dsimp [k]; omega) (hf he)
  have hcross : ¬ f k < f (k-1) ↔ f (k-1) < f k := by omega
  have hm := merge_ascending (f := f) (l := pre.sum) (k := k) (r := k+v)
    (by dsimp [k]; omega) (by omega)
  simp only [normalizedRuns, ascRuns_append, List.sum_append, List.sum_singleton, ascRuns,
    and_true, Nat.zero_add]
  dsimp [k] at hcross hm
  rw [← Nat.add_assoc pre.sum w v, hm, hcross]
  have hd : boundaryDescents f (pre.sum+w) v vs ↔ boundaryDescents f pre.sum (w+v) vs := by
    cases vs <;> simp [boundaryDescents, Nat.add_assoc]
  tauto

theorem desired_boundary (f : ℕ → ℕ) (pre : List ℕ) (w v : ℕ) (vs : List ℕ) :
    normalizedRuns f pre w (v::vs) ↔
      normalizedRuns f (pre ++ [w]) v vs ∧ f (pre.sum+w) < f (pre.sum+w-1) := by
  simp only [normalizedRuns, List.append_assoc, List.singleton_append, boundaryDescents,
    List.sum_append, List.sum_singleton]
  tauto

noncomputable def runCount (n : ℕ) (pre : List ℕ) (w : ℕ) (ws : List ℕ) : ℚ :=
  howMany (fun σ : Equiv.Perm (Fin n) => (∀ i < n, extendPerm σ i ≠ i) ∧
    normalizedRuns (extendPerm σ) pre w ws)

theorem runCount_cons (n : ℕ) (pre : List ℕ) {w v : ℕ} (hw : 0 < w) (hv : 0 < v)
    (vs : List ℕ) :
    runCount n pre w (v::vs) = runCount n (pre ++ [w]) v vs - runCount n pre (w+v) vs := by
  let P := fun σ : Equiv.Perm (Fin n) => (∀ i < n, extendPerm σ i ≠ i) ∧
    normalizedRuns (extendPerm σ) (pre ++ [w]) v vs
  let B := fun σ : Equiv.Perm (Fin n) =>
    ¬ extendPerm σ (pre.sum+w) < extendPerm σ (pre.sum+w-1)
  calc
    _ = howMany (fun σ => P σ ∧ ¬B σ) := by
      apply howMany_congr
      intro σ
      dsimp only [P,B]
      rw [desired_boundary]
      tauto
    _ = howMany P - howMany (fun σ => P σ ∧ B σ) := howMany_sub P B
    _ = _ := by
      apply congrArg (howMany P - ·)
      apply howMany_congr
      intro σ
      dsimp only [P,B]
      rw [and_assoc, missing_boundary (isPerm_extend σ).1 pre hw hv vs]

end AlternatingBlocks

namespace AlternatingBlocks
open Polynomial

def unmarked (ws : List ℕ) := ws.map fun w => (w,false)

theorem width_unmarked (ws : List ℕ) : width (unmarked ws) = ws.sum := by
  simp [unmarked, width, List.map_map, Function.comp_def]

theorem asc_layout (a : ℕ) (ws : List ℕ) (f : ℕ → ℕ) :
    (∀ b ∈ layout a (unmarked ws), StrictMonoOn f b.cell) ↔ ascRuns f a ws := by
  induction ws generalizing a with
  | nil => simp [unmarked, layout, ascRuns]
  | cons w ws ih =>
    change (∀ b ∈ _ :: layout (a+w) (unmarked ws), StrictMonoOn f b.cell) ↔ _
    rw [List.forall_mem_cons, ih]
    rfl

theorem avoid_layout (ws : List ℕ) (f : ℕ → ℕ) :
    (∀ b ∈ layout 0 (unmarked ws), ¬HasFixedIn b f) ↔ ∀ i < ws.sum, f i ≠ i := by
  constructor
  · intro h i hi he
    obtain ⟨t,ht,_⟩ := layout_covers 0 (unmarked ws) i (by omega)
      (by simpa only [Nat.zero_add, width_unmarked] using hi)
    exact h _ (List.get_mem ..) ⟨i,ht,he⟩
  · rintro h b hb ⟨i,hi,he⟩
    have hbound := layout_upper 0 (unmarked ws) b hb
    rw [Nat.zero_add, width_unmarked] at hbound
    exact h i (lt_of_lt_of_le hi.2 hbound) he

noncomputable def weight (w : ℕ) : ℚ[X] := part w - part (w-1)

theorem runCount_base (pre : List ℕ) (w : ℕ)
    (hp : ∀ k ∈ pre ++ [w], 0 < k) :
    runCount (pre ++ [w]).sum pre w [] = moment (((pre ++ [w]).map weight).prod) := by
  let ws := pre ++ [w]
  have he := deranged_runs ws hp
  change howMany (fun σ : Equiv.Perm (Fin (width (unmarked ws))) =>
    (∀ b ∈ layout 0 (unmarked ws), StrictMonoOn (extendPerm σ) b.cell) ∧
    ∀ b ∈ layout 0 (unmarked ws), ¬HasFixedIn b (extendPerm σ)) = _ at he
  rw [width_unmarked] at he
  refine Eq.trans ?_ he
  apply howMany_congr
  intro σ
  rw [asc_layout, avoid_layout]
  change (_ ∧ ascRuns _ 0 ws ∧ True) ↔ _
  tauto

noncomputable def runPoly (w : ℕ) : List ℕ → ℚ[X]
  | [] => weight w
  | v::vs => weight w * runPoly v vs - runPoly (w+v) vs

theorem runCount_poly (pre : List ℕ) (w : ℕ) (ws : List ℕ) (n : ℕ)
    (hn : n = (pre ++ w::ws).sum) (hp : ∀ k ∈ pre ++ w::ws, 0 < k) :
    runCount n pre w ws = moment ((pre.map weight).prod * runPoly w ws) := by
  induction ws generalizing pre w with
  | nil =>
    subst n
    simpa [List.map_append, runPoly] using runCount_base pre w hp
  | cons v vs ih =>
    have hw : 0 < w := hp _ (by simp)
    have hv : 0 < v := hp _ (by simp)
    rw [runCount_cons n pre hw hv vs]
    have hs := ih (pre ++ [w]) v (by simpa [List.append_assoc] using hn)
      (by simpa [List.append_assoc] using hp)
    have hm := ih pre (w+v) (by simpa [List.sum_append, Nat.add_assoc] using hn)
      (by intro k hk
          rcases List.mem_append.mp hk with hk | hk
          · exact hp k (List.mem_append_left _ hk)
          · rcases List.mem_cons.mp hk with rfl | hk
            · omega
            · exact hp k (by simp [hk]))
    rw [hs, hm, ← map_sub]
    simp [runPoly, List.map_append, mul_sub, mul_assoc]

end AlternatingBlocks

namespace AlternatingBlocks

def edge (f : ℕ → ℕ) (a : ℕ) (up : Bool) : Prop :=
  if up then f a < f (a+1) else f (a+1) < f a

def saw (f : ℕ → ℕ) (a : ℕ) (up : Bool) : ℕ → Prop
  | 0 => True
  | e+1 => edge f a up ∧ saw f (a+1) (!up) e

def exactRuns (f : ℕ → ℕ) (a w : ℕ) (ws : List ℕ) : Prop :=
  ascRuns f a (w::ws) ∧ boundaryDescents f a w ws

theorem exactRuns_cons (f : ℕ → ℕ) (a w v : ℕ) (vs : List ℕ) :
    exactRuns f a w (v::vs) ↔ StrictMonoOn f (Set.Ico a (a+w)) ∧
      f (a+w) < f (a+w-1) ∧ exactRuns f (a+w) v vs := by
  simp only [exactRuns, ascRuns, boundaryDescents]
  tauto

theorem asc_one (f : ℕ → ℕ) (a : ℕ) : StrictMonoOn f (Set.Ico a (a+1)) := by
  rintro i ⟨hi,hi'⟩ j ⟨hj,hj'⟩ hij
  omega

theorem asc_two (f : ℕ → ℕ) (a : ℕ) :
    StrictMonoOn f (Set.Ico a (a+2)) ↔ f a < f (a+1) := by
  constructor
  · intro h
    exact h ⟨le_rfl,by omega⟩ ⟨by omega,by omega⟩ (by omega)
  · rintro h i ⟨hi,hi'⟩ j ⟨hj,hj'⟩ hij
    have hi : i = a := by omega
    have hj : j = a+1 := by omega
    simpa only [hi,hj] using h

theorem pairs_pattern (f : ℕ → ℕ) (a n : ℕ) (tailOne : Bool) :
    exactRuns f a 2 (List.replicate n 2 ++ (if tailOne then [1] else [])) ↔
      saw f a true (2*n+1+tailOne.toNat) := by
  induction n generalizing a with
  | zero =>
    cases tailOne <;> simp [exactRuns, ascRuns, boundaryDescents, saw, edge, asc_one, asc_two]
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, exactRuns_cons, asc_two, ih]
    rw [show 2*(n+1)+1+tailOne.toNat = (2*n+1+tailOne.toNat)+1+1 by omega]
    simp [saw, edge, and_assoc]

theorem singleton_ends_pattern (f : ℕ → ℕ) (n : ℕ) :
    exactRuns f 0 1 (List.replicate n 2 ++ [1]) ↔ saw f 0 false (2*n+1) := by
  cases n with
  | zero => simp [exactRuns, ascRuns, boundaryDescents, saw, edge, asc_one]
  | succ n =>
    rw [List.replicate_succ, List.cons_append, exactRuns_cons]
    have h := pairs_pattern f 1 n true
    simp only [Bool.true_eq, if_true, Bool.toNat_true] at h
    rw [show 2*(n+1)+1 = (2*n+1+1)+1 by omega]
    simpa [saw, edge, asc_one] using and_congr_right (a := f 1 < f 0) (fun _ => h)

theorem saw_positions (f : ℕ → ℕ) (a e : ℕ) (up : Bool) :
    saw f a up e ↔ ∀ i < e, edge f (a+i) (if i%2 = 0 then up else !up) := by
  induction e generalizing a up with
  | zero => simp [saw]
  | succ e ih =>
    rw [saw, ih]
    constructor
    · rintro ⟨h₀,h⟩ i hi
      cases i with
      | zero => simpa using h₀
      | succ j =>
        have he := h j (by omega)
        rw [show a+1+j = a+(j+1) by omega] at he
        by_cases hp : j%2 = 0
        · simpa [hp, show (j+1)%2 ≠ 0 by omega, Nat.succ_eq_add_one] using he
        · simpa [hp, show (j+1)%2 = 0 by omega, Nat.succ_eq_add_one] using he
    · intro h
      refine ⟨by simpa using h 0 (by omega), ?_⟩
      intro j hj
      have he := h (j+1) (by omega)
      have heq : a+(j+1) = a+1+j := by omega
      rw [heq] at he
      split_ifs with hp
      · simpa [show (j+1)%2 ≠ 0 by omega] using he
      · simpa [show (j+1)%2 = 0 by omega] using he

open OMA.S_oeis_a129817

private theorem edge_pair {N : ℕ} (σ : Equiv.Perm (Fin N)) (i j : Fin N)
    (hij : j.val = i.val + 1) (up : Bool) :
    edge (extendPerm σ) i.val up ↔ (if up then σ i < σ j else σ j < σ i) := by
  unfold edge
  rw [← hij]
  cases up <;> simp only [extendPerm, dif_pos i.isLt, dif_pos j.isLt] <;> rfl

theorem saw_permutation {N : ℕ} (σ : Equiv.Perm (Fin N)) (up : Bool) :
    saw (extendPerm σ) 0 up (N-1) ↔
      ∀ i j : Fin N, j.val = i.val + 1 →
        (Even i.val → (if up then σ i < σ j else σ j < σ i)) ∧
        (Odd i.val → (if !up then σ i < σ j else σ j < σ i)) := by
  rw [saw_positions]
  simp only [Nat.zero_add]
  constructor
  · intro h i j hij
    have hj := j.isLt
    have hx := h i.val (by omega)
    constructor
    · rintro ⟨k,hk⟩
      rw [if_pos (show i.val%2 = 0 by omega)] at hx
      exact (edge_pair σ i j hij up).mp hx
    · rintro ⟨k,hk⟩
      rw [if_neg (show i.val%2 ≠ 0 by omega)] at hx
      exact (edge_pair σ i j hij (!up)).mp hx
  · intro h x hx
    let i : Fin N := ⟨x,by omega⟩
    let j : Fin N := ⟨x+1,by omega⟩
    have hh := h i j rfl
    split_ifs with hp
    · apply (edge_pair σ i j rfl up).mpr
      exact hh.1 ⟨x/2,by change x = x/2+x/2; omega⟩
    · apply (edge_pair σ i j rfl (!up)).mpr
      exact hh.2 ⟨x/2,by change x = 2*(x/2)+1; omega⟩

theorem up_saw {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    saw (extendPerm σ) 0 true (N-1) ↔ UpDown σ := by
  simpa [UpDown] using saw_permutation σ true

theorem down_saw {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    saw (extendPerm σ) 0 false (N-1) ↔ DownUp σ := by
  simpa [DownUp] using saw_permutation σ false

private theorem fixed_iff {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    (∀ i < N, extendPerm σ i ≠ i) ↔ ∀ i, σ i ≠ i := by
  constructor
  · intro h i he
    apply h i.val i.isLt
    simpa only [extendPerm, dif_pos i.isLt] using congrArg Fin.val he
  · intro h x hx he
    apply h ⟨x,hx⟩
    apply Fin.ext
    simpa only [extendPerm, dif_pos hx] using he

theorem reverse_root_run (n : ℕ) :
    runCount (2*(n+1)) [] 2 (List.replicate n 2) = (b (2*(n+1)) : ℚ) := by
  classical
  trans howMany (fun σ : Equiv.Perm (Fin (2*(n+1))) => UpDown σ ∧ ∀ i, σ i ≠ i)
  swap
  · unfold howMany b
    congr 2 <;> ext σ <;> simp
  apply howMany_congr
  intro σ
  change (_ ∧ exactRuns (extendPerm σ) 0 2 (List.replicate n 2)) ↔ _
  have h := pairs_pattern (extendPerm σ) 0 n false
  simp only [Bool.false_eq_true, if_false, List.append_nil, Bool.toNat_false, Nat.add_zero] at h
  rw [fixed_iff, h, ← show 2*(n+1)-1 = 2*n+1 by omega, up_saw]
  exact and_comm

theorem alternating_root_run (n : ℕ) :
    runCount (2*(n+1)) [] 1 (List.replicate n 2 ++ [1]) = (a (2*(n+1)) : ℚ) := by
  classical
  trans howMany (fun σ : Equiv.Perm (Fin (2*(n+1))) => DownUp σ ∧ ∀ i, σ i ≠ i)
  swap
  · unfold howMany a
    congr 2 <;> ext σ <;> simp
  apply howMany_congr
  intro σ
  change (_ ∧ exactRuns (extendPerm σ) 0 1 (List.replicate n 2 ++ [1])) ↔ _
  rw [fixed_iff, singleton_ends_pattern, ← show 2*(n+1)-1 = 2*n+1 by omega, down_saw]
  exact and_comm

end AlternatingBlocks

namespace AlternatingBlocks
open OMA.S_oeis_a129817

def reciprocalFact (w : ℕ) : ℚ := (w.factorial : ℚ)⁻¹

noncomputable def unrestricted (n : ℕ) (pre : List ℕ) (w : ℕ) (ws : List ℕ) : ℚ :=
  howMany (fun σ : Equiv.Perm (Fin n) => normalizedRuns (extendPerm σ) pre w ws)

def scalarRuns (w : ℕ) : List ℕ → ℚ
  | [] => reciprocalFact w
  | v::vs => reciprocalFact w * scalarRuns v vs - scalarRuns (w+v) vs

theorem unrestricted_cons (n : ℕ) (pre : List ℕ) {w v : ℕ} (hw : 0 < w) (hv : 0 < v)
    (vs : List ℕ) : unrestricted n pre w (v::vs) =
      unrestricted n (pre ++ [w]) v vs - unrestricted n pre (w+v) vs := by
  let P := fun σ : Equiv.Perm (Fin n) => normalizedRuns (extendPerm σ) (pre ++ [w]) v vs
  let B := fun σ : Equiv.Perm (Fin n) =>
    ¬ extendPerm σ (pre.sum+w) < extendPerm σ (pre.sum+w-1)
  calc
    _ = howMany (fun σ => P σ ∧ ¬B σ) := by
      apply howMany_congr
      intro σ
      dsimp only [P,B]
      rw [desired_boundary, not_not]
    _ = _ := by
      rw [howMany_sub]
      apply congrArg (howMany P - ·)
      apply howMany_congr
      intro σ
      exact missing_boundary (isPerm_extend σ).1 pre hw hv vs

private theorem unmarked_noFixedCondition (a : ℕ) (ws : List ℕ) (b : Block)
    (hb : b ∈ layout a (unmarked ws)) : b.marked = false := by
  induction ws generalizing a with
  | nil => simp [unmarked,layout] at hb
  | cons w ws ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · rfl
    · exact ih _ hb

theorem unrestricted_ascending (ws : List ℕ) :
    howMany (fun σ : Equiv.Perm (Fin ws.sum) => ascRuns (extendPerm σ) 0 ws) =
      (ws.sum.factorial : ℚ) * (ws.map reciprocalFact).prod := by
  let xs := unmarked ws
  let bs := layout 0 xs
  have hcount : howMany (fun σ : Equiv.Perm (Fin ws.sum) => ascRuns (extendPerm σ) 0 ws) =
      (Nat.card (Arrangements ws.sum bs) : ℚ) := by
    refine Eq.trans ?_ (howMany_perm ws.sum (fun f => ∀ b ∈ bs, b.holds f))
    apply howMany_congr
    intro σ
    rw [← asc_layout]
    apply forall_congr'
    intro b
    apply forall_congr'
    intro hb
    simp only [Block.holds, unmarked_noFixedCondition _ _ _ hb, Bool.false_eq_true,
      false_implies, and_true, Block.cell]
  have hc := marked_count xs (by intro x hx h; obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hx; contradiction)
  have hid : xs.map shorten = xs := by simp [xs,unmarked,shorten,List.map_map, Function.comp_def]
  rw [hid, width_unmarked] at hc
  have hd : (xs.map fun x => x.1.factorial) = ws.map Nat.factorial := by
    simp [xs,unmarked,List.map_map, Function.comp_def]
  rw [hd] at hc
  have hprod (ys : List ℕ) : (ys.map reciprocalFact).prod = ((((ys.map Nat.factorial).prod : ℕ) : ℚ))⁻¹ := by
    induction ys with
    | nil => simp
    | cons w ws ih => simp only [List.map_cons,List.prod_cons, ih, reciprocalFact,Nat.cast_mul,
        mul_inv_rev]; ring
  rw [hcount,hprod ws,← div_eq_mul_inv]
  have hp (ys : List ℕ) : (0 : ℕ) < (ys.map Nat.factorial).prod := by
    induction ys with
    | nil => decide
    | cons w ws ih => exact Nat.mul_pos (Nat.factorial_pos _) ih
  apply (eq_div_iff (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hp ws)))).mpr
  exact_mod_cast hc

theorem unrestricted_poly (n : ℕ) (pre : List ℕ) (w : ℕ) (ws : List ℕ)
    (hn : n = (pre ++ w::ws).sum) (hp : ∀ k ∈ pre ++ w::ws, 0 < k) :
    unrestricted n pre w ws = (n.factorial : ℚ) * (pre.map reciprocalFact).prod * scalarRuns w ws := by
  induction ws generalizing pre w with
  | nil =>
    subst n
    have he := unrestricted_ascending (pre++[w])
    simpa [unrestricted, normalizedRuns,boundaryDescents,scalarRuns,List.map_append,mul_assoc] using he
  | cons v vs ih =>
    have hw : 0 < w := hp _ (by simp)
    have hv : 0 < v := hp _ (by simp)
    rw [unrestricted_cons n pre hw hv vs]
    have hs := ih (pre ++ [w]) v (by simpa [List.append_assoc] using hn)
      (by simpa [List.append_assoc] using hp)
    have hm := ih pre (w+v) (by simpa [List.sum_append, Nat.add_assoc] using hn)
      (by intro k hk
          rcases List.mem_append.mp hk with hk | hk
          · exact hp k (List.mem_append_left _ hk)
          · rcases List.mem_cons.mp hk with rfl | hk
            · omega
            · exact hp k (by simp [hk]))
    rw [hs,hm]
    simp [scalarRuns, List.map_append, mul_sub, mul_assoc]

def secantCoeff : ℕ → ℚ
  | 0 => 1
  | n+1 => scalarRuns 2 (List.replicate n 2)

private def reverseValues (N : ℕ) : Equiv.Perm (Equiv.Perm (Fin N)) where
  toFun σ := σ.trans Fin.revPerm
  invFun σ := σ.trans Fin.revPerm
  left_inv σ := by apply Equiv.ext; intro i; exact Fin.rev_rev _
  right_inv σ := by apply Equiv.ext; intro i; exact Fin.rev_rev _

private theorem count_ascending_orientation (N : ℕ) :
    howMany (fun σ : Equiv.Perm (Fin N) => UpDown σ) = (E N : ℚ) := by
  classical
  have h (σ : Equiv.Perm (Fin N)) : UpDown σ ↔ DownUp (reverseValues N σ) := by
    have happ (i : Fin N) : reverseValues N σ i = (σ i).rev := rfl
    unfold UpDown DownUp
    simp only [happ, Fin.rev_lt_rev]
  have hc := Fintype.card_congr ((reverseValues N).subtypeEquiv h)
  rw [Fintype.card_subtype, Fintype.card_subtype] at hc
  unfold howMany E
  apply congrArg (Nat.cast : ℕ → ℚ)
  convert! hc using 2 <;> ext i <;> simp

theorem euler_secant_succ (n : ℕ) :
    (E (2*(n+1)) : ℚ) = ((2*(n+1)).factorial : ℚ) * secantCoeff (n+1) := by
  rw [← count_ascending_orientation]
  let N := 2*(n+1)
  have hp := unrestricted_poly N [] 2 (List.replicate n 2)
    (by simp [N, List.sum_replicate, smul_eq_mul]; omega) (by simp)
  refine Eq.trans ?_ (by simpa [secantCoeff, N] using hp)
  apply howMany_congr
  intro σ
  change UpDown σ ↔ exactRuns (extendPerm σ) 0 2 (List.replicate n 2)
  have h := pairs_pattern (extendPerm σ) 0 n false
  simp only [if_false, Bool.false_eq_true, List.append_nil, Bool.toNat_false, Nat.add_zero] at h
  rw [h, ← show 2*(n+1)-1 = 2*n+1 by omega, up_saw]

end AlternatingBlocks

namespace AlternatingBlocks

theorem scalar_pairs_sum (w n : ℕ) :
    scalarRuns w (List.replicate n 2) = ∑ k ∈ Finset.range (n+1),
      (-1:ℚ)^k * reciprocalFact (w+2*k) * secantCoeff (n-k) := by
  induction n generalizing w with
  | zero => simp [scalarRuns,secantCoeff]
  | succ n ih =>
    conv_rhs => rw [Finset.sum_range_succ']
    rw [List.replicate_succ, scalarRuns, ih (w+2)]
    simp only [pow_zero, one_mul, Nat.mul_zero, Nat.add_zero, Nat.sub_zero,
      Nat.succ_sub_succ_eq_sub, pow_succ, mul_neg_one, neg_mul]
    simp_rw [show ∀ k : ℕ, w+2*(k+1) = w+2+2*k by intro k; omega]
    rw [Finset.sum_neg_distrib]
    change reciprocalFact w * secantCoeff (n+1) - _ = _
    ring

theorem secant_rec (n : ℕ) :
    secantCoeff (n+1) = ∑ k ∈ Finset.range (n+1),
      (-1:ℚ)^k * (reciprocalFact (2+2*k) * secantCoeff (n-k)) := by
  rw [secantCoeff]
  simpa only [← mul_assoc] using scalar_pairs_sum 2 n

/-- A finite decreasing alternating sum is squeezed by its first two truncations. -/
private theorem alt_bounds (m : ℕ) (f : ℕ → ℚ)
    (hpos : ∀ i < m, 0 ≤ f i) (hdec : ∀ i, i+1 < m → f (i+1) ≤ f i)
    (h0 : 0 ≤ f 0) :
    0 ≤ ∑ i ∈ Finset.range m, (-1:ℚ)^i * f i ∧
      ∑ i ∈ Finset.range m, (-1:ℚ)^i * f i ≤ f 0 := by
  induction m generalizing f with
  | zero => simpa using h0
  | succ m ih =>
    cases m with
    | zero => simpa
    | succ m =>
      have htail := ih (fun i => f (i+1)) (fun i hi => hpos _ (by omega))
        (fun i hi => hdec _ (by omega)) (hpos 1 (by omega))
      rw [Finset.sum_range_succ']
      simp only [pow_succ, mul_neg_one, neg_mul, Finset.sum_neg_distrib, pow_zero, one_mul]
      have := hdec 0 (by omega)
      constructor <;> linarith [htail.1,htail.2]

private theorem reciprocal_contraction (k : ℕ) :
    3 * reciprocalFact (2+2*(k+1)) ≤ reciprocalFact (2+2*k) := by
  let i := 2+2*k
  have hi : 2 ≤ i := by dsimp [i]; omega
  rw [show 2+2*(k+1) = (i+1)+1 by dsimp [i]; omega]
  change 3 * ((((i+1)+1).factorial : ℚ))⁻¹ ≤ (i.factorial : ℚ)⁻¹
  rw [Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul]
  push_cast
  have hq : (2:ℚ) ≤ i := by exact_mod_cast hi
  have hp : (0:ℚ) < i.factorial := by positivity
  field_simp
  nlinarith [mul_nonneg (show 0 ≤ (i:ℚ)+1 by positivity) (show 0 ≤ (i:ℚ)+1 by positivity)]

theorem secant_step (n : ℕ) :
    0 < secantCoeff n ∧ secantCoeff n / 3 ≤ secantCoeff (n+1) ∧
      secantCoeff (n+1) ≤ secantCoeff n / 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => norm_num [secantCoeff,scalarRuns,reciprocalFact,Nat.factorial]
    | succ n =>
      have hn := ih n (by omega)
      have hpos : 0 < secantCoeff (n+1) := by linarith [hn.1,hn.2.1]
      let f := fun k => reciprocalFact (2+2*k) * secantCoeff (n+1-k)
      have hfp (i : ℕ) (hi : i < n+2) : 0 ≤ f i := by
        have hs : 0 < secantCoeff (n+1-i) := by
          by_cases h : i = 0
          · simpa [h] using hpos
          · exact (ih _ (by omega)).1
        dsimp [f,reciprocalFact]
        positivity
      have hfd (i : ℕ) (hi : i+1 < n+2) : f (i+1) ≤ f i := by
        let t := n+1-(i+1)
        have ht : t < n+1 := by dsimp [t]; omega
        have hrec := ih t ht
        have hnon : 0 ≤ reciprocalFact (2+2*(i+1)) := by dsimp [reciprocalFact]; positivity
        have hco := reciprocal_contraction i
        have htop : 0 ≤ secantCoeff (t+1) := by linarith [hrec.1,hrec.2.1]
        change reciprocalFact _ * secantCoeff t ≤ reciprocalFact _ * secantCoeff (n+1-i)
        rw [show n+1-i = t+1 by dsimp [t]; omega]
        calc
          _ ≤ reciprocalFact _ * (3*secantCoeff (t+1)) :=
            mul_le_mul_of_nonneg_left (by linarith [hrec.2.1]) hnon
          _ = (3*reciprocalFact (2+2*(i+1))) * secantCoeff (t+1) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hco htop
      have htail := alt_bounds (n+1) (fun i => f (i+1)) (fun i hi => hfp _ (by omega))
        (fun i hi => hfd _ (by omega)) (hfp 1 (by omega))
      have he := secant_rec (n+1)
      change secantCoeff (n+1+1) = ∑ k ∈ Finset.range (n+1+1), (-1:ℚ)^k * f k at he
      rw [Finset.sum_range_succ'] at he
      simp only [pow_succ, mul_neg_one, neg_mul, Finset.sum_neg_distrib, pow_zero, one_mul] at he
      have h0 : f 0 = secantCoeff (n+1) / 2 := by norm_num [f,reciprocalFact,Nat.factorial]; ring
      have h1 : f 1 = secantCoeff n / 24 := by norm_num [f,reciprocalFact,Nat.factorial]; ring
      rw [h1] at htail
      rw [h0] at he
      exact ⟨hpos, by linarith [hn.2.1,htail.2], by linarith [htail.1]⟩

end AlternatingBlocks

namespace AlternatingBlocks

def qstep (n : ℕ) : ℚ := secantCoeff (n+1)/secantCoeff n
def backRatio (m k : ℕ) : ℚ := secantCoeff m / secantCoeff (m+k)

theorem qstep_bounds (n : ℕ) : 1/3 ≤ qstep n ∧ qstep n ≤ 1/2 := by
  obtain ⟨hp, hl, hu⟩ := secant_step n
  exact ⟨(le_div_iff₀ hp).mpr (by linarith), (div_le_iff₀ hp).mpr (by linarith)⟩

theorem back_zero (m : ℕ) : backRatio m 0 = 1 := by
  simp [backRatio, ne_of_gt (secant_step m).1]

theorem back_next (m k : ℕ) :
    backRatio m (k+1) = backRatio m k * (qstep (m+k))⁻¹ := by
  have h := (secant_step (m+k)).1
  unfold backRatio qstep
  rw [← Nat.add_assoc]
  field_simp

theorem inv_q_bounds (n : ℕ) : 0 ≤ (qstep n)⁻¹ ∧ (qstep n)⁻¹ ≤ 3 := by
  obtain ⟨lo,hi⟩ := qstep_bounds n
  have hp : 0 < qstep n := by linarith
  rw [inv_eq_one_div]
  exact ⟨by positivity,(div_le_iff₀ hp).mpr (by linarith)⟩

theorem inv_q_difference (i j : ℕ) :
    |(qstep i)⁻¹-(qstep j)⁻¹| ≤ (9:ℚ)*|qstep i - qstep j| := by
  have h₁ := inv_q_bounds i
  have h₂ := inv_q_bounds j
  have hi : qstep i ≠ 0 := by have := (qstep_bounds i).1; linarith
  have hj : qstep j ≠ 0 := by have := (qstep_bounds j).1; linarith
  rw [show (qstep i)⁻¹-(qstep j)⁻¹ =
    ((qstep i)⁻¹*(qstep j)⁻¹)*(qstep j-qstep i) by field_simp]
  rw [abs_mul, abs_of_nonneg (mul_nonneg h₁.1 h₂.1),abs_sub_comm (qstep j)]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  exact (mul_le_mul h₁.2 h₂.2 h₂.1 (by norm_num)).trans_eq (by norm_num)

theorem back_bounds (m k : ℕ) : 0 ≤ backRatio m k ∧ backRatio m k ≤ 3^k := by
  induction k with
  | zero => simp [back_zero]
  | succ k ih =>
    rw [back_next,pow_succ]
    have h := inv_q_bounds (m+k)
    exact ⟨mul_nonneg ih.1 h.1,mul_le_mul ih.2 h.2 h.1 (by positivity)⟩

/-- Adjacent inverse products inherit the worst of the enclosed adjacent ratio changes. -/
theorem back_difference (m k : ℕ) (d : ℚ) (hd : 0 ≤ d)
    (hp : ∀ i, m ≤ i → i < m+k → |qstep (i+1)-qstep i| ≤ d) :
    |backRatio (m+1) k - backRatio m k| ≤ (k:ℚ)*3^(k+1)*d := by
  induction k with
  | zero => simp [back_zero]
  | succ k ih =>
    have hprev := ih (fun i hl hu => hp i hl (by omega))
    have hq := (inv_q_difference (m+1+k) (m+k)).trans
      (mul_le_mul_of_nonneg_left (by simpa [Nat.add_right_comm] using hp (m+k) (by omega) (by omega)) (by norm_num))
    have hinv := inv_q_bounds (m+1+k)
    have hback := back_bounds m k
    rw [back_next,back_next]
    calc
      _ = |(backRatio (m+1) k-backRatio m k)*(qstep (m+1+k))⁻¹ +
          backRatio m k*((qstep (m+1+k))⁻¹-(qstep (m+k))⁻¹)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ ((k:ℚ)*3^(k+1)*d)*3 + 3^k*(9*d) := by
        rw [abs_mul,abs_mul,abs_of_nonneg hinv.1,abs_of_nonneg hback.1]
        exact add_le_add (mul_le_mul hprev hinv.2 hinv.1 (by positivity))
          (mul_le_mul hback.2 hq (abs_nonneg _) (by positivity))
      _ = _ := by push_cast; ring

end AlternatingBlocks

namespace AlternatingBlocks

def contractionRate : ℚ := 4/5
private def cost (k : ℕ) : ℚ :=
  k * 3^(k+1) * (5/4:ℚ)^k * reciprocalFact (2+2*k)

private theorem recip_two (m : ℕ) :
    reciprocalFact (m+2) * ((m:ℚ)+1) * ((m:ℚ)+2) = reciprocalFact m := by
  unfold reciprocalFact
  rw [Nat.factorial_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_mul]
  push_cast
  have hp : (0:ℚ) < m.factorial := by positivity
  field_simp; ring

private theorem cost_decay (k : ℕ) : cost (k+2) ≤ cost (k+1)/4 := by
  let m := 2+2*(k+1)
  have hrec := recip_two m
  have h1 : 0 < (m:ℚ)+1 := by positivity
  have h2 : 0 < (m:ℚ)+2 := by positivity
  apply (le_of_mul_le_mul_right · (mul_pos h1 h2))
  unfold cost
  rw [show 2+2*(k+2) = m+2 by dsimp [m]; omega]
  have hr : 0 ≤ reciprocalFact m := by dsimp [reciprocalFact]; positivity
  have hnum : (15:ℚ)*((k:ℚ)+2) ≤ ((k:ℚ)+1)*((m:ℚ)+1)*((m:ℚ)+2) := by
    dsimp [m]
    push_cast
    nlinarith [sq_nonneg (k:ℚ),pow_nonneg (Nat.cast_nonneg (α:=ℚ) k) 3]
  have hscale : 0 ≤ (3:ℚ)^(k+2)*(5/4:ℚ)^(k+1)*reciprocalFact m/4 := by positivity
  have hb := mul_le_mul_of_nonneg_right hnum hscale
  change _ ≤ _ * (((m:ℚ)+1)*((m:ℚ)+2))
  calc
    _ = (((k:ℚ)+2) * 3^(k+3) * (5/4:ℚ)^(k+2)) * reciprocalFact m := by
      rw [← hrec]; push_cast; ring
    _ ≤ _ := by convert! hb using 1 <;> dsimp only [m] <;> push_cast <;> ring

private theorem cost_budget (n : ℕ) : ∑ k ∈ Finset.range n, cost (k+1) ≤ 5/8 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ']
    have h := Finset.sum_le_sum (s := Finset.range n) (fun k _ => cost_decay k)
    rw [← Finset.sum_div] at h
    have hc : cost 1 = 15/32 := by norm_num [cost, reciprocalFact, Nat.factorial]
    change _ + cost 1 ≤ _
    rw [hc]
    linarith

private theorem last_cost (n : ℕ) : 3^(n+1)*reciprocalFact (2+2*(n+1)) ≤
    (1/8:ℚ)*contractionRate^n := by
  induction n with
  | zero => norm_num [contractionRate,reciprocalFact,Nat.factorial]
  | succ n ih =>
    let m := 2+2*(n+1)
    have hr := recip_two m
    have hpos : 0 ≤ reciprocalFact (m+2) := by dsimp [reciprocalFact]; positivity
    have hm : (4:ℚ) ≤ m := by exact_mod_cast (show 4 ≤ m by dsimp [m]; omega)
    have hf : 3*reciprocalFact (m+2) ≤ contractionRate*reciprocalFact m := by
      rw [← hr]; dsimp [contractionRate]
      have ha : 3 ≤ (4/5:ℚ)*((m:ℚ)+1)*((m:ℚ)+2) := by nlinarith [sq_nonneg (m:ℚ)]
      nlinarith [mul_le_mul_of_nonneg_right ha hpos]
    rw [show 2+2*(n+1+1) = m+2 by dsimp [m]; omega,pow_succ (3:ℚ),pow_succ contractionRate]
    have hg := mul_le_mul_of_nonneg_left hf (show 0 ≤ (3:ℚ)^(n+1) by positivity)
    have hh := mul_le_mul_of_nonneg_right ih (show 0 ≤ contractionRate by norm_num [contractionRate])
    change 3^(n+1)*reciprocalFact m * contractionRate ≤ _ at hh
    nlinarith

theorem qstep_sum (n : ℕ) : qstep n = ∑ k ∈ Finset.range (n+1),
    (-1:ℚ)^k * reciprocalFact (2+2*k) * backRatio (n-k) k := by
  unfold qstep
  rw [secant_rec, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  rw [backRatio, Nat.sub_add_cancel (by simpa using hk : k ≤ n)]
  ring

private def summand (n k : ℕ) := (-1:ℚ)^k * reciprocalFact (2+2*k) * backRatio (n-k) k

theorem qstep_decay (n : ℕ) :
    |qstep (n+1)-qstep n| ≤ contractionRate^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hr0 : 0 ≤ contractionRate := by norm_num [contractionRate]
    have hr1 : contractionRate ≤ 1 := by norm_num [contractionRate]
    have bound (k : ℕ) (hk : k ≤ n) :
        |summand (n+1) k-summand n k| ≤ cost k * contractionRate^n := by
      have h := back_difference (n-k) k (contractionRate^(n-k)) (by positivity)
        (fun i hm hi => (ih i (by omega)).trans (pow_le_pow_of_le_one hr0 hr1 hm))
      have hc : 0 ≤ reciprocalFact (2+2*k) := by unfold reciprocalFact; positivity
      unfold summand
      rw [show n+1-k = (n-k)+1 by omega, ← mul_sub,abs_mul,abs_mul,abs_pow]
      simp only [abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg hc]
      refine (mul_le_mul_of_nonneg_left h hc).trans_eq ?_
      have hpow : contractionRate^n = contractionRate^(n-k)*contractionRate^k := by
        rw [←pow_add,Nat.sub_add_cancel hk]
      have hcancel : (5/4:ℚ)^k * contractionRate^k = 1 := by rw [←mul_pow]; norm_num [contractionRate]
      unfold cost
      rw [hpow]
      linear_combination -reciprocalFact (2+2*k)*(k:ℚ)*3^(k+1)*contractionRate^(n-k)*hcancel
    have hs (j : ℕ) : qstep j = ∑ k ∈ Finset.range (j+1), summand j k := qstep_sum j
    rw [hs (n+1),Finset.sum_range_succ,hs n]
    let H (k : ℕ) : ℚ := summand (n+1) k - summand n k
    rw [show (∑ k ∈ Finset.range (n+1),summand (n+1) k) + summand (n+1) (n+1) -
        (∑ k ∈ Finset.range (n+1),summand n k) =
        (∑ k ∈ Finset.range (n+1),H k) + summand (n+1) (n+1) by
          simp only [H,Finset.sum_sub_distrib]; ring]
    have hsum := calc
      |∑ k ∈ Finset.range (n+1), H k| ≤ ∑ k ∈ Finset.range (n+1), |H k| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range (n+1), cost k * contractionRate^n :=
        Finset.sum_le_sum (fun k hk => bound k (by simpa using hk))
      _ ≤ (5/8:ℚ)*contractionRate^n := by
        rw [←Finset.sum_mul,Finset.sum_range_succ']
        simp only [cost, Nat.cast_zero, zero_mul, add_zero]
        exact mul_le_mul_of_nonneg_right (cost_budget n) (by positivity)
    have hlast : |summand (n+1) (n+1)| ≤ (1/8:ℚ)*contractionRate^n := by
      have h := back_bounds 0 (n+1)
      have hn : 0 ≤ reciprocalFact (2+2*(n+1)) := by unfold reciprocalFact; positivity
      simp only [summand,Nat.sub_self,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
        abs_of_nonneg hn,abs_of_nonneg h.1]
      exact (mul_le_mul_of_nonneg_left h.2 hn).trans (by simpa only [mul_comm] using last_cost n)
    exact (abs_add_le _ _).trans (by linarith [hsum,hlast,pow_nonneg hr0 n])

end AlternatingBlocks

namespace AlternatingBlocks
open OMA.S_oeis_a129817

noncomputable def mass (n : ℕ) : ℝ := E (2*n)
noncomputable def growth (n : ℕ) : ℝ := (2*(n:ℝ)+2)*(2*n+1)*(qstep n:ℝ)

theorem mass_zero : mass 0 = 1 := by simp [mass,E,DownUp]

private theorem euler_formula (n : ℕ) :
    (E (2*n):ℚ) = ((2*n).factorial:ℚ)*secantCoeff n := by
  cases n with
  | zero => simp [E,DownUp,secantCoeff]
  | succ n => exact euler_secant_succ n

theorem mass_one : mass 1 = 1 := by
  have h := euler_formula 1
  norm_num [secantCoeff,scalarRuns,reciprocalFact,Nat.factorial] at h
  unfold mass
  exact_mod_cast h

theorem mass_step (n : ℕ) : mass (n+1) = growth n * mass n := by
  have h : (E (2*(n+1)):ℚ) = (2*(n:ℚ)+2)*(2*n+1)*qstep n*(E (2*n):ℚ) := by
    rw [euler_formula,euler_formula,show 2*(n+1) = 2*n+1+1 by omega,
      Nat.factorial_succ,Nat.factorial_succ,qstep]
    push_cast
    field_simp [(secant_step n).1.ne']
    <;> ring
  unfold mass growth
  exact_mod_cast h

theorem real_qbounds (n : ℕ) : (1/3:ℝ) ≤ qstep n ∧ (qstep n:ℝ) ≤ 1/2 := by
  constructor
  · simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr (qstep_bounds n).1
  · simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr (qstep_bounds n).2

theorem growth_pos (n : ℕ) : 0 < growth n := by
  have h : 0 < (qstep n:ℝ) := by linarith [(real_qbounds n).1]
  unfold growth
  positivity

theorem mass_pos (n : ℕ) : 0 < mass n := by
  induction n with
  | zero => rw [mass_zero]; norm_num
  | succ n ih => rw [mass_step]; exact mul_pos (growth_pos n) ih

theorem growth_lower (n : ℕ) (hn : 1 ≤ n) : ((n:ℝ)+1)^2 ≤ growth n := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h := mul_le_mul_of_nonneg_left (real_qbounds n).1
    (show 0 ≤ (2*(n:ℝ)+2)*(2*n+1) by positivity)
  unfold growth
  nlinarith [mul_nonneg (sub_nonneg.mpr hn') (show 0 ≤ (n:ℝ)+1 by positivity)]

theorem growth_upper (n : ℕ) : growth n ≤ 2*((n:ℝ)+1)^2 := by
  have h := mul_le_mul_of_nonneg_left (real_qbounds n).2
    (show 0 ≤ (2*(n:ℝ)+2)*(2*n+1) by positivity)
  unfold growth
  linarith only [h,show 0 ≤ (n:ℝ) by positivity]

private theorem small_decay (n : ℕ) (hn : 50 ≤ n) :
    10*((n:ℝ)+1)*(4/5:ℝ)^n ≤ 1 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hn' : (50:ℝ) ≤ n := by exact_mod_cast hn
    have h := mul_le_mul_of_nonneg_right (show 10*((n:ℝ)+1+1)*(4/5) ≤ 10*(n+1) by linarith)
      (show 0 ≤ (4/5:ℝ)^n by positivity)
    push_cast
    rw [pow_succ]
    linarith

theorem growth_gap (n : ℕ) (hn : 50 ≤ n) : 2*((n:ℝ)+1) ≤ growth (n+1)-growth n := by
  let x : ℝ := n
  let A := (2*x+2)*(2*x+1)
  let B := (2*x+4)*(2*x+3)
  let q : ℝ := qstep n
  let q' : ℝ := qstep (n+1)
  have hx : 0 ≤ x := Nat.cast_nonneg _
  have H : |q'-q| ≤ (4/5:ℝ)^n := by
    dsimp [q',q]
    simpa [contractionRate] using (Rat.cast_le (K := ℝ)).mpr (qstep_decay n)
  have H' : q-q' ≤ 1/(10*(x+1)) := by
    refine (abs_sub_comm q' q ▸ H : |q-q'| ≤ _ ) |>.trans' (le_abs_self _) |>.trans ?_
    apply (le_div_iff₀ (by positivity)).mpr
    simpa [x,mul_comm] using small_decay n hn
  have ha : 0 ≤ A := by dsimp [A]; positivity
  have h₁ := mul_le_mul_of_nonneg_left H' ha
  have he : A * (1/(10*(x+1))) = (2*x+1)/5 := by
    dsimp [A]; field_simp; ring
  rw [he] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (real_qbounds (n+1)).1
    (show 0 ≤ 8*x+10 by positivity)
  have hdiff : B*q'-A*q = (8*x+10)*q'-A*(q-q') := by dsimp [A,B]; ring
  have hg : growth (n+1) = B*q' := by dsimp [growth,B,x,q']; push_cast; ring
  rw [hg]
  change 2*(x+1) ≤ B*q'-A*q
  rw [hdiff]
  change _ ≤ (8*x+10)*q' at h₂
  linarith

end AlternatingBlocks

namespace AlternatingBlocks
open Polynomial

abbrev RPoly := Polynomial ℚ
abbrev Series := PowerSeries RPoly

noncomputable def cosineHalf : Series :=
  PowerSeries.mk fun n => (-1 : RPoly)^n * part (2*n)

noncomputable def sineHalf : Series :=
  PowerSeries.mk fun n => (-1 : RPoly)^n * part (2*n+1)

theorem part_next (j : ℕ) :
    part (j+1) * ((j : RPoly)+1) = Polynomial.X * part j := by
  have hc : (j : RPoly)+1 = Polynomial.C ((j : ℚ)+1) := by simp
  rw [hc, part, part, mul_comm _ (Polynomial.C _), C_mul_monomial, X_mul_monomial]
  congr 1
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one, mul_inv_rev]
  have hn : (j : ℚ)+1 ≠ 0 := by positivity
  field_simp

private theorem coeff_z {f : Series} (n : ℕ) :
    PowerSeries.coeff (n+1) (PowerSeries.X * f) = PowerSeries.coeff n f := by
  simpa [mul_comm] using (PowerSeries.coeff_mul_X_pow f n 1)

private theorem coeff_z_zero (f : Series) :
    PowerSeries.coeff 0 (PowerSeries.X * f) = 0 := by
  simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]

theorem cosine_ode :
    2 * PowerSeries.derivative RPoly cosineHalf = -(PowerSeries.C Polynomial.X * sineHalf) := by
  ext1 n
  rw [two_mul, map_add, map_neg, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_derivative, cosineHalf, sineHalf]
  simp only [PowerSeries.coeff_mk, pow_succ]
  have h := part_next (2*n+1)
  rw [show 2*(n+1) = (2*n+1)+1 by omega]
  push_cast at h
  linear_combination -((-1 : RPoly)^n) * h

theorem sine_ode :
    sineHalf + 2 * (PowerSeries.X * PowerSeries.derivative RPoly sineHalf) =
      PowerSeries.C Polynomial.X * cosineHalf := by
  ext1 n
  rw [map_add, two_mul, map_add, PowerSeries.coeff_C_mul]
  cases n with
  | zero =>
    rw [coeff_z_zero, cosineHalf, sineHalf]
    simp [part, Polynomial.X]
  | succ n =>
    rw [coeff_z, PowerSeries.coeff_derivative, cosineHalf, sineHalf]
    simp only [PowerSeries.coeff_mk]
    have h := part_next (2*(n+1))
    push_cast at h
    linear_combination ((-1 : RPoly)^(n+1)) * h

theorem half_pythagoras :
    cosineHalf^2 + PowerSeries.X * sineHalf^2 = 1 := by
  let F : Series := cosineHalf^2 + PowerSeries.X * sineHalf^2
  have hd : PowerSeries.derivative RPoly F = 0 := by
    dsimp only [F]
    simp only [pow_two, map_add, Derivation.leibniz, PowerSeries.derivative_X,
      smul_eq_mul, mul_one]
    linear_combination cosineHalf * cosine_ode + sineHalf * sine_ode
  change F = 1
  ext1 n
  cases n with
  | zero =>
    simp [F, PowerSeries.coeff_zero_eq_constantCoeff_apply, cosineHalf, PowerSeries.constantCoeff_mk,
      part]
  | succ n =>
    have h := congrArg (PowerSeries.coeff n) hd
    rw [PowerSeries.coeff_derivative, map_zero] at h
    have hpos : (n : RPoly)+1 ≠ 0 := by
      exact_mod_cast Nat.succ_ne_zero n
    simpa [Or.resolve_right (mul_eq_zero.mp h) hpos] 

end AlternatingBlocks

namespace AlternatingBlocks
open Polynomial

noncomputable def evenPoly : ℕ → ℚ[X]
  | 0 => 1
  | n+1 => runPoly 2 (List.replicate n 2)

/-- The companion count has one final singleton after its pairs. -/
noncomputable def oddPoly : ℕ → ℚ[X]
  | 0 => weight 1
  | n+1 => runPoly 2 (List.replicate n 2 ++ [1])

noncomputable def downPoly : ℕ → ℚ[X]
  | 0 => 1
  | n+1 => runPoly 1 (List.replicate n 2 ++ [1])

private theorem shift_sum (w n : ℕ) (S : ℕ → ℚ[X]) :
    (∑ k ∈ Finset.range (n+1+1), (-1 : ℚ[X])^k * weight (w+2*k) * S (n+1-k)) =
    weight w * S (n+1) -
      ∑ k ∈ Finset.range (n+1), (-1 : ℚ[X])^k * weight (w+2+2*k) * S (n-k) := by
  rw [Finset.sum_range_succ']
  simp only [pow_zero, one_mul, Nat.mul_zero, Nat.add_zero, Nat.sub_zero,
    Nat.succ_sub_succ_eq_sub, pow_succ, mul_neg_one, neg_mul]
  simp_rw [show ∀ k : ℕ, w+2*(k+1) = w+2+2*k by intro k; omega]
  rw [Finset.sum_neg_distrib]
  ring

theorem pairs_convolution (w n : ℕ) :
    runPoly w (List.replicate n 2) =
      ∑ k ∈ Finset.range (n+1), (-1 : ℚ[X])^k * weight (w+2*k) * evenPoly (n-k) := by
  induction n generalizing w with
  | zero => simp [runPoly, evenPoly]
  | succ n ih =>
    rw [List.replicate_succ, runPoly, shift_sum, ih (w+2)]
    rfl

theorem pairs_singleton_convolution (w n : ℕ) :
    runPoly w (List.replicate n 2 ++ [1]) =
      (∑ k ∈ Finset.range (n+1), (-1 : ℚ[X])^k * weight (w+2*k) * oddPoly (n-k)) -
      (-1 : ℚ[X])^n * weight (w+2*n+1) := by
  induction n generalizing w with
  | zero => simp [runPoly, oddPoly]
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, runPoly, shift_sum, ih (w+2)]
    change weight w * oddPoly (n+1) - (_ - _) = _
    rw [show w+2*(n+1)+1 = (w+2)+2*n+1 by omega, pow_succ]
    ring

end AlternatingBlocks

namespace AlternatingBlocks
open Polynomial

noncomputable def kernel : Series := PowerSeries.mk fun n =>
  if n = 0 then 1 else (-1 : RPoly)^n * weight (2*n)
noncomputable def oddKernel : Series := PowerSeries.mk fun n =>
  (-1 : RPoly)^n * weight (2*n+1)

theorem series_coeff_mul (F G : Series) (n : ℕ) :
    PowerSeries.coeff n (F*G) = ∑ k ∈ Finset.range (n+1),
      PowerSeries.coeff k F * PowerSeries.coeff (n-k) G := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i F * PowerSeries.coeff j G)]

theorem kernel_convolve (S : ℕ → RPoly) (n : ℕ) :
    PowerSeries.coeff (n+1) (kernel * PowerSeries.mk S) =
      S (n+1) - ∑ k ∈ Finset.range (n+1), (-1:RPoly)^k * weight (2+2*k) * S (n-k) := by
  rw [series_coeff_mul, Finset.sum_range_succ']
  simp only [kernel, PowerSeries.coeff_mk, Nat.succ_ne_zero, if_false, if_true,
    one_mul, Nat.sub_zero, Nat.succ_sub_succ_eq_sub, pow_succ, mul_neg_one, neg_mul]
  simp_rw [show ∀ k : ℕ, 2*(k+1) = 2+2*k by intro k; omega]
  rw [Finset.sum_neg_distrib]
  ring

theorem kernel_even : kernel * PowerSeries.mk evenPoly = 1 := by
  ext1 n
  cases n with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, kernel, evenPoly]
  | succ n =>
    rw [kernel_convolve, evenPoly, pairs_convolution]
    simp

theorem kernel_odd : kernel * PowerSeries.mk oddPoly = oddKernel := by
  ext1 n
  cases n with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, kernel, oddPoly, oddKernel]
  | succ n =>
    rw [kernel_convolve, oddPoly, pairs_singleton_convolution]
    simp only [oddKernel, PowerSeries.coeff_mk, pow_succ]
    rw [show 2*(n+1)+1 = 2+2*n+1 by omega]
    ring

theorem down_series : PowerSeries.mk downPoly = kernel +
    PowerSeries.X * (oddKernel * PowerSeries.mk oddPoly) := by
  ext1 n
  cases n with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, downPoly, kernel]
  | succ n =>
    have hz (f : Series) : PowerSeries.coeff (n+1) (PowerSeries.X * f) =
        PowerSeries.coeff n f := by simpa [mul_comm] using PowerSeries.coeff_mul_X_pow f n 1
    rw [map_add, hz, series_coeff_mul]
    simp only [kernel, oddKernel, PowerSeries.coeff_mk, Nat.succ_ne_zero, if_false,
      downPoly, pairs_singleton_convolution, pow_succ]
    simp_rw [show ∀ k : ℕ, 1+2*k = 2*k+1 by intro k; omega]
    rw [show 2*(n+1) = 2*n+1+1 by omega]
    ring

theorem kernel_trig : kernel = cosineHalf + PowerSeries.X * sineHalf := by
  ext1 n
  cases n with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, kernel, cosineHalf, part]
  | succ n =>
    rw [map_add, show PowerSeries.coeff (n+1) (PowerSeries.X * sineHalf) =
        PowerSeries.coeff n sineHalf by simpa [mul_comm] using PowerSeries.coeff_mul_X_pow sineHalf n 1]
    simp only [kernel, cosineHalf, sineHalf, PowerSeries.coeff_mk, Nat.succ_ne_zero,
      if_false, weight, pow_succ]
    rw [show 2*(n+1)-1 = 2*n+1 by omega]
    ring

theorem oddKernel_trig : oddKernel = sineHalf - cosineHalf := by
  ext1 n
  simp [oddKernel, sineHalf, cosineHalf, weight, mul_sub]

theorem down_even_series :
    PowerSeries.mk downPoly = PowerSeries.mk evenPoly + PowerSeries.X * PowerSeries.mk evenPoly := by
  have h : kernel^2 + PowerSeries.X*oddKernel^2 = 1+PowerSeries.X := by
    rw [kernel_trig, oddKernel_trig]
    linear_combination (1+PowerSeries.X : Series) * half_pythagoras
  have he : PowerSeries.mk downPoly * kernel = 1+PowerSeries.X := by
    rw [down_series, ← h]
    linear_combination PowerSeries.X * oddKernel * kernel_odd
  calc
    _ = (PowerSeries.mk downPoly * kernel) * PowerSeries.mk evenPoly := by
      rw [mul_assoc, kernel_even, mul_one]
    _ = _ := by rw [he]; ring

end AlternatingBlocks

namespace AlternatingBlocks
open Polynomial

/-- Differentiate in the polynomial variable on each even-length coefficient. -/
noncomputable def dx (f : Series) : Series := PowerSeries.mk fun n =>
  Polynomial.derivative (PowerSeries.coeff n f)

theorem dx_add (f g : Series) : dx (f+g) = dx f + dx g := by
  ext1 n
  simp [dx]

theorem dx_mul (f g : Series) : dx (f*g) = dx f * g + f * dx g := by
  ext1 n
  simp only [dx, PowerSeries.coeff_mk, map_add, series_coeff_mul, map_sum,
    Polynomial.derivative_mul, Finset.sum_add_distrib]

theorem dx_one : dx 1 = 0 := by
  ext1 n
  cases n <;> simp [dx, PowerSeries.coeff_one]

theorem dx_z : dx PowerSeries.X = 0 := by
  ext1 n
  simp [dx, PowerSeries.coeff_X]
  split <;> simp

theorem part_derivative (n : ℕ) : Polynomial.derivative (part (n+1)) = part n := by
  simp only [part, Polynomial.derivative_monomial, Nat.add_sub_cancel]
  congr 1
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  have hn : (n:ℚ)+1 ≠ 0 := by positivity
  field_simp

private theorem dx_signed (n j : ℕ) :
    Polynomial.derivative ((-1:RPoly)^n * part (j+1)) = (-1:RPoly)^n * part j := by
  have hc : (-1:RPoly)^n = Polynomial.C ((-1:ℚ)^n) := by simp
  rw [hc, Polynomial.derivative_C_mul, part_derivative]

theorem cosine_dx : dx cosineHalf = -(PowerSeries.X * sineHalf) := by
  ext1 n
  cases n with
  | zero => simp [dx, cosineHalf, sineHalf, PowerSeries.coeff_zero_eq_constantCoeff_apply, part]
  | succ n =>
    have hz : PowerSeries.coeff (n+1) (PowerSeries.X * sineHalf) = PowerSeries.coeff n sineHalf := by
      simpa [mul_comm] using PowerSeries.coeff_mul_X_pow sineHalf n 1
    rw [map_neg, hz]
    simp only [dx, cosineHalf, PowerSeries.coeff_mk, sineHalf]
    rw [show 2*(n+1) = (2*n+1)+1 by omega, dx_signed]
    ring

theorem sine_dx : dx sineHalf = cosineHalf := by
  ext1 n
  simp only [dx, sineHalf, cosineHalf, PowerSeries.coeff_mk]
  exact dx_signed n (2*n)

noncomputable def transport (f : Series) : Series :=
  (1+PowerSeries.X) * (2*PowerSeries.X) * PowerSeries.derivative RPoly f +
  (1 - PowerSeries.C Polynomial.X * (1+PowerSeries.X)) * dx f

theorem transport_mul (f g : Series) :
    transport (f*g) = transport f * g + f * transport g := by
  simp only [transport, Derivation.leibniz, smul_eq_mul, dx_mul]
  ring

theorem transport_one : transport 1 = 0 := by simp [transport, dx_one]

theorem transport_kernel : transport kernel = PowerSeries.X * kernel := by
  rw [kernel_trig]
  simp only [transport, map_add, Derivation.leibniz, smul_eq_mul, PowerSeries.derivative_X,
    dx_add, dx_mul, dx_z, zero_mul, zero_add, sine_dx, cosine_dx]
  linear_combination (PowerSeries.X * (1+PowerSeries.X) : Series) * cosine_ode +
    (PowerSeries.X * (1+PowerSeries.X) : Series) * sine_ode

theorem transport_even :
    transport (PowerSeries.mk evenPoly) = -(PowerSeries.X * PowerSeries.mk evenPoly) := by
  have h := congrArg transport kernel_even
  rw [transport_mul, transport_kernel, transport_one] at h
  have h' := congrArg (· * PowerSeries.mk evenPoly) h
  calc
    _ = (kernel * PowerSeries.mk evenPoly) * transport (PowerSeries.mk evenPoly) := by
      rw [kernel_even,one_mul]
    _ = _ := by linear_combination h' - (PowerSeries.X * PowerSeries.mk evenPoly) * kernel_even

end AlternatingBlocks

namespace AlternatingBlocks
open Polynomial

private theorem z_succ (f : Series) (n : ℕ) :
    PowerSeries.coeff (n+1) (PowerSeries.X * f) = PowerSeries.coeff n f := by
  simpa [mul_comm] using PowerSeries.coeff_mul_X_pow f n 1

private theorem coeff_zDeriv (f : Series) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X * PowerSeries.derivative RPoly f) =
      PowerSeries.coeff n f * n := by
  cases n with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  | succ n => rw [z_succ,PowerSeries.coeff_derivative,Nat.cast_succ]

theorem row_recurrence (n : ℕ) :
    (2*((n:RPoly)+1))*evenPoly (n+1) +
       (1-Polynomial.X)*Polynomial.derivative (evenPoly (n+1)) +
       (2*(n:RPoly)+1)*evenPoly n - Polynomial.X*Polynomial.derivative (evenPoly n) = 0 := by
  let F : Series := PowerSeries.mk evenPoly
  let Z : Series := PowerSeries.X
  let T : Series := PowerSeries.C Polynomial.X
  let J := Z * PowerSeries.derivative RPoly F
  have h := transport_even
  have ht : transport F = (J+J) + Z*(J+J) + dx F - T*dx F - Z*(T*dx F) := by
    dsimp only [transport,J,Z,T]
    ring
  change transport F = -(Z*F) at h
  rw [ht] at h
  have hc := congrArg (PowerSeries.coeff (n+1)) h
  simp only [J, Z, T, map_sub, map_add, map_neg, z_succ, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_derivative, coeff_zDeriv, dx, F, PowerSeries.coeff_mk] at hc
  push_cast at hc
  linear_combination hc

noncomputable def entry (n j : ℕ) : ℚ := (evenPoly n).coeff j

theorem entry_recurrence (n j : ℕ) :
    (2*((n:ℚ)+1)-j)*entry (n+1) j + ((j:ℚ)+1)*entry (n+1) (j+1) +
    (2*(n:ℚ)+1-j)*entry n j = 0 := by
  have ht : Polynomial.C (2:ℚ) = (2:RPoly) := by
    rw [show (2:ℚ) = 1+1 by norm_num, map_add, map_one]; ring
  have he (N : ℕ) : (2*((N:RPoly)+1)) = Polynomial.C (2*((N:ℚ)+1)) := by simp [ht]
  have ho (N : ℕ) : (2*(N:RPoly)+1) = Polynomial.C (2*(N:ℚ)+1) := by simp [ht]
  have h := row_recurrence n
  rw [he, ho, sub_mul, one_mul] at h
  have hc := congrArg (fun p : RPoly => p.coeff j) h
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_zero, coeff_derivative] at hc
  cases j with
  | zero =>
    simp [entry,coeff_X_mul] at hc ⊢
    linarith
  | succ j =>
    simp only [coeff_X_mul,coeff_derivative] at hc
    dsimp only [entry]
    push_cast at hc ⊢
    linear_combination hc

end AlternatingBlocks

namespace AlternatingBlocks
open OMA.S_oeis_a129817

theorem reverse_exact (n : ℕ) :
    (b (2*(n+1)) : ℚ) = moment (evenPoly (n+1)) := by
  rw [← reverse_root_run n]
  have hn : 2*(n+1) = ([] ++ 2::List.replicate n 2).sum := by
    simp [List.sum_replicate, smul_eq_mul]; omega
  have h := runCount_poly [] 2 (List.replicate n 2) _ hn (by simp)
  simpa only [List.map_nil, List.prod_nil, one_mul, evenPoly] using h

theorem alternating_exact (n : ℕ) :
    (a (2*(n+1)) : ℚ) = moment (downPoly (n+1)) := by
  rw [← alternating_root_run n]
  have hn : 2*(n+1) = ([] ++ 1::(List.replicate n 2 ++ [1])).sum := by
    simp [List.sum_replicate, smul_eq_mul]; omega
  have h := runCount_poly [] 1 (List.replicate n 2 ++ [1]) _ hn (by
    intro k hk
    simp at hk
    rcases hk with rfl | h | rfl <;> omega)
  simpa only [List.map_nil, List.prod_nil, one_mul, downPoly] using h

end AlternatingBlocks

namespace AlternatingBlocks
open Polynomial

theorem weight_top {w : ℕ} (hw : 0 < w) :
    (weight w).natDegree ≤ w ∧ (weight w).coeff w = reciprocalFact w := by
  constructor
  · apply (natDegree_sub_le _ _).trans
    exact max_le (natDegree_monomial_le ..) (le_trans (natDegree_monomial_le ..) (by omega))
  · simp [weight, part, reciprocalFact, coeff_monomial, show w-1 ≠ w by omega,
      show w ≠ w-1 by omega]

theorem runPoly_top {w : ℕ} (hw : 0 < w) (ws : List ℕ) (hp : ∀ v ∈ ws, 0 < v) :
    (runPoly w ws).natDegree ≤ w+ws.sum ∧
      (runPoly w ws).coeff (w+ws.sum) = scalarRuns w ws := by
  induction ws generalizing w with
  | nil => simpa [runPoly,scalarRuns] using weight_top hw
  | cons v vs ih =>
    have hv := hp v (by simp)
    have ht : ∀ j ∈ vs, 0 < j := fun j hj => hp j (by simp [hj])
    obtain ⟨h₁,h₂⟩ := ih hv ht
    obtain ⟨h₃,h₄⟩ := ih (show 0 < w+v by omega) ht
    obtain ⟨hw₁,hw₂⟩ := weight_top hw
    simp only [runPoly,scalarRuns,List.sum_cons]
    constructor
    · apply (natDegree_sub_le _ _).trans
      exact max_le ((natDegree_mul_le ..).trans (Nat.add_le_add hw₁ h₁)) (by omega)
    · rw [coeff_sub, coeff_mul_add_eq_of_natDegree_le hw₁ h₁, hw₂,h₂, ← Nat.add_assoc,h₄]

theorem evenPoly_top (n : ℕ) :
    (evenPoly n).natDegree ≤ 2*n ∧ (evenPoly n).coeff (2*n) = secantCoeff n := by
  cases n with
  | zero => simp [evenPoly,secantCoeff]
  | succ n =>
    have h := runPoly_top (show 0 < 2 by decide) (List.replicate n 2) (by simp)
    rw [show 2*(n+1) = 2+(List.replicate n 2).sum by simp [List.sum_replicate,smul_eq_mul]; omega]
    exact h

end AlternatingBlocks

namespace AlternatingBlocks
open Polynomial OMA.S_oeis_a129817

noncomputable def profile (n : ℕ) : ℚ[X] :=
  ∑ k ∈ Finset.range (2*n+1), monomial k (((2*n-k).factorial : ℚ) * entry n (2*n-k))

theorem profile_coeff (n k : ℕ) :
    (profile n).coeff k = if k ≤ 2*n then (((2*n-k).factorial : ℚ) * entry n (2*n-k)) else 0 := by
  simp [profile,finset_sum_coeff,coeff_monomial,Finset.sum_ite_eq',Nat.lt_succ_iff]

theorem profile_at_zero (n : ℕ) :
    (profile (n+1)).eval 0 = (E (2*(n+1)) : ℚ) := by
  rw [← coeff_zero_eq_eval_zero, profile_coeff, if_pos (Nat.zero_le _), Nat.sub_zero, entry,
    (evenPoly_top _).2,euler_secant_succ]

theorem profile_at_one (n : ℕ) :
    (profile (n+1)).eval 1 = (b (2*(n+1)) : ℚ) := by
  rw [reverse_exact, profile, eval_finset_sum]
  simp only [eval_monomial,one_pow,mul_one]
  have hr := Finset.sum_range_reflect
    (fun i => (i.factorial : ℚ)*entry (n+1) i) (2*(n+1)+1)
  simp only [Nat.add_sub_cancel] at hr
  rw [hr]
  change _ = (evenPoly (n+1)).sum (fun j c => c*(j.factorial:ℚ))
  rw [Polynomial.sum_over_range' _ (by simp) (2*(n+1)+1) (by have := (evenPoly_top (n+1)).1; omega)]
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

private theorem constant_pair (n w : ℕ) (hw : 2 ≤ w) :
    (runPoly w (List.replicate n 2)).coeff 0 = 0 := by
  have hweight (w : ℕ) (hw : 2 ≤ w) : (weight w).coeff 0 = 0 := by
    simp [weight,part,coeff_monomial,show w ≠ 0 by omega, show w-1 ≠ 0 by omega]
  induction n generalizing w with
  | zero => exact hweight w hw
  | succ n ih => rw [List.replicate_succ,runPoly,coeff_sub,mul_coeff_zero,hweight w hw, ih (w+2) (by omega)]; ring

theorem entry_constant (n : ℕ) : entry (n+1) 0 = 0 := constant_pair n 2 le_rfl

theorem profile_initial : profile 0 = 1 := by
  simp [profile, entry, evenPoly]

private theorem coeff_times_euler (p : ℚ[X]) (k : ℕ) :
    (X * (p + X * derivative p)).coeff k = (k:ℚ)*p.coeff (k-1) := by
  cases k with
  | zero => simp
  | succ k =>
    rw [coeff_X_mul, coeff_add]
    cases k <;> simp [coeff_X_mul,coeff_derivative] <;> ring

/-- The fixed-point interpolation satisfies a first-order ODE involving just the previous row. -/
theorem profile_ode (n : ℕ) :
    derivative (profile (n+1)) + profile (n+1) =
      -(X * (profile n + X * derivative (profile n))) := by
  ext k
  rw [coeff_add,coeff_derivative,coeff_neg,coeff_times_euler]
  by_cases hk : k < 2*(n+1)
  · let j := 2*(n+1)-k-1
    have hl : j+k+1 = 2*(n+1) := by dsimp [j]; omega
    have heq := congrArg (Nat.cast : ℕ → ℚ) hl
    push_cast at heq
    have hrec := entry_recurrence n j
    have h₁ : (2*((n:ℚ)+1)-j) = k+1 := by linarith
    have h₂ : (2*(n:ℚ)+1-j) = k := by linarith
    rw [h₁,h₂] at hrec
    have hprev : (k:ℚ)*(profile n).coeff (k-1) =
        (k:ℚ)*((j.factorial:ℚ)*entry n j) := by
      cases k with
      | zero => simp
      | succ k =>
        rw [profile_coeff, if_pos (by omega), show 2*n-(k+1-1) = j by omega]
    rw [hprev,profile_coeff,profile_coeff,if_pos (by omega),if_pos (by omega),
      show 2*(n+1)-(k+1) = j by omega, show 2*(n+1)-k = j+1 by omega, Nat.factorial_succ]
    push_cast
    linear_combination (j.factorial : ℚ)*hrec
  · rw [profile_coeff,if_neg (by omega),profile_coeff]
    have hp : (profile n).coeff (k-1) = 0 := by rw [profile_coeff, if_neg (by omega)]
    rw [hp]
    split_ifs with h
    · rw [show 2*(n+1)-k = 0 by omega, entry_constant]
      ring
    · ring

end AlternatingBlocks

namespace AlternatingBlocks
open Polynomial OMA.S_oeis_a129817
open MeasureTheory

noncomputable def Bvalue (n : ℕ) (x : ℝ) : ℝ := aeval x (profile n)

theorem B_zero (n : ℕ) : Bvalue (n+1) 0 = (E (2*(n+1)) : ℝ) := by
  rw [Bvalue, ← coeff_zero_eq_aeval_zero',coeff_zero_eq_eval_zero,profile_at_zero]
  simp

theorem B_one (n : ℕ) : Bvalue (n+1) 1 = (b (2*(n+1)) : ℝ) := by
  have h := congrArg (Rat.cast : ℚ → ℝ) (profile_at_one n)
  have he : aeval (1:ℝ) (profile (n+1)) = algebraMap ℚ ℝ ((profile (n+1)).eval 1) := by
    simpa using (Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval (A := ℝ) (1:ℚ) (profile (n+1)))
  rw [Bvalue,he,profile_at_one]; simp

theorem B_cont (n : ℕ) : Continuous (Bvalue n) :=
  continuous_iff_continuousAt.mpr (fun x => ((profile n).hasDerivAt_aeval x).continuousAt)

noncomputable def transfer (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  -x^2*f x + ∫ t in (0:ℝ)..x, Real.exp (t-x)*(t+t^2)*f t

theorem B_step (n : ℕ) (x : ℝ) :
    Bvalue (n+1) x = Real.exp (-x) * (E (2*(n+1)) : ℝ) + transfer (Bvalue n) x := by
  let G := fun t : ℝ => Real.exp (t-x) * (Bvalue (n+1) t + t^2 * Bvalue n t)
  let H := fun t : ℝ => Real.exp (t-x) * (t+t^2) * Bvalue n t
  have hder (t : ℝ) : HasDerivAt G (H t) t := by
    have h₁ := (profile (n+1)).hasDerivAt_aeval t
    have h₀ := (profile n).hasDerivAt_aeval t
    have hsq := (hasDerivAt_id t).pow 2
    have hexp := ((hasDerivAt_id t).sub_const x).exp
    have h := hexp.mul (h₁.add (hsq.mul h₀))
    have he := congrArg (aeval t) (profile_ode n)
    simp only [map_add,map_neg,map_mul,aeval_X] at he
    convert! h using 1
    dsimp [H,Bvalue]
    linear_combination -(Real.exp (t-x))*he
  have hint : IntervalIntegrable H volume 0 x := by
    apply Continuous.intervalIntegrable
    dsimp [H]
    exact (by fun_prop : Continuous (fun t : ℝ => Real.exp (t-x)*(t+t^2))).mul (B_cont n)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := x) (fun t _ => hder t) hint
  dsimp [G,H] at h
  simp only [sub_self,Real.exp_zero,one_mul,zero_pow (by decide : 2 ≠ 0), zero_mul,
    add_zero,zero_sub,B_zero] at h
  dsimp [transfer]
  linarith

end AlternatingBlocks

namespace AlternatingBlocks
open MeasureTheory Set OMA.S_oeis_a129817
open scoped Interval

noncomputable def decay (x : ℝ) := Real.exp (-x)

theorem decay_cont : Continuous decay := by unfold decay; fun_prop

private theorem transfer_integrable {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    IntervalIntegrable (fun t => Real.exp (t-x)*(t+t^2)*f t) volume 0 x := by
  apply Continuous.intervalIntegrable
  fun_prop

theorem transfer_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (x : ℝ) :
    transfer (fun t => f t + g t) x = transfer f x + transfer g x := by
  simp only [transfer]
  simp_rw [show ∀ t : ℝ, Real.exp (t-x)*(t+t^2)*(f t+g t) =
    Real.exp (t-x)*(t+t^2)*f t+Real.exp (t-x)*(t+t^2)*g t by intro t; ring]
  rw [intervalIntegral.integral_add (transfer_integrable hf x) (transfer_integrable hg x)]
  ring

theorem transfer_const_mul (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    transfer (fun t => c*f t) x = c*transfer f x := by
  unfold transfer
  have eq (t : ℝ) : Real.exp (t-x)*(t+t^2)*(c*f t) =
      c*(Real.exp (t-x)*(t+t^2)*f t) := by ring
  simp_rw [eq]
  rw [intervalIntegral.integral_const_mul]; ring

theorem transfer_bound {f : ℝ → ℝ} {M : ℝ} (hm : 0 ≤ M)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, |f t| ≤ M) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |transfer f x| ≤ 3*M := by
  obtain ⟨hx0,hx1⟩ := hx
  let h := fun t : ℝ => Real.exp (t-x)*(t+t^2)*f t
  have hh (t : ℝ) (ht : t ∈ Ι (0:ℝ) x) : ‖h t‖ ≤ 2*M := by
    rw [uIoc_of_le hx0] at ht
    obtain ⟨ht0,htx⟩ := ht
    have ht1 : t ≤ 1 := htx.trans hx1
    have he : Real.exp (t-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    dsimp [h]
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (show 0 ≤ t+t^2 by positivity)]
    have hs : t+t^2 ≤ 2 := by nlinarith [mul_nonneg ht0.le (sub_nonneg.mpr ht1)]
    have h₂ := mul_le_mul he hs (by positivity) (by norm_num : (0:ℝ) ≤ 1)
    exact mul_le_mul (by simpa using h₂) (hb t ⟨ht0.le,ht1⟩) (abs_nonneg _) (by norm_num)
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hh
  simp only [Real.norm_eq_abs, sub_zero, abs_of_nonneg hx0] at hint
  have hsq : x^2 ≤ 1 := by nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hx1)]
  have hxmul : |-x^2*f x| ≤ M := by
    rw [abs_mul,abs_neg,abs_of_nonneg (sq_nonneg _)]
    simpa using mul_le_mul hsq (hb x ⟨hx0,hx1⟩) (abs_nonneg _) zero_le_one
  calc
    _ ≤ |-x^2*f x| + |∫ t in (0:ℝ)..x, h t| := abs_add_le _ _
    _ ≤ _ := by nlinarith [mul_nonneg hm (sub_nonneg.mpr hx1)]

theorem transfer_decay (x : ℝ) :
    transfer decay x = decay x * (x^3/3-x^2/2) := by
  have hv (t : ℝ) : Real.exp (t-x)*(t+t^2)*decay t = decay x*(t+t^2) := by
    unfold decay
    rw [mul_right_comm,←Real.exp_add,show t-x+-t = -x by ring]
  unfold transfer
  simp_rw [hv]
  rw [intervalIntegral.integral_const_mul]
  have hder (t : ℝ) : HasDerivAt (fun y : ℝ => y^3/3+y^2/2) (t+t^2) t := by
    convert! (((hasDerivAt_id t).pow 3).div_const 3).add (((hasDerivAt_id t).pow 2).div_const 2) using 1
    dsimp; ring
  have hc : Continuous (fun t : ℝ => t+t^2) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t) (hc.intervalIntegrable 0 x)]
  ring

theorem transfer_decay_bound (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    |transfer decay x| ≤ 1/6 := by
  obtain ⟨h0,h1⟩ := hx
  rw [transfer_decay,abs_mul,abs_of_nonneg (show 0 ≤ decay x from (Real.exp_pos _).le)]
  have he : decay x ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hn : x^3/3-x^2/2 ≤ 0 := by nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr h1)]
  rw [abs_of_nonpos hn]
  have hpoly : -(x^3/3-x^2/2) ≤ 1/6 := by
    nlinarith [mul_nonneg (sq_nonneg (1-x)) (show 0 ≤ 1+2*x by linarith)]
  simpa using mul_le_mul he hpoly (neg_nonneg.mpr hn) zero_le_one

end AlternatingBlocks

namespace AlternatingBlocks
open Set OMA.S_oeis_a129817

private theorem decay_bound {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : |decay x| ≤ 1 := by
  rw [decay,abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx.1)

private theorem B_step_mass (n : ℕ) (x : ℝ) :
    Bvalue (n+1) x = mass (n+1)*decay x + transfer (Bvalue n) x := by
  rw [B_step]; dsimp [mass, decay]; ring

theorem B_uniform (n : ℕ) : ∀ x ∈ Icc (0:ℝ) 1, |Bvalue n x| ≤ 4*mass n := by
  induction n with
  | zero => intro x _; simp [Bvalue,profile_initial,mass_zero]
  | succ n ih =>
    intro x hx
    rw [B_step_mass]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_pos (mass_pos _)]
    have hd := mul_le_mul_of_nonneg_left (decay_bound hx) (mass_pos (n+1)).le
    cases n with
    | zero =>
      have h := transfer_bound (M := 1) (by norm_num) (f := Bvalue 0)
        (fun t _ => by simp [Bvalue,profile_initial]) hx
      rw [mass_one] at hd ⊢
      linarith
    | succ k =>
      have h := transfer_bound (mul_nonneg (by norm_num) (mass_pos (k+1)).le) ih hx
      have g := growth_lower (k+1) (by omega)
      push_cast at g
      have g' : 4 ≤ growth (k+1) := by nlinarith [sq_nonneg (k:ℝ),Nat.cast_nonneg (α := ℝ) k]
      have m := mul_le_mul_of_nonneg_right g' (mass_pos (k+1)).le
      rw [← mass_step] at m
      linarith

noncomputable def firstError (n : ℕ) (x : ℝ) := Bvalue (n+1) x - mass (n+1)*decay x
noncomputable def secondError (n : ℕ) (x : ℝ) :=
  firstError (n+1) x - mass (n+1)*transfer decay x

theorem first_cont (n : ℕ) : Continuous (firstError n) :=
  (B_cont _).sub (continuous_const.mul decay_cont)

theorem decay_transfer_cont : Continuous (transfer decay) := by
  have h : transfer decay = fun x => decay x*(x^3/3-x^2/2) := funext transfer_decay
  rw [h]; exact decay_cont.mul (by fun_prop)

theorem second_cont (n : ℕ) : Continuous (secondError n) :=
  (first_cont _).sub (continuous_const.mul decay_transfer_cont)

theorem first_transfer (n : ℕ) (x : ℝ) : firstError n x = transfer (Bvalue n) x := by
  rw [firstError,B_step_mass]; ring

theorem second_transfer (n : ℕ) (x : ℝ) : secondError n x = transfer (firstError n) x := by
  have h : Bvalue (n+1) = fun t => mass (n+1)*decay t + firstError n t := by
    funext t; dsimp [firstError]; ring
  rw [secondError,first_transfer,h,transfer_add (f := fun t => mass (n+1)*decay t) (continuous_const.mul decay_cont) (first_cont n),
    transfer_const_mul]
  ring

private theorem first_bound (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |firstError n x| ≤ 12*mass n := by
  rw [first_transfer]
  have hm := (mass_pos n).le
  exact (transfer_bound (by positivity : 0 ≤ 4*mass n) (B_uniform n) hx).trans_eq (by ring)

private theorem second_crude (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |secondError n x| ≤ 36*mass n := by
  rw [second_transfer]
  have hm := (mass_pos n).le
  exact (transfer_bound (by positivity : 0 ≤ 12*mass n) (fun _ => first_bound n) hx).trans_eq (by ring)

theorem second_sharp (n : ℕ) (hn : 25 ≤ n) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |secondError (n+1) x| ≤ (2/3)*mass (n+1) := by
  have h : firstError (n+1) = fun t => mass (n+1)*transfer decay t + secondError n t := by
    funext t; dsimp [secondError]; ring
  rw [second_transfer,h,transfer_add (f := fun t => mass (n+1)*transfer decay t) (continuous_const.mul decay_transfer_cont) (second_cont n),
    transfer_const_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos (mass_pos _)]
  have hm := (mass_pos n).le
  have h₁ := transfer_bound (by norm_num : (0:ℝ) ≤ 1/6) (fun t ht => transfer_decay_bound t ht) hx
  have h₂ := transfer_bound (by positivity : 0 ≤ 36*mass n) (fun _ => second_crude n) hx
  have h₃ := mul_le_mul_of_nonneg_left h₁ (mass_pos (n+1)).le
  have hn' : (25:ℝ) ≤ n := by exact_mod_cast hn
  have hg := growth_lower n (by omega)
  have h₄ := mul_le_mul_of_nonneg_right (show 648 ≤ growth n by
    nlinarith [sq_nonneg ((n:ℝ)-25)]) hm
  rw [← mass_step] at h₄
  linarith

end AlternatingBlocks

namespace AlternatingBlocks

noncomputable def u (n : ℕ) : ℝ := 1/growth n

theorem u_pos (n : ℕ) : 0 < u n := one_div_pos.mpr (growth_pos n)

theorem u_mass (n : ℕ) : u n = mass n / mass (n+1) := by
  rw [mass_step,u]
  field_simp [(mass_pos n).ne']

theorem u_upper (n : ℕ) (hn : 1 ≤ n) : u n ≤ 1/((n:ℝ)+1)^2 :=
  one_div_le_one_div_of_le (by positivity) (growth_lower n hn)

theorem u_gap (n : ℕ) (hn : 50 ≤ n) : 1/(4*((n:ℝ)+1)^3) ≤ u n - u (n+1) := by
  let x : ℝ := (n:ℝ)+1
  have hx : 3 ≤ x := by
    have : (50:ℝ) ≤ n := by exact_mod_cast hn
    dsimp [x]; linarith
  have hpos : 0 < x := by linarith
  have h₀ : growth n ≤ 2*x^2 := growth_upper n
  have h₁ : growth (n+1) ≤ 2*(x+1)^2 := by simpa [x] using growth_upper (n+1)
  have h₂ : (x+1)^2 ≤ 2*x^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hx) hpos.le]
  have hprod : growth n * growth (n+1) ≤ (2*x^2)*(4*x^2) :=
    mul_le_mul h₀ (by linarith) (growth_pos _).le (by positivity)
  have hgap := growth_gap n hn
  change 2*x ≤ _ at hgap
  have hnum := mul_le_mul_of_nonneg_left hgap (show 0 ≤ 4*x^3 by positivity)
  change 1/(4*x^3) ≤ 1/growth n - 1/growth (n+1)
  rw [div_sub_div _ _ (growth_pos n).ne' (growth_pos (n+1)).ne']
  apply (div_le_div_iff₀ (by positivity) (mul_pos (growth_pos _) (growth_pos _))).mpr
  nlinarith only [hprod,hnum]

end AlternatingBlocks

namespace AlternatingBlocks
open OMA.S_oeis_a129817

theorem down_even_polys (n : ℕ) : downPoly (n+1) = evenPoly (n+1) + evenPoly n := by
  have h := congrArg (PowerSeries.coeff (n+1)) down_even_series
  rw [map_add, show PowerSeries.coeff (n+1) (PowerSeries.X * PowerSeries.mk evenPoly) =
    PowerSeries.coeff n (PowerSeries.mk evenPoly) by
      simpa [mul_comm] using PowerSeries.coeff_mul_X_pow (PowerSeries.mk evenPoly) n 1] at h
  simpa only [PowerSeries.coeff_mk] using h

theorem alternating_eq_reverse_sum (n : ℕ) :
    a (2*(n+2)) = b (2*(n+2)) + b (2*(n+1)) := by
  have h := congrArg moment (down_even_polys (n+1))
  rw [map_add, ← reverse_exact n, ← reverse_exact (n+1), ← alternating_exact (n+1)] at h
  exact_mod_cast h

end AlternatingBlocks

namespace AlternatingBlocks
open OMA.S_oeis_a129817

noncomputable def eb (n : ℕ) : ℝ := Real.exp 1 * b (2*n)
noncomputable def ea (n : ℕ) : ℝ := Real.exp 1 * a (2*n)

theorem eb_error (n : ℕ) (hn : 26 ≤ n) :
    |eb (n+2) - mass (n+2) + mass (n+1)/6| ≤ 2*mass n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have h := second_sharp k (by omega) (x := 1) (by constructor <;> norm_num)
  have h' := mul_le_mul_of_nonneg_left h (Real.exp_pos 1).le
  have he : Real.exp 1 * decay 1 = 1 := by
    rw [decay,←Real.exp_add]; norm_num
  have he' : Real.exp 1 * secondError (k+1) 1 =
      eb (k+1+2)-mass (k+1+2)+mass (k+1+1)/6 := by
    rw [secondError,firstError,B_one,transfer_decay,eb]
    linear_combination -(mass (k+1+2) - mass (k+1+1)/6)*he
  rw [←he',abs_mul,abs_of_pos (Real.exp_pos _)]
  apply h'.trans
  have h3 := mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le (mass_pos (k+1)).le
  linarith

theorem ea_error (n : ℕ) (hn : 27 ≤ n) :
    |ea (n+2) - mass (n+2) - (5/6)*mass (n+1)| ≤ 3*mass n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have h₁ := abs_le.mp (eb_error (k+1) (by omega))
  have h₂ := abs_le.mp (eb_error k (by omega))
  have h₃ : ea (k+1+2) = eb (k+1+2) + eb (k+1+1) := by
    rw [ea,alternating_eq_reverse_sum]; push_cast; dsimp [eb]; ring
  have g := growth_lower k (by omega)
  have hk : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have h₄ := mul_le_mul_of_nonneg_right (show 4 ≤ growth k by
    nlinarith [sq_nonneg ((k:ℝ)-1)]) (mass_pos k).le
  rw [← mass_step] at h₄
  rw [h₃,abs_le]
  constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2,(mass_pos (k+1)).le]

noncomputable def pb (n : ℕ) : ℝ := eb n / mass n
noncomputable def pa (n : ℕ) : ℝ := ea n / mass n

private theorem normalize_error (n : ℕ) {v t C : ℝ}
    (h : |v - mass (n+2) + t*mass (n+1)| ≤ C*mass n) :
    |v / mass (n+2) - 1 + t*u (n+1)| ≤ C*u n*u (n+1) := by
  simp only [u_mass]
  have hp := (mass_pos (n+2)).ne'
  have hq := (mass_pos (n+1)).ne'
  rw [show v/mass (n+2)-1+t*(mass (n+1)/mass (n+2)) =
      (v-mass (n+2)+t*mass (n+1))/mass (n+2) by field_simp,
    abs_div,abs_of_pos (mass_pos _), div_le_iff₀ (mass_pos _)]
  apply h.trans_eq
  field_simp [hp,hq]

theorem normalized_errors (n : ℕ) (hn : 27 ≤ n) :
    |pb (n+2)-1+u (n+1)/6| ≤ 2*u n*u (n+1) ∧
    |pa (n+2)-1-(5/6)*u (n+1)| ≤ 3*u n*u (n+1) := by
  constructor
  · simpa [pb,div_eq_mul_inv,mul_comm (6:ℝ)⁻¹] using
      normalize_error n (t := 1/6) (C := 2) (v := eb (n+2))
        (by simpa [div_eq_mul_inv,mul_comm (6:ℝ)⁻¹] using eb_error n (by omega))
  · simpa [pa,sub_eq_add_neg] using normalize_error n (t := -(5/6)) (C := 3) (v := ea (n+2))
        (by simpa [sub_eq_add_neg] using ea_error n hn)

end AlternatingBlocks

namespace AlternatingBlocks

theorem normalized_tail (n : ℕ) (hn : 158 ≤ n) :
    pb (n+2) < pb (n+3) ∧ pa (n+3) < pa (n+2) := by
  let H : ℝ := 1/((n:ℝ)+1)^2
  have hh : 0 ≤ H := by dsimp [H]; positivity
  have h₀ : u n ≤ H := u_upper n (by omega)
  have g₀ := u_gap n (by omega)
  have g₁ := u_gap (n+1) (by omega)
  push_cast at g₁
  have gpos : 0 < 1/(4*((n:ℝ)+1)^3) := by positivity
  have gpos' : 0 < 1/(4*((n:ℝ)+1+1)^3) := by positivity
  have h₁ : u (n+1) ≤ H := by linarith
  have h₂ : u (n+2) ≤ H := by linarith
  have p₀ := mul_le_mul h₀ h₁ (u_pos _).le hh
  have p₁ := mul_le_mul h₁ h₂ (u_pos _).le hh
  have hc : 6*(H*H) < 1/(24*((n:ℝ)+1+1)^3) := by
    dsimp [H]
    rw [show 6*(1/((n:ℝ)+1)^2*(1/((n:ℝ)+1)^2)) = 6/((n:ℝ)+1)^4 by
      field_simp [show (n:ℝ)+1 ≠ 0 by positivity] <;> ring]
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [←sub_pos]; push_cast; ring_nf; positivity
  obtain ⟨hb,ha⟩ := normalized_errors n (by omega)
  obtain ⟨hb',ha'⟩ := normalized_errors (n+1) (by omega)
  rw [abs_le] at hb ha hb' ha'
  have hg' : 6*(H*H) < (u (n+1)-u (n+2))/6 := by
    apply lt_of_lt_of_le hc
    convert (div_le_div_of_nonneg_right g₁ (by norm_num : (0:ℝ) ≤ 6)) using 1 <;>
      field_simp [show (n:ℝ)+1+1 ≠ 0 by positivity] <;> ring
  constructor
  · linarith [hb.2,hb'.1,mul_nonneg hh hh]
  · linarith [ha.1,ha'.2]

end AlternatingBlocks

namespace AlternatingScan

/-- Successive factorial-weighted coefficients of the polynomial for 2n+2 letters. -/
def fill (N j : ℕ) (carry : ℤ) : List ℤ → List ℤ
  | [] => [carry]
  | p :: ps => carry :: fill N (j+1)
      (-((N:ℤ)-j)*carry - ((N:ℤ)-1-j)*p) ps

def advance (n : ℕ) (previous : List ℤ) : List ℤ :=
  fill (2*(n+1)) 0 0 (previous ++ [0])

def row : ℕ → List ℤ
  | 0 => [1]
  | n+1 => advance n (row n)

/-- Compare both successive ratios while retaining the two adjacent reverse counts. -/
def increasing (e₀ previous b₀ e₁ b₁ : ℤ) : Bool :=
  decide (e₀ * (b₁+b₀) < e₁ * (b₀+previous) ∧ e₁ * b₀ < e₀ * b₁)

def scan : ℕ → ℕ → List ℤ → ℤ → Bool
  | 0, _, _, _ => true
  | steps+1, n, prev, bPrev =>
    let next := advance n prev
    let b := prev.sum
    increasing (prev.getLastD 0) bPrev b (next.getLastD 0) next.sum &&
      scan steps (n+1) next b

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem through_160 : scan 158 3 (row 3) (row 2).sum = true := by decide +kernel

end AlternatingScan

namespace OMA.S_oeis_a129817

private def low (k : ℕ) : ℕ :=
  if k = 0 then 1 else if k = 1 then 0 else k

private theorem low_lt {k n : ℕ} (hn : 2 ≤ n) (hk : k < n) : low k < n := by
  unfold low
  split_ifs <;> omega

private theorem low_inj {j k : ℕ} (h : low j = low k) : j = k := by
  unfold low at h
  split_ifs at h <;> omega

private theorem low_ne_double (k : ℕ) : low k ≠ 2 * k := by
  unfold low
  split_ifs <;> omega

/-- Interleave a permutation of the lower half and its reflected upper half. -/
private def zigImage {n : ℕ} (hn : 2 ≤ n) (i : Fin (2*n)) : Fin (2*n) :=
  if i.val % 2 = 0 then
    ⟨low (i.val / 2), by have := low_lt hn (k := i.val / 2) (by omega); omega⟩
  else
    ⟨2*n-1-low ((2*n-1-i.val)/2), by omega⟩

private theorem zig_inj {n : ℕ} (hn : 2 ≤ n) : Function.Injective (zigImage hn) := by
  intro i j hij
  have h := congrArg Fin.val hij
  have hi := i.isLt
  have hj := j.isLt
  have h₁ := low_lt hn (k := i.val/2) (by omega)
  have h₂ := low_lt hn (k := j.val/2) (by omega)
  have h₃ := low_lt hn (k := (2*n-1-i.val)/2) (by omega)
  have h₄ := low_lt hn (k := (2*n-1-j.val)/2) (by omega)
  apply Fin.ext
  unfold zigImage at h
  split_ifs at h <;> simp only at h
  · have := low_inj h
    omega
  · omega
  · omega
  · have he : low ((2*n-1-i.val)/2) = low ((2*n-1-j.val)/2) := by omega
    have := low_inj he
    omega

private noncomputable def zigPerm {n : ℕ} (hn : 2 ≤ n) : Equiv.Perm (Fin (2*n)) :=
  Equiv.ofBijective (zigImage hn) (Finite.injective_iff_bijective.mp (zig_inj hn))

theorem reverse_derangement_count_pos {n : ℕ} (hn : 2 ≤ n) : 0 < b (2*n) := by
  classical
  apply Finset.card_pos.mpr
  refine ⟨zigPerm hn, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
  · intro i j hij
    have hi := i.isLt
    have hj := j.isLt
    have h₁ := low_lt hn (k := i.val/2) (by omega)
    have h₂ := low_lt hn (k := j.val/2) (by omega)
    have h₃ := low_lt hn (k := (2*n-1-i.val)/2) (by omega)
    have h₄ := low_lt hn (k := (2*n-1-j.val)/2) (by omega)
    constructor
    · rintro ⟨k, hk⟩
      change (zigImage hn i).val < (zigImage hn j).val
      unfold zigImage
      split_ifs <;> simp only <;> omega
    · rintro ⟨k, hk⟩
      change (zigImage hn j).val < (zigImage hn i).val
      unfold zigImage
      split_ifs <;> simp only <;> omega
  · intro i he
    have hi := i.isLt
    have h := congrArg Fin.val he
    change (zigImage hn i).val = i.val at h
    unfold zigImage at h
    split_ifs at h <;> simp only at h
    · have := low_ne_double (i.val/2)
      omega
    · have := low_ne_double ((2*n-1-i.val)/2)
      have := low_lt hn (k := (2*n-1-i.val)/2) (by omega)
      omega

private def pairFlip {n : ℕ} (i : Fin (2*n)) : Fin (2*n) :=
  if h : i.val % 2 = 0 then ⟨i.val+1, by have := i.isLt; omega⟩
  else ⟨i.val-1, by have := i.isLt; omega⟩

private theorem pairFlip_twice {n : ℕ} (i : Fin (2*n)) : pairFlip (pairFlip i) = i := by
  have val_eq (x : Fin (2*n)) : (pairFlip x).val =
      if x.val % 2 = 0 then x.val+1 else x.val-1 := by
    unfold pairFlip
    split <;> rename_i h <;> simp [h]
  apply Fin.ext
  simp only [val_eq]
  split_ifs <;> omega

private def pairPerm (n : ℕ) : Equiv.Perm (Fin (2*n)) :=
  ⟨pairFlip, pairFlip, pairFlip_twice, pairFlip_twice⟩

theorem alternating_derangement_count_pos (n : ℕ) : 0 < a (2*n) := by
  classical
  apply Finset.card_pos.mpr
  refine ⟨pairPerm n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
  · intro i j hij
    constructor
    · rintro ⟨k, hk⟩
      change (pairFlip j).val < (pairFlip i).val
      unfold pairFlip
      split_ifs <;> simp only <;> omega
    · rintro ⟨k, hk⟩
      change (pairFlip i).val < (pairFlip j).val
      unfold pairFlip
      split_ifs <;> simp only <;> omega
  · intro i he
    have h := congrArg Fin.val he
    change (pairFlip i).val = i.val at h
    unfold pairFlip at h
    split_ifs at h <;> simp only at h <;> omega

theorem adjacent_ratios_iff {n : ℕ} (hn : 2 ≤ n) :
    (r n < r (n+1) ∧ s (n+1) < s n) ↔
      (E (2*n) * a (2*(n+1)) < E (2*(n+1)) * a (2*n) ∧
       E (2*(n+1)) * b (2*n) < E (2*n) * b (2*(n+1))) := by
  have ha : (0 : ℝ) < a (2*n) := by exact_mod_cast alternating_derangement_count_pos n
  have ha' : (0 : ℝ) < a (2*(n+1)) := by exact_mod_cast alternating_derangement_count_pos (n+1)
  have hb : (0 : ℝ) < b (2*n) := by exact_mod_cast reverse_derangement_count_pos hn
  have hb' : (0 : ℝ) < b (2*(n+1)) := by
    exact_mod_cast reverse_derangement_count_pos (n := n+1) (by omega)
  unfold r s
  rw [div_lt_div_iff₀ ha ha', div_lt_div_iff₀ hb' hb]
  norm_cast

end OMA.S_oeis_a129817

namespace AlternatingBlocks
open AlternatingScan OMA.S_oeis_a129817

noncomputable def score (n j : ℕ) : ℚ := j.factorial * entry n j

theorem score_step (n j : ℕ) :
    score (n+1) (j+1) = -(2*((n:ℚ)+1)-j)*score (n+1) j -
      (2*(n:ℚ)+1-j)*score n j := by
  simp only [score,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  linear_combination (j.factorial : ℚ)*entry_recurrence n j

private theorem fill_length (N j : ℕ) (c : ℤ) (p : List ℤ) :
    (fill N j c p).length = p.length+1 := by
  induction p generalizing j c with
  | nil => rfl
  | cons x p ih => simp [fill,ih]

private theorem fill_map (n j : ℕ) (c : ℤ) (p : List ℤ) (hc : (c : ℚ) = score (n+1) j)
    (hp : p.map (Int.cast : ℤ → ℚ) = (List.range' j p.length).map (score n)) :
    (fill (2*(n+1)) j c p).map (Int.cast : ℤ → ℚ) =
      (List.range' j (p.length+1)).map (score (n+1)) := by
  induction p generalizing j c with
  | nil => simp [fill,hc, List.range']
  | cons x p ih =>
    simp only [List.length_cons, List.range'_succ, List.map_cons,List.cons.injEq] at hp
    simp only [fill,List.map_cons,List.length_cons,List.range'_succ,List.cons.injEq]
    refine ⟨hc, ?_⟩
    have hnew := ih (j+1) (-(((2*(n+1):ℕ):ℤ)-j)*c - (((2*(n+1):ℕ):ℤ)-1-j)*x)
      (by push_cast; rw [score_step,hc,hp.1]; ring) hp.2
    exact hnew

theorem row_length (n : ℕ) : (row n).length = 2*n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [row,advance,fill_length,ih]; omega

theorem score_above {n j : ℕ} (hj : 2*n < j) : score n j = 0 := by
  simp [score,entry,Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (evenPoly_top n).1 hj)]

theorem row_map (n : ℕ) :
    (row n).map (Int.cast : ℤ → ℚ) = (List.range (2*n+1)).map (score n) := by
  induction n with
  | zero => simp [row,score,entry,evenPoly,List.range_succ]
  | succ n ih =>
    let p := row n ++ [0]
    have hl : p.length = 2*n+2 := by simp [p,row_length]
    have hp : p.map (Int.cast : ℤ → ℚ) = (List.range' 0 p.length).map (score n) := by
      rw [hl,← List.range_eq_range',List.range_succ]
      simp [p,ih,score_above (show 2*n < 2*n+1 by omega)]
    have h := fill_map n 0 0 p (by simp [score,entry_constant]) hp
    rw [hl, ← List.range_eq_range'] at h
    change (fill (2*(n+1)) 0 0 p).map _ = _
    rw [show 2*(n+1)+1 = 2*n+2+1 by omega]
    exact h

private theorem range_sum (f : ℕ → ℚ) (k : ℕ) :
    ((List.range k).map f).sum = ∑ j ∈ Finset.range k, f j := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.range_succ,Finset.sum_range_succ,ih]

theorem row_sum (n : ℕ) : (((row (n+1)).sum : ℤ) : ℚ) = (b (2*(n+1)) : ℚ) := by
  have h := congrArg List.sum (row_map (n+1))
  rw [range_sum] at h
  have hc : (((row (n+1)).sum : ℤ) : ℚ) = ((row (n+1)).map (Int.cast : ℤ → ℚ)).sum :=
    map_list_sum (Int.castRingHom ℚ) _
  rw [hc,h,reverse_exact]
  change _ = (evenPoly (n+1)).sum (fun j c => c*(j.factorial : ℚ))
  rw [Polynomial.sum_over_range' _ (by simp) (2*(n+1)+1) (by have := (evenPoly_top (n+1)).1; omega)]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

theorem row_last (n : ℕ) : (((row (n+1)).getLastD 0 : ℤ) : ℚ) = (E (2*(n+1)) : ℚ) := by
  have h := congrArg (fun l : List ℚ => l.getLastD ((0:ℤ):ℚ)) (row_map (n+1))
  simp only [List.getLastD_map] at h
  rw [List.range_succ,List.map_append] at h
  simp at h
  simp only [List.getLastD_eq_getLast?]
  rw [h,score,entry,(evenPoly_top _).2,euler_secant_succ]

theorem row_comparison (m : ℕ) (h : increasing
    ((row (m+2)).getLastD 0) (row (m+1)).sum (row (m+2)).sum
    ((row (m+3)).getLastD 0) (row (m+3)).sum = true) :
    r (m+2) < r (m+3) ∧ s (m+3) < s (m+2) := by
  apply (adjacent_ratios_iff (n := m+2) (by omega)).mpr
  unfold increasing at h
  have hz := of_decide_eq_true h
  have hq :
      ((row (m+2)).getLastD 0 : ℚ) * ((row (m+3)).sum + ((row (m+2)).sum : ℚ)) <
        ((row (m+3)).getLastD 0 : ℚ) * ((row (m+2)).sum + ((row (m+1)).sum : ℚ)) ∧
      ((row (m+3)).getLastD 0 : ℚ) * (row (m+2)).sum <
        ((row (m+2)).getLastD 0 : ℚ) * (row (m+3)).sum := by exact_mod_cast hz
  simp only [row_last,row_sum] at hq
  rw [alternating_eq_reverse_sum (m+1),alternating_eq_reverse_sum m]
  exact_mod_cast hq

theorem scan_sound (steps m : ℕ)
    (h : scan steps (m+2) (row (m+2)) (row (m+1)).sum = true) :
    ∀ j < steps, r (m+2+j) < r (m+2+j+1) ∧ s (m+2+j+1) < s (m+2+j) := by
  induction steps generalizing m with
  | zero => simp
  | succ steps ih =>
    change (_ && scan steps (m+3) (row (m+3)) (row (m+2)).sum) = true at h
    obtain ⟨h₀,ht⟩ := Bool.and_eq_true_iff.mp h
    intro j hj
    cases j with
    | zero => exact row_comparison m h₀
    | succ j =>
      have hh := ih (m+1) ht j (by omega)
      simpa only [show m+2+(j+1) = m+1+2+j by omega] using hh

theorem finite_monotonicity {n : ℕ} (hl : 3 ≤ n) (hu : n ≤ 160) :
    r n < r (n+1) ∧ s (n+1) < s n := by
  have h := scan_sound 158 1 through_160 (n-3) (by omega)
  simpa only [show 1+2+(n-3) = n by omega] using h

end AlternatingBlocks

namespace AlternatingBlocks
open OMA.S_oeis_a129817 Filter
open scoped Topology

private theorem u_limit : Tendsto u atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall fun n => (u_pos n).le) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  apply (u_upper n hn).trans
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith [sq_nonneg (n:ℝ), Nat.cast_nonneg (α := ℝ) n]

private theorem centered_limit (p : ℕ → ℝ) (c M : ℝ)
    (h : ∀ n, 27 ≤ n → |p (n+2)-1+c*u (n+1)| ≤ M*u n*u (n+1)) :
    Tendsto p atTop (𝓝 1) := by
  have h₁ := (tendsto_add_atTop_iff_nat 1).mpr u_limit
  have h₂ : Tendsto (fun n => M*u n*u (n+1)) atTop (𝓝 0) := by
    simpa using ((u_limit.const_mul M).mul h₁)
  have h₃ : Tendsto (fun n => 1-c*u (n+1)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (h₁.const_mul c)
  apply (tendsto_add_atTop_iff_nat 2).mp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun n => (1-c*u (n+1))-M*u n*u (n+1)) atTop (𝓝 1) by simpa using h₃.sub h₂)
    (show Tendsto (fun n => (1-c*u (n+1))+M*u n*u (n+1)) atTop (𝓝 1) by simpa using h₃.add h₂) ?_ ?_
  all_goals
    filter_upwards [eventually_ge_atTop 27] with n hn
    obtain ⟨hl,hu⟩ := abs_le.mp (h n hn)
    linarith

private theorem quotient_r (n : ℕ) : r n = Real.exp 1 / pa n := by
  rw [r,pa,ea,mass,div_div_eq_mul_div]
  rw [mul_div_mul_left _ _ (Real.exp_pos 1).ne']

private theorem quotient_s (n : ℕ) : s n = Real.exp 1 / pb n := by
  rw [s,pb,eb,mass,div_div_eq_mul_div]
  rw [mul_div_mul_left _ _ (Real.exp_pos 1).ne']

theorem quotient_limits :
    Tendsto r atTop (𝓝 (Real.exp 1)) ∧ Tendsto s atTop (𝓝 (Real.exp 1)) := by
  have h₁ := centered_limit pa (-(5/6)) 3 (fun n hn => by
    simpa [sub_eq_add_neg] using (normalized_errors n hn).2)
  have h₂ := centered_limit pb (1/6) 2 (fun n hn => by
    simpa [div_eq_mul_inv,mul_comm (6:ℝ)⁻¹] using (normalized_errors n hn).1)
  constructor
  · rw [funext quotient_r]
    simpa only [Pi.div_def,div_one] using (tendsto_const_nhds (x := Real.exp 1)).div h₁ (by norm_num)
  · rw [funext quotient_s]
    simpa only [Pi.div_def,div_one] using (tendsto_const_nhds (x := Real.exp 1)).div h₂ (by norm_num)

theorem quotient_steps (n : ℕ) (hn : 3 ≤ n) : r n < r (n+1) ∧ s (n+1) < s n := by
  by_cases hsmall : n ≤ 160
  · exact finite_monotonicity hn hsmall
  let k := n-2
  have h := normalized_tail k (by dsimp [k]; omega)
  rw [show k+2 = n by dsimp [k]; omega,show k+3 = n+1 by dsimp [k]; omega] at h
  have ha : 0 < pa (n+1) := by
    unfold pa ea
    exact div_pos (mul_pos (Real.exp_pos _) (Nat.cast_pos.mpr (alternating_derangement_count_pos _))) (mass_pos _)
  have hb : 0 < pb n := by
    unfold pb eb
    exact div_pos (mul_pos (Real.exp_pos _) (Nat.cast_pos.mpr (reverse_derangement_count_pos (by omega)))) (mass_pos _)
  rw [quotient_r,quotient_r,quotient_s,quotient_s]
  exact ⟨div_lt_div_of_pos_left (Real.exp_pos _) ha h.2,
    div_lt_div_of_pos_left (Real.exp_pos _) hb h.1⟩

theorem strict_sandwich (n : ℕ) (hn : 3 ≤ n) : r n < Real.exp 1 ∧ Real.exp 1 < s n := by
  have chain (j : ℕ) (hj : n+1 ≤ j) : r (n+1) ≤ r j ∧ s j ≤ s (n+1) := by
    induction j,hj using Nat.le_induction with
    | base => exact ⟨le_rfl,le_rfl⟩
    | succ j hj ih =>
      have step := quotient_steps j (by omega)
      exact ⟨ih.1.trans step.1.le,step.2.le.trans ih.2⟩
  have hl := ge_of_tendsto quotient_limits.1 ((eventually_ge_atTop (n+1)).mono fun j hj => (chain j hj).1)
  have hu := le_of_tendsto quotient_limits.2 ((eventually_ge_atTop (n+1)).mono fun j hj => (chain j hj).2)
  exact ⟨(quotient_steps n hn).1.trans_le hl,hu.trans_lt (quotient_steps n hn).2⟩

end AlternatingBlocks

theorem oma_root_main_oeis_a129817 : type_of% @OMA.S_oeis_a129817.main :=
  ⟨AlternatingBlocks.strict_sandwich, AlternatingBlocks.quotient_steps, AlternatingBlocks.quotient_limits⟩

theorem OMA.solution : OMA.R_oeis_a129817_R1.H4 :=
  oma_root_main_oeis_a129817.2.2.2
