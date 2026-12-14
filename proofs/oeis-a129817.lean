/-
SPDX-License-Identifier: Apache-2.0
Formal statement by Sudharsan Rajendiran (upstream commit 670ba009ca4c3eb9784cb9ed72cd4d9be350e347).
Proof from @Jerry1-cell (PR #163888, commit 5316a98d7f11e0568bc75fd6c987d43c3c4a7104).
Source: https://github.com/lefttosolve2/open-math-agents/blob/5316a98d7f11e0568bc75fd6c987d43c3c4a7104/proofs/oeis-a129817.lean
Changes: added source attribution and updated tactic calls and lemma names for warning-free verification.
-/

import OMAStatements.S_oeis_a129817

/-!
# Alternating derangements at even lengths

Inclusion-exclusion on ascending runs expresses both derangement counts as
factorial moments of polynomials. Marking a removed fixed point by a variable
gives a differential recurrence. Its integral form gives uniform remainder
bounds relative to the Euler numbers. The bounds imply both adjacent ratio
inequalities from n = 160 onward. A kernel-checked integer recurrence covers
the finite interval, and the same uniform bounds give the limits.
-/

namespace Z

/-- In a strictly zz268 block the zz0 from the diagonal is nondecreasing. -/
theorem zz0 {f : ℕ → ℕ} {l r i j : ℕ}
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

def zz1 (f : ℕ → ℕ) (l r k : ℕ) : Prop :=
  l ≤ k ∧ k ≤ r ∧ (∀ i, l ≤ i → i < k → f i < i) ∧
    (∀ i, k ≤ i → i < r → i ≤ f i)

/-- The first admissible slot for reinserting a fixed point into a shortened block. -/
theorem zz2 {f : ℕ → ℕ} {l r : ℕ}
    (hlr : l ≤ r) (h : StrictMonoOn f (Set.Ico l r)) :
    ∃! k, zz1 f l r k := by
  let P (k : ℕ) := l ≤ k ∧ (k = r ∨ k < r ∧ k ≤ f k)
  have hex : ∃ k, P k := ⟨r, hlr, Or.inl rfl⟩
  let k := Nat.find hex
  have hk : P k := Nat.find_spec hex
  have hkr : k ≤ r := by rcases hk.2 with h | h <;> omega
  have hp : zz1 f l r k := by
    refine ⟨hk.1, hkr, ?_, ?_⟩
    · intro i hi hik
      by_contra! hfi
      have hpi : P i := ⟨hi, Or.inr ⟨by omega, hfi⟩⟩
      exact (Nat.not_le_of_lt hik) (Nat.find_min' hex hpi)
    · intro i hki hir
      rcases hk.2 with he | ⟨_, hfk⟩
      · omega
      · have := zz0 h hk.1 hki hir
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

def zz3 (k x : ℕ) : ℕ := if x < k then x else x+1

def zz4 (k : ℕ) (f : ℕ → ℕ) (x : ℕ) : ℕ :=
  if x < k then zz3 k (f x) else if x = k then k else zz3 k (f (x-1))

def zz5 (k : ℕ) (g : ℕ → ℕ) (i : ℕ) : ℕ :=
  let y := g (zz3 k i)
  if y < k then y else y-1

theorem zz6 (k : ℕ) (f : ℕ → ℕ) : zz4 k f k = k := by simp [zz4]

theorem zz7 (k i : ℕ) (f : ℕ → ℕ) :
    zz4 k f (zz3 k i) = zz3 k (f i) := by
  by_cases hi : i < k
  · simp [zz3, hi, zz4]
  · have h : ¬ i+1 < k := by omega
    have hh : i+1 ≠ k := by omega
    simp [zz3, hi, h, hh, zz4]

theorem zz8 (k : ℕ) (f : ℕ → ℕ) : zz5 k (zz4 k f) = f := by
  funext i
  simp only [zz5, zz7]
  unfold zz3
  split_ifs <;> omega

theorem zz9 {k l r : ℕ} {f : ℕ → ℕ} (hp : zz1 f l r k)
    (hf : StrictMonoOn f (Set.Ico l r)) :
    StrictMonoOn (zz4 k f) (Set.Ico l (r+1)) ∧
    ∀ i, l ≤ i → i < k → zz4 k f i < i := by
  have left : ∀ i, l ≤ i → i < k → zz4 k f i = f i := by
    intro i hi hik
    have hfi := hp.2.2.1 i hi hik
    simp [zz4, hik, zz3, show f i < k by omega]
  have right : ∀ i, k < i → i ≤ r → zz4 k f i = f (i-1)+1 := by
    intro i hki hir
    have hfi := hp.2.2.2 (i-1) (by omega) (by omega)
    simp [zz4, zz3, show ¬i<k by omega, show i≠k by omega,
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
    · rw [left i hil hij, zz6]
      exact lt_trans (hp.2.2.1 i hil hij) hij
    · rw [right j hkj (by omega)]
      have hfj := hp.2.2.2 (j-1) (by omega) (by omega)
      rcases lt_trichotomy i k with hik | rfl | hki
      · rw [left i hil hik]
        have := hp.2.2.1 i hil hik
        omega
      · rw [zz6]
        omega
      · rw [right i hki (by omega)]
        have hlt : f (i-1) < f (j-1) :=
          hf ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega)
        omega
  · intro i hi hik
    rw [left i hi hik]
    exact hp.2.2.1 i hi hik

theorem zz10 (k : ℕ) : StrictMono (zz3 k) := by
  intro x y hxy
  unfold zz3
  split_ifs <;> omega

theorem zz11 (k i : ℕ) : zz3 k i ≠ k := by
  unfold zz3
  split_ifs <;> omega

theorem zz12 {k : ℕ} {g : ℕ → ℕ} (hg : Function.Injective g)
    (hfix : g k = k) (i : ℕ) :
    zz3 k (zz5 k g i) = g (zz3 k i) := by
  have hne : g (zz3 k i) ≠ k := fun h => zz11 k i (hg (h.trans hfix.symm))
  generalize he : g (zz3 k i) = y at hne ⊢
  simp only [zz5, he]
  unfold zz3
  split_ifs <;> omega

theorem zz13 {k : ℕ} {g : ℕ → ℕ} (hg : Function.Injective g)
    (hfix : g k = k) : zz4 k (zz5 k g) = g := by
  funext j
  rcases lt_trichotomy j k with h | rfl | h
  · have h' := (zz7 k j (zz5 k g)).trans (zz12 hg hfix j)
    simpa [zz3, h] using h'
  · rw [zz6, hfix]
  · have h' := (zz7 k (j-1) (zz5 k g)).trans (zz12 hg hfix (j-1))
    have hval : zz3 k (j-1) = j := by unfold zz3; split_ifs <;> omega
    simpa only [hval] using h'

theorem zz14 {l r k : ℕ} {g : ℕ → ℕ} (hg : Function.Injective g)
    (hord : StrictMonoOn g (Set.Ico l (r+1))) (hlk : l ≤ k) (hkr : k ≤ r)
    (hfix : g k = k) (hfirst : ∀ i, l ≤ i → i < k → g i ≠ i) :
    StrictMonoOn (zz5 k g) (Set.Ico l r) ∧ zz1 (zz5 k g) l r k := by
  have hmem (i : ℕ) (hi : i ∈ Set.Ico l r) : zz3 k i ∈ Set.Ico l (r+1) := by
    rcases hi with ⟨hl, hr⟩
    unfold zz3
    split_ifs <;> constructor <;> omega
  constructor
  · intro i hi j hj hij
    apply (zz10 k).lt_iff_lt.mp
    rw [zz12 hg hfix, zz12 hg hfix]
    exact hord (hmem i hi) (hmem j hj) ((zz10 k) hij)
  · refine ⟨hlk, hkr, ?_, ?_⟩
    · intro i hli hik
      have hdisp := zz0 hord hli (le_of_lt hik) (show k < r+1 by omega)
      have hgi := hfirst i hli hik
      apply (zz10 k).lt_iff_lt.mp
      rw [zz12 hg hfix, show zz3 k i = i by simp [zz3, hik]]
      omega
    · intro i hki hir
      have hdisp := zz0 hord hlk (show k ≤ i+1 by omega) (show i+1 < r+1 by omega)
      apply (zz10 k).le_iff_le.mp
      rw [zz12 hg hfix, show zz3 k i = i+1 by simp [zz3, Nat.not_lt.mpr hki]]
      omega

theorem zz15 (k i : ℕ) (f : ℕ → ℕ) :
    zz4 k f (zz3 k i) = zz3 k i ↔ f i = i := by
  rw [zz7, (zz10 k).injective.eq_iff]

theorem zz16 (k : ℕ) (f : ℕ → ℕ) (s : Set ℕ) :
    StrictMonoOn (zz4 k f) (zz3 k '' s) ↔ StrictMonoOn f s := by
  constructor
  · intro h i hi j hj hij
    have hb := h (Set.mem_image_of_mem _ hi) (Set.mem_image_of_mem _ hj) ((zz10 k) hij)
    simpa only [zz7, (zz10 k).lt_iff_lt] using hb
  · rintro h _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩ hij
    rw [zz7, zz7, (zz10 k).lt_iff_lt]
    exact h hi hj ((zz10 k).lt_iff_lt.mp hij)

theorem zz17 (k : ℕ) (f : ℕ → ℕ) (s : Set ℕ) :
    (∃ j ∈ zz3 k '' s, zz4 k f j = j) ↔ ∃ i ∈ s, f i = i := by
  constructor
  · rintro ⟨_, ⟨i,hi,rfl⟩, h⟩
    exact ⟨i, hi, (zz15 k i f).mp h⟩
  · rintro ⟨i,hi,h⟩
    exact ⟨_, Set.mem_image_of_mem _ hi, (zz15 k i f).mpr h⟩

theorem zz18 {k a b : ℕ} (hb : b ≤ k) :
    zz3 k '' Set.Ico a b = Set.Ico a b := by
  ext j
  constructor
  · rintro ⟨i, ⟨hai,hib⟩, rfl⟩
    simpa [zz3, show i < k by omega] using (show i ∈ Set.Ico a b from ⟨hai,hib⟩)
  · intro hj
    exact ⟨j, hj, by simp [zz3, show j < k from lt_of_lt_of_le hj.2 hb]⟩

theorem zz19 {k a b : ℕ} (ha : k ≤ a) :
    zz3 k '' Set.Ico a b = Set.Ico (a+1) (b+1) := by
  ext j
  constructor
  · rintro ⟨i, ⟨hai,hib⟩, rfl⟩
    simp only [zz3, if_neg (show ¬ i < k by omega), Set.mem_Ico]
    omega
  · rintro ⟨haj,hjb⟩
    refine ⟨j-1, ⟨by omega, by omega⟩, ?_⟩
    unfold zz3
    split_ifs <;> omega

end Z

namespace Z

/-- A permutation of the initial n naturals, extended by the identity. -/
def zz20 (n : ℕ) (f : ℕ → ℕ) : Prop :=
  Function.Injective f ∧ (∀ i, i < n → f i < n) ∧ ∀ i, n ≤ i → f i = i

def zz21 {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : ℕ) : ℕ :=
  if h : i < n then (σ ⟨i,h⟩).val else i

theorem zz22 {n : ℕ} (σ : Equiv.Perm (Fin n)) : zz20 n (zz21 σ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j h
    unfold zz21 at h
    split_ifs at h with hi hj hj
    · exact congrArg Fin.val (σ.injective (Fin.ext h))
    · have := (σ ⟨i,hi⟩).isLt
      omega
    · have := (σ ⟨j,hj⟩).isLt
      omega
    · exact h
  · intro i hi
    simp [zz21, hi]
  · intro i hi
    simp [zz21, Nat.not_lt.mpr hi]

noncomputable def zz23 {n : ℕ} {f : ℕ → ℕ} (hf : zz20 n f) :
    Equiv.Perm (Fin n) :=
  let g (i : Fin n) : Fin n := ⟨f i.val, hf.2.1 _ i.isLt⟩
  Equiv.ofBijective g (Finite.injective_iff_bijective.mp
    (fun _ _ hij => Fin.ext (hf.1 (congrArg Fin.val hij))))

noncomputable def zz24 (n : ℕ) : Equiv.Perm (Fin n) ≃ {f // zz20 n f} where
  toFun σ := ⟨zz21 σ, zz22 σ⟩
  invFun f := zz23 f.2
  left_inv σ := by
    ext i
    change zz21 σ i.val = (σ i).val
    simp [zz21, i.isLt]
  right_inv f := by
    apply Subtype.ext
    funext i
    by_cases hi : i < n
    · simp [zz21, hi, zz23]
    · simp [zz21, hi, f.2.2.2 _ (Nat.le_of_not_lt hi)]

theorem zz25 (k j : ℕ) : j = k ∨ ∃ i, j = zz3 k i := by
  rcases lt_trichotomy j k with h | h | h
  · exact Or.inr ⟨j, by simp [zz3, h]⟩
  · exact Or.inl h
  · exact Or.inr ⟨j-1, by unfold zz3; split_ifs <;> omega⟩

theorem zz26 {k n : ℕ} {f : ℕ → ℕ} (hk : k ≤ n) (hf : zz20 n f) :
    zz20 (n+1) (zz4 k f) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j he
    have hi := zz25 k i
    have hj := zz25 k j
    rcases hi with hi | ⟨zz249,hi⟩ <;> rcases hj with hj | ⟨v,hj⟩
    · exact hi.trans hj.symm
    · rw [hi, hj, zz6, zz7] at he
      exact False.elim (zz11 _ _ he.symm)
    · rw [hi, hj, zz7, zz6] at he
      exact False.elim (zz11 _ _ he)
    · rw [hi, hj, zz7, zz7] at he
      rw [hi, hj, hf.1 ((zz10 k).injective he)]
  · intro j hj
    rcases zz25 k j with rfl | ⟨i,rfl⟩
    · rw [zz6]; omega
    · rw [zz7]
      have hi : i < n := by unfold zz3 at hj; split_ifs at hj <;> omega
      have := hf.2.1 _ hi
      unfold zz3
      split_ifs <;> omega
  · intro j hj
    rcases zz25 k j with rfl | ⟨i,rfl⟩
    · omega
    · rw [zz7]
      have hi : n ≤ i := by unfold zz3 at hj; split_ifs at hj <;> omega
      rw [hf.2.2 _ hi]

theorem zz27 {k n : ℕ} {g : ℕ → ℕ} (hk : k ≤ n)
    (hg : zz20 (n+1) g) (hfix : g k = k) : zz20 n (zz5 k g) := by
  have hn : zz3 k n = n+1 := by simp [zz3, Nat.not_lt.mpr hk]
  refine ⟨?_, ?_, ?_⟩
  · intro i j he
    have hb := congrArg (zz3 k) he
    rw [zz12 hg.1 hfix, zz12 hg.1 hfix] at hb
    exact (zz10 k).injective (hg.1 hb)
  · intro i hi
    apply (zz10 k).lt_iff_lt.mp
    rw [zz12 hg.1 hfix, hn]
    apply hg.2.1
    simpa only [← hn] using (zz10 k) hi
  · intro i hi
    apply (zz10 k).injective
    rw [zz12 hg.1 hfix]
    apply hg.2.2
    simpa only [← hn] using (zz10 k).monotone hi

def zz28 (n l r : ℕ) :=
  {f : ℕ → ℕ // zz20 n f ∧ StrictMonoOn f (Set.Ico l r)}

def zz29 (n l r : ℕ) :=
  {g : ℕ → ℕ // zz20 (n+1) g ∧ StrictMonoOn g (Set.Ico l (r+1)) ∧
    ∃ k, l ≤ k ∧ k ≤ r ∧ g k = k}

/-- Delete/insert the first fixed point in the marked ascending block. -/
noncomputable def zz30 (n l r : ℕ) (hlr : l ≤ r) (hrn : r ≤ n) :
    zz28 n l r ≃ zz29 n l r := by
  classical
  let pivot (f : zz28 n l r) := Classical.choose (zz2 hlr f.2.2)
  have pivot_spec (f : zz28 n l r) : zz1 f.val l r (pivot f) :=
    (Classical.choose_spec (zz2 hlr f.2.2)).1
  let first (g : zz29 n l r) := Nat.find g.2.2.2
  have first_spec (g : zz29 n l r) :
      l ≤ first g ∧ first g ≤ r ∧ g.val (first g) = first g := Nat.find_spec g.2.2.2
  have earlier (g : zz29 n l r) (i : ℕ) (hli : l ≤ i) (hi : i < first g) :
      g.val i ≠ i := by
    intro h
    have hh := (first_spec g).2.1
    exact (Nat.not_le_of_lt hi) (Nat.find_min' g.2.2.2 ⟨hli, by omega, h⟩)
  let ins (f : zz28 n l r) : zz29 n l r :=
    let k := pivot f
    let hp := pivot_spec f
    ⟨zz4 k f.val, zz26 (le_trans hp.2.1 hrn) f.2.1,
      (zz9 hp f.2.2).1, k, hp.1, hp.2.1, zz6 k f.val⟩
  let del (g : zz29 n l r) : zz28 n l r :=
    let k := first g
    let hs := first_spec g
    ⟨zz5 k g.val, zz27 (le_trans hs.2.1 hrn) g.2.1 hs.2.2,
      (zz14 g.2.1.1 g.2.2.1 hs.1 hs.2.1 hs.2.2 (earlier g)).1⟩
  refine ⟨ins, del, ?_, ?_⟩
  · intro f
    have hp := pivot_spec f
    have hs := first_spec (ins f)
    have hle : first (ins f) ≤ pivot f :=
      Nat.find_min' (ins f).2.2.2 ⟨hp.1, hp.2.1, zz6 _ _⟩
    have he : first (ins f) = pivot f := by
      by_contra! h
      have hh := (zz9 hp f.2.2).2 (first (ins f)) hs.1 (by omega)
      have hfix := hs.2.2
      change zz4 (pivot f) f.val (first (ins f)) = first (ins f) at hfix
      omega
    apply Subtype.ext
    change zz5 (first (ins f)) (zz4 (pivot f) f.val) = f.val
    rw [he, zz8]
  · intro g
    have hs := first_spec g
    have hp := (zz14 g.2.1.1 g.2.2.1 hs.1 hs.2.1 hs.2.2 (earlier g)).2
    have he : first g = pivot (del g) :=
      (Classical.choose_spec (zz2 hlr (del g).2.2)).2 _ hp
    apply Subtype.ext
    change zz4 (pivot (del g)) (zz5 (first g) g.val) = g.val
    rw [← he, zz13 g.2.1.1 hs.2.2]

theorem zz31 (n l r : ℕ) (hlr : l ≤ r) (hrn : r ≤ n)
    (f : zz28 n l r) :
    ∃ k, zz1 f.val l r k ∧
      ((zz30 n l r hlr hrn) f).val = zz4 k f.val := by
  exact ⟨_, (Classical.choose_spec (zz2 hlr f.2.2)).1, rfl⟩

structure Block where
  lo : ℕ
  hi : ℕ
  marked : Bool

def Block.holds (b : Block) (f : ℕ → ℕ) : Prop :=
  StrictMonoOn f (Set.Ico b.lo b.hi) ∧
    (b.marked = true → ∃ i ∈ Set.Ico b.lo b.hi, f i = i)

def Block.shift (b : Block) : Block := ⟨b.lo+1, b.hi+1, b.marked⟩

theorem Block.insert_left (b : Block) (k : ℕ) (hk : b.hi ≤ k) (f : ℕ → ℕ) :
    b.holds (zz4 k f) ↔ b.holds f := by
  have hm := zz16 k f (Set.Ico b.lo b.hi)
  have he := zz17 k f (Set.Ico b.lo b.hi)
  rw [zz18 hk] at hm he
  simp only [Block.holds, hm, he]

theorem Block.insert_right (b : Block) (k : ℕ) (hk : k ≤ b.lo) (f : ℕ → ℕ) :
    b.shift.holds (zz4 k f) ↔ b.holds f := by
  have hm := zz16 k f (Set.Ico b.lo b.hi)
  have he := zz17 k f (Set.Ico b.lo b.hi)
  rw [zz19 hk] at hm he
  simp only [Block.holds, Block.shift, hm, he]

/-- The deletion bijection preserves all requirements on the other blocks. -/
noncomputable def zz32 (n l r : ℕ) (hlr : l ≤ r) (hrn : r ≤ n)
    (left right : List Block) (hl : ∀ b ∈ left, b.hi ≤ l) (hr : ∀ b ∈ right, r ≤ b.lo) :
    {f : zz28 n l r //
      (∀ b ∈ left, b.holds f.val) ∧ ∀ b ∈ right, b.holds f.val} ≃
    {g : zz29 n l r //
      (∀ b ∈ left, b.holds g.val) ∧ ∀ b ∈ right, b.shift.holds g.val} := by
  apply (zz30 n l r hlr hrn).subtypeEquiv
  intro f
  obtain ⟨k, hp, he⟩ := zz31 n l r hlr hrn f
  rw [he]
  have hleft (b) (hb : b ∈ left) := Block.insert_left b k (le_trans (hl b hb) hp.1) f.val
  have hright (b) (hb : b ∈ right) := Block.insert_right b k (le_trans hp.2.1 (hr b hb)) f.val
  constructor
  · rintro ⟨h₁,h₂⟩
    exact ⟨fun b hb => (hleft b hb).mpr (h₁ b hb), fun b hb => (hright b hb).mpr (h₂ b hb)⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨fun b hb => (hleft b hb).mp (h₁ b hb), fun b hb => (hright b hb).mp (h₂ b hb)⟩

end Z

namespace Z

def zz33 (n : ℕ) (blocks : List Block) :=
  {f : ℕ → ℕ // zz20 n f ∧ ∀ b ∈ blocks, b.holds f}

private def zz34 {P Q : (ℕ → ℕ) → Prop} (h : ∀ f, P f ↔ Q f) :
    {f // P f} ≃ {f // Q f} :=
  Equiv.subtypeEquivRight h

/-- One marked ascending block can be shortened by one and zz92. -/
noncomputable def zz35 (n l r : ℕ) (hlr : l ≤ r) (hrn : r ≤ n)
    (left right : List Block) (hl : ∀ b ∈ left, b.hi ≤ l) (hr : ∀ b ∈ right, r ≤ b.lo) :
    zz33 n (left ++ ⟨l,r,false⟩ :: right) ≃
    zz33 (n+1) (left ++ ⟨l,r+1,true⟩ :: right.map Block.shift) := by
  let e := zz32 n l r hlr hrn left right hl hr
  refine Equiv.trans ?_ (Equiv.trans e ?_)
  · refine Equiv.trans (zz34 ?_) (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun f => zz20 n f ∧ StrictMonoOn f (Set.Ico l r))
      (fun f => (∀ b ∈ left, Block.holds b f) ∧ ∀ b ∈ right, Block.holds b f)).symm
    intro f
    simp only [List.forall_mem_append, List.forall_mem_cons, Block.holds,
      Bool.false_eq_true, false_implies, and_true]
    tauto
  · refine Equiv.trans (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun g => zz20 (n+1) g ∧ StrictMonoOn g (Set.Ico l (r+1)) ∧
        ∃ k, l ≤ k ∧ k ≤ r ∧ g k = k)
      (fun g => (∀ b ∈ left, Block.holds b g) ∧ ∀ b ∈ right, b.shift.holds g)) (zz34 ?_)
    intro f
    simp only [List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map, Block.holds,
      true_implies, Set.mem_Ico, Nat.lt_succ_iff]
    tauto

/-- Consecutive blocks of given lengths with selected fixed-point conditions. -/
def zz36 (a : ℕ) : List (ℕ × Bool) → List Block
  | [] => []
  | (w,m)::xs => ⟨a,a+w,m⟩ :: zz36 (a+w) xs

def zz37 (xs : List (ℕ × Bool)) := (xs.map Prod.fst).sum

def zz38 (x : ℕ × Bool) : ℕ × Bool := (if x.2 then x.1-1 else x.1, false)

theorem zz39 (a : ℕ) (xs : List (ℕ × Bool)) :
    zz36 (a+1) xs = (zz36 a xs).map Block.shift := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨w,m⟩
    simp only [zz36, List.map_cons, Block.shift, show a+1+w = a+w+1 by omega, ih]

theorem zz40 (a : ℕ) (xs : List (ℕ × Bool)) : ∀ b ∈ zz36 a xs, a ≤ b.lo := by
  induction xs generalizing a with
  | nil => simp [zz36]
  | cons x xs ih =>
    rcases x with ⟨w,m⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact le_rfl
    · exact le_trans (Nat.le_add_right a w) (ih _ b hb)

theorem zz41 (xs : List (ℕ × Bool)) (a : ℕ) (pre : List Block)
    (hl : ∀ b ∈ pre, b.hi ≤ a)
    (hw : ∀ x ∈ xs, x.2 = true → 0 < x.1) :
    Nat.card (zz33 (a+zz37 xs) (pre ++ zz36 a xs)) =
      Nat.card (zz33 (a+zz37 (xs.map zz38)) (pre ++ zz36 a (xs.map zz38))) := by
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
      simpa [zz37, zz36, zz38, Nat.add_assoc] using h
    | true =>
      have hwpos := hw (w,true) (List.mem_cons_self) rfl
      obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : w ≠ 0)
      have hd := zz35 (a+v+zz37 xs) a (a+v) (by omega) (by omega) pre
        (zz36 (a+v) xs) hl (zz40 _ _)
      have hcard := (Nat.card_congr hd).symm
      have hi := ih (a+v) (pre ++ [⟨a,a+v,false⟩]) (hpre v) htail
      simp only [List.append_assoc, List.singleton_append] at hi
      rw [← zz39] at hcard
      simpa [zz37, zz36, zz38, Nat.succ_eq_add_one, Nat.add_assoc,
        Nat.add_comm, Nat.add_left_comm] using hcard.trans hi

end Z

namespace Z

variable {n m : ℕ}
abbrev zz42 (n m : ℕ) := Fin n → Fin m

def zz43 (c : zz42 n m) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ t, StrictMonoOn σ {x | c x = t}

private def zz44 {c d : zz42 n m} (σ : Equiv.Perm (Fin n))
    (h : ∀ x, d (σ x) = c x) (t : Fin m) :
    {x // c x = t} ≃ {y // d y = t} where
  toFun x := ⟨σ x.val, (h x.val).trans x.2⟩
  invFun y := ⟨σ.symm y.val, by rw [← h, σ.apply_symm_apply, y.2]⟩
  left_inv x := by ext; simp
  right_inv y := by ext; simp

private noncomputable def zz45 {c d : zz42 n m} (σ : Equiv.Perm (Fin n))
    (h : ∀ x, d (σ x) = c x) (t : Fin m) :
    {x // c x = t} ≃o {y // d y = t} :=
  (Fintype.orderIsoFinOfCardEq _ rfl).symm.trans
    (Fintype.orderIsoFinOfCardEq _ (Fintype.card_congr (zz44 σ h t)).symm)

theorem zz46 {c d : zz42 n m} (σ : Equiv.Perm (Fin n))
    (h : ∀ x, d (σ x) = c x) :
    ∃ s : Equiv.Perm (Fin n), zz43 c s ∧ ∀ x, d (s x) = c x := by
  let e := zz45 σ h
  let s := Equiv.ofFiberEquiv (fun t => (e t).toEquiv)
  refine ⟨s, ?_, Equiv.ofFiberEquiv_map _⟩
  have heval (t : Fin m) (zz249 : Fin n) (hu : c zz249 = t) : s zz249 = (e t ⟨zz249,hu⟩).val := by
    subst t
    rfl
  intro t x hx y hy hxy
  change c x = t at hx
  change c y = t at hy
  rw [heval t x hx, heval t y hy]
  exact (e t).strictMono (show (⟨x,hx⟩ : {x // c x = t}) < ⟨y,hy⟩ from hxy)

theorem zz47 {c d : zz42 n m} {s zz249 : Equiv.Perm (Fin n)}
    (hs : zz43 c s) (hu : zz43 c zz249)
    (hsm : ∀ x, d (s x) = c x) (hum : ∀ x, d (zz249 x) = c x) : s = zz249 := by
  have ord (p : Equiv.Perm (Fin n)) (hp : zz43 c p)
      (hm : ∀ x, d (p x) = c x) (t : Fin m) :
      StrictMono (zz44 p hm t) := fun x y h => hp t x.2 y.2 h
  apply Equiv.ext
  intro x
  let es : {i // c i = c x} ≃o {i // d i = c x} :=
    { toEquiv := zz44 s hsm (c x), map_rel_iff' := (ord s hs hsm _).le_iff_le }
  let eu : {i // c i = c x} ≃o {i // d i = c x} :=
    { toEquiv := zz44 zz249 hum (c x), map_rel_iff' := (ord zz249 hu hum _).le_iff_le }
  have he := congrArg (fun e : {i // c i = c x} ≃o {i // d i = c x} =>
    ((e ⟨x,rfl⟩).val : Fin n)) (Subsingleton.elim es eu)
  exact he

abbrev zz48 (c : zz42 n m) := {s : Equiv.Perm (Fin n) // zz43 c s}
abbrev zz49 (c : zz42 n m) := {τ : Equiv.Perm (Fin n) // c ∘ τ = c}

private def zz50 (c : zz42 n m) (p : zz48 c × zz49 c) :=
  p.2.val.trans p.1.val

private theorem zz51 (c : zz42 n m) (p : zz48 c × zz49 c) (x : Fin n) :
    (c ∘ (zz50 c p).symm) (p.1.val x) = c x := by
  have hs := congrFun p.2.2 (p.2.val.symm x)
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at hs
  simpa [zz50] using hs.symm

noncomputable def zz52 (c : zz42 n m) :
    zz48 c × zz49 c ≃ Equiv.Perm (Fin n) := by
  apply Equiv.ofBijective (zz50 c)
  constructor
  · intro p q he
    have hq (x : Fin n) : (c ∘ (zz50 c p).symm) (q.1.val x) = c x := by
      rw [he]; exact zz51 c q x
    have hs := zz47 p.1.2 q.1.2 (zz51 c p) hq
    apply Prod.ext (Subtype.ext hs)
    apply Subtype.ext
    apply Equiv.ext
    intro x
    have hh := Equiv.congr_fun he x
    change p.1.val (p.2.val x) = q.1.val (q.2.val x) at hh
    rw [hs] at hh
    exact q.1.val.injective hh
  · intro π
    let d : zz42 n m := c ∘ π.symm
    have hm (x : Fin n) : d (π x) = c x := by simp [d]
    obtain ⟨s,hs,hsd⟩ := zz46 π hm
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

theorem zz53 (c : zz42 n m) :
    Nat.card (zz48 c) * (∏ t : Fin m, (Fintype.card {x // c x = t}).factorial) =
    n.factorial := by
  classical
  have h := Nat.card_congr (zz52 c)
  rw [Nat.card_prod] at h
  simpa [zz49, Nat.card_eq_fintype_card, DomMulAct.stabilizer_card, Fintype.card_perm] using h

end Z

namespace Z

def Block.cell (b : Block) := Set.Ico b.lo b.hi

theorem zz54 (a : ℕ) (xs : List (ℕ × Bool)) :
    ∀ b ∈ zz36 a xs, b.hi ≤ a + zz37 xs := by
  induction xs generalizing a with
  | nil => simp [zz36]
  | cons x xs ih =>
    rcases x with ⟨w,m⟩
    intro b hb
    change b ∈ _ :: zz36 (a+w) xs at hb
    rcases List.mem_cons.mp hb with rfl | hb
    · simp [zz37]
    · simpa [zz37, Nat.add_assoc] using ih (a+w) b hb

theorem zz55 (a : ℕ) (xs : List (ℕ × Bool)) (j : ℕ)
    (hlo : a ≤ j) (hhi : j < a + zz37 xs) :
    ∃! t : Fin (zz36 a xs).length, j ∈ ((zz36 a xs).get t).cell := by
  induction xs generalizing a with
  | nil => simp [zz37] at hhi; omega
  | cons x xs ih =>
    obtain ⟨w,m⟩ := x
    let rest := zz36 (a+w) xs
    let head : Block := ⟨a,a+w,m⟩
    change ∃! t : Fin (rest.length+1), j ∈ ((head :: rest).get t).cell
    by_cases h : j < a+w
    · refine ⟨0, ⟨hlo,h⟩, ?_⟩
      intro t
      refine Fin.cases (fun _ => rfl) (fun k hk => ?_) t
      have hb := zz40 (a+w) xs (rest.get k) (List.get_mem ..)
      change j ∈ (rest.get k).cell at hk
      have := hk.1
      omega
    · have hj : j < (a+w)+zz37 xs := by simpa [zz37, Nat.add_assoc] using hhi
      obtain ⟨k,hk,hu⟩ := ih (a+w) (by omega) hj
      refine ⟨k.succ, hk, ?_⟩
      intro t
      refine Fin.cases (fun h0 => ?_) (fun s hs => congrArg Fin.succ (hu s hs)) t
      change j ∈ head.cell at h0
      exact False.elim (h h0.2)

private noncomputable def zz56 {n : ℕ} (bs : List Block)
    (hc : ∀ i : Fin n, ∃! t : Fin bs.length, i.val ∈ (bs.get t).cell) :
    zz42 n bs.length := fun i => Classical.choose (hc i)

private theorem zz57 {n : ℕ} {bs : List Block}
    (hc : ∀ i : Fin n, ∃! t : Fin bs.length, i.val ∈ (bs.get t).cell)
    (i : Fin n) (t : Fin bs.length) : zz56 bs hc i = t ↔ i.val ∈ (bs.get t).cell := by
  have h := Classical.choose_spec (hc i)
  exact ⟨fun he => he ▸ h.1, fun ht => (h.2 _ ht).symm⟩

private def zz58 {n : ℕ} {bs : List Block}
    (hc : ∀ i : Fin n, ∃! t : Fin bs.length, i.val ∈ (bs.get t).cell)
    (t : Fin bs.length) (hh : (bs.get t).hi ≤ n) :
    {i // zz56 bs hc i = t} ≃ Fin ((bs.get t).hi-(bs.get t).lo) where
  toFun i :=
    let h := (zz57 hc i.val t).mp i.2
    ⟨i.val.val-(bs.get t).lo, by obtain ⟨h₁,h₂⟩ := h; omega⟩
  invFun k :=
    let a := (bs.get t).lo
    let i : Fin n := ⟨a+k.val, by have := k.isLt; change (bs.get t).lo + k.val < n; omega⟩
    ⟨i, (zz57 hc i t).mpr ⟨Nat.le_add_right _ _,
      by have := k.isLt; change (bs.get t).lo + k.val < (bs.get t).hi; omega⟩⟩
  left_inv i := by
    apply Subtype.ext
    apply Fin.ext
    change (bs.get t).lo + (i.val.val - (bs.get t).lo) = i.val.val
    have h := ((zz57 hc i.val t).mp i.2).1
    omega
  right_inv k := by apply Fin.ext; simp

private noncomputable def zz59 {n : ℕ} {bs : List Block}
    (hc : ∀ i : Fin n, ∃! t : Fin bs.length, i.val ∈ (bs.get t).cell)
    (hh : ∀ b ∈ bs, b.hi ≤ n) (hm : ∀ b ∈ bs, b.marked = false) :
    zz48 (zz56 bs hc) ≃ zz33 n bs := by
  let q := fun f : {f // zz20 n f} => ∀ b ∈ bs, Block.holds b f.val
  refine Equiv.trans ((zz24 n).subtypeEquiv (q := q) ?_)
    (Equiv.subtypeSubtypeEquivSubtypeInter (zz20 n) (fun f => ∀ b ∈ bs, Block.holds b f))
  intro σ
  change zz43 (zz56 bs hc) σ ↔ ∀ b ∈ bs, b.holds (zz21 σ)
  constructor
  · intro hs b hb
    obtain ⟨t,rfl⟩ := List.mem_iff_get.mp hb
    refine ⟨?_, fun ht => by rw [hm _ hb] at ht; contradiction⟩
    intro i hi j hj hij
    have hib : i < n := lt_of_lt_of_le hi.2 (hh _ hb)
    have hjb : j < n := lt_of_lt_of_le hj.2 (hh _ hb)
    have hz := hs t ((zz57 hc ⟨i,hib⟩ t).mpr hi) ((zz57 hc ⟨j,hjb⟩ t).mpr hj)
      (show (⟨i,hib⟩ : Fin n) < ⟨j,hjb⟩ from hij)
    simp only [zz21, dif_pos hib, dif_pos hjb]
    exact hz
  · intro h t i hi j hj hij
    have hz := (h (bs.get t) (List.get_mem ..)).1 ((zz57 hc i t).mp hi)
      ((zz57 hc j t).mp hj) (show i.val < j.val from hij)
    simp only [zz21, dif_pos i.isLt, dif_pos j.isLt] at hz
    exact hz

theorem zz60 {n : ℕ} {bs : List Block}
    (hc : ∀ i : Fin n, ∃! t : Fin bs.length, i.val ∈ (bs.get t).cell)
    (hh : ∀ b ∈ bs, b.hi ≤ n) (hm : ∀ b ∈ bs, b.marked = false) :
    Nat.card (zz33 n bs) *
      (∏ t : Fin bs.length, ((bs.get t).hi-(bs.get t).lo).factorial) = n.factorial := by
  classical
  rw [← Nat.card_congr (zz59 hc hh hm)]
  convert zz53 (zz56 bs hc) using 2
  apply Finset.prod_congr rfl
  intro t _
  have he := Fintype.card_congr (zz58 hc t (hh _ (List.get_mem ..)))
  rw [Fintype.card_fin] at he
  rw [he]

theorem zz61 (a : ℕ) (xs : List (ℕ × Bool)) :
    (∏ t : Fin (zz36 a xs).length,
      (((zz36 a xs).get t).hi-((zz36 a xs).get t).lo).factorial) =
      (xs.map fun x => x.1.factorial).prod := by
  induction xs generalizing a with
  | nil => simp [zz36]
  | cons x xs ih =>
    rcases x with ⟨w,m⟩
    let b : Block := ⟨a,a+w,m⟩
    let rest := zz36 (a+w) xs
    change (∏ t : Fin (rest.length+1),
      (((b::rest).get t).hi-((b::rest).get t).lo).factorial) = _
    rw [Fin.prod_univ_succ]
    change (a+w-a).factorial * _ = w.factorial * _
    rw [Nat.add_sub_cancel_left]
    exact congrArg (w.factorial * ·) (ih (a+w))

theorem zz62 (a : ℕ) (xs : List (ℕ × Bool)) :
    ∀ b ∈ zz36 a (xs.map zz38), b.marked = false := by
  induction xs generalizing a with
  | nil => simp [zz36]
  | cons x xs ih =>
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · rfl
    · exact ih _ _ hb

/-- Exact intersection count used in fixed-point inclusion-exclusion. -/
theorem zz63 (xs : List (ℕ × Bool)) (hw : ∀ x ∈ xs, x.2 = true → 0 < x.1) :
    Nat.card (zz33 (zz37 xs) (zz36 0 xs)) *
      ((xs.map zz38).map fun x => x.1.factorial).prod =
    (zz37 (xs.map zz38)).factorial := by
  have hd := zz41 xs 0 [] (by simp) hw
  simp only [Nat.zero_add, List.nil_append] at hd
  rw [hd, ← zz61 0]
  apply zz60
  · intro i
    exact zz55 0 _ i.val (by omega) (by simp)
  · intro b hb
    simpa using zz54 0 _ b hb
  · exact zz62 0 xs

end Z

namespace Z
open Polynomial

/-- Replace each monomial t^j by j!, extending additively over rational coefficients. -/
noncomputable def zz64 : ℚ[X] →+ ℚ where
  toFun p := p.sum (fun j c => c * j.factorial)
  map_zero' := by simp
  map_add' p q := sum_add_index _ _ _ (by simp) (by intros; ring)

noncomputable def zz65 (j : ℕ) : ℚ[X] := monomial j (j.factorial : ℚ)⁻¹

private theorem zz66 (xs : List (ℕ × Bool)) :
    (xs.map fun x => zz65 x.1).prod = monomial (zz37 xs)
      (((xs.map fun x => x.1.factorial).prod : ℕ) : ℚ)⁻¹ := by
  induction xs with
  | nil => simp [zz37]
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    simp [zz65, zz37, monomial_mul_monomial, mul_comm]

theorem zz67 (xs : List (ℕ × Bool)) (hw : ∀ x ∈ xs, x.2 = true → 0 < x.1) :
    (Nat.card (zz33 (zz37 xs) (zz36 0 xs)) : ℚ) =
      zz64 (((xs.map zz38).map fun x => zz65 x.1).prod) := by
  rw [zz66]
  change _ = (monomial _ _ : ℚ[X]).sum (fun j c => c * (j.factorial : ℚ))
  rw [sum_monomial_index _ _ (by simp)]
  have he := zz63 xs hw
  have hprod (ys : List (ℕ × Bool)) : 0 < (ys.map fun x => x.1.factorial).prod := by
    induction ys with
    | nil => decide
    | cons y ys ih => exact Nat.mul_pos (Nat.factorial_pos _) ih
  let D : ℕ := ((xs.map zz38).map fun x => x.1.factorial).prod
  have hp : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hprod (xs.map zz38)))
  rw [← div_eq_inv_mul, eq_div_iff hp]
  exact_mod_cast he

end Z

namespace Z

def zz68 {ι : Type*} {A : Type*} [Sub A] :
    List ι → (List (ι × Bool) → A) → A
  | [], F => F []
  | i::is, F => zz68 is (fun t => F ((i,false)::t)) -
      zz68 is (fun t => F ((i,true)::t))

theorem zz69 {ι A : Type*} [Sub A] (is : List ι)
    (F G : List (ι × Bool) → A) (h : ∀ ts, ts.map Prod.fst = is → F ts = G ts) :
    zz68 is F = zz68 is G := by
  induction is generalizing F G with
  | nil => exact h [] rfl
  | cons i is ih =>
    simp only [zz68]
    exact congrArg₂ (· - ·)
      (ih _ _ (fun ts hts => h ((i,false)::ts) (by simp [hts])))
      (ih _ _ (fun ts hts => h ((i,true)::ts) (by simp [hts])))

noncomputable def zz70 {α : Type*} [Fintype α] (P : α → Prop) : ℚ := by
  classical
  exact Nat.cast (Finset.univ.filter P).card

theorem zz71 {α : Type*} [Fintype α] {P Q : α → Prop}
    (h : ∀ x, P x ↔ Q x) : zz70 P = zz70 Q := by
  rw [show P = Q from funext fun x => propext (h x)]

theorem zz72 (n : ℕ) (P : (ℕ → ℕ) → Prop) :
    zz70 (fun σ : Equiv.Perm (Fin n) => P (zz21 σ)) =
      (Nat.card {f // zz20 n f ∧ P f} : ℚ) := by
  classical
  let e := ((zz24 n).subtypeEquiv (p := fun σ => P (zz21 σ))
    (q := fun f => P f.val) (fun _ => Iff.rfl)).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter (zz20 n) P)
  have h := Nat.card_congr e
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
  unfold zz70
  exact_mod_cast h

theorem zz73 {α : Type*} [Fintype α] (P Q : α → Prop) :
    zz70 (fun x => P x ∧ ¬Q x) = zz70 P - zz70 (fun x => P x ∧ Q x) := by
  classical
  let s := Finset.univ.filter P
  have h := Finset.card_filter_add_card_filter_not (s := s) Q
  unfold zz70
  dsimp [s] at h
  simp only [Finset.filter_filter] at h
  rw [eq_sub_iff_add_eq, add_comm, ← Nat.cast_add]
  apply congrArg (Nat.cast : ℕ → ℚ)
  convert! h using 3 <;> ext x <;> simp

theorem zz74 {ι α : Type*} [Fintype α] (is : List ι)
    (B : ι → α → Prop) (P : α → Prop) :
    zz70 (fun x => P x ∧ ∀ i ∈ is, ¬B i x) = zz68 is (fun ts =>
      zz70 (fun x => P x ∧ ∀ t ∈ ts, t.2 = true → B t.1 x)) := by
  induction is generalizing P with
  | nil => simp [zz68]
  | cons i is ih =>
    let Q := fun x => P x ∧ ∀ j ∈ is, ¬B j x
    have h₁ : zz70 (fun x => P x ∧ ∀ j ∈ i::is, ¬B j x) =
        zz70 (fun x => Q x ∧ ¬B i x) := by
      apply zz71
      intro x
      simp only [Q, List.forall_mem_cons]
      tauto
    have h₂ : zz70 (fun x => Q x ∧ B i x) =
        zz70 (fun x => (P x ∧ B i x) ∧ ∀ j ∈ is, ¬B j x) := by
      apply zz71
      intro x
      dsimp [Q]
      tauto
    rw [h₁, zz73, h₂, ih (fun x => P x ∧ B i x)]
    change zz70 (fun x => P x ∧ ∀ j ∈ is, ¬B j x) - _ = _
    rw [ih P]
    simp only [zz68, List.forall_mem_cons, Bool.false_eq_true, false_implies,
      true_implies, true_and]
    congr 1
    apply zz69
    intro ts _
    apply zz71
    intro x
    tauto

open Polynomial

/-- Evaluate the signed choices without enumerating subsets. -/
theorem zz75 (ws : List ℕ) (p : ℚ[X]) :
    zz68 ws (fun ts => zz64 (p * ((ts.map zz38).map fun x => zz65 x.1).prod)) =
    zz64 (p * (ws.map fun w => zz65 w - zz65 (w-1)).prod) := by
  induction ws generalizing p with
  | nil => simp [zz68]
  | cons w ws ih =>
    simp only [zz68, List.map_cons, List.prod_cons]
    change zz68 ws (fun ts => zz64 (p * (zz65 w *
        ((ts.map zz38).map fun x => zz65 x.1).prod))) -
      zz68 ws (fun ts => zz64 (p * (zz65 (w-1) *
        ((ts.map zz38).map fun x => zz65 x.1).prod))) = _
    simp_rw [← mul_assoc]
    rw [ih, ih, ← map_sub]
    congr 1
    ring

end Z

namespace Z

def zz76 (ts : List (Block × Bool)) : List (ℕ × Bool) :=
  ts.map fun t => (t.1.hi - t.1.lo, t.2)

def zz77 (t : Block × Bool) : Block := { t.1 with marked := t.2 }

theorem zz78 (a : ℕ) (xs : List (ℕ × Bool)) (ts : List (Block × Bool))
    (ht : ts.map Prod.fst = zz36 a xs) :
    zz36 a (zz76 ts) = ts.map zz77 ∧
    (zz76 ts).map Prod.fst = xs.map Prod.fst := by
  induction xs generalizing a ts with
  | nil =>
    have he : ts = [] := List.map_eq_nil_iff.mp ht
    simp [he, zz76, zz36]
  | cons x xs ih =>
    rcases x with ⟨w,m⟩
    cases ts with
    | nil => simp [zz36] at ht
    | cons t ts =>
      rcases t with ⟨b,z⟩
      simp only [List.map_cons, zz36, List.cons.injEq] at ht
      obtain ⟨rfl,ht⟩ := ht
      have h := ih (a+w) ts ht
      simpa only [zz76, List.map_cons, zz36, Nat.add_sub_cancel_left, zz77,
        List.cons.injEq, true_and] using h

theorem zz79 {α β γ : Type*} [Sub γ] (xs : List α) (g : α → β)
    (F : List (β × Bool) → γ) :
    zz68 (xs.map g) F =
      zz68 xs (fun ts => F (ts.map fun t => (g t.1, t.2))) := by
  induction xs generalizing F with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, zz68]
    rw [ih, ih]

def zz80 (b : Block) (f : ℕ → ℕ) : Prop := ∃ i ∈ b.cell, f i = i

theorem zz81 (ts : List (Block × Bool)) (f : ℕ → ℕ) :
    ((∀ b ∈ ts.map Prod.fst, StrictMonoOn f b.cell) ∧
      ∀ t ∈ ts, t.2 = true → zz80 t.1 f) ↔
    ∀ b ∈ ts.map zz77, b.holds f := by
  simp only [List.forall_mem_map, zz77, Block.holds, Block.cell, zz80, forall_and]

open Polynomial

set_option maxHeartbeats 1800000 in
/-- Count permutations with no fixed point and with ascents within each prescribed run. -/
theorem zz82 (ws : List ℕ) (hpos : ∀ w ∈ ws, 0 < w) :
    let xs := ws.map fun w => (w,false)
    let bs := zz36 0 xs
    let n := zz37 xs
    zz70 (fun σ : Equiv.Perm (Fin n) =>
      (∀ b ∈ bs, StrictMonoOn (zz21 σ) b.cell) ∧
      ∀ b ∈ bs, ¬ zz80 b (zz21 σ)) =
    zz64 ((ws.map fun w => zz65 w - zz65 (w-1)).prod) := by
  intro xs bs n
  let P := fun σ : Equiv.Perm (Fin n) => ∀ b ∈ bs, StrictMonoOn (zz21 σ) b.cell
  let B := fun b (σ : Equiv.Perm (Fin n)) => zz80 b (zz21 σ)
  change zz70 (fun σ => P σ ∧ ∀ b ∈ bs, ¬B b σ) = _
  rw [zz74 bs B P]
  have hbase : xs.map Prod.fst = ws := by simp [xs, List.map_map, Function.comp_def]
  have hwidths : bs.map (fun b => b.hi-b.lo) = ws := by
    have ht : (bs.map fun b => (b,false)).map Prod.fst = zz36 0 xs := by
      simp [bs, List.map_map, Function.comp_def]
    have := (zz78 0 xs _ ht).2.trans hbase
    simpa [zz76, List.map_map, Function.comp_def] using this
  calc
    _ = zz68 bs (fun ts => zz64
        ((((zz76 ts).map zz38).map fun x => zz65 x.1).prod)) := by
      apply zz69
      intro ts ht
      have ht' : ts.map Prod.fst = zz36 0 xs := ht
      obtain ⟨hc, hw⟩ := zz78 0 xs ts ht'
      have hsize : zz37 (zz76 ts) = n := congrArg List.sum hw
      have hpos' (x) (hx : x ∈ zz76 ts) (_ : x.2 = true) : 0 < x.1 := by
        apply hpos
        rw [← hbase, ← hw]
        exact List.mem_map_of_mem hx
      rw [← zz67 (zz76 ts) hpos', hsize, hc]
      calc
        _ = zz70 (fun σ : Equiv.Perm (Fin n) => ∀ b ∈ ts.map zz77, b.holds (zz21 σ)) := by
          apply zz71
          intro σ
          simpa only [P,B,ht] using zz81 ts (zz21 σ)
        _ = _ := zz72 n (fun f => ∀ b ∈ ts.map zz77, b.holds f)
    _ = _ := by
      have hm := zz79 bs (fun b => b.hi-b.lo)
        (fun ts => zz64 (((ts.map zz38).map fun x => zz65 x.1).prod))
      rw [hwidths] at hm
      exact hm.symm.trans (by simpa using zz75 ws 1)

end Z

namespace Z

/-- A failed descent between consecutive ascending runs merges the two runs. -/
theorem zz83 {f : ℕ → ℕ} {l k r : ℕ} (hl : l < k) (hr : k < r) :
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

def zz84 (f : ℕ → ℕ) (a : ℕ) : List ℕ → Prop
  | [] => True
  | w::ws => StrictMonoOn f (Set.Ico a (a+w)) ∧ zz84 f (a+w) ws

/-- Descents at precisely the separators that still require one. -/
def zz85 (f : ℕ → ℕ) (a w : ℕ) : List ℕ → Prop
  | [] => True
  | v::vs => f (a+w) < f (a+w-1) ∧ zz85 f (a+w) v vs

def zz86 (f : ℕ → ℕ) (pre : List ℕ) (w : ℕ) (ws : List ℕ) : Prop :=
  zz84 f 0 (pre ++ w::ws) ∧ zz85 f pre.sum w ws

theorem zz87 (f : ℕ → ℕ) (a : ℕ) (xs ys : List ℕ) :
    zz84 f a (xs ++ ys) ↔ zz84 f a xs ∧ zz84 f (a+xs.sum) ys := by
  induction xs generalizing a with
  | nil => simp [zz84]
  | cons x xs ih => simp [zz84, ih, Nat.add_assoc, and_assoc]

theorem zz88 {f : ℕ → ℕ} (hf : Function.Injective f) (pre : List ℕ)
    {w v : ℕ} (hw : 0 < w) (hv : 0 < v) (vs : List ℕ) :
    zz86 f (pre ++ [w]) v vs ∧ ¬ (f (pre.sum+w) < f (pre.sum+w-1)) ↔
      zz86 f pre (w+v) vs := by
  let k := pre.sum+w
  have hne : f k ≠ f (k-1) := fun he => (show k ≠ k-1 by dsimp [k]; omega) (hf he)
  have hcross : ¬ f k < f (k-1) ↔ f (k-1) < f k := by omega
  have hm := zz83 (f := f) (l := pre.sum) (k := k) (r := k+v)
    (by dsimp [k]; omega) (by omega)
  simp only [zz86, zz87, List.sum_append, List.sum_singleton, zz84,
    and_true, Nat.zero_add]
  dsimp [k] at hcross hm
  rw [← Nat.add_assoc pre.sum w v, hm, hcross]
  have hd : zz85 f (pre.sum+w) v vs ↔ zz85 f pre.sum (w+v) vs := by
    cases vs <;> simp [zz85, Nat.add_assoc]
  tauto

theorem zz89 (f : ℕ → ℕ) (pre : List ℕ) (w v : ℕ) (vs : List ℕ) :
    zz86 f pre w (v::vs) ↔
      zz86 f (pre ++ [w]) v vs ∧ f (pre.sum+w) < f (pre.sum+w-1) := by
  simp only [zz86, List.append_assoc, List.singleton_append, zz85,
    List.sum_append, List.sum_singleton]
  tauto

noncomputable def zz90 (n : ℕ) (pre : List ℕ) (w : ℕ) (ws : List ℕ) : ℚ :=
  zz70 (fun σ : Equiv.Perm (Fin n) => (∀ i < n, zz21 σ i ≠ i) ∧
    zz86 (zz21 σ) pre w ws)

theorem zz91 (n : ℕ) (pre : List ℕ) {w v : ℕ} (hw : 0 < w) (hv : 0 < v)
    (vs : List ℕ) :
    zz90 n pre w (v::vs) = zz90 n (pre ++ [w]) v vs - zz90 n pre (w+v) vs := by
  let P := fun σ : Equiv.Perm (Fin n) => (∀ i < n, zz21 σ i ≠ i) ∧
    zz86 (zz21 σ) (pre ++ [w]) v vs
  let B := fun σ : Equiv.Perm (Fin n) =>
    ¬ zz21 σ (pre.sum+w) < zz21 σ (pre.sum+w-1)
  calc
    _ = zz70 (fun σ => P σ ∧ ¬B σ) := by
      apply zz71
      intro σ
      dsimp only [P,B]
      rw [zz89]
      tauto
    _ = zz70 P - zz70 (fun σ => P σ ∧ B σ) := zz73 P B
    _ = _ := by
      apply congrArg (zz70 P - ·)
      apply zz71
      intro σ
      dsimp only [P,B]
      rw [and_assoc, zz88 (zz22 σ).1 pre hw hv vs]

end Z

namespace Z
open Polynomial

def zz92 (ws : List ℕ) := ws.map fun w => (w,false)

theorem zz93 (ws : List ℕ) : zz37 (zz92 ws) = ws.sum := by
  simp [zz92, zz37, List.map_map, Function.comp_def]

theorem zz94 (a : ℕ) (ws : List ℕ) (f : ℕ → ℕ) :
    (∀ b ∈ zz36 a (zz92 ws), StrictMonoOn f b.cell) ↔ zz84 f a ws := by
  induction ws generalizing a with
  | nil => simp [zz92, zz36, zz84]
  | cons w ws ih =>
    change (∀ b ∈ _ :: zz36 (a+w) (zz92 ws), StrictMonoOn f b.cell) ↔ _
    rw [List.forall_mem_cons, ih]
    rfl

theorem zz95 (ws : List ℕ) (f : ℕ → ℕ) :
    (∀ b ∈ zz36 0 (zz92 ws), ¬zz80 b f) ↔ ∀ i < ws.sum, f i ≠ i := by
  constructor
  · intro h i hi he
    obtain ⟨t,ht,_⟩ := zz55 0 (zz92 ws) i (by omega)
      (by simpa only [Nat.zero_add, zz93] using hi)
    exact h _ (List.get_mem ..) ⟨i,ht,he⟩
  · rintro h b hb ⟨i,hi,he⟩
    have hbound := zz54 0 (zz92 ws) b hb
    rw [Nat.zero_add, zz93] at hbound
    exact h i (lt_of_lt_of_le hi.2 hbound) he

noncomputable def zz96 (w : ℕ) : ℚ[X] := zz65 w - zz65 (w-1)

theorem zz97 (pre : List ℕ) (w : ℕ)
    (hp : ∀ k ∈ pre ++ [w], 0 < k) :
    zz90 (pre ++ [w]).sum pre w [] = zz64 (((pre ++ [w]).map zz96).prod) := by
  let ws := pre ++ [w]
  have he := zz82 ws hp
  change zz70 (fun σ : Equiv.Perm (Fin (zz37 (zz92 ws))) =>
    (∀ b ∈ zz36 0 (zz92 ws), StrictMonoOn (zz21 σ) b.cell) ∧
    ∀ b ∈ zz36 0 (zz92 ws), ¬zz80 b (zz21 σ)) = _ at he
  rw [zz93] at he
  refine Eq.trans ?_ he
  apply zz71
  intro σ
  rw [zz94, zz95]
  change (_ ∧ zz84 _ 0 ws ∧ True) ↔ _
  tauto

noncomputable def zz98 (w : ℕ) : List ℕ → ℚ[X]
  | [] => zz96 w
  | v::vs => zz96 w * zz98 v vs - zz98 (w+v) vs

theorem zz99 (pre : List ℕ) (w : ℕ) (ws : List ℕ) (n : ℕ)
    (hn : n = (pre ++ w::ws).sum) (hp : ∀ k ∈ pre ++ w::ws, 0 < k) :
    zz90 n pre w ws = zz64 ((pre.map zz96).prod * zz98 w ws) := by
  induction ws generalizing pre w with
  | nil =>
    subst n
    simpa [List.map_append, zz98] using zz97 pre w hp
  | cons v vs ih =>
    have hw : 0 < w := hp _ (by simp)
    have hv : 0 < v := hp _ (by simp)
    rw [zz91 n pre hw hv vs]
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
    simp [zz98, List.map_append, mul_sub, mul_assoc]

end Z

namespace Z

def zz100 (f : ℕ → ℕ) (a : ℕ) (up : Bool) : Prop :=
  if up then f a < f (a+1) else f (a+1) < f a

def zz101 (f : ℕ → ℕ) (a : ℕ) (up : Bool) : ℕ → Prop
  | 0 => True
  | e+1 => zz100 f a up ∧ zz101 f (a+1) (!up) e

def zz102 (f : ℕ → ℕ) (a w : ℕ) (ws : List ℕ) : Prop :=
  zz84 f a (w::ws) ∧ zz85 f a w ws

theorem zz103 (f : ℕ → ℕ) (a w v : ℕ) (vs : List ℕ) :
    zz102 f a w (v::vs) ↔ StrictMonoOn f (Set.Ico a (a+w)) ∧
      f (a+w) < f (a+w-1) ∧ zz102 f (a+w) v vs := by
  simp only [zz102, zz84, zz85]
  tauto

theorem zz104 (f : ℕ → ℕ) (a : ℕ) : StrictMonoOn f (Set.Ico a (a+1)) := by
  rintro i ⟨hi,hi'⟩ j ⟨hj,hj'⟩ hij
  omega

theorem zz105 (f : ℕ → ℕ) (a : ℕ) :
    StrictMonoOn f (Set.Ico a (a+2)) ↔ f a < f (a+1) := by
  constructor
  · intro h
    exact h ⟨le_rfl,by omega⟩ ⟨by omega,by omega⟩ (by omega)
  · rintro h i ⟨hi,hi'⟩ j ⟨hj,hj'⟩ hij
    have hi : i = a := by omega
    have hj : j = a+1 := by omega
    simpa only [hi,hj] using h

theorem zz106 (f : ℕ → ℕ) (a n : ℕ) (tailOne : Bool) :
    zz102 f a 2 (List.replicate n 2 ++ (if tailOne then [1] else [])) ↔
      zz101 f a true (2*n+1+tailOne.toNat) := by
  induction n generalizing a with
  | zero =>
    cases tailOne <;> simp [zz102, zz84, zz85, zz101, zz100, zz104, zz105]
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, zz103, zz105, ih]
    rw [show 2*(n+1)+1+tailOne.toNat = (2*n+1+tailOne.toNat)+1+1 by omega]
    simp [zz101, zz100]

theorem zz107 (f : ℕ → ℕ) (n : ℕ) :
    zz102 f 0 1 (List.replicate n 2 ++ [1]) ↔ zz101 f 0 false (2*n+1) := by
  cases n with
  | zero => simp [zz102, zz84, zz85, zz101, zz100, zz104]
  | succ n =>
    rw [List.replicate_succ, List.cons_append, zz103]
    have h := zz106 f 1 n true
    simp only [if_true, Bool.toNat_true] at h
    rw [show 2*(n+1)+1 = (2*n+1+1)+1 by omega]
    simpa [zz101, zz100, zz104] using and_congr_right (a := f 1 < f 0) (fun _ => h)

theorem zz108 (f : ℕ → ℕ) (a e : ℕ) (up : Bool) :
    zz101 f a up e ↔ ∀ i < e, zz100 f (a+i) (if i%2 = 0 then up else !up) := by
  induction e generalizing a up with
  | zero => simp [zz101]
  | succ e ih =>
    rw [zz101, ih]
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

private theorem zz109 {N : ℕ} (σ : Equiv.Perm (Fin N)) (i j : Fin N)
    (hij : j.val = i.val + 1) (up : Bool) :
    zz100 (zz21 σ) i.val up ↔ (if up then σ i < σ j else σ j < σ i) := by
  unfold zz100
  rw [← hij]
  cases up <;> simp only [zz21, dif_pos i.isLt, dif_pos j.isLt] <;> rfl

theorem zz110 {N : ℕ} (σ : Equiv.Perm (Fin N)) (up : Bool) :
    zz101 (zz21 σ) 0 up (N-1) ↔
      ∀ i j : Fin N, j.val = i.val + 1 →
        (Even i.val → (if up then σ i < σ j else σ j < σ i)) ∧
        (Odd i.val → (if !up then σ i < σ j else σ j < σ i)) := by
  rw [zz108]
  simp only [Nat.zero_add]
  constructor
  · intro h i j hij
    have hj := j.isLt
    have hx := h i.val (by omega)
    constructor
    · rintro ⟨k,hk⟩
      rw [if_pos (show i.val%2 = 0 by omega)] at hx
      exact (zz109 σ i j hij up).mp hx
    · rintro ⟨k,hk⟩
      rw [if_neg (show i.val%2 ≠ 0 by omega)] at hx
      exact (zz109 σ i j hij (!up)).mp hx
  · intro h x hx
    let i : Fin N := ⟨x,by omega⟩
    let j : Fin N := ⟨x+1,by omega⟩
    have hh := h i j rfl
    split_ifs with hp
    · apply (zz109 σ i j rfl up).mpr
      exact hh.1 ⟨x/2,by change x = x/2+x/2; omega⟩
    · apply (zz109 σ i j rfl (!up)).mpr
      exact hh.2 ⟨x/2,by change x = 2*(x/2)+1; omega⟩

theorem zz111 {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    zz101 (zz21 σ) 0 true (N-1) ↔ UpDown σ := by
  simpa [UpDown] using zz110 σ true

theorem zz112 {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    zz101 (zz21 σ) 0 false (N-1) ↔ DownUp σ := by
  simpa [DownUp] using zz110 σ false

private theorem zz113 {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    (∀ i < N, zz21 σ i ≠ i) ↔ ∀ i, σ i ≠ i := by
  constructor
  · intro h i he
    apply h i.val i.isLt
    simpa only [zz21, dif_pos i.isLt] using congrArg Fin.val he
  · intro h x hx he
    apply h ⟨x,hx⟩
    apply Fin.ext
    simpa only [zz21, dif_pos hx] using he

theorem zz114 (n : ℕ) :
    zz90 (2*(n+1)) [] 2 (List.replicate n 2) = (b (2*(n+1)) : ℚ) := by
  classical
  trans zz70 (fun σ : Equiv.Perm (Fin (2*(n+1))) => UpDown σ ∧ ∀ i, σ i ≠ i)
  swap
  · unfold zz70 b
    congr 2; ext σ; simp
  apply zz71
  intro σ
  change (_ ∧ zz102 (zz21 σ) 0 2 (List.replicate n 2)) ↔ _
  have h := zz106 (zz21 σ) 0 n false
  simp only [Bool.false_eq_true, if_false, List.append_nil, Bool.toNat_false, Nat.add_zero] at h
  rw [zz113, h, ← show 2*(n+1)-1 = 2*n+1 by omega, zz111]
  exact and_comm

theorem zz115 (n : ℕ) :
    zz90 (2*(n+1)) [] 1 (List.replicate n 2 ++ [1]) = (a (2*(n+1)) : ℚ) := by
  classical
  trans zz70 (fun σ : Equiv.Perm (Fin (2*(n+1))) => DownUp σ ∧ ∀ i, σ i ≠ i)
  swap
  · unfold zz70 a
    congr 2; ext σ; simp
  apply zz71
  intro σ
  change (_ ∧ zz102 (zz21 σ) 0 1 (List.replicate n 2 ++ [1])) ↔ _
  rw [zz113, zz107, ← show 2*(n+1)-1 = 2*n+1 by omega, zz112]
  exact and_comm

end Z

namespace Z
open OMA.S_oeis_a129817

def zz116 (w : ℕ) : ℚ := (w.factorial : ℚ)⁻¹

noncomputable def zz117 (n : ℕ) (pre : List ℕ) (w : ℕ) (ws : List ℕ) : ℚ :=
  zz70 (fun σ : Equiv.Perm (Fin n) => zz86 (zz21 σ) pre w ws)

def zz118 (w : ℕ) : List ℕ → ℚ
  | [] => zz116 w
  | v::vs => zz116 w * zz118 v vs - zz118 (w+v) vs

theorem zz119 (n : ℕ) (pre : List ℕ) {w v : ℕ} (hw : 0 < w) (hv : 0 < v)
    (vs : List ℕ) : zz117 n pre w (v::vs) =
      zz117 n (pre ++ [w]) v vs - zz117 n pre (w+v) vs := by
  let P := fun σ : Equiv.Perm (Fin n) => zz86 (zz21 σ) (pre ++ [w]) v vs
  let B := fun σ : Equiv.Perm (Fin n) =>
    ¬ zz21 σ (pre.sum+w) < zz21 σ (pre.sum+w-1)
  calc
    _ = zz70 (fun σ => P σ ∧ ¬B σ) := by
      apply zz71
      intro σ
      dsimp only [P,B]
      rw [zz89, not_not]
    _ = _ := by
      rw [zz73]
      apply congrArg (zz70 P - ·)
      apply zz71
      intro σ
      exact zz88 (zz22 σ).1 pre hw hv vs

private theorem zz120 (a : ℕ) (ws : List ℕ) (b : Block)
    (hb : b ∈ zz36 a (zz92 ws)) : b.marked = false := by
  induction ws generalizing a with
  | nil => simp [zz92,zz36] at hb
  | cons w ws ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · rfl
    · exact ih _ hb

theorem zz121 (ws : List ℕ) :
    zz70 (fun σ : Equiv.Perm (Fin ws.sum) => zz84 (zz21 σ) 0 ws) =
      (ws.sum.factorial : ℚ) * (ws.map zz116).prod := by
  let xs := zz92 ws
  let bs := zz36 0 xs
  have hcount : zz70 (fun σ : Equiv.Perm (Fin ws.sum) => zz84 (zz21 σ) 0 ws) =
      (Nat.card (zz33 ws.sum bs) : ℚ) := by
    refine Eq.trans ?_ (zz72 ws.sum (fun f => ∀ b ∈ bs, b.holds f))
    apply zz71
    intro σ
    rw [← zz94]
    apply forall_congr'
    intro b
    apply forall_congr'
    intro hb
    simp only [Block.holds, zz120 _ _ _ hb, Bool.false_eq_true,
      false_implies, and_true, Block.cell]
  have hc := zz63 xs (by intro x hx h; obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hx; contradiction)
  have hid : xs.map zz38 = xs := by simp [xs,zz92,zz38,List.map_map, Function.comp_def]
  rw [hid, zz93] at hc
  have hd : (xs.map fun x => x.1.factorial) = ws.map Nat.factorial := by
    simp [xs,zz92,List.map_map, Function.comp_def]
  rw [hd] at hc
  have hprod (ys : List ℕ) : (ys.map zz116).prod = ((((ys.map Nat.factorial).prod : ℕ) : ℚ))⁻¹ := by
    induction ys with
    | nil => simp
    | cons w ws ih => simp only [List.map_cons,List.prod_cons, ih, zz116,Nat.cast_mul,
        mul_inv_rev]; ring
  rw [hcount,hprod ws,← div_eq_mul_inv]
  have hp (ys : List ℕ) : (0 : ℕ) < (ys.map Nat.factorial).prod := by
    induction ys with
    | nil => decide
    | cons w ws ih => exact Nat.mul_pos (Nat.factorial_pos _) ih
  apply (eq_div_iff (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hp ws)))).mpr
  exact_mod_cast hc

theorem zz122 (n : ℕ) (pre : List ℕ) (w : ℕ) (ws : List ℕ)
    (hn : n = (pre ++ w::ws).sum) (hp : ∀ k ∈ pre ++ w::ws, 0 < k) :
    zz117 n pre w ws = (n.factorial : ℚ) * (pre.map zz116).prod * zz118 w ws := by
  induction ws generalizing pre w with
  | nil =>
    subst n
    have he := zz121 (pre++[w])
    simpa [zz117, zz86,zz85,zz118,List.map_append,mul_assoc] using he
  | cons v vs ih =>
    have hw : 0 < w := hp _ (by simp)
    have hv : 0 < v := hp _ (by simp)
    rw [zz119 n pre hw hv vs]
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
    simp [zz118, List.map_append, mul_sub, mul_assoc]

def zz123 : ℕ → ℚ
  | 0 => 1
  | n+1 => zz118 2 (List.replicate n 2)

private def zz124 (N : ℕ) : Equiv.Perm (Equiv.Perm (Fin N)) where
  toFun σ := σ.trans Fin.revPerm
  invFun σ := σ.trans Fin.revPerm
  left_inv σ := by apply Equiv.ext; intro i; exact Fin.rev_rev _
  right_inv σ := by apply Equiv.ext; intro i; exact Fin.rev_rev _

private theorem zz125 (N : ℕ) :
    zz70 (fun σ : Equiv.Perm (Fin N) => UpDown σ) = (E N : ℚ) := by
  classical
  have h (σ : Equiv.Perm (Fin N)) : UpDown σ ↔ DownUp (zz124 N σ) := by
    have happ (i : Fin N) : zz124 N σ i = (σ i).rev := rfl
    unfold UpDown DownUp
    simp only [happ, Fin.rev_lt_rev]
  have hc := Fintype.card_congr ((zz124 N).subtypeEquiv h)
  rw [Fintype.card_subtype, Fintype.card_subtype] at hc
  unfold zz70 E
  apply congrArg (Nat.cast : ℕ → ℚ)
  convert! hc using 2

theorem zz126 (n : ℕ) :
    (E (2*(n+1)) : ℚ) = ((2*(n+1)).factorial : ℚ) * zz123 (n+1) := by
  rw [← zz125]
  let N := 2*(n+1)
  have hp := zz122 N [] 2 (List.replicate n 2)
    (by simp [N, List.sum_replicate, smul_eq_mul]; omega) (by simp)
  refine Eq.trans ?_ (by simpa [zz123, N] using hp)
  apply zz71
  intro σ
  change UpDown σ ↔ zz102 (zz21 σ) 0 2 (List.replicate n 2)
  have h := zz106 (zz21 σ) 0 n false
  simp only [if_false, Bool.false_eq_true, List.append_nil, Bool.toNat_false, Nat.add_zero] at h
  rw [h, ← show 2*(n+1)-1 = 2*n+1 by omega, zz111]

end Z

namespace Z

theorem zz127 (w n : ℕ) :
    zz118 w (List.replicate n 2) = ∑ k ∈ Finset.range (n+1),
      (-1:ℚ)^k * zz116 (w+2*k) * zz123 (n-k) := by
  induction n generalizing w with
  | zero => simp [zz118,zz123]
  | succ n ih =>
    conv_rhs => rw [Finset.sum_range_succ']
    rw [List.replicate_succ, zz118, ih (w+2)]
    simp only [pow_zero, one_mul, Nat.mul_zero, Nat.add_zero, Nat.sub_zero,
      Nat.succ_sub_succ_eq_sub, pow_succ, mul_neg_one, neg_mul]
    simp_rw [show ∀ k : ℕ, w+2*(k+1) = w+2+2*k by intro k; omega]
    rw [Finset.sum_neg_distrib]
    change zz116 w * zz123 (n+1) - _ = _
    ring

theorem zz128 (n : ℕ) :
    zz123 (n+1) = ∑ k ∈ Finset.range (n+1),
      (-1:ℚ)^k * (zz116 (2+2*k) * zz123 (n-k)) := by
  rw [zz123]
  simpa only [← mul_assoc] using zz127 2 n

/-- A finite decreasing alternating sum is squeezed by its first two truncations. -/
private theorem zz129 (m : ℕ) (f : ℕ → ℚ)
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

private theorem zz130 (k : ℕ) :
    3 * zz116 (2+2*(k+1)) ≤ zz116 (2+2*k) := by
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

theorem zz131 (n : ℕ) :
    0 < zz123 n ∧ zz123 n / 3 ≤ zz123 (n+1) ∧
      zz123 (n+1) ≤ zz123 n / 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => norm_num [zz123,zz118,zz116,Nat.factorial]
    | succ n =>
      have hn := ih n (by omega)
      have hpos : 0 < zz123 (n+1) := by linarith [hn.1,hn.2.1]
      let f := fun k => zz116 (2+2*k) * zz123 (n+1-k)
      have hfp (i : ℕ) (hi : i < n+2) : 0 ≤ f i := by
        have hs : 0 < zz123 (n+1-i) := by
          by_cases h : i = 0
          · simpa [h] using hpos
          · exact (ih _ (by omega)).1
        dsimp [f,zz116]
        positivity
      have hfd (i : ℕ) (hi : i+1 < n+2) : f (i+1) ≤ f i := by
        let t := n+1-(i+1)
        have ht : t < n+1 := by dsimp [t]; omega
        have hrec := ih t ht
        have hnon : 0 ≤ zz116 (2+2*(i+1)) := by dsimp [zz116]; positivity
        have hco := zz130 i
        have htop : 0 ≤ zz123 (t+1) := by linarith [hrec.1,hrec.2.1]
        change zz116 _ * zz123 t ≤ zz116 _ * zz123 (n+1-i)
        rw [show n+1-i = t+1 by dsimp [t]; omega]
        calc
          _ ≤ zz116 _ * (3*zz123 (t+1)) :=
            mul_le_mul_of_nonneg_left (by linarith [hrec.2.1]) hnon
          _ = (3*zz116 (2+2*(i+1))) * zz123 (t+1) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hco htop
      have htail := zz129 (n+1) (fun i => f (i+1)) (fun i hi => hfp _ (by omega))
        (fun i hi => hfd _ (by omega)) (hfp 1 (by omega))
      have he := zz128 (n+1)
      change zz123 (n+1+1) = ∑ k ∈ Finset.range (n+1+1), (-1:ℚ)^k * f k at he
      rw [Finset.sum_range_succ'] at he
      simp only [pow_succ, mul_neg_one, neg_mul, Finset.sum_neg_distrib, pow_zero, one_mul] at he
      have h0 : f 0 = zz123 (n+1) / 2 := by norm_num [f,zz116,Nat.factorial]; ring
      have h1 : f 1 = zz123 n / 24 := by norm_num [f,zz116,Nat.factorial]; ring
      rw [h1] at htail
      rw [h0] at he
      exact ⟨hpos, by linarith [hn.2.1,htail.2], by linarith [htail.1]⟩

end Z

namespace Z

def zz132 (n : ℕ) : ℚ := zz123 (n+1)/zz123 n
def zz133 (m k : ℕ) : ℚ := zz123 m / zz123 (m+k)

theorem zz134 (n : ℕ) : 1/3 ≤ zz132 n ∧ zz132 n ≤ 1/2 := by
  obtain ⟨hp, hl, hu⟩ := zz131 n
  exact ⟨(le_div_iff₀ hp).mpr (by linarith), (div_le_iff₀ hp).mpr (by linarith)⟩

theorem zz135 (m : ℕ) : zz133 m 0 = 1 := by
  simp [zz133, ne_of_gt (zz131 m).1]

theorem zz136 (m k : ℕ) :
    zz133 m (k+1) = zz133 m k * (zz132 (m+k))⁻¹ := by
  have h := (zz131 (m+k)).1
  unfold zz133 zz132
  rw [← Nat.add_assoc]
  field_simp

theorem zz137 (n : ℕ) : 0 ≤ (zz132 n)⁻¹ ∧ (zz132 n)⁻¹ ≤ 3 := by
  obtain ⟨lo,hi⟩ := zz134 n
  have hp : 0 < zz132 n := by linarith
  rw [inv_eq_one_div]
  exact ⟨by positivity,(div_le_iff₀ hp).mpr (by linarith)⟩

theorem zz138 (i j : ℕ) :
    |(zz132 i)⁻¹-(zz132 j)⁻¹| ≤ (9:ℚ)*|zz132 i - zz132 j| := by
  have h₁ := zz137 i
  have h₂ := zz137 j
  have hi : zz132 i ≠ 0 := by have := (zz134 i).1; linarith
  have hj : zz132 j ≠ 0 := by have := (zz134 j).1; linarith
  rw [show (zz132 i)⁻¹-(zz132 j)⁻¹ =
    ((zz132 i)⁻¹*(zz132 j)⁻¹)*(zz132 j-zz132 i) by field_simp]
  rw [abs_mul, abs_of_nonneg (mul_nonneg h₁.1 h₂.1),abs_sub_comm (zz132 j)]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  exact (mul_le_mul h₁.2 h₂.2 h₂.1 (by norm_num)).trans_eq (by norm_num)

theorem zz139 (m k : ℕ) : 0 ≤ zz133 m k ∧ zz133 m k ≤ 3^k := by
  induction k with
  | zero => simp [zz135]
  | succ k ih =>
    rw [zz136,pow_succ]
    have h := zz137 (m+k)
    exact ⟨mul_nonneg ih.1 h.1,mul_le_mul ih.2 h.2 h.1 (by positivity)⟩

/-- Adjacent inverse products inherit the worst of the enclosed adjacent ratio changes. -/
theorem zz140 (m k : ℕ) (d : ℚ) (hd : 0 ≤ d)
    (hp : ∀ i, m ≤ i → i < m+k → |zz132 (i+1)-zz132 i| ≤ d) :
    |zz133 (m+1) k - zz133 m k| ≤ (k:ℚ)*3^(k+1)*d := by
  induction k with
  | zero => simp [zz135]
  | succ k ih =>
    have hprev := ih (fun i hl hu => hp i hl (by omega))
    have hq := (zz138 (m+1+k) (m+k)).trans
      (mul_le_mul_of_nonneg_left (by simpa [Nat.add_right_comm] using hp (m+k) (by omega) (by omega)) (by norm_num))
    have hinv := zz137 (m+1+k)
    have hback := zz139 m k
    rw [zz136,zz136]
    calc
      _ = |(zz133 (m+1) k-zz133 m k)*(zz132 (m+1+k))⁻¹ +
          zz133 m k*((zz132 (m+1+k))⁻¹-(zz132 (m+k))⁻¹)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ ((k:ℚ)*3^(k+1)*d)*3 + 3^k*(9*d) := by
        rw [abs_mul,abs_mul,abs_of_nonneg hinv.1,abs_of_nonneg hback.1]
        exact add_le_add (mul_le_mul hprev hinv.2 hinv.1 (by positivity))
          (mul_le_mul hback.2 hq (abs_nonneg _) (by positivity))
      _ = _ := by push_cast; ring

end Z

namespace Z

def zz141 : ℚ := 4/5
private def zz142 (k : ℕ) : ℚ :=
  k * 3^(k+1) * (5/4:ℚ)^k * zz116 (2+2*k)

private theorem zz143 (m : ℕ) :
    zz116 (m+2) * ((m:ℚ)+1) * ((m:ℚ)+2) = zz116 m := by
  unfold zz116
  rw [Nat.factorial_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_mul]
  push_cast
  have hp : (0:ℚ) < m.factorial := by positivity
  field_simp; ring

private theorem zz144 (k : ℕ) : zz142 (k+2) ≤ zz142 (k+1)/4 := by
  let m := 2+2*(k+1)
  have hrec := zz143 m
  have h1 : 0 < (m:ℚ)+1 := by positivity
  have h2 : 0 < (m:ℚ)+2 := by positivity
  apply (le_of_mul_le_mul_right · (mul_pos h1 h2))
  unfold zz142
  rw [show 2+2*(k+2) = m+2 by dsimp [m]; omega]
  have hr : 0 ≤ zz116 m := by dsimp [zz116]; positivity
  have hnum : (15:ℚ)*((k:ℚ)+2) ≤ ((k:ℚ)+1)*((m:ℚ)+1)*((m:ℚ)+2) := by
    dsimp [m]
    push_cast
    nlinarith [sq_nonneg (k:ℚ),pow_nonneg (Nat.cast_nonneg (α:=ℚ) k) 3]
  have hscale : 0 ≤ (3:ℚ)^(k+2)*(5/4:ℚ)^(k+1)*zz116 m/4 := by positivity
  have hb := mul_le_mul_of_nonneg_right hnum hscale
  change _ ≤ _ * (((m:ℚ)+1)*((m:ℚ)+2))
  calc
    _ = (((k:ℚ)+2) * 3^(k+3) * (5/4:ℚ)^(k+2)) * zz116 m := by
      rw [← hrec]; push_cast; ring
    _ ≤ _ := by convert! hb using 1 <;> dsimp only [m] <;> push_cast <;> ring

private theorem zz145 (n : ℕ) : ∑ k ∈ Finset.range n, zz142 (k+1) ≤ 5/8 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ']
    have h := Finset.sum_le_sum (s := Finset.range n) (fun k _ => zz144 k)
    rw [← Finset.sum_div] at h
    have hc : zz142 1 = 15/32 := by norm_num [zz142, zz116, Nat.factorial]
    change _ + zz142 1 ≤ _
    rw [hc]
    linarith

private theorem zz146 (n : ℕ) : 3^(n+1)*zz116 (2+2*(n+1)) ≤
    (1/8:ℚ)*zz141^n := by
  induction n with
  | zero => norm_num [zz141,zz116,Nat.factorial]
  | succ n ih =>
    let m := 2+2*(n+1)
    have hr := zz143 m
    have hpos : 0 ≤ zz116 (m+2) := by dsimp [zz116]; positivity
    have hm : (4:ℚ) ≤ m := by exact_mod_cast (show 4 ≤ m by dsimp [m]; omega)
    have hf : 3*zz116 (m+2) ≤ zz141*zz116 m := by
      rw [← hr]; dsimp [zz141]
      have ha : 3 ≤ (4/5:ℚ)*((m:ℚ)+1)*((m:ℚ)+2) := by nlinarith [sq_nonneg (m:ℚ)]
      nlinarith [mul_le_mul_of_nonneg_right ha hpos]
    rw [show 2+2*(n+1+1) = m+2 by dsimp [m]; omega,pow_succ (3:ℚ),pow_succ zz141]
    have hg := mul_le_mul_of_nonneg_left hf (show 0 ≤ (3:ℚ)^(n+1) by positivity)
    have hh := mul_le_mul_of_nonneg_right ih (show 0 ≤ zz141 by norm_num [zz141])
    change 3^(n+1)*zz116 m * zz141 ≤ _ at hh
    nlinarith

theorem zz147 (n : ℕ) : zz132 n = ∑ k ∈ Finset.range (n+1),
    (-1:ℚ)^k * zz116 (2+2*k) * zz133 (n-k) k := by
  unfold zz132
  rw [zz128, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  rw [zz133, Nat.sub_add_cancel (by simpa using hk : k ≤ n)]
  ring

private def zz148 (n k : ℕ) := (-1:ℚ)^k * zz116 (2+2*k) * zz133 (n-k) k

theorem zz149 (n : ℕ) :
    |zz132 (n+1)-zz132 n| ≤ zz141^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hr0 : 0 ≤ zz141 := by norm_num [zz141]
    have hr1 : zz141 ≤ 1 := by norm_num [zz141]
    have bound (k : ℕ) (hk : k ≤ n) :
        |zz148 (n+1) k-zz148 n k| ≤ zz142 k * zz141^n := by
      have h := zz140 (n-k) k (zz141^(n-k)) (by positivity)
        (fun i hm hi => (ih i (by omega)).trans (pow_le_pow_of_le_one hr0 hr1 hm))
      have hc : 0 ≤ zz116 (2+2*k) := by unfold zz116; positivity
      unfold zz148
      rw [show n+1-k = (n-k)+1 by omega, ← mul_sub,abs_mul,abs_mul,abs_pow]
      simp only [abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg hc]
      refine (mul_le_mul_of_nonneg_left h hc).trans_eq ?_
      have hpow : zz141^n = zz141^(n-k)*zz141^k := by
        rw [←pow_add,Nat.sub_add_cancel hk]
      have hcancel : (5/4:ℚ)^k * zz141^k = 1 := by rw [←mul_pow]; norm_num [zz141]
      unfold zz142
      rw [hpow]
      linear_combination -zz116 (2+2*k)*(k:ℚ)*3^(k+1)*zz141^(n-k)*hcancel
    have hs (j : ℕ) : zz132 j = ∑ k ∈ Finset.range (j+1), zz148 j k := zz147 j
    rw [hs (n+1),Finset.sum_range_succ,hs n]
    let H (k : ℕ) : ℚ := zz148 (n+1) k - zz148 n k
    rw [show (∑ k ∈ Finset.range (n+1),zz148 (n+1) k) + zz148 (n+1) (n+1) -
        (∑ k ∈ Finset.range (n+1),zz148 n k) =
        (∑ k ∈ Finset.range (n+1),H k) + zz148 (n+1) (n+1) by
          simp only [H,Finset.sum_sub_distrib]; ring]
    have hsum := calc
      |∑ k ∈ Finset.range (n+1), H k| ≤ ∑ k ∈ Finset.range (n+1), |H k| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range (n+1), zz142 k * zz141^n :=
        Finset.sum_le_sum (fun k hk => bound k (by simpa using hk))
      _ ≤ (5/8:ℚ)*zz141^n := by
        rw [←Finset.sum_mul,Finset.sum_range_succ']
        simp only [zz142, Nat.cast_zero, zero_mul, add_zero]
        exact mul_le_mul_of_nonneg_right (zz145 n) (by positivity)
    have hlast : |zz148 (n+1) (n+1)| ≤ (1/8:ℚ)*zz141^n := by
      have h := zz139 0 (n+1)
      have hn : 0 ≤ zz116 (2+2*(n+1)) := by unfold zz116; positivity
      simp only [zz148,Nat.sub_self,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
        abs_of_nonneg hn,abs_of_nonneg h.1]
      exact (mul_le_mul_of_nonneg_left h.2 hn).trans (by simpa only [mul_comm] using zz146 n)
    exact (abs_add_le _ _).trans (by linarith [hsum,hlast,pow_nonneg hr0 n])

end Z

namespace Z
open OMA.S_oeis_a129817

noncomputable def zz150 (n : ℕ) : ℝ := E (2*n)
noncomputable def zz151 (n : ℕ) : ℝ := (2*(n:ℝ)+2)*(2*n+1)*(zz132 n:ℝ)

theorem zz152 : zz150 0 = 1 := by simp [zz150,E,DownUp]

private theorem zz153 (n : ℕ) :
    (E (2*n):ℚ) = ((2*n).factorial:ℚ)*zz123 n := by
  cases n with
  | zero => simp [E,DownUp,zz123]
  | succ n => exact zz126 n

theorem zz154 : zz150 1 = 1 := by
  have h := zz153 1
  norm_num [zz123,zz118,zz116,Nat.factorial] at h
  unfold zz150
  exact_mod_cast h

theorem zz155 (n : ℕ) : zz150 (n+1) = zz151 n * zz150 n := by
  have h : (E (2*(n+1)):ℚ) = (2*(n:ℚ)+2)*(2*n+1)*zz132 n*(E (2*n):ℚ) := by
    rw [zz153,zz153,show 2*(n+1) = 2*n+1+1 by omega,
      Nat.factorial_succ,Nat.factorial_succ,zz132]
    push_cast
    field_simp [(zz131 n).1.ne']
    ring
  unfold zz150 zz151
  exact_mod_cast h

theorem zz156 (n : ℕ) : (1/3:ℝ) ≤ zz132 n ∧ (zz132 n:ℝ) ≤ 1/2 := by
  constructor
  · simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr (zz134 n).1
  · simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr (zz134 n).2

theorem zz157 (n : ℕ) : 0 < zz151 n := by
  have h : 0 < (zz132 n:ℝ) := by linarith [(zz156 n).1]
  unfold zz151
  positivity

theorem zz158 (n : ℕ) : 0 < zz150 n := by
  induction n with
  | zero => rw [zz152]; norm_num
  | succ n ih => rw [zz155]; exact mul_pos (zz157 n) ih

theorem zz159 (n : ℕ) (hn : 1 ≤ n) : ((n:ℝ)+1)^2 ≤ zz151 n := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h := mul_le_mul_of_nonneg_left (zz156 n).1
    (show 0 ≤ (2*(n:ℝ)+2)*(2*n+1) by positivity)
  unfold zz151
  nlinarith [mul_nonneg (sub_nonneg.mpr hn') (show 0 ≤ (n:ℝ)+1 by positivity)]

theorem zz160 (n : ℕ) : zz151 n ≤ 2*((n:ℝ)+1)^2 := by
  have h := mul_le_mul_of_nonneg_left (zz156 n).2
    (show 0 ≤ (2*(n:ℝ)+2)*(2*n+1) by positivity)
  unfold zz151
  linarith only [h,show 0 ≤ (n:ℝ) by positivity]

private theorem zz161 (n : ℕ) (hn : 50 ≤ n) :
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

theorem zz162 (n : ℕ) (hn : 50 ≤ n) : 2*((n:ℝ)+1) ≤ zz151 (n+1)-zz151 n := by
  let x : ℝ := n
  let A := (2*x+2)*(2*x+1)
  let B := (2*x+4)*(2*x+3)
  let q : ℝ := zz132 n
  let q' : ℝ := zz132 (n+1)
  have hx : 0 ≤ x := Nat.cast_nonneg _
  have H : |q'-q| ≤ (4/5:ℝ)^n := by
    dsimp [q',q]
    simpa [zz141] using (Rat.cast_le (K := ℝ)).mpr (zz149 n)
  have H' : q-q' ≤ 1/(10*(x+1)) := by
    refine (abs_sub_comm q' q ▸ H : |q-q'| ≤ _ ) |>.trans' (le_abs_self _) |>.trans ?_
    apply (le_div_iff₀ (by positivity)).mpr
    simpa [x,mul_comm] using zz161 n hn
  have ha : 0 ≤ A := by dsimp [A]; positivity
  have h₁ := mul_le_mul_of_nonneg_left H' ha
  have he : A * (1/(10*(x+1))) = (2*x+1)/5 := by
    dsimp [A]; field_simp; ring
  rw [he] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (zz156 (n+1)).1
    (show 0 ≤ 8*x+10 by positivity)
  have hdiff : B*q'-A*q = (8*x+10)*q'-A*(q-q') := by dsimp [A,B]; ring
  have hg : zz151 (n+1) = B*q' := by dsimp [zz151,B,x,q']; push_cast; ring
  rw [hg]
  change 2*(x+1) ≤ B*q'-A*q
  rw [hdiff]
  change _ ≤ (8*x+10)*q' at h₂
  linarith

end Z

namespace Z
open Polynomial

abbrev zz163 := Polynomial ℚ
abbrev zz164 := PowerSeries zz163

noncomputable def zz165 : zz164 :=
  PowerSeries.mk fun n => (-1 : zz163)^n * zz65 (2*n)

noncomputable def zz166 : zz164 :=
  PowerSeries.mk fun n => (-1 : zz163)^n * zz65 (2*n+1)

theorem zz167 (j : ℕ) :
    zz65 (j+1) * ((j : zz163)+1) = Polynomial.X * zz65 j := by
  have hc : (j : zz163)+1 = Polynomial.C ((j : ℚ)+1) := by simp
  rw [hc, zz65, zz65, mul_comm _ (Polynomial.C _), C_mul_monomial, X_mul_monomial]
  congr 1
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one, mul_inv_rev]
  have hn : (j : ℚ)+1 ≠ 0 := by positivity
  field_simp

private theorem zz168 {f : zz164} (n : ℕ) :
    PowerSeries.coeff (n+1) (PowerSeries.X * f) = PowerSeries.coeff n f := by
  simp [mul_comm]

private theorem zz169 (f : zz164) :
    PowerSeries.coeff 0 (PowerSeries.X * f) = 0 := by
  simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]

theorem zz170 :
    2 * PowerSeries.derivative zz163 zz165 = -(PowerSeries.C Polynomial.X * zz166) := by
  ext1 n
  rw [two_mul, map_add, map_neg, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_derivative, zz165, zz166]
  simp only [PowerSeries.coeff_mk, pow_succ]
  have h := zz167 (2*n+1)
  rw [show 2*(n+1) = (2*n+1)+1 by omega]
  push_cast at h
  linear_combination -((-1 : zz163)^n) * h

theorem zz171 :
    zz166 + 2 * (PowerSeries.X * PowerSeries.derivative zz163 zz166) =
      PowerSeries.C Polynomial.X * zz165 := by
  ext1 n
  rw [map_add, two_mul, map_add, PowerSeries.coeff_C_mul]
  cases n with
  | zero =>
    rw [zz169, zz165, zz166]
    simp [zz65, Polynomial.X]
  | succ n =>
    rw [zz168, PowerSeries.coeff_derivative, zz165, zz166]
    simp only [PowerSeries.coeff_mk]
    have h := zz167 (2*(n+1))
    push_cast at h
    linear_combination ((-1 : zz163)^(n+1)) * h

theorem zz172 :
    zz165^2 + PowerSeries.X * zz166^2 = 1 := by
  let F : zz164 := zz165^2 + PowerSeries.X * zz166^2
  have hd : PowerSeries.derivative zz163 F = 0 := by
    dsimp only [F]
    simp only [pow_two, map_add, Derivation.leibniz, PowerSeries.derivative_X,
      smul_eq_mul, mul_one]
    linear_combination zz165 * zz170 + zz166 * zz171
  change F = 1
  ext1 n
  cases n with
  | zero =>
    simp [F, PowerSeries.coeff_zero_eq_constantCoeff_apply, zz165, PowerSeries.constantCoeff_mk,
      zz65]
  | succ n =>
    have h := congrArg (PowerSeries.coeff n) hd
    rw [PowerSeries.coeff_derivative, map_zero] at h
    have hpos : (n : zz163)+1 ≠ 0 := by
      exact_mod_cast Nat.succ_ne_zero n
    simp [Or.resolve_right (mul_eq_zero.mp h) hpos] 

end Z

namespace Z
open Polynomial

noncomputable def zz173 : ℕ → ℚ[X]
  | 0 => 1
  | n+1 => zz98 2 (List.replicate n 2)

/-- The companion count has one final singleton after its pairs. -/
noncomputable def zz174 : ℕ → ℚ[X]
  | 0 => zz96 1
  | n+1 => zz98 2 (List.replicate n 2 ++ [1])

noncomputable def zz175 : ℕ → ℚ[X]
  | 0 => 1
  | n+1 => zz98 1 (List.replicate n 2 ++ [1])

private theorem zz176 (w n : ℕ) (S : ℕ → ℚ[X]) :
    (∑ k ∈ Finset.range (n+1+1), (-1 : ℚ[X])^k * zz96 (w+2*k) * S (n+1-k)) =
    zz96 w * S (n+1) -
      ∑ k ∈ Finset.range (n+1), (-1 : ℚ[X])^k * zz96 (w+2+2*k) * S (n-k) := by
  rw [Finset.sum_range_succ']
  simp only [pow_zero, one_mul, Nat.mul_zero, Nat.add_zero, Nat.sub_zero,
    Nat.succ_sub_succ_eq_sub, pow_succ, mul_neg_one, neg_mul]
  simp_rw [show ∀ k : ℕ, w+2*(k+1) = w+2+2*k by intro k; omega]
  rw [Finset.sum_neg_distrib]
  ring

theorem zz177 (w n : ℕ) :
    zz98 w (List.replicate n 2) =
      ∑ k ∈ Finset.range (n+1), (-1 : ℚ[X])^k * zz96 (w+2*k) * zz173 (n-k) := by
  induction n generalizing w with
  | zero => simp [zz98, zz173]
  | succ n ih =>
    rw [List.replicate_succ, zz98, zz176, ih (w+2)]
    rfl

theorem zz178 (w n : ℕ) :
    zz98 w (List.replicate n 2 ++ [1]) =
      (∑ k ∈ Finset.range (n+1), (-1 : ℚ[X])^k * zz96 (w+2*k) * zz174 (n-k)) -
      (-1 : ℚ[X])^n * zz96 (w+2*n+1) := by
  induction n generalizing w with
  | zero => simp [zz98, zz174]
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, zz98, zz176, ih (w+2)]
    change zz96 w * zz174 (n+1) - (_ - _) = _
    rw [show w+2*(n+1)+1 = (w+2)+2*n+1 by omega, pow_succ]
    ring

end Z

namespace Z
open Polynomial

noncomputable def zz179 : zz164 := PowerSeries.mk fun n =>
  if n = 0 then 1 else (-1 : zz163)^n * zz96 (2*n)
noncomputable def zz180 : zz164 := PowerSeries.mk fun n =>
  (-1 : zz163)^n * zz96 (2*n+1)

theorem zz181 (F G : zz164) (n : ℕ) :
    PowerSeries.coeff n (F*G) = ∑ k ∈ Finset.range (n+1),
      PowerSeries.coeff k F * PowerSeries.coeff (n-k) G := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i F * PowerSeries.coeff j G)]

theorem zz182 (S : ℕ → zz163) (n : ℕ) :
    PowerSeries.coeff (n+1) (zz179 * PowerSeries.mk S) =
      S (n+1) - ∑ k ∈ Finset.range (n+1), (-1:zz163)^k * zz96 (2+2*k) * S (n-k) := by
  rw [zz181, Finset.sum_range_succ']
  simp only [zz179, PowerSeries.coeff_mk, Nat.succ_ne_zero, if_false, if_true,
    one_mul, Nat.sub_zero, Nat.succ_sub_succ_eq_sub, pow_succ, mul_neg_one, neg_mul]
  simp_rw [show ∀ k : ℕ, 2*(k+1) = 2+2*k by intro k; omega]
  rw [Finset.sum_neg_distrib]
  ring

theorem zz183 : zz179 * PowerSeries.mk zz173 = 1 := by
  ext1 n
  cases n with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, zz179, zz173]
  | succ n =>
    rw [zz182, zz173, zz177]
    simp

theorem zz184 : zz179 * PowerSeries.mk zz174 = zz180 := by
  ext1 n
  cases n with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, zz179, zz174, zz180]
  | succ n =>
    rw [zz182, zz174, zz178]
    simp only [zz180, PowerSeries.coeff_mk, pow_succ]
    rw [show 2*(n+1)+1 = 2+2*n+1 by omega]
    ring

theorem zz185 : PowerSeries.mk zz175 = zz179 +
    PowerSeries.X * (zz180 * PowerSeries.mk zz174) := by
  ext1 n
  cases n with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, zz175, zz179]
  | succ n =>
    have hz (f : zz164) : PowerSeries.coeff (n+1) (PowerSeries.X * f) =
        PowerSeries.coeff n f := by simp [mul_comm]
    rw [map_add, hz, zz181]
    simp only [zz179, zz180, PowerSeries.coeff_mk, Nat.succ_ne_zero, if_false,
      zz175, zz178, pow_succ]
    simp_rw [show ∀ k : ℕ, 1+2*k = 2*k+1 by intro k; omega]
    rw [show 2*(n+1) = 2*n+1+1 by omega]
    ring

theorem zz186 : zz179 = zz165 + PowerSeries.X * zz166 := by
  ext1 n
  cases n with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, zz179, zz165, zz65]
  | succ n =>
    rw [map_add, show PowerSeries.coeff (n+1) (PowerSeries.X * zz166) =
        PowerSeries.coeff n zz166 by simp [mul_comm]]
    simp only [zz179, zz165, zz166, PowerSeries.coeff_mk, Nat.succ_ne_zero,
      if_false, zz96, pow_succ]
    rw [show 2*(n+1)-1 = 2*n+1 by omega]
    ring

theorem zz187 : zz180 = zz166 - zz165 := by
  ext1 n
  simp [zz180, zz166, zz165, zz96, mul_sub]

theorem zz188 :
    PowerSeries.mk zz175 = PowerSeries.mk zz173 + PowerSeries.X * PowerSeries.mk zz173 := by
  have h : zz179^2 + PowerSeries.X*zz180^2 = 1+PowerSeries.X := by
    rw [zz186, zz187]
    linear_combination (1+PowerSeries.X : zz164) * zz172
  have he : PowerSeries.mk zz175 * zz179 = 1+PowerSeries.X := by
    rw [zz185, ← h]
    linear_combination PowerSeries.X * zz180 * zz184
  calc
    _ = (PowerSeries.mk zz175 * zz179) * PowerSeries.mk zz173 := by
      rw [mul_assoc, zz183, mul_one]
    _ = _ := by rw [he]; ring

end Z

namespace Z
open Polynomial

/-- Differentiate in the polynomial variable on each even-length coefficient. -/
noncomputable def zz189 (f : zz164) : zz164 := PowerSeries.mk fun n =>
  Polynomial.derivative (PowerSeries.coeff n f)

theorem zz190 (f g : zz164) : zz189 (f+g) = zz189 f + zz189 g := by
  ext1 n
  simp [zz189]

theorem zz191 (f g : zz164) : zz189 (f*g) = zz189 f * g + f * zz189 g := by
  ext1 n
  simp only [zz189, PowerSeries.coeff_mk, map_add, zz181, map_sum,
    Polynomial.derivative_mul, Finset.sum_add_distrib]

theorem zz192 : zz189 1 = 0 := by
  ext1 n
  cases n <;> simp [zz189, PowerSeries.coeff_one]

theorem zz193 : zz189 PowerSeries.X = 0 := by
  ext1 n
  simp [zz189, PowerSeries.coeff_X]
  split <;> simp

theorem zz194 (n : ℕ) : Polynomial.derivative (zz65 (n+1)) = zz65 n := by
  simp only [zz65, Polynomial.derivative_monomial, Nat.add_sub_cancel]
  congr 1
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  have hn : (n:ℚ)+1 ≠ 0 := by positivity
  field_simp

private theorem zz195 (n j : ℕ) :
    Polynomial.derivative ((-1:zz163)^n * zz65 (j+1)) = (-1:zz163)^n * zz65 j := by
  have hc : (-1:zz163)^n = Polynomial.C ((-1:ℚ)^n) := by simp
  rw [hc, Polynomial.derivative_C_mul, zz194]

theorem zz196 : zz189 zz165 = -(PowerSeries.X * zz166) := by
  ext1 n
  cases n with
  | zero => simp [zz189, zz165, zz166, PowerSeries.coeff_zero_eq_constantCoeff_apply, zz65]
  | succ n =>
    have hz : PowerSeries.coeff (n+1) (PowerSeries.X * zz166) = PowerSeries.coeff n zz166 := by
      simp [mul_comm]
    rw [map_neg, hz]
    simp only [zz189, zz165, PowerSeries.coeff_mk, zz166]
    rw [show 2*(n+1) = (2*n+1)+1 by omega, zz195]
    ring

theorem zz197 : zz189 zz166 = zz165 := by
  ext1 n
  simp only [zz189, zz166, zz165, PowerSeries.coeff_mk]
  exact zz195 n (2*n)

noncomputable def zz198 (f : zz164) : zz164 :=
  (1+PowerSeries.X) * (2*PowerSeries.X) * PowerSeries.derivative zz163 f +
  (1 - PowerSeries.C Polynomial.X * (1+PowerSeries.X)) * zz189 f

theorem zz199 (f g : zz164) :
    zz198 (f*g) = zz198 f * g + f * zz198 g := by
  simp only [zz198, Derivation.leibniz, smul_eq_mul, zz191]
  ring

theorem zz200 : zz198 1 = 0 := by simp [zz198, zz192]

theorem zz201 : zz198 zz179 = PowerSeries.X * zz179 := by
  rw [zz186]
  simp only [zz198, map_add, Derivation.leibniz, smul_eq_mul, PowerSeries.derivative_X,
    zz190, zz191, zz193, zero_mul, zero_add, zz197, zz196]
  linear_combination (PowerSeries.X * (1+PowerSeries.X) : zz164) * zz170 +
    (PowerSeries.X * (1+PowerSeries.X) : zz164) * zz171

theorem zz202 :
    zz198 (PowerSeries.mk zz173) = -(PowerSeries.X * PowerSeries.mk zz173) := by
  have h := congrArg zz198 zz183
  rw [zz199, zz201, zz200] at h
  have h' := congrArg (· * PowerSeries.mk zz173) h
  calc
    _ = (zz179 * PowerSeries.mk zz173) * zz198 (PowerSeries.mk zz173) := by
      rw [zz183,one_mul]
    _ = _ := by linear_combination h' - (PowerSeries.X * PowerSeries.mk zz173) * zz183

end Z

namespace Z
open Polynomial

private theorem zz203 (f : zz164) (n : ℕ) :
    PowerSeries.coeff (n+1) (PowerSeries.X * f) = PowerSeries.coeff n f := by
  simp [mul_comm]

private theorem zz204 (f : zz164) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X * PowerSeries.derivative zz163 f) =
      PowerSeries.coeff n f * n := by
  cases n with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  | succ n => rw [zz203,PowerSeries.coeff_derivative,Nat.cast_succ]

theorem zz205 (n : ℕ) :
    (2*((n:zz163)+1))*zz173 (n+1) +
       (1-Polynomial.X)*Polynomial.derivative (zz173 (n+1)) +
       (2*(n:zz163)+1)*zz173 n - Polynomial.X*Polynomial.derivative (zz173 n) = 0 := by
  let F : zz164 := PowerSeries.mk zz173
  let Z : zz164 := PowerSeries.X
  let T : zz164 := PowerSeries.C Polynomial.X
  let J := Z * PowerSeries.derivative zz163 F
  have h := zz202
  have ht : zz198 F = (J+J) + Z*(J+J) + zz189 F - T*zz189 F - Z*(T*zz189 F) := by
    dsimp only [zz198,J,Z,T]
    ring
  change zz198 F = -(Z*F) at h
  rw [ht] at h
  have hc := congrArg (PowerSeries.coeff (n+1)) h
  simp only [J, Z, T, map_sub, map_add, map_neg, zz203, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_derivative, zz204, zz189, F, PowerSeries.coeff_mk] at hc

  linear_combination hc

noncomputable def zz206 (n j : ℕ) : ℚ := (zz173 n).coeff j

theorem zz207 (n j : ℕ) :
    (2*((n:ℚ)+1)-j)*zz206 (n+1) j + ((j:ℚ)+1)*zz206 (n+1) (j+1) +
    (2*(n:ℚ)+1-j)*zz206 n j = 0 := by
  have ht : Polynomial.C (2:ℚ) = (2:zz163) := by
    rw [show (2:ℚ) = 1+1 by norm_num, map_add, map_one]; ring
  have he (N : ℕ) : (2*((N:zz163)+1)) = Polynomial.C (2*((N:ℚ)+1)) := by simp [ht]
  have ho (N : ℕ) : (2*(N:zz163)+1) = Polynomial.C (2*(N:ℚ)+1) := by simp [ht]
  have h := zz205 n
  rw [he, ho, sub_mul, one_mul] at h
  have hc := congrArg (fun p : zz163 => p.coeff j) h
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_zero, coeff_derivative] at hc
  cases j with
  | zero =>
    simp [zz206] at hc ⊢
    linarith
  | succ j =>
    simp only [coeff_X_mul,coeff_derivative] at hc
    dsimp only [zz206]
    push_cast at hc ⊢
    linear_combination hc

end Z

namespace Z
open OMA.S_oeis_a129817

theorem zz208 (n : ℕ) :
    (b (2*(n+1)) : ℚ) = zz64 (zz173 (n+1)) := by
  rw [← zz114 n]
  have hn : 2*(n+1) = ([] ++ 2::List.replicate n 2).sum := by
    simp [List.sum_replicate, smul_eq_mul]; omega
  have h := zz99 [] 2 (List.replicate n 2) _ hn (by simp)
  simpa only [List.map_nil, List.prod_nil, one_mul, zz173] using h

theorem zz209 (n : ℕ) :
    (a (2*(n+1)) : ℚ) = zz64 (zz175 (n+1)) := by
  rw [← zz115 n]
  have hn : 2*(n+1) = ([] ++ 1::(List.replicate n 2 ++ [1])).sum := by
    simp [List.sum_replicate, smul_eq_mul]; omega
  have h := zz99 [] 1 (List.replicate n 2 ++ [1]) _ hn (by
    intro k hk
    simp at hk
    rcases hk with rfl | h | rfl <;> omega)
  simpa only [List.map_nil, List.prod_nil, one_mul, zz175] using h

end Z

namespace Z
open Polynomial

theorem zz210 {w : ℕ} (hw : 0 < w) :
    (zz96 w).natDegree ≤ w ∧ (zz96 w).coeff w = zz116 w := by
  constructor
  · apply (natDegree_sub_le _ _).trans
    exact max_le (natDegree_monomial_le ..) (le_trans (natDegree_monomial_le ..) (by omega))
  · simp [zz96, zz65, zz116, coeff_monomial, show w-1 ≠ w by omega]


theorem zz211 {w : ℕ} (hw : 0 < w) (ws : List ℕ) (hp : ∀ v ∈ ws, 0 < v) :
    (zz98 w ws).natDegree ≤ w+ws.sum ∧
      (zz98 w ws).coeff (w+ws.sum) = zz118 w ws := by
  induction ws generalizing w with
  | nil => simpa [zz98,zz118] using zz210 hw
  | cons v vs ih =>
    have hv := hp v (by simp)
    have ht : ∀ j ∈ vs, 0 < j := fun j hj => hp j (by simp [hj])
    obtain ⟨h₁,h₂⟩ := ih hv ht
    obtain ⟨h₃,h₄⟩ := ih (show 0 < w+v by omega) ht
    obtain ⟨hw₁,hw₂⟩ := zz210 hw
    simp only [zz98,zz118,List.sum_cons]
    constructor
    · apply (natDegree_sub_le _ _).trans
      exact max_le ((natDegree_mul_le ..).trans (Nat.add_le_add hw₁ h₁)) (by omega)
    · rw [coeff_sub, coeff_mul_add_eq_of_natDegree_le hw₁ h₁, hw₂,h₂, ← Nat.add_assoc,h₄]

theorem zz212 (n : ℕ) :
    (zz173 n).natDegree ≤ 2*n ∧ (zz173 n).coeff (2*n) = zz123 n := by
  cases n with
  | zero => simp [zz173,zz123]
  | succ n =>
    have h := zz211 (show 0 < 2 by decide) (List.replicate n 2) (by simp)
    rw [show 2*(n+1) = 2+(List.replicate n 2).sum by simp [List.sum_replicate,smul_eq_mul]; omega]
    exact h

end Z

namespace Z
open Polynomial OMA.S_oeis_a129817

noncomputable def zz213 (n : ℕ) : ℚ[X] :=
  ∑ k ∈ Finset.range (2*n+1), monomial k (((2*n-k).factorial : ℚ) * zz206 n (2*n-k))

theorem zz214 (n k : ℕ) :
    (zz213 n).coeff k = if k ≤ 2*n then (((2*n-k).factorial : ℚ) * zz206 n (2*n-k)) else 0 := by
  simp [zz213, coeff_monomial, Finset.sum_ite_eq']

theorem zz215 (n : ℕ) :
    (zz213 (n+1)).eval 0 = (E (2*(n+1)) : ℚ) := by
  rw [← coeff_zero_eq_eval_zero, zz214, if_pos (Nat.zero_le _), Nat.sub_zero, zz206,
    (zz212 _).2,zz126]

theorem zz216 (n : ℕ) :
    (zz213 (n+1)).eval 1 = (b (2*(n+1)) : ℚ) := by
  rw [zz208, zz213, eval_finsetSum]
  simp only [eval_monomial,one_pow,mul_one]
  have hr := Finset.sum_range_reflect
    (fun i => (i.factorial : ℚ)*zz206 (n+1) i) (2*(n+1)+1)
  simp only [Nat.add_sub_cancel] at hr
  rw [hr]
  change _ = (zz173 (n+1)).sum (fun j c => c*(j.factorial:ℚ))
  rw [Polynomial.sum_over_range' _ (by simp) (2*(n+1)+1) (by have := (zz212 (n+1)).1; omega)]
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

private theorem zz217 (n w : ℕ) (hw : 2 ≤ w) :
    (zz98 w (List.replicate n 2)).coeff 0 = 0 := by
  have hweight (w : ℕ) (hw : 2 ≤ w) : (zz96 w).coeff 0 = 0 := by
    simp [zz96,zz65,coeff_monomial,show w ≠ 0 by omega, show w-1 ≠ 0 by omega]
  induction n generalizing w with
  | zero => exact hweight w hw
  | succ n ih => rw [List.replicate_succ,zz98,coeff_sub,mul_coeff_zero,hweight w hw, ih (w+2) (by omega)]; ring

theorem zz218 (n : ℕ) : zz206 (n+1) 0 = 0 := zz217 n 2 le_rfl

theorem zz219 : zz213 0 = 1 := by
  simp [zz213, zz206, zz173]

private theorem zz220 (p : ℚ[X]) (k : ℕ) :
    (X * (p + X * derivative p)).coeff k = (k:ℚ)*p.coeff (k-1) := by
  cases k with
  | zero => simp
  | succ k =>
    rw [coeff_X_mul, coeff_add]
    cases k with
    | zero => simp [coeff_derivative]
    | succ n =>
      simp [coeff_derivative]
      ring

/-- The fixed-point interpolation satisfies a first-order ODE involving just the previous zz267. -/
theorem zz221 (n : ℕ) :
    derivative (zz213 (n+1)) + zz213 (n+1) =
      -(X * (zz213 n + X * derivative (zz213 n))) := by
  ext k
  rw [coeff_add,coeff_derivative,coeff_neg,zz220]
  by_cases hk : k < 2*(n+1)
  · let j := 2*(n+1)-k-1
    have hl : j+k+1 = 2*(n+1) := by dsimp [j]; omega
    have heq := congrArg (Nat.cast : ℕ → ℚ) hl
    push_cast at heq
    have hrec := zz207 n j
    have h₁ : (2*((n:ℚ)+1)-j) = k+1 := by linarith
    have h₂ : (2*(n:ℚ)+1-j) = k := by linarith
    rw [h₁,h₂] at hrec
    have hprev : (k:ℚ)*(zz213 n).coeff (k-1) =
        (k:ℚ)*((j.factorial:ℚ)*zz206 n j) := by
      cases k with
      | zero => simp
      | succ k =>
        rw [zz214, if_pos (by omega), show 2*n-(k+1-1) = j by omega]
    rw [hprev,zz214,zz214,if_pos (by omega),if_pos (by omega),
      show 2*(n+1)-(k+1) = j by omega, show 2*(n+1)-k = j+1 by omega, Nat.factorial_succ]
    push_cast
    linear_combination (j.factorial : ℚ)*hrec
  · rw [zz214,if_neg (by omega),zz214]
    have hp : (zz213 n).coeff (k-1) = 0 := by rw [zz214, if_neg (by omega)]
    rw [hp]
    split_ifs with h
    · rw [show 2*(n+1)-k = 0 by omega, zz218]
      ring
    · ring

end Z

namespace Z
open Polynomial OMA.S_oeis_a129817
open MeasureTheory

noncomputable def zz222 (n : ℕ) (x : ℝ) : ℝ := aeval x (zz213 n)

theorem zz223 (n : ℕ) : zz222 (n+1) 0 = (E (2*(n+1)) : ℝ) := by
  rw [zz222, ← coeff_zero_eq_aeval_zero',coeff_zero_eq_eval_zero,zz215]
  simp

theorem zz224 (n : ℕ) : zz222 (n+1) 1 = (b (2*(n+1)) : ℝ) := by
  have h := congrArg (Rat.cast : ℚ → ℝ) (zz216 n)
  have he : aeval (1:ℝ) (zz213 (n+1)) = algebraMap ℚ ℝ ((zz213 (n+1)).eval 1) := by
    simpa using (Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval (A := ℝ) (1:ℚ) (zz213 (n+1)))
  rw [zz222,he,zz216]; simp

theorem zz225 (n : ℕ) : Continuous (zz222 n) :=
  continuous_iff_continuousAt.mpr (fun x => ((zz213 n).hasDerivAt_aeval x).continuousAt)

noncomputable def zz226 (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  -x^2*f x + ∫ t in (0:ℝ)..x, Real.exp (t-x)*(t+t^2)*f t

theorem zz227 (n : ℕ) (x : ℝ) :
    zz222 (n+1) x = Real.exp (-x) * (E (2*(n+1)) : ℝ) + zz226 (zz222 n) x := by
  let G := fun t : ℝ => Real.exp (t-x) * (zz222 (n+1) t + t^2 * zz222 n t)
  let H := fun t : ℝ => Real.exp (t-x) * (t+t^2) * zz222 n t
  have hder (t : ℝ) : HasDerivAt G (H t) t := by
    have h₁ := (zz213 (n+1)).hasDerivAt_aeval t
    have h₀ := (zz213 n).hasDerivAt_aeval t
    have hsq := (hasDerivAt_id t).pow 2
    have hexp := ((hasDerivAt_id t).sub_const x).exp
    have h := hexp.mul (h₁.add (hsq.mul h₀))
    have he := congrArg (aeval t) (zz221 n)
    simp only [map_add,map_neg,map_mul,aeval_X] at he
    convert! h using 1
    dsimp [H,zz222]
    linear_combination -(Real.exp (t-x))*he
  have hint : IntervalIntegrable H volume 0 x := by
    apply Continuous.intervalIntegrable
    dsimp [H]
    exact (by fun_prop : Continuous (fun t : ℝ => Real.exp (t-x)*(t+t^2))).mul (zz225 n)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := x) (fun t _ => hder t) hint
  dsimp [G,H] at h
  simp only [sub_self,Real.exp_zero,one_mul,zero_pow (by decide : 2 ≠ 0), zero_mul,
    add_zero,zero_sub,zz223] at h
  dsimp [zz226]
  linarith

end Z

namespace Z
open MeasureTheory Set OMA.S_oeis_a129817
open scoped Interval

noncomputable def zz228 (x : ℝ) := Real.exp (-x)

theorem zz229 : Continuous zz228 := by unfold zz228; fun_prop

private theorem zz230 {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    IntervalIntegrable (fun t => Real.exp (t-x)*(t+t^2)*f t) volume 0 x := by
  apply Continuous.intervalIntegrable
  fun_prop

theorem zz231 {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (x : ℝ) :
    zz226 (fun t => f t + g t) x = zz226 f x + zz226 g x := by
  simp only [zz226]
  simp_rw [show ∀ t : ℝ, Real.exp (t-x)*(t+t^2)*(f t+g t) =
    Real.exp (t-x)*(t+t^2)*f t+Real.exp (t-x)*(t+t^2)*g t by intro t; ring]
  rw [intervalIntegral.integral_add (zz230 hf x) (zz230 hg x)]
  ring

theorem zz232 (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    zz226 (fun t => c*f t) x = c*zz226 f x := by
  unfold zz226
  have eq (t : ℝ) : Real.exp (t-x)*(t+t^2)*(c*f t) =
      c*(Real.exp (t-x)*(t+t^2)*f t) := by ring
  simp_rw [eq]
  rw [intervalIntegral.integral_const_mul]; ring

theorem zz233 {f : ℝ → ℝ} {M : ℝ} (hm : 0 ≤ M)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, |f t| ≤ M) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |zz226 f x| ≤ 3*M := by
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

theorem zz234 (x : ℝ) :
    zz226 zz228 x = zz228 x * (x^3/3-x^2/2) := by
  have hv (t : ℝ) : Real.exp (t-x)*(t+t^2)*zz228 t = zz228 x*(t+t^2) := by
    unfold zz228
    rw [mul_right_comm,←Real.exp_add,show t-x+-t = -x by ring]
  unfold zz226
  simp_rw [hv]
  rw [intervalIntegral.integral_const_mul]
  have hder (t : ℝ) : HasDerivAt (fun y : ℝ => y^3/3+y^2/2) (t+t^2) t := by
    convert! (((hasDerivAt_id t).pow 3).div_const 3).add (((hasDerivAt_id t).pow 2).div_const 2) using 1
    dsimp; ring
  have hc : Continuous (fun t : ℝ => t+t^2) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t) (hc.intervalIntegrable 0 x)]
  ring

theorem zz235 (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    |zz226 zz228 x| ≤ 1/6 := by
  obtain ⟨h0,h1⟩ := hx
  rw [zz234,abs_mul,abs_of_nonneg (show 0 ≤ zz228 x from (Real.exp_pos _).le)]
  have he : zz228 x ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hn : x^3/3-x^2/2 ≤ 0 := by nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr h1)]
  rw [abs_of_nonpos hn]
  have hpoly : -(x^3/3-x^2/2) ≤ 1/6 := by
    nlinarith [mul_nonneg (sq_nonneg (1-x)) (show 0 ≤ 1+2*x by linarith)]
  simpa using mul_le_mul he hpoly (neg_nonneg.mpr hn) zero_le_one

end Z

namespace Z
open Set OMA.S_oeis_a129817

private theorem zz236 {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : |zz228 x| ≤ 1 := by
  rw [zz228,abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx.1)

private theorem zz237 (n : ℕ) (x : ℝ) :
    zz222 (n+1) x = zz150 (n+1)*zz228 x + zz226 (zz222 n) x := by
  rw [zz227]; dsimp [zz150, zz228]; ring

theorem zz238 (n : ℕ) : ∀ x ∈ Icc (0:ℝ) 1, |zz222 n x| ≤ 4*zz150 n := by
  induction n with
  | zero => intro x _; simp [zz222,zz219,zz152]
  | succ n ih =>
    intro x hx
    rw [zz237]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_pos (zz158 _)]
    have hd := mul_le_mul_of_nonneg_left (zz236 hx) (zz158 (n+1)).le
    cases n with
    | zero =>
      have h := zz233 (M := 1) (by norm_num) (f := zz222 0)
        (fun t _ => by simp [zz222,zz219]) hx
      rw [zz154] at hd ⊢
      linarith
    | succ k =>
      have h := zz233 (mul_nonneg (by norm_num) (zz158 (k+1)).le) ih hx
      have g := zz159 (k+1) (by omega)
      push_cast at g
      have g' : 4 ≤ zz151 (k+1) := by nlinarith [sq_nonneg (k:ℝ),Nat.cast_nonneg (α := ℝ) k]
      have m := mul_le_mul_of_nonneg_right g' (zz158 (k+1)).le
      rw [← zz155] at m
      linarith

noncomputable def zz239 (n : ℕ) (x : ℝ) := zz222 (n+1) x - zz150 (n+1)*zz228 x
noncomputable def zz240 (n : ℕ) (x : ℝ) :=
  zz239 (n+1) x - zz150 (n+1)*zz226 zz228 x

theorem zz241 (n : ℕ) : Continuous (zz239 n) :=
  (zz225 _).sub (continuous_const.mul zz229)

theorem zz242 : Continuous (zz226 zz228) := by
  have h : zz226 zz228 = fun x => zz228 x*(x^3/3-x^2/2) := funext zz234
  rw [h]; exact zz229.mul (by fun_prop)

theorem zz243 (n : ℕ) : Continuous (zz240 n) :=
  (zz241 _).sub (continuous_const.mul zz242)

theorem zz244 (n : ℕ) (x : ℝ) : zz239 n x = zz226 (zz222 n) x := by
  rw [zz239,zz237]; ring

theorem zz245 (n : ℕ) (x : ℝ) : zz240 n x = zz226 (zz239 n) x := by
  have h : zz222 (n+1) = fun t => zz150 (n+1)*zz228 t + zz239 n t := by
    funext t; dsimp [zz239]; ring
  rw [zz240,zz244,h,zz231 (f := fun t => zz150 (n+1)*zz228 t) (continuous_const.mul zz229) (zz241 n),
    zz232]
  ring

private theorem zz246 (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |zz239 n x| ≤ 12*zz150 n := by
  rw [zz244]
  have hm := (zz158 n).le
  exact (zz233 (by positivity : 0 ≤ 4*zz150 n) (zz238 n) hx).trans_eq (by ring)

private theorem zz247 (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |zz240 n x| ≤ 36*zz150 n := by
  rw [zz245]
  have hm := (zz158 n).le
  exact (zz233 (by positivity : 0 ≤ 12*zz150 n) (fun _ => zz246 n) hx).trans_eq (by ring)

theorem zz248 (n : ℕ) (hn : 25 ≤ n) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |zz240 (n+1) x| ≤ (2/3)*zz150 (n+1) := by
  have h : zz239 (n+1) = fun t => zz150 (n+1)*zz226 zz228 t + zz240 n t := by
    funext t; dsimp [zz240]; ring
  rw [zz245,h,zz231 (f := fun t => zz150 (n+1)*zz226 zz228 t) (continuous_const.mul zz242) (zz243 n),
    zz232]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos (zz158 _)]
  have hm := (zz158 n).le
  have h₁ := zz233 (by norm_num : (0:ℝ) ≤ 1/6) (fun t ht => zz235 t ht) hx
  have h₂ := zz233 (by positivity : 0 ≤ 36*zz150 n) (fun _ => zz247 n) hx
  have h₃ := mul_le_mul_of_nonneg_left h₁ (zz158 (n+1)).le
  have hn' : (25:ℝ) ≤ n := by exact_mod_cast hn
  have hg := zz159 n (by omega)
  have h₄ := mul_le_mul_of_nonneg_right (show 648 ≤ zz151 n by
    nlinarith [sq_nonneg ((n:ℝ)-25)]) hm
  rw [← zz155] at h₄
  linarith

end Z

namespace Z

noncomputable def zz249 (n : ℕ) : ℝ := 1/zz151 n

theorem zz250 (n : ℕ) : 0 < zz249 n := one_div_pos.mpr (zz157 n)

theorem zz251 (n : ℕ) : zz249 n = zz150 n / zz150 (n+1) := by
  rw [zz155,zz249]
  field_simp [(zz158 n).ne']

theorem zz252 (n : ℕ) (hn : 1 ≤ n) : zz249 n ≤ 1/((n:ℝ)+1)^2 :=
  one_div_le_one_div_of_le (by positivity) (zz159 n hn)

theorem zz253 (n : ℕ) (hn : 50 ≤ n) : 1/(4*((n:ℝ)+1)^3) ≤ zz249 n - zz249 (n+1) := by
  let x : ℝ := (n:ℝ)+1
  have hx : 3 ≤ x := by
    have : (50:ℝ) ≤ n := by exact_mod_cast hn
    dsimp [x]; linarith
  have hpos : 0 < x := by linarith
  have h₀ : zz151 n ≤ 2*x^2 := zz160 n
  have h₁ : zz151 (n+1) ≤ 2*(x+1)^2 := by simpa [x] using zz160 (n+1)
  have h₂ : (x+1)^2 ≤ 2*x^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hx) hpos.le]
  have hprod : zz151 n * zz151 (n+1) ≤ (2*x^2)*(4*x^2) :=
    mul_le_mul h₀ (by linarith) (zz157 _).le (by positivity)
  have hgap := zz162 n hn
  change 2*x ≤ _ at hgap
  have hnum := mul_le_mul_of_nonneg_left hgap (show 0 ≤ 4*x^3 by positivity)
  change 1/(4*x^3) ≤ 1/zz151 n - 1/zz151 (n+1)
  rw [div_sub_div _ _ (zz157 n).ne' (zz157 (n+1)).ne']
  apply (div_le_div_iff₀ (by positivity) (mul_pos (zz157 _) (zz157 _))).mpr
  nlinarith only [hprod,hnum]

end Z

namespace Z
open OMA.S_oeis_a129817

theorem zz254 (n : ℕ) : zz175 (n+1) = zz173 (n+1) + zz173 n := by
  have h := congrArg (PowerSeries.coeff (n+1)) zz188
  rw [map_add, show PowerSeries.coeff (n+1) (PowerSeries.X * PowerSeries.mk zz173) =
    PowerSeries.coeff n (PowerSeries.mk zz173) by
      simp] at h
  simpa only [PowerSeries.coeff_mk] using h

theorem zz255 (n : ℕ) :
    a (2*(n+2)) = b (2*(n+2)) + b (2*(n+1)) := by
  have h := congrArg zz64 (zz254 (n+1))
  rw [map_add, ← zz208 n, ← zz208 (n+1), ← zz209 (n+1)] at h
  exact_mod_cast h

end Z

namespace Z
open OMA.S_oeis_a129817

noncomputable def zz256 (n : ℕ) : ℝ := Real.exp 1 * b (2*n)
noncomputable def zz257 (n : ℕ) : ℝ := Real.exp 1 * a (2*n)

theorem zz258 (n : ℕ) (hn : 26 ≤ n) :
    |zz256 (n+2) - zz150 (n+2) + zz150 (n+1)/6| ≤ 2*zz150 n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have h := zz248 k (by omega) (x := 1) (by constructor <;> norm_num)
  have h' := mul_le_mul_of_nonneg_left h (Real.exp_pos 1).le
  have he : Real.exp 1 * zz228 1 = 1 := by
    rw [zz228,←Real.exp_add]; norm_num
  have he' : Real.exp 1 * zz240 (k+1) 1 =
      zz256 (k+1+2)-zz150 (k+1+2)+zz150 (k+1+1)/6 := by
    rw [zz240,zz239,zz224,zz234,zz256]
    linear_combination -(zz150 (k+1+2) - zz150 (k+1+1)/6)*he
  rw [←he',abs_mul,abs_of_pos (Real.exp_pos _)]
  apply h'.trans
  have h3 := mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le (zz158 (k+1)).le
  linarith

theorem zz259 (n : ℕ) (hn : 27 ≤ n) :
    |zz257 (n+2) - zz150 (n+2) - (5/6)*zz150 (n+1)| ≤ 3*zz150 n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have h₁ := abs_le.mp (zz258 (k+1) (by omega))
  have h₂ := abs_le.mp (zz258 k (by omega))
  have h₃ : zz257 (k+1+2) = zz256 (k+1+2) + zz256 (k+1+1) := by
    rw [zz257,zz255]; push_cast; dsimp [zz256]; ring
  have g := zz159 k (by omega)
  have hk : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have h₄ := mul_le_mul_of_nonneg_right (show 4 ≤ zz151 k by
    nlinarith [sq_nonneg ((k:ℝ)-1)]) (zz158 k).le
  rw [← zz155] at h₄
  rw [h₃,abs_le]
  constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2,(zz158 (k+1)).le]

noncomputable def zz260 (n : ℕ) : ℝ := zz256 n / zz150 n
noncomputable def zz261 (n : ℕ) : ℝ := zz257 n / zz150 n

private theorem zz262 (n : ℕ) {v t C : ℝ}
    (h : |v - zz150 (n+2) + t*zz150 (n+1)| ≤ C*zz150 n) :
    |v / zz150 (n+2) - 1 + t*zz249 (n+1)| ≤ C*zz249 n*zz249 (n+1) := by
  simp only [zz251]
  have hp := (zz158 (n+2)).ne'
  have hq := (zz158 (n+1)).ne'
  rw [show v/zz150 (n+2)-1+t*(zz150 (n+1)/zz150 (n+2)) =
      (v-zz150 (n+2)+t*zz150 (n+1))/zz150 (n+2) by field_simp,
    abs_div,abs_of_pos (zz158 _), div_le_iff₀ (zz158 _)]
  apply h.trans_eq
  field_simp [hp,hq]

theorem zz263 (n : ℕ) (hn : 27 ≤ n) :
    |zz260 (n+2)-1+zz249 (n+1)/6| ≤ 2*zz249 n*zz249 (n+1) ∧
    |zz261 (n+2)-1-(5/6)*zz249 (n+1)| ≤ 3*zz249 n*zz249 (n+1) := by
  constructor
  · simpa [zz260,div_eq_mul_inv,mul_comm (6:ℝ)⁻¹] using
      zz262 n (t := 1/6) (C := 2) (v := zz256 (n+2))
        (by simpa [div_eq_mul_inv,mul_comm (6:ℝ)⁻¹] using zz258 n (by omega))
  · simpa [zz261,sub_eq_add_neg] using zz262 n (t := -(5/6)) (C := 3) (v := zz257 (n+2))
        (by simpa [sub_eq_add_neg] using zz259 n hn)

end Z

namespace Z

theorem zz264 (n : ℕ) (hn : 158 ≤ n) :
    zz260 (n+2) < zz260 (n+3) ∧ zz261 (n+3) < zz261 (n+2) := by
  let H : ℝ := 1/((n:ℝ)+1)^2
  have hh : 0 ≤ H := by dsimp [H]; positivity
  have h₀ : zz249 n ≤ H := zz252 n (by omega)
  have g₀ := zz253 n (by omega)
  have g₁ := zz253 (n+1) (by omega)
  push_cast at g₁
  have gpos : 0 < 1/(4*((n:ℝ)+1)^3) := by positivity
  have gpos' : 0 < 1/(4*((n:ℝ)+1+1)^3) := by positivity
  have h₁ : zz249 (n+1) ≤ H := by linarith
  have h₂ : zz249 (n+2) ≤ H := by linarith
  have p₀ := mul_le_mul h₀ h₁ (zz250 _).le hh
  have p₁ := mul_le_mul h₁ h₂ (zz250 _).le hh
  have hc : 6*(H*H) < 1/(24*((n:ℝ)+1+1)^3) := by
    dsimp [H]
    rw [show 6*(1/((n:ℝ)+1)^2*(1/((n:ℝ)+1)^2)) = 6/((n:ℝ)+1)^4 by
      field_simp [show (n:ℝ)+1 ≠ 0 by positivity]]
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [←sub_pos]; push_cast; ring_nf; positivity
  obtain ⟨hb,ha⟩ := zz263 n (by omega)
  obtain ⟨hb',ha'⟩ := zz263 (n+1) (by omega)
  rw [abs_le] at hb ha hb' ha'
  have hg' : 6*(H*H) < (zz249 (n+1)-zz249 (n+2))/6 := by
    apply lt_of_lt_of_le hc
    convert (div_le_div_of_nonneg_right g₁ (by norm_num : (0:ℝ) ≤ 6)) using 1
    field_simp [show (n:ℝ)+1+1 ≠ 0 by positivity]
    ring
  constructor
  · linarith [hb.2,hb'.1,mul_nonneg hh hh]
  · linarith [ha.1,ha'.2]

end Z

namespace AlternatingScan

/-- Successive factorial-weighted coefficients of the polynomial for 2n+2 letters. -/
def zz265 (N j : ℕ) (carry : ℤ) : List ℤ → List ℤ
  | [] => [carry]
  | p :: ps => carry :: zz265 N (j+1)
      (-((N:ℤ)-j)*carry - ((N:ℤ)-1-j)*p) ps

def zz266 (n : ℕ) (previous : List ℤ) : List ℤ :=
  zz265 (2*(n+1)) 0 0 (previous ++ [0])

def zz267 : ℕ → List ℤ
  | 0 => [1]
  | n+1 => zz266 n (zz267 n)

/-- Compare both successive ratios while retaining the two adjacent reverse counts. -/
def zz268 (e₀ previous b₀ e₁ b₁ : ℤ) : Bool :=
  decide (e₀ * (b₁+b₀) < e₁ * (b₀+previous) ∧ e₁ * b₀ < e₀ * b₁)

def zz269 : ℕ → ℕ → List ℤ → ℤ → Bool
  | 0, _, _, _ => true
  | steps+1, n, prev, bPrev =>
    let next := zz266 n prev
    let b := prev.sum
    zz268 (prev.getLastD 0) bPrev b (next.getLastD 0) next.sum &&
      zz269 steps (n+1) next b

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem zz270 : zz269 158 3 (zz267 3) (zz267 2).sum = true := by decide +kernel

end AlternatingScan

namespace OMA.S_oeis_a129817

private def zz271 (k : ℕ) : ℕ :=
  if k = 0 then 1 else if k = 1 then 0 else k

private theorem zz272 {k n : ℕ} (hn : 2 ≤ n) (hk : k < n) : zz271 k < n := by
  unfold zz271
  split_ifs <;> omega

private theorem zz273 {j k : ℕ} (h : zz271 j = zz271 k) : j = k := by
  unfold zz271 at h
  split_ifs at h <;> omega

private theorem zz274 (k : ℕ) : zz271 k ≠ 2 * k := by
  unfold zz271
  split_ifs <;> omega

/-- Interleave a permutation of the lower half and its reflected upper half. -/
private def zz275 {n : ℕ} (hn : 2 ≤ n) (i : Fin (2*n)) : Fin (2*n) :=
  if i.val % 2 = 0 then
    ⟨zz271 (i.val / 2), by have := zz272 hn (k := i.val / 2) (by omega); omega⟩
  else
    ⟨2*n-1-zz271 ((2*n-1-i.val)/2), by omega⟩

private theorem zz276 {n : ℕ} (hn : 2 ≤ n) : Function.Injective (zz275 hn) := by
  intro i j hij
  have h := congrArg Fin.val hij
  have hi := i.isLt
  have hj := j.isLt
  have h₁ := zz272 hn (k := i.val/2) (by omega)
  have h₂ := zz272 hn (k := j.val/2) (by omega)
  have h₃ := zz272 hn (k := (2*n-1-i.val)/2) (by omega)
  have h₄ := zz272 hn (k := (2*n-1-j.val)/2) (by omega)
  apply Fin.ext
  unfold zz275 at h
  split_ifs at h <;> simp only at h
  · have := zz273 h
    omega
  · omega
  · omega
  · have he : zz271 ((2*n-1-i.val)/2) = zz271 ((2*n-1-j.val)/2) := by omega
    have := zz273 he
    omega

private noncomputable def zz277 {n : ℕ} (hn : 2 ≤ n) : Equiv.Perm (Fin (2*n)) :=
  Equiv.ofBijective (zz275 hn) (Finite.injective_iff_bijective.mp (zz276 hn))

theorem zz278 {n : ℕ} (hn : 2 ≤ n) : 0 < b (2*n) := by
  classical
  apply Finset.card_pos.mpr
  refine ⟨zz277 hn, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
  · intro i j hij
    have hi := i.isLt
    have hj := j.isLt
    have h₁ := zz272 hn (k := i.val/2) (by omega)
    have h₂ := zz272 hn (k := j.val/2) (by omega)
    have h₃ := zz272 hn (k := (2*n-1-i.val)/2) (by omega)
    have h₄ := zz272 hn (k := (2*n-1-j.val)/2) (by omega)
    constructor
    · rintro ⟨k, hk⟩
      change (zz275 hn i).val < (zz275 hn j).val
      unfold zz275
      split_ifs <;> simp only <;> omega
    · rintro ⟨k, hk⟩
      change (zz275 hn j).val < (zz275 hn i).val
      unfold zz275
      split_ifs <;> simp only <;> omega
  · intro i he
    have hi := i.isLt
    have h := congrArg Fin.val he
    change (zz275 hn i).val = i.val at h
    unfold zz275 at h
    split_ifs at h <;> simp only at h
    · have := zz274 (i.val/2)
      omega
    · have := zz274 ((2*n-1-i.val)/2)
      have := zz272 hn (k := (2*n-1-i.val)/2) (by omega)
      omega

private def zz279 {n : ℕ} (i : Fin (2*n)) : Fin (2*n) :=
  if h : i.val % 2 = 0 then ⟨i.val+1, by have := i.isLt; omega⟩
  else ⟨i.val-1, by have := i.isLt; omega⟩

private theorem zz280 {n : ℕ} (i : Fin (2*n)) : zz279 (zz279 i) = i := by
  have val_eq (x : Fin (2*n)) : (zz279 x).val =
      if x.val % 2 = 0 then x.val+1 else x.val-1 := by
    unfold zz279
    split <;> simp_all
  apply Fin.ext
  simp only [val_eq]
  split_ifs <;> omega

private def zz281 (n : ℕ) : Equiv.Perm (Fin (2*n)) :=
  ⟨zz279, zz279, zz280, zz280⟩

theorem zz282 (n : ℕ) : 0 < a (2*n) := by
  classical
  apply Finset.card_pos.mpr
  refine ⟨zz281 n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
  · intro i j hij
    constructor
    · rintro ⟨k, hk⟩
      change (zz279 j).val < (zz279 i).val
      unfold zz279
      split_ifs <;> simp only <;> omega
    · rintro ⟨k, hk⟩
      change (zz279 i).val < (zz279 j).val
      unfold zz279
      split_ifs <;> simp only <;> omega
  · intro i he
    have h := congrArg Fin.val he
    change (zz279 i).val = i.val at h
    unfold zz279 at h
    split_ifs at h <;> simp only at h <;> omega

theorem zz283 {n : ℕ} (hn : 2 ≤ n) :
    (r n < r (n+1) ∧ s (n+1) < s n) ↔
      (E (2*n) * a (2*(n+1)) < E (2*(n+1)) * a (2*n) ∧
       E (2*(n+1)) * b (2*n) < E (2*n) * b (2*(n+1))) := by
  have ha : (0 : ℝ) < a (2*n) := by exact_mod_cast zz282 n
  have ha' : (0 : ℝ) < a (2*(n+1)) := by exact_mod_cast zz282 (n+1)
  have hb : (0 : ℝ) < b (2*n) := by exact_mod_cast zz278 hn
  have hb' : (0 : ℝ) < b (2*(n+1)) := by
    exact_mod_cast zz278 (n := n+1) (by omega)
  unfold r s
  rw [div_lt_div_iff₀ ha ha', div_lt_div_iff₀ hb' hb]
  norm_cast

end OMA.S_oeis_a129817

namespace Z
open AlternatingScan OMA.S_oeis_a129817

noncomputable def zz284 (n j : ℕ) : ℚ := j.factorial * zz206 n j

theorem zz285 (n j : ℕ) :
    zz284 (n+1) (j+1) = -(2*((n:ℚ)+1)-j)*zz284 (n+1) j -
      (2*(n:ℚ)+1-j)*zz284 n j := by
  simp only [zz284,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  linear_combination (j.factorial : ℚ)*zz207 n j

private theorem zz286 (N j : ℕ) (c : ℤ) (p : List ℤ) :
    (zz265 N j c p).length = p.length+1 := by
  induction p generalizing j c with
  | nil => rfl
  | cons x p ih => simp [zz265,ih]

private theorem zz287 (n j : ℕ) (c : ℤ) (p : List ℤ) (hc : (c : ℚ) = zz284 (n+1) j)
    (hp : p.map (Int.cast : ℤ → ℚ) = (List.range' j p.length).map (zz284 n)) :
    (zz265 (2*(n+1)) j c p).map (Int.cast : ℤ → ℚ) =
      (List.range' j (p.length+1)).map (zz284 (n+1)) := by
  induction p generalizing j c with
  | nil => simp [zz265,hc, List.range']
  | cons x p ih =>
    simp only [List.length_cons, List.range'_succ, List.map_cons,List.cons.injEq] at hp
    simp only [zz265,List.map_cons,List.length_cons,List.range'_succ,List.cons.injEq]
    refine ⟨hc, ?_⟩
    have hnew := ih (j+1) (-(((2*(n+1):ℕ):ℤ)-j)*c - (((2*(n+1):ℕ):ℤ)-1-j)*x)
      (by push_cast; rw [zz285,hc,hp.1]; ring) hp.2
    exact hnew

theorem zz288 (n : ℕ) : (zz267 n).length = 2*n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [zz267,zz266,zz286,ih]; omega

theorem zz289 {n j : ℕ} (hj : 2*n < j) : zz284 n j = 0 := by
  simp [zz284,zz206,Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (zz212 n).1 hj)]

theorem zz290 (n : ℕ) :
    (zz267 n).map (Int.cast : ℤ → ℚ) = (List.range (2*n+1)).map (zz284 n) := by
  induction n with
  | zero => simp [zz267,zz284,zz206,zz173,List.range_succ]
  | succ n ih =>
    let p := zz267 n ++ [0]
    have hl : p.length = 2*n+2 := by simp [p,zz288]
    have hp : p.map (Int.cast : ℤ → ℚ) = (List.range' 0 p.length).map (zz284 n) := by
      rw [hl,← List.range_eq_range',List.range_succ]
      simp [p,ih,zz289 (show 2*n < 2*n+1 by omega)]
    have h := zz287 n 0 0 p (by simp [zz284,zz218]) hp
    rw [hl, ← List.range_eq_range'] at h
    change (zz265 (2*(n+1)) 0 0 p).map _ = _
    rw [show 2*(n+1)+1 = 2*n+2+1 by omega]
    exact h

private theorem zz291 (f : ℕ → ℚ) (k : ℕ) :
    ((List.range k).map f).sum = ∑ j ∈ Finset.range k, f j := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.range_succ,Finset.sum_range_succ,ih]

theorem zz292 (n : ℕ) : (((zz267 (n+1)).sum : ℤ) : ℚ) = (b (2*(n+1)) : ℚ) := by
  have h := congrArg List.sum (zz290 (n+1))
  rw [zz291] at h
  have hc : (((zz267 (n+1)).sum : ℤ) : ℚ) = ((zz267 (n+1)).map (Int.cast : ℤ → ℚ)).sum :=
    map_list_sum (Int.castRingHom ℚ) _
  rw [hc,h,zz208]
  change _ = (zz173 (n+1)).sum (fun j c => c*(j.factorial : ℚ))
  rw [Polynomial.sum_over_range' _ (by simp) (2*(n+1)+1) (by have := (zz212 (n+1)).1; omega)]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

theorem zz293 (n : ℕ) : (((zz267 (n+1)).getLastD 0 : ℤ) : ℚ) = (E (2*(n+1)) : ℚ) := by
  have h := congrArg (fun l : List ℚ => l.getLastD ((0:ℤ):ℚ)) (zz290 (n+1))
  simp only [List.getLastD_map] at h
  rw [List.range_succ,List.map_append] at h
  simp at h
  simp only [List.getLastD_eq_getLast?]
  rw [h,zz284,zz206,(zz212 _).2,zz126]

theorem zz294 (m : ℕ) (h : zz268
    ((zz267 (m+2)).getLastD 0) (zz267 (m+1)).sum (zz267 (m+2)).sum
    ((zz267 (m+3)).getLastD 0) (zz267 (m+3)).sum = true) :
    r (m+2) < r (m+3) ∧ s (m+3) < s (m+2) := by
  apply (zz283 (n := m+2) (by omega)).mpr
  unfold zz268 at h
  have hz := of_decide_eq_true h
  have hq :
      ((zz267 (m+2)).getLastD 0 : ℚ) * ((zz267 (m+3)).sum + ((zz267 (m+2)).sum : ℚ)) <
        ((zz267 (m+3)).getLastD 0 : ℚ) * ((zz267 (m+2)).sum + ((zz267 (m+1)).sum : ℚ)) ∧
      ((zz267 (m+3)).getLastD 0 : ℚ) * (zz267 (m+2)).sum <
        ((zz267 (m+2)).getLastD 0 : ℚ) * (zz267 (m+3)).sum := by exact_mod_cast hz
  simp only [zz293,zz292] at hq
  rw [zz255 (m+1),zz255 m]
  exact_mod_cast hq

theorem zz295 (steps m : ℕ)
    (h : zz269 steps (m+2) (zz267 (m+2)) (zz267 (m+1)).sum = true) :
    ∀ j < steps, r (m+2+j) < r (m+2+j+1) ∧ s (m+2+j+1) < s (m+2+j) := by
  induction steps generalizing m with
  | zero => simp
  | succ steps ih =>
    change (_ && zz269 steps (m+3) (zz267 (m+3)) (zz267 (m+2)).sum) = true at h
    obtain ⟨h₀,ht⟩ := Bool.and_eq_true_iff.mp h
    intro j hj
    cases j with
    | zero => exact zz294 m h₀
    | succ j =>
      have hh := ih (m+1) ht j (by omega)
      simpa only [show m+2+(j+1) = m+1+2+j by omega] using hh

theorem zz296 {n : ℕ} (hl : 3 ≤ n) (hu : n ≤ 160) :
    r n < r (n+1) ∧ s (n+1) < s n := by
  have h := zz295 158 1 zz270 (n-3) (by omega)
  simpa only [show 1+2+(n-3) = n by omega] using h

end Z

namespace Z
open OMA.S_oeis_a129817 Filter
open scoped Topology

private theorem zz297 : Tendsto zz249 atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall fun n => (zz250 n).le) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  apply (zz252 n hn).trans
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith [sq_nonneg (n:ℝ), Nat.cast_nonneg (α := ℝ) n]

private theorem zz298 (p : ℕ → ℝ) (c M : ℝ)
    (h : ∀ n, 27 ≤ n → |p (n+2)-1+c*zz249 (n+1)| ≤ M*zz249 n*zz249 (n+1)) :
    Tendsto p atTop (𝓝 1) := by
  have h₁ := (tendsto_add_atTop_iff_nat 1).mpr zz297
  have h₂ : Tendsto (fun n => M*zz249 n*zz249 (n+1)) atTop (𝓝 0) := by
    simpa using ((zz297.const_mul M).mul h₁)
  have h₃ : Tendsto (fun n => 1-c*zz249 (n+1)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (h₁.const_mul c)
  apply (tendsto_add_atTop_iff_nat 2).mp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun n => (1-c*zz249 (n+1))-M*zz249 n*zz249 (n+1)) atTop (𝓝 1) by simpa using h₃.sub h₂)
    (show Tendsto (fun n => (1-c*zz249 (n+1))+M*zz249 n*zz249 (n+1)) atTop (𝓝 1) by simpa using h₃.add h₂) ?_ ?_
  all_goals
    filter_upwards [eventually_ge_atTop 27] with n hn
    obtain ⟨hl,hu⟩ := abs_le.mp (h n hn)
    linarith

private theorem zz299 (n : ℕ) : r n = Real.exp 1 / zz261 n := by
  rw [r,zz261,zz257,zz150,div_div_eq_mul_div]
  rw [mul_div_mul_left _ _ (Real.exp_pos 1).ne']

private theorem zz300 (n : ℕ) : s n = Real.exp 1 / zz260 n := by
  rw [s,zz260,zz256,zz150,div_div_eq_mul_div]
  rw [mul_div_mul_left _ _ (Real.exp_pos 1).ne']

theorem zz301 :
    Tendsto r atTop (𝓝 (Real.exp 1)) ∧ Tendsto s atTop (𝓝 (Real.exp 1)) := by
  have h₁ := zz298 zz261 (-(5/6)) 3 (fun n hn => by
    simpa [sub_eq_add_neg] using (zz263 n hn).2)
  have h₂ := zz298 zz260 (1/6) 2 (fun n hn => by
    simpa [div_eq_mul_inv,mul_comm (6:ℝ)⁻¹] using (zz263 n hn).1)
  constructor
  · rw [funext zz299]
    simpa only [Pi.div_def,div_one] using (tendsto_const_nhds (x := Real.exp 1)).div h₁ (by norm_num)
  · rw [funext zz300]
    simpa only [Pi.div_def,div_one] using (tendsto_const_nhds (x := Real.exp 1)).div h₂ (by norm_num)

theorem zz302 (n : ℕ) (hn : 3 ≤ n) : r n < r (n+1) ∧ s (n+1) < s n := by
  by_cases hsmall : n ≤ 160
  · exact zz296 hn hsmall
  let k := n-2
  have h := zz264 k (by dsimp [k]; omega)
  rw [show k+2 = n by dsimp [k]; omega,show k+3 = n+1 by dsimp [k]; omega] at h
  have ha : 0 < zz261 (n+1) := by
    unfold zz261 zz257
    exact div_pos (mul_pos (Real.exp_pos _) (Nat.cast_pos.mpr (zz282 _))) (zz158 _)
  have hb : 0 < zz260 n := by
    unfold zz260 zz256
    exact div_pos (mul_pos (Real.exp_pos _) (Nat.cast_pos.mpr (zz278 (by omega)))) (zz158 _)
  rw [zz299,zz299,zz300,zz300]
  exact ⟨div_lt_div_of_pos_left (Real.exp_pos _) ha h.2,
    div_lt_div_of_pos_left (Real.exp_pos _) hb h.1⟩

theorem zz303 (n : ℕ) (hn : 3 ≤ n) : r n < Real.exp 1 ∧ Real.exp 1 < s n := by
  have chain (j : ℕ) (hj : n+1 ≤ j) : r (n+1) ≤ r j ∧ s j ≤ s (n+1) := by
    induction j,hj using Nat.le_induction with
    | base => exact ⟨le_rfl,le_rfl⟩
    | succ j hj ih =>
      have step := zz302 j (by omega)
      exact ⟨ih.1.trans step.1.le,step.2.le.trans ih.2⟩
  have hl := ge_of_tendsto zz301.1 ((eventually_ge_atTop (n+1)).mono fun j hj => (chain j hj).1)
  have hu := le_of_tendsto zz301.2 ((eventually_ge_atTop (n+1)).mono fun j hj => (chain j hj).2)
  exact ⟨(zz302 n hn).1.trans_le hl,hu.trans_lt (zz302 n hn).2⟩

end Z

theorem OMA.solution : type_of% @OMA.S_oeis_a129817.main :=
  ⟨Z.zz303, Z.zz302, Z.zz301⟩
