import OMAStatements.S_arxiv_2412_10214

namespace OMA_Helpers

open OMA.S_arxiv_2412_10214

/- The left step records whether the insertion leaves a gap to its left. -/
private def leftStep {n} (w : Gaps n) (i : Letter n) : ℕ :=
  w.leftAfter i + bit i w.first - w.leftBefore i

private theorem side_iff {n} {e i : Letter n} {b a : ℕ} :
    Side e i b a ↔ b ≤ a + bit i e ∧ a + bit i e ≤ b + 1 ∧
      (i = e → a + bit i e = 0) := by
  by_cases hi : i < e
  · simp [Side, bit, hi, ne_of_lt hi]
    omega
  · by_cases he : i = e <;> simp [Side, bit, hi, he]
    omega

private theorem leftStep_spec {n} {w : Gaps n} (h : Valid w) (i : Letter n) :
    w.leftBefore i + leftStep w i = w.leftAfter i + bit i w.first ∧
    leftStep w i ≤ 1 ∧
    (i < w.first → 0 < w.leftBefore i + leftStep w i) ∧
    (i = w.first → w.leftBefore i + leftStep w i = 0) := by
  rcases side_iff.mp (h.1 i) with ⟨hb, ha, he⟩
  have ht : w.leftBefore i + leftStep w i = w.leftAfter i + bit i w.first := by
    unfold leftStep
    omega
  refine ⟨ht, by omega, ?_, ?_⟩
  · intro hi
    simp [ht, bit, hi]
  · simpa only [ht] using he

private theorem before_last {n} {e : Letter n} {b : ℕ}
    (h : Side e (Fin.last n) b 0) : b = 0 := by
  simp only [Side, if_neg (not_lt.mpr (Fin.le_last e))] at h
  split at h <;> omega

private theorem gaps_ext {n} {w v : Gaps n} (hw : Valid w) (hv : Valid v)
    (hl : w.last = v.last) (hb : w.leftBefore = v.leftBefore)
    (hd : w.rightBefore = v.rightBefore) (hs : w.rightAfter = v.rightAfter)
    (hc : leftStep w = leftStep v) : w = v := by
  have H := leftStep_spec hw
  have J := leftStep_spec hv
  rw [← hb, ← hc] at J
  have hf : w.first = v.first := by
    apply le_antisymm <;> apply le_of_not_gt <;> intro hi
    · exact (Nat.ne_of_gt ((H _).2.2.1 hi)) ((J _).2.2.2 rfl)
    · exact (Nat.ne_of_gt ((J _).2.2.1 hi)) ((H _).2.2.2 rfl)
  have ha : w.leftAfter = v.leftAfter := by
    funext i
    have H' := (H i).1
    have J' := (J i).1
    rw [← hf] at J'
    omega
  cases w
  cases v
  congr

private def zeroes {n} (b c : Letter n → ℕ) : Finset (Letter n) :=
  Finset.univ.filter fun i => b i + c i = 0

private theorem mem_zeroes {n} {b c : Letter n → ℕ} {i : Letter n} :
    i ∈ zeroes b c ↔ b i + c i = 0 := by simp only [zeroes, Finset.mem_filter, Finset.mem_univ, true_and]

/- The first letter is the earliest insertion with no gap on its left. -/
private def repair {n} (e : Letter n) (b d s c : Letter n → ℕ)
    (h : b (Fin.last n) + c (Fin.last n) = 0) : Gaps n :=
  let f := (zeroes b c).min' ⟨_, mem_zeroes.mpr h⟩
  ⟨f, e, (fun i => b i + c i - bit i f), b, d, s⟩

private theorem repair_spec {n} (e : Letter n) (b d s c : Letter n → ℕ)
    (h : b (Fin.last n) + c (Fin.last n) = 0) (hc : ∀ i, c i ≤ 1) :
    (∀ i, Side (repair e b d s c h).first i (b i) ((repair e b d s c h).leftAfter i)) ∧
    (∀ i, (repair e b d s c h).leftAfter i + bit i (repair e b d s c h).first = b i + c i) ∧
    leftStep (repair e b d s c h) = c := by
  let f := (repair e b d s c h).first
  have hf : b f + c f = 0 := mem_zeroes.mp ((zeroes b c).min'_mem ⟨Fin.last n, mem_zeroes.mpr h⟩)
  have hp (i : Letter n) (hi : i < f) : 0 < b i + c i := by
    by_contra! hz
    exact (not_le_of_gt hi) ((zeroes b c).min'_le _ (mem_zeroes.mpr (by omega)))
  have ht (i : Letter n) : b i + c i - bit i f + bit i f = b i + c i := by
    unfold bit
    split
    · have := hp i ‹_›
      omega
    · omega
  refine ⟨?_, ht, ?_⟩
  · intro i
    change Side f i (b i) (b i + c i - bit i f)
    rw [side_iff, ht]
    exact ⟨by omega, by have := hc i; omega, fun he => he ▸ hf⟩
  · funext i
    change b i + c i - bit i f + bit i f - b i = c i
    rw [ht]
    omega

private theorem rev_adj {n} {i j : Letter n} (h : i.val + 1 = j.val) :
    j.rev.val + 1 = i.rev.val := by
  simp only [Fin.val_rev]
  omega

private theorem bit_rev_add {n} {i j : Letter n} (h : i.val + 1 = j.val) (e : Letter n) :
    bit i e + bit j.rev e.rev = 1 := by
  simp only [bit, Fin.lt_def, Fin.val_rev]
  split <;> split <;> omega

private theorem side_rev_at {n} {e i : Letter n} {b a : ℕ} (H : Side e i b a) :
    Side e.rev i.rev a b := by
  have hl : i.rev < e.rev ↔ e < i := by
    simp only [Fin.lt_def, Fin.val_rev]
    omega
  have he : i.rev = e.rev ↔ i = e := Fin.rev_injective.eq_iff
  rcases lt_trichotomy i e with h | rfl | h
  · simpa [Side, hl, he, h, not_lt_of_gt h, ne_of_lt h] using H
  · simpa [Side, and_comm] using H
  · simpa [Side, hl, he, h, not_lt_of_gt h, ne_of_gt h] using H

private theorem side_rev {n} {e : Letter n} {b a : Letter n → ℕ}
    (h : ∀ i, Side e i (b i) (a i)) (i : Letter n) :
    Side e.rev i (a i.rev) (b i.rev) := by
  simpa only [Fin.rev_rev] using side_rev_at (h i.rev)

private def prevRev {n} (i : Letter n) : Letter n :=
  ⟨n - (i.val + 1), by omega⟩

/- Reverse the left steps with a shift, complementing each nonterminal step. -/
private def flipStep {n} (c : Letter n → ℕ) (i : Letter n) : ℕ :=
  if i = Fin.last n then 0 else 1 - c (prevRev i)

private theorem flipStep_flipStep {n} {c : Letter n → ℕ}
    (hc : ∀ i, c i ≤ 1) (hz : c (Fin.last n) = 0) : flipStep (flipStep c) = c := by
  funext i
  by_cases h : i = Fin.last n
  · simp [flipStep, h, hz]
  · have hi : i.val ≠ n := fun hi => h (Fin.ext hi)
    have h' : prevRev i ≠ Fin.last n := by
      intro he
      have hh := congrArg Fin.val he
      simp only [prevRev, Fin.val_last] at hh
      omega
    have hh : prevRev (prevRev i) = i := by
      apply Fin.ext
      change n - (n - (i.val + 1) + 1) = i.val
      omega
    simp only [flipStep, if_neg h, if_neg h', hh]
    have := hc i
    omega

private theorem flipStep_le {n} (c : Letter n → ℕ) (i : Letter n) : flipStep c i ≤ 1 := by
  unfold flipStep
  split <;> omega

private theorem flip_final {n} (w : Words (n + 1)) :
    w.val.leftBefore (Fin.last n).rev + flipStep (leftStep w.val) (Fin.last n) = 0 := by
  simp [flipStep, w.property.2.2.1]

private def rightData {n} (w : Words (n + 1)) : Gaps n :=
  repair w.val.last.rev (fun i => w.val.leftBefore i.rev) (fun i => w.val.rightAfter i.rev)
    (fun i => w.val.rightBefore i.rev) (flipStep (leftStep w.val)) (flip_final w)

private theorem rightData_spec {n} (w : Words (n + 1)) :
    (∀ i, Side (rightData w).first i ((rightData w).leftBefore i) ((rightData w).leftAfter i)) ∧
    (∀ i, (rightData w).leftAfter i + bit i (rightData w).first =
      w.val.leftBefore i.rev + flipStep (leftStep w.val) i) ∧
    leftStep (rightData w) = flipStep (leftStep w.val) :=
  repair_spec _ _ _ _ _ _ (flipStep_le _)

private def swapRight {n} (w : Words (n + 1)) : Words (n + 1) := by
  refine ⟨rightData w, ?_⟩
  rcases w.property with ⟨hl, hr, h0, k0, hn, kn, h⟩
  have J := rightData_spec w
  refine ⟨J.1, side_rev hr, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [rightData, repair] using before_last (by simpa [hn] using hl (Fin.last n))
  · simpa [rightData, repair] using kn
  · have ha := J.2.1 (Fin.last n)
    have hz := flip_final w
    omega
  · simpa [rightData, repair] using k0
  · intro i j hij
    change w.val.leftBefore j.rev + w.val.rightAfter j.rev + 1 =
      (rightData w).leftAfter i + w.val.rightBefore i.rev +
        bit i (rightData w).first + bit i w.val.last.rev
    have hk := rev_adj hij
    have h₁ := h j.rev i.rev hk
    obtain ⟨h₂, h₃, -⟩ := leftStep_spec w.property j.rev
    have h₄ := bit_rev_add hk w.val.last
    simp only [Fin.rev_rev] at h₄
    have h₅ := J.2.1 i
    have hi : i ≠ Fin.last n := by
      intro he
      rw [he, Fin.val_last] at hij
      omega
    have hp : prevRev i = j.rev := by
      apply Fin.ext
      simp only [prevRev, Fin.val_rev]
      omega
    simp only [flipStep, if_neg hi, hp] at h₅
    omega

private theorem swapRight_inv {n} : Function.Involutive (@swapRight n) := by
  intro w
  apply Subtype.ext
  apply gaps_ext (swapRight (swapRight w)).property w.property <;>
    try solve | simp [swapRight, rightData, repair]
  change leftStep (rightData (swapRight w)) = leftStep w.val
  rw [(rightData_spec _).2.2]
  change flipStep (leftStep (rightData w)) = leftStep w.val
  rw [(rightData_spec _).2.2]
  exact flipStep_flipStep (fun i => (leftStep_spec w.property i).2.1) (by
    simp [leftStep, bit, w.property.2.2.2.2.1, not_lt.mpr (Fin.le_last w.val.first)])

private def complement {n} (w : Words (n + 1)) : Words (n + 1) := by
  let v : Gaps n := ⟨w.val.first.rev, w.val.last.rev, (fun i => w.val.leftBefore i.rev),
    (fun i => w.val.leftAfter i.rev), (fun i => w.val.rightAfter i.rev),
    (fun i => w.val.rightBefore i.rev)⟩
  refine ⟨v, ?_⟩
  rcases w.property with ⟨hl, hr, h0, k0, hn, kn, h⟩
  refine ⟨side_rev hl, side_rev hr, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [v] using hn
  · simpa [v] using kn
  · simpa [v] using h0
  · simpa [v] using k0
  · intro i j hij
    change w.val.leftAfter j.rev + w.val.rightAfter j.rev + 1 =
      w.val.leftBefore i.rev + w.val.rightBefore i.rev +
        bit i w.val.first.rev + bit i w.val.last.rev
    have hk := rev_adj hij
    have hh := h j.rev i.rev hk
    have hf := bit_rev_add hk w.val.first
    have he := bit_rev_add hk w.val.last
    simp only [Fin.rev_rev] at hf he
    omega

private theorem complement_inv {n} : Function.Involutive (@complement n) := by
  intro w
  apply Subtype.ext
  obtain ⟨⟨f, e, a, b, d, s⟩, h⟩ := w
  simp [complement]

private def reflect {n} (w : Words (n + 1)) : Words (n + 1) := by
  let v : Gaps n := ⟨w.val.last, w.val.first, w.val.rightAfter, w.val.rightBefore,
    w.val.leftBefore, w.val.leftAfter⟩
  refine ⟨v, ?_⟩
  rcases w.property with ⟨hl, hr, h0, k0, hn, kn, h⟩
  refine ⟨hr, hl, k0, h0, kn, hn, ?_⟩
  intro i j hij
  simpa [v, add_comm, add_left_comm] using h i j hij

private theorem reflect_inv {n} : Function.Involutive (@reflect n) := by
  intro w
  obtain ⟨⟨f, e, a, b, d, s⟩, h⟩ := w
  rfl

private theorem sum_rev {n} (f : Letter n → ℕ) :
    (∑ i : Letter n, f i.rev) = ∑ i : Letter n, f i :=
  Equiv.sum_comp Fin.revPerm f

private theorem swapRight_counts {n} (w : Words (n + 1)) :
    (counts (n + 1) (swapRight w)).q = (counts (n + 1) w).q ∧
    (counts (n + 1) (swapRight w)).r = (counts (n + 1) w).s ∧
    (counts (n + 1) (swapRight w)).s = (counts (n + 1) w).r :=
  ⟨sum_rev _, sum_rev _, sum_rev _⟩

private theorem complement_counts {n} (w : Words (n + 1)) :
    counts (n + 1) (complement w) =
      ⟨(counts (n + 1) w).q, (counts (n + 1) w).p,
       (counts (n + 1) w).s, (counts (n + 1) w).r⟩ := by
  change Counts.mk (∑ i : Letter n, w.val.leftBefore i.rev) (∑ i : Letter n, w.val.leftAfter i.rev)
    (∑ i : Letter n, w.val.rightAfter i.rev) (∑ i : Letter n, w.val.rightBefore i.rev) = _
  rw [sum_rev, sum_rev, sum_rev, sum_rev]
  rfl

private theorem reflect_counts {n} (w : Words (n + 1)) :
    counts (n + 1) (reflect w) =
      ⟨(counts (n + 1) w).s, (counts (n + 1) w).r,
       (counts (n + 1) w).q, (counts (n + 1) w).p⟩ := rfl

end OMA_Helpers

open OMA.S_arxiv_2412_10214 OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_arxiv_2412_10214.main := by
  intro k
  cases k with
  | zero =>
    exact ⟨⟨Equiv.refl _, fun _ => rfl⟩, ⟨Equiv.refl _, fun _ => rfl⟩,
      ⟨Equiv.refl _, fun _ => rfl⟩, ⟨Equiv.refl _, fun _ => rfl⟩⟩
  | succ n =>
    let r : Equiv.Perm (Words (n + 1)) := swapRight_inv.toPerm
    let c : Equiv.Perm (Words (n + 1)) := complement_inv.toPerm
    let t : Equiv.Perm (Words (n + 1)) := reflect_inv.toPerm
    let u := (c.trans r).trans c
    refine ⟨⟨r, ?_⟩, ⟨u, ?_⟩, ⟨(t.trans u).trans t, ?_⟩, ⟨(t.trans r).trans t, ?_⟩⟩
    all_goals
      intro w
      dsimp only [u, r, c, t, Equiv.trans_apply, Function.Involutive.toPerm]
      simp only [Equiv.coe_fn_mk, complement_counts, reflect_counts, (swapRight_counts _).1,
        (swapRight_counts _).2.1, (swapRight_counts _).2.2]
