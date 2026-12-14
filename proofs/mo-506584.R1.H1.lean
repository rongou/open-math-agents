import OMAReductions.R_mo_506584_R1
import Mathlib

-- Step mo-506584.R1.H1: symmetry of Kostka numbers under transposition.
-- Extracted BenderKnuthRows..BenderKnuthKostka from reductions/mo-506584.R3.lean.
-- All credit for the mathematics goes to the original author.

namespace BenderKnuthRows

open OMA.S_mo_506584 (row cells)

private abbrev Filling {n : ℕ} (p : Nat.Partition n) := (cells p) → Fin n

private def Rows {n : ℕ} {p : Nat.Partition n} (T : Filling p) : Prop :=
  ∀ c d : cells p, c.val.1 = d.val.1 → c.val.2 ≤ d.val.2 → T c ≤ T d

private def Columns {n : ℕ} {p : Nat.Partition n} (T : Filling p) : Prop :=
  ∀ c d : cells p, c.val.2 = d.val.2 → c.val.1 < d.val.1 → T c < T d

private def pairedLow {n : ℕ} {p : Nat.Partition n} (T : Filling p) (lo hi : Fin n) (c : cells p) : Prop :=
  T c = lo ∧ ∃ d : cells p, c.val.2 = d.val.2 ∧ c.val.1 < d.val.1 ∧ T d = hi

private def pairedHigh {n : ℕ} {p : Nat.Partition n} (T : Filling p) (lo hi : Fin n) (d : cells p) : Prop :=
  T d = hi ∧ ∃ c : cells p, c.val.2 = d.val.2 ∧ c.val.1 < d.val.1 ∧ T c = lo

theorem cells_downward {n : ℕ} {p : Nat.Partition n} {c d : ℕ × ℕ} (hd : d ∈ cells p)
    (hr : c.1 ≤ d.1) (hc : c.2 ≤ d.2) : c ∈ cells p := by
  have hrow : row p d.1 ≤ row p c.1 := by
    apply Finset.card_le_card
    intro i hi
    obtain ⟨hm, hlt⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hm, hr.trans_lt hlt⟩
  obtain ⟨hm, hlim⟩ := Finset.mem_filter.mp hd
  obtain ⟨hi, hj⟩ := Finset.mem_product.mp hm
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hc.trans_lt (hlim.trans_le hrow)⟩
  · exact Finset.mem_range.mpr (hr.trans_lt (Finset.mem_range.mp hi))
  · exact Finset.mem_range.mpr (hc.trans_lt (Finset.mem_range.mp hj))

theorem low_to_left {n : ℕ} {p : Nat.Partition n} {T : Filling p} (hrow : Rows T) (hcol : Columns T)
    {lo hi : Fin n} (hstep : hi.val = lo.val + 1) {c d : cells p}
    (hr : c.val.1 = d.val.1) (hc : c.val.2 ≤ d.val.2) (hlo : T c = lo)
    (hd : pairedLow T lo hi d) : pairedLow T lo hi c := by
  obtain ⟨_, e, hce, hre, hhi⟩ := hd
  have hcols : c.val.2 ≤ e.val.2 := hc.trans_eq hce
  let f : cells p := ⟨(e.val.1, c.val.2), cells_downward e.prop le_rfl hcols⟩
  have hlt : c.val.1 < f.val.1 := hr.trans_lt hre
  have ht : T c < T f := hcol c f rfl hlt
  have hb : T f ≤ T e := hrow f e rfl hcols
  have ht' : lo.val < (T f).val := by rwa [hlo] at ht
  have hb' : (T f).val ≤ hi.val := by rwa [hhi] at hb
  exact ⟨hlo, f, rfl, hlt, Fin.ext (by omega)⟩

theorem high_to_right {n : ℕ} {p : Nat.Partition n} {T : Filling p} (hrow : Rows T) (hcol : Columns T)
    {lo hi : Fin n} (hstep : hi.val = lo.val + 1) {c d : cells p}
    (hr : c.val.1 = d.val.1) (hc : c.val.2 ≤ d.val.2) (hhi : T d = hi)
    (hd : pairedHigh T lo hi c) : pairedHigh T lo hi d := by
  obtain ⟨_, e, hce, hre, hlo⟩ := hd
  have hrows : e.val.1 < d.val.1 := hre.trans_eq hr
  let f : cells p := ⟨(e.val.1, d.val.2), cells_downward d.prop hrows.le le_rfl⟩
  have ht : T e ≤ T f := hrow e f rfl (hce.trans_le hc)
  have hb : T f < T d := hcol f d rfl hrows
  have ht' : lo.val ≤ (T f).val := by rwa [hlo] at ht
  have hb' : (T f).val < hi.val := by rwa [hhi] at hb
  exact ⟨hhi, f, rfl, hrows, Fin.ext (by omega)⟩

end BenderKnuthRows

/-! Reordering unpaired neighboring letters within rows preserves semistandardness. -/

namespace BenderKnuthPreservation

open OMA.S_mo_506584 (cells)
open BenderKnuthRows

private def band {n : ℕ} (lo hi a : Fin n) : Prop := a = lo ∨ a = hi

private def free {n : ℕ} {p : Nat.Partition n} (T : Filling p) (lo hi : Fin n) (c : cells p) : Prop :=
  band lo hi (T c) ∧ ¬ pairedLow T lo hi c ∧ ¬ pairedHigh T lo hi c

private theorem band_bounds {n : ℕ} {lo hi a : Fin n} (h : lo.val ≤ hi.val) (ha : band lo hi a) :
    lo.val ≤ a.val ∧ a.val ≤ hi.val := by
  rcases ha with rfl | rfl <;> omega

private theorem band_column {n : ℕ} {p : Nat.Partition n} {T : Filling p} (hc : Columns T)
    {lo hi : Fin n} (hn : lo.val < hi.val) {c d : cells p}
    (he : c.val.2 = d.val.2) (hr : c.val.1 < d.val.1)
    (ha : band lo hi (T c)) (hb : band lo hi (T d)) :
    pairedLow T lo hi c ∧ pairedHigh T lo hi d := by
  have ht : (T c).val < (T d).val := hc c d he hr
  obtain ⟨h₁, h₂⟩ : T c = lo ∧ T d = hi := by
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · rw [ha, hb] at ht
      omega
    · exact ⟨ha, hb⟩
    · rw [ha, hb] at ht
      omega
    · rw [ha, hb] at ht
      omega
  exact ⟨⟨h₁, d, he, hr, h₂⟩, ⟨h₂, c, he, hr, h₁⟩⟩

theorem rows_preserved {n : ℕ} {p : Nat.Partition n} {T U : Filling p} (ht : Rows T) (hc : Columns T)
    {lo hi : Fin n} (hstep : hi.val = lo.val + 1)
    (hfix : ∀ c, ¬ free T lo hi c → U c = T c) (hband : ∀ c, free T lo hi c → band lo hi (U c))
    (hfreeRows : ∀ c d : cells p, c.val.1 = d.val.1 → c.val.2 ≤ d.val.2 →
      free T lo hi c → free T lo hi d → U c ≤ U d) : Rows U := by
  intro c d he hp
  have horig : (T c).val ≤ (T d).val := ht c d he hp
  by_cases hf : free T lo hi c <;> by_cases hg : free T lo hi d
  · exact hfreeRows c d he hp hf hg
  · rw [hfix d hg]
    have hval : hi.val ≤ (T d).val := by
      by_contra! hd
      have hmin := (band_bounds (by omega) hf.1).1
      have hdl : T d = lo := Fin.ext (by omega)
      have hcl : T c = lo := Fin.ext (by omega)
      have hpair : pairedLow T lo hi d := by
        by_contra hpD
        have hn : ¬ pairedHigh T lo hi d := by
          intro h
          have hEq := congrArg Fin.val (hdl.symm.trans h.1)
          omega
        exact hg ⟨Or.inl hdl, hpD, hn⟩
      exact hf.2.1 (low_to_left ht hc hstep he hp hcl hpair)
    exact ((band_bounds (by omega) (hband c hf)).2).trans hval
  · rw [hfix c hf]
    have hval : (T c).val ≤ lo.val := by
      by_contra! hd
      have hmax := (band_bounds (by omega) hg.1).2
      have hch : T c = hi := Fin.ext (by omega)
      have hdh : T d = hi := Fin.ext (by omega)
      have hpair : pairedHigh T lo hi c := by
        by_contra hpC
        have hn : ¬ pairedLow T lo hi c := by
          intro h
          have hEq := congrArg Fin.val (hch.symm.trans h.1)
          omega
        exact hf ⟨Or.inr hch, hn, hpC⟩
      exact hg.2.2 (high_to_right ht hc hstep he hp hdh hpair)
    exact hval.trans (band_bounds (by omega) (hband d hg)).1
  · rw [hfix c hf, hfix d hg]
    exact horig

theorem columns_preserved {n : ℕ} {p : Nat.Partition n} {T U : Filling p} (hc : Columns T)
    {lo hi : Fin n} (hstep : hi.val = lo.val + 1)
    (hfix : ∀ c, ¬ free T lo hi c → U c = T c) (hband : ∀ c, free T lo hi c → band lo hi (U c)) :
    Columns U := by
  intro c d he hr
  have horig : (T c).val < (T d).val := hc c d he hr
  by_cases hcfree : free T lo hi c
  · have hnd : ¬ band lo hi (T d) := fun hb =>
      hcfree.2.1 (band_column hc (by omega) he hr hcfree.1 hb).1
    have hgt : hi.val < (T d).val := by
      by_contra! hn
      have hmin := (band_bounds (by omega) hcfree.1).1
      exact hnd (Or.inr (Fin.ext (by omega)))
    rw [hfix d (fun h => hnd h.1)]
    exact (band_bounds (by omega) (hband c hcfree)).2.trans_lt hgt
  · by_cases hdfree : free T lo hi d
    · have hnc : ¬ band lo hi (T c) := fun hb =>
        hdfree.2.2 (band_column hc (by omega) he hr hb hdfree.1).2
      have hlt : (T c).val < lo.val := by
        by_contra! hn
        have hmax := (band_bounds (by omega) hdfree.1).2
        exact hnc (Or.inl (Fin.ext (by omega)))
      rw [hfix c hcfree]
      exact hlt.trans_le (band_bounds (by omega) (hband d hdfree)).1
    · rw [hfix c hcfree, hfix d hdfree]
      exact horig

private theorem band_iff {n : ℕ} {p : Nat.Partition n} {T U : Filling p} {lo hi : Fin n}
    (hfix : ∀ c, ¬ free T lo hi c → U c = T c) (hband : ∀ c, free T lo hi c → band lo hi (U c))
    (c : cells p) : band lo hi (U c) ↔ band lo hi (T c) := by
  by_cases hf : free T lo hi c
  · exact iff_of_true (hband c hf) hf.1
  · rw [hfix c hf]

theorem pairs_preserved {n : ℕ} {p : Nat.Partition n} {T U : Filling p} (hc : Columns T)
    {lo hi : Fin n} (hstep : hi.val = lo.val + 1)
    (hfix : ∀ c, ¬ free T lo hi c → U c = T c) (hband : ∀ c, free T lo hi c → band lo hi (U c))
    (i : cells p) : (pairedLow U lo hi i ↔ pairedLow T lo hi i) ∧
      (pairedHigh U lo hi i ↔ pairedHigh T lo hi i) := by
  have holds {c d : cells p} (he : c.val.2 = d.val.2) (hr : c.val.1 < d.val.1)
      (hlo : U c = lo) (hhi : U d = hi) : pairedLow T lo hi c ∧ pairedHigh T lo hi d :=
    band_column hc (by omega) he hr ((band_iff hfix hband c).mp (Or.inl hlo))
      ((band_iff hfix hband d).mp (Or.inr hhi))
  have keepLow {c : cells p} (h : pairedLow T lo hi c) : U c = lo :=
    (hfix c (fun hf => hf.2.1 h)).trans h.1
  have keepHigh {c : cells p} (h : pairedHigh T lo hi c) : U c = hi :=
    (hfix c (fun hf => hf.2.2 h)).trans h.1
  constructor
  · constructor
    · rintro ⟨hlo, d, hd, hr, hhi⟩
      exact (holds hd hr hlo hhi).1
    · rintro ⟨hlo, d, hd, hr, hhi⟩
      exact ⟨keepLow ⟨hlo, d, hd, hr, hhi⟩, d, hd, hr, keepHigh ⟨hhi, i, hd, hr, hlo⟩⟩
  · constructor
    · rintro ⟨hhi, c, hc, hr, hlo⟩
      exact (holds hc hr hlo hhi).2
    · rintro ⟨hhi, c, hc, hr, hlo⟩
      exact ⟨keepHigh ⟨hhi, c, hc, hr, hlo⟩, c, hc, hr, keepLow ⟨hlo, i, hc, hr, hhi⟩⟩

theorem free_preserved {n : ℕ} {p : Nat.Partition n} {T U : Filling p} (hc : Columns T)
    {lo hi : Fin n} (hstep : hi.val = lo.val + 1)
    (hfix : ∀ c, ¬ free T lo hi c → U c = T c) (hband : ∀ c, free T lo hi c → band lo hi (U c))
    (i : cells p) : free U lo hi i ↔ free T lo hi i := by
  unfold free
  rw [band_iff hfix hband i, (pairs_preserved hc hstep hfix hband i).1,
    (pairs_preserved hc hstep hfix hband i).2]

end BenderKnuthPreservation

/-! The sorted binary row involution exchanges the two letter counts. -/

namespace MonotoneBitRows

private def zeros {m : ℕ} (w : Fin m → Bool) : ℕ := (Finset.univ.filter fun i => w i = false).card

private def ones {m : ℕ} (w : Fin m → Bool) : ℕ := (Finset.univ.filter fun i => w i = true).card

private def threshold {m : ℕ} (cut : ℕ) (i : Fin m) : Bool := decide (cut ≤ i.val)

private def exchange {m : ℕ} (w : Fin m → Bool) : Fin m → Bool := threshold (ones w)

private theorem prefix_card {m k : ℕ} (hk : k ≤ m) :
    (Finset.univ.filter (fun i : Fin m => i.val < k)).card = k := by
  by_cases hk' : k = m
  · subst k
    simp
  · have hlt := lt_of_le_of_ne hk hk'
    let b : Fin m := ⟨k, hlt⟩
    have he : (Finset.univ.filter (fun i : Fin m => i.val < k)) = Finset.Iio b := by
      ext i
      simp [b, Fin.lt_def]
    rw [he, Fin.card_Iio]

theorem counts {m : ℕ} (w : Fin m → Bool) : zeros w + ones w = m := by
  classical
  let Z : Finset (Fin m) := Finset.univ.filter fun i => w i = false
  let O : Finset (Fin m) := Finset.univ.filter fun i => w i = true
  have he : Z ∪ O = Finset.univ := by
    ext i
    cases h : w i <;> simp [Z, O, h]
  have hd : Disjoint Z O := Finset.disjoint_left.mpr fun i hi hj => by
    have h₁ := (Finset.mem_filter.mp hi).2
    have h₂ := (Finset.mem_filter.mp hj).2
    rw [h₁] at h₂
    contradiction
  change Z.card + O.card = m
  rw [← Finset.card_union_of_disjoint hd, he, Finset.card_univ, Fintype.card_fin]

theorem zeros_threshold {m k : ℕ} (hk : k ≤ m) : zeros (threshold (m := m) k) = k := by
  unfold zeros threshold
  have he : (Finset.univ.filter fun i : Fin m => decide (k ≤ i.val) = false) =
      Finset.univ.filter fun i : Fin m => i.val < k := by
    ext i
    simp
  rw [he, prefix_card hk]

theorem threshold_mono {m : ℕ} (k : ℕ) : Monotone (threshold (m := m) k) := by
  intro i j hij
  change i.val ≤ j.val at hij
  by_cases hi : k ≤ i.val
  · have hj := hi.trans hij
    simp [threshold, hi, hj]
  · simp [threshold, hi]

theorem exchange_counts {m : ℕ} (w : Fin m → Bool) :
    zeros (exchange w) = ones w ∧ ones (exchange w) = zeros w := by
  have hcard := counts w
  have hNew := counts (exchange w)
  have hZero : zeros (exchange w) = ones w := zeros_threshold (by omega)
  exact ⟨hZero, by omega⟩

theorem from_counts {m : ℕ} {w : Fin m → Bool} (hw : Monotone w) : w = threshold (zeros w) := by
  let positive := Finset.univ.filter fun i : Fin m => w i = true
  obtain ⟨k, hk, hkiff⟩ : ∃ k ≤ m, ∀ i : Fin m, w i = false ↔ i.val < k := by
    by_cases hb : positive.Nonempty
    · let j := positive.min' hb
      have hj : w j = true := (Finset.mem_filter.mp (positive.min'_mem hb)).2
      refine ⟨j.val, j.isLt.le, fun i => ⟨?_, ?_⟩⟩
      · intro hfalse
        by_contra! hge
        have hx := hw (show j ≤ i from hge)
        rw [hj, hfalse] at hx
        exact (by decide : ¬ true ≤ false) hx
      · intro hlt
        cases hi : w i
        · rfl
        · exfalso
          exact (not_le_of_gt (show i < j from hlt))
            (positive.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))
    · refine ⟨m, le_rfl, fun i => ⟨fun _ => i.isLt, ?_⟩⟩
      intro _
      cases hi : w i
      · rfl
      · exact False.elim (hb ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)
  have hzero : zeros w = k := by
    unfold zeros
    have he : (Finset.univ.filter fun i : Fin m => w i = false) =
        Finset.univ.filter fun i : Fin m => i.val < k := by ext i; simp [hkiff]
    rw [he, prefix_card hk]
  rw [hzero]
  funext i
  have hi := hkiff i
  cases h : w i
  · have hlt := hi.mp h
    simp [threshold, Nat.not_le_of_gt hlt]
  · have hge : k ≤ i.val := Nat.le_of_not_lt (fun hlt => by have := hi.mpr hlt; simp [h] at this)
    simp [threshold, hge]

theorem exchange_twice {m : ℕ} {w : Fin m → Bool} (hw : Monotone w) : exchange (exchange w) = w := by
  change threshold (ones (exchange w)) = w
  rw [(exchange_counts w).2, ← from_counts hw]

end MonotoneBitRows

/-! Swap the unpaired neighboring letters in each tableau row. -/

namespace BenderKnuthSwap

open OMA.S_mo_506584 (cells)
open BenderKnuthRows BenderKnuthPreservation

private abbrev Mask {n : ℕ} (p : Nat.Partition n) := (cells p) → Prop

private noncomputable def rowColumns {n : ℕ} {p : Nat.Partition n} (F : Mask p) (r : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range n).filter fun j => ∃ h : (r, j) ∈ cells p, F ⟨(r, j), h⟩

private noncomputable def rowSlots {n : ℕ} {p : Nat.Partition n} (F : Mask p) (r : ℕ) :
    Fin (rowColumns F r).card ≃o ↥(rowColumns F r) := (rowColumns F r).orderIsoOfFin rfl

theorem column_mem {n : ℕ} {p : Nat.Partition n} (F : Mask p) {r : ℕ} (c : cells p)
    (hr : c.val.1 = r) (hf : F c) : c.val.2 ∈ rowColumns F r := by
  classical
  obtain ⟨⟨i,j⟩, hc⟩ := c
  change i = r at hr
  subst r
  unfold rowColumns
  have hj : j ∈ Finset.range n := (Finset.mem_product.mp (Finset.mem_filter.mp hc).1).2
  exact Finset.mem_filter.mpr ⟨hj, hc, hf⟩

private noncomputable def cellAt {n : ℕ} {p : Nat.Partition n} (F : Mask p) (r : ℕ)
    (j : ↥(rowColumns F r)) : cells p := ⟨(r, j.val), by
  have hj := j.prop
  classical
  unfold rowColumns at hj
  obtain ⟨h, _⟩ := (Finset.mem_filter.mp hj).2
  exact h⟩

theorem cellAt_free {n : ℕ} {p : Nat.Partition n} (F : Mask p) (r : ℕ) (j : ↥(rowColumns F r)) :
    F (cellAt F r j) := by
  have hj := j.prop
  classical
  unfold rowColumns at hj
  obtain ⟨h, hp⟩ := (Finset.mem_filter.mp hj).2
  exact hp

private noncomputable def rank {n : ℕ} {p : Nat.Partition n} (F : Mask p) (r : ℕ) (c : cells p)
    (hr : c.val.1 = r) (hf : F c) : Fin (rowColumns F r).card :=
  (rowSlots F r).symm ⟨c.val.2, column_mem F c hr hf⟩

theorem cellAt_rank {n : ℕ} {p : Nat.Partition n} (F : Mask p) (r : ℕ) (c : cells p)
    (hr : c.val.1 = r) (hf : F c) : cellAt F r (rowSlots F r (rank F r c hr hf)) = c := by
  unfold rank
  rw [OrderIso.apply_symm_apply]
  apply Subtype.ext
  exact Prod.ext hr.symm rfl

private def decode {n : ℕ} (lo hi : Fin n) (b : Bool) : Fin n := if b then hi else lo

private noncomputable def bits {n : ℕ} {p : Nat.Partition n} (F : Mask p) (T : Filling p) (hi : Fin n)
    (r : ℕ) (j : Fin (rowColumns F r).card) : Bool := decide (T (cellAt F r (rowSlots F r j)) = hi)

theorem bits_mono {n : ℕ} {p : Nat.Partition n} (F : Mask p) {T : Filling p} (hr : Rows T)
    {lo hi : Fin n} (hstep : hi.val = lo.val + 1) (hf : ∀ c, F c → band lo hi (T c)) (r : ℕ) :
    Monotone (bits F T hi r) := by
  intro j k hjk
  let c := cellAt F r (rowSlots F r j)
  let d := cellAt F r (rowSlots F r k)
  have hd : band lo hi (T d) := hf _ (cellAt_free F r _)
  have hcd : (T c).val ≤ (T d).val := hr c d rfl ((rowSlots F r).monotone hjk)
  change decide (T c = hi) ≤ decide (T d = hi)
  by_cases hc : T c = hi
  · have he : T d = hi := by
      rcases hd with hd | hd
      · rw [hc, hd] at hcd
        omega
      · exact hd
    simp [hc, he]
  · simp [hc]

private noncomputable def swapWith {n : ℕ} {p : Nat.Partition n} (F : Mask p) (T : Filling p)
    (lo hi : Fin n) : Filling p := by
  classical
  exact fun c => if hf : F c then
    decode lo hi (MonotoneBitRows.exchange (bits F T hi c.val.1) (rank F c.val.1 c rfl hf))
    else T c

theorem swapWith_fixed {n : ℕ} {p : Nat.Partition n} (F : Mask p) (T : Filling p) (lo hi : Fin n)
    (c : cells p) (hf : ¬ F c) : swapWith F T lo hi c = T c := by simp [swapWith, hf]

theorem swapWith_active {n : ℕ} {p : Nat.Partition n} (F : Mask p) (T : Filling p) (lo hi : Fin n)
    (r : ℕ) (c : cells p) (hr : c.val.1 = r) (hf : F c) :
    swapWith F T lo hi c = decode lo hi (MonotoneBitRows.exchange (bits F T hi r) (rank F r c hr hf)) := by
  subst r
  simp [swapWith, hf]

theorem active_band {n : ℕ} {p : Nat.Partition n} (F : Mask p) (T : Filling p) (lo hi : Fin n)
    (c : cells p) (hf : F c) : band lo hi (swapWith F T lo hi c) := by
  rw [swapWith_active F T lo hi c.val.1 c rfl hf]
  generalize MonotoneBitRows.exchange (bits F T hi c.val.1) (rank F c.val.1 c rfl hf) = b
  cases b <;> simp [band, decode]

theorem swapWith_row {n : ℕ} {p : Nat.Partition n} (F : Mask p) (T : Filling p) {lo hi : Fin n}
    (hstep : hi.val = lo.val + 1) (c d : cells p) (he : c.val.1 = d.val.1) (hp : c.val.2 ≤ d.val.2)
    (hc : F c) (hd : F d) : swapWith F T lo hi c ≤ swapWith F T lo hi d := by
  let r := c.val.1
  rw [swapWith_active F T lo hi r c rfl hc, swapWith_active F T lo hi r d he.symm hd]
  have hrank : rank F r c rfl hc ≤ rank F r d he.symm hd := (rowSlots F r).symm.monotone hp
  have h := MonotoneBitRows.threshold_mono (MonotoneBitRows.ones (bits F T hi r)) hrank
  change MonotoneBitRows.exchange (bits F T hi r) (rank F r c rfl hc) ≤
    MonotoneBitRows.exchange (bits F T hi r) (rank F r d he.symm hd) at h
  generalize MonotoneBitRows.exchange (bits F T hi r) (rank F r c rfl hc) = b at h ⊢
  generalize MonotoneBitRows.exchange (bits F T hi r) (rank F r d he.symm hd) = b' at h ⊢
  cases b <;> cases b' <;> simp [decode] at *
  · exact show lo.val ≤ hi.val from by omega
  · exact False.elim ((by decide : ¬ true ≤ false) h)

private noncomputable def swap {n : ℕ} {p : Nat.Partition n} (T : Filling p) (lo hi : Fin n) : Filling p :=
  swapWith (free T lo hi) T lo hi

theorem swap_semistandard {n : ℕ} {p : Nat.Partition n} {T : Filling p} (hr : Rows T) (hc : Columns T)
    {lo hi : Fin n} (hstep : hi.val = lo.val + 1) : Rows (swap T lo hi) ∧ Columns (swap T lo hi) := by
  refine ⟨rows_preserved hr hc hstep (swapWith_fixed _ _ _ _) (active_band _ _ _ _) ?_,
    columns_preserved hc hstep (swapWith_fixed _ _ _ _) (active_band _ _ _ _)⟩
  exact swapWith_row _ _ hstep

theorem swap_free {n : ℕ} {p : Nat.Partition n} {T : Filling p} (hc : Columns T)
    {lo hi : Fin n} (hstep : hi.val = lo.val + 1) : free (swap T lo hi) lo hi = free T lo hi := by
  funext c
  exact propext (free_preserved hc hstep (swapWith_fixed _ _ _ _) (active_band _ _ _ _) c)

theorem bits_swapWith {n : ℕ} {p : Nat.Partition n} (F : Mask p) (T : Filling p)
    {lo hi : Fin n} (hstep : hi.val = lo.val + 1) (r : ℕ) :
    bits F (swapWith F T lo hi) hi r = MonotoneBitRows.exchange (bits F T hi r) := by
  have hne : lo ≠ hi := by
    intro e
    have he := congrArg Fin.val e
    omega
  funext j
  let c := cellAt F r (rowSlots F r j)
  have hf : F c := cellAt_free F r _
  change decide (swapWith F T lo hi c = hi) = MonotoneBitRows.exchange (bits F T hi r) j
  rw [swapWith_active F T lo hi r c rfl hf]
  have he : rank F r c rfl hf = j := (rowSlots F r).symm_apply_apply j
  rw [he]
  cases MonotoneBitRows.exchange (bits F T hi r) j <;> simp [decode, hne]

theorem swapWith_twice {n : ℕ} {p : Nat.Partition n} (F : Mask p) {T : Filling p} (hr : Rows T)
    {lo hi : Fin n} (hstep : hi.val = lo.val + 1) (hf : ∀ c, F c → band lo hi (T c)) :
    swapWith F (swapWith F T lo hi) lo hi = T := by
  have hne : lo ≠ hi := by
    intro e
    have he := congrArg Fin.val e
    omega
  funext c
  by_cases hc : F c
  · let r := c.val.1
    rw [swapWith_active F _ lo hi r c rfl hc, bits_swapWith F T hstep r,
      MonotoneBitRows.exchange_twice (bits_mono F hr hstep hf r)]
    unfold bits
    rw [cellAt_rank F r c rfl hc]
    rcases hf c hc with hb | hb <;> simp [decode, hb, hne]
  · rw [swapWith_fixed _ _ _ _ _ hc, swapWith_fixed _ _ _ _ _ hc]

theorem swap_twice {n : ℕ} {p : Nat.Partition n} {T : Filling p} (hr : Rows T) (hc : Columns T)
    {lo hi : Fin n} (hstep : hi.val = lo.val + 1) : swap (swap T lo hi) lo hi = T := by
  change swapWith (free (swap T lo hi) lo hi) (swap T lo hi) lo hi = T
  rw [swap_free hc hstep]
  exact swapWith_twice _ hr hstep (fun _ h => h.1)

end BenderKnuthSwap

/-! Count the free letters exchanged by the tableau involution. -/

namespace BenderKnuthCounts

open OMA.S_mo_506584 (cells)
open BenderKnuthRows BenderKnuthPreservation BenderKnuthSwap
open scoped BigOperators

private noncomputable def rowCount {n : ℕ} {p : Nat.Partition n} (F : Mask p) (T : Filling p)
    (r : ℕ) (a : Fin n) : ℕ := by
  classical
  exact (Finset.univ.filter fun c : cells p => F c ∧ c.val.1 = r ∧ T c = a).card

private noncomputable def freeCount {n : ℕ} {p : Nat.Partition n} (F : Mask p) (T : Filling p) (a : Fin n) : ℕ := by
  classical
  exact (Finset.univ.filter fun c : cells p => F c ∧ T c = a).card

private theorem bit_spec {n : ℕ} {lo hi a : Fin n} (hne : lo ≠ hi) (ha : band lo hi a) (b : Bool) :
    decide (a = hi) = b ↔ a = decode lo hi b := by
  rcases ha with rfl | rfl <;> cases b <;> simp [decode, hne, Ne.symm hne]

theorem row_bit_count {n : ℕ} {p : Nat.Partition n} (F : Mask p) (T : Filling p)
    {lo hi : Fin n} (hne : lo ≠ hi) (hF : ∀ c, F c → band lo hi (T c)) (r : ℕ) (b : Bool) :
    (Finset.univ.filter fun j => bits F T hi r j = b).card = rowCount F T r (decode lo hi b) := by
  classical
  unfold rowCount
  apply Finset.card_bij (fun j _ => cellAt F r (rowSlots F r j))
  · intro j hj
    have hf := cellAt_free F r (rowSlots F r j)
    have hb := (Finset.mem_filter.mp hj).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf, rfl, (bit_spec hne (hF _ hf) b).mp hb⟩
  · intro i _ j _ he
    apply (rowSlots F r).injective
    apply Subtype.ext
    exact congrArg (fun c : cells p => c.val.2) he
  · intro c hc
    obtain ⟨_, hF', hr, hval⟩ := Finset.mem_filter.mp hc
    let j := rank F r c hr hF'
    have hj : cellAt F r (rowSlots F r j) = c := cellAt_rank F r c hr hF'
    have hb : bits F T hi r j = b := by
      unfold bits
      rw [hj]
      exact (bit_spec hne (hF _ hF') b).mpr hval
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, hj⟩

theorem row_swap_counts {n : ℕ} {p : Nat.Partition n} (F : Mask p) (T : Filling p)
    {lo hi : Fin n} (hstep : hi.val = lo.val + 1) (hF : ∀ c, F c → band lo hi (T c)) (r : ℕ) :
    rowCount F (swapWith F T lo hi) r lo = rowCount F T r hi ∧
    rowCount F (swapWith F T lo hi) r hi = rowCount F T r lo := by
  have hne : lo ≠ hi := by intro h; have t := congrArg Fin.val h; omega
  have beforeLow := row_bit_count F T hne hF r false
  have beforeHigh := row_bit_count F T hne hF r true
  have afterLow := row_bit_count F (swapWith F T lo hi) hne (active_band F T lo hi) r false
  have afterHigh := row_bit_count F (swapWith F T lo hi) hne (active_band F T lo hi) r true
  change MonotoneBitRows.zeros (bits F T hi r) = rowCount F T r lo at beforeLow
  change MonotoneBitRows.ones (bits F T hi r) = rowCount F T r hi at beforeHigh
  change MonotoneBitRows.zeros (bits F (swapWith F T lo hi) hi r) = rowCount F (swapWith F T lo hi) r lo at afterLow
  change MonotoneBitRows.ones (bits F (swapWith F T lo hi) hi r) = rowCount F (swapWith F T lo hi) r hi at afterHigh
  rw [bits_swapWith F T hstep r] at afterLow afterHigh
  exact ⟨afterLow.symm.trans ((MonotoneBitRows.exchange_counts _).1.trans beforeHigh),
    afterHigh.symm.trans ((MonotoneBitRows.exchange_counts _).2.trans beforeLow)⟩

theorem total_rows {n : ℕ} {p : Nat.Partition n} (F : Mask p) (T : Filling p) (a : Fin n) :
    freeCount F T a = ∑ r ∈ Finset.range n, rowCount F T r a := by
  classical
  unfold freeCount rowCount
  let S := Finset.univ.filter fun c : cells p => F c ∧ T c = a
  have into : (S : Set (cells p)).MapsTo (fun c => c.val.1) (Finset.range n : Set ℕ) := by
    intro c _
    exact (Finset.mem_product.mp (Finset.mem_filter.mp c.prop).1).1
  change S.card = _
  rw [Finset.card_eq_sum_card_fiberwise into]
  apply Finset.sum_congr rfl
  intro r _
  congr 1
  ext c
  simp [S, and_left_comm, and_comm]

theorem free_swap_counts {n : ℕ} {p : Nat.Partition n} (F : Mask p) (T : Filling p)
    {lo hi : Fin n} (hstep : hi.val = lo.val + 1) (hF : ∀ c, F c → band lo hi (T c)) :
    freeCount F (swapWith F T lo hi) lo = freeCount F T hi ∧
    freeCount F (swapWith F T lo hi) hi = freeCount F T lo := by
  simp_rw [total_rows]
  exact ⟨Finset.sum_congr rfl (fun r _ => (row_swap_counts F T hstep hF r).1),
    Finset.sum_congr rfl (fun r _ => (row_swap_counts F T hstep hF r).2)⟩

end BenderKnuthCounts

/-! The adjacent Bender–Knuth involution preserves the exact Kostka counts. -/

namespace BenderKnuthKostka

open OMA.S_mo_506584 (cells kostka)
open BenderKnuthRows BenderKnuthPreservation BenderKnuthSwap BenderKnuthCounts

private def entryCount {n : ℕ} {p : Nat.Partition n} (T : Filling p) (a : Fin n) : ℕ :=
  (Finset.univ.filter fun c => T c = a).card

private noncomputable def lowPairs {n : ℕ} {p : Nat.Partition n} (T : Filling p) (lo hi : Fin n) : Finset (cells p) := by
  classical
  exact Finset.univ.filter (pairedLow T lo hi)

private noncomputable def highPairs {n : ℕ} {p : Nat.Partition n} (T : Filling p) (lo hi : Fin n) : Finset (cells p) := by
  classical
  exact Finset.univ.filter (pairedHigh T lo hi)

private theorem column_injective_at_value {n : ℕ} {p : Nat.Partition n} {T : Filling p} (hc : Columns T)
    {c d : cells p} (he : c.val.2 = d.val.2) (ht : T c = T d) : c = d := by
  apply Subtype.ext
  refine Prod.ext ?_ he
  by_contra hr
  rcases lt_or_gt_of_ne hr with h | h
  · exact lt_irrefl _ (ht ▸ hc c d he h)
  · exact lt_irrefl _ (ht ▸ hc d c he.symm h)

theorem pair_counts {n : ℕ} {p : Nat.Partition n} {T : Filling p} (hc : Columns T) (lo hi : Fin n) :
    (lowPairs T lo hi).card = (highPairs T lo hi).card := by
  classical
  let col (c : cells p) := c.val.2
  have hl : Set.InjOn col (lowPairs T lo hi) := by
    intro c hc' d hd he
    have h₁ := (Finset.mem_filter.mp (show c ∈ lowPairs T lo hi from hc')).2.1
    have h₂ := (Finset.mem_filter.mp (show d ∈ lowPairs T lo hi from hd)).2.1
    exact column_injective_at_value hc he (h₁.trans h₂.symm)
  have hh : Set.InjOn col (highPairs T lo hi) := by
    intro c hc' d hd he
    have h₁ := (Finset.mem_filter.mp (show c ∈ highPairs T lo hi from hc')).2.1
    have h₂ := (Finset.mem_filter.mp (show d ∈ highPairs T lo hi from hd)).2.1
    exact column_injective_at_value hc he (h₁.trans h₂.symm)
  have himage : (lowPairs T lo hi).image col = (highPairs T lo hi).image col := by
    ext a
    constructor
    · intro h
      obtain ⟨c, hmem, he⟩ := Finset.mem_image.mp h
      obtain ⟨hlo, d, hcol, hr, hhi⟩ := (Finset.mem_filter.mp hmem).2
      exact Finset.mem_image.mpr ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhi, c, hcol, hr, hlo⟩,
        hcol.symm.trans he⟩
    · intro h
      obtain ⟨d, hmem, he⟩ := Finset.mem_image.mp h
      obtain ⟨hhi, c, hcol, hr, hlo⟩ := (Finset.mem_filter.mp hmem).2
      exact Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlo, d, hcol, hr, hhi⟩,
        hcol.trans he⟩
  exact (Finset.card_image_of_injOn hl).symm.trans
    ((congrArg Finset.card himage).trans (Finset.card_image_of_injOn hh))

private theorem low_partition {n : ℕ} {p : Nat.Partition n} (T : Filling p) {lo hi : Fin n} (hne : lo ≠ hi) :
    entryCount T lo = (lowPairs T lo hi).card + freeCount (free T lo hi) T lo := by
  classical
  let A := lowPairs T lo hi
  let B := Finset.univ.filter fun c : cells p => free T lo hi c ∧ T c = lo
  have he : Finset.univ.filter (fun c : cells p => T c = lo) = A ∪ B := by
    ext c
    constructor
    · intro hc
      have hlo := (Finset.mem_filter.mp hc).2
      by_cases hp : pairedLow T lo hi c
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
      · have hn : ¬ pairedHigh T lo hi c := fun h => hne (hlo.symm.trans h.1)
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨Or.inl hlo, hp, hn⟩, hlo⟩)
    · intro hc
      rcases Finset.mem_union.mp hc with h | h
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2.1⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2.2⟩
  have hd : Disjoint A B := Finset.disjoint_left.mpr (fun _ ha hb =>
    (Finset.mem_filter.mp hb).2.1.2.1 (Finset.mem_filter.mp ha).2)
  unfold entryCount freeCount
  rw [he, Finset.card_union_of_disjoint hd]

private theorem high_partition {n : ℕ} {p : Nat.Partition n} (T : Filling p) {lo hi : Fin n} (hne : lo ≠ hi) :
    entryCount T hi = (highPairs T lo hi).card + freeCount (free T lo hi) T hi := by
  classical
  let A := highPairs T lo hi
  let B := Finset.univ.filter fun c : cells p => free T lo hi c ∧ T c = hi
  have he : Finset.univ.filter (fun c : cells p => T c = hi) = A ∪ B := by
    ext c
    constructor
    · intro hc
      have hhi := (Finset.mem_filter.mp hc).2
      by_cases hp : pairedHigh T lo hi c
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
      · have hn : ¬ pairedLow T lo hi c := fun h => hne (h.1.symm.trans hhi)
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨Or.inr hhi, hn, hp⟩, hhi⟩)
    · intro hc
      rcases Finset.mem_union.mp hc with h | h
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2.1⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2.2⟩
  have hd : Disjoint A B := Finset.disjoint_left.mpr (fun _ ha hb =>
    (Finset.mem_filter.mp hb).2.1.2.2 (Finset.mem_filter.mp ha).2)
  unfold entryCount freeCount
  rw [he, Finset.card_union_of_disjoint hd]

theorem entry_swap {n : ℕ} {p : Nat.Partition n} {T : Filling p} (hc : Columns T)
    {lo hi : Fin n} (hstep : hi.val = lo.val + 1) (a : Fin n) :
    entryCount (swap T lo hi) a = entryCount T (Equiv.swap lo hi a) := by
  classical
  let U := swap T lo hi
  let F := free T lo hi
  have hne : lo ≠ hi := by intro h; have t := congrArg Fin.val h; omega
  have hfix : ∀ c, ¬ F c → U c = T c := swapWith_fixed F T lo hi
  have hband : ∀ c, F c → band lo hi (U c) := active_band F T lo hi
  have hcounts : freeCount F U lo = freeCount F T hi ∧ freeCount F U hi = freeCount F T lo :=
    free_swap_counts F T hstep (fun _ h => h.1)
  have hfl : free U lo hi = F := swap_free hc hstep
  have hpl : lowPairs U lo hi = lowPairs T lo hi := by
    ext c
    simpa only [lowPairs, Finset.mem_filter, Finset.mem_univ, true_and] using
      (pairs_preserved (U := U) hc hstep hfix hband c).1
  have hph : highPairs U lo hi = highPairs T lo hi := by
    ext c
    simpa only [highPairs, Finset.mem_filter, Finset.mem_univ, true_and] using
      (pairs_preserved (U := U) hc hstep hfix hband c).2
  have hp := pair_counts hc lo hi
  change entryCount U a = _
  by_cases ha : a = lo
  · subst a
    rw [Equiv.swap_apply_left, low_partition U hne, high_partition T hne, hpl, hfl, hcounts.1, hp]
  · by_cases hb : a = hi
    · subst a
      rw [Equiv.swap_apply_right, high_partition U hne, low_partition T hne, hph, hfl, hcounts.2, hp]
    · rw [Equiv.swap_apply_of_ne_of_ne ha hb]
      unfold entryCount
      congr 1
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hf : F c
      · have hn₁ : T c ≠ a := fun h => hf.1.elim (fun q => ha (h.symm.trans q)) (fun q => hb (h.symm.trans q))
        have hn₂ : U c ≠ a := fun h => (hband c hf).elim
          (fun q => ha (h.symm.trans q)) (fun q => hb (h.symm.trans q))
        simp [hn₁, hn₂]
      · rw [show U c = T c from hfix c hf]

private noncomputable def counted {n : ℕ} (p : Nat.Partition n) (w : ℕ → ℕ) : Finset (Filling p) := by
  classical
  exact Finset.univ.filter fun T => Rows T ∧ Columns T ∧ ∀ a, entryCount T a = w a.val

theorem counted_card {n : ℕ} (p : Nat.Partition n) (w : ℕ → ℕ) : (counted p w).card = kostka p w := by
  classical
  unfold counted kostka
  apply congrArg Finset.card
  ext T
  simp [Rows, Columns, entryCount]

private theorem maps_counted {n : ℕ} {p : Nat.Partition n} {w w' : ℕ → ℕ}
    {lo hi : Fin n} (hstep : hi.val = lo.val + 1)
    (hw : ∀ a : Fin n, w' a.val = w (Equiv.swap lo hi a).val)
    {T : Filling p} (hT : T ∈ counted p w) : swap T lo hi ∈ counted p w' := by
  classical
  unfold counted at hT ⊢
  obtain ⟨_, hr, hc, hm⟩ := Finset.mem_filter.mp hT
  obtain ⟨hr', hc'⟩ := swap_semistandard hr hc hstep
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr', hc', ?_⟩
  intro a
  rw [entry_swap hc hstep a, hm, hw]

set_option maxHeartbeats 2500000 in
theorem kostka_adjacent {n : ℕ} (p : Nat.Partition n) {w w' : ℕ → ℕ}
    {lo hi : Fin n} (hstep : hi.val = lo.val + 1)
    (hw : ∀ a : Fin n, w' a.val = w (Equiv.swap lo hi a).val) : kostka p w = kostka p w' := by
  classical
  rw [← counted_card p w, ← counted_card p w']
  apply Finset.card_bij (fun T _ => swap T lo hi)
  · exact fun _ h => maps_counted hstep hw h
  · intro T hT U hU he
    unfold counted at hT hU
    obtain ⟨_, hrT, hcT, _⟩ := Finset.mem_filter.mp hT
    obtain ⟨_, hrU, hcU, _⟩ := Finset.mem_filter.mp hU
    have hs := congrArg (fun S => swap S lo hi) he
    simpa only [swap_twice hrT hcT hstep, swap_twice hrU hcU hstep] using hs
  · intro U hU
    have hw' (a : Fin n) : w a.val = w' (Equiv.swap lo hi a).val := by
      rw [hw, Equiv.swap_apply_self]
    have ht : swap U lo hi ∈ counted p w := maps_counted hstep hw' hU
    unfold counted at hU
    obtain ⟨_, hr, hc, _⟩ := Finset.mem_filter.mp hU
    exact ⟨swap U lo hi, ht, swap_twice hr hc hstep⟩

set_option maxHeartbeats 2500000 in
theorem weights_congr {n : ℕ} (p : Nat.Partition n) {w w' : ℕ → ℕ}
    (h : ∀ a : Fin n, w a.val = w' a.val) : kostka p w = kostka p w' := by
  classical
  rw [← counted_card p w, ← counted_card p w']
  apply congrArg Finset.card
  ext T
  simp only [counted, Finset.mem_filter, Finset.mem_univ, true_and]
  simp_rw [h]

set_option maxHeartbeats 2500000 in
theorem kostka_perm {n : ℕ} (p : Nat.Partition n) (s : Equiv.Perm (Fin n))
    {w w' : ℕ → ℕ} (h : ∀ a : Fin n, w' a.val = w (s a).val) : kostka p w = kostka p w' := by
  cases n with
  | zero => exact weights_congr p (fun a => Fin.elim0 a)
  | succ k =>
    let stable : Submonoid (Equiv.Perm (Fin (k+1))) := {
      carrier := fun t => ∀ q q' : ℕ → ℕ, (∀ a : Fin (k+1), q' a.val = q (t a).val) → kostka p q = kostka p q'
      one_mem' := by
        intro q q' hq
        exact weights_congr p (fun a => (hq a).symm)
      mul_mem' := by
        intro u v hu hv q q' he
        let mid (a : ℕ) := if ha : a < k+1 then q (u ⟨a, ha⟩).val else 0
        have hm (a : Fin (k+1)) : mid a.val = q (u a).val := by
          dsimp only [mid]
          rw [dif_pos a.isLt]
        have hq (a : Fin (k+1)) : q' a.val = mid (v a).val := (he a).trans (hm (v a)).symm
        exact (hu q mid hm).trans (hv mid q' hq)
    }
    have hgens : Set.range (fun i : Fin k => Equiv.swap i.castSucc i.succ) ⊆ stable := by
      rintro _ ⟨i, rfl⟩
      exact fun q q' hq => kostka_adjacent p (lo := i.castSucc) (hi := i.succ) rfl hq
    have hclosure := Submonoid.closure_le.mpr hgens
    rw [Equiv.Perm.mclosure_swap_castSucc_succ] at hclosure
    have hs : s ∈ stable := hclosure (by simp)
    exact hs w w' h

end BenderKnuthKostka

theorem OMA.solution : OMA.R_mo_506584_R1.H1 := by
  intro size shape weight first second h1 h2
  symm
  apply BenderKnuthKostka.kostka_perm shape (Equiv.swap ⟨first, h1⟩ ⟨second, h2⟩)
  intro a
  by_cases ha1 : a.val = first
  · have hEq : a = ⟨first, h1⟩ := Fin.ext ha1
    rw [if_pos ha1, hEq, Equiv.swap_apply_left]
  · by_cases ha2 : a.val = second
    · have hEq : a = ⟨second, h2⟩ := Fin.ext ha2
      rw [if_neg ha1, if_pos ha2, hEq, Equiv.swap_apply_right]
    · have hne1 : a ≠ ⟨first, h1⟩ := fun h => ha1 (congrArg Fin.val h)
      have hne2 : a ≠ ⟨second, h2⟩ := fun h => ha2 (congrArg Fin.val h)
      rw [if_neg ha1, if_neg ha2, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
