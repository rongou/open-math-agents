import FormalConjectures.Mathoverflow.«34145»

/-!
The first 263 rectangles are placed by a first-fit guillotine algorithm.
The geometric checker and gluing argument are adapted from
@steveDOTdigital's construction in PRs #437, #402 and #322. The previous 133/132
proof used a prefix of 511 rectangles.

The dyadic tail here starts with a shelf of 264 cells. Each successive
shelf has twice as many cells and half the height. Together the shelves
use a strip of height 2/264 = 1/132 above the unit square.
-/

namespace OMA.FinitePacking

open Mathoverflow34145 Set

private structure Box where
  index : ℕ
  x : ℕ
  y : ℕ

-- All coordinates use this integer grid. The cell dimensions round the
-- exact side lengths up, and the verifier checks these bounds independently.
private def D : ℕ := 720720000000
private def Box.w (b : Box) := (D+b.index)/(b.index+1)
private def Box.h (b : Box) := (D+b.index+1)/(b.index+2)
private def Box.right (b : Box) := b.x+b.w
private def Box.top (b : Box) := b.y+b.h
private def Fits (b : Box) : Prop :=
  b.right ≤ D ∧ b.top ≤ D ∧ D ≤ b.w*(b.index+1) ∧ D ≤ b.h*(b.index+2)
private def Apart (a b : Box) : Prop :=
  (a.right ≤ b.x ∨ b.right ≤ a.x) ∨ (a.top ≤ b.y ∨ b.top ≤ a.y)

private instance : Std.Symm Apart where
  symm a b h := by
    rcases h with (h|h)|(h|h)
    exacts [Or.inl (Or.inr h), Or.inl (Or.inl h), Or.inr (Or.inr h), Or.inr (Or.inl h)]

-- Boxes are sorted by their left edge. Stop checking later boxes once the
-- current box ends to the left of the rest of the list.
private def clear (a : Box) : List Box → Bool
  | [] => true
  | b :: bs => if a.right ≤ b.x then true else
      decide (a.top ≤ b.y ∨ b.top ≤ a.y) && clear a bs

private def verify (xmin : ℕ) : List Box → Bool
  | [] => true
  | b :: bs => decide (xmin ≤ b.x ∧ b.right ≤ D ∧ b.top ≤ D ∧
      D ≤ b.w*(b.index+1) ∧ D ≤ b.h*(b.index+2)) && clear b bs && verify b.x bs

private def indices : List Box → ℕ
  | [] => 0
  | b :: bs => 2^b.index ||| indices bs

private lemma covered {xs : List Box} {n : ℕ} (h : (indices xs).testBit n = true) :
    ∃ b ∈ xs, b.index = n := by
  induction xs with
  | nil => simp [indices] at h
  | cons b bs ih =>
    simp only [indices, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact ⟨b, by simp, h⟩
    · obtain ⟨v,hv,eq⟩ := ih h
      exact ⟨v, List.mem_cons_of_mem _ hv, eq⟩

private lemma clear_sound (a : Box) {xs : List Box} (h : clear a xs = true)
    (sorted : xs.Pairwise (fun b c => b.x ≤ c.x)) : ∀ b ∈ xs, Apart a b := by
  induction xs with
  | nil => simp
  | cons b bs ih =>
    obtain ⟨first, rest⟩ := List.pairwise_cons.1 sorted
    intro c hc
    rw [clear] at h
    split at h
    · rename_i sep
      rcases List.mem_cons.1 hc with rfl | hc
      · exact Or.inl (Or.inl sep)
      · exact Or.inl (Or.inl (sep.trans (first c hc)))
    · obtain ⟨sep, ht⟩ := Bool.and_eq_true_iff.mp h
      rcases List.mem_cons.1 hc with rfl | hc
      · exact Or.inr (of_decide_eq_true sep)
      · exact ih ht rest c hc

private lemma sound {xs : List Box} {xmin : ℕ} (h : verify xmin xs = true) :
    (∀ b ∈ xs, xmin ≤ b.x ∧ Fits b) ∧
    xs.Pairwise (fun b c => b.x ≤ c.x) ∧ xs.Pairwise Apart := by
  induction xs generalizing xmin with
  | nil => simp
  | cons b bs ih =>
    obtain ⟨hh, tail⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨bounds, checks⟩ := Bool.and_eq_true_iff.mp hh
    have hb : xmin ≤ b.x ∧ Fits b := by
      unfold Fits
      exact of_decide_eq_true bounds
    obtain ⟨all, sorted, pairs⟩ := ih tail
    refine ⟨?_, List.pairwise_cons.2 ⟨fun c hc => (all c hc).1, sorted⟩,
      List.pairwise_cons.2 ⟨clear_sound b checks sorted, pairs⟩⟩
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · exact hb
    · exact ⟨hb.1.trans (all c hc).1, (all c hc).2⟩

private noncomputable def scaled (u : ℕ) : ℝ := u / D

private lemma scaled_mono {u v : ℕ} (h : u ≤ v) : scaled u ≤ scaled v :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)

private lemma scaled_add (u v : ℕ) : scaled (u+v) = scaled u + scaled v := by
  simp [scaled, Nat.cast_add, add_div]

private lemma from_certificate (xs : List Box) (checked : verify 0 xs = true)
    (ids : indices xs = 2^263-1) :
    ∃ f : Configuration, (∀ n < 263, (f.rect n).toSet ⊆ Icc 0 1 ×ˢ Icc 0 1) ∧
      ∀ m < 263, ∀ n < 263, m ≠ n →
        interior (f.rect m).toSet ∩ interior (f.rect n).toSet = ∅ := by
  classical
  obtain ⟨all, _, pair⟩ := sound checked
  have has (n : ℕ) (hn : n < 263) : ∃ b ∈ xs, b.index = n := by
    apply covered
    simpa only [ids, Nat.testBit_two_pow_sub_one, decide_eq_true_eq] using hn
  let pick (n : ℕ) : Box := if hn : n < 263 then (has n hn).choose else ⟨n,0,0⟩
  have spec (n : ℕ) (hn : n < 263) : pick n ∈ xs ∧ (pick n).index = n := by
    simpa only [pick, dif_pos hn] using (has n hn).choose_spec
  let f : Configuration := {
    rect n := ⟨1/(n+1), 1/(n+2), (scaled (pick n).x, scaled (pick n).y), 0⟩
    rect_width _ := rfl
    rect_height _ := rfl }
  have cell (n : ℕ) (hn : n < 263) : (f.rect n).toSet ⊆
      Icc (scaled (pick n).x) (scaled (pick n).right) ×ˢ
      Icc (scaled (pick n).y) (scaled (pick n).top) := by
    obtain ⟨hb,hi⟩ := spec n hn
    obtain ⟨_, _, hw, hh⟩ := (all _ hb).2
    rw [hi] at hw hh
    have Dpos : 0 < (D : ℝ) := by norm_num [D]
    have coord {k a t : ℝ} {v : ℕ} (hk : 0 < k) (size : (D : ℝ) ≤ v*k)
        (ht : t ∈ Icc 0 1) : a + (1/k)*t ∈ Icc a (a+scaled v) := by
      have hk' : 1/k ≤ scaled v := (div_le_div_iff₀ hk Dpos).2 (by simpa using size)
      exact ⟨le_add_of_nonneg_right (mul_nonneg (by positivity) ht.1),
        add_le_add_right ((mul_le_of_le_one_right (by positivity) ht.2).trans hk') a⟩
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    change 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 at hp
    simp only [f, rigidMotion, scale, Real.Angle.cos_zero, Real.Angle.sin_zero, mul_one,
      mul_zero, sub_zero, add_zero, Box.right, Box.top, scaled_add]
    have hw' : (D : ℝ) ≤ ((pick n).w : ℝ) * ((n : ℝ)+1) := by exact_mod_cast hw
    have hh' : (D : ℝ) ≤ ((pick n).h : ℝ) * ((n : ℝ)+2) := by exact_mod_cast hh
    exact ⟨coord (k := (n : ℝ)+1) (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one) hw' ⟨hp.1,hp.2.1⟩,
      coord (k := (n : ℝ)+2) (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) (by norm_num : (0 : ℝ) < 2)) hh' hp.2.2⟩
  refine ⟨f, ?_, ?_⟩
  · intro n hn p hp
    obtain ⟨hx, hy⟩ := cell n hn hp
    obtain ⟨xr,yt,_,_⟩ := (all _ (spec n hn).1).2
    have one : scaled D = 1 := by norm_num [scaled,D]
    have nonneg (u : ℕ) : 0 ≤ scaled u := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    exact ⟨⟨(nonneg _).trans hx.1, one ▸ hx.2.trans (scaled_mono xr)⟩,
      ⟨(nonneg _).trans hy.1, one ▸ hy.2.trans (scaled_mono yt)⟩⟩
  · intro m hm n hn hmn
    have different : pick m ≠ pick n := fun e =>
      hmn ((spec m hm).2.symm.trans ((congrArg Box.index e).trans (spec n hn).2))
    have sep := pair.forall (spec m hm).1 (spec n hn).1 different
    apply Set.eq_empty_iff_forall_notMem.2
    intro p hp
    have hm' := interior_mono (cell m hm) hp.1
    have hn' := interior_mono (cell n hn) hp.2
    simp only [interior_prod_eq, interior_Icc] at hm' hn'
    rcases sep with (h|h)|(h|h)
    · exact (scaled_mono h).not_gt (hn'.1.1.trans hm'.1.2)
    · exact (scaled_mono h).not_gt (hm'.1.1.trans hn'.1.2)
    · exact (scaled_mono h).not_gt (hn'.2.1.trans hm'.2.2)
    · exact (scaled_mono h).not_gt (hm'.2.1.trans hn'.2.2)

-- A first-fit guillotine algorithm. Each placement splits one free room
-- into two rooms. It cuts the larger of the two leftover dimensions first.
private structure Room where
  x : ℕ
  y : ℕ
  w : ℕ
  h : ℕ

private def insertBox (i : ℕ) : List Room → Option (Box × List Room)
  | [] => none
  | r :: rs =>
    let b : Box := ⟨i, r.x, r.y⟩
    if b.w ≤ r.w ∧ b.h ≤ r.h then
      let dw := r.w - b.w
      let dh := r.h - b.h
      let rooms := if dw ≥ dh then
        ⟨r.x, b.top, b.w, dh⟩ :: ⟨b.right, r.y, dw, r.h⟩ :: rs
      else ⟨b.right, r.y, dw, b.h⟩ :: ⟨r.x, b.top, r.w, dh⟩ :: rs
      some (b, rooms)
    else (insertBox i rs).map fun (p, rest) => (p, r :: rest)

private def layout : List ℕ → List Room → List Box → List Box
  | [], _, placed => placed
  | i :: is, rooms, placed =>
    match insertBox i rooms with
    | none => placed
    | some (b, rooms') => layout is rooms' (b :: placed)

/-- Merge two sorted runs. Their combined length bounds the recursive calls. -/
private def mergeRuns : ℕ → List Box → List Box → List Box
  | 0, left, right => left ++ right
  | _ + 1, [], right => right
  | _ + 1, left, [] => left
  | k + 1, a :: left, b :: right =>
    if a.x ≤ b.x then a :: mergeRuns k left (b :: right)
    else b :: mergeRuns k (a :: left) right

private def mergePairs : List (List Box) → List (List Box)
  | left :: right :: rest =>
    mergeRuns (left.length + right.length) left right :: mergePairs rest
  | rest => rest

private def boxes : List Box :=
  let placed := layout (List.range 263) [⟨0,0,D,D⟩] []
  let runs := placed.map (fun b => [b])
  ((List.range 9).foldl (fun rs _ => mergePairs rs) runs).flatten

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem checked : verify 0 boxes = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem complete : indices boxes = 2^263-1 := by decide +kernel


end OMA.FinitePacking

namespace OMA.Shelves

open Mathoverflow34145 Set

private def level (n : ℕ) := ((n+1)/264).log2
private def base (n : ℕ) : ℝ := 264 * 2 ^ level n
private noncomputable def left (n : ℕ) : ℝ := ((n : ℝ) + 1 - base n) / base n
private noncomputable def bottom (n : ℕ) : ℝ := 1 + 1/132 - 2/base n

private theorem pos (n : ℕ) : 0 < base n := by unfold base; positivity

private theorem extent (n : ℕ) (hn : 263 ≤ n) :
    base n ≤ (n : ℝ)+1 ∧ (n : ℝ)+2 ≤ 2*base n := by
  have hn' : (n+1)/264 ≠ 0 := by omega
  have lo := Nat.log2_self_le hn'
  have hi := Nat.lt_log2_self (n := (n+1)/264)
  rw [pow_succ] at hi
  change 2 ^ level n ≤ (n+1)/264 at lo
  change (n+1)/264 < 2 ^ level n * 2 at hi
  have lo' : 264 * 2 ^ level n ≤ n+1 := by omega
  have hi' : n+2 ≤ 2 * (264 * 2 ^ level n) := by omega
  unfold base
  exact ⟨by exact_mod_cast lo', by exact_mod_cast hi'⟩

private noncomputable def cfg : Configuration where
  rect n := ⟨1/(n+1), 1/(n+2), (left n, bottom n), 0⟩
  rect_width _ := rfl
  rect_height _ := rfl

-- Every rectangle in a shelf fits inside its own square cell.
private theorem cell (n : ℕ) (hn : 263 ≤ n) : (cfg.rect n).toSet ⊆
    Icc (left n) (left n + 1/base n) ×ˢ Icc (bottom n) (bottom n + 1/base n) := by
  have coord {z w t : ℝ} (w0 : 0 ≤ w) (hw : w ≤ 1/base n) (ht : t ∈ Icc 0 1) :
      z + w*t ∈ Icc z (z+1/base n) :=
    ⟨le_add_of_nonneg_right (mul_nonneg w0 ht.1),
      add_le_add_right ((mul_le_of_le_one_right w0 ht.2).trans hw) z⟩
  rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
  change 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 at hp
  simp only [cfg, rigidMotion, scale, Real.Angle.cos_zero, Real.Angle.sin_zero,
    mul_one, mul_zero, sub_zero, add_zero]
  exact ⟨coord (by positivity) (one_div_le_one_div_of_le (pos n) (extent n hn).1) ⟨hp.1,hp.2.1⟩,
    coord (by positivity) (one_div_le_one_div_of_le (pos n) (by linarith [(extent n hn).1])) hp.2.2⟩

private theorem whole (n : ℕ) (hn : 263 ≤ n) :
    (cfg.rect n).toSet ⊆ Icc 0 1 ×ˢ Icc 1 (133/132) := by
  have bpos := pos n
  have big : (264 : ℝ) ≤ base n := by
    unfold base
    have h : (1 : ℝ) ≤ 2 ^ level n := one_le_pow₀ (by norm_num)
    linarith
  have x0 : 0 ≤ left n := div_nonneg (sub_nonneg.2 (extent n hn).1) bpos.le
  have x1 : left n + 1/base n ≤ 1 := by
    rw [left, ← add_div, div_le_one bpos]
    linarith [(extent n hn).2]
  have y0 : 1 ≤ bottom n := by
    have : 2/base n ≤ 1/132 := (div_le_iff₀ bpos).2 (by linarith)
    unfold bottom
    linarith
  have y1 : bottom n + 1/base n ≤ 133/132 := by
    unfold bottom
    linarith [show 0 < 1/base n from one_div_pos.2 bpos, show 2/base n = 2*(1/base n) by ring]
  intro p hp
  obtain ⟨hx,hy⟩ := cell n hn hp
  exact ⟨⟨x0.trans hx.1, hx.2.trans x1⟩, ⟨y0.trans hy.1, hy.2.trans y1⟩⟩

private theorem separate {m n : ℕ} (start : 263 ≤ m) (hmn : m < n) :
    interior (cfg.rect m).toSet ∩ interior (cfg.rect n).toSet = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.2
  intro p hp
  have hm := interior_mono (cell m start) hp.1
  have hn := interior_mono (cell n (by omega)) hp.2
  simp only [interior_prod_eq, interior_Icc] at hm hn
  have order : level m ≤ level n :=
    (Nat.le_log2 (by omega : (n+1)/264 ≠ 0)).2
      ((Nat.log2_self_le (by omega : (m+1)/264 ≠ 0)).trans (by omega))
  rcases order.eq_or_lt with eq | lt
  · have same : base m = base n := by simp [base,eq]
    have dx : (m : ℝ)+1 ≤ n := by exact_mod_cast hmn
    have sep : left m + 1/base m ≤ left n := by
      rw [left, left, same, ← add_div]
      apply div_le_div_of_nonneg_right _ (pos n).le
      linarith
    exact hn.1.1.not_ge (hm.1.2.le.trans sep)
  · have twice : 2*base m ≤ base n := calc
      2*base m = 264 * 2^(level m + 1) := by simp only [base,pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) lt) (by norm_num)
    have inv : 2/base n ≤ 1/base m := (div_le_div_iff₀ (pos n) (pos m)).2 (by linarith)
    have sep : bottom m + 1/base m ≤ bottom n := by
      unfold bottom
      linarith [show 2/base m = 2*(1/base m) by ring]
    exact hn.2.1.not_ge (hm.2.2.le.trans sep)


end OMA.Shelves

open Mathoverflow34145 Set

namespace OMA

private theorem in_square (p : ℝ × ℝ) (hx : p.1 ∈ Icc 0 (133/132))
    (hy : p.2 ∈ Icc 0 (133/132)) :
    p ∈ Rectangle.toSet ⟨133/132, 133/132, (0, 0), 0⟩ := by
  let s : ℝ := 133/132
  have hs : 0 < s := by norm_num [s]
  refine ⟨scale s s (p.1/s, p.2/s), ⟨(p.1/s, p.2/s), ?_, rfl⟩, ?_⟩
  · exact ⟨div_nonneg hx.1 hs.le, (div_le_one hs).2 hx.2,
      div_nonneg hy.1 hs.le, (div_le_one hs).2 hy.2⟩
  · ext <;> simp [rigidMotion, scale, s] <;> ring

end OMA

theorem OMA.solution : type_of% @Mathoverflow34145.rectangles_pack_square_133_div_132 := by
  obtain ⟨f, fbox, fdis⟩ := OMA.FinitePacking.from_certificate _
    OMA.FinitePacking.checked OMA.FinitePacking.complete
  let t := OMA.Shelves.cfg
  let c : Configuration := {
    rect := fun n => if n < 263 then f.rect n else t.rect n
    rect_width := fun n => by split <;> simp [Configuration.rect_width]
    rect_height := fun n => by split <;> simp [Configuration.rect_height] }
  have apart {m n : ℕ} (hm : m < 263) (hn : 263 ≤ n) :
      interior (f.rect m).toSet ∩ interior (t.rect n).toSet = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.2
    intro p hp
    have hf := interior_mono (fbox m hm) hp.1
    have ht := interior_mono (OMA.Shelves.whole n hn) hp.2
    simp only [interior_prod_eq, interior_Icc] at hf ht
    exact hf.2.2.not_gt ht.2.1
  have hside : (1 : ℝ) ≤ 133/132 := by norm_num
  refine ⟨c, ?_, ?_⟩
  · intro n p hp
    change p ∈ (if n < 263 then f.rect n else t.rect n).toSet at hp
    split at hp
    · rename_i hn
      obtain ⟨hx, hy⟩ := fbox n hn hp
      exact OMA.in_square p ⟨hx.1, hx.2.trans hside⟩ ⟨hy.1, hy.2.trans hside⟩
    · rename_i hn
      obtain ⟨hx, hy⟩ := OMA.Shelves.whole n (by omega) hp
      exact OMA.in_square p ⟨hx.1, hx.2.trans hside⟩ ⟨by linarith [hy.1], hy.2⟩
  · intro m n hmn
    by_cases hm : m < 263 <;> by_cases hn : n < 263 <;> simp only [c, hm, hn, if_true, if_false]
    · exact fdis m hm n hn hmn
    · exact apart hm (by omega)
    · rw [inter_comm]
      exact apart hn (by omega)
    · rcases lt_or_gt_of_ne hmn with h | h
      · exact OMA.Shelves.separate (by omega) h
      · rw [inter_comm]
        exact OMA.Shelves.separate (by omega) h
