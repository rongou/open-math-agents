import OMAReductions.R_arxiv_2611_03096_R1
import Mathlib

/-!
# Perturbation of a crossing of five or more wires (arxiv-2611.03096.R1.H1)

A crossing of width `m ≥ 5` at slot `s` in a complete word is replaced by a complete word
on the same `m` slots, shifted by `s`:

* `m = 5`: the simple pentagram word `pent` (10 crossings of width 2);
* `m = t + 6`: the word `fam t`, made of one crossing of width `m - 2`, one of width 3
  and `2 * m - 6` crossings of width 2.

The new word is longer, and `replace_complete` shows that it is still complete.

Triangles are counted gap by gap with a left-to-right scan (`scn`); `triangleCount_eq`
shows that the scan agrees with `triangleCount`. For each gap, `gap_compare` bounds the
triangles lost at the two ends of the replaced block and counts the triangles gained
inside it. The certificate `Cert m V` says that the gains cover the losses. It is checked
by evaluation for `m ≤ 10`, and by induction on `m` above that (`fam_balance`).
-/

namespace PerturbH1

open OMA.S_arxiv_2611_03096
open OMA.R_arxiv_2611_03096_R1

/-! ### Section 1: the gap scan

For a fixed gap `g`, a crossing either closes the gap, touches it, or does neither.
`scn g` reads a word left to right. Its state is `none` before the first closing
crossing, and `some k` when `k` crossings touched the gap since the last closing one.
Its counter goes up each time a closing crossing arrives in state `some 1`, which is
exactly when a triangle of the gap ends. -/

def stp (g : ℕ) (σ : Option ℕ × ℕ) (c : Crossing) : Option ℕ × ℕ :=
  if c.startSlot ≤ g ∧ g + 1 < c.startSlot + c.width then
    (some 0, if σ.1 = some 1 then σ.2 + 1 else σ.2)
  else if c.startSlot = g + 1 ∨ c.startSlot + c.width = g + 1 then
    (σ.1.map (fun x => x + 1), σ.2)
  else σ

def scn (g : ℕ) (σ : Option ℕ × ℕ) (w : List Crossing) : Option ℕ × ℕ :=
  w.foldl (stp g) σ

def tri (g : ℕ) (w : List Crossing) : ℕ := (scn g (none, 0) w).2

lemma scn_nil (g : ℕ) (σ : Option ℕ × ℕ) : scn g σ [] = σ := rfl

lemma scn_cons (g : ℕ) (σ : Option ℕ × ℕ) (c : Crossing) (w : List Crossing) :
    scn g σ (c :: w) = scn g (stp g σ c) w := rfl

lemma scn_append (g : ℕ) (σ : Option ℕ × ℕ) (a b : List Crossing) :
    scn g σ (a ++ b) = scn g (scn g σ a) b := by
  unfold scn
  rw [List.foldl_append]

lemma stp_closes {g : ℕ} {c : Crossing}
    (hc : c.startSlot ≤ g ∧ g + 1 < c.startSlot + c.width) (st : Option ℕ) :
    stp g (st, 0) c = (some 0, if st = some 1 then 1 else 0) := by
  unfold stp
  rw [if_pos hc]

lemma stp_touches {g : ℕ} {c : Crossing}
    (hc : ¬ (c.startSlot ≤ g ∧ g + 1 < c.startSlot + c.width))
    (ht : c.startSlot = g + 1 ∨ c.startSlot + c.width = g + 1) (σ : Option ℕ × ℕ) :
    stp g σ c = (σ.1.map (fun x => x + 1), σ.2) := by
  unfold stp
  rw [if_neg hc, if_pos ht]

lemma stp_none {g : ℕ} {c : Crossing}
    (hc : ¬ (c.startSlot ≤ g ∧ g + 1 < c.startSlot + c.width))
    (ht : ¬ (c.startSlot = g + 1 ∨ c.startSlot + c.width = g + 1)) (σ : Option ℕ × ℕ) :
    stp g σ c = σ := by
  unfold stp
  rw [if_neg hc, if_neg ht]

lemma stp_shift (g : ℕ) (st : Option ℕ) (k : ℕ) (c : Crossing) :
    stp g (st, k) c = ((stp g (st, 0) c).1, (stp g (st, 0) c).2 + k) := by
  by_cases hc : c.startSlot ≤ g ∧ g + 1 < c.startSlot + c.width
  · unfold stp
    rw [if_pos hc, if_pos hc]
    by_cases h1 : st = some 1
    · simp [h1]
      omega
    · simp [h1]
  · by_cases ht : c.startSlot = g + 1 ∨ c.startSlot + c.width = g + 1
    · rw [stp_touches hc ht, stp_touches hc ht]
      simp
    · rw [stp_none hc ht, stp_none hc ht]
      simp

lemma scn_shift (g : ℕ) (w : List Crossing) : ∀ (st : Option ℕ) (k : ℕ),
    scn g (st, k) w = ((scn g (st, 0) w).1, (scn g (st, 0) w).2 + k) := by
  induction w with
  | nil => intro st k; simp [scn]
  | cons c w ih =>
    intro st k
    have h1 : scn g (st, k) (c :: w) =
        scn g ((stp g (st, 0) c).1, (stp g (st, 0) c).2 + k) w := by
      rw [scn_cons, stp_shift]
    have h2 : scn g (st, 0) (c :: w) =
        scn g ((stp g (st, 0) c).1, (stp g (st, 0) c).2) w := rfl
    rw [h1, h2, ih (stp g (st, 0) c).1 ((stp g (st, 0) c).2 + k),
      ih (stp g (st, 0) c).1 (stp g (st, 0) c).2]
    simp [Nat.add_assoc]

lemma scn_after_closes {g : ℕ} {c : Crossing}
    (hc : c.startSlot ≤ g ∧ g + 1 < c.startSlot + c.width) (st : Option ℕ)
    (w : List Crossing) :
    scn g (stp g (st, 0) c) w =
      ((scn g (some 0, 0) w).1,
        (scn g (some 0, 0) w).2 + (if st = some 1 then 1 else 0)) := by
  rw [stp_closes hc, scn_shift g w (some 0) (if st = some 1 then 1 else 0)]

lemma scn_le_succ (g : ℕ) (w : List Crossing) : ∀ (st st' : Option ℕ),
    (scn g (st, 0) w).2 ≤ (scn g (st', 0) w).2 + 1 := by
  induction w with
  | nil => intro st st'; simp [scn]
  | cons c w ih =>
    intro st st'
    rw [scn_cons, scn_cons]
    by_cases hc : c.startSlot ≤ g ∧ g + 1 < c.startSlot + c.width
    · rw [scn_after_closes hc, scn_after_closes hc]
      dsimp only
      split_ifs <;> omega
    · by_cases ht : c.startSlot = g + 1 ∨ c.startSlot + c.width = g + 1
      · rw [stp_touches hc ht, stp_touches hc ht]
        exact ih _ _
      · rw [stp_none hc ht, stp_none hc ht]
        exact ih _ _

lemma scn_none_le (g : ℕ) (w : List Crossing) : ∀ st : Option ℕ,
    (scn g (none, 0) w).2 ≤ (scn g (st, 0) w).2 := by
  induction w with
  | nil => intro st; simp [scn]
  | cons c w ih =>
    intro st
    rw [scn_cons, scn_cons]
    by_cases hc : c.startSlot ≤ g ∧ g + 1 < c.startSlot + c.width
    · rw [scn_after_closes hc, scn_after_closes hc]
      simp
    · by_cases ht : c.startSlot = g + 1 ∨ c.startSlot + c.width = g + 1
      · rw [stp_touches hc ht, stp_touches hc ht]
        exact ih _
      · rw [stp_none hc ht, stp_none hc ht]
        exact ih _

lemma scn_state_of_none (g : ℕ) (w : List Crossing) : ∀ t : ℕ,
    (scn g (none, 0) w).1 = some t → ∀ st : Option ℕ, (scn g (st, 0) w).1 = some t := by
  induction w with
  | nil => intro t h; simp [scn] at h
  | cons c w ih =>
    intro t h st
    rw [scn_cons] at h ⊢
    by_cases hc : c.startSlot ≤ g ∧ g + 1 < c.startSlot + c.width
    · rw [scn_after_closes hc] at h ⊢
      exact h
    · by_cases ht : c.startSlot = g + 1 ∨ c.startSlot + c.width = g + 1
      · rw [stp_touches hc ht] at h ⊢
        exact ih t h _
      · rw [stp_none hc ht] at h ⊢
        exact ih t h _

lemma scn_ge_two (g : ℕ) (w : List Crossing) : ∀ k : ℕ, 2 ≤ k →
    (scn g (some k, 0) w).2 = (scn g (none, 0) w).2 := by
  induction w with
  | nil => intro k _; simp [scn]
  | cons c w ih =>
    intro k hk
    rw [scn_cons, scn_cons]
    by_cases hc : c.startSlot ≤ g ∧ g + 1 < c.startSlot + c.width
    · rw [scn_after_closes hc, scn_after_closes hc]
      have hk1 : k ≠ 1 := by omega
      simp [hk1]
    · by_cases ht : c.startSlot = g + 1 ∨ c.startSlot + c.width = g + 1
      · rw [stp_touches hc ht, stp_touches hc ht]
        exact ih (k + 1) (by omega)
      · rw [stp_none hc ht, stp_none hc ht]
        exact ih k hk

lemma scn_head_closer (g : ℕ) (w : List Crossing) :
    (scn g (some 1, 0) w).2 = (scn g (none, 0) w).2 + 1 →
    ∀ st : Option ℕ,
      (scn g (st, 0) w).2 = (scn g (none, 0) w).2 + (if st = some 1 then 1 else 0) := by
  induction w with
  | nil => intro h; simp [scn] at h
  | cons c w ih =>
    intro h st
    simp only [scn_cons] at h ⊢
    by_cases hc : c.startSlot ≤ g ∧ g + 1 < c.startSlot + c.width
    · rw [scn_after_closes hc, scn_after_closes hc]
      simp
    · by_cases ht : c.startSlot = g + 1 ∨ c.startSlot + c.width = g + 1
      · exfalso
        simp only [stp_touches hc ht] at h
        have h2 := scn_ge_two g w 2 (le_refl 2)
        have h' : (scn g (some 2, 0) w).2 = (scn g (none, 0) w).2 + 1 := h
        omega
      · simp only [stp_none hc ht] at h ⊢
        exact ih h st

lemma scn_no_closer (g : ℕ) (w : List Crossing)
    (hw : ∀ c ∈ w, ¬ (c.startSlot ≤ g ∧ g + 1 < c.startSlot + c.width)) :
    ∀ σ : Option ℕ × ℕ,
      scn g σ w = (σ.1.map (fun x => x + w.countP
        (fun c => decide (c.startSlot = g + 1 ∨ c.startSlot + c.width = g + 1))), σ.2) := by
  induction w with
  | nil =>
    intro σ
    obtain ⟨st, k⟩ := σ
    cases st <;> simp [scn]
  | cons c w ih =>
    intro σ
    have hc := hw c (by simp)
    have ih' := ih (fun d hd => hw d (List.mem_cons_of_mem _ hd))
    rw [scn_cons]
    obtain ⟨st, k⟩ := σ
    by_cases ht : c.startSlot = g + 1 ∨ c.startSlot + c.width = g + 1
    · rw [stp_touches hc ht, ih', List.countP_cons_of_pos (by simpa using ht)]
      cases st <;> simp
      omega
    · rw [stp_none hc ht, ih', List.countP_cons_of_neg (by simpa using ht)]

lemma scn_all_none (g : ℕ) (w : List Crossing)
    (hw : ∀ c ∈ w, ¬ (c.startSlot ≤ g ∧ g + 1 < c.startSlot + c.width) ∧
      ¬ (c.startSlot = g + 1 ∨ c.startSlot + c.width = g + 1)) :
    ∀ σ : Option ℕ × ℕ, scn g σ w = σ := by
  induction w with
  | nil => intro σ; rfl
  | cons c w ih =>
    intro σ
    rw [scn_cons, stp_none (hw c (by simp)).1 (hw c (by simp)).2]
    exact ih (fun d hd => hw d (List.mem_cons_of_mem _ hd)) σ

/-! ### Section 2: one gap, before and after a local replacement -/

def lB (g : ℕ) (V : List Crossing) : ℕ :=
  if (scn g (some 1, 0) V).2 = tri g V + 1 then 0 else 1

def lA (g : ℕ) (V : List Crossing) : ℕ :=
  if (scn g (none, 0) V).1 = some 0 then 0 else 1

def lT (g : ℕ) (U : List Crossing) : ℕ :=
  if U.countP (fun u => decide (u.startSlot = g + 1 ∨ u.startSlot + u.width = g + 1)) = 1
    then 0 else 1

def lL (V : List Crossing) : ℕ :=
  if V.countP (fun v => decide (v.startSlot = 0)) = 1 then 0 else 1

def lR (m : ℕ) (V : List Crossing) : ℕ :=
  if V.countP (fun v => decide (v.startSlot + v.width = m)) = 1 then 0 else 1

lemma tri_split (g : ℕ) (pre M post : List Crossing) :
    tri g (pre ++ M ++ post) =
      (scn g ((scn g ((scn g (none, 0) pre).1, 0) M).1, 0) post).2
        + (scn g ((scn g (none, 0) pre).1, 0) M).2 + (scn g (none, 0) pre).2 := by
  unfold tri
  rw [scn_append, scn_append]
  rcases h0 : scn g (none, 0) pre with ⟨st0, k0⟩
  dsimp only
  rw [scn_shift g M st0 k0]
  rcases h1 : scn g (st0, 0) M with ⟨st1, d⟩
  dsimp only
  rw [scn_shift g post st1 (d + k0)]
  dsimp only
  omega

lemma gap_internal (g : ℕ) (pre post U : List Crossing) (c : Crossing)
    (hc : c.startSlot ≤ g ∧ g + 1 < c.startSlot + c.width) :
    tri g (pre ++ [c] ++ post) + tri g U ≤
      tri g (pre ++ U ++ post) + lB g U + lA g U := by
  rw [tri_split g pre [c] post, tri_split g pre U post]
  generalize (scn g (none, 0) pre).1 = st0
  generalize (scn g (none, 0) pre).2 = k0
  have hc1 : scn g (st0, 0) [c] = (some 0, if st0 = some 1 then 1 else 0) := by
    rw [scn_cons, scn_nil, stp_closes hc]
  rw [hc1]
  dsimp only
  have hd : tri g U ≤ (scn g (st0, 0) U).2 := scn_none_le g U st0
  have hB : (scn g (some 1, 0) U).2 = tri g U + 1 →
      (scn g (st0, 0) U).2 = tri g U + (if st0 = some 1 then 1 else 0) :=
    fun h => scn_head_closer g U h st0
  have hA : (scn g (none, 0) U).1 = some 0 → (scn g (st0, 0) U).1 = some 0 :=
    fun h => scn_state_of_none g U 0 h st0
  have hX : (scn g (some 0, 0) post).2 ≤ (scn g ((scn g (st0, 0) U).1, 0) post).2 + 1 :=
    scn_le_succ g post _ _
  have hδ : (if st0 = some 1 then 1 else 0) ≤ 1 := by split_ifs <;> omega
  generalize (if st0 = some 1 then 1 else 0) = δ at hB hδ ⊢
  unfold lB lA
  by_cases h1 : (scn g (some 1, 0) U).2 = tri g U + 1
  · have e1 := hB h1
    by_cases h2 : (scn g (none, 0) U).1 = some 0
    · have e2 := hA h2
      rw [if_pos h1, if_pos h2, e2]
      omega
    · rw [if_pos h1, if_neg h2]
      omega
  · by_cases h2 : (scn g (none, 0) U).1 = some 0
    · have e2 := hA h2
      rw [if_neg h1, if_pos h2, e2]
      omega
    · rw [if_neg h1, if_neg h2]
      omega

lemma gap_touch (g : ℕ) (pre post U : List Crossing) (c : Crossing)
    (hc : ¬ (c.startSlot ≤ g ∧ g + 1 < c.startSlot + c.width))
    (ht : c.startSlot = g + 1 ∨ c.startSlot + c.width = g + 1)
    (hU : ∀ u ∈ U, ¬ (u.startSlot ≤ g ∧ g + 1 < u.startSlot + u.width)) :
    tri g (pre ++ [c] ++ post) ≤ tri g (pre ++ U ++ post) + lT g U := by
  rw [tri_split g pre [c] post, tri_split g pre U post]
  generalize (scn g (none, 0) pre).1 = st0
  generalize (scn g (none, 0) pre).2 = k0
  have hc1 : scn g (st0, 0) [c] = (st0.map (fun x => x + 1), 0) := by
    rw [scn_cons, scn_nil, stp_touches hc ht]
  rw [hc1, scn_no_closer g U hU (st0, 0)]
  dsimp only
  unfold lT
  by_cases h1 : U.countP
      (fun u => decide (u.startSlot = g + 1 ∨ u.startSlot + u.width = g + 1)) = 1
  · rw [if_pos h1, h1]
    omega
  · rw [if_neg h1]
    have hX := scn_le_succ g post (st0.map (fun x => x + 1))
      (st0.map (fun x => x + U.countP
        (fun u => decide (u.startSlot = g + 1 ∨ u.startSlot + u.width = g + 1))))
    omega

lemma gap_none (g : ℕ) (pre post U : List Crossing) (c : Crossing)
    (hc : ¬ (c.startSlot ≤ g ∧ g + 1 < c.startSlot + c.width))
    (ht : ¬ (c.startSlot = g + 1 ∨ c.startSlot + c.width = g + 1))
    (hU : ∀ u ∈ U, ¬ (u.startSlot ≤ g ∧ g + 1 < u.startSlot + u.width) ∧
      ¬ (u.startSlot = g + 1 ∨ u.startSlot + u.width = g + 1)) :
    tri g (pre ++ [c] ++ post) = tri g (pre ++ U ++ post) := by
  unfold tri
  simp only [scn_append]
  rw [scn_all_none g U hU, scn_cons, scn_nil, stp_none hc ht]

/-! ### Section 3: shifting a local word into place -/

def shf (s : ℕ) (v : Crossing) : Crossing := ⟨s + v.startSlot, v.width⟩

lemma stp_shf (s g : ℕ) (σ : Option ℕ × ℕ) (v : Crossing) :
    stp (s + g) σ (shf s v) = stp g σ v := by
  have h1 : (s + v.startSlot ≤ s + g ∧ s + g + 1 < s + v.startSlot + v.width) ↔
      (v.startSlot ≤ g ∧ g + 1 < v.startSlot + v.width) := by omega
  have h2 : (s + v.startSlot = s + g + 1 ∨ s + v.startSlot + v.width = s + g + 1) ↔
      (v.startSlot = g + 1 ∨ v.startSlot + v.width = g + 1) := by omega
  simp only [stp, shf, h1, h2]

lemma scn_shf (s g : ℕ) (V : List Crossing) : ∀ σ : Option ℕ × ℕ,
    scn (s + g) σ (V.map (shf s)) = scn g σ V := by
  induction V with
  | nil => intro σ; rfl
  | cons v V ih =>
    intro σ
    rw [List.map_cons, scn_cons, scn_cons, stp_shf, ih]

lemma tri_shf (s g : ℕ) (V : List Crossing) : tri (s + g) (V.map (shf s)) = tri g V := by
  unfold tri
  rw [scn_shf]

lemma lB_shf (s g : ℕ) (V : List Crossing) : lB (s + g) (V.map (shf s)) = lB g V := by
  unfold lB
  rw [tri_shf, scn_shf]

lemma lA_shf (s g : ℕ) (V : List Crossing) : lA (s + g) (V.map (shf s)) = lA g V := by
  unfold lA
  rw [scn_shf]

lemma gap_compare (s m g : ℕ) (pre post V : List Crossing) (hm : 2 ≤ m)
    (hV : ∀ v ∈ V, 2 ≤ v.width ∧ v.startSlot + v.width ≤ m) :
    tri g (pre ++ [⟨s, m⟩] ++ post) +
        (if s ≤ g ∧ g < s + (m - 1) then tri (g - s) V else 0) ≤
      tri g (pre ++ V.map (shf s) ++ post) +
        ((if s ≤ g ∧ g < s + (m - 1) then lB (g - s) V + lA (g - s) V else 0) +
          (if g + 1 = s then lL V else 0) + (if g + 1 = s + m then lR m V else 0)) := by
  by_cases h1 : s ≤ g ∧ g < s + (m - 1)
  · obtain ⟨g', rfl⟩ : ∃ g', g = s + g' := ⟨g - s, by omega⟩
    have hsub : s + g' - s = g' := by omega
    have key := gap_internal (s + g') pre post (V.map (shf s)) ⟨s, m⟩
      (show s ≤ s + g' ∧ s + g' + 1 < s + m by omega)
    rw [tri_shf, lB_shf, lA_shf] at key
    rw [if_pos h1, if_pos h1, hsub, if_neg (show ¬ (s + g' + 1 = s) by omega),
      if_neg (show ¬ (s + g' + 1 = s + m) by omega)]
    omega
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : g + 1 = s
    · have key := gap_touch g pre post (V.map (shf s)) ⟨s, m⟩
        (show ¬ (s ≤ g ∧ g + 1 < s + m) by omega)
        (show s = g + 1 ∨ s + m = g + 1 from Or.inl h2.symm)
        (by
          intro u hu
          obtain ⟨v, _, rfl⟩ := List.mem_map.mp hu
          simp only [shf]
          omega)
      have hcnt : lT g (V.map (shf s)) = lL V := by
        unfold lT lL
        rw [List.countP_map]
        congr 2
        apply List.countP_congr
        intro v _
        have e1 : (shf s v).startSlot = s + v.startSlot := rfl
        have e2 : (shf s v).width = v.width := rfl
        show (decide ((shf s v).startSlot = g + 1 ∨
          (shf s v).startSlot + (shf s v).width = g + 1) = true) ↔
          (decide (v.startSlot = 0) = true)
        rw [decide_eq_true_iff, decide_eq_true_iff, e1, e2]
        omega
      rw [hcnt] at key
      rw [if_pos h2, if_neg (show ¬ (g + 1 = s + m) by omega)]
      omega
    · by_cases h3 : g + 1 = s + m
      · have key := gap_touch g pre post (V.map (shf s)) ⟨s, m⟩
          (show ¬ (s ≤ g ∧ g + 1 < s + m) by omega)
          (show s = g + 1 ∨ s + m = g + 1 from Or.inr h3.symm)
          (by
            intro u hu
            obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
            have := hV v hv
            simp only [shf]
            omega)
        have hcnt : lT g (V.map (shf s)) = lR m V := by
          unfold lT lR
          rw [List.countP_map]
          congr 2
          apply List.countP_congr
          intro v hv
          have := hV v hv
          have e1 : (shf s v).startSlot = s + v.startSlot := rfl
          have e2 : (shf s v).width = v.width := rfl
          show (decide ((shf s v).startSlot = g + 1 ∨
            (shf s v).startSlot + (shf s v).width = g + 1) = true) ↔
            (decide (v.startSlot + v.width = m) = true)
          rw [decide_eq_true_iff, decide_eq_true_iff, e1, e2]
          omega
        rw [hcnt] at key
        rw [if_neg h2, if_pos h3]
        omega
      · have key := gap_none g pre post (V.map (shf s)) ⟨s, m⟩
          (show ¬ (s ≤ g ∧ g + 1 < s + m) by omega)
          (show ¬ (s = g + 1 ∨ s + m = g + 1) by omega)
          (by
            intro u hu
            obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
            have := hV v hv
            simp only [shf]
            omega)
        rw [if_neg h2, if_neg h3, key]

/-! ### Section 4: summing over the gaps -/

def sumTo (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sumTo f k + f k

def Cert (m : ℕ) (V : List Crossing) : Prop :=
  lL V + lR m V + sumTo (fun g => lB g V + lA g V) (m - 1) ≤ sumTo (fun g => tri g V) (m - 1)

lemma sum_window (f : ℕ → ℕ) (s N : ℕ) : ∀ k : ℕ, s + k ≤ N →
    ∑ g ∈ Finset.range N, (if s ≤ g ∧ g < s + k then f (g - s) else 0) = sumTo f k := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [sumTo]
    exact Finset.sum_eq_zero (fun g _ => if_neg (by omega))
  | succ k ih =>
    intro hk
    rw [sumTo, ← ih (by omega)]
    have hsplit : ∀ g, (if s ≤ g ∧ g < s + (k + 1) then f (g - s) else 0) =
        (if s ≤ g ∧ g < s + k then f (g - s) else 0) + (if g = s + k then f k else 0) := by
      intro g
      by_cases h1 : s ≤ g ∧ g < s + k
      · rw [if_pos h1, if_pos (show s ≤ g ∧ g < s + (k + 1) by omega),
          if_neg (show ¬ (g = s + k) by omega)]
        rfl
      · by_cases h2 : g = s + k
        · rw [if_neg h1, if_pos h2, if_pos (show s ≤ g ∧ g < s + (k + 1) by omega)]
          subst h2
          simp
        · rw [if_neg h1, if_neg h2, if_neg (show ¬ (s ≤ g ∧ g < s + (k + 1)) by omega)]
    rw [Finset.sum_congr rfl (fun g _ => hsplit g), Finset.sum_add_distrib,
      Finset.sum_ite_eq' (Finset.range N) (s + k) (fun _ => f k),
      if_pos (Finset.mem_range.mpr (by omega))]

lemma sum_point_le (x a N : ℕ) :
    ∑ g ∈ Finset.range N, (if g + 1 = a then x else 0) ≤ x := by
  calc ∑ g ∈ Finset.range N, (if g + 1 = a then x else 0)
      ≤ ∑ g ∈ Finset.range N, (if g = a - 1 then x else 0) := by
        refine Finset.sum_le_sum (fun g _ => ?_)
        split_ifs <;> omega
    _ = if a - 1 ∈ Finset.range N then x else 0 :=
        Finset.sum_ite_eq' (Finset.range N) (a - 1) (fun _ => x)
    _ ≤ x := by split_ifs <;> omega

theorem replace_tri (n s m : ℕ) (pre post V : List Crossing) (hm : 2 ≤ m) (hs : s + m ≤ n)
    (hV : ∀ v ∈ V, 2 ≤ v.width ∧ v.startSlot + v.width ≤ m) (hcert : Cert m V) :
    ∑ g ∈ Finset.range (n - 1), tri g (pre ++ [⟨s, m⟩] ++ post) ≤
      ∑ g ∈ Finset.range (n - 1), tri g (pre ++ V.map (shf s) ++ post) := by
  have h1 := Finset.sum_le_sum (s := Finset.range (n - 1))
    (fun g _ => gap_compare s m g pre post V hm hV)
  simp only [Finset.sum_add_distrib] at h1
  have hw1 := sum_window (fun g => tri g V) s (n - 1) (m - 1) (by omega)
  have hw2 := sum_window (fun g => lB g V + lA g V) s (n - 1) (m - 1) (by omega)
  have hp1 := sum_point_le (lL V) s (n - 1)
  have hp2 := sum_point_le (lR m V) (s + m) (n - 1)
  unfold Cert at hcert
  rw [hw1, hw2] at h1
  omega

/-! ### Section 5: the scan counts the triangles of a gap -/

lemma take_succ_get (w : List Crossing) (l : ℕ) (hl : l < w.length) :
    w.take (l + 1) = w.take l ++ [w.get ⟨l, hl⟩] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hl]
  simp

lemma last_closer_unique {w : List Crossing} {g l : ℕ} {f1 f2 : Fin w.length}
    (h1 : f1.val < l) (c1 : ClosesFace (w.get f1) g)
    (n1 : ∀ j : Fin w.length, f1 < j → j.val < l → ¬ ClosesFace (w.get j) g)
    (h2 : f2.val < l) (c2 : ClosesFace (w.get f2) g)
    (n2 : ∀ j : Fin w.length, f2 < j → j.val < l → ¬ ClosesFace (w.get j) g) : f1 = f2 := by
  rcases lt_trichotomy f1 f2 with h | h | h
  · exact absurd c2 (n1 f2 h h2)
  · exact h
  · exact absurd c1 (n2 f1 h h1)

lemma tri_set_of_not_closes (w : List Crossing) (g l : ℕ) (hl : l < w.length)
    (hc : ¬ ClosesFace (w.get ⟨l, hl⟩) g) :
    {p : Fin w.length × Fin w.length | Triangle w g p.1 p.2 ∧ p.2.val < l + 1} =
      {p : Fin w.length × Fin w.length | Triangle w g p.1 p.2 ∧ p.2.val < l} := by
  ext p
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨ht, hp⟩
    refine ⟨ht, ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hp with h | h
    · exact h
    · exfalso
      have hp2 : p.2 = ⟨l, hl⟩ := Fin.ext h
      have hcl := ht.2.2.1
      rw [hp2] at hcl
      exact hc hcl
  · rintro ⟨ht, hp⟩
    exact ⟨ht, Nat.lt_succ_of_lt hp⟩

lemma scan_spec (w : List Crossing) (g : ℕ) : ∀ l : ℕ, l ≤ w.length →
    ((scn g (none, 0) (w.take l)).1 = none →
        ∀ j : Fin w.length, j.val < l → ¬ ClosesFace (w.get j) g) ∧
    (∀ k : ℕ, (scn g (none, 0) (w.take l)).1 = some k →
        ∃ f : Fin w.length, f.val < l ∧ ClosesFace (w.get f) g ∧
          (∀ j : Fin w.length, f < j → j.val < l → ¬ ClosesFace (w.get j) g) ∧
          {j : Fin w.length | f < j ∧ j.val < l ∧ TouchesFace (w.get j) g}.ncard = k) ∧
    (scn g (none, 0) (w.take l)).2 =
      {p : Fin w.length × Fin w.length | Triangle w g p.1 p.2 ∧ p.2.val < l}.ncard := by
  intro l
  induction l with
  | zero =>
    intro _
    refine ⟨fun _ j hj => absurd hj (Nat.not_lt_zero _), fun k hk => ?_, ?_⟩
    · simp [scn] at hk
    · have hempty : {p : Fin w.length × Fin w.length |
          Triangle w g p.1 p.2 ∧ p.2.val < 0} = ∅ := by
        ext p
        simp
      rw [hempty, Set.ncard_empty]
      simp [scn]
  | succ l ih =>
    intro hl
    have hl' : l < w.length := hl
    obtain ⟨ih1, ih2, ih3⟩ := ih (Nat.le_of_lt hl')
    rw [take_succ_get w l hl', scn_append, scn_cons, scn_nil]
    generalize scn g (none, 0) (w.take l) = σ at ih1 ih2 ih3 ⊢
    obtain ⟨st, k0⟩ := σ
    dsimp only at ih1 ih2 ih3
    by_cases hc : (w.get ⟨l, hl'⟩).startSlot ≤ g ∧
        g + 1 < (w.get ⟨l, hl'⟩).startSlot + (w.get ⟨l, hl'⟩).width
    · have hcF : ClosesFace (w.get ⟨l, hl'⟩) g := hc
      have hstp : stp g (st, k0) (w.get ⟨l, hl'⟩) =
          (some 0, if st = some 1 then k0 + 1 else k0) := by
        unfold stp
        rw [if_pos hc]
      rw [hstp]
      refine ⟨fun h => ?_, fun k hk => ?_, ?_⟩
      · exact absurd h (by simp)
      · have hk0 : k = 0 := by
          have hk' : some 0 = some k := hk
          exact (Option.some.inj hk').symm
        subst hk0
        refine ⟨⟨l, hl'⟩, Nat.lt_succ_self l, hcF, fun j hj1 hj2 => ?_, ?_⟩
        · exfalso
          have hlj : l < j.val := hj1
          omega
        · have hempty : {j : Fin w.length | (⟨l, hl'⟩ : Fin w.length) < j ∧ j.val < l + 1 ∧
              TouchesFace (w.get j) g} = ∅ := by
            ext j
            simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
            rintro ⟨h1, h2, _⟩
            have hlj : l < j.val := h1
            omega
          rw [hempty, Set.ncard_empty]
      · dsimp only
        by_cases hst : st = some 1
        · rw [if_pos hst]
          obtain ⟨f0, hf0, hcf0, hnf0, hcard⟩ := ih2 1 hst
          have htri : Triangle w g f0 ⟨l, hl'⟩ := by
            refine ⟨hf0, hcf0, hcF, fun j hj1 hj2 => hnf0 j hj1 hj2, ?_⟩
            obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp hcard
            have ha_mem : a ∈ {j : Fin w.length |
                f0 < j ∧ j.val < l ∧ TouchesFace (w.get j) g} := by
              rw [ha]
              exact Set.mem_singleton a
            refine ⟨a, ⟨ha_mem.1, ha_mem.2.1, ha_mem.2.2⟩, fun b hb => ?_⟩
            have hb_mem : b ∈ {j : Fin w.length |
                f0 < j ∧ j.val < l ∧ TouchesFace (w.get j) g} :=
              ⟨hb.1, hb.2.1, hb.2.2⟩
            rw [ha] at hb_mem
            exact hb_mem
          have hset : {p : Fin w.length × Fin w.length |
              Triangle w g p.1 p.2 ∧ p.2.val < l + 1} =
              insert (f0, (⟨l, hl'⟩ : Fin w.length))
                {p : Fin w.length × Fin w.length | Triangle w g p.1 p.2 ∧ p.2.val < l} := by
            ext p
            simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
            constructor
            · rintro ⟨hp, hpl⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hpl with h | h
              · exact Or.inr ⟨hp, h⟩
              · left
                have hp2 : p.2 = ⟨l, hl'⟩ := Fin.ext h
                have hlt : p.1.val < l := by
                  have h12 : p.1.val < p.2.val := hp.1
                  omega
                have hno : ∀ j : Fin w.length, p.1 < j → j.val < l →
                    ¬ ClosesFace (w.get j) g := by
                  intro j hj1 hj2
                  exact hp.2.2.2.1 j hj1 (by rw [hp2]; exact hj2)
                have hp1 : p.1 = f0 := last_closer_unique hlt hp.2.1 hno hf0 hcf0 hnf0
                exact Prod.ext hp1 hp2
            · rintro (h | ⟨hp, hpl⟩)
              · rw [h]
                exact ⟨htri, Nat.lt_succ_self l⟩
              · exact ⟨hp, Nat.lt_succ_of_lt hpl⟩
          rw [hset, Set.ncard_insert_of_notMem, ← ih3]
          intro hmem
          exact absurd hmem.2 (lt_irrefl l)
        · rw [if_neg hst, ih3]
          congr 1
          ext p
          simp only [Set.mem_ofPred_eq]
          constructor
          · rintro ⟨hp, hpl⟩
            exact ⟨hp, Nat.lt_succ_of_lt hpl⟩
          · rintro ⟨hp, hpl⟩
            refine ⟨hp, ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hpl with h | h
            · exact h
            · exfalso
              have hp2 : p.2 = ⟨l, hl'⟩ := Fin.ext h
              have hlt : p.1.val < l := by
                have h12 : p.1.val < p.2.val := hp.1
                omega
              have hno : ∀ j : Fin w.length, p.1 < j → j.val < l →
                  ¬ ClosesFace (w.get j) g := by
                intro j hj1 hj2
                exact hp.2.2.2.1 j hj1 (by rw [hp2]; exact hj2)
              cases st with
              | none => exact ih1 rfl p.1 hlt hp.2.1
              | some k =>
                obtain ⟨f0, hf0, hcf0, hnf0, hcard⟩ := ih2 k rfl
                have hp1 : p.1 = f0 := last_closer_unique hlt hp.2.1 hno hf0 hcf0 hnf0
                obtain ⟨a, ha, hauniq⟩ := hp.2.2.2.2
                have hone : {j : Fin w.length |
                    f0 < j ∧ j.val < l ∧ TouchesFace (w.get j) g} = {a} := by
                  ext b
                  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
                  constructor
                  · rintro ⟨hb1, hb2, hb3⟩
                    exact hauniq b ⟨by rw [hp1]; exact hb1, by rw [hp2]; exact hb2, hb3⟩
                  · intro hba
                    rw [hba]
                    refine ⟨by rw [← hp1]; exact ha.1, ?_, ha.2.2⟩
                    have ha2 : a.val < p.2.val := ha.2.1
                    omega
                rw [hone, Set.ncard_singleton] at hcard
                exact hst (by rw [← hcard])
    · have hncF : ¬ ClosesFace (w.get ⟨l, hl'⟩) g := hc
      have hget : ∀ j : Fin w.length, j.val = l → j = ⟨l, hl'⟩ := fun j hj => Fin.ext hj
      have hcount : (stp g (st, k0) (w.get ⟨l, hl'⟩)).2 = k0 := by
        unfold stp
        rw [if_neg hc]
        split_ifs <;> rfl
      have hnoc : ∀ j : Fin w.length, j.val = l → ¬ ClosesFace (w.get j) g := by
        intro j hj
        rw [hget j hj]
        exact hncF
      refine ⟨?_, ?_, ?_⟩
      · intro hnone j hj
        have hstn : st = none := by
          by_cases ht : (w.get ⟨l, hl'⟩).startSlot = g + 1 ∨
              (w.get ⟨l, hl'⟩).startSlot + (w.get ⟨l, hl'⟩).width = g + 1
          · rw [stp_touches hc ht] at hnone
            cases st with
            | none => rfl
            | some x => simp at hnone
          · rw [stp_none hc ht] at hnone
            exact hnone
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
        · exact ih1 hstn j h
        · exact hnoc j h
      · intro k hk
        by_cases ht : (w.get ⟨l, hl'⟩).startSlot = g + 1 ∨
            (w.get ⟨l, hl'⟩).startSlot + (w.get ⟨l, hl'⟩).width = g + 1
        · have htF : TouchesFace (w.get ⟨l, hl'⟩) g := ht
          rw [stp_touches hc ht] at hk
          cases st with
          | none => simp at hk
          | some k' =>
            have hkk : k' + 1 = k := by
              have hk' : some (k' + 1) = some k := hk
              exact Option.some.inj hk'
            obtain ⟨f0, hf0, hcf0, hnf0, hcard⟩ := ih2 k' rfl
            refine ⟨f0, Nat.lt_succ_of_lt hf0, hcf0, fun j hj1 hj2 => ?_, ?_⟩
            · rcases Nat.lt_succ_iff_lt_or_eq.mp hj2 with h | h
              · exact hnf0 j hj1 h
              · exact hnoc j h
            · have hset : {j : Fin w.length |
                  f0 < j ∧ j.val < l + 1 ∧ TouchesFace (w.get j) g} =
                  insert (⟨l, hl'⟩ : Fin w.length)
                    {j : Fin w.length | f0 < j ∧ j.val < l ∧ TouchesFace (w.get j) g} := by
                ext j
                simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
                constructor
                · rintro ⟨h1, h2, h3⟩
                  rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h | h
                  · exact Or.inr ⟨h1, h, h3⟩
                  · exact Or.inl (hget j h)
                · rintro (h | ⟨h1, h2, h3⟩)
                  · rw [h]
                    exact ⟨hf0, Nat.lt_succ_self l, htF⟩
                  · exact ⟨h1, Nat.lt_succ_of_lt h2, h3⟩
              rw [hset, Set.ncard_insert_of_notMem, hcard, hkk]
              intro hmem
              exact absurd hmem.2.1 (lt_irrefl l)
        · have hntF : ¬ TouchesFace (w.get ⟨l, hl'⟩) g := ht
          rw [stp_none hc ht] at hk
          obtain ⟨f0, hf0, hcf0, hnf0, hcard⟩ := ih2 k hk
          refine ⟨f0, Nat.lt_succ_of_lt hf0, hcf0, fun j hj1 hj2 => ?_, ?_⟩
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hj2 with h | h
            · exact hnf0 j hj1 h
            · exact hnoc j h
          · rw [← hcard]
            congr 1
            ext j
            simp only [Set.mem_ofPred_eq]
            constructor
            · rintro ⟨h1, h2, h3⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h | h
              · exact ⟨h1, h, h3⟩
              · exfalso
                rw [hget j h] at h3
                exact hntF h3
            · rintro ⟨h1, h2, h3⟩
              exact ⟨h1, Nat.lt_succ_of_lt h2, h3⟩
      · rw [hcount, tri_set_of_not_closes w g l hl' hncF]
        exact ih3

lemma tri_bridge (w : List Crossing) (g : ℕ) :
    {p : Fin w.length × Fin w.length | Triangle w g p.1 p.2}.ncard = tri g w := by
  have h := (scan_spec w g w.length (le_refl _)).2.2
  rw [List.take_length] at h
  unfold tri
  rw [h]
  congr 1
  ext p
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun hp => ⟨hp, p.2.isLt⟩, fun hp => hp.1⟩

lemma triangleCount_eq (n : ℕ) (w : List Crossing) :
    triangleCount n w = ∑ g ∈ Finset.range (n - 1), tri g w := by
  classical
  let T := (Finset.univ : Finset (Fin (n - 1) × Fin w.length × Fin w.length)).filter
    (fun t => Triangle w t.1.val t.2.1 t.2.2)
  have hTcard : triangleCount n w = T.card := by
    unfold triangleCount
    rw [← Set.ncard_coe_finset T]
    congr 1; ext t
    simp only [T, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  have hfib : T.card = ∑ g : Fin (n - 1),
      ((Finset.univ : Finset (Fin w.length × Fin w.length)).filter
        (fun p => Triangle w g.val p.1 p.2)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun t => t.1) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun g _ => ?_
    refine Finset.card_bij (fun t _ => t.2) ?_ ?_ ?_
    · rintro ⟨g', f, l⟩ ht
      simp only [Finset.mem_filter, T, Finset.mem_univ, true_and] at ht ⊢
      rcases ht with ⟨htri, rfl⟩; exact htri
    · rintro ⟨g1, f1, l1⟩ ht1 ⟨g2, f2, l2⟩ ht2 heq
      simp only [Finset.mem_filter] at ht1 ht2
      rcases ht1 with ⟨_, rfl⟩; rcases ht2 with ⟨_, rfl⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; rfl
    · rintro ⟨f, l⟩ hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨(g, f, l),
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, rfl⟩, rfl⟩
  rw [hTcard, hfib, ← Fin.sum_univ_eq_sum_range (fun g => tri g w) (n - 1)]
  refine Finset.sum_congr rfl fun g _ => ?_
  show _ = tri g.val w
  rw [← tri_bridge w g.val, ← Set.ncard_coe_finset]
  congr 1
  ext p
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]

/-! ### Section 6: the replaced word is still complete -/

def OkN (n : ℕ) (o : List ℕ) (c : Crossing) : Prop :=
  2 ≤ c.width ∧ c.startSlot + c.width ≤ n ∧
    ∀ a b : ℕ, c.startSlot ≤ a → a < b → b < c.startSlot + c.width → o.getD a 0 < o.getD b 0

def ValidN (n : ℕ) : List ℕ → List Crossing → Prop
  | _, [] => True
  | o, c :: w => OkN n o c ∧ ValidN n (reverseBlock o c) w

lemma validN_cons (n : ℕ) (o : List ℕ) (c : Crossing) (w : List Crossing) :
    ValidN n o (c :: w) ↔ OkN n o c ∧ ValidN n (reverseBlock o c) w := Iff.rfl

lemma validN_of_forall (n : ℕ) : ∀ (w : List Crossing) (o : List ℕ),
    (∀ j : Fin w.length,
      2 ≤ (w.get j).width ∧ (w.get j).startSlot + (w.get j).width ≤ n ∧
        ∀ a b : ℕ, (w.get j).startSlot ≤ a → a < b →
          b < (w.get j).startSlot + (w.get j).width →
          ((w.take j.val).foldl reverseBlock o).getD a 0 <
            ((w.take j.val).foldl reverseBlock o).getD b 0) ↔ ValidN n o w := by
  intro w
  induction w with
  | nil =>
    intro o
    constructor
    · intro _
      trivial
    · intro _ j
      exact absurd j.isLt (Nat.not_lt_zero _)
  | cons c w ih =>
    intro o
    rw [validN_cons, ← ih (reverseBlock o c)]
    constructor
    · intro h
      exact ⟨h ⟨0, Nat.succ_pos _⟩, fun j => h ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩⟩
    · rintro ⟨h0, hs⟩ ⟨j, hj⟩
      cases j with
      | zero => exact h0
      | succ j => exact hs ⟨j, Nat.lt_of_succ_lt_succ hj⟩

lemma complete_iff (n : ℕ) (w : List Crossing) :
    Complete n w ↔ ValidN n (List.range n) w ∧
      w.foldl reverseBlock (List.range n) = (List.range n).reverse :=
  ⟨fun h => ⟨(validN_of_forall n w _).mp h.1, h.2⟩,
   fun h => (And.intro ((validN_of_forall n w _).mpr h.1) h.2 : Complete n w)⟩

lemma validN_append (n : ℕ) (a b : List Crossing) : ∀ o : List ℕ,
    ValidN n o (a ++ b) ↔ ValidN n o a ∧ ValidN n (a.foldl reverseBlock o) b := by
  induction a with
  | nil =>
    intro o
    constructor
    · intro h
      exact ⟨trivial, h⟩
    · intro h
      exact h.2
  | cons c a ih =>
    intro o
    show OkN n o c ∧ ValidN n (reverseBlock o c) (a ++ b) ↔
      (OkN n o c ∧ ValidN n (reverseBlock o c) a) ∧
        ValidN n (a.foldl reverseBlock (reverseBlock o c)) b
    rw [ih (reverseBlock o c)]
    tauto

lemma validN_bounds (n : ℕ) : ∀ (V : List Crossing) (o : List ℕ), ValidN n o V →
    ∀ v ∈ V, 2 ≤ v.width ∧ v.startSlot + v.width ≤ n := by
  intro V
  induction V with
  | nil =>
    intro o _ v hv
    exact absurd hv (by simp)
  | cons c V ih =>
    intro o h v hv
    obtain ⟨hok, hrest⟩ := (validN_cons n o c V).mp h
    rcases List.mem_cons.mp hv with rfl | hv'
    · exact ⟨hok.1, hok.2.1⟩
    · exact ih _ hrest v hv'

lemma ext_getD {l₁ l₂ : List ℕ} {n : ℕ} (h1 : l₁.length = n) (h2 : l₂.length = n)
    (h : ∀ i, i < n → l₁.getD i 0 = l₂.getD i 0) : l₁ = l₂ := by
  apply List.ext_getElem (h1.trans h2.symm)
  intro i hi1 hi2
  have hi := h i (by omega)
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1,
    List.getElem?_eq_getElem hi2] at hi
  exact hi

lemma local_embed (n s m : ℕ) (o : List ℕ) (hs : s + m ≤ n)
    (hinc : ∀ a b : ℕ, s ≤ a → a < b → b < s + m → o.getD a 0 < o.getD b 0) :
    ∀ (V : List Crossing) (p o' : List ℕ), p.Perm (List.range m) → o'.length = n →
      (∀ i, i < n → o'.getD i 0 =
        if s ≤ i ∧ i < s + m then o.getD (s + p.getD (i - s) 0) 0 else o.getD i 0) →
      ValidN m p V →
      ValidN n o' (V.map (shf s)) ∧ ((V.map (shf s)).foldl reverseBlock o').length = n ∧
        ∀ i, i < n → ((V.map (shf s)).foldl reverseBlock o').getD i 0 =
          if s ≤ i ∧ i < s + m then o.getD (s + (V.foldl reverseBlock p).getD (i - s) 0) 0
          else o.getD i 0 := by
  intro V
  induction V with
  | nil =>
    intro p o' _ ho' hspec _
    exact ⟨trivial, ho', hspec⟩
  | cons v V ih =>
    intro p o' hp ho' hspec hval
    obtain ⟨⟨hw2, hbound, hincr⟩, hrest⟩ := (validN_cons m p v V).mp hval
    have hplen : p.length = m := by
      have hpl := hp.length_eq
      rw [List.length_range] at hpl
      exact hpl
    have hpm : ∀ i, i < m → p.getD i 0 < m := by
      intro i hi
      have hmem : p.getD i 0 ∈ p := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
        exact List.getElem_mem _
      exact List.mem_range.mp (hp.mem_iff.mp hmem)
    have hok : OkN n o' (shf s v) := by
      unfold OkN
      refine ⟨hw2, by show s + v.startSlot + v.width ≤ n; omega, ?_⟩
      intro x y hx hxy hy
      have hx' : s + v.startSlot ≤ x := hx
      have hy' : y < s + v.startSlot + v.width := hy
      rw [hspec x (by omega), hspec y (by omega),
        if_pos (show s ≤ x ∧ x < s + m by omega), if_pos (show s ≤ y ∧ y < s + m by omega)]
      apply hinc
      · omega
      · have hxy' := hincr (x - s) (y - s) (by omega) (by omega) (by omega)
        omega
      · have hym := hpm (y - s) (by omega)
        omega
    have hp1 : (reverseBlock p v).Perm (List.range m) := (reverseBlock_perm p v).trans hp
    have ho1 : (reverseBlock o' (shf s v)).length = n := by
      rw [(reverseBlock_perm o' (shf s v)).length_eq]
      exact ho'
    have hsb : (shf s v).startSlot + (shf s v).width ≤ n := by
      show s + v.startSlot + v.width ≤ n
      omega
    have hspec1 : ∀ i, i < n → (reverseBlock o' (shf s v)).getD i 0 =
        if s ≤ i ∧ i < s + m then o.getD (s + (reverseBlock p v).getD (i - s) 0) 0
        else o.getD i 0 := by
      intro i hi
      rw [reverseBlock_getD o' (shf s v) ho' hsb hi]
      by_cases hblk : s + v.startSlot ≤ i ∧ i < s + v.startSlot + v.width
      · have hblk' : (shf s v).startSlot ≤ i ∧
            i < (shf s v).startSlot + (shf s v).width := hblk
        have hidx : 2 * (shf s v).startSlot + (shf s v).width - 1 - i < n := by
          show 2 * (s + v.startSlot) + v.width - 1 - i < n
          omega
        have hwin1 : s ≤ 2 * (shf s v).startSlot + (shf s v).width - 1 - i ∧
            2 * (shf s v).startSlot + (shf s v).width - 1 - i < s + m := by
          show s ≤ 2 * (s + v.startSlot) + v.width - 1 - i ∧
            2 * (s + v.startSlot) + v.width - 1 - i < s + m
          omega
        have hidx2 : 2 * (shf s v).startSlot + (shf s v).width - 1 - i - s =
            2 * v.startSlot + v.width - 1 - (i - s) := by
          show 2 * (s + v.startSlot) + v.width - 1 - i - s =
            2 * v.startSlot + v.width - 1 - (i - s)
          omega
        rw [if_pos hblk', hspec _ hidx, if_pos hwin1,
          if_pos (show s ≤ i ∧ i < s + m by omega),
          reverseBlock_getD p v hplen hbound (show i - s < m by omega),
          if_pos (show v.startSlot ≤ i - s ∧ i - s < v.startSlot + v.width by omega), hidx2]
      · have hblk' : ¬ ((shf s v).startSlot ≤ i ∧
            i < (shf s v).startSlot + (shf s v).width) := hblk
        rw [if_neg hblk', hspec i hi]
        by_cases hwin : s ≤ i ∧ i < s + m
        · rw [if_pos hwin, if_pos hwin,
            reverseBlock_getD p v hplen hbound (show i - s < m by omega),
            if_neg (show ¬ (v.startSlot ≤ i - s ∧ i - s < v.startSlot + v.width) by omega)]
        · rw [if_neg hwin, if_neg hwin]
    obtain ⟨hv, hl, hsp⟩ :=
      ih (reverseBlock p v) (reverseBlock o' (shf s v)) hp1 ho1 hspec1 hrest
    exact ⟨(validN_cons n o' (shf s v) (V.map (shf s))).mpr ⟨hok, hv⟩, hl, hsp⟩

theorem replace_complete (n s m : ℕ) (pre post V : List Crossing)
    (hC : Complete n (pre ++ [⟨s, m⟩] ++ post)) (hV : Complete m V) :
    Complete n (pre ++ V.map (shf s) ++ post) := by
  rw [complete_iff] at hC hV ⊢
  obtain ⟨hval, hfold⟩ := hC
  obtain ⟨hVval, hVfold⟩ := hV
  rw [validN_append, validN_append] at hval
  obtain ⟨⟨hpre, hc⟩, hpost⟩ := hval
  simp only [List.foldl_append] at hpost hfold
  have holen : (pre.foldl reverseBlock (List.range n)).length = n :=
    foldl_reverseBlock_length n pre
  rw [validN_append, validN_append]
  simp only [List.foldl_append]
  generalize pre.foldl reverseBlock (List.range n) = o at hc hpost hfold holen ⊢
  obtain ⟨⟨_, hsm, hinc⟩, _⟩ := (validN_cons n o ⟨s, m⟩ []).mp hc
  have hsm' : s + m ≤ n := hsm
  have hinit : ∀ i, i < n → o.getD i 0 =
      if s ≤ i ∧ i < s + m then o.getD (s + (List.range m).getD (i - s) 0) 0
      else o.getD i 0 := by
    intro i hi
    by_cases hw : s ≤ i ∧ i < s + m
    · have hr : (List.range m).getD (i - s) 0 = i - s := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_range (by omega)]
        rfl
      rw [if_pos hw, hr, show s + (i - s) = i from by omega]
    · rw [if_neg hw]
  obtain ⟨hUval, hUlen, hUspec⟩ := local_embed n s m o hsm' hinc V (List.range m) o
    (List.Perm.refl _) holen hinit hVval
  have hUfold : (V.map (shf s)).foldl reverseBlock o = reverseBlock o ⟨s, m⟩ := by
    apply ext_getD hUlen (by rw [(reverseBlock_perm o ⟨s, m⟩).length_eq]; exact holen)
    intro i hi
    have e1 : (if (⟨s, m⟩ : Crossing).startSlot ≤ i ∧
        i < (⟨s, m⟩ : Crossing).startSlot + (⟨s, m⟩ : Crossing).width
        then o.getD (2 * (⟨s, m⟩ : Crossing).startSlot + (⟨s, m⟩ : Crossing).width - 1 - i) 0
        else o.getD i 0) =
        (if s ≤ i ∧ i < s + m then o.getD (2 * s + m - 1 - i) 0 else o.getD i 0) := rfl
    rw [hUspec i hi, reverseBlock_getD o ⟨s, m⟩ holen hsm hi, e1, hVfold]
    by_cases hw : s ≤ i ∧ i < s + m
    · have hr : (List.range m).reverse.getD (i - s) 0 = m - 1 - (i - s) := by
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_reverse (by rw [List.length_range]; omega),
          List.length_range, List.getElem?_range (by omega)]
        rfl
      rw [if_pos hw, if_pos hw, hr,
        show s + (m - 1 - (i - s)) = 2 * s + m - 1 - i from by omega]
    · rw [if_neg hw, if_neg hw]
  rw [hUfold]
  exact ⟨⟨⟨hpre, hUval⟩, hpost⟩, hfold⟩

/-! ### Section 7: a checker for small local words -/

def okB (n : ℕ) (o : List ℕ) (c : Crossing) : Bool :=
  decide (2 ≤ c.width) && decide (c.startSlot + c.width ≤ n) &&
    (List.range c.width).all (fun i => (List.range c.width).all (fun j =>
      decide (i < j → o.getD (c.startSlot + i) 0 < o.getD (c.startSlot + j) 0)))

def validB (n : ℕ) : List ℕ → List Crossing → Bool
  | _, [] => true
  | o, c :: w => okB n o c && validB n (reverseBlock o c) w

lemma okB_ok {n : ℕ} {o : List ℕ} {c : Crossing} (h : okB n o c = true) : OkN n o c := by
  unfold okB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  unfold OkN
  refine ⟨h1, h2, fun a b ha hab hb => ?_⟩
  have hab' := h3 (a - c.startSlot) (by omega) (b - c.startSlot) (by omega) (by omega)
  have ea : c.startSlot + (a - c.startSlot) = a := by omega
  have eb : c.startSlot + (b - c.startSlot) = b := by omega
  rw [ea, eb] at hab'
  exact hab'

lemma validB_valid {n : ℕ} : ∀ (w : List Crossing) (o : List ℕ),
    validB n o w = true → ValidN n o w := by
  intro w
  induction w with
  | nil =>
    intro o _
    trivial
  | cons c w ih =>
    intro o h
    have h' : (okB n o c && validB n (reverseBlock o c) w) = true := h
    rw [Bool.and_eq_true] at h'
    exact (validN_cons n o c w).mpr ⟨okB_ok h'.1, ih _ h'.2⟩

/-! ### Section 8: the local word for a crossing of five wires -/

def pent : List Crossing :=
  [⟨0, 2⟩, ⟨2, 2⟩, ⟨1, 2⟩, ⟨0, 2⟩, ⟨2, 2⟩, ⟨3, 2⟩, ⟨2, 2⟩, ⟨1, 2⟩, ⟨0, 2⟩, ⟨2, 2⟩]

lemma pent_complete : Complete 5 pent :=
  (complete_iff 5 pent).mpr ⟨validB_valid pent (List.range 5) (by decide), by decide⟩

lemma pent_cert : Cert 5 pent := by
  unfold Cert
  decide

/-! ### Section 9: the local word for a crossing of six or more wires -/

def zig : ℕ → List Crossing
  | 0 => []
  | t + 1 => zig t ++ [⟨t + 4, 2⟩, ⟨t + 3, 2⟩]

def p0 : List Crossing := [⟨0, 2⟩, ⟨2, 2⟩, ⟨1, 2⟩, ⟨2, 3⟩]

def fam (t : ℕ) : List Crossing := p0 ++ zig (t + 1) ++ [⟨0, t + 4⟩, ⟨t + 3, 2⟩]

def Desc (n : ℕ) (o : List ℕ) (f : ℕ → ℕ) : Prop :=
  o.length = n ∧ ∀ i, i < n → o.getD i 0 = f i

lemma desc_range (n : ℕ) : Desc n (List.range n) (fun i => i) := by
  unfold Desc
  refine ⟨by simp, fun i hi => ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_range hi]
  rfl

lemma desc_congr {n : ℕ} {o : List ℕ} {f f' : ℕ → ℕ} (hd : Desc n o f)
    (h : ∀ i, i < n → f i = f' i) : Desc n o f' := by
  unfold Desc at hd ⊢
  exact ⟨hd.1, fun i hi => (hd.2 i hi).trans (h i hi)⟩

lemma desc_step (n s w : ℕ) (o : List ℕ) (f : ℕ → ℕ) (hd : Desc n o f) (hw : 2 ≤ w)
    (hb : s + w ≤ n) (hmono : ∀ a b, s ≤ a → a < b → b < s + w → f a < f b) :
    OkN n o ⟨s, w⟩ ∧ Desc n (reverseBlock o ⟨s, w⟩)
      (fun i => if s ≤ i ∧ i < s + w then f (2 * s + w - 1 - i) else f i) := by
  unfold Desc at hd
  obtain ⟨hlen, hf⟩ := hd
  unfold OkN Desc
  refine ⟨⟨hw, hb, fun a b ha hab hbb => ?_⟩, ?_, fun i hi => ?_⟩
  · have ha' : s ≤ a := ha
    have hbb' : b < s + w := hbb
    rw [hf a (by omega), hf b (by omega)]
    exact hmono a b ha' hab hbb'
  · rw [(reverseBlock_perm o ⟨s, w⟩).length_eq]
    exact hlen
  · show (reverseBlock o ⟨s, w⟩).getD i 0 =
      if s ≤ i ∧ i < s + w then f (2 * s + w - 1 - i) else f i
    have e1 : (if (⟨s, w⟩ : Crossing).startSlot ≤ i ∧
        i < (⟨s, w⟩ : Crossing).startSlot + (⟨s, w⟩ : Crossing).width
        then o.getD (2 * (⟨s, w⟩ : Crossing).startSlot + (⟨s, w⟩ : Crossing).width - 1 - i) 0
        else o.getD i 0) =
        (if s ≤ i ∧ i < s + w then o.getD (2 * s + w - 1 - i) 0 else o.getD i 0) := rfl
    rw [reverseBlock_getD o ⟨s, w⟩ hlen hb hi, e1]
    by_cases h : s ≤ i ∧ i < s + w
    · rw [if_pos h, if_pos h, hf _ (by omega)]
    · rw [if_neg h, if_neg h, hf i hi]

def ordF (j i : ℕ) : ℕ :=
  if i = 0 then 1 else if i ≤ j + 2 then i + 2 else if i = j + 3 then 2
  else if i = j + 4 then 0 else i

lemma ordF_zero (j x : ℕ) (h : x = 0) : ordF j x = 1 := by
  unfold ordF
  rw [if_pos h]

lemma ordF_low (j x : ℕ) (h1 : 1 ≤ x) (h2 : x ≤ j + 2) : ordF j x = x + 2 := by
  unfold ordF
  rw [if_neg (show ¬ (x = 0) by omega), if_pos h2]

lemma ordF_a (j x : ℕ) (h : x = j + 3) : ordF j x = 2 := by
  unfold ordF
  rw [if_neg (show ¬ (x = 0) by omega), if_neg (show ¬ (x ≤ j + 2) by omega), if_pos h]

lemma ordF_b (j x : ℕ) (h : x = j + 4) : ordF j x = 0 := by
  unfold ordF
  rw [if_neg (show ¬ (x = 0) by omega), if_neg (show ¬ (x ≤ j + 2) by omega),
    if_neg (show ¬ (x = j + 3) by omega), if_pos h]

lemma ordF_high (j x : ℕ) (h : j + 5 ≤ x) : ordF j x = x := by
  unfold ordF
  rw [if_neg (show ¬ (x = 0) by omega), if_neg (show ¬ (x ≤ j + 2) by omega),
    if_neg (show ¬ (x = j + 3) by omega), if_neg (show ¬ (x = j + 4) by omega)]

lemma p0_spec (n : ℕ) (hn : 5 ≤ n) :
    ValidN n (List.range n) p0 ∧ Desc n (p0.foldl reverseBlock (List.range n)) (ordF 0) := by
  obtain ⟨k1, d1⟩ := desc_step n 0 2 _ _ (desc_range n) (le_refl 2) (by omega)
    (by intro a b _ h2 _; exact h2)
  obtain ⟨k2, d2⟩ := desc_step n 2 2 _ _ d1 (le_refl 2) (by omega)
    (by intro a b h1 h2 h3; split_ifs <;> omega)
  obtain ⟨k3, d3⟩ := desc_step n 1 2 _ _ d2 (le_refl 2) (by omega)
    (by intro a b h1 h2 h3; split_ifs <;> omega)
  obtain ⟨k4, d4⟩ := desc_step n 2 3 _ _ d3 (by omega) (by omega)
    (by intro a b h1 h2 h3; split_ifs <;> omega)
  refine ⟨(validN_cons _ _ _ _).mpr ⟨k1, (validN_cons _ _ _ _).mpr ⟨k2,
    (validN_cons _ _ _ _).mpr ⟨k3, (validN_cons _ _ _ _).mpr ⟨k4, trivial⟩⟩⟩⟩, ?_⟩
  refine desc_congr d4 ?_
  intro i hi
  unfold ordF
  split_ifs <;> omega

lemma zig_spec (n : ℕ) : ∀ j : ℕ, j + 5 ≤ n →
    ValidN n (List.range n) (p0 ++ zig j) ∧
      Desc n ((p0 ++ zig j).foldl reverseBlock (List.range n)) (ordF j) := by
  intro j
  induction j with
  | zero =>
    intro hn
    have e : p0 ++ zig 0 = p0 := List.append_nil p0
    rw [e]
    exact p0_spec n (by omega)
  | succ j ih =>
    intro hn
    obtain ⟨hv, hd⟩ := ih (by omega)
    have hz : p0 ++ zig (j + 1) = (p0 ++ zig j) ++ [⟨j + 4, 2⟩, ⟨j + 3, 2⟩] :=
      (List.append_assoc p0 (zig j) [⟨j + 4, 2⟩, ⟨j + 3, 2⟩]).symm
    rw [hz, validN_append,
      List.foldl_append (l := p0 ++ zig j) (l' := [⟨j + 4, 2⟩, ⟨j + 3, 2⟩])]
    obtain ⟨k1, d1⟩ := desc_step n (j + 4) 2 _ _ hd (le_refl 2) (by omega)
      (by intro a b h1 h2 h3; unfold ordF; split_ifs <;> omega)
    obtain ⟨k2, d2⟩ := desc_step n (j + 3) 2 _ _ d1 (le_refl 2) (by omega)
      (by intro a b h1 h2 h3; unfold ordF; split_ifs <;> omega)
    refine ⟨⟨hv, (validN_cons _ _ _ _).mpr ⟨k1, (validN_cons _ _ _ _).mpr ⟨k2, trivial⟩⟩⟩, ?_⟩
    refine desc_congr d2 ?_
    intro i hi
    show (if j + 3 ≤ i ∧ i < j + 3 + 2 then
        (if j + 4 ≤ 2 * (j + 3) + 2 - 1 - i ∧ 2 * (j + 3) + 2 - 1 - i < j + 4 + 2
          then ordF j (2 * (j + 4) + 2 - 1 - (2 * (j + 3) + 2 - 1 - i))
          else ordF j (2 * (j + 3) + 2 - 1 - i))
      else (if j + 4 ≤ i ∧ i < j + 4 + 2 then ordF j (2 * (j + 4) + 2 - 1 - i)
        else ordF j i)) = ordF (j + 1) i
    rcases (by omega : i = j + 3 ∨ i = j + 4 ∨ i = j + 5 ∨ i ≤ j + 2 ∨ j + 6 ≤ i) with
      h | h | h | h | h
    · rw [if_pos (by omega), if_pos (by omega), ordF_high j _ (by omega),
        ordF_low (j + 1) _ (by omega) (by omega)]
      omega
    · rw [if_pos (by omega), if_neg (by omega), ordF_a j _ (by omega),
        ordF_a (j + 1) _ (by omega)]
    · rw [if_neg (by omega), if_pos (by omega), ordF_b j _ (by omega),
        ordF_b (j + 1) _ (by omega)]
    · rw [if_neg (by omega), if_neg (by omega)]
      rcases Nat.eq_zero_or_pos i with h0 | h0
      · rw [ordF_zero j i h0, ordF_zero (j + 1) i h0]
      · rw [ordF_low j i (by omega) (by omega), ordF_low (j + 1) i (by omega) (by omega)]
    · rw [if_neg (by omega), if_neg (by omega), ordF_high j i (by omega),
        ordF_high (j + 1) i (by omega)]

lemma fam_complete (t : ℕ) : Complete (t + 6) (fam t) := by
  rw [complete_iff]
  obtain ⟨hv, hd⟩ := zig_spec (t + 6) (t + 1) (by omega)
  obtain ⟨k1, d1⟩ := desc_step (t + 6) 0 (t + 4) _ _ hd (by omega) (by omega)
    (by intro a b h1 h2 h3; unfold ordF; split_ifs <;> omega)
  obtain ⟨k2, d2⟩ := desc_step (t + 6) (t + 3) 2 _ _ d1 (le_refl 2) (by omega)
    (by intro a b h1 h2 h3; unfold ordF; split_ifs <;> omega)
  have hfam : fam t = (p0 ++ zig (t + 1)) ++ [⟨0, t + 4⟩, ⟨t + 3, 2⟩] := rfl
  rw [hfam, validN_append,
    List.foldl_append (l := p0 ++ zig (t + 1)) (l' := [⟨0, t + 4⟩, ⟨t + 3, 2⟩])]
  refine ⟨⟨hv, (validN_cons _ _ _ _).mpr ⟨k1, (validN_cons _ _ _ _).mpr ⟨k2, trivial⟩⟩⟩, ?_⟩
  unfold Desc at d2
  show reverseBlock (reverseBlock (List.foldl reverseBlock (List.range (t + 6))
    (p0 ++ zig (t + 1))) ⟨0, t + 4⟩) ⟨t + 3, 2⟩ = (List.range (t + 6)).reverse
  apply ext_getD d2.1 (by simp)
  intro i hi
  have hrev : (List.range (t + 6)).reverse.getD i 0 = t + 6 - 1 - i := by
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_reverse (by rw [List.length_range]; exact hi),
      List.length_range, List.getElem?_range (by omega)]
    rfl
  rw [hrev, d2.2 i hi]
  unfold ordF
  (try dsimp only)
  split_ifs <;> omega

/-! ### Section 10: the accounting of the family, by induction on the width -/

lemma stp_mk_none {g a w : ℕ} (h1 : ¬ (a ≤ g ∧ g + 1 < a + w))
    (h2 : ¬ (a = g + 1 ∨ a + w = g + 1)) (σ : Option ℕ × ℕ) : stp g σ ⟨a, w⟩ = σ :=
  stp_none (c := ⟨a, w⟩) h1 h2 σ

lemma stp_mk_eq {g g' a a' w w' : ℕ}
    (h1 : (a ≤ g ∧ g + 1 < a + w) ↔ (a' ≤ g' ∧ g' + 1 < a' + w'))
    (h2 : (a = g + 1 ∨ a + w = g + 1) ↔ (a' = g' + 1 ∨ a' + w' = g' + 1))
    (σ : Option ℕ × ℕ) : stp g σ ⟨a, w⟩ = stp g' σ ⟨a', w'⟩ := by
  simp only [stp, h1, h2]

lemma scan_congr {g g' : ℕ} {V V' : List Crossing}
    (h : ∀ σ : Option ℕ × ℕ, scn g σ V = scn g' σ V') :
    tri g V = tri g' V' ∧ lB g V = lB g' V' ∧ lA g V = lA g' V' := by
  unfold lB lA tri
  rw [h (none, 0), h (some 1, 0)]
  exact ⟨rfl, rfl, rfl⟩

lemma fam_low (t g : ℕ) (hg : g ≤ t + 1) (σ : Option ℕ × ℕ) :
    scn g σ (fam (t + 1)) = scn g σ (fam t) := by
  have e1 : fam (t + 1) = (p0 ++ zig (t + 1)) ++
      [⟨t + 1 + 4, 2⟩, ⟨t + 1 + 3, 2⟩, ⟨0, t + 1 + 4⟩, ⟨t + 1 + 3, 2⟩] := by
    show p0 ++ (zig (t + 1) ++ [⟨t + 1 + 4, 2⟩, ⟨t + 1 + 3, 2⟩]) ++
      [⟨0, t + 1 + 4⟩, ⟨t + 1 + 3, 2⟩] = _
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have e2 : fam t = (p0 ++ zig (t + 1)) ++ [⟨0, t + 4⟩, ⟨t + 3, 2⟩] := rfl
  have h1 : ∀ ρ : Option ℕ × ℕ, stp g ρ ⟨t + 1 + 4, 2⟩ = ρ :=
    fun ρ => stp_mk_none (by omega) (by omega) ρ
  have h2 : ∀ ρ : Option ℕ × ℕ, stp g ρ ⟨t + 1 + 3, 2⟩ = ρ :=
    fun ρ => stp_mk_none (by omega) (by omega) ρ
  have h3 : ∀ ρ : Option ℕ × ℕ, stp g ρ ⟨t + 3, 2⟩ = ρ :=
    fun ρ => stp_mk_none (by omega) (by omega) ρ
  have h4 : ∀ ρ : Option ℕ × ℕ, stp g ρ ⟨0, t + 1 + 4⟩ = stp g ρ ⟨0, t + 4⟩ :=
    fun ρ => stp_mk_eq (by omega) (by omega) ρ
  rw [e1, e2]
  simp only [scn_append, scn_cons, scn_nil, h1, h2, h3, h4]

lemma zig_high (g : ℕ) (hg : 5 ≤ g) : ∀ (k : ℕ) (σ : Option ℕ × ℕ),
    scn (g + 1) σ (zig (k + 1)) = scn g σ (zig k) := by
  intro k
  induction k with
  | zero =>
    intro σ
    have h1 : ∀ ρ : Option ℕ × ℕ, stp (g + 1) ρ ⟨0 + 4, 2⟩ = ρ :=
      fun ρ => stp_mk_none (by omega) (by omega) ρ
    have h2 : ∀ ρ : Option ℕ × ℕ, stp (g + 1) ρ ⟨0 + 3, 2⟩ = ρ :=
      fun ρ => stp_mk_none (by omega) (by omega) ρ
    show scn (g + 1) σ ([] ++ [⟨0 + 4, 2⟩, ⟨0 + 3, 2⟩]) = σ
    simp only [List.nil_append, scn_cons, scn_nil, h1, h2]
  | succ k ih =>
    intro σ
    have e1 : zig (k + 1 + 1) = zig (k + 1) ++ [⟨k + 1 + 4, 2⟩, ⟨k + 1 + 3, 2⟩] := rfl
    have e2 : scn g σ (zig (k + 1)) = scn g (scn g σ (zig k)) [⟨k + 4, 2⟩, ⟨k + 3, 2⟩] :=
      scn_append g σ (zig k) [⟨k + 4, 2⟩, ⟨k + 3, 2⟩]
    have h1 : ∀ ρ : Option ℕ × ℕ, stp (g + 1) ρ ⟨k + 1 + 4, 2⟩ = stp g ρ ⟨k + 4, 2⟩ :=
      fun ρ => stp_mk_eq (by omega) (by omega) ρ
    have h2 : ∀ ρ : Option ℕ × ℕ, stp (g + 1) ρ ⟨k + 1 + 3, 2⟩ = stp g ρ ⟨k + 3, 2⟩ :=
      fun ρ => stp_mk_eq (by omega) (by omega) ρ
    rw [e1, scn_append, ih σ, e2]
    simp only [scn_cons, scn_nil, h1, h2]

lemma p0_high (g : ℕ) (hg : 5 ≤ g) (ρ : Option ℕ × ℕ) : scn g ρ p0 = ρ := by
  have a1 : ∀ τ : Option ℕ × ℕ, stp g τ ⟨0, 2⟩ = τ :=
    fun τ => stp_mk_none (by omega) (by omega) τ
  have a2 : ∀ τ : Option ℕ × ℕ, stp g τ ⟨2, 2⟩ = τ :=
    fun τ => stp_mk_none (by omega) (by omega) τ
  have a3 : ∀ τ : Option ℕ × ℕ, stp g τ ⟨1, 2⟩ = τ :=
    fun τ => stp_mk_none (by omega) (by omega) τ
  have a4 : ∀ τ : Option ℕ × ℕ, stp g τ ⟨2, 3⟩ = τ :=
    fun τ => stp_mk_none (by omega) (by omega) τ
  simp only [p0, scn_cons, scn_nil, a1, a2, a3, a4]

lemma fam_high (t g : ℕ) (hg : 5 ≤ g) (σ : Option ℕ × ℕ) :
    scn (g + 1) σ (fam (t + 1)) = scn g σ (fam t) := by
  have e1 : fam (t + 1) = p0 ++ zig (t + 1 + 1) ++ [⟨0, t + 1 + 4⟩, ⟨t + 1 + 3, 2⟩] := rfl
  have e2 : fam t = p0 ++ zig (t + 1) ++ [⟨0, t + 4⟩, ⟨t + 3, 2⟩] := rfl
  have h1 : ∀ ρ : Option ℕ × ℕ, stp (g + 1) ρ ⟨0, t + 1 + 4⟩ = stp g ρ ⟨0, t + 4⟩ :=
    fun ρ => stp_mk_eq (by omega) (by omega) ρ
  have h2 : ∀ ρ : Option ℕ × ℕ, stp (g + 1) ρ ⟨t + 1 + 3, 2⟩ = stp g ρ ⟨t + 3, 2⟩ :=
    fun ρ => stp_mk_eq (by omega) (by omega) ρ
  rw [e1, e2, scn_append, scn_append, scn_append, scn_append,
    p0_high (g + 1) (by omega) σ, p0_high g hg σ, zig_high g hg (t + 1) σ]
  simp only [scn_cons, scn_nil, h1, h2]

lemma fam_generic : ∀ u : ℕ, tri (u + 5) (fam (u + 4)) = 1 ∧
    lB (u + 5) (fam (u + 4)) = 1 ∧ lA (u + 5) (fam (u + 4)) = 0 := by
  intro u
  induction u with
  | zero => decide
  | succ u ih =>
    obtain ⟨e1, e2, e3⟩ := scan_congr (g := u + 1 + 5) (V := fam (u + 1 + 4)) (g' := u + 5)
      (V' := fam (u + 4)) (fun σ => fam_high (u + 4) (u + 5) (by omega) σ)
    rw [e1, e2, e3]
    exact ih

lemma sumTo_congr (f f' : ℕ → ℕ) : ∀ k : ℕ, (∀ g, g < k → f g = f' g) →
    sumTo f k = sumTo f' k := by
  intro k
  induction k with
  | zero =>
    intro _
    rfl
  | succ k ih =>
    intro h
    show sumTo f k + f k = sumTo f' k + f' k
    rw [ih (fun g hg => h g (by omega)), h k (by omega)]

lemma fam_balance_step (u : ℕ)
    (ih : sumTo (fun g => tri g (fam (u + 4))) (u + 6 + 3) =
      sumTo (fun g => lB g (fam (u + 4)) + lA g (fam (u + 4))) (u + 6 + 3) + 1) :
    sumTo (fun g => tri g (fam (u + 4 + 1))) (u + 6 + 4) =
      sumTo (fun g => lB g (fam (u + 4 + 1)) + lA g (fam (u + 4 + 1))) (u + 6 + 4) + 1 := by
  have h6 := scan_congr (g := u + 6) (V := fam (u + 4 + 1)) (g' := u + 5) (V' := fam (u + 4))
    (fun σ => fam_high (u + 4) (u + 5) (by omega) σ)
  have h7 := scan_congr (g := u + 6 + 1) (V := fam (u + 4 + 1)) (g' := u + 6)
    (V' := fam (u + 4)) (fun σ => fam_high (u + 4) (u + 6) (by omega) σ)
  have h8 := scan_congr (g := u + 6 + 2) (V := fam (u + 4 + 1)) (g' := u + 6 + 1)
    (V' := fam (u + 4)) (fun σ => fam_high (u + 4) (u + 6 + 1) (by omega) σ)
  have h9 := scan_congr (g := u + 6 + 3) (V := fam (u + 4 + 1)) (g' := u + 6 + 2)
    (V' := fam (u + 4)) (fun σ => fam_high (u + 4) (u + 6 + 2) (by omega) σ)
  have hS : sumTo (fun g => tri g (fam (u + 4 + 1))) (u + 6) =
      sumTo (fun g => tri g (fam (u + 4))) (u + 6) :=
    sumTo_congr _ _ (u + 6)
      (fun g hg => (scan_congr (fun σ => fam_low (u + 4) g (by omega) σ)).1)
  have hSL : sumTo (fun g => lB g (fam (u + 4 + 1)) + lA g (fam (u + 4 + 1))) (u + 6) =
      sumTo (fun g => lB g (fam (u + 4)) + lA g (fam (u + 4))) (u + 6) :=
    sumTo_congr _ _ (u + 6) (fun g hg => by
      obtain ⟨_, e2, e3⟩ := scan_congr (fun σ => fam_low (u + 4) g (by omega) σ)
      show lB g (fam (u + 4 + 1)) + lA g (fam (u + 4 + 1)) =
        lB g (fam (u + 4)) + lA g (fam (u + 4))
      rw [e2, e3])
  obtain ⟨g1, g2, g3⟩ := fam_generic u
  have hA : sumTo (fun g => tri g (fam (u + 4 + 1))) (u + 6 + 4) =
      sumTo (fun g => tri g (fam (u + 4 + 1))) (u + 6) + tri (u + 6) (fam (u + 4 + 1)) +
        tri (u + 6 + 1) (fam (u + 4 + 1)) + tri (u + 6 + 2) (fam (u + 4 + 1)) +
        tri (u + 6 + 3) (fam (u + 4 + 1)) := rfl
  have hB : sumTo (fun g => lB g (fam (u + 4 + 1)) + lA g (fam (u + 4 + 1))) (u + 6 + 4) =
      sumTo (fun g => lB g (fam (u + 4 + 1)) + lA g (fam (u + 4 + 1))) (u + 6) +
        (lB (u + 6) (fam (u + 4 + 1)) + lA (u + 6) (fam (u + 4 + 1))) +
        (lB (u + 6 + 1) (fam (u + 4 + 1)) + lA (u + 6 + 1) (fam (u + 4 + 1))) +
        (lB (u + 6 + 2) (fam (u + 4 + 1)) + lA (u + 6 + 2) (fam (u + 4 + 1))) +
        (lB (u + 6 + 3) (fam (u + 4 + 1)) + lA (u + 6 + 3) (fam (u + 4 + 1))) := rfl
  have hC : sumTo (fun g => tri g (fam (u + 4))) (u + 6 + 3) =
      sumTo (fun g => tri g (fam (u + 4))) (u + 6) + tri (u + 6) (fam (u + 4)) +
        tri (u + 6 + 1) (fam (u + 4)) + tri (u + 6 + 2) (fam (u + 4)) := rfl
  have hD : sumTo (fun g => lB g (fam (u + 4)) + lA g (fam (u + 4))) (u + 6 + 3) =
      sumTo (fun g => lB g (fam (u + 4)) + lA g (fam (u + 4))) (u + 6) +
        (lB (u + 6) (fam (u + 4)) + lA (u + 6) (fam (u + 4))) +
        (lB (u + 6 + 1) (fam (u + 4)) + lA (u + 6 + 1) (fam (u + 4))) +
        (lB (u + 6 + 2) (fam (u + 4)) + lA (u + 6 + 2) (fam (u + 4))) := rfl
  omega

lemma fam_balance : ∀ u : ℕ,
    sumTo (fun g => tri g (fam (u + 4))) (u + 9) =
      sumTo (fun g => lB g (fam (u + 4)) + lA g (fam (u + 4))) (u + 9) + 1 := by
  intro u
  induction u with
  | zero => decide
  | succ u ih => exact fam_balance_step u ih

lemma fam_top : ∀ (t : ℕ) (σ : Option ℕ × ℕ), scn (t + 5) σ (fam t) = scn 5 σ (fam 0) := by
  intro t
  induction t with
  | zero =>
    intro σ
    rfl
  | succ t ih =>
    intro σ
    have h := fam_high t (t + 5) (by omega) σ
    rw [show t + 1 + 5 = t + 5 + 1 from by omega, h, ih σ]

lemma fam_lR (t : ℕ) : lR (t + 6) (fam t) = 0 := by
  have hV := validN_bounds (t + 6) _ _ ((complete_iff (t + 6) (fam t)).mp (fam_complete t)).1
  have hnc : ∀ u ∈ fam t, ¬ (u.startSlot ≤ t + 5 ∧ t + 5 + 1 < u.startSlot + u.width) := by
    intro u hu
    have hu' := hV u hu
    omega
  have hs := scn_no_closer (t + 5) (fam t) hnc (some 0, 0)
  have h5 : scn 5 (some 0, 0) (fam 0) = (some 1, 0) := by decide
  rw [fam_top t (some 0, 0), h5] at hs
  have hs1 : some 1 = some (0 + (fam t).countP
      (fun c => decide (c.startSlot = t + 5 + 1 ∨ c.startSlot + c.width = t + 5 + 1))) :=
    congrArg Prod.fst hs
  have hcnt1 := Option.some.inj hs1
  have hcongr : (fam t).countP (fun v => decide (v.startSlot + v.width = t + 6)) =
      (fam t).countP
        (fun c => decide (c.startSlot = t + 5 + 1 ∨ c.startSlot + c.width = t + 5 + 1)) := by
    apply List.countP_congr
    intro v hv
    have hv' := hV v hv
    show (decide (v.startSlot + v.width = t + 6) = true) ↔
      (decide (v.startSlot = t + 5 + 1 ∨ v.startSlot + v.width = t + 5 + 1) = true)
    rw [decide_eq_true_iff, decide_eq_true_iff]
    omega
  unfold lR
  rw [if_pos (by rw [hcongr]; omega)]

lemma fam_cert (t : ℕ) : Cert (t + 6) (fam t) := by
  by_cases ht : t < 4
  · interval_cases t <;> (unfold Cert; decide)
  · obtain ⟨u, rfl⟩ : ∃ u, t = u + 4 := ⟨t - 4, by omega⟩
    unfold Cert
    have hbal := fam_balance u
    have hL : lL (fam (u + 4)) ≤ 1 := by
      unfold lL
      split_ifs <;> omega
    have hR := fam_lR (u + 4)
    rw [show u + 4 + 6 - 1 = u + 9 from by omega]
    omega

/-! ### Section 11: the perturbation principle -/

lemma local_word (m : ℕ) (hm : 5 ≤ m) :
    ∃ V : List Crossing, Complete m V ∧ 2 ≤ V.length ∧ Cert m V := by
  by_cases h5 : m = 5
  · subst h5
    exact ⟨pent, pent_complete, by decide, pent_cert⟩
  · obtain ⟨t, rfl⟩ : ∃ t, m = t + 6 := ⟨m - 6, by omega⟩
    refine ⟨fam t, fam_complete t, ?_, fam_cert t⟩
    have e : fam t = (p0 ++ zig (t + 1)) ++ [⟨0, t + 4⟩, ⟨t + 3, 2⟩] := rfl
    rw [e, List.length_append]
    simp only [List.length_cons, List.length_nil]
    omega

theorem h1_main : H1 := by
  unfold H1
  intro n word _ _ hC hex
  obtain ⟨j, hj⟩ := hex
  obtain ⟨pre, c, post, rfl, hcw⟩ : ∃ (pre : List Crossing) (c : Crossing)
      (post : List Crossing), word = pre ++ [c] ++ post ∧ 5 ≤ c.width :=
    ⟨word.take j.val, word.get j, word.drop (j.val + 1), by simp, hj⟩
  have hbounds := validN_bounds n _ _ ((complete_iff n _).mp hC).1 c (by simp)
  obtain ⟨V, hVC, hVlen, hVcert⟩ := local_word c.width hcw
  have hVb := validN_bounds c.width _ _ ((complete_iff c.width V).mp hVC).1
  refine ⟨pre ++ V.map (shf c.startSlot) ++ post,
    replace_complete n c.startSlot c.width pre post V hC hVC, ?_, ?_⟩
  · simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
    omega
  · rw [triangleCount_eq, triangleCount_eq]
    exact replace_tri n c.startSlot c.width pre post V (by omega) hbounds.2 hVb hVcert

end PerturbH1

theorem OMA.solution : OMA.R_arxiv_2611_03096_R1.H1 :=
  PerturbH1.h1_main
