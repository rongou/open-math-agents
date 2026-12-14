/-
SPDX-License-Identifier: Apache-2.0
Formal statement by julianibarz (upstream commit 66e067fb82d45c2758020790e16c75cfd053c50d).
Proof from @xor2k (PR #249101, commit 5d9c3dfdf1be3f35e5421c5eb42db278cc447dcb).
Source: https://github.com/lefttosolve2/open-math-agents/blob/5d9c3dfdf1be3f35e5421c5eb42db278cc447dcb/proofs/oeis-a182838.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_oeis_a182838

open OMA.S_oeis_a182838

namespace A182838Proof

def q0 (e : Edge) : Prop :=
  e.2.2 = e.1.2 + 1 ∧
  (e.1.2 % 2 = 0 ∧ e.2.1 = e.1.1 ∨
   e.1.2 % 2 = 1 ∧ (e.2.1 = e.1.1 - 1 ∨ e.2.1 = e.1.1 + 1))

def q1 (p : Point) (e : Edge) : Prop := e.1 = p ∨ e.2 = p

set_option maxHeartbeats 0 in
lemma q2 (p : Point) (e : Edge) :
    e ∈ incidentEdges p ↔ q0 e ∧ q1 p e := by
  obtain ⟨x,y⟩ := p
  obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := e
  by_cases h : y % 2 = 0
  · have h₁ : y < y + 1 := by omega
    have h₂ : ¬ y < y - 1 := by omega
    simp [incidentEdges, orderedEdge, h, h₁, h₂, q0, q1, Prod.mk.injEq]
    omega
  · have h₁ : ¬ y < y + -1 := by omega
    simp [incidentEdges, orderedEdge, h, h₁, q0, q1, Prod.mk.injEq]
    omega

lemma q3 (allow : Edge → Bool) (s : Finset Edge) (e : Edge) :
    e ∈ grow allow s ↔ e ∈ s ∨ allow e = true ∧
      ∃ p, e ∈ incidentEdges p ∧ (incidentEdges p ∩ s).card = 1 := by
  classical
  simp only [grow, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter]
  constructor
  · rintro (he | ⟨p, ⟨_, hp⟩, hi, ha⟩)
    · exact Or.inl he
    · exact Or.inr ⟨ha, p, hi, hp⟩
  · rintro (he | ⟨ha,p,hi,hp⟩)
    · exact Or.inl he
    · obtain ⟨f,hf⟩ := Finset.card_pos.mp (by omega : 0 < (incidentEdges p ∩ s).card)
      obtain ⟨hfi,hfs⟩ := Finset.mem_inter.mp hf
      have hh := (q2 p f).mp hfi
      exact Or.inr ⟨p, ⟨⟨f,hfs, by rcases hh.2 with he | he <;> simp [← he]⟩,hp⟩,hi,ha⟩

abbrev q4 (n : ℕ) := toothpicks (fun _ => true) ((0,0),(0,1)) (n+1)
abbrev q5 (n : ℕ) := toothpicks inQuadrant ((0,1),(1,2)) n

def q6 (e : Edge) : Edge := ((-e.1.1,e.1.2),(-e.2.1,e.2.2))
def q7 (e : Edge) : Edge := ((e.2.1,1-e.2.2),(e.1.1,1-e.1.2))
def q8 (p : Point) : Point := (-p.1,p.2)
def q9 (p : Point) : Point := (p.1,1-p.2)

@[simp] lemma rx_rx (e : Edge) : q6 (q6 e) = e := by
  rcases e with ⟨⟨a,b⟩,⟨c,d⟩⟩
  simp [q6]

@[simp] lemma ry_ry (e : Edge) : q7 (q7 e) = e := by
  rcases e with ⟨⟨a,b⟩,⟨c,d⟩⟩
  simp [q7]

lemma q10 (p : Point) (e : Edge) :
    q6 e ∈ incidentEdges (q8 p) ↔ e ∈ incidentEdges p := by
  obtain ⟨x,y⟩ := p
  obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := e
  simp [q2, q6, q8, q0, q1, Prod.mk.injEq]
  omega

lemma q11 (p : Point) (e : Edge) :
    q7 e ∈ incidentEdges (q9 p) ↔ e ∈ incidentEdges p := by
  obtain ⟨x,y⟩ := p
  obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := e
  simp [q2, q7, q9, q0, q1, Prod.mk.injEq]
  omega

lemma q12 (r : Edge → Edge) (q : Point → Point)
    (inv : ∀ e, r (r e) = e)
    (inc : ∀ p e, r e ∈ incidentEdges (q p) ↔ e ∈ incidentEdges p)
    (s : Finset Edge) (hs : ∀ e, r e ∈ s ↔ e ∈ s) (p : Point) :
    (incidentEdges (q p) ∩ s).card = (incidentEdges p ∩ s).card := by
  have hr : Function.Injective r := fun a b h => by rw [← inv a, ← inv b, h]
  rw [← Finset.card_map ⟨r, hr⟩]
  congr 1
  ext e
  have hm (a : Edge) : r a ∈ (incidentEdges (q p) ∩ s).map ⟨r,hr⟩ ↔
      a ∈ incidentEdges (q p) ∩ s := by
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, hr.eq_iff,
      exists_eq_right]
  simpa only [inv, Finset.mem_inter, inc, hs] using hm (r e)

lemma q13 (r : Edge → Edge) (q : Point → Point)
    (inv : ∀ e, r (r e) = e)
    (inc : ∀ p e, r e ∈ incidentEdges (q p) ↔ e ∈ incidentEdges p)
    (s : Finset Edge) (hs : ∀ e, r e ∈ s ↔ e ∈ s) (e : Edge) :
    r e ∈ grow (fun _ => true) s ↔ e ∈ grow (fun _ => true) s := by
  have step (e : Edge) : e ∈ grow (fun _ => true) s → r e ∈ grow (fun _ => true) s := by
    simp only [q3, true_and]
    rintro (he | ⟨p,hi,hp⟩)
    · exact Or.inl ((hs e).mpr he)
    · exact Or.inr ⟨q p,(inc p e).mpr hi,(q12 r q inv inc s hs p).trans hp⟩
  exact ⟨fun h => inv e ▸ step (r e) h, step e⟩

lemma q14 (n : ℕ) (e : Edge) : q6 e ∈ q4 n ↔ e ∈ q4 n := by
  induction n generalizing e with
  | zero =>
    simp only [q4, toothpicks, Finset.mem_singleton]
    exact ⟨fun h => by rw [← rx_rx e, h]; rfl, fun h => by subst e; rfl⟩
  | succ n ih =>
    exact q13 q6 q8 rx_rx q10 _ ih e

lemma q15 (n : ℕ) (e : Edge) : q7 e ∈ q4 n ↔ e ∈ q4 n := by
  induction n generalizing e with
  | zero =>
    simp only [q4, toothpicks, Finset.mem_singleton]
    exact ⟨fun h => by rw [← ry_ry e, h]; rfl, fun h => by subst e; rfl⟩
  | succ n ih =>
    exact q13 q7 q9 ry_ry q11 _ ih e

lemma q16 {n : ℕ} {e : Edge} (he : e ∈ q4 n) : q0 e := by
  induction n with
  | zero =>
    simp [q4, toothpicks] at he
    subst e
    norm_num [q0]
  | succ n ih =>
    change e ∈ grow (fun _ => true) (q4 n) at he
    rcases (q3 ..).mp he with he | ⟨_,p,hp,_⟩
    · exact ih he
    · exact ((q2 p e).mp hp).1

lemma q17 (l c r : Bool) :
    rule133 l c r = ((!l && !r) || (l && c && r)) := by
  cases l <;> cases c <;> cases r <;> decide

lemma q18 (n : ℕ) (i : ℤ) (h : i < -(n : ℤ) ∨ (n : ℤ) < i) :
    cell133 n i = decide (n ≠ 0) := by
  induction n generalizing i with
  | zero =>
    have : i ≠ 0 := by omega
    simp [cell133, this]
  | succ n ih =>
    rw [cell133, ih (i-1) (by omega), ih i (by omega), ih (i+1) (by omega)]
    cases n with
    | zero => rfl
    | succ n => simp [q17]

def q19 (n : ℕ) (i : ℤ) : Prop :=
  i < -(n : ℤ) ∨ (n : ℤ) < i ∨
    (i % 2 = 0 ∧ -(n : ℤ) + 2 ≤ i ∧ i ≤ (n : ℤ) - 2)

instance (n : ℕ) (i : ℤ) : Decidable (q19 n i) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ (_ ∧ _ ∧ _)))

set_option maxHeartbeats 0 in
lemma q20 (n : ℕ) (i : ℤ) : cell133 (n+2) i = decide (q19 (n+2) i) := by
  induction n generalizing i with
  | zero =>
    by_cases h : i < -2 ∨ 2 < i
    · rw [q18 _ _ (by omega)]
      have hp : q19 (0+2) i := by unfold q19; omega
      simp [hp]
    · have lo : -2 ≤ i := by omega
      have hi : i ≤ 2 := by omega
      interval_cases i <;> decide
  | succ n ih =>
    change rule133 (cell133 (n+2) (i-1)) (cell133 (n+2) i)
      (cell133 (n+2) (i+1)) = _
    rw [ih, ih, ih, q17]
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
    unfold q19
    omega

def q21 : Edge := ((0,0),(0,1))

lemma q22 (n : ℕ) : q4 n ⊆ q4 (n+1) :=
  fun _ h => (q3 ..).mpr (Or.inl h)

lemma q23 (n : ℕ) : q21 ∈ q4 n := by
  induction n with
  | zero => simp [q21, q4, toothpicks]
  | succ n ih => exact q22 n ih

lemma q24 (e : Edge) : inQuadrant e = true ↔
    0 ≤ e.1.1 ∧ 0 ≤ e.1.2 ∧ 0 ≤ e.2.1 ∧ 0 ≤ e.2.2 ∧
    (e.1.1 ≠ 0 ∨ e.2.1 ≠ 0) := by
  simp [inQuadrant]

lemma q25 {n : ℕ} {e : Edge} (he : e ∈ q4 n)
    (hx : e.1.1 = 0) (hy : e.2.1 = 0) : e = q21 := by
  induction n with
  | zero => simpa [q4, toothpicks, q21] using he
  | succ n ih =>
    change e ∈ grow (fun _ => true) (q4 n) at he
    rcases (q3 ..).mp he with he | ⟨_,p,hp,hc⟩
    · exact ih he
    by_cases hm : e ∈ q4 n
    · exact ih hm
    obtain ⟨f,hf⟩ := Finset.card_pos.mp (by omega : 0 < (incidentEdges p ∩ q4 n).card)
    have hfx : q6 f = f := by
      have hpx : q8 p = p := by
        rcases ((q2 p e).mp hp).2 with h | h
        · rw [← h]
          rcases e with ⟨⟨a,b⟩,⟨c,d⟩⟩
          simp_all [q8]
        · rw [← h]
          rcases e with ⟨⟨a,b⟩,⟨c,d⟩⟩
          simp_all [q8]
      have hrf : q6 f ∈ incidentEdges p ∩ q4 n := by
        rw [← hpx]
        simpa only [Finset.mem_inter, q10, q14] using hf
      exact (Finset.card_le_one.mp (by omega : (incidentEdges p ∩ q4 n).card ≤ 1)) _ hrf _ hf
    have ha : f.1.1 = 0 := by
      have h := congrArg (fun z : Edge => z.1.1) hfx
      change -f.1.1 = f.1.1 at h
      omega
    have hb : f.2.1 = 0 := by
      have h := congrArg (fun z : Edge => z.2.1) hfx
      change -f.2.1 = f.2.1 at h
      omega
    have hv := ((q2 p e).mp hp)
    have hw := ((q2 p f).mp (Finset.mem_inter.mp hf).1)
    have : e = f := by
      obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := e
      obtain ⟨⟨j,k⟩,⟨l,m⟩⟩ := f
      obtain ⟨x,y⟩ := p
      simp only [q0, q1, Prod.mk.injEq] at hv hw
      simp only at hx hy ha hb
      simp only [Prod.mk.injEq]
      omega
    exact (hm (this ▸ (Finset.mem_inter.mp hf).2)).elim

lemma q26 {p : Point} {e : Edge} (hp : e ∈ incidentEdges p)
    (hx : 0 < p.1) (hy : 0 < p.2) : inQuadrant e = true := by
  obtain ⟨x,y⟩ := p
  obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := e
  rw [q2] at hp
  rw [q24]
  simp only [q0, q1, Prod.mk.injEq] at hp
  dsimp at hx hy ⊢
  omega

lemma q27 {p : Point} {e f : Edge}
    (he : e ∈ incidentEdges p) (hf : f ∈ incidentEdges p)
    (ha : inQuadrant e = true) (hb : inQuadrant f = true)
    (hp : p.1 = 0 ∨ p.2 = 0) : e = f := by
  obtain ⟨x,y⟩ := p
  obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := e
  obtain ⟨⟨j,k⟩,⟨l,m⟩⟩ := f
  simp only [q2, q0, q1, Prod.mk.injEq] at he hf
  simp only [q24] at ha hb
  dsimp at ha hb hp
  simp only [Prod.mk.injEq]
  omega

lemma q28 {p : Point} {e : Edge} (he : e ∈ incidentEdges p)
    (ha : inQuadrant e = true) : 0 ≤ p.1 ∧ 0 ≤ p.2 := by
  rcases ((q2 p e).mp he).2 with h | h <;> rw [← h] <;>
    exact ⟨by have := (q24 e).mp ha; tauto, by have := (q24 e).mp ha; tauto⟩

lemma q29 {n : ℕ} (hn : 1 ≤ n) {p : Point} {e : Edge}
    (he : e ∈ incidentEdges p) (ha : inQuadrant e = true) (hx : p.1 = 0)
    (hc : (incidentEdges p ∩ q4 n).card = 1) : e ∈ q4 n := by
  have hpx : q8 p = p := by rcases p with ⟨x,y⟩; simp_all [q8]
  obtain ⟨f,hf⟩ := Finset.card_pos.mp (by omega : 0 < (incidentEdges p ∩ q4 n).card)
  have hrf : q6 f ∈ incidentEdges p ∩ q4 n := by
    rw [← hpx]
    simpa only [Finset.mem_inter, q10, q14] using hf
  have hfix := (Finset.card_le_one.mp (by omega : (incidentEdges p ∩ q4 n).card ≤ 1)) _ hrf _ hf
  have h₁ := congrArg (fun z : Edge => z.1.1) hfix
  have h₂ := congrArg (fun z : Edge => z.2.1) hfix
  change -f.1.1 = f.1.1 at h₁
  change -f.2.1 = f.2.1 at h₂
  have hseed := q25 (Finset.mem_inter.mp hf).2 (by omega : f.1.1 = 0) (by omega : f.2.1 = 0)
  have hp := ((q2 p f).mp (Finset.mem_inter.mp hf).1).2
  rw [hseed] at hp
  rcases hp with hp | hp
  · have hh := q28 he ha
    obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := e
    rw [← hp] at he
    simp only [q2, q0, q1, q21, Prod.mk.injEq] at he
    have ha := (q24 _).mp ha
    dsimp at ha
    omega
  · have hg : ((0,1),(1,2)) ∈ q4 1 := by decide
    have hle : q4 1 ⊆ q4 n := (monotone_nat_of_le_succ q22) hn
    have hi : ((0,1),(1,2)) ∈ incidentEdges p := by rw [← hp]; decide
    have heq := q27 he hi ha (by decide) (Or.inl hx)
    exact heq ▸ hle hg

lemma q30 {p : Point} {e : Edge}
    (he : e ∈ incidentEdges p) (ha : inQuadrant e = true) (hy : p.2 = 0) :
    q7 e = e := by
  obtain ⟨x,y⟩ := p
  obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := e
  simp only [q2, q0, q1, Prod.mk.injEq] at he
  simp only [q24] at ha
  dsimp at ha hy
  simp only [q7, Prod.mk.injEq]
  omega

set_option maxHeartbeats 0 in
lemma q31 (n : ℕ) (e : Edge) :
    e ∈ q5 n ↔ e ∈ q4 n ∧ inQuadrant e = true := by
  induction n generalizing e with
  | zero =>
    simp [q5, q4, toothpicks]
    intro h
    subst e
    decide
  | succ n ih =>
    cases n with
    | zero =>
      have hh : (q4 1).filter (fun f => inQuadrant f = true) = q5 1 := by decide
      rw [← hh, Finset.mem_filter]
    | succ n =>
      change e ∈ grow inQuadrant (q5 (n+1)) ↔
        e ∈ grow (fun _ => true) (q4 (n+1)) ∧ inQuadrant e = true
      have counts (p : Point) (hx : 0 < p.1) (hy : 0 < p.2) :
          incidentEdges p ∩ q5 (n+1) = incidentEdges p ∩ q4 (n+1) := by
        ext f
        simp only [Finset.mem_inter, ih]
        exact ⟨fun h => ⟨h.1,h.2.1⟩, fun h => ⟨h.1,h.2,q26 h.1 hx hy⟩⟩
      rw [q3, q3]
      constructor
      · rintro (he | ⟨ha,p,he,hc⟩)
        · exact ⟨Or.inl ((ih e).mp he).1, ((ih e).mp he).2⟩
        · obtain ⟨f,hf⟩ := Finset.card_pos.mp (by omega : 0 < (incidentEdges p ∩ q5 (n+1)).card)
          obtain ⟨hfi,hfq⟩ := Finset.mem_inter.mp hf
          obtain ⟨hx,hy⟩ := q28 he ha
          by_cases h : 0 < p.1 ∧ 0 < p.2
          · rw [counts p h.1 h.2] at hc
            exact ⟨Or.inr ⟨rfl,p,he,hc⟩,ha⟩
          · have hp : p.1 = 0 ∨ p.2 = 0 := by omega
            have hh := q27 he hfi ha ((ih f).mp hfq).2 hp
            exact ⟨Or.inl (hh ▸ ((ih f).mp hfq).1),ha⟩
      · rintro ⟨he,ha⟩
        rcases he with he | ⟨_,p,he,hc⟩
        · exact Or.inl ((ih e).mpr ⟨he,ha⟩)
        obtain ⟨hx,hy⟩ := q28 he ha
        by_cases hxp : p.1 = 0
        · exact Or.inl ((ih e).mpr ⟨q29 (by omega) he ha hxp hc,ha⟩)
        by_cases hyp : p.2 = 0
        · have hi := (q11 p e).mpr he
          rw [q30 he ha hyp] at hi
          have hh := q12 q7 q9 ry_ry q11 (q4 (n+1)) (q15 _) p
          rw [← counts (q9 p) (by simpa [q9] using (show 0 < p.1 by omega))
            (by simp [q9, hyp])] at hh
          exact Or.inr ⟨ha,q9 p,hi,hh.trans hc⟩
        · exact Or.inr ⟨ha,p,he,(congrArg Finset.card (counts p (by omega) (by omega))).trans hc⟩

lemma q32 {n : ℕ} {e : Edge} (he : e ∈ q4 n) :
    -(n : ℤ) ≤ e.1.1 ∧ e.1.1 ≤ n ∧ -(n : ℤ) ≤ e.2.1 ∧ e.2.1 ≤ n := by
  induction n generalizing e with
  | zero =>
    simp [q4, toothpicks] at he
    subst e
    norm_num
  | succ n ih =>
    change e ∈ grow (fun _ => true) (q4 n) at he
    rcases (q3 ..).mp he with he | ⟨_,p,hp,hc⟩
    · have h := ih he
      omega
    · obtain ⟨f,hf⟩ := Finset.card_pos.mp (by omega : 0 < (incidentEdges p ∩ q4 n).card)
      have h := ih (Finset.mem_inter.mp hf).2
      have ha := ((q2 p f).mp (Finset.mem_inter.mp hf).1).2
      have hb := (q2 p e).mp hp
      dsimp [q0] at hb
      rcases ha with ha | ha <;> rcases hb.2 with hb' | hb' <;>
        have hh := congrArg Prod.fst (ha.trans hb'.symm) <;> omega

lemma q33 {n : ℕ} {e : Edge} (he : e ∈ q4 (n+1)) (h : e.1.1 = e.2.1) :
    -(n : ℤ) ≤ e.1.1 ∧ e.1.1 ≤ n := by
  change e ∈ grow (fun _ => true) (q4 n) at he
  rcases (q3 ..).mp he with he | ⟨_,p,hp,hc⟩
  · exact ⟨(q32 he).1,(q32 he).2.1⟩
  obtain ⟨f,hf⟩ := Finset.card_pos.mp (by omega : 0 < (incidentEdges p ∩ q4 n).card)
  have hb := q32 (Finset.mem_inter.mp hf).2
  have ha := ((q2 p f).mp (Finset.mem_inter.mp hf).1).2
  have hp := ((q2 p e).mp hp).2
  rcases ha with ha | ha <;> rcases hp with hp | hp <;>
    have hh := congrArg Prod.fst (ha.trans hp.symm) <;> omega

def q34 (p : Point) : Prop := p.1 % 2 = (p.2 / 2) % 2

lemma q35 {e : Edge} (he : q0 e) : q34 e.1 ↔ q34 e.2 := by
  unfold q0 at he
  unfold q34
  omega

lemma q36 {n : ℕ} {e : Edge} (he : e ∈ q4 n) : q34 e.1 ∧ q34 e.2 := by
  induction n generalizing e with
  | zero =>
    simp [q4, toothpicks] at he
    subst e
    norm_num [q34]
  | succ n ih =>
    change e ∈ grow (fun _ => true) (q4 n) at he
    rcases (q3 ..).mp he with he | ⟨_,p,hp,hc⟩
    · exact ih he
    obtain ⟨f,hf⟩ := Finset.card_pos.mp (by omega : 0 < (incidentEdges p ∩ q4 n).card)
    have hpf := ((q2 p f).mp (Finset.mem_inter.mp hf).1).2
    have hff := ih (Finset.mem_inter.mp hf).2
    have hpar : q34 p := by rcases hpf with h | h <;> rw [← h] <;> tauto
    obtain ⟨hv, hpe⟩ := (q2 p e).mp hp
    have hh := q35 hv
    rcases hpe with h | h
    · have hp' := h ▸ hpar
      exact ⟨hp',hh.mp hp'⟩
    · have hp' := h ▸ hpar
      exact ⟨hh.mpr hp',hp'⟩

def q37 (k : ℕ) : Point := (k, 1 + (k : ℤ) % 2)
def q38 (k : ℕ) : Edge := orderedEdge (q37 k) (q37 (k+1))
def q39 (x : ℤ) : Edge := ((x,0),(x,1))

lemma q40 (k : ℕ) :
    q38 k ∈ incidentEdges (q37 k) ∧ q38 k ∈ incidentEdges (q37 (k+1)) := by
  have hshift : ((k : ℤ)+1)%2 = 1-(k : ℤ)%2 := by omega
  by_cases hk : (k : ℤ)%2 = 0
  · simp [q2, q38, orderedEdge, q37, hshift, hk, q0, q1]
  · have hk' : (k : ℤ)%2 = 1 := by omega
    simp [q2, q38, orderedEdge, q37, hshift, hk', q0, q1]

lemma q41 {k : ℕ} (p : Point) (hp : p.1 = (k+1 : ℕ))
    {e f : Edge} (he : e ∈ incidentEdges p ∩ q4 (k+1))
    (hf : f ∈ incidentEdges p ∩ q4 (k+1)) : e = f := by
  obtain ⟨hei,hem⟩ := Finset.mem_inter.mp he
  obtain ⟨hfi,hfm⟩ := Finset.mem_inter.mp hf
  have heB := q32 hem
  have hfB := q32 hfm
  have heV := q33 hem
  have hfV := q33 hfm
  obtain ⟨x,y⟩ := p
  obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := e
  obtain ⟨⟨j,l⟩,⟨m,r⟩⟩ := f
  simp only [q2, q0, q1, Prod.mk.injEq] at hei hfi
  dsimp at hp heB hfB heV hfV
  simp only [Prod.mk.injEq]
  omega

lemma q42 {k : ℕ} (p : Point) (hp : p.1 = (k+1 : ℕ))
    {e : Edge} (he : e ∈ incidentEdges p ∩ q4 (k+1)) :
    (incidentEdges p ∩ q4 (k+1)).card = 1 := by
  have h₁ := Finset.card_pos.mpr ⟨e,he⟩
  have h₂ := Finset.card_le_one.mpr (fun _ ha _ hb => q41 p hp ha hb)
  omega

lemma q43 (k : ℕ) : q38 k ∈ q4 (k+1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    apply (q3 ..).mpr
    exact Or.inr ⟨rfl,q37 (k+1),(q40 (k+1)).1,
      q42 _ rfl (Finset.mem_inter.mpr ⟨(q40 k).2,ih⟩)⟩

lemma q44 (k : ℕ) (hk : (k : ℤ) % 2 = 0) : q39 k ∈ q4 (k+1) := by
  cases k with
  | zero => exact q23 1
  | succ k =>
    have hi : q39 (k+1 : ℕ) ∈ incidentEdges (q37 (k+1)) := by
      rw [q2]
      have h : ((k : ℤ)+1)%2 = 0 := by exact_mod_cast hk
      simp [q39, q37, h, q0, q1]
    apply (q3 ..).mpr
    exact Or.inr ⟨rfl,q37 (k+1),hi,
      q42 _ rfl (Finset.mem_inter.mpr ⟨(q40 k).2,q43 k⟩)⟩

lemma q45 (n : ℕ) (x : ℤ) :
    q39 x ∈ q4 n ↔ x = 0 ∨ (x % 2 = 0 ∧ -(n : ℤ) < x ∧ x < n) := by
  constructor
  · intro hm
    cases n with
    | zero =>
      left
      simpa [q39, q4, toothpicks] using hm
    | succ n =>
      have h := q33 hm rfl
      have h' := (q36 hm).1
      change x % 2 = 0 at h'
      right
      change -(n : ℤ) ≤ x ∧ x ≤ n at h
      omega
  · rintro (rfl | ⟨he,h₁,h₂⟩)
    · exact q23 n
    · have pos (k : ℕ) (hk : (k : ℤ) % 2 = 0) (hn : (k : ℤ) < n) :
          q39 k ∈ q4 n :=
        (monotone_nat_of_le_succ q22) (show k+1 ≤ n by omega) (q44 k hk)
      by_cases hx : 0 ≤ x
      · have hk : (x.toNat : ℤ) = x := Int.toNat_of_nonneg hx
        simpa [hk] using pos x.toNat (by omega) (by omega)
      · have hk : ((-x).toNat : ℤ) = -x := Int.toNat_of_nonneg (by omega)
        have h := pos (-x).toNat (by omega) (by omega)
        rw [hk] at h
        exact (q14 n (q39 x)).mp h

def q46 (n : ℕ) := (q4 n).filter (fun e => 0 < e.1.2)
def q47 (n : ℕ) := (q4 n).filter (fun e => e.1.2 < 0)
def q48 (n : ℕ) := (q4 n).filter (fun e => e.1.2 = 0)
def q49 (n : ℕ) := (q46 n).filter (fun e => 0 < e.1.1 + e.2.1)
def q50 (n : ℕ) := (q46 n).filter (fun e => e.1.1 + e.2.1 < 0)
def q51 (n : ℕ) := (q48 n).filter (fun e => 0 < e.1.1)
def q52 (n : ℕ) := (q48 n).filter (fun e => e.1.1 < 0)

lemma q53 (s t u : Finset Edge)
    (h : ∀ e, e ∈ s ↔ e ∈ t ∨ e ∈ u) (hd : ∀ e ∈ t, e ∉ u) :
    s.card = t.card + u.card := by
  have he : s = t ∪ u := by ext e; simpa only [Finset.mem_union] using h e
  rw [he, Finset.card_union_of_disjoint (Finset.disjoint_left.mpr hd)]

lemma q54 (r : Edge → Edge) (inv : ∀ e, r (r e) = e)
    (s t : Finset Edge) (h : ∀ e, r e ∈ s ↔ e ∈ t) : s.card = t.card := by
  have hr : Function.Injective r := fun a b hab => by rw [← inv a, ← inv b, hab]
  rw [← Finset.card_map ⟨r, hr⟩]
  congr 1
  ext e
  have hm (a : Edge) : r a ∈ s.map ⟨r,hr⟩ ↔ a ∈ s := by
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, hr.eq_iff, exists_eq_right]
  simpa only [inv, h] using hm (r e)

lemma q55 (n : ℕ) : (q47 n).card = (q46 n).card := by
  apply q54 q7 ry_ry
  intro e
  simp only [q46, q47, Finset.mem_filter, q15]
  change (e ∈ q4 n ∧ 1-e.2.2 < 0) ↔ _
  constructor
  · rintro ⟨he,h⟩
    have hv := (q16 he).1
    exact ⟨he,by omega⟩
  · rintro ⟨he,h⟩
    have hv := (q16 he).1
    exact ⟨he,by omega⟩

lemma q56 (n : ℕ) : (q46 n).card = 2 * (q49 n).card := by
  have hs : (q50 n).card = (q49 n).card := by
    apply q54 q6 rx_rx
    intro e
    simp only [q50, q49, q46, Finset.mem_filter, q14]
    change (_ ∧ -e.1.1 + -e.2.1 < 0) ↔ (_ ∧ 0 < e.1.1 + e.2.1)
    rw [show -e.1.1 + -e.2.1 < 0 ↔ 0 < e.1.1 + e.2.1 by omega]
    rfl
  have h := q53 (q46 n) (q49 n) (q50 n)
  rw [h, hs]
  · omega
  · intro e
    simp only [q46, q49, q50, Finset.mem_filter]
    constructor
    · rintro ⟨hm,ht⟩
      have hv := q16 hm
      by_cases hz : e.1.1 = 0 ∧ e.2.1 = 0
      · have hh := q25 hm hz.1 hz.2
        simp [hh, q21] at ht
      · have hh : e.1.1 + e.2.1 ≠ 0 := by unfold q0 at hv; omega
        rcases lt_or_gt_of_ne hh with h | h
        · exact Or.inr ⟨⟨hm,ht⟩,h⟩
        · exact Or.inl ⟨⟨hm,ht⟩,h⟩
    · tauto
  · intro e
    simp only [q46, q49, q50, Finset.mem_filter]
    omega

lemma q57 (n : ℕ) : (q48 n).card = 2 * (q51 n).card + 1 := by
  have hs : (q52 n).card = (q51 n).card := by
    apply q54 q6 rx_rx
    intro e
    simp only [q52, q51, q48, Finset.mem_filter, q14]
    change (_ ∧ -e.1.1 < 0) ↔ (_ ∧ 0 < e.1.1)
    rw [neg_lt_zero]
    rfl
  have h₁ : ((q51 n) ∪ (q52 n)).card = (q51 n).card + (q52 n).card := by
    apply Finset.card_union_of_disjoint
    apply Finset.disjoint_left.mpr
    intro e
    simp only [q52, q51, Finset.mem_filter]
    omega
  have h₂ : (q48 n).card = ((q51 n) ∪ (q52 n)).card + ({q21} : Finset Edge).card := by
    apply q53
    · intro e
      simp only [q51, q52, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · intro he
        have h := (Finset.mem_filter.mp he)
        have hv := q16 h.1
        by_cases hx : e.1.1 = 0
        · right
          unfold q0 at hv
          exact q25 h.1 hx (by omega)
        · rcases lt_or_gt_of_ne hx with hh | hh
          · exact Or.inl (Or.inr ⟨he,hh⟩)
          · exact Or.inl (Or.inl ⟨he,hh⟩)
      · rintro ((⟨he,_⟩ | ⟨he,_⟩) | rfl)
        · exact he
        · exact he
        · exact Finset.mem_filter.mpr ⟨q23 n,rfl⟩
    · intro e
      simp only [q51, q52, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton]
      rintro (⟨_,h⟩ | ⟨_,h⟩) he <;> simp [he, q21] at h
  rw [h₂, h₁, hs, Finset.card_singleton]
  omega

lemma q58 (n : ℕ) : (q4 n).card = 2 * (q46 n).card + (q48 n).card := by
  have hu : (q46 n ∪ q47 n).card = (q46 n).card + (q47 n).card := by
    apply Finset.card_union_of_disjoint
    apply Finset.disjoint_left.mpr
    intro e
    simp only [q46, q47, Finset.mem_filter]
    omega
  have h := q53 (q4 n) (q46 n ∪ q47 n) (q48 n)
  rw [h, hu, q55]
  · omega
  · intro e
    simp only [q46, q47, q48, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro he
      rcases lt_trichotomy e.1.2 0 with hh | hh | hh
      · exact Or.inl (Or.inr ⟨he,hh⟩)
      · exact Or.inr ⟨he,hh⟩
      · exact Or.inl (Or.inl ⟨he,hh⟩)
    · tauto
  · intro e
    simp only [q46, q47, q48, Finset.mem_union, Finset.mem_filter]
    omega

lemma q59 (n : ℕ) : (q5 n).card = (q49 n).card + (q51 n).card := by
  apply q53
  · intro e
    simp only [q31, q49, q51, q46, q48, Finset.mem_filter, q24]
    by_cases h : e ∈ q4 n
    · have hv := q16 h
      unfold q0 at hv
      simp only [h, true_and]
      omega
    · simp [h]
  · intro e
    simp only [q49, q51, q46, q48, Finset.mem_filter]
    omega

lemma q60 (n : ℕ) (i : ℤ) (lo : -(n+1 : ℤ) ≤ i) (hi : i ≤ n+1) :
    cell133 (n+1) i = true ↔ q39 i ∈ q4 n := by
  rw [q45]
  cases n with
  | zero =>
    have h₁ : -1 ≤ i := by omega
    have h₂ : i ≤ 1 := by omega
    interval_cases i <;> decide
  | succ n =>
    rw [q20]
    have hdec : decide (q19 (n+2) i) = true ↔ q19 (n+2) i :=
      ⟨of_decide_eq_true, decide_eq_true⟩
    rw [hdec]
    unfold q19
    omega

lemma q61 (n : ℕ) (i : ℤ) : q39 i ∈ q48 n ↔ q39 i ∈ q4 n := by
  simp [q48, q39]

lemma q62 (n : ℕ) : a267458 (n+1) = (q48 n).card := by
  classical
  unfold a267458
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  refine Finset.card_bij (fun j _ => q39 ((j : ℤ) - (n+1 : ℕ))) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    rw [q61, ← q60 n _ (by omega) (by omega)]
    exact hj.2
  · intro j hj k hk he
    have h := congrArg (fun e : Edge => e.1.1) he
    dsimp [q39] at h
    omega
  · intro e he
    have ⟨hm,hz⟩ := Finset.mem_filter.mp he
    have hv := q16 hm
    change e.1.2 = 0 at hz
    have heq : q39 e.1.1 = e := by
      have hy : e.2.2 = 1 := by
        have h := hv.1
        omega
      have hx : e.2.1 = e.1.1 := by
        unfold q0 at hv
        omega
      exact Prod.ext (Prod.ext rfl hz.symm) (Prod.ext hx.symm hy.symm)
    have hb := q32 hm
    let j := (e.1.1 + (n+1 : ℕ)).toNat
    have hj : (j : ℤ) = e.1.1 + (n+1 : ℕ) := Int.toNat_of_nonneg (by omega)
    have hcoord : (j : ℤ) - (n+1 : ℕ) = e.1.1 := by omega
    refine ⟨j, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      rw [hcoord, q60 n _ (by omega) (by omega), heq]
      exact hm
    · exact (congrArg q39 hcoord).trans heq

end A182838Proof

open A182838Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a182838.main := by
  intro n
  have h₁ := q58 n
  have h₂ := q56 n
  have h₃ := q57 n
  have h₄ := q59 n
  have h₅ := q62 n
  have h : 4 * a182838 n + 2 = a182840 (n+1) + a267458 (n+1) := by
    change 4 * (q5 n).card + 2 = (q4 n).card + a267458 (n+1)
    omega
  have hq : (4 : ℚ) * (a182838 n : ℚ) + 2 =
      (a182840 (n+1) : ℚ) + (a267458 (n+1) : ℚ) := by exact_mod_cast h
  linarith
