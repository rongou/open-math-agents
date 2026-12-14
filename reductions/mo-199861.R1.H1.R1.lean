import OMAReductions.R_mo_199861_R1

/-!
# A test for trapping on the six-row cylinder using only the cell colors

Credit: @Eloitor

Take the half turn about the midpoint of the initial incoming edge.
A walk is trapped exactly when some nonwhite board is invariant under
this half turn. The two remaining tests concern single colorings, with no
conditions on the position, heading or time.

* Reversing time and applying the half turn fixes the seed. On a trapped
  orbit, reversibility gives a least period and the board at half that
  period is symmetric.
* On any symmetric board, counting the black cells on each side recovers
  the starting heading. Two signed counts, taken modulo four and modulo
  two, locate the ant on the starting edge and at the origin respectively.
* Thus symmetry at time t gives a return of the full state at time 2t.
  The midpoint of the least period cannot have been all white.

The source question is MathOverflow 199861 by Sébastien Palcoux.
-/

namespace OMA.R_mo_199861_R1_H1_R1

open OMA.S_mo_199861

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/mo-199861.R1.lean#L37-L55 (via LTS Wiki)
private theorem st_succ (n : ℕ) (d : ℤ × ℤ) (t : ℕ) :
    st n d (t + 1) = step (st n d t) := Function.iterate_succ_apply' ..

private theorem state_ext {n : ℕ} {a b : St n}
    (hb : ∀ p, a.black p = b.black p) (hp : a.pos = b.pos) (hd : a.dir = b.dir) : a = b := by
  cases a; cases b
  exact St.mk.injEq .. |>.mpr ⟨funext hb, hp, hd⟩

private theorem turn_mem (b : Bool) {d : ℤ × ℤ} (h : d ∈ ({(1, 0), (0, 1), (-1, 0), (0, -1)} : Set (ℤ × ℤ))) :
    (if b then (-d.2, d.1) else (d.2, -d.1)) ∈ ({(1, 0), (0, 1), (-1, 0), (0, -1)} : Set (ℤ × ℤ)) := by
  rcases h with h | h | h | h <;> change d = _ at h <;> subst d <;> cases b <;> simp

private theorem st_dir_mem (n : ℕ) {d} (hd : d ∈ ({(1, 0), (0, 1), (-1, 0), (0, -1)} : Set (ℤ × ℤ))) (t : ℕ) :
    (st n d t).dir ∈ ({(1, 0), (0, 1), (-1, 0), (0, -1)} : Set (ℤ × ℤ)) := by
  induction t with
  | zero => exact hd
  | succ t ih =>
    rw [st_succ]
    exact turn_mem _ ih

-- Reverse time and rotate the cylinder by a half turn. The two reversals
-- of the heading cancel. We parametrize the center by twice its coordinates.
private theorem mirror {n : ℕ} (c : ZMod n × ZMod 6) (k : ℕ) (s : St n) :
    let rev : St n → St n := fun u =>
      ⟨fun q => u.black (c - q), c - u.pos + ((u.dir.1 : ZMod n), (u.dir.2 : ZMod 6)), u.dir⟩
    step^[k] (rev (step^[k] s)) = rev s := by
  intro rev
  let vec (v : ℤ × ℤ) : ZMod n × ZMod 6 := (v.1, v.2)
  have one (u : St n) : step (rev (step u)) = rev u := by
    have hp : (rev (step u)).pos = c - u.pos := by
      change c - (u.pos + vec (step u).dir) + vec (step u).dir = c - u.pos
      abel
    have hc : (rev (step u)).black (rev (step u)).pos = !u.black u.pos := by
      rw [hp]
      change Function.update u.black u.pos _ (c - (c - u.pos)) = _
      simp
    have hd : (step (rev (step u))).dir = u.dir := by
      change (if (rev (step u)).black (rev (step u)).pos then
        (-(step u).dir.2, (step u).dir.1) else ((step u).dir.2, -(step u).dir.1)) = _
      rw [hc]
      cases he : u.black u.pos <;> simp [step, he]
    apply state_ext
    · intro q
      change Function.update (rev (step u)).black (rev (step u)).pos
        (!(rev (step u)).black (rev (step u)).pos) q = u.black (c - q)
      rw [hc, hp]
      by_cases h : q = c - u.pos
      · subst q; simp
      · rw [Function.update_of_ne h]
        exact Function.update_of_ne (fun e => h (by rw [← e]; simp)) ..
    · let v := (step (rev (step u))).dir
      change (rev (step u)).pos + ((v.1 : ZMod n), (v.2 : ZMod 6)) = _
      unfold v
      rw [hd, hp]
    · exact hd
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, one]

private theorem finite_return (d : ℤ × ℤ) (hd : d = (1,0) ∨ d = (0,1))
    (h : (Set.range (fun t : ℕ => (st 0 d t).pos.1)).Finite) :
    ∃ p > 0, st 0 d p = st 0 d 0 := by
  classical
  let R := Set.range (fun t : ℕ => (st 0 d t).pos.1)
  let D : Set (ℤ × ℤ) := {(1, 0), (0, 1), (-1, 0), (0, -1)}
  have hd' : d ∈ D := by rcases hd with rfl | rfl <;> simp [D]
  let : Finite R := h
  let : Finite D := by change D.Finite; simp [D]
  let f (i : ℕ) : (R × ZMod 6 → Bool) × (R × ZMod 6) × D :=
    (fun q => (st 0 d i).black (q.1.val, q.2),
      (⟨_, Set.mem_range_self i⟩, (st 0 d i).pos.2), ⟨_, st_dir_mem 0 hd' i⟩)
  have white (q : ZMod 0 × ZMod 6) (hq : q.1 ∉ R) (i : ℕ) :
      (st 0 d i).black q = false := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [st_succ]
      have hne : q ≠ (st 0 d i).pos := fun e => hq ⟨i, congrArg Prod.fst e.symm⟩
      exact (Function.update_of_ne hne _ _).trans ih
  obtain ⟨i, j, hne, hij⟩ := Finite.exists_ne_map_eq_of_infinite f
  obtain ⟨a, b, hab, e⟩ : ∃ a b, a < b ∧ f a = f b := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨i, j, hlt, hij⟩
    · exact ⟨j, i, hgt, hij.symm⟩
  have he : st 0 d a = st 0 d b := by
    apply state_ext
    · intro q
      by_cases hq : q.1 ∈ R
      · exact congrFun (congrArg Prod.fst e) (⟨q.1, hq⟩, q.2)
      · rw [white q hq, white q hq]
    · exact congrArg (fun u => (u.2.1.1.val, u.2.1.2)) e
    · exact congrArg (fun u => u.2.2.val) e
  have inj : Function.Injective (@step 0) := by
    intro x y heq
    have H := mirror 0 1 x
    have K := mirror 0 1 y
    dsimp only at H K
    change step^[1] x = step^[1] y at heq
    rw [heq, K] at H
    have hdxy := congrArg St.dir H
    change y.dir = x.dir at hdxy
    apply state_ext
    · intro q
      simpa using congrArg (fun u => u.black (-q)) H.symm
    · have hp := congrArg St.pos H
      dsimp only at hp
      rw [hdxy] at hp
      exact (sub_right_inj.mp (add_right_cancel hp)).symm
    · exact hdxy.symm
  exact ⟨b-a, by omega, Function.iterate_cancel inj he.symm⟩

-- Keep track of both the total number of black cells and the parity of the
-- number in a chosen part of the cylinder, without summing over an infinite set.
private theorem paint (P : ZMod 0 × ZMod 6 → Prop) [DecidablePred P]
    (s : St 0) (S : Finset (ZMod 0 × ZMod 6))
    (h : ∀ q, q ∈ S ↔ s.black q = true) :
    ∃ T : Finset (ZMod 0 × ZMod 6),
      (∀ q, q ∈ T ↔ (step s).black q = true) ∧
      (if s.black s.pos then T.card + 1 = S.card else T.card = S.card + 1) ∧
      (T.filter P).card % 2 = ((S.filter P).card + if P s.pos then 1 else 0) % 2 := by
  by_cases hb : s.black s.pos = true
  · have hm := (h s.pos).mpr hb
    refine ⟨S.erase s.pos, ?_, by simpa [hb] using Finset.card_erase_add_one hm, ?_⟩
    · intro q
      by_cases e : q = s.pos
      · subst q; simp [step, hb]
      · simp [step, e, h q]
    · rw [Finset.filter_erase]
      by_cases hp : P s.pos
      · have hc := Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hm, hp⟩)
        rw [if_pos hp]
        omega
      · rw [if_neg hp, Finset.erase_eq_of_notMem (by simp [hp]), add_zero]
  · have hm : s.pos ∉ S := mt (h s.pos).mp hb
    refine ⟨insert s.pos S, ?_, by simp [hb, hm], ?_⟩
    · intro q
      by_cases e : q = s.pos
      · subst q; simp [step, hb]
      · simp [step, e, h q]
    · rw [Finset.filter_insert]
      by_cases hp : P s.pos <;> simp [hp, Finset.card_insert_of_notMem, hm]

private theorem total_parity (d : ℤ × ℤ) (t : ℕ) :
    ∃ S : Finset (ZMod 0 × ZMod 6),
      (∀ q, q ∈ S ↔ (st 0 d t).black q = true) ∧ S.card % 2 = t % 2 := by
  induction t with
  | zero => exact ⟨∅, by simp [st], rfl⟩
  | succ t ih =>
    obtain ⟨S,hS,hc⟩ := ih
    obtain ⟨T,hT,hct,_⟩ := paint (fun _ => True) _ S hS
    rw [st_succ]
    refine ⟨T, hT, ?_⟩
    split at hct <;> omega

private theorem dir_pair {n : ℕ} (s : St n) :
    (step (step s)).dir =
      if s.black s.pos = (step s).black (step s).pos then -s.dir else s.dir := by
  change (if (step s).black (step s).pos then (-(step s).dir.2, (step s).dir.1)
    else ((step s).dir.2, -(step s).dir.1)) = _
  cases (step s).black (step s).pos <;> cases h : s.black s.pos <;>
    ext <;> simp [step, h]

private theorem pair_invariant (d : ℤ × ℤ) (P : ZMod 0 × ZMod 6 → Prop)
    [DecidablePred P]
    (hs : ∀ s : St 0, s.dir = d ∨ s.dir = -d → (P (step s).pos ↔ P s.pos))
    (k : ℕ) :
    ∃ S : Finset (ZMod 0 × ZMod 6),
      (∀ q, q ∈ S ↔ (st 0 d (2*k)).black q = true) ∧
      (S.filter P).card % 2 = 0 ∧
      ((S.card % 4 = 0 ∧ (st 0 d (2*k)).dir = d) ∨
       (S.card % 4 = 2 ∧ (st 0 d (2*k)).dir = -d)) := by
  induction k with
  | zero => exact ⟨∅, by simp [st], by simp, Or.inl ⟨rfl, rfl⟩⟩
  | succ k ih =>
    obtain ⟨S,hS,hc,hd⟩ := ih
    let s := st 0 d (2*k)
    have he := hs s (hd.imp And.right And.right)
    obtain ⟨T,hT,ct,pt⟩ := paint P s S hS
    obtain ⟨U,hU,cu,pu⟩ := paint P (step s) T hT
    rw [show 2*k.succ = 2*k+1+1 by omega, st_succ, st_succ]
    refine ⟨U, hU, ?_, ?_⟩
    · by_cases hp : P s.pos
      · rw [if_pos hp] at pt
        rw [if_pos (he.mpr hp)] at pu
        omega
      · rw [if_neg hp] at pt
        rw [if_neg (mt he.mp hp)] at pu
        omega
    · rw [dir_pair]
      change (S.card % 4 = 0 ∧ s.dir = d) ∨ (S.card % 4 = 2 ∧ s.dir = -d) at hd
      change ((U.card % 4 = 0 ∧ (if s.black s.pos = (step s).black (step s).pos then -s.dir else s.dir) = d) ∨
        (U.card % 4 = 2 ∧ (if s.black s.pos = (step s).black (step s).pos then -s.dir else s.dir) = -d))
      cases h : s.black s.pos <;> cases h' : (step s).black (step s).pos <;>
        simp only [h, h', Bool.false_eq_true, if_true, if_false, reduceCtorEq] at ct cu ⊢ <;>
        rcases hd with ⟨h0, e⟩ | ⟨h0, e⟩ <;> rw [e] <;> simp only [neg_neg, and_true] <;>
        omega

-- For the east seed cut the cylinder into two half cylinders. For the north
-- seed cut it into two bands of three rows each. In either case the first
-- move of each pair stays on its side and the half turn exchanges sides.
private theorem sides (d : ℤ × ℤ) (hd : d = (1,0) ∨ d = (0,1))
    (c : ZMod 0 × ZMod 6) (hc : c = -((d.1, d.2) : ZMod 0 × ZMod 6)) :
    ∃ P : ZMod 0 × ZMod 6 → Prop,
      (∀ q, P (c - q) ↔ ¬P q) ∧
      (∀ s : St 0, s.dir = d ∨ s.dir = -d → (P (step s).pos ↔ P s.pos)) := by
  subst c
  rcases hd with rfl | rfl
  · refine ⟨fun q => 0 ≤ (show ℤ from q.1), ?_, ?_⟩
    · intro q
      change 0 ≤ -1 - (show ℤ from q.1) ↔ ¬0 ≤ (show ℤ from q.1)
      omega
    · intro s h
      have hh : (step s).pos.1 = s.pos.1 := by
        rcases h with h | h <;> cases b : s.black s.pos <;> simp [step, b, h]
      simp only [hh]
  · refine ⟨fun q => q.2.val < 3, ?_, ?_⟩
    · intro q
      exact (show ∀ y : ZMod 6, (-1 - y).val < 3 ↔ ¬y.val < 3 by decide) q.2
    · intro s h
      have hh : (step s).pos.2 = s.pos.2 := by
        rcases h with h | h <;> cases b : s.black s.pos <;> simp [step, b, h]
      simp only [hh]


private theorem split_count (c : ZMod 0 × ZMod 6) (s : St 0)
    (P : ZMod 0 × ZMod 6 → Prop) [DecidablePred P]
    (hp : ∀ q, P (c - q) ↔ ¬P q) (hb : ∀ q, s.black (c - q) = s.black q)
    (S : Finset (ZMod 0 × ZMod 6)) (hS : ∀ q, q ∈ S ↔ s.black q = true) :
    S.card = 2 * (S.filter P).card := by
  have hm (q) : c - q ∈ S ↔ q ∈ S := by rw [hS, hS, hb]
  have eq : (S.filter P).card = (S.filter fun q => ¬P q).card := by
    apply Finset.card_bij (fun q _ => c - q)
    · intro q hq
      simp only [Finset.mem_filter, hm, hp, not_not] at *
      exact hq
    · intro q _ r _ e
      exact sub_right_inj.mp e
    · intro q hq
      exact ⟨c - q, by simpa only [Finset.mem_filter, hm, hp] using hq,
        sub_sub_cancel c q⟩
  have sum := Finset.card_filter_add_card_filter_not (s := S) P
  omega

private theorem heading_of_symmetry (d : ℤ × ℤ) (hd : d = (1,0) ∨ d = (0,1))
    (c : ZMod 0 × ZMod 6) (hc : c = -((d.1, d.2) : ZMod 0 × ZMod 6))
    (k : ℕ) (hb : ∀ q, (st 0 d (2*k)).black (c - q) = (st 0 d (2*k)).black q) :
    (st 0 d (2*k)).dir = d := by
  classical
  obtain ⟨P, hp, hs⟩ := sides d hd c hc
  obtain ⟨S, hS, he, hdir⟩ := pair_invariant d P hs k
  have count := split_count c _ P hp hb S hS
  rcases hdir with h | h
  · exact h.2
  · omega

-- A signed count of black cells changes by precisely the weight of the
-- flipped cell, with sign chosen by the old color.
private theorem flip_sum (w : ZMod 0 × ZMod 6 → ℤ)
    (s : St 0) {S T : Finset (ZMod 0 × ZMod 6)}
    (h : ∀ q, q ∈ S ↔ s.black q = true)
    (h' : ∀ q, q ∈ T ↔ (step s).black q = true) :
    (∑ q ∈ T, w q) = (∑ q ∈ S, w q) +
      (if s.black s.pos then -w s.pos else w s.pos) := by
  by_cases hb : s.black s.pos = true
  · have hm := (h s.pos).mpr hb
    have e : T = S.erase s.pos := by
      ext q
      rw [h']
      by_cases eq : q = s.pos
      · subst q; simp [step, hb]
      · simp [step, eq, h q]
    rw [e, if_pos hb]
    have hc := Finset.sum_erase_add _ w hm
    omega
  · have hm : s.pos ∉ S := mt (h s.pos).mp hb
    have e : T = insert s.pos S := by
      ext q
      rw [h']
      by_cases eq : q = s.pos
      · subst q; simp [step, hb]
      · simp [step, eq, h q]
    rw [e, if_neg hb, Finset.sum_insert hm, add_comm]

private theorem symmetric_sum (c : ZMod 0 × ZMod 6) (s : St 0)
    (hb : ∀ q, s.black (c - q) = s.black q)
    (w : ZMod 0 × ZMod 6 → ℤ) (hw : ∀ q, w (c - q) = -w q)
    (S : Finset (ZMod 0 × ZMod 6)) (h : ∀ q, q ∈ S ↔ s.black q = true) :
    (∑ q ∈ S, w q) = 0 := by
  have hm (q) : c - q ∈ S ↔ q ∈ S := by rw [h, h, hb]
  have e : (∑ q ∈ S, w q) = ∑ q ∈ S, -w q := by
    refine Finset.sum_bij (fun q _ => c - q) (fun q hq => (hm q).mpr hq)
      (fun q _ r _ he => sub_right_inj.mp he)
      (fun q hq => ⟨c - q, (hm q).mpr hq, sub_sub_cancel c q⟩) ?_
    intro q _
    simp [hw]
  rw [Finset.sum_neg_distrib] at e
  omega

-- A potential whose change over each pair of steps is accounted for by
-- flips of an antisymmetric weight must recur on every symmetric board.
private theorem pair_potential (d : ℤ × ℤ) (c : ZMod 0 × ZMod 6)
    (w : ZMod 0 × ZMod 6 → ℤ) (hw : ∀ q, w (c - q) = -w q)
    (pot : St 0 → ℤ) (m : ℤ)
    (law : ∀ s : St 0, s.dir = d ∨ s.dir = -d →
      pot (step (step s)) % m =
        (pot s + (if s.black s.pos then -w s.pos else w s.pos) +
          (if (step s).black (step s).pos then -w (step s).pos else w (step s).pos)) % m)
    (k : ℕ) (hb : ∀ q, (st 0 d (2*k)).black (c - q) = (st 0 d (2*k)).black q) :
    pot (st 0 d (2*k)) % m = pot (st 0 d 0) % m := by
  have inv (i : ℕ) : ∃ S : Finset (ZMod 0 × ZMod 6),
      (∀ q, q ∈ S ↔ (st 0 d (2*i)).black q = true) ∧
      ((st 0 d (2*i)).dir = d ∨ (st 0 d (2*i)).dir = -d) ∧
      pot (st 0 d (2*i)) % m = (pot (st 0 d 0) + ∑ q ∈ S, w q) % m := by
    induction i with
    | zero => exact ⟨∅, by simp [st], Or.inl rfl, by simp⟩
    | succ i ih =>
      obtain ⟨S, hS, hd, he⟩ := ih
      let s := st 0 d (2*i)
      obtain ⟨T, hT, _, _⟩ := paint (fun _ => True) s S hS
      obtain ⟨U, hU, _, _⟩ := paint (fun _ => True) (step s) T hT
      rw [show 2*i.succ = 2*i+1+1 by omega, st_succ, st_succ]
      refine ⟨U, hU, ?_, ?_⟩
      · rw [dir_pair]
        split <;> rcases hd with hd | hd <;> simp [hd]
      · rw [law _ hd, flip_sum w _ hT hU, flip_sum w _ hS hT, ← add_assoc,
          ← add_assoc]
        exact Int.ModEq.add_right _ (Int.ModEq.add_right _ (show pot s ≡ _ [ZMOD m] from he))
  obtain ⟨S, hS, _, he⟩ := inv k
  rwa [symmetric_sum c _ hb w hw S hS, add_zero] at he

-- The longitudinal coordinate is detected by the two adjacent lines
-- through the ends of the starting edge. The weight changes sign along
-- each of these lines. A straight passage changes the potential by two
-- modulo four, while a reflection leaves it unchanged.
private theorem longitudinal (d : ℤ × ℤ) (hd : d = (1,0) ∨ d = (0,1))
    (v : ZMod 0 × ZMod 6) (hv : v = ((d.1, d.2) : ZMod 0 × ZMod 6))
    (F w : ZMod 0 × ZMod 6 → ℤ)
    (hw : ∀ q, w (-v - q) = -w q)
    (hw' : ∀ q, w q % 2 = (F q - F (q + v)) % 2)
    (move : ∀ s : St 0, s.dir = d ∨ s.dir = -d →
      w (step s).pos = -w s.pos ∧ F (step s).pos = F s.pos ∧
        F ((step s).pos + v) = F (s.pos + v))
    (k : ℕ) (hb : ∀ q, (st 0 d (2*k)).black (-v - q) = (st 0 d (2*k)).black q) :
    F (st 0 d (2*k)).pos % 2 = F 0 % 2 := by
  let pot (s : St 0) : ℤ := if s.dir = d then 2 * F s.pos else 2 * F (s.pos + v)
  have dn : -d ≠ d := by rcases hd with rfl | rfl <;> decide
  have law (s : St 0) (hs : s.dir = d ∨ s.dir = -d) :
      pot (step (step s)) % 4 =
        (pot s + (if s.black s.pos then -w s.pos else w s.pos) +
          (if (step s).black (step s).pos then -w (step s).pos else w (step s).pos)) % 4 := by
    obtain ⟨e, e0, e1⟩ := move s hs
    have hh := hw' s.pos
    let V (a : ℤ × ℤ) : ZMod 0 × ZMod 6 := (a.1,a.2)
    have negv : V (-d) = -v := by rw [hv]; ext <;> simp [V]; rfl
    have pos : (step (step s)).pos = (step s).pos + V (step (step s)).dir := rfl
    have vd : V d = v := hv.symm
    unfold pot
    rw [pos, dir_pair, e]
    cases h : s.black s.pos <;> cases h' : (step s).black (step s).pos <;>
      rcases hs with hs | hs <;>
      simp only [hs, if_true, if_false, reduceCtorEq, neg_neg, dn, negv, vd,
        neg_add_cancel_right, e0, e1] <;> omega
  have he := pair_potential d (-v) w hw pot 4 law k hb
  have hdir := heading_of_symmetry d hd (-v) (by rw [hv]) k hb
  have h0 : (st 0 d 0).dir = d := rfl
  have hp : (st 0 d 0).pos = 0 := rfl
  simp only [pot, hdir, h0, hp, if_true] at he
  omega

-- Modulo two, the transverse test just counts flips on the line through
-- the origin. The sign makes this weight antisymmetric as well.
private theorem transverse (d : ℤ × ℤ) (c : ZMod 0 × ZMod 6)
    (w : ZMod 0 × ZMod 6 → ℤ)
    (hw : ∀ q, w (c - q) = -w q)
    (move : ∀ s : St 0, s.dir = d ∨ s.dir = -d →
      w (step (step s)).pos % 2 = w (step s).pos % 2)
    (k : ℕ) (hb : ∀ q, (st 0 d (2*k)).black (c - q) = (st 0 d (2*k)).black q) :
    w (st 0 d (2*k)).pos % 2 = w 0 % 2 := by
  apply pair_potential d c w hw (fun s => w s.pos) 2 _ k hb
  intro s hs
  have he := move s hs
  split_ifs <;> omega

private theorem east_axes (k : ℕ)
    (hb : ∀ q, (st 0 (1,0) (2*k)).black ((-1,0) - q) =
      (st 0 (1,0) (2*k)).black q) :
    (st 0 (1,0) (2*k)).pos = 0 := by
  let X : ZMod 0 → ℤ := fun x => x
  let f (x : ℤ) := if x = 0 then (1:ℤ) else 0
  let F (q : ZMod 0 × ZMod 6) := f (X q.1)
  let a (y : ZMod 6) : ℤ := if y.val % 2 = 0 then 1 else -1
  let W (q : ZMod 0 × ZMod 6) := (f (X q.1) - f (X q.1 + 1)) * a q.2
  have hw (q) : W (-((1,0) : ZMod 0 × ZMod 6) - q) = -W q := by
    change (f (-1 - X q.1) - f (-1 - X q.1 + 1)) * a (-0 - q.2) = -W q
    rw [show -0 - q.2 = -q.2 by simp,
      show a (-q.2) = a q.2 from (show ∀ y, a (-y) = a y by decide) q.2]
    have h1 : f (-1 - X q.1) = f (X q.1 + 1) := by unfold f; split_ifs <;> omega
    have h2 : f (-1 - X q.1 + 1) = f (X q.1) := by unfold f; split_ifs <;> omega
    rw [h1,h2]
    unfold W
    ring
  have stepX (s : St 0) (hs : s.dir = (1,0) ∨ s.dir = -(1,0)) :
      (step s).pos.1 = s.pos.1 ∧ a (step s).pos.2 = -a s.pos.2 := by
    have e : ∀ y, a (y + 1) = -a y ∧ a (y + -1) = -a y := by decide
    rcases hs with hs | hs <;> cases b : s.black s.pos <;>
      simp [step, b, hs, (e s.pos.2).1, (e s.pos.2).2]
  have hw' (q) : W q % 2 = (F q - F (q + (1,0))) % 2 := by
    change ((f (X q.1) - f (X q.1 + 1)) * a q.2) % 2 =
      (f (X q.1) - f (X q.1 + 1)) % 2
    unfold a
    split <;> simp only [mul_one, mul_neg]; omega
  have move (s : St 0) (hs : s.dir = (1,0) ∨ s.dir = -(1,0)) :
      W (step s).pos = -W s.pos ∧ F (step s).pos = F s.pos ∧
        F ((step s).pos + (1,0)) = F (s.pos + (1,0)) := by
    obtain ⟨e, e'⟩ := stepX s hs
    simp only [W, F, Prod.fst_add, e, e', mul_neg, and_self]
  have h := longitudinal (1,0) (Or.inl rfl) (1,0) rfl F W hw hw' move k hb
  let U (q : ZMod 0 × ZMod 6) : ℤ := if q.2 = 0 then (if 0 ≤ X q.1 then 1 else -1) else 0
  have hu (q) : U ((-1,0) - q) = -U q := by
    change (if (0:ZMod 6) - q.2 = 0 then (if 0 ≤ -1 - X q.1 then (1:ℤ) else -1) else 0) = -U q
    simp only [zero_sub, neg_eq_zero, U]
    split_ifs <;> omega
  have hu' (s : St 0) (hs : s.dir = (1,0) ∨ s.dir = -(1,0)) :
      U (step (step s)).pos % 2 = U (step s).pos % 2 := by
    have he : (step (step s)).pos.2 = (step s).pos.2 := by
      change (step s).pos.2 + ((step (step s)).dir.2 : ZMod 6) = _
      rw [dir_pair]
      split <;> rcases hs with hs | hs <;> simp [hs]
    simp only [U, he]
    split_ifs <;> omega
  have ht := transverse (1,0) (-1,0) U hu hu' k hb
  apply Prod.ext
  · have H : X (st 0 (1,0) (2*k)).pos.1 = 0 := by
      change f _ % 2 = 1 at h
      unfold f at h
      split at h <;> omega
    exact H
  · change U _ % 2 = 1 at ht
    unfold U at ht
    split_ifs at ht <;> first | assumption | omega

private theorem north_axes (k : ℕ)
    (hb : ∀ q, (st 0 (0,1) (2*k)).black ((0,-1) - q) =
      (st 0 (0,1) (2*k)).black q) :
    (st 0 (0,1) (2*k)).pos = 0 := by
  let X : ZMod 0 → ℤ := fun x => x
  let f (y : ZMod 6) := if y = 0 then (1:ℤ) else 0
  let F (q : ZMod 0 × ZMod 6) := f q.2
  let a (x : ℤ) : ℤ := if x % 2 = 0 then 1 else -1
  let W (q : ZMod 0 × ZMod 6) := (f q.2 - f (q.2 + 1)) * a (X q.1)
  have hw (q) : W (-((0,1) : ZMod 0 × ZMod 6) - q) = -W q := by
    change (f (-1 - q.2) - f (-1 - q.2 + 1)) * a (-0 - X q.1) = -W q
    have e : ∀ y, f (-1-y) - f (-1-y+1) = -(f y - f (y+1)) := by decide
    have h : a (-0 - X q.1) = a (X q.1) := by unfold a; split_ifs <;> omega
    rw [e,h,neg_mul]
  have stepY (s : St 0) (hs : s.dir = (0,1) ∨ s.dir = -(0,1)) :
      (step s).pos.2 = s.pos.2 ∧ a (X (step s).pos.1) = -a (X s.pos.1) := by
    have e : (step s).pos.2 = s.pos.2 ∧
        ((step s).pos.1 = s.pos.1 + 1 ∨ (step s).pos.1 = s.pos.1 + -1) := by
      rcases hs with hs | hs <;> cases b : s.black s.pos <;>
        simp [step, b, hs]
    refine ⟨e.1, ?_⟩
    have h : X (step s).pos.1 = X s.pos.1 + 1 ∨ X (step s).pos.1 = X s.pos.1 + -1 := e.2
    unfold a
    split_ifs <;> omega
  have hw' (q) : W q % 2 = (F q - F (q + (0,1))) % 2 := by
    change ((f q.2 - f (q.2 + 1)) * a (X q.1)) % 2 =
      (f q.2 - f (q.2 + 1)) % 2
    unfold a
    split <;> simp only [mul_one, mul_neg]; omega
  have move (s : St 0) (hs : s.dir = (0,1) ∨ s.dir = -(0,1)) :
      W (step s).pos = -W s.pos ∧ F (step s).pos = F s.pos ∧
        F ((step s).pos + (0,1)) = F (s.pos + (0,1)) := by
    obtain ⟨e, e'⟩ := stepY s hs
    simp only [W, F, Prod.snd_add, e, e', mul_neg, and_self]
  have h := longitudinal (0,1) (Or.inr rfl) (0,1) rfl F W hw hw' move k hb
  let U (q : ZMod 0 × ZMod 6) : ℤ := if X q.1 = 0 then a q.2.val else 0
  have hu (q) : U ((0,-1) - q) = -U q := by
    change (if 0 - X q.1 = 0 then a (-1 - q.2).val else 0) = -U q
    have e : ∀ y : ZMod 6, a (-1-y).val = -a y.val := by decide
    rw [e]
    simp [U]; split <;> simp
  have hu' (s : St 0) (hs : s.dir = (0,1) ∨ s.dir = -(0,1)) :
      U (step (step s)).pos % 2 = U (step s).pos % 2 := by
    have he : (step (step s)).pos.1 = (step s).pos.1 := by
      change X (step s).pos.1 + (step (step s)).dir.1 = X (step s).pos.1
      rw [dir_pair]
      split <;> rcases hs with hs | hs <;> simp [hs]
    simp only [U, he, a]
    split_ifs <;> omega
  have ht := transverse (0,1) (0,-1) U hu hu' k hb
  apply Prod.ext
  · change U _ % 2 = 1 at ht
    change X (st 0 (0,1) (2*k)).pos.1 = 0
    unfold U at ht
    split at ht <;> omega
  · change f _ % 2 = 1 at h
    change (st 0 (0,1) (2*k)).pos.2 = 0
    unfold f at h
    split at h <;> first | assumption | omega

-- No information about the ant itself is needed in the symmetry test.
theorem position_of_symmetry (d : ℤ × ℤ) (hd : d = (1,0) ∨ d = (0,1))
    (k : ℕ) (hb : ∀ q, (st 0 d (2*k)).black (-((d.1, d.2) : ZMod 0 × ZMod 6) - q) =
      (st 0 d (2*k)).black q) : (st 0 d (2*k)).pos = 0 := by
  rcases hd with rfl | rfl
  · exact east_axes k hb
  · exact north_axes k hb

theorem pose_of_symmetry (d : ℤ × ℤ) (hd : d = (1,0) ∨ d = (0,1))
    (t : ℕ) (hb : ∀ q, (st 0 d t).black (-((d.1, d.2) : ZMod 0 × ZMod 6) - q) =
      (st 0 d t).black q) : (st 0 d t).pos = 0 ∧ (st 0 d t).dir = d := by
  classical
  let c := -((d.1, d.2) : ZMod 0 × ZMod 6)
  obtain ⟨P, hp, _⟩ := sides d hd c rfl
  obtain ⟨S, hS, he⟩ := total_parity d t
  have count := split_count c _ P hp hb S hS
  have et : t = 2*(t/2) := by omega
  rw [et] at hb ⊢
  exact ⟨position_of_symmetry d hd _ hb, heading_of_symmetry d hd c rfl _ hb⟩

-- At half the least period the incoming edge is fixed by reversal.
-- Its base point is forced to be zero, even in the cyclic row coordinate.
theorem symmetric_midpoint (d : ℤ × ℤ) (hd : d = (1,0) ∨ d = (0,1))
    (hf : (Set.range (fun t : ℕ => (st 0 d t).pos.1)).Finite) :
    ∃ t : ℕ, 0 < t ∧
      (∃ q, (st 0 d t).black q = true) ∧
      (∀ q, (st 0 d t).black (-((d.1, d.2) : ZMod 0 × ZMod 6) - q) =
        (st 0 d t).black q) := by
  classical
  have hex := finite_return d hd hf
  let p := Nat.find hex
  obtain ⟨hp, hret⟩ : 0 < p ∧ st 0 d p = st 0 d 0 := Nat.find_spec hex
  have ep : p % 2 = 0 := by
    obtain ⟨S,hS,e⟩ := total_parity d p
    have eS : S = ∅ := by
      ext q
      rw [hS, hret]
      simp [st]
    simpa [eS] using e.symm
  let t := p / 2
  have ht : p = 2*t := by unfold t; omega
  let v (a : ℤ × ℤ) : ZMod 0 × ZMod 6 := (a.1, a.2)
  let c := -v d
  let rev : St 0 → St 0 := fun u =>
    ⟨fun q => u.black (c - q), c - u.pos + v u.dir, u.dir⟩
  have seed : rev (st 0 d 0) = st 0 d 0 := by
    apply state_ext
    · intro q; rfl
    · change -v d - 0 + v d = 0
      abel
    · rfl
  have half : rev (st 0 d t) = st 0 d t := by
    have h : step^[t] (rev (step^[t] (st 0 d t))) = rev (st 0 d t) :=
      mirror c t (st 0 d t)
    have he : step^[t] (st 0 d t) = st 0 d 0 := by
      rw [← hret, show p = t + t by omega, st, ← Function.iterate_add_apply]
      rfl
    rw [he, seed] at h
    exact h.symm
  have symm (q) : (st 0 d t).black (c - q) = (st 0 d t).black q :=
    congrArg (fun u => u.black q) half

  obtain ⟨pos, dir⟩ := pose_of_symmetry d hd t symm
  refine ⟨t, by omega, ?_, symm⟩
  by_contra! hwhite
  have early : st 0 d t = st 0 d 0 := by
    apply state_ext
    · intro q
      simpa [st] using hwhite q
    · exact pos
    · exact dir
  have hle : p ≤ t := Nat.find_min' hex ⟨by omega, early⟩
  omega

-- Conversely, symmetry of the board at any time t
-- forces the entire walk to retrace its first half after a half turn.
theorem return_of_symmetry (d : ℤ × ℤ) (hd : d = (1,0) ∨ d = (0,1))
    (t : ℕ)
    (hb : ∀ q, (st 0 d t).black (-((d.1, d.2) : ZMod 0 × ZMod 6) - q) =
      (st 0 d t).black q) :
    st 0 d (2*t) = st 0 d 0 := by
  let v (a : ℤ × ℤ) : ZMod 0 × ZMod 6 := (a.1, a.2)
  let c := -v d
  let rev : St 0 → St 0 := fun u =>
    ⟨fun q => u.black (c - q), c - u.pos + v u.dir, u.dir⟩
  obtain ⟨hp, dir⟩ := pose_of_symmetry d hd t hb
  have fixed : rev (st 0 d t) = st 0 d t := by
    apply state_ext
    · exact hb
    · change -v d - (st 0 d t).pos + v (st 0 d t).dir = _
      rw [hp, dir]
      abel
    · rfl
  have h : step^[t] (rev (st 0 d t)) = rev (st 0 d 0) :=
    mirror c t (st 0 d 0)
  rw [fixed] at h
  have seed : rev (st 0 d 0) = st 0 d 0 := by
    apply state_ext
    · intro q; rfl
    · change -v d - 0 + v d = 0
      abel
    · rfl
  rw [show 2*t = t + t by omega, st, Function.iterate_add_apply]
  exact h.trans seed

/-- The escape question is equivalent to a condition on single colorings. -/
theorem escape_iff (d : ℤ × ℤ) (hd : d = (1,0) ∨ d = (0,1)) :
    (Set.range (fun t : ℕ => (st 0 d t).pos.1)).Infinite ↔
    ∀ t : ℕ, (∀ q, (st 0 d t).black (-((d.1, d.2) : ZMod 0 × ZMod 6) - q) =
      (st 0 d t).black q) → ∀ q, (st 0 d t).black q = false := by
  constructor
  · intro esc t symm q
    by_cases h : t = 0
    · subst t; rfl
    have per : Function.IsPeriodicPt step (2*t) (st 0 d 0) :=
      return_of_symmetry d hd t symm
    exfalso
    apply esc
    apply (Set.finite_range (fun i : Fin (2*t) => (st 0 d i.val).pos.1)).subset
    rintro _ ⟨i, rfl⟩
    refine ⟨⟨i % (2*t), Nat.mod_lt _ (by omega)⟩, ?_⟩
    have hst : st 0 d (i % (2*t)) = st 0 d i := per.iterate_mod_apply i
    exact congrArg (fun u => u.pos.1) hst
  · intro test trapped
    obtain ⟨t, _, ⟨q,hq⟩, hs⟩ := symmetric_midpoint d hd trapped
    cases hq.symm.trans (test t hs q)

/-- The east seed has no nonwhite board symmetric about the incoming edge. -/
def H1 : Prop :=
  ∀ t : ℕ, (∀ q, (st 0 (1, 0) t).black ((-1, 0) - q) = (st 0 (1, 0) t).black q) →
    ∀ q, (st 0 (1, 0) t).black q = false

/-- The north seed has no nonwhite board symmetric about the incoming edge. -/
def H2 : Prop :=
  ∀ t : ℕ, (∀ q, (st 0 (0, 1) t).black ((0, -1) - q) = (st 0 (0, 1) t).black q) →
    ∀ q, (st 0 (0, 1) t).black q = false

theorem main : H1 → H2 → OMA.R_mo_199861_R1.H1 := by
  intro east north
  exact ⟨(escape_iff (1,0) (Or.inl rfl)).mpr east,
    (escape_iff (0,1) (Or.inr rfl)).mpr north⟩

end OMA.R_mo_199861_R1_H1_R1
