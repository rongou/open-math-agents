import OMAReductions.R_mo_481323_R1

-- Step mo-481323.R1.H1 of reduction mo-481323.R1.
-- The body below is the ACCEPTED root proof proofs/mo-481323.lean vendored verbatim, except: line 1 is the
-- reduction import (the root imported OMAStatements.S_mo_481323, which the reduction imports); and its final theorem is renamed (OMA.solution -> oma_root_main_mo_481323).
-- The step is derived from the root proof in the tail after it. All credit for the proof goes
-- to its authors. Assembled by @poyih (Claude Code, claude-opus-5-5).

/-! A simple unit-sided polygon in the closed unit square.

MathOverflow question 481323, posed by JetfiRex. Proof by Ho2ru.

Choose polar coordinates in which each edge subtends strictly between a quarter
and a half turn. A pair of nested angular intervals puts the covering edge
closer to the pole, by the unit distances in the original Euclidean metric.
Sort the intersected edges on each angular sector by radius. A change in the
first visible edge assigns a vertex to the viewing edge. The signs of the
permutations tracing the resulting radial bands give a congruence for the
two kinds of folds. The visibility inequalities and that congruence give
the parity of the number of edges. -/

namespace UnitPolygonGrid

/-- The n vertex offsets and the coordinate axis subdivide every quadrant
the same way. The real coordinate increases by one each quarter turn. -/
structure Grid where
  count : ℕ
  positive : 0 < count
  offset : Fin count → ℝ
  mono : StrictMono offset
  lower : ∀ i, 0 ≤ offset i
  upper : ∀ i, offset i < 1

namespace Grid

def slot (g : Grid) (k : ℕ) : Fin g.count := ⟨k % g.count, Nat.mod_lt _ g.positive⟩

noncomputable def tick (g : Grid) (k : ℕ) : ℝ :=
  ((k/g.count : ℕ) : ℝ) + g.offset (g.slot k)

noncomputable def sample (g : Grid) (k : ℕ) : ℝ :=
  (g.tick k + g.tick (k+1))/2

theorem tick_mono (g : Grid) : StrictMono g.tick := by
  intro a b hab
  have hdiv : a/g.count ≤ b/g.count := Nat.div_le_div_right hab.le
  rcases lt_or_eq_of_le hdiv with hlt | heq
  · have hi : ((a/g.count : ℕ) : ℝ)+1 ≤ (b/g.count : ℕ) := by exact_mod_cast hlt
    unfold tick
    linarith [g.upper (g.slot a),g.lower (g.slot b)]
  · have ha := Nat.mod_add_div a g.count
    have hb := Nat.mod_add_div b g.count
    rw [heq] at ha
    have hs : g.slot a < g.slot b := show a % g.count < b % g.count by omega
    simpa [tick, heq] using g.mono hs

@[simp] theorem tick_shift (g : Grid) (k j : ℕ) :
    g.tick (k+j*g.count) = g.tick k+j := by
  have hslot : g.slot (k+j*g.count) = g.slot k := by ext; simp [slot]
  simp [tick, hslot, Nat.add_mul_div_right _ _ g.positive]
  ring

@[simp] theorem sample_shift (g : Grid) (k j : ℕ) :
    g.sample (k+j*g.count) = g.sample k+j := by
  unfold sample
  rw [show k+j*g.count+1=k+1+j*g.count by omega, tick_shift, tick_shift]
  ring

theorem tick_lt_sample (g : Grid) (a b : ℕ) : g.tick a < g.sample b ↔ a ≤ b := by
  have hb := g.tick_mono (Nat.lt_succ_self b)
  constructor
  · intro h
    by_contra! h'
    have := g.tick_mono.monotone (show b+1 ≤ a by omega)
    unfold sample at h
    linarith
  · intro h
    have := g.tick_mono.monotone h
    unfold sample
    linarith

theorem sample_lt_tick (g : Grid) (a b : ℕ) : g.sample a < g.tick b ↔ a < b := by
  have ha := g.tick_mono (Nat.lt_succ_self a)
  constructor
  · intro h
    by_contra! h'
    have := g.tick_mono.monotone h'
    unfold sample at h
    linarith
  · intro h
    have := g.tick_mono.monotone (show a+1 ≤ b by omega)
    unfold sample
    linarith

theorem sample_ne_tick (g : Grid) (a b : ℕ) : g.sample a ≠ g.tick b := by
  rcases lt_or_ge a b with h | h
  · exact ((g.sample_lt_tick a b).mpr h).ne
  · exact ((g.tick_lt_sample b a).mpr h).ne'

theorem tick_lt_interior_iff (g : Grid) {k a : ℕ} {x : ℝ}
    (hl : g.tick k < x) (hu : x < g.tick (k+1)) : g.tick a < x ↔ a ≤ k := by
  constructor
  · intro hh
    by_contra! hc
    exact (lt_asymm hh) (hu.trans_le (g.tick_mono.monotone hc))
  · exact fun hh => lt_of_le_of_lt (g.tick_mono.monotone hh) hl

theorem interior_lt_tick_iff (g : Grid) {k a : ℕ} {x : ℝ}
    (hl : g.tick k < x) (hu : x < g.tick (k+1)) : x < g.tick a ↔ k < a := by
  constructor
  · intro hh
    by_contra! hc
    exact (lt_asymm hh) (lt_of_le_of_lt (g.tick_mono.monotone hc) hl)
  · exact fun hh => hu.trans_le (g.tick_mono.monotone hh)

end Grid

namespace Sectors

/-- Sectors are labeled by the tick at their left end. A directed arc starts
in that tick's sector and ends immediately before its right endpoint. -/
def arc {N : ℕ} (a b : Fin N) : Finset (Fin N) :=
  if a ≤ b then Finset.Ico a b else Finset.Ici a ∪ Finset.Iio b

def liftEnd {N : ℕ} (a b : Fin N) : ℕ :=
  if a ≤ b then b.val else b.val+N

theorem card_arc {N : ℕ} (a b : Fin N) :
    (arc a b).card + a.val = liftEnd a b := by
  by_cases h : a ≤ b
  · simp [arc,liftEnd,h,Fin.card_Ico]
  · have hd : Disjoint (Finset.Ici a) (Finset.Iio b) := by
      rw [Finset.disjoint_left]
      intro j hj hk
      exact h ((Finset.mem_Ici.mp hj).trans (Finset.mem_Iio.mp hk).le)
    simp [arc,liftEnd,h,Finset.card_union_of_disjoint hd,Fin.card_Ici,Fin.card_Iio]
    omega

theorem mem_arc {N : ℕ} {a b k : Fin N} : k ∈ arc a b ↔
    (a.val ≤ k.val ∧ k.val < liftEnd a b) ∨
    (a.val ≤ k.val+N ∧ k.val+N < liftEnd a b) := by
  by_cases h : a ≤ b
  · simp only [arc,liftEnd,if_pos h]
    simp only [Finset.mem_Ico,Fin.le_def,Fin.lt_def]
    omega
  · simp only [arc,liftEnd,if_neg h]
    simp only [Finset.mem_union,Finset.mem_Iio,Finset.mem_Ici,
      Fin.le_def,Fin.lt_def]
    omega

theorem mem_arc_sample (g : Grid) (a b k : Fin (4*g.count)) :
    k ∈ arc a b ↔
      (g.tick a.val < g.sample k.val ∧ g.sample k.val < g.tick (liftEnd a b)) ∨
      (g.tick a.val < g.sample k.val+4 ∧ g.sample k.val+4 < g.tick (liftEnd a b)) := by
  rw [mem_arc, g.tick_lt_sample, g.sample_lt_tick]
  have h : g.sample (k.val+4*g.count) = g.sample k.val + 4 := g.sample_shift k.val 4
  rw [← h, g.tick_lt_sample, g.sample_lt_tick]

theorem mem_arc_interior (g : Grid) (a b k : Fin (4*g.count)) {x : ℝ}
    (hl : g.tick k.val < x) (hu : x < g.tick (k.val+1)) :
    k ∈ arc a b ↔
      (g.tick a.val < x ∧ x < g.tick (liftEnd a b)) ∨
      (g.tick a.val < x+4 ∧ x+4 < g.tick (liftEnd a b)) := by
  have hl' : g.tick (k.val+4*g.count) < x+4 := by simpa using hl
  have hu' : x+4 < g.tick (k.val+4*g.count+1) := by
    rw [show k.val+4*g.count+1=k.val+1+4*g.count by omega, g.tick_shift]
    exact_mod_cast (show x+4 < g.tick (k.val+1)+4 by linarith)
  rw [mem_arc, g.tick_lt_interior_iff hl hu, g.interior_lt_tick_iff hl hu,
    g.tick_lt_interior_iff hl' hu', g.interior_lt_tick_iff hl' hu']

/-- Angle separations of more than a quarter and less than a half imply the
corresponding strict cardinal bounds for the finite array of sectors. -/
theorem card_arc_bounds (g : Grid) (a b : Fin (4*g.count))
    (hlo : g.tick a.val+1 < g.tick (liftEnd a b))
    (hhi : g.tick (liftEnd a b) < g.tick a.val+2) :
    g.count < (arc a b).card ∧ (arc a b).card < 2*g.count := by
  have hone : g.tick (a.val+g.count) = g.tick a.val+1 := by
    simpa only [one_mul, Nat.cast_one] using g.tick_shift a.val 1
  have htwo : g.tick (a.val+2*g.count) = g.tick a.val+2 := g.tick_shift a.val 2
  rw [← hone] at hlo
  rw [← htwo] at hhi
  have h₁ := g.tick_mono.lt_iff_lt.mp hlo
  have h₂ := g.tick_mono.lt_iff_lt.mp hhi
  have h₃ := card_arc a b
  omega

end Sectors

/-- Sort genuine vertex offsets with one extra axis tick in each quadrant. -/
noncomputable def ofOffsets {V : Type*} [Fintype V] (r : V → ℝ)
    (hlo : ∀ i, 0 < r i) (hhi : ∀ i, r i < 1) : Grid := by
  classical
  let s : Finset ℝ := insert 0 (Finset.univ.image r)
  refine ⟨s.card, Finset.card_pos.mpr ⟨0, by simp [s]⟩, s.orderEmbOfFin rfl,
    (s.orderEmbOfFin rfl).strictMono, ?_, ?_⟩
  · intro i
    have hi := s.orderEmbOfFin_mem rfl i
    rcases Finset.mem_insert.mp hi with h | h
    · exact h.ge
    · rcases Finset.mem_image.mp h with ⟨j,_,hj⟩
      exact hj ▸ (hlo j).le
  · intro i
    rcases Finset.mem_insert.mp (s.orderEmbOfFin_mem rfl i) with h | h
    · rw [h]; norm_num
    · rcases Finset.mem_image.mp h with ⟨j,_,hj⟩
      exact hj ▸ hhi j

theorem exists_slot {V : Type*} [Fintype V] (r : V → ℝ)
    (hlo : ∀ i, 0 < r i) (hhi : ∀ i, r i < 1) (v : V) :
    ∃ j, (ofOffsets r hlo hhi).offset j = r v := by
  classical
  let s : Finset ℝ := insert 0 (Finset.univ.image r)
  have hv : r v ∈ s := by simp [s]
  refine ⟨(s.orderIsoOfFin rfl).symm ⟨r v, hv⟩, ?_⟩
  exact congrArg Subtype.val ((s.orderIsoOfFin rfl).apply_symm_apply ⟨r v,hv⟩)

theorem axis_slot {V : Type*} [Fintype V] (r : V → ℝ)
    (hlo : ∀ i, 0 < r i) (hhi : ∀ i, r i < 1) :
    let g := ofOffsets r hlo hhi
    g.offset ⟨0,g.positive⟩ = 0 := by
  classical
  let s : Finset ℝ := insert 0 (Finset.univ.image r)
  have hz : (0:ℝ) ∈ s := Finset.mem_insert_self _ _
  let g := ofOffsets r hlo hhi
  let k := (s.orderIsoOfFin rfl).symm ⟨0,hz⟩
  have hk : g.offset k = 0 := congrArg Subtype.val ((s.orderIsoOfFin rfl).apply_symm_apply ⟨0,hz⟩)
  have h0 : (⟨0,g.positive⟩ : Fin g.count) ≤ k := Nat.zero_le _
  exact le_antisymm ((g.mono.monotone h0).trans_eq hk) (g.lower _)

namespace Grid

def index (g : Grid) (p : Fin 4) (k : Fin g.count) : Fin (4*g.count) :=
  ⟨k.val+p.val*g.count, by
    have ha := k.isLt
    have hb := Nat.mul_le_mul_right g.count (show p.val+1 ≤ 4 from p.isLt)
    rw [Nat.add_mul,one_mul] at hb
    omega⟩

theorem tick_index (g : Grid) (p : Fin 4) (k : Fin g.count) :
    g.tick (g.index p k).val = p.val+g.offset k := by
  change g.tick (k.val+p.val*g.count) = _
  rw [g.tick_shift]
  have hk : g.slot k.val = k := Fin.ext (Nat.mod_eq_of_lt k.isLt)
  simp [tick, hk, Nat.div_eq_of_lt k.isLt, add_comm]

end Grid

end UnitPolygonGrid

namespace UnitPolygonVisibility

/-- Counts in an outside-pole sweep. Lower edges see upper regular vertices or
reflex folds. Upper edges see the complementary events or are exposed. -/
theorem outside_count {L U l u m C R b s : ℕ}
    (hl : l + m = L) (hu : u + m = U) (hfold : C + R = 2*m)
    (heuler : C = R + 2) (hinside : L ≤ u + R)
    (houtside : U + b ≤ l + C + s) (hfit : s ≤ b) :
    U = L + 1 ∧ Odd (L + U) := by
  have h : U = L + 1 := by omega
  exact ⟨h, L, by omega⟩

/-- Counts in an inside-pole sweep. All rays meet the boundary and the lower
visibility count loses the bottom events. -/
theorem inside_count {L U l u m C R b s : ℕ}
    (hl : l + m = L) (hu : u + m = U) (hfold : C + R = 2*m)
    (heuler : C = R) (hinside : L + b ≤ u + R)
    (houtside : U ≤ l + C + s) (hbottom : 3 ≤ b) (hsky : s ≤ 3) :
    U = L + 3 ∧ Odd (L + U) := by
  have h : U = L + 3 := by omega
  exact ⟨h, L+1, by omega⟩

variable {E V T : Type*} [DecidableEq E]

/-- The edge immediately above e in a sector's stack, listed from pole to sky. -/
def above (e : E) : List E → Option E
  | [] => none
  | a :: rest => if e = a then rest.head? else above e rest

private theorem above_append_of_notMem (e : E) {xs : List E} (he : e ∉ xs)
    (ys : List E) : above e (xs ++ ys) = above e ys := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have ha : e ≠ a := by intro h; exact he (by simp [h])
    have hxs : e ∉ xs := fun h => he (List.mem_cons_of_mem _ h)
    simpa [above,ha] using ih hxs

private theorem above_mem {e f : E} {xs : List E} (h : above e xs = some f) : f ∈ xs := by
  induction xs with
  | nil => simp [above] at h
  | cons a xs ih =>
    by_cases eq : e = a
    · cases xs with
      | nil => simp [above,eq] at h
      | cons b bs => simp [above,eq] at h; simp [h]
    · exact List.mem_cons_of_mem _ (ih (by simpa only [above, if_neg eq] using h))

/-- If a persistent edge sees a change, it is the last edge of the shared
lower prefix. This proves uniqueness of the owner of a visible sweep event. -/
theorem last_of_above_change (e : E) (pre gone born post : List E)
    (hg : e ∉ gone) (hb : e ∉ born)
    (hc : above e (pre ++ gone ++ post) ≠ above e (pre ++ born ++ post)) :
    pre.getLast? = some e := by
  induction pre with
  | nil => simp only [List.nil_append, above_append_of_notMem e hg,
      above_append_of_notMem e hb] at hc
           exact (hc rfl).elim
  | cons a tail ih =>
    by_cases ha : e = a
    · subst a
      cases tail with
      | nil => rfl
      | cons b bs => simp [above] at hc
    · have htail : above e (tail ++ gone ++ post) ≠ above e (tail ++ born ++ post) := by
        simpa only [List.cons_append, above, if_neg ha] using hc
      obtain h := ih htail
      cases tail with
      | nil => simp at h
      | cons b bs => simpa using h

/-- Adjacency of sectors within an edge's angular interval, in either scan direction. -/
def Step (stack : T → List E) (left right : V → T) (e : E) (s t : T) : Prop :=
  stack s = stack t ∨ ∃ v, e ∈ stack (left v) ∧ e ∈ stack (right v) ∧
    ((s = left v ∧ t = right v) ∨ (s = right v ∧ t = left v))

/-- Ordered sector stacks. At an event the adjacent ending block is replaced
by the adjacent starting block. `tag` is the nearer incident edge on one
nonempty side of the event. Its type distinguishes the two witness classes.
`nested` is the implication of the polar nesting rule needed below. -/
structure SweepBase (E V T : Type*) [DecidableEq E] where
  stack : T → List E
  left : V → T
  right : V → T
  pre : V → List E
  gone : V → List E
  born : V → List E
  post : V → List E
  tag : V → E
  left_eq : ∀ v, stack (left v) = pre v ++ gone v ++ post v
  right_eq : ∀ v, stack (right v) = pre v ++ born v ++ post v
  gone_ends : ∀ v e, e ∈ gone v → e ∉ stack (right v)
  born_starts : ∀ v e, e ∈ born v → e ∉ stack (left v)
  tag_head : ∀ v, (∃ l, gone v = tag v :: l) ∨ (∃ l, born v = tag v :: l)
  connected : ∀ e s t, e ∈ stack s → e ∈ stack t →
    Relation.ReflTransGen (Step stack left right e) s t
  nested : ∀ e f, (∀ t, e ∈ stack t → f ∈ stack t) →
    ∀ t, e ∈ stack t → above e (stack t) ≠ some f

/-- A typed sweep. The untyped constructor below obtains these annotations
from parity of the finite radial stacks. -/
structure Sweep (E V T : Type*) [DecidableEq E] extends SweepBase E V T where
  upper : E → Bool
  alternating : ∀ t l e f r, stack t = l ++ e :: f :: r → upper e ≠ upper f

namespace Sweep
variable (S : Sweep E V T)

def Exposed (e : E) : Prop := ∀ t, e ∈ S.stack t → above e (S.stack t) = none

def owner (v : V) : Option E := (S.pre v).getLast?

theorem visible_change {e : E} (he : ¬ S.Exposed e) : ∃ v,
    e ∈ S.stack (S.left v) ∧ e ∈ S.stack (S.right v) ∧
    above e (S.stack (S.left v)) ≠ above e (S.stack (S.right v)) := by
  by_contra! hstable
  have constant {t u : T} (ht : e ∈ S.stack t) (hu : e ∈ S.stack u) :
      above e (S.stack t) = above e (S.stack u) := by
    have hwalk := S.connected e t u ht hu
    induction hwalk with
    | refl => rfl
    | tail _ hstep ih =>
      rcases hstep with eq | ⟨v,hl,hr,hv⟩
      · exact (ih (by simpa [eq] using hu)).trans (congrArg (above e) eq)
      rcases hv with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact (ih hl).trans (hstable v hl hr)
      · exact (ih hr).trans (hstable v hl hr).symm
  apply he
  intro t ht
  cases hn : above e (S.stack t) with
  | none => rfl
  | some f =>
    have hcover : ∀ u, e ∈ S.stack u → f ∈ S.stack u := by
      intro u hu
      exact above_mem ((constant ht hu).symm.trans hn)
    exact (S.nested e f hcover t ht hn).elim

omit [DecidableEq E] in
private theorem split_last {l : List E} {e : E} (h : l.getLast? = some e) :
    ∃ q, l = q ++ [e] := by
  induction l with
  | nil => simp at h
  | cons a tail ih =>
    cases tail with
    | nil => exact ⟨[], by simpa using congrArg (fun o => o.toList) h⟩
    | cons b bs =>
      obtain ⟨q,eq⟩ := ih (by simpa using h)
      exact ⟨a :: q, congrArg (a :: ·) eq⟩

/-- An unexposed edge receives a distinct, correctly typed event by looking up.
Because `owner` is a function, no event can serve two different edges. -/
theorem has_witness {e : E} (he : ¬ S.Exposed e) :
    ∃ v, S.owner v = some e ∧ S.upper e ≠ S.upper (S.tag v) := by
  obtain ⟨v,hl,hr,hc⟩ := S.visible_change he
  have hg : e ∉ S.gone v := fun h => S.gone_ends v e h hr
  have hb : e ∉ S.born v := fun h => S.born_starts v e h hl
  have ho : (S.pre v).getLast? = some e := last_of_above_change e _ _ _ _ hg hb
    (by simpa only [S.left_eq, S.right_eq] using hc)
  obtain ⟨q,hq⟩ := split_last ho
  refine ⟨v,ho,?_⟩
  rcases S.tag_head v with ⟨l,htag⟩ | ⟨l,htag⟩
  · apply S.alternating (S.left v) q e (S.tag v) (l ++ S.post v)
    simp [S.left_eq,hq,htag,List.append_assoc]
  · apply S.alternating (S.right v) q e (S.tag v) (l ++ S.post v)
    simp [S.right_eq,hq,htag,List.append_assoc]

/-- The lowest active edge changes across this genuine angular event. -/
def Bottom (v : V) : Prop := (S.stack (S.left v)).head? ≠ (S.stack (S.right v)).head?

theorem bottom_has_no_owner {v : V} (hv : S.Bottom v) : S.owner v = none := by
  unfold Bottom at hv
  unfold owner
  rw [S.left_eq, S.right_eq] at hv
  cases h : S.pre v with
  | nil => rfl
  | cons a l => simp [h] at hv

/-- In particular, a bottom switch has the type of the first edge at the pole.
The latter type is supplied from the pole's inside/outside status. -/
theorem bottom_tag {k : Bool} (head_type : ∀ t e, (S.stack t).head? = some e → S.upper e = k)
    {v : V} (hv : S.Bottom v) : S.upper (S.tag v) = k := by
  have ho := S.bottom_has_no_owner hv
  unfold owner at ho
  have hpre : S.pre v = [] := by simpa using ho
  rcases S.tag_head v with ⟨l,h⟩ | ⟨l,h⟩
  · exact head_type (S.left v) _ (by simp [S.left_eq,hpre,h])
  · exact head_type (S.right v) _ (by simp [S.right_eq,hpre,h])

abbrev Edges (k : Bool) := {e : E // S.upper e = k}
abbrev Targets (k : Bool) := {v : V // k ≠ S.upper (S.tag v)}

/-- The actual injection: every unexposed edge of either type receives a
nonbottom event in the opposite class. The owner function proves injectivity. -/
noncomputable def witnessEmbedding (k : Bool) :
    {e : S.Edges k // ¬ S.Exposed e.val} ↪ {v : S.Targets k // ¬ S.Bottom v.val} := by
  classical
  let choose (e : {e : S.Edges k // ¬ S.Exposed e.val}) : V :=
    (S.has_witness e.property).choose
  have spec (e : {e : S.Edges k // ¬ S.Exposed e.val}) :
      S.owner (choose e) = some e.val.val ∧ k ≠ S.upper (S.tag (choose e)) := by
    simpa [choose,e.val.property] using (S.has_witness e.property).choose_spec
  refine ⟨fun e => ⟨⟨choose e,(spec e).2⟩,?_⟩,?_⟩
  · intro hbot
    simpa [S.bottom_has_no_owner hbot] using (spec e).1
  · intro e f hef
    have hv : choose e = choose f := congrArg (fun w => w.val.val) hef
    have ho := (spec e).1.symm.trans (hv ▸ (spec f).1)
    exact Subtype.ext (Subtype.ext (Option.some.inj ho))

omit [DecidableEq E] in
private theorem partition (A : Type*) [Finite A] (p : A → Prop) :
    Nat.card {x // p x} + Nat.card {x // ¬ p x} = Nat.card A := by
  classical
  rw [← Nat.card_sum]
  exact Nat.card_congr (Equiv.sumCompl p)

/-- Lower or upper visibility count, including the unavailable bottom events
and the exposed edges. No visibility witnesses or injections are assumed. -/
theorem visibility_count [Finite E] [Finite V] (k : Bool) :
    Nat.card (S.Edges k) + Nat.card {v : S.Targets k // S.Bottom v.val} ≤
      Nat.card (S.Targets k) + Nat.card {e : S.Edges k // S.Exposed e.val} := by
  have h := Nat.card_le_card_of_injective (S.witnessEmbedding k) (S.witnessEmbedding k).injective
  have he := partition (S.Edges k) (fun e => S.Exposed e.val)
  have hv := partition (S.Targets k) (fun v => S.Bottom v.val)
  omega

end Sweep

/-- Only the residue class of the cusp excess is needed outside the polygon. -/
theorem outside_parity_mod_four {L U l u m C R b s : ℕ} {k : ℤ}
    (hl : l + m = L) (hu : u + m = U) (hfold : C + R = 2*m)
    (heuler : (C:ℤ) - R = 4*k + 2) (hin : L ≤ u+R)
    (hout : U+b ≤ l+C+s) (hfit : s ≤ b) : Odd (L+U) := by
  rw [Nat.odd_iff]; omega

/-- With an inside pole three exposed edges compensate the three obligatory
bottom events. The residue of the cusp excess alone suffices. -/
theorem inside_parity_mod_four {L U l u m C R b s : ℕ} {k : ℤ}
    (hl : l + m = L) (hu : u + m = U) (hfold : C + R = 2*m)
    (heuler : (C:ℤ) - R = 4*k) (hin : L+b ≤ u+R)
    (hout : U ≤ l+C+s) (hbottom : 3 ≤ b) (hsky : s ≤ 3) : Odd (L+U) := by
  rw [Nat.odd_iff]; omega

namespace Sweep
variable (S : Sweep E V T)

theorem last_of_above_none {l : List E} {e : E} (hm : e ∈ l)
    (ha : above e l = none) : l.getLast? = some e := by
  induction l with
  | nil => simp at hm
  | cons a xs ih =>
    by_cases he : e = a
    · subst a; cases xs <;> simp_all [above]
    · have hx : e ∈ xs := (List.mem_cons.mp hm).resolve_left he
      have hl := ih hx (by simpa [above, he] using ha)
      cases xs <;> simp_all

theorem exposed_is_upper
    (active : ∀ e, ∃ t, e ∈ S.stack t)
    (last_type : ∀ t e, (S.stack t).getLast? = some e → S.upper e = true)
    {e : E} (hexp : S.Exposed e) : S.upper e = true := by
  obtain ⟨t,ht⟩ := active e
  exact last_type t e (last_of_above_none ht (hexp t ht))

omit [DecidableEq E] in
private theorem card_nested {A : Type*} (P Q : A → Prop) (h : ∀ a, Q a → P a) :
    Nat.card {a : {x // P x} // Q a.val} = Nat.card {a // Q a} :=
  Nat.card_congr { toFun := fun a => ⟨a.val.val,a.property⟩
                   invFun := fun a => ⟨⟨a.val,h a.val a.property⟩,a.property⟩
                   left_inv := fun _ => rfl
                   right_inv := fun _ => rfl }

omit [DecidableEq E] in
private theorem card_nested_zero {A : Type*} (P Q : A → Prop) (h : ∀ a, Q a → ¬ P a) :
    Nat.card {a : {x // P x} // Q a.val} = 0 := by
  let : IsEmpty {a : {x // P x} // Q a.val} := ⟨fun a => h a.val.val a.property a.val.property⟩
  simp

noncomputable def edgeCount (k : Bool) := Nat.card (S.Edges k)
noncomputable def bottomCount := Nat.card {v : V // S.Bottom v}
noncomputable def skyCount := Nat.card {e : E // S.Exposed e}
/-- `k` is the type of the edge viewing these events. Thus `true` counts
regular lower vertices or convex folds, `false` regular upper or reflex folds. -/
noncomputable def regularAbove (fold : V → Prop) (k : Bool) := Nat.card {v : S.Targets k // ¬ fold v.val}
noncomputable def foldsAbove (fold : V → Prop) (k : Bool) := Nat.card {v : S.Targets k // fold v.val}

theorem counted_edges [Finite E] : S.edgeCount false + S.edgeCount true = Nat.card E := by
  simpa [edgeCount,Edges] using partition E (fun e => S.upper e = false)

/-- The four visibility inequalities specialized to the pole side and with
all unavailable and exposed events counted as finite subtypes. -/
theorem counts [Finite E] [Finite V] (fold : V → Prop) (inside : Bool)
    (active : ∀ e, ∃ t, e ∈ S.stack t)
    (last_type : ∀ t e, (S.stack t).getLast? = some e → S.upper e = true)
    (first_type : ∀ t e, (S.stack t).head? = some e → S.upper e = inside) :
    (S.edgeCount false + (if inside then S.bottomCount else 0) ≤
      S.regularAbove fold false + S.foldsAbove fold false) ∧
    (S.edgeCount true + (if inside then 0 else S.bottomCount) ≤
      S.regularAbove fold true + S.foldsAbove fold true + S.skyCount) := by
  have he {e : E} (h : S.Exposed e) := S.exposed_is_upper active last_type h
  have hb {v : V} (h : S.Bottom v) := S.bottom_tag first_type h
  have hlo := S.visibility_count false
  have hhi := S.visibility_count true
  have pfalse := partition (S.Targets false) (fun v => fold v.val)
  have ptrue := partition (S.Targets true) (fun v => fold v.val)
  have sky0 : Nat.card {e : S.Edges false // S.Exposed e.val} = 0 :=
    card_nested_zero _ _ (fun e h ex => by simp [he h] at ex)
  have sky1 : Nat.card {e : S.Edges true // S.Exposed e.val} = S.skyCount :=
    card_nested _ _ (fun e h => he h)
  rw [sky0] at hlo
  rw [sky1] at hhi
  unfold edgeCount regularAbove foldsAbove
  cases inside with
  | false =>
    have bot0 : Nat.card {v : S.Targets false // S.Bottom v.val} = 0 :=
      card_nested_zero _ _ (fun v h hne => hne (by rw [hb h]))
    have bot1 : Nat.card {v : S.Targets true // S.Bottom v.val} = S.bottomCount :=
      card_nested _ _ (fun v h => by simp [hb h])
    rw [bot0] at hlo; rw [bot1] at hhi
    simp only [Bool.false_eq_true, if_false]; omega
  | true =>
    have bot0 : Nat.card {v : S.Targets false // S.Bottom v.val} = S.bottomCount :=
      card_nested _ _ (fun v h => by simp [hb h])
    have bot1 : Nat.card {v : S.Targets true // S.Bottom v.val} = 0 :=
      card_nested_zero _ _ (fun v h hne => hne (by rw [hb h]))
    rw [bot0] at hlo; rw [bot1] at hhi
    simp only [if_true]; omega

/-- A change of edge type is exactly an angular fold. The incoming and outgoing
edge bijections follow the directed cyclic polygon, not the angular scan. -/
def Fold (incoming outgoing : V ≃ E) (v : V) : Prop :=
  S.upper (incoming v) ≠ S.upper (outgoing v)

omit [DecidableEq E] in
private theorem sum_indicator {A : Type*} [Fintype A] (P : A → Prop) [DecidablePred P] :
    (∑ a : A, if P a then 1 else 0) = Nat.card {a // P a} := by
  classical
  simp [Nat.card_eq_fintype_card,Fintype.card_subtype]

omit [DecidableEq E] in
private theorem sum_pair_indicator {A : Type*} [Fintype A] (P Q : A → Prop)
    [DecidablePred P] [DecidablePred Q] :
    (∑ a : A, if P a ∧ Q a then 1 else 0) = Nat.card {a : {x // P x} // Q a.val} := by
  rw [sum_indicator]
  exact Nat.card_congr { toFun := fun a => ⟨⟨a.val,a.property.1⟩,a.property.2⟩
                         invFun := fun a => ⟨a.val.val,a.val.property,a.property⟩
                         left_inv := fun _ => rfl
                         right_inv := fun _ => rfl }

/-- Double-count endpoints of edges of a specified type. This derives the
regular-vertex count, even when there are no folds and no angular runs. -/
theorem incidence [Finite E] [Finite V] (incoming outgoing : V ≃ E)
    (incident : ∀ v, S.tag v = incoming v ∨ S.tag v = outgoing v) (k : Bool) :
    2*S.edgeCount k = 2*S.regularAbove (S.Fold incoming outgoing) (!k) +
      S.foldsAbove (S.Fold incoming outgoing) false + S.foldsAbove (S.Fold incoming outgoing) true := by
  classical
  let : Fintype E := Fintype.ofFinite E
  let : Fintype V := Fintype.ofFinite V
  let F := S.Fold incoming outgoing
  have ec (f : V ≃ E) :
      (∑ v : V, if S.upper (f v) = k then 1 else 0) = S.edgeCount k := by
    calc
      _ = Nat.card {v : V // S.upper (f v) = k} := sum_indicator _
      _ = _ := Nat.card_congr (f.subtypeEquiv (fun _ => Iff.rfl))
  have reg : (∑ v : V, if (!k) ≠ S.upper (S.tag v) ∧ ¬ F v then 1 else 0) =
      S.regularAbove F (!k) := sum_pair_indicator _ _
  have fld (j : Bool) : (∑ v : V, if j ≠ S.upper (S.tag v) ∧ F v then 1 else 0) =
      S.foldsAbove F j := sum_pair_indicator _ _
  have local_count (v : V) :
      (if S.upper (incoming v) = k then 1 else 0) + (if S.upper (outgoing v) = k then 1 else 0) =
      2 * (if (!k) ≠ S.upper (S.tag v) ∧ ¬ F v then 1 else 0) +
      (if false ≠ S.upper (S.tag v) ∧ F v then 1 else 0) +
      (if true ≠ S.upper (S.tag v) ∧ F v then 1 else 0) := by
    rcases incident v with h | h <;> rw [h] <;>
      cases hi : S.upper (incoming v) <;> cases ho : S.upper (outgoing v) <;> cases k <;>
      simp [F,Fold,hi,ho]
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset V)) rfl (fun v _ => local_count v)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [ec,ec,reg,fld,fld] at hsum
  simpa only [two_mul] using hsum

/-- Parity of a finite radial sweep. No count of visible vertices, edge/vertex
incidence, or missing vertices is an input. The global hypotheses remaining
are the cusp residue and the two angular length bounds. -/
theorem odd_card [Finite E] [Finite V] (incoming outgoing : V ≃ E)
    (incident : ∀ v, S.tag v = incoming v ∨ S.tag v = outgoing v)
    (inside : Bool) (active : ∀ e, ∃ t, e ∈ S.stack t)
    (last_type : ∀ t e, (S.stack t).getLast? = some e → S.upper e = true)
    (first_type : ∀ t e, (S.stack t).head? = some e → S.upper e = inside)
    (cusp : ∃ z : ℤ, (S.foldsAbove (S.Fold incoming outgoing) true : ℤ) -
      S.foldsAbove (S.Fold incoming outgoing) false = 4*z + (if inside then 0 else 2))
    (width : if inside then 3 ≤ S.bottomCount ∧ S.skyCount ≤ 3 else S.skyCount ≤ S.bottomCount) :
    Odd (Nat.card E) := by
  obtain ⟨z,hz⟩ := cusp
  obtain ⟨hl,hu⟩ := S.counts (S.Fold incoming outgoing) inside active last_type first_type
  have il := S.incidence incoming outgoing incident false
  have iu := S.incidence incoming outgoing incident true
  rw [← S.counted_edges,Nat.odd_iff]
  cases inside <;> simp at hl hu il iu hz width <;> omega

end Sweep
/-- Two sectors adjacent across a genuine change, or carrying identical lists
across an auxiliary ray. -/
def Link (stack : T → List E) (left right : V → T) (a b : T) : Prop :=
  stack a = stack b ∨ ∃ v, (a = left v ∧ b = right v) ∨ (a = right v ∧ b = left v)

/-- No orientation or lower/upper types are part of this input. -/
structure RawSweep (E V T : Type*) [DecidableEq E] extends SweepBase E V T where
  distinct_edges : ∀ t, (stack t).Nodup
  active : ∀ e, ∃ t, e ∈ stack t
  shape : ∀ v, ((gone v).length = 1 ∧ (born v).length = 1) ∨
    ((gone v).length = 2 ∧ (born v).length = 0) ∨
    ((gone v).length = 0 ∧ (born v).length = 2)
  circle : ∀ s t, Relation.ReflTransGen (Link stack left right) s t

/-- Number of entries beyond the first occurrence of the target edge. -/
def aboveCount (e : E) : List E → ℕ
  | [] => 0
  | a :: rest => if e = a then rest.length else aboveCount e rest

private theorem aboveCount_skip (e : E) {pre : List E} (hm : e ∉ pre) (post : List E) :
    aboveCount e (pre ++ post) = aboveCount e post := by
  induction pre with
  | nil => rfl
  | cons a pre ih =>
    have ha : e ≠ a := by intro h; exact hm (by simp [h])
    have hp : e ∉ pre := fun h => hm (List.mem_cons_of_mem _ h)
    simpa only [List.cons_append, aboveCount, if_neg ha] using ih hp

private theorem parity_splice (e : E) (pre gone born post : List E)
    (hg : e ∉ gone) (hb : e ∉ born) (hlen : gone.length%2 = born.length%2) :
    aboveCount e (pre ++ gone ++ post)%2 = aboveCount e (pre ++ born ++ post)%2 := by
  induction pre with
  | nil => simp only [List.nil_append,aboveCount_skip e hg,aboveCount_skip e hb]
  | cons a pre ih =>
    by_cases ha : e = a
    · simp only [List.cons_append,aboveCount,if_pos ha,List.length_append]; omega
    · simpa only [List.cons_append,aboveCount,if_neg ha] using ih

namespace RawSweep
variable (S : RawSweep E V T)

theorem splice_parity (v : V) : (S.gone v).length % 2 = (S.born v).length % 2 := by
  rcases S.shape v with ⟨h,g⟩ | ⟨h,g⟩ | ⟨h,g⟩ <;> simp [h,g]

theorem rank_parity {e : E} {s t : T} (hs : e ∈ S.stack s) (ht : e ∈ S.stack t) :
    aboveCount e (S.stack s)%2 = aboveCount e (S.stack t)%2 := by
  have one (v : V) (hl : e ∈ S.stack (S.left v)) (hr : e ∈ S.stack (S.right v)) :
      aboveCount e (S.stack (S.left v))%2 = aboveCount e (S.stack (S.right v))%2 := by
    rw [S.left_eq,S.right_eq]
    exact parity_splice _ _ _ _ _ (fun h => S.gone_ends v e h hr)
      (fun h => S.born_starts v e h hl) (S.splice_parity v)
  induction S.connected e s t hs ht with
  | refl => rfl
  | tail _ step ih =>
    rcases step with eq | ⟨v,hl,hr,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact (ih (by simpa [eq] using ht)).trans (congrArg (fun l => aboveCount e l % 2) eq)
    · exact (ih hl).trans (one v hl hr)
    · exact (ih hr).trans (one v hl hr).symm

theorem sector_parity (s t : T) : (S.stack s).length%2 = (S.stack t).length%2 := by
  have one (v : V) : (S.stack (S.left v)).length%2 = (S.stack (S.right v)).length%2 := by
    have hv := S.splice_parity v
    rw [S.left_eq,S.right_eq]; simp only [List.length_append]; omega
  induction S.circle s t with
  | refl => rfl
  | tail _ step ih =>
    rcases step with eq | ⟨v,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact ih.trans (congrArg (fun l : List E => l.length % 2) eq)
    · exact ih.trans (one v)
    · exact ih.trans (one v).symm

noncomputable def upperType (e : E) : Bool :=
  decide (aboveCount e (S.stack (S.active e).choose)%2 = 0)

theorem upperType_at {e : E} {t : T} (ht : e ∈ S.stack t) :
    S.upperType e = decide (aboveCount e (S.stack t)%2 = 0) := by
  unfold upperType
  rw [S.rank_parity (S.active e).choose_spec ht]

private theorem rank_at {t : T} {pre post : List E} {e : E}
    (eq : S.stack t = pre ++ e :: post) : S.upperType e = decide (post.length%2 = 0) := by
  have hd := S.distinct_edges t
  rw [eq,List.nodup_append] at hd
  have hn : e ∉ pre := fun hm => hd.2.2 e hm e (by simp) rfl
  rw [S.upperType_at (t:=t) (by simp [eq]),eq,aboveCount_skip e hn]
  simp [aboveCount]

noncomputable def typed : Sweep E V T where
  toSweepBase := S.toSweepBase
  upper := S.upperType
  alternating := by
    intro t l e f r h
    have he := S.rank_at h
    have hf := S.rank_at (t:=t) (pre:=l++[e]) (e:=f) (post:=r) (by simpa using h)
    rw [he,hf]; simp only [List.length_cons]
    by_cases heven : r.length%2 = 0
    · have odd : (r.length+1)%2 ≠ 0 := by omega
      simp [heven,odd]
    · have odd : (r.length+1)%2 = 0 := by omega
      simp [heven,odd]

/-- The ground is inside exactly when every stack has odd size. -/
def inside (anchor : T) : Bool := decide ((S.stack anchor).length%2 = 1)

theorem last_type {t : T} {e : E} (h : (S.stack t).getLast? = some e) :
    S.typed.upper e = true := by
  obtain ⟨l,he⟩ := Sweep.split_last h
  exact S.rank_at (post:=[]) he

theorem first_type (anchor : T) {t : T} {e : E} (h : (S.stack t).head? = some e) :
    S.typed.upper e = S.inside anchor := by
  obtain ⟨l,he⟩ : ∃ l, S.stack t = e::l := by
    cases hr : S.stack t with
    | nil => simp [hr] at h
    | cons a l => exact ⟨l,by simpa [hr] using congrArg (fun z : Option E => z.toList ++ l) h⟩
  have hpar := S.sector_parity anchor t
  rw [he,List.length_cons] at hpar
  change S.upperType e = _
  rw [S.rank_at (t:=t) (pre:=[]) he]
  unfold inside
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]; omega

omit [DecidableEq E] in
/-- A cyclic list of chambers supplies the global connectivity field. Extra
quarter-turn events may be supplied as equal neighboring stacks. -/
theorem circle_of_cyclic_links {N : ℕ} [NeZero N] (stack : Fin N → List E)
    (left right : V → Fin N)
    (adj : ∀ i, Link stack left right i (finRotate N i)) (i j : Fin N) :
    Relation.ReflTransGen (Link stack left right) i j := by
  have walk (k : ℕ) : Relation.ReflTransGen (Link stack left right) i ((finRotate N)^[k] i) := by
    induction k with
    | zero => exact .refl
    | succ k ih => simpa only [Function.iterate_succ',Function.comp_apply] using ih.tail (adj _)
  let d : Fin N := j-i
  have reach : (finRotate N)^[d.val] i = j := by
    rw [← finCycle_eq_finRotate_iterate,finCycle_apply]; dsimp [d]; abel
  simpa only [reach] using walk d.val

/-- The type of a vertex's nearer incident edge in the pole-to-sky order.
The binary ground correction makes convex folds exactly the even augmented
prefix lengths, as used by the finite band-permutation calculation. -/
theorem tag_type (anchor : T) (v : V) : S.typed.upper (S.tag v) =
    decide (((S.pre v).length + (S.inside anchor).toNat)%2 = 1) := by
  have local_type (t : T) (l : List E) (eq : S.stack t = S.pre v ++ S.tag v :: l) :
      S.typed.upper (S.tag v) = decide (((S.pre v).length + (S.inside anchor).toNat)%2 = 1) := by
    have hpar := S.sector_parity anchor t
    rw [eq,List.length_append,List.length_cons] at hpar
    change S.upperType (S.tag v) = _
    rw [S.rank_at eq]; unfold inside
    apply Bool.eq_iff_iff.mpr
    by_cases h : (S.stack anchor).length%2 = 1 <;> simp [h] <;> omega
  rcases S.tag_head v with ⟨l,h⟩ | ⟨l,h⟩
  · apply local_type (S.left v) (l++S.post v); simp [S.left_eq,h,List.append_assoc]
  · apply local_type (S.right v) (l++S.post v); simp [S.right_eq,h,List.append_assoc]

def Double (v : V) : Prop := (S.gone v).length ≠ 1

/-- Each actual cyclic edge occurs at two adjacent polygon vertices. At one
vertex the two changed edges are its incoming and outgoing polygon edges. -/
def Incident (incoming outgoing : V ≃ E) : Prop := ∀ v e,
  (e ∈ S.gone v ∨ e ∈ S.born v) ↔ e = incoming v ∨ e = outgoing v

theorem tag_incident {incoming outgoing : V ≃ E} (hi : S.Incident incoming outgoing) (v : V) :
    S.tag v = incoming v ∨ S.tag v = outgoing v := by
  apply (hi v _).mp
  rcases S.tag_head v with ⟨l,h⟩ | ⟨l,h⟩
  · exact Or.inl (by simp [h])
  · exact Or.inr (by simp [h])

private theorem list_two {A : Type*} {l : List A} (h : l.length = 2) : ∃ a b, l = [a,b] := by
  cases l with
  | nil => simp at h
  | cons a l =>
    have h1 : l.length = 1 := by simpa using h
    obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp h1
    exact ⟨a,b,rfl⟩

/-- The splice-shape and the two distinct incident polygon edges determine
whether the event reverses its angular direction. -/
theorem fold_iff_double {incoming outgoing : V ≃ E} (hi : S.Incident incoming outgoing)
    (ne : ∀ v, incoming v ≠ outgoing v) (v : V) :
    S.typed.Fold incoming outgoing v ↔ S.Double v := by
  have hi' := (hi v _).mpr (Or.inl (rfl : incoming v = incoming v))
  have ho' := (hi v _).mpr (Or.inr (rfl : outgoing v = outgoing v))
  have two (t : T) (a b : E) (h : S.stack t = S.pre v ++ a::b::S.post v)
      (hx : incoming v = a ∨ incoming v = b) (hy : outgoing v = a ∨ outgoing v = b) :
      S.typed.Fold incoming outgoing v := by
    have hd := S.typed.alternating t (S.pre v) a b (S.post v) h
    unfold Sweep.Fold
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact (ne v (hx.trans hy.symm)).elim
    · simpa only [hx,hy] using hd
    · simpa only [hx,hy] using hd.symm
    · exact (ne v (hx.trans hy.symm)).elim
  rcases S.shape v with ⟨hg,hb⟩ | ⟨hg,hb⟩ | ⟨hg,hb⟩
  · obtain ⟨a,ha⟩ := List.length_eq_one_iff.mp hg
    obtain ⟨b,hb'⟩ := List.length_eq_one_iff.mp hb
    have h1 := S.rank_at (t:=S.left v) (pre:=S.pre v) (e:=a) (post:=S.post v)
      (by simp [S.left_eq,ha,List.append_assoc])
    have h2 := S.rank_at (t:=S.right v) (pre:=S.pre v) (e:=b) (post:=S.post v)
      (by simp [S.right_eq,hb',List.append_assoc])
    simp only [ha,hb',List.mem_singleton] at hi' ho'
    simp [Double,hg,Sweep.Fold]
    change S.upperType (incoming v) = S.upperType (outgoing v)
    rcases hi' with h | h <;> rcases ho' with g | g <;> simp [h,g,h1,h2]
  · obtain ⟨a,b,h⟩ := list_two hg
    have hnil : S.born v = [] := by simpa using hb
    have hw := two (S.left v) a b (by simp [S.left_eq,h,List.append_assoc])
      (by simpa [h,hnil] using hi') (by simpa [h,hnil] using ho')
    simp [Double,hg,hw]
  · obtain ⟨a,b,h⟩ := list_two hb
    have hnil : S.gone v = [] := by simpa using hg
    have hw := two (S.right v) a b (by simp [S.right_eq,h,List.append_assoc])
      (by simpa [h,hnil] using hi') (by simpa [h,hnil] using ho')
    simp [Double,hg,hw]

/-- `true` counts convex folds (even augmented prefix), `false` reflex folds. -/
noncomputable def foldCount (anchor : T) (k : Bool) := Nat.card {v : V // S.Double v ∧
  ((S.pre v).length + (S.inside anchor).toNat)%2 = (!k).toNat}

theorem folds_eq {incoming outgoing : V ≃ E} (hi : S.Incident incoming outgoing)
    (hne : ∀ v, incoming v ≠ outgoing v) (anchor : T) (k : Bool) :
    S.typed.foldsAbove (S.typed.Fold incoming outgoing) k = S.foldCount anchor k := by
  have tag (v : V) : k ≠ S.typed.upper (S.tag v) ↔
      ((S.pre v).length + (S.inside anchor).toNat)%2 = (!k).toNat := by
    rw [S.tag_type anchor v]; cases k <;> simp
  exact Nat.card_congr {
    toFun := fun v => ⟨v.val.val,(S.fold_iff_double hi hne _).mp v.property,(tag _).mp v.val.property⟩
    invFun := fun v => ⟨⟨v.val,(tag _).mpr v.property.2⟩,(S.fold_iff_double hi hne _).mpr v.property.1⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

/-- Parity theorem on structurally untyped radial stacks. The fold counts in
the congruence are obtained by examining only the block sizes and the rank
of the changing pair. -/
theorem odd_card [Finite E] [Finite V] (incoming outgoing : V ≃ E)
    (hi : S.Incident incoming outgoing) (hne : ∀ v, incoming v ≠ outgoing v) (anchor : T)
    (cusp : S.foldCount anchor true %4 =
      (S.foldCount anchor false + (if S.inside anchor then 0 else 2))%4)
    (width : if S.inside anchor then 3 ≤ S.typed.bottomCount ∧ S.typed.skyCount ≤ 3
      else S.typed.skyCount ≤ S.typed.bottomCount) : Odd (Nat.card E) := by
  apply S.typed.odd_card incoming outgoing (S.tag_incident hi) (S.inside anchor) S.active
    (fun _ _ h => S.last_type h) (fun _ _ h => S.first_type anchor h) _ width
  rw [S.folds_eq hi hne anchor true,S.folds_eq hi hne anchor false]
  cases h : S.inside anchor <;> simp [h] at cusp ⊢
  · refine ⟨(↑(S.foldCount anchor true / 4) : ℤ) - ↑((S.foldCount anchor false+2)/4),?_⟩
    omega
  · refine ⟨(↑(S.foldCount anchor true / 4) : ℤ) - ↑(S.foldCount anchor false/4),?_⟩
    omega

omit [DecidableEq E] in
/-- An edge covering consecutive sectors of a cyclic scan has the connected
support demanded by `SweepBase`. Its start and length may depend on the edge. -/
theorem connected_of_cyclic_arc {N : ℕ} [NeZero N] (stack : Fin N → List E)
    (left right : V → Fin N) (link : ∀ i, Link stack left right i (finRotate N i))
    (e : E) (start : Fin N) (width : ℕ)
    (arc : ∀ t, e ∈ stack t ↔ ∃ k < width, (finRotate N)^[k] start = t)
    (s t : Fin N) (hs : e ∈ stack s) (ht : e ∈ stack t) :
    Relation.ReflTransGen (Step stack left right e) s t := by
  have at_k (k : ℕ) (hk : k < width) := (arc _).mpr ⟨k,hk,rfl⟩
  have fwd {a b : Fin N} (ha : e ∈ stack a) (hb : e ∈ stack b)
      (hh : Link stack left right a b) : Step stack left right e a b := by
    rcases hh with h | ⟨v,h | h⟩
    · exact Or.inl h
    · obtain ⟨rfl,rfl⟩ := h; exact Or.inr ⟨v,ha,hb,Or.inl ⟨rfl,rfl⟩⟩
    · obtain ⟨rfl,rfl⟩ := h; exact Or.inr ⟨v,hb,ha,Or.inr ⟨rfl,rfl⟩⟩
  have rev {a b : Fin N} (hh : Step stack left right e a b) : Step stack left right e b a := by
    rcases hh with eq | ⟨v,hl,hr,h | h⟩
    · exact Or.inl eq.symm
    · exact Or.inr ⟨v,hl,hr,Or.inr ⟨h.2,h.1⟩⟩
    · exact Or.inr ⟨v,hl,hr,Or.inl ⟨h.2,h.1⟩⟩
  have walk (k : ℕ) (hk : k < width) :
      Relation.ReflTransGen (Step stack left right e) start ((finRotate N)^[k] start) ∧
      Relation.ReflTransGen (Step stack left right e) ((finRotate N)^[k] start) start := by
    induction k with
    | zero => exact ⟨.refl,.refl⟩
    | succ k ih =>
      have prev := ih (by omega)
      have next := fwd (at_k k (by omega)) (at_k (k+1) hk)
        (by simpa only [Function.iterate_succ',Function.comp_apply] using link ((finRotate N)^[k] start))
      exact ⟨prev.1.tail next,prev.2.head (rev next)⟩
  obtain ⟨i,hi,rfl⟩ := (arc s).mp hs
  obtain ⟨j,hj,rfl⟩ := (arc t).mp ht
  exact (walk i hi).2.trans (walk j hj).1

private theorem above_lt {r : E → ℝ} {e f : E} {l : List E}
    (ord : l.Pairwise (fun x y => r x < r y)) (h : above e l = some f) : r e < r f := by
  induction l with
  | nil => simp [above] at h
  | cons a tail ih =>
    obtain ⟨lt,hr⟩ := List.pairwise_cons.mp ord
    by_cases ha : e = a
    · subst a
      cases tail with
      | nil => simp [above] at h
      | cons b bs => simp [above] at h; subst b; exact lt _ (by simp)
    · exact ih hr (by simpa [above,ha] using h)

/-- A radius-sorted sector list satisfies `SweepBase.nested` as soon as a
containing edge is geometrically closer throughout the smaller interval. -/
theorem nesting_of_sorted_radii (stack : T → List E) (radius : T → E → ℝ)
    (ord : ∀ t, (stack t).Pairwise (fun x y => radius t x < radius t y))
    (inside : ∀ e f, e ≠ f → (∀ t, e ∈ stack t → f ∈ stack t) →
      ∀ t, e ∈ stack t → radius t f < radius t e) :
    ∀ e f, (∀ t, e ∈ stack t → f ∈ stack t) → ∀ t, e ∈ stack t → above e (stack t) ≠ some f := by
  intro e f cover t ht h
  have hf := above_lt (ord t) h
  have ne : e ≠ f := by intro he; subst f; exact lt_irrefl _ hf
  exact (not_lt_of_gt hf) (inside e f ne cover t ht)

end RawSweep
end UnitPolygonVisibility

/-! Finite radial sorting across an isolated angular event. `height` gives
radii at the event ray itself. Distinct incident branches can tie only at the
single vertex radius `level`. -/
namespace UnitPolygonSplice

variable {E : Type*}

noncomputable def below (height : E → ℝ) (level : ℝ) (l : List E) :=
  l.filter (fun e => decide (height e < level))
noncomputable def atLevel (height : E → ℝ) (level : ℝ) (l : List E) :=
  l.filter (fun e => decide (height e = level))
noncomputable def beyond (height : E → ℝ) (level : ℝ) (l : List E) :=
  l.filter (fun e => decide (level < height e))

def EventOrdered (height : E → ℝ) (level : ℝ) (l : List E) : Prop :=
  l.Pairwise fun a b => height a < height b ∨ height a = level ∧ height b = level

/-- The equal-height sublist is one contiguous block. -/
theorem split_at_event (height : E → ℝ) (level : ℝ) (l : List E)
    (ord : EventOrdered height level l) :
    l = below height level l ++ atLevel height level l ++ beyond height level l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨hx,ht⟩ := List.pairwise_cons.mp ord
    have dec := ih ht
    rcases lt_trichotomy (height a) level with ha | ha | ha
    · simpa [below,atLevel,beyond,ha,ha.ne,not_lt_of_ge ha.le] using congrArg (a::·) dec
    · have noLower : below height level l = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro e he
        have hle : level ≤ height e := (hx e he).elim (fun h => ha ▸ h.le) (fun h => h.2.ge)
        simp [not_lt_of_ge hle]
      rw [noLower,List.nil_append] at dec
      change l.filter (fun e => decide (height e < level)) = [] at noLower
      simpa [below,atLevel,beyond,ha,noLower] using congrArg (a::·) dec
    · have far (e : E) (he : e ∈ l) : level < height e := by
        rcases hx e he with h | h
        · exact ha.trans h
        · exact (ha.ne' h.1).elim
      have noLower : below height level l = [] := by
        apply List.filter_eq_nil_iff.mpr; intro e he; simp [not_lt_of_ge (far e he).le]
      have noEqual : atLevel height level l = [] := by
        apply List.filter_eq_nil_iff.mpr; intro e he; simp [(far e he).ne']
      rw [noLower,noEqual,List.nil_append,List.nil_append] at dec
      change l.filter (fun e => decide (height e < level)) = [] at noLower
      change l.filter (fun e => decide (height e = level)) = [] at noEqual
      simpa [below,atLevel,beyond,ha,ha.ne',not_lt_of_ge ha.le,noLower,noEqual] using congrArg (a::·) dec

private theorem strict_filtered {height : E → ℝ} {level : ℝ} {p : E → Bool}
    (off : ∀ e, p e = true → height e ≠ level) (l : List E) (ord : EventOrdered height level l) :
    (l.filter p).Pairwise fun a b => height a < height b := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨hx,ht⟩ := List.pairwise_cons.mp ord
    cases hp : p a with
    | false => simpa [hp] using ih ht
    | true =>
      simp only [List.filter_cons,hp,if_true,List.pairwise_cons]
      refine ⟨?_,ih ht⟩
      intro b hb
      obtain h | h := hx b (List.mem_filter.mp hb).1
      · exact h
      · exact (off a hp h.1).elim

private theorem same_filter {height : E → ℝ} {level : ℝ} {p : E → Bool}
    (off : ∀ e, p e = true → height e ≠ level) {l r : List E}
    (hl : EventOrdered height level l) (hr : EventOrdered height level r)
    (same : ∀ e, height e ≠ level → (e ∈ l ↔ e ∈ r)) : l.filter p = r.filter p := by
  have sl := strict_filtered off l hl
  have sr := strict_filtered off r hr
  have nodup_left : (l.filter p).Nodup := by
    change (l.filter p).Pairwise (fun a b => a ≠ b)
    apply sl.imp; intro a b h eq; subst b; exact lt_irrefl _ h
  have nodup_right : (r.filter p).Nodup := by
    change (r.filter p).Pairwise (fun a b => a ≠ b)
    apply sr.imp; intro a b h eq; subst b; exact lt_irrefl _ h
  have perm : (l.filter p).Perm (r.filter p) := by
    apply (List.perm_ext_iff_of_nodup nodup_left nodup_right).mpr
    intro e; simp only [List.mem_filter]
    exact ⟨fun ⟨h,he⟩ => ⟨(same e (off e he)).mp h,he⟩,
           fun ⟨h,he⟩ => ⟨(same e (off e he)).mpr h,he⟩⟩
  exact perm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ => (lt_asymm h₁ h₂).elim) sl sr

/-- Geometric order at the event, together with unchanged active membership
away from its vertex radius, produces both list splice equations. -/
theorem splice_of_sorted_limits (height : E → ℝ) (level : ℝ) (l r : List E)
    (hl : EventOrdered height level l) (hr : EventOrdered height level r)
    (same : ∀ e, height e ≠ level → (e ∈ l ↔ e ∈ r)) :
    l = below height level l ++ atLevel height level l ++ beyond height level l ∧
    r = below height level l ++ atLevel height level r ++ beyond height level l := by
  have lo : below height level l = below height level r :=
    same_filter (p:= fun e => decide (height e < level))
      (fun _ he => (of_decide_eq_true he).ne) hl hr same
  have hi : beyond height level l = beyond height level r :=
    same_filter (p:= fun e => decide (level < height e))
      (fun _ he => (of_decide_eq_true he).ne') hl hr same
  exact ⟨split_at_event _ _ _ hl,(by rw [lo,hi]; exact split_at_event _ _ _ hr)⟩

end UnitPolygonSplice

namespace UnitPolygonVisibility

open UnitPolygonSplice

variable {E V T : Type*} [DecidableEq E]

/-- All the data in this table are read from radii at chamber samples, or
from their common limits at a vertex ray. No stack-splice conclusions are
part of the input. -/
structure RadialTable (E V T : Type*) [DecidableEq E] where
  stack : T → List E
  left : V → T
  right : V → T
  incoming : V ≃ E
  outgoing : V ≃ E
  distinct_incident : ∀ v, incoming v ≠ outgoing v
  radius : T → E → ℝ
  eventRadius : V → E → ℝ
  vertexRadius : V → ℝ
  strict_chamber : ∀ t, (stack t).Pairwise fun a b => radius t a < radius t b
  ordered_left : ∀ v, EventOrdered (eventRadius v) (vertexRadius v) (stack (left v))
  ordered_right : ∀ v, EventOrdered (eventRadius v) (vertexRadius v) (stack (right v))
  same_away : ∀ v e, eventRadius v e ≠ vertexRadius v → (e ∈ stack (left v) ↔ e ∈ stack (right v))
  single_side : ∀ v e, e ∈ stack (left v) → e ∈ stack (right v) → eventRadius v e ≠ vertexRadius v
  at_vertex : ∀ v e, ((e ∈ stack (left v) ∨ e ∈ stack (right v)) ∧ eventRadius v e = vertexRadius v) ↔
      e = incoming v ∨ e = outgoing v
  nested_order : ∀ e f, e ≠ f → (∀ t, e ∈ stack t → f ∈ stack t) →
      ∀ t, e ∈ stack t → radius t f < radius t e
  active : ∀ e, ∃ t, e ∈ stack t
  connected : ∀ e s t, e ∈ stack s → e ∈ stack t → Relation.ReflTransGen (Step stack left right e) s t
  circle : ∀ s t, Relation.ReflTransGen (Link stack left right) s t

namespace RadialTable
variable (D : RadialTable E V T)

noncomputable def pre (v : V) := below (D.eventRadius v) (D.vertexRadius v) (D.stack (D.left v))
noncomputable def gone (v : V) := atLevel (D.eventRadius v) (D.vertexRadius v) (D.stack (D.left v))
noncomputable def born (v : V) := atLevel (D.eventRadius v) (D.vertexRadius v) (D.stack (D.right v))
noncomputable def post (v : V) := beyond (D.eventRadius v) (D.vertexRadius v) (D.stack (D.left v))

private theorem strict_nodup (t : T) : (D.stack t).Nodup := by
  change (D.stack t).Pairwise (fun a b => a ≠ b)
  apply (D.strict_chamber t).imp; intro a b h eq; subst b; exact lt_irrefl _ h

private theorem membership (v : V) (e : E) : (e ∈ D.gone v ∨ e ∈ D.born v) ↔
    e = D.incoming v ∨ e = D.outgoing v := by
  rw [← D.at_vertex]
  simp only [gone,born,atLevel,List.mem_filter,decide_eq_true_eq]
  tauto

private theorem shape_length (v : V) : (D.gone v).length + (D.born v).length = 2 := by
  have h1 : (D.gone v).Nodup := (D.strict_nodup _).filter _
  have h2 : (D.born v).Nodup := (D.strict_nodup _).filter _
  have h12 : (D.gone v ++ D.born v).Nodup := by
    apply List.nodup_append.mpr; refine ⟨h1,h2,?_⟩
    intro e he f hf eq; subst f
    simp only [gone,born,atLevel,List.mem_filter,decide_eq_true_eq] at he hf
    exact D.single_side v e he.1 hf.1 he.2
  have h3 : [D.incoming v,D.outgoing v].Nodup := by simp [D.distinct_incident v]
  have perm : (D.gone v ++ D.born v).Perm [D.incoming v,D.outgoing v] := by
    apply (List.perm_ext_iff_of_nodup h12 h3).mpr; intro e
    simpa using D.membership v e
  simpa using perm.length_eq

noncomputable def tag (v : V) : E := ((D.gone v ++ D.born v).head?).getD (D.incoming v)

private theorem tag_head (v : V) : (∃ l, D.gone v = D.tag v :: l) ∨ (∃ l, D.born v = D.tag v :: l) := by
  have h := D.shape_length v
  cases g : D.gone v with
  | cons a l => exact Or.inl ⟨l,by simp [tag,g]⟩
  | nil =>
    cases b : D.born v with
    | nil => simp [g,b] at h
    | cons a l => exact Or.inr ⟨l,by simp [tag,g,b]⟩

/-- Deterministic untyped sweep obtained by cutting the sorted stacks at the
radius of each angular event. Shapes and the two incidences are derived. -/
noncomputable def raw : RawSweep E V T where
  stack := D.stack
  left := D.left
  right := D.right
  pre := D.pre
  gone := D.gone
  born := D.born
  post := D.post
  tag := D.tag
  left_eq := fun v => (splice_of_sorted_limits _ _ _ _ (D.ordered_left v) (D.ordered_right v) (D.same_away v)).1
  right_eq := fun v => (splice_of_sorted_limits _ _ _ _ (D.ordered_left v) (D.ordered_right v) (D.same_away v)).2
  gone_ends := by
    intro v e he hright
    simp only [gone,atLevel,List.mem_filter,decide_eq_true_eq] at he
    exact D.single_side v e he.1 hright he.2
  born_starts := by
    intro v e he hleft
    simp only [born,atLevel,List.mem_filter,decide_eq_true_eq] at he
    exact D.single_side v e hleft he.1 he.2
  tag_head := D.tag_head
  connected := D.connected
  nested := RawSweep.nesting_of_sorted_radii D.stack D.radius D.strict_chamber D.nested_order
  distinct_edges := D.strict_nodup
  active := D.active
  circle := D.circle
  shape := by intro v; have h := D.shape_length v; omega

theorem incident : D.raw.Incident D.incoming D.outgoing := D.membership

theorem odd_card [Finite E] [Finite V] (anchor : T)
    (cusp : D.raw.foldCount anchor true %4 =
      (D.raw.foldCount anchor false + (if D.raw.inside anchor then 0 else 2))%4)
    (width : if D.raw.inside anchor then 3 ≤ D.raw.typed.bottomCount ∧ D.raw.typed.skyCount ≤ 3
      else D.raw.typed.skyCount ≤ D.raw.typed.bottomCount) : Odd (Nat.card E) :=
  D.raw.odd_card D.incoming D.outgoing D.incident D.distinct_incident anchor cusp width

end RadialTable
end UnitPolygonVisibility

namespace UnitPolygonBudget

open Finset

variable {E T : Type*} [DecidableEq E] [DecidableEq T] [Fintype T]

/-- If each edge exposed to the sky covers more than one quarter of the sectors,
their pairwise disjoint sector sets fit at most three such edges. The first
inequality retains the information needed when some rays miss the polygon. -/
theorem exposed_budget (A : E → Finset T) (sky : Finset E) {q : ℕ}
    (htotal : Fintype.card T = 4 * q)
    (hwidth : ∀ e ∈ sky, q < (A e).card)
    (hdisj : (sky : Set E).PairwiseDisjoint A) :
    sky.card * (q + 1) ≤ (sky.biUnion A).card ∧ sky.card ≤ 3 := by
  classical
  have hsum : sky.card * (q + 1) ≤ (sky.biUnion A).card := by
    rw [Finset.card_biUnion hdisj]
    simpa using Finset.sum_le_sum (s := sky) (f := fun _ => q+1)
      (g := fun e => (A e).card) (fun e he => hwidth e he)
  refine ⟨hsum, ?_⟩
  have hcap := Finset.card_le_univ (sky.biUnion A)
  rw [htotal] at hcap
  by_contra! hmany
  have := Nat.mul_le_mul_right (q+1) (show 4 ≤ sky.card by omega)
  omega

/-- The sectors seen under a family of bottom edges occupy fewer than two
quarters per edge. -/
theorem bottom_cover_budget (A : E → Finset T) (bottom : Finset E)
    (sector : Finset T) {q : ℕ} (hq : 0 < q)
    (hwidth : ∀ e ∈ bottom, (A e).card < 2*q)
    (hcover : sector ⊆ bottom.biUnion A) :
    sector.card ≤ bottom.card * (2*q - 1) := by
  calc
    sector.card ≤ (bottom.biUnion A).card := Finset.card_le_card hcover
    _ ≤ ∑ e ∈ bottom, (A e).card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ bottom, (2*q - 1) :=
      Finset.sum_le_sum (fun e he => by have := hwidth e he; omega)
    _ = _ := by simp

/-- With full angular support at least three different edges appear bottommost. -/
theorem full_bottom_budget (A : E → Finset T) (bottom : Finset E) {q : ℕ}
    (hq : 0 < q) (htotal : Fintype.card T = 4*q)
    (hwidth : ∀ e ∈ bottom, (A e).card < 2*q)
    (hcover : Finset.univ ⊆ bottom.biUnion A) :
    3 ≤ bottom.card := by
  have h := bottom_cover_budget A bottom univ hq hwidth hcover
  rw [Finset.card_univ, htotal] at h
  by_contra! hsmall
  have := Nat.mul_le_mul_right (2*q-1) (show bottom.card ≤ 2 by omega)
  omega

/-- With an empty sector, the bottom labels include one extra value for the
empty ray. Together there are enough labels to cover all exposed edges. -/
theorem partial_bottom_budget (A : E → Finset T) (bottom sky : Finset E)
    {q : ℕ} (hq : 0 < q) (htotal : Fintype.card T = 4*q)
    (hbottom : ∀ e ∈ bottom, (A e).card < 2*q)
    (hsky : ∀ e ∈ sky, q < (A e).card)
    (hdisj : (sky : Set E).PairwiseDisjoint A)
    (hcover : sky.biUnion A ⊆ bottom.biUnion A) :
    sky.card ≤ bottom.card + 1 := by
  obtain ⟨hlo, hthree⟩ := exposed_budget A sky htotal hsky hdisj
  have hhi := bottom_cover_budget A bottom (sky.biUnion A) hq hbottom hcover
  by_contra! h
  have hb : bottom.card ≤ 1 := by omega
  have hcross := hlo.trans hhi
  have hmany := Nat.mul_le_mul_right (q+1)
    (show bottom.card + 2 ≤ sky.card by omega)
  have hbound := hmany.trans hcross
  interval_cases hn : bottom.card <;> simp only [hn, Nat.zero_add, Nat.zero_mul,
    Nat.one_mul] at hbound <;> omega

/-- On a cyclic list that takes at least two values, every attained value
occurs immediately before a change. This includes the empty-ray label. -/
theorem card_labels_le_changes {α : Type*} [DecidableEq α] {N : ℕ} [NeZero N]
    (label : Fin N → α) (hne : ∃ a b, label a ≠ label b) :
    (univ.image label).card ≤
      (univ.filter fun i => label i ≠ label (finRotate N i)).card := by
  classical
  let changes := univ.filter fun i => label i ≠ label (finRotate N i)
  have subset : univ.image label ⊆ changes.image label := by
    intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    by_contra h
    have step (j : Fin N) (hj : label j = label i) :
        label (finRotate N j) = label i := by
      by_contra hbad
      have hmem : j ∈ changes := by simpa [changes, hj] using Ne.symm hbad
      exact h (Finset.mem_image.mpr ⟨j, hmem, hj⟩)
    have walk (k : ℕ) : label ((finRotate N)^[k] i) = label i := by
      induction k with
      | zero => rfl
      | succ k ih => simpa only [Function.iterate_succ', Function.comp_apply] using step _ ih
    have all (j : Fin N) : label j = label i := by
      let d : Fin N := j - i
      have reach : (finRotate N)^[d.val] i = j := by
        rw [← finCycle_eq_finRotate_iterate, finCycle_apply]
        dsimp [d]
        abel
      simpa only [reach] using walk d.val
    obtain ⟨a,b,hab⟩ := hne
    exact hab ((all a).trans (all b).symm)
  exact (Finset.card_le_card subset).trans Finset.card_image_le

end UnitPolygonBudget

namespace UnitPolygonVisibility.RadialTable

open Finset UnitPolygonBudget

variable {E V : Type*} [DecidableEq E] [Fintype E] [Nonempty E] [Fintype V]
variable {q : ℕ} [NeZero (4*q)] (D : RadialTable E V (Fin (4*q)))

noncomputable def mask (e : E) : Finset (Fin (4*q)) :=
  Finset.univ.filter (fun t => e ∈ D.stack t)

omit [DecidableEq E] [Fintype E] [Nonempty E] in
private theorem mem_of_head {l : List E} {e : E} (h : l.head? = some e) : e ∈ l := by
  cases l with
  | nil => simp at h
  | cons a l => simp at h; simp [h]

omit [Fintype E] [Nonempty E] in
/-- There is a change for every distinct lowest label (including an empty
ray). Each such change is a genuine event and has no lower edge. -/
private theorem labels_le_bottom (ev : V → Fin (4*q))
    (hl : ∀ v, D.left v = (finRotate _).symm (ev v)) (hr : ∀ v, D.right v = ev v)
    (dummy : ∀ j, (∀ v, ev v ≠ j) → D.stack ((finRotate _).symm j) = D.stack j)
    (diff : ∃ a b, (D.stack a).head? ≠ (D.stack b).head?) :
    (univ.image (fun t => (D.stack t).head?)).card ≤ D.raw.typed.bottomCount := by
  classical
  let bot := univ.filter (fun v => D.raw.typed.Bottom v)
  have hbot : bot.card = D.raw.typed.bottomCount := by
    change _ = Nat.card {v : V // D.raw.typed.Bottom v}
    simp [bot,Nat.card_eq_fintype_card,Fintype.card_subtype]
  apply (card_labels_le_changes (fun t => (D.stack t).head?) diff).trans
  have sub : (univ.filter fun t => (D.stack t).head? ≠ (D.stack (finRotate _ t)).head?) ⊆
      bot.image (fun v => (finRotate _).symm (ev v)) := by
    intro t ht; simp only [mem_filter,mem_univ,true_and] at ht
    have hex : ∃ v, ev v = finRotate _ t := by
      by_contra! hh
      have eq := dummy _ hh
      exact ht (congrArg List.head? (by simpa using eq))
    obtain ⟨v,hv⟩ := hex
    apply mem_image.mpr; refine ⟨v,?_,by simp [hv]⟩
    simp only [bot,mem_filter,mem_univ,true_and]
    change (D.stack (D.left v)).head? ≠ (D.stack (D.right v)).head?
    simpa [hl,hr,hv] using ht
  exact (card_le_card sub).trans ((card_image_le).trans_eq hbot)

/-- The angular budget supplied by the actual chamber lists. Only lengths
of the calibrated angular masks enter, independently of the polygon size. -/
theorem width (ev : V → Fin (4*q)) (anchor : Fin (4*q))
    (hl : ∀ v, D.left v = (finRotate _).symm (ev v)) (hr : ∀ v, D.right v = ev v)
    (dummy : ∀ j, (∀ v, ev v ≠ j) → D.stack ((finRotate _).symm j) = D.stack j)
    (widths : ∀ e, q < (D.mask e).card ∧ (D.mask e).card < 2*q) :
    if D.raw.inside anchor then 3 ≤ D.raw.typed.bottomCount ∧ D.raw.typed.skyCount ≤ 3
      else D.raw.typed.skyCount ≤ D.raw.typed.bottomCount := by
  classical
  let T := Fin (4*q)
  let label (t : T) := (D.stack t).head?
  let labels := univ.image label
  let bottom := univ.filter (fun e : E => ∃ t, label t = some e)
  let sky := univ.filter (fun e : E => D.raw.typed.Exposed e)
  have sky_eq : sky.card = D.raw.typed.skyCount := by
    change _ = Nat.card {e : E // D.raw.typed.Exposed e}
    simp [sky,Nat.card_eq_fintype_card,Fintype.card_subtype]
  have hq : 0 < q := by have h := NeZero.ne (4*q); omega
  have total : Fintype.card T = 4*q := by simp [T]
  have hd : (sky : Set E).PairwiseDisjoint D.mask := by
    intro e he f hf hef
    simp only [Finset.disjoint_left]; intro t hte htf
    have ae : e ∈ D.stack t := (mem_filter.mp hte).2
    have af : f ∈ D.stack t := (mem_filter.mp htf).2
    have xe := (mem_filter.mp (show e ∈ sky from he)).2 t ae
    have xf := (mem_filter.mp (show f ∈ sky from hf)).2 t af
    exact hef (Option.some.inj ((Sweep.last_of_above_none ae xe).symm.trans (Sweep.last_of_above_none af xf)))
  have sky3 := (exposed_budget D.mask sky total (fun e _ => (widths e).1) hd).2
  have diff : ∃ a b, label a ≠ label b := by
    by_contra! h
    obtain ⟨e⟩ := ‹Nonempty E›
    obtain ⟨t,he⟩ := D.active e
    obtain ⟨f,hf⟩ : ∃ f, label t = some f := by
      cases eq : D.stack t with
      | nil => simp [eq] at he
      | cons a l => exact ⟨a,by simp [label,eq]⟩
    have hall : D.mask f = univ := by
      ext j; simp only [mask,mem_filter,mem_univ,true_and,iff_true]
      exact mem_of_head ((h j t).trans hf)
    have hw := (widths f).2
    rw [hall,card_univ,Fintype.card_fin] at hw; omega
  have nlabels : labels.card ≤ D.raw.typed.bottomCount := D.labels_le_bottom ev hl hr dummy diff
  let someE : E ↪ Option E := ⟨some,fun _ _ => Option.some.inj⟩
  have in_labels : bottom.map someE ⊆ labels := by
    intro o ho; obtain ⟨e,he,rfl⟩ := mem_map.mp ho
    obtain ⟨t,ht⟩ := (mem_filter.mp he).2
    exact mem_image.mpr ⟨t,mem_univ _,ht⟩
  have width_bot (e : E) (_ : e ∈ bottom) := (widths e).2
  have covers (t : T) (h : label t ≠ none) : t ∈ bottom.biUnion D.mask := by
    cases eq : label t with
    | none => exact (h eq).elim
    | some e =>
      exact mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,t,eq⟩,
        mem_filter.mpr ⟨mem_univ _,mem_of_head eq⟩⟩
  by_cases full : ∀ t, label t ≠ none
  · have b3 := full_bottom_budget D.mask bottom hq total width_bot (fun t _ => covers t (full t))
    have nb : bottom.card ≤ labels.card := by simpa using card_le_card in_labels
    rw [←sky_eq]; split <;> omega
  · obtain ⟨t,ht⟩ : ∃ t, label t = none := by simpa using full
    have empty : D.stack t = [] := by simpa [label] using ht
    have ground : D.raw.inside anchor = false := by
      have hp := D.raw.sector_parity anchor t
      change (D.stack anchor).length%2 = (D.stack t).length%2 at hp
      change decide ((D.stack anchor).length%2 = 1) = false
      simp [hp,empty]
    have none_not : none ∉ bottom.map someE := by simp [someE]
    have incl : insert none (bottom.map someE) ⊆ labels := by
      apply Finset.insert_subset
      · exact mem_image.mpr ⟨t,mem_univ _,ht⟩
      · exact in_labels
    have nb : bottom.card+1 ≤ labels.card := by simpa [none_not] using card_le_card incl
    have cover : sky.biUnion D.mask ⊆ bottom.biUnion D.mask := by
      intro j hj; obtain ⟨e,_,he⟩ := mem_biUnion.mp hj
      have ha := (mem_filter.mp he).2
      apply covers j; intro hn
      have hx : D.stack j = [] := by simpa [label] using hn
      simp [hx] at ha
    have bound := partial_bottom_budget D.mask bottom sky hq total width_bot (fun e _ => (widths e).1) hd cover
    rw [ground,←sky_eq]; simpa using bound.trans (nb.trans nlabels)

/-- Final specialization: an isolated generic angular table, its genuine
vertex rays, its two angular span inequalities, and its boundary trace residue. -/
theorem odd_card_of_calibrated (ev : V → Fin (4*q)) (anchor : Fin (4*q))
    (hl : ∀ v, D.left v = (finRotate _).symm (ev v)) (hr : ∀ v, D.right v = ev v)
    (dummy : ∀ j, (∀ v, ev v ≠ j) → D.stack ((finRotate _).symm j) = D.stack j)
    (widths : ∀ e, q < (D.mask e).card ∧ (D.mask e).card < 2*q)
    (cusp : D.raw.foldCount anchor true %4 =
      (D.raw.foldCount anchor false + (if D.raw.inside anchor then 0 else 2))%4) : Odd (Nat.card E) :=
  D.odd_card anchor cusp (D.width ev anchor hl hr dummy widths)

end UnitPolygonVisibility.RadialTable

namespace UnitPolygonGrid.Sectors

variable {N : ℕ} [NeZero N]

private theorem pred_val (k : Fin N) : ((finRotate N).symm k).val =
    if k.val = 0 then N-1 else k.val-1 := by
  by_cases hk : k = 0
  · subst k
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
    have h : (finRotate (n+1)).symm 0 = Fin.last n := (finRotate (n+1)).symm_apply_eq.mpr finRotate_last.symm
    simp [h]
  · simp only [Fin.val_ne_zero_iff.mpr hk,if_false]
    exact coe_finRotate_symm_of_ne_zero hk

/-- At a nondegenerate arc, the only birth is exactly its first tick and
its only disappearance is exactly its ending tick, including at zero. -/
theorem endpoints {a b : Fin N} (hne : a ≠ b) (k : Fin N) :
    (((finRotate N).symm k ∉ arc a b ∧ k ∈ arc a b) ↔ k = a) ∧
    (((finRotate N).symm k ∈ arc a b ∧ k ∉ arc a b) ↔ k = b) := by
  have hi := a.isLt; have hj := b.isLt; have hk := k.isLt
  have ne : a.val ≠ b.val := fun h => hne (Fin.ext h)
  simp only [mem_arc,pred_val,Fin.ext_iff,liftEnd]
  by_cases hab : a ≤ b <;> by_cases hz : k.val = 0 <;>
    simp only [hab,hz,if_true,if_false] <;> simp only [Fin.le_def] at hab <;> omega

theorem changes_iff {a b : Fin N} (hne : a ≠ b) (k : Fin N) :
    ((finRotate N).symm k ∈ arc a b ↔ k ∈ arc a b) ↔ k ≠ a ∧ k ≠ b := by
  have h := endpoints hne k
  tauto

theorem covers_start {a b : Fin N} (hne : a ≠ b) : a ∈ arc a b := ((endpoints hne a).1.mpr rfl).2

theorem end_hits_one {a b : Fin N} (hne : a ≠ b) (k : Fin N) (he : k = a ∨ k = b) :
    ((finRotate N).symm k ∈ arc a b ∨ k ∈ arc a b) ∧ ¬ ((finRotate N).symm k ∈ arc a b ∧ k ∈ arc a b) := by
  have h := endpoints hne k
  tauto

omit [NeZero N] in
private theorem rotate_val {a : Fin N} {i : ℕ} (hi : i<N) :
    ((finRotate N)^[i] a).val = if a.val+i<N then a.val+i else a.val+i-N := by
  let d : Fin N := ⟨i,hi⟩
  have hr : ((finRotate N)^[i] a).val = (a.val+i)%N := by
    change ((finRotate N)^[d.val] a).val = _
    rw [←finCycle_eq_finRotate_iterate,finCycle_apply]; rfl
  rw [hr]; split
  · exact Nat.mod_eq_of_lt ‹_›
  · have ha := a.isLt
    rw [Nat.mod_eq_sub_mod (by omega : N ≤ a.val+i),Nat.mod_eq_of_lt (by omega)]

/-- Representation of the calibrated half-open sector mask as successive
rotates; the length is exactly its finite cardinality. -/
theorem mem_arc_rotates (a b k : Fin N) : k ∈ arc a b ↔
    ∃ i < (arc a b).card, (finRotate N)^[i] a = k := by
  have hc := card_arc a b
  have ha := a.isLt; have hb := b.isLt; have hk := k.isLt
  have short : (arc a b).card<N := by
    unfold liftEnd at hc
    split at hc <;> rename_i h <;> simp only [Fin.le_def] at h <;> omega
  rw [mem_arc]
  constructor
  · rintro (h | h)
    · refine ⟨k.val-a.val,by omega,Fin.ext ?_⟩
      rw [rotate_val (by omega)]; split <;> omega
    · refine ⟨k.val+N-a.val,by omega,Fin.ext ?_⟩
      rw [rotate_val (by omega)]; split <;> omega
  · rintro ⟨i,hi,h⟩
    have hv := congrArg Fin.val h
    rw [rotate_val (by omega)] at hv
    split at hv <;> omega

end UnitPolygonGrid.Sectors
namespace UnitPolygonVisibility

open UnitPolygonGrid UnitPolygonGrid.Sectors UnitPolygonSplice

/-- The endpoints of each counterclockwise angular mask are its two abstract
polygon incidences. Each genuine ray belongs to a unique vertex. -/
structure ArcFamily (E V : Type*) (N : ℕ) where
  start : E → Fin N
  stop : E → Fin N
  distinct_ends : ∀ e, start e ≠ stop e
  event : V ↪ Fin N
  incoming : V ≃ E
  outgoing : V ≃ E
  distinct_incident : ∀ v, incoming v ≠ outgoing v
  endpoints : ∀ e k, (k = start e ∨ k = stop e) ↔ ∃ v, event v = k ∧ (e = incoming v ∨ e = outgoing v)

namespace ArcFamily
variable {E V : Type*} {N : ℕ} [NeZero N] (A : ArcFamily E V N)

abbrev arcFor (e : E) := arc (A.start e) (A.stop e)
abbrev pred (k : Fin N) := (finRotate N).symm k

theorem ends_at (v : V) (e : E) :
    (A.event v = A.start e ∨ A.event v = A.stop e) ↔ e = A.incoming v ∨ e = A.outgoing v := by
  rw [A.endpoints]
  constructor
  · rintro ⟨w,hw,h⟩; exact A.event.injective hw ▸ h
  · exact fun h => ⟨v,rfl,h⟩

theorem change_at (v : V) (e : E) :
    (pred (A.event v) ∈ A.arcFor e ↔ A.event v ∈ A.arcFor e) ↔ ¬(e = A.incoming v ∨ e = A.outgoing v) := by
  rw [changes_iff (A.distinct_ends e),←A.ends_at]; tauto

theorem hit_at {v : V} {e : E} (h : e = A.incoming v ∨ e = A.outgoing v) :
    (pred (A.event v) ∈ A.arcFor e ∨ A.event v ∈ A.arcFor e) ∧
    ¬(pred (A.event v) ∈ A.arcFor e ∧ A.event v ∈ A.arcFor e) :=
  end_hits_one (A.distinct_ends e) _ ((A.ends_at v e).mpr h)

theorem dummy_mem (k : Fin N) (no : ∀ v, A.event v ≠ k) (e : E) :
    pred k ∈ A.arcFor e ↔ k ∈ A.arcFor e := by
  apply (changes_iff (A.distinct_ends e) k).mpr
  have h : ¬(k = A.start e ∨ k = A.stop e) := fun he => by
    obtain ⟨v,hv,_⟩ := (A.endpoints e k).mp he
    exact no v hv
  tauto

variable [DecidableEq E]

/-- A radial table from calibrated endpoint incidences. Only actual geometric
radius inequalities and continuity at the sampled rays remain inputs. In
particular persistence, partial visibility, cyclic connectivity, and incidence
membership are all derived from the masks. -/
noncomputable def table
    (stack : Fin N → List E) (radius : Fin N → E → ℝ) (atRay : V → E → ℝ) (atVertex : V → ℝ)
    (covered : ∀ t e, e ∈ stack t ↔ t ∈ A.arcFor e)
    (strict : ∀ t, (stack t).Pairwise fun a b => radius t a < radius t b)
    (leftLimit : ∀ v, EventOrdered (atRay v) (atVertex v) (stack (pred (A.event v))))
    (rightLimit : ∀ v, EventOrdered (atRay v) (atVertex v) (stack (A.event v)))
    (atHit : ∀ v e, (pred (A.event v) ∈ A.arcFor e ∨ A.event v ∈ A.arcFor e) →
      (atRay v e = atVertex v ↔ e = A.incoming v ∨ e = A.outgoing v))
    (inner : ∀ e f, e ≠ f → A.arcFor e ⊆ A.arcFor f → ∀ t ∈ A.arcFor e, radius t f < radius t e)
    (dummy : ∀ j, (∀ v, A.event v ≠ j) → stack (pred j) = stack j) : RadialTable E V (Fin N) := by
  let left := fun v => pred (A.event v)
  let right := fun v => A.event v
  have link (i : Fin N) : Link stack left right i (finRotate N i) := by
    by_cases he : ∃ v, A.event v = finRotate N i
    · obtain ⟨v,hv⟩ := he
      exact Or.inr ⟨v,Or.inl ⟨by simp [left,pred,hv],hv.symm⟩⟩
    · exact Or.inl (by simpa [pred] using dummy _ (fun v h => he ⟨v,h⟩))
  refine {
    stack := stack, left := left, right := right,
    incoming := A.incoming, outgoing := A.outgoing, distinct_incident := A.distinct_incident,
    radius := radius, eventRadius := atRay, vertexRadius := atVertex, strict_chamber := strict,
    ordered_left := leftLimit, ordered_right := rightLimit, same_away := ?_, single_side := ?_,
    at_vertex := ?_, nested_order := ?_, active := ?_, connected := ?_,
    circle := RawSweep.circle_of_cyclic_links stack left right link }
  · intro v e hn; rw [covered,covered]; apply (A.change_at v e).mpr
    intro hi
    exact hn ((atHit v e (A.hit_at hi).1).mpr hi)
  · intro v e hl hr eq
    have p := (covered _ _).mp hl
    have q := (covered _ _).mp hr
    have hi := (atHit v e (Or.inl p)).mp eq
    exact (A.hit_at hi).2 ⟨p,q⟩
  · intro v e
    change ((_ ∈ stack (pred (A.event v)) ∨ _ ∈ stack (A.event v)) ∧ _) ↔ _
    rw [covered,covered]
    exact ⟨fun h => (atHit v e h.1).mp h.2,fun h => ⟨(A.hit_at h).1,(atHit v e (A.hit_at h).1).mpr h⟩⟩
  · intro e f ne hc t ht
    exact inner e f ne (fun j hj => (covered j f).mp (hc j ((covered j e).mpr hj))) t ((covered t e).mp ht)
  · intro e; exact ⟨A.start e,(covered _ _).mpr (covers_start (A.distinct_ends e))⟩
  · intro e
    apply RawSweep.connected_of_cyclic_arc stack left right link e (A.start e) (A.arcFor e).card
    intro t; exact (covered t e).trans (mem_arc_rotates _ _ _)

end ArcFamily
end UnitPolygonVisibility

namespace UnitPolygonFragments

open UnitPolygonGrid.Sectors Equiv

variable {n N : ℕ} [NeZero N] {D : Type*}

/-- One label for each part of a polygon edge in an active angular chamber. -/
abbrev Label (start stop : Fin n → Fin N) :=
  Σ e : Fin n, {t : Fin N // t ∈ arc (start e) (stop e)}

/-- Push successive, locally linked fragments all the way round each polygon
edge and then around the original cycle. Whether a local boundary step is
forward or backward does not enter this argument. -/
theorem connected (start stop : Fin n → Fin N) (nondegenerate : ∀ e, start e ≠ stop e)
    (p : Perm D) (point : Label start stop → D)
    (within : ∀ e t (h : t ∈ arc (start e) (stop e))
      (k : finRotate N t ∈ arc (start e) (stop e)),
      p.SameCycle (point ⟨e,t,h⟩) (point ⟨e,finRotate N t,k⟩))
    (across : ∀ e, ∃ (s t : Fin N) (hs : s ∈ arc (start e) (stop e))
      (ht : t ∈ arc (start (finRotate n e)) (stop (finRotate n e))),
      p.SameCycle (point ⟨e,s,hs⟩) (point ⟨finRotate n e,t,ht⟩)) :
    ∀ x y, p.SameCycle (point x) (point y) := by
  let first (e : Fin n) : D := point ⟨e,start e,covers_start (nondegenerate e)⟩
  have along (e : Fin n) (s : Fin N) (hs : s ∈ arc (start e) (stop e)) :
      p.SameCycle (first e) (point ⟨e,s,hs⟩) := by
    obtain ⟨i,hi,rfl⟩ := (mem_arc_rotates _ _ _).mp hs
    have active (j : ℕ) (hj : j < (arc (start e) (stop e)).card) :
        (finRotate N)^[j] (start e) ∈ arc (start e) (stop e) := (mem_arc_rotates _ _ _).mpr ⟨j,hj,rfl⟩
    induction i with
    | zero => exact .rfl
    | succ i ih =>
      have before : i < (arc (start e) (stop e)).card := by omega
      have next : (finRotate N) ((finRotate N)^[i] (start e)) ∈ arc (start e) (stop e) :=
        by simpa only [Function.iterate_succ',Function.comp_apply] using active (i+1) hi
      have prev : p.SameCycle (first e) (point ⟨e,_,active i before⟩) := ih before (active i before)
      simpa only [Function.iterate_succ',Function.comp_apply] using prev.trans (within e _ (active i before) next)
  have join (e : Fin n) : p.SameCycle (first e) (first (finRotate n e)) := by
    obtain ⟨s,t,hs,ht,h⟩ := across e
    exact ((along e s hs).trans h).trans (along _ t ht).symm
  have all (e f : Fin n) : p.SameCycle (first e) (first f) := by
    let := e.neZero
    let k := f-e
    have reach : (finRotate n)^[k.val] e = f := by
      rw [← finCycle_eq_finRotate_iterate,finCycle_apply]; dsimp [k]; abel
    have walk (j : ℕ) : p.SameCycle (first e) (first ((finRotate n)^[j] e)) := by
      induction j with
      | zero => exact .rfl
      | succ j ih => simpa only [Function.iterate_succ',Function.comp_apply] using ih.trans (join ((finRotate n)^[j] e))
    simpa only [reach] using walk k.val
  rintro ⟨e,s,hs⟩ ⟨f,t,ht⟩
  exact ((along e s hs).symm.trans (all e f)).trans (along f t ht)

/-- A slot-based local calculation need only show that adjacent fragments
are linked in one of the two directions. This is sufficient to lift the
single original polygon cycle to every slot representing polygon boundary. -/
theorem polygon_slots (start stop : Fin n → Fin N) (nondegenerate : ∀ e, start e ≠ stop e)
    (p : Perm D) (point : Label start stop → D) (poly : D → Prop)
    (covers : ∀ d, poly d → ∃ a, point a = d)
    (within : ∀ e t (h : t ∈ arc (start e) (stop e))
      (k : finRotate N t ∈ arc (start e) (stop e)),
      p.SameCycle (point ⟨e,t,h⟩) (point ⟨e,finRotate N t,k⟩))
    (across : ∀ e, ∃ (s t : Fin N) (hs : s ∈ arc (start e) (stop e))
      (ht : t ∈ arc (start (finRotate n e)) (stop (finRotate n e))),
      p.SameCycle (point ⟨e,s,hs⟩) (point ⟨finRotate n e,t,ht⟩)) :
    ∀ d f, poly d → poly f → p.SameCycle d f := by
  intro d f hd hf
  obtain ⟨x,rfl⟩ := covers d hd
  obtain ⟨y,rfl⟩ := covers f hf
  exact connected start stop nondegenerate p point within across x y

/-- Labelled edge fragments and stack positions are two coordinate systems for
exactly the same finite set, before adjoining any possible ground fragment. -/
noncomputable def ranks (start stop : Fin n → Fin N) (stack : Fin N → List (Fin n))
    (cover : ∀ t e, e ∈ stack t ↔ t ∈ arc (start e) (stop e)) (nd : ∀ t, (stack t).Nodup) :
    Label start stop ≃ Σ t : Fin N, Fin (stack t).length := by
  let swap : Label start stop ≃ Σ t : Fin N, {e // e ∈ stack t} := {
    toFun := fun ⟨e,t,h⟩ => ⟨t,e,(cover t e).mpr h⟩
    invFun := fun ⟨t,e,h⟩ => ⟨e,t,(cover t e).mp h⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  exact swap.trans (Equiv.sigmaCongrRight (fun t => (List.Nodup.getEquiv (stack t) (nd t)).symm))

omit [NeZero N] in
@[simp] theorem ranks_sector (start stop : Fin n → Fin N) (stack : Fin N → List (Fin n))
    (cover : ∀ t e, e ∈ stack t ↔ t ∈ arc (start e) (stop e)) (nd : ∀ t, (stack t).Nodup)
    (x : Label start stop) : (ranks start stop stack cover nd x).1 = x.2.val := rfl

omit [NeZero N] in
@[simp] theorem ranks_index (start stop : Fin n → Fin N) (stack : Fin N → List (Fin n))
    (cover : ∀ t e, e ∈ stack t ↔ t ∈ arc (start e) (stop e)) (nd : ∀ t, (stack t).Nodup)
    (x : Label start stop) : (ranks start stop stack cover nd x).2.val = (stack x.2.val).idxOf x.1 := rfl

omit [NeZero N] in
@[simp] theorem ranks_symm_edge (start stop : Fin n → Fin N) (stack : Fin N → List (Fin n))
    (cover : ∀ t e, e ∈ stack t ↔ t ∈ arc (start e) (stop e)) (nd : ∀ t, (stack t).Nodup)
    (t : Fin N) (i : Fin (stack t).length) :
    ((ranks start stop stack cover nd).symm ⟨t,i⟩).1 = (stack t).get i := rfl

end UnitPolygonFragments

namespace UnitPolygonVisibility.RawSweep

variable {E V T : Type*} [DecidableEq E] (S : RawSweep E V T)

/-- Crossing number from the sky, unaltered by adding a ground below all edges. -/
def highRank (t : T) (e : E) : ℕ := (S.stack t).reverse.idxOf e

private theorem rank_post {pre mid post : List E} {e : E} (he : e ∈ post) :
    (pre++mid++post).reverse.idxOf e = post.reverse.idxOf e := by
  rw [List.reverse_append,List.idxOf_append_of_mem (by simpa using he)]

private theorem rank_mid {pre mid post : List E} {e : E} (nd : (pre++mid++post).Nodup)
    (he : e ∈ mid) : (pre++mid++post).reverse.idxOf e = post.length + mid.reverse.idxOf e := by
  have hno : e ∉ post := by
    intro h; exact (List.nodup_append.mp nd).2.2 e (by simp [he]) e h rfl
  rw [List.reverse_append,List.idxOf_append_of_notMem (by simpa using hno),List.length_reverse,
    List.reverse_append,List.idxOf_append_of_mem (by simpa using he)]

private theorem rank_pre {pre mid post : List E} {e : E} (nd : (pre++mid++post).Nodup)
    (he : e ∈ pre) : (pre++mid++post).reverse.idxOf e = post.length + mid.length + pre.reverse.idxOf e := by
  obtain ⟨left,_,sep⟩ := List.nodup_append.mp nd
  have hn : e ∉ post := fun h => sep e (by simp [he]) e h rfl
  have hm : e ∉ mid := fun h => (List.nodup_append.mp left).2.2 e he e h rfl
  rw [List.reverse_append,List.idxOf_append_of_notMem (by simpa using hn),List.length_reverse,
    List.reverse_append,List.idxOf_append_of_notMem (by simpa using hm),List.length_reverse]
  omega

/-- An unaffected crossing either stays above the changing pair at exactly
one rank, or lies below it at exactly `post.length + block.length + k`. -/
theorem through_ranks {v : V} {e : E} (hl : e ∈ S.stack (S.left v)) (hr : e ∈ S.stack (S.right v)) :
    (∃ k < (S.post v).length, S.highRank (S.left v) e = k ∧ S.highRank (S.right v) e = k) ∨
    (∃ k < (S.pre v).length,
      S.highRank (S.left v) e = (S.post v).length + (S.gone v).length + k ∧
      S.highRank (S.right v) e = (S.post v).length + (S.born v).length + k) := by
  have left := S.distinct_edges (S.left v); rw [S.left_eq] at left
  have right := S.distinct_edges (S.right v); rw [S.right_eq] at right
  by_cases hp : e ∈ S.post v
  · refine Or.inl ⟨(S.post v).reverse.idxOf e,?_,?_,?_⟩
    · simpa using List.idxOf_lt_length_of_mem (show e ∈ (S.post v).reverse by simpa using hp)
    · unfold highRank; rw [S.left_eq]; exact rank_post hp
    · unfold highRank; rw [S.right_eq]; exact rank_post hp
  · have hg : e ∉ S.gone v := fun h => S.gone_ends v e h hr
    have he : e ∈ S.pre v := by simpa [S.left_eq,hp,hg] using hl
    refine Or.inr ⟨(S.pre v).reverse.idxOf e,?_,?_,?_⟩
    · simpa using List.idxOf_lt_length_of_mem (show e ∈ (S.pre v).reverse by simpa using he)
    · unfold highRank; rw [S.left_eq]; exact rank_pre left he
    · unfold highRank; rw [S.right_eq]; exact rank_pre right he

/-- Rank of either departing incident edge. -/
theorem gone_rank {v : V} {e : E} (h : e ∈ S.gone v) :
    S.highRank (S.left v) e = (S.post v).length + (S.gone v).reverse.idxOf e := by
  have hd := S.distinct_edges (S.left v); rw [S.left_eq] at hd
  unfold highRank; rw [S.left_eq]; exact rank_mid hd h

/-- Rank of either arriving incident edge. -/
theorem born_rank {v : V} {e : E} (h : e ∈ S.born v) :
    S.highRank (S.right v) e = (S.post v).length + (S.born v).reverse.idxOf e := by
  have hd := S.distinct_edges (S.right v); rw [S.right_eq] at hd
  unfold highRank; rw [S.right_eq]; exact rank_mid hd h

/-- A regular change replaces its single incident edge by the other at the same rank. -/
theorem regular_ranks {v : V} {e f : E} (hg : S.gone v = [e]) (hb : S.born v = [f]) :
    S.highRank (S.left v) e = (S.post v).length ∧ S.highRank (S.right v) f = (S.post v).length := by
  constructor
  · rw [S.gone_rank (by simp [hg]),hg]; simp
  · rw [S.born_rank (by simp [hb]),hb]; simp

/-- For a birth the upper new edge has `post.length`, the lower one exactly
one more. For a death the same statement holds in the sector before it. -/
theorem birth_ranks {v : V} {lower upper : E} (h : S.born v = [lower,upper]) :
    S.highRank (S.right v) upper = (S.post v).length ∧
      S.highRank (S.right v) lower = (S.post v).length+1 := by
  have hb := S.distinct_edges (S.right v)
  have ne : lower ≠ upper := by simp [S.right_eq,h,List.nodup_append] at hb; tauto
  constructor
  · rw [S.born_rank (by simp [h]),h]; simp
  · rw [S.born_rank (by simp [h]),h]; simp [List.idxOf_cons,ne,ne.symm]

theorem death_ranks {v : V} {lower upper : E} (h : S.gone v = [lower,upper]) :
    S.highRank (S.left v) upper = (S.post v).length ∧
      S.highRank (S.left v) lower = (S.post v).length+1 := by
  have hg := S.distinct_edges (S.left v)
  have ne : lower ≠ upper := by simp [S.left_eq,h,List.nodup_append] at hg; tauto
  constructor
  · rw [S.gone_rank (by simp [h]),h]; simp
  · rw [S.gone_rank (by simp [h]),h]; simp [List.idxOf_cons,ne,ne.symm]

end UnitPolygonVisibility.RawSweep

namespace PolarFolds

open Equiv

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- The cycle count of a permutation, *including* all fixed points. -/
def orbitCount (p : Perm D) : ℕ := p.partition.parts.card

private theorem sign_from_orbits (p : Perm D) :
    Perm.sign p = (-1 : ℤˣ) ^ (Fintype.card D + orbitCount p) := by
  have hs := p.sum_cycleType_le
  have he : Fintype.card D + orbitCount p =
      (p.cycleType.sum + p.cycleType.card) + 2 * (Fintype.card D - p.cycleType.sum) := by
    simp only [orbitCount, Perm.parts_partition, Multiset.card_add, Multiset.card_replicate]
    rw [← p.sum_cycleType]
    omega
  rw [Perm.sign_of_cycleType, he, pow_add _ _ (2 * _), pow_mul]
  norm_num

private theorem neg_one_mod_two (n : ℕ) :
    (-1 : ℤˣ)^n = (-1 : ℤˣ)^(n % 2) := by
  conv_lhs => rw [← Nat.mod_add_div n 2, pow_add, pow_mul]
  norm_num

private theorem equal_sign_parity (m n : ℕ)
    (h : (-1 : ℤˣ)^m = (-1 : ℤˣ)^n) : m % 2 = n % 2 := by
  rw [neg_one_mod_two m, neg_one_mod_two n] at h
  have hm : m % 2 ≤ 1 := by omega
  have hn : n % 2 ≤ 1 := by omega
  interval_cases a : m % 2 <;> interval_cases b : n % 2 <;> simp_all

/-- For an oriented ribbon graph, rotating locally after crossing the matched
strip gives the boundary permutation. Its cycle parity is determined by the
number of vertex cycles and edge cycles, without any planarity assumption. -/
theorem ribbon_cycle_parity (rotate mate : Perm D) :
    (Fintype.card D + orbitCount (rotate * mate)) % 2 =
      ((Fintype.card D + orbitCount rotate) + (Fintype.card D + orbitCount mate)) % 2 := by
  apply equal_sign_parity
  rw [pow_add _ (Fintype.card D + orbitCount rotate) _, ← sign_from_orbits,
    ← sign_from_orbits, ← sign_from_orbits, map_mul]

/-- Finite radial-band data. A vertex of degree one is the birth/death of an
interior interval (a convex fold), degree three a split/merge (a reflex fold).
Other cut fibers have degree two. Darts are the ends of the strips of intervals. -/
structure BandMap (D : Type*) [Fintype D] [DecidableEq D] where
  rotate : Perm D
  mate : Perm D
  convex : ℕ
  regular : ℕ
  reflex : ℕ
  strips : ℕ
  vertex_parts : rotate.partition.parts = Multiset.replicate convex 1 +
      Multiset.replicate regular 2 + Multiset.replicate reflex 3
  edge_parts : mate.partition.parts = Multiset.replicate strips 2

/-- The difference of the two fold counts modulo four is twice the number of
boundary components modulo four. Here the components are *computed* as cycles
of the boundary-following permutation; no Euler characteristic is assumed. -/
theorem band_fold_parity (M : BandMap D) :
    M.convex % 4 = (M.reflex + 2 * orbitCount (M.rotate * M.mate)) % 4 := by
  have h := ribbon_cycle_parity M.rotate M.mate
  have hv : orbitCount M.rotate = M.convex + M.regular + M.reflex := by
    simp [orbitCount, M.vertex_parts]
  have he : orbitCount M.mate = M.strips := by simp [orbitCount, M.edge_parts]
  have hds := M.mate.partition.parts_sum
  have hdv := M.rotate.partition.parts_sum
  rw [M.edge_parts] at hds
  rw [M.vertex_parts] at hdv
  simp at hds hdv
  rw [hv, he] at h
  omega

/-- A single cycle covering every dart represents a subdivided single
closed boundary, irrespective of the number of angular chambers. -/
theorem one_orbit_of_cycle (p : Perm D) (hc : p.IsCycle)
    (hs : p.support = Finset.univ) : orbitCount p = 1 := by
  simp [orbitCount, Perm.parts_partition, hc.cycleType, hs]

/-- A polygon trace and a ground trace that are disjoint cycles and together
cover every dart represent two boundary components. -/
theorem two_orbits_of_cycles (p q : Perm D) (hp : p.IsCycle) (hq : q.IsCycle)
    (hd : p.Disjoint q) (hs : (p*q).support = Finset.univ) :
    orbitCount (p*q) = 2 := by
  simp [orbitCount, Perm.parts_partition, hd.cycleType_mul, hp.cycleType, hq.cycleType, hs]

/-- Application to a single polygon trace. The extra boundary circle is the
cutoff around the pole when the pole is inside. The orbit hypothesis is the
specific geometric/combinatorial boundary identification needed for an input
table; the fold counts and their parity are not hypotheses. -/
theorem single_boundary_fold_parity (M : BandMap D) (inside : Bool)
    (trace_orbits : orbitCount (M.rotate * M.mate) = 1 + inside.toNat) :
    M.convex % 4 = (M.reflex + 2 * (1 + inside.toNat)) % 4 := by
  rw [← trace_orbits]
  exact band_fold_parity M

/-- Only the fold congruence is needed in the visibility argument. The
inside/outside alternatives use natural-number inequalities, so there is no
assumption that the upper and lower counts are ordered beforehand. -/
theorem odd_from_band_visibility (M : BandMap D)
    {L U lowerRegular upperRegular runs bottom sky : ℕ} (inside : Bool)
    (trace_orbits : orbitCount (M.rotate * M.mate) = 1 + inside.toNat)
    (lower_runs : lowerRegular + runs = L)
    (upper_runs : upperRegular + runs = U)
    (folds : M.convex + M.reflex = 2*runs)
    (outside_visibility : inside = false →
      L ≤ upperRegular + M.reflex ∧
      U + bottom ≤ lowerRegular + M.convex + sky ∧ sky ≤ bottom)
    (inside_visibility : inside = true →
      L + bottom ≤ upperRegular + M.reflex ∧
      U ≤ lowerRegular + M.convex + sky ∧ 3 ≤ bottom ∧ sky ≤ 3) :
    Odd (L + U) := by
  have hf := single_boundary_fold_parity M inside trace_orbits
  cases inside with
  | false =>
    obtain ⟨_, _, _⟩ := outside_visibility rfl
    simp at hf
    exact ⟨(L+U)/2, by omega⟩
  | true =>
    obtain ⟨_, _, _, _⟩ := inside_visibility rfl
    simp at hf
    exact ⟨(L+U)/2, by omega⟩

/-- The top-down list of closed interval fibers at a single angular cut. A
birth inserted at an even slot creates a new interval; an odd slot splits one
interval in two. Deletions reverse the two incident sides of the cut. -/
inductive Tile
  | straight | born | dies | splits | merges
  deriving DecidableEq, Repr

def Tile.left : Tile → ℕ
  | .straight | .dies | .splits => 1
  | .born => 0
  | .merges => 2

def Tile.right : Tile → ℕ
  | .straight | .born | .merges => 1
  | .dies => 0
  | .splits => 2

def angleCut (above below : ℕ) (middle : Tile) : List Tile :=
  List.replicate above .straight ++ [middle] ++ List.replicate below .straight

theorem angleCut_degrees (above below : ℕ) (middle : Tile) :
    ((angleCut above below middle).map fun t => t.left+t.right) =
      List.replicate above 2 ++ [middle.left+middle.right] ++ List.replicate below 2 := by
  simp [angleCut, Tile.left, Tile.right]

/-- At a cut, L i denotes the top side of the i-th left strip, R j the
bottom side of the j-th right strip. Both are darts incident to this cut
when the local operation is "mate, then follow the trace". -/
inductive SideSlot
  | L (interval : ℕ)
  | R (interval : ℕ)
  deriving DecidableEq, Repr

/-- Literal top-down rank update on inserting a pair of boundary crossings at
rank k. An old bottom rank 2i+1 continues into the right sector, moving down
two slots when needed. A right top rank 2j continues to the left if old;
if newly born, the fold turns directly onto the other newborn crossing. -/
def insertRotation (k : ℕ) : SideSlot → SideSlot
  | .L i => .R (if 2*i+1 < k then i else i+1)
  | .R j =>
    if 2*j < k then .L j
    else if k+2 ≤ 2*j then .L (j-1)
    else if 2*j = k then .R j
    else .R (j-1)

/-- An insertion at rank 2a pairs up every old interval with its right
continuation and contributes exactly the new fixed dart R a. -/
theorem insert_even_left (a i : ℕ) :
    insertRotation (2*a) (.L i) = .R (if i<a then i else i+1) := by
  by_cases h : i<a <;> simp [insertRotation, h, show (2*i+1<2*a) ↔ i<a by omega]

theorem insert_even_right (a j : ℕ) :
    insertRotation (2*a) (.R j) =
      (if j<a then .L j else if j=a then .R a else .L (j-1)) := by
  simp only [insertRotation]
  split_ifs <;> first | rfl | omega | congr 1

/-- At rank 2a+1 there is one three-cycle
L a → R (a+1) → R a → L a; all other intervals are paired as before. -/
theorem insert_odd_left (a i : ℕ) :
    insertRotation (2*a+1) (.L i) = .R (if i<a then i else i+1) := by
  by_cases h : i<a <;> simp [insertRotation, h, show (2*i+1<2*a+1) ↔ i<a by omega]

theorem insert_odd_right (a j : ℕ) :
    insertRotation (2*a+1) (.R j) =
      (if j≤a then .L j else if j=a+1 then .R a else .L (j-1)) := by
  simp only [insertRotation]
  split_ifs <;> first | rfl | omega | (congr 1; omega)

theorem even_insertion_fixed (a : ℕ) :
    insertRotation (2*a) (.R a) = .R a := by simp [insert_even_right]

theorem odd_insertion_triple (a : ℕ) :
    insertRotation (2*a+1) (.L a) = .R (a+1) ∧
    insertRotation (2*a+1) (.R (a+1)) = .R a ∧
    insertRotation (2*a+1) (.R a) = .L a := by
  simp [insert_odd_left, insert_odd_right]

/-- The time-reversed stack operation, written at the same oriented boundary
slots. A disappearing bottom crossing turns onto the other disappearing top
crossing of the left sector. -/
def deleteRotation (k : ℕ) : SideSlot → SideSlot
  | .L i =>
    if 2*i+1 < k then .R i
    else if k+2 ≤ 2*i+1 then .R (i-1)
    else if 2*i+1 = k then .L (i+1)
    else .L i
  | .R j => .L (if 2*j < k then j else j+1)

theorem delete_even_left (a i : ℕ) :
    deleteRotation (2*a) (.L i) =
      (if i<a then .R i else if i=a then .L a else .R (i-1)) := by
  simp only [deleteRotation]
  split_ifs <;> first | rfl | omega | congr 1

theorem delete_even_right (a j : ℕ) :
    deleteRotation (2*a) (.R j) = .L (if j<a then j else j+1) := by
  simp [deleteRotation, show (2*j<2*a) ↔ j<a by omega]

theorem delete_odd_left (a i : ℕ) :
    deleteRotation (2*a+1) (.L i) =
      (if i<a then .R i else if i=a then .L (a+1) else .R (i-1)) := by
  simp only [deleteRotation]
  split_ifs <;> first | rfl | omega | (congr 1; omega)

theorem delete_odd_right (a j : ℕ) :
    deleteRotation (2*a+1) (.R j) = .L (if j≤a then j else j+1) := by
  simp [deleteRotation, show (2*j<2*a+1) ↔ j≤a by omega]

theorem even_deletion_fixed (a : ℕ) :
    deleteRotation (2*a) (.L a) = .L a := by simp [delete_even_left]

theorem odd_deletion_triple (a : ℕ) :
    deleteRotation (2*a+1) (.L a) = .L (a+1) ∧
    deleteRotation (2*a+1) (.L (a+1)) = .R a ∧
    deleteRotation (2*a+1) (.R a) = .L a := by
  simp [delete_odd_left, delete_odd_right]

/-- Grouping all local cut darts by their angular fiber produces these canonical
labels. Within a three-dart vertex choose clockwise labels 0,1,2. -/
abbrev CutDarts (c o r : ℕ) :=
  Fin c ⊕ ((Fin o × Fin 2) ⊕ (Fin r × Fin 3))

def flipPair : Perm (Fin 2) := Equiv.swap 0 1

def cycleTriple : Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2

def cutTurn (c o r : ℕ) : Perm (CutDarts c o r) :=
  Perm.sumCongr 1 (Perm.sumCongr (Equiv.prodCongrRight fun _ : Fin o => flipPair)
    (Equiv.prodCongrRight fun _ : Fin r => cycleTriple))

def pairStrips (k : ℕ) : Perm (Fin k × Fin 2) :=
  Equiv.prodCongrRight fun _ : Fin k => flipPair

private theorem flipPair_sign : Perm.sign flipPair = -1 := by decide
private theorem cycleTriple_sign : Perm.sign cycleTriple = 1 := by decide

theorem cutTurn_sign (c o r : ℕ) : Perm.sign (cutTurn c o r) = (-1)^o := by
  simp [cutTurn, Perm.sign_prodCongrRight, flipPair_sign, cycleTriple_sign]

theorem pairStrips_sign (k : ℕ) : Perm.sign (pairStrips k) = (-1)^k := by
  simp [pairStrips, Perm.sign_prodCongrRight, flipPair_sign]

/-- A direct gluing form. The two bijections relabel the same darts once by
their angular fiber and once by their open-chamber strip. No cycle-type or
Euler-characteristic hypotheses are needed. The permutation in the result
is the boundary obtained by composing the two explicit local operations. -/
theorem indexed_fold_parity {c o r k : ℕ}
    (cutIndex : D ≃ CutDarts c o r) (stripIndex : D ≃ Fin k × Fin 2) :
    c % 4 = (r + 2 * orbitCount
      (cutIndex.symm.permCongr (cutTurn c o r) *
       stripIndex.symm.permCongr (pairStrips k))) % 4 := by
  let boundary := cutIndex.symm.permCongr (cutTurn c o r) *
      stripIndex.symm.permCongr (pairStrips k)
  change c % 4 = (r + 2 * orbitCount boundary) % 4
  have hb : Perm.sign boundary = (-1 : ℤˣ)^(o+k) := by
    simp [boundary, pow_add, cutTurn_sign, pairStrips_sign]
  rw [sign_from_orbits] at hb
  have hs := equal_sign_parity _ _ hb
  have hcut := Fintype.card_congr cutIndex
  have hstrip := Fintype.card_congr stripIndex
  simp [CutDarts] at hcut hstrip
  omega

/-- The actual successor trace from the two dart coordinatizations. -/
def indexedBoundary {c o r k : ℕ}
    (cutIndex : D ≃ CutDarts c o r) (stripIndex : D ≃ Fin k × Fin 2) : Perm D :=
  cutIndex.symm.permCongr (cutTurn c o r) *
    stripIndex.symm.permCongr (pairStrips k)

private theorem indexedBoundary_apply {c o r k : ℕ}
    (ci : D ≃ CutDarts c o r) (si : D ≃ Fin k × Fin 2) (d : D) :
    indexedBoundary ci si d = ci.symm (cutTurn c o r (ci
      (si.symm (pairStrips k (si d))))) := rfl

/-- Parity straight from a one-cycle trace presentation, with or without a
separate ground cycle. The hypotheses describe the topology of the trace by
permutations, not by fold counts or an Euler formula. -/
theorem indexed_trace_fold_parity {c o r k : ℕ}
    (cutIndex : D ≃ CutDarts c o r) (stripIndex : D ≃ Fin k × Fin 2)
    (inside : Bool)
    (hcover : (indexedBoundary cutIndex stripIndex).support = Finset.univ)
    (hout : inside = false → (indexedBoundary cutIndex stripIndex).IsCycle)
    (hin : inside = true → ∃ poly ground : Perm D,
      poly.IsCycle ∧ ground.IsCycle ∧ poly.Disjoint ground ∧
      indexedBoundary cutIndex stripIndex = poly*ground) :
    c % 4 = (r + 2*(1 + inside.toNat)) % 4 := by
  have h := indexed_fold_parity cutIndex stripIndex
  change c % 4 = (r + 2 * orbitCount (indexedBoundary cutIndex stripIndex)) % 4 at h
  cases inside with
  | false =>
    rw [one_orbit_of_cycle _ (hout rfl) hcover] at h
    simpa using h
  | true =>
    obtain ⟨p, q, hp, hq, hd, he⟩ := hin rfl
    rw [he] at hcover h
    rw [two_orbits_of_cycles _ _ hp hq hd hcover] at h
    simpa using h

/-- Convert the checked natural congruence into the signed form used by the
visibility-sweep interface. -/
theorem signed_fold_difference {c r : ℕ} (inside : Bool)
    (h : c % 4 = (r + 2*(1 + inside.toNat)) % 4) :
    ∃ z : ℤ, (c : ℤ) - r = 4*z + (if inside then 0 else 2) := by
  cases inside with
  | false =>
    simp at h ⊢
    refine ⟨(c : ℤ)/4 - ((r : ℤ)+2)/4, ?_⟩
    omega
  | true =>
    simp at h ⊢
    refine ⟨(c : ℤ)/4 - (r : ℤ)/4, ?_⟩
    omega

/-- Undirected fragment adjacency is sufficient for a common orbit;
one never needs to choose a global polygon traversal orientation. -/
theorem adjacent_sameCycle (p : Perm D) {x y : D}
    (h : p x = y ∨ p y = x) : p.SameCycle x y := by
  rcases h with h|h
  · exact ⟨1,by simpa using h⟩
  · exact (show p.SameCycle y x from ⟨1,by simpa using h⟩).symm

/-- Lift any chain of undirected links to the orbit of a permutation. -/
theorem link_path_sameCycle {X : Type*} (p : Perm D) (point : X → D)
    (link : X → X → Prop)
    (step : ∀ x y, link x y → p.SameCycle (point x) (point y)) {a b : X}
    (walk : Relation.ReflTransGen link a b) : p.SameCycle (point a) (point b) := by
  induction walk with
  | refl => exact .rfl
  | tail h e ih => exact ih.trans (step _ _ e)

/-- The original polygon edges are cyclically indexed. After choosing one
fragment of each edge, consecutive-vertex links suffice for connectivity. -/
theorem cyclic_edge_fragments {n : ℕ} (p : Perm D) (representative : Fin n → D)
    (across : ∀ i : Fin n, p.SameCycle (representative i) (representative (finRotate n i))) :
    ∀ i j, p.SameCycle (representative i) (representative j) := by
  cases n with
  | zero => exact fun i => Fin.elim0 i
  | succ n =>
    have fromZero : ∀ (k : ℕ) (h : k<n+1),
        p.SameCycle (representative 0) (representative ⟨k,h⟩) := by
      intro k
      induction k with
      | zero => intro h; exact .rfl
      | succ k ih =>
        intro h
        have hk : k<n+1 := by omega
        have next : finRotate (n+1) (⟨k,hk⟩ : Fin (n+1)) = ⟨k+1,h⟩ := by
          apply Fin.ext
          simp [Fin.val_add, Nat.mod_eq_of_lt h]
        rw [← next]
        exact (ih hk).trans (across _)
    intro i j
    exact (fromZero i i.isLt).symm.trans (fromZero j j.isLt)

/-- The sign of a transitive finite permutation, including empty and singleton
fibers. It is used separately on polygon fragments and the ground trace. -/
private theorem sign_transitive (p : Perm D) (allLinked : ∀ x y, p.SameCycle x y) :
    Perm.sign p = (-1)^(Fintype.card D - 1) := by
  by_cases h : Fintype.card D ≤ 1
  · have := Fintype.card_le_one_iff_subsingleton.mp h
    have hp : p=1 := Subsingleton.elim _ _
    have hc : Fintype.card D - 1 = 0 := by omega
    simp [hp,hc]
  · have existsOther (x : D) : ∃ y, x ≠ y := by
      by_contra! he
      exact h (Fintype.card_le_one_iff.mpr (fun a b => (he a).symm.trans (he b)))
    have nofix (x : D) : p x ≠ x := by
      obtain ⟨y,hy⟩ := existsOther x
      exact fun hx => hy ((allLinked x y).eq_of_left hx)
    obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0<Fintype.card D by omega)
    have cyc : p.IsCycle := ⟨x,nofix x,fun y _ => allLinked x y⟩
    have full : p.support=Finset.univ := by ext y; simp [Perm.mem_support,nofix]
    rw [Perm.sign_of_cycleType,cyc.cycleType,full]
    simp only [Finset.card_univ,Multiset.sum_singleton,Multiset.card_singleton]
    rw [neg_one_mod_two (Fintype.card D + 1),neg_one_mod_two (Fintype.card D - 1)]
    congr 1 <;> omega

section Assembly

variable {T : Type*} [Fintype T] [DecidableEq T]

/-- Number of labels of a given degree over all cuts. -/
abbrev rowTotal (f : T → ℕ) := Fintype.card (Σ t, Fin (f t))

/-- First keep the chamber index on each label, allowing the three local
fiber classes to be grouped without altering their cyclic slot conventions. -/
def groupCutRows (c o r : T → ℕ) :
    (Σ t, CutDarts (c t) (o t) (r t)) ≃
    ((Σ t, Fin (c t)) ⊕ (((Σ t, Fin (o t)) × Fin 2) ⊕ ((Σ t, Fin (r t)) × Fin 3))) where
  toFun
    | ⟨t, .inl x⟩ => .inl ⟨t,x⟩
    | ⟨t, .inr (.inl (x,j))⟩ => .inr (.inl (⟨t,x⟩,j))
    | ⟨t, .inr (.inr (x,j))⟩ => .inr (.inr (⟨t,x⟩,j))
  invFun
    | .inl ⟨t,x⟩ => ⟨t,.inl x⟩
    | .inr (.inl (⟨t,x⟩,j)) => ⟨t,.inr (.inl (x,j))⟩
    | .inr (.inr (⟨t,x⟩,j)) => ⟨t,.inr (.inr (x,j))⟩
  left_inv := by rintro ⟨t, x | ⟨x,j⟩ | ⟨x,j⟩⟩ <;> rfl
  right_inv := by rintro (⟨t,x⟩ | ⟨⟨t,x⟩,j⟩ | ⟨⟨t,x⟩,j⟩) <;> rfl

/-- The cut coordinatization of the aggregate dart set, assembled by
enumerating the actual locations of each finite class. -/
noncomputable def cutRowIndex (c o r : T → ℕ) :
    (Σ t, CutDarts (c t) (o t) (r t)) ≃ CutDarts (rowTotal c) (rowTotal o) (rowTotal r) :=
  (groupCutRows c o r).trans ((Fintype.equivFin _).sumCongr
    (((Fintype.equivFin _).prodCongr (Equiv.refl (Fin 2))).sumCongr
     ((Fintype.equivFin _).prodCongr (Equiv.refl (Fin 3)))))

private theorem castFinHEq {a b : ℕ} (h : a=b) (j : Fin a) :
    HEq (j.cast h) j := by subst b; rfl

private theorem castLeftHEq {a b c d : ℕ} (h : a=b) (k : c=d) (j : Fin a) :
    HEq (Sum.inl (j.cast h) : Fin b ⊕ Fin d) (Sum.inl j : Fin a ⊕ Fin c) := by
  subst b; subst d; rfl

/-- The actual strip labels are the intervals on the right of each angular
cut. The left intervals are their copies at the next cut, with the same rank.
This equivalence implements that identification and calls the two ends 0,1. -/
def groupStripRows {l r : T → ℕ} (next : T ≃ T)
    (width : ∀ t, r t = l (next t)) :
    (Σ t, Fin (l t) ⊕ Fin (r t)) ≃ (Σ t, Fin (r t)) × Fin 2 where
  toFun
    | ⟨t, .inl j⟩ => (⟨next.symm t, j.cast (by simpa using (width (next.symm t)).symm)⟩,0)
    | ⟨t, .inr j⟩ => (⟨t,j⟩,1)
  invFun
    | (⟨t,j⟩,i) => if i=0 then ⟨next t,.inl (j.cast (width t))⟩ else ⟨t,.inr j⟩
  left_inv := by
    rintro ⟨t, j | j⟩
    · simp; apply castLeftHEq; simp
    · simp
  right_inv := by
    rintro ⟨⟨t,j⟩,i⟩
    by_cases h : i=0
    · subst i
      simp; apply castFinHEq
    · have hi : i=1 := by omega
      subst i
      rfl

/-- Cut kinds use top-down ranks; both birth and death refer to a pair of
boundary crossings. Ordinary vertex substitutions and auxiliary ray cuts are
both steady operations on interval ranks. -/
inductive RankEvent
  | steady | birth | death | split | merge
  deriving DecidableEq, Repr

abbrev RankEvent.left : RankEvent → ℕ
  | .steady | .birth => 0
  | .death | .split => 1
  | .merge => 2

abbrev RankEvent.right : RankEvent → ℕ
  | .steady | .death => 0
  | .birth | .merge => 1
  | .split => 2

abbrev RankEvent.leaf : RankEvent → ℕ
  | .birth | .death => 1
  | _ => 0

abbrev RankEvent.triple : RankEvent → ℕ
  | .split | .merge => 1
  | _ => 0

structure CutRow where
  upper : ℕ
  lower : ℕ
  event : RankEvent

abbrev CutRow.left (q : CutRow) := q.upper + q.event.left + q.lower
abbrev CutRow.right (q : CutRow) := q.upper + q.event.right + q.lower
abbrev CutRow.ordinary (q : CutRow) := q.upper + q.lower

/-- Construct the unique rank row from a top-down splice. The number below
includes the extra ground entry in inside sweeps. Equal block lengths describe
a dummy cut or a regular substitution. -/
def rowOfSplice (above below gone born : ℕ) : CutRow :=
  if gone = born then ⟨(above+gone+below)/2,0,.steady⟩
  else if gone = 0 then
    ⟨above/2,below/2,if above%2=0 then .birth else .split⟩
  else
    ⟨above/2,below/2,if above%2=0 then .death else .merge⟩

theorem spliceRow_widths {a b g n : ℕ}
    (hshape : g=n ∨ (g=0 ∧ n=2) ∨ (g=2 ∧ n=0))
    (even : (a+g+b)%2=0) :
    (rowOfSplice a b g n).left = (a+g+b)/2 ∧
      (rowOfSplice a b g n).right = (a+n+b)/2 := by
  rcases hshape with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp only [rowOfSplice,CutRow.left,CutRow.right] <;>
    split_ifs <;> simp_all [RankEvent.left, RankEvent.right] <;> omega

theorem spliceRow_leaf {a b g n : ℕ} :
    (rowOfSplice a b g n).event.leaf =
      (if g≠n ∧ a%2=0 then 1 else 0) := by
  simp only [rowOfSplice]
  split_ifs <;> simp_all [RankEvent.leaf]

theorem spliceRow_triple {a b g n : ℕ} :
    (rowOfSplice a b g n).event.triple =
      (if g≠n ∧ a%2=1 then 1 else 0) := by
  simp only [rowOfSplice]
  split_ifs <;> simp_all [RankEvent.triple] <;> omega

private def separateMiddle (A B L R : Type*) :
    (((A ⊕ L) ⊕ B) ⊕ ((A ⊕ R) ⊕ B)) ≃ ((A ⊕ B) × Bool) ⊕ (L ⊕ R) where
  toFun
    | .inl (.inl (.inl a)) => .inl (.inl a,false)
    | .inl (.inl (.inr l)) => .inr (.inl l)
    | .inl (.inr b) => .inl (.inr b,false)
    | .inr (.inl (.inl a)) => .inl (.inl a,true)
    | .inr (.inl (.inr r)) => .inr (.inr r)
    | .inr (.inr b) => .inl (.inr b,true)
  invFun
    | .inl (.inl a,false) => .inl (.inl (.inl a))
    | .inl (.inl a,true) => .inr (.inl (.inl a))
    | .inl (.inr b,false) => .inl (.inr b)
    | .inl (.inr b,true) => .inr (.inr b)
    | .inr (.inl l) => .inl (.inl (.inr l))
    | .inr (.inr r) => .inr (.inl (.inr r))
  left_inv := by rintro (((a|l)|b) | ((a|r)|b)) <;> rfl
  right_inv := by rintro (⟨(a|b),(i|i)⟩ | l | r) <;> rfl

private def splitRank (a l b : ℕ) : Fin (a+l+b) ≃ ((Fin a ⊕ Fin l) ⊕ Fin b) :=
  finSumFinEquiv.symm.trans (finSumFinEquiv.symm.sumCongr (Equiv.refl (Fin b)))

private def classEmpty (P : Type*) :
    (P ⊕ Fin 0) ≃ Fin 0 ⊕ (P ⊕ (Fin 0 × Fin 3)) :=
  (Equiv.sumEmpty _ _).trans ((Equiv.sumEmpty _ _).symm.trans (Equiv.emptySum _ _).symm)

private def classLeaf (P : Type*) :
    (P ⊕ Fin 1) ≃ Fin 1 ⊕ (P ⊕ (Fin 0 × Fin 3)) :=
  (Equiv.sumComm _ _).trans ((Equiv.refl _).sumCongr (Equiv.sumEmpty _ _).symm)

private def classTriple (P : Type*) :
    (P ⊕ Fin 3) ≃ Fin 0 ⊕ (P ⊕ (Fin 1 × Fin 3)) :=
  ((Equiv.refl _).sumCongr (Equiv.uniqueProd (Fin 3) (Fin 1)).symm).trans
    (Equiv.emptySum _ _).symm

private def classLocal (e : RankEvent) (P : Type*) :
    (P ⊕ Fin (e.left+e.right)) ≃ Fin e.leaf ⊕ (P ⊕ (Fin e.triple × Fin 3)) :=
  match e with
  | .steady => classEmpty P
  | .birth | .death => classLeaf P
  | .merge => classTriple P
  | .split => ((Equiv.refl P).sumCongr (Equiv.swap (1 : Fin 3) 2)).trans (classTriple P)

/-- Actual local left/right ranks are relabeled into the paired regular
intervals and the central fiber. For a split the triple is ordered
(left 0, right 1, right 0), precisely the rank computation above. -/
def localRankIndex (q : CutRow) :
    (Fin q.left ⊕ Fin q.right) ≃
      CutDarts q.event.leaf q.ordinary q.event.triple :=
  (((splitRank q.upper q.event.left q.lower).sumCongr
     (splitRank q.upper q.event.right q.lower)).trans
    (separateMiddle _ _ _ _)).trans
    (((finSumFinEquiv.prodCongr finTwoEquiv.symm).sumCongr finSumFinEquiv).trans
     (classLocal q.event (Fin q.ordinary × Fin 2)))

/-- Forget only the range proof on an actual left or right interval rank. -/
def sideRank {a b : ℕ} : Fin a ⊕ Fin b → SideSlot
  | .inl i => .L i.val
  | .inr j => .R j.val

/-- The directly readable local boundary rank operation: a steady splice
keeps the crossing rank, while the other four cases insert/delete a pair. -/
def rankRule (q : CutRow) : SideSlot → SideSlot :=
  match q.event with
  | .steady => fun | .L i => .R i | .R i => .L i
  | .birth => insertRotation (2*q.upper)
  | .split => insertRotation (2*q.upper+1)
  | .death => deleteRotation (2*q.upper)
  | .merge => deleteRotation (2*q.upper+1)

theorem rankRule_splice (a b g n : ℕ) (s : SideSlot) :
    rankRule (rowOfSplice a b g n) s =
      (if g=n then (match s with | .L i => .R i | .R i => .L i)
       else if g=0 then insertRotation a s else deleteRotation a s) := by
  simp only [rowOfSplice]
  split_ifs <;> simp only [rankRule] <;> congr 1 <;> omega

/-- A through crossing of the cut connects the specified old and new ranks.
Odd crossings traverse the cut left-to-right, even ones right-to-left. -/
def Through (q : CutRow) (k l : ℕ) : Prop :=
  k%2 = l%2 ∧
    (k%2=1 → rankRule q (.L (k/2)) = .R (l/2)) ∧
    (k%2=0 → rankRule q (.R (l/2)) = .L (k/2))

theorem through_above (a b g n k : ℕ) (hk : k<a) :
    Through (rowOfSplice a b g n) k k := by
  refine ⟨rfl,?_,?_⟩ <;> intro h <;>
    rw [rankRule_splice] <;> simp only [insertRotation,deleteRotation] <;>
    split_ifs <;> first | rfl | omega

theorem through_steady (a b m k : ℕ) :
    Through (rowOfSplice a b m m) k k := by
  simp [Through,rankRule_splice]

theorem through_below (a b g n k : ℕ)
    (shape : g=n ∨ (g=0 ∧ n=2) ∨ (g=2 ∧ n=0)) :
    Through (rowOfSplice a b g n) (a+g+k) (a+n+k) := by
  rcases shape with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact through_steady _ _ _ _
  all_goals
    refine ⟨by omega,?_,?_⟩ <;> intro h <;>
      simp only [rankRule_splice,insertRotation,deleteRotation] <;>
      split_ifs <;> try simp_all only [SideSlot.R.injEq,SideSlot.L.injEq,Nat.add_zero] <;> try omega
  all_goals have hex := Nat.mod_add_div (a+2+k) 2
  all_goals omega

/-- An augmented strand at the very bottom continues through every event,
including births and deaths. The lower suffix contains at least that strand. -/
theorem through_bottom (a b g n : ℕ) (hb : 0<b)
    (shape : g=n ∨ (g=0 ∧ n=2) ∨ (g=2 ∧ n=0)) (even : (a+g+b)%2=0) :
    Through (rowOfSplice a b g n) (2*(rowOfSplice a b g n).left-1)
      (2*(rowOfSplice a b g n).right-1) := by
  have w := spliceRow_widths shape even
  have e : (a+n+b)%2=0 := by rcases shape with h|h|h <;> omega
  have hl : 2*(rowOfSplice a b g n).left-1 = a+g+(b-1) := by omega
  have hr : 2*(rowOfSplice a b g n).right-1 = a+n+(b-1) := by omega
  rw [hl,hr]
  exact through_below _ _ _ _ _ shape

theorem birth_partner (a b : ℕ) :
    rankRule (rowOfSplice a b 0 2) (.R ((a+1)/2)) = .R (a/2) := by
  simp only [rankRule_splice,insertRotation]
  split_ifs <;> first | rfl | omega | (congr 1 <;> omega)

theorem death_partner (a b : ℕ) :
    rankRule (rowOfSplice a b 2 0) (.L (a/2)) = .L ((a+1)/2) := by
  simp only [rankRule_splice,deleteRotation]
  split_ifs <;> first | rfl | omega | (congr 1 <;> omega)

private theorem classLocal_ordinary (e : RankEvent) (P : Type*) (p : P) :
    (classLocal e P).symm (.inr (.inl p)) = .inl p := by
  cases e <;> rfl

private theorem localOrdinary (q : CutRow) (i : Fin q.ordinary) (j : Fin 2) :
    (localRankIndex q).symm (.inr (.inl (i,j))) =
      ((splitRank q.upper q.event.left q.lower).sumCongr
        (splitRank q.upper q.event.right q.lower)).symm
      ((separateMiddle _ _ _ _).symm (.inl (finSumFinEquiv.symm i, finTwoEquiv j))) := by
  exact congrArg
    (fun w => ((splitRank q.upper q.event.left q.lower).sumCongr
      (splitRank q.upper q.event.right q.lower)).symm
        ((separateMiddle _ _ _ _).symm
          (((finSumFinEquiv.prodCongr finTwoEquiv.symm).sumCongr finSumFinEquiv).symm w)))
    (classLocal_ordinary q.event _ (i,j))

private theorem local_upper_rank (q : CutRow) (i : Fin q.upper) (side : Bool) :
    sideRank ((localRankIndex q).symm
      (Sum.inr (Sum.inl (finSumFinEquiv (.inl i), finTwoEquiv.symm side)))) =
    (if side then SideSlot.R i.val else SideSlot.L i.val) := by
  rw [localOrdinary, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  cases side <;> rfl

private theorem local_lower_rank (q : CutRow) (i : Fin q.lower) (side : Bool) :
    sideRank ((localRankIndex q).symm
      (Sum.inr (Sum.inl (finSumFinEquiv (.inr i), finTwoEquiv.symm side)))) =
    (if side then SideSlot.R (q.upper+q.event.right+i.val)
     else SideSlot.L (q.upper+q.event.left+i.val)) := by
  rw [localOrdinary, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  cases side <;> rfl

private theorem birth_slot (a b : ℕ) :
    sideRank ((localRankIndex ⟨a,b,.birth⟩).symm (.inl 0)) = .R a := by rfl

private theorem death_slot (a b : ℕ) :
    sideRank ((localRankIndex ⟨a,b,.death⟩).symm (.inl 0)) = .L a := by rfl

private theorem split_slot (a b : ℕ) (i : Fin 3) :
    sideRank ((localRankIndex ⟨a,b,.split⟩).symm (.inr (.inr (0,i)))) =
      (if i=0 then .L a else if i=1 then .R (a+1) else .R a) := by
  fin_cases i <;> rfl

private theorem merge_slot (a b : ℕ) (i : Fin 3) :
    sideRank ((localRankIndex ⟨a,b,.merge⟩).symm (.inr (.inr (0,i)))) =
      (if i=0 then .L a else if i=1 then .L (a+1) else .R a) := by
  fin_cases i <;> rfl

private theorem rankRule_regular (q : CutRow)
    (i : Fin q.ordinary) (j : Fin 2) :
    sideRank ((localRankIndex q).symm (.inr (.inl (i,flipPair j)))) =
      rankRule q (sideRank ((localRankIndex q).symm (.inr (.inl (i,j))))) := by
  obtain ⟨m,rfl⟩ := (@finSumFinEquiv q.upper q.lower).surjective i
  obtain ⟨s,rfl⟩ := finTwoEquiv.symm.surjective j
  have flip (x : Bool) : flipPair (finTwoEquiv.symm x) = finTwoEquiv.symm (!x) := by
    cases x <;> rfl
  rw [flip]
  rcases m with m|m
  · rw [local_upper_rank,local_upper_rank]
    have hm := m.isLt
    rcases q with ⟨a,b,e⟩
    cases e <;> cases s <;>
      simp only [rankRule,RankEvent.left,RankEvent.right,Bool.not_true,Bool.not_false,
        Bool.false_eq_true,if_false,if_true,insert_even_left,insert_even_right,
        insert_odd_left,insert_odd_right,delete_even_left,delete_even_right,
        delete_odd_left,delete_odd_right] <;>
      (first | rfl | (split_ifs <;> simp_all <;> omega))
  · rw [local_lower_rank,local_lower_rank]
    rcases q with ⟨a,b,e⟩
    cases e <;> cases s <;>
      simp only [rankRule,RankEvent.left,RankEvent.right,Bool.not_true,Bool.not_false,
        Bool.false_eq_true,if_false,if_true,insert_even_left,insert_even_right,
        insert_odd_left,insert_odd_right,delete_even_left,delete_even_right,
        delete_odd_left,delete_odd_right] <;>
      (first | rfl | (split_ifs <;> simp_all <;> first | omega | (congr 1 <;> omega)))

/-- The permutation used in the sign argument has exactly the literal
rank action on the two augmented crossing lists. -/
theorem local_rank_follows (q : CutRow) (z : Fin q.left ⊕ Fin q.right) :
    sideRank ((localRankIndex q).symm
      (cutTurn _ _ _ (localRankIndex q z))) = rankRule q (sideRank z) := by
  obtain ⟨w,rfl⟩ := (localRankIndex q).symm.surjective z
  rw [Equiv.apply_symm_apply]
  rcases w with leaf | ⟨i,j⟩ | ⟨tri,j⟩
  · change sideRank ((localRankIndex q).symm (.inl leaf)) = _
    rcases q with ⟨a,b,e⟩
    cases e <;> first | exact Fin.elim0 leaf | skip
    all_goals change Fin 1 at leaf
    all_goals have he : leaf=0 := Subsingleton.elim _ _
    all_goals subst leaf
    · rw [birth_slot]; exact (even_insertion_fixed _).symm
    · rw [death_slot]; exact (even_deletion_fixed _).symm
  · exact rankRule_regular q i j
  · change sideRank ((localRankIndex q).symm (.inr (.inr (tri,cycleTriple j)))) = _
    rcases q with ⟨a,b,e⟩
    cases e <;> first | exact Fin.elim0 tri | skip
    all_goals change Fin 1 at tri
    all_goals have he : tri=0 := Subsingleton.elim _ _
    all_goals subst tri
    · rw [split_slot,split_slot]
      fin_cases j <;> simp [cycleTriple,Equiv.swap_apply_def,rankRule,insert_odd_left,insert_odd_right]
    · rw [merge_slot,merge_slot]
      fin_cases j <;> simp [cycleTriple,Equiv.swap_apply_def,rankRule,delete_odd_left,delete_odd_right]

abbrev SweepSlots (rows : T → CutRow) :=
  Σ t, Fin (rows t).left ⊕ Fin (rows t).right

noncomputable def rawCutIndex (rows : T → CutRow) :
    SweepSlots rows ≃ CutDarts (rowTotal fun t => (rows t).event.leaf)
      (rowTotal fun t => (rows t).ordinary) (rowTotal fun t => (rows t).event.triple) :=
  (Equiv.sigmaCongrRight fun t => localRankIndex (rows t)).trans (cutRowIndex _ _ _)

noncomputable def rawStripIndex (rows : T → CutRow) (next : T ≃ T)
    (width : ∀ t, (rows t).right = (rows (next t)).left) :
    SweepSlots rows ≃ Fin (rowTotal fun t => (rows t).right) × Fin 2 :=
  (groupStripRows next width).trans ((Fintype.equivFin _).prodCongr (Equiv.refl _))

/-- Boundary successor constructed from the angular ranks and the cyclic strip
identification; there are no caller-supplied local dart bijections. -/
noncomputable def rawBoundary (rows : T → CutRow) (next : T ≃ T)
    (width : ∀ t, (rows t).right = (rows (next t)).left) : Perm (SweepSlots rows) :=
  indexedBoundary (rawCutIndex rows) (rawStripIndex rows next width)

omit [DecidableEq T] in
/-- Grouping fibers by degree leaves the actual cut label fixed and changes
only its local cyclic slot. -/
theorem cutRowIndex_turn (c o r : T → ℕ) (t : T)
    (z : CutDarts (c t) (o t) (r t)) :
    (cutRowIndex c o r).symm
      (cutTurn _ _ _ (cutRowIndex c o r ⟨t,z⟩)) =
      ⟨t, cutTurn _ _ _ z⟩ := by
  rcases z with z | ⟨z,i⟩ | ⟨z,i⟩ <;>
    simp [cutRowIndex, groupCutRows, cutTurn, Equiv.prodCongrRight]

omit [DecidableEq T] in
theorem rawCutIndex_turn (rows : T → CutRow)
    (t : T) (z : Fin (rows t).left ⊕ Fin (rows t).right) :
    (rawCutIndex rows).symm
      (cutTurn _ _ _ (rawCutIndex rows ⟨t,z⟩)) =
      ⟨t, (localRankIndex (rows t)).symm
        (cutTurn _ _ _ (localRankIndex (rows t) z))⟩ := by
  simp [rawCutIndex, cutRowIndex_turn]
  rfl

omit [DecidableEq T] in
theorem rawStripIndex_right (rows : T → CutRow) (next : T ≃ T)
    (h : ∀ t, (rows t).right = (rows (next t)).left)
    (t : T) (j : Fin (rows t).right) :
    (rawStripIndex rows next h).symm
      (pairStrips _ (rawStripIndex rows next h ⟨t,.inr j⟩)) =
      ⟨next t,.inl (j.cast (h t))⟩ := by
  simp [rawStripIndex, groupStripRows, pairStrips, flipPair, Equiv.prodCongrRight]

omit [DecidableEq T] in
theorem rawStripIndex_left (rows : T → CutRow) (next : T ≃ T)
    (h : ∀ t, (rows t).right = (rows (next t)).left)
    (t : T) (j : Fin (rows t).left) :
    (rawStripIndex rows next h).symm
      (pairStrips _ (rawStripIndex rows next h ⟨t,.inl j⟩)) =
      ⟨next.symm t,.inr (j.cast (by simpa using (h (next.symm t)).symm))⟩ := by
  simp [rawStripIndex, groupStripRows, pairStrips, flipPair, Equiv.prodCongrRight]

omit [DecidableEq T] in
/-- Evaluate the boundary successor by a neighboring cut and its local rank
rotation. Thus checking an embedding of the subdivided polygon need use only
the explicit local ranks, with no global enumeration of darts. -/
theorem rawBoundary_right (rows : T → CutRow) (next : T ≃ T)
    (h : ∀ t, (rows t).right = (rows (next t)).left)
    (t : T) (j : Fin (rows t).right) :
    rawBoundary rows next h ⟨t,.inr j⟩ =
      ⟨next t, (localRankIndex (rows (next t))).symm
        (cutTurn _ _ _ (localRankIndex _ (.inl (j.cast (h t)))))⟩ := by
  change (rawCutIndex rows).symm (cutTurn _ _ _ (rawCutIndex rows
    ((rawStripIndex rows next h).symm (pairStrips _ (rawStripIndex rows next h ⟨t,.inr j⟩))))) = _
  rw [rawStripIndex_right, rawCutIndex_turn]

omit [DecidableEq T] in
theorem rawBoundary_left (rows : T → CutRow) (next : T ≃ T)
    (h : ∀ t, (rows t).right = (rows (next t)).left)
    (t : T) (j : Fin (rows t).left) :
    rawBoundary rows next h ⟨t,.inl j⟩ =
      ⟨next.symm t, (localRankIndex (rows (next.symm t))).symm
        (cutTurn _ _ _ (localRankIndex _ (.inr (j.cast
          (by simpa using (h (next.symm t)).symm)))))⟩ := by
  change (rawCutIndex rows).symm (cutTurn _ _ _ (rawCutIndex rows
    ((rawStripIndex rows next h).symm (pairStrips _ (rawStripIndex rows next h ⟨t,.inl j⟩))))) = _
  rw [rawStripIndex_left, rawCutIndex_turn]

/-- The boundary dart carried by the k-th top-down crossing in the chamber
following cut t. The top and bottom of each band are taken at opposite ends. -/
def chamberDart (rows : T → CutRow) (next : T ≃ T)
    (width : ∀ t, (rows t).right = (rows (next t)).left) (t : T)
    (k : Fin (2*(rows t).right)) : SweepSlots rows :=
  let j : Fin (rows t).right := ⟨k.val/2,by have := k.isLt; omega⟩
  if k.val%2=0 then ⟨next t,.inl (j.cast (width t))⟩ else ⟨t,.inr j⟩

private def railCoordinate (r : T → ℕ) :
    (Σ t, Fin (2*r t)) ≃ ((Σ t, Fin (r t)) × Fin 2) where
  toFun
    | ⟨t,k⟩ => (⟨t,⟨k.val/2,by omega⟩⟩, ⟨k.val%2,by omega⟩)
  invFun
    | (⟨t,i⟩,j) => ⟨t,⟨2*i.val+j.val,by omega⟩⟩
  left_inv := by
    rintro ⟨t,k⟩
    simp only [Sigma.mk.inj_iff,heq_eq_eq,true_and]
    apply Fin.ext; dsimp; omega
  right_inv := by
    rintro ⟨⟨t,i⟩,j⟩
    simp only [Prod.mk.injEq,Sigma.mk.inj_iff,heq_eq_eq,true_and]
    constructor <;> apply Fin.ext <;> dsimp <;> omega

/-- All augmented ordered chamber occurrences exhaust exactly the raw
boundary darts, including the last occurrence for ground when present. -/
def chamberEquiv (rows : T → CutRow) (next : T ≃ T)
    (width : ∀ t, (rows t).right = (rows (next t)).left) :
    (Σ t, Fin (2*(rows t).right)) ≃ SweepSlots rows :=
  (railCoordinate _).trans (groupStripRows next width).symm

theorem chamberEquiv_apply (rows : T → CutRow) (next : T ≃ T)
    (width : ∀ t, (rows t).right = (rows (next t)).left) (t : T)
    (k : Fin (2*(rows t).right)) :
    chamberEquiv rows next width ⟨t,k⟩ = chamberDart rows next width t k := by
  dsimp only [chamberEquiv,Equiv.trans_apply,railCoordinate,groupStripRows,chamberDart,
    Equiv.coe_fn_mk,Equiv.symm_mk]
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact (h₂ (congrArg Fin.val h₁)).elim
  · exact (h₁ (Fin.ext h₂)).elim
  · rfl

/-- The actual polygon-crossing predicate at a raw dart. Removing the final
augmented rank in each chamber removes precisely ground when the pole is inside. -/
def onPolygon (rows : T → CutRow) (next : T ≃ T)
    (width : ∀ t, (rows t).right = (rows (next t)).left) (inside : Bool)
    (d : SweepSlots rows) : Prop :=
  let occ := (chamberEquiv rows next width).symm d
  occ.snd.val + inside.toNat < 2*(rows occ.fst).right

theorem onPolygon_chamberDart (rows : T → CutRow) (next : T ≃ T)
    (width : ∀ t, (rows t).right = (rows (next t)).left) (inside : Bool)
    (t : T) (k : Fin (2*(rows t).right)) :
    onPolygon rows next width inside (chamberDart rows next width t k) ↔
      k.val + inside.toNat < 2*(rows t).right := by
  rw [← chamberEquiv_apply]
  unfold onPolygon
  rw [Equiv.symm_apply_apply]

/-- The two ordered crossing lists on the sides of a single cut. -/
abbrev Rails (q : CutRow) := Fin (2*q.left) ⊕ Fin (2*q.right)

def cutDart (rows : T → CutRow) (next : T ≃ T)
    (width : ∀ t, (rows t).right = (rows (next t)).left) (t : T) :
    Rails (rows t) → SweepSlots rows
  | .inl k => chamberDart rows next width (next.symm t)
      (k.cast (by have h := width (next.symm t); simp at h; omega))
  | .inr k => chamberDart rows next width t k

private def evenRail {m : ℕ} (j : Fin m) : Fin (2*m) := ⟨2*j.val,by omega⟩
private def oddRail {m : ℕ} (j : Fin m) : Fin (2*m) := ⟨2*j.val+1,by omega⟩

def entryRail {q : CutRow} : Fin q.left ⊕ Fin q.right → Rails q
  | .inl j => .inl (oddRail j)
  | .inr j => .inr (evenRail j)

def exitRail {q : CutRow} : Fin q.left ⊕ Fin q.right → Rails q
  | .inl j => .inl (evenRail j)
  | .inr j => .inr (oddRail j)

private theorem sideRank_injective {a b : ℕ} :
    Function.Injective (@sideRank a b) := by
  rintro (i|j) (k|l) h <;> simp [sideRank] at h ⊢ <;> exact Fin.ext h

private theorem cutDart_exit (rows : T → CutRow) (next : T ≃ T)
    (width : ∀ t, (rows t).right = (rows (next t)).left) (t : T)
    (z : Fin (rows t).left ⊕ Fin (rows t).right) :
    cutDart rows next width t (exitRail z) = ⟨t,z⟩ := by
  rcases z with i|j
  · simp [cutDart,exitRail,evenRail,chamberDart]
    apply castLeftHEq <;> simp
  · simp [cutDart,exitRail,oddRail,chamberDart]
    apply Fin.ext; dsimp; omega

private theorem cutDart_entry (rows : T → CutRow) (next : T ≃ T)
    (width : ∀ t, (rows t).right = (rows (next t)).left) (t : T)
    (z : Fin (rows t).left ⊕ Fin (rows t).right) :
    cutDart rows next width t (entryRail z) =
      (rawStripIndex rows next width).symm (pairStrips _
        (rawStripIndex rows next width ⟨t,z⟩)) := by
  rcases z with i|j
  · rw [rawStripIndex_left]
    simp [cutDart,entryRail,oddRail,chamberDart]
    apply Fin.ext; dsimp; omega
  · rw [rawStripIndex_right]
    simp [cutDart,entryRail,evenRail,chamberDart]

private theorem pairStrips_involutive (k : ℕ) (z : Fin k × Fin 2) :
    pairStrips k (pairStrips k z) = z := by
  simp [pairStrips,flipPair,Equiv.prodCongrRight]

/-- One local strand pairing gives one actual successor step in the boundary
permutation, whether the angular coordinate advances or recedes. -/
theorem cutDart_follow (rows : T → CutRow) (next : T ≃ T)
    (width : ∀ t, (rows t).right = (rows (next t)).left) (t : T)
    (x y : Fin (rows t).left ⊕ Fin (rows t).right)
    (rule : rankRule (rows t) (sideRank x) = sideRank y) :
    rawBoundary rows next width (cutDart rows next width t (entryRail x)) =
      cutDart rows next width t (exitRail y) := by
  rw [cutDart_entry,cutDart_exit,rawBoundary,indexedBoundary_apply,
      Equiv.apply_symm_apply,pairStrips_involutive,Equiv.symm_apply_apply,rawCutIndex_turn]
  exact congrArg (fun v => Sigma.mk t v) (sideRank_injective ((local_rank_follows _ _).trans rule))

/-- An unchanged strand or a regular vertex replacement, stated directly
for its two top-down crossing ranks. -/
theorem cutDart_through (rows : T → CutRow) (next : T ≃ T)
    (width : ∀ t, (rows t).right = (rows (next t)).left) (t : T)
    (k : Fin (2*(rows t).left)) (l : Fin (2*(rows t).right))
    (link : Through (rows t) k.val l.val) :
    (rawBoundary rows next width).SameCycle
      (cutDart rows next width t (.inl k)) (cutDart rows next width t (.inr l)) := by
  let i : Fin (rows t).left := ⟨k.val/2,by omega⟩
  let j : Fin (rows t).right := ⟨l.val/2,by omega⟩
  rcases link with ⟨par,odd,even⟩
  by_cases h : k.val % 2=1
  · have hk : oddRail i = k := by apply Fin.ext; change 2*(k.val/2)+1=k.val; omega
    have hl : oddRail j = l := by apply Fin.ext; change 2*(l.val/2)+1=l.val; omega
    have step := cutDart_follow rows next width t (.inl i) (.inr j) (odd h)
    rw [show entryRail (q:=rows t) (.inl i) = .inl k from congrArg Sum.inl hk,
        show exitRail (q:=rows t) (.inr j) = .inr l from congrArg Sum.inr hl] at step
    exact adjacent_sameCycle _ (.inl step)
  · have hx : k.val % 2=0 := by omega
    have hk : evenRail i = k := by apply Fin.ext; change 2*(k.val/2)=k.val; omega
    have hl : evenRail j = l := by apply Fin.ext; change 2*(l.val/2)=l.val; omega
    have step := cutDart_follow rows next width t (.inr j) (.inl i) (even hx)
    rw [show exitRail (q:=rows t) (.inl i) = .inl k from congrArg Sum.inl hk,
        show entryRail (q:=rows t) (.inr j) = .inr l from congrArg Sum.inr hl] at step
    exact adjacent_sameCycle _ (.inr step)

/-- Inserted adjacent strands terminate at the same polygon vertex. -/
theorem cutDart_birth (rows : T → CutRow) (next : T ≃ T)
    (width : ∀ t, (rows t).right = (rows (next t)).left) (t : T) (a b : ℕ)
    (evt : rows t = rowOfSplice a b 0 2)
    (h : a+1<2*(rows t).right) :
    (rawBoundary rows next width).SameCycle
      (cutDart rows next width t (.inr ⟨a,by omega⟩))
      (cutDart rows next width t (.inr ⟨a+1,h⟩)) := by
  let hi : Fin (rows t).right := ⟨(a+1)/2,by omega⟩
  let lo : Fin (rows t).right := ⟨a/2,by omega⟩
  have rule : rankRule (rows t) (.R hi.val) = .R lo.val := by
    change rankRule (rows t) (.R ((a+1)/2)) = .R (a/2)
    rw [evt]; exact birth_partner a b
  have step := cutDart_follow rows next width t (.inr hi) (.inr lo) rule
  change rawBoundary rows next width (cutDart _ _ _ _ (.inr (evenRail hi))) = cutDart _ _ _ _ (.inr (oddRail lo)) at step
  by_cases par : a%2=0
  · have i : evenRail hi = ⟨a,by omega⟩ := by apply Fin.ext; change 2*((a+1)/2)=a; omega
    have j : oddRail lo = ⟨a+1,h⟩ := by apply Fin.ext; change 2*(a/2)+1=a+1; omega
    rw [i,j] at step
    exact adjacent_sameCycle _ (.inl step)
  · have i : evenRail hi = ⟨a+1,h⟩ := by apply Fin.ext; change 2*((a+1)/2)=a+1; omega
    have j : oddRail lo = ⟨a,by omega⟩ := by apply Fin.ext; change 2*(a/2)+1=a; omega
    rw [i,j] at step
    exact adjacent_sameCycle _ (.inr step)

/-- Deleted adjacent strands terminate at the same polygon vertex. -/
theorem cutDart_death (rows : T → CutRow) (next : T ≃ T)
    (width : ∀ t, (rows t).right = (rows (next t)).left) (t : T) (a b : ℕ)
    (evt : rows t = rowOfSplice a b 2 0)
    (h : a+1<2*(rows t).left) :
    (rawBoundary rows next width).SameCycle
      (cutDart rows next width t (.inl ⟨a,by omega⟩))
      (cutDart rows next width t (.inl ⟨a+1,h⟩)) := by
  let hi : Fin (rows t).left := ⟨(a+1)/2,by omega⟩
  let lo : Fin (rows t).left := ⟨a/2,by omega⟩
  have rule : rankRule (rows t) (.L lo.val) = .L hi.val := by
    change rankRule (rows t) (.L (a/2)) = .L ((a+1)/2)
    rw [evt]; exact death_partner a b
  have step := cutDart_follow rows next width t (.inl lo) (.inl hi) rule
  change rawBoundary rows next width (cutDart _ _ _ _ (.inl (oddRail lo))) = cutDart _ _ _ _ (.inl (evenRail hi)) at step
  by_cases par : a%2=0
  · have i : evenRail hi = ⟨a,by omega⟩ := by apply Fin.ext; change 2*((a+1)/2)=a; omega
    have j : oddRail lo = ⟨a+1,h⟩ := by apply Fin.ext; change 2*(a/2)+1=a+1; omega
    rw [i,j] at step
    exact adjacent_sameCycle _ (.inr step)
  · have i : evenRail hi = ⟨a+1,h⟩ := by apply Fin.ext; change 2*((a+1)/2)=a+1; omega
    have j : oddRail lo = ⟨a,by omega⟩ := by apply Fin.ext; change 2*(a/2)+1=a; omega
    rw [i,j] at step
    exact adjacent_sameCycle _ (.inl step)

/-- The bottom boundary dart in a nonempty augmented chamber. -/
def groundSlot (rows : T → CutRow) (t : T) (pos : 0<(rows t).right) :
    SweepSlots rows :=
  ⟨t,.inr ⟨(rows t).right-1,by omega⟩⟩

theorem groundSlot_eq (rows : T → CutRow) (next : T ≃ T)
    (width : ∀ t, (rows t).right = (rows (next t)).left)
    (t : T) (pos : 0<(rows t).right) :
    groundSlot rows t pos = chamberDart rows next width t ⟨2*(rows t).right-1,by omega⟩ := by
  have mod : (2*(rows t).right-1)%2 ≠ 0 := by omega
  simp [groundSlot,chamberDart,mod]
  omega

theorem ground_follows (rows : T → CutRow) (next : T ≃ T)
    (width : ∀ t, (rows t).right = (rows (next t)).left)
    (pos : ∀ t, 0<(rows t).right)
    (bottom : ∀ t, Through (rows t) (2*(rows t).left-1) (2*(rows t).right-1)) (t : T) :
    rawBoundary rows next width (groundSlot rows t (pos t)) =
      groundSlot rows (next t) (pos _) := by
  unfold groundSlot
  rw [rawBoundary_right]
  apply congrArg (fun z => Sigma.mk (next t) z)
  apply sideRank_injective
  rw [local_rank_follows]
  have ar := pos t
  have br := pos (next t)
  have wl := width t
  have rule := (bottom (next t)).2.1 (by omega)
  change rankRule (rows (next t)) (.L ((rows t).right-1)) =
    .R ((rows (next t)).right-1)
  simpa only [show (2*(rows (next t)).left-1)/2 = (rows t).right-1 by omega,
              show (2*(rows (next t)).right-1)/2 = (rows (next t)).right-1 by omega] using rule

/-- Exactly the bottom darts are excluded by the polygon predicate inside. -/
theorem offPolygon_iff (rows : T → CutRow) (next : T ≃ T)
    (width : ∀ t, (rows t).right = (rows (next t)).left) (inside : Bool)
    (d : SweepSlots rows) :
    ¬onPolygon rows next width inside d ↔
      inside=true ∧ ∃ (t : T) (h : 0<(rows t).right), d=groundSlot rows t h := by
  obtain ⟨⟨t,k⟩,rfl⟩ := (chamberEquiv rows next width).surjective d
  rw [chamberEquiv_apply,onPolygon_chamberDart]
  have hk := k.isLt
  constructor
  · intro off
    cases inside with
    | false => simp at off
    | true =>
      have pos : 0<(rows t).right := by omega
      refine ⟨rfl,t,pos,?_⟩
      rw [groundSlot_eq rows next width t pos]
      apply congrArg (chamberDart rows next width t)
      apply Fin.ext
      change k.val=2*(rows t).right-1
      simp at off
      omega
  · rintro ⟨rfl,s,hs,e⟩
    rw [groundSlot_eq rows next width s hs, ← chamberEquiv_apply,
        ← chamberEquiv_apply] at e
    have e' := (chamberEquiv rows next width).injective e
    have et : t=s := congrArg Sigma.fst e'
    have kf := congrArg (fun x : Σ i, Fin (2*(rows i).right) => x.snd.val) e'
    change k.val=2*(rows s).right-1 at kf
    subst s
    simp
    omega

/-- In each chamber the bottom dart runs directly to the next bottom dart.
Bijectivity of the boundary then yields invariance of the polygon predicate
in both directions, including the empty-ground outside case. -/
theorem polygon_invariant (rows : T → CutRow) (next : T ≃ T)
    (width : ∀ t, (rows t).right = (rows (next t)).left) (inside : Bool)
    (pos : inside=true → ∀ t, 0<(rows t).right)
    (bottom : inside=true → ∀ t, Through (rows t) (2*(rows t).left-1) (2*(rows t).right-1))
    (d : SweepSlots rows) :
    onPolygon rows next width inside (rawBoundary rows next width d) ↔
      onPolygon rows next width inside d := by
  apply not_iff_not.mp
  rw [offPolygon_iff,offPolygon_iff]
  constructor
  · rintro ⟨hin,t,h,eq⟩
    refine ⟨hin,next.symm t,pos hin _,?_⟩
    apply (rawBoundary rows next width).injective
    rw [ground_follows rows next width (pos hin) (bottom hin)]
    simpa using eq
  · rintro ⟨hin,t,h,rfl⟩
    exact ⟨hin,next t,pos hin _,ground_follows rows next width (pos hin) (bottom hin) t⟩

/-- All ground darts lie in one connected boundary orbit around the cyclic
angular chambers. -/
theorem ground_connected {N : ℕ} (rows : Fin N → CutRow)
    (width : ∀ t, (rows t).right = (rows (finRotate N t)).left) (inside : Bool)
    (pos : inside=true → ∀ t, 0<(rows t).right)
    (bottom : inside=true → ∀ t, Through (rows t) (2*(rows t).left-1) (2*(rows t).right-1))
    (d e : SweepSlots rows) (hd : ¬onPolygon rows (finRotate N) width inside d)
    (he : ¬onPolygon rows (finRotate N) width inside e) :
    (rawBoundary rows (finRotate N) width).SameCycle d e := by
  obtain ⟨hin,t,_,rfl⟩ := (offPolygon_iff rows _ width inside d).mp hd
  obtain ⟨_,s,_,rfl⟩ := (offPolygon_iff rows _ width inside e).mp he
  apply cyclic_edge_fragments _ (fun i => groundSlot rows i (pos hin i)) _ t s
  intro i
  exact adjacent_sameCycle _ (.inl (ground_follows rows _ width (pos hin) (bottom hin) i))

theorem raw_trace_signed_difference (rows : T → CutRow) (next : T ≃ T)
    (width : ∀ t, (rows t).right = (rows (next t)).left) (inside : Bool)
    (hcover : (rawBoundary rows next width).support = Finset.univ)
    (hout : inside = false → (rawBoundary rows next width).IsCycle)
    (hin : inside = true → ∃ polygon ground : Perm (SweepSlots rows),
      polygon.IsCycle ∧ ground.IsCycle ∧ polygon.Disjoint ground ∧
      rawBoundary rows next width = polygon*ground) :
    ∃ z : ℤ, (rowTotal (fun t => (rows t).event.leaf) : ℤ) -
      (rowTotal (fun t => (rows t).event.triple) : ℤ) =
        4*z + (if inside then 0 else 2) := by
  apply signed_fold_difference inside
  exact indexed_trace_fold_parity (rawCutIndex rows) (rawStripIndex rows next width)
    inside hcover hout hin


/-- An independently enumerated cyclic trace supplies the boundary condition
pointwise. Length p counts the subdivided polygon fragments. Length g is zero
outside and positive inside. A component may be traversed backwards without
affecting its permutation signature. -/
theorem raw_trace_from_enumeration (rows : T → CutRow) (next : T ≃ T)
    (width : ∀ t, (rows t).right = (rows (next t)).left) (inside : Bool)
    {p g : ℕ} (hp : 0<p) (hg : (0<g) ↔ inside=true)
    (index : SweepSlots rows ≃ (Fin p ⊕ Fin g)) (reversePoly reverseGround : Bool)
    (follow : ∀ d, index (rawBoundary rows next width d) =
      Perm.sumCongr (if reversePoly then (finRotate p)⁻¹ else finRotate p)
        (if reverseGround then (finRotate g)⁻¹ else finRotate g) (index d)) :
    (rowTotal fun t => (rows t).event.leaf) % 4 =
      ((rowTotal fun t => (rows t).event.triple) + (if inside then 0 else 2)) % 4 := by
  let cut := rawCutIndex rows
  let stripe := rawStripIndex rows next width
  have commute : index.permCongr (rawBoundary rows next width) =
      Perm.sumCongr (if reversePoly then (finRotate p)⁻¹ else finRotate p)
        (if reverseGround then (finRotate g)⁻¹ else finRotate g) := by
    ext x
    simpa using follow (index.symm x)
  have hsign := congrArg Perm.sign commute
  rw [Perm.sign_permCongr, Perm.sign_sumCongr] at hsign
  have spin (n : ℕ) (b : Bool) :
      Perm.sign (if b then (finRotate n)⁻¹ else finRotate n) = (-1)^(n-1) := by
    cases b <;> simp [sign_finRotate]
  rw [spin, spin, ← pow_add] at hsign
  have localSign : Perm.sign (rawBoundary rows next width) =
      (-1 : ℤˣ)^((rowTotal fun t => (rows t).ordinary) +
                   (rowTotal fun t => (rows t).right)) := by
    simp [rawBoundary,indexedBoundary,pow_add,cutTurn_sign,pairStrips_sign]
  rw [localSign] at hsign
  have h := equal_sign_parity _ _ hsign
  have hc := Fintype.card_congr cut
  have hs := Fintype.card_congr stripe
  have hi := Fintype.card_congr index
  simp only [CutDarts,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] at hc hs hi
  cases inside with
  | false =>
    have hz : ¬0<g := fun h => Bool.noConfusion (hg.mp h)
    change _ % 4 = (_ + 2) % 4
    omega
  | true =>
    have hz : 0<g := hg.mpr rfl
    change _ % 4 = (_ + 0) % 4
    omega

/-- Local path connectivity of the original polygon fragments and the ground
fragments is enough. A global orientation or explicit enumeration of the
subdivided polygon is unnecessary. -/
theorem raw_trace_from_components (rows : T → CutRow) (next : T ≃ T)
    (width : ∀ t, (rows t).right = (rows (next t)).left) (inside : Bool)
    (poly : SweepSlots rows → Prop)
    (invariant : ∀ d, poly (rawBoundary rows next width d) ↔ poly d)
    (polygonPresent : ∃ d, poly d)
    (groundPresent : (∃ d, ¬ poly d) ↔ inside=true)
    (polygonLinked : ∀ d e, poly d → poly e → (rawBoundary rows next width).SameCycle d e)
    (groundLinked : ∀ d e, ¬ poly d → ¬ poly e → (rawBoundary rows next width).SameCycle d e) :
    (rowTotal fun t => (rows t).event.leaf) % 4 =
      ((rowTotal fun t => (rows t).event.triple) + (if inside then 0 else 2)) % 4 := by
  classical
  let p := rawBoundary rows next width
  let p₁ := p.subtypePerm invariant
  let p₂ : Perm {d // ¬poly d} := p.subtypePerm (fun d => not_congr (invariant d))
  have hjoin : (Equiv.sumCompl poly).permCongr (Perm.sumCongr p₁ p₂) = p := by
    apply Equiv.ext
    intro d
    obtain ⟨d,rfl⟩ := (Equiv.sumCompl poly).surjective d
    cases d <;> simp [Equiv.permCongr_apply,p₁,p₂]
  have h₁ := sign_transitive p₁ (fun x y =>
    (polygonLinked x y x.property y.property).subtypePerm)
  have h₂ := sign_transitive p₂ (fun x y =>
    (groundLinked x y x.property y.property).subtypePerm)
  have hsign := congrArg Perm.sign hjoin
  rw [Perm.sign_permCongr,Perm.sign_sumCongr,h₁,h₂,← pow_add] at hsign
  have localSign : Perm.sign p =
      (-1 : ℤˣ)^((rowTotal fun t => (rows t).ordinary) +
                   (rowTotal fun t => (rows t).right)) := by
    simp [p,rawBoundary,indexedBoundary,pow_add,cutTurn_sign,pairStrips_sign]
  rw [localSign] at hsign
  have h := equal_sign_parity _ _ hsign
  have hc := Fintype.card_congr (rawCutIndex rows)
  have hs := Fintype.card_congr (rawStripIndex rows next width)
  have hi := Fintype.card_congr (Equiv.sumCompl poly)
  simp only [CutDarts,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] at hc hs hi
  have hpos : 0<Fintype.card {d // poly d} :=
    Fintype.card_pos_iff.mpr (nonempty_subtype.mpr polygonPresent)
  have hg : 0<Fintype.card {d // ¬ poly d} ↔ inside=true :=
    Fintype.card_pos_iff.trans (nonempty_subtype.trans groundPresent)
  cases inside with
  | false =>
    have hz : ¬0<Fintype.card {d // ¬poly d} := fun h => Bool.noConfusion (hg.mp h)
    change _ % 4 = (_ + 2) % 4
    omega
  | true =>
    have hz := hg.mpr rfl
    change _ % 4 = (_ + 0) % 4
    omega

/-- Cusp congruence for one polygon whose linked edge fragments occupy all
nonground darts. The ground orbit, its contribution and the signatures are
derived from the augmented rows. -/
theorem raw_trace_of_polygon_links {N : ℕ} (hN : 0<N) (rows : Fin N → CutRow)
    (width : ∀ t, (rows t).right = (rows (finRotate N t)).left) (inside : Bool)
    (pos : inside=true → ∀ t, 0<(rows t).right)
    (bottom : inside=true → ∀ t, Through (rows t) (2*(rows t).left-1) (2*(rows t).right-1))
    (polyPresent : ∃ d, onPolygon rows (finRotate N) width inside d)
    (polyLinked : ∀ d e, onPolygon rows (finRotate N) width inside d →
      onPolygon rows (finRotate N) width inside e →
      (rawBoundary rows (finRotate N) width).SameCycle d e) :
    (rowTotal fun t => (rows t).event.leaf) % 4 =
      ((rowTotal fun t => (rows t).event.triple) + (if inside then 0 else 2)) % 4 := by
  apply raw_trace_from_components rows _ width inside (onPolygon rows _ width inside)
    (polygon_invariant rows _ width inside pos bottom) polyPresent _ polyLinked
    (ground_connected rows width inside pos bottom)
  constructor
  · rintro ⟨d,hd⟩
    exact ((offPolygon_iff rows _ width inside d).mp hd).1
  · intro hin
    let t : Fin N := ⟨0,hN⟩
    refine ⟨groundSlot rows t (pos hin t), (offPolygon_iff rows _ width inside _).mpr ?_⟩
    exact ⟨hin,t,pos hin t,rfl⟩

omit [DecidableEq T] in
/-- A marked original vertex set can be counted as nonzero rows of a binary
event indicator. This works with dummy quarter-turn cuts as well as genuine
regular vertex events. -/
theorem rowTotal_eq_marked {V : Type*} (atCut : V ↪ T) (P : V → Prop)
    (g : T → ℕ) (binary : ∀ t, g t ≤ 1)
    (atVertex : ∀ v, P v ↔ g (atCut v) = 1)
    (noExtra : ∀ t, g t = 1 → t ∈ Set.range atCut) :
    rowTotal g = Nat.card {v // P v} := by
  classical
  let f : {v // P v} → Σ t, Fin (g t) := fun v =>
    ⟨atCut v.val, ⟨0, by have := (atVertex v.val).mp v.property; omega⟩⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro v w he
      apply Subtype.ext
      exact atCut.injective (congrArg Sigma.fst he)
    · rintro ⟨t,j⟩
      have hj := j.isLt
      have hb := binary t
      have one : g t = 1 := by omega
      obtain ⟨v,rfl⟩ := noExtra t one
      refine ⟨⟨v,(atVertex v).mpr one⟩,?_⟩
      simp only [f, Sigma.mk.inj_iff, heq_eq_eq, true_and]
      apply Fin.ext
      change 0 = j.val
      omega
  simpa [rowTotal] using (Nat.card_congr (Equiv.ofBijective f hbij)).symm

end Assembly



end PolarFolds

namespace UnitPolygonVisibility.RawSweep

open PolarFolds

variable {E V : Type*} [DecidableEq E] {N : ℕ} (S : RawSweep E V (Fin N))

/-- Add a bottom boundary at the pole precisely in the odd-stack case. -/
abbrev groundCount (anchor : Fin N) := (S.inside anchor).toNat

theorem augmented_even (anchor t : Fin N) :
    ((S.stack t).length+S.groundCount anchor)%2=0 := by
  have h := S.sector_parity anchor t
  by_cases hp : (S.stack anchor).length%2=1 <;> simp [groundCount,inside,hp] <;> omega

/-- A cut's top-down rank prefix is the outer suffix of the radially increasing
stack. The extra bottom boundary follows the whole stack when the pole is inside. -/
def vertexRow (anchor : Fin N) (v : V) : CutRow :=
  rowOfSplice (S.post v).length ((S.pre v).length+S.groundCount anchor)
    (S.gone v).length (S.born v).length

theorem vertex_shape (v : V) :
    (S.gone v).length=(S.born v).length ∨
    (S.gone v).length=0 ∧ (S.born v).length=2 ∨
    (S.gone v).length=2 ∧ (S.born v).length=0 := by
  rcases S.shape v with h|h|h <;> omega

theorem vertexRow_double (anchor : Fin N) (v : V) :
    2*(S.vertexRow anchor v).left = (S.stack (S.left v)).length+S.groundCount anchor ∧
    2*(S.vertexRow anchor v).right = (S.stack (S.right v)).length+S.groundCount anchor := by
  have hl := S.augmented_even anchor (S.left v)
  have hr := S.augmented_even anchor (S.right v)
  rw [S.left_eq v] at hl ⊢
  rw [S.right_eq v] at hr ⊢
  simp only [List.length_append] at hl hr ⊢
  have he : ((S.post v).length+(S.gone v).length+((S.pre v).length+S.groundCount anchor))%2=0 := by omega
  have hh := spliceRow_widths (S.vertex_shape v) he
  change 2*(rowOfSplice _ _ _ _).left=_ ∧ 2*(rowOfSplice _ _ _ _).right=_
  rw [hh.1,hh.2]
  omega

noncomputable def bandRows (ev : V ↪ Fin N) (anchor t : Fin N) : CutRow := by
  classical
  exact if h : ∃ v, ev v=t then S.vertexRow anchor h.choose else
    rowOfSplice 0 ((S.stack t).length+S.groundCount anchor) 0 0

theorem bandRows_event (ev : V ↪ Fin N) (anchor : Fin N) (v : V) :
    S.bandRows ev anchor (ev v) = S.vertexRow anchor v := by
  classical
  have h : ∃ u, ev u=ev v := ⟨v,rfl⟩
  simp only [bandRows,dif_pos h,ev.injective h.choose_spec]

theorem bandRows_dummy (ev : V ↪ Fin N) (anchor t : Fin N) (h : ∀ v, ev v≠t) :
    S.bandRows ev anchor t = rowOfSplice 0 ((S.stack t).length+S.groundCount anchor) 0 0 := by
  classical
  exact dif_neg (by simpa using h)

theorem bandRows_right_double (ev : V ↪ Fin N) (anchor : Fin N)
    (hr : ∀ v, S.right v=ev v) (t : Fin N) :
    2*(S.bandRows ev anchor t).right = (S.stack t).length+S.groundCount anchor := by
  classical
  by_cases h : ∃v, ev v=t
  · obtain ⟨v,rfl⟩ := h
    rw [S.bandRows_event,←hr]
    exact (S.vertexRow_double anchor v).2
  · rw [S.bandRows_dummy ev anchor t (by simpa using h)]
    have hh := S.augmented_even anchor t
    simp [rowOfSplice,CutRow.right,RankEvent.right]
    omega

theorem bandRows_left_double (ev : V ↪ Fin N) (anchor : Fin N)
    (hl : ∀ v, S.left v=(finRotate N).symm (ev v))
    (dummy : ∀ t, (∀ v, ev v≠t) → S.stack ((finRotate N).symm t)=S.stack t) (t : Fin N) :
    2*(S.bandRows ev anchor t).left = (S.stack ((finRotate N).symm t)).length+S.groundCount anchor := by
  classical
  by_cases h : ∃v, ev v=t
  · obtain ⟨v,rfl⟩ := h
    rw [S.bandRows_event,←hl]
    exact (S.vertexRow_double anchor v).1
  · have h' : ∀ v, ev v≠t := by simpa using h
    rw [S.bandRows_dummy ev anchor t h',dummy t h']
    have hh := S.augmented_even anchor t
    simp [rowOfSplice,CutRow.left,RankEvent.left]
    omega

theorem bandRows_width (ev : V ↪ Fin N) (anchor : Fin N)
    (hl : ∀ v, S.left v=(finRotate N).symm (ev v)) (hr : ∀ v, S.right v=ev v)
    (dummy : ∀ t, (∀ v, ev v≠t) → S.stack ((finRotate N).symm t)=S.stack t) (t : Fin N) :
    (S.bandRows ev anchor t).right=(S.bandRows ev anchor (finRotate N t)).left := by
  have h₁ := S.bandRows_right_double ev anchor hr t
  have h₂ := S.bandRows_left_double ev anchor hl dummy (finRotate N t)
  rw [Equiv.symm_apply_apply] at h₂
  omega

private theorem vertexRow_leaf_iff (anchor : Fin N) (v : V) :
    (S.Double v ∧ ((S.pre v).length+S.groundCount anchor)%2=0) ↔
      (S.vertexRow anchor v).event.leaf=1 := by
  have hl := S.augmented_even anchor (S.left v)
  rw [S.left_eq v] at hl
  simp only [List.length_append] at hl
  rw [vertexRow,spliceRow_leaf]
  unfold Double
  rcases S.shape v with ⟨g,b⟩|⟨g,b⟩|⟨g,b⟩ <;> rw [g] at hl <;> simp [g,b] <;> omega

private theorem vertexRow_triple_iff (anchor : Fin N) (v : V) :
    (S.Double v ∧ ((S.pre v).length+S.groundCount anchor)%2=1) ↔
      (S.vertexRow anchor v).event.triple=1 := by
  have hl := S.augmented_even anchor (S.left v)
  rw [S.left_eq v] at hl
  simp only [List.length_append] at hl
  rw [vertexRow,spliceRow_triple]
  unfold Double
  rcases S.shape v with ⟨g,b⟩|⟨g,b⟩|⟨g,b⟩ <;> rw [g] at hl <;> simp [g,b] <;> omega

theorem bandRows_leaf (ev : V ↪ Fin N) (anchor : Fin N) :
    (rowTotal fun t => (S.bandRows ev anchor t).event.leaf) = S.foldCount anchor true := by
  apply rowTotal_eq_marked ev
  · intro t
    cases (S.bandRows ev anchor t).event <;> decide
  · intro v; rw [S.bandRows_event]; exact S.vertexRow_leaf_iff anchor v
  · intro t ht
    by_contra h
    have hh : ∀ v, ev v≠t := fun v he => h ⟨v,he⟩
    rw [S.bandRows_dummy ev anchor t hh,spliceRow_leaf] at ht
    simp at ht

theorem bandRows_triple (ev : V ↪ Fin N) (anchor : Fin N) :
    (rowTotal fun t => (S.bandRows ev anchor t).event.triple) = S.foldCount anchor false := by
  apply rowTotal_eq_marked ev
  · intro t
    cases (S.bandRows ev anchor t).event <;> decide
  · intro v; rw [S.bandRows_event]; exact S.vertexRow_triple_iff anchor v
  · intro t ht
    by_contra h
    have hh : ∀ v, ev v≠t := fun v he => h ⟨v,he⟩
    rw [S.bandRows_dummy ev anchor t hh,spliceRow_triple] at ht
    simp at ht

end UnitPolygonVisibility.RawSweep

namespace UnitPolygonVisibility.RawSweep

open PolarFolds
variable {E V : Type*} [DecidableEq E] {N : ℕ} (S : RawSweep E V (Fin N))

/-- A persistent crossing obeys the actual arithmetic rule of the band row. -/
theorem through_vertex_rank (ev : V ↪ Fin N) (anchor : Fin N) {v : V} {e : E}
    (hl : e ∈ S.stack (S.left v)) (hr : e ∈ S.stack (S.right v)) :
    Through (S.bandRows ev anchor (ev v)) (S.highRank (S.left v) e) (S.highRank (S.right v) e) := by
  rw [S.bandRows_event]; unfold vertexRow
  rcases S.through_ranks hl hr with ⟨k,hk,le,re⟩ | ⟨k,_,le,re⟩
  · rw [le,re]; exact through_above _ _ _ _ _ hk
  · rw [le,re]; exact through_below _ _ _ _ _ (S.vertex_shape v)

/-- A dummy cut has unchanged labels and rank in both neighboring chambers. -/
theorem through_dummy_rank (ev : V ↪ Fin N) (anchor t : Fin N) (hn : ∀ v, ev v ≠ t)
    (dummy : S.stack ((finRotate N).symm t) = S.stack t) (e : E) :
    Through (S.bandRows ev anchor t) (S.highRank ((finRotate N).symm t) e) (S.highRank t e) := by
  rw [S.bandRows_dummy ev anchor t hn]; simp only [highRank,dummy]; exact through_steady _ _ _ _

/-- A regular event joins its departing edge to its arriving edge across the cut. -/
theorem through_regular_rank (ev : V ↪ Fin N) (anchor : Fin N) {v : V} {e f : E}
    (hg : S.gone v = [e]) (hb : S.born v = [f]) :
    Through (S.bandRows ev anchor (ev v)) (S.highRank (S.left v) e) (S.highRank (S.right v) f) := by
  have ⟨hl,hr⟩ := S.regular_ranks hg hb
  rw [S.bandRows_event,hl,hr]; unfold vertexRow; rw [hg,hb]; exact through_steady _ _ _ _

end UnitPolygonVisibility.RawSweep

namespace UnitPolygonVisibility
open PolarFolds

variable {E V : Type*} [DecidableEq E] {N : ℕ} [NeZero N]

/-- Sector indexing of the band permutation used for local orbit links. -/
structure TraceData (S : RawSweep E V (Fin N)) where
  ev : V ↪ Fin N
  anchor : Fin N
  left_at : ∀ v, S.left v = (finRotate N).symm (ev v)
  right_at : ∀ v, S.right v = ev v
  dummy : ∀ t, (∀ v, ev v ≠ t) → S.stack ((finRotate N).symm t) = S.stack t

namespace TraceData
variable {S : RawSweep E V (Fin N)} (B : TraceData S)

noncomputable abbrev rows := S.bandRows B.ev B.anchor

theorem width : ∀ t, (B.rows t).right = (B.rows (finRotate N t)).left :=
  S.bandRows_width B.ev B.anchor B.left_at B.right_at B.dummy

noncomputable abbrev boundary := rawBoundary B.rows (finRotate N) B.width

private theorem bound {t : Fin N} {e : E} (h : e ∈ S.stack t) :
    S.highRank t e < 2*(B.rows t).right := by
  have hi := List.idxOf_lt_length_of_mem (show e ∈ (S.stack t).reverse by simpa using h)
  simp only [List.length_reverse] at hi
  rw [S.bandRows_right_double B.ev B.anchor B.right_at t]; unfold RawSweep.highRank; omega

/-- Canonical raw boundary dart for this ordinary edge fragment. -/
noncomputable def point (t : Fin N) (e : E) (h : e ∈ S.stack t) : SweepSlots B.rows :=
  chamberDart B.rows (finRotate N) B.width t ⟨S.highRank t e,B.bound h⟩

private theorem eq_left {t : Fin N} {e : E} (h : e ∈ S.stack ((finRotate N).symm t))
    (k : Fin (2*(B.rows t).left)) (hk : k.val = S.highRank ((finRotate N).symm t) e) :
    cutDart B.rows (finRotate N) B.width t (.inl k) = B.point _ e h := by
  change chamberDart _ _ _ _ _ = chamberDart _ _ _ _ _
  congr 1; exact Fin.ext hk

private theorem eq_right {t : Fin N} {e : E} (h : e ∈ S.stack t)
    (k : Fin (2*(B.rows t).right)) (hk : k.val = S.highRank t e) :
    cutDart B.rows (finRotate N) B.width t (.inr k) = B.point _ e h := by
  change chamberDart _ _ _ _ _ = chamberDart _ _ _ _ _
  congr 1; exact Fin.ext hk

/-- Translate an abstract transport rule at the actual crossing ranks into a
SameCycle assertion for the concrete boundary permutation. -/
private theorem through {t : Fin N} {e f : E} (hleft : e ∈ S.stack ((finRotate N).symm t))
    (hright : f ∈ S.stack t) (rule : Through (B.rows t) (S.highRank ((finRotate N).symm t) e) (S.highRank t f)) :
    B.boundary.SameCycle (B.point _ e hleft) (B.point _ f hright) := by
  let k : Fin (2*(B.rows t).left) := ⟨S.highRank ((finRotate N).symm t) e,by
    have h := B.bound hleft
    have w := B.width ((finRotate N).symm t)
    simp only [Equiv.apply_symm_apply] at w
    omega⟩
  let l : Fin (2*(B.rows t).right) := ⟨S.highRank t f,B.bound hright⟩
  have follow := cutDart_through B.rows (finRotate N) B.width t k l rule
  rw [B.eq_left hleft k rfl,B.eq_right hright l rfl] at follow
  exact follow

/-- Interior tick crossed by the same polygon edge, including genuine vertex
rays belonging to entirely different edges. -/
theorem within (e : E) (t : Fin N) (hl : e ∈ S.stack t) (hr : e ∈ S.stack (finRotate N t)) :
    B.boundary.SameCycle (B.point _ e hl) (B.point _ e hr) := by
  let u := finRotate N t
  have hu : (finRotate N).symm u = t := (finRotate N).symm_apply_apply t
  have hleft : e ∈ S.stack ((finRotate N).symm u) := hu.symm ▸ hl
  have rule : Through (B.rows u) (S.highRank ((finRotate N).symm u) e) (S.highRank u e) := by
    by_cases hex : ∃ v, B.ev v = u
    · obtain ⟨v,hv⟩ := hex
      have first : S.left v = (finRotate N).symm u := (B.left_at v).trans (congrArg _ hv)
      have last : S.right v = u := (B.right_at v).trans hv
      have r := S.through_vertex_rank B.ev B.anchor (v:=v) (e:=e)
        (by rw [first]; exact hleft) (by rw [last]; exact hr)
      simpa only [first,last,hv] using r
    · have no : ∀ v, B.ev v ≠ u := fun v h => hex ⟨v,h⟩
      exact S.through_dummy_rank B.ev B.anchor u no (B.dummy u no) e
  have result := B.through hleft hr rule
  simpa only [hu] using result

/-- A pair of concrete polygon labels is connected somewhere along their two
chains of fragments; all fragments on each single edge are linked by `within`. -/
def Joined (e f : E) : Prop := ∃ (s t : Fin N) (hs : e ∈ S.stack s) (ht : f ∈ S.stack t),
  B.boundary.SameCycle (B.point s e hs) (B.point t f ht)

private theorem joined_symm {e f : E} (h : B.Joined e f) : B.Joined f e := by
  obtain ⟨s,t,hs,ht,hc⟩ := h; exact ⟨t,s,ht,hs,hc.symm⟩

private theorem joined_regular {v : V} {e f : E} (hg : S.gone v = [e]) (hb : S.born v = [f]) : B.Joined e f := by
  let t := B.ev v
  have hl : e ∈ S.stack ((finRotate N).symm t) := by
    change e ∈ S.stack ((finRotate N).symm (B.ev v))
    rw [←B.left_at,S.left_eq,hg]; simp
  have hr : f ∈ S.stack t := by
    change f ∈ S.stack (B.ev v)
    rw [←B.right_at,S.right_eq,hb]; simp
  have rule := S.through_regular_rank B.ev B.anchor hg hb
  refine ⟨_,_,hl,hr,B.through hl hr ?_⟩
  simpa only [B.left_at,B.right_at] using rule

private theorem joined_birth {v : V} {lo hi : E} (gone : S.gone v = []) (born : S.born v = [lo,hi]) : B.Joined hi lo := by
  let t := B.ev v
  let a := (S.post v).length
  let b := (S.pre v).length + S.groundCount B.anchor
  have hmm : hi ∈ S.stack t ∧ lo ∈ S.stack t := by
    change _ ∈ S.stack (B.ev v) ∧ _ ∈ S.stack (B.ev v)
    rw [← B.right_at,S.right_eq,born]; simp
  obtain ⟨hh,hl⟩ := hmm
  have ⟨rh,rl⟩ := S.birth_ranks born
  rw [B.right_at] at rh rl
  have event : B.rows t = rowOfSplice a b 0 2 := by
    change S.bandRows B.ev B.anchor (B.ev v) = _
    rw [S.bandRows_event]; simp [RawSweep.vertexRow,a,b,gone,born]
  have n : a+1 < 2*(B.rows t).right := by
    have h := B.bound hl; change S.highRank (B.ev v) lo < _ at h; rw [rl] at h; exact h
  have follow := cutDart_birth B.rows (finRotate N) B.width t a b event n
  rw [B.eq_right hh _ rh.symm,B.eq_right hl _ rl.symm] at follow
  exact ⟨t,t,hh,hl,follow⟩

private theorem joined_death {v : V} {lo hi : E} (gone : S.gone v = [lo,hi]) (born : S.born v = []) : B.Joined hi lo := by
  let t := B.ev v
  let u := (finRotate N).symm t
  let a := (S.post v).length
  let b := (S.pre v).length + S.groundCount B.anchor
  have hmm : hi ∈ S.stack u ∧ lo ∈ S.stack u := by
    change _ ∈ S.stack ((finRotate N).symm (B.ev v)) ∧ _ ∈ S.stack ((finRotate N).symm (B.ev v))
    rw [←B.left_at,S.left_eq,gone]; simp
  obtain ⟨hh,hl⟩ := hmm
  have ⟨rh,rl⟩ := S.death_ranks gone
  rw [B.left_at] at rh rl
  have event : B.rows t = rowOfSplice a b 2 0 := by
    change S.bandRows B.ev B.anchor (B.ev v) = _
    rw [S.bandRows_event]; simp [RawSweep.vertexRow,a,b,gone,born]
  have n : a+1 < 2*(B.rows t).left := by
    have h := B.bound hl; change S.highRank ((finRotate N).symm (B.ev v)) lo < 2*(B.rows u).right at h
    rw [rl] at h; have w := B.width u
    have e : finRotate N u = t := (finRotate N).apply_symm_apply t
    rw [e] at w; rw [←w]; exact h
  have follow := cutDart_death B.rows (finRotate N) B.width t a b event n
  rw [B.eq_left hh _ rh.symm,B.eq_left hl _ rl.symm] at follow
  exact ⟨u,u,hh,hl,follow⟩

/-- The local link at every original vertex, independent of which incident
edge comes first in the radial ordering. -/
theorem across (incoming outgoing : V ≃ E) (incident : S.Incident incoming outgoing)
    (dist : ∀ v, incoming v ≠ outgoing v) (v : V) : B.Joined (incoming v) (outgoing v) := by
  have transfer (x y : E) (hi : incoming v = x ∨ incoming v = y)
      (ho : outgoing v = x ∨ outgoing v = y) (hj : B.Joined x y) : B.Joined (incoming v) (outgoing v) := by
    rcases hi with h | h <;> rcases ho with k | k
    · exact (dist v (h.trans k.symm)).elim
    · simpa only [h,k] using hj
    · simpa only [h,k] using B.joined_symm hj
    · exact (dist v (h.trans k.symm)).elim
  have hi := (incident v _).mpr (Or.inl (rfl : incoming v=incoming v))
  have ho := (incident v _).mpr (Or.inr (rfl : outgoing v=outgoing v))
  have two {l : List E} (h : l.length=2) : ∃ x y, l=[x,y] := by
    cases l with
    | nil => simp at h
    | cons a l => obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp (show l.length=1 by simpa using h); exact ⟨a,b,rfl⟩
  rcases S.shape v with ⟨g,n⟩ | ⟨g,n⟩ | ⟨g,n⟩
  · obtain ⟨x,hx⟩ := List.length_eq_one_iff.mp g
    obtain ⟨y,hy⟩ := List.length_eq_one_iff.mp n
    exact transfer x y (by simpa [hx,hy] using hi) (by simpa [hx,hy] using ho) (B.joined_regular hx hy)
  · obtain ⟨x,y,hx⟩ := two g; have hy : S.born v = [] := by simpa using n
    exact transfer x y (by simpa [hx,hy] using hi) (by simpa [hx,hy] using ho) (B.joined_symm (B.joined_death hx hy))
  · obtain ⟨x,y,hy⟩ := two n; have hx : S.gone v = [] := by simpa using g
    exact transfer x y (by simpa [hx,hy] using hi) (by simpa [hx,hy] using ho) (B.joined_symm (B.joined_birth hx hy))

end TraceData

namespace TraceData
variable {n : ℕ} {S : RawSweep (Fin n) (Fin n) (Fin N)} (B : TraceData S)

/-- The subdivision of the finite polygon is a single boundary-permutation
orbit. Local transport and vertex links have already been discharged. -/
theorem polygon_fragments (start stop : Fin n → Fin N) (nondegenerate : ∀ e, start e ≠ stop e)
    (covered : ∀ t e, e ∈ S.stack t ↔ t ∈ UnitPolygonGrid.Sectors.arc (start e) (stop e))
    (incoming outgoing : Fin n ≃ Fin n) (incident : S.Incident incoming outgoing)
    (dist : ∀ v, incoming v ≠ outgoing v) (next_edge : ∀ e, outgoing (incoming.symm e) = finRotate n e)
    (x y : UnitPolygonFragments.Label start stop) :
    B.boundary.SameCycle (B.point x.2.val x.1 ((covered _ _).mpr x.2.property))
      (B.point y.2.val y.1 ((covered _ _).mpr y.2.property)) := by
  let P (a : UnitPolygonFragments.Label start stop) := B.point a.2.val a.1 ((covered _ _).mpr a.2.property)
  apply UnitPolygonFragments.connected start stop nondegenerate B.boundary P _ _ x y
  · intro e t hl hr; exact B.within e t ((covered _ _).mpr hl) ((covered _ _).mpr hr)
  · intro e
    have jj := B.across incoming outgoing incident dist (incoming.symm e)
    rw [Equiv.apply_symm_apply,next_edge] at jj
    obtain ⟨s,t,hs,ht,h⟩ := jj
    exact ⟨s,t,(covered _ _).mp hs,(covered _ _).mp ht,h⟩

end TraceData
end UnitPolygonVisibility

namespace UnitPolygonVisibility.RawSweep

open PolarFolds UnitPolygonFragments UnitPolygonGrid.Sectors

variable {E V : Type*} [DecidableEq E] {N : ℕ} (S : RawSweep E V (Fin N))

theorem bandRows_positive_inside (ev : V ↪ Fin N) (anchor : Fin N)
    (hr : ∀ v, S.right v=ev v) (hin : S.inside anchor=true) (t : Fin N) :
    0<(S.bandRows ev anchor t).right := by
  have hh := S.bandRows_right_double ev anchor hr t
  simp [groundCount,hin] at hh
  omega

theorem bandRows_through_bottom (ev : V ↪ Fin N) (anchor : Fin N)
    (hin : S.inside anchor=true) (t : Fin N) :
    Through (S.bandRows ev anchor t) (2*(S.bandRows ev anchor t).left-1)
      (2*(S.bandRows ev anchor t).right-1) := by
  classical
  by_cases h : ∃ v,ev v=t
  · obtain ⟨v,rfl⟩ := h
    rw [S.bandRows_event,vertexRow]
    have hh := S.augmented_even anchor (S.left v)
    rw [S.left_eq v] at hh
    simp only [List.length_append] at hh
    apply through_bottom _ _ _ _ _ (S.vertex_shape v)
    · omega
    · simp [groundCount,hin]
  · rw [S.bandRows_dummy ev anchor t (by simpa using h)]
    apply through_bottom _ _ _ _ _ (Or.inl rfl)
    · simpa using S.augmented_even anchor t
    · simp [groundCount,hin]

theorem highRank_lt {t : Fin N} {e : E} (h : e ∈ S.stack t) :
    S.highRank t e < (S.stack t).length := by
  simpa [highRank] using List.idxOf_lt_length_of_mem (show e ∈ (S.stack t).reverse by simpa using h)

variable (ev : V ↪ Fin N) (anchor : Fin N)
    (hl : ∀ v, S.left v=(finRotate N).symm (ev v)) (hr : ∀ v, S.right v=ev v)
    (dummy : ∀ t, (∀ v, ev v≠t) → S.stack ((finRotate N).symm t)=S.stack t)

/-- The boundary dart carried by one polygon edge in an active chamber. -/
noncomputable def edgeDart (t : Fin N) (e : E) (hm : e ∈ S.stack t) :
    SweepSlots (S.bandRows ev anchor) :=
  chamberDart _ (finRotate N) (S.bandRows_width ev anchor hl hr dummy) t
    ⟨S.highRank t e,by have := S.highRank_lt hm; have := S.bandRows_right_double ev anchor hr t; omega⟩

theorem edgeDart_onPolygon (t : Fin N) (e : E) (hm : e ∈ S.stack t) :
    onPolygon (S.bandRows ev anchor) (finRotate N) (S.bandRows_width ev anchor hl hr dummy)
      (S.inside anchor) (S.edgeDart ev anchor hl hr dummy t e hm) := by
  unfold edgeDart
  rw [onPolygon_chamberDart]
  exact (Nat.add_lt_add_right (S.highRank_lt hm) (S.groundCount anchor)).trans_eq
    (S.bandRows_right_double ev anchor hr t).symm

theorem band_polygon_present [Nonempty E] :
    ∃ d, onPolygon (S.bandRows ev anchor) (finRotate N) (S.bandRows_width ev anchor hl hr dummy)
      (S.inside anchor) d := by
  obtain ⟨e⟩ := ‹Nonempty E›
  obtain ⟨t,he⟩ := S.active e
  exact ⟨_,S.edgeDart_onPolygon ev anchor hl hr dummy t e he⟩

/-- The image consists of exactly the polygon slots. The possible bottom
ground crossing never occupies a labeled position in the reversed stack. -/
theorem edgeDart_covers (d : SweepSlots (S.bandRows ev anchor))
    (hd : onPolygon (S.bandRows ev anchor) (finRotate N) (S.bandRows_width ev anchor hl hr dummy)
      (S.inside anchor) d) :
    ∃ (t : Fin N) (e : E) (h : e ∈ S.stack t), S.edgeDart ev anchor hl hr dummy t e h=d := by
  let w := S.bandRows_width ev anchor hl hr dummy
  obtain ⟨⟨t,k⟩,rfl⟩ := (chamberEquiv (S.bandRows ev anchor) (finRotate N) w).surjective d
  rw [chamberEquiv_apply] at hd ⊢
  have hk := (onPolygon_chamberDart _ _ _ _ _ _).mp hd
  have hbound := hk.trans_eq (S.bandRows_right_double ev anchor hr t)
  have hx : k.val < (S.stack t).reverse.length := by
    rw [List.length_reverse]
    exact Nat.lt_of_add_lt_add_right hbound
  let j : Fin (S.stack t).reverse.length := ⟨k.val,hx⟩
  let e := (S.stack t).reverse.get j
  have he : e ∈ (S.stack t).reverse := List.get_mem _ _
  have hin : e ∈ S.stack t := by simpa using he
  refine ⟨t,e,hin,?_⟩
  have hnd : (S.stack t).reverse.Nodup := by simpa using S.distinct_edges t
  have hrank : S.highRank t e = k.val := List.get_idxOf hnd j
  unfold edgeDart
  congr 1
  exact Fin.ext hrank

end UnitPolygonVisibility.RawSweep

namespace UnitPolygonVisibility.RawSweep

open PolarFolds UnitPolygonFragments UnitPolygonGrid.Sectors

variable {V : Type*} {n N : ℕ} (S : RawSweep (Fin n) V (Fin N))
    (ev : V ↪ Fin N) (anchor : Fin N)
    (hl : ∀ v, S.left v=(finRotate N).symm (ev v)) (hr : ∀ v, S.right v=ev v)
    (dummy : ∀ t, (∀ v, ev v≠t) → S.stack ((finRotate N).symm t)=S.stack t)
    {start stop : Fin n → Fin N} (cover : ∀ t e, e ∈ S.stack t ↔ t ∈ arc (start e) (stop e))

noncomputable def labelPoint (x : Label start stop) : SweepSlots (S.bandRows ev anchor) :=
  S.edgeDart ev anchor hl hr dummy x.2.val x.1 ((cover _ _).mpr x.2.property)

theorem labelPoint_covers (d : SweepSlots (S.bandRows ev anchor))
    (hd : onPolygon (S.bandRows ev anchor) (finRotate N) (S.bandRows_width ev anchor hl hr dummy)
      (S.inside anchor) d) :
    ∃ x : Label start stop, S.labelPoint ev anchor hl hr dummy cover x=d := by
  obtain ⟨t,e,he,h⟩ := S.edgeDart_covers ev anchor hl hr dummy d hd
  exact ⟨⟨e,t,(cover t e).mp he⟩,h⟩

end UnitPolygonVisibility.RawSweep

namespace UnitPolygonAngles

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Four charts on the diamond. The parameter increases counterclockwise and
one full chart is exactly a quarter turn in the cyclic ordering. -/
def direction (q : Fin 4) (t : ℝ) : Plane :=
  if q.val = 0 then !₂[1-t, t]
  else if q.val = 1 then !₂[-t, 1-t]
  else if q.val = 2 then !₂[t-1, -t]
  else !₂[t, t-1]

def det (p q : Plane) : ℝ := p 0*q 1-p 1*q 0
def dot (p q : Plane) : ℝ := p 0*q 0+p 1*q 1

/-- A scalar angular key on [0,4], with the two endpoints representing
the same ray. Positive rescaling of a ray does not change this key. -/
def key (q : Fin 4) (t : ℝ) := (q.val : ℝ) + t

/-- The second ray is strictly counterclockwise by less than half a turn. -/
def leftOf (x y : ℝ) : Prop := (x < y ∧ y < x+2) ∨ (x-4 < y ∧ y < x-2)

/-- The separation is strictly between one and three quarter turns. -/
def obtuse (x y : ℝ) : Prop := (x+1 < y ∧ y < x+3) ∨ (x-3 < y ∧ y < x-1)

private theorem parallel_dot_pos {s t : ℝ} (hs : 0 < s) (hs' : s < 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) : 0 < (1-s)*(1-t)+s*t := by
  by_cases h : t = 1
  · subst t; simpa using hs
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hs')
      (sub_pos.mpr (lt_of_le_of_ne ht' h))) (mul_nonneg hs.le ht)

theorem det_pos_iff {p q : Fin 4} {s t : ℝ} (hs : 0 < s) (hs' : s < 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 < det (direction p s) (direction q t) ↔ leftOf (key p s) (key q t) := by
  have hdot := parallel_dot_pos hs hs' ht ht'
  fin_cases p <;> fin_cases q <;>
    norm_num [det, direction, key, leftOf] <;> ring_nf at hdot ⊢ <;> grind

theorem dot_neg_iff {p q : Fin 4} {s t : ℝ} (hs : 0 < s) (hs' : s < 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    dot (direction p s) (direction q t) < 0 ↔ obtuse (key p s) (key q t) := by
  have hdot := parallel_dot_pos hs hs' ht ht'
  fin_cases p <;> fin_cases q <;>
    norm_num [dot, direction, key, obtuse] <;> ring_nf at hdot ⊢ <;> grind

theorem exists_chart (p : Plane) (hx : p 0 ≠ 0) (hy : p 1 ≠ 0) :
    ∃ (q : Fin 4) (t c : ℝ), 0 < t ∧ t < 1 ∧ 0 < c ∧ p = c • direction q t := by
  rcases lt_or_gt_of_ne hx with xneg | xpos <;> rcases lt_or_gt_of_ne hy with yneg | ypos
  · have hc : 0 < -p 0-p 1 := by linarith
    refine ⟨2, -p 1/(-p 0-p 1), -p 0-p 1, div_pos (by linarith) hc,
      (div_lt_one hc).mpr (by linarith), hc, ?_⟩
    ext i; fin_cases i <;> norm_num [direction, PiLp.smul_apply] <;> field_simp <;> ring
  · have hc : 0 < -p 0+p 1 := by linarith
    refine ⟨1, -p 0/(-p 0+p 1), -p 0+p 1, div_pos (by linarith) hc,
      (div_lt_one hc).mpr (by linarith), hc, ?_⟩
    ext i; fin_cases i <;> norm_num [direction, PiLp.smul_apply] <;> field_simp <;> ring
  · have hc : 0 < p 0-p 1 := by linarith
    refine ⟨3, p 0/(p 0-p 1), p 0-p 1, div_pos xpos hc,
      (div_lt_one hc).mpr (by linarith), hc, ?_⟩
    ext i; fin_cases i <;> norm_num [direction, PiLp.smul_apply] <;> field_simp <;> ring
  · have hc : 0 < p 0+p 1 := by linarith
    refine ⟨0, p 1/(p 0+p 1), p 0+p 1, div_pos ypos hc,
      (div_lt_one hc).mpr (by linarith), hc, ?_⟩
    ext i; fin_cases i <;> norm_num [direction, PiLp.smul_apply] <;> field_simp <;> ring

theorem equal_offsets (p q : Fin 4) (t : ℝ) :
    det (direction p t) (direction q t) = 0 ∨ dot (direction p t) (direction q t) = 0 := by
  fin_cases p <;> fin_cases q <;>
    norm_num [det, dot, direction] <;> ring_nf <;> simp

theorem det_scale (a b : ℝ) (p q : Plane) :
    det (a • p) (b • q) = a*b*det p q := by simp [det, PiLp.smul_apply]; ring

theorem dot_scale (a b : ℝ) (p q : Plane) :
    dot (a • p) (b • q) = a*b*dot p q := by simp [dot, PiLp.smul_apply]; ring

/-- Every vertex has a chart label; pairwise avoidance of parallel and
perpendicular rays orders their offsets without ties. -/
theorem chart_family {V : Type*} (z : V → Plane)
    (hx : ∀ i, z i 0 ≠ 0) (hy : ∀ i, z i 1 ≠ 0)
    (hsep : ∀ i j, i ≠ j → det (z i) (z j) ≠ 0 ∧ dot (z i) (z j) ≠ 0) :
    ∃ (q : V → Fin 4) (t c : V → ℝ), Function.Injective t ∧
      ∀ i, 0 < t i ∧ t i < 1 ∧ 0 < c i ∧ z i = c i • direction (q i) (t i) := by
  choose q t c hpos hbound hc hz using fun i => exists_chart (z i) (hx i) (hy i)
  refine ⟨q,t,c,?_,fun i => ⟨hpos i,hbound i,hc i,hz i⟩⟩
  intro i j hij
  by_contra hn
  have hs := hsep i j hn
  rw [hz i, hz j, det_scale, dot_scale, hij] at hs
  rcases equal_offsets (q i) (q j) (t j) with h | h <;> simp [h] at hs

end UnitPolygonAngles

namespace UnitPolygonOrder

open Set

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The determinant in the two official Euclidean coordinates. -/
def det (p q : Plane) : ℝ := p 0*q 1 - p 1*q 0

def den (a b d : Plane) := det a d + det d b

/-- Radial coordinate of the intersection of line AB with the ray d,
in units of the given vector d. -/
noncomputable def radius (a b d : Plane) : ℝ := det a b / den a b d

theorem ray_hit {a b d : Plane} (ha : 0 ≤ det a d) (hb : 0 ≤ det d b)
    (hden : 0 < den a b d) :
    radius a b d • d ∈ segment ℝ a b := by
  refine ⟨det d b / den a b d, det a d / den a b d,
    div_nonneg hb hden.le, div_nonneg ha hden.le, ?_, ?_⟩
  · rw [← add_div, add_comm (det d b), ← den, div_self hden.ne']
  · ext i
    fin_cases i <;>
      simp [radius, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
      field_simp [hden.ne'] <;> simp [den, det] <;> ring

theorem ray_hit_open {a b d : Plane} (ha : 0 < det a d) (hb : 0 < det d b) :
    radius a b d • d ∈ openSegment ℝ a b := by
  have hd : 0 < den a b d := add_pos ha hb
  refine ⟨det d b / den a b d, det a d / den a b d,
    div_pos hb hd, div_pos ha hd, ?_, ?_⟩
  · rw [← add_div, add_comm (det d b), ← den, div_self hd.ne']
  · ext i
    fin_cases i <;>
      simp [radius, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
      field_simp [hd.ne'] <;> simp [den, det] <;> ring

theorem continuous_det_left (p : Plane) : Continuous (det p) := by
  unfold det
  fun_prop

theorem continuous_det_right (p : Plane) : Continuous (fun d => det d p) := by
  unfold det
  fun_prop

theorem continuousAt_radius {a b d : Plane} (hd : den a b d ≠ 0) :
    ContinuousAt (radius a b) d := by
  exact continuousAt_const.div
    ((continuous_det_left a).add (continuous_det_right b)).continuousAt hd

theorem determinant_identity (a b d : Plane) :
    (det a b) • d = (det d b) • a + (det a d) • b := by
  ext i
  fin_cases i <;> simp [det,PiLp.smul_apply,PiLp.add_apply] <;> ring

theorem den_pos {a b d : Plane} (hor : 0 < det a b) (hne : d ≠ 0)
    (ha : 0 ≤ det a d) (hb : 0 ≤ det d b) : 0 < den a b d := by
  rcases lt_or_eq_of_le ha with h | h
  · exact add_pos_of_pos_of_nonneg h hb
  rcases lt_or_eq_of_le hb with h' | h'
  · exact add_pos_of_nonneg_of_pos ha h'
  have he := determinant_identity a b d
  rw [← h, ← h', zero_smul, zero_smul, zero_add] at he
  exact (smul_ne_zero hor.ne' hne he).elim

theorem le_on_closed_interval {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {a b : ℝ} (hab : a < b) (h : ∀ t ∈ Ioo a b, f t ≤ g t)
    {t : ℝ} (ht : t ∈ Icc a b) : f t ≤ g t := by
  have hc : closure (Ioo a b) ⊆ {x | f x ≤ g x} := closure_minimal h (isClosed_le hf hg)
  rw [closure_Ioo hab.ne] at hc
  exact hc ht

/-- The endpoints of an angular chamber inherit each closed cone inequality
from its interior. The radial denominator stays positive at the boundary. -/
theorem closed_chamber_hit {a b : Plane} {l u : ℝ} {ray : ℝ → Plane}
    (hor : 0 < det a b) (hlu : l < u) (hc : Continuous ray)
    (hpos : ∀ x ∈ Ioo l u, 0 < det a (ray x) ∧ 0 < det (ray x) b)
    {t : ℝ} (ht : t ∈ Icc l u) (hne : ray t ≠ 0) :
    0 ≤ det a (ray t) ∧ 0 ≤ det (ray t) b ∧ 0 < den a b (ray t) ∧
      radius a b (ray t) • ray t ∈ segment ℝ a b := by
  have h1 := le_on_closed_interval (f := fun _ => 0) continuous_const
    ((continuous_det_left a).comp hc) hlu (fun x hx => (hpos x hx).1.le) ht
  have h2 := le_on_closed_interval (f := fun _ => 0) continuous_const
    ((continuous_det_right b).comp hc) hlu (fun x hx => (hpos x hx).2.le) ht
  have hp := den_pos hor hne h1 h2
  exact ⟨h1,h2,hp,ray_hit h1 h2 hp⟩

/-- Radial order can only become a tie on the boundary of a chamber. -/
theorem closed_chamber_order {a b c d : Plane} {l u : ℝ} {ray : ℝ → Plane}
    (hlu : l < u) (hc : Continuous ray)
    (horder : ∀ x ∈ Ioo l u, radius a b (ray x) ≤ radius c d (ray x))
    (hden : ∀ x ∈ Icc l u, 0 < den a b (ray x) ∧ 0 < den c d (ray x))
    {t : ℝ} (ht : t ∈ Icc l u) :
    radius a b (ray t) ≤ radius c d (ray t) := by
  have cden (a b : Plane) : Continuous (fun x => den a b (ray x)) :=
    ((continuous_det_left a).comp hc).add ((continuous_det_right b).comp hc)
  apply (div_le_div_iff₀ (hden t ht).1 (hden t ht).2).mpr
  apply le_on_closed_interval (continuous_const.mul (cden c d))
    (continuous_const.mul (cden a b)) hlu _ ht
  intro x hx
  have h := hden x (Ioo_subset_Icc_self hx)
  exact (div_le_div_iff₀ h.1 h.2).mp (horder x hx)

theorem radius_eq_of_hit {a b d : Plane} {r : ℝ} (hd : den a b d ≠ 0)
    (hr : r • d ∈ segment ℝ a b) : radius a b d = r := by
  obtain ⟨u,v,_,_,huv,hp⟩ := hr
  have hx := congrArg (fun p : Plane => p 0) hp
  have hy := congrArg (fun p : Plane => p 1) hp
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy
  apply (div_eq_iff hd).mpr
  dsimp [den, det]
  linear_combination (b 1 - a 1)*hx + (a 0-b 0)*hy -
    (a 0*b 1 - a 1*b 0)*huv

/-- A connected interval of directions meeting two disjoint open segments
has a single radial order. This works with an arbitrary continuous
parametrization, including a straight interpolation between two directions. -/
theorem radius_order {a b c d : Plane} {I : Set ℝ} (hI : IsPreconnected I)
    {direction : ℝ → Plane} (hc : ContinuousOn direction I)
    (hab : ∀ t ∈ I, 0 < det a (direction t) ∧ 0 < det (direction t) b)
    (hcd : ∀ t ∈ I, 0 < det c (direction t) ∧ 0 < det (direction t) d)
    (hdisj : Disjoint (openSegment ℝ a b) (openSegment ℝ c d))
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I)
    (hslt : radius a b (direction s) < radius c d (direction s)) :
    radius a b (direction t) < radius c d (direction t) := by
  let f := fun u => radius a b (direction u) - radius c d (direction u)
  have hf : ContinuousOn f I := by
    intro u hu
    have h1 := hab u hu
    have h2 := hcd u hu
    exact ((continuousAt_radius (ne_of_gt (add_pos h1.1 h1.2))).comp_continuousWithinAt
      (hc u hu)).sub ((continuousAt_radius (ne_of_gt (add_pos h2.1 h2.2))).comp_continuousWithinAt
      (hc u hu))
  by_contra! hge
  obtain ⟨u, hu, heq⟩ := hI.intermediate_value hs ht hf
    (show (0 : ℝ) ∈ Icc (f s) (f t) from ⟨(sub_neg.mpr hslt).le, sub_nonneg.mpr hge⟩)
  have he : radius a b (direction u) = radius c d (direction u) := sub_eq_zero.mp heq
  have h1 := ray_hit_open (hab u hu).1 (hab u hu).2
  have h2 := ray_hit_open (hcd u hu).1 (hcd u hu).2
  rw [← he] at h2
  exact Set.disjoint_left.mp hdisj h1 h2

end UnitPolygonOrder

namespace UnitPolygonLayout

open UnitPolygonAngles UnitPolygonGrid

abbrev Plane := EuclideanSpace ℝ (Fin 2)

structure Rays (V : Type*) where
  grid : Grid
  axisZero : grid.offset ⟨0, grid.positive⟩ = 0
  quadrant : V → Fin 4
  slot : V → Fin grid.count
  distinct : Function.Injective slot
  positive : ∀ i, 0 < grid.offset (slot i)
  scale : V → ℝ
  scale_pos : ∀ i, 0 < scale i

namespace Rays

variable {V : Type*} (r : Rays V)

abbrev Tick := Fin (4*r.grid.count)

def index (i : V) : r.Tick := r.grid.index (r.quadrant i) (r.slot i)

noncomputable def vertex (i : V) : Plane :=
  r.scale i • direction (r.quadrant i) (r.grid.offset (r.slot i))

theorem tick_vertex (i : V) :
    r.grid.tick (r.index i).val = key (r.quadrant i) (r.grid.offset (r.slot i)) :=
  r.grid.tick_index _ _

theorem index_injective : Function.Injective r.index := by
  intro i j hij
  apply r.distinct
  apply Fin.ext
  have heq := congrArg (fun k : r.Tick => k.val % r.grid.count) hij
  simpa [index, Grid.index, Nat.mod_eq_of_lt (r.slot i).isLt,
    Nat.mod_eq_of_lt (r.slot j).isLt] using heq

theorem tick_boundary (j : ℕ) : r.grid.tick (j*r.grid.count) = j := by
  have h0 : r.grid.tick 0 = 0 := by
    simp only [Grid.tick, Nat.zero_div, Nat.cast_zero, zero_add]
    have hz : r.grid.slot 0 = ⟨0,r.grid.positive⟩ := by ext; simp [Grid.slot]
    rw [hz, r.axisZero]
  simpa only [zero_add, h0] using r.grid.tick_shift 0 j

def chart (k : r.Tick) : Fin 4 :=
  ⟨k.val/r.grid.count, (Nat.div_lt_iff_lt_mul r.grid.positive).mpr k.isLt⟩

theorem chamber_bounds (k : r.Tick) :
    ((r.chart k).val : ℝ) ≤ r.grid.tick k.val ∧
    r.grid.tick (k.val+1) ≤ (r.chart k).val+1 := by
  have hi := Nat.mod_add_div k.val r.grid.count
  have hm := Nat.mod_lt k.val r.grid.positive
  change ((k.val/r.grid.count : ℕ) : ℝ) ≤ _ ∧ _ ≤ ((k.val/r.grid.count : ℕ) : ℝ)+1
  constructor
  · rw [← r.tick_boundary]
    apply r.grid.tick_mono.monotone
    rw [Nat.mul_comm]
    omega
  · calc
      _ ≤ r.grid.tick ((k.val/r.grid.count+1)*r.grid.count) := by
        apply r.grid.tick_mono.monotone
        rw [Nat.add_mul,one_mul,Nat.mul_comm (k.val/r.grid.count)]
        omega
      _ = _ := by rw [r.tick_boundary]; norm_num

def directionAt (k : r.Tick) (x : ℝ) : Plane :=
  direction (r.chart k) (x-(r.chart k).val)

theorem continuous_directionAt (k : r.Tick) : Continuous (r.directionAt k) := by
  unfold directionAt direction
  split_ifs <;> fun_prop

theorem det_vertex_pos {i j : V} :
    0 < UnitPolygonOrder.det (r.vertex i) (r.vertex j) ↔
      leftOf (r.grid.tick (r.index i).val) (r.grid.tick (r.index j).val) := by
  rw [r.tick_vertex, r.tick_vertex]
  change 0 < det (_ • _) (_ • _) ↔ _
  rw [det_scale, mul_pos_iff_of_pos_left (mul_pos (r.scale_pos _) (r.scale_pos _))]
  exact det_pos_iff (r.positive _) (r.grid.upper _) (r.positive _).le (r.grid.upper _).le

theorem dot_vertex_neg {i j : V} :
    dot (r.vertex i) (r.vertex j) < 0 ↔
      obtuse (r.grid.tick (r.index i).val) (r.grid.tick (r.index j).val) := by
  rw [r.tick_vertex, r.tick_vertex]
  change dot (_ • _) (_ • _) < 0 ↔ _
  have hpos := mul_pos (r.scale_pos i) (r.scale_pos j)
  rw [dot_scale, mul_neg_iff]
  simp only [hpos, hpos.not_gt, true_and, false_and, or_false, false_or, and_false]
  exact dot_neg_iff (r.positive _) (r.grid.upper _) (r.positive _).le (r.grid.upper _).le

theorem oriented_width {i j : V}
    (hor : 0 < UnitPolygonOrder.det (r.vertex i) (r.vertex j))
    (hangle : dot (r.vertex i) (r.vertex j) < 0) :
    r.grid.count < (Sectors.arc (r.index i) (r.index j)).card ∧
      (Sectors.arc (r.index i) (r.index j)).card < 2*r.grid.count := by
  have hd := r.det_vertex_pos.mp hor
  have ho := r.dot_vertex_neg.mp hangle
  apply Sectors.card_arc_bounds
  all_goals
    unfold Sectors.liftEnd
    split_ifs with h
    · have hle := r.grid.tick_mono.monotone h
      unfold leftOf at hd
      unfold obtuse at ho
      grind
    · rw [r.grid.tick_shift]
      have hlt := r.grid.tick_mono (lt_of_not_ge h)
      unfold leftOf at hd
      unfold obtuse at ho
      norm_num
      grind

private theorem interval_of_oriented {a b x : ℝ} (ha : 0 ≤ a) (ha' : a < 4)
    (hb : 0 ≤ b) (hb' : b < 4) (hx : 0 ≤ x) (hx' : x < 4) (hor : leftOf a b) :
    (leftOf a x ∧ leftOf x b) ↔
      (a < x ∧ x < (if a ≤ b then b else b+4)) ∨
      (a < x+4 ∧ x+4 < (if a ≤ b then b else b+4)) := by
  simp only [leftOf] at *
  split_ifs <;> grind

theorem tick_bounds (k : r.Tick) :
    0 ≤ r.grid.tick k.val ∧ r.grid.tick k.val < 4 := by
  have h := r.chamber_bounds k
  have ht := r.grid.tick_mono k.isLt
  rw [r.tick_boundary] at ht
  exact ⟨le_trans (Nat.cast_nonneg _) h.1, by simpa using ht⟩

theorem endTick (a b : r.Tick) :
    r.grid.tick (Sectors.liftEnd a b) =
      if r.grid.tick a.val ≤ r.grid.tick b.val then r.grid.tick b.val else r.grid.tick b.val+4 := by
  unfold Sectors.liftEnd
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact (h₂ (r.grid.tick_mono.monotone h₁)).elim
  · exact (h₁ (r.grid.tick_mono.le_iff_le.mp h₂)).elim
  · simpa using r.grid.tick_shift b.val 4

theorem chamber_determinants {i j : V} {k : r.Tick} {x : ℝ}
    (hor : 0 < UnitPolygonOrder.det (r.vertex i) (r.vertex j))
    (hl : r.grid.tick k.val < x) (hu : x < r.grid.tick (k.val+1)) :
    k ∈ Sectors.arc (r.index i) (r.index j) ↔
      0 < UnitPolygonOrder.det (r.vertex i) (r.directionAt k x) ∧
      0 < UnitPolygonOrder.det (r.directionAt k x) (r.vertex j) := by
  have hb := r.chamber_bounds k
  have hx : 0 < x-(r.chart k).val := by linarith [hb.1]
  have hx' : x-(r.chart k).val < 1 := by linarith [hb.2]
  have hd := r.det_vertex_pos.mp hor
  have keyx : key (r.chart k) (x-(r.chart k).val) = x := by unfold key; ring
  have h₁ := det_pos_iff (p := r.quadrant i) (q := r.chart k)
    (r.positive i) (r.grid.upper _) hx.le hx'.le
  have h₂ := det_pos_iff (p := r.chart k) (q := r.quadrant j)
    hx hx' (r.positive j).le (r.grid.upper _).le
  rw [keyx, ← r.tick_vertex i] at h₁
  rw [keyx, ← r.tick_vertex j] at h₂
  have xy : (0:ℝ) ≤ x :=
    (r.tick_bounds k).1.trans hl.le
  have xy' : x < 4 := by
    have hc : (r.chart k).val+1 ≤ 4 := (r.chart k).isLt
    have hh : ((r.chart k).val : ℝ)+1 ≤ 4 := by exact_mod_cast hc
    linarith [hb.2]
  rw [Sectors.mem_arc_interior r.grid _ _ _ hl hu, r.endTick]
  rw [← interval_of_oriented (r.tick_bounds _).1 (r.tick_bounds _).2
    (r.tick_bounds _).1 (r.tick_bounds _).2 xy xy' hd]
  change _ ↔ 0 < det (_ • _) _ ∧ 0 < det _ (_ • _)
  have hs₁ : ∀ (c : ℝ) (p q : Plane), det (c • p) q = c*det p q := by
    intro c p q; simpa using det_scale c 1 p q
  have hs₂ : ∀ (c : ℝ) (p q : Plane), det p (c • q) = c*det p q := by
    intro c p q; simpa using det_scale 1 c p q
  rw [hs₁, hs₂, mul_pos_iff_of_pos_left (r.scale_pos _), mul_pos_iff_of_pos_left (r.scale_pos _)]
  exact and_congr h₁.symm h₂.symm

theorem sample_bounds (k : r.Tick) :
    r.grid.tick k.val < r.grid.sample k.val ∧ r.grid.sample k.val < r.grid.tick (k.val+1) :=
  ⟨(r.grid.tick_lt_sample _ _).mpr le_rfl,(r.grid.sample_lt_tick _ _).mpr (by omega)⟩

theorem of_generic [Fintype V] (z : V → Plane)
    (hx : ∀ i, z i 0 ≠ 0) (hy : ∀ i, z i 1 ≠ 0)
    (hsep : ∀ i j, i ≠ j → det (z i) (z j) ≠ 0 ∧ dot (z i) (z j) ≠ 0) :
    ∃ r : Rays V, r.vertex = z := by
  obtain ⟨q,t,c,hinj,hh⟩ := chart_family z hx hy hsep
  let g := ofOffsets t (fun i => (hh i).1) (fun i => (hh i).2.1)
  choose s hs using exists_slot t (fun i => (hh i).1) (fun i => (hh i).2.1)
  have hs' (i : V) : g.offset (s i) = t i := hs i
  let r : Rays V := {
    grid := g, axisZero := axis_slot _ _ _, quadrant := q, slot := s,
    distinct := fun i j hij => hinj ((hs' i).symm.trans ((congrArg g.offset hij).trans (hs' j))),
    positive := fun i => (hs' i).symm ▸ (hh i).1, scale := c, scale_pos := fun i => (hh i).2.2.1 }
  exact ⟨r, funext fun i => by
    change c i • direction (q i) (g.offset (s i)) = z i
    rw [hs' i, ← (hh i).2.2.2]⟩

end Rays
end UnitPolygonLayout

namespace UnitPolygonLayout.Rays

open UnitPolygonAngles UnitPolygonGrid
variable {V : Type*} (r : Rays V)

instance countNeZero : NeZero (4*r.grid.count) := ⟨by have := r.grid.positive; omega⟩

noncomputable def tickRay (k : r.Tick) : Plane :=
  direction (r.chart k) (r.grid.offset (r.grid.slot k.val))

theorem chart_index (q : Fin 4) (i : Fin r.grid.count) :
    r.chart (r.grid.index q i) = q := by
  apply Fin.ext
  simp [chart,Grid.index,Nat.add_mul_div_right _ _ r.grid.positive,Nat.div_eq_of_lt i.isLt]

theorem tickRay_index (q : Fin 4) (i : Fin r.grid.count) :
    r.tickRay (r.grid.index q i) = direction q (r.grid.offset i) := by
  rw [tickRay, r.chart_index]
  congr 2
  apply Fin.ext
  simp [Grid.index, Grid.slot, Nat.mod_eq_of_lt i.isLt]

theorem left_tick_ray (k : r.Tick) :
    r.directionAt k (r.grid.tick k.val) = r.tickRay k := by
  change direction _ (((k.val/r.grid.count : ℕ) : ℝ) + _ - ((k.val/r.grid.count : ℕ) : ℝ)) = _
  rw [add_sub_cancel_left]
  rfl

theorem ray_ne_zero (q : Fin 4) (t : ℝ) : direction q t ≠ 0 := by
  intro h
  have h0 := congrArg (fun z : Plane => z 0) h
  have h1 := congrArg (fun z : Plane => z 1) h
  fin_cases q <;> simp [direction] at h0 h1 <;> linarith

theorem rotation_value {N : ℕ} (hN : 1 < N) (i : Fin N) :
    (finRotate N i).val = (i.val+1)%N := by
  letI : NeZero N := ⟨by omega⟩
  rw [finRotate_apply,Fin.val_add]
  simp [Fin.val_ofNat, Nat.mod_eq_of_lt hN]

private theorem chart_end (p : Fin 4) :
    direction p 1 = direction (finRotate 4 p) 0 := by
  unfold direction
  rw [rotation_value (by decide)]
  fin_cases p <;> norm_num

theorem right_tick_ray (k : r.Tick) :
    r.directionAt k (r.grid.tick (k.val+1)) = r.tickRay (finRotate _ k) := by
  let q := r.grid.count
  have hq : 0 < q := r.grid.positive
  let p := r.chart k
  let i := r.grid.slot k.val
  have hrepr : r.grid.index p i = k := by
    apply Fin.ext
    change k.val%q + k.val/q*q = k.val
    simpa [Nat.mul_comm] using Nat.mod_add_div k.val q
  by_cases h : i.val+1 < r.grid.count
  · let j : Fin r.grid.count := ⟨i.val+1,h⟩
    have heq : (r.grid.index p j).val = k.val+1 := by
      rw [← hrepr]
      change i.val+1+p.val*q = i.val+p.val*q+1
      omega
    have hn : finRotate _ k = r.grid.index p j := by
      apply Fin.ext
      rw [rotation_value (by have := r.grid.positive; omega), ← heq]
      exact Nat.mod_eq_of_lt (r.grid.index p j).isLt
    rw [hn, r.tickRay_index, ← heq, r.grid.tick_index]
    unfold directionAt
    change direction p ((p.val : ℝ)+r.grid.offset j-p.val) = _
    rw [add_sub_cancel_left]
  · have hi : i.val+1 = q := by have := i.isLt; change ¬ i.val+1 < q at h; omega
    have hend : k.val+1 = (p.val+1)*q := by
      rw [← hrepr, Nat.add_mul,one_mul]
      change i.val + p.val*q + 1 = p.val*q + q
      omega
    let j : Fin r.grid.count := ⟨0,r.grid.positive⟩
    have hn : finRotate _ k = r.grid.index (finRotate 4 p) j := by
      apply Fin.ext
      rw [rotation_value (by have := r.grid.positive; omega)]
      change (k.val+1)%(4*q) = 0 + (finRotate 4 p).val*q
      rw [rotation_value (by decide),zero_add,hend]
      by_cases hp : p.val+1 = 4
      · simp [hp]
      · have hp' : p.val+1 < 4 := by have := p.isLt; omega
        simp [Nat.mod_eq_of_lt hp',Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_right hp' hq)]
    rw [hn, r.tickRay_index, hend, r.tick_boundary]
    unfold directionAt
    rw [show r.grid.offset j = 0 from r.axisZero]
    change direction p (((p.val+1 : ℕ) : ℝ)-p.val) = direction (finRotate 4 p) 0
    push_cast
    rw [add_sub_cancel_left]
    exact chart_end p

theorem vertex_ray (i : V) : r.vertex i = r.scale i • r.tickRay (r.index i) := by
  rw [index,r.tickRay_index]
  rfl

theorem tickRay_parallel_unique {i j : r.Tick} (c : ℝ) (hc : 0 < c)
    (h : r.tickRay i = c • r.tickRay j) : i = j := by
  -- A chart tick and its unit normal in the adjacent quadrant select its
  -- angular key uniquely. The diamond's four sides use [0,1).
  let p := r.chart i
  let q := r.chart j
  let s := r.grid.offset (r.grid.slot i.val)
  let t := r.grid.offset (r.grid.slot j.val)
  have hs := r.grid.lower (r.grid.slot i.val)
  have ht := r.grid.lower (r.grid.slot j.val)
  have hs' := r.grid.upper (r.grid.slot i.val)
  have ht' := r.grid.upper (r.grid.slot j.val)
  change 0 ≤ s at hs
  change 0 ≤ t at ht
  change s < 1 at hs'
  change t < 1 at ht'
  change direction p s = c • direction q t at h
  have h0 := congrArg (fun z : Plane => z 0) h
  have h1 := congrArg (fun z : Plane => z 1) h
  have same (p₀ q₀ : Fin 4)
      (hx : direction p₀ s 0 = (c • direction q₀ t) 0)
      (hy : direction p₀ s 1 = (c • direction q₀ t) 1) :
      p₀=q₀ ∧ s=t := by
    fin_cases p₀ <;> fin_cases q₀ <;> norm_num [direction,PiLp.smul_apply] at hx hy ⊢ <;>
      nlinarith [mul_pos hc (sub_pos.mpr ht'),mul_nonneg hc.le ht]
  obtain ⟨hp, ho⟩ := same p q h0 h1
  have hi := r.grid.mono.injective ho
  apply Fin.ext
  have hh : i.val/r.grid.count=j.val/r.grid.count := congrArg Fin.val hp
  have hm : i.val%r.grid.count=j.val%r.grid.count := congrArg Fin.val hi
  have h2 := Nat.mod_add_div i.val r.grid.count
  rw [hh,hm,Nat.mod_add_div] at h2
  exact h2.symm

end UnitPolygonLayout.Rays

namespace UnitPolygonSplice

variable {E : Type*}

/-- Sort the active labels at an interior ray by their radial coordinates. No
arbitrary order on the labels is required. -/
noncomputable def chamber (active : Finset E) (radius : E → ℝ) : List E :=
  active.toList.mergeSort (fun a b => decide (radius a ≤ radius b))

@[simp] theorem mem_chamber (active : Finset E) (radius : E → ℝ) (e : E) :
    e ∈ chamber active radius ↔ e ∈ active := by
  change e ∈ active.toList.mergeSort _ ↔ e ∈ active
  exact (List.mergeSort_perm _ _).mem_iff.trans Finset.mem_toList

theorem chamber_ordered (active : Finset E) (radius : E → ℝ)
    (injective : Set.InjOn radius active) :
    (chamber active radius).Pairwise (fun a b => radius a < radius b) := by
  let rel (a b : E) := radius a ≤ radius b
  let : Std.Total rel := ⟨fun a b => le_total _ _⟩
  let : IsTrans E rel := ⟨fun _ _ _ a b => le_trans a b⟩
  let : DecidableRel rel := fun a b => inferInstanceAs (Decidable (radius a ≤ radius b))
  have weak : (chamber active radius).Pairwise rel := List.pairwise_mergeSort' rel active.toList
  have distinct : (chamber active radius).Nodup := (List.mergeSort_perm _ _).nodup_iff.mpr active.nodup_toList
  have together := weak.and (show (chamber active radius).Pairwise (fun a b => a ≠ b) from distinct)
  apply List.Pairwise.imp_of_mem _ together
  intro a b ha hb h
  exact lt_of_le_of_ne h.1 (fun eq => h.2 (injective ((mem_chamber _ _ _).mp ha) ((mem_chamber _ _ _).mp hb) eq))

theorem chamber_limit_ordered (active : Finset E) (radius height : E → ℝ) (level : ℝ)
    (injective : Set.InjOn radius active)
    (limits : ∀ a ∈ active, ∀ b ∈ active, radius a < radius b →
      height a < height b ∨ height a = level ∧ height b = level) :
    EventOrdered height level (chamber active radius) := by
  apply List.Pairwise.imp_of_mem _ (chamber_ordered _ _ injective)
  intro a b ha hb h
  exact limits a ((mem_chamber _ _ _).mp ha) b ((mem_chamber _ _ _).mp hb) h

end UnitPolygonSplice

namespace UnitPolygonChambers

open Set UnitPolygonLayout UnitPolygonGrid
open UnitPolygonOrder hiding Plane

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The normalized hypotheses retain straight-line incidence. The original
metric is used separately to establish the order of nested angular arcs. -/
structure Polygon (n : ℕ) where
  order_ge : 3 ≤ n
  rays : Rays (Fin n)
  general : ∀ i j, i ≠ j → det (rays.vertex i) (rays.vertex j) ≠ 0
  angles : ∀ i, UnitPolygonAngles.dot (rays.vertex i) (rays.vertex (finRotate n i)) < 0
  simple : ∀ i j, i ≠ j →
    segment ℝ (rays.vertex i) (rays.vertex (finRotate n i)) ∩
      segment ℝ (rays.vertex j) (rays.vertex (finRotate n j)) ⊆
    ({rays.vertex i,rays.vertex (finRotate n i)} : Set Plane) ∩
      {rays.vertex j,rays.vertex (finRotate n j)}

namespace Polygon

variable {n : ℕ} (P : Polygon n)

abbrev Sector := P.rays.Tick

include P in
theorem next_ne (i : Fin n) : finRotate n i ≠ i := by
  have h := P.order_ge
  letI : NeZero n := ⟨by omega⟩
  intro eq
  rw [finRotate_apply] at eq
  have z : (1 : Fin n) = 0 := add_left_cancel (show i+1=i+0 by simpa using eq)
  have ha := congrArg Fin.val z
  norm_num [Fin.val_ofNat,Nat.mod_eq_of_lt (show 1<n by omega)] at ha

noncomputable def first (i : Fin n) : Fin n :=
  if 0 < det (P.rays.vertex i) (P.rays.vertex (finRotate n i)) then i else finRotate n i
noncomputable def last (i : Fin n) : Fin n :=
  if 0 < det (P.rays.vertex i) (P.rays.vertex (finRotate n i)) then finRotate n i else i

theorem ends (i : Fin n) : (P.first i = i ∧ P.last i = finRotate n i) ∨
    (P.first i = finRotate n i ∧ P.last i = i) := by
  unfold first last
  split_ifs <;> simp

theorem oriented (i : Fin n) : 0 < det (P.rays.vertex (P.first i)) (P.rays.vertex (P.last i)) := by
  have hne := P.general i _ (P.next_ne i).symm
  unfold first last
  split_ifs with h
  · exact h
  · have hlt := lt_of_le_of_ne (le_of_not_gt h) hne
    dsimp [det] at hlt ⊢
    nlinarith only [hlt]

noncomputable def sectors (i : Fin n) : Finset P.Sector :=
  Sectors.arc (P.rays.index (P.first i)) (P.rays.index (P.last i))

theorem widths (i : Fin n) : P.rays.grid.count < (P.sectors i).card ∧
    (P.sectors i).card < 2*P.rays.grid.count := by
  apply P.rays.oriented_width (P.oriented i)
  obtain ⟨h,k⟩ | ⟨h,k⟩ := P.ends i <;> rw [h,k]
  · exact P.angles i
  · simpa [UnitPolygonAngles.dot,mul_comm] using P.angles i

noncomputable def active (k : P.Sector) : Finset (Fin n) :=
  Finset.univ.filter fun i => k ∈ P.sectors i

@[simp] theorem mem_active {k : P.Sector} {i : Fin n} :
    i ∈ P.active k ↔ k ∈ P.sectors i := by simp [active]

noncomputable def height (d : Plane) (i : Fin n) : ℝ :=
  radius (P.rays.vertex (P.first i)) (P.rays.vertex (P.last i)) d

noncomputable def sampleRay (k : P.Sector) : Plane :=
  P.rays.directionAt k (P.rays.grid.sample k.val)

noncomputable def stack (k : P.Sector) : List (Fin n) :=
  UnitPolygonSplice.chamber (P.active k) (P.height (P.sampleRay k))

@[simp] theorem mem_stack {k : P.Sector} {i : Fin n} : i ∈ P.stack k ↔ k ∈ P.sectors i := by
  rw [stack,UnitPolygonSplice.mem_chamber,mem_active]

theorem oriented_segment (i : Fin n) :
    segment ℝ (P.rays.vertex (P.first i)) (P.rays.vertex (P.last i)) =
    segment ℝ (P.rays.vertex i) (P.rays.vertex (finRotate n i)) := by
  obtain ⟨h,k⟩ | ⟨h,k⟩ := P.ends i <;> rw [h,k]
  exact segment_symm _ _ _

theorem oriented_openSegment (i : Fin n) :
    openSegment ℝ (P.rays.vertex (P.first i)) (P.rays.vertex (P.last i)) =
    openSegment ℝ (P.rays.vertex i) (P.rays.vertex (finRotate n i)) := by
  obtain ⟨h,k⟩ | ⟨h,k⟩ := P.ends i <;> rw [h,k]
  exact openSegment_symm _ _ _

theorem distinct_vertices (i : Fin n) : P.rays.vertex i ≠ P.rays.vertex (finRotate n i) := by
  intro h
  have hh := P.general i _ (P.next_ne i).symm
  exact hh (by rw [h]; unfold det; ring)

theorem opens_disjoint {i j : Fin n} (hne : i ≠ j) :
    Disjoint (openSegment ℝ (P.rays.vertex (P.first i)) (P.rays.vertex (P.last i)))
      (openSegment ℝ (P.rays.vertex (P.first j)) (P.rays.vertex (P.last j))) := by
  rw [P.oriented_openSegment,P.oriented_openSegment, Set.disjoint_left]
  intro x h1 h2
  have h := (P.simple i j hne ⟨openSegment_subset_segment _ _ _ h1,
    openSegment_subset_segment _ _ _ h2⟩).1
  rcases (show x=P.rays.vertex i ∨ x=P.rays.vertex (finRotate n i) by simpa using h) with h | h
  · rw [h] at h1; exact P.distinct_vertices i (left_mem_openSegment_iff.mp h1)
  · rw [h] at h1; exact P.distinct_vertices i (right_mem_openSegment_iff.mp h1)

theorem chamber_pos {k : P.Sector} {i : Fin n} (hi : k ∈ P.sectors i)
    {x : ℝ} (hx : x ∈ Ioo (P.rays.grid.tick k.val) (P.rays.grid.tick (k.val+1))) :
    0 < det (P.rays.vertex (P.first i)) (P.rays.directionAt k x) ∧
    0 < det (P.rays.directionAt k x) (P.rays.vertex (P.last i)) :=
  (P.rays.chamber_determinants (P.oriented i) hx.1 hx.2).mp hi

theorem radius_injective (k : P.Sector) :
    Set.InjOn (P.height (P.sampleRay k)) (P.active k) := by
  intro i hi j hj eq
  by_contra ne
  have a := P.chamber_pos (P.mem_active.mp hi) (P.rays.sample_bounds k)
  have b := P.chamber_pos (P.mem_active.mp hj) (P.rays.sample_bounds k)
  have ha := ray_hit_open a.1 a.2
  have hb := ray_hit_open b.1 b.2
  change P.height (P.sampleRay k) j • _ ∈ _ at hb
  rw [← eq] at hb
  exact Set.disjoint_left.mp (P.opens_disjoint ne) ha hb

theorem stack_sorted (k : P.Sector) :
    (P.stack k).Pairwise (fun i j => P.height (P.sampleRay k) i < P.height (P.sampleRay k) j) :=
  UnitPolygonSplice.chamber_ordered _ _ (P.radius_injective k)

theorem boundary_hit {k : P.Sector} {i : Fin n} (hi : k ∈ P.sectors i) {x : ℝ}
    (hx : x ∈ Icc (P.rays.grid.tick k.val) (P.rays.grid.tick (k.val+1))) :
    0 < den (P.rays.vertex (P.first i)) (P.rays.vertex (P.last i)) (P.rays.directionAt k x) ∧
    P.height (P.rays.directionAt k x) i • P.rays.directionAt k x ∈
      segment ℝ (P.rays.vertex i) (P.rays.vertex (finRotate n i)) := by
  have hlt := P.rays.grid.tick_mono (Nat.lt_succ_self k.val)
  have hh := closed_chamber_hit (P.oriented i) hlt (P.rays.continuous_directionAt k)
    (fun _ ht => P.chamber_pos hi ht) hx (Rays.ray_ne_zero _ _)
  exact ⟨hh.2.2.1,P.oriented_segment i ▸ hh.2.2.2⟩

/-- Interior radial ordering extends weakly to both chamber walls. -/
theorem boundary_order {k : P.Sector} {i j : Fin n} (hi : k ∈ P.sectors i) (hj : k ∈ P.sectors j)
    (hs : P.height (P.sampleRay k) i < P.height (P.sampleRay k) j)
    {x : ℝ} (hx : x ∈ Icc (P.rays.grid.tick k.val) (P.rays.grid.tick (k.val+1))) :
    P.height (P.rays.directionAt k x) i ≤ P.height (P.rays.directionAt k x) j := by
  have hn : i ≠ j := fun h => (ne_of_lt hs) (congrArg _ h)
  apply closed_chamber_order (P.rays.grid.tick_mono (Nat.lt_succ_self k.val))
    (P.rays.continuous_directionAt k) _ _ hx
  · intro y hy
    exact (radius_order isPreconnected_Ioo (P.rays.continuous_directionAt k).continuousOn
      (fun _ ht => P.chamber_pos hi ht) (fun _ ht => P.chamber_pos hj ht)
      (P.opens_disjoint hn) (P.rays.sample_bounds k) hy hs).le
  · intro y hy
    exact ⟨(P.boundary_hit hi hy).1,(P.boundary_hit hj hy).1⟩

end Polygon
end UnitPolygonChambers

namespace UnitPolygonChambers.Polygon

open Set UnitPolygonLayout UnitPolygonGrid UnitPolygonVisibility UnitPolygonSplice
open UnitPolygonOrder hiding Plane

variable {n : ℕ} (P : Polygon n)

noncomputable def family : ArcFamily (Fin n) (Fin n) (4*P.rays.grid.count) where
  start := fun i => P.rays.index (P.first i)
  stop := fun i => P.rays.index (P.last i)
  distinct_ends i := by
    intro h
    have hh := P.rays.index_injective h
    rcases P.ends i with ⟨a,b⟩ | ⟨a,b⟩
    · rw [a,b] at hh; exact P.next_ne i hh.symm
    · rw [a,b] at hh; exact P.next_ne i hh
  event := ⟨_,P.rays.index_injective⟩
  incoming := (finRotate n).symm
  outgoing := Equiv.refl _
  distinct_incident i := by
    intro eq
    change (finRotate n).symm i = i at eq
    have h := congrArg (finRotate n) eq
    rw [Equiv.apply_symm_apply] at h
    exact P.next_ne i h.symm
  endpoints i k := by
    have hh : (k=P.rays.index (P.first i) ∨ k=P.rays.index (P.last i)) ↔
        k=P.rays.index i ∨ k=P.rays.index (finRotate n i) := by
      rcases P.ends i with ⟨h,h'⟩ | ⟨h,h'⟩ <;> rw [h,h'] <;> tauto
    rw [hh]
    constructor
    · rintro (h|h)
      · exact ⟨i,h.symm,Or.inr rfl⟩
      · exact ⟨_,h.symm, Or.inl (Equiv.symm_apply_apply _ _).symm⟩
    · rintro ⟨v,h,h'|h'⟩
      · have he : finRotate n i = v := by rw [h']; exact (finRotate n).apply_symm_apply v
        exact Or.inr (he ▸ h.symm)
      · exact Or.inl (h' ▸ h.symm)

noncomputable def atTick (k : P.Sector) := P.height (P.rays.tickRay k)

theorem vertex_on_tick {i : Fin n} {k : P.Sector} {s : ℝ} (hs : 0 < s)
    (hh : P.rays.vertex i = s • P.rays.tickRay k) :
    P.rays.index i = k ∧ P.rays.scale i = s := by
  rw [P.rays.vertex_ray i] at hh
  have hdir : P.rays.tickRay (P.rays.index i) = ((P.rays.scale i)⁻¹*s) • P.rays.tickRay k := by
    calc
      _ = (P.rays.scale i)⁻¹ • (P.rays.scale i • P.rays.tickRay (P.rays.index i)) := by
        rw [inv_smul_smul₀ (P.rays.scale_pos i).ne']
      _ = _ := by rw [hh,smul_smul]
  have hk := P.rays.tickRay_parallel_unique _ (mul_pos (inv_pos.mpr (P.rays.scale_pos i)) hs) hdir
  rw [hk] at hh
  exact ⟨hk,smul_left_injective ℝ (Rays.ray_ne_zero _ _) hh⟩

theorem original_vertex_on_edge {v e : Fin n}
    (h : P.rays.vertex v ∈ segment ℝ (P.rays.vertex e) (P.rays.vertex (finRotate n e))) :
    e=(finRotate n).symm v ∨ e=v := by
  by_cases he : e=v
  · exact Or.inr he
  · have hc := (P.simple e v he ⟨h,left_mem_segment _ _ _⟩).1
    have inj : Function.Injective P.rays.vertex := by
      intro i j hij
      by_contra hn
      exact P.general i j hn (by rw [hij]; unfold det; ring)
    rcases (show P.rays.vertex v=P.rays.vertex e ∨
      P.rays.vertex v=P.rays.vertex (finRotate n e) by simpa using hc) with eq|eq
    · exact Or.inr (inj eq).symm
    · exact Or.inl (by rw [inj eq,Equiv.symm_apply_apply])

theorem left_wall_hit {k : P.Sector} {e : Fin n} (he : k ∈ P.sectors e) :
    0 < den (P.rays.vertex (P.first e)) (P.rays.vertex (P.last e)) (P.rays.tickRay k) ∧
    P.atTick k e • P.rays.tickRay k ∈
      segment ℝ (P.rays.vertex e) (P.rays.vertex (finRotate n e)) := by
  have h := P.boundary_hit he (left_mem_Icc.mpr (P.rays.grid.tick_mono (Nat.lt_succ_self k.val)).le)
  simpa [P.rays.left_tick_ray,atTick] using h

theorem right_wall_hit {k : P.Sector} {e : Fin n}
    (he : (finRotate _).symm k ∈ P.sectors e) :
    0 < den (P.rays.vertex (P.first e)) (P.rays.vertex (P.last e)) (P.rays.tickRay k) ∧
    P.atTick k e • P.rays.tickRay k ∈
      segment ℝ (P.rays.vertex e) (P.rays.vertex (finRotate n e)) := by
  let j := (finRotate _).symm k
  have h := P.boundary_hit he (right_mem_Icc.mpr (P.rays.grid.tick_mono (Nat.lt_succ_self j.val)).le)
  simpa [P.rays.right_tick_ray,atTick,j] using h

theorem wall_hit {k : P.Sector} {e : Fin n}
    (he : (finRotate _).symm k ∈ P.sectors e ∨ k ∈ P.sectors e) :
    0 < den (P.rays.vertex (P.first e)) (P.rays.vertex (P.last e)) (P.rays.tickRay k) ∧
    P.atTick k e • P.rays.tickRay k ∈
      segment ℝ (P.rays.vertex e) (P.rays.vertex (finRotate n e)) :=
  he.elim P.right_wall_hit P.left_wall_hit

theorem hit_incident (v e : Fin n)
    (he : (finRotate _).symm (P.rays.index v) ∈ P.sectors e ∨ P.rays.index v ∈ P.sectors e) :
    P.atTick (P.rays.index v) e=P.rays.scale v ↔ e=(finRotate n).symm v ∨ e=v := by
  obtain ⟨hp,hh⟩ := P.wall_hit he
  constructor
  · intro eq
    rw [eq,←P.rays.vertex_ray] at hh
    exact P.original_vertex_on_edge hh
  · intro h
    have hmem : P.rays.vertex v ∈ segment ℝ (P.rays.vertex e) (P.rays.vertex (finRotate n e)) := by
      rcases h with rfl|rfl
      · simp only [Equiv.apply_symm_apply]; exact right_mem_segment _ _ _
      · exact left_mem_segment _ _ _
    rw [← P.oriented_segment e, P.rays.vertex_ray v] at hmem
    exact radius_eq_of_hit hp.ne' hmem

/-- An equal radial limit of two distinct chamber entries identifies
an original vertex, including the label of its event ray. -/
theorem common_wall_vertex {k : P.Sector} {i j : Fin n} (hne : i ≠ j)
    (hi : (finRotate _).symm k ∈ P.sectors i ∨ k ∈ P.sectors i)
    (hj : (finRotate _).symm k ∈ P.sectors j ∨ k ∈ P.sectors j)
    (eq : P.atTick k i = P.atTick k j) :
    ∃ v, P.rays.index v = k ∧ P.atTick k i = P.rays.scale v := by
  obtain ⟨hden,h1⟩ := P.wall_hit hi
  obtain ⟨_,h2⟩ := P.wall_hit hj
  rw [← eq] at h2
  have h := (P.simple i j hne ⟨h1,h2⟩).1
  have hp : 0 < P.atTick k i := div_pos (P.oriented i) hden
  have get (v) (hit : P.atTick k i • P.rays.tickRay k = P.rays.vertex v) :
      ∃ v, P.rays.index v=k ∧ P.atTick k i = P.rays.scale v := by
    obtain ⟨a,b⟩ := P.vertex_on_tick hp hit.symm
    exact ⟨v,a,b.symm⟩
  rcases (show P.atTick k i • P.rays.tickRay k=P.rays.vertex i ∨
      P.atTick k i • P.rays.tickRay k=P.rays.vertex (finRotate n i) by simpa using h) with h|h
  · exact get _ h
  · exact get _ h

theorem wall_order {k t : P.Sector} (side : t=k ∨ t=(finRotate _).symm k)
    {i j : Fin n} (hi : t ∈ P.sectors i) (hj : t ∈ P.sectors j)
    (hs : P.height (P.sampleRay t) i < P.height (P.sampleRay t) j) :
    P.atTick k i ≤ P.atTick k j := by
  rcases side with rfl | rfl
  · have h := P.boundary_order hi hj hs
      (left_mem_Icc.mpr (P.rays.grid.tick_mono (Nat.lt_succ_self t.val)).le)
    simpa [atTick,P.rays.left_tick_ray] using h
  · have h := P.boundary_order hi hj hs
      (right_mem_Icc.mpr (P.rays.grid.tick_mono (Nat.lt_succ_self ((finRotate _).symm k).val)).le)
    simpa [atTick,P.rays.right_tick_ray] using h

theorem belongs_at_wall {k t : P.Sector} (side : t=k ∨ t=(finRotate _).symm k)
    {i : Fin n} (hi : t ∈ P.sectors i) :
    (finRotate _).symm k ∈ P.sectors i ∨ k ∈ P.sectors i := by
  rcases side with rfl | rfl
  · exact Or.inr hi
  · exact Or.inl hi

theorem event_order (v : Fin n) {t : P.Sector}
    (side : t=P.rays.index v ∨ t=(finRotate _).symm (P.rays.index v)) :
    EventOrdered (P.atTick (P.rays.index v)) (P.rays.scale v) (P.stack t) := by
  apply List.Pairwise.imp_of_mem _ (P.stack_sorted t)
  intro i j hi hj hij
  have h₁ := P.mem_stack.mp hi
  have h₂ := P.mem_stack.mp hj
  rcases lt_or_eq_of_le (P.wall_order side h₁ h₂ hij) with h | h
  · exact Or.inl h
  · have ne : i ≠ j := fun h => (ne_of_lt hij) (congrArg _ h)
    obtain ⟨v', hv, he⟩ := P.common_wall_vertex ne (P.belongs_at_wall side h₁)
      (P.belongs_at_wall side h₂) h
    have eq := P.rays.index_injective hv
    exact Or.inr ⟨eq ▸ he,h ▸ eq ▸ he⟩

private theorem ordered_dummy {k t : P.Sector} (no : ∀ v, P.rays.index v ≠ k)
    (side : t=k ∨ t=(finRotate _).symm k) :
    (P.stack t).Pairwise (fun i j => P.atTick k i < P.atTick k j) := by
  apply List.Pairwise.imp_of_mem _ (P.stack_sorted t)
  intro i j hi hj hij
  have h₁ := P.mem_stack.mp hi
  have h₂ := P.mem_stack.mp hj
  apply lt_of_le_of_ne (P.wall_order side h₁ h₂ hij)
  intro he
  have ne : i ≠ j := fun h => (ne_of_lt hij) (congrArg _ h)
  obtain ⟨v,hv,_⟩ := P.common_wall_vertex ne (P.belongs_at_wall side h₁)
    (P.belongs_at_wall side h₂) he
  exact no v hv

theorem dummy (k : P.Sector) (no : ∀ v, P.rays.index v ≠ k) :
    P.stack ((finRotate _).symm k) = P.stack k := by
  let rel := fun i j => P.atTick k i < P.atTick k j
  letI : Std.Antisymm rel := ⟨fun a b hx hy => (lt_asymm hx hy).elim⟩
  letI : Std.Irrefl rel := ⟨fun a => lt_irrefl _⟩
  exact List.Pairwise.eq_of_mem_iff (r := rel) (P.ordered_dummy no (Or.inr rfl))
    (P.ordered_dummy no (Or.inl rfl)) (by
      intro e
      rw [P.mem_stack,P.mem_stack]
      exact P.family.dummy_mem k no e)

def Nested : Prop := ∀ e f, e ≠ f →
  (∀ t, e ∈ P.stack t → f ∈ P.stack t) →
  ∀ t, e ∈ P.stack t → P.height (P.sampleRay t) f < P.height (P.sampleRay t) e

noncomputable def table (nest : P.Nested) : RadialTable (Fin n) (Fin n) P.Sector :=
  P.family.table P.stack (fun t => P.height (P.sampleRay t))
    (fun v => P.atTick (P.rays.index v)) P.rays.scale
    (fun _ _ => P.mem_stack) P.stack_sorted (fun v => P.event_order v (Or.inr rfl))
    (fun v => P.event_order v (Or.inl rfl)) P.hit_incident
    (fun e f ne hc t ht => nest e f ne
      (fun _ h => P.mem_stack.mpr (hc (P.mem_stack.mp h))) t (P.mem_stack.mpr ht))
    P.dummy

end UnitPolygonChambers.Polygon

namespace UnitPolygonPolar

open Set Metric
open scoped InnerProductSpace

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A distance-one pair in the triangle OAB has the same two endpoints as AB,
provided its other two sides are shorter than one. -/
theorem unit_pair_in_triangle {O A B C D : Plane}
    (hA : dist A O < 1) (hB : dist B O < 1) (hAB : dist A B = 1)
    (hC : C ∈ convexHull ℝ {O,A,B}) (hD : D ∈ convexHull ℝ {O,A,B})
    (hCD : dist C D = 1) : (C = A ∧ D = B) ∨ (C = B ∧ D = A) := by
  let S : Set Plane := {O,A,B}
  have hO : convexHull ℝ S ⊆ ball O 1 := by
    apply convexHull_min _ (convex_ball O 1)
    exact insert_subset_iff.mpr ⟨by simp, pair_subset hA hB⟩
  have ha : convexHull ℝ S ⊆ closedBall A 1 := by
    apply convexHull_min _ (convex_closedBall A 1)
    refine insert_subset_iff.mpr ⟨?_,pair_subset ?_ ?_⟩
    · exact (dist_comm O A).trans_le hA.le
    · simp
    · exact (dist_comm B A).trans_le hAB.le
  have hb : convexHull ℝ S ⊆ closedBall B 1 := by
    apply convexHull_min _ (convex_closedBall B 1)
    refine insert_subset_iff.mpr ⟨?_,pair_subset ?_ ?_⟩
    · exact (dist_comm O B).trans_le hB.le
    · exact hAB.le
    · simp
  have ball_bound (Y : Plane) (hY : Y ∈ convexHull ℝ S) :
      convexHull ℝ S ⊆ closedBall Y 1 := by
    apply convexHull_min _ (convex_closedBall Y 1)
    refine insert_subset_iff.mpr ⟨?_,pair_subset ?_ ?_⟩
    · exact (dist_comm O Y).trans_le (show dist Y O < 1 from hO hY).le
    · exact (dist_comm A Y).trans_le (ha hY)
    · exact (dist_comm B Y).trans_le (hb hY)
  have endpt (X Y : Plane) (hx : X ∈ convexHull ℝ S) (hy : Y ∈ convexHull ℝ S)
      (hxy : dist X Y = 1) : X = A ∨ X = B := by
    have hxe : X ∈ (closedBall Y 1).extremePoints ℝ :=
      StrictConvexSpace.sphere_subset_extremePoints_closedBall Y one_ne_zero hxy
    have hxs : X ∈ S := extremePoints_convexHull_subset
      (inter_extremePoints_subset_extremePoints_of_subset (ball_bound Y hy) ⟨hx,hxe⟩)
    rcases (show X = O ∨ X = A ∨ X = B by simpa [S] using hxs) with hxO | hh
    · rw [hxO] at hxy
      have ho : dist Y O < 1 := hO hy
      rw [dist_comm] at hxy
      linarith
    · exact hh
  have hne : C ≠ D := by intro h; simp [h] at hCD
  have hc := endpt C D hC hD hCD
  have hd := endpt D C hD hC (by rwa [dist_comm])
  aesop

/-- A coordinate formula on the exact plane used in the problem statement. -/
theorem dist_sq_coords (p q : Plane) :
    dist p q ^ 2 = (p 0 - q 0)^2 + (p 1 - q 1)^2 := by
  rw [EuclideanSpace.dist_sq_eq]
  simp [Fin.sum_univ_two,Real.dist_eq, sq_abs]

def coord (x y : ℝ) : Plane := WithLp.toLp 2 ![x,y]

@[simp] theorem coord_zero (x y : ℝ) : coord x y 0 = x := rfl
@[simp] theorem coord_one (x y : ℝ) : coord x y 1 = y := rfl

/-- The Euclidean dot after applying the positive diagonal metric diag(w,1). -/
def angularDot (w : ℝ) (o p q : Plane) : ℝ :=
  w*(p 0-o 0)*(q 0-o 0)+(p 1-o 1)*(q 1-o 1)

theorem angularDot_one (o p q : Plane) :
    angularDot 1 o p q = ⟪p-o,q-o⟫_ℝ := by
  simp [angularDot, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-- A coordinate of a point of the square is at most one half from its center. -/
private theorem centered_sq {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    (x - 1/2)^2 ≤ 1/4 := by
  nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]

theorem center_square_le (p : Plane) (hp : ∀ i, p i ∈ Icc (0:ℝ) 1) :
    dist p (coord (1/2) (1/2))^2 ≤ 1/2 := by
  rw [dist_sq_coords]
  simp only [coord_zero,coord_one]
  nlinarith [centered_sq (hp 0),centered_sq (hp 1)]

/-- Every unit edge in the square subtends at least a right angle at its center. -/
theorem center_dot_nonpositive {p q : Plane}
    (hp : ∀ i, p i ∈ Icc (0:ℝ) 1) (hq : ∀ i, q i ∈ Icc (0:ℝ) 1)
    (hpq : dist p q = 1) : angularDot 1 (coord (1/2) (1/2)) p q ≤ 0 := by
  have hd := dist_sq_coords p q
  rw [hpq] at hd
  simp [angularDot]
  nlinarith [centered_sq (hp 0),centered_sq (hp 1),centered_sq (hq 0),centered_sq (hq 1)]


/-- At the square-center equator each coordinate of each edge endpoint is a boundary coordinate. -/
private theorem corner_coords_of_dot_zero {p q : Plane}
    (hp : ∀ i, p i ∈ Icc (0:ℝ) 1) (hq : ∀ i, q i ∈ Icc (0:ℝ) 1)
    (hpq : dist p q = 1) (hdot : angularDot 1 (coord (1/2) (1/2)) p q = 0) :
    (p 0 = 0 ∨ p 0 = 1) ∧ (p 1 = 0 ∨ p 1 = 1) ∧
    (q 0 = 0 ∨ q 0 = 1) ∧ (q 1 = 0 ∨ q 1 = 1) := by
  have hd := dist_sq_coords p q
  rw [hpq] at hd
  simp [angularDot] at hdot
  have e₁ := centered_sq (hp 0)
  have e₂ := centered_sq (hp 1)
  have e₃ := centered_sq (hq 0)
  have e₄ := centered_sq (hq 1)
  have crit (x : ℝ) (h : x*(1-x)=0) : x=0 ∨ x=1 := by
    rcases mul_eq_zero.mp h with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  exact ⟨crit _ (by nlinarith),crit _ (by nlinarith),crit _ (by nlinarith),crit _ (by nlinarith)⟩

open Filter Topology

/-- A single fixed perturbation makes all square frame edges except the left one obtuse.
All other unit edges keep their strict center inequality for sufficiently small t. -/
theorem eventually_tilted_dot {p q : Plane}
    (hp : ∀ i, p i ∈ Icc (0:ℝ) 1) (hq : ∀ i, q i ∈ Icc (0:ℝ) 1)
    (hpq : dist p q = 1) (hleft : ¬(p 0=0 ∧ q 0=0)) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, angularDot (1+t) (coord (1/2+t) (1/2)) p q < 0 := by
  have h := center_dot_nonpositive hp hq hpq
  rcases lt_or_eq_of_le h with hs | heq
  · have cont : Continuous (fun t : ℝ => angularDot (1+t) (coord (1/2+t) (1/2)) p q) := by
      simp only [angularDot,coord_zero,coord_one]
      fun_prop
    have ev := cont.continuousAt.eventually_lt (show ContinuousAt (fun _ : ℝ => (0:ℝ)) 0 from continuousAt_const)
      (show angularDot (1+0) (coord (1/2+0) (1/2)) p q < 0 by simpa using hs)
    exact ev.filter_mono nhdsWithin_le_nhds
  · rcases corner_coords_of_dot_zero hp hq hpq heq with ⟨p0,p1,q0,q1⟩
    have hd := dist_sq_coords p q
    rw [hpq] at hd
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (show (0:ℝ)<1/8 by norm_num)).filter_mono
      (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)] with t ht hu
    change 0<t at ht
    have ht2 : t^2 < 1/64 := by nlinarith [mul_pos (by linarith : 0<1/8-t) (by linarith : 0<1/8+t)]
    have hh : t*(t^2+t-1/4)<0 := mul_neg_of_pos_of_neg ht (by linarith)
    have hv : t*(t^2-3/4)<0 := mul_neg_of_pos_of_neg ht (by linarith)
    rcases p0 with p0|p0 <;> rcases p1 with p1|p1 <;>
      rcases q0 with q0|q0 <;> rcases q1 with q1|q1 <;>
      simp [angularDot,p0,p1,q0,q1] at hleft hd ⊢ <;> nlinarith

/-- With the missing frame side put at x=0, one positive diagonal metric and one pole
make every side of the finite cyclic polygon subtend an obtuse angle. -/
theorem finite_tilt {n : ℕ} (v : Fin n → Plane)
    (hv : ∀ i j, v i j ∈ Icc (0:ℝ) 1)
    (hunit : ∀ i, dist (v i) (v (finRotate n i)) = 1)
    (hleft : ∀ i, ¬(v i 0=0 ∧ v (finRotate n i) 0=0)) :
    ∃ t : ℝ, 0<t ∧ t<1/8 ∧
      ∀ i, angularDot (1+t) (coord (1/2+t) (1/2)) (v i) (v (finRotate n i)) < 0 := by
  have all : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, angularDot (1+t) (coord (1/2+t) (1/2))
      (v i) (v (finRotate n i)) < 0 :=
    Filter.eventually_all.mpr (fun i => eventually_tilted_dot (hv i) (hv _) (hunit i) (hleft i))
  have bound : ∀ᶠ t : ℝ in 𝓝[>] 0, t<1/8 :=
    (eventually_lt_nhds (show (0:ℝ)<1/8 by norm_num)).filter_mono nhdsWithin_le_nhds
  exact (all.and (bound.and self_mem_nhdsWithin)).exists.imp (by tauto)


/-- A determinant with this sign vanishes exactly on coincident projective rays. -/
def angularDet (o p q : Plane) : ℝ :=
  (p 0-o 0)*(q 1-o 1)-(p 1-o 1)*(q 0-o 0)

private theorem finite_dot_zeros (w y : ℝ) (hw : 0<w) (p q : Plane) :
    {x : ℝ | angularDot w (coord x y) p q = 0}.Finite := by
  let P : Polynomial ℝ := Polynomial.C w*(Polynomial.C (p 0)-Polynomial.X)*
    (Polynomial.C (q 0)-Polynomial.X)+Polynomial.C ((p 1-y)*(q 1-y))
  have he (x : ℝ) : P.eval x = angularDot w (coord x y) p q := by simp [P,angularDot]
  have hn : P ≠ 0 := by
    intro hz
    have h₀ := he 0
    have h₁ := he 1
    have h₂ := he (-1)
    simp [hz,angularDot] at h₀ h₁ h₂
    have hw' : (2:ℝ)*w=0 := by linear_combination 2*h₀-h₁-h₂
    linarith
  apply (Polynomial.finite_setOfPred_isRoot hn).subset
  intro x hx
  exact (he x).trans hx

private theorem finite_det_zeros (y : ℝ) {p q : Plane} (hpq : p≠q) (hy : p 1≠y) :
    {x : ℝ | angularDet (coord x y) p q = 0}.Finite := by
  let P : Polynomial ℝ := (Polynomial.C (p 0)-Polynomial.X)*Polynomial.C (q 1-y)-
    Polynomial.C (p 1-y)*(Polynomial.C (q 0)-Polynomial.X)
  have he (x : ℝ) : P.eval x = angularDet (coord x y) p q := by simp [P,angularDet]
  have hn : P ≠ 0 := by
    intro hz
    have h₀ := he 0
    have h₁ := he 1
    simp [hz,angularDet] at h₀ h₁
    have h₃ : p 1=q 1 := by linear_combination h₀-h₁
    have h₄ : (p 0-q 0)*(p 1-y)=0 := by rw [← h₃] at h₀; linear_combination -h₀
    have h₅ := (mul_eq_zero.mp h₄).resolve_right (sub_ne_zero.mpr hy)
    apply hpq
    ext i
    fin_cases i
    · exact sub_eq_zero.mp h₅
    · exact h₃
  apply (Polynomial.finite_setOfPred_isRoot hn).subset
  intro x hx
  exact (he x).trans hx

/-- Every open coordinate rectangle contains a pole giving distinct angular offsets
modulo a right angle for the square-root-diagonal affine image of a finite point set. -/
theorem generic_pole_in_rectangle {n : ℕ} (v : Fin n → Plane) (hv : Function.Injective v)
    {w a b c d : ℝ} (hw : 0<w) (hab : a<b) (hcd : c<d) :
    ∃ x ∈ Ioo a b, ∃ y ∈ Ioo c d, (∀ i, v i 0 ≠ x ∧ v i 1 ≠ y) ∧ ∀ i j, i≠j →
      angularDot w (coord x y) (v i) (v j) ≠ 0 ∧
      angularDet (coord x y) (v i) (v j) ≠ 0 := by
  classical
  obtain ⟨y,hy⟩ := ((Ioo_infinite hcd).sdiff (finite_range (fun i => v i 1))).nonempty
  have hy' (i : Fin n) : v i 1≠y := fun h => hy.2 ⟨i,h⟩
  let bad (i j : Fin n) : Set ℝ := if i=j then ∅ else
    {x | angularDot w (coord x y) (v i) (v j)=0} ∪ {x | angularDet (coord x y) (v i) (v j)=0}
  have fin (i j : Fin n) : (bad i j).Finite := by
    by_cases h : i=j
    · simp [bad,h]
    · simpa [bad,h] using (finite_dot_zeros w y hw (v i) (v j)).union
        (finite_det_zeros y (hv.ne h) (hy' i))
  obtain ⟨x,hx⟩ := ((Ioo_infinite hab).sdiff ((finite_iUnion (fun i => finite_iUnion (fin i))).union
    (finite_range (fun i => v i 0)))).nonempty
  refine ⟨x,hx.1,y,hy.1,fun i => ⟨fun h => hx.2 (Or.inr ⟨i,h⟩),hy' i⟩,?_⟩
  intro i j h
  have miss : x ∉ bad i j := fun hm => hx.2 (Or.inl (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,hm⟩⟩))
  simpa [bad,h] using miss


/-- A generic pole is arbitrarily close to any specified coordinate pair. -/
theorem generic_pole_eventually {n : ℕ} (v : Fin n → Plane) (hv : Function.Injective v)
    {w : ℝ} (hw : 0<w) (z : ℝ × ℝ) (P : ℝ × ℝ → Prop)
    (h : ∀ᶠ u in 𝓝 z, P u) :
    ∃ u : ℝ × ℝ, P u ∧ (∀ i, v i 0 ≠ u.1 ∧ v i 1 ≠ u.2) ∧ ∀ i j, i≠j →
      angularDot w (coord u.1 u.2) (v i) (v j) ≠ 0 ∧
      angularDet (coord u.1 u.2) (v i) (v j) ≠ 0 := by
  obtain ⟨r,hr,hp⟩ := Metric.eventually_nhds_iff.mp h
  obtain ⟨x,hx,y,hy,hcoord,hg⟩ := generic_pole_in_rectangle v hv hw
    (show z.1-r < z.1+r by linarith) (show z.2-r < z.2+r by linarith)
  refine ⟨(x,y),hp ?_,hcoord,hg⟩
  change max (dist x z.1) (dist y z.2) < r
  rw [max_lt_iff,Real.dist_eq,Real.dist_eq,abs_lt,abs_lt]
  rcases hx with ⟨h₁,h₂⟩; rcases hy with ⟨h₃,h₄⟩
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

/-- Normal form for the original finite cycle with an omitted left frame side.
All vertex radii in the original metric are strictly below one; all edge angles
in the tilted metric are strictly obtuse; all vertex directions have distinct
offsets modulo a quarter turn in the tilted metric. -/
theorem generic_normal_form {n : ℕ} (v : Fin n → Plane) (hinj : Function.Injective v)
    (hv : ∀ i j, v i j ∈ Icc (0:ℝ) 1)
    (hunit : ∀ i, dist (v i) (v (finRotate n i)) = 1)
    (hleft : ∀ i, ¬(v i 0=0 ∧ v (finRotate n i) 0=0)) :
    ∃ (w : ℝ) (O : Plane), 0<w ∧ (∀ i, v i 0 ≠ O 0 ∧ v i 1 ≠ O 1) ∧
      (∀ i, dist (v i) O < 1 ∧ angularDot w O (v i) (v (finRotate n i)) < 0) ∧
      (∀ i j, i≠j → angularDot w O (v i) (v j) ≠ 0 ∧
        angularDet O (v i) (v j) ≠ 0) := by
  obtain ⟨t,ht,ht',hedges⟩ := finite_tilt v hv hunit hleft
  let z : ℝ × ℝ := (1/2+t,1/2)
  let good (u : ℝ × ℝ) : Prop := ∀ i,
    (v i 0-u.1)^2+(v i 1-u.2)^2 < 1 ∧ angularDot (1+t) (coord u.1 u.2) (v i) (v (finRotate n i))<0
  have hevent : ∀ᶠ u in 𝓝 z, good u := by
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.Eventually.and
    · have cont : Continuous (fun u : ℝ × ℝ => (v i 0-u.1)^2+(v i 1-u.2)^2) := by fun_prop
      apply cont.continuousAt.eventually_lt (show ContinuousAt (fun _ : ℝ × ℝ => (1:ℝ)) z from continuousAt_const)
      change (v i 0 - (1/2+t))^2 + (v i 1 - 1/2)^2 < 1
      have hx := hv i 0
      have hc := centered_sq (hv i 1)
      have left : 0 < 5/8 + (v i 0-(1/2+t)) := by linarith [hx.1]
      have right : 0 < 5/8 - (v i 0-(1/2+t)) := by linarith [hx.2]
      nlinarith [mul_pos left right]
    · have cont : Continuous (fun u : ℝ × ℝ =>
            angularDot (1+t) (coord u.1 u.2) (v i) (v (finRotate n i))) := by
        simp only [angularDot,coord_zero,coord_one]
        fun_prop
      exact cont.continuousAt.eventually_lt
        (show ContinuousAt (fun _ : ℝ × ℝ => (0:ℝ)) z from continuousAt_const) (hedges i)
  obtain ⟨u,hu,hcoord,hs⟩ := generic_pole_eventually v hinj (show 0<1+t by linarith) z good hevent
  refine ⟨1+t,coord u.1 u.2,by linarith,hcoord,?_,hs⟩
  intro i
  refine ⟨?_,(hu i).2⟩
  have hd := dist_sq_coords (v i) (coord u.1 u.2)
  simp only [coord_zero,coord_one] at hd
  nlinarith [(hu i).1,(show 0 ≤ dist (v i) (coord u.1 u.2) from dist_nonneg)]

end UnitPolygonPolar

namespace UnitPolygonPolar

open Set Metric

/-- Translate O to zero, then stretch the x coordinate by √w. -/
noncomputable def polarMap (w : ℝ) (O p : Plane) : Plane :=
  coord (Real.sqrt w * (p 0-O 0)) (p 1-O 1)

noncomputable def polarInverse (w : ℝ) (O p : Plane) : Plane :=
  coord (O 0 + p 0/Real.sqrt w) (O 1 + p 1)

@[simp] theorem polarMap_pole (w : ℝ) (O : Plane) : polarMap w O O = 0 := by
  ext i; fin_cases i <;> simp [polarMap]

@[simp] theorem polarInverse_polarMap {w : ℝ} (hw : 0<w) (O p : Plane) :
    polarInverse w O (polarMap w O p) = p := by
  have hs := (Real.sqrt_pos.mpr hw).ne'
  ext i; fin_cases i <;> simp [polarMap,polarInverse,hs]

@[simp] theorem polarMap_polarInverse {w : ℝ} (hw : 0<w) (O p : Plane) :
    polarMap w O (polarInverse w O p) = p := by
  have hs := (Real.sqrt_pos.mpr hw).ne'
  ext i; fin_cases i <;> simp [polarMap,polarInverse] <;> field_simp

theorem polarMap_injective {w : ℝ} (hw : 0<w) (O : Plane) :
    Function.Injective (polarMap w O) :=
  (show Function.LeftInverse _ _ from polarInverse_polarMap hw O).injective

theorem polarMap_dot {w : ℝ} (hw : 0<w) (O p q : Plane) :
    (polarMap w O p) 0*(polarMap w O q) 0 + (polarMap w O p) 1*(polarMap w O q) 1 =
      angularDot w O p q := by
  simp [polarMap,angularDot]
  linear_combination (p 0-O 0)*(q 0-O 0)*Real.sq_sqrt hw.le

theorem polarMap_det (w : ℝ) (O p q : Plane) :
    (polarMap w O p) 0*(polarMap w O q) 1 - (polarMap w O p) 1*(polarMap w O q) 0 =
      Real.sqrt w * angularDet O p q := by
  simp [polarMap,angularDet]; ring

theorem polarMap_combo (w : ℝ) (O a b : Plane) {s t : ℝ} (hst : s+t=1) :
    s • polarMap w O a+t • polarMap w O b = polarMap w O (s • a+t • b) := by
  ext i; fin_cases i <;>
    simp [polarMap,PiLp.smul_apply,PiLp.add_apply,smul_eq_mul] <;>
    first | linear_combination -Real.sqrt w * O 0 * hst | linear_combination -O 1 * hst

theorem polarMap_segment_iff {w : ℝ} (hw : 0<w) {O p a b : Plane} :
    polarMap w O p ∈ segment ℝ (polarMap w O a) (polarMap w O b) ↔ p ∈ segment ℝ a b := by
  constructor
  · rintro ⟨s,t,hs,ht,hst,h⟩
    rw [polarMap_combo w O a b hst] at h
    exact ⟨s,t,hs,ht,hst,polarMap_injective hw O h⟩
  · rintro ⟨s,t,hs,ht,hst,rfl⟩
    exact ⟨s,t,hs,ht,hst,polarMap_combo w O a b hst⟩

theorem polarMap_openSegment_iff {w : ℝ} (hw : 0<w) {O p a b : Plane} :
    polarMap w O p ∈ openSegment ℝ (polarMap w O a) (polarMap w O b) ↔ p ∈ openSegment ℝ a b := by
  constructor
  · rintro ⟨s,t,hs,ht,hst,h⟩
    rw [polarMap_combo w O a b hst] at h
    exact ⟨s,t,hs,ht,hst,polarMap_injective hw O h⟩
  · rintro ⟨s,t,hs,ht,hst,rfl⟩
    exact ⟨s,t,hs,ht,hst,polarMap_combo w O a b hst⟩

/-- A hit in the diamond angular coordinates gives an actual point of the original
Euclidean unit edge. -/
theorem pull_segment_hit {w : ℝ} (hw : 0<w) {O a b x : Plane}
    (hx : x ∈ segment ℝ (polarMap w O a) (polarMap w O b)) :
    polarInverse w O x ∈ segment ℝ a b := by
  apply (polarMap_segment_iff (O := O) hw).mp
  simpa only [polarMap_polarInverse hw] using hx

theorem pull_openSegment_hit {w : ℝ} (hw : 0<w) {O a b x : Plane}
    (hx : x ∈ openSegment ℝ (polarMap w O a) (polarMap w O b)) :
    polarInverse w O x ∈ openSegment ℝ a b := by
  apply (polarMap_openSegment_iff (O := O) hw).mp
  simpa only [polarMap_polarInverse hw] using hx

/-- Any vertex weakly behind a radial hit of AB belongs to the ORIGINAL triangle OAB.
The distance-one argument can therefore be applied before affine stretching the plane. -/
theorem radial_vertex_mem_triangle {w : ℝ} (hw : 0<w) {O A B C d : Plane} {c r : ℝ}
    (hc : 0≤c) (hr : 0<r) (hcr : c ≤ r) (hz : polarMap w O C=c • d)
    (hit : r • d ∈ segment ℝ (polarMap w O A) (polarMap w O B)) :
    C ∈ convexHull ℝ {O,A,B} := by
  let X := polarInverse w O (r • d)
  have hx : X ∈ segment ℝ A B := pull_segment_hit hw hit
  have hscaled : c • d ∈ segment ℝ (0:Plane) (r • d) := by
    refine ⟨1-c/r,c/r,sub_nonneg.mpr ((div_le_one hr).mpr hcr),div_nonneg hc hr.le,
      by ring,?_⟩
    rw [smul_zero,zero_add,smul_smul,div_mul_cancel₀ _ hr.ne']
  have hcx : C ∈ segment ℝ O X := by
    apply (polarMap_segment_iff (O := O) hw).mp
    simpa only [X,polarMap_polarInverse hw,polarMap_pole,hz] using hscaled
  let H := convexHull ℝ ({O,A,B} : Set Plane)
  have hbase : ({O,A,B} : Set Plane) ⊆ H := subset_convexHull ℝ _
  have ha : A ∈ H := hbase (by simp)
  have hb : B ∈ H := hbase (by simp)
  have hX : X ∈ H := (convex_convexHull ℝ _).segment_subset ha hb hx
  exact (convex_convexHull ℝ _).segment_subset (hbase (by simp)) hX hcx

/-- Two endpoints of a unit edge cannot both stand weakly behind another unit edge
in the transformed radial chart unless the two unoriented edges are identical. -/
theorem nested_unit_edges {w : ℝ} (hw : 0<w) {O A B C D u v : Plane}
    {c d r s : ℝ} (hA : dist A O<1) (hB : dist B O<1)
    (hab : dist A B=1) (hcd : dist C D=1)
    (hc : 0≤c) (hd : 0≤d) (hr : 0<r) (hs : 0 < s) (hcr : c ≤ r) (hds : d ≤ s)
    (hzC : polarMap w O C=c • u) (hzD : polarMap w O D=d • v)
    (hitC : r • u ∈ segment ℝ (polarMap w O A) (polarMap w O B))
    (hitD : s • v ∈ segment ℝ (polarMap w O A) (polarMap w O B)) :
    (C=A ∧ D=B) ∨ (C=B ∧ D=A) :=
  unit_pair_in_triangle hA hB hab (radial_vertex_mem_triangle hw hc hr hcr hzC hitC)
    (radial_vertex_mem_triangle hw hd hs hds hzD hitD) hcd


/-- The no-crossing hypothesis in the original root statement implies strict
disjointness of the transformed open edges, including at neighboring edge indices. -/
theorem transformed_open_edges_disjoint {n : ℕ} {w : ℝ} (hw : 0<w) (O : Plane)
    (v : Fin n → Plane) (hunit : ∀ i,dist (v i) (v (finRotate n i))=1)
    (hsimple : ∀ i j, i≠j →
      segment ℝ (v i) (v (finRotate n i)) ∩ segment ℝ (v j) (v (finRotate n j)) ⊆
      ({v i,v (finRotate n i)} : Set Plane) ∩ {v j,v (finRotate n j)})
    (i j : Fin n) (hne : i≠j) :
    Disjoint (openSegment ℝ (polarMap w O (v i)) (polarMap w O (v (finRotate n i))))
      (openSegment ℝ (polarMap w O (v j)) (polarMap w O (v (finRotate n j)))) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  have hxo := pull_openSegment_hit hw hx
  have hyo := pull_openSegment_hit hw hy
  have he := (hsimple i j hne ⟨openSegment_subset_segment _ _ _ hxo,
    openSegment_subset_segment _ _ _ hyo⟩).1
  have hd : v i ≠ v (finRotate n i) := by
    intro h
    have := hunit i
    simp [h] at this
  rcases (show polarInverse w O x=v i ∨ polarInverse w O x=v (finRotate n i) by simpa using he) with h|h
  · rw [h] at hxo;exact hd (left_mem_openSegment_iff.mp hxo)
  · rw [h] at hxo;exact hd (right_mem_openSegment_iff.mp hxo)

theorem distinct_cycle_edges {n : ℕ} (hn : 3≤n) (v : Fin n → Plane)
    (hinj : Function.Injective v) {i j : Fin n} (hij : i≠j) :
    ¬((v i=v j ∧ v (finRotate n i)=v (finRotate n j)) ∨
      (v i=v (finRotate n j) ∧ v (finRotate n i)=v j)) := by
  let _ : NeZero n := ⟨by omega⟩
  rintro (⟨a,_⟩|⟨a,b⟩)
  · exact hij (hinj a)
  · have h := hinj b
    rw [hinj a,finRotate_apply,finRotate_apply,add_assoc] at h
    have htwo : (1 : Fin n) + 1 = 2 := by
      apply Fin.ext
      simp [Fin.add_def,Fin.val_ofNat,Nat.mod_eq_of_lt (show 1<n by omega),Nat.mod_eq_of_lt (show 2<n by omega)]
    rw [htwo] at h
    have z : (2:Fin n) = 0 := add_left_cancel (show j+2=j+0 by simpa using h)
    have hval := congrArg Fin.val z
    norm_num [Fin.val_ofNat,Nat.mod_eq_of_lt (show 2<n by omega)] at hval

/-- For distinct edges, if a containing angular sector hits the two rays through
the smaller sector endpoints, one of the smaller edge's endpoints stands strictly farther out. -/
theorem nested_cycle_endpoint_outside {n : ℕ} (hn : 3≤n) (v : Fin n → Plane)
    (hinj : Function.Injective v) {i j : Fin n} (hij : i≠j)
    (hunit : ∀ k,dist (v k) (v (finRotate n k))=1) {w : ℝ} (hw : 0<w)
    {O u z : Plane} (hO : ∀ k,dist (v k) O<1) {c d r s : ℝ}
    (hc : 0≤c) (hd : 0≤d) (hr : 0<r) (hs : 0 < s)
    (hzC : polarMap w O (v i)=c • u) (hzD : polarMap w O (v (finRotate n i))=d • z)
    (hitC : r • u ∈ segment ℝ (polarMap w O (v j)) (polarMap w O (v (finRotate n j))))
    (hitD : s • z ∈ segment ℝ (polarMap w O (v j)) (polarMap w O (v (finRotate n j)))) :
    r<c ∨ s<d := by
  by_contra! h
  exact distinct_cycle_edges hn v hinj hij
    (nested_unit_edges hw (hO j) (hO _) (hunit j) (hunit i) hc hd hr hs h.1 h.2 hzC hzD hitC hitD)

end UnitPolygonPolar

namespace UnitPolygonPolar

open Set UnitPolygonOrder

/-- Strict radial order at either endpoint propagates throughout the open interval
when the two continuous branches never meet in its interior. -/
theorem arc_order_from_endpoint {a b : ℝ} {outer inner : ℝ → ℝ}
    (ho : ContinuousOn outer (Icc a b)) (hi : ContinuousOn inner (Icc a b))
    (hne : ∀ x ∈ Ioo a b, outer x ≠ inner x)
    (hend : outer a < inner a ∨ outer b < inner b) :
    ∀ t ∈ Ioo a b, outer t < inner t := by
  intro t ht
  let f := fun x => outer x-inner x
  have hf : ContinuousOn f (Icc a b) := ho.sub hi
  by_contra! hn
  have hf_t : 0 ≤ f t := sub_nonneg.mpr hn
  rcases hend with ha|hb
  · have ha' : f a < 0 := sub_neg.mpr ha
    have hh := hf.mono (show Icc a t ⊆ Icc a b by intro x hx; exact ⟨hx.1,hx.2.trans ht.2.le⟩)
    obtain ⟨x,hx,hzero⟩ := isPreconnected_Icc.intermediate_value
      (left_mem_Icc.mpr ht.1.le) (right_mem_Icc.mpr ht.1.le) hh
      (show 0 ∈ Icc (f a) (f t) from ⟨ha'.le,hf_t⟩)
    have hax : a < x := lt_of_le_of_ne hx.1 (fun he => by subst x; exact ha'.ne hzero)
    exact hne x ⟨hax,hx.2.trans_lt ht.2⟩ (sub_eq_zero.mp hzero)
  · have hb' : f b < 0 := sub_neg.mpr hb
    have hh := hf.mono (show Icc t b ⊆ Icc a b by intro x hx; exact ⟨ht.1.le.trans hx.1,hx.2⟩)
    obtain ⟨x,hx,hzero⟩ := isPreconnected_Icc.intermediate_value
      (right_mem_Icc.mpr ht.2.le) (left_mem_Icc.mpr ht.2.le) hh
      (show 0 ∈ Icc (f b) (f t) from ⟨hb'.le,hf_t⟩)
    have hxb : x < b := lt_of_le_of_ne hx.2 (fun he => by subst x; exact hb'.ne hzero)
    exact hne x ⟨ht.1.trans_le hx.1,hxb⟩ (sub_eq_zero.mp hzero)

/-- Global order on a contained unit edge's angular interval. The parameter may
run through many chambers and may have an endpoint shared by the two edges. -/
theorem nested_parameter_arc {w : ℝ} (hw : 0<w) {O A B C D : Plane}
    (hA : dist A O<1) (hB : dist B O<1) (hAB : dist A B=1) (hCD : dist C D=1)
    (hdiff : ¬((C=A ∧ D=B) ∨ (C=B ∧ D=A)))
    (hdisj : Disjoint (openSegment ℝ (polarMap w O A) (polarMap w O B))
      (openSegment ℝ (polarMap w O C) (polarMap w O D)))
    {a b : ℝ} {outer inner : ℝ → ℝ} {dir : ℝ → Plane}
    (ho : ContinuousOn outer (Icc a b)) (hi : ContinuousOn inner (Icc a b))
    (hro : 0<outer a ∧ 0<outer b) (hri : 0 ≤ inner a ∧ 0 ≤ inner b)
    (hC : polarMap w O C = inner a • dir a) (hD : polarMap w O D = inner b • dir b)
    (hitA : outer a • dir a ∈ segment ℝ (polarMap w O A) (polarMap w O B))
    (hitB : outer b • dir b ∈ segment ℝ (polarMap w O A) (polarMap w O B))
    (hitO : ∀ t ∈ Ioo a b, outer t • dir t ∈ openSegment ℝ (polarMap w O A) (polarMap w O B))
    (hitI : ∀ t ∈ Ioo a b, inner t • dir t ∈ openSegment ℝ (polarMap w O C) (polarMap w O D)) :
    ∀ t ∈ Ioo a b, outer t < inner t := by
  apply arc_order_from_endpoint ho hi
  · intro t ht heq
    have h := hitI t ht
    rw [←heq] at h
    exact Set.disjoint_left.mp hdisj (hitO t ht) h
  · by_contra! h
    exact hdiff (nested_unit_edges hw hA hB hAB hCD hri.1 hri.2 hro.1 hro.2 h.1 h.2 hC hD hitA hitB)

/-- In a nested pair of positively oriented cones, two of the four boundary
determinants are automatically strictly positive. -/
theorem inner_cone_cross_pos {a b c d : Plane} (hab : 0<det a b) (hcd : 0<det c d)
    (hac : 0≤det a c) (hcb : 0≤det c b) (had : 0≤det a d) (hdb : 0≤det d b) :
    0<det a d ∧ 0<det c b := by
  have hpl : det a d*det c b = det a b*det c d + det a c*det d b := by unfold det; ring
  have hpos : 0<det a d*det c b := hpl ▸ add_pos_of_pos_of_nonneg (mul_pos hab hcd) (mul_nonneg hac hdb)
  exact (mul_pos_iff.mp hpos).resolve_right (fun h => (not_lt_of_ge had) h.1)

private noncomputable def interpolation (c d : Plane) (t : ℝ) : Plane :=
  (1-t) • c+t • d

private theorem det_interpolation_right (a c d : Plane) (t : ℝ) :
    det a (interpolation c d t) = (1-t)*det a c+t*det a d := by
  simp [det,interpolation,PiLp.smul_apply,PiLp.add_apply,smul_eq_mul]; ring

private theorem det_interpolation_left (b c d : Plane) (t : ℝ) :
    det (interpolation c d t) b = (1-t)*det c b+t*det d b := by
  simp [det,interpolation,PiLp.smul_apply,PiLp.add_apply,smul_eq_mul]; ring

private theorem den_smul (a b u : Plane) (s : ℝ) :
    den a b (s • u) = s*den a b u := by
  simp [den,det,PiLp.smul_apply,smul_eq_mul]; ring

/-- If the two endpoints of an inner edge lie in the outer edge's closed cone,
and one lies strictly farther than the corresponding hit, every open ray of
the inner edge meets the outer edge strictly first. -/
theorem nested_cone_order {a b c d u : Plane}
    (hab : 0<det a b) (hcd : 0<det c d)
    (hac : 0≤det a c) (hcb : 0≤det c b) (had : 0≤det a d) (hdb : 0≤det d b)
    (hdisj : Disjoint (openSegment ℝ a b) (openSegment ℝ c d))
    (hend : radius a b c < 1 ∨ radius a b d < 1)
    (hcu : 0<det c u) (hud : 0<det u d) :
    radius a b u < radius c d u := by
  obtain ⟨had',hcb'⟩ := inner_cone_cross_pos hab hcd hac hcb had hdb
  have hinter (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      0<det a (interpolation c d t) ∧ 0<det (interpolation c d t) b := by
    rw [det_interpolation_left,det_interpolation_right]
    exact ⟨add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2.le) hac) (mul_pos ht.1 had'),
      add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht.2) hcb') (mul_nonneg ht.1.le hdb)⟩
  have hden (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 0<den a b (interpolation c d t) := by
    rcases lt_or_eq_of_le ht.1 with hlo|hz
    · rcases lt_or_eq_of_le ht.2 with hhi|ho
      · exact add_pos (hinter t ⟨hlo,hhi⟩).1 (hinter t ⟨hlo,hhi⟩).2
      · subst t
        simpa [interpolation,den] using add_pos_of_pos_of_nonneg had' hdb
    · subst t
      simpa [interpolation,den] using add_pos_of_nonneg_of_pos hac hcb'
  have hc : Continuous (interpolation c d) := by unfold interpolation; fun_prop
  have hr : ContinuousOn (fun t => radius a b (interpolation c d t)) (Icc (0:ℝ) 1) :=
    fun t ht => (continuousAt_radius (hden t ht).ne').comp_continuousWithinAt hc.continuousAt.continuousWithinAt
  have hlt := arc_order_from_endpoint (inner := fun _ => (1:ℝ)) hr continuousOn_const
    (fun t ht hEq => by
      have ho := ray_hit_open (hinter t ht).1 (hinter t ht).2
      rw [hEq,one_smul] at ho
      exact Set.disjoint_left.mp hdisj ho
        ⟨1-t,t,sub_pos.mpr ht.2,ht.1,by ring,rfl⟩)
    (by simpa [interpolation] using hend)
  have hin := ray_hit_open hcu hud
  obtain ⟨s,t,hs,ht,hst,hx⟩ := hin
  have ht' : t ∈ Ioo (0:ℝ) 1 := ⟨ht,by linarith⟩
  have he : interpolation c d t = radius c d u • u := by
    simpa [interpolation,show 1-t=s by linarith] using hx
  have hlt' := hlt t ht'
  have hden' := hden t ⟨ht'.1.le,ht'.2.le⟩
  rw [he,den_smul] at hden'
  have hrpos : 0<radius c d u := div_pos hcd (add_pos hcu hud)
  have hup : 0<den a b u := (mul_pos_iff_of_pos_left hrpos).mp hden'
  change det a b / den a b (interpolation c d t) < 1 at hlt'
  rw [he,den_smul,div_lt_one hden'] at hlt'
  exact (div_lt_iff₀ hup).mpr hlt'

/-- Every interior ray of a contained unit edge meets the containing edge
strictly first. All four endpoint-containment tests are weak determinants, so
a shared endpoint does not require a separate case. -/
theorem nested_unit_cone_order {w : ℝ} (hw : 0<w) {O A B C D u : Plane}
    (hA : dist A O<1) (hB : dist B O<1) (hAB : dist A B=1) (hCD : dist C D=1)
    (hdiff : ¬((C=A ∧ D=B) ∨ (C=B ∧ D=A)))
    (hdisj : Disjoint (openSegment ℝ (polarMap w O A) (polarMap w O B))
      (openSegment ℝ (polarMap w O C) (polarMap w O D)))
    (hab : 0<det (polarMap w O A) (polarMap w O B)) (hcd : 0<det (polarMap w O C) (polarMap w O D))
    (hac : 0≤det (polarMap w O A) (polarMap w O C)) (hcb : 0≤det (polarMap w O C) (polarMap w O B))
    (had : 0≤det (polarMap w O A) (polarMap w O D)) (hdb : 0≤det (polarMap w O D) (polarMap w O B))
    (hcu : 0<det (polarMap w O C) u) (hud : 0<det u (polarMap w O D)) :
    radius (polarMap w O A) (polarMap w O B) u < radius (polarMap w O C) (polarMap w O D) u := by
  apply nested_cone_order hab hcd hac hcb had hdb hdisj _ hcu hud
  obtain ⟨had',hcb'⟩ := inner_cone_cross_pos hab hcd hac hcb had hdb
  have hcpos := add_pos_of_nonneg_of_pos hac hcb'
  have hdpos := add_pos_of_pos_of_nonneg had' hdb
  by_contra! hh
  exact hdiff (nested_unit_edges hw hA hB hAB hCD zero_le_one zero_le_one
    (div_pos hab hcpos) (div_pos hab hdpos) hh.1 hh.2 (one_smul _ _).symm (one_smul _ _).symm
    (ray_hit hac hcb hcpos) (ray_hit had hdb hdpos))

end UnitPolygonPolar

namespace UnitPolygonPolar

open Set Metric

/-- Unoriented adjacency in the given finite cyclic vertex list. -/
def cycleEdge {α : Type*} {n : ℕ} (v : Fin n → α) (p q : α) : Prop :=
  ∃ i, (v i = p ∧ v (finRotate n i) = q) ∨ (v i = q ∧ v (finRotate n i) = p)

theorem cycleEdge_symm {α : Type*} {n : ℕ} {v : Fin n → α} {p q : α}
    (h : cycleEdge v p q) : cycleEdge v q p := by
  obtain ⟨i,h⟩ := h
  exact ⟨i,h.symm⟩

private theorem neighbor_options {α : Type*} {n : ℕ} {v : Fin n → α} (hv : Function.Injective v)
    {i : Fin n} {p : α} (h : cycleEdge v (v i) p) :
    p = v (finRotate n i) ∨ p = v ((finRotate n).symm i) := by
  obtain ⟨j,⟨a,b⟩|⟨a,b⟩⟩ := h
  · obtain rfl := hv a
    exact Or.inl b.symm
  · have hji : j=(finRotate n).symm i := (Equiv.eq_symm_apply _).mpr (hv b)
    exact Or.inr (a.symm.trans (congrArg v hji))

/-- If the four edges of a quadrilateral cycle occur in a larger injective cyclic list,
every edge of that list is an edge of the quadrilateral. -/
theorem cycle_containing_quadrilateral {α : Type*} {n : ℕ} (hn : 3≤n) (v : Fin n → α)
    (hv : Function.Injective v) (w : Fin 4 → α) (hw : Function.Injective w)
    (hall : ∀ j, cycleEdge v (w j) (w (finRotate 4 j))) :
    ∀ i, cycleEdge w (v i) (v (finRotate n i)) := by
  have atVertex (i : Fin n) (j : Fin 4) (h : v i = w j) :
      cycleEdge w (v i) (v (finRotate n i)) := by
    have first := hall j
    have second := cycleEdge_symm (hall ((finRotate 4).symm j))
    rw [Equiv.apply_symm_apply] at second
    rw [← h] at first second
    have separate : w (finRotate 4 j) ≠ w ((finRotate 4).symm j) :=
      hw.ne ((show ∀ k : Fin 4, finRotate 4 k ≠ (finRotate 4).symm k by decide) j)
    rcases neighbor_options hv first with hn'|hp <;>
      rcases neighbor_options hv second with hn''|hp'
    · exact (separate (hn'.trans hn''.symm)).elim
    · exact ⟨j,Or.inl ⟨h.symm,hn'⟩⟩
    · exact ⟨(finRotate 4).symm j,Or.inr ⟨hn'',by simpa using h.symm⟩⟩
    · exact (separate (hp.trans hp'.symm)).elim
  have invariant (i : Fin n) (h : ∃ j, v i = w j) : ∃ j, v (finRotate n i)=w j := by
    obtain ⟨j,h⟩ := h
    obtain ⟨k,hk|hk⟩ := atVertex i j h
    · exact ⟨_,hk.2.symm⟩
    · exact ⟨_,hk.1.symm⟩
  obtain ⟨i0,hh⟩ := hall 0
  obtain ⟨j0,hj0⟩ : ∃ j, v i0 = w j := by
    rcases hh with hh|hh
    · exact ⟨_,hh.1⟩
    · exact ⟨_,hh.1⟩
  have orbit (k : ℕ) : ∃ j, v (((finRotate n)^k) i0) = w j := by
    induction k with
    | zero => exact ⟨_,by simpa using hj0⟩
    | succ k ih =>
      rw [pow_succ',Equiv.Perm.mul_apply]
      exact invariant _ ih
  have notfixed (i : Fin n) : finRotate n i ≠ i := by
    apply Equiv.Perm.mem_support.mp
    rw [support_finRotate_of_le (by omega)]
    exact Finset.mem_univ _
  intro i
  obtain ⟨k,hk⟩ := ((isCycle_finRotate_of_le (by omega : 2≤n)).sameCycle
      (notfixed i0) (notfixed i)).exists_nat_pow_eq
  obtain ⟨j,hj⟩ := orbit k
  exact atVertex i j (hk ▸ hj)

def squareSet : Set Plane := {x | ∀ i, x i ∈ Icc (0:ℝ) 1}

theorem mem_frontier_square (p : Plane) :
    p ∈ frontier squareSet ↔ p ∈ squareSet ∧ ∃ i, p i=0 ∨ p i=1 := by
  let E := PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)
  let K : Set (Fin 2 → ℝ) := Set.univ.pi (fun _ => Icc 0 1)
  have hK : IsClosed K := isClosed_set_pi (fun _ _ => isClosed_Icc)
  have hS : squareSet = E ⁻¹' K := by
    ext x
    change (∀ i, x i ∈ Icc (0:ℝ) 1) ↔ (∀ i, i ∈ (univ : Set (Fin 2)) → x i ∈ Icc (0:ℝ) 1)
    simp only [mem_univ,true_implies]
  rw [hS,← E.preimage_frontier,frontier,hK.closure_eq]
  change (p ∈ E ⁻¹' K ∧ E p ∉ interior K) ↔ _
  rw [show interior K = Set.univ.pi (fun _ => Ioo 0 1) by
    simp only [K,interior_pi_set Set.finite_univ,interior_Icc]]
  have hchar : ∀ i, (E p) i = p i := fun i => rfl
  simp only [K,mem_preimage,Set.mem_pi,Set.mem_univ,true_implies,hchar,
    mem_Ioo,mem_Icc,not_forall]
  constructor
  · rintro ⟨hp,⟨i,hi⟩⟩
    exact ⟨hp,i,by rcases hp i with ⟨h₁,h₂⟩; by_contra! hh; exact hi ⟨lt_of_le_of_ne h₁ hh.1.symm,
      lt_of_le_of_ne h₂ hh.2⟩⟩
  · rintro ⟨hp,⟨i,hi|hi⟩⟩
    · exact ⟨hp,i,by rw [hi]; simp⟩
    · exact ⟨hp,i,by rw [hi]; simp⟩

theorem horizontal_segment {p : Plane} (h : ℝ) :
    p ∈ segment ℝ (coord 0 h) (coord 1 h) ↔ p 0 ∈ Icc (0:ℝ) 1 ∧ p 1=h := by
  constructor
  · rintro ⟨a,b,ha,hb,hab,rfl⟩
    simp [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    exact ⟨⟨hb,by linarith⟩,by linear_combination h*hab⟩
  · rintro ⟨hp,h₁⟩
    refine ⟨1-p 0,p 0,by linarith [hp.2],hp.1,by ring,?_⟩
    ext i
    fin_cases i <;> simp [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,h₁] <;> ring

theorem vertical_segment {p : Plane} (h : ℝ) :
    p ∈ segment ℝ (coord h 0) (coord h 1) ↔ p 0=h ∧ p 1 ∈ Icc (0:ℝ) 1 := by
  constructor
  · rintro ⟨a,b,ha,hb,hab,rfl⟩
    simp [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    exact ⟨by linear_combination h*hab,hb,by linarith⟩
  · rintro ⟨h₀,hp⟩
    refine ⟨1-p 1,p 1,by linarith [hp.2],hp.1,by ring,?_⟩
    ext i
    fin_cases i <;> simp [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,h₀] <;> ring

def corner : Fin 4 → Plane := ![coord 0 0,coord 1 0,coord 1 1,coord 0 1]

@[simp] private theorem coord_eq_iff (a b c d : ℝ) :
    coord a b = coord c d ↔ a=c ∧ b=d := by
  constructor
  · intro h
    exact ⟨congrArg (fun p : Plane => p 0) h,congrArg (fun p : Plane => p 1) h⟩
  · rintro ⟨rfl,rfl⟩;rfl

private theorem corner_injective : Function.Injective corner := by
  intro i j h
  have x := congrArg (fun z : Plane => z 0) h
  have y := congrArg (fun z : Plane => z 1) h
  fin_cases i <;> fin_cases j <;> simp_all [corner]

theorem frontier_eq_corner_segments : frontier squareSet =
    ⋃ i, segment ℝ (corner i) (corner (finRotate 4 i)) := by
  ext p
  rw [mem_frontier_square,Set.mem_iUnion]
  have hs : p ∈ squareSet ↔ p 0 ∈ Icc (0:ℝ) 1 ∧ p 1 ∈ Icc (0:ℝ) 1 := by
    constructor
    · exact fun h => ⟨h 0,h 1⟩
    · rintro ⟨h₀,h₁⟩ i; fin_cases i <;> assumption
  rw [hs]
  have a : p ∈ segment ℝ (corner 0) (corner (finRotate 4 0)) ↔
      p 0 ∈ Icc (0:ℝ) 1 ∧ p 1=0 := horizontal_segment 0
  have b : p ∈ segment ℝ (corner 1) (corner (finRotate 4 1)) ↔
      p 0=1 ∧ p 1 ∈ Icc (0:ℝ) 1 := vertical_segment 1
  have c : p ∈ segment ℝ (corner 2) (corner (finRotate 4 2)) ↔
      p 0 ∈ Icc (0:ℝ) 1 ∧ p 1=1 := by
    rw [segment_symm]; exact horizontal_segment 1
  have d : p ∈ segment ℝ (corner 3) (corner (finRotate 4 3)) ↔
      p 0=0 ∧ p 1 ∈ Icc (0:ℝ) 1 := by
    rw [segment_symm]; exact vertical_segment 0
  constructor
  · rintro ⟨⟨h₀,h₁⟩,⟨i,hi⟩⟩
    fin_cases i
    · rcases hi with h|h
      · exact ⟨3,d.mpr ⟨h,h₁⟩⟩
      · exact ⟨1,b.mpr ⟨h,h₁⟩⟩
    · rcases hi with h|h
      · exact ⟨0,a.mpr ⟨h₀,h⟩⟩
      · exact ⟨2,c.mpr ⟨h₀,h⟩⟩
  · rintro ⟨i,h⟩
    fin_cases i
    · obtain ⟨h₀,h₁⟩ := a.mp h
      exact ⟨⟨h₀,by rw [h₁]; exact ⟨le_rfl,zero_le_one⟩⟩,1,Or.inl h₁⟩
    · obtain ⟨h₀,h₁⟩ := b.mp h
      exact ⟨⟨by rw [h₀]; exact ⟨zero_le_one,le_rfl⟩,h₁⟩,0,Or.inr h₀⟩
    · obtain ⟨h₀,h₁⟩ := c.mp h
      exact ⟨⟨h₀,by rw [h₁]; exact ⟨zero_le_one,le_rfl⟩⟩,1,Or.inr h₁⟩
    · obtain ⟨h₀,h₁⟩ := d.mp h
      exact ⟨⟨by rw [h₀]; exact ⟨le_rfl,zero_le_one⟩,h₁⟩,0,Or.inl h₀⟩

theorem outline_eq_of_all_frame_edges {n : ℕ} (hn : 3≤n) (v : Fin n → Plane)
    (hv : Function.Injective v) (hall : ∀ j, cycleEdge v (corner j) (corner (finRotate 4 j))) :
    (⋃ i, segment ℝ (v i) (v (finRotate n i))) = frontier squareSet := by
  rw [frontier_eq_corner_segments]
  have inclusion {m k : ℕ} {a : Fin m → Plane} {b : Fin k → Plane}
      (h : ∀ i,cycleEdge b (a i) (a (finRotate m i))) :
      (⋃ i,segment ℝ (a i) (a (finRotate m i))) ⊆ ⋃ j,segment ℝ (b j) (b (finRotate k j)) := by
    intro p hp
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hp
    obtain ⟨j,⟨h₁,h₂⟩|⟨h₁,h₂⟩⟩ := h i
    · exact Set.mem_iUnion.mpr ⟨j,by rwa [h₁,h₂]⟩
    · exact Set.mem_iUnion.mpr ⟨j,by rwa [h₁,h₂,segment_symm]⟩
  exact Subset.antisymm (inclusion (cycle_containing_quadrilateral hn v hv corner corner_injective hall))
    (inclusion hall)

end UnitPolygonPolar

namespace UnitPolygonPolar

open Set Metric

/-- Square symmetry carrying frame side j (in counterclockwise order from the bottom)
onto the left edge. -/
def chart (j : Fin 4) (p : Plane) : Plane :=
  ![coord (p 1) (p 0),coord (1-p 0) (p 1),coord (1-p 1) (p 0),p] j

def undoChart (j : Fin 4) (p : Plane) : Plane :=
  ![coord (p 1) (p 0),coord (1-p 0) (p 1),coord (p 1) (1-p 0),p] j

@[simp] theorem undo_chart (j : Fin 4) (p : Plane) : undoChart j (chart j p) = p := by
  ext i; fin_cases j <;> fin_cases i <;> simp [chart,undoChart]

@[simp] theorem chart_undo (j : Fin 4) (p : Plane) : chart j (undoChart j p) = p := by
  ext i; fin_cases j <;> fin_cases i <;> simp [chart,undoChart]

theorem chart_isometry (j : Fin 4) (p q : Plane) : dist (chart j p) (chart j q) = dist p q := by
  have h : dist (chart j p) (chart j q)^2 = dist p q ^2 := by
    rw [dist_sq_coords,dist_sq_coords]
    fin_cases j <;> simp [chart] <;> ring
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp h

theorem chart_injective (j : Fin 4) : Function.Injective (chart j) :=
  (show Function.LeftInverse (undoChart j) (chart j) from undo_chart j).injective

theorem chart_mem_square (j : Fin 4) {p : Plane} (hp : p ∈ squareSet) : chart j p ∈ squareSet := by
  intro i
  have h₀ := hp 0
  have h₁ := hp 1
  fin_cases j <;> fin_cases i <;> simp [chart] <;>
    first | exact h₀ | exact h₁ | constructor <;> linarith [h₀.1,h₀.2,h₁.1,h₁.2]

private theorem pts_eq {p q : Plane} (h₀ : p 0 = q 0) (h₁ : p 1 = q 1) : p=q := by
  ext i; fin_cases i <;> assumption

theorem unit_along_left {p q : Plane} (hp : p∈squareSet) (hq : q∈squareSet)
    (hzero : p 0=0 ∧ q 0=0) (hd : dist p q=1) :
    (p=coord 0 0 ∧ q=coord 0 1) ∨ (p=coord 0 1 ∧ q=coord 0 0) := by
  have h := dist_sq_coords p q
  rw [hd,hzero.1,hzero.2] at h
  have h₁ := hp 1
  have h₂ := hq 1
  have hfrac : (p 1-q 1-1)*(p 1-q 1+1)=0 := by nlinarith
  rcases mul_eq_zero.mp hfrac with h'|h'
  · exact Or.inr ⟨pts_eq hzero.1 (by change p 1=1; linarith [h₁.2,h₂.1]),
      pts_eq hzero.2 (by change q 1=0; linarith [h₁.2,h₂.1])⟩
  · exact Or.inl ⟨pts_eq hzero.1 (by change p 1=0; linarith [h₁.1,h₂.2]),
      pts_eq hzero.2 (by change q 1=1; linarith [h₁.1,h₂.2])⟩

private theorem left_frame_endpoints (j : Fin 4) :
    (undoChart j (coord 0 0)=corner j ∧ undoChart j (coord 0 1)=corner (finRotate 4 j)) ∨
    (undoChart j (coord 0 1)=corner j ∧ undoChart j (coord 0 0)=corner (finRotate 4 j)) := by
  have r₀ : finRotate 4 0=1 := by decide
  have r₁ : finRotate 4 1=2 := by decide
  have r₂ : finRotate 4 2=3 := by decide
  have r₃ : finRotate 4 3=0 := by decide
  fin_cases j
  · left; constructor <;> apply pts_eq <;> norm_num [r₀,undoChart,corner] <;> rfl
  · left; constructor <;> apply pts_eq <;> norm_num [r₁,undoChart,corner] <;> rfl
  · right; constructor <;> apply pts_eq <;> norm_num [r₂,undoChart,corner] <;> rfl
  · right; constructor <;> apply pts_eq <;> norm_num [r₃,undoChart,corner] <;> rfl

theorem left_side_absent_after_chart {n : ℕ} (v : Fin n → Plane) (j : Fin 4)
    (hv : ∀ i, v i ∈ squareSet) (hu : ∀ i, dist (v i) (v (finRotate n i))=1)
    (hm : ¬cycleEdge v (corner j) (corner (finRotate 4 j))) :
    ∀ i, ¬(chart j (v i) 0=0 ∧ chart j (v (finRotate n i)) 0=0) := by
  intro i hh
  have h := unit_along_left (chart_mem_square j (hv i)) (chart_mem_square j (hv _)) hh
    ((chart_isometry _ _ _).trans (hu i))
  apply hm
  refine ⟨i,?_⟩
  rcases h with ⟨ha,hb⟩|⟨ha,hb⟩ <;>
    have ha' := congrArg (undoChart j) ha <;> have hb' := congrArg (undoChart j) hb <;>
    simp only [undo_chart] at ha' hb' <;>
    rcases left_frame_endpoints j with ⟨hx,hy⟩|⟨hx,hy⟩ <;> aesop

private def gain (j : Fin 4) (w : ℝ) : ℝ := ![w,1,w,1] j
private noncomputable def ratio (j : Fin 4) (w : ℝ) : ℝ := ![1/w,w,1/w,w] j

private theorem chart_dot (j : Fin 4) {w : ℝ} (hw : 0<w) (u p q : Plane) :
    gain j w * angularDot (ratio j w) (undoChart j u) p q =
    angularDot w u (chart j p) (chart j q) := by
  fin_cases j <;> simp [gain,ratio,undoChart,chart,angularDot] <;> field_simp <;> ring

private theorem chart_det_ne (j : Fin 4) (u p q : Plane)
    (hd : angularDet u (chart j p) (chart j q) ≠ 0) : angularDet (undoChart j u) p q ≠ 0 := by
  intro h
  apply hd
  fin_cases j <;> simp [angularDet,chart,undoChart] at h ⊢ <;>
    first | linear_combination h | linear_combination -h

private theorem chart_axes_ne (j : Fin 4) (u p : Plane)
    (h : chart j p 0 ≠ u 0 ∧ chart j p 1 ≠ u 1) :
    p 0 ≠ undoChart j u 0 ∧ p 1 ≠ undoChart j u 1 := by
  fin_cases j <;> simp [chart,undoChart] at h ⊢ <;> constructor <;> intro he <;>
    first | exact h.1 he | exact h.2 he | apply h.1; linarith

/-- Pole and affine-metric normal form for the original (unmodified) vertices and the
exact hypotheses on the root's simple unit cycle. -/
theorem normal_form_of_nonframe {n : ℕ} (hn : 3≤n) (v : Fin n → Plane)
    (hinj : Function.Injective v) (hv : ∀ i, v i ∈ squareSet)
    (hunit : ∀ i, dist (v i) (v (finRotate n i))=1)
    (hnf : (⋃ i,segment ℝ (v i) (v (finRotate n i))) ≠ frontier squareSet) :
    ∃ (w : ℝ) (O : Plane), 0<w ∧ (∀ i, v i 0 ≠ O 0 ∧ v i 1 ≠ O 1) ∧
      (∀ i, dist (v i) O < 1 ∧ angularDot w O (v i) (v (finRotate n i)) < 0) ∧
      (∀ i j, i≠j → angularDot w O (v i) (v j) ≠ 0 ∧ angularDet O (v i) (v j) ≠ 0) := by
  classical
  obtain ⟨j,hm⟩ : ∃ j, ¬cycleEdge v (corner j) (corner (finRotate 4 j)) := by
    by_contra! h
    exact hnf (outline_eq_of_all_frame_edges hn v hinj h)
  obtain ⟨w,u,hw,hcoord,hunits,hgen⟩ := generic_normal_form (fun i => chart j (v i))
    ((chart_injective j).comp hinj) (fun i => chart_mem_square j (hv i))
    (fun i => (chart_isometry _ _ _).trans (hunit i)) (left_side_absent_after_chart v j hv hunit hm)
  have hg : 0<gain j w := by fin_cases j <;> simp [gain,hw]
  have hr : 0<ratio j w := by fin_cases j <;> simp [ratio,hw]
  refine ⟨ratio j w,undoChart j u,hr,fun i => chart_axes_ne j u _ (hcoord i),?_,?_⟩
  · intro i
    obtain ⟨hd,ha⟩ := hunits i
    constructor
    · rwa [← chart_isometry j,chart_undo]
    · exact neg_of_mul_neg_right (by rwa [chart_dot j hw]) hg.le
  · intro i k h
    obtain ⟨ha,hd⟩ := hgen i k h
    exact ⟨fun hzero => ha (by rw [← chart_dot j hw,hzero,mul_zero]),chart_det_ne _ _ _ _ hd⟩

end UnitPolygonPolar

namespace UnitPolygonPolar

open UnitPolygonLayout UnitPolygonGrid UnitPolygonAngles

private def onClosedArc {N : ℕ} (a b x : Fin N) : Prop :=
  if a.val ≤ b.val then a.val ≤ x.val ∧ x.val ≤ b.val else a.val ≤ x.val ∨ x.val ≤ b.val

private theorem subset_arc_endpoints {N : ℕ} {a b c d : Fin N} (hcd : c≠d) (hd : 0<d.val)
    (hsub : Sectors.arc c d ⊆ Sectors.arc a b) : onClosedArc a b c ∧ onClosedArc a b d := by
  have hne : c.val ≠ d.val := fun h => hcd (Fin.ext h)
  let p : Fin N := ⟨d.val-1,lt_of_le_of_lt (Nat.sub_le _ _) d.isLt⟩
  have hcv := c.isLt
  have hdv := d.isLt
  have hav := a.isLt
  have hbv := b.isLt
  have hpv : p.val=d.val-1 := rfl
  have hc : c ∈ Sectors.arc c d := by
    rw [Sectors.mem_arc]
    unfold Sectors.liftEnd
    split_ifs with h
    · exact Or.inl ⟨le_rfl,lt_of_le_of_ne (show c.val ≤ d.val from h) hne⟩
    · exact Or.inl ⟨le_rfl,by omega⟩
  have hp : p ∈ Sectors.arc c d := by
    rw [Sectors.mem_arc]
    unfold Sectors.liftEnd
    split_ifs with h
    · have hv : c.val ≤ d.val := h
      exact Or.inl ⟨by omega,by omega⟩
    · exact Or.inr ⟨by omega,by omega⟩
  have hc' := Sectors.mem_arc.mp (hsub hc)
  have hp' := Sectors.mem_arc.mp (hsub hp)
  unfold onClosedArc
  unfold Sectors.liftEnd at hc' hp'
  by_cases h : a≤b
  · have hh : a.val≤b.val := h
    simp only [if_pos h] at hc' hp'
    simp only [if_pos hh]
    omega
  · have hh : ¬a.val≤b.val := h
    simp only [if_neg h] at hc' hp'
    simp only [if_neg hh]
    omega

private theorem closed_left_keys {a b x : ℝ} (ha : 0≤a) (ha' : a<4)
    (hb : 0≤b) (hb' : b<4) (hx : 0≤x) (hx' : x<4)
    (hor : leftOf a b) (hc : if a ≤ b then a≤x ∧ x≤b else a≤x ∨ x≤b) :
    (a=x ∨ leftOf a x) ∧ (x=b ∨ leftOf x b) := by
  unfold leftOf at *
  split_ifs at hc <;> grind

private theorem closed_vertex_cone {V : Type*} (r : Rays V) {a b x : V}
    (hab : 0<UnitPolygonOrder.det (r.vertex a) (r.vertex b))
    (hx : onClosedArc (r.index a) (r.index b) (r.index x)) :
    0≤UnitPolygonOrder.det (r.vertex a) (r.vertex x) ∧
      0≤UnitPolygonOrder.det (r.vertex x) (r.vertex b) := by
  have hbnd := fun k => r.tick_bounds k
  have hkeys := closed_left_keys (hbnd _).1 (hbnd _).2 (hbnd _).1 (hbnd _).2
    (hbnd (r.index x)).1 (hbnd _).2 (r.det_vertex_pos.mp hab) (by
      unfold onClosedArc at hx
      simpa only [r.grid.tick_mono.le_iff_le] using hx)
  have nonnegOf {i j : V}
      (h : r.grid.tick (r.index i).val = r.grid.tick (r.index j).val ∨
        leftOf (r.grid.tick (r.index i).val) (r.grid.tick (r.index j).val)) :
      0≤UnitPolygonOrder.det (r.vertex i) (r.vertex j) := by
    rcases h with he|he
    · have hh := r.index_injective (Fin.ext (r.grid.tick_mono.injective he))
      subst j
      simp [UnitPolygonOrder.det,mul_comm]
    · exact (r.det_vertex_pos.mpr he).le
  exact ⟨nonnegOf hkeys.1,nonnegOf hkeys.2⟩

/-- Finite inclusion of chamber sets places both endpoint rays of the inner
segment in the closed determinant cone of the outer segment. -/
theorem cone_of_arc_subset {V : Type*} (r : Rays V) {a b c d : V}
    (hab : 0<UnitPolygonOrder.det (r.vertex a) (r.vertex b))
    (hcd : 0<UnitPolygonOrder.det (r.vertex c) (r.vertex d))
    (hsub : Sectors.arc (r.index c) (r.index d) ⊆ Sectors.arc (r.index a) (r.index b)) :
    0≤UnitPolygonOrder.det (r.vertex a) (r.vertex c) ∧
    0≤UnitPolygonOrder.det (r.vertex c) (r.vertex b) ∧
    0≤UnitPolygonOrder.det (r.vertex a) (r.vertex d) ∧
    0≤UnitPolygonOrder.det (r.vertex d) (r.vertex b) := by
  have hne : r.index c ≠ r.index d := by
    intro h
    have he := r.index_injective h
    subst d
    simp [UnitPolygonOrder.det,mul_comm] at hcd
  have hd : 0 < (r.index d).val := by
    by_contra! h
    have hz : (r.index d).val=0 := by omega
    have hk := r.tick_vertex d
    rw [hz] at hk
    have hz' : r.grid.tick 0=0 := by simpa using r.tick_boundary 0
    rw [hz'] at hk
    unfold key at hk
    linarith [r.positive d, (Nat.cast_nonneg (r.quadrant d).val : (0:ℝ)≤(r.quadrant d).val)]
  obtain ⟨hC,hD⟩ := subset_arc_endpoints hne hd hsub
  have hc := closed_vertex_cone r hab hC
  exact ⟨hc.1,hc.2,closed_vertex_cone r hab hD⟩

/-- Generate the exact diamond-chart data from the original Euclidean
hypotheses without choosing any rays by hand. -/
theorem rays_of_nonframe {n : ℕ} (hn : 3≤n) (v : Fin n → Plane)
    (hinj : Function.Injective v) (hv : ∀ i, v i ∈ squareSet)
    (hunit : ∀ i, dist (v i) (v (finRotate n i))=1)
    (hnf : (⋃ i,segment ℝ (v i) (v (finRotate n i))) ≠ frontier squareSet) :
    ∃ (w : ℝ) (O : Plane) (r : Rays (Fin n)), 0<w ∧
      r.vertex = (fun i => polarMap w O (v i)) ∧
      (∀ i, dist (v i) O<1 ∧ dot (r.vertex i) (r.vertex (finRotate n i))<0) ∧
      (∀ i j, i≠j → UnitPolygonOrder.det (r.vertex i) (r.vertex j) ≠ 0) := by
  obtain ⟨w,O,hw,haxes,hO,hgen⟩ := normal_form_of_nonframe hn v hinj hv hunit hnf
  let z := fun i => polarMap w O (v i)
  have hx (i : Fin n) : z i 0 ≠ 0 := by
    change Real.sqrt w*(v i 0-O 0)≠0
    exact mul_ne_zero (Real.sqrt_pos.mpr hw).ne' (sub_ne_zero.mpr (haxes i).1)
  have hy (i : Fin n) : z i 1 ≠ 0 := sub_ne_zero.mpr (haxes i).2
  have hsep (i j : Fin n) (hij : i≠j) : det (z i) (z j) ≠ 0 ∧ dot (z i) (z j) ≠ 0 := by
    obtain ⟨ho,hd⟩ := hgen i j hij
    exact ⟨(polarMap_det w O (v i) (v j)).trans_ne (mul_ne_zero (Real.sqrt_pos.mpr hw).ne' hd),
      (polarMap_dot hw O (v i) (v j)).trans_ne ho⟩
  obtain ⟨r,hr⟩ := Rays.of_generic z hx hy hsep
  refine ⟨w,O,r,hw,hr,?_,?_⟩
  · intro i
    rw [hr]
    exact ⟨(hO i).1,(polarMap_dot hw O (v i) (v (finRotate n i))).trans_lt (hO i).2⟩
  · rw [hr]
    exact fun i j hij => (hsep i j hij).1

/-- Direct interface for stack sorting. If the active sectors of CD are a
subset of those of AB, every active chamber orders AB strictly before CD. -/
theorem sample_order_of_arc_subset {V : Type*} (r : Rays V) (v : V → Plane)
    {w : ℝ} (hw : 0<w) {O : Plane} (hv : r.vertex = fun i => polarMap w O (v i))
    {a b c d : V} (hA : dist (v a) O<1) (hB : dist (v b) O<1)
    (hAB : dist (v a) (v b)=1) (hCD : dist (v c) (v d)=1)
    (hdiff : ¬((v c=v a ∧ v d=v b) ∨ (v c=v b ∧ v d=v a)))
    (hdisj : Disjoint (openSegment ℝ (r.vertex a) (r.vertex b)) (openSegment ℝ (r.vertex c) (r.vertex d)))
    (hab : 0<UnitPolygonOrder.det (r.vertex a) (r.vertex b))
    (hcd : 0<UnitPolygonOrder.det (r.vertex c) (r.vertex d))
    (hsub : Sectors.arc (r.index c) (r.index d) ⊆ Sectors.arc (r.index a) (r.index b))
    {k : r.Tick} (hk : k ∈ Sectors.arc (r.index c) (r.index d)) :
    UnitPolygonOrder.radius (r.vertex a) (r.vertex b) (r.directionAt k (r.grid.sample k.val)) <
      UnitPolygonOrder.radius (r.vertex c) (r.vertex d) (r.directionAt k (r.grid.sample k.val)) := by
  obtain ⟨ha1,hb1,ha2,hb2⟩ := cone_of_arc_subset r hab hcd hsub
  obtain ⟨hl,hu⟩ := r.sample_bounds k
  obtain ⟨hcu,hud⟩ := (r.chamber_determinants hcd hl hu).mp hk
  rw [hv] at *
  exact nested_unit_cone_order hw hA hB hAB hCD hdiff hdisj hab hcd ha1 hb1 ha2 hb2 hcu hud

end UnitPolygonPolar

namespace UnitPolygonPolar

open Set UnitPolygonChambers

/-- The exact simple-polygon incidence condition transports through the affine
map, including all allowed intersections at a shared vertex. -/
theorem polarMap_preserves_simple {n : ℕ} (v : Fin n → Plane) {w : ℝ} (hw : 0<w) (O : Plane)
    (hsimple : ∀ i j, i≠j →
      segment ℝ (v i) (v (finRotate n i)) ∩ segment ℝ (v j) (v (finRotate n j)) ⊆
        ({v i,v (finRotate n i)} : Set Plane) ∩ {v j,v (finRotate n j)}) :
    ∀ i j, i≠j →
      segment ℝ (polarMap w O (v i)) (polarMap w O (v (finRotate n i))) ∩
        segment ℝ (polarMap w O (v j)) (polarMap w O (v (finRotate n j))) ⊆
      ({polarMap w O (v i),polarMap w O (v (finRotate n i))} : Set Plane) ∩
        {polarMap w O (v j),polarMap w O (v (finRotate n j))} := by
  intro i j hij x hx
  have hy := hsimple i j hij ⟨pull_segment_hit hw hx.1,pull_segment_hit hw hx.2⟩
  have pair (p q : Plane) (h : polarInverse w O x ∈ ({p,q} : Set Plane)) :
      x ∈ ({polarMap w O p,polarMap w O q} : Set Plane) := by
    simp only [mem_insert_iff,mem_singleton_iff] at h ⊢
    rcases h with he|he
    · exact Or.inl ((polarMap_polarInverse hw O x).symm.trans (congrArg _ he))
    · exact Or.inr ((polarMap_polarInverse hw O x).symm.trans (congrArg _ he))
  exact ⟨pair _ _ hy.1,pair _ _ hy.2⟩

/-- Direct bridge from the official Euclidean hypotheses to the finite stack
certificate. Every containing edge appears at smaller radius wherever the
contained edge is active. -/
theorem normalized_polygon_of_nonframe {n : ℕ} (hn : 3≤n) (v : Fin n → Plane)
    (hinj : Function.Injective v) (hv : ∀ i, v i ∈ squareSet)
    (hunit : ∀ i, dist (v i) (v (finRotate n i))=1)
    (hsimple : ∀ i j, i≠j →
      segment ℝ (v i) (v (finRotate n i)) ∩ segment ℝ (v j) (v (finRotate n j)) ⊆
        ({v i,v (finRotate n i)} : Set Plane) ∩ {v j,v (finRotate n j)})
    (hnf : (⋃ i,segment ℝ (v i) (v (finRotate n i))) ≠ frontier squareSet) :
    ∃ P : Polygon n, ∀ i j, i≠j → (∀ t, i ∈ P.stack t → j ∈ P.stack t) →
      ∀ t, i ∈ P.stack t → P.height (P.sampleRay t) j < P.height (P.sampleRay t) i := by
  obtain ⟨w,O,r,hw,hr,hO,hgen⟩ := rays_of_nonframe hn v hinj hv hunit hnf
  let P : Polygon n := {
    order_ge := hn, rays := r, general := hgen, angles := fun i => (hO i).2,
    simple := by rw [hr]; exact polarMap_preserves_simple v hw O hsimple }
  refine ⟨P,?_⟩
  intro i j hij hsub t hi
  have he (k : Fin n) : dist (v (P.first k)) (v (P.last k))=1 := by
    obtain ⟨a,b⟩|⟨a,b⟩ := P.ends k <;> rw [a,b]
    · exact hunit k
    · rw [dist_comm]; exact hunit k
  have hd : ¬((v (P.first i)=v (P.first j) ∧ v (P.last i)=v (P.last j)) ∨
      (v (P.first i)=v (P.last j) ∧ v (P.last i)=v (P.first j))) := by
    have hn' := distinct_cycle_edges hn v hinj hij
    obtain ⟨e,f⟩|⟨e,f⟩ := P.ends i <;> obtain ⟨g,h⟩|⟨g,h⟩ := P.ends j <;>
      rw [e,f,g,h] <;> tauto
  have hsub' : P.sectors i ⊆ P.sectors j :=
    fun k hk => P.mem_stack.mp (hsub k (P.mem_stack.mpr hk))
  exact sample_order_of_arc_subset P.rays v hw hr (hO _).1 (hO _).1 (he j) (he i) hd
    (P.opens_disjoint hij.symm) (P.oriented j) (P.oriented i) hsub' (P.mem_stack.mp hi)

end UnitPolygonPolar

namespace UnitPolygonChambers.Polygon

open UnitPolygonVisibility
variable {n : ℕ} (P : Polygon n) (nest : P.Nested)

theorem calibrated_mask (e : Fin n) :
    (P.table nest).mask e = P.sectors e := by
  ext t
  change (t ∈ Finset.univ.filter (fun t => e ∈ P.stack t)) ↔ _
  simp [P.mem_stack]

/-- Every Euclidean and visibility hypothesis has been discharged.
This use of the topological residue is independent of n. -/
theorem odd_of_fold_residue (anchor : P.Sector)
    (folds : (P.table nest).raw.foldCount anchor true % 4 =
      ((P.table nest).raw.foldCount anchor false +
        (if (P.table nest).raw.inside anchor then 0 else 2)) % 4) : Odd n := by
  letI : NeZero n := ⟨by have := P.order_ge; omega⟩
  have hh := (P.table nest).odd_card_of_calibrated P.rays.index anchor
    (fun _ => rfl) (fun _ => rfl) P.dummy
    (fun e => by rw [P.calibrated_mask nest]; exact P.widths e) folds
  simpa using hh

end UnitPolygonChambers.Polygon

namespace UnitPolygonVisibility.TraceData

open PolarFolds UnitPolygonFragments UnitPolygonGrid.Sectors

variable {n N : ℕ} [NeZero n] [NeZero N]
    {S : RawSweep (Fin n) (Fin n) (Fin N)} (B : TraceData S)

/-- The labelled chambers exhaust a single polygon cycle. If the pole is
inside, their complement is exactly the extra cycle following the pole. -/
theorem fold_residue (start stop : Fin n → Fin N)
    (distinct : ∀ e, start e ≠ stop e)
    (cover : ∀ t e, e ∈ S.stack t ↔ t ∈ arc (start e) (stop e))
    (incoming outgoing : Fin n ≃ Fin n) (inc : S.Incident incoming outgoing)
    (separate : ∀ v, incoming v ≠ outgoing v)
    (cycle : ∀ e, outgoing (incoming.symm e) = finRotate n e) :
    S.foldCount B.anchor true % 4 =
      (S.foldCount B.anchor false + (if S.inside B.anchor then 0 else 2)) % 4 := by
  let inside := S.inside B.anchor
  let poly := onPolygon B.rows (finRotate N) B.width inside
  have pos := S.bandRows_positive_inside B.ev B.anchor B.right_at
  have bottom := S.bandRows_through_bottom B.ev B.anchor
  have linked : ∀ d f, poly d → poly f → B.boundary.SameCycle d f := by
    intro d f hd hf
    obtain ⟨x,rfl⟩ := S.labelPoint_covers B.ev B.anchor B.left_at B.right_at B.dummy cover d hd
    obtain ⟨y,rfl⟩ := S.labelPoint_covers B.ev B.anchor B.left_at B.right_at B.dummy cover f hf
    exact B.polygon_fragments start stop distinct cover incoming outgoing inc separate cycle x y
  rw [← S.bandRows_leaf B.ev B.anchor,← S.bandRows_triple B.ev B.anchor]
  exact raw_trace_of_polygon_links (NeZero.pos N) B.rows B.width inside pos bottom
    (S.band_polygon_present B.ev B.anchor B.left_at B.right_at B.dummy) linked

end UnitPolygonVisibility.TraceData

namespace UnitPolygonChambers.Polygon

open UnitPolygonVisibility UnitPolygonGrid.Sectors

theorem odd_of_nested {n : ℕ} (P : Polygon n) (nest : P.Nested) : Odd n := by
  letI : NeZero n := ⟨by have := P.order_ge; omega⟩
  let D := P.table nest
  let B : TraceData D.raw := {
    ev := P.family.event
    anchor := 0
    left_at := fun _ => rfl
    right_at := fun _ => rfl
    dummy := P.dummy }
  apply P.odd_of_fold_residue nest B.anchor
  exact B.fold_residue P.family.start P.family.stop P.family.distinct_ends
    (fun _ _ => P.mem_stack) D.incoming D.outgoing D.incident D.distinct_incident
    (fun _ => rfl)

end UnitPolygonChambers.Polygon

theorem oma_root_main_mo_481323 : type_of% @OMA.S_mo_481323.main := by
  intro n hn v hinj hv hunit hsimple houtline
  obtain ⟨P,nest⟩ :=
    UnitPolygonPolar.normalized_polygon_of_nonframe hn v hinj hv hunit hsimple houtline
  exact P.odd_of_nested nest

/-- `H1` (some unordered quadrant pair occurs an odd number of times) is the forward direction of the reduction's own public
`cyclic_quadrant_pairs` iff (`Odd n ↔ H1-part ∧ H2-part`), fed with the accepted root's `Odd n`. The reduction's
`main` uses the same lemma backwards (`.mpr`) with the same `corner` colouring and `quadrant_separation`. -/
theorem OMA.solution : OMA.R_mo_481323_R1.H1 := by
  intro n hn v hinj hsq hlen hsimple hframe
  have hodd := oma_root_main_mo_481323 n hn v hinj hsq hlen hsimple hframe
  intro corner m
  have hneq (i : Fin n) : corner (v i) ≠ corner (v (finRotate n i)) :=
    OMA.R_mo_481323_R1.quadrant_separation _ _ (hsq i) (hsq _) (hlen i)
  exact ((OMA.R_mo_481323_R1.cyclic_quadrant_pairs (fun i => corner (v i)) hneq).mp hodd).1
