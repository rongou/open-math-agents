import OMAReductions.R_oeis_a227036_R1
import Mathlib

/-!
Each fold replaces a grid edge by two perpendicular edges after scaling
the old vertices by a 45-degree rotation and a factor of √2. Every
fine edge has a unique parent. Pulling back translates of the square
boundary gives a closed system of twenty finite edge patterns.
-/

namespace DragonSquareCount

open OMA.S_oeis_a227036 Finset

abbrev Point := ℤ × ℤ

def add (p q : Point) : Point := (p.1 + q.1, p.2 + q.2)
def shift (p : Point) : GridEdge → GridEdge
  | .horiz x y => .horiz (p.1 + x) (p.2 + y)
  | .vert x y => .vert (p.1 + x) (p.2 + y)

theorem shift_add (p q : Point) (e : GridEdge) :
    shift p (shift q e) = shift (add p q) e := by
  cases e <;> simp [shift, add, add_assoc]

theorem shift_anchor_injective (e : GridEdge) : Function.Injective (fun p => shift p e) := by
  intro p q h
  cases p
  cases q
  cases e <;> simp_all [shift]

def tile (a : Point) : Point := (2 * a.1, 2 * a.2)
def anchor (a : Point) : Point := (a.1 + a.2, a.2 - a.1)
def scale (p : Point) : Point := (p.1 - p.2, p.1 + p.2)

theorem anchor_injective : Function.Injective anchor := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp [anchor] at h ⊢
  omega

theorem anchor_add (a b : Point) : anchor (add a b) = add (anchor a) (anchor b) := by
  ext <;> simp [anchor, add] <;> omega

theorem scale_add (a b : Point) : scale (add a b) = add (scale a) (scale b) := by
  ext <;> simp [scale, add] <;> omega

theorem scale_anchor (a : Point) : scale (anchor a) = tile a := by
  ext <;> simp [scale, anchor, tile] <;> omega

def phase (p : Point) : Bool := ((p.1 + p.2) % 2 == 0)

/-- The parent of an edge is determined by the two coordinate residues
of its lower or left endpoint, up to translation by an even-sum vector. -/
def parent : GridEdge → GridEdge
  | .horiz x y =>
    let a := x / 2
    let b := y / 2
    shift (anchor (a, b)) (if x % 2 = 0 then
      if y % 2 = 0 then .horiz 0 0 else .vert 1 0
      else if y % 2 = 0 then .horiz 0 (-1) else .vert 1 (-1))
  | .vert x y =>
    let a := x / 2
    let b := y / 2
    shift (anchor (a, b)) (if x % 2 = 0 then
      if y % 2 = 0 then .vert 0 0 else .vert 1 0
      else if y % 2 = 0 then .horiz 0 0 else .horiz 1 0)

theorem parent_shift (a : Point) (e : GridEdge) :
    parent (shift (tile a) e) = shift (anchor a) (parent e) := by
  cases a with
  | mk a b =>
    cases e with
    | horiz x y | vert x y =>
      have hx : (2 * a + x) / 2 = a + x / 2 := by omega
      have hy : (2 * b + y) / 2 = b + y / 2 := by omega
      have rx : (2 * a + x) % 2 = x % 2 := by omega
      have ry : (2 * b + y) % 2 = y % 2 := by omega
      simp only [shift, tile, parent, hx, hy, rx, ry]
      split_ifs <;> simp [anchor] <;> omega

def vec (k : Fin 4) : Point := ![(1, 0), (0, 1), (-1, 0), (0, -1)] k

def turn (t : Bool) (k : Fin 4) : Fin 4 := if t then k + 1 else k - 1

theorem vec_turn (t : Bool) (k : Fin 4) :
    (if t then (-(vec k).2, (vec k).1) else ((vec k).2, -(vec k).1)) =
      vec (turn t k) := by
  cases t <;> fin_cases k <;> rfl

theorem phase_step (p : Point) (k : Fin 4) :
    phase (add p (vec k)) = !(phase p) := by
  apply Bool.eq_iff_iff.mpr
  fin_cases k <;> simp [phase, add, vec] <;> omega

def start (p : Point) (k : Fin 4) : Fin 4 := if phase p then k else k + 1

theorem phase_rep (p a : Point) :
    phase (add (anchor a) p) = phase p := by
  unfold phase add anchor
  congr 1
  omega

theorem anchor_phase_rep (p : Point) :
    ∃ a : Point, p = add (anchor a) (if phase p then (0, 0) else (1, 0)) := by
  obtain ⟨x, y⟩ := p
  by_cases h : (x + y) % 2 = 0
  · refine ⟨((x-y)/2, (x+y)/2), ?_⟩
    simp [phase, h, add, anchor]
    omega
  · refine ⟨((x-1-y)/2, (x-1+y)/2), ?_⟩
    simp [phase, h, add, anchor]
    omega

theorem step_shift (p q d : Point) :
    stepEdge (add p q) d = shift p (stepEdge q d) := by
  unfold stepEdge add
  split_ifs <;> simp [shift] <;> omega

def piece (p : Point) (k : Fin 4) : List GridEdge :=
  let d := start p k
  [stepEdge (scale p) (vec d),
   stepEdge (add (scale p) (vec d)) (vec (turn (phase p) d))]

theorem piece_shift (p a : Point) (k : Fin 4) :
    piece (add (anchor a) p) k = (piece p k).map (shift (tile a)) := by
  have hh (q : Point) :
      add (add (tile a) (scale p)) q = add (tile a) (add (scale p) q) := by
    ext <;> simp [add, add_assoc]
  simp [piece, start, phase_rep, scale_add, scale_anchor, hh, step_shift]

theorem fine_endpoint (p : Point) (k : Fin 4) :
    add (add (scale p) (vec (start p k))) (vec (turn (phase p) (start p k))) =
      scale (add p (vec k)) := by
  fin_cases k <;> cases h : phase p <;>
    simp [start, h, turn, scale, add, vec] <;> omega

theorem fine_direction (p : Point) (k : Fin 4) (t : Bool) :
    turn t (turn (phase p) (start p k)) = start (add p (vec k)) (turn t k) := by
  cases h : phase p <;> cases t <;> fin_cases k <;>
    simp [start, phase_step, h, turn] <;> decide

theorem mem_piece_rep (f : GridEdge) (k : Fin 4) (b : Bool) :
    let p : Point := if b then (1, 0) else (0, 0)
    f ∈ piece p k ↔ parent f = stepEdge p (vec k) := by
  cases f with
  | horiz x y | vert x y =>
    have rx : x % 2 = 0 ∨ x % 2 = 1 := by omega
    have ry : y % 2 = 0 ∨ y % 2 = 1 := by omega
    rcases rx with hx | hx <;> rcases ry with hy | hy <;>
      cases b <;> fin_cases k <;>
      simp [piece, start, phase, scale, add, vec, turn, stepEdge, parent, shift, anchor, hx, hy] <;>
      omega

theorem mem_piece (f : GridEdge) (p : Point) (k : Fin 4) :
    f ∈ piece p k ↔ parent f = stepEdge p (vec k) := by
  obtain ⟨a, ha⟩ := anchor_phase_rep p
  generalize hb : phase p = b at ha
  have hs : f = shift (tile a) (shift (-2 * a.1, -2 * a.2) f) := by
    rw [shift_add]
    cases f <;> simp [shift, tile, add]
  conv_lhs => rw [ha, piece_shift, hs]
  conv_rhs => rw [ha, step_shift, hs, parent_shift]
  have hinj (q : Point) : Function.Injective (shift q) := by
    intro e e' he
    cases e <;> cases e' <;> simp_all [shift]
  simp only [List.mem_map, (hinj _).eq_iff, exists_eq_right]
  cases b
  · exact mem_piece_rep _ _ true
  · exact mem_piece_rep _ _ false

def inflate (b : Bool) : List Bool → List Bool
  | [] => [b]
  | t :: ts => b :: t :: inflate (!b) ts

theorem refine_trace (p : Point) (k : Fin 4) (ts : List Bool) (f : GridEdge) :
    f ∈ traceEdges (scale p) (vec (start p k)) (inflate (phase p) ts) ↔
      parent f ∈ traceEdges p (vec k) ts := by
  induction ts generalizing p k with
  | nil =>
    simpa [inflate, traceEdges, vec_turn, piece, add] using mem_piece f p k
  | cons t ts ih =>
    have h := ih (add p (vec k)) (turn t k)
    rw [phase_step, ← fine_endpoint, ← fine_direction] at h
    have hm := mem_piece f p k
    simp only [inflate, traceEdges, List.mem_cons, vec_turn]
    change
      (f = stepEdge (scale p) (vec (start p k)) ∨
        f = stepEdge (add (scale p) (vec (start p k))) (vec (turn (phase p) (start p k))) ∨
          f ∈ traceEdges
            (add (add (scale p) (vec (start p k))) (vec (turn (phase p) (start p k))))
            (vec (turn t (turn (phase p) (start p k)))) (inflate (!phase p) ts)) ↔
      (parent f = stepEdge p (vec k) ∨ parent f ∈ traceEdges (add p (vec k)) (vec (turn t k)) ts)
    rw [h, ← or_assoc, ← hm]
    simp [piece]

def mirror (ts : List Bool) : List Bool := ts.reverse.map (! ·)

def lastPhase (b : Bool) (ts : List Bool) : Bool :=
  if ts.length % 2 = 0 then b else !b

theorem lastPhase_cons (b t : Bool) (ts : List Bool) :
    lastPhase b (t :: ts) = lastPhase (!b) ts := by
  simp only [lastPhase, List.length_cons]
  split_ifs <;> simp_all <;> omega

theorem inflate_append (a t : Bool) (xs ys : List Bool) :
    inflate a (xs ++ t :: ys) = inflate a xs ++ t :: inflate (!(lastPhase a xs)) ys := by
  induction xs generalizing a with
  | nil => simp [inflate, lastPhase]
  | cons x xs ih => simp [inflate, ih, lastPhase_cons]

theorem mirror_inflate (b : Bool) (ts : List Bool) :
    mirror (inflate b ts) = inflate (!(lastPhase b ts)) (mirror ts) := by
  induction ts generalizing b with
  | nil => simp [inflate, lastPhase, mirror]
  | cons t ts ih =>
    have h : lastPhase (!(lastPhase (!b) ts)) (mirror ts) = b := by
      simp only [lastPhase, mirror, List.length_map, List.length_reverse]
      split_ifs <;> cases b <;> decide
    calc
      _ = mirror (inflate (!b) ts) ++ [!t, !b] := by
        simp [inflate, mirror, List.reverse_cons, List.map_append, List.append_assoc]
      _ = _ := by
        rw [ih, lastPhase_cons]
        have hr : mirror (t :: ts) = mirror ts ++ [!t] := by
          simp [mirror, List.reverse_cons, List.map_append]
        rw [hr, inflate_append, h]
        rfl

theorem dragon_eq (n : ℕ) :
    dragonTurns (n + 1) = dragonTurns n ++ true :: mirror (dragonTurns n) := by
  rw [dragonTurns]
  simp [mirror, List.append_assoc]

theorem inflate_dragon (n : ℕ) : inflate true (dragonTurns n) = dragonTurns (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [dragon_eq (n + 1)]
    conv_lhs => rw [dragon_eq n]
    cases n with
    | zero => rfl
    | succ n =>
      have hh : lastPhase true (dragonTurns (n + 1)) = false := by
        simp only [lastPhase, dragonTurns, List.length_append, List.length_cons,
          List.length_nil, List.length_map, List.length_reverse]
        split_ifs <;> first | rfl | omega
      rw [inflate_append, hh]
      have hm := mirror_inflate true (dragonTurns (n + 1))
      rw [hh] at hm
      change mirror (inflate true (dragonTurns (n + 1))) =
        inflate true (mirror (dragonTurns (n + 1))) at hm
      change inflate true (dragonTurns (n + 1)) ++ true :: inflate true (mirror (dragonTurns (n + 1))) = _
      rw [← hm, ih]

theorem mem_dragon_succ (n : ℕ) (f : GridEdge) :
    f ∈ dragonEdges (n + 1) ↔ parent f ∈ dragonEdges n := by
  simpa only [dragonEdges, List.mem_toFinset, show phase (0, 0) = true from rfl,
    inflate_dragon, show scale (0, 0) = (0, 0) from rfl,
    show start (0, 0) 0 = 0 from rfl, show vec 0 = (1, 0) from rfl]
    using refine_trace (0, 0) 0 (dragonTurns n) f

/-- Translates of a finite edge pattern, with translations restricted to
vertices of even coordinate sum. -/
def Occurs (E P : Finset GridEdge) (a : Point) : Prop :=
  ∀ e ∈ P, shift (anchor a) e ∈ E

noncomputable def count (E P : Finset GridEdge) : ℕ := Nat.card {a // Occurs E P a}

theorem finite_occurs (E P : Finset GridEdge) (hP : P.Nonempty) :
    Finite {a // Occurs E P a} := by
  obtain ⟨e, he⟩ := hP
  apply Finite.of_injective (fun a : {a // Occurs E P a} =>
    (⟨shift (anchor a.1) e, a.2 e he⟩ : ↥E))
  intro a b h
  apply Subtype.ext
  exact anchor_injective (shift_anchor_injective e (congrArg Subtype.val h))

noncomputable def pointSplit : Point ⊕ Point ≃ Point :=
  Equiv.ofBijective (Sum.elim anchor (fun a => add (anchor a) (1, 0))) (by
    constructor
    · intro a b h
      cases a with
      | inl a =>
        cases b with
        | inl b => exact congrArg Sum.inl (anchor_injective h)
        | inr b => simp [anchor, add] at h; omega
      | inr a =>
        cases b with
        | inl b => simp [anchor, add] at h; omega
        | inr b =>
          apply congrArg Sum.inr
          apply anchor_injective
          simpa [Prod.ext_iff, add] using h
    · intro p
      obtain ⟨a, ha⟩ := anchor_phase_rep p
      cases h : phase p <;> rw [h] at ha
      · exact ⟨Sum.inr a, ha.symm⟩
      · refine ⟨Sum.inl a, ?_⟩
        simpa [add] using ha.symm)

noncomputable def tileSplit : Point ⊕ Point ≃ Point :=
  (Equiv.sumCongr (Equiv.prodComm ℤ ℤ) (Equiv.prodComm ℤ ℤ)).trans
    (pointSplit.trans (Equiv.prodComm ℤ ℤ))

def residue (b : Bool) : Point := if b then (1, 1) else (0, 0)

theorem tileSplit_left (a : Point) :
    anchor (tileSplit (Sum.inl a)) = add (tile a) (residue false) := by
  change anchor (a.1 - a.2, a.2 + a.1) = _
  ext <;> simp [anchor, tile, residue, add] <;> omega

theorem tileSplit_right (a : Point) :
    anchor (tileSplit (Sum.inr a)) = add (tile a) (residue true) := by
  change anchor (a.1 - a.2 + 0, a.2 + a.1 + 1) = _
  ext <;> simp [anchor, tile, residue, add] <;> omega

theorem card_split (e : Point ⊕ Point ≃ Point)
    (Q : Point → Prop) (L R : Point → Prop)
    (hL : ∀ a, L a ↔ Q (e (Sum.inl a)))
    (hR : ∀ a, R a ↔ Q (e (Sum.inr a)))
    [Finite {a // L a}] [Finite {a // R a}] :
    Nat.card {a // Q a} = Nat.card {a // L a} + Nat.card {a // R a} := by
  let f : {a // L a} ⊕ {a // R a} → Point ⊕ Point :=
    Sum.map Subtype.val Subtype.val
  let g (s : {a // L a} ⊕ {a // R a}) : {a // Q a} := ⟨e (f s), by
    cases s with
    | inl a => exact (hL a.1).mp a.2
    | inr a => exact (hR a.1).mp a.2⟩
  have hg : Function.Bijective g := by
    constructor
    · intro a b hab
      have hh := e.injective (congrArg Subtype.val hab)
      cases a <;> cases b
      · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj hh))
      · simp [f] at hh
      · simp [f] at hh
      · exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj hh))
    · rintro ⟨a, ha⟩
      obtain ⟨s, hs⟩ := e.surjective a
      cases s with
      | inl x =>
        exact ⟨Sum.inl ⟨x, (hL x).mpr (hs ▸ ha)⟩, Subtype.ext hs⟩
      | inr x =>
        exact ⟨Sum.inr ⟨x, (hR x).mpr (hs ▸ ha)⟩, Subtype.ext hs⟩
  rw [← Nat.card_sum]
  exact (Nat.card_congr (Equiv.ofBijective g hg)).symm

def pullback (P : Finset GridEdge) (b : Bool) : Finset GridEdge :=
  P.image (fun e => parent (shift (residue b) e))

theorem occurs_pullback (n : ℕ) (P : Finset GridEdge) (a : Point) (b : Bool) (x : Point)
    (h : anchor x = add (tile a) (residue b)) :
    Occurs (dragonEdges (n + 1)) P x ↔ Occurs (dragonEdges n) (pullback P b) a := by
  simp only [Occurs, pullback, h, ← shift_add, mem_dragon_succ, parent_shift,
    Finset.forall_mem_image]

theorem count_pullback (n : ℕ) (P : Finset GridEdge) (hP : P.Nonempty) :
    count (dragonEdges (n + 1)) P =
      count (dragonEdges n) (pullback P false) + count (dragonEdges n) (pullback P true) := by
  have : Finite {a // Occurs (dragonEdges n) (pullback P false) a} :=
    finite_occurs _ _ (hP.image _)
  have : Finite {a // Occurs (dragonEdges n) (pullback P true) a} :=
    finite_occurs _ _ (hP.image _)
  exact card_split tileSplit _ _ _
    (fun a => (occurs_pullback n P a false _ (tileSplit_left a)).symm)
    (fun a => (occurs_pullback n P a true _ (tileSplit_right a)).symm)

def translateIndex (off : Point) : Point ≃ Point where
  toFun a := add a off
  invFun a := add a (-off.1, -off.2)
  left_inv a := by ext <;> simp [add]
  right_inv a := by ext <;> simp [add]

theorem count_translate (E P : Finset GridEdge) (off : Point) :
    count E (P.image (shift (anchor off))) = count E P := by
  apply Nat.card_congr (Equiv.subtypeEquiv (translateIndex off) _)
  intro a
  simp only [Occurs, Finset.forall_mem_image, shift_add, translateIndex,
    Equiv.coe_fn_mk, anchor_add]

/-- The two square boundaries and the edge patterns obtained by repeatedly
taking their parents and translating by vectors of even coordinate sum. -/
def pattern (i : Fin 20) : Finset GridEdge :=
  ![
    {.horiz 0 0, .horiz 0 1, .vert 0 0, .vert 1 0},
    {.horiz 1 0, .horiz 1 1, .vert 1 0, .vert 2 0},
    {.horiz 0 0, .vert 0 0, .vert 1 0},
    {.horiz 1 0, .vert 1 (-1), .vert 2 (-1)},
    {.horiz 1 0, .horiz 1 1, .vert 2 0},
    {.horiz 1 0, .horiz 1 1, .vert 1 0},
    {.horiz 0 0, .vert 0 0},
    {.horiz 1 0, .vert 2 (-1)},
    {.horiz 1 0, .vert 2 0},
    {.horiz 0 0, .vert 0 (-1)},
    {.horiz 1 0, .vert 1 (-1)},
    {.horiz 0 0, .vert 1 0},
    {.horiz 1 0, .vert 1 0},
    {.horiz 0 0, .vert 1 (-1)},
    {.horiz 1 0},
    {.vert 0 0, .vert 1 0},
    {.horiz 0 0},
    {.horiz 1 0, .horiz 1 1},
    {.vert 1 0},
    {.vert 0 0}] i

/-- For each pattern, the parent pattern and translation in each of the
two residue classes of anchors. -/
def transitions (i : Fin 20) : (Fin 20 × Point) × (Fin 20 × Point) :=
  ![
    ((2, (0, 0)), (3, (0, 0))),
    ((4, (0, -1)), (5, (1, 0))),
    ((6, (0, 0)), (3, (0, 0))),
    ((7, (0, -1)), (2, (1, 0))),
    ((8, (0, -1)), (5, (1, 0))),
    ((4, (0, -1)), (9, (1, 1))),
    ((6, (0, 0)), (10, (0, 0))),
    ((7, (0, -1)), (11, (1, 0))),
    ((8, (0, -1)), (12, (1, 0))),
    ((9, (0, 0)), (13, (0, 0))),
    ((14, (0, -1)), (15, (1, 0))),
    ((16, (0, 0)), (15, (1, 0))),
    ((17, (0, -1)), (18, (1, 0))),
    ((17, (0, -1)), (19, (1, 0))),
    ((14, (0, -1)), (18, (1, 0))),
    ((6, (0, 0)), (7, (0, 0))),
    ((16, (0, 0)), (19, (1, 0))),
    ((8, (0, -1)), (9, (1, 1))),
    ((16, (0, 0)), (18, (1, 0))),
    ((19, (0, 0)), (14, (0, 0)))] i

theorem pattern_nonempty : ∀ i, (pattern i).Nonempty := by
  intro i
  fin_cases i <;> simp [pattern]

set_option maxHeartbeats 1000000 in
theorem pullback_table : ∀ (i : Fin 20) (b : Bool),
    pullback (pattern i) b =
      let t := if b then (transitions i).2 else (transitions i).1
      (pattern t.1).image (shift (anchor t.2)) := by
  decide +kernel

noncomputable def counts (n : ℕ) (i : Fin 20) : ℤ :=
  count (dragonEdges n) (pattern i)

def advance (v : Fin 20 → ℤ) (i : Fin 20) : ℤ :=
  v (transitions i).1.1 + v (transitions i).2.1

theorem counts_succ (n : ℕ) : counts (n + 1) = advance (counts n) := by
  funext i
  unfold counts advance
  have hl := pullback_table i false
  have hr := pullback_table i true
  simp at hl hr
  rw [count_pullback n (pattern i) (pattern_nonempty i), hl, hr,
    count_translate, count_translate, Nat.cast_add]

def squareBoundary (s : Point) (i : Fin 4) : GridEdge :=
  ![.horiz s.1 s.2, .horiz s.1 (s.2 + 1),
    .vert s.1 s.2, .vert (s.1 + 1) s.2] i

def squareSet (n : ℕ) : Finset Point :=
  ((dragonEdges n).image side1).filter fun s =>
    ∀ i : Fin 4, squareBoundary s i ∈ dragonEdges n

theorem mem_squareSet (n : ℕ) (s : Point) :
    s ∈ squareSet n ↔ ∀ i : Fin 4, squareBoundary s i ∈ dragonEdges n := by
  rw [squareSet, mem_filter]
  constructor
  · exact And.right
  · intro h
    exact ⟨mem_image.mpr ⟨squareBoundary s 0, h 0, rfl⟩, h⟩

theorem shift_squareBoundary (p s : Point) (i : Fin 4) :
    shift p (squareBoundary s i) = squareBoundary (add p s) i := by
  fin_cases i <;> simp [squareBoundary, shift, add, add_assoc]

theorem square_split (n : ℕ) :
    (squareSet n).card =
      count (dragonEdges n) (pattern 0) + count (dragonEdges n) (pattern 1) := by
  have : Finite {a // Occurs (dragonEdges n) (pattern 0) a} :=
    finite_occurs _ _ (pattern_nonempty 0)
  have : Finite {a // Occurs (dragonEdges n) (pattern 1) a} :=
    finite_occurs _ _ (pattern_nonempty 1)
  have h₀ : pattern 0 = univ.image (squareBoundary (0, 0)) := by decide +kernel
  have h₁ : pattern 1 = univ.image (squareBoundary (1, 0)) := by decide +kernel
  have h := card_split pointSplit (· ∈ squareSet n)
    (Occurs (dragonEdges n) (pattern 0)) (Occurs (dragonEdges n) (pattern 1))
    (by
      intro a
      change Occurs (dragonEdges n) (pattern 0) a ↔ anchor a ∈ squareSet n
      simp [h₀, mem_squareSet, Occurs, shift_squareBoundary, add])
    (by
      intro a
      change Occurs (dragonEdges n) (pattern 1) a ↔ add (anchor a) (1, 0) ∈ squareSet n
      simp [h₁, mem_squareSet, Occurs, shift_squareBoundary])
  rw [show Nat.card ↥(squareSet n) = (squareSet n).card by simp] at h
  exact h

def readSquares (v : Fin 20 → ℤ) : ℤ := v 0 + v 1

theorem read_counts (n : ℕ) : readSquares (counts n) = (squareSet n).card := by
  rw [square_split, Nat.cast_add]
  rfl

theorem counts_add (n k : ℕ) : counts (n + k) = (advance^[k]) (counts n) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.add_succ, counts_succ (n + k), ih, Function.iterate_succ_apply']

set_option maxHeartbeats 1000000 in
/-- The transition table gives an annihilating polynomial for the square count. -/
theorem advance_identity (v : Fin 20 → ℤ) :
    readSquares ((advance^[6]) v) - 4 * readSquares ((advance^[5]) v) +
      5 * readSquares ((advance^[4]) v) - 4 * readSquares ((advance^[3]) v) +
      6 * readSquares ((advance^[2]) v) - 4 * readSquares (advance v) = 0 := by
  simp [Function.iterate_succ_apply', advance, readSquares, transitions]
  ring

noncomputable def defect (n : ℕ) : ℤ :=
  readSquares (counts (n + 3)) - readSquares (counts (n + 2)) - 2 * readSquares (counts n)

theorem defect_zero : defect 0 = 0 := by
  simp only [defect, read_counts]
  decide +kernel

theorem defect_one : defect 1 = 1 := by
  simp only [defect, read_counts]
  decide +kernel

theorem defect_step (n : ℕ) : defect (n + 2) - 3 * defect (n + 1) + 2 * defect n = 0 := by
  cases n with
  | zero =>
    simp only [defect, read_counts]
    decide +kernel
  | succ n =>
    have h := advance_identity (counts n)
    rw [← counts_add n 6, ← counts_add n 5, ← counts_add n 4,
      ← counts_add n 3, ← counts_add n 2, ← counts_succ n] at h
    unfold defect
    change
      (readSquares (counts (n + 6)) - readSquares (counts (n + 5)) -
        2 * readSquares (counts (n + 3))) -
      3 * (readSquares (counts (n + 5)) - readSquares (counts (n + 4)) -
        2 * readSquares (counts (n + 2))) +
      2 * (readSquares (counts (n + 4)) - readSquares (counts (n + 3)) -
        2 * readSquares (counts (n + 1))) = 0
    linear_combination h

theorem defect_diff (n : ℕ) : defect (n + 1) - defect n = 2 ^ n := by
  induction n with
  | zero => simp [defect_zero, defect_one]
  | succ n ih =>
    have hs := defect_step n
    change defect (n + 2) - defect (n + 1) = (2 : ℤ) ^ (n + 1)
    rw [pow_succ]
    linarith

theorem defect_eq (n : ℕ) : defect n = 2 ^ n - 1 := by
  induction n with
  | zero => simp [defect_zero]
  | succ n ih =>
    have hd := defect_diff n
    change defect (n + 1) = (2 : ℤ) ^ (n + 1) - 1
    rw [pow_succ]
    linarith

end DragonSquareCount

open DragonSquareCount in
theorem OMA.solution : OMA.R_oeis_a227036_R1.H3 := by
  intro n
  change ((squareSet (n + 3)).card : ℤ) =
    (squareSet (n + 2)).card + 2 * (squareSet n).card + 2 ^ n - 1
  have h := defect_eq n
  simp only [defect, read_counts] at h
  linarith
