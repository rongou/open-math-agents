import OMAReductions.R_oeis_a227036_R1
import Mathlib

/-!
The map `(x, y) ↦ (x - y, x + y)` sends each coarse edge to the diagonal
of a fine unit square. Each coarse dragon edge is replaced by two adjacent
sides of that square. The missing sides of a coarse square give connected
fine squares, which lets dual paths to the exterior lift through the refinement.
-/

namespace OMA.DragonH1

open S_oeis_a227036

private abbrev Pt := ℤ × ℤ

/-- Each old segment is split into two segments, with alternating turns at their joint. -/
private def weave (b : Bool) : List Bool → List Bool
  | [] => [b]
  | t :: ts => b :: t :: weave (!b) ts

private def next (b : Bool) (ts : List Bool) : Bool :=
  if ts.length % 2 = 0 then !b else b

private theorem next_cons (b t : Bool) (ts : List Bool) :
    next b (t :: ts) = next (!b) ts := by
  unfold next
  simp only [List.length_cons]
  cases b <;> (split <;> split <;> simp_all <;> omega)

private theorem weave_append (b t : Bool) (xs ys : List Bool) :
    weave b (xs ++ t :: ys) = weave b xs ++ t :: weave (next b xs) ys := by
  induction xs generalizing b with
  | nil => rfl
  | cons a xs ih => simp [weave, ih, next_cons]

private theorem next_reverse (b : Bool) (xs : List Bool) :
    next (next (!b) xs) (xs.reverse.map (! ·)) = !b := by
  simp only [next, List.length_map, List.length_reverse]
  split <;> simp_all

private theorem weave_reverse (b : Bool) (xs : List Bool) :
    (weave b xs).reverse.map (! ·) = weave (next b xs) (xs.reverse.map (! ·)) := by
  induction xs generalizing b with
  | nil => rfl
  | cons t xs ih =>
    simp only [weave, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      next_cons, weave_append, next_reverse, ih, List.append_assoc]
    rfl

private theorem dragon_refine (n : ℕ) :
    dragonTurns (n + 1) = weave true (dragonTurns n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change dragonTurns (n + 1) ++ [true] ++ (dragonTurns (n + 1)).reverse.map (! ·) = _
    have h : dragonTurns (n + 1) =
        dragonTurns n ++ true :: (dragonTurns n).reverse.map (! ·) := by
      simp [dragonTurns, List.append_assoc]
    conv_rhs => rw [h, weave_append]
    rw [ih, weave_reverse]
    simp [List.append_assoc]

private def phi (p : Pt) : Pt := (p.1 - p.2, p.1 + p.2)

private def evenPt (p : Pt) : Bool := decide ((p.1 + p.2) % 2 = 0)

private def left (d : Pt) : Pt := (-d.2, d.1)

private def advance (p d : Pt) : Pt := (p.1 + d.1, p.2 + d.2)

private def turn (t : Bool) (d : Pt) : Pt := if t then left d else (d.2, -d.1)

private def fineDir (b : Bool) (d : Pt) : Pt := if b then d else left d

private def unit (d : Pt) : Prop :=
  d = (1, 0) ∨ d = (0, 1) ∨ d = (-1, 0) ∨ d = (0, -1)

private theorem unit_turn (d : Pt) (hd : unit d) (t : Bool) : unit (turn t d) := by
  rcases hd with rfl | rfl | rfl | rfl <;> cases t <;> norm_num [unit, turn, left]

private theorem fine_turn (b t : Bool) (d : Pt) :
    turn t (turn b (fineDir b d)) = fineDir (!b) (turn t d) := by
  rcases d with ⟨a, c⟩
  cases b <;> cases t <;> simp [fineDir, turn, left]

private theorem fine_advance (b : Bool) (p d : Pt) :
    advance (advance (phi p) (fineDir b d)) (turn b (fineDir b d)) =
      phi (advance p d) := by
  rcases p with ⟨x, y⟩
  rcases d with ⟨a, c⟩
  cases b <;> simp [fineDir, turn, left, advance, phi, Prod.mk.injEq] <;> constructor <;> omega

private theorem parity_advance (p d : Pt) (hd : unit d) :
    evenPt (advance p d) = !evenPt p := by
  rcases p with ⟨x, y⟩
  rcases hd with rfl | rfl | rfl | rfl <;>
    simp only [evenPt, advance, ← decide_not] <;>
    apply decide_eq_decide.mpr <;> omega

/-- The fine square whose diagonal is the image of the coarse edge. -/
private def lift : GridEdge → Pt
  | .horiz x y => (x - y, x + y)
  | .vert x y => (x - y - 1, x + y)

private def splitEdge : GridEdge → List GridEdge
  | .horiz x y =>
    let u := x - y
    let v := x + y
    if v % 2 = 0 then [.horiz u v, .vert (u + 1) v]
    else [.vert u v, .horiz u (v + 1)]
  | .vert x y =>
    let u := x - y - 1
    let v := x + y
    if v % 2 = 0 then [.vert (u + 1) v, .horiz u (v + 1)]
    else [.horiz u v, .vert u v]

private theorem split_step (p d : Pt) (hd : unit d) (g : GridEdge) :
    g ∈ splitEdge (stepEdge p d) ↔
      g = stepEdge (phi p) (fineDir (evenPt p) d) ∨
      g = stepEdge (advance (phi p) (fineDir (evenPt p) d))
        (turn (evenPt p) (fineDir (evenPt p) d)) := by
  rcases p with ⟨x, y⟩
  rcases hd with rfl | rfl | rfl | rfl <;>
    by_cases h : (x + y) % 2 = 0 <;>
    have h₁ : ((x - 1) + y) % 2 = 0 ↔ ¬ (x + y) % 2 = 0 := (by omega) <;>
    have h₂ : (x + (y - 1)) % 2 = 0 ↔ ¬ (x + y) % 2 = 0 := (by omega) <;>
    norm_num [evenPt, splitEdge, stepEdge, fineDir, phi, left, advance, turn, h, h₁, h₂] <;>
    ring_nf <;> (first | rfl | exact or_comm)

private theorem trace_refine (p d : Pt) (hd : unit d) (ts : List Bool) (g : GridEdge) :
    g ∈ traceEdges (phi p) (fineDir (evenPt p) d) (weave (evenPt p) ts) ↔
      ∃ e ∈ traceEdges p d ts, g ∈ splitEdge e := by
  induction ts generalizing p d with
  | nil =>
    simpa [weave, traceEdges, turn, left, advance] using split_step p d hd g |>.symm
  | cons t ts ih =>
    simp only [weave, traceEdges, List.mem_cons]
    change g = stepEdge (phi p) (fineDir (evenPt p) d) ∨
      g = stepEdge (advance (phi p) (fineDir (evenPt p) d))
        (turn (evenPt p) (fineDir (evenPt p) d)) ∨ g ∈ traceEdges
      (advance (advance (phi p) (fineDir (evenPt p) d)) (turn (evenPt p) (fineDir (evenPt p) d)))
      (turn t (turn (evenPt p) (fineDir (evenPt p) d))) (weave (!evenPt p) ts) ↔ _
    rw [fine_advance, fine_turn, ← parity_advance p d hd,
      ih (advance p d) (turn t d) (unit_turn d hd t), ← or_assoc]
    rw [← split_step p d hd g]
    aesop

private theorem dragon_split (n : ℕ) (g : GridEdge) :
    g ∈ dragonEdges (n + 1) ↔ ∃ e ∈ dragonEdges n, g ∈ splitEdge e := by
  simp only [dragonEdges, List.mem_toFinset, dragon_refine n]
  exact trace_refine (0, 0) (1, 0) (Or.inl rfl) (dragonTurns n) g

/-- Horizontal and vertical edges of a square, with the upper or right edge indexed by true. -/
private def hEdge (c : Pt) (a : Bool) : GridEdge :=
  .horiz c.1 (c.2 + if a then 1 else 0)

private def vEdge (c : Pt) (b : Bool) : GridEdge :=
  .vert (c.1 + if b then 1 else 0) c.2

private def center (c : Pt) : Pt := (c.1 - c.2, c.1 + c.2 + 1)

/-- The fine edge from the center of the coarse square to one of its corners. -/
private def bridge (c : Pt) (a b : Bool) : GridEdge :=
  let (u, v) := center c
  match a, b with
  | false, false => .vert u (v - 1)
  | false, true => .horiz u v
  | true, false => .horiz (u - 1) v
  | true, true => .vert u v

private def controlling (c : Pt) (a b : Bool) : GridEdge :=
  if evenPt c then vEdge c b else hEdge c a

private theorem bridge_inj {c d : Pt} {a b k l : Bool}
    (h : bridge c a b = bridge d k l) : c = d ∧ a = k ∧ b = l := by
  rcases c with ⟨x, y⟩
  rcases d with ⟨z, w⟩
  cases a <;> cases b <;> cases k <;> cases l <;>
    simp [bridge, center, Prod.mk.injEq] at h ⊢ <;> omega

private theorem center_surj (u v : ℤ) (h : (u + v) % 2 = 1) :
    ∃ c, center c = (u, v) := by
  refine ⟨((u + v - 1) / 2, (v - u - 1) / 2), ?_⟩
  simp only [center, Prod.mk.injEq]
  omega

private theorem bridge_surj (g : GridEdge) : ∃ c a b, g = bridge c a b := by
  cases g with
  | horiz u v =>
    by_cases h : (u + v) % 2 = 1
    · obtain ⟨c, hc⟩ := center_surj u v h
      exact ⟨c, false, true, by simp [bridge, hc]⟩
    · obtain ⟨c, hc⟩ := center_surj (u + 1) v (by omega)
      exact ⟨c, true, false, by simp [bridge, hc]⟩
  | vert u v =>
    by_cases h : (u + v) % 2 = 1
    · obtain ⟨c, hc⟩ := center_surj u v h
      exact ⟨c, true, true, by simp [bridge, hc]⟩
    · obtain ⟨c, hc⟩ := center_surj u (v + 1) (by omega)
      exact ⟨c, false, false, by simp [bridge, hc]⟩

private theorem split_spec (g e : GridEdge) :
    g ∈ splitEdge e ↔ ∃ c a b, g = bridge c a b ∧ e = controlling c a b := by
  constructor
  · intro hm
    cases e with
    | horiz x y =>
      by_cases h : (x + y) % 2 = 0
      · have ho : (x + (y - 1)) % 2 ≠ 0 := by omega
        simp [splitEdge, h] at hm
        rcases hm with rfl | rfl
        · refine ⟨(x, y - 1), true, false, ?_, ?_⟩ <;>
            (simp [bridge, center, controlling, evenPt, hEdge, ho]; try omega)
        · refine ⟨(x, y - 1), true, true, ?_, ?_⟩ <;>
            (simp [bridge, center, controlling, evenPt, hEdge, ho]; try omega)
      · simp [splitEdge, h] at hm
        rcases hm with rfl | rfl
        · exact ⟨(x, y), false, false, by simp [bridge, center],
            by simp [controlling, evenPt, hEdge, h]⟩
        · exact ⟨(x, y), false, true, by simp [bridge, center],
            by simp [controlling, evenPt, hEdge, h]⟩
    | vert x y =>
      by_cases h : (x + y) % 2 = 0
      · simp [splitEdge, h] at hm
        rcases hm with rfl | rfl
        · exact ⟨(x, y), false, false, by simp [bridge, center],
            by simp [controlling, evenPt, vEdge, h]⟩
        · exact ⟨(x, y), true, false, by simp [bridge, center],
            by simp [controlling, evenPt, vEdge, h]⟩
      · have he : (x - 1 + y) % 2 = 0 := by omega
        simp [splitEdge, h] at hm
        rcases hm with rfl | rfl
        · refine ⟨(x - 1, y), false, true, ?_, ?_⟩ <;>
            (simp [bridge, center, controlling, evenPt, vEdge, he]; try omega)
        · refine ⟨(x - 1, y), true, true, ?_, ?_⟩ <;>
            (simp [bridge, center, controlling, evenPt, vEdge, he]; try omega)
  · rintro ⟨⟨x, y⟩, a, b, rfl, rfl⟩
    by_cases h : (x + y) % 2 = 0
    all_goals
      have hv : (x + 1 + y) % 2 = 0 ↔ ¬ (x + y) % 2 = 0 := by omega
      have hh : (x + (y + 1)) % 2 = 0 ↔ ¬ (x + y) % 2 = 0 := by omega
      cases a <;> cases b <;>
        simp [splitEdge, bridge, center, controlling, evenPt, vEdge, hEdge, h, hh, hv] <;>
        omega

private theorem bridge_mem (n : ℕ) (c : Pt) (a b : Bool) :
    bridge c a b ∈ dragonEdges (n + 1) ↔ controlling c a b ∈ dragonEdges n := by
  rw [dragon_split]
  constructor
  · rintro ⟨e, he, hm⟩
    obtain ⟨d, k, l, hh, rfl⟩ := (split_spec _ _).mp hm
    obtain ⟨rfl, rfl, rfl⟩ := bridge_inj hh
    exact he
  · intro h
    exact ⟨_, h, (split_spec _ _).mpr ⟨c, a, b, rfl, rfl⟩⟩

private theorem bridge_sides (c : Pt) (a b : Bool) :
    let g := bridge c a b
    let s := lift (hEdge c a)
    let t := lift (vEdge c b)
    (side1 g = s ∧ side2 g = t) ∨ (side1 g = t ∧ side2 g = s) := by
  rcases c with ⟨x, y⟩
  cases a <;> cases b <;>
    simp [bridge, center, lift, hEdge, vEdge, side1, side2, Prod.mk.injEq] <;> omega

private theorem split_mem (n : ℕ) {e g : GridEdge} (h : g ∈ splitEdge e) :
    g ∈ dragonEdges (n + 1) ↔ e ∈ dragonEdges n := by
  obtain ⟨c, a, b, rfl, rfl⟩ := (split_spec g e).mp h
  exact bridge_mem n c a b

private theorem lift_surj (c : Pt) : ∃ e, lift e = c := by
  rcases c with ⟨u, v⟩
  by_cases h : (u + v) % 2 = 0
  · refine ⟨.horiz ((u + v) / 2) ((v - u) / 2), ?_⟩
    simp only [lift, Prod.mk.injEq]
    omega
  · refine ⟨.vert ((u + v + 1) / 2) ((v - u - 1) / 2), ?_⟩
    simp only [lift, Prod.mk.injEq]
    omega

private theorem dragon_zero : dragonEdges 0 = {.horiz 0 0} := rfl

/-- Each square has two adjacent sides that are either both present or both absent. -/
private theorem paired_sides (n : ℕ) (c : Pt) :
    ∃ a b, hEdge c a ∈ dragonEdges n ↔ vEdge c b ∈ dragonEdges n := by
  cases n with
  | zero =>
    rcases c with ⟨x, y⟩
    by_cases h : y = 0
    · exact ⟨true, false, by simp [dragon_zero, hEdge, vEdge, h]⟩
    · exact ⟨false, false, by simp [dragon_zero, hEdge, vEdge, h]⟩
  | succ n =>
    obtain ⟨e, rfl⟩ := lift_surj c
    have both (a b : Bool) (hh : hEdge (lift e) a ∈ splitEdge e)
        (hv : vEdge (lift e) b ∈ splitEdge e) :
        ∃ a b, hEdge (lift e) a ∈ dragonEdges (n + 1) ↔
          vEdge (lift e) b ∈ dragonEdges (n + 1) :=
      ⟨a, b, (split_mem n hh).trans (split_mem n hv).symm⟩
    cases e with
    | horiz x y =>
      by_cases h : (x + y) % 2 = 0
      · exact both false true (by simp [splitEdge, lift, hEdge, h])
          (by simp [splitEdge, lift, vEdge, h])
      · exact both true false (by simp [splitEdge, lift, hEdge, h])
          (by simp [splitEdge, lift, vEdge, h])
    | vert x y =>
      by_cases h : (x + y) % 2 = 0
      · exact both true true (by simp [splitEdge, lift, hEdge, h])
          (by simp [splitEdge, lift, vEdge, h])
      · exact both false false (by simp [splitEdge, lift, hEdge, h])
          (by simp [splitEdge, lift, vEdge, h])

private def Borders (c : Pt) (e : GridEdge) : Prop :=
  side1 e = c ∨ side2 e = c

private theorem borders_iff (c : Pt) (e : GridEdge) :
    Borders c e ↔ (∃ a, e = hEdge c a) ∨ (∃ b, e = vEdge c b) := by
  rcases c with ⟨x, y⟩
  constructor
  · rcases e with ⟨u, v⟩ | ⟨u, v⟩ <;> rintro (he | he)
    · exact Or.inl ⟨false, by simp [side1] at he; simp [hEdge, he.1, he.2]⟩
    · exact Or.inl ⟨true, by simp [side2] at he; simp [hEdge, he.1]; omega⟩
    · exact Or.inr ⟨false, by simp [side1] at he; simp [vEdge, he.1, he.2]⟩
    · exact Or.inr ⟨true, by simp [side2] at he; simp [vEdge, he.2]; omega⟩
  · rintro (⟨a, rfl⟩ | ⟨b, rfl⟩)
    · cases a <;> simp [Borders, hEdge, side1, side2]
    · cases b <;> simp [Borders, vEdge, side1, side2]

private abbrev Path (n : ℕ) := Relation.ReflTransGen (DualAdj n)

private theorem dual_symm {n : ℕ} {s t : Pt} (h : DualAdj n s t) : DualAdj n t s := by
  obtain ⟨e, he, hs⟩ := h
  exact ⟨e, he, hs.symm⟩

private theorem across_bridge (n : ℕ) (c : Pt) (a b : Bool)
    (h : controlling c a b ∉ dragonEdges n) :
    DualAdj (n + 1) (lift (hEdge c a)) (lift (vEdge c b)) :=
  ⟨_, fun hm => h ((bridge_mem n c a b).mp hm), bridge_sides c a b⟩

private theorem across_absent (n : ℕ) (c : Pt) (a b : Bool)
    (ha : hEdge c a ∉ dragonEdges n) (hb : vEdge c b ∉ dragonEdges n) :
    DualAdj (n + 1) (lift (hEdge c a)) (lift (vEdge c b)) := by
  apply across_bridge
  unfold controlling
  split <;> assumption

private theorem absent_both (n : ℕ) (e : Bool → GridEdge)
    {a b : Bool} (hab : a ≠ b) (ha : e a ∉ dragonEdges n) (hb : e b ∉ dragonEdges n) :
    ∀ k, e k ∉ dragonEdges n := by
  intro k
  cases a <;> cases b <;> cases k <;> simp_all

/-- Missing sides of one coarse square lie in the same fine dual component. -/
private theorem connect_edges (n : ℕ) (c : Pt) (e f : GridEdge)
    (hce : Borders c e) (hcf : Borders c f)
    (he : e ∉ dragonEdges n) (hf : f ∉ dragonEdges n) :
    Path (n + 1) (lift e) (lift f) := by
  rw [borders_iff] at hce hcf
  rcases hce with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> rcases hcf with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · by_cases hab : a = b
    · subst b
      exact .refl
    · obtain ⟨k, l, hkl⟩ := paired_sides n c
      have hl : vEdge c l ∉ dragonEdges n := fun h =>
        absent_both n (hEdge c) hab he hf k (hkl.mpr h)
      exact (Relation.ReflTransGen.single (across_absent n c a l he hl)).tail
        (dual_symm (across_absent n c b l hf hl))
  · exact .single (across_absent n c a b he hf)
  · exact .single (dual_symm (across_absent n c b a hf he))
  · by_cases hab : a = b
    · subst b
      exact .refl
    · obtain ⟨k, l, hkl⟩ := paired_sides n c
      have hk : hEdge c k ∉ dragonEdges n := fun h =>
        absent_both n (vEdge c) hab he hf l (hkl.mp h)
      exact (Relation.ReflTransGen.single (dual_symm (across_absent n c k a hk he))).tail
        (across_absent n c k b hk hf)

private theorem path_lift (n : ℕ) {c d : Pt} {e : GridEdge}
    (hce : Borders c e) (he : e ∉ dragonEdges n) (path : Path n c d) :
    ∃ f, Borders d f ∧ f ∉ dragonEdges n ∧ Path (n + 1) (lift e) (lift f) := by
  induction path with
  | refl => exact ⟨e, hce, he, .refl⟩
  | @tail s t _ hst ih =>
    obtain ⟨f, hsf, hf, hef⟩ := ih
    obtain ⟨g, hg, hst⟩ := hst
    have hs : Borders s g := hst.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)
    have ht : Borders t g := hst.elim (fun h => Or.inr h.2) (fun h => Or.inl h.1)
    exact ⟨g, ht, hg, hef.trans (connect_edges n s f g hsf hs hf hg)⟩

private theorem far_lift {c : Pt} {e : GridEdge} (h : Borders c e) :
    c.1.natAbs + c.2.natAbs ≤ (lift e).1.natAbs + (lift e).2.natAbs + 2 := by
  rcases c with ⟨x, y⟩
  rcases (borders_iff _ _).mp h with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> cases a <;>
    simp only [lift, hEdge, vEdge, if_true, Bool.false_eq_true, if_false, add_zero] <;>
    rcases Int.natAbs_eq x with hx | hx <;>
    rcases Int.natAbs_eq y with hy | hy <;> omega

private theorem lift_exterior (n : ℕ) {c : Pt} {e : GridEdge}
    (hce : Borders c e) (he : e ∉ dragonEdges n) (hc : IsExterior n c) :
    IsExterior (n + 1) (lift e) := by
  intro R
  obtain ⟨d, hd, hcd⟩ := hc (R + 2)
  obtain ⟨f, hdf, _, hpath⟩ := path_lift n hce he hcd
  have hb := far_lift hdf
  exact ⟨lift f, by omega, hpath⟩

private theorem exterior_along {n : ℕ} {c d : Pt}
    (hcd : Path n c d) (hd : IsExterior n d) : IsExterior n c := by
  intro R
  obtain ⟨t, ht, hdt⟩ := hd R
  exact ⟨t, ht, hcd.trans hdt⟩

private theorem zero_ray (x y : ℤ) (k : ℕ) :
    Path 0 (x, y) (x + (k : ℤ), y) := by
  induction k with
  | zero => simpa using (Relation.ReflTransGen.refl : Path 0 (x, y) (x, y))
  | succ k ih =>
    refine ih.tail ⟨.vert (x + (k : ℤ) + 1) y, by simp [dragon_zero], Or.inr ?_⟩
    simp [side1, side2, add_assoc]
    omega

private theorem zero_exterior (c : Pt) : IsExterior 0 c := by
  rcases c with ⟨x, y⟩
  intro R
  have h := zero_ray x y (R + x.natAbs)
  refine ⟨_, ?_, h⟩
  change R ≤ (x + ((R + x.natAbs : ℕ) : ℤ)).natAbs + y.natAbs
  omega

/-- A square with an untraced side can reach arbitrarily distant squares in the dual grid. -/
private theorem every_open_exterior (n : ℕ) (c : Pt) (e : GridEdge)
    (hce : Borders c e) (he : e ∉ dragonEdges n) : IsExterior n c := by
  induction n generalizing c e with
  | zero => exact zero_exterior c
  | succ n ih =>
    obtain ⟨d, a, b, rfl⟩ := bridge_surj e
    have hm : controlling d a b ∉ dragonEdges n :=
      fun h => he ((bridge_mem n d a b).mpr h)
    have hstep := across_bridge n d a b hm
    have hc : c = lift (hEdge d a) ∨ c = lift (vEdge d b) := by
      rcases hce with h | h <;> rcases bridge_sides d a b with hs | hs
      · exact Or.inl (h.symm.trans hs.1)
      · exact Or.inr (h.symm.trans hs.1)
      · exact Or.inr (h.symm.trans hs.2)
      · exact Or.inl (h.symm.trans hs.2)
    have hpath : Path (n + 1) c (lift (controlling d a b)) := by
      rcases hc with rfl | rfl
      · cases hb : evenPt d
        · rw [show controlling d a b = hEdge d a by simp [controlling, hb]]
        · rw [show controlling d a b = vEdge d b by simp [controlling, hb]]
          exact .single hstep
      · cases hb : evenPt d
        · rw [show controlling d a b = hEdge d a by simp [controlling, hb]]
          exact .single (dual_symm hstep)
        · rw [show controlling d a b = vEdge d b by simp [controlling, hb]]
    have hb : Borders d (controlling d a b) := by
      rw [borders_iff]
      unfold controlling
      split
      · exact Or.inr ⟨b, rfl⟩
      · exact Or.inl ⟨a, rfl⟩
    exact exterior_along hpath (lift_exterior n hb hm (ih d _ hb hm))

end OMA.DragonH1

theorem OMA.solution : OMA.R_oeis_a227036_R1.H1 := by
  intro n s hs i
  have occurs (e : OMA.S_oeis_a227036.GridEdge) (he : OMA.DragonH1.Borders s e) :
      e ∈ OMA.S_oeis_a227036.dragonEdges n := by
    by_contra hn
    exact hs (OMA.DragonH1.every_open_exterior n s e he hn)
  rcases s with ⟨x, y⟩
  fin_cases i
  · exact occurs (.horiz x y) (Or.inl rfl)
  · exact occurs (.horiz x (y + 1)) (Or.inr (by simp [OMA.S_oeis_a227036.side2]))
  · exact occurs (.vert x y) (Or.inl rfl)
  · exact occurs (.vert (x + 1) y) (Or.inr (by simp [OMA.S_oeis_a227036.side2]))
