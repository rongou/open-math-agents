import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-! Split the case by a decision list of fixed values: part i assumes that the first i - 1 listed
conditions fail and the i-th holds; the last part assumes that all of them fail. -/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1

/-- Part 1 of the decision list. -/
def H1 : Prop :=
  let C := Fin 16 → Fin 16 → Fin 16 → Bool
  let packet (h : C) : Prop := ∀ a b c d, a < b → b < c → c < d →
    (h a b c = h a b d ∧ h a b d = h a c d) ∨
    (h a b c = h a b d ∧ h a c d = h b c d) ∨
    (h a b d = h a c d ∧ h a c d = h b c d)
  let cupCap6 (h : C) : Prop :=
    (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧
      h a b c = true ∧ h b c d = true ∧ h c d e = true) ∨
    (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧
      h a b c = false ∧ h b c d = false ∧ h c d e = false ∧ h d e f = false) ∨
    (∃ a b x y u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧
      h a x y = true ∧ h x y b = true ∧ h a u v = false ∧ h u v b = false) ∨
    (∃ a b x u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧
      h a x b = true ∧ h a u v = false ∧ h u v w = false ∧ h v w b = false)
  ∀ h : C, packet h → h 6 7 8 = false → h 7 8 9 = false → h 5 6 7 ≠ h 8 9 10 → h 4 5 6 = h 8 9 10 →
  h 9 10 11 = h 5 6 7 →
  h 11 12 13 = true ∧ h 11 13 14 = true →
  ¬ (h 1 2 3 = true ∧ h 10 12 13 = true) →
  ¬ (h 1 2 3 = true) →
  ¬ (h 12 13 14 = true) →
  h 13 14 15 = true ∧ h 9 12 13 = true →
  cupCap6 h

/-- Part 2 of the decision list. -/
def H2 : Prop :=
  let C := Fin 16 → Fin 16 → Fin 16 → Bool
  let packet (h : C) : Prop := ∀ a b c d, a < b → b < c → c < d →
    (h a b c = h a b d ∧ h a b d = h a c d) ∨
    (h a b c = h a b d ∧ h a c d = h b c d) ∨
    (h a b d = h a c d ∧ h a c d = h b c d)
  let cupCap6 (h : C) : Prop :=
    (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧
      h a b c = true ∧ h b c d = true ∧ h c d e = true) ∨
    (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧
      h a b c = false ∧ h b c d = false ∧ h c d e = false ∧ h d e f = false) ∨
    (∃ a b x y u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧
      h a x y = true ∧ h x y b = true ∧ h a u v = false ∧ h u v b = false) ∨
    (∃ a b x u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧
      h a x b = true ∧ h a u v = false ∧ h u v w = false ∧ h v w b = false)
  ∀ h : C, packet h → h 6 7 8 = false → h 7 8 9 = false → h 5 6 7 ≠ h 8 9 10 → h 4 5 6 = h 8 9 10 →
  h 9 10 11 = h 5 6 7 →
  h 11 12 13 = true ∧ h 11 13 14 = true →
  ¬ (h 1 2 3 = true ∧ h 10 12 13 = true) →
  ¬ (h 1 2 3 = true) →
  ¬ (h 12 13 14 = true) →
  ¬ (h 13 14 15 = true ∧ h 9 12 13 = true) →
  h 13 14 15 = true →
  cupCap6 h

/-- Part 3 of the decision list. -/
def H3 : Prop :=
  let C := Fin 16 → Fin 16 → Fin 16 → Bool
  let packet (h : C) : Prop := ∀ a b c d, a < b → b < c → c < d →
    (h a b c = h a b d ∧ h a b d = h a c d) ∨
    (h a b c = h a b d ∧ h a c d = h b c d) ∨
    (h a b d = h a c d ∧ h a c d = h b c d)
  let cupCap6 (h : C) : Prop :=
    (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧
      h a b c = true ∧ h b c d = true ∧ h c d e = true) ∨
    (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧
      h a b c = false ∧ h b c d = false ∧ h c d e = false ∧ h d e f = false) ∨
    (∃ a b x y u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧
      h a x y = true ∧ h x y b = true ∧ h a u v = false ∧ h u v b = false) ∨
    (∃ a b x u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧
      h a x b = true ∧ h a u v = false ∧ h u v w = false ∧ h v w b = false)
  ∀ h : C, packet h → h 6 7 8 = false → h 7 8 9 = false → h 5 6 7 ≠ h 8 9 10 → h 4 5 6 = h 8 9 10 →
  h 9 10 11 = h 5 6 7 →
  h 11 12 13 = true ∧ h 11 13 14 = true →
  ¬ (h 1 2 3 = true ∧ h 10 12 13 = true) →
  ¬ (h 1 2 3 = true) →
  ¬ (h 12 13 14 = true) →
  ¬ (h 13 14 15 = true ∧ h 9 12 13 = true) →
  ¬ (h 13 14 15 = true) →
  h 7 8 13 = true →
  cupCap6 h

/-- Part 4 of the decision list. -/
def H4 : Prop :=
  let C := Fin 16 → Fin 16 → Fin 16 → Bool
  let packet (h : C) : Prop := ∀ a b c d, a < b → b < c → c < d →
    (h a b c = h a b d ∧ h a b d = h a c d) ∨
    (h a b c = h a b d ∧ h a c d = h b c d) ∨
    (h a b d = h a c d ∧ h a c d = h b c d)
  let cupCap6 (h : C) : Prop :=
    (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧
      h a b c = true ∧ h b c d = true ∧ h c d e = true) ∨
    (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧
      h a b c = false ∧ h b c d = false ∧ h c d e = false ∧ h d e f = false) ∨
    (∃ a b x y u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧
      h a x y = true ∧ h x y b = true ∧ h a u v = false ∧ h u v b = false) ∨
    (∃ a b x u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧
      h a x b = true ∧ h a u v = false ∧ h u v w = false ∧ h v w b = false)
  ∀ h : C, packet h → h 6 7 8 = false → h 7 8 9 = false → h 5 6 7 ≠ h 8 9 10 → h 4 5 6 = h 8 9 10 →
  h 9 10 11 = h 5 6 7 →
  h 11 12 13 = true ∧ h 11 13 14 = true →
  ¬ (h 1 2 3 = true ∧ h 10 12 13 = true) →
  ¬ (h 1 2 3 = true) →
  ¬ (h 12 13 14 = true) →
  ¬ (h 13 14 15 = true ∧ h 9 12 13 = true) →
  ¬ (h 13 14 15 = true) →
  ¬ (h 7 8 13 = true) →
  cupCap6 h

theorem main :
    H1 → H2 → H3 → H4 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H4 := by
  intro p1 p2 p3 p4 g
  dsimp only
  intro hp h67 h78 hl hr d1 d2 d3 d4 d5
  by_cases c0 : g 13 14 15 = true ∧ g 9 12 13 = true
  · exact p1 g hp h67 h78 hl hr d1 d2 d3 d4 d5 c0
  by_cases c1 : g 13 14 15 = true
  · exact p2 g hp h67 h78 hl hr d1 d2 d3 d4 d5 c0 c1
  by_cases c2 : g 7 8 13 = true
  · exact p3 g hp h67 h78 hl hr d1 d2 d3 d4 d5 c0 c1 c2
  exact p4 g hp h67 h78 hl hr d1 d2 d3 d4 d5 c0 c1 c2

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1


namespace OMACombCase1


/-!
# A packet case by compact linear resolution

We assume a packet table on sixteen labels with the fixed values listed in `pins`,
and that the table has no cup-cap witness. These assumptions give a set of clauses
over the variables `turn a b c` (the value `h a b c`): the packet stripes, no positive
five-chain, no negative six-chain, no (4,4) witness, no (3,5) witness, and the pins.

Every clause is named by a 28-bit code and rebuilt by `premise`; `premise_sat` proves
it once for all codes. Clauses are pairs of bit masks. The certificate is a stream of
references: each derived clause is the linear resolvent of the clauses it names, and is
computed by the kernel, not stored. Derived clauses live in a binary trie. The last
derived clause must be empty.
-/

namespace CC8

abbrev Lit := Nat × Bool
abbrev Clause := List Lit

def flip (l : Lit) : Lit := (l.1, !l.2)
def Holds (v : Nat → Bool) (l : Lit) : Prop := v l.1 = l.2
def Sat (v : Nat → Bool) (c : Clause) : Prop := ∃ l ∈ c, Holds v l

abbrev P := Fin 16
abbrev Table := P → P → P → Bool

def turn (a b c : P) : Nat := 256*a.val + 16*b.val + c.val
def digit (n : Nat) : P := ⟨n%16, Nat.mod_lt _ (by decide)⟩
def value (g : Table) (n : Nat) : Bool := g (digit (n/256)) (digit (n/16)) (digit n)
def lt (x y : P) : Bool := Nat.blt x.val y.val

theorem lt_sound {x y : P} (h : lt x y = true) : x < y :=
  @Nat.le_of_ble_eq_true (x.val + 1) y.val h

theorem value_turn (g : Table) (a b c : P) : value g (turn a b c) = g a b c := by
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  unfold value turn
  congr 1 <;> apply Fin.ext <;> simp only [digit] <;> omega

def stripe (x y z : Nat) : List Clause :=
  [[(x,false),(y,true),(z,false)],[(x,true),(y,false),(z,true)]]

def quads (a b c d : P) : List Clause :=
  let x := turn a b c; let y := turn a b d; let z := turn a c d; let w := turn b c d
  stripe x y z ++ stripe x y w ++ stripe x z w ++ stripe y z w

def trueRow : Clause := [(0,true),(0,false)]

def pins : List Clause :=
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,true)],[(3038,true)],[(291,false),(2765,false)],[(291,false)],[(3294,false)],[(3567,true)],[(2509,true)]]

def premise (code : Nat) : Clause :=
  let tag := code % 16
  let a := digit (code >>> 4)
  let b := digit (code >>> 8)
  let c := digit (code >>> 12)
  let d := digit (code >>> 16)
  let e := digit (code >>> 20)
  let f := digit (code >>> 24)
  if Nat.beq tag 15 then pins[code/16]?.getD trueRow
  else if Nat.blt tag 8 then
    (if lt a b && (lt b c && lt c d) then (quads a b c d)[tag]?.getD trueRow else trueRow)
  else if Nat.beq tag 8 then
    (if lt a b && (lt b c && (lt c d && lt d e)) then
      [(turn a b c,false),(turn b c d,false),(turn c d e,false)] else trueRow)
  else if Nat.beq tag 9 then
    (if lt a b && (lt b c && (lt c d && (lt d e && lt e f))) then
      [(turn a b c,true),(turn b c d,true),(turn c d e,true),(turn d e f,true)] else trueRow)
  else if Nat.beq tag 10 then
    (if lt a b && (lt b c && (lt c d && (lt a e && (lt e f && lt f d)))) then
      [(turn a b c,false),(turn b c d,false),(turn a e f,true),(turn e f d,true)] else trueRow)
  else if Nat.beq tag 11 then
    (if lt a b && (lt b c && (lt a d && (lt d e && (lt e f && lt f c)))) then
      [(turn a b c,false),(turn a d e,true),(turn d e f,true),(turn e f c,true)] else trueRow)
  else trueRow

theorem trueRow_sat (v) : Sat v trueRow := by
  cases h : v 0 <;> simp_all [Sat, Holds, trueRow]

theorem read_sat {v} {db : List Clause} (hm : ∀ c ∈ db, Sat v c) (i : Nat) :
    Sat v (db[i]?.getD trueRow) := by
  cases h : db[i]? with
  | none => exact trueRow_sat v
  | some c => exact hm c (List.mem_of_getElem? h)

def Packet (g : Table) : Prop := ∀ a b c d : P, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)

theorem quads_sat {g : Table} (hp : Packet g) {a b c d : P} (ab : a < b) (bc : b < c)
    (cd : c < d) : ∀ r ∈ quads a b c d, Sat (value g) r := by
  have pa := hp a b c d ab bc cd
  intro r h
  simp only [quads, stripe, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at h
  revert pa
  rcases h with h|h|h|h|h|h|h|h <;> subst r <;>
    simp only [Sat, Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left, value_turn] <;>
    cases g a b c <;> cases g a b d <;> cases g a c d <;> cases g b c d <;> first | decide | simp

theorem clause_of {v : Nat → Bool} {c : Clause} (h : (∀ l ∈ c, v l.1 = !l.2) → False) :
    Sat v c := by
  refine Classical.byContradiction fun hn => h ?_
  intro l hl
  obtain ⟨i, t⟩ := l
  have hne : v i ≠ t := fun e => hn ⟨(i, t), hl, e⟩
  cases hv : v i <;> cases t <;> first | rfl | exact absurd hv hne

theorem premise_sat {g : Table} (hp : Packet g) (hg : ∀ r ∈ pins, Sat (value g) r)
    (n5 : ∀ a b c d e : P, a < b → b < c → c < d → d < e →
      ¬ (g a b c = true ∧ g b c d = true ∧ g c d e = true))
    (n6 : ∀ a b c d e f : P, a < b → b < c → c < d → d < e → e < f →
      ¬ (g a b c = false ∧ g b c d = false ∧ g c d e = false ∧ g d e f = false))
    (n44 : ∀ a b x y u v : P, a < x → x < y → y < b → a < u → u < v → v < b →
      ¬ (g a x y = true ∧ g x y b = true ∧ g a u v = false ∧ g u v b = false))
    (n35 : ∀ a b x u v w : P, a < x → x < b → a < u → u < v → v < w → w < b →
      ¬ (g a x b = true ∧ g a u v = false ∧ g u v w = false ∧ g v w b = false))
    (code : Nat) : Sat (value g) (premise code) := by
  unfold premise
  dsimp only
  split
  · exact read_sat hg _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      exact read_sat (quads_sat hp (lt_sound h.1) (lt_sound h.2.1) (lt_sound h.2.2)) _
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      apply clause_of; intro hc; apply n5 _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      apply clause_of; intro hc; apply n6 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      apply clause_of; intro hc; apply n44 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5) (lt_sound h6)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      apply clause_of; intro hc; apply n35 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5) (lt_sound h6)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  exact trueRow_sat _

/-! ## Clauses as bit masks -/

/-- A clause: bit `i` of `p` is the literal `value i`, bit `i` of `q` is its negation. -/
structure Cl where
  p : Nat
  q : Nat

def CSat (g : Table) (c : Cl) : Prop :=
  ∃ i, (c.p.testBit i = true ∧ value g i = true) ∨ (c.q.testBit i = true ∧ value g i = false)

def taut : Cl := ⟨1, 1⟩

theorem taut_sat (g : Table) : CSat g taut := by
  cases h : value g 0
  · exact ⟨0, Or.inr ⟨by decide, h⟩⟩
  · exact ⟨0, Or.inl ⟨by decide, h⟩⟩

theorem tb_or (x y i : Nat) : (Nat.lor x y).testBit i = (x.testBit i || y.testBit i) :=
  Nat.testBit_or x y i

theorem tb_and (x y i : Nat) : (Nat.land x y).testBit i = (x.testBit i && y.testBit i) :=
  Nat.testBit_and x y i

theorem tb_one (u i : Nat) : (Nat.shiftLeft 1 u).testBit i = decide (u = i) := by
  show (1 <<< u).testBit i = _
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

def addLit (c : Cl) (l : Lit) : Cl :=
  cond l.2 ⟨Nat.lor c.p (Nat.shiftLeft 1 l.1), c.q⟩ ⟨c.p, Nat.lor c.q (Nat.shiftLeft 1 l.1)⟩

def ofClause : Clause → Cl
  | [] => ⟨0, 0⟩
  | l :: ls => addLit (ofClause ls) l

theorem addLit_mono {g : Table} {c : Cl} (l : Lit) (h : CSat g c) : CSat g (addLit c l) := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨x, t⟩ := l
  refine ⟨i, ?_⟩
  cases t
  · show ((c.p).testBit i = true ∧ _) ∨ ((Nat.lor c.q (Nat.shiftLeft 1 x)).testBit i = true ∧ _)
    rw [tb_or]
    rcases hi with h | h
    · exact Or.inl h
    · exact Or.inr ⟨by rw [h.1]; rfl, h.2⟩
  · show ((Nat.lor c.p (Nat.shiftLeft 1 x)).testBit i = true ∧ _) ∨ ((c.q).testBit i = true ∧ _)
    rw [tb_or]
    rcases hi with h | h
    · exact Or.inl ⟨by rw [h.1]; rfl, h.2⟩
    · exact Or.inr h

theorem addLit_hit {g : Table} (c : Cl) (l : Lit) (h : Holds (value g) l) : CSat g (addLit c l) := by
  obtain ⟨x, t⟩ := l
  refine ⟨x, ?_⟩
  unfold Holds at h
  cases t
  · show ((c.p).testBit x = true ∧ _) ∨ ((Nat.lor c.q (Nat.shiftLeft 1 x)).testBit x = true ∧ _)
    rw [tb_or, tb_one]
    exact Or.inr ⟨by simp, h⟩
  · show ((Nat.lor c.p (Nat.shiftLeft 1 x)).testBit x = true ∧ _) ∨ ((c.q).testBit x = true ∧ _)
    rw [tb_or, tb_one]
    exact Or.inl ⟨by simp, h⟩

theorem ofClause_sat {g : Table} : ∀ (cl : Clause), Sat (value g) cl → CSat g (ofClause cl) := by
  intro cl
  induction cl with
  | nil => intro h; obtain ⟨_, hl, _⟩ := h; exact absurd hl List.not_mem_nil
  | cons l ls ih =>
    intro h
    obtain ⟨x, hx, hv⟩ := h
    show CSat g (addLit (ofClause ls) l)
    rcases List.mem_cons.mp hx with e | hx'
    · subst e; exact addLit_hit _ _ hv
    · exact addLit_mono l (ih ⟨x, hx', hv⟩)

/-! ## Resolution on masks -/

theorem pow2_of_and_pred : ∀ R : Nat, R ≠ 0 → R &&& (R - 1) = 0 → ∃ u, R = 2 ^ u := by
  intro R
  induction R using Nat.strongRecOn with
  | ind R ih =>
    intro h0 h
    rcases Nat.mod_two_eq_zero_or_one R with hk | hk
    · have hR : R = 2 * (R / 2) := by omega
      have hk0 : R / 2 ≠ 0 := by omega
      have : (R / 2) &&& (R / 2 - 1) = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        have := congrArg (fun x => x.testBit (i + 1)) h
        simp only [Nat.testBit_and, Nat.zero_testBit] at this ⊢
        rw [Nat.testBit_succ, Nat.testBit_succ] at this
        rwa [show (R - 1) / 2 = R / 2 - 1 by omega] at this
      obtain ⟨u, hu⟩ := ih (R / 2) (by omega) hk0 this
      exact ⟨u + 1, by rw [hR, hu, Nat.pow_succ]; omega⟩
    · have : R / 2 = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        have := congrArg (fun x => x.testBit (i + 1)) h
        simp only [Nat.testBit_and, Nat.zero_testBit] at this ⊢
        rw [Nat.testBit_succ, Nat.testBit_succ] at this
        rw [show (R - 1) / 2 = R / 2 by omega] at this
        simpa using this
      exact ⟨0, by omega⟩

/-- the lowest set bit -/
def low (c : Nat) : Nat := Nat.xor c (Nat.land c (Nat.sub c 1))
/-- `x` is a power of two inside `c` -/
def single (c x : Nat) : Bool :=
  Nat.beq (Nat.land x (Nat.sub x 1)) 0 && (!Nat.beq x 0 && Nat.beq (Nat.land c x) x)
/-- `a` without the bits of `x` -/
def drop (a x : Nat) : Nat := Nat.xor a (Nat.land a x)

theorem tb_drop (a x i : Nat) : (drop a x).testBit i = (a.testBit i && !x.testBit i) := by
  show (a ^^^ (a &&& x)).testBit i = _
  simp only [Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases x.testBit i <;> rfl

theorem single_bit {c x : Nat} (h : single c x = true) : ∃ u, x = 2 ^ u ∧ c.testBit u = true := by
  unfold single at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hx0 : x ≠ 0 := fun e => by rw [e] at h2; exact absurd h2 (by decide)
  obtain ⟨u, hu⟩ := pow2_of_and_pred x hx0 (Nat.eq_of_beq_eq_true h1)
  refine ⟨u, hu, ?_⟩
  have h3' : Nat.land c x = x := Nat.eq_of_beq_eq_true h3
  have := congrArg (fun y => y.testBit u) h3'
  simp only [tb_and, hu, Nat.testBit_two_pow_self, Bool.and_true] at this
  exact this

/-- resolve on a variable that is positive in the first clause and negative in the second -/
theorem resolve_core {g : Table} {ap aq bp bq u : Nat} (_hau : ap.testBit u = true)
    (_hbu : bq.testBit u = true) (ha : CSat g ⟨ap, aq⟩) (hb : CSat g ⟨bp, bq⟩) :
    CSat g ⟨Nat.lor (drop ap (2 ^ u)) bp, Nat.lor aq (drop bq (2 ^ u))⟩ := by
  cases hv : value g u
  · obtain ⟨i, h | h⟩ := ha
    · have hi : u ≠ i := fun e => by subst e; rw [hv] at h; exact Bool.false_ne_true h.2
      refine ⟨i, Or.inl ⟨?_, h.2⟩⟩
      show (Nat.lor (drop ap (2 ^ u)) bp).testBit i = true
      rw [tb_or, tb_drop, Nat.testBit_two_pow, h.1]; simp [hi]
    · refine ⟨i, Or.inr ⟨?_, h.2⟩⟩
      show (Nat.lor aq (drop bq (2 ^ u))).testBit i = true
      rw [tb_or, h.1]; rfl
  · obtain ⟨i, h | h⟩ := hb
    · refine ⟨i, Or.inl ⟨?_, h.2⟩⟩
      show (Nat.lor (drop ap (2 ^ u)) bp).testBit i = true
      rw [tb_or, h.1, Bool.or_true]
    · have hi : u ≠ i := fun e => by subst e; rw [hv] at h; exact Bool.false_ne_true h.2.symm
      refine ⟨i, Or.inr ⟨?_, h.2⟩⟩
      show (Nat.lor aq (drop bq (2 ^ u))).testBit i = true
      rw [tb_or, tb_drop, Nat.testBit_two_pow, h.1]; simp [hi]

/-- Linear resolution step: the first clash, positive in `a` first. No clash keeps `a`. -/
-- The first test reads all four masks, so the kernel evaluates them here and no chain of
-- unevaluated clauses builds up.
def resolve (a b : Cl) : Cl :=
  let c1 := Nat.land a.p b.q
  let c2 := Nat.land a.q b.p
  cond (Nat.beq (Nat.lor c1 c2) 0) a
    (cond (Nat.beq c1 0)
      (let x := low c2
       cond (single c2 x) ⟨Nat.lor (drop b.p x) a.p, Nat.lor b.q (drop a.q x)⟩ taut)
      (let x := low c1
       cond (single c1 x) ⟨Nat.lor (drop a.p x) b.p, Nat.lor a.q (drop b.q x)⟩ taut))

theorem resolve_sound {g : Table} {a b : Cl} (ha : CSat g a) (hb : CSat g b) :
    CSat g (resolve a b) := by
  obtain ⟨ap, aq⟩ := a
  obtain ⟨bp, bq⟩ := b
  unfold resolve
  dsimp only
  cases Nat.beq (Nat.lor (Nat.land ap bq) (Nat.land aq bp)) 0
  case true => exact ha
  cases Nat.beq (Nat.land ap bq) 0
  · cases hs : single (Nat.land ap bq) (low (Nat.land ap bq))
    · exact taut_sat g
    · obtain ⟨u, hu, hcu⟩ := single_bit hs
      show CSat g ⟨Nat.lor (drop ap (low (Nat.land ap bq))) bp, Nat.lor aq (drop bq (low (Nat.land ap bq)))⟩
      rw [hu]
      rw [tb_and] at hcu
      simp only [Bool.and_eq_true] at hcu
      exact resolve_core hcu.1 hcu.2 ha hb
  · cases hs : single (Nat.land aq bp) (low (Nat.land aq bp))
    · exact taut_sat g
    · obtain ⟨u, hu, hcu⟩ := single_bit hs
      show CSat g ⟨Nat.lor (drop bp (low (Nat.land aq bp))) ap, Nat.lor bq (drop aq (low (Nat.land aq bp)))⟩
      rw [hu]
      rw [tb_and] at hcu
      simp only [Bool.and_eq_true] at hcu
      exact resolve_core hcu.2 hcu.1 hb ha

/-! ## The clause database: a binary trie keyed by `index + 2 ^ D` -/

inductive DB where
  | e : DB
  | n : Cl → DB → DB → DB

def DB.get : DB → Nat → Cl
  | .e, _ => taut
  | .n v l r, k => cond (Nat.beq k 1) v
      (cond (Nat.beq (Nat.land k 1) 0) (DB.get l (Nat.shiftRight k 1)) (DB.get r (Nat.shiftRight k 1)))

/-- A node whose new left (right) child is evaluated before the node is built: the trie never
holds a chain of pending updates. -/
def DB.nl (v : Cl) (l r : DB) : DB :=
  match l with
  | .e => .n v .e r
  | .n a b c => .n v (.n a b c) r

def DB.nr (v : Cl) (l r : DB) : DB :=
  match r with
  | .e => .n v l .e
  | .n a b c => .n v l (.n a b c)

def DB.set : Nat → DB → Nat → Cl → DB
  | 0, t, _, _ => t
  | f + 1, .e, k, x => cond (Nat.beq k 1) (.n x .e .e)
      (cond (Nat.beq (Nat.land k 1) 0) (DB.nl taut (DB.set f .e (Nat.shiftRight k 1) x) .e)
        (DB.nr taut .e (DB.set f .e (Nat.shiftRight k 1) x)))
  | f + 1, .n v l r, k, x => cond (Nat.beq k 1) (.n x l r)
      (cond (Nat.beq (Nat.land k 1) 0) (DB.nl v (DB.set f l (Nat.shiftRight k 1) x) r)
        (DB.nr v l (DB.set f r (Nat.shiftRight k 1) x)))

def Good (g : Table) : DB → Prop
  | .e => True
  | .n v l r => CSat g v ∧ Good g l ∧ Good g r

theorem get_sat {g : Table} : ∀ (t : DB) (k : Nat), Good g t → CSat g (t.get k)
  | .e, _, _ => taut_sat g
  | .n v l r, k, h => by
    have h' : CSat g v ∧ Good g l ∧ Good g r := h
    unfold DB.get
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact get_sat r _ h'.2.2
      · exact get_sat l _ h'.2.1
    · exact h'.1

theorem nl_good {g : Table} {v : Cl} {l r : DB} (hv : CSat g v) (hl : Good g l) (hr : Good g r) :
    Good g (DB.nl v l r) := by
  cases l with
  | e => exact ⟨hv, trivial, hr⟩
  | n a b c => exact ⟨hv, hl, hr⟩

theorem nr_good {g : Table} {v : Cl} {l r : DB} (hv : CSat g v) (hl : Good g l) (hr : Good g r) :
    Good g (DB.nr v l r) := by
  cases r with
  | e => exact ⟨hv, hl, trivial⟩
  | n a b c => exact ⟨hv, hl, hr⟩

theorem set_good {g : Table} {x : Cl} (hx : CSat g x) :
    ∀ (f : Nat) (t : DB) (k : Nat), Good g t → Good g (DB.set f t k x)
  | 0, t, _, ht => ht
  | f + 1, .e, k, _ => by
    unfold DB.set
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact nr_good (taut_sat g) trivial (set_good hx f .e _ trivial)
      · exact nl_good (taut_sat g) (set_good hx f .e _ trivial) trivial
    · exact (⟨hx, trivial, trivial⟩ : CSat g x ∧ True ∧ True)
  | f + 1, .n v l r, k, h => by
    have h' : CSat g v ∧ Good g l ∧ Good g r := h
    unfold DB.set
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact nr_good h'.1 h'.2.1 (set_good hx f r _ h'.2.2)
      · exact nl_good h'.1 (set_good hx f l _ h'.2.1) h'.2.2
    · exact (⟨hx, h'.2.1, h'.2.2⟩ : CSat g x ∧ Good g l ∧ Good g r)

/-! ## The certificate stream

A block is a number whose top set bit marks its end. Tokens are read low bits first, as groups of six
bits: five value bits and a continuation bit. Token 0 ends a derived clause, token 1 is a new premise
whose 28-bit code follows, token `v + 1` refers to the entry `v` places back. -/

def rdv : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, s, v, _ => (v, s)
  | f + 1, s, v, sh =>
    cond (Nat.beq (Nat.land s 32) 0)
      (Nat.lor v (Nat.shiftLeft (Nat.land s 31) sh), Nat.shiftRight s 6)
      (rdv f (Nat.shiftRight s 6) (Nat.lor v (Nat.shiftLeft (Nat.land s 31) sh)) (sh + 5))

-- The test on the resolvent makes the kernel evaluate it at once (a tautology is replaced by `taut`).
def join (acc : Option Cl) (c : Cl) : Option Cl :=
  match acc with
  | none => some c
  | some a =>
    let r := resolve a c
    cond (Nat.beq (Nat.land r.p r.q) 0) (some r) (some taut)

def KEY : Nat := 262144

structure St where
  db : DB
  n : Nat
  acc : Option Cl
  last : Cl

def St.ok (g : Table) (t : St) : Prop :=
  Good g t.db ∧ (∀ c, t.acc = some c → CSat g c) ∧ CSat g t.last

/-- The tokens of one block. -/
def inner : Nat → St → Nat → St
  | 0, t, _ => t
  | f + 1, t, s =>
    cond (Nat.beq s 1) t
      (match rdv 8 s 0 0 with
       | (v, s') =>
         cond (Nat.beq v 0)
           (match t.acc with
            | none => inner f t s'
            | some c => inner f ⟨DB.set 20 t.db (Nat.add t.n KEY) c, t.n + 1, none, c⟩ s')
           (cond (Nat.beq v 1)
             (let c := ofClause (premise (Nat.land s' 268435455))
              inner f ⟨DB.set 20 t.db (Nat.add t.n KEY) c, t.n + 1, join t.acc c, t.last⟩
                (Nat.shiftRight s' 28))
             (inner f ⟨t.db, t.n, join t.acc (DB.get t.db (Nat.add (Nat.sub t.n (Nat.sub v 1)) KEY)),
               t.last⟩ s')))

/-- All blocks. The test on the counter makes the kernel finish a block before the next one. -/
def outer (blk : Nat → Nat) (NB F : Nat) : Nat → Nat → St → St
  | 0, _, t => t
  | f + 1, j, t =>
    cond (Nat.blt j NB)
      (let t' := inner F t (blk j)
       cond (Nat.beq t'.n 0) (outer blk NB F f (j + 1) t') (outer blk NB F f (j + 1) t'))
      t

theorem join_sat {g : Table} {acc : Option Cl} {x : Cl} (ha : ∀ c, acc = some c → CSat g c)
    (hx : CSat g x) : ∀ c, join acc x = some c → CSat g c := by
  intro c h
  cases acc with
  | none => simp only [join, Option.some.injEq] at h; subst h; exact hx
  | some a =>
    simp only [join] at h
    cases hb : Nat.beq (Nat.land (resolve a x).p (resolve a x).q) 0
    · rw [hb] at h; simp only [cond_false, Option.some.injEq] at h; subst h; exact taut_sat g
    · rw [hb] at h; simp only [cond_true, Option.some.injEq] at h; subst h
      exact resolve_sound (ha a rfl) hx

theorem inner_ok {g : Table} (hprem : ∀ code, Sat (value g) (premise code)) :
    ∀ f t s, St.ok g t → St.ok g (inner f t s) := by
  intro f
  induction f with
  | zero => intro t s h; exact h
  | succ f ih =>
    intro t s ht
    obtain ⟨hdb, hacc, hlast⟩ := ht
    rw [inner]
    cases Nat.beq s 1
    · simp only [cond_false]
      generalize rdv 8 s 0 0 = r
      obtain ⟨v, s'⟩ := r
      dsimp only
      cases Nat.beq v 0
      · cases Nat.beq v 1
        · exact ih _ _ ⟨hdb, join_sat hacc (get_sat t.db _ hdb), hlast⟩
        · have hc := ofClause_sat _ (hprem (Nat.land s' 268435455))
          exact ih _ _ ⟨set_good hc _ _ _ hdb, join_sat hacc hc, hlast⟩
      · cases ha : t.acc with
        | none => exact ih _ _ ⟨hdb, hacc, hlast⟩
        | some c =>
          exact ih _ _ ⟨set_good (hacc c ha) _ _ _ hdb, (fun _ h => by cases h), hacc c ha⟩
    · exact ⟨hdb, hacc, hlast⟩

theorem outer_ok {g : Table} (hprem : ∀ code, Sat (value g) (premise code)) (blk : Nat → Nat)
    (NB F : Nat) : ∀ f j t, St.ok g t → St.ok g (outer blk NB F f j t) := by
  intro f
  induction f with
  | zero => intro j t h; exact h
  | succ f ih =>
    intro j t ht
    rw [outer]
    cases Nat.blt j NB
    · exact ht
    · simp only [cond_true]
      have h' := inner_ok hprem F t (blk j) ht
      cases Nat.beq (inner F t (blk j)).n 0
      · exact ih _ _ h'
      · exact ih _ _ h'

def empty (c : Cl) : Bool := match c with
  | ⟨p, q⟩ => Nat.beq p 0 && Nat.beq q 0

def start : St := ⟨.e, 0, none, taut⟩

theorem refute {g : Table} (hprem : ∀ code, Sat (value g) (premise code)) (blk : Nat → Nat)
    (NB F G : Nat) (h : empty (outer blk NB F G 0 start).last = true) : False := by
  have hs := (outer_ok hprem blk NB F G 0 start ⟨trivial, (fun _ h => by cases h), taut_sat g⟩).2.2
  generalize (outer blk NB F G 0 start).last = r at h hs
  obtain ⟨p, q⟩ := r
  simp only [empty, Bool.and_eq_true] at h
  have hp : p = 0 := Nat.eq_of_beq_eq_true h.1
  have hq : q = 0 := Nat.eq_of_beq_eq_true h.2
  subst hp hq
  obtain ⟨i, hi | hi⟩ := hs <;> simp at hi

end CC8

namespace CC8

def blk (j : Nat) : Nat :=
  (cond (Nat.blt j 17) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x41dc3fb6d601001d43fb69601001cc3fb65601003d837261601001bc3fb5d601003c83725d601003c0372596010020e201f0680fedb480400eb0dc98480400e90dc97480400e70dc954804008384059f0fedb380400e20dc98380400e00dc97380400be0dc95380400bc0dc98280400ba0dc97280400b80dc96280400b60dc95280400b40dc93280400b20dc9808040000009f04a00fedb404007300edca504007100edca30400a600dcba204000000df0403fb6501002900372e401002880372a541001f40372e081001f803726101001f003726081001dc0372dc81001e003725d81001e403261cc1001dc03261c41001d402e61c41001cc02a61d41001c402a61cc100d00a98650402c02a618c100b00c976304006e00c876104006c00b876504006a00b87610400680630098765040066061009876304000000cf0403b714c101600dcb520405c0372558101500dc9540404c0372548101900876550405c021d94c100a00dcb42040380261d14101100876470403c021d914100000023c100dcb3204000000ef0403724d8100000007c1009873504010021d8dc100000003c1008762504068028c854101800a32130405801cc84c1014007321104048018c8541010006321304038018c844100c005321504028010c8541008004321304018010c8441004003210704000000bf0400c840c1 0x40274ec63219040272dc63219040270ea6321904026eca6321904026cc96321904026aa9632190402681e69863219040266c953219040264e653219040262c653219040260a65321904023efe4321904023cea4321904023aca43219040238c943219040236a743219040234e643219040232a643219040230e54321904022ec54321904022c954321904022a65432190401abedca6090401eb1e6a9876090400a7cba95090401e2a9875090401e51e098765090401a1edca3090401bca98730904017dedc630904017bedc5309040179edca109040177edc6109040075cba610904016ea986109040171edc510904016fedc410904016dedc310904016bedc21090401a698721090401e4fe321090401e2ec321090401e0ea321090401beca321090401bcc9321090401baa9321090401b897321090401b6e6321090401b4c6321090401b2a6321090401b0e5321090401aec5321090401ac95321090401aa65321090401a8e4321090401a6a4321090401a494321090401a264321090401a05432109040082cc00ac0b50fedba8040082d400a90b20fedb980400b00feda98040082d000a40ad0fedb880400ab0feda8804007f0feba880400a70fed98804012a0fdc988040082bc00790a20fedb780400a00feda780401230fdc97804007c0fed87804007107a0fedb6804008394006e) (cond (Nat.blt j 3) 0x100daf6a1d964100da72a1d964100d9cd8b661d964100d94d83261d964100c87b729924100d84cf2a61d9241007f72ea5524100ce2a61d524100be7b719524100bcaa619524100bd7b7298e4100cd4cc2a61d8e4100bc7b7294e41007bf2ea54e4100bb7b71d4e4100ca2a61d4e4100cacc9a61d94e4100b9fb7290e41007972ea50e4100c83261d0e4100bfaa61d0e4100affb7190e4100ae2a6190e4100bf4be261d90e41007872e150e4100adfb7298a4100bdcbcaa61d8a41006cf2ea54a4100bbaa61d4a4100bc4bb261d94a4100baaa61d0a4100bb4ba261d90a4100aa7b729864100ba4b92a61d8641006972ea5464100b94b8261d9464100a87b729064100af2a61d0641009f7b719064100af4ae261d90641009e7b7150641009dfb728c641005d72ea4c641009cfb71cc64100abaa61cc641009bfb718c641009a2a618c64100ab4aa261d8c641009a7b714c6410099fb728864100a8aa61c86410098fb7188641008f2a6188641008ffb7148641009ea61d48641009e261d08641008d26190864100ad3fb0c864100acbf70c864100ac08cfb70c864100abbfa8c864100ab3b68c864100aabb28c864100aa3728c864100a9bb64c864100a93b24c864100a8aea4c864100a832a0c8641009faa60c8641009f329cc8641009eaa5cc8641009e08e261cc8641009dbf98c8641 0x1011ea1d254ac1011f51e21da4cac1011da1d24cac1011d21e590a81011ca1e550a81011c21e58ca81011ba1e54ca81011c5da150a8100dead0b286c1012a0e86ccb286c10129a8cb286c101291ccb286c1012898cb286c1012828cb186c1011f9ccb186c100bfee9f0c6c100c96e1b0c6c1010e261e986c1011da4ca986c1011d20ca986c1011c9cca986c1011c14ca986c1011b90ca986c1010b261e8c6c1010aa1d2546c1010a21ce546c10109a1ca546c1011920ca546c101189cca546c1011818ca546c100ffa1ca506c100ff21ca4c6c100fea1e58c681010e14ca186c1010d90ca186c1010d0ca1d4681010c8ca1d0681010c0ca190681010b8ca150681010b0ca108681010a94c9d86c1010a10c9d86c101098c9d9068101090c9d5068101088c9d88681010814c9946c100ff90c9946c100ff14c9906c100fe90c98c6c100fe14c9886c100fd8c995068100fd10c94c6c100fc8c86982c100fc0c86842c100fb8c85d82c100fb0c85942c100fa8c85902c100fa0c85842c100f98c85502c100d9fb72a1a4100d97b729da4100e94d8fb721da4100e8fb6a1da4100e87b2a1da4100dfcdebb661da4100df4de3b261da4100decdd88f32e61da4100de4dd3aa61da4100ddcdcb6a61da4100dd4dc32a61da41008c72ea5964100cb3b65d964100caaea5d964100db48cf2e1d9641)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x6d3728e81016b5386d3724e81012fed36a0e81012f6d3660e81012eed371ce81011d2e369ce81012a2d769ce81012d6d369ce8101292d765ce81012c6d365ce8101282d7718e81012b6d3718e81011f2d7698e81012a6d3698e81011b6df658e81011dad7658e810128ed3658e8101286d3654e81010eae3710e81015b261f28ec1010c2e5728ec1010aee9f18ec1010c6e1f18ec10159261f18ec101096e9718ec10109ae5718ec1010a6e1318ec1010f6d5318ec100ff6ea714ec1010e6d72a0e810119ad329ce8100ffee3290e81014ca61ea4ec1014c261e98ec1013b261a98ec1014b261e90ec1014bd4aa1da54ec1014a21d254ec1014ad49a1da50ec1014921e594e810148a1e590e81014821e550e810138771b8cac1013e50b6d3724a81010aed3720a81010a6d36a0a8100fe2d769ca8101096d369ca810108ed365ca8100fcad7698a8100ffed3698a8100ee2e3658a8100f86df658a8100faad7658a8100fded3618a8100fd6d35d8a8100fced3694a8100ededf654a8100fbed3654a8100fb6d3614a8100faed35d4a8100eead7690a8100eb6df650a8100edad7650a8100ed2d75d0a8100ecad7590a8100efed360ca8100eb6d5318ac100db6e9f0cac100ea6d729ca8100edad329ca8100ed2d318ca810128a61e98ac10128261e90ac1011fa61e8cac1012851f21da54ac1 0x16ed6e8987a76b0406a9dcae65b0406a7dc7e65b0405a6ba9dc5b0405b7b76dc5b0405b5b76d95b0406e1876d95b0405a1b9dca5a0405a4b8dca5a0406b35a2b8dc95a0406b15abb7dc95a0406af5b1b6dc95a0405afb6da85a040575b9da75a040578b8da75a040576b8dc65a04057fb7dc65a040572b8da65a040570b8d965a040579b7d965a040576b76c95b040564b9ca75a040567b8ca75a040565b8ca65a040563b8c765a04067b876a95b040674987a65b040635dcae64b04053cb8dca4a040565b7dca4a04056eb5dca4a040667561b7dc94a04066556ab5dc94a040568b5da84a040566b5d984a04052eb8dc74a04052cb8da74a040560b5da74a040528b8d974a04053cb5d974a04053ab5d874a04052db7dc64a040536b5dc64a0404feb8da64a040532b5da64a0404fab8d964a040523b7d964a04052cb5d964a0404f4b8da54a0404f1b87ca4b0404efb85ca4b0404e5ba7c64b0404ebb87c64b0404e4b95c64b0404e7b85c64b0404bdba9c54b0404e3b8ca74a0404e1b8ca64a0404eab7ca64a0404bdb8ca54a0404bbb8c754a0405ee987a64b0405aa986a64b0405ef5ea876954b0405abdc6ec3b0405a9dcae63b0405a7dc7e63b0405a5dc5e63b0405a3dc6e43b0404aab87dc3b0404bbb64dc3b0405ba987da3b0404a4b85d93b0404adb74d93b0404abb7dca3a0404e3) (cond (Nat.blt j 7) 0x15c3f7152010b98408042e610a0184c530a061298ca811ea576010d5a651010d19f51a81bc3890e81c10a02f91e1a91ccd0a8900ca75205c0fdc758042e614a0185c732a061698ca811e156f010b99dd1901a5cc42e10d01a91ca5d298ec12730bb4215bb4654af4bd67d72c4230fdc858046401e01a84549548732a061729d28106b06a00029d51c10620109c02a1504198ca54a042e61520124d07000a75430418004220ac5b046643874f9a086982c10b98218066298ca8198ca32a057f86b803fd433603ee612010fb9858066329d281984a62b066329d681985a64b05d0e982c10842108042150c201542a61b05d5298ec108754280404262c1e90d08d92801f8f926329ce8133308732080509a62990e81e64320904cd03c263290e81010c81e8029d4c4153b08753280406300713fd000003f04fb03f72a6014674750b97548042e5d0a01754a62b05d0a986c105421080407315f8badc98a0406aab9fed7a0405fcb8dca7a04072e98dca7a0406ecd97fe6b0406eab97fe6b0406a0b8fed6a0406e6d97ec6b0406e4d97ea6b0407275eeb87dc6b040725720987dc6b0405e2ba7da6b0407215e8b87da6b0406ff6fa987da6b0405e4b8dca6a0405edb7dca6a0406f987dca6a0406ef5e9b7dc96a0406b05b6b97ca6b0406f35b9b87ca6b0406f16ec987ca6b0406ef5b5b87c76b040 0x1060883ed5c91b949818c1908570145b92d039c029d0d4142324210c820107b0ba06a115241fff98c8241001a1ff83dd5b91a9489f0601372bf9ac11694af7727637380bd143957ec400b8544048f86d0e0058c8e5d842e10ca01984a63b0404b60af35fe03c5ee42a8bf02e1cca0113d5656632402e615010a40b10ba731852a60b0402a149410a84b00b10b95208043c83fb256010f095c742a043b71d398ec15807ef0e87b00a600a74330402950dc153b3f10e40646390b652d00a87500402a151c14ef30d07d733985a62b042c82d42dc21d506010b70e4541a60b04029508c10b300a842704672c0fec98806612986c100ec975042e1042012889807e10ba12d4734e500764300402990d4147b07c0fec948041a021484201094210806e7fb1e81752a61b071d798ec194c752a0404756e56be7744ab0ff46b0b00fdc828043f720e01601a0000017c17777754781200feca98042b7b299524146a5204f24b44a85fe46417200ca82204032a0c8100ca84204032a14813ae1f40b98328041f662994e813ae0a198ca53a04ebc28a5d698ec1079087432804029d0c41692e019594dd4e982c144979d070743a61b06e7f71e814af1168c7d6131cca814cb4a631d528106b07006e011815298ca81441bcf06e069085431804043d6a60e74730784630794a16ad73c4330fdc8480403295001))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x42150ca01261176fe654390449c5d8bb1a9950a982c11731f72f50874208045c09e14a1d328ca8101df5588183306e06f17d00a65350498c7bd4d4e9c2e6106011291657e86c2dd30654a20f6085dc3e12985e43f05014fc4bc4f02b802a15141854a62b044f01c45f80777753a61b04182c067068176060f83d10bc7a54bd30b4985a63b0402150401428531a04214c4201754a61b045cc6885e850872108042ed80be4253f172a631a075d798ec107301db54c818237802ea6181218530a044bc2ea08601014b8029d4d4136d13f0087530042d0c82010e10b98538052b2616986c1751a60b04ca14428101dc5d85499eb83bdfdd24c584182f00a8613046cd3e536b512e1224018650618de814848dc2d50ca01202e9cca0154ca73a04d893a837150a0100b43240550a186c10b421080404fd00a8730051810f83c82c82d5082010b542180660e986c1428310a050a1cc6814004f67617317e700cba910400001fc112f5a61a24e800cba71042e9d4e0147e1ea0b9532805de43e83b82e9fe938e5729ce814340e60b9542806572a1281842a61b0402a1094112d0eb013ad04e970032a5401060b04955f11e14c01b41b92678076415e85e12f83c543029c3d53084310805cc6982c1242d83c47803fb1d6010b98518054610c2810b95108065698c68195c731a07f98c4241273507d40 0x13802ea150123d27126f00a853307b654c64100dc53504194c4201426531a05ca14c68177f0a96428042dc84201962c31b07b6590e4143b017907c018f22a42c2dd8ca010ba863805be800638162dbe5d2a18e81207942dc18ee0097653058cd6c40194c80174a963a053f58edd2a54e812a66f60dca87806a1b256c1002060adc8ce5fb0ed28074a632a0419270f600a643705c80388b5b65f61bb12f3e600a654504a8460e90e9d318ac16b86740ea1f2003729d6011e41e22ae0b87548041e06a800e300843240402e1d1011a41beca742190407b10619c183e0a20a31b11256285bc2245ee5240f956a203e960be2786265f8724543805f82fcbd02e03ac4cc6846b42b0be890ec4bc35fcc21a2106d807b0575061982841945d08610c281066015cdeb81839061901fc2806b888559d8954844896e43d850f70bb6235f5721482f42f0bc7b69d0e410c0369d4817f012e5e9449cc5e42cc6a0bd418390a71039839d2dc8161142a5195d190fd0d5e1c2c405707ab061841f01f46ad8893f83fd6d83cc01950dc10f30b75ff5f16fd382e47f558c2e0bb44b179cf2711770b11a62f3060dc297b2bf9ac10e30e44b4144f94a10c6817ea173061c05843904b82f1ab45b05e42d4842011ac1aa4301b0d74e63b0407a5060ec1d81dc6942c9be17e87e14f83e402a614c1405cc2e14ca01) (cond (Nat.blt j 11) 0x122a06305431080489cedaa610c641067018f001d5088163f061e5bb44e0584184517306a1a5163224164018f818786ec468a73c61b07b69cc64115fe8dc1b427610a044f406360e1491f0688aa98f01a41adc81367051ba1791f99e7d1a86464ca73109042e9d520113e528731a05509cc6c11fb222645f0b703b0bb97018c42f18dc191a635061bc198018c40c17df81e47617c2a46fa064d58a0372a56016e15bd2bd12d92a731a06e9ff9ac116dda5e63b0441f51600f533c0098531043c84a11848a25529cec122013c018a598c76bb5b728b1720bd30cf4ddc7e536ef985a74b04b929531cec10e1018983729d201a75c63b058a9763e00a764005ad56c59edecc2e9d0a010087422050bc7aa6129cec198a754a05509d86c120dd8ae82550ca01a54c63b0550dd86c10ba5428044c90b94c5d82c192a531a0405f7062d17ec18356a95a57a7129167954c63b042c0880798021d48010a9527610a050c5d82c1eda6109054a0c42810f9017c01ec19801d0c9c11c8a97d50d4372a4a0113a262234a74c63b05cc5adc7be4a98c68100b9824042e4842010018fe12b00a76310401d90dc17401d909810762108041d08420113900a643004029d8d8106d0ef68029d94c16315f75f55ef5e900a65370488818270b87428061d298ec142c0ba872805941cb403254cc10065322042e94ca01 0x5ae3b69c8641eda751905f98372a16010feca880439c19a4854a72b0557b9537610a043fa612012b2985ec3b040214c08100015084412006b000854200478616550a811fb0019b26b1063ada95cfc150c82011a906f6cef0fca10e986c10ba01aa93c0b068b1df88e5b902a04b0eb1ab818e873c0ad34a1302a72fea98521904823f0084320040214c8010087320058a2a61086416317bf0600b9432806529d4e8120a475061945e4b01a89cd0294021d500127e1684e7087310804207d282882809a4067f7b722e6b907d1213a17310a21252f3e65421905a8818bc4e42b798a753a0769f996c13b21e51e6265428751a069d7186c1060f14c9842c10b8320804aad199ec806772266b10750f93790fd2eb2f132572962307408532080418c1e1d00ba76505023e151942a61b06529cca81060dcc9d84281019d418af7236c5e82805e406701ff0a16aa06e0f23726b61f3122674062b83ed9d8188372a52010a2065d904b54b76f372100ba983041a8c415d25298ca81349bc0194c8c12c6e07cc254842010a10fb982804a8c880af828403eea5016e307e73306606474c632a0531551d8ca8106900b9844048bc2e50820116e3c5b41d006646aa1e74aa6e80076320046bcaddaf52ac0218c8811f80ed668525698ca81065a002a58cc15660da6328041964663061f58ddbc57b4436f479)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x44e44e859c5a004b82ea279474734065b850b95218047925690ca815ecda4e63b040136952a61b040068f5ca9d901a7e2e00696ba00641070418ef062e5bc419ba3b300986350439c18707dcb83e92068b5cb019667207baeda6409044d92bd9ad9a599daac3729ce010dca838053b402e4c88100b43260489849871002610d41200210c88101c80ba5dca84219041c19fd0be55298ec11fb01bf41a712b371985423fca7410905a3d901bedeb5aa4aa818a76ff064e4ea5c85cd418ab0ba743804329d0e0198a743a043d8dc1bb0f2ae17a0dca938043a563f995a743a0421d50e0100b9530043dc3062e848c7541760b059ecbf49807a888d9c406f272c0f07a40a1182d4c820193a742a059f02e8794215082011e62f9018b89b42e4c8201328410a0406eb065f0dd5dbc1a7f1277e32a11c1833068fca00b9834042e4c420172f25ed5bbddec9e01a310a42b218a1c9b45ec5d19dc3e85ac1ec2ec198394fac0250c5c106089c0bf0095412058083a9616d060accec06e62af6ec065dcdc1da81a7a1227be27c008632004182d068e42e610e010087430045b82d4021cc8810f30be7fc728076310805eb402190c0126477266e502dd126f1623e266207b741c819bd6b6061069882e60c20106791b8c18fd6b7069bc7882d0c420153c53a4a64bc4a84a24b000a8321040320c8417f25fe 0x17b13e77af067a41b3f24032984c1194c93b88cc6e4ff8018840c117a00a6214040318c501da6e32b055065e00064d5db5ea419e31461cffc197d2f167d00874310492807bd0677ff2ec41085e9c19e1060d4a00a641507b6990e41a64ca3b072990c241007641004fe019760b87418059d5fd42e1c8601217430a04077a2e37b479df819b8064a8ca47f14891f088ccd0ea8fb8f81fd29d7192c1153c51845f42550860122765085d82c122498a742a04ddc077577b1672be4fd1fe3bb44fa4cbc7f524b97af65fc402e191013f207432a008643104ebdddc19b17b934192fdc6fe3b0485d8c281218630a0419623715e898a642a050858c2c108542180421d086013761ef427630a04a9928546108281da7e32b04a9a569c86810003298cc16c499801d95dfc92ae4ed1ee3b97bf2f41e74673752ff1ed0087426052a018f472c0642fa7680668818a8065905e11eb69f98ec195a732a06629cca813621ee543760b045912e1548073f2a8465a42c61b041a61778076432804b85394bdccc51dc798ec5edd28568c2e42d8021cc9812f227f2eb77e06985d80197a73400dca8604372196010699dd804b0dd85ac3ac187e20f2cb80c27e985a42b06569d0a813a2dc7fe6b05d0b186c10fd9858066371d28101ccddc40150c80136b7381657e4063892a8fb84d84dc4e262950a81138269565) (cond (Nat.blt j 15) 0x10623b04fb7ff22c435060cce7b37a93d0b50ca9d710ec100ca641043c771bf92c100dc64504c5d90281065b019bea72c41b045621da7e43b042e9d4a01671527641a04a9407ef0af1e222522601fb950a96347f2068b0df565d3c01b38061c88a986e27f41a042f17b1e0060a05bd23383262801d0c541741c5dc4e9d0cce8c3ccbd4e90e1c0190c5417a677c00c6430050917cd4dd90681066d0ad29cf106c12b00a83b917f528641a0407eb0689419963fb066a419691afda7e64b056d00302818adfac3bc1877068207d8dfc2e1d0e01090a807e706887b69d0641061d019418439a9d3186c13f52e90668c2e0c4201432610b056b4fc818f90050797e41703ff16b061887e886b218232862413f7e2067f0db474e03ee0e410280d0668007bd1783a60f31790087420045b007bb061dda0dca618041d5881ef819f836900dca6607b69952414ba3e8060f07d0029885416ab3f87bd1a9061a43d04cccd82f44c0ce0be8dc42941e4db53b42b019791a016d16607601ed9fc01e8bfd4f88fd0a818303fc3652384b83e637023e0730087436053e4b3f6060c41890cc2d4dacbe1eec69dee419f37fb0619c029d840100a641404788019040c11610874108043a6c631a047901f86853984c45e41bc5986e80061e403718d410ee427631a041979a74c31b05b986ac07e506f0609cbd18429 (cond (Nat.blt j 16) 0x1068b40067e83718ca0166336a36c060c41a6d3b56af001b6f3f7a965429041aea063aca8c019508c100642170418ab06da1706fd41bf32a2004210204facd9c0190c50100543240418ee0b23636f42f4626247f2a5d50a41066ac19a50668c0318c8c16644b64b4065981aa7754dc3b052bc1abe6350fd975804197ad9fec6a04ea4193f6a300eca350419a4d7eca6a040060e818be276061807b0183e069e018a00075412046e50d862bf4b34ad47feda621904197c064882adcb0ec47b45e0c90ef91c41a24469cb0c6c194a752a05ae3b69d4e4100f8c00000bc1062854d729950641066a12c82dd4ca0100b765404006384ef88c95098c6c1a6542190418f752f4a12b300182c062f82bc2ac1830069a8eec1d01d54b818321fe061c91b50f07063d819e80a0547631a0505d8c2810f30854108046fd0cd49d8c6813f80087522040060a81a643b506e06f52843646706d06cbcc88182c1f806cadff8385966c08dc04b03a019e80a01f70018253ee1263390dca84804012c060a47d43b07f86e400608918c1828235007421504392a741a042ac8dc8d807ff7a33b50a346506f481982e81823068f4eb819c1a14850bc18a323b0696f32eb23000ca7450421d0c6013b7141f018b906c4310a5066fc197fa72c61b0574e667c0b8542804ac10954a1d06813ea01ff41a373a8061 0x1541ac8ec56002e1d181064f42e108201326a974209041a97fc6535001baa5f0067c01b3f0699a1650ca8146506ca95565964ca3b058aa16590a81ea64219047fea32090403fb2941dcfea6a050e57f403b25941ec6421904006ebc1aff06cd7653a8ec1d96ea3b05de21658ca81942ca1b058ca842c1069cc0063c1d0b80b87528043ee1d601063a85d0192c062d01aee062d819343819286380b743280401d50cc112e00b7644056d54b55eca6439044bb2990c6410b86428050e89b549d0c6814f714b94cf9dbdcbf593b0ec1a62c31b07fb0c4241032908424112a77a1290018a706b8418bd063a419272e5283dfb698c64110aca631090419e95e723f3a73ed427310a041968014a54841afc5bd10df000639019380bb421064c0182c062909c018bc2c1b7f30900c64350462a00a33af0d6fcde8682a6150e4113706be54980064d4af418e10ef068ac494c90192d0b8060a4f9018b500764220418a026c061f81ab82838b299086411346bf2aa17c3e506e1ed2a826a001878064a82d4182632100b984604187d269229062d402e1d5010b8753804182132e00b8752041b7500b9756041b78061dc1ab1061ac1a230b9421804900dca64042e44b1adc894ce0ef41bf746e06fc418396819654b2374954a62b0402e1c9013336ed0b95408042e0842011b5547610a06a0b186c1))))) (cond (Nat.blt j 25) (cond (Nat.blt j 21) (cond (Nat.blt j 19) (cond (Nat.blt j 18) 0x40665066853c92bc02e1cd01063d299504241130327410a057a8ba41bf1069e00065e4b5e3223071993baa59506412018f006ae92a9ea00065dc95e12214ec0065433057981bfd98a210a041a2d070c81ba206ee178d7a985419045065e02dd50601063ad295e8deb690f28ac106aca597292c1258ac0065c02dd90e015b91f907643080419b83705be070ac1b7b06ec56f0197a067981c3b0a40e006380fb661690ec1a9853190616590e8106aac0290c0c1d96ea4b04606bbc028c4041432a10b042d4c4201076320805cb41a770258b286c1964ca1b05ed84e4ef405b106ef96bc2e42ee60a906c1066f81ba34b5102e150e0112a6150a41017fd9d4e94ef41aa70158d6b01bb95aa0b40b6982a61b04fb5406fe01b6806df969c193b066cc1c2412752b06a956075432804ff49e0193e0b85208041bc532c06e80029840c106afa5cb286c1094ed8e42915bc180006ffea5d4824106df01a7f0097425065d328ec10074320041c1192990c4241066fd49cc4281015fc1b7206eb15f52901e83ec2816d57c4197da6543190401d50801335065ac1d0c4201a6531090655328ec17f44220a26fc0a4829531a04057806e955d819fc066c1f9a60a8c6c107f0a1011c01a7057606dd09a01be306ccc1b69574064981bef0752108051c4015084c137f00754240402150901985a32b0402d50901 0x10b842180401d50001849532a05952842c106de01d4c4201953ca1b040fea310904e943fc193000180cf87d4685ac558840c19f16b50b4ca65439040066c45fdabc0329d9c122774cec7c81a6233f0085322055940214c90153d4601fb066c81bec067c019b4139008753605798021d49816266202f71f522c068980214c10100a651405cc87e16d002194181647e002184001686802e60420114e93b29d4e41ca75319069d70c6c173253446e0ff014f419a706f8419e966d43208db0c90dd07f45e47d8dc01b6f062f400668819a8630065d8cd01b320076100041a3300a763704029cc90123f32d98a731a066298c68198a721a042e60820100982160402508481317610a041a62007210304021480811742e5005420204cfc0065d148d098197806ec802ea604106ee01a25073f41ae906b9c1931064b41929063fd9d59bd98d8fc4f01a69068bc021d4d010fd06888e856e0019440c12f9531610b0421d442015a2a73c62b0435242a4576063e0b9c1afa06bc09d09eae9f992c11f547c00197006ea81aa42f02f52b373a017cc18f9062cc1ae700a74320419fa16d5b0008b402990c8106b9030019a14c8ac19ad4ea067e4691bbc30f20f3063cd081506ddc1ae300ca64505798a0019ab4e81a2067fc197f2294f428196906e8c19a36670b75438046b57801bab198e027ae7b806af96) (cond (Nat.blt j 20) 0x1334328610a04183e0fea93804cbffa9d0641066a94e1d0a810ea7538053cd39d89819a401a06ab5b67f06eac1ec19ff070e4699285c16b1b0065950a0f0fd3429043ec0dedc1977061941c6209a959ed9071e01abd070ac2d46804d44f13e01bf17671660194a006980fac1d7e3b406ab028c2e1cc601067f41c3706ea41e5a0658fb68c42417b4070fc1862065d0193600a6314041da9067f41a31073f81aa700ca6150403298d410ad00ca31107b28c42412355a316216e0764218058cd3e765bb0ec106fa5cf65928cac100e17a06a844fcff03c51d4690306dfc1bd0064b4f0768cd069fcfac277722c273065f50805c86a18c04f80068d0cb81aa038d1794741a30b85408044f4fe83bc1da12c506df41b4e064ac1a7d635070d05e41979073c02a3b2990641d9eca7a04253706c9cde9efcbec0060d0183006d98a9468d8ac4e400688c0190c5c1065e02814d01832001925069dc19eb070941a2106ac4037298412a1169060b0021d050153176d065d7b6990641019b598c1c600a70e05ed33b6240f8001a740b76108041b71061067941bff0689c1ce857006dd41a2f067fdb8c8a918d8f58ec1c2807d0b87108051c81b64064a81b360e11b0a96543904e0ecea6543905a81ac99a18f81c660709c1aa0654ca3b05aac48c9075c4bf43b13d43a41aa7068d5fd46c42e1d0201 0x1062bdae5afc1a6b4376a1382d82901a690728d7d01aa706aacb1335b20b98508058d15d00219408123d0065101051bd5fd6c840779968019fe138629b190e81fe43209049ac0068fc1ded06bc419ed37d37c36506995bb58068cd0c41a63071f41a790779d0c01b353e00c9a656990e812a006f819c4db89e43c4182e001af926907641080419ec07098bec9d00068ec1aed07a6743a66af6b506985ba54068bd9dc1a3f071e57a81a7d069d42614c2014f30b06647b40b20772650b327106ec82d1491042b0be001a3906bac3bc18a30779c19e737737633f43c5e806f947b81a3d071ddacca89ab41a3f6e7481a2d6750c76108042a41dc021950410985428044c802150d01008754604021500810086406042ac2b0a328540a0579c9cd994cac45e800ca643054c9902c1073c08e99a0c06e9c6645009c16f5a881a6e6a8068d1af07068899a81b41a32071b263194e813b56661263190e810b0237da6e43b041ba3019f9a91ae03067f81a2e071a01a64076c8fec1af42a24f423d07863e067261001a6306aed8f0ed019b9066d41ae52b177d538001a2806706ee02a01a2a06ae81d2d074c56dc032a1d410ca71080402a1c5c12dab59ac1a6906ad41a3d061ad2c14866298428181a610a05eacd84cac1ce407d5bd36098a641a041db006eb98cc9c5988cb8ce4d916e09ca0e984281)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x14793202713f762f6b46b03be081be243713d433068d006ba43542f062d5b811d129006fa720501aac73407f069e9b881aaa073908fccd4bf81c7898a621a04c800732069e149d2e29d3086c100dc625048ec1c7001bd5becf07a06a941cbf06aec1ae768d94c8418290a063b2f02f10cc4b500a741504bc8006a8c1cbd6f906ae583632ff6f3341aa572d078069cd1c5aee629086811853326bf5a56a8069b0bd9ea002614581a4c632a065698868132a2f6071b40069e81b2c22f069f81cb806b819c10d01a01e20069a198898da99a88006cad2069f41cb76f306acccf4be418216330075437041a2422d6ec069f9c981c41a6c46a06bf01c28436068b01a6042706ef0985ae4254c8201228062b48a803c4069f1c901bc1a6a46806ca1f0e706be91e4743442506ef8fac010c80813780954208040076981a730098615043b002184081001a706e4241a74072b9ba81aaa3342f00779c1b2247310021cc90106806ba4bddfdc1a756fd0698d08580e006ad41b872be00421030498caecb80afcca50fd6e0fbd8dcac8accff10d40069b41aff7f5627437610a05be81941a60008430204b84ad80218c18123f0e398a741a0438c0069a01a6c072997ddb88ac5af018429c1afa077d819f60fe062c8e98e94db900c19f4008753205f3f63ef3a65fe5fd001a666f47c1a3a06be03f037290e01 0x4206db418691ea07194066f76a074f45e95c81db70749c1d6806dc95a4bf41a6e0097435058a18a7a98c82417307fa062d16ecef07a9784ac9385f815900098a4de0506ddc42fa568002071b18a01aa406bd81a6c17b06b801cfa06db81e6e46506fd01d6d3f27666e33774ed2f906dd8186417a0f9268062e01a683ec001dbe62706fdc1d6e077981af5069ac1abf073e5da41b6d06abc4b0dd8233f1790c18632670f80699c18b73eb019a48f4a89580aa5ef0006bcc1a6933d17a0618729904241001afd06da41c671370a00f60b01281898d4f43e02f81a633f70f10818af3723e7063f519988c006da01fc2bc49c50bd079a83d49881a6276406aa81aba073d01b3a26f0d8891d01bf046506fe0f9b69fb1ac106294006d981f42b449430bb079a1bd43cd4e9d881aa806bb818fe063e85b01bfc223006432304006ac81801ab87600ab06a99291bb81b6407b1230f106ad81cf006bb01af807785cb1c984063f018f806388186a16a23136134cc81b2c3f26e2060e82c41c7e2a8321067b8255042012a9321060a5aecc99a854a1842816203793246f132807288c32b001aaf0ee06acc1ced63e7292f8766299468113e16072206ad1cf029c1aa246006d801dc3fce6be007541404ee4021d508100875440401d50581542610b0401950d41070d1a9598959450cd8c4b15bc1e30) (cond (Nat.blt j 24) 0x5ae01b63068d44e0019509c10065321041a3500b432104fa96e194b286c12feea65219049d01b722f415fc89a8006d072cc1e2a6b20610718419690659c19353be077e81dab076801d6c075a86f56d575ac565394401c6f071a40298c8c177430ae5d8dcb98941ce42682e11ff0669803298581201ba906dbc18232370800c1d4c8201071d40262a65320904594bb7657a8ec17be066d254b286c100a956804b9d5258ec1547210a041d791fc015064a41dee074f8193d101c3d7690729c193b075fcb5a0539201c35007432105a941d731b05a844ec41cb0077e6a5d08641471060c48c97c8884ba457f757b001ca448193a064e01926075f0857d536141de90dc874805a881d701ad5a538eb81cad06ce559c19e587c632a05dc97d47b11b87f88bcb99509cc2c17f3577001cec37a073d01daf13600c9631061258ca8100b063fc1d6a1a7064cc1b2706d941875071c48fc985dc403258cc1141ea0073c07d88e019f23713720c9dc8f02e148601263019e41b287ec1eba6543090401818fa075946881870071b01b7467757a064b833a3525081b267ea1e92bc1f4005063e41d64064b4e88186f1a106dcd4907f10fc193100ca6310403290d4106cf41c692377ed27113a0075431046f8006d9c1c73077998bc6892841bff06aac81ddb403298d81075cc1d3f06fe85f002e0c881 0x1066f08a8380b857e09cc18741e1001c23079d019b76bb6bd072b41965081c2b5fa3ae6ba06bfc06bc070882e08b9280bf01afc001ba906ed41c2107a8178c02dd90810b764280402e19181081cb42f46b6063d1ad4ea41afa00ce4cf02dd50a0106e908d81a003298c811cae01ced001982c81bae6f700ca6370403298c017f000ca614041de22681ff074957dc03190c417e40dca6480403290dc15b607398186c075998fcbec9b8006e9e61290ac17684bc5c02e9084166200ba625041d60074d81b240ba6328056c45a41cfd7bd01a0a62027644b84c1eea07ae98f4523f073f01920074d0bd5df400a506cfc1d7906dd48257909dcbb402e1c98106f9818e22ae070b81a32068b81ebc07ae81eb80719058802dcc90100a62170419a223b073e1ee003728d81063e47bc18f1074bc02d908815732be01306ce41d7306dbc1b7b0698c1a690698505a93f97b91002e1088176000b8420056f0b9418bb068ac1a393b30698c1d297af274075e8187b27e01006999b841b6c068f8584b301a6034fd97901b785a67b6201a6467e06cd81d70241941c3c0698818ee273965ca3b041d78093ad6dc1b7f060cc418077100b5422041d25061ec9e80007532404bf498c18210748c9e0006dc8a00c7630041a3d677984a32b041a3a064d01d7306cb81d68070d018e6075c41a3e57e7ae7658f286c1))) (cond (Nat.blt j 29) (cond (Nat.blt j 27) (cond (Nat.blt j 26) 0x106b99c8019fa067f81e5d8c1c2606fe09f8183e068981eab078c41dfd569077ec9b902f538543906ae81ab610bfc1cbc076a9add89190b286c100b7426041934063c8bd4be0026b0ff06fdc18a50628c18fd3a16ae06ffccd98dcedd5ac0281bf60ae381ae4624060d02981ae26fc067d81bf4060e81e2d26a30bc43f81ea7077ddcfc19fa070889e81a2256507ac42e5cca0107407ac81ca3201da5a972109050fb65fa8ec1079984594974ca1b042fc18e8ed9630905ac8187f56537b63106fe402640a837c14b8cbb1ed29908424101aaca88de8ad0006fb42941f4506ae5bcc19ed0c1abb06fac1831078909843d57ec182b736067c41bf9271067e41b01a7f07e2e142c38de422a12b3001d3607ce90c17a01bfe064b90b0ac02f4cc4bd82f0bf8006fa41beb072cc1d3d2b8069f40298c0c142943400183170406ddc1d63071940329c50100a7103041aeb1e2001ba007e065060301a784251cdc81ba664032a4d0100a9323041c3041ff8406cb00290c8c13ba0679c1c376e923c0e500b9836052c0007936d35fec1bb543f19884ba9b95bfdb9019236240002d085011bf00742100402dd04c12b301c941bb4061e09dc7940381cda542fc1b79076cc1b7b06ebc1bf972407bc41c7f1a200c6317041d367ea076ec03728cc1075ac1c7f32c77f723fec610905f8847f2081cba5306be 0x427ed41ad0e994e0007c881bef139581863076c41f7500c6215041bf2078b018685fd060d01d3252b07cd8021d0c816216ae008741204f841ab640ea42d50420107bb81873401abf6b7972a61b05bb41a6e3ef069b01db006da9baddc569559dde4026191410086432059e9fb41bee060901d30431063a818741419f64a6074a018324b2060d03f66120198dc75a05d53186c1060896c9df95a9ff81d37004b8b060e01da6066a01afa060a8186c07da8906ae1ac0fa41a6606fa95d81820061c01be8078881c7677357206bf019b04aefe65429041d2356856106dbe5294ca81116dc1a76001be172e7be374548210a0401291818330768452f9678765061f694b186c1001bbd5781270768d3e81b3d53a7a610182306f8d5bc1865060c41d7f07d8e98b186c106ac01d20067b01be0077e9dac1836425062f97ac1d6c5625696e66be5634205a47b953a5e4985a73b05a90006ee84901da006f802e067a34f7079881b3a061903073f81dbc07488183000dca6504dc818eb5ab52a6b64bc001bb8101e60061884881d7e4f506ce018d8f82d81c9e841f2006ef01df606ff81c3c57657272400854220419fd06feccd5fe1af81daf063a41aaf060cd0f3b698c241466001bfb0b30ab07a4c1ae706ba5c858a419ff08183506f1e006b941afd06ab42b1b43a70006fe82c9206ba18a018380aa) (cond (Nat.blt j 28) 0x476a9070d819a67b8076a94a85a18b418ac06fc9cb14941fac060f81872075881a2e53c53b77d066a01dac07c9c1bf0072c1ed01eaf06e901b6006e881cba068f1d06982c153252d06ea4884329d4e016f36e7985c64b041ba3001cac061062881d620da941c3206689ed0ac01bfe078e05901874629074c8182e060ac1d7c07ac418fe2fa068f0eb802e0c901001bf87c18a0162061b01dba07df9d06bb01d3c068a01d6006ff01e367a7061c918418fa62706ff81c32072a97a8183e1dd88182011b9018240818284ba4ef07e90ab93f9ebc6d10e0fdc19a0065b91dc6f41bb2420060c55e50bc6f1b896b8b990a5fa0fc8006fec1e357a6781871460063e41ca90085423057e55e478d4897e01da257b7b073f064b18a8006fd5c061f44fc1869076dc1f7b6847fd074f5cfc183b074e41a25061bc1bf9078cc1da57a406ef41df506f854d13bdeac197d060a41e297af73e46b629654210904192a0084212052c5fd12cc007c941bf264183806fe16901866074d81a22061e84f01db407de1706fd81e307a1061b10ec18f407688a07ce96b5eed4bc65f22d899a90306ee81dfe077c91f0182b3a15ef5a03bd4b0521760b041929062ec49dbe1da9f9dfb8006fc17060d81864074d14b41f3811891ac4506fd9788187813a076c81f76541bf4078b8186a5ff07bd41be83e53a151bcc1a6e 0x59d81fc1b2e726070f81e787e9062d128c193c7047f15ef061cd9a41c60071d019e2066c019aa4ba071c92e41d90c6014fd2f1061d58ac187f1fe470464076c48bc19ef5f94615ef72346a327433060a406820c806780007da81c375307ed5f6001c36601c3a079d06801f418b0665071c12dbb6990a4100a6417054b93e098c02908541217640a041e6006ca04228060cc1834001c31070d41e6f7e0078062ad1e819337e8078f4186a4c5ec18a5077cc18b9070dc1c6b071dc1f7b48186d5e3623061dd04f54b1072ace4ec23d07cda6ec3b052fc1b664e0078901e2206ca0021c848106a9c183098a652a053814858c2c14e00875218053869d718ac16ae11795cc92fd2d019636240668d38dd99390021d4481767517630a040070a01c2c07999edc1bc18a2471064a9e898a97d55058c2c15e206bcc2e50420194a721a040070901ac186a070a96d86061e01c6a7b3069b018265b8060952d41de0621096f916263b35bf001c2306a061dc1a6b141825060912d01dbf070a56d56dd7d41c27079845b4187d632077a41f2806fed1e41a3b76d3ad3ff3b2001c22101a4187c070981e60170078c018361f84fc06090861902810608800819c18a807191aac1c387ba060d05b800660629c1d6721aa81c370669dee42060cc6078cc0079a41bfe070881e3c7ad065061e119c1920062981d66)) (cond (Nat.blt j 31) (cond (Nat.blt j 30) 0x41afa7f76ea401c24722064b865ee522062e8d84a962a0698b146c1629531a041e73005310304078191f7135c1b01a49066a41cf306bd41d3d072ed299cc81ff54e6281c617f22c1bff6fd064b612a5ce8106ff1fd01bf637e064f1baa58f146c1c963109040258c4c1079b50981d69329510a04f8612a4ca8101d615310065062482ea1d201066841ceb06bb41d35072cd1f9ca81fed4be0076432041c387e984a963a041bf53750fb87480403eea101ba9fe5b041cac07afc18a877f2e40619c1b24fe532090769b94ec100207dd0015b0728802c1f6800c1002ea1d8100b07aec02c18b500a07aec0241ef900807c8401c1f2600b381c7600d07aa1de403cc071e00381c7900d071f80301c7f00b072e00281cf1009073f00201dfb00707de5af00181fa500507e98011db8010000013c1002061e407ec073841ca3071841e7b1a70a40639418b7062c52981dff064fdf1c66790a206cc5ca447818a34620c18711ab072ddfdd7b93e0ef0fd8186d4e50819b16ec46d06af50d9bc80070f01c60079e828c18b615e0c60818701aa7f65ed3bb07289d063913dcfd4187d4b0071899bc6999ac18b04e743167243d67300289d1427018a10718418771069418af077f41c3f079e418b566a0638c1c757ea63922c4bb1d1ed1993fcfd90e81db3067c40070e830a10638869018ae077f01cbe 0x1068dcc9944281ed95109041ef1071e590b146c1942c51b0650f146c1776069981be6435dc6fe5b0765394ec1fe531090400bd00b763405dd42dcc8201091d0fb11c81cb8003801cbf076f41aab326410a0725504241002a42fc2d9d9819b409dc1dbddd41e6c002f01de906dac406a9c807a941e790b654380403255141066f400a50bb0a60b7762066c0b73546c1ac0b74208041df7426310a042ea192014ddc800b50654328041d71069fc2d90ca0100b65440419b53f2550c64106431080400a807b07907c0780b10a60ae0ad0a7061481dec06fb81bea0a1f167f14d8075f01b687ef067b8282a066a019a606bd1700c9521041ab34dda5807cfc1dff07ced9501ab5fec5219041e22d86ec5b041bb306dec0218c84173e076e0c182d8c420100b65340419ac066b81e38ca8531905d214ca81032a0c4241c953109040214c4c1d8ec95a0403614d01001a41dc1b01a81e41fc2881b41e1206efc1dbd7e206ce40324c8410652108041bb9ba952190419bc0fba8780428697bc06a841dedbafec9a041dbc0642108041d670ba764807b654864107fce9db716c107c936bb26281065bc1f277314720074324041de4069d02dd042010b6531805d214c681065df617b0ec1ca85219041b6901c06407106e069601841ffa39cddbc13ac1ce0066b8f4ab075881d34073e01962071981ba8) (cond (Nat.blt j 32) 0x154cd8012e0fe13712713412512a0a77b10e70b825fc01a7487a964a041e27076bc1a27073941cbf642951b041afe079b01e62226067d8032591411d8d650f14ac10c18bc42f07481be725904241430004c44b81a6e076a81be487a943a041ef506ba4012612a0f40fa12f1270ff0f90fb07f7a90bf0b0079a1e7c1d7e741eaa0710a0841bb806ee81ac19f0068881e3c608141d24964c53b052f5ee81ab5ed963190765b94ec16a90670e006507cc41aa9062003d84ac3ec4a43d41d7a641ea606d07ff41bb40bb06ed819c1a2058307662ced95439041af3003d04a43e43cc3d41ac1bb2490f02a58ca01075dd607a8c1ffa0b806ecc19019fb067f419e9007632605e802a9ea0b7b4181f2c962c51b041befd96e43b05132307ba3717f92c196c543a0400ec0ff1200b61d9fc1bb5963c41b07b258c6412b657b12c10a31ffb1042410039c3ec1cb2072a92432510b041baf00d9545045ed9410904195042010038c3e03d83a03c03881d67181e73681fea06e842a01ba35019ed066e5de41cf5079ffb655064106b801baa117e02a590e0107ae765b952c106cc87e937a2241ca22800eb0ef0b90f20bf0f40f10ec0e00be0758c2ea1ce01079b9507f941b7c0a306df8f067981cf0077c01aac067a1dd018ddb41d01e2c0dc752804031d9441073980190c9c10a94328051f81d0c8201 (cond (Nat.blt j 33) 0x41f800850a0a40082ac0081f0008188013a0800618c2cc285d0770ab081bb206184ae9ba8186206aa8f0670bc061c4297707fc81c41877072c81cb0061d96e81da0701d81951002a81ec2c81f01ae90a01380618828419c714f101875072ec02dd8901952c31b041d21074b41fef06807a8c70a006ba4182a2880a1f00060341c82bc1e41ae60a7078ec954390655324ec1133060f72550864107a075e4186d06200c9313041a41fea06ef01ed8901825854a93b0695370ec106b8828750c01b12a2006c859801b906ab401bb06ab801ba06abc01b906bd801a4dc5fe3b0401a00ab005fc1f801b1070b4017dd96e32b040177071c801a284a972a04017d4fd0068c183700695085942c10068c1db1005fc8594c2810069c1df60068c1dff006881e2c006841e35005b41832005b01e4017e07a88016c07b84017c07bc0017b07db40167ed95409040165ed95309040163ed9310904016c064c8013d5b0005804c8013f7f50058dffc0165063ec016106a005982d94ca01005b02e401630f9004fd8b8013b0a9621804013f7f2004fc3a4013200ba85604016300965400400a2d4025d8dc1004e401948401004d44d84e84c84f04fc4a44ac3801e7824292600753200418e70ea068fc194c82010065312041d3b06fbc1db500c9543042802a54ca0107bd41be70b76318041a2e068b365790ec1 0x10030940bc00307e00306d0798c00c1ac18e6003301d79002072f000690a1e438c1b3308006830d067682868075b08078063882dd88601072f43c0287fc95210904388025509c1c95430904025908c1216430a04bf01ee60060610a90760bd0a1d40082d80081c000c28800838805da701bee072e0287872600964310428520b9402a508601281ae418283a141a81a4d0af07580b0a5dc1b6c06ea81b880a19803fb154194c532a042ac1ab2538cac10a0bc045458606b8003258d410a0d41be7072c428716ff302cc19a1ea4ca8107906a0758828620114c19c283f00fe535041d600a0a82841a41cc2c40411181be30a38c18ab5ab0728c2dd0860107500c953504180282f0a4074d4024e06f803463072a8286a6f80ea964c32b04187e077007301bbe072a028686f60c2a81d36421530b041a4288b941ab56839c1fef00a0a08029a90a00076212041b1a06a07d0755dc86542c1621950b041feb0600610a3a130e306507e002))))))

theorem ok : empty (outer blk 34 700 35 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_case1Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 34 700 35 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2509 : CC8.value h 2509 = h 9 12 13 := CC8.value_turn h 9 12 13
    have v2765 : CC8.value h 2765 = h 10 12 13 := CC8.value_turn h 10 12 13
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · revert h678
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1656]
      cases h 6 7 8 <;> decide
    · revert h789
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1929]
      cases h 7 8 9 <;> decide
    · revert hl
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1383, v2202]
      cases h 5 6 7 <;> cases h 8 9 10 <;> decide
    · revert hl
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1383, v2202]
      cases h 5 6 7 <;> cases h 8 9 10 <;> decide
    · revert hr
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110, v2202]
      cases h 4 5 6 <;> cases h 8 9 10 <;> decide
    · revert hr
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110, v2202]
      cases h 4 5 6 <;> cases h 8 9 10 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475, v1383]
      cases h 9 10 11 <;> cases h 5 6 7 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475, v1383]
      cases h 9 10 11 <;> cases h 5 6 7 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021]
      cases h 11 12 13 <;> cases h 11 13 14 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 12 13 <;> cases h 11 13 14 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291, v2765]
      cases h 1 2 3 <;> cases h 10 12 13 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3567]
      cases h 13 14 15 <;> cases h 9 12 13 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2509]
      cases h 13 14 15 <;> cases h 9 12 13 <;> decide
  · intro a b c d e ab bc cd de hx
    exact hc (Or.inl ⟨a, b, c, d, e, ab, bc, cd, de, hx.1, hx.2.1, hx.2.2⟩)
  · intro a b c d e f ab bc cd de ef hx
    exact hc (Or.inr (Or.inl ⟨a, b, c, d, e, f, ab, bc, cd, de, ef, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2⟩))
  · intro a b x y u v ax xy yb au uv vb hx
    exact hc (Or.inr (Or.inr (Or.inl
      ⟨a, b, x, y, u, v, ax, xy, yb, au, uv, vb, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2⟩)))
  · intro a b x u v w ax xb au uv vw wb hx
    exact hc (Or.inr (Or.inr (Or.inr
      ⟨a, b, x, u, v, w, ax, xb, au, uv, vw, wb, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2⟩)))

end OMACombCase1


namespace OMACombCase2


/-!
# A packet case by compact linear resolution

We assume a packet table on sixteen labels with the fixed values listed in `pins`,
and that the table has no cup-cap witness. These assumptions give a set of clauses
over the variables `turn a b c` (the value `h a b c`): the packet stripes, no positive
five-chain, no negative six-chain, no (4,4) witness, no (3,5) witness, and the pins.

Every clause is named by a 28-bit code and rebuilt by `premise`; `premise_sat` proves
it once for all codes. Clauses are pairs of bit masks. The certificate is a stream of
references: each derived clause is the linear resolvent of the clauses it names, and is
computed by the kernel, not stored. Derived clauses live in a binary trie. The last
derived clause must be empty.
-/

namespace CC8

abbrev Lit := Nat × Bool
abbrev Clause := List Lit

def flip (l : Lit) : Lit := (l.1, !l.2)
def Holds (v : Nat → Bool) (l : Lit) : Prop := v l.1 = l.2
def Sat (v : Nat → Bool) (c : Clause) : Prop := ∃ l ∈ c, Holds v l

abbrev P := Fin 16
abbrev Table := P → P → P → Bool

def turn (a b c : P) : Nat := 256*a.val + 16*b.val + c.val
def digit (n : Nat) : P := ⟨n%16, Nat.mod_lt _ (by decide)⟩
def value (g : Table) (n : Nat) : Bool := g (digit (n/256)) (digit (n/16)) (digit n)
def lt (x y : P) : Bool := Nat.blt x.val y.val

theorem lt_sound {x y : P} (h : lt x y = true) : x < y :=
  @Nat.le_of_ble_eq_true (x.val + 1) y.val h

theorem value_turn (g : Table) (a b c : P) : value g (turn a b c) = g a b c := by
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  unfold value turn
  congr 1 <;> apply Fin.ext <;> simp only [digit] <;> omega

def stripe (x y z : Nat) : List Clause :=
  [[(x,false),(y,true),(z,false)],[(x,true),(y,false),(z,true)]]

def quads (a b c d : P) : List Clause :=
  let x := turn a b c; let y := turn a b d; let z := turn a c d; let w := turn b c d
  stripe x y z ++ stripe x y w ++ stripe x z w ++ stripe y z w

def trueRow : Clause := [(0,true),(0,false)]

def pins : List Clause :=
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,true)],[(3038,true)],[(291,false),(2765,false)],[(291,false)],[(3294,false)],[(3567,false),(2509,false)],[(3567,true)]]

def premise (code : Nat) : Clause :=
  let tag := code % 16
  let a := digit (code >>> 4)
  let b := digit (code >>> 8)
  let c := digit (code >>> 12)
  let d := digit (code >>> 16)
  let e := digit (code >>> 20)
  let f := digit (code >>> 24)
  if Nat.beq tag 15 then pins[code/16]?.getD trueRow
  else if Nat.blt tag 8 then
    (if lt a b && (lt b c && lt c d) then (quads a b c d)[tag]?.getD trueRow else trueRow)
  else if Nat.beq tag 8 then
    (if lt a b && (lt b c && (lt c d && lt d e)) then
      [(turn a b c,false),(turn b c d,false),(turn c d e,false)] else trueRow)
  else if Nat.beq tag 9 then
    (if lt a b && (lt b c && (lt c d && (lt d e && lt e f))) then
      [(turn a b c,true),(turn b c d,true),(turn c d e,true),(turn d e f,true)] else trueRow)
  else if Nat.beq tag 10 then
    (if lt a b && (lt b c && (lt c d && (lt a e && (lt e f && lt f d)))) then
      [(turn a b c,false),(turn b c d,false),(turn a e f,true),(turn e f d,true)] else trueRow)
  else if Nat.beq tag 11 then
    (if lt a b && (lt b c && (lt a d && (lt d e && (lt e f && lt f c)))) then
      [(turn a b c,false),(turn a d e,true),(turn d e f,true),(turn e f c,true)] else trueRow)
  else trueRow

theorem trueRow_sat (v) : Sat v trueRow := by
  cases h : v 0 <;> simp_all [Sat, Holds, trueRow]

theorem read_sat {v} {db : List Clause} (hm : ∀ c ∈ db, Sat v c) (i : Nat) :
    Sat v (db[i]?.getD trueRow) := by
  cases h : db[i]? with
  | none => exact trueRow_sat v
  | some c => exact hm c (List.mem_of_getElem? h)

def Packet (g : Table) : Prop := ∀ a b c d : P, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)

theorem quads_sat {g : Table} (hp : Packet g) {a b c d : P} (ab : a < b) (bc : b < c)
    (cd : c < d) : ∀ r ∈ quads a b c d, Sat (value g) r := by
  have pa := hp a b c d ab bc cd
  intro r h
  simp only [quads, stripe, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at h
  revert pa
  rcases h with h|h|h|h|h|h|h|h <;> subst r <;>
    simp only [Sat, Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left, value_turn] <;>
    cases g a b c <;> cases g a b d <;> cases g a c d <;> cases g b c d <;> first | decide | simp

theorem clause_of {v : Nat → Bool} {c : Clause} (h : (∀ l ∈ c, v l.1 = !l.2) → False) :
    Sat v c := by
  refine Classical.byContradiction fun hn => h ?_
  intro l hl
  obtain ⟨i, t⟩ := l
  have hne : v i ≠ t := fun e => hn ⟨(i, t), hl, e⟩
  cases hv : v i <;> cases t <;> first | rfl | exact absurd hv hne

theorem premise_sat {g : Table} (hp : Packet g) (hg : ∀ r ∈ pins, Sat (value g) r)
    (n5 : ∀ a b c d e : P, a < b → b < c → c < d → d < e →
      ¬ (g a b c = true ∧ g b c d = true ∧ g c d e = true))
    (n6 : ∀ a b c d e f : P, a < b → b < c → c < d → d < e → e < f →
      ¬ (g a b c = false ∧ g b c d = false ∧ g c d e = false ∧ g d e f = false))
    (n44 : ∀ a b x y u v : P, a < x → x < y → y < b → a < u → u < v → v < b →
      ¬ (g a x y = true ∧ g x y b = true ∧ g a u v = false ∧ g u v b = false))
    (n35 : ∀ a b x u v w : P, a < x → x < b → a < u → u < v → v < w → w < b →
      ¬ (g a x b = true ∧ g a u v = false ∧ g u v w = false ∧ g v w b = false))
    (code : Nat) : Sat (value g) (premise code) := by
  unfold premise
  dsimp only
  split
  · exact read_sat hg _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      exact read_sat (quads_sat hp (lt_sound h.1) (lt_sound h.2.1) (lt_sound h.2.2)) _
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      apply clause_of; intro hc; apply n5 _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      apply clause_of; intro hc; apply n6 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      apply clause_of; intro hc; apply n44 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5) (lt_sound h6)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      apply clause_of; intro hc; apply n35 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5) (lt_sound h6)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  exact trueRow_sat _

/-! ## Clauses as bit masks -/

/-- A clause: bit `i` of `p` is the literal `value i`, bit `i` of `q` is its negation. -/
structure Cl where
  p : Nat
  q : Nat

def CSat (g : Table) (c : Cl) : Prop :=
  ∃ i, (c.p.testBit i = true ∧ value g i = true) ∨ (c.q.testBit i = true ∧ value g i = false)

def taut : Cl := ⟨1, 1⟩

theorem taut_sat (g : Table) : CSat g taut := by
  cases h : value g 0
  · exact ⟨0, Or.inr ⟨by decide, h⟩⟩
  · exact ⟨0, Or.inl ⟨by decide, h⟩⟩

theorem tb_or (x y i : Nat) : (Nat.lor x y).testBit i = (x.testBit i || y.testBit i) :=
  Nat.testBit_or x y i

theorem tb_and (x y i : Nat) : (Nat.land x y).testBit i = (x.testBit i && y.testBit i) :=
  Nat.testBit_and x y i

theorem tb_one (u i : Nat) : (Nat.shiftLeft 1 u).testBit i = decide (u = i) := by
  show (1 <<< u).testBit i = _
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

def addLit (c : Cl) (l : Lit) : Cl :=
  cond l.2 ⟨Nat.lor c.p (Nat.shiftLeft 1 l.1), c.q⟩ ⟨c.p, Nat.lor c.q (Nat.shiftLeft 1 l.1)⟩

def ofClause : Clause → Cl
  | [] => ⟨0, 0⟩
  | l :: ls => addLit (ofClause ls) l

theorem addLit_mono {g : Table} {c : Cl} (l : Lit) (h : CSat g c) : CSat g (addLit c l) := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨x, t⟩ := l
  refine ⟨i, ?_⟩
  cases t
  · show ((c.p).testBit i = true ∧ _) ∨ ((Nat.lor c.q (Nat.shiftLeft 1 x)).testBit i = true ∧ _)
    rw [tb_or]
    rcases hi with h | h
    · exact Or.inl h
    · exact Or.inr ⟨by rw [h.1]; rfl, h.2⟩
  · show ((Nat.lor c.p (Nat.shiftLeft 1 x)).testBit i = true ∧ _) ∨ ((c.q).testBit i = true ∧ _)
    rw [tb_or]
    rcases hi with h | h
    · exact Or.inl ⟨by rw [h.1]; rfl, h.2⟩
    · exact Or.inr h

theorem addLit_hit {g : Table} (c : Cl) (l : Lit) (h : Holds (value g) l) : CSat g (addLit c l) := by
  obtain ⟨x, t⟩ := l
  refine ⟨x, ?_⟩
  unfold Holds at h
  cases t
  · show ((c.p).testBit x = true ∧ _) ∨ ((Nat.lor c.q (Nat.shiftLeft 1 x)).testBit x = true ∧ _)
    rw [tb_or, tb_one]
    exact Or.inr ⟨by simp, h⟩
  · show ((Nat.lor c.p (Nat.shiftLeft 1 x)).testBit x = true ∧ _) ∨ ((c.q).testBit x = true ∧ _)
    rw [tb_or, tb_one]
    exact Or.inl ⟨by simp, h⟩

theorem ofClause_sat {g : Table} : ∀ (cl : Clause), Sat (value g) cl → CSat g (ofClause cl) := by
  intro cl
  induction cl with
  | nil => intro h; obtain ⟨_, hl, _⟩ := h; exact absurd hl List.not_mem_nil
  | cons l ls ih =>
    intro h
    obtain ⟨x, hx, hv⟩ := h
    show CSat g (addLit (ofClause ls) l)
    rcases List.mem_cons.mp hx with e | hx'
    · subst e; exact addLit_hit _ _ hv
    · exact addLit_mono l (ih ⟨x, hx', hv⟩)

/-! ## Resolution on masks -/

theorem pow2_of_and_pred : ∀ R : Nat, R ≠ 0 → R &&& (R - 1) = 0 → ∃ u, R = 2 ^ u := by
  intro R
  induction R using Nat.strongRecOn with
  | ind R ih =>
    intro h0 h
    rcases Nat.mod_two_eq_zero_or_one R with hk | hk
    · have hR : R = 2 * (R / 2) := by omega
      have hk0 : R / 2 ≠ 0 := by omega
      have : (R / 2) &&& (R / 2 - 1) = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        have := congrArg (fun x => x.testBit (i + 1)) h
        simp only [Nat.testBit_and, Nat.zero_testBit] at this ⊢
        rw [Nat.testBit_succ, Nat.testBit_succ] at this
        rwa [show (R - 1) / 2 = R / 2 - 1 by omega] at this
      obtain ⟨u, hu⟩ := ih (R / 2) (by omega) hk0 this
      exact ⟨u + 1, by rw [hR, hu, Nat.pow_succ]; omega⟩
    · have : R / 2 = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        have := congrArg (fun x => x.testBit (i + 1)) h
        simp only [Nat.testBit_and, Nat.zero_testBit] at this ⊢
        rw [Nat.testBit_succ, Nat.testBit_succ] at this
        rw [show (R - 1) / 2 = R / 2 by omega] at this
        simpa using this
      exact ⟨0, by omega⟩

/-- the lowest set bit -/
def low (c : Nat) : Nat := Nat.xor c (Nat.land c (Nat.sub c 1))
/-- `x` is a power of two inside `c` -/
def single (c x : Nat) : Bool :=
  Nat.beq (Nat.land x (Nat.sub x 1)) 0 && (!Nat.beq x 0 && Nat.beq (Nat.land c x) x)
/-- `a` without the bits of `x` -/
def drop (a x : Nat) : Nat := Nat.xor a (Nat.land a x)

theorem tb_drop (a x i : Nat) : (drop a x).testBit i = (a.testBit i && !x.testBit i) := by
  show (a ^^^ (a &&& x)).testBit i = _
  simp only [Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases x.testBit i <;> rfl

theorem single_bit {c x : Nat} (h : single c x = true) : ∃ u, x = 2 ^ u ∧ c.testBit u = true := by
  unfold single at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hx0 : x ≠ 0 := fun e => by rw [e] at h2; exact absurd h2 (by decide)
  obtain ⟨u, hu⟩ := pow2_of_and_pred x hx0 (Nat.eq_of_beq_eq_true h1)
  refine ⟨u, hu, ?_⟩
  have h3' : Nat.land c x = x := Nat.eq_of_beq_eq_true h3
  have := congrArg (fun y => y.testBit u) h3'
  simp only [tb_and, hu, Nat.testBit_two_pow_self, Bool.and_true] at this
  exact this

/-- resolve on a variable that is positive in the first clause and negative in the second -/
theorem resolve_core {g : Table} {ap aq bp bq u : Nat} (_hau : ap.testBit u = true)
    (_hbu : bq.testBit u = true) (ha : CSat g ⟨ap, aq⟩) (hb : CSat g ⟨bp, bq⟩) :
    CSat g ⟨Nat.lor (drop ap (2 ^ u)) bp, Nat.lor aq (drop bq (2 ^ u))⟩ := by
  cases hv : value g u
  · obtain ⟨i, h | h⟩ := ha
    · have hi : u ≠ i := fun e => by subst e; rw [hv] at h; exact Bool.false_ne_true h.2
      refine ⟨i, Or.inl ⟨?_, h.2⟩⟩
      show (Nat.lor (drop ap (2 ^ u)) bp).testBit i = true
      rw [tb_or, tb_drop, Nat.testBit_two_pow, h.1]; simp [hi]
    · refine ⟨i, Or.inr ⟨?_, h.2⟩⟩
      show (Nat.lor aq (drop bq (2 ^ u))).testBit i = true
      rw [tb_or, h.1]; rfl
  · obtain ⟨i, h | h⟩ := hb
    · refine ⟨i, Or.inl ⟨?_, h.2⟩⟩
      show (Nat.lor (drop ap (2 ^ u)) bp).testBit i = true
      rw [tb_or, h.1, Bool.or_true]
    · have hi : u ≠ i := fun e => by subst e; rw [hv] at h; exact Bool.false_ne_true h.2.symm
      refine ⟨i, Or.inr ⟨?_, h.2⟩⟩
      show (Nat.lor aq (drop bq (2 ^ u))).testBit i = true
      rw [tb_or, tb_drop, Nat.testBit_two_pow, h.1]; simp [hi]

/-- Linear resolution step: the first clash, positive in `a` first. No clash keeps `a`. -/
-- The first test reads all four masks, so the kernel evaluates them here and no chain of
-- unevaluated clauses builds up.
def resolve (a b : Cl) : Cl :=
  let c1 := Nat.land a.p b.q
  let c2 := Nat.land a.q b.p
  cond (Nat.beq (Nat.lor c1 c2) 0) a
    (cond (Nat.beq c1 0)
      (let x := low c2
       cond (single c2 x) ⟨Nat.lor (drop b.p x) a.p, Nat.lor b.q (drop a.q x)⟩ taut)
      (let x := low c1
       cond (single c1 x) ⟨Nat.lor (drop a.p x) b.p, Nat.lor a.q (drop b.q x)⟩ taut))

theorem resolve_sound {g : Table} {a b : Cl} (ha : CSat g a) (hb : CSat g b) :
    CSat g (resolve a b) := by
  obtain ⟨ap, aq⟩ := a
  obtain ⟨bp, bq⟩ := b
  unfold resolve
  dsimp only
  cases Nat.beq (Nat.lor (Nat.land ap bq) (Nat.land aq bp)) 0
  case true => exact ha
  cases Nat.beq (Nat.land ap bq) 0
  · cases hs : single (Nat.land ap bq) (low (Nat.land ap bq))
    · exact taut_sat g
    · obtain ⟨u, hu, hcu⟩ := single_bit hs
      show CSat g ⟨Nat.lor (drop ap (low (Nat.land ap bq))) bp, Nat.lor aq (drop bq (low (Nat.land ap bq)))⟩
      rw [hu]
      rw [tb_and] at hcu
      simp only [Bool.and_eq_true] at hcu
      exact resolve_core hcu.1 hcu.2 ha hb
  · cases hs : single (Nat.land aq bp) (low (Nat.land aq bp))
    · exact taut_sat g
    · obtain ⟨u, hu, hcu⟩ := single_bit hs
      show CSat g ⟨Nat.lor (drop bp (low (Nat.land aq bp))) ap, Nat.lor bq (drop aq (low (Nat.land aq bp)))⟩
      rw [hu]
      rw [tb_and] at hcu
      simp only [Bool.and_eq_true] at hcu
      exact resolve_core hcu.2 hcu.1 hb ha

/-! ## The clause database: a binary trie keyed by `index + 2 ^ D` -/

inductive DB where
  | e : DB
  | n : Cl → DB → DB → DB

def DB.get : DB → Nat → Cl
  | .e, _ => taut
  | .n v l r, k => cond (Nat.beq k 1) v
      (cond (Nat.beq (Nat.land k 1) 0) (DB.get l (Nat.shiftRight k 1)) (DB.get r (Nat.shiftRight k 1)))

/-- A node whose new left (right) child is evaluated before the node is built: the trie never
holds a chain of pending updates. -/
def DB.nl (v : Cl) (l r : DB) : DB :=
  match l with
  | .e => .n v .e r
  | .n a b c => .n v (.n a b c) r

def DB.nr (v : Cl) (l r : DB) : DB :=
  match r with
  | .e => .n v l .e
  | .n a b c => .n v l (.n a b c)

def DB.set : Nat → DB → Nat → Cl → DB
  | 0, t, _, _ => t
  | f + 1, .e, k, x => cond (Nat.beq k 1) (.n x .e .e)
      (cond (Nat.beq (Nat.land k 1) 0) (DB.nl taut (DB.set f .e (Nat.shiftRight k 1) x) .e)
        (DB.nr taut .e (DB.set f .e (Nat.shiftRight k 1) x)))
  | f + 1, .n v l r, k, x => cond (Nat.beq k 1) (.n x l r)
      (cond (Nat.beq (Nat.land k 1) 0) (DB.nl v (DB.set f l (Nat.shiftRight k 1) x) r)
        (DB.nr v l (DB.set f r (Nat.shiftRight k 1) x)))

def Good (g : Table) : DB → Prop
  | .e => True
  | .n v l r => CSat g v ∧ Good g l ∧ Good g r

theorem get_sat {g : Table} : ∀ (t : DB) (k : Nat), Good g t → CSat g (t.get k)
  | .e, _, _ => taut_sat g
  | .n v l r, k, h => by
    have h' : CSat g v ∧ Good g l ∧ Good g r := h
    unfold DB.get
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact get_sat r _ h'.2.2
      · exact get_sat l _ h'.2.1
    · exact h'.1

theorem nl_good {g : Table} {v : Cl} {l r : DB} (hv : CSat g v) (hl : Good g l) (hr : Good g r) :
    Good g (DB.nl v l r) := by
  cases l with
  | e => exact ⟨hv, trivial, hr⟩
  | n a b c => exact ⟨hv, hl, hr⟩

theorem nr_good {g : Table} {v : Cl} {l r : DB} (hv : CSat g v) (hl : Good g l) (hr : Good g r) :
    Good g (DB.nr v l r) := by
  cases r with
  | e => exact ⟨hv, hl, trivial⟩
  | n a b c => exact ⟨hv, hl, hr⟩

theorem set_good {g : Table} {x : Cl} (hx : CSat g x) :
    ∀ (f : Nat) (t : DB) (k : Nat), Good g t → Good g (DB.set f t k x)
  | 0, t, _, ht => ht
  | f + 1, .e, k, _ => by
    unfold DB.set
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact nr_good (taut_sat g) trivial (set_good hx f .e _ trivial)
      · exact nl_good (taut_sat g) (set_good hx f .e _ trivial) trivial
    · exact (⟨hx, trivial, trivial⟩ : CSat g x ∧ True ∧ True)
  | f + 1, .n v l r, k, h => by
    have h' : CSat g v ∧ Good g l ∧ Good g r := h
    unfold DB.set
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact nr_good h'.1 h'.2.1 (set_good hx f r _ h'.2.2)
      · exact nl_good h'.1 (set_good hx f l _ h'.2.1) h'.2.2
    · exact (⟨hx, h'.2.1, h'.2.2⟩ : CSat g x ∧ Good g l ∧ Good g r)

/-! ## The certificate stream

A block is a number whose top set bit marks its end. Tokens are read low bits first, as groups of six
bits: five value bits and a continuation bit. Token 0 ends a derived clause, token 1 is a new premise
whose 28-bit code follows, token `v + 1` refers to the entry `v` places back. -/

def rdv : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, s, v, _ => (v, s)
  | f + 1, s, v, sh =>
    cond (Nat.beq (Nat.land s 32) 0)
      (Nat.lor v (Nat.shiftLeft (Nat.land s 31) sh), Nat.shiftRight s 6)
      (rdv f (Nat.shiftRight s 6) (Nat.lor v (Nat.shiftLeft (Nat.land s 31) sh)) (sh + 5))

-- The test on the resolvent makes the kernel evaluate it at once (a tautology is replaced by `taut`).
def join (acc : Option Cl) (c : Cl) : Option Cl :=
  match acc with
  | none => some c
  | some a =>
    let r := resolve a c
    cond (Nat.beq (Nat.land r.p r.q) 0) (some r) (some taut)

def KEY : Nat := 262144

structure St where
  db : DB
  n : Nat
  acc : Option Cl
  last : Cl

def St.ok (g : Table) (t : St) : Prop :=
  Good g t.db ∧ (∀ c, t.acc = some c → CSat g c) ∧ CSat g t.last

/-- The tokens of one block. -/
def inner : Nat → St → Nat → St
  | 0, t, _ => t
  | f + 1, t, s =>
    cond (Nat.beq s 1) t
      (match rdv 8 s 0 0 with
       | (v, s') =>
         cond (Nat.beq v 0)
           (match t.acc with
            | none => inner f t s'
            | some c => inner f ⟨DB.set 20 t.db (Nat.add t.n KEY) c, t.n + 1, none, c⟩ s')
           (cond (Nat.beq v 1)
             (let c := ofClause (premise (Nat.land s' 268435455))
              inner f ⟨DB.set 20 t.db (Nat.add t.n KEY) c, t.n + 1, join t.acc c, t.last⟩
                (Nat.shiftRight s' 28))
             (inner f ⟨t.db, t.n, join t.acc (DB.get t.db (Nat.add (Nat.sub t.n (Nat.sub v 1)) KEY)),
               t.last⟩ s')))

/-- All blocks. The test on the counter makes the kernel finish a block before the next one. -/
def outer (blk : Nat → Nat) (NB F : Nat) : Nat → Nat → St → St
  | 0, _, t => t
  | f + 1, j, t =>
    cond (Nat.blt j NB)
      (let t' := inner F t (blk j)
       cond (Nat.beq t'.n 0) (outer blk NB F f (j + 1) t') (outer blk NB F f (j + 1) t'))
      t

theorem join_sat {g : Table} {acc : Option Cl} {x : Cl} (ha : ∀ c, acc = some c → CSat g c)
    (hx : CSat g x) : ∀ c, join acc x = some c → CSat g c := by
  intro c h
  cases acc with
  | none => simp only [join, Option.some.injEq] at h; subst h; exact hx
  | some a =>
    simp only [join] at h
    cases hb : Nat.beq (Nat.land (resolve a x).p (resolve a x).q) 0
    · rw [hb] at h; simp only [cond_false, Option.some.injEq] at h; subst h; exact taut_sat g
    · rw [hb] at h; simp only [cond_true, Option.some.injEq] at h; subst h
      exact resolve_sound (ha a rfl) hx

theorem inner_ok {g : Table} (hprem : ∀ code, Sat (value g) (premise code)) :
    ∀ f t s, St.ok g t → St.ok g (inner f t s) := by
  intro f
  induction f with
  | zero => intro t s h; exact h
  | succ f ih =>
    intro t s ht
    obtain ⟨hdb, hacc, hlast⟩ := ht
    rw [inner]
    cases Nat.beq s 1
    · simp only [cond_false]
      generalize rdv 8 s 0 0 = r
      obtain ⟨v, s'⟩ := r
      dsimp only
      cases Nat.beq v 0
      · cases Nat.beq v 1
        · exact ih _ _ ⟨hdb, join_sat hacc (get_sat t.db _ hdb), hlast⟩
        · have hc := ofClause_sat _ (hprem (Nat.land s' 268435455))
          exact ih _ _ ⟨set_good hc _ _ _ hdb, join_sat hacc hc, hlast⟩
      · cases ha : t.acc with
        | none => exact ih _ _ ⟨hdb, hacc, hlast⟩
        | some c =>
          exact ih _ _ ⟨set_good (hacc c ha) _ _ _ hdb, (fun _ h => by cases h), hacc c ha⟩
    · exact ⟨hdb, hacc, hlast⟩

theorem outer_ok {g : Table} (hprem : ∀ code, Sat (value g) (premise code)) (blk : Nat → Nat)
    (NB F : Nat) : ∀ f j t, St.ok g t → St.ok g (outer blk NB F f j t) := by
  intro f
  induction f with
  | zero => intro j t h; exact h
  | succ f ih =>
    intro j t ht
    rw [outer]
    cases Nat.blt j NB
    · exact ht
    · simp only [cond_true]
      have h' := inner_ok hprem F t (blk j) ht
      cases Nat.beq (inner F t (blk j)).n 0
      · exact ih _ _ h'
      · exact ih _ _ h'

def empty (c : Cl) : Bool := match c with
  | ⟨p, q⟩ => Nat.beq p 0 && Nat.beq q 0

def start : St := ⟨.e, 0, none, taut⟩

theorem refute {g : Table} (hprem : ∀ code, Sat (value g) (premise code)) (blk : Nat → Nat)
    (NB F G : Nat) (h : empty (outer blk NB F G 0 start).last = true) : False := by
  have hs := (outer_ok hprem blk NB F G 0 start ⟨trivial, (fun _ h => by cases h), taut_sat g⟩).2.2
  generalize (outer blk NB F G 0 start).last = r at h hs
  obtain ⟨p, q⟩ := r
  simp only [empty, Bool.and_eq_true] at h
  have hp : p = 0 := Nat.eq_of_beq_eq_true h.1
  have hq : q = 0 := Nat.eq_of_beq_eq_true h.2
  subst hp hq
  obtain ⟨i, hi | hi⟩ := hs <;> simp at hi

end CC8

namespace CC8

def blk (j : Nat) : Nat :=
  (cond (Nat.blt j 17) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1943210904013864321090401365432109040081c000691360fedba80400828400661330fedb880401310feda88040081f8006112e0fedb7804012c0feda7804012a0fed878040081f406849c3fb6da01004943fb69a010020a40151220fedb580401200fed858040082a40403f43fb6d201003ec3fb69201003e43fb592010020aa0090f60fedb380400f40fed6380400f20fed538040082b40000009f043b83fb6ca01003b03fb58a0101500edca50400a600dcba20402003fb25410038c03f7254100384d00edc95040084002f8a00edc930400c03b2e441002e81e40372e501002e00372a50100000033c100edc8304007200dcb8204007000dcb7204007100a987504006f00a987304006a00dcb620401c02a61941001b00321d941001a80321d8c1001a01940261d9410019818c0261d8c101e00dcb5204007d00dc955040740261d5c101e008765504070021d94c101400dcb42040540261d141016008764504050021d90c100c00dcb3204006b00dc9350402c0261cdc1009009873304028021d8d4100000023c100dcb22040000001f040261c94100000003c1008762504060024c854101600932130405001cc84c1012006321304040018c844100e005321504030014c84c100a004321504020010c84c100600432110401000c841410000002fc1003210304000000ef04000037c1 0x401baedc52190401aced9521904022c987521904022a98742190401e498642190402621b0edc3219040260fea321904023eeda321904023cfe9321904023a17ced9321904023823adc93219040236a983219040234a9732190402321f69873219040230ea6321904022ea96321904022c1ac986321904022a1f18763219040228fe53219040226ed53219040224ea53219040222ca53219040220f9532190401fee9532190401fca9532190401fa98532190401f887532190401f6e6532190401f4a6532190401f2ea432190401f0f9432190401eee9432190401eca9432190401ea98432190401e8a6432190401e6e5432190401e495432190401e2654321904012eedca9090401a51a2a9876090401be12aedc95090401a117e987650904017f17c9876409040124edc54090401b6122edc9309040120edc83090400feedc530904017298753090401ae0faedc920904017116e98762090401aadc932090401a80f4edc9109040071cba91090400f0edc51090400e2ed951090401629875109040160987310904013e98721090400f89862109040176ea32109040174e932109040172a932109040170983210904016e973210904016ca63210904016ae532109040168d532109040166c532109040164a5321090401629532109040160753210904013e653210904013ca43210904013a) (cond (Nat.blt j 3) 0x10099f2e9d964100cffb61d964100cf7721d964100cec9932e1d964100ce76a1d964100cdf2a1d964100cd4ccba61d964100aebb729924100db0ae3b725924100cbccb2a61d924100da0ad3b7255241008c72ea5524100ac3b721524100c92a61d524100a83b659524100af2a619524100c84bfa61d9524100a9bb72a4e4100a93b7298e4100cd8a8bb7258e4100a83b71d8e4100bdcbd2a61d8e41009f3b7294e4100cb89ebb7254e41007df2ea54e41009dbb7214e41009d3b71d4e410099bb65d4e4100b9aa61d4e4100a82a6194e4100b94b8a61d94e41009abb7290e4100bf09a3b7250e41007972ea50e4100993b7210e4100ae2a61d0e4100983b7190e41009c2a6190e4100ad4aca61d90e41008ebb7150e41008b3b6550e4100ab261d50e4100ab4aaaa61d8a4100b988cbb7254a4100a9aa61d4a4100a9ca9261d94a4100a94a8a61d90a41008abb72a4641008a3b7298641009fc9f2a61d864100ae0893b7254641009ec9e261d9464100883b729064100ac87fbb7250641009caa61d0641008b2a6190641009c49ba61d90641009b261d5064100aa07d3b724c641009a2a61cc6410088aa618c6410099c99261d8c641007b3b714c6410098261d4c641006f3b650c641008f261d0c641007da6190c641009d878bb7248641006d3b65c8641008d2a61c8641008d48ca61d88641 0x40471768542a04046f768532a04046d768432a0404a43b1b32c91b0404a2732c91b0404a0532c91b0403a4b42c51b04047c3a9b32c51b04047a732a91b040478532a91b04043a987a61b040474932a61b040472532a61b04047032a761a04046e32a651a040433430876951b04042e874951b0403e8864951b04042a873951b0403e4863951b040426872951b0403e0862951b04043e832951b04043c732951b04043a632951b040438432951b0403fd3fa876931b0403f8874931b0403f6872931b0403b0862931b0403f2879531a0403f3762841b04042a532761b040428432761b040426432751b040424327641a040422327541a040420432651b0403fe326541a0403fc325431a0403fa321a90b0403bf3bc876950b040376863950b0403b8872950b040372861950b0403f0321950b0403b53b2876930b04036c861930b0403b13ae876910b040368864910b040366862910b0403a8879530a0403e2321760b0403e0321650b0403be321540b0400cac4032e5c4100cf0ef0ca3b725da4100dfcc9bb721da4100df7faa1da4100decde0bdbb661da4100de4dd8ed37261da4100ddcdd0be72e61da4100dd4dcbaa61da4100dccdc36a61da4100dc4dbb2a61da4100bdbb72a564100bd3b729964100e98bcbb7259641009bf2ea5964100bbbb7219641009af2ea1964100babb71d9641)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x1012f2db214e8101392d3214e81012e2db290e81012eed7290e81012b6df250e81012ded7250e81012c2db210e81015da61e98ec1015d261e94ec1015ca61e90ec1015cd5c21da54ec1015ba1d254ec1014a219254ec1015b55aa1da50ec1015a21e594e810159a1e590e81015921e550e81013fa1a550e810158dda150e81011a2ea754ac1011d6db6a0a81011f6d36a0a810118aeb61ca81011e6d3698a810119adf618a81011d6d3618a81011ced35d8a81011c6d3714a8101196db694a81011b6d3694a8101186db614a81011a6d3614a81010f6db5d4a81010eedb610a81010b6e3590a81010c2df590a81010ead7590a81010cedb550a8101086e9b24ac100ffeea714ac1005dd082e325ca81005d50bed725ca81005cd0cad325ca81010aed721ca8100ff6df298a8100fdae3258a81010aad3258a8100fbeeb218a8100fd6df218a8100faeeb1d8a810108ad31d8a8101082d3254a8100fb6df214a8100fcadb214a8100fead3214a8100fced7250a8100fb2db1d0a8100fbed7190a8100fa2db150a8100edeeb24ca8100ee2e324ca8100eeedf24ca8100faad324ca8100ebeeb20ca8100ed6df20ca8100efed718ca8100f8ad314ca81011fa61e8cac1011fd1f21da54ac1011ea1d254ac1011ed1e21da4cac1011da1d24cac1011d21e550a81011ca1e54ca81010b9da50ca81 0x6ea3252c1017a6dd7252c1016feea7152c101796ddb152c1017aadb2a128100cee9b26128100cc56eae325d28100cbd7a6d725d281016eedf29928101796d7299281016beeb259281016c2e3259281016cedf259281016f6d72592810169eeb219281016b6df219281016ded7219281016d6d71d9281016badb29528101682e32552810168edf255281015e6eb215281015fedf21528101692db2152810168adb1d528101682db1952810199a61ea52c10199261e992c10199598a1da612c1019821d6612c1019858fa1da552c1019e979b727a8ec1016e365fa8ec10178b71ba8ec10178372ba4ec1016fb723a4ec1016f371fa4ec1016eb71ba4ec1016e3717a4ec1016db713a4ec1019a16d372798ec1019996cb72794ec1016c371b94ec10168b65b94ec1014b2e9b64ec10188e1db64ec1014dedb614e8101496ea724ec10148eea324ec101486e9f24ec1017e61db24ec1013f6e9724ec1013fae1724ec101486dd724ec1013deea714ec1013d6e9b14ec1009b549ed725ce81009ae1725ce81009a54a2d325ce810099d5325ce81013aeeb258e81013b2e3258e81013bedf258e81013e6d7258e81013f2d3258e81013a6df218e81013e2d3218e8101396df294e81013aadb294e81013cad3294e81012deeb254e81012e2e3254e81012eedf254e81013aad3254e81012beeb214e81) (cond (Nat.blt j 7) 0x100182bb8fed6a040060a5fb61ffb5a81001826772dc9ea6b040770dc8ea6b04076edc7ea6b0407a0760d97ea6b0407e37e0987ea6b0407e16ebb87da6b0406eeb7dca6a0407bd87dca6a0406eab7da86a0407b96e2b87ca6b0406bdba7c96b0407b56beb87c96b0407b3a87c96b0406bfb7ca86a0407eadc9fe5b0407e9bafed5a0407e6732dc9ed5b0407e4730dc9ea5b04072edcae95b04072cdc8e95b04072adc7e95b040728dc6e95b0407ba726dc9e65b040724dcea95a040722dcea85a040720dce985a0406a6b76dc5b04067cba7d95b0406a2b76d95b040771876d95b040679b87d65b0406a3b6dca5a04067ab7dc85a04067fb6dc85a04067db6da85a04066bba9c95b040669ba8c95b040667ba7c95b040668b87c95b040663ba6c95b040664b86c95b040667b76c95b040737876c95b04063bba7c85b040661b76c85b040666b6ca85a0403af638b8c975a04063bb7c965a040639b7c865a040726987a95b040727876a95b040722987a65b040723720876985b04073cdc9f54b04073a6a6dc9ea4b0406a4dc6ea4b0406a2dc5ea4b0406a0dc8e94b04067edc7e94b04073067cdc9e54b0406f3876d94b0405fbb8dca4a0405feb7dca4a040623b6dc84a040621b6da84a0405ffb6dc74a0405eebad874a0405f4b7d864a0405f9b6dc54a0405f7b6da54a0405f5b6d854a0405e3 0x54c9f061a5fdc3f729e012d4f47563a76c95b043ee9ca016ff6255f7a7c862a069f24ca814214794e907621080407f8060e1752b60025d94c15320d8816a91a8ca919829d8ca012d1ecadc07f548a803f721e017ec4935275158d51775b55f35ff060f000001fc15561361383c02e9c94100ba925043ee882010fba2180402a4808100a721205c80413643e06f0fba32804028c80810702e02e80710ec011493a6c872a04029d8c01a6c873a069b254e811b941cacbfd9cc1a9f45262957d4d45407e50608c3ee9da011297bc0fdca880403b6a5014f5000003f054c03eea1e0112326b1635a15bf060a0000013c10fdca6804ecc1867061958a5b62f061b40258c4810a763180402618dc1060dcbd0bb99a1f583ee98a010fba638043ee992011aba64c92b0500a75328042a14ca015f856c0653108069b21528109c89bf8ec08880065210804190842016279854219069b1d4a810a75428056901950c601984310907a50c424175c843a044d8034ea6c853a042a000ef331202988420172201fb938cd8449d59429d8820100a762204d8d1ec02e989014e46ba0ea0fdc73804eecef42994ca0100ba3260429cc82019853209049c49e7a54c824107c00183adcfea9a040060e6ebfb628101e8b72ba62c1001835bafed7a04077edcea87a0406fcbadc87a0406f9baca87a040060b6ebfb5a81))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x57ccb00ba87404cbafe98a058b5c8c031d88812f20fdc628040061f418750a00bc5b00bd0a167c00653200429ced58f43f87953063902f82fc3f7292014a6a4c932a040250c8c10ba762804a065432806ebf71e811bb66d0e17a76b962f2a9b1d52810a42108042e990a01426531a04077c6f86aa0095303051ed3e43bc29d886010a76108043b88594c2815600ba2108068b21868100186a0a957d0aa62b061881b597756f153b157f40254c8c106d0eb00a7602046c43ee982010018a6061982955e429818b0060f81a42916d55181cd695bb51c41c1684777120b859fc03258d8137800c76320495a75a90fdc728041a00321c8810684734f17b706a0018a1062ac2896881ad5f003258d0176b0096303042a18c20167700963130418b36ba2b8061dc6b018a15f05b63702a237e0a763080525a10fba70804181200a87020402a1c881469d30cac15334697677ad4990a4c6c14e19314ec10764308053009430305300c9434047900061c81832071565072061f0182a0705a1073573715b552bb50186e061b15ec684afd5d43f720e0173463a5aa0b200c9830049d40325cc014b04b20a87328061f258e8136c4b20a863280574a757107631080500fba748051a7c964a05d2a0ca814f707421080590a546c10a864280619324ec1076431807950c4241431950b046ca1b250e8101ffde 0x10ee1245e263e217630a042a1c86010ba72180549c3f4186b3710018f5134628135064fd8d17f046f04fc6fe568063b5c0fd5744b24b40aa0b72108068b1d86815706360b20b10018f20a9063a84c04c58944c998598dbf5fdc193c0f50fdca380582600f50fe630250929f254e813e50fb0ba763804197c7a25ee06f07a7602c1c18c85b0ca3c762a0428c2e8c8201a2c951a04a326510a047c3fa5442410018e91285fc129064cc8e03d98a018e10ec0ed0a026c63a6f412c5d03818667ae0a17aa1ea00ca8510458a9f214e810ba85380419dda450f1065cdde5cdc03218c811620fdc638041e47a68b19468100efc193e77772176c853a040298c8810a6310805200ba32404182132f073a2c731a040062f03ed7bc3f08fc02614dc1064948a83a17e818b30be0bf67c6ba0fe0fdca2805f13c0e52236f910506a7997ef183060a41825a6c832a04ca00062e03dd7ac3e089c39418b00bb0bc6b77438c3edbdd9e44e88842e98c60100ca63305a553b59b5fac2e98820173a3ee0653208041ac8dc18fc0f60fdca580448dca849910ba76480419227b96b32f30ba6408044883fdca848e9b1d0a81a6c542a04b0fdc7680466295324ec1c54d93b042e950a01bafdc5a0403e2984320907a50c824176c843a048cc000dc755048cd9dddd4e00e1e863c0ee0018a264187a0e00e15b50e25f1) (cond (Nat.blt j 11) 0x48ec32594e0101a852c41940194c8c1654dd8ca810b9732804025d4d01067c819e01019e41ba7662994e81eda6549048f53552cc04aa007632405250685d009865105ac03258ca012633f30ba73280769f94ec10fda72804c00da9660769b94ec16a20ca6328046b8029d94c12ba6a6061c05c06adf1742603ea63c0fda878044d2dff71a8117300eda8507b6a1964163413e0fb72080761b94ec17705e64b600196d479007632205a808d82e1cca015c2dd8ca010fda64806dff69a810fb7328050e418636b9009654304e911f8000017c100e5435045f4bb85ad190032ea4415156992a54e8117e67200193a065e85e41932063dd9b45f44f45e05e85a019a41646a92bd6750f1069065f8183d7637356ed6b32350098503051b0df818059aebf722810b80ba8708042ea1ca010ba8738042ea1d2010ba8508058b97f959158849d1ca1f25928153b00a86510418600ba720805fa56d4f969f18ca810763208053128129076420804d1df93f95082413a92bdbafdc6a061f250e810b8432950b04707643280402aea7f96c10ba6328042cd8ea54681a64c93b043e448448848cad29b250e8100182c73a37c0a9310807f94c8241ba6fe5b042b299354ec10e90fb0ea0fc0eb2ae017ac187187c932a04dd80063e896ad42d7fd063c84e04e58b44e99a5ffc19640fd63900ca8630455f85e8 0x10b90ee582bd00ab307f88e5d2a4ca811f22202ed1f47391f52270fa1ba002f02854a02882e1cc2012bd01be81aaa52a0be00c9530043f714e01061a0b0792200b30b10a007a07807b06e065a81a6d068ec7f43068fc8d42e01f401950d4107d2b90b40b10b55334ed76d001fdcb8b902c020022320b5775002e0c33e0a10fda74805fe5da59bd0d54bc51f322e1e8a74c52b047d4b887a5cb82907a9e0a60a71eb0fd8628047af61b952c10e6063980067cc7e82c5cf49ddc8cb84dac2902840067c82c8187e707e41a35068cddc1cf02c11c9ab002a54c01060843f694e012c32747200ca863804d9c2801f400689c18ec6e61f1722068c41a74060e02b84b87a8894ae81f01f9cb85eda7659047a83f69ce017eea7c963a059a4016c00a762404c9c29c8420106391fa98d18f85d14b03f61ca016ad1753c5d9bfc0068a402194dc172f7e906898294029d954100a875104029d51010a7543804036a15010ca85380402550d4106e2623fc6fe13d0a76438059d429d0ca014ea3740fd8748042e90ca0100fdc840693218e816f001aedacc1a631f0000006f041c819e706784036a60c17b500ba97604183e00fda94059842e9d4e010fd9638043f660e010b9753805ca41831a97521904640f328061c02e1d4a01da7e65b04ab2e3f69e8147b0fb83280400fda638043f699601060bc186b)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x144ff407b02e50f80fa581834062b05b0a2c9126426eda6219043fc02e1d501985a62b04d0b852180661698ec1527631a07b698c64101ea0af418a40b872180401d884010730b87208043b43f6a52010ee06c060e01ab116006e00a6535041f81bc1b82e194a010b8532805b060cc3c42e1d5201143f65d60133506387a9884241ea652190588c901df03f661601985a43b05f99ff81aa106a9c182a0fd972806a5c842410e7a97540906a5d50a410b52108042e1502010542108057f5dbc3f7216012a17258e8185c964a0418f6a964219042e18ca010b8642804187f060c48e0982a50c4241ea431090617250e813e601fa4be5d658ca81063b000075324042dd4ca01007520206a5948241ea6520904ec0bc807397650fd442e54ca0166600b97540402e6150100b985604025d4cc100985330421d4ca01209bc1d94ca013af008653307b6994e4100b865404bc2e3f69a810fb8728040069a01a2f0d8e42a54ca0153a0ee235231060983b1d886b1cf88c8994188be82dc7bc072b733069994e43b5000c97340403260d01069e8192f062ac183d00c95340418a0009730304025cc8c1009531605de4c9cbf4bed19418e9062ec18b9209808a9dadcec2f46f14fc300c6323040068f81837062958a51e41973226069d0187b00c5323048ad2c98aa4c6810fda62804895cd81a656aa0e2226 0x163d063a4cc818b94a31b9473331063942d94ca012704a6061d018a806dac7a83edd92010fb76280403edd90106485595cadcdc3ed90a01068d96c3b6a14e41062d51cd4d4ea4c84c883f69da010c18f44e82a70fb7528041aa1065ccdb0006abc19a000fdb710418ad0fd7548043edd520100da757056a8d890f369fa56c133300e95350403a55141068fc197706794d949d49f8d9802ea1581a54d93b049a0006ac1ff9ff02f018a400cb951046dccc05886cc1b2800ca9810458802ea558132c1630760ba5328045941f819760670696f234f065b97f97e803694d41345b4b062a4186b0753208042cadff696811ab141d50ca01ea6543906a5950e413a246002a50c8241ea43209057ad1ac0068b01a3052a6bc01fb44d44dc19316e71a90658c4e8196b0087326041b3b5d7b803698d415f10087321043f6a4e0100da9810403f6a10106bb84dc1a03ee1d6010fd875804021d498100875360401d484c10ae07a06da975439047067fc1a23068e403a90d41d87ea3b053ec3150ca0143e069d61724ca8100dc8500407bb123125128064e580609c183f06ba06f419c1a402dcc9016ae00b5424055cf23f68e814b0064f83f21d60106906a7b306b063a4198187b2a22aa06c06d06e43301ec03f25d6015f27f68e8100d9735053c4192d067c5a846d4006ae4dd0fb81830079225d698ec1) (cond (Nat.blt j 15) 0x419792ff23806f8818eb0783a8064bd3e48bdaccff138c9d81cc1bc1dc9841be44e513844f1a02e60ba621804f800299094100da65507b6990e41006420204eeda5439056e7a550c641fe9543907a55082410642f22e7e953109042ea18a0100ba854058a14c6810700018f14ef064b4ae418ff4bb3794b9065acbc48a81bb4062f41a9a94fb92d49a01941840150c8c123206ed52d84a7b6a18e4100a86220473f44be481b02dd90a0177f064e56b42dd882010b64328046628430a054dbb6a10e41001bc18e84e606490ac018f64b23704b006588ba0885806eb418a23e54ac2aa3a6366a6c954a04d9ba550c24144bc4f801962064ca9b24ca81066c5ddc2d90c20106aa818f65763b00b6210804ec1cc42dd50a01064c2dff71681001b7b06de41ac18fc3bd365369061e088881c7e8026191c100a96420400ca8648052b19214ca81640065062e92e018f62a2120063a1290d8928819342ba1f306df418a64cd8c18ea4b41ea66e3b747e23138a1fcda6e95b076a3a56c14341391f24a83be3763363a12bf3379854319050d563b100a76420403f71d0100eda7505a73a064c019205cde8190c4201d75e93b04df01a780199402550c812b50c7543804026151c12a32a1589f10b001ef00875430418fe56aeda854904ac11ec9fca80ec52ccda69b210e81003bc18b7511c419232a91e2 (cond (Nat.blt j 16) 0x10875428042c54d15b81ab80b865380432a92ad6fbb7fea5a041aa6001a770629c3ee1ce01ea6541906e3fa9a81001bf8065965d6992c1260064e12c8006fade6da00dca83041c763f1070b419685662a806aa018fa0679836a14e01561852a91b043faa1e0100ca87204fb018fe14197206cf01aa052c4e029ea1ea836a19201482842d084201068e0bf41a2e07633f066b9888d813897e031950e0107706adc006dd4032e18415390da8738041a660da87480436a1ca01064f01978067881abc07085ba9bb0ba86e95b061aa54e811736a0062d018761270b7320804b84ba8183106bcc19bd4e70d7e579470b74328041872007f3a5504241006543004c99042810b764380419e30036a18e01477068fc9a80062d8500fdca4043b8fa81bf4063ed4b7f6a19641434069b91f87c878b6a3e56c1068ec1a672666bb009b85c8193a201a6a069a03f6a5601062e4f98fa018f75294f5525069acecc8ed29c1d07bd0c4cb0fa693214e813ff0fda438048936ba552810700a65438041a7d0085435047bd6d0016b064cc99c2c0eb81bea065fc1961063c53bc19354eb32542207e3ad4ff13e4e9062fc8d5727c0660ac1c02990d0132d3e800ba64404196f0674292e53243a13a232e2ed2fe2fffe95309041a20426530a04c8c2e908201001802a818ff4fd064ecb9c594192d4e93a74e7 0x10fe9858047d08a54c87d419761fd0609089800672611f7067b4e067f41ca007298cc46654a32b0418720b54218047c598c01d08481974a32b0400c881506ec81bbc5003a98d4132678000b532404206bdc1af572d5210151d8ca81061947f5abc1bad00c981901a3c6819e22be00765200402e1d4811a7067233065c990fea938059233066dc19ef071c81c7832700976500402594d4100965450659690ec1a96542906a5948641965a32b04025d4d410097525041ae806ae01ae22f532a2ccc01a262003edd5010fb52180431f21ee1e91730fb72180401f206092e3f71a81c64da3b0402e61819fda65ea3b041b781e81e6ea6421905ffc016816a2ee00ea64506dffa9a8100193b0fea94804f000002f047ec1c3a07180bac2881fcbbcc0689419e55a90075320044f47b8ac0029950c14eb2e3737195fea594c64113f0753108041d50c60113b1e413e00ea54504b8d80002995141065d52edcf44e7a990c2410754308040064802e5d52011a81ee4e9177066940063f819280750722e2072b9843b2be070b41a22065f818b027427558c2bd2d5f09d8321d4a01087543804021d51014e5063fc1af508743280419a0067f03f721201974a63b04186200c9842057a661294ec10b8432804006af09e8672c4b620ab80064843faa560106ac8ac81972065a08e5ba018b2072a2a5508641))))) (cond (Nat.blt j 26) (cond (Nat.blt j 21) (cond (Nat.blt j 19) (cond (Nat.blt j 18) 0x10fea658043ac19f60f7069902941acac5513f13c50700a6435041b730a1073d802ea5c4100ba756047d81a7300ca650041a41a7423f06b073e42d05a80150848107826006f0019e2068f81fc1941a6e06ae01ae606f801cf16fe0b8742805118dec1af97eb0699c1b6d6b907b0730b542080509d8c681427310a07a98c42410001d8c80106d8c19b506d9c025d0d417746ae00b43240570fa954a63b05509d86c10b9542804006ae4196906ea456f1001a28069801ce300764300656990e813a80b874380428c1abf06dedefcdac1b39065a5d9fa99042410b5320804c9d042810019ad0b00a1068a41a90276068f48a08d49f019bb5028c9f41a3936d0ab233068452181ba10e997a92c106ce01b763657ba3660019ff0c76438055a95999188e5d7190e8106dcd8bc0066a02ac1f01a240652c9c41a38223230069f8c8019019b63c19fc068d01ba6072dcda0df8a2ff234521760b040325d4015660fdc7580545616ad06196171d8e810b5432804392a6150e41a6542190432150a0100197f069ac2881cc19fb7002e5d581267068b9900c9650043f719601069c8bd1800a6525041c49ac884cec1e47d86f819a900fea94041a26072bccf87dca005421304506bdc322d062101bbf0610b7621804e06b0018879c8c419d9dd4bc022a7c1be622178cc41a40069e66168cac1061d803261401 0x1066d11b80073901d3d1b01ad06a9d785590fec1a6d6b51785634508d0841af706cd52eccc01ae96a33f406dd4206acd5061e40074dc1ce3074f01b344ba1af1ac5633fa069b0cbc1ae86a23f306a997801af62336aa4a26b4177562410881da33c03aea44100fea95041aba06cd81c3206ae1dfea853905d853a90b0402a14d415bf57d0fdc7480528a0c6a42c14a64b82dd8ddb2152810b76418050594c2810b741080419b574c831a07fa4c4241777001d2e072d46845f84b58567569535075bc1b2606ba01a786aa3ec4ac4742255b2068f81b2a06ab99f0032ea0413206a500a8756041ab81663f03f21676725323e306d90183e4c7e86ee152a4ec10ce36a17a4ec1001ab9623064e5d214ca8100b7624042b041b906bc5d946b87807cc8590c2811b042c728531a04000764230402dd91011c2dd082014a9426310a046a800c8532805cb9cb214ea46c11b106b9c6bd2942dd08601064881c60565139ea852190418bf01d52a4ec11ec47ca85e94b041be2001ca3067f419f50f616a1670748839c1a6f2e214032e1c415bc067d81a782a926a00c9852040325d5012670019ef0e3069ac19fd0fe073f8a06b943c859858cd9c2b01c8b2b8220069f418c8301d1c06ae5b3a993a8ec10edea6431904500764200418ba301ab4527431a049fc1c31217430a0418ec26c0019e9069d42f5d) (cond (Nat.blt j 20) 0x41b2ddca6549041ba80fdc81804b33c00fea650418ae97a653a065ce986c1067a803260481242c421cc420198a631a048fe6310905fd003994d41065c5a8472f4073ec0074b01aa6656e41c7a076ac7cc7c01e24069d870ab66606a801b7e0fdc828065ca986c100c9822041925982a61b042e084201001a7806a8935b3076941bfe00c9732057cc182b060bc1c73069bc1ae9068b41b01da6069ec1b793c1af10b8753804bbc1a262fc12c00b532204394182b32700b432604c9d842813281b2069d42ec3c88fea641907fa984241985a64b0419b40b98528054b21c681852a61b0446730075a706af81b6e62a62652c761a04381dc43f714a010b40e66720e7001a67075d81bef075f109c5a4bc01a2112d6e5a965419045f001d4c8815fd070b4f900075a01d63073bdb1bb1b856f076ac1c6606db01ab26e4426397b01a7806d90f71b810b10b468c1bee56e06a80c1b70709819a81a0259804061d1db294e8106ffd2cfaa3e56c15ee001d61075801d65073b06e06d41aaf5e9655b108c1a756bd42a06fac1b612419a50718c1b6960b310a41da81a056b069f46d0663d060b46ac1df16e10708c5f45f98fc192500ec95305aa81c3c1b13fbfea8659041a3b4725eb469851a90b053e5cb214681001cf3077b06801bfafe9521904186b1ac1a486a952a04bd41822063d81a361a446446d 0x14ed067ac192b481d90860164a932a04667d6e56843774fd079cd3dd7e5800dc870043729d2015c1da83f706cc43f1795ec52a80074d13e12e81ab806cc02a18c601001920073c81aec4ab73a073c01abc06ce0ade1aa4ca815d50dca82804372a12013c02a6080184a932a04db4e0b842180401d0840174b821a0402e1d181001dea0788c1d60063d81ce806b89285cc01b3c06cb91fd2801922075b01ae46f2073b1ec92f018fa073981ab206aa97b91dc1d3c5f1061e17b41b204a8078b41d38060f9085d82c1421650b04010840c11230a96428056ec18f4643950b05906542c106bf83dcd881e3e87a932a06086542c10ba821806a324ca810dca878041aef06bc51f832990601001dbd0759018e95e146a5e447b06c9d9841aed06bbc2c432a18a017347ae2214a20e1748632a0400659819f4065e01928073c01bbc729510a041a2f3390018e4071c018ea0054321050e550a81071f803e55141001b57b55251a818ba062f81b2406cf029c1e68074c01d204a6101b7c0ccc819b21c85ba16666c66a07f7b400c8742047e81b77001ab006b5eb06ce931d1a018b8073f831d8ca01076f02912cccfbfa98c24100c97220599d598006aa819d79c1db93d0b44073d01e620a1066b12b7fa8c82417ed001aa8074e01ab20655e5076dcd42b00a97350519c1f87f87ec2d99d59c41aab63f)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x1985430907e550c24176a854a043f03aa18a01a86c95b0437218a0186ca54a041fdcd40069801a6a075b215324ec1001b36681ef06734f6079ac1e65074d01b304b9314341964076d8206fc01bb27b43fa23336b7ac36d001b3567206ea41eef079901d3306cbd2e0b4cc0658c1db552b070842981b636b9079a8a071585d402a5d14106ff01870a942109049fbfa990e41a6421090418356e96eb0c9642804aa9643090402590cc116506fc0ec21f250a81001b3606cb01e6966906ee01ee6078ec1d2a06c992bea5cc4241242e1cc601064d01d7a3b31e406df81938076a94801bf6241e3006ec11e51ed2d402a5cdc1075cc1e81b376ad078f941bb06084182ffea642905b81b8818280dc8758065928cac10096425041ca100976270418683b55273a6001b2d06c941b2306cbc1d2106bf5298032a60c1078a01e314e219bb01ba807d06dc8192c7a0060fa5e990e813f007694de48a04c88a8de02e5d0a017f40b9854805b1b1548732a04006bf41afb075ec1d75075e51cc463a4bd078b01cfb064a509cebc1af70f87328048852d9ac9cc3b5950241001e3707aa81d6e0779fb5484241075ac1871075cc1929075bc1af707acd8901e60620073ec1b6706d841b33062ac193b06cc41af50a96328058812cc1b12c41b3a72476206ce12c81cfe073e01b6e064d1f901ae4631950b041d7d 0x41be55376f0077e42c41c6b3a8060b41bfb6b85a336500643240418ee0638801908481070853c81c7d7f57bd234079801ab306afc1f31077cc1cf3ba9210904ecf617a4ec17a9061b4186300854250615324ac1985420906152a4ac1985210905ef9fd818f072c75c832a055320ca8174c832a04032a0cc10a7521804183f007420205daa0ca817bf063bd5adca7c532a040079fc1981ee006ff58881c6f07f070e4dd9a994f5fec1ee207cccc7b5241eea071a418bd06fcc1bf13402550cc1071b1fd9f91baccec18dea088cddd8801dbe17900fba7405b70cd82a150a01b7fe95a06ea3e56c1fe9430904c91ba86e94b042e8ac81d7050007ac1e06eed9e99f81bad075d42c02c8025d91c19742109046c41d559cc9deec1d71070842c41a7f0668cfcc6a006c1d720ad07adc1bac10395421090418b15653250668dee41bff019075c02ac1eb506ea832190a010be06eef73fa628107ac41bee5f307181af431ed76a2f8062b832550a0156106fec197f001ea707a941e72559c59d41ba4075b029c2a4cba6108424106d0709cd91fa41bb707c87b2150e412802150cc17b77b5070b4bf41c351661f007ba01a6f076a6ea4c8241076b95b858018b2a7c842a05edea1320ec16ec76a842a043729da01001e600628cc66c12b12c2ed070bdeadf841ea807be5de4a1ea0769458150ea42c1) (cond (Nat.blt j 24) 0x41e22078d819747db901803f1bbd8e9df01830064e9cd98cc1dfc37367f001f2a07ca01801cbb0730b8071bd9d01def06fa5bd01c25577730078e43c41cab3e86f807e941c650718c1869060dc18391f01f620182777b00dc874043721d201637507a01af56ec077fc1e330b5104c43e6a1724ec16e00ba854804196f001eec0ec0b307298f8dbcd6a81c36770077901932060e81baa1b576ca32a059e09c0007ba81f2307c841b19072d02c41c3c060c07a47bc1c6866d077a01be26ed06ff95c1ca41e320ea07290f85bc56a01c3407cac4dc1ecdc9f907b45074d19dc1df4008530305cb41def0609d9adb98276d0778418371b2000372a1010f10646b9001eff07bf43982b41ca0761070e018283d5077901bbe0c65328041c63668132070bc1d8db5f8c3718ca0100c643105ef47981941cad060a402dd908100ba646042e9086016e7070d018380e76e306fd1599bfc1e2826536106b901e24064a0193076c832a058829320ca8100dca4004371d9201079f1d906cc36a152010ca8548076a3a4ec173d187001ef107bbda1c1ca20bf07f070d8863b076d81bb06bb06fb14f9bdc1e200b8071c8ebc183407089afc1f6c0086540061524cac10086425041b01df9077d46ac18fd3360608d25f673964a832a0437299201001eeb07ba41e41c30501950860107bc98d01ca1076bc1ba96b4 (cond (Nat.blt j 25) 0x17ec1c18aa527641a042dd50e010b9752804d9c0072881f6306f98a843001ca107d881a3b068bd79c9fc1be52a0a964109040071edfd41c7f074d41ceb00a6413041a3806f897900734062941cbb001f2c38eec5d81f390ca87280432a1d20176376506cd01f71731074881ce41e30b65428041cb5077dd79da9d9bc1877061bc32a10e01078801d245bf432a90b041a390698c1def077c6152a46c122fdcaf94b04195042017ac76ca43a0419ff841a90b04371d8a0100b6324041bac3bc001f380e6722077f41c63070cc1bf75a50097637041e685b4081ea0079f01a36068c01c705b506190007bf41ea40fd0e4072dcfd1c916ec1c6707f06c0739cd09e841c2d1f1061ac18754f05e3072a418630649c8881b231f60798521f40627a5001f350e3723077e81bf46ff070c16881ac02590c41072ec1f41ce51220fb144f44ac187300a9840041ca8849532a059254ca8112b063c0007cc02f81df506fbdbe81c2b57d070ec1f3a0f707eb5f8c2077cc1ca30fd0688c1b21122475001f2f0bd6f9070a9f88187218026150c1064072fc1dc3d41fa9063fc7e820789445bb247b88002ec183a072b81f350f406be01afa27900a874205a803f41dfd6f073763b060c4007cac1f290740818fc1f70f20b9072b1db41834060e81841cbc0f9077c01bea6f5070995e1cc41e3a07ccc1fa6 0x16396f97e44726fe7ff181e73075dc1cfb632063a418270710723b4076cc9c4a1419b906695b8d0b56bc036a1c0107cac37221bfa54c6412c1871001e9daced41b7e27106bb81df40ec001f77079075bdbd58b81daf7e007385fec1d3146e06395df98d41d733b0079bc8c372bfa6c1301cf46f907590ff818a4061b81f2720342827509da4ecc1b7c26f06bb01df20ea01bf41de7289d49d80076075b81d3e7be428542a91b041979001d0490019508010b85428041b7e3f842226a061a01d3a6760ca53280432950a0106fd150ea46c1075fd0e419f7531a90b049a000c200507dddf7a37ee072d000719c1f693f81b30c95328054ec9d41cba071e14c41aa062653322076f5fe7a1076542804182d063846f80071881a01ff6073c9a77f53207dc41d66072d81c70073f81bf6304bea5d08641078c45075bc197d281e35072c4dc018bb060ad6e4206fe515fb4f5069bcbe41e2b0699c18e5001d701f10c8643805fddfe4a1390096413041d6a069918c8ac17e11001c6906307db09f4021d0901060992cc21c84201074f47be5d2986c11e1528741a041ae74ed01e070e01f67074f01bec0b97438044901e27072ac1f6c3ea07fa41d65065cc1e2b0729c18212a47ef0c9643804c281e20062e81a3a068f0bb8790aa13a802dcc98163f0768485ef075b58a42dcc42010dc872804010c40c1)))) (cond (Nat.blt j 30) (cond (Nat.blt j 28) (cond (Nat.blt j 27) 0x10ab064e01932499801ea2061c81874061f18e49d19e59d01d3087c953a041aaf0a700b7322042901e246e2001cb70bd241fe6076ec1c6962d00a9755041e766760054322057f16fc1e7d079ec1933062e4321d4e0126106ab019e0072e0187e2fc3e0076d8fd613254e81975a61b0437210a01428751a04007ecc1cb1069081b1698b801ce357c67157e7ba7ec66f072f4192d5831c18670187eb072f03080060c4a9000b259fa41fbb66c0660d588fb4bd023ad064a93101864001cb707ee81a65078cc1d3707f80d954f81e39063fc1a715330618c1e3706ad54a46b86b400b0072d819147e7073f9a801cb8074d81dae07ee59a81d3a1bfa9952411780649c19e53aa44bccf881a4bac4fc18fd065f7fa98c6415303264f82e906ac9498bc54f109d8428123b062b48e54a1cc681108941a6200f7e2074c41da907ed01fba7c1f7a00eda63041864060f018662ce957f13fd39c52ee64c0642e6065e0c88b94c8c18ae0dc5428041a3f54c963a041e2aa963109058ecb901db9002981cf4676075b01fb5075a019ba26a590c6411725390743108041d6053a2b4060c94c81b2206da3593a8ec1942a31b07fa8c4241001faf63a074d01cf653e4af063c12c40071e437b6074a45e9d001cec66e0758019b43e3167065d81830001f7b07d0749d107db1e881d73074d41cf9073948d018e106f 0x1341d3d00f301d3e0102e000f066880381d6900d075b80301dbd00b077e80281e2500907bf80202838009765504018283606080014283d0040a0f800c1821003060d00081831002074940081ff8001ff507df03dc18c50653f4073fc03f72941060b4c7fb0a0dc1d3e065c01eac07ab83a1ac8187807ac85062810b81df02e8728438070d11998991841abe07a80ab83d52c01e3e7760f4a76e95b0773fa9e81001ff107de03cdf50182a060b1fe01df5074ec196d2aa6af061d41eaf074841ee9077b4b95c941969070c5ad9adc1e77241d7d07aa41937dcaf95b04aac1abc06ae81ab8061e1543600b6326049e92ad0b01e39079843bc371d0a012a874ca53a05a901ca70c1ca5439077eddb2952814373400054320050c41dcba4007fa41f700eb060881d33061b4af5fc1a9c1cf906585ab81e6f0a0b17065941ea76fd6b2073edabdab41af506bdc01d8c9817e9081dea11042f62b067c800e9070f58aa546816ec06dd8007de01f6c0e707f95ff9fb1a8c1de1074bc18692b9073d4193d6aa079adaac1af3007432605edc282748196007a89be1ab41cf600cba61041de7071ec2e990e01642a91b041aed07ae41d7b7fc06acc1927427678473071ec1def067fd0a50b01eb5062e5506a42c10ca5438040072e8380c0a1a81faf67a07fa41dbe074e81c6c630158c41e7a3f2101eb43bf) (cond (Nat.blt j 29) 0x5fd5ef5cb9db01ba92e006ecc1e3507ad41f61432910b0403f654c16c1a2107e9c19ad0a099010307afd4c45d81be906de614b246c1067e819aa001fdfd418eb063f419819f9568001ee9db656c176a843a041fffda8e94b0400740670a2941b81a41d81d41cc1dc1e819b4074992e81aac07d881e7c07db9252e066a019e62b023007cb0752144a006420004a07be41d2707e84b30025504c1079f0025040c1842910b041e726aa4b5068b019a84b07ec73a842a0418662c006816a074812d01aa607cf01eb2071b028f00a3b94901ee60b76318045a01ae306de41ba306b941ff807cc7617a52c1001b01ac1941b41a81801b81c419ab073f52c41aa307ce41e73065fc19bd2a72272001d8c94107bc01cfe00b7634042ea18e01079c8197e6a20a8543804197f985410905f892ac183d4a60dca738041c7d001941a970a1d5e6419d8066913c4707bf01cf64aa069f01f320a96438053f41977066d49fc19a5006320205bcc1b6e06de01dfa07c92a17252c1dc7f94b05daa14e811397bb7aa0638c0601844e9d064060065f81cf04a4069d81f2c0b6543804196907bb402950c010dca438041ef54ad065dc28e50a1f81ea7a4c742a040329d04106fec029d09810ba7428053b4196f079ed9c4029d880107980031d51410dca628041ce8a6c753a05c8800d1079f0014282200912c061cc0 0x10a4e55bc6d019ed068acbd41cb707ccdd07396a1324ec1274067e019ee5790ba8648041bf10699402d90d01079e82dd90201648210a041d7ea82c91b041fbf002cc2e06b82ac2d42982a428c7062a419f207bd8293406606ee15a0f072c01f2c067981a242ee067d028a123d0feca78043fb21e0106783b214864176a852a046ef2a3a56c1072dc1f61002bc2b82946a02801ef0562241caa07c990072c81829067b84064c019bc20a7ee26c00e9435041d73079fc1ae3072cc1f2107edc18ef28be95421904c0698000a80ac0a20af0ab07d0a007a1a507e3418260729c1f2307bb54fc6066d5fc019e90a4add07c841aff0a0d029291a40728c1e7323407bfcd94197d06dec7dc3079f418ed201a63063b818f007095fc819e1d54e93b0418b8065d0007607e07b0781a307c07bac292753d1a2072848c8d8c197b06de41f3f072941efd063d80298c90107bf81afa06fe1fa15a419be0638818e4064995b400a707e0a81a1079067941ee90a49d90728c1efd06bec283053b00b6524041efe201cb00608419e6064a019b40ba760805f9498c1d6b079dc1abb072ac1faf0639c02d909015a2542c91b041a2d068de10b246c1dcfe95a041bf307bd7613a4ec1001f828028c1dc1c028ae07f07607506d17906e066c419ef2b9066fc19bd0a4941d2f6d38d4dc1ab507d941f6b4ef061066e4a)) (cond (Nat.blt j 32) (cond (Nat.blt j 31) 0x1146003fc7e43f848c3f44801a3d068c41a6f3392b9201a330b607e8deb81c237d6a96881de90a0a419cfc5ff418f46018b8075f41f2922a3f34428a60a1061e80214c8815ba0ba83280569ea0f246c107af81b32628310a0569e550c424157c728431a056e01801aa5003e03c428a80f70f91f20fc0ee0eb068d983ea7f6068a81a68063b51062c41d7607c897a57ea9dae56c12732f95a20065200041e01871068d8c0086530041fab07de5790d7a4067fc1b7507c94183a0ba54080481419324c1ffe852910b06152442c174a852a04aa4e003d03bc3c47a83c01c8186b068b903e27ee068881a602418a9075b81efa060d403729c810a1d8024c40c13b807fe0c002fc3882f028ba276060fdc067ec2ea14a017000eb0ec0ef06380bb41b41866068a54f1d2a14e812a25293e1003a43b43a878c3802f01a2724eedf9c18be0dca72805ca94c6812e906906188183d06491dd81ef774a532a06614c4241081ea727d5a95a5015b8eecef4ef000e40b21bd0b91c1941a211a94f246c1069e01c2c56e4f707a90186256c006ec2c82e028f00e50e20b40b70b0067fc1f23072f41cb90a5855d41f270a96318041c9b063dc19ea4c1a02867341f34182801f767fe76a532a0419efda5e93b047f81c26236a52c91b060ca442c107f9800b90ba0bf0bc0aa1b5072cc837507c84e0630a1881efd 0x100b076b4028588025d44c10091600097503040204cc1fa8008135068ac01c1eac00607b940141f2c00407ce400c28320020a5c8013c13923613212f0be062dc1f2407c5818b6069c819a118197807dc03571062f0197f0a7642804a004cc4bc4b04c04ec1e94062d019aa1019ad069d01972066e01a7a066f0b8c1a785e5065073c01c7efe95209075dba56c1004dc4b04a44e04d44a88c44d04ec1a770774418b1066e41e672e0069b42e418b2069d429b907fb56a0f47356c24014c40c10a1a10a9d46810dca4280435be07e801b2a773a4c953a056806cc1a25004d84cc49c4904c84bc2d018ad07be81c8c062b01a68065dc1a72066d0aec19a20fd07bd01b680a6432807fa550a41065bc1a22004c04b44bc49c4b02c42d0c8201062a41ef606e2018a806991d95dac1a6e066c01e3e069b0776a00b6431042d0c42010b63108041f6507cec1b217ba76a060c90e9d46810a0f0012a0fe0fb0fc07efc29ab069a41a430628c19ab2b206fd41bfb1a9067ec00a5a41eea07d817b0012612712512812b0f92210698c1a6506700b76220402e189813a35b0063f829c18a0068dc1a7533f2bf063e970a2b0e00ca853041a3806c0bb5a707ea01dee7b30a0b81c28070181d3407ed01fb6dc8f95b057881c3d53807dbd6b41ee506ce56bc1aad06abc28aa1314ec10084320058a10c681107) (cond (Nat.blt j 33) 0x1a4c963a04023b84a963a040128075b80127075bc0125075d800f50769c0234077b80233077bc00f2077c80122078ec00f3a62c51b0400f642a761a0400fe07a8800fd07a8c00fc07a9000fb07a9400fa843951b0400f8643951b0400f607a8800f5842951b0400f3067f400f207a8800f107a8c00f007a9000ef07a9400ec07ab800eb829531a0400e90bc629531a0400e007ac400bb07ac800bb53b007f01eb4003981ee1003950dc00e4831950b0400e23fd003810a544281002f8ca544281002c91f801f1426510a0401f507c9c01f407ca001f60608401f507ca801f407cc401f307cc800b507ed400b40a08800ad0a1dc00b20a3f000abfe531090401ef425007b8fc801ed32f007b0372a0e01006e94a801b61a1001e418200079cfa801e60fb007942b801b44f4006c0fc8007ac81835006c4186b001c8186b001c419b7001bc18a4006e41934006b03ee1c601001ac187b001ac1879006a02e1c4201001a0197900aad0bc02aa062b802a95e400aa02108420100a981977006bcaf400a5ec03b65941006b003729081006a002a610810068c02ea4cc10069002a60c810029b127b01f7a70123a700d00d86220402002e508010104a2013007510004027000321000400c293700cb9210400c1fae0044c1de100426a0a92108040149a0196700a16c073ac02c1ba200b071bc02c1d62 (cond (Nat.blt j 34) 0x10b832080419790ad0eb13b0f5002bc4f02b82b449c3fc2881d8df3d50c8241076c81900120141d6706d0ab0ac0fd0a0104a02841a7f0e40c2a41a41a1be01c83e819775f00e80b84208043bc2984cc00f913f0a20f832e070002a43edd0fd0700b80b20f706f6f50660a606a8cc0e10ae0ab073284983942b03d04e400fd0e5062143f01bc61321374c4063d002990cc10620ec0096435041f828c6a01aa00b50be242ac2a01c071230e2203c401a50fa0e27c2a50ca0100b9431044b4b1320f706a00ba433041902883d167262438a90f146c11a30b00aa0ef0676ed781f81a7b0b91029828c1ac2ea1c6010fd0bc82a531a043a80065069e02d82f02fe99314ec1d64e53b041a28077fc1dfd074c43e83e60a98c6810750e6065902dc01300af0f40e907c07217217c010aa4c681a42c51b0428ae0b7067f02a401761038cf39b8802dd09816a26c3cc38ceb01bc1f81a820ad064f82c42e43f5906b0a41770040699c1fc1d02a140e50039da0aa0f67c1979071e01c76243c5afc18bf06d641a390e10bf07c068063869f218e81074f43e02fc5c82a3706242a861a042a81f0369cca010a4004f44e49c12ec0270067b4027e06cc8027d06ccc026806cf0026906fb4027a06ff0027906ff40273070c802630718402620718802610718c026007490023f07494023e068cc023d0749c023c 0x10020c60ba0033829a70033c1afa0041800db4360026819ed0053526c4f44f05942ab0066c61298ca810172505419ea43213706bd01af206e9b61ba4ec1002581e680021c3a80084ec008712c002481ef2004075c40144c40142a80144d00145b401059800c59000ca07bc800c3c000c4b400c2bc0103c801566350040b40030b50040b600416700316700216800708039917700b4213041f2207500b72100448801d0844100b7414043c01f44e02f401c81630aacc2aab0aa985c00365888100d9632040365908100ed865043802e02a710f948187806ad41c1f0ea06dc03cc1a6713106db81d7087a631a041af90020a000212c002b6a0e10b81201210f11c5bce9c38c2fc49c4a019630acb41fc3903d10c9442c1281c03d81b61ea50e8107bd81dbaa7c943a043dce84482a3250e8113172a831a0400b80f90a30bb0fa101c01bcdfc2944882e42902f42a190e016240e8))))))

theorem ok : empty (outer blk 35 700 36 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_case2Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 35 700 36 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2509 : CC8.value h 2509 = h 9 12 13 := CC8.value_turn h 9 12 13
    have v2765 : CC8.value h 2765 = h 10 12 13 := CC8.value_turn h 10 12 13
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · revert h678
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1656]
      cases h 6 7 8 <;> decide
    · revert h789
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1929]
      cases h 7 8 9 <;> decide
    · revert hl
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1383, v2202]
      cases h 5 6 7 <;> cases h 8 9 10 <;> decide
    · revert hl
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1383, v2202]
      cases h 5 6 7 <;> cases h 8 9 10 <;> decide
    · revert hr
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110, v2202]
      cases h 4 5 6 <;> cases h 8 9 10 <;> decide
    · revert hr
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110, v2202]
      cases h 4 5 6 <;> cases h 8 9 10 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475, v1383]
      cases h 9 10 11 <;> cases h 5 6 7 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475, v1383]
      cases h 9 10 11 <;> cases h 5 6 7 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021]
      cases h 11 12 13 <;> cases h 11 13 14 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 12 13 <;> cases h 11 13 14 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291, v2765]
      cases h 1 2 3 <;> cases h 10 12 13 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3567, v2509]
      cases h 13 14 15 <;> cases h 9 12 13 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3567]
      cases h 13 14 15 <;> decide
  · intro a b c d e ab bc cd de hx
    exact hc (Or.inl ⟨a, b, c, d, e, ab, bc, cd, de, hx.1, hx.2.1, hx.2.2⟩)
  · intro a b c d e f ab bc cd de ef hx
    exact hc (Or.inr (Or.inl ⟨a, b, c, d, e, f, ab, bc, cd, de, ef, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2⟩))
  · intro a b x y u v ax xy yb au uv vb hx
    exact hc (Or.inr (Or.inr (Or.inl
      ⟨a, b, x, y, u, v, ax, xy, yb, au, uv, vb, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2⟩)))
  · intro a b x u v w ax xb au uv vw wb hx
    exact hc (Or.inr (Or.inr (Or.inr
      ⟨a, b, x, u, v, w, ax, xb, au, uv, vw, wb, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2⟩)))

end OMACombCase2


namespace OMACombCase3


/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-! Split the case by a decision list of fixed values: part i assumes that the first i - 1 listed
conditions fail and the i-th holds; the last part assumes that all of them fail. -/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1

/-- Part 1 of the decision list. -/
def H1 : Prop :=
  let C := Fin 16 → Fin 16 → Fin 16 → Bool
  let packet (h : C) : Prop := ∀ a b c d, a < b → b < c → c < d →
    (h a b c = h a b d ∧ h a b d = h a c d) ∨
    (h a b c = h a b d ∧ h a c d = h b c d) ∨
    (h a b d = h a c d ∧ h a c d = h b c d)
  let cupCap6 (h : C) : Prop :=
    (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧
      h a b c = true ∧ h b c d = true ∧ h c d e = true) ∨
    (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧
      h a b c = false ∧ h b c d = false ∧ h c d e = false ∧ h d e f = false) ∨
    (∃ a b x y u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧
      h a x y = true ∧ h x y b = true ∧ h a u v = false ∧ h u v b = false) ∨
    (∃ a b x u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧
      h a x b = true ∧ h a u v = false ∧ h u v w = false ∧ h v w b = false)
  ∀ h : C, packet h → h 6 7 8 = false → h 7 8 9 = false → h 5 6 7 ≠ h 8 9 10 → h 4 5 6 = h 8 9 10 →
  h 9 10 11 = h 5 6 7 →
  h 11 12 13 = true ∧ h 11 13 14 = true →
  ¬ (h 1 2 3 = true ∧ h 10 12 13 = true) →
  ¬ (h 1 2 3 = true) →
  ¬ (h 12 13 14 = true) →
  ¬ (h 13 14 15 = true ∧ h 9 12 13 = true) →
  ¬ (h 13 14 15 = true) →
  h 7 8 13 = true →
  h 7 10 11 = true →
  cupCap6 h

/-- Part 2 of the decision list. -/
def H2 : Prop :=
  let C := Fin 16 → Fin 16 → Fin 16 → Bool
  let packet (h : C) : Prop := ∀ a b c d, a < b → b < c → c < d →
    (h a b c = h a b d ∧ h a b d = h a c d) ∨
    (h a b c = h a b d ∧ h a c d = h b c d) ∨
    (h a b d = h a c d ∧ h a c d = h b c d)
  let cupCap6 (h : C) : Prop :=
    (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧
      h a b c = true ∧ h b c d = true ∧ h c d e = true) ∨
    (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧
      h a b c = false ∧ h b c d = false ∧ h c d e = false ∧ h d e f = false) ∨
    (∃ a b x y u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧
      h a x y = true ∧ h x y b = true ∧ h a u v = false ∧ h u v b = false) ∨
    (∃ a b x u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧
      h a x b = true ∧ h a u v = false ∧ h u v w = false ∧ h v w b = false)
  ∀ h : C, packet h → h 6 7 8 = false → h 7 8 9 = false → h 5 6 7 ≠ h 8 9 10 → h 4 5 6 = h 8 9 10 →
  h 9 10 11 = h 5 6 7 →
  h 11 12 13 = true ∧ h 11 13 14 = true →
  ¬ (h 1 2 3 = true ∧ h 10 12 13 = true) →
  ¬ (h 1 2 3 = true) →
  ¬ (h 12 13 14 = true) →
  ¬ (h 13 14 15 = true ∧ h 9 12 13 = true) →
  ¬ (h 13 14 15 = true) →
  h 7 8 13 = true →
  ¬ (h 7 10 11 = true) →
  cupCap6 h

theorem main :
    H1 → H2 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1.H3 := by
  intro p1 p2 g
  dsimp only
  intro hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 d8
  by_cases c0 : g 7 10 11 = true
  · exact p1 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 d8 c0
  exact p2 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 d8 c0

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1


namespace OMACombCase1


/-!
# A packet case by compact linear resolution

We assume a packet table on sixteen labels with the fixed values listed in `pins`,
and that the table has no cup-cap witness. These assumptions give a set of clauses
over the variables `turn a b c` (the value `h a b c`): the packet stripes, no positive
five-chain, no negative six-chain, no (4,4) witness, no (3,5) witness, and the pins.

Every clause is named by a 28-bit code and rebuilt by `premise`; `premise_sat` proves
it once for all codes. Clauses are pairs of bit masks. The certificate is a stream of
references: each derived clause is the linear resolvent of the clauses it names, and is
computed by the kernel, not stored. Derived clauses live in a binary trie. The last
derived clause must be empty.
-/

namespace CC8

abbrev Lit := Nat × Bool
abbrev Clause := List Lit

def flip (l : Lit) : Lit := (l.1, !l.2)
def Holds (v : Nat → Bool) (l : Lit) : Prop := v l.1 = l.2
def Sat (v : Nat → Bool) (c : Clause) : Prop := ∃ l ∈ c, Holds v l

abbrev P := Fin 16
abbrev Table := P → P → P → Bool

def turn (a b c : P) : Nat := 256*a.val + 16*b.val + c.val
def digit (n : Nat) : P := ⟨n%16, Nat.mod_lt _ (by decide)⟩
def value (g : Table) (n : Nat) : Bool := g (digit (n/256)) (digit (n/16)) (digit n)
def lt (x y : P) : Bool := Nat.blt x.val y.val

theorem lt_sound {x y : P} (h : lt x y = true) : x < y :=
  @Nat.le_of_ble_eq_true (x.val + 1) y.val h

theorem value_turn (g : Table) (a b c : P) : value g (turn a b c) = g a b c := by
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  unfold value turn
  congr 1 <;> apply Fin.ext <;> simp only [digit] <;> omega

def stripe (x y z : Nat) : List Clause :=
  [[(x,false),(y,true),(z,false)],[(x,true),(y,false),(z,true)]]

def quads (a b c d : P) : List Clause :=
  let x := turn a b c; let y := turn a b d; let z := turn a c d; let w := turn b c d
  stripe x y z ++ stripe x y w ++ stripe x z w ++ stripe y z w

def trueRow : Clause := [(0,true),(0,false)]

def pins : List Clause :=
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,true)],[(3038,true)],[(291,false),(2765,false)],[(291,false)],[(3294,false)],[(3567,false),(2509,false)],[(3567,false)],[(1933,true)],[(1963,true)]]

def premise (code : Nat) : Clause :=
  let tag := code % 16
  let a := digit (code >>> 4)
  let b := digit (code >>> 8)
  let c := digit (code >>> 12)
  let d := digit (code >>> 16)
  let e := digit (code >>> 20)
  let f := digit (code >>> 24)
  if Nat.beq tag 15 then pins[code/16]?.getD trueRow
  else if Nat.blt tag 8 then
    (if lt a b && (lt b c && lt c d) then (quads a b c d)[tag]?.getD trueRow else trueRow)
  else if Nat.beq tag 8 then
    (if lt a b && (lt b c && (lt c d && lt d e)) then
      [(turn a b c,false),(turn b c d,false),(turn c d e,false)] else trueRow)
  else if Nat.beq tag 9 then
    (if lt a b && (lt b c && (lt c d && (lt d e && lt e f))) then
      [(turn a b c,true),(turn b c d,true),(turn c d e,true),(turn d e f,true)] else trueRow)
  else if Nat.beq tag 10 then
    (if lt a b && (lt b c && (lt c d && (lt a e && (lt e f && lt f d)))) then
      [(turn a b c,false),(turn b c d,false),(turn a e f,true),(turn e f d,true)] else trueRow)
  else if Nat.beq tag 11 then
    (if lt a b && (lt b c && (lt a d && (lt d e && (lt e f && lt f c)))) then
      [(turn a b c,false),(turn a d e,true),(turn d e f,true),(turn e f c,true)] else trueRow)
  else trueRow

theorem trueRow_sat (v) : Sat v trueRow := by
  cases h : v 0 <;> simp_all [Sat, Holds, trueRow]

theorem read_sat {v} {db : List Clause} (hm : ∀ c ∈ db, Sat v c) (i : Nat) :
    Sat v (db[i]?.getD trueRow) := by
  cases h : db[i]? with
  | none => exact trueRow_sat v
  | some c => exact hm c (List.mem_of_getElem? h)

def Packet (g : Table) : Prop := ∀ a b c d : P, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)

theorem quads_sat {g : Table} (hp : Packet g) {a b c d : P} (ab : a < b) (bc : b < c)
    (cd : c < d) : ∀ r ∈ quads a b c d, Sat (value g) r := by
  have pa := hp a b c d ab bc cd
  intro r h
  simp only [quads, stripe, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at h
  revert pa
  rcases h with h|h|h|h|h|h|h|h <;> subst r <;>
    simp only [Sat, Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left, value_turn] <;>
    cases g a b c <;> cases g a b d <;> cases g a c d <;> cases g b c d <;> first | decide | simp

theorem clause_of {v : Nat → Bool} {c : Clause} (h : (∀ l ∈ c, v l.1 = !l.2) → False) :
    Sat v c := by
  refine Classical.byContradiction fun hn => h ?_
  intro l hl
  obtain ⟨i, t⟩ := l
  have hne : v i ≠ t := fun e => hn ⟨(i, t), hl, e⟩
  cases hv : v i <;> cases t <;> first | rfl | exact absurd hv hne

theorem premise_sat {g : Table} (hp : Packet g) (hg : ∀ r ∈ pins, Sat (value g) r)
    (n5 : ∀ a b c d e : P, a < b → b < c → c < d → d < e →
      ¬ (g a b c = true ∧ g b c d = true ∧ g c d e = true))
    (n6 : ∀ a b c d e f : P, a < b → b < c → c < d → d < e → e < f →
      ¬ (g a b c = false ∧ g b c d = false ∧ g c d e = false ∧ g d e f = false))
    (n44 : ∀ a b x y u v : P, a < x → x < y → y < b → a < u → u < v → v < b →
      ¬ (g a x y = true ∧ g x y b = true ∧ g a u v = false ∧ g u v b = false))
    (n35 : ∀ a b x u v w : P, a < x → x < b → a < u → u < v → v < w → w < b →
      ¬ (g a x b = true ∧ g a u v = false ∧ g u v w = false ∧ g v w b = false))
    (code : Nat) : Sat (value g) (premise code) := by
  unfold premise
  dsimp only
  split
  · exact read_sat hg _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      exact read_sat (quads_sat hp (lt_sound h.1) (lt_sound h.2.1) (lt_sound h.2.2)) _
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      apply clause_of; intro hc; apply n5 _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      apply clause_of; intro hc; apply n6 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      apply clause_of; intro hc; apply n44 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5) (lt_sound h6)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      apply clause_of; intro hc; apply n35 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5) (lt_sound h6)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  exact trueRow_sat _

/-! ## Clauses as bit masks -/

/-- A clause: bit `i` of `p` is the literal `value i`, bit `i` of `q` is its negation. -/
structure Cl where
  p : Nat
  q : Nat

def CSat (g : Table) (c : Cl) : Prop :=
  ∃ i, (c.p.testBit i = true ∧ value g i = true) ∨ (c.q.testBit i = true ∧ value g i = false)

def taut : Cl := ⟨1, 1⟩

theorem taut_sat (g : Table) : CSat g taut := by
  cases h : value g 0
  · exact ⟨0, Or.inr ⟨by decide, h⟩⟩
  · exact ⟨0, Or.inl ⟨by decide, h⟩⟩

theorem tb_or (x y i : Nat) : (Nat.lor x y).testBit i = (x.testBit i || y.testBit i) :=
  Nat.testBit_or x y i

theorem tb_and (x y i : Nat) : (Nat.land x y).testBit i = (x.testBit i && y.testBit i) :=
  Nat.testBit_and x y i

theorem tb_one (u i : Nat) : (Nat.shiftLeft 1 u).testBit i = decide (u = i) := by
  show (1 <<< u).testBit i = _
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

def addLit (c : Cl) (l : Lit) : Cl :=
  cond l.2 ⟨Nat.lor c.p (Nat.shiftLeft 1 l.1), c.q⟩ ⟨c.p, Nat.lor c.q (Nat.shiftLeft 1 l.1)⟩

def ofClause : Clause → Cl
  | [] => ⟨0, 0⟩
  | l :: ls => addLit (ofClause ls) l

theorem addLit_mono {g : Table} {c : Cl} (l : Lit) (h : CSat g c) : CSat g (addLit c l) := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨x, t⟩ := l
  refine ⟨i, ?_⟩
  cases t
  · show ((c.p).testBit i = true ∧ _) ∨ ((Nat.lor c.q (Nat.shiftLeft 1 x)).testBit i = true ∧ _)
    rw [tb_or]
    rcases hi with h | h
    · exact Or.inl h
    · exact Or.inr ⟨by rw [h.1]; rfl, h.2⟩
  · show ((Nat.lor c.p (Nat.shiftLeft 1 x)).testBit i = true ∧ _) ∨ ((c.q).testBit i = true ∧ _)
    rw [tb_or]
    rcases hi with h | h
    · exact Or.inl ⟨by rw [h.1]; rfl, h.2⟩
    · exact Or.inr h

theorem addLit_hit {g : Table} (c : Cl) (l : Lit) (h : Holds (value g) l) : CSat g (addLit c l) := by
  obtain ⟨x, t⟩ := l
  refine ⟨x, ?_⟩
  unfold Holds at h
  cases t
  · show ((c.p).testBit x = true ∧ _) ∨ ((Nat.lor c.q (Nat.shiftLeft 1 x)).testBit x = true ∧ _)
    rw [tb_or, tb_one]
    exact Or.inr ⟨by simp, h⟩
  · show ((Nat.lor c.p (Nat.shiftLeft 1 x)).testBit x = true ∧ _) ∨ ((c.q).testBit x = true ∧ _)
    rw [tb_or, tb_one]
    exact Or.inl ⟨by simp, h⟩

theorem ofClause_sat {g : Table} : ∀ (cl : Clause), Sat (value g) cl → CSat g (ofClause cl) := by
  intro cl
  induction cl with
  | nil => intro h; obtain ⟨_, hl, _⟩ := h; exact absurd hl List.not_mem_nil
  | cons l ls ih =>
    intro h
    obtain ⟨x, hx, hv⟩ := h
    show CSat g (addLit (ofClause ls) l)
    rcases List.mem_cons.mp hx with e | hx'
    · subst e; exact addLit_hit _ _ hv
    · exact addLit_mono l (ih ⟨x, hx', hv⟩)

/-! ## Resolution on masks -/

theorem pow2_of_and_pred : ∀ R : Nat, R ≠ 0 → R &&& (R - 1) = 0 → ∃ u, R = 2 ^ u := by
  intro R
  induction R using Nat.strongRecOn with
  | ind R ih =>
    intro h0 h
    rcases Nat.mod_two_eq_zero_or_one R with hk | hk
    · have hR : R = 2 * (R / 2) := by omega
      have hk0 : R / 2 ≠ 0 := by omega
      have : (R / 2) &&& (R / 2 - 1) = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        have := congrArg (fun x => x.testBit (i + 1)) h
        simp only [Nat.testBit_and, Nat.zero_testBit] at this ⊢
        rw [Nat.testBit_succ, Nat.testBit_succ] at this
        rwa [show (R - 1) / 2 = R / 2 - 1 by omega] at this
      obtain ⟨u, hu⟩ := ih (R / 2) (by omega) hk0 this
      exact ⟨u + 1, by rw [hR, hu, Nat.pow_succ]; omega⟩
    · have : R / 2 = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        have := congrArg (fun x => x.testBit (i + 1)) h
        simp only [Nat.testBit_and, Nat.zero_testBit] at this ⊢
        rw [Nat.testBit_succ, Nat.testBit_succ] at this
        rw [show (R - 1) / 2 = R / 2 by omega] at this
        simpa using this
      exact ⟨0, by omega⟩

/-- the lowest set bit -/
def low (c : Nat) : Nat := Nat.xor c (Nat.land c (Nat.sub c 1))
/-- `x` is a power of two inside `c` -/
def single (c x : Nat) : Bool :=
  Nat.beq (Nat.land x (Nat.sub x 1)) 0 && (!Nat.beq x 0 && Nat.beq (Nat.land c x) x)
/-- `a` without the bits of `x` -/
def drop (a x : Nat) : Nat := Nat.xor a (Nat.land a x)

theorem tb_drop (a x i : Nat) : (drop a x).testBit i = (a.testBit i && !x.testBit i) := by
  show (a ^^^ (a &&& x)).testBit i = _
  simp only [Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases x.testBit i <;> rfl

theorem single_bit {c x : Nat} (h : single c x = true) : ∃ u, x = 2 ^ u ∧ c.testBit u = true := by
  unfold single at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hx0 : x ≠ 0 := fun e => by rw [e] at h2; exact absurd h2 (by decide)
  obtain ⟨u, hu⟩ := pow2_of_and_pred x hx0 (Nat.eq_of_beq_eq_true h1)
  refine ⟨u, hu, ?_⟩
  have h3' : Nat.land c x = x := Nat.eq_of_beq_eq_true h3
  have := congrArg (fun y => y.testBit u) h3'
  simp only [tb_and, hu, Nat.testBit_two_pow_self, Bool.and_true] at this
  exact this

/-- resolve on a variable that is positive in the first clause and negative in the second -/
theorem resolve_core {g : Table} {ap aq bp bq u : Nat} (_hau : ap.testBit u = true)
    (_hbu : bq.testBit u = true) (ha : CSat g ⟨ap, aq⟩) (hb : CSat g ⟨bp, bq⟩) :
    CSat g ⟨Nat.lor (drop ap (2 ^ u)) bp, Nat.lor aq (drop bq (2 ^ u))⟩ := by
  cases hv : value g u
  · obtain ⟨i, h | h⟩ := ha
    · have hi : u ≠ i := fun e => by subst e; rw [hv] at h; exact Bool.false_ne_true h.2
      refine ⟨i, Or.inl ⟨?_, h.2⟩⟩
      show (Nat.lor (drop ap (2 ^ u)) bp).testBit i = true
      rw [tb_or, tb_drop, Nat.testBit_two_pow, h.1]; simp [hi]
    · refine ⟨i, Or.inr ⟨?_, h.2⟩⟩
      show (Nat.lor aq (drop bq (2 ^ u))).testBit i = true
      rw [tb_or, h.1]; rfl
  · obtain ⟨i, h | h⟩ := hb
    · refine ⟨i, Or.inl ⟨?_, h.2⟩⟩
      show (Nat.lor (drop ap (2 ^ u)) bp).testBit i = true
      rw [tb_or, h.1, Bool.or_true]
    · have hi : u ≠ i := fun e => by subst e; rw [hv] at h; exact Bool.false_ne_true h.2.symm
      refine ⟨i, Or.inr ⟨?_, h.2⟩⟩
      show (Nat.lor aq (drop bq (2 ^ u))).testBit i = true
      rw [tb_or, tb_drop, Nat.testBit_two_pow, h.1]; simp [hi]

/-- Linear resolution step: the first clash, positive in `a` first. No clash keeps `a`. -/
-- The first test reads all four masks, so the kernel evaluates them here and no chain of
-- unevaluated clauses builds up.
def resolve (a b : Cl) : Cl :=
  let c1 := Nat.land a.p b.q
  let c2 := Nat.land a.q b.p
  cond (Nat.beq (Nat.lor c1 c2) 0) a
    (cond (Nat.beq c1 0)
      (let x := low c2
       cond (single c2 x) ⟨Nat.lor (drop b.p x) a.p, Nat.lor b.q (drop a.q x)⟩ taut)
      (let x := low c1
       cond (single c1 x) ⟨Nat.lor (drop a.p x) b.p, Nat.lor a.q (drop b.q x)⟩ taut))

theorem resolve_sound {g : Table} {a b : Cl} (ha : CSat g a) (hb : CSat g b) :
    CSat g (resolve a b) := by
  obtain ⟨ap, aq⟩ := a
  obtain ⟨bp, bq⟩ := b
  unfold resolve
  dsimp only
  cases Nat.beq (Nat.lor (Nat.land ap bq) (Nat.land aq bp)) 0
  case true => exact ha
  cases Nat.beq (Nat.land ap bq) 0
  · cases hs : single (Nat.land ap bq) (low (Nat.land ap bq))
    · exact taut_sat g
    · obtain ⟨u, hu, hcu⟩ := single_bit hs
      show CSat g ⟨Nat.lor (drop ap (low (Nat.land ap bq))) bp, Nat.lor aq (drop bq (low (Nat.land ap bq)))⟩
      rw [hu]
      rw [tb_and] at hcu
      simp only [Bool.and_eq_true] at hcu
      exact resolve_core hcu.1 hcu.2 ha hb
  · cases hs : single (Nat.land aq bp) (low (Nat.land aq bp))
    · exact taut_sat g
    · obtain ⟨u, hu, hcu⟩ := single_bit hs
      show CSat g ⟨Nat.lor (drop bp (low (Nat.land aq bp))) ap, Nat.lor bq (drop aq (low (Nat.land aq bp)))⟩
      rw [hu]
      rw [tb_and] at hcu
      simp only [Bool.and_eq_true] at hcu
      exact resolve_core hcu.2 hcu.1 hb ha

/-! ## The clause database: a binary trie keyed by `index + 2 ^ D` -/

inductive DB where
  | e : DB
  | n : Cl → DB → DB → DB

def DB.get : DB → Nat → Cl
  | .e, _ => taut
  | .n v l r, k => cond (Nat.beq k 1) v
      (cond (Nat.beq (Nat.land k 1) 0) (DB.get l (Nat.shiftRight k 1)) (DB.get r (Nat.shiftRight k 1)))

/-- A node whose new left (right) child is evaluated before the node is built: the trie never
holds a chain of pending updates. -/
def DB.nl (v : Cl) (l r : DB) : DB :=
  match l with
  | .e => .n v .e r
  | .n a b c => .n v (.n a b c) r

def DB.nr (v : Cl) (l r : DB) : DB :=
  match r with
  | .e => .n v l .e
  | .n a b c => .n v l (.n a b c)

def DB.set : Nat → DB → Nat → Cl → DB
  | 0, t, _, _ => t
  | f + 1, .e, k, x => cond (Nat.beq k 1) (.n x .e .e)
      (cond (Nat.beq (Nat.land k 1) 0) (DB.nl taut (DB.set f .e (Nat.shiftRight k 1) x) .e)
        (DB.nr taut .e (DB.set f .e (Nat.shiftRight k 1) x)))
  | f + 1, .n v l r, k, x => cond (Nat.beq k 1) (.n x l r)
      (cond (Nat.beq (Nat.land k 1) 0) (DB.nl v (DB.set f l (Nat.shiftRight k 1) x) r)
        (DB.nr v l (DB.set f r (Nat.shiftRight k 1) x)))

def Good (g : Table) : DB → Prop
  | .e => True
  | .n v l r => CSat g v ∧ Good g l ∧ Good g r

theorem get_sat {g : Table} : ∀ (t : DB) (k : Nat), Good g t → CSat g (t.get k)
  | .e, _, _ => taut_sat g
  | .n v l r, k, h => by
    have h' : CSat g v ∧ Good g l ∧ Good g r := h
    unfold DB.get
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact get_sat r _ h'.2.2
      · exact get_sat l _ h'.2.1
    · exact h'.1

theorem nl_good {g : Table} {v : Cl} {l r : DB} (hv : CSat g v) (hl : Good g l) (hr : Good g r) :
    Good g (DB.nl v l r) := by
  cases l with
  | e => exact ⟨hv, trivial, hr⟩
  | n a b c => exact ⟨hv, hl, hr⟩

theorem nr_good {g : Table} {v : Cl} {l r : DB} (hv : CSat g v) (hl : Good g l) (hr : Good g r) :
    Good g (DB.nr v l r) := by
  cases r with
  | e => exact ⟨hv, hl, trivial⟩
  | n a b c => exact ⟨hv, hl, hr⟩

theorem set_good {g : Table} {x : Cl} (hx : CSat g x) :
    ∀ (f : Nat) (t : DB) (k : Nat), Good g t → Good g (DB.set f t k x)
  | 0, t, _, ht => ht
  | f + 1, .e, k, _ => by
    unfold DB.set
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact nr_good (taut_sat g) trivial (set_good hx f .e _ trivial)
      · exact nl_good (taut_sat g) (set_good hx f .e _ trivial) trivial
    · exact (⟨hx, trivial, trivial⟩ : CSat g x ∧ True ∧ True)
  | f + 1, .n v l r, k, h => by
    have h' : CSat g v ∧ Good g l ∧ Good g r := h
    unfold DB.set
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact nr_good h'.1 h'.2.1 (set_good hx f r _ h'.2.2)
      · exact nl_good h'.1 (set_good hx f l _ h'.2.1) h'.2.2
    · exact (⟨hx, h'.2.1, h'.2.2⟩ : CSat g x ∧ Good g l ∧ Good g r)

/-! ## The certificate stream

A block is a number whose top set bit marks its end. Tokens are read low bits first, as groups of six
bits: five value bits and a continuation bit. Token 0 ends a derived clause, token 1 is a new premise
whose 28-bit code follows, token `v + 1` refers to the entry `v` places back. -/

def rdv : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, s, v, _ => (v, s)
  | f + 1, s, v, sh =>
    cond (Nat.beq (Nat.land s 32) 0)
      (Nat.lor v (Nat.shiftLeft (Nat.land s 31) sh), Nat.shiftRight s 6)
      (rdv f (Nat.shiftRight s 6) (Nat.lor v (Nat.shiftLeft (Nat.land s 31) sh)) (sh + 5))

-- The test on the resolvent makes the kernel evaluate it at once (a tautology is replaced by `taut`).
def join (acc : Option Cl) (c : Cl) : Option Cl :=
  match acc with
  | none => some c
  | some a =>
    let r := resolve a c
    cond (Nat.beq (Nat.land r.p r.q) 0) (some r) (some taut)

def KEY : Nat := 262144

structure St where
  db : DB
  n : Nat
  acc : Option Cl
  last : Cl

def St.ok (g : Table) (t : St) : Prop :=
  Good g t.db ∧ (∀ c, t.acc = some c → CSat g c) ∧ CSat g t.last

/-- The tokens of one block. -/
def inner : Nat → St → Nat → St
  | 0, t, _ => t
  | f + 1, t, s =>
    cond (Nat.beq s 1) t
      (match rdv 8 s 0 0 with
       | (v, s') =>
         cond (Nat.beq v 0)
           (match t.acc with
            | none => inner f t s'
            | some c => inner f ⟨DB.set 20 t.db (Nat.add t.n KEY) c, t.n + 1, none, c⟩ s')
           (cond (Nat.beq v 1)
             (let c := ofClause (premise (Nat.land s' 268435455))
              inner f ⟨DB.set 20 t.db (Nat.add t.n KEY) c, t.n + 1, join t.acc c, t.last⟩
                (Nat.shiftRight s' 28))
             (inner f ⟨t.db, t.n, join t.acc (DB.get t.db (Nat.add (Nat.sub t.n (Nat.sub v 1)) KEY)),
               t.last⟩ s')))

/-- All blocks. The test on the counter makes the kernel finish a block before the next one. -/
def outer (blk : Nat → Nat) (NB F : Nat) : Nat → Nat → St → St
  | 0, _, t => t
  | f + 1, j, t =>
    cond (Nat.blt j NB)
      (let t' := inner F t (blk j)
       cond (Nat.beq t'.n 0) (outer blk NB F f (j + 1) t') (outer blk NB F f (j + 1) t'))
      t

theorem join_sat {g : Table} {acc : Option Cl} {x : Cl} (ha : ∀ c, acc = some c → CSat g c)
    (hx : CSat g x) : ∀ c, join acc x = some c → CSat g c := by
  intro c h
  cases acc with
  | none => simp only [join, Option.some.injEq] at h; subst h; exact hx
  | some a =>
    simp only [join] at h
    cases hb : Nat.beq (Nat.land (resolve a x).p (resolve a x).q) 0
    · rw [hb] at h; simp only [cond_false, Option.some.injEq] at h; subst h; exact taut_sat g
    · rw [hb] at h; simp only [cond_true, Option.some.injEq] at h; subst h
      exact resolve_sound (ha a rfl) hx

theorem inner_ok {g : Table} (hprem : ∀ code, Sat (value g) (premise code)) :
    ∀ f t s, St.ok g t → St.ok g (inner f t s) := by
  intro f
  induction f with
  | zero => intro t s h; exact h
  | succ f ih =>
    intro t s ht
    obtain ⟨hdb, hacc, hlast⟩ := ht
    rw [inner]
    cases Nat.beq s 1
    · simp only [cond_false]
      generalize rdv 8 s 0 0 = r
      obtain ⟨v, s'⟩ := r
      dsimp only
      cases Nat.beq v 0
      · cases Nat.beq v 1
        · exact ih _ _ ⟨hdb, join_sat hacc (get_sat t.db _ hdb), hlast⟩
        · have hc := ofClause_sat _ (hprem (Nat.land s' 268435455))
          exact ih _ _ ⟨set_good hc _ _ _ hdb, join_sat hacc hc, hlast⟩
      · cases ha : t.acc with
        | none => exact ih _ _ ⟨hdb, hacc, hlast⟩
        | some c =>
          exact ih _ _ ⟨set_good (hacc c ha) _ _ _ hdb, (fun _ h => by cases h), hacc c ha⟩
    · exact ⟨hdb, hacc, hlast⟩

theorem outer_ok {g : Table} (hprem : ∀ code, Sat (value g) (premise code)) (blk : Nat → Nat)
    (NB F : Nat) : ∀ f j t, St.ok g t → St.ok g (outer blk NB F f j t) := by
  intro f
  induction f with
  | zero => intro j t h; exact h
  | succ f ih =>
    intro j t ht
    rw [outer]
    cases Nat.blt j NB
    · exact ht
    · simp only [cond_true]
      have h' := inner_ok hprem F t (blk j) ht
      cases Nat.beq (inner F t (blk j)).n 0
      · exact ih _ _ h'
      · exact ih _ _ h'

def empty (c : Cl) : Bool := match c with
  | ⟨p, q⟩ => Nat.beq p 0 && Nat.beq q 0

def start : St := ⟨.e, 0, none, taut⟩

theorem refute {g : Table} (hprem : ∀ code, Sat (value g) (premise code)) (blk : Nat → Nat)
    (NB F G : Nat) (h : empty (outer blk NB F G 0 start).last = true) : False := by
  have hs := (outer_ok hprem blk NB F G 0 start ⟨trivial, (fun _ h => by cases h), taut_sat g⟩).2.2
  generalize (outer blk NB F G 0 start).last = r at h hs
  obtain ⟨p, q⟩ := r
  simp only [empty, Bool.and_eq_true] at h
  have hp : p = 0 := Nat.eq_of_beq_eq_true h.1
  have hq : q = 0 := Nat.eq_of_beq_eq_true h.2
  subst hp hq
  obtain ⟨i, hi | hi⟩ := hs <;> simp at hi

end CC8

namespace CC8

def blk (j : Nat) : Nat :=
  (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x10ed87580400f40edb8480400f20edb74804007f0dcb7480401200ed87480400ec0edb6480400b70ba76480400b50ba75480400b50ed98380400f60ed87380400e20edb6380400ad0ba76380400be0edb4380400ee0d874380400ba0edb7280400ea0ed87280400b60edb6280400a10ba762804007f0ba752804007d0ba742804007d0d983280400790ba73280400bc0d873280400ba0ed87180400730ba72180400b60d872180400b40d872080400b20d871080401003fb65410000003bc100fed930402c03b72541001dc03b6e50100400dcb94040000008f040372e48100000033c100edc8504006d00edb840406803b6610101800dc98604058036e604101400da98104006300edb7404048036e5cc1001c403b61d01001bc03721d81001b4036e1cc1001ac036a1cc100400ba875040000010f0402ea1c010019c19003661cc10019418803661c410018c02a61d410018402a61cc100a00edb640400c02a6194100d6c0261d94100b640261d8c100000027c100edb54040500261d5410040087655040000000f04021d94c100a00d87440402c0261d14100600d87340401c0261cd410000003fc100d8724040000001f040261c94101400c321304048024c84c101000932110403801cc844100c006321304028018c8441008005321304018010c8541004004321304000000bf04010c8441 (cond (Nat.blt j 2) 0x4023d987521904023b98742190401ff986421904026c1b4edc321904026afea3219040268fca32190402660fdcba3219040264ed93219040262fc93219040260a98321904023ea97321904023c227987321904023afa63219040238ca632190402361e79863219040234f953219040232c953219040230a95321904022e985321904022ca65321904022afc43219040228cb43219040226fa43219040224ca43219040222f943219040220c9432190401fea9432190401fca8432190401fa98432190401f8a6432190401f6f5432190401f4c5432190401f295432190401f0654321904013612afedca09040134128fedc9090401a71b5a987609040130124fedc509040122fed950904007bcba950904017f1ad98765090401280fcfedc4090401260fafedc30904016da9863090401a5a987209040120edc32090400fe0f2fedc1090400f0fed91090400faedc210904017b987210904013f98621090401acfc321090401aafa321090401a8ca321090401a6f9321090401a4c9321090401a298321090401a0a63210904017ef53210904017c953210904017af432109040178c432109040176a432109040174943210904017254321090401260edb9880400b30dcb9880400ef1220edba780400ed0af0dcba780400fe0edb8780400fc0edb7680400e90ed98580400f80edb758040128 0x100aebfb699641008cf2ea5964100adbfb619641008bf2ea1964100acbfb5d964100cc72e1d964100cbf2a1d964100cb4cefe61d964100cacce7261d964100ad0aa3fb72524100a9bfb6a524100ac0a93fb72124100ab8a8bfb71924100a83fb65924100bfccb6a61d924100aa09f3fb715241009ebfb655241009e3fb61524100c96a61d524100ba6a619524100bccc8661d95241009f09c3fb728e41009e89bbfb724e41009b3fb6a4e41009abfb658e4100ba4bdea61d8e41009c899bfb714e4100993fb654e41006f72ea54e4100bbea61d4e4100afcbb661d94e41009a08f3fb710e41008ebfb650e41006cf2ea50e41008dbfb610e4100b8ea61d0e4100a9ea6190e4100ac4afe61d90e41008bbfb550e4100aee61d50e41008d88abfb724a4100aa4adea61d8a4100ad6a61d4a4100a94ace61d94a4100ac6a61d0a4100a84abe61d90a41008a87fbfb728641008a07f3fb724641007ebfb6a4641009e4a9ea61d8641008887dbfb714641007d3fb654641005b72ea54641009c49fe61d94641007e87bbfb710641007b3fb650641007abfb610641009dea61d06410099c9d661d90641009ce61d50641007b878bfb70c641009bea61cc641008fc9b661d8c641009ae61d0c641008be6190c641007906e3fb708641004c72ea486410098ea61c86410089ea6188641008c48fe61d88641)) (cond (Nat.blt j 4) 0x51f661e98ec1011ee61e90ec1011ad1e61da54ec1011de1d254ec1010ee19254ec1011951ce1da50ec1011c61e594e81011be1e590e81011b61e550e81010c61a550e81010edda150e810119e61e8cac1011961d254ac1010d518e1da50ac1010cd1861da4cac1010fe1d24cac10108e1924cac1010ee1e594a81010e61e590a81010de1e550a81010d61e58ca81010ce1e54ca81010c61e50ca8101085da150a8100ffdda14ca8100ff5da10ca81010fa4cb286c1010f10cb286c100bc6ea7246c1010e20cb246c1010d94cb246c1010d10cb246c1010ca4cb146c1010c20cb146c1010b98cb146c1010b24cb106c1010aa0cb106c1010a24cb086c1010998caa46c1010910caa46c100ece18a546c1010820ca546c100ff90ca546c100eb618a506c100fea0ca506c100fe14ca506c100e9e18a4c6c100fd0ca15068100fc94c9d86c100fc10c9d86c100fb8c9d9068100fb10c9946c100fa8c995068100fa0c994868100f98c87282c100f90c87242c100f88c87142c100f80c87102c100ef8c86542c100e9e1e4c828100ee8c85d82c100ee0c85942c100ed8c85502c100bf0bc3fb72a64100be8bbbfb72a24100be0bb3fb729a4100daff2a1da4100da4ddff261da4100d9cdd7ea61da4100d94dcfaa61da4100d8cdc72a61da4100bb0b83fb72564100afbfb6a564100ba0af3fb719641 (cond (Nat.blt j 5) 0x100c953504032541411311ff0074326041d0c82010742108060ca542c10ba832806a3724e810eda878042921ea58e8187a964a04bf98ca542c1642951b061e98ca810ed6428069b724e8100eda640404e8edafc9b0404f24e6edcfa9b0404e4edfea9a0404e2edfca9a0404ec4e0edcf98b0404beedaf98b0404bcedfca8a0404baedfc98a040431badc98a0404b6edfca7a0405604e0dced87a0404b2ed9fc6b0404bc4b0edcfa6b0404aeed9fa6b0404aced8fa6b040521c97fa6b040421badc96a040527535987ca6b0404b04a4edcf95b0404a2edaf95b0404a0ed8f95b04047eed6f95b0403f5ba9dc5b0403f3badc85a0403f3ba9c95b0403f1ba8c95b0403efba6c95b0404f3876c95b0404ff987c65b0404ef876a95b0404fb987a65b0404eb4f9876985b040468ed9fc4b040472466edcfa4b040464ed9fa4b040462ed6fa4b04046c460edcf94b04043eed8f94b04043ced7f94b04046643aedcf54b040438ed8f54b0404e2a8d874a0404e3987ca4b0403adba8c94b0403abba9c54b0404af876a94b0404bb987a64b0404ab4b9876954b0404b7879654a040426ed9fc3b040430424edcfa3b04042e422edcf93b040420ed8f93b04042a3feedcf53b0404283fcedcf43b040373badc93a0404a7987ca3b040371ba8c93b04036fba9c53b0404a1987ba3b04047f987b43b040 0x5daea16816d306c4bb3f300c930105e2a20a4821930b050870c2c15aa3710a81002dd50a01008542206dfb61681854d93b040321142ad8a862068470af102e002a14d4126e00853220428d0ececc78c1b48017f85f82b0bf8372612010098541042ea152010dc9548056d590a50a62ec3666230b26170ba84280490ba8648041941991f8eb0cf01f08d08e01a2a1b14ec1842951b047c01a07f02ae58f142c1218630a05390a802ea0860117fa8dc32a0401b52d807642080610a4c6c1842910b040324c4c100c910104ed12908a83dc1b050a14c681428310a07254c4241006ad08c1b19214ca81476a85dc3b040a8dc63a0458c1c47955f80372a0015eba8dc64a049a84dc3b06a1314ec13e13a7323a84c32b04c0610ba86280550b0c6c10086421041d908601016e41c4190194aad78802190c410843208040210c90100a863406a3725a81a86dc5b050e4d9cbdd8cb142c100c95310659314ec10a96328046d42a590a01a8e964a0590b146c1e96f53b042108420147a011d60cb042c11ec0762108050fcd8ea13706c1a85dc4b04ca104281628541a072550424100c0bd3390af1f12af87a943a043e805ea371528154cc87b0032544c1005805e0ee24cb0c2c106532080405790dc932804ea89e037260e01000007f04025d94c12670ed7648041d90ca0176dc95a0593724e81))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x56bc1b1b67613e13f0a51600664c490b07f0c48bf2590e413f41721be1691ec004e97957ec6c41fd6d59fa1ee98a811ea87a942a054dd194fd46ed086542c1643951b049b54c4fbc4941d0c4201931c50b048fd8aa4c68100fcc4c89acfbc78c1a85832a190e412c5a03a8fb3f2550e414ff254c2410d9542804194c4201421530b07f24c42410fa2f801455666412c12e615f44a9a3eb47f21e1c4f002590941c964219050d46e59b04d968c03b6a54113e06c4324a82a1b654e8100963210418c04790a23d03e5426531a04d63d125127455e048d23325a6065432804fd56cc029d94415ac1f8368574450c1a9178802a59081584c1991812e57b3b3361137365c96fc5b05283f254c641b8da64a042a4c820127786a953a055fc53209042c41dc1e90a18c6815bf258c6415c2fc0000005f0400000fc162f0f70f90f85a04680ed74280402ea60015680f300cba9104c847a4ce5594036ea4414206745b226e0ef00c9435043d9d3724e8100943200489c3dc3b61920186dc93a04c20372592010fb00c9635058b8372a1e010f70b056412022e3725281142e10ca01067a84c93b0418c03f40e5243dcfc85d98a43cd5803f0afc95109042e18ca01326510a0400e6006432704025908810b86428043ca59324ec1b8dc96a058ad4dedb724e8187b632a04037a42c42e0076426042dd90a01 (cond (Nat.blt j 8) 0x16773330e7854c93b044c01c44132008432006a37252810ee1bf3f2171705d001b56ec1b473063d73513213e096a46d86e06acbad2ec4c05d401b400eda8505ae4591cb98edccd9959c5ba86b5ac12ccfbc199900dc842044b61bb612815232e700ed866044cc7844d593720e815bb3371b8a83d91b044e1006922664dc53a0400b40b51f462c0a847c0dc754804031d94413ea0b55fc1a70b63b67256e106657e4aa4383e600ca90304e2370be1b43c036a18810ba86380448803b619014f81b70dc64280491a41a512876da85a0593254e8113e64da83a05b0baa83c91b043ec4ac4a94c6a42c1f9531090593694e811f800294299be193b90a85ef17a0a93a900ca953048a82c6a1b256c11311a63ef42947b56f6780776b226d35876dca5a05db6a1281a54c93b042c1db6952811f100f954507e550c241f954319058a10c68113f218430a07e50842410f1a8c942a04026143b6a65f74bf0795ef43f6e66752b92ef4eb0a70e93a10b246c15e80feb76806df7212810b93261508641f954219052a8388788190c4201a85c93b05d3714e81531c90b043bc067c5ed4b506f06d0705b706e1620713716232bf4295b50720611c8dc8cc1e85c05e531660ed762804ab8ab0b9138bf250864107b07276ba84a042dd0ca015bbb7dc94a0405e74af06706a5b106813c06b36b2333a35fd2b9423 0x419c1a43b550a0100d542405f00ed85404036148c101cd4781adcc6ed3a913da86c94b04791d95cad8894b83803addb7212810e01a71651830bb1f90bc146b4c9ea324ca8166600bf42e150f246c12a21404250b81aa1a900be82d150f242c127f76dc54a0402f74f16ad008764105d85d943fae1e016a34f377a4b10614e3a86dc4b046e151704c1b4c17a37e0b85428056c954319072550c2410b7198846ca55370ec10acb8ed95a047a52ff250842410aba8d942a045ec04a81723e4c70c2c1954c30b04f8879058dd16417801bf46a13bf2a150e410085433042ea14a0113c1a766e0a85f652eb7dc85a0458e14b0c6c185dc42a04a13c019c13804f99e1dc05a82bc5d02905d94a84fc58215370ec10029325508641165a8dc95a0400f30f44e376667376b6a93657747221ea1eb491e491ec4ab205942ea10e011679842109046fc194842014ee1a817e16353a2fe16b12f576842950b044bc7af6a14864112b0085320047b806a233e2c03250c414a30eb0ec6fa1e24711e466b5331291e36e917422b6630bf4b365a4232b71e042773e76376c385d76a108641307ac8178704f45e85f45944a45d45d849c4a93f11e0032501c100c9507076a150e411651b400c420504ea0031501411291a913d218540a04017a17b4e14711a217e1a00038838db81bc46e5db7216811b916a7340b5)) (cond (Nat.blt j 10) 0x175dc32a0401ab1ac7fe4bf1ae6f52a01af4af1283311b8129531575677581950860117e7607b9784ee95324ac1296dd5f4dcc0190840106421080402550d416ae6e20ed721804fec035d89010b76218041d04944e86cc4a87ec1c1ad403e54d413742f40720eda8680401a01a17f34b41a36ea2751a44a40fd3261ad0fe0f26221f35265782cb81be05d15a03b83bd2e1ebc9dc9e08c4eba19324ec122400dc86005ae98890803c49f4bb9db714e810e90b76328043b590201b76c95b05920842816f7a82c91b05d2ea0a81005d85e5b805dc9ac5e91e9fa5e94326d26e0a40f50eb12a56e4fc4aa0f32fc1a32791270f40e81e90e72295e03a40e91a61f127f1e80ed1f70eea53c91b047dc3c03bcb9c05dbd16f1cc85d05ddaf85d49a45e11e1ca8f994c1f9c5a0cf8ce83aea1e011a0184e43c4884512756b4f94c70760f43c8122ca8f95b0502e225b90c344abaff29e81a74c93b0407e2339264ebafc9b044d03b07f1bb96d9cb1b994d9ef4f5664f438032a15410a70ee2550b246c10fbda8f95b0492bb76ba54a069f7152816bbebfda7a06df7152810eb74280400ba542804ee06afaebe56c11b50e70e8954f93b045c83a08983a59d06e8f01ae54a5ec1cfc6c46843bc289acc69c19c006b06d1a61a0b7dc95a05ac4013e13f1326b67ad6f43b00ab06c3284a55324ec11d53724e81 (cond (Nat.blt j 11) 0x49f5cd020a80af4a043476601dae0ca811bf1bd32032143632300bf0eb5f6fb32652101ec1a8818a27a632813332732173c432325323007e48948982c01f01d41a5eed1dcbe97842a50860122776e22852877c5ec7aa1f97a43f056076c2295ba6fa061dc18336d1a1198c8c6e5490bf4b81623128ac89ddcb91a839d886012b43ed0095427065530cac11e7c9521090418a466c72c32c7260fb323a85dc2b05dbb65681008521204fac9d6a364ca8100183476b3cbf87a968d4c4c9d4d61aa4ca810da6328045b86dc5b048ac2e1886011f2216530a046f4000ca86504037255816e35a15a3a63c50b049991882e18c20172b22bc96f53b0402e437587a932a04d98fb95f00061b8a95af55ec032540c14e22a6821950b050ec98dc94990f840061c19811c1bf98a0bd97a0ba41921d2a4ac1006432404bac3d4a809b08ec042b4290b742180419002dd888100b7646040190848100b6425040854a32b06152a4ec163100ba9350407ec7355a5395ccac8182c73d060d42ea14e0122c0eba858047ed9948a8d72d2ac0b6532804763000c9323051a5bb41b1ae57d4ae130e3b74dc2b056b2dbb6168100b7640043fad9201001e1d7724e810750b753280407087e07291a55790ed7548046c06c5ffdeb99f14d860b52201f0854932b043c1c843bc2d4a9968c94a3985210905b802dd4860137f 0x1fc65429050ac05b43b4062a56d8ed96e0ee19c818a7062e5b9938819306f66f40b87318052852acbccefc83a43663690b72108059dbf258864100b874205ffadf658a813e7d96ea3b05bfa1258ca8101eb1edb25be8ec14eb001862060c818267fc7f44ee063ac1ac18818e25f25aa4b84a266e63c5fa4243743aa6ee07543280401950dc147ca65431904180e31f8df848e81853841b4ef6994c424128dddea1e99ec2994842414259328ec14664e4b96dc3b061ee592817e47c2e14c6010b852180617728e8185dc32a05ce9588054fdfe9950e413b2ca654390418bca9854390418b24d7b29950864116300b865404f11ee95b8dca6a0595328ec15ec021ee59681b9dca6a05cbd7a64c7282c1b94ca3b06e5b28ec187b931a061ee50a81429631a06e7718e81631ca0b040000004f055a4da418a1a9654390437259601654c93b0403724c810fc263b8dc65a043f003658c017a506286d5358ec187b542a0407b2061848c88988cc8d4c9d889de88dc2f42a42881d8e10c9418ba67034c33533e0c58ccc42b11c189bf254864132832a008c08cdde88c4c948d14d1ec02ec280c3230dc93180418b766d248f1f952848d4186877f23d23e23fb8dc93a05dd88cc8882941c8933133a06e0ed85480617724e813f85687227b6062a0183b76252c73e2e8c96f93b049948faa1b24ec12b8)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x5de55ed9fd0841920064902d01c55cff1908641fa64219040319514146a46c0f1b8dc64a06df71928100db96304cc81879a9843190402e1d40175b964a04b842982c806e162d42d064898c50c5fb41920064c9085d82c10b8742805af5397f2990e41a642109051a4ccc36190a014343344622b5fa643090558c85d0c2810638800bd625425063e98a50a5a8dbcdf9418f8064a819ad241d50c6010054324059cd300b8752057c8186a062e13e8182c179b7dc96a041b818bd1c92932dfbd5343618ca01460350e8d83e9884241984a62b0400b56653a0006542704f981d57f0ff018f162042067a6ea7bc064d018ef064842d42d81a418ba062e002e1c88100762000401d0848100762100402dd0941061f4019481c100b874604bd82e10860124215086010b54218041508420107854b873a0485d8c2810dc98580539bf298c24142d0029019240a566a062fc18f106384400653230554d6667671b7d965a044ac00a15e93e90648428828c18be5ed3ed063ec18bc063b874293293f5984a63b0403f259417374cff508edf7196810dc975806a5d50e413d9a90f8495d880063dd6fdac418bc063a16f7f2994241fca621905ccc372a160143a854a62b0402e1d5010b87538042e615201574985a63b042e14ca01001c56e4ee58dc18ac062f818ae0d9632804c547632a04facbdc2e1d5201 (cond (Nat.blt j 14) 0x137900035d94c17e97b936036a47a330478420061acbe4cc93d53bcbad2a0012340df8dfcdc819ef76606490dcdae019a1065d51cce8dad0e0ba87480419f5065e0e85a84ea8197e067c1aec036e18c100ba86605b952d5daddfc187100ba632042e98c2010ba63280403698d010648c0194c0017f8676666006432206d9368ec12e600b864604bc4e8858cce96c55fe12a54e814714703e43a63e73a4001974065a1198dd819a64f700eda8405a980065c01976066881972135066c5dadbedb95a8519d2859e41e4c4a94bd677fca6549041cc372a12010bc4f55350be0e60678c1c5509d86c12ce264fca63190615298ec10b15700543208042e610a01064b210a986c1327610a07f2984241001b84a99c91c9bc1cc019a40659419776703b2a984219049723066e419c3610ca010d8420806a5d08641427631a042983725d2014a87bc3401d8c801427310a041920770004859a51a599c37260a01064ec19a06b04326fc06440bd4196d281b818ee7019b80d8210804193c087432804bc1482df619281b7d964a0402990d4147d6bffa64319060a58c6812f4fa63109040064c83dc197763f43f6a74296f36c74c193466346306590182f77156d00721000419ba00742110401d084c10ab77e063f02a82e1d060100b7424054a019a46ec4f4466100336365a96421904d8800ef63b43b565 0x41859c03b419b93e26e206e3eb7284f83b2066fc54713ed07d6362e24b600b854406e36152815725a65303a236036133ab8dc95a051a5c9cd851fcd88d8d0ccd900190b04fc19bd066c41b0ee8eed2bcefdbc1c893c019b53be6be06a3e77244f477807a3ea069fca843905cfc182f5fb065cc34b2a76c95b04db53d8013c0693b73b87214f1060b57e419b8068a9bd5c066e819ae066c92b0eedaecef1db4eacdf4df96850994c2814ae3ee37a004e819ced4ed819597fd065cc19b8066b12a8ee9cf5bf53ac19b03b96b93e26ff4ef3a9ca842190474ac0b64328055f4daadb6a128106490196ab7da84a047b4da57cc1827262087ccd88fe0d809814953bcc3b3004d4188e90ec0ec41a2177853a420b7da85a04cf4fd401330603ae3af6f84e879206898026108c136306881bac19b006691288ec9e9d063f0bc6e36f54e3066a0ec5ac4ee9d8ddc4928227832b0b43a53a0004c5e3ac3ad710068910a1fd019af0668c19a74a13b06b03b96f64e67623ff7f64273eb0d7642804faedf6a1a816ec06498eb1d2ea0e8108dc90a8dd0ce80066ac197f0668d1f4eb1ab183b56f24e2ca8531904dfdd3614e8147f4fa77e3202fe42800e816ccfe0012958e90e95da0cf002dd91013e30d7432804035d9101445067e4ff419a4065e0197c4763a56a53ae6eb4bb067d1afdcdc23f40a82ff374)) (cond (Nat.blt j 16) 0x12785265f9279ca8f93b05d760ca815612740018663b367806ac8193e0629b2a14864127b0b62108055d192e14a81b6d852a0419a0001806882bcff4ff81a7073b0688019f44f24227f70a06af12c7a500a963005cc82b02801a74067dd081c810a5b3f0069b5f9019a23f17665367b27303e246b5e646c4f44ad0784f72336606624fb46f2220019b57868019fe067c82b4fecff13c1081fd41f9ab419f63ff6ff0ab4287655355a57b1069b8de41911b8c0dc9538053cc35d8ca013ae0d76208049d435d88601060b41a2253534036dc8c123400b7620058ec19ad061aedb72568142f0b65318048e82d8c420136c985320904a808d801750a23f03f10698c19f30679c19eb4e53f46f40a03fd36e0ba86180419a961272d3f47e90726a10fe7257375250735797a5062edf9ddd4a2694b34ee2280086211041a89dc9e192ea0a81065ac196f2742720b7620804018c80810c8c2db6a1681061d08c4037a748532a04186c532c90b049d94dc9ad494df0016b067a419bd067841e0f98f9d2ecfa9ba81d8fcc43f6068e4d910e51d02ea1ce010698418fb063bd39898ea3254e8142437b06480dd51d51a401680753e33e40730ba8728058d019e5066e419bd4b73e66e63ef0660a1748432a051d95dd3800210848100f94350418f14372ac0058c1c0ef8efc1a316fc0678419b54b33e37b8 (cond (Nat.blt j 17) 0x52c403b615415b246e06090fb5ad8f92a3550a815214b53e40031e10ee43c43d06abdde83b1353f3d2bca0629838018a4068fc1edab917ec3ae068cc1a375314607604695340b247b4b74ef77e47cb76d95b051ad0f4fb019b74ad0b84bc0b30b4006fc3b10e90ec1aad7780ea454f4d4ad2018a4068f41e5ab0f7ea00eda86042f41ab17a156d00dc86605e895c90b01a287be062b99e819f2a76d95b0483ec5303fd621a8d954a052812c52a00324c141842930b0401b80e543343406a99dc438ca536192982dddf55b509c27b9062a49b59e51cd390d817f4fe401b70e42a9250990c90cc1aa37fa066e1de95996f043372774a2472062f0a90dcc19a4372a7dc85a04cdc03b69d0127f5272a1060909f8aa818fc06588a8dc91888a90a9401b40e142f4300bf06e6a106a89db4653200da863052843529068c41a25068a548d0c9cc90ecefc036a14c15a1062c5a8d2c8a9c1a000095437058e57d548c01af068b41a21068942f10a90ad3fd0b9cb82e90dddd15910bc1a2b060902b5af01b4e4001d8c90166b633061fc33ba219fc036e14c1062b15f001ac068a819fe068882e509d0a13f10adcac2dd0d0b359fddc55859a4187d43706a76f53d06306a8cfec1a787ef066b54ed6c5ef4cb09b11dd19c18b1368065e49b8cb41dedb721681275066a29d724ec12707f927f064ec1937 0x418ac7740d864380465a23c196d15094fe41929061dc1af80658d39c19f932c0f96b72f6064f419eb63dca8f94b04eddd7610e81063ac3b5d4a01069817882800064b419277632e85f74072124c0063f9bc9ab0e2420030095430040063edaa4b06bec02614c412e37bc272a150641a85c94b072a15024129da5df4b1aa53f737314a4060196006782a325528186a954a054f1498fa9cb818fa4aa3d0c9442c10018f26a0007632605ecdaac36150e015e8195d42c511ff2550241065410805d81dd3f25042411a053586a943a05cb13f8067973327f25506413ec0753e00619818f0a84c91b044534001a6f281aa1069d58a8036a10c10a746c061d589d8841abe064b419217a96a167b79f94ef418ed076320804bbd2a8fede7e65be0087541044a8d953a055a5cb14bfe5504241001a7b0ba8758041ab4069b9198306be558018e93264b17b1566a8c943a0401e8069981a3a068f83d518d1914e01ab64677a17670f30a24706b56959964b661fcca1024736bb067f4fe0d5001c94079c3d118918dea95d90d81ab3060a97b12d0fe419b408fc0e8d2a0da00198acf1e60f34614620f1615912c52a153f05b5007943c91811857a90d01ab1060a03c1756307f6b206acddf934b354753b38562a321060e0192c4ee0698c1a37068ed4d5191d911b5ea15d0e80cb0cc4cb8e84faddb615281))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x130186406c8c1aaa0b22019a8069f9bf13d4b381a6468197e3393419a46f8068f17a53e4f065c01b700a00ed7638056dd7b17b865a14655667a9065d418f5063cc2a85729597fd7d82b2a17652c15f35ba832910b056e819f55b8a84d91b0400ad066d41d82e97ed7c8006ce02b0032a11410668418c1a776f54ee5e35e2060a418f17b90a964380403e5914100cba8004032a10c100cb8470419786ec068c13b41b3bb87c93b041a37a87c93b041b6215bf019aaa86c54b056c42e190e015e74fe5f000fc963040060f05197b9794007f068cc2dd90e016aa06698183a142dd50e013a1c95f94b056e57a9ba1784d8ea1b656c1064fd0bc0063b067aa065d0d85bb00061c418ab06cb81e40150c8410065322056a9ca56d10dc3ad59c83be4f9068accf9ba4196f067f7250c824166c3e9063f950cde9d77252814fd0019a2062b90cb242c1852c91b05d7710e813b9322001c00150c8c14627274fd2265b20f7a8c543a04197c062a1ff0182842806d543714ca0100863110419f26e80763108055c51818a14c681001aae092b01aed7bd7b55bd01f13b06ab41aa106aac1a15fc1afd062b8182c7f463413a4af7e87765e40e90e67e07f81095a548197020343b0d85328053d47f97f56a83bd0b1fd4193f06600182a6327f25e206bec4e039c391d13906aac1a7f57d4ad7be7f67e6066 (cond (Nat.blt j 20) 0x10a306cf01ae306adc1aa506ea419a973506806773106df14b81a7d069d58881ba0532073066dcdc87393f18c10e91c18bd7e58a18b818a5067c5cdc3b654e017ea5e476200c9413051f41931066b57c4389fbcca150281954dc1b06553042c1068a800e506ee419f3063fc1873060ec2ec2b12942bd6d51e419ed066a5d842f82cc75eb5ef10010c40c15ed07a6270086313051f400be541c90b059cc37150e01002fc1a65068dc2f9888060187007606cbc1ab6069e02f94066d01aaa7285215da069c01999066c1c901a685f55256c1b7c5f3081a66068d81a3c7fa06089cd988449c19f20ae0b962c623001b690bd4c19b307506aa5c9d4817d57d0183b0648dfad45976019af7230699d4919069bda065ec1b7b06cb88066d5cbc37250e010aa317897dc37340678819e05ea621060d18ab25bd52c15370a46805f7072069d01b6b50186c06cac1ab20ba4019b006a99c913f53581a6c06206698d855066b1c801a645f152106dbcb89706de01876b86d95b0422f27d4b97f9fa589c2b805a846c7b6065f02c425fd6260ad0aa0a901ed41921061cc2c885fa5e12578819fd5e028006e06c9c1aa2065d10061a01aae069c02d8c066b1c813e4f481a687801d4c841074063edf8d00669dbec1a3f5ec4fc06da8af52066cd70dc9ddae10e81066b9490006b9c03f650c106a069b01b63 0x1060ac183106ae419a3066ad9a58f59caa3710e816324f6069a01a32008632105eedcbc4e90a039d8ca01932c10b05784e901aa36670796690019260094323041a37067d5389aada8805a106ba15fd9cd68818a2063a04f01b16ac1919a00071081b76062c5aac18ab57e6725a16f906285c8d6a8007013a77606a06cf003260d4106177d06b94257c67066557f5a8061fc077477c06b90032e4cc1068d4021d0d812b9000002f055dc1bbd0658c18ed00a984705df802a6154173d063d41a3d068bc1ab7068a41a27068d5eac02e50c01638b95ca4b0403e991417a60b306c8819b46b6b96ca4b05106ba4193f6f956a61486410ed852804d90806afc448cdde8403258dc1067e803194d412e2338002e194a010b9652805692597292c1021ee54e8187b643a04c8419ee00db641048076532805bd997724e810ed652804006d899edaa725be92c11e50d8652804c9c9b6a594864106ad01d48420175b862a0400f906ed41aff17706b94360c820106cf47a99d01b3153b06d9c1b7a068a018b0066d10c9d82c10608c3725ce0106ba82e5d0e016a1fc9741905bfbe9904241327410a0400f1101af716f06af59ac21e353400192e062a019aa7fa7fc62606b91a81bebf2990641001a7e06eb03066a14f54c4183462500cba9304006ea97e019a652f003ac190194184187d0660678419bd)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x5dd1de0193806cb81dee5b712c10771819bb06184183fb9dc43a0617710e8187b932a041b320770a5652ca1b05fcceb01a6d336001c265e065dca4a065b72928107d0ed96580428000818ee06ff818019620aa068d018e606d91bb807c19611795bc5be6b0070b8192506c8d780a89abc03260d817419201f6068d9b7ea1660cb0098321041861068bc19b76f36716a606fa199d4ac1a7d0e7068edfc5ac85c10f99ed7e405b970193e6c18fe5bb06c81ab56f5aec2063b80070856e81aff5b86ac5bc6c193d6818fd6ba6e31f3068cc5d587e71630ee063ec1b276ad063cc19bb0628c3b027ed069e44f82ec3d17c405b906bf96ddaad6eda064f19063f1ae419246e25a51f2068c85d177e6162203b418fa06c9819206aa070a4df019300bc119e835e91be16752b6af66485a943a042f04a96b40068d818a2526167532001aa906bc418b31bb6ac161c95f43b0418b40a953280406b15b15019364c18f61ec068b05b96cc1af86a55b545f804f003250d010ba87080418f8275289062a847e4199c81aec06bb9e98b06a98032500c106296086502c1625624001a6f069b59e1d941a7b210cb142c101aa81bfc16700c954104192066063618186442d1c19b007e5e83ab066b99b85670432c10b041fc1aa901a9c590a5a906bb969d9ed6ac192c2418ec1ea3650e811e106885ed44c41bf8 0x17f0301b2e0dc843806107242c162a841a0437298a01a6c943a069b2552812f306cc0193816701b0682dc07006006106f06e79f541879a7c943a0403729c812381755a7064cc1bf500a765305f982e990e0100654120592a14681854c91b06147242c10a85438047a800c1c21004072d80141ab9004072e002130dc87480401910dc873804010f0dc87280401c18decc019a7b60060617f5006060060c00194062bc0201c610080658c01c197a006066cc0141a2400406bdc019376000573d00559d9002550659c031ec002c196d00a065b802419b90080689801c1af7006071c40141c720063002ea61010043e20035fc005064800181c3b00606d90036ea0c100406d90032ea0c1002070ac01b11002ea108152106db01ab0070941c6a0b87438049d41b71062e4a8419ed5f2006b81d019765819ec065981ec18b806aa81ba2067f1ee15203071a81bb40b60b7062e9cf82f729904241001be506fa41964067a818b606e81ed81aae12f5ee065b819ba070d1fd8182206cc01aa206a8019626b27ae07e07d77e068c0cbc036e50c10ad87b943a041b6406cf019ba7740a10b00af07d7feb8d965a041f41a7785d943a04cfc00679418b106dedec41aa96d7a41969070bc196f06fb01b3d0ed9438041b7e06dc81b6006091fc1ff019b6770068e81b2a069f01a7a00c964104036590417e80aa) (cond (Nat.blt j 24) 0x10b00b90b6181bc1966303b6992010dca648069b254e8106d969b714e81060c000b60b70be0ab0b10e50e63c2d42d02f470ba6428041b22071e0c9c3729d2010065210041d8ab59c57f08a5d2a14a81853c90b0454e56ad7b9002ac2c02c42fd1482b42943802b82a02dc2bc1afd071ccc881ccaa99b97e57e8185ec699324ec164a853a041b214f246c100c8535058aa0c68167d831c90b0400c19ea0030a3060c400c2d97fc00c2d5a9000c1fd7f00081c330040ad069d00101f83250ca010020ae67d001e01ac1a81e82b82801d01f42b41f81d81fc1d3c064b0193c06d98519a1d8cce06cf81bec060f0186020906328b060a06d9db17a04069067237065d9b331729b710e810eda62804007f0a407a07306807c0750670ab07707d0ac07107b064e4029d0d810eda438040369d041201b38060e81b60064981836a7dc43a043b69da0176a843a046b56fc196b69ffdb06f8c1d33458a9daa10a81762301b6486c954a05435206bfd8aa1468123370898006e75f0a20720a10730a0070067062ad4070a489d526c1a95bb20473f308a81d90420165daa1528101a07f06f07007e06b06406e062a11489a46996e217250e810a85328041bbc065e17854c90b04007306e06906c0629019600a8643806193246c12837218e0122806bcc04c1a01d81bde077063062075066064f018a006ff8b 0x1002101aec0044803214cc1003240084c82b8ca8012828f12e242c44c44c0b1290ba32a06376a532a0419b876dc83a05954dc83a04182d5803b6950106ca57ed6bd50aa46c10029c4ac3d449c2ac4a03fc5323a7dc83a059cc19b261b0020643290020657f4003e44944981c370688c1cf7081ce90b0065c56071841921003cc80fd0631341261220a60c4903e81c6464a832a05733766d66e0744c2d5bddef80083e02dc00960020a00a32ff0041210dc8648040104b819800c4c4032a19c10130f6076543e83e01f04a81e03ec3f03e43cc19003299541a62c90b05a8c3b6952013046612f1061ec2882e94ca01a5dc83a04197f3282400f0341d83cc3a03d0f0f50ea0f2077789a6c532a041aab0a8a6c932a058f41a02a150a01065ec40708c19ef070b41ce3063b69f70ca81a6dc32a041e970a10627f100d0e70ef0be0ed7bc76a832a041c7b07806bad5c41b3f5ac072d56bc00f10ee2c3ac2e03883b41da606e801978070c81b7a0dc853805ee41865262a7dc53a05daa14a810740060620ba6318040141802e988601003075e80081d7b002f83cc3c8390385c0650ec0eb6c38838c2e01b30441ca63350a640af5a858b08e5250e74a853a04800ba64405fa0dcc2e90ca01067a5bf58cb242c1a4dc63a05f9829c3b690a0142a851a0400eb0bb)))))

theorem ok : empty (outer blk 25 700 26 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_case1Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 25 700 26 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1933 : CC8.value h 1933 = h 7 8 13 := CC8.value_turn h 7 8 13
    have v1963 : CC8.value h 1963 = h 7 10 11 := CC8.value_turn h 7 10 11
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2509 : CC8.value h 2509 = h 9 12 13 := CC8.value_turn h 9 12 13
    have v2765 : CC8.value h 2765 = h 10 12 13 := CC8.value_turn h 10 12 13
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · revert h678
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1656]
      cases h 6 7 8 <;> decide
    · revert h789
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1929]
      cases h 7 8 9 <;> decide
    · revert hl
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1383, v2202]
      cases h 5 6 7 <;> cases h 8 9 10 <;> decide
    · revert hl
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1383, v2202]
      cases h 5 6 7 <;> cases h 8 9 10 <;> decide
    · revert hr
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110, v2202]
      cases h 4 5 6 <;> cases h 8 9 10 <;> decide
    · revert hr
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110, v2202]
      cases h 4 5 6 <;> cases h 8 9 10 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475, v1383]
      cases h 9 10 11 <;> cases h 5 6 7 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475, v1383]
      cases h 9 10 11 <;> cases h 5 6 7 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021]
      cases h 11 12 13 <;> cases h 11 13 14 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 12 13 <;> cases h 11 13 14 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291, v2765]
      cases h 1 2 3 <;> cases h 10 12 13 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3567, v2509]
      cases h 13 14 15 <;> cases h 9 12 13 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3567]
      cases h 13 14 15 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1933]
      cases h 7 8 13 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1963]
      cases h 7 10 11 <;> decide
  · intro a b c d e ab bc cd de hx
    exact hc (Or.inl ⟨a, b, c, d, e, ab, bc, cd, de, hx.1, hx.2.1, hx.2.2⟩)
  · intro a b c d e f ab bc cd de ef hx
    exact hc (Or.inr (Or.inl ⟨a, b, c, d, e, f, ab, bc, cd, de, ef, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2⟩))
  · intro a b x y u v ax xy yb au uv vb hx
    exact hc (Or.inr (Or.inr (Or.inl
      ⟨a, b, x, y, u, v, ax, xy, yb, au, uv, vb, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2⟩)))
  · intro a b x u v w ax xb au uv vw wb hx
    exact hc (Or.inr (Or.inr (Or.inr
      ⟨a, b, x, u, v, w, ax, xb, au, uv, vw, wb, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2⟩)))

end OMACombCase1


namespace OMACombCase2


/-!
# A packet case by compact linear resolution

We assume a packet table on sixteen labels with the fixed values listed in `pins`,
and that the table has no cup-cap witness. These assumptions give a set of clauses
over the variables `turn a b c` (the value `h a b c`): the packet stripes, no positive
five-chain, no negative six-chain, no (4,4) witness, no (3,5) witness, and the pins.

Every clause is named by a 28-bit code and rebuilt by `premise`; `premise_sat` proves
it once for all codes. Clauses are pairs of bit masks. The certificate is a stream of
references: each derived clause is the linear resolvent of the clauses it names, and is
computed by the kernel, not stored. Derived clauses live in a binary trie. The last
derived clause must be empty.
-/

namespace CC8

abbrev Lit := Nat × Bool
abbrev Clause := List Lit

def flip (l : Lit) : Lit := (l.1, !l.2)
def Holds (v : Nat → Bool) (l : Lit) : Prop := v l.1 = l.2
def Sat (v : Nat → Bool) (c : Clause) : Prop := ∃ l ∈ c, Holds v l

abbrev P := Fin 16
abbrev Table := P → P → P → Bool

def turn (a b c : P) : Nat := 256*a.val + 16*b.val + c.val
def digit (n : Nat) : P := ⟨n%16, Nat.mod_lt _ (by decide)⟩
def value (g : Table) (n : Nat) : Bool := g (digit (n/256)) (digit (n/16)) (digit n)
def lt (x y : P) : Bool := Nat.blt x.val y.val

theorem lt_sound {x y : P} (h : lt x y = true) : x < y :=
  @Nat.le_of_ble_eq_true (x.val + 1) y.val h

theorem value_turn (g : Table) (a b c : P) : value g (turn a b c) = g a b c := by
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  unfold value turn
  congr 1 <;> apply Fin.ext <;> simp only [digit] <;> omega

def stripe (x y z : Nat) : List Clause :=
  [[(x,false),(y,true),(z,false)],[(x,true),(y,false),(z,true)]]

def quads (a b c d : P) : List Clause :=
  let x := turn a b c; let y := turn a b d; let z := turn a c d; let w := turn b c d
  stripe x y z ++ stripe x y w ++ stripe x z w ++ stripe y z w

def trueRow : Clause := [(0,true),(0,false)]

def pins : List Clause :=
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,true)],[(3038,true)],[(291,false),(2765,false)],[(291,false)],[(3294,false)],[(3567,false),(2509,false)],[(3567,false)],[(1933,true)],[(1963,false)]]

def premise (code : Nat) : Clause :=
  let tag := code % 16
  let a := digit (code >>> 4)
  let b := digit (code >>> 8)
  let c := digit (code >>> 12)
  let d := digit (code >>> 16)
  let e := digit (code >>> 20)
  let f := digit (code >>> 24)
  if Nat.beq tag 15 then pins[code/16]?.getD trueRow
  else if Nat.blt tag 8 then
    (if lt a b && (lt b c && lt c d) then (quads a b c d)[tag]?.getD trueRow else trueRow)
  else if Nat.beq tag 8 then
    (if lt a b && (lt b c && (lt c d && lt d e)) then
      [(turn a b c,false),(turn b c d,false),(turn c d e,false)] else trueRow)
  else if Nat.beq tag 9 then
    (if lt a b && (lt b c && (lt c d && (lt d e && lt e f))) then
      [(turn a b c,true),(turn b c d,true),(turn c d e,true),(turn d e f,true)] else trueRow)
  else if Nat.beq tag 10 then
    (if lt a b && (lt b c && (lt c d && (lt a e && (lt e f && lt f d)))) then
      [(turn a b c,false),(turn b c d,false),(turn a e f,true),(turn e f d,true)] else trueRow)
  else if Nat.beq tag 11 then
    (if lt a b && (lt b c && (lt a d && (lt d e && (lt e f && lt f c)))) then
      [(turn a b c,false),(turn a d e,true),(turn d e f,true),(turn e f c,true)] else trueRow)
  else trueRow

theorem trueRow_sat (v) : Sat v trueRow := by
  cases h : v 0 <;> simp_all [Sat, Holds, trueRow]

theorem read_sat {v} {db : List Clause} (hm : ∀ c ∈ db, Sat v c) (i : Nat) :
    Sat v (db[i]?.getD trueRow) := by
  cases h : db[i]? with
  | none => exact trueRow_sat v
  | some c => exact hm c (List.mem_of_getElem? h)

def Packet (g : Table) : Prop := ∀ a b c d : P, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)

theorem quads_sat {g : Table} (hp : Packet g) {a b c d : P} (ab : a < b) (bc : b < c)
    (cd : c < d) : ∀ r ∈ quads a b c d, Sat (value g) r := by
  have pa := hp a b c d ab bc cd
  intro r h
  simp only [quads, stripe, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at h
  revert pa
  rcases h with h|h|h|h|h|h|h|h <;> subst r <;>
    simp only [Sat, Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left, value_turn] <;>
    cases g a b c <;> cases g a b d <;> cases g a c d <;> cases g b c d <;> first | decide | simp

theorem clause_of {v : Nat → Bool} {c : Clause} (h : (∀ l ∈ c, v l.1 = !l.2) → False) :
    Sat v c := by
  refine Classical.byContradiction fun hn => h ?_
  intro l hl
  obtain ⟨i, t⟩ := l
  have hne : v i ≠ t := fun e => hn ⟨(i, t), hl, e⟩
  cases hv : v i <;> cases t <;> first | rfl | exact absurd hv hne

theorem premise_sat {g : Table} (hp : Packet g) (hg : ∀ r ∈ pins, Sat (value g) r)
    (n5 : ∀ a b c d e : P, a < b → b < c → c < d → d < e →
      ¬ (g a b c = true ∧ g b c d = true ∧ g c d e = true))
    (n6 : ∀ a b c d e f : P, a < b → b < c → c < d → d < e → e < f →
      ¬ (g a b c = false ∧ g b c d = false ∧ g c d e = false ∧ g d e f = false))
    (n44 : ∀ a b x y u v : P, a < x → x < y → y < b → a < u → u < v → v < b →
      ¬ (g a x y = true ∧ g x y b = true ∧ g a u v = false ∧ g u v b = false))
    (n35 : ∀ a b x u v w : P, a < x → x < b → a < u → u < v → v < w → w < b →
      ¬ (g a x b = true ∧ g a u v = false ∧ g u v w = false ∧ g v w b = false))
    (code : Nat) : Sat (value g) (premise code) := by
  unfold premise
  dsimp only
  split
  · exact read_sat hg _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      exact read_sat (quads_sat hp (lt_sound h.1) (lt_sound h.2.1) (lt_sound h.2.2)) _
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      apply clause_of; intro hc; apply n5 _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      apply clause_of; intro hc; apply n6 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      apply clause_of; intro hc; apply n44 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5) (lt_sound h6)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      apply clause_of; intro hc; apply n35 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5) (lt_sound h6)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  exact trueRow_sat _

/-! ## Clauses as bit masks -/

/-- A clause: bit `i` of `p` is the literal `value i`, bit `i` of `q` is its negation. -/
structure Cl where
  p : Nat
  q : Nat

def CSat (g : Table) (c : Cl) : Prop :=
  ∃ i, (c.p.testBit i = true ∧ value g i = true) ∨ (c.q.testBit i = true ∧ value g i = false)

def taut : Cl := ⟨1, 1⟩

theorem taut_sat (g : Table) : CSat g taut := by
  cases h : value g 0
  · exact ⟨0, Or.inr ⟨by decide, h⟩⟩
  · exact ⟨0, Or.inl ⟨by decide, h⟩⟩

theorem tb_or (x y i : Nat) : (Nat.lor x y).testBit i = (x.testBit i || y.testBit i) :=
  Nat.testBit_or x y i

theorem tb_and (x y i : Nat) : (Nat.land x y).testBit i = (x.testBit i && y.testBit i) :=
  Nat.testBit_and x y i

theorem tb_one (u i : Nat) : (Nat.shiftLeft 1 u).testBit i = decide (u = i) := by
  show (1 <<< u).testBit i = _
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

def addLit (c : Cl) (l : Lit) : Cl :=
  cond l.2 ⟨Nat.lor c.p (Nat.shiftLeft 1 l.1), c.q⟩ ⟨c.p, Nat.lor c.q (Nat.shiftLeft 1 l.1)⟩

def ofClause : Clause → Cl
  | [] => ⟨0, 0⟩
  | l :: ls => addLit (ofClause ls) l

theorem addLit_mono {g : Table} {c : Cl} (l : Lit) (h : CSat g c) : CSat g (addLit c l) := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨x, t⟩ := l
  refine ⟨i, ?_⟩
  cases t
  · show ((c.p).testBit i = true ∧ _) ∨ ((Nat.lor c.q (Nat.shiftLeft 1 x)).testBit i = true ∧ _)
    rw [tb_or]
    rcases hi with h | h
    · exact Or.inl h
    · exact Or.inr ⟨by rw [h.1]; rfl, h.2⟩
  · show ((Nat.lor c.p (Nat.shiftLeft 1 x)).testBit i = true ∧ _) ∨ ((c.q).testBit i = true ∧ _)
    rw [tb_or]
    rcases hi with h | h
    · exact Or.inl ⟨by rw [h.1]; rfl, h.2⟩
    · exact Or.inr h

theorem addLit_hit {g : Table} (c : Cl) (l : Lit) (h : Holds (value g) l) : CSat g (addLit c l) := by
  obtain ⟨x, t⟩ := l
  refine ⟨x, ?_⟩
  unfold Holds at h
  cases t
  · show ((c.p).testBit x = true ∧ _) ∨ ((Nat.lor c.q (Nat.shiftLeft 1 x)).testBit x = true ∧ _)
    rw [tb_or, tb_one]
    exact Or.inr ⟨by simp, h⟩
  · show ((Nat.lor c.p (Nat.shiftLeft 1 x)).testBit x = true ∧ _) ∨ ((c.q).testBit x = true ∧ _)
    rw [tb_or, tb_one]
    exact Or.inl ⟨by simp, h⟩

theorem ofClause_sat {g : Table} : ∀ (cl : Clause), Sat (value g) cl → CSat g (ofClause cl) := by
  intro cl
  induction cl with
  | nil => intro h; obtain ⟨_, hl, _⟩ := h; exact absurd hl List.not_mem_nil
  | cons l ls ih =>
    intro h
    obtain ⟨x, hx, hv⟩ := h
    show CSat g (addLit (ofClause ls) l)
    rcases List.mem_cons.mp hx with e | hx'
    · subst e; exact addLit_hit _ _ hv
    · exact addLit_mono l (ih ⟨x, hx', hv⟩)

/-! ## Resolution on masks -/

theorem pow2_of_and_pred : ∀ R : Nat, R ≠ 0 → R &&& (R - 1) = 0 → ∃ u, R = 2 ^ u := by
  intro R
  induction R using Nat.strongRecOn with
  | ind R ih =>
    intro h0 h
    rcases Nat.mod_two_eq_zero_or_one R with hk | hk
    · have hR : R = 2 * (R / 2) := by omega
      have hk0 : R / 2 ≠ 0 := by omega
      have : (R / 2) &&& (R / 2 - 1) = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        have := congrArg (fun x => x.testBit (i + 1)) h
        simp only [Nat.testBit_and, Nat.zero_testBit] at this ⊢
        rw [Nat.testBit_succ, Nat.testBit_succ] at this
        rwa [show (R - 1) / 2 = R / 2 - 1 by omega] at this
      obtain ⟨u, hu⟩ := ih (R / 2) (by omega) hk0 this
      exact ⟨u + 1, by rw [hR, hu, Nat.pow_succ]; omega⟩
    · have : R / 2 = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        have := congrArg (fun x => x.testBit (i + 1)) h
        simp only [Nat.testBit_and, Nat.zero_testBit] at this ⊢
        rw [Nat.testBit_succ, Nat.testBit_succ] at this
        rw [show (R - 1) / 2 = R / 2 by omega] at this
        simpa using this
      exact ⟨0, by omega⟩

/-- the lowest set bit -/
def low (c : Nat) : Nat := Nat.xor c (Nat.land c (Nat.sub c 1))
/-- `x` is a power of two inside `c` -/
def single (c x : Nat) : Bool :=
  Nat.beq (Nat.land x (Nat.sub x 1)) 0 && (!Nat.beq x 0 && Nat.beq (Nat.land c x) x)
/-- `a` without the bits of `x` -/
def drop (a x : Nat) : Nat := Nat.xor a (Nat.land a x)

theorem tb_drop (a x i : Nat) : (drop a x).testBit i = (a.testBit i && !x.testBit i) := by
  show (a ^^^ (a &&& x)).testBit i = _
  simp only [Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases x.testBit i <;> rfl

theorem single_bit {c x : Nat} (h : single c x = true) : ∃ u, x = 2 ^ u ∧ c.testBit u = true := by
  unfold single at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hx0 : x ≠ 0 := fun e => by rw [e] at h2; exact absurd h2 (by decide)
  obtain ⟨u, hu⟩ := pow2_of_and_pred x hx0 (Nat.eq_of_beq_eq_true h1)
  refine ⟨u, hu, ?_⟩
  have h3' : Nat.land c x = x := Nat.eq_of_beq_eq_true h3
  have := congrArg (fun y => y.testBit u) h3'
  simp only [tb_and, hu, Nat.testBit_two_pow_self, Bool.and_true] at this
  exact this

/-- resolve on a variable that is positive in the first clause and negative in the second -/
theorem resolve_core {g : Table} {ap aq bp bq u : Nat} (_hau : ap.testBit u = true)
    (_hbu : bq.testBit u = true) (ha : CSat g ⟨ap, aq⟩) (hb : CSat g ⟨bp, bq⟩) :
    CSat g ⟨Nat.lor (drop ap (2 ^ u)) bp, Nat.lor aq (drop bq (2 ^ u))⟩ := by
  cases hv : value g u
  · obtain ⟨i, h | h⟩ := ha
    · have hi : u ≠ i := fun e => by subst e; rw [hv] at h; exact Bool.false_ne_true h.2
      refine ⟨i, Or.inl ⟨?_, h.2⟩⟩
      show (Nat.lor (drop ap (2 ^ u)) bp).testBit i = true
      rw [tb_or, tb_drop, Nat.testBit_two_pow, h.1]; simp [hi]
    · refine ⟨i, Or.inr ⟨?_, h.2⟩⟩
      show (Nat.lor aq (drop bq (2 ^ u))).testBit i = true
      rw [tb_or, h.1]; rfl
  · obtain ⟨i, h | h⟩ := hb
    · refine ⟨i, Or.inl ⟨?_, h.2⟩⟩
      show (Nat.lor (drop ap (2 ^ u)) bp).testBit i = true
      rw [tb_or, h.1, Bool.or_true]
    · have hi : u ≠ i := fun e => by subst e; rw [hv] at h; exact Bool.false_ne_true h.2.symm
      refine ⟨i, Or.inr ⟨?_, h.2⟩⟩
      show (Nat.lor aq (drop bq (2 ^ u))).testBit i = true
      rw [tb_or, tb_drop, Nat.testBit_two_pow, h.1]; simp [hi]

/-- Linear resolution step: the first clash, positive in `a` first. No clash keeps `a`. -/
-- The first test reads all four masks, so the kernel evaluates them here and no chain of
-- unevaluated clauses builds up.
def resolve (a b : Cl) : Cl :=
  let c1 := Nat.land a.p b.q
  let c2 := Nat.land a.q b.p
  cond (Nat.beq (Nat.lor c1 c2) 0) a
    (cond (Nat.beq c1 0)
      (let x := low c2
       cond (single c2 x) ⟨Nat.lor (drop b.p x) a.p, Nat.lor b.q (drop a.q x)⟩ taut)
      (let x := low c1
       cond (single c1 x) ⟨Nat.lor (drop a.p x) b.p, Nat.lor a.q (drop b.q x)⟩ taut))

theorem resolve_sound {g : Table} {a b : Cl} (ha : CSat g a) (hb : CSat g b) :
    CSat g (resolve a b) := by
  obtain ⟨ap, aq⟩ := a
  obtain ⟨bp, bq⟩ := b
  unfold resolve
  dsimp only
  cases Nat.beq (Nat.lor (Nat.land ap bq) (Nat.land aq bp)) 0
  case true => exact ha
  cases Nat.beq (Nat.land ap bq) 0
  · cases hs : single (Nat.land ap bq) (low (Nat.land ap bq))
    · exact taut_sat g
    · obtain ⟨u, hu, hcu⟩ := single_bit hs
      show CSat g ⟨Nat.lor (drop ap (low (Nat.land ap bq))) bp, Nat.lor aq (drop bq (low (Nat.land ap bq)))⟩
      rw [hu]
      rw [tb_and] at hcu
      simp only [Bool.and_eq_true] at hcu
      exact resolve_core hcu.1 hcu.2 ha hb
  · cases hs : single (Nat.land aq bp) (low (Nat.land aq bp))
    · exact taut_sat g
    · obtain ⟨u, hu, hcu⟩ := single_bit hs
      show CSat g ⟨Nat.lor (drop bp (low (Nat.land aq bp))) ap, Nat.lor bq (drop aq (low (Nat.land aq bp)))⟩
      rw [hu]
      rw [tb_and] at hcu
      simp only [Bool.and_eq_true] at hcu
      exact resolve_core hcu.2 hcu.1 hb ha

/-! ## The clause database: a binary trie keyed by `index + 2 ^ D` -/

inductive DB where
  | e : DB
  | n : Cl → DB → DB → DB

def DB.get : DB → Nat → Cl
  | .e, _ => taut
  | .n v l r, k => cond (Nat.beq k 1) v
      (cond (Nat.beq (Nat.land k 1) 0) (DB.get l (Nat.shiftRight k 1)) (DB.get r (Nat.shiftRight k 1)))

/-- A node whose new left (right) child is evaluated before the node is built: the trie never
holds a chain of pending updates. -/
def DB.nl (v : Cl) (l r : DB) : DB :=
  match l with
  | .e => .n v .e r
  | .n a b c => .n v (.n a b c) r

def DB.nr (v : Cl) (l r : DB) : DB :=
  match r with
  | .e => .n v l .e
  | .n a b c => .n v l (.n a b c)

def DB.set : Nat → DB → Nat → Cl → DB
  | 0, t, _, _ => t
  | f + 1, .e, k, x => cond (Nat.beq k 1) (.n x .e .e)
      (cond (Nat.beq (Nat.land k 1) 0) (DB.nl taut (DB.set f .e (Nat.shiftRight k 1) x) .e)
        (DB.nr taut .e (DB.set f .e (Nat.shiftRight k 1) x)))
  | f + 1, .n v l r, k, x => cond (Nat.beq k 1) (.n x l r)
      (cond (Nat.beq (Nat.land k 1) 0) (DB.nl v (DB.set f l (Nat.shiftRight k 1) x) r)
        (DB.nr v l (DB.set f r (Nat.shiftRight k 1) x)))

def Good (g : Table) : DB → Prop
  | .e => True
  | .n v l r => CSat g v ∧ Good g l ∧ Good g r

theorem get_sat {g : Table} : ∀ (t : DB) (k : Nat), Good g t → CSat g (t.get k)
  | .e, _, _ => taut_sat g
  | .n v l r, k, h => by
    have h' : CSat g v ∧ Good g l ∧ Good g r := h
    unfold DB.get
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact get_sat r _ h'.2.2
      · exact get_sat l _ h'.2.1
    · exact h'.1

theorem nl_good {g : Table} {v : Cl} {l r : DB} (hv : CSat g v) (hl : Good g l) (hr : Good g r) :
    Good g (DB.nl v l r) := by
  cases l with
  | e => exact ⟨hv, trivial, hr⟩
  | n a b c => exact ⟨hv, hl, hr⟩

theorem nr_good {g : Table} {v : Cl} {l r : DB} (hv : CSat g v) (hl : Good g l) (hr : Good g r) :
    Good g (DB.nr v l r) := by
  cases r with
  | e => exact ⟨hv, hl, trivial⟩
  | n a b c => exact ⟨hv, hl, hr⟩

theorem set_good {g : Table} {x : Cl} (hx : CSat g x) :
    ∀ (f : Nat) (t : DB) (k : Nat), Good g t → Good g (DB.set f t k x)
  | 0, t, _, ht => ht
  | f + 1, .e, k, _ => by
    unfold DB.set
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact nr_good (taut_sat g) trivial (set_good hx f .e _ trivial)
      · exact nl_good (taut_sat g) (set_good hx f .e _ trivial) trivial
    · exact (⟨hx, trivial, trivial⟩ : CSat g x ∧ True ∧ True)
  | f + 1, .n v l r, k, h => by
    have h' : CSat g v ∧ Good g l ∧ Good g r := h
    unfold DB.set
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact nr_good h'.1 h'.2.1 (set_good hx f r _ h'.2.2)
      · exact nl_good h'.1 (set_good hx f l _ h'.2.1) h'.2.2
    · exact (⟨hx, h'.2.1, h'.2.2⟩ : CSat g x ∧ Good g l ∧ Good g r)

/-! ## The certificate stream

A block is a number whose top set bit marks its end. Tokens are read low bits first, as groups of six
bits: five value bits and a continuation bit. Token 0 ends a derived clause, token 1 is a new premise
whose 28-bit code follows, token `v + 1` refers to the entry `v` places back. -/

def rdv : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, s, v, _ => (v, s)
  | f + 1, s, v, sh =>
    cond (Nat.beq (Nat.land s 32) 0)
      (Nat.lor v (Nat.shiftLeft (Nat.land s 31) sh), Nat.shiftRight s 6)
      (rdv f (Nat.shiftRight s 6) (Nat.lor v (Nat.shiftLeft (Nat.land s 31) sh)) (sh + 5))

-- The test on the resolvent makes the kernel evaluate it at once (a tautology is replaced by `taut`).
def join (acc : Option Cl) (c : Cl) : Option Cl :=
  match acc with
  | none => some c
  | some a =>
    let r := resolve a c
    cond (Nat.beq (Nat.land r.p r.q) 0) (some r) (some taut)

def KEY : Nat := 262144

structure St where
  db : DB
  n : Nat
  acc : Option Cl
  last : Cl

def St.ok (g : Table) (t : St) : Prop :=
  Good g t.db ∧ (∀ c, t.acc = some c → CSat g c) ∧ CSat g t.last

/-- The tokens of one block. -/
def inner : Nat → St → Nat → St
  | 0, t, _ => t
  | f + 1, t, s =>
    cond (Nat.beq s 1) t
      (match rdv 8 s 0 0 with
       | (v, s') =>
         cond (Nat.beq v 0)
           (match t.acc with
            | none => inner f t s'
            | some c => inner f ⟨DB.set 20 t.db (Nat.add t.n KEY) c, t.n + 1, none, c⟩ s')
           (cond (Nat.beq v 1)
             (let c := ofClause (premise (Nat.land s' 268435455))
              inner f ⟨DB.set 20 t.db (Nat.add t.n KEY) c, t.n + 1, join t.acc c, t.last⟩
                (Nat.shiftRight s' 28))
             (inner f ⟨t.db, t.n, join t.acc (DB.get t.db (Nat.add (Nat.sub t.n (Nat.sub v 1)) KEY)),
               t.last⟩ s')))

/-- All blocks. The test on the counter makes the kernel finish a block before the next one. -/
def outer (blk : Nat → Nat) (NB F : Nat) : Nat → Nat → St → St
  | 0, _, t => t
  | f + 1, j, t =>
    cond (Nat.blt j NB)
      (let t' := inner F t (blk j)
       cond (Nat.beq t'.n 0) (outer blk NB F f (j + 1) t') (outer blk NB F f (j + 1) t'))
      t

theorem join_sat {g : Table} {acc : Option Cl} {x : Cl} (ha : ∀ c, acc = some c → CSat g c)
    (hx : CSat g x) : ∀ c, join acc x = some c → CSat g c := by
  intro c h
  cases acc with
  | none => simp only [join, Option.some.injEq] at h; subst h; exact hx
  | some a =>
    simp only [join] at h
    cases hb : Nat.beq (Nat.land (resolve a x).p (resolve a x).q) 0
    · rw [hb] at h; simp only [cond_false, Option.some.injEq] at h; subst h; exact taut_sat g
    · rw [hb] at h; simp only [cond_true, Option.some.injEq] at h; subst h
      exact resolve_sound (ha a rfl) hx

theorem inner_ok {g : Table} (hprem : ∀ code, Sat (value g) (premise code)) :
    ∀ f t s, St.ok g t → St.ok g (inner f t s) := by
  intro f
  induction f with
  | zero => intro t s h; exact h
  | succ f ih =>
    intro t s ht
    obtain ⟨hdb, hacc, hlast⟩ := ht
    rw [inner]
    cases Nat.beq s 1
    · simp only [cond_false]
      generalize rdv 8 s 0 0 = r
      obtain ⟨v, s'⟩ := r
      dsimp only
      cases Nat.beq v 0
      · cases Nat.beq v 1
        · exact ih _ _ ⟨hdb, join_sat hacc (get_sat t.db _ hdb), hlast⟩
        · have hc := ofClause_sat _ (hprem (Nat.land s' 268435455))
          exact ih _ _ ⟨set_good hc _ _ _ hdb, join_sat hacc hc, hlast⟩
      · cases ha : t.acc with
        | none => exact ih _ _ ⟨hdb, hacc, hlast⟩
        | some c =>
          exact ih _ _ ⟨set_good (hacc c ha) _ _ _ hdb, (fun _ h => by cases h), hacc c ha⟩
    · exact ⟨hdb, hacc, hlast⟩

theorem outer_ok {g : Table} (hprem : ∀ code, Sat (value g) (premise code)) (blk : Nat → Nat)
    (NB F : Nat) : ∀ f j t, St.ok g t → St.ok g (outer blk NB F f j t) := by
  intro f
  induction f with
  | zero => intro j t h; exact h
  | succ f ih =>
    intro j t ht
    rw [outer]
    cases Nat.blt j NB
    · exact ht
    · simp only [cond_true]
      have h' := inner_ok hprem F t (blk j) ht
      cases Nat.beq (inner F t (blk j)).n 0
      · exact ih _ _ h'
      · exact ih _ _ h'

def empty (c : Cl) : Bool := match c with
  | ⟨p, q⟩ => Nat.beq p 0 && Nat.beq q 0

def start : St := ⟨.e, 0, none, taut⟩

theorem refute {g : Table} (hprem : ∀ code, Sat (value g) (premise code)) (blk : Nat → Nat)
    (NB F G : Nat) (h : empty (outer blk NB F G 0 start).last = true) : False := by
  have hs := (outer_ok hprem blk NB F G 0 start ⟨trivial, (fun _ h => by cases h), taut_sat g⟩).2.2
  generalize (outer blk NB F G 0 start).last = r at h hs
  obtain ⟨p, q⟩ := r
  simp only [empty, Bool.and_eq_true] at h
  have hp : p = 0 := Nat.eq_of_beq_eq_true h.1
  have hq : q = 0 := Nat.eq_of_beq_eq_true h.2
  subst hp hq
  obtain ⟨i, hi | hi⟩ := hs <;> simp at hi

end CC8

namespace CC8

def blk (j : Nat) : Nat :=
  (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x40160f93210904013ec93210904013c983210904013a97321090401389632109040136f532109040134c5321090401329532109040130943210904012e54321090400a40dcba980400a70edba880400a00dcba880400a30edb98804007c0dcb98804007f0edb8780400780dcb87804007b0edba680400790edba580400ae0ed87580400750edba480400730edb7480400a80fd87480400a60ed874804006d0edb5480400a20ed87380400a00ed872804007e0d8732804007c0ed871804007a0ed87080405ce00fedc504054c00fedc30407403fb6c010166c03b72c0100600feda50405c03b6e9810000003bc100fed950402003b7254101000edb94040240372e48100000033c100edc850402403b6e10100000023c100dcb820406003b6610100000027c100edb740405403b65d0101300ed97204044036e5cc101500ba9760403803b61d0100c00dc87604028036e1cc100d00ba8760402c02ea1c4101a1003661cc101800000ff0403661c4100a00a9861040000010f0402e9d94101500a87630404c02a1d841011300261d94100f280261d8c100800987550402c021d95410090087653040000001f040261d1410040087647040000000f04021d8dc101000c321304038024c854100c009321304028018c84c1008006321104018014c84c1004004321304000000bf0400c840c1 0x1008ec8da61d95241006f46d3fb724e41006ec6cbfb714e41006c3fb654e41008cc8ba61d94e41006d46b3fb710e41006abfb650e41006a3fb610e41008ac89a61d90e410089261d50e41006ac68bfb724a41006a4683fb714a410088c7fa61d94a41008847f261d90a410068c5ebfb724641006845e3fb714641005dbfb6546410059ffb254641005cbfb614641007d47c261d94641005dc5bbfb710641007c47b261d90641005cfb7150641007a261d50641005bc59bfb70c64100593fb64c6410079c78a61d8c6410078261d4c641006fa61d0c641005944f3fb708641004ebfb648641006f46e261d88641006da61d48641006d261d086410069e61908641007984e7b70c864100793fa4c86410078bb64c864100783f24c8641006fb724c8641006f32e4c8641006e869261cc8641006e3258c8641006d85d6618c8641006d068e1d8c8641006cbb14c8641006c32d4c8641006bbe54c8641006b3254c8641006aa614c8641006a3e50c86410069b250c864100692e50c86410068a610c864100682590c8641005fbd50c8641005f3150c8641005ea550c8641003ac38bfb724241003a4383fb714241002fbfb654241005844f261d942410038c2ebfb710241003842e3fb70c241002dbfb64c241004d261d4c241004ca61d0c241002e42c3fb7042410048e618842410058bf0c84241) (cond (Nat.blt j 3) 0x5da150e8100cde9d2d4ac100cd69ee58a8100cce9ee50a8100cc69ed50a8100cbe9ee4ca8100cb69ed4ca8100d84cf21da54ac100cea1d254ac100cb619254ac100ceccda1da50ac100ce4cd21da4cac100cca1d24cac100c961924cac100cba1e590a8100cb21e550a8100bfe1a550a8100ca21e58ca8100c9a1e54ca8100be61a54ca8100c8a1e50ca8100c95da14ca8100cd24cb706c100cca8cb246c100cc24cb246c100cb94cb246c100cb10cb246c100caa4cb146c100ca18cb146c100c990cb146c100c914cb106c100aee9ee1068100ae69ed8868100af6192546c100b9a1ca546c100ae618a546c100be20ca546c100bd9cca546c100bd18ca546c100bc90ca546c100abe18a506c100af4ae21da4c6c100ada1ca4c6c100aa618a4c6c100aca1e54c68100ac21e54868100b910c9946c100b88c995068100b80c87242c100af8c87142c100af0c86542c100aa4a921da4c2c100a9ca8a1da442c100a821e54c281009fa1e4c8281009f21e544281009ea1e4c4281009e21e48428100ab0c85942c100aa8c85502c1007ec7cbfb72a241007e47c3fb725641007dc7bbfb719641007b3fb659641007abfb619641008df2e9d9641008f7f25d9641009a6ea1d96410099c98be61d964100994983a61d96410098c8fb261d9641009848f2e61d96410078c6ebfb715241006e3fb655241 (cond (Nat.blt j 4) 0x400fa7328043e9d8201a7dc93a069fb64e811e516d16900c910304cd801f1cb95409043e02c8db01d90ca0100898dd0af04b8dc88d061ee5710ec11c8d49206b44dc2bcb28c00890dc8ae84b0032e4cc136f2310ed0e700c9431072e54c241cb95319048c0194c4201b95dc4b072e4c424112f0a71a50764218041d884201421530b0403bd3b4edcfe9b0403bb3b2edcf98b0403b0edaf98b0403aeedfe98a0403acedfc98a0403aaedfc97a0403a8edfc87a0403f03afdced87a0403ee3f3baed87a0403f1badc87a040420a98b97b0403a737eedcf95b04037ced8f95b04036fdcfb95a0403aba7edb5a0403a4a7dcb5a0403a276dcb5a0403f7876c95b0403bfa76b95b0403f3876b95b0403ec987a65b0403ef3ea876985b040371368edcf94b040366ed8f94b04036d364edcf54b040362ed8f54b0403afba7dc4b0403e3876c94b0403e1876b94b0403a9a7b964a0403a7a7b864a0403a5a7b954a0403a3a7b854a0403b73b2876954b040339330edcf93b04032eed8f93b04033532cedcf53b04033876dcb3a040377a76b93b0403ab876b93b040373a74b93b040371a74b53b04036fa7b963a04036da7b953a04036ba7b943a04037a874963b04037d378876953b040376874953b040369864953b040377372876943b040370879643a04036e879543a040361869543a04036f 0x41a02e0f84da47a5d0632690627c046827a3d188fa018d4cb042c11f101181191198ae90989f098960c9907c14c7102c13f73bb482f131a91635971a13af0b300ae1091098b982e02d018d92e832e442ed21e85535804e94714a90700fe762805dbb656810bd4a50ed762805db7256812af0e143f2b33ff2e12ff0097653045f05d82881d5a3780b12bc065320804b86e5b716c10fb9648041983ee4ca0156e4f706c11418c3e654b706c10a762180401948401010a46cc5b50bcaa4fd540ac2ff1b9202bc1d084201230642931b0550b0c6c10ed8628042a190a0186dc54a04042c2a23f03ee16634cbae570cac122d3a50a12af216530a054870c2c10a86218042001ea1b714a811a80ed864804000c953304a8c9e4f94f9c037145013a400c5103048dc40e3b95dc3b06e570c6c12eb009b81f91b8371d8a0100c7653049800371850137d00c6103049c0ef89f8dc029d882010a7610804019480011f1952c10b041c03ee54a0106d06c006a170108d0ec03fa5d010703fe0076326045bc4c4bf402e50d410fc0fa0feb878043b69da010fea768055a7fb93a069fee52810a7320804d17e00d943505dbb64e81b8ed93a06e3b652810fe7648043ee0ca010fb8438049e4dbcca4190842010a7432804afdd3b64e810fe74280403ee424700372450133f2a4cb042c11ec76dc93a043b5d8201))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x1432510b0402bd1634f552b0a80a92b300c951504032504413a74673a50b03394a73ef3331635330e70e83273351674b94bf4a500dc8600618b706c1463862c10b043a068802e54d41cb95219044dc7e88d89906f82b4f3be0b207642080550b042c100cc51fcf9ccb44fd2d4fa52c403fa610113833637c5680ac0fe8628043ee18a01b86dc5b051f45ee1d2e4ec100743260432a92bb272e5506412c7e1190a0a3420142a001314e306c076320805286ed93a043d89950cc03264724743720a30a864380590a546c13f6cb9510906e57706c1074320804c994428142c0630ef2802fb12d1274b94ef06c06d069455954991fd2943fa612012fe46a46c36a3fa36233a32048032544c1265b92c51b04032548c148ac47f48ac4841d153ee4a81272842951b045c41d43b610a0186dc93a0613724e81649d03ee58e01b96dc4b04026190410a964380402a1910127f0a843280402e90f94e907d07e2bd46f47547b2ef43b43d0622ad1f9b9dc63a04d3ea3322f82f013000c9503058cb142c1b93c51b041cc032550c1b9c543a04c1fd173b96c53b049685270621950b0418c1801841906bc387d50c824123213e86dc43a04046a1fa0ea0674200bc2781741ac86dc32a041a404f44621ec551b0b890b90c11b9dc53a0520fb96280520096321042a18ca010a76328044a424440e30603fb1f5 0x54b14c14c82bc6d1598ee8fe03ec025951c10b90dc964804ae09d83b6552010b93370ba288ac3b69d20117226e26a13046e00d953505184ec43de9db716c10ea42013d2b00a742080429d08601426310a050994c681c9531090405b20ef00c965104db4dec6b53fd494288dfd3ad3b51fc3c0f8ceecea428c2942e0a84accd94ba43e213718e810a60a7013f548548d148f84ee4e9cdfc28428c4942d132f327f27d26326b109a4cacadc59c7fc2d8ac4d8cb9c60f60b094dc63a049e0292a3b652812e30a40ac0a602e5b152c14524bd17f0a7210804f26e014943faea601000006f04dc468d3e50b53d53ed4bd5941e03fa60e0117c00fec9504db45f55b43faea20136a0fea8780549c3b6a1e0100feca7043f2a1e0136e4ba4bc3ba5a6384983f02ec3f42f0cf0da86dc5b06a3b25a814683b03a837636e0a00700720a3a86c54b049b48e450be07e2b527f0a40ac0bd962c51b0659314ec116f0864328052b004eb4ed3fd2af2fd54fb93a0403258d410be1bd07106d07206e273231070642c51b04bcaa3719281074015d05a93f14c82bc2c0d8803ee610133d16f4e74ad4af0b00ab0730630b206d0b34445ab1670b70a86318051d06b003254d410692750e513722700cf92b0fd05993e14b82ac2b0ce85b13892a8ad8b80518eb040ed86380438cfe428561a925b16022522b1e7137) (cond (Nat.blt j 8) 0x156b1a50dc5328044f0b806d8313f16086dc53a047cc1d85dc88470be2f7015f8fe95a10812d8ea82f83c45e0ba03016bc1b8fd489d5f52c55e55fc3a8884fe5594ffc18cccca1c6844e403150d41954c53b04af4aeca843b47847c69f71528127c2be0eda728045ec3fa192012f00ec0ef52e16d016b57946b0fbc8855ccfcd5850850c500c01d0c90147a2fc2b84a85264b80be1bb105888f90c84d86e06a46d405a70663ed1ff57732b009643704fd9a5aa5e21a95701f842e18c0065320040258c8c14aa0064320052cc2c51dcacc02550d411b60e72720085715753eb5375393f13f916406542180419d3f94a0bc8c804d44d832742701efb95fc3b047a45d0bd53e45a93b45bc5a45b0dd45b85ac0954dc2b065530cac1466628004a003254dc15fa3ea38ff15e993e01f256a57e3e45323f234190c82011bd26d3b2550c641c954219048b4190c42010a75428045f448e9fb65681954dc3b0655364ec14e017300c5303064c70c2c12e236000a7624044bc1884e803be0654328055c56a45c0ecc794edd494fd4fb45f448c5cb9543907655086412210065420048014cd4e4ecd3fcf84b8c51300b0482dc22e92790b317d0f92394bf0b200ec9480ffa54f706c11b24bd23713b350994428100f9401d909813ae4fc3bc2764380a76428047e46b46b81e46d06bc6c46cc3d005be3a81ba (cond (Nat.blt j 9) 0x15f90fa0f60f74630fb6210fc0fd0fe46b5b92bd4674716a10feba68058909e09c85b58f18e97b888d4883d1300cb953046dcadcad46d83b5d8e010ed7648056dc8913acdbc01d8c84133047cb8dc95a069f725681202b82882990ca0147b1faa6b854a043f9d5201008543505d7b64e815270a7532804052d52957fb8dc94a0429884201a6b843a040298c901019a97990d09996f13c16f84ec3944a49817c83990e16916992914e069d9c17b82e90982f02b4c53447c47446243a16c13c13e1e016f3b23ae33836e2fc3262e2286d48f4c808c8e90ee15f14b037250e0123d0e02af942c51b04eb8029cc90132db9dc43a06a3710e811af125b94c50b04cb82a0c82011290b92ed632940b0405af3310096425044accc869c6d15a8f885a0af85b06c405e30a242923b5b14e5433559ed3fc4a52dc62790a147d2b700c9545053e0bd85c0029d8d013bb1ecc95410904c9904281001f53e84910908d96b03e50a15d90b9198c06511a4e43b84e80fe8638043fa1bb152812f44fc013dc4850848cd6a52f401d0c8415aa4245701670c69c6805ac6880324c4c14f94792f31ae226339471371005959c13d03f92b0ff88c16992e96a10895c024b85360ee2e61bc0e5228010855b40250c841009432304ba458c1e8b2fb2f71fab9dc54a04cd13d0db0bb91b088400f90723f922b5a14b53fd569 0x5cb802a10881a42b51b0692e54a811fb00cb51304036e54c15375356bc1a5262671277a4b962a04edbf25886411ea16601a901a099d9a4b732a04fbe93724e8107966a00eda420599c03f6e181b8fea4a0402e1d0010139d8d55f401d949c16fc4ec1304fe4e44f45325e66fe00a76550402a1d58100a75440429d482010a7521804029d88812aa0fea62804b007532305690029d4d013a33a127e0a87428058f08806f5a892b8bb15e1288036e18c14b1fc951090692e18e810dc974805d0a546c100a4324050013b429d5020100953220488c1900254c8010750a85328045ce4cb0c2c127ffc9520907254842415b652a875b93b056c56e4af40150c0415fcb85dc3b04fa4e854d93b04b069a4b852a042990c2010a42108052f44983ec01311326bc4ac0f04be4a40dc984805b4a55f15f34b34e3718ec8fd4a4eb4da5bad4ed4ccce4cec98c984d16756b5375b91f558f84ad41948420106a273b85e93b069ae14a815aeb92dc1b0614b706c10ed8548069bb61681a7ed85a04026150410fea648042f6992e4ac10ba26301aac8cd1e579ce854bccbd7a4cb48d8cf53f5abd1fc38d2c4bad29c025d954100c97550479544c96642a9b7dc95a054a29add5281b7dc93a043b699201a6b732a069b7256815c2994ca015b0002c43b5d5201212b9290c34f9854219054d48d905a175dc93a040)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x100ecb92057d9e914f94b02f1bd87bd4e07c55986a95b9de03dc3fae92016f15f14a713d00ec93104db96896d1b91b887c97d82e41e143641700ac2ae0ad93c532a04a808a4cb0eacea59a5ab4be4bec694a851ecacae1b64ec10e01e55b60b30bd728541a04f26928adc41bb853dc1b059214ca811ad56f3e317a17801ae00150c441628531a06a16e4ec10ab0a85428043cc2b02990c6010ad5bb1a50219364ec186d954a043b85bc3bc5c6e17b0ec11af728531a0406ad2aa2b33b11f7a4b862a042986ad6d06b06a06a8052533572576153117556328b4f96e11bc52b67762b5f13ef1603b53253f3153c53858fc3718ca0126e00c963704dd6a3725a81609ad8988c9bccab807396b55ed52d17113c3b13213ef11484cc5c85cf54fc61d3d549428c6ddaf46e06e46e949d9cd9d55cd89c9d9cfccb433376a72ad3ed1fd2272f12a03ad091bd5ac6ec9e0888ea4020d248c48dc06b35eb52b16f13a3af2ff3ed3e97710094322054919c8032e55c14fd32d6fd73953b0dc754804031d94414ef4ff07d1b16b71b21b31b466d56d6217394f75b3fc95219041a403250d41a8dc94a048bc8a51243b690a0148290c82010c5d4b98f881859f0199b9c18d5887f69db656c123f00e80df8a00eb9530426bf4eb7c027e221222220fe95109054fd4f47e05ec8e807284f40724f6662265 0x47fc5c4e995bdbbe614842414680fc75dc32a0407b21745fa32777d1e30c6fd3d8037215012407387b067c6f83f63a11e36603a20ed742805d3714e81011e58bd6d5c8c5b508dc9d085de0ffcfbdca5cbcfadcb57b42d02d568d78dcd5cec0371d80132219199ab97d96f0032e4c41854c93b05146a6306bc3d7a0898300c85330553ef675348b48b88bc8c1e01dcddb7216815bd5ed5fb72f4f318c998cc91f70c8e0a4614f246c112622d128016edab5085942c132d229853c90b04700c812c9398c0d4f1af1db70ca81435004945ba14b246c112601c99cb1d214ca810782213088c04680076432045847910b458852c74e7292fc1d87acbe48b11000369d801465007643104da84f90a109ae1724ec11e9b71528176dc53a0550f246c1543c90b052fc6f12dd4c7242c11e22f006d2088c05a33b700cb533058f3e550c641f954309051d1db14ca811b62ebf953109048590c2810661fc01be1299ba9bd9da8021d8c412b412a2b577a0cee4ef4700cb951040000003f047e8000017c13bd6b3cba65490405373a37236eb7a356b53f3b76b96b51b65633f51fc3650641ff667575963c50b04bc8888a8c0190c0c142f3eb0a743080400dc862804b885b0a895a0efa1b150e8163901588dd1cbd0a16c16a82ac036e54413af4212a732426401bd87b47b96802fc3e17c003fae501) (cond (Nat.blt j 13) 0x12a81a30f21761751be00b8096aa732776758b1b906bc182a5fc43677e1c9c8029d90811cc241e42f068c5cca2c07746d1a9db18a9b886b57a17e90d0182a0eba86806eb72628176e2bc06099de92929ae552810ea7648049b003aa1d01194841cdaa5cac0324c8c1eafc98a05a842d05ec5afaff26281a6eb85a04026e26f27027127201da505f173f5ff77123c2bd3f147b6a726500a7644053e90994c28126b0018204247666260ed343b96f0394f5ba7745225ee73a73c33d4267a67e643a0a42394783e81a800c6431057f424b14a13bd3753786a35f76634f533e2681eb26636546f01d90b5ec73a4382374763e67380fc772520342881eddb1de0b9439d8ca011569d4852c52cc014c80413b4370367cb952090423221ef46b6e562d2fd2ed1bb01fe9da12b8ec9db1a80af9db93f91c8f89d8075e87343375f272633936146a23601fe5dad9fce851c4f85cfc65e77334330f77353363ff77f767771fdb953904db8aa0ac8dc57c97c19f1ba99c98f0cdc9853c0be0d987903b69c60123e57146723332c1fb33e537e7fdb6a04d9adb714a8101fd81d6629d96810737ea01781cb85e10b0c9129024283003f77775bf72d17742b37c42d7317a24293f97337b77375f71727f376367732c3b01794e71675775ff5f567377c6b96216e517d1948d3ec1845f84d8e0ed8528069f721681 (cond (Nat.blt j 14) 0x15bb2ec3bf22f53952326673f6a7432c50b04be4df84ece9407b90a06ad457bc18af6617ad7af061e51e5fe5f95f9c182452f218d52b5ead192e57152c1b95c94b0402e551416367606ac66e66072acb9421904bb8032504c14385265622f057233537f434532c40b051843d56f407be5287b20796a6297a018a86784727f2061b9ff418323f737e0a764380548d4adc95c9ddec7b48b92dd2e46d91cdeadafdeb6e17252c110367a1f575dc94a049e40060b9eb81d59d1481de06cdaf03b5d4a016ff4a9061a5fe15edd7710e8176dc43a04e81adc2b037214e010766fa1f501ea41c18dc227b01ea01bd8c1df98b91a19a01c57f018c183e37459aa93d172f27a67a406047e7a0305b81852d99c1999026f271dbfc98a04abc76b35376e57636a952e4ec13f71f46ba26ea6b542a043a950a01b54dc3b051bfabf6d6813e8009a09ab2550c241460060d8e7a00676287767ae0ea7628049bcee4df46ac019080810b40cabd6b03e48910a83c99f03cc40152e743d060ccb77d63d0646257736337a57ab3ef6a372f28452f52d18a84750def2550824127826663a1a82650b22a42ad5aa0f72224280f067a0f1854dc3b040487fc9543905e84fad9fdde41811bddc58bdb9cdc57b57fd0e4182f1c87752e36397a773530fc1ab5cb54fc46616373ea1bf2626a92612a10ea742804029d0901261 0x177f6bd6a567f7ed70ac48e9473b62f6653ec2535b915ad5110dd802550dc13b54ec4ea7624e83ec7f02744300af4bc4b87782d0fd1a1fe14cb242c1305c83a07dc39dc940650006432205fcc2e92c5ffdccc8d90a50a99a5ded985ae4ab52cc18337fb062d446bf4b95e573f00c6435055800371910136f46328fc93d4e85f84e899c4bf0ca8ea8cdc0062a9fc02ddad952aa061c1ff1cc08ccf95381ce92b909909d998183b7340dc863805ddd8f4c6777e33e6062bd2bc182f7f73e84c853153d874b53b04bbdcf1fa0bc538037255201b86c95b049a90992b9db90d5fb98cb242c1862c90b05d3718e811660bb1eb6f900435fa02bd9c1ef9af10e8dc13d8dc4db8006285f9c2b99d432b931cacccd7fdab4a859bdeedef5aecef818a77ef6e12783e05b32dac61b7256817345342a343836e4f436f36c01f942b19cca5fd6e17f1725007632305ae129018245fa190a4989442d6bc4f6264764263f9541090429d50e012274a87640dc543805507242c101fadefc299acd7d54cc472332b66d5f76677b5061fd1fdffd8ed2cdec4cf98fd4d4be1cf4bbc3b95c51b05aa8be8f90d8807bd0a4765098adfa5bf5fad6ed78cbb94848c407bc0a36647b07b26b047c7fc7e86fc7ea517c89854c0473c73a7a87384ee2ec4bc3001d90d012b66374af33c4697ad1fb32863b62f3612f45e35b9))) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x4006907007406a0a40a20610630a006272723356f2519d7b467ed36d12356d53d061dc187d343721c2015e67e62b327f6e67a400db923043213a91e89ecaa18ac5f4abdecc68e9b7216812b027876217a01d06a0a007e06c7c1c0199e07a07872322f56b1518d7a403e551417e83680fe5680dc87280469dcd57852e8da8cfcdc4ae958c585ccdc94cf93eed5324ec116b1a95f61e93a51e81ef001f01e81a0191b06c6960626ff22b5677b97b76ab6e12f11159465357b3061d52f07263209d43f954219042c0d9cbc8db9da80701817501e81e01881999601ec1941a9b6a9fc95419055883721d2016bd6fb2275637b52ed0dc873805eb8029cc8817b152f061bc8f40290c98126e77c4b5326540a04193b77732553a762a043b694e017b90e007b4ae531c86f95b04036a14415232a813943d74d863a05fa2153242c10a85438069f6152817e34b500906390025a6bf0095c036a58c100806622c00760036a18c1007593bc0193b001818d3c4028185ac002c185ac403d4c0039adc035ae8031ba402dbe0029c94025ee002018e9426007063b001818ed009000004f04021100dba9104018cf00199e401ce00dba810402024e80070628401c300cba810401818a60050629c0141867004061e4010186c003061fc00c18610030619c008186b0018770618818250608dffdfddcdc2f818b7 0x11ef13aa4b853a04ef8c92147242c107657d2e307a642851b0480039829c2b82c82e03a02942cc2d0298a2e47ed0617d6c568418e106b76b2775b306d4ab5244b532400a752404fbdbb1ef872a74b32c193357a2f6b76d93b041d8029951010a654380692dd8a810dc86480418392bb7eb2ff3b57770028c3842fc2882801fc1f82c4381a616a95e818b406610197f7f87642705ac4a462a009854705f8cb9cc8c00bf0bd0a007e07d0a40af07c6165a8578062c81903618ca01065f1fd5d849b56a528588589c187f061f4bb832e52ed27e0eda62804007b074065ac2842f02e82b02a01e81f81e42f42edcfc9ad69c1851fd894187d3a5497fc187b2ec0a963280402618dc1061bc3720ca01066a12416895c818ac060ca0c7242c11c372152015e1524cac10eda618041866a6b831a05784036e0cc1001bc2c41c41c02cc2c82c02881f81dc1e02b8182b6e373977373526157d5d1d57ec187337b225508424106682550c4241255bd7cc186f0d8532804657856806289800db853053aa1530cac11a20622eb4ad3a91fa1a36367622e6060f9583217e4ec1002ac2a41ec1a01a82b01d41a5d88456a00fc95305cb48e55d5398dac36150a012e516c177730002a02981e01d01bc1b9cac8dd5ccd46b5eb5f100f95350497f03701b110183862e47c47d1b4f95210905cec02550941378371) (cond (Nat.blt j 18) 0x41840104dc036e50c10031387ea0031367e70042d394014a0a94328040143b402a191810030e800a96460403c3a43f8312c12e1b100a8642057e19d0af1ee0008d5a5003c838c3b019ba0fb12512912b0e230f12c0ea12a0e87384b90d86438045c4026191c15f43602b87747ee062983725ce017236fb064bc1d904201674841950b0418795ffc96f54b04ca7dc96a05bcc6fc00c3fc032e15c10030bf06b0046290030e100985430400bf0fd0fb0bc0ed0e90fe0fc0ba0bb79e80ab17a02893819981d81d17996d818f07d67be1c19ea061b018746e20619837210e01659b57bd7c610b246c116800db843069ae10a8174cf81e5ff3217e52c14e45ab003e03d82d839c3dc3d438c2f42d42e42d107b807006e5e007565ce9fe01d96c018ea5b606a3e006d1427fa1ef06107732a32453f2fd003d83d03dc3d42d43983882f82cc2ec2d038443bf06c3debc186f601bc1b56fd6bc18e9063bc1fd6d41a56cdde4a957841ed2e5fbd4c949cad94a5a076854c92b0614b242c10a93322eb3312ed7a97fb3e73ef3f27fd3f11fa4c7dc29138169c00f40f20b20b40a90f30f10e30e40ba0bf0b80b50be0b17762a25be0dca768041dd5066c018290dc7328040329cdc125ec5abc1869481a419d6e56a418e95af0635ad4b37e90a6510804b00a6534042994c6012fd32a0a63108047c818337a1 (cond (Nat.blt j 19) 0x46062ddcb4013c17e0741622cc1642802a1d00147c36836c6e7749532a05598193e0a0c96f53b0401a116017120598182cfc9530904c956815d40086064d800c1a2f0097637040084d038800858df800160281f85c84f84e44d05e05e8dd8dcc2060ec694880be819736f92ee3275ff329771060fc013f244dc5a44e05c44f44ccdc8dd43068d44882e1989f90be47fdbe019725fe2ed862c91b04006d07707513d1c5dc4d45d85e00108408156e372b52c91b05ba029d0420126d42236d6b96fd874c91b0418a262c065b0da839ae1764ec163126d062d401364c4bc4ac19c1c45844f11bc187a0b06745ba1c3060c9ef098d2358e9d3614e81120239623004d04fd112912c13116d07316713312616806513612e14036614412fd061dd9c519a9db616c15b646b1781f33351419666b06b2a4b953a054bccc0bc0cd53b0cc80130344944d41bc58c4bc488591216b12a3c5b04ec184187466e5b446962a060d0021d44c118182b1751f0332fc953190419626ac6ae32d32133206590182e32f2a5b76d95b04c9d44281a4b763a04ba8012a1230ff6c4f84887126061b99a16b829118c632946000a74220418616a92e72700a431080518293618e81863c91b0400fe1300f70619c3a58a5ead298ca0ca40120060504bc4fc4f436190a014316a56297e92ed002064f801018002e55001004139 0x400c2499cc00c380fe000c2f851330032c6e464d20bd4481a32b3004063065b40102ec1881f51206acb2ae0042832b500325d88011f065dc01019d2cc01419a9005340142e1ae401068d9f80105c19ac00c5bc4e800c6a8f9c0085fd9e0015fe40101834003061b40081924002b86d450c20058c1fc1f9bb9bc17c9ab001a81a616517808183320cdd7919cc024e5e072e6ea064e93a000aa0751631651b10d1f824e7)))))

theorem ok : empty (outer blk 20 700 21 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_case2Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 20 700 21 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1933 : CC8.value h 1933 = h 7 8 13 := CC8.value_turn h 7 8 13
    have v1963 : CC8.value h 1963 = h 7 10 11 := CC8.value_turn h 7 10 11
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2509 : CC8.value h 2509 = h 9 12 13 := CC8.value_turn h 9 12 13
    have v2765 : CC8.value h 2765 = h 10 12 13 := CC8.value_turn h 10 12 13
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · revert h678
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1656]
      cases h 6 7 8 <;> decide
    · revert h789
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1929]
      cases h 7 8 9 <;> decide
    · revert hl
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1383, v2202]
      cases h 5 6 7 <;> cases h 8 9 10 <;> decide
    · revert hl
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1383, v2202]
      cases h 5 6 7 <;> cases h 8 9 10 <;> decide
    · revert hr
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110, v2202]
      cases h 4 5 6 <;> cases h 8 9 10 <;> decide
    · revert hr
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110, v2202]
      cases h 4 5 6 <;> cases h 8 9 10 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475, v1383]
      cases h 9 10 11 <;> cases h 5 6 7 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475, v1383]
      cases h 9 10 11 <;> cases h 5 6 7 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021]
      cases h 11 12 13 <;> cases h 11 13 14 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 12 13 <;> cases h 11 13 14 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291, v2765]
      cases h 1 2 3 <;> cases h 10 12 13 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3567, v2509]
      cases h 13 14 15 <;> cases h 9 12 13 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3567]
      cases h 13 14 15 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1933]
      cases h 7 8 13 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1963]
      cases h 7 10 11 <;> decide
  · intro a b c d e ab bc cd de hx
    exact hc (Or.inl ⟨a, b, c, d, e, ab, bc, cd, de, hx.1, hx.2.1, hx.2.2⟩)
  · intro a b c d e f ab bc cd de ef hx
    exact hc (Or.inr (Or.inl ⟨a, b, c, d, e, f, ab, bc, cd, de, ef, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2⟩))
  · intro a b x y u v ax xy yb au uv vb hx
    exact hc (Or.inr (Or.inr (Or.inl
      ⟨a, b, x, y, u, v, ax, xy, yb, au, uv, vb, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2⟩)))
  · intro a b x u v w ax xb au uv vw wb hx
    exact hc (Or.inr (Or.inr (Or.inr
      ⟨a, b, x, u, v, w, ax, xb, au, uv, vw, wb, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2⟩)))

end OMACombCase2


theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_case3Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1.H3 :=
  OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1.main OMACombCase1.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_case1Proof OMACombCase2.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_case2Proof

end OMACombCase3


namespace OMACombCase4


/-!
# A packet case by compact linear resolution

We assume a packet table on sixteen labels with the fixed values listed in `pins`,
and that the table has no cup-cap witness. These assumptions give a set of clauses
over the variables `turn a b c` (the value `h a b c`): the packet stripes, no positive
five-chain, no negative six-chain, no (4,4) witness, no (3,5) witness, and the pins.

Every clause is named by a 28-bit code and rebuilt by `premise`; `premise_sat` proves
it once for all codes. Clauses are pairs of bit masks. The certificate is a stream of
references: each derived clause is the linear resolvent of the clauses it names, and is
computed by the kernel, not stored. Derived clauses live in a binary trie. The last
derived clause must be empty.
-/

namespace CC8

abbrev Lit := Nat × Bool
abbrev Clause := List Lit

def flip (l : Lit) : Lit := (l.1, !l.2)
def Holds (v : Nat → Bool) (l : Lit) : Prop := v l.1 = l.2
def Sat (v : Nat → Bool) (c : Clause) : Prop := ∃ l ∈ c, Holds v l

abbrev P := Fin 16
abbrev Table := P → P → P → Bool

def turn (a b c : P) : Nat := 256*a.val + 16*b.val + c.val
def digit (n : Nat) : P := ⟨n%16, Nat.mod_lt _ (by decide)⟩
def value (g : Table) (n : Nat) : Bool := g (digit (n/256)) (digit (n/16)) (digit n)
def lt (x y : P) : Bool := Nat.blt x.val y.val

theorem lt_sound {x y : P} (h : lt x y = true) : x < y :=
  @Nat.le_of_ble_eq_true (x.val + 1) y.val h

theorem value_turn (g : Table) (a b c : P) : value g (turn a b c) = g a b c := by
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  unfold value turn
  congr 1 <;> apply Fin.ext <;> simp only [digit] <;> omega

def stripe (x y z : Nat) : List Clause :=
  [[(x,false),(y,true),(z,false)],[(x,true),(y,false),(z,true)]]

def quads (a b c d : P) : List Clause :=
  let x := turn a b c; let y := turn a b d; let z := turn a c d; let w := turn b c d
  stripe x y z ++ stripe x y w ++ stripe x z w ++ stripe y z w

def trueRow : Clause := [(0,true),(0,false)]

def pins : List Clause :=
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,true)],[(3038,true)],[(291,false),(2765,false)],[(291,false)],[(3294,false)],[(3567,false),(2509,false)],[(3567,false)],[(1933,false)]]

def premise (code : Nat) : Clause :=
  let tag := code % 16
  let a := digit (code >>> 4)
  let b := digit (code >>> 8)
  let c := digit (code >>> 12)
  let d := digit (code >>> 16)
  let e := digit (code >>> 20)
  let f := digit (code >>> 24)
  if Nat.beq tag 15 then pins[code/16]?.getD trueRow
  else if Nat.blt tag 8 then
    (if lt a b && (lt b c && lt c d) then (quads a b c d)[tag]?.getD trueRow else trueRow)
  else if Nat.beq tag 8 then
    (if lt a b && (lt b c && (lt c d && lt d e)) then
      [(turn a b c,false),(turn b c d,false),(turn c d e,false)] else trueRow)
  else if Nat.beq tag 9 then
    (if lt a b && (lt b c && (lt c d && (lt d e && lt e f))) then
      [(turn a b c,true),(turn b c d,true),(turn c d e,true),(turn d e f,true)] else trueRow)
  else if Nat.beq tag 10 then
    (if lt a b && (lt b c && (lt c d && (lt a e && (lt e f && lt f d)))) then
      [(turn a b c,false),(turn b c d,false),(turn a e f,true),(turn e f d,true)] else trueRow)
  else if Nat.beq tag 11 then
    (if lt a b && (lt b c && (lt a d && (lt d e && (lt e f && lt f c)))) then
      [(turn a b c,false),(turn a d e,true),(turn d e f,true),(turn e f c,true)] else trueRow)
  else trueRow

theorem trueRow_sat (v) : Sat v trueRow := by
  cases h : v 0 <;> simp_all [Sat, Holds, trueRow]

theorem read_sat {v} {db : List Clause} (hm : ∀ c ∈ db, Sat v c) (i : Nat) :
    Sat v (db[i]?.getD trueRow) := by
  cases h : db[i]? with
  | none => exact trueRow_sat v
  | some c => exact hm c (List.mem_of_getElem? h)

def Packet (g : Table) : Prop := ∀ a b c d : P, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)

theorem quads_sat {g : Table} (hp : Packet g) {a b c d : P} (ab : a < b) (bc : b < c)
    (cd : c < d) : ∀ r ∈ quads a b c d, Sat (value g) r := by
  have pa := hp a b c d ab bc cd
  intro r h
  simp only [quads, stripe, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at h
  revert pa
  rcases h with h|h|h|h|h|h|h|h <;> subst r <;>
    simp only [Sat, Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left, value_turn] <;>
    cases g a b c <;> cases g a b d <;> cases g a c d <;> cases g b c d <;> first | decide | simp

theorem clause_of {v : Nat → Bool} {c : Clause} (h : (∀ l ∈ c, v l.1 = !l.2) → False) :
    Sat v c := by
  refine Classical.byContradiction fun hn => h ?_
  intro l hl
  obtain ⟨i, t⟩ := l
  have hne : v i ≠ t := fun e => hn ⟨(i, t), hl, e⟩
  cases hv : v i <;> cases t <;> first | rfl | exact absurd hv hne

theorem premise_sat {g : Table} (hp : Packet g) (hg : ∀ r ∈ pins, Sat (value g) r)
    (n5 : ∀ a b c d e : P, a < b → b < c → c < d → d < e →
      ¬ (g a b c = true ∧ g b c d = true ∧ g c d e = true))
    (n6 : ∀ a b c d e f : P, a < b → b < c → c < d → d < e → e < f →
      ¬ (g a b c = false ∧ g b c d = false ∧ g c d e = false ∧ g d e f = false))
    (n44 : ∀ a b x y u v : P, a < x → x < y → y < b → a < u → u < v → v < b →
      ¬ (g a x y = true ∧ g x y b = true ∧ g a u v = false ∧ g u v b = false))
    (n35 : ∀ a b x u v w : P, a < x → x < b → a < u → u < v → v < w → w < b →
      ¬ (g a x b = true ∧ g a u v = false ∧ g u v w = false ∧ g v w b = false))
    (code : Nat) : Sat (value g) (premise code) := by
  unfold premise
  dsimp only
  split
  · exact read_sat hg _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      exact read_sat (quads_sat hp (lt_sound h.1) (lt_sound h.2.1) (lt_sound h.2.2)) _
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      apply clause_of; intro hc; apply n5 _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      apply clause_of; intro hc; apply n6 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      apply clause_of; intro hc; apply n44 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5) (lt_sound h6)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      apply clause_of; intro hc; apply n35 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5) (lt_sound h6)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  exact trueRow_sat _

/-! ## Clauses as bit masks -/

/-- A clause: bit `i` of `p` is the literal `value i`, bit `i` of `q` is its negation. -/
structure Cl where
  p : Nat
  q : Nat

def CSat (g : Table) (c : Cl) : Prop :=
  ∃ i, (c.p.testBit i = true ∧ value g i = true) ∨ (c.q.testBit i = true ∧ value g i = false)

def taut : Cl := ⟨1, 1⟩

theorem taut_sat (g : Table) : CSat g taut := by
  cases h : value g 0
  · exact ⟨0, Or.inr ⟨by decide, h⟩⟩
  · exact ⟨0, Or.inl ⟨by decide, h⟩⟩

theorem tb_or (x y i : Nat) : (Nat.lor x y).testBit i = (x.testBit i || y.testBit i) :=
  Nat.testBit_or x y i

theorem tb_and (x y i : Nat) : (Nat.land x y).testBit i = (x.testBit i && y.testBit i) :=
  Nat.testBit_and x y i

theorem tb_one (u i : Nat) : (Nat.shiftLeft 1 u).testBit i = decide (u = i) := by
  show (1 <<< u).testBit i = _
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

def addLit (c : Cl) (l : Lit) : Cl :=
  cond l.2 ⟨Nat.lor c.p (Nat.shiftLeft 1 l.1), c.q⟩ ⟨c.p, Nat.lor c.q (Nat.shiftLeft 1 l.1)⟩

def ofClause : Clause → Cl
  | [] => ⟨0, 0⟩
  | l :: ls => addLit (ofClause ls) l

theorem addLit_mono {g : Table} {c : Cl} (l : Lit) (h : CSat g c) : CSat g (addLit c l) := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨x, t⟩ := l
  refine ⟨i, ?_⟩
  cases t
  · show ((c.p).testBit i = true ∧ _) ∨ ((Nat.lor c.q (Nat.shiftLeft 1 x)).testBit i = true ∧ _)
    rw [tb_or]
    rcases hi with h | h
    · exact Or.inl h
    · exact Or.inr ⟨by rw [h.1]; rfl, h.2⟩
  · show ((Nat.lor c.p (Nat.shiftLeft 1 x)).testBit i = true ∧ _) ∨ ((c.q).testBit i = true ∧ _)
    rw [tb_or]
    rcases hi with h | h
    · exact Or.inl ⟨by rw [h.1]; rfl, h.2⟩
    · exact Or.inr h

theorem addLit_hit {g : Table} (c : Cl) (l : Lit) (h : Holds (value g) l) : CSat g (addLit c l) := by
  obtain ⟨x, t⟩ := l
  refine ⟨x, ?_⟩
  unfold Holds at h
  cases t
  · show ((c.p).testBit x = true ∧ _) ∨ ((Nat.lor c.q (Nat.shiftLeft 1 x)).testBit x = true ∧ _)
    rw [tb_or, tb_one]
    exact Or.inr ⟨by simp, h⟩
  · show ((Nat.lor c.p (Nat.shiftLeft 1 x)).testBit x = true ∧ _) ∨ ((c.q).testBit x = true ∧ _)
    rw [tb_or, tb_one]
    exact Or.inl ⟨by simp, h⟩

theorem ofClause_sat {g : Table} : ∀ (cl : Clause), Sat (value g) cl → CSat g (ofClause cl) := by
  intro cl
  induction cl with
  | nil => intro h; obtain ⟨_, hl, _⟩ := h; exact absurd hl List.not_mem_nil
  | cons l ls ih =>
    intro h
    obtain ⟨x, hx, hv⟩ := h
    show CSat g (addLit (ofClause ls) l)
    rcases List.mem_cons.mp hx with e | hx'
    · subst e; exact addLit_hit _ _ hv
    · exact addLit_mono l (ih ⟨x, hx', hv⟩)

/-! ## Resolution on masks -/

theorem pow2_of_and_pred : ∀ R : Nat, R ≠ 0 → R &&& (R - 1) = 0 → ∃ u, R = 2 ^ u := by
  intro R
  induction R using Nat.strongRecOn with
  | ind R ih =>
    intro h0 h
    rcases Nat.mod_two_eq_zero_or_one R with hk | hk
    · have hR : R = 2 * (R / 2) := by omega
      have hk0 : R / 2 ≠ 0 := by omega
      have : (R / 2) &&& (R / 2 - 1) = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        have := congrArg (fun x => x.testBit (i + 1)) h
        simp only [Nat.testBit_and, Nat.zero_testBit] at this ⊢
        rw [Nat.testBit_succ, Nat.testBit_succ] at this
        rwa [show (R - 1) / 2 = R / 2 - 1 by omega] at this
      obtain ⟨u, hu⟩ := ih (R / 2) (by omega) hk0 this
      exact ⟨u + 1, by rw [hR, hu, Nat.pow_succ]; omega⟩
    · have : R / 2 = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        have := congrArg (fun x => x.testBit (i + 1)) h
        simp only [Nat.testBit_and, Nat.zero_testBit] at this ⊢
        rw [Nat.testBit_succ, Nat.testBit_succ] at this
        rw [show (R - 1) / 2 = R / 2 by omega] at this
        simpa using this
      exact ⟨0, by omega⟩

/-- the lowest set bit -/
def low (c : Nat) : Nat := Nat.xor c (Nat.land c (Nat.sub c 1))
/-- `x` is a power of two inside `c` -/
def single (c x : Nat) : Bool :=
  Nat.beq (Nat.land x (Nat.sub x 1)) 0 && (!Nat.beq x 0 && Nat.beq (Nat.land c x) x)
/-- `a` without the bits of `x` -/
def drop (a x : Nat) : Nat := Nat.xor a (Nat.land a x)

theorem tb_drop (a x i : Nat) : (drop a x).testBit i = (a.testBit i && !x.testBit i) := by
  show (a ^^^ (a &&& x)).testBit i = _
  simp only [Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases x.testBit i <;> rfl

theorem single_bit {c x : Nat} (h : single c x = true) : ∃ u, x = 2 ^ u ∧ c.testBit u = true := by
  unfold single at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hx0 : x ≠ 0 := fun e => by rw [e] at h2; exact absurd h2 (by decide)
  obtain ⟨u, hu⟩ := pow2_of_and_pred x hx0 (Nat.eq_of_beq_eq_true h1)
  refine ⟨u, hu, ?_⟩
  have h3' : Nat.land c x = x := Nat.eq_of_beq_eq_true h3
  have := congrArg (fun y => y.testBit u) h3'
  simp only [tb_and, hu, Nat.testBit_two_pow_self, Bool.and_true] at this
  exact this

/-- resolve on a variable that is positive in the first clause and negative in the second -/
theorem resolve_core {g : Table} {ap aq bp bq u : Nat} (_hau : ap.testBit u = true)
    (_hbu : bq.testBit u = true) (ha : CSat g ⟨ap, aq⟩) (hb : CSat g ⟨bp, bq⟩) :
    CSat g ⟨Nat.lor (drop ap (2 ^ u)) bp, Nat.lor aq (drop bq (2 ^ u))⟩ := by
  cases hv : value g u
  · obtain ⟨i, h | h⟩ := ha
    · have hi : u ≠ i := fun e => by subst e; rw [hv] at h; exact Bool.false_ne_true h.2
      refine ⟨i, Or.inl ⟨?_, h.2⟩⟩
      show (Nat.lor (drop ap (2 ^ u)) bp).testBit i = true
      rw [tb_or, tb_drop, Nat.testBit_two_pow, h.1]; simp [hi]
    · refine ⟨i, Or.inr ⟨?_, h.2⟩⟩
      show (Nat.lor aq (drop bq (2 ^ u))).testBit i = true
      rw [tb_or, h.1]; rfl
  · obtain ⟨i, h | h⟩ := hb
    · refine ⟨i, Or.inl ⟨?_, h.2⟩⟩
      show (Nat.lor (drop ap (2 ^ u)) bp).testBit i = true
      rw [tb_or, h.1, Bool.or_true]
    · have hi : u ≠ i := fun e => by subst e; rw [hv] at h; exact Bool.false_ne_true h.2.symm
      refine ⟨i, Or.inr ⟨?_, h.2⟩⟩
      show (Nat.lor aq (drop bq (2 ^ u))).testBit i = true
      rw [tb_or, tb_drop, Nat.testBit_two_pow, h.1]; simp [hi]

/-- Linear resolution step: the first clash, positive in `a` first. No clash keeps `a`. -/
-- The first test reads all four masks, so the kernel evaluates them here and no chain of
-- unevaluated clauses builds up.
def resolve (a b : Cl) : Cl :=
  let c1 := Nat.land a.p b.q
  let c2 := Nat.land a.q b.p
  cond (Nat.beq (Nat.lor c1 c2) 0) a
    (cond (Nat.beq c1 0)
      (let x := low c2
       cond (single c2 x) ⟨Nat.lor (drop b.p x) a.p, Nat.lor b.q (drop a.q x)⟩ taut)
      (let x := low c1
       cond (single c1 x) ⟨Nat.lor (drop a.p x) b.p, Nat.lor a.q (drop b.q x)⟩ taut))

theorem resolve_sound {g : Table} {a b : Cl} (ha : CSat g a) (hb : CSat g b) :
    CSat g (resolve a b) := by
  obtain ⟨ap, aq⟩ := a
  obtain ⟨bp, bq⟩ := b
  unfold resolve
  dsimp only
  cases Nat.beq (Nat.lor (Nat.land ap bq) (Nat.land aq bp)) 0
  case true => exact ha
  cases Nat.beq (Nat.land ap bq) 0
  · cases hs : single (Nat.land ap bq) (low (Nat.land ap bq))
    · exact taut_sat g
    · obtain ⟨u, hu, hcu⟩ := single_bit hs
      show CSat g ⟨Nat.lor (drop ap (low (Nat.land ap bq))) bp, Nat.lor aq (drop bq (low (Nat.land ap bq)))⟩
      rw [hu]
      rw [tb_and] at hcu
      simp only [Bool.and_eq_true] at hcu
      exact resolve_core hcu.1 hcu.2 ha hb
  · cases hs : single (Nat.land aq bp) (low (Nat.land aq bp))
    · exact taut_sat g
    · obtain ⟨u, hu, hcu⟩ := single_bit hs
      show CSat g ⟨Nat.lor (drop bp (low (Nat.land aq bp))) ap, Nat.lor bq (drop aq (low (Nat.land aq bp)))⟩
      rw [hu]
      rw [tb_and] at hcu
      simp only [Bool.and_eq_true] at hcu
      exact resolve_core hcu.2 hcu.1 hb ha

/-! ## The clause database: a binary trie keyed by `index + 2 ^ D` -/

inductive DB where
  | e : DB
  | n : Cl → DB → DB → DB

def DB.get : DB → Nat → Cl
  | .e, _ => taut
  | .n v l r, k => cond (Nat.beq k 1) v
      (cond (Nat.beq (Nat.land k 1) 0) (DB.get l (Nat.shiftRight k 1)) (DB.get r (Nat.shiftRight k 1)))

/-- A node whose new left (right) child is evaluated before the node is built: the trie never
holds a chain of pending updates. -/
def DB.nl (v : Cl) (l r : DB) : DB :=
  match l with
  | .e => .n v .e r
  | .n a b c => .n v (.n a b c) r

def DB.nr (v : Cl) (l r : DB) : DB :=
  match r with
  | .e => .n v l .e
  | .n a b c => .n v l (.n a b c)

def DB.set : Nat → DB → Nat → Cl → DB
  | 0, t, _, _ => t
  | f + 1, .e, k, x => cond (Nat.beq k 1) (.n x .e .e)
      (cond (Nat.beq (Nat.land k 1) 0) (DB.nl taut (DB.set f .e (Nat.shiftRight k 1) x) .e)
        (DB.nr taut .e (DB.set f .e (Nat.shiftRight k 1) x)))
  | f + 1, .n v l r, k, x => cond (Nat.beq k 1) (.n x l r)
      (cond (Nat.beq (Nat.land k 1) 0) (DB.nl v (DB.set f l (Nat.shiftRight k 1) x) r)
        (DB.nr v l (DB.set f r (Nat.shiftRight k 1) x)))

def Good (g : Table) : DB → Prop
  | .e => True
  | .n v l r => CSat g v ∧ Good g l ∧ Good g r

theorem get_sat {g : Table} : ∀ (t : DB) (k : Nat), Good g t → CSat g (t.get k)
  | .e, _, _ => taut_sat g
  | .n v l r, k, h => by
    have h' : CSat g v ∧ Good g l ∧ Good g r := h
    unfold DB.get
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact get_sat r _ h'.2.2
      · exact get_sat l _ h'.2.1
    · exact h'.1

theorem nl_good {g : Table} {v : Cl} {l r : DB} (hv : CSat g v) (hl : Good g l) (hr : Good g r) :
    Good g (DB.nl v l r) := by
  cases l with
  | e => exact ⟨hv, trivial, hr⟩
  | n a b c => exact ⟨hv, hl, hr⟩

theorem nr_good {g : Table} {v : Cl} {l r : DB} (hv : CSat g v) (hl : Good g l) (hr : Good g r) :
    Good g (DB.nr v l r) := by
  cases r with
  | e => exact ⟨hv, hl, trivial⟩
  | n a b c => exact ⟨hv, hl, hr⟩

theorem set_good {g : Table} {x : Cl} (hx : CSat g x) :
    ∀ (f : Nat) (t : DB) (k : Nat), Good g t → Good g (DB.set f t k x)
  | 0, t, _, ht => ht
  | f + 1, .e, k, _ => by
    unfold DB.set
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact nr_good (taut_sat g) trivial (set_good hx f .e _ trivial)
      · exact nl_good (taut_sat g) (set_good hx f .e _ trivial) trivial
    · exact (⟨hx, trivial, trivial⟩ : CSat g x ∧ True ∧ True)
  | f + 1, .n v l r, k, h => by
    have h' : CSat g v ∧ Good g l ∧ Good g r := h
    unfold DB.set
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact nr_good h'.1 h'.2.1 (set_good hx f r _ h'.2.2)
      · exact nl_good h'.1 (set_good hx f l _ h'.2.1) h'.2.2
    · exact (⟨hx, h'.2.1, h'.2.2⟩ : CSat g x ∧ Good g l ∧ Good g r)

/-! ## The certificate stream

A block is a number whose top set bit marks its end. Tokens are read low bits first, as groups of six
bits: five value bits and a continuation bit. Token 0 ends a derived clause, token 1 is a new premise
whose 28-bit code follows, token `v + 1` refers to the entry `v` places back. -/

def rdv : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, s, v, _ => (v, s)
  | f + 1, s, v, sh =>
    cond (Nat.beq (Nat.land s 32) 0)
      (Nat.lor v (Nat.shiftLeft (Nat.land s 31) sh), Nat.shiftRight s 6)
      (rdv f (Nat.shiftRight s 6) (Nat.lor v (Nat.shiftLeft (Nat.land s 31) sh)) (sh + 5))

-- The test on the resolvent makes the kernel evaluate it at once (a tautology is replaced by `taut`).
def join (acc : Option Cl) (c : Cl) : Option Cl :=
  match acc with
  | none => some c
  | some a =>
    let r := resolve a c
    cond (Nat.beq (Nat.land r.p r.q) 0) (some r) (some taut)

def KEY : Nat := 262144

structure St where
  db : DB
  n : Nat
  acc : Option Cl
  last : Cl

def St.ok (g : Table) (t : St) : Prop :=
  Good g t.db ∧ (∀ c, t.acc = some c → CSat g c) ∧ CSat g t.last

/-- The tokens of one block. -/
def inner : Nat → St → Nat → St
  | 0, t, _ => t
  | f + 1, t, s =>
    cond (Nat.beq s 1) t
      (match rdv 8 s 0 0 with
       | (v, s') =>
         cond (Nat.beq v 0)
           (match t.acc with
            | none => inner f t s'
            | some c => inner f ⟨DB.set 20 t.db (Nat.add t.n KEY) c, t.n + 1, none, c⟩ s')
           (cond (Nat.beq v 1)
             (let c := ofClause (premise (Nat.land s' 268435455))
              inner f ⟨DB.set 20 t.db (Nat.add t.n KEY) c, t.n + 1, join t.acc c, t.last⟩
                (Nat.shiftRight s' 28))
             (inner f ⟨t.db, t.n, join t.acc (DB.get t.db (Nat.add (Nat.sub t.n (Nat.sub v 1)) KEY)),
               t.last⟩ s')))

/-- All blocks. The test on the counter makes the kernel finish a block before the next one. -/
def outer (blk : Nat → Nat) (NB F : Nat) : Nat → Nat → St → St
  | 0, _, t => t
  | f + 1, j, t =>
    cond (Nat.blt j NB)
      (let t' := inner F t (blk j)
       cond (Nat.beq t'.n 0) (outer blk NB F f (j + 1) t') (outer blk NB F f (j + 1) t'))
      t

theorem join_sat {g : Table} {acc : Option Cl} {x : Cl} (ha : ∀ c, acc = some c → CSat g c)
    (hx : CSat g x) : ∀ c, join acc x = some c → CSat g c := by
  intro c h
  cases acc with
  | none => simp only [join, Option.some.injEq] at h; subst h; exact hx
  | some a =>
    simp only [join] at h
    cases hb : Nat.beq (Nat.land (resolve a x).p (resolve a x).q) 0
    · rw [hb] at h; simp only [cond_false, Option.some.injEq] at h; subst h; exact taut_sat g
    · rw [hb] at h; simp only [cond_true, Option.some.injEq] at h; subst h
      exact resolve_sound (ha a rfl) hx

theorem inner_ok {g : Table} (hprem : ∀ code, Sat (value g) (premise code)) :
    ∀ f t s, St.ok g t → St.ok g (inner f t s) := by
  intro f
  induction f with
  | zero => intro t s h; exact h
  | succ f ih =>
    intro t s ht
    obtain ⟨hdb, hacc, hlast⟩ := ht
    rw [inner]
    cases Nat.beq s 1
    · simp only [cond_false]
      generalize rdv 8 s 0 0 = r
      obtain ⟨v, s'⟩ := r
      dsimp only
      cases Nat.beq v 0
      · cases Nat.beq v 1
        · exact ih _ _ ⟨hdb, join_sat hacc (get_sat t.db _ hdb), hlast⟩
        · have hc := ofClause_sat _ (hprem (Nat.land s' 268435455))
          exact ih _ _ ⟨set_good hc _ _ _ hdb, join_sat hacc hc, hlast⟩
      · cases ha : t.acc with
        | none => exact ih _ _ ⟨hdb, hacc, hlast⟩
        | some c =>
          exact ih _ _ ⟨set_good (hacc c ha) _ _ _ hdb, (fun _ h => by cases h), hacc c ha⟩
    · exact ⟨hdb, hacc, hlast⟩

theorem outer_ok {g : Table} (hprem : ∀ code, Sat (value g) (premise code)) (blk : Nat → Nat)
    (NB F : Nat) : ∀ f j t, St.ok g t → St.ok g (outer blk NB F f j t) := by
  intro f
  induction f with
  | zero => intro j t h; exact h
  | succ f ih =>
    intro j t ht
    rw [outer]
    cases Nat.blt j NB
    · exact ht
    · simp only [cond_true]
      have h' := inner_ok hprem F t (blk j) ht
      cases Nat.beq (inner F t (blk j)).n 0
      · exact ih _ _ h'
      · exact ih _ _ h'

def empty (c : Cl) : Bool := match c with
  | ⟨p, q⟩ => Nat.beq p 0 && Nat.beq q 0

def start : St := ⟨.e, 0, none, taut⟩

theorem refute {g : Table} (hprem : ∀ code, Sat (value g) (premise code)) (blk : Nat → Nat)
    (NB F G : Nat) (h : empty (outer blk NB F G 0 start).last = true) : False := by
  have hs := (outer_ok hprem blk NB F G 0 start ⟨trivial, (fun _ h => by cases h), taut_sat g⟩).2.2
  generalize (outer blk NB F G 0 start).last = r at h hs
  obtain ⟨p, q⟩ := r
  simp only [empty, Bool.and_eq_true] at h
  have hp : p = 0 := Nat.eq_of_beq_eq_true h.1
  have hq : q = 0 := Nat.eq_of_beq_eq_true h.2
  subst hp hq
  obtain ⟨i, hi | hi⟩ := hs <;> simp at hi

end CC8

namespace CC8

def blk (j : Nat) : Nat :=
  (cond (Nat.blt j 21) (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x400f90edba880400a30dcba880400f50edb98804007f0dcb9880400f10edba7804007b0dcba780400ed0edb9780400eb0edb9580400750dcb9580400e70edb8580400630ecb85804006f0dcb85804006d0dcb7580400bf0edba480400690dcba480400bb0edb9480400650dcb9480400b70edb8480400610dcb8480400b30edb7480400b10edb5480400af0edb8380400ad0edb7380400ab0edb4380400a90edb8280400ac2803fb7141002a8800fedc30403c28c03b72c010029803b729410000003bc100fed950400a100edc9504007a00edb9604007800edb94040000008f040372e481001e003b72141001c403b6dd010018803721c8100180036a1c8101e00da87004007a00d987504007800b987504007600b987304007400b987104007200a987504007000a987304006200edc650402c0372188101400a9865040240369d9c101200d97650404002e5d94101f100361d94101d00000ff040361d8c101a00c87610406002a1d8c101600a876104051700987650404950098763040000009f0403b6d50100d008765504000000cf0403b7114100b0098747040240261d0c10070098737040000000f04021d8d4100000007c1009872704048030c8541010007321304038018c854100c006321304028014c84c1008004321504018010c84c1004004321104000000bf0400c840c1 0x1008c06bbfb728641008b86b3fb718641006abfb698641008cc8daa61d8641008a069bfb714641008bc8ca61d946410089068bfb71064100683fb690641005fbfb590641005cffb190641007f05ebfb70c641005e3fb58c641008dc7e3b70c8641008d7b68c8641008cff28c8641008c72e8c8641008bea60c8641008b7f1cc8641008afa9cc8641008a6a5cc86410089c7d261cc864100897f18c86410088f2d8c864100887e98c8641007ff298c8641007f6a58c8641007ef294c8641007e6a54c8641007dfd94c8641007d7194c8641007ce994c8641007c7f10c8641007bf2d0c8641007b7e90c8641007af290c8641007a6610c86410079fd90c864100797590c86410078f190c864100786990c8641006ffd50c8641006f5950c8641005f03ebfb728241005e83e3fb71824100684692a61d8241005d83d3fb714241005f468261d94241005c83c3fb710241005c03bbfb70c241003b3fb50c241005b03abfb704241003a3fb684241002f7fb18424100697f0c842410068f2cc8424100687e8c84241005ff28c84241005f6e8c84241005eea4c84241005e720c84241005dfd8c84241005d758c84241005cf18c84241005c698c84241005bfd4c84241005b594c84241005afd0c84241005a710c842410059e90c842410059590c842410058d50c84241003f43b6ea6010029c372ea601) (cond (Nat.blt j 3) 0x40363060876c50b040377321c50b040375321c40b040373321a60b04033e873950b04036f321760b04036d321750b04036b321650b040369321640b040367321540b0403262a4fedca6904024c90a8bfb71da4100a83fb69da41009d7fb29da4100bd89f3fb65da410032ec0032a80022bb0022a200c84b989dbfb61da4100bfff6e1da4100bf7f2a1da4100bef2ea1da4100be4bf3fa61da4100bdcbebb661da4100bd4be36e61da4100bccbdb2e61da4100bc4bd3ea61da4100bbcbcb6a61da4100bb4bc32a61da4100bacbbaea61da4100b808fbfb72964100af88f3fb725641008ebfb6a564100ae88e3fb719641008b7fb299641008d3fb659641008a7fb259641009fc8c3fb5d964100aa3f25d964100a9b2e5d964100a92ea5d964100acf6a1d964100ac72a1d964100abeea1d964100ab4ac3261d964100aacabae61d964100a807fbfb729241009f87f3fb719241007ebfb69924100a8ca9aa61d9241009e07dbfb71524100a8aa61d5241009d07cbfb728e41009c87c3fb718e41007bbfb698e41007b3fb658e41009d49e2a61d8e41009a87a3fb714e41009d2a61d4e4100998793fb710e410078bfb690e41009baa61d0e41006d7fb190e41008d2a6190e41009a261d50e41008e86e3fb728a41008e06dbfb718a41008fc98aa61d8a41008d06cbfb714a41008faa61d4a41 (cond (Nat.blt j 4) 0x55371ce81010fa1f718e81010f21f658e81010ea1f710e81010e21f650e81011c45ba1db28ec1011ca61f18ec1011b45aa1db14ec1005a21d314ec10059a1f190e81005921f150e81011a261ed0ec10119a61e98ec10119261e94ec10118a61e90ec1011821e590e81010821f718a8100ffa1f70ca81010dc4d21db14ac1004ca1f150a81004c21f18ca81010d261e98ac1010ca61e8cac1010c21d254ac1010ba1e594a81010b21e590a81010aa1e58ca81010eccb7186810108c4821db286c1010ddccb286c1010d58cb286c1010cd0cb286c100ffa61f186c1010beccb186c1010b68cb186c1010ae0cb186c1010a5ccb186c10109d8cb186c1010954cb186c10108d0cb186c100fac3a21db146c10039a1d3146c1003921cf146c10038a1cb146c100fe64cb146c100fddccb146c100fd58cb146c100fcd0cb146c100fc54cb106c100fbdccae86c100fb5ccad86c100fad0cad86c100fa68cad46c100f9e0ca9c6c100f964ca986c100f8e0ca986c100f85cca986c100efd4ca986c100ef50ca986c100eed0ca8c6c100ee4ca99068100dba18e546c100ed60ca546c100ecdcca546c100ec4ca1d468100ebcca1d068100eb4ca15068100ead4c9d86c100ea50c9d86c100e9cc9d9068100e94c9d5068100e8cc9d8868100e850c9946c100dfd4c9906c100df4c87282c100decc87182c1 0x405a9b87d96b0405255a756c87dcb6a0405a556a87dca6a0405a356887dc96a040570b97ca6b04057fb87ca6b04057d5a0987ca6b04057b57e987ba6b04057957c987a76b04056e4ecedcf65b0404e1ecaf65b0404e8ed9f65b0404e6ed7f65b0404e4edfca5a04056d532876dc5b04053087dca5a04023dbadc75a04023bb9dc75a04023998dc75a04052887dc65a04052687d965a04053f23c876cb5b04053d23a876ca5b04053b238876c95b04053c987b65b040537876a95b040538987a65b0404a8edafc4b0405284a6edcfa4b0405264a4edcf64b0404a2ed7f64b0405224a0edcf54b04047eed9f54b04022795ed84a0404ea875dc4b040222b9dc84a0401f5b9dc74a0401f3b8dc74a0401f198dc74a0401efb5dc74a0401ed95dc74a0401eb85dc74a0401e975dc74a0404b887dc64a0404b687da64a0404b487d964a0404ed1ea876ca4b0404ee987c64b0404e91e6876c54b0404ea987a64b0404e8875964b0404e34e6876954b040436edafc3b0404b6434edcfa3b040432ed9fa3b0404b2430edcf63b0404b042eedcf53b0404ae42cedcf43b0401b5b9ed83a040478874dc3b04047687dca3a0401a3badc73a0401a1b8dc73a04017fa8dc73a04017d98dc73a04017ba5dc73a04017995dc73a04017785dc73a040175a4dc73a04017394dc73a04017184dc73a04016f))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x4ec0ef8f908b07e8ad1ba96b53b06e5b14ec1963c50b0658f146c10763108046964c53b041d90c601f543109050c7142c113f1f5007f02a590a01a8b964a069ee5928100643210429d0ca011f9078427631a0418e1254ca8111508c854a48a46a400762108046147009d001d88401217630a0658b146c10a421080692e58a8100cd03b10a1b3761e027a2723ac0fe37238ee0f992e8ea82a58ca012313aa5b152c10a872080491f921ca58c281972c50b05ca58c68100c6303043725d201612e1d258ca817c191c13d00ca8e80388ff9136c1b62702280a872180402a1c9013a00f23660dc9848061258ca812644ac00c950304bbcb9c37260a0137e52607a3b60dc9728043b65ca01360a58c6810a821080460a9742806a2e5d281421760b042a10860100bec2cceb5284031d94c133c974c53b04c217430a0590f142c1018c7142c100c63130401cc40013f30a9710804600743110590f146c10097414065f71928100bb8032a1c81074310804210c420113ca84c53b042a1d0a010a842080509cc4281014fbb6bf26c1016f94f3b73ea6c1014ebb7f2a6810179a63729e81014dbb6bf1ac1016d94d3b73e9ac1014cbb67e9ac1015fd4c3b5fe9ac1016e61ff69a81016dee1fb1ac10169d6d61fb6da81016ce1fb69a81016c61fb65a81015fae5f71ac1016b6e1f71ac1016ad6ba61f71ac1 0x65d6992c108742180421d50a01654210904024a30d3e5d68cac10b9754804043c5fc5fe000005f04019509c14b0532e98c241ba6c32b056a90858c2c1521630b066298868108542180421d48601621c30b0551d8ca81a7dc62a05d7718a8100eda74043b5d5201005b04d13829cb186c102e9b0c6c1ba6dc1b053b95fae9b70ec1632c10b066298ca8102eb718a81badc32a051c88caeb18ca815ab00598032990c1a7c643a0662990e811250ed98380400dc532805d3714e815ad0ed74280421084201742a61b0403b300dc754051b05a0031d4cc14fd08753280406aa3b70feba38043fae92010feba78043faea2010feba980418cfb0025d94c10b800c7655052990a90a10985e85d85a0372a62013f15b163b3ed5354a347746143312566f1310dc9838042a0031d40c100c951304032d44c12797898c79ccc4bf472692376cbc4fc4036a584100db963048ddf06006106600c9645041841d90c201061943c50b041848e068803a962f00a8734042a1cca010a832080401d8c8013292e533536f2e7a4b973a040290c98106a842951b043b610a012251c01d90c010dc6438042a1d0e01641c50b04ad4c9d0428100cc403190d4116a37192810130b96438042a10ca0132c00dc400001bc11283f41ac42222813600cb533044e403254cc143623c3e63ac0680f04624f43e8572075) (cond (Nat.blt j 8) 0x6993e8ec11f6014bcb7630a40a62eb2bffca6429059328ca8122b53301d802a81d5086010c2819528cac10a127830047f4a8009754405eec1d50ca010a55277bc13f0065437059c81d9086010a473b4bd67f4ad62746f0dc7328040321cdc16630ba83280402a60dc163f4b31bd22173563963b2e7654ca3b0498039c021d5101975a63b041d4866600fa635047ec5c47957ec2a4975d932a041fc28806332bf6352b75c1c81e41909a4031951410dc6538059943803f59b560dc6528047c12a86d07e1499cb01901941981f46746a403298d4163f00ed974047d05a81f82897d258f282c143107875dc32a041e801ef1eb7c3b66120162c43862a4a41ae4aa66a165065975ca3b04a06d1e56711f998b754a04032e9841fdba60906dd7e8ec100dca650403f6dd8175dca3a043f5d5201012819807c935ea4324f607063062e665f718e815c2e5cca016661ba00a843a58e421d0ca01386f0188d2324761a05e66f816674199c683725d601183b660a0139628f1735fe5fc411754ba3b046d59d5986dd328ec198b742a0404746f243a17c0d97428065d298ec197ca64a07f298c24101700a65450489914037190a01656e44e42ed8ad1bd8bc786e9f71ac11ae2726306ea0ed9858047985a64b045942150ca010b97428046998c86ea62e9d68145d5298ec1003b65d2010ed9758065d28cac1 (cond (Nat.blt j 9) 0x13653405365fe6b22ac17163e1200e35662702b45b46242aa3beb8dc63a041842e1cca010b83208043b614a010664e2327610a05b0fc964ca1b06587282c1068859643a0616590a81842961b0590b286c16a11abb8dc64a042e10ca0184dc63a0405372612a56a76bd521760b05bb1380da02e148601859632a04fb02b81b87a4052377e2756c02e5d08176253223c1f30b9743805ed54d48f54954b53ec18325ad5e35ef7bb0fd1e3161680210c9010054324041f8af6df71968150025d51410075437044892a09636984a62b0661298ec1984ca3b04862f0dc9858049d08f2a6150a415bf16b2cfe612e58e8185dc63a05cc481404f41ea00b9842049ddcbc29bf2988641b8d975a04372a1601854a62b042e14ca010ed85480617728e8100394807923f84b753a05c9804f92237643d3f4895fe899d6addec395f8995ed5490ac281c42949956c569c81ab12905421080658b286c1754962b0595328ac12a30b87548048e1c8212e58a811373089c6e97e404f61fe49799dd1fcce0074324042901a48f58f53c47ee5d328ec107c0097425048f54f5fc85d4c00a9745040290c88100a943705cdc0372e401399c59dea5c842416a0474754932b04bedb1ab3a10bc1fdb96ca3b042e1c860122f85b964a05b8804e51ef2335337e816b4e91f15b9964ca3b042a41d0842012ed2e5669 0x610a986c16eb00b8744042e1d0e0123f56d4630b701b892c04a18f19a8029d8c011a2fca631904029cc8c12a026f0a80f4fca3109051f09e54d828c1f8fd3f2990e4100675a9819d5903ac1999919145f42e148201527630a0403310c18da73517f54676d0b0985a32b042c001af63537f5729950e41a65ca4b041f84a51cdbf4062e63c67267e0eb87580540b87518043adc754e8385e3db986d039c1845e403299141ca6421905be001d9080106f074665ca64319072990c24163f0b864280545d0c2817ee3b65a810b8510805e985a31b041e00328c4c1964dc3b059f802fd66f3f112906e985a63b04214f0b352c005ed884dad4c72995064100bc5fbd9fc300b8754049015e85dd6acad4be57ce597292c16622f065a6cbb99817f0d98ce01d4842011600f8654ca1b0594b286c10ef5290b9652805bb018ee5b292c1439018f1bc0ba84f9690ab8bc97c9988ba10902c42e1d4a010b87538053f829661690ec170031d8c014724700763208045d5c0a80b8542806a6150e4128021d0c41008743604de418453c2e190f286c17949d0c6810852108040432ca0b07e90c82413f13350158cae83c6a610864112057327d2e15e100db981040372e00100cb98404ad0fc1abae1368ec1a984319041d90ca0100b842404150c42010a80b82108058c7282c12351f80a20b87428042e590a01)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x4aa1d7718e81019dc18391ee98a754a06e9f196c172172d063c49e8aeddb55b5ddc3b65ce0172816597dc65a04210c820123612c3ae060e8f8a62e9ce81cba6109056c003b36b70fd3b56fb2b57711ddb42ed9b5966f060bcf848bc55677233af222223224225954a63b0489dd52d8ec10b95428048919060d0ea00631007432204ec02d88a84e5ac83e1bd8ac1db002990d416675018e7669060ad8e4182900c753504031d8dc100c743504fa02e950a010c7e47e87ee95318ec14b43e024062d005432004e88fa10c1bd82614ca01098432804032984c14a74ad942a61b0403b615012a7543b550a01066842c61b0529d2ad009543280508a56ea1281060ac06216360dca95804372a520137c6ee7a0062c01b802e1d4810ae00b9756056a82e54ca0134ce41a40372600137233a77a6e66bc6a267652200ca623052b50c42e1c42010e700b874205ba71c60b0578149802e5d1815a54730b94328043b655201477954a62b043b650a0112c942a71b0406bf36d7c2815f4187f66f771062957d47122191845e41c42f895a15b9854a63b04d0054326050a44a10455f439c150c82010f50be0b9842804b3405ec062817c03f4372a1201061e4d9d9a5ae5dadbbd40b98508042e61520185a320a061528cac1292942d0029cc8415765ae0b60dca72807f29906410fdfca61090403f29d413fc 0x10a107d065e89d4a941f01d018e8464468064e818642e20ac00d9751049c0f88ae25ca986c1074075325004320205509842c174dc63a04c84029840c11aa532ca0b04186f073326753da1b0404396f5062dcaec1d09b1eb41dc2802841d92ac8fc9e819362a900a985506a55086410dc954805a4661be0065435041d05e43b660601060e1e91d80032d84c1b63c61b0550ad86c1063e49062d50f499a62e9d281984b63b0402e984c100db75105d0e986c106e4623e506c2ee6ae9718ec198a531a040779542c61b04aa819c19647ac3f073406547a77c06622e269310e1b0658019251f4b9dc54a042e0900ca63305f8be98c424100da631050aae729968100ca6160592a20ac2ed975da3b0654f286c127761454067977374198371d52012a06d1c3d950864100a9845041934063e46a4994dcc575ca63a050865f2996810b975380407247687fc4286700760776a50e986c10ab0eb942804372952013ae94dc53a050994c7182c10875318047e69d718ec1271b9eca7a04027131185d8cd1f538019509412419262212312018723e626e60996a5d08641236087420805eab298c4241006532105094c42812b4a9753190406a30618c9a719508641badc65a069950864143606189ce1509d86c1542631b04fb87de62e95281cba6319045a550a986c15230639cc0873208049b94c9842c1270) (cond (Nat.blt j 13) 0x12b8060b5bb4bb07f4efcca42884bc4c178c03194d413e5236560065a854a0fa642190418733283295e313054ca63a044944ddcb849c1a2db9dca5a0558419391803242f71cc997804d403b65501068aa57719281b5dc64a0448a62d50a81b9dc65a04193302616d92c185b974a0419304a401c95cc1ffc2b83a419e5767064a5cddd944d92d5c8c4944c804a600dc654043cc8c8da8db1aec2c662dd4e814a0064b00067f1ca5cb419a44ab7cde50c1ffde8de853cd385dac192d064ad08f25508641062b9ff1fc1ee9dd8036ea44156966137c5f500eda95047b8ea4efcea8a3a66ae0f766a0064320059ac025d0d415ac28eb836a10e010ec4261f70648c1921961c50b04cbadc64a050aa586810ba4328043b690a015a20019f06fd4b57f142473f4ddb418a536d0a9732805118ee990b146c1421650b04252c2b90019ec4b17ab3eea714ec1368cba965904197276f3f14e17eb36c37a5af061f52fdccd1e56c4021d09812403258dc163b4829d8ca013e2cba765904ea8eaceda4c7142c10ba742805caa4c681a74c53b044bc06ee4b84a67e23633f57307382aa40b8ccc5d0a546c10000001fc1765063bc032ea4410649018f2063a9d80de8da002e97bb0a20a5097b42b5ed51a4038ba0b8cad8015084c1a985219042852d8021d4981087210805ed82809a0a8cb303d01991c87a8e (cond (Nat.blt j 14) 0x14ae729541a043b0197f7a3a65f43b041d94ca01001a7f7ac060c17a0187467a06281bd01ae10e23fc4b3062895d95d1fb9d99fa9fa10c8d52e52c0b23060669019284725a6a62c51b058ec3ae98a014286818200e7066a82d02e084680eba72805ca990681700069e95bdf8d49d5c5f954a4fdc2f4182b061ed9969b150e814240eba63805fec19a50afbac543a06e9b152c14610eba328056724001a747a15697bd521060956f4187773b0a7643804029d94c17e3061cc1ab44a67e14250a55697bd52100c96470419263ee0b46e60649003b2e801eba965907ae9d9641ba9c54b050e02e9cca01341d904201941c50b044635a7c543a065b150e81146d518c77650b2014f9ec93d82a9fb8197606e065b018f0c96f54b055b52bd88e9f710e810087324043b69ca010ad72a941a0407226f6964c51b04186b0eb9738042a590e013f9ba9ec6b07fae596413b3001a7d368060e818e6123124538087543804076a73e2f72283ea067f0187812d7a0065801962060e0d99be040ff1220ac07e0e712e5bc5ee13900c7537043ac4b9a4bb239066bc196700ba730053b9af84bc0060a4f8dfccfa09067e4187506000743270418346f43300dc54280401d508810d990186e060b13804b06e4187c1a332f0dca75804cbccc807624bc73e2ff98a542a0418757ed3e200b6435040190c9c133b 0x10eda8280663b6968182a531a06975d0e81001a3306eb9dca7a06629d0e81a75c64b06e9f712c10ba75280400608de06e5e3070060fd5a56b4032590c14bb0689838c1ae0007432104371d0a0106cf52b9b9018f656e287a42e05949068b019419119a63190e813e400fa645043b8ccc1dc19742fe5243e62e3729641a06a5d486416be99042410630c1d504201459891ac0421441c0fed7c4057e7f806ae0182a6bc008732204e8141e04a5063b419a13ffb65c64b05237d060b96a175ea069f4ecae9b192c143c009832404fd9fc8260842010dca828050d4cbc28a0a9cc68185a643a06e9f192c1731c60b060a9d0681085310805d07182c1112325410a052754c61b0404391ea753c61b056bc07ef7e656c00cb6430505a548182152b47e067a41aa57f70a6065c41aa336c36d066bc19e1066f419e336e473a8c643a04196e532396f0f98a435975a43b05d7190e813aa29b0d9732804e99f9c52e8067b55ce62d90e8137c4277be5a84232fd098521806169cca8101fdd5a42e60ca0142042201eec01d4c8417b60dc752805d53182c10043bf3527b34c07b653c425061895b0031d50c14800000fc13bc7f007500c654104031950c1b65c54b0403d951414f66a83b20975428042b4192b00dc954056996893f0032550c100ca65107e9950241066dfe9950641b97ca5b04dba5f190e81))) (cond (Nat.blt j 18) (cond (Nat.blt j 16) 0x41a286aa06ab998018e663e06b891a09fc18aa060c90068d819a2432c60b06d8b182c1badc43a05e257cd3819c4029cc8012aa95ba32a041d0180e8a14a986c1528731a043b6a1601a73c61b0418a50da7328040062e41b28291dc1ecb985b62b041f2e93186c1364479752a41b0405ff1a51870039d8f03a41b3a07a067f84f52911bd9d11f91f0e6e23c9950c9842c10a52e9067dc0190c8c10b5533069f01a7ec75f64b048066f47065bd7ec6857e43660ca0106ac0362a98ba43a049a9ff40061d018b606a8165f43233a20600085324056c0ce91cd6f4b80afc4fdd4a986c1017e42f98cc3804d11ec1c419f546666b47575ca64a041870062c818ae5b806cc11c90e80325d5c100ca952053854a41a7406cc018a2007432305ad4021d0d010783f70a906e0087424046c8aec19e966b067ac1a6f06ea8785eb429c9c5f96a3710e817f206b81d7290e81a42c61b051752c61b04cb8254842010b521080661690ac195a732a0402d4c901ba7c43b06d7710e811c29c02e6148198dc43a041a78436061bae3729e815a7cafdb5a040329d5c1001876061d01a7206b8e56e9ca814314720018666384ab75dc43a057b4021d48810b9752804365d4a010ed752804cc0183b06b8d8d617710e81b75d64b04036dd0412342a62dd4a8198b743a04fe5e0e98328055e4a0da7528041830 (cond (Nat.blt j 17) 0x13bb06bbcf9c3d88e17b998d7e8013d6b216e48197813f06ec019b06ee069a04c158dba9af299710ec165ca43a059e019740019795716a34e46714f70649da85edc1b7600dba63072e9952410f72b65344e34b66e598a653a054ca616d0ec14e5ba6dc4b072e990241cba64190419700085326041be9069e419a5532640b041a7cba6c43b054d948e9d750ec1062f98cb102c14f83a82ae527641a042b80063844b1a855e81ae512e06e8418f34e90699c1ae31a267506dfc3843881cc3f02fc1a63068f5c9d2d1afc1d1ae43acaa938d1a819d38461281290ab0ac0700639c18bf0b96732b40619c1865065069ac19b75c3e41d83e03dc25280ee62b0ef0bc0be0b40f30638c3d42d4098a543a0662e94e81ba5c64b040062f049d9f04a418f862206de82e81a3e17d4e44af6b44be4bc4a406e72206f2a50620e632a068e1ae83dc18fc0611243c1ae806b98485a882d8accbb0510306999207d95dc43a04c14063c1af2c400af4c8c19af6216374b73e55f4019912a0f9002260669569418f35fd063dc02988541985a62b04de818a54a986c10dc9528043b654a0195ca64a057e418af0c5ec0063b17d818f03e54a60706605f806ba018aeca7f64b041c40062b98d018ba4c3d82b01803e59b83ec1a306f40612775159c1ab206db818e00b84370e90ae0621f30064325049a0019080c1 0x1201af769750fe1b87f29042416ac00197f6a90668d5ad9a59aa5d7292c16aa0679bf29952416e901907282c1581ae76e700031900c1641c40b04032900c107613f3ee3f334097dc53a049062ac1a39025ca906c113b00ca413041a3614b2006bb381d419bb1a06f51a25ee06ce41b3706ad5e06aa419c1b3f6b30ff06fcd4f41abb4fa97a543a05f1f5065d019f206cb8186406a981a283daf10459f01aac0608932fd0f87328047adabc9e2597712c1154d25d7712c1a975419058dc59c7063d04d02e594e011003396b653672639bc2997712c13bcb96dc4b041a746a0163da5fc4b072990424197da53a044b58c006ae068066b85cdba05d57841b2c06ca81aa8441a7c681b326a60f24ed065a01be606fb81c631a4381b2200c4313041837069e41a2f067ec03f191416ae33100fca6504032991c166c069f1fca59690ec11610e87328046e95cc99dbea1ee59681ca653190402994d41a65dc3b06e5b70ec12d9dcae5bdd7e25f690e8162301a85b06684599aec5a16d01aff06bf41a7b101a6f341b256790e5285dc1bb94e019eccb90256c1390e33e30e70fe66d01a81ec86c8b8c595ae859c19366606a4965c43b059065fd6c81afd06bec1a7900cb647041a6c281b226764bd97dc43a041bb597a643a0419b26ee6e06e2187965b710e8167d069f419e9065e594f286c1141d4c4201)) (cond (Nat.blt j 19) 0x5cb01a78062d02061c8183c06be9e8007291ee7631f063c06e9c1ba50e3068a41b230ac06bdc2d41baf72b0689c543b301a2d066fdba58941bad721568071842b86069dc70e272d069c51f08edc8c1bbb0d5ac7841b7f6714684e985b962a040068941a75972ca1b0512e506df00725207a9cfc7b01a29066edb942fc1aff621068958e01ba306e842a01af30b106ea5bf55901c3d0aa007532605c981a72082f41cbb4a006889cb92cc447e5664633c1b7a01c9de47a004310104186c759643a0421cc4201562973ca1b0406fe1e37381e5070d82e01af8067f98c41b7c06de82841aec0aa06e89bd94f428c1ba42395a0071341a26770762182645fd09d0b5c801a6c01dbc1ae7067f5d8419b36bd721066dc1c3557f0dbfdce41d17ca65409041abe6be065c8186207522e6f22bb7c0072b81afd069a419f9654ca0b050a909c8065c018761782b901be46f82cc19f97331e062c06ddc1b7506bcc1f01ae70a506df5bc54e01b1f188d01b7f070c41f8876b06b8c19af6b96fd066cd5ed9e59e82e5c82016ba00732020516f9067d50925f290e810d96538050ddafc5c80581e018e0069b804204257c0007532305cac6e019f16e9530071d01a7f0085323044d019a66b06f4066a81c2857256c0087536043a1d4e010087524058a97540904cbc5f419622ab347064a81ec4405a802904141 (cond (Nat.blt j 20) 0x5db41935065ec197d22e4ed070cd7a41c7f067f4a881afb7270dc973805da93d44a65d3286c14bc06d852f8366d06ad5cb47959c04065dc371d4e0136c1e607d065f007fd065e418e70698c1fd9b8214c8201065d0da81ec197a0b75428051c13a8076022577a227673071e01a64067d81bbe06ef1c81d903e838c1a6006ce81b2e63c0ec06f91ce15fc39418dd3046e006906a0dd89c06d881aae068fa593282c1741a880f847f47e4b211d9c1bf301cf83e01a3e22377822567106ef01bba06ce03841b2c0ea06f89cd8a0670680b97218041801c7557c0e2067dc1a61066d42d0f881b2f737062941bef0b685b972a04406ec01b28411ed106db83d5bfa993706c100a641305aedcb82e41ab6004217640a051dc3c4031904c13fa06ac5be42edae000740c1b626f80ba6b701cd58487e9dbc7f03bc1a3566806ecc1bb106cbc2e01b230e106ee5cb55d01cb806b8c1c6d0ba067adbd419ef068e41cbd302b01b27061f47b499d5dd2a1cbc1be716f46b0e920606e9c1825116b5bdff2990241ca6f43b0419a75eb002da5f70ca8106cf41979011bcbbc3a65cb106c13f206aa5bc42cd69c072e1f37681f50e8142941b20061d8dc49801c6644b1e606ca01a2e66106eb01baa0b106bf02e81bb272656d0b3067a01ba206be90cb042c12ecca6fc4b041b3e6ee972dc1b0568c01ef7641f1 0x5800dba73049941a3585a742a06569d0a8195a743a043b694a0156c1ac1e80953208054a9d0681a84c61b0418ae2625b5328410a040068d54e1d0a810678437214e010ba853804c3a153186c1a85d64b06e9f186c1236068987e03b6a0e01065fc8dc260c8201238239001a212e27c1a12bd88c19ff4250668c3729ce011fb06980372a4e01065f41b3b074a95074da98b186c1064e19881cbe069801c22068c01af8066e0371d0e0142906ea419f17b106d857d12a85a53885a85b018a51c19b50600ba753806629d4e810da7538048888b00260c981067ec21504201066b88988b96848b0187a1ec001a23068e41bfb0075322040214c8814253f00ed832805ee9ef003660c8106ff47b4f94894077806cb81cfd201b327745e775dc64a05dbc1c7806fed8e179de8cf8e616d8ec112306ca0197206ba003b69d813e20ed7538053a819a64c02ae2d447b5ef975c64b058c019ea068b0fe01ae6066981b7806780fdc1caa06ca01cf70076322041b2f0728c1bfd00ba971053d8de06d002e5d5010ba743804406680fe0306d90206af9da84bc4e44c11d5390d005067941a273f395a643a041b622a7351d17a0025d5041060ac1b71066e4fc018ff3e9974c61b04186c065e04b88a44d4186801da419e3295fc032e998177276a77406da81ab6069981a2606fb8032e84c1063ac18217b1))))) (cond (Nat.blt j 32) (cond (Nat.blt j 26) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x41aa97ef3695ac5ab36c84b973a056899a1185af11955b119d2e8fe90d019f20ba7548041c329fd96c10046757ef097f8dac1bf906985199898cc1681ae55e800c1b3a6f406fe01a6046506bd94f01aac6742ba6ff06be0197a06ea81b607f406ec05a1ed1acd894cbc1ba057f6b800843260400b108adc1d280c1ba4001d64069c429c1a670b03a76e177806d9c1aeb060ec182906acc1a2b071d41aaf06d941af56f706afdfcdb9818ad324002981a660af06d881af206aa81aa83294f6473068901c6c0d9a82a4b06bb81be80b87ea7e806da01cb825ab86852c5fe9ec01c727e6090dc1a201383f6001b61068842941a6506a9c0372a5010a7241aec06aa01c6a0ad06bc01a2206f99fa11c5f981cb61dab05fdfe01c707e45724af7ae06e881d7107c06ea81c7e85ba63a044f01c0025d4d410a9662327640a05bd2993042c1974dc1b041bf901a9c1b802e60c010739018b7001a3e7e4069a81cfe06a801c62069c02941b7a06ce019f80087430042ea10e010602fd07a4ea63e068e81a7c468781c3e06b9819f806fa01a307f0075bc1d796a0062881c01ac1cfe06f981b327aa06d80ec01976742c61b050fc19b1066f419b9072b5c00db971048d41a606826150a0162f00a85410418bc17c0602663d0e82e94ca010638418bd532101c29d3186c1067a94a1d068127a1ee1fa001a34 0x41c3c06a901d7006bc81cb406b881baa6fc0942108057d16f1784c4e8668064f539c19330ed940804193694a210a040254c981ba2c61b049907064ac430d2630698d2ec1871073be52ea0e8194b832a041a29011da9d7186c194ba72a041a38073b0bac1ae001c06ac40250c901201b7a4a8068981ae406a892c5ab01b2e57462906dc9cb1fc81be61a6061f1bc819be06b981ca606df81cec072f212e9ce81854ba2b06e9f716c15e194a752a06529d4e81064a48dc1a374a10619c006aa556a606ca15b988c1b6c72609fb01be01a0061d9bb01c2a069c91dc1aba7e44af7a03615b16ea5ab0140608c1ab97e3074ec1bb70be06dadc941c29069c51d81db06a57ff498b8decd06dc41b2d069ec3f98e4182f072a4182910d8116e900a63230612e5ca8152b0738c0060801aa6441ab67e0281a78060a9df16bd1cc1b6e066991dc1b68722066a01b2a6a27fc3d8acde01b2456a06ee8d9c1d3806ed02ecdfc1c26069b801d0c801069fd68d58dc94192957d0629c1cb137267154dc63a04606ee9fa850075420051f9d7550a8100ed7540407fa630060981ca0060801b6e67c43843767a42100a67b06bf558d7e01b6d36417533b4204370d97548040219e5fcc6622060941ab3071cd9981d2f06ead1a8dd81b3f068c5be41bfd069941ab106dadfe51f11f41bb57f1072e41ca9141cf87b9) (cond (Nat.blt j 24) 0x58b40548732a04f9d8c41d24072e0abb29fd8ec10018700a16f206dd16e99bc1b26060c0187e06ca01b2a06ee01be4071d81da8076a81dfd070901abe77206aa84ac1b81be0060e10fa5cb186c1070ac1a3f1eb074ecc101aff06bbc183106bac2c01af9281aa10a60dcd58b97d81bd7f01d317eb625061e58a01ae70ec5766260d98548058980061b41f8a075b81aed076941c216ef06dc56dd9b01b23060b44a01ac1bbd06ed5dbc1835070a47a41b27060bc187b06c9403b6a50106ba070a3b9d975a041d12f819ff4e2063c53f01da506bd50e41a3b074dc2b018bd7334bf071bcfa81bbf4a94bc0818750735fa6bd6bc001af007b06b88032980c14e74f04ef525943a60b052dd4b82150c20176d3bc065c41cf95e5063bc00eb0d97538043981c2b46c07206af538c3801a61001abe07506ba9b981b685ae66306eb1d98188182c0708078018b672c4b706ed019f84bb0dc7308041c6706dfc1d7d06bfc1ce106bbc1afd060061b41abb4e14ea38e813881961063b4ee53dd380031d51414b7065a8196c00875400401d4c081094320805d942ea15201428751a0548dd47182c14f8005310106a17186c1098310804ca144281a83c61b058e80067501ba60778d3061801aae4b4068c82c5ba01af00b2068b92f12f41b7e069c02cdae01b3a5a06357387fe06fc86c818a8067a81afa (cond (Nat.blt j 25) 0x54e81b72061f018ea070c0021d0801428631a057f910084213055fd981e8126ec00c7313055d10062d01c3aa82c61b04284abc1cbb00dc637040210c4c12ae2eb36206cc49f58850a0c4281322954c63b04255082010614f00754b5a85d63b04d94d80006ca81b330e106cd8506cc1cc81bb45fa6af22c06489de149019706f1067d14b81b28077a81b6c074b81b3c0616b16b206989acd8eddedcb01a6846a4a998dc53a0418ab98dc54a041cb252b84dc53a05ecc457333a569075077002f41b62061b01de406ec17d9480196c6ed6f50608c19f006d981b2453252a75cb9aac1bbe07081c8cd99bd01dad061ba5ce986c167706cf4f1ac2c3addc9fc10a1cc6810dca748040318c541562635626064c01d3a3fd6fa4f71509d4c68197a753a07d94c42410b200025d4c4112e5718ec10ab4f34e0002c81db906e957ad3d419616e26ea6f807688518706ccc1b3b0618d2109e81b3706185fe1c8da807f418f3067941af9528526209078c81a370fe3dbcc30758d8d58b5d9c1cf10739ddb11975c63b04f902a5bd400b0076bd05240678c1db706e8d7a53cc193f6e06e800da971049dc1b386f5061801d7f00db973054900365d10100db943042e50860194a632a047316801b2f060e5fc0eac1bed6fb2b506c849072fd0e02d0842012ad365ca8165fdb4a0428c029d4d01b8da75a041aa6 0x4a94197b7a557d0ba06f941da77794f676c77a98a631a06629cca817790a006757606977c5780659ddec1dab001ba0137074b01c2a67057a06799d9d0c5d82c16b20b672600c7431041c3c06ef96a81e3e06f801da206ec019320648018e8066b81d28070c1a164743c60b04ec2629d0a8198da74a052cc5ac1b7d0612c80ba852804bdd4a10c681332421c60b048610c281a8dc42a042ea08601004ac18f606fe81c26a85c63b06a17192c157476a064e9a004a018f706fed98418f30708ed9318ec156a066d9cdc18ba31ab4dfd23a00b9821804006db8494295bd52b93b419c006db41b78124078b41baf075c41b7f0ba84280437210a0106fd58ed59419b17327736f026d0658c289bc818ff0719436610a0156d0098424056a426108201063a818b200a84330610f186c1063e01cf006fe29d318ec106da53eee9318ec100ba6470610f182c1a84c63b043b2a160136f1cdcc27620f276318db8dc000f606de41d75063841bf106e841d63070e548c30a41c495cdd1dc4b90e453a136f215430a04db0006cf43d018bf06fbc1d01b7f075841ce93a5064944955e959a56e9d281ba7c63b04df8dacdf4da59880062f01bec62c5770d3f9d5318ec112106484006ce1385ce8dc93d8006d803b81b3739206cf41b81a213ef077dc1b79074ec1b696be6bf069bdb8002a18c4106dd81b34562))) (cond (Nat.blt j 29) (cond (Nat.blt j 27) 0x58984941ab812307ab01c786be5e8068d1ed5ef41a8b4a6070c01df2072981ce8075e9bfc01d509c106e95ffdfa01f2406ca52dc7c02d42a447e37b67a606d6ff0b3060e5591ec1bd01db9077dc1d77068fc19b306ed42e54860195dc32a04006fd81eaa070b01dee06ff04cdca84841d76065b01dc19b2075d18b00261510162d281c2384a732a041e2e0ae094b44e9ffc58c06ee076cc1baf429068e5e005f41be60fd76d071c1ad97801a2c7ad069072901883710860107a8ded025d086010bf06fa81aae070901be25f05e8070981de6077a1fcdca401508481095421804182617712c10658c192b423075ac1cad071cc1f41ba90608120984218045067d0cbcdf25698ca810a5a73c60b041daa0a3218730a041a2f077cc906fdc1bc006f94193e075981ba4071b80321d1c100ca74004e00c842504032909c107692087182c1a21c60b041a2898dc32a061370ca810660e982180419b906fb41be7077a43fa5460195ba21a04006ef01932074e81b78071881e7006fc81db406f881964984a61b0419bf540210840174c632a04031d094106eb98075e1c87182c1067f61770ca81a7dc32a06a370ca810ed851804c92169c8681004f02801bab7ad070bd9d5ca8a9c197d7f357f067addb01be506e8d6c41c7f07c06cf41bd96b861e9c3066d46743c61b0418e3004e9eac1c2d673728 (cond (Nat.blt j 28) 0x55d00070a58d96b01cbd066ac1e63079cc1d6f071ac1cb50738c1ee9060cdec41834a64c32b069970cac1069bc1a21060a818281c1838060ed9530cac10c1c6006699d88182e984a32b057dc187306090182b065bdfe00072c1eb019ba071a01e287fb066a01ead078c15e5fbdefc19b8984b32b0662e9ca81337061c01cb8060ac006695fe93f9fe419a107aa801b9060a9e98182467d067e801b806ffd8b16881cb3066841e39072adbc41c3f071841cb907afc182913c07aa01ea10709c1969072d4197f7ef2e1675068f49b019f97e86e60608ffa5d0e41527631a05ffc3a5d4a01006d01c3d06fed8a84d01ebd070fc1e21070bc18250729dbb5e881ae72ff4b5067d4186b079604c85990087541805953186c124197d065941da5072b4356016d060ca529cca810e01ac1735b00f2061ac1b38006c01bf95a213007ae41c3b077f41c2b060841ca36e977e066b41def06f84186a5af753c60b057946a8369d5201602f41bf9418e43b6a12010a4218530a04286a318ca8106d077801a66006a8606f0ee06fe5fec1c7d6e37782f5067ac1bf1070d41df707ac5599ef1eb01c818317265e00f2720060fc1de9077841dbf061926294ca8106991dfd6a15b9fe0fac1dfc7ad98ba52a06dd758ec1079f818265bb075e84b81bb8521a60b05e99ffc01a50e906fd01c2e06fb17e896fc5e3 0x41d694c18e1063a9477a2e50b74a1001d3e06b0b8541868581d72062f1ae0d06fa81cf607ae0e06fa18d4f07f942a99e42cc1abc075b0197f072c9afc1d66068d01eec06ec80298c5c107dc41ceb068c51cc18ac3dcb01bd32c18f773773300c6417051a403108541165d690ac13a0a9754390418bf066d85ca5ca8c6c15f3011dc18ab0af97dc42a05dc4bd819bd065f65d370ec1a63c30b041e3e002b5ab40298c541060f01bbe062c01cea07ab0032e8dc106eed8a00318c5c107edc1f19ac2941d38068901ca46b1068981ebe072f9199bfe616986c1061141d3d065c0187e07bec02e6088107d8a62990a810628d90b186c10628019bd001d2b6002990c41060d003290c41074f41aa70778c1cbd072fc1d3707cf418a7072946e819e7074cccfdbcc18700da64280436994a0185da64a04187c0628119dd841f8023257b008c569802305b9008bd6e40067f6d9328ec1008b1d650ca81001c7f76e001c724ba001c7d063f40071c1fdc02265790089419380089025d0ca0100888183200885ce802200618401ff7ec007f81950ca01001c710bf001c700ed84180401f9633007e01d0c8201007d99f8007ae003f728c1001eb800ecba2040070e803725c010019be7f4001c3f06598007cc4025d95c1001f2f062b0007cb002618cc1007a1cf801e777c007998a001e573c007918b801e3)) (cond (Nat.blt j 30) 0x1069fc18240769c1f2b7f7069f5da1fd40069d81e76072d02dc1aa007be81a7a0b1974d61b0418690074210041eae33606ce8d8800c88940b4069f41ef7069dc18b00768c1fa9063f6a5d50a410709818e8062b80075cc28096e3482c81a7b07bd41a75074941a2f069e5ff98e01ef3069c41d79079c42b019eb66e069cc032584c1076d818f00a1063b818736b85e606ac8187b5e006394187d061d01831063a818fe069d85ec1f32063a41864181bf6063067981ff9060f4187e84b961a042902063d01ea9063dc1b35061f80066d0193200c62150613718a81003718ca016ad07ad01933064b81e2c0b2200282a81a7307bb41a6d073f41a27069c5fd98c01eeb069a41d710a40678c1a6b076bc18e900ca642059729928106c9418b25bd06aa56dc7060a018e1063941a6d17266c6af07ca419bc061d0183b063d4186f066b4192b00421020658b186c10ad0609c21d0420184b953a041830749631a041e241b9064ada94006bfc1bc1cf5067fc2069a5fb818b01f00a2069ac1ee506994187e069841d6963e075c41f77062e418a1062dc1826061f418b206f9c6e019a4063ac18e8001cfa07ae81ebc075881bc1a6c075c018e06bc0bc64186c639452681bee075a9306fb01d76068e818ad07fa42b99f42dc507cfc1ee2062b818a1069a818b2985b32b04fab2e990e41063829d7712c1 (cond (Nat.blt j 31) 0x43c41aba07cd01ab4063b41db20bf06ac01db80b2075901a6e06ae0183d6ad077801a25064865f298e812b4067c9d0b286c15ef22506cf81bba0657ff079a01ab4069e01f622b25ff72d0be2af00523c06e0ee06adc1f3106ac418ea076bc2f01dbd0656ff741db36d50818fe0648819f0063a48900075801a6a06d06ab01db4076a01aae076b82ec187d0ed06ad81f3006ac1c076c819046fe694381df2067c81801bf6669288ec18e906ad01839076f01fe26be0c1922063a01a3f22300c64250449418237e8001d3e069a01ac1aaa076c81da606ab01dac0b9061ec3ac1ab407cb81aae681db006200dc61205bed744b077bc19ef741bf36661c1c2907efe5d74cac10720ac759642a054901924062d02dee5328ec107d7e37ae065a41b3807cd82d0187585b942a0599c1872429631a047ec00aa4e44e5754ca3b042a0ee42ca17719281067fc031905414fc001da5076842b9bc43801aa907c8c1aa3074cc1a3d06a841a7f0769c1870079fc1ea307ed41ee90688d087282c1a642109054063b818e97eb00c64310590f282c1061a01db10819441b60648c00bb06a901efe069f81a7a0768818ba063c0183f0670688ccf00074b41a37069ec1d7b0a8069e41da1061a81ec2e81aa307bf41aa1060981920060d84bc1ee30648435ea061a040619818ef759632a040069dc1e77074ac1a35 0x106abc2a84a81af307db41aed06bc418760f8078ec1970062985fc1938065c5cec0299094107a8be9884241070068bc19273a997c632a040075e41aa306b9c3077bc03258cc106aa89cc2944941aee07da01ae8064841aec061c41df4068e41935581e7e1b006194196e0ea065ac1b72009c82904901aed07d9c1ae7064801de50f206b8c1deb0e5075dc1aa106bac18700658c18e0077cc1e355c1d61181865061fc1f31068e02e5d06015001d9040107cac019505c107700c6515048d81b21066a018f15212e6139065a41a41966630012075c81a7c06b801de00ed07f06af81de6062bc193e062ee59728ec10fe06b9c1f3f07af5ae81ff339bbcd0718c8d1be8606a9c1aa5066d41b210d96428041b720d963280419350b20e9060a018e936375b964a04187f06b80193e4fe07dc018fa07db94dc18fd85b742a05fd80064e0907fb9ba8822f6f507906ae01de000ca630041eb7076e439818bd1980ae7430e8064c7e9950e4106c980075a41a7306af4186206adc1db70e406ad41dbd06298182d0f606afc1f3906ae41db1077943061e8fb13dc4bdfc81eef068fa5f28ca81376001db9070bc1d67069c41fe9068c418f352f341f59c0193b1ee001d66069c01fe8064c818bb063f81af45fa064b018fa064a818f2001db30e007f9c19bc06806d8c2fc18f8673079ac1974069ec023f071)))) (cond (Nat.blt j 37) (cond (Nat.blt j 34) (cond (Nat.blt j 33) 0x1078884bc18fd101e6e076d01abe069d4283673207000c6531042064fc1af92ae128076dc1bbd065a8197773206dbc5b019790ff73c06afdfa01aff07bfdb8c186b067a1cd5cd80078804b42834770065941bbc12c00ab01db106aec1e6f0a0cc2f84f81b2707e841b21064e933c1e2373916906798206f06488193d012079b8e738076c01aba06bf9a07899906b88aac2f44f41b2607e801b20064e41b24062a5be41e2c07ad8187d122101a71065b65cf186c1068f81b9bd41ba906ad8215082010170788c1abf07acc1c6b063fcb3c1dad06adc1afb582e84e81b2307df41afd06c8418a6077ec4a09129065a1987e990c241fa64319041d90820106181bc02d41895d001084041007410205ac42e5c42010699a5f18c681069c000c2c81af1077e41da506abc28270075433042e818b5064c000768c1aad0b006bdc1a691418310f7341ab513006be41f7306bcc187c6b6065bc1df10fe063b02825120065b5a06cfdbd018f3066d41969069903f47e9cb1bc5addc86a5d0c641064d5ba01b206b772106a9613654e81953c61b05c880075fc1aa906bb49077d4806ac42b04b01af507dbc1aef0a084196b083f01969581b3b6f0063bc1a600f9065901932069841ea500806ac01d7e06aa02ac1af2061ddac41dfa077c0637e084d4197473707a900077ac18e7075f41aa706bac7077cc6 0x72e590e41064c2a5908641a96430906a590c641079903a190a0106bc41b3b7be0609c1b2906bef6ff2a681241f66060f41b2e0fe87580403fae101e8fdb6a07aff2a681b64dc3b0403ae59010eb64280400a1a01de606bc019720fc078e01ab0146072a019af0fd066e9bbc9b40495079fc1de506bbc1aa60a19dd8c284197106abc1e33160077a44fd4f43a1d0a017630632c5f4d1c182900ca63704699fec1e350f906bbc187906c8c4060c81f3ba32c30b068c70c2c1066a83e019b56ea268001de006ba81aa13c286213a7c196c0f6061d9d8019e81c1de607ea01e2e13b0ef06cd81fae061e81e91969930c6c10e807aac3a929c00a1801dbe06ba01a7f73c2c7381e78061dc1b2207ee84e1d536077901fa6078b04e43b41b3407eb81e8196a06aa01b2c06ca81f2a078c818fb0c20f40ac13a061d1b9c18f9061d818f7069f40341e77066a44e819a3064b01b6b00283e076f01ae6065a01de207e901e2a137243ac1b3207ea8c079d81a7d73a061d41b2007ee0506ca819a8064941b018f9101e3606bc19c02139066881cc1b7800283d076ec1ae5069f04d6a5d0c241649065983c01d018705a47200e30e50019fd06da418f4065fc4d43bc0737132201e7206bf8acc4b41db806b881b2606690019508c1123542630b05fed9a81b2206bb01aea07c8819e5064c1d3658e810019a0) (cond (Nat.blt j 35) 0x41ae9064c01dc19b40a2a8032a5c41078b41fef07a8c1eb90a2c4690196ba965439043b659601181b717f45ab065f41f2dca6542904283006299e941be0068e41974067a419e706b981efa07eb018e8cb042c1975ba3b041ab4068c81f7a07df81ff8962dc1b053a4192f006ac1c01eba078801b2a06b845064a01979067e81964067b01e6e065a819ed06f0a28819ac00a9755041b6d078941fe71a607dac1eb707ab41e73064fc192bba6ca3b041bac06dd0196e064ac1fee07fb019e306d89ae8282a120073c01ae0064dc1978081da807e9019ef070c019f2065e40077f41b2706dac1eaf06abc1a2d0649c192b001b01eb6079a85dc19e8069601bfa083179065b01bb806ea8183b065ac1b68079c000ed0618c1f6706d9c01c287c077e81b24066984c01e6c581ea017e06a07ad01bf8078801fe2079a05d419c4a41b7007fa81abb7780b606b90206d98360186107dc81afc54007d941eb1079b418bf062801ce1062cc2fc1afb064c819ed062c41ab82a0722001e66173077f81fe006512706db81fe650506fe8036e59c13c2879077dc1b210668c4b41e69079f41ab806606b841b637e6060f0183e87b964a061ed90a810bb06bdd2f419e977506ad09f1bf80079981e6216f06407ab9006fc81e7c079e85e01dfa07ef018448c1b6a07f881fe4077d01afe06d881e7e077e0287e (cond (Nat.blt j 36) 0x41a71066e804c2ac1ef5548632a061765d281065f419614bc067ec0078e01b6207606eb01931287941bae0a0a0197118293d06e901fa4063c21658c6811b706e9c1de107a946c84a01eb92370668429c1ef11048c1c31065e4031d09c107ef1c87282c10719d18d1bc01e106ea8282406e901e3406cf81ba8064b420a407bb81a201b00689c19a3066edfa019fe005078e41ffb00cba3304a0a207bb01b7832d065c01a620648079c79819af0658e612e8ec1849732a0419f10a0803066e0196907ba01d2206bdc01c1fc1ee932a07aac19fb0a2fc19b80c196d064e018fd1e41e606580197e067c1f8e5f728e81066d819f807b981d200689003280a2f419b606e941e3307fcc1f41ee706799a840329cd411019f8079e869c1975078c028ae07f9830b96328041fbf07f841ca36be066cc3a41e818e806ee41ded067b01a606b906cdc197c32337e1a7067a80067d81e781a5065cc1fe40a2e81e2a06cd01b780659c2e8207a07b901ea60a2d02cc1f3406806dd81f76076d019a406afd0e038c1fb0070f11901ce2065901b6e4ee0a0981a3f0659419a8067f4df41a20001e2906ccc1b77078bc1ff1079dc69028ab06ba819b5078382079ec19ed13f1241381a5064c88ac1b7f07efc19fd07fe419f20fe07ec41962066841966065903fc0067d01e76341972067d41e01ee2078a01b32 0x106e80d917069a81f6800b984004db48c4282306a8c04c1ee606ef860e207cb0186106ed8287e079d8186236d068f81ee01ed066ec1aa70087534041f7f0a0ac1fa3006532305ff41aa007de0e7fe2240bf068c41ff017a0a2ef67b1968100db953040068e41ebf070a47a818ac001eba1e71828fa079c828320bc07c981bb2078d819f9281a6e069b01be20a0e81d82901bae062ec1a26341ee0060ec1bb00a1a01bb8066d81ee8209069883ae5d601068f819740689819a672807fcc18b3226a64dc3b046901fecb9eda6a041b3e071e51de5f68ca81002dc1f2106eb41e31067d05069a41ee3063a4807aec1bb3079b4282f1a507efc1f370a6b32c30b0488000b507bfc1e6b0a0ac1a65975dc3b041bba068b8283206e9800b307bf41ba9078b419e0067c0407adc1baf33e079a4282907dac193a1f7069cc1feb07fdeeb718e81067aa62e8ca81067a8282f06e8c033b06ee01e660a0982c01efa067e5ad01a2c07ab86ec19a90a3895381ffa101ff407fd81cb86f306addff82bc18fd06fb81ba4069d4283c066c48886f03078a8d066d01e220dca32804058ce5988ec43f019fd07881bb00068a41eab1b806698b07fdc29623d50ad07bdc1e3d06d9c1eb916012e07b00ca437047a41bb006ea01bb2064d41fa80a0b018f406eb01975187b86f05086e01a2f066ac1a3206fa81a26))) (cond (Nat.blt j 40) (cond (Nat.blt j 38) 0x4c06de85983e41a76069c4010840c10a6b82841ea906ecc1bf707bdc89019e60ed066e81a2122306fd41a3d0729c1cab07fd45e42bd4b81bbd0658458419fb003dc1a74281a6f0a00f807d8820ec068805d81a3c003dc1f6106fb41a34069841ef522207fdc906ddc58c5e01f290f60a6b01ead0a1bc1f2307bec282f06fcc18e40609c8236069a428e5f72928106e97290842411079c18ed0c6d01ffd06fed0870c2c10a1c86f01be60050f307cf41ba2c642109041ef01fd0f11e707aa0286806a881bf80a1c01be4606f018f1064f1906ddda4b007c9a5f690a81001a6c081a6707bd01bec26350282807bb87ec2922069a41a641b6069d018e8327001ea50a19c1ea30a4841801ef31bd06fad33943060a09c28232390a08403f28d4106ea81a3f069801a610699c1a630074214041a71067b401d504c1005421004007bd9b07bb81be61c1fa2063f03a81f34061a41bbe0a2981c81ea00a1881f2c0a3f02924069981b2c066e01aaa0668ea5950a41165d30cac1066825d298ac106ce41a3a07d9c1cf2e98864107406fb01ff20a1901d94f819a4004283941f2f581ee9061901bb90a2841e79068d8d9028e006e84d941f690c8cc00c90e407cb9507ba0186306ee028700a280dbc1bec079e8283a068b5ba01ee21ef079e01ef00a3d818320e3067948d81a353633e71f00699c28bf (cond (Nat.blt j 39) 0x4b138065b87ec1aa7673069b432ab06a88192b1c192a201c310a184283124197d06fb001282a707ce01c30004cc1f3f068a99c4580aa47f40318c44107eb803bc13107dec1c2706322e069b81a7b0a58c1aad073ac1a78069f088c8ec1c7d23d06a9c7dc1aa3081be01fb381fad0029623bb13007de81c2606222d06ab01a77071f01aa6069e81a7b23c1f606a884cdfcc1f3c07df85070d828ae070881a69069f52f01a6806dbd09d84281061e8031840c1061dc283a973dc1b041be4065d4183d0a0a41c290103b712c07dd81c22788a41a76069dc02150901065901aa7069c81c7706a848dc1a38070cc1ee10a2841a740a28c1f375b21c1a304af0c28a97f6069e69f719281069e4186507cc8a801ab366a004a41f7306ffc1a737ec3b46c8981ebf07cd41bfb7750fb9748041a75061cc03eea50106d981870fba631904007aec287b5ac3b012507dbc1bfb5c8881aa1069b01c71069ec1a6f069c04a08c41a621f77657e8070b41a6e642c31b07f190824107dfc1be306ace95370ec1069c4186b0eba758041a6f061b3aebf1ac1b9eda5a043fae620100f0fd07d9c1bf307acc287507bec8a01ffd06df42068fc1a6a079dc1bef068e8287b0708c6f01a371ef300381eb20a1c81efa22707ab81eb00fb14eac1bb807c9168c307c801bf8063901a610ba6428041a7b0030fa07d901ffa 0x1066c8027016706fec183a066b01c2a461464062fc0081ebd0eb075464401c3f07ced5d9a881ef306ff41c6107d849b81f67068c01fab0719c19ec16307eb4293e070d419c1fa5064e41aab066dc1ab0065e8197c06890197b001983a81f6026d48e2782c1c3ea64ca3b04706ef030a1a41fbd130972c31b041db27f900fa84fc1fa9070d41c48f0c07d841ef50a2dc1f3d26a3c7f81c650a2f41ef3201c3b0649c4881f79064d04844141bba062b4b064d819a5061bc18be070cc28eb06307dac49c3ee16d90a817f7065dc1bad2b45b60e875280419a7070b4193c001c28122120004070dc1f392662c18a91c193206684186ba64c43b041f6c064b81b0192f3e513a07e901c302371c1ef00a2c87e41c600a2e01c2c06a91e07d98297857e6782b0065cd9a419aea42c31b04193807ed403e313807e881c2e06a2352a0141f3a06bf41eee0a2c01f36263207dc1c3e0a2d81c2a06a89c0e007ba01bf2070d81fa007cf01a25069981aaa6760819f906f9c19ae065bc19ac065c01971004dc1fa13e207bb428af07cd498871f6070f428b5070a41a70070b41a48d09fc407ce41afc0bf07cec1a6506aa41a6f07dfd4cc28330c1f6323f06a9001d0c4c106dd4197c065f803e013507dfc1c2b067232081eeb0a2b41f33260147d01c3b0a2cc1c27069b81a7f641f6107ddc1fa30a59c1969)) (cond (Nat.blt j 41) 0x100c07fc002c1ffb00a0a2b002c1f6100b07d88030292500b0a4980341f6300e081fe000f2b1010341f6e00f072d40381ce200d0738c0301ce400b07dc40281f7200907fb4020287e0072b70062b90050a7ac0101828004000004f04009cd0007ed01f2607606ed11070b8c06884207788182b0029a31402a5c8c107c90f070b01f6e27b2819380a5ac1efc17007ee81ee2063bc1c640a3f1a901abb27c0a4e89857802d01eea0a20f83fb06bb01a6907df0182b237fca721904192d081ab106eb81934076b41b210e2062b028213ea062b41b34001f22341c2a07db09e48064d81d282780f607de85b41a2f064cc193506e88007c84c070a41f6b2781c19350749c9dc5b41fb70a5a01c3f07b9c1c43d41ae918306ae801d0808106ab45ac59c19312e000a0a5985ac1fb507bfc1c27156ec1ae757f07bdc1ebd063a81c3f0a4d48f262994a8106e070f028f65290668ff19486417b53f407b8c365c820156c07d989cc193067c06acc9d018e80ac6fc0a794296507a0f0069841f7407ed81ba7064b41afa062c41ffa062ccefc186606cb53891bc18a63ba064981b2900fc8607b85bec59c1fb10a5881c390790ef07bdc1c21071941f73071ac1c631b5468067c0286307ebc1f6b07cfd456357a00d9752044066f01cf42700689c1aa806e9658f286c1081ab07b47a90a3d41c290719c1d6f (cond (Nat.blt j 42) 0x197c532a043072841be0071fc1f600a5a0297c077a018aa3ec0ba721804007a06e07406d0720a90ac0dc63180418a507aec2aa6071d040a5e42ea1d201062841fea84a932a04de800600a5075742a01f81cc1c41c01b81a81a4191f6c1c2c070ac1c2a0aa8eebb2628107fad30eba7480429ac070c4007606606f07206b06e0a506d067781ec1c01c75101c360aa80907acc23c1c6e066b41c28070a41fe7070e920a6ad1001d41a1d06606d07f0a1071d01c35071dc1bb6071d41c3b0a5c81c28061f02a58c601013065781cc1c418df07d06e07a541a82881c01801901ac1c72060c419ea07ef01cac00a9742043b69d2010a97418043b69920107bc01c23325cb146c107aac606fb818712e92f307ec41be206f8e9f658e8123084d963a041bf607abcc8029690a59c2ea18e01061a02a372f2061da93718e817ef061a81a3b061a01866001981c41a5c06207806e063209f41f3606ea81c3184a972a0692e5ca81065f8297c07ee2eb7262810ba872804006106c0a9b001d08441081dec2777f007cc0187d013699481bf6071ac1ea50a9e01c3a06e8c01105a99314ec100251006fd400cba803819c1fa2010075d4041f06fac03dc06fa40381dee00e70032548c100c07884031906e9c02c1e6b00b5c1c2c00b072bc02d6070a00281caf00a6c182600a741f7900e07eb80341fbb 0x400c21cd460003078ec00d60740053829b90040bd066721950b040083941fae002301c2d002553181bc008a0a90033039a9f718e81002441dc0082e028230020f4076c0014c06a0050a961d254ca810030ad5818f20040ba0e507b0042418ec0034818630020a7800083ac30639c00a33c2c82e02aa5063941c3607bf81e64003a4390e0ab0b11029b7063b0282d07ff41c35079941c6e0620020ae079c0008d8000e62c2c01e438423710a6f018e906ff81c740a8c4186c001ec3803883941e02ac2bc29c2b41f82b82f92062f018bd063841c711cd8402a1d08106391d2a58e81067c403258d410719c1ef2071a1d2a4ca8187a932a0418bd06e9c18bf062d418eb001e42b41c829429c2a01c6b07a941dbf34e642c50b0418b20a8e03941afe0ba7208041f6f0a5dcfec1df700307907cc80102981c7e0030a55e10020a4072940202002801f41a81b42dc2d02c82941f81fc1cad974c51b065d314ac136d33132e076d41db900a7644041fe8062dcc8418ac062c01b202af06bd21ea592811d9314ca8107d90296c0a8b0fc01dec001d01a82881dc1d41e82c41feb072ec2a7e441ca14900a76318041c61302a5c8601))))))

theorem ok : empty (outer blk 43 700 44 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_case4Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1.H4]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 43 700 44 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1933 : CC8.value h 1933 = h 7 8 13 := CC8.value_turn h 7 8 13
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2509 : CC8.value h 2509 = h 9 12 13 := CC8.value_turn h 9 12 13
    have v2765 : CC8.value h 2765 = h 10 12 13 := CC8.value_turn h 10 12 13
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · revert h678
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1656]
      cases h 6 7 8 <;> decide
    · revert h789
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1929]
      cases h 7 8 9 <;> decide
    · revert hl
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1383, v2202]
      cases h 5 6 7 <;> cases h 8 9 10 <;> decide
    · revert hl
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1383, v2202]
      cases h 5 6 7 <;> cases h 8 9 10 <;> decide
    · revert hr
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110, v2202]
      cases h 4 5 6 <;> cases h 8 9 10 <;> decide
    · revert hr
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110, v2202]
      cases h 4 5 6 <;> cases h 8 9 10 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475, v1383]
      cases h 9 10 11 <;> cases h 5 6 7 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475, v1383]
      cases h 9 10 11 <;> cases h 5 6 7 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021]
      cases h 11 12 13 <;> cases h 11 13 14 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 12 13 <;> cases h 11 13 14 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291, v2765]
      cases h 1 2 3 <;> cases h 10 12 13 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3567, v2509]
      cases h 13 14 15 <;> cases h 9 12 13 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3567]
      cases h 13 14 15 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1933]
      cases h 7 8 13 <;> decide
  · intro a b c d e ab bc cd de hx
    exact hc (Or.inl ⟨a, b, c, d, e, ab, bc, cd, de, hx.1, hx.2.1, hx.2.2⟩)
  · intro a b c d e f ab bc cd de ef hx
    exact hc (Or.inr (Or.inl ⟨a, b, c, d, e, f, ab, bc, cd, de, ef, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2⟩))
  · intro a b x y u v ax xy yb au uv vb hx
    exact hc (Or.inr (Or.inr (Or.inl
      ⟨a, b, x, y, u, v, ax, xy, yb, au, uv, vb, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2⟩)))
  · intro a b x u v w ax xb au uv vw wb hx
    exact hc (Or.inr (Or.inr (Or.inr
      ⟨a, b, x, u, v, w, ax, xb, au, uv, vw, wb, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2⟩)))

end OMACombCase4


theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H4 :=
  OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1.main OMACombCase1.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_case1Proof OMACombCase2.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_case2Proof OMACombCase3.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_case3Proof OMACombCase4.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_case4Proof
