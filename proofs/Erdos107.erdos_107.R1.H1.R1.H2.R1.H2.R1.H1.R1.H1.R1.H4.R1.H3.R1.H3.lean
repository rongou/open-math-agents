import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-! Split the case by a decision list of fixed values: part i assumes that the first i - 1 listed
conditions fail and the i-th holds; the last part assumes that all of them fail. -/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1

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
  ∀ h : C, packet h → h 6 7 8 = false → h 7 8 9 = false →
  h 5 6 7 = true → h 8 9 10 = true →
  ¬ (h 12 13 14 = true ∧ h 10 11 12 = true) →
  ¬ (h 12 13 14 = true) →
  ¬ (h 6 9 11 = true) →
  ¬ (h 9 11 12 = true ∧ h 2 3 4 = true) →
  ¬ (h 9 11 12 = true) →
  h 11 13 14 = true →
  ¬ (h 1 2 3 = true ∧ h 13 14 15 = true) →
  ¬ (h 1 2 3 = true) →
  h 9 10 11 = true →
  h 7 8 11 = true ∧ h 3 4 5 = true →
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
  ∀ h : C, packet h → h 6 7 8 = false → h 7 8 9 = false →
  h 5 6 7 = true → h 8 9 10 = true →
  ¬ (h 12 13 14 = true ∧ h 10 11 12 = true) →
  ¬ (h 12 13 14 = true) →
  ¬ (h 6 9 11 = true) →
  ¬ (h 9 11 12 = true ∧ h 2 3 4 = true) →
  ¬ (h 9 11 12 = true) →
  h 11 13 14 = true →
  ¬ (h 1 2 3 = true ∧ h 13 14 15 = true) →
  ¬ (h 1 2 3 = true) →
  h 9 10 11 = true →
  ¬ (h 7 8 11 = true ∧ h 3 4 5 = true) →
  h 7 8 11 = true →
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
  ∀ h : C, packet h → h 6 7 8 = false → h 7 8 9 = false →
  h 5 6 7 = true → h 8 9 10 = true →
  ¬ (h 12 13 14 = true ∧ h 10 11 12 = true) →
  ¬ (h 12 13 14 = true) →
  ¬ (h 6 9 11 = true) →
  ¬ (h 9 11 12 = true ∧ h 2 3 4 = true) →
  ¬ (h 9 11 12 = true) →
  h 11 13 14 = true →
  ¬ (h 1 2 3 = true ∧ h 13 14 15 = true) →
  ¬ (h 1 2 3 = true) →
  h 9 10 11 = true →
  ¬ (h 7 8 11 = true ∧ h 3 4 5 = true) →
  ¬ (h 7 8 11 = true) →
  h 8 11 13 = true →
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
  ∀ h : C, packet h → h 6 7 8 = false → h 7 8 9 = false →
  h 5 6 7 = true → h 8 9 10 = true →
  ¬ (h 12 13 14 = true ∧ h 10 11 12 = true) →
  ¬ (h 12 13 14 = true) →
  ¬ (h 6 9 11 = true) →
  ¬ (h 9 11 12 = true ∧ h 2 3 4 = true) →
  ¬ (h 9 11 12 = true) →
  h 11 13 14 = true →
  ¬ (h 1 2 3 = true ∧ h 13 14 15 = true) →
  ¬ (h 1 2 3 = true) →
  h 9 10 11 = true →
  ¬ (h 7 8 11 = true ∧ h 3 4 5 = true) →
  ¬ (h 7 8 11 = true) →
  ¬ (h 8 11 13 = true) →
  cupCap6 h

theorem main :
    H1 → H2 → H3 → H4 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1.H3 := by
  intro p1 p2 p3 p4 g
  dsimp only
  intro hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 d8 d9
  by_cases c0 : g 7 8 11 = true ∧ g 3 4 5 = true
  · exact p1 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 d8 d9 c0
  by_cases c1 : g 7 8 11 = true
  · exact p2 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 d8 d9 c0 c1
  by_cases c2 : g 8 11 13 = true
  · exact p3 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 d8 d9 c0 c1 c2
  exact p4 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 d8 d9 c0 c1 c2

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1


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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,false)],[(3038,true)],[(291,false),(3567,false)],[(291,false)],[(2475,true)],[(1931,true)],[(837,true)]]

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
  (cond (Nat.blt j 14) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x403b72c01002c803b72941002c003b725c1002b803b72541002b003b724c1002a803b720c101400fb98404048036e610100800da98204018032a608100400ca980040000003f0429402ea61010090a300ba97604006e00c987504006c00c987304006a0fe00b98730400680fc00b98710402403b2594100700dc96504007c00db9610400d100258007806c00cb9630401c036a594100500ca9650400cd00248007006900ba9620401c036e194100500db863040340326184100b06800b98610402402a6184100900c97610401c18802e5d84100500a976104007b100261d941001e4000007c100987630404802ea5501002c402e1d581002bc02e1d501002b402e1d48100000017c100edc45040000008f04032e50c100400ba94604000000cf0402ea51010028002e1d101001f802e1d0810000001bc100b964504070021d90c1001dc02e1cd01001d402e1cc810018801d94c8101d00b54340406c02950c8101900954300405c02150d0101500854320404c01d50c81011007543004006300b872404006100b8722040000000f04021d88c100b0076522040180150c981004005432404000000ef040150c8810000000bc100765120404c018c854101100632130403c014c854100d00532110402c010c854100900432130401c010c844100000037c100b870204000000bf0400c840c1 (cond (Nat.blt j 2) 0x1009d43ae1d601005b42ea1d601004d43fb6d201005a87b82ea61201007b02ea5d201005987a82ea60e01004b43b6dce01004a0372dce01007902ea5ce010098c3ee1ce01004ec2ea1ce0100480372d4e01006f02ea54e01008ec2e1d4e01006e02ea50e01004c42ea10e01004e82e5d0e01008cc2e1d0e01007f432950e01007ec2e550e01007e42e150e01007dc31d50e01007d42dd50e01007cc7d81d950e01004806902ea60a010039c3b6dca01006802ea5ca01003e42ea1ca01003843b6d4a01002f0372d4a01005e02ea54a01003c42ea14a01003e82e5d4a01007cc2e1d4a01005c02ea50a01003a42ea10a01003c82e5d0a01007ac2e1d0a01005a02ea4ca01003902e9cca01003a82e5cca010078c2e1cca01006c01d94ca01006ac3150ca01006a42d50ca010069c2550ca01006942150ca010068c1d50ca01004d02ea5c601002b42ea1c601001d43b6d4601004b82ea546010029c2ea14601006ac2e1d4601006a42e1d06010069c2e1cc601005c42d50c601005bc1d50c601004802ea48601002902e5c8601005f42e1c860101c0dcb7080400730ba87080406c3b6d4201005d42e1d4201001b42ea0c201005c42e1cc201004ec2150c201004e41d50c201005ac2e1c8201004d4150c82010059c2e1c4201004c4150c4201002e803fb7141002100102dc03b72d4100000027c1 0x100eb3b10c864100eab710c864100ea3a90c864100e9b250c864100e92a50c864100e884c6610c864100e829d0c864100dfa5d0c864100df3d90c864100deb990c864100de3590c864100ddb190c864100dd2990c864100b9bfb72824100b93fb71824100b8bb7298241002fffb658241009dbfb258241009d0af3b7258241009ebb6a5824100ab32a5d824100adbb729024100ad3b719024100b84ad72e59024100ac3fb70c24100abbb728c24100ab3b718c24100ae4ab72e58c24100aa3b710c24100aa72e50c241002ff6610c241009de61d0c24100a83b710824100a872e508241009f3fb704241009ebb7284241009e3b718424100a941db6e58424100a8c9df2e58424100af899e61d84241009c3b7104241009c72e504241003bf99504241003b719504241003ae995042410099bb70c42410099f2e4c424100bbbf8c8424100bb324c8424100ba81f660c8424100ba25cc8424100b9bd8c8424100b9398c8424100b8b18c8424100b8298c8424100af994c8424100af190c84241006c83faa6201006c03f6a6201006b83b6a6201006b03b2a6201006a8372a6201005c43fb6de010031b600417c0031e20021e300a9c5ac3b6e1e0100a94598372e1e010059c3fb6d601005843fb2d601005e87f82ea61601005843b6dd601004f0372dd601007e02ea5d601009dc3ee1d601)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x100fcbb6a58e4100fc3b2a58e410108b2a5d8e41011e32a1d8e41011d8fff261d8e41010a3fb710e410109bb7290e4101093b7250e410108bb7190e41010bd08f2e590e41011a8fce61d90e4100ed0ff3b7258a4100febb7290a410109cfef2e590a4100fdbfb72864100fd3fb71864100fcbb7298641007bffb65864100e9bfb25864100e90fb3b725864100eabb6a5864100ea3f2a5864100e9bb2a5864100ee3b25d864100edbaa5d864100ed32a5d8641010ab6a1d8641010a32a1d864101098ebf261d864100ee3fb71064100edbb729064100ed3b725064100ecbb719064100efcecf2e59064100dbb2a590641008bff1950641008b7a9950641008af2995064100e9bfb70c64100e93b728c64100e8bb718c64100ebce8f2e58c64100dfbb710c64100eacdff2e58864100df72e548641005f72e1486410068766148641005ff2614864100dcbb710864100d9661d08641005e661508641007bf19508641007b69950864100fd3fb0c864100fc8d9bb70c864100fc3b24c864100fbb2a4c864100fb05972e0c864100faba9cc864100fa325cc864100f98cbe61cc864100f93f98c864100f8bf58c864100f83b58c864100efbb18c864100ef3e98c864100eeb298c864100ee0bb2a58c864100edb6d4c864100ed3254c864100ec84c6614c864100ec3f90c864100ebbb50c8641 0x1017c0c9d50681017b8c9d88681017b0c9d48681017a94c9906c1017a10c9906c1017990c9886c101790c99086810168a1db282c101780c87182c1013caa5b0c2c1014fd4cee5b042c100ce6617042c1016e0c86982c100eb5952842c100d8e10e582c1016c8c86582c1013e61e59028100d860e59028100cae16508281013ce1e4c8281013c61e58428100c9616584281013b61e54428101688c85d82c101680c85d02c1015f8c85902c100dcd509842c1015e8c85842c1015e0c85502c1014fc8550c281013a3fb729a41011f939bfb725a4101293fb6a5a410128938bb72a5a41011d9383fb721a41011f12fbb72a1a41011cd2f3fb71da41011e7fb69da41011dd2e3b729da41012abfb25da41012a12d3b725da410129bfaa5da4101293f6a5da410128bb6a5da4101283f2a5da41011fbb2a5da41013d12a3b721da41013cbb6a1da4101293fb7292410128bfb71924101283b7299241009f7fb659241010d11f3b7259241010ebb6a59241010e3b2a59241011abb25d9241011a32a5d9241012fb6a1d9241012f32a1d9241012e918f261d9241011b3b7295241011abb7255241011a3b7215241010ef661d5241010e7261d524100b9518bb719524100b8d1bd18f2e59524100b8509898f2e195241010f3fb728e41010ebfb718e41010e3b7298e41008d7fb658e4100fb10d3b7258e41) (cond (Nat.blt j 6) 0x528e16590e8101bad9ae1e550e8101ba5d6150e8101a859d6e5b10ac10199661f0cac1019f59c6e5b0cac1011c6e170cac1011d66170cac1019de5ae14a81018ee1d658ac1018e61d258ac1011b615258ac1018d61d650ac1018ce1d64cac1007f58c61e594a81007edce594a810118e16590a81011d60e590a81011ce0e550a810189e1e58ca81010ee1658ca810188e1e54ca81018861e50ca81010d61650ca81018dd0a2e5b706c101ac98cb706c1018cd89ee5b286c1019ba1db286c101ab10cb186c1018b5886e5b106c1016f2a5b106c101a998cb106c10189d7eee5b0c6c1018965ad506810188e5ad4c681019fa0ca986c1019f1cca986c1019e90ca986c1019e18ca906c1019d94ca906c1018d21da8c6c1016ee1d6586c1016e61d2586c100fb6152586c1016d61ce586c100fe610e586c1016c61ca586c100f9614a586c100fce10a586c101988fd60ca586c101981cca586c1018f94ca586c1018f10ca586c10168e1d6506c1016861ce506c100ed614a506c1018d0f9e0ca506c1018c9cca506c1015e61d64c6c100eb614a4c6c1005855d61e594681004fd08e0a594681004f5ca59468100ffe0a58c68100ff60a50c681015ae1e58868100dfe165886810159e1e54868100dee16508681017e94c9d86c1017e10c9d86c1017d94c9d06c1017817d0c9d94681017c8c9d90681 0x407a0c97ea6b04077ea97dc6b0407f4a87dc6b0407f277b987dc6b040772b7dca6a0407a2dc7ea5b0407a0dcae65b0405a1b8dc95a04057fb8da95a04057db8dc65a04057bb8da65a04076b987c65b040579b8ca95a040577b8ca65a040770edcf64b04076edcae64b04076cdc9e64b04076adc7e64b040768dc5e64b04073b987dc4b040773564b96dc4b040722a96dc4b040728563b86dc4b04072cb76dc4b04053fb85dc4b04076953ab96da4b04053bb85d94b040539b85d64b04053f985d64b04056d98dc94a040533b8da94a040531b8dc64a04052fb8da64a04073972db96ca4b0406f6b76ca4b0406fb987c64b040529b85c64b04052d985c64b04072885ba94a0407a772d96b874a0406f1875964b040729b96fe3b0406f8edcf63b0406f6dcae63b0406f4dc9e63b0406f2dc7e63b0406ff4f0b96dc3b0404eeb94dc3b0404ecb94d63b0406bf987d43b0404ebb8da43a0406f56e9b96ca3b0406b9987c63b0404ed985c63b0406e3b94c63b0406b3987c43b0406eb6bfb96c43b04067aa96c43b0406a6b76c43b0404bbb85c43b0404bf985c43b0406b5b94c43b0404b5b8ca53a0404b3b8ca43a0404b1b8c943a0406ff87c543a0407316b796b873a0406fb6b596b543a0406f0876a43b040677875963b040675874963b040673875943b04023d671879653a04066f879643a040))) (cond (Nat.blt j 10) (cond (Nat.blt j 8) 0x43250ca012640074322052e4484b0b8521805cc8b8149cc428123990c4241010d51949ea9430907aa50c641199dfaa5d0e41527430a0549d0c6810b85208048cd8ac61c8240a94e63b050f50b51d5d658ca81752961b0589c150842010b5210807aa508641b5c942a0407a366000dcb520483bf19cac4f59ac207d00572446e3aa67c2a46fe66842676c6ee66e456b122cdd9d650ca81b5ca94a07b6a50e4100ee91a8e999e0a81be86e8a91599a936a7992c101e803fb6a2010fdca58043f729e010fdca8804d0fdc98805ef9184fe4ec4de4032a5c4167063c2786f26ee1b61b23e200ca951069f254e81060809e02e94ca0111cf58fdd658c281a87c63b055ec03aa3f256a12a1a46f80753208050ca582c1536a5c943a042dc0103f7192010796ab6696371b11633bd4bb6f300dc435054d82f869803b14653bd0a97f966d67b2b10fd0b8532804037191413fb1690764308055d007fadcec98a04077c7f8dcea98a0407637eb98edb7a0407acec9fe6b0407aadc9fe6b0407a8ec9fd6b0405eded9fc6b0405eeed8fc6b0407b2eb8fc6b040060d361ff1ac101f9bb73e9ac101df3b27e9ac101793b63e9ac101ea2e3fb5a8101e9ae3fb1a8101e92e3f71a8101e8ae3fa9a8101de36a7b1ac101eab65fb1ac101db1ed3727a9ac101da1ecb723a9ac101d9dec371fa9ac101e8b65fa9ac1 (cond (Nat.blt j 9) 0x12affea6109056f1f99dd01f003990d416e3074d95e64b042dc84201952a61b06df654a81011c89d074ba2640c032151c13400fec8580437214a01c87e63b04ae56c404fc332060a01a8ce17e88f05f00062e82b9aec1950a418670bb4fb46b4333310750641336b90ef00fea65043f7212010fdc858043f721e01609a7fa990e410818220643325f42361760018724652674bf3ff87ca93a052b0987ca94a048fe1f2992815fc3c37fa7f81e21ba77407a07c2ae85c932a056947a40460262943a60b07f990c24187c943a045b404ec2f84244a442006385ee1dd8021d0d8100743110418f67fa85ca64a061729d28185c974a057c5d0a982c1749631a064ca982c10b8420807f98c424184c932a046e40061fcbd97062f9dc8e2f836684c973a040325cc810fdc738043062c9bfc2e10ca0133c00b8c0321d041304f3f990424101fb418776ae06b67800fdca404f9418230774b72ed3909cf859fc0372dc816a806a3ccd9be0af8c009875104695c86df2a56810c18b27660b83208044008a0892a57992c15af00ba0c9d042813376bf62fa97e65b040075210804ce19a1cf87f80061a818fa4ab2e76e770025d84c132a6ea3fa061c1cb1b90ca01e47f96a199aa5f992c11296a56d76407bd0619cfe0025d90c13bf6c18e476573f0764328045dad725d281b5da94a04186a72620025d0cc1 0x17b11ad060c4197d0f63b53b73ff0ed7af0dc973805f81ef8e983c04764a97c64b053d7b1904241422012a418e70fec988046e93c325f992c13ff6770e13832990e01dcafe6b040062ac193507c76812a77a00dcb4205a955d53952b46b45bc025d80c10eb3aa0ee4819720609838802e0c88100b832404ea91a0fe02e0842017a1b4c973a04f00b4326040372a5010b421080483ed3a97af7ad7a93750bf0b5ea64109047b03905803721ce01c87e64b041e43fb20a0167382c941a06506982c101ff801d0c8010e1742961b040061e01a44f51ed2cd3ed58c18e07350f72b92b54e531c84872900ca97304032a54c173d77937b065f047ff7f92314018617e37631260f70ee0ec6a15f5064cc49c2e90ca010feca88053014f8de98f1de86f8032a50c10018714ac06272e0f0724061d803f729414650c3d02c42aadf6a568122a7a600186e4a90ed7f77f10b22290f04757bb0f17350ef00186d2ae784c92a14e1c8028dca83b003fb290100feda40434602c4a91c3faa5524173176d0a236f7a1065c0895edc2ac3ac381fb43b00062c5290a993f93b1991be80372a5814750ec72f7f17ef7eb2231fbb5dca4a05ed1cd1d4a582c10beeca8739042e9790372a160185a432a0729398ec100186147c27e1645ca893913f14b0186a0774362c3721c2010dc8728043721d6013f93392e31f9)) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x41d4c420100dd002994d4187ca63a06df2996810f90b7532804da802029870696f51353753716fd723c95e64b06df725681061a4bb5ffc3d5912c0bfeca6109072a7992c13f97e187ca43a049e006e53d177106d43501bb84b81a653262be6666fa2a036a0019617bd07ec97ea4b0725f90ec16e56bd97ca43a0772bf92c1001927065f4f81da97584f586c83263221dee17b034cd918b8ad09e98a1db9e51ca5042813ab063ec06e61da881d8c8201349b7ca63a06df2992813ed6f162333f2af01d9025f21c2b806e10087431059f01a376386b627200ec94504ceedf7252812402dd0d011403b473e6782f8a87c43b0418e1060ecdfc218533776126d002dcc82014b1b7dc93a059a80432610b04c99042813315fd001969068b41a4391ec019bc0638818707f27f01ec06000a96130402a585417343a454192f0dc972805e0dc9748043725d6010fec9780403726101009732104ff0da1ac01b18f802a504417f7b5dc93a04eb019ffec652190465b9075a87c94b0578aa1f196c11d27eb753942b042d4c82010019fd7740bc5a87205e46a20bd2700dc943805ce590a81ec942190590a842c1739420a04009fa10a16e96c0f018ddedc19f61818f176d38d5a11e74fdec97419043e01d90420197ca64a043c9783a99086413390064fa5aeec642190509cc9d842815be0ee33600193e 0x12a172dec643190419a2ec631090549d8c6811f13f242c6f636c007a80190c8815ea063910a10b8dab2a50c6417f3065f400668419f743443a4600b10b0060f83dd206492d7725281064a41977060cc6d87fc183100ca94205991ef2d7299281242bc2c431e432d2f767f62f7e50b500a9433041e10a01972018cd90e842c100a643504cd58ca842c10659018e6759430a047c3b250c64133e065c9fa00060dd0d5ee418ff065b4a856dd9a7b25d524197ca63a046e86ac18bfea6320907a990c6410688d49d84281065b0799f88fe0ce0006194398584182373107e481c8187b0640e2081a81c01940060883941f418c3841891d8a52a064d81d83f0409cf8eb0bf16b99c01820014a41935475061d5cbc1c018793af2867370e170285d759610a0418a4064e0ca00067d9ffc3881e81802f9f4731d49c19330730f91ae00761020419640a012c061ca1f2906810e1e990e8173268ac9fe800763a373700a641304e913816988001d1a0b806a802f029429c186d7f964d84e85300a964105da99b0bc8ae0019040014bd7ab00ca4130445a20f006a0629018303e83ec3783ba528a95c43b04e1a2062a51952c41b0400658018357f30b606e502c9333b075721062061acdec0261cc411301757f0515d9d801c01c8742a1b73e4062b0192212137487ca65a05ca58c681653a41b058c6902c1) (cond (Nat.blt j 13) 0x11e60ebb5d874a061f24ca817f6438067907f485d0c281001ab706ae86ac9e49e831311231a70b743280419734350019fd0668019f45ee3e0062e89f2d7650a811a2b5c932a041f81978329610a06a1f58ec1fec6109049fc032984c1da4e63b0650a986c1b5da42a049da90b186c15e81ad0019f24f9061e44c49b578c02d4c901062bad7250e8126f03fb250e41ec9f64b051e9ed0046b067a418ab16207d062a46f41af606bd01975065bd1e42590ca01008532404e941ac18b32e3211c5dbcf84efc4f325398ec1c94ea3b041c818677670678c9884a419370b9420806a5318ec1061dc4ec1a7a990824154b8bfa8c4241001a39062b019f2062c01978069d019e0062804e41d0196606406bac18a245fc1be8fc8ed0ea8e8002990c41006431305a066f04cc3d818321a438a16e668061c9781981fa99cad729d281063642a30b043290820138029d09c1237721a30b04183138197d402e14420100974210545d082810019b50693e7444a8dfdca4187512e064ed906b82a170cac1662065a83019b4d8c7f199d7f4186716363d001a2b37c7263fe4f83a600ca31305badf8402a58cc1067e48148b509d8c681642a31b0419261aba87c64b058bc4f41861637010858c2c10608d3d72538cac10190b0c6c100c642504893b188424100192f064c58d57c4ded7eccf47b81a39063d41871 0x41aa017906582e3b252813f906e99ebc1b250669d3a41a6b067dca901dc3d52ac1931067a552ee3c19253a77fd23f18c8241dc63209058cb042c133c062b1b5203605701f90fd842804196384da63a04df3b6bf1ac1063ec006aec400c96130418af7334fb72f5418a7597cd7067a46e1cca582c17620659806655691f2066ec193da84c63b04d67406791c221371ce8121ccb182c1060e80060ddc9d8d58cb282c14f85640dc84280613298e817ea3383340ed84280613718e81001931069ac19e30e1063f41b6a18bf488c1af30649418e1629062f418e30628c500c97450419320818f0060c18b978049d88019bc02a5f18ec1060f019b85fe00192d06aa81a67066fc2f418f93fb06bbc18ff1607d1cc1b6600c984504be0f801920064a03b25ca010ec9738054f019b62ea121628063a8700ed984043b61d60187dc63a04182900c9603056e0587dc32a0419f700182aed9f63b0578dc86582c1066a019f4ca9f63b061f64ca81edfca8a043b61d201001ab64b306cf9d9c1abd064fd2841abf063bc18f1063e41931061069c81a3306095bd58b4bfcbccbbc6909b94b54a5ecdeb5ead5d40214c98146a0b21f075a066b819ac4b837ad94e63b04c5bb5eb0629c19a10669fb27d8ec100ca933043724ca012221a55f800dc850041a2b1b60638c3fb61601da9e63b04b8f61f98ec126b)))) (cond (Nat.blt j 21) (cond (Nat.blt j 17) (cond (Nat.blt j 15) 0x1122064f8cbc1a3e0e4001b3c56d0bb7c1af106fe0182106ddc19f953b0fb06bec1977065d45a0037260813a26e42a8501a6857294ca73a04994ca63a05acbb2bf9ac17a7062dc197f3818611f15a92bf4a30b95bf068fc0321ccc14a6b5dc74a04466b87ca32a05d328ca8106a841a330bf4f500cdcce03a4388056906acc3c403fb294153a16300a6323041861064f7fb284241fea320904cc95ae50b286c1642ca1b056cccc44065cc3fb662010bad94ea3b04006aa81b8e90b8d0f00065b41ab22750c032e15c13303c196e4f07726a006281598aad7f019be001b3a273066d54bc32f25b15ad5f95fb0a6066f53bc1879061fc19373f92aa32b7750e0579b5ca43a04006c91ab46f418f1561773063ac2060fd3b451ba001b3e0678019b22c2e14c2012b02af061bc7b819b9537420a053f800853208047993a01b78061e04b00065e41ab306ce419bb06cec196b065cc1975066b41bba7e306e2d51ac3650096430053061a16b8186600b84320418e953900b7436046c46b8182210193685ca94a05d9437214e010658018341241e006dc8006bc01aad0618c19aba8dc94a043b250a010094321043b250e015a500c964705db1fc88066a819a80ee87dc94a05e0ed8738043b25d60100eda8405d4e58ac17651b506bb5da93a04193400183b5e1065a5db4006599b33206ca01938 (cond (Nat.blt j 16) 0x101ff5edc1bc5d41aa90019ba066d85d003190d414f706a9ce8018003250941064aa487182c16b906bd6a770ca81001ba200c9633053e9ec0193a0629018646d5f06a46a9d65886813ac621c30b04006e9875bd7e316606acc1be10698c19f9067f41a35069f41ae506bed6bcd5b700a963504193c061993d85bc18a006caa5d70cac1065fdf0676633b57b3376a94c32b05d650868117f58e9ea4b0c6c148006eec1a3d067cc19f7068bc1af55a900643210418b40fe06406cd02882d0e063981a360689019f0068c0a063d818f0ca9f64b042067945001b75067d05e11b83e83c61f7192817e90bb5bd62987dc43a041aa2001b76070d8183f5791395a33fb0629db37eed6421907299086414a506e356bc2b41a2fa87d64b04ea0e946067a02a9d6590e810c8b01963197f402d5090137a008edd64c82810a7061c800a70689dfcc9ad99418e913353b002981a2606580193e6645f813237653ab5da92a0418e7b5dc64a049a0193806782a4b186c1759210a0403700709818b3069e6d7699281244c2a5358ec100a9435045c80318c8c1065fc1aed06184018c40c1ca9310907653b0ec1eda61090588d2001a7006b901a3c335942c61b0423730f43fb7e5069a4192b23801ee1bd0fa819b20f417f001963065ac19690ad0e0066c54a65d718ec1065c2a3725e81069ad5d4dbc03250d41 0x4019040c1075410804f062dc1aab62d06194aa41ab10d6dd6e41c650718c02e14c011b0069c01a7a268064a01a7c141a2a060f819b61fc2bb001ab306fb97dcd0719c1b3306bed6a41cb406f5ad0064213054c81c72062c81aae06a917a0ed818b8062e99d018b6062d0a9819ba061898a98e01aaa06aa0ab018e00754208046068a499435b35b52f71ad064941a79ca95419041a26060e819b236f2b700196306584a82572992812b0060e01922068901a76a95c64b04006efd88019b4126060e01834066b04e990b042c10dc6438061771928127a1caac18ff001aa806eec026148411d7ac6527071941b2906bd41aa3069e41ca8064062cc18f7007542604ea818ac668062a818a8066b81836069f81a7c1ec2aa85dc94a0403255141070e038c8e09d419fc2a6060c018fa1320ed853804006ed40325914174206ba479c006dc1fa04e806c5e97c41c6c06fd41a77068b41a2f068c41a6906be41b2f06fdd78dfdc3061557ac1a2b065c4187b52b7ed062d41d8c42010c19b406c9043bd1b21b906ad8ac8006ec17bc1ae5071a845e940196f5293defc18b3061cc1a2906aa97c32b05fa86dc1b223bb217630a04006ec41ae206cd81c67063a818e81c798ee41ac606723f19086410ee42b4270f1065e43fadd601067a97b97b01a81aac942dc1b06dfb6528113e468572068b81ab02e3)) (cond (Nat.blt j 19) (cond (Nat.blt j 18) 0x5699206cf81b7206c99d0f84c0325c8411b006dfc6c419b9769721c60b046c81ba80019ff00c61030650f186c10f706ef50f0030c40c1068f80370c50157f001c31073c41c7206a881bb60739c7a418a2305068899b8018840c1067e50e05b829edf7192815660b7420804fb05c00201ceb070b47940318c441063ad68c1c7536606a9c187d4e90658c9841aa5071b41ce27772019f566b5c906ed4447f698424106998587aff6a2811a207c440070a419600f15623e06b6431068e01a34068b85eb253d8ec106cb41b613039c025cc44117f06db8d001c26064f41ce406ead4771a61c10b0419ee66400d64350451ed0bfca94209044fc1a3e47a1640ed94280653698e81001c201b8061c41937069e41c61072d81afdfc9420907aff26281edfc98a041bc5d44068e14cbfb6986413ba87da63a044ec1b261686ac6a806a9108c1a2a16c001cb006fe12d4036984c106a881a7afed610905aa6dfb5928106c886a05c16f01a2606be8ffccb4022367da43dc1b04ecd4aae3b692817750019e46300b1066f01b7c942c10b047fc1aef001aba06fd57f94072e41dc1d89064a94e818ba5b406ad97c0ef818e067c062f818bc2ae06788186a06ac81ab0063a0a0caad0c80214c841064bc18f518e2c1a3126d001bf306ae01d14e01cb75fc1c18b85ee3bc062f01ab00639880064215059e419bf 0x127b192b43883ac1abf06af418ad062a41a371742b117a00a6425049f49bd08d4d929ed765d281621a30b043e9db81af2271974a32b049c80071ddba17c0197a6725fa624065801a360f7072e81bb806b9802e144810628c18b7062a418a5068bddac1ab91f11f20c6b41b7d092889dcec018b106bec07ac0f7181bea0e81f7062c01b6600032a51c1251fc371086010f468032909c187dc62a064870c2c1a21c30b041be306efc384029c84c1062a002a5c9810250b0c6c127206dac3dea530c6c106ec81b700097413049a41aed0628c006ac81aba07b06e896d01ae4072a81cac0748c8c08bda981bf0074859e1a807b84d05c81c6b0b606688036e15c106f841ab500d98530402e140811024af5eb77f069dc6901a314704e34e14bf6a56f50bb0ba202f06d50987e46a18b46a41b6b06a8cdf948c1ae9001c6b06fb030bf0719c197e06b801ca8073f573247b2201a2e942c60b051072bc19e73a0101c51b81bef38007194197c06d888b848868419644bca94dc3b0418c1a7f0641a501bc01be8073e4194e0660670b60b51b00908468c6c45fd2e86902dc1a7e1f44fe62806b901b66379015e6e3b652810b24b801eac03250cc1061f01ab8073d4371082017a300c942704867c5b607298ddc2e90820106706f9444646e9ca942190690b706c13f156f0677bb004841a68069901a3e1aa) (cond (Nat.blt j 20) 0x106b912cc1c2473268025944017b50602b8001bac0739c40635e4064c01978069d9b1266f86a60768c18367f0066b019b66e2a95c42b052c01b7377d009653004f7e837c522001cbc0605e15fb065d44a4032590c10c18a60628018fc06288196c06bf99a15f8032504c125bcc8d41b6772923677d23706fa40073841c6b74197206dc01d387e45be5f8069c1500a9643041b274e94819af35bc4182f101afb06284196b00a941305cd1ddad7298e814e3278016e8192600643200419ff06c8c1b3306ecc18a1065b4306cb65d710ac1105f93a53b000629ea5f10ec17b406ef80072e01a670609c196906d9c1d2f7bb06ebc1c2d5b5305b0594dbf2a50424106aa1d4a506c1a92c41b052e85980062dc1cb4416c460668da8c1afb06fcc1d6b06cac1c29073bd7ac18f5200219488163862400c4325041975069adba52881c37526431a0492bf062801aac2a12a621389df81aea061e08590c281061f52d41b21161164130001caf06dc81b22071a01bee075981b26073a8b063e0019508c15b55e5063bc1cfc00a9645041d714b1076421805ed5b8c187d061edaf4ae81a67b94fe3b052f0a83fb290e41516430a041aa80eca858049e36938cac185a421a040070bc1ca56ae2640b80b1074dc1bb82655ea073801be40eb5c9f419666205f626f066801c2a00ca323059ed9dc1a7f16a 0x15f606fb806ff6fb4f806a9d5f589d290ec129d281295ee40072f53cc1bb606dc01da86246fa06a90006fd41c6500a6545041a2806aa8599be01da4070e0182e06ca819e85e043c113d0c9d502814f70619e1d3286c106bd807b973976b3fa06bd40075841bee072a93f0186a061b01df5072900190c141071edbcc1d7f070ccc9d902814ee77a736065e80190814137f13f06884078192a074a41cb3601b64313cdba01ce80096546041a41f019b9063b58fc02a55041063a0f9818e4066c81ab2063f01b640694e77e07ba10de02070c0df4dd8df00060a5df5bad36b7070b53a5ffcc9d44281100101de20609c014c40c16e841946902c1070a5fec0007532204dd81c27375372652a41b04dbdc91f981da6424001cfe06f85af41da306ed41de93018750043101047781aac634062f8019500c1521640b041aa6061c032994a016ff0708d94e902c10719885d4c28100c198f01c2a06ca1af81bfe06e8001d4c8010618dfcc1b25874a60b041aee069d032994e0100800875230401d48481070f9c80186006a818d92e81c24003075ec0101be2003063c402194981001cec068060069ed88d7a490c1b270649c1933065dcbe802a508c135c89bb1e881a2e4b5670060e9bf00063b41baf073a870665e7064ac4a58105999bd8ec19e9066b41aa306795bb41c6f69af5afea570cac1))) (cond (Nat.blt j 24) (cond (Nat.blt j 22) 0x10b1076dd5ed5c81c73071ed2b5cf41ca357957a3aca643109041b62572873ca1b0400ae064881c3652700a7437047577201abd7eb06b9403aa5141067981c2c06ea94901af006afea641905cf5cfc88588c1de9071f56e90cd4e5cca842c1061b25d3286c106cec00769c2a01bae071a81dae572569455888301c3000854250401508081070801de8074c077241434e94fe241916d54d01864532610b041b3f002901daa00b8522041c3d42d5b7539001da1075b01d6d0a206ea01c64076a15b158cb53c527641a0450ca4328041bfa06e9018e4066e8e98029d84c142323a060f55b56b81bbb85ca43a0418f84e15b20018f1064958ec19f300ca74405388029d04c13aa527410a0403299101521463001d6307806fc81dba070e81df1075f95894e41bba06df818ec074882901db1067d0192867a064901866526410a05084197d067b41aed5a60053202041b344b96fe85ca63a061729ce810aa3653af732a40b041baf5350718e5ce906c100193d06ddc50096534041af2065a1b800194c0c100dc944041a7c067f0d941c6c67e670065d0d9dbf1db81822077801ca643e062001b41a41d3806706dcc1ce76f7076f41bef6c1d884201521067f1cd01d084201399ec1c6906fdd5901cf31444f83ab062bc19a506ad41b7322c3ef7a94a87e17b30c1da9070f53e418334fd06cad506982c1 (cond (Nat.blt j 23) 0x43e48077fd78d6e81ca1070ec1cbb0738d3d41861073ac28018655bb095c41a4195cfc1b77001b62067b01861d298ec15e0003d81bfc55b89b076801dfc074072b88072c01cee5ed25452e53914196a3ac071f81c17801c41cb800dca45040329050106e98029040c10c1e81cbd060ec00f2076f41966077e01c01cac073a8ea01c7a06c5bc06d070d01cb447606ea9fe81a2c3f706e915a81836742a10b041a79061737003c01bf63c037291c1077d41b41ca90739d798036a514106fb819c19623a40620dc4328041ca5074b41d6706fc53d403b2a5c13e2464202074f84003ac1df1071cc1956d41996b01cad141a35101ab93f05b4072f41ba3ec431090418365ac003a41def5aa072ac1c3907094ef96dc05af00ea975041cafea7420904043dfec430904db0193a3e246c011b57dd5f000e206fa01d3c075b01c81de8070901801968071e8346c07590192e5f67d2b7b3f6a2814e9001c26076fc3801c19077996841ca206957a0600098641041c676401508481069e1c071e16a01c20070e01be4064c93d94854dcac1200a9437050072d42190ca0118ed019f606c9819b0742a61b05fdc02a58c41072901cac766873a61b056895ed0c6982c1002dc1caf076f41c3f456852541c6f06fe41c79101ca11dbf41a3f06cd61d28c6c1641a30b05c002c001d9080100c742304d8c9a18b80 0x41cae0748018f806af83078d01cf0072a17bd7e0206fa01be6063b17f18f41c6a7e24f206dc00190c81a79071a4a8ccad2b82e00071c84b05079b01c78073f80261504112573b121072dc18f322c061d41ca3069ac1b2f46f003065d00081df0001d7d070b819dbc0d738079d81d3a072d01caa07ae43882072c07191a019745b3070c00127077c81981c2d4c900ca432043f710e015dda4a6ed735075b41d3707ad8390506e9c3cc1e730729c2fdbac3fc1d235b96bd6bf065a41a3f06dbd3bc1c2d2e64a9562061ec186b061b42f56cc1cf70ec063a418ed5b7fe65109042edac01ca80048d5981c290626eb21ccc1e71072941d3507ad02f41d21090ed5ed3e41b677b5004881ded0ff101c281c185ba9cc81d6a074d01eb30e10064301041ba30ef079bc1ca36e70fb073fd6d41d7b5fa072b41965068ec1c292e24a5854a61b0549c18e853d073c82e000ff07095e6e711cbc1e6d072841d3107ac02e41ca9072ac1cfd079941b2f060f403a95141068e1aa1ae10f80372dc01072941c6b070941e3d065a5ebd5801b61575003f1b6e8078e1b901c22076981e22072f81c76075072916f41f0207953f2ee06f003ec1dfa078841e41cb3072d5a6e7078dc1cbd5bc07b0728c1d5e5e507407084d065bc1da5073cc180ec57c8e654cd4f8c06fe4a5b2420183061742ca1b054ccac19d80)) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x52d81d344b37fc005c41e776ff16b4a662616a001e3b17006906bb1ce01b7e1a2073806bc4076d01d620739019360618818f6071801a2a1a57d9b03e99a5ce548281639ca9521905bf80071dc1985b41ae973506dec5fc1ca907bf01b270609def41e7706ddc1be700d964505ff1eb8193a32d141d28009652004362c635383d52b3b65042417f41a0074b0006f8c1ae573106ddc1ef806c8dfe42064dc19f97bf6f728cd80061064d85e81cfc16e47c0095320041865074cc1db1075fdca54c281729531a054d904281531640b041bff729310a06a4f106c100581ca01b6e7b0079a81b6a06af01bba073f1bc18e58f2a1f50ec1073d418394e1065e41bfb391d00071d04ed7079a01b6806db002e6144166c0b9532806a1750ec146f637562634001ca01374c4e9033a072e8d7ec064b01b7a070d81b7c06baaa17592c172f208f53f588c1c752dda41ce5081c61635560632004d41c7e444e0b7ea06dd06062d01cb42a606de1cb9888e06de88f01cb0062c838d99ea17192c16f337f0ed85280617710e8123d432c60b041b7c001c791333067e5064941ae3070bc2148420106dc9ca17f0cc81cb206dd13d81c6e11d881cbe0064323041b317bb0ab0ac0af073a47235072a54d11e8b8819210064325041be822b4b063806cc81b34235474070e00073c41ca95fd0c1be5004a84b8732e 0x41c316a906dcc7a01a67061ad9881daf1e90658c0186a402a15141007075f801c1da1006076880141da30040769000c1f2200207c8c01a3074c41f0e8c1d25381a81eed074acb17d6370cc735081d75060e418352a7073065cd6981d3f073edcc4d06e9c1c3737027e523001ece881d22095981cf207490d06928183a141d2a07cc41b74065a85b818fa077981c3a06b89cc01ba607ba81cfa073f8a8c8bc753a066f8007a801e83072a4c068074a41ea53a10748c9060e4463b074841f3006f8c183307afc1d730659c196916d06bec1e3e15cbc1b610718c1ba5073e4a886061e41cf162fca97419058c80079f81dc1e0a0660749c1ea337f074847060dc021d504163807cb419e472c141ebe075c01cea06590196616a06c881ba2732073d89fc406be2df71968106bf41b3d3a5739542a041c7e073b1bf80074a41d01e3e081d6d181881d2337b073ec453f72d073ac1ab3063cce94017a074a01cc50610748819e072837a073f0021d518117362d060bc182b06eec0319514127c72a074d01ab0952c61b040078e45d85fc1af273e06e91f985074a01ce2071f9ab01eea07ad81a24068801aea00ed98604186f0609418018a70658c03194d4185dc63a05c95a88006b17206bb9ce81ba01a4072b81ce27e207c841b2c068881bec0c1ae60628818ea07590182206580b074b826334a7660) (cond (Nat.blt j 27) 0x541fe681e81d930f748182e077801e28079f13d0efd0f0ce83a45074e9d6590a816eb752931b04cf8bc40258c481003cd007424a77c077881cfcca74219041a6b85da74a0404ce074b41c41c01c8f301bc3c0b5f70aa52b00c9851041aba20edc1afa7bea95dc4b041825073dc1db70699daf4025d4841b5da74a041da700ca975072a5d0e41ca74209041db800037260017746fc0050691680070769001c19c4b802019c2bc0207a5acc01c7a002e149010051e61640041e56a60031e4062a00081cf90a701c073e02edd07ba1ec99b9fc81aa8381efb075d82284060f0e8c1ae601b71f61307b9dfc41b3d070edec4010c8181071901c6c079019073d5a0b807b95fbc1a7334a5e1459acb075cc1dbf06bac1ef87b37eb1d2ccd9802e50d41078b81ba2072987841966141e2c007510205c65482811ff526430a04196b062ac1df3001cf0542cc1ee0666181d6e09fa81ae60659841fd017062e5ca50c281078880441ced482c01ebd7e7069ac5ca87549056e08662ca97549041d6906b841eee7a97e14a933c7f3078941b79071ec6e06065bdca5442811ef077f818a400d382a910ac141eb97e306afdefc1def076d41d690dca87804193e062c92932a50c241a95c31b047cc19e40091af281a7b341eb57bf068fdcf41abb66a1a977f075adcfc0259488195c432a041a3f06ac5ae81b3b 0x400840ee28390010d096cc0101e20004078a40103a56b40101fbf0042891c50e11230053018f70040e6065a00119073ac00c1f01c200065c4f82d4018182c00506bcc0101bbe003072ec0081f2b27f0020ba061bc0081e20001e4c2c81360bb07572611ccc1d7906bd58872a5cc6416f7c64310905bf40241d81bc2c8c0722370b4184cc1b9a53072307ecc2a8b8f250c42416f6072f5498c42816faa85dc4b0419a306de4cb1ccc00c1e260020789c00c2c9bd00081db3001eeb0b00a712b1019c2a81cbc07da41f670618002e5d1816b6181cb9da84309041a340a04c1c7c6ed72c07288006b0680aa07be819c1b01b44a01a715ff066f43077c41def060fc1ec9b81f6806cec1de30752720770e50b9510805488186c077a81fc1e7e073d0007b982ac195bd440b9432805ba802e5d1010018819df0a2123066063c01d6c6f22c43a77ae09a07599be0706d99c98078284895d077c49cc5dddffb190824101f0a12240fe7418dc07f1201d3f41fa006d06cd549d90281071f83c00372a081361721081d6106c8c1aa34f66e206ebd2d40060701eef641f03f5bc89752910b056a01b6591a430a05afc5993d8ea01e720190fa071c41a79631620074f4006bb01ed8079f8a076f01cd4a50c28106506cac182f07785b9c244ec01aa307ad00079)))))

theorem ok : empty (outer blk 28 700 29 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_case1Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 28 700 29 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v837 : CC8.value h 837 = h 3 4 5 := CC8.value_turn h 3 4 5
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1931 : CC8.value h 1931 = h 7 8 11 := CC8.value_turn h 7 8 11
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2492 : CC8.value h 2492 = h 9 11 12 := CC8.value_turn h 9 11 12
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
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
        exists_eq_left, v1383]
      cases h 5 6 7 <;> decide
    · revert hr
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2202]
      cases h 8 9 10 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294, v2748]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1691]
      cases h 6 9 11 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2492, v564]
      cases h 9 11 12 <;> cases h 2 3 4 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2492]
      cases h 9 11 12 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 13 14 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291, v3567]
      cases h 1 2 3 <;> cases h 13 14 15 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475]
      cases h 9 10 11 <;> decide
    · revert c9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1931]
      cases h 7 8 11 <;> cases h 3 4 5 <;> decide
    · revert c9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v837]
      cases h 7 8 11 <;> cases h 3 4 5 <;> decide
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,false)],[(3038,true)],[(291,false),(3567,false)],[(291,false)],[(2475,true)],[(1931,false),(837,false)],[(1931,true)]]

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
  (cond (Nat.blt j 16) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x10018403b724c101600db98404020036a600100600ca98204010032a60010000000fc10b100ba984040342bc02ea5d81004c0032e1c01001e803661c41001e003261cc1001d803261c41001d04a002e61cc1001c849802e61c41001c002a61c4100400edc65040000005f0403b718c100700dc9650400a500db9610400d60026c00a1000008f04032e58c100b00fa9650402403aa594100700da96504014032a5941003340092001d019c02ea588100700db86504014036e18c100d00c98610402c1b002e6184100900a9861040240325d84100706600b97610401402a5d84100288400987650400a0000001f040261d8c101000ba9560403802ea550100c00ba9520400ad00b87560400ab00b87540404c02e59541001a0029d940100000033c100ba9440400a200b87440400a000b87420407c01d95081001f002e1cd01001e802e1cc810000001bc100b96350407c021d8cc1014007653204007000a543104006e008543304006c007543104006a00654350400680065433040066006543104006500b872404006300b8722040000002f0401d9488101d00543270406c0150c94101a00b8712040000000f04021d84c101200c321504040018c854100e006321304030014c84c100a005321104020010c84c100600432110401000c841c10000002fc1003210304000000ef04000037c1 0x402761340edb8780402741310dcb8780401300fedb5804013d1ed0ba985804012b0dcb7580401670fb97580401650eb97580401e50ba97580402660fb87580401300ba87580401200fedb4804012d1bd0ba98480400fc0edb7480400f90dcb7480401b70ba97480402380fb87480402360eb87480401200ba87480401af0ba95480400fc0ba85480401290b9754804022c0b875480400f71a70ba98380400e60edb7380401a30ba97380401a10ba95380400fd0b975380402200b875380401fe0b874380400e91790ba98280400b80edb7280400b50dcb7280400f10fb97280401710ba97280401f20fb87280401f00eb87280400ba0ba87280401690ba95280400e50b975280401e80b875280401630ba94280400b00ba84280400bd0b974280401e00b8742804017f07654280401390ba93280400a60ba83280400b30b973280401b60b8732804017507653280400700edb71804012d0ba97180401ae0fb87180400780ba87180400a50b975180401a80b875180401230ba94180401a40b8741804016307654180401a00b873180400790b9721804017c0b8721804013b07652180400640ba87080401760b875080401740b874080401720b87308040131076530804016e0b872080406c2e9c4201005a82e1c4201004a41d94420100400fedb4040000009f0419403b72d410018c03b72941) (cond (Nat.blt j 3) 0x100e9cad72e4c864100e972a4c864100e8c5f7260c864100e84bc261cc864100dfff98c864100df7b58c864100deff18c864100de7b18c864100ddf718c864100dd7e98c864100dcfa98c864100dc7298c864100dbcaa6a58c864100db7714c864100daf294c864100da7254c864100d9ea54c864100d97d94c864100d8f994c864100d87194c864100cfe994c864100cf4cfd950c864100983fb728241008fbfb718241008f3b7298241002fffb658241009808e3b7258241009ff2a5d824100bf09fb261d8241008cbfb714241008c3b729424100ad88df2e594241008b3fb70c241008abb728c241008a3b718c24100ab88bf2e58c24100c879950c24100bff1950c24100bf69950c241007fbfb704241007f3b7284241007ebb718424100a808872e584241008af2a58424100af08fa61d84241007cbb7144241007e72e544241007bbb70c4241007d72e4c424100b9d950c424100b8ff8c8424100b87b4c8424100aff28c8424100af724c8424100aeea4c8424100ae7d8c8424100adf98c8424100ad718c8424100ace98c8424100ac794c8424100abf14c8424100ab594c84241005ec3faa6201005e43f6a6201005dc3b6a6201005d43f2a6201005cc3b2a6201005c4372a6201005bc7fc3eea6201004f83fb6de01005e43fae5e01009f03fae1e010031a000413d0031b10021b2 0x10129109b261d8e4100eebb7294e4100ee3b7254e4100edbb7194e41010f0ef72e594e4100ecbfb710e4100ec3b7290e4100ebbb7190e41010d0ed72e590e41011c8fd261d90e4101294ea3b7150e410128fb6950e4101287aa550e41011ff2a550e41011f48af2e150e41011ec8b766150e41011e48af26150e41011df25d50e41011d4f8a61d50e41011cff9950e41011c7b5950e41011bff1950e41011b7b1950e41011af71950e41011a7e9950e410119fa9950e410119769950e410118f29950e4101184de6a5950e4100d8bb7298a4100da0d83b7258a4100dcfb6a58a4100cf3b7254a4100cebb7194a4100f80d872e594a4100e83261d0a4100cd3fb72864100ccbfb71864100cc3b7298641006cffb65864100cd0cb3b725864100cffb6a5864100cb8ca3b721864100dbfb65d864100db72a5d864100fa8db3261d864100c83b729464100bfbb719464100e90c972e59464100bebfb70c64100be3b728c64100bdbb724c64100bd3b718c64100de85e36e58c64100de0be72e58c64100c8f2a58c64100ed0cda61d8c64100f9f9950c64100f971950c64100f8e9950c64100b93b728864100b8bb718864100da0ba72e58864100afbb714864100b972e54864100c9261d4864100c8a61d08641005966150864100ebffb0c864100eb4acbb70c864100eaff28c864100ea7728c8641)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x1017a4f8e0ca586c10179dcca586c1017954ca586c100e9e10e546c100e9610a546c1016b14ba1da4c6c1014b21d64c6c1014aa1d24c6c100db614a4c6c100dee10a4c6c1014921e59468100eee0a59068100ee60a550681013fa1e58c68100ed60a58c68100ece0a54c68100cf61658868100dae12588681013d21e5486810168d4c9d86c1016850c9d86c1015fd0c9d46c10158509d94681014fd5ecc9d94681015e50c9946c1015dcc87182c1015dd50e982c1015ccc86982c1014fa1da842c1012fa1c6582c1015b4c86582c1014e12ea1da442c1012e21e58c281012da1e58428100be6164c42810158cc85d82c10149509d942810148c85d94281014f4c85942c1014f550d842c1010fbfb729a41011910f3fb725a41011bd0ebb72a5a41010f90e3fb721a41011a50dbb72a1a41010ed0d3fb71da41011990cbb729da41011e7fb65da41011dd0bbb725da41011d7faa5da41011cff6a5da41011c7b6a5da41011bff2a5da41013b3fb61da41013a908bb721da41013a3b6a1da4100ffbfb71964100ff3b729964101088febb7259641010b7b6a59641010aff2a5964100fd3fb728e4100fcbfb718e4100fc3b7298e41009cffb658e4100fd0fb3b7258e4100fffb6a58e4100ff7b2a58e41010bfb65d8e41010b7b25d8e41010af2a5d8e41012a32a1d8e41012990a3661d8e41 0x661f14ec101aa98aee5b14ec1018d6a5b14ec101a9989ee5b10ec1019de56ea4e8101bdd52e98e8101a825add4e8101bce55298ec101bc595298ec1018f21d658ec1018ea1d258ec101bad1f615258ec101ba5d5258ec1018d21d254ec1018ca1e594e810129612594e81018ba1e590e810178b72b8cac1011be6174cac10119ee365ca81011ee61318ac10198978ee5b14ac10188a61f0cac1018f96fee5b0cac1010fee130cac1011c66130cac1018e25ae10a81010f61525cac1017da1d658ac1017d21d258ac1010de15258ac1017c21d254ac1010ce15254ac1019a97b21da4cac1017aa1d64cac1010b61524cac1010ee12594a81017921e590a810109e16590a81017821e550a81016fa1e58ca81010c61258ca81016ea1e54ca81010b61254ca81016da1e50ca81018a50dd94a81017c0fbae5b706c1015eea5b706c1017b15b6e5b286c101696ddb286c1018a21db286c1018e58cb286c1010fe60b186c1018d5ccb186c1018cd4cb186c1018c58cb146c1016f14f6e5b0c6c10159ea5b0c6c1010ce60b0c6c1016da5ad0c6810189d8caa46c10189d50e986c10188e4ca986c101885cca986c1017fd4ca986c1017f58ca946c1017ee4ca8c6c1017e58ca8c6c10159a1d6586c1015921d2586c10158a1ce586c100ed610e586c1014fa1ca586c100e8614a586c100ebe10a586c1) (cond (Nat.blt j 7) 0x40773b8fec6a0405b1bafdc6a0407bab9fdc6a040738730dc9ed6b04073672edc9ec6b040761da9ec6b040773d97ec6b040730728dc9ea6b04072c726dc8ea6b04076dd97ea6b04076ba97dc6b0407e8a87dc6b0407e6768987dc6b0407e4766987da6b0407375a3b8dca6a0406f8edcf65b040573bafdc5a040571bafa65a0406f2dcae65b0406f0dc9e65b0406eedc7e65b040774572b96dc5b0406ffa96dc5b040732987d65b04056fb8dca5a04056db8dc95a04057198dc95a040569b8da95a040564b9dc65a040565b8dc65a040563b8da65a0407606e1b96ca5b040720987c65b04053fb8ca95a04053db8ca65a040738536b96dc4b040537b8dca4a040535b8dc94a040533b8dc64a0407306b1b96c54b040531b8ca64a04052fb8ca54a04052db8c954a0406ea879654a040726b96fe3b04067cedcf63b040722b96ed3b040720b96ec3b040676dcae63b040674dc9e63b040672dcae53b0406f84f6b96dc3b0406a3a96dc3b0404f2b95dc3b040767b54dc3b040765a54dc3b040763954dc3b040761654dc3b040521984d63b04073d54dc93a0406e6667b96ca3b0406794e7b86ca3b040663b95ca3b0404e3b84ca3b040733954ca3b04067e987c63b04063bb95c63b0404bbb85c63b0404ed984c63b040729b54c63b040727a54c63b040725954c63b040723654c63b04066e 0x10fda87804dff6a3996c15e45a4e654219049ec1bc6e4183601e9c3fb696010feda88043f728e010fdca48043f7296010fdca78058f83f72a2010610fdc98805f8d2d9288fd8fa0ed0bd147266ba67800ca83104bd47d5ca5acc7e50ad47676f16ab37337526d1f12371615b95e757f1b7275a94c63b0418390ba43280690f186c1074310804b397bc03720d4100dc935043f721e0187c932a04347d0e90095320055c0000ca951061f2552810608950a586c160057b602e9086013605f6a4c932a044f405783e43a200ca9710599478da85ec0ed528da9cb8dbdc79cfe6a1f196c172033a7606be2ba00a721405cccd856cd9dc4b4af690b186c16e60ba4208046423a7c542a0799508241542960b042e2a3255281003f7152010af542c31b04800f9ca16f093c4f1eb0a36b300916e17e42667013aa85dc3b044cea1f70ec100875360403714d416ae6680e80b40a822a4680fe0ba54280578c1d084201c6542190404f26be47856600a873405fedb841e42e0c820100b832404cbcc9d84281155f08e804e31bd6f7060b95b528485d8c2810763108042e0842015a426201ceddc373aa628101ddb727f9ac101e876a7f9ac1017bfb67f1ac101fc3ae7f1ac1017bbb63f1ac101e87ae3f1ac101d8bb73e9ac101797b67e9ac10179bb63e9ac101de7ae3e9ac101ddee3fb5a8101f82e7fb1a81))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x403fb68010686bf52f56372b00dcb42040261d4414f527b2e1060063a5eaddb427670753a30730018b4472560009761304f942e10ca012a415551cbad31d4a810c7532805d0a586c13dad4053a00e6535047080097f00007532205ea8da8bd090b842180509cc4281197011cd29faa54c241ea953190509d4c281427531a042e1082012e867e302d0842012ad3254a81011aea5f996c11681666fa0fdc74805d3254e81749632a05d3254a81a95e63b059d7aa54864107521080407e8434462248f86b818e15ec6002dd5101b7da95a052a2df25528113b4735e35616272bb06f06391eb7994c4241217430a04de42e003fe0bc29af8c23c7666fa1a82364b238b4007e16a500dcb72059e01834750f13f10b8ff83e9bf9af0ce88e9db9be08f88d3b6994e411cb1430780633eb24d38036a554147e011b52cc3bc2e995201019cd0dc8cdbbd38dbad527700da85504947a0109d3d4fddbdcccdd9c8dccd56ddbe76a7996c1010ccfd5acc8c5bbc8adb85d254ca810b7532807b6a54e41b7ca95a04066a4ee32a73c0ec42042e7362281785b64a80b74328043f719601b7ca54a0437252482a1da8e63b041e58e000e74a33fb4e93eb6eb32773b22b4296a92276e56fd06644ee50e4486df2a52815aa5eeeda9439061e94ca81729430a05dfc06603f64e43e66e63227362264242206bc7746fe 0x10b841080402fc37c007532405cd42fc006480fc12ca1f2a56817b5062a13ac18ae4ad5bb4fb5a96af0fed9880402a58cc1875a63b061d698ac144182f87ca53a04fb8f88e3f6374378102e001d4840172946d0619c9be1f28ca8101a9e54e982c15b2952a61b0450a9217530a05486982c1061861f294a8100187747f7790704a70629029ad3654a81524d95e63b043e98df72bf9ac101fdc19350a007907a07f531a60b040063fc18714b57b7064cd8c41d818630669801d4c0815fc181b10c01b4bc19c9c9084785a67723b206984ca53a0437210a013e4b4ca53a041ec02d0c90101ec4192d00a961104db1681ad21f299681653a10b04ba01942e10c201363437520a0594a842c10002a5944167b5ad1f14ad4634295a90707f133787ca63a04e9800dc953806df7256813bb0ab018999f0cc1ca58c281060cc04b62b44a800b85440418fd1e12212ab52b1ff1b1018f8ff0881e800060e5bf41e81e50465469061982f92cd29403fb6881077094f95c9ce914727342b27700712ac2f2063e9ef1df937780a63b40a4001837063941dce467061902f12c4abc025d8cc157049990025d80c146d73739bacb063b9db42e1502010b8542804ab5509d86c1547632a05cb457d51c84281b4c972a07aa5c8641010adaddee6a5f98ec100182b6ff6ef06c06b00fdca4050d90e818370af4a4476) (cond (Nat.blt j 11) 0x588d96272672650f52730dc8708043721ca012a74fd3f500a630304cd1d800129008421404210842010678c021d04c17ae007421004fc418e700dc96c17b040678018a2060b9212b12a46c873a91b044a32994c6410b22680074819ee5ad3712e1299ed7ec69499f728c42415b0764654a31b0403290501075410804029040c1001a169c624dacaedced9d57d45fc984400ca63605cc0ff18c68c2c13e54a7067c818bb1e813100da1690ae19c85f075ee23036a103809d17c88f9ce023223e41419f1062e8bf84c12a079c03690645a36bf77f608bdcecfe61cf286c110d98ada9950864166f0bd17927110bfcefc2e550a01067b4c8878d2900066bc18710fa0f90f4a6531090404f7067061ec02994cc100a953705c0d0fd1ccfac02a4c4c17326362f030ef0d3c03bf061dd5e4ec5a5b54f7063d14ac03726001063e81d5086015ba9948641006521307e9948641a6521090594a886c1652a31b0419311fd6651aa0ed66162d77537bb74ca2b04b9a1d728ec17eb7e33b10753208044a07980298c8c1632a10b041f03fadd201fea320905c8b257a8ec1952ca1b0594b286c10fec98806df719681b7ec65a0403fb19411b56737b339d70006181588de80299494100a6535052e9da87065e8ad8a919a1991ba9988dd19528cac1652a30b04cf0cf83909c98868c2c1061ad19505d48281 0x13e33a737573320192f069f18c58ec7007654004d9018b60698019221ab007642205585098c42817f67f4520a65c31b0419cb9d9468c2c17b600ef4dbdcb40314c8c1064a01a756323a0068d4029951416772e36e57b3642a31b041f99528c2c1463461069d0193d1485d50281721a30b05984029d4941063b80085210804995d4a8c6c14fd063ad9068c2c163c078001a2f6fb3e53e368021d51813023326b62fa2e61c196843e7e04b07003e3008542604021d48c106989db401d0c80107432080418f506a00192e06994ef1df9ac0bd0b815a0196252c62423b7ba063d0c913e96a63c51b04f9cac61f29928177a643a51b058c6942c11ec001a230b43b3063c4c9dde5aad6b4aec193d5272fb5ff7357b5063bc18ed4cbfcf8c48018bf5295ab0094320041820063a2a5f14ec1a94c53b06a4f146c1062b50dc193306495ca4c4281729431a050c5942c1004fd8657067eda3ab6cbfc192177142b53d0019701419fa062f03721d2011644fb189dd9c7a99442414a0427510a04006684196c062d0ea8e068b418e42fa00c9653059f55fcb84ab4192f4f900dc984057c1c99e9818e00e538bc0032944c13b34233fd4f9475461642a51b046810a8857a7f05a01b7062ba50b146c12e9b7dc94a044adfcaa1314ec1575edfca8a0613718e810ed84280402e984ca63a04494037f5b907a2ed)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x43898c7142c10e30e20021f10b30eb06ab50bcec4187d67d065ec006c8d033600ca6530418a906abc19214844b3469a65c32b07299486417e913a77b1603bd001aff7fe7306f4678632360636067896b019b0065d9ee9db8183a065d0197242c0a84724ba063c17a93d8ac47d128a5d314ac117a066d418f5749210a06a1f14ec1a8dc97a06a4b146c10d8a418e3260b4da92a058b80b4dc63a061f718e81062fc3b61d2010b1001aa1063cd7ac19e84cf8c506bd028c44af3e90c23a143b0a512e2fb7a9001aed7607f26265be0a92a50a4476001a330a14ad06bc80210c901303b9ee90e1fc05d56f0a8c0068c579c19e4069f418ef065e4b21d8c452d53700a961505bc002a544c10a46fb36337b07f0eb16b7b7066a40068b81a7a063b0c3bc4285fe201f44173065895e9bf8029944c137900a951705be05880069dc18e924eecee41973005421105cf030641bd0794244f44ea6f633e376064d058109cc8281064f42c90b40068a01dc1881a7d5f800a9657043298ca01007632204218c820147c064e02b50a059c194192e017cd6d56f41a6f0638403298d0100ca73404032a4d0100dca3504de5bcdce40298c4c100a7313053ad3a41967469111dc1ad706c53709632080429402e10901276064c41831016c019ad0699818b85fa3e406f241930632366069881a82d821a6001a6b6f5 0x56bcbb04c0196b84da63a0471418f000d0fa654804c8a17698e813c03f698c1632c10b0418eb061eea771968153206590b9404a906ba819690dc8758047f92a87fc192c536772762063c00141aa900a96530400c1aa500a865304060e0c4f42cc021508814a200c59ca4dd5c94da41b22060ad1edc8c1ae6292853f41b3c062ddebcbd13943cc4fc1ae2065847d82e14ca0118187253010cb0cc217718e810ed854804049c84d8c6725371201afe0609cd953e41b387ab477062ccbc13843bc4ec193d47f0dc9758051f01abd1f11f506b85d52842c1061b65cb286c123072036c064905fed365ca8136300d7220d3a85c9c80db01abd4283f67b8060f1ed05d12c04f06054210805bb5b945d419bb5b71c600b6fe36a06be5ae91c02a01abb1c1d9086010fb0fd00a642505090fc8187e060e1ec05c05c92b04e0215086015b36e96e1066dc2e144201751a30b040141af17fa7fc12a0a04700ac0854208047952b4010c808106abd2c02fc01d4c8010f80668c006ae819b6064a9a062d0d80a0653853ba4be06ad819782215b8749652a0729944241063f02fb2a5d46410018f419633c2018b006aadce9a898f0da998019ec5b65b406681ab9f90186606190197e065d0eb90d95c11c919819700a45b826000b9841047b02e50ca0156c0e20b1278065b10a58c6810bf0e0062c58d41821) (cond (Nat.blt j 15) 0x10dc6328051b50ec187d2ae27f1aaa84c63b0469bd95086413626b71a606784196f1a4ca9f65b04007f52347352506ef9985157f27b06eb01a754373a2063c4bac006c981f82881bbb53c5be3f422a063b018224f44b44a2724009632705cfdbf418e500ed98405180196a501a2e47038506d8d0d90d1de3fb698e41759530c6c11b206589d28fb15d019f8069c1ca59068100197a068a81aed2c9d06e5276a069f01a419fe0074202061f7252815250b0c2c1601a21571a94c31b04a0b85208054a504281259070c2c1001960074065c950693a606de5ce1406da818be7f44a6474060e15098c6c16ef7e9064f4fa56bd000b9851049a86bdd8019f421f181a203110ba6428055a69930c6c10b85218054a5906810109d8c6812766fa0668005a75eb0087426055810858c2c1221771928187dc64a043b614a010ed87580578d4d4a9c0064641b6972818fe019e000c6545054e590b0c6c100192d06158ef403ee98c106ae8ab8fa65a04ff4fd4fcc19ff066ed6edafa6b052a0cd17e94e94e003f6a58100c631304cc018364b67b24644b200da95006e3b696810eb542807aff65681064a8006ab1700dc8650503684b86cb061908988b88f4cb21f7196810a40ed8728052d14c03e04060b8372996010618ddbd8cb282c153e1325b213301118c9cd8c3e994e01113532610b0418a7 0x1182fc18c186a4f40ee7ec61390192257436e338349b01a6806ffd5d92a0b90becbb01c06e01bf70720ed00ca95505c070066dd7cfb6bd96c1063c839213694e81065a59c59ac1a7b1f23a53fb1f0fc63109041ac00eb06d901f1e061953bc2e83a5f9d34bf063f55bcda4ccc82670698c1bfa5eb063955c528cb9d2846cc1b55b41d4c42010b85318042e54c60100631030419633a80689c392a5718ec1066bbf18c82414cfcc2fc3b800e4067803a17060f8c4b84f400dc656041bea4e756756900ca65004ef1f90186e00dca5504af4facde419af00db855051eb194c42414e9342ac19a7431068f4406e8819ff00eb954053b0faae3b65681066cc07aea95dc3b056e5ca54c68106ac0006cc82f42e4c060cd2f42a02dd4eded41ba9069ac1a2d1b1007542204bc89f9bb819a628032594013b1c9542190436995201067d72a54c6411019ec06091099a88197c2bfedafc6b05587f194c641002c4ca9d2594e81062f80066c41b280b307e0818294b30ad1a72756e5065f41a612b742507f1048819e750af5fd4006c9c19b00b20ae07d5ee442b0ad94c1898a8c406df81a601a62b92e82bc27453c653c31b0419e56e3a97c65b04197a001b240ad0ab394c4021951815ea0790a862227f0864328058b49a81a37691f41bb02c0190c5c10065317040318c44106f00c64150403194541)))) (cond (Nat.blt j 24) (cond (Nat.blt j 20) (cond (Nat.blt j 18) (cond (Nat.blt j 17) 0x106db81be816406e068c8ebd2d8bac1a7006ed44bc1bd489a641a81c6b065c8182860025905811b8066ed9fd9bc0259050100942110402a48441066d001908441063ac02a440c1063b9cf8c0dc854804cd4cd0190cb43ad509842c1064062f0dcc2dd0820163962122f2fd06aa41a7d5bf334162062944532760b04aac4f617298e81002d0c8201547320a06d365ce81973ca2b04013306edc8070e9fdd3c432994a015b400a96350418b1563531062a419b3274526310a05cd82e83721420162785ca64a0478c006e881b3712d6032994e01070cdfc1fc96067e8ddedf2996814e97690f6416b418e553d0b7542804197006288182206ac049446a01f11bf6220bc0b4527641a0549d042811e5001b3106df03c9a9cb901c2684ca73a04029cc0c1062fcf068840372d48106fc01ab233b742a30b05085cc2c185ca74a06d729d2810dc85280402d5090167c0b5210804006ed03f0c8832995201064a52e4bcc02e150812f30a800b7546041a3b009631504dc8ae95e07b0006db03cc388290198186d4f75790f17ef6d39d5dc192537133b412ac9bcb9c1a6b2fe070897cc18ed0c19e100dca650418321f96222b3676003c41b6a064061ad3d43803bdfb594e50648d5d4dbcce4e26d069a41c205f15774a92ed1b906fe119c2068c4ec8196f5fd060dc39c19670760f80ed0fa0f9003c01b69 0x1061cd3d4606dfc1b2906c9d98402a5d541ca9743905394187b4613f52ea0eb4ac76776d130b95ec3b07fb0c4241001c6d062883bc1b3853e06ce818aa064c81cba06d901bfb536067069d02d080d8a90f81a2c0e80818786a42e706df16b83b40071994e51f53b56c50c401a4064a16a01a2a546310a048d99f41ba7007520205ca550281076061cc0259488106c98016116212667906dd401d48481729541a0654b0c6c1061b81b22001a7d17b3a32c3991d4193506aed5bce071ac1b7906cb41aef7693a6629066a46d50e01b3506cc433b55fd2018ff06acc6ddd2548281201bd10019a70bb0e60e967f06ac4ed32a5cc6413ad001a7906ae58069942941a6912a3730a236b1d606af41abb182066a44a51c50063f4bcc3b019f30a306abcfd4e957ec1b29005d97069915a87201b2806ba81ab676424e84b624066902e54ca010e224ebd7df2a5d4e41063e01aac742931b046bca068005d85c9306981106ae0015084c107f067c5c8418e106aa4a0bd5650096542043719520106c841ae306ab41aaf0bf1ab4e3ca952190402a54d410ba3fa0b9520807b6a4c641ca9310904e901a307cbdff698c641001bb4241a361c1aae076068e81a78071bc197a0fa462063baa37196812e35e93f400b753404f80ef002e5cd8113b0b93208052064bad36a4e81025d50864133e069ac18b1001bb9) (cond (Nat.blt j 19) 0x11604e300a5424041b7c06da01cab00a9523059b418bb009542005295281b981b7406df81becca9431904ae91b6a4f186c17fa069800181c37ec6421904258c42010c63108053909d4186a0619018743d006b881aec062fa5d7192c106ef41aef408b9146e48186b007801af21e20ee06b801ab20a106ab9230b062d1998197e073a418b206590186c062a01b6606120cf02ec18bc06bb840b54e2285b818746bc0feca88049cbfb190a41305001c651bf3c197b0eb06abc53390b8062e41b676636390738890739818a55e1065841a2b0b107e06aac1abd0740698dbf45d41b6d541ae7752931b05d6590a8117e177b5dc64a0438838401bb06bac6e41e81aa72c4062ac1b3f6850738818a163f5bd062b45ec18bd0c1a3f17c652c31b05ad05b801b906ba46dc1e01aa52402615041062a01b3c5c02195081072f8187d63b064e41973062a438c1ab50aa4b71630619dac41abf2680754208042d508201062bc1baf06b85d6508281526ca94219050fad76a52814f8006bc1c01a7d5250bd33a06abc1c2406bc59071d94fd59c47c3e92a5506bbd68dcfc18ff781881bad06d841b2306b9c036e5441543f87abb654c6416253e706462f0a2064bc01ae06ab96071cc18a83b456412306d069e82e81bb806a81488cdc1ce2073801b601e40f5758542a0448c1b69064dc18af067f41b3b 0x10be06dcc1b710618c1971073f41bbf06e841b6b06db5abc1b3d00a76130402a584c1465061fdfe5ebd0e654e986c1071850d51941b623b56b87a843f43b0b43108065ce986c1d97e65b043dc022a1b80a63108044bc18a900890019084c1066dd70b3081b3b106d57dc2d01c2106ed41b6323f0b60f80aa003841b6606da01972177a97c95b0429c0220071ec2fc1b6606699a8818419a0060e81b7e06ce1206eb10a594681065d445f30b006ff41bb106dcc1b3d06cfd0b5d0e58ac116f4e51392c1a7c00dca82051d8193f4aa1f347306cb441419e7001c7774197c06de8e06cd02ec1b62066899f81d23068b856e642ac974219041ced06fe41b39201a790658c9a01b2f064f52a01b2b06594306795d24c82811f0474473463135001baf0b70e71ef111cc00b706cf99071a018f85a4073941a2a4ae073fc1be4065f99e84bc1978060c81baa67c4b04762e00094311050fc506eb42069cc1a717754ae4225bd001c710a65cca5842811eb00c961304193c4b1064d829c1ae606cd0f904fc0073e8032a4cc1341970069b019340bb1e806b90df45f0f8adf6a528106fd58f403b6a4416f406cc10a001ef41f4a40097421041ba05e206880af5bd81ba406fc85e0b842dc9069a0006bbc1827074e8e074841ba1063cc9065cc196d673008542404fa0aac1cb357a06698fd18d801d50801)) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x12fe0096422041d90820176676406ff01bfa06fd81c6e06fb98f81d73069f0019508c1064bcce01bff10506cdea5f192c106f981b7233b0aea93c31b042883901ae1438061ed3f13b4026a1396284621f46ec13b067a00265639066a418e9874a63b053f1eb819ee157980073ac1c710a406006cc4806fdc5061e419a70639c1b633ef7c591ba419e36ab43f16a074a188da9c02dd48c10853108041dd806fcdbad3e5eac19eb0ca5428057880263072e81c6d11c06cb42818850edb9403258cc1067899d018e02f1066e81b3e0ac2f713fb5ca64a040260641b2a071b41f5a067b819f0067e81b7e5c19e4067810069b93993941c73397f80329898142f4660dc94806dcc1b654696e30668c1ba100dc98605080cc80072d08f41beb007542305af031d0ca014ef4b500c754405ed11f96f018c4c0197800dcb70041b27008e01cf0072b81ca2067c97d90bc1c6506dd92f41c6b0756fea974219041d2506da4406e8c1b77430431075b50f4031d84c1764065f8197a065d01aaa0fa0dc9748041b613bc060bc197f0fe0fc3a62380fd008d1ae11bc1b765343f6328001cb6072dc1c3d0718019ed06dc4a066cc34b94b8071996c41a6106194197306cfc1b213ba105542a61b051f50adec92b97f81b724694ac43921ac9eb01be0190f118c3f81b661c0231072d01cb522d070f81d21137621 0x1074c0aa01cb92180e9073e84062f819ec064b01ae0301f41f85060b01c36181cbf4331d2941bee060803066999f01d78070e938c187a3a2fe65109040072d01d2d074b8a9819ea07c07b58192a06af839c1cf800eca61049062ec1cb617f9908641060a01c32da8e64b041cba42e092801be97fb47872506f9c1d81b754f26255236735214ae727070d52c52f41bbb4604e24635a746401ca018bc076d81c3647e066801d69662624065f9c8018c51eb7a010187c43f070d01daf071e1c9884ee43c5a50619804d22a12a545decccc1dae071dc1c250708c1c33675641db5301cb2062eca072e0972772547d663b8ea65a0598018b6064901ab86fe42b0d95428043065f456214390600ca532804187843b4ea5a1061880062cc03fa9941437474009fdc851dd8f41ab3065e7f98c42415fc060f1b57d061d139802c1d2127d29dcc1bfd32b070ac1caaeda8749041caf774424075c819206ae063f01b207c1ae263a0ca642804182b3a122d22543d070845cc5d0ce002761c877006fe8ca01c280b766a075fc193ca87c64b04506bfcd076901bed070941c6b071e4b070841ce706d8c1e4e06fcc1b7f3690bb52a06ffc1ae100dc6350418f6465065c01afa521063f85bc8852f5ca504281065955058c2c10f60030b23c5002074b05009bc02595101064d81d77001d2926d072fc025d90c1) (cond (Nat.blt j 23) 0x52b52d0806d94030c414106b00c630205ca4018c404106ff01b3616f242ed50b186c1070e41bf34e9071b5abdcfc506d954e4ef2df715281942c61b056c01c653aa3ad7e11402b819d801bfe060c12b5ce9298d06e981a03e41d2a13d070f850b7070d81bf04a94e61f3071a9d89ab14d99508424106d84ee250b0c6c1071895acea9ef821c8420100906e881c3a0669820640f5074981c680ed7b2066e81b3e071801caa229070c8ea12955a40074ec1d2e2b3201ba10f40749530f00631a707606c841a37064edadc5a8193506ce41ba57f326b071941c636a706c265070c41bbd083e01c3d066bc6b928c4e01c390ec066941c3f7b1260072dc1ca9061137062001d2d1c1ba00f30749120ef068d8189ad81b387f226a071881ac1bbc075064d01bb206c809b82c01a6400c6327041939069946e53ddde65d70cac1072b01bbe2fd759210a054f2a4b0c6c1064e2d76a4a81001d340749cac01cba31c0ed063a81ce7090e01da606f06be81a30064d1b88193006cd0192e2683a9068a19b86d81bac36523e1ad0704a81b31a31b41b20618802af6c1df60ec731119b46d529d1fc1abd23d5354b61e506cac1b274a8060bc372f0755290764f36311a5077070941b7d076e818e75bd7ab46cfa6320904ec402ad72f66b4a5646cc8ec78c1b294a606fb41b25533070ec1e92dc1be1001d2f 0x54f80075f0f321454b1ebd4d44b81ca71c9d88f01c315ae070e4182753257806f8d4f4db0dc2a4b186c100bfcf00542100594b186c1654c61b05fd1bc14c01dec001d762fb1280096526041ca0065c0197c26f235071981c32062881cb67a611f915cc1b24060d99dbb63d96c187dc53a04dac01d7c001d0848106ee01cec7fa00be4bd45071edadc1cb5071b41c3f070a41be7078b41e24077b41de7064ac18af7a17e306f8c9c97b9ab41bb7065ddfe48c0010294c9800c1e3a002078ec02f11320a106606efdf401875071fc9064b41929068cc197306c9cbbce061a41c69070953981e200778dfe5b956981c7d65ae53f09c055b2271070c59b48b09c90a54c6813f3531c60b04fd213714e81001bef2ed075a1b7733018713b212e141b2300c960304196e06106ee819282ea061913841924241c64077edfd16841c78421960b04ea93cc1a2d4e7619ee54b186c1001cf72e9217781bb712a074ec1be906eec7a94e06073f0192f00eca9104032a5cc14bd071941bff06fc57b52e13d5dbc1c796bb76b06be419e556566b52f00cb951054c2df72968107691699cbd6f4006f99276a0c18683a9064125145d09e8e8c1dab6742a04ec06cc11730009542404041706ec01c81b600096314047ec0075f01be239d993a824e8070901da74bd4bc00afcd501bad06f12076707095d841837))) (cond (Nat.blt j 28) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x1593078d41d63071fd5e55c0183d7f325aedbf49d06b94ec652190403194941fc65219041b70070c15f9a801868081abc2b02a8070a80361060e41c714ec4fa6abd95ec3b04db81b201ba00c632106a5f0cac1061801c7606b887948cc033d06d06b2c1e2d571060d52a401948541071e81d3a073881e23076b01ab206ed81a7eed6521905be4018840c1a87d65b057b10d95d57990c53f04060fd6d050c1c272ae274071c41ab90e61e0749610a048b4187a06ef8033b0673370789d5ac182f6f94f211400190cd81a78071981bb007899585f901d3406d88cb16b31b6a46811f3081c232aa06bfc1c6d13c00ce01dbc3346f6077ec1a786b612a4bd00ccc18c180182172762c1f19484241521610b05ba41bab00cd0cc0181d072d9bc81df77126e86ee5e342d00dc9820457fd723628682dd08601078d4019509c1181d23b7d954a05606de81b78060b099c1be406fe939819624b700cbccac1db36cd6e36ed077c81dfb074a41c6942353f5f20608c0372a001101b2206dd819ac00c631704182b521630b041c385b54b4564066c819ac37706fd81ec9f4dcc1c60001c2332b541da2074d4c9d7077dd4c9ed54edffc1cb90749496bf4d5d84d01cad6e900db853041deb077b43a6dd718ec10609c506fcc193b4e0070d52c3f994864152b6a64ad4b63a1060a80294854106f96d3294a81 0x10097523042ac1808e402e54901577074b56dd6b8187b060c53bc1abd06906cd5d85cbd8d9280b071c4be01d21072eca061b65d318ac1073811e8fbd9a485be0b92108046875c63b04aec18a606ea8c84206b8928c298ea40073d42bc2b4dfd6a8182d5b307494ae818a506ead5882981869075f4187706ae4bd01cb70098521041cae62bb4d852a057d01f48ec1bf706d9cdcc6900077b81afc129067f95b49c41c22072b18a41a260ef3eb00dec1873070f41d018a106f9cad800aa6730a40732b506f9803790a9061c41cff08186767206c0a3070ec1c8e801be7061ec1c35070c499419af071ad4901b94cc037c078801da63780a8061c01cb647053e066b81abc067f14cc1ca852316e52452507557f061e9be94854a8fd4187e076070e81dd6d00071e4ddc29cdec61f83ceec95219053899bd2901b2c06ca81b28061807754962b049060b51b41cbb072d53c14ec8a14a41c61feca619040071d4dcc28c03261441347cc1b2a529651a0490a8212f41e3066a06c9c1b25060ec03721541072a91a2e3f71681141be906c84019440c1954c62b042e944201072b0fa47fd6070e8036f07b36b00c9523041b20078c47ad2d81afec9521090598818330729ea1f716c107291ca9c809dc51c1c361fb072a1bf25530cac16af06ca57d1dd59c4aac036a074366076720728073b002550941) (cond (Nat.blt j 27) 0x126e0778418ef1818eb072941ca10729c182ddcaf63b0657298e810b95218065728ca8106ffc19e3001e6e3ea5727fc069a81a6697ca65a04afc1cb700dc974046c003e307c98c07cc0a266076e41db70639cbf81c7d0638c1c317e706e941c69a95c32b04296a570c6c1066ac1da3073e41de9749521a041dae007410205ecd5098c2c116d719420a0402550401a94c32b041da70018ae75a532a041c6d4ff003a01efb4e65fe062f818ac26c06e88007be81c4182306de5eec183f549632a041cfc071c018385fc53e001cb7078b8ed4394ee419018d13a40c8d81b5485ab938c1b69061fc1841ea7073cc1cf14ad073ec1ce972957b2e40728c9a01d23073d41bbb06f060841b777b97e3060dc18b762f06eac1ba95fe6e56fd52b662b7ed95a05af80072d41e2c074a438c384ecdca4e88d996074e418a3401bc3ee54a01403ee14a015a5074edbcd7956f018a9060fd9071fc2071cc2a818b706ffcbb018b3071ac03b00e0062a13f02dc1d367266a95ec40187a076b81cee1c1ce053bb4dc62a055a053ac676d9ec65a04ff7fb188641eca9219047b803ab0628c7d01a01bb96e9062c41ac03aa3ae062885062c3f2a54e410c7c81a01b236b72ef3fc071c61f6996812f6001ce537766e3fa4aa001ce406ec01bb432737666d4a93f9001ca70b33a50b54cce14077d4f074ac1875 0x459c75a106ccc1e21062fc183b06fe418f5759621a041b300759128dd6508681061ad7851942d508601074d1b86d772528106af4a901e41d2106adc1c7d94ca62a056d80160161431074cc18d420b62049f8df854b892b20096532050009521104806f8c18fb0bb075c58a81d75a8dc95a061f725681241e018af0c1cef070d40254c841066d9c941972063d94911fd6d8ec4b06fd81b726a2074f0ba8042b13b07a98372546010096512040194844106ef1ee1ee837254a0142e6a15f7074ec1cf907be418f1720521960b041ce013b071801c3c3ab42e42f006dc4d47071cc1ba9060ec18290fe2a306f9c1cab6fe66100ca3230418ee954a32b053ed1d96b4ea003b6a10117506aa01aac471074c800748c6cc1e7c4c37255201009654004032615414fb7ae7b007d8c1f613b433634021d48816634d7b41cef281db3063cc2e1506015f02e4106fc1c6a060801aa2069f86ac1bbe07190e8568818ba4250679217718a81621c30b040074ec0215084107cec18d5fc1cb2072b8b92a1718ec17ef068b41ce5ca9f63b053e4ffe1770ca813fd067b41c2b001bbc0729819f607bba17724e81070b418793fc378015e8206ee81eec061e81874074e00754932b0418e4074d806c1f32641d2f0097543043074d0c0789c1cbc6a1098d15d818e2061c01bb607ba0000a9751041f2f4c2dd48601)) (cond (Nat.blt j 30) (cond (Nat.blt j 29) 0x51f80075d86881d6c1a407cc18076e0866d063e92a19c803b65941071958d91f81ebb06b94ced9ec1f3a66e076d41d7d0778c1be106addf8def41a3f547610a041da2071b81c684794e333ea85d63b041ceb6fe00ca613041abc4bf171074f81ab21f485ca73a041c3f066f765f98ec1078a00075bc7f85f51076c53f99d41f34478075d41d7707d9c1c6d06fc418a3061c41869070d41c2f091f5aa55ed9ac1963064bc1b2306bfc1afd668074ed7a19b0bac1aed2e7301d7d5f847b06bec0075b81ef417c179061c01c2e064a81f66070d0193e401d72061881d740619818a2072e97e11dc1eb406af81df407df59d01f33075d81db0078d05941cfa073e108819203c1d3a06bb01af0072d818fe075b17dca079881e6087ca62a0765f8cac15ee547621a041a2f06e0dc8518051f615328ac133e5190a8c2c12145d08281974c32b040075945cc7075ac183d073c59ac1f2a077ac1f74072c44f0fe418f7061e41d6d181d3106b8d7b81d63072b41aa50619c1fb0073a41c2506046e07aac1ab516e972c31b05d8d3fa5d28cac106bbe1729ca81b5d974a04c9cc064940061881c20072b04841af0078c9cfc007ae05b4d5a74710d54218051b01b38063901b3606cc81870078987fc18600dc9728041bfd063e46141ae106af41ca33e000c930304184fe9c864c2c187dc62a041e2e001ebf 0x518401ba07d981b81dee79a8c19304be6a8081d64076d01ce8541ab6079900076ac6e41ef5341b5ac41f7074192f6a4076cc1ded6e56a8101d77ca972190402e5c9014449c0076a06d86d01eb407bc9b899a41a9ab81f6d68192c6a1077a9a94a4b1076c01ae8241db66adb4ca72a04029c84c1070d044c1d20068901fb307aa002e5c981123365ca842c14af073e8007bb41da31b107cf41eaf07ca06bc4076c5aa0506507795567a0649d2d59fdaa41f6867c00b9752041da44ab275066c81bee06f901cf836db4ca63a057d00076806b81f3a081881de2499dc19244b267c4a907b981af03666a607d941dee06f91ec81ab46a8071e01a6a36a4a5001d7f1ad07ce41841de1459d819234b167b4a807b941aef3656a507d901ded0ed9758041ee0081aec0d2941d6a06ac81bbc066c019b2069a128cda12901c767ae006ac1f37075f46a5f6a307d88f064859bda981dbf6744af6790769d899ed418ad071b401aa07cd81d7c79a881f61077a81da406fa81a664a1381920675076f896734ae67807bf81c7806ae81aea4a385dc73a051cc2071b41c713e77eb0758400d2801e32073c819b2001d791a707ccdb076ecb670063f52ad9d52881ebf06ba4cfc1db967f07cf81da10779c44a50769c1bbd7ab7a16a1071c41c6b0698d1f8d8c2841aad07596a5f18ec106b921765ce81578) (cond (Nat.blt j 31) 0x173e0022317fa00f070501b4b07306c89607ad81ef632f06883727d8ec1076d400c1ac19a000206b067940101e6200407adc0141b418200056c19c69401819c1aa00060690640606e80060616ec006077fc0141e2c004078fc00c1e7000506222a004708a80101880372a581002076ec04d3b1c68e59f3cc1fa641efd101aee06be0707a881ea8079a81df6065e1c86582c1177076b41ee1078c419ef067ac196d06e9c1ce70768dd9418ebda9e63b05ccde98196872e7347ee7685e2065b801f91f759329c06c8dc957ddab019ebb4ca93a041ce406a070b09b01a34072e2d324ca810639c04e64ea407d8d6461f44c1ef706cc81af207a881972076a02078b01e2a065a0cf5d80f801b6a073f89a9ae4196406b89be819e8067b01d7e6e806e899e418e47ea73067b76407af0196a6775be0151cb318281ae700875430401d509416e107ea98075edb951e418e37e785c932a04ea80101eef73000407bb9b9c0107bd3cc0241db0008077b4024196200807dddad00281f766b400c7fd00b7fe00a0608c0241aee00806bec01c1b3c00606f9c0141bfa004073b400c1ee300207c900076c01f6a1be1bc07cd41c9ad81e36077f81df24b907dd41fad07bd81b200626a7064d1389a88dd9ab1ae46075c01d68075901d6a4b5063d0de9d845075f03941ce600a7603041aa9521760b061728ca81 0x100314e6e94b186c10046c282d3694a8100407d06f27600428fda5e63b04011a7b100450384a532a04014199ea80141a0372a12010050a3076ac0141edef4019566a1f18ec1005681f07d80143447d00152073ec0181e6800507c9c01430701ee00707451da40193526562005073067bc014876a004233631003232)))))

theorem ok : empty (outer blk 32 700 33 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_case2Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 32 700 33 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v837 : CC8.value h 837 = h 3 4 5 := CC8.value_turn h 3 4 5
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1931 : CC8.value h 1931 = h 7 8 11 := CC8.value_turn h 7 8 11
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2492 : CC8.value h 2492 = h 9 11 12 := CC8.value_turn h 9 11 12
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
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
        exists_eq_left, v1383]
      cases h 5 6 7 <;> decide
    · revert hr
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2202]
      cases h 8 9 10 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294, v2748]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1691]
      cases h 6 9 11 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2492, v564]
      cases h 9 11 12 <;> cases h 2 3 4 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2492]
      cases h 9 11 12 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 13 14 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291, v3567]
      cases h 1 2 3 <;> cases h 13 14 15 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475]
      cases h 9 10 11 <;> decide
    · revert c9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1931, v837]
      cases h 7 8 11 <;> cases h 3 4 5 <;> decide
    · revert c10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1931]
      cases h 7 8 11 <;> decide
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,false)],[(3038,true)],[(291,false),(3567,false)],[(291,false)],[(2475,true)],[(1931,false),(837,false)],[(1931,false)],[(2237,true)]]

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
  (cond (Nat.blt j 18) (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x42ea50e01004941d950e01002883cc2ea60a01003c42ea5ca01001dc3b61ca01001cc3721ca01003ac2ea54a01001c43b614a01001b437214a01003942ea50a01003cc1d950a01003842ea4ca010019c3b60ca01003b41d94ca01002ec2ea5c601002e42ea54601002dc2ea50601003941d950601002cc2ea4c601003841d94c601002bc2ea48601002f41d948601002ac2ea50201002a42ea4c201002dc1d94c201002942ea48201002c003fb7141002b803fb70c1002b003b72941001f4194032ea5010030a800edc8504000000ff041d403b6e101002340101d402ea61010000000fc107200ba98204006d00edb7404006e00ba97604006c00ba97404000000ef0402ea1c810018403261c41001c803b7194100700cba6104044036e594100f00db96304034500cb96504008f00a000008f04032e58c100600da96504010032a5941002240000006f05100ba9620401c0365d84100500c97610400c02a5d84100000003c1000001f040261d8c100000027c100edb5404000000cf0402ea550100f00a76500402803b7114100b00765460402401d951010070076542040000005f0403b70d410000000bc1007653204058024c84c101400932110404801cc84c1010005321504038014c84c100c005321104028010c8541008004321304018010c8441004003210504000000bf0400c840c1 0x42dffb718241002d7fb698241002e42cffb658241007e07a32e5d8241007db2a5d8241008a42b7fb714241007a82cb6e594241007a07832e5942410088c29ffb710241007906f32e590241007fc28ffb70c241007806e32e58c241006f72a58c241007e41f7fb704241001e7fb184241006e06c32e584241006d72a584241002b261484241008a7f8c842410089ff0c8424100897e8c842410088f28c842410088724c84241007fea4c84241007f42d260c84241007ef1cc84241007e65cc84241007dfd8c84241007d718c84241007ce98c84241007c7d4c84241007bf14c84241007b694c84241007ae54c84241007a594c842410079fd0c842410079710c842410078e90c842410078650c84241006fdd0c84241006f590c84241006ed50c842410030f00020f1003e45b43fb6e201003f03fae620100313e00312b00212c003dc5983b6e6201003d83faa6201003d03b6a6201003c83b2a6201003c0372a6201003b84fc3aea6201003b04f436ea6201003904e03b6e1601003a04e42ea61601004dc2ea5d601002f43b61d601002e43721d601002e84b83b6e1201002f84bc2ea61201004b42ea5d201002cc3b61d201004a42ea552010030b300ba8320400ae1220edb8380400b21230ba98380401210ba97380400a70ed87380400a30dc87380400fb0ba95380400a10ed85380400f7) (cond (Nat.blt j 3) 0x1feda6390401e91e3fed96390402fffea9639040326ca976390403391bdfedc5390401bbfeda5390401b9fed65390402f62eecb965390402f3ca9653904032f1b3fedc4390401b1feda4390402ee2e6cb964390401abfec54390403271abfedca290403251a9fedc6290402eeca976290403211a5fedc5290402ff1a3fedca190402fd1a1fedc61904017ffeda6190401a317dfed96190402e22b2cb976190402e0ca976190402f3177fedc519040175feda5190402efedca519040171fed65190402ae2a6cb965190402e916dfedc4190402e7edca4190402a82a0cb964190402af2b098764190402e1165fedc319040163fed631904013ffec631904027e276cb9631904013dfed431904027a272cb962190402ef139fed32190402ed135fec32190402eb2b1edc32190402e9da932190402e7ca932190402e5ca732190402e3a9732190402e127498732190402bffc632190402bdfa632190402bbca632190402b9fc532190402b7ca532190402b5c9532190402b3a9532190402b197532190402aff6532190402adc6532190402aba6532190402a9fc432190402a7fa432190402a5ca432190402a3c9432190402a1974321904027ff64321904027dd64321904027bc643219040279a643219040277c543219040275a543219040273954321904027165432190402350b9fedca09040233 0x40430428b96c41b04042da96c41b0404a3932c41b0404a1732c41b04047f632c41b04047d532c41b0404243fcb96c31b04042b3ea876ba1b04047732a832a61b0402f6854961b04047332a832961b040471732961b04046f532961b04046d432961b04046b732951b040469532941b040467329751a040465329651a040463329741a040461329641a04043f329541a04043d532761b04043b432761b040422427651a040420437327651a040435327641a040433327541a040431327631a04042f432651b04042d532641b04042b432631b0403b23aab96ca0b0403b9876ca0b040425321ca0b040423321c60b0403aa3a2b96c50b0403ff321c50b0403fd321c40b0403a437cb96c30b0403a1a96c30b0403a9368876ba0b0403f5321960b0403f3321760b0403f1321650b0403ef321640b0403ed321610b0403eb321540b0403e9321530b0403ad231fedca690403653ab22ffedc9690403623a922dfedc76904036822bfeda769040370227fec976904036efca97690403a1225fedca5904037f223fedc659040221feda6590402251fffed96590403791fdfedca490403771fbfedc6490401f9feda649040228feba6490401fb1f5fed96490401f71f3fed7649040338ca9764904036b1effedc549040324cb9754904032a322cb965490403651e9fedca390403631e7fedc6390401e5)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x1014b21ee54e810118a12e54e81013ee1e994e81015a21d658ec10159a1d258ec1010ca15258ec10158558a1da54ec1010ba15254ec1014f54fa1da50ec1010d2125d4e81014ea1e594e81010c212594e8101092165d0e81014d21e590e810108216590e81014c21e550e810148ea5b4cac1014893eae5b28ac1013e2e5f18ac1013f93dae5b0cac1013eea5b0cac1014a938a1eea4a81014a0fba16ea4a8101498fda12ea4a8100faa16e5ca8100fca12e5ca81012e21ee98a8100fba12e98a81012d21ee54a8100faa12e54a81012c21ee50a8100ef216e50a8100eea16dd0a81012aa1ee4ca8100eda16e4ca8100efa12e4ca81012921ed4ca81011d61e98ca810138a1d258ac1012fd3821da4cac1012fa1d64cac100eaa1524cac1012ea1e594a8100ec212594a8100eea0e594a8100e8a16590a81012ca1e550a8100ed20e550a8100df2165cca8100e92125cca81012aa1e58ca8100dda1658ca8100dfa1258ca81012921e54ca8100dea1254ca81012821e50ca8100db21650ca81012c90dd94a81011c0ce2e5b706c1011de1db706c1011b1192e5b286c1011ca5db286c1011c61db286c1012f64cb286c1012edccb286c1012e58cb286c1010e2e57186c1012d64cb186c1012cdccb186c1012c54cb186c1012bd0cb186c1012b64cb146c1012adccb146c1012a58cb146c1 0x1014f2e7719281014eae7699281014e2e7715281014dae7695281014d2e75952810198ae5f292c1019a1982e5b292c1019be1db292c1018f2e57292c1017dae9f192c1018e2e5f192c1018dae57192c1018f18d2e5b152c1018cae7299281019858821dae92c1019997fa1eea5281019914aa16ea528101989d6ea52810149a16e5d281017da1ee992810148a16e99281017ca1ee95281017c21ee55281017861d6992c1016fe1e995281018b21d6592c1018a58aa1da552c1018a21e595281018e52f7b73f8ec1012efb6bf0ec1012e7b5bf0ec1018cd2dfb73e8ec1018c52d7b73d8ec1012c7b27d8ec1012c7b5fd8ec1018ad2bfb73d4ec1018a52b7b73d0ec1012fae9b70ec1017a12c2e5b70ec101796a5b70ec1012b2e5770ec1012aae5370ec1009ce9f724e81009c697724e81009bdd7724e81009b5d3724e81009ad53724e81009ad1fae771ce81009a6a771ce810099d5371ce81011e2e7718e81011dae7698e81011d2e7714e81011cae7710e81016a1682e5b28ec1015fae5728ec1015f2e5f18ec1015eae5318ec1016815e2e5b14ec1015f6a5b14ec1015f15d2e5b10ec1015e6a5b10ec1015c2e7298e81015bae7194e81015f54f21dae8ec1016894ea1eea4e810168119a16ea4e81015f91ba12ea4e810118a16e5ce81011aa12e5ce81014c21ee98e810119a12e98e81) (cond (Nat.blt j 7) 0x6a7715281018bd8c5863c0a9658faa7719681a95c41b06a5710ec119b84da0feaa7714e8125af1ca594681329510a05947102c10189d8a50634458d994f102c1653c41b05ca54c681087210804efc8654c2816e5a9dc32a06a710ca811765f201a982bc21d482010875218054a4c4281529631a058c7102c1017e57ec03fb694162500feca50589aa4b042c1a92dc1b055ec0476430a94c63b04afcbf54b61f710e810aa017cfb7f29e81017c7b6bf1ac101883aebf1ac1017cd7b7b67f1ac1017bd7afb5ff1ac101cc7a1ff1ac101d8d79fb73e9ac1017ad797b67e9ac10179d78fb5fe9ac101bfea7b69a8101bf17cae9f71ac101c91792e5f71ac101c8aa5f71ac101be1782e7729a8101bf9bbae5f29ac101cc56d7b73d96c1016cfb6bd96c1016bfb27d96c1016bfb7f2968101782e9b716c101ba96cae5b716c101b9ea5b716c1016bae772968100dde1f72568100ddd6aae771d68100dd6a771d6810169ae769d68101692e77196810168ae769968101ae1ac2e5b296c101abae5f196c101ab2e729968101b899ea1eea5681019e21ee99681015bfb6bf12c101ba55b7b73e92c101b9d5afb73d92c1015a7b5fd92c101a995bae5b712c101ab61db712c1015aae57712c101a815a2e5b692c100cc5d772528100cc5592e771d28100cbea771d28100cb5d771d281014fae769d281 (cond (Nat.blt j 8) 0x10b4542961b05509842c1671005d1df50858c2c1642c30b05d6508681519420a0421d44201005b9d95d650ca81529431a0438007fb00a965505cc402594c81423532610b05990000c6435058b13f190f142c1631c50b049e2a5314ec1073219430a042c00009643004ff10c9842c163b0194f042c1c653109058c90a4c4281a93dc1b0406a96ab0b26b606206307c0b36b8a9dc62a06a7710a817c182c009721105d942901a01a59a99e81b41d90ca0106e10c2cda92c30b05562473f2200094211041ada01a89a91b94026150416ac0aa0e36ae0ab6b000875460430a0a64dc3b058c50e46cc7a57d43d41a86f41ac05fe56c1f24d99825508601732654c32b053a8780067b67d0a46a80a56aa087432804025d0c4129d81cd00250804106506023c1f24be5f85660f2621c30b04af6a570cac1749652a05d2588681652c30b0421d04201419520a04067067207967d07a67f67ba94ec3b06a5370ec153a5eea94c32b050870c2c100974210421d08601019a59ac1c99daa57712c10097541041c59db2a484241a92c31b06a4b146c107006c0625224f05ea0093203046fea5770ec10bc6f3729631a04025d4c41a9dc63a06a7710e81518cb042c1432c10b054cb042c1a9d632a05d258ca8107543280421d4ca014f787ed65a0595370ec16e4179087420804025080c1542c10b0402a50901 0x109743180425d0ca010700a5011dd9e4c946f406ee63c62c00c630304ecdd658c281759621a05d5258ac13325ba2263403190941642c31b043c81508420100b883e5d5258ec127308543280405ef5a947332712b01d89d905addbce807c9eadfa45b1dc54a588681549621a0459021d50601759642a05d658ca8175dc32a049b1d77192816bf6bba94d32b041dc073973b3291627661637681429176a55bb5397d387c653a04dd037e5264086984b81a41a01ac2b8494066106a0ee12406b0ad06401cd9e961f718e815355b76a10a032513f764162163a9c654a042f002610c4110685df65431904210c420101cc9cc04e9cfc4f84e5cf448449950f186c14c1d0c4201060006f41cc3dc072e06191cb04d9cec4e8032584c1471008732604032580c1132736734a9ec93a06a4f186c176a7194e8100973110421cc4201383d43e9622a5718ec17aa1b314485ca50c681431c60b07d90c42410e31b801bed486582c106212201bfdbf449dcb1312672a00a9534043e6a57192c10f96f74b109543280550f182c10687bca9c632a043e1ae8998053d52b16500c953106a7150e815fff65310907d950c241a9c532a043bded43c01840532c60b054c7182c1749532a050a54c6810a401bb1bb83d5be43d9beea7190e810ae6251a301ab95258ca8166d263541630b059a16d81dc1c8cb81d4007e)))) (cond (Nat.blt j 13) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x109753280418a1203adf8000649d7948d59c43954d5d84371cca0137c5b43e2180210c98101fb1fb88c97d0bb825d0860106f2f9085421805898ea19b1cd87cdfdc7d1fe53c12a89084210804183257f4c9ac39c031cc0c1753c60b05d9c79879c18aa01f99fa19a07bdfccdd13b07c1fd4381888e91cc88061ccbd10a5cc6817c313b08542080405b9549732a05509d86c1060a8371d52010be143d007bf7e11e87ec36d00c7531058916f89a97997e99807a1fb4a987b018950692600bc0e4097542805d4f186c1754c63b04254c42010954318041a10c5d82c101eddee4781f90785f995b4865cc281061e42fc6d9de0c9007b77b55ab1bf7e46a73a71fb5bd2b752b5b526163772163d1be7e227d0a200a943506a53186c1741c60b040250c881329410a05be0214c82010975438054a93f8371d4e0106091d53186c10b209541080407ac7aa1f05e636862c4b04681b47b90a46f61b37b70618c1831060840254c4410095431048731c60b056529731a04031d0c41743c60b04214842015f30f2421c60b0418650fc0079d6a4a8d88c150c4201085310805d0f186c13b401df5dfd6e57dd7fdba4699ea869deb0996a5318ac1742c60b05d0b186c174c632a0402508081094210804186452d7391772e5006f15f89e17c0ee1b88025d08010974208041821542c60b0459001b857a2746be 0x1087540804021cc90127312206e0018656ab00dc75004182826e061cdf90ee83e00314c0c1060d437bf6b342b75c432a048dc99000618c18613a77f13b7060cc9ac18707e1621066f9cadcbc9a8186e2a90629818b20638911819262652f1234a95d32b047e4031949411ed00952120402548081064806dc78078c02a4062844fd4870c2c1521630b0418e1a9dc52a0437194a011e41f1063ec86550281654c30b0418e537a421530b047b000054212041d508601236372001833060c4bb48ec186047723a060f89e4186c062c8183c75dc62a05d7710a810097521043c46e078ea578cac10ec061d83b82dd50601754d32b043c41885a0ce46fc0060a8182c7ee233060dc9c81865234060e40365d4c100ed974049283b5d42010ed7518043a9d524cac17a937f0b8a9dc64a0437190a01331161680060881824064e88ac182f6a426a060f48b01831060b403258dc13a70ed7528043b5d52010bb101f5d4a586c17aa5326b42ba105a45c2177192810ba017997a1de9e99e91d6590e810ea7b192811650018743275650b601fe019305ee23e5f82a46343b667a0ee7642220609c1b0025d4c0142720186e4ffa95c61b0440629d5a0189d47182c1061c07b5584210c820101fcdfd47f018201fd060883b87a5bf498407f27f42385f227e62e3b06741fb7ff1fc06084400c9730053dc64f54b1) (cond (Nat.blt j 12) 0x4196e3ed1be1ab1f132f2b70018e0064bcba818ef1cdc06f86a002614c411310b93208045c00062fc18bd2e7063b06e07cc18e81b6a97c65b04192d064f419732e5063a4baaa75952811b0008753404da86e07813d818221a55a6064f40064d0f948a49800062e018ba73a06090b8418e52e20639caa4499507182c11280090e36386247ee76aa95dc1b0421d0c201739652a041839439520a0594b042c1018a9ce550a812821cc82010ff329540a06a53706c1654c10b041831001a61678061b99cb2a5502410608d88dd2594e81103c01925004310307195042410195318ec106288fa08ac0064c0ebc6dc8e80064bceb9086582c12380018a2067a4833c009764304aa018ac2e70639018f00648019360cfec8f95849f83fa1ca011f6065840061fca9818aa2f77fd744c400752108049e54b54f594b0c6c13f4738001879061eca8818a62e1063e8a8c18a87f572f6e900dc54404031500c1632c40b050f89a14e002bd063d82a50ca01173071643c51b0400649c19213b60054321047e08f87e489018fe429530a0478c0061bc18710669c8c09e0187c3fd575279061f85a4595eedaad9dc716da97c63b046911c818f5062dc1925063bc18a916a4b186c14b94b74b50a50eb26b1a80875428044a01d09e85ac206f27126f005ac5b08b8c8c00668818a76a600c96330479152484281266 0x522894fb4f96eb13b0085326046904f87069d8197d065bced99c0984bc02e94ca014ab4a900eda54043b550a014ad12b16f1a70689c2e5d0a01a97c64b041972064f19a449081224a32400648819206f4068e01a2d72058b0dc9328059cdec5e847d5994ca4192e00ca933053c84c8186a1f66e213673a0b6726327064acf3a022400c9537059dc031d4cc1125681a20061065b41961664742961b041b82e9cca0147c00eda74043b5d0a014a0060785981845a4d9bd95042410018f6063e01a2e6ea7781ec63c1ed6f66fe732061881a232ff0648cc8019255fa0669d2907c08b07c57f1d801a4a6f04660dc9718043725ca010dc9738043725d2010dc9758047b47b829c400ca953047b87d803b255413611377657f91fc22206d2fd54b807e40063b81a2672a0a6060e8799dc0be018fd065d4df87882807c418b02f21b20018ed0689418ef76f2f6063e91ed7cc180036a4cc16ec00c965305c9c28c78418371e36f32f5063e851e9065c8193437b1bf0096542043241f40365cc4107b06680196a064907b19fc6f8bb43c46b469418ab43743b1ae0eb0019ff76a0c1834103dc48c0067f818e97692f0063d11d57b4031d84c1060c8031d80c108a9840f41200018e406399d98bb418f14725ea5c19f12ee063cdb906fdcb86f9bb1c8018300ed0b97538042e5cca011c60097313041926)) (cond (Nat.blt j 15) (cond (Nat.blt j 14) 0x437250e0101eec371d0e0101edc3c007b80dc75280407b60dc74280407b20e001ecc7c007b00dc9308040066f0f8c0066e4f8c0066e803fb654101ea80372a54101ea00372a40101ea003729c010019e500dba730407a400dc9700407a200dc870040066a803fb19c10019a900fdc67040066b4036e98410019b900dba5304077600dc954040066e40261d441001ab600c965704006ad02c8006aec02a594c1001a6e00cba43040066e80261d041001aad06d001ab400a964504006ac802a590c1001aa700c7643040066c4bb8006988032e8cc10019ba062001aa216a001aa1121001aa800a9633040069f4031d8dc10019b30a60019e20098721040069e4032588c10019be0098521040066f00260c841001a3000cba13040069c48bc0069bc1cc006a80025d84c1001a2a00cba03040069ac8ac0069c802a580c1001a6706c001a6e00a7603040064b41a65337064f1ebdda5cb418c74fd53f7ff0c8ac25f55ad1bf001a64064b0197b183336064edda0222a2ed0bf065c419ad4fc7fe3dcd0456472c06253e7ae066c419af06d00192d0698c197a064accd4193a767140261cc410bd06595cc8032590c15617ab1ff66f066f00361cc414f8061d0880cc41935066bcee01bc2e81abd22b6be064908a9b32c47647a1ed1e312a0019290649c1a3f6fb7a91fd66d061cc7fdcbccc41936330 0x106e981aae06ba8e0dc6538053b83719520187dc65a0576be3af065a00194c8c142b7f127d067bc02994c41064f819ea16a47c47a476e9fc65a045b03b654e0174da63a0447a5954dc1b04f843a550e013e60669c070b95da64a049001abd43343906a84c065a19064f019b800fc655053dd1b5ca5906810da653807299442411802995141ca654190729904241325410a04006ac15432510b04006b982e54ca01ca6531907f194c6414b6460001aa407a47542006b901aae069c90a8e4a5423009653604600c5313041ae06f533e063a4e8109c98c6e8ca018e1c65421904c98fb4f8c025508013a00bc06ad819af3bc3ee3282e6c6543190403fd47f074064cea7594e8117f00c5323054cb102c13ea16c063c819aa3f506680edcdecef4c8cc81ca550681320654dc1b07150c4241069f800619835e23e0005e158ce980065d018aa36ba93c51b04be8be40065f15c194f0c2c10678c1ab0001881a2906ec440b1066c81aabca931090419e706ab803194c41061983b018385721ef1b4003ad0ede068910fc1a68066dc3f819b306eb01bae068c9f068982bcee43718c2010dc632804bce9f718e8106a95798018c40417bd2e70fb066ac1a6c0ee065f4197175dc63a047d07c5da8ab8031905411f91ee01f9048007e30fe01f883725520101f888b407bf0f901ef837254e0101ef88f007bb) (cond (Nat.blt j 16) 0x41973063e41cc1e41dc1d804ef06ebc2b02068f01972063c01d15f03813a41cc04ee06c894ec3c83855a419fd4e80a4012c5806d8d4d81a5d80ca1706c854e88d72a5d5241a97c43b072a5cc641a97c53b04fa41932564241b69630147ac186c427531a04014c40c143f0b397a653a040ca9743906a5f152c108743180439400710bb00ca647049e0657290c4241fc43109055d403f1914197da43a053d560329950e41fc65439061f6996814ed003e0025d4d816e34ff0688c1939063cc18bf062dc18ab665cf286c197ca43a065d7292c156097ca65a0593b2631ca0b0509d8c6811b2974ca3b065f2952812595328ec10754318050c7282c1fa431090558e997e92c197dc43a053a43b65ca01001b265ed067b50c00ca97219065ca906c1972a51b052881ab6064f41935067bc192552f165cb286c147b2880b6187141c8006bd81b3a06c90252d4fb062842901ab4001b2347f06b9d1e4a06acc19ec0648818a8632ca0b04715947282c1653ca1b05953286c106c0099948c0194c84106d015d41881b3807957906c5c1a14641ca0b047001afa47006e43900c631504031944410648c1abc06ed0e0a000c6536043714ca01201b3206200c65450401950dc111b0da643806997106c1741927614b40061e92883fff19042415801164a0fc6541907f194424168051664006b84032a5541 (cond (Nat.blt j 17) 0x1060951b94e4dcd4e194f0c6c1536067e019f02e94f313177613213306f9d0e53b405a106df81bba06abc19e5065fc196d3f7061a44f5bed8fdfeddc54dc0190c8c12e44f84a64a506f959912b949401845a10c1a637697395af064e419e3065f46c818676f97317f9a63c51b054d13d807fd125533532007c46068b001d4c981066cc1931060cd6f4ae1d954c02d401ef11cc07c01bb31707a206ed4da8257c066c8196c064e019306305bc76e7640a30b4676068148c428401ee008753604021d4c4172d1e5064841b60062064065fc19755ef5a776b761072068ed9cc3fc021d0d0106406822d007c47a1cdd5cc1ba0481b7e26c72500973260402e5cd01573062b401d8c881060a0186233e26d06cdc1a244ee066a819e036256053c06ac01b3b5745e80a17fe062b8b229007642207299086411c029951c1071e83c0029d50c1327510a042e5d5201ca975190405aa97da65a043c88fc187d025f699281974dc1b043a8c9d0428100780fcd3e81b6f0095326041b720630097323049b43b81b272c1bb106dec1b3f00da972041dc5882e0bc88064c43b92e419bb1c1b2a5630b1182c95ff6bb196810b307c0e9770067c819fa46106290cc14a81aa20bb1fe060f1d52586c1220478087543805d3694e81068f51f0053e064b13ad3c440a10e40e1068802942f02dc2902ec19aa5b0001a3d 0x15b55ed0da65280729950241001d37148b41c2d6ac2fe0096422054994d93d1085942c12f706bd80060fc186573f06d9c053d06ffcd7a8009543505af53dc200306b9019b4065e03ad8901c296be17c531653ca0b04d94006ea425624f906d893fd3994800341c260c19795a91fd6b517952efc6530904d8805bf06e982ec44e3a64c53b042e50ca01663001c21066e01b3c5ea0709dadb2994c24152833d001bf306fd40150c881538070905814e5aae1d7292c1875dc4b041977065cc19bd5f55b7a65c43b0400ae0bc5b506694006cb83b96c08941b282a922106f841c3d06ddc1b7b5b206ebcc13f532201c2d531081aea6e0064a01b3c2e956b3419ba4f25234e44f14ed001b76074801be05690648c192506bec1abf06b95acd4fd4b14881b3306cf51c01bfe13a4bee65fc3b06e7b596812e50054313054c890b9431806e7995281001b70073e81bba562219650a04031940c106add4dc1b2b06fd92d94f0afc1abd114913e93a52c01b354684e8c65430905a90006db169c1ba406f801c3206dc01b23073d819ab065dd6dc1c2a072e01bbc06ad419a53fd16406cf418f7063e5c854fd2ecaf81821070892a4cf00070c41b6f06dac03250c410095437053bc19ac06af05854ec1bff4b64f14bf4f3001841bb25a13c7c5ce57845070b81b6806db168c1bbc06e8035b376d0699c1823))))) (cond (Nat.blt j 27) (cond (Nat.blt j 22) (cond (Nat.blt j 20) (cond (Nat.blt j 19) 0x10b05753ea5ae5b767f1899899019803f190c10a306ef803f591c106fbea750ca81571067dbf50c424172d72513b12e001bac06c62e16c241bf5630071fc9fc1ba0071e4a8c1ba63270aa1bd070b56c029958c55a9072ac85b2199e83072ec1bf94f7068b84a9d753a041d7c070f98857ecda01beb181f8062c2a106e90c9569c1baa16a27d06df81c771c1bf30a81bb62e070ad6b82901ca9196c01c7b06a071f55843a1c86010f87218041c65072dd8b81c67075e41c3b5bf06f07406d819da1fe996816a153b5f700fea67041be6079001bab066c56dc7981b375e1065ec027b06df8bfc1ba4064604072ac1c751e506ea81bac73a081856a00070907c43d25f294e8106fbc19bc009e01b7b2fc57e06e84185506e071801a290096531041bac5a6072071adc8060da654804b06c9419f5065bc18cd3a7395c968c7b65f28ca8106db9c9a997e8ec197dc32a057d8f001a236cf068070e81ba75a106d6fb071981d6e52c00953120403b69941067cd79c19ff00fc65305f6aa18e802e508601191f65e98ca8106fdc026806f88032a4dc106d997e86e41b747c1815e085d4c28106fd02e5c8601a97c32b041b3f6f500fc635065f68ca815e10ed974804006e9c1b7d06dec1b7f07098406de7197d0ec165ca43a045e16e419ad62f5f1700070ec0194c981065cd953282c1fc65409041aed 0x1468060b81ca31eb06ce819bc623070f47a99d8be819ac26936e97dc65a04dd01ca0071d019773353a23c53007dad0182c072847a47fc1b3c06ce019ba076e41ca3072958841c3b1e8519d09941aae06880037299c10648e54b286c10649818a4066a04ad190994da85e09888f8197433237f3022401fc07289950c82410b95438044d04cc50dc6438054ba990c8241070e1d7299281067e001f21ac1b706dbd8ed8dd9bc7905f07a002300064322056a95ba1f719281019942e9d0a0126122c74dc63a069d318ec132763e62e06beb2a7d96c174ca63a041c2d067b80071c8d7ad2270678c1b752c706ed4187b07280206facc1ec6a10089819e206dd01be0660072bc6cc03194c0100a65300419e608780366206d8819aa075066f81c7533706fd9a1fa001cac067941b656292e9075066f41c7433606fd591f9001cab067901dad0738451bf076065e01c7333506fd181f8001dac072f81ca600953020419b80095322041967005310104b8419a206f881b6006cf06e98f06ec01fd073901bfe070898e57916cc1c3600c6535041ca107294d9c06352aa2a606ecc1bad06e9c5cccb81ca0401ce206ff02c41c20639074a98dc7901c345b70ad072c8f072913f830a407e068fe997712c1018ccaa01bab32c2a406ec45c4e0af1e206fe98d41c325b5076901ba5071f82ac1cb0341ca256236b) (cond (Nat.blt j 21) 0x1611073d14f41dd9bc1e4ca5adcf90ec02cd090fa81cf206e3b966800c6513041afc081d2d073b488c1bb2071f59840075060857228074c01dfc58f66d6b53ae422073c1998c9c1cf253b3e2077074901ce622706dc42c4fa0ede5f718e81181dab1fb0065425044ca95419048e42071e47f41a08d08cc7f1ca01b22018b58901cfc06f9c1b2166463f6630198488c9a07f41c7762c3bb073ec007699fec8889073b14d41d2a077d81c41cfe32100c652307f1948641652c41b04a06b901afc22e678071cdab98a17fc1cb7072ac1cf706780efc18c43b9005320304eb4ed58d81beb00c543504ee41ce14b53bf001df4061dced419b123aca95109041cbf7a623006e90eb58cc1cbd001d22077b8bfc18a9063841de4062dc6071c9aac1b335fea92c41b041834060c01aec06bd81cb33fb5376b87200779c19a200843220418f5063ee1cb706c11b8077bf2994864106f8c1ca22342253ad3b6072e9e841ae106dfcea81c6a3ac62e072e0006af01a3a652ca1b05b9418ed009c41cb12cf071ac1aba01f06a6bf060dc2077818dcfd000696be229067901af206bd01836072ac7cc1de3060e07c99f81caf2c1c69242e5482011c1be1064a56801bbd3aa46406dfcf1620095425054f001508081642c10b05ce590a81537642a041ca33701640170626b7222076f01ca8101c62ca952190418a8 0x43072f1b847d5d76992811b9001ba3073c81a2f06d841ba56a066606ee41ac006e881cf1068b81b6006e90998f8c3c81bb806a6be072e40062d46888366066a41b2b6f506ea41d22072f098c1ba56e1068b41e320b16f1073f018a30ed973805bc81b34224072dc18fa063e1af13894a06a41dfd06e27300a65130402994dc100a7533041b353e51b91a5068b468c9c92d01d36065df295086414e5f69528101ba81b01e24075948f4f881e31281cb506fb81b2406aa81aa206a72e062e0306898fc8894ae87be5d7286c1068a45fc8992c01d20065cc1be7407cc0201cb306a81cb01aa877c069d01b2206fb0bbc1caf060d01a88ec1d63078bc1a41881d2556e0a86a0074dc3718c6016e73f43e05032221b857e739641a047a4ac89b88b488c1f00676739651a04af07d55ee5f298e816bbfa63109040060b418c8d01d3c078a0189b073f959c2859e4ccdb841db818c841b2f069fdbcc19fd06fc41b2706abcfb8ee9e84e1f24740097213049858de993146c1063952c419f93a207b0763e10688ea53146c1071227641c50b041a794e8072901d28639001db3781d370788dd6bc077d8ed08bc1ced062a8e1819f83e40739daf86a05d01ca3067f050054103045c528819650b97438072a5d06416227b723e22723b6a50089c8eda908e80641d26073a08a41b73076b8182322a074c81dfe)) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x10019bb075d8c06bec1d6a5f95fa06cbceac1b7527f096919e90ecfcc7721075d17957c802c1b2e3aa063e03075fdc806819e9ef81d630f500ca9750402e1770241b723b806bc01c3c6246225356665216bd4353f6074d40201af7075997d57d81da006bbd7a81b715e93b8070ec1e78069ad8816841bf93280ac0b93108041972065b9cf03c9f808954981d716e417c4fa87dc54a041cfa63b67406b941d7a74dc53a04cf50a5d4681430074c1d0a4c6c10eb3f3a74c53b05be400ee065081d791ae011503b418f15801d8c9810762108041bad72b42406237c074f00258c9c10096320043c41bb5067bc19f9932c10b041bbc062d818b200a9735041b6d06ddc1c676f96f747c0087322041d25738066c89fdaf93d13e0f98fa450094320072a50864142643774da93a041be96b000025cc8017772a27336b200743230508820739dab59cdaad0bcae01bfc52b074dd0d40077d9bac9f01b82074d89ccaa01be5068001c202a30b076000450db82f41ce800ca932041c2017c932ca0b0400d10ba062f909c1d8c82010628c19b317906ccc1ba50739003cdb418bc074a41baa068d06a41a3a066c019ea067801d2506d981bac06cc81b6806cf9ba01ce36fc76e271207e86e5081ce54ca81067e41fc0365d44106e881e3b070e819a2062901dc1d0018c40c1070d55fd9cc1e624bc1a8101bf7 0x450fe9950e4137a24007406cecf81dddce0ce55fa6531904cf0006eed085dd432994a0187ca65a05f94021d5101720066b9af4aed5b81c3243c13b37701e841e6406e06cd4ee81ca1426771503885071f4c925f1952810ba654804dc7e994424172901df41a81c7d422402f81e6076d06ce41bb33682856eb068ce5719068116553286c132030bf0006da8f99da819f0066b81c2a063e00779066071e4ff8c0ba078f01b353b906ebcfd9da4d9066e7060c657299281954ca0b04bf02e5442010054100041aa51919cbc09d0d9c0076941b303b47642337ba2f2fa65419049f01d50420106ab3e90c8241fa641090518c9b8bacd880076d1c06cfceec1c6f3f406c8c1b2b06e941d7a5fd629639141eb2432760b050cb182c1070ed1a5ee57b818b96e4071a54066841d2e62d0f947b6ff06be51ade94bfc1da24519a9d7192c1573018078b01db006bfd7e81b6906c9c1d7662506e857e4ef0f9c1a653fa57d06cecedd89912f00679c19e977f6fd537752c61b0559001d4c80120b36c06bd41d2a116b829d0ca014643fca7dc54a05ca41d7c5ed5fa00a99306cd8ec81b7c064803f4b0769dbac02a5d181542c61b06a5f596c153b0019be075ecb9ddd8f06bf81d6d5fc5fd06cc8eb81af606cf1d90fed49de890ed0d41d77074edbcd88c2063f19f97819901da3019f17a21f1952815e3) (cond (Nat.blt j 25) 0x106cf4506dc4369d4e01081da906fe01b6a07a9d4065d16940102c01b7706fe429d2f29d7186c106ba000ae06fdd0f821a306bc4eb81ea206dd4fe81ae90709c1ce1077b01e68076881da6071941fd680196906b9d689685db400ad06dd01b7c06ec01ce007894e3c1b2a2cd95fd018781c1b6607695aa81d7067b5ba101db90a44b95a5a75c63b056b4369d520177106da81e35075fd9eddc81d340638000aa07888b308362101b637ed06eb41b79061d41da26a7075b59e295318ec1068e01e25072f01b2607c9cecd0f81b704706a3077c53bddf98f47f99e81862061919e1afc1e33679074c818be00f653505dbdefc1d7c0029c1dff209141a36077cccfc1e23072e90fc1b347aa06db81baa7ba7b800ca63605fed2b01e60fa65309046d2997d0ec172c1bd073fc1d3d1be1b21fc37d419f81dfa078722537001cb643b06cc01b6a3ef7a6074e81d34074d81b38665075ec1b3c7b60ca6538052a3e99502411aa07794da81d66002801b6706fa50916e52a819335f9009b01fc1b6e064075dc1cb006f981b6c06ce19077add91208766d1f8061a8cdc07b107e06f9d0b8ddd190b8819b557d09fccac4cd928c1ae1001f5e801b6c3f523cfa64219041ae306d8c1be507ad9223d23e2601e5d7186c127823e252865f194e81001e41b7c377954c63b05dec1b3f009754605be0025d4cc1 (cond (Nat.blt j 26) 0x419313ba06b841ae5078f19bea4f106c17ac008060e418e90628c186506ebc1bf9076e9df801c1f3906bc81cae072b11c01c2e06ae81a7e069e81df1060e10ac1c2a070f81c28074b81cee061901db92b3539642a045072bc5e421d4c20157f0ed7538059ac1869172072ed4e508281077fc39c0081aed069e41c23076d11ac1c257e9076f93841c2d06bfc00bb073b81c2406ff01baa06e89ef91c11ad1a91881ae83c1b660e01b0071f81afe1c18a44e00c1db3073b01c2206ea01b7407ac4197c6797a0081b93d41aea3b806f2ed2ee06ca01f000ba073b51bce06d941c2346906b9def41bfb4610bf071f42076c81b7307ac0197b67877f077d8643e47c5ff1681af233062002e41c22469346b81afc06ea05062892f81ea406a90f941aa8073b11b81b6407c8c1ba042506ef10e11a01df70d4d13941970067b01df15b806ba12993cc68420e20e34e84f9064a02e01caa4a91a47b0002e01c21301aa33e4073aea4f182c1065b91981b7e4671ac06be81ba60c18a04bc4e3077bc1ae64f1077d5a901af806ba81df95ec66b5ef073992a13a1fb037150e01002d41bfe465246a81af83b546406df01ba4077cc206ba01afa077dc4a5fa0182806db81dad6a266906bd81ce45f15ef0080b406ff41a7f3ad00c973504025cc88107c801dbe4621a706bd5ed41bf34390b7071d41ce5467 0x42068bc19eb062c4ca01c65009078bd3d01bfc060f01e21060e82e5d4a01074c46841c2507cc01b19940214c901670527641a0423245302f53bd3a33a00608c0078ad3c01bf8060e01dfd060d802a5d14100ca945041d2207cac1cfe7b332f062881d740609018200ed975804cbcbb94b0006b06560b009753704f1cbd88061ec6077f1bc6a57292c17bf074a01cfe070e81cfa06299e8ccac1a22077dc18200e8732804187d87ed95a0657690e8100195f4801d50d010075322041d4c82012ee0095434041e3f074b01c6206fa01bb4432ca0b0418bb07bc018733ab0748419f9078d15f0183f7bf0b395ca43a0657190e810ba073c4d98187500fa64504e94cd1ff0cd40581f6e55e9c3077b81c3d06f8c1baf06acc18b706ca578cfdc1cfd942ca1b0418e41b7068e0fed8e96fc05137a507da8e5e1073e41cf5061cc375dc43a05a801ae4070f004917a307da0c5bf073d65d7592c106d981c7c073c81cf606fb81ebc073c01f691c55b234307589ca98a9d64c8281066a41ca900f0054323041f665bd5b80f8633067fc1a315690628c1c37001eb65ad061b81c3a00db743052e56d81a3163100a7b50ba7528056c8014c80810b14f87e0ca9f64b04006ef0186a07c8c1c64071d01ae0975d43b0569835ae5a75b0759210a058a85b419f600a0619c1bfb7a0065c41c610749d0dc1bb3)))) (cond (Nat.blt j 32) (cond (Nat.blt j 29) (cond (Nat.blt j 28) 0x5bc01cb34f906dcc1f62072ac1a73072d4186f145c41b37074bc03254d41068b894b146500843240470097540059a19c000ae061ac1c21061ed4b91841c694e3067f41caf4f506dbc1b2547212273a060b41c753ac069fd99cdf4466f76a32c462975ca3b0654f286c136300506ff81878064f9ba54ad0f81c664e0067e81cac6690dc54280553298e81074986bcc8509cc428156837200943a081e39072a01bfa06c80187406e986d400a6148079b02801fb6072c41ba5463068f46d0025d0c8167854186c07a85a901d72072a01c6212667472407ab54a5d068100c7413059cc1cba57e675066f04dc1eb56fe00407ed01dfd077fd0fc6c31d084241075d0186e061a0025d090106f9c1bf3070a459c1e3207ac9cdc007f079201fb7077e01df4077f01df6068b819e6181c28061983075f818fa062f01bea070981d7c2f742c0096322041e3053e07ac1fd109c406085b8c007d068d81e73079c426247e8062b8187c7f37c1e2f070900078e0253c06f8c1d7106ebc1e2e0759c042d078dccbcd981e2d07088007a4a71f47418fd068cc1d67079b93b0187906f85f954e98865f190e8142b001c81fa8391e90a81e38141e2a0758c1c7906ffc1beb974ca1b0418f2063d018f097ca64a045074dc1a31068bd9a466751c237e0f41f0060cc02fa5705356f333f00a078c13d41bfd074cc183b 0x106d2c18b0072c01cf64a54b2641cf406da9557a4b5071e8196e403290ca01072b41a2d071953a05203075bc7e21f18ca81060c81870001a802990dc127511fdc0068062ac1cf1fa6431905bc61f2992817f4003ac1a2673f6ed069c9ca0183919e9c547f953c61b0400e947b4a83c1cea06d80b570071c01964072901a26068901c3c076d0806da81b2c07bb41868060a8edc5069c1d0e586c1060d9ba9c9437a4425310a051edc003981a23497f140639407c1c6c065802590ca0107395fb1ce099190f286c100389c06ce41bad067d432607ea07b981ea0065f41ae906b8c19a377eb5dc63a041b3e060ac1faf067b1580046d4a2266263074f55a818a1002fd9141c7a067e802594c01072fc1b3506ea41c3107db81cb7069fc1d0842016766f806ba25d328ac106094d07a911b81b3d068e5bd09b81d39061f4187963f3f846c0609c0541c2e062a01c76067d81cbc4e607a851b81ea3282674301aac06c881a343b906cf01d32060e9ca17dc0501c2d0629c196d6f853a46d071d53bc1a29072ec1b3107694ea5d0b286c110b775181924677061e803b5d50153754dc63a0419e83a506cd905773a1002d81c290628d4d91a41cb74fd06ddc1c71067cd1a82e550a01299d8db0ccc900e0709c18a1534071bd3a41a233a30659dbc81cb506cae55328ec176f4b32400b2301c25061fc1965) (cond (Nat.blt j 30) 0x400b977d067b81901ef108182b063b819ae36e002e01d3306307bc1df019ed22207bf0192900c6431041d2e201ef9009752204fdd6f6a5f712c10618c1ee90c191ce81b7406ce0ed7f1908641066ac18ed032990c641161f699281063a800b0074adb07ba1dd019e51fa1f907da1abc814021d48816b707cfc18ee6af6ba073dbf190c641062edcdbf18c4241002b1dc019e17f7752931b072a50c6414b9732002a58d9cb9fd1dcc1b2c065f81a30769075b804c1ee02c282a3001950cc10075433041f3407484f9c1ee8769d975439055901cec068981ce86a5078b01d6a06fa826ad6a66af12172a061a01af60048cf07af0196f771942c31b05d8c1f3706d89db6a530c6c1727062b14a590681529410a059070c2c1001f81ffc061b81821ca95439041cf8064d00259500116e63863d7bd7be542631b0765d086415690749c1b73075941d2367a0789dee5a8c36ae549320a041a74075c807730618d2b8007b8c1bc1d28071e9af818f257c003f01d81cfd072dc1ca3071bc1b73068dc1a39065dc18e964189e5a34be007432005380807e9c0325d1413ea00c9737042fc182106dd819b41418783f706ba01f236f80c1b28527431a05fe962d9f400714b70a600c975704f881901860001bc1b3806d881af006dd81a36001c6707e901caf068bcc062c4207be01ee806cdc1a6f075c40 (cond (Nat.blt j 31) 0x41bf13b17a1067a418687a6003ec182807f074a9efc1968068d001a00fa0a5065ac1f3207d17907cf81cdef81a2f264341827063d9ffc1d29075c41967066f419e1062e82f41f2e302548420106dd8ba818fe09f0629c19dffc2a01fa112e432003e17841fa87bc068b4196907cc32a50c24106e77f1c1f7f4e51018be5b7069e01d3c076f217699281a64c31b04017a0683c1931064b43b654a0195da63a04043242a527430a0449400ef07a07c9cb9c18a1774077901b7206f901a76003b85b4e9c18bf07907c981f7c482061c42c41d2716b07cc000ed07ded107807c95ec41a2223723607e945b0f7ba00c6433041d631402a5d5c15c0369d40100da9540400e83059ce8418b97ac067f41cc1f2023223107e80a4fe7b50758c1f2c064e41f7007ca8181d00875240418f1063b0579dbc4069a1ea418f407bedbca631090418ff75da63a040079ac1da90610038c97e9529430a041870c64310904f643c10b0418ec07bd01e6d060f800bf06a07bdc1e32075a01d22073b9f8018f45e606ec81f6707c8418e47e5060a818e9063adf99f9c3710ca01065f400bd06807bd5e8419f222722607dd402a5d04137513b07c803101d65073fc1ceb7bd57b063c578c19e306ebc025d0cc107d8c1efd06381f841826063944c418e77e3002e8afc183d073c41cf3065fdb881efc074c5e941aa7 0x41ff9076c03a01f75a95c53b041da9061841d7f2c7076841f70064d8192207b8c1e310788418e8063baa570c6c106a9818c025d48c16e86e606fd418ed064e1de4192e651c30b0550b0c6c1429510a04192f07fac01bc0e107db8707e9b2a54c641060e819a65f5064925698ca8106f8c1939063ec0318c4c1077e01ab8063e41a7407d9c19270600f3006e02f41f6a0c1fa2060dc1e3300c632304196a078981f65063dc01300bb066841f681c3e9dbdfc41ba3127ca95429041b2a067981e2806f881bba272077f83ca97429041f707ec6ef6ee0b66e9063c41db7077cc1ae706abc186d078cc1e2f063e41ae90659c1ebb07d881961004b41f6512406ca01e2606ee01ae0065f81f79125075e151d8ca81078c41ae7081db5075bc1c396e606fcc0065e81ae407cfc1e2c06590012a0b5065ec1f62441f761220097547041d74076e8981dc0f07eddf07439fb40215090176c7ad527631a047065d0197662d07cedf07499e1840659819600f662c54da73a0553698e81078801819ac49118000769c1e250780076320044899a50f800fa07db81db3769202879143c86e82b001a70f907db41e7c543760b04010c800177f076c1d9850a1d82e950a01079c41da70758419331b66b807ec82a1d841aaf06ad5dfe4cb182c1061e81fb57fe003f1ed029c1f34068c41a35065a41da5074fc1931))) (cond (Nat.blt j 34) (cond (Nat.blt j 33) 0x590f282c1fa6430905e8819e0005f0196c13d00884e5b5141fb307bb01dbc075d01d36953ca0b058d41b3b06cf419ed95ca63a041b6e16b06ae81f6676c181937065a16c85ccfc8fccf9c1f3406bb003e98d413e8066f4fd801c7f4a181fe70a2ed7a41de2ca9530904187b076e41f610678c19e507ea832c19673ef3f03f13ec079ac1af506bdc1afb068bc2e5506013ec567011e0a06916600207798008282e0041f707d9800c292c0020a4b401f40f907e9819bf7c1fbe3c18730799c1db1066ec507ee827ad06fe41be53e90798c1aef070ec1e7306406ca401f30f807e94407ee41dfe781fbd061c81db0066e99cd94aaca97539051c002e5d5017b213d007c05a9b07ee81e770a0981dbd1b00f507e89642c065981de100954360419ba0097437048c819290d8b41ff00097427041ff14a86b30b37f8063d4186107dec1ab24ab007b03c41f7e5c1fb6061ac1da90c1ffc0709c4e0196b067cc1aeb56b078ad9530c6c1007a83bc1f7c541fb4061a419b5203079a41e65073066843b655201007a131820789c1ae706a8c1ae30a2901f7622c0ed07de81fb2381867066cc1931060b41c2b064d9bbc196712233a064a41bc01e75e30ec07de5207ec402a54d41078e41bf32a3079b41ffc076cc1865066c4ea62c31b041bb806ee8196477e064f43969970c6c13ab0078ce22707eb41e6a 0x10773c1ffc2fb06a10906be43068c41f370789c1df30768419f96eb072e51e4187c0a1d01ab1061a0fb8193a85da74a0428ad0778818f307fdc1fac067a81b38007881d41a0025d508118c07fe41f3c076b81dfa065901a3272706be9ded489ba01e24068c01ff5101c3643b0a1c5aca6430907f190c2410ea067e00071078841a2d07fc8907fd8bd41f39076ad8a40329cdc107de90e01f7643906cb019fa43a1f8006f01b81bc707fd01f37076a41e2706280021d50414fb0c1a287216e1775421760b041fa57f80af006e48fc1b0187d060e4407fc41f3407699f07cb01dfca97c60b0419ed7720a1b1ff90865c2c17f5008f06d81a5c07c9c1e35077dc1de3076bdaa41b7766506adc1a29075fc1ae71790768dbf115ee009753204d825cf282c107e8418f31018787f2007543105085cc2c15286b8001901b7206891a901d7a075f9bdd7a4cf01f7e071f028610a18c1d6c06baa1729928152617b1819f5067cc81eb7bb421ca0b0401d0848107642180509d9328ca813fc07d9c1aff01e3e993e8ec10c1f654243f801c067b819ec1e47b40be301e20217430a065f710a814210191a6076cc1aa7169075fc28bc3002a5d541101f72954a63b0402990d410619c1ae0006895076bc1aa31650778c1b6307bcc8063841c6b061b5dd8282c1c8841865975a64b0419ac215430a0699084241) (cond (Nat.blt j 35) 0x429630638c182e0a0060a84a42067ec1e7606b887881801844a81a380170b01fe065a01a2713e07e847841ae1007f42ac2c1607fa028313818e11428ab0a1b41ab43c2068a1fac1fa6064f018e05401fc0ab0aa2a2615582bc283010286c73a06accd06380a079dc80a2c12941b2f07f9c1e3f0639c1fa506df58a81e65065841ef100ea9740418390719803b69d81062e018230638dfc81938007e42a09fc2b029d3141b2c0a2b428bb6292818bd181e70079981e3c00a95450428c19f2066f80255088107df81eec7ea076f018b2066a419b57e3066a9d2548681066ac19ac066b4027b1f50a40a33c2a18946062e403150c41079ac01950c41079b81873079801e367f7066b41f7a07ba01db87b8062b819ae7bf00974230421760669019ec7bc0a2f01973066b8197c066c000a4281aa8064d419fc062ec007e0a36ae07ebdaa81b250729c826f1c19fb0c1c45d01bff0a1f81f79009652205ef400a12741c2807b9aa01b236ac07eb41ca5185078c5fc828a65fd0f8081f7506dbc19b4064e019f712e07dc46c41ab1002801fc9cdaac1fac0a2957f00310c0c100c4301041bb80679c19f4007a8307d078b5fb81fb56a8064d418b54b5062b01f7307984296e07dc41aad07aec18b4066a818b8064b800c5b1efc010282a0030a0cc00828f3007941ad007ff424fe061066d45a401e4 (cond (Nat.blt j 36) 0x10ef141961064de5d718ec16b50a3a5d06595cc01fb207eb8183b6710618c02e00730ed0c193f06bc428e86f966d064941fad06995cbc196400afc3b01c82064f81af00a39dbe01fe006eb81dfe0a0881963064901a64001d03988e01c41c83ac297c6f6079ec282307fdc28f0701e3700da9700521028a706bb9dd41a6206688192200a943105bd81fbf079f41bb707abc1e7b060d81f2b06bfdae01ca106480197ba64c32b041b7206dc01873063cc18fe060f81973060b400e72ba23406d3c1fff068c01eab089e81a2406becaccc068fc19e6063fc1f2906ed402b90e623306d068bc1eaa06bd87d9707ff81e766a51b7067d0311d073d1d2550a812247ee0a39828bc06afd38c02b706b06ec81bb606881000ad838c1a81ac2ec18235ef6ee07fbc28e800a9531053079f9acca0ba52180428fa07fe4297207ed41f23a52c30b0419bfa65c32b069530cac1749520a042e54860106ae01b680ba7408041e6d06799d298ca81002d42d0ab08981802e4a079a59e04006530305fcd77f5072f819b80a2cc28af068841e7c06ba07a00190c0c10a50c6a01ba9067941fab077a5ea92d4bd9f8019e27f7002d9d2a9701fee07eb018be067c81faa06ea030639820a1cc19626c02a80b51a60ad1f406d8dfd419e001a0b30b42a72216bf07f8028b96300096316041fb50a2c25d4842410c1e62 0x1003099063127003250062b800c41351230032a10659400ca06aac00c2e1906588008bf400846c488058855b322104bc19bb6b606ef448c1a3a061bc010292b0050a4900142cd3069a001120758c00c2c11065880090074fc00c4a0286000207adc01222091261232733cd0ac4ab067942070b1a981cfa073f028600a3f42923635061f81a64064dc4064d9abc0122342ace302b04941ab5141a63753960b043064d1ab4575ca63a041a3f0a0f4026f184122242a0193306eb03b43cc283c0f0064e81a7a004189b8c34a2f4121202a0da028f80a3e81ab106ed41af333f068f88bc3d43d8ce818610a0ece881a3d068b0012033f060a41a2b061800109b08bc0183f81e360060a6800181b6a0062ee070ac0141c28005077f40141e3e004079c400c1ea400207ecc008287900b983c49801e41ec3cc96ff065941af7064ec81c1e330a0a41ff1141a6b066ac1a75061bc19230ba754804bd03078a828f7ca9f63b041a750619c192a674077ec1fb1003b8b8c8f43c01d866fc101e3007fb8196206bd02069a019a8069c8186c0648019380daddcc81fb407ec0183d6730619802e20ed075))))))

theorem ok : empty (outer blk 37 700 38 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_case3Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 37 700 38 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v837 : CC8.value h 837 = h 3 4 5 := CC8.value_turn h 3 4 5
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1931 : CC8.value h 1931 = h 7 8 11 := CC8.value_turn h 7 8 11
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2237 : CC8.value h 2237 = h 8 11 13 := CC8.value_turn h 8 11 13
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2492 : CC8.value h 2492 = h 9 11 12 := CC8.value_turn h 9 11 12
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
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
        exists_eq_left, v1383]
      cases h 5 6 7 <;> decide
    · revert hr
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2202]
      cases h 8 9 10 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294, v2748]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1691]
      cases h 6 9 11 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2492, v564]
      cases h 9 11 12 <;> cases h 2 3 4 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2492]
      cases h 9 11 12 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 13 14 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291, v3567]
      cases h 1 2 3 <;> cases h 13 14 15 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475]
      cases h 9 10 11 <;> decide
    · revert c9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1931, v837]
      cases h 7 8 11 <;> cases h 3 4 5 <;> decide
    · revert c10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1931]
      cases h 7 8 11 <;> decide
    · revert c11
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2237]
      cases h 8 11 13 <;> decide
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,false)],[(3038,true)],[(291,false),(3567,false)],[(291,false)],[(2475,true)],[(1931,false),(837,false)],[(1931,false)],[(2237,false)]]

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
  (cond (Nat.blt j 18) (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1001b03b6d4601004802ea54601001fc2ea14601003f02ea50601001ec2ea1060101a0765418040601d94c601003d02ea48601001cc2ea0860101207652180400720ee0ba98080400ec0ba970804006b0ba85080400690ba84080400670ba83080400650ba82080400e20ba9108040000002f041d944201001f403fb70410030740033000818c0000009f041dc03b72d41001d403b72941001cc03b72541002c41dc032ea501001980372e08100e06400dba840403803ee610100c06000db9840402c036a600100900ca9820401c032a60010027001028002ea61010000000fc107d00ba9820406c03b71d4101900edc730402c0372dc8100900dba7104007300ba97604007100ba97404006f00ba97204007010036e1d41001b800003fc100db87304006b00cb87104006900ba8720401003b7194100000017c100edc6304006514032e5941002280062000008f04032e58c100220079800ba9620402402e9d9c100900c97610401c02a5d8410064c02e1d9410044402e1d8c100000003c1000001f040261d8c100800ba9540402402e1d5c100400ba94604000000cf0402ea51010000003bc100b8747040000006f0402e588c101400932110404801cc8541010007321104038018c854100c006321304028018c8441008005321104018010c84c1004004321104000000bf0400c840c1 0x49c7f10c8641009bfb10c8641009b438e610c8641009afd90c8641009a7990c86410099f950c864100995950c8641007a3fb7182410079bb7298241007a4793b7258241007afb6a58241007a7b2a58241007d08845972e1d8241006f3b7194241006ebb7190241006e3b71cc241006dbb718c241006d3b710c241006cbb7108241006c3b7184241007d06d32e584241006d72a584241006abb7144241006a3b71042410069bb70c424100693b7084241007f7f8c84241007efb4c84241007e41de60c84241007df9cc84241007d7d8c84241007cf98c84241007c794c84241007bd94c84241007b7d0c84241007af90c84241007a710c842410079d90c842410079550c84241004ac3fae6201004a83faa6201004a03f6a6201004983b6a6201004903b2a620100488372a6201004805f03eea6201003f85e83aea6201003883fb6d601003e85d82ea61601005d02ea5d601002f03fb6d201003d05c02ea61201005b82ea5d201005b02ea55201003ac2ea15201003b05a02ea60e01005982ea5ce01005902ea54e010038c2ea14e01005802ea50e01002fc2ea10e01001f81d950e01002f84e82ea60a01004e02ea5ca01002803b6d4a01004d02ea54a01002cc2ea14a01004c02ea50a01002bc2ea10a01004b02ea4ca01002ac2ea0ca01001a81d94ca01002a84982ea60601004902ea5c601) (cond (Nat.blt j 3) 0x40337eda9769040335eca97690403342f4fed87690403322a22fcedc87690403302baeda876904032e2b8eca876904032c2b6dca87690402f4fedc6590402f2edca6590402f52f0edc96590402eefedc6490402ecedca6490402ef2eaedc96490402f1eda96490402fc32926dcb876490402e4edc7549040325269cb875490402e0edc65490402befedc6390402bcedca6390402bf2baedc96390402e1eca96390402ec2f923dcb876390402b4edca5390402b2edc75390402b0edc65390402aefedc4390402acedc74390402aaedc64390402a8edca6290402ab2a6edc96290402ba2e722bcb876290402a2edc65290402a0edc642904027efedc61904027cedca61904027f27aedc96190402a1eda961904027feca96190402aa2b71fbcb87619040272edc6519040270fedc41904026eedca41904026cedc741904026aedc6419040268edc7319040266edc6319040264edc7219040262edc62190402a6266cb9621904026f1e5cb8621904023cedc42190402b523aedc32190402b3131d9832190402b112fc9832190402affe732190402aded732190402ab1b8cb732190402a9ca732190402a7c9732190402a5b9732190402a3fe632190402a1ed6321904027fdc6321904027d22ba96321904027bfe53219040279c953219040277e653219040275fe43219040273ed43219040 0x10078d2c54c9d86c1007852bd0c9d86c100ed10dd9468100ec909d9468100ec12a4c9d946810059d4dd906810059549d906810058d28cc9d90681005c551d8c681005bd49d8c681005b509d8c681011ed0c9946c1011e54c9906c1011dd0c9906c1011d54c98c6c1011cd0c98c6c100da663508281011bcc87182c100d96630c828100d8e63104281011a4c86982c100ade152582c100aee10e582c100ae6106582c100bb6086582c1010fcc86582c100ba60a59028100b9e0a5cc28100abe1258c28100b8e0a58c28100b860a50c28100ac60e54828100a861658428100a961258428100ae60a4c4281007cd50dd82c1007c54c9d82c1007bd0c9d82c1007b5505d82c1007ad4c5d82c1007a50c5d82c10079d485d82c100795085d82c10078cfecc85d82c100c810dd9428100bf8c9d9428100bf0c5d9428100be885d94281002c4c5d90281002bc85d90281002f551d8c281002ed49d8c281002e509d8c281002dd45d8c281002d505d8c281002cc85d8c281003cd51d84281003c54dd84281003bd0dd84281003b549d84281003ad09d84281003a4c9d842810039d45d8428100eccc85942c100ec4c85902c100ebcc85502c100ccbfb729a4100cd4cc3fb725a4100cdccbbb72a5a4100cc0cb3fb71da4100ccbfb69da4100cc0ca3b729da4100cb87b7fae9da4100ce4c93b725da41)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x6e31d0a81011d6631d0a81011ce63190a81013c6e328ca81013bee324ca81013b6e31cca81011ae631cca81013a6e318ca810119e6318ca81011966310ca810109e15258ac1010ae125d4a81010c60e5d4a8101086165d0a81010b60e550a8100ff6165cca8101086125cca81015961e58ca8100fde1658ca8100fee1258ca8100fe61254ca8100ffe0e54ca8100fbe1650ca81009b551d8ca810109e60b186c1015e6ccb186c1015de8cb186c1015d64cb186c1015cdccb186c1015c50cb186c1013f6a5b146c1013eea5b106c100eee617106c100fd660b106c1013d6a5b0c6c101096631d0681011e2eb18c681013ae5b18c68100ffe631c868100ff663108681014ee4ca986c1014e60ca986c1014ddcca986c1014d54ca986c1014cd0ca986c1014c4ca99068100dfe152586c100df614e586c100e8610e586c100de614a586c100df610a586c101494e8e0ca586c10148dcca586c1014854ca586c1013fd0ca586c100ea60a5d468100e9e0a59468100da6165d068100e8e0a5d068100e860a590681013ccca59068100df60a550681013bcca55068100cf6165cc68100d86125cc68100dd60a5cc68100cde1658c68100cee1258c68100dbe0a58c68100cde1254c68100dae0a54c68100da60a50c68100cae165c868100cbe125c868100c9e165886810079d50dd86c100795509d86c1 0x406a6dc9e63b0406a4dc7e63b0406a2dc4e63b0406a0dc6e53b04067edcae43b04067cdc9e43b04067adc7e43b040678dc6e43b04062eb97dc3b0406ab987dc3b040563984dc3b0406a7987d43b040665b8dca3a040663b8dc73a040661b8da73a040620b9d753a04063db8d753a0405f8badc43a040639b8dc43a0405f0ba7c63b040664b97c63b04067f5e3b87c63b0405e1b85c63b040523985c63b0405beb75c63b0405bbb84c63b040523984c63b0405b8b74c63b0406715b5b87c53b04066f5b3b87c43b040661987c43b0405afb8ca73a0405adb8c973a0404fd98c753a0404fb98c653a0405a7b8ca43a0405a5b8c743a0404f598c743a0405a1b8c643a0404f198c643a0404e1854963b0404e5849753a0404e3849653a0404bb859743a040625879643a0404b7859643a0405eadc7e32b0405e8dc6e32b0405e6dc4e32b0402e9b4dc82a0405b9b8da72a0405b7b8d752a0405b5b8d742a0405b3b8d542a0404e198d542a0404bf98dc32a0404bd98d432a0405f753bb87c62b04047d985c62b040537b84c62b04047f984c62b0405b5a96c42b040475985c42b0405eb52fb87c32b040566a87c32b0405bb987c32b0405aba96c32b040527b85c32b040469985c32b040524b75c32b04046b984c32b0404ffb8ca72a04047d98c752a04047b98c652a0404f9b8c942a0404f7) (cond (Nat.blt j 7) 0x407fd761b8ca97a0404f72bf9ac101eef727f9ac101ee371ff9ac101ee99dee9ff9ac101f96e5ff9ac101f91fc6e1ff9ac10041c03b298410037a70027a801ef9faddfee1f71ac101ef1fa5cb6e1f29ac101e93b73d96c10199eebfb568101996ebfb16810198eebf9d68101986ebf5d68101deb72b996c101de3727996c101ddb71f996c101daee372968101da6e372568101d9ee36a568101c9ae771d68101d8ee371d68101d86e369d68101cfee365d68101bdae9f196c101daae5f196c101e95ba6e1f196c101b9ee329d68101b96e325d68101df1dfe1eea568101cebb73d92c1017f6ebf5d28101cdb71bb52c101cd372b992c101ccb727992c101cc371f992c101cbb71f952c101cb371b952c101d8661f712c101bfee17592c101bf6e372928101beee37252810109ed772128101ae2e771d28101bd6e371d28101bcee369d28101bc6e365d28101ac2e771528101bb6e365528101aa2eb5d528101aaae75d528101b9ee35d5281016fe635d5281019f2e9f192c101bc2e5f192c101cad9bee1f192c101bf661f192c1019aee17192c1016b6617192c1019a2dd7192c101c85996e1f152c10198ee329d28101986e325d281018fee3295281018f6e31d528101696631d52810198aeb195281018dee3195281015fe6319528101ab3b73d8ec101aab71bb4ec101aa372b98ec1 (cond (Nat.blt j 8) 0x10a04680a153c7220a21fa003a5e9c1caa3190e81a85c64b04c8d400dc63505ae19a98a07b98d00190c0c1087430804b0a35246f60854218042842e9c86017a2368974c32b069d30cac100a7426056dda739a4c652a06a5f196c12e9521630b0425d48601002e8b90ba0a07146043e0ba7428041be9d314ec1280314c8c17775af0fd1b10875428055098c6c1002c82d1d2fc22a2246360084326040214c9814821084201068210e579c3dc6ad9bc21d50e01a75c64b041942e9d4e01752c61b04ffda94214c8201432610b0400aa084320804a2c884d0fb74280402e9d1810fb754804ff9d0b186c10ba4328047d96e99f293194e810e9532610b049001fc284ba588d3c5af5ac59b421d0ca010854328043948969d318ec1754d63b05ac43fa9d2010ba75480421d4ca01a75e63b04056a53a07800dc645059956d55fd5d43cc1d9042013f607642080401d90c01076430805062f6730ba7328059a0021d0d016656fda73c41b049b94e021cc42010b51f5531640b0421d4c601a75c43b042e9d4a013e9085210805a892f05e9d718ca81014e94a81a16d89b18e96a85e01d8c4201669972c31b0421c8420167d076432805588490a8021d08601421630b0406adbafed7a0406abbafec7a0406a9bafdc7a04006096e3f71e810018237b7b8dca7a04006085ed6e3725e8101ffdecee36a5e81 0x100fe645052e44ac3ac01346a47f26dd0fc06d06e141bdc999d9a881c0d881c430a407b4ba0f8a8c742a058bc06241326740ec06d6a023a6b672464db83f1a0fa0f17640700f07f23b807262a531630b0489541770e50666270f50196a07ee0695c3e0de0a98a801f81fc253876c7603740b2234703d01842c07a8012f58ddcdad707f0e6244943cff99086416ae1a62323682ba3724a6ed7421905285a8d98c03f5d08117c0aea54d73b04897997dd2c10a713ca4c753a047f75d798ec1478134180389dc3f7296010ee180329d44144aa47e402e9d5014764740790ba54280695318ec10a44fe6bc2ae17a004848158dc7eca9c59c9c43ad107307206c6bfe654219042844ca5d318ec1283ee5d2013004a547507e0650a0003f03fb6620166b7b9060c03f7262010e40fdca48043f72a2010e0762061943fb5d6010b70fdc748043f71d601301f8d38f00fb97404926a2640740620630640ab10227a62a47c46c075701dc026900c6535044e07b04d84003c429c1901dc19518dd5318ec16e8065072066003bc1869d718ec10975438041d1aac1941b81b01c1b955069003b0ca076be67062e1f463a2094c2ad4b1bf8a0aa2deb0dc8d397901c8f130a75c32b0504405ac0ea1ac1686b86285f25e816613c07546a0760780a76a667a6ea0796e06be77622207b2e85b207c13027007d07e07f)))) (cond (Nat.blt j 13) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x1502804e03f40173635062a01e81e418a607c13b1420fd6b10fe77342d42b061a4183d541e135c6001e1b8818300629c1e418a507b108c82ac8e1fc01dc20613018c5019d45c418a4062981e08ddfbc1d81e81ddb84182f0aa23113b0fed978041e04e1ee83fb6960139ad4d94498400fdc74041e41e84c9f31ac01ec64f20a697d752a04067016c062841ccb6b23621233660bc3601282323a80750726bc060a82948b03f724a010666af00c9721043ee5ca011c413f70784e8cbd53bd3852f5aad9fc3acec4df41a1ba4526d17b3ad23d6bd4b9337067d54e73b045b8006e56f58eacebc9adddc066a16606d3a206115ab0d80cf02d83f4413c646f8e80bc93b12f92e9aa19f03a0eb8de8195b9bf99486411772394b5754e63b041885b8066716306a076210805aa0ce03e4cf02c81a84a9c0770058058588c031d90010ea159f99a18f98f13803b03f43c0e91cd8626e33e7782c3dcc4be136243a4013e62113f0681272211bd11cb59f599d8f46ed2fc3ac3b43f1cd5ccdbeccf4af5fac56271a52e500875440460e50f320e996c03d52f03d07122622004f18bd7fc4f4190198494a0e700ec64305ca99e99918e86e12f03a03a43a83e5cc83b1cc1be0ce821cc82017e7623542640b04680b802954c9902c10e00ee0ce856ac3c12dc3bea31d4a810fc5fc004dd9e499ddbff90c82410ed 0x163c01af55bc039d900100e643504039d0d41107c03ac03f98d41e6fdc4a045992f1ff0ee001f500b9744042e5cc201642e50ca017e27fe63ea94c73b04585fa418a9942c61b0402676eb7a917000ab818380659c1965062c8187e061a00325c4410a400c9741041b40371d1416c06bc1ea2b006e3aa5f14ec1009743405ee9ca84c9b9068818a84a66e00b862612c097531804215042016bc5682ba007941c8aac3b9cd418a30fe2a51ad060bc3f71c6010fdc728043bee7f71e811a6063483f710a010fdc438048061c1f0640b97438054cc584472d00c7321044a97c63b05ebdbfd7f449001bc0f72f21c3b44d02e5cca010b97548057983f9e980141833ca97219058066adc982e5cc601a97dc3b0402756418377310dc8c0310c8411350f40b616d006ce5d370ec12e61330784641287aa01ad46c5ec421d04201241bdbd8ea8481bf0031d08410b97428072a5d0641974c61b0418a8060f0182e7a47280cdf0b800310c80107112101be058e5f0c82810ab0ff12a01f90010840413790874208054e003710dc100dc42705bc9ea0390031c84417fd0b9721806a5f0cac1006809989805a1fa8031d04415370b9741806a5f192c1060b5fc65cb106c100d97510420fb189e4013600421000509c8428100874240401760f677e0b1974d32b044b8017463607d13c0fe6b20ff77442e061a96) (cond (Nat.blt j 12) 0x4fdc1a661f1060d5e94b8decd79c18234654ab063ccdd5cbd7061fcab581fe72b5e547901ca0998032a5c4100dc9740419bb063d018e6062f818b87727667327226fc5645621f3064880329cc413677cdc5ec519440c8805f0187b7a11ff729641a04026173f073321009814f818fe00ca74106a31d0e811a6749653a05d0a586c1749632a05ccc0318c8c1061a8a8015084201754962b046f84d05ac9a86fdf9006f92376bb13e4110d8fd1ed33657a5061bc7d1cd420142f6062c01a01ac07392356b913c00dc971043cdde90a10b90a87c018ee1a41eb778ed972190418e318efcab4aac031d09c111fb1fb8f8818be06081dc1be8019500c15af277087540805189bd006f122f2481361ec0a572d34072022e2071351bb5a272c311e1df0031cc801a84dc3b0471a43d9e1b0609097418e4008ac193e134061d4186d065803fb656010bb1301f41310fdc918042fc3f7252010fdc95805ddc18e50b50b42e71600636993b357b47115dd4cf403710d4100dc735045cc5f48469518b59c6a5370ec11747fc062f150088cba4b8d53af5771a543d0a743f5b943168912e7f992811fa441a0e62a66ea94e73b045c5fe418b948022042a42e46a146dc5c16995e1d89cd91a255318ec143377f0bb325323231b9fdc4a04bc8d56e3802550881062d401fc62446032019df018224643ba7ee4e0 0x5c8c9a007722b026d7be76e7345ae46a105065b875b01e9176061f9fb99d8ca59028106e066cd026b3bb0639c02ae2721ba1b9743b1eb0db947bc77c7667325ac00c9722040325cc81200325d481065a56ace3f70087326045c0a266729651a05efcbbea3194e810c8a418625ac2fea8c943a04072a00c974205e9decc18692281ed06a06d06e22b1b822c532960b07994c824174c953a04ac800619598d9941977a8c932a06a318ca813a1062bc027e33e061c018227e066a4f8064729631a0419a123b239a8c642a048ec027b77933b23f1a712e2651a24b73611021b6061b46c1fa5aec8e83e88e43ec6ec18f5009e9de0d8018b61fc33a1fa1ab0fd754804077c27877617f33e7ea23c1a41377be46e22f100210c8c15ff627008543605eb1ee0af0dc069818341e81e701de49d44d1eec5f1dcccd48e47d837b700c6327046ec07772732710fdc738048d88e05e44c5ee11b070ddc0cc87cd1a08a4788ce08f05f92e85c85d1fd02c418eca97d63b042dc02705207ea061a212e9ce816bb1e701dc89b85a45d83f728e01176235062dc86f15c5d019819c19aa19dacd32d3330a24a73f91271705e112c12b1ef7b32634674630fb8428046f088d7c9791eb9e892d0f881b9281fb0790bf84a0dc003b6554127d4afd54e63b04cf9ad96e81862a8d542a053c4193f01ca89a01d90c601224)) (cond (Nat.blt j 15) (cond (Nat.blt j 14) 0x10b854180551cc42817266aafe63109042e10420142a84c731a04032406088f925d298ac106900a97450472e02a3173942a61b04193d062ee506982c137682c941a054d4601ea9fc03f720a012aa2960722d1fe5d2986c10ab72467c3402e0c901342e084201360b1d068137101e90be9fa83f720e01064e418003f729017a877006089ec81a3b00ca83204b8d6fc7f1de492a297a643a04d0c97328051d5aea97419059c83ee0ca010b8320804c9d042812e9fe641090402ef2ed77f068c87d1dc5d9caedee5faceb421f80694d426e0629c07782ee069f0bb1df81a311f37707a200a965305d94ae5eddfdc3f7216010fdc848042a4e0c97438061725d2813b563b0b84328061325ce8147ba97e63b05ef0ca8784ca53a056c49abaa5d4e410c9754804cac3ee152010b8542804ae5594183f00af9ed8c91cf80329d5812eb7b3061a49900974a63b06a5f992c10c743280418730018fc1dd99cf83f6a0e01064c4a95cc49fc7801ac6fc6c8408a73b07201cc06f89f8a800325d0c10756c07762b47e473a064d96d16c8196477427146e1ed2c5e818a27f2181cc1970270da9e43b0418eb01dd0ac4ac818f4067943fb6a201063ec9e46e86e429c1903bc1809d4423f06b26e06ac021b846123b176061fdfbccb418a57fd631061b50bd2bc5dc193d7792f743763b23826617b2674f962f 0x5db802e610411be061ec1dc182f06376f06184ca73a059e9cc6982c144192d0a706562962b006532305bb025d086010ca74280402e10901330741a60b042bc500b8545054e42e148601215430a04006090c9840ca751804fac01d5044107a00e8c186d0658dd5298ec1753a60b04ba90854c2c1001821c97e63b0725398ec15f30dc9428053429731a04006aa0de81b2806090182e0ae0619018018a455fc8d981a0da0193a067a00372d481067b40372d0810dc974804325d06010c9742806d725d2814600b54328042b148d9a549c372152014996382c1ac37210601007410304010c4081971a60b04682c971a04346d5ab84c932a041c437700018e90635e76ef0b842180407f31466a720184006bd8d99fca5ce982c168d00a961305a8818a64b02cbd8372086010fec82805499c218730a0721398ec118463c01fac1b41eed325ce817660dc84280402d0c9010b42108058dc006ba8ce802a58cc1677061ed294183137f00a973504d6202ea931a60b05143957782c931a061324c681703fb21201065a321798ec12ba0b8532804837c01ef4cb4ccc1ae133155b0690686803fb290100feca60403fa99417be00fdca2041a7265e9c18ef060e4182d7f97e97e32342fb5f70637b140a0a90660673fb2386a10680694e3973a61b04182406f37206a5fa2b3975a63b041acdd42e150201) (cond (Nat.blt j 16) 0x53b929905124402a5cdc1063e5ba519c3724ca0100ec93504c67b07474a632a04e941d0029d4c41063c53b55298ca8136718409381190df81f4013d00b8524056b0484195ce83d003fb06ea418e50e1066ec010840c10710754bc5aa0730740003b18c4107cc9e632a058edced00fc3803f60648018744e000a743505afc19b5743a60b05d0e986c100a74330418a674a653a04187347300ec97505d88ef818ba065bb1d398ec107200e6535041ca9d398ec14756613f9731dcfea7a053b8ff12e98b12f002950dc10f0067dc8650c281ea5f63b0437248601c9ea52a05486982c17d2a10b0d9819403e35bb661064a41bba001af23e406dc9cd818ae0aa063b81862068c81b01a3806d0c1ed980196206763a7ea6ae0a8b4ca73a042980068e0f881b70061b0f8018ac0a8734402edbf8192252c061d83d83ed5d818b8487bc1864063b01f419a206181af02902e10820149aac8742a61b041828b5ca74a0419b506d56f0cdbe5cf186c122242057072e0ca002d4f7c03ba063f0fc14a108866fc1f25798ec10b300ee81b683b806290281bd818fa061b83b95b818b0063901d5ac0197a060e01aeb3c8afb69d0e413fb52156b6ef7292c150c420156810fd1491d4e986c108531080400f50a2425310a05aa00068a4ecc1b613b1060f418670e70ec567062a4fdc18bd06e6a9065cc02a580c1 (cond (Nat.blt j 17) 0x4192b469139063a419252904266250c1a370669d39771bf92c177673a0689019f606bd15c819302386a64ae16f062f0fbc4dc34b0001b7646906fdc1939064a5090fd01973124765063f45f418e14350639dc0648c1a295f517816d1d2bdd6990e81152b0fb4316d09490f30848edc046706dd018e569c0689ca9d2a5dc5dac2f9f001aa2062e0ed5d52982c1011881978064a9da81aee16906a8000648c1bf1064cdcfd7bc59c5c8fb9800a9643057f0ff41c2212f060e8ecc46401950cc1069f5c20599a2a176500b975304006fb418374fd0ae008754005fe1cc08062c140b97538045882d13e5d9c043c43a063980372a1c106de8cfc18eb06df98062cd09c18ef063d41925064e41965067ec1aa9064dd3e4d13717f97a654a044f4b88ee41920067d81a74067c91f8ea4fd325f992c1d97e64b065d6992c10075423065ca986c13fdb5d972a051c85d04bc2d4842010f0528741a07217992c10dc852804006cf10bc1bbd42d064ac19390ea72b062b4032e9c41067b8a0974328042e9d0e0126c5e20699819e47b26fa47e065816c91b84ec4c04c5cd9cc028c40f906090c950428137c6fd102e150e01140429064cc19e90629d3ad1bc989d46982c1754a61b050c9442c1338010941bb3423062d41b680fec9880418ee0ea061f0fc03c8fc818b8064b819e406289dd82ac18a6061 0x40065d92d09c01938471066c95d01a38068e819640feca58054dc3c508cedc19e94f922c3f75ab0e8190d4ec83ca754390418223af3b0001bf962500ba842055c2a31d52814354e13e15390019704ae46b066b15d0fa02b41b6413473200196f4ad06547506bdc5f41cae06adc18b506dada46a066ad5b50b87068c418fd06af41a794f31418c8b48991dc1ae13af43406c9cf8018ad2f172572306d9c1b6332a1718ec13e61e717b42e4e22ae06ca2a5718ec17ef06e86a31cca815ae5344e60be3bb46c430001a71ca9e63b04186c06d9001777c1af146f509a7c632a05bb82943701a6e064b81bfd06cd8f95c86582c10019664a4070c003258cc172106cf41ca44600668558d09018a5223225a84c63b041b781bd218430a05f9d497b250c24100196147f16f5c1ae9467310f0197d53f3ba069c569f71bf8ec1067b018be06ac01aa467e3c1b3e63e06dd019764e4214a8c652a04888f890f021d4860143aa75c62b0422fb06bd47f8eec196946501f91f881b6806d92a130cac13b31323b76ff5313ffd75e32b050e000659f2a78cac1219630a041b69011d01a7e071c41ab006ab81aaa06ab17c03fb10e01dc6f43b047a7b108424166d0c1a3f0629418e3008721204406d980069e41b2d061dcea29f190e8110ff418f606f9401ef0096320043fb2a20106c9f2a790ec1011ac1bf9))))) (cond (Nat.blt j 27) (cond (Nat.blt j 22) (cond (Nat.blt j 20) (cond (Nat.blt j 19) 0x41b663bb06989390a06e82a5718ac109521080402614c4106dfc186d007543604186a42b77a0953208047981bb52ba101a35430431e64320904ad94cb1d7992c14254b7001870061c818384aa1fb4b46bc3ed013cc186706906e9d4fcb06d9c025d4c81009752204ab4cd41863065d4025d0c010dc94380450fec9580549003b251411bc06a86a1710ec16a406e88dc1d881a2a061b00067bd3acea81a311330ea068f58edb841ba94604a2061a654b186c1068a01ae24234600044b3975c63b040325d54146e069c40067d019a47e47ea7e806e909811b54f1d6590e812ed0019e8066993901a68065d03fb292013a2068a5add1fc1a2b4a00678568d1911998ec4070e81b7306cf41b3742b43d3e54604ad067c4197b5e52a823b2a72ab067e43e0ab14a53cd1a693254e81a75c93b05f8d1a00066881c284e047d066f96811841a64069981970389f0c9019642d15640fe6342530084320050bd0dd28402e1510146006df03c93d0ef55a0b817881b3a5024f00f323706aa819f4063a8183454406ed018ec7f802a31d4e8138182c060a8ee8210c42014e3062ef15398ec17fea8c542a041baf00197a4b8070809068f11d419b65784396304324351402a10dc1001b2e4b6068e8be81a3c1281f12e562c542d41b7013c72eb5dc94a04182f165067ad99cfe41b336692818277351a40fd4eb 0x1001a3f0739c2e401d8c80152206e913a52880329ccc174c632a04bf97881bb206ca0df01920014d419f95370679c2941d42ac3bd3fc1ba122706e9c1abd06aec1ab9441ab753152d52b529521253d01a355f74b84ba43947f06ec4dec56e9278573468081a6d062c418af7af4a70019f8068e94d8fd41a7c4bc0bc4694f3068d17d92dd2e402e9d1014b257b4b34796e94bc7a30a84328052b09bcac929180a40019f55334f0068c52d478c0150c9015f8b5dc74a04be44c3b1d08641163001a3352f3ee069d5c8c1d2c06b9418a306ee449b29d086411cc069915d1206bb11fd2825d7192c14a042a06e84187f0ba532804ec297190e816e377d00d6435043ee14e014e05a9565439001a2c067a94a19d0f9c1a6e6fc4e44b206bd81a665a44b3062a01ae406ca073ee06ed0eb41be6067c01bb82a156e36c3f077e4af4bf43b062992f80068ac1ba752706aad9cc1ecf981a6d6fb0bf4ef06dc41b7706454f06eac1bad34c081af50699568c18a706b8c63ed06ecc1be5067bca815b4fbd2b8052606af01bb0a95c64b043068ed5ac906b8d1d8025d50c147606de11dc44e60018ab061f50f0021cc80106f80000a87510402a5d4c1090e01c2106ef418ef7fd76f0659c1afb013f81ab406ea01cfb326062981a34a8c654a041abb46e061b4977106206eec006df01a204fc0700b4) (cond (Nat.blt j 21) 0x1a7c943a0498c18a13624fe4e5520015f01aa026c13406f995903c10ec1ae2770538201ce113217b06ab81a6c06893b29c8641073c81c2b06ff42e9c82012feec9721905ca584281061e01aba56206dc149db915aa9cf186c1ca7e63b054a09c00069e41a375750e943406af41abf12d06efc995f0086320044a41c32070c0032a4cc1140190c8c14ab4fc06d801ab012b4fd06c801b726a212667ea93c41b05ee41c750719d4ec19671700668f25f90ec1062a80069cc1a3156f069850b81ab500c6320054d81bb852b069b18b93bd04a906d801ab052806dc0182a316d003194d01063ed3d054b416c0c94bd063cce4bf523063c5491fa5efc1a3bec97439054d80069bd5ad0a81ab1071ac1c25064d41867068e4ccd4d5fc7b25d4e414f07b80f0001a6d068ad5a54981a676294ea42806abc1ab1073814af2a5d0e414ac0c1c2206191ed8cc018ec7b44ff06f9aa1718ac1001a6a068a159948c1a6442506ab2a1318ac14b5063ac67b70639c1bfb4fc47f063a539ce83b1d50e41066890b41870070e80068d558c1aa54fd66b068ef71bf96c1070d3f94c4241016981912ad2b000698c1a21073ad4fd3f01a3d5ff4e03fe06a9c3d01bfb52706ea42f5e94b85389ef49981c6306fe42f89e85072d8bec19e35e394c632a041bf6a94c63b0418a3064ac193f0668c193306cd6a4f186c1 0x106457e068ec189591e85cf4b980b5da74a058ac9f4b91dfc06ac56ffda7419055b1e8c7114f405ea00dc655041aff06f9c1cf1018ba9f19528153806e9405e6072995b41abe62c014e188c19372b40178c1ae85e4730576068f96b1e4a306ca9ee16801a418d106ef01988a41b81c66573069a81964064f81b2206be9a911a14a041bba74c61b050d018ef2f62eada7e64b05ea00075b41a3b5a913f070c41c37064d55902b54f857731049c2d0c4201774b4da93a0419314f20a4195940062d842f9660009b48a2d7729281a43c61b04053c064a0480250c420172d07d071c50a4c42811fa060e04b81c345f0549310a04ab802e70ba320805bbc1861001d605b4062c84c88563064d0192e068801af20064103041ae9006510304b8d9c908d7e021d442016efeda751907b69d06415225351a60648419f10648d490150c82016fc7602a5001a275756f906c9d4fbb69cc641472241c681018240d4bc266c13f52d522016ac1a6d53506ba41bab536013c98d819f41ec032a5cc6410d5d040169dbccd8d5c41cfe070a55cc1ab50629d1b54d855390097313050eda9319041b7d07184ca584281016881d2f06a9d68d1881ae977753f56d06984cfc1c3336206b841cfa06ac41c250628d4c84d998c484c9c1bfd2003fb194106fe0018c40c127b06de4ea769f98ec1a72c61b057d6d369ca81)) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x1065dc1ab306e9458d6e4197b062ed6e8de189dea7b5d50641019957b16e818c19e15bb074841ba3a9c643a04006d9d98d4881bab072cc1cb9239075066d44062bc19b30aa5b3329078c818e3b4da92a046e2a4b186c1679070e4ce01aa3001dec660072066c81aba1be181c383cab42d4c42016deb6d76a4e811b43a0123073c9fc14a4c42810a12a1690ca81001aa1082b8506a9c18b1001de61b87ec066a0215082010a106a8c3f4025d0801073c0006be58dd7d01b355b9095432804b99be84cad76a52810b85208041ce80f8529430a04006bd18c81dbe078b57bc1b3000c96130419273206f56670781680f60095320041cec001af162f06aa4025d500100a75400429d50e01072a0372952011a11cf5e8221381c23a53c61b04a154170365743c61b07f990c6417206fa6b200e6545058e400953108041977753c61b040254c8816f5a9c754a041cbe264072e839c1ac00084324061294ca817b3065c401c4065c0187e00197106eeea7195281072904b40101a3ffd7531905ac9ac08f10a50a54c2810bd072c4006ae96d6129d4e810a75328055b8cc55d5bb801950dc1001af85f406ca1d816981a6e5bc4b306ce81c6444025d840106fbc1b23062a418a7070dd6fc1a51dc025d0501254d8025d4501182577177062060fc1a00075f079c196416e0075437055841a31065842 0x106ca19d98f49845d99901af64537fa293c81ea712e06490c66007b66506fb9ff1dc96f9ba8006ec5aadab41a7f076ac19ab06c9c1e7e174070941af9070c41c2f00ba736058843e43dea1758ec106ed4fec0071d01bbe06eb9aa01aec06c919c97f169c2e95020130e201d230b7065943153b4412917006ac41af54c2d81c2b0fc53ba54d63b0406a706de57881be9072a59840071c01b2066e63523916e63c06bb892e9f18c6814e9079f818fb009731404018840c107006f8d8e9fc5d9dafd6cc06a206bf19a8406f814997d01df9073d82e9d4201175759610a059a81bae001c690076100041af8666067f84522a7c641a041df40ba710804006cf59ec4801da606de771bf12c12330f0637070b01c28064c1fd9ea80258408153f075fc3daa718c681074d03e04a18a820f3001b3906ded9dc1e7853606ef4906cfc1b3d073e45113ec1bb5067dc18ed0097322058b41d32067d0a00975200419ff074a57f07ac19f1071001b78078c19d01aee63c073d90c01af8079d54cc1bbaa97c62b041e700678c1b390679c025d91c1060a8afc1e6d0d7e579cd84e067b97a1aa01bb095c643a04006cc99c01ce80076540041b3706ba58dc19e10097530041cf21c1d2aa9c653a06a71d4e81067d97ac1baa0ba0b932080459c85bd7ab00985410425504201579118a4066806b898c0025cc801) (cond (Nat.blt j 25) 0x143f077bea1358ec1002e05819bc7a41b397b10768419630c2e94a584281001bff079dc1e7b6eb201e620669c1941e7d3a800ba6150419aa07b8c1c3007806816a065f84858b9cb019a016056e7a67aa52e060d82e81bf46aa0f806d91ac92981b6e6e05b0065881960075076918e81da00769829d9819ac3cc5068e82a02c7b6a5c64133466b439ed7431906a175d2c1002e02e51b81d62ed75319048ec3840072b81e706e406dc019c1b3e6ac069182d01bf206680197a065e01bee6ae784e83ec18300606c1ebd16466a0620f15f70feda48050cc3f803729081203070fa5f194e815a766001c998c41b3a6a8075883906ac06bf06ce5a9c2068fc1a39066fc1b2b4c1bfd06fd41d61068c4d623061cd8c57cd8dc38c0072a1af81b6a6bd06ac81dbe06ac01dbc06106306ce1a999b46989060a9a5a407adc4f81c24719c19bc5a01bfe12ba73c51b044cc0319048106f990b03cc9bc4a85840372a001a8dc75a05c829f194e8162f13817522e5f32381bd63863b6293264f43f4fe65419058fd7a5d4e586c1227001ca06b665b06cc19f81ba0404ec1de11746fca7c651a044904969d70c6c163a693081d2e001c7d6b377306cb59ed66171215246390ba7518058941b20068906157b41c3606fd0c070801938068d29d30c6c1062dd3b17e616e9d281068d82e144201477067ecd001c78 (cond (Nat.blt j 26) 0x10bb01cb81bf0081c6c070b01be87aa06ab9bac2d01cea076e99fc1bf677401cb41a81ea47ed1418755716c1f261ad071cc2ac2ec30718c1aa70a73208042dc19a4077a19f03a41aa46a20f56ad077901aa21f017401cac3646ac1a01ea25af283f81da72a156f7e772177176d66f67c12f081de51340661266eb070d4012b066a818be069f00728076ddca41981ea05ad203f01da56ff66400ec633041c6a06fc82881c765321ad067916a2a570cac1078c82bc026148411e4078b1db19a99c440c2901d2ca9c621a0418e501aed9d01aa8065c8006aa59bc3b04a01dbb001be47227c1e795a6079dc2d01bea0d5981ca0060d01ca6071918071c019a806a902a81928078a0aa9c651a045bc5c02e54f07f5f941db5073581a6d0ee07f065cd3a41aa7001ebc720444073c81c6200c6434040258c10106a801aae1520789018b0194e45b000739c1eb96fd07aa4e06cfda079d1685ef41e700a006ddcb17d301b79072f41c2706dec371c420100c9603043ac1d6100961000419f807882a719068116756a57b070c46341a6d066ac371d0e01a9dc43a04183b74c610a041db2161329740a04006299894fadcc00066d41f01ec1df9001eae075c9bc00261cc410097637041b32341e6757406da9ae12b01b7407bc5a881e81ee35391018a20b7068f81d6e00854020419752350ad071c41b75 0x4193f6eb01cd486550281a9c642a041e6801dcdee41981d6d069c41d6b06fb5cec1f7006b9c1a77077ec5e2a53186c1074c1b8c1ae268183a6e460a06de81a72068881df452e5f606fd8192a6e13dca5e99ea0aa41e2626e19da0182e102062b9eb91e1347906a9007e9072b529029d04201001881d69069b418f92d2801e2b329410a041aa206db0036400ba75605afc0329d0c106af4031d4d4123f7a626052a01da41be37316bb701d61067ec03190d8107d941ab8075881a6c077c0032a50c10699418e34be06aeca074841cff0768def5c8dcc48ee5cb186c1076e848125ea0788819bc063faa71d0e816fc5250818297a1159d40076d97074f802e614414320b95428041a6423e077980761501d3b068fc1d3977777d278754c61b05ad01df423c069c919d19819280629b5d7992c17ad6ff001bb87262f10fb6ed00a7324041df907ad002a5c8c10f6001ee700c9643041ae6069a83dc1df601ce1ce4c074c419eb07cd9dfc1bb37216e30749c1c77070dc1bf3072941ab91beec6fe4b041ce6061a0207abc1dac6e70a006b89afc9c49d1c881bf601cdc186706adddf4a074bc1bb16ffa97c61b06a5f10ec1a97c42b042fc19aa077c03a01abe6bb66706ac0606d981a6e101b6806e98025c8401a9c632a041e2601ba10e01aaf063e5b9f5d790ec16f0001f3012b6e62a506ab41de3)))) (cond (Nat.blt j 31) (cond (Nat.blt j 29) (cond (Nat.blt j 28) 0x1078980071dded5dc81cb368ac41e69070bddf5c9c18757360a8076b4f1ad0699572c36e6085431804187848d07cadda807b30799c1c2d77b7256ee076941d37073d44b41d21068e4356f146061dc19bb2257190a816f0769771001f2807894480a95d658c68177a071f807af0798c1e770a20769c1c2977756b07a63362f00c975704025d4401952c31b041be84270fe067f81af406cc81bec574001c6d7ab401f81da3768072a4186b72c141a3b34a9c1e3f0dc751805f98371d4a0109b901d7b074b41ceb073dc1be506f841a2f066bc3ec5d81af506b941cef071dddcc9f41dfd62d137067ec1af106cbc1be957101ea01f344a007b07680031d0d41068dc5fc1da107085dbcc9418f372a548732a04407bf41e20077e9bb9aa1d658ca8156a76f56d075a41b69076d5d324ca810629807a3076075ec1bfd76b53f5e700c97470419f83fd0054210054a50c6815b1264078e0077f072075dc1d79069cc1b21754961b05f073801df27ba5e24e0549732a040070f9df1ce41c7a060f1bf46b81aee06f075d01df81670c1afe741cbe7b62f20b95328040077c9de81df613106fd1d89bb01b41d720c27b47306ab6ee6b5075b01cfe073a01bb0068801d1ae0a845001df1779077d44c01b01d7106aac2e5506017b26a96b3075a81cfc071881ce606eb819fe7380726b6ed7543904247e27e 0x41c7d07fa47bde801ca9077a499c1f7a07a95cc6582c10ba731804006081ffc1fac072b0df8a949fc1e700f3077e00258c881069ec1ebb07ad47b11e8b90dd078c5941c214f956f0a0da9e63b04b887a807fd07ea4dec1c777e5073eddbc1ff20064313041b01b3c069883ac1aa2069e198148c1ef0219730a041deb150a58c68107ac98a90cc1bf206709543180418bd2f547407ab54a58c68101cd401508481062e91c407f5071bdef5d9c3a01ded7300779c1d79074dc1d63069ec1b770656750e0679241c330097412041b2006bf81ee0a94c32b0450074215041c2c73009542180418b52ed16307ae54650828102a71d0a81068981ee24f50bc070b8000541020469189cba018b007a804f85e01b34070901c2c1b95b4068f81b7201fad70dc7418043076f01d2c072d01c2806db01e3a0b5410804ae40071d01ef6072a9fa01f7407dc5e941ce6062a1da47e81b3a50031d51410608d2d8187152206c0ba076fc1de106b943720ca0100cb837041a6f36300cb6330402d8c98107ebcc627141a2f06ccc19c1beb069cd2a61771ce814a70ed854806d371ce81071a81e3601efc1ab7521065c50a82d50c6012ae07a901e70078b802e1448100b8522041c66075f01af2068c9cc7182c106f8e1371ce815a20ed8428041ab500371d0a01078c41e2b6b957c5a07a10b54218041c2e2a6) (cond (Nat.blt j 30) 0x1384c81e37078e41b3d07a07b06ba5ff01d3d063fdf801d41d3b06b07c07d0a0ac1fae072ecb9003fb1d4107ad09c01bb0072e01826071981b3e076c9899eb94901ee006aa80150c98106af54897e41ebb3b3073841eb9b4dc93a058f81aea061caa372568107bdd4c96af6a79cec1549210a047e07e40072c818203207e7a4c732a041fae062e59ed3c01aaf001835060d828350a0bc1d7c072c8aecad44a41e2e0e52faa94c62b040250840127c0942108041f2752d070ec1937180060c41832073d1fbc1a01d30063c9ecc1d2e796072b8adcac41cac06e8860619818f67b4070a81ba073173000a5424041ff1060dc02a548c10095420041ee72f327706dd54a419335e6067ed4d81c37468a9c732a041f2200182c07ee4182d073bc1e7f072e41b7d7ea063074ac18ed7ae074a5944eac1ca92b22ac079f48fc1b7f120078941ca77f50eb4fc56f0b3066fce8d2f41ee1272a42c61b040290c8010dca32804b0064320041da96fc064b4bc4306ab4bb41ee11d8e9aed5e4dd40372948116e072b178c0060941e7907ecc1ce90609c182607285fbdd0728cab0a99f901d250639dea01d234cb23906de53d8e955a419b94b70e50ad37d07aec80769c192b2ef076a42820075b42f41e7707af52885f55dc50e163700a9746076a7992c1061ec025d0c410a51b21e50709800608d2cc3d81dfb 0x41ea00018b307a940062c81eaa001d3d562001d3c4a3001d3b573001d70061ac0075bc1d908601001d3700dc98004007ee11f8006299c0018a6326001fb65300018a400ec6530400a0cd6e4007ec94b4007be53cc00a0c11840061f85e00061f9ee40061fc03298cc100282b563001f28175001d7d360002828535001d39061dc1cf1060fc4941834075d419377f87fa062f577e224290842015c029085013610a0ec2839065ac192900a9413041cf6061a8a801841eb407aa01f687fb16300d7533041df307a85db01833078cfb57d8ec1065b81c26b9ed54a055370ca81001ffb074c4186f061b41ce9060dc3f4182c075b4192f7f07f23ed1620799c1aff00c7431047073981e2e00fed65041d672437108601063b92a818f8063c077bc073a8032509c1079e41bff07ac6487182c1065981f3ea9dc32a04007fd018670f600a432404f947062b41ce1060bcbb0b983063a529418ff7e5a4c632a05ed81de6079e9fb5de5cfdfb01826001d27061941ff13e30f31418220758c19257e600c9653044dc1e3e072f8182c57f4fd067e81ae206af01de46a847907eec1ebe7f37ea766777060b89fc187406d9a9f254e81001da206599fd14f000748c186106181ff81d3f06485f881dc1cbd074f4b98b801b419ad06540c0a09c2e9086010890768019647f253a001d2107fa01ceb07db4183f)) (cond (Nat.blt j 33) (cond (Nat.blt j 32) 0x418ee061c8890d81e98e001fc1f8ea801f707306ed01efe075f818ec1b20770660679018a50629c2b8c7682af07f80ae0196a0e4061bd107e811e81c20069c02a0497a632a047c95e0884cf8388bf81d235fd24500a94200401f407bec1d7b063a46bc1d018c19e10628818a40ab2418650659c384186c381f7d477069b41c028f607a8438040c3d8032a5141066881fb863b181ab42fd006b42fc371d52011f107be01d78063981c418019be061fc18a11818620659018692c1f7a47400ca953041b037290a012050a3881fb4061e5cb50a54c681061e7f994c641064a8bdc197e06ab98d400a1c01f7306185af80075c818e01a606b6819b8061e4187b064f82e018631eb0672fd3bc654210905c98197f2ef061cc1c3d060fd7f818b706b875d398ec1007a0190193b1a30b5061801eef542961b041f70a95c61b0550b186c10655019b2061cc1d6a7418bc7f407db018360cbdcedbd9508641720063d419a10028b607ea02e908201429751a050a544281751c60b040063ac19670018ea067c80063a419f90018e806aa00063a41d3d0018e6075e800639c1d7b0018e60768000638c1dab0018e2076b000638c1dad0018e0076e00062fc1dbd0018e0076f80062f41de30018bc077900062f41de70018ba077c00062e41df70018b8077e80062dc1e3b0018b6079d80062dc1e770018b4 0x48cc2bce0bc0ad0a70a12c1cba0a0801ee8077201fba22b7a406ee02062c01db0075c08bc8b8283401b341f4282f376201a290ac0a6072e42802831241ab9060941feb0bb281fff07b9cb0752223018e007a1818ffd74e53b04288283600c521504507edea5f14ac1072c81d66073072d0c941b2607fd10801ca2663421650b055d07a0282f016202841cb40b6141ec1ffa07b881c4207ed1df81bb2076d019220a0b0dc440780a0a830689029c1ab4060801fe6181c07f47062ec18a3426060f83ed7cc18aa066f01daa0f50151c1dc282937000c5415041a220a507f072c81e4282a00c5315041ab17fd07f8c2cc03f9954107fd81ebe00e5435041ac7e10c9942c1062d41ac18366f8063f81dec00f22607cb41dad063ec540fec2061dc28aa07ed418e2070cc03841e00f20a5074067c818b33c6b020b27613f607fa99b4894284507eb92a08a57ac1ae632d074c9800d065dc21d50601068a01a22066e89e4196200b1bd0ef0a2071067bc197522207e076a418f70b20b107d07806e079f5ce4a063b41870187e818737af0097542041faa2280b522b075b81f341fc071e019c2822a9c652a0418724b24b30759418b3063b52d819e50678d8a02e508601419520a043dc1ff70028a107e902e9d02010ba741805d258c28177c077d418f1002a41e7406f065b06d039818711f907c801da0) (cond (Nat.blt j 34) 0x1061ec329cca0172b065c0a072c01ab4435201ca41446bb6ba06f901bf206cf1ca99068107bb41a2732a410a05b94006b65a07006906506e701d250c1cb9072fc3e03e41a6f56d06da5a813d16e15d4006a619781bc1a01901b5b07490329d0e010a5e189c02e5d0c156d6b506d9819f2072e81cbc3ea072d189c3d96a56a16ad9f569d5c805419576019c1903072a44803bc1a6d064b82e026e85ef625072941b636b40ee0739c19f162106d857e01cff06cfd7ec19f506bed7e57e80066063064081a7806c816f17bd3c81b766206b30739803429c1a183c195a06206bddc8829a8301f2b0c1967063ed9c55e59c2d365ca815ea201c760708800a506806145854199e4ca07ca41aa90a6981db10758c56e466206cfc1c2184ca32a041fbc06bc86068b8f8d8e19f81b3a067a02e5d4a010f7076ae1728ca8162100188284191d51b7c1d3f0f90ea069941963181f2506a95d328ca81077d03c41dac6a2068c81d365f98ec10075427041bf8076986b17f5d5298ac1067a40295683d03941a60064f81bfe5a3639069b00281c7d00a0f900a0fc00c5403fb698100c0a2940303dc0303e40303f40343fc0381fe500d07fa80343ac038b061e003c300feca504038852700d0aa00c0aa00b0ac00a0ae0090b00080b50070a20060779c01428790050bb005064c80101fab00307eb000828a401c (cond (Nat.blt j 35) 0x1428001bc2ac1b81dc2981c428c1e81fc2a42801881ce813e281d6c075981cb813413363fb5ca73a041b6b5a5068c5bf002e0c8816f000b532605bc16e41ce313a103724074f41fa16f69fd92c162b424645060ed6b96c56d01fa6064e400690a60e30a107e0a20750a407b072cc4e21729ce8116e07d981d6612e5a07ee06d99bdc1d6012d068b01ab206af98a509401d0c80142107e8d500a75350419355aa5b0001941d81f41e01e82881c81bc2801dc1b2f73a065fd6c59062a4b06cb5bc056b812512406a8c1a29101aaf06aed8981836729065901cb34ee07e841a375ae064d25f290e815b15ae5b20c97538041a21101d331326b014006b06207a06a0bc07b06f06c07f07306e07707d074225e994e8112006895bb04841a7f06cadad0197106ca4c736065ed6b55072ed8ddb981cff6b946075f9d7d16b81a33067b56bd4a1cc68112f101d32072b9fde17290e815a63f907dedd4a986c1064b565a8001981c81d41e01c01cb712d064f1bd9c85be4182e072a57f8fda1729d2816b00608419fa074a9bf000620b50780610630640730703c1cb57ff0c1f3906ffdb801cf9073841ce76b3120121067f55cc1a774685af09bd17ec1cb106dbc1b6d62462e06dad89c1a2106c9d895898007206f06a901b2c5e84fe001881981c81b9907106b0760b30e973280403b65dc1070adfec1b21 0x400840ea07180011c0e472a631a0400d47340025419e80024d53883050c3a98cc00d9065980085ac0085ec02d30b743ea42a041fb400fea450400c708753080401110065303040182e99dc028f4b30090699002850b242a631a0402030768401c2901d3a00707a0060a2071c80142841c7300607d4b400512d00413d00313d002160002a41e02c06076ac30a09c4dcaf43b041c2e002a42b029029c2882b81944077d59985884c41aaf065c1cd57f98841c611300a08c1a3542a5f7002a01d81dc1cc1f02882981df66d6b4282a0a0901a3406eab69fd0ec14295a85aa))))))

theorem ok : empty (outer blk 36 700 37 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_case4Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H4]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 36 700 37 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v837 : CC8.value h 837 = h 3 4 5 := CC8.value_turn h 3 4 5
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1931 : CC8.value h 1931 = h 7 8 11 := CC8.value_turn h 7 8 11
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2237 : CC8.value h 2237 = h 8 11 13 := CC8.value_turn h 8 11 13
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2492 : CC8.value h 2492 = h 9 11 12 := CC8.value_turn h 9 11 12
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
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
        exists_eq_left, v1383]
      cases h 5 6 7 <;> decide
    · revert hr
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2202]
      cases h 8 9 10 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294, v2748]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1691]
      cases h 6 9 11 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2492, v564]
      cases h 9 11 12 <;> cases h 2 3 4 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2492]
      cases h 9 11 12 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 13 14 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291, v3567]
      cases h 1 2 3 <;> cases h 13 14 15 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475]
      cases h 9 10 11 <;> decide
    · revert c9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1931, v837]
      cases h 7 8 11 <;> cases h 3 4 5 <;> decide
    · revert c10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1931]
      cases h 7 8 11 <;> decide
    · revert c11
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2237]
      cases h 8 11 13 <;> decide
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


theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1.H3 :=
  OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.main OMACombCase1.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_case1Proof OMACombCase2.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_case2Proof OMACombCase3.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_case3Proof OMACombCase4.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_case4Proof
