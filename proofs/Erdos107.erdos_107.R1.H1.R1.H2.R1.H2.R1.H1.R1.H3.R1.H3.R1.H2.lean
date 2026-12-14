import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-! Split the case by a decision list of fixed values: part i assumes that the first i - 1 listed
conditions fail and the i-th holds; the last part assumes that all of them fail. -/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1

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
  ¬ (h 11 12 13 = true ∧ h 11 13 14 = true) →
  ¬ (h 11 12 13 = true) →
  h 2 3 4 = true →
  ¬ (h 2 3 6 = true ∧ h 13 14 15 = true) →
  h 2 3 6 = true →
  h 5 9 11 = true ∧ h 1 2 4 = true →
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
  ¬ (h 11 12 13 = true ∧ h 11 13 14 = true) →
  ¬ (h 11 12 13 = true) →
  h 2 3 4 = true →
  ¬ (h 2 3 6 = true ∧ h 13 14 15 = true) →
  h 2 3 6 = true →
  ¬ (h 5 9 11 = true ∧ h 1 2 4 = true) →
  h 5 9 11 = true →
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
  ¬ (h 11 12 13 = true ∧ h 11 13 14 = true) →
  ¬ (h 11 12 13 = true) →
  h 2 3 4 = true →
  ¬ (h 2 3 6 = true ∧ h 13 14 15 = true) →
  h 2 3 6 = true →
  ¬ (h 5 9 11 = true ∧ h 1 2 4 = true) →
  ¬ (h 5 9 11 = true) →
  h 9 11 13 = true →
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
  ¬ (h 11 12 13 = true ∧ h 11 13 14 = true) →
  ¬ (h 11 12 13 = true) →
  h 2 3 4 = true →
  ¬ (h 2 3 6 = true ∧ h 13 14 15 = true) →
  h 2 3 6 = true →
  ¬ (h 5 9 11 = true ∧ h 1 2 4 = true) →
  ¬ (h 5 9 11 = true) →
  ¬ (h 9 11 13 = true) →
  cupCap6 h

theorem main :
    H1 → H2 → H3 → H4 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro p1 p2 p3 p4 g
  dsimp only
  intro hp h67 h78 hl hr d1 d2 d3 d4 d5 d6
  by_cases c0 : g 5 9 11 = true ∧ g 1 2 4 = true
  · exact p1 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 c0
  by_cases c1 : g 5 9 11 = true
  · exact p2 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 c0 c1
  by_cases c2 : g 9 11 13 = true
  · exact p3 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 c0 c1 c2
  exact p4 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 c0 c1 c2

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1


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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,false),(3038,false)],[(3021,false)],[(564,true)],[(566,false),(3567,false)],[(566,true)],[(1435,true)],[(292,true)]]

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
  (cond (Nat.blt j 21) (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1004a40372e9410049c0372e8c1004ec03fb65410048c0372e5c1004840372e541003fc0372e4c1003f40372e1c1003ec0372e141003e40372e0c1003dc0372ddc1003d40372dd41002bc02a61d41003c40372d8c101100d98650403c02a6194100d00a9863040340365d94100b00d97610402402e5d9410028802e1d8c10028002e1d841001f81ec0261d941001f01e40261d8c1002ec0372d4c1001a0036e548100198036e540100190032e550100188032e54810018002ea558101e00ba9530407002e6154101a00b98500406002e5d54101600b975004006100987570407c0261d54101000b96550403802e5940101c008765504068021d94c1015009874504058021d914100400b954404000000df0402e55081001c00372ccc100a00987370402c021d8dc10090087635040100261c9c100000007c10098725040000000f04021d8941001dc02d8c901001d40298c881001cc0298c801001c40258c801001bc01d8c901001b401d8c881001ac01d8c801001a40194c8410018402d0c90101f00a4324040740290c88101b00843240406401d0c9010170064324040540150c90100000027c100dcb130404c0210848101100742120403c01d0840100d00642120402c01908401009005421204028018c848100500000af04010c85810000003bc1004210204000000cf0400002fc1 0x47c83b6e5601007c03f2e5601007b83b2e5601007b03ae55201007a836e55201007a032e552010079836e54e010079036e54a010078832e54a01009a036d8ca01009983698ca01009902e98ca01009883658ca01009803258ca01008f82e58ca01008f03218ca01008e82e18ca01008e02a18ca01008d839d8ca01008d035d8ca01008c831d8ca01008c02dd8ca01008b829d8ca01006902e54ca01008901d50ca01008841d90c601007fc1d50c601007f41950c601005e82e548601007f436d08601007ec3e908601007e43a908601007dc2e908601007d436508601007cc32508601007c42a508601007bc2e108601007b435d08601007ac31d08601007a42dd086010079c29d086010079425d086010078c21d08601007842d908601006fc29908601006f41d908601006ec2d508601006e425508601006dc21508601006d41d508601006cc19508601006d0318c8601006c82d8c8601006c0298c8601006b81d8c8601006982d0c860100690290c860100688210c8601006801d0c8601005f8190c8601005f0150c860100680298c8201005f81d8c8201005d8190c8201005dc2d084201005d429084201005cc25084201005c421084201005bc1d084201005b419084201005ac150842010059810c84201005a403fb6d41004c403b72d410059403fb69c10058c03fb6941004ac0372e9c1) (cond (Nat.blt j 3) 0x403343319876539040373dcb8439040371dcb743904032e32b987643904032998754390403a1fedb92904037ffeda929040367dcba929040365dcb76290403222ffd9876290403202fda987629040375fed952904033ddcb85290402fa2f7987652904036ffed9429040337dcb94290402f1a987429040369fed64290402f02ed98764290402eb9875429040363feda329040361fed9329040329dcb932904033dfed53290402e19875329040339fedba19040337fedb919040335feda9190402fddcba919040331fed95190402b82b598765190402b62b3987641904032bfed93190402b22af9876319040327fedb219040325feda219040323fed92190402ebdcb92190402a82a598762190402a398752190402fbfed32190402e3dcb321904027d98732190402bf2f5fedcb090402f3fedba090402f1fedb9090402effeda9090402b7dcba9090402ebfeda6090402b3dcba60904027026da9876090402e5fed950904026c269987650904026a26798764090402bffeda3090402bdfed93090402a5dcb93090401e5a98630904026023d987630904023b98753090402b3fed920904027bdcb920904023823598762090402adfed320904023198732090402a9fedb1090402a7feda1090402a5fed910904026ddcb91090402a1fed210904022598721090401a998621090401f40feb958040 (cond (Nat.blt j 4) 0x101181da14ca81012c10f9da10ca81012d151d8ca81011ef2df646c100eee192546c1010ce1ca546c1010c61d2486c100ed6192486c1012950b61e508681010ae1e4c868100ff086e5428100eb6192482c1010a10961da442c100ea6192442c1011f1058c82810118d1e7fb72ea41011851dffb72e641011d7fb6ea641010f51cffb72e241011c7fb6e9a41011bffb69da4100ded1b7fb65da4100de50d772e5da4100fc90cf72e1da4100fc0fb77261da4100fb8fafae61da4100fb0fa76e61da4100fa8f9fea61da4100fa0f97aa61da4100f98f8f6a61da4100f90f872a61da4100f88efeea61da41010dffb6e1641010d7fb69964100ff772e9964100fef72e1964100fe772dd964100ceeea5d964100ed3721d964100ec8ebfe61d964100ec0eb7a61d964100eb8eaf661d964100eb0ea7261d964100ea8e9ee61d964100fa772ea524100f9f72dd924100e90e86a61d924100fe7fb65524100df6a61d524100c86a619524100df0de661d9524100eecfc7fb72ce4100fbffb6e8e4100fb7fb6e4e4100ed772ea4e4100fa7fb6d8e4100f9ffb698e4100ebf72e98e4100f8ffb658e4100eaf72e58e4100ea772dd8e4100d98d8fe61d8e4100d90d87a61d8e4100d88cff661d8e4100d80cf6e61d8e4100cf8ceea61d8e4100ecffb694e4100ec7fb654e4100de772e14e4100ccea61d4e41 0x69b2e568101591db2e56810158aa1ae56c1015829dae56c1014f93ce5dae56c1014f15b21dae56c1015aa1daa56c10159661e996c10159958e1da616c1016efb6fe92c1016e7b67e92c1016dfb6fe52c1015ff2eb652c1015f72e3652c1015ef2db652c1015e72df592c1015df2d7592c1014c661e952c1014c94be1da552c10169fb6becec101697b6fe8ec10168fb67e8ec101687b63e8ec1015ffb5be8ec1015f7b6fe4ec1015efb6be4ec1015e7b63e4ec1015dfb5fe4ec1015d7b57e4ec1015cfb67d4ec1014ef2e768ec1014e72db68ec1014df2d368ec1014d72eb64ec1014cf2e364ec1014c72df64ec1014bf2db64ec1014b72d764ec1014af2d364ec1013a21db2cec1012da1ae54e81012d1d2e54e81012fe61e98ec1013812f61da60ec1012f92ee1da54ec1012e61d254ec1010f619254ec1013e72d764ac1013df2d364ac1013d72d34cac1013cf2f64ca81013c72f60ca81014993bf2f58ca8101492e358ca810148a5758ca81011e1d2e54a81013fa5ed8ca81013f212d8ca81013e9d2d8ca81011f661e8cac1013da6298ca81013d25698ca81013c9d298ca81013c19298ca81011d91ce1da54ac1011c61d254ac100fd619254ac1011c11b61da4cac1011ae1d24cac100fbe1924cac10138a1658ca8101381d658ca81012fa1258ca81012f1d258ca81012e95258ca81))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x406ebcbadc9b0406ffedcf98b0406fdedbf98b0406e5dcbf98b0406f9edaf98b0406f7edfba8a0406f5edfb98a0406bdcbad98b0406f1edcf97b0406efedfba7a0406ededfb97a0406ebedfb87a0406e9edfa87a0406b1cbad97b0406afcbad87b0406adcbda87a0406e1edbfa6b0406bfed9fa6b0406bded7fa6b040664661987fa6b0405e7c97ed6b0405e5b97ed6b04063ec87ed6b04063c639987ed6b04063a637987ea6b04063887eda6a04063687eca6a0405b997ed96a04063287ed96a0405b5c97db6b04062e62b987db6b04066dcb9da6b04066bcb8da6b040669cb7da6b0405abc97da6b0405a9b97da6b040622c87da6b040620b87da6b0405fe5fb987da6b0405fc87dca6a0405fa87dba6a040639cbda86a0405f65f3987cb6b0405f45f1987ca6b0405f287cba6a0405f087cb96a0405ee5eb987ba6b0405ec5e9987a76b040661edbf95b04063fedaf95b04063ded8f95b04063bed7f95b040567976f95b0405b0ecfb95a0405aec8eb95a0405fdcb8da5b0405fbcb7da5b0405b5987da5b0405f7cbad95b0405f5cb8d95b0405f3cb7d95b0405f1cb6d95b040533976d95b0405ac876d95b04057ac8db95a040578c7db95a04057687db95a040574c6db95a040572a6db95a04057076db95a0405bfcbd965a04057c876c95b04056a98cb95a040568a7cb95a040566 0x100b5321046d42d88420100b652604078c88184a016a4a8d2bd4841ccb3b30b76208042dd8860100632000497a84a800b7644057a4bbc024c80c117fa4c8641a86e93b04b5346382a43d3f81c81c15417a85e93b0406bc06a0ba874804ba5e85285294018c84012783a64220097653059c72bfa628100fe98404a121a8ed96a0403fa1d010ba8628043f9d920152976ed93a05dbb6568162b1c8b4c762a053d8976ca85a04900af003658dc100d9655040364c8c1d953219053c02d94ca01748532a06a17b4ec1b6ca85a0404213e337d33972e5695b900fea940460f823e20934c2e40fe9858056e438c7a50b40443f2a1e013c180ff4efcce5ca959403f2a5010b87328043cc40fc9858048e003698d41140000005f04ddc6bd5a769950e4100edd6fc2e1d520100b875404addcfd7f42e148601da32109066168cac10041a56a1018998e9044000013c1000007f05ac0cf8cd16b8d90ff81c32bb6628153356f44fcc8b42e9d52011b03b057ec76d95b0729f656c13f80fc76480403f29d01003fb2ea015fc0fecb8804bc43fb29a010feca78043fb2a20100ca9810400000fc16a4330dca76590772a1964106000ba8760402ea19010ba7648042e9d8a014ec3e83aa268ca6d93b056fd6af64c8424101cafb6ff6ac101ca7b73eeac101c9fb73ea6c101c97b6fea6c101c8fb7eea681) (cond (Nat.blt j 8) 0x17151267a94e94af43527d42b42f0f542916762b0fec878045d82b1880c90b53a37236c06c2486b66b46ae0736a84b44b200b6534041d43808c76a14ca41d9521090418ad3214e813ba0623aa748521a041d7217a4ac1004981d9c0b722b00da94c9b99ae01948420107607f0650b8229182d073792006202fa5265780ea0a252007807907a00eca81041e828818210065210054801e9988da3fa4c824115acc2a83b42ac2c36a1486410b1b4c852a07217a4ec1003f16aea1b64ec10a1012bd1c5ef19e57dc2d469cbb42dc2e02f0dcdae59a42fed7261281984a32b04cb5fbd8cc02e1c9010b872180402e1d18174b821a05fbc000fea950403aea4410bb0e94a64684227b35ee63e0ac17e2e40ae0af0b30b236a0a866016a2704b401af4ecdbc42943a1dad2ad1c4fdc8fcfb42dcfac4a57b43faa1e015e206e2e60644fc33432e3946e011ac1ab1a88184bc105200a31f4a86ed3b042841f99648532a0405e92e32403654d4100d9525043a99cd9c59ad047146f47654c824148de82dd04201369748321a04036484c1a83ed2b055c001e9a8ed95a045187002b50f479f2a3656c100b6524042d9486010ba852805098521090405b92b32d9f59958f4194c8601462b4ca83a07fa54ca410b7641806a1ba56c10ba864804ce5920c8681fe9210906a0fa4ac100bdd2fd394d1818a54c84241 (cond (Nat.blt j 9) 0x54a9289fe001950941a96542905ab90ab2fb6a681061d018270b97548042e94ca010fcb65805498350f806cb6ed3b056f402382a64f00b75328065d698ec10002e5d0013ba974a32b04d8c0368c8c101cf4187073f3d2acbb545549c32c800b8740055b8fa804a92eb4934611694a573f56773747f1eb67fa4b762a046d0de03f2e9201cbeda7a053e87929db656c117b01290b98d39db880762108055e41f0badce5584186c73b061b9cddcf5cfc03f2dc810fcb74805c3ad3a7121361fe9521905c532e3a56c171774536164b532a040739060d168d4ad4a4eecdb45b84fcb94afd9fc61d3c55849dc57377330e8061994ec182c33d45356dff2da81985321905676b532a043e8cf166170149c5a8aec3f2e1e013b6524cbed98a054ecccc182e3674eb2712793e74f31396793650608d7f4a983210907e4c84241321910b05dae0ca815f30fcb76804f9b2fb61e8100b721004bf03f2c860136d00ad93a04c5ca9bc1ba02b5b893b8cc8cb9ad03f2d920100b76400402dd908100b86400592e14e8164b852a06dff2d2810a400feb7604399dbb6d681b54d93b043f2d520114a843f2e9e011744ea76ba85a0614ea4ac10029d902010a7641804f8592d486815ae33201bdd79dc9cfe57943fb2ca010fecb38043fb2d2010fecb58043fb2da010fecb7804484480cd5cbdca4fc5bec3fc399f 0x72dfa4ec1a75d93b04ef87dedb60ca81a7d832a049c03b6d920100a72120432e8860164b732a06eb60ca8176f0edba68069add528101ac93a1ad93882b018e3441b89204060d9bf802dd88810fcb868055d95c8fd920b01f716f57a5a01b0324013ecaac7d818214ed06f56363f4353f1973a60b042e608601218730a040063f5de45c559c00666ae4ba0a4062ec906284a0a04c7c47895e9480d89c882a4b0aa47e7ea5b637209e804fd280fa85857902882cc06ad4b9062e880628121f04ff3610a80a91e2060fdc00b76510422fc2f818063d571321950b051f82a54ca010adf53210904fd8eb006a74b3062d02e5cca01061e428cb1e933a0a10fcb7180402e1c4814744f60a05ac3687e0061a93a86e1d986e42943f2d8a010a900b8622042ad9f029d886013310b222557b0b3854a92b05dae1528173764b832a050cb2e3a4ec1163019f12a092818752dfc14f93e12d802a60d413fd7657335ea4c8424152a26e193e90f9d6e59281063965928cac108752180469dd6e4ca8137c019d52bd14a10fcb7280402e5c881061b0fd548c99dab49d5e9df9c5f43f2dd601060b0182e06400b974205cc6a6150a412c18323c7722008754404cee1ee59681fea5429041a32e3a96c106800b8542053fc1ecbb4052c7347b83e840dc85e8066947577577376f76b573446b000001bc11727bc7b6)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x48b02ea1ca014ed52b0619c70b80ba2119400cba7480432e9ca0174a952a05caa546810618832dc86010b20b4b7d932a050f80cbaed9b06ebb662810cba87804023f062a55bc3c03c432e5960173c4f2954d32b06e5bb4ec16ae0158c197d060edfcdfbde9c99529c187f5ad56b23a00da63705fa03b02e89814975a32b0540cb975804a2ee63c0135755a75e520c949c1f95ddd8ec8d88dd59c724fd4193c7b908753280450d4d03a1cd0032e5d013c18e340e7e94ef0018780f75ba4b04ac0ed95da74a0477e55354ed0e6015c09ac8c9689f80019509c1064d8bff2dfb5ac163400da643054fc1873621064c96f4036a55810c3c56d039529832e60a0152f07e0e00714e7060b4053c76c00da976054a54ac0365d5410bc0ed954804025d50810cb985805386616992c17ba00187976300cb8740418f16685bc5b85b65b443c43a0f623d22ecbfe98a056fc18bd5ff5e53b322b76d36d3675ed2ad0fb2770e60e739b95306085fe45858a59cc9850a4b752a069edd4a812a9403b6e920100a73200432e8ca01ba6d95b0402994d010a6531804298c4201985310907e54c4241bad853a04c9c07e87e40653208056f589c8cc029d9081a6b753a049ec32e99201016b4cd440b73218045dc02dd4d01621003996a8cc83845fc780298cd1a988594c2810630cb62180418e04726ba1a85f80e0 0x57ec036a5481770064b8ba42d426700b00ac0068958c1979060d432dd4a01521760b0402e6638061d02d819eb060a1a88192a064c018a6062d819e50639818e21ac5a00a81776e80cb7548059fc03659501065d1108ef10899a82bc5f40063b418bd635061c43b660a010ed9808043b66120153898a210a048a55bd995c9ffa8c82413b4964da2b06e5ba8ec10edb8480432e5920184b962a072e7a8ec1962da1b0612e4ca8177c932a10b0402b73cfc86980062dcaf8196f5fb43d2bb439064ec3b6e1e010660edba78041bd9b5ce5aa58951d4183f5350818ad53306b27106932b003f83fc3f486a542814a9b8d932a06eb64ca810e9327063239065fa1aa54e81821950b05efc32e086015e60018ad77b5b11b70ea07366163d4e12e266500d953304acc196466a4322b017a0660feb8780432e1d201690b0d062a01870061908b59b87fdad832dd9201382c86c06c6e1bb56c1b76ed5b0432e19201cafeb7a05920c828153e5640fca648040365454100d9211069b2e0e81768b83ed2b0401f11c9a98d89ac2994ca012ba6eb061dc187567f26c0ca764806e17b4ec100ca874069b2e16812a12aa013e93f0029d89010e97f700a74200419b000a764604029908c10018737615770b064182f7af00da765055b1440a9c9e56d89d8fd018f60feba7804036e9c01298a1bd1aa19902e832e6) (cond (Nat.blt j 13) 0x402e1d4815c3b6dd60142a0fb061c83e9fc885d8c281001a3536233a43406580182e66417d12622e10261e1e3432063c946b2003b654a01068ccd80ce10c83b66160100a985506a5484241064ec182b429068e06a01a201b31b46a9061f418e506684cdc1a62ba321090402e90d41b8ed95a042b970c18ea063a21d6e92c10681b33f76573fd603f1784012a064d818265ec1e35e606e0ed9658056b7ed95a0560f387b964a043fadd20152a062d9c0019317ff63523b16e0f70a5068b818ed061b42fcc07b3661bc32d065c59fc19b33418bb0fd068c8186f1e16e906806342500d9856041aea6084241247f42882941e832e1ca010cb8758055cd5fd9fccbfe8c84241061c195368ec1854da3b053d032e15201b8ed65a0400649dfddfd58ac5903b418e30618c1c4cf01a240b50da732804196600a9737046c019a7321673062bc3c41a261b57173f3060a45f818636bd631601867065acfdc03b6e0810edb8580403fae10148f4cf8860698018b217e1216e592813e70e65ab0e5b96da3b04c88017a964da3b04c800067f839018b95b3546846b018a121fdc47a772300a6303043814858c2c117702dd768ec14f10edb74805d2e4ca81001a25954a32b0442f700193a2f066647e062981838654a32b04680bd45e255368ec13b87ec002bceac18a30fe87580598802eb63d061e42ec19f0 (cond (Nat.blt j 14) 0x151c8818fa0b86218044e87e7f654c241015b4fb9aec4c81a6b3eb72b069fddfc186b13400fa9ca90f0e899a819be73c065e8fb5d9152a4ca810a93218043aea1e0100cba93050a99901afc065b0dd9689daea128176ba54a05beb72550a4100954250612a4ca814f9baec95a05ec01af0fd95429045ec5d82ea08601fd3210904ba7b27f4ec1ecafd9b06a324ca810eca8780406f83bb0d0a9cc8cf21aa4ca8100ed81a6a16f1bd53200a864204016d0cba54806ea364ec154a832a0404eab85d93b0432e18a0163c061d87f000a1a7b854a056a0192874b832a042c2ddb656c1b75d93b043f429d4ca017a6ba7d95b04192b1bea6b854a0400cb8328044a0036e0cc13b056fcaed85a040065f431819041427315af3b226c3a43a11dfe4813a00028c84c1065ec1883b6e8e01dba2109041869069b8decdcd19cc86a42c1069d47941a3d26700a83200402ea094108eacdf4de9fc84cc0065d41865069a8ddcdbd18c1a721e2068e81a803e98d41069ec03e90d41061859dc6c04e4dbc19b96e11eb063f47b04fd43fd5395232418e520192362922054b932a042aadf6596814e50edb548041e6d764ca810790cb52180418f2a652109047c53dc0060f0036e4cc1066ad0e46008754204762043c06aa01a079a16e5d2811e60097427047a972109044803fc0067d9ae2a6150e41062940 0x519d7a5e9c193747207a503b2e9a010ecba780418a935fee992e4ac15e2a4b852a043a9d9201dc852190403aa1d01a6ec85a07abf662810fea648040141a3643c5be77c186bc7b01a705ba776065d03b21d20166b7ef3aa325fd9321905197b3f66281001a26068b10e16e9de1ad8189ae002a1d081306a879d6d4196f6677eb3210ecb7480437bc2ef01f6b35b77710c1a290688dad4a2d1f44e82b0d2ee0ecba4804bb88a0075ad41f9fb4422f2300819e9008b9fb0186868ca99468122c01ac81ae4430687a56b0193e76c100254c8c163f6370659c36e192015ac47617600182b6ab5af7697717e73f756b19ab402e1d0810db874804c811ccbfc3b2d920112f1ec0a10cb762804006af10a121e15a46aa0747640da8648051cc3b6992017e01a6572068c8037254c10ca8648041bc182206690197c065e86a4031d910100d7644056829db256c157b1696ef779469061d43b729e01a6b932a05db6e1681ca6d95b04dd8329886010a853280489e14ee42c1007d6eb654e811783a101da419a757f854932b04fe41a763f65787367b006aa819fe468061b9dc1b98eb82ea15201384f19d402a19441067a0196e7262c01d908c16753a570dddca45b86d95b0418fe185a44fc7f94b0dee14ea42c10b853280403ef067d41aa372f4613734225cfc8a067dc1a6f5717a914698bec3b2e1e01))) (cond (Nat.blt j 18) (cond (Nat.blt j 16) 0x10166624e30ea083cc9dc187406581bc0c941a78019853881ae77af22606bc52fdffd4c51dc3e43e81ae554187906dcdfcc19eb401aa1069fc1a7d069dc1a7343e061fdbc4187b3ed009532507f654ca4142e068c4fb551a91230a51254f0dca8429051802ea106011d9214868143fdca85290490ba85380592ea0e81dc853290524400764108050d9060c828176ba83a0772a0ca41001b2206c802e9fc14881ab6191a81b3e066e002618dc10608419f14b206cbcde93a02ea0ca013fd954d93b072a364ec11f96680a9067a9b8004ab62d7eb06194187f4ae06a941aa1069fcf8418a906ec8806acc1ab14fd0e677b0e500ba874051887c5381c91af01abc4bc061e8c473261ebafd9b051cd1d0ebc3bc1c43c43b29d201dca85390533a706737db6ec85a043fad9201001afa06ac01a7e06ddc9321904024c84c1db93219041a7506ea01a77061fc18753b7069bd28588df84183b23a0666fb6b3874c93b0418703f0fd95219051a08dc03b6e54100edc95040364c841bafd98a047ec3194ca014651e10edc8780418e3a85b93b0523622d7d86f83ae9d201ebfd98a05d2a14a812ddb2e1681c6eb85a043b1d920100c764207b3ee9e810fec6480407ae33806990186c06188e901a3c46e1ef2731f14720eca648057947c7b2ff66c1db8521904de03fb29201c85ed3b0693214a81001865 (cond (Nat.blt j 17) 0x5e0b70b300c06de81b30062f81e91cc18b806506aa886a63ee277114f528d7475094a14c84910a1fb9f8100018b73ed11a949d81bb70645232bc67f0a86418043fdfb1498e7def0006ed5484ae99f5e8ca983f99fd494e52f001bb40615202b967c06dd818b40a36a2267061c81ab0076062e91bc5884d7657f4ec10636bb32b32347e06a94f1458de86e1b4cac12750018b114f9c1b730a067f26406cbc183706ec5e4fd2b667906a8c18f10065420041c818b646b0c4f84c418019f232832028cfd9320904a77d272002bc3899d150a9001b6f062b41f19ec9801b2b060cda06f4f9062cc18ed46852412c0b40b56770b82fe64ff42e81a75100254c9c153142806ab91dce711a42ec381f882f02f960ba42a063063aa9ae14e81001b6c062a81e59e08f41b28060c01b018b07747763640bc3220be12b011901b6b06c85fcd4954981ba9593d4ab99c41e19dc8f018354f906b062bc1a7b3bf268191d09d54b9ddc9e85849b19cc2a4032e9c8166c522fecb939042a21ae4ca811270a8621804bf4067226306d9819b6e48424106c841829060bc18e306bec38524b8dc953290654f64ac14402e4c9413fc06aa01aa44602429948601066bcff453f84f80a2c85ed2b049ba93214e81db853290400af07c00ec87405db2e4e810740029d042010c7410804029d91010bf0e163b4ef076 0x106eb4193f0648418753e5065acfe4feaa5d50a4142e06ce01aa65b05ae071b41c2032b6360edb65804a8c73f063d3320e8754804321d52012ab2706236397b72b1068ac3b721201762b62da1b06132d8a8100af04f89b84d07d50cc18eb001bba061a81bf62655220097633055e05081b3f7f97f33f2068f44629001bb806fd14815dc1ba21402a5d5417eb0989c1a61068ec89dfc4ef41af3062cc053c062b81aea32c071841ba053b53a3273f5001865060f58b4cbd4e5ecc0573064c01c3d06df8fa4eacc8c032ea5016235370698dec5db419bd37f3a037e001bf2571538009654504be823b52623bf06afc006fc15bc18ee069d18918b89c8eedfc32ff6628106ba48b48e58ac8dc006ed0ab4036d4dc14aa063bc0366150106ec01b66062b14e82c01ec1aea2f3281bf2065c818fa6f6071c81b2406bf05e05e45f0bd819f2573db32109051a5edc590af831d8860176a854a05ad44ddac6a16ccac10f20eb0085212072e7b4ec1562a8b932a054dc32a08601001be50725312ea6ad068fc1ba7063942d1acc9e029c18eb064949a92801b3d06adc1a6f655008643104fe87f0a8d1402ed956946006ba12bc319486010624a034c2b22b06ad277dba84390432a10601141e831d90601841920b041e5a95db2a0e81066f8401f941c12b9ba85b92b06a0ee4ac10ca853805932a0e81)) (cond (Nat.blt j 19) 0x1638063801c262faebe62c12436a14a010da85380614ae46c14b21791730dc7648045ef1b6a1681dceba7a043b7192010179d7a818b70dba878041bba073b5fe04f01bbc067901be016f5b1f953219054cae46c16e8ba8f95b041c3763974cb53a05576db53a041af573b5e7062bc1a4013606ed819be5e0662334237066d13d9d881bb40739c1bba3272e500dba8104de12fdbde14aa46c174ba53a05d2e14a81532a91b06e1768ec15a5001bb306eb41ce006ebc19b70695ea0660087435041a267ea12e1a41385bb00dba9104036a4dc15b6065c01c606a606e881cb57ae072fd51b10eda3280403b68c8150ee5929cca81a64b93b0403a9cd4100a832205cb8cec03b69d810ed7648047301be62255b406b90c892904f419ea00cba74051a17fc6912d9eb5bafb3f69e810b63108042d94c6013aa3ab0f3da8f95b0400fe063916ac1b7c072bc1ba2066d97c01878a32b91b060cae46c106ef1db6e8e8174cb83a041ab86fe5aa061c8c001b790668525a30eda87804036a0d410f7062f4193b06dd41ca8072a81b7b06dfca98ee1d2ea0e81dbaf98b04036e8cc1ba8d95b057bdd2a14e8174cba3a05932e8e814600edc748044819294ca8157e00da5350449b1bb69681ecfdb7a0449c0574062c04f836a1d20100a7640056f85b4006f859841b6306d941b69281a790e306df55a41bb3 (cond (Nat.blt j 20) 0x11be0695370da8328041d7600da935059a83a41ae0068c01cfc069a9bb0df92b403b6a5410da8718041926068f836a1ca0106cb4feedf68ca8106226073c0da8628041b2d47206a76e768ca810740da721804369d5201065f9aa8193206ad81c7807d00dba3604c86e42c1073fe9f2cca81101c8e356f09a8f7bda75b92b054a87ac3729da01416679452001d677f800954350579002ea15411e3a54b92b0418e70d7621805db6a128176da54a06a12e4ac173b0759570da8218054804880401ce5068cd8cc19836a152015af23d854b32b053f46f8a6a70ed754805d768ca810c75218071f6a16810edc7680418fa668a8cb93a04372a1e01006629658b01baf06d9da062ac183d7a74f55b25761018f9064ba8f93b046c59f9db6a168107a00db90e02a4a00368c860162707291891e9819be072e1e8002a1954178ef2152a4ec1063c82948b058dec8da43b6dda014ed73f06db48c2e368ca8106cb0db56a403e54d41725141ba5864a92b0592e8ca8137442f737b6da32a048b50a48b10a0023746b00a842705cb2086a42c1368002c41c6206fc05080197b42d01ce8628063072ac19336630649c036a190100a865304007198025d954147e6240629419a3001be8067c01bec071f028988d7d419e6066b0192e5f2168714a06f85c81fda068898f8036a1d010da764805db9106fb019fe 0x1641d7217d06ec018a4183b64ca0176906f9ee5be8ec119cc83725960135bfd5809a48060961764ca8140006eac187f075b5adc1a290719529cc36f7bb00d98310418a006288e98a065a94f65b2e8e8196dba3a0765be8ec10ed8548040372588106cac03f72541283f721e0185db32a05fe8601ab419ff070ed1f432e996013647b0069901c62071801a2285cba4a043b61d6010c8521805e94193506c8e58ee82c1321ba0b04dae1f6cca810c87218040067d81bea068f01be0073b9a90fad19cead4d41c3a067e9d72e92810ec8758043721d6013796ef7770edc758071f6e5a81339db9fa3b041868ecfdb8a071fb65a810fec758040073c81d7336500ba63504c99a91a8402ea59c106be01ba84391f200ba835055a83c00177071801a3e070d988c7945e3e548424176da83a042e83bdbc80070f41a3b070cdbf43e8fbd376ba53a05dae14e81eda5329040294c941532a90b05ea1486a42c13ec0cb84180460c19301bb06adae1764ac1006fc59c5a1db2e0e8106c8ee0f64ac1001c31068bd7d06f46f00072f99b9bc01dc806cd10899c42e03b461c192c069901d20069b8e892c41a3406b902e4c8057f0075e449c1b761e006b00da3220485380c1a4926776306cd51e81c819418294d0a57d823b406d0af06e42656d7a57fd06c4f906ee43dc1cc0072f01d59bc2d82dcbf84941b74))))) (cond (Nat.blt j 31) (cond (Nat.blt j 26) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x13ea1109450a366a0ec865804bc721b68ec136e0719dffc0063f1f80fa018aa3e9001dd08403658c4107e063f8c8323b596816630c85328058805f50a80068e5dd41c3d72d069fc1cbb4fd078c81ae5071adfec1c73071a41aa50679c1aa3079bc1ce14f85ad0ac34f9818f7090d01ec7d80c8ed96a042c01c3d0b1101927ecbfa9b056ac3b2dd60100032e610106c0cb8658042a6e1b68ec10a9001abc071801d6e72400dcb910429436e59601060a028d6cc0321d481072dc1a770029dce5c801a72072b93c01e2507189c981df9ca321090403298d4106080fa4fddbf02981e293ea3af5ad075a002a58dc157a060941d6900a863706a0c842410b9832805c067b83b726201c95da3b05fa01d2806ac01c327a8070d9f981c3e3aa076b86e6592e8ec17e100c9650041d7406fe01bf206fa836e6160106fb43b71960137c062f018a606db8ef7ae7e9ac1071841b4ef4d072a41ca7069a55ccb7e70edc85806172dd28185c964a0402dd09c100dc96104a721ba0b05dec197b0c97218043b65d60197db32a04000c87540418019743c185d80eb1f064063001dae075f41a7f065ec19a156e54cb32a04dc96db3b042f83b71520173c75db32a07176cca81455883b148601521f2596817f6617d5fe006bf068c41c6d4af7e700ba9810419ea7701a64df88032ea10106eed2dc32e4ca01374 0x41dea06dd81b3806e898c59981a3a563470962ba1b055e0399fa41bb3078c5b078a4187b7f7380071c81dee96db93a0403658d41063ca4cb6c6c17b4070fc1b33932b10b041d6a001e7242a1aa071b41825076fc1879075f41d79071d41a2d076c41dfd071ec1df7777075cc1d75075dc1e74067fcdb402a4c8810688036e4ca010095321058f1ebd89403ea4d41eb9fa3b05dd01dbe076e01b2c625072b81a2e0eb965804182356c16c0ba078948dc1dfd7eb0ed87480418e253d22d22e087540804182f06196552842c1070d8b460963da1b052e5518c4281549620a0460edc958041be4069828c72c2c1061bdd7728e81fba620905eb407ae2889613258a8101ec01930fba6219041869068e41b488803724cc184c932a040078ec1e6d76842d06443b7600ea42e0653f3061a818640e977b5f1762076b81dac076981afa06ad01a6e067066072801cf0072a01a16fc18305320065437041a01e660a3068d41a41881c7100964310725b68ec1c94da3b041cb66de98a00cb870041863064e61ee4ca8118306498fd41cf05ed067d8fbc1f418b447887cb54a054981ce3466001da87fe0ed9728043a1c86013f6001c67965da3b050f42901dc7fd484006985df41c6573506a9c1ce3525078e81aed071cc182306ab41d7f060b4b949073ac1c7d1f15e642f0638d6f8fd13e0fb529019313e8) (cond (Nat.blt j 24) 0x43e9d920106685afc1981e2156b5ff1c8081deb074dc1d33060a5f94aac1ce32a9541c35006060942e41df8070804dba9109041c3346c06006ba431d9020100800fdba5076e8c8641065ec2d0dcc9077cd51401fc0eb7648055bc1e33ebfda7a05ad418207203a926f01fe7f68c86410af36e6b40fda74804f843f6a1e016ab071828cb646c1077a6ddbb4ec10ddaa14e817be2312395ac17a064ac00a93684697f2065e81bac7f5077a01bf06b800a5322057d4de002e94d4132a910a041caf7b145ebc03fadd0115db2e9681060fd09dbb4d96a1764ec100fd93304037937a27637c01fa4197106e8c1be707bc83eea1e0100fba7405dbee8e810fba6480418372690fb7648043dd9020126a76cba3a0592a14e8143864a910a04dbda981ca026c367c6ed95a04dc400c1bec065f88e0036e8c01001ead465061981cc1db206ee81db407b9c028c854107ab87901deb072bc1ca7954fa3b041a66060f81cb8681eaf541e2000db9760436dd920100b76370507ba06dc4193f064e419377b70649419310638c036ea541ba932190402e1cc810739889c7a8d907bc03ea4c01070841bef060b4182b060bc19a10609c7b0029cc881fb932190403ea0dc100da7330418f9c6db93a0403ee0cc11be00eda74043194c6010c63108069dae0ec17f55a97ff1bd1e7001da0068d01d7c7b962f7a0 (cond (Nat.blt j 25) 0x10fa7548043e6152010600758c3b6ea60107a881eb6e98864106dcc8101d7d075ec1b2106bf41d6b0759c3b2612016fe17aec9fa6b05de40079f81b70079a81c2206c901c6073007ad0186a6fb065d01b7a07990445053e063f925fd50325d5201061a03dc1ef73254b23ae5e8112258006db41c3d72d07ac41e670619dbe01b77079841e63187206cdc074fc1bf324a2d6bddb50e8c7af06dac0079e81b6c070f1cb01eb00799818666f7079881c6806dd81e6000d9855058e18f4036a604100da755041af727b3f6a681543b259601074e77258864106fb32ff6a68154b962a05d2e58a815a57634300ecb84805e901b60001e6f06d841c3172107a941e3b060edbb01b6b0fec9880725bb4ec1136e5886415fb0e66eaebfda9a05d940078d81bee06bc01d72078c01e3274c962a043bc3fb1d2010fec848071fb69a81c8eda7a0418302ed0019f8073d01f28cac42c103b3f6a281ecbfdab04fe81930001ea57ed3a97fa001dcb6c3a41e2807cec1e2a07c8c1e722018630fda98804e9cff4900da953076a4c864107d231a6d953a0592a54e810fda6480400608c1e6d06ccdad003b6a5014f2001b95eda321905107be52c42fc1dfc07cbc1dfe07098182b07af01eba072a81bfc060a0df81d03e99420173d481d41c6fa86d95b068f5d4a81074cc192f07ba09e01c73065cc1d003e9cd41 0x1064c4d8c984d94d90cc0d9de9418e56e34660f6832910b044801d7e001eb34334a943d072c5fcc18bd068fc1a65070841c77063801cbb07f981eb1068dc032ea5411ae64cb93a069f2e4e814690bb67363b0065402041a3777566932e46b1060cb8538056b1dfa152442c143e075dc3e40073910e432e44201075d405fc5fb33846a460005a81fa461da01cfd192065941ea707aac1c63072b41b656c3a615201081c360c1a26001ef316807aa418a973a06ee42a82e86a19b04dc1ebd73b0730dedc016707aa01c6006d881e78071f9db81ef2062a1ce41ea4072a81bb807e855765073e833d60a90b907a881c3407680806707d068087d01ebc07a075f01d6c001ef116607a9c18a77380b806edc19819c1bbb07cb41fa051d901cf900ed63504d0600b2a32b21b0402e8c8c11e00edba58041ce900db325040666075ec1bb10eda9580419c1a0300c8740045000321d1011371be0660ff12d075c44b81d6100ba103040070cc1db7069068064cc1a8cdc187a001e74079d81e7a00d9632041da906cb41b2906cac1bc1f3d07cec1d7700b984005ccc18b107abb2e7b5ac1711a81b7d0ecb548041b7a7be004d01e6f079c41e7507db81f705260649c38803698c410a5075a32db1b05cc01a61073941a81921069062b1c881c69070ac1ba3065f41c757390798c1b2d00fa76504021d5001))) (cond (Nat.blt j 28) (cond (Nat.blt j 27) 0x698b2c6c1c8db97a04372996011ac064dc6a0007c881fed1aefba32090436e99601c7dba6a0419f337dfa65429043721d20137d065fc193b006ac72fd07f9418ea06790036e6181077ac1f2307da41ee9073c418f607e941ce7072b41c2f069ec1a75063cc1a35069841a6d13e060a436e1ce013653284a232d074e81d6000dc876041a371606eb064de9f1d4a8100da73504ca19c05901a39069b4193b47606594caded4cb4c8c01a507b901cec0f77a3074e1c063fc1fa2063b91903e43a41dfc07ec41d3c3d0361068f03073f0192836800dba320401a30f50f86818fd063b81fa0462063b03dc39c1dfa07ebc1d3a13b07b881cea7a1074d8d38cfc1a3a401f7e073801822074d1b98029d4901a3d952a041a6c069c81ca407fb58c53e47069a159002e9cd414a87ec6e278d8e9fb65681074d01daa07bca9fb2ce8106eb41baf7a832a760a058f5ea1baa92e14e817ab012063d41a6662b07de05ed0e83b418e40ef0bf07ae92c01cb87fa0639c2f41eb807fac1ce2063e98b1e803b83a54ed7a4467d061a1f901cf6067f0c9c036a1541327328da532190419fc060bd3d54d19e41ce6001f310ea0e40e51780ed3c18f20638c1f75437063843b02f01def07e901d2f13007adc1cbf776074ae8f5cca8100ed73504cc81a2d0c1bad0699c1bff071e41fb006449e43107acc1fe6 0x5b065e01aef060b402150d414bc06ba01ca207cd0286707cf01d6407d881d74066b81a6a3a30db8548041fb93a576cb53a06932d4e81eb8f95b04ed4de06df73ae1e817fd0edca4805b872b6e1e8101448196f4b407cd14a8024c8541074c41873064f41abf06b941f310a1901f2907c941e75079cc1e71079bc1e6d00932050418ef06ae81c7206ad8196206aa818fe077981dee00cba70047dc1f69070a4f8c1d7506dcd4dd4f00321d08100ca74205d3254e8100cb74005d2e8ca8106cc1bbc5a8574a532a05fed4ca442c13b974b853a041df50a036d02e9764ec1ca5d93b059e1d3294a81074f694ae46c1001eff07c841f25064941f69072f41c35070c4186f7b56377e106efc282a06acc025d50016ef0649c1fe6078881e20070a02b41c26065b03a59a8ce5ed819fa7bd072a8007ff07881f2307bfc1efd0a0c82bde33400fda32041f3a077f81df607ca81bb6fea32190403a98d41066f15064e5ebc192007da81cf6072e01c2c00ea981041d2107e95ebdec1f941eef078ec1bb90af0a0907f8028c81410750ea8548041a792ec17b6e8c241074c05f8206fc01962268264001df76f407ea41c272231bd1b40e720eacedc1a69072ec31d4ca01001df56f207e9c1bad07cc41f7d077b41ff420196300fba3204196e5e80ea1a7076f01a68067d0282d962db1b04ecc69ee9950241) (cond (Nat.blt j 29) 0x41df9077b5e06ed41bafa6b832a069b2d4a810f4201e71001fae438eafdc7a055ce9bb6d681a6ed95a041de706ebc1ba974cb52a0692e0ca81b52d91b043b41e6a001fc1f419ba0758c27294ff07ed56941afb07dfd5d41b2b06b8d7ed6f01dad065c55c01df353c00ec41ac1bb807e07c066e53f81b2a06cc0283a0a0f01f7e076981fa00a2cc1f76076c8f90186e06106306206ab81801fa66ef5b769db614e8100db857041aaedb5321904c3b61418a8066ac1881fbf00dca7705be0194cb01abe5b76fba4cb82a072fb65681071a87201e62001dc1d419b20a0d53dc1b236e85b007dfc2833075d418b7077a41f6f0a2881f77075fd4c0688907e941883b729a01779a4c752a04b0bbc7ed95a041de406ae096f5a6cb82a041c65648210a06e0b646c1078ec0065e8fe41af8060d86a1b88fc8ff85fdcccc841ab2001f6f075dd4a01bc1b419aa06bedb813bd5941ab906aec1d6d07d9c287a066bdbe9dfb2bb61e8152c57c00a65240429884201076f2931d8a8152cecfd97a054ec376d060b42c17af6e3e56c13ff001ab4067c8036e9d41ba4d93b0579d4f4182a6e47640018c19a006bc5ad93941ab107cf4287007d941d6db8d764a04f8402e150011e2069dd7e8182900db7510419a2a4b753a0419eb764766bad753a040301b793a53727c0294c8c100da534041a6d07cfc2872 (cond (Nat.blt j 30) 0x1073981a3e078c10c4282c5ec428067855fc406dd1dddfec2e03729920106db5de41ce342a57d0b65aec85d93b0400a0a436e9d20157e427c6db85a055f909d6850a50a800a1803983901a21566076a81a419ba06cb9dc15dc1ffc5ec06d88fe419f343a0b30a2d41e3e1be07bd15881fe65bc0b40779019260a4c419f206541080419ef074bc1ded07f8da06db418ab7377eb3402e9cd8128e981aa8066c08c0f066b82e803fa5d010668485b400fda9505dbf6568100fdb95047bc03edd8c1660063908815871dba4ec162200fec74041a395a24ee0019e6074881be006f902d9dfdce87e91a18f47f40075fdd95f85fa419e5077fc1bbf77e7ec63464a832a04312707a9000b7067d14e41d2707ee41de107edcf9c2b96e818b76e87a563a737001d7c066b01b2056906d901cfe074881de000da834041a2d0eda748042b02c0419ed5cd18dd4bdb95189d2e94a811f6a52d91b051a40073f4032dd8011f052b068b80076e55a95ac300ecb74056c41bb87ef03b2fe62c1061cd5a9cb118d49e953646c1068a589400a0982b02a819e706ce1bf41fb4075c0f7367ba1a407ae94a02868076a818ec077f94b01fac5a207a06be01cf2076d01fa407ea819ec7375757bb068d9ef5ec9ebdeb692d4ca8106bc5ca58b1aeb2bb6de815a9568065fd6e01d5631ce019fe1419ba5630605f1fb6d681 0x11c28e307cf480648028e70769c1fe5078d41f7706ef5980021509412c1920066c6152e4ec106fed8d9780ff10a1daa0ca81c7db85a050a84c10901aa742275db93a04d981ea43f10028a1067a400a1f968000a1fc025d8dc100287d0a1ed40679428b907ccd5f418f60759ddcc1a731828270a0cd4e01de54c19b47ab5b2075ad3c028bf068ad1981ba7075f41fbb07ec57dc1a64b9321090418f642c06fcbae3e4ec106cb428e8258a98b432d1881b73641e7d3802190941065d41ef05b11800a1e428774019e10a2d41f2f579063c81d63069bc36e0ca0106ea3ecc842413e600fb835041e78069f81b724770002e4c8410c006e8c1cef0e106ded0dc00a2fd932cca816204386233d0d9892152e4ac1069a850ca8548057e15c9a001d38076d97d97e59a01a68ca8db5b057d98869b6cca816215ff0609800a2b419f943406dd41f27075ac1f3b074d4efc1c29070841bb507cc41f3706ddc1c2d7615ec0698400ee07fb81fe6077d83b01a29067ec28aa077b01db2074f01d3406e801b7a067e15b81b3a064b81e600bb070a030a0a01b6626300db984041b7146a43242d5a712706cf41a3d0794300b806d842e55f9de10cc18bd06dd48941a6d435003b03a81a2756c07fb17882e81dea064b019f606de01d32076c019f9077d01fe407fa828225765f206da01bd5f5dd8707fc81e24579)))) (cond (Nat.blt j 36) (cond (Nat.blt j 33) (cond (Nat.blt j 32) 0x100ca760051cc196a07506adc2981a27069f92e42930077c0282e079f81fe0076e9ffc329d52010eca76804329d8a010ca7218041efea75b93b041d270ca6408045dd8841bbe46c06b903b69da01062a01c631def818aedb8f93b05ba1bc7b3f6ea81854d93b043fb1da01c7ed85a04007a070e41ee5a7db32a050c40181bed07e9c1e01dc19f80a4841de107ffc1e6f06fc41dab0778c1d61074f41ab5071d5f8803721d017f30dc754804190193975cb93a051b9b941be2ba7f95b050bc1aa70028fe069a92941be60737028f807dc9d064d41da659ec8286647c101d384a206f90371d8a010739d8060064d50fd188372a1a0106a900741e7f0a5fdebc286f5744c1da706f52c0699d2899a12531067803073950c14c01bb576ca84a041dbe078a90c94d02976535001a654a007685eb41aad4048402ea15c1076d81ff40a1b15c4032a1c015eb3d952d32952ccac1663076881a949c19bb079e8297a07e9002550c4106a067a98064b57a803e50d41462070a0cac1cee06fb9536cca8106e8d0a039d8860107e901eb276db84a050a1dbb5528100b8427041b61070ae086e42c14b9a8d532a054a000612828e607d80b0648c1d7406a813060067841a3847306ee943f9541eac06ac81ba606df03b5d8a01322072d5780e00c079b8296e075c9df81a7e0a1b036e9da0179d066f81a35470 0x5d32cca81064b8283c0a7d81868a64d32b0406ed72f001e2f07ffc1f55070ec1dfd5a20a5bc286d07af41df90a5c428f306fdc1c6f072e41b250a0c44cc28270a09430a3dc28f57f14bd731066ac9064ac021909c107e900077dc28f106c8c1cb7077ed6801bf506b8420a69c807e840070e01e7406a901dfa57f06fe01bfc060e82b0296807f882b4296c078b0286a07ae8296e064a0031d88810a7bc1fa10639699318ac1064a42c41f6800ea6440403e991016ad00865470419651291818bd729001e6e069f81df457906fc8032e9801072bc4881def0a3a41afb070c41bf5060cc294296107eec298296507894286307acc1f69066843a9882010fa6208052c44969bfa56810ce728a6c754a05f8c2833062dc19206a6001caa203a9c8601077a428e306bd41be7077fc1fef726064f41be972106185ab7d832a069fb61681071dc0077f01fec0b206a0b306b8c03650d41065d5b0600709c1de956e06fac1e63068c8182907b0a4dc1fb107c065d01f65cc842410a4e8283807aa01c2a07790293c6ac2d1f4338a0a5d01ca407dba9ee0ca8138006099aa85a329f652c106ab01aed6b400a754005bf418bb6f507cd31d764ec1062bc3b1d52016a7a6b732a043c01c7f071f4c6ff7b5775071b5be4e12a52d6fd0eca5480400a807085db81f650710a4b41fa7072065a9bf11581bfd) (cond (Nat.blt j 34) 0x1401df01290f20a6b828280f3067ac29b2079c828b007c80286206c801e3c079801eba1f60a7dc29ec075f83bc1d3007f981b39067b01a3406aa57969db64ec176e076b418b8073e5dae8ca814fe1630a4d8706e801c3a06dab6a3e4ec1066b419b807b068a01f15c800a6b81e6e0a2b01efc201b2106bfcc077b04943b829aa0a0903bc19e70a0f81afc078e01e3c1f20a0d032e9da0106cc802e9d881074a81b6c72463b0a7993e81aa306ccc19e607f802932076a31db64ec1081b7b070d41b65066a428c192800182c0ecb7680418ab76ffecba99052c41ac7d42901ce0073895d4294cac28dc88006be050779429a70799c28a507bd41af5078d41e390fe66c071cc6941b670a0b41d25069f96e9b91dbc32e98a010fcba6805ab9db0029d8881062d01d70060981b2b76a001e310f95b60a8071bc2075bdaf4193f0a89c00a2078c03e16d41e323f06ec071899e029c1c6e07aa83e41a79061c028f80e20a5f81ff80e3066ec3901a41e620a2801c720a6901b2966f066f3a4c8424100e9535041945bc03b729011ae071941dc032e90810a3f01f3040183f061c03bcf060cc1cb407d8029ab4ad00db322069b2cca810eda62804806bbc5075dddb6cca810f5b85f93b069b21528106d80286a53907b900064ccd0a7ec18f100c642505bac031d918106ab8283b012dd5a9db2cca81 (cond (Nat.blt j 35) 0x10a9e000a0b41e37281b6e0a5fc8cc1b3507a9c28e3064965968cac10a7b03b2d9601066c81eeb0a1c41da9164070841bfd0ecb72805c9402e1c881066dc19be0608c28b900584506da41fb6321760b048b41da5078fc1ee70ecb858050981e32069d81a7a06ca81a607f207588bb7f698c241004f48a81b3712606cd029e20a0f049c19ff06437f1440688110c18ed6a7675a8d953a0400c1ea40a1d13e01cee0a1c01d66781881e720a7984ec8a01ba4072b8192d6ee0a181cec1d3a768062a419fc00207a8c28734f7073b4286f0759428b7741841b31079c429e513a6fd73b767063a9bb419fb072b418a80a0fc1d3901506007a8828e006cc01cb8079c17d426fc73a73b0a2d818e95fa5b401f0a7841ea10a2fc1f2f6c1b3400a7651041e6e5f3064a84dc1ab73c29324c1b601200a6f02836121067e4287006cb81cb606d9c19fa530281ba077d5b26ea77b064d45ac036e95411fd0a98c28b3068a83294ca015f576cb54a057d5db2e9281074b3b2fe56c19854209042d45d01b3600a420205e9832e88201073c8193c007ec1b2854dc04b819f1081b3e0a6e41ca7077d4186c079957a9cd0283106ab8606c9418be141c3d6fd0c0079d828b406c901cac4b75a3073b800688c1e750a19429b72fe33826106a9e95364ec1069bdcfc28a800206c844a81e3706e8c1ab1068fc0141b23 0x429b91a67a8060d019700aadc19f5077cc61c1b7a064f48072bc1879070d4500cba33042064f41c3e07be82f81a267e006ea0a001a01bac07b942921079d41c650a1ac2f72ebb4ec107f9000a5fc1981baa07b8c28ff065b372990a41060bc9b81b777a30aac83a14860100e8754041c2e0a6e019ed06dcc1872079f81961072a13991fc29b2067b819363029f807c9828ac081a2a261551f81e70064f42866001881ba607afc28fb077ac28b3079f45f89ac2aa71c19360b97218041c3607bc82d819fe7b806e83b2bf4ec1a64fd3b04c825f28ca810ec97580400a3b42aa10a5ec1e6d701ba007ae428f5265079a41c39b97d64b065ee8ca810a0f7f6990a4107da11e4ce41bf832b00985806df01b6a060b029ed078dc297307ad428f107bec28a10a69c5d0297b0a194283f0a0dc29e70a0ec182d076f4187307b8403b6e9413f7064c4361486014b907b9c28f70a3d55b6172d9281070c01eb685db64a051be1725d281066f81ee2067ac19260a9e036e5d601472076b40441b75079b0192f06cf01eae0a3a8192c0a9841ef40a1e81e6a0a6808e8182506d8c30a3c0186c571064d019f300eda9604076d7f60a9f01b3f00e06dc8506ce02831078ec29a323706ce41eab0a39c19291829f11c1daf0a5f45a90c5cb029e9066fc19e60648428e100874200419b8008754604021508c1))) (cond (Nat.blt j 39) (cond (Nat.blt j 37) 0x1066942aba0a3dc798283907cf654e982c1078b261698ec1067e48614c281002981bea07c8c28f70a4fc1a600a8dc1fa70a7d478800c841412ae6784019b30a8d028b40a2b81e2a061e818e04429660a5901f26068c019783c1bb7066ac1c14a00299094100d87540539c1cb200ba655076e990a41a64b32b07ee990a41ba6210904cf3b6cc824107ff06b01bf20076212041f2ba64db3b069932cec14bb0eda658041c7e075a81be897da32a050e12e01c69001dc1a3166a0a29832ea5601077ec9fc19a400ba631042a2406ee41df607ab01eae07ce06c46065e8032614010a1cc1ca707c8c29e50719c1c7f0619c3726160106fa01901be4fba6309041f234ac061841c714f90029ac1820a1c12a01e780729000a8b42a2b0a89c6b01c01bb40a0841b41eab0a6fc29af07a941ea1065d43b261601079f019eb081ac1a2c07c801ffc077c81dae066fc19e00678400a8941b81bb207a941be1061ec29b307a8c19730a8b41f310a2dc9dc1def1aa071c41c670718c1c6d071bc18610a2a53d4183a060f42829009630304006c06ec01b7707ba429250659c2a7c07a8c1ea507cbc1ffd0a6ec6a09d41860541bbf0c292b062a41e310629c1d25067fc2875065bc19620a3fc1e79741a337019fd062bc18b3062901efdb7da65a0404c9cc1a81bae06df029a307a9419680a6fc1ee70a48c19f4 (cond (Nat.blt j 38) 0x402429b20080a6d401c29b60060a6dc01429b80040a6e400c29ee0020acbc02e80bf0708c2a34102ae700a93210402a58941002f01c200a8c4b941be707ce42975066dc2d01a6607bcc1ef70a8ac7e1706c0a99418fe07bc41c2f06d06fb830a3ac28e50a2fc28bd066a93841aff063d803b2e941066c14f8297c0a5e93d81f3c067853dc1a66066b819af07407a2b90110a3bcb8c2e81bfe541a82a6306b06fb01ef1070b41ef5063f01be507cdc2973066d42aea0a49c1fa10a8bc2c81a6407df42923078ec2a291f607b9c3072f41cb3072bc2c41a7706adc18bc0cb8528041a6d063a018ec0a5e0007b94f0a3b4b842e01bfc4c1a02a6106906fa829f10a8b41f350a5c41a6206f8c19b3078e41ef30a89c7d01be207da41be1069d41be50ab07b9c2d803b2e10106fd83b214a01292a81d84063ac1a61066a57d83ae5d6010a5d019bb0a7063913c41c44a81a7cb9eca6a04182b07307506c002cc1bf706ef4a0a3a0e0a7b01eee0a888af02c818e7dca630904df01c7dfeca30906df28ca810730741419a3069dc1a3b00b75200429620abf2152d4ac10a3002b41bf106ee01f2a0a59819a80aaf41bb70668c40a388ad88742a36781bbf0a7b01ee807dc029fc1e90abc8187c069d02b01fcddc296c0ec9748057b3725d4e41005682a336c1ebf0aa06fb81ee5063b01bb507c9c2963 0x428eb076ac28775fa0c25f93b1001981ac1a41841edf0a10790750a1dae1364ec15fe0628019e8067902b27da532090694f64ac16210a2c57f81f2b001c419da060b41a7306dc81f2a7b55fcfdb85290428afeafdb7a04b801830001981c81901de9479066cdbbc078185b077641d9606506806c06d7c18d35c1a3f066f818e11b623766932506f9c1b6a0c1f380a1c08e1fdc032e1501067b5fe51a9a881f2d6a0279072d41cb1201de72419b10dbac44a0069a52ac51828fb1c07c1d14601d5906306606a06b741851548d41be53231b40ab881de2077819f9fe11a5cf4de01f2c07c901cae6a167f076c81cb477a26b278072c07077988066c031d842016e90063100051f41a664a8c6edb5a0432d4c6010a3dad4f64ac10019419e30699cabdfd8006071f06468a401b41cb3076fdda948681066a1b891dd289bac28640a3c84fee9764ac1062b4041630745906171aa0036a5d0100dba93071b6a56810a9ac292766c676076d42a37076e59c5fad9b59cd9d00153075e0021676200e7003194d0100c6c1b6400b6c1a3200a06306ecc02c2ab300b38d7fe00a301d7300a0a780028707d9c0241c2e008076bc01c1db400607f940142abe004070b001470dbb40201c29007070dc02029ab00b078d00281fab00907eb80201faf00707ec001828ad00907ef803029af00b0a6c002829b1)) (cond (Nat.blt j 40) 0x10b70a90a50b00ac0b106107ea41fe76f4078d470acd41e33078c5bbc18697ae3e9073fcce9bc8dec1e23c6db83a041a39060ec292c0a1f02830078d8700cb93405394c0cb32180418b300b832704b63827c6d8e5e901db9a8db52a0400ab0a60aa0ac0b10b60a70b90b00a00bb07e8dbb81e2f07f841a26582ae30ab841fa1062bc183b2818360a49c2877853b92b0502018ac0c864180418ae073f46068c9fc4dcccc9515fbc029d048107de83b69060128ba4db53a041db2001f6706efc28ef4800a70b30a5062b12e818ad0709400a307e07f0a20b90a70a60a40ae0b20ba0a8078381833c86d95b04321886010086421041f786e36742818a84b6062a41c217a177c7ef7f577d77f7a20c8321805fd7e54c8241532b90b041da9c8db53a04006b0b00700a707f0aacc28f707dc4962700b5325041da60abdb1b6d4e8164cb52a05ae400a20730ae0670ac0a500cb872041826067fc1aa306e841ba236007d881c232ff1b20a4c019fba6c853a0418782321764ac17e3521b90b057fc7075fe9b6d4e81001d01b41c01981f02a02981fc1c81a6e067b418f00678018a800db85505ec419ef181b7c5cb06ff41f34067d76d48424162800b83230402d4c9c10a2de9b2d4e812f3001d819c1a81c81ac1b01881e81f028019960a2060066e818a2067982b29069a019e74a12418ad068b01a29 (cond (Nat.blt j 41) 0x4191f481c7b063065d41a23741ab71d126a341fe807ee82960101a6606cd41e7ca74b83b05db01a7e0bc060ecda9b00feca4041f32063802a4dbc2e800e80f00f60f50ea0ee1240fb0f30e20f21280e70f412a1260fe0fa0f91220e406f94282f078d4032e19c10acc01d625ec00cba9105f7828b5601ab200ba84304b2640a3f0707ed0024840c10a6dc2939006541205ce01d6207bc802ea0cc1065b16071c81af100dba77041afb64a321a0572c2d5de8cec00f50e70ed0e30fa060fc1bf67e79854109041e6f525068e76e950a413a100a5412044002f42ec3ec38c39c3a43883d83c43d4d0659419f30638c2ba43c1c6b98532090428f106dc4197a248068d4df832e9060100a8412044060e1f81068c82817e05290a5f2e8f64ac1003d42aec07e90800921050400e10e90b30ec06da81973067ac1e64064ec1be906fa82941faa07ec0297806090290407307bf000b90b10be0e00b20eb067a818ba064c1506b841faf068b41e63a7b864a0428c182207df9d2d486810a4941ef90a1070003842e82f42bc1d340a2a81be206f8c00ee0b60ba0ad0ae0bc0e006af40214c941070f772a482410a5c41be006efc02a15081074c0192c06b9428192948681002fc28c1bb2068c01bb006ac000e20e60be0a266306ecc1a2f06ebc1aaf001c419ae0800e60a10e80e00a60b40bc0bd0a20ad 0x400840c18780042c1ff2004502821005139064d00144956f00184dc39d9060100712d07ab001c4c003b6610100512a128073c40144ec49aea4842410050fb0a4c80183e8292f0090f900a93250401c48002ea4cc10050e900da9330400c3cc3f2ea4c82410021400e80f50f00ff0f812b0fd0f612e12c0fc0fa0ed1240a7c418f8064d0292706fd81bf7075ac2835078ec28bf3ef06000b8642041bf9367062f018bb071f418af079f9dbc1d26062fcdc818e4374a6ecb5a041c21003ac3a84904844a44a03e43d43c43dc4ac3cc3b43d83f039449c3f43f81942b345f00a0c81e3806fa0d9c28ba141d661829240a4881efa))))))

theorem ok : empty (outer blk 42 700 43 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_case1Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 42 700 43 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v566 : CC8.value h 566 = h 2 3 6 := CC8.value_turn h 2 3 6
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1435 : CC8.value h 1435 = h 5 9 11 := CC8.value_turn h 5 9 11
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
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
        exists_eq_left, v3021, v3038]
      cases h 11 12 13 <;> cases h 11 13 14 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021]
      cases h 11 12 13 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 2 3 4 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v566, v3567]
      cases h 2 3 6 <;> cases h 13 14 15 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v566]
      cases h 2 3 6 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1435]
      cases h 5 9 11 <;> cases h 1 2 4 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292]
      cases h 5 9 11 <;> cases h 1 2 4 <;> decide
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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,false),(3038,false)],[(3021,false)],[(564,true)],[(566,false),(3567,false)],[(566,true)],[(1435,false),(292,false)],[(1435,true)]]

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
  (cond (Nat.blt j 19) (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1004dc2d90ca01004d42990ca01004cc2190ca01004c41d90ca01004bc2150ca01004b41d50ca01004ac1950ca01004b032e54201004b41d8c820100494190c8201004a003fb6d41002d803b72d41002d003b72cc1002c80372e9c1002c00372e941002b80372e8c1003f003fb6541003e803fb64c1002a00372e541002980372e4c1002900372e141002880372e0c1002800372dd41002a403661c410029c02e61c410029402a61d41001e00372d8c100900b98630401c02a619410028802e1d9410028002a1d8c1001f81e40261d941001f01dc0261d8c1001a80372d4c1002d8036e5401002d0032e5501002c8032e5481002c002ea5581002b802ea54c1002b002ea5441002a802e61401002a002e5d4010018c0261d5c1001840261d5410028802e595c10028002e59541001f802e5940101e008765504070021d94c1015009874504060021d91c1016008764504050021d90c100000027c100dcb330403c021d8dc100d008763504006900b953604006700b9534040000001f040261c9410040087625040000000f04021d88c101d00b9522040780258c80101c0076320040680194c8c10120084322040400210c80100e005432004038019084c100c006421104028015084c100500a32150400c024c854100400000af04010c84810000003bc100000df04000000cf0400002fc1 0x7b64c8641009b3ee4c8641009ab6e4c8641009a08a661cc86410099bb54c864100993e54c86410098b654c864100982614c8641007d0993fb72c2410098bfb6e824100983fb6e4241008fbfb6a4241007b372ea4241007e87d6a61d8241008e3fb654241008dbfb6cc241008d3fb68c241008cbfb64c2410078372e4c241008bbfb58c241007b079e61d8c241007a879661d88241008a3fb4c82410089bfb6c424100893fb684241006cb72e8424100883fb644241006bb72e44241007f3fb4c4241006d661cc4241006ce61c84241004e661884241007c769084241007bee9084241007b765084241007aea5084241007a6610842410079ed908424100796990842410078e55084241006fbf4c84241006f3e8c84241006eb68c84241006e2e8c84241006dbe4c84241006d364c84241006d83b6e5601006d03b2e5601006c836e55201006c032e55201006b836e54e01006b032e54e01006a832e54a01006a02e550a01006a436d8ca010069c32d8ca01006943698ca010068c3298ca01006842e98ca01005fc2e58ca01005f42e18ca01005ec2a18ca01005e431d8ca01005dc2dd8ca01005d429d8ca01005c02e54ca01005ac32d0ca01005a42e90ca010059c2a50ca01005943210ca010058c2e10ca01005842a10ca01004fc31d0ca01004f42dd0ca01004ec29d0ca01004e421d0ca01) (cond (Nat.blt j 3) 0x40366361a9876390403a4feda5390403a2fed95390403a0fed853904032edcb853904033c337987653904037afedb439040378feda439040326dcba439040374fed9439040322dcb9439040370fed84390402fedcb8439040327a98743904036afed64390402f8dcb64390402a9a9864390403242ff98764390402f2dcb54390402fb98754390402fe2f9a9876290402fc2f798765290402ea33afedcb19040338fedba19040336fedb919040334feda9190402e2dcba919040330fedb6190402bedcba6190402ec2e7a98761904032afeda519040328fed95190402e62e19876519040324fedb319040322feda3190402b0dcba3190402fefed93190402acdcb93190402b5a9873190402f8fed6319040239a9863190402b42af98763190402ad98753190402ab987431904023198643190402ac2a798762190402e7fd942190402e5fb942190402e3db842190402e1a9842190402bfa9742190402bd27b98742190402bbdb642190402b9fa642190402b7da642190402b5ba642190402b3a9642190402b11f798642190402af27287642190402addb542190402abba542190402a9f9542190402a7d9542190402a5a9542190402a398542190402a1a65421904027c2a2fed321904027afda3219040278eda3219040276fba3219040274dba3219040272fe93219040270fd9321904026e 0x1012b94ca4c6c1012bd0a1cc681012b50a14c681012ad509d86c1012a509d8c6810129d5098c6c1012950994c6810128d086e82c101285086e42c1011fd086cc2c1011f5086a42c1011ed0868c2c100efe18a4c2c1011dd0864c2c1010e10ce1da442c100ee618a442c1010be1e4c4281011bd085d82c1011b50858c2c1011ad0854c2c100ff11b3fb72ea4100fe91abfb72e641011a3fb72a6410119bfb6ea64100fd1193fb72e2410118bfb72a24100fc1183fb72da41010fbfb6e9a41010f3fb71da41010ebfb69da4100df50e3fb65da4100decf9b72e5da4100fd0f9372e1da4100fc8fb77261da4100fc0faf6e61da4100fb8fa72e61da4100fb0f9fea61da4100fa8f976a61da4100fa0f8f2a61da4100f98f86ea61da4101093fb6e96410108bfb69964100ec372e9964100ffbfb65964100eb372e1964100eab72dd964100ee3721d964100ed8ec7e61d964100ed0ebf661d964100ec8eb7261d964100ec0eaee61d964100fbbfb6a524100df372ea524100deb72e1d24100ea0e8ea61d924100f9bfb69524100dfea61d524100c96a619524100e80dee61d9524100db8efbfb72ce4100ef3fb6e8e4100eebfb6e4e4100ee3fb6a4e4100d9b72ea4e4100ed3fb6d8e4100ecbfb698e4100d8372e98e4100ebbfb658e4100cf372e58e4100da8d97e61d8e4100da0d8f661d8e41)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x1016a21daa56c10168661e996c1016915fe1da616c1015cb2e3692c1015c32d7692c1015bb2eb652c1015b32e3652c1015ab2df652c1015a32db652c10159b2f699281015932f6192810158b2f655281015832f615281016b2a2e55281016aa9ee55281016a29ae552810158e61ea52c10158661e992c1015914fe1da612c1015894f61da552c1014c32db68ec1014bb2d368ec1014b32e364ec1014ab2d764ec1014a32d364ec1015d29ae54e81015ca1ae54e81014b661e98ec1014c14ae1da54ec1014a61d254ec1012be19254ec1013eb2d74cac1015a53e32f58ca81015869ad0ca81013fe61e8cac10158e6298ca81015865e98ca81014fe5698ca81013f13de1da54ac1013e93d61da50ac1013e13ce1da4cac1014dd3c61e58ca81014d61658ca81014cdd658ca81014ad3ae1e50ca81013b9da150a81013b1da14ca81014953a9da10ca810149610b646c1014820cb646c1013f94cb646c1013fe90b4c6c1013f590ae86c1013ee10ae46c1013e550ae46c1013d14cae46c1013d9cae54681013cd0ad94681013c50ae4c681013bd0adcc681013b590aa46c1013ad50aa46c1013994caa46c10139dd0a986c1013950aa546810138d0aa4c681013850a94c681012fe10a546c1012f590a546c1011f91e61da4c6c1011de1ca4c6c100ff618a4c6c1012d610a4c6c1012cd50a4c6c1 0x772fea6c101bf3b7eea68101aab2f72a68101be3b73e62c101bdbb6fe62c101a9372fe62c101bcbb6be62c101a832eb662c101bbbb7ee9e8101bb3b7ee5e8101babb7ee1e81019e32f6e1e81019db2f6a1e8101b93b6fe9ac101b8bb67e9ac10189725fb5ac1019fb21fb5ac1019f19de61fb5ac1019ea1fb6da81019e21fb2da81019da1fb69a81019d21fb29a81019ca1fb65a81019c21fb25a81017cf25f6dac1019b199e61f6dac1018eb2e769ac1018e32e369ac1018db2df69ac1017a725f69ac10179ee5f69ac10198321f69ac1018fae1f69ac1018f18de61f69ac1018ab2df65ac1018e2e1f65ac1018da1f729a81018932f6a1a81018c98b661f2dac1018c21f2e9a81018ba1f2e5a81018b189e61ee9ac1018a989661e9dac1019a3b6fe56c10199bb6be56c101993b63e56c10198bb5be56c1018f9983b7ee5681018f3b3ee5681018eb63ae5681018e323ae5681017a32e3696c10179b2db696c1017932eb656c10178b2e3656c1017832df656c1016fb2db656c1015c65db656c1017aa1db656c10189b236e568101892a36e56810188b1f6e5681018821f6e5681017fa9b6e5681017f1db6e5681017eaa32e5681017e29f2e5681017da1f2e5681017d29b2e5681017c9db2e5681017c2a5ae56c1017baa1ae56c1017b29dae56c1017a94c65dae56c1017a16aa1dae56c1) (cond (Nat.blt j 7) 0x127000da637041d81b549f6990c241da643190401d908010b86428041d51c41d0c420106e341d50c2013f70b87528043ee1d601527631a06e3fb1a81142d484201b5c642a049af193b4ec15ac0085d0c2815f20b87218049b404647801d50cc1da6543904021d51011e7001d01d5cc10c0ec81959f18d832a1ca010e50ca8748048e93a8e06946622866e00b654406db2a168117ada85439053f76550c241d954319042e150a0127606431080509402dd89010b7621804c728531a048590c2810b7210804062722d4a90076423053a0bd002dd91010ca8648042dd08201a86d95b05098c4281d95310904043773a0b87328048891e8fb91a0000017c100a6545047b2d72992811ab242e1d52012e42e2da63109042d508201427310a0403a46363e6eca63190772990e412be1e40b874280400c681ae0066738f000007f05ba8dc8db0deb72a19641075caed98a057e02ea192013ef4af1ab0b7642805898ff800fecba8059803fb2e20132b0feca58043fb29a010feca78043fb2a20100ca9810400000fc1000004f05af0d93729d964162733b067dca54390402ea198100ba876042e9952010ba7648042e9d8a01ca6d95b046b889929b72a10e410ba54280488002a1514100ba85404072aedcfbab040728edbfe9b040726edcfb9b040724edafb9b040722edcfa9b040720edbfa9b0406ae (cond (Nat.blt j 8) 0x51e1cb002e950015210edb54805a2b647c7306fc0a6109915c13d8eda12a54e810ba84280405b53a70c021d904106c0a006a5419c06f773d00764260433260a20da86480406ea3a24ee23e44e3a400a8537042e14ca01853a91b0614ea42c1065310804f8cff60c6a42c10640ae076210806db695281864a93b043b6d8a010da8628058ae0c6813aa2e856602db694e817c3b6d9201012f07e8c5f601f9432e15201392e94d07e16c8af1ca0716e1b656c1229482e94c601068f9531090405324b8378211b8da64a0400c8914c12d90ea546812e907c002e94ca0174ba53a057a81e592a54e8143ba51a049f1b88000dba5106e1b696c11f9b7da54a06e36952810cb8648043b6dda010cb8428055d9dae952813710da64280432d90a016f10764208054a192ea0e8164ba53a0590ea42c100432000610a442c1b85d93b060caa42c15ff36f0cb832806e0f646c1531a90b050a0c4281003b6e1e010cb872806e36596812e146900290f886f829c1cc8c15c80009543504aa09c9af80cbeda6a047904811c05fa1aa54e81010b12c02e5b8006bd0632250b707d72b060a965439045921ee596810018c032a1d010ca842805dc14a8032e9c413310ba7428053aa9d364ec1003fb2ca010fecb58043fb2da010fecb780429028c9e8eb9b882881f174a443c3fa7a76b666c6ac06f13c47c 0x56e5dad50a8100b54220429d886010ecb428050f4dfd7e40061901c0187a1af07932652200ed98404cc54d55e41877062843b6192010a86418041843a018e40065422051a9ff9b6266204fa1b368c929ee1928177d0ea76480429d882016e35fb006320004da7ed95a043b6552012e2c86d95b0429d4ca0163e0ec864806614c8241d86f95b07b23e56c1ecfd87a05db214e810ec7648040060c1c56643a193bbf654c64116cecfd98a045a83b21d2010a74208057f80060ad74fd7ad1764e906185cb4db43a5da4bbc700edb95055303aea1e01dba8659047a9d803b2e9e01365cbed98a042b407fb72946d0609513677614bd7632e900cba70043b729e010609d3d5e94385df428ca16e4bf2418394b72180cba64804b90cf9ce82a190a0173133f1a40db8648056a86f0fa8fc83b6e9e010cba42806eb65928101fc9ff080097653052bdffd3b5df42e5dd41eccf5ce4029d94c11652e24b8060c1eb86f09e12b12a02ea1d2011695a30ba6428042c818300ba3ea3e872eb8d964a042812b407f6000006f0539dddc2cc580af52cc182b7f9baed98a049164cbaed9b042d43b2e1e017284a800ae42adbac4f8036ea4417f213b4ac52606099dc19915b93a92d06c0ed1cd8036ea0411bb0da87480436a1520152b0cba8780432dd52010608d6f402a194412be00b76510432dd0a01)))) (cond (Nat.blt j 14) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x13b1060ad0bc9b16acabd88d9e419210648c1823064c1cc49803f0e3403b2e901062a83b29da0124dcc2cdb0c864280402e19081065a93cc3b2d92016ae6a836c1200b653280528c32dd4e0172e0a2062a0f931db656c10b10ec7628042c80062cc18a900ba976043b83c418a057c2615a02a40ecba68043b2e96012337bc3a47fe422063d068c18ac00ba981048e818615f55ef00d953505ca01ec194c82016bb398acfb418356e51ea1ebfd95439041807b32ff662810ae1f80ec872804406c00a7624041d061ed1029c842011eb5ec38067d43143b79ebf72150e417c29884201a7ec85a05fa6b542a04187abf2d6816220018a56af0a76428057f81828062c02f018e4173a6b754a055acddc2f89b5eac183d5a1060946e402995101060d818e86a0009864504182f37b33132d32f0ecb628069ae152810ecb7680432dcca0100b862205ad26150c641008543304a5eaca7d95b043b729a01647a6ed95a041a5155cacff43a988201269b150a8128c43abf65681c54d93b05aec0061f82a818b21610a75428041d5082015383640ab23a77856e7fe34fd9576b842a072e4c8241ed93209057a44ae952e4ec13ae00ecb5404f7290ea542805dae0ca810ec5428043fa9da01eafdc5a04ffb15360ec1003a9d8a012a9fb2d28162b431a05194e9d88407be0ea74280402dd0c41429fb2d681 0x41d002150d417a3066ac8e831d50a012e11ab1370098545058c58cdc8419355e36b91700663311a717300ba84305ac8bac5d8cd07006521005462a431a05272607534a885d5b80029508010c76428076e948641540660063c06e031d88601060cd300a8422076e950e4116e4047eb21a930a056888bad942a0400e3854d93b06e9364ec1caed85a048690c2816a60cba21806eb610a81018cc18e362a931a058a94c6816f3ca5d93b06e9764ec10ca542805db2e9681a54d93b041df1fb69681018a818ba2a56342fa854a93b05daea16810018737bb0f90fa0649c02ea1d0163e2f600a76220432e98a010ed07a0ca762804de4ab018b32ab3b93f93ff667639063c44b3b2fe62c13b02ec06399a0a65328045d137addb656c10edb728043b6dd201caedb7a0402e1c88100b87420403fb29016fa0fea628069bb6d68119cca6150c24107f0e607667323923506e213edcad4c6816b8b54d93b050ec32d50a0100da49ecfbd8dc183f6bf76b854a069ee152810700f452923b9853109040063cd8cd73a112300d96550419301bf3a43ea33437e3002dd88810b75428042dd4ca0162b1667256b9b6d854a0548869004396b5064f019760e273f009532305c8a9ae14e8176b853a05cb8298c42010cb762805eab2fb61e81cb7e93b04cf92c0fc83b6d0a01060c6d3614e810018bd062ccc0f9) (cond (Nat.blt j 12) 0x69974cac100da313056bc32e99601952a31b05ce42148420130bf65d68cac10c972180432e5d60197ba42a040065dcae99ddb84197367f38b9103f90ec9728043b25d601dc96439042e590a01759642a05be021d48601729631a048550c28108721080406b7065a59d5be419f30cb9858043b261601cbeda9a043b2e16012b6667ecfda9a07f6990e41fda6319053c97b0cc00332067ec19f96b76a34b34ad0652a80659dfc4a8c3b05a4c27f0631879ca065d5b84e9c2b82bc02ea15810f30eb762804da1196df2a168133f6f2b7eca5a04cc00067d802e1954167da76b85b043c82ba9f2e16810a91b86ed00300cba72049012a1f9819ee27d0656ac064f12899d8dd85fb8543906152e4ec13a06b00ed7628051ac0065db1f6e168170371d8a0100bf832e9ca0100a87220419fc0cba7080402a1c0811a9067947911c5a851f5eece064c4f26d4019e32726914772691b134c1dbb5afdd8c182f00ed9350535ec07d0619002a18881ba8d31b056907d97920864c2c106300a8210041a0067b064ad99c6d86903fae9e013c3971fb65681c7eb85a043afaff66281019d8192646c23edb8543904bc0187d1b41a517d4717af0a654280419b80086547048fc02550c41066d098cb009854304036a4cc1954d93b06e9b656c106b14032e150176cb85a041e42dc1e31fb6d681019a818fa0f30f2 (cond (Nat.blt j 13) 0x4eb01a2936c37d0a26c38dd7310eda92805e7b4068b8ad01aa806a981a2c066b819a4543fb2560100ec98607b2ff6ac107287cba4a0539802e90d4100ba641041801e5fb03b6e96014e1063f5ee42ddc7802e8c0c10600a40a56b0921a30b069b6d0a810ec92180656988281c9db42a04018840410edc95806986cc2c176c00edca50437298601a64cb3b040065e8ddc19f433773e067c1f81680186c0e86428041adeec03b619c10ed875804d941a8ed421908201a64db3b04d89ed403698d4100a643105bd403b6a5010eda95805ddc19f1068cd0f4f0659403b6e94100edb650418e587dba4a069b6e8e8146da32b30b0690acc2c1a31b30b0402e90cc10ed9858066168cac1065779066071362671975a42b0419e5f6d0a810ed9758040727066e55a557a542f6e500da96604183407633f3305419bc2ff14196258cbde89af925d10714da529631a041801ac3214860133b063e16e80321d50106006147b06277501c8819b47a416f6e07be0cb9658051ec032e59010c87518043b21d6010fc875804afc01d94401c8eb96a065974c6c1ebfda9a0418e5c8feb6a06d93b4ec1014e1bd819a86b400dba96076e990e416ac7c036990c17713fb064bccb019a92ec2fd054310804036991412fa7ff76d067bc1a37db9643904025948810c964280616590a81c96ed3b041832062e00368c8c1 0x418231383ee13a13b13cfda63090419323293fb7620e012500928706ae41a7343f7e9069ecd06de0e06b9c190025d51410695c7063baa5d0c241a9743190418f4eda6439044d5e0087424043cc4910f8006acdde5dd50e5f8c1a751c1b720c87a106b8496a5d698ec17207f813312f1313e5010dcee978c1a773fc001ab07765018e412c772069a8196e06af92343008542604e2c4843e997355c04347be069c001950dc106db021d4ca0106ab1dc8f66276e06ae82e5d52014aa5d4c641dc9753905bdc3b25d201432062f9094c4281087420804006a95dac486616992c11d8e8183e06d85d982e5cca017f5061bc1ab16ed975a64b0421508201403ccf88bdc97319050a8842c001a7f7650ec9828058d1f903b261201062c4021d098173e068d9eb01a3e060d81aaa422062e8ed4ed83f0019508c13b60875428042e5d0a010e8742807725d0e410e9a975439042d4399080006e4357a5068dc1bc18277637657e70608579cef818b33ae3af0f50b5068ecec41a42d0df8ffd3069d5cfdcdd1cc3cb2ff6a68173a0ee4233a70f31c021d498114ed02e5d4a010e8752807725d52410e0003942e88002c8386e3b25a814b50eb8758043fa1d601779e8fcb6a043a1fea16d90a81001a763af06680196c0b97218057ec2cc3a1c86010b84aa97ca42a07fb290e410108ddcc1a255b50a17f147f))) (cond (Nat.blt j 16) (cond (Nat.blt j 15) 0x106da41bfe000002f0419818720b806b985eb6e5d0e41069dc025d95c116c13a25fc86941a707f8126065e803698cc1069ac1b6d0638c1be6060e52cc6ab6e58c641064a000c840c16eb172da65219045bc3a03994f8325cca015f6e5cc6410076422052bc19610a30a001fc1f7018680fd12b06cb018ee069a0d76c069b8b06d981abc060c81ae4296061995b849c9a63b31b0698ed86c1a63db1b0418f3067c43de5d36cec100b6103041e81f509d84281395983a818ba0eca63cb1b055f407e85018600f500ba633041a65009752204c060f15903f4182806ae802d90c41061d4c12006c8418e3068f4025d508176006ce8186806b89d890dc40ee066e03de98ecc2c10fb160217630a05da83f05854f8388182e0e40e657601f843b94fc3b660a010f706bf0b06f0085424044f1de419ff97db64a04325d0a015390bd0668c2fe98f2c2c157000700ba63505ff01aae7be060f81a2c0edba9805ecf6e98c641127dba6309041967105910aa62990a817700ee133001a337b9068fd9f5a8432e60a010dba95805eb5dfc1a25001a7e50187e06e855c9ec1ec9ed81af206b99e98a552f0188c073241a3c67c67a974a63b059a418ad00b97240402e60801069466973a61b043b6e0a016ed7a37253ae0ecb82806e369d28113a77b001abc7a27ae00cba9405e95fac1a7d7a9060b418210b4135 0x5cad8c681eda310906d9368ec16ec4660018a306cd5706b9c5b4a063cc18e506bd579419ab3f200b754105aa91ed780183e56c06e801ba6283b2d4a0106efca070a802a5d541066caa590c241103fd987ecb4a05752b430a05b9c1a3100187c06cb818fe160062f81aee416f8406ee81b3806de86e06eda32090418fb216ac912128700e5b8060d959018bc06bb16f0187a06cb018fc060e01b7806df879d6b03b2dd60106edc947275b964a043f83e019aa1b475b642a044ec18f7e8fda6a07a3f71a8100ecb640419bc0ec64280719368ec10139c50eda6580419b45bc060b84ec5946f4187606c991aaa6150e413b44b45af00b8654040061b41aff48307a6af00a6435042a03a000ab061ac1afd062b41b27060a41b69401aa706a841d418a10e7137066ac3886dbeda9a044dd8c836e99601139602e04c419fb13a1201a5952a30b0421d48201002981a7c060901c0187c132066982f4b0e206bc01a7806a881b7a061981af8060a01b64069d81b060e107f0b506be8196c0a1065d06d85d05cc7175063916f97813815c03e05dc3fb216010f51aa85c964a046a94a59068113fa64d31b045dc1a2e01fe46b01b0606b061dc2f41aeb069cc1a7d06dd4186106bcc18a317f6901c577d4720c8742806165d0a810615b717a09edc1a06bc5b43c418bd0ef567006075067e03c15983b80) (cond (Nat.blt j 17) 0x14eb134166136b75da3b04182c2f906700b9742044dc19f31380018a806ef96d0187e064b81b3e0a062e562063b01b7e130071ec1b62062b81c2206ea01bf00734751c1ba21325284e64e7070b1bb8032e1c0107d068bd4c032150a014bd06ca10bd2ed2e4f76e0fec878041bf23b65681954da3b04006fc8192806ce01e98a019ee43506d7260658818e606de18901b305418a206ee16b98c8196806fa92fc19191c19f8741a13c8a527431a058942b01c232c1c2d558bc3b6d96012c1c200d10610ed9658045ac19371fe06af53e94540063881b7407606c986b01932064901b34624069d81a2c1b81fd4f9060b14b7da42a0404b906ca81a61ee592813c5b7d964a04fbc18f80019018ff06de41bbb407e418cb061e5becbfa9b052d41bae5a40705fa062f01b6e064f93a0ca48817f090cb8758058ac3b6e16011858003a1d50100fec84043a148601c8edb6a044f930018b506d9dc063dc1b7106ecc7c5b0695f31f9964da3b041bb85aa5d486416f3064bc1afd009643104186e06e915e81b245f45e05e83c1926704e83b6dd6011ec06aad3a2df650a810cb7218040064a93a129c18ae06d801881af21785418fe5ec06be0186a06e815d81860063c01b205f006eb01bb212e0cb752804021d49011f25bab75da4b0542b5066f6a590c6413002e5c8814b61f1a963109047c65ca8c6c1 (cond (Nat.blt j 18) 0x568c1bff0639c18bf66b5f506206edcf677641d1a071a50068c402a615411a12c6905dc6945998f8197c06b801a76067c8a542630b048975a30b0499a5d68c6c10cb750804206ef85fd48d49005201a226d0875108041f09ba5468c2c132f26e7f5002e01b68063801bf65ec64666e06b1c317d636067a84071801a6e1fa06ae00298c0c10648c1bb51ed065cc18b5065941b75665071846881cd4d08f8480186d0750630018be06fd17a82d97119b01a45062d0196406dd19901b66063801c20068a0183e580298c4c10ecb7480419e626d002cc1961295fd8fc183b06dac19f10018e0070d15d018fe06ec05881cad4b221306ea02c98f01b68062e81bf05e6062c019a8072ac196006dc1980eb01b62062f019ba06ff01c226ae250060e07070f01b8298d46d06890183a85b974a040298c54107516c0f157800a61050402984041b73da1b041abd26600d062e81c2e56e063e01baa13c0729d2b003694d416a70cb87480484ef062c018b206fa16f82a99803b6e120100b98420419f816906df98c81b3e061c8193606d998d81bf206fe04b45bc19fa12e12f06ea02d45b518c88e16e5928163b621b74da3b041ac1a240edc858041b8184bee172d928107a73823606b2382390040a362d06ce418ab06f856dc18a1064c41b61631565063bc1ba1133071f81bed06fcc1ba513543b4ea 0x12eb07506b807dc7ec19a0070c81a22072909f8a8c321482010c32e5920106ac03d4fac898ab418c3a43ec3e801ca800321d481066f81c38071e81c04c01bac6e22ba30ae01b4183206fb3f6e58e417bb3f6e28106cb83fb1d601c7eda6a04006b06eb41ba7064bcb881b002a550c106ad8193817c06ea04a819b8070c81934071e97b15bdd993070b01978fda5439055c049c9d42b2e7b69a817220ac3f12262e306099fe03b2596015e5b2e8e81001ba106006506e9c19292bc06606ac4495adcabc193317700dba63041c3206eb019700708819fa071b879c321d4a011292b51ef1be1ea6b76e76e9952a10b06a548424167f070841f41b334ed06c841b3185cb94a0658ae86c1b94da3b041cf5529431a0432e4ca01a64310906e4f686c1529310a040601c7606de81b74063f0abd906a90de41c620f86aa0cb9748041a694c192516906dd419a506ffd6e419690719d4f1d95ccc1bf9fa65439069950c64112253c0f3066f49841e15bb6e7e9ac100c86540477f17e3b96da3b076e8c82410e306a9723b69a81b9fda6a041cdb947b4ff9532e8e81003f21ca010c872180723f6d681c8fda5a042bed5368ec1fda31090401818ea27d1c3999e032e5ca0106db4197306fb41c2f00a3205043a65ca8c2c17b30e90c8720805bf80064b41bbf0e106dc47dc196f06dfd9bc18e9070ac1c31))))) (cond (Nat.blt j 28) (cond (Nat.blt j 23) (cond (Nat.blt j 21) (cond (Nat.blt j 20) 0x419231a800306a8870c875480418ff2e30fc388c8be41af50050762e2069b81d710c87328041ab11770709c1a250652e0527310a057cee98c4241009581d26065f196a8072801a22071f019a2636074896e5f89e981c7606c901fc5cbae7e9ac10d85428043d5da9df83b61ca0120186f061841b61064e5a8e8cb2c2c10dc9648041abee8c82416a66780f896dca3a040381cfc073f91066e01c6a068e81974072f01aea2909419e419ee802e994c12c3b721e01067819f25932cec10dc9658040072fc1cb7066cc1c650096435048b964319041caf0097647041ab6171068b16f44a49964ba3b0419bb068c41ae13fc00a9643041cf41626fa065c019f02ac18180ac7236e9a815be072fba643904aa59e0a843a8a883e41af6001967119cc1fc19ab070f41a2d072bd884aace5a606af41c613f85a4c8db96a043721d601001f01bbe13c066a01c3a068a819ea06fe81ca6072b01bb806581bb8032e61012f22e507c06b9d11fe5c88882e30759030ed2a52aa15bc4900b7657043b4a0e3241ab80fd3f322e2b506b1231220019e7071841ca307913906ed5bacb8cf54b841d81bbb064f4bc01e81ae51fc220070e4183b0719c1bb7066941c376ed6ff0b52b600db9650419cba41b3806ab95ec2d401373402e1d4816ec00b8750041c7f07506ec5b9cafd12bd074faa5d4824106ed81938 0x13730051e06ddd01a6e071f019b813c00edc84043fc1d3f2e97fb071844801b6b2a2071bc1a2b072f41d29074bc4ac706bc482a6141cbf33a0ed85280468418be1e7dc963190400fc5de881d6c0a11bc069a81c781b92f50727800a00689c1cb9069a41c77074949d8a881cbb33654772b76176d928106ad87001f86e41c690699c1c750655db72906eac1c65580069981c74066c03e0d88c1b84ddb003721d8107c0688c1cb5141cad630061961f6d9281ba643190590ee86c1581ab0003cccf46cc1c6312406aa41dac074cc1a61071bc19ab2bd7631eb39d9c4bc1e019e106aec55596eb2f8974da3b04880a26e1f367aa61b10b065cf6c6c106ef800689c1aab1a5cee86c11fc199d89a8006a8c1da61ad0ed074b4addcf47948761129072070f4036e99816fc06ac01a242a5ced86c1101ca1974ba3b047e21725d2816712650019f4072981a70060d9887e990c641001ac398699cf81c36068d01c62069f01d7f066b9006b801a132f006a0a407719ae072ddb8833d06de01aa21658ee86c1062941cd0631ba0b07e98c4241070bdbcc00673c1cc19aa1a273a06600dc98605acc3b71d601068b81c3c171f6e9a81069ec2fdd9ccd81f4ba540610649d7f06b0ba01a67061fcbfc1c6f00b96330418b2067fb1f6d9281005f1cd01c2c067a01c7a066a81a2a0caf5ad1dfba6319041829) (cond (Nat.blt j 22) 0x41cbc074a01a2e075a819f832a7b006506af0306cc87c81c203a636216a3b23a726906790ea019b63a997a642a04ea58401a773640a17370e0007f84f81d7e06ab01cba067d8ca1eb9f066989b04fc1e4183a0e3072981cae069a81cfc068b01d681c1e273a43603b03a53a63a814d8dcd83075069d82802ffee98c24162a067840068a9cd07f04f01d7c06aa81cb8067d0c99eb01ddec0199f883841a68073e81cf2062a82f41f81a740ba561f6592813a476d67e4c01fa13a075e81aa8072d819f23247aa0757ae0640bf069981cf806997da64a04d381cef7693a206467c30906fac1ec01f8138075e01aa6072d019f03227a86419a02660763108041a63073d41ca732d701ab30727ab173641840371d941060c81c7813706e88ae42ec1c7e06891200dc9610725b68ec1063d0cf145cdecdf8f073a818a200875460493381dd8c1c7f788e41aad141be507585dba4a06e990c241070cd9d25f690a8137900197d643ba0b059c4cc8ddc00738c187b1ed071f41a39073ac4141c3f67097da32a04dd400738418791eb071ec1a37073a419f90679dc8dcf4a00fa63507e990c241070ed9b25ee8ca810d9721804055d32b15bf800c18049419f3074bc7ba1f259281073901cba2ab4cdb8ca5b6fc0c012379ea41d75068bc1ce1067c42845f3ee8c424116c6fa00485c7fd071a418e3329 0x42cc1874072e85e41be42fb7fe077a83f41ce0076e08e01ce8069981dba06a901d3600ba65504aa028c3e08d0c76f06da41b671e1077e47c0d94ed83729960176000dca3304cfc2db25b6cec1754ca3b04deceb82fc01131720ad061b81cb417306ef8bd41cba076c88c81ce206b801d7c2ed2eb449dc3842cdabd006cb019fa2747f07f673c0b80121710ac061b41cb317206ef4bd03d81bad06ea5fd5e841d67067e41d7d06cb42c8196575cb64a0402d016f072c45c01bbb0aa7f5061ac3d01daf06c94f84727b064bcdc4ba065fb0cebc1bab7f30759419f736806cacce42c01b6113171d7258a81005b42a1fcc1dbf0f2069e41d2b068ec3ac02e8c4c106f901b3c764964db3b046d4016a072b05ac1bb62762e336c0a57f0069d81d28072801c760e83aa001e361690a406194eec5281da9229069d41d273b0186fc8fc71bd00a310505e981c28066081c743b91c2a41a7e067c0cd9fb1f9887320081670a20618c1ca916806eccba81da7227072dc1d716342e2067ac60a806fdc19ef2767eb0dca6480467300061661650a0061841cad076948941cb5069c41d23075bc1e2e3ab3673b73ac0d8521804eb00361d50100c97500428c1bf2069e019ea7e609cb1f809c4cc019e662f008841cb1069b41cff0e2158b819e5005845801ec183c0e5072a01da0069b01cfe220072c0cd81aae)) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x1077c01dee069f01bea62b06ec01b6406fa0e5703c371d0a01081ba159d8c006e063d18c81dae6bf0086433041bf564a853a0699324ec1a84b93b05c956acd6f774ca83a05b96a0ee46c1001a1b0670637dd069781a9f9c36e1c201069a19c81a764818ec0758836e1d20106fec1de95ea7600709c1c3576262a67e0659c90639c1de50778c1a7162006e941b3906ef618ee46c1853b91b0403724cc10ae7620076436057e9d2a14e81a74c93b072a3656c162001ce01d3b00c7644041bbe0c7420805cec074d064bbe550c6410619c1df5062eddb2d5281076e150ee46c106ddc0397296641a660dba8780418bb5f9076b5ed41d710ca6428041b665694a9062f018b643e069801bae5f6864b93b072b6e1a810106b80113818b4010077d40401d7401073c00f062d803818b700d062f00301aa900b06aa80281aab00906ab00201aff00706cf80181dbd5ed005077e80101dfb00373100373e00273c001a6723f17f076fc2e9fcc400c9850046e81a327700608037261601005f02dc1878121072f81dbc06aa01d3a076985f41be82ff74b305060801d72068901b380bd6cc8c33b70b60a97ac0db6428040305e81ce2076e82d437fe06888d9160ff075c0dcc1b6c06a981d38060801b6e0f8061d81cbc17b06f98bf5b0bb75c964a04198e841c2b239073a42d82dc1ce57a900720a519178 0x1721531b90b06e1be56c1063c5db6d4e81061b93c000729419b50ac072ae9b6d5281063b800b70b50e10b2064009310304183e0798971c6dc1e81c746e3071a01a2a00764210419b10a85f4a6cb84a04193ca6cb85a041e3b070d41d334e8676068cc1a23070cc1d6bc84d93b057aa9b210a81002b81f270b00bb0ad0ab0af0a8750060e01d01c6e078f11073a81ae4060d8193a48371d92014e84c1a41a23067d419f3069be4cb2c2c1346063b01860060983b5d0a0154dc93a05d3724e810ed5428041de807289870192e002902a10070fe132e4e8154cb93a05d32e4e81077929f2e52815c1c7d85dc84a04e00dc85604007e0a20a00ad07be41f42ac284f0032107041ab5064ac1829078b4032e1c810609803721d014b806796ea4c82410dc7618041a3d075b41ab507106ae41ab37f154ca93a0403eea541fb9310904528032a1481071c4037215010dc5428040a85b93b0460679c1ca9001f41c01d01c81cc1bc1b1ff1806ab01a16353c41bae065c1dc16e81901c22076c8029d5101243b71da0106a9818f6101aae7e60ca854806ea3e56c1001ac372a1e010dca7680418ef76a854a04006b0690630667f33cd113a01ba576706fe41da500c75440419666818a0c7db54a0418e36c1bb1001b01a01981c41901c018c1cc1aa07018f6298d1bc9fc0b069c9b67c301c26077d018f24bb) (cond (Nat.blt j 26) 0x100ba933059fc1ab4a8b932a04e35cfca0eda8780430e77bd0f30a8531805d601b37004842a10c601ca8db4b06a36d52810ca821805e218430a0401290fc0fe120062a01eac0a107122106ce03d018ac064e036a10a01c8da54a042f41e32003f41ae15aa7377c18a90049c1f71069894911ae9b6552810ca6218043b298a0106b841abd3c32a18a01ca8e95b0400ff0f60f41210fa0f1067061f90062b01ea206cb81e765d963f6e069afdae019a6201f6b0095313041abf06adc1ab5068ec2994c60106ba8029d848162767a065ec1858c03b698601627079e81c2c067b88594c2817f1074bc1e352614ee42c1241926003c43e03bc3b43e83e43a8187706294181ae5ae0197f06c9c1e6f4936b10edca88058dcf0edc988041e87dc931090564f45a662067338907cdc1de06795370a85428042f81969a85c93b042a01d280c1920f95430905cb5fa5fa17f800e80e60e3075061c036e1ca014036d4ca01543b90b04a7e57e45fa003901f3b0ee0e80bc0ec0e20ef558b4e6ae071064061b02a01ca2101db0065b01968072d988d6881c818fa0b7078881cae6b1281878613e9d36d4e810658d4cae42c10748000ea0e10ec0e50e90bf4803b72901061a018766aa6a9065c18a4a57a0eda628041b0a077a41af7078fc3b72960100cba52059fc1e65074f41cfb068fc55fa0729c1ab36aa (cond (Nat.blt j 27) 0x1076941eaf3c6061b01c03dc1d310f30d7642805200d765305ea42a8197b06685936d4e810ed642804016b13e16013a16d16206d063a9351506de84d91724078b1c941c3e062c41e3e301ce2068f81eaa076801eee0e30b32630ef00dca81044b32a364ec1063b040fd683b6992017a30a4065d69b6d4e81005984f05841e27075ec70ea06dd41ebd62c00b8535041b32831b90b044b98aa0c681068b97d4013816213513713913116406406384a2cc06dc44b41ee5074c5de886fb0788dbf01c35062a03f41cf7068d5d981ea1075dc1a2907cf41fa876f0ca6418041dea06da1fb41a448c3d4013313f13513712f16213b160062fc188824a07b8c2e02a08e03ec1f3b06dbc4ac19e507eb01afd069f54fdde066f906306cb446fa075d41bfb070cce062984b0206bfc1a2775fb1b12276d441b67068004f85844d84d04fc4c84c41b6e12a07eac18be07b882dc29c8dc306fe8e069f14f9ddc56f86f9070c840620fa07ce81afc061067901e2a06c06e1210e27dfad5628531a043d1dad5004fc1fa9069e94f01dfe066a81afc321004ec4c44ac4dc4f84cc4f04b84bc1b6b127062ec1ebf07ea01a7953b77400ba85705bd01afc065a01b402d50c41070d5d06c9dccadb87a04329d520100a76510729b6d6c112207bcc3c41f3106bcc19c1a7b00943130419ba075a818a206fc003fa54c1 0x44a419aea4c42410ec0648c4fc1d3906ecc5bc1a2907c9c1d737bc06a075ad5075b41e3335ec41ae1244ac707c8c19f306894412a066cc507ad430769c192d063d43bdd36a4e81005dc6846905e05e46885d41bb116d064841f25075c5ee81a01d690ea141f210688c4a13075ac1a271c4a419f10eda8680419b0c7da54a041eb112813b074d42881a0674db93a0430ea06498017517317417e17106eb45a4f0759c1d6d0c49449818fd139074cc1e2d1deade8819ab07ce428019840e6072f41c3906bdc4845981ae712406be44b41eafa74b93b042c819240e8005c85c45d85cc18fb137074c4d078ac57a97a00759419a90759c1d6b07e0640ca7428041efe0f30e3273484f45063f849c1cba0eda768041af3a7db54a04017816d16717a17216f16e17307a063dc18018418890758c18be079ac1d61066941efb0759dec190f00e02700fc06e9c1eef074858ac53c4eb2b6e6281063e848dcc41dac070c81eb6073b8f0d8f5306d91416156992e4ec1628004a4198e0b13c017416717316a16916b163176063cc1d9c073f589c19fb141d3d066841d630f806e8c4fc19f9061c01d03ec1d350fc063ec3b5d52015a000d76510419e9066941da7072c41c2d1c1aeb0f576db54a05407ac02b45005bc59859c5c058c5c81b7f13b063bc1ef3074fdea16729443d019f5078cc1e310698c1ce9)))) (cond (Nat.blt j 33) (cond (Nat.blt j 30) (cond (Nat.blt j 29) 0x1007b478078597018ba0768d11a4061e907f2073fc1f3900cba81041d7c76cb84a041a71063a0186d061dc1c83b2a1e017e000ba85506a16e12c100ba851045ac036a14c106cb81b30076c81db0532910b04ddb8f95b0419f67aaecfdbaa041a03fb1da0107bd31faa1281c7ed84a06a3b6568106cb41e35006c8784d061a96f99c98166069981daa7a41801b11bd1e0306c01a630be061a41ffc0085431041eec06ca032a0ca010ca8538041aa266e06989e82ea3656c1ba8d93b0418a9062a937e6079d02c02a02bc0106e1eb00106c03880106ac1833003079c80081f23006cc6a86c86a06d46986941be2064c81f2a17e07cd81a381370b507b3c1ff5079f81eb62ce76d077a01c6e07298a63c5fd1dbfd6fc80da542804b0bf1740b2060f85a0c7bf06e8c5066fc19e10db54280428402d50cc1072ac28aa36d0a81006846b468c6946b86c0680a241c6906ef41f25158ddbe8192d0b007600ca76205da950a81177068c41fee07abdd981c7f07cbd7d96e02e45b82b04c01e77105060e058867b900f9535042e81e640a207a0a1006846a85f46a45e45f0607fb01ead15d901c7d071944b81e759543109057dc2ac3c41bb8174068b8192812f5b85b506bc0021508810b55ff16a0a8060d18a10c68113d005d46a025f40ee07c9419f70689c4b001781a417c17a1a517b1a7179 0x16a47fa079ac1f2f7fe076cc0294c8015b264a532a0432e8ca016b7062a5ffd50a442c142a310a041eacba3d91b040234072b819796e472c008b089819b90a0cc1d6506c9c1927064941db907b069dc1f691e06f914022b22e22807e225222060f819b806094fac032e1d01061a81de70f8db8531905fa84075881b24064901922076d81e01f661bd1b60cba76806e9f656c1008a48c08bc182a07e84183907db419291837ee065b4036e9d417616e37b1077e001fb22e0f50f60c1e39182a14ca0106a900222066bc1c59c86f9fb002212240731f822b07da01834dc95319041f7b066b41eeb0c3c43c8206f6701bc7ea007fc1cfa7bc064e55065840228065969f25528107c99ce5ef41da60649002231f71f622007206f06aa418f0062bd8064801fff076e42a81de50629419c6e818b007ab419484201180261504106bd41aeb060e86a418727e7db85219046901a01be6078b81921008532004187b065dba83190400691f106b1f41ed1f01f51f6063a81ff90611b4062a81bbb076b419a351bd81db348180182206cec1d2f4c1f691a400932050501a400ca854041deb73900cba56059a5a8c18ee6bd767c7dba5a076ebe62c1201e3cfd9310905fa2ebf662810f1fae96815001e7ecfba5a07b2ff66c176316400785f1e40601780d75428040371d5c163e6b173563b7603bb3f6d681) (cond (Nat.blt j 31) 0x48c86ac19e573d06fa440ec7428047f71d364ec10b80b303b3f6de81ecfd97a06dd364ec1fd9320904027322920182d079a5fe41beb009e89f83c4a94a883b89d49ec2801878068981a28062b9b5e60edba68041867060ec1b291296028a1076cc1b7507ef419757bb065cc9a41e2700db855041c418ba06b902f41fb6db5431905ddc0369d1411019b1cbed95a05dde9f2d52810028ea26e27b0e706dbc1dad065bc196d062d432e18a010a1e81e2007ec01fe6078f93c870c1e2a2828bb06f9818f3060881c7a628310a041eef063cc02700e70a1e01dfe07ea81fae06da8032e1101063902b4807df418ed77107bb7b2be62c1242d71fb6d28100380010c8041006420205fe81dfc06ef81bbc7a2db84319042b41ba1a7cb84a041ee60fca76806d0f646c1a43d91b072bf6d2810ca430804026026a07db01dec06090029d910177e078ac1969060881dff4220738ce7ea074f402640a2dc9949a098538019c2e4c4201061cc1941aed07d8c19ed581ce1541fa70086431047f402a150010cba54805ff9aeb6e94c641081d3706088182173b008ec9948d88e5007e8819e80aa17000a852604606ba4182c1c32e9d20161aa6eb6552817ea00a8742041e6e0608418250a0e851802a108011818ae062cc807acc901dc490a2841de6008f88d08c81f7b07ebc19e106b8c18267f94c19a2 (cond (Nat.blt j 32) 0x11f826e06d90306dca9db256c10629c1a240f800af8ba0b842e818677f406781fd419bf0659c1d620629df8002e01332e72ea2bf136077e428230a39c1e7d06eec1a6d06ccc1921141b6f7bf19ddddf01b2b070bc18217ad07ac419c032e988116d00a74220419ff4418ac06bdeeb61528100af04c81a69062a42d44ac9c002ba0a4c4ad4b88b94ac84b818fc06906106ed84ec8e838018b8069981b6a5cb26816707fd037bc073095070b84f41861001f2507b8c1cbb06ffc186900b88accae04b01bb40a0e8a0095433041de1063e0a077c41ffb7f600edca00729ba56c1ca7e95b0419c6fb2a3652c100ca76005db8329d82010f81e707fa41bf7072dc1ea3060941f2f06bacc0fa064981c2700aecae0ab8490aac49c1bac0a0cbfa550e41063c0036e14c10a2d81e6c0a6062cc18f0741b2206c801fec13d19dc32bb61e811b7b74d53b041daa00ed855042abb54c824100a943f4307f841de307fb42060c1d8c1c6d1b1078a47d8400a98a903f03f802a1d18107efc28af07994186807f941fc18ac063a01de107fac1ba306fb41bf77fb079e41e41926b84d93b043ac1f2406fe03907cc1c20235067a31d354ec11840028fb2af2a22a527c0f80fa06394d0a2b01e6207c062a4187f06bd81dbe07fa01ba0224066fd07a6281fe20609818367f4071b01e76079c83a49d69b2d5281 0x100986270400a5e1684032b2ff3282fb32106ab8499372807be1cd615254ec10a4edcb42061d05f5ec090f9401dfb7ff0639803282f62f92fd3291752fe2ff4418647260087540041ebb064a81e37067e41c6307bd41950820107180025080c1009320704296f061a84801aa87ac00cba54069f2e968166406095f8c4a44c01f6412a068cc4ac1a3b12d00c88bfcbd8bbcbe0bdcbc85b81eef7ea06d95c9418676ff07aa429310a4cc183e76f7651757a80f17f70f207f2018be7b40a1e5f06977d14191ef01871a7edb5a069fb616817bf0788c182f061e8182d065a41fa707deedf610a814fc00bc8bf85a8bb9bec1f6707badfd40329d90110329882017bb060ac02e82f11672eb06181d89c81eedfc81a2bcaedb5a0577b900bdcbbc588bd83d01b7c07fc81a7c1e50753028360b12ad0b20b3062c07064c02060ac2ec1eb80658402ee1642ec2f12f80a0d41a7b06df418e0062edcf84f43b41feb2237bc66d0738c39d90a0106595dbb656810c18ba0b5772542930b041f36001ca10728c1e6977900bb04f0bccba4b8cb88283007791fdc19f10688c1cbe062d018257650076424076e190e4106dd81b706f8062b01a29062b43f41d5fdff654c2410f70a95428041cf4072a018fa004d8af8b90bb81a83a41a710a3b41dfd06efc196ddc95439044076f81eb6066edfcc19eb067f41c32))) (cond (Nat.blt j 35) (cond (Nat.blt j 34) 0x10ba821804042a0609c03ff429062cc04283f5274067e403f6420273068a003f606a9403f606ab403fb06ac80421ebafd9b0403ff067c003f506e8403f5066ec03f406cb803f306e8003ed06ea403fb76eda5a0403f912400fe1dbb2568100fcc8fc1a2d00fc81af100fd01c3d00fcc1c7200fbc1c7500fc41c7600fc0187c008e019ba00ef61aa55281008d44f003bb061cc03ba061d403b8069b003b70679403b6068a003b63b554a953a04022db8da42a04022bb8d942a0403b0543a91b0403ad075a403b6076a003ac543a90b0403b32bf00edffb2ea64100ec81e2c00ecc1e2d00ec81ae400ec81e7100e8c1af100e8818b800e847e439403a01f97ef00eb41ef000ea81f2f00df41a7c00e801f79007d41fae00ea01fe1007cb6e14c24100ddc1a75007c36e4c4241007c0196700dd8197300dcc9c003720fca8780403701b300dbc193700db819730079cc8001e706790036d53000da8196200d94196f00d902e9d520100da019f100d942ea1ca01006f819a000cf9ef4033d060e0036e0b6542804033c0a953280403390a96218040362065c80362164006b803b6a54100d8c032ea4c100d84032ea44100ce519803317ee006a02f4033e00b765304033c064d4033b22300ca402a5508100cdc0299500100680036e4cc100cc8880032c00b653204032100a54330402ff7710028e3 0x42ab80e77614aa46c10fe076d0d07dc01d26069b03e428240a9a82e43bc7072c802e14901141d61074c429ad069c819ed00b64200402e10801077b402d908810a3d01fe2101a78075981a741400f00b40ea072b43e41daf201f6b074841a670ecb5480429be072a81bb10e0590ac3cc1ffe0bd078a028f80a0c81fe00759040a6a01a6d06df41a7612e072c019650668592e14e8162b531a041a70003abb2be56c10e5073f82972064a49065fc3b01b01d2022a1364ec10a5dc1886ec91ba004983b41ff806bc43a44843fc19439018838c2c0293c502aab0ba436a1486413839039803fb29c158b1c1bc19eb06b072932bb6568106dcc28290095423042820da8f95b041fe916a07dbc192276ca54a042976065dc3901cfa073e019750a5c01926075e8283c06bb06d3b3f69e811b2002aa30a4d03942a360a09bf6548641074b41d730a5e47d05b419ef141e610a0077dc1a6706bcc1a3a077d41bffaa10e410ea8628040501c41b3300193c067ac8fc3c000ac0ba8548042e829a90a23f6dca8539041b6607ff81ff4401d2606a8c28600a5c88d07b42ea0ca0106de772a0c641068c41aac077d81b31002fc1d750b60ee0a6942d428fb06de02881c71060c2ebb256810a500d9545041fc2a8287fb250e41ecafd9b04a941d730b0068b01e81b730ba862804a941a380a2c0c8aa3250a81) (cond (Nat.blt j 36) 0x438401a112f0fd281e303221c1b7b073b01af5077c061220f017b06ad839d88601079f420a3ac3802fc2c0dfc1fa50c39c017f136077b0407ea02ab507a8818e00e80cb821804017d12b0f9181e2c1380c1cea125066fc1ce807f06ddc017c12a0f8141e2b137081ce916f078a42982b849019be1b00739c1f81968005ec4a43dc4078a84d829f80f316c0e016112807dd83d029428c2881e049c18a600ca855043fadda010b4005e049858c4b05a01ef50a5d44bc1de512a0a9ec29f5783b01fa1074dc607dcc03b655410a2f01fec13507c0a2a03901e320a6f329b54ec10ba4208041a7d0b90b84690a6a990a542c10b0005cd91250a0c04843bc3d029f016a0a8072f0297406f8c3c81a10f419420a0f8283c06ddc1ae50a90fc0a206ac41dc4981cba162005c848029ef072ec1be20f106743c60b0790750fb082a0de800ff072e81be10f00665c1e01d03e8acc3b6952010a71220a0b45078dc286107fbc1ca920196b123069d04fc1cbf06b9c406b94480032dd8010cb76080419681f12b4079cc1de10a69cad828eb4c1de3069d800a49029b4069e41ae506b9c1aa223e3380a3a84003d43e84dc4804f01ee9069801cb50fe0a0a42a6f0759cdc6a36552810a6c81a7706b8c1af7069cc1ae20a3f01e3006ba01ae506a801fea0a3a294f646c1a85d93b04cd001680f60e4072c41bb8 (cond (Nat.blt j 37) 0x10848c01018c49c0142a750062c5c80141d01ff3005284a80145f40158341936005701d3f00516d00612c0061ee00606406fa801429e200506406f004063069cc00c6b000ca07be8008913b01f34f06506044774c06bf81eac0b86208041a2c27e1a10c1fe3074dc1d3306cfc1be2b6d954a047f4070e31d28b06bec1ea9068a86a43c83b419e5068985b41aab074d42a6113d0f452a931a042ac6d84f44f83b294a010e100313100579100574fb001dd00cb93304015b0a4ac011a0a0f800c69000c4c0008690058f16116f3038c59c3c891820a0e8a079e81e7c067b4f8419ec0e60f306fec18ea00e54d14b1690a1d45b829a30f006780031d89010c72108041e7713b1784a1133064c831d4ca0107fb818fa06ec04cc020f411104f070be1620ed06bd06806cc494293bdb53109044d40254c0c13ba3ab0a3fc1d33007389139102ec4fc59c2ae706b981a37064c03ac3a418e20a3fbfb2e4e4107eec1eb3063c41bf2a8b942a042f0eb4018a2041640ab901fb707ea428f90a0b438c8f01e7106b8c1eb1063bc3dd10030ae0052019a2004077c00146880146940144a00105f000c2ab80020aae4017b1a4132120341e3316013f13e281cf3242a27203d830a50e50a6077a44d160a2aedf6a16812e90e30ae064d801c80b71a21300fe2c3b41e3132306df01ced23006bd8207994c902821 0x400c414dca8d32b0401101240041af0046829bb00512f005201943f40101809ec9fd3b0400cc06b880))))))

theorem ok : empty (outer blk 38 700 39 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_case2Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 38 700 39 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v566 : CC8.value h 566 = h 2 3 6 := CC8.value_turn h 2 3 6
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1435 : CC8.value h 1435 = h 5 9 11 := CC8.value_turn h 5 9 11
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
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
        exists_eq_left, v3021, v3038]
      cases h 11 12 13 <;> cases h 11 13 14 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021]
      cases h 11 12 13 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 2 3 4 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v566, v3567]
      cases h 2 3 6 <;> cases h 13 14 15 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v566]
      cases h 2 3 6 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1435, v292]
      cases h 5 9 11 <;> cases h 1 2 4 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1435]
      cases h 5 9 11 <;> decide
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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,false),(3038,false)],[(3021,false)],[(564,true)],[(566,false),(3567,false)],[(566,true)],[(1435,false),(292,false)],[(1435,false)],[(2493,true)]]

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
  (cond (Nat.blt j 23) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x4012f00dcb8704012d00dcb8304012b00dcb730400bf00c98730400bd00b98710400bb00a98750400b900a987304012f00fed630400ff00dcb670400fd00dcb6304000000ff04036e590101700c98610405402e6184101300a98650404402a618c101100d97650403c02e5d94100d00b97610400a500c87650400a300b87650400a100a876504007f00a876304007d078009876504007b07600987630400be00dcb530400e800fb9550400e600cb9510400e400ba9570400e200ba9520400e000b98540400be00b98510400bc00b97540400ba00b975104006200987550400b600b96540400b400b965104006100876550407c021d94c1002880372d0c1016009874504064021d90c1002a002e551c10029802e551410029002e550c1001d80372ccc100a009873304007e00b953704007c00b953504007a00b9533040000001f040261c9410040087627040000000f04021d8941001c002e54941001c40358c881001bc02d8c881001b402d8c801001ac0298c881001a40298c8010019c0258c801001940218c9010018c0218c881001840218c80101f00763240407401d8c80101b00653230404c0290c88101100743240403c0190c90100d0054324040000009f040372c4c100b00b95150402402e544c100a006321204000000af04010c84810000003bc100b950304000000cf0400002fc1 0x1009dffb58c241009cfee54c241009c6e550c241009c7fb6c8241009b6e5508241009b7fb4c8241009a6e54c8241009a7fb6c4241008e772e8424100997fb58424100986e550424100987fb4c4241008c772cc4241008eee54c4241005b261884241008dee5484241003d43fb2e601004b83b6e6201004b03b6e5e01004a83b6e5a01004a03b6e5201003ac32e61201003a432e5d2010039c32e592010039432e60a010038c32e5ca010038432e4ca01008883b58ca01008803718ca01007f836d8ca01007f032d8ca01007e83698ca01007e02e98ca01007d83258ca01007d02a58ca01007c83618ca01007c03218ca01007b82a18ca01007b035d8ca01007a831d8ca01007a02dd8ca010079829d8ca01006f82e90ca01006f03210ca01006e82610ca01006e031d0ca01006d829d0ca01006d021d0ca01006c82990ca01006c01d90ca01006b83150ca01006b02d50ca01006a82950ca01006a02550ca01006982150ca01006901d50ca01006881950ca010018c32e58601006901d8c8601005f0290c8601005e81d0c8601005e0190c8601005f0318c8201005e81d8c8201005c8190c8201005c010c84201005cc03fb7141005c403fb6d41005bc03fb6cc1004fc03b72d41004f40372e8c10018803b6e5010018003b6e48100300ecb94040704d40372e4c101a00dba9504060036ea401) (cond (Nat.blt j 3) 0x100ea7fb654e4100de772dd4e4100cb6a61d4e4100cc0cae61d94e4100e87fb6d0e4100dfffb690e4100dbf72e90e4100deffb650e4100daf72dd0e4100bfea61d0e4100dd7fb590e4100a92a6190e4100bf8be661d90e4100d8772d50e4100dafee550e4100bce61d50e4100cecda7fb72ca4100d9ffb6e8a4100d97fb6d8a4100bc0baee61d8a4100bb8ba6a61d8a4100b9ea61d4a4100ba8b9661d94a4100b8ea61d0a4100b98b8661d90a4100cdffb6cca4100cd7fb68ca4100ccffb54ca4100c8f72d4ca4100cb7ee54ca4100bfccb7fb72c64100caffb6e864100ca7fb6d864100be772e9864100ac8ab6e61d864100ac0aaea61d864100c87fb6d464100bfffb65464100bf7fb6cc64100beffb68c64100baf72e8c641009fea61cc64100bd7fb58c64100b9772d8c6410088aa618c641009f09de61d8c64100bb7fb54c64100af772d4c64100b9fee54c641007e26190c64100b8ee550c64100b8ffb6c864100acf72e88641009b099e61d886410099661d08641007b26190864100adee550864100adffb4c864100acee54c864100a94acffb72c24100ac7fb6e824100abffb6d8241009ff72e98241008e08cee61d8241008d88c6a61d824100a9ffb6d424100a97fb694241008aea61d4241008b88a661d94241009c772e90241009f7fb6cc241009effb68c24100886a61cc241 (cond (Nat.blt j 4) 0x61ca546c100fa218a546c1010f61ca4c6c100f9218a4c6c1010e61d2486c100f82192486c1010d61e58c681010ce1e54c681010c61e5486810129654ec82c1010b661e8c2c100ed21924c2c100eca192442c101281058c8281011bd1f7fb72ea41011b51effb72da41011e7fb6e9a41011dffb6e1a41011d7fb71da41011cffb6dda41011c7fb69da410118772e9da4100e83fb25da4100fe11affb61da4100fdbfb21da4100fd3fae1da4100fc90df72e1da4100fc372a1da4100fbbaea1da4100fb36ea1da4100fa8f97fa61da4100fa0f8fb261da4100f98f877261da4100f90effea61da4100f88ef76a61da4100f80eef2a61da4100ef8ee6ea61da41010850bffb72d641010b7fb725641010affb6a5641010a7fb6dd6410109ffb71964101097fb6d96410108ffb69964100cd2ea5d964100eb3721d964100eab6a1d964100ea2ea1d964100e98e87e61d964100e90dff661d964100e88df7261d964100e80deee61d964100fc7fb6e924100fbffb6d924100de8dd6e61d924100de0dcea61d924100f9ffae5524100dbea61d524100f97fb59524100bd2a619524100db8da661d9524100ec4efffb72ce4100ef7fb6e8e4100eeffb724e4100ee7fb6d8e4100edffb698e4100e9f72e98e4100d80ceee61d8e4100cf8ce6a61d8e4100ebffb6d4e4100eb7fb694e4100df772e94e41 0x404e686db93a040578876cb3b0404a786cb93a0404a576cb93a0405e3954ba3b0405e1954b93b040569987b63b0405bd954b63b04056a876b53b0405b995ba73a040561987a63b040564876a53b04056253d876953b04053b874953b0404e2864953b0404a886db92a04057fcbd642a0405acbad632a0405aac9d632a0405a8b8d632a0405a6a7d632a0405a4a4d632a04057f954b32b04057d95ba32a04057ea8b632a04057c57995b632a04057a85b632a04057875b632a04057684b632a04056e57195b432a0404f9987a62b0404f7987a32b04056e98a632a04056c97a632a04056a87a632a04056895a632a04056685a632a04056475a632a04056294a632a04056084a632a04053e74a632a04053c54a632a04053498a432a0404e44bf876952b0404bd874952b040464864952b0404be4b9876942b0404bc4b7876932b0404b5874932b04043c864932b0404b1879642a0404af879542a0405264ad879632a040524859632a040522759632a040520849632a0404fe749632a0404a3879532a04042a869532a0404f247f879432a0404a2768542a0404f4548632a0404ec47e768432a0404f0547632a0404bfcb3d61b0404e9953ba1b0404e7952ba1b0404e5953b61b0404e3952b31b0404e1953b21b0403f2986a61b040467987a31b0403ee864951b0403ec863951b040461))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x101c87b73e62c101bffb6be62c101bf7b7eea28101befb7ee6281017cb2b6e628101bdfb7ee5e81019f663b6de81019ee63b69e81019e6632e9e81019de632a1e8101883a5ff5ac1019e19ce61ff5ac101ba7b67edac101b9fb5fedac101b97b73e9ac101b8fb6fe9ac101b87b67e9ac101affb63e9ac101af7b5fe9ac1019a198e61fe9ac101ae7b7ee9a810199321fb5ac1019898f661fb5ac10198321fadac1018fa1fb69a81018f21fb65a810178325f6dac1018e321f6dac1018d98c661f6dac1016eb25f69ac1018cb21f69ac1018c21f729a81018ba1f6e9a81018b21f725a81015db236e5a81015d2a36e5a81015cb1f6e5a81015c18921f6e5a810188aa1f2dac1018817ee61f2dac1017fa1f2e9a81014b69f2e5a81014ad7ea1f2e5a81017e21f2a5a81017d97c661ee9ac1017d17be61e9dac101997b73ed6c10198fb6bed6c101987b5bed6c1017b21db6d6c1018bf2eb596c1017a21db2d6c10179a1db256c1017921daa56c1016f661e996c1017821da996c10188f2eb592c1018872d7592c10149aa36e5281014921f6e5281016c661f192c10189656e9d2810188e56e99281016ae61e992c1016b96a61da552c1017ffb73ecec1017f7b6becec1017efb67ecec1017e7b6fe8ec1017d6e57e8ec1017d7b6fd4ec1017972df58ec10178f2d758ec1017872d358ec1 (cond (Nat.blt j 7) 0x127d07d07e1bb5ab6a937900875400429419262dd52810cb85480401950941753a60b049d9d4e986c15f90623c407f65421090421d082014e10c81e3246105017d9689a80dc16810894a81a4184260842014e14bf1e11c3b6e0a013a0adcc68123d731a60b0426108201425310a0402ae1358ec1428531a0432e10a01015dd9d4d9570984218054521a60b0612e94a815300edb848047fee1758ec10cb8218048614c281018c58edd56d3af788d5f0ad1e90606be23b57300ba94204980ed17b018c01950dc176606113706316b0875328050f1d8cfb032dcca016032dd0a010076420048fc019509c1242e9d52010cb7548048dadd758ec10875218052894814858c2c1427631a0425084201005b15818f8cb94f8f811b93a0a90029d51410954208042550860198ba75a0509d84281421760b0426150a015276216e9d281b73d61b054a1cc6810cb85280405f662000feb94054c4dcc00000fc11f80fe9828041bcddd6bcfbc00001bc167f1fc0fa0feba9807ae990e4113e5a80edba9804000017c1dba6549044a4eac02e9d001b74d63b047fd19d39421d08601542631b0421d50a01b75d64b0432dd4a01527631a0425484201217630a050858c2c10cb721806df590a8101cbfb6ffaac101cb7b73eeac101cafb73ee6c101ca7b6bee6c101c9fb73ea6c1017fbb3f6e68101c8fb7eea681 0x1a75d32b044eb27b69e810fe985804325d5201985a64b066168cac1339085421804214842010f401ad17c10c83846f10e19c038c3903948899b039839c3a07c1d85c951c99811c0ed95e0d4fecbaed6b04d2bd4af43f1f31e70a34ab0663352c3c02b8b842d826148601082d03a47f0b9806b15ed43566d4ad42f0be72200a8603046e02fc3803847f99a17b9bb0ef15d9086182c10b407639a85b742a04c116a03b48618c281b8d642a041e80275070079218430a0406a95e54671b14656353ab56d00cba65053c90982d42ed0d06f10b19912907a01e1b32a5e66e43b46f900a863305ed832e0ca014b47bb688f8aa93c95b0e0ba7528042a1485d82c10e00aa062522520222282b83b6e16010ac064182e9d0a011ec98ba74a042898cc2941996b41a2e0f586c1428310a04067e5ba1a64e843a3fc0ab42263a0ad0ae0af1ec6365bc6ba3aa00a87400492af528431a0418c184067b5b74a97b03cfe42a068cffd8dc2a82ac2b07a58ccb0a2854b63b05918969b019e56d4ff58d51d4fdc2989f46842a02a42a879d8c42ac2b02b46d5ae4ea56ddad4e9402a1d401078754a63b04a8dd0e982c1743a61b042150c201215430a04150c420107c413b85d64b05000ba82205082a631a047b53ac066e5aa3f262a3ec07b0a10607a507d0a01760a21aa06143847c7a30ba7328049c56bde)) (cond (Nat.blt j 9) 0x4713409841080402a10841417630a04600a74120432e9060102632e928172e934cac13e5085420804295082010aa38261442010cba5180546908281005c05e4518720a0c4e45eeeb594a81350001b03e45cc917428029317600a752206129d4a8198a752a0432e94a010c98428041c6e97592c1320a950681547631a04016f00a721006129c868185a721a0432e886010c984180432614601bad642a06629d52810721683ab074005941d2569d0a81985a62b0448c3261520105421080615298ac101c898f92804bdd884c44c90c98f01bc32ea16010cba828048a1291af04c49b9ae04c84cc4d08f1e73e4be52e72a12cdba743904032e9d010cba7280432e9d60117c0fec988058401d884201eba62190418222f9087210804adba63190584b10763108044c989a9cb4c6c11736c3fa612010c97528066128cac1975a64b0421084201129128018ad1b43f0bccc8c3f4326082010e31aa16a82a630a0448d79c062846a0f91f44706a80fd23a0fb0fe0ff120228a8521090432614a014dac0230bf81d048448c29406254670f60f80fb1f10fc0fd2255af06600875240529839049a62994a810087212043260860101b918811883c43cc3d87b03dc3e0880036e98c146767f0f30f47214a16b16ed0ef0be2f175a642a0402e98d41ba6ed3b07ae98c241479dba3219055e25d68cac1 (cond (Nat.blt j 10) 0x11fd3251bcdba643904cd9e803a03a4bc98d9ac1f9890ea4e800a742204b00c9822042c83fb20a01984a63b0723b6928177301bf1f81f89fb1bf87b9aa18b9681599580ba9ee9db9df87bc7c47d41822061bc7c87d07d86d07cd3c8bf818f91b512f0e30cba838041b43843801d4036e9cc106b6d3816f01a818e73e43f23ec147b9a63c3a63ac0b439f78029d08013ad0e63b692810aa01b3a30b1062f818e40cba328053d01843b72560107895cba4a045f1df86fc6fa15298ec11776e53d0a8c4281531760b060a94c681ba5d63b0419a632e96813ea1ba00c85dac02a10c417640aa245c20a90c681543761b0497767720f907d0985208041e94a90c28152a310a050dd84281ba3d61b05adc02f87620032101049431760b04928b0f10750f70733003b33b93ab5a31ba179062f85e9bdba7539040190c4c11371630e1319fc18a636b079286f50a98c6811bd0cba42806e9358ec121a430a0550dd82c10854318042950c6010e706b0ed06952a431a04000a421204591960037e12c0b61380a539da08698c28106d33f00ed635058c9aa0b1801aa7232ee9fb5ac15227b64a60760cba848041d86a4ac5d8c1fc2d82dc2818bda96e9b4cac126e9f4c6c1697186c02948420106cba5d32b045b832e9520106d00a754004fc400cba74806e9f4cac12ba1aa75e7c18018c6ac68d09d8c281 0x4ab09d03b61d601221f6cca81016e5fbe99084241a7421090432d90a014784590ee82c10c87218058a085d0c281008fd6c9fa07f819635ec4ae654ba2b04bc7db65a057d831d4ca0100186642c690f03b260a01714ac076232e060d9e2335e67f42ee9b58ec10ae6bf0b212f1307352385b15ab7e16211651684271635bfdba6309047d8193b2383601f774dc9ef01864536281822204fcb262ba2d31b0451251272a312f79fc8eda7a04321d52010c87428052887f43f40060bd722c2325a57bb1f1064d87c8183f5310ff0ab1205bf062b02cc1e82d02b439838d4dc8f0196572e8a8100182d548a8daded4183d52f0fd0a90fe5bd1bb13927d0ff0780ab0b000182c508a5689ee1ce0c91536a7b4060f14b832ea060162b064c0ffcecc414300a8211043b84d8f809e8a0fc00182944898ff58a4192e3b10c87328042060e14a83e496746f21aa0a01b600accac489403a6088100fec8405100fec960727fa0a8100c98200400608491fe22422532d5777ad2818315230f107d0f25b16b966d06b0018f7541820207f418305220f03fc060b95d9eb1cb0be0933e7a8974a63b04fcc888784192622332b1e23c3c16bdf9d8f5adc03590d4173e081a45701b400f00a126d4210f30c974280478727b6de81221001a0ee1ce9fe800001fc11f6060a53ec1d4fecfb47f15bde946ec1920)))) (cond (Nat.blt j 17) (cond (Nat.blt j 14) (cond (Nat.blt j 12) 0x41d02c42be1f2d968187c754a042c0bbe5d6e8ec17fd974a32b054a8280286e5be8ec142d2b132f2b00ed75480460018e1673062841cc18ab12b074060ed6bc1d4df58e4186f3ab06f06c060f56c418eb060e58f54d41901dc7f8198ab81e52c52a5295a8d9ac1a81af68c8424107c0db4218041acdf419d0a43b72160136475db32a06172d928185c964a06172dd2810ed751806d93e8ec100dc9610725b68ec100b742705d658c68132e721ba0b05a2e5f6cca8101ff58a4183f76b2b62a823e0b8394009754105542e3ee099c9d4a07f60683302301002b423c318adda4a982d9086e82c1626060f198018283787018be06f1c4fa64309041c4cb436d90a0100c07197db42a04325c8601025d2e8ec1a97430904192b32a5d50e4127222500aa4183e2af0c7542805952e8ec13b006bfa6543904c8405f8060b98c9fe8da8e0d9642804183f5fbc75da4b0401d50cc100c9756047f09a54759642a050fc3b65d60158bf003e98d41018a818620e2631ba0b05fc40371d94162000dcb61057b4182300b6431058d8cfa592e8ec17af68326206698a742a04ec9200187100dc874058881830321ba0b04032e60817e853c0edc98804cdc18ee2725e57fb231065d89841d5086010054212046a32576d2c15e60c9521807217692c10c95328050ac32148601fa3210905294ebcec658ee82c1 (cond (Nat.blt j 13) 0x141bacf8403b6d94107152857e36f23b289061f8187879f06c35eb9ea13e8032548010edc5280450ba0bec54da3b042e91af1f69968100c754604c801a0198bc006b2063a0196a063d0aec8f3e990c641001b920b8063c80066f08dc0325d50124d9032548201fa631090549cc4281001932734068e4187e6be42c0e56e4062b1880398fb8325cca016a9062fcfec2fc19b2062c5bd4cd8bd4187700b653105b9170ad0b30b50c95428052b47066d08be5cee86c10c01d0c4c10a72ae1340b72fc0018b21d02549d0c681859642a049a0006385a94186f6bb0628c2d02d4fcd7dc19390097545065d6e92c14c806194890306a3e50fa31bcc2b418ad131f6d9281001a81ad90ae86c153e1ff729631a065ca8c6c106deda3109040678062b819300aa963ba1b04a81586a5d0c641643ba1b04321d4a010629a1f2d928100bfd9c818a82be0688dab0192aa654219055b550ae86c1322426232c7db54a04284af0da97531904182e2aba9742190431d082010019f0060cda94186d5e1062f47887d87d14dfb68c8241fea32090402e58c416f6dba8ec184c962a042d43b7212013ab0018ec3e607f67e061996e8280ea01838062b018fc2f170c06298898436c06c0743fa97ba65a0429c021d51010608872f300bb818a306807e661076421804ac59e818a807a06188ec81cc18762ac067c418f8 0x41d01e29bee8e8100ba32604036e99014b200ba606053d4025d498100feba70403b6e941167fa64219041c859f27590a810edc728040325c80100193f0659d106785afdce418f767749abc18633b4727064f4dcc1ab87b106ad9d84192b67f0db7328041aa700a64350418f95a35374ed2e8677064dd76036e8ca0152cba1a0402e8c5c106d00b731307176dd281c5dba4a04e89600ba4170432a14a012ae32500b741306a16d8ec13f53330dba828069d2d8ec182a741a0403ff5019b16af7290639d99c3b72a60167e066e019bd66a0669819b46f6064b1f76c00dc64305594183100b860304e84d801aa572e063e19b019a66ae067ecda4eac4d15a036dd5201c9db75a057b84b8032e600198cb75a052c91c82614ca012b806485985300dcba1055d09a14f032a0860114192b95ca84a06572dd28119d0ed82c12bb0255298ec1008543104d8ea12d8ec12b20ca84280403716e847a064983b003706e3063e4cbc1a74065ec02994d41975a63b051dccb805a66e0063d8197836d00a64310402e98c4100ba6330402e90d413418a2061f16a82063f8b266442e0188b908fc03686bb063c4c9c1a6c065cc2fc38d1c4ca0db81e81b8db0bc4db4be1000196243c061e03d418ae6ee06389c98d9dae818f0326069adbd018bc764069a4197263042c0f63fe481dc8ee58ae86c1068f818a106f)) (cond (Nat.blt j 15) 0x14346a34392f9061f45ca7d63b040842a61b04f90aa82a80066bc2fcefc2f8f802a9cc6d82c182a731a040738065c1bc02ac2cd0b5e8019b63ec06cc4fb41a3a72806388ddd486182c14340a3065142cd7b436ea120162a0912f04313e12c0066fce9402dd51410b302086982c13e32f50a00028c182306ca1ecc197d6f1074426779066bcf941b2a4a10b63e64ded41a337317ab065a5ba4291c841a3b06763f062d41a2b4fd733062ec1981881afa065b57dd6adbac2b036ea52010756220770783fb07c23a45ca91ca632e868100edc94058643b6606010cdb10a9b20b9d0a10854c2c13b762027a5e207a0a83bd00bd8eacfac02dc8541428731a042b420a33f107766d0783e4196002866369d681754b63b05300b752705b9d0820a9d468100b5425043b6a0a01a8db54a0407f206bdc18c02dd4c4106ba019019802d4c4c17200dba928055dc7a178c19356b51fa00c982404be8bd43b720a01985a63b07236e9e810c85318069d6d8ec100ba71707236dd68100b751505d4ed82c192a751a04e8c324842010019e076a1559018819286a8067e867be06add1801874738065b819b207a07b07c07907d1c8252e8a009754604b305c81f9dac5cc3b71d20147a00c9742040066f1e76606491a91cd0196a07d7aa5a4067d802e58cc17b906ac90ec186f066b41aec065c45c4d075076077 (cond (Nat.blt j 16) 0x41ab756f5397f7068b418a106e99eadec4183106da019bb60366086010dc982804aa95dd2f4ea92e42cc03ee98c1fba6439054cc4c16ec9d89b89b5895bbfee98c641fba6309051a12a4da0047d7f0068990f01ba1061e81b7f060a819f47680eb06a89ea1ea81aaa06ac8192c062c8187606089fb13e04e41ab70fd00b86230419bf63f06de9cfc3e9ddc32a0ca0112b43b0f807600ba6160402e98441062b002e990c112f00ba603042981cd6c99a17f19d019fc066b89b4a76a243260ca0122527e0a637f983b61b042982a03c02a81a51802c1a92a631a043d43d82ac18bd6e313b0c853280432150a01442924a9cc681375063528310a040061b01b715f40d8732805d85dec1a99ad8fdde419b17310ec0f446e7e1067dd0b41b7242e069edda42f01a735657fb7734bb06c2a10e90a30ed982804184fe10e120db7528043b6636dd6814746ba43e062d0a0da732805cdc7852a61b050fccd83b6a16016aa0ed86c1083d83bced90d400f4a8db74a04edd0002ec7a8db75a049e0706d3963bf540429ced86c10ca7428050d9d0ad86c10ed852806176dd28101d9c197f6ff0ba0e243c7af06794fec1b603fc069a5cdc182553300b875005d4ad86c1753b61b057f8329d4a010da7528042b9c906110f5d3c19ea743b61b06a17592c13b17c73b420187e0c006985cfc19776f70b272f7e1 0x1060a4193706c9cf4bc5224d62f20af0e8732804021cc9015ad12b23882cb61a0403261481201a01941a401d8c401a9731090419370785310c1aa947242cba64319040063c41bf61bf064bc1aff06826b3a027606f973db1b04bd419e84e400b61030405e24f1061901a7a4b0075068c86f418a006d8c32d50a0106e901b5e3ba7dfdd49dbd4b5bd5ad57d062c419350648c197d064cc6e89e650ee86c14d4548d41980069cd3b818ed0629d7dc01d50801007543004aeae9950e412205b8265064c00069bc19311b9066bc01d0c0c106d0665cecd8063981beb57a1b47f05207f400dca94053a0183b069c529c1bec061d52a13b8025d4c41516f0036e9801067dea6108641008742604a3bc4ae6f728c424100a310504028c40c12af68361d0a0100a4300056c16b15b15f0197e066d8032e8cc106484196b1a82672240edc75805d725928101f893c9f067f0192800b6313041a29063ef2576cec11a6155db236e9a810ed87280403b72101001962060d88e98b90c40068e468d846a608424137d982a31b0558dee53a5a8d59c19f3060941a3b7bf060fc1abd00ba6370402e8c4c1063c464ae98c42414ea42b0ed985806a6150e4122433922f427310a0472ae001a3053c3a3475829631a07ee8c42412770e8742804aab25b6cec14e253a974db3b054d47908a25936cec11e61fc068e00))) (cond (Nat.blt j 20) (cond (Nat.blt j 18) 0x1063c01ab824400ba415042686a819ef22c003942f82c002e8c541064f41c625f122b560062cc1ae94ff071914801e8844021d5181282b41962501866576061a81e01b7206da86a828c0325c881140321d40175cba3a058b4788b946908cc0065b81a324d8a01fc0321d48100a674062b01ae212990c42410bc0b50a6064ecd21ca41b740aaa963109041f5dc00671063f42e818a906afc18e342e07431080419a20611f806a896d032ee5f2065a21f6d9281233014cc18aa63c06ba29950c6410018be5317a023426363a00192d0b40ad07e42407f5e1060dd59c183b069069c54c018a306ae53bc1c34062f41aa506db14a965429041bb5246065885dc19bc0649818b0061f14f87a819722f21e9c9db65a045b05b422e322b2b37a176f4be4b7014c82901d08420127274c962a0401b0c7dba6a057d859c0321d081002ad6e018b42ddd90f019240a40753fb076060b94f9be01a68527061e81ab04e6070ac183406cc81dc6078630065a139cbd0722d975db3b056e48d4407807ea31b10b054a81f158019fa42307f5b4962db1b048c80062c1dc948ee9950a4162b0e87548042941a6207107e6f206b98182e06cb0fe52c428d2a94f16c03b65d201761238963db1b068cac42c1067cc0063e81bff0a15ae1e806a88025d0c4107906b0608d4cdbb41b2f5e7068f53f0186f06a952ec1c20 (cond (Nat.blt j 19) 0x61f6d968133f2777fd0c574c952a0437fe26457147d3363602e86ee016b14c56b54e0cb4074ba32a041f1f9cac0bb00063e01b2e062b16f0193206be818b00be1291227764b207c066e07b41a32065f1ea88f56d08fc78c1f99d8cb81bb006ca98d8790beca8c3a4b06bf0187006ea87c0032dc88106706b941bb706ce41b35063edd72d92810e80ef10ba419ac06799dc992e8ca8172ba31a04bd51dc07b97bd2795684764fb002fc192c06ce8028c84411220fb7a323662f062956d418a90b706afc1bb157e063c41b2753d072881af306595ae419c506ccc1b3106cbc18f585cba4a04af418c0321d501222067e59b47901a295ab0e8325066fccec8d8af479c380b89f00c975205ed1ee09d158d1c53d8006eb401d50c412f35392aec8db65a04600187e5ae0fb0f4577063c83943981a0197a06c067062181bfb063b9a801b2c0ad0eb12600c86540426ef2f02630690018f6cba3109042f59843b721e01003d83bc38018c19750676ad0e1065bc1c7462323d061e56a41ab3572063941afb531071d8193d061fc1b7d5320ac683a4f0e20f3ba642190438b73eea6815ab0c86428043a190a01066bc3a032590a010e906eb57f323b65a812ee0fe8758043a1d4a010ec875807a3f71a81a975219057eb1936cec147f2a485c642a0400e80e10b354f0a40b20659d9982a41b04186a57a 0x4613eea54641642951b05ff83a8006f9db843ac3721d2016300029037190a01c8da96a0773ae9a8107d0036e9920100a86420402ea194106ef9ae17f18b01e4a13473c06ce80288e81cbe4f70dba65805af818ee5e9065d8193c063c01cdc581ba406dc9880020c84c10b33262419b35a7a653109044c3236e8e812c1b3500c8324061b6e8e810c82108043b6192013796257290018e606ef819f4229069b819b806588192e062997c0f99ad96ec1c3d5e106ff4196e064d018e816550e27b06df01b6a5f806c8819e40ac2ff00c9856043b71c2010edc718048a44895f4aa8d8d4c6e82c16700c95318040321c08100c8712040321c8810a0061c8186a7a8064c01a7c06db8bfea5950e4112c0c96528041c3d16636f0a70ac36436e5a06fc6fe36d5fa85db32a043b61520100707f065ec4e04c5e95385ee49b199418bb5eb0649c1b3d06bd4cf0197106f9d6d15cc1cb8065841b6f06efdb581b6906d9c1b6500a32150436e8c60163ba31a0402e8c5010649cbc0d89dbc02e8c9011f7068f16f9436e38d889a5a80b8d4a87e8ce0a981c8013212b77f4bb7b326663f062d579418b90e7064841b3706bbccd8196b070f16b95b41cb2064ec1b2306da41b73066ac1bb90a5067847d81a3b066956f49a07b003b71d010f11ec00cb74004295267d63f0f70ed87480473227243252e507e)) (cond (Nat.blt j 21) 0x1480254c94100b5323041b7206ca2ea14ca4106a941c67681ba30ca841804606df818f8004310207b6c8424122a176cac1648521a0400085312059214c6810ca8318041d904201418530a05060c8281064a6a0f6cac106cf80074c1e10e919214ca8106288c932b30b041b2f001d2f067f01d2d06bc0015084c10076424041d908201ba85219040214c8011ee294f018f300b93130402e4c54106a9ea136cec1a85db3b04bcd8a14c681842910b041b6300b9103056c01b36a83db1b040b54210906610842412682ec001cfc069ac1b2506ac4a2cc34186f061ac18e737053023c0019643c1bf2070e98dc19a0067d9ca0032e98810edca6804372a620166b066ed9d4196900ca933041a2806500ca95304c8ddce1ea5528106ef832ea1e01441a81cf40698c1afd06aa41a4194c8201065310807ee4c8241fb93109041863060fd8aa4c68136352322f001b81c2106fec9f81d3407488b994ec189bec1958a0000013c10cba98804197106f8c1ca400ba9450402ea51c100ba93705e8802e94d4100a9640041ce776400a532205ebc1baf06fac1b7964cba3a05ec992a54e8100532030402a19001feba95906ea54824119cc4193300eda8405e77006db85a02b403b72941064bddb72968100ca951040072ede901b7006ed81b3600ba965041bed6e700dca9604cfba950904c86542c1 (cond (Nat.blt j 22) 0x5f064f81de90720095435041967062b418af061841cbf078b01cad062c41a81a5f9c1bbb06d841ab3964b53b041e3d963b51b06a5ad4ec1a86b53b042a590a01187d3d4c84241321b50b06086542c13a306196a36cca810190ad46c1428631a06a36d92813a6001cf1641d7a075d01d236f06802e19441068b81c3647d06ac9d06b89e0750604fa0610e206ac01881da53c1db90e9076dc1db506a91f6803b69c8107195b6803aa1c010086431041b69503803194ca012aa176d2c10a10654218041938008542204df420aa001bae06cb802e4c0c10a6065dd781086cc2c1821930b06a36d0a81370001ce3073d5b893b540b50bc071fc1a332c1d6c541d780ca8728041dab00a985104cf4195706200985210586431d90a0106ad41db000ec8760418f672600b932107b3ee6281edb3209057495001cba7c1cec6b90ca875804021d9441075fc1a6ca86db5b0432a192010ca862804032a1d010ca7648069db6d6c10eda988052ec032ea5410a20a9071b01a20069c032a1d201075915581ba706cf6ea54ca4106b881aba071d81c7c3dbdb6bee628106e00c6534041bb654951076ca85a061536cec10ec764804031d9081c6ed85a07b3f69e810fec64804000854350432a14e014002150481064841ba131334e001ca46a17ac0759c1a600098541042a550a010ca85480419dadc3b6a1e01 0x106cbfed4c8641c86db5b041df2061e41ced7e186da53a046f00a64b53b041ec1f323699281073a41cf71abc86d95b06a12d4ec100eda95050981bb6842951b040076885a41d2c76f0b80b90af078e43d41c41e37078d42801b2400b5431041cfd0b906cc418b10bb078a81841bf90654208043070d029e50acc2c1065fc00b4075f85941d2806d903c41b41f01cfa062b9e06fd93a81bea0643108041c7176a06aec1b617b3070ec1e260b4078c81aff0b50b7074c41d37078c03b2a1e0100edca7041b6f0635c194842011998419f8628431a044aa4c6c42c11271280718083e20ec76280614b6c6c120076206acc4f01cff062941b390b77ab56d066d41977066c4492ea4c8241932b10b06152a4ec10b776ca84a041c3900ca854071fb616810edc768064cb6c6c10ca5428043fb1da0100dc7550715364ec1a54db3b07b3f696810ec54280400a5077a01c8197f07595cc88070ec3f2e508424106598f9839d886010f23d9e81af93bda8d942a0400b441f072f41871073d41cfb078f81df4075844a01ceb077076e1cb81981908420100954250418ef07086e4c84241070d81c802cc84c1fb321090401908081064f61524cac1954db3b042c829d882010e7620805daa1528176ed95a042bc186b008521206a364ca813ad001d20074c9bfd4a81c43c81a01da90768c1a51068f83e41cbc))))) (cond (Nat.blt j 35) (cond (Nat.blt j 29) (cond (Nat.blt j 26) (cond (Nat.blt j 24) 0x40068b9d214ca81ba9321906176a4e810030728ad4c842410668cbb41f20017f01db8076d81be4066883b5d92011646000f50f6226075900068b41e6806f941931528301cc60c1a37065f4197f2c1daf07bf03d4ba41d630f7062d6e5bd4ec1001eb407ac81c21072ec1ba11e00751e20c86218041a22216530a04b9400798c1ee9a86b32b043bea1ae4ec100fb53504306fec6e8194c86011bb0bd067f0b800068b4197306c07694000864250440003eea54106706edc4b44b019230801aa075b81972001dbf077c5ef81b290700608c4b049c6e01d7b06eddc757a44c06c41b2f06dfc4a1f1310fe06007195b07a981b73595384ac306ed4abafb98a05fd0006df579c18ff067e401d909810d7642804695fd5db6a568100a953506ea54c24148ef46b1ac6ea4c42410699c05e0281bac07181fc14d00372a4c1c7da95a05db2a56810780002a195c1ba8643907eea19241ba85439041d3c7e4063c0986ea550e4106e8c1c377e7361c8da95a0403c98914df848f800065422050994c681070caea54c6410708436a552017e0001da507b841db77a40f20ed17e075841b7d0ca754804029d9441501ae306bb5f9d6b43d05d41e2006bcdfdc032e61810eb0f4078dc38419e00dca87804032a1c810a2067a018e2ba53219041d2d064c432e192010da86480402ea19c1fba865905ec48b85 (cond (Nat.blt j 25) 0x1ca7db6b059e41bb706ed4197b070bc1ac5dc19419bda5321090419fa07c06fc01e2a0e2066c01dfcca9db6b072a76d6c1ca9db3b0772a54241076e81d262791732cee4193616d963b50b061ea59281061e018710ca721805d2a4ca81a7db32a043b69d201019b41c23065bdf06eb400000bc1073c81b7626a06290196a2300dc87280551e1ea4ca8126f0036a5ca010da9748043b6a5e0106df01da6443073b018723c8a94a95cb0b049a805ee0edca88040372a441ca6d53b0482ea1002a540c1073d321b696c10be076a40721950b057e01a711380da9628049a1886542c1066001e301a1064a019221350bb069da1f299281060e0006d881864a9cb53a047ec023a0c8ec4008c8187106d8c8e6ea7d4ec12390da932804007c9c4c019765a1b6d4e8186db32a041ce212f001801de5178066cc0078901e360a517116317616c0a4061e018231fd16d62e06f901b7406db81de017506ff07d82842882d4186800da872041944e818818395b72b61fb54186b060f403b61d0106e1c5b85b43085751001ee60668419b30658c1daf001c2662a0b92fa0f3068b81c2aba9521904f066018a03cc1d26068c81a360c76218054d81ac193f071001bbc626068e81b01bc9b4d07afc1bb00a42570699052f60f1ba32109041a2f0ed7628041841b818c193c401da83c1ad223e0f186da32a04193f 0x1a95cb3b0418ef0dca9780406e106fe41e81c39079cc4ac19f9079941c21075e4b204071ac1f2e066fc2063e41dc1af306bfd2f0480007cb419be6e0070e01e7212a067e01d78287e31db6d6c10798d252536c3220699c1af10fe4ba001eb422507dec32d4ca010db5328044f41afc06f981d6e06690d941ff107f001eb16bb071c42b819bd0ad070cc1e6d125067cc1e3f07a8cad81eb3222067841bf3075cc1f200bf06440f14da0407606fc436990a0113b06688af0b90ff9932d4e8136206f8c007c8dae01c30079a82ac19ba122067c01e3c07bf41c6e0aa061341d7031085942c1364781f3a06fad8881bf506fcc6d428c19fb0bb077cd8e81c6f06f941ac1d4a075a41fec1b6643b50b05086542c14447f2a76d2c11b187a942a046b0fe019750032a50a013aa536cec1219430a04007cd41efb12c066b0cdc06ad0718c28019af07f070941e3f0f7067941e3107bc96864a53b041bea06fa06a81e0b981ec19f0d532109042bc19b106f8c1bef07cc818018c1bb97c1a510ca97280432a5d201081fbe074ec1ef60790669c1df3332127001f3d2ad06c0ca932806a76d4e81074e0696a76cca810ca92180402508481921b50b0402e50941141ab587cb32a045ecca432a58a0106500b9625042a4193a00f898e019ab065ac187ca96db3b041ab8001ee60097653041efd06eb81ee1)) (cond (Nat.blt j 27) 0x4280250c42010a001cb81c66071b81c3806a068b00120068bdcb41c65071b41cc2070dc1a41a2b001f770ff071a01a2e501c3a32907272c073883f800c840c10728c1ebd1750698c1eaf0b207eb81c3f0799c1c630778c3a4906da41aaf06dad0470067dc1a25076f41cb50a18115489065c56c8982882a08658c28100b6303041de50a2073429631a059cc1dc1cc02240b607106498007e078d02c25ed4ca81079ac2a5c86010b2064a80070c4c81c8c1c7b07ad45b41a3b072e41fe0fda953906a576cec1160072ac03f6a101076f01d2212c067e81841cc3f61c601698b84a81baf06c95486cc2c133886db52a04007d9c28c1f7f070c01e386fc070d01b3a06a81185adc19be067d81922076b82a82831631b50b042a58c6010be281c4007d91f6f9071c41eab0ec067ec58c1a31079f419ff070dc1c310a00b30b4070bc1e395a9072cd96280da421804a07ed5ca9b532a041b35649532a05d254ca8106ffc02a509c10da96480418f20074212042c372a5964187ca94a05aac06ef0719c1ea11390689d7f81ca50e107b9d3801c35077ec1f620709c1c2f07ea01c7900ba537046e41f3b067a03a81afc067b0a06100c8644043210860184a532a061254ca81071d87129064983d8c903b61c6010f486da52a0439ae94842410688c1b771b4a95b32b040070fc18fd07b06c8feea54e41 (cond (Nat.blt j 28) 0x1483d06068f01a36121e94ca811002e94c41074880068e4ee92f16f419b3068dc2d01ee706bec006ab81efa06ea01bb40b31e6066c8d80f9c6d81ba206ff119831e5328423105181e32001fe0775075c48905b500ef072b43b01a01b77061901ced07c9c6fc1aad07be43f01ff8072a41eb1072ec1d2b281a6f0e8181ba706ecc2c879419b133f3e61b506e841bfb4650ed86280478cc990861b6d5281864db3b0550acc2c1078b400a0c92d43218820136c066b419ab071f7ee588241fba9659044c80077f81da4073d963428290ee06ea899c183d0c87208058fdca4c4281070004a03cf72a54e410f3071d81eae06e981aec07f076801cf23654ad061841a2a262261064b43ddcc4007cf41fb2072ada6f17670758c7d84fc0254c801079f01b68060d41cbe07be06c01a7e07ba8025d954107f881c7507d943b01fe8071e41cab00cb984041c7c073e83e41fa500cb870041c7d068bc2d92a59b403b6d541077d01d7a073b0032e1081962b51b048e41abc87b532a0612d4ca81060bd28c18371c3f43a01c6c07a908ec8e0a1ad060c41923076aa4c6d42c14f9ca9d53b069f6d928172a931a043b69ca01001f2e07fd49fc1a20079d02bc2c02c81a26064a93b51b048c98ad1e5da63b51b041d72079d81c6c27c1592d4ca81a9db64a04ff029018b8429310a04067d00964200590ed46c1 0x14c1d3907dcc8ac1af907d942826136076f49c06e41be3062c01fb9073fd6c81cf90749c5a01951b80372a1012442b9fb9643906e5908641075a019fc4ae06ae01be242f001ff007c841f2707ff88285b01c3f070ec5a1e981bc03218901079b819a13f5962b50b040210848184a962a04007fac1efc07c88282b23006c2b3067d01d622353f2a96db5b048d85c81aad00adca951904a0ca96480418a7ba9631904007ea1ec82825075a01ab41a422a06cd01f2000d7653041f2100c7653041f700053205041cf506c0749c1f611f906b9c1f3307fd04908a01dab23e1a706ec4187e07ddcea81ced07afc1a7b069bcd1c1ef94d0f038d45e800c8740041bb247e3b5ba9510904ecc014c4041067a0187f3e6863db1b045ec1e7b532b10b04007fd9ea41da52381a1074fc5ec1d2107cec7cc1ae107cb41ce10a0c089c3f0ec81e2f072ec1bad532cb0b051e043af3b30f022506a801a7c0ed64280593714e81001db13aba95cb1b0419b00e3001f370096211041a6e07ac81dba074b028b0862b51b06a4ad46c10c1a3c4293a9072a81cb2874a92b0439d1bcea8e9800dc8648050ab73aea2813a35b546c74c862a04007f941b9de85b41a7c075d88a45c81b7c061a41cf207cb07901ab207bf84841ffd072b81ce007a981aa0072d81cb8072f81d3007f85507ac0db41b5c904e04894423))) (cond (Nat.blt j 32) (cond (Nat.blt j 30) 0x7ee595241001ab906add0e8000ca961041aad068cc03b661010ed9628041aa54ab7af962a31b052ad2b12b41ab006ad3a3f69a814ae06a9c1a254a5fda310904192c7314acc64da3b052b80067ac282d067c50e81fa6075a15d41f32075901f7a779076ba5976d2c100a965304287d965cb4b0419ea0d87508043a1d420106aac1a7b42c0689c1aa9fba65490400a0e878828361a47ef176077ac1da50759c1d350749c1d2d06bd41af10a1881fe70a1c81fa107c841efb5e02390748c1b2707cac1f731e10e327e1e706fc418be07626706dc41faf07cfc1f3d0607de1802ea59c138d2c2b41ea0078981d78077d060af101d2806bb01cf81ac5341760c1f342eb6c3f21ea58a8154b9c2c81cfb062f818e60638019b22f00b15a90b30b40b500286f074801f282e70fc070801c26163164166062f54c418e56e0070a02d94b83c82dc1e2807cb01d223320bb2ef0b94b413c065c02e8000b9637041faa932b50b0432e4101bfd073cc1fc0321c9011a64210f853a13f1620ee0b207f001f2d1763cb85ec018e0066b00a96cb5b04b804f04fc1bf90af062d81ec1f1ae43ac00a0bdf901cfc16b0a1ac283126213706b885e8fb41d3e06fe05cc1e2a5b2cec1067bc48807e2074e81f7422c06be81f662bb075b01dea681ae000282c1b40b506841f842834075dc1ae31b323906d8c1fa1 (cond (Nat.blt j 31) 0x41b34069a41a285e6070e81afe071b81a6500a6545069972d2c106956657dfba6539055c8193007fec1ff906a8419e24f6076f41c16e525b87ff06c841a777f506bdd3c03a0842014a30c1e241ca00c8524041ea77362000eda628041aefa62b31b0403a1c90107a841c755bc001db207fa01dec077f8407a88036e8c41964da3b05df9cbc1c725b7065d8193306999cd819380c4001de907fdc28674aa070ac1973064c81975736069943b65ca01064da5d7692c1001c01a335bd0a1b01b242310a28d1bc306bd81e6c6a107b981e30076e81da6069a11e5bcdfa003721c01073e41b25001b2c0a2cd4068c41de407fc81ffc068dc1db2068cc28262c03f6e8c1069c41abb069dc3b6596017ee57f1724ab076b01c6e070901cb4078e14801fea96dba3a0402e8c8c15365285a7078e81f28523654db3b0429605e100ed654068cb2c6c14bb0ed54280553728e814ba068fc05b10a1801af8076e81ff219ef0037261010dc9658041cec06be07981c6406fea5b2e8e81fba3209040076d41fe33fb4b2fba3219043608420106fd40361c9010019fe0788418f85a807d941d7707eb5eb01de10a2c81def0a0bc2860068901a2007fc4025d940146c00965430402595141513cd3481fb6075daa590c641063aa9976d2c1075d8197ba964219052c12c436190a0115306bc847b60698363ae5a81 0x162f628071f01fec077f828345f2757f41eeca64db3b05e001aa9077f02832069a029ad069a58b58981c7a0a2d019be7bb06abdebc1aaeb654219057ea5f6d96815a5001e330a1ad00668a98b6c6c15a807de800a1fc032ea40100287d16400287c060bc00a3c058400a3bc8ac00a1e4032e4d010028ea0098633040069d17f81b2b076841ab1069e81ded0a08c1a390a5f9206e8c1a3a07eed7a81dc1e77065b828ad06d957dc1c6b0789c283f0a2941a76078845066bdeb0186706a81e825f69968106cb15ddea17ac03261081069f41976984a62b041973072d8657a7a17bd06ac81f6c7a5063574001a70075fd1f97e97cc1c67077f4037298c14ff4b306c981d7c06ab01c81e72065a41de807ff81e220a2801a7107390193f00842130403210901101aae5f4fba6219057d0196f2f9065b5ec01a7b85ca62a0419aa001dfd072fc193a5f45ed071d41e2f071841df706c841fb15e006c941de307fe4287b5e37055b700b6315057841eb053a07fd0357b4ff067ac01d908817e5061c1fc17a4053807fc97c41b225e0077e81cbc0a1e0196a0668dfbc2820063e57a15e9788186f001df9072ec1936076fc1ff50a1dc1a3644186e07abcf4034fc065a65f6992817ed01cf13f81c7f0668d7901960069cdd8c1965411001a635ed07ea96e41981e66064f41dbc07fc9fc41e260a3dc287c)) (cond (Nat.blt j 33) 0x1487e00299094107eec2b59d418fc01813006bcc1ea60a2d19f4283a6692fa079b028a2062841eb6061ac80e992ccac106188182c07ee50b80584b81af1079a828a007a9028b207bf8fa41b81c38066003e2996ccac100a6525041ba13e62c1c350076210065f68ca81061940079f828ac6612f2073801e640a1e818a0441e70099c9c06cb01b220fb06eb18ec0079f42865076e41f7b0738428630a2ac1af00a998a642a041a2506fe019f6101ab7081d3e0689c1afb1d9c9806c8000dc7548047001f770065213041ab4ba621090698f2c2c166c0dca628041af9001f72321cb0b041e6575cb32a04edc03ed8d410708c1b3b75dc32a05ff400f906af199828f506eb58fc1cb3078d4286b079bc283707afc19b60aa07a06facf061c4372616010dc9848041ef1078fc1da92819f61c3066f81aa98b2c6c106e201af0002871079ac1abe5fa0085426041ae2067d81ae306b99d532cec10dc752804007bad8f298f2c6c106ba837299201001e36638a64cb3b041ae70dca65804006ab98e18c41b019bb06ef41ff562407ac419a806da41e270a0f41e610a1e41dbd0a2fc1b656c03b6a5010eda658058943b6612013019af247066a45201f7207bca8cacc2c1a31b30b041c7e0679819a5067a1ea41ab8652b31b041d019a9200078e81cfc0a2e019aa0678c19a80085424041ab5067940 (cond (Nat.blt j 34) 0x10a3e419790a3bc18e312912a07efc1df506eb41c210a1cc3721c6012ee631cb0b041de3074844a4ccc0181c05a01b2b07af828ec57152406fb8cc8361c8601073fc0105981b296b30a5881bfa07af028a4078d8256f06d98292262706ff19cd7d80062f448c1def0dc8758041bfa001ac58c1b266b00a4fc1bf76a9073f41be10a1b41e7f0a2d41eb90a39c1e330a4dc1b2c06ca19f0cb41cfb701b6306ef4c0c1b671626ad6af068cc1c67781af506cdc1b3806bd018ec06cc01a3d06efc1864066bc1a61061a81d7b85c974a0419b7005841b2429ab81b266a70a1ac1bbf0a4f41bf5069681bbb07adc28e567a32b07efc293567d1dc06980406bc81a3b062b01a3f075e41a62b642109041afb97db64a04192a004f81b216ab6a406c9c40e0068b81c621c1b230a1a01bbc0a4e81bf20665c1bb807ef02932069c5db652109041a21742801a2362707e974a62b041b29004ec1afe11aa01b206a10a1941bb90a4dc1bef063501bb5079dc28ad07ee4292f06c9080c1a6e069fc19ff63a061ec1a2b06ca9a006542305a28013906bf020c1aea001b21079e01c2a0a2d98dc013706be9f07ab428bb6a40a1859c0c841bb5673068dc3a1486010765218041e710a29ee990c24106be59e8293006fa0d06eb818a507ae81f380a4a01afd0087523041a2d00e875404187d183061b8906c9818bc 0x43fa98a01078c5ca14c681a6ed85a05583724c424107f9aa1724ec14f60a8542804006df15d82939072fc2a3a07dc41ca507bb41f7306f941f6f07fed0cc29630a5a42a3437d07e9c2a2c07dd41b41be70a0841db1472932b31b050f11bc2988420107f84287f0a1d428250aab918429d50a01077a16854d93b069fb61681585bd506ec15943b729e010edca58058a69b150a81a76cb5b069532cec1dcfb98a071536cec10fea768043a950a01eafdc5a040741c670f20f106edc032a618100ca98104032ea00100cba87043ac1b685625a43ee5355c6981f6f0a49568c29b60cb8628054d429af0cb8728041ff707df41f6107bad4302935420181f71072a50e81ff1481f3d0dc952805006eb81bb207790db41fac075e81db4932cb1b052f153724e8100ed854044e8007da0fec1f220a3c01cf418c00c95350654f2c6c1952cb1b054cc1d6b931cb0b041a37077b8036d3a306ea4ed4de8033c07bf02864141cea0d0c4292237707cba54f2cac107dbc506e9cdac00c1ce8075b81d720d76218043105071ec1d75061c9cf803380a3e028b042d76dc95a041d6f954cb3b041c78075c828e4061bdcec1ce8953cb0b0400cba6480432e98a0153f4fd005b41b3006cd81ee3078fdae828ab0a5a41c210752c807fc41ead070fdf9859828eb06ee69950c241095d54f45562063d81efc001ee1)))) (cond (Nat.blt j 41) (cond (Nat.blt j 38) (cond (Nat.blt j 36) 0x1006543004fcc1cfd0a9b838c1f63070f429c1ebd0a7ac032ea08107ce81fe4070e81c2a0edca48041eda901f8296f0ea76480429d902010a764180429d90a010a18419c1eaf07ab41e7307a841a549c02e4c1410ac8802e484410fea6480428b000b91010428690a38c506900a6534042994c6010a631080428ec001df5077f4286d07e941feb150815f12eb2176cec147d0a421080693214a8147f00286f853db2b0429ae0a68a93214e810a3a72176cac156b001fb33fe077e400700ac76a07cc029f4072b01caa07206eed6d42a6d07df01f2c07c98297807098e0a5a8029d908146607dbc2a32072fea1b2d6c10675f40640dca728041d6b0a1a41fef07ecc1f3d06fec02a1c881864cb3b0437218a010c1beeedc9539041fab3f60629c00a5881d6607dd0207407a1169c1de814007c8c3725520107c07ea0f881bfa3b1001f710710770725a45a5932cb0b041cc1e6006aa41dc007f06373d07c8c29e7071fc1956a0296b06eb81eff073c42a6c07e94306fdc1cb33ae4ced820658c1e41f3307a001f8189cf01f220a7981c7e064481bad5a70a5a81cf00a9afb6d50e41072c41efd07e8c1bf56fc4af07dfc282b4630a2cc1fa10a1f42a643ad07edc1bf700a6544041c7a06f916643a9d8a014a600a762204029d89010a762180403aa1d0147f216430a07abee62810a1e429c84201 (cond (Nat.blt j 37) 0x4032d4d4100cb5370428f90a1fc2b245603b2338077b55901e7772ea96c53b0402a1c9010a8721804da9ed81a200a8210804012807ea01ca20ec07c882a3006707e801f429e40a0a82ab30818c2b240a14760a006c0e50049c2ae81429ad075841fa107fdc7101c79071bc1fbf2e566a076c61b254e810a1a829240a2c18a52bd8ac1e6c86c932a05cbd946b004902ae5a86c95b042a1906010a86428041fb3141d3b0aab01fa1071ec1ff10760a6f428230610bb6e40be0a6bc029d91010a2901dbe0abdc2af507f901d343ad0ec86480522588d2a02071dc286362562207afd8902a01e63001fee6220abd41fe2074c81fb000865400428336716a867e0778444680a4941ef1281ebf748531a0402e484c106c0a2ac00abbd30798002e4c8c10a0d428b7453f800c841c14324e14e80650a48819d39400abb81fbb074ac2aec06c0a6cc1a7507ddc1fe70a7e4292d0a2841ea739058c42810a43108041c6d0a294b0a74108059fd9d41e32078e830a2c97dd0b939214f6c6c10a3f400a7c10f4292cfeb210904189d2148681062c85eb2b0400ab8c1f6e07ef82a188601a4c862a042b36181c64677111d428a20a48829d08201426310a0400a74218056078b93b400a394287142d4705400e607d981c606c29a207ed8407d801fe80600da061434070e0a0a0a76c95b0406429a0076981fb4 0x107af96a41a81ac1820072d01b000e80a8bc8a82b3007f8429e9068c028650acd82abb17307fcc1ced0a18c296506c07ee42cc4b4032e90010623453f64fb3c1e300a8804bc2af90a3902bba5afa42b51b041f2ba7cb64a04029d09810fc00907af05b81fee073a019c1fb41280ae0e30a8a8412b075c930abd41842ba30a8f8d9c293a0a3802b655a107b9828ae5e9f2592810a8941e2d096996941deb4b0068f01ce56f8002e81b7558d9c016b07fac1ce506407ec42ac1fe96e100dc955040372144100dc953041fe40a0e0287e0bd0a890286a0a7d81a41e26077c02b3fdc953290440a0c5ca8282b4b266b2a606e075edbc8016607f981ce07c1fac120582984a81f600a9b82941fbe0a0d82b647401d884811429f30788c1deddc95319077254c241a4c872a053ad2a02c0016112507cec2a690a007ee42b3f0ade02a1cca010a872080401d8808107ef81cb85c1fa400edca4042d8cfc7c449d40f7341f47d02afa07eac29b30a68c3e81d61a76cb3b056ecf3350a4a028ae0acccaf02ba4873b51b04800a874404c142a10860107ab4ea90842879071e725b54ec10a6a4c962a040070d53d8dd82a1082017bf00021d0941874b53b04dec29ea56f332007a02aee07dfc29a707ec4297d13142000ca984043d01f2a0a8e01bc1fa80a50a7b028321f8066d41d02a1d0a010ec074cc2ab6)) (cond (Nat.blt j 39) 0x107ca01f780aaa8db8d8e18f2c6c1441bbc4fb0053103042b37076f25472c2c10749613714e8156c0ed84280400a1e83a028ac0a0a0ad01a6e07fb81de200dc8720449d1e4283d0a2cc28ef0a5a42aa917a154c860a91231260ec86280400a0ec28b10a59c2a633c2079941e3317717d1a36aa4f212807bb41eef7b13651f74ed0bb156b86077ec1cff1dbec00a8b01fea0a0e829660aa982aa00a9d870adec5dbfb254e411a112600ec984041eea07bb0299eb87d13a82e21b2cca815aa00fb935041df6073ea1b70ca816f5001e6207be01e6033e0aef61b2d4e817a94bd008d02b3507fa02ab82350acec1fec17e07ff81cf80a7905881f780aa982f41ff60f3308d82b6d0a0c803b6cd410a2e41dfb0bd0611370a5632241ee1185104e81da10ac9028ef0a1842b74282a770a9b429a3081941bb05bc5b53a3001ef03ed5b400d53230500640080a0b88c82b690a2d82883bc30a64218041ee1076481ff50a8d4287b0a89c1e81e370b20adc0286307afc283d2b8076b5c9002300ad9c28ee6670a1a03b42a340a1e830a8982f01e36521009531304022c0acb41fe00aac05d81ff6073c0282a13000cba70048b02b3207f8c29eb0ad9028eb7f10a5ace9c2abd0a7844e41f6f0a9f42d01fed06abc3a82a31132075e42afc0a39c28390adb16a29dad4ec1071cc1981e340a8b055b15ab (cond (Nat.blt j 40) 0x41d36075dc1eba0a8801cfd073f0006a0a2075d01d61073941d3e001e01eda0700a70670add028f6062fc1dba074dc1c3c06bdc1b6406cd4007706e078dc20688c28f5212001d81c419c1fc1ba01bfb2e9a410a0e4032e95410ecb5480402e9508107da81d6d074e81cbe074dc00680790605019c1e31301db33bfb2d8e41ecbfd6b04810196a074ac25d50a01fd63109041d67001bc1d27067941fb0074d0007841806b07a68e062069f8032a14810ad801caa0065313041c35241dab06cc0036e9d41db753190430ecba9804006d2c1e25fecb76907fb2d8641066f214ed86c1066f0070184406a1c28250a5b41cbd853a61b041d25066e800c2ab90043c1cf3005541e6d00840282c0080b0d0025a070e80212641b3400760036e994100528282a007062066a0028d073a0029f073980241841d260080ae8002102250070a0bc0182b2e0050acbc0102b3f0030748002c1cfb00a073e00282aa600a0a9c40242a740080aad401c2abe0070afe80241ff000a077ac02428600080a19401c287e0060a3b4014292a0040a68c0102af80040acc801c29f60060a7dc01429f80040a7e400c2aba0020aaf401b2081ce10abd0186b076c02afa004982a6d0a2cc6c42b720a28428310a0bc3bc29f7501a752bb0a5c428f707fd41de91284a1246d1bd01a720a8dc4bc371d92015f4287079b81e72 0x42a660a7b01b419c1d360680758c1dba542a61b0419b707398ba54a041d67075942b32002a82f43b02b002594c4133608631080510729c1ec1ba20039c2803882e82942a41f4a34e06cf81e7a0aed828a4243077066071f01dfc07ea01cc7082b6206f0640744000b10a10b20739074c2977078dc007b07e0e50af0b70a30b00a00b106cf01e781c2bb40a28882cc0730ecb828043b2e160100ba852041fa30750ec852804a5c2b3c072ff217592c1342971078c400b20a9068f8293006306d001d01dc2f81d82a41e43802a82802c42a00254c9010f95328043a54ca010097533041b31079b42ba3066cc1ae0074b8032a0881063062095310804e0acd42b330acc42b2f072d8026149811003e615010789c1de7077c42967070e01da52c2068d4292768190006d0700a00b70b00ab06a072cc03a61501077941e25781f75072e01bbb0c1901da406af949d8c281075f82a620019c2ac1be095ecb4a043b2d4a0152b431a0402e9488107b954a98c6815000670770ae06e07a07f07d0610ac9c1caa0ac94806cf01f6d0a18c2a25072c01cf507aac1d22073b01f75073bc1cff074841cf34c1d7707afc1d36002ac2b01d81b41e42b41f02841d01841f803b7240106c84706df803fb250100fecb604407d841ba506d881d6b0a0ff2ebf5ac1076e01cf0081fbe075d01cf7074d0e073e81f6a))) (cond (Nat.blt j 44) (cond (Nat.blt j 42) 0x1067dc01230bf0f40ec075d41d670a5c81fba0c2b26079c81de40e98218041e390759c29c00b50f81210ed0f20ea0eb0e80a5c01fb80a2d81da0075cc1bfe0afd829b007bd82b7400b8541041e41deb075b82941d7107cce0ad4c681003f02d439c2dc3a02f83a83bc3b42c43b83f82e81801841881b730afac1bf75840addc2b750adcc1cfa95cb84a041941a01981bba078b01e360a6b01bab071f4296c0a2c82a740a7e81d6407be81d3b074f01d3f075c4207ef01dba075801d6f075841c000b30ba0b00e60b80fc0ec0a6ac18fc0b1f9236778b301d2d076e01dec074942aa90748c1dee075f41d24003e42e43a82c82ec3b03902dc3ec3ad30a090021cc801074a10365701b6f0af9daf4c1c196e2018802614d81069b01e6606e9c29f60770a0f0540e0983108042a271c2ea15201074a02828075bc1d2b076ac1d710aad90a184281002cc2a42fc3983cc2b02d43843902c43d4394d5c1b6a1c032614c1702be10fec858041e6006e8428a8074e81c42a6a0a58829a259c078b019670699818f30b1d4933e601d67066f01d6d1002ea14010ba8528041d22076b41d69077842a7e0778c1cf8073e41d720029c3803c02dc196406fac1901d3a065941d62076ec1d70075003b429828c2943bc2bc2ec3802f82d83a42fc706f841990063bc2c714d406d901dc81018c1a41d6106e9c28a4 (cond (Nat.blt j 43) 0x107eb900a3e01fac0aae81db7068b01dbd06ae82a60070f82dc2f01db5076b8da54a04012d13112516012213212a13f13b1351381610f706ed840a6c01ab807ff82d82dc3fa54a0107eac1ff90fe97280500b0b01ff606ff0c0a3d01fa80aad81db3068a01db907cf01d72075c42bb60ae901db4072a01df70abb01e2f076dc1dfb076c41a7c0b3004f03c44f83f8b06ecc1eef079c43a01cf31020b806fd801250f90f10fe13b1361260f60f00fd12e06ec81eee281e700e7073c83071ac02a5d441073bc3a02ce40b0a590a3dc1f02dc3a81ffb0aed41e81d3806d907078941eab06ffc00fc1230f712f13513b13412a12412c0fb073b839c02a54cc1073e02a6b073dc1f7d06fc81ff908731080439c3a01de000ba613042875077cc214c4201068bc3a614a01070ec1ea506fe42af5070d54a984281072cc01320eb1231240f00e80fc06ea419340790780b2d83a5cca0158032e150106f0c1e419c2a6b0e300b7533042f42f800fc1210ff0e40f712a12000cb8560440afd81a02ba81c297e0a3902aa60a8b01d760a800a7531041da2077e418429a7067dc1881da80adcc3a610a01076941e7c0a8f0012c0f40ec0e00f6076aca0b8078fc032e9581070e40329d5010c29b907bfc2b7d2c2003a44a42a828c1be1003d04842f83dc2f329fb5ac1cb7ed6b043fb2a201076b3fb2d4e41 0x44e45a45845b05d85a01bed07ca45074d82aa90b4b9b0a79c1942a75953a61b041841a6f7829f00b3fc2cc3b2cca010a0841841c7b07b94507ea439439d4acc42810610a2b02b34004d45805945904c04f44b45b818570a4a41fbd0a78c1fbf6c29ed0abac1de8068f480f10b00b10a0cc207b8df068075c02a02bed0a0f43b4017113416312f16413c12c5829e21c3c02bc2c0283206ba828300606829ec0b3ec1be80b1a0207e983b82bec0afa81d6f781d750a4e838140058c4ec4f84945884b84f02a210ad076d957c292707eec029d0c410a7e029e00a0a02aa00abf81ca1076d802e90901077841e62072ac1fe700ba212043b2c8601005ac4cc4b84e44f84d84dc4804a45b44f500a6f01fb868292207ed82ae4077841a360779c28240a0a81d7a5029e606f882c3a070a829fc341dab081f01f41d7e078a41e3d075d82afa075d01e3f077b81d75004e05904c05ac4b44f44d45a84f04cc480c06f84f0a6ec1ae30a0a4384388d07edc282539d0ace48070f890a4a42c390a08c1c290a48594c70719c380a0e500cb822075bae0a810a78695358ac1078d01c3806fec029d51810eda75d63b04016413016512f1371361661222429b50a0941e2307ff42ec2f01e27079d41bbb0b0cc1c230a7d42b3300ecba3041c37ebafd6b042bbd0769c1db6076a02dc012f13412c1331631829b2)) (cond (Nat.blt j 45) 0x401a11a61761a417c1af16817e16e5029a02c2c74082a240a5a82b2c076d828720a1b02820077f01e290a7d01da4069f81f7c074d03a41ca5077a0287e077cc1dbf07a941e71075fc1db10b0b84b8017717b1a81761691a517817416717d16d00eca940520a5f87fdba639041d6f071881eb1079f41e62072901e7e0719bfae98e41075d04075981d69c9eba7a0723ae9e81075c02f41da1065f81ea13e9005dc5e86b85b81a3506ff82a01c3c006b45d85805b45e41c65070e41eac073d3f6e9da41005fc5f05d059c6ac5ac1d69075a02d650a1881c38075c44074fc1c630728e0a8c428107aa7f6e8c6410069c5f05a05d05e45c46806884ec1d6607594283f070d42c67068882abb0b5a819f90a4f41db40aa941da9076a02ab9983a61b042ab60a59030a0d81d26076e81de6984d63b04a005e45945d85905d41d63075882868077ff27ae1281076e432508201006805b85a059c5ac58c5d84fc5cc6885c85e01bf7071ec1f3306f95cb83a0419029f00a4d82a7e076b8283c07fb01fea2ce074fc1a42ab2dca7319049076842aaf18282b077a81db10a2c43077e01dfa0a40087420041e33078d81db40acf81db3004c42be30843108066329d281076ec016416b17b065069cc1e38077ec1dfa0a0a83078d002615101077c01def004bc5a44b01e3606ad81e33071d01db8076ec0 (cond (Nat.blt j 46) 0x41d800c7901bc00829e90042000c6e81db10021b9074f001e81ed1e21e51bb787ac7d87c07b06c07f0181d0a9ac29b10adcc1e2906dcc28bf0a38c1e630e94218041ff8078b83b803a6110107abc2a7307da4292f0a4ac1ea50799028bb0799825d48601079d001e01b41ab1ac1f6707a46ec7987907887b07846c46e06901dac074dc1dab2c1dad07498a0a78c1fa9073c440a4b41da8071bc1df607ab41d23077d25729d281077e428b606dd01ca7137183fb2a6010aeb42bb90f0074dc2aa5074f001bd1b11b71be647987a46f078c6d41d341a1087541804029d5081075f81d37079bc28b8075bc1b70076c01ca307b8b2dbb4ec1541630b042ba8074ec1d3484a521a0401a81b84c78d4541deb075e81ded0a49001b61ec1a11a71a61bf1ae1e21b2406dc7a121ee1b01bb1b917a07c841d350718c1da74d4071e81dea0778403698cc172e9b6cec1071f01dea07788292106fa81dae078d43b25d201076bc03725d41076d76cc84241079dc6fd321090403f58d41ecbfd3b07b1ff5ac114f9c0c75d32b06dd74cac10ec754804c0031a7079a800c5d01ea90021771f7005d86986b85f45dc6905fc6c46ddc0a6a09075d83b261601071a43b261201076dc28723b3066f42c343e5281d78071ac3ec1eaddb64219041ea5076e41ea607aa418fe98b752a043b1d4a01db7543907b3f6de81 0x10020cf22f07b0041c8841da900455eeb6fd3b0400c7482c0008607eb800d316a00319e07784011b068a400da0778800ce072f800c7c08801e3300322a3c1f27003079078cc0081e01de40022270a5a001f21e65c7ec8ad23532205841bc07581e770076f4032dd941ca7ed3b041daf07af02be7076b01bc0443187cd01f11f81c8070073073882802841e2a0fec848041e2547d07af01df007af41df2002307f81f400c1cfe0031f40a380010c07ca40187d87a41dff0071e81f9072e001879c7e01d80147c8029d8dc10031f5077dc0087d01ba00041c3))))))

theorem ok : empty (outer blk 47 700 48 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_case3Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 47 700 48 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v566 : CC8.value h 566 = h 2 3 6 := CC8.value_turn h 2 3 6
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1435 : CC8.value h 1435 = h 5 9 11 := CC8.value_turn h 5 9 11
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2493 : CC8.value h 2493 = h 9 11 13 := CC8.value_turn h 9 11 13
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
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
        exists_eq_left, v3021, v3038]
      cases h 11 12 13 <;> cases h 11 13 14 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021]
      cases h 11 12 13 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 2 3 4 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v566, v3567]
      cases h 2 3 6 <;> cases h 13 14 15 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v566]
      cases h 2 3 6 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1435, v292]
      cases h 5 9 11 <;> cases h 1 2 4 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1435]
      cases h 5 9 11 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2493]
      cases h 9 11 13 <;> decide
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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,false),(3038,false)],[(3021,false)],[(564,true)],[(566,false),(3567,false)],[(566,true)],[(1435,false),(292,false)],[(1435,false)],[(2493,false)]]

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
  (cond (Nat.blt j 14) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x10b943280401340a943280401320c843280401300b8432804012e0a8432804012c0a7432804012a0874328040128076432804012609543280401240854328040122075432804012006543280401260763218040124096320804012207632080400f804321080403003b72d4100a00dcba70400af200372e5c1002b4036ea501002ac036ea44100000027c100dcb870400a600db9750400ad00b98710400ab00a98750400a900a98730400a700a987104007c00db96504007a00db9630403c02a6194100d00a98610403402e5d941001f80321d941001f002e1d8c1001e802a1d941001e002a1d8c1001d81cc0261d941001d01c40261d8c1002c003fb5541002b803fb54c100700fdb550401c03f655410029803ae54c100291c00db9550400a268036e54c100280032e5541001f802ea55c1001f002e61581001e802e61501001e002e5d581001d802e5d501001d002e59501016008765504050021d94c100f0098747040340261d1410000003fc100db935040200261cdc10019402e54d410018c02e54cc100000007c10098725040000000f04021d894101e00b63220407002d8c80101a00a6322040600258c88101600963200405001d8c90101200763220404001d8c80100e00653230401001d0c9010000002bc100543240401002e544c10000003bc100b950304000000cf0400002fc1 (cond (Nat.blt j 2) 0x4026dfed6439040173dc964390401ffdb964390401b4a986439040265fed54390402611f9db95439040223220a98762904023dfeb952904023b16cdcb95290401fd1fa98765290401f8a9874290402351eddb95429040235feda329040233fed532904022f1e7db953290401ac22ffed951904022bfeb95190402291e1fdb9519040227138dcb95190401e91e69876519040225feda319040223fed63190401b7db963190401fffed53190401fb1b3db953190401fbfed431904016698643190401addb962190401f5fed52190401f11a9db952190401f1fed32190401a5db93219040168db532190401681ebfed95090401e7feb95090401e517dfdb95090401e30f4dcb95090401a51a298765090401e1feda3090401bffed63090400ecdcb6309040171db963090401b9fed53090400e6dcb53090401b316bdb953090401b3fed4309040167db962090401affed52090401adfed3209040161db93209040124db532090401a7fed51090401a313bdb951090401a3fed3109040137db9310904013e98731090400f8db5310904017bfed2109040177b9521090401780cb63280401760ca63280401740ba63280401720d963280401700c9632804016e0b9632804016c0a9632804016a0c863280401680b863280401660a863280401640c763280401620b763280401600a76328040136 0x12f7b52d31b040378330b95d21b04033a337876951b040335875951b040333873951b0402bf863951b04032f872951b0402bb862951b0402b9862931b040329879531a040327879621a040325879521a0402b1863950b040321872950b0402ff879530a0402fd879520a0402fb879510a040269dcba7690402a7feb97690402a5265dcb97690402f6fec87690402f4261dcb87690402f22ef238dc9876904010aac036614410032af0022b000bb0ba4b836e61da4100ba8b9f6a61da4100222a00c8caecc97fb6e564100c87fb2e564100bfc8c3f72e564100bfffb6a5641008b372ea5641008ab72e9964100be7fb65964100ab7f6e596410089372e596410088b72e196410088372dd9641008f8a976e5d9641008f2ea5d964100ab7fa1d964100aafb21d964100aa7721d964100a9fae1d964100a976e1d964100a8f2a1d964100a86ea1d9641009fc9f3e61d9641009f49eb661d9641009efae1d9241009e49daa61d924100acffae5524100ac49a7f6e5524100abc78372e55241009baa61d524100ab7fb595241007e2a6195241009ac9a261d9524100a9ffb698e4100a97fb658e410099498aa61d8e41007f8a87fb654e41009f7fae54e41009ec8cff6e54e41009e46ab72e54e41008bf6e5d4e41008e48da61d94e41009d7fb690e41009cffb650e410068372e50e41008976e5d0e41)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x1b96da3b0404ac464b95da3b040462b94da3b0404a8460b95d63b04043eb94d63b0403b5cb9d53b0403b3cb8d53b0403b1cb6d53b0403a8c96d53b040434b96d53b040432b94d53b040478430b95d43b040437874963b040438435876953b040433875953b040431874953b0403bd864953b04046cb95ed2b04037bcb6d52b040420b94d52b040377cb9d32b0403fcb97d32b0403fab96d32b0404603f8b95d32b040135b85d32b0403f4b94d32b0403f2b9da42a0403f0b9d642a0403eeb9da32a0404373ecb9d632a0404353b195d632a04043394d632a0403e6b9d532a0403ab95d532a04042a95ba32a04042ba8b632a040429a7b632a04042787b632a04042584b632a04042374b632a0400f6985a62b0403bd987a32b0400f2985a32b0403fb98a632a0403f987a632a0403f784a632a0403f574a632a0403eb98a432a0403af874962b0403b03ad876952b0403ab874952b040337864952b0403aa3a7876932b0403a5874932b040331864932b0403a1879642a0400b6859642a04037d879542a040329869542a0400b0859542a0403b9377879632a0403b70ac859632a0403b5749632a040371879532a0403a936f879432a0403af748632a0403ad547632a040360b96d51b0402b7cb3d51b04033cb93d51b04033ab92d51b0403a0338b95d31b040336b94d31b040334b92d31b040 0x69ee192810fcba7804b81386a953a042ea1920100ab8cfc5911e4ca52b43fb2de010fecb8804b9c1c0a9800000fc100b875404000017c10bbda654390402a9ecfb98a0402accaedb8a0402aabaedb8a0402a3caeb98a0404b9cbad98b0405a8ed9fa6b04053cdb9fa6b0404f3c97ed6b0404f1b97ed6b040562c87ed6b040560b87ed6b0404ebc97ea6b04053cb87ea6b040274caedb6a040272c8edb6a040270a8edb6a04026ea7edb6a04026c53287edb6a04053087eda6a04052e87ed96a040479cb9da6b040477cb7da6b0404b54fcb97da6b040526b87da6b0404b197cba6a04052287cba6a04052087cb96a0404fe87ba96a0404fc87ba86a040536cb9fe5b040534eb9fd5b040532cb9fd5b040530cb9ed5b040225cb8ed5b0404f0876ed5b04052ab9eda5a040528b9ed65a040526b9ea65a040524435cb9d65b0405224bab9da65a0404e4876cb5b0404e2876c95b0404e0876ba5b0404be876a95b0404b9987a65b0404f6b95ed4b0404f44acb95da4b0404f24aab95d64b0401e7b85d64b0403ffcb9d54b0403fdcb8d54b0404a2b9da64a0404a9987a64b0401be985a64b0404a8876a54b0404a64a3876954b0404e2ed5fd3b0404beb95fd3b0404beed6fa3b0404bced5f93b0404baed9f53b04046edb9f53b0404b4b95ed3b0404b2b95e93b0404b0468b95db3b040466) (cond (Nat.blt j 6) 0x12a7a4cb62a0432a1d2010feca48043800141f828c1f003695a60a700ba9740402ea58c15a2595950a46a14f42d8ea4c4a92c9a0998280a721950b0455990e542c100974250485d0c2815d8002a590a0131085942c10a8421804033e00ba872048e15e02b0dfc3b6e120123d4f40edb82804210842010a82108060ad8c6810741a1ee59281a8b964a04a0a842080509cc4281015b8000013c15303f417352800976400590e546c1742951b041d0c42010a87428061d2d8ec100c996a81ad09ced4dfcbe84a86e948d6e13c53bc1dc3f8fac1b05801f01e8025d944133e33a0fcb718043f2dca014e000b97120402e5c8810650fcb8780403f2e08100feb860418003f2e8810fcba880403fae9813660fea87804900db5330460fcb648046817947f002d4c98151572b521a05ca54428142a47840000b96400450118cff5c654c2812b10a8710804037e3681354ea1a91a34f43bc3f0434173b64d53b042a02903fa1ca010fe8748042a190a0187b932a048a190a546c1321950b041d08420100b98b42b1a416e5b51ea0fcb328042a1c82010a8721804995cad8c68172b310a058c6542c10082af2ec00ba870043b002bd0fcb988043d8dac5c1294380035950c144f2f40fcb7480402e5d001573328571000007f04cc43f92cc5c8ff4ac03d0bbc02e1d0814aa47a16f843950b0429d0c201 0x162913d4300b30620bd5ec4b022f5e44ec76e7b54e81380254c58156c4e2570076310804326e06f2423384ef062063064065068160067018944e5080c12238613f33b0644ee062018902e179d2ac8a96fc4e139d0d9442813fe48a2c02e58d812e6964b63b04cdc3f801d08081729430a050994428126c00964220432e50a0101985f26f5e04f65fb12f3f62832e5d2010ae5bd4a12205b54215212002e58c412bd32f0f60f70ca8728042c43904c89c14ed75af33ca7cb94a05ca4c4281264431650b05ca50c68100ee18e57cc49cfb832e5ca01589995f5823a6c4388f8c903bc3c02f9ca58c681534b63d51b04000b964304398b0e834bc84a01a003b26333a95ed12166300d875104035d4cc13c8fda9001d4c981075210805381a81f5743cfc01cc02e1904107c5ab46f1ee5a30cb9328059f12e8032e59010cb9648069f2e5a8153734e964d53b043fb29e01b6ed53a043ec32a19201a8ed96a052f91e91017d8df8e8d89003654cc12316760a87328056856959cc3b6d92015bb0ef3e206500b984204025d94c10624be47a4661713ae1fd32f5888432d90a010cb6408049066067070443c5209e1c2c0d180842951b0509d8c681065db6310904194064984b932a04a329510a0484f3015d19996bc38ced8025909410a6649510a04025d88014ef201d8842010a4210804292d8b546c1))) (cond (Nat.blt j 10) (cond (Nat.blt j 8) 0x123f0fe5e65b456e17200d531704fa1d4eb304bc8803e60ad90681964d31b0474c291ca5042810a43e901ad978d9f86c91e42952953c54b4398198fe0906521080429c8420157337800a7624043c5156e1d6f95990994c6811740f13740a87408043cdd24842811b23be0f3a4cb92a0406ae5bb6761aa471341f53a42f8f32e5bb56c15b85a652c27d3b5410994c28143f4c842412fb2f93f5749621a0458dc6548281007410205c65082815aa416530a04bb8025904010cb941804043066b17f4660cb9718043d028c29429829c32d906010a82068c2a805f32bc57d5210095317048594c281065321804024c85410a7621804d9406621766baa86ed5b056904c2593546c14a90a200ffcfed091a943fad92010a463e1724650e80770f26214e52645f90e717a00feba40449118803fae1016b20710f700fecb2043fae620107007e2ae6f36235ff5e507f07d4885a524f57f1cdb0bf8dca1ed90a812a52a100db635041e0014c84c1f532109041c81cc28169c1d01d45c01dc1e14d49982a0036e4c4100fc19e81e18d05a1aa81a41a8aa1bb41e57f400c8404157e00753160470076316043957d12e08dd7b14e1d42c060616f04bda1250076210042c1d16a1ec52f27e06f5731ae541b658b546c10096420049e82d0d9001d0848100a817c4c85442c1217510a04d884a003ee66f06d27d5b4 (cond (Nat.blt j 9) 0x101c9dbbc68dac95d8bd5aa86d888d3a84ddd9c29823633691be67a0af07b13012c22912e01bb88893a43f55f41c9794fa8591ae4689ac55d4bd1aa46d5585dc56ed4dcc8819979d8d58dd0d90f11b041eb1ec1e21ba2682aa26c631b64d51b045729641a04356d010cc5851941c01c453f356c0cb96280449e58b4c6c112812b2230ca8628040241b88fc7843fa9d201a74b52b0404a46e41786a756b2ea1f84bf53717f0aa0ab241ec75f957d2fa2f807f0a0e932109056f0f94dac01d884810a01e03ee421530b041d9086013e0b64d32b05b8c8d43f04803f87e406be1f23321ad6a327ad532109046c4fd406bc1f073252b2743325ed573217530a04fcc6e4047f47a6ba1ee4e116500b9822057805d01fc1ec552827132d5ea5a45700065300060a54c6813ef506d459085d8c281011d41dc4f9ad47a52f07c41e45f12e81e92c14a1cac5c01ec1f02f03901b1118014840c10d0a1c65442810a81a456c2e743706f5ac33b000254850142132d620011d5ac07912dc4e83a548d4fd5cdb8002dd94c17274d69883f7149ac1bf2dbb56c11a30ef1a43ac1e80b10ed0a74208069f2d9281015d803b54d410653108057c006a81bc537315fd3ec5d1d25442814351a43c3fa1c20106e3a42621a057134046a6a51b94a0702d12b04c13e17a8fdc800a8724046846882b45e01d4025c84411bd 0x187ed94a041a80219430a0468018807b67b87aa5371b63e673723a0a07a47a627b1ba6796355b356f33e27457d360767735a54b53b0432ea12010edba88043faea201dba9509076ea54641dba9529054daea7b56c100d543504db76e9d9641ba9d54b076ea59641ba9d53b05c8032e9ca010cba74805bc9b8a192a4ec100a972204eb41948d0f1e123a06a74a932a04321c86012eb2e93a3a6b932a044641fc78db421950b045ec6f992075b426eb650a8101e84b945fcebdc808d078421d0860187cba4a047a151771ba649532a048690c281baed96a0448432e88601365bad932a0407796b237f1773a77ea1a94421c842012262ae499476e9886417e272a631a0509109832e8ca012301bb221ea592810b9642805b9821d0820100a7433044b8766e22e8f546c142a310a0401be22072a431a0402990801ba4d53b0432e90a0101da459cdddee85e51fdaa9bb03acfd4cba6d53b045cc92ac3699354ec124ec7eda6a04a1fa0fec74805d3218a8100036e994100dba67049d432e992012a40751ee1ef0fec8780529e1ea4ca813f6c8eda6a076e9442411ef1f00c864280590a946c101ce5bcc7d85f089c69d3e93e1ad88bc2e15e82dcbe46e9ab9a0c4dc798d9cdb5bdc9a59f802e590811331e422c12f131012d92c46e05f191ac0b70b839af035602a72a9fd53219056ed0a1a06d17d)) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x106bfa32109050ecaae1254ca81016f56f1991f88ef4e6f64a56e41f87646307b87280064303040190c4c16783f1381f93ac02a609417f80a30854208041b14947f8863c37d3f7228152a41ec2990dc0368c4c1721972a31b064868c2c10e5001a990a8c2c10e36fd729531a050bc0060e16c662950a816387b63b100ed63505ba51e0026148c16b61ea7366fa6227aa66c3e57ac0098543040365944106184eaee7b69a8100da651069534c6c134ee8215042010875418050417630a04025d5041602e5d06011005a427862b7e2154891489c02ad4974a32b0541ea4ae7b69e81016856989d57d1df18a1e981912c432e612016ccc0cb0d9803a98cc15fc63c00da6430418988403698d4100ed63706e1f596c100da65304ec0eca62990a816a06e4b8eda7a05ac662994a8177446100da323066128cac11d3cd5098c6c198a754a048fe9d74cac1521630b0421d48601017d8215086010875428050858c2c1da75439042148420198a752a0549d8c6810159d5b0316c00edb82056acbc96dccb0ae9d84af035e318da8a251d807eb5651e950ae4aed6e1d8001950dc10618402594c4100d65330403594c414b943b43d6fa36500d6435049d032e486010cb982804dd11b9cec03698cc1363321fa65439069950c641a654309046846a4af1d254ca8118f9c5f80255080194d532a0699508241 0x166612312a12e12f13100a974004807e0f8244fcfe88aee9b4c6c100a6210044eaeb550a811ad1ae1341362fc0018b2062918c403654dc118e84dfcdd0acdaf99999d90e49e83f43fb6ea54e411211254be77b7357211e1060bdca54c2810775a17620c87208044dcfd088d3b82a588601018983a48b4be9a9c186e061919e54f818210e30648c2988adf6a300d654504eb403590cc1062d89cd63c76eba96543905837a0954218055b818b60776b776b727654a30b041ac4c086550281421a30b043853b405fd6a50608c183c0628003a614417fe7fa67843142f00e875405ac403690d4100ed43505ca5dc4ed9ccc9a65d32b04291e801d948601524061215430a0418449806697f167d7fb060d1098fe0280e0aa36a5d50e41975a64b051a3a990c64172c0543108052e9de4025d48c1652d31b04284066c37706284b8d989fa82b018ec6767f8060dc18f0a965429059534cac1654da3b0418a076900eda35050fc180025d4cc1361087532804fe405e8061b8af18edf8c2ad3e0036595813e76a43fd7e40c03658c414bc4ba0aa5380a83ec3aa2fa0ab0ac0ad22d23536853c0b346822b0af4be0b10b20fb01795790ae58e1f80f95a88fed80a266c7ea0a84f50666ec590c5cc00194c4c16fd2001950941070119528cac106e3f23e8008754605991e00ad18cdeec1f418bd6677e5) (cond (Nat.blt j 13) 0x558c187a00a765305bf419663f7063a97a819a90b9732804196e567061062c83fae1e010edb878046903fae9e0168e6b7cbaed9b050a5ae192a54e8172d3f80ba874804183e0ba642804fd57918ea54681061a1af053bf821950b04ef4abc32e086014f3b8d932a040428631a04ee032e10a01b8d964a040062885ec32ea1e0100a8742076ea19641ba8e53b06ebb662815b6060f4eb802a190816fc63d62f1be2b21b6831950b0443b03ae42a831a06eb6592811b100eb09f88698c2814e217e17f0018a652b1875a367e67c1b0206e032e192011b0b8eda6a0406bd06498eddced6a819690b8732805bf148418383da9081661402ea1cc187a953a04032ea101677002ea1ca0100a872204f9c590066b6f54fa19eac182962c1f17675fe6bf4ac0618548100edba7805100ba87104ec4bec183b2f14fc33d0018bb6684676bc061810edca0ea4ee4edcbad9e018206f24f7060b19f1ac818fb3ac4a9060f93f4182e7647a80a95328056e99bc2e1c860100b87220432e1ca0100cba86043b6dca01a8cb72a059cf2fb6628100a872005ff42e190a016be1365ff5f11621321e4b7d964a043b6e92010cb74280692e1ca812e22ec018cc18ac63932f23a1a2062a03b896e36ad43842c00985330418304797a473e72a1ea6f80853108056a8de11b1ee4ea0e98decae9b959bcdd19f402ea50c1 0x4a809fc00818f901dc158cfc5f90192001bdb86539076e19524138ac0bd818fd7bf00d3215040350c4c1932d31b059fdefae1b552c15be0864318058dd8e5b8d4ed985b841878061c027b65bb63d6b72bc2f042f00dc09ae59354ac13252743a927301bc9bdc032e61010b366366b0601b40660675a50095437056a19a002594d81063e018f4535067b8be4025950c1063a418254645a846207f066993b86ed5b04196710557757942000cb96604da0dd4da8b060adf9de4240a84260694252f72400658dbc01801841927060c1fb1ee1de9d913bd2f538d89d5fc18e85317b00679818f4063c018b4063990c5495f5a5461062e019ac43f490d019a3373060c9ce9c91c80ea818a80a9ed5320907f94c824156d07c066c1ac5a8c32dc82016803b6e8810b10a300eba8604756e5e82ab0633ff2f110307743300b8636042ace5354124406e969bed306257c063062ed4d080cd8803a91e70ab3a86fa361061b8ed96a06e3650a8177801b959e9aa15e961801d084c10087424055d818b542ba7b964a04036e19413f43ef36501b815bc18e4063dd7dc19b63c197c832950b055d018bf408b86d53b041a90994fc29d08601a4b832a05d2e0ca8136d0edb74804fb8b82df64ca8152407a0159c18b8061e018764696ea3e60cb8748055a97c018a93ec2673eb0ca7208069ee4ca8101ad01976)))) (cond (Nat.blt j 21) (cond (Nat.blt j 17) (cond (Nat.blt j 15) 0x17755589019397a97bf4b9065d4197962a0e606a00fecb40419303418b0061b0183a5637352d2a0be84bc32dc8601068d5b983acde3f54c8241378fd52109042d3ae7d4ec10fc00ba933044c0acd6e82dc2d9d2e4ca810b24b6125276083b92e5dd92e004e8ba8d52b049cc02a0848101d95da81a1ed019fd4ae5f9068f83e41930065b81a3c3fb47f3fc7216a30b4201d54fddf048c3e01f292e18a8112e23d0f40be0ea4e426201da0199d8d7f4032191010c842180419225f5065982dc03ae61010eb9848043ae1d2010eb8648046817d42941a3c2e147701ce819e273c7dd841812c42c96067fcf8018b1061a418357eb7e55b85b47e706c0ab0fe00cb87205768a8f6e190e41452b928c19f27ed7a970cd818b967e3cc9cc8431d082012ed473334db3210905be8b0c86218069f219281b86d32b04ed018b2caed98a04ed61aa4ca81a86b32b072a7b4ec122312800c764405db2a56810321bb56c10d5d57ccbec03c9e19d323ae5a817ec01281ec5e954e9fed8d8192f064af68c842417f0463675a65421904072c725727066b4cb9088cb43d01f41f11f1d5c1d83a432e1c2010cb8718054067a0ea403654d41061e418317fd7ad5b45a05780c90087651051ddea98bc192c1ae0628001460b30cb862805f9018324753f5065431805ecdf9cae0194c820166b062a0187e6bd6616653b5 (cond (Nat.blt j 16) 0x10792048d9b019ab66e165668066f42b81992064d535284fd45c9aa5ad4ec10053205044a019e97f52fa541a6a0fadb863190419220653ec0a55a5005310104bf01ec19354e842f0ca9648054b72a7b56c142f4fd002c1eb5ec829c1c8c52129bfdf2d07fa7fc063d01a654f6067a59841aa6121069b819b66670bd5a77e4173063c818ae0e4065c02e190601174060c5d998c9d90019084414e34713703e6767a7b862a044d45984dc5cbeba8a043ae90a0100ba833044cc00a96604faebe62c14f44f501e905984dc2d007a36fb1611650b300295e813dd3e1ff56c8182123f0668c99c02e19501069fbae3e9ac16f80eb872804077c77e063632069dd3cd8d0fd41e103c23f64b8062d5a6bc061fc3b42b807a20a00f3066d1f80b941a35071067e41898c419a2066981dc51390c19607b40ec13f63506991bbdbd4197444ea18a41cc38418be3fb4b60fac8ed96a043e97b03ec07a062f0f1066cb7218c24114c94187113a6f201df83bc19b07bc2e1068c41b5389ed9fa1e62d065909c854f97e41200cba71804193d00a97120721b54ec14a5001e1de83ac19ac7b82bd068b41a419f14be698a41a6e129065f98bc1bc74e5104b03e84dc4ada9dbb7faea56412323ae9a812b201ddc1a2a4bb626065dc3a0032ea54177e0e9062d84bc4913812a8df01a38064d17843b9ea03c03bc0073 0x40321d08176053c3a653b2fe36b0049018266b5067b1aec18d2061a03ec19a60648818fe0095314051f57b0014c40c147e36743a5790f54a0067815baea18c6412f32f000481adc3dd4d4da423645e71763650aa0ab0048018210ff6b65343685324f14f34f235ac019e716f062bc01950c01062f01a6700ba973043d0c2860619418632ec60bcf6e990e4161358be729bb56c1062f41923065a49999254c28132621a640a04dd8c887a807fa7f55c183c4e037d06ab41a614ee6ad4ed08fb1785490cf43a406a8067f43b803fb2d810a55e93780a7fd5310905da8df0ebd2fc0069d43d03ac00001bc1163feba6590549eea590e41062b500a04f6a64b53b04700ca964044060dc24ff46f475121016855f53c803fb290101fb83b1484029908810610ca6428051952f402590cc121ef8ae12bc032ea001067d0af8c857ce1e990a810feca88043ae9ca012fcdca9509072bb65a812ef4a1061dcb90ba8b94bb00068dc389f902e41c44d419f60a4673679067a019aa794cd4a01a77467060884c8188c9dd06581c73973135312e170069effae196411232c197f0b20620f566a4f10b4062edde11a8e8c3ae10a01b84d53b0419b1066b4743a4f4061465a7b642a041872663177ba8d94b04400cba64044f802e98cc16ea002e9f91f984c04c80c8d964a04ba1295f984e84b407b90b7)) (cond (Nat.blt j 19) (cond (Nat.blt j 18) 0x13aa1382418ad0c032a18c1193ede94016413a063ac18ef62c3a8136065b419b50a20629c18f3104a8ee50ed6e93ed2fe93218a814bc4f60a7642805094016016106c8018f0064d84fc19bc77f065a8fd419e6063b019b2063064901fc18a47fb7ab4f343b3bd4ba3be4bc7a35b74be004feea190e413a742257543612412512a00183f06b32c523231668004f44f01b01ae306a074063e81ec4cc19c3adbb41a62068f81a2465d3ba3624ec28187a62562300fec8404197d62e630063c43b12d9af03bc44bb00ca87005593b29d964153d06d00183a13812f1a806700edba6050f81969064dc1d8187f061f4c98c941c8cb4de4dcee9b54ac1330331566067a0d841d15b1886542c143d00a621205a84cf4cf80134133060d418f14143b133911b9019fb068e41b2906106ba04a8de0321cca011251235e37e516608187a63d3210bc3280bd32d36e761765331463004c41a37165561128065bc1a334380659418ef0700e04eb4b16b64b84e00e4474439004c5b841a32437068d819ae3ae3419f478187a06f127069ec19ee7e50a8468097f4557c001831060b04bc19ed6e0067ddb981b818734f73b41260be061dea1ad4ec14ac5a50624aa4a80f662360e9819604ae5e3b64d52b040060b9a06b2fb5f94f22fd00a8633044c76ed5b071fae9a8113d365010bc193c0fec72804d980321c881 0x4b6b74cddcde072e672d060a43254ca01009532404ddf27b596810dcb13ce1f2e52813763e2378013e4de4eecdb9e81df9be0bb80062acdb9f8c196006ba588419f4066c019a02ab2f52ea7b73ba2aa2ac2ad36d779006b4d9c1ba72e2087540804025d4c412a8724067c401aa06298c881aa42fa5fd36406e90192e06ab01ab0065c01ae55fe6b72bf2e733ba97531904232a7fc18400eb0ee8cc9094c4281640066b325bb4ec132f067fcea4cb4c800068f019aa32e3a82ff74c962a045e019b353600763b87c965a043fa1d601001876061f0187b33f557c80259514106cbc1922069883fb262012cbb41a7721aa97c43c9eda6a04ee81a340763bb6f3077078170005ec18775ee069d418ff2eb19aa17bd8f139d2fccfccd41b7506a841ab60c5c4adfb68c82416f37ef33f3794ab00025508817e14ba26e972a30b052d819bd6f200321d520111fc032150a01005cde81ea018f7068dc1a75241963064dda901a71069bc1925276063adac80321d50130321d4a0128ebf6990c64127cda6310904c94321486017797b5163da642190415084201005ac2a8588192906bf065b16365bc5be063bc02595041265068b818e0062f01a68c7eb96a058c818e10fec758040321d4810059819240a507409bdcb068b96940073063d42904f01b25066dc196f064ec18f16ba063b45910f98b819e1) (cond (Nat.blt j 20) 0x110006c941b291f8fea32090725ba8ec1061c15b90b40063dc1b221f71af0a4066e019ae48325d46010c975280545d0c2813b30c951080432548601062801a7f077cbaed3b04186b7f53ae1ef0018f01f9063d98fd9a81ecee4182637766c3b306fcc197d06af41afb06bfc1b291f007d06bcc185c43766d3ba7263a032e4959419a71c18743a45f6e9d4e416a367b3727ae9e8100ea635041a3e067e8d90afea321904dfc1a6f37e3a15be097521804e840063a818ef1f363966472006bb4d8c182006c8c7a81dcd8032550a01060ff6e950e41c9eba5a040325d501c9ea65a0403fae941c9eda7a07fa990e41fea631907fa98c24136e378007a018e433863b06b898f1bd4c94e881be22fd0c1c4de4025d098133f0018bd0638c19ac06ef8025cc9016c19ef3a57f23a636606707b63806806dd8196906b9c1aeb06c801a41860787068fcccf25fb4ec166b0c97548043fb21201065c1498cf6a5d08641060d06d9d5745aa067c613258a8100d9de80ce948c01be062ec1ab837e7eb63137806ee0196206b8019a406ed8193e6e167f3a13a206db48bd4894a8025d50c14112ef73600c8753071fb59681060c0a3a035cd93f71fae52813a017f3a20018b01b9062d81ab36cde5f981bd8b1c06da8dcc1bb3064f41abb7403b25d410b23f707100ec875040325c88100c9742040325d48107a 0x1430066a58dd9f19ed69dfc1ca58c2816b706cd16f169d3c9fac1aaa5aa57a5a906b895ad68c006ed0196123f17e445b419a3626068fc1aa35e406f983d48d87b81aa1068f419eb734065c5fc12ad8ad1c0f5fb06c9d067e2af4a316e12911f816fce1f30669d0b802ea1081434438439061c43a1d0a01461065e58811a00064e41bb1064f88385a85ec19e87ed06c919ec1b620f25e1065b82e5906016272321ea730065fd88d38019eb068bc1a6306aa53bc18b0095310804e954a81ab4164466087410805fe019a1219530a0402ea48c142674a921a050b10c4006ea819371c58c5d019e17e606bf59d16e819675f10eb4664a122c1e472a065e57f0196d065bc19e5069e50ca12e5ca8142e42a2fb423a4b972a04197b5f45e75b34f7068ec006e9c19340e8105816dc1964a9b964a0402a5900116f066f1f841af866f47447c2271bf46c5b03ff065e000e52261be6756a06a20b206f803730cb9ed6b0419a80038d9cd9f9a802c01bbe2240c1b275418fceb9fa6b055e0fb8195cbc006488192822b67167c0ad3eb060e0186067e3e5070943842b819af06d981b3b2221ba0af067bdcf9cf01b2906c9c19e5066f4cb819a376a6ae6b23601300f10fec85805bc42a61725928185c974a0403b2e8c10b8da6430905a3320b81c1bb557210182f975a32b04ecccb10c4db15cbfa8c4241))) (cond (Nat.blt j 24) (cond (Nat.blt j 22) 0x11370635fa068c58984941841b3906bb4a081832063d81ba3522001bf3070841bf5065dc4d81897e44901c86b98941801b3800b963504c70036d4dc1275706f419e2068b81c33241af006aa01a7457627d5770c96218041af906bcc1860062f029d882010c76208041af5172c95ed3b052e5e869db256c14be1755f5269062e9bc04ed7dc0070fdacd3d14815c0182906ba8006fa81a46941c2c12d009864305aa418bb495cc3aa1ca0100196b065d8197106fa419868819bc449ad7e44a965ed481bb51b3066e18ed7e01a24069801be15230f853506aa018ad62706a901c664cf501b2c0c96428041a79314df6d908641069f0182306ce96a97f29dbb56c106bdc5f41afb6670ea74280610a4c6c1eb6fd5b061f259281a7c964a052c57a323ad92816e206ce432a10a01a84b53b04006ef4193f0ec685d97b43203f8a5e1068d14a41a7c062857ec1a78070e869c19ac67f5fc062a693258a815fe5ff6be003f085bf605d01a32527069e8187f5f9069d81c380c197e5aa1a5066a819f6069b93e4252a67d5fa0629d4ad7f54b1af418ef5fe52d017173067d424f806acc197d1d6c43ec18aa5a66a067f5a74b7063b14d54900064ec1bb9065989908ed61725e90fa196f7fae5964106e90197b5af5a71a20669c1aa70e77ec673070cc1b6706bfc1afb062c818b60eb9328050eb25bb56c1 (cond (Nat.blt j 23) 0x43b1d5201001be9da6fd3b07f698c2415b04724770f23e1b75d32b04193f0cb75480402e27479ff6990e410cba65804500afc19bc68b19cc91e76e994e41732fda6549041bbbecbfdab041a347a316b0019b82bb59cb91d51d81b7506ff01cb5064c070ecb988041bf5071a5898fbaa5c842413ee4b8068c5f981bb747bdb6543907b2fe9ac187cb65a0402b572846f072bc1a61068ac19a647006ebc1c6406dbcfa5dc8fa9ca5f8802b43dbe81c69101865061ac1b7c7210c19b81c19be6f37200ecb878041b730679c0066d1285be09083212ac186306ed019ea23f77b5fe3347bd4a36e866f4f84b10019b36f74a0068f4e948f9ef0ccc0066c8b6f647f06494db08a819bafdba9590419f30ecba8807b3f6e281066c43b21ca01775001aa152c060f01bad0019a5066b01bff2aa62f4796f04a206d9802ea1481070f802a194410678002ea59c1066e41a65060c01af3066cd7ad9a50e4ca5ec92dcded2ac183846c06ea54a0006fec19a81e5065ec4f01e06d18ac1a36066f81a17a818c247566c1bf16a47e7b14b61e16681f51f6069e81aae46b56a4aa001881dc6cc19bd0675795e913b5fe1e4067a41a3506ba419ed48f668141a7906bcdfc1fa95f95bd5f7e4c8424156f0619c19635706b20ca8718042a1d06015716f90638c186b5fe2e85e900197806fd8e0731af067a5e 0x13793ec321b86da3b0400a00ec87480419792fe06284017d0e8754805f840068902881cd39c193c06e06aac1c2d071891fc1a7f069ec183800b8752041ab84297e97bf07a0e875280441217ec1c1a80068841fc19fb07006b0688ddddde01a01c22401a41a7c00ec98405fa83b21d60100c8419fe07c06d665072c1384192e7744bb073ec1a01aa50709c1c3c060b818240604364a2060f90ac5e52c85e91f25d298ac1fda3209054b019018000688019fb0794ed06b76f771070e41aa2070801a81952f8192ba98210904b06c9c18762f2064a019260085216045072ad9819a11dc1913ec3a1c8601067b83b2146010818277fd6418374241734ab0019f60654b9064b9b7b206aac5b0182a00be01a7c06fe86061c4bb4192376b7b90c0299514176b643c86a8ff802f6067cc1c5edc1c2d101873069e81bf80621461d9b41cb12bc4b60648c1bbc7487694b0073c01bba067d4182347d550ac183547b06a901bf206ae90ecfda9a05a0ec975805ee484a14a61213f0065bd2456fc928b30d00bcc19f0067bc1b81a7706fd5f0cb98380402a60d41a9321090599c1cab2b64b0063f41bb65ffb2dda417624a9073a41bb33ba13d0c8532805407095ebd2bd07fb47542342212034182d47306fa81ab22137b3dba6309051e91fc3e8fa419682ca5b800fd63507b2ff4ec1ec7fd6b05d72cca81)) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x41b3562a06df4ef0c88eaddf9bbdde4be8c48d38036849ee42e018ff7b5063e41c30073f5eb82ec1a727a77b40b6070a01a7c001a693670698838917b80b7063e01c6d063f81ab3073f1eb54dbfb2e164114fd0fa018710b813b3f662810b9fec8659041ce106aa01c222bf3a92f5001a650be36353235ed1ea7fb2ea6413e4061b54d01a660b2063cc1c2600c7653041c6706406cb58881ce8dba5219041c68201b7a19ae418290b55e1d294ac177677427957c2f0ec6fd5b0470ec642805932d4e81001cb0068f4cec57ac52a0ab063b01c235315363bd781d2f6ee6e07a153306fdc1af906dac18e456b74a962a041b2e0fe060cc0068ec1cae0b40dea81a71068f5a95af94a1dfd4c41bf50a9063a9c0aa066b81b3f063895942b99c5290183e265ecbfd5b040068e4cdc1a340b269499ea81afd06aec28d3c5ba81bfd07e4f74b5074c41a419642c1c6e7f828186407646c061d81ae5070cc788307c7fedba63190558c5064f5bfd3a93813b061c8002c01a320a14f5065881ab906fec1f019d2cc1afb6e87a8fda631907f6988641984a62b0419396fb4e64bc4e809754280432dd4a01db7543904032e7a14e80712c032d068a81a280a87a006aa4aa81e4ce81d01af30749539c1c72072f01cba37e671341c0a1c1c2b06bc50a13bc1cbe7ae077071b81d850781b30c2855d1fc01beb 0x12e9072810a01cba06af1c9018bda76cb5b041983b729e01306073f41c78734071c8feccf8182d064fd0a43b2192010eca648043b29d20172c127ca6d53b041bf206eb819e57e77e96ba76b06484041106ab173b1704b1506accf06e9c1968065881c79421072dc1c2f06c43f00ba86704b846072c9c32927a0eda878041ab36fb190cea1b54ec16f41dd941a27067f7b3f6ea81064d81bed06ea7f6e196417253ff7e17e36b4765063ec03c49897be2e2dca865907fb2996410eca878040101b6b00744182300906a81c00907290024e06bac0201aba00706bac0181aec00506cbc0101cf3723003074c800ddb4010aa40141a7700ba9810400c1a7500ba986040069c41a78069dcdd83c55941e4181f9def01d2b06d883981cfd072a0d6370649c192d5c1c7c3c1a7a4403fb2d4150d3d08cad4fdcb2403b6e181061fc1cb7060ec3b6192015650e50e46ec0edc87804037219c1181ab50e50684dea1e99bdc43227a1c64d53b07b3f6da814c0069c03a4db94f587bf7b41cd3f0061e55801a72072808101cb16e707106ce98bc1cf53c036e98c1060d02fc206ac4384190f7a47a2071d42f42f81ba7063f81c313505914800699c1a6e0e736c06f071d167bd0bc7b2071f8518036a59c1072b82f01ba5069bdb914e8a3ed061d94f4192218fe41d2000b865107fb2d9641063e81c2d241c6f) (cond (Nat.blt j 27) 0x42b8d076d41db3071941bfd06df48071bdaa018f8068c81c790a2181a34145a01a3c3ef107dc86439041a350ec8628059bc1aac66e7a4001ec1d05ac1b91d10064069001d7006ba85a81cc1c41e81d4fbcd3ee241daf071ac2a81b79076c44063d02068c01bf9071845c9ba058c2b01b332b13693eb0cecc007416943a0e506cc85880075b81cc1aee06f1681c1daffecb5390418f107b06dd81bf6070f85bca6e57ff6b00608cec9b902a188601097061804fc19323b46b6001b059486e386cb32a0721b4cac10fe6b3005881981941b41a8506badaec1978068f0d89fcc1caf72d47e17306cac5dc183e0fea728043b29ca01eafdb8a05cf81af400f8c1901b819c4f81841bb9065d0197a073a41c6110dd01d60074f82b01fcf86cb53a041ca4466a86cb5b05568006606aec1acf804ec1ae106ed81971073981c3e07b065dd1b912f1072a10c01ae427fb2d4241fecb51907fb2d4a41077801dbe0884cd14061b06adc1804dc1abe3bc681a01dc197346a2fc069065b41ca406b81c801d1cd81cfd06595fb01a2b068bd9b83b61ca017b1072be1d354ec10183b906aec1aba5c4d01baf065a81ca1072ec1970725074801c7b737071d4ff81830065890b1cc818a27337f97ee0681d8c9fc0d85b85dc85064a04b405c1ab30633b8781ab906ae84cd606eb81969072f81c36073065bd1989 0x1003092067fc0112071b40101b82929fb2da810020fc06c22600231bb400c1cc9eafdc8a040083e01bb20022c5a000c1f003b2e10100206d8c01dc062d00183a83aa1d2010040e84ed004601a6e003441a18b40081a01aa2001981ac3a9706906806406da1f0600720e4065466060f019fb074e818b006de86d003b2e0817ff0f20f300da86704a061dc5067a5a8403b2d901a8ecb6a0471260619babf71a810f200195e0626880e40be0600640674604c6061cc1836067d41d344a1060cc1835061b1cf43aa1c2010ea871804186206c941afb072b8da8dbfa9bf56c10ea64280406550600bf0676dd782482e41981831067c01d2f062941b6f1a947c661061c018721b17f4066f00142e418370060b8060d401c2dc02e5d0810080620ecb728040181803b2dc601004783b2dd201004481ae30040b506d940102d11f80142adebc01c1cf2006073cc0141d2c005078840142981e801d09c19be006066dc0181a3e00d06c98bb80382981b3500d06ca00301bad00b06fa80281bfd009071800201da20080770ecba78040181d43b2e9a0100407300ecba2040081af313d001d780731700754c3776681a6a73b4acecaf98b050001aee16e07507906bd01b4fccfd113f2)))))

theorem ok : empty (outer blk 28 700 29 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_case4Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H4]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 28 700 29 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v566 : CC8.value h 566 = h 2 3 6 := CC8.value_turn h 2 3 6
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1435 : CC8.value h 1435 = h 5 9 11 := CC8.value_turn h 5 9 11
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2493 : CC8.value h 2493 = h 9 11 13 := CC8.value_turn h 9 11 13
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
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
        exists_eq_left, v3021, v3038]
      cases h 11 12 13 <;> cases h 11 13 14 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021]
      cases h 11 12 13 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 2 3 4 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v566, v3567]
      cases h 2 3 6 <;> cases h 13 14 15 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v566]
      cases h 2 3 6 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1435, v292]
      cases h 5 9 11 <;> cases h 1 2 4 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1435]
      cases h 5 9 11 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2493]
      cases h 9 11 13 <;> decide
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


theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 :=
  OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.main OMACombCase1.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_case1Proof OMACombCase2.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_case2Proof OMACombCase3.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_case3Proof OMACombCase4.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_case4Proof
