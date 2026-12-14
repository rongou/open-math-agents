import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-! Split the case by a decision list of fixed values: part i assumes that the first i - 1 listed
conditions fail and the i-th holds; the last part assumes that all of them fail. -/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1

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
  ¬ (h 2 3 4 = true) →
  ¬ (h 11 13 14 = true ∧ h 0 1 2 = true) →
  ¬ (h 11 13 14 = true) →
  ¬ (h 12 13 14 = true) →
  h 9 12 13 = true ∧ h 4 6 11 = true →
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
  ¬ (h 2 3 4 = true) →
  ¬ (h 11 13 14 = true ∧ h 0 1 2 = true) →
  ¬ (h 11 13 14 = true) →
  ¬ (h 12 13 14 = true) →
  ¬ (h 9 12 13 = true ∧ h 4 6 11 = true) →
  h 9 12 13 = true →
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
  ¬ (h 2 3 4 = true) →
  ¬ (h 11 13 14 = true ∧ h 0 1 2 = true) →
  ¬ (h 11 13 14 = true) →
  ¬ (h 12 13 14 = true) →
  ¬ (h 9 12 13 = true ∧ h 4 6 11 = true) →
  ¬ (h 9 12 13 = true) →
  h 5 9 11 = true →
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
  ¬ (h 2 3 4 = true) →
  ¬ (h 11 13 14 = true ∧ h 0 1 2 = true) →
  ¬ (h 11 13 14 = true) →
  ¬ (h 12 13 14 = true) →
  ¬ (h 9 12 13 = true ∧ h 4 6 11 = true) →
  ¬ (h 9 12 13 = true) →
  ¬ (h 5 9 11 = true) →
  cupCap6 h

theorem main :
    H1 → H2 → H3 → H4 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1.H4 := by
  intro p1 p2 p3 p4 g
  dsimp only
  intro hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7
  by_cases c0 : g 9 12 13 = true ∧ g 4 6 11 = true
  · exact p1 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 c0
  by_cases c1 : g 9 12 13 = true
  · exact p2 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 c0 c1
  by_cases c2 : g 5 9 11 = true
  · exact p3 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 c0 c1 c2
  exact p4 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 c0 c1 c2

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1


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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,false),(3038,false)],[(3021,false)],[(564,false)],[(3038,false),(18,false)],[(3038,false)],[(3294,false)],[(2509,true)],[(1131,true)]]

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
  (cond (Nat.blt j 20) (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x400670cb95380400fd0dc94380400630cb94380401210cb64380400f70dc98280407432e60a01003cc37254a010190cb95280400f70cb64280400ed0dc93280400eb0dc98180400e90dc95180400ef0b643180400e50dc98080400a300fedc50401403fb2d410018003f72d4101e00000cf0403b72c410021000b9680372e541002dc0372e401002d40372a54101400dcb850400b100dc9840400af00dc9820400ad00dc9760400ab00dc9740400ac00c98730400aa00c98710400a800a98750400a600a9873040000009f040372d94101900b98610405c02a6194101700d9761040540325d8c101300c97610404402e5d8c100f00b9761040640361d8c101700c8763040540321d84101300b87610404402a1d84100f06900987650403419c0261d8c100000037c100edc530407c0372550101d00dc95204010021d954100000003c10087653040640261d14101c00ba6460406802e990c101800ba6410405802e590c101400b86410404802dd90c101000b76410403802d9514100c00b654004000000ef0403724d0100000007c100987350401002d90c810000003fc100b64240406802d0c9410180084325040580210c8c101400843210404801d0c9410100074321040380190c94100c0064323040280190c8410080054325040180150c8c1004005432104000000af04010c84c1 0x1009cbf990ca41009c37190ca41009bbe990ca41009b3a990ca41009aaa590ca41009a07826190ca41009987b21d90ca4100993ad50ca410098ae950ca4100982e550ca41008faa550ca41008f2dd50ca41008ebd950ca41008e39950ca41008db5950ca41008d29950ca41008ca5950ca41005b86b7fb72c641005b06afb72e8641005a86a7b72d8641006c07ab261d8641006b87a2a61d86410059068fb72d4641006a879261d94641005805ffb72c8641005f7b718864100483b6d88641005d2a6188641006806ea61d88641007e3f90c8641007dbd90c8641007d3990c8641007ca990c8641007c1950c8641004b05affb72c241004a85a7b72e8241004a059fb72d8241005b86a3261d8241005b069aa61d824100488587b72d4241005a068a61d94241003f84f7b72c8241006fa610c8241006f3990c8241006e9950c8241003d84d7b72c4241004cfb7184241006d3d0c84241006c990c84241005b43f726201005ac3f725e01005a43f725a010059c37261601002b432e616010058c3725d601002a432e5d601004fc37259601004f4372612010028c32e61201004e43725d201001f836e5d201001f432e5d201004ec3fad9201004c437259201001dc32e59201004b437255201001cc32e55201004a437260e01001bc32e60e01004943725ce01001ac32e5ce010048437254e01) (cond (Nat.blt j 3) 0x100ae8be7fb72da4100bdffb729a41009ebfb6e9a4100ad0bcfb72e9a4100ac8bc7b72e1a4100bbffb71da4100ab8bb7b72dda4100bafb729da4100b9bfae5da4100bc3fb21da4100bb8b97b721da4100bb3fae1da4100ba899bb6e1da4100ba3b6a1da4100b9bb2a1da4100b93aea1da4100b88bf3b661da4100b80bebb261da4100af8be36a61da4100af0bdb2a61da4100ae8bd2ea61da41009c0abffb72d64100ab7fb72964100aaffb719641009a8aa7b72d9641008b3b6dd964100a8bb65d964100a83b25d9641009fbae5d9641009f2ea5d964100a9bb61d964100a93b21d964100a8b6a1d964100a832a1d9641009faea1d9641009f0adb661d9641009e8ad3261d9641009e0acae61d9641009d8ac3261d9241009d0abaa61d9241008a89a7b72d524100aaaa61d524100982a6195241009b0a9a61d9524100888987b72d8e41009a0a8aa61d8e4100a82a61d4e41009909fa61d94e41007e88e7fb72ca41007e08dfb72e8a41007d88d7b72d8a41008f09db261d8a41008e89d2a61d8a41007c08bfb72d4a41008d89c261d94a41008afb7190a41009b2a61cca41008c09aa61d8ca4100aa3fa90ca4100a9bae50ca4100a92ea50ca4100a8bb210ca4100a832610ca41009faa610ca41009f3b1d0ca41009ebadd0ca41009e2e9d0ca41009daa5d0ca41009d08d261d0ca41 (cond (Nat.blt j 4) 0x1011d261e952c1011ca1d6592c1011c21e595281011ba61ed8ec1011c6a2d90e81011be9ed90e81011b696d90e81011add6d90e810119261e98ec10118a61e90ec1011821e590e81010fa1e550e8100fe771f98ac1011ea10f58ac100ffa1db2cac1011da10f2cac100de5d32e4a8100ddd1c90f2e4a81011c10f2d8a81011b90f2d4a81011b1d0ee8ac1010aa61ed8ac1011a290ed8ac10119a10ed8ac101191d0ed8ac10118950ed8ac10118250ed4ac1010f90ee98a8101086a2d90a8100ffe9ed90a8100ff696d90a8100fedd6d90a8100fe54ed90a8100fca61e98ac1010c250e98ac1010ba10e98ac1010b1d0e98ac1010a990e98ac1010a150e98ac101099d0e94ac1010910ea58a8101089d0e58ac10108150e58ac100e90efa1da54ac100ef21d254ac100eea1ce54ac100fe210e54ac100fd9d0e54ac100fd190e54ac100fc950e18ac100fc10e1d4a8100fb950dd8ac100fb10dd8ca8100fa90cad86c100eb60ad9068100eadcad9068100f910ca986c100e8a61e886c100e821e58c68100dfa1e54c68100df21e50c68100dea1e58868100de21e54868100dda1e50868100ed10c9d86c100ec90c9946c100ec10c9886c100cd21db2c2c100eb10cad82c100daa1e54c28100da21e58828100e990c9d82c100e910c9942c100e890c9842c100af8bf7fb72ea4100af0befb72e9e41 0x1016a2636e9e810169a632e9e810148b72ff9ac1015a168a61ff9ac1014f7b73edac1014e365fb1ac1014e772badac1014d365fadac1014cb25fadac1014f361fadac1014eb21fadac1013c14bf72fa9ac1014b771fa9ac1014a365fa9ac10149b25fa9ac1014c361fa9ac1014bb21fa9ac10129f2fae9a81014a959261f6dac1014a158a61f69ac10149a1f6a5a8101492a1f2dac1014894f261f2dac1013ca632e9a81013ca5f2e9a81013f21f2e9a81011e53ea1f2e5a81013e14ca61ee9ac1013d94c261e9dac1012b372ff96c1013ca1dbf96c10139fb73ed6c101397b73d96c10129372fd96c10138772bad6c1012812ff72f996c1012f773ae9681012ef73ae1681012e773a99681013821db656c1012fa1db2d6c1010ee1b2e5681010e5db2e5681012e21dae56c1013c261ed96c1012d21daa56c1013b261e996c1011a372fd92c10119929772f992c10128f72b992c10109b6eb992c1010936df992c1011f7717992c1011ef73add281013851e773ad9281012ff67ad9281012f763ad9281012ef23ad9281012e6176d928100fde1f2e5281012d6a32d9281012ce9f2d9281012c65f2d9281012be1f2d9281012b6972d9281012ae572d9281012a6172d92810129dd72d928101295972d92810128d1fa61ed92c101286a16d92c1011fe9d6d92c1011f6996d92c1011da61e992c1))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x108742080690ad82c122824df0a50b301e4480ce81e8c88899389698ca01c91908da9cad82c147f990824107316898ca43a060f290a81601c001cc80414b90ca730804780056d5694b90ed00ecb6304dd000001bc12c3faea60100feb65041b83d4cbc1bcbdceb52e4a5a42f14b757b2fd2cc1ff0700f32ef07f1fb0674393af47d00ca74204c343f71d2012bd009843404d390c5d82c13819c260c4201a72b61b060f1c86810631e23405614ad3690660ed3270672ef0e13a54b100cb962055ecba12b95c8bd03f72120100cb842047d01943a0b901d07c1c3a44720626ca0ca7438066329d2812b20f98438042610c6010983208041cd0dd8868169bba7e62b058fe621090405354a35672e90fdc85805280cf190e02fa68b89885ca73a05a0bd2b90690b33230ff000005f050885c0cfa9d2d86c17021d042012801950cc10875438045c0329d4e0198ca75a043e614e010985318041914dd90681fe64109040527473385942c4ab5d0a736ba74b62b0421d0860140cb4a0b12eb2cacc998ca73a046d91c94d8ae03f720e015f142be64210904260c86010872108060f29ca81eba72190404fd469325000003f042a0b883f72a6012a900cb98204290a81007a332168eba7329045ad79421cc82010ca7428050dee9f992c1014bb72ffaac1015afb73eeac1016b263fade810159f73ae9e81 0x14353ed1350ec2af26b1e906d06a0873218069ced8ac195ca73a0430ef23c1060a00ed1cc98907f2b428b1b498cb54a04c2c0308ea9d6d8ac100875400421d5020107b087521804c8002615101fe65409041dd486d82c10dc8438046a82610860184cb52a04068254c86010730e00ca7548043729d6010722f80730985438054dd90a812429840e30730740e442e90842410763217290a811bc002a61729d2813c90954318054e1c868107e09531080400ca72180418dc86d82c100dc8540437214e010dc5438055329ca81538742a069d2dcac1421760b065729d28109542180404fe321760b04894329cca0100d5b10b81313a117d3f52633b90b60a00e94a11ef5e13653bd4a30b206f93ca72a065729ca81093210804254842014b92f52bf0a00711ef07d502842881f94a1d0681527641a054c9d06c10dc8528042882614ca0117c85cb43a0400968005a55a14f54f34f10665b70ac3ad1255e03391e312f0aa6da4b747532d0fdc82804ca8da84c0032e08810b90a933106369b5c1cce074a41b60b04c98ca72a044098210804ad20b290681078175015f93b16c0cc81ad3a8e9828c4a8d90290cb0885ca72a042906ec49cc8c2cc3f4f85107807936d16906c4b165421090421d50a011bd0ca7528041bd485d82c109852180405735774e307e1212fd0ad2c02e9d1410f64a81b43ba071) (cond (Nat.blt j 8) 0x10032dd520198cb75a04eec39401d4d031b11626e252a16346a62a62823622c4324f006a00ba62304de406aa4b44b200cb9840589dac432e1d2013ac0dc8748049c49ad44f101a99db0021d0c01008743205cf9c9cb8802610c414ff5e15213a70feb988053e1aa819c69d1e8ab000001fc17214ed4bf00cb9740403721d0107106500cba9504194c82010cb743804371d0e014f572c00b764404031d91010dc84180401d90d8100b7653048f81d8c820146500b952307ae548241eb9521907ae54ca416314bb436521a058a0f894901d0c42010dc864805d005310107b218ca410086312042a18c601ec95109043720c601a86cb5b04032a0c811baea0ca41eba95290432ea120184a951a0400bddcfebaa043faea2010dca87805188066506e0fec988044ac5850c96f1281d149888f03fb21e010dc4318047f89b0b91290b00b952104cfc047c5f812713d5723b00032100050b56dd28c32d952016f5728eb6fe5b07fad8ca414432d8c601316520a07b25482413393375b90874318049883721c2010dc871804e88dcb25b94ac1fe52109040000004f049b87e8046d5e96a70fc0875318044b42f83dd299aec01950dc14ebc9eb65a06e9f996c10bcfeb620907fad88641531620b0550d886c108431080405ff07b62f12653346542b4273e117f3b323d1240fec958043fb24e0152f4ed461 (cond (Nat.blt j 9) 0x14c1905f0c54cb62a04775cb74a050f8c17600dc7540773fad681dc7fe6b06d5398ac11f7007e81e945ef12700699cf96c1ab9dbd2d81959f15901a16e8f6ba5fe4727f45726601f94b023698ba64a0550a83f52cfe5b9cab9ea74a045c82150860154ba62a0432d50e014335e73ba9fd96c1005fdcdd6a5a9dda12bde67553d0615b321acd7dd1ad5ac7431682150c6010651ebeb621090420c84201983a62b0532c32e9920122a005e58cd1cdcc568da85d892a5866f5376d6b6616992c1008543604214c82011e900a654504ba43cd9e55841a2629d528106b5bceb75329043cc3c0553922300ba62007fa988241fea6219043cc6f43d4027714f8c7203c86f03d0016e1f71e152c403b1c995e19c90886a06a54e99e0ea95d0e894d803ae9d41dcfeb7a054c832e9d2012733bfeba632907ae988241eba6219066298c681386d02150c2010eb3f8eb63109043a0371d520175cb63a04380026698cb74a054a4df401e96f856a6646f64786687294704fe0076430056dd0ac5e45e9be52854ac6c980b984380432610e0109843080402610c8117a1a61a52694a123f437620a046f869c7e07b91903857c16ba98ad82c156753f1f30cba8380432ea160100e654506572dd2810b50095436060e9d4a810ec853a62b043ee172dd2811edd798ac1b75e64b045f801d50c81435210a05d4ad86c1 0x11c3fadca01b75e43b0400ba643805d6e992816af0cb75280432dd4e01ea7f64b054c9d86c10ac4fffea61090654a986c1752a61b05daae7a9d68100bc0bb0ba8bd1bd9da8ee83fb21601975a64b06a5d50a410dc752804ed01d802150901a97521904d085210804077832227f7a06ec267060ac01d50d81389a81d50c601366fea6549041f4afdcfdcd61f2d9681643a21b059f43721ce01138075321805784fbea614ca41073210804e946d299084241fea210905f9ce9403b21541066c54ea2b046c4076a23957e2f40e20cb865805ee13d43b9af506fb060f59d58c589cce5bdc021d5101b9ea65a044e059c1d1d2e98a810682620671eb007849a82e87ec7f1ded48c2ea10e0100a9847055f56ad9e5ddc8c9ba57a52e4285b9db8c4f5ea13bc2801f9cc5ad44a003b25d412b25e25f200cb746041a4198cc419c1a01c03fadd20178c27818be854e626c5c2e9882010a206c0760cb4308050ed8868146b13e0b013c067136006e09848ad5d81e84dbf994ca412f576f5e16bf7a04e70766ad6bb2ab5eb06000a985505ba9ca18b928818241f01f15a26702be0b098a621a05b429953a62b05906a6f01a22233803b255414519715398ac1485f0b2401b17695bb6b977a4e10706a756f0735e569b95ad5dd98a51f5ffc891fa15f59ac032d95010cb62080432d8860124ad81994422)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x12be060f5795b342fc18765b30a1585d71d7992c11360e533c1eb01abc5ec18ac46b1f62f4639060ed78cb0bd061d16c46a85ac5a99b5be560a1753b62b0500feb75804cb8b7b332317717583a742a04be615298ac1b74e62b07add08641065054210804ba40279063ac18a44630c87438041867060c01fddc87b4bad8c018325ba00cba84042cc186a5a766337b43542b7ab76d859743a06629d0e8111a8f990c42417200ec7dc21e244b440faeba7429043e0bccbd802723210cba758044180214c901603edcf95b81f3ae98424107206c078161124009b81b0371d4e0113f1220191241255565c000cba64043c5eb99f802697ed0a92f22bc6215fb060845895cd5acbe4ddc2e9d0e012f316476016b7f41b10a40dc865804183a060e15dc1d17f43721d601372061d41ac1d82e994a01509fea6409059e3fa990a41521640b0616590e811f24ab7c7f8972d321640b07a9bd0ec10ba63280407e136b1395f30cb875804abd7d01e0182f56c1657340a76280ba642805687ba64a0438d67281af0e460214c8601143a43a90c5882c1537621a04214c4201001d1d4e98ac10a12b4772f6421090574807b62a50620ba65380579d7a4cfc4b41b4182456172907c1347675e35fd6a90762108043851f82da61698ac12b40b46c20b8242e40fea641907a9bf92c1532641b04895395acc21d4ca01 0x1008753405ef8e965ce98ac1060bc2bd5bc32e9520100eba5505cc65f2d52817a40c875480418e22fd6ab062b58d41f44bc18e66231fc7fd0609c8f05e44d85e0bf05dc25d08601107f1d32d8a81c74e62b04eb0cfc02ef1671a433e07400bb890a612e328329377361063dc2945d432e996013fb3f73f30a365cba4a04183a060c1ce07bc187877a0fb0f90ff0fedcfea6a05afc037195011202b4121eba2109041d50860154cba2a04007e36f67c08fc0fb0284187200b94db99ec494ce19f4bfcc80187f62707d06f121062e17d47b86bc6b832ea0a0162e0feca98059d5abdcec187b063b92b43a9ef580609e16990e8198a643a05aa4df5fd46ecdec99c5d529d30a75328042f88f5eeb7540907add50641eb7542904817add0824140c550828183a621a04bec072629d0a8133c32424c95042812bc3341c04a0eca742907b29d06412e43292e733183a642a0662990a8182a641a04cd4ad8c85502c100abdf8dfccdad2a469c694ca8ab1307926c0af3330d22bfca7e64b04b8404932fc5002ac3350619018b70b37a62e62e7061997b81905d83b0192016350da1ae8a1261698ec185a743a05e80ce4d9002a944d95add0859c5bf418b44731fe2fc6610618d7ad30e5061f16e46c99d490712a653f0feb43805d72d0e8100eb74105500ea74205100eba7705ee05d85f0032c2f663b2bd) (cond (Nat.blt j 13) 0x419676f16ef23f266063bc76bf2f8065d0186b592b430087431057b05d49cd2a9cc0006394d8419c196523a6ef23d14197218b6b5062bdffdbb418ed2f6512ac181506294aa9aec18f36fb065e83fad520126373026a4832a62a46e84f00633584f62752aa3f21394ac12f62b84710019370638819626ec23a0cb843804196e00b86440466b0062a9fe9006281ba018e82f126026372c701802a5886011182cac03903e1d0e0126f46646eb96e52b04ac8033800b865305aac187b00eba85052402a1886010a8431804cb86e52b049a0ab3ad4842414642e900192a448d554a387a964a049c56f00064a018b3061f5fb4193300c8644051e0d421650b0418716bb2302312347a93418370065210046c2e548424184cb62a05a5b60a8421804ea401d08481060d802a191014b74bd0c8721804826aeba86590490cba878061ea58a810018fb06299df818665f06b022567e060a9ab818ae2262296f2009765304194842011a51362335ac5a25aa5a6060b83c44cfae5886414b50a8743805a9899079faea5964183a962a0402fb1f43a433536e062d4cd9acd8f44ec2cc2947904dc18ee62b587c8e064989d5394dc89c021d0c2017e076227e4381b357214673608ff8ed0a99db8ed86b89e8ce4d987a07ac7bcda47b802f93a236c50c2733707614373333341390649138c9b89f46c818b1127 (cond (Nat.blt j 14) 0x497f26e4427062b06dc0250e1089d9c196706d0659419632f9062cc3fb25e01064e818a47b81681693251e12ac76e76432852266c5ac578c8eba6a05fe403fae941feba219056b46ede8c6e11e7257a92c1063b818e6060e06f86fe54ee8ac1372c8eb95a040064ac195dddd85cd5ccc19e0062a419332f072100cb9760419381ca84186862e7b22af2b0066ecac4ac8ad0ad53c8ad9be88feb95290418e953b062d5ef4bbcbe7b25486412bb7a2c8eb96a04ae0ac019b22b9062bcbdbb258ca41849631a040065e4192472c2e9064b1cb89f1ce819b97707fc060f828019a478190cd419b106507306a4ea6f400b95430418ed0638c18af66d24ba4bd86cb21bad6c100feb5504400b652007fad486412e32b000aad89988198818a81b0181b8bcf23ae5281663c94e52b056e018b8001970063ecdddc8cb81bc41929061ed42a17f3065edc949cdb066a1c0616eb062ed99418af27b27e6f5767060d41dd56f94a34bf4a152d0fec8380419a5feb96590418317ef4a7008743604ba41ec1dc18a000eba95050c5942c12a76fa6f80eba8380421cc42010feca880491f4436210a060f2d8a812efec962190698ad46c107083ca62a07b2a5964142d0dca978040062d5b2e03e72bf077739621a05886d42c10018e8065a1bc89808065d5bc018f02f95d2b835ee1772754ac7320018e723c069 0x4626297ba64a05d2e98e812b109743080550d882c1001887129676001dd29948418f3065841bd3d418312a6064c51c01a3422e065ad4a419e872d0bb474396ecc1fb98a753a046c07cc7e17881812cbfae95241feba60907fae98641feba6290432e94e0127d754a62b054ca986c127a2731e3421a60b05c0cba4280406c1b11ed1941a290642234690097541049889c53d418e7064d53a4182527a2740649662950e810648018f07f227a7280610ae4bc42c3a5339064f948018687c39c98db3c7c05c723add6812ba988424143d1bbc9ea75a0463bd0fca54b62b049ae9d398ac1c8eba5a04e2a0feba769040693d019b36f806247106288298ed86d832dd0a0120026b0842108060e550a81542761b0405a02c18f2711ad39818e27e4062e01926512e9fd89ac9b12b8cac1928064c01a384ee066b5bc8183a0a01aa26d062c1ab8186cea6321905afc7b4babadfd92c13727add68175ba63a04acc032e994100ba61306629d4a811e46775a10cba438051c3aebd92c1008491852f018b87ba062b818fc292c1fb0984989bc094a422342b067bc7a419700767fa57242f23b0648818f41bf009753204685cb62a0654ed8ac117d2600628dacc787fad84241952b61b040310eddf81c0ccccd05ec5f05f400dba4b43a4b50629c18f54a97e523a0dc8548047ed08c19e71e1065a01b818e2))) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x419640be4eda9842190402150981066c1006190bb019382ad3ab066a02d17e019a656e068b5dc81a31062e819fa12007c1ab4725f43099c1876269064f14a8f909064c018ec26e0a31898029098819ac2ed26476000ea613049882b803ad84010b500ba6110403ae85010019a10639d4948e42843c9eba7a0588919d2d0cc46f42a4b9dce800a30630a26f7014f8196e0b44e3067c82b17c11a84065f8e8c1a2923f061b898419345ee839742a043dc19a71d484eed7dc1939060ec523f5f52e32212be539742a041c4898197407a2341b907c747b17f93b8281f0660650019a51430e20b14e053b064b4a88e812a81a6e0a92680f54614aea954209050fc18e606598aeced43a8ee00539065a429d7ac2bd2f92a01a6c266065e419a376d060843ccf52d521061a4b84295906ab5b9c18e5061ed03911801d508414b443d006421304ae0ed4ae60e5d4a8132c97ba65a0400a27680aa4b9534064c018323e553c067edd81ff146e23270ee4a3061d8721de85b819744fc46c060f8becaf729f996c1078064fc197d06a94e80de01a662601723ae9e810e9d6d8ec13a9012ad9a11d0007d7630a54b452f064ac182d3e0537067d9cedfdcf6bd3220e947e061c7adfd96c1c8eb74a041e7ae7d96c100edc80041a3e2380d875480763ae5e81065a53f41839065cc1a7b07aebaf65b07fa98ca41 0x5ba819ba5234ed7e07c9066b9ad8c80898bfd3e528d3e80067f43cd48855674ec4ef062b598c01950d41062f8192806bc018601360ed0750d69948c197a3e1061e823283293fb3fc3fd0169419791019ad4ea2fd6e72fc066dd28064f72b601e80dc0685bb800e75a106981e95eb43bd3f93a01aac1335792a662b065d4196b3be061dc02a611412bf429313d0936b3214eba7cb65a0418b9062fc18b506a0668c40c5a8b9868c2bc299b8c19b3c9eb74a05ab819cac4df14a01bc1d4012f066fc1ae75753ba0eb4fa4e406aa019672bc0e32a2193a018b306684fc0f88f8c18bdc9ea65a0419702fd57c068ede80d9c1872709d98b0be8806bb88e019e80cb653804fc0fc453f33f43f2ea6310904faccb02c6e9d4ca4132a07652301827262810ba83993d55c0196c061b8bd8ed419a00679019b00be578068dddf01a3b060e01a2412a6fe27162a2742ef0628019665340cfb42ee629882812690701ff267631074521003913cd2f41aa12bb060d9bf0ba95b8197e07b06888ecc2f01a3926f589c189822e87a2065a8186c3ff57a1281612bd2be07f0a643407d5aa0752e90a21fa0ae01526f6250f456d3b20e34f24bc06a802ec9e819b7575068d1de418e10648c1a211275c6a974219050d8196c5303ea0fc2ed063e1cd12fcdc4299d0ad86c10854208042cd09d8428101026a620568) (cond (Nat.blt j 18) 0x4acd172d2742ab4686b12762ae33c2ad012d81a3a1287ee069804c14fd79019ae2a81cc85584ffd7815981896917881aa17e6061a01874064b85d0accad057a22b63bf10b8949d8c6814affea631904aa0a2af33f064f9ec83d4ad43d8ad819fe0019a1065fcab89d49c09d89d004b2068d84916f81a7d7e22b07ea068f04b14ed78019aa2a40c19e83382fd53d3fb5bc562796801864061c073370b0209e91bcbfc9c019ee33b0f43300eb012c448dfa41a3b12b53a5bf066a4a8c32e14a0106798cd9c57e5235ba5602e02a03149d6f01a7b7e006188186e00f65350403d951411c032dd5012aa2ab32d32c101d8c86013310aa85ba63a049cd1a09a49e4cd0ca404aa0fc5b453a595e04914cc183c064d0a949f9290ad81976f632109049ac9b004a85b6066f84894c4cb945764fb0fa5b25382b827826410a91d6e98a816fd2644386a126627e32cf6532190404a5455cc3dc3fd4b93e0ffd7e56bcad54d404a4415815c8186c063e0193a0fe52d068f9fb8789f916d01a3c4f74be16206bf81afc4fa065a81934063b018ea063c1b8889418b85e207b5f81ad42166e5313003b2e84157d28df46b5bcc19bb24fb14f50a50bded41d402610d810dca84804372a0e014ec6f236e3654eb00b752504dd108d950c42413724bf4ed46583a721a0729f98ac1003d52d43aea5201181862574374 (cond (Nat.blt j 19) 0x198a520a044b767ae9681a52b61b0404f21645fe06af418222f016c52c4dff032ea4e0107d062e4fad6b41965060a55e81aab060ec8bc1831621062f442be1ca84dd93a0ddc1a254773e70608c93e02754ba2783e10abfe64219064e9d0a81262013b81e818aa3c02e98cc17f706be16a418b513f5f906ae1ff459d5d81aa7060dc8ac182d5fd2b54a626300954340419e2060c96991c91cdff8ee0472822b263063e88fc04eb13d5f706ad9fecba45955d01dc18b330f95ce5495fd4a06bd9ad569c193f06684182306a941835229060ad7ec187d062dc19a51a93382b80689c9ec48c94a7098520805289ff030dca85804ee004e80745a4065f84e97d01ab37f8060805895c41aa2060c88981828062d019a24b10ca85380402614d015616aa531760b04abe172dca811745255334ab068069006844f55b17cc47ed06f062acef44d57bc1aae7f32e12b02730fb4fd0cba95804cbc19fe06bb4ee8dac19f642b0f3c9eba5a0448c3d83e8cfc04e0714dc4c97b01b018a800b9623056b41aaa7ef7f7069a44e55a01871061f418ab5325ed5e9066dd5bcbbc2e99420120db8dbc01948041859620a04ab421d482010cb85080483c2e0018c80c13cd9022b72a34762a42772b43622a233c00ad1c889d804b70635a513156052a1295e15672e72a72735e5067b5352e33d1d7c4cdccd82 0x59981dc18605f04bc061a02dc372a0a012002e9d5c10e0066a02c16add52d86c1067a5d52d82c106cf57b818fe06e9001d9080177927172b0dca52804c9f297992c127a277001bc183806ce46818e81af9060f86a16dc1ae8061e09b0186e63e06380caccb0306e81d6990a8127c4ea2bd069cd2cd094183f52a06526c014b05f98e01af7060f0ca46995981b41836702e019e2301b375e8061916d41ae6061d89a8186c63c063e0f34af0b4b2424422060f85064853a60b049aa14a982c100532000419375257fd6a1527014a02d01ae417a63406bcc18383251a25b10668149d84281067c4c9578c197b066f4183f06ac418712650678432e14e014ef852b60b054894ca153186c13f43245300054210042f53e94549d801e017c5ab632063060b05d18b81aed060c8bfc2b819b800ba603044752a60b04ac04e14e9f952a60b041a690639cfe41b2a065dc1a33067d51a04c08fce94ea0585f13437d1383a47eb066a50a058004fe17062a06ba4182e2fc0aa062e9f48182806ca56e819721785a7065d8d06df1fa8bf8f42767c0b808fd89d01a32108f819ec005dd6981ab70619c8ec183d62d067cd45b74a3060bc9c1585a742a0400053206045b18981ae5060a8bdc5d14d0182464298196e13f5a362a1b8069d0aac2614c2013253f198db75a04becbe81a700fed98804a9c36548201))))) (cond (Nat.blt j 30) (cond (Nat.blt j 25) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x51b03fb6a60146a3a2062d10ec36a152017e7a85b62b052d800d1a802dd9541060917ec193e001af5476062841b3a00206bb001e95f8064ec7859ec1b3a061fc2060843b119800ea0fa064d819e21e85f706c988b17942bc1b79061e11a0dd41a68061141ab406a881a644b72ae3f436008fccde819f84631341b4133734015b479d7d818b72ab0f9064d43a5790180f7a9101aa12f96290ae06de0ab4197b2e006c94dd01a674b63b02ec541a633f63eb06accaf01a2306d061dc8ac1a3b421b60b04ce85e41fdd4ed0ac11795e32ff1b3731621003d819320e65e174c7a6066f98068819482ac187406dd47917cc1b24062d0aa018aa67a6244f0061f160eb28fcc49421504201742b60b05d06d82c114a9dd84e33e98a542a060e950a8182a541a057a15a4ad405631bd5ec06bf418ad2a10628d9cc18750e43c3bd7fc19712b62ef2ac2e682a741a0579959c1a30015846ed7a81afb062ac9fc18a16710a2061ad7ed39c187307950e0ed064a46cc187906bac032e1c810bc5b700b75450402e1d1c17780ca843805de57e53e402a150410c196a38abc52b3a53b62b054e0053a146d178c1af4062909e0187a66a07b061917d1380186c0bb3470e6064882d96c5d52d8ac143306d917d49e5ccdcc52d837294e01280399094106856a2be27d5a657827e014d86c16fc1af0062809d01876 0x6a4ad46c10d87438060f6a4a81065cc1c80065f03f0196a065f81b7e0feda38043fb6a201a3d972a040372a001065c9df8bc42a10c201061ad0dc8428106bd25cad46c1001f019740f406be81bee734065d819ba1c824a0642cc35cf0e06ac81a68069910952b10b05052700652020520a76208052a76d95b053001dc1d8196f0ef06bd41be9067f4197106dc53f1cbc19b52e6070e41a6b0619c9e3fb254a41ba9521907b6548641fc952190654ac86c1952b51b053c03ea5520173072400fca97041a3b068dc98c3fb61e010fca8780618f2cac17e2d8eb54a053dd2dc3610c2010da86380419e37e1daec98a0429d0c2010feda78069f7212810018c1fc19f0067d90dd6a418b462506da8197e063f818fa77e06fa419fa067e019fe52c3a30cba948046b002a5504106b817ba7f65b05106cf41ae3435983a52b052a0197653013c6781ae9d486414a12b4066d419b70dca748041ab063e97cb65a042d4365d520167001b0ef53aa52b10b041a70952cb1b0694b2c6c10eca548043729520100feca5058d50d02b43fb60e01d9ea65a060f654a81001b236bd62a6a3067cc19670628def5ed54b4a52b624060bf69f996c15e00d98438064f69ca81063803fb64e010019be067066e1d994a4187c063982a818e206cd109e4e9d4a81069e43ed9f402e9c9c1067b01960061f002e98841) (cond (Nat.blt j 23) 0x1068f1cc01af4a62b61b04ae018a906a85381be01baf6376b5554694f58853c62b06a0ed8ac1743b61b054bc036a0c8153b00dc8360436550e0109543080767b216810f100dc930064f6a0a8163e93cb72a06a0ad86c1feca7690402dc84c166a438210a043b2a0e0106b840261090122a132cac1003c0b118a54c0006f8c3bdd8c1a2706acdba97ed4d6616d8ac153346a0019a50e84e61c00ec53d0da84380559036a14e01524626a84b62b047cd4e10868100eee14e986c13bd0d98538047bc19791670bbda7e64b042e400e4067fd0908070f81be106d9c1b2913d4b94bc52d0d85438053b419fa5b4d8eb65a05f95bdc2c0365d0e0183d972a053d819298ac42c1972cb1b041af5001c37069f0193073006d812ca98b2c6c1fba621904372992016bb002e10f81c7c067f83101a600b60776b1070b019f8066d0ca41bb453f772069a01b38081a78065d8289dc018ae43b001c200b70b8071ec19fd0cb76380402e9d9c10b30746ae070a41a3d066c41bb153c76f06997fadd96414b8533065e019b206c9819f432557f070f419260cba9880419a13234390a321080400c840814a674fc98062b418a7062a41b2f2b24342ad7697b7069ee58ad46c1a73b51b04edaeb98a0436a192010da8738041bf106693b69d96412ab0da730804bffb6a596410da97380436a5d201739210a0418a0 (cond (Nat.blt j 24) 0x530c5328541a042bc6bd6dc07e4061e81c6e070981d10a4c981872ba7f64b056d19e847711e9005b81974074f01b362fc4e84ea73106db99e819aa5e77ee068981c7806dd019e2169067f01998192f83654ca010d3071ac1c231e7323d9eb75a056c4016b16d06fbc8516c5cd1b826369d6811a80750a71720c5e45d0016916b7e94b77312be3469c1d060a61710eca82805af45dc5c801670738818a106cbc19a3460067bd6e19b1ca81b6763172e061f5781f9c19ff071c55800321504106eb018367ba06db01b2a066e8bec196c161932a61b04b067cc1c25009832605ae49854a61b0418770eba82804d8a0ca986c16fd2819f530d95cb43a040254c9816a7852a61b05aa9ab1aad2b8fe0369d4e0116707a16c004f16b41c9ec01b200658a632d0e815b4074a499419af06d8419ad0da8518041c55d19daa12d86c12c6443660ca01a8cb43a0419eb1bf0fed9580419b800dc950059e4013406be01b3a5ad328741a04020c85416f613c318410a06569d0e816640254e986c10085311054e1d0681095320806a0ed86c11340da832804ca104281001bfb677127129073ac1a6d0720730728819790532108059b53ec1d81bc01950c810543108057bc1cab5ee070b81c2c0698019e0066f1e90183e6eb4651a41b3060e91ec3f01b6e070a819ac066a81a43fc19b20626ff778070c01ae8 0x4dd9eb65a045dc5bc5e45b81bfc06c88ffcbe97b03ac5c81be001bddda81b6306b8d3a01caf06da41a21067dde9dd4ee86c12205a77ec7e81761750d97538045d8b9654ae86c106ff17a01afe3fb01bcdd981d2a5247f7071fc1be95286bc062bc1c27579072841abf4e4072ac3896b9da80361d501062c047fc06d9019f27a21fc5a37e27e87e44a6171a9753290438c1bed06fae5cae86c1062904943840762074981ca7073e82f53d81be9005fc1b627f206f901bee071f01b6607299d84b075b01b7806df01b7e066e8ab15e95dcab41862313e9d953d418ac06fa018a20bf1855752b4d9eba7a05e8c7dd3d92841b7f4f04ed578067afee984241a61cb0b05df438c06ea17a06de01b3e7ee071e01b3c067d019ea77a193987d13a1ef13a93ad5d419e8005e45e81b73066d57c8ca803ae9c0106cf1fb01c760ba7538051dc3fa9d6014e606ce019e657100ba610047bc19e34e67b7005d1b905d41d3806ae82fc19e60e0073bc1b819b206db819b406dc01b60060e8aa81b6a76d6fe737071f01b3c1f422363e06dd019b073b062a93ac1bbe3802150d01081b377e7061dc1c7106fdc2d0ba11bd38c1875155b99f819e17753301ed7a9005cdb885c81d6006ce9cd41b7263c739320060e019e42a8313b13b81c7a073b53a41bbc066b97acc8c18a8073e4c9c197827c393901c2c))) (cond (Nat.blt j 27) (cond (Nat.blt j 26) 0x1062fc1c6756c0628418ef06ecc1b2746016613a06ae5cea58a811b716016683d942a0458ea52d4ac1439210a0436a50e01001abf072fe572d8a8193cb62a04f9419b7066ec1d6c00dc8300558c1878063981a7e13d1af06ac001e072f072c86fc1b01da306c944a9e881cf00739c1ba706bec1b65520070f41c3b073d951e58ad86c1301dac06ee01bbc06ef819fa5ba63706288dbcba1e954d41c2a101a38068b9ef8183c52a32d481c2652c0ff859742a052e08dd5e14b54e5ffc1c96e03841a2b95ba64a054b41c7852e01cac6f06f418a1067841ce377e06eed6dc187f7a2532070965f2d0e8106e8819f606bd93ec02d885414b90cba73805f896bc1cb606ff8bb9888db5ef93e9cca986c16315330d9732807b1fd92c1528643b1d4a0122e063881a28002b96a14e41af70c27bd201caf53601c881ca606bb93cc1a2c7b2060c1eb41c38072b96a14d56cd07f0001ca45a60ac06bb53c81ba57741af06db419af0668528818750087546041c320c87538059f0361d4e010c1a28060b0036e6081070cc75a301ed81826070c17d968801ab1ac072f01b310709c1ce206b9d3b1db81d32072cd8075bc1af10f606dbdffc1ca90729c1c2f06fec1bf106bf5598e0a65a00fb5315305a14e66a006bbd4b94b018b1246a6a550c641066b01c2c070a8bd44060903bd7d16cc8919f363ae9e81 0x1a62cb0b068872c2c111d4e886c1753cb2b055958dd58c1a2c5fd01bd94b5bf019376fe7f06fd001c2a54561595b060e03b5d4e0175dc62a0407e8076b01a79061e41c75072a41a750709d4958881a277371818277300649d485f898872c2c153b7ed9681060cc3b550e0154dc62a0404bee9d0a413d3edef0006e981a72061c81cfa6a5074fc1a7c072d130778001d509817ed4b6064accec18ff52128d53a3dca1ffc0069b0187606ae818b47f57bf6e6441ba4069c01870073e1a8c1d3d069e8192206ff81a3e076f8019509c10dbf01c39071ac19f35f5533067b41cb166575cb62a0589d3f978019fc5377344fa5be5e87385384b3063f02b1c95ff007bc6e3076801a6d061b41caf069a41bfb775006521307d9484241521cb0b04361d4a013ab56eba6210904187c074c4bc8192276e7bb76d066f1f911bdd3714a81ba52109043fb62109051c59ac19bb5f71b61b37f30003ee9941ed7fb6b05fc03b5d0e011b2066dc006dd0e7e56b7075801bb806cb01ae80e8068a90f41ce8572673062981b7c071b0206eb01aaa1b60629019e256f001d34072fc7ac7b0d7e4076bc1b3113666a06abc1e18fc02ea5dc1071881bb6068a1cc56fd5c1ad43981d3e06dc81ae6073999c418a406de81c6a21985306ac0036e9c0106ca50e81d7206b8d0e45d469898d4a85c1aec19e5066fc19e3) (cond (Nat.blt j 28) 0x1063ac1d736fe22e076e01b35061c01deb06edc192f6fc6e506fcdbf5ce9c89c9436dcbaa572cac1064e0006b9478c186e075b4187776ca95a07eea54a41001ae6063981ce2075b81ae206cc01c740a7078d01a6e069a81cf0073b9dddc57d5f56e0067906077b41aea73c2019ac0dba9880419b14b8292d52e41971101d69061cc032a5881fba965904049c94d4af0002ea59c14f01ba070a0182f001abf062fc1d6755cc81aa36b9065f43721ca01575069981ce6073a01cba069881cea073b01aba06ca01c6c07f078b01de57340669002995001066a53925972c2c100c9651041d92ac1b291ee588424106307600fb965041dcc0619c3b610e012213718a81a96cb5b052a92c019626f900183a076d41d81c6306c065cc1cbd06bfc1b7506fa41a7796ca52a065b2d4a8106bffed4842410dca9880403ee55410638aa5b2cac1edfb98a051ec3b6192016f086dc52a05b991d0006c071d41aab062ac1ca70098541041a2e63056e068a01bbe074c9af41d7706ad01cf806a981af406da81c38077e018ee062c0193c069e0182f076c5fe5c91c009654305bfdd7360d95218040365950107599800ba62705577062038b5ee105e81834fba210907ee9882412061d5ad8f55a41a3262301bf41901c6d06a8c18a3071fc1a27629567068841bb7074adad81d7006ab41b63070c403298941 (cond (Nat.blt j 29) 0x10a74218041a7e6f84fd065881867072d92d80070c41afd063f41da5073bdcc01dea1c2070ec1c396640659418a2001afc1819b2077d81af8072a82f41e6a1a47e2773078bc1db9070b8506798196c6276a400ba651058a58b81f14c14c41dc18a9edfba5a0553728a810a4001af8063e01cea1a076f63f06f802066b81d30070b01da072b077941b2206bd01ca60b9073896bc186b063f819b2077fd6a19f44c99dd6f19842c56f96fd6f41d41e018a61ec001c2b06bdc18f7075fdca81de406c841cf306bcc1bb70b806e074941d234644a572e8a81183853a01e6e1c82c186506ef81bf4078a5dc0a6f0061c818fc62307e1018a406be01ca57298a8100a6213041c41e01d81dd6edab56e41aa2673001d210b4393941af32018620789818f3075ec76ed6207a006bbc18f9077e81bbb073fc2f8310186f07b76d073bc1bf1079ac1c27726077801afd075841bb30728479c206a85ab0fa81d81dbc07863b077073001aee06bc818f2075e8719bb018f8077e47982cc1bba073f8d0bd0095424041cff4e3005421304186c078060fc1e235fd06ec01cec06743d079a214f2cac10708dc881dbc06be41c7d17f7ad0618a57728a81066a0fd41bd5f81b81c16cd6d40060f018ed073a41901d750ea065fc193d5fc070d419eb001cf8071e87952cb0b041cf90ac4bd078ec1bab06ffc1aeb 0x41e3e73e761071c81be607799dc61b2e968107ab41c2f23476806eb41bb75390610fe0749d05267be0d84318054c819e8078b49ac9a48f8e06b901aba07599390b073d01c2600ba523048067b5391eb1f801ab14f46ed00da744049829ced4ac10da4318048f0369cc60106abcc5d88281962b50b04025e9c9d41af4d8eb94a041a6f001e272e0062dd4b81d3a4c1bba076e9cc8197672c1de941c49cc1af2076db63b25281070a4032a508100aecaf01e2f0718c1bb7076ddd881975079fc1c2122673a06dfc1bfb72f4c373c77e06fe5df4197377c1019b327000ae8aed206ed0cd01ba2076e81e2e071881bb6076d9d841974079f81c2022573906df81bb8074b01bfa72e72506ac81c3606782ea54824173a4a531cfc03721c8177f77b06fd819ba26d06ba81ae83aea58ca41274eda95290436a59201078d363ae5a810d86318049aa1b2d4e81073894c6c82c100ac0ac8806ea8ca81b78076c01e24070e01bac076b1cdc196a079d01bf61fb72f06dd01bae07488032a5481065c41da7766066bc34ec6fa06a9c1c2b23c7300a74318041bec066c1cf0422226b269001df62ad2af079bc3881cbb4f14f5141ba732706dd41dad078841c3506ea41da97340659c1e7106fcc7e1cb01b7106eac1cff06fb53f5cc93cc1aa9069fc1aa5074a5ec878ffb2596414f326726900dca700419ad)))) (cond (Nat.blt j 35) (cond (Nat.blt j 32) (cond (Nat.blt j 31) 0x1075e81e247af067881801cb8076a01e6ea54ca4179eb15b44d81b2306bfc1da3060b01f0f1419bf7750707ee0ba2bc06d841dff00eca90043565066c8afa13294a812c0060ac4fca180077dcc8cc901e6c325070841d75079dc1cab06ffc1dff7aa066f44e01c637a856906becb33757306bfc1d7f078076853fc182807b9c1c6926e7a206f9c1ee5074c559ddddde81ec1d2f073b41c61281a296a606c7ea2b806cf44f865700eca87806a12d4ac100eca97046d8ea94a04006ce04e54fe1ea50e813650ed46c106cc9e5280d84218055880077b8be84bc1ebc074a14f81ebe07180995de41bbe079b9db9dc41ca206fd81df67a1481c3a77f129066d15801aec06fe01d6c06bc81af6075e01d26072089f49ec4078fc9c0c0c9dc02f907af41c3f26477806ef4196b067e41b402f8077b01868074993dc1bf6075a81e6c072801bf4077d1dfc19b212d070e1df54f81af04f54f907ae94f018e8065e9f841c36074901af4075d81aea76c76f4049c1c01bf237206f801df807af01c3e26377706ef01be60ca8648049e81e3c27826d242a5d0e017700da74380419f9575069c69d2d4ac1075f1482486d42c113c4fe73a921a06a5ad4ac1da9e52b041960001e3876306ef54fc1ab94fc062b0a0ca9748049a02a53e836908601077949941ab9a4cb62a0437290e01001e332ea076f8bac18e3 0x10c1d71061bc186c975b62b0418681e61ee0119ccbe532d8a811e4547b174ad001e3a06794f1bb3e100d9867c1929060e81f2a072b0ac4d901cfa074881a2a0087542041e6f0bd06ff4d801bf336100a9857041cf6077917885e45c7698842414e6066f419b1066841d673bd1a2521ba0b04cc84bc0362361062c5a079ac2e41bf933c06fbd200da84205bc81f2407298aaccf81cf40648c1cfc068916f81be800dc84204183307c9c5d018b86ec064bc1cfd076b41e76073d52981cf7067b41f21165066fc1e6700b54250402d9484106191d32d4a81061881838078e81dfe3b698a421a06932d4a811019b4064e8273b065e8197c7b4321072d11e81db0001af96e8077ac894ba62a04500ce0ce45910ca5d298ac106bd928c1de694cb52a043650860100d97440767add281d9eca4a046d51d88f003303312418f3423060901ef4071d89eccb81ce4073b019f45ae06ee11ec1e3a0a806fa0cac1bbe073a019be07be059418a9066c01efa0fed848055065d4196907bad2c818bb060841aed725063b81abd620076d41db30638019ad0668c1ba9074d419390c02dd48c1060d41b2e060cc032f060c402dd49c1060b41863060a90e1c86811ef060d498769f98ac1235a8cb54a04ff48dc0079c41dfc32a07bc82804f41cb007ba819217f377c079f15e01d36071a01c26070901eb177f56c) (cond (Nat.blt j 33) 0x53981a63070b57f5cb1b37b381864281b2d67006cac032d5101061ac1a700cb431804183806bfc1afd0768c19bb06284187e752b60b04606d801b2e06fd9e88cf0187a06cf1de53c4250c4201064d8196f84a753a04182c37727a318520a0436a0c6010018e77e1067d419f1077a41977073a5ddc186c061a8037637837706f079f81f3a072f0b84dd01d2a064e41d32068e9c8c5060ec1cf0077a8186407bf43b81cae067a8cf01e74078e01de633d3f0073a1dcc19b8066a019ac061ac03fb1941060d818670619803fa9841060d9cc01867fa631090418605264b74ec1f700dc8dcc1f3a1a706b064d418eb07cd81cb82bd370074981d2e068d9bfc196207cc81ef9079e83a818660c1caa621ba0b0418630758c1d75066f57d4fac5f819a75eb338077e4cdc0371370062fc18e0401a41e7a0e8070a0dac1bfe06145c881933463061901f381a5063a41f34072d8aecdb81d24074b01a346fd065817b81bf8074992dc1d28067f819f007ce81afe6612c1b2e06cc0a46bdbaf65b04300dc98004197606788186a075d0197a43d064b418ff06200db4db819819300748c3941f351a2063981f31072ccae0dad2d01d21074a41a316fa064f41e7707094da01bfb78e6ff2074684ba06cb41dfd07cb41e755e7077d41df707cdd8f8d0749c3fb5960106183b588424106b841ef233f3e5768 (cond (Nat.blt j 34) 0x107b881c2f067c41d3706bb41820070fc1c3d481b71071bc1c2d373568181e6324e9c1c6727e07c8c7a01df14a20669c1e23066f41ebd071aceb81c612e97ac0818b914bac18f37ed6a70019223b450ab8187d067c01d367ab7ae069d8197906ba01eba729077f01eb8070e819be074c01a7a06bb01ebe074c81d76076e01ebc12a071a8eb41c60068c81cee076f079c1df0074f018f03b707da09cc18bb062e818ee2bd063acba6172d0a81a85c64b04192d2be064b1fb80063fcebcec049c1db5075cd12ab061e81ee0074d41e2d07af81c2b067b41d3306ba5ff01c3b070e4e06db41c6b070a4dbd59250e986c1078f843a2071889e41efe7ea06ce90f655298ac1077f419b747c07adc1c653a8070ecb8c19b91e2065f418b3065f002dd09413b52e40b80638df99f959cc1977662064f598d280196b0a300eacd2a7061d81ebc074c41e2907ae802e180c11221bf07d8a10ed86c10085432041f9086182c100b85450418bd068e2532dca81062fc1c9532dca811018e426f95db84a0403a33a2109f8186d07acc1d28078801eb106ff81abc7ef070b01c3e0fa775062d0186777b06cb81dea077a1ef81a207b107bc81bfc7ec064f49b4d881b2c06d8b67ae12810d9431804037f3a00f71b4076f41f6307394ba81f6937d074cc1e0196207aa41c3b070dc186d074dc1d35074ecde81a2d 0x11f9078894a593ed066ccbbc18fb6e02b50f0066e022fb066bd567a2f2065d52e19ec2ec19a30018f66aa063ddff4c61082812e206b00f84f8818caf418ac071f41c3b4701f6077fc1fa500a6325041b2c062e419fe07591ef01aa40669c1a60138063b09b9be1df41e6e079b037ae3f8954b62b054e818272e36bf07af41e6356743956043c56400192e3be3bf1f3077f01809b1bd81de442e070e0ae818a907b9819fc07589ee81aa206695cd419ea074f01aa6077a04d81fa0063f1bf0f8d4ed5a15be572d0a8153b06aa55d4306bcdd4e90ac1067908e10d89800064ac1f711f0077e5d2696f30679c1d3906a8cadc18a6077944cc3066bca854c01eb9007532704f810d0193626f1a70019293b93bb1ee077ddb2676f106394ad418a4067dc1d3d7b5069f419a0067941d3706a841dbf07b8c4c41c713b40719c1a39073d660e90ac1078f1ff819a16a93f72e327c0cbd446ab14b9800649cee0edcee41dbd075ed92b3062881ee8074f41e3507b981c33067d41d3b06bc418240718c1c61581b75071cc1c3137756c281e6735ecc1a7b065f819e3074d41a7f07b844bc1c6f3b2071941a37073cc1de11ec077d41e274a60678419ab06bb4eac50638dff49b819a03ef3f62f42e27a5218540a0418f43bb0da821805aa2a32d0a812e200ed04ac1db9075dd52af061f81ee4074e41e31))) (cond (Nat.blt j 38) (cond (Nat.blt j 36) 0x16647e017523207efd683e9884241203b150e017bf181d2172606c8457a27e912106c9c0361d10100dc852041a3f0fed858040241a6b078f41e4bcc18e27f02000782f2063848ac1fb8065c19fc1aba77d7f200fdc1dcbc418e007c981d7b079c7b27e9ac107cafb1fe9ac10699c1eef07de803b2550100ec754041afb06bfc5e419b8060fddc80225078b81c89f9ca027b3573060e85a01a6407bb91a8bb018bb077e81ef87ec06ad01aa43e0066dc192a2f47677b406be81e3c7be079f14fc192e52900193f3ef0712eb062e81d2b07bdc8901a2d075cdfac1ab3066d9d981e3907bd41b8327d081839572069a5cec19ef73d7ef72972872a00193e07b84fb8fbc88c1e2c070089f1c98ba818b9063e9ea419fa075b01829069f1ef81a2c075c9fa81ab2066d41df816607ec0e7ab069b1ce9ef41e7c2627bc233468064b1cb0bc95e15fca8c0064f4fb419f9075ac1ab506f2e9062e01a2b075c41b27077cc1ca9165222078adf981e35078cc1a6b06dcc1c67060dd747c067ddff48065b419bd004210104fc4fd81fa298cb42a04ac419bf681f3b07abcada569d0681071fa9d2d82c10d9821804861d02810019363e63e80682e2062c41a24075a9efc1e2e0699018304261298ac10085423041e2a7f47f3070f819ee072811cc1b6a07bc01d64067c01dea07bb84f01c7c3bf071c81a64 (cond (Nat.blt j 37) 0x106db0f8dadf63b25681a98542904dac042c1a3201d63069fc1f294a50ad327063d81e3507ccc9801fed0609c1aef067c9e881e7506cbc3115a41969063f4365d0a0106980042942a181d610ab325063d01f31060941aed067c1e801e7306cb41a7d079bc18227fc2b71a107c9d28c1d6523e6ad775078b5ddc2e5d8c19e676436a762068fc18fa010a42a8c9018f306d8819f8141d60069f01e6e06085fd81f30060901aec067bddfc1e7206cb1fecad9f8c6801f264a2075908f4232c06cc81f01eb42355e206795d88da5d8c1a3e761063e404294280a9323063c81f2f0608c1aeb067b9df84074fc1a7b079b418207fa07aad6a01b2f17f07c952841ee906a9c1d6307eb8a800365d5011418f83f43317e20678d5fc19be2aafea7429041b3b2004250a6320063bc1aa407f988a81fab17c239079881fe8581a787e507c881ea8079a9fd11f9695efc8101941bea06ba1ba9ff419eb73c7e107ac01b2e32809fc95fdfcd6a41c7e4a17245ac0108d095090294bfc18ee06a8c5ed5069dc1f2147d07a9d6901b2b1c1e697be238079841fe70646e973b7e007abc1b2d327d9eca5a04cb4fc01fe422800a6525041ae5067a01b2fd9ec75a041be6078a8193e73e5aa067f96c49b1dbcad4371d0a01d9ea75a05da81b34071e01a245b657557c57b00f069c41ef907f2f9063a01e6d075bc1922 0x4031d06f9c031c0a7643804029a0076432040313063c4031200b762304031000b7603040301f7c00b07fac0301fee00d066e81a7600c06a9c02c1cbc00a074ac0241d7e008078a401c1e6a00607dbc0141f3600cb9640400d180032dd90100407bc800c1f2300207fb4043d43c1b30bd337006543004192507f841f6b075d81de007ad81f715c1d7206ab81f3607aa81ea0076b10076f81dbc069e819cd0c192b08f1cde5dd08c9eedef468c1bac3ef06d90e00c07fec9b8f7e0076f42eccd41924581d7106ab41ea9076ac1f35075d46c41901827074fc1b6576406106cfc1881a7f0603b6172067d802c6c02e8cd15075c01b68381dba06407e8c80ed0648c1f69076f81eb407dbc1dbc069e01ffa26d7bf07ecc1aac07aa01daa079f81f3407ad81d74247074f81b6676373c06cf81ab2772078f05060981b6406cd037214601060859621a041a7c06cba58ae82c13b23ee061b00291075b01aa8079e82d8cc018ff0a08097b90609ddbe990c4241010d0f075a82d06a81aa607cc12b0cb81fb92ab33606cf01b62201db4781f7d00dc6500439803b6d841063ec1f61076d81eac741ff22657b7079d819f76b987db65a0443e436e0c043042f0b032a063e41f3f076d01eaa101db06c1ff02637b507ea4698b075981aa207cb12a01e7407ca81fb50be064801e322a706aa0cc9ce45dc1b38)) (cond (Nat.blt j 39) 0x5a6c1e4188eb8e9000790a1063681dc1841d940680780726c18b424f76b07cfc1826074d41ae5070843b29ce01077f01bf43ef12b3e8097904bd38c1aa97b17701e6067c41a79069ad6b86c400600644ba076066074601d41fc1c81c018418b2060901d3306fcc73ee7683f5075b52bdec81d61067c94a6152982c176807cf01ae2660567538068e01a3b06e802779372001c81f5b61f5c1cc1a41d12dc1b7f06fc41aa70608819a1069f9d9c1f3b074c41ae106fb41921071d41aab063d5ea8fd02069a52b019fe068cc19ee068d1590007306aac369c86014baa7cb42a0406da077079441b92641c1ff81d2d56221d8c1f3706af41bed0679c1a7e004310305d852f0036a1501063ac3694c60106fd0fa04e4ea03bcc61d028137d4b80e7066e14e9d0a8101406b55d4c1a81ccc68b068062981def0a1cdfe01d2753c95a643a0418f6071a9cf01f3006ad81be60076212057a4018c84c1069e81a7e066cd2cc1a79081a757390e806390f880441bc19480645827f4063cc1d2373906f8cef9cfc3e81a3a3b776000180c25006e612a06063006542307a9950a4106da81a6d4be09fc5cd81d20063c01f2a063b1de838c18e03be01d4a60a08a9bae92817b266900220ee40085074c000da47c0040660699801c1d3700607ea00141a600091818ec00847b063d00241a24008069c80301cf4 (cond (Nat.blt j 40) 0x400a52c04ef6b30029403a991410029da80006e06b0754ec0714ea0b00690700720a70a606a0a129ea44068fc1835075915a89068c483f5066d01ab100b7541041ded77907db41af306ffc1931063881c33527060c13c4de41ca53e1a8cb53a04e84e81ea01ab5001ac1a139c1bc2b42901987060c819b106ab9ddc1f6b075842064bc18e0070c5498182e1327a813306aec1c7b7a506480006e0ac07c06c06706f0650a3181d9082010fa4ef060c01d3f77506ffc19f14cee94c01a323fc854b60b05e941bf806ae018fd7a2001c01ac19c1902a41a81d41cc1e42801fc1f81e8182e074f558c393a642a041fa25715c1f6e066b01aa977207d981aec06fe01bfc7bb075a8192c072801aab0689819ea001a41941a029d38c1b01b81881cc1c41dc1f81f01e01801e81841f419c182c074ed5c1607db419ab06aa1dc41f6506bac1bf706fedee81d69064ac1c7f56167608fb01aaa069e589819ed067a4f06a941a6106ad81a253b6069901a7307e84fe0fec0067064061641c13801dc2982941981a01f41f0180182b066a81aa777007d901d3a06ba81bf656006fe83062b819265ea561070a93fd3f81ba80609ce913a0ff53a958823aa7b337806ad1e840601f1e062b4edcfb4eb41a264e412a12c12b001e81941982901829074e15b59cc1bf8062dcc101a2b76d00853150418f7080078 0x100308a069d4010e3c18a200475175ba42a0400ca0659400c1ec00cb1c18b4002541c000845900c9062cc18a40626c1f018e80700097002d206900a06400a19f0093c1a00244062009441b4021006b00706900718bfea4209040181fa800507f940101ff600407000406e00506ee40185340142d40101b000c28b20020a2cc0062241daf06b7c1b018c28c2065b81c690660600c1e8006b062074481b81aa90611018cd07ee01dae06cf81c6a06a25fc8196e7e106bc0e3f27f406a8577ee3f865d5631800e00ee0b20ef468003a97c000b5067ec00b806fd000af46c003982ac00b50719c00f2071c000f1071d400b298a653a0400ee0b07b8003b5ed800bb0ec060d800ad98a652a0400ab7e2002de16590a81002d60e590a81002d01a2b002cc1a67002882e5498007f0b3061ec00b2060f800b10609800af06b94007e5a6001d50b404f50618c00ba060fc0074067fc007306ae404f1060f8006f3b7))))))

theorem ok : empty (outer blk 41 700 42 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_case1Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 41 700 42 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1131 : CC8.value h 1131 = h 4 6 11 := CC8.value_turn h 4 6 11
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2509 : CC8.value h 2509 = h 9 12 13 := CC8.value_turn h 9 12 13
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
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
        exists_eq_left, v3038, v18]
      cases h 11 13 14 <;> cases h 0 1 2 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 13 14 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2509]
      cases h 9 12 13 <;> cases h 4 6 11 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1131]
      cases h 9 12 13 <;> cases h 4 6 11 <;> decide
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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,false),(3038,false)],[(3021,false)],[(564,false)],[(3038,false),(18,false)],[(3038,false)],[(3294,false)],[(2509,false),(1131,false)],[(2509,true)]]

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
  (cond (Nat.blt j 23) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x437258a01004f437254a010019c32e54a01004e437250a010018836e50a010018432e50a01004cc37260601004c437254601004bc3726020100e00fedc50400a100fedb50401403fb2d410028003f72d41001f81ec03b72c4100400edca704000000df0403b72941001d003b6e9c1001c803b6e8c1001cc0372e941001c40372e8c10021000f506e00dcb950400f300dcb900400f100dca970400ef00dca950400ed00dc9840400eb00dc9820400e900dc9760400e700dc9740406003261c4101600a98750400e100dc9660400bf00dc9640400bd00dc9620402c02a6194100b00c9765040240325d841001a40361d8410019c0321d8410019440098765040063000001f040261d8c100000033c100edb53040000009f040372d54100298037255810029003725501016008765504050021d94c1001f803725101001ec03ed9141001e403ad9141001dc02e991c1001d402e591c1001cc02e59081001c402e19081001bc02dd900100000003c1008764504006a00b654104006800b643504006600b642504006400b64230407802d0c94101c00a4325040680250c9410180094323040580210c9410140084321040480190c9410100064323040380190c84100c0054325040280150c8c100800543210402802d9054100800b641304000000af04010c84c100300b640304000000ff0400003bc1 0x4026efb4321904026ceb4321904026afa43219040268ea43219040266ca43219040264ba43219040262f943219040260e94321904023eb94321904023ca94321904023a984321904023823cb643219040236f543219040234e543219040232b54321904023095432190401ac134fedcb090401a7fedba090401a8130edcba090401e11a0a9876090401a412cedcb5090401bd17c98765090401a0128edcb409040224feb640904017cfdcb20904017a122edcb209040175edba209040173edb42090401f6fe432090401f4fb432090401f2eb432090401f0ea432090401ee1f2b6432090401ecf5432090401eae5432090401e8b5432090401e69543209040162fdcb1090401600e8edcb1090400e6edca1090400e4edc51090401e0b643109040135edb21090401bcb6421090401b6f4321090401b4e4321090401b2b4321090401b0a4321090401ae94321090401ac54321090401af0fdc9880401ad0dc98580401ab0dc97580400b40db97580400b30cb97580401a50dc96580400af0cb96580401a10dc984804017f0dc97480400a90cb974804017b0dc96480401790dc95480400a30cb95480401750dc98380401730dc973804007c0db973804007b0cb973804016d0dc963804016b0dc95380401690dc94380400730cb94380401650dc98280401630dc972804006d0cb972804013f) (cond (Nat.blt j 3) 0x100be8a8bb72d524100a83b729524100bc2a61d524100baea619524100cb4bb261d9524100cacbaaa61d8e4100ba2a61d4e4100c9cb9a61d94e4100ba89cbfb72ca4100ba3f72e8a4100b989bbb72e8a4100bfcafaa61d8a4100b889abb72d4a4100aeaa61d4a4100be4ae261d94a4100af0993b72d0a4100ad2a61d0a4100cfbfad90a4100ab6a6190a4100bbcaba61d90a4100abfb6d50a4100aaa61d50a4100aa2a61cca4100a8ea618ca4100b94a9261d8ca4100a8a61d4ca4100ca3fad0ca4100c98a9372d0ca4100c93ae90ca4100c8bb650ca4100c83b250ca4100bfbee50ca4100bf3ae50ca4100beaea50ca4100be2a610ca4100bdaa5d0ca4100bd09b261d0ca4100bc8bdbed90ca4100bc0bd3ad90ca4100bbae990ca4100bb2e590ca4100baaa590ca4100ba08f66190ca4100b989fe1d90ca4100b93f950ca4100b8bad50ca4100b82e950ca4100afbe550ca4100af2e550ca4100aeaa550ca4100ae26150ca4100ada1d50ca4100ad2d950ca4100aca9950ca41008b86dbfb72c641008b06d3b72e864100994892a61d8641008a06c3b72d464100882a61d4641008906b3b72d064100aa3fad90641007dea6190641008e47e261d8c641007f3f72c8641007e868bb72c8641007d7b6d48641007c261d48641009ebed908641009e3ad908641007aa61cc864100796618c8641 (cond (Nat.blt j 4) 0x1012b90cae86c1012c190ad46c1012a90cad46c1012a10cad06c1012a990ec86c1012a192e8868100fea61e886c100fe21ca546c100fce18a546c1011f10ca546c100fca1ce506c100fb618e506c100fae18a506c1010b4fb21da486c100faa1ce486c100f9618e486c100f9a1e59068100f921e58c68100f8a1e54c68100f821e50c68100efa1e58868100ef21e54868100eea1e50868100ee21e4c868100fddda10868100fd5da0c8681010e90c9486c1010e10cb2c2c1010e990ae82c1010d10cae82c1010d9906e82c1010d190ad42c1010b90cad42c1010c1906d42c1010b9906c82c1010b190ec42c1010990cac42c100df261e902c100dea61e882c100de261e842c100edcdda1da482c100dc618e482c100eccdca1da442c100dc21e55028100dba1e54828100db21e54428100fc90c9442c100db8bdbfb72ea4100bd3fb71da4100e97aea1da4100e8cd8bae61da4100e84d832a61da4100d90bb3fb72d64100babfb72964100ba3fb71964100b9bb729964100b93b71d964100ccfb65d964100cc7b25d964100cbfae5d964100cb6ea5d964100db76a1d964100daeea1d964100da4ca2e61d964100cb0ad3fb72d24100c9ffb6e924100ca0ac3b72e924100c98abbb72dd24100ab3fb71924100ea0c88aabb72d924100cecbeae61d924100ce4be2a61d924100a93fb715241 0x10179dd7725281015e61db2d2c1013bea32e5281013b69f2e5281013ae9b2e5281013a61b2e52810139ddb2e528101396172e52810138dd72e528101385972e52810159e1dad52c1015961daa52c10148a61e992c1015854821da552c1014912b372f90ec1016a617724e81007fea32d8e81013e261e98ec1013da61e90ec1014d53d21da54ec1013ca1d254ec1014c53c21da50ec1013ba1e594e81013b21e590e81013a5da590e81013a21e550e810138e1a550e8101495da150e81011c372bacac1015a150facac1013911b372fa8ac1015a2d93a8ac10159ad9394ac101595d3724a810158d53724a81015860f724a81014fd4f724a81014e250f2cac10119e132e4a8101195d32e4a810118d932e4a8101185532e4a81010fd4b90f2e4a81006a64f2d8a81014a94b990ee8ac1014a210ee4ac1012fe1dad4ac10149250ed4ac10148949990ed4ac10148250ed0ac1011da61e98ac1013f1d0e98ac1011ca61e90ac1012c51c21da54ac1011ba1d254ac1011a619254ac1011aa1ce54ac10119618e54ac1013ba10e54ac1013b1d0e54ac1013a990e54ac1012851821da50ac1010fa1ce50ac1010e618e50ac1010ea1e590a81010e21e550a81010da1e58ca81010d21e54ca81011cdda150a81012e150dd8ac1012d90d94ca81012d10cb2c6c100f8e572e4681012d190ae86c1))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x15feedcfa6b04006edcfeb6a0406ad87fea6a040669d97ec6b0405f6dc7eb6b040665d97eb6b040663c97eb6b0406a3d87eb6b0405eedc7ea6b04063dd97ea6b04067dd87ea6b04067b87eca6a0405e6dceba6a040677a87db6b040675a87d96b04063197dca6a04067187dca6a04066f87dba6a0406b9a7dc96a0406b766b87dc96a0405e066987db96a04066787da96a040329665a87cb6b040096a403148002d4840294b00254dc02159801d5dc0195e80156ec0116f000d6c4032e618100bed8dd7da61f2dac1018d61f2e9a81016aea32e5a81016a69f2e5a810169d8be1f2e5a81018b61f2a5a81018ad7aa61ee9ac1017bb72ff96c1015d3b73ed6c1015cb72bad6c10188e1dbad6c1018861db6d6c1019aea3725681019a69b7256810199ddb725681015c31f6e5681015ba9b6e5681015b1db6e5681016e32f6a5681017c61db2d6c10159ea32e5681015969f2e56810158e1f2e5681015869b2e5681014fe5b2e5681014f61b2e5681014eddb2e568100a969f2d968100a8e5f2d968100a861f2d9681016ee1daa56c1015e261e996c1015f372ff92c10148bb73ed2c1015e372fe92c1017f3adbd52c1013f372bad2c1015bf6d7ad2c1015c13e372fa92c1013db71fa92c1013d371ba92c1015a93cb72f952c1017b95976db952c1017b69b725281017addb725281017a617725281 (cond (Nat.blt j 7) 0x10a7630805a6c6ac7ffae58c24151513e6d661c5cce8046578371d920100654300469d3d4012e63e63c2286c02590c414e32f9139eb95329043721d2012335807224283f263e2c1e45f9cec1ad2c12f01b02a1d0e012488d606da76fe5b0548119802e548c12b3181bc1c0281ce5486810c1c4bf09981cff9484241001dfb259064107a078008c08d01d538006f93ff1210707324a722b0097653045d01cbae550241eb954190509019504201167061eb94109043721ce0100a76340429d8c601321316540a0429cc42010002550dc147b1ef1bb0a764380429d0c2012ab436520a07b25482410001d90d814f11f90076431047a11d002e551411b513f00a6434042990c6010a6543804298c420195431090401d59460b500fa7640560fa7648043e9942011ee1be12246600c95450403e00bb000006f04ea57d506f200eb965051991c8025d0c411e90fa743804ea76cb5b052d4fecf8c3be9d2d4ac1282a590e011e9a96b52b042a1cc6010a8732805ce588681739642a05bd8ab3ad88424107421080403b100cb96005b8d0e06f03e9d8e01a76b54b0402e55041c96e54b07ae59064146b0764108069ed50e81fe54109043e9cc601739541a0406a60a0dcbfeab04062cedcfbab04007cdcfebaa0400a5edfc98a040078dcfeb7a040076dcfba7a040074dc7fe6b040620edcfb6b040 0x1075321805ae001be7771bf1e006f0ae00fdca5043729da010dca73805e8800000bc17e84ef0fda98807b6a5524123f00ca87004372a1e0100a8732043fb21e01eca865904900cb952048c4895ef01a8371d8a010a50a976a854a04f954b4b856854f437150e0127a76a842a05daa10e815fc0689842109041a46325006c86ac3982d02d7ae550a41b95eb4b054d82d019508201065421804ae02cfae508241369367281d884201073210804edd784c99506810dc8628041d8c82010a86328061b2d0e81c86e43b048a58c401a4216540a07ad0842410a862180470dc863804cf81d8c860166d321540b06e5790ec10a9532804017486cb42a0721b90ac11fdfe4210904072973700cb97604032a5d8100cba700520b40c2e29dae56c1479480724402c8189ead480371d0e01387a46fc371d860174df93989e93d88d882600a754380429d50a015e006321080655084241eb921090429d086012b8011f52addb8371d4a010dc7538055c52fc194842010653218058e406f61643fe3c032ea4010a307700b9543041901953a11a01989b06b019c1a41a81a0da81ac1b001651621610fec98805ba5b903fb69a010feda78043fb6a2010feba98043fae9e010feba88043fb29a010feca7804036a6041077427000004f051e11a90a0ff83fae62016f506f319bd98448c815db938c198371d8e01)) (cond (Nat.blt j 9) 0x49e49e09d09c89d49c42d403f6e9c10a10619c79818c18a81b85fd06262900954330590a21b607654380418396c4fd6c55ddf13a65c0a40ea5c5ec29c9ec8ffae990641064eba621904032991411e798a653a04bce60e98ac1985a62b04fcfb29042410872108065ca906c1083210804214842017b06a0327641a054c9906c1527641a0419421cc820108753280432dd4a0198a752a07ae9d4e41b75e43b04795bb43e8b95d72d0e81015841bcd8cdb41cc7009883fd4981e8053b2611ac17e5ef4f512800ba98304032a604153d1200feca88041a8333e36806e96cba4a0405362382352322342311a7061a56f8d8848c5e57aa62990e81682e54e5fec03ae514106098032dd9c113b0873218048e9aeba642906e9ba92c1eba654907ae98ca41327640a041d908601ea421090662994a812ae985a63b04214c82010a9973a42b05485902c10875218054dd90a8173e0cb753806629d4e8100eb97506dd790ac1eca7529042a803729d012a40ba75cb42a0401fb6786f06ec321760b04c84321cca01222eba640906e9b90ec1321640b066298ca81007bc7e003f6e9417e47e07226f81e64800000fc1135000005f05f802f93d82e4036a58415ab00fda84041d90c20100fda64043f61ce010fd875804bc94b9483ae90c24165dba4a043f594a010fd653806a5948641a965329041d484201 (cond (Nat.blt j 10) 0x1007643004021d0d014223ee2210776b4060886d5fa9d89c901bf6a7952c1007632604bf059c6ec6ec9510907b2a5464100b9513055fe1ea552816e616713272013516f3ce00bb53cd3c4f165131144d0e00bc0b94bb0fe81944c87203f07e419641e13f206f6ac12c2818f31ad16e0622f61b57c576862a2fe00b950304795aa51f54a72a7952c116b1e6c86e54b050a4a0bc130404b4c01798ba01adaa0fd9e237062c037190e010600dc8728043721c601076431804490372a6201063aaa72d528138b16386cb54a042a190e0112712436087a943a061ea50a81eca950907b2a54a41439521a05086542c1302b5932d4a81013a91abb248424100c9525040064b46a8eed80763108043718c601431520b058f2d4a81eb9520907ad4842414ed010d484281123eb95219050f002a41bae58ca416687e42bc96cb54a0402a12b42f20cae999802a72a05b53a11ad2b32f11e85ad2b96391edb96e54b047ebae590a416631fa0764208065ad50e811fafe54209042a58ca01739542a043dc1b402a32a027f27927b27c278379062d95e5ebc03ae55410bb0aa1be0ab061881905a058c18ba0096541041902b18f403ad5141062bdea0eb86f41806882b98b8a889981981a8906c2e16590a81839642a050e87bca2fc35140e3d46b04937e05d8556078eca753905907a7251322fd68027057627c 0x100d8cd85a8c6f19a4197e661064ac5d019760f4ba6e64b06e9bad2c11350f36e32ba0f53e70f60f74e9311a7ae9042410fa0fb0f80fc77a0fd0fe0f90ff120121062a14dd9068154214c4201107ecba0b9003f99141121fe4310904033812050f8dfac066e1e006488196d12f311804d84ac033636133a3393371fe17a608a58f58bcdb45a49f4196c16a0648448c88803ae91416ba12312c00eba650661690ec143e0fda438044b83a4eec3f6996016ea00654310421d50e01120eda642907b699064113a0b12a9eba420907b6904241983a42b0661690ac14b80c03b25d41061cc18630e41270e30fc13200cacc9c41270e80e40ec7640e7eca7549044903a44b87983bb1d790ec13b07b800c9cc903f83884944b86a8214c8601125127eda75290403729d811e2c75e42b044a46c0eac032a2ff3261631e70af060d02a05999a059ca065e1b81ae037219201266064e0cc52f47ec5ac8d7b6a54a41ec9521905ac7b218ca41550d948681165074310804ca0c59482810a86318040063d4c84bd8bf4182d1be5e5060c47fbb6a5964107642e065d07c50881fdaf04f1a0648cfd8182a22912c42a0756171621c5f81bd10720feb62804a9cc9551e451ddd8e4cb51621b50b047d1ae14e12b081f617bc86e52b0403b21941178c64e52b044f83a84ede6802fa2f6060990a0196e1eb3fc)))) (cond (Nat.blt j 17) (cond (Nat.blt j 14) (cond (Nat.blt j 12) 0x49cdb8419ba1436a54a010b627123c6b81f127ba86cb5b047d803b2a1411ff00ecc9d99fc7bccb43b4af0e064b49c19dda849ec30076322048c0bdc18a44e0148e09dc03b13ae27467d32b064ac9b99d59fc9e4192926d53f0c9d88dcbc4edc2c5acc2188012e92f848803ac32927267b1ef1eb0e967d2770649c192926b066cbb2a552411f10ae18300eb4ea89a9a1cfbc398ad8867b2756b71e9247f05f08ac7e463272700e70ad67900da98605db6a56811eb0da8738052d0488ec0eb89bc36a18e010ea53700197c3a837d265559d89c035d90e013e96b11f61f30076434042fc010c84412231740f7643805dbfad6813bf5599c18b32a02803b2e801eba9659043dcb8d2bc025908c1ed9642907aea50a41065802d13a88c04064c81f82ccf8836a486010da943804ea87202f89d00370000007f05db2a56810ca92180432a50e01eba952906ea794ac10b726d0e33a30b900db0dc0db4da85f0ac05f5a819c84e88d419a7199a851731f20c737617613e2cc1601610ed1631ef1651664c5a419c18a416a16b06216c088a8bd8bc9016f1f900da05c41a4fcc7e0036e67017e064e85eda80fc06a44f8dd09d11c84c06881936061c061a70dc653804036836c17866e0c76438042a05ecaac8c04d4193717814dc49c43721d60146e12c6aa17e064c8186c1a465cba4a0468437194a01 (cond (Nat.blt j 13) 0x419b26f22ec281f9199d89b2bb1750ab06232d71d46007f0a3065f8b85cb81a2700eba8305ad419003b2a1c126313f5ae274142709b401d86ef2e907b46373f2b81725ad273065e4197b2bd0a852f061ac18432a50a010da94280419b30ff00fe8025509c1eb94219054a819384e25fe279128060a9aa09c403fb3f7066a4fc8fe419752b86bf066ddba4b8c2899725067f81a307634f17a52a154329d0e01476708e403aea14168bec8ec9908f51b419f82a623e2e26235af76b4ff7772ad067f80329d48114190842012a7060ec18350cb843804a2fae1086412c8f4006688fa81ed24ea391c166fe2a65640dc430804526256123ae95430905ee2e9fa56c1ba8e95b04623600f988e7a5084241068dae9fa52c1ba8e94b0432e9da012340019be065e0fa8f9c19621c19642a76b82b22a607121bd0b9c19ed2f3064067790b10981a0e53ae9d96410690cba7380440ca8faea552416e946342d248a08a4823201ab018fa13c4f40019733e23e5066e4f84b881b1accab4193f2a2064f43fb662012a000cba9505775094ffc18018473418cc95e067981a35062d44e3950842412600f9224ba9e54b055bc8f83d43fbaea196410cba878050ec3fbaea5424112100ec82dee5790ac10054211049810b95068143a00eb54706572d0a8123300edccc49e9a8c7dd13f9064c49d19eda949fc192f 0x116b16e16c16d001a6246a4655ea7a84b437006af1f8018b406ae8dad8897f82a5486015f9065d418710a7321804af8dbc1932fb52109069db6d6c10a842180725bed6c13273e4062e11e03b610e01521cb0b0613714a81001a384600699dfe84f12d84361feb965907fae54a41069c57d80067bd1850f43a01fdcbddc5dfc19bb066e4bf4ca4bf8485c9419fd401aaf32f069edfe5fddfbdecc02dd8c8132d069c403add94137cdafeb6a052c803ae1941dafeb7a041a6b4647fe0feb87804369d92015ee32c4601ab1a77e42ff1361371380da631807b298ca4112e9fadac10e200ba8700459400feba6804eb9f90372992010080840d4a01a404312f33ab066acbb9bd5bfcbe4193d2bb2b726b01db8b9c62f36fc6fe2f86f6064d8685788c916e0de44069d025260c042f3a92f26fb26f26b169066a4bb1bcdbf4bddce41a322b52f426a07c2720a227027a010ac2a0cdc2a442f16fa26a3a81686fc2f60669819a82ea12e0a30a40b30a507e53853c2ac061e06945850d0bcc042442a5bd0ce9cbc1be49b5becbd419a50669cba51484b53b428836a10e010019b96f92f30668c19a52e70b20697694401d90c813330a4061eda7659051acb80369d0e011790c1a802a1d081116bcdc00067e8c0a0468748c8c8c2b4299bd0bb9bb0193a4a2eba951905f17b533145d02a189c58c0424)) (cond (Nat.blt j 15) 0x1ba9532905be4288edc186f061ec6f41b330608c18776790680620631e11e21e306786cb53a041d94c6c82c10659404be294f98f9ff14a0ed0f905a5fd0687a963a061ea592813b067406193eea54a410650dca948050d8006ac4591e94eeaa5b2d6c1fba965904372a5e01432001aad0699d2c12d41d98d5fcd3fceec7c5506af05803dc186f1b186cba5a041ae906191206c98182a063f81b240787a63b52f40fa4df00a985605066b6676f1663066fc37210e01feb52190418b906a327c86eb5b0725bad6c13b6ba521090419780682f40696ee103f9b701a9d00da85304dc3b63ed6c1064813801a81ac1b000eca87804bbbb2bed6c142594ca52a0613294a813f63b252810d842180404a4068d8f060f81ab9060d003ee194112e0e50e900fba850418d889f813b0de018301be00dc872045f41a75765060f41af37737e306aa0b86ea548641ba95209045fc68111a141ad4f8eea58ca41387345ecc0da9648043b6ea18ca41060c8b803618c601d8eb96a04fd83fb61e010019fe33b1b67aea95cb2b0404765d7d9ed1380db018247aa368069f418301724ec060f019a4069a9ce818327687b80ca9548041a2d2b90e500a86440436a19201daeb98a04914cd403729c013b500a764404df829d0c6016e916f064bc4011b8182816a06b8018e206181e9254b2c2c1952cb1b0618f2cac1 (cond (Nat.blt j 16) 0x13fe014e85881ba26640fe06a9bfae552415a343f6e96e306a8c182b0619c187b3af3ae325532c6c1ed9541906552d06c1067d81932200194c8010659ee54c86411b00e3954b10b04c99502813f50a73208069f654e8100ea0ea5eacea8052e57800dc87405ffc183b4313a40a76328051c02f0fbc2ec36a18a01862cb1b05cd819ea941b10b04052806ae94b018d02681b316a455c90b898c99097f4060d945402a550c11c1c8032a618134182e00ca862045add37b0658cdf0df94a86b43b055066d16c005fd6e56352f6065ced5084241378014855ac8f03721c201060b86adeaaa572d2c130197f063ec187b4db944375521b40b04df21b2d4a815c0373532b41b04a70006ab15e86944f150d86438061b2e92810bc060981ab086ca94a04187f621731321b295281062e18a2ea550241ba9541904c3f836aba9410904193136a36c0d8632805bf21b294e8186ca43a048f6e94c824157beb4310905ad2a56d0ec101fd148a1e950281feb540904070d9e1b294a810d8621804006af81a784e14e60aa1711287b23e706bb41b36064c018a06661e20609135300662223ec3bc48906e14b3d1119e9c919d9558cf361bad6c14fb6019af00d864405e0600138d98c182152d1ff16e06cd4f3b90880666f9563061c418250640651e31e51e401389988182052c062141a87f85b5fd9ab8e562 0x16b60b10168d691d5ed4a97330a4060bcaf9cb41aed06bbc59c18b106ea88b9cfed8659042f9a647c8e766281a91852d84a42e56327eb5fe4b05bfd29418fbfeb410905aaaa5ad0ec13f8421068ac45658ad06c11cfcf25790ec1420763021ea58a810ca962804ef81b32015e41bed06e802d578d1fdca42d1a9cad1c8c1ae313d6736ab0771f82f13f23fb06b8763b25a81068b81828069bbfad442412a73ec77d962b51b041ab60fd20057506df02c42c16fd1eda8cac01d84e487ff7370ac2ed2b506cf41aaf2af28af43f021908601feb950907fae54641632951b04f9fd50842412b7eb9f54b041abf015b81b750aa5b82aa132061f1642d0f50a5feb54190658ed4ac13e306a98f8a5b2d4a813e97a7015a84b96d01adfdbfad4824106d46f6f92a40a4061dcaa8fa5bdd8ccaa419c28103e7015a15a403b661015b146d6f76f16cec0a887c81ab31c1ab10a2061d41b6e06f6f52a7065205bcee81baf6710605e71f306bfceac6dc6066ec1939060ed39e5532c2c13f257ed2c10cef0eecf8fed0842413e43eb00ef0ef419f13be015881b691ed06ab802ea55c15ab4676f127c07c0696ef2a17c5a41ba966b69785bad53aa1ed06be4e946c4186f009542504ec8490862a1c01084041b9541090423e03b8068b913b93be066f81881840060bc19bb321650b05bb83d46e29f618e810ea))) (cond (Nat.blt j 20) (cond (Nat.blt j 18) 0x106ac0946f6b00ac2a333c081ab406ec10f8ce89a8cec0063fcc37938026b5613c18e6017dca890dd2dbeea55241122063f19805d8cc4417e081ae64797bc12a017d419374b046a0095215041c9fe11b000639d5bc3d4cc405f227d474071caea50864112c6ff0076324051a46d018bc071981aac060e01aaa06b981aa806a980255084162a5ad52c14636a40a0ba9f54b04db4263706b32c16d138175569017b01a680679018a8061821f2d0e81466285ac3e81b33173172076001be2063a17a89d418b623d0a97328051ad18832d8ca014e94ee0d8732804021cc9015f26305b600b9637041a61066f418eb062841839932b50b052a0906ae81a7c37867a97cb43a065b2d0e8106c98d89ca58c6812e6631b50b047087310806a4ed46c1009731304006ed12f499cceaa6d50e8133b0da932804afc05b92642eb5819b1061a588dbad2fc05b84304396ec06ab8186842d55ef005b25b717b06c8deec1998852f5d9cbc9dac1b21062a446e90b50619ea32d5281fc95109046b94d45911e007e006bf9ee1e9002e50441066bc5dc1aff0620629418e14f1192dd8a150681fc9410906a172d2c153076da85a051c84f805aa06be01afafb95419041dbb7ee6281069b11bc02e440c10609c4ea0ca442c1a8cb43a0436a0ca010040a9060ddae40062d08c48c8032a5081ba95109042c818344a8 (cond (Nat.blt j 19) 0x1005320305d4e8019881a5aa1a374068e819a44e46a2067064984dd6987c8b4fd0734b71dab07881ad2ec1970071a47a81ab6068d16062b018f27745a012b566941cb0b04186d4b90630852b14bb0ff0646e700bac192c1ab2ec5bcfba951904063e6a4370068d8367e0bc4b6061a82a022ea0b90a657c00ba01bf50b74a16bd001bee63c6a61bc00cb944041a37064bc02e504c1952b41b0478418650b74b1018e0da81a306a237406c99cd0506ae2546d02c150014840c195cb32a041873018c000c840c19832109041b221f60e106490af4c009531404014c8441005310306e54842410ab951cb0b041e43ea54a016ac06a8003f2a5c14ee0fca878046e428828c062548e063b5066966f0fe4ab1ed063ee0ca546c1060b81b6839aa0ad01be046c31ce83c139c192e56c1b8241af80c282572d0e810a04ac1b64aa4ea0e2069ec062306bd1c881aa6063e802e500c1321b40b0539e086502c1a8cb32a046c436a086010188066a014ab01bb84640709c76662447324bf064989c11e99a868114794753018241a80ed8628051dc1a73063cc2f418696a586dc43a0405fd0d9f431d8ca012a806ed11811f8182206cf04dc572a351d47801c232a706ad81af206ad01ab24716b20ae060811d0426c33c33d011f4182106cec4d847290d7632805980b4731be07084a94406372c06bc01ab2 0x41aa806a88300dca8505ca53ed49c00ca8548053feea3e56c163601acdaecd9018e7ba9210905f895c07cccdc1cf1069995a01a607ae7b227c066a81cbd06f57a281d2e06a901aa2069f15b432e15201eb8f95b0418fa14a4499436a152017214f9071b4035d510174ca92a04301ac818207fe0d74218048835fae1281060a806af6aa6b10678dee41ba356b073dc9cc19bd4fa7e525dfddf419437214e0127fae48641853b92b05ffb5fae16814fe4f9f9421090432e10a01eb8f94b040073bc19b5072b01a2d6b5fae56814f97019f601a98780185ed5ebc4fc1a2500d9645041c6a00dc76004c89df4036551410728dea01cec0095327041ce9265065cc19af072981a675b500b9525053aded81ae40689002e480c100b9213054c83cc1b24feb2109050513c019ed854cb2b07153acac1475fb2168100ec75507b3ee62810fec7680401b148bd4c85e8019fe76c770072f9df08e81968066901c7b6ee76276ca94a07fae54e41068e81ab8067e01c2c0654308041950c6017a80a63218054943992d650ec42c1943b20b04381692e5084241caeb98a041b2d06bcd38250f2c6c1066f1ca1c9835d50e010fed768054b35fb296811f8a54cb2b04036a15010da5438040072e419a72f04be4e713a06c07606a6ab6a5064a41b9d377068f56a47d4e5204ba284207987e81b25952b10b0418e0)) (cond (Nat.blt j 21) 0x41b7b068f43b5d0e01061c1f883b5d86010ed7628041932541bf819780196a753c92b04186b061a418650ed75380653b60e817e1081ae7635060dc2d1efd5d0d06194f001b74921cb0b0418290759c700fe942041d7fa4842415705b406184776b1018332e153a4ac100ed8560406f46fa7f406b901abe7de76653856401bcdbe5fcc03e551410c1d6e06b896b5d5af71d90029d510156176553501bc41820068b01860074f8182c5a87b476400ed854043b614e010ed5438043b54c201ba853090418355640a453f4d045266d01badbc01ae27fa07590bf96901b3806cd01b3006d888fd891f8018265a2842cb1b04d73d44e3d066b001ca06ef6e96f06e86ee0aa7f822936d7b01e25a6379330069d9f90cd1fa1ff81d622b2067f01a301a8069b81ac1cb407906c0dc7608055f94d81975065c418fb069216a0bed6841b3506cc41b2d06cfcbf08f1ef4182357f0a30667bb2e6150864173a0dc8528054f430a206cfe10b2c2c130928b66600191ffeb91090614ae46c1001c786e76e1063d0884288d95f81fc06801a660650739d5f81cff069d15d8dc4ca01a6e7bc32c074b819b8067d019fa06ee81d802994d01729344ebee484241069a018327b41d4dc18ac5775326ea16e52c17311432a10a010dca85806ea3e52c163c01afc37a34fd52b01ae1af9ee15cc18305755297a4 (cond (Nat.blt j 22) 0x14b74af4b301da8aa818694ac06706b94fea10e486c106680d9d2ec6e52f4bc1fb8be96c81d26012e0c841bd2f0197f4ba001d677a62a7075cd6b12b49d0ef0aa0bd01aa26e84aa5b02f67ec01d94a9818654a857b071e41b3532f06ab41bb906ca418a500e85420403fad54100fe85505e8003ad50810fe87380550ec42c1543b21b041c240e85ff5ba2f9063d0073c32706afdfe5f9c64003950cc106c8002d50c41e4fb53a0403fad5c101cfc1cf073e068c8e2e607595612406a8802e508c1063ed6f9eccdf81a23073ec1b3912406ef44e41ab33213e837f068bc1a6b6af009540304025504c1223069856c9e951dd98418f72f45b16625b967f065dcbaea5ad0ac15fd2e93b63aa1658ed0ac12e027323da86b42b048ecdf819767b8a95b42b04027a0ca9638055e41ced01cd1cb5cc04069e01d7606cc01db27ea060b818664b163a16e00d873405df53ac360c8601764192c400738c1ce273272a72d06894dc819f7073bc036e5d81069d01d7206cb01dae06ec01db37e60f620eec19fc068f8036e1c0100dc87005de01a347606a0060881aec4ab6a3061812b5a960e550a815a44e34fa217640a052b42a5c86010718e5ed50a81001cbb0e5060cc20ef069b418ab001cba7283b336a2630e43a7060c81ab07fe36e075841ab6060881d70068d81a3c7ea2a81fc5e06cac003b61d01 0x5ee18c8b632c51b041c27832941b058cad46c1269f718e81ec6f54b0418b767ada8ec6b048bc07b54f0066dccd4cf42b41967636078acde41aa7061fea1ad52c1d86e54b050bc56290a72108049881bfe00a7324069f658e8126267333f0029cdcc9cc98098407ae064f8298196062f2e9076d5fe0ff93a53bc193c4ee2ac01e9deb4193d0a5064fd8b818cba018a76ba00a7653051890dc1cbc26c076cc1b760dc85480403219441078807075881d60069b10d832990e0115fccca4aa93941a350679c89ccc41a692f17250699c5a938c1d3eea54241fba52090593294a812365795fc2374ed1ba3ac01e94da50c0b80187f43b431101935062cc1f41937626072d418c1c2106df41ae306aac1a614bb4b71b807022c77923a23532d5fb2c65782364ec201cf762c2372bf32c01e9019342bf062c81f01936625061f81cb406236842f5e44e25e838182487a643a04b9ffaea5641009632504a06ff41b7906afc1a3d4b74b32362317ad7735f74bd4bc329621950b061e988681155c9399086d42c14e1625a6cb42a052d0adf63b29a81001929a64b52b04a8b63ae9a8101de0acc18a65aa5b2d2c12bb7f70649c1bc19295f8061c4fd4035d94c17e02f64b24b1066d07d0bf81bea06da01a36a95cb0b06a572c6c14ae2245ea333152f0cbbb5bed6c17a70ed64380593714a8100186a56326e))))) (cond (Nat.blt j 34) (cond (Nat.blt j 28) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x15e51240b20da7218069f2d0a810018386f00feda3805fc441200ae0a87218061f2d0a81019f428c842012b2a3d962a040077f41827060941821360063fd8d5e3dcac186f06b841b2b06ff41ca10cb8738042e818bc0fc06de94c1c952bc8dd6ac65296e87e86fc76d661d2d46c10a83208042a0c8601327410a056e01a7601ffc1820066fdc94186906aed1801b3d060ac1e30065f41bf7071ec3dcf8d2a81aeb071f4b312a1daaa52d46c15b95eb072d18cad42c12e20629f67ad8e815b0729641a041a71004310104ca5042810d93108048fc8ec0077bdfddbf4186106cd41823078a0197506acc1bef071cccc83bc1b6d5234a206b8dbe01e37441a69067b5cf4010c804173d5b1281ae46ba4fb0da97280436a5ce0147d009732106a52d4ac1a93b52b05ce5086810da9318048c4c650828101fa5b9402a1cd01734065e0c5d082817380a83108053c60e5886810018e2323063d9c6c1b260d6ec1976964b52b054a1fbc069906ef81c62065d829021fc078a819be06963c01f9df99f95f88c801ec18f365806a8509b65b952c1076a93f81cf406ef13d81c604fa06ba81b2207788032ea001065cc18bd0a10bb071841dea07694b913f81a71067941ca73d491fac1df4964b51b049ddcdc1cfc941b50b05cd03fb25e0114a96086542c1062378a8cb42a04f1be6a1eda8659040 0x4a6a74f5522337076941c610ed16f06fb41bb92e9241c37133fb543090550ec82c1b543109041d3400fba55041cf95e042812872e4bd666864cb2b05bcc1aa4638521a046ea172a4a811c6078a0b00186f3aa065a53b4b841d7f51da41bad062e5dd4197d1f05ac0054315059f81d7c06ec13e57981da82d6b9bbc4807c402e48541071cc67284b71b666095ca92a06192a4ac10788c6a85cb2b04ad50e148681462001863075e1d881ba6075d8ff4fa41d283f486a954a04af41dff0dca8680610e442c12b043e001df624dfd3bd2981e6b5a50feea196413a94a90638c0061881ba4075c8711bf5cf01ba0079a4df568d2c8da818ac3e2426425064f15fc4e81bb86a20f72fa00eb525056c07956ba58ec86c13e73e806dd9ef15f9a90fa818e001ce41b7d4234eafb9521904eb803eea5410f200183c060f418600f2377064d99b1da43e84d01cba067981d5d881868062981e6d072e01c3406de81af8066e8bc51f41d7a075d81996e58be50ad42c15de8418690da963806592d42c107807600c964105eac1df07ad6f90781d7cd895e849cc1cee06ab0bf41b260a25ec6fcda7ec6b05594369cca0172a941a069f2d0e810dca728040077901e2a060c9ce0187c06bb81c2a072b8fd9ccc183e3f436d73f0f04bd47406c917a873e142e5604ad73a942a041b216700cba838060ea50a81) (cond (Nat.blt j 26) 0x100ba947041c263b04a806fc81e7c5704241aeba95429041dff735736feb420906e9084241065b657290a810019002150c814b706277d06f906d81c3407b954b94e9eb9542090450758dea84cb2b0418fc638420a0435d8c20101d77806efc1ee052953506f9de2681771b1070bd4954b20b041aea625318540a050c6c82c10da831804cb40062d01bf660a9c019484812346036150e0145dc41bb8063f0e991d8de85c0fb41ba406f801d3007ae5a063b91854893fdcc905b50a86308040194c0010def5fd1181dcc1d2406f99172336d1c03ed5141064d4742414006ef01bfa1cf720721069d81d3836b0a76218069db6d2c136876f060b01d20064c83b618e01421cb0b061b710a810018a8062a4c76706eb818f27ae06ed81d2e06ef802d080c1921b20b0654ec82c14e67686f7316420a041ab419eb8dd400629119c736b06dd50c880a854380418be17a06fe18e150a81954cb2b041d2606ed8889385d8c1b26ed95429069db656c176c00187d17506fcc1ea2063d418ed76a371001876061f05d01bf207a841c660f200c87510420718418f3062f5da00061e81ef017206fc0ed50f81b6c06ef01ea1076a81da8065d1e9d6dd4c01b3e7d0f5dd01bb87be42a100372a0014284e973c5ba073b41c6b06ebd0b50b8015080c17335f512c1dbe40061c418770769dc77106ed4ec819715b4 (cond (Nat.blt j 27) 0x5c06b85d0019260aa7e5070b019704a607cb55d8c4ae1e455a37706080a9c182c4ea3ee060e87f81c7c06fe01c342f90a8521805028aabb6150a41071c81daa074a802d480c107e954b21b041b320609a506c82c10c1b2b060a435d8c6014bb3727e34af001bf1071841f260086537055e98852b5881f841828a7d853a040070f8280b2ef06a7bb4e03e4060c07d01bee070a9db9dbdb2af066a81ab606ae81c15e12dd2adefc028f07f1b9070f47ccf9c1bed070a41c31853cb2b049fddb1db4636ffed854906e57ed2c10bb0d8521805eca172d0a813b30018f50739c1d691090797b406fec193f4751b31ed071ac1c371ef2220ed76380419b2064d250b2c2c15604a806ac4185eb81a5dcc1a8ec01ac19790018f20767b106fe0193c7f862e4721ea070801ef9078f01aa406cc01aa200c954305dc8dbd1e419c1d650738c1bf53ac3ba7687674b076f86dc52a05dc15803065c032a54a0173307a9c057972e2f92fc001c81b12c41c4ed41bbf070bdf9c87a8141cf5073cc4064a51f01b92881ab5076b41cbf2aa7b000652020529c29d882010018ea06e7a906fc01ef1575070b057a546b065a87881c60064d0ef9edd5d81ea272e53a952b21b041cef06e31389594e069084210806e5508641001a899c691c99320262472a3e8065980063946f41c3b0697a406fac192f3b97b25707f9 0x418675ec066ac1c6710dd0196f07be41dbd065b44a51f01a3b061b81bfd143a4182553d071bcbbc3941c7f060ec5adcd08e4fd81e7b1ff1e496cb42a048d5cea58a8113213377e001f36064f838c9069c01864066a01bfa083981822071b0bb03881c7c060e05a11e57a41c2a060fc18a4062a598c5ac0064fc193d1fb0e2201a6f0618c19a700cb547041d34076e04e41a36477234072c99a01932a8c543a041833062904e4213a13b13c6f306ec40064e81936141a34071a02fcba01a6c0be0618019a4071e0183416472d6e122e10015084c10054217040064c01939064e0193707cbd3ec18380bc081a69060f419634f9070a56c939818a0068c41c652e50bb066841c75060c4585ca81bf357813406acc1969074bc1db31f50ff176062b1bbc18ae12c174001930064d82e81c640bb0d6543804186c1f3071dc8b50841cab4f90709ddd4ff5fd01c3b065fd2d4c673437066d5de4ba4d00c985105db721681a6dc85a041e6e7c035d8c81fb95329048a8e95fc83fb58e014bed6ec85a04036a1d812b60da763805fd69db216c100192a648881ca00ae7e9070c019743fe7f7071b16d41ee20665b67e54ab018742b418237e8070bd3b4fc4183d070dc2b818601e7071ac884fd41bfb07cc0de95e4f11f901841d31074bd02ae0da853805de92ddfadfa938c19664bd077a0b9650ac42c1))) (cond (Nat.blt j 31) (cond (Nat.blt j 29) 0x41f7a0668819be0dc65180418b706a8d9a41d2306ad650ed46c107188192a0609bfa90c24107bb54dcd2f197a92c143700c8637043fb18e01ec9fa4b0407570607aa5950a4177c0754218041fea072c81cec0d87518065972d2c1065d8006685b065f99d402d08541fa42109060f2d0a81068a800c1f75005071e8014197f0dc8658040101ca300907ecc03d10729c0381fb600f065cc02a6154100d065c81d2100c065c402a6114100a071d80241ca3008072b801c1d67006077a80141f3300407ce800dde800c18ac002777001efc0658c196a065997d41c785ac2620ef2f80ee541a64201a7c07aa81870065d819b4077981ca8071c01c26065f018643ff1746e7130383c832a1ce01060b41c3913a09bc08f44ecdf1ba04c19dc007d8019680ed4c1a7a061b819b207090c0f0060b0607aa01de4069881c762f60ec0729818621726e512e5f3071b8eb81d602604a3070d01de6061a451dc8dcd4e810b65ed50e816fb07ab42062b45b59b01bbd56d3ae16f16a00193f065981ef85f15a80eb441a78061b019b0071b12841a60061cc1c22283b8182a562144c418bc0cba72804021cc98123c07789cc50a5be01c727bb065c01ca23f9065d81d3c0778002550c8107a8c688dd818b812a1a3062e84bd9c400658839cd069d01868066b01d3a065b81a3c1421a16f86fa0019610e6301a73 (cond (Nat.blt j 30) 0x5bc1bc4c5d8828117c0d97318051b800e2068cc1a300bc068bc1a290e50e106088d0779ddb002d440c107bb8b07cc81f304419524e59328ac10759c18ee07acc1e330758c032c85c100ca21305fcd1499b01c2ba43b21b06906c82c1066e418dabdd95bc01b2d541a17008532206a5d4ca41651b20b041aa206a901f3a08753180565519c00bb0b60c1ec40029c2c02e82d41b157f610025d9401079a9751090400a40a70b3068901a210ad0a80b60b20a1881d64076e1cf41a802d0c54106807c8c1f21964ba2b055ec96429065932cac1074d818bd07a881d327e4fec642906592c82c100ba203058ea90ed46c100ba4130419a746546882c167c06be8365d460107dac036595014c36594e013ed503654c601069b94c5902c107c950ce5ce906c1002881d81cc19e9067ac19f007c067cc19ef0a562a61442410dc851805700a9643041da46bc5d2069441ef007bba0e594a8100c964305ec81e62071f01964964ba0b058abfa908641517640a0403a99141069db25ba92c1d96ea4b0418c3bd972d0a81062903659460100dc8320402d944c10fed83804197d641a3d063941d31060d5d7b8ec6fa4b043a363b19681001a418c18019b806f062066f01c81c1e6aca42b51b04032d4501a42cb1b0432d4420100b541705bd1f9ea60c8641a96510906597292c1965ba4b0436194601 0x765bad2c1001da206a804e81aa406ec019aa060d070ba07e99dd0c143061b01aaa1e4ba652190418bd001efa079d94652ba1b0418bb004d81d7e06a801a7c0096532041fbb0cb6538042d01fa076e00ba423043f1ba818650dc8308041ef4839520a0594ae82c1001e7506ca594ad06c1061b018b2001a7312d12aa98320904f076a01d4c8201062b82004a01d720819e30ef381e70001a6f0f9069cc4a44981a6c1270d8653805d882f4283a07ee9c985069f819780779018e80f0a962109046c41af9006521605ca02b81ee8421ba0b040069a849048848c1a3e004210705cf4029085410b70ba1bee9082411ab728063841930076f53b0187d0ed873807197ad2c14f238d001a640fe069a03f03d5ce02cdbfc1a740b6965b41b0469c1e630532108043841861068d84003e03c83ec1a650f70f90fa0fc066e81dfd061d401084081060dc28a6076b81da856c58c2c18c2ec2fc1e3e0a0b01a346fb77e0d87538043b61d601061d41a6e975a43b053a82be596c86c1cba430907ee90c241ecfba9a05bbb63fb1a813e0c64eb2b0400ed0f1068f81a3b068d01a3a0f00ec0e70e9076510804287b075f402590941077c1dd41f3c07ce9b06f71d075c818f907af81e3e075b818207a58ac82c17e886c82c16773419e6072d9bf54dc1a3ca65b21b041ab70875108065d6886c107cbc365d4e01)) (cond (Nat.blt j 32) 0x1001b75230a98421904022ba96421904022aa65421904006dc08a86fc0225a9732190401fc07edc0222a975409040222ba6540904006d941ff0001b672210f6001b630a0a0006d8c7fc5f001fa168007e86cc01f9a96410904006d807eaa60c4241001b3f1f8a9821090401f506894006d81e80006d8819ff001b3d7f4001b3c06988006ced2b801bb064d80078dc2f001be0e700791ed4006cd81871001b3546b006d418f1006d032dcca01001e2f56a006d82194ca01007941d94ca01001b2c061a0006cac4fc01b0179001b290dc83180401b10d843180401b20618801aa08652180401b907652180401ad063cc01ad06684006bf97fc01aa064b401a9061e401a9065d001b10e2006981a6e00688210c420100694196b001af65af005d4032e5c01001af2672001def00cba650401717f8001aee00dc85204017000cb65004017000d865404017f0e7005e83f00173009764004017800a6545040176009654504017406190006afc3fc0168008643104016a7e80059402150d81005b401950dc1005ac01950cc1005a4019509c10058c01d94401004f801d904810058c019505c100584019504c1004e05881aa716113f07eb41a200677ddec18001d94c810b8060e87077a81a04061c8ea42b41b044077b41a73a65cb4b04006aa01d3906885ba0380390013b06a9dc76306888196b6e7527 (cond (Nat.blt j 33) 0x40071c0ca81a2500c965ce98ac100c9c1df900c8a5d690ac1001c6a324064f802ff069940071a4c881a2a001c683210698000719cc801a73001c65839752a0400718c9f400718a0e5d0a81001c60067ac02f2078b402ef068f402f5654ba1b0402f1067d002f4078f80070dcbce616886c1001c362f1984a21b0402eb974a21b0402ea964a21b040070c4bae60e886c100b965ce886c1001c2f2e798a641a040070b4b966298c681001c2b2e398a621a040070a4b8662908681001c25839641a0402b40639402b30678002b2066f402b3547621a0402b1537621a0402b4543621b0402b2654ba0b0402b2079e802b1079ec02b0079f0006fe0abe62994281001bf62ad98a210a0402a6067e402a10679802a022d009fd39c02a01e100a80c9d8428100a89505882c1009b01ea000a841ef5009fbfad95241009f3fa995241009ebee995241009e019b4009e41ef5001bbb07be8027707c84027607c98027507ca4006ee09d2a6150a41009baa5d50a41009bae9950a41009b09ac8c0026d07ca4026c07ca8006ebc9aea614ca41009946b40265067ac026307cf4026307da0023707ddc026207df0026107df4026207e98026107eac023ca97541904023cba6541904023a239a96541904006df88eaa614c641008d2a5d4c641001b7907e90006de48d6a6148641008bea5d48641008b819b3 0x11bd22a16206cf81b6e36e37600bd452ea0a6dc6bc7b47fcaccaac6808c42a869029fb0a7e42c49b4e32e06afc296f0a0c41fa9071c49c4032e85c132e32f33507698cc4cc9946e82c11b822a08cdc1cb31cdcc1aee2a73384203393ff008d883730a5f801fb0a62af2a800a410304a985ec8b07e49f029f60a7d02b0ca49a0906ae82a7f0a5a8282c07e901c6c26c0a6d0ca8cac1da232d32e1b508cd08d063710a5f000a417e072bc312036f6bc2a30d8721804cccdbccb93a07a0cd06d06b4fe84b8f3fb16d1b600aa81b650ae653ba2b044e0ab06cc1d6c020f6d0a81389fa58b286c11f60098029ec1f22a627e07d27f17307717707f8802e90941a42b10b049f89810a019a500ba6210429a71f22a206cf400c840811a7a62cb1b0658b2c6c1feb6219042884b41d4c42011a7073a2e994c641383729960127e23b070f01c7883d962a04c840375065bc0373065c0037206afc0370edfba9a04036e27d00ce3b1fedac100cd81c6800cd41c6f00da81d3600d9c9ac036632500d948a8036432b00d8cbf00362065980361075fc03602fa00d841da3001ca4360985a64b04033a975a64b04007284cf2629d528100ca25f2d4e8100ce01da6001c7b337065a00332260001c7b335069f00071e8cd01a2e001c793330699c0071da16590e8100bfa5f2d4a8100cb1952e8ac100bfa55298ac1)))) (cond (Nat.blt j 40) (cond (Nat.blt j 37) (cond (Nat.blt j 35) 0x42b05818bd906fec1d2b32e079e5d728868101b079b4890390f2632a42a90e30fc0adfc70759429b70a4cc28790a0dc1ff1072e41faf221fea6429055941cfa067f5e80911886e82c1584f1732c0729c2a750a9c65d6e92c1076e01843f00681ca80e4974ba2b041db80a8e81a2517f0150f60bd0a4fc827e2a306c9c6ba64109047e428a0301a23117072945fc5f41e42a34072d25d32cac11f90d97438041cea0110ba23953c067d03c82e41b231f60a1f7ee990a410e100ba625042939a64cb2b0436590e0127ba21b10b06e98842416b30a7bc4ba993acac10c016307a3a6174001dc1be6067dcba83e1d4e01754cb1b041cf4072e00150408107297fa8842412f51ead96ea2b041cbb759621a04bd401762c9dc2ba317b0ef0a484182d1889830a8a42a27964b21b04ca4694022417416c37a0740542108045dc2aea073c87981b352e1068f01d2e7ab3252e30a0f3ee8842410640696a52e62e70061bb2720b31ad1a90042103048901b751691e4074ae592e86c10a3c81d240acb570a6fa5932c6c10a7fc5e0ad81d50420113200be45b02b86a088cadcabc92ee0a6ecd8c52341b506d1b41f20ab8c1ceb36b37509f06e1bc27f2b143b43a06dc41a45941b2d2b22e07a4063001b81cea0a8d06c08802b469c29720a0d01fac071d250ae82c1963ba2b0418a03310a9981d247a1067 (cond (Nat.blt j 36) 0x48077801db60cba658041c7b2be2b22a42742732231b517207b84797fae882413b60ae4276360a8d327ee9a8152e064d42a21074a7b7f25681a21cb0b05ae553728a8101f0a4ec3d029392f11360a4f41f403ee994107a0ff0fe2ee085421804e80816d11350361042011a316e381a71542aae1f91a707888abda074e89a029fa0a2f01d22581d703a2154c5882c100bd8606df8ba829360ef07ff02a2a102a6a27e28b305887d021d506010aaac6d965c1d372650a7dc1cffa62cb0b041d6c00aa81a601a21a0069b01c3b1402f20065211041b792e50a4c43a81ef72890a694800641030430a9905fc1a3d069a45f5d532cac1070dc027608543180421d0c60100d8744044dc7a42aa130d074b48ec29ed073d4e0758c007bc002e884c10a5f4029884010a4a0384af8215042010874108045c41a3f0d8754804371d5201173753cb2b049e801d0c50136c1e0531610b042a77975cb2b04365d5201074848bc29e1073a69872c2c1074d800af9c19c4a03bcac09bdb079e48c0800b621106992c86c1274075bc29e10a28c1ffb0738c1fb907d9c8acc062570074942d41ea50637ab06fe5d32c8681072c801d040810a9ec365c420197cb21a040060079c88a43a0029905410e82672ad1200a5a52145b44bc1f6100a621104287c075a01b302d6223569068b428aa6e606884360c420113e 0x106f9038c62f217b07c90adce0a4f8223b1403651e50b0dc29390b0d42af12c72360d874180492b6076a0d0be0a9e802d880c153e223060c4f9000ee5078828262e7241df80a6981f201afba6420904d9522270b0cc29353a5d72d2c13ec0ac90e301832006fc2c310a4cc2aeb15894361cc6010cac01da23bf060b25cf2cac15382a2002922075a02ec1db6006ec1aaa0ab1e56b93ba075fcab429210759c2e81db500c33e0e607ff8afcb22033a1ba1a70a98829240a388287c07590283607d88ab02b45bc1ef807698021cc8810d974180470c2b65cee8ac10ae3b63b81e15fd06a98007bd02afe0ab99ce590681759643a0418263e0315420a0400075423048982a02abf01e439078f82d05a41de61ff001d41f370a3e425d00779512f62a32331f552e438222001f360a3e0296e0a5c05ac9acba41c340bd074ac8a08847fca8c1de40b25c617c06c075d820a6c01d3a0fa076a0022f0abac5ec8c0296f27f3ff075c767ad968107083d952a041e370ab8c8ac21d0c2010a0d01b2e0a9e8196f00296907cc428f3266070bc88c9f81dbf48296d1e30630a6fcb90296b16606a902150c2015271310a0c80361d5010aacc2a77075bc1d6d0a10f327a0eca6480419a800feca5041d31fea6219049d8fd81d7007f83d972a050dc84281972cb1b04006607ca028ea0ac0af8c2962073c42abc)) (cond (Nat.blt j 38) 0x10ac8cf4b20b2ccdf02aed4112aa0ad941fb10a7a4e842bb30aab4296fed8fb6b041de0ec9fb6b0594f2cac11868e1f7196812a93ec0ed8718041f661f75b51340aa00ec952045e41daf0aa00ed95605d800482ca10a9ec1be70abec74aa0b2ac29e317c0e00a59c38429e1076e4dd02ae52090b08cd0aa949f46b01fa90a5acde4bd4021d510106bec2f90b01e36087421804a882a01ea9076ac1df90dca7480421200ad0ae0aa008841fb329ca1d3718a8100c36e0aafc360c820100d8634042bfb0b1e42a7306efc2af307e8429630a6ec5d029b923f1e72ed078bc29bd1a01a236f0a30af0ac9428250abbc1dbf0a8bc2af10a92ec0ad754db2b043e85c46cc36550e01d9ec75a04ba02a7aed7fb6b041dad621cb0b0403b5d50154dc62a05cc00082c6f00ab46b43f06f4b0064213042ae907fc41c750a7cc9a4b901e2518cf068c5d85b050abec31bd0680670a1e46e82abf97ca64a044e800c6d43e46e880ab9ca901fef0a7c4aa81c732672e20788c4174141bb433a16a1731a10a8ac5a01ae80ab0ac076d5d4b2c6c10600a7b800f71b8182ae52a207fb429ef2a8071c4994b801e21ba64219045c40215098106ec0cd85985bc5f42a250723b40a89cce06cc69899c5c89f4edc1ae40875208041db0006520305b0a9ac1d730760778400f21b360da8798282a1ee2eb5cd077f029aa (cond (Nat.blt j 39) 0x12e014d9c1e39325f290a81078e8d9c8d03a1c86011f3441e6306583b2bed2c10029751e7077f47c43b65ce01079a000a00602bd2f40c7f81fad382ce50adc42c2e079ace85db81cba1e32ea07707985c9c1a270a6d420ae852901c673a05bf013d4bb56f81b321f1001f87a8accd894e81ea907a8c1efb0abd42a710a6dc29750a4bc1df723d2262a01f233f2b60be07542080485d50281078dc2b6542d1ac0d97218061f6596810c1c66073f02b6b36c65ba43a04013fa90824197ba42a048a42bab001f244b197cb42a041dbe0ae9c0341cd3382bfd2b01f107e802b64dba431904dcdd801cac1b50aba429ab0a48c1deb3334e34ae0b0dc43a03661419f90a2cc2bb90d96218052b04d363b24e8107f940079e81eec1e31a107de8007bf4ae403614d0137b361067d08bf617a92c1164107d05f83941aff3fd1ba63cb42a0763b18e8100cc363ad96812b607e942b693685283f900736200636900532e0043a80033ac0021e5001842cb00aaa81fb806fd8297a0aca82134101e660aba0d8c99800605429f11cc841df30f30b2bc2aa906fd42b294b80b2e4aac1fb70a5e42af3323401b2a0087536041e642b106fe41eba0adc82b661ec2ae1300e523f01e1530b2b42aa706fcc2b273a00abc54541fb51aa1312b137a078a41d50c6010679190e886c16e3eba2109040682ca90aa8c1bef 0x12c2d3426e3cbe81be52ad2a20b0882c2606506ee4ec84653a42b04ed4207bccd18c90fb01ea14bc0fe0adb42d70067c0bf09d01d000a7901e661b13254bb07aa000ab202d3126b30bdc1be22aa3b227f0b08c188a84413d97ba65a0429e2079912e5d6e90a8107a941ce3641ce2002a050b4b89a092f406efca9c9f02bfc7cfe08feba649043073841ce0b652109042b6807d881e7a4b500294029908c10b4a899052f006eeca8c998ae89d52cc1e78d9eba7a042cf0a75b42b041d61002882c3f2243a4002808fd73a4072b42bb00aeb81fbc542bbc44d22507b98e84b0ce881e743818fe0ad802d63062f4bbe5f2cca81066001f82baa0aeb82b3218ac09d4018c8441073946be9932c2c1fba64090437298a01078d800a6b69b2d0e81ba6f43b047e01e33002ba20ace3adbd0ec1072f4e9400742330728490aed02ba00a6b02966078b883760d97328041e6fea6f43b07fa990241268072e4022f071f450aec01c6b003210104df46373141eb50ac9c29a70a5841e293712e8731ba0b041e6a47f97ba43a04006b0c1b7733d22d074bc1c68002b7b33e0c1d2e37c007dcc0b2e45f8cf57a82cf02290c8f81c77074b42b7a37da65b43b0401f52842e53692bf2be33b38b8c2bbc20da81e3c3c8bc30aca029ec066ae996d0ac13a40080b2d45e97982bba2bc1f33393002e994c12e23662bc))) (cond (Nat.blt j 43) (cond (Nat.blt j 41) 0x41be372b00641050428310075321044b800e13c2d304a50a9941e19850884c4b07bc49c8f941f2d5264e80ac9c7f801210bf0e00bb0770b4bce6604a40a9910844c0a07bc07b50c01802a681c7b8f901f2c06facefc318a809fc18425250ae982b264eb1fd12c3651312a10b0d13f0bb84f81962004802f82fc2e8380506027e27f342d2e63f42012f1ec42f7c2a674a30a98c1d81bea3be0083216047b830ac906d84a8d8c4bc9fc4e42c324fa973b21b044ec193f002ec2f0a0b4ad8f02d7c089f01bf327b42c70ff42a640731e9241eb012c4a00a98031ea1ee06f9c6806b13e13ac4e84b4193e0b0c0ba81e661a61418a0002e82ec2d82f01c82d2a258ed1fc2a3f3fc12b141eeb42b6c2a631e8201eaf0b5ec029909c11ec06f96e90c42414f00abfc187d4fe1e927e0a09f65bacac106fbc193a1a80798939c2c2c129003e03dc2e02c8fe0ce41a73068d02d777e617f5717e5161338465517420a049d428240d85108053b0ae42afb1f34fa0afdc00b43b64201294b3002cc2c01a8edc2d392e9409cd42ff2a706fa8ac863b50740ad9c29e70a694ca19a81ef9076b452a90c1e6f07aed8073b01ced073d419b00b3f81f790ef75dc42a05fc400b10b4dd22a510ecc1a0ed429a307bdc32a7389c4bf41be82b0326076ac29e52e7ba6fb4b056066b41ce9073c81cea001bcca800ad0ae (cond (Nat.blt j 42) 0x1073dd4cae82c12bf0b298c92906e82c1fea410904ad55f55b800c2c7d0020b1f800cfb400c4f19d40084f01cf1003d83e82c4ff81f660b5ac1a1307d802bb20acb82a740a8c829ec07ad250ee82c12ae0b1dc847457123c53c00c974104d9c843d43943a0e34b24ea26107fa15cc1fea0d96528042d7b72f00d9634041d2f065b099c364c8601074bc1d2207bce4f2d0a81074d8d843fb616010a0c41ded074a8bc800f10f30f20a93f62c1f380a790fd01eac0aea81801bfd2b70a1803437067d02f429a207f895b41eee081c29073fcbc41e7d5210b19858c032d0b08c1c800ef0f00ee0f10a0f8ad429cfd0907cd829e23f207aa82a6a0aea01bfb47c0b5c02bfa0a5f07cc02d948410b6bc1eeb521ba0b041cfb1f9074a05b44169168975ba2b047d13f93f14dd0868176206fac00ec0eb0e90ea0e70a23ef101f310ae8c297706fd82a650a6f4fb41ea51ee07b9c7d85a8015081010b5a87b8abc7e8297a0a4a1cc40150400122206fa13d888cca08913e001290e90e40e30e858f07f3e72c2d374381fa4ac6680680a9b02da84290a9c07d44e09cd207be0907788c9c3a64b20b042bad52c2ac0a0d45901be6073d1cb84cc7c001270e50e60e20e70e150d1f84360660b4d599909c2a6e2711c1de03250dc7518041f01bf03220054210041cfe1341f10b690f8c733210aa45841bfb 0x1168581d7f0a7d8f074fce8d2c090c2be00af9803e991410b6d8be81fad47c46c0a6ecc075bc1f310b2a41c6042d0069c1b45983991e4cecc9432e90e0146a66206507eac1d3936700ba607042f83f02ce83ac2f100b6505041d3f07ffe9d6d0ec10d97528042fc01a1067160381d770a7b91cc7074dcded1b42a780a8c81efa144fea6539056e8bb02c31074edd6e90e810018cde4ba41f39078d83ac8282ce1005f418c4f44ec189e0d85328051b80214c981074c4be44f428a80a2b02bb47630a0a940a0b9972d0e810d95328045901c31065c81b203fed8ec95a042c795b301c177751a4dc91f90ed8cc19b007e881d2a965b43b04cddded60a0956c81d360fd074c406928419b20e80a0902bae018644d1a36f0064215041d2b43a2f50c28a00a4c90dc1d2d0749917780b2d8bbc380243407c981f2e3a93ab0b207bb000a88c28c1f77013581d292f34781c80b2b0db12c454320a9902a223a52e030371cca010a9942bad73cba0a04bb4361cc20107cdc1f3907ba4ea00481d252ef434368082e81f2007ca0e8ce942b01ee6005b12391367473941ba0b054ca506c1074892a820668c1f39074908626073f4707b8cb981d310b2b4932b00e4310b290b9c28740ae882ba40ae9b657a92c1c95ea4b04ae2572e928187d953a0419ed0a7d81aec009164281cfc33f46b428620073f81f6f)) (cond (Nat.blt j 44) 0x108cd4836606507de529c286b1e134c001f7a4a7363067f83a1cca0107e8c1fad16207cfe5f290e814a413007dd801e20a80a74e928b0a6ec02d040c10b28029ae0acf0ef02bfe33f067e81fb03315c2c384a507f982bf400fba45042bf50b7b01981d763ba4fa0c253d32f0a907ea54ec1f3b4a100290d84cac1d77075e8033e741f7100d9743051fbb5fed2c10a1843b5d4a0175dc43a0401b907f07e07a3c2c307c1d6f0b79d432b07ef82bf24ad0a7b1e841da00a1b02cba071c50f801b807e17707d1ce0b0bc3dde075b8ec8ecd2fc2bf533647c674075c81fbd075ac3c46141d7047f3ee07dac49440b0de906d02c1532b40b04ddccc82cf9006d41ec1e8ec11f0fac1f681220afc8ccc19ee07e919c41d684bc325067c97882cf83767ba5be530068d404a6075bc4acc8003673334520f0001cc1dc80b0a4eb52e51cc2c250aa942c27065c45069075a83b654e01333320082bee32f475067a81fb607de8fac1f2c005b82dbe95dba4a041fb40a3811cc01ae07406f07346f0aa85407590ea0f881e66075b840b08c2c254a0075a552fa12507ecd2891c829e132c7760afac2aa996dba4a041c650ed9658050c401ab07106c441d613a5611f41da10a7e0346c0a9f82a3c3bf481e63075ac1d662f712207ec12b51fcebc29be00ba40505dc81d710aa942cab071890bc01a906f06e (cond (Nat.blt j 45) 0x4b07ef02e372f10b198e9ca073cc6081de45f7588e41de30b4f12d800ec1e50ed7c78c79ca2f0060b82e360b194e981a694e9381841ce61670b0941fbb2f222e3e64a6077f82d230c5d50d01828a64b10b0464bd0190698e5cf2c6c10aa812ec01e30e86c78478995c6141cee4e52858c2c2107edcbb88a9d0075413051e42cfe5f1974cb1b04f802ce1077e002d840c10a9f10c41a3e16e006fd72e843536c3244780038c6fd10e059380513e0a0909c14b54853a538d3892a41ba64250a780292c43406298032550414b8322feba10905532e868100e486e82c720afb81f7400cba47042a69fea6419041fb4282006e0f090b4bf11c8edc2cfb0a1d4be92f02925002ec6c86d4e7fd0a7a12e81ce11b90a0881a382f9152f41db25e5754ba1b065d7292c1325410a042d27076b81f3e002dc6c06b9fe41cb12bd0a790ec51c41de90b3ca5d2e86c1973ba1b05fc44f801ab1b01c2c670a8fdfd82be346c37432e2f242d07fed2cc00c6bc1af60040afa401118800c2e670020b9a001a90af0b03e514da42c230a1e589030aef42a7b0a6f6172d0e814fb4b40b646a07e981e22068890a019fe4ac002b42b8d9c2c250b7d94b6172e928107fb12c92a91a10981e20007982b02ac688f853b41b01d7c3e0382c233cd902b610afec29bf0afe5a882df2182df01c1d790b29429b315fac2d29 0x40083301fff0032000ce07ec400c50021f306b1800890a0e001f20f7069213d93d4ec0293f4670b1bd3b01df93360b4cd2b000681f0244143481fac1f307fe81a6a003d462019c7bd1e52f53d06c02835375fba64190401019c0101907b29932c6c10030aaf00082bfb001807a079dc0ee4ea3c5a02c26))))))

theorem ok : empty (outer blk 46 700 47 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_case2Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 46 700 47 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1131 : CC8.value h 1131 = h 4 6 11 := CC8.value_turn h 4 6 11
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2509 : CC8.value h 2509 = h 9 12 13 := CC8.value_turn h 9 12 13
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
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
        exists_eq_left, v3038, v18]
      cases h 11 13 14 <;> cases h 0 1 2 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 13 14 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2509, v1131]
      cases h 9 12 13 <;> cases h 4 6 11 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2509]
      cases h 9 12 13 <;> decide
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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,false),(3038,false)],[(3021,false)],[(564,false)],[(3038,false),(18,false)],[(3038,false)],[(3294,false)],[(2509,false),(1131,false)],[(2509,false)],[(1435,true)]]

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
  (cond (Nat.blt j 19) (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x100586610c8241004ff990c8241004f6990c8241002ac2bbb72442410029bb6504241002e6618c4241003da61c84241002d661884241004c7d0c84241004bf90c84241004b690c84241004ae50c84241004a590c842410049d50c84241002e03fae5601002d83f6e5601002d03f2e5601002c83ae55201002c032e55201002b83ae54e01002b032e54e01002a82e550e01002a03ae54a010029832e54a01002902e550a01002882e54ca010028032e54601001f832e5420101c00fedc50406803fb704101b00fedb50406403fb6c4100300fecb5040000009f05400edcb10403c03b7294101000edba50403803b6e8c100500fec9504010700edc9504000000ff04400edc9304000000df0403b721c100000033c100edb8304006a00a98750402402a6194100900b97650406c0321d8c101900c87610405c1800261d941015780261d8c100e00cb95404030032e548100a00ba9530402002e6140100600b9755040480261d54100000043c100b965504010021d954100000003c10087653040200261d1c10060098745040100261cd4100000007c100987250407802d0c94101c00a4325040680290c8c10180094325040580210c9410140084323040480210c8410100064325040380190c8c100c0064321040280150c9410080054323040180150c841004004321504000000af04010c84c1 0x1008a48ca61d94a4100797b6d90a41007bea6190a410088c8b261d90a41008aa61d50a41006ebb728ca41006e3b720ca4100893e61cca410088aa61cca41007dc88261d8ca41007fa61d4ca41008effa90ca41008e7ae90ca41008dffa50ca41008d7ee50ca41008cfae50ca41008c6a610ca41008bea5d0ca41008b47ba61d0ca41008afe990ca41008a7a990ca410089ea590ca410089469e6190ca410088c6ee1d90ca4100887ad50ca41007ffe550ca41007f7a550ca41007eea550ca41007e66150ca41004e85abb72e8641004e05a3b72e4641006ac6d2a61d8641006a46ca61d946410058bb72906410058fb6e5064100587b6e10641006846aa61d90641005fc6a261d8c641004d44e3b7248641005ec69261d88641004bbb65486410068261d48641004abb6508641005f261cc8641004ee618c8641006dff90c8641006d7ad0c8641006cfe90c8641006c7a90c8641006bfe50c8641006b7a50c8641006aee50c8641006a6a50c86410069e610c864100697d90c86410068e990c864100687d50c8641005fe550c8641003803c3b72e8241002f83bbb72e4241004c44eaa61d8241004e2a61d4241004b44da61d94241004ac4d261d8c241003ce6190c241002fc38bb72482410038fb6e48241004b261d08241005a7f90c82410059fa90c824100597e50c82410058ea50c8241) (cond (Nat.blt j 3) 0x4cc5da10868100cbdda0c868100dd50c9d86c100dcd0c9946c100dc50cae42c100dbd0ca842c100c94cba1da482c100c8ccb21da442c100caa1e48428100d9d0c9d82c100d950c9442c100a98adbfb72e64100a90ad3b72ea64100a88acbb72e9a4100b84ab4ac3b725da4100afcac7b6e5da4100bc4ab3b721da4100bbffae1da4100bb4aafb6e1da4100bacbd3fa61da4100ba4bc89fbb661da4100b9cbc09ff7261da4100b94bbbae61da4100b8cbb3ea61da4100b84babaa61da4100afcba36a61da4100af4b9b2a61da4100aecb92ea61da41009909d3b72d9641009cbb7299641009c3b7219641009c7b6e19641009b3b71d9641009effa5d964100ab6ea1d964100aacad3e61d964100aa4acba61d964100a9cac2e61d9641008c0983b72e9241008b88fbb72e5241008ffb6e99241008dc8ebb7259241008efb6e59241009eca92a61d9241008d3b7215241008d7b6e15241009faa61d5241008c7b6d95241008eea6195241009bc9e261d95241007e08a3b72e4e41008a7b6e58e41009a49caa61d8e41007fc88bb7254e4100883b7214e4100887b6e14e41009aaa61d4e41008fc9a261d94e41007a07e3fb72ca41007987dbb72e8a41007907d3b72e4a41007cbb7298a41007cfb6e98a41008cfae1d8a41008c48eaa61d8a41006e87abb72d4a41007a3b7214a41008d2a61d4a41 0x40460a86b95b04043ea76b95b04043c42d976b95b04043a43f876b95b04043d876a95b040464987a65b040439462876985b0403efdc9fa4b0403ed3f0dc9ea4b0403eedc8ea4b0403efdb8ea4b0403eadc6ea4b0403ebdb6ea4b0403b63e6dcbe94b0403e4dcae94b0403e2dc8e94b0403e0dc7e94b0403bedc6e94b0403fca8b954a0403faa7b954a0403f8a6b954a0403f686b954a040422987a64b0403f7420876954b0403b0dc8e93b0403eea8b953a0403eca7b953a0403ea86b953a0403f6987a43b0403eb3f4876953b0403e93f2876943b0403e7768543a04037d3a0dc9ea2b04037edc8e92b04037cdc6e92b040377c96da2b040425643c92b0400e783c972a040421943ba2b0403ffa43b92b0403fd843b92b0403fb543b92b0403f943ba62a0403aaa6b952a0403a884b952a0403a683b952a0403f1643a92b0403b0987a62b0403ed943a62b0403eb743a62b0403aa987a42b0403a8987a32b0403e543a852a04037b3a4876952b0403a2874952b0403a0873952b04033f863952b0403bb843952b04037137a876942b040378873942b040337863942b04036b768542a0403b1432ba1b0403af432b91b0403ad432a61b04036c987a21b04032b862951b040368872941b040327862941b0403a3432931b040339362876921b040321863921b04033e879321a040333768521a040)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x58e1506813f1218e10428100029951010a654180429904201985410907a55042410cb8548042f404b240aa800000fc12e112b643f2e1e010148bb73eeac1013c372ffa6c1013ed3fbb73ee6c1013e53f3b73ea6c1013df73faa681013e372bae6c1013993db72faa6c1013c53d373aea681013cbb73e62c1013c372bb22c1013bb72bae2c1012f13b372fa62c1013ab72ba62c1013af6eba62c10139b73ae62810139372ba5ec10138b73ae9e810138373ae5e81012fb73ae1e81014861ffa9a81013fe1ff69a81012a12e372fa9ac1012cd2db727a9ac1012df6e7a9ac1012cb723a9ac1012cf6e3a9ac1012bb71fa9ac1012f529b65fa9ac1012eee5fa9ac1013b761fa9ac1013af21fa9ac1013a6e1fa9ac10128b73ae9a810128373ae1a810138e1f6e9a81013861f6e5a81012fe1f2e9a81012f61f2e5a81012ed39261ee9ac1012e538a61e9dac1011cb723a96c1011811c372fa56c1011bb72ba56c1011b3723a56c1011b76e3a56c1011a371fa56c10119b71ba56c1011d65dba56c10128918b73ae5681012810f327ae5681011fb63ae5681011f323ae5681011eb5fae5681010e373a99681011ee1db656c1011d3236e5681011ca1f6e5681011c1db6e5681011ce1db256c1011b2a32e5681011aa9f2e5681011a21f2e56810119a9b2e568101191db2e5681011891c261ee56c1 0x156e34036e59410fdb65804d16a65b964a04f4110fdc878051998c56f84594992f01b0180f91f0fc8758059c8fda6a04ff8500188ec43f6196015e212a1340c865280432190e012c7d86ea4b05a2c032a0cb9758056f5c3a92ca1230cb9658044f832e59201a96521906a594ca41965a43b043fb21e014375af284a47a43f61d60100ea4330500133a00cb652804029951413765b000ea645050bd6a65e43b07a99486410cb643804f981d908601203e1d4a010f87538065d690ac1975a43b07a908424147e05321080403ba3a40752108041d4c86014fc00000017c13700cb865804bcc036e19410ea1ae0cb87380432e1d60136a1f037c0cb6538052f7a994ca410753208040593f81c1c000007f056d8cbc5fc5e56a4afc29c032e1c810cb874805a1793f13230cba87805a6c2a0fe03f6e9601505c43f69da01690c86f0188f00ba8510419da4214c28c032a1d8100ca85404329d82010ca762804329d8e010ca74380432950e012a623a3b41e2da7e94b05295196952e4ac106321080419508601e94210904036232e0f63f01be38f4114908994c053800eda94054c54bc036ea4812e30fdba78043f729a01000006f04000013c113b57c2f516513f06d0fdb87804ba832e18e010cb864804ef829d90e013f91a3269b2e16813363220ea3e41b200854300429d8c2010a763180432e10e01) (cond (Nat.blt j 7) 0x42c839439978c03e05ec06000fdba404513d0e63e5185ad7c4d0600cb9858052f002a615411304f12518d0bc9a48dffa9952410ae07f1aa63c1800eb3f96733a91752650ee00ee9798f805983faa56015f55ef5eb1da4ed4b712c150fd0ac9948cc2ac1f18e436791a700965220419c3942c42c82ec03b70be0ae3bd163157b50b58fc29070a50690bd4bf06e18206a0a706b0680e31a742b0af342e01b01bd294063e0630660e40a757e07c0ae00ed58ed784ea4eec58432e5d2014b40a000cb98604ffd8ec2f973ad6003f6e1010a5246f0032e590107f0c8743804288321d4e010730c87528052d98baa5d4ca410ad0ac0a8d87ea4b054a82b82b42a11b91b01d723f6da8100df81d9781098fd05e12c002590c01759643a0432e50e0108753080421d4c6014e7539641a054e504281ea6410904037f0fe0e55ad3750b062775e3578d6cc32e6120106c4b447e2c02a5944122b0fda658041ac21d50e013e7975a64b07b6990241eda64190546590281759641a0421d4420100dd03cc29524d6b03f6a560107c3eb5fd000002f042e0e13c3401d94c810096532041d94ca010c86538041baa5950a41a9532190654e90ac148efc79c3f21ce010fc8438041d508601350e07f81ac1cc8420100d983942b01dc1bfb6995241cbfda6a044b9d00da983072ff6a68100da9810403f6a1013ae5ea (cond (Nat.blt j 8) 0x116cdbafe4b044de5ee90e810139c453a98c86417c5a8046d1f34e56ed23f233133167181d8c82010c7320804c00c763405d7258e812377c063462a0c96438041f004661ec4f66e6185a97320907a98c82410cb9738048d404f2007632007ae58ca4152843c4601e607d1444300fdc8580617258e814a022407253e010dc214c820100eb965050ec78428c5810dc32e60e014a04ea6ba3c0321cd013c320c8201a983219044cc822922507e00c76440431d90a010c76218054b8193ad88424107e0c74218061d2d8ac1010b10c06d81b661690ec16fc47512152f12a063125eb964290401b32310f500c8752054b83f71d6010c76438071f6e5a811f7062068004a43e50910a06b81941998e12e1aa2a54c8241a98532904021d4d8108732080420026a72270e906f071018c9af01cc2ac4a47d07a036e5d60106f0770f906d653a21b04781a987b8b73c962a07ae588641b96ea2b041d884201fea21090403fa1a06263f65d852862a6300fb0a147a4662a026e0c75438043a82d8031d95013dac9b0a1387807989803f71ca010fdc7380432150e0100c8722040321cc81a98542904cc92e8b9828c407f0a40eda642109046539642a0400f70c85328056e96c216590e81b96ea4b0402710bf0f20be0e8009c0fa85c03ac2c441b4c8db96a048dbfea9a04046747d0e84376690a90720b00b1 0x49e53c54dddcc7c803ae98c10dba658043a038c6003d53a93b89d04ac4b1bf95f9db81e05a86d470fea65804cc4afcacc3f714e011b20c4e94f258a811610ee0ef583c03c4076a4ea2706f64e61271285f81682bc1b016907807e975a63b0429004b44e826e6f44e41251265f61666f86787683656990e81166146b402150d010f24b432e4830ab4a86b006bb97e64b0404b04e426a6f04e01211225f2985a64b042150c601085430805bc55c45b8956d97ba64a041950dd8868148d437210a04f93ae5c8641012f09892e03e43e84e068dbb256994e816e75e913952173b4fb1ad5bb0cba658057b15813d9d6c59c5a254e98ac13c025d4c8112d12e124a9754290654e886c14a60fdc8380453c6c03994d8842810832108053d42da0f258a810069c15084201964ba2b07a9884241eda21090419d4e5886813ae011dd29d2ac8c43a029948d6acf413c5cac3e54dd90a810075323045bfa9908241ea6421907ae5cca41974ba2b054dd086810c9731804214c4201317420a04047c4a02260bd4819661698ec1011a93d95f801d90c010c97438045b82e91f0889ab1389bf01d98f8a17606e162085321804c974ba1b049327410a04c9d906810f10118c1f91dc7f5a9d1cde00a98350402a54c414bb6f56f71760fc16600a6537041b43f821d4ca0106738325cca01185905944634632)))) (cond (Nat.blt j 14) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x10683a9c85d94b07a5508241738542a040325061c19e54ac32a192012bb3266bae18ca41583f729e01a7c863a069f2192815520a74318052e50d948681550d8842816d65c0060ac9d94d1ff8fc09e4fa1690bf0fb89dc8a55e09e19a09c0fd1891a90029d944100a765304329952010a6520804029950812b80a654280429950e0100a6524042994860100a753404032a190100a7546059c0bc829d0c2012b50fdca3807ae14824120a95bd53cca9029cc8601b86e95b05297a54842410a62108047eb86219068f218a81017d1080299086016bf661954210904d9028c84201a3c852a04052b52952d061347a57855dd4c4ae4e0feda8804ad9d81cf05b45b98f84dc18cb12b1be0781295ba06200ba62507ae988241eba6219044cbae88424100a4213041d88842a83214c601eba64290617299281062067431620b0405204f254032a60410fdca88040372e8415232a972f4ff16016163112a1a17336b37a30b1385fd51ea09d1a20611e9783a1395bb42a1f013b93f9488aa04fc5803a5ce122aa5687a200ba64507ae990241eba6419042817bcc9d90281076410806a60c82411f60ee0abeba4109040214c9811e00a0b97e43b0654a906c16f208521080400fd4f627c7264f20bd0a10a2189f94f1de07dfae9952411e60a20e9a65ea4b04bd82bc1d5ad8321cca013e7003e53b802ea60c1 0x76ffa6281335c7db85a04ccc881ae004791818b46e30ac62f3a73222b41432e14a0133f008532104cddae4e9c032a0d810018b06bf4750feb87805500ca73104031d4d010a52fa5b8062891d0bf58a0e8018002ea15c1eb8532904b0620feba78041f3ae94ca4137e5f66ae00ca5340432a14e014403298d01062e00298c8c13f6eba85490402a10d810763218052fd295bc4000eb855057ecdcd194bbdafc029d0d0106285be99e8b98bb49fd7b8bb16a818744662ef43e06e4604a432a00a7634052e418b2352edba5bb4fb4fd5db2d52810fdc7680402e85a600cba3204b061e9aa41c8187c6f56755f536d43f2e12e96b92e827a5e9061bd184ba90e41a402a1cc4100ba73404280032a0d0143852c52436c3222fc6784a43231a9b2152810643e906366d6e50a04b3325316420a05ce1486810a73108040eb854290572ef2f000187067f068061c9bad9ad7acd8d0d4adcafdabcaf89c16fcaf55ec18654372e042f7c32e1ca0100cb87405d9432990e010fa64380402990d015b82f707174032e9c0142b00a764604bd0029d8d816eb6694752fe00a6422042990820107500a7426044075081b53e932e42c07a5321650b051f8d00194842010a7210807ae14864152477229cb1bc029cc820114ec69bfa56811acfe9410906e17a52c103a54c82412f1472326541a0429d8ca0101e067) (cond (Nat.blt j 12) 0x10eb13e3bd12a00cba60053c0f8e99324ac10ed53d7ad0f80642108053da992e46c11433291655e91667e34a7120e95421904484073f0b57e37e50f53bb326410a043e04e800fa3ad56b7fd7ef56d0f600193137c63a064913d8dfd3b9aa90893d0dd819380a106098895321090660c842410eb061a83a94f82a18ca01b86e43b0432a0ca01a7cb86a04ff83ec0064a9e8dc8da8cfed3b4dbc1e8dddd9cdd8ca19dcdd58cc18fd4ef3784e70f76ed061bc1d44b8ff4df0b3a10600a907e0a278021d50412401d90d017335635330c6321804196777077413500c6534051cd1f4d0a80fdc618041e82a0031d84814795ed00c7544041908ce9d2e4ac100192136c62a063d1398dbd2f832a18e010ca8628059e0fc1388dacdc4db0192407c3750086321058e150a815aa4bc072eba832907aea14a41ba8e95b0432a0c601121638521a0431d8c60107631080460ca843805db2a12819843109041d90c60103aea10a414f1318420a042e800648168d49c1ac0a85b94b041e5c8d6854941a40063a5be1990ef12b8cdccf4329d4e013355f3062f52bcce0cdc18ef32f063c52cc182f5832e14e013a076cb85a066148424100985310614e50ac1009854105cd419ca43922d0c753180431d486016e3853921b04cf7ae484241984210904cf032a10a01ba8e94b052a75b92b040fe953290403a55141 (cond (Nat.blt j 13) 0x5c855ac197b6b14793ed56d066bcfd930a9532804d762101e418e2162566a76c95b043ec5daea390ec147807a01d9ca5670f46fd4753f1066a49062b50c803ae1141060e0fb819760679c2a550a01242994ca013ed77a065fc4fc182c155801c05a42e90ad6e8491090183e4740e93f34f60ca75280431d4ca01a75b43b0406f646e5603ea06689d80194c820106294194c8601006532204f95a8c196d53f3e80ea12b12f0ef16a46d0a60be060dd6cc31d8ca010b25321396f8008532006a2e50e8106c0019767ef76f6ef4675393bb0e63e37b33e23746e33e167f065a54ecf914cc58c197b53f06613421b4690781cfc418399853219042842b43b55d819018605340eaeba8419043bc1ecd5afe953219058a89a5688ae41a18a150681328410a0509c0065c0eed9e419635353be52d6e95330e00605518c1c5184ef0f89da44b8014c85c17e83b43bc7ac36d6bc13c77a060817f0f94d894b8390d2031950a0113a0e90e62bae14c64100c7632043f718e01c6db85a053842cffa54864100ecd9c4193b52d3b65312eea14c6410ca854805db2a16819854219049f0e76300eb99b019365283b156e56427b0764308041b9acd0e0842812adeba821905cf2a0a81002d8195eaca3e90842108041a41b806b542d4ff0cb8708058f1f81cd03e43a81939768131064ece9cce5aa0032e198137f 0x4363476c853a0458d5b4017c4a8342c55c818c03a5494128f1a62c041db2e0e811fe4a56a373cb82a05cf2d8a81821b90b05886e42c10a7621804031d88c1102a15a58cda1cc594828173b921a045f0000c8630058f2086816b862cfe9210904042d4a406381d912f16b85f034be1bb1a05aa1a61ef79816fa7cb83a0400679dc7f67647624ba5ac4353e74e07419e94346f2066f16b90dd699d83aebe62c1435060950b419ef43a0e91b643f0ff060b5a0fbfeb942905544a145a8bfd3897c969a9d6e52c143a43c6e35ff5fdfeb920905fe04b03917894e8bd431d50a011f2003ac19e342e6ec066d96a10c5680391cf92e9773c4b40fc1ffae14a41eb8f95b044f99bbe54842410e90c85218043a94c081c00e6066f90a5b9c19b15a342c57b0bf7374af5a142a3bc4bd16157776ca83a041e5e984eaa16e4ac1863b92b059a13e01c58f214a8152b1e2fe9520904388c61482810e301089b8019aa57c42557a00ba83306a0ee4ac1feb832905df52cd5b44dc0067a42a0c86010c8321805b00c843405f8d6ac00a00a15be0a401ca5c9d1fd5c4fe8eb129403fae541066b4fe1ad819a05723fb56a3f2066d1dc018a2067bc75124dda028000c84041063ac1f818e5167062fd79432e0ca01e95f43b0450b4eb8f43b053e85e55891e0bd9ca01942f80063b5b94c906e51850b4fcc187d76b))) (cond (Nat.blt j 16) (cond (Nat.blt j 15) 0x10657763f76ea0cba7480400654ee417c8ba0f0019fe5e32be5e5066cc19b700edb910418d3b1ea14b8246536a5fc1007ad52f77753d53c872a056b1b81f01dfddc41813a4183553c762a05ea94b0c2a02a1297b0f8802614dc12018b12eb2e1421060b4b8d775ca64a04c9cde0557018077b76d5bb2b671395e9d4a495bd066ac19af7a1527060c41a21069e03260ca010c98428055190f0d841a275f314ef418ad3fd1143fe2bd4c197f30ae8afcc90dd4c950dd8828156c2e6fea62090405d380cf8032614013b977b52143857f5ef0fdc868041a227a052200feba505efc19f94d5ec1925214f2e4a81921ba0b0433ed2e253c921a04df19c803e32ec00c975007fa990a4136956101eb9fe1dc93e1fa81922067c8c8041ae2f8963ba2b04bcccd3fa98ca4153601cecc85d82c1065a8bf51a0bfd0d003ab76d4f37734f5067b662990e813eb2aa065b10c8a9cab4bc852b401dc53cd5cffae9da4173a52057098ba74a07fae98a41feba64905a958bcec804674be470063e9e81df97a019f872e4f64711b60cb8718057a50891c93ec1e1c4f71f41b95e31bf6f1feb9329043072071a8cb93a05e8404634ba063d9de93c97906c994f41f11b65e01bc074068851b4ffddb83a1df13e01d5199fe818265d480db4ce0690032dcc8100c7651044e16e018ee7e8853b92b04600b8325059d09 0x1068b1d9214e54ac173f6eb220064a418335624a77297ab0a8643804021908c11002550d413fe1e6854b91b048a09dd68c9e0a804ac04fa7b806a899d13f418286ba6b00a76428047c44a56849f8006ab53e1ed81aa06724fb66a060995f99c13e81ab24f94ab4f223e062989ac19265fe060d87d0595b91cf1ce1cd1280fcde9025a027d26266c2755362746b80c01ae1b813b6adfe954190407e57c1a31061edfc5facaecfc15cd5c419f9627625073320792a0c3ad5ef341c662884281428feba21904433153cba2a055063e96ba58ae86c12fd01f81f995b1880bed94a363a067c1888ea01b109018f44645ea06a80032594010fdc658043f72120100c98420402a611410fdc80804032600810660699df9559c19c19f3061bcf901ae24bb36d330064fc3ae50e010c196418998a420a0407a8063c92e1dc0d841abf3fa7bc5627e2564068f0be90ed14a22e62fd952a61b07fae9864101ecc1abc32a7b953f62d3674b53f77bf561061061a4ef8ad4ad81cc193f5bb0659418eb7f5942ba0b0472e22e1063c8306a94ea9d7290e8137c3ad33a5a500029909c11ffa9886416665a275c643a04ea40985a42b0617250a81fea4219058ec006391df81908069c92a8fe5d8800688819f30684f17b35b527d5350641819bb5e95e72e234506ac03d4021509010cdb9df15881896c81a70) (cond (Nat.blt j 17) 0x11bc26c7bb069ec19e146a0628e1ae50e81628531a0432e18a010018e31a61a006d90187b061e57c5b8d5b13f97dc5d07981821555ac182906bcdb955b818f92be4740c85428049108d2a16d0ec100b9427041b29001afa0669c1877061d57b5afd5a13e97cc5c0186f5f517d5ef061cd59c182506bbdb855a84d4ab01b256e50ca8528046dc19e14a4c6c127d1b2feb9319057d19ba9d6e4ec117a0158d3d55e8b9dab968419e6065b01876853b91b07fae14e4100b853504f85b943a04194c42015f1a7c852a05ee20c6e42c1fe93109050e8ab9cb20c6816fb001868061996f9ac14e53ad7905841860061914e1fd81ae06b253b1261b37eefeb921904197106394aa818151a4310c8bd43188420177c2e900c6524044919846803f71920172e155b29b2e4a81a6c852a055c4193c852b91b04006b8c18be2a3065c0183e5b85be166089a0ff45e97818e9bc018f012056042e066c0052f7ed06addaa54c8681db214a81ba8521904052c7ea06ad1a994bc183a065a055b45ba5366a05bc3f82640e367a17d638064daa16e46c10fdc628058b2146810018365ae6a0066c8ab468a9db216c15bb0a7620804fc88f8019480010bc1f36736310bd066a45c02fe14ae42c11202a101a840326144106add489f801aaa67c525674060c16a19e94901abc26706b813f0193000953250402614841 (cond (Nat.blt j 18) 0x12f25f90a764180438819b4006421105085942c15f537c5130018795418b16255b7061d5672b067941863068dd7d5ddc0061e14062c18916d8187455ca818e463c72e5b006791fd802550941370775061857cc0061d81bad4818ae6225b4061c93728063898e9cb16b819e22b0221fe9542905de5fcddccdb97c4183f00187406bfc64018ac62072a2b71bb5b2061c11063818e16b01baf09ad0ab87fdde1fc8db4006bf8187306eb8186d3c18ab5ff72906c90036e1c810fed8780418bd6355b10668598c371d0e0100ecb9104ac86d8192b7b1066dc1a315ae5b46355ad061acc72106d8994d63650a7421804037298814c1a3f7e974cb52a04e0feda38047d9486e42c12f6d86e95b04dac193ba3d862a0579019a03305e3862b91b04006198032a5d81061f57c5bed8dc19217a7066b568c186100cba7205bd81c8d30015084c1064a4371d920100dc764045064cc03729801360a6cb54a0401766e2063e80062a5885bcd5f4196d063e4183777f0feda68046daeb87a04369d0e010002e148c1063f99d179018a45fc6ee578065a019246e4067e818f407377aa7cb54a04ab0cb56cd0d94828101d8c2a150e015b416c230005fc2002e81f16f96a95c01b25063f818e806280187e6e806be0182e2e35f65716ea5235735fc6e2179641b6917f1ac1ab1a41f8199d818ae0638bfa54c641 0x429c19fd06766106833a0678c1a400639028018fc670064c1aa19b9de989019f436863c0620b106fec1b1a7e20095433041a210688dc8dca58f06065fde060947d8ce02b41b3f2613a90fec768059c89067a03630067814066b76e94b05000192c6a4776364620067c1c3e11e80734f1d3a4ac1381c00062f82ad47bc067f819fc067e019802a150816c1e418f5669064a5a85dcd7f419ed2a87199dda5d8c369d4e013b13b23a2543910b0550e486c19543109041abb543c91b0456aa07e06970c068b819b67260a6310805894cf8ee29b71528106907b2d9a3ee48424101981d81da9be98b5c801beb064819e0ce17d019e440192262c00eb984047988c47dcfeb7a0773fa5e81b76e95b0432dd8e01066b57f4ec06dc18add3a4ac101e4419ab5fb3ae2e106074cb92a040062ac906f881e019c18e36375e90629c1a1cf418f766f7615eb066ec197706df988d89c01d90d8100a764404029d908106780bf0db988d136f08ca8e888cc19e863806ba000629c18c18bf63373d67908199ccc006cc418a607306589fa018818be6325e40628818c18f266a73c32a5e6066d832dd0e0100ba74705f88187e067b16302a150a0106ee89b801d50d8162c734069a81b7506cccb959d111e90dc7538051176702a14860134b61b81ba81a819018419c18819802990d8154298c8601065f0371d8e01))))) (cond (Nat.blt j 29) (cond (Nat.blt j 24) (cond (Nat.blt j 21) (cond (Nat.blt j 20) 0x5c7a306b858f418fb0bc7b163767773f0c9060b4c199ecee8dccef81a733f83b33b92e0541b90b040063f42e419356a9065a5b85ecd8f1989a7a1063dc606eb82b02b41bf00b573d6ef63b063e42e8e858f41a2d07907a066e4183b069941be37b563e7ad00a865605b89eb819e806b90290183e0e00e60b0da6e95b04f842f42c41f41f819f907f3706770a0161068ccf899d82a42842882d4ff42d00063e82d819326a606599af9ec18e58fd777e069881abc63806f81ec818f663b0bd0b77ac6326721018281d9d8db99e892950ae42c1067acad8dd82c0de0ddc0063e02d019306a406591af1eb98dd8f5577c2819b40698116a2636063d02d5ea81bbe7b0639630067901beb67038da8b0065432041b3d060959ccec8dac1a6b067a40194c8012b63ef3b50a273673ac86e95b0432d50e010dc86380550ae46c100b5425042f4abbad4842410018e906dd99fc2f40063b82a8192667a064e9ac9e918b58cddc98b018ea0ab7a006f859981c230708437ec66a06706898dc19a59f8fa027e40018ed0a9064959e419396b17a362d067f419b93603b30763b42780018ec0a8064919e019386b07a262b631770066a0182e07400ecb80058a418e70a836f62b067ec19c1a0182906ec5e8c02a1d58100ca75304032a14c177a06eec1a26068a3b23e56c1727ca8e95b05cb8f803fb29a01660 0x16e000ba63704fe5cd066b0063c28cae46c119db2d0e8100a632604371d8a0143a06ae00064f43e419756b56419f96e97f906a850b419a97216ba19ab01bc3061a41a630609c1a3b06bfd9ec19390fa7ef06c94fac80e0070f29b2d0e81001be4064ec3dc19736e72803b654c17b4064d03a81b019f606a881afc6b27f6581a7e42a06699bf9fc19e59fdc819e019360f77ec67206898fd4369d8e013ad44f6b6854b92b04917c21a9cc3f23ec062f8a0608b617a52c13ee7290fd0bb0ed11086e42c15ddb2d0a8123600f950d858a8f614a810019320ee065a9aa9af9fb8e069d9088197e6f67e8672070a8d899c0192e0ef7e466a36d301950820119ab9eec1af30668c18e152e42c1068dbfa508241060ee9ee50e81062d0fa4f88c995028100192c0e806591a90667b6b8065e1bc1f899b01c2420cf0d9d9ad9c5bc99a819280e97be0dca6380437298a0100a763204029d8881068981834062b01ab86786760019270e3064fdacdf8c3069ac19736eb7bd66706ffccdc1bf8067ec2cc29d50e0161eb0006494384193d6b166306484389edc19716e97bb66466a0627a95c7082c418237fb6a16400649060e0064f1ac019706e87ba6636690617a85998819200e17b63a706fa99f09d818aefe95409045b0890029d8901728541a04859502813b20018ff0bb064ddaac196b6e37b563e664) (cond (Nat.blt j 22) 0x176307906b851b450608c18270786f3073075069ec18a9090b9bac1afb06ccc1b2b06cb41b2f45bf845980ec76f540065f04e019b47286ba065e04e4182e067a1d8018326bb6e17626f4060e01e01ae046c101826073075064801c6d060881dc1a706eb6f26bc071d10801a3206d910a9bb0b3b1b94210904bd0c75cb94a041a7a0fa19db13483a40065e41d44d419b172506795cf4182f6b86be73f6b7065d44d8182b3fc068bc1b61071a9bc41b3b068d419730ab7c18a5069fc1863544b44f8b06e8509cbc81a79104fc2f8369c8601169f2d0a810600626e6001976132066b9c8819e273a060b0fe81c67068b01b3e6b4065c84cc182821090bbc1a760cb753805ad1ae9ced16eb0a76c18a1069ec183f071e81b37060c41c41ab96b5071b5bb50b0ed29f2e16813a106f0a75218041a6731b89ef94210904e9dd72d0a810cb8428043c080bf00196f065a44ac19a76fb066edccc18256ae6b47352c48c4d1b940329d9c10a050187a069d01838069b01ab674182a06a06ac9ab81c666a63f2068e81c3f3ff6bc06bb01b2406bc018fc06bf032dd4a016eea7cb43a04369cca01131da7e95b07ae3e52c106406f96dd7a52c10a70b7c75e94b04371d4a010019650772c1871069ac182f121065f5af5bc4182106106aa42d950e01066801b2e0cb6308041a6106aad0cc19af7277f92fe (cond (Nat.blt j 23) 0x41a3f6a65f45672e0f650a8126735489fb018360d8752804b527641a0617259281964ba1b04073677b27b76b067c5dcc1aa35f8069ac1c73071d41bff064bc1b734e700a6213048fdbb9581fe08a9ee18bc18fa6305ed06c819c019490076530058fdaedaddae1f8de9c3721d6010dc853805fc6172e528106c8036150e01227060ad4f03fb60e0100dc832040636136071c1ee00281bf5070c41c2d06fb4fe03fae12010feb8580468419e334186900b9842041c7adcfeb8a058e5cf489588db981c65069d419e5064841bab06d941af3068d57a9d9c00c840016e06760dc8658048c16f81aab071aded5ec55883721ce016a8a97531904183512d63f500066e98a02071f5b95ce01a6e066c9ee019e05e5070a01c2406f905e819bc19d898ed8d08b488018fc0019b9066acf06facf98032e5d816260db8826f867006aa01aa606a903f1bcdcd9c883ec183c6e85fe060d9bfc1c70066984b818626eb7782b60f96ba3280019b7358941be93e4b87e95b05ba01ab86f2060d83d803ae50c162f071cc026151c106cf01b3406ce9c9c02a551411f975cc41c785f9060c4183d47f0dba87805bf81b282ff0c183676a843a04facee80181bfa06ff85c036e9da010dca76806e9fa52c1dcfebaa040065f44e419b57296f56bb071b81a69067a41839060cc19797616bc4216bd13a6e2071d4182f 0x48f000b147876a853a05fc82b40077072941c6f7b77a27607e706abcb9d33818b9062cc1bf1063959f866ec6f106c9c1f8321cc2017f4675060a001d4c001eb9fa6b05b9fe994c24101ec81a387ba2418ae07199184e06da01aa6662061b803721c011b5073c41aef737a985219041ab8062c8281dedf801c018ee7347600075322041bb75656ab064ac1f419f17ed061d7fae842410dc8528043614ca01066b2172d0e810019fe070f8606d81dd5ee9ea81a3200ea9460403ae90c106d981a01c606ae095e1cb0606791c896d48073c80067070ec307775a8de9c1abf6347727b752330183500b98440407707a566b0cba958059a419f6060c8007185c9c9c19a01831067d49c832e90e01066980071f9e846984a62b04eac1809a1667c06e2be64182c729069e01981cb0070d04c9a99dadec0ac01a6e062f89070e01c3e5397ee7f6060b832e98a01064de52e98a8166306ce0e985a62b05c856cc9a94bc906eac2b16fd0480071e41c7b00ec94305b77b263459dc1a4ae5487c943a041826723069c81801caa06be837210e01070b44ad9fdd91ea4aa419ff7a106ac58981a67062dc03b650c1070c01c364f426d0609818227e67ee63d06cc88ea13258a813a2942ba1b0466fa5ac263065d9d72d0e8106e8c2916dca2169949c361cca0185d942a05fbc3fb61601018ddefc19f7779))) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x17fb241aa10608c1b336a8072bc1dc1bb17e6060ac1ae9072cddfdcd57c57ac1b6b577062a5b819f8bc01869103882d418f70629c18a506ed4af57ca17258a810b85ac0b7061d80361d5010ab0b50ac0ad0ae001a7a6e82dfe1cc81b687a406cc1a941d01cb077c5e818bb4187800a953307fa94ca417e1060995c818a46bb679069f1ff8377f06bb81cfe074801a6e060d018a8061a02e880c8530805ca1d8dd9dbadd91ba41881923063001cbe236001a75073c81a797fb00ca9830403b2a501069e403fb29417fa232001a757f7069dc1a65061a41c7d2e45677f9001a620e6242e41cac7a006cb81ae806ab81aac6b6063b81d28068f93cc18fa7a306ef818bc11dc9ec01b601b47ab1e6063d003721d81060bded8db4eff73fa62811af3eb1b1001cff069b5aec18f57770728c025d94c100965370418e9063c41ba906fb41a2706efc19696e56681e16283b806ec4182d6273fe632941b07ae504241001a680be6b6071e82bc2990778074b41d2b06c981aa806a9818f06ae063981d20068d93adba5de8182c063c9dec1bb806da86f83f4371d820100dc762043cc18e87a206cd81964068a9e981be606fd81bea06fb819660bf4600d754380460b576a852a06a32e5281ba8f94b04372a1a017e11018a9146261002d82c82cee9fe52c17f77bf22a0fed7680418a6d7eb85a07fae44241 0x41839075841cf10b57ddb819df8897200659d9bc7070e5eede9c1cff077a0cce5690828100fea65041bf5069cd99018220619c1cf595a642a057e17fff9908241071841aa75f90b407387aebd92c1001aa70739c1982bc1be9060cc185ef036fa06585ce41bf1641a6f660073adda1ff81863074ec2b1eb5ce82c5e841cbfb97ea4b04006acc1b17070d5cb41ce90640ad766060c41ab7060e5e7217ba06ca5eedff018615ea062fdbd85061bc18a3b9ea64a0403219501070f5ba9de9aa41c2f070b6e1ba92c11c3c800607f8060f579818bb6f2061e4187b073942a5376273f068070c5ca4182d06acc183569b7b606c941d370f3074f418a328192906dac1b35064ec3d01f43721ca017b27bc7a5066a08c019f607d070b01c2afea3219041fc193f85c943a0597250e8107e063bd9abae7e92c17777797a00dc652806d97a8ec1dcfeb6a040069e1706091eb41afc0ea074d0187a7ef060d16f418b26e9061c8a076cc1be2069818c41d6ea984219041cbb07f738781c27441aa9060ac1b3b6b006bc41d2b073842f18e418af062b41bbd2e51075b52fb00854260492fc5e800dc852041935070bc2c02a198c187d0b60ae63200025d488112e7a175c943a041bfe064c80069c507e8060b56d818a706edc18a9061adff41bbb0c1a3962a06bac1d25a975219042bdda82c57958f81c2a00e) (cond (Nat.blt j 27) 0x10639c1d3d125179070fc196b0dc54380520cb972806a5c84241063a83ae5d60106cac18ad7a8070941d63a952109041b72076b9da4e9418f218182206fa03070b9fd02065d819207aa133676341884e0006ca418ab12b06eec1dad2a764196913c13f06dddce9ef00075fce8db919f036190e01064a763ae5a812a400196106448213810192b001d7b06c9018a637f063065e81ba6065c0594a8819fa065901d220d85218041824374720137001b22062902a41da4135087521805ff3e9084241066b0f75c942a04d26d063d5dbc4a0ec003721401001aeb06bf4187f06495de81bf70ff06d941b7706ebc1caf075fc1da173c701db50768c0261d4410c97538044b818ff072a41ba306ce4ebd4e4eb5806fac19a97ef063b418e387c963a0421cc8601973ba2b04f6a085d973a0448018ed1dacd9ae592e82c17ee217640a06a50842410d87218061f250a81001dec06fd5c8e1f2592810d87438040361d1010d8430804361086013710f0962ba0b04006cc81b7c075b9b9d98c3f9bf18f9a983e18ac21508601a6431090553258a81668a962109054dd88681001b2c00a643305add9ad8f18dcdcd9fc18ab001ab0073d01bc183c0609c2e1f941d6406ca8186c06a06277131c8c196a672281c3c00fea4505ef419b7070d5ea43fea6419059ad9c57c17a99cc1ce606bf8df018e4001aad06c (cond (Nat.blt j 28) 0x42aded81d7e0f31bd4a1574065f019a400dc760044a87feb84290418b9141950c6011210628a10e486c1d7eba5a055a418a2001b627b0075d01c78071c818be467001b617af063bc18aa067a418730718c1db8077e419eb1b0066fc19250fb2e406c8d188aa2a12e4ac1254c75fae1281069c4006cf81db90a17ac075c0ef50076d418ec0629c1df60788c1be606df81b7c067b019e6066f019b0067a09f818fa061c019221ad07180ad03e0a06780b841a3c06c801aec075881cfe2d2a490798c1c74071b98c4372152010668e14f24ac1122066c81af2ba8f95b043ec18e5062edd32a4a8184ca92a043f035d08601d7ec84a040076c46b018e4061fc1bae066d01b76276066f818fa1eb06ab01e4371d860106b8eea484241077dc1bbc2aa068c81d3847f070994c0a9847b53b3066981b72065d0b0f0065f03dc18b8272070b9532e4a81061d06d14e81e2c0818eb0f11a61a30018e0061ec1df7076a41dea066f068419b40f253a062c83c40074754a92b046a418711a800196f074e41c81d61075ac53bd3ef060fc193b062b44a5dc818eb06ccc5f41c632818b51972418f10c4064dc5985d03f41bb5068a4ac41c25074c41973060d05a5cc2172e9281166001b79076cc18347723e10609419b9060a4182e44182c001da706ee01cbe06f00eba9504183b062a41db1074d4ee4fac1937 0x5aa50fc03219101065d8197a1e1066d019b27a3074f1da86f02f84a019a41b7001ba91ff06eadfb03b1aac19ff0649c18f306f9c1a27063a819611fc00dca74048f41d0ce45941b3676a854a056996b41cbd76a521a041d2972e4a8107c00dca5404007ac01981ba506091f983981e374912a22450648418ed070ac1be106efd006391f4ee4a1579077c41ded574363060073b56a4032e49810705c1e44d773fad68147bb54e92b04006dfc1881ba106081f89fb41e2706fac1ba312b071f5ed0187b064941836071850cc4a81bf1062a8197d08196f1e1061a01ca70728c186d16a00196a1a41b51a6066a0197afeb962905dd81deb1af0fec858040781b7d7be2897680be6e07ad0085432042d95ad5c07063e01d950e010788449662950e810065423041829fea5429050a8186306698196276f17c73617e643a21b05dfde84006291ee81e2c1e3067f80076941ca90729c1ca54f316d53f7b9067f47880079fd506dd1ed41da4078a01de90648018bb078a81e3706fe81bea06eb819f00679819fc4bd062cc784b067d002a19081071eddb81c350c6421804031951011c1db906fe418ff063bc03721d01fba84290449d4f81b2f46e6c20728c1c7d4ed4c0062f018e14f2cac100dc85404006da418f7062c81e2c06f8418aa070bc1e21067cc372a1e01079d41bf04b3067981b6a7e97ab)))) (cond (Nat.blt j 34) (cond (Nat.blt j 31) (cond (Nat.blt j 30) 0x46d01ce00ec7538052d49986a46c46c0197d0bc00dca85046a88fc8f00071c4182b066ec8c088c1ae57ec077b418f0004582b41bec060b44b41c3822307d00dc872048b81ce526106b9ccfc1a670659c1bed17506b8c196f43e072f4dac3af617a92c1002a81be9061a04a935ee07b801df96ba07bb1ff41e230085436041b623363ad068f11065907801b81e6e06fa85c90b03841c3c065b03dc1d9486011351700cb9428049066c019ae066d07181a3e2291370dc8718041abd06ca41b67072dc1de50e87ef069d5ff9dbc4e997250a81062bc18b2063b837194e01b65ea2b044e800a2122077c4b6b206ceccbc1a35284066dc18ab7f5066ac32590a01077e86e02e4193c07990e943880321d501062f019e7062f9fe0006eb81df80ff1b60b7064e85a01c28201fffa990241ea6fe4b042b83abf908424106294325c8601b97e42b0400f9079ec1a34063068e1ea55f41db2001e01de735306daca243c403215101181932079e41e77068c81841a3600c87510431d8420107e0ca86180419eb618420a0598000c3ac1c81bb17f20f2077841e63062d81e3706ecc4edfcd90618419350738d18c187c13a2ae6f4065edea1dbc1cb36c5e9eeed53a8ac17b8383b0294007014b0c84218041ea50ef00854230418ec0618818f506ff41e33071841bf706edc1baf1370629c1939064c41c6d 0x1066b8197922a0b807ad81de6066f85e41927421760b0799084241f642109041ab90c974280418b0062c418f876e773078d81bfcfeba609045d9086982c10cba428040070a05ac18760eb070a818a9074060f82141eeb064cc4b019a606d068981eae070b11b819f40688019ae13906b063d06cc1941927064a44b4186317f068c89a88fc027d0610730ea070a4186a16a0798c489899bd088403a6154106a902cc20712bb066f81fc027b06dec55ff3f01e2066f49e00070909e9e0087547041d25064fc1a7d061c43981c25062905981bd8a8a981efc078d5bd81f28694a8b28192406da419a1065b41d61072ac1c61070fc1aab061a41aa10b057b3dfd81b79009421307ae5086412a20658d89c187b5fb62e078941a3d56c0bb073cc206794ddcdcc79c9e93a46f479479019b11889c006dd819622a15632aaeb42109049c29dad0ac176a842a058dd898027207bd41e66079893ebb23e52c10ea066b46e49b89ac006fe89c04f41a7445484021d49c1077cc2f01bfb060f0194182f859642a0520619818795ff27b07bc41e2a6eb07bf418f0060ce617a92c106390d065d419610649c1d35071fc1c33069fc1a750a456f00eba91040194840100ba8470403aa51c17e61eaba421090403ae90415fe23d06d9ee7a90a81533068b0186a5ea271066d02a81df40dc721804d954eb1fa90a81) (cond (Nat.blt j 32) 0x16bc4b7321540b042a14ca010032d0bc0081f00181de100507ea00141fa900507ea8039c073d403d9067b003980678c035772d00c59cb402d50679c048806cdc049c00ba94304041c00ba923040381c7e00d07d9c03c4ec03818f300d06cd00301b3900b073980281d31009075980201de5007079800181f6800507da401019b3004068e001019eb003067f80101c7b004072900108a0028e800241a270080719801c1cbd006073c80141d25004076c000c1e2900260007a941b0185d067c49b4197a07be41d2906d841da7065a8906bfc18f7063e0193f2018b67b71af7b8103223eb9742905ee8f01b26b07a8df067bc1a86062d1ed46b655298ac107691ed5ed8183d065dc196706bf018f4066e419fe1fc074986cc1ea6079e81ab052f52a1670cba64804c078853e1edd886e82c14f854cb62a041a3701a0655819ea06ce821d08601066d019f907bc5cf41d2f101c6d069dc1e75070ed4a14a939e5d298ac106eb8700afcaf002be4c02bd0668802bc66200aec19a1001c367ef00ae4197d00ae16a002b70ca76180402b50ca721804007ae8f8402b200dca720402b000ca76204007accbc402ad405729073ec329d9201072f81c7406b901ab406ae85060ccf9c3729920100654300419f4067b038802a9305d84077b41ab13ac00ca7660432990a01001c2217307989c8c1f35241e6c (cond (Nat.blt j 33) 0x107f0ae62a5540dba628048071a41a77442832079841aa75f309bdc72f15400a307c0af0a0c41e3c73606fe81c266fe11eb5a9c1c76071f01935063958aa54681073cffa544241001e42b0282e7330708c1f2f76963a952a057c98cd8807072d9bd8007407b0a40af0790780a70b10aa0dba638043ac029d8dc124282a078e41a7f5eb070dcb069bcc07185f06cd5bbdda8ba5bdc507cadd958ea14a8152fb85e92b050c5482c15fa6f0072c0007507e0720780aa0736eb078d41a7b7a24ff73a852a041c68066d836e90e0107ab6eba55281001b81e81f01d029830699d707ccce071c4c6e7092e8389be582b877e4fb001c41a41e41b5b06e741f3200ba86704c071bca06cacfe01a650dba648041c365f6063d41dbc1dc84da43f02077a0da01ea00c1a386ff001841e01ed0ed1b50e90e0007607207b07a07d9109da941a37076f039d50e010648c03b1d5c106cb87801ca25ee175c54e92b045cc7a80077077a8400e9425041bef6a05eb6e00728400750706fd46efe94219041a3000194185806d4c1c819c1bc1cd7b032dd8a0111bf9bad3f8e8831d8820142d0065202050b97e00741a41a81bc1a364af185063d41c7413ae150641772065410805dc00681b01eff4a663b6b352201906b07bf803aea141092901be56b13b54636ae72707b8c362107c9405c1901c01b1af9cd8e9c1fbb 0x43ec3b81c6d0799c1c2b06fcdda950e817a806cb81aad4e006abddd50acfbcfc4fc0fe035d486013310039c3d03b43cc18051357ed07dc1fb29ae50e81a76d95b043698ca012918400e70e90f00ef0b4382f03a03b42c4707d884a8607e801e50e168c1cbea6b942a069ee50a8143919e80f064e43698860118d76306ac480a273d328541a041f6267f6a1003a02bc38820a1a81e75441f6b76f070b4f576070fd0070bde941aaf072d400bb0e70bc0a50ae0e10e30b6203a5f9556bf073f81eea072b95d41ab512006f98036e9c8177b0feda7804507de01c2a070b01eee0da6438076bae1a81eb8f54b0400b50bc0e10a80e40bb7bf6b9072a019673c1b5da55dc28330757e87e46f4073993fd4840402002e82983882882fce14407dc81ad0a95d42831072c01cb206d86b942a053f02a1886016f042b7e4067c002c28c2d82f0cba6e95b04283d079a1d881c20070c840a64318055a01c214fa06a842071b41ca7777063c01f3d073fc1823381cbb002802cc2b42e41e660959c1c2006a80283b760070c1ac5881985edd8b9507391c9000a60ad0b207f0ae0b80ac075079941bf90a0e9cfc2832078f41cef06a801c2b0a863180454ab0a842180436ae63e7ea62607431080400720ae0728c1c6906a8800a70b30767b106799aac1c7e002b82b41b9fa5fb5fd000a30a007b0a20ab0b6))) (cond (Nat.blt j 36) (cond (Nat.blt j 35) 0x41ea67f56b8071c81cbe07af818a1268371101c3277216616e3ff27706d981c6c07591acc9c03290c60126e843b91b05df400fc0710ed1370fe1350cba76805f901b6a6af52d276074f81d6053326b5313fa273072f09b0007d283fc4a81bc4a04ccb07afc1b25072f428ae0624a106eec1e793058c1c2d06da53fdfc036b406bd81eb306b071ce992e4ac1061ec1aa4001ec3cc4a481220fd13347f381bb976d2c1b3f311bd4ec1a436990a0100da644053f83690860111e8d4b41ceea4cb52a0437290e010038c4b43e8183a4f40725ae6760049c1ff3061165001cc1944803f84844a43fc4ac3ac49c4914601bb14772c1e6fa63b92b044e01c2206cf93d1df047640da8638041ae906cd76a3a56c146453b43743f06af51bd0e41958064142b81c38001843e84803b83f04943f43ec49c1e6b13506ffc1b3b4f17790da6318051e40218c941771074a41f75673542a41c350d489d9da8d4e1be90d01b3106ae91850da9b2d0a8101d0f90ff0ea0f80799c4c41bfb06cdd3b69b2d4a8147843e73f06cb9dc1bdc00690ed0f10e11210f70eb0f60fc0fd0ff0f50b80f40b60e90e83831950e0106ec096bf079984bc02e9954172b7b5006321205da81c7239db298ae42c13370085325058e1dbddb82948a8ccc21283e206e919c01aad32c06abccd01ab17773f3171003d03c150f90ef0b2 0x5f9c1eff07607094a8ceb0407ae41ce706ca41ee107da41f7106cf02071b5ba50e8e951cceb4016116416816f17313e16d16912b1670ae5c47e60c1eb806ca01f7006cec1ce607b801ca47e5739075a01f680a106d901efe07507090a88eac186b07ce0182206ea11c91d4eb0fc835d4ca010059c2b06814f01c6a06e9800b913e17016613906613116f50186807e4bd5e5381eb517f071a4d081a7d0e80c1a9dd05781eef0a7002e04f84c0195334b07d4bc076801f3a0a6068069072b968c1f74004f05b42dc4dc2a44ac1904bc4d85b85905a9230a07acc5f41c6706e8d4e4b07c4bb0660da63080418655e206fd018730e54e3067060a419836a19201638210a041eeaa82b91b0435d90e0173da82a075dba56c10fed73804013313b12e16212d16513a07aa85d01c3e0dba73804183c5b97b35ef0bc061941a710190ac13113d16316413a12413916012b1c183b5b80714b006fa828bb06be01c1d9d30a38c1d3806ea63b91b041ca107abc1f67071cd2d91b8546a007632405e9819e100431030698ae46c14a947d06db1dedcd5ca1eb80160126135128720072cc183c1af06ddd1a000a612a4c4a04c43d04dc4e44cc3cc4984d04944f04f41ad2a81be400ba653041dbf0666fc4c28b607b9c1ce506cb59e490a2d028b27f37700cb642804b072b93e4dd803190d0100ba647041c78) (cond (Nat.blt j 37) 0x10a4f82873062e03e81a606350719de8c32d4ca01085cc862707cb001bc0b46c6fc6986f9da85b93b042dd7d836a0ca01531b90b06a0ee46c17ff00863110401701ac1a51ae1b8242b86b41846e5de470d7632805dd81ffa06dfc29335eb76da85a059876a3a52c116362a841a06106e42c10069c5fc6cc6b06806c8377107794293006da1dc9dcc292e074941eff0a0ac1ce3062a92e989c1d40085e4183e0069069921ac1aa0eb17d1b117e1a10608c180afc1d233e807bf41ce10c1be509dbddc01de31428293e9062a1f07dd50bd2c80446ac69468c6a45d45e83a86806906c0206f901ec18227c1d2207bf01ce00a3ecaf8f9c1ef406e801f3a06084183507bd9dd55d81b640608c2d8b88f802e01eea4a606d953840406a86906ac6b468c5ec5e459911a206085e07484406dfc18250a3e84d0af4f981ef307ce418200729c6ec1c3706d8002e9d54172206d84ef81b633e609db1dcc1b624a3060a52b129401641a03c1fef07fac1b744ab005f05e05e46ec6fc1ef207dc1dac18a30a09002c69968402c30dc6438040305ac1d3a00d16700a86320403459402a1888100d16300a8612040345a41bf900c0ba06fd002c2e43fae9a010090b70eba6480401c2d43ae98e010050b30eba6280400c2c43ae98601005885944fc5a45c05b84b05a05a85c44a84f42898061b01f391a8141b65 (cond (Nat.blt j 38) 0x47ec3d1d1e61fd1ff0795c1ca534186d0f82897a46c306f8d5c81d736818b5334060f2d508424156c6c18690618801fb1fd0741b40a31e42150728c29760769450ac062cc18b80d7e9932d4a8106db018770658cd074d800f01f90740751e20768d30728430aa062d81863243d1de4183d438521a04183e556a01d34003b86bc7d01a41ec7b86b46b87bc7807dc7e01da10a5c8377e4470f27773c1c7f5b676da83a041d3c062cd0bc1f7c064fc389dc41cf05bb060c08908b01d7c335070901d2a07888cb8380cb4384183d001cc7cc6f87c06d86b47d421418653c1c7d0788c183377e062b4bf96d01d6b337062c81d7f003ac6f551ae3840ef071f2d4c842417a006082a32d4e816001e94521f306342d0818a90a1bc6958994a801e8406a47c87981887c01ac6d41e07ac39c80da853805c42b1ff16463a842a0402e14941670061a9cd01ba44fe6222bd060dc590183363a921a058ea0868173bda8e92b0400e01e91eb6c6fca1e40650c1f371003a551010e356e5fd4f952106dfc5f05c01836001881bc1c478818c81340a1d45b94b4183517b007906bc7986807841881f34009843105ea81d390da843804a0da831804be9fc0183116b4fd638421a04182f060a000878536ff006b85e86a521be1bb0b70a1d9e8420a0e9fb428347a5629772185d42ec01ad1ae1e0446f46e9e84f0a0 0x10030920a19800c1da500306206fd000c7d57f00081fa2008c82d83a45dc8e04c9b22423c2df1f728c0ec07b9c18f80f4060d75fae9a810f600dc732045134101b670f373ca52a043c01ce2060ccd9c1d6a32d5281007bc81ff0a0d0283c073075c805c2f590bf1c29c8dc9951a06a81ab6069998aa14681079d2146e42c1002072e800c2ec2e42b02b45f80088c01dba001bc89049914c8c02842e48948c428bd06fd45a81bf8088fc306c12a46266406ac1aec1f46f81f801f722c06e226076911a8187e008b47d81b88b910b71f00ab0b10a50a2ec5a01cb55a2364060b1690c063943b94cae46c106ab58aa5068111fd45feb54190763ad4e81008987c48a41e81a07f83fc88c18786b4686dc1d41926007f489cb0a50fe2291f02280a2d45881caf57c33e060995f860e806aa01a38a84b91b041950c2015eb7ef120570004310105fbc360c420106906b00607407e0bf061840108881ca94ae46c10020712206750021ed063dc0))))))

theorem ok : empty (outer blk 39 700 40 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_case3Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 39 700 40 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1131 : CC8.value h 1131 = h 4 6 11 := CC8.value_turn h 4 6 11
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1435 : CC8.value h 1435 = h 5 9 11 := CC8.value_turn h 5 9 11
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2509 : CC8.value h 2509 = h 9 12 13 := CC8.value_turn h 9 12 13
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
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
        exists_eq_left, v3038, v18]
      cases h 11 13 14 <;> cases h 0 1 2 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 13 14 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2509, v1131]
      cases h 9 12 13 <;> cases h 4 6 11 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2509]
      cases h 9 12 13 <;> decide
    · revert c9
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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,false),(3038,false)],[(3021,false)],[(564,false)],[(3038,false),(18,false)],[(3038,false)],[(3294,false)],[(2509,false),(1131,false)],[(2509,false)],[(1435,false)]]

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
  (cond (Nat.blt j 23) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x101edcb21090400a9dc921090400a29862109040132b952109040137f432109040135e432109040133b432109040131a43210904012f643210904012d54321090404803fb70c101000fedc10401403fb2d4100400fdcb5040000009f04600edcb10401c03b7294100000033c100edba504006700000df0403b72541001900372a581001880372a501001e402e61d41001dc02a61d41001d402a61cc1001cc02a61c4101300b98650404402a6194101100b976504007e00c876504007c00c876304007a00c876104007800b876504007600a876304007400a87610400727c0261d941001c1d009876304000000ff0403725541002b003ee5541002a803ee54c1002a003ae55410029803ae54c100290036e554100288032e54410028002ea55c1001f802ea5481001f002e61581001e802e61501001e002e5d50100000007c1009875704007300b965404007100b965104038021d954100c008765304006b00b954704006900b954504006700b954304010021d8dc100000003c1008763304006000b95350407802e5494101c00b952304006100a43250407c0250c94101d00943230406c0250c84101900743250405c0190c94101500643230404c0190c84101100543250403c0150c8c100d00543210401002e5454100000043c100b951304018010c8541004004321304000000af04010c80c1 0x45d7b6e546410089c7d261d94641005b05d3b72d0641005cbb7290641005b7b6e90641006cc5bbb7250641006b2a6190641007ec7a261d906410059fb6550641008e3ee550641008dbae5506410078261d50641008cbae54c641004db72e88641006844f3b7248641007ac6e261d88641004e3b7148641004cfb6d48641004cfb654864100893ee5486410088bae54864100882e5508641006aa61cc8641005aa618c8641007eae54c8641007fff90c8641007f7ed0c8641007efad0c8641007e7e90c8641007dfa90c8641007d6e90c8641007cee50c8641007c6610c8641007bfd90c8641007b7990c8641007ae990c8641007a7d50c86410079f950c864100796d50c86410078d950c8641003803a3b72e8241005dc592a61d8241002f0393b72d42410049ff725424100494383b7254241006c3fae54241006b82e7b6e54241005ac4e261d94241002e3b7290241003ec2dbb7250241002c7b6d5024100693ee5502410068bae550241002982bbb72c8241003c7f7248241003bc2abb724824100297b6d88241005e3ee548241005dbae548241005d2e5508241005e7ad0c8241005dee50c8241005d6990c8241005cfd50c8241005c5950c8241001bbf72c4241001b01d3b72c4241002dff7244241002d41c3b724424100583ee544241004fbae544241004f2e550424100197b6c84241) (cond (Nat.blt j 3) 0x1edc9549040376feb954904037427fedb95490402a0edc85490402fca9875490402bca98654904032b2f898765490403292f6a9876390402bb276edc9539040366feb95390403232f09876539040268270edcba290402b326efedc92904026cedca629040267edba6290402ad268edc96290402f72e4a98762904023cfdcb52904023a262edcb5290402a5fdc95290402a323eedc952904032efeb952904032c237edb95290402b6a9875290402e72b49876529040234edca429040277232edc9429040230edc74290402aca98742904026ca9864290402bb2a89876429040227ed954290402f8fb954290402f6eb954290402a09875429040265220edc932904027ca9873290402ad27a98763290402eceb953290402f1feb43290402effea43290402ed1f3ed943290402ebfb943290402e9eb943290402e7ba943290402e5ba843290402e3a9843290402e1a9743290402bf26498743290402bdfe643290402bbeb643290402b9ea643290402b7ba643290402b5b9643290402b3a9643290402b11f898643290402affe543290402adfb543290402abeb543290402a92a2b9543290402a7f6543290402a5e6543290402a3a6543290402a1965432904017e1a6edcba190401a4edca61904017fedba6190402311fea98761904017617eedcb5190401e117cedc951904026cfeb951904026a (cond (Nat.blt j 4) 0x10128a552e82c10129d0cad42c1011fa552c82c1010a261e842c10109a1ce542c100f9a18a542c100f9218e482c100f8a18e442c100f8218a442c100ff21e55028100fea1e54828100fe21e54428100fda1e50428100fd21e484281011b50c9d82c1011ad0c9842c1011a50c9502c10119d0c9442c100db3fb72a64100d88dabb72e9a4100d97b6e9da4100306300cb9760403a63a9364edc97690403a433fedb97690403f1360edc87690403efeba87690403ed3ba33bed987690400d700cb9860403e93b637ddc987690403e73b4fb987690403e53b2eb987690403e33b0db987690403e13aefa987690403bf3acea987690403bd3aaba9876904032232afedcb59040320328edcba5904036b326fedc9590403f62fc324edcb959040322edca9590402fdedba9590402f62feedcb6590402fcedca65904033f2faedc96590402f5edb96590402f6edc86590402f4edc7659040334fb97659040332eb97659040330ba9765904037ded8765904037bfc87659040379eb87659040377da87659040375ca87659040373ba8765904037133ef98765904036f33ce98765904036d33ab9876590402b22bafedcb490402b02b8edcba490402fb2b6fedc9490402b4edca6490402afedba6490402f52b0edc964904033f32ca9876490402a4fdcb5490402a22aaedcb5490402a5edba5490402eb2a6 0x10078e1f2e4e81006861725ce81016d256e98e81016ca56e90e81016c256d90e81014ea61e98ec1014e261e90ec1015a54da1da54ec10159d4d21da50ec1014ca1e590e81014c21e550e81013c21a550e81014fdda150e81013c52b3727acac1013bd2ab727a8ac1013b52a372794ac1015e2e5790ac10129373a98a81014ce1db14ac1015e50f298a81015c2552e8ac1015ba54ee8ac1015ce50ee8ac1015c650ed4ac1015bd50ed4ac10159a56e98a810159256e90a81013ba61e98ac10159e50e98ac10159610e98ac10158dd0e98ac10158550e98ac10139261e90ac10138a61e8cac1014ed0ea58a81013c52fa1da54ac1012f21d254ac1011f219254ac1012e21ce54ac1011e218e54ac1014be10e54ac1014b5d0e54ac1014ad90e54ac1013852ba1da50ac1012b21ce50ac1011b218e50ac1012a21e550a810129a1e58ca81012921e54ca81012d5da150a81012cdda18ca81013e550dd8ac1013dd50d94ac1013ba552e86c1013cd0cad46c1013aa54ad06c1013a256e90681013b50ca986c1011c261e906c1011ba61e886c1010ba192546c1010b218e546c1011a21ca546c1010a218a546c1012fd0ca546c10118a1ca506c10108a18a506c1010fa1ce486c100ffa18e486c1010ea1e550681010e21e548681010da1e508681012bd0c9d86c1012b50c9946c1012ad0c9906c1))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x1018eae5fa9ac101a9f61fa9ac101a96e1fa9ac101a8d9c261fa9ac1017c373ae9a81017bb73ae5a81019f61f6e5a81019ee1f2e9a8100b96a32e5a8100b8e9f2e5a8100b859d61f2e5a81019ce1f2a5a81019c58fa61ee9ac1019bd8f261e9dac1016d372ff96c1017ff727f96c101aab6e7f96c10199e1dbf96c1017e7727ed6c1017dd6cb727ad6c1016c371bad6c1017cd6bb727a96c1017c56b3727996c1019f169f6e7996c1016a373a99681019e2e7a99681018d61db6d6c1018ce1db656c10179727699681018be1db2d6c1018b61db256c1017e261ee96c1018a61daa56c1017d261e996c1018961da996c10188d7c21da616c1016d7727f92c101982e57f92c1018fae57ed2c1016bf727d52c1015a372bad2c1016ad59b727ad2c1018dae57ad2c10169d58b727a92c10158371ba92c1014fb717a92c1018bae57a92c1018b2e57a52c1014e372b992c1014d765f992c10189ae57992c1014a94cb72f952c1015d54c3727952c1014af6e7952c1014b3723952c1014ab71b952c10149f65b952c10149b73a9928100886a32e5281007fe1f2e5281007f61b2e5281015f261ee92c1017ba56ea5281017b256ea1281017aa56e9d281017a256e99281015ca61e992c1015c261e952c1016855ba1da552c101782e57d0ec1014c53b372790ec10139f6e790ec1016eae5790ec1 (cond (Nat.blt j 7) 0x1974b62b0421d08601225d6992c10c97528043f65d601752a61b0468c21484201e6421090403021d50a015eb65421090420c8420100eb81950c0dc04a1cb032e5c601009754304c000007f0400000fc1000005f04025950415200660875438042b44d7b6995241ea6540907a99506410a4719540a04bac3e1c420101b98e851acdccd26f4231b526552d6f359871ca9d3e73ad0717c384e2730fdc8780431d90e013ad3af0c86438043f71c2010fdc728049900321c08100c87220453202745ea10df83f6ea2013bba86b54b04824a2b42cc00ddcfe46ad1848fc1d9086013680cb98480498c32a10e012385205bc87a950a061aa552810fda8780432a18a01da8e54b04aaf9508424107621080406b136c67318032ea4011873b3210d4fb4ddc5fc90a923d28066c6af36a00eda94059a1998036ea4810fdca780400001bc1009765304eb43f6e620142e3e63701780cb9648042848d429d90e0101993b73eeac101a9d98bb73ee6c101a95983b73ea6c101a8f73fae68101a8773faa681019ff73eea681018e372bae6c1019ed8db73aea681018d372ba62c1018bf6eba62c1018c373aea281018bb73ae6281018b372badec1018ab73ae5e8100c96a32e5e8101ade1ffa9a8101ad61ff69a81017e988b72fa9ac101995883727a9ac1017ef6e7a9ac1017f3723a9ac1017eb71fa9ac1 0x107632080598c32a18e010f70f1eba951905d00e88e918ca546c10f60c86328043b61aa50e8166ea7952c101185e983f51ad7bcec432590e0127452e218d0c903d11d01acbb96e54b07ae590641299d1c2b00087324043e1cca0106c1aa0696c07a043b4a30feb988054a01948420162d2fd0ed46d0cb974804ca03d11891f82b9b0aa0a3210804c84feb9621905cf258a8183c962a068f258a81383f720e010fdca3805184fd448431d902010c874380432a1ce01eb96409051be1ea592810feba8807aea59641010a439c5a4bec60ab110e4076d428319c16d13c92a85d1123c07f7b10e44340e61682fa0a90aa4364380ab0fdc718043f71ce0133c2ee00c8712040321cc810764108042b8dacbb7f95042411f80cb94280432e50e01421950b04cf41cc842010120803fc06f00fdba404407207146100cba9504ff83b032ea1e011a500fe11e8ee9dd81b432e5ce010cb9728045c01b81bd5b82d09a01c03f06901c81cfa9950a41729541a05ce5506812ed739542a0421c8420108731080421cc8601319540a05ad832e4c60122700eb0ed003f6e5010a80fdb978043f6602010fd9828043f660e010fd9848043f66160142d12970280dfdd6f012b0fdba98076e99524137f43500dba65055911f05c032e9d60198ba74a0662990a811ef98a620a049e261698ac1983a62b058e0325d0e01)) (cond (Nat.blt j 9) 0x42dc2cc00608d2f84d54906b9498294195a555c045e832a0622f216a17a1347225a43ac3aa16b0770c2d82c4752026a0b44e00b50ca9638040060844cd49028c18d84d5b8194c86015e53277c18291774e50b413106372506190cb4e958b431cc860100c7634053a42ccceb96329061f258e811380b34e5421eb5210904713fa84b52b0432190a0100c86440432108601421650b0400630a687a963a0429804ae1254f60757fc620061e93882e55721950b0492e10a612354183616b1ed37f12e0c87218052e84bcdd04d44ddf0a20ae13f87a942a041a807ef2be1664b46f477a772321650b0432550e012fa0c96328055b41fee5b90ec100c0fc4ed06c07e0fb353ac182e3818326f95a552326f2655d6e4859502810654218048afa5084241eb4210904bbc488dd52bc29d886010c8621804ca86b42b044e05b97376076321805d94c85502c12b80c953280400f14e20610730f000dba95052fd59c1822000004f041819b0cf04b0d060958e13d88e16b0195042011ff2e5eb94109043dcee129084b8145981984c28f254a81a76c95b05e0a763280430019448ccf01d4c99506816733aa1ad0ec10039436ea1e010641faeba954904046c4b44d4e946603301204a054cf12c97e9fd4388a8001d90d8144eec4a83b51ec198b0cb9638046a81886a03acaf04911e1a89a804e83b45722420 (cond (Nat.blt j 10) 0x100c983004032610016792c3fae5e0112597ba65a045f833f71a21a31ac974a62b0469001b30065435054c88a3ae988641eba620904c531620b04210c4201013d54d57cd0e46b5abcb8c021d51010c9754805aac183eb97e65b05c984f03ee5ce98ac166d08743080421d0c601435210a0550d886c1ea62109040061c14ac68879ddd57e56f55cd4d41883c94fc3d02c829ccfc2881c58d4ddc2bd20fdca48047903f72a20122515ea5bf57be93254e810b50a763180479818818c290c420100ce4fd42a1d0e013ea281b6a3258e810a83218060e550a81169f2592810c964280429d0860106e002ffae590a411af1a7013ec6e48e4fb46e804fa1715620e10a10760715ac06062436607e32e061a03cc5c028848558018a31ea74a881cc5ed9b14a1a4018c6e050dba868042b03bc32ea12012a4eba9509058700061919a17914e1063408f88fa02bc5e45fc00618d99c18ad775eb921090460ca8648042b18fd0e41d90c6010763108050c5482c102ea18ca411770c86318045c08643921b0490018304eb5330b2060e45dc32e60e011a64f45b87341600098631043258c601642854a85c432a1d20116a5156255d615d9daecc5948281436521a041d0c420100ec43254860116f34e001826138109a549c6c5d2f55290a817d1370b40be52326d0bc0b74e34f10b8eba9529042c432a59201 0x1062e0c85902c10c9721806e9b90ec197a632a0405b76b147b0c984380661298ac100542160575e02b600eba6505684193f76b076eb6410904fda56990a810087436044532532761b046d40254c9015a642806d062c1522f22601684fc418ee5b92af5a74418ec0751f30b100c97340403250c0118894329d0e011b00a35a22261ad06907f3fe2230853218048bdd4e98ac122a1fcba7e64b04057a5a67f8065f8025d0cc100c7433055a00325d1010cc2c7ec9224085421804301d79f421760b05f12357800c874604057e062fd6a8a815e15b032ea16016277351af085410805f985a64b04efc032614010c98538058853a62b055c05f80321d1014f90c84208053004210104057456843866e5a027606480032a604107f5fd72ba9521090654a986c1527641a07ae98424172348019040c10076102054dd842813b00ca64380421d042010c97108043254c20152e00974110654e98ac173008532080414c8420185c943a053943f72160116853a010955b498c18ed5eb062806fa5d6e92c1975a62b07ae9906410875218045be54a906c1eba410904052e63406456623c061e4032a5c4162b1e50095424040255098100c954204032551010e2064e4192b0fdc54805e89b89b811b19b0bd8b9160ca75480540c8754806a5d4ca41ba7e65b054a0021d4d010875318044c43f721201173)))) (cond (Nat.blt j 17) (cond (Nat.blt j 14) (cond (Nat.blt j 12) 0x58c459c490ffc1c59a4cfdb9dcbc63250fa13900a621304ed1313447e060d88dc1c93d8df14dd90a81054210807a9908641018e0589be07c03985903fcfe81b1c91f80b999911d0ce819e46e272a0e70fc3989829802e9894113400cba610524432ea4e01eba21090402a58c414af00964300650e886c17a70543108042150c60185cb64a04c5d882810ec0c873180589005ff065d1c94e8c32e9960112246c066e8895bc9aa8180da90993c04cde8ba908424168ba0186592e8ac1766859643a041fc06265fa0b41326f26323286f80659448848fae98ca4100632030528021cc8201243980190844146627f75ca64a042dc9f570fdc75805ca1100c9746043250c601437621a050c5882c1222397d0f0bb017bdbb401d884816262fc6a422c0ca64180402e99141eba6429059ba6eb4b042f0ad46a802908541973b42b065d6d0ac14e50c9731804817b317640a054dd886815e80853108042ba17298e81017857b5dd49ec192e5f92ef5e742b4296e7065e59ddab52e52dd2d52c655298ac15ba0700ac26a0c97538041e15537641a043254c6010a4186841842980298c941985a63b041b8326146010a585a641a056f4716e2805e45b85f02e6065c01c83c19b81923067c4c9d9068156900642150656990e8100a642005993ae990241066bd0f4321cca015b607d85ca62a048f885d90281 (cond (Nat.blt j 13) 0x16b56ed066fc78cd9419f800da98105ea9b903fb6a20137f3b91b3eda6219050b8884ac4180bd4bd0a064901a2a5cc864121d9d3dc18a94b1063bd4cc1a83e02ccab8be50a508e5ca906c17dcd14b09b8c9504281fea410904f93a9904241532641b05ca59068171cdc0154d08ec18c64662f23e62ef33f01b846dd094aa172eb068fc19ec33916a003210204b8ccc85f1f9a5ce90ac12f018025950c11712ec0ccec18383e223700c965404046a4601a0f254a8167f2aa01ae8ff87c5ac81a3277836e332762060b9ce13a1ee92881b7fa908641101b4b4402a5944146672c068ec321d4e012a267b2a42a60000000bc13b30f8753805e81ce81d4842010c754380418a600c765405cf254a813ba2ab00aa018fa994ca411832194e017211843edc8db96a04cb406ab66b3ef1e272176932306780edfae595241184ccbf1ed057284b87aa12f75e839642a05b6fd0ab0c96538045b3a994c24101a99998fa86f4698ac90a85a87fc5d16a806a56653b13e91bc3eb00ba76505be818282fc069f57caa60c86412e997ba64a04d062d16062a0c90019508c14eb008732604ac3ae5c864100c972204c8f1f6e9a811091ca0c9542804025d50413ff24be006e6060b8ed032e9ce010a8732a41b040637060ddbd5794af6e5fa92c1061f12ea5ee90e811fb0c97328042c8c9d50681075eb97549040 0x52e9198edff9950a41fea654904ec13b8006a91cfdbfd63b62353b53fb64d99da55cd10fdc86804efc1a7947e4e64e447876e5818244b0065f818207b8ba62109043f71d20100feb55069ad50a810c96218040325d081a96b52b0589d1e508c3f729a0122e77623387c964a054de592d4ac1076420807f9508241942b50b054969b250a81001a7472f2253a62558ddd5ddcfac1ab83a542573d069f5fddefc72a657b095321804fb0c988d0acbfad4ca415ff57f3e75f900b543504ebcff0b94ed4eed083faea5641001a6f78d32d14e84f99dc8453e0cead081fcbfae596415f332101fd8bc12c10069bc18f401dbde9de94ff52bcea007262424c84201060a4ddc6b9937d7e36fd3b93f31ed0b6451a7fae88641448ed6b10a260e90ac100c9530043f714e0147d061ec37a15a73f70b42f006983c542a0539800622780630122023753b93767bc3ec064e0184ec8a2772c18908806fd1d4c51062adfadd959b4b94dfc3dd90e0172c76fdc5a04bd818e70cdf0be0fc55b418a5064bd8e7ae7d52c12fb01be4dbcc811fd0cd5ec187f3ada62b51b0402dddddd4236e73f47f3ed37801ad8a77606885ed1db1bb8ea8f906f803fae941439523fea621904fa819263f83753762b543442e3fe061c8de658ae86c1964ba1b041d40325888187c962a04bb83f718a012ff21cb190681252c80)) (cond (Nat.blt j 15) 0x4182f064948f01cc8acaa418697a947f0609c186f4290fd0a82a61a41e42d4fc842b0692f02611c5d0406cbc5841a790063211047903298c60101e991f0182406ae4fde5d690ac11a31a2eba4209041e8076b7ab42c6818290a22a006d0f742306085e8d1e48d8186917e1be14029949010622e95384ea060f9fd9d918c18f16e018ee00ea64504ae05b484341f413916e541b273b3297e5d6590e810619099cd30ee407737677a700c985205399800a65450403a995413b0421420a65ea4b0539d2f418e736a060ddfbddfcac83e896351670043211050b41d5086011ec16636172592811665f0060f07903cc01d94c81076531804680c550828112c3ae3a7739621a04077b062fc025949810c9520804ae018401508081005421007a94842417eaea64209044e65ee94a815e406cc0df96e1ce590a812f93a52f801cc9dc9476a460060c0fa82f81a42d4b225242d914ea4e84763e700e65430418e92663eb00ea5470578858d3f868fae99524137b3eb4a9095421805ee84ca5ee90a8137737c37f068d4bca99790ec1076532804030f88184b8c884aa418e46702230065213053948f8072876829d810d81826069ccf81f074feba62905285fec306cd418e1062fd9ad7bd3d52fc8d403254c8123322a06632f4e2062888ec8e08e803bd0672be4690c03fa994101c8ceec29829c0325d501 (cond (Nat.blt j 16) 0x1011cc18a301fe8fcc3c42f11c81b25061c1fc818a24e84def8a0ac065d14f81b764f0253f94894983f0032195010c8652804f8418f85e0066064d0321486013e9985a42b0418ec1ba0c74218052801d4031d9101063b13f9d72192811e0011a81b9fa9380291ed81868062c0b9cff81c019361e53676b06ec1b647d07223d063a81878061d91d44f059c7bc91c07bd29ed42cdfa52fc1b690619c18af068bc3a04e95fc1b7413b2ac0c87528040321d5016f3521760b040326158132c36614b887807a8d883214c6016ac6aa0c298689f1a506da8028c84c117b014b97e01b664e0064b81886c06b8bbd1d404d59d4b52fc00aa7e04b606d80183e4600bf0ab46906c8d4a01dc193c0619910f40a25225f606598187c060d0c34e2d5d9f4621898d485902c100c952207fa9902410fdc5280558003222736750dbfea642904a0b0013953ad4f46b83f7146013c032544810ee1a46ed3bd183e968c043f06d060f13f82810d9ed92b070784f8060aa596e92c100c9650043f719601061bc39c192f07e06bd818310b207c4bf4e51871a8250d4be89aca66d1a00a975c642a07fa90824157d010e419c18364f807b06bcc1e9ec1298182e4300af2003ae98c14bb4e14fb4f11a437e0608d4d44b8197757f0c96528061f2596810875418069948424175c964a04bc4add9910f45d8077d771432060 0x1068f419f3161066ede9549cdbdced48d3b14e53c93e8006eb41bc2988420133d4be16167b523061c418af067bc192d11cca546c17304b843e13e53c4e74355ec433067b258ad46c1001ba906190ce96d84a819ec4bb520061b84f818ac067c919c1c3b7b47a242546511adbf950c641069dd8dc5aa1f250e815384e3002a1cca0126f0628123380018277ff060fcf06674a06cc46ad2dc1b6a174060dcc2019b917552d4a92d2e83c41bfb5a3062975a43b04dd418aa4a36a21001d4c8010753218043c8f887a43c418ba1e806c9119c5ec00608c183b7fb062641b6e00a96230432e58a014b1060c549c90fa1650eb57d4201b00a4062b5c06294029950c10dba6280418b300a652704029509c106fc59fc1b2716a16b4b01a10076522051f92c12c42c01b3f0cee5198c910f8384b8499c85d5028100183265b981b3d4621a843d43c17032216e1fc16c0183c1b251958d4d472c1f0831ad5484962f28ccc54b257100ca8720424a74eb4a84fe0e20744c187c012956d56ec18a9060c6a5ad52c157000182d501b210fea6280403fb290100eca6305ab83f710e0162700a6425054e803fb298100fdca2053d9a983f7082010ea6208040299494152b00dc82504b36f00c82020474782f7477061a43ed0a032e60a014f6829540a0432e98a0106db01a64feb540907fae9964177a4f04ad4a5))) (cond (Nat.blt j 20) (cond (Nat.blt j 18) 0x136f00c9534053e018773744a200187e062c818720b958187663a0fdc80804dc54a15b00326008100c98420549c1bba065b55f53c802a61141006210105d8d2b89071e402550cc106891ec13f4d921f25528198a754a04325086012784f136694ba62a04db418623264ee0cba74805d0e986c10018a52c962d4fc63306ec02b13fc50708d2bea5d502414ed37400a6427041c3f6ed0664b508753280509c0061b418611c56294f862f4fb3fa061943f720a0100c98220662994a8153956c06af01ba90a527e3bd0b80b14e83624e72ac00187d0c2913f85bc1ba806aec193b73162b3f23380aea97210905e802bd29cfd4eec9f00753c82623493f05b4006efdc34dc13c45d1ab94d818a44235ec4c5805b04f53ec1bb55ba620062a8193c063d11d44006543205bae5ad50e814390d81651129c5986167672001bbc060dc193d653b8a405a44e81bb20629c4f0581d9d1c93e17f419395b736d5e913d06495b8d4cc18a107e06d9c19e53fb2403258c813e00fdc6380529d9bdcf298a8173c642a04187b16036b13f062ccdc005b2973b52b065ed50e8106d80fd128a58ed4ac13b9001bb3060b8186e4e5062d8025d954136300c9732051d919ffae5d641061ed5841ba612e001baf061a81c550a521080432ccfd3812fd1c01b01b858d9f418af062c54941bf23e25f14ea53f061dd4f41bb7 (cond (Nat.blt j 19) 0x14713c193d0a842180613258a810dc84380773fae2815f31f500206fd00062ec1c600a1306e80325d5810678019a8065e1ef8025d4cc172d215c128895b500a765104b6a80a65438047a4192100ca75204029d4d0147600a8736041be44e33fab96210904fc93800062c831b1065c159d9a81e15a9a801a6a56c0020a40aa0018ae0760f77c2a81aba0cb76280475664783e5069f419371e900a7653059dbfadd96410ca654804019484016ff00ca764056a55ad788183a5e04ba4b406af91d80062d5806f0f006fd81bf4069b4193f063859dd6dc18af5918892330fa0fb3770c85438041c662e80952108045bd49d84281109e02fdbd0ce018a03640c9852804cd614a986c1001a674690053212047060c064b46f20018ad0628419d9bce53b43a062e56bc1a6506fb100e8062952c0db0813c52652553352e060be629d0e8119f46614187a114a4cca62990e815290085434041aee366324061c13f8cf14a80061f418b55ab064cc1be86cdb01c7933a0a0527002fdba8192869c801c780018a3062ec18a7061eca0e2061fd2a803260c814ff52c06098a653a0599c653306fb028028418b15a7070c41bab1ee1ef068f41be43602f71f617487c953a04ae86e2a5d50641520633fea641907b69906413641e13793780a44780018ac070b1a66252c0bb0c1b81a7e072881aee7b833b526 0x58981c3e061a01941f41c6a075a0199f993f81a01aee4b1636066901be44ea1c02ea108100ca842041e419ba47484cb52a04032a1c016be281a321394ac1001cb9065d01e81c38060f01bbe4e463a071901d620607e04f806181f4419bc620061881ae8630073e4197a5ea57b401cb53c1ae20667680ec074dae5394ac1b93e52b05dc8c56857a569eba765904be445a355cea58a816b0b96e52b04007407190eadeb158c3fb21e01060fc03b219410cb64380719394ac1b64e52b04fdcfeb6a04006d073c019a93d0440072ac1ac196606c060b802a1910162b073b818310dc863804032194c15b9072e57ff71bf96c16acdbafe5b05ba58f254a8164c952a06a32552810dc8738043718c2010dc643804182d5f9eb96309052ac197ceba865904372a1e01dcfebaa040071ec193606481c06fe81c26074900254c9417a14b90608432e18e01065f178018220cb843804197906df57bc1cbcdcfe98a0773ee6281064fd89c1c7d00fe957041a7efe5210905c9c44ee1b952c1b84e52b051e91f11f40064b01aa0760073e08901b725ea7fe5af7f45b7f542109054b48c94ac0071bc192a063d105a1065c96d97981934066f019f806dd01cb34b375f00a654205300a8651042994860100a653405d00a7636041a7906fd402a1518106fa029cc86017377e77f17ed0a76428050a128c32e1ce01)) (cond (Nat.blt j 21) 0x419f273e06ad8ca8398b8469bb69d9641061bd6d0afd4f58eca74c962a04371d0e0100dc7420418e000da7460432a5d2010da4218058067be93258a81062b837290e0101dc01aac070a9ca81c346602b400b962504972b921b50b04369d0e014b9067a4032a48c1a74c92b050c5942c10dca738057d1cea48681001d2606785d9c1c21721203bc1a3b06a8c1a2966d062bc18a567d067ad8dc19f7062c4ec56a92b05c0e842a5cc60100361d0e0100d8744043610c201390dd882810bd962b50b040073f819b9062841a216650629c2f19d419e3075898bc1f540dc8748043721c6010648cf2d6b0032a58c1fba9659041cbc6755442cc72700d86440613254a81140073dd9b819bc628a94b52b049ee1ea50e810b2060f036108601d8eb94a04006bd49ebee590a412bfad4864166dd86eb5b04a0019a9061c599dafc187b06f1c1af63ae5a810669880019a7071ac1afb7bb075cc1cf527f4f26656e7061e41ac03721c8187a643a047630061b6992d4ac10d8643805adf63ae9a810680fed87805932d4a81065e80065fc1be50755a12a657f00197e0738c2901c62071b81d6c06a7ea522061a81a5b06bc9ec81d6a63a066a17d16941c74664158a52818c5289af920dc87280721b952c10a8642805add55715a353a7274f14a557d001cbf06590197a0a0660066b958c1ce84e5071c019e2 (cond (Nat.blt j 22) 0x1181aa10d87328040361c9016760d821080553f20a811c00fed828043fb60e0100dc822060f658a8182c941a05ac42a0842011f9a8dc72a04369cca0137206a001a3b074f403b6e441125073f81d2a078a049818a65be064983ddac1984b66206eb81de31c40ba141a386fc078813182a190e01775fba865904485be0076f7b71e90709400b60ae6f8fb96329040068d02dc1a7c6e0073e019220ff137074901e22120062816e019200f1071f81dbd069b0e0969018fc0ac0a11e60a60aa0a27a6000258c94106e981866077f9af456e55cb86cb54a0418253c1af31e3001d750b3073d01d20077f83f0187c5b4063f03ec3b41ba4061901dfc6ec068e81db96a67bc3260aa74bf9aed4c92a1b8c49950609088d40f40ab0b45a287a962a051074d8a6ef0af2430d86428056060c803432a50a01ba9410904025904c10d8641804a86c954a047071b000a007e1b957203eea54241ba9f54b058995e800719c1a21625621950b0428a1b250a810d86218041e4000ca953045071895d18800673077a6d50842411ef6af7f0068e81d3b06dc01830073b1cf1e91e887b9cf802e59141067e41c3b06af4032a50c10629ae508424132f964b50b046dc642962a0da721805cea50a81a7c942a053001d390fa7a0068c81d33072e018e00b1074bc1a246b0067f99a81a2a070f9591c73477c77a 0x1669072e552403729c016e01836a18a016b6bae628186cb43a043fb69e0106bf80729060ec1afb7a9137066bc412e078f2a1b256c120072706cbc183906be5e9c4d419ada96b43b044ac1e3d06ce81c6e63afb941090419f124183b0a10b2fba954906a56d0ec1060076d21b254e8176c0c4b04940078d01aed63c0741740d8632805dd9da832a58a01129704880065f1cf019ea06c9818306fe06ca98c01b32078c41b28061a01d7e63a13c205b037218a0112b065f419e76aa0a72108058d81ca4a7c952a0721b90ec10feca78046eca8659044f001a7069ac1ae30cb8628041b2a078a41aae1a462f06af0032a18c117f065d5a898bc1c7d0a8632806e1b90ec1001a66069f01de11a2069a818ee345f19f436f373806ae0406a995fae5bd52c17bb13f77117f3a2006801a70336762001a63076f81a7917f5f206cfc6cc18ad007642405cb018ea1787ea0708031d90a011760a95438041a646ec73206af01aa806a981ab206a81a815e06068e9db05e92940321cd0136d36b0eb2300c83218055e9da2a0ed4ac106ad402a1cc016650b0762005dc1db6069c41aa367b67c72d069edb9d9e002550c816715e97ba069b81bf80638818a41347b07f606aabee590641fb96219041cae06ba19b0dfc7dc986506d42c167d5b167a66c06184186907472c941a05caa506810cba728069ed50e81))))) (cond (Nat.blt j 35) (cond (Nat.blt j 29) (cond (Nat.blt j 26) (cond (Nat.blt j 24) 0x1001eb70c763280401d8c8810863208040218c8810770a36bd068881ee8078b4b85ddc197007aa41b3006dd01b2e0e967a101da4069d81a2a0758018a61c03721c011e81b97bf17f1760614c32d50e0106ad0006b9c88c1e2a77406cb41ea64c1e2c501ef806e240372a001eda865904183706aa86cb5b0402e58d410ff06ddc1af70618c1d39071fc1b7300b943104196a0653e8964b51b05e801de70719418018eb1232b607217b728641a04007889db01e7e00da8720436a0ca010c18aa32d0e8106dc018e4065901d28001dfe768079e82e81eea1ba1ab7b1171168101963a8b543a0454bfad08641001aee076f81d7806a91e8bfad4424107b841a2b6ee3f47b91660652a9001ab6077e59d5d8c032ea141077e832ea5e01079e41e7706da01b6a2eefeb54190402e508c17b467276ca95a042f1ba95b42b042f19b0266b007ac1b27079c81cef064cc1b63061b41b2d306d46a41cbd007632605de1ce81e3a079cc02e951c1073adea44f9e9458c03721d011660dc8708041b6b079a81a6d0095413041a22068819c1a6d9e019bc70934b28f1a97ac15713913700eb545041bebfeb410904f962b41b055021b290e8166c061dc1d3f001aba06ea1a881b38061881e677306e106c881b6406bb01c78061c81870072b1990197e009542704b76d067ed27af7b317d4c4f419af067e5af14 (cond (Nat.blt j 25) 0x123006f98183c22a00a9545041befba9542905b8aea508641068dde6ed139071e6ea550241070c1da5bc8372a12ea54864176907d001e2a6e50b46e6001ba7060d5fcc2009901ea37fa06da1ae018ea06fa01ee77b40609019ac1af6f606bc819b007bb41bbc0a56418e606081ba06e47886f84d01aa00b8082d46d46dc2801c6a0a10af0a21300140b2063ec2c41c69009881bba07599ecc1c2a6e5076c01cfceb9420905b95b98309c8dfbc1d2f069f42d02d418ef4806bf07889b801976008fc1923076b41bb706dfc1ba122822900fe945041fc1d366bd065d1af8006cdc1b2123d141d610669556e56ef4d407ba01e647ae073941aa7008643404a06df9f881d62078981d6a075b81d6c06bb1fa818f030243d077b81a720b70b022923a01107989eb01b7d060ac2be9f721a81069c01a7607ca01dea301cba7f6060802847f41fc718006bf41e7806cccf401ee407bf41e607aa7ef06cf41ce106a8dbd01b7b7bf074fc1a41e6206a07b801ebe7341390659c19a5069c48c801d90d0107c801f26072fa9f6e5a816e9074b41cb706b9c1de90779cb7f30ca9538041f5ff01ec7e436a10e01a8cb54a04007bdc01d8c9010b5065e81960074d81eb9021b250e81064b81d34001af3141e366b27a07c1e380600630ca943806ea5442410fd06af5ac41979ba9541904006d9c1aeb7e07f3 0x1072f418a307094ab41f64072fc35d50e0152b060c9f8c1d019687e42e60654318041f68068a41a31943b21b06ea150a41ed85429041e76feb21090403721581854cb2b041a2d0dc543805db721681a6dc85a07153acac10fed768043fb69a0100ec755075fb216810f8ecfb98a04036a15010fec7680436950e0176ca85a0695324ac1caeb98a043fb29601001ba4073e01d950e017f96c192f06fadae81c21064adfec1f3007d841a770095423041a7a067c137300a072672f06ec82f040670eb061e0186e22626b0c1aa0a8c953a05c982bc1df30ec0618c3b8006e801e68066e01e666b7983210904e801f35066d6e4c8424106182a324ca810ea0e80ab0da821806a3250e81821940b041de8001c236f606fdc1f220e80a8621804192006f80186e23c07c948d436a18e0100a8632042a18c60100c8655042fcc595028115c8003729c810bf06f801834172fb94209041c6f06542080406ec26b6f00a73108041a6206ac9ce148681175078b6a1724ac16ea0a854080615324ac1009bc1be70609018f106ec41bf307bc81ef86fd2050bc16c181c7f079c1b9c19b7233060a4706fa4183f22d1e4068fc7a4476c6ed6e60698489826a80a407b0649c2ac5a47805a8007ab41823060901b7243007bc41e2c86c952a045a05846f9aac6f50c4006d989b01be40608418ee06eb9be85a41e6d)) (cond (Nat.blt j 27) 0x1063d01d3a0ca4308043290c60107cd5af81e6806288329042012c6c001950cc1075f950dd82c100a54330550d842c16f929afc1a3700ea64407a9fd96c16a6530fea61090403a9d10106aee5d2986c1061980325061d81c757fd076dc1a6906fd418e7081d7d06ee41a2d10da818a20648c19277e02e352e064fc0324062e418ec141f7a061d41c747fc076d87181db2063901dbe0754108059b81ca366f00a643305aac187f064db236e9a8134032006fa8193e063801bb4feba4190432e90e0100bf41bb706fdc1bed062fc1c6d00a6413057e57e0306081ae92dd94e906c1063e55b802fa06fa818bc074881a3e07bfd4da5ce906c143b060911dc02f8075981f7f074981a7c062e01ca6141869062b418e000ba942053b81aa75ad4ab0754318041934064a81c76063983721d60100bd002550dc107eb40254c9c107ac01f79073f818ae073f003655141073fc18b107ea47cc1cf3071a41d3f537061841c75070cc1973065b4b8828d17690638403721d81065d91b94310904ab4371d8e0107a981ea449be04881a60dcafb9b04ac01884132644d16a63db2b069db656c107c2e1181e01e81e40071881f6d133074e01f6b073989060e81f01970070b0036a1d0106d0da7638058e14868176e07613f0a8543805db6a168150b0ed7638052001bbd2e3074c5b072e4193f072ec187f23d (cond (Nat.blt j 28) 0x418e6072e81c286fb4b2061e41e169c18a0061f9fcc0373070b41c6d063901c63064d56a01b7f075ec1ab70738c1f78607d01ceb54207aa41d21072e41c2706f841af306ac41a7b7f367107867066f6fa061e018775a607a061fc18317f2061f40372070b01c6c0638c1c62064d169c1b7e5d4073c87cc1cea075e818c1ab600fea45041926064e41ce107dd81d1162e4b55281c1931070ec1a3b07f9de881dabfe641090513b23ac678119b7f994c641531640b059a81879737076061c8066b66506a8ff90c4241001c25064801933062f019ab07dc3fae9da41feba42907aebd92c1feba6490418a10ca42180418a9062a9989d6990a81753a42b05d6990e81f642109041e6a6e50018f6064a418b2072c418b34b74ed066065fc197507edd6951b661690ec163d46f001c2333f062c07801c2f064841d6706a8cce418f40649c18b1062cc19e74eb4fa065f419690819732a3064bccf41cb900cf81c2e0648018b04f9064f01cb6075981aa243e073b01ca406af81a7c4b87be5a0653a42b056ad6c0193f47b2fb065dc0070d81bf633c062b41c2c063f81d6430d06a801f616ea063c41924079d018ae076b81dac400150c5414150d906c1654310905c9dc85bb40295044100a64110418623e5ce946c100a621504f060e41ae96fe061d418f597ba54a07aebd96c100cc81bec0628c1c22 0x1071a02774568077a01974064e81c7e001c6d072b4ecc1924064941e23381968065ec1fb806da41b6777d00ea5400432e95201063c418b5b97e54b041f8197000ebc1c690659019772ae9fa92c1063fc192000ea6400403995141067f819700759036aa060b0eb9a8ddd01baa22d06ad01c60fba62190418e56ea0018fb063f1480193f065c81ffc6b00a1b0266c06ac999c8ac1d380a1c81b2c00ea41c6310193e065c418fa075841fae06b965d698ec177006e988a41a6a065a3fae9864153b0a206cec18e7001c60071b018f72c1fa707eadcd01cf610187e075078c80329d1010aa00a7413041aae721001c69070f4e8c18f4071cc1965076ad3201fa4064e0196b07fd41cf3063d56e01baf44032a5181069a1b9840c64e9622073e8267f6a006b801ce806263f4e6539076f1eadaa1c065881c6c581ff8063001c673a1063c81c710658c607e88f0699c25b606eb4373a1005b50a5441dd4dc0063c018f1073fc1a27061077cc0070e01c6437e071e018ef063c0019504c107e88032a60c107df4a075999e13a81b3407b881c6c064f96c41ba8076901931065901fee953a41b040150c5c11fb701cf2954a40b0655290ac1073e018bb7f85bc72207388029900c1066c445c19ab0ca65280432994e013d2a56b01935063841c3f56d7a600dd01c6e07de418b7071901936075f01ab8))) (cond (Nat.blt j 32) (cond (Nat.blt j 30) 0x17a8072c4361d52017b97ba0738019b00738819b407fdc19646af7b007ca018f6062d419e6d8eb97a0658ae82c17ba07898aa7fa9882412f900dc8320419ec2f7062d41930064dc00729c1ce70680668819b5064f81d3d076941ff2064fc18e549dd94fc19eb089b81960079841beb066941a756aa06995ed5ed01f237ab76a062c019e10788dee0bdc38d96003ec0668419b4064f41d3c063911775068a819c1aae066b019bc0c3e08981d6c071803abfae8424106fb403ea07390193b065fc19b2074e818e23ddcc1a28065c01dfe06506ab019ba3e70a1c4286053c067a01aa60c94108041cb70669c1cb9066ac1a23067f41eff079841d7706fad7ca52e886817330c541080418a25ad56206a9c1ef300dc8500437214e010dc8528043fb61601a98532904026148c1067a5d9028732fffea210906486e82c10d84108041b3284c921a040071d81cb63bc5c192d07f85da819710669019fc075d0192e06b99073944400a974304187e081c6f42f77207276f065ec1bb906a948f00071d0192c530075c81ae277823b7a206ee003b9071cc1cb3064a81fe6064ae596992c10a0d54b81a6006b881ca8065e81fbd29ad1dc1dc57f018fb07fac192c07cf99f0567577607bb818bc061ede881dee007431405e89e942b56fa586e82c1066d019ba74c961a04afc03b4072b81969065f01925 (cond (Nat.blt j 31) 0x10019a1081db00ab68ac41af20a0ec1a6a068804f0042f0aa0668192b006bc419ef0679019f73428b82670a2d81aeb073f419ed52f064c8283c0668480668c1ab3067fc372196011828ad56c069a01a603722683a8070f01ca23a16250640d86538041bb1a9653290402d94d411fc4ea632ba1b049ec0429065e81cf9067ac197b4c197d06ac57901a270a42aa06bac19be067c470a2c89841aad067e55fc1def2428a300754340419e80768028af06b901cf6067995b55b8db0f98df49881c3606db0e881c7c5ff781bac1539c18a807fb81f2607cd19c01b68a9852190594ae86c13c18ce7aa0d85328040424066e419ec07f065d4e2a506b9819e400eba430428ac23b065dc1aa7067cc1cf306794197506aad6f81a2156923d071dd90a2a8d9c1c315fa06e8d5f650ae86c13a006ee81cf006780ddcdf0f801e22675567067f95e0025d50810a1ec1abd653ba2b05fa65321905b063f217250a81fa4210906990842415640d852180432d90a01d8eb65a07adbe92c100fdc1cb1073c4b065a01ce7066e41daf07ff019690a2fc1f7d079b41e6b079a41e6506fd42874069fc1a690c9541805ef9505882c17ab7ad6b909ecc3063e41a6d7bf1c0072b81965065981f7a079a01a7c07fe428bc076b01bf27bc7aa7ac6b87ad066a419bc07999e89ea1eac1ca806146800fcc1cad073b41a7b 0x1068e03ac1b819e20615ae0a3dc2901b2c0a1f41fa607ba01d2406de17881a6e069b01a746e31c30a4c01eb45eb45ed650ae82c10741419bb001a23068d83a41b019bf06781f5ac5b3060077b81e0bbc28f50a206ca81dbe3fe064a5e72d4ddac19f30dc7538041b1d7250a8183c942a05fd419b757f01a841f7668fe804690758c19ba067bc1e7d4660a2fd5a5c0a1f9b077a45d43901ccba81b2b068a41de10a3c01f41b25067f81a31067074dc1a27076e538818e906e9c606fb4b49d7250e810a6480372148149fac1f5e940214c9010a0b01c70066b5406db81a7a5b807dc81f7c069a81ba60dc75280557bc0119019f9068b02fc18819b506e2e5076f018e406e8828fa0a4b81b26068901df2feba209041a7700a420306e9ba92c1085420805eb0043f067d01a270ba7419b00692e0076dc18bf06df5006c8419ff0a3981cc1afb074bc1a21077941df706f8c824a0751c18bd77d7e247c73f7ab721fea6329041a72068f01a6607dd02060e989018cdecdf0ea8df90e81bc03819ae0672be0a3902e01af9076b5bf2592e82c106785d9db0d87218061f250a81010e419ee068842d019aa0632ba06bec19f906d5c1b7706bd43250c20100a4305040290404106c4ef00c94340428e5076941c3f932ba1b0402e985410c93208041b3a069981fb45a407da01b72068e9906e82c12e4735)) (cond (Nat.blt j 33) 0x10a6b82a54ca0106532080419220065320042a550a01079a01e6a2ae2a806d8828602f9070a07cc19682f40659c1aa62694a30dca62804ca08e8c801a6d069ecc98c90c8c036a1901073e83698ca0107db69b250e8100a6ce65aafaebe62c106d8019bc007076e40341db2068f80301db1063a002c1db05b100a0a4a403c1db800e0a4c80401dac066cc03c292101006cf003cd076fc0381dec00d077b40301dee00b078bc0281e36009079c40201f3000707fac01828e5068f001429260040a49c00c19f30026e80019f20fc0ab32206d8c2069c46012801d3a072067c42a8c841a35069a01ae00fb06d881a6013706e981f828a50a28c1abe06e801827074d0180f0fa63477c1a30cba4280419b90e7072a5ef8325d060106084183d421a60b0419bf011f01d76067b41b81dfc1a806d0f70a62fd06cf81a3c075a81a3a068c41a64077b028f2062b540bb0b818a0dc8328042b819ba33462f06e8d7b41a7906a8c0361d5010d875380436150e017245f3737011dc3c819e80a12f806ce41a37068b01a3f0750a3a41e2566e00ba424041aaa85cba4a04029084c16287b976f011cc1d2d0679028e92c2c82bd5cc19828a8065077cc5fc1a28068ec1ab30ee07d2f406cd41a3312a077ac287806fd5fc8406a9c19ad4ffae98241066d5d4e982c176d0019e107a2f1077a01bf276e06fc01a25 (cond (Nat.blt j 34) 0x1065fcaa41eff0a28ffad50a41075e01ae20a1d9280db61932cac126b476a7d863a04c590828123e2b0a85cb2b04ac0007e0770760a1079e4da81f2307dbd49429a80086325041cf20739828bc4220a2f836988601065dc1889a01ef707bd4d901abb3662350a763080418f2075e08e028722ad2af239001cc29a4086321804197a27323a3fe065d0007b06a075071601ba1067f4014c84c10840a390196c0a2e0dfcbc4cf09c400720660794f90758c19b406dfc1b3306dec1b79079c41b3d07de41c2737e07d841cfd2fd06f961f2d0e817fc5b3001dc1981c01916ac1fbb0758419b2501fed2e206df419f94b546c47507fa4e37c0a094aedfd81feb4ae081def06acc1da93ea3774ba3b906cb400760654f606f793d41801df006b07581298dec2824db6f54b041ba906dec19f72b946f1c1f7706d841d2d2c2a544201832951b041d27067b8c84da1bd18cad46c100a7326041ab7a7db63a052cccdc9c0cd4be0006a06806f06c074e41bfd06aa13f0dd01b7500a965504293c3e13b04662ef43f4b106ad01df02fb07dc803298d010ca320804caa546810018c19c181f06a074d01e6207990cac1ab006a992b4c333a6c953a045065cc1fbd07dfc287d26d32e3301ffa7d953a041aa10a73208041f7b326410a04051a070ac19e72bc065b4933420ab0ca8cb004db70184191906da819e6 0x41a30005c01ff0005c6ea58ca41005beea54ca41005b7eea54641005ac1aa1005a028a8005a4e94013aba532190401310a3b805e70a48c05e60a4e00163ba952090405e30a5ac05e20a5b8013f3b5004faea484241004f4372a6201004ac1abe004a832ea1a01001eb3069f0012a4e5001e7b0cb874804007abc1b6d001e780cb86480401210cba8380400ff060c8007aa41ab3001e725a8001ea7068f80079c15cc007a941aa6003c94e800f60699000fe0d654380400fc0c654380400fa5a8003c9a800079f199000ee065f400ed067d000798c32e1c601003a819b0003a5cf800f1067cc00f1066e800ef324003b819fc003bc1a39003d019f800390032ea081001e3700cba80040078dc032a6181003b8032a6101002e8032a5981002e12c000e800ba9670400b000cb8600400e1079003955c800b400ba5430400ae00b85430400b10098543040078e0032e4d8100297900986330400b74400a300984310400ad5b9002b50001e2f00cb9260400a4173002a9a8c00a900a65200400a800653100400a500652120400a80a00ab0a107a8c1bad4a03644e907a95106ec4f07cb48f8cfc1af14ee3742c02194dc14e12ae16636f0c1cfa52200a76340419b036c370079c41ae54230a1d4ab019a0001fc1f41f82a02941ea207a80dc4ab0db4ab81f76006543004fa429ae0a6c0da50a428e5)))) (cond (Nat.blt j 41) (cond (Nat.blt j 38) (cond (Nat.blt j 36) 0x16a74740675370feda38041be8f618a810a762080618b246c107da84ac026b42200981184026946b009991e8026547a0099529402654fb0099149402635a3009896b402615e8009817e8022c5fb008e58c8023d63a008f19c0023b6a0008d5aa402386aa008e1e900237062a8023606d88023306da8023406db806b33e701ac81c7200891ac772be62c101abdab402226ae67700888ff002216ac676008801c7b007fd3bc01fe3fe01aa01cec01a9c1cf10088d7dc0225d76eb5b040223a76db5b0402213b7008801cfc007fceec01fb47f007f69db2d6c1007ec1cfb007dd38c01f906c8001f8073e801f74ab007d81cfc019d41d23019d01d28007c55a801f006cac01bea8c964a0401bc060d401ec73b006e81a65006e69f258e81006dc1aae006daa3258a81006d01872006cd5bc01b206cb401b106cac01b006ca401e00609801bf5ab006a41e28006a41a39006a05b001a6843921b0401a5839521a0401b207a8c01ae06b8801af069b401b4a96b50b04017f821950b04017c831920b040179843910b040178832910b0401a6069d801a5069f401a006a8401a1068f801a37fa006946881af80068c1f2e006893a001a407cb801a352b006896b001a107cb401a007cb8017f07cc4017e07cc8017d07ccc017c07cd0017b07cd405fa07db005f907ecc05f807ed80175fba9529040173 (cond (Nat.blt j 37) 0x5d881a27101bb56f10adbc4dc2be757d0b80ef0e20a889cc82a780b307bf829a26f8078a01ecc841b31070d83b01cbf0648400fa73607bdc3c43d8db17c84ec40b05a0a7dc83a05cc01efc6f60be0f20a9c82a1c8601069898e86dc3a44b01e404ba4b50bd12317000f156e88ec7c100e01bf070c81bf945fa41ca14829f72c2073c44004d02a2017c07be01efe6f206cac1d6e1370e65e15b454fc83a043c006e90ad9c4bc32a55201078fc2f003fae4c107e6f31029d5dc1895cc03728c810eb081bb506cbc29b1075edf948f14f400af8828ee0a7e19f82d42bdf6a80a90036a1ce014b007bc02cc4d40078e41ef1863c92b042bbe0a3a829f80a7d837219201679073bc1ce50a5bc9ac1ce2a6c954a047913bc956f1c022d2641f71e200a9626042c42bad0a5d0287e0a2807c468c5fc2bdb914fd9ec7f01c2306fa818c842017b97b70a92108041841ee807bd029260a7a029e6073802bb80a7b828f053743767e6740ae07f073a9b9c9982ac1f002a1898150c43c56a0ab07ada6eb5b055e98f6a0a810da643804369882010730fed6380699324ac1235bb216810a9e214f24ac12436a14e01a85c94b0400a1c02859b59c828fa0a5985d478c287243007806f072c47ecc0eda6280490a3ac1f730064202050fc2aa40a9cbfad08241852c91b058e150a81d85eb4b068f614a810029b4 0x11e126c216284f5de42d5ccdb81bc41fe0682b7d22c23000ca86205d84ca62a045d81d346f41002d50941087e07b59c82dc2ab9005c5e817a84ac7e05b41fbe6e41386e556b07bf806db9c3c43c99a9991af85b1b8c0076c03f04b4182217e0099421201000affc2b402a548c107afc2c3b0acf4700988abc9e01b00294c94106100a9536042a4c86010a5b48c830acb42931101d35a86cb3b05cc4073307ccc1eb306fac00660a95418057c01e7923f180150844126c0aff0292a0a4b01cef2ad0f30b0b8385ab568c296c0a68835ad5b10a3e81d260610ab8bee48424106107ea429af06dcc1b7206dd00079d83c050748441320130af0612a85d7b09b43c9bf82b7c164148ec2a5486012029260a4a028680ef6397296a90ed0a5f93a93b18a02f44c01b7d0a74318044f69f2552810aaf169c1d205ab01be81e710ac84491d8020a0ec1ff56366ab7260ea7206e373e138002b20267087858ac4ec1d28725283d81b3b00600feb97042ba672b0a6a01e2e0abf82a030aa804e5af18e46b01ce50ca6218041f2b07c842861621722075d400ae8bed4842410abec3f81d2307b7201b1116902d14a480ed078dc30649139c1925002afa0fd0a4342a81e9bfc6c03c01b3511d908f835a30b36d3814a07063f1ab02fc3b01e360a6902a760648c1e2a06492a3250a810649400abe01ef81ae)) (cond (Nat.blt j 39) 0x116a63d075e5cdd8904d17954f42061cc2a3d5eb6a713873501aa18b9dfc28b8003d01ee91a3075d08cc8c81df516416100b96470428b21330abd02a3a0a4b82abe061c16f85b45d01cb206af81df60da9628041ce36670a2d4507a9c2061c819e9061d06f8007a986d99dd5a7c943a0599c3729ca010029fd072b8183817e2360090a023e1ea175061a08ec1cb1071e01d2006807de1daddc82be9077b84f44e86c46b428ac0abb82a340a4a0186a16e17217117000dc734043720c2013e500dca30040210c0816690e21b21270da8728056947fa0ea58a812641611791f7160743960b05ba8027c602c390660e568b28ac436f076a87a521a041ef70ea001eb8077904c150a5981cb60c2c700e927e0054213048b81d2e061a83a81970221071e05cc1b75002be11ad1310a28019b81a612e0a3f099429640ab881de207ad89cd8cc8807f83c5aac196f06acc1970074b5ab0197211ce950a81a7b542a047dc00ae91dd41d32132da9e54b05aa9aa5af000adb45e41eef224761076f44a418261aa00e1e7085e15e4035b0ba07abc226c06fd18b01eed1f90fa1f70dcfc1b7a076ec49c58c2abb0a4f5a90196806ab0196906b065a8196b079bcda0030a949c1a381f3e0b907ab82c66141dba129126061acb1790a1e02aba23200a8734042a1cc601701b771640660a8310805af81a37002c62 (cond (Nat.blt j 40) 0x10b2c829be0abb02ae80aba9db81de4076e9f85eec80f60a9901db70d76438041d90c20117c1786630fed738045c9cf6a0a815e6438210a047aaa0b246c12370141617b507d8c5073d01fbb0a6dc68839ca842ae5076f5ee85f82ae3076cc3cc1cbb6310a1fc2ab973a0a8bd8c01f250ee6ea0e60eb6b9076945b90d8842810076426058f029d0c20172a637005f88e038d01bb5b70ab9c018c84c17a962a951a042cbf0a9cc2a750a9c5b901db76b37b4174002c7907bf8d13a7330a8a01ca07ae07cf02cb862a76562927a22607eb81fb4075f8029d8801073b111b70abf489899899c5f068802a58881245768115062902af20a9b986b86317666351695fc0a1c8287eeda9519041c7f0da963804c008fc41400a38886e70dca538041da31771fb5bc0a084032e76173b163067ac2a6c5f60a1b001af73f0c077d63a07eb01ffc071e0898287601ae16d42a67636071ec02b46418780b00fd07bc911ac23c5ad29e89ce57f81f300abd85dc50a1a028740a9987d82a68071d8032a54416e00aadc37294a0107081de41d7cb96321905ad1cedce5cd003550ac0f9061d0677e07cb02aee16d0abc89a87d81fa473e73507bb86a01d3c1bd23e22007fe068c1ff607fd08d98d18d419e15b100a73240496220c8cc1c755a363022473273572a739ba6f54b05afc1d78221008cc19be235170 0x568400b395f0ba2e32c9b01fa2072e8be42aa21342840a7f02bfa2662781e507a7396ab22677f7b10dca548042a73077d41c727b52332bf0d86318049a1eb41c760a9f001c2a7f1310b3e42ce2702dcb80826907dfc1cb707d9c1d87e83b428252a52f0067dcaf856380bf085e49f9ff19803235077fc1df37b307a945cc00a090287c22277c1791ea0709000ca870805fe428b8077f10071c87d402ff2e723b1e57326210a8431804292c1ab1fe67b1720fb008b029f527f07ffc0542cbb06f447088ac29f427e07ff801bc2762ea00ba867042a702eb0631206b50ae2b707cf81df67f30dca6480421f00ea2038c1ffb16d0a49c6fc3d97ed9d869800a9d02cf00b18c8ac29ee0afb06dc6d47e1dc436a192010a9946903981c646706740a6f41de91240ae956cc894036d0fc6b11b707ce8beca8ca9097ef00ca8670470829eb6fe1b26ed002a5482010e4a6c952a045981e741a127cfeb5209042a6f06ea6cb52a0419ed07bd02b60067b819f1067c001fe0a79de841e3b076a9b9c1fe7001dea0a49829e67a006e801da964a952a0400b2ac3c9a9c6b450a02a907cc0b85ee43e82d82a680b2d029e20af8029e4070ac1dbb5eb077a17a5f95efc2179669076f82b7a0ba070b42862070b000da8548057b07910e1486810ab856b800b29c1f2c6caa05a1ef01f6a3c6a43b8c073ec1fe2))) (cond (Nat.blt j 44) (cond (Nat.blt j 42) 0x42b6e66607f897e81d2c6a2249b4a2b900e0a7b47fdef4d6b2060dc2cfe0b60a0dcd9c8e8283d00a762204a1fc6bb241e26075d42baa0adf01fe407f8029f01b11b50712232220a8078d0af41e3e0b591afc6d0183b4402e504411ee0ac9c7f97dd8ea54a810ac8036a14a016b966167d0749ea172d2c1628541a049982c270b084ca104281a84c91b0401429e41f66a90a0b8371d8a017b30c2b020a79c6a1ac41a07e87e46981e35060981832065008bc186b0c29e21f47b20a2c9f8c182c0a2c01fba0ec6a00b4d82ab807fd84881eba0b2c818257b6078a83e1fa000b2d429e767f0a2bc00a933b3b20b3d41f7a06f0ea2f36c9f01fb2073a912e430480b8420b2d0994b801ea620182a25fa01a01fb81af7bc077c4ac4182f74296e7e306fa002c2a102e31fe07e0b3d01b83a4bc9a27b07ec41ce907de4a07adc79090a59c62bf00a963205daa5ad50a810dca6380457b8060d018c1a2f00e5425042ba1068bc1f35068c41a32002cef07dd18e550a810868c1fb1063a01823079fc00a2a02f1ea01de9079f87a81a2b26c001e7f07285e9c18210a29c1faf1a101cfc1cb5071ec1ca01a00062b91f40b3a81f6f071a81902fcba1027107e9cbf82a2100a9525042a2226a27c1e907e73d072cca841c6b7b5181c7e071a81dfa0a281ee9fddccdee363aa5a817b2a95eb2b0658ec86c1 (cond (Nat.blt j 43) 0x448418a726b54a6ff0add040aed82be80a0b10a5bec0298c90100a6326041e700aed86d400acbcce87f87e89b018a40760b5982a35267061fc182507506936b0a39dbec29690ae8ccf02d75060c41f2f0aa849a121cbd829d50e01238076f46f02ae20c8df69fad6c11b36d7e08cc98dcdc00730b58c2a32264061f018220720663680a391be029660ae802b2c3390b5c8182e07cb02a7e1f726906284994f1ba241dbb0fb3371fb11be42b6e06aa41e7a0aea0ea4eb4a72562723e079dc2ab20642108042bad365060061854cb1b04be800f83aa00ca655041bc2a2e2607fe06e232060bc1e76060d1bd029620adf0188d9028e036338f6f70b1901f72a62cb1b0694b2c6c10799828b21e01e700a85260471b3a63c92b04422d0eda638057fa9b614a813800aad41e6f00da87605e1b25eb306d48d86ddca8898027a67f007a48ec18732281ed079b0ce82afe32900dca60041a03fb29a015fa63322222528cdc015085c100b410305ba42c3607d9040aec02ba007fd18b035d8ca016b322d328541a046c8033307698694c0aaac6c58ea14a8122a852cb1b04035d8c811ab1a9002af32ba6e00b0e57902b3530cb01da21a1077c42aa7a83c92b04467000854300402a14d411a82245f05bf002871a84c92b04210842010adbcc9dce150a81942b10b04021504c10b09aa132c6c100acc2b7e 0x107f0aadc90a09429390a18c1da77290ad842d3b07acc187127214432d0b83a13380cb86d50c4241061b81d207e90a4d818ad001f42a82a6927b060e42a470c2331062cc28610b6f4c942937727061a82b3f0b4e41eb1061bc9c028230aad418380acb41cfe074b02b3b2ed1ed0bc764009fc79018b707ae800a80a99c9e418b114283f0acf42d3707abc2c25060dc29357250a0841ec2ab30a7060d82b2b72c3a5062c1fc040b2c42bbd077c03f47ac2b390f70f807ab09bd50ec42c12720f80b1f1ce49a5af83e43eaa0b2c6c10018ad2773b107ff86a5ccdcdc99c3c03901cf90acd800770a40a98c9d418330a306191ca018ad0b5d04b08a09e8b0b2b4a3f30abc58889e41eb5062c833b60629889d4ac394025500c13e70b0d81ab9008989e02882a61273060c4285c9890b5c883f10abbd8809dc1eb3062c17d8ed41d42cab2240aae5fbd9b4dcc2ae50ab8c1ea9082c610aebc29670a4b4fc01cf726d2bc7341499000ab901ea80ace8be4d0ab889903263733a7dc85a049ad9f01cbf62662567a00ed82c660ab89ad836a0c6011ff081cf300c61082812b6068322007fc9c4cac2db92bc7e86bd1fd007f81e82a3926b060a41e5bf8207aac9bc1dd7e02ae71e16b3002b3233f06c0b5e0db8183407cc88841ea00790a8e09a9bf8296c0ae9828ea1fd26f33d0aa901828078062882d69)) (cond (Nat.blt j 45) 0x41e6100ab42aac0a280187f0adf0b8c074a882d230b684af01877063c5db018e12842428610b6e89b02b2d0ad84ee4287b5999829232bd0818ea0cad89e000b6e42b2c3b85429200ad80287a3ba26d0a4901db0002db80acacedd40a3fc2b3f0a1e4ee42beb0b1fdc9d03cbe81e2e3286b438d30068ae41874063b87061cc2b6822814addfc820023f90adf402f62b527d0a1e82df60acc9df418eb6b408be02bfc2720a3c81e2b001d640fa3252ee0b29c0271074d000adc43074d0036f077e8ad498ccd8182733e0a1d8296e0a3b89b81e270a5882c3a6fd2b900ac8186c0ad841db97620dc76480520b3e018b6063982d7627725fefb2190a410a0942aa32600b1d42be107ab01aef7aa3b22b22b1289c828f71852f007890bf84fe421090721b90ac16a82a826a008f4abcac01fb47fe2726a70639ca9c04286fa03b218ca4123c075fc02a90618c2b38076c018be289bc18b7200190c441074a41df70c2bed0b1e4ea41d2a0a1ac2da60abe48d8e97ae5086410018b43e2061802b35076b418bb06184726c0b59428bb0a2fc28e306b941d7b10293f0a1a45ec015040c1eb54109042c2b6bf07aa42cad2673a7002da123500fac29390a4ac2bb70b2ac1d790828b70a2ec6b428bf06b841dab0a6a428650b6808d000b6a82be6073fce8800ac0a9ac9f4183b062d4183a061b02b2f0ab (cond (Nat.blt j 46) 0x429ab075d41ef276b07be1cea18a810798418ac2e400d3d12b92ba0a6dcb94fd4ddc0310382c600acd0cf0b901eef064fc014b0aee4283f070e90e42e390add428b70aefc287f0b7f002190d81088902b300b3a81e01d7b075e800c93e50aedc2c630b1f5ccc1b703b5078fc1e272fe0063e00061003fa55410050b6cc0102db40043690062bb0052bd0042bb0033600020a8880442be50ac8c2abb0a1c420b5d08ec19c2973078ec006c2b1082b7040aec2aba15ccc28b00a0c02baa001acac0d88ea4f0ac84292b0a3fc2ae90af8cedc29790095430044063f81f7a0a0f01d37074b1cd90e5486813ae078bc9f8ce41eab07bb46c81e24001a0ab4cfce98c0abf829280b5cccec18680aad8286c0a3f02b6c0c2b2a0610709c2e3107b8c2063f01f78074f4ed8bc10a0ca01d3507a809f4be41eec0788c02c2ae50a28c1dbb0aad42afd0670a48428a91e8078e818a12a10a68400b5c4ce4a0aad02afc0aef82c7a0662ab14fa8d89a0c29b20a48028a81e70dc730804187f0a5fc9fc1e38077c4aa0ebc00642a933b3a2202afa0a4901d312b30aac8eb018f81bd067d41f742ec739421a041e62077d440060aac028662b10622a73393aa1be0b5cc9f4df41e283373a91418f607dc8af82aac102ba04233b00096423041df407af01e2ffe54219046881e3f079880077c4b90eb4183a2fd 0x400832019c7064a400c1a8bf800de241eb40033ae005066072c8010fec010807cb0010b1c18418250032828f10020a2c80741c823f801c74406059e0abe82afc0b3c0afc1dbb2f4379065b81dfeb86e52b0400830a5880119682b3f0b1b428f7077c90a42b790a0bd0941e8009a07bec0091a0041a6160b9902bea0af902ba00a2a8286e0a38840b9b41da50c84318041df90af845a4cf0fa0bb42b3b37feb8632904ff0fb4f901da80710aec81b82bac00d4c2e610adf428bf0af9c28a70af8420ace42cf3201da40b6c0fb8f981da33ec0a100c5545920c2e600adf028be0af9828a60af806101ca1079d4d8029b007bd42bfa0aff02d2a2ea431510b04196407684fb01fc02924140aef828643ec070fc63eb144081e7333e0b2901ef306ddc19632e800b3d34429330c1f230af8c28a30af8429393e83792e74bb0afe4db858c1f63))))))

theorem ok : empty (outer blk 47 700 48 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_case4Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1.H4]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 47 700 48 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1131 : CC8.value h 1131 = h 4 6 11 := CC8.value_turn h 4 6 11
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1435 : CC8.value h 1435 = h 5 9 11 := CC8.value_turn h 5 9 11
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2509 : CC8.value h 2509 = h 9 12 13 := CC8.value_turn h 9 12 13
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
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
        exists_eq_left, v3038, v18]
      cases h 11 13 14 <;> cases h 0 1 2 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 13 14 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2509, v1131]
      cases h 9 12 13 <;> cases h 4 6 11 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2509]
      cases h 9 12 13 <;> decide
    · revert c9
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

end OMACombCase4


theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1.H4 :=
  OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1.main OMACombCase1.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_case1Proof OMACombCase2.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_case2Proof OMACombCase3.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_case3Proof OMACombCase4.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_case4Proof
