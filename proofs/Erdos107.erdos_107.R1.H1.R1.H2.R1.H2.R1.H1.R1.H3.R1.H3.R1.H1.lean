import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-! Split the case by a decision list of fixed values: part i assumes that the first i - 1 listed
conditions fail and the i-th holds; the last part assumes that all of them fail. -/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1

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
  h 2 3 6 = true ∧ h 13 14 15 = true →
  h 1 2 4 = true ∧ h 3 6 7 = true →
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
  h 2 3 6 = true ∧ h 13 14 15 = true →
  ¬ (h 1 2 4 = true ∧ h 3 6 7 = true) →
  h 1 2 4 = true →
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
  h 2 3 6 = true ∧ h 13 14 15 = true →
  ¬ (h 1 2 4 = true ∧ h 3 6 7 = true) →
  ¬ (h 1 2 4 = true) →
  h 2 4 5 = true →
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
  h 2 3 6 = true ∧ h 13 14 15 = true →
  ¬ (h 1 2 4 = true ∧ h 3 6 7 = true) →
  ¬ (h 1 2 4 = true) →
  ¬ (h 2 4 5 = true) →
  cupCap6 h

theorem main :
    H1 → H2 → H3 → H4 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro p1 p2 p3 p4 g
  dsimp only
  intro hp h67 h78 hl hr d1 d2 d3 d4 d5
  by_cases c0 : g 1 2 4 = true ∧ g 3 6 7 = true
  · exact p1 g hp h67 h78 hl hr d1 d2 d3 d4 d5 c0
  by_cases c1 : g 1 2 4 = true
  · exact p2 g hp h67 h78 hl hr d1 d2 d3 d4 d5 c0 c1
  by_cases c2 : g 2 4 5 = true
  · exact p3 g hp h67 h78 hl hr d1 d2 d3 d4 d5 c0 c1 c2
  exact p4 g hp h67 h78 hl hr d1 d2 d3 d4 d5 c0 c1 c2

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1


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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,false),(3038,false)],[(3021,false)],[(564,true)],[(566,true)],[(3567,true)],[(292,true)],[(871,true)]]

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
  (cond (Nat.blt j 18) (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x421908601005801d908601004f831508601004f02d508601004e825508601004e021508601004d81d508601004d019508601003d03f41d8c8601003c83ec1d8c8201003e41d8c4201004ac1d0c42010039c1d884201004a031084201004982908420100490250842010048821084201004801d084201003f819084201003f01508420101500fedc40404c03fb6d8101100fedb40403003b72d4100a00edcb30402c03fb690100600dcba7040100372e54100000027c100dcb9304000000cf0403fb6101001ac02e61c41001a402a61d410019c02a61cc101300d9863040440366184100f00c98610403402e6184100b00a98650402402a618c100700a9861040300321d94100a00a87650402130098765040191009876304010021d954100000003c10087653040280261d1c1008009873704006a00876300400680076535040000001f040261c9c101500876200404c01d949c101100765250403c01d9094100d007642004034021cc90100e00e6322040300298c90100a00a6322040200258c8010063c01d8c9010043401d8c8810000002fc10065321040780210c90101c0074324040680150c9010000003bc100763140404c0190c5010120084212040400210840100e00742120403001d0840100a006421204020019084010060054212040100150840100000037c100000af04010c8581 0x40167e532109040165b53210904016395321090401ad0fedca80401ab0fedba80401a90fedc980401a70fedb980401a50feda980401a30fedc880401a10fedb8804017f0feda8804017d0fed98804017b0fedc780401790fedb780401770feda780401750fed8780401730fedb680401710fed96804016f0fedc5804016d0fedb5804016b0fed8580401690fedc480401670fedb480401650feda480401630fed9480401610fed84804013f0fed7480401e10cb73280401bf0ba73280401bd0d973280401bb0b973280401b90a973280401b70b873280401b80cb63280401b60ea63280401b40da63280401b20ca63280401b00ba63280401ae0c963280401ac0b963280401aa0d863280401a80c863280401a60b863280401a40a863280401a21ab0f763280401a01a90e7632804017e1a70d7632804017c1a50c7632804017a1a30b763280401781a10a763280401b50c743280401b30a743280401b107643280401ad0b943180401ab0c743180401a90b743180401a70a743180401a50a643180401a308643180401a1076431804017f075431804017d065431804017c0cb421804017a0d942180401780c942180401760d842180401740c842180401720b842180401700a8421804016e098421804016c0c7421804016a0b742180401680a7421804016608742180401640a64218040162) (cond (Nat.blt j 3) 0x6e61d964100b9bb72e5241007d4b9372dd924100c98cc6a61d924100cbea61d524100beea619524100c80cae61d9524100aebb72e8e4100ae3b72e4e4100adb72ea4e4100ad3b72d8e4100acb72e98e4100ac3b72d4e4100abb72e54e4100beea61d4e4100aabb72d0e4100aa372e90e4100a9b72e10e4100b86a6190e4100a8bb72e8a4100a83b72e4a41009fbb72d4a4100baea61d4a4100ba6a61d0a4100ad6a6190a4100ace61950a41009d3b72e8641009cbb72e464100ad0afea61d8641009bbb72d464100aeea61d0641009abb72cc64100a96a618c64100ad6a61c864100993b72e82410098bb72e424100983b72d8241008fb72e98241008f3b72d4241008eb72e5424100a9ea61d4241008dbb72cc241009c6a618c241008cb72e88241007a7facc82410079fb6cc8241007948b372cc82410078ffa8c824100787b68c8241006ffae8c8241006f7fa4c8241006efb64c8241006e7ae4c8241006deea4c8241006d6a60c8241006cff94c8241006c7b54c8241006bfa54c8241006b6e54c8241006ae614c8241007c3b72c4241008ae618c4241008ee61c842410089e61884241005fff8c84241005f7b4c84241005efacc84241005e7e8c84241005dfa8c84241005d6e8c84241005cfe4c84241005c7a4c84241005bee4c84241005b6a4c84241005ae60c84241005a7d4c84241 0x1435869532a0404bf465879432a0404bd431869432a04047c748632a04047a548632a0404784a1547632a04043b987a31b040427862951b040437879531a040435879621a040433879521a0404aa431879421a040473527631a040375321ba0b040373321b90b040371321b50b040371a32b10b04036f932b10b04036d32a530a0403ef863950b040367321950b040367329520a040365329510a04043d517630a04043b217630a0403a6edcba990403a4edcba690403a2edcb8690402b13a0edcb7690402b1edca7690402afedba7690402ad37adcba7690403b7edc97690403b5edb97690403b3374dcb97690403b6edc87690403b4edb87690403b236edcb87690403b0eda87690403aeeba87690403acdba87690403aa3b5ed987690403a83b3dc987690403a63b1eb987690403a43afdb987690403a23adea987690403a03abda9876904037e3a9ba98769040338edcb959040336dcba959040334edcb659040332dcba659040330dcb965904032edcb865904023bedc765904023bedb7659040239328dcb7659040239eda7659040237dca7659040235dba765904033feb9765904033dba97659040360ed8765904033eec8765904033cdc8765904033aeb87659040338db87659040336da87659040334ba8765904033233de98765904033033bd98765904032e339c98765904032c337)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x1461b76d95b040461a76d95b04043976dca5a04043776dc95a04043576db95a04043376da95a04043176dc85a04042f76da85a040433a76cb5b040562876cb5b04042b76cba5a04042976cb95a04042776ca95a04042576cb85a040427a76b95b040536876b95b040534876a95b04053d987a65b0403ff76a985a04052e539876985b0404e8dcbea4b0404e6dcbe54b0403f176da84a0404e2cbd984a0404e0cbda74a0404becbd974a0403e976d854a0404fe876cb4b0403e776cb94a0403e576cb84a0403e376ca84a0403e176cb54a0403bf76ca54a0404fd987a64b0404f0876a54b0403bd76a854a0404ec4f7876954b0404ea768754a0404a4dcbfe3b0404a2dcbea3b0404a0dcbe93b04047edcbe53b0404b9986e53b0404e9987da3b040478cb9d53b0404b3986b53b0404e3987a63b0404e1874953b0404ad864953b0404f846ecbd632a0404f6b8d632a0404f4b7d632a0404f2c4d632a0404f0b4d632a0404eea8b632a0404ec97b632a0404ea75b632a0404e874b632a0404ab987a62b0404a9987a32b0404e298a632a0404e087a632a0404be86a632a0404bc95a632a0404ba94a632a0404b884a632a0404b674a632a040479874952b040465864952b040475874932b040461864932b0404ac471879632a0404aa859632a0404a8849632a0404a6749632a040469879532a040 0x45d88a82e1d52010b87218049d0ae98b80660dcbfeab040661cbfedaa04063cdcbfe9b04063dcbfed9a040638dcbea9b040639cbfed8a040637cafed8a040632dcbe98b040630cbad98b040631cbfed7a04053bdc7fe6b04053bcb7fe6b04062b66c87fed6a04066a87fea6a040533dc7eb6b040661d97eb6b040664d87eb6b0405fedcbea6b04052bdc7ea6b04052bdb7ea6b040637d97ea6b04063ad87ea6b040638b87ea6b040636661987ea6b0404ffc7eb96a040632c87db6b04063063b987db6b0405eacb9da6b0405e8cb8da6b0404f75e6cb7da6b040623c97da6b040626c87da6b040624b87da6b04062262d987da6b0404ed5bccb7d86b0404edba7d86b0405fcb87d86b0405fa87dca6a0404e3c7dba6a0405f687dba6a0405f487dc96a0404bdc7db96a0404bfa7db96a0405ee87db96a0404b7c7da96a0404b7b7da96a0404b3c7da86a0405e65f1987cb6b0405e45ef987ca6b0405bb98cba6a0405e087cba6a0404ada7cb96a0405bc87cb96a0405ba87ca96a0405b85e3987ba6b040572dcbfe5b04057347976fed5a04047776feb5a04047576fe95a040477d76eb5b040568dcbea5b040566dcbe95b040471d76e95b04046d76eba5a04046b76eb95a04046976ea95a04046bc76db5b04057e876db5b040467c76da5b040467b76da5b040534cb6d95b040461c76d95b040) (cond (Nat.blt j 7) 0x15898d8c5cb76ea196415f05f6ea10e416613e70cba748069f661281569569d364ec1b86d93b061254ca817710cb864805aac2b54cf61b94ec1014fce941e8fd559cb67556d1b3308e589d9a4af49c52fcf014e1588856c56453e3a407929872b7223f43ec3b81b23be674566641a4b30ec81b48e02c10a8ea99a1898248af09c12f8e0178cea86d93b07b654c2414bb2b786a932a05a902e188601216530a04053153b5633803b6a54137c372071000004f04f6f93e33af1a73b566b40183b6550a410fcba7804e9c8b4294ffcdfd6e58f57ec02190c4142e62a112c803654d4126386a953a04400ab612a4ca810ba864806df6a1281eda865904052836c0fcb98804cdd4b54d4036ea441124000007f0418818dabcf9d8c419100fcb878043f2e0a010fcb848043f2e16010e500b9822048e002e6108100b985207b6990a41509a59985a64b046c9c478630984a32b04ac59942e5d5201521630b065d68cac108752180403b862242250cb0b0bc0b40b20b05200fcb728043f2dd2010fcb75805d6e1928157400b87220402e1d08162623a3faa965429058eedf6596814b2d96ea3b0405601fc2803698d41eda654904a4661a023430d2a02e663a003fb2ca010fecb78043fb2e2011fc3a63620a42fc00da637057c400000fc1538000005f04cac7cc019509c14e4eda630907b6994a4143c (cond (Nat.blt j 8) 0x42ad7990a97b1898e37c0ba754807b69d4e410fda74806e369d2812a66bc6b23200fe53e32c0e80cb984804fc44ac3a25d698ec1ed97539043a3f698c64156d365ca810e76fb0e5fda31090421c84201972a31b04066f62576300a974304ff9080029d91c106007c5b73fb5f17fd7276eb6e70bc85ba74a06d765d281b5da74a0432e6160100cb8540403b69cc13e10fbcbfda9a072ffaa6810cb521807a9ff8ec13ebb5d982a055a0be365f8cac1fda6309042e5c86013a5003980299514123d0bc0e9c5da64a04cf1ad006696a95a15ab5b376943d4351f94275af3418832e1d2010f8248015fd6a56c56dd6f5ccdcc4036e1841b5d864a06df61928116c16a1685b60626b06a26623360e20cb754806df6196814ac0bc0bb1f2183442ea1d201683c40078dca8759048bc032ea1813e800bdcaad3ec1ac0755d16a15e82f8f802d4fe95703a7d864a040695c95e0ef82cdcf1b0bc57e4284113f84c942e5a05a61ec76557c3c03b64d414f72f36e15331dd0600a8621806e1b4cac1543872ff66281d86e32b07657f8ec152c01aad5dd5c4edc2b108540b556b3f13002a1d0814265781d3c0bb1ae800c840414476da955f478dc269637733217dde259a432e9c60100a871204917f57132733b54c424153eb86d53b04c2c2dc031590d0ae57056a3b00a53fa0cba87804ffd5c5567f5771bd 0x163d66f6a100cb8440432e1060172fb4da32a0403b68d412cfbcd7a9b7da64a044cc3c17eaea74cac184a921a07b648424100d95250592a54a81dba950907b6a54e414293f11290ecba9d53b0400bc62f6396610eb0f35bf5b53bd3b1dba95390402dd088187a954a044903a93f807390b80f463d17d4a50b6cbfe98a05ad8b4fc47cd86e93b05c9c4816b43d5d2a4ca81120426530a042dd0820101fb42ea1ca01282b407310b00ec62746b66746d1c032e610143c17417007813b07f464fea6429047846cdab402e19101d86ea3b05bf55f44a4db4b96d361ca816f201edc4fd89d8bc41e71e51bf62b0cb8758041f432e1ca014e35293a13697350a176b5e3131132133004f04f5ea029c38d7f91898918b04884d4bd0ad1c90ddb69b98ec1da6ed3b044cbb698c64113b57773936537b68c42412cec0a0cb9828059982a31b043f832e0860100b842405d82e35d52810fd5b30ffb75d32b041d85b85a803f98d41d75e32b056b807fd302d98c50844ec3e130fa2b70fb6e10f95576002e66f677a07912656c974a32b044bd0dc2d17bd0cd8a5cfdc8dbfcfac3d1b74ffc4e418019f69bf8ec10645aa01a8c1d97b50c57a57cd79d895706912a000006f044a84ac199fe0a8870654221b01802ea5d81dba753904fe982a6169d2c198a754a05bf0df8067d7f3444941849f421d4ca0177006f)))) (cond (Nat.blt j 13) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x76eba62c1060886b06845fc6800087c868d5b4c9dfb5afc690ec5f85dfd0d4fa58dc69c05765b477001b844080087bd5d16c9db805795693257e96bb1a03ad7bd77b4313e56331a3004e5ab1ad9af9aa9ba1ee84b83902a87b4187f061d95a1599580c914c9ae83fae1e016c806f4eb22316a00eda850458432e9ca0100a87220427f8062f44d00735d86ed3b041f85b45bdac19f99a10d05c85d44dc4e04e85b19981f403fa4d4101cf9581ac9aa069068dad8bf1491ab94e14f8029d94c1061b4187612513016c6a317d07fdca8659045f81801e05a048cc42487a932a0418e37f10fda878044f8c00fda95072ebfa6c14f4b7d932a0403f64cc16fe00fe9370769b94ec163a672da6e32b0509c2e9886011641670049003b699416a06a85fc16c13a3ac42c7ba062e1f9832dc86016633b3da6e93b07b58c42410ba631804f913a04c007b16ad66f0f377f0a906f1b252d67f1637ad6a32e91642a92e367b52552b060ec186417173d0fe67167900da86704036a180100dca8105206a0641340ef0cb871804b1cc00a9322057b003694d41b86da3b050f9080014c80417b976fed952090518115970199d9c5ed5d96e369928164a932a057ad0f44ed464a953a04027b163514d57cc484fc4bed6019b0187516e1364ec1b84ed3b06e134cac15e56213e17af01df99a0036ea04166113c0ea 0x126c061d89ad3e09a407e385b964a061ee59681ed963090418722664f426826526701ae5c849cc03a98d412fe2e60c87218043f6dca01a9721090402e5c881012841d1bef6e7a8ec101c27257d7377610a17fd76d56926a1ae136e3a9ac12f0a64ea3b044d5bdd1f4057a7345662672f077c00edb85041f4183b26f2705f77b900b864205a803f6d920123752b2724796f312ddb6ea3b076dfa8ec1c7d865a043f6dd6010c75218051b80062cde9d1d50e4a0b98218065ce982c1218730a0400fdba98043f6e5e010680fdb9480418aa33200ba942054d7b6e98241edba639043f6e0a0147246a00ba8220418650c9821806086982c101c98199bd018e05b65b057436c36257a7de7590655ae0623aaedb950904a17b6e54a414ec4ee06193b6d48241471a74b52b05234b01c8418418bb56f64d9d85ab50181d1895a95b16948c02e5d081062f5bb95d0d0ca86480402a191017ee1b314866800db935040524648869ee192814217a9003f6e1201cafdb8a0612e4ca810fca748048a74b32b05af418350018c02ea18c10ca87280432a1d201391bd18cc060c61ee4ca816b8db9e53b040062a06f83f6ea2011b74e9edba95904dd06cc02ea1c01767188014e03f6dd2015756e75790fdb988055c818a2062ac6e3b6e54e411a31ad36d36b63d0fdb878047ac3f6e9e01437edb865907b6ea4e41) (cond (Nat.blt j 12) 0x1779c8d754a047ac02f96237bd7bf37d2f247167d0639cbe8becb8cb95477b2bf4b106384dc5ee57ed8942f402e98cc10dba9480436ea5601695a75b32b043bddcf5938cac1215b0369d52011ee0a7541805300c9844055058c2c194a721a043250420101eb57bdf9d7ddec418e30638418bd2b4c95d64b04f0c9851804c008751006569c86815a50c951080405f17ab7ad36bda6eb3b05da0b98afd0f99a818b42e72e82b02b2975b32b046b1d94aad1f418ad33d7a57bf064c53a402a5c8c1c97d32b076dbf8ec10c9754805cfd4e449f69f8cac1062c25ee98a81c5da74a042882e3236e9e810036e5ca01c8db97a041901880064c4ae439c1863c7d864a071f659281177964ea3b041820cb8e96b045e18ec18ad00c754404aa31f65968100389dc96d1de1ec81ecac46a4ac8192a064816f03faea6010707755ad06f296c490638c18bf062f418b7062d54a4a959f713660a814be0740cad0a8d0a02dba9950a412fb016d16902909ca12e98a814f5eda621907b6e58e4132f3c321d5201015e5eed6bc03b6e5410712a7063d05fc19d5c9ed802a5cdc15b176b7750b5061cca9caa018ff76d73706106b543f6e16010af07c26a48c964a32b065968cac126c060fb236592811432a53272ff2c32e5ca013005ab76576f0af061b4a84a8818ed76726b53f24c949e899cfe616e99281 0x4183d26c07dd9eba7a07fae98e4100fecb5043fb2620100ec9750457eab75e32b071d78cac1dcfeb7a044008e14a8e89d72cca810dc754804062b066cd9bc182963f062955d55cd5fd89c198b904b036a086014286f656c56656aa75b63b06632dd2810cba84806129d4a81064800066b5ffd984256f56d06012600193c06090183866806088cd58d8cf8cdd2d8021d50810cb8548042cdb80192a33d068a88e469419aa63600da86604ac45a819a733d3333257792243275b532632462d0c8f4c8c8d818f523ac8da74a047d98c18a98161019958fd0adfec3f41843e007f863a060c8ce1af019263390689819a66627fc63266472e217610a057d5da4a330eda610904ce12b818765642330fd068d01a32984a61b055b4197176a1281063a8192456a5ac5aa0cba94804326152015fe73a985a63b048bdd4e982c1218530a0406b2063f019a6724007621006a58842410096425041a2d7255e97eb7f106094eccebceb5fdc0321d1010639045a2063eb17659281c5d984a042b55c00065cc2c4c9daac18f532806707e0097525051f801d48481a652109040065bdfa54bc1a1f8d895fc4c8da9c18f132462d7e70ab0f8721804021c8501008721204e90cf839cbe4b994b91e0c88ba8bb1a0d972180473f13b10a00db984804036e600100fdba50418f22e47e81f1574062d803b65d41)) (cond (Nat.blt j 15) (cond (Nat.blt j 14) 0x7a54842410019af065b592a14a8123ba85b93b041879648532a040069ecded9f432e992014a67343f06f65fa2685f836000c874204be83721d20100ba867043f71d201728dceba8a0773fae281feba959040064b002e9d94106aed8acac69d484241063c801d948c19652109042b4ebd4a1d6ba6b80087544044981873065dcec4643397ba65a0418743bc7b00cb96580432e5d201963ba0b057d4012142e061c0eb9a881a302a1432061d818e60ea599e0fe0fbbfa98c2410d1ed1cc032e60013ae6000b0eba630907fad8c2410f501090ba16a81a2a3a33a4564065c8e941a722a10fb428061a819f042c061c0206998182227474ef98b018267de98518fa0182c40dbc0063ed08cb9d6a43e909c1869202c418bf64378fb4f95b12a11ee418290af3b73ae9e8172e511b004212e55a70689ce80e85584196f3a2069bc9f83e10941867067b50a4186d118a418237a300eb63505d72e8e813e30609cb36a0018f60f542206190ff8b89691cc1d72d8a810688cdf019e937d425061a40369d9410aa065d02a167ac560621b30b0418210da6218059528cac1364105725286ba6e32b0403776fb06594de01a656a1060ec19e337033d653bd4bc19b363d274064fcaed33790b223d36f3617f97b536336257d75ba32a042d8365d52017277216634390cba65804037260810dc9848043f726201 0x58918ab6a3a56c1061c41861dcae95b06a16e46c16f50dca8780402148401a8cb32a04494064a832a05aa02a418f4063ca152e4ec10a7da8e93b0436a1520100fccfd988018a6068c1a900068f4ce1eec192d1c014c8441064b8f4f2574229263dbafd9b042a5486010a95318076578cac13af062e80065ec1b63005210504c2d0e90e4fe01aeb7b47b206498a064a09a13b15b81a262b100ed95304822223c26600edba5076ebfa6c15ad2e300fe95504df0bc7f9484241671067df1f699281279da6e52b0418e927a67f3e03bd001a6a262001b390c0195094143042f3ee6f00750670c03f907c001b36b952109041ad7ac19fb2b94ff73b2ea66b3b107532f0699c02ea594100ba9670402ea55c122d00a96420592a58a814f6ba52109052ec18fb5818b52a11db0710fdc87805b2818307bc00b950305ac402e54c41621950b0462c18b986cb32a057a80eba953906ea794ec1649532a0418b400bd01aae7290658c036191014819b4062d0dfd9294ca81ba9530904e9c3618860186ca52a061b2d4a81fdca53905486cc2c10dca988041824a95cb3b0407200cb93280402e54dc16a6eba950906a56d42c1d8eba6a0577f7064cc3721920186cb53a040566985210904e9daa41a7106bc402ea54c153453e7ec776364521b90b06a1ae56c100b54250402a19081116895e0025509414e3) (cond (Nat.blt j 16) 0x106a8449d39ea6150a41654ba3b07ae8842411640dc854806172e8a8140361486010feb9880763ad9681eb6fa3b040533479061c402ea604100cba840432e1960106cf803726101dceb98a07723a9ac1dc9ea6b07ae7e8ec1068a41a23b86ea3b06e5ba8ec112a0db9658043f71d6014b175cba4a041ab4011adb9c58e6168cac10dc8728041aaf0c8521807b7215241001a2e06ac81f0e1244b6069992d51d0182e7fe7f4076067a8f7767f04ea06d8d8803ed0626065a019a8341aa40bc14193e101c21928cac10cba86804006abd2cd2c91c41cddcd7f41e4b0f8281aa10b900ba53504193a06da86b95f08e9bf9fb003721c01066942982a418294e506dac019484814340f842c6260b10e40fa0d86418042dc3919254868186ca32a06a56ccac106398192e0badcaeb3b042e00068881aa60700053213052a52a01b611a54670697695732316f56f90f77e700cba7005f8803729c01065e5ffd2ed7dc032e98815f0068d81aa0578664636ba95429057ed7cd08553018335f1eb9542906552ccac1b954309076bae6281dcaeb9b0418ba064898897954cb3b06a132cec15ba218430a07727acec1139a8c932a0406380aa85b932a049c552e4ca81a8b932a0402148481068d18a832a08601575edca84907fa550a410fdca68051f00063fc18fd00b943506952e4ec12c03a54d416345fc (cond (Nat.blt j 17) 0x54880627060f558d1941f01f82e1486010638018b806c8992e8ca8100cb98205fe01b7e06ca81b28062e0ace172dd28185cb64a053f1d2e8ca815774fa070bcfb432e5d60153497ba32a046f4325c86017fa001d92ec1835067bc18af06be4183306ddd7f41a6b0689419f11f40fa1dcdcacd4c16bc182100eda63053c06d08b9b89e8819f606bc81b2006be8ff8aad3c71765d2812a44390db9858076ffaa6817f9ea6fe3b0518019a443e001b2106ce53fc3d01c12d47b819eb067cc19ff0699418a906ac4f1418e306df4d066d4182f067a43ac1f41963066b419ab4fd2ac5ad5a9571067c4ab5da53ec45bd2b100db8700419f826c06b9818f0c5d874a041af377b4f727a271062f480019f0067f12c818a606ab85189c07e8706bc818bc77a279001a7906bf41a6106c4b106de49066c4182b0679418a506ab41aef5f368182d0e707916f29b5eb1664a01313e300a6423053996a019ec1819fa067b87a56c8aa3b6e90a4176372b0669c19a52ac4f55b7965ba4b06592e8ec126b1f50c75328041aec062d9dd09cc0069cc1af700cba64041a320654aa061f81ae81684795ec4d43bc068e81b7200a96370419a906094032ea5011284281a55e25e006a9002990c413260bd74028c84c1065f8197c065e802e90d4127c2a253f065067a4d12a743721d60186cba3a05cdc1879068e41aeb 0x41b75edb5309076d7acec1db5fe3b04cb83fb21e010feca78041a2606889fc003b298c1a64b32b0459c32990601c8ea64a042e548601416530a07f6e54e410c84108049fe12548681015e81be6ba6543905591bc5594006ae04f838d4a018fc062881b24068f02881e01b8183e065e81820063066d819fe57018bfdcf1881bd81a6406ca9799906db840682802dd09c197cb32a05d278001d41ac19777fd13b0e0060067edce5495606db418fb66706ad41bed07d06894187d5a31a5067e4bf10c90e179d6fd5848bc2e460a287cb32a0598818f806c801f803a90d4106d8f717a92c14a20bb00dc85005edc1a6f1e75e1060bda002b46ec2c0006dac4d42e81bc195a07a06abc19f52f65b9733065c5fdd3fd006d9c18f553b2290b3575fea210904371d460106d8c18f106ced932cca815b4063e0187457a06be16740321d50107f00b642506d93a8ac163785dc64a05886e82c106bdc6ea2b0617259281dc9eb6b04032588c10dc975805d6588681001b3c581b7a1260ab0602c19e606a80b9d6a01a782f5121063a81d94c60100a65310403a94d4163b4725a772106784193f7e562f4ed061955ad1b419210608c1bb57b5531654ba2b041ad2807dc6c002dd49c11f5721ba0b0549a1f6d9681068b4361c860177c07a07506d06a06f85cb32a041b41ac006389ff139827ae1be47a6ae1e1))))) (cond (Nat.blt j 27) (cond (Nat.blt j 22) (cond (Nat.blt j 20) (cond (Nat.blt j 19) 0x16662fa141bf006fb8197e85da64a0578d7882da5f28ca81075068c01a78a64cb3b045ada940073a4186c07b2a0001bef16b07c06cb402e98d41069e81817c56883aea6201072ac1c79065bc1beb06e845881a01a419d8ec19a773973737916116b06184183d06b941ae33802cc84c1068a81a72061ea1532cec100eb5350419f2d86eb5b07723ad6c16e47381f4feb21090402e54d41741a7816a0dd82ea550e411f77a71f606edc4fc182b13d1fe001c70081bb6060a87f44f04f8f17f4407a5771954a32b045a3617acac173372117016616a2a217c16b001be062e06d13c071f84d5b70197a72a13e06ad98e17e0032e148145b9c1afd065de952ccac1081841bb07a077c16053e72e172065c0e001bbd62b06a139071ec4c9864197772713b06acdca44c41ab506bec19753c1bab403a990601d8ea64a04f06ddcc0dc871804186013373472c53aa84b32b0437ff648521a041a680a67a20019390718c7c05384ec4f036a192010dca84806a1b2d6c1001c3f0607231f20659402a18881a6b932a046d01a6177b01d00eba63043fa9920100feba4041b7b6255e5064bc3bbb7214e41dc8e95b043b7fae54e411f11610c8621805be54c41a39064ee1ae4ca81001ba75048c1c650fc0ea6218069ad4ca810648c1a750649c1c3a06ef41a77069bc1a651783723b76bd6b3063dc18eb 0x418350719418b57439839c1cb516e143bc18e32fe00a95330588ddfbfa54c24100fea95040072c43f00254c94106ca01b26a6b953a041839065fc9b41927821950b04a83ae7d4ec11ef1ac32c2a422826e147c08983729920187a962a069b2cca8126a2f30019210ca96280432a4ca01267ea9f53b049c363aa5a810019a400cb87005eb41a6f067ec18f187b532a043c41afa060b0006eec19ab0a972180403a9d9410ea7218043a42b803ae9d810eb7218041b784756303e612733d066c9ed1fe1ec9e999f01b28070b0196c069a01a26067d003b6984172b063a48e6592d4ac1a64b52b0402e54cc1063c21f69928107084b17806decf7290da964807b72a56416e710c06bb41aeb236a794ec1ca6f53b0454ec42e0002a5d0812a80dca748045a7c932a041ae7dc9e53b0406e50d52a40ba97b532a05fd81ae401d254ca81061d81ae2a96b53b0725b94ec17f26fa00eca95069f2cca8196cb32a043b29d20174a962a0400075211041d2d0075415041d2a0ab06cf1106aa819b600eba61041bd8841c6d064b4182d2ab1f2ba65419043b2ea6013a76a3b652109057a1dd803b2d8c106b8c9d09bc697cb65a041be40dc9748053bc00a306cd0906a881a0807198197e064981924060981be806e98da81abe2fb008721604e84388be01c31070bc3c19a58dda841af732106b9773aea681) (cond (Nat.blt j 21) 0x17a506b9c1a73063a4e82572dd281072801cb4063e01938064d836ea120162327d06386a16d8ec1753b60b04de8ebc0165065f832ea62016bb068fc1ca96bc067941b7f0cba978044a01bf47221b10e30e977e7621f60dc9858041b6106e94881c9c37214a0112e988424100a642504186e67d071f81cac5aa064b838c2f0d882e42ec06b5068e41ca36b606aacea4019484c10bb004f02cc1ced41cb41b7f72106f8c1d6006d9448580098531040214c9810970ae0b81fa004e41bea0600b0073a8d72a06df1bf8ec81d637246e45a72a7068e81caa10032e158106ae41a770b6064ee952d4ac15c1b005a4068dc1c3d009543504186a070e018a2066e04d41be67019ba6f60fa7f44341fc063c018f806e801b6006d929b2d4e810a1a64b53b043e5d0fa1418c322b0ca9538041845064fc0feb9509059064f4adc024180aec1bec2bc001ca312e06efd50a5072fc03b6d8c16fe06dc1bc81bb4074c402614d816ed0b206cad7e40254c10127efea9509053dc014c404106aa84577066b2ea548241068a5f9f73aa6281071e10987b82e418e2063a81b72060f01b36071b01d018bc60acc1be42b401b95d844983ac1cb700edba30436ea62010a4a985109041dc6d8372146010a001b8931e806db018bc067d81d29076804841bb20a70e606a881a60068b9de002e94c4106d2b62b5 0x1072ec02d90c4106bb81ce4073f01a7a56e3c1a3e6a8061e83b4182006cf01afa06ba019be631b50b04cb43d83e03884e5306a941bfb069c4d0f01fa0da7218044881cf887ca64a061f2d928187cb94a061ea59281edca6590592d4ca8100b942704a33606efe486d42c1063c036a48601a9cb32a040076a57f01a6d00976530419e2721950b0480da9728042a58c601eda96590400a87218059d81e20066f0029d0541963b50b0402a1d1810658c1cb90068c19bc0607c1a7e073a01ca61836e1073c019720803070068419ba79012706e80192442106aa9ef0884032614816277c19fb1203723a9066d4e47f0fdc8580419ea005f85d2993acec106dd8017c2cff01aa57b73a312206dec19b565bcc1a7707385bd01de1067f41bb7681ceb14186b3655f0072ed79c3e446f5a63b30b04da41b22975cb3b0406f0179073a2e9950a410619c1a73072f5bc1ae419ad6bb37936c001c7c177183f41b76066c146ee069c81cbc6ef066f03dd0b8da45d5ae003f6069fdec419af1f600c984204ded7b83f7212010f4067bcdf773fae681005c819ab3dba41a6d072ddba81db7074dc19f306eb419e3071d401950dc107588f0cba95804ed419ad074841dad00a64350402994d4100a86330418f2063e018fa061f0183c071e81cac5e15b8063f80325d101662066c419ad0dc95280437260a01)) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x10fe85480403a1498100e87350403a58cc1077bf613a0ac10e87548040361d00106cfc1caf0d75318075fa59681001e240c5a43c4509e85e881b2a001e23075fc196b06800986350459c3bc32a14e0100865360402a19441073072ec196d009863305ce81b26172074b2552d4ec1064e41d690749c197156b65cc0594198186b37e0053203043f02079e81da83433b02b73af00ef419b550f808008841c2c4c3c43faea201006ab63ae5a811c3b832d4ca01070a0007a66a07891be0ea4dec1c2b15c8019bf0cde8bd018e100abcef0f00eb95506e5794ec1072e003ad4cc106594d53f001ce64f6066c81d59941aec638062e81ae8070e81af8075a01ae65aa077d81da81f706de01b3606c9019fa36a00b952306552d4ac1133162068883f4192a066e02e8df01d3a070881c20132066ab65b94ec1064cd5ad40cb962804183606090da01c3c3c6c6a32e5a812c03b728c1781ca6ea6f53b06e9b94ec100feca50478443afedc865906a1ad4ec1072ac033d377dcfebaa0723ae5a810b9000372a1010f12f51a10f387a621a0407706e006490af1bd83b81ca852c6abb86e53b0772ba62c13390fdca7804db8e90006482e5b94ec10fc2740ca964804df4adc19722c1cfc2eda7d964a04bb81c273f22b5001d32076e01cac072a9b62b075d818a006ac0f8c1d002dd94c1069941c6b 0x10cb86280437218a010b93300bd0aa062fcfc42ec5b50f80075a01df0074e81b2c079c0d881ce6777768071a81ee9064f9306dc1bd03801b24074a89ec02e98dc1071e41b7b0768403950d4106da01824066e139028c193600dca72042dc1ce1136a3952c136e076b3ae550e4107e066addc01d790728419e31667714220b3438001dea06d981cb8260068fb65394ec1075fdd841d330718c1ee24bf06dd41d7b064969532cec17a806cc81cfe079dc1c7c0da832804192d4af00dca8604032a144146e3fc0c372a1a0137d332066801db402a32d4e81a85cb3b041c7ba6e532a050947a41db03b606680025509c101f06dd81c81c0d84c77e079e81b3e064a0192e2fd427101dee06521080419fbba95219040081aeb701bc1b4cf89064addec1b67076dcce4197b076ac1b73064941b3b2fa325077dc3063a41cb13ee146071d41c654203f233106b001aea6c1b81b0cf48064a9de81b66076d8ce0197a076a81b72064901b3a2f9324063f81df6db5e53b0418e7072bc18b70739418b100ed53304fac02ea4dc1064d772b94ec185ca93a041c2b06ffdd354ca81067e01de43eb070f8ca81900078dd6681e647b46ac7b5078b41bb306ffc2f01b3d076d41de70778c1de16002194d01a983109041a2b7a706dfc0214c4c100853230403a14cc100e85310403994c410087540040394c901) (cond (Nat.blt j 25) 0x4484e075e40076b81d7c141da207af81883cc19a22bf06dc19c99079c8e990c4df81d2a069e81cb01200e90ed0ee0e14344e90feca880434623ececa95090419aa004a43cc1d710ee001f3607ae9e0ef06eb01cfe06db1fc023a237a074981a760be2660e8203914a08a03f513b3001eb50769c1e2f2ba17b07cd45f01baf7337a70ff06d8c1d6912e7ef063fc19791ec0fe1c02e58dc1070e81be62211c1ef852624b075c8c132135226077e01ba406bb83ec8b01cfa3b11ff06dc0880484007acc1e2d076941eb1490f03f41b610759cae1f072dc3728ca0117807cc85e41f3407ca01caa07ad9a0eb00cb860041bab72f065e5e8c1ba7073e44a819f507af02c8f7e00e3a96cb3b041cba4cdb96210905484a065cc7983e01c351fcedc96590618ed42c1931b50b04032a4c4187c931a061f25928106b8c49c1ded06de402a1ccc16bb073bb69f94ec11f20f41f300196e07af0dccfd81c7e07c980219094106dfc1ea9468369068f43d81c7b0779cee02d03b49a81cf32683a1001e3a321b2e4e815ff000002f050ac1ea60bb06df1c8019e6063b018ba062e0d981cf2073c01c78d84e53b04df42c01db50da8628050caa1b2cec1072ccec9df81971429001e7cc86e53b041f803b2e4010e20a9063982be1b254e812733f5fec9509040065841b6d060a41b73079a41d3d074dd6101c71 (cond (Nat.blt j 26) 0x41c7106bdc1bfb2f606f9418a1066f419b706fdc1dfd0dca628047fcae0bad28c1e3a3fc001de307bcc182906cad29019e17e74a62f406f8da9c5844c81da90ca8548058e819fc1fa4ac078e01d244ad001eed077841f332f206fcc1df907a067a41ba36a516607bc41827066d41d4499244b076bc800edca5044f81da66ad10ee118cec03ec1d3c581aac27c243cffae596410f9077c4fa2592d4ec123c131001b2d2ee0608c1bad067c419ad22000ca870041df006fe8cb419ba1bb22c22e078b019340ca9748041aad239001ee607cb0b28bac1bec077c81cc19e213f068a82067b81930066a87f41e30077b81c6c070a81bf816532b1b906bb889c1bb6063c84bc1d2c1f7641ba24e9784cda9c1e2a23b069f08c4007cac30769c1dad28907ba41b43f8ba81beb077c41c81b7b3b13a90f4074d4aa89d761b952c13f70f2077a81a701b71b61f3001db707ca481c1ee706b0fc00c86550419aa7fc06e981d7207bac1cf0064d02941b7806ef19e81841a2607f06046b073b053ae2a10f1074c81ae2066911d1f8cee03c01cf6466074c03bb69bad6c106aacef53911ac03654c410740668019b2065f0036a4cc13f27e60772a2001f240076212041a21066847d01c6307bbc4f0c881ae57a806eb418e91ee1760748d3819f8006690207928007aecb806841f3b1a2134075f46081925124 0x52b13880c86e32b06e1b8cac14bf4f5001c2707ce81d25060d82bbae54c241428001bff062ec19f7061941b6707b841be307cbc1f38072ac1c3506ed419f94e031b067f41d790608d3881df30c707eac1d23060d02d032a18a010ab50816d075805b95062c10e89001bb307cb4186306d952f819fb060853801c2f079fc1bfd062e419f5071ae152e4ac1070c8cb41f682f0234201d3016b690ddb67400a864604197da85b92b053892001df906ebc1f29060fc1b614ba067ddff52f01ded07aec1bbd067cd5075cc6070bc1ca506fe418b5067c41c2b079edaf41f320ca62180549c5d92168062a90b81a3e079b81e2c0e1ae54e81069d41823010c4b074a80079ec183b06cf41bab067bc032e9c81164062981f244b5067c9fe12dc1eb606ee10075b81ca006c981c2a3257f206fd018b0067b01f2d22c074d8f301e6a241d28074990bc1a626e7ba6e93b04197b0feba780449fad7e4ec1531b90b04222d4ff001cf3060901f05da8eb5b042a14c601001d2e06ad9fe0aecba5f8c1821853b90b047fc2a14ca01426001de9060bc1b3106dfd2a819e77ed07aac1bad0678c50758dfc01bf1077c41bff2fa06fa418a50678419bb06fec1e21079adab41f2d00a7641041a2e07dd129cff908369ba56c12bb4f600182c06cb81b7c4a706791fa81ea806ea819e000dba70041d3f06fb41ded)))) (cond (Nat.blt j 31) (cond (Nat.blt j 29) (cond (Nat.blt j 28) 0x1141dbe4bf6b90689019fa066b9be3657acec136a77d0669c1d71075b41a654765b8cac10da8748058dc1b2d07abc007ae0c8c18aa134075d01f742b3072902901c26072881a3433543c07780f101d6eb95eb3b0403ad4dc14604272fe4ff4f243e001c232b0071fc1a31439076f41eb50728418a7401f71141865a86b32b07aea196414ef08cecce869069d38804671721b120007ebc1e3d7211bb36e07ac4d90d945f81bff2ac071ec1a2d435076e42b4371c860100c87220418a14ba075f41c39068e61e94ca81eca9539053890dbb7294e411ab52a16a433964b32b053d0cc92e45ad3a139c006898187c0e13674eb4750f7068d0c853b06881cf8073b8cf50cc9c41b60a6cb52a053a4036507ce01f3600ba9640418ba00cba95041c38068981a240ecb98805dd8a8002e94dc1075802403009f81f31062d81c35076a4183d06089a9dafc9075cc3a41c6d067f4007ac81f30061981eb0062d41a302ed075921524cac1079941c3307cd41bf500da870041da808fa50d019762fb076881af607a881a724f24324a82e5073b81d362ea2ee001f7d07ccc1ec6d818222ea075849e81f2d0618c1e63062c81c2b070c439c03ae4cc100eb93504c92e57b4ec1069b81d32563074c01e7e06bc818346a0060801d786b8cadb98a0403b72901071909a419f432a1760c1d2c6e8069c373fa6281 0x58bdadc196d637001fa806d801b3c008621205bd002334fb3b533b6f0076d1bac1b3862a62b62c6b400b98560419695f3001ea03b31f8072d01ca407c901df609ce13a41df8068f02901e6206f069d84e8bc41db264007a841ca3077d4ec9d941c3d07ec418e7501df74f86f2068f41c65062f41d6d0c1a7d069ec1a67562426062a003f6e541069f81dfc061f4187b062901b680769958c1eea061dd9c4187a001ff1072841df3481df5068ef657b4ec1076998076a03b81dec071d1ab81de2071a01a304f56ef07bc81ca4072f8bb5cb81ace8419be078076901a07077e01df0a87d32b06a1b4cac10ca871805c85d218868106e88329d0601507b4007e901c7e072e1ef41941eec07ec41c7a077b0b077b81a34062a9ee12076881de6071b818be071a07f502213036a5c6010da9748041b7e749621a04321c420176e0c8741805c6508281874b32b06a52ccac107aeb1f6a5281001e6c07f801ee20be062d01c3e2b507ea41c741e407df8dfc1c30070a01c01e2e6c1a620ae1262bd075f81cac068f01a3e33f470077a018b0199101d78a96b32b040261884106dd0da0cdc6c40070b4ae81ca9068ed18c1de7071c41f7b24a4694303275284fb467001c7c07bb01f7a72043e077801ee0072a01ab033b32d46f069a01a604a9473002a58860107de018aa071a81dbc327075f8adc1ebc) (cond (Nat.blt j 30) 0x1101dbd0a18c021d09413eb2ac4c1ff3063bc1ce00bc06ab83e81864077e024aa63947f07bf02ec18e5001fe53ea2ab482ec206ffc8f828652ac068bc1aa922e075ac4e09981ea3001fe43e92aa441ff1063b418fe072a08f428642ab0a198283a2ff141f7a0ba0f8077d842634296e806ad81a6c22d5673b913733307a882068b9ad80067ec3e836e5d20113a33307c98008f98a9ce0b70f5077cc1aa907fb818ea07f9418fb06ea4be02d95902887c01ab306aace993d12f803e52a6341cb6078a01fed063a41cba063e828620a0d81e2a078881df852b725069c01a66072a81c7e06398ed5b90329c860106dfc1ba7331077c47c42067cc2b44c43d8bbda95ce41ebd06cbc007ac8f8ca90b072d01e2606df81feb0639c1a6e063901ba6077c07c018f806990ecccc01c76776071b81fe20a0f81db613a73a185fdb9509041aad06aad0d818b8078b4206da55d018b5001ea474a862a0418bc07be5a80007ab8efca807772071a8283a06fb14d0562c062d5a80cc81ef8001ead7353be27f181caf078841fe6063881a69062fddc41c690a0e58f8b976db94ec16fe06fa94c992e4ca81a7b932a071f6d9281062c01ef332d00ee4192f0609c1b3a237077c17e53fc1c3262f6316306b8065b9bdc1b3e6f46386ef001ff93b80f718192e060988d81def4fe070c4233e6f3076ddbb81b3b62e 0x55c1dac1a390f313c77f6eb06dd41efb001cfa079b10a4434a8c1be407206fb01e36236078e01d2a07cc0bd41b3e07cb01cfe070d821385b0079b81e3c56f7a0068e03c84eddf9ba81b7407be804280cc064f41ce733e0a0c8cc01c350712a206fac1e35069d41ded281cb3063ec1d2907cbcbd01b3d07cac1b750a09c3e41b6d079b41e3b56e3eb52977e073841cbb12052b47c065ca6d53b05eec1e7206d07ba818fd0648c1bb86e707d8002e706e0a0948072c5e0a1f41df7070edc6c1e394427b477b7b37ba06bbc1ee9076a41c3101094b981b4193a40032ea441641faf078dc1cbd3f8701c391c1cb107afc0258c0c1eca9309041fbd064d81e3f0739c1a6f0a0cd3a940a1e41e6755607ccc4072b41ced073bc1aef0798d8e7b6a54241064bc1c2e001eed265001eee7b2001ff927200283e13c001f6f005321504007dbc028c80c1001f6d005320504007b94fd8adde2c1e33072ec1a630a09d2f8838286d078ec9281f2707e841e29072bcfab71c842410fec728054e81ffc063e01a753e47a7edba659041de4073a01928061b01bb23601019e0caeb98a044fdd9a12a58a81072f8aa803f02b1605078b41cb5068f428214b8ed521090470a1981e34c74d52b040321d18107bf81cbe078c01ff5063c41a78063b81ce20619818e7077e81bac06ac14cc1caa22e6e3067f0989cb80)) (cond (Nat.blt j 33) (cond (Nat.blt j 32) 0x1007520007b6e88641652a10b059b9ce13ad2afb6e84241068c41a33068d71f6d96814e1201eec768972ba1b0403661081db9ea6b05e841c29dbfea6a0419b6077f0044a3882c1ebf101bbd5ae066fd6c028ad073a41ea30a0ac19b6066e1cd019bd0629c1cb506cde61298ac107ef9b8818bb0638018a707aa81cb00639c19a7c4d972a0418e100a201ce606fa81bf272d00da942041cbb07b8402428ab0090a2b00281c300090a2b00241fba00807eec01c1fbc00607ef40141fbe00407efc00c1fe000207f84043708045a07f1019ac062901f81ffb072dcad02871079c55f0cf41ca777100dba9404036ea1810a0010cce07c5c8073f81e74181c60081e70579073e1cc81bf67e8701e601cdd40432341ec1d3307ce4bf81b6707cd41f775561232f71612b5078fd6b01bf50cb964805cc01af0275074f85fe5ad4ca810c962180400658c306bed6f81cf9079bd0b8907748c9018325b8381db10798c213d076bc1e3b06bb41bf172d001962079c81e6a06ab81a62073c8ff5cb0de81be8010b07075074b41f332f806d841f2f06de4e072dc282b065850063fca981bef078e440c3f41daf079c55c81af706bd56f16f81cbf4a006489d2a54e8107bb81e7607c9019276eb002073ec1e6d42a14e2a406f941cc1bed078dc8dc1e39074ac1f312f606cfc1f2d073fc1aed139079bc1e3d 0x41d26068c41d3a06980286c064a4a081d4193406c91fd81cf4071a1c8000a307a07c0a0501d25242871068c01ba92828a9068c41a25074e41a3f6a5074ec1ef57a6dba621907b7298a4106adc1b2106be41af507bec19310788419f7071de58ae86c1101a346be364edc96390613258a81001d81ebfa988641079981a7a068801f3230007b072077070074078068a01ba10d8754804b074c81eec0a2801a28067f018ff0dba65805cc41c3d33b436067bc1a81c6f079941e67072d402e8c8c100ba6230661368ec177442d079e81ef0feb6219041e390dc9658041a68d96eb3b0658b2c6c107ca213658a81001b81c019c1a41c41a81b019fd067f97bc28ec077a89c81d2807b8818f507bf81eec07b901ebe5ed06ff01d206ed063281ab07bd72833072706dd818fb775069d81aa276200db63707f6d8c64177107ff261698ac107097b6cc42410852108041921a72b31b041c7ec4da72a06529d4a81063d400687de06707aec1ee3073fc1eb90a1b419f5067a403b6e8411818fc0c721080428b3070dc1bff078c41e3306eff21f68ec152207af9da41dbc06da8031d490176339cfc19e7078b5200feba505cfc061a0616de07bbd45be7b306b841eb507af419ef5e00a2f428670678c1defc4d872a050069d81a72c4da62a041eb97640c8720804029884c187da65a061f6596810768c1df7) (cond (Nat.blt j 34) 0x41bf606fc1480722b06abbb2148641149ba8e95b040643a41a1e06506a683b03c4a0a2ec1d61073841ee92c19fd062b819eb06ee41f73072f41c7506ad41bf14f400feb95041bf206fb1aeffa5486410dba748041e7206e805a214ae46c107e9c021884c174a852a06a0ae46c162e74da82a0407c38106110610e8067881bb007da81cb42bb06f981cb807b821d2a4ec1071ac1b7d5f85f707ba654acc6c162d06ee84079c8ad005980bd54e783941daf5e507da41da707eb49266201bb76bc071a41cb5072c41ee700b9323041eba07490ca1d214ca815a807ba41ea9feb52190614b2c6c1d85eb3b041b6c74d852a041f7900b48e4470b90be5c02e5954106a841da732a5aa0a38489fae548641eb9621905d3258a8107299acc19a96b5076e801c1f3500e0b35b9010381daf00f06cf00381da300d076f00301dbd00b076f80281dbf0090ea0080ea0070ea0060a39401428ed0040a3d400c19f800223c002a02842a829c1a37068e028b0075801e24068b1b0a1c81a666ac0a2b81cfc065dc37af06ec1ea8da81aa206aa81e01b2a73b67f67e6a157507281a8ffae58e41002a02942841fc1a350a2b81a36068a81d3e641a646aa0a1c01d6007be989c5068e4029949416bd7a736706af43941a7d07506c9c1aff07c841e697380789d3e81c7d221f2d9681343e1d5201241a73002842815 (cond (Nat.blt j 35) 0x42e4d6bbdb9fe5b076ffa62810718836e1d201002bc4dd40ae542b090b30b513b6e20788bb6e596410a11a2067b48f41d33063a53841e611a442d00734321d020100c3c287f6d4864100a0a100edb51040284d04b01f01a2e00907c07bed952190401c1e5aa40202a41dfc0080a80788402029c1e2c0080a606f9c01c2941bea0060a406fbc01c28c20628c019aa00141f7400407df400c1fa400207ed400700760ff12407b12307d0741210770730a3c028ee075d100778819b6341ba2073f01bfc078811c01b7e07ab01e7c079a85ac9963b51b04747a4a916c0a2cc1a363f5161078a418b100eca850457655e70feca4804dee93258a81fe5310904a981ba373f003e43f41d41c01dc1a83f81b81983ec746a06fd81e76874b52b0428e7075b41b77164241dbb066bc1cf50798d28c1b7b07a9658ad46c11653ee078887811cc1a2f0a3a003b2d4c107500feb55058a81ef607eb8d8293658a81001941b01a01843e01a83e41c44076d81abc07789414d957941ff0744841b746ec0739019e76ee077e1bc5bcd3efae7f96c1feba65905aa5bc01ef2077f0b9c19fb475001881b01b83b5e0f506ae41bf5075941bf906fdc1bf16be067901a24079e41e3306fec1c79149068848b0b6e711307bd4006b0ec06106d743d01d640a2f828e006f99bad9fc1ce4073801eec381a20062c4d119737 0x10020c29869819400cf101abe0041a3076d0010806da401028a200406407d7c0101d8192d00407c0f7065c000c3c81eca9000c1b81aa600206d064b800f80770f70f6185ec1ec1e85e8506a485f81ea307a941ca507fe41e3f064c9fbc1be14c1d67075dc197452516306fb698ad46c1eda9519053e3fad4424106b8c1de6003341f770020634c00620f20f117806e0720ee0e307517507106017c0f000b532004dc4db32a041e7b079f41c7d07fc41e377e72e1294ca8106aa7b694c641dca95390419b2065310804b87136a4a81129749210a06a4acc6c1002681d800e70e516d0e6103079d01c743a8078b9bfdef81aa100a9842040641942f1e0642c3945a01a018fa069c49b818f5064901b2e075a01e6612f002ed40660632859859c19c3918758c04401bb3301f67141d77189079ac3063e41a70cafeb8a0418f3008164065165482e43883801845a01918b802d4c941341bb0241f64edb9519041d73c4d862a044079983fae1201079ac1c6b37f00ba8420418f7074b01ba63af014402dd7c01a3207f9c1e2b069e0283d002e42ed01623c2c01c6472b071a1d2a54a81068dc1a7006c9c04170ad))))))

theorem ok : empty (outer blk 36 700 37 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_case1Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 36 700 37 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v566 : CC8.value h 566 = h 2 3 6 := CC8.value_turn h 2 3 6
    have v871 : CC8.value h 871 = h 3 6 7 := CC8.value_turn h 3 6 7
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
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
        exists_eq_left, v566]
      cases h 2 3 6 <;> cases h 13 14 15 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3567]
      cases h 2 3 6 <;> cases h 13 14 15 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292]
      cases h 1 2 4 <;> cases h 3 6 7 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v871]
      cases h 1 2 4 <;> cases h 3 6 7 <;> decide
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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,false),(3038,false)],[(3021,false)],[(564,true)],[(566,true)],[(3567,true)],[(292,false),(871,false)],[(292,true)]]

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
  (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x4013d0a8421804013b0d742180401390c742180401370b742180401350a742180401330c642180401310b6421804012f0a6421804012d076421804012b065421804050358c86010120c63218040402d8c860100e0a632180400fe0c432180400fc0a432180400fa08432180400f807432180400f6064321804000000bf04318c8201003c4310c8201003bc190c8201003b0190c4201003b831084201003b02d084201003a829084201003a021084201003981d0842010039019084201002fc10c8420100000033c100fedc404006400fdcb104006200edcb504006000edcb3040780372e9c101c00dcb95040680372e0c101800dcb7504007300c876304007100c876104006f00a876504006d00a876104006b680261d941001a5800987630400670087655040065008765304006300876470400610087645040000009f040372cd4100700e98310401402e60c4100d00b87310402c50098735040087008000001f040261ccc1001ac029d8cc1001a4025d8c410019cc008763504006528021d8cc10018c01d90d810018401d90d0101f0076431040000000f04021d89c101800c43240405802d0c90101400a4324040480210c9010100064324040340190c50100f00842120403401d0850100b0064214040240190848100700642100401400002bc1004321604000000ef04000037c1 (cond (Nat.blt j 2) 0x1005000004f0400c00000fc1009a88bc7faa61d8e41007c3b72d4e41007bb72e54e41008a47e261d94e410089c7da61d90e41007a3b72e4a410079b72ea4a41008847c261d94a41007fc7ba61d90a41007b261d50a41006fbb72cca41006f372e4ca41006eb72e0ca41006e372d4ca410078a61d4ca41006d3b72e4641006cb72ea4641007b46f261d94641007ac6ea61d90641008907a46e261d8c6410079c6da61d88641006d261d486410069b72cc8641006d86c261cc86410068bb72e42410068372ea4241006ec6aa61d94241006e46a261d90241005ebb72cc241007c06d469261d8c2410068a61d4c241005d3b72c8241005cb72e48241005f261d48241006805ea61cc8241005b3b72c4241004f661904241005e85d261cc42410059b72c84241005c261c84241004d661884241005f61d8842410059a60c84241003dc3fb72a01003d43fb6ea01003cc3fb72201003c43fb6e201003bc3fb6a201003b43fb66201003ac3fb71e01003a43fb6de010039c3fb69e01003943fb61e010038c3fb71a01003843fb6da01002fc3fb69a01002f43fb5da01002ec3fb71201002e43fb6d201002dc3fb69201002d43fb5d201002cc3fb59201002c43fb55201001e032d8ca01001d83298ca01005983190ca010058c2dd0c601005841950c6010058c32d086010058432908601004fc36108601 0x10048152e4ca81003fa152a4ac100caa1d254ac100ce4ca21da4cac100484c9a1d64cac100c921d24cac100ba61924cac1003c83be1524cac100cbdda14ca8100d98cb5da10ca81003dea4acc6c100ca4be21da4c6c100bda1d24c6c100aee1924c6c100bca1ca4c6c100ade18a4c6c100bfcbba1da486c100bb21d2486c100ac6192486c1002de152486c1002d614e486c100b921e58868100b8a1e54868100bc4b821da482c100a96192482c100a8e192442c100a8618a442c100ad20ca442c1002a50994c2810029d0594c281002948594c281008a1058c8281002aca8bb72ea64100a8372e99641009fbb72e4e4100297b6ea4e410028c9eb72ea4e4100ab3b7218e4100aabb6e18e4100aa09d372e18e4100a9bb6a18e4100a9372a18e4100a8baea18e4100a836ea18e4100b8bb71d8e4100b83b6dd8e4100af899b72dd8e4100af36e9d8e4100ae88dd5ed976390402b8235069ba976390402b627bed876390402b4279dc876390402b2277eb876390402b0275db876390402ae273da876390402ac271ba876390402aa26f23ef9876390402a826d23ce987639040083f402a526a239d9876390402a3268237c9876390402a1266235b98763904014e06800e1f900986550403c4e40385c803d700e780341c403028802c7cc025d95410091f100976530401c7c40187c801400001fc1)) (cond (Nat.blt j 4) 0x4026176ca85a04023aa86b95b04023da76b95b04023b46b876b95b040239a76b85b04023776ba85a040235465876a95b040426cbd874a040424cbd854a0401fc422cbd754a0401fac6d754a0401f8b6d754a040439428876954b0403fadcbfe3b0400e3e95fe3b0400e1d95fe3b0403af46c76fed3a0400bd1e5d95ed3b040424d86eb3b04046642b876eb3b0400b7a95eb3b0401e7854eb3b0403e8dcbe93b0403fab86e93b04043cb76e93b04043a3ff876e93b0400ab95eb93a0400a995ea93a040434c76db3b0404323f7876db3b0403b8cbad93b0403b6cb7d93b0403e8a86d93b04042ac76d93b040428a76d93b0404263eb876d93b04042476da83a040422a76cb3b040073a95cb3b0401a3954cb3b0401a1854cb3b0403fa76cb93a0403f876cb83a0403f676ca83a0403f476cb53a0403f276ca53a0403f076c853a0403aaa86b93b0403eca76b93b0403ea3af876b93b04016d854b93b0403e6a76b83b0403a0a86b53b0403e23a7876b53b0404c5c6a56d4ec100ef9daea0e8100de21ae94e8100ee9dae94e8100ee1dae14e8100ed8dee1daa4ec1004e6152a4ec100ec8dde1da94ec100ec1daa14e8100eb8dccd8a1da54ec10049f65b8cac100ccb2e74cac1004ba952e4ac1004b2152e4ac1004d6a5accac1004cea56ccac1004c6a52ccac100492552ccac10048a152ccac1 (cond (Nat.blt j 5) 0x4e885a12b0400b654404394033f22c3603340ee1b2ed9542907b654c241ed953190458c194c42010b764180402dd9101ed9310904acc2dd04201270013cf2ffb6a81014db72ffa6c100cf76ebfa6c100cef2ebfa6c100ce72ebf66c100cdd4bb2eb6a6c100bef72be62c100be7aebe62c10138f2ffb628100bdf73fa628100bd76ffa628100bcf2ffa628100bc76bfa628100bbf2bfa628100bc32ff6628100bcbb3ee628100ba53e372fa62c100b9f72ba62c100b976eba62c100bab73ae628100ba36bae628100b9b2bae628100b813b32eb662c100b8b2b6e62810128f2ffb5e81012872bfb5e810139372fa5ec100a8f73aa5e81009fd3832eb65ec1012fb2eb61ec1012f32f6a1e8100b8b61bad6c100b82a1bad6c1012db72fa56c100af361ba56c100aeae1ba56c100ae2a1ba56c100aef5dba56c100ae6ddba56c100adddbb2568100ad5dbae568100acf1db6d6c1012932eb656c10128b2e3656c1012832df656c1011fb2db656c100a9321b656c100a8aa1b656c100a971db656c100a8eddb656c100a869db656c1009fd2be1db656c1009f5db725681009eddb6a5681009e5db6a1681009bea5b2d6c1009c2a1b2d6c1009ce9db2d6c1009c52861db2d6c1009aaa1b256c1009b69db256c1009ad1ee1db256c1009a5db2e96810099ddb2e568100995db2a56810098ddb2e1681 0x6d3654a8146b0cb764807135d4a8100cb874044a04d05c03b82dd48201fe9520904582d35d8a814632f10a6210807b64c8641fe93219069add4a81233d75e93b042dcc82015a614c8241b4d853a07b61482410c032ea10107e0ab07f003daea3656c10cba6480592a14a8100ef4ef0f90aa12a0e992912c0936a7c5a0a13e203c819c3f2e9a01ba6d95b042994820100a6534042994ca0146952fa4b752a04956700efcec0ef4ec4a851f5284dfc3f2e1e013625d2a05803f2dda011352d3dd71ad0f94af00ba874041942e9d52012bb210f42dd4ca0116614c8641953210907a54c864106a56406b3ed4a306113b00eb14b948992dd4e81063184bc03a53b23aa37e00b7544053b42d94c2010b75308044acfcc3f2d92013c194c860100b764004e3e4a75d93b054e91e6db69d281466e93210905d2a0ca81da8e93b0403a837d26a37e372dba9539045ddf4c18051a3193ac72a910c942cd048a9e1aa4ca815310b8621804bdc037a26636e43b654ca41065320807b64c824127d6dc7da0fcba48043f2e9e013330a7621804ac8bc292e18a81524008f8d98dc83fb2da010fecb78043fb2ea0132b0b50b10a50ba874804d502e9d92013918cbf42ea192012a60c3c003654d413d340036a3e036623600b6534042d94c6010b6310806614c4241e953109042ea14e01da8e95b04033636136e))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x42dd08201da6e32b06df699281011f51e518ccec2d14dd58d5ad4d55c47fc7ed59c1f5000b7651047c07c81fc32dd82010cb76280432dd86014f14a33b93713a10655f65eddba9209044c82f54b83aadd764ec13790a753280572adb615281369b6da85a04217c13006f0e8011bccc43a48fc32ea1e010cba76806ea364ec176a832a04046843b32c1f00a552c42a52856479c0b807317a5a41606c5d94ba7d95b05279000ed75507b548424100d952604557406c2419df1b00723620600770ad0afd53e92b056f56cd929d4e81ba6d53b041f004344373240640085425054bc032e918123223436033a00d932504025484c1ca4d93b0565af5c29b617a4ec10b85328040b4d752a048bd59c042943642f4f60a656228916400cba74076e9d0e413ea0714f83f67c4b05994a12f81d02d9482010721af0cba618041b4029d848100a764004da12b8b0cb640804c22b010b90c0bc90850981ad3c8fc032dd5201604941f55a53b42a47fc5ac4fc2dd5060100b8751053fc18c1c82d83b41cccb4c9c2e869d4c4d0b75218042e148601eda8529042ea15201365fe921090403a4c941d75e92b076a3a4ac107db6d753a05d4ea0ac10ba8328041d12f003f3e95210906614842410b30ba85280403fd2bf3f43fb3e73ef1a34eb4e717f612ec1dc7b52fcef53dd6b16a968968019484201470432634 (cond (Nat.blt j 8) 0x164ba52a04ba1486a42c1853a92b059214868164b853a07b6e14a410138d3d0ed93a92f96f0185827471d78b905f54009532704c50af5800dba8407b6ea424100edba50428d7805bc5883194ca013f516f1655a9321a90b04cb83b5dae8ca811650fdb768071b6a1681dbea87a06a17a4ec1012dd4d1380ea92f9044ac8d46a006321005cbc0194840157c12f0e764b862a042d94ca01db6e95b043f6d920100ef4f8431d886017245f872a007641304031d9101012b12c8dfd2cd29c518a9c3f6e1e0143e17416817513a2b813b62013c3be3b80d0b84fc4e0a903f6e9e014371bf136166012a52e92c0df12c52905984e04e44e83f6e6201edb95390402ea54c12a766263e0bc3b71458292e54a811ba0fdba480404b44aa4ab47e4a33765ae57e57657247412e2a40ef705805b84c85bc4cc5c84d0963f6390b93b4ed952190402a1d08113b0cb8748046f4032e61011a0212e91aa9ee54a81b4d872a0429c842013bf012b1add285288db91d84e04a84ac4b0ea0590aa17c0eb8594fe9aec02190c410fd2b112527b3fded32109044b50f8a7432e9d201435dba84390402a1d0010a8621804e9ae1b4cac12832e19201b7d864a045fc5cf61b8cac12a418047747636346b13a3f313927d5e53ef12d0ff1201210f30a6530804ff86b05a0580fe192a4ca811282a10ba621804dfbf8c84241 0x7fa5486411a40b34770b400b864204043556257356969c816a58ec3802dcbcc3f1d92010af2ec78032d9181098b46c41b42e42e82ecd8452370671242750078403f2d08100fcb7604784e010bd5914f19cc2e82d59942c546f0c4d952a045c44bfb6e486416f85a10b462b527edba6390500b006733226406500ca87604053742a56857e0b00b13320ad00e9535076dba4ec1db4e93b076e3a56c10a300fdb420592e14a810670681b500fb745052a403f6dd81edb9109043f5d920100ba91304a9e14aa46c132a2604828a992e4ac132361626d00ff14a54c188829c1f8ae828828cc901fd7d9923e40f1ac17a5f458572e5a407a7a41b00ca6218076e3a4ec1a6b832a0405363f852552c5f20a307a2c5d921b55e007e07f548e81f0bf82897f8ad8280c98031d908140029d908100ca64604032a1d01ca7d95b04e66122b0e03e92dcca81edb7539076dfa4ec116ffe93209050ac04fb52a3ee5220740790752c8c01c8bd01e03f6e9a0106f5e70095323055b05cfb6e4ca416a167b677537a64b93b0692dd4e811660ca7648049fb29b656c112c0fca64804a9b2bf6de81014893c53e0f917a81bc198a881a81acbb019c1b0bc82d46ac9d818906c18d0abb6e10e41385a99e59b54bc6bc31d9060127a0df1717879bfa54ca41013f8f8059d9d94b1988dedba92904d00b76420402e19001)) (cond (Nat.blt j 10) 0x16b5c7d864a0431d04201017a92b16d09a01a0ee85f4cf99880254c9410f11e976ba52a04c907bc05b65b14a95b95e713406812526536d6b532b06095fe0e58ec5abcd9c194edc2f81b9a8dafc8c1222f3fad4c86417697fcc4d862a07136d8a81c4db53a04cedb5219076ffa56811f01831d8820100b7622054a4fcd1dc285007c0a34980ca76280593a647e33256ea3a56c1170016b96996ad1f96f04a54ca486c16b30feb988042c7ae4c864122273c7efc4db93a041b802ea48c123533d6a50053213047fb13614e81ed85219058a001d4c841eb9532904df03fae1e012f76793315e76dfbdf899b57fc6f8e3291b83e54690feb74804c981b44b7136e0e81cadb87a06192a4ac14f5eb832190429c1ba9dad4ac116106f0feba7806ea3a4ec1532a91b0436ea1a0174ba53a076eba56c1016891996915d6ea54ca413735e517507d1b32bf0feba480403b6e9c12351a41bb2ad1ba016915dd5d97b11883b59e04a402d9490122d22e00eb75405ba88b88c003b6ddc11e62e77200b6210807135d8a815e9015a55e95b10f039c38838c390d90da82fc185ca5c9dc85ee16c1ed031e21e45c29692e14e814310b80e51a00b70aa27d2b5226010e95bd59d5b83943819c02f1f6fb345f44ece6602f87255ae0c7640805bf1ebc380d842f1c83b6e10a417254f86321b60b30722f067a3c4 (cond (Nat.blt j 11) 0x1018d14b0ba0e98acdf899e09c5488f81ed071617dce0180fa86b45ac600ed92307b64842415a007e5bc210eb932090763ae5681018ed8bd49d8d0ab9ef59ccb8cf945986a0e849b13f4eedebf1b614e8106b07c13b65cc9a22620036e4cc100b9325041b42c6e54c824106a0a85b507757907500b921307617acac1feb21090406274ff3792a67b566b2bb3bd0ec00fcb74044f45fde9b1b6a0e81471b6e4e810661c25ae0705720622330643201ed018dd88d3ed8e4a89ec599c4e83a0add9edb8fa54c82410c7321804031d4d01c7fe95a048b95bc6c8e4b71e86ad3a93d3a406305fe6a062a4f66340b227d77e6f1b6a568100da923045b0ac00365954100dc96604037254c13e900dc87404ea8321886017a563b3ad12e06500da87205be836a1d2016ef00e95250761ba4ac165c84a11adc69836a192014aa1bb6a037c532a90b052ec04e826f77e6341271696ea70501896a16e4ec11b767c464137853a90b044dd5d459004e45f466e66c26b23513c772281b858c84eea0c82416004e26a05f616012e0619b19364ac100c7646059a0018c800177a27c777571003210505dc4da83a0403194d01404c1d20c8681122065290b95210906a0ee4ac1c6db95a04036e48c1014b94b00361908124037191811f71ba56c16b9012c96e89b8dd9af839c7ab617a4ac1dc4e93b043e1d2148681 0x1061ad7a09157c87019fc36a5d2015e2062a818a82262270dc864804321d0201636dceba8a05d248428106195eeb136cca81c4da92a07f6cc42415e901681ad1afaea54c641378ba9310906ea54c24132dba93219056d802ea4cc100b953104cdfb6cc8641feb3209053d13c803ad4d414e17a31f63f33eb6275e97ad060e03c400edc648043f719201dceba7a04e8cdfc69773fade814e401a81acda95abda98784cb940da754804029d94410a277b0a33e90fda87805dc08fc36ea1e017236f16bd6296213756237a377b13200fda9504780db96883060d4182d2af5aa105bc5fb13614a8126e006748532a056b5efc41e800c7622042a418ee00c642504067a67956666e2f63234244ea33c33d4a63244a05f62287e822722a2260c067967866d2f53220a15f52260d08d3a4ced294c8d1fc89d68df9c8a5eec8971f699281019dd9acbccc80784c86e4c842412f607c2652a7c6d854a05ab5e9c056067467e2e77e80a51b40951a719ac08c4067d67966767353f2e67e70a41b300da87405fd1aa8369d92012f906b06c06d0617ef0f90b37630dc7648057c02a90e88b45f018c9eeea14ca414f934036a190107100da862040372998100dc86604bedc85290438c03fae54143b0eaeba843907aea0ca410da841805060c8281179076410804052f5e32204234330dca878042ef72bae6c1)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x5f85b959afb724c241853b90b0612e4ca81062929d324ec10a85328069f6e12813018314273f9fe9530904073b72d6257386b53fc27e00b9533045ad676a0095425051a519d3d4182d0dc8748069f65528163f061ec0620691804dd0f8aec18f663a2353e12b986b932a061ad4ca816b67644fa4f04ee00dca72043f729e010609918803ae4d4100eb95304deb321090403fb2d410fec878044071c86e32b061b2cca812b75310109373fae281531b86e32b04ad005f15e96a52e20ca932804ea53d16e9ae1cd93892f838c393ae54c241feb9539059fb73faea810ff0fdc87805aa805eb6f36fe6290618418652692c88178d2a5adcf85f946c14941936061b7b69d0e4162a00da870044f1fd426ad0791405e86f03bf6782a10ca864804a910ccaa403f6e5415260019246f86ed5e5623060ec98d28ceed3fc18672a50a2060fc029d91010649c02a58d413ba6730a9621805ab89b5f802a4c86015b9074c7da86a0769bf8ec13784e32a10f12665e1c8db96a071f659281964b32b0406ee6f95bb6b16ef36b06000ba93505af13a0dcbaea54e41eda953906ea550a416d900edba4043f6ea2010feba880436a5c601313b4eb0183563f5f35002e8c8c12b1f6a5a8167d52b5bb7e77af45aac8661749621a058b8321d06010c87108061d28cac1719420a0418225bac7da94a0406a00c1873 (cond (Nat.blt j 14) 0x56ecd8c19236a30e60e501ed1a81ef9ecd407d4dd98d7e838dc4ad50c002ea55c100ba53706e8c8424100b953505ad8bec2b1da3b72a4e4100dc870055e018a60e45b40679c18fcba864390440a107f5bfdcaeb3b052f0886ca32a043c407b467607325cf032a1c6016f300ca87205ef0032ea54136473ba86b32b059f0690361886010ca964805cb82d429763ae5a810a30a20018681617b453c019b5e85eaddd5e80a88ff5a9dabc197150197d6ad2eb067cc18ef42e5c35d886015a676b854a05daa152810b44600684fe56852852c76cb84a04186f061cdbf4ce891b0679eb9542905fe002cc84c106f4ad13b5f7060dc4e94b6a172cac1dc9eb3b0402148481a8c932a0436a0860101da5dd15ed0dd3fc18676f553d5676f900cba72057a8b932a059cc19bf062c5db2d52810ca8218052f7b72a1241fe95429041810ec076e77676263a064f89bcfa99d108c1d064a447a4a6061807fc309ba9fe90c4c9c9a13e06ecae1580b9cbc0063976d07326e3e9151e47f9297f6e54e415600732e3060f9085288193c6722b73f90b7621804bc13d54f5c955dcbb4036e1c012f82e306188bcd9d06a418ac00197e00a86440418a600864340419a216a00a8642059b0192a060b037299201060b51bcbb1bc422b04807646302653ae060a91ba9b2e16816bf009530304a536a6cb95a04aec1927 0x146652e0be0018770608dbb5fd41829068d8182a5cce4d941a75069ccd9818e377d063851d06b10e52841a6b008642504de10ac18ac6b0674068ece80021951c14700c7532804edc18f6d84e93b055fc19393b25a9063c520ba86280436a18a01529314958d771fa56c15660cb854804dcc32e18a010dc7628059f58cd9dc9c41877feb530904c86e42c10b784cb32a042e43214ca011774b1dc8eb5b041938063a29f7212810018e2062db1d364ec12e9064c48f1d2a18a8167c0dba74804067863a3a916876c062f806b77bf7f506b066f44068fdd9c183f0aa13b4ae5e5579573063847adbd4cd4192b57500d76440418bc57e0e6eda93090406b47e87f20682e94646ee3330f76218057d4da0333b5b75af5e116747a6b73a400b932005db9d9818b833d0e832101ac41942b8306439ddc19270ca874805bb807e37ed7e26af7f30ac2e443f7b17af6ab6a75bd062c43d43dc3e03e418b50fc12b5e97f50e2064c5685bbd60dc8718044a018ba14372a620163b579061a418251dae43c9cb5f521b30b05c86cb52a0406aa7e83029cd3bb7294e41082c57bd265301eedf99c983c9788192a6b26b40da964805c9c3b2e9484241621b294a815407b87e26a47b17ac7b77ec48285af8c8d82b943437576e06280cacca9776a41c885062ab1f6e5a815615335fd479db5fe3b076cc84241)) (cond (Nat.blt j 16) 0x13726b94e922a52118197d063fc1902adcc5aa6d854a048bc19ea062f80061e42cd3f5adc8a01961398cc036a15010da852806a32e4e81ca8e93b0419794a5063e4369486010a475cb32a06972cca810d75218075fb2968101cfc186e0a91fe4e67a327a0e457d064dcdf932109053c819b8066c9600d75440450da832804195898bc9c88197063c5b5fae16812fae3e4ec116e2ef5d9800061b41868061edce418610a34a56e1065953b5dfc1c419a94e077d0dc754804031d944132f2a5068ad5d4192f14cf87d82f12d44077063ad8cc4ae172e4e8118037298012c196753f4eb280066a01a285720cb832804ce9a85db2cca810730fdc768040371d881065935fb21281c85e93b04453800edca50432a0ca014e200183a00764260419a400a75440446efa6db85a069f2e1681064e444bd3fb002f69f2152810dca768040060adc8c1b52dcbed68d9c4c86482c146e1e1063e92a5581ed963a14e36b65fc62206995aa018e6062d9ca1ba0192c062da6e93b0436988601a6cb32a04c0cb52180402e149c1821b90b0444ee4b20ca8548042c94ec197d0eb64a832a0405375f96bf7ad1c36a1520122f0b7233a8cb32a0481ea065e772ba56c176ca54a0406f4060901827786cdaa018a84a82ec57447b7a80cba868050cd486e42c100b5425042d019730c8b138d9214ca812270032a14a01 (cond (Nat.blt j 17) 0x1853b92b05dd91995d19f019e4069b8192406990186c0e663863adc8e95b05dc47b002d4c9415b60e52418681c2a14c6017b30a85218054ee486812774eab85e92b04c8818e9b614e810678c0a85b92b04c84fdcc2e62168419b90018e27ae062d94f95a81a64063e8a0d76418059bdeadcdc19b757f01eb018b4063814f018606a6063e8b065815a01a62063e02e802a14d812f32f1158add954cae42c108627b66c27a066d09e55f00062f5ea418b153956566d066d58ac183b2c62e0a7d864a055e819b20018bb7a753706a877254ca41068f018f2068e8f98ab56986ad9f05f829d906010a741080418360018b77a3533060dd9f5cdc18f1a53b92b05cf82c01a34a84b93b041a37063b57842b1ce46ec32a106012a72e8648321a049bc9c00062b5df818ae067060c82b16f02c90dc1aef065c03a1494197623d53206106c00ba837044841edf84ae1f1845bddcae93b041c42899f82bdd728ca8133176106b06c4bb1af066bdb0620610018a9065c818c9b43729d201454b8f0018a77784ff7bc0e252c6e623773c0fd0615b6102e0192ca7cb95a05d72e4e814630018a477506294db5e4c1929f2cca8174cb32a048e0369c86010639819f2a6dc74a0419a3daeb87a0769fa56c1b85e93b0429d486010cb8528052b00061fddac18730b54b76f3065dd3fd3c9ebd1b81a3f5a90658d9 0x100dca64050fcedc066306be6932e0e81c6db83a043f72920163446c6624a672c42f43b018fcdbda94ab92f18c4187953800193c064d01820063b01b203316645b03ad7282819a006aa01aac42a63e25594fe1dd1dcb723a4ec1dc6e93b044e4320c86012aaa6c753a04aad8a3fae0ca412a97e3434426dcae87b047a80064b5fe418e542363706be4032e1d8153d16257f067c0add6b02ed1a0399ef0fc1dab73ae1e813650be2a42a6001934063f8192a7f60648c5811881af407906ab01aa65a606a881a7c06588ec96c95cc03594d012ba6b96f3068858065bc9f0c2f26f1065cc196d3a2fb9532904cedb98de58e0ba07ccb9d8f0a061a8ce8d98bcc19e42f5486bcbd0463a068b81a26a4d853a069b721681140064f4ad1936a0e810da853804acc1a2d853cb2b05deb5bb216810feca78058a00063cc18f87eb063fc4d41ae906a8419372b03802e4c8c1065881a7ca84cb3b055e419636e52e73760cb984804b956901a7c2019f262e2ff2b710187a06a0618035d042012e674da83a0419b610064ad9dbcad6106482c1a83cb2b0402e480c106690000dca7005a8a9d32cec16dc061c40063c9ef97f1af95b81a70061c83b04a10a9e89e77200cb870051ac1ab7064afb724ca4115de9a4423fc4fb596f0cb87c4a9c07bb0638c18ef5f9771065bc2a0c8601832b90b055a5ae41927))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x1069cdba41b3662a42c069f72e3a4ec146d783ca8d95b05ac48b9db53ccfd91f818635b60ae063dd0e4ec00065b01978441a721784fd06ed41a36068f93bc1a6a1dc8938c6097d0c9528d1c49f91f418bc726069b9aa98d9a16a061b000618c196b065dc1a6919c850c05dd3893b81a3d069c46b57a81a3b3225af5f71265e14be4b30629c182747d4bf469101b7e46a7e36cfd16a0182947c00fca7404df05a14db2a3e4ec1001ae2211a1694a6ba069c97d95f459daa96dc00659c197f060fc197d00ed95305c881a6a1a8066c819aa63106af81aba06bd032d952012c031951017725e3068d0bec024c84c15ef4b7475061feea48424146053d2fa061c018204ae49185dae0ca8146100db76004036e9801069ac1a695a65ed52457452b4656a15290ca7218069ee0ca81001967065d018340658c5a05f81b28063a19c8589f064801b344b374d955919e09066a019a076e06ad01af306bc41aea1ed00a654404cad6e81a2b5e70f673b061dc4850add0e643aeb83109045b43e48905a6dd7a4ec12e00fdca6804f859c0329d52010ca8318069d6e4ec13e32bb001960060b018f806cb0cf59c01b2066e66a1764784ad43646b501abc5bc06ae01ab43b93717344ba58d564311b0ccd5ad8f018be2b93a006288dc8dfbae48424107d2f61fb6e0ca41c6db85a07ae14ca41a6c853a041825 (cond (Nat.blt j 20) 0x146752d069f01aa806ac01ab81b653b06fcc1a740657605210645234e106006cc18c81b2e06ca81a225ff412f12a1806eec280f4296b447d39edca832904627066a4bc6eb6e35f81e9ae14e815e05f1064c8fd03063d818fc52d0a753180479d2b418614b8001a785b5db921090444b64ab6ed1315b60019ac06a89ce92ed1913f5d8149c1a76064801a68063d0b3f05b30d2d529d9912a92ddbd1bb17cd6d69ae14a8112f5bb0019ae066a8efd0fc1b6c52506aa1cf1e91daa14a8106a8d6e445be061a5b8daed4bce74a521a043dcbc6da53a0406e472c5af5a90019a9066c4197d066941890e81aa31a952e06f981a67069bd4801a7b61ccd3d174c1afd2c1cda9c1b2306aac1bae3fc0b832180589019f4c4d753a04ee0cd12c90ec1b654a02ad4ac063dc18eb735edb920904da56a41a7ca83d92b0598c690032a15015b00ca521807697a4ac1c4da53a043b31b6e96816ae060f16c5ae9c896955fc0065fc1973398069945fd4901bbc068f41a794f6069c5ca53a8d241af75e84a506bccec17ed2a90e10c01aa11422a5203b418c1880065c8186a1b45a23466b6233772096859f1a88fec9001869065c4c72d069d5bad2d55a818e10b623800853210528c19e46a04f647a3b3063e80065bc197b0619c1977505ed4801bb8068e41a75069853c81a6d29c953989141aef3ac5f74a672b 0x418e1019067e14063c12301a2e6cb064b8192863c57c0c1872b95321905da5fcd8d17801a737a14a60638c0068ac19f65c18ee068b019fb64a49324192c63a061d81afa00a865504dc818e73a52363e937447312400dba95049fd1c7facc864137fd85eb3b06ea14864137f06bfdcb4ef43721520185ca93a04009ab48dc18b0066b09e40401a233818e50679c19e5062f5fcc1ae736a56d32d4a1062cc192333232b2f806badca41a2b2e47b7008068801a72008070dc0201c38008070e40201c3a009068cc0201c3a009067c98800201b7d00706df80181b7f00506e800101ba100306e880081ba30019f3062d419e91ff0818ad7e333a4716650018b4066f07f89098ecdcd8807f40066ec19e7067c418b320307676f73906da598c19ff46f37406b841967733dcea87a0568de80ddded8e95ec10fce9800679419ef066e418b1066f861fb4a966566146d66d4f100ea95205db003faa5413700fea878041abc72c065895fdec8187843bfeb5329050c800678419e0062b019e2066d019b91f64f807906ae81ab206a991c4b4a45eb6600a65218043194860106d818e819f666636b4ea953eb2b05d9d38daed1d93a0284019504011819204f037fa85d92b0440ca8538046b03be152c86c107b3a642a0018a46b66f06bc26d0637ac435009c8af52f9aec0066a819be066d819b206f)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x107c5670b557372c063801b640019390a4069a41edafdb8423fe0dde48b42d1cac0064e028db81ee01a818f2060d01941aba001a730699c1a69069bc1e419370a20776bf1dea59f1f85af46775273069060ffe54c864106ad89c4582931d4e81eb8f95b044ccf8c0069b41a6b064cc1a63069941f81cc1dc1d41f506b9008543504190183a6ba00e97550403a59541c953219041c6667c00e85340403fa5d010fe764805ee9ee0fe003fb25414b900eb8570528d289da1df1ea89999bc18e4a4cb53a07ae1486417b23ed0feca4804ed803b729c11256f8dcae96b048dc0064901a3406006606206f6aa59ab0c3b73e71363e800ba855052941829ba5321904306ce040b666fdafe95a040064801881ad26a87a03ae3e5062e9ff0d06a8800630689c18ff06a068bd006406106b74700dba83041afa4356a4419a818a606ca95a96a81b3406c912a3136a0a817bb3f64e500eb93305920842810668528aa0ae46c14fa0018f906884a068ddd068a4191b55595695994eb59f089db841a7d066b5eac187f4be06c8dbed38d998267f4b06ea063b5bad8f9dcc055d5c1a362540616889819ac5a33ac35b841afe7b64e0065f93e044f206cb98f8ea1d2d4ca816ad00db7400418e606cc98ed995eb19ec01926818115c88c19a906cad8ed6801afb532b91b076d7a4ec13a300db75705aa036dd9201 0x418290019a006aa01ab40be0e20e90eb0e40e57d7c1cf42a1fa97b18b1bb0de4a064981baa7e63a752606299aa18d9b95d294ca8174a852a04183e06e99f81888606ed01bac06e901b78525133060f32a364ec156a7320fa0689dba95f7697a4ec1a52b91b0713694a81002ec2f5eddee403729d8143d061e01874381afa001a7f06aac2d02f82e41aa40e259bd5b8c18ff06e8d0ec3e9d92015a151ed1ed8d98da0b6e37aca7fe95a043f6992010a752080769ba56c106eb003729081a4c752a04aad0d4206490186c4f61a71d3d429829c00b67ef061841b2376f852b90b04e8e93214a811b7002dc1a7406a802c02ccb6ea7aa33e6b8063d01b7866f1ff0c18743601fd06bb81ba6852b91b046001a7e065a82b82c496e87275b62efeb95219064cac42c17ae7ac06cc81ba206de85de14b2c6c1a4d852a04000dc876045b9ea0186c36b0019630a7069ac1a770a80a00a50ae56e57c09b856bd7bc1b7906da41b3d5286a9060855f55c54c15f98c0381ecdac1ac80069a81962069c82b41a740a307e0a00a20a60a50a406bb02b829c1a9eb1ab818ea06db96b97b9ba81d1ba0186a45f409e80361500106e849070c01b7706ced7b1c913ad98c03b614414eb6870fc064f992a14e815786b64f0caeb87a054e55064d02fc3913f5a8c298c42016a85b9cb7e93b041b2a4b762b731a040076) (cond (Nat.blt j 24) 0x44882566198b0c5aa07f63066c06fb81be606ee9694187e7f25ad1b813d06698b98006b941ae706bb04a81f853b82c03a6158172a065981bea00edb9105588193300eb952047cc3c83cc19282e52e2073060a01bb6001ae30ff066ec1ae112406ba049989c75a500fe984041e438999802ea14c1061b434710fe8748059981920065f14f87bd4f43b8006bd43ec19b70f312206b9188c35a143c064bc4a44a82fd3caa17acec153c1ed0ec53b001af306af43c43f83e41ae21200fa0740bd721064f41be143a212a0c991b42066bc3b53c14ec7b14e83ac3b11ac1beb7f94a90ee0ef001ae80e50f0066d01abc0f60f80f90ff0bc6206607fe1d78456f9061d01bbc7f67205ed064e81bbe3ee0736242ba062d85955f03294ca01068e4252116862706fa55e1fe4ee94e53f019795b31ab65f95a72060006b983b83f41aba0f406ba45062d15e8019500016fd064e51d81b96ecadc2e5fed6f8032e9d816f55e906f76d06ef90ec1b018baeb8540904006ad81ae20ea0f70f00f906d0d65328042d5be4a4704e100dba81040372a0c146f4630729c1ba550182b470061ec18ab10ad01875065c419bd00d7642054c3ee4c864106ce41be77f1064ec6f86f5f940a85c93b06a172cec100dc931041cb9003bc1aac0ed0eb0636f0064b05776a85d93b041bbd43b0679c0361d081a4d762a041bbd 0x1004081b64060a40101a2f33fa54c641003601b35060a400d6062d000c7069ec0101c66004645bb1361ca810020610a600406bf80145c5adc018c060e0019100edb8704019d00a76240401596ad004603ae1d2010034419220020648c00c19fa21a840181ceb0074018640074c4f16ec0184ed3c4d932a040156e40119f800c1bec0020709c020a06bec4d019f0137060b8183067e06bb019bc063e01b3606388fbc03726101060cfb7254e410a6421a4c952a04fec7b000c26a2004060d40104999dc0103e908c00c3e5ec40104c01a250031300689800819ff0019e406bb01af812812f120126630730065b03b028dd898d105ae195a819a8141822072e0032e1c81060942066a418e33b54a85ed5ef0a07f31e24700608c6ed7c1fd57f199c19a5001aea06bd819e212d12612c1290c1820115a019a662e396b12b95c01e828483bb76072e2fe2e80bb06088bd0ed9f88fdc78721764ec1075001ae806bd049019e012b)))))

theorem ok : empty (outer blk 25 700 26 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_case2Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 25 700 26 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v566 : CC8.value h 566 = h 2 3 6 := CC8.value_turn h 2 3 6
    have v871 : CC8.value h 871 = h 3 6 7 := CC8.value_turn h 3 6 7
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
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
        exists_eq_left, v566]
      cases h 2 3 6 <;> cases h 13 14 15 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3567]
      cases h 2 3 6 <;> cases h 13 14 15 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292, v871]
      cases h 1 2 4 <;> cases h 3 6 7 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292]
      cases h 1 2 4 <;> decide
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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,false),(3038,false)],[(3021,false)],[(564,true)],[(566,true)],[(3567,true)],[(292,false),(871,false)],[(292,false)],[(581,true)]]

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
  (cond (Nat.blt j 17) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1004c82614ca01004c021d4ca01004b83194ca01004b02d94ca01004a82994ca01004a01d94ca01004c831d0ca01004c029d0ca01004b821d0ca01004b03190ca01004a82990ca01004a01d90ca01004983150ca01004902d50ca01004882550ca01004802150ca01003f81d50ca01003f01950ca01003bc31508201003b425508201003ac21508201003a41d508201002e81d8c820100390194c8201003b81d0c820100000033c100fedc40406003b72c4101600dcba5040500372e8c101200dcb97040400372e54100e00dcb85040300372ddc100a00dcb750407402a61d4101b00a98730406402a61c4100000027c100dcb650401402a6194100300a986304055000987650404ce0098763040300261d5c100a009875504034021d954100b0087653040100261d14100000007c1009872304010021d89c100000003c1008762504006b00c542404006900b542204006700954220400650085424040063008542204006100854200407c01d5090101d00754220406c01d5080101900654220405c0195080100800b6322040180258c801004008632204000000bf0401d8c80100b00853200402401d4c90101300943200404401d0c88100f00743200403400003fc100543200403401d084c100b0064213040240190844100300a32150401400002bc1004321204000000ef04010840c1 0x47b661884241009e6e9084241009dee5084241009d6a5084241009ce61084241009c6d9084241009be99084241009a7a8c842410099ee8c8424100997a4c842410098ea4c842410098660c84241005d83fb72a01005d03fb6ea01005c83fb72601005c03fb6e601005b83fb6a601005b03fb72201005a83fb6e201005a03fb6a201005983fb66201005903fb71e01005883fb6de01005803fb69e01004f83fb65e01004f03fb61e01004e83fb71a01004e03fb6da01004d83fb69a01004d03fb5da01004c83fb71601004c03fb6d601004b83fb69601004b03fb65601004a83fb61601004a03fb70e01007943f150a010078c37150a010078436d50a01006fc32d50a01006f436950a01006ec32950a01006e42e950a01006dc36550a01006d432550a01006cc2e550a01006c42a550a01006bc36150a01006b432150a01006ac2e150a01006a42a150a010069c26150a010069435d50a010068c31d50a01006842dd50a01005fc29d50a01005f421d50a01005ec31950a01005e42d950a01005dc29950a01005d425950a01005cc21950a01005c41d950a010058832d8ca01005803698ca01004f83298ca01004f02e98ca01004e83258ca01004e02e58ca01004d82a58ca01004d03218ca01004c82e18ca01004c031d8ca01004b82dd8ca01004e032d4ca01004d82e94ca01004d02a14ca01) (cond (Nat.blt j 3) 0x1330b98765904033332ea98764904032ca9875490402fba9865490402f3edcba390402f1edcb939040324ba987390402ededcb6390402ebdcba6390403232fea9876390402e7edcb5390402e5dcba5390402e3dcb95390402f6a9875390402e5a9865390402f72f298765390402bbedcb4390402b9dcba4390402b7dcb94390402b5dcb74390402e8a9874390402b7a9864390402e92e498764390402addcb54390402e098754390402e32bea9876290402bca9875290402bf2ba98765290402a3edcba190402a1edcb91904027fedcb61904027ddcba6190402b52b0a987619040279edcb519040277dcb95190402af2aa9876519040273edcb319040271dcba31904026fdcb93190402a2a987319040271a986319040269dcb531904027ca98721904027f27a98762190402f7ed842190402f5a9842190402f3a9742190402f1eb642190402efea642190402edba642190402eba9642190402e5fea32190402e3eda32190402e1dba32190402bffe932190402bdeb932190402bbdb93219040229edcba09040227edcb909040225edcb609040223dcba60904023b236a9876090401ffedcb5090401fddcb9509040230a98750904023322e98765090401f7edcb3090401f5dcba3090401f3dcb530904022b22698762090401f598642090401ededcb1090401ebdcb51090401e9dcb3109040 0x404a287a632a0404a095a632a04047e85a632a04047c84a632a04043b436876932b040434879642a0404a3432879542a0404a1423769542a04047242e879632a040470859632a04046e759632a040478428879532a04047742b768542a040474429768532a04047e427768432a04047b932cb1b04047d742ba1b04047b642ba1b040479642b31b040473a32b31b040471932b31b0403f4987a31b040471642a31b0403f0872931b0403bf862931b04046b428731a040469428631a040467427631a040465421ba0b040463421b90b040461421b30b0403e53e0876930b0403af862930b0403ad862910b040439421760b040437421630b0403a1edcba9904037fedcba6904037dedcb76904037bdcba7690403a1edc976904037fedb976904037d375dcb97690403adedc87690403abedb87690403a936fdcb87690403a7eda87690403a5eba87690403a337eed987690403a137cdc9876904037f37aeb9876904037d378db9876904037b376ea98769040379374da98769040377372ca98769040375370ba98769040339edcb959040337dcba959040335edcb659040333dcb9659040331dcb865904032fdcb7659040335ec97659040333ba97659040363dc87659040361db8765904033fda8765904033dba8765904033b336f987659040339334e987659040337332d987659040335)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x1015e61ffa9a810159765fadac1015d761fadac1014e772fa9ac1014ff65fa9ac1014f6e5fa9ac1015b761fa9ac1015ad59a61fa9ac1015a721f6dac1014b72e769ac1014af2e369ac1014a72df69ac1014bf25f69ac1014ff21f69ac1014f6e1f69ac1014ed4da61f69ac1014e61f729a81014de1f6e9a81014d61f725a81014cd4ba61f2dac1014c54b261f29ac1014be1f2e9a81014b61f2e5a81014ad49a61ee9ac1014a549261e9dac1012d32ffb5681012cb2bfb5681013a772fa56c1013be5db6d6c1013fe1db6d6c10138f2e7696c1013872e3696c1012ff2df696c1012f72eb656c1012ef2e3656c1012e72df656c1012df2db656c1013be1db656c1012cf2e7596c1012c72e3596c1012bf2f6e5681012b72f661681012af2f6996810138e1db2d6c1013861dae56c1012fe1daa56c1012e261e996c1012ed2da1da616c1011ff2eb612c1012ca61ee92c1012c261e992c1012ba61e952c1012c52b21da552c1011d772f98ec1011cf2db68ec10129a61e98ec10129261e90ec10128a1d254ec1011c619254ec1013bf1b550a81013b6db550a81013ae9b550a81012f32758ca81012eb1758ca8101396a6d50a810138e9ed50a81013869ad50a81012fddad50a81012c2a2d8ca81012ba1ed8ca81012b1d2d8ca810119a61e98ac10119261e8cac1012cdda950a81012926298ca81 0x4add846f47d0cb875804032e1d0154fec7f479c32dd4201eda320906df659681b96da3b0765ba8ec10cb965804eef2ffaa68100abd19cc949fc4cc1b93a438c1b54d57e4e8d58c8ec01d50c4107133a00c43f46947147b4a360d5d7ed7e4cbcbbcbb4b958e56853e4d856b51b53c4a3921351330cb762804fe87e87a832d88201db8543907b64c82411a1b54d93b052b8032e15010f9cbfe98a07553a4ec13b5012e07985b070cb8728055acac45dc5010d10f919892a234000013c12d7bd7b4b8cae58b55d4cd4d4e515184abfb6550e410b86428052cc59f6ea54e4156617202ddb656c11220fcb7680404302760fcb9880498d0d50f4036ea441430000007f0400000fc15324ea5ad2ec2bc2f653e3c3f2e1e010fcb828043f2e16010af00b98220402e61481eda65490511a498a642a06616992c112aeda630904f2295ed53d4b5085210806a5d50e41527631a042e5d4a0100ab94c0bd8af93c88e070a607e07c0fcb75805d6e1928100b865406df66168153647ea9854390402f85f80b87328044bca9d4a4adfb6990e41eda63190448c7ac2e1d0a01015ef72ffaac1015e772ffa6c1014fb2ffb6681015d772faa6c1015cf2eb6e6c1015c72f6ea681014db2ffb6281015b772fa62c1015af2eb662c1014c32ffb5e81015f2632e9e810159772ff9ac1015af25ff9ac1014a323fb5a81) (cond (Nat.blt j 7) 0x41f03985bc3d000a63324ea06c0b14e832e4f60d3c83e85c01dc38c9987b9557a43e681da635d4a816cf127002919c01a81accc13a0e99398cb13b0c98f00d965404036615010af00ed965043ad4ffb5950e415661b81ba071074260168b87d65b04e0bf573437547630a04025d50c106d829540a06e765d6810cb82080403b65d41b8d752a07b5d50e41001d9989c74c892e8da17a98e52e0bf92f93e0036e544107306913d743895a5e1419832e54a0123400975220403698d4106242a012e41c58f57601bc19595b107010e9d8d0bf52d4d8d7944e42f9595a2f32ff3734f32e72c2d565af1af3148c824d0b10bf37138f2a941149f00b742404ae1f0b721080524c04be4b606e63a51506c0625958b6dd50e415ad06c2f94b133f5e11350ba1bd2ef2fb36f6304ef00cb7540432dd4a014fdb5d984a06d5368ec13f342100874260582be00cba9604c5a500854310661298ec10a50b3365527630a041d8c420127b0ba64280432d48201eda310904e2a83c21c84201b5d972a065ca8c6c101c5ff2e84a032e5b04a4628000005f06a5950e4160e1220a7b87d95b054b65d6992c15785d3c8ce802a615410a1954a63b056f13f01d909d8c281b8d975a042e5d0a01ed9743904044af51d4c8d6941f8ccd1ccae432e60a010cb9858047bc1b66168cac106e07c27607106f00d2b947132f5b7 0x44d402ea1c01854a93b071db656c1357ac3f1d8a01db8e95b0403f2dd01fe95439072ebfa6c1001a87a48f48fc395bad084fec9ecfd58d51487849b4032dd581480321d4813f167b0e4ea654390459b6e7a9ac15e187b965a045883f6e1e01db8ea6b0400627620c8732805991a918b96a36d7a8ec1db5ea4b07b6d50e416736710ff3e76bf3f53ef3e537d47126f0fc8758040321d5010c87528058983f6ea601663edba439046c10a08f03f6e62013614fb6d482410c8520804d2bf0beedb963907fa8c82412039832e5920100cb964051ec32190a010cb64280723f6da81edb643904000fcb840449ccf402e1d48100a6b30b1dbe985a0402e5d481177123fea6439042e4007b0cb52180549cc4281527431a07a90c4241014e13f83842d8ee0ea0d818a8fc1163462e3aab5d864a04e0b2145f6d76992810a91301745e60e2434d86ea3b04b841c7fa8c4241014ccc6290bc28494ccc1a02c4fcdbccc9c2e5cca0133e06a33cb5da94a058ad3cce8588d3c4cdc3f07fc3b97f47b42e614a0100974310455b526d069475b5d982a0650e982c106b528430a0400b4083f4cac2a446253354ed37b5fd0f60e81e72ff66c6270720ed52b6210604331f90625f73370633ab603a43dcea419819cb841a01a41a81dcbc41e01ac1b01b400a80d898df1890cd13b0de97f13a8cc13c0032e6101079))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x51f31db6d6c16a94ef0feb9880438831d90a01ea6fb5b059f99f19e803aea44100db95504bfb29f6d6c100db755071ff6d681ea95439041bc3f1d82010a22eb3e537f0fea87807b6e4c241ea85439041ec1e43f6e96010fdba7806952e4ec1a76b95b058d03f29da01cafdb5a0401614bd0a048b8d76bb4b317a00394991799be9be06991b9d991f11b10a90902a42a82adac1bb83faea60123b4b3eba6439042dc9c82b0b512c060bdea643090549c5d149d0c2810b10f00ac0b316b0b423e85b642a043f6e1601002fb6dfa9ac10780fdb75805d6e5928152475b642a042a82b42b006ee17a4b07316e4153e93fb1765d281221008d96e111dbb1b905e048dcbd2b92913d8800c87440401d908014f60c8420807a9908241b5d974a047ec00b12305b20745f84ca90617d47e1b00c87428040321d08162877800c7545040321d581017cc00000bc1738452817e0032e950115dcd8bc029d5001eda543905ea89a440029c8996a1e9daa9aa019c199e1731681727344286bc47c06a62c2524cd5fc2a25002e95181168089b400a51700cb732804416b0fdb768044e59db7e93b04c853cc073e0fdb42804b9c7003f6e9a0100fdba404b883f698a01001ec4f1ac059cff059861d7c09d8813d23e001e8fec59402e9d14100dba4407b6ea4e41edba959076eba62c15ea2700cba87805daea1681 0x16fc3002e9d8c1dca7659042ae9db6d6c1edb765907b6e54e411330fdb72804ff0ec832a1ca0100b8722043f29ca01cafdb8a05390018dcc8b072090a35f93e92b6e4c82412223ae0a02236b40a3005a18e59ac92342297f54eb4e9060d5df5bdd4f59a41adbbc4ac2f43ac3b01f8eb4eac3f69ca01eda76590429d90a0136e227ca7d95b0729b656c10ca762804329882015f000581463547963b1bb7b84f74e74a52f1260232769127edba769051b802ea1dc133b2600fdb828041fdb98d8802ea14811ba73f2c8c48ffb6e98e41173547631a04ba616e992810c8540804215042017c4832365d681417630a0403b6e5c143d1b80b974180403ad3a70c985280488489662e9d681761754a63b0404b5737230333525060953943b81fccf4fec8c406286626e62a82dcd3176992810fda64804369906010da642805d802b418347f65ba00dba630558c7a4029951412b67fe7a84be32c3240f00e76f20780fc874805abc3b14e4fcd09cc4281068ea631090401235fe27e62663806d7c8272187bc00001bc16ff6b77a377a4b97c01950c4117d6ec7d3c0194ac019890ea26c00db957042ec3e46cc7dc32e192016a80bd0bb0bc003f97bd8847a5ead28c54f30e76a56a36a1287a0b30d07c3c2c0fcceb51eda9309042b42ac2a524d4559a165c00fc00fdb52057b17f958161e71bc1e67a84a0) (cond (Nat.blt j 11) 0x4032a1501dc8543906ea3a56c1062f92a9f069065007e8186201eb95f8485ba829d5e89d167a87ac06399bf1df17060b018360a372629cf84804897a9089ff8cba9543904fc44c0fcdd61e00eba5507ae950e4161feb54319051a06a869df7003f29d01c6db84a072bfa6281eb8420905f007c1e955d43e09acd7a1062f418236e16f31b373720f872b6e6281eb95439051c4fdc285fdc3dd5af1f6e5a81073eb9643907aea596410a964280401e96ba00dcba10418b57fb1ab42d00a64200432e90a0100ba761050b018ae6e077a53c1365686e62600dba988054e5595dcddd5dddb9dd9f1f6e968106d0650660640dba728043fae9e0100a972206e9ba56c14802ea54417313b73b92a0e954319045c83fae1e010dba878045b36ffa628100edb8007aea196410c7621804036e1581ed854390418780dccb2a3656c10032a18a01628431a0432a10a01eba84390401aeedb950907b6e5464177b6e55241db9fe5b050dcef4ecc321c82010c8721805ec5ca54c681643950b0590e546c172a430a041d0c4201ba4e53b07f94c424100680186d731edb9659042e590a0173352167feba7659042d69dad52c10feba8804c7a44f8428ed9643904ebcdca8d96b042a190a01005dd9a1000edba5059f59bc3e44f42ac2b03f6ea2014b60744f2236060894e13e93e018627aa72456a7b613e676 0x147e3731a606290183c063fd7a002ea54811a677f00a954304c94c44de0e9d091081e99e819a98e18c89d90c3fad90e41ba6543907fae98e413e547fdceba9a04365d0a010d97218041874060a0cccdd83725d60197cb42a065d32cec156f725016d1089dc18b8027a0668c19a51a21b74295af0a51b816062f0dba8580436e94a0136b85a642a054a9906810c98218042614860198cba5a04027200edba70418eb0b706b00eda9704cc8cf018ff0b9062f018ec6803aea5410a2009543504032a1901340329d8011fd76cba5a05db2e568176ca85a05db01d17e3aea14a4106e4bb064b403a54d410abe954309042dc2d02e01d884201218430a05cbc32a08601a8b932a040062eccb418ee6367e40620de6771fa56c10a40019818b932b063b18d1f8803fb2d410fec7680403b1d541062a0032ea1810a1063a8290372a1a015fd061ed300eba830403b2a1c15b9062d032ea5e014e84e64b6eba853907b2150e41ba9320905800cb85605df9de9e0710fdc7680456a3b54e93b07153a4ec1dcfeb5a05dc80dcfe98a0772bfa6c100dc85405532a4e8176d01006f0628cbd418b8072078062d97f9eb003b2e9c1baea98a0403b2a5c15790c76208041bc371d8a014fb07200dc97404187b724c24106394d854c93b05db0400198187a2ec062bc1a4b85eadcb5bef1b6e968129da8032a1581)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x12b906481619d91aa89801844ac03f295012b41372b60ba84280552ea0e817773ed7e7061b444b953d3e300c956e1aa018266e806599690ef96d0fc03c8ad418fc4aa1364ec173f066c5be418a56a51751287e5061bc3188420123a53a1252af2b02b13ea2b97743e0db6e93b0403b5d54100db76004183300bfc1a280b21b0132fb9543906552e4ec1072073b95431904afc1bc1b8fa0ef5afda852dd2d418a7062ac193d0609cf9c182512500dba95053d858550076424056a55e5baeea150e411653b25b8932b10b04190c420100db93105eb61532cec11018227e6c6da85a0449970f8060b4183fa54db3b0403bd6b5064cc2fc197f6e7061cd9df73ae62817a476dc85a0403721581a6dc85a0568c1821060c5fff5fb216810e443b3ee628134036a1501341834caeb98a0695324ec10feca580402e7065b1d6993b33b20f04e266c067c15a0026191c16caa5db9543090402e551410f712e0a00a762180435d886011e976ca95a05e89df85c1f9372bae6c17e76a50dca878076bae62810da842805db6a1681a85cb4b0460da82180486150281076954b30b06a132cec17600002550cc1a8c942a06a32d0a81edc943905695db72568173a954cb3b0406a652006b77802552d8ec14c02e550c167f954ba3b06552d0ec10bd066cc1962065807d801d884810650086212042a1c8601120 0x44c802e54d41068b51a469d5e59f4caea1ae56c121c80187e43f068a9dc819246fe23a248f07b0ad460698018fa1ee00ba85506a12e4ec12b2628430a0418e5135dcae95b0403786f94636773253244ab577241988170175dceba7a040376739065bdbe4187743853f064b41a2376b063ed4f418f7063f51845fd5c55d5e066ddbd5bddec58957d41e058cc99b6754a9323322615064185dcae98b045e41c418e000dc76004aac18a743aebe62c112200dc9bcd295884181db2e16812fd570985431905dac1a3f07776107a5ef067f5d9418f100dca72043729da0100dca74043f729e01061cd6fcb9403729581062b9532e0e812a154cb93a05db6e96817e146f0dc761804187a831b90b05edf5fae968176a831a06ea3a4ec101edded5db6e5681d7eb95a041873029f2e1681a7cb95a04b6ec00cf1afc183d6ff065f56ecfd54ed7ae6150c2417767419343fd524063c819e87300638148818be063881a244261645360ee009853704026151c1064c019346ba2af061e0186e06198183c060a803724c41c54d93b071b6e56811f31f4061dc7b8329d0a010ca621806152e4ec1c7db85a04eca8d93b049061f8187c5a42b70dba768049a69d2e4ec113e4e47a02e43ecdb8e93b055a5594183f3369fa56c1217430a05fec369c8601a7b832a0403295bc6ac060a9bb0196a5a83e25b83f40f6) (cond (Nat.blt j 15) 0x128dd7b6ea4241edba91904de419bc064e950ea42c1543a91b04de5b0f537b0c72108054c6a42c106581ab97d85e93b07fa4c424100f98937b7690639d2a01c41a737bb065b4c062dca8ca95e063b5f841ab5063a4ddcbbdedc19eb1e22301790697a9066f418f30b14b11ef5e1069d48b07a01a8bf48d419316bf1e91eaedb910906171d8a81781abec6da84a0436a0ca01068a83b91b048c58a0c428195431090403be171061069761062fd2801a6b7b3065944062bc9ec9f4bd818e136f3701eb7a1066d418eb0a900edb93052a07996e1cf87b062671fddbafe9b045ac03bb16e78199cf818bc47d069a1ec019624a61e45b673c6ba368367149e019dd27a1b70e7620804bc85c1dbae56812f006490184db803fae5411671f801ce13a85a9a06206991eb0193e082941e419c1ac6d004a11bf5b10f8169656bdcdd3a51d5ad4d8c185ec41aa5064ccca85b93b04182e7b4289c43cc029d89017a515ca14c6810a72108048590c28116c455a018f80058c35671f4e953109042e40065ec18f5531b90b04c0b7006cc4fcf4771b55a70ee064a6a32e5681067ef72550e417a90608c1a6d068e5aa4cdce55cb418ab46ca76d95b069db256c1062bdd4af33d53fda8e95b072a3a56c1065cc18ed0da8628043a43fb29e0100b54310550ee46c1543b90b047fecb439047c04f19c44f43b839c0 (cond (Nat.blt j 16) 0x10e07b8064d93dc19bc060c01b247ba26716c681926728431a0459018611a517e20369d8a012efa7dc85a069f725681060884f7b724c64113a066b6a1724ec1b953109041f0006ae81822066b9ec82969db2d6c1064cc2a45bc5845c01af106bbeea14864113717013f0ed76280401bc4900b47ac064a93ad7d019344f42326247ae06ae0a064b0899ee1f885a4780197023c16512b33116a139feb5439045ab61bad6c1a86cb5b04512b062fdbb49d81d435c8420100b9313041c4035d8901060c01ec4d04bc5b4192a06b9859c59807fd06bc5e9c1f8594192907aa7d862a04af41c1fc81c40420242ade8c19214e206ab5fd419a37fb06bbdf8c6ccec4ca49a917f15c8594c28106f0095303044e8cc71f6e568100ff029ddfc18fd4be06aa5fc419a34e72255f77a11af2060818ed2b922e2bb2ad334006b8400b953105deddfd4b5ecd2e57c57cc3721ca0122c12900fe01aa57ed065f5dec18f94ba5bf0a34ae065fd38c8857cdeec19ef7f306b9d7ddde46ac1ede0649418fb063a4ea4ad4c8498892b77e93302099419e9065d4e982f82a54b4e901a048832e9ca011f93a614c424100a872204cb1ae9ca94c681064ffb64c4241ca5d93b0403f151fb01ae0774063c92cd7063d0e88be9f881f0031d890123a4bb00ba933041a7c7e4065d16d92956e818fa1f85ea7703652a2 0x41b6506afc1a21067f4026148011284686f858d0c32e996015a720357a495e007e0060e0614df95e55dd1fea630907ae98c2411cc9488bfad8c24135784000ba63304187306dcdeec18334effea631907ae98c6411f73faa6812ff062987f3fad8c6411fd5bb1f930dd0d0158ded968832e5d601061b41b6d060b4dd56fd6f4a068b4b2188403ae98c11f51f81002d8c4c1ba631090418a036f1f81f401cfd5a87cd5a07dc85d8c281063ea98ecc2c10018e67fc147c1cf0dac6014e8186506d9418250688d0a07b16dd6d57e4365cca010689018e47fa0097313065d2e8ec11ec738367631ba0b040dc75439041abe00cb7520404665327a7064fcd9402ea5581066c8ef819fa06b993841a6206bc1989593b6994e413fe066fc19bd6235234205b73ff87cb95a07236e568106a014b01aee26a060d98f019e40ec06a64609c98bd04011801871edb9319047d818c8f005292676397e10ba8728041895c8043c5149c9958dc7bcbb55a427212ef061010ec6c1f809b8d8d45262646361ee2ec1612a11604c399ef8193c4fd06ba01830066f9ff81a32060d81b2a185f4032a1d012ed2f90b2065845f430659c193d064d459cfac588d8c19b3060ac590d0680a8c85d93b040179dc7eb5b045dc8d004367d352123f6311e92e713c27c1ab060a558c4ec4e49a41ae3060ac1afd3801d48481))))) (cond (Nat.blt j 25) (cond (Nat.blt j 21) (cond (Nat.blt j 19) (cond (Nat.blt j 18) 0x10ca642807ad9082417e200eba65059a419bd2a62a72a92ab01494182e7f26b475ba64a065ee992810db98580436dd4a01859742a057e17d80063b018b67ec0874208053bc019080c1060f18a01b7557b0a8555d11b8182a00dc9800419fd06185ff4499ca98c681edca63904927a060849e7ae9882410c9752804325d0a015efeb97439057b373fae68185ca62a043f72160101d72d928106da55bc18a87be0fdc98804372616012725e397cb64a041baf06bfc9bd79367ae9e815e526c06a538dcfeb7a07add50e41013a818b706285edd0ec021d090153c26f060b836ea56010dba928052b8182806780186e06bc10f41ae4067f019e2066e18e3236e9e816614b900db63507f6d8c2410a15e6edb310905b801a6ca75b64b0430087212054e09b5ef96d00061dc1a693a77ad0608419b90705435b80952108053496540061d4021d488198a752a04329d4a013ab00c982407729d0e415ad0c9210804e8a4a9d06813a3012d9fecdf11f5b062b41badfdb63190418d8991d509818e83b1012d018a17f5066b4186bc54db3b071761d28100edb33057db63ae9e8165352377d5a8060feb310906569d0a810c52108069cacc6c1eda7439071769ca81015d41b21063881901a325a000b9750041afc00db75404036e540106785f9419a95b1453a1e0fdc75804371d4a01069e54e0e8c180183b 0x4361d0a010ae0a15a5061b9bd371fa9ac16f75ae13c12706b9d8e836e5d601a9752190617658a8167d01fc57d01827064e61f2d9281060f800638dabdccd8ac032e608100dc9840510b34f806dfc1c235fd071a41bb506cac1d4842015fd6a077e63207206be14edba01b3800b653104193930192d6a5654ba3b04032d940187cb65a0432d94a011a4652a31b0418227fe57f00c963304bc2e5ba8ec1dc6ea3b0763ae568187dc65a041aa100192c06ed1c805f5ff1f9a5b2e8e81eba32090403795725ed063f403b2e8c100edba305bedbcc3721d601069e818f8d8eba6a041ba100d8654059b01ae40018f306dd402d90cc1064c002d90d41062ac1a6366c6e9069ac18f306584c9818af06f8802e98dc1066c129fee990e414a52e807c07a5a5d72d2c10dc97280436802e8c4c17b45be5bc0018fb5b7063ac1b6d067ec2d86008752404361d4a015b96e7729631a0561836590a010018e606da0192e0d864280418a37e9759642a0765bacec144037259816e00dc6428043b61d6010fd875807193acec1d8ec96a0763fb1a81ecfba9a04006ee8192a2ef063a969818ba06cf0025d95c10d975280437259601628626985a62b0616590a81a62b31b065932cec10678c052b063e018e27f80635a247c060e10068b032dd0a01edb7439041868634315f0186e06e8569c2d05060a8b1333d0) (cond (Nat.blt j 20) 0x76ffa9a8147f01a931f65928106bd9bf8c8da901ec05f25b80097525041c6906a0c87518065d68c6c15b30a1064c01ae8065d81bf86f1066f8192e6b25bf5e00b376472e5e2499e5787236e5a81dbfea9a0579d7c7723a9ac1d64ea3b076e7a8ec106bff17590a8113da972109041ab546187b932a0400649c1abf065b41bef7eb6e876506b9c197d06ec5cf41c7706894db01925070f8032e1c0176006b81bc01a3c067881972065e07772061308061f86141bf82432590a017c2942a0196d17b24a63b0a463dedc9639059cc3d179dba00066e54b81c3006adc18e37712c1ae3065a41beb070c81803cdb9d9a1ad56f1cacd8c19bf065d56cd90ee86c1068e190ee82c1065b41c3806f8c3e14c45d9db580cb972806592e8ec10a207f141bf105431080419661740875218048550c28163207b63466b5bf001c326356b1701b6378006ab8196c070a5d99da170ea6be0659819b60709c036e608106ae57065bc1ba3062ed8fdda402e9d94106dd019ae072b81c2f632061c002d9514149a06ee41b3f1c183f0dc852806172d928106fbc1be56ab754ba3b044f97f831396fc167165973ba1b040065a019b619aa458da9dbe818ae1320019ad061a419630e006ecc1cb9962ba1b041a2606fe4196606de818b2064d81bb806de019b40709e58ee86c1963ba0b0401d8c4015ff061e418a9 0x45dc0067f81934066b1b068d16e0197416629d0a81070c419691eb067e4fb019a900dca9404f945b168c79fae9d0e4113d13a0658406631e83e95297726e91803260881065f4f883f720a013e016d001cba066841b39065cc1a2d067dc192d28e91aecef8183d06fa41c2b072e018b5974a63b045a480658819600659837260a013e4754b63b06632dd681070bc1bbb6ac854a63b06a12d8ec10cba858040062b41a25067bc1925008742205ac8ed4183406f801cb1065e01b30065a81b6c06cb019700c9842804f885f60a98c6810f176a0a81001ab2543760b0466a352408fbc07e2065d819e81a517a72992a631a042e9d4a010cba928041933018b53cc6c85900074e4187d0678da9d3fd2940321c90106f91ea8036e984100a6313041b2a7b8063d92c15e819f6060b801d50cc1063ac1bb14ab06095dee9950c2416ad2fc982a31b0432084201018901b27065941afd4f77a306c94182167f066b41c373a2105067f41cef575067c52881c2300a6543055f16f53f419aa070b01c7b579097d8b060c01a70679061d11f06f99f1f8019400658c1afb4f57a106c8dffd9f419ab070d4e8367ae9a81a6543190419f9073ad5c419ed47e06e8c1c78c7db65a04036e59c10a00db971807ae8c424106a9c18bd971a30b04321c4201017e41afc5eac7db64a0418bbdb6ea3b057ec03fae941)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x1072d019f206ea81c6a5a4064981d2b064a01c6c06b981da6069a01c7c067d83aea5601064a4d0719c5067a41ba50dc95280419b206ac2572dd281743b61b040067bc1ab10c98328041b95ec03261501066008752004f527610a054a0c4281dca61090660e986c101a910abb6d8c6410660627f44230edc828040067881b7a068a01caa06799e908988a08bc31018204275be06e888a9f90906ed82072b03955d8e01a801a77075dc19e106de5e8c89c8b80298c541a63b31b0488d091ff41b7f0678d6ec89df84606de5fe58f81ab106dcc1bb35641b76f93fc061ef23699681c9da65a041c7166206fd5cc19e5dec1a690c9520804036614811e55eb06edc1cb10768479c0069c01d7022d066f81a7e073c5bd0fe41aa61ab141cb4072a8fdc1876071b81c2272d7703fc3fe3fa427610a055d2986c42c1973cb1b041b290019fc071f9dd1da42e6e990c641001ceb6ee3f1061c01bfc76a0698001950cc1066dc1a29064fd4e578d300a64310402e98d411f506400ba43104fd41a22065f01a3417406dc0d24fc8685db81d30539156b0376776509980fb1ec8fc07f8fd0fc41af83f306588006cc4196b1a11f13ef7b1001ce576413d1b21a1ba754390401f03f11437260601068841937066bde068dd6ec197720516f06dac1c35065b419fd5a81651ec1dcf662990681eb64109041965 0x1068f41bf5068bc1ab30739c1af3077cc1a61067fc19fd67906a77c071b40325d501068882f818a24a106dd82fc80e0067901cee071e90fddac38438838c006a841d2307a06a063fc1cfd068ec1bf3072cc03b69941064a0196e075cc1a2c06ac01ce406bc01df0062a81a3c068f81b78074a81d2807491fb41810c5d82c1ed63109057068c0187e47d06fb01d75077a019fa067e01b72edc643907b718c641672063060b9cc6d82c1065b69d2d8ec106595ca74a04197b729da41064f9d0ed82c10fdca9804369d0a01060a7f98c4241da7e63b0418f71c36a14a01478a85c64b044c0372a0a010982108060a9cc6810019af42a065854a1cc6810dca8580489aa1318ec1a8cb32a051fd0a40064d81a26074ec2916c58064f0206fd819e24610a9067d80064d51b01a67073a50063941ce3074e81a2106ee419f3061c41a2506cff176a1281063f8193c0aa730528431a048c832548601066e11e819362c19e206ce82e9d0a01743a60b040069841ce368a073adeb81ce5073a418bf072f418e9067ec1bb306ac41db1061ac1d340873108043f48067b865a9064d028419be06af019ba0ba732805d0e986c106fb3b69cc641c5da74a040068ec1cbd1018b9072dc1a6b071fc19f9067b4183b06ea419b7066d41ab50cba958047064b061400f6068e41cbb00a6435041ce27a50738018b6) (cond (Nat.blt j 24) 0x1060b81af10689c1db20fc264068951fa1298c681066b818ea069f93943f0a80326106010af124068fdea41f01c6d066c44942984a01a3d06ed53d41f41f80737076c41a78070c01a6a06bb81d226ad074d01a7c06cf01b6c078b02ddb073c81cf0066b819ac064d01837073801a667873087a82c02a614c100da852041c72102ac2a848019ae06dc819b20a3064d81b38068d802ea10010b0071a7176e1281181d6a001ae9073f42c9aa01d2f58192f072ed906cdd50dd86c118210c42017a1101daa069c41c290698c1b6507894dbc1a75069a418b74b6070941b31068c41f83e1ec03dea0ed86c1075a11cd0a0c42810019a80f3077c81cac0f8069992cc1c220f1068c03c8072c06eada881d290ac401929072d530fb7a7069b41c250739547625fe076901d21441ab3074d41f01931074bd7fc19a1062f41a71531760b055381c2607080187c06990196800db633052d83f260a012402a615c10668c3b9ea01ded072841c7b071e43cf2369d681063d0d77827d7ad0619139262e9d281689bc1a2b5e80f9c8dba5a064a94c681a54b63b0769798ec1071ac0101bf6068e880a1064c01d7b069881bfa068d01af8077e018b2069981cf2c9da85a05dc01c717717a00eb06e067a41a2506df41a5cc6982c1005075d81f99d01cfb00a65350418fa073ca5d698ec107294192b065c41d76 0x400748172fc4fd0d4071e0aa44a01afe0768049c4a41b3c06cb81841a6406af01def075e8abc4941da8061adad463dad134f407180b062e9ffe5d68cac14f74f94fb32506ffd3e01a694fa0157c1afc075f9bac1d7206ae93d5acfae994e41065e41971075dc1cfd12e0132f84f906be81d7c06ae04d902a5241c74201d76065e1ac402e990c129abd3bc18b5101da506bec021d49813519854f300975210407ea4ed061b8196c0087546040076806cc1af61b200c2f14f212f0098521047a86dc8071b09f41afe06c895068e01af2075d01ab006ce03e401d50c012a2075f41d7b06ca4183e1b76a8ba6430905a9939818ac146bc6b8365486010097523040365d5010052ea4eb00dc982041c6506bac1d6d06aa5a89a8538418a71fd06eac9d83d43d03d81b2939eec7e48c802ea5d811fd1fe972b31b047fc02c1ae8075a81af8074b02c419b6065981d640ef075c81d70060d41d3411a066f019ba6314ee069e818e84e7070d82cc1bbca85b63b041a63069842cc32ea0a0107012b1a5078001db8069fc1c37069c48077843068a52881ae50759c2b81963075841af5068ac1d2906a8c1d04081a77063953901c3306ee41a61068fc8d42b04981bc19b71250669ca812953ec00778002a18cc1181db6069f41c35069bc1c94a18c68100a8757041ae10758c2a8193f074f43a01d6b))) (cond (Nat.blt j 29) (cond (Nat.blt j 27) (cond (Nat.blt j 26) 0x41a620618007b8501b6f076848e01bb1771077f43fb1d601c7eba6a041cb9c7dba6a041cea076801af6072b9aa0192c7797a9005210205de432144201064c89940372618107ab81866076d419b7076c4196106ce41dbb06bc41825246f418646ee6ba060e479a6168c6c1859631a05793b6e8c6410609725b68ec11f100eb9650402e58cc100cb961047a01bee1b306fc0006d85ff4bf81aeb0728d9f41cbf201cad22a06e8ddb81929072ac1ba156606cc41db306de41e2bfea62190418f2c5d972a0430818381b606fc5de078018e71be001a2e267620001b3d077941dfe7aa7737ff067ddff4006cb01dae06dd01ae6071f81aea06cf01b7c06f7f80064313041905181cb9071fc5e01da7066a418a66e206fac18ff6e177476876a0638de8845602f8c5da62a046ec9df593acec12f40020c1c7c06b881c7a06ca01daa06b0611750769019a60628c18fc644c91d81c6a5fa067c807fb06ca4197d076cd3f807cc91494b701ca034ac47f81b3213006906c981da806b901d282312419a41fb6bd06f988e1af13f018e20c9b5b00975270419ef23b068ec074c8948c9681c7e06cc07f08bc71f906c901da606b8819a26bb6ba4fa06381506cca1f2e92812ae381b6912d12c12e06d841df4471071941c37413f819ed1c361c86014fe97ca42a053fbb7290e41069b018fa0708a9932cec1 0x1073c41cf9077e419fd06cdc1cef76f07a8418f5075c419b5075bc1e77061c819f37b0075e41869077d5ba41975073dc1c819a506cd41b3976c224060ac182c101b210619419e3065a47ccec41db77432d8c60107aa088818e2cbfea6a041bc07f306ea81dbc06f7c186e079d0186f06688187906291eb8fdc2071881941a641ee1e91ef001ba9061941b33073ac1b79077ec186d274568c8db65a041d62069d0798032595811e60619818c7b20a58c68100186906de41ba506399ed01e7906ddc1e21063b41d6700c8654041d64079b81869067a9e9c1860069076d81b2c06cc818f826a264dc9ea6b04884187d56c00dc870041daa00c96540432594a010fdc878041cf3074e49b8dc07b5fb14f89c09c80077a819ec077981b2807381ae81966073a01e6a06300ba86504197506df41daf078941b250618499818bc4c1ee206efc187a2787ab77f5542818f14f6dceba8a04186c541a6e061b488c9cc032e59811418370c025951412b61f0070a1f9c8e8daccfc0079a41e63781d7f00a9637041b68077a81c2a2241f0061c8ac0006d9c1de907987ae58c641a96310905eb08883008f41bb67a107ae41871331079e018b3077801afe072d9ac0193c072f99065b01b64077981e3e073c819fc181bf2076901da2064c818fc0619c39c886a590c641c5d964a061ee59281ed9631904192c) (cond (Nat.blt j 28) 0x1066e88a41c602a03e772d33b5b2066a8197a3623b7064d8006dc41d290ac077b41933066ac1d2b066ec8a01c3f07aa018aba975419049d81db8065d81a2c7e9001b6f0749c2a81deb064c419ad074bc1e78dca63190419b6070901f240c9732804f8019a5065d4cf4ec819310029c19ba06db01d24070881f2206da9bf9fac19aa070f8a06fe001d0c4c177b77c0dc874805dd01ef277c77d07688326d725064a01e60776062c01c68064d317661281074f400609c28c1bbe06bd01c3c077b3236e9a81066d41de3077c41ea7069631a10b05c881de6edba10905da08e4197706aec1d39062af176dd281064881e2e001b63073edbd41f81ea3061f5c281c37077a41977081bab067fc1e357bc22315a809fd7065077840078901a2606fe01ef87e1070d01b62073e9bd01f419b006ea01e2a07a89f99f9c18ab7ffa64310904195ff419dfac1973a9852190418a601ff81e81dbb187d81bb50779c1d2106a070073cc1b3f073ddbc4197d073fc19ad774077ec1e7f061e4187a1f72a00769c1da1220067ec700edb65047f81959ec1dbe06a9049e994c4241065bc7c8edc18a21f8572829531a041d6cc95d63b0404c1b3a073c9bb01978073e81ba0078881bb0079e81874063c5efc1ba2078b01d7c061d4c073f03c7d965a059fc0441bae063bdef41ba0078a81872281d24dc65439041ceb 0x40741ba8075801bee079c0a065a419e207588e0e3078901ee8082a9d901e261c0701ba7074fc1bed079bc9065a019e10758438819f10718c1bfd078c419bd2a206fcc1ba5065c419f32a9067d432e6120107290b8018bc07abc7067b81e76079e01e221f5070b01b320f87428045064e8ac0193c85c964a043060f4196837406da8a84db0c8e5d6e92c12a4002f419ec076066a01df82a92a000186006fb41be7079a4a8c2f019ef06dfc196b0639c1ba1074e41962066fc1d6107aab72990e41067a019f02a906ba0cc82d0182b07290ac019a000183e079c41be7079a41e6f505070d57e82e819ed077ec1b7f074dc1b7d06fd41eb60698c19320798418e533d061981b69065a403b6e5413a1075c9cc818a1eda621904193f062c81aab06ca41934062cc18bf3b0062d418e00b5001be2079901cba705901a60078f800b6067941ea4067a41df706dec1d3306f841e6306de41bf1062b4193d3819b5074d41965070dc19e706384ab41ae32a6101e6b27e85ca64a07a990c641278065fca9400b3067981b7606de01d30077d01bee062a8193a066c81d320658818be062c81936081e3a6b50ea238068d000b2067941b7506ddc1d2f077cc1bed062a41939066c41d310658418bd064d41e71067849070cc1eae18f8432e5d201064b06a974319041d5042010043102040066c01d32079ec5)) (cond (Nat.blt j 31) (cond (Nat.blt j 30) 0x1063fc18a006e8cef018fb065c018fc3ec0f10018770f3068981bb8075c01b46075c819f2065dc1ba600db980041d77741e33062e818ec07bb9fb01e7300a6531041a20070c01de231fbb21f696c1077f41bfb079f41976063c81977070ac1f35077b4196a73f065b018b1065b418b306dff235d4a81063e49bc9b80241a190ee067f41a21078bc1c29078f41bb1063b4197d06dd41bff063e4197107ccc196808182c76f069bc196a077ec18bd2e00019d80ed067f01ce806ec0197c067f81c6862d071b8b8c1f640cb9328064c6e82c11019fe2c1cae062f418e61818f6065b81eaa2ed06df0dd01d7007d981c26078e81b727ec731ba0b041bfb079c41e377e4066dcb9419b53e607894ad402e5d5013ff0018e707bb43063a018930e806eb41d6506fcc1e75070e41a71265065b81df50679c1a6987c965a041d6606094ba02800060441bf1079cc3981e271fa067d41c3107ad019f906eac1d63070841e3506ea41e7d34196c3019e10679419f32a60759419750719c1bf7067dc18f118ab41ca92e50638440c2767072bc186433d065bc196037b065881b712a837332a24ab000e57c19f406ea81d6206fc01e7230196b067901d6406fd81ba8065d019f62ac0e1f259281067dc18ef072fc19e7075a41e7b3c1e251f8070bc1bff066c41f419af077fcffcac0cec193e06580ce072a3 0x53126068e41c3107acc1be9068d41a250769419b5074841c37064c41a3706de4bb4197e075bcb9c3067cc19f106a0bf07984c981c7700b643104ba95f81c6e13d62b36d62d62c00607ae44901a3706f9d00688c1da3066cc192f065f01a33070d41c3f079cc19ff00cb87704607499006e881e64070b81eb007bfc03a98d417e5062801d6d13a066ac4c4edd0c419ff97ba32a04ebc325c860143a579001d22301b7e070e81e6e2c19fa37a068881da407ed43fc1a32079801c2a07ab01be207beca07bd41d7e00cb9800419ad141a2d073e41c2f741ba0b043079d81e2a064d4197842c4370c974180588419f9067a4ec419a5061e908418f406df40063e86075e83ec2068a81c2c321069f0c8c18390679800fa068b41bbd141d79066a41925065f41df5063e41eff063e81cfd1c1b79070941ea77ef00dc872052941aa2076a01aee0758b63a596810758c1afd964ea3b040063d41efb063d82067e41d7b073e4306dd41c2107a8c1c69067d5fac1c67069fc9cc1d3f0788c1dfd061a9ed41a772af274075f55bc28dbcdc841afb0020f5078d81bba075c81c2007a88197b065b818ed06dd80061e1fb81e750f4078d440689c1bb9075c41c2f071bc1ef063406e0688c1c3307795f3dfc4d079ec7076b41d73067cc5065e018bc74197b06e9c18ee06b9c1b650c18ef075e418f1081977) (cond (Nat.blt j 32) 0x147f329a64b31b060a50c681829641a07b6e50e41ba964390450019c1bdc065545dbb7219641edc95390418f506ce804c194e49706f6c1f690789c1df50fec728045bf1f6a5a81734c76eb5b0457b41c1c7c12707883b6a54e4101872606454939d3523c1acbd5de018700719b2e7ad6c1072ec1c6b076841d27078841def06cc41b3307afde85de5de85a8381e9c1b17cddf2992d4ec100ca865041ce52f8eb5310905ebaa1ee52c11201bc00a98220400c18c1c69009541820008502dd90a0100649ec00141efc0096c18f2061f4021a070e80201fee00906be00201b7100706dc80181e3d005078f80101e3f00307ea000c1fb10044929c0343072ec03c1e7200e07be40341fb000d2c1c3700c0719002c1c6500a072880241ce90080759001c1f630097653040141f6700407da000c19a3003065e000819a2001f3607cb41d34070f01a6607af81ca41312ff781bb01fa00a9747041d7371207b9c1c3d2c1825072841ab9075e41977068a4193e141a27079d43ec02590c41a964309041c7b5a787b942a05ca8007efc4b0e07b8c1c391c3b21d601070d81eb8071f98074b81baa060801ab4075d0187fc8eba6a041873071ec00c840c1073061cc18ab0c85218041f2d079a43b01d79068ec1bed076941c6307bac1933741b35064d0dfc02e58c41064e0ce43a81ab800807aed2068a41dab (cond (Nat.blt j 33) 0x440b9075bc010290edc00c3941cf10020e406dc000b10ab0ba0e10bd0af0b60a6063a56801c81e69281b2ea54c64106ea9fd434f72a546417ad7f2002dc2a03801fc2c819750b40ad0a60be0a30b857d06f079e0187c064e01ebc1c1a41dac7ed4930ca932805ca4c42814aa4ed46c1729430a041e26436510a0400a30a20b80a60bb0b157706907981fa1b9cd9445eea54c2410ca9828055bc7369002941d82d829c1e41ec2d428c2c01e82a82d01fc2e02dc7095d01981e6f1b8774401e3d3627e5062f41b7f06e85985fd4da1719ffc1d01ce964007e0b00a20a9079573065078f1f9021d47a27e6002a42882cc721ca50c681ba943090400b10a207407607a0b20710a40ab0ac0750a607f0659c2a42c10c5942c156e060079a4186d064a41ead1b276e078ddef9c2772a596417832a5ca010ca942805aa94b53b041def550594c2814b3729410a06a52cc6c1001a02a01e41ac1b429c1d41b01f02981c42a4c437566601e611aa766feba95904c07e89b7403fad541078b5fa803b29d0107bf8032a5901dca95390772a5424106db44f98c6542c17e07b7dca86590729b94ec17e8321072c83aea0a010019c1f9d07d06e06006206607406b075064cc1f01854ecd078d85fdcec0321c88107ddd04818397ab6aa3285019b80cb94280552befeb531907fad4c241db5eb3b04194c420152f 0x10040c1846219430a0400c3f81a620050671330a900554e4a900606a0da9218040103f900031240da9728040091128380081ee1001a04b019100fa0f415e067540372a001074edcb8973a0a82108061d2d4ec16b30025c91ef0036d8631b50b0403111235c3cc3c84943fc8060e0250c420106fb01e02a1d0a010da9428041d32eda9659041eb5003483faa5ad4ec10030f17ea008581d7700a0bf3a592d4ec100a0bd3590ed46c1008302ed90ed42c10070b91230070e000b953304021106cd401c3a01a2d0070e4065dc0181f3c008301d3d0072c1daa006281e230050b7073a00102f01ceb0040e806f8000c283b004079e00))))))

theorem ok : empty (outer blk 34 700 35 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_case3Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 34 700 35 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v566 : CC8.value h 566 = h 2 3 6 := CC8.value_turn h 2 3 6
    have v581 : CC8.value h 581 = h 2 4 5 := CC8.value_turn h 2 4 5
    have v871 : CC8.value h 871 = h 3 6 7 := CC8.value_turn h 3 6 7
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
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
        exists_eq_left, v566]
      cases h 2 3 6 <;> cases h 13 14 15 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3567]
      cases h 2 3 6 <;> cases h 13 14 15 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292, v871]
      cases h 1 2 4 <;> cases h 3 6 7 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292]
      cases h 1 2 4 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v581]
      cases h 2 4 5 <;> decide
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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,false),(3038,false)],[(3021,false)],[(564,true)],[(566,true)],[(3567,true)],[(292,false),(871,false)],[(292,false)],[(581,false)]]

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
  (cond (Nat.blt j 14) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x11260b863280401240a863280401220f763280401200d763280400fe0c763280400fc0b763280400fa0a7632804012e0cb432804012c0ca432804012a0b8432804012809843280401260d743280401240c743280401220b743280401200a743280400fe08743280400fc0c643280400fa0b643280400f80a643280400f608643280400f407643280400bc0a632080400ba07632080400ee06432080401003fb710100000033c100fedb404007800fdcb104007600edcb504007400edcb304007200edcb104007000dcb8704006e00dcb8504006c00dcb8304006a00dcb7704007400b987304007200b987104007000a987504006e00a98730402c02e618c100900b98610401c02a618410018402e1d94101f00b8761040741880261d94101b0600098763040480372d54101000dcb53040680261d541013008765504044021d94c100f008764704034021d914100b0087643040000009f040372ccc1006008763704010021d8d4100000003c100876330406402550d4100000007c1009872504006500954230400630065425040200218c88100600763220401001d8c8010000002fc10065321040540250c80101300843200404401d0c80100f480150c901005005431104028019084c1008300150854100628015084c1003005321504000000ef0400002bc1004321204000000ff0401508141 (cond (Nat.blt j 2) 0x4026926ddb5421904026726bba54219040265269f954219040263267e954219040261265d95421904023f263c95421904023d261b95421904023b23fa95421904023923db85421904023723b98542190402352398754219040233237e654219040231235b65421904022f233a65421904022d231965421904022b22f7654219040228fe93219040226ed93219040224fe53219040222ed53219040220fb532190401feeb532190401fcdb532190401faba532190401f8e9532190401f6b9532190401f498532190401a5edcba090401a3edcb9090401a1edcb6090401a61aba98760904017dedcb5090401a21a798765090401a01a5987630904017e1a39876209040175edcb10904017f98731090401b295431090401bd98421090401bb1bfb5421090401b91bd95421090401b71bb65421090401b4b5321090401b295321090400ea0fedca80400e80fedba80400e60fedc980400e40fedb980400e20feda980400e00fedc880400be0fedb880400bc0feda880400ba0fed9880400b80fedc780400b60fedb780400b40feda780400b20fed8780400b00fedc680400ae0fedb680400ac0feda680400aa0fed7680400a80fedb580400a60fedb480400a40fed7480401340cb63280401320da63280401300ba632804012e0c9632804012c0a9632804012a0d863280401280c86328040 0x7aa61da4100cc0cd76a61da4100cb8ccf2a61da4100c97b72e564100c8f72ea564100c87b72dd64100bffb72d964100bf772e9964100bef72e5964100be772e1964100bdf72dd964100b8bb65d964100b83ae5d964100afaea5d964100bdbb61d964100bd3721d964100bcbae1d964100bc36e1d964100bbb6a1d964100bb2ea1d964100ba8bbfa61d964100ba0bb7661d964100b98baf261d964100b90ba6e61d964100b88b9f661d924100ae7b72e8e4100adfb72e4e4100ad772ea4e4100acfb72d8e4100ae0af6a61d8e4100abfb72d4e4100ab772e54e4100ac8ade61d94e41009d3a6190e41009caa6190e4100ab0ac661d90e4100aa8abea61d8a4100a8772d4ca41009ffb72e8641009f7b72e4641009ef72ea4641009e7b72d8641009f8a8f661d8641009f0a86a61d8641009cfb72d4641009e09f661d94641009bfb72cc641009b772e4c641008daa618c641009c09d661d8c6410099f72d4c641009c661d4c641009be61d0c641008b26190c641009989ae61d8864100a9bfa54864100a93b654864100a8aea54864100a82ea148641009f898661d4864100a87b6508641009feea508641009f6ea108641009eee9d08641009e6a5d08641009dc8d661d08641009d6e9908641009cee5908641009c47ba61908641009bc9cff9508641009b49c7b5508641009ac9bfad508641)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x1cbd982a04047284b632a0404704a954b632a04046e98a632a04046c75a632a04046a84a632a0404684a154a632a040434439876952b040432437876932b040435879642a040460433879632a04043e749632a04042f879532a04043a473548632a040426768532a04046c424768432a040468832cb1b040467842b91b040465469542b91b040463942b51b040461842b51b04043f642b51b04043d461542b31b040436852a91b040439842a91b040437642a91b040435439542a91b04043342a631a0403ef873951b0403ac863951b0403eb872951b0403a8862951b040429842951b040427742951b040425642951b0403a0864931b0403bf872931b04037c862931b0403fd421542931b0403b9879631a0403f9429631a0403f7429531a0403f53f9542831b0403ac768531a0403f1428531a0403ef3f3542761b0403ed427631a0403eb3ef542631b0403e9426531a0403e7421b50b0403a3872950b0403e3421950b0403e0321950b04037837d876910b04033a862910b040379879520a0403b9421650b0403bb542610b0403b53b9421530b0403b7425310a040363edcba99040361edcba6904033fedcb76904033ddcba769040328edc9769040326339dcb976904033eedb876904033c335dcb876904033aeda8769040338eba876904033633bdc98769040334339db98769040332337 0x4043b43342d23f000003f04af0a989c0a810d144a400ba8740449460ba7648042dd90a01a76d95b047a3b654c64100af03e92d95b83c0cb8053fdcbfeab0404e4cbfedaa04053bdcbfe9b040539dcbea9b0404becbfed8a040535dcbe98b040533cbad98b040531cbdb98a04052fcbda98a0404b4cbfed7a04052bcbad97b040529cbda87a04053398cba7a040525dcbfe6b0404aacbfed6a0404a8cafed6a0404ecd97eb6b0404fddcbea6b0404e8d97ea6b040520c87db6b0404fe523987db6b0404f5cb7da6b0404fac87da6b0404f8b87da6b0404f64fb987da6b0404edcbad96b0404ebcb7d96b0404f087dba6a0404ee87da96a0404ec4f1987cb6b0404ea87cba6a0404e887cb96a0404e64eb987ba6b0404e44e9987a76b0404bbdcbfe5b0404e0876fe5b04043e76fed5a0404b5dcbe95b0404ba876e95b0404b1dcbe65b0404b6876db5b0404adcb8d95b0404abcb7d95b0404b0876d95b0404a7cbd985a0404a5cbda65a0404aa876cb5b0404a8876c95b0404a6876b95b0404a9987a95b0404a2876a95b0404a5987a65b04047e4a3876985b040475dcbe54b040473cb7d94b040471cb6d94b04046fcbd874a04046dcbda64a04046bcbd864a040475987a64b04046e473876954b040465dcbe93b04046f987a83b04046846d876953b04046b874953b040428864953b04043b) (cond (Nat.blt j 6) 0x46887a82e9d0a01561ed93209069d364ec1013c0fd984b42e464ae01d42ad79d2e8ca1b2f8701d85a90a12f93893a9700dba61043f2e9a010bc37433a2ec0ba8548045cc53e5408942e190a010c698fe8fe1eda8e95b05c0e3005c02ea1d2013e1565007642604299a864a93b06df6a1a810ba862807b6a14e410d92a54e810028bb654c24127b0762108058a14c68102df69928117100b7422043f2d0a01011e92e8f803f2d520147d2ad0fcb98804a81d073000004f05d4a52e33d6b9284bbc3f2e1e012be4ea32c000007f0529f69ba56c13e016e5300641c288ac8ae04e82e990a013b123906beda8659061aa54e810a90710fcb76806ddb656c1005a0c903f2e9e013b6e9d9641bad954a053ac29d90a0116a23006a015f8dd4bfc029d944100a76530402994d0100a6544042994ca010ba752804369d4a014e25204fa07800eda7504584bf43f2e9201e95320906eb5d9281d76e95b040414e4ca09d16b0ef08807f11896d04903e110c41403252bb0ad1fb582e5d5201394dc9c96a8ee87f91816c8488f0875328065d698ec1003fb2ca010fecb68043fb2de010fecb88043fb2ea0123e3052fc2b82b20a41f24ee37b6990e410b8754804400a6545043dc0210f04d1c3c427807a24000017c11391f1eda63190405344a9251fcaec4acda4677b6a54e410ba8648043bfb6a18e41060 0x100864220432d90a010cb8428072dbf96c1b84d53b052df59394ec1b7d642a0432dc82010cb721805ca10c2812aa436510a07b6544241004bcdb7b618c641578014b440fe37b63a649532a049801dc32e1ca0136901490cd14a83d17f4fb0ce19c1280b90b814999e07a03a03c45c03d48b03a432e60a010e6327010d98e4b0aa6353b437e37c37600dba9304b8d4ac32e1d201126364cbfe98a04db55bc7b5500d8742043fae920153d14ffc3e47e55e4aec2b89e76ea546411be74a952a041bc32e9d201124015dd0b58c001d908813aa2ba3744ba6793f600da95306d3654e811b8fe953190402a1d0810680b400a7640043f6d35d8a810cba4280432e992010cb4208050a994281ba6e95b0404ec2fc52842e4e80710702f00ae4f60ad0e3653d0d8834200600f60a907bbad874a050d45fc05d3c94990b01b93a8be81bcbb82ac3857f53c0cf81c4cb94e8df01c82b13d13993e0d5a27c74340790f4324082f9b0762ac0e6036a190e411e80600e406400d953504194c42012bced93109041889c403765f71780724f653e00b7644042f4edc6fc1902dd082013fc2a4064426310a046cfa54c4241d86e95b0405e72d3b93e90801892f8bb818cb881fc2d4025d954106307f4e74b94eb3751b30ba57b5716274274250fcb628041d0f981aae9b656c100e97550419c02dd8881232eba5ec1))) (cond (Nat.blt j 10) (cond (Nat.blt j 8) 0x100b76460530cb7608055ac0254c8c100ed85504bdce8d4ed3d76ea44241b74d93b06e1364ec16600a2ba7d54b04c9402a19141b6da84a0430cba868044806c048800ac1a62755235ab00cba8506ea3656c10cba76805daa15281016c029c684ff82989c13f8a4265b443c5b8065320804b8c41370cb762804ae8b983cee1764ec10028c5f50896c10e16b003b655414a71a11210bf4e32b50e037b0e1b86d54b04484cc032e18a0101aadd6b52684f60cb85480402e194413f407c0cb8708042e1d0a013fa5a812606106243046a0087641058cdb0f2b86ed5b04bb86e95b051f4dac92b5dba9539045d83d82d08f02d4cf0dc02d82a590a010a86428043d4c8bb6590e415c2dc84201785d8ff87998aa4c6810ffb7da62a04580046e1b656c1628596f1490014c81c14f926d39007631080510a8631804014c404138194bd21ea592814d5d96e53b072ebf66c14f1d96fe5b0406725650661600f130d5b33e557356f3bd43567c57757f0065310050f0d5e25bc1ba00b7653043d47b432dd0a014b0162308f17f899adf6192817d3b6d9354ec17032e192017ee1b54ec15b4dba86590420cedc3b0916100d2c5e8066856d704d8eed5a54ec39c025d94c1dba96590569fb658c641b7d964a050bd6d43a50f4b841807f592a54a810cba878043f6a1e010b81a8fda6319055f404a022c5ee (cond (Nat.blt j 9) 0x16b6db6e95b0692d94e81018dd8fd9c59a59858e58bc5a04c08a86edd99d913952bd2b4be528d29c4c84cd6a58f569c3fae1e010b50ea07223847613406013c1e02e22f400b854405acc90ec0770aa07900cb76406df615281b7d954a041d42c97d0d80fe81e15d832d882015b15af07856b079d84e93b05ae2db610a8107937d07a07b088d41fc280284007b17a22a17c01a8cc955f58cc8e4aec8f402dd5101a86d95b05ac459948502214bf2fd2246bb6b90643108055b8ed29ae15281b6d754a06db615281735d3a4ec1d75e93b06db5d0a810b753180432d88601005310307b6144241081b45b07f05b8022506f0cba628058aa14681014c8ee84e07b0492614c424122106b13974a853a06eb61928100a742204490046f5fd4a553d2e9090e59b47b4bbced47bc053c2e846e5fc1466624a40ad6040ae163d86e53b04ecc7b7f94c42412ec0a1014e4b95a9d1ad7e403b654c100fe955054a53bcbf51fc5d549f61b952c12ec0764208045f81c879c59f657a4ec177717b86a954a04490efffa4c424113f165374370120c7d862a041d9042011f00c7210804015040410cba72805caa546810b9001e5cf02f86e10f57ad6f579d7bd7dc032e1d810cb7328041e9e59d9825291bb2b52bf6770155fa0bb1b52a453278036e14414395e71655b95e35eb5f327116bb7d953a057b832dd9201 0x1edba91907b6ea4e41dbaed9b058ccdfd0b402ea1c810a25090ef0a322e0a12f000cb7660432dd52010cb6548076dfa56c10a40fdb76804289dae1528164b852a041f407243762285e85665fc3aa76c22919998422a225172476853a91b04abc2e14ca0136201da558ca957ac1e41db1f6a1a811e800ebc8eca8c07b76a8518edba85905d79f0fdba980400001bc17be16e52b52306d06e65e5f30625eb3a17dd8cd7ed6fd6fb7273aa1ae56c1edb865904184e0ca8748043f2a1e01060701b5094f861ee592810ca7218058cd0ae9ed90a81a64b53b07b6d90e410ca6428072bf6da810179cdd5cdd3ddec99e5523275437f128dca865906a1ad4ec10ca8728058a8ed805ef5ed4313b73610fdb85807b6e0c6417b727000ba83304dc806754a50c985480402a614c126c7a84f54ef00a86550570fdb988076eba62c16e40fdba48043f6e9a010fdba7805100eb957056d96b8d903f6d52017250c3d8880db4bedb953904077412eedb9659053999d13f1ded9910b158862663666e6dca7659047edb951904fb8f929ee592814250ca74280405ad33b63f67100db951049a76b95b05aec329d920133eca7d95b057cc29d4ca01012ed9a52fc3fae62014f077163866a00eb953041c0becbc71db656c12c3f6e1e0166d0e1db8e95b045f166ee4f20c76428055cc02e19081cad864a043f6d9201)) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x138036e99c11443352e6061c4186f5f04244200a00a10a26b46b22b23365882ae07d2f363b6e996412e60650aa00b865304062334fed3dc398f0106aa07b4302e27f233132632a060cd888ee8ca10b818a66b24fa4f6edba76904ff4021d5001062b01bcca42e9d52010e22fb77d46543f985a63b05180befb6e986410b9752805d4e986c15374ed23106f07101cd8df020732ba3293225fa6ae4ee3f606a00036e98c13ae14fc8c9d7e002a615413ef4eb0b9854804021d508100de9cd803b6e94173773f060982ea1d60127e0ba872804c80183867f63d2b15bb67dedba909041a81ac9e019f6ebfa6c14c4eb6eba56c12783ba0eb33a73877e06d1e15fa06f1d6f801d90c4100c7644043b1d2e94e810c74208053914c6a42c1261011d801d90d017af3f576ba54a071b6a12816ef0db7628051b97e90f10b83188420167dc6d842a043bc073f0e5db6fe5b05980fb9ec042e4da6e53b04a859f52e42a54ca01222018f4fadeb57d5094500e953504883fa54c24122e4e912c27047d17f12fc7da62a0403ef26b779c7da64a0406fb0620feba8804e00edba70422e43b33198406ea4fa6f02bc5b46686666644ac4a83b00fdb658076eb996c12b70c8754807b6d8c6414ee3320fdb828043f6e12012b73ea3f43ee0c984280402e6088198ba54a0402320fdba88049a5fd1fc9987b6ea5641 0x1b76e95b047bc3fadd20132400b874204389bdc0a4b753a069add4e810dba428054dc0061f8e9018a01ac00fc4036ea04100dba86048d01f4da5fa403aa6ac57a0018bc062c0dec327732a062a15ec0372604166a07e3af0018be0a9531804193d66e062e418ad3787e0062cc026191416ef66b66917d687acda01bceb1b76ca95a056b0cf11d9ca01b418a77e07e23bc5ae234309f003729c017e328cc1e95e8d6a5e84cbc676a2e5528176c1c32a10a01853b90b041802a14ca010603213b10bd005afae54c241062e8c3436a10a013aa32d528100cc96909c9988cf4eca9f2e1a812271bf5a14418ac06280dadecc18a65353275292e5009310304025441c12fb6e5424100b953504036e4d81eb931090418bedaeb98a0772bae6c176da85a04372a1e01a85cb3b0406350e7642805dba616816ef3a31fb00b853504cb4cc035d90a0116176db95a05db2e5681edb931905cc2a16e4ec1831b90b0432a152010da85480772ba62c10fdca7804dc86a41f6e17a4ec1da8e93b04bdc03aea14162a831a0436990a010eba62806992e4ec1017f8cfd881a8801d909012fa12f061a8183e329771061904b1ac4b8ca845fd4f4a8c2dcb913bcdc53cc02a188811e416d00cb984057d448e9ae552811a22f472a641a04da45ffb6190e4117c011850fc1b1fa5b9f1f61928117001cf55b5dad5) (cond (Nat.blt j 13) 0x16e1061bcbe57acbbd10fb4c036a5981da6eb5b07ad4c4241eda950906592d4ec109ac12f0186467800bcd794c062a419a4535063dc90dc8728040372a18100321d0a0100c8744057e0321082012909cc428100bad4d56f590e542c1643951b046d61e990a81074310804321c860100c8724058c6542c1ed531090485d0c2810c821080729b54ec182a631a0401b90ec0003fb6c4113a0019307c183900db872058d8196b4fc062f8187e0628802ea19c100ba9860402ea1dc11791e1064d8b999ed7edc7659041f46ef6e7a56c1db9fe5b046dc036a1c01edb531904681fe05f018701b61a11a31771785385e41797a40ca72080568e9f590a8117c2ed4380018fa2b9c7db96a0402ea59814f900edb95045b8fd06f4073f4ed062bc69818e2cbae98b0418e75fe00ecb8504ff4032ea0413018e900ba8730403b260417fe00ca9810403b661813fc3e70648c6d446343ec061813c05c8522e3a02fd00a872204bc53b54a488c18777750b01ff00183e54f952c018bf44480519fe97d818e53b07f80638cfe818a433f113a8580186617d1b3c76db5b0488068c88436e9d2010ac2f900196c6e90649018fc6e34b1063f818bc383f76ffa628100edb850418a93af7e37f55f106380eadfccf94bd46b91e4d32b0618439878c6cdaf4ef402a19081061a0fc85dcbe47cb7e95b04981dae14e81 0x1307e8baffae546413770b428de94f31f6a5a8100da96406e590c641063d418ef179d8eb96a0773ae62817ab3bc064b5d863cb1b061b2d4e810629d4cac42c10019e65b946557f26ea5442412e036d068856c819747a83b272873206393b6a54641061733eba9519047b4efcb5b806589bd0721ce0df5fba96319054064857bc037261012b25b6d6c13018e30ba729430a0490680019be5b3064f5cb50f55ddbbc3b2ea20100ba95505ca418bb067e16a4196b5af064adbfc187537606d377eba965907b6a5964100edba40478d654bdceba8a0418bb0e3c7da94a042c5ee9c0600689579036a4ca0107c0c8720804185ca544281431650b07b6d44241729310a06a4ed46c10019af067ad5f0193e5a642e6f2369066e43721920106800dc872056e96f818b6481834060c0182e760c86eb5b0761bad6c1a96cb5b043fb21e01063b03b2a5e01ecafb5b061b294e810019a54246e80da972804cf802ea58c16bc576063d0cd018f6430066fd5c01932000002f05ba54ce1f29928187cb94a04187b00ecb530418367607245be6b4edca6590403fad541a96b53b0436a50a0187cb64a04372a62017ac5a6a94b53b0590ed42c1643b51b054d5ca50c6810872108058bc8650c281a9cb42a0436a4860101595afcfbd4a5a8432ea0a0100ba95305aec186d561062e53ac18e13fb066a94ec18fd)))) (cond (Nat.blt j 21) (cond (Nat.blt j 17) (cond (Nat.blt j 15) 0x76a794ec10dba72805caa4c681001a614e05fa7ae06581ec1dc829590f4066d1e91ee0fecbec9afae9d96410a607e16c0668402a5d0816ba0fc0f8742805e956e4193976d0cb964807ae58c641b96e53b04f8cd8c0068e9ea52e57cddac032ea1014317a27a6064e01f510a10ec7b03f313306098036e55411635e90db964804193a0dc8748040321d08106c0fdc74807fae59641dcfeb8a040068c5e801a6d5fe06781e9019323eb4b00611c02a5908100ba965041d4183c2a42390d9642807fad4c641d96eb5b0406dde0192a4aa5e477a73c06f0c1cc1a675f8066e98881a35245060e0a808125c86db5b04000edba104980c06798bb400698d7d019b65fe5fa065db1f6e9a81c8dba6a0419280c86428041b5a8418804d6f01a3f5f0066c928819e7064808ec2064b16a15b83f49e005f5065ccecc18fd737068f97bc19b15f9075497dddc52856edccc198197100c765304f2765720fdc878042e98c420e50e37910df8419636407305702fa6d9f0e3e3d8eba6a07faea564100fecb5041d003b219411437190a0164cb53a0719394ec15713200371bf96c1dcfeb6a041872b64e53b040068bd78019a25ea066063b979819a6067f51c9de16902b58901876341a418b2064d836190a01299bcde8e2ed017991c16a8291cf818f0760068b56f819a05e85e40658019a476850f3aa56d46c1 (cond (Nat.blt j 16) 0x116600a98220418ae6ba1660608019b27f6060f01abd06cc5395db00254c8014b237116f40f12f5ff0e50da9628043f019ba066d2ea4c4241060d4cba9530907aea54e4177b2b80f7522feb953905cc037218a0111bc658acc6c186cb54a043802e40061bbfacc4241864cb3b0403ad4d410b50fc001b236b6245ac006c8818eb671068cc4ed5b859856b567916a16b16e16f001b21063a99c01a320096433044d402e54cc112a829531a05cadac59d449859859c4dc5ac5885a80063999b01a2e4fe1327e6630065e9eb818245f2137001a7e7ed4fd6377af0e27eb065f5f859c41ae5241aba66b068b5fc4197f0609d0e0506bf01af47377296af3fd0710700e40e50732a80fb124729531a044a858ddabfad4c2411252f1203e021d0c601003e5fa53e58cdeac721f9c197966d067a41ae106a06111f84321cca011360819ba444c02d9bc9ba84d40069e13ddeed0c82fc3f4b6a7001a775d3d9ee81abe0a973280419fb00974310419e4703f83d1f918b9e9832ea120100a984205f8019720b706b0679bb69d96411250678d08c1a25064ad0b0196d75e9de8588c19ab583d01929060cc02e58dc10f50a2932b50b05ba4021d0981182d83d036a5d2010f40b96f767d0bf631b50b0421d08201429310a040066ac36a592013e8963b51b05cc5bf4fc03d4369d0a0136f931b50b069d2d4ec1 0x153506de41ba10616e0065b81b2d068b81a26067d08f47c8c0764318041aa96efc6d854a0419660658819607a6c6db95a04db9aacef09c01a29edb910905cf31b6d5281dbfe95a050b7617a4ec17310a853180431d88601ca8d95b055b87001af806285ec52c8b00a9655051d81b752f9231067a019fa529061a819f8061b818a62364783b62a83b3222064e14a003654cc156952900db53705f890569862b31b0454740ca8628061ae55281cadb98a04df400618c19f13ac5637bd39006be8da8cf8db0df1dc47b908c19b1f658a81008a019bf067c41aa5061dde9d4801b6c381af856d064d468418e96bb6f5069f4eb55e07e4df43fb29e010d1b4d9cda4cf9bf9be3f2a54e4139e37864615ee47a87560062001ae9064c9ae01a7a06399bc85f889419ee009864305b85731ceca953904dd4036d4d417b50ca962804797b6cc424153a700eb864390488c00c18345620dba87805285ecc7f06c00060d019e256006090186a060c0182e67a06780a064009653004ba95b53b051496a53c5de1eb0ba44f1ba8025908810b116b164d96eb3b05ca590681550594c281a94b31b05ca504281125060819a819b4060f80671063fda941a670609419b70609d4dc025d90011190eea54c6416a90a6068945cc285cc43d03cc3fc3a419b9019b97534063f1a881a64ba96439044cc18237e5)) (cond (Nat.blt j 19) (cond (Nat.blt j 18) 0x1176dcfebaa043a03b0bac6a82b83a80730066f818e40702fa2f800a8533042c0bd418fb060ac3064850c56917c438cb9c02a54dc12e82b5002b9cb419bb063841b59bd39c02ea15c1066a818f806fb52f96841be5063997b81b9cf019ae7f40e006128bdb72ba56c12f376ca54a04371d860129c7fb7752effb932090773ee6281dcafb9b043721520185ca93a040601bbc0657330669dbc41a6f063bd5e1facad818c19a56e5066adbec1b74065c41af1723066c418b76654bd06f9029818bd2bf151d9cd432ec4b306c281acbbcf42c069d4af0cfeb9109043fde89401cc419a36e3066a4af85779063ec371d8a017a04400a22bb06ee0185cbc19a56f50668419a77c400ca85306a32e5681618e45840441bb579cb019a06ea069a1c065f9af819a46f406ba9bf019aa062c18f92d818e8571062d8b952b36bfa62810dca768043f69da011908b6bae1e8100feb95041a69d8eb95a069b615281001b6506588371d0a017237bb00eb9840403ae15412a9065addb2d5281a7cb54a043f71da0106ad18a9d32e4e81001b2f56a06e94e6fc065b95b419726e2065d1b9002e5d5417b306ae5bac1979061fcb62d4a5062dd5801bac06c06cd8197b00dc8740773ae5e81dceb87a0771fa56c1dc8e95b049fa9b1d52810c8532804aa8ac0ab10dcabb73fa5e810fdca68040062b43194c601 0x56d474818e4556a8cb86a86cb5b041939069ac4d2a2d4ca8123d1347e47a80a82108042a1c860127b0019270ad3418bf5a5064e41869061064fd1bca983c16c02a1d0a013606395e162e22e06e9d4bd4b9e984bc193476014bd01ab6104b048402a54d4100da98404187a0fe1d8841830002a4193506195d064ed1aca898d8952c7a312c064c69db2d6c12f006ac8b3332fe0eb32433c5bd768067d819222ea0e71023211c3fcc80bd819e217a061e04897fc480182e00cc04324ca8530904196e061d82d97f40060e432fe0da862804bcd7f0bd17ec1a6e0003ae55410f92f0066f05d018720fc5f90fa5fa00192d060f55064cd18c389d8419ef063d4285a8d3ed606eb802ea54413f13242e252306482192e4ec100606ffc38418f207e3283fd7b2064a8183a0a653180488cfdc744192f3310be06ea84dca953904bd8af83ccba89c8186ceba6439057c8b5f317f0ac28917b001bfb0bd063b81e8c90fe5eb83f425fc381926060d9ea03a8192c43c2730c9d81aa610cb96bc2ec1ba72e10b70f00ef061a97c57c82ac81ac17a245f8a0f10f51b30f3017ecd0649418350bc063b41e4c8cfe1e9c3a4192b43b27200dca77049d01aa406fe5eb1ce019e632000ca87204cad9e53c56b02e01ba400b853304bf2ea14c241eba85390418f406190be17ac57fa0a5ba86439046945cfb7219641) (cond (Nat.blt j 20) 0x5fbc1b7d206b842a1060f4182557900a8724049f81a20a58c68100196a06be01c210dc871804ac0187d060856881839a7d964a06a32d928106becd819d807e606ff5ec01a3e06591bc95a95ac19281310a557b186b09941b340019030629c41a62b201c131069b93e418222ab1018c02a1d1012b00a842080407e32752b3279001bed6019ba2a5066b81bf77aa068e0193e6ec564565064881bad12d0658969c192e1bb00eb9650432e5d2011f0061983fdd7e006dba9f2d9281a7c964a047d89d3b72596412ad0fdc988053bdd80006f99ee41b352bc06fc0e12411e8c1a31064ddb954f41e0499680db49a41b01b4cb50f4afc8e079c186306bbc6073a8b964a046cc07b706cccae81bee304881bcdeba86590418f27a0068b819346e253a0751236627744003721c0133b43e06bac995fbdfcc1a69184069950f499c1b2706c941b878c1bc9981a3f086a07d0698183f00ce07dc32a59201067bc0064d81be96c8d772bad6c11f506c848c48e401ec43423343206980006f9840fa06714196b0fc069d418a55bc1b9381a1ec4376d249d86f4cd5fb7f729964106aa10c90c0006f91ddc1a25064adae54c54c818ef069cc18a357e00a8653043dc02ea19410c3e019a5069bd0b49890bca888ec83317e3a8cb96a049bc00f40f6064b4193f06f801c340b6531804186e0b2063a95e41981964 0x16ae0a86208041b7f3ad0063200069b2d4e81532b90b040060de1ae54e815f40019ed066bdcf45f819b5065b5d070d81ba706dfc1c730086431048060c0183406eb16f570ca8648057c4cc8f8c63a13e40dca728041b623643b1061b02dd3d81abe0c1ab8b86e53b048807f818b706026c067ec8a49ccab405647b2dcfe98a049c4aac0060a81baa066b819666c1c617f406a8819a87365ae5af065b01b701770ad067e01aee74187a062c018a806e06606ee8182c001b7f066b41965681a7b0a11741767f306a8419a906cdc1c606b51a17295ae54c42415a54ecc6c1953b91b041abe1b355ef939d3b49a819f4067e0ea81b3c2277e43ac2a91fea84cb3b041a3d3c4067f40218c4c106e91c8c1b383a73b72c1a2e069880214c80153d2041c606bbc0066989996dc83ae53c6b976dc83a0610a442c1428310a05bf802e440c106cc81aea3a1a83cb1b0418630da8328040068e58fc36a192010a7420804df29f61928106cb00065ecdc1637a06cae9db6d6c106dd9ab419ee63a001a6706d162070b1a84516deb953190654ed46c10ca95480419e037606c378004f019c1975064b432e612015f20709dee81a68065b9bf15d15d4193206cd81bbd06813d67c7f0071902a1cca01061649f819bd067a41ab300b9513051d91c01874061b01b6006cf829d6374eca865904190ac8e4b427e289))) (cond (Nat.blt j 24) (cond (Nat.blt j 22) 0x1843b91b075fae1281eb8f95b0435f716fba7e95b044dc0061d81ae81e7061981af45f6a76b54b06ea3a56c10feba78040061881af0067d9e917f03c078c19f806e981caf068d01a13cc1bee069066778341ab6069e15910916c9cbca95099cc9ddc1b36068f01a2206eb018081c573cdc6e95b05c901bbb2ab4312ac64a853a0576ec3683ef74da83a041dc3006fc1cab0644ef06fa81941a30241ab2560422067f84060f81aec067c9e817e03b01a387019f47a272b536156b8189ae5a901b2a77a190a50a073e8a83b91b041d401bd072a41893b41be8063068b8706ac14f908019fca84b93b04183b06ba419ef77d5f50e9068d59067c5dfdca14cc032e9c815aa781a3e7fc6b56a006c99dd80214c8814244230ca832804f8aa0ed46c106f0019ea778706dc1ca34e706f89a060b99c41aa40e45f9798b90807071ec1a3a00cb95405fdfb714c641863b51b05ab99e40190c4c16ac76e33a0703fda74c53b04006791dc98a06c41c7d593857cc1bbc50182866b069f81a220be00cb950047a76c95b041be400a7644041a3b06b6a76a85ed1660dc764804fc1db2d4e8106bfd4c6e42c10019bd1aa071d8f4ba44fccdf0372992015eb0738dda98801941bb430182806ad97882d83729d60100ca7660403729c813f06f43e906dbdd841af9067fd9ae18ee42c1853b91b0618ae46c16e5 (cond (Nat.blt j 23) 0x51b1c06ff08a41cf5539065c01b28073e41af6062a01b36068f1fa99885f44d81cf306ce18e1682ea14c6411ab73306424372a1a010641b41a70dc7608045ede063fc18fd066ac1b6f74ca53a041c6400d754405bd7eb95a07fae4c6411a0067063fd0c0006ce9f071a93071c818b006c88180186206c801cf106bb81c6e062801b2e068d1f898e84b88841b74069e81a60064806c4a50406fd01bf2496d56f81dc363071b72c7773ae9e81606b4680c063e41c3f06519742e1c1923001b7212c741a78416cc1d56f01b38071a11071c018ae06c81e071b01860063f8800dca60041bef1ae441bf1068f41b25061d41cee06bac1d3206bf4187d06cac1a317bf6371fe1961b61a61ab17e0da7328049063da9f2d4e81070ec18468b5fad528149193fad44241063f508c0068b87e5ef189c1b6c1265c1a72296b41bc1c66071a818a806be8183a063e29b2d52811a8060ec1afd061b41ce2061dc1b25068adee58c402e1d441067b01ce706b919ac193e06c982070f072d0009d1d32d4e815691a2dcae87b046a86c81ff73fade815e5b74e93b040060c81c36070c868861771aa1601a3001b29381c3900c6544041c60061f81af0381830063b85fc0371d80106f841aed072f8186d06bec1a217af6270688c7b9ec41cb806bf41aa1070cc1c2f070b4029d510117e00c7544046945b05f818e5 0x578c329d8a0106cef1f6e1281064e8192cc7db54a06e13a4ec122506de80069a4316b071cc18f3141a7323e060859b0d101ae7a74b93b040071c418f1390e0fb41bef169069bc1b3d721063ad0b16d0d001a66341c20069c01bfe168063c1fc16e40254c4c177b267074cd0d8fac1cb806fb41c27074901aeb23a7fd062e41b67069b41d26679219cdbd50981d2806cb41b2706bb56ed6b81aab063a54f96cc1ca75ee06f943fadda0100a753204029d4d815ec06ee98a403b6ddc15f65ee62a731a071b5d0a814f3010bc1be6061f16cdbb4406c8169c013f0719c18e7069ac7803d01a3d0699c8c9fd5980442e06f9418b106cfd29c32e5520166a6eb06cc87801afe06b916c72b6e1e815a85a406a84ab9790ea0013c069908bdfc818ae06cf01cf906cf81a6206da1fc19a19068901b41ca0071f01cff062f9e801afc06cd81b3406cc01b2e065d9a8c18a4061c818703d1c87198f431be06706ca0206b8978ce9da001c737818819c0101b6606b071d9f071f818bc06cb81b01b34071e9df8d15006ff91c01801c20062901974073f41afa22d062b01b3a06981fb99986844e81cf706cf16d47946d46e86b480da7548041925066c69f2e56811b14741a047211cd8192206dd07071a8806224a1a9070064a10e4006d8c1a01c73701c7b062e41b2b06906cc41c7777b2a9b2e5681301bfa)) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x1257c84071909ec1d675ab072981c601a806ac01c3e063e81cec0fe060c17e41cac5315fc06ca14cc1b6e77413763e7757a676a853a04006b06ab11d50a475f000dba72041c61278075916a01cf1070ad7a49b81c3d0719418f706e941ae90649da9c1ce10708c1b7b06de419bf7a3ca8e95b057d52ec6cd4d01b3e0bc076a419700bf7ad0c76208058a10c681067f01bfa239628310a042dc006546f0718068018f206e801aa8070d81bac072a01928060a018e0070f881445eb48329d820106b8c192106ca4193d067dc1cbb06ff41b795310a4234c6db84a0418e81fb065a88d17e48d47e8196e06eb14c57fc006a941c3317d0729419250609418bd070ec500edb81040254c54106046a070849c01aa700ca87405e23f063916fc006a841c2f1790728419210608418b9070dd306be41be9075949b0182f67a781a7f4683fc06ffc1d3606bf418eb074e01a7745d9c96cf06bd7affa62813d91d7914557941bba66d06ff10fdd2e14e8106e945072ed9a4029d90817b500643030418b373206ced1817ac3290c2010184623f7073901c33069ec9981829063941b73074d81ab706ccc1af9072cdae97e97ec182f06fa58997f924d49405bd5b9074d41b32001a6f241a790709c5c41c79063e5fe4990182767259180fd41bf7070a418e306dc41d2e06dcc1ca9072941e29ee152815bc1f2 0x44075c000c18640035e9002061a4006bc4ae87942a81c6b18b064bc1bbf0659c1d2908aa97d97a81ba55d6001d7914a064b81bbe065981d282b900ba870041d720a84b2467071a41c7b1e32b6732076898998a11bd8911c13a8d857c4196b46906eac1ce1072ef6e7952c15f1317cd79c19ec066a21ee50a815e806fcc1a35067cdcf9aa4e001aec00db98404206585a06ee400a34ad06bab6fae628106b8d1852801d7c5e106b94ac018730718de621411806f4ac8192f07485abc2073855998c41b3d065945c9dd589d8c11f9291dd99cc1b7d7a9568002841ae24ab43f071d06f0abc1ae4071c98b4db19ed1b91c800a00749c1c61717fca912a90fc1c731bb2ae06b8c1c71074e118836e1ca010db8748041c77076b0197b06de5106ecc193b073f4a62a2c18615fe4664e0065941963065fc19e306fac1ced6fadb9e53b05494d67400ed8650419e9964e53b041cb4733ca8e96b071f590a8167c068aa086542c1a8b932a0432a08601001baa064c81cb453962406cc0193853b13177c001d01c3506aec9d01971075b01bb106adca881865417cc032e9d815a100b7651051f10c41c651ad0718df857f91811b4183543c064e41937065ccfe8f9c49c1ce1c7d964a05b816f1bf5bb4218c420106ef58ed580ebf1f6d928106688006e071a41bb5081aed101ce523f0ae001b41aae47742b) (cond (Nat.blt j 27) 0x106ccb73aea6812018f459397ba65a041bec0db97480658ee86c1070f81d743eadc9ea6b041b23ea631090400b40a207406e24325d5201457cba9d4c64113727a9ec11437255201001c02981c54881d285e6c8dba7a0400ad07d07907b06d07f0b107c2ea5d4c6410d9754807727996c106bf5999b753ba1b041be206ef019760cba6580437260a0100dc982041a2307497ae98c641d9eba7a04007b0a706d0700a507a06f063071201af8244d0c2863ae84a732a058cc36610a010984208041b23064ec1ae9073cfb6d8424106bc9063b001f42881ac1d81fc2841b41a01a81b1e06bcc32ea5201007531306e9d4c64112ceda731906529cca8198a754a041d71da7eb6b04329d5201531760b041af60feba9807fad8c641074aaa12d8ec11003b7290106b901baa62d753b61b04006751807107353900ca76507b729da41073801af0c9da84a043260ca010c94208041ab31bddca61090660e986c1002070b00141a802a615c10056c1abf00406b8001ca56600720187a0063818a2005357b00106008754604019d06aec035f065d003c1e2300f067a80381dfb011072b80481d21011074900441dfb011069900501a6701306ff80481bff011070800401c2100f071d80381ded00f4e700e77c00d063f80301aaf00b06ac00281ab100906c980201b3300706d800181c35005075bc0 0x1003082f46bc00c50020fa065e800e20f70f80ea0ef0e01240ee075e41d7356d072066fc19b906e8d8f41966fdb6319044302a1ac000ee0ea0eb0f00f51220f20be0ec0f60f90e306b0ed0e8063067fc1b717b5062701dd763b381a7b0982108041dc19ea06ff01d2e069e29d6d8ec198cb54a042986b02bc3f72a6010669c75e407b5e506d9c372a0a01fe6310905cc6d82c182a731a0769f98ec1001842cc1b23069d6a16d8ec10dba8480400ab0bb0bc0f4783802d03883c42fc38c188193706d00ba63304a066cc0369d9c107c06fb81b3c075b86801f419bca7cb65a0508727ad9681066801c74071c83fb26201062243b29d201feca639065f299681002e83b02dd50b60ab0a80e8061065cc18818c1a650759c192e98c4241a63b31b0418c1b33070a5c3f9975cb3b041c6c0dc97480400a10a00b10b20a34029838c1cf006ef01b34075f819b600cb98004036e6001279075801934fea6319041975065dc1d77598c6e82c1975ba3b041b2b1cfc41c65002c02b42d03802ac1f42bc2f4280a0acdb9e65b0402e59501)))))

theorem ok : empty (outer blk 28 700 29 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_case4Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H4]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 28 700 29 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v566 : CC8.value h 566 = h 2 3 6 := CC8.value_turn h 2 3 6
    have v581 : CC8.value h 581 = h 2 4 5 := CC8.value_turn h 2 4 5
    have v871 : CC8.value h 871 = h 3 6 7 := CC8.value_turn h 3 6 7
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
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
        exists_eq_left, v566]
      cases h 2 3 6 <;> cases h 13 14 15 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3567]
      cases h 2 3 6 <;> cases h 13 14 15 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292, v871]
      cases h 1 2 4 <;> cases h 3 6 7 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292]
      cases h 1 2 4 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v581]
      cases h 2 4 5 <;> decide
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


theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 :=
  OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.main OMACombCase1.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_case1Proof OMACombCase2.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_case2Proof OMACombCase3.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_case3Proof OMACombCase4.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_case4Proof
