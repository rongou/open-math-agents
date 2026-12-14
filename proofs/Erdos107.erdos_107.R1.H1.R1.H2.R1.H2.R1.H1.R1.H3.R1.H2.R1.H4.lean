import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-! Split the case by a decision list of fixed values: part i assumes that the first i - 1 listed
conditions fail and the i-th holds; the last part assumes that all of them fail. -/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1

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
  h 11 12 13 = true →
  ¬ (h 0 1 2 = true ∧ h 2 3 4 = true) →
  ¬ (h 0 1 2 = true) →
  ¬ (h 5 7 8 = true) →
  h 5 9 12 = true ∧ h 10 11 13 = true →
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
  h 11 12 13 = true →
  ¬ (h 0 1 2 = true ∧ h 2 3 4 = true) →
  ¬ (h 0 1 2 = true) →
  ¬ (h 5 7 8 = true) →
  ¬ (h 5 9 12 = true ∧ h 10 11 13 = true) →
  h 5 9 12 = true →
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
  h 11 12 13 = true →
  ¬ (h 0 1 2 = true ∧ h 2 3 4 = true) →
  ¬ (h 0 1 2 = true) →
  ¬ (h 5 7 8 = true) →
  ¬ (h 5 9 12 = true ∧ h 10 11 13 = true) →
  ¬ (h 5 9 12 = true) →
  h 7 8 10 = true →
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
  h 11 12 13 = true →
  ¬ (h 0 1 2 = true ∧ h 2 3 4 = true) →
  ¬ (h 0 1 2 = true) →
  ¬ (h 5 7 8 = true) →
  ¬ (h 5 9 12 = true ∧ h 10 11 13 = true) →
  ¬ (h 5 9 12 = true) →
  ¬ (h 7 8 10 = true) →
  cupCap6 h

theorem main :
    H1 → H2 → H3 → H4 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H4 := by
  intro p1 p2 p3 p4 g
  dsimp only
  intro hp h67 h78 hl hr d1 d2 d3 d4 d5 d6
  by_cases c0 : g 5 9 12 = true ∧ g 10 11 13 = true
  · exact p1 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 c0
  by_cases c1 : g 5 9 12 = true
  · exact p2 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 c0 c1
  by_cases c2 : g 7 8 10 = true
  · exact p3 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 c0 c1 c2
  exact p4 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 c0 c1 c2

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1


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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,false),(3038,false)],[(3021,true)],[(18,false),(564,false)],[(18,false)],[(1400,false)],[(1436,true)],[(2749,true)]]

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
  (cond (Nat.blt j 15) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x1002e836e90a01002e036e8ca01002d836e98601002d036e90601002c836e8c601004d0372c8601002b836e8860100500fedc504012e00fdcb404012c12b00edcb40400a600fdba40400a412800dcba604012600dcb960400a000dba9404007e00dba8604007c00dba840400a600fc9840400a400ec9840400a200dc9840400a000cb98304007e00ca98304007c00ca9810400f100edb750400f000dcb7404006a00dba7604006800dba7404007800dc97404007600cb9730400ac00a98750400aa00a987304078036e998101c00dba6404068036e988100f00a98650403c02e5d8c100d00b97610400a300c87610400a100b876304007f00b876104007d00a876104007b0740098765040079072009876304018036e958100400dba5404000000ef04036e948101e00cb95604070032e54c101a00ca95304060032a544100f00e985504035400c98550402c02a6154100b00e975504024e00c975504006100c87550407c02e1d44101d4c0261d54101b440261d4c100400c965504000000df04032594010140087651040200261d1c100600987450402c021d91c100000007c1009873504018021d8d410040087625040000000f04021d88c100000033c10087523040300248414100a00921030402001884041006004210304010010840410000002fc10032103040000009f04000023c1 (cond (Nat.blt j 2) 0x49d7f9084241009cfe9084241009c7a9084241009bf29084241009b6e9084241009afe5084241009a7a50842410099f2508424100996a50842410098e610842410098699084241008fe55084241008f7e8c84241008efa8c84241008e728c84241008dfe4c84241008d7a4c84241008cf24c84241008c660c84241008be1cc84241008b698c84241008ae54c84241008a790c842410089e90c842410089650c842410088d50c84241008903f72ea01005f83f6ea60100880372ea601005e83f6ea201007f0372e6201003cc372a6201005d036ea6201005c83f6e9e01007d0372e9e01007c8372e1e01003a4372a1e01005a836ea1e01005a03f6e9a01007a8372e9a01007a0372e5a0100798372e1a010058036ea1a0100788372dda01002e43729da01004e836e9da01004e03f6e9601006e8372e9601005cc3fb25601004c83f6e9201006d0372e9201004b836ea5201004e037261201006b8372dd201002943729d201006a8372d92010049036e9920100698372d52010048036e95201004f437255201003f03f6e8e010049837260e01005f0372dce01005e8372d8e01003d036e98e01005d8372d4e01003c036e94e01004b437254e01005c0372d0e01003a836e90e01003a03f6e8a01005a8372dca01003d83725ca0100598372d8a010038036e98a0100588372d4a01002f036e94a01 0x136c9876539040279edc9439040277edc8439040366a98743904036b364987643904036c3629875439040367360e98762904036533eb98762904036333ca987629040373edb8529040362338a98752904033d3369876529040263edc942904036bedb942904033733098764290402fca98542904033632c9875429040239edc9329040361edb932904032d326987632904032e324987532904032298743290402ad98643290402ec98543290402fcea987190403212fa98765190402ff2f898763190402e49854319040223edc9219040221fedc909040329fedb9090402f52ee98765090401fbedc9409040323edb84090402ef2e898764090402f02e698754090402eb2e498763090402ec2e298753090402ae98543090401ededc92090402e32bc98762090402e42ba98752090401e7edc42090402b698742090402a298542090402b2987320904027e98532090401bdedc91090402b32ac987610904023798641090402769854109040233986310904027298531090402b9fca21090402b7eca21090402b5cba21090402b3fe921090402b1fc921090402afec921090402addc921090402abcb921090402a9cb821090402a7a9721090402a526e98721090402a31f998621090402a1271876210904027fcb5210904027df95210904027be952109040279a95210904027722e9852109040)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x4043254dba2a04046fbac952a04046d93c952a040476987a62b040474987a42b040472987a32b040477470876952b04046e874952b04046c873952b04047146a876942b040468873942b0403f3863942b04046b464876932b040462874932b0403ed864932b04042c854932b04043c879642a04043a879432a04043f768542a04043d768532a04043b768432a040432987a21b040437430876921b04042e874921b0403b9864921b0403f8854921b040428873921b0403b3863921b0403f2853921b040429768521a040427768421a040435321c90b040433421b90b04043121b650a04042f21a650a04042d21a940a04042b21a430a040429821940b040427321940b040425821930b040423421930b0403f13ea876920b0403b6854920b040373863920b040371861920b0403f9421650b0403f7321650b0403f5216540a0403f3216530a0403f1216430a0403e2cba87590403e03b6fe987590403be3b4ed987590403bc3b2eb987590403ba3b0ea987590403b83aeba987590403e5edb7659040339fe976590403affe876590403aded876590403abba876590403a93a2f9876590403a73a0e9876590403a537eb9876590403a337ca9876490402a9edc85490403a2378a987549040323a98654904037b3749876549040379372a98763904027fedc853904037836ea987539040373 0x1016dd6c261eddac1016d56ba61e9dac101797b6fe56c1015ff5ff25681015f69ff25681012d7723a56c1016f76e3a56c1012c771fa56c1016e76dfa56c1016df6dba56c10168e1dba56c1015bf63b25681015b75fb25681015ae9fb25681015a75bb256810159e9bb2568101595dbb25681016a29f72d6810169a9b72d68101691db72d681011ed5ca1f729681013f1db6e9681014e6e3725681014dedf725681014d69f725681014ce9b725681014c5db725681015921f6e5681014b6ea3256c1014aee9f256c1014a54fae1f256c10149ee9b256c101496e5b256c10148ee1b256c101486ddb256c1013fe9db256c1013f54be1db256c1014c2e1f196c1014b949261ee96c1014a61dae56c1014aa1ee59681014961daa56c1014993f261e996c1014cfb6fe52c1014c76e3a52c10109771fa52c1014b76dfa52c1014af6fa1d281014a76fa192810149f6fa5528101289db6e928101281976e9281012f6eb2552810139a61e992c1013ad3921da612c1013a538a1da552c100fbfb73e4ec100fb7723a4ec1013d76e3a4ec100fa771fa4ec100f9f72790ec1011b1db6e8e81011a9d36e8e810129eeb254e81012c261e98ec1012ba61e90ec1012cd2b21da60ec1012c52aa1da54ec1012a21d254ec1010ce19254ec1012ad2921da50ec1012a5da150e81012e76d7a4ac1010d29b6e8a81) (cond (Nat.blt j 6) 0x437218a010dc86380429108c29d8860122a2241fe06342a0a91802614c411e71e30dc853805120a0661aa4d235443aecb8529042e150e01515000372dc017803a54d41469062e9532090520a7630804029d8c810a763180692dd8e81709f03f698e01638521a041e3b2e48241a6dc85a04cfaa16e4ac10a76438040190c081179c76e94b07a550c2414270a854380419508601ec8542904032f559b7dc85a043cbb214ca412ffa6b853a06e17252c12f71af648521a0429d906012eb16d064321807a550ca410003b2dd412b72bfcb7e95b071dba56c100ba75104371d8e013211a317d1c194c86010a75328050dd09f1d7a4ec1065432804371d52012e0010b4bf45a6b753a0401752f900a653404a0a63218050a40434583d03fb21e012a72af2e55f143f46947f4b54e90fecba8043fb2de0117f1671310e70e3bac873a043b1300a6532042994c2010a6532804029951010a65428043f6dda013b23ae00a753604cbcff4fa54e4ec86e95b041c029cc86010a64218075dba56c10670dc86480692dd4e813392bb0d7643804290c82012e9013d0ff92d90d90805b82d800001bc12b10bf0a65218043f721e013a53a1bac852a05e017efb6ff26c1017e7b6fe62c101682ebf26281015f97d76fb26281015f36bb2628101683b7f25e81015fb6bb25e81017b76fb21e81016e56ca61ee9ac1 0x4d509b9dae14e813ad76b854a04ab0a9840ee5220eb3ec0be0fd753805048f8f5d7a52c10b84bc00eafb2150e413f63ee0fd754804c0643108042f51993b029d4c601d75e93b0401bf3daf4da5495a807954bc6e4decec4fe428466d40b9542b03f5d92013241829d086012a32774e74a10e00680a00b306774b853a05d2e18e813a90a45828553bd5001ba07236e3ac3f41c1a4676dc85a069f7216810fd76280429d50e012743b24ac0a80002550d0106309207a6d42fc583b91e09d018000b9237239182992a429405e81b20dc8748041a419cccc1a0ced3dd9ca9dae56c136436c3a23be3ea6ae07132c0ae06563c00c8655043a1407130ec48cc307e2c2d48d40250c9410a14a40a0001bc029d91010a60a764280402dd91012f00b74218049bc98d2cd1b42b02d41b01fd058c828107f0a7410804dd5d214868100da47ac1d4284bcc2801812bc9a4000a7634041a4a06a0065310040194c8012e9e953109040254c9410a43218042e0290c420146123d20906a0791e3007f07ea9ee54e810610a7632804b882d08e88d90f860095435046fe9ee552810650a74318050d9486810001950c810a954380418003a5514136a4680640ad065e954209069ae15281316420a04cf429cc4201738521a0405a200edc8704bb403721d812c1a0b985a83721ce0166f2f34af62a16f4b92fd32533b))) (cond (Nat.blt j 11) (cond (Nat.blt j 9) (cond (Nat.blt j 8) 0x1078622006a96a46acfcd6bdca89bd6e5dd96d42e82fc02190841ecb84290508c4d001950c011605f24383fa647c83f6e620132343b32900cb85305d888f96e97a859cb2839d1b11bbe550ca414d500c8542058d0032d910100cb546072fa1928106de86f95b041af73fa1e8100cb754044e4043f57b17d5a73e55a16fc0ac1353f75e7145e460691e31d7cc19948c8241f8cdc7e539ca004f402e55001cbe954a057d18a880bba4b653a0692e14e810640085325057b53f402e1900164b521a04cbf2d7a4ac14be010e50ed94a8100b864205d5e700b98bb0bc803a549414f12d2e4024c84c10094213044b83f5010aa432710f10f8142d82bc03e23b81ac38aa292e54e810ef0b03710ac10b84be53b47fe9542904c594828126d0ab0f40b20029d882010e0006520005380dbbfa54824143b862a07fa5502415f32670aacbe974a041d9d0e54ac13650a8743804188ae00fe9532907fa54c2412ed3670b6018c94e84f1598e91581aec1ac3f69da011ff0fdb878055a0dc9581aeceb0ed1bd94f15b95f969019c3f6dd60112e00fdb74043f6dd20100b765104812d2b2dba56c1202b16ac3fb5da014ae682b4ad8ac042c2fd92e14e810e7c85e93b043cd3e800e2c85e94b0438139001ed0a56f374ddd4cdab9e3a13bf4273c2a41c82a803765326ad1f253c3a03a8cb8e95b0449c3f5d8e01 0x5bd80372a1010db9548043721ca01e95fa4b042b4da16801d5086010109000001fc17af4eb46d46542f2b700ba95304489880ae8032e18c1623cbae98b058f17f03fc5a42a4fe82d0cb02984d44c4fd801ee6395f95f15ed1ef7ab4e74bb47f4694614374352ad4315f31bb76e2b30fe5fd2a71ba0b4dcfe98a050a828c916700652100559cfdd3c420a60b13290a313212e3f3007adea10d17c1dacac17e8a9002e188816a54e32350b70b63b70cb753805ad869b2fa54a81cbe862a046995a0371d8a01068069017907990b97a9d94aa97d01857c03d50e11811d97e98c01dd747c4682ea2e830600b76550402dd8c8166a0b0a6b654a042d950a011bb5a0016fc7850a5795d80a957bdeb17ac3c04980218c841ecb83290458d8a51bd0e50c41c02a88942ac6d02a1995dae14a810b300b86300558c8e4df58ed48681526069018956e46ed1ad0d50b508d6fdce97943a81b0817417c6b10a127f5e95ef47b2fd2f71a51a1fe943290402990d011ffcb8e94b0449c6b5dae10a8147f57176b543a0459bb2d50a4146f22d0be00cd94c16c86d0ff16e1ccc9e17896f838d0997a0657c1381cbd8bb96b16805e02990ca0176b832a050da9add52811a61f7017e96b86c11810a9088fe16d1cbd6e82fc184cc94b09d16f97d039060063211055dc4cf2e3a4ec12e817657a00ba6510592e0ca81) (cond (Nat.blt j 10) 0x41dc18287e37b97a94ed36977b6ed67f060880372a50150bf1cd8ac97d1a88361c86013ef102a6a5950a41ea65429041f81e406326260db9428072e7a92c10000000bc1060c92f92f19f19e847f77f533e33a6a86a40a7ecb865905a841ac6917bc7b8026278c9844ba32edbfe98a0418c036e1d0101d95b3230fecb9805fbc3fb2d60123c0fecb6805ad964a007526e0667f77b277a4e64bc33865da8029951410feca88072e99524176900db954041901941cdea836e1c6015436e1ce010db8748057acfeceecee4dfd39c1996b403290941b65ca2b0436d94e01252074321806a594ca41a6543290419036d50e01b96ca4b06d5328ac1539642a041a57e405fe632954ea3b05d01cb9a8803b725c146b00feb94051b18f1edcd2252260fecb8804ba46788dd2bc036a60417327344436e1ca01e95fa3b043dcea01d4c86015f3014a8bb036dd8a0100b7624042dd8820176300ba723043a4029d88010e96e93792e16fb3fb01ead0f120da7e85244bc4a647e2ea4682f06c7e18e8bd0b918f9d67866263813b1a50e15a64361a213a0db8628043bc5b807a9448a8000017c17b276d4a147743f2f372500fea940436e54a010db953804ffea6549056a43a10fe95439072e7a9ac10765218040194c9010753208041d50ca010db96580659690ec1fa432090406f37aa2000000fc11fa726468 0x100da76404369d0e012ac4ed4a7ca7e95b057ca9ee1528172d2770feca68043698c2015b5a6c543a04227c6a66a013613502952e4ac10da5438076bfa5681dafec5a058c7153a4ac10159e992e0ec10da7648043f699201dafeb7a04056a0e75686e4060fce91bb9189aa1ab04cc36e0ca01015a0395599b88183d3a26ec43a6786720db84280449807100a54f000eb95305afc6141982cc18647ff354a4e9403aa54417b672800ea655042cc2dd8f42f02e1e965a42b04391f00183c0be6bf5a35310e637f6e90e86e31e62300eb6314e10ec5bb01ea9bf81f803b654c12a22a3182f018715ad37336f2a10a50a60b7621804aadfa029d8baeb218a810a77a10feba2805db9282e9ba56c101e901e8d881889f418dad1be01e1389b0a8060e5fd002ea60c17bb5274fd37907a06300da95105ea818c191eb018240a80b77ee73606607a0670686324624224203e652e0ad5f406a1c1a41acb0ba259a8a4380b00706a40b107c06d001832060e1bd76ffa56810fe954804ddbfe97a05875b277709e01d01e8cf0d901881d818c1902c4aa95d10f8ff8ff0fe8f88f814a8ea8289fb94893e0dd1e9803b2a5815f15ef3f100ca3250418df9ad97292c1064102cc36d50a01662b54ca3b050bc29c19d9ec2a01cc19002419c29c196e5b28ec1063549632a041819c8006808034201ddc90a627f)) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x1062a418e829f8c8a465bf0db7648043ac036e5d01061bc183b060df2eba5ec100ba98104ce5e95dfc28d6cc6b419221e13216b127a30b002dd90e010b643280568002d951017807722f1062e4187c76c062cc5c56a04edd73c5ae2f816300b6534056dcfec7fdd95ea459002dd90817685b41a21a00018a30765bb138737062c8fe5d8d6dc589d9c18ed5b9735062c0fd5cfcfa5785a063e9aa52ccd1fd7b77a73c02618d411401cc84c16f76fb00763260468468d1c05f401d9090172576b5af2f117b2ea5b117d00cac1c56d84cc18e85b4730062acfc1ce8f916f081f87a21bc7b2732062b4fd1cf888002ea14c10a8521804cad6c04edcd88e5d80fa0bd9690bac0214c84116b42ddba56c100b76470420e52e022a5a90632bb2bf2b03a14e11b313a6711b40018785b012d72c0629cfb9ce16b04ddcf16d82d9486011f17ab3058579c18e15ad72906290fa5cccef5dec6d4026191410639802e18c8172f2321f7317a579cab8b1fa5eb0654308046a7db85a04de42bc22a54e116666b1ae011885af2d7a52c1fe943090405a71245a5721061f0f85cac64790a75218048956d8ab1ad9ac1d6e10a8116401ce04dcadd6e90d8b8005a16fd061e168c481bfc187a3e172b57f12a72522873972f73f3bd7271ed000004f051d11e803729c411bd0da760804369d86010da753804369d8e01 0x419341b2063d56f0485df018f743e7a81a77a22a5064c90e9e910b96e99061986a1f898997c17a089c49036e1920163b32047932f0790b8325cbfe98a05ee8fb08e81ff6bf2d68156f0ab2fb0aa0025b65ba776063c50d9e815061886903d059c01783711695fb43b77176f0f31271683a5775001868105dcdc05a018f9062d018ac062a8187a5be43a061b1ef9dc178018f30b757e0f31263ee0b8061c018283a40db865805b95dcf2e3a9ac10f216c77c4e04340f50f317a0018f2083e17f579d6d56c5dcddc418ee063b10d50c42dddfddec5f898507791b0060f45fc9f1bcc1a0aaccb8ac9d952bc036b062e818b8062d018b27aa3a27a4328063acb1436d159f883ed2632238061b0186850db02d819285fc32a3b64e21fa0680dc764805fedbac7b47ac7b007a80cc9c18ef2418b27a2063a58816d11b85c41cddc97905e50c9df05ede8021a77f02361a91a8728363018a52ad295d84cbcca801c18b67a27a624cf44e036dd96011c36dd86012d7b13892f17816e12a13f11a9ba07e1cf8accc814a9ac0c9dbe8b883d18a0bd8036e15010db753804494032dd5411af0060c4c836dd8e011938d1f578cb84be9ca40062a1de018bf062b9de8dd818a6062b03bc6061d01860060f002e9d8c11ccfc1a17bd6e569568c5c3b2fe62c13647aa1700ec1ef1330018a5775062f0dcc18a3) (cond (Nat.blt j 14) 0x1061d018627ec00b87220418d1d42815a419a1ecb943904d00cb85504187906194183500b85220402e1508100b9532048f952e18a8173d53f7313b83304316e10da62080450d8e0dbddf9e888a69ae0ca8100fb06ec3c8406a0f3372dafec7a0403ea1b95f83322692ec7c3c0029d90812c3c003e81b75f4064bd1d1ef81cc18a01e206546a060d16065d0196c46806481fb17d8785ff18a99802e402e9d801580150c9011fa3836d5060125c52f52323eecb932905cb84e993ad283b58ecb520904d918b6992e4ec10a764080439d92148281dafcb7a04c8c39a9b6e168100ef46b17a51a5ecc1a018751b7065850f403b2e0c16455ea0ee2702787fa1e723472a0740db521807affa628122f6ec53e53c27933a00ee46a1795195ebc19018711b3064f50e5600b7653047143a89b09d03d5489fd878c8c1c9843386224a43392e6768772cb5e93b05dad4ca81008a54dd38db9c03b41a35e04607aa7c186c1ae450d8182000b873204193f064dd0cc18eb7b75e11ac7e75f562b0a408a4f122c6fd1290bc1d73342f75fd33233300f2ca125064d98a97d17b17897816f90d1e81df847ec063ec18f9151890f819387ac7a81ab43275f99e98186a1ac2a9253c08adbf04a02f436e18e0114ca58fcc911f4ccc21e51e413a2fd54c80bd402474ee6fa21781df0d43200cb97505fa402e5d081 0x4025d9441004067a800c8ec0086dc00648dd781801848c90ac88c19b4065bc19356b96794f50f30649c6b8192b225512ddebc5f035d48601448d86bc80678c8b492ca4781c7a861e86aa0ed8748040361d0811e24e80fed74807b7f2e28101969b425064848b019691fd673308c46a88a12c4193f35dec6a55e418254ef1bb062b48b9fd5fa469068c06818fc657588ad0901920345d47f13b99c8b230fa6542904192d1a60659c6a037259601ec9fa6b048932e7e9ac16b84ac1b7066a419a30608078436150e0146b403b61c6015b27665680ed543807b7f2d681edfca5a046f9cfc0063c8d30e3d02213fa063d929819340db972805dbc5f55ac036e54811697f81f04e21ae064e06b0192217b668061999999c0193c7b47a87b07a67a25a2062a93d068037250a01cb9fa4b046e3b27e92c11f8066b141f77eb1e31b40d86538046c43b594e01d8ec96a045b3b7f2da810fed878040147004063d800c1925002065ac0065a1fbd8cd2b4fac032e95417ea00197c07007e065a090b9542804026151c1105c98e52acdddfd5e843579231ecb843904012f07400406b1eb3e4074076542804196c0649d8c52b418bf12a1e512ba9654390478079400658040989c30079cf806e019244aa062f059459878c6f801ed2ee1ee7eb4a71f07f1001951064f41cd03f61e5065e99b98891e128818ee)))) (cond (Nat.blt j 22) (cond (Nat.blt j 18) (cond (Nat.blt j 16) 0x1064c425b36418e13e442e060bd16800a107507a736475065f01920562cba53290402a54d810a9321805db42064a442107e700281592e9b24ec167d54197d5fb001bc1b01d01a200720780790a4063e94f0197600a84120418f772f065a4192500a86220418192a54e8164a853a0418241a77590624b023836d4a40a45bc0657fa7b2664841920b04198007506a0bd07e06972a469009542504a241d8c86010063212051b4ff940b8621804ecd6d14914b8bec18b059d8145325386ddaa14e81063ec196b7b95dd09e7f37ab63d7c180064a321a05068c82817400610b4075009532104a1018ea062aa92e18e813ac008632504fd5fd8006806b06907106e06400a6530041926064894b8029d944166700a7653051e402e9d50106594fc1fe4032e9d417f05301e426646d4a80018930aa5829d9541adf7356f743e3f800a6323058ea18a8152f3a27ed2ea0639c187f1e00d76218072ea10a414ff52552b4f14fb74a853a0418e843ecba543905caf2e14ca4100a86400699324ec1ecaf98b06e9324ec176db85a075fb29a81064c11b802950481061579ba3c92b05ed9db9881506482c10764108040101e16a86b95b040101871003061c800d24f700451498014186b00d0724f200f07026a00f0618003c1b93f40393d80359ec0319f002da9c029ab8025b8c021bf801dca401819e5 (cond (Nat.blt j 17) 0x106c8c02550cc10a75428053f16d96f16e02a150a010678c1a3b060b4707c2f706a00986250418a05e0602d4e4f4067a16c15f32e9042417a100a8416043067c802a084016f56fb0ba1800f8008543306eb210a81bac942a05df5be5097fb24c2412000e90ed0e2069bc4c84bc2f83cd384191c8d96818e92c1d90ca010064324057fc18b90064212051cc99c2a439d886014285b35f30649539d69ddaa152816a07fe062f818e20af854c93b05ba5dbb2168106793b23e4ec1bac832a0400e31280e969be4c7750ca1969c29d0ca01063f909508400af0e70698c2c8499a4250a864280418ae3ff1ed7018fc062a802a108815ed066c400be1201230bb0b00e47706f41dbc855a2064e818fa4bb48ff4600a7433051990c83a98ca013ee06199bd98a158117f0062f92064f82dd4ca013af5a55312bb0019720658802990c410c9002f82d41c52c10b400b70ac068e42a0193300ba84505bb02e58ca0100986370418b007864a832a059a6ea324ec1062b0007f0b10f60ae0a26e56e70a863280402190c41761375062c52c43cba8439041d55c818a8064d99901c800ef0f20aa07f0b3373063a52a8fb10d8fc018376e73bf2b374b862a05f81398192e4b800fec95055d4dfcaad48400a647e278473004321204fe9cec1d9086010800ad0ec07907807d4002a55081064d2a2e55281 0x40063c018a876077e5cc6950281431920b041a68bac943a04013d1621721ae06d00543210586290618c197500a85420402a15101067d439c3a002a14d810e80a83218051063c53c0b901fd8cc4802818c57b419eb62b0a756500a87400419fe067b80190c84106cd44a592a14a81060d0183a063e81d90c20107643180456700689002a10c8143a521a0610e482c11c50150e482c1954310907fb248241076310806e9724ac163a521a040125102f00218c9c10688802a18c010b60eb6b3005d84cc4c04984b44dc4e85e44d15065c14c51ccff92f41b39378062f9db0187e063a8ce90855b819f40aa300215094128193d00632100401d8c54147d5393c19e55fb331573fec86590403fb2141b4c862a05df026624a506e7620d1818d98c818e06b6004c018b7063ecee419036d086013bd0086425058c401204a64b73f857c004a04945ac5b84bc3ec4a549819654684b2062cccbd58c1fdd84183936d062fca1720b75428040150c941008542004fd00210c94157b5773254b25ef00854030419b8060c1cee18a81a7b843a05dae10e81529476737003f03f83b85885944983c93d1ed141691c01950801201b28060061ac5064ed3f10f92a03e9d8a014e6062a15b1ec0c9003fb25c173932a060cd5bc2e150a01003dc5801abe0e90ec069f44f4484f1641654ef7af337063941d508201)) (cond (Nat.blt j 20) (cond (Nat.blt j 19) 0x43594860167c06aa01b74061062e028d791ac01a7400a864204be0d5bc062f54ea10a8100a75300419b3ba7c93b056a01b2c068e8029508c1688062fe95324ec15af061e03b5d920100d764204ae5ab978bb7f2de811a90fed648075bb29681006f06c48886d06e818aacbaf98b04bb818cec035d50e010a0063d81b2ea324ac1b54c92b041a7e43a821a075fb2d681064f92dd7c07bd536e0a811ed00706580021cf401dd88019d9c01418ee004064fc00c1bab00206eb001f51ac06dcc5f86d86842c41f531f95705b41fa065e99d02b01a7c00a7622044d019390e763515c85daa10e81ec9432906ea3252c1001b2d1a71791b15ba17c078396bd9bc1a77130064d45a99958ec2d81a63515ac90ac22e97252c100dc9450418b3061af727f92c106399eb1ce01960ba8c42b0402a0848113100e4325041aa37ab6e31c01751a01721aa17a0711d6a19a01a70129064b858d8f81a3c6620ae0654208041bac063c429002a5518163a542a044b019a906694ca9506816be069d14062a9e99e82eb24ca81069f4016f17a1741a116c1a406b63c061a1306543180429950e014f84b553b660065a8025508c163b069062f41a67068cc010c8441067b0021949c100a8632041922137628632cba542904183976a543a0402950c81120068dc0298c84116e9324ac113e63a421a041a6c64c6908281 0x419b56790feda68059d99b03b5d0e0174db92a04022e6773bcec8f95b0419ae3f1d3a4ac10028828d2e42a108601335067fdd9402211fe06ec82841ec1e48b08b48a4d6286f406ae0198cf41c22069d1e89bb82b97c04e9da950a8100a5424041c37065b819f8067d019f2067c0ac01aa0065f01a7c6ee0a7541804029d498106382dd7252c100a7212057f81b28068c84eeeb1d0a815fa729063ec371d4e012f5c75e94b059a76ffb1e81ec8f94b0401f206e988848801bc7d57f1ba01aac68cc5dd8b068b17d425e4067b819ea07b07906b81b007f48807c41ba52291ff1f42656e10ba2818fb0a749af57edb9c1aab64cc019418ed0ad0085423042dd50e0106406ea478402e9d5c13f1069c81ce10e486c10d53724a810632320652334fb0098c7b8197f0639c180197b065e59ed8d53ebb7ee968163023054db92a0401fe0661f71e806df07ac1ac7e07d88808f07a87d096b45f26be06a890327764cba932905addb5ed7bb062b46ec5b0029d508106ba1ae0c06cf01a6a066b9daa10a813019e15b71578018a90d764180524cbad92a4c6816bf5f34c6ed467757fb24c6413c07c79019ef067b4316201e1e31ee06373c764062f85845067e819ee5e654a832a05daa0ca8106290b069803e40329d541006f01b706991bf1ec1eb1ea1f42301be1e86ac062c01941abe00a85220419a3) (cond (Nat.blt j 21) 0x403594d0106ca8194c420120186f26a2459419fd067ec19f97376ff00fca95042e02e42efb7f29e81009a01bfc26b2772a02bc2998c192c66b065b19c9cf81b2221ce81bbe36f764678738221534068c019e05eb0b03a7077641ac1a41a640043216041b251f713213306eb7fb20ca41ba4c83b041b6f1fb226101869067a419f50043102044f898d92948681009881bf627127a2b6064984665065999b1ce01afc64a753a05ccc1bb736873d67107006bfc7c42a4e819294c681148fc1b6c1fa23d138009b82f49883882e89a8188193b06e06bf59a5cd41ab57bb7bd071a1cbc1c7c069bc1a6d069a41a67069ac1a731e0ba5c93b042a14ca010a006784bc41ae100a5312041abc72e0a700a7316055ec029c8401b75c93b041b690db754806eb1cca811a66ab7a51a563e06463c008e49948d81bea2ae15981cb01af007e3757260651d95c1a32064c81c3a06cf81bba7ba064f019601836a152011a00bbfc94329041ab819a89c98182c3c029d51010679da8d9e55dcf40054192e0610ef57d06ad9c90023406f949808c4aa58edc9c1aeb079070d4193777737072106000a8546053441a2c064b01aa606ce01bb4064e98b13b85ec1bfd2e406ad0029d848106abdc86e9f252c106098369d520157100a74320419e006c82eb215281bac754a05ac0371d0e011c36dd0e01b74c92b0419b7 0x10ed7638043a35fb29681a54c92b04012c1322b27827a506de59d1fcc1aab06a9c3ac4d802bc7f406699b8db91ba41aae004c04bcac0aecaf44a4b94b88ae1c3e356627f186984066d4a8c1b6700a654005e881b6a2766ef289e01a7006e809e6eb2192817a76e43ad6ff00ab4b884b4aa9de9ba59dddb1dd89d5daa14a8177f069c41b731641a4062ac68c19bd00aac4acef9749de11341b7628688477e06e981b7206d880299084163a852a048fc5981a6e17706de85e401282bd2b51242b00076426049bd0e994a8174a652a059bc1b76431620b06eb21d28162a0669802b72af0fb2a320306ce5dd49a9b899b0025484c1066981a2e36c6ea00a80480ab49f4ad43e83e4ecc6c5db402a14c8106da84e0bcba6429048d01b6516c6ba136767065bc19e513e0095203059ad0c5482c100aa0ab4a9c3ecac03d49e070076324057dc02194dc1067e819f80a65318058ec35d8c60176a00a762305cd5cfc1b2d1322230659c2ed8065ec1b7f164139270138066f400f5065d0216074ea00271070949d0a801ba72a90ef0a006cbd367422176106267b76706cac2e4ec19b17d0193522a2803b720c10c19f4449bc2b5cf16e0196e853c92b049a019b906de48a4894026e070889c49f4a989dd067173e67876406ca19a489d4e81a36064c8c81db02d8eb41f5f07106f069a88065c0358c8601))) (cond (Nat.blt j 26) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x154a763a05e07c64d763a069db616c106ad418ef071844d0f3ef79fa5bf44f4b944f84fc02ef2fc2fe16a16716816c3242f772d16f07b076600190c801064cd9b99adeec9ed6501d20340324c9412e306dd880075213041ab106aac1aad201846e01cb60698ca06e8ee9b246c12b500a621005f8c1bf73e972cbac752a05ce91ff71fe56c10e4069c5b9c3cb1dba4ac100598bcc1c81b598c9cce3051bd7261be7b906eb402e513e1652fa2ed071070e9b901c2a7b206aa81aa406a99a0dc852805b842e9d8e012ad7bc3e27340ed0bf00b88588bc4bdcba8bbc1b81a419272d989ebc19f3069bc1a6d7ab0708ce00d763206935d8e81edfc87a043fb58e010feda4805db9ca048436a14a0106a84013b13a2bb1342e806706253bcba832905a062e5be86d5eb41ba100ae4ba04e4bb84d019418018fe09ac4197a062a88ed8e52d9e999f06bc18ded0a84191e881b6c7ac175066d068caa41b702af072e01a3a06f801ec1dc9b01be22b52702b30688002b81382b52e32ed1320647de94921eac1bb306dfc5d19e85c088019bf1da9c1a29085ac6b8189ddde85fc45c419a91781752b217706f8402b413732b3282e02b62e22b72ec7a42018c77aa06df99e47fc19be19a9819b0129625070a8ed9ec1b90ab1e3c1a7c16f062d86bc21ae069981a647a07640c02eb066bc4a01b71775 0x43b6986010668c1a23062969b6e0e8106aa1ce6550c8241b83c92b05860c8281001c700631bd0623b136836936a06733e3cb898b430b8521805c89ef508c036333e33c069a037ac43a301a26b85c92b050841a6b064e40071b06e5e3ad3651b633c063060366336073a8d906cdf5ea06998b2be6294747e00db621807fb214a415f1216cd0d9bec1bfc7bc6b700ba753042dd4860106a818b1ad9af42a190e010db6438051bedb215281068e59e81a2b72106cac1b23b6c842a044f000718d654d94cdc6a4cf41a3d6ab00edc9304ad0182806fc8fd02069801a76064b02cdafd89801ae3a233a33b6133633353a31a832f33958182706fc4fcc1bbf068edaa57f91a5ed47081ab7064b5884192b6716fd6be34a6bc6bd069fc03a03363a21aa36237e48ce869c6b4ce1576d068e9bbd1e81826daecb7a043b698e017e4006321605a9ed4f24ac100cb92304f89db41b01bb93f2074941beb6a35b900e94250418345b006c81bd85ec86a7743b92b045a64b92b05acc1a76a6db54a05acc18a96b473b521a0401ccbdce8029d9181067d9aa1badaa40a4db63a06936d4e815a20628c0081b7c00333137066a00636c72700506d940101b6e00306df40081ba200bd85d8c94c84bccc8ccacd9cbd4bfc59df8c2881f4193b6737dbe40150c8016ed1c1cae06fd01bb07b400da850044dd52a18e81) (cond (Nat.blt j 25) 0x100ec88882bcea9ea9dfc1a6a06ec81bac066b90c99063b1d770ca811f30ed75480401ff1fe3a13a43a73b9074d4ec4884e94fe4eacfd42a4ebc2ac1a1d9d5c99060701f5d7e443e0da6218051b92fc36e14e010db854804de11f00372e0414b5064842a18c6014af072e01a72069e8a06ff01d13f01a600de88f06988ed45c29d6e4ac100fc8ea4290fb8ea07dc28c1d818fe06ed01aa477d627069f84b13a69d6e52c11ee1426a81f21f076b06dd41b6d2869c00a63a40a43a61f50a337e3bb6be62c100da854053c13bdda01b7206da862000a30a13a31f20a037b336bb216816a34ee293b5d981b7006da041803ab3a23a11f007e37907c0a1061bd1cedd724ac14793ab068d8506eb01a7c7755751241e976406db81b66a6b842a0437210a01cb8f94b045f45199f8037c1ec07937407707c7747692ba06df01b763fc0dc8328072e3e4ec12baedfcbaa075fb21681679001d0de0ddc4c918c1a2f76f001c0e80ef12d84e9194a06190180006f075e819ab064fc7001b81a7a06ac0193e066a86001c7b06e1e83bc37337437507236936b06d68bb58e1fa4408f069e41aaf064f419a9140071e81b4eecdc8dccdd01c4da078478879c1b0da8b72a0699818e20698ae1724ec1064d41b7776f068ddcec18e960bad8d9f9d0c436e18601075c8196873b4a94b01340a7610805cef69fa56c1 0x6936e0e817eb12606b84183b22f76db52a044b402393ef3ec2600ea3e80e63f206e95f81aa41aa14f30688c1b7f6626a84e4760060c50ee14a8106b90b806ec1cae67fb4c852a0418f32e2008e01cf00e323d4313e80e73ea23a3ba075b8388fa4394fc90b8ef8f902bcd89ab41cf606ae9ff53e018640a60a17de813b41abc064e01d92201a7e47353a7b472f19ef5f99f89ec4186206cc9385ccc18b6734071b82c9d2d4868174b861a0402e1d081441c819b1061cc1b630b2064fe9b6d4e81008cc8e0f802f93ac1be306efc1bbd064859999b12f01c6d060a6db20ca81322001ce90bc0bb42a3e23e30e03b30759cf842f88c48d82f48b877b9069e4b06f07a613982a0ceda981ab16637ae76466506f841bbd2ff060ec18ff0db72180598dd6e0ca81a7b832a041c304f70da721806df20ca816f7063e000738c2d82d4ee4eb41d610b83bb4213e515fd41a41d1dcc193106abc288cd49ec0190c8c106f998d4bfdee018bc4eb636a6b843a05cf0ae41ab506e9d3b29ad50e8177c27e06a981af41ff221223061a1ae402273b93a93b33ad074f48a42c4ee0edc8982d0ebc1941c1dbc192d392f1fb01ce506aa55e81a11dcc4664e82819018490eda768043b6992011a24e946006af41abf4ee58406f841ab17aa6f206aac1aa377906e8c1b7b066cd7062d5975db42a047d83b5d4e01)) (cond (Nat.blt j 28) (cond (Nat.blt j 27) 0x1061f07b41bb66b11f34c5dc1ba6507bc1870a7db54a05cdc7b5d36d4a812621ee009b41d270fa4683ff4204210fe3f527426e3f70f92c97ec7be064dc1ae519fa423ae065dc2d5ff41ae9067841bf1060b0398de5b9018750b0605d01ba3142d0e0b6067e42dc2c4046826c074983e519cff8ffd0803f4fd09b49cc3ec3e0fecfd8a7bd06ba0193606b9057e8067801bf0060ac394de1b8c18744ba5c1bb26ad1ef17306e881ba406bca98ee4ac153f7b53d8e1086810e72e9b6e1281009a03e01d220f44633fa3fc0f926c3fb26f0f73f70f54c1bb411fbdae0384dd1afc67b913f6a2061d82e01bae6717e37f806bb98ee14a814ed072cc183fb6c852a047a40267073fc3c83c5180fe0fe43d8fecfdcfbc9b03d09903401bb10be3716bc06b9c1a31173065b419670708c1bfd7ef679066ec1aaf67b0a7061c59b9de98071a4cd6df214a81009941cfd0f00ef43e3f53f63f70f43f93ee075ec3cc9a899cfb4e06ebc2f0dbdae81ae506aac3068bcd945c4d88d98196567d06fec1871066e42cc29530db8528040073ed0f0fccfd03c898c3c03b4fd499c9843b8fa4fc0ff4fac9a0c16806ddc1aa94fb67eb84c92b041bac2f82e400b8540041c7f06e8def558c1cff06b8d1f01ba50b836b6b61c1db66a00619f2e3e56c1061a87852c13a76bb21e81648321a041ae8062f1a0a57630a3 0x1239069801bfc012c4595d164785852b44d56c81b351790dc8548041c2006d8a9ad486817a25b1b5dc92a0418fe6390af2addaecb5a0402b2584f58070f01c623a20e800ac0ac52ad1850f98444f90e4182506cbee4f24ac116900c94250418a51fa2018f9a7dc94a041c1deddd02a88add3724a814e8102060a81b3506ce48a08adf808a41b89fc043a2ac4504d0d01876070d81c62070f018325b21f675dc93a043889f42b003cd2aa00f953505ba41c330609802aa4384351321311354302a6061f838c1a320677fc06c982ac28d5e96a87f81b6e06da81aeea75c92b055fc3699020107e083c85068b81bea011fca944c892c61c4f848e9ae14a817b706fba15324ac143e0b80b106cbc02a212c42a2a71321c3084ad6901ae807d13b0e2063067d82e81c387337ff06ca8c5763cd3801d0b9dcc01d0e818ee006072cc0141ce00040738c00c1cee002075940074c89e44a50b10ad0a91cc9e0ff04949fd0884904a848c3c41af03a46ef06306ef85fc1bae583b1fa41e200658947f706c891077bdae418a07f46c18a41fb067b01bfc302d41a246436e10e011c0369d801843c92b041c95ac2be9d324ac17270d74218075fb21281009c41d2b0fe46c4234244251223f50fd2722783fb42015c291f41bb506ba5fb419e500b542504e7e1064e81bf40e4077e0c7ef06be83a4df1b9c1de7) (cond (Nat.blt j 29) 0x41cafa75b93b04187a26806ce804eb2f0301e0917e47e4a22f14a10639c4b01a6b070841db70709c600b932504193a0b20ec16b26d52ba6b943a046d818b7a7db94a042061cc1c7c072a818c187606cd802139cbb01c81b41c01c2300b9425041bfc06dc81ca20ea061a5d76e5281063ac1b733a80fd7438041c6c2697b0011ac1c11ed1e8b9c1b85cc5d0446f06a00da8640419340a652080418ac061f418731bc1f01ec071f46e0183636106fdc18b5062dc18b95371b006dc46b5fb004784772e406b0672ea17006c17106d46e47346c4a0096e41932062ac187c061c8f8c6ec1c30070a81c7c1b76eb060d46a02b04b499c192c0a7062f02a14d95bc1b7006591facae02a86bc04bf2e506c2e72e20682e417206b46d1702ea47616f0660671715c37250e0117db94c92b045843988079f801d084c1071901c60070e81c38a6b742a041a330f30f4065dc183b06f8c1973b84c93b043d09c03901a363a4071f0186506d987d158430bb5b10ee0ea0d7541804046b065064a0281eac8ec9a1d77252812af0bb00af12d91ac59d1cd1b91b12d4b841891b45a45992c85ad1d8d303361731061ecb061841b62081b224f706d996f82e1f844d8187c064e818e6565011a8b805952d11ad1b11b45a85a0598ae4b2bb3fa628172f060b81b380da643805bb418e30f406edc36984201060d42127 0x1004084f4010298372186010031a964de000d2d06a0e880081de4012a131a5063c44d81a75082f4b1761350618802fa2f9553d06906a81ec1fc1e81f46981c2a00fcb95041c2f38a070ac3d17ec4c41b3f7aa064ac606dfc1caf5ea061d848c192d06e8435d50a0100d7544043a9d0e01071e028a9d2e4ac1005f929468129179819fa061e435d4ca01)))))

theorem ok : empty (outer blk 30 700 31 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_case1Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 30 700 31 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1436 : CC8.value h 1436 = h 5 9 12 := CC8.value_turn h 5 9 12
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2749 : CC8.value h 2749 = h 10 11 13 := CC8.value_turn h 10 11 13
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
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
        exists_eq_left, v18, v564]
      cases h 0 1 2 <;> cases h 2 3 4 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18]
      cases h 0 1 2 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400]
      cases h 5 7 8 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1436]
      cases h 5 9 12 <;> cases h 10 11 13 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2749]
      cases h 5 9 12 <;> cases h 10 11 13 <;> decide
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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,false),(3038,false)],[(3021,true)],[(18,false),(564,false)],[(18,false)],[(1400,false)],[(1436,false),(2749,false)],[(1436,true)]]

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
  (cond (Nat.blt j 15) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x1004e03fb25601004d83f725601004dc372d9601004d43f72d201004cc372dd201004c4372d9201004bc372d5201004a837255201004ac3f72ce01004a4372dce010049c372d8e0100494372d4e010048037254e0100484372d0e01003f032550e01002bc3f25ca01002b43b25ca01003e4372d8a01003d037254a01003d4372d0a0100294325cca01003b83254ca01003bc372d860100500fedc10400eb00fdcb40400e90e800edcb40401403b7284100500feba50400bf0e200edba50400bd0e000edba30400c03b2e941002e42f40372e881002e803b6e4c1002e003b6e14100194032a60c10018c032a6041002c803b6dcc1002c40372dd81002bc0372dc81002a4036e9d4101d00cb9760406c032e5cc1001d002a61d41001c802a61cc100500a986504006b00b876104006906c009876504007a00dc95404007800cb95304007600ca95304007400ca9510402c03a6144100907000c98550401c02a6154100706c00c97550403802e1d44100c600261d54100a580261d4c100190032594010060087651040400261d14100000033c100875430402c0261cd4100900987270401c0261c94100000003c10087623040000001f040261c54100c00721030402801c8404100800421030401801084041004003210504000000bf0400c840410000003bc100000df040000009f04000023c1 (cond (Nat.blt j 2) 0x7b6ea4241008c08f2a61d4241008dc8ea61d942410068fb7250241008a88da61d50241005ffb724c241008caa61cc241008b48c261d8c2410078e6190c241007d66150c241005d7b7248241008948a261d88241007e889a61d48241006e661908241005b7b724424100882a61c4241006ce6190424100796614c42410089ffa88424100897f28842410088fb288424100887fa484241007ffb2484241007f7fa084241007eea6084241007e6a5c84241007dc7aa61c84241007d72d884241007cc5ee61884241007c7a9484241007bfe5484241007b7a5484241007aea5484241007a4696614842410079e9948424100797f90842410078fb108424100787ad084241006ff2d084241006f7e9084241006efa9084241006e729084241006dfe5084241006d7a5084241006cf25084241006c6a5084241006be61084241006b65d084241006ae99084241006a6550842410069d9508424100697f8c842410068fe8c8424100687a8c84241005ff28c84241005f7e4c84241005efa4c84241005e724c84241005dea4c84241005d660c84241005ce1cc84241005c698c84241005be94c84241005b654c84241005afd0c84241005a790c842410059e90c842410059650c842410058d50c842410059c3f72e20100594372e62010058c3f72de0100584372e1e01004fc3f72da01004f4372dda01 0x40375321650b040373216540a040371216530a04036f216430a04036d321540b04036b421530b04036b36efedba9904036936cedba96904036736aedba95904032a2a7eda8759040328334fe98759040326332ed98759040324330fa9875904032232eea98759040277edc865904033cedb8659040279eda8659040338edb7659040321324f9876590402ff322e98765904032f332edba9490402fb2fea98764904032b32eedba54904026beda85490402ec2f8a98754904026dcba65490402a9a9865490402ef2f298765490402ff322edba9390402eb2eea987639040237edc85390402fcedb8539040239eda85390402ba2e6a9875390402e12e4987653904022dedca4390402ef2f2edba439040229edc94390402bca9874390402b72ba98764390402a1a9854390402aa2b698754390402e32e6edba9290401fdedc86290402ad2b0a9876290401f9edc85290401fdeda852904027e2aaa98752904023da9865290402a32a698765290401efedca429040237a98642904027d2a098764290401e9edc54290401ededa5429040263a98542904026c2789875429040276a987329040229a98632904023ba985329040264270987532904026e98743290402219864329040233985432904023c875432904023a266a987519040261264987651904022b9854319040260987421904026d270)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x61da552c100f9f727a8ec1012b36e7a8ec100f8f72ba4ec1012952a36eba4ec10129b6dfa4ec100ef772b90ec100eef72790ec1012836fa54e81011f2a3254e81011aa61e98ec1011a261e94ec10119a61e90ec1011851921da54ec10118a1d254ec100fd619254ec1010ed0fa1da50ec1010c10f21d650ec1010ddda150e81011ab6e3a4ac10119ae3254a8101192a3254a810118adf254a81011829f254a81010fa9b254a81010a61daa4ac1010aa61e90ac1010a261e8cac10108d09a1da54ac1010921d254ac100ede19254ac1010821ce54ac100ece18e54ac100fe4ff21da50ac100fea1ce50ac100eb618e50ac100fccfda1da4cac100fd21d24cac100e9e1924cac100fc21e594a8100fba1e590a8100fb21e58ca8100f9dda150a8100f95da14ca8100f8dda10ca8100f9261e886c100efcf8a1da486c100f821d2486c100dce192486c100e96152486c100dbe18e486c100e8614e486c100eda1e58868100ec5da14868100ebdda10868100ef6086a42c100eed886a42c100ee5486a42c100edd086a42c100ed4c86a42c100ece086502c100ec4c86502c100ebe0864c2c100eb54864c2c100ead0864c2c100de4df21da482c100e9d086482c100e95086442c100e8d886142c100e848615028100dfc8614c28100df48610c28100decc85d42c100de485d5028100ddd085942c1 0x1dbae98b04056f5e0dbec98a0405bedbeca7a04056f5bcdbec97a0405badbec87a0405b8dbea87a0405b6edbfa6b04057f5a2987fa6b04057d87fe96a0404e9dc9ea6b0405aedb9ea6b0404e5dc8ea6b0405aadb8ea6b0405a8db7ea6b040571d87ea6b04056f572987ea6b0405a2dbeca6a04056b56e987ba6b04057edb8ea5b0404b5dcae95b04057757adbae95b0404b1dc8e95b040576db8e95b0404b3da8e95b0404abdc7e95b040570db7e95b0404adda7e95b04056cdb6e95b04056adb7e85b040568db6e85b040564566dbec95a0405624a5baec95a040560d8ec95a04053eb8ec95a04053cd7ec95a04053a4fe87ec95a040538a6ec95a040538dbe965a040534b8dc95a040532b7dc95a0405304f487dc95a04052e76dc95a0404f087db95a04052a4eeb87c95b0405284eca87c95b040526b96c95b040524b86c95b040522a86c95b040520b76c95b0404fea76c95b0404fc4e9876c95b0404be87c965a0404bc4e8987ba5b0404e3876ba5b0404e1876b95b0404b687b965a0404bd876a95b0404b24be987a65b0404eeedbfa4b040425dc9ea4b0404eadb9ea4b040421dc6ea4b0403ffdcae94b0404e14e4dbae94b040421da8e94b0404e0db7e94b0404bedb6e94b0404bcdbe954a0404b8b8c954a0404b6a8c954a0404b4b7c954a0404b2b6c954a0404a0987a64b04047b47e) (cond (Nat.blt j 6) 0x10b7631804ebc7ac28c8bc29405b053416e7578933701aa00da98104dcc03f6a1010fd865804b0754208041fd9ac40fd87280510ef2f7ea654090401a330029951414e25f05ba2364b227200ea6450761ba92c1a964109043942e190601005f4ec57ac652b5350065425049292802f02dd48601b7c965a04052313d5312c000017c15e65e25b233e17800fca94043f2a520156a4680b87218048a4506ea96542907a9950a410fc9658042c804ab4a10fc9428045d005754f91330fdb878053503f2a62015f936732913f5e532107b0fdc878045a802ea1981502ea1ca012fc0fca8780500ba6548050f0032a18c10730ba7218042ea18a010fdca68043f729e011f143bca6e95b07b29d96410a7621804828c348a08886e8d906816492c0e40f3ae003fb29e010feca88055e448c00000fc1000004f043f6a1e013342f612a0680fda7680402ea1d810ba7618042e9d8a010ba7638042e9d92011fc1f61ec1b41ae338174180369d4c10ba75380473a033a0653218041950ca014b6014f403b69d4100da75704a0ba7548042b803a54d4100e9545050a11e91808d0190c8601075421804ceba550ca4136900ba854042e950e0100dab5d7a52c10654218050e005ed5f0edbfcab0405ebdbfecaa0405e9dbafe9b0405eaedbfa9b0405e55e8dbaec9b0405e6dbeca9a0404fddcae98b0405bf5e2 0x12ba0d0e89d8ecba550c241001942dd90a010b7421804e9800063210042dcc860100763130402dd8d01000372a0c16315b51ef0be00dba81056e16f17997c13810e0bb0b883bc3c01d1ad91890907f07e10d02fcaf03faa1e010da87380436a1d20106c00ea855041a0be8d528524520a86e95b045f45e6cf294a81b4ca52a06db294a8106e76c852a0590fdb328043f6d0a010db6208043f71da0126d2311a117b53f0b6532805746a57a43ab4c753a057691b402bc4280e070bb9acc2fc7b02bd0996a07a0fd10c8b896d8015084c140fad0a4037215411702ee738521a050dc1b064353fb2370efe954209043c09eadf150e8106b0b7310804c59082810019dd214868100b764404190c0b7410804184c6cd43f26b3ba54c8241b4c863a05058c8281ea86329040695e15f16997c2db215281b7c854a043f6d92010b64218045a90902dd90e01436521a042dd0c60143323f0b95330b30b4321807aa14ca41b4c853a040ea8542906a17a52c10bc4f300a2d2f8c0130a06673f33771a93710e90e70771874b320c24a4bd2c05e256417e56856c57000edc9704d941ec18403f728013c1f400001fc16633ef3731a533d0e50e31b507e36d0730ba8638042ea192014ad0b762180450ba852806db2a16814b40b6521804026812c3e23a63744ae648521a04a958e1486810b7641804014c84c1))) (cond (Nat.blt j 11) (cond (Nat.blt j 9) (cond (Nat.blt j 8) 0x52f0be1689d00e9525072dfa52c1cb7e95b04a1ad5250b743080451b34fa0b7543805597e550ca410ba85480418c046c1be0750ba874805cf578d7afaa3e52c10ba84280404681ba0710ba873805cf98857e42ea0ca01ea8f93b0403604641b41b60f24b252806d2764744e07340ed4481e063faa14a410ba861804ec02e1486010b76108047f986148281fe952090403635370db76180436dd920100db76404de8ea12f028436d90a0156700e942507217a4ac12a50b3b6ca42a06152a4ac13ad178010d0699d12f56c0e24f83aa5742b72be56c11afb7ca52a0436dc8601019f18a82f10819e98998897f88e049c2ec03f729010b906a0693861386ff4ab261602e03f6dda011aa06b06cfea865907faa14241ea8f95b044acedc2f0c9c1d95ac06745f82321215fc6260f76bc46643426e0f2438fea654904a1ad1b30f40b8653806a5950e41a9653290659690ec10754328041d4c86015eb01c66c5f022a0f95f46c80076525044a92f50ac9943a51ed5a43804f82dd50a01007521005ca2df2196810ee0e000dc863042ec03f72101019957a488c3c965ed5f10a41441240e842523f0e34290ba1380b865280436194a017221a30bb0ba0e93af002988e8f8806a74c36a1ca014d40ff12052e6e64be4b42280a70065210054c4ec43d7aa150241514d8bd8bc801cc85811ceb42dd8ca01 0x48bc8d969d5f436dd0e01b74c92b0435d0860100d7544075fb29281d7eca5a0690f24ac1a54c92b042e90c20122a5e007d07e0e001cf45dc70714e923b0f207f23523f2652fd0a207e0ba7608047d87e51b90a14c3fb2482415f52230b057b33b0ba7438043e69d324ac101ce13908d9ed03b482f40a32f60673e03ea3f017200eba93041addb5df4c847c0be53cd4841b003fb290100eca810403faa1410790751f422357256a1f3443eca85290586210a242d0a10a0015c039c372a1e014bd22f53916f0ba8538041c18880214c841fe85329045bbb2a0ca412a5ca7e85b04a8803729d011a10b75318041a0371d4e013ff5bb5755e30643108071d7a4ac164ba83a076ffb1e8112f013b87915892c08882e46ad7a04f87f0b8828c1d436dd8e0107507607f0db753804fb9680db13d8032dd5415bd5bb0db630807fa54ca411e7b54c92b04cca8e92b072a3a56c1482ea086016d6e54fedb150e810db543807153a0ac1dbfec5a0407722b40ab4a21f414df95f19f1cb0813024a17d5ba7362b82d3c1599cf0b812c93f87c8700db87404036e19010650700e73e05ae3b2dfa4ac1237243884a0fd418c012f0db7628056e47e45f41c4067672600ecb91044a403aea44100fea95051e47ac288f2af0fec87804aa92a01a4e90df8dd156be67c0fecb680402dd848100b7642072faa1e813b4) (cond (Nat.blt j 10) 0x5db2a1681fe94209050a75e94b071d7a52c1442b405fa005432705900b75440461e00ef45db021be3e20db9006311be1ed67f17d016f8f806effa550a41b6ca54a04bc801bb7a700feca5044a4fd801d90d810ad3bb2ef6bd543921b05db2952811686630fec768069d3a4ac1c74e92b0773fa9e810dc74380407a352f2a11bd06d1383613657b97e936d53f56d7ff0b70b243b435282b9ddc30af2ab2a90ec0e80e473d73326327200b7632042e96e0fb15d8ec82909a8bc838179838438849007a152d209f5ff4cfc4d89fc2c10a50cd0e46ec1ac2d48a199438d5ed7c54f55ac3c81fc3cc3f51b55d58ec03a4c9410f50ba3b637a2e4b7ca32a06df290a814a44a223e26626d5bc5be07d66df2a1681b7ca54a043d150ea4ac13ef01fd8ce04bd4989e02a50b10c9ec1f80d908cc6d09c93b14914d81a818d1fec932907fb250a41710076452a8fa0f89278e19bb9b988e50f95c2a1724ec10db7548046d08b75c92b0599c35d48601006b5394cc4c34394e8d59c3913fc9c44a02d54f48cc8ed6c56cc1c8eb75c94b04e15a910d835d50a01a85c94b075faa1681011a8ba84c92b075faa128101dadf9cca44813dc9a41e8fcc695507f7a17b13352244233fd513d5becaf98b04e0bb4366240a42b00bf3662620db7608051ecf4bb00db762043fb5da010b937753b0a95230ac0a8 0x1061b8183a5e642032a2f93b62adfa654290598c03b29981062a036e596010d854380763b19681cb9fa6b043fb61e010ed871804be13c9af953728a81b54ca2b043b550e01edfcb5a040060ddf950060b4ae0ae4187f5af1b8065431804bc4c805a03b2a1e0163700954230418a33bc0d75438048e8d2b200fec950429c1c0d90ba8a76ba85a04032a1541ca85429042f51bdadc3853bc1d8c4201831920b050c6482c10ba831806a3250e810003b2a5017fe2a922e5660ac0ad5260ae0ba0b40b6018a4ae15fcbc4ecc0329d5412ac2ae4be4624666aeec94329042882ccaf0af4057c2ee061b0eb08b18c87f1080694b2a91326300b722a2e863663414ae84c1c883d432f236009f007f46b81982ddaac057a2ec061a8ea88a98c07e8ff8ae18c84b83cc032a14c1005432505bf84ac6844b98b0898b905ac2904f429caf93f93a3b23e56c10b107fb7ec84a042ea10e01843c92b0407eb5732e517c00ba872049fd6c04b1cb8a99890a9401d0c8814797690ac1ad1ff53b5bf00cba93056817b1ef8b819161dcafe9b0480671f5738542a045068104c43f1467c3f23ec74a921a0489478d0594828100c8ccbc1901e800a95438050c4f0bb32d015a0ae85c43f97f16989f17e9ed911392b81a41221f65b65785e4060e0183000b7534045f51bd1a480f90b85438057c07b019508201)) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x4cd19a18a91808cd1a10f8df0e90032a1d813243a53360ab76133833936c32852f5614ed7a97a32af7f3a7c842a04d8cae8cf003b211413eb76d6b97732f133aa75c42b040063bc183b601a1eade9550a60628ccb818f562522e3773201bf0791bd0648018fc43514ad0d100250c94152e4e821ef9fa86fd2d828dbb9689682a324ca8117d0018ec065060e1ea120a306280cac8ac1d957a26223741ba00ca8430491bb063e0abdb955e5deddf5de56a51c51cdbe427bb7eb1bc0a001880dc818f02290744302af63e3346b217375ba42a0441244e7638542a041d8c8601017f0db8aa9788ab85841d1db6a16817611c7b84a43f0d875fb216811c007a061dcc897e4dac18e922206d4292f97356373fd0d76218053f94c1dd1dc0025084c10fc0dc943805c984ec1b9f81fb87a4ca83a0cf1aa214f24ac106197b23e52c11670feb76806dfb216810018bb062f4183d0609c025d51c1772007432504183d0098547052060a0f98ef8ce8fc03a1d0e0142727b7bd2f64818b1061fc187b061ad8a50c402a6114146e5fa062a9c88ce9da9dc0032995410d872180436e50a014fd37b4e173f73b0eca4380597729281b96ca4b072e7e92c17ad3478c78036194e010db6538043b594e01d8eca6a06d97292c133b7f2da8100182a060b1000edc9304eb4eacca4efcfdc4e49adeb4b981d950e01 0x1063cc4fc4d88f99a419212fb0fe6e9064f4bf4cd041221b12e30ff5af77b0018e4063c9138dd44f84d48f59a0192066c3be2752222fa0fd6e8734064f10c04008764104beccc8b809f3b2a196415681ae1f80fc77822d5ac0ff2e00018e142d063bce2cdc84ec4c88e99a4eec9c87fcbdc3e8dcceb1995cc421ad0fb12f293b47dc9e959c034a3716683ba3723ab47e3e22711fe064e818ee13a131239107f10b19901938478eca8509046a7b2a14e413662f55f22f75625a07a82ff2fc2fd2fe3206ae4ea52e3a23a4010a402615041ec85429044a6df721681dcfe98a04012676e4e45a42f80018e5063a418f932c063c5add9a528cdf0ca0cc0cc5e9c02e594013ea32800b7656040062a0ed0ba18b05365329064819998c1280be1f9018fa23d00b765406df72968143a3e6232239dcfea9a040062f819286f663826163412a3aa094f8ba4991dd1df8ce0ba98c89880062bc18ab062f44a4b95bed6bc3fa90a0100eba4705e8c18756656fd5ed6312674b97bb0b65428058d0e988f47a819267b41ec062f818ee4723616f60ba74280403a9d0410fb2231b23ae0e3009542705ead6edb36cca8e94b05290fd0fb85d08c42e150a0100dca95043819e8ad1cb9cf0d8c284b86d0f246c1743e92b04183a00b7436042e43f89853bdfd40063d01860746062c0e88e8018b40ab0639018a8333) (cond (Nat.blt j 14) 0x4ff5df59b4ae8a2402dd50c100b6540059f5085d6ea1281fe94329044c53f548c1f86c036d886011f0062913e9dae90e812760af062e58ee90a81007f06a1cedb955bdbd4ec8eccef9b9c18733bd001920064b81932065881b41a8ec4ec8cd819786a82b16a44e617a3eb13976c3fa23e4241717323b52793e1745ac8e8aed72e83a83387e4339447b11804e8d14ee4d8145ec7ac1787b62fe0dc764806a17a4ac12fa76ca52a057ec06a43f62ad23a5a25b2064a8192e064f9388ec5080cc9bc85d9a81bb14a002550d4111ec45e14c6a17a4ec1748532a0418633bd2b773512f01491ba0024c84c15e116a3bb0ba741804c81d0ea4ac10018f426d32a12d2a51e012e0b75418059ecfb4cb48bc4e1f857845a0d95ea69d7a4ac11e816a0dc7548040063f81922064c9d68e852d99e0fa8e94e88eedc88ec47ca7e95b04a808b4c13a2aa5a5229231065b85a59cdbcc18f93e70fc1f00dca76804ca29dba56c17bbdbfea7a04ca10f0bc876bc3b0060b8182822fca8e93b040063a9750ded9c8f909ec8a0df0ed5bf071352a55705a0224064e818f816413b263063f0192c4b01f24a83ec32012366e6ee063d019327b4220326232193dbfe98a0448d11b51b30f62253e153a4ec1b6dc85a0418232ed3ab00b764005ad8006394248f37666d3bf2762233773b06f71302a056b7af3377691fb 0x44063d02c21aa54e815b53e10764328057c80854a93b05bf12801b184e84f60ba53280428802950c4176e76c4074690fe0085422042e950a016a24e83150ea42c1b8ca42a041b9aa1ae9fdae1324ec1012f87062b02e90860155daea128176b854a047bc02a109c14e054a932a059cc7d819d6ac19005a457a4018a06e40db84280614ea42c14bc06201bad1bc4fe93209061aa4ca8162b3ab0169969192e8ca81b6ca32a0418fc01b951a4a97fa550e41fe95309061aa54a810095327042a550a015763a26226b6076421804066a0a94318042a50ca0140010c8441062e418b3062c4192357d061cd01c2fc57b7b8c943a0436e0ca014a9fe954090496ac200009540305991aa8e19298702152a42c16a810a14b4a47b03198806b343778196d74d066e5ec5cc5bbce3ee3ef6eb3732ee5216a13fa7a96e76af3e027f062e419e0066f0c006321304187e63e6a6062b818aa062a09fc2a54ca015a7e95f43b072a390ec12330d76328048904e13915c216a50e81b8ca32a042e14ca01b85c94b051e9e9836e0860163701e99b90f919d8f8c19aa4c19624802e9d48100a754305af93d018ac4e60b8621805d84fe8d95ded8bdae4b8082419ab6a5429195ec8a42ec4bfb2a152411fa089fd4b042c086a942a056f8d8c0523521289f818e101bf9af0ef0f9dcf0fd4eecd81dd98a80290c941)))) (cond (Nat.blt j 23) (cond (Nat.blt j 19) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x53dceb88d019795b37b74af5637bd0e4e95f93b042c01968064d9d892e43b82bc2a82cd8a10d1da19214ca810b3010c1db03801a727704f43ab231065d96c11f41a7d76a06199f80026188410a962180436e18a0173d0a20ab0e353d001aa90ba0f74a80076543041a2b0618c183977176f5e149cc403faa5017a8eca65490419bd37352f2c196b064cca0b96528047896e82e594e010638538c196d4d400a653506994c82413791e33d8cc19351ae064fc2e58ca0167037348192406489f817fba5be8ec15714d2515597065ed8b5c962a053a325ba8ec10019fe068b01a20060e1c9819b400a97350419294f75770db97280436e4ca0106296e7298e811a5064b19a1a90ab96ca3b040475067f90e6a595024136572d36807653280419323660003a58941060b9bf16b1ce819fa4350e157000db870042e1cca01436622620660064b81926ca3e92b0418f336233f7af6771ad561062b52bd7b436d486011b0d8e965a0436150a010d853280552e4ca81b85ca3b0419650db854806d724ca814b15e3c96e92b0437259601004363463427067f95f8029950c100a95470400740780b0066ec371d8e012a87244a82f10063211041c42b419e51e42eb43e43f064a41a273e30689402dd94411ac5385627f87666fe07e0b863180422772ac2ab0ee5e97cab5b8c06ac068f5c8129018c18fc467 0x49e007733c02a0c981066b0698000985210402a54801068cc3fa54a016f06e86e26f800954250478d2943f294a015210feca6804dac0215080113b76c77e3a8062ebb2950241eca843905e80ff948dda950e811ea1f126c0669cea006706680fc3a4065b001e9ca8e32b07727f8ec1065cc04f17e853a3f13a200875310431d4ca010b75328044a5bfc1abc0608d3e4197f3a000a853404194c820106bc11c418a7831a90b05cf01ab2271066d97c0183e0065320042e18ca014297aa0fe37606ac92ec1abb0ba8718041abf7e17f14e95795a357dcb8e95b056802c8d892d436e0c60135f0dc7628057b9491a063e03fb2de011e42895bf0095303054ea5028100a53030418a6062883b43f419a20087541053b043d133fb28c2410a50f9063903f002608441015b9ed1498ef4da81aa6263066a118818780ab2c2d4390193a012f01aa37b35253bc2620669d7855063bdbb439d886011bb4630db864804f43f061d5fbd395cad2edd843dc3d034e6065d46a3b2bd0ec101ebd484ee08f819a343d061cdfb538dca43c828d6cdde43b5fec02550c410a37f2b8c942a0434ea0a47257310a6061edfb4576dca5a0404397bd76f0bb76ba54a042a81960064f295324ec1ecaf93b05dbb29681012bdf912e90d1dc03912c03942c8196a4bb0b10b562a76a0b6012b9f8d2e50cddbc38c1a757a5) (cond (Nat.blt j 18) 0x1062d818a6063902d1ea1eb0025484c13e15750ba6418053e99e98b96f036d9060142a2bd2be330a8c942a049b969c81c5d1a0d7641804977366764ba53a04cf87902e95d82e950601a53c92b05506482c1064dc0062982d55e82d84f819f40190ea4ac13360764318042c8056f2310139d69418373e708ac0d905915b88c004e64065a006598bfba57f92c10a357a06684ec72a390ac1014f81b256654e54e44e35a10628c183553f060069cdc8dce5cd539cebc606a7b5009532504192233206d0af2ab11e006b10901b230689d9854b598d4cc196f0ba62180538538018a0060c94a5094aa85f4eac47203ac7e0169cafe98a05b01bb9b988d0fac19ea006a1088a9cea0dc45e81aff63f4bf481971eca8429053902ea1060112a0085412041d904201e95410904006be58e52e52dd5d4182906bec1a7f53056f52f06f63d6fb52063b53a5375385393fc061c5ab5da5cd5cbdb9c8064e49066a4cc55b018b3562a75c93b04436336443b67c2ebb7da84a04fc17af6bfa62811e70001d50c01062e158019b80679a553a4ec17d79c03f34b056e3ba154a58d94c14c5d89dc9cb81932066a00324c941739a84c93b0402150cc173b1f600ed81aee62e4ad4fe4ac063885dd13f10086431049d45a0cfcdd8193f3bd0085212052cd7e8dd8453853a6e42202771ff0086321051a8d8cc6108281 0x1438521a06a1724ac1015b16a0187f5f106dbd2a0bcdabd4bc3064d4d57a06de90e41b7643506dc4cb81a736ad57957f066ec1b81ad4b57ac19b757e0772f60e106dfd0b419c19ad7236fb06532b843921b04056a5a6061f57bd298bc4b57806de10dc1b7443306dbc1b6d32c069c5aad5ddab55f419b906c06952d52b5e9066d55f01d4bd01902fc1b7d062ec21d0ac19419ab7210b216e7ad73f1ff3f35b101294bc0187c5ee2825ad4626b05f2001a7336d06bacaa54a579c187b5ed06dadaad5ec19b752c7a73774a44b743506dc9ac418e36ff5b71f9068d41a3d068bc1a2d4367b500ca833047e7b23e4ec142d5f3854c93b047c0a9c06315645a0061dd7a5280c990b4bac5572066bd5d81bd49578c18791aa401b7243106db81b6906d9c1a6b6a55716a7577066cc19818de062a4bbcbc040ee683bd6e867fb7f9a5c942a042e948601015f418745e62ec62e47d00ba874055b81b6e42d06da90a41b6506d8cc881a676a156d6a3573066bc189f5235215bf06294591cd4536ffec930905df9e880254c84185a932a042ddfc9fc09e42fd0c03898b86d80578061bd7841b3f67f4ff160008643305cc0b98b9da801a7062847742406d813f16e8db01bc29c1881a30074321805d2e94e8134197c3a67b0841920b0418404f85b6061a0dd51009543307fb250e4162206ce19e13e0187a)) (cond (Nat.blt j 21) (cond (Nat.blt j 20) 0x15e33cc6ec06ab018ba62c3324e33fe4c8cc8c869c1baa36906ab9ba11c01bac568062f018ec064a0197ecb6e95b043f01af506b9c6dc500b8632052907cc6ac19f45fb5ed068e018302281c31d8860109f84ad1dec7e4aec3c01879001b2e5a35bf564065e8182e06e9818b66284bf36506aa9b9002e18881067c4d98d9ce46f06eb16c01bb0062dcafc1a2d068bc19e3dcaf94b04889db290e812b717a069b407b876b842a041a2bcb8e94b04057c5b84b83f3667062bd8856a819e7208a11fc89d4f418fd065cc1aa700b762405284e810f8e991f57d93a8ddd0e0182400eca80051c40730063d055795b5062b17f81b7c4b533b06a81ae96996a56bc8948911881b7e46606e8d69c1ba7694e97e01970062a97f0edd09437298a0107943f3237ff5f306a8d4f11c0ffdeddec5fac19bb066e51d0e809f08e518d1981a2b069957b979cff2153a4ac14210658b6ffa1681425015d56c54d818f64b12fc06f30e88a662083fc1aa032d37a2b606be00259855d16c018a75f906e2c193f43b33006ddd2c0bedadd4dc193d43d064ed55a206e891841b7e06de4cd81a7b6b55a15a70678c1d81cd4d819bf5a607f0e906e9d4d57cc196b52706d37100b7653059b836d90e010dc068ae550c4241066d06d0bfc50d4edfe800628d7d52b10e41b755315ef0659dbfc2e0cbd92e94a8115fe019b2 0x57068c978d7fc1ac1a1ca1d13c6b016d063d99a0db9de81bc9bc1b7a06f993fce941aea7245a4662064a01964066e84ecbfd21f6069f0029508c1542a90b05380029509413effeca429047c018686b0b85c93b04976db84a044a47a96a4210c86013e93627b71ae1324ac1067f90a0183643a921a0552a482813671cc615028112f001bba063a98f13ccde41abe6f80db8638055dc19ad638421a04d8d0c6a42c10eeb8ca43a044a8006cf56c97b9e23e23d1b26ad181a2123a4ee690a55ccdd976f706adcddc18e563733d2b8064b51ec1bb75e006f80dd01ab9062bc18f7066a58a01a65060f452ef4019f323500a4327048817e4190c82010054320046d0006ce425ae5ea5936f32049d3a90955bcdc81ab337367b138063858ccce41929688e88e46b9aa418e3148b431caf805ad5e9063818c9548ce01bb04e936f06ad1bb95b819a422a162061f19f87ec6f805ac5e856d62b0638419a35f41f21b7078061fedb250a81233001b355aa5e648f6ef1048d3990855acdb81aaf36f062f58bccd4ac01925588d88d46a81bad36c06ac5bad1cc1baf5b806ee03fc1bbd6290629c18bf063bc19a106be41aeb246067e48a430762ba1315f25f900843200419281af1ab1ba067a99e84a0888006ccd5a4db0ab818bb62d4e447506ec96d81bb636a06abc18a5062f4197f77f2bf069d47b005a7) (cond (Nat.blt j 22) 0x57e58d4f0a52a54f2535064b19f8e912951c019f4063916e819f006290a907e5bd13d0a1439d90a010d7642804eecbf5cf1b9018f03b91e4376625070941afe064f07f4fb0bf07a4b1636e816ded853090419f716f17b062a49bc006e81ce81afa5b63b93ba6e0064a19e8e81b8818f2064a952a50a81009542104dec5ccfb54ea54a8100e9544041b600e32721f506a321001b7b5f062c07c27c27b1f06eb067ac18bb4eb5b10679c187b3b452c0648d9d464e937b47c4672f673506bd41ba727d6bd4b906fd4ec81af7064d418a7067c451f6101aa900a54210488de880294c94106cf43801b07c89c40629064819c94a4ebc1af43e22f21394005ec6285ad0678c1877528078063fd9c49e024e537747846373106bc41ba32792771ec6e706fbceb81af372d06cd58d01aa526f06a274068ec18bb1a123a6bd2f1017ad89d6b019e20730702418240c1876069e1dae90a8176d01ad81c41b85cd7a58956a8196a1c18fc66e5253ab06bc1cb818c5899a018283f8081b07d818383f636f374075067818fc8253a0b1fa7e46ba4c05e86245a9066fdad41c01b4676ba52a04187072c06116066606098fd818fa66c1f7171372065881cc1bea5233a906bb9ca12c01bec065a01a7a00a8423058f084e51f76b72511325b26353f3843a92b04dadf8036e10e01281a27431060fcb30dc92344ec0 0x6db294e81316520a0436d8c60100196c6be3e45fa066e81a30066a8186c061f2192a4ac1062bc494bb57e849d4ad9fc18b3852a90b0614ea4ac176b853a0592e14e813e212d431520b04006ef59b9ddc1b375f33f63f76fd06d9c19656b73bd6ff070d55b8fd01b3977363f4fb070ddac419b37231a81b51ab581a63061d51841d45f8bb8ca54a04d06e0818a80e72e60ff13a1280fa47e403001c330658dad55b0fc81b377711e5069fcae06cc1873069857c5abc1a27069cc1a713d0e09a818bd0819f90bf1290e20e3062e40070c819626b456b3f106cd9dc06c97c01a260043206043d43d9d2ea0e81060532a90b0418b55f5135004310005060c828117cb83c92b046800070ac193b6ad5643ea06cbdda46ad7a5a9c19a9067fc02a151c143406800843240418af2330db84180612a48681841a90b041a6612cb85c92b057ac062163d064d1a982b4ab574fa3ac5e206688667752026453d4ad4787666ee07090f8c1b287626a0006543204e999cdfecfb802150c810b8643805d6ef17400864230419ae068685d818c1a6046a061e0190194eac1ac1985d0006e9d7f18e02a0aa124f576106c856f4f814e0192f6a13a74a84733e12a71fc6f76e906ffcef81b2373d064c419f3067dc1c360639c18a74f7348226541a90b04366332b07427a2781b0063a9bb09a42e150601001ba4))) (cond (Nat.blt j 27) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x1781a770659c1a2b0065420058f019fc066b9c810995e802e1508100b8546042e10860146606df4743c5b413f3af101aed56b093b50f53bc0181aec538068b19ddacc1c7a066a9bf16cd0e41b7e7b8638067e01a2656d06ae021706c1a60758e89e0e001c79066a5bed6c90e01b7d7b7637067dc1a2562a0640794247c18f16380019a86fa5b153e071e98d8197284a952a0610e54ac1432001bfd6726ae0fe2fe2fd27206695bdd8cdbc419f3069a50d96b819e373f76d0a856b7b73fd06e9c1b774fe4e973d4370776e82b55710720612682c1ab506acc186f1c02190941062d01ae04792f92ab063f9ae1c4dd138068e84805a992ea0a81b64c92b0592e14a81063cc1baf618ee086816cfec07376a87b106e84197f6f13f7071bd6a10b81b737ad62d066c419ed0698c19bd067ed8bc1bc606e8c720400a65200418f4063c94f97fcbcc4bd54732a5063e1ac963573ce891863a92b049ac07366a562a0698019ba069916fd6f8bc41bb0064e8727f1b52c1f04c0e064d8800aadeb41b7d065edbb4fcc1c6b5a442a06dbdea58a41a3f066e41a63401ac02e1908106df8036d91010db4218045538063b96ed6e8bb41bac064d8025884c143ba52a049e47d4507612a2019300db63280406220669819e2068e019b2067c01aba1252d7d4bd9aa0c0b8531805d2e14e8153a921a041d0c4201 0x17f0670067912a002550dc12f8e95f94b05c8c498197c06ce0ca8cb006ac6e8066fdcc57a15e41cb600985310548c20da137574072c01cae7ee3291f31af66d4a43e1001c35084d9aa9b9819bd72f5e6573072bd5dc1cb46b8072e05ad1b19adca51b90d1c956b91bd4846ac7c80070d181353356a96e5066f1cb97951ac1bb066a72846d068f9689fb81bbe06eb8b1c40ad062f01afe6750d0cd1b8889483b2e14a411ae6711af4671b113b1a1069c4187d16f63207c07f5230160818ba06bf15a05068f1a9db8c1a36359a019a44a053057d06ba11c81878061f121a0001c3111a99b884c8cc81a3b57f7eb06eac1aa1065c55072a419b972b5e246806eb5f9d5bd99c19a346a067dd9a42a402e1910136f006543004d4fb46952d061dc18752a71f8065c45ad0380070b9a8dafc5084bccbc1a3857c7e806ea01ca6066d9ca16fd1941baa7e466446723466622636d2324fa468001ca5066d5c9d6f91901ba97e3663721067cf2e14ca410e4067b07cbb24c82412230638c067f6bb066c9c904accac1a3457842a381ca25bb46106e99f8198019e4069d819f0081bf66e62f66ec2b506d98197006388bf1988ae0067e6ba066c5c8c4a8ca81a33577429072856e91801ba57bf63f065ec19ff069e41a43065ac1b731f2006432604a801872660001c27128328068c55d41a19f1ae1f841bb1) (cond (Nat.blt j 26) 0x51f4007806306c06b07977e06f94bd81c352fc731063f4193b065d41c2906fc58f8cc81aab964ca3b050cae32596810019c1d41a41a81881c81d8195c06f0660770ba63280402a58dc146006fd0bc4b858d19adfa0a72506b912549632a041ba300a3213041bea06fa01be62ee2e64a2061e818367a87a4063881c2e2f42f72bd06d98bed29803a4c90100e9624041c3e2f600fe93504bec3614860106f8018bcb85ca2b04becbe325b8cac17a801c401b1a06206106b2b862b00965430402e550810b95418042e550a010b954380436e55201070d41c33654a21b05bd41bb4654a32b069950ca41654a63b05952a4ec17ae7ac06cc01b703ea061a003a8c9416296f12e106fec18ad43e6f2062841c2900b8740041a6c1ba06f901bb206ef8193c2b22ea06088b8c00c1cb1002072f800c1bf30055cbac015ed4018743600661b8801572e6004581a2900f067a00401cb9012060f804419eb010067b003c19fb00e068800341a2900c068c002c1a6b00a06ab80241ab7008071b801c1c7d006071f80141c7f004072c00103067e400c19fa0026f301ad4190d30226353e01ad1bc01cb70679dce57c11d81bbb7f5302e190a01062674066c018a4062a050a95418051f4186986a954a04bd0ad59cc0150844106ebc1b253e70639c06af6eb5eb1149819e273457c072e4552719e072c91c41bb6 0x16002e1cc810b8731804182a061b01ce20fdb7380401d4c4016746b777f653a21b04183bec9fa6b041bba0dc8538076ffb2281c85ea2b0400bc0e50b70b50bd0e60ab0e70b90be0e40e20ad0ac064648f81b3e6b03336a6778474060e99f9bcb96529040259514177d6a6a9652090659690ac16a57697e71e9007520004014c80c100a4213041bfd06fec1bf96a0a964209041c2447d4a306eb8183006ec836e14e01b93ca2b0402e50c01072dc1bf32018ed3421cc82010db873805cee50a8187b942a041cab0d8720806df250a81061fc18e5002c81e41e82d52e418a200db964052cd2e72e7a92c14b64bbd8ecb6a053952ec18bf4b865db42a0400a50ae0ad0a00b007e074075842bc1fcd0b9521804026149c106ea4be99b59b9ffceedcfd0ec1821076521805ef818be87b943a0616e50a8165b942a041c6532b768712bee3190a812e44bc0618818bcec9fa4b0437194e01dbfec6a07197a8ac1001d01c82802841fc2902881d819c28c1a082f066306ecc1baf0b76528059c4aa836e54a017f57f32367ef2f02ff2fe067fc2e5c860163807584193806df01c743ae73b952a0419330873218041c3a87b953a04006d07d07006f07b07307606b0602e963c468007632204be06099941b7906eacbd0ba9fa4007906d0647c1e8181dfc1be62f70818a27e8061a11e4193a065d81bb8)) (cond (Nat.blt j 29) (cond (Nat.blt j 28) 0x44a44ec4804b4491c801ad5b4180b063e0606da0ad83e53e59fb293a8ac12ee5b28ac1094ec183d068d01ca4004dc1ba7568063c55b95ad5b15c0187d069ad5bc1c3954db62a0400ed8748040361d081343fb5d2010648bb7f2e281004a43e848c4c03fc4c41855e419da00eca23043fb2e2010fecb58041a29b53ca2b0418fc071e036d4c601141830481b395621a466f6001211201290fb0ff1230fa12a0f912b0f40fd6f00653776ea0a87bc4b8061f9bd01860060f01878064c8de81ce63ac7e265b3d4f9a1c2d018a800cb8550418750db87180436e1d2017e60769c1a2d06cd41bf706feca8cd0bb0e60ba0dc54380418e0750068881c72060ad4f7153a8ac166966b003d43cc4944903dc3ac3b9f374241b7c0a20a906de8dc5b901a05e802e14c81060fc1875299073ec03fb244106fc88181cec385ecf5a506dc81827071a01c6e070f02e590a01c96fa4b07a5be92c13ad0638c192f3a4b5c942a0400f40f30fc0ee0e70f00fd0ec0fe60db594e90ac136906dd05c9206fb003a90941a65310905ae9e061b018360786a27ac4a8061b8806ec836dcc20129b8c19217b107e06dbdeb2df214e813f25ba92c14419f3401c630fdb74805fedd2e18e8106d945b95e29950c641003a43c83d03cc3903a83c4388d80e36300a653307fa94ca41fa653290418f806da1ac01b9e891f81864 0x1113b0011b00feb950400c68418be002077a4016b16a1a31a01a61a71a517917b16d1a216c7019741263ff072c81ca40fb5a50699845b6060fd08c18ab76c073b01ce4073881ce07690dc9428043c8032e51c1072f0016b1681781691721a371a1019777917692418020b406aa4d005dc5c46885985f059c5fc5e05a85ac5d45a05b04881cae66b40032e5941065bd864032e58c13f9071f95fd9065d1b06981d9867419c1c70076e03fae6201b9eca6a041c720c03290941062896801ce9069e4016417116216117c16b17d5419705ca762ea6532906e7fa9a8100fb954056450198a81b01b419695b006e0fb5318041c9af01fc1ba60a51f1008062fc03fa618106f0fe8718041965064d41a02b0013913c13817416e38b065881c68069e9306d5c19646819c017016213716d13817313906584fb01c71572068d4c00a95330402994dc1073dc1ce9069bcfb4013f0f50ee141cf6006321504014c84413bf006531204013d16316216113413113013216c13b16d16913f16613a0ea6357363b972c73206f9029d3dc1d3206300dcb9104193900db98404036e55010db95380436e5c6015773f556600965320654e90ac1cb9ea6b041d55dcb070d01a6a121953a21b04294361c42016c3f61c6015760db5418043614c601061925c6882c1064bb63f2d681d8eca5a04f573feca20904012f13a) (cond (Nat.blt j 30) 0x17cd062bde138071901dac20032e1941641cb907af02e5c820107abc1cea4fc47013906ab9607ae48073881c97dc1cbe0f41418f3175074d01d3a7b442a0ee0719819fe132077a019aa953ea2b043dc5dc03a595417afdbfe96a057c400611e80601e61eb1ea07b1bf651b14072d01eb713506ab06b01aaa0f01c4c81a6a0769920db8658072e3a9ac10629c3fae1e01062801c374374721710668c193343d076dd0ea553a8ac1075b36ffa56817ab0b601a1e21b71b61e01e40751e51b34d198e072b81eb112f06a90c064f01aa60648116230f80ef77d0f600b8742041a6306fc4193556b00b865405e8c70639d2e8187b070c81c2a0fe965805990372152012780ed17f23933c0e7075981d3623606afa593a8ec1c85ea3b050d1cbe1f2592810121bc06d1ba1a61bd1b11b8063e17eddd4b43e181ca607aa449c1a7c1019345640dc865804192d77c203bc3b41c2f07a981d27074ac1cf70bb1be1620e5c86ea4b05e81caddf419ba006e86a06b01873a65ea4b0418bd073d00342c002e1c4810fdb718042006d468cf1a506552cdbfea9a04192b773006bc6b06c45dc6b881a71a51b3066e90c0186b42f06cc018b777876a141cee06e0f100b9534044d44d049a5ce90ac1072f002e5cc010699c1da3006a86845d46bc97c1867062cc1cf442c06cb2597a92c1066fc18f70f70f87218040 0x10031025fc004067980147ec1abb0051ed06de001421ea5a900510795efc019f0051e51f7061fc0107d8791ed40101bc6f6e7729a8100206d0658001f10606c206bdc00670661b41ee06b1e10691f11e31b71ba1e51f01ec0a1)))))

theorem ok : empty (outer blk 31 700 32 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_case2Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 31 700 32 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1436 : CC8.value h 1436 = h 5 9 12 := CC8.value_turn h 5 9 12
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2749 : CC8.value h 2749 = h 10 11 13 := CC8.value_turn h 10 11 13
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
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
        exists_eq_left, v18, v564]
      cases h 0 1 2 <;> cases h 2 3 4 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18]
      cases h 0 1 2 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400]
      cases h 5 7 8 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1436, v2749]
      cases h 5 9 12 <;> cases h 10 11 13 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1436]
      cases h 5 9 12 <;> decide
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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,false),(3038,false)],[(3021,true)],[(18,false),(564,false)],[(18,false)],[(1400,false)],[(1436,false),(2749,false)],[(1436,false)],[(1930,true)]]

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
  (cond (Nat.blt j 16) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1001c819508201004902a1c420100500fedc504013700fdcb404013513400edcb404013200edba704013000edba504012f00dcba604012d00dcba404012b00dcba204012900dcb9604068036ea54101800dba9104058032ea441004840372e181003fc0372e08101600da9840400e400da8740400e200da8720400e000ba8740400be00ba8720400bc00ba870040201c8025d9441006072005000007f04014000013c1003000003f0400a20b100a98730400a00af00a98710404402a6184101100a976104007d00d876504007b00d876104007900b876504007700b876304007500b876104007300a876104007106e009876504006f06c00987630400b000dcb5604007a00fc95504007800ec95504007600ec95304007400cb957040141c80326144100300a9851040066700261d54100191a0098753040062008765104006500a874404006300a8742040480261d141001880325514100180032550c101b00a8732040280261cd4101a00c95350406003254cc101300a8722040000001f040261c94100000003c10087627040380325494100c00c952304000000cf04021d48c100400a871204000000ff0402a1c0810000003bc100c9503040400148414100e0052103040300148404100a004210504020010840c100600421010401000c841410000002fc10032103040000009f04000023c1 0x1009cb25884241009c078261884241009bbf9484241009b3f1484241009abb1484241009a3714842410099b2d484241009908cf25484241009888a61d48424100983f9084241008fbf1084241008f3b1084241008eb2d084241008e325084241008da61084241008d3d5084241008cb95084241008c315084241008bbf8c84241008b3f0c84241008abb0c84241008a32cc842410089ba4c842410089324c842410088a60c84241008825cc84241007fa18c84241007f3d4c84241007eb94c84241007e314c84241007dbd0c84241007d390c84241007cb10c84241007c150c84241007c43f72ea01007bc3f72e201007b4372e6201007ac3f72de01007a4372e9e010079c372e1e01006b83f6a1e01006b03b6a1e01006a8372a1e01006a036ea1e010069832ea1e01006ec372e9a01006e4372e1a01006dc372e9201006d4372e1201006cc372dd201005e836a1d201006bc372d9201006b4372e8e01006ac372e0e01006a4372dce01005c036a1ce01005b82ea1ce010068c372d0e01005a82a1d0e01005fc372e0a01005f4372dca010059036a1ca01005882a1d0a01005802a1cca01002a81950ca01005cc372dc601004e836a1c601004e02a1d0601004d82a1cc601002801950c601004c82a1c8601001f019508601004b836a1c201004b02a1d0201004a82a1cc201001d01950c201) (cond (Nat.blt j 3) 0x100e9bb6d50e4100dc7f2550e4100dbfb2550e4100ad2ea550e41009affb714a4100df3fb6d4a4100d9ffb254a4100d94997b7254a4100ddbb6e54a4100aa32ea54a4100aa8cc0cb661d94a4100dc3b6e50a4100cb0ca661d90a41008e7b7150a4100cdff2550a4100cd7b2550a4100cacc8661d50a4100c88bfe61d8ca41008bfb714ca4100d83b6d4ca4100caff254ca4100ca7b254ca4100bd661d0ca4100a9a6190ca4100c8f2550ca4100887fb71464100bfffb25464100bf47f7b725464100cbbb6e5464100990ba8b9e61d9464100ba0b9661d8c64100bd72550c641007cfb70c8641007c7fb71424100c8bfb6d424100bb7fb25424100bac7afb725424100bf3b6e54241008c8ae0ad661d9424100be3b6e502410078fb715024100b87f255024100affb255024100892ea550241006efb714c24100bb3b6d4c24100adff254c24100ad7b254c241006cfb710c24100ac72550c24100b8bb6e48241007d32ea48241006afb714824100af3b6d4824100a9ff254824100a97b2548241009ec9c661d4824100687b7108241009b661d08241009f725508241009ef254c8241005e7b7144241006faea544241009d725504241007d2618c424100a8bfb08424100a805bfb7084241009fbf2484241009f3b2484241009eb2e484241009e08d661c84241009db2d884241009d2e9884241 0x403e5326540a0403e3316540a0403e14a9216540a0400fe426530a0400fc416530a0400fa4a3216530a0404a1216430a040130436520a04012e416520a04012c316520a04012a479216520a040477321540b040475421530b0403a9475fedba99040460360fedc959040471fedb9590400a5fecb9590403a146dedba95904037fecba959040469fedb659040334edca659040465edba659040374fec965904037232eedc965904037043fedb965904036e073fcb965904036c071ecb965904036aeda965904036afed8659040368fec8659040366320edc8659040364431edb8659040362ecb8659040360eda865904033eeca865904033ccba865904033f427edb765904033decb765904033beda7659040339cba765904033736ffe9765904033536dec9765904033336b472e5d964100cc4edfb21d964100cbced72e1d964100cb4eccec3e61d964100cacec4ebba61d964100ca4ebceb3661d964100c9ceb4eab261d96410032ec00236600222000c88ea0e96e61d964100fa3fb6e524100be8f9bb6ea524100ac7fb71524100f8bfb6d524100eb7fb25524100eacaafb725524100ef3b6e5524100bbb2ea5524100ee3fb6e4e4100edbb6e18e4100ed3fb6d4e4100dfffb254e4100df49f7b7254e4100ebbb6e54e4100b90da8d9e61d94e4100da0d9661d90e41009d7b7150e41)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x6d714ca81007a50ee5ca81015f21ce58ac1015f55ea1da54ac1015e21d254ac1014a619254ac1015d21ce54ac10149618e54ac1015cd5c21da50ac1015ba1ce50ac1013fe18e50ac1015b55aa1da4cac1013ee1924cac10159a1e590a81015921e550a81013d61a550a81015821e58ca81013c61a58ca81014f21e54ca81013b61a54ca81006cee53146c1006c6e57086c1006bad53086c101592553086c1006aee4f086c10158254f086c1014bd4b21da546c1012f6192546c1014a21ce546c1012e618e546c1012de18e506c10149548a1da486c1014821ce486c1012c618e486c1013f21e58c681013ea1e54c681013e21e50c681013da1e588681013d21e548681013ca1e508681013c21e4c8681007890d948681014bd886d42c1014b4869d8281014ac86a54281013a539a1da542c1013921d2542c1011d6192542c1011ce18e542c1012fa1ca542c1011be18a542c1012ea1c6542c1013ee086542c1013e5c86542c1013dd886542c1013d5086542c1013ccc86542c1013c6086502c1012bd2b21da482c1012aa1e550281012a21e548281013a58860c2c10139c86150281013948610c2810128dda14828101385085d42c1012fcc85d42c1012f485d90281012ec85d50281012e485d8c281012dc85d0c281006f90c9942c1006f10c5942c1006e92c5085942c1006e12bcc85942c1 0x406e8c9eba5a04062aa96dc5b04062aa86dc5b04062da76dc5b04062b6b1876dc5b040624a86db5b040627a76db5b0406256ab876db5b040623a76d95b04062176db95a0405ff76da85a0405f8a86b95b0405fba76b95b0405f967f876b95b0406acc95fe4b0406bdedbfc4b0406a8c95fc4b0406b9edbf54b0402edcb9f54b0406b5db9ec4b0406a0c95ec4b04057edc9e54b0406afdb9e54b0402e3cb9e54b0406abdb8e54b0406a9db6e54b0406a7dbe974a0406a6a7dcb4a0402b9b95cb4b0402b7b96c54b04063d876b94b0405b1a96b54b040639636876954b040666c95fe3b040677edbfc3b040675edbf53b0402a9cb9f53b04063ec95f43b04066fdb9ec3b04063ac95ec3b040638c95e93b040536dc9e53b040667db9e53b04027bcb9e53b040663db8e53b04052edc5e43b04062cc95e43b04063e86dcb3a040271b96cb3b04026fb95cb3b040624954c93b04026bb96c53b040269b94c53b040267b96c43b040265b95c43b040261a95c43b04023184b973a0405e75e4876953b0405e2874953b040573864953b0405e15be876943b0405bc879643a0405ba879543a04056b869543a0405b9768543a0405f9db5ec2b0404e4dcae52b0405f5db6e52b040229b96c52b040227b94c52b040225b93c52b040223b96c42b040221b95c42b0401ffb96c32b0401fdb95c32b0401fa) (cond (Nat.blt j 7) 0x4ee989494e746d2e62b82ac0db710806df2886815731ec00fcdbd0fd46ed891237d3756ee0fec9880592a54e810ba642804cb0e0b842180455785264662ab00dca95041d0c42015fc33f3b10b8631804e3aa4005fc36d6e65f47631fd0b742180612a54a810ba84380610e54ac1074321804c90e3a43a6283fb2de011edf2a12813a801b9002a194c16bd5eb5f300b864406e329928137e368117bf6ffb2a813a300ef99dd78d6fd13b64af4353fd36c0fdb87804decf33f06b6281f3261aa54a8186a953a042e1886010b8632804abcbdc0258c9410b7321806df258e8100ed483e61ccdc2a550e010621283f317a42b0ba8638042ea192011ea17c0763218041d90ca015ad00ebc3f7262014251be33c47f5ad6670fdba78043f6e8a0137abac962a0429d886012a001aaf6ebfa6c101dd7b6ff26c101a9ddcf6ebb26c100df5dc7b6fe62c100defb6be62c100def73fa628100df7b7f2628100defaff2628100de76ff2628100ddeebf2628100debb7ee628100dbdd876eba62c100db72eba62c100dbdcf76fb2628100db76bb2628100daeebb2628101ce2a372da8101cda9f72da8101bc61f6e5a8101cc7b6ff96c101bf3b27f96c101beb727f96c101a9f723f96c1018eb25bf96c1018fe9dbf96c101c97b6ff16c101bc3b27f16c101c876e7b16c101bff6dbb16c1018c361bb16c1 0x402e5c881159dc480fd02f82ea10a010690a95428076a3952c1628011c05e0e6cd90d81bccd2b2a7b942a058986b4046e6bf797210c05d1a31942a1be2b06730df36262587b942a046ac076946846c73d6b171517242e63b2e54a4127d0da732804036ea0c17266744290feca7805a8cfe002ea18c142366c87b964a07b2e54e412296b65b60da72180599fb2e542412ad281e990e54ac1a7c643a041b1e85af0bcd780032a194107b667a64c52b0436990e01da6fe5b076bfb1a815b7c64e52b0406293301e0a7b932a0404347364380631c53802ea54c1468ecb9549043fb2ea01011cc36a192010da8638059dda8c6889d07f845354e11b23a6457d43270010b51c19d9a89c63e3af281ec1f071a12731fd0d4d13806c4e9505f40764218049b801f11f50764318041ed89c1e8989ee15855ed0c5482c12b507631080407a15244ae4746ba6b86a217b250c2412641f207637c5ff0a95328046d4042442663542d6ff4c477e5214ab4353686b75fb250824163286a942a04f981a4190f8019800d8c8e8d981a805d61aa5528120500ffd1890858c0e85be8e0655264b243e1a136906532180515e162da86c32b04f84191f43606100ff13c4ff98b5bdcb2948d0ec0194c001382e18c2016293b83be79c00fe4fed8a8dedbd1888873f0b76438042e190e013bf3b53b76d306f6403fa5541))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x59dc04f712632f29655ba82910013d94e5fcdbf5c9c69803fb2d010feb8780448ddf55ec1ec18722e413054186a1686fd0e950510cd83a818765a7ec9320904194c8201013c448063c907e032e18ca41b86c53b06e1bb0ec131b89ac03a4a5f4068437013b0372192010600650db7408056ecec00c86e53b0721bb0ec1ec863290456b96a90e25ed430061c86e32b06e1b0cac16a30db8648048e45ac05250e51325752a80138436e9d201060d818386e76f11700fc1347bd6e90ef060902a18c6010a863280402a18c8174a863a04fe836e98e010db7438043d72e990a4100a8646042a1086012d1cc80a8643804c63f6390790f0b84c52b06df2592810dc84380436e10e017c4eb21394ac1177630032e190a41ec864290596c04ad26df21928118b8148c00a9521804d997842f8ff004a906046b77c0b83e52cc5c1e4d477216992e8797b6a552413ec00dc984058e02842a1886010f40dc863806e1b10ac11323c3e1112cc86e42b046cd8c003be105401c91c0354ba109018280dba7280404a07bc3bc0a76428042dd90a01301b91b03fb2e2010b951dc10ccc358d11950fc2a190a010ab3f46396375a3b86c54b04f344a436e9ce010ee7f873a842a049a436dcca0106eb7c863a0436e18e01c86e54b076ffb2281011cdebd19ca7664293af0a9642804026191c162843d4330a043b6e4 0x4ea8e99bdc36e1ce0165f881ed5a44807bac974a06e9314ec1553015c05fdbe5a9d0b0399388ce0290c42010db874805f1d5903f6e92010fa012a8cc8029d8d010a73218047e9e8c700ba951049de92e54e8177128b53e08e64df8cc1bc42f805671aa0e11e95be53743b952a04de1ecded72fa5d2812405681a74f84a21260fe37437a3761bb7b343a1ad83b962a0692e58a81a4b963a05e98369086010a432180403b2e141743952b054cf6ba5d2810dc8738054ac6f405fd53e53d0f14fc55a401f51e01f00194c4010b112e52552726500ba763044a03e83c94893b3b2d4c64136b7740a2253d41826129ee59281a74b53b043e05c000eb0da7408043f69d2013f8dafec8a043721d20152601d2e18e81a7b864a04369d0e01014ad4bc52f113a093dd3e48dc3ec3b4394fd4d8d0fc1a9ec83b0de43d800a763180429d8ca013b4360679062d8052756a52b136062a58b96e91c5654d9c5f93d48cc3dc39c0526061d04d41f9ebd6b4026150c10fa0bc4e74a71b31721731740ba8548043ebb6a14e415b6648532a0405210ba7648053b1ff5ca5c9c1e03d42dd389fcc4bc186473100dba760436e9c60107e1727c6b818b306290187413a061d89061abb6a54a41eda95390402ea14c13b132f2e336967e00a864404f00c53250418d2d41943710dc4d04cc19c1a029b6e3f96c1068) (cond (Nat.blt j 11) 0x43e9c82011c6dfb258ca4123b017b88b4be0690fe8984a906e4cf86ffb2d90a411ab57d1a83b13fb064642950b07b2590a41331a7dc96a04aa05765005321305ce5486811ff0619c69e1ed90e81032db94ac1cb4e52b061ed8868171b420a04187301784bac6b108d3e5de21ed90a81cb6e54b0405ba5be2c187900dba72042ccdfc7a16c481a957907c00ba861056b81f82a43721ca0137f129f721a812e21a517032a3fc3e808fa85886addc4013a0a94f140006a0ad113c8ca01acd38fa829d0c2016ea521016c98bc2b0de07843061bca9818715a45a00610680aa0ab0a94874f007406908c98b134313b8d59006084f3e446e73b00192b6ae6384f5061908a06bcfac05b01670628c6fd5c83324064a9ab58dd784bb04a53d01863060e44a9d846a84ac6b84b07f8fa88f889c2dd8860113d17f13357d12c22313a13c23712d2bf73c016b98ad7c45955c06f56804982a5efc2b82a0dd02903c03c43c802a18d010065320053a802994c010a832180436e94e010707c029d91010a7643805e0a7421804dc1b1760fecb48044a55f4a2475050670dfd029d0c6013b672d460016a0dac19d65fc00db9840401292e18e8136853e4c021300a743004d99106f12b57401524057c0f653866dbac864a06d3218e8143e00dba440436e90e010db4308050e9d8281015d469159c18b9182e548601 0x16aa064321805bf42a150e014370f913b12b316420a052f829cc42017ae738521a06a1770ac1018f019ac6bb63658f0098523051b4ad169d684c28bbc36e14a010ea0efcb85409051c51b4742142fed95309044009542505d916959f8019508011ba00eae9f6552811b80b1572003ac4b83b15cc07235e052a0dc96280406304620ba762804192a2bf2a87ae243fb6620100edc9105c819b99816f403fb25414f25243f43a25fe4ee0e41271250a71b00dba218055ad5a4a8c3902a0186643b43f0ad0bb061f03bd7ac3c50ee18a81374061e436d08601b4c962a040063918a49b08e01e818e800edca7043fb69a010feda38043fb692010feda78043fb29a0100dba6204036e8c8100dba42041a03e8f98e5f806717a063bd6f0b90a8818e76f16bf6776315be00ca861057bd6bc31ef5edbac863a043d4037142d3e3102cc3d83d029d9060127307c53a47c4f20be06843b962a050b41868061a82dc2fc036e0e32b45e4061dc186d06184183700b87120402e1c88100b87320402e1d0814ac43c3e642c42877506200e542504efdb266a7b643a05fc42ac05f35f75e7236064062c9b0ed3b9222060a9ff05dc192b3215a75bd1b51ad061c01866060e818304231a400b97320402e5d0814e5061e10fe1ee58a814bc4e62672aa507061c4183f749521a05d2d8868174b963a04d76c2b52af)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x139fc000619fb654824157962f2f101aa0197b1243e86869dcd44dd3b806bf3b573e6b30db8728041a62645b45a1a9819791223e606a84015080c17f6fe542090401504041cb9520905f9dfe53b0542451ea4fd96a03bc36e086012aa5adb8c942a04fc8b0ef964c53b0404f65ee56a12d4b017da7db94a05984047e1fb3fe00c964506a36e5a8114fb800a96418045dc0190844112600a84bee50f146c10629a9ee50e8113f01a959cc19660ef3b33a13ab07f0780688dadbb6550241ed9542905ae0037151413365e8064de9f6e5a810db8718054d9ef529007646fe6a5065d99e41e4190182a6f67473333352f800dba80044b84cc1e92e87151991a04d85e047213f4067e802550d41060d019284def9d79f5290607f2a85b92b0400f60f70fa539019e9cfdbe5afc1d1f6f132e0609429948601065c0cbc1d69b6e168167200db872043fb61e0150bbd2e01d04ac4981a419fc067e8186127b2dee7b654ca41fec532904da083ea06107b0f05320f372b1383e93618e81118e148681305b0b6ff416320a040cb8520904b5e17bc213b5d214c68101cc9ac8b2e64af067c41838272cb85329052a019e80608c18f7cb854290480e60720e700654100401950c017b24e37240a7410805ed44b1d2148681a4d853a07617b0ac101ca4019484012bc47f066fdfe818ee7a44a50679c182e6e6 0x6a1ad4ac1240775736067ec196306ad93c802e54d414e7cb95309072e54ca4123e332cb93209041929063cc19a9cb95439052855cda94c895bcbfea1accac10d8621804ff763b25a8100ec53504652f964c32b0436e5920101c91da5bf83f83dc299bc90a819e516e43211d8c2c03b7657b0ec17663b723466ffec32090428828d6e14a807217286fb0a307d6ef067880369d94112100ba76105ba45a50b43e43c909403b655413fa00edc510403fb15410fa0ff4e4545f5af0ec1dddfc459dbc1aa94b84e4d4e80b86428045a58e54bc196c128064e8036dd1010f22419a33d5aadf258a815f1362437621a057a032395f4063b6df24ca8147f014a14c0018c80c1a7b863a045dd21a852c317620a041978017a18a2d325ca815bd06580cec5d13fd8c46d40068b9ac1198c3632fc0098645054956e610e542c124b9588210a542c15e7065d836dc86015345d0c90b29ee10e81b7c942a0419330f673b842a052ec68818e8010f9ad819a91323f63a43e4066fdb891a7db86a045dc5f0853752f4b94b15e977676c26f3c1aac07642080460764308052d48c8010c804143465cfd3f17a029cc82017f60f2b64c52b0403bd7706bb281a6b0620db8708045d5ab819a112a3ee110c100600fd73b7b55782a55b406184bf4e00e5325056ed19ee324ca8101aac197e1273b93e3111e55b424f15e1) (cond (Nat.blt j 15) 0x5d36a0e81a83b92b040061e9eecdb81a3666d060b10cc19e846d17306ab01a03fb5da015f039fed4a85cc1b30061bc196b068fc183f0d75438075fae968119380369d8e010da7618056998eaea150a4106490da54b92b04600d981a2e665060910ac19e0066d836e9da01cba542905da950e810da54380435d8c601184dd5001826360068a18fdff909419ba4b337b4b7066c90fc9069f8d38035d90814b43d2066bd1d6eba5a05242dcba532904036a15014520da5308072e14c24101ffd0b035948601069d836e552014a6060e4190c82017e464db93a04369d92010d76418043b5d92014a7648521a07b7ee9e81066803fae9e010fed648072ea14a413fc0da8538075bae168112701dd9ed81af700cb537041af43290699ca84dd4193b064dd6c8369d8a010d76218051f11e11d81977a85b32b04021480810da820806ea30cac1a8b932a041a13ac07ad76e0b500b95250418bc5f50c19ee752f56bcd80015084c153233d61a5aa2776c07aa76b1149f2e54c641600150c4c136806780196001da14a96c8cf4680cf0ed14d968802e551413b2e508241067d407650ac5657b606bc50cd800ec525072590ca41062a8031084c1963c21b0419e608631080474b052c33333401cf9cfd10d8643806a1ad0ac1a86b54b0418ebcb543090419e0527cb954290407386375ebfec52090418bb426 0x106f809061ad5895910ac1a3f0e36d9067859c0880025509c1a8b952a04021508016836a10a0173070192b73c064fc1aaf62800943250528ea2e50e81067f436a0ca010018345385361240ee203ec1aab241ae35fc0ef1dfd9342373666e541d8c820147fcba820904020c8041068a036a0c201ba8c43b040060b4186d060b81aff069cc3a03d41abd0e96663e506aa72e55024176d6bd0fd06a932e50ca415f406ae46fbf2e5524106e8c032d51c13bd060d41a33069ec1afd068b7b7f2ea811ae0f467377b4756633f80eb4f70fc00ec54507fb108241625963c42b069ee58e81014a01a2b3b7069fdad8187547c00fdba4041a30069d1f942ab2ea152413f13f00085212046a82902d036a086015220b1ba8c42b05306dd5131db6a1281cba843904e101a7e5b1062c8210c86010678419b90aedb9fc3b040069fc19357bc2018bd0043211057a5194fb80218c841318420a072ea0ca410da83180407b60da862804e3e4064d8021908410085412072ea10a4138006680197ca8b942a054900068f81a6867f3a0060f919419fa7af3bc3bb0a04ef00da864053c01cc1bc36990601068985ff2ea14e4147c06cf94e82e550601a6b954a06a2e5528107641080401508441d7eba6a0436a106010da843804ecc3b5d0601841920b050e1486812ba063a0ec87dd6941872063f0fd9060c8281)))) (cond (Nat.blt j 24) (cond (Nat.blt j 20) (cond (Nat.blt j 18) (cond (Nat.blt j 17) 0x16f2069a57e836e58e010db9628041a6306ca41b3506e84032e5801963c52b041a23cb6f54b045cc28c8c00065d7b27d52c177d0dc942804006a801a784f4b64c53b06992d4ec10610da6428040062881ba50628d0d81aa606dd01af4067d11801a28a7b952a05ff81ae76b4439068a4369d4a0100a7651041a2306a9c1b6107e06abc1ab106aa41abb06dcc1b251675f047175ac2992d4ac1451b593cd7b96e52dba402d4c941069bc1a6ba86b53b058cc3618ca011721421e616f07422100187bfcb9509057c9dc036e4ca01001963ec9f53b05db43724ca01001875428069f81ae606bc01b68062bbf2e54e4116106c7ba1f972413f0018730053212052a45818d80061c4187006bb1c941b6206ab019f667f0da74280419f300dcb91041a7206f8d0881a7806d892942baa12d4ac10d84218040361910142b0dc964804cc9fcdfe418c7c14e763b25281067a650f14ac16630db943804027042ada6ec5b076bb2da81067905f803f77e006cd41ab5066d50841a6d069fc1aa906afc1b3706cadfc1fda9ee58a81062e1ef418a0db9fc5b041931db9fe5b05ccd9cd9bdbcc799aad89419be066f0fe06c45f49a57955f50a4fcdcddcd51e10c90819c49a84905eb63b2da81001ab00da856bc1a7a06ecc1821710b419e466f430067c819f822ea3152c1015841b2e00da762041aa106ee01aad 0x185da92a05536a4a810668003b615010ed5438040065841b3907284547b06dbdf98193956006bd418380e506fd86eb2ea18a414b64b517a071c41bba33806ac8196e13a0ed763805db803b61d01068c15944ac00638c18e447706bb41aff06ca41b3506cfc1bb706bccf77638b22bfcb9529042d81bc2ed8cdc95abda95cb5a9c9a05e0bed3e92d14bf2d50ca412069eea18ca41143cb96429045f120018bf24606b6a1281b307292f752b06ec01afa6a33b006ce9dc48981ae206c91aa4e99ddf2e58ca414ee768060b000d86318045fc182a7744ec00206cd8676d06cb12a92a45b80065e418f9062e8406cd4576c071909c81abd06ba41ae306ead7816f178836e54e014a8166124070ddbd5cf41a7e068912e003f2e5410fe0b00018f606cc82769071841aba06b981ba8064b16f56fd29848448858c1f19e5cedbcc1c35068881a7c52d4b60fd001abd06ddc2d01ab906e9c1b270689d1cc1a3b54206395899be01cc0062d018b506ae01ba606c981a264724dfb46468068e94060c41a3806dd01ae006b901ae606af81afa06ea019c2a0185895bdda859ddbfc1a6e069a983d485ba5292a1b152c10d8642804a0c6988e02ada5e77a70db9428040062c01a3606ad01ba206c881a2246e41d67306ae81ae2464060b4f7e9a7b642a041abf0a362006bd59f1be81a334ca4fc6e447f6f0) (cond (Nat.blt j 19) 0x55f8193f064c5789ba9da148c1aa132e1d4f54f14ed4e82063819988994d0183e001c270708cd06aa81b60071e52e018874f40639c1b3257d064f9ba4653c53b4ef064c14881b76767072a419f07f3062b41bf6581a3a0a50a6062adcc46c418ef06ff81b2a26d470b8c964a0538c2e990e0164a952a042190860106ad9fd41e49a8006dc52cdd4ef063881b2d578064e5da81ca4067adfb81bf1201aa572c1ac063a81bf906c94183a7f606bb55902a818ba23d26800706a91cadc06d901c7b4b2733141ae60eb0c193857706cb038418e1cba8309046ac4b1ff8006fec1b62071e4506a89cc4306b903a539d2c2a2e54e8153e06ca55d019274e9001aa00aa567009532505af00066e018f92964ac06da81b742b17ab0f6065a89801a2a0709d5c47ac1b264d3a0206176356f33113f0019b7064dc18f8552ac1b737aa065a55c01b252b00f5070987a924e64e7241a2957e5aa23f62206bf4695cb9cd0025480c106888196e06c801c7506af13d81a3413d56d285d0036a55010da9218041c6b0da5218041a6306a972e94824100b9325041b77edfba5a045b072403528c1af906d841b7706f8c1ca906181fb83b4196106ff85f55a0789cb1c981afd292fd2f868c90d7632805ac41c6d179065f01ab413556f565edafc9b04a16b0ed7608045bc1c637e77f3064b81a7e067e0a981b72 0x120197900b9543044fc4f418a90a96218056ed2fc510197186db52a05d5e76c1ca5b86c52b041ae301d33933e065c17d4063a2be069c5cf006d9b4e86b952a060ee54a813eb4b877306284fd01a3a068e29f6e0e815f05b6339017072d52c9daddcd4d41957bc1d2606a907669281b64141be006edb250c424106cd45726b86c43b042e54ca01430062b89c01a333355b2001cb306688197e5b1100072e81b2f06cb5b91ad035b000193922912d06ec018ab06cc14c5bd40064e0cc48bd8b81b3d5ab42c662061f9be88940064dcf7674aa2fb6a75a05344b552806bc01aee06bb018ab0ddadd06cc1691bf41cb7224068e81a38068d036e54a015e65ac62c32f001c6d064d4d0098643059f92ee1ae552814b50c1ce90ba4f10688862ad32c1c19fa261b715281001931251c0186b3a13a406dc8fac18250608e0ee50a814a700cb945059b59ad98c1abedaecb8a04aa0c9d983b7f2e28186db42a043b618e0100206fe40066441aae735096841b360eb063ac6d84dc1aa2001c2a0c1941bf9401aad7341b4063c81c2106cb59068f42a02a41b63071f01b79072b12ec19f3065841933062c1791fd9da93d41aa3063a8cc01b350629818ae52556a242d94f94f54f022704731539c61c806af5ff02809c400638599c89d4d4183f001c24381aab06306d841c7a4b906ddd3c084f5063a01b33)) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x61b6cca81067b1cae1ad4ca8106e840066cc19b2063e4186d2a0069f02a54c601332d4c42410019af066801cfa072b42a019b0370371641932181908b5053f07a4ea52306ccc02e188c100b96230436d886016cbf0a8c18f3061fd3d15b09e84d1d5a5641a7613013b0639c1b7e4ec4bc1c2843b618a01001cf5072a01ca6066a819ac065ec19ab0a3061075a1f228cb9510905c2c4f14e41d13f41b2d06136a36b4c18cdd03f418f024193827706bf56884b4706ca41b2706cad9d81ce86a267e52b4ad0638802d909414ef4c466f629543b6192014e1b6d4e815bd4e613506384007e073998d99e99f9ec81bccacdfcdf81826674a7db64a04cb5390ff018bf7b346306fc11940066941974071fc19a407c60885b7418ea27100a9534055ec4d4db4032e59c106bd43d419300db97280436e6120100a9544054b93c8031509414a26e87345290a963280418b5062dc2a5086010a9321805dd5ddea36e52814e008db8b36362a001ce3071d8ce4ce802e19441063ea136d8a811431255ad4e20ed8438052f81a804240ed8748041968068019c61f6d8a81068ec1bf500b95030418610019600db974804da0d9caee936e4e813e542c77c42e06ee40071a0196d0650c42ea099cd984197c161069e8af018ad7651800719c196b065b0e4f34bf06bbc2a54820100a965505dd92a4ee818a43bd 0x13018f63270a84318058e612e58e814e0632950b06936dce8129fd8b42f241c39417320a06dcf14ac10048c0190c9c1060a0c0096425056e818ed4b91a966e075ac1c786b1741950b06d8f14ac10a8410806936d8e8184b621a05fb0006fb818eb0864328061ee4ca8184b932a041c7506388500976400590e542c1009742504192107189ecc00b9642806a2e59281064914c80067ac1fd5e82d54942841da87f726806206154d3bf0659c4076c8192552a061ac23e40a863e4bf064c5eb4ae000e267a0bd0688dac93e59fc531090400679c19b8067a0380a781f15dc2c81f9256900964210418ff52e07690991e07952153a06da83b5fec520600db86104306d941b67074981859d990ed4ac13bd4a336d002f03a80258c8413b7064fdeedef5efcae41d16882d85c419b74720019e20ba3b61746b006d84b85ef1ef81b3d073d86e52b059c54e0ea8053307636515ae1ee01aed0019be066fc1cd5b82a41d55254988f13e54c81b62407063e45065cc47b7cb96209041b3b0a8620805a8c1dc06742b206957b16a002cc19bb7ef063d58dc5b5f9c1ce70b163b073e41b387b312d2b113057a169074b419c3b69d2011613f1062b18b40066e019b906cf02fd3e04498e41cf706cd825b12a6166063fc2b54c01d0006ea41ba54e713e0ac002bdaacc981ae47af001d7d4f576406ddc452d070) (cond (Nat.blt j 23) 0x162b188488dc1ceb065064001a6c00b983204021d08410087426041ecd47d67f6270864318044839521a050e5486812c8c01ce479d001be306efcdf5a640064e41c320717e7001dae075801b2113a298b1cb019bc43636106cc4025d40c1069c1ec4036e5541067b0ef4fe019a6064c81bbf06eeffb14c24106cf919ddec6067f50e0cd81ca0071d81c64711b01c81ce206500964270401d90881072c21d2d4ec1065b81b41a489a1ee50e81226072c11065940074e15d026245bb53d065c96817071c56941a2e5694e9579076b819746701e8004c41a353b60ed5e812357306f1819b16af066cc3726120176273e2720f74e75b95af061981970065f92bd5f81b3974a953a0612e54a8186b953a056815d19ac196f66c004b01a819e00e85e30fe56e075a019f8073fd5999f5e9169cec4036ea1c1427067a456e3067c41d7306bf819bb5b453606ec818f1065ad08d5e445aa06495a9613258a810719f6bb212814ec4ee004a03bc3ac19ac1230049d08c19bb5a2428427326071c01c66070d1ce5be41a6c06bf81bae32e62706ea90dcdaddadecdb1352534a5007643205b901c7958183c12a36d8e81a8b643a05db804a16e147e0fc4e5063fc18fd5fc4a24603640a7465060841caa83b621a04c5d082810a83108040068a002e61081060c802e59081697818071881ca2071c212e58a81 0x106ed018fb061b4006ab81d256fb37e061d018f037b068880075812840623064f03d80076a468c1cd9d41aba775068941ae806de9fed1fcea83201cb03ee5353e63a2078bc1877066a5290197937473b069a4fcc1a33b8c962a04197c6211656315e467c01fe41a3500b9644041b237e406dec025908c100fe54304025900c1676070e819b10639c1d28005f01df006a941da2069e01cf100b9822041ce406b66d06d8018fd06dc818c19fd47706ac9fcc025d50c106afddb01a2e075b493ff00ba9430470098421044945c58d02cc19a80748c1cf300762100419ad066ac1863fec5409041962066c1d0af0ab0054325041869a8c543a041cf14ef066980069f05cc1d79063665067d51bc19f7069bc5b91cd1d01cb2076072f01dad068fc1d7476537a06ae0183d06aa9fadc06da81a270629c1d6600dca8004fdc02550801065b59a818a961bb001d8848172e073ec18e206c8cffd66e4386431008432405abaa1314ec1060d81d4183a076073cc3849521a052b81f81cf40770629c016c06ac418366e0067b91a019f0069a059d1b11b41cab076981a3873e37306a8df901b63068801bf306fbc1b81e00069d01a7206e3a128187f6a9008432104306fd41bf106fb4896a0ed4ac106b06f630067374061fc1cbc001dbc009752304a0c187d076fc1cba06d437521a040075ac02ea58c13bc))) (cond (Nat.blt j 28) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x1068a46e95a82dc18fb1a10db9718041ea907a9c1c2f065a09077063665075c41d7f7e87e243d138064d001d8408106feb2e5842411a5749621a0418a10629401d0408106f9c1ce1068b81d610096410041b2e0db9418041836063881928719420a041a29001ab6681ae61be341caf074ec1a2007ab45e05989e01a2c068992bceccae9dd818a8060d818b24ae072fdccc19fc141e770eda718050fdf85eec1be406f88a061ec1d681dca50c681074dc187c062a10c029d0ca010161ba06ac81ae106b881ea906888ad81832241cab074dc18ae072edcbc19f8068a0ebc18a44aa2744ab772067f05d0196e065c04c87079901d650eda7280419f143b17e7b7cb96309041bbd749632a0418770074212048b419f60096420040401aac06af01abd1b45370db8628041a213a81436e5ce010728c187c4a226c4a376a067d21ed4ca81063fc1caa061bd0a08b10cd7e019ab4b2122079bc1ba012e86dc53a04006ae06bc19f1532072f0fe818fd064841ca85e6061b57d9098006adc1ab51ad531431065a01c393f1066d06841f818e23f9072edca419662c5cc61715ef070d41c3300c5213076a7b16c1077c81bfd4ad73400dc32505de6a5770ec116c063f06a018e65e11b80728c042c0658c1e54ecfd18e17ac18e5063846dc206084187d6a2072a840069c1bab06beea57712c1068841d3c 0x54ba0e590681a7db93a0479c1aa04f05e2066c819ec076fc02590c81739510a05ce5042812ea071c0197f001a7e46f749310a0418f3076e0006bf81e2b06fb48983f6e5e0120021949c1681eba072c401d485014e30075210055882a1486016a0076b01973a8db95a04182228192cdb5fc3b041ce4001c7f08182826e3b307a901962073ac006bd41b260791fd06c9036e60e01073ac0218c981071f036e60a010098621041a01cea075d95f01a7d204064b43a41b1dd01c81e3106bd51ec1871063b419651f44fa741cfa07ac9db819b3072902065b418e7073b85a85e81877062bc5b41ce2001b203ed00b953304ab01a7306cd87cdbc06e4192f178001c87d81afe73d06bf41c77181ea50728c1b6f3b10648802e548c13b15357ad072e81923071b0196924ea0024c84c1b95fc3b041cbc064dc790186f7a3167174001b81afa1f27391f1071cc018c8441068cc196107a801ebe00cb9630418fa062b802e58d410629ffb258a41072cc1bbb0739cf941cb77a6dc5fc3b06e5bf0ec10658019301bd77c063061a02f05801c793a716d001ae306ec87ac1af31be063fc6945cc6152adca548681066914a9481d959a41d7507a8c1da3064f0906ac1fb1f99184e719520a0418ad3be070801bfe96b521a046b41ce7068d06a41d67201b3524183e063a81930281a32001abf06bc079c1aef) (cond (Nat.blt j 27) 0x106ec81b7306db439ce4ba06b841be8066772461064d509c1ce222506f901823077065cc1cf856056c56b30b00954240509dd8c8079f0029d8c814f100a963605d0e486c10a93108057f019e4a4d953a041cb4d95ec2b04006cec1b6b0bf1fd07e0619c186b4e5064f4ab01cb206784025cc4416c1de9064d0006da41be207b850c14b81df86e707280183f4e2001c270bc26006da01bb97f856143f075b41ced520065a018b8062d10bc1df7423071fc197ea76dc4b05ee80070942e88f81ba506d992b41ab406eed97654343fa072d41bb77f6073ad3f81ef2241caf0c253f53e060f07e5ee57d0197c067f855bc077ac18b642d001ba40b923d070901b65073a93f41ef100dc5250418386bb060f01bb57f23f8072cc19ec6eb4ab06ac81bb95dd8d0c8a887c01928774067f1aac5081de973542b062d0006d8cfdc1cb20658c025084c1073b402550981061c4186f062a5f841cf023723601aba19370ac1233235001b3a0b223606cf92941aac06ecc913706ebdfb0fc81cad06799b95fb81bb10dc9838049ec184193d073881ee9066b4ff01de24244a1062b60e550681471066b8607990406ea41bab060d036d50e011e7063fddac19f3543c21b05a85aa08a48b88c0006ce54c94c47b179c19f10a96438056b89e52c8006c9c8bc1b37a8db93a044bc1f41830060a92941ba527752f 0x59fc01247fa060e9bbc1aea62006ce01c7b07bc01920076cdcb1bb436e9c20107cc41f216f007d881f33067c41f237e606ab41a7d7e547800a843006ea314ac163222eb25928157c76b7b2066f1df41d6106a80c92eb250a8100a881ee20fe4075a3266060e81b68063e81c7506f8dba01a70065b002618d41066f4197706ae5fd5dec1e2c766075c01f01a7f7f407cb419f30ff060cc1a77075e01d76064c4ccea2e0ca81a7b832a0402a08481076a55daeb24ca81009f01b74078ec1be306e903e0a066c01b2047b079c41da92770fa079f49b42dc8d81dc1ee000edc5305e88018c8401070b51c1fd401d88501a76b53b053e801d8c4017eb2e2077f81a291c0258c481078bc1dfb0db9318042b419614667b4065e5c64c828106ae01ab0071c419660639800ef27306dac1bba06dec1bec06fc1388197b060ac2b88b41b9de91a46064f4da48007631205dbd9b81df9115cd34f448af4196606891d258c68176d078a81df676c064f41ae37b05f2719430a04db539000eb06d9c1bb606ddc9bc1b7606fb01a9dd91941939119addb12f8014c80c13640a942a07394025c8441077e01be60609418232b3079073e81f2106f881be4061a4186b6b30b142807c99abc1a216a31e52691ef1ee001b7426c26b4280738d2ec1f20067f01ae23c206f850061a01866072f5ad05067a87009ac1b63)) (cond (Nat.blt j 30) (cond (Nat.blt j 29) 0x1001bfa3a1001bf93ed001bf80759c006fd81d7a001bf21bf001bf10b9001be4274001c327f2001bec00ed98404006fc0032e594100b94036a54c1001eea7b600b8c036a14c1001ee400b9651040072995fc006ed81be606c067c9d412f41eb313c12d0cee81b2606c9018393ce069d801cc4081079d8006f90af04e01bb40728c1a8e4bb07ac44e82dc9d89901b602b75bc6daa11ec1ca5064d0b57c116b1d898e4025cc841067d41afb63a067c41e2e6a36a1276a4d873a0419be062e81d6300ae44d41bb1072801b215790672d2e01eae1370b427306cf4ad018b753b075881cb6064ac30ae066f5d24c8681078f41a7636e079c46001baf07b942c849802a5cd81671264067c1ce590a81066e41e3c06bd49b9ce508681066d8006eac3b81f350a80669419b706bbc180006ea81e7112e0ad26c1210ed0679858c182d078f418b0534067f18070e419240dce5886810ef069a41e38078d81e6a067ac19a3065f43a59b1fc12882981aed066d5e001ba8079bc18ae594c83ac19b0275074dc3a01a6a079a402af06edc4ace741b335b02730619c1b752aa071c01bab068dc23691225a0004a81bb60608018606b46f506bc01b3e0bf061c81ca10649819e246212c12e06dc0706e812f41df5077ac0369cd010da3218068ee58a81a3b862a068ee50a8106a8c1a7b06a952d9e892d019e16f4 0x41cf8076d01e6406fbff950ca412e8066a9306a809f01b7875e98006dfc19c1e81bb5079b018b90e506ee44c81b41901a21062ac1a737e600ba867041db31c1bc1bec076c4510019084817a300a642505e8400763c817b07ef41a7d0e10699d39c1bb512e069060067f418a7069bc18b506dcc1df2077c01df47bc327003801d41bb206538717607fac1aec06ed04b4a841fac3e8061c018b422207e881c019c1c81bbc2e22e4076dcb97b63f16c1002f81ccc145d01fe906ba81885e01fba06de01801a7a00b5425041db006ec44a89f81fa93e5062c47fc1a8ea94b41b297f62e7fed950905df41cff06586db54a04aa8006f06eb818ae0ba181b747019a411ec9aa41b6c6ab069882064b0b801be26ce9c1b2600506dcdb0668c300a7642041f687777b006da9de01b01b41bac1257c1baa7418ac0b807db81c7f073e41cfb07fa01aec06c90ae8e941be000306dc41b01bab1247d6067cc187d781ba9741a41bb3062ac2dc19270639d6ac1c7e074981da406efc8e4197b2bf44af5a901a3f839642a041b685696a72ac001a81ba91227540b5068ec18a2076064941fa7070d8032657b00c9418a900c9018bc00c8c18bf00c8aa3725a8100c815dc02ff063ec02fe0648002fd0fe00bf2a36d9281005d8eb002f91f500be01bbe001bff3f5005c81c37005c41c6e001bfc4ea005bc1ce6) (cond (Nat.blt j 31) 0x419a07290064321040150c8c1074a41cff074942068f81b307b2062a1e981be67b600f4018f123f0a08434f4063b41de2076a02e550e01067981bec07a8c197c061a5ef4186a364061adff41afe00c34e141efa063bc8f41dfa5f9073d818eb063d45a019770713b116d4f70ed7618041cb506be18b41f41d2954db92a06176e4a813aa3a9009281be7079f81977063ac8e41df60ab7e80650a0c94984801fe7078881aa74fe065cc18e7071d01da2072e3f250424186b942a041ef007b980250c5417f5068d81aa806bc018ba43c3350053201042e54c201002079c000c197400207e003b828dc06f884ec1d81b41a2a062d01a7c5461a407fec1ff906d981afa1c6cc6f41c3c101de50c1fe006a071bccf21b714a8133d003b02841bbc079cda4c6881ff706be01c01be0101ff906d9051bb5300deb41a76066d8c060dc00a006efd9486841ff60eb0c1ff806d8c41ba06bdc1bc4e01cc1a81a27062c41a79062fc8b41fad07b34192b33b2ff001fd8446801ff50c1af406ef83a83b69c20107fd81b611b806bd41b44d8aa81fb53f10710680689418af062f418222a95392fd068ec19290778000e807d58f17e07fcc1af406c0eda738041fbb069cc1bbb1342a807eccfbc6841fe306e06edc1e6e06ee41b01e41be3062ec1ba1069066c41aa3068b4b0dc6d70708da6149818fb072b81d36 0x400833daa400c4184d00101961005582d4015006eac0153063fc0181eb6006081e7f0060c18fd00739024d06288018906b8c01819c19b6006066372005069b801818c1b6900624a2cd103d401cc5290080ab0070ab0060ac00679488015d3c01019f30040a300307600310cf00083678002515d405545818f726572c0a09c94fa063cc1de81021a20ab062d01d2a069840515213e41caf3019ec061b41bf207aa419a2063d89901e210b67f386b932a041ab97b50114d24018f4262193dc18f0076aca067a8186b141dff06fc01ea7)))))

theorem ok : empty (outer blk 32 700 33 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_case3Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 32 700 33 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1436 : CC8.value h 1436 = h 5 9 12 := CC8.value_turn h 5 9 12
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1930 : CC8.value h 1930 = h 7 8 10 := CC8.value_turn h 7 8 10
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2749 : CC8.value h 2749 = h 10 11 13 := CC8.value_turn h 10 11 13
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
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
        exists_eq_left, v18, v564]
      cases h 0 1 2 <;> cases h 2 3 4 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18]
      cases h 0 1 2 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400]
      cases h 5 7 8 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1436, v2749]
      cases h 5 9 12 <;> cases h 10 11 13 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1436]
      cases h 5 9 12 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1930]
      cases h 7 8 10 <;> decide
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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,false),(3038,false)],[(3021,true)],[(18,false),(564,false)],[(18,false)],[(1400,false)],[(1436,false),(2749,false)],[(1436,false)],[(1930,false)]]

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
  (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1002f7b7148241002efb7108241002e7b70c8241004cffa884241004c7f2884241004bfb2884241004b772884241004af2e884241004a6a5c842410049ea588424100497f94842410048ff148424100487b1484241003ff71484241003f72d484241003ee99484241003e7f9084241003dfb1084241003d72d084241003cfe9084241003c7a9084241003bf29084241003b6a5084241003ae99084241003a7150842410039d9508424100397f8c842410038fe8c8424100387a8c84241002ff28c84241002f6a4c84241002ee98c84241002e714c84241002de94c84241002d594c84241002cf90c84241002c710c84241002be90c84241002b550c84241002b83f72e601002b0372ea601002a83f72e201002a0372ea20100298372e620100290372e1e0100300fedc10400a007f00edcb404007d00edba504007c00dcba404007900edb8504006600a98750403403aa194100b00ca8650403802a6194100900ca7650401c02e9d94100b00b876104024400a87650401c00003fc100a87630401130098765040000000f05000987630406803b2554101800cb95704058032a55c1005500326144100300a985504024400987550401c000007c100987530402c0325950100000033c1008765104018032550c100400c953704000000ef0403254cc10000002fc10042101040000009f04000023c1 0x10099cc85d42c10099485d502810098d085942c100984c85942c1008fc85950281008f4c85502c1008ed0854c2c1008d86f7fb725641008e7fb6e5641006e7b72a5641008d7b6ea56410089ffb61d641008947b3b2a1d6410088c7fbea61d641008847f3aa61d641007fc7eb6a61d641007f47e32a61d641007ec7daea61d641006ffb69d9641006f7b29d9641006ef2e9d9641006fb2e5d9641006f2ea5d9641006efb61d9641006e72e1d9641006dc6cb6a1d9641006d46c32a1d9641006cc6baea1d9641006c4783e61d9641006bc6fb661d9641006b46f3261d9641006ac6eae61d9641005affb7292410069c6daa61d92410059ffb71524100597b7295241006f3fb255241006e8587b7255241006f7b6e55241006bc6aaa61d5241005daa6195241004e7fb728e41005d4692a61d8e41004d7fb714e4100694682a61d4e41005bc5fa61d94e41004bfb7290e41005eaa61d0e41004afb7150e41004a7fb728a410049ffb714a41005fbfb254a41005d45c2a61d4a41004fc5ba61d94a41003ffb7290a41003f7b7150a41005d3b2550a410058ea6150a41003dfb728ca41004c2a618ca41003cfb714ca41004eea614ca41005844f2a61d4641003b7fb714241004f44e2a61d42410049c4da61d942410039fb729024100397b71502410038fb728c24100387b714c241002ffb7288241) (cond (Nat.blt j 3) 0x100dffb6ff16c100cf61dbb16c100def6dfa96c100ce61db716c100dae1f72968100da61f6e568100d9e1f71968100d961f6d968100cf6e5f296c100ceee5f196c100cfccea61f196c100cf61ee5968100c9cc8a1daa56c100ce4cd261e996c100cfb257e92c100d876ebb12c100b87717b12c100cf76e7a92c100af7717a92c100cd3257a92c100ae7727952c100bc21ea5928100bccc8a1da552c100acf71ba8ec100cab257a8ec100bd7217a8ec100ab772794ec100aaf72b90ec100aa771790ec100c8255328ec100bfa57290e8100bc261e94ec100bba61e90ec100ae21ea58e8100ada1ea50e8100ad21e990e8100adcb9a1da54ec100b921d254ec100b8a1e550e8100bb3257a8ac100baa55328ac100ba254f28ac100b9a57190a8100b925718ca8100ada61e90ac100ad261e8cac1009fa1ea58a81009f21ea50a81009ea1ea4ca81009f4ab21da54ac1009e219254ac1009da18e54ac100a9a1e594a8100a921e590a8100a8a1e550a8100a821e58ca81009fa1e54ca81009f261e886c10099a1e988681009a49e21da546c1009da1e54868100a8e486902c100a85486902c1009fcc86902c1009f64868c2c1009ed0868c2c1009aa61e882c1009dc8690c281009d5c86542c1009cd886542c1009c5086542c1009bcc86542c1009b48654c281009ac8650c281008ea1e548281 0x11631e33bb40e0d85438045fb63fa96810fd87380400692b5129cb7ea6b0403b2e141cb8ea6b04032e1dc100b8654043721d2010b8543804af29950c641a654329041d0c4201074321806994c424137f0b85318044d002393b56c3ef2e9952410bc3ba0626c2e03d83fb2e201cb9ea6b0403bd3e57d34170f7602dc3fb262010780dc972804cbc03b729c1eda6549042840372618100a654304ad571a317ffea542904ce02dd486010b91c36e1c60100b8712043721c6010fdb718041c76ffb22810068469cbe44f400e8220209bb73faa6812bfa9952413fb062007e4e84df43f72a2012c032ea441000007f04d000005f049ac387b29952410a007e0fdc98804994025950c13f36ba9950241ea65429046e85b82e1c8601007d87a050b8003fb2a2010feca980489c7cc00000fc100fe7b6ff2ac100fdfb6fea6c100fd76fb2a68100fcfb6fe62c100fc76fb2628100fbfb6fe9ac100eb61ff29a8100eab65fb1ac100daf727a9ac100f9f6e7a9ac100f976dfa9ac100e8b25fa9ac100e8761fa9ac100dff21fa9ac100cff73b29a8100eef6fb29a8100de61fb29a8100ddce9a61f69ac100ed8dd61f72da8100dce1f729a8100dc61f6e9a8100dbe1f725a8100db61f6e5a8100dae1f6a5a8100da2e5f29ac100d9ee1f29ac100d94dd261f29ac100d8cdca61ee9ac100df3b27f96c1)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x7b29482413f226a00c53250403150941ba6c52b06ea714ec1ba9c54b0436e9920100dba64048bc8b49f49ec2b01d908601643a52b06d9314ac10db64380400ef0e30dca988051b4032ea4c1003a42f43851d51bccac6842c43885842b02e8b13300dca640491220ac0dc974804ee5a1ff1fd1d9eca542904da92cc29037294e016c29c189d06c06300ca325041f4ec01aa5d2886c13350d87418040608acfac69401783220b80bc0c2f49d974cfa87d800bf0b30b00b71770b82b543107e1394371331370a2321465402ee997a92c12c2ec9d0c542e5c86013e700a4325046e880873218065ce90ac10dc97380725f90ac197ca42a04ee772bf92c100bdc5b42b7a9950e410754328042bcc3fb271a65e43b041d94ca01002c02902842a05a02a44a01ccbc90d90f03a81d0e88447d0fea965429042a8361c8601145c8790ee004330ad0a107e0a51650a61250700e707137f2efec965490403b259410690a91e31e13330ccbc5bc1d5086013b40109d1c400000bc132416042e0a807c0790a00a112006b0e206c37a0660a61ee3a807200b7654046fd0850bc1b01b43b41b920691f1dcfea6a043fa98e01ec65429044b837194e0100a653106df719681443fb2de011d918bcadd328ec10db8748043f6dd201dbfea8a0401563b501188544692e37196810db873804043f00985430403a94d41 0x168d0f93a81f20fed84806e9b152c10da64280436990e0187da64a04ce421d0860174a962a05d254ca8132675b0600aa06284da63a051dc1810d948681063084310804056407417d3a034e53817137a2303623a44f03760dba7380402a5cc810745018d60623f62b22e62b43205ffb250a415060fed878047887e828984384726a1f698e8171ce548681087310804053c06c17516922837c4e8409e1d2e0441fcac0bf81d8c86016f2ea5524123a2ac2fa0a12b22b006c30aa8be035d886013750feda880403b698c133558807c0dba6380699314ac1a64c53b069b250e814630764318050e548681014c01805a44f47f0dc12f11062cba9659049fcbb43a988601cba953904ac7fb14ca4136a0771610dca8380402a60c8128ef81b2e9b14ec1439fec5209043698c601d8ea63a060e548681316520a04360c420101213b12f1ee3624aecba9529049ef2ea5424106bfeca959044d0372992010dca6380763b29a81d7eca6a0402a5900100a96300436190e010fed748058ca542c1643952b05d3618e8107432080400929004f11272f37c4a8032a60010fd009765104cbcc943a1a2ff1bb2edeca9659051e9389398032e9cc1eca950907b2a55241eca952907b2a54e4100dba840436e9ca01ecba9590479802a5c8810fecb68042e8a80bf83e036e1c2010e407c2332632672ab26f2212a1) (cond (Nat.blt j 7) 0x43c92f4c08742080429d7fcef8ec0029908810a9642805ce990a810dba42805906542c10720730874328041d00250c94116507532a641a0436e8ca01017990995c87cc82b23e43f81200760f80b80e7341f9d2a4ca8174a632a0593a23a606931d298868143a621a0418ce743a92b04f403b11493017803c10815b07b56d192ac3be26207362ea714ac11233f53f106f0700a62bf0b32fb0f90f10b10e00bf69b00a521204371d06011246c36e8860107cbac532a0580a1381c9c00a742104f7c36e90e0141a920a050e948681fec92090421d0c601743c92b05d2a58e810843218042f6136e8e8141a320a06e8f14ac1016b86ecf909e8eb0fb94e8f801b01b42b81c41d4ab83802802bc288bb21f6e92812ab17eba4c52b0590a542c10b707a2e507b06f5cc69082816005a90b93e95351b657dfec5429043b0ef89d0e98ee819819d8641bcaa02e81e81f02a12e02840314c90106a749521a04015084c10053213042a5086010630cb84a845d090af076430804af0d06638f4005a126d1ae37f3e152d3b37c2cc1cc2850d421d04201416520a04029904810a964180436e90601649520a06e9314ec100a74310421d0c2010087434050e5482816aeb250e8131a640a0436e8c601015c82886acec93f85fc2d95988f81ccea0dc0e902b02b8cb836e9d20100a974204288188190eb1942443c 0x44ccf99c65482810d871080406372702643234775e31373ad13816912946d4354691711733f31e03a73f50ff12b3bb0f8183f8cdcdcd1cc4805dc5e05e85eceacea4fe4fdc3f45fa58f14ac13aedaec96a044d036988601a63c52b045d43f8063216226b23f2fe4725be13346843046416c16e3ee0f93320e216412412613217d1346260ab1760e100eca6204d4691ba3a13b53a33ef1263f11741783a53f30cda420fe1760a917306f1a636f32f22213d008f4bf11c16f03dccc04c03fcda84803f1580062f13f23c2fb46f5bb13016112146542d46116916b3eb1b837f3ed0ed0eecba951904ee04b8361cc2010d8731805ce544281739520a0401d8c40173a621a07fb144241120a63c51b045a03c4062523e23243b2f14234655b14370b50b617023a4610ee43300dca76043acc904d83d83e17f03942d8af834f84e63fa0bd16b0bb649532a04c8406221324625ae5f607b2ee22f4202a40b5134fec965904a94594acc3a0c850cc4ec3cc4884843e41e4032948c116206152c00e542504becf0732fd0740a62aeb150e8107000a73210465a13bf07643280590e542c13b5060061bac932a040394c941321005d0290c860133112300b8888cfd10d96890a02d03dd388291087dba3a040298c8013e417073a942a0473b306973a421a041a42d805f143157d1fe1342bd3ef4230af1230e3))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x47f839d1d83a0036d2ae47f4e162d1a24b74b31bb1bd43d16842122a3233a100ca543069b150a812878c4c8029508810e30b30a91250a143800543250428c28801ab53e3a8dc5fe3b055bc194c86015e643e5f8da9e32b0402a484810654328042f1486eb150a81019d4ab8a892acd851cd2d588529c4944984f0dd469c59c5a52c44f92e43fb662014f806300edc9104e4ab2f72fb32d125494ac553500dc53505598194c820112a46756d1281b8964c32b04db8066f17f4af5fb33b27c46d2f11224a54a112d12e0ff1201a116116f523195fc5a04c83a821c3ccdb43c43c0066e27b33a4ae5fa13536e1a016052213d3a8132431520b045aa5b150e810a9631804066a4aa5f63362774682ec1621ad0fd1ae13136a47c12817c13c16a1ac0c1f01f41f81fc1d659314ec10f006c06e5ed072019a05e89d52a17d04e94d10da59314ac13650a20fe019985d89fc9cccc92997c859d1f11911e06806890885e04e04e86c49ec7bcfa8213b2c6a5016e37c16a6006652723314a55f11653bb16617713747b46347717f1a14211ee3b542312d1393e912612c3654a112e66ad76ec5b0761bb16c1da9ec5b045b036a5920100d874204df831a73b816916c2314225b80da932804688026b32a47e5ea13f5a63fe1a20da942804016c26947232843a47c5e846e0dba7180402a5c48113a56a 0x106e33a63e4e84f006f27836427907206a07097ba42a07fb1082413ec008a08a41c15c5132037d5256a13273e72ee3a96a75210682f76b56bb3a73a33790dc98380403b7284156700a983504180bfcd90036e1c0114d84efea5950241965ca4b052fd39c037291415a826e5ec26f6c02214fd6792ff3bf2e63a167f6ad0650db953804426c26d06bfeca42906e57292c10199d986e7294e810db93280401fa061562075420805be09d803150d4126c00c543705bcd3cd9bcbd4ed4af0ddd9d5ab5a8c9d96dcefceed2cd89d887fb1042410ba72180498002a5c9c13f83498401cc858123f1a74b72652690b9532806e714ca8100965330699710ec12b100b965406e57106c133d009531004ca036e4c6010db921806e7290e814675a70079c7a0f42450bb1391980b98e98ab4da1998ad8afd9e899c8d86362338332232314a003fb294123797ca52a04afd690c88e8119a59690ac107652180401e3292ec3fb6a6012e03a02ae32e7d2f98e8a9cd89980029951414bbfeca64904032994c12edfec65490436e5ce012f5b97c42b04365c860101aa8b8c000013c11f42b61bb52d4e94e54bf3756a12be4a76351724bb17d1aa17017b1e31671e5168465540195088106542180509dce550a810b922f0e8721804c9cc94cb4cfcceca1403b1514157452e5be4763e4ba6c42b0402988481) (cond (Nat.blt j 11) 0x14287265f23765f000dc87204fedf71dfc3e003295181965c54b06997152c143c43a43443007d3ea07f0be37d3e672e0db865804036e1c8173a43c3be0a30e60db97480456dc87c543a06e7150e810620a50b50095322041d9a75a9019c18c1901a01948c41988c8077907e5796f537b43b3623fd6fb76300cb533069950c2411a56d4ca810aa0b10095212054bd9fc86036e50a010095422040434374335006543505dc41d95c5bb4ce8fd5bcc1e40194c9413350943218059e57aee5314ec10db94180402550481a65410905952886c11bf6621b960026c36436b00c65430509019419d0a8ce82f55a1b90cc4fb1ba837150e017613714e8132906e1a9009a5d942c15842a0d9d09ccd4ed4399595b84cb8fa5b9d6c5becba01c81d50c2010754318058009543004b996a6542090595290ac1ca6542904d98019509412ba5ea1ab004320104eecec4dfd99d4d9ec53a05a5e670364c82013f937b0600db94380428b2e550a4119952882c1feca209045b94ca2b0451ed0701ee319420a0405346b03363f62fd3b86b612e5728ac1b93ca2b047a41b07a85014c5ab4cccfccbe8ed5acdb858a57ee5ce886c11e8431a20b04c655028106a068008c41e0ac15e5a0b7543804ac14b1aa0cb8fb8bd4e89cb14a01bcbf0df02b41c14a9af182ad5c3714ca0187dc53a04606fa65ca4b0729950241 0x1653ca2b05235038f01fa4bfc5992f4ff44fd7e599c03214cc17fa0772af365510b10ebfb29964147b484b02e54c2013dfbd2d82e594a010b9653805de9c8019fe994ca41765653a42b0594e882c10b9521807b27e9ac10bb4270db853804df6e1728ac166b0d8521804ecf63b196813b00b9543805490db5c99bf94a3b1be92c100bb8fb18e18d9e80fbc3ac3fd8c16a9cd8ec96a04d983ad4a43bc06320ff3ed001909f1f9c4c979dd8cfa52a4ec11adda58cdddddf430ec4d1fdf6e33640949cd8cfb0da03b9bf400631317765e67623e84a83af46a76827b0db983805147d75b84d881a403294d8100ca65504389f8c3a036e612015be1253b23b4668365641c8e9595298ec14e3eda5439043b41a003194c4100dca5604037299810dc6328043715060107352b7250710726e53a00d841080435d4860174dc53a061254868100d765404ad0290ac1ab002b93b76234773a7621673feca549040329944100ca5450403294cc100c6533052d836194e0100d873404361cca012a656b06f0d8321804cb660e90ac16e1003d56a9c98eb11b0dcd0b9cb17d9ce91883c836e5ca016a53264e94f96b3081c42c0ca9afc02ac0f35a40eb3aa46a3783f81295a872437142c72a7384bc0d95438045bc5c367b29681973a20b048f01bc1cc02a72a87a40ef37f5a00e73a64663743f43755a472036d)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x17f20b100ca6450454f9742e5e73d3be5b15b376b77b0a93e26f130bedbd44d7eca5a0763b2968133833d3f636042242400d886a5aa94811806898f9ee909d389f81030ab96ca4b05fb50bc2b13d42d5ce4ee96bdddcef836e5c6011036e552015737311255b5971a20b047dc033d1a44fb7d559fa4b6397b543b4224bd7bb4f10b17353b61075a97630bd0b03fc3fe6b50d8740804e865d2882c12a6121125006855e081036e596016357b14374f73fe4b97b777f77b5abb96ca3b040337145f98cdebd0d53d4ff12dded5a859fdaa5fa72e595241a96543904eb50d84c92acea4ec99dd7c4b98eb95c5d9c4cc4e01a44d828d4d6a594ca417a6500332333545e93c50c50850a98b5f94ec9185707c2844a74a31316f16b96a916f965a43b045bcea16c94f294a8100cbccc05dd0b99e93b98a90f944ae1d0c59c91882b9ff0ff802a551c16777e13a73ac76312c5eb1371694262e03a856b131fea4209044b13d018837258a0186b942a043618860172501fe0ca85c50a13a18910e059108d199f30fe01cc03294c8100a653704c4a66aa6be3a74e238f7a872e007521004fdd242b3a76a7565563465439feca32904488cd0ed4ebcadd6b94a99f83b053b75360db854804f9195328ec148f95376a762514fbb1be8ec100c893810805899a99d14814d8dd8dfddd1ce1cc01d4c86015396b5 0x4fe58aa5e90ca815af7b31e23f700e4325058b1690e007c1a847a1c4f91a30776a50608529d59d1b94a41827523129537061bc18351ac511a0fb54ca3b04595b542a0402550841170009432405ddc73e91005cf1eb4a24f4282854d158918c4a9a81ff11a549018220725321a70a64726e407c07d4fe124146eee7194a817a92ee0851317e9180541c07a55812804ca1f6e52811322f2133001b879d9f1fe11f94f9195481ff84a18d9e9ae5328ec113e12812902e728ca81b9c632a05ef15b801e26777f34795394604fb0690db98280402a609417f76e173b7275fd654a32b046bcfd6e7290a815fd006f59c9fb91d14d10ed3d9fd019095241794644e66b666e1b51704f00ea1ba670078061c0032a4c816bd3e900954340402550c815a3136144e831791a90f61737ad12f739421a044e8c9801a913c7e3009732104ef0036f1b666b7e746d52d4344ef7ed7424fd17257f6b71296671ae4bf1694e91b313513b1340021b50cf9d6a806c6d19a5f951ad4ad0c93b5fadad5fe5d958a438458939c036c1cbf5a5941b36641ab46a52a4384b81e96687e46b66b46ba6ee7223eb6f216e77e3e96f812a12b360d9eca6a04d81dc4036195010640ae0d8541804ff0f882c03f10a1033f73f42a2ff363963ba2b05d3658e8100bdd440e0681ad6627be46452442b4e67e41a64346ae6b46e8) (cond (Nat.blt j 15) 0x1441877529061d5b8dbec194eec83bd379625112e8ebd89ccdd28b2e58ca4172256e0660ed8748040063981993cd6c9c9818723e739b81cb818746fa16a6a23f83b87b26b60a9632804346e57f56b765b96c53b0404f05af723061bcf91a94edd99d8dc183b4260018434ef5ae722061b8ea5ca0c12610c86410619596217004f90d6b80763149980793dc00001bc14eb73506197f29952411e01e11aa4b14f66a846953e7fe4656280018bb69b4e83ed7237216fb5a76b900ba9550402ea54c1ba953290418660dc984804186300cba5505ac17c9ba8ed8edcdf4ea0df04e85998b1d0e54ac1843952b056d19c0c43d0d8743804e6236335b15e95f36713bf37b3a200d7653046fc5432905fe7150c424156414fdc1d8c4201198e54868111f8803579cdf0fc4d817fd794de19b4df49ecfd1f85eed587b5bf16c164db52a043b590e01008060f496e156352d0ed84380403b714c17276f52390065724b36e6060cbf2ea56416e74e50ed87380518fb7f2e2816bd00267a00ec47e12bc183d6f96ad6a956f060a47c11d91f53f48b81fc19419148c41a50c5bc7cd0950b87d1f8d3a4ff07dd6d423fd3fe1ef1f57bb1a7573007ddbe15b92b83ca654390508c2c50b9fddffd09478403ad0611f56aa060992b15b11cd4b81f155836e60601060ac18395271f11214fd15ccddadc8cffa62908681 (cond (Nat.blt j 16) 0x403b5950196dba3a043b550e016e9536062f54e000620e60636ce488d4187c196a93b8196900cb967072d950a416260c3b61c6016ef23d6a713500184b78e281e038907d7fa65429053a44e72e7e9ac122f061d9ff05b3b63e9ac1edfca8a042f04945f44985f0884183e0026018650022078000c1cd79400819300040639c010300db9840400d79802c2d55c40449154a404127ad00f1ca88038652f00e062e003818802a6114100c06123800b5fa00a72f0097340087750077a00067a90050638801018e700353200306700253b018431642812c14b9d85cdd7b51b018ad00ca97005088c4213e74fa57a1246206bc27c6a0132ea50a414630096421041866465001f10b5507d4ac4685e93ff57524a52a73d062a4ff583f13d8ed3b90a519cf917f4fb19ccff8485aecf941b18e4f8dbe55f41e03b298e0107806306763463a942a05aed188fac4060bc20720702c1829464001e993714a8106f0609d6b40077428401e129d18d790fe83b298a0100a6421055b8032a59c10dc964805485cd018a03f43cfa066324e542043e3bb5f437307071bb9cf018a26f27bc7a233636933c43a920a050f2e4b142c1edfcb6a05936e4a8106700706f47e43a5bb6eb56f4fc72f061ec1adcc54bd2a0972906d00306d600081b07d80115e800c18ab002062b80063a41a4a4f63fb73172b7295b56e7 0x10030920037818ed004180641dc032e5141004b43881c42b1c69eb7b7f262815356f872c063a99f001420028c1bc1c829c1fc1d84a81c01f990a907a0e207712762862c62a66806580ad1fe8183606099fd0a92e5728ec110ae59ac0254c8015ec2be105a14b000a60bf07306f07c0a41276bb1189589d995fc4aead97292c16e6668fa65439057a400684c28d2381b01c01ac1f41f94b4189bc9bc1c91cabf290824100b95410418a22b54f52b312b6e85261b20649004b00780b71210b906534280e0723c1f81f41e41ec03f728c1516e979818d56200f87218043f03b590a016ec6ea6fc6b2063832e90824100ba421065b6e928165dca4a04d403b594e0164dba3a045d4df46a018fa002063230003068062e800819018bb00306d52100206c2ab001b9a581c418c1a43c82a819c1bd212b4fa5b6065d4e3d8d036d94e0100db652053e402994d4138d0a96f57f7061d402e8c94124186eedfca9a0569fb7f29a810ed965805536e8a81)))))

theorem ok : empty (outer blk 17 700 18 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_case4Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1.H4]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 17 700 18 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1436 : CC8.value h 1436 = h 5 9 12 := CC8.value_turn h 5 9 12
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1930 : CC8.value h 1930 = h 7 8 10 := CC8.value_turn h 7 8 10
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2749 : CC8.value h 2749 = h 10 11 13 := CC8.value_turn h 10 11 13
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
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
        exists_eq_left, v18, v564]
      cases h 0 1 2 <;> cases h 2 3 4 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18]
      cases h 0 1 2 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400]
      cases h 5 7 8 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1436, v2749]
      cases h 5 9 12 <;> cases h 10 11 13 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1436]
      cases h 5 9 12 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1930]
      cases h 7 8 10 <;> decide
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


theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H4 :=
  OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1.main OMACombCase1.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_case1Proof OMACombCase2.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_case2Proof OMACombCase3.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_case3Proof OMACombCase4.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_case4Proof
