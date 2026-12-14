import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-! Split the case by a decision list of fixed values: part i assumes that the first i - 1 listed
conditions fail and the i-th holds; the last part assumes that all of them fail. -/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1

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
  ∀ h : C, packet h → h 6 7 8 = true → h 7 8 9 = true →
  ¬ (h 0 1 2 = false ∧ h 1 2 3 = false ∧ h 2 3 4 = false) →
  ¬ (h 11 12 13 = false ∧ h 12 13 14 = false ∧ h 13 14 15 = false) →
  h 4 5 6 = false ∧ h 9 10 11 = false →
  ¬ (h 1 2 3 = true ∧ h 11 13 14 = true) →
  ¬ (h 1 2 3 = true) →
  ¬ (h 2 3 4 = true) →
  h 7 8 11 = true ∧ h 11 12 13 = true →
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
  ∀ h : C, packet h → h 6 7 8 = true → h 7 8 9 = true →
  ¬ (h 0 1 2 = false ∧ h 1 2 3 = false ∧ h 2 3 4 = false) →
  ¬ (h 11 12 13 = false ∧ h 12 13 14 = false ∧ h 13 14 15 = false) →
  h 4 5 6 = false ∧ h 9 10 11 = false →
  ¬ (h 1 2 3 = true ∧ h 11 13 14 = true) →
  ¬ (h 1 2 3 = true) →
  ¬ (h 2 3 4 = true) →
  ¬ (h 7 8 11 = true ∧ h 11 12 13 = true) →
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
  ∀ h : C, packet h → h 6 7 8 = true → h 7 8 9 = true →
  ¬ (h 0 1 2 = false ∧ h 1 2 3 = false ∧ h 2 3 4 = false) →
  ¬ (h 11 12 13 = false ∧ h 12 13 14 = false ∧ h 13 14 15 = false) →
  h 4 5 6 = false ∧ h 9 10 11 = false →
  ¬ (h 1 2 3 = true ∧ h 11 13 14 = true) →
  ¬ (h 1 2 3 = true) →
  ¬ (h 2 3 4 = true) →
  ¬ (h 7 8 11 = true ∧ h 11 12 13 = true) →
  ¬ (h 7 8 11 = true) →
  h 4 7 8 = true →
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
  ∀ h : C, packet h → h 6 7 8 = true → h 7 8 9 = true →
  ¬ (h 0 1 2 = false ∧ h 1 2 3 = false ∧ h 2 3 4 = false) →
  ¬ (h 11 12 13 = false ∧ h 12 13 14 = false ∧ h 13 14 15 = false) →
  h 4 5 6 = false ∧ h 9 10 11 = false →
  ¬ (h 1 2 3 = true ∧ h 11 13 14 = true) →
  ¬ (h 1 2 3 = true) →
  ¬ (h 2 3 4 = true) →
  ¬ (h 7 8 11 = true ∧ h 11 12 13 = true) →
  ¬ (h 7 8 11 = true) →
  ¬ (h 4 7 8 = true) →
  cupCap6 h

theorem main :
    H1 → H2 → H3 → H4 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H4 := by
  intro p1 p2 p3 p4 g
  dsimp only
  intro hp h67 h78 hl hr d1 d2 d3 d4
  by_cases c0 : g 7 8 11 = true ∧ g 11 12 13 = true
  · exact p1 g hp h67 h78 hl hr d1 d2 d3 d4 c0
  by_cases c1 : g 7 8 11 = true
  · exact p2 g hp h67 h78 hl hr d1 d2 d3 d4 c0 c1
  by_cases c2 : g 4 7 8 = true
  · exact p3 g hp h67 h78 hl hr d1 d2 d3 d4 c0 c1 c2
  exact p4 g hp h67 h78 hl hr d1 d2 d3 d4 c0 c1 c2

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1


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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,false)],[(2475,false)],[(291,false),(3038,false)],[(291,false)],[(564,false)],[(1931,true)],[(3021,true)]]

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
  (cond (Nat.blt j 16) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x400f209875380400f009874380400bb09864380400bf0dcb9280400bd0dcb6280400b80e809876280400b90dcb5280400e409875280400e209874280400e009873280400ab09863280400bc09875180400ba09874180400b809874080400ff0a921080400fd09821080400fb0a721080400f90b621080400f70a621080400f509621080400f30b521080400f10a521080400ef09521080400ed065210804007500fdcb404007300edcb404007100edcb004006f00dcba604006d00dcba404006b00dcba204006900dcb9404006c00eba9504006a00dba9304006800cba9504006600cba9304006400cba9104006200ba98504006000ba98304006300db87004006100ba873040540372d88101800ba9670401402ea18c100c00c876004029700b876404021500b87620401802a1d801004500261d90100000003c1440261d8810000002bc100dcb520401002ea55c100000017c100ba9550401002e1d48100000027c100b8744040000001f040261d10100800a654104018025950410040086541040000004f0401d95041001800210c84101700c4315040540250c4410130084315040440210c4c100f00843110403401d0c54100b00743110402c0210854100900742150403401cc844100b005321304024800432150401c600432130400c0108400100000023c1000007f0400000bc1 0x1009ac9ab210c8641009a49a2e10c86410099c99bdd0c8641009949939d0c86410098c98b5d0c8641009849831d0c8641008fc8fa1d0c86410021f8002124008ec8e83d5d90c8641008e48e07dd950c86410038fb6e602410038878baea60241003807836ea60241002f86fb2ea60241002afb6e10241002e86eaea610241008ab710c8241008a39d0c82410089b5d0c8241002c86caea604241002872e104241002baa610424101fcb741090401f5fe431090401f3fd431090401f1f7431090401efc74310904017d0fedcb804017b0fdcba80401790edcba80401770fdcb980401750edcb980401730edcb680401710dcba6804016f0dcb9680401630fdb7680401610edb76804013f1690dcb7680400670eda7680400650dca7680400630fba7680400610eba7680407c36e9da01004e43b65da01004dc3725da01004d436e5da01004cc36a5da01004c83b61da01004c03b21da01004b83721da01004b04e43ae1da01004a84dc36e1da01004a04d432e1da0100498a0da87680401242032a1da01004884c83661da01004804c03261da010030f90030ea0020ef0030e20020e3003e44a42a61da01003e83b72d601003e0372e9601003d8372e5601003d0372d9601003bc3fc261d9601002125003b03f0261d9201003b4372e8e01003ac372d8e01003983d8261d8e010039c372d4e01) (cond (Nat.blt j 3) 0x1008cb2e5d5241008c0c92ea5d5241008bbfa1d5241008b3f21d5241008abb21d5241008a3721d524100cafb6d9524100ca7b2d9524100c9ffa99524100c97b699524100c8f6e99524100c872e99524100bff2e59524100bf7f219524100bef72195241007a0ba3aea60a4100798b9b2ea60a41006f7fb26064100787f6e60641006ffb6e60641006f7b2e60641006f3b6a60641006e8aebaea60641006e0ae36ea60641006d8adb2ea606410059ffb2dc64100acb2ea50641005ffb6e10641005ffb2e10641006b0ab2ea61064100aaaea5d0641006d321d5064100adee99506410068baea0c64100bbffb10864100bb7b710864100bafb6d0864100ba72e90864100b9f2e50864100b97fa10864100b8ff210864100b87b210864100aff7210864100af7f9d0864100aef21d0864100ae49f45d9d950864100af7b6cc864100aef2e8c864100ae72e4c864100adff20c864100ad7b20c864100acc3cf2dcc864100ac725cc864100abf21cc864100ab7258c864100aaee94c864100aa7214c864100a9e1d4c864100a944f1d94c864100a8ca8bf90c864100a84a83f50c8641009fc9fbb50c8641009f49f3f10c8641009ec9ebb10c8641009e49e3710c8641009dc9dbad0c8641009d49d36d0c8641009cc9cb2d0c8641009c49c3e10c8641009bc9bba10c8641009b49b3610c8641 0x1012acca9d068100d89d52606c101195952606c1011fdd0a606c1011f590a606c101285cca606c1011fd8ca606c1011f54ca606c1011ed1e90ca606c1010b99261c681010b15261c681010a94e61c681010a14a61c681010991ad0a61c681010911bcca61c681003a58a614681011acca5d4681011a4ca6106810119cca5d0681011951910ca1c6c10118dcca106c1011854ca106c100bd9949d06c1010f4bf58c9d06c1010ed4c9d06c100c9d89d4c681010d90cb042c100fa90661c281010c90ca1c2c1010c10ca042c100b99949d02c100bb58c9d02c100bad8c9c42c1010a10c9c42c100bd589d4c28100af195cc828100ae995d0428100bbd89d0428100bb589cc428100fecad195c84281009f7fb72a241009fffb72624100a8ffb6e624100a8bfb6a624100a83fb2a6241009fbb72a6241009f0df3faea6241009e8debb6ea6241009e0de3b2ea624100997fb6e124100997fb2e1241009a7fb661241009bfb6e61241009b7b2e61241009b3b6a61241009a8dab6ea61241009a0da32ea61241007e7fb2dd24100d932ea5d241005ebb721924100d836ea5524100cfb2ea55241005cffb615241005c7fb215241005bfb7215241005b488ffae15241005ac88fb6e15241005a48c8ccaea615241008f3b71d5241008e8787b2dd5241008e3b29d5241008db6e9d5241008d32e9d5241)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x1011b2a631d2c1015ee9971d2c1015a2a5ee12c10159aa56e12c1015d6996e12c1015ce596e12c101181582a62dd2c1015be996dd2c1015b596e9d281015ad96e5d281014f69ae1d281014ee5ae1d281014e696e1d281014de56e1d281014d558596e1d281014fd96a5d281010a256a1d281010994ed96a1d281014c14e59661d28100fd76e390ec100edf2df90ec10148aea710ec101082a6310ec100fbee1710ec100ebedd710ec100fe93eaa62d0ec1013e2a5ed0ec1013daa56d0ec1013e53d2a6e1ce81013de9ae1ce81013d65ae1ce81013ce96e1ce81013c596e1ce81013aaa6e14e81013a2a6e10e81013b99661ce8101392ea760ac100f8aa6350ac101382ea710ac100efaa6310ac1013852f2a6e1ca81012fe9ae1ca81012f696e1ca81012ee56e1ca81012e68ee1ca81012caa6dd4a81009968ed50a81012baa6dcca8100eb26298ca81012c99661ca8100ddee13706c1013ce10b706c100cdedd3206c100cd6dcb206c1013b650b206c1013c53c10cb206c1013bd8cb1c6c1013b53b10cb1c6c100caedd3106c100ca6dcf106c100c9edcb106c1013960cb106c10138dccb106c1013854cb106c1012fe8cae06c1012f58cae06c1012ed2e90cae06c1012e68cadc6c1012de8cad06c10119d4ae1c681012cccad8c68100ce94aa1c68100ce12bccaa1c681012b4caa10681 0x1bafdc9a04067fbaedc9a04067dbaecb9a04067667bbadcb9a040572dc9fe8b040577677ba9fe8b040574eb9fd8b040562edbfc8b040564edafc8b040566ed9fc8b04056ceb9fc8b04056adb9fc8b040538dbfec8a040567a9fec8a040532ebfdc8a040563a9fdc8a040561661ba9ed8b04053edb9ec8b04053dda9ec8b04053b63bba9ec8b040539a9edc8a040537637ba9dc8b040635ba9e87b040633ba9d87b040631ba9c87b040627edf876a040625dbe876a040623cbe876a040621cae876a0405ffbae876a0405fdbad876a0405fbbac876a0405f9b9c876a040098ac00d0dc2a590e01017d18857f2a6e1da81017d69b72d681017f57e2a6e1d681017ee9ae1d681017e65ae1d681012ffae3f12c10128f2dfe12c10109ba1bdd2c10109321bdd2c1012e76e3b12c1013a2a63b12c10179aea7a12c1011df2dfa12c100feb21b9d2c1012b6e3b71281012faa63712c1013a2dd7712c10139a9d7712c1013925d7712c10138a1d7712c101796997712c10178e597712c1017869976d2c1016baea7612c1012e31d7612c1012da9d7612c1012d25d7612c1016de997612c100ef321b5d2c1015f56cd9772d281016c5976a5281015faea7212c1012a10bedd7212c10129a9d7212c1012925d7212c10128a1d7212c101696d97212c10168e997212c101686597212c1015fd1e1d97212c1) (cond (Nat.blt j 7) 0x436e58a010ec1f21ff92c1c96e43b05494013666c1fe5620db96580725b9d2c1dbfec9a0405fa278ba5c43b05abc294c8201362ec87419059955dcddc5afb21c42410dc865804290012e6b05aa3e2203f7212010f20e65310fdba680403ea59010fa9658050d83e994e01659843a0401251275a76bf3a51968c19028bb7259241101e41b81e8cc0c988b98e87e81c15b02a594e01bac965a041c13b891c05370600a83bd6eb0615a36bb3a10620fdca58055f91a0bd83ecb727314c8a1acba5c84b045fc2e994e010a94308053a42e94ca01a5c743a0697210e81dc7e84b07fa10c241014b560745750e45796b1377603c82e990e01a6c874a0549c2a5d0e01edc9749041e8ebdaf5300edc83043f728e013a700c87460403b210c15bb71d064100fe84504bd4c852ec2e98ca01dc9e43b0771f90ec100ca631069b25ce81a6c932a0771b90ec1739841a058f43f718a0162c731a04037e6ac0fdc76804ebd4fcfe58cd156367b3610fdca680490bb0fba628043ee99601a6c752a045a699720ac1a6c875a07b721064163c752841b04037b721ce4134b8cae49e47857b43ee8ca010a93208053f6eb210e81dc8e74b0400b43ea624edc821904db43fae96010feba6806eb219681ba5c82b042a18afb721c641edc87490594a1c6c11a00a965280406a5bafed9a0406a3bafec9a0406a1 0x5bc25b21d2815e342107813e1e9fe87109044bcdd0b6f8006e46dd68cb0ac12c1214b912ddc8fe7b04f88ed8eb8de0bb8ba06f1be9bb09f959036e8ca0112d6ba756fc28448f6e79d2c112195c843a05ad0f0fec9580696e50a81cb6e74b041f5cb94ad9068106e1266ef134cbe865a046f806a31ac1af1ad069675200321d1410dc84280437210e010fec84805afc9fc9d5ee56aced429c1a1ab159725ba12c107b57407318fc01ac4079ba5c83b04067c6741a81a51a666e0625ac1da9d8b83fb2ea0100ecb85052906b040c1883f018cfe0198ba9c88ed81d9ae89c16c1a9c1c403b2e541006b01f58b10c801a34a16b507f109dcedc1cc01a26687366c1f89d92c040770fdb968052b44f82994ca0147e0703b46b2019cc5f05fd807b2735a34330984308050f1cc99918636131754991f01b95c996610a816afba7c43b05bf0ec02a54ca01065320806e5710ec12c36e94a010661da539841a04d0a531080436e54a010dc95280449418325790ec169794000431010490a7310805ad07011b5adc01d4844138ab802a5480152a731a054a610681ec8731904c6ae327410a04063c1651684263fc6fc56c62e00dc985054c418002a594010a96508042edc0dc96580436e996013b50f800ec84507b21c86415352a36b7383f6e96012503ac372ec84109042a58ca01629841a06e5b10ec1))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x17e000b953205de46009875005deb2fa1d68147b0a7ec97419047a43725d6010018a853262c2dd4a606c12e76ff1e653d23477d76f62b541a058edd4a81cb5e84b04298c8201fe8410904c9504281008f1381b894a81b91a91b91c29ae14e810fe76d0a97538040298c90196c853a05d66106817ad62b751a043e9dc037258a012261b852f012e1ae990b5006532404bac8e5ecd8e56845e5d6610e8150023112d3251a54f56e91240ab0fecb68055d95993914908a47ede80036e99010dba6280436e98e0117b0db65380402a5888100a963206e9f20ac12b1b65c82b06db21d6813f7779edc8409045ad77a60db6328058a610281729841a057bc5a6db214e810db62080772390ec10a97528050b6db25ca81975c83b0429d4ca01001b418c2009181d003fb2d0153f4ad1f21e41663ed0f20b76b900edba0057e196a50e81da9e84b0406bd2e93003ae11c15f45ec0ed965b43b052859ec01f25bc0e500a96520459c2bc7a9bc01ac5217c4b136dc8fe4b04021d04c15bb3ff2e776b3a96dcca812fc3fa0188d5f4ae4ad5bc002950d0100a5424046f02e9d9d0008897e803a1d14165b743a046e5bac06b31e51e700cb843056c002a5950106b13ba5b843a05065b843a042c80294c9013db95cf86ccfc87fe8741907a1d0424116307d96c843a07b25906410a1326410a0401bc1ba132 0x152b5b75b30ba620805dd8fa6c952a048e85bc02e01bc3b46f02342ab1eb4aa2b94a8061d94f9dc96912c802a54c81096bcd84c2240f14ed4f1547c802be1ba3b22322b71bf2a96ee061d14f1dc15882bd68852231cda02e9d4e010ba74380494f0eca74190404e836e7214e8100ae1bb0186e5360dca538046cceac8acac078018bc1b853b0a81fcba7c84b04d80cf86d837298e010feca680402d94d010fba538058e9d0a81ca5e84b042d8c8201234073072003812d12f138138802e4c8810ac1e007400b6326069b214e810757ff0dca628058a9d468100aa1c885edd803fb6ea0156f0f90ad1a337b07757500ba7530460d71402ea5c4100a917d14c82d92c9cb12da5ae14e81166005d424cb01495c9d5bc2984881bc2d94ca010d6532804cdca95ffd68cbe4032e10415ec1e47b80af753841b069add4a8100b75220599dfc5ee72d790ec162b531a0402784fc6fe56617436c53c16b0c2a92992a92b1e13b0607aa96b753a04181fb5bfc4ec30635711fa009d818ba4fa6fc17236a1695e41bb33032e32a3226fe216d32e7a1ec143d2c2b4c7eb1025d04201629741a0567c7d800b20b31f55837258e014d18402704f46f616c3645341637555be1b532a3282fc6f800a6534043fb25a01096b0026a5375bb3276f5ecb9549053c1bc8c9018b036067c17743443e652981b0402994901) (cond (Nat.blt j 11) 0x42a5cca0100cb5bdd6bc3fb6da01063b8606485e9818b8063896a8bc57999c14816f8ea8ed04d8180522564a89a6c18a653c08c949fca853a89f5e22f23101cfe9b210e81062d818e05a82ef7662337c8f48b55b88bdc4e827d008710304bd08cc7739208d05b4a01cf1e8818b4062f9699c5aa0fedb58059ad3ecbb1d8dc9d4c49e8c80bc88c02e994a012670ba6508048bc9f15ddcd48c365fa12c12958bb7204241a64c81b0447be369b250e81234533165741980b040974c81b065cb206c152db5d972a041876009565b5d973a053a002f672d773072062958f56ad6d4af89e818af57d4ed5770ea55b8c5fd03773a11233456f952326c2f22e4222388e888f29ba12c11fb2717283888c9c97e84b07727a12c17b200bd4bcc18ab57330dcc3fc96bf579347a07b8586d7210e8126a1610b532080402d4c901061b1488506099bf14e06f46bc7bc9d77279d2c11f4a5c943a0437294a01152b4b884d80062915b0372996015710be3752612e600ba656048b47bc9c47c44b03fb296012be00ba95b83fb2d6011bc00dc8450438dbb08b48d03e5af87853b9bc9ad0f883e08f88c9ff08f0021d00c10f92e05294f72281aa06184982d724ca811ae1fa1a300b94187b5637775690b61b81e13b92392be2b0182cc1985ac186536d0bf0e06e922a0f622b539840a045e9ac03982cc29d4c201 0x10651b4db9e43b05d26aa5db72a04de83fb6960144037d5ab062060d418fd2f30db6528048c89d45d8032d95416752e1b52c41b04300cba64059b4d905f85ec5a007ac3755a45a60a00db643807fb2d92416c3c0d0975328059b418350682af2418eba6b952a069ad4ca81edb9549076d790ec1060be9b6d4a816660feda68076bb2e6810168ed8b106c1531840b045ad6ec00ee13946a0653108045ac2e5d4a014b20db7528043b1cc6102c146adb9e87b0418b3db7e43b0418ba92b731a058a5cc681061e88a0cf40361573224182ec4cd98ccc36db90ec133900ba653058e402e58c41060f41870a5b932a055c418b91be56d2362b300ce4cf1ed88bc18e87786a05ee5be5f83214418fe308e10c0ac0c9cb062f040bd1e23e41361377602a116d0791e61f22a272813e12b07a572630062c1fc2db654a812b2d95e43b040339208d50b4ab4cc88e8c9109d48418ef5b7085ada27e0fd3e13e30a70a50ab1305290018ee5b65fc26556a26b081dc2bd698f882b87e959803375691fa56b063b56d5fa57ec4b4427c3b93bf07b00b65240428418aa62a741a040562639841a047dc4c93bc18a70a800cc88b84803a0197600cc5eac18bd0639d6bd6ccb2f65e322415cd49d89f45888a9cedbf45847b4a9c18650655a32a516312f32a2fc563561272264062acaa29b21ce81554f365f90ec1)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x57e97f018ac0b31685fe33436420032e59411fb141e5c6e57418ad0e0074973b41b0420659019627803eb962b41b05881f0a063a005b53a428428c5b8290298193f62b731a04006294186f51af41cc025d488116a4e627216b26e064f18a54c6810018b0062b8f90183e0a9065b0372a5a010fc73f521064cccc4ca0cbdfb418f71f53372b61f47af7b900dc84304036e11c17def5dadf946f03a4bb9c6a513b061e5d5e7edb410905d6818fa0638c7066901866061a002e594816b34b94fb3aa26300a932204193e228274bac873a06eb214e812705e85ea2650af1e1bac875a04c1aa32107400ee97b17801e86d89f41fc4d1a8802e98dc15711179c30087537053a0ef88e403b75e33579c532d2b0005f04d00298c98100b962204192a2780018613b02695bf07812d0bb5e12343b94716ad2f966906a7c2dd4ca016aa00cb7550418710a460bac5064a419270deb97c43b05f061b80074129060dc1881865ad4ca817de00eb578c9c418c2a5882015fc00eac1c0494192b064a4192722f65b732a04998a00b9650041992857eee5720ac15306ca2c0061cdeece9c18212ec2f37b1062ec6e56e42bcad003fb21417aa2791b77722fa5ac0661a2402fc26104201edc410905de8032e11c177f72d17e6670680fd3868adb21ce815ae188996c86c88f836a59601063f48fd7ccde94a418a0 0x41e01827068f5bbdb9d4c4ebc5d49b418e1063e59b4bf8d4361b900b9633055981972064ed9a03ed9989336006532604b8118419b937f1440b66a7328410a042b65ae0ca81001930063903cc3c02999904f9e6be068e09a018324dd0bd1006615a300b97330419a21270f272c0ef3005b90f00ed5330bf0e772b066ac19a9063cc29404326642f5066d862605382ee3a867e6726620af0a952080419ad95b732a041883b4042f069d41a312616612f2063b5b8c18b506094182b062dcbe5c94280d63f2c2b0010c40c11c6009653106996d0ec15622b455ce1042812b7529730a0400e1100060e8021504c16351eb1ed1e9002c8a9c6a90b002ef0638c18ad0760c182100cb413043001a670668c7c5453962f0018e0062a9be0036e59010688c8cd8cdad418a76310a618d9dc2adb95c41b04462e1e61681e231890ca544281751840b0400629418bb6f360aa4a94b8c2a571a1065c5901b99ac018a2067f88b8192e4221f663027d0985328054ac20018f43fa6266280bf1746a6062e1ab818a012200b984305a841933063f0862930dbc19613fd3ff4212ac27f1b00a652080418a0065cb9721904196d06827f0097320042d4a8836e4ca010b0b93c41b054a4c4281002dc5b19f818b0065c8196e0690af12596d0ac1659732a04187806100fbcaac1bd9859fd5dc1c81c403ee061f01928) (cond (Nat.blt j 15) 0x50abfb61d24100ed845072761ce81473061e9adb25f50ec117c012a0197c1e1061f81b41b01b8192621ae8ff80194c8416b70688cb98dd4192936a36c68adc19f1068b573f64a02af436fdc874907fb21d241c87fd4b05a00ec9850418712725b50ec100197547f0660650689c182b0e000c9847047066d15d1598021d0981062ac18a7212dc8f74b049067e90e5788fb4a994ec9f74b0725b5d2c10ec96580407de060063e01a200b94cab0193e47327fb2106414342a13e9011e06c4186e75c7818f657272c0b73ee159f8cb8aa9a3e200a932404cac19ab062fc187f4efed8f74b04f9d0c43ae94a01011d11c8dc0183e2a406ac1961a063c9ee819711ad061a82cff721064137fb61064142d0eba658051aae9b10ec127721cc6410668d4d54cc3ae596010a641080598c96b333c17b22f57b63d3bcb5c963a07aff72681dc9641904046946638d3c18e76fd1a2060fc186d2091dff4cdd189dd4a76906794197b306dc874190772104241065ed4ed4bcd8c29504201060c18f8cd7721c42416ab0119018682482818e26f80edba6805dbc3b6e8e017f617b060e03b6e960132f00a53260419bc439760065c8353a6663aa272065d14d018a83b64b8652841b04ec0043e66e6723b42bf337004886dc0064a0192643c175060c81ec1f02e8183806781c91ee8cbdc808dce87fb72124126c 0x41a20068c9c88e98dd400b20b10b3065ade841877060371069b41b429418f17f74e60b07ed067fc04ec0b10b00b2065a9e8018767cdc01a6c3a2501b1bf8ebc1970069c889418e23b0069881a602b407d43c2f41c21b97207ae067f819b07ec013a1ed42c02bc2c4196977f061d5e36f069adea4196d065bc89018e112a0f1371373251c803f61141fd852190418b7b6c852a0721750ec10138d398e1ff062f02ac2a82b019640666f8068f0ab81dd0d9de8187064da81a3a1b106998df05066a018ea3bf3a9068c1e901968065a83b614e013c0361d5416f22be36a7cdb0db83ae54a0117b07947238180193701eb13881e8a065e1ed029c2982a15009865005fcc1aa90edc76804193e774061a8d901a600606f23a3068a81964063903fde815fed8409041b8900dc871052d529d966102810eba6280403ae99012b10eb65080469cad0afd080aa4af004b64b907e07d07f064dddb4186330cf41a39062f4ec996eb37c0688c1c41a6b7337ef068a5ddc193d0f8474436779fed821904d3819c037214c15ef4ae4a00629cdb4ee0fa8237b1872096e53fd33d2b93612a66ed001a2e068a868edb254a8133bc95d43b04037700a9620043b698a01a6d853a069b61d6811233f527e168012b8e067e01981cc1c81d0192c762066ac3b4da9091c81be9af81a01a286b42ac1e9b5c972a046468)))) (cond (Nat.blt j 24) (cond (Nat.blt j 20) (cond (Nat.blt j 18) (cond (Nat.blt j 17) 0x41bad064ccbec2994c20100a632205de43062854a6042812fc16f0019750688c36e54e0150025d0c81539742a0436e50e01742810b0418e2539420a040068a8de57e019e6632065b8efc8659743a06e5f212c1067e81876db9e84b05cbd9014e818ea0fe3f64361ba7ac7a606493fa1c864100a5320040294c88136d3745ff7750659de8696dd0e81063cb6dfa12c1a5db73a046dc1874da9e87b04799c850fa96e5ce81cb97419040068914b9106306b91ed14a453a306991890193c0e311b0feba3805bbccdc8fec8719043902b02cc2d0052d52b39498c0669c180e818850a418f706b86e5b212c10bf069801a7800dc8730418716ffba6c84b06eb250e81474064adccff721c6410e4fed87190401d0404176cb9ed84a0727b612810b83f30aaa5b943a042e91c82e4057fb721e414741e672b6e136b46c00193452006d9819b64c19a64290b00eba63804194193d061955f49a81b245f12f66f332900a94340402a50c813fd3706ed0e50eb6538043ae90e010a70eba538053941a7a5a200a95300579d4a9d0681065f1ba87e4dfc3ac6c00294c4c1103ae8ca01461ba3c81b05ccc7cc01d5c8187400a942604183900a932004ca904281329810a06e93206c11ed001b344ee227063c818e40b3069d02c82d0196c7a206e0613e75819a437309343e2e42f60c2a01d838419b237f7ee0a0 0x4032e04c108fdd6989cceb19e58fcae01ae337b769379001aa26363f17e87ea37806ba036dd4e01379062bd690ea98f41aef62b841a058add068137607f012fde901bc182a2ba22d0e500c841404abc1841b0dd4dcdf8d8ee54a813f006af15fd8e0e9405ac06a8c38819d00098414043067e1d785c818ea069b01a81cccec0069e41aa10e03e8667068d5a8419bd07e068ac1c41c81a6b0c032604c1063a1b170001a7f069dc2f8f999941a3367f066ec1bc1c01a693129019ab3e3066a5407c068a41aaa06985dfca2a90d5e81c596e50e810a822f16b36006c98072767d00f8745041a3416c00dba7104e7fd5743d97710e8106988029cc9810ed6528041af633a2a806c8296e5ca81001a76069b81a78653981b05dd42d0ef18ec1a29675066c41941981a3f00c9843051e4197e066801bb6071067f81a7f0a1638008310305ef5966042814290da6508041b01ec0369d90176a0620a73208044ffb73e12c1269f710e816f7001a68069901a26575069067d92941a7706a882acecc1e58c0032a10c100ba32305cb1c99b89afa8ee10a8173700cb71504032e0441271fedc81904021040c12791351ec062e41923063d76d7a12c15d9918a819a03a8067e14fc8a3b952a046067e4fbc3f6d96010fdb538059062a4036e4d4100b953004e91cf4fb00068d959ce9589019f2b95c84b058f4c) (cond (Nat.blt j 19) 0x1b6c874a057b836d90a01001ae95fa068cd7f419ad5fb0ee06bf1b950cc1b797d3e419e74324ec1304386b34a3069ed2e918fb721c24156f060e1fe11a12a40066ac1a315fb5f906cbdd4f7067943b01afa6e34304ea061850c41b776e706bf81a23068941a7952806e9d142127612e4be08cad2e11850f55b81825017e97e13d819e40ec943804c00fec9504fd3a5bdd2c15e6dbe965a050f436d4ca017afb5c943a041b32017cc1abf5f006b9c1a275f10687e776b42e6a94ef066f51e41a2343342c202f97881af606bd13889f6d93206c10e74bc068a8ab82e5d0e01009741304bccbc41aac434edc941904faedb250e81017b41ab95ea5eb0c4810a1a8cf4e9066dd1cc2f81a6b061941f12ddd95acc38819fd06bba56dd0e81001ab75e9070c57acd4e7066d42f01a6906ba83b03f86bc1861381e83ad2a1576900c9645050c2593206c177d765067e43b6d0e0115d80ca6b743a042c86e92d8298c420142a963c81b052a005e4060e92854e9fd9fd129c1b6042643206788036e504106aed9f84b065b710e810ed965804006aad6f01a02c01a3d0f23fa0e06776b366b6790699c1dd337146007822b06cd517a72ae1e82068c1835fedc809041a7a3aa36e6627ae3a03a209fc8db0e959c80067b5d07202c1f87410904371d0e01edcf87b04006a91ea81d53943ac1830067c0b808cc7 0x41fc6d01afa972d81b040062f0394dc81a3c335018f432a5960153846c06f8018be4624fa062e18d403b2e801001b2663a63816d47512b06f981b3906ae159c1f13d96c14d8ae818ac068901c1180ad45071e8186c061a818a64fd06ed91e696e10a81a5b742a051d41c76066f018ee068d83a04919901aa2336060b1ed9ec84d8ae83f94884b4bacaec2ffb7f2e681077078018d849c1ab456307853206f881b10f0ac45a41a960a63340e6403008741504332d004941ab206da18068f8d90006b858cc1ab152f06efd0e419fd2b34ef06cc81a63473241aef4f0180325d0c1fec74190403b2dd4108186e061d11c93cc04fe061e43e819eb067b440fe0fc0f42b22e2018b81afa62b62c4696e452a067e12d0ab93a9e5392ea0fc4f82b112306cbe56e10e81062061afb6dd06414fb061d83e419e8018ac1bb526906aa5ddc9e87b042a5042016aa725d281001af362462762513a1c1dc1c3f0f806a94c942a40321058153306852206ec9c42c2a14616bc067c12b01b2574032504811ab4e2070dc193dfec9319041bb27f8b95c93b04032e50c127a12006c953c52b557fc2fa0619883fe4625f1018841af5068dc19b15ff0f2069fd4b818d3f41bad5d09c9f019eb06c804d01d9fd5fb4f06cd5bb5ba41a2b068a41b244364374f006df418671403b724c133024a2cc341b3e7ba573467)) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x172c0b97538040101b419261b93ae36b00fecb5041b3d0603f0061a429d042014ee1345ef072e0006dbc1ab71b606fb53d81ce306a0648d2f9d73d06cac1c3b10192500fedb5041b3a3aa063f81a19ecfb56ad581969d0a81072981c215a11aa52a001b6c06ad06cd2eda73a06ca01c3806fa93cc18b2072e819d8ec1c2626400edba205a6c1c316fd67866a7418f95a85b25aa7fd072905915fd1063d41b3b723466062cd688270189e001b6a67b1b14b97345247019419e0061c818f40dc943805fe41b390e0070bc18f706cb5fed29d96a50a8152306ff0d141a7a123124a5dc43a0481a426e9f712c1242e9cca01531025f210e81a5d843a042e5cca010eda528054b14aa50681941c80b04006d943c81ca55274bd4fe001b640f1069c844bc5264fd001b3f06285689662a064bc19b10618c6883e41af36f721be51e43b729a013ef33d06288ce41be2100361054162a841a04187a1bc1bd001afb6e16bd1bb0ca753804cdb29f612c1001b3c3d7941b65061e95ec19aa060f05ec3a55a4d8cd905561061e018ba201a6a069981be22429c6f01b2228066717a06ec52e8187907284e066a4183b6224775235bd30b9c18b9061dc7841be13762c1bed22b00ecba20418e0fed8109058f98c03b69960100dc813055d95b9f869b710e81a6d943a04406cf96f8db81a63068ff25f612c1 0x41a819c1ac9841c7206e6e30a7071f9da8196606df0e437081d2006bb8192a17c73e064e10c0fa019204f6573001bbf6eb0b2065ac1981a81c710a61fe350d81b41c7d065941b7b6a616c0cd9c193727a5a773da7d843a0578d0b81c818fe5a2571007f018fb0b0065a41901a01ac1c336a423e6e05fc3e0071bc2918d01c7b0658c19c5e41d270cf90ff418f900edca5041c6206f952001bb36e406edc7e85c41945dc18a90ae068a41d313c1967062066071b42889432074841a41c316a223c6b05f2299985fdd95489df56881b196a10681071984064e8193c06de03728ca01075767642e54c60142865d01e0aa0658c1881941c75064f47d81c6907e761073f41c2d67e2386ac5ee6ba0668c1841b6707576b00d8514042d944201008510304006ecc1af30a6064fda781c6507a1f2061070a59e88d1ad97a01ce45bf63e073e5aa17a86901a2175d2604281071c0193873c063c17c419f2070b889dfd8197e073f84fdb63a741a0429d0820116c419810a0402104041429810a041cf7073b5890ec0900edca7041bb506cf2d7210a8136db210e81070c01c2a0b631080418e562a941a044d8ebc89088a9b61ce810087313040073941cef061d43b28ca010eca658043b298a01a3c841a0523790ba3108041c2c070806d6db210a810eca528041b2e5af064802e94c60106d954c5d02c1) (cond (Nat.blt j 23) 0x1260320201ba74353f22f16a00a906f9436e90e010f00e7477bac874a0418f37246f606cecb997a58d98ad4d418f50dba5180436e94e013e100a5311054e9d0a815ae065948d10955c48cc072306ce81c340ed072d81b26b95e84b041c260699c18f973b60192f06c9db8019a52387b30a41ff065fc29dbf1bb81bb562e777198c07a8506ea499887750076531054a41fadb1d4e816240759c18e97794e14e7398e9d4a81474016065dc6c01bbd42400025d0cc106cbdfb4c0bc001d6406cc88c41ba27a60e567b7ac23f06fec197e07d072902e484690a0064a1ae47e1bd589db9c1a60063c81afe7344419782f14d8a418e834747f5283fa0bb18193c0baa64d81b071d3606c1560b6c743a058b819e98f606c10109c19631c18e701be01ae206b817d17e51989a818e00d2f11a11a806f70be065dc1d81e419216b21f16ee068e418eb06bddcb4a065c48a8306b841abf5f35f82697eb062fc3b698e0106c992e93b50ec18e6191a01b7a46477e001b290bc065d41d01dc18ff6b01ef6ec5fe068dc18e906bd5cac8065bc1ba56be2874ff3f10b2a6d874a041b245ff439202c01932422064f818e2101bf1671b5c973a07725d0641006065946801ba3a74c81b0400b6068c418e306bbdc9436a50e01065a01b7e0daa55d51bc192c7ae0aaa74d81b0400b3068b818e06a7065b07fc1c36 0x419bf7202f47b3201aa7064e5681fed8815bdeec192d4e607052953c4b7064d40070c1d841daa06de19b47337509dc4071851c42d4c4201104a819e30e20e5073d419bd6fe2f257e7f9120664a6d843a041b2c6755e847006699698193c43a0660fe004a019e1083801ce70fc6fc2f026106173a72c060bd9b0e001c34070b1cf41b740c49c1d7806ae1000a84300419bf06a849c95e9fd47801bb94674243230bb503e9aa88f96a5ce048c9b19a18e17981d64064c58fd285700e0731256f96ff06de0f43fed8410904346542240ee018fd5205a7bae843a04073b73907012206dd50f1906602c129bd419ba26d0b9073802f03d41cec7a8066d037257235ad239fed870904182d070d9ad81973635466101b23468636072cd8f039c39039807387360ff066e02dc2e81cea066c81cbe0f3209ac182666318182c63406c885731ba6d84b048d81c346b4464c96d84b051958cc1cb063952a641a04380388073406da04008743304182762f06bf43e819b30b20b50739419ad072e43b81ce9069d419276ee26663c00ba65405363522c0bd0bf063c01cac46143f070bc19b023246663c001b650660f8069cc19256ec066c41b6b06cc4193b7670641401d040c1431ed871090420ae066a42c5c99be18e18e9001bbd0d8fccea55d5c8dbd57b1ff00075cc3d01a6f064841b2d763231064dc19ad))) (cond (Nat.blt j 28) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x44074dd5e019237e706787dc85a049852c41b04006aa01c81dfc662074f9a881ae5b71ce8106b96dc75a041968065a9d4b106c1073fcf841cfb873c41b061d710ec142d001a41aa2077e8021c8401074a4021cc501a7b852a061f714e81062c819623ba001adecc18c929dd9c899bdca41a250678d8074bc18f7001ca4072a5ebdec9ec01df01c02a1d101076c01ce50629418a306284197317906efdc9c7c9b074b4dccf6376670ed86580543a00ed952804e064be57718e8101eb41941c7f0617ab071bc03b661417003fae9010fea96805db5be5be81bac00dc842041bf700c8413041bf4841c10b061071c2c154183e3ffb71c2417eb063ec1cb716d07484da321d04241072e0187806ec87965b71d28101e89dfc1ce8665470526310a041bf706fe7b73dd2c195dc74a061b710e81fedc7190418ff010872c41b061cb706c100c410307fb70424101ddc1b6100a5321059c802994981061a41ceb5a76390669c3b658a016377be96dc53a07fb7106410648001019f10f30f0003070a0011dbceb4019ccc0141c33004070f00372a141002070f9890027c13072407e103210420157a071f01b7008e2f3001c3727a1f10819295c4b819e746f42c0e35b11226b201d904b5c8419e62470e52f50e808373d40980be8193c001c31762765549e0506fa42c1fb4612c0679439039c1cf7 0x106ca597ba702e9d068bc0073d8182c0e40e0068f9bbd1b01c26064b819b60983208046068e41a3f0dc8538065b614e81074ec1b2555ed81ce30b697d853a041a2a629751a05706bfd64fa001cf0060981af00ba068d9df11981c20064a01c2842c0c1d66074e0182c96d875a050b8fa1a981aaf0b25c193b641b1a002e0406c441a3a002d02ddad81b41d750087514041b80321d541063002d01820079901da0075f18fc1964064b81be000c8735058cadf710e810ad0a4066a01a701dae800739dff41c2f073bc2bc2d41d5a0ad0730747e06c03fb7141edfebaa043b6a5a0176a43a06fd018fc06f072f01cb406e401dfc062a8182e060e18b1406fb81b74fec4109058067064dc1d69101d793f7659832a065f720e810668407f60ae0aa06b801a286b91d77a1d7106c15de07a064dc1d6b365068ae14f106c13fa0668828a9b714e810600a05b5074dc19f5327510a06147102c1002a02901a20074c01d227f6581a245a73f9559c41d6607d064998a60c68187dc83a055831c40b0549cc4281001bfe0a306ff41cbd7eb7c1e29072b418018c807b0610627ae2403219041fedc64905ce1ce41beb600321d0415fafedc7490419f96aa559ac1d6708182d073e5fb4ea807e606fe01e81f81e2466a0759802610901074d40321504107469b7a7fedc54905ccc1bb9072fedc40904032100c1) (cond (Nat.blt j 27) 0x43f403f21141061fbb6ff12c10fc060891ed0cd0c419e923b077bdf0f00659c1939426001d3c075b01872061d81da4079bc1c744b2078c03b6dd60100db744043b61d60106b9ffb6d024106bd1d06d02c1131074ad1d41a7f06a84c7306f32c985cddbe51adc8c0124120061a8f503903072ebf21042417fa7f4343a0193f064c4ff80074d01c7d122071f03f83f4d0e20a70a80a10a248182100fedc7052a43072e43981925075f41c713f4edbf74b042dd0a000fb0619c186b075e43dc1c69076c41a7b3e36ed0c03b6e981201b418a4001865069ddca0182206baffb6dd2410748a5ae10e8123797b843a0402e5d0c172b6ed43f529741a040074a43c91fc1c39065841c613ff3fd0602c007594183e0f218021d514106ce418a30ba7ec7e87e6073fc1a6f064073a44846720061ec187d070bc1a630a50eb93280579ae7710e810edb9680400748c3c418390ed0e907a8d1e41c33064ec1c3b0af7a97a81b87c2c01ce50607fc79d3af0fd06be4f93b63f12c1fed4209041c3f070a41971075ac1da73b36693ac601a677ad101877061d418a10f21d4864106cc96edf8c1dac0e36fa001d67060ecfe00073f818340ec0e806991ea81a666f700db853042a9fd83881c910b9065d41da90fea6280470dc8328065b720e81a6ec83a0510087320057c01964081d60060d01a626af00384d 0x41aea77b075c9cb40372104196d843a04192a16367d664a97dc4b04016c062d01d32061dca06f8003aa5901c865219043a994a010058859c4060e41d3c2819ac07bd01e300b167e0edc9680659710ec1004fc1b771611651cfb54722066a41ba9070cc1bbd07aa83081e290ae275741b33001b7616416013f06ea018b0076f8606680806b81cc818b4074d1cd137210e53ec06ef03b721a010e5077cdcf86091a43067b41e21005884f81da406e981dbc06af9bfc1b2206cc01d687364b26e706906b760779064f81815f5d88013b13c062a41d7b13d076ec1abd066944e419119c2c018af51ca8036610c106cc818e6066f84dc39c2a82e428c00629c4fc4edb8dd8dff4506be4186a13f21c8641067a81e22241ab6fc8741904013613c062901de0138062883aa5960106199dfc1c6d7f96bf065fc1830060b0b901d2f0a4181ab3120874c41b044c4b89d9401d8c8410718419af77006b8db961d3042c1964dc1b044a00061f8187c132141e7d076c819726bb072b01ca67f477a0ff071a1c91db657710e8106b8c3060a83bcaf81a790fb00c871304480012f133062ac576d7f0004c81878061e84b81c7e06a9003210c4196dc84a05bac1e81dac065b019a67742b9071881825767fc87109041abd004a81de00626e9071e80074fc4b41d6f128129061cdd071dc3b52d5810a07a941c67)) (cond (Nat.blt j 30) (cond (Nat.blt j 29) 0x100cb431041ac1d78071c019204ef0fa1623c193a1a913c0c3881be06e0a6b852a043d81e6f001f3e06f893adaf16c13f849401aa077c06ac69d29d2d419e906dbc1b7d06281da81db5381c7d07306b073ec2d996a10a8107bb92881e767a252a841a042d82ac19a97ad5e80069c6a06901d38073981b2c092912c819e6061f44001d271a7063cc1dbd00a64340419b6765c87fc4b041cf5061f29ae10e810f700db84304192b064b41ec5e15ac1a63001dba1a11a2063b81e3876156c073a819f0073c81b200e46b01003210c010738c1ca5061e018760f4075e52ac192b064b419f7a6b753a041cac06c801b367737a87e5005f81de417b101ee53f2077a92ad8b41c3147c06dc41abd47b00ba84305dc596a10e81001bb217b17c062719428061c41d744a6067c95072a03a82dcc8201069c43a85d8017e17906ec05e81cb006042668186f4a45d3061c41d76061cc1da0066e81c7406d73b0656f8175070d8db81930064a8b08db01ca6067c07c5aa0192e10dfc0179066e4ac4589aa41c3906ab41df7074bd4c9c42c15bc018e5d0a81639842a041c33974dc1b05a9c5a54dd08281842c10b040171061a819b167473e66f078cc1ca30c4e9c6a116c67f0649c1c7f0ed9638040062ec18660e2061a01aed06bbddf99f59fc40670a316a06e84186a962c41b058e03ae58a01005c018b8 0x448c1bf6007b419331e9074e41b3f0be7a8079a41a2906decdd82fc18e2001e62064d07b01f7a5cc0a2063dc706db06f41d2634e7f76fc07aa8fb8b3b007a990065c83e98ca01060a5ea038018e00c837407e963dc1b042f8db549401e9064c5e982f818be09fb4dc81b7d07c0bd001dea065d0197a060a46f5ec5af81b64a97fc4b05bd801e6078f0192e1e244721fc5bd81ea43e814ea81ea0181f018f128196c10206889e841d320c182706d89ebc01e00a707c953b41e2e06e95fc9fdc0060941a1eb40078c078c1e39064ac6fc6f9fb8e6f307a84f94029d8c413a6079f03a98ca01077063b05183698ca0100da964041e3900a753205cac1c7a066b01c221fe0616ea074a818b30b206f001e2a1bd074dc1925078cc6e46f0029d9441181cfa1b31a5163161074a0031504c11a9074ac1e370a20c1b33101879220078d448c1bff12f0670a7510805bb84c81b24006d06e01ea1079fc1c81a730699d385ef81e2206de41a1f99f9c01b81b4064801dfa073d85a0037211011a00749c1e331381391ae07e0748c1b2f4e2061d549c1dc1ba5001d3206fa01e2c1b234b212bc19e2077f41d7c074b9dc44dc2941e01c81bc4e0ce10f818a90629c22bb6b02bd1fb7f71ad166071b81aa20764e0079d1ad40076ac1de71b12874ae077f01c418a6076a4290e3c1a2700c873304032dcdc1) (cond (Nat.blt j 31) 0x100b22528890d06995f901d754ed7a31ee073841cbd061a81aa5142b4199bcc1a29077dc036e9881622064bc19ec0da9328041cb9329410a040065a88847189069853a4192a078addfc1cb90689c1df543d7e0075c41aa10688c1cbd061984073ec18b77f472f0748d0b29b6e4e810da9538057f4192a007f840c1a3e4e60649c1e28073e01b7c77c072d81a24077c8a43a0a9002070c40114b000d9bc0081de00060801f81f7070b81dc34a4068e1edc1cf20e0776075a018f1063bc18ed072d01dfe077d1491488183d7eb07ea01d2807f0b1074e819a6066b819a800a7536042a0fa41d23069b5c949b828419ab3fc0019621f91f51f60658030751f27727fe060f9ffd3c81bac074b01d22060c41a6c069c1c914881d2406ee818eb0db9638042f41a2700193e1f31f80658018cc7b5181b7206e8840c2f81923081e74068981d6e060a81bb85200ba074c81ae20ed1e4063b46f8e840064fc7dc7cc193d2c506dc41ba10620c20bd064882ec6f038018ec7a31e83a00e1001a324d9e01da000193d06dbddb4607900653220401ee1f0078cc1e36075b4193b1f31ef1dec05e1e00a86360402a60cc16a572d06aa52441ea94c29c1bb3063f04f86769072bc1a2b064fc02994d4165a632a0419ad067a4197fa6dc85a041c3c1744b2070c81eb6170074b07945d5f0638c6bc2d45841df8 (cond (Nat.blt j 32) 0x1527410a05a068002a02982bc1c41aec6ca07ad97801f780c1c2c7bc07ca81f01881dbe4d7501ea0073b9fe8206b0f1066dc60aa001aeb68907ad42b81c16079fc1ced062f429c1e01dd57bf07db5e947c458d7067002b56f81f760a606f06ba99201eb4070061ddddda0c1a41d81a62068f819f806ab819fc077b01f9d06463f0605fa07c062ec1de207cb8f5e2096fc1c645e0074001ec1de10ac06e06ba581df5f9062e81bd8f82942841fc1df107406606467c185002902ac1ae80a007e077c01df85c19b3073f01eb40ed073b01af86a0082981b28241de8381aee067e81e7a001bfb0097322041caa741e7806bf000ad0aa5bf002b188c00a8066b000a8ec8f74b0400a5067f80067a53800067a01ab00019e606acc00a106af8027b22f001f81af8001f65ee14e81001edea4007a760009d47b40274227009cc994027207853a001d81cbf001d89c12bc0075563001cc1d260019b7cb9641904026b1a2009a81d76009a41bffb21c241001b01df3001b06e8006c62e001a57c4026322c001a998000696300019ac62c0019ab0629c02627ff0019a9063fc0066a0186b001c715ad008f8372106010019a40618000668d7e00079b9ff40234480066801e8023200dba5204023117d00197c7b801500fec450405003b710c1001e635f5001e7057e008a5fa0007a889c40079e801d504c1 0x4008307cc400c7003100081d001d00a7060f81f60063078d018f67de0023c6101f418818f5741dc1c41c670a200c1c9071d018f907506cc81b38065d02b01c2a07e06f067a4014184ff42d41e2d00c06f0818f2681d01b81c6407f01d06f078ac186b1e50a00081c528407dc01c38071c81c360b206907f07e881e2a6019e5063c01e87902a1b06da81d41a00088062ac0101dee005071d40181dc0141dc0101e000c1f000828c006bc4180f07aec2d01d82b421818a47bf070c41f2f0a10778d87190659c1ea52c1cf37e4002b01af07ce07ae82a02981df8078802a418f50096533041b31060a42981d6b072bc1981ea3401ea1077bd7c1566c0628c1f3b62c5f90629d8914a5cc681))))))

theorem ok : empty (outer blk 33 700 34 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_case1Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 33 700 34 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1931 : CC8.value h 1931 = h 7 8 11 := CC8.value_turn h 7 8 11
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v18, v291, v564]
      cases h 0 1 2 <;> cases h 1 2 3 <;> cases h 2 3 4 <;> decide
    · revert hr
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021, v3294, v3567]
      cases h 11 12 13 <;> cases h 12 13 14 <;> cases h 13 14 15 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110]
      cases h 4 5 6 <;> cases h 9 10 11 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475]
      cases h 4 5 6 <;> cases h 9 10 11 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291, v3038]
      cases h 1 2 3 <;> cases h 11 13 14 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 2 3 4 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1931]
      cases h 7 8 11 <;> cases h 11 12 13 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021]
      cases h 7 8 11 <;> cases h 11 12 13 <;> decide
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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,false)],[(2475,false)],[(291,false),(3038,false)],[(291,false)],[(564,false)],[(1931,false),(3021,false)],[(1931,true)]]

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
  (cond (Nat.blt j 15) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x42cc26190e01002d03a0261d8a0100398261d0a0100390261cca01002b8388261d860100380261d0601002f8261d02010029426188201004b02a484201004a826084201004a029c842010049831884201004902d88420100488298842010048025884201003f831484201003f02d484201003e829484201003e025484201003d819484201003c403f72c41003bc03b72d41003b403b72cc1003ac0372e5c1003a40372e5410039c0372e4c1001b403aea5410038c0372e141003840372e0c10019c02ea61410019402ea60c1002f002ea1cc10018402ea59c100b00ba8630404402e5d90101000d8762040380361d80100c00c8760040282b802e1d9010080ac00b87620401802a1d801004600261d90100000003c1540261d88100a00ba9570402002ea554100600ba95304007c00dcb43040000005f0402ea50c1001e002e1d181001d802e1d1010040098746040000001f040261d10100c00c654104028029950c100800a654104018025950410040086541040000004f0401d95041001940210c9410018c0210c8c10018401d0c8c101f00743210406802e1c50100d00843150402c01d0c54100900743110402402108541007007421504048014c84c10103c010c854100e34010c84c100b00432030402001484081006004210004000000af04000027c100000023c1000007f0400000bc1 (cond (Nat.blt j 2) 0x40268267ed43219040266265eb43219040264263db43219040262261cb4321904026023fd94321904023e23db94321904023c23bf84321904023a239e843219040238237d843219040236235b843219040234233f743219040232231e74321904023022fd74321904022e22d974321904022c22b8743219040087800083b002282270e376432190402262251bf65432190400aafedb8090400a91fdedcb8090400b51fbdcb98090400b4dca98090400a31f7dcb84090400b017dba984090401f7fe432090401f5fd432090401f3ed432090401f1e7432090400771ebdcb81090400a4171ba981090401e7dcb41090401bbfe431090401b9cb431090401370feb7680401350fdb7680401330edb7680401310ecb76804006f0eda76804006d0fca76804006b0eca7680400690dca7680400670cba76804012b0ed97680401290ec97680401270db97680401250cb97680401230ea97680401210da97680400ff0ca97680400fe0fe87680400fc0fd87680400fa0ed87680400f80ec87680400f617a0eb87680400c2d40082d800f21760cb87680400f02836a1da01003b880ca87680400ec1200d987680400ea0fe0c987680400c38c00c2c00082cc00c2a80082ac00e30f70a987680400e10f50987658040083fc00be0f209876480400bc0f009876380400ee09875380400ec0987438040 0x1008cb725d5241008c36e5d5241008b8bdeea5d5241008b3fa1d5241008abf61d5241008a3b61d5241008987c7721d524100c8fb6d9524100c84d8f72d9524100bff7299524100bf7ae99524100bef6e99524100be77259524100bdf6e59524100bd7b6195241007c372a60e4100ccf72dd4e41006f3fb6e0641006effb2e0641006e4cb7b72e064100794caf72e606410079372a6064100788abfaea6064100780ab76ea6064100c8f72e5c64100c87b72d064100bff72e5064100a976ea5064100697b721064100694be772e106410069f72a10641006c09f6ea61064100bcf72dd0641009e6ea5d0641005e7721d0641003abf6190641005dcbaf72e0c641009c6ea5cc641005ccb9f72e08641005bf721c8641009aeea54864100ae7fad0864100adfb6d0864100ad4af772d0864100acf6e50864100ac4986ea50864100abffa10864100ab7b610864100aac4ff2e10864100aa7f9d0864100a9ff5d0864100a97b5d0864100a8fadd0864100a86e5d08641009fea5d08641009f7e1d08641009efa1d08641009e761d08641009dc8f44f1d950864100a8bae4c864100a83b60c8641009fb6dcc8641009f2e9cc8641009eba1cc8641009e361cc8641009d84cf5d8c8641009d3294c8641009cb614c8641009c21d4c8641009b8499d94c8641009b09aff90c8641009a89a7f50c8641)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x40435529871a0404334a7329871a0404a5329751a0404a3329841a0404a1632871b04047f47e432871b040470742841b04047b732841b040479632841b040477532841b04032d653741b04032b652741b04047132e632741b04046f532741b040325652731b040330627531a040468432980b0403f3419870a040464432870b04023b642810b040460432810b04043d658210a0402f5652740b0402f8632740b0402f1651740b0402f4632710b040434432710b0402f8627530a0402e9657320a0402e7657410a0402f2627410a0402e3657310a0402ee627310a0404252bf657210a0402bafedb9890402b83feedcb9890402b7feda9890402b5feca9890402b3fdca9890402b1edca9890402af37cedba9890400898802ac3793f1dcba98904027afedb849040279fecb8490402773ebedcb8490402a33e9dcb98490402a2eda98490402a0dca984904027e36beba984904027c369dba98490403bfdcb9749040365eba9749040363dba97490403b9edcb6490403b7dcb96490401b2fed86490401b023dedc86490403b1edcb5490403afdcb9549040335eba9549040333dba95490401a5fed85490400c98002ea14c1006848c4e9772e15241005fc8f8caeea61524100983fb5d5241008fbb6dd5241008f0df772dd5241008eb729d5241008e3ae9d5241008db6e9d5241008d3b65d5241 0x1016de96e1d281016d656e1d281016cd5c196e1d281015b996a5d2810119656a1d2810118d5a996a1d281014ed5a19661d281016a32e750ec1010c969b2e350ec1016932df50ec1006c6e9f50ec1016832db50ec1015fb2d750ec1010dd492a62d0ec10148aa5ed0ec101482a56d0ec1015dd3faa6e1ce81015d69ae1ce81015ce5ae1ce81015c696e1ce81015be56e1ce81015b596e1ce81013caa6e54e81005de9ee54e81007893baa6e14e81007805ce9ee14e81006fa9ae14e81006f25ae14e810139aa6e10e81005ae9ee10e8100fc596a1ce81013a59661ce81012faa56e0ac100fbd2f2a62d0ac1012eaa5ed0ac1014c69ae1ca81014be96e1ca81004ee9ee54a81012caa6dd4a81004de9ee10a81004d69ee4ca81011f94e618a810149d4990cb606c100eb14832e3506c10129aa52e06c1004ae9d2e06c1012e1952e06c101282a4ee06c1004969cee06c1013b250ae06c1013a9d0ae06c1013d64cae06c1013cdccae06c1013c58cae06c1013bd4cae06c1013b53b10cae06c1011baa56d06c1011b2a4ed06c10139e8cad06c1013953910caa06c100dd54aa1c68100dcd384caa1c681012fcca9d0681011d9952606c1012b9d0a606c1012b190a606c1012ddcca606c1012d58ca606c1012cd4ca606c1012c52c10ca606c1011a19525c6c1010e59261c681010dd8a61c681) (cond (Nat.blt j 6) 0x12bb0e3ed8710906eb619681652871b0400a36160fcb968043ea596013ac015bdb8f72ffa2c1015d7b27fa2c1015e76e7fa2c1015df2e7fa2c1015db2a7fa2c101597b2ff62c1015afb27f62c1015bf2e7f62c1014ff2ffb6281015b2a7fb6281015a72e7b62c1015a32a7b62c1015998ceea7b62c101aa772fa1ec1018beea7a1ec101a972e761ec1018aeea761ec1017fbb7e1da81017f373a1da81017eb6fa1da81017e36ba1da81017db2ba1da81017d2eba1da81017cb27a1da81010cada96a0405e7cadb76a0405ec66fcbd876a0405eacad876a0405e8bad876a0405e6b9d876a0400988000d1902a590e01017859957b2a6e1da810198b2f659681019832f619681018fd79aa6e1d681018f69ae1d681018ee5ae1d6810138f6e3f92c10138b2e3f92c1010c761bdd2c1012fb2e3b52c1013aea63b52c1013b61d7b52c1018b372fa12c1016caea7a12c10109761b9d2c1017931976d2c1018932e7612c1016aaea7612c1018832df612c1008b6e9f612c1017f32db612c1012e6dd7612c1012de5d7612c1016d3197612c1016cad97612c1017cb2e75d2c1016bb1975d2c1016b2997212c1007f16a9972e9281016a19729d281015c2a5ee12c1015baa56e12c10128c7ce9d6e12c1012865d6e12c1015fa996e12c1015f2596e12c1015ea996dd2c1016ee9ae1d281016e65ae1d281 0x55a89073282a5d4a0129d4a106c12b65f90ec10740782c013500b6534046915941c58a9d468107962a731a041c080a75328041add6610e81b6d975a07b65d0641ed97319041bc2a5cca0101490c95042810a975380429cc8201ed9751904ae6db65ce8100488ef8d4642bd3a807665a943a0403610cc1165003fc488dd558c4802cceed1857281d81e01d4b3644fd3032e94a010780cb53280402a54881233664198a06ac6a54d9000a643405dd96e74b06d7658e812b00a6320804cbc1d8aecae5998d003dcdb43e8ecc02a594010cba658042a41b0ce81bc8b18f41ac032e950106c37a067ed87409041bcc3222ee3304f70cb5208042a58ca014ae5b50ec1ba6d43b058639841a0432e59601b5d962a04298c420107d3765b90ec1595b000e933f0ec07d3e75f33a536f1a67019761fb52c14fc47a2e54ec098430805b659842a042a54ca011aa0653208059638b95d43b04fb432e98a0100a9622044ed841090481cacbfed9a040004310104c9d042810a73108057bd6014a610681629841a0432e54a015fd069b6d952a0761ff92c1d95e43b052d003290fedba804ce03fb6e6010fcba58043f2e9a013b90ab40eb56e4516c00d874504a4e22ab659843a042994ca01002b82a5942010a96528042a594e012ed4a6ed87219047817dca98a83b61cc641ed87419045f16c4294c82014fe))) (cond (Nat.blt j 11) (cond (Nat.blt j 9) (cond (Nat.blt j 8) 0x10fdb628043f6d8e0100b863004da65b43b049912fc790982996d0ac1edb74190589d495cacec82903298ca01a6b752a0432dd4a012a7a6b753a05bec9d9d4e106c162b731a04194c4201731840b04067f1b12635421263cd1a84304ac12a1226b81233ab019f908d465b842a0596e0ca814f957737e06a2a600d873504dec69196dcca816c32994201edb7319076df90ec100fcba404f9989c6d806751a700db847056acfd8b4a516d20766700ca9640432a5960126e0ca65280432994e01659732a04ab55c0066e1a03f0151fc02e994411660d4b96c0ff8a47a6a6083d08e43c03e03c4de4066c17e17b17c00edb8504fb43f6e9601182d0de0dc83c83d03d55dc9c1a948b03294ca015b20fdb958072b65968100edb95041f001776e86e40af2ad0eb0ee3b9005ac5b40361d1010cb65080432d94a010fca65804ed03effa1c8641fe87419071761ca813656b800f805acf845b83fb6d6010fedb68042e42e12acfbd0e50942dc3f41adbf45945844b43fb5da010a70cba638041cc7f802a58c810715a42fd2f50cb632806db5d0e8100ed7450559c8a01880194c9816b6486d6db61d681097fc28c541a9c0436db9741906e5f50ec129958b53a07f07b0a3004f4d1b000ed84304fd039803fa114153b18bd14dedb654e8157b654864142b274b6d972a05667a729841a04bb01e134401a9 0x12e8167012c08ed5e86b5dc9d98bdcbd4ba4186e6741660db9658046d0580784cb060d0986dd1c09162c5d963a04fbc04ad1aa76316eba10e811832e8ca0146c3e01b30069dd8199979317610e81c5d842a04314c820177d4683ba1af008c57e08c031a373c2ed2e32e166a6c19403b6e5c10ba13601c89bfc8b99c92908c41acabc9fc036a10c12252275003299581060a5230acc5ac3983fae9a010e656beba541906e97a12c13e063bc6d843a0418c318c820100c6324042bc3f294e010ff7693be62a841a0432a54e01fe84109046b806f26654e300b86500477fd2b166075a99c0b20790a10a20db7438050b17f5d5bb57f0a863162f36596e0ac1203fae5a0127c25b85aed4eca3b865b943a0406ec63f0ca643805fdcaad8e976a007f0ab342b17e028d5a5b743a058ad8a56d4700b965105965d0a810feb958049d6e5fa12c16b96b3533cb9f84b04ebc501b907d87d10398941cd4c72bfae6813adb96e84b0696e50e8112423301b811899dc1dd140c2762d30c58879c7a432d94e01117b001ed5b51ee4600756f92aa2a027e6270770ca5428041e01dc3cc062f27200cba6104032995010cb6438041c76dba12c1a5b843a057e006b600db843049e58904dc6f819996e10e8165b743a057d36dfa12c101ac50cc3f6e9a016674a7066757cc03b611415705e65665e227f6c3f6d9601) (cond (Nat.blt j 10) 0x146cc6d953a071b6e4e81c6d973a045f3b6e552415a51fd0c8bc6a49d42e5d0a01012b818c6b14ec05262b35252b0063a864a54ab4ad0098530043e9ee4ed16b45f07b82947bd4cd5f55a47e0029d49010ac7f27f0585e05eb1b65ca8157f00abccd57e8021d04c14a04a63b21bb01decab4aa93f43fb71a010fedc58043fb72a010636bb4c1856b44958bdabdcb42e44b9207d32e2b20f06f75f52b65a57fb6a7174114a4e3cd1e3173cafed9a04f17a7360a75308055c402a77680ca9628055ec25d4ca01009752205d4e102c1b75e43b0432a54a010ea36d0ca6208058a54c281009ec9f9bad3f772a55241ca9d87b046d45954e610281345b02a5882014b001d9d3ac9d93b09e4cc402a594810fc62713a6a97f74f956352f57d0671e91b01681b11b4586c9fa45a46d71b65d6812c3f4032a55012256e10e81c6db95a047e44dd9c46f84fc51b21372a5d24123009741080448c03251661641b3006d46d837b1016e89ec6d06d59b1ec06e71b654a8100297ae94c641ba5e43b049dc2e5ba804bd060b851b1b6e9681196993a8ffc6e8701cf5ce5cd89952ec1ddeec3b0036610c160284ad4b955060a459c32e94e010feba58041b402a54c815a14cfe8ff03194ca011c8e8316065a843a049f19c406a24b4261065105a83c08bae9ba12c166fa6b843a046c029c2f10dc7a03c004b12f6 0x1064b11145ecbd95f89c09cc9d15849d90cc1864265606a03fb6560158036a54013a900dba52041bc6993c8056e73c7ea064a08903fc5c45e46a82f94f41b93cd3c458c18643eb0bd4e900cb84504c99c85bdca0d5e41c81fc7847bf1765ca811e400be1ee45d4f885e007e556a2f706d06e12606c17b0b01727281376a66fc6f86888192695462ee1a31751a606a4ef4ed22413f06190f9c2e5394c8dbd2e9b90ec10b2095d5edc5ccf805d802f54bb266a5b932a045c4ec0480896e5b90ec101f81ccc48451760c3d82d49ac8ed3a9bbc4eb61f90ec13e101ef9cc0bc0bb8021904c10fe00fdb85045c85ab29b50ec156cca9d43b052c88f402a4c88126000a632604182f2300c5cc2e72b6e5a81061a0dd42949885cd2fc02e823d089848c53812f9b947d418311fc0c02e572a53a7f03716fe1eb16fc5d962a0432950e01060b8dcd4a9906811e4014d9ec4b8cb8402a59581166107ec8d07adbcd8c58b48802908cc1b88d84fc3a93f17f42c432b923b7eb36c6f90a64108047951f48f13d42b879c29d1d4062b62f2320f50a016607c0f800afdae88d44f8de4ad96e88e1f992e407ac2be5312bb513541dc4e5b8ce985899b5bbd4b818b60673765e10087423041d11063d0f0be0ac2d8b18a98a07ed4e610a8133a3e43e23600b71730af5f763a842a042bc6c82a4c82011b30b16a1)) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x4073372530f88015080810c652080407a830025d0c81006532404025948c116f065fdba5cad94ae06c1dc65219043adefc3194c2011600ca943805d0a042c16ee539420a040060bc182c5b47a236106b702e02dd6c47949a828cacc18dac1ab151651761b71bf1f01241e777e303060886f8ef5965d0e8101e80cf458c489dc0abddb9df16842d82d5ea99e82dc3913df65ba12c13365fa12c11c6969ae50e8137c7f70ded55904a55d31765ce814ed025cae06c1974b81b041814b818a1014bd3ac70fd12453f21ec0901ddccd84e83e5dcca9c3e05b86cc36a5960117d69e819c14b541e6da9e87b04bf42a5d0e01c5da63a05d06602c10fe326410a054fa992e06c1749810a05e9c07fb32d3d9f06c42901bc9fc28c227e1ca8807fa32c32a1a86673231b0064c5cf53d9bd49f329b612c12a6ca6d83b041861060ccf90ed801d0404153d0ee0690f622f1b2ed96419052f03b8057a7f57f23273254403fae1411aa07d2fd00ed8730403fa1d411a063f2f5199bd9cc1989d88b41e95d09d43989e15989ec5061c4186d43a00c53240480ee0feda580498003b6a54153b27a060c0182a3ab6b40612254bd0e727c4b553522701fb8bf9d8d5cc6913d89e4182f060a4eb1acc3946a48906a1c3ae2204a627b5340ed2260e64b4015c9fb5cfcbfcbf468c1d81849c48a1e07512e495bc1932 0x4ad92f93801a5ab4029cc9812f9063f0ab0a9018fe12e018bcef16d0ba5688ac4025cc9815a94ab4ad2f70652f806632116d063f0bd04b16d5aa8acc062d677062a418a8062f08f81e8189b9c196d2701316bd0631301e912f62a6af6d0d85a1cb4384036e114106099fb1da9c90f9401d504c15b07bf73f7b52714a24e84eadb6e43b0418f47341d6c56a4025d4c01062f52d06c5ac41a0025cc8015795a3751840b071b61ce811aa2aa329510a04d53000ec56a43064884b04e84b5544f131009752004300ebc4e09ac8bd2e55f4066b5994a106c1277529731a04ed0036e98010feda680589f1b6a5681167792cd5f549d042811f70c5310807f6d04241529310a07176a4e8152400ea52c51bc7bc18f2629531a049b018e31c03a10fc2f22b92e713f063c818e213918726b3a7017cd8f4186e3a037d67522406021ab419332360f76a3250e1ef44a42a83d57c0d0611b067f5818f1303f04f8ef84e0fb803b6d0c17b000feb4505def5d790ec1103e033a33fb6e82e3267062fb1b5d4a81004983ec884b806cdb9806373775ed37a1234327b76c02a194016a6064b08bd9f0032e99811a83841363e6063a450fc0fd2b16732f13a03a21272b400db96004ad4ad03fb65a011272e0000261d0410c20f966f2ed061ed5b80370105b9af8fc40528539742a05fb04015894d91b832a4ca01) (cond (Nat.blt j 14) 0x1010ad9cc18e8764edc7419043d4433d4b8963b81b04186833ea6c743a0404e30ea061980425064950a1cfc02e604c15bf6a04a5063a0032a58810ca963804a883886952843f725a015b84be56a06184394325d0e012bf33ddc9e87b04197300e8745054a5d0681060bfa1d04241525329410a042c003fa6703fd068d99b45c85d049c2f469819018be4b1061a1ce06856a5376a76847d4a14a300dba6404acc298ad029d6c0e183b0bbc010c40c12690cbac6e5d4e606c11a4016bcbc06d8900a7536040063959a8fdc18b873276247b2ae2af5ab76424accccd1dc68168d9d89ec85f12ef0ca753804029d4d016e414bb0ccd18f29f612c100c6524058a9d0681064cc01e82ea13b5a30018bb73b4700eb2e01ae42e43e072060841ccb85fb45e8401ca969c6b8bb01820ca9d84b0404a10b12b81e965a973a04b84cb8c980062e418b60639d8f8facfa05892062b05bd9a82adbb81d128c5d03d43985847e85809bc19fe13e659841a04c8978832d94601064e88c5ba0400ba843051b11b9490c901c819273251e20732af179064a7657a12c11382aa6b67e42bf3315e132000f8c18a76655ac16a067e4bf8193732b00a95240402a4c801067c4cd44ddbccfc1f849009873005ce6106810f214680bef1b61d681539841a04aa8aa458cac44e029d4c601061b1aa006311311305b85b0068 0x51a2972d0e810feca5804047747830fedb8019356f34f87b15f616324ecc60723ab526062dccac1e10d41e5f0dc96580402dd04c14677bb0fec95806572d0e8100197247347511eb16f5aec193013e1cfd81bd8b5c75c81bb8facf9c8cd4bd3e54a53bcc99edcae87b0450dca96804300196f46f4726b8064b5ea44ec43f306c62a6467256eb060062e4186d6285ec3e812052c4f85fe062bcc8dc16042d626ca9e87b0560feca6805414d9cdd80065b11b11bdad5e981a589d60dc89ba1d062d88061a98957a4f943f54a53d57edaf418ac64b62310dd4d9824c1c5442a011b8196b46b7a51d7a1ad01a1899500b954105c81b99b6230fb6bb269b2d4e810619cf893c9662000a63220468819b00cb96280419254ec664629741a04d85394006595199be419fd0fdc76805ab5df81857fce3dbc9b8150606b50fdca58043f729a01393a4edcb1c1a74065e843763b6061d0195742a65c743a043f719601011898e8dbc1a776bb4e896b843a04ed818706374c19aea5c742a040064f10f418a600b980305a904b9d06e02c154db93a4187a7c32dd0e013f7001938069d10ed0e5ad1a85dc955f30cb94380402e590416e400cba60052f0ea9e14c3650cb9638056be592e06c1a5cb63a04498ebc0069b419316ad00b9843042610420177b6189831d042010a531080771fa12c1a5c843a04183d)))) (cond (Nat.blt j 23) (cond (Nat.blt j 19) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x654ee02c1063e1487697a12c106d0da53080404e34e66bc110ec815cfd5901a3b7365620be0e74380da9528055a46c8036e988113b0019e04e04e31403fb710172873b437568079068dd2a4197d5645607f90bc6786bc0da953804ee54f46b81e44e01a2613700a6524055900732066f12f12fc3fb2ea013710e27f57377240b8065e59d95802941c9dc41c10fc195ad8306bd418b96386b8190d019e53b65647b553a07506e07606f0688c1cc0298c901012e419b94ba063067c41b90f5c89fcc2d99d028c291d9c197773553a0aa3f579142e1743f606ad15801a2d0a506d0c2f018eb2682908c4c5087fa1cc6412b7067b0ff40066ddccc206c43b720065d42a1fc41a834f2063a499884213af3ff3fc2b6012d94dc197a2395350ba0019b443953a0f1634724068065a4e869f2d0e811837294a01ca5e84b072ba1d6810638cdfa5ee10e812af3a83f5014aa1068152a731a054a9d0681973b81b0729fa12c13a22a93ef0019a97255324da9019e179bc8196707a7e36283fd0a4062ec18b9528b97f84b042ad38cad0196cdcfb96a0772bee6c165cb43a06a72d0e812a80dc63280437194a010fec658071bae4e81679c6eb43a057d819ef0609596a4ca81a5cb42a043191ac047c47f199dceb019b445be13f5ed97edb94e9cfd0bf0ec19d5badf067b037299601062b40294c90107d4b5 0x14eb6e40bd0f50f40db99aa909c1c10d87f439469c03729881001a2b52e06d9c1c01b5dd019e90619471f7126065d57a0196b7d2bcefd3a43cc3c84d0df19d8329d0e010ba0bb6a90b6061c029c1aa23741fb1276e57a65ad3fd47f467753b81b069b6dd6811a21f80da94380436a4ca0166f12c014954a01a819de8569994a976e068f5c810d427720c4a1ffc1937068bc772247a1e0461069e4ad0f46f5a41290149c1b3c067a0e901bd68c1a7832e001a230659d4981a01953ac706bf1bf90cc183d76c1206be0ed6766a277f64c06cf41a77069ccf882a85064d54f88181fc2aca0a90dc651804890ab996a50a8161965d0681067895fc0067fddec3c1da11cc3890cc00658818c18139837190e0106bd8183767c538dc5e84b042929b2d0e8100dca50043698ca011fb4e50019f84fb75a4e07740e9060c99ddbc51c01dd958246d46c074064a94cc0067dd3ddc65d8019b5060c5dcd5f0f8c01d484c11e10a97208041a6f00fecb5041b261e5feb9749055d10bc90e40f0069add981aee57a4c5b4d43b952b81b076bae56810da532804342d00732020449da9004d0737066b003fb71814717690818ff2ec790c8f940067b019ae065f803b728c1734060943a1a982d419a966a064d549b6a7a12c15c1c98794aa506817e506e02c13e042d0139dd8d5a01821666730064c4fb10c55276) (cond (Nat.blt j 18) 0x41d96ad8dc19e87270ea965806a7b71e814fe00765210402a595014e04244fb069b81a6c57c32c5a20edca5805677e77c4b306f941af506bcd9e25add0e810a95108044a04a41b6c102068ac00707f8edbf84b0458819af001b9f8ffb6dd2415cc77b63d06c165b810a04021040c1732810b0403e104810ecb6580656e106812003f611c15aa065dffb504241637b72d41b04401adedcb606c1a5cb72a056dd8cd2c656dcca8176001e066bb71d04241f87410906971d0e810f206aedd4ae06c114db256dd0e81edbf87b043b6e5601016db74109044b03b6dd601066b0006dfd59959134ba16c7a022f06cdc4d418b1311cc44775f212613c0668c197776e4794b613d068b71d3606c1fed810904006df158ded95852dddf45a4bb11b01abe52228032e5d410a5062cc64ef0ec96580725b5d2c1dc96319041978472a6b743a04053bfd87419041a655e677027c15be00068e14e5eb84d5bbc8b1db5bdc4991b01ab64facb9e87b0772590641fd87109041ec3b258e014e400306de400000fc1001d82014cd4c41c8190186a7794b46af067b8c1fc112a4ec07fd190192e0f577f5bf0fe065c0f904c48853b84c88803e02ec8c82f003729481061d42de5b2d0e814ab43e222001a2d52d07206f0619c9678776067ac7e44a9ba03dc391f8dea56b81852c419775ea5b66bc065b4f843e87f84 0x5590fe8193a52d06d907d14e0180193e1f66f92a5002f418655f206ed93c93d01801b4185ab03b2a5a0117737637f57c066d0fe02d81b621f20018625f0068cd7b8186348de55911b53e468112d5a8182800a5434042068b19ed9f5481e0b6002ec2e4806bdc711b8819bf7bc06ad4dcffb610641068631a5cb73a040060f82d99681985c4dc3fb2dd241575a6cb73a042b93bdf840060ec2cc1af10ab3ed4ee5977e006316e36d5730ad002d019b273d069b818fa0018385e653b20606fc41a3f72a008710305fb5fe5fdc1aee4f20c1a6e081b327bb2c19360a30614f6005a030178c2c14dc2a93d068c192e5f533606d7fd01788183506ac41bff7e87ea536060914dc1a6b12545be0a6b63fa065841a419d306aad0dd76a2067840060cc2b17841abe5bf060d0da90f85c43b2996015d85340608802ea5c411b976f07a2c1b3a061b15f829802e594812ba12134194306cac5886a5b963a05dc405bc5ba5317b2007410304806b9019f4067c01f01ed5a02917ad4e03b6196010296d90a81a5b632a05bb57fd9ec1936067a01a2a06a82db210e812c05b35b5060a14a5fdd4a9399984bd87410905491eb1ea819e54e106c845d1a9819a510032e94810ecba58044e01829001aa007e00cb84305b9a96dcca81064ba1cb506c1069dd85e0068dc3fb2e60166dec8fd4b0419ff001ab85a9)) (cond (Nat.blt j 21) (cond (Nat.blt j 20) 0x40062b849d8f04a419313b807e6b83eaa97cb4b0418e006aa01a6e0669818b00b60edca68041a61067841828a5cb93a05c8dda52e4a3785ab0a65208043a994a011785705a8965b43b0403aa590106de99a47b03b6e5a01068d4a56f4a357b2b0009852006e4f506c1528410a042ec00fd6ac6fa065edff825cc8201092bc1ba0062e018a4401a7c47463747b4f947d0d1f800fb0628c1ab5064fce06adc1aa366000187f0fa62d062d9aa418a2381bc18b2a6cb75a051d5d981b7106d9d8a5cc6810ea962804786a5fb52c1064d01a2a0edb92805ba24adcc68101898187906bd43cce6fa5c18fb3a2583f2a5a014a1111f83062b9a84cb01a72065c0187a637633068b1fcc1aac181a2606888cb8506dd928d8b53bcdfc3add4a010188c18766204c03b2e90137d6bc068fd09c7e8ae95d14f01b731c1aa9102ec3f088c6e8196d6343a206d9c1a23062ed8a2dd750ec10edba68053a91a40070e01bf02251ee3ae46d065abf6dd0641dba531905a850f000e95f906984192f061c694ee02c16790f50a95308046f8400186b0e629acc1a3600ba757041bbc5311c6a045b918192b061b59d03c87c14c820aa0b00ae3f7001af4070c07c5ebcad1cf47f47e9194aa40254c4c176200186806b8c1aea1841a506ee53d53ddabcbc419b856547900d9847041a250edba580419fc061d8187c2b0 0x40063c85b12dc8fc3b96c18f98d3fb61ce41001baa67d16a063c01ca606eb09f41aac0076321056a419f13ef52d06d9419e700fed850403fb214123a1bd5ab62f0018eb06d919e57ac30bb7337a5271279069a1bd419ec063f803ae11c106b94186c069edd8818d3e08bd3d86e53d01bbd741b89a539c0063a59dc196c3f30b90a8487ec70ea532804714ed57a00299498100ea95405e809b01bb9a97eb4b05bbc19e6063e01a7606b801867789908a93881a400639019330659cfb8d00a75310402a5ccc11f406ef57a81e02842614ca010b14f100a653304196f0c8dcf6760087537040062f84dd9a418bf0719071f006ee53c81f5c982b93ca5d84b041a7c09ba5b9dbbd690fd8b3f71fb3f01325b21fc26c5f6130004dc18bd667153c018bf08a06b0638419231fb3f51fa004d01b3406cb003ae10c152b06994193d3e40d789b066cc1ab5071813b8fca5db4b041a6c1eb06ed19bd4c52c019063e11f70018b8131062e41b81ddc801aa3064ecf882a1ce91ac02e5d1c1069c01807d4a0097436048f0bf02d94ca015b557d06ed0196410a1f40eca62804f9d6c81a7347a066b55062e43b2e9a016694aa52b004b418b32296b66e466806ab419ab062d53064f52b14a9506ca52b92a5de92bc1ba506ded6081ab506acd9c82d468c012c875d43b05bf81b255fd6018f91f55ee5b616c1) (cond (Nat.blt j 22) 0x10ad0a6071c51991ac1a55a99ec2cd8b5884006ec06c9df4b941b81ae86ed52a875e43b05be97f81b3500fed45040064d019356e206c1244215eb6345fb06a63653f0c1ab17c1ce90097434041a3c7ab0a7063fc1b62006b5af9b801933073e58d019226357b87b07b6657c52941c3b067e59fffb6e5e41061bca5ec5e52754a8099d08884b859849c1c2c062d4490b9468d7c99b06845fc06be1ab067dc18766320648003fb60c1549ed8fd7b058cc1bf106fac1be5063801a711a006bc5cb818be2aeb610e8196d843a043a03b6596016bb7efed9f74b056e41c25b5d943a04a2406b61a36b4064a41c3162a063e018ae341bbf76006bbc1aeb728177176281965fed8709058b3fb61c641ed8f74b04187d061bc183b061ecfcd1f002194d41bad863a0418b36b50bf5b27e7b5d843a041bfd0edb528054ae506810019206621f00fc63063a7a16bd6270ed86380418be061d3fa1c4241005dc18fdfed87490419fe53a63e06dc901ec01a99aa01b7317573477a5b5069ec18a05393a3392c01b6fb9ed76a040361d0c1fed7419040063d81bb16a26a41715215f95f8383981a73072b49649732a0418bb06ec96c0a8c1ab21c18bd061e41bf02271418f8116d036b506a904b56c5f9f2bb6e6810ee0018f40a00be0ed06be806a067e16d063cd7d018e2064b58fc38c36351e30ef1270e8 0x531a2341afc0d8b402994d81060a1ea818f8069c40680194c8415c3071a49a099418267a8532840b041b7001c89bfc7bd706bf59e1ef01b3f474668069b44d9dfae57612c12b90ee06d981a34061ad7e06ccb946dd48007201ed06fb819f50097536052501afa6757b94710775a30ec2462e92b600cb9640445b700ba6370425f416a063dcb07091de438cc069a01b7a06bd198c187f7ff071890d000ee62206bb5fb00063cc4069b80065b01be86fa6f71e73c1af56707b446c07257e0e7101c730688c1d4d13c066bc197fa6b953a0471661be0755f0197fd8e5d0a810019696f76f4301af266d139db954190418b00cb9538041a360019666f40659c906bbd9a9eb91984d8af86f866a123700196506f85bcc7801966201aee6697ad46506b5770e0071b019fc184d418eb063b41bfa00d8755040361d4c1067a81ae8066d1fcc8d41c362a90ec962804a9d9f72e7b5ec123201bb819611bb0c1ae96647a8242b86072fc206606ac4df8df1a949fd9e419e71b306fd418e80019601b81ba06fa85072f880b409ab91c83b8dec1a200628cb9c06ec067851a01d8b4757a406ab48155f44093ccbb41c3d00193e1b61b80750678119ca1c406789bc5891e8fa1ff52c106ba450b10aa46a46f10189f819fd8c401b6065c9d943a8193e001bb31b53e306e4bb6a100193a1b21b406ed4032e9881))) (cond (Nat.blt j 27) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x1072b002e58881bad853a058c9ac45b01cb0a6b972a04055da48d9d9819bc06d91afc1823301c240658cb0e173e57966106e9819fe06194029d0c010cba438041c20066ac1bee43535eddecdec43b6d8a0106fec32dd4e01fed954905ea002e9d04162b741a0418ec0729d4ae9add0a81bad953a0458402c19b2072e98dc1a3006fd81c6607099bd01a382a26ec01cf88aca06ce5ad1fe01b7b42c4b0084ac1a71066cd09df80193863601cf4906ce1acdfdc1b7a42b068c17f18d4193701cf01c39229201b376b27f606de50a92b8cd81a75069bc1bf7129068bd7ed8d01936001af6063a41bf6069d00081be5003226066840101bf500306fd80081bf70019a773573222217706a06cc1aadfbd29c1b72101af806bd0192106ff1bd05a42061544881a681eb0629d4d0006699cd01c3122106906cbc19daa9fb8347806b95ee02994c20106dc01af03ea17506bd9bc8be929418e932d06eb81a663f11203f206af000670689c33e20097532041aa4064ac006508ef8a01cbc1c2c06db87f01881901b2a6a57e94a1068901d202fd06df81a7e066a81aa206690021504c106480b943b2e5a016419250649c3e8182f73f070d18cc9c58901c721b7629751a06e57506c1378875d41b04de41bf10cb93280419e4b9d853a040065e5c9c7c9a701b2267d7e1479169201bee6fc6e64ac5372f12be 0x5ed2db610e815f01e86735f27344ab067a2d93606c14ac276001d6f072cc1a2b2c1bf87b62a506fe41cf1067d0806c9c021909c1076e818f700a862205bc81b21060e9ca1c9c02e1888106184183f6e657a4f5074c019f9065c49f41c09d431227aab6d874a057a8006899da03b618a012f506ca5cfc05243a00769000c1a71009853204064201ea9b981863060ac1af85200819e9401ce6001dc9dc1d41e1ea49e576e5060a81a21411069841c67069fc5e40254c90100975230401d4c80167ea9edb5a04e06ea54b05bc1cf7a95cb4b041c24231973b41b0418eab52d41b04596b532a0658ae06c1061a41ce8a6cb52a040069881b5df9e84c6ba7ff06fb850097533044c81ce7527065f819e0531840b04006706a77b26b77e25addff019f300a9754042e54ca01068c41c37069bc5a6a57b52c106df0183906b98254c8201328410a058a10428196b832a053f80776062773067a498c1b716ec060c13a01bb34646c1922641c31070bc1bbf068ac19ba074f14cd4c484e946666d0a541080450ed1a976a5a5ba5d84b05f905d43b6d8e0107b00b9632059e0192601d067901cec06eb90ff725d06410709c1c377252352b36fd01dbddb08f019e2481c2a0689002e54d01061a01c27066c819e906da5b9018284e0065981968401a290e6763627186881960064d2db614e814a3062ac8536) (cond (Nat.blt j 26) 0x106d8c5d88c9fcdaad881dc1ce19b018a21ff0ab0cba518040294c4410cae41a2432a810a045857900069b6e93606c1ba3d81b04ca9042815e0001e2f073cdfd81a41a69066b019ae25da82e1042013e33fb0a74108045072bc4061e1d98029940817640679c32e942010708cf8c1832620001a642be1b11f27a6060dc89407f00bc3431bd764062a81c2d4be069d6e5f612c10f2070819f0b001e277ee073ac1841d212bb0b50ba762062a01c2b4bc2cfd01b21068c8fa0196a0729c036e59010668d2d836d9420100764110435904201181bf7ed6f84b049a03b59420165db43a069f6d0e817207297283396bb002c4ccd881ae9bfdc9c07e20b02b17e4075cc1870070852c8206bdc1a394ad061a819fe73801f842bdf8c1d72061bc1c204b1141c6a00db745041be7141b2d061a1cd819fc4ab070ec26a101efc2b5f842b142ac0619dcd402ea5801061901d6f061b01bfd4ae00b9743042884f89d95ac1bf022072f0608ded88e819e7739067dc7d07e407bc077ddef8f9018a60983108041b36075b02801869094c019819f75647310671a80656f7001bfc3c2a0aa46073d41dbf067e0c06c9d5a0506fe52a82075ad2959ec1aef273001d72072d81a2e381bfb0a706ff0aa0406fe12a41cf4067dcb06ca85076f818fb19bdc1b26060fdcb5cb076ec5a006bd01ac19ff1331ef0767b0 0x112b07280cb01f08b01db806b4650638dec5031ecddc0a881a79072a01b780edb658041a3e2474802994c41770101d6652b0ed1aa271060c99cc32fa0a5b63d81b054b5bd400698d4b82881a696f400183a060e01c7b7ae069d01dddac1c77071ccbecbe82060bc29d9c0032606ab041a62fd7ee7e637c00491b2c02a5d10100183400874150419f1062fd5d40079b41d314018b87a607122106042243a063b9e950b0d0087417041c64072b81cac065067ad94e606c14c1ced423659410a045001e69074b4c0fc062d1e88ff81b50d9ea85072ac1ca9067a11069a81a6e065e0197e00a97460450a94108055d419f0081ce973f4f7426001aa02fa06dc98ec9f08edf88182617a008069f83e01a7f2f97a60691f91c1a66069901bf900a9736055c819ed2670a9710804025d044109ce81b6206db819e16372782377be060885d80103159660428123506d980060982069e5de940d5001e03a819bb003c018be071853c9dd9dd41c35068b1677e072fc1b3d0619019bc632001cff0608c3bcbb81d83b81a752f0069d84071f16777062f41c604f13d0f04f9cb078c8907a90d41b3806d88ed019b9393d9ee9cf76e9d064132a740a048d41a295ea167001e39060803b01cfd073f01ccbb41a734ddd018ba070f53b8c4263fa00ba8130419b7066ac19b50668c2ac2e4a00974130539c1cb90ae)) (cond (Nat.blt j 29) (cond (Nat.blt j 28) 0x41a75077b16981ca6065ac1e6e073b0021d00c106aa82a5482010a96518041aac2f96256b60758c1d61061c418776bc1fb3262bd0678018732fc2f7001d6a061ec3b859859cd98da18074881e68334069cdea01e6a072e15a56881cf8070881ca206f98f00db971055fed97490402e58d4100b96550418a1965b42b041ba100b95310654ed06c1077947ce54ad06c173d074883b654a0173b00d9751065d6d0ec100b975104036dd5c14b0069b01b3506cdc1db3073dc8d418a0071bcbe019340ea0ed001d3c061a83801a41ae0574071d0193906ee01bfe072801d2806ba01b224ae7be7a57bf076f9ec82e54820176e76c129ae5d681a6b952a05cec1daf069a0006af01abb33606513506b901c7c072d81e3822926a7fe06cd8785ce6eb61d681739752840b05cc000b91320b7062233078d41ca353406ec41aeb13a061e01c677a17267ad73b068d019721fa7b84fe061b81db72677ab06ba40081ea600cc44bc4b4186432f0b71300600a10c1e3306ebc1ab95b7433231069f81abf06b8c18787b8073fc8ac1c6577f724a6cb95a05ce1ed41a31065bc032f12e07f081b7506a981d41cfb627069f14ac18fc530071fc0079e81d3d06ad0cb0186112d12c74cb91e81f919c8b8317c76a2212627c8a17a818f547306e81968c4281069e9a6ff5fe77a073ec18b87f50672fd001e786c183f 0x1001db54f2001db54a6004a802594dc1002c50e400b056c001db04ad001daf17e1250ae06f17d0c196c073bd6811064e09fd2801d6d1a60e40738d8f818237f9060915a81c01e237f77f0fd84109041868060f1188017c062c018ae17b37d06d37b3c1d3763906090182506bc88075adf85700b964504193b073b15f765d0424100d97430402e5d04106a901aa27b9077ec1df946c065f81eb9072f4cc2e5b612c100d8747048a4d841d712eb36706284cd8c940062a418a706506bf01982958c9ec88078901cf206cd990a602c12eb182075bc183d3eb32f2ed077d50b0bc5b8018f0072e400629418a706be81ce81730640a36307b0141b342ea06a06f801a3f073c1ff060c187c6bd0f4073915d55dc1a7d077d10ae96e10a816b4070d418e6001af8372062942858b9eb837fb1f22285a17f80699c19731f00edba38057adec479c006bd8dc0bc8ac41838061f07ec7c01dac069b41a2b072e19b07c47a407c5b818a206bd4dbc1d29079c41e6f06fb41cbf33b570218adfd9fddeac1ae4069e01def0c1afd06c9dda696e5ca812f02af060d8187a1f90018a036d745ac1af30749c1e6d33919fd41a76077b5fd01ae2069e1eb41beb079bdec41972069b81ab8087e0bc018372ee2ef42606bdc0075b41d6e0f2061fc5a8db1c36a15fcc1bea074981e6c338069ddeb01971069b41ab77f4) (cond (Nat.blt j 30) 0x10650a346107ad51e41f81f1df2976d0e81075c018c009506bd80082ac00c2940081f3700d481fc206d075536075edc8c18003ce07e071079c81b3507b105dc50a907aa81b330790ed65280418ad6c1d6900f87450404ca2cee1a061ac1d67062ac02122c1ec5ec18c1b3107c869b6d0e814bd7a006b064ac00ce6c008d7000c90db9438040181aeb006077ac0141eae00507900506aac0101f00195005540117003600081b40079067881dc1c6106b8064c18fd1419680de0690a672a7367b6074652981b041e7400207ccc1d43065981ef0070fc1abe077067801d63741d6f342941efe066a818233271360731b3079dc1811e00081d819bf07589c074075b8c0a406e061d819819a932626b065ac1881aaf001d419be08f0a3066901901b01b41d35441cb37f5061d4183c7c1941e75066a1fb91d0c95e0bd001c81d019bd0a206c077a818b8061cd5074d019a7061d019003ef0639403ee3a0007ad4cc0063f419ab005c5aa800b9942b80b0400b8431002dd7a803e606cf403e506db403e437800f8c9b803e2070a003e132800f801d38002bee5d0424100eecadc006d88abc03b9369006d43b699601001b3e7f4006d96e001b10eda52804006ce9f9c01b27af0018e5060e8006cddab400638dfc000be768002f5ec400bc060c801ab0a97418040076add840062f19940076a0037210c1 0x100309f2018b300407af801418036e54a01004242356f0011e612dc00dd06b0037c1d00081d770080ab066ec1d8201d5993ce1c62fa)))))

theorem ok : empty (outer blk 31 700 32 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_case2Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 31 700 32 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1931 : CC8.value h 1931 = h 7 8 11 := CC8.value_turn h 7 8 11
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v18, v291, v564]
      cases h 0 1 2 <;> cases h 1 2 3 <;> cases h 2 3 4 <;> decide
    · revert hr
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021, v3294, v3567]
      cases h 11 12 13 <;> cases h 12 13 14 <;> cases h 13 14 15 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110]
      cases h 4 5 6 <;> cases h 9 10 11 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475]
      cases h 4 5 6 <;> cases h 9 10 11 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291, v3038]
      cases h 1 2 3 <;> cases h 11 13 14 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 2 3 4 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1931, v3021]
      cases h 7 8 11 <;> cases h 11 12 13 <;> decide
    · revert c5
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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,false)],[(2475,false)],[(291,false),(3038,false)],[(291,false)],[(564,false)],[(1931,false),(3021,false)],[(1931,false)],[(1144,true)]]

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
  (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1127db87109040125cb871090400a6ba871090400bd0ca87680400bb0f809876580401200dc87480400fe0ca87480400fc0f20d987480400fa0f00c987480400f80ee0a98748040082d80082f400838800ac0e909876480400a909865380400ef0e509874380400a509864380400a309865280400838c00e80be098742804007e098632804007c09865180400839000e10b709874180400bf0b509874080400b309871080400e90a921080400e709821080400e50a621080400e309621080400e10c521080400bf0b521080400bd0a521080400bb095210804006900dba9104006700cba910405403ae614101300db98504044032e614100f7c02ea61c100f00cb97504007a00eb87504007800db87104007600cb87504007400cb87304007200cb87104006907000b987204006706e00b98700403402ea59c100b00ba9650400c02e6180100000003c1780261d90100400ba957040000005f0402ea55410170098754040140366100100300b98400406d1009874404064021d514100600c6541040100259504100000013c10076541040180261cd0100b00b8723040000001f040261c90101800843230405801d0c8410000002bc100b871304000000bf04021d0581009007421104034014c84c100b005321104024800432150401c600432130400c0148408100000023c1000007f0400000bc1 0x1edcb8790400f8fed86490401fdecb65490401351eadba9819040227feb8719040225fdb8719040223edb8719040221fcb87190401ffecb87190401fddcb87190401bcba964190401ebdb65419040139fec7219040137fdb7219040135edb7219040133ecb7219040131dcb721904012f1eddb872190401f8dba42190401f61aaba942190401f4ed842190401f2ec842190401f0db842190401eeba642190401ec0aab8642190401ea1af0bf76542190401eeec832190401eceb832190401eadb832190401e8cb832190401e60eeed732190401e40ecdc732190401e20eaeb732190401e00e8db732190401be0e6cb73219040085f401bb0e31a8b8732190401b9b9632190401b7b8632190401b50a476532190401b31b2dc432190401b11b0db432190401af1aecb432190401ad1acb9432190401ab1aad8432190401a91a8c8432190401a71a6b8432190400c28c03dd91410068c688297dd0c864100507f00e76450400c1f0039d5141005f45f01ff9d0c864100507900d76450400c1d8035d5141005dc5d81e75d0c864100507300c76450400c1c0031d5141005c45c01cf1d0c864100506d00b76450400c1a802dd5141005ac5a81b6dd0c864100206d005a059c199d90c86410030610985438040164163123654321904012fedb870904012ddcb870904012bfb87109040129eb87109040) (cond (Nat.blt j 3) 0x4022495cb74a04022232b65cb74a04033aa6c874a04033896c874a04033632565c874a0401fa2f2a96b74b0401f81fa2b2a86b74b0401f62eea95b74b0401f41f92aea85b74b0401f22fba65b74b0401f02f9865b74b0403282f765a874a0403262fc2f5659874a0401edb9d643a0401eb95d643a040176a5c873a0401e7a5c643a0402baa95b83b0402b8a96b73b0402b6a95b73b0402b4a96b43b0402b2a9b853a0402b0a9b653a0402aea9b843a0401b72aca9b643a04016295a873a0401b395a643a0402a6a96b72b0402a4a95b72b0402ba2f3439872a0402ec642db1b0402ea842c71b0402ee832c71b0402ec2eb432c71b0401a2864b71b0402e8932b71b0402e6632b71b0402e42e3432b71b040270a9b831a0402ba642981b0402a4649871a0402a22b4439871a0402a0629871a04027e529871a04027c2b0429871a04027a2b4329871a040268639841a04026f654871b0402a8166642871b0402ac632871b0402aa532871b0402a82a7432871b0402a6532641b0402a3432c70b04026f871b70b04026d871b10b040264649870a040262539870a040260429870a040130641870b040275178432710b04016dfeda98904016bfeca989040169edca9890401671fcedba9890401651faecba9890401631f8dcba9890401e8fedb979040233fedb879040231fecb87904022f 0x4c837279d2c100bfb6e79d2c100bf36a79d2c100beb7239d2c100be36e39d2c100bdb2e39d2c100bd371b9d2c100bcb6db9d2c100bc32db9d2c100bbb65b9d2c100bb325b9d2c100baae5b9d2c100ba0bf361b9d2c100b98beb21b9d2c100b90be2e1b9d2c100b8b7179d2c100b836d79d2c100afb2d79d2c100af0bcf6179d2c100ae8bc72179d2c100ae0bbee179d2c100ad8fc71979d2c100ad0fbed979d2c100ae323b5d28100af2e7b1d28100aeae3b1d28100afb73add28100af323add28100aeb1badd28100ab32e75d2c100aa8ebaea75d2c100aa32e35d2c100a9b2db5d2c100a92e9b5d2c100a8b25b5d2c100a82e5b5d2c1009f8ab321b5d2c1009f0aaae1b5d2c1009eb2d75d2c1009e32575d2c1009dae575d2c1009d0a972175d2c1009c8a8ee175d2c1009c0e971975d2c1009b8e8ed975d2c1009b0e861975d2c1009e21b72d281009bae371d281009b25b71d281009a89ca1b71d281009a29771d2810099a5771d28100990dcd9771d281009a3236dd2810099b1b6dd281009929b6dd2810098a5b6dd2810098098a1b6dd281008f8d9d976dd281008d8cd2ea71d2c1008d2e5b1d2c1008c88eae1b1d2c1008c2e971d2c1008b88e6e171d2c1008b0ceed971d2c1008a8ce61971d2c100cdd972e1281008b29b2dd281008aa5b2dd281008a08aa1b2dd2810089a972dd281)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x404a9a9feb8a04052ccb9ed8b0404a5ca9ed8b0404a3538ba9ed8b040526db9ec8b04047fda9ec8b04047d532ba9ec8b040479dc9eb8b040479da9eb8b040477ca9eb8b0404fab9edc8a040473a9edc8a040471a9edb8a04046f524ba9dc8b04046dca9db8b04046ba9dcb8a0403ecedbf76b0403eaecbf76b0403e8edaf76b0403e6ecaf76b0403e4dcaf76b0403e2ed9f76b0403e4dcbe76b0403e2dcae76b0403e0dc9e76b0403bedb9e76b0403bccb9e76b0403bada9e76b0403b84e6ba9e76b0403bccaed76a0403e6daeb76a0403e4caeb76a0404b9dae876a0403b4ca9d76b0403b24baba9d76b0403b6a9dc76a0403bacadb76a0403b8c9db76a0403b04b2ba9c76b0403b4a9cb76a0403a2dcae75b0403a0da9e75b0403a4cb9d75b0403a2ca9d75b0403a04a6ba9d75b0401e1cbd965a0401bfcad965a0403a04a0ba9c75b0403a4a9cb75a0401b9bac965a04047aa9b865a040368edcf74b040366edbf74b040364ecbf74b040362dcbf74b040360edaf74b04033eed9f74b04033cec9f74b04033aed8f74b040338ec8f74b040336dc8f74b040334eb8f74b040332db8f74b040330cb8f74b04032eed6f74b04032cec6f74b04032aeb6f74b040328db6f74b040326cb6f74b04032433ee86f74b04032233cd86f74b04032033ac86f74b0402fe338b86f74b040322dcbe74b040 0x58d50d03d963267402590d011637ff6dc424132e3f25677c258c82014b2412c0314c82014317618e813692217f2bfb6281013e1780cb4fd5443d0fdba5805890db8948d2fe3a400b98570402ea54410fdb95804c3b90fdb85804c00edb950478d3ec7ce96e50e813e01680ca53080404ef2f82d895090c0fdb86804394f8cbfd4e104a44b72a1c641095320805133b00c80eb865f12f23782f60ca9658042a594e013ae0a95328042fe56e10e811be013993a4bbc3f6dd201563edb710904dece9d0a530c964380448032a4ca0132f32d1bf1b90fdb65807276e1a812f15300ca86580594adc6c1cafdb8a055ac3f2a5601331012bd2f8bc0ef03fb5d20143f0fedb58043fb6e2010fedb98043fb6ea014213e52211290f532d0fa94380402a50c8100a9650042a590e010670cba4380432e9960122533b1b73fd221ba6d73b0432e5960100a64240402a509810a642080558c7d14bd2d8f98df0de0db8d88cf0ce002a4c8010a641080432e8ca01bad863a06eb610e81365ed84109042a58ca0133d30032e95010cba5180432e94a010fcba58054699028152a631a072ffb66810cb51080402d4850117cb5d962a0402ae0b80a9652806eb619681a5b942a0594a1c6c1521012d7727fa2c1012cfb27f62c1012bfb67f22c1012b7b67ee2c1012bea7fb6281012b6a7fb2281012aea7f72281) (cond (Nat.blt j 7) 0x489772bae2c12b000ed44c373ae1a815b201694edc40b900ca95204ea03f7256010be1ab00ed11e83f7296010d7a02d8ebc796a72e1a81692980576483f71d2015310b4382e94ca010fa532804294c820100fa954051b04c3b71c424126b3f50fdc43804ae036ab5a4feb7109044bc03a843642695c843a0437254a0117c13a0c96528047b49ec3f0d0cb8658051e005753a31002950d013aa3a836826820d126243ea54a011b33ff25a88a01398e81ac5aadaa57dc259442010065314040294c90100a542404e90e88d889883f719601183fc3ea596011ac0fdcba8048c7b72dc64165cb43a04fa40236edc87190597210e81422012e4dcd585594181d79f43f0a471084fd5100edb85048d0990ea01f002a4c8811ad1790a95438042a42a83901ccae02b13c43254ca01a6b843a041cc0298c9815bc3e91978978002d50901c5d962a049948dc036e54010fed9580403e24343e60bf00a95220432e54a01cad865a042c09e43294ca017c036353053130fc56b0d38f0745c49436e10e0106400b864104ccc7b41a85c41b51bd033d3ad5a357c00654110443363a00c95418056e3276d968106c00cf54accc47203fdf32f06606933906a241b91196985b4c3e50096424056b618adc6c1201ac32a54a0134ee08b16b717618a8100ce1498cb03fb726010fedca8043fb72e01066243fb71601 (cond (Nat.blt j 8) 0x13f1271179003b01edc682edbb5bac700cb7130421fd605cd4f4000dc87507f721c641fdc710905a8800e659456e47a66d5b92a213c0b552c6e70757394aa4e64b80dcb43805200edc8504ad3b721c2413270af00cb841044e4372e5601213b52c402e548816af0ec0ad0dcb528053dc1acbac6a6d7250e8144032e50412bf0db5308042806876fa1968116301a8da842c002d4c901b5c843a0696e10e810fecb5804372e96014f1012a12d02d040db865804795b13b2f92e71a743b0fa93280403f75f04235696385a4284c018002e191413b62f85b11b606918567b6790630a63f8286e8f0feca580697210e812e058bd0c2c790ae09a5cb43a051c403f25eb3fe2f41b20dc96580402e190c13b00fecb8804b944a01898c15f036a196016355cb0fe0dca9580471bf72dc6411bc00dcb84043f6a5601336bfb22812e901788ed88a04b806f44651214710dcb658041b4aaa572d0e8100f90fa178802a194010dca65804ae188d5bc3ed8a5ac0f9110ee4ae243fb2a6011f100eca8504b8037219601dcfeb8a041889d03e294adc6c1caeb65a0437294a01008b05ecb7109043cc052a3e43863ba228141b18f52e06d840fdca98048a6a72d9681441acef83c17f405b33e15273b52cedc0255090163900a9654059e0ee402550d011f41b200ca6500432994e010ca6528041854f02ed1ec30e8 0x12290b9632805de4af8280ae92e8d1a03a43aa12f0f41ea1402994c810e0660088d9ce04801a12d44e439c1a41f41a8cfc000a65220448c3dcaac04b800a65360402a54d810ca6328041a72bae1a8100eca6505cc0cdceec8b832d94a010643bcdcfeb6a0402e653a536562693a96a0e00a93240458c2b4372e4a01a9dcb6a05bf02a64ad506815a800a532604eadc981fc89802d9488101ae5cc99ed2b41c11a4188eb44ec1849b437214e010dc863805d0af1e1714e54b54dd4d437210e0144ee97a0d2402ea10c14bf65a843a0436a4ca010dba65806a7721a81a6b842a046f87e07b1bccdc87ec552011bee96e58a810f501289dacd98cf8189a012865ae10e81078605d76ffb2681011f91e82ed73360c6807982ae5b2d0e810a64ef011f1b814a832e10e010965328051d89e03a4600b7215053ac48c71f06f20095324052e02a02803fb256015727ae1a812f6011d51c43909cdbe06cdcb11bc3b2e1a015e86bd0b00ec43e4837194a010a607b1eaa6cb73a065698ca816ea019f17a91c18f9342c00dc8640437190e0122e1a400dc985041c59cc3fb21a014680fa0a976dec87109055ad4adbb0260c82010db9658056c4956d0dcb868041c50c90a81d437194e010fec6580468036590e015e63772631655b947395dc83a041b03f373faea81d9eb86a054f8062f0fecb98043fb2ea01)))) (cond (Nat.blt j 14) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x575805327206ad7b14dfa54b0780b984d94b85ed91cebbfb21c64145f894853fdb804f8037194810ec483fb596010ee4b5bae12811e6494c9422e4fa5ee16172e1750ca87380406a652c6fa4a00fed8680403b6e0414e6526060ac6e059c71330e37285ea0e117e22a678a5db83a06576e0e810feda58046fcadf67b21a810da9658043853dc05246f26f61b252016d0b77f33fc7a315eed3f8ae04a13813984c438060e31c6f36bb21a812094eb4e3166136223dcaec8b05789ca9c8805216ef1af16a0b47f03f97a00eb965805edd3e8ad04901dc6b1ec53b84b42f00372a4010be0feda98046db6bae1a8100dc9500436990e011754e71fb12e5bb1626fb6fd01afdb85ba13e86a04dc3fb1d2010bc4f506d37735fe8695ea9ea13a403b2dd0100cb764042c935f7259e046a60c3fae1a0113f2aa0a90fa4280a116e0a05b61701f6019bdb8d3d5bbd6d42b0316412222f0f94806e24f477b2321311b37f10d7c0216312122e0f83e44804f31f510bc406e013bc6eb84a0429005ec6ea63a0ae5b00f81f04fa004b02a432d94e011373f45ea6804ed4e9195dc02194d410cb8638047b82e594e0100cb843042a4b8d601ad93a15a15d849470ec1f11643a227c23f006532105cf2d7250a810bf00edcb704206b0ba5b901391eb4d90e8373fae68107b3b301abd8a15915c12f83fe5b210e81 0x17f51b61b4015bdfd8ac156295fd0f55b143d07e0a22291b83877b02a81771b159bf11c50c4fe40372e1815c787b2bee2c1a9c843a04685ab10a03b2a56013818395b70da532805fbc5dc6b86c00575201c4182e56f3d88d7dc3bd6acdcc1e01f053f54a100eb84505871a8003b2d08100cb723044fcfb81c1c19b2e95b27eb015c5cfdadd5b41b558c4b4182a56b0742c1d44c003699501108a0b9c036a54017e85651b0015b9cf1ce5ad01a95804a81827568217f17c03a16901c41d47f1353848fb8456a07212d1b70da652804894037195012e30717e55341ad015adce5cd94fdcf455f95ed0e55a107240f3eb06753d274178060915941b97cded07e49e061b2205f85ccfed4ac182ddae865a04695a642a0436950e0136a7e152e1e01a21a0014fd4ed59c1b87d4a17977c2746e825aad0f4bec6b85ac5e8652b1745270ec8658041a05b836990a015a100fec850419cda8993fa1c4241623014d844f6145a418630691f017f16bfecb71904c976bb2e2810630021ed17c13b1bc63f7ee2751262ff01ca5ae14f81947b05ed4e93e8a7e746063a7386b200fecb5057f43b2dd2010ecb858043c9fb1aa4488b2fb2ed2710feba680403fae90163953311ae86b48e515674c3faa56012e8a9ec86a053014d88e431146405354a92d4c5ed0c59fb14bc46b62380da653806a76e1a81) (cond (Nat.blt j 12) 0x14b50db9528046c46c822f83a23374602341e300207b66f0e836f7b507e43d67b4711b81b41b501781f26e58d00dca92041e59859b43987f16ed5ed994b3363330b9652804fa02b04e88b4bd1281ec90f1ac9ac0ed97d04b836e4ca0112b0a93208055dae7210e810609836d94a0112d0ecb928052846a44aa4ad906811af4b26760db532804c950428101fe5bed6d54a42ad5c56c498cb00edca5042b803729481481b4021c8541062b1ffd8c9981fec7bc18e3062f418bb060a48d08d48d88de97250a810e61b2a5d843a055d94b91a98e91c1bb05e06d0dc04b05d0b98036e94812f7621a5b842a044c91c119a976e0a81166b82c71b0407795ab281958958b58e42c88e47a053e333b3613a74692e44272ad2e52ff2ae0d9c51ddcb08ec6f8423f7fa62708c883801822060818d48bcbf4bccaf83ad9cc6bc90e81c4c468d9fc69407785aa06462c624251a002a50d012390b03394256373e12e22373a52ab66f1bca6c843a048f1fdd890aadca403b6a5412e147306443762700a942404cf11f088dd67a0be445f869c680782eb210e8100a95200436e8ca0162166b7f82b62f501dbd5d9c6246300a92301bf7fd0a50fc2b75b846420032a180100c8643055914f0db0db90a1ed469c5f1c854d0184fc0da0181ac97ca1b2d0e81229a9cb43a05efb6bb196811d7b48060fd6f6972d8e81 (cond (Nat.blt j 13) 0x407fc060943b71d20100dcb71056fd6f4dbc32990a014684622c062706c0618d8ac02ea140100b98500539d8b48e01a418667b23af061b019326a3952b71b04cf89a018790ed9528043b694a0195db43a06976d0e813302e9267cadb65a043b72a60101fd9fd1dbc188ba4c7a1597fd8dc9a818a22c788372e16016240618c183d7a93286e813b7f2e2814b5fcb7109048d4cd00060d5e060e9e982614ca014720ed8658056bd5e567aa852b71b06176d0e810ed85280407ea76560c5f5260061e0372dd20177662c00fedb5051f4f8d6d56c4b4a10eb8538043ae196017a21018fc7f939aed6a4beddf036d94e010ed6538056cc5017e113be4666a436f17f7d976d0e815b10ed652807b7f2da8101f897d0d6e21ac4626e4296a0032e11414770db863805de460e032c5a4edfcb9a043b65960157a96db43a07fb6dc641336063bd9e005ed183a443ffedfcbaa0405bf10690ebd79d2843b6a56011f1edafb8b04072e2762250a2060c59d819de54389625ff5da42060fc9b09b47a56b95992a06c0ea18b86b0bf9a6d8e92a87a87912815f0eb005e721ff1da018220662757542428418302246651434a91e357b4bd3ab37b00edcb304ee07a88847ccba87bc7d0006427322200edcb504be8ea0e903f118807b011fe1d909c59402f5107d6656712201e22a21695f942d6b71e02e73632e8 0x4f88193b67e0695f85bc3645be5484fe52607b3a600dca67059d52b57cceb081818ecdcb710907fb5c424108fe018fa2e267766912b22b4002e60ec6528047a91fd7c4accb00186967e061b02ddfe0036e10c14f737f66f3a6c9ed86a053f8c0edb74805fc4197f061df6e10424173a2317e61cde832a54e017fa66f2be0ec653804255042011aacaed86a05e80aabb3f6da81019d0dd91f9a8a572e0e810fd1fdecfdbaa040060f81836671060fc2a9fb0182033107576173f4bf4f1229064a19ac1a400000fc100edcb1056a40372e0c100dcb43058441cc032e18810edc86804807e5d7bd8d43b7196015f014184db0d63c0ca643804ab8abcdc9ead7c5fa8dd4e2cb8e57190a8136806385ca0efc1860061a028036a1ce0100182b060d1eb19981fd1490a09ccd36f2e20c96538058ac9997bdf98ba8ae41d818bc7253e33bc060f4066406595ad9b9846741e83663b82684263bbc9db43a04a062ea9724ca810018a507006589bac7a43258ca013a836c2af0edc9580562aacadb86a059f8a9018b73b5018c58f41d9cac7d418f46374234ab72d7a16394f3061c8990eedef81d41b83b699601181bddb0193d6ae6be1018b5062cd9f0b801cc8faa76d0e810edca5804d90ff0062d072064e818a26ab4ef635260071061b9ee8edc18741dadc1e0b063e4d27133d309d0e40bdb2b6e1681))) (cond (Nat.blt j 16) (cond (Nat.blt j 15) 0x6e372d2812e656c06c2ad22c57007000db941055a44901dd5b51fcecc036d904157806d06f56666a1ddf89e49183e14f03c06b55c8fd97f98d11fec710904f73b53d86dc43a0657710e81a5b863a04380dc9db019650019310ec85380419ed2746a8008653705189dd4401ba848d0f83d53f0dc872b253673465dc43a040060b81961064fdca0db43fc34fa2641403b720c10018b46e642042e6241c3b72e6010edcba8043b7216016756795611e40feba5807aff72681003e54b3fb71c64196dc43a05ca00062b418aa0f60648418ab6bd06d401854dd906189ff54fd8acdf402e15041066941b58897c17d97d0032e14013f92683380cb85380419713098819bb766261114a8d903090c419332636fa2ea16407c3293f45fa5f845201b22406562b01ae1df019cee93880063edadc18a5066e08fdac4cd18ac3fb2160111180184ee0bf1aa1bd10b4efc1927064bdba62b71b0657298a8123e01acc3b018fc3307e9066b419202e72b332242742a064aa97210a81a5cb82a056e6e0b5c6c14000e8061f5abdfd579ccb08f019785e33ed7c3b6e1a01494a14c072fd4383e84223b15ee060bc42ae09db818aa350959d019253330018272643217f9a5cb83a0406ab16becfdb9a04adc3b259601001875064b418736a8061d8385fb9838036dc4c100ba84704036e114100dba41053e0196d5b8 0x489d4807844956c297218a81eafdc8a059f80064a0a3fb67539cdc1976469103b2d96015aa00192420c67d7350e90bf4280b81dbf47d000649419682dcd0196d062e44d43a19f03b6e1601065c8fddea44d9196172d0e810edb658043b214a015e0ecfdb8a040063f5c99cc818ff3f266c0e2159d93c03aa5960172d0659818b243ecaedb8a04196b067ac2d818a62f036400feca40558c7e0186373d76f42f066a1fbcda8016772e061d02f82842c9a996a018a04ba07200edcb004600fedc50403fb2d012eb2ed06a22c16e2626e1ba5c73b0539018ab3af37e66c06685faaeb2196814a0064940063cc58418f6728067c42e01ec1b152fa2e126012b0ac5a24b46a0062c568028052ec06a0640656b853a0ea9438051850a938d995ae418a800dc8470569089c18a90666300655ae9710ec17e53790018ef066a5c904f41a0af48f16802d01dd69803f72c01067b01fd157913407e0a057767b6710a9061e41a247a53d9bc86bf2790b97ad56ffedc7090419018cfc9ed11a8b1ec27e0ea9328044d43b6a460173272e7741e14f1c6c10953108060c71c2c100192c1350ac219a12f03b6e9601067f0196406e07f5754a7064c0485594187c57b6270f81e32c03214d411e37647624b656685dc43a06e3710e810f9a5b832a0614b1c6c1065b40065e818e26f512e067d8193e066f82941a19) (cond (Nat.blt j 17) 0x5dfc6e09061ac4c01aa8067e019f63e04237754b818197b065dc1833065fc1835069edfb86a053f3fb6dc241137fedb109043b590e011ac1b37bf1601650111b3060a1ff10e4c81ec0dc90a8186a4a400cba52043b2e960107e4bc061a92f8de17c9488006588e064f018bd1b077717a0dcb848041a27065d018247f87f64357ac061981d81a871610b30edcb58054c418e75a76e16b7478063d84067b019ea3f93fa36b2b006c36cb5c863a04037210c17fd068e97b57a53fc6902c82b81a43ad7ac025dc86ad6911d418f34e65b67f406081ea0bb018347f04e942c06a1653e40eba528047893f57ac01a91ddc1fc9ff9e98ba90bc1860420fedc879054bc1d4d9cb8419e67ed08e94bad39938c00819601a75ba72a6220668d6e13a818ef3ff4721606ee0a00b07b8004064e8db000c193c00b854504076a065e819b11a3064d43e9d062b9d99bf9ab8197f52800edb84053063a9916716673b6e509642080401d080410c3e16cc1982a45a85f6dcb1c2c17b032a7a606e066fc59c5940739765064c03d43ac18bb61aa548d5771761065e818e64725876f91033418254653b9435773063907bc8b949d5e44b0dba97218e8125a98076373759bdc3b72e201068ac18eb0f26a652070187c49cd002590981066c819e20edb93805cf11b510ea865805ec5eb5095f1419b8066da56a18a811e8 (cond (Nat.blt j 18) 0x53bd3d818f50019be0a0066dc28c894d2cde50bc5c86069dc18ea103736095d8588fb0007f0a22419b630891fac19b9171069d83141937063a4196146873f4ed1787bd1704f4002848066d488dfa8b066e01f81a6d52846773e170069d7fb61c641b9ed86a043b6e1201064cc18e5064f4db419720edb958043fae5601b96d84b0418e04fe4ed43336f171003064f4de800c1ae3005062840101a290030689801d04041007d819c5b9500edc860426b01c00721f435c061a51e818ab741839060d41943654ca011ac4bf6305aa3a95fa0edb5280432d4ca01b5d943a04006d7b61ef20cf4e6305c183806191fb0c901a210b64e04750629818150b95328052e525efa9c865a06a7b6d681653871b058e07b5d843a05ece4ad4c6811c00661e87af1dab418a5401831060f5f94bf419fa1f40af64cd419a546e061fc1930060ec19e44b22e6060d6a7b6da81cb9d86b047e1bfc32e4ca01061a8afee7614e816e50edb928047cc074197b0602ca0609c18374c18751019be5f31a7064a90e92b58ed2b91900372e5415306f036a0ec952805484075e987060a018347bc0a621be93f6a7b61a814f901b7a432b0609818327ba0a465d843a0657610e81a9ed65a052940554063ec196e7a01b9284c4197c065e0183406680183606a0d3f8413a77e1461b11b87e416516a0018e5513063e8196d 0x40083311a801091c7840106532bb6da81003073064c00089a819210030e4407cc011e840109225004506d8011333f005402fd1e8010385fa000c2f4032e1901003068064b40088fc6dc0067c02f070640662890cc23e2280b04ad16206ad8fa419273ec1673a17a70eda938048b018382307be00223c5ed00324bbc00884660037fa00463100306adc00dee400dff13fc0081a30002065ec06419eb067902c186819e72324f943c7ef247f0290ef418fb22d094cd8ad8944d84ec06170678c1a222317f864317e06a8d000ed985048a168c71fa3bb46b771065a44e44cc4d1ea43b8be04d81a76063cc0517067a02b42a9fd96067908bd3d90e5fb14bc60a1063e08a818b81bb0659018e6063912d49f69b6e0e812e33ad06688298c820152e065c65b7212817a50ed96380488804419e3488a82a029537f1066fd3c50d11951c068818f77afa5cb84a06572e12811a61b61b11018bfc6db84a056c13e831904201)))))

theorem ok : empty (outer blk 19 700 20 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_case3Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 19 700 20 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1144 : CC8.value h 1144 = h 4 7 8 := CC8.value_turn h 4 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1931 : CC8.value h 1931 = h 7 8 11 := CC8.value_turn h 7 8 11
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v18, v291, v564]
      cases h 0 1 2 <;> cases h 1 2 3 <;> cases h 2 3 4 <;> decide
    · revert hr
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021, v3294, v3567]
      cases h 11 12 13 <;> cases h 12 13 14 <;> cases h 13 14 15 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110]
      cases h 4 5 6 <;> cases h 9 10 11 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475]
      cases h 4 5 6 <;> cases h 9 10 11 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291, v3038]
      cases h 1 2 3 <;> cases h 11 13 14 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 2 3 4 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1931, v3021]
      cases h 7 8 11 <;> cases h 11 12 13 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1931]
      cases h 7 8 11 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1144]
      cases h 4 7 8 <;> decide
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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,false)],[(2475,false)],[(291,false),(3038,false)],[(291,false)],[(564,false)],[(1931,false),(3021,false)],[(1931,false)],[(1144,false)]]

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
  (cond (Nat.blt j 18) (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x4032e614101f07f00ba98704006100db9750407c036e5c4101d00cb9750406c1dc02ea5dc1003f803ee1d41003f003ae1d41003e803ae1cc1003e0036e1d41003d8036e1cc1003d0036e1c41003c8032e1d41003c0032e1cc1003b8032e1c4101c00c9870040683a802e61c810027800828005839802e61c0101b00ba9670406402ea594100d00c9860040340325d90100b00a97640400a800c87640400a600c87600400a400b87600400a2100261d90100280000007c100987620400af00b87550400ad00b8753040000005f0402ea51c10019c03ee11410019403ae11410018c036e114100184036e10c101f00db84104074032e114101b00cb84304064032e104101c00fb7450406803add14101800db74504058036dd0c101400db74104048032dd14101000cb74304038032dd04100c00b974704006b00d874304006900c874304006706200b87450401080032c02dd504100189d00b874304006000a87430401802dd90410032400c600234064000003c1008764404058021d9041014008754104018025950c10040096541040000004f0401d9504100600b87350401002e1ccc10000002bc100b87230405402d0c8c10000002fc10087413040240310c54100900b42150403401cc844100b005321304024800432150401c6004321304010010c814100000023c1000007f0400000bc1 0x1fb4321904026d26ceb4321904026b26adb43219040269268cb43219040267266169ba43219040265264168b9432190402632621ebb84321904026126022f874321904023f23e1f5764321904023d23c1ff654321904007ffe765090402270fbba87409040236fe43209040234dc43209040075173ba98109040171ba971090401b7fb841090401b5eb841090401b3db841090401b1cb841090400e9ba841090401f31eeb87410904013b0ed97680401390dc97680401370fa97680401350ea97680401330da97680401310ca97680401ae0fd87680401ac0ed87680401aa0fc87680401a80ec87680401a60dc87680401a40ea87680401a20da87680401a00ca876804017e1200f9876804017c0fe0e9876804017a0fc0d987680401780fa0c987680401760f80a987680401740f609876580401720f409876380400f209875380400ed098653804016c0ee09876280400ec09875280400e709865280400e809873280400e309863280400e409873180400bf09865080400e009873080401a309821080401a1097210804017f0f6210804017d0d6210804017b0c621080401790a6210804017709621080401750c521080401730a52108040171095210804016f06521080400af00dba930400ad00cba930400ab00cba910402c03aea14100900cba8504006500eb98504006300db985040061) (cond (Nat.blt j 3) 0x6e9d9524100aef2ea54a41009f372e50641006e4adeea61064100c8bfadd064100c83f6dd064100bfbb6dd064100bf3f2dd064100bebb2dd064100be372dd064100aa6ea5d064100cd7b61d064100ccfb21d064100cc7721d064100cbccabee1d064100cb4ca3ae1d064100cacc9b6e1d064100ca4c932e1d064100c9c7eeea1d0641009deea590641009d6ea55064100ba0bf2e1d5064100bcf2995064100bc6e995064100bbf2595064100bb6e595064100baee195064100ba45aedd95064100bbbee1cc64100bb3ae1cc64100bab6e1cc64100786ea1cc64100b9bae1c864100b936e1c864100b8b2e1c8641006e6ea1c8641008d6ea548641006f6e9d4864100aeae1d48641004cf5d948641004c71d948641004bedd94864100b8fb710864100b87b6d0864100aff72d0864100af49afae10864100aec9a76e10864100312b00764210402b72ab2a6b8742190402b527d0ff76542190402b9edb32190402b71f7ba932190402b5ed732190402b3fb732190402b1eb732190402afdb732190402ad276b8732190402abba632190402a9b8632190402a70edb7632190402a5dc532190402a3d7532190402a1c75321904027fb75321904027d0e1765321904027b27afe43219040279278fd43219040277276ed43219040275274fc43219040273272ec43219040271270dc4321904026f26e 0x40436fdcb749040434edcb7490403e5eba97490403e3dba97490403e1cba974904046dfed874904046bfec8749040469fdc8749040467edc8749040465460feb874904046343efdb874904046143cedb874904043f43afcb874904043d438ecb874904043b436dcb8749040439fea8749040437eda8749040435dca8749040433327fba8749040431325eba874904042f323dba874904042d321cba87490403e7edcb6490403efedc86490403e4fedb5490403e2fecb5490403e0fdcb5490403beedcb549040371eba954904036fdba954904036dcba95490403beedc85490403bc26b369ba985490403bcedc75490403bafeb75490403b8fdb75490403b6edb75490403b4fcb75490403b2ecb75490403b0dcb75490403aeed975490403ac337ba975490403aaed875490403a8ec875490403a6dc875490403a43b8fb875490403a23b6eb875490403a03b4db8754904037e3b2cb8754904037c2a9ba875490403a7fed65490403a5edb65490403a3eca65490403a1dba654904037fcba654904037ddc9654904037b2f9ba96549040379ec86549040377dc86549040375fb86549040373eb86549040371db8654904036fcb8654904036d26dba8654904036b1eded765490403691ebdc765490403671e9fb765490403651e7eb765490403631e5db765490403611e3cb7654904033f1e1267)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x100c86569d0a8100bfd969d0a8100bee56990a81013c19661ca8100be5965d0a8100bdd8e5d0a8100bd54e5d0a81014f2dd3706c1015ee1d3706c100faf2636c6c1015de1d36c6c1015c2e1f506c1015ff10b506c100f96a632c6c1014badd32c6c1015b61d32c6c1015f55f10cb2c6c101592e1f106c10149add3106c1015ddccb106c1012d6a5ed06c1010d6a1ed06c1014ea1d6d06c1012bea4ed06c1014da1ced06c1014d21cad06c100ed5d8ad06c10159e0cad06c101595ccad06c10158d4cad06c1014bd4aa1d2cc6c1014b54a21d2c86c1013fd952606c1014ed8ca606c1014e54ca606c1013e59525c6c1013dd952506c1011b14a61c681004a58a614681014bcca5d4681014b4ca610681013b59521c6c1014a54ca106c100dad949d06c101494dad8c9d06c10148d4c9d06c100db589d4c681013f90cb042c10139a1c6d02c100cfdd96c42c10139d38a1d2c42c1011fe10ac42c1013d10cac42c100cdd949d02c100cdd8c9d02c100cd58c9c42c100ab549d0c281008bd4dd0828100cb595cc828100cad95d042810138cca595c8428100c97f72a624100c8fb72a624100c84fffb6ea624100bfcff772ea624100befb726124100befb6a6124100be772a6124100bdcfd7eea6124100bd4fcfaea6124100bccfc76ea6124100bc4fbf2ea61241010ebfb6dd241010e3fb2dd241 0x1014dea636d2c101b8721f6d2c101afea1f6d2c101a929d76d2c101a8a5d76d2c101a821d76d2c101aaf1976d2c101aa69976d2c101a9e5976d2c101a961976d2c101a8d495d976d2c101a869975d2c1013ee6372d281019a2df72d28101a9e1f72d281019e59772d281013dea632d2c101a86a1f2d2c10199a9d72d2c1019925d72d2c10198a1d72d2c1019b69972d2c1019ae5972d2c1019a61972d2c10199d3a5d972d2c101996997212c101786ea790ec1019a2e1f90ec101385d9790ec101992e1f50ec1012f5d9750ec1010c65f690e81010be1f690e81010b65b690e81010ae57690e81010a597690e81010ad97610e81012bdd972cec1016a6ea710ec1012a6a6310ec1018bae1f10ec10129dd9710ec100fee5b290e8100fe61b290e8100fde57290e8100fd597290e8100fde9b210e8100fd65b210e8100fce97210e8100fc597210e8100fc6a71d0e8100fbe571d0e81011bd5b6a62d0ec1015aea5ed0ec1013aea1ed0ec10159ea5ad0ec10139ea1ad0ec10158ea56d0ec10138ea16d0ec1017a21d6d0ec101185d96d0ec100ee65aa10e8100ede56a10e8100ed596a10e81014b99661ce8100ec596610e8100ec5965d0e81010cdd9750ac1010bea6310ac100cbe971d0a8100cb6571d0a81010a549ea62d0ac101496a5ed0ac10148ea5ad0ac101486a56d0ac10108dd96d0ac1) (cond (Nat.blt j 7) 0x5daeea7b62c1019af6a7b22c10199f727ae2c101c976e7ae2c1019976a7ae2c10198f2a7ae2c101986a7b72281018f727b6e281018f6a7b6e281018df67b2e281018e6a7b2e281018d727b6a281018c767b2a281018cf2a7722c1018c5cbeea7722c1018bf2a76e2c1018b6a772e28101e83b7e1da8101c9eea79dac1011a767a9da8101deb6ba1da8101c86ea75dac10118f2769da8101dd32b61da8101dcb2761da8101dc2a761da8101bdeea71dac101db2a721da8101bceea75d6c1017bf663f92c101cf36dff92c101ceb2dff92c101de761ff92c101ddddcae1ff92c101cd3adff52c101ccb2dff52c101dc5db2e1ff52c101cbbadff12c101cb36dff12c101dadd9ae1ff12c101da7a1fed2c101d9f61fed2c101d9721fed2c101d8ea1fed2c101ca21d7ed2c101ccd97fb5281016a663fb128101cbd97fb1281016af263b52c1016aea63b52c101bd32dfb52c101ccf21fb52c101cc5cb2e1fb52c101bd721bb52c1015f7663b12c1015fea63b12c101ba36dfb12c101c9f61fb12c101c95c82e1fb12c101c8ea1fb12c1015c7663ad2c101bff61fad2c101bf721fad2c101bedbdae1fad2c101be6a1fad2c101afa9d7ad2c101af21d7ad2c101b9e197ad2c101596a63712c101bbdbaae1f712c101bb6a1f712c101aca1d7712c101af6997712c101aee197712c1014df2636d2c1 (cond (Nat.blt j 8) 0x1103f6dd6010fdb76805990472a313f0e6fa015c5384ef4efe1add4e81734017e4bf5d9d9d4ae58e4ddc258c82012cc9504281011a803f6e1016e56e34e50975328042594ca01070875d43b05481c983f2a5a01752b41b072bf6e281edb410905bb15f2a1f50ec106b72500700edb450591f101dc03fb6d2014d2554060a5fe59954bd5cd3951bcffceadbdc32a1d6010fa875804eac19da3d8dc03b5d14100ed845045a44eea3fb5281cbfed4a051071cafed8a043fae1a010f65328053e0ad0ac1bd83ea596010fca658056daa72dda81a6cb43a05cc03f2a560195a632a0400fedb88055892d1b98df03fb6de017730fedba8043fb6e6011803b61d410fed768041bc8843fae9a010a65328052e401fc6ec061a95f1ba14e92b1af8dd0dc8f993b97882d8035d4d411438c718a24a8cafcb31c94d399ac05384aa6bc3723703e477012e0e8cbfed7a057f57e53ac7e75d790ec10b26e86e40e00a963280418655bd0a9532806e5b50ec1dc8721906e575cec10cb96580432e54a012792b5065320805be8c9d04281529841a058f8052b3636bb0fcb868043f2dda01b86d43b043f97b806a3ec9fd8b04067fed9fb8b04067fdc9fb8b04067dec9fa8b04067bc9fed8a04067ba9fed8a040679a9fec8a040677a9fdc8a040673c9feb8a040673a9feb8a04066fc9fdb8a04066fca9ed8b04066d 0x10aa0b0014fddbda84e8df95bf4026194015ae5ac0b000ca9640431330bf54c07b07477d0fc652805fd18b15f8cf057b27ac7b66e60af0fb0b10fc0018316255776677b17ab3ad4617f30ca652807add48641c6db75a055a65b43b04db43a12b40583fb71a012672754ca6f170500c965304da83f194e014003f259011285fc56e4387a20032a596013320c49818265fa5b6434603258ca01013500258c88155abc0060d9bd16e08f818a8061e003ae9141cafeb7a044832bfae28100feba405b7680fea768069ffad2815f623e2260fa7538050ada0c6532805833a16e2805af0fedca8043fb726010fca7680403f2a5010fca938042981c329f6d2c166f56d3690fc9328043f2596017b1c9db43a045a3276dda816376b57711f123f1405a46ba4624ae06651ca83f69da010628c1b9aa4d061d4822d23575e6b372d767c8feb4a047b9a803fb61a0123b76d6337ab00953240440fca438041ec032a104132201ae43f6d0e016ac061b81932bf6de8172f0ca74380489b69fad2c10feda880404eb4351d28506a962d199de196d0ec12f629d8912f25a20fda85804fb4fadd95dfea1b50ec13300ca8658041bdb013998a10c003f6e90147b283f6e1601736562865b42b0578c3f6a1a0177a182614ca0144280ea85d43b054c06495e147200ca8528055852b41b05ce1307e011cc3f6e1a01)))) (cond (Nat.blt j 13) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x45dc25cc4201060c3b61cc64112b13613001a919d04bcfb04d42c59db1b61d68100196f7e26f43f6060e1dc0ec1791cd87103f801d504c16a56710ca9538050a0020700c6536041ddce1ff97c1789fb84bc04b142366d01ec04852c91a9ff17b9191fb18a5d468112c060dd6ff1b61ca8100318c82010973208071b61ce8172201d8d4ec1d837317f70c96538041842b1a903b8076d7f73a50f33af0ab0a90c96438041d05c19d001d8c8414a56fd7a5663326410a071761ce810c532080407ad00fedb4054b86814c803fb6d81063e403b6dcc16325a21f47386bc47e062fdca0ef9fd9fa9206080df92801968feb721905fcc1969141a83a4decefc1ac3901829584e580ee7f10b3862b41b051e8182e060a8f8317618a810ffd86e43b043dc05757330b537d7ef52b5e53a93e70e70ca9628041c44cc182c3b1b6e56811330e8853b41b042d654ad06c10b30ca9528043c4ddb61790ec1629531a071b614a817f9015b03fb72e0152706a06b0fedc880560e35201a677a0732818e86225721e47286ac062bdbe0eb9eeb6df90ec17ef46f064dff6dc86410a87e2064e0dc045b837c3ba0ba065127060831b6e1681127b85e43b042ede0a90a8011a5f84da560b53675f276e1a81b86e43b06196dcec17ba07c46469fe03a8ea800604f717d06134c6ff0d244d8c03258d0106866236c 0x1edcb419046bc2a5942011fe56e5ba4e895c872a040061c1fc8037261415752295b7065cc18fd6f16637e36ad52b061dc4bd4b42983e419ee429edc95490419d0b0656e0fdca68043f729601a6c875a046d50e5e6549559c18b772fa5c872a0402236eb63d061c549c196d7bd76756f060c43c82c8ffd0dd96610a811bf062e14a5d06811e0edc974905fe8325cca011bd0018707e60fedc580439c3ec3e82c56dc3fb2e2010af07f5b0236060a81f9733a0f80c1e9df13f81b9dd8489ff980790fc9638059a5bac79c1d81e9aede941f01ec05ae23435e900194c841061a403194d0100c652404cec1b818a1121081c898cccdadc18654fb0018246266640a11418640c9753805ba725f6d2c113e629741a05fd404f6532710b05fcdf9c4ed38407be630532740b04183d00bf96888a03a50882f41a819bf7a873c0c325942010bd52f3f90c56bb060ac02382342e216b060a819a13220fe0ff00fdf25b6cec1ca8db4b043b432594a01060986d13a1be0af81878c5d872a0407f45f613c7a27763e2060066a58d04d832a58e010705d21323ed4022891a201e81fc97d04c4fb018383e000c9651042f83254ca013f43e673c071659732a0418770c65208054a5cc681527410a051e04c405bb066ec18317790fb3e313376dc65d43b0480a3c6da85a040194c901061c04ac4b4010c40c1) (cond (Nat.blt j 12) 0x16fd310c41f0a207f42061a41fd2e45dc6e8e1740658d6bc02419f8181e8e47a4ec063b03f71960106584ea56b773aa1a8106489ca005f100ca962052a91c01864dcaeb4b0400c18321002594d0101dd1db818e41805a75a91ee063cc2d9afc18e3140068ddbc81862078edcb4290528c64e74e95a5064c419371ec5615a3cadb76a0459c5a87c16982cc18f006381af372bae2c1001a330a3219d01dd822a0632c182a142a594e013fd07300b7413055896825b2d4e81233001826063b17f18d8bbaa72e1a811ff6297791e306300dcb4304fe8006b0fdcb78046f5c8005f706b1fb535019681e41b419461e461d894f03f72e201edcb319050c0187b71d0641067fd1acb948a802a59501019bc6bc1d01a091fb1326bf3ef0fda96804182e408802dc2d94ca0106495acc65c985afc187726d67f0feda68046ec036e9801a6db75a051d1ad818e00fdcba8046f1f001843f725a013e70609c196100dcb86058d17d80372e041edcb40904197e96c875a065b2e1681853b40b05046b6630c75308040475965c43b04be1fd000fdca980403f729011ab2018f153d062cc2a594a01096520804ab4014c80815e80fdc86804ee619710ec17f6060a91880372d14117c2401a434516147411fd1fc0ee371fad2c10fdc768040283f72560143c95cb43a050d45d83f6a560100fdcb406a76dda81 0x437214a01dafec8a0721790ec1019dd2f57e436a4ca0101bec481e8ca38c065ad8842bdd8459019b32ba3e9062c5ac419e123b5ff065dc1a79069b4ce5ad52fee1b10ec14c3fb2e6010fecba804197200db86006a76e16816702b62222afed8410906e5710ec12b50db95280406c9fc372dda0132b067d5a840068d5cb9be09ec00610835f5064fc1a3472d6f727a01ee9e989e406ed22d0f27d20b20e90ea2c2f829c2cc19eb5f11c28091b00af27f2703a90628c300edc85059f1c803a804039c2d4c95cf49e0bada85bcc2829b2dd681a6db85a059aee1710ec107600c0ac0699418a576f33b26d4e96776691bb3212bb07f2740fa932804ed1298187c002b09a42f179cad4ae58a4197b675ed87219042f00064ac18ad066c41a6300d97470403b725410bb62f2e300ed945059c1ea9bf19c8187206790cd02f81930066c02a590e015e5269edc9649049c19d13d03e47903d1780ae18881972177a5cb72a04006799af01a3a061e8036e904100edca505889700eda45041977063a4186b1403b72d4163a66e6e07fa1ee153f0cc96f8193e061987e05c45c032ba66a173174c9db85a05c9c3e02dd2f404d7f819740fdcb98058dc32dd4e015ba06e0a5365b2dd68195cb72a0419e2222065a2996dcec143d5b3dcae76b045dc00b40a80690a0659ec032e58014419bc5f61c032a5481)) (cond (Nat.blt j 15) (cond (Nat.blt j 14) 0x403b729c1eda954904dfdba4cc9cacce930a756e5790ec1dcfeb9a040776066f81af417b7fe0a5062e1df82a429c19e667c2b667a067c8193406ba02a01b247261700666f800dcb770771ff92c1064888b01b626832dcc6010cb732806172dce810fec868041b6c07100edc8007b21c8641edb721905232596cb73a0550fec968055fd6f4bf4ca81a230a2a6dc85a04ca83fb29a010fe0752be2ac12a77216816b832132995cb73a0430019300a806cb419741837254a010da95280727ae1681eca954905ce9bd05400066ac58cc898dfb2a5d24100a9843057d4372a5a01edca84904197d0019a4660066e21b2dce8134037219011347aa2e053ca9dc86a04372596012a822c75972dce8126e4bf0dc6528058e019ec57e0a50dca958043fb25601dcfebaa0727ae1a816e4004d9ee4180ffc18e76e7067dc1aaf061cd9ec19018819a1637063bd8d419ad53524a8436e596014f614e8996ea36e2499c19a80dc86580436a19601630067915d84849a903a8c86e43b0418bb00b9036a59601b96c43b04da126e401ca44b9ec583f7062fc1aa70639c7b1de4353d2604ed0dcb86804072712c7af58fd418bd67106a9418e5698065dd8b499d4bd8ac19a352b069e41a251702e6066fcd0ba00da96404988036a180137f062cc4231d87e43b04197e2e4409e4826734372e16016bd0036a14a01 0x46d93cd1fd3af73fa1a81202ef723ad2c15e5001a66325066a8a4e6066b95c019a8fb8653904186bed8fb4b056a0a42cedfa86a07b7f21a814a047e47c068a03721d60143d00da84307b73ee2c10edca98057e10c8ab40068f419a352b52d0669559c197f0618c19f900ed86404bc01b705344740ed652807b5fed2c1000003f055ec3b721a01edafb4b053d560eda868050c868d3d819fe1f85f02a5caed76a0403729941513f3b3f61a810ec65280400a45f73ee1a81066a90e0006baf27b6de813e206ad36e194e410a447b0659d59453fdc9ed86a04d85cf803780cb86580619750ec1001f9dd8fc819f0065fb72bfa2c100fe8750400bf1b206cac1aab060d4380196b6b1068a56c42f819fd6b30bc063bd806b941ab106abc03721c8100cb8660438003f72141428064e098829d806e9839cd06ae9fe8ff96b0be83fb2a6010d96328054d01c89c8f3eada9e76b0456a9068f57bc036a54810720fed958041cdcdc49f67ae1a812be2bb0019fb0cb6528041b49a4ae6d9790ec1caeb86a0773fada8173101df8196806a88d73406990193c067b9a90af9699a881af00e033606d9535025b25f033033d068d85f0cf84582a8bcc19ac79b75691dd81846fc1b05e5cc191202e12e0001981b8dfee5b90ec172e180065942f41b62069fca067ada859f45896bccb4ce85e4ced30a7) (cond (Nat.blt j 16) 0x1071998a60c6815fe2b50673b5fdb410907fb6d024172a831b40b0549cc42810299710ec13340edca68041b7942100a96520402594c4167d66d7bf7b92f80edba68041a76fedb4190598dc84aa4006806e801bbe0790d880288006706dfc1abd67722a06dcc432a32d1b3067fc1fc19b953bedfb76a059761ce8107f001a28401919d089c7a01ec1ae20074302041ab900cb864042f43b2e1a0106de41ab5cadb86a052a06f5fc1f9819b61c49828c40acb65d43b047ecfdb6a042c80fed43090419e84fe4be0b9ecfb86a042bc07b44f80ae067a32bb61a810a5017e83b72e2010edcba8057d92919987e40541b6d07116112a06edffb71d24134806e65dc73a04465dc43a057cbfb71064106a9dafc00679019e0534edbfc4b043b6e1a01001bbb18036d904130485f801b6406a80186c2bb5bf12c100d86530419ba06325ec0606c90036dd901001bb6201b6013406ea019e40fd7bc00db64505976d0e810db652805fedfb86a07b7f2da814abb65c43b0419b2001a75334066f419bb066e4423863356152f4f35690edc968043fb65a016c0069c8cc419ba57c066d95e878564f246846a343fb6a6012f90c1a37da8eb4b058a8610846c4f20019b3066dc1a6f061d53d55b45b8372a1a010e11705e4001ba7069b419b14f900eb6450419b4576066b8aec36994a01dcaeb6b050e36bb21a81 (cond (Nat.blt j 17) 0x41b35303062211dca981e5bd41b8a85b9436e58a0110000fedc404b84006c945f5aec1afb0729dadc1b7317f060a45f89d58bff72d0641189dd0b5dd81a68664089c49bd3801ae81776b82fe001801841b6706e06a06d002f01bf406ed82d02e056c1a6406fa019285286ba3a22f30e042337f0e6526524daeb86a04edc19a15a966127b069b41aa967b0ba00fec45046bc8f84bb72ff92c10fd7c00b806fc1706db02915061c01b7c07747707200cb760043b71da0128183c06f06ec01a6c580372dc410699420673785d8653f41b3f0ec750dc006bf91061b01b8806d069a9ac01aee75ae81b266ac060e81c7c06de1ff02802d02bea36d0e810ed00d652404359482010ae06cdc19b1062fb8310905d62a831a05b0cba6280593742713712324f60e500a0619419c1abd63d0c1a670698c3943ac9c03b6a5a016be5bc0080618c1942ad1a81b6f077281b3f24c00fcb430597ed0e810fb4308041e403f6d0c1343d94820100f65240573e60e806ca4da0762f341a48a400700a407d06d075001aed31aa41af506f0a30065327041b3606d98189185c00fcb47061f6d0e81068c123630ea652804029949010a65208041b277b5148842d1e627068a418438003b2994165cb43a043bfb2ff52c1001ae30718401d94c4167e06ba99c01e08ec03aa59016a9965b43b054c819240cb9628041a23 0x1071a01b3c27e08b8c6fdcc99c000687c4941b3906aec1c7f06adc3fc1c3722a062c524a112312712472d0019de0fe070d81b720c1aba06ad99f01c761abdceb76a057cc7901b336ef12b001948a890fc070d1c227062b8d0f806a903dc1b0b842070a0f3e21201260625ea06ab83ed7062c87c4a80a845c028858000708c80f60fd6528041e52b8af65b6d0e8172972b0a400fd964041ce2079061b95b002e5cdc1547f01aa1cb9e43b04372e5a01001b3e0f4741c2c507fc18a6143c063fc06ed81cc1f41aae6fa06d9885e006a983cc41643c18aa1e9092a0adc2a9c91c981fcac9bd935800f3701c2b4c7f818a5103bc714fed6fc1aa50f20ce062a47a08841aad07206ffdbc49dcee50e859ced81e04dc1e719790ec1681ae0003c5a070a511fc0628c036e19010ec10036e18813f75bb06a843b81aa9581a791e86ff2b206feea76e1a813b40f20f8506061f05001b3707606a9dbcc1b3f58d0ed06c06f9c1bb51834a12b00a36fd6ff07896d875a05bb8b0ee5b2069f8aadab0e1e1003ac1c2306f9438c39d406fdd4dcec43bc3d51061e56e403fb2d41069f36bb2da810e8003a01c2006f883803901af606a881c36441a701f6d8fec4a041a790e60fecb6804187c1bb00dcb7304306cedbd4aa0aa41bf15312692aa3ab0e91390efdaeb76a044a01a381aa001b2d06ef41bab06c6e9))))) (cond (Nat.blt j 27) (cond (Nat.blt j 22) (cond (Nat.blt j 20) (cond (Nat.blt j 19) 0x52acdc81b7d1459c990c18196b7d308806095ffd826f501935540067a81bae44372d0e01a9cb43a05ae9ae0c85106dd932c03305ab4a56790075a0065998f0407526c241b74065c1ad803b2a1411b1ecb4109052f9fe00064ed20787f7001ceb6419a60096524041be5152941bad066bd3811f41a35066b419b10792b007194ae81b39068952841b734a006adc1ab306ad4ca9613ddaecb8a0419f02644ba32a2f96b66b20dc86380458773fae2810730679800739819a14a10752ac071841c6d2600639c1a04e4326308ad81b35067fc19fb22a07b07845abc1a2b491f41aaf47c0019bc073b41c600668128020ce801834060d91ec1ba047c065c0196c2292b84b207a1a81d0065e050019bb0dca76804d06df81a24065b8196a0f22274b007806480e2c18324790da6328051e440dca62805aaa9b2d4e8125fc4062a741a0698ad06c1dcb410907fad0424167e43a0da7538040072e4aa41b28fecb419051bda851b8406a840060a01aac06c9819f0067b03981b018a00da6538048e019fb0dca638051b01a7e46b001933067841b6f060940122070e81ac1888b418b451342a0fe143081c2e5583e81265ee12c06ad01a048418b0699001b6b0aa09c9c1b73381c7b06a121070e41848b018b306f8c2812d4b9090b77317330ac1237230605e706accb81b8418c7d8006906006af01ab8126 0x5a06f883b618a016b986dc53a07fb710241532c40b040067a41c6b067ac1be90679c1cee178066dd4bc790932a067841925066bc1be1681848840067a01c6a067a81be80679821770a272406f817f078d7d1b984e93f418192200019e71e706bfcb410904032d04c147b710424106ee1ac00074e0706fcc19e306fec1a210a6067cd3cc1847981cb332806e9d3bd3b81b2506c8491021712b327c068f4183306c8cf17755acc0074dd1067901be2067807881a605281bd00dca87041a6706ee4c891068dd2647e40067881be0066f832994e010eca63805b80f13a001be90a0067b53b5b0096532041cac06fd018a206c981b2206c901ba0069a81a68193a139c1afa0eda63805446208406bec9d0c8c5806ec6d80069a0fac36a54e014ff5b7068dc006f9002dd954106994586db75a04bdc8edfcb8a041a2f0dcb7580491b41af001d28069841c350698c1bb3068fc02dd0541073c81c70fedb719041a272c18fbcaedb8a043b618e0186dc75a0403b71d4113c068aea72dd68186cb75a0478c3b218e01ecfdb8a040068e01ba4068d0bfdac819fefed741907abf6e281a6ed75a043fa98e0100206ecc1869068cc1a2b06e8430019a4065f01ba0edafb8b040066c0c06fc018d2c1d881c7006ee019be0a42bb16b4019bc066e819b8069813ad2a0b0619018664ab43406ec036dd4e01) (cond (Nat.blt j 21) 0x69b21ca81a6c852a0460b200fdb45041ba60f21750ec1068b54d41c65426008d4c067a0197486cb53a04ca818b9566562071a5ff40067c81c2e0ea852805091fe54c40077c019ac0ea1370ee43a00ecb84050e81c27087070ac1a317ef070fc1c69063d56bd6b800689b721cc641070f41c67063cd6b56b00076843bcdc084b007784dc41abc06ae81ab806ad81c281ba5f419da9dc84ccdd46a17e83faa5a0100feca407abf72281fec8419041aae070800075f01b3506abd6bc1ab51b5076f01a7906acc1beb36c0ea36b16d16f579145d485335f52868cdc1cadd9c3b658e011eb062d0a0619018f8200076881da006ccc3a01c3d4350085413041ae406b881ae006ae818e2062e018b006af01ab206ac01a762bd1bb1e9070d01a7406ee85b15d802994d010618432e58e0100871030401508081fedb10904fc418f10a63208058e610a81001d79070d01cec07d090b01abc06ad81aaa06aa0ad4d9128c7f06847dc0070cc1a390be068ad4ac1f01e47f829c1c6b7bd073adf070ac19fd067e41bfb6418bf070dd49949cc00ca86005c0ca632804032a59411521701f9067c01bf0085a94b41c01a48c000698c3b69da016f06f80ca75380444b90ad001c8187a0ad0eca628043b698a01063a6db53a0419a1001d63067c01cf5241870207c0aa41d0b810e4032d5041066e7fb715241 0x106094db81cbb36f6216220718400729819f806fe02d88d01824063b9d4b106c1072e41935a9dc75a05ccb102c15f695dc73a043b654a0100ed98507b7f2e6810678ee571cec1074d8d981d24003d46c19d41b25069dc193d0729c01392645e833167406c901a76064f01ca6004e01e8ee41ced06a064e57b452631bb1bc5e73301e30738c193b072941a75069cc1a6f06db488d98d7f41a25070ece11de5dc520a9752805192a5f6d2c1001a22069b17e81d751ee1e5063e018ea30006fec1a31076066373077e04d01ca9073a47074b41d2b069bc1aab066ec1ca7072858bf6dd48641064d8d9d5c17bc1e340c19ec4c7d2e1750ec16f11f8001a6c071f8193473606f987f03b72e6011fc7f10669c1a79068a41ca75be5e65ed066fcce81c2b073c43ae54a015ed001ca30c7e403b72d0106a988840068a5e9c1b9e064b57841ce106794ec8c2c19f9066947946f16840372d4c116856b06ee8cfd5ec1c7e069881832063817c02063b95a15dd2dc1a3a064c01c34072d98c92500070b65f6d4e8196db53a043ec3b658a0100a6324041981cb1479063ec1a35851b40b042a5cca01327510a040067fc19bba6cb85a05df0e9c1b62073901a66064881c7a1210633a27fa072d83b6e0e0162b0edb968041c28483aa58a01068b5fe4183f481ca13018b953e962b41b0418bc072a0260c8201)) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x11aa4f666ca7cb43a0429cc4201074901bb2007901a3b075b41f83070e403f6114123366e47a140c95d43b06e5750ec10ec952807b3f6e681001c6c071b8f901e691a54262e2066981cfa074e81df07b6310adf9818242e31daf88e970608002d50c01070ec89c8a18cc2fc1deb22f074bc19a70e46696af073c54cac42c1072981f41bb80e27bc4b0629841a072136c6c106ba97c84b040072b14b41a91f80078c01e7b071941c3f17e420071fc1b6b06d9c1b634e5072ec1cb90653108044e8e2ba06ce0d3bc1f30af079848c9ad81caa0ca9438043b2a5a0106ce04a48d2a576d2c14e8063bc0254c4c1635142e2a4f6c6c1a94db1b046329410a0400668819a6329740a06a76d0e810ca9328040171075f81abe0b33ea070b03b01dec06dc01b685f45352a93ef001b3506cf41cab12d17007395aacd987981b6d06af43acfa400b160ab0206cf01b3a06cd01caa6aa12c1e5017081aab0c1ce1001a6a0af58aa945aa061c85b58a5512e073881d22074b01b5aa0d8c78c1ae00c4a81ca836a061a96b41ce40e562a001c3316c0ae2a94d8a0eac1e30073841d21068841ae50c1c771e2edfcbaa041a64067c0c951a802a712b077bc8e0876f76da95dc4b041d2c5ff181c6c108ee5f6d0e8195db43a04a466625481c6406462400182795dc43a041cbc2188988c1c620019f962925bb41bf5 0x1078e1ad81cf4191c899c186e1ad1ac1ae330edafb7b041d636ac0d653280436a10e01061f41c21060f4cacbc32769d6817fc52b062882c13b1aad3e41cec4ee6aa001ca3078cc1ca7072a47b01b391b5639075e469c19ef074e418650609c1d2373d32332473513316b001b87ac206ce04b5ce18e01ca60609819ee074e00072c5c94c9c1b41d7f42907ab81981e39072941f0032a580127e2eb601bcd063b01ae0102069e8554df000728c7a01d7d6f11760edb85805bc8de81d240fa4c1b26063901aa2074d01d3e067a9a8c3cda9189c9d80072849fc7001ae20681e5075e81dbe06c801a6c074c819e86226a1523c95ed4b0727b61681071c8186e0b2074e832e14a0167f852d41b04b001ced06bbc1aad068e6a76dd68162f074c818e6065d18ac19b6066881baa76d4e81001e6a071e01cea062e01aec1bd075c94ad5ac025d4c814bb066bd3f419bf068fd9e0736f10e065b4197567a074cdddd9e4197d18193b6e5068d49b2a76dce81067901a8ca5c4281009c8036d04c16e106ef41d2f675072cffb504241675772001c71ecfdbaa041a66089909b99c858c1d2c073c818b2001e61073ec19a7181967672073c4dcffb2a1241001b3b078fc1eaf064546c81d270759dbaf72a55241068801daa06bb01a6206ca01a38073f89c9aa819b40eca76804d959b1998566e00b8413041caa) (cond (Nat.blt j 25) 0x1075e45b81a2f0f4669143462073841cbf060dc03b211414bd728001cf10c1e7b0739c5b11a41eee22a06fd41b67075dc1a2d6e6409ac1e2706ec50d81abd06b8c3c92ac1dbf43f96db85a052eccb1cb077f8001cef079e41ce516a46707bb08a01bf306d941d75068adb90e269078941baf43406aec1dbd074cccb4036a588106488ca85d95ec4b05fb4b064a4f81495b9365fb12c107488365cca016e1001b20077981bee06d801d70068999801aba072d818e4439075e836e14a016bf073fc33a7069bf6bb2e6816b76bf42b42c001cfd072cc1beb06cf41d6d0688c1e71072f41ab7077fd0850981aa9fec41090419aa852c41b0419f1d9ec85a04edc3654ca01063fc0073881ba41fb075c01b76076c04079b01dfa06f981b3806ad01cb8075b81d6813d0ad0b0067f90e838c0329d80113e2663386b607af803721c414b106a803a5bd00072fc1ea5074fc7e01dad07b381daf204e82a90dc9b9007af06d06cc03b6e901075a9acc1a7010cd0be452b0069667c9db75a054d018f93b0067a5ad019a93b5074c7fb6a1241001af110a13626a1af631063e47d066b0076cc2a81dc1d69076a4fa8fbc186306d9c6c41d2f3f1063c58d01d6b16c6b1001cb61ae073f818ee0608b2576d2c1530063d4eb13c5ac13f93cdabc1ce9073c46bc5001cb41c1d07c41da6072b81cac072a01e68 (cond (Nat.blt j 26) 0x1001f670707de94f249a8a7266b72ab4b006bf41e2d06ba45077fc707acc1e3d06e8c1af90748c1dbd2a262f3bb4790ac4b54fe7203fd4fc06adc45390dca01d635b17270ee0778401d4c4c1071b004734213ef72f3ee7e5074dc007bd01b4aa003b72cc127e4754ac06be41e29077ed4e4abc2e01cf1724c95e43b051c0ff8facfb00241a8a95977f06b8c1df976376700dca97053d418a2141cfe062f91dc196a536076d9acc007bd0a8d3901c294bc535765062f53d04002076b81a64073a01c284714f57644f3001ef22a14a606ccc1ea0070cc1b7f06de51b888c1d7d73f7634bf075953c803729881062e94c93e53841a22067d01a6023297cb53a05bcc5f84e53841de900dc962046360068c96c01b6a139684ec0076941889f517774a223c00a7651057fcafdba85d81de6141da8070b81b744691fe73a4bc5fc075802062e018b210634c074f0007bb01b73739079e81b2d52d4f44bc067f419ef068ec29d442016ee1354bc068b837258a01001ca207ba41da0073f0af05d48dc5c9b99d27831dc81ab6068e81cbe07ca52e478c1bfe4674b11be07906f994a9cd9081ae81d3c4b8062d037258e01182a5d0e01974cb1b07b72c424100b7103041a61561173172016894fc5c40075f430708d6859e45c00068c94f02a5d4e01a97cb4b04006ca52079fc1e7d06fdc1b6906b941ce9 0x549c9e018fd076cc1bb707d2a8078f57d41aa906aac1df52670ed2a1072f48b441ea96a753a065a9d4a81074fdbb81e336b76ef26a27b2a3278064840075b13911941f69a95cb4b04007cd41f30541dae06ec81e02a4b901df806ff81d601e553347b07d47c3a66ac7b02482a2079f87076fb6bf2e281297074b45076fd4903d01a6552106a941a7f462077bc9841a3706ea41a794a4a9cb73a06a72d4e81a9c853a041a6006db81b7a077d91f81db6280081db90730a4401d3b1e00783a17ab52e2bf571279141db547d070fc1bb106a841deb001c6a06ef01aa0077a8006de41c4288e074e46f81d8dfdea403b2d0c152b076981baa27b078c1ae1cddb9c19a0066881dee200372e1014750c1d693f6bfae281076d11d81c66065d9ae41df023f736001daf074d4197d108f89cc2077bdcd41c65070e41db3477001974c87e43b041db147501b95ad47fd1c41af0001b71074c46075fc1ba36e0065ec1de76b1065e49d1cc01e86d81b8ddc196f2b5078a41af356752e6e4068944d9eb85a041e0197642d069996d01a7c0073103042e43d91d03e81a29001b6e0c1dcac81e2600b985005ac17f5abd0a93bc8890c0006db01901d4ac01e247aa50f6ac1821d4ca016ba07ab81ba706df5db5dc41d75075cd481cedd8c18e5dcbeb4b0558003fad1416ac5f8073dc1a715fb077de9b614a81)))) (cond (Nat.blt j 32) (cond (Nat.blt j 29) (cond (Nat.blt j 28) 0x41db0414a01cae072c81cb4077a8025948c14bb0ea9658055d418227f20a95208054990428106be01af21c408000fedc6053c807a72210ed9658065936c6c101e9bf72c42414a4964cb1b0400c1e2d0076521040076841e6f078bc380bec2bc1b0407c8c1ead072841bf306da41c2f0c1d73078b4bc92c07f19fd3a41b394f907df825b947406ebc9b12951e800ae0c03b2e08106d9cbc01eab079b41bf1078ad9f42f8be41e2d070b52b81b372b8071fc1e2506aedd9d3b11b539c1f21075c47e81a81de306ce51d928d1e00075e81a42f4be0adc1e2c070c81e6c7b6546077c83a8192a6cefdc901f79070902c4ee85076d8352ed95eb4b0418a90bb774065fd1bc006ec81d78103a0ad41df00c1db4078a81c304c19283bd079c82ecbd9ed19722064c95b128019c1c220af3b86f20eca868041bf30789c1ca107cd41dbf079a41d6d2ac066e5c911c41911b818819b70b9001fb05ddbc1bf2078801ca05fa770137078a81ac1cba001faf402e0190edc1dbd2f32b20799c1b6f077bd4c486ff76e0e406ffc19214723829836a5460146b5b0076c97e04d40254c441081f81abd06b844f49c92c80075c036a50e01a94cb1b06a4f2c6c11374ae002c4bb1d3b006da01de852a241db60c1f7d071a3b6a10641067fc8bc6272066d40070c81f630af6ceb803b6a1412a707a8c62e906d941de5 0x1075ac186b0e607c07a9c394b95c9258f6c6c1060e80a5cb43a041a7406ed088cb880481bbfa5c873a041dfa0077c1d670b63e1061fd9cc8155cc18216746215660628c186d078a4e074fc3401bbda5d873a041df8001bab06ecc1baf060ce5b2d0e8101b0a1b81d2b701ee955406abc1d3906eac2c01ea706edc4f02994c201019075941f3f062d4e9d5b5f01807580ee81878079f97cd4e42d82c41bc1d3e079e8286b06416706c805981afc952cb1b041eaf4437254e0100dc95207f721064136156853b0b706d893b81d26061e01a64d9eb76a043fb69601060a297658e816f00a532080400b706a9c00b6a65cb2b0400b465c842a0400b206ac800b106ad400b0667002bc1ab9002b99660ca81002b1a9000ab652cb1b0400a906d8400a6075d800a7ba652190400a5c9652190400a3b9652190400a1b86521904007f075bc007e075c0007d075c40072f89f40072f5cc80072f06900072ecc880077c037290e01001df60da6438040077d032990e01001df256a001d710d96428040075c425d08201001e691ea001e6a00ec985040079a17e800798c03ae61c1001e6700da98504007994032a6141001e6100c98570400798402a615c1001bf56b8001db600da432040076e8035d0c81001f2e0098626040074f002950901001d3a0095424040518cc007df89e0007df55b4007f9d8c40) (cond (Nat.blt j 30) 0x437194e010bb3ba079ca9932c6c17666400a6076c82c890d65245f4075f81b6c37000cb103041ef7381b3f007601ff20a60a4076c81f20076a8e89007c881ee60fc0a2dc2b82c0d88bdca8419041da706bbc1ef9096310804419ad5984c88f0b7362a64db1b0698f6c6c106bb81e6a32649cfc0076b41efd076a41c39075ccdb8dd54d40481f81dac07be01efa07bf01da80f50a80aa06fb090edb76804db003b6e1014b1063a02838075c01b340a4079e0dd41f2c283faa5601079941abf341bf107cd432cce72a75dac1075f94c01ef0370013dffb704241068901be033286dc43a052a4006f90a07f901e01d81da407bc81d7c3740eda65804187b076843b02841d6b46f6a80eda958041de62781444f25ab5e207c0a0d81d6c07c901e7233e078f89bc3b619601161b6d0e8106fa01f2c005071075f41f51f53a81d6d060d4006ef8407ef81c81c01d7e07bb81f18bdba0cc01abe078e8254c820106f841be5a6db43a04bd0006d075dc1f710a2801d3d06e07bec1b75075cd53c18734eb07ac4506707307106606b841d6b974db1b04abd2bc1eba2ecfedb219041873063941bbb00dcb2305a901be67510139c1d6f061bc1eab0e1075cc380287c7780e467e62b0ea0638c18b5062c41e330edca58051881d6c62f20600a653104298c4201081bb406ee01bbc3b0060f00075bc38018b1 (cond (Nat.blt j 31) 0x10123d1141b2f07b8c1aa707afc1ea56a00a3e01db506ce41df307d841deb077b419293e317dda5eb4b057e01b3006cc8036a540157a7f55ed6f457d626065d767b1da8106be01de451888024d67c0f20779c1de90a3d0307ce56539060b81af306cbc037294815ea0af06498600c1c28f2076bc1b330779c18ff5e6077b41f3d077ac4d828ab077841ba76ad3e514253d5a96f31ee5250ae6f206285bd028c18ed070f41dbf079e4288028193a62c06b0a2801b2207af00283a9ac01a54ec2d5f969f72d28107ae802070a3b81dab06cbc1de907cdc1de30779c18ff3e61735ef076d41b29061fc3b2a5601007240294c90100512800512900510182000412900407e9400c1fa60020a3b400b00bb0bc0a38c49c1dbe076f01f2e07cb01901ffe0b22d0c98859adb8c74f63bb168076a97f818746e45ba06bf861bf06ff8407ca0287c076c8ed959bfb1d0641daec76a04fb01e78060070801c24061ccf8000ad0610a0841dab0e70b9076e41dbb07ca485fe6e04f33b80769d7ed0bc31bc06ff448c6f428e0165668061c56dc1afb07fec2bc412b076d4eebb7210641075f82841aba3f242b14ef81e7607091e002ac1db907c9c28be19f0b75fc6be4f116342d666076dced81da5061bd6d41af907bb448c1af7281ff90ad0dca658044a01db206dc82a298f2c6c107c84ed81d7b3ef428 0x15bc06100f401b818e50a38c1ce107bfc1b6106d8d6e0307df58c81d29061d98e01cf9073dd9a0be01ceb5bbd9ea86a04a068c9ca41ef400e06c0638c28e107bf41b3f060c59896d828eb141a2f00ecb450403b1d1411e6428073cc1f3b096dc3adc0678c1b2107bbc03fa2f3067998f81eee00a0a2f41ef906cec0258c90107fa16c41972265073b81eee06be0263a0c1cb65b44252f1073c000661c28bb07bdc1ce3660073c5afc6e4186e066cd8a41ee562b00607bb18e367b21a8123a072ce18b106c10659036e18a0163a001844d8f06ad81af807bc81eea07ba01ee606cf81a3a068f1c9c1f6e0688019bc06580fb41e80081fad002070d00782924077f41de106d9484734fd0a9077b4256a1418b547e0e806acc1e7301d077f074fc0a48c1de006d911c82a01dfe07db01df63ee181f4197e06eb81f6e077e8eb8196a077d170ca9508041f653be0096502041c0db9c841c3a01a6c3077e444f90a4801dbd06d851bc2941dfb07d9d598298197f06da41df1fdc741904193436207201a5d6077dc24f7077e41f690a3f81b7106ce41e6d0691a9564017641df207fb028fd076e81b3e0eb9658042835077d4906ccc1ee714d0d59c1965a6dcb4a041d41b760143d50c706cc41ee506aa5a8828fa076dc1b3b077cd4b42d81963201af906d8dc6b507cfea771da8106eb9bec7d41c32))) (cond (Nat.blt j 34) (cond (Nat.blt j 33) 0x41f631260678d5a6972e0e81a5cb82a041ee747d06f941c650a09c58079830699c1a65634a5cb73a054b41c6607cc81ffc180074bc7841f332ee16e0b506c107fe819ae071901cfc1c00700ae06f17d074b46fc1ab5064dc6ac3bc3b2196011bb1e1069881f302ebc87d43b04ba41c21862d41b041ff60a0a81c60ba6c42b065b6dce81732073d81d36066a17a000a80690a2ac1ded19cf01f2b07ca46d818fd068fc1a61065ac3ae1960152367f066a800a10680a60690a70676631803721d4106ab01d24077e01f34773067a01ba206de01b7a0f772e063f1f074c828266fe062b41ff61c1cb84707ffa5c862a0721b50ec107c981f24068d819f80669babf2e2810bb00188190284292063e17c385cc19ac3419e263a0610a3f81df41819e407caaa1b10ec173c07fc43aa19601072c870d5854fc197a0b83a8dc7fb4b041cef07ca418f506dec07c1fc1f019be0a3e80371d1c107c945585f81ff107ff52c418fa5e973b3ea0748e576e0a810fa07ca2e0b106c173d066a5bdc06c1e5c681f2273507fa81caca96c43b05207fe419b916700edc94041a60073c8f941f24063d5586cb43a041cfd55bcd9b819a5018075076d828f46321700dca858042d178036a5420173700edca405807294506dbc1f2307bfc1efd06b9ea5b2d2c106ae01a3c067d04f01fa0664edafc8b07b1fed2c1 0x106fe8af41f6207e986941be4003d021f106fec1bf906ce41ab10a6c41fa507dec1be1063f01ba91a25a90729d2b800b50f406f067b8197c6ba065a1eec1d281c1f7c07de81f7806bb01ab6069c019f2067a8406888293807bd01fa4096e819b417506ad0d003b6976d0e814ee173225066a80071b41f790a6e5eb4ac9072d028100b41010400e80a39056a7069067e0443ba5dc43a065b710e811ff2819fa5fc7a816d163067881f7806ae000eb066066bc28e100dc97505a8c19f4872c41b0440a0cc1b7d067dd7e419a90c19bf066c45aa9761ca8106ac1ad49c01f6600292306d841f7307d944f948c00e0071a25b71ce81a5dc73a047dc2067c81d365f466916507cb019ba0a2a801b1075b41d6b081d3d37b0a2c5aa8287f6a400193f163075a0ad428786a96a30028838038419690a4fcaf00371d14107da01b721c6c419ea1419ba77e5a107bc10b41f6c1f0064f41bec63d07598283407cf82876dc7e43b040321ccc10a0a01be26a467767f1356a542a071c998c1d30067b01d680642b1a5db82a044f800bb07ee07a6a5f10ec106efc5a81f27001ec2e82e42d01f62065881ae0074e01d3a07da07a9dc1e99e9c4ac1d3473d5611a8066a03ae996014552c18e00819e71854a31e6071ac59800b70b2075901b6c76037c06ef2e9710ec167e0feba58042801d381a8002d42bc1abb) (cond (Nat.blt j 35) 0x1375ecafb8b041ded0a19401334470a4e88a85b41a60075a81d76ca9db7b072a771ec1077906d81bb207da89882610820107aa41ea30a0f7fb50824107ec019a6069c81ae206a900372e901076ec1a310ad167003bc4a09063bc19b623b7f5068e81d6400dca95041d65068d41d610a5b4296b0a3e41db106c948f41f2b07eec1da707ed419fb067e41d828e5068bc19ba1329750ec1c96d43b0419b5143379003ac4a819b207eb01faa3730c3b2596011a00a15a46aa0c1abd7f8004a07dc19be06af03fb296017f6004941e66070b01c2a075a81d6807dc8282676f1b506fd01fb407ec81b2806ce81aec5fb5fcedcfbab0401236e03428f60a0b81a6827e3c2070a81c2806ad01b680a7801fa607ed1df41ba206fc01a221b1072d96c14ec8d000e40e5123066ac282d0a3d49f428f70a38dba5fa819b0074dc1d3510296b4ed072c5fc85b9fc03d98cdcf3723f92c11a3201fa0067e0a06df25b21ce81003e84884801d340a3d028e0066b4282a0a3c89e82828154d05ac1be41711727ef00dc843041fad07ea41d23c8edb4a0588d0c02822872db1b04062c73522cedb963904306ef45cb723ed2c107e9006b266d066cc1f77069a400ba6b40720c27bf074a981000f61f306ff41bfb06a9c1b3b06acc29b307de41fa707df41ac1be3063f81bab067c4691b801ca97bd003d41ff22231a2 (cond (Nat.blt j 36) 0x65772d28195da72a04cf69cb2c6c1004241afe003241b67002241ba00020a29c01c420630306ef018a00a291a86a372d28166e6a566d005345c4fb80145c0c2e300607ff00141ffd00407ff800c1fff0050a8e00185ac1c6300516d072a00105a41c6b00316b072880085a81ee70059c4a04a4195b5428f41617ac681df4301be806a8020a6982934077b81dec6a607fd819e53a7070e81de2725064a9a940128064684081929070e41c6507fd418710059537aa0630a3c980c2676244fd39c1db2281be606a90193e0a7881eba07188292a07fc12675723380062060484a44a985792757b70a4b41de76a60049517a80617c8f828740a7ac1df8181ff207fc01fee06db01b3206ba08e0196c243faa16016aeda7fb4b07a9fed2c1081a7b11d7a96ad6aa069d401211621220a5e986f90648819fc067e9d919c819f806f989cc00ff12013e0a1bc1df3077d4c7a3712070c41c336a80648419690659959818ec6aa0edc95805ffda6fc6aa07781aac00fd13c69023723a07efddd43b6a160117b1558c20a1b01b6407fa81c300658c1966003f0407eec1ab123a07ef419a821dfc4d183b2a3b52c1192ec1c386f70668818fcc9ed76a041b71003e03e44dc1fb806ab81fba06bb8577c066c04c552c29760a4881dbe076f01fe607ac01c2a070b018fa0dbd727adda8167106aa41961063fc0 0x1003081801abb004741943077003082b40482bc03419018d11731b11740620686c35e72e3062e9ff5fec1c6d071bdbf08c5bfc5981ae707c841cddd773faa28100e681801985cc191b8492706e406ad41c01eff082921077941de31530190612a876d0edc85807b3f6a28106ed028b6006b891ab21e95ca72a041c68a72db1b072bb6d2814bc00665e6071a76b9066b5aec1ae300dca43041ac1c6400326700226700359a065e4009c0760116123952656aeca7fb4b0436b2edfca8a041be10a294038b1624c941517d486859ec1eee0a3c01db200b4103041db3261ca7eb4b041aa46a90668dba819a2))))))

theorem ok : empty (outer blk 37 700 38 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_case4Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H4]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 37 700 38 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1144 : CC8.value h 1144 = h 4 7 8 := CC8.value_turn h 4 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1931 : CC8.value h 1931 = h 7 8 11 := CC8.value_turn h 7 8 11
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v18, v291, v564]
      cases h 0 1 2 <;> cases h 1 2 3 <;> cases h 2 3 4 <;> decide
    · revert hr
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021, v3294, v3567]
      cases h 11 12 13 <;> cases h 12 13 14 <;> cases h 13 14 15 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110]
      cases h 4 5 6 <;> cases h 9 10 11 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475]
      cases h 4 5 6 <;> cases h 9 10 11 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291, v3038]
      cases h 1 2 3 <;> cases h 11 13 14 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 2 3 4 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1931, v3021]
      cases h 7 8 11 <;> cases h 11 12 13 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1931]
      cases h 7 8 11 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1144]
      cases h 4 7 8 <;> decide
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


theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H4 :=
  OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.main OMACombCase1.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_case1Proof OMACombCase2.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_case2Proof OMACombCase3.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_case3Proof OMACombCase4.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_case4Proof
