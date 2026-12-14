import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-! Split the case by a decision list of fixed values: part i assumes that the first i - 1 listed
conditions fail and the i-th holds; the last part assumes that all of them fail. -/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1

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
  h 11 13 14 = true →
  h 2 4 6 = true ∧ h 10 11 12 = true →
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
  h 11 13 14 = true →
  ¬ (h 2 4 6 = true ∧ h 10 11 12 = true) →
  h 2 4 6 = true →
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
  h 11 13 14 = true →
  ¬ (h 2 4 6 = true ∧ h 10 11 12 = true) →
  ¬ (h 2 4 6 = true) →
  h 10 11 12 = true →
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
  h 11 13 14 = true →
  ¬ (h 2 4 6 = true ∧ h 10 11 12 = true) →
  ¬ (h 2 4 6 = true) →
  ¬ (h 10 11 12 = true) →
  cupCap6 h

theorem main :
    H1 → H2 → H3 → H4 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1.H2 := by
  intro p1 p2 p3 p4 g
  dsimp only
  intro hp h67 h78 hl hr d1 d2 d3 d4 d5 d6
  by_cases c0 : g 2 4 6 = true ∧ g 10 11 12 = true
  · exact p1 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 c0
  by_cases c1 : g 2 4 6 = true
  · exact p2 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 c0 c1
  by_cases c2 : g 10 11 12 = true
  · exact p3 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 c0 c1 c2
  exact p4 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 c0 c1 c2

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1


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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,false),(3038,false)],[(3021,false)],[(564,false)],[(3038,false),(18,false)],[(3038,true)],[(582,true)],[(2748,true)]]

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
  (cond (Nat.blt j 13) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x1004c029d90a01002b432e8ca01002ac32e98601002a432e946010029c32e906010029432e8c6010028c32e886010048829908601004801d908601003dc1d90c201003f01d90820100000027c112700edcb504012500edba404012300edba204007200dcba00400ff00edb9404006e00cba9404006c00cba9204006a00cba8604006800cba8404006600cba7404006400cba720400a100a987504007f00a987304007d00a987104070032e990101a00cba620402c03e6194100900c98610401c02a61941001d00321d941001c80321d8c1001c01b40261d941001b81ac0261d8c100a00cba5404006700987550400680087655040066008765304000000ef04032e910101e0098747040700261d14101d00876470406c021d9141019008763504006f00a643404006d00a643004006b007643404006900764320400670076430040065006543604006300654330400610065431040100261c9c100000007c10098725040000000f04021d89c101e00a6422040700259088101a00764240406001d9088101600654230405c0350c94101500b43250404c0290c94101100943250403c0250c84100d00843250402c80064325040240150c941007005432104000000df04019084810000002bc1004321304024010840c100700421010401400c840c1003003210104000000cf0400002fc1 (cond (Nat.blt j 2) 0x1009d49af50c84241009cc9a690c84241009c499e50c84241009bc99550c84241009b83fb6ea01006f43fb2ea01009a83fb6e601005843b72a601009983b6ea601006d43f2ea601006cc3b2ea601009803fb6e201004dc3b72a201008f03b6ea201006ac3f2ea201006a43b2ea201004bc3b726201008d03b6e62010068c32ea6201004a43fb71e01008b83fb6de01004943b729e01008a83b6e9e01005e43f2e9e01005dc3b2e9e01005d432ea5e01003ec3b721e01008803b6e1e01005bc32ea1e01003d43fb71a01007e83fb6da01003c43b729a01007d83b6e9a01005943f2e9a010058c3b2e9a010058432ea5a010039c3b71da01007b03b6dda01004ec32e9da01007a03fb6d601007983b6e9601004d43b2e9601002ec3b725601004c432ea5601004bc32ea1601004b432e9d601004ac32e99601006e03fb6d2010049c32ea52010049432ea12010048c32e95201006c03b6e8e01003fc32ea4e01006b03b6e0e01003ec32ea0e01006a03b6dce01003dc32e9ce01006903b6d8e01003cc32e98e01003c432e94e01003bc32e90e010059c32190e01005942a190e01003a432e9ca010039c32e98a010039432e90a010059032d90a010058836590a010058032590a01004f82a590a01004f032190a01004e82e190a01004e02a190a01004d839d90a01004d031d90a01004c82dd90a01 0x100ceaa61d4e4100cecce261d94e4100a8372e14a41009fb72d50a4100cca61d50a4100b92a618ca4100cc4cba61d8ca4100cb261d4ca4100dbffb50ca4100db76e90ca4100daffa50ca4100da7f650ca4100d9fb650ca4100d977250ca4100d8f6e50ca4100d876e10ca4100cfcbea61d0ca4100cf7b550ca4100cef6d50ca4100ce7e550ca4100cdf6550ca4100cd6a550ca4100cce6150ca4100bbcbb2a61d864100bb4baa61d8c64100bacba2a61d8241008c372e5424100b9cb9261d94241009daa619024100b8261d5024100b84afa61d8c2410089b72e4824100aea61d0824100bf6550c82410088372e44241009a2618c424100c876e88424100bfffa48424100bf7f648424100befb648424100be76e48424100bdeea48424100bd7b588424100bcf6988424100bc76588424100bbc8d26188424100bb7f548424100bafb548424100ba76548424100b9ea548424100b966148424100b8ff908424100b87f508424100affb508424100af76d08424100aefe908424100ae76908424100adee908424100ad7e508424100acfa508424100ac76508424100abee508424100ab6a508424100aae6108424100aa7d508424100a9f9508424100a975508424100a8ed508424100a8655084241009fea0c84241009f660c84241009ee9cc84241009e49bfd0c84241009dc9b790c84241)) (cond (Nat.blt j 4) 0x100ffa18e50ac1012aa0e590a810119a1e550a81011921e58ca810118a1e54ca810118dda150a81012814dd90a81010f261e906c1010f50ea1da486c1010e21ce486c100faa18e486c1010d21e590681010ca1e588681010cdda148681010c5da108681011ec86950281010b50aa1da542c100ef2192542c1011d6086542c1011cd086542c1011c4c86542c1011be086502c1011b5c86502c1011ad886502c1011a4c86502c100fecfe21da482c100eaa186482c10118d486482c100fd4fca1da442c1010fcc86102c1010f486190281010ecc85d82c1010e485d90281010dc85d50281010d4c85942c1010cd485902c1010c4c85902c1010bc8595028101080c5908281010acc85502c1010a5085442c100dbbfb65da4100ee4c8372e1da4100edf6ea1da4100ed4ecbb661da4100eccec37261da4100ec4ebb6e61da4100ebceb3aa61da4100eb4eab6a61da4100eacea32a61da4100ea4e9aea61da4100bbb72e1964100bb372dd964100cdbf65d964100cd3725d964100ccb6e5d964100cc2ea5d964100def721d964100de76e1d964100ddf2a1d964100dd6ea1d964100dccdc3e61d964100dc4dbb661d964100dbcdb3261d964100db4daae61d964100dacda3661d924100da4d9aa61d924100abb72e5524100d8aa61d524100bd2a619524100d84cfa61d9524100cfccf2a61d8e41 (cond (Nat.blt j 5) 0x55fa632e9e81014cb25fb5ac1015f721fb5ac1015ed5e261fb5ac1014b325fadac1017915de1fb6da81015d61fb65a81015cee1f69ac1015c55ba61f69ac1015bd5b261f2dac1015b55aa61f29ac1014a55ae1f2e9a81015a61f2e5a810159d59261ee9ac1015961dbb56c1016c32bb6d681016ba9fb6d681016b1dbb6d681012932e3656c10128b2df656c1012832db656c1014de1db656c1014d61db256c1013c5db2e9681014c61dae56c1014be1daa56c1014aa61ea16c1014a261e996c1014a549a1da616c1011bb2e3652c1014961db652c1011ab2e7552c1014861db252c1012f61f2e9281012eedb2e9281012e61b2e9281012dddb2e9281012d5972e9281013ca61ee92c10129261ae92c1013c61dae52c1013b261e992c1013aa1d6612c1013ad3a21da552c1013a5da195281013feeb590e810128e632e8e8101286572e8e81013e662d90e81012f261e90ec1013d662990e81013ce1e990e81012e52da1da54ec1012dd2d21da50ec1012ca1d650ec1013ad2c21e590e81012ba1e550e81012bdda150e8100fd32d764ac1013b610f64ac1013ad50f50ac101195cf2e8a8101391ced90a810139550ea4ac1011fa61e90ac1013850ea14a81012fd0ea10a81012ea62990a81012e20e990a81012d9ce990a810109a18e54ac1012d550e54ac1011c51ba1da50ac1011b21ce50ac1 0x44005c95f02a550e011abdba950904523473a942a04067273a542a0469c2e1cca01017a17990d4000017c1470000003f04025d94c1dba9659054cc026191c11285e95eb62407443e4704a24a4dba9549041e44843e4296e1b656c147e0fed8780402ea18c1ba8d94b06ea3656c106d5ad53e5224f600a862204e9c2dd886010cb6218046dcf661065421804790f80025084c13e7d85e94b04dd9daa10a8163a842a06db614a814a554ea5716b0a752180593fcb75d92b04194c86010c6321804bbf1b5d4e810cb7538075d7a52c16805ac43906306f5275bf2fd0f10097655056c4fe11f8f90b90a00ba76305daa1528156f3260cb76180432dd8e0176a543a046df6e950a413645a7b54d92b0432d50e010194cfbd0bd18d1cc029d848100a763206e9f652c1ba7d95b046bccac29d086010a743080429d50e0133a0cb630807a550c241b74d92b06db5d0e8100e97550432dd0e01cbfed7a072ffa5e81d74e92b04cb40209453f0a3aa00f848b4ef50dd08cfc4f9c02ea6041000006f04000013c126adba7659043fb662014e80ee1403655141ba6d94b0494f40a6542804e8404e40ea2b01051641829d88601187c7b655024100ab4800954330490a65438047ba6d95b0400e3b76d94b06ddb656c1ed9420907b6550a4106542080404eedcbf98b0405f2caedb7a0405f0c9edb7a04053f))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x1ba9d54b06ea750ac16a33a837000b984604035508c1132341ac4cc4e44b96f16b802a5c8012e53c9f42dc025500c11b632253400a8732042809d42a188601b86d42b0470a632180431cc8601273c7d863a041f81ff2e3f92c1d86e42b0519804b12fd209019b52e84802a42a93a0d889a81aced88913e96c969802a58881009762704ae8ae02c42e1c860112d26f1260a91a952700ba8650402a18c8126906f4ab2f7d95e43b042a54ca01012d8c8938149988d4c13b8032e610107e3253ce6345655adeda6549076d90424113d0cb87580432e1c6010cb873804dc09b89d87bbb69042414a5b65da4b06e5b692c107532180432d94e010cb965806a594ca4101380be03fb6a6014a72f35f40cb9828048a0ce81bc32e616010cb981805ab1281380036e98c1dba654906e9b50ac1ba6d43b076e99024100eda650662994a8116f98a621a066298ca81985a63b04aa8fb8ac021d486012b198a721a06dd758ac1085321806e9f50ac12315ea077011d0b81498036e5041102d802ea60c13265bf5265ae0cb9428050b400b046c47a4ac65a4a86272f4ba9d94b05700a9540040365500117f6375a95795770b10bf531490bc015084c13ec351981d8c86011f3254cc2c87c520b73218046b2df618e814b5dba8659055b2e1b552c1d86e54b0432e18e01cbfed8a04063a942a058ea54a81237 (cond (Nat.blt j 8) 0x16a26bb62a1682ec73a652a06dd7592c10e637a0ecb75d42b053ac03f591411c012b12a7332ad7671a36ae1f71f30cb9838040321cd01839542a04320c860101880b885f95802e802e9914108017c53e12446826c5fe2e000ba641043007621004da12b82e98b001b312112073d2eb17953b53f26963f0c8721804021c84811e70c9821806e9bb52c10b20b50feba78042d889001d90081eb6fd4b04d9821d50a010b7009754104325d02011b10fec98807b2ff52c1ec7fd6b05d72d0a810ec7538040527373167105b32ffb66813b83b21b20a16666620f01682a87683760710a04b0da6ed4b04016452052e56036c0b13fc54a26a44b183b9aecea050b723666466063062e7661774ae16837c317d97a1caa506810e40e70e80694fd2770cb7328053921ea50a810b756d2b10ba0b96250bb0bc0bd0be00da02b463470ea6b71633f80ba943804995013f4fb52953953b0ed16c1ed56b0b8252dd2a4aac416a339061685a42d5b1632af5e30bb0e3cbfd98a042edcd95fe4b0528de7000a95383f426224d900366110100a9845043904f459c44b22a673aed941090459d3d45ac5a03b97b58aa5068101ab18cc2a5086010ed1663be16a0ff0b75438046dc04f0118c0ea08984dd4b03af6ea50a41009542304007e00ed945044c13c0cf13b13e94a9cc12b11e9be1b13200ba943076ea50241 0x658f546c10000001fc14632f56ef6ff2270f76a75a700a973205fe0532e07201db8bcdbf5f946ac88c6a97a5795f9decc0259504132c009864304c781bc1fdd37b739542a04036e994113c00dba75059f83b65ce012ad67f2373330ad3610775ef00db645042b7f6e9924113b3ef00dc97705590325d0a0113f2310acecfdb7a042bf1d750ac10ad53d0ab007d96e05f9cbcfe99d1399fe16a15f8f88321cca012653c8bee9f50ec198a732a04029cc8816be2e6dba310904300a73160450029c7bd6c45dc4bffb5902412ec22e0e983280400a457a3ba3b63e200a7210043a6086016e022abad632a07b5bd0ec1015e4499c80fad9955bc3260ca012e41263b03bc07112a005b45b1dd4bbc79569cad5afddb44e4254c860148cf8188485027476a66e454b8f52c09bdd998690ca1e0601243b812a005ac5a9e9c9cc1cc78d695bf0f9d984fcd68dab69ced0ac144029d4c014526694d4ba5d42b04c8a0e994a8100a8323060e9d4a81dca640904ec2e8f50ac1527640a060e9486816ad098310804c694828100a99ac06d95e1cf84a94dba632905ced8fc036e91414fe13c13b7780f12640647642be087321805bb0edd8c55e4f8d9f4cdba754906629d4e810ca753804260c860100ca76504bc329bb52c100ba6430403b2a501cb6ed4b043b260e011f5004c04bddb06a15a83948e18278)) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x11b900de418311fd3f7061d566fb2a96754ef6a74f767d76d3254f37fe7737a37a506c06d0f706ea7b943a069ee18e813af3b13f906e6296251fa07033f0710cb9628041cc3b2e5a010712f76a16ab1442cc35d9c7f721b552c1ecfdb8a04e019b9f07607507807707a72e00fbdbcca859b539d3adfd96de58f54ac15bc5bab9fd54a044701cc1c81d61aa50a810750c862180406784ea7f10eca878043fb29e01dca865907b3ee6281ecbfd5b05ce43b218e0186cb54a04036476e5ee061814072081bca6a601f804acd8ddb57b4183f4c1c53b559c7f01bc183362b62146537d0076320043a1cca010a8732804b98ad92dbb57d0ec163b1611f9fed5409051991a82a58860196d532a04033b7655e5060dcb06906713b4b963f00db945056d12d03b660e017337f11bda63b42b0418d9998d12b873b40a700a87340432a1ce010a83218072bb662813b40e50eca73805794c2fb3c00fa33273c5bc060b802550d817dc62d4a763f7e91b53af4af635744c400000bc100a984605c8caeded1ca5cec01cc84810a73218042ac2a1c86013643663ae00a9641076d50c2415bc5b8438a96b54b06e5b552c12f0db9f54b0402a58d812a8a7cb96a069ee58e81630ca9d54b0729b552c1ca8d54b043b2a4e010ca63180432a18e01ecfdbaa06a1ad52c10fec87805ba721bb56c1c8ed96a07fb544241 0x16712f706088995fcc18a17bd060f0021d0d013fe3f200b96410418bfdba430905989980ee8ee0ec8ec1ba02ac89b6e7e92c163d2280cb96380418ba965da4b06a58c8241c7ed96a0457ad0e70e50ec8758055b08848908883b194e011feecfdb6a0400618ae1b692c13aa0750c865380419c7fc3fb1d601075320805d72d0e81005f49b54dd6d418e7063819e59dd9cddbd8d4f84ffd2c43c03c56eccd52cd2ec8905bc8a40298c88116f0fb7b02fe3240f40f10fd0f50fc0fa7ba002fcdbc9bc0060bc5e8ec818a27ac06f7342332e2765a54b049a96d4467966f4b33eb0700720715273373276ad07326b0a96328065b550e810724b74bb073074001adcc0af94a018333ae7a87b806198623214b81d81b8150c18aa42c26023812c3e887a943a0418b10db9d8fdb948d08d5dac03ac7a62bc2be060c5ed8763247022f23d5fa36842200ba87005b948d5b8c8c8c76900ea8186222e06772c2ba5286ae5247a47b4061f03b6552016b76a5a76b95b053f82a1d0a012802550881061d18b11a98b98e88a6e5b652c100d964507f6e542415a587cb94a057c06f01f9ae0fe08b1ab91619ca8d96b05dcee1b652c1c86d94b04d6806dc80ab99e93d13e01993f1a88df9dd9391de1ea063fa23006806906a06b3fe12f06c63007707a36683b942a05cee50a817280ecb738053b72fb66281) (cond (Nat.blt j 12) 0x5ef47adafc6f46d51bd3c46d0022e00c9832043260c6010fec83804021cc40183a721a04ebd60720626b90612bb7f300824ef07a002272f67633e32ac3ff2ab5e1061a55fc18a646d469641ad81752af0065327054f0c9d902815612b3975a42b0544e6085320804294c820106417fb2d9241ecfdb9a04ed03b261601007f83fb2a60114eccdfd0ec6e57cdab6e9750ec12ae1aa060d0851a320a0426144201007e4032614810c98518043fb2160185a721a04def23b69e8177fb58ca416a3a75d63b04a91e9801f13ad43727913f275feda64904afc9d662994e813e75a9060d41937060c5ff469e62dd4e8108753180541a4531640b05ed8db821cc420172513a14798dbf27b69e814e9cf506c1fed4109040087984e07906ac6b19d401e41381e267400794186417b57f0609d9f65ce90ac10cb9738045e19d56ec036e90c1060a0ac40372e40153300db975054c098898469e61690ec1467983a42b049bc036990411a747f1a51753752622653b52671b54f9db97549045cc25d486010c975380418352e217efed42090599c03b59141ba6fd4b04cec6cbb3ee9e811b21b51b401c6d9145aca955bdfdca90bf418287ef7b100a42110418b866a6221a043037036c00c873605bbc5e83b21ce0117c0f246a288b08bc04fd060a985ca84a815c432e19601574509b16815a9fc9db002a611c1 0x1c7ed95a0418220ec7618040371d5c15646f03b0c54d92b07b3f6d6810ec5438040062c079402e9d9413b03ae3b253f3b76eb0018818f93685f80ff3e15d4cbed97a058a44d83b66120147063e064c5fa19066c8fc4dcc19be7dce9cc0dd03b650e013e13ba36d0cb842807ae3e52c16e577176ed95a0723b65681061af6e1042413750c85438058aa10681753842b06e17652c10e7621804dcc3ae14a010eb853804da5bce14f64ac100ba76005fb6e9f616c17ea36936a01a85f8debcea8ebd9852c4ee0029d8d010a7632804edd5f4ee05bca4f736072100c0638ccc818b17b400dba83040372a1c15e85f200ed98404036ea1415e83a70e52b500b8732043b61ce010ab0fb4287600fa3a8ecfd98a056e7f6550a41fd9540904ed15e7f65082413334ea002f968c18b07f30bd32737f5f10a9062a818650bb3265fb061e5be4bb4bcd7dd89c2a029c4060cc28dbb5bac18e606388183d12a00c87320418384660b57720ac2b00fc2b30fec738042b42bc00bb0ba0b80a41ea3245ee061e9681f9802a615c1a954209041874064f0c84de818a5062c5da9fe1ba92d01bc5f81b9db8fb8add0a88a830c874280488919559cae4023076c3ec2b43202ff2b55ea061d81978dba4109053cc18711e46e162706e6e70b31e55f32eb5a7247a52e46e87f41cc1805f4add59484c257f3e53b1)))) (cond (Nat.blt j 19) (cond (Nat.blt j 16) (cond (Nat.blt j 14) 0x42b5acc19a6066a02b90d01a273e84397af20977d1f21b656c107943f0ec86280418677691a807f6de9c1d72fb652813e07e676cb42a04f9cfb01869061b5aecffcb9908b1d7652c1002bc18370a806598ed59dc29c1c1ea43b610a0100db84705dd419320a30a466b4003b21d010a1065fce85bf81965060b8036ea5411683b542a42d77f067d55cd5d54b43b1d8a012c300ecb8504182942907c07d1eb5f90019f252a6680ecb87807b2ff66c176cb95a076e5502415fa2fb0cdd95c0df06b4bf21b2d0a817672b501ec97f2e5750ec1327004f5089dd019ea5220750a0060a019373a6065ccdd59a0193906088ea81e4ffc1cb657f52c107d1747635f52f62f737756b3717ab5f918c94007307e0609819353a4065c4dcd9984ec193706080ea01dcff41e81c05cc03fb2d411cec1c0679c3b650a014fe00fd94505cfc30795f12f22f337356736d7a75f5d95f43b04c8000678d3ec1e4193037f065b018210723a478dc439d8ca01564001ddffc192e37d065a8db018b7065cdacd8fc1cd8b44d0fd81b01a573ee77b074063bc18ed0ed953805c3a500a654405080374ee002550c41060c1a991004c01cc192a3793f2068065070cbed95a05fe81965367062c8196e6ae62800ed974043b5d0e01065859d0035d5101637164635dbaf98b051f819dadb6e150a410c7543804ed5db2e1681 (cond (Nat.blt j 15) 0x17b70ed0658c2a50c03894c419f24a006698029d9541dca765905daa14a814612237be76623976ca85a043fb1da010b30b10c7521805bfd0b9fd5fbdd6a10a81428003b83e419b2061ec1bc19b04783ff06284197e1b607c0657fddb95429041970065b8290f4fe07443f1109d28f29b656c1062ac0329d8010714390a40019e66f90095425043b5ad019790ea0eb6bc7380f1d95420905ebd191106e061cc1b51cc60b85438055f1bc829d8c6010e4738521a059a029cc420102ea150a411803aa15011babf662812001a759fb81a630ea06684fc019bb6ee065bc18720e00e16a806d7c38daa9ac819a3061b0180f0a20ec760805bc57958b4d89dd4972d0e643a573dc85429050a7ec85a0428d0062767062a4187b0619c1869dae46c142da6b543a04c903fa9da010ea543805b97abf2d6810019ac0e1065e818635c19783e70659818690b70b867f064581e56f5db4656346017e35f94193706d066c9b9419b43b60648419bd6fd0ec7438050840365d54146a061cc1fd0d83061ed0b4900a754405bc10b592400bd065d10f05e897e1064cc1a51a0187106194fb01976060fd33e3065882cc2d19ec18120755b97690ec7638041934068c13b1daa14e813fedc8532905c881a003b21501501d5532e4a8100186b42407442649d32e4a81002d4196c3bb064e8183d0ab0ac67360a67d076 0x1a85b94b044a4194c4201a6b853a0614e486c17fea54b92b042bc18829018c5b4ab018ab276266a7cb85a04022c067d05bc1a26063dd1d53b85a01a6076d737130baed98a041d81913c1ec984ee0703792732a9157c17e01ab806289e836ea15241061852a0b0710ca8538051fc1c76e14ca4176f344800068f50fcaed3b0647d06190183e0ca8428058d76ea1024143a6ae061e032a0ca01ba8d43b040068e10e832a18a012b57a872c068d44f41c41868768161072060801abd0f9ebfd98a050d40218c841dba83290432a0c6010c1d03d01931fae16810640002150c812432a10e01276ea10a41638521a04c610828107631080401f435ded2e44b04dc19ee43d7a94b6062fcb009542704182a7f2469064102a150e015bfdba85290419049c195ab019801f025ddc18ef133067a90e418bb12c6f36fb6c186d228292c81a244b52032dd520100ba75705e8c4985060951911e032950e014ba0640e400ca854069b2e16812692c0069dd7dd6bc4804849bd9f407a27306a243f4b2060817d00067d8d844ac19e2431062cc491badbcd306194880032e1d016f0120edaf98b05c9d1a819fa066b81ac8063943b69da012a947600dca77052d71db656c146b2dcb96a02f4183a46137f730a6c753a04bd03fb29a01caed97a040122066e50a039dba8a060f07dc18aa0fb067d50b432e18a01)) (cond (Nat.blt j 17) 0x431d50a01001aac06b9c1cc192153f7ad064cd98dfe58a419677e9063d50e81ae306ac9efd3f1fac193d06906afdff57c5ea5488192b065c419a1069909f818e506812330bf02ff2bb656810ca743804329d860100ca76204eb1ae5b95a061a43e81b6a12e4ac1a74b92b0403fae9010ab07f0c742180418217fb7f320aeb8f95b071fae12813290bc001aa1068063d94d13ddd0f8273062e81abc7a2064a18e1fb97f8193c065981ab47f27be063a90be9add0e8106adc193175df46b43b29da0160e0ed8548069ae1528163c00db857056b5fcdfc44af6e3e56c1ecbf95b069f2d528176cb54a053f029d0c6010659150e486c1060dc3060cc49bb3f65e810f50eb031d364ac14fc0e932f00e6418e7525069e1eac1aad773063e58a5efd7bc192d0648cf26400b954505eb818ba3ff5b676c06599fb84e93dd7ca7d95b069fb65681a7cb95a054d419310ea7608043a9d86010bea6c543a05af99f1fe900beeafdc5a07abf65681138060980101aa33c18bd4fb769063bd7fded5794192377b7a5062c4fd802994d01069f9d9818ec7b25b4764062d8bc01e49c458a9b21528106e12f00c062e93e01a6b77e06a81d9018ea5fc7b05b2063f9d9818ec7b25e20648018f6a76b94b05e8418ad3f27774b45f95a97617710638c1929064e48d93edef7f654ca410654318058853a3650c4241 (cond (Nat.blt j 18) 0x403b71d8168031d95417f51ee0609558019275b106dfdfdc197d06bf81a7557934c57e0628dc1227a374037250c11b117d5b27999018fc76c842a043fa98e01066bb723e52c1eafdc7a0400b90659d695fcc19797e10668cb90bba9db2d6c17f800b9543043b2e5e01fecb5490405c2d019625a07ec065c9fa9fe818742bf0ea7638047d07d41f9dc568cd8c18f56e96eb5a77771ffdc95409047f1890a9400b1064fd5f5fdd4c94007653705fa0196e7b67e62bb06b9458c031d8d0117200ec9740403b29d0100ca733047dbfb255241a76c95b04029d8c017ad0eca638046983b5d4e010941ac5771f3063a5dadaf55ec00a6064f819345727b8241afe0a8743805fad690186f57706b90186900d75430439dda0036551c1c7ed94a069bb65681a6c742a043a988601001f8192c56a7b41ad7b8064f9f91fa81abd065a0197c06bc818387f466e06cd819200609149c54656340747f6572071a6b753a0419712c1b3d4fe6e10639418bf062ec1b391b6157f460be1a10668c3603a01f14f04f2dd7652c13ff371001ab406bbc1ec19295677b5064ed9ac1821631065bc1965071060d418fd0063210055b886be06cc9f813ec18bc1b3065e1fc1185ec06a418e206cda9ae10e815f917d062df6e3e52c12a35685270097547040365d14106ad5f893fdfb8388cd8ecc3a69d6e52c117a 0x418612043b80a82701ad6a50688c1875066841af32291aa066dd137207452a1700af231063846ac19391697f51af77b1ae064a6a16e4ac1002c04b419bb5f90619c19ed06794183f0618c187306db819f733862c5ae34ed8032a1d010ca87180432a1ca0100ca87204329d8e0133d061a03c5d1f3b95d54b05e7c193d7eb3e77793e91959dd84f9aa1ad0ac13763e93ea0c03b55141064e403a58f50ac12fe0019a07ea1f07640048419af5ed0619d688183b067841837060e418e1067accb13066a5280dd0d90219f947b19dccd93f058c04803fb29013720ff066b57ac18655f15a05fe0a2060dc19bd32adc9420904196000c9545057b41d01f56dc18804a00fc066a97a01836066f01824066d0182e0618819e63277325f0007621204cc01c8eb0183b1e6c95ed4b0432e5c6012bb3b1061cc192d1e7b96d43b06e5b50ac1739737739621a05da1ef8c99502810a87318042a1c420172b719320a04e8ae4f50ac1a7cb93a0400ef0669c197d5bb06084d85fb43b2a6201060d15bd7b41c41828066b9fd81abd0eda87804182306cb819b72f874c32254182d0b6b95db4b046dee57652c1fdb95490419b2576e508241063fdeb48bb72a5524133c1ba4ad1b5feb95490549c03ae61017200eb8638042063dc6e51948bc6c4cf00c86d42b052a4ce8cb4006ab838819705ae0654ffb1d9641))) (cond (Nat.blt j 22) (cond (Nat.blt j 20) 0x41a3106da432e54e013aa067a16856f254e90ac100db9430419b8ed9fa4b040067522776454d1ba98c421d50e011fa6e71af0cb8438040261508137a9fe56c100f95450465ed076543806629d96816f3fea65490403a9d94101c201bb5064d1ba99c3fa9d96410699d5bbabf6de811f05eb1b4fdb8429056dc19af638421a0405d3cd8fed954904036e54c100feda507b7faa68100eda720418625be06eadb829db656c1068f559079caa8aad7896bdedc1939638542a0419601e8066eae1364ac1738421a04018b00dc97304010b00db9730402418370094e4060b002138c03fb65410064e100fed93040101b2700edc94040081b2e00d8c4e01a22067c019e662406ddc1872061c0186e067e019f60bb306cc18aa1af14db5aa86d82989e41a2a1ccac4063a8a8c6d019620e75438057d9ff403a9d5c11b61b77a21b5170064c09002e04d419e3621061b419f33602772550a416a60c7dc79c19fe061b819f41ab3695ee061a819ec06198d24ef42b41a260a2061e819a606be08b81b7306299ac82d03fc5f41e57cc1ec18ea06393723e56c1127004132067817f81b711818a433d066901af60b5067f0186c067c86a4d9d7b01868067a818642c73bb0aba6c754a041fc1af76af27b27c0fc2362655f01e476c854a0418e6002c84bc19f9066f57ec1869067bcce831a63645e90619419e7 (cond (Nat.blt j 21) 0x100dba81049b01c6767f6a100dba91059eaa5b656c16e300a7651041969065bc1c60326075431805bedaf8c8c1ba006dd01b2c5f06a000a9632057cc026189c10689002618dc1060072e56dffb650a41fed9329059e6ea364ec171a9466b076a843a06e97652c1072da10e486c1070d01b6d76d0698419f16b006bfd9e8e6af00dc75504e32026b322321015ec381763767c63a852a040298c841068f41a2306eed9da615082412c34d122b06ed05ba3d92b04e015d82ec40c76318048a1dfd0c6482c128b002e18e948681060f019e622e9764ac177b06d84a8294f64ac1c7eda5a04056e0b300a943205006cfc1ba900a8312045ba4d92b0419bffed9209041834831920b047f0031a420a058e9086811f9001a63068dc81c1b79015902a41bb3071e1fd9fe9ec031d886010763208057f88c01cae068f01a38068d32a350ec1ed9f43b0402a0c88106dceeb650e814b6fed94090402a0c581060f0186200a821006eb64ca8106de0062949cbc00e8543804ba402150d01099c4b001e81bd4d4021d50c10087541041bee00875360403a1d50100c8754041bf806fd98819e1af1ba128c18a606e8c1af200dba610539403b6a50136c00a973105ee4cf8007152c0701e27a0009854005a6c01d50d01243d0346e3bb00ba953041a6f6fd622069ec006c52806d5f8670007654604bd54d01b7a 0x402dd8c8106ec83b2d8e01b6d842a0484c006eadd85cee10a811b77be27f001c7c7f70668c19af6be06a941cf91e11e51e27bd1e673f27e3612a806d8d4c8bf17800071d44901c731255e0071edfd819a2066b9af41aa4073e149186b1641a20064812f1d0f00b87b406cc81c7d7b206cc1ad5addeb019a86b973506eb81b3e718b9e07d073d9f069e8181ae0185b841f1b959f019b453a842a041841baf06d941894a818b31e006ff5b9eeb610a81cbed87a04c004803b12442cc1ca00a45200b47b006cb826b54000ff5bb1200eb402c91071fc28c1c787ad06cadac0197d067dd7b5e8c1c746f606c851b076ea2b51a537837913073377d063d48841ba34e706cccdfdcee18a81061b81a3a65ca8dbddae14a812340698ded5dae10a81069f01bf86b5061063e8ad018a073b521a041a2b060b5ba69b2d5281003e43e96d5bc0394a0ac2c1c7907d06595e9c1b254f90ad7a906c9cc27706bed1989e00369d54106cb81976065f019f0071b4cccf071f819a6060809c81ab2066c97ddae4da4ae88b0536d19ac41a78069b81cec1b87b000db843046e0ccc8bbb63e52c11e9c7ed85a053b4a8005b00f50689019c8a5d2270295364ac16e02692b677076e2b51e51f422906c99ca87e47e8cc80071883c41c605ad0f20bd00875420428c021d5001071bc1cc193b77d06bed3bc28ddfc1afd)) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x1075901af6071a8183a06de01a28060a81b76073c01a2e07488d381a3a068d003e59541072c01a25060941c672818ed063dc1a7b4321764ac10cb8548048fa9ee1528127406e881b7e23000a743207b2fe62c106fd0ba6eb615281caed87a07b63e56c1001cb11625fe163084b4e073d81d3a06bb01c60060e1dc41a20060c01b6e6f3073e03101a30070f8a733070d08ddf905182d41928005897f45841cb0341a2d073d5bb1bb5fc41b6f073dd52594e810098657041a2d074dc1ae9070f44a84adca12b1bd01b61004f04f84fd7e84a4a073c81d3606ba01c3c060d1db419fc060b01b6a6ef7e00cb861805aec1d39067e5fec1b673304e5073e81a296e86e97ed06dac1a6106be44a6e1764ac10087521042a1486012a706399be5bbc1b3c4a72230a7610804bbc8ed860c8281067981b6cb83d92b058da9b2e0e81004ac4d57c44d84804842e9611b85ce41c70066ac19af071901bab06e841c330cb95280432e5d60106ac41a776a567d0ec3ec0ed06a8c01325ee4c3f94c81ca9066d819b0065f9ee9f803981a2e7620b65438041b3d7e1064b5edc1b3f0642af381b6706ccd1f8ab0ac1cf4e8a9d7652c10819e0060e9bc41aea004c17ac19ad0729819b9766061f4025080c10a16e706a90182006ab81a2a064a9b98029d4d015a20a7532804192c4f4218ac19ba1addb64ac16f6 0x7fb654241065a01da073dfed965904036e58c157e00ed9550418bb063f41b69069c55d4186952a0020768000c906cac010e63f0030749c01c1dac0091a00d97428040201c71007071c80181ca1005072900101d2d003074b80081d65002061c8017d17763917e168069075d41d317ac06ce41aa1069a418e906c9dca01a3b068cc1c7b729061ac1873060b41ba972e752065943c0f7ff6fb181845bc2a108601165064a802a1d18133126406376cca7e94b041a280630eca618059e018c19001786341790647a7068c81d2c25de41a60068d81d7006c881c76061981ba4287589bc58dfe818e43419600eb074b99381cbd06991c8dc90182806e982acbd982f7073f01a3a1351418ac109ac9815c29d364ac1322265c7ed84a040175176631061075b41aff071cc58077f776cb84a041bb2071c29b2e1281073dc1a357a2068c418612f0770068ec1b7f00db853050269062f87064e83941a2c060b29f2e128139d98bd09bc017162c17016c701d6806be81c6e073d01a3277f068b8183e13b09fc8bb5db5006ec81a2a06e98ecc0170072f98adb068ec1bbb062ec40095213041aa2062a81be807490f401ab4381bb0075981af8071b01cf2068c01a3c068d84072cddf41a28060a01c6a00ba8510452621818ad072c01ba706e8c8d41bfb2092f02ca001cbb16a16c16d628301bae61dec1a2a) (cond (Nat.blt j 25) 0x40081ce6005381a3900507c068e80101f0029d94c1002075d801018200061002ea1cc1005074a001419fe004074a800c1d2b0021ed723001e01adf4c1bf62827a067677f076f1cd5aa018a8001dc1c5e48906fd41c795f20819ab11de599400676ae1f30765f275106fd06bdddc18c18a2b8d954a041bff470001d07c5ab01b818fe077a01b7245b3c1ca45f0068c802a5c8810769c1bf1157b819a7066941dbfbad942a0432e0860153500ba827041bfa001bc7b07ada9c1bed071c41ba706df54ac1b7b76f0e954380418f81675ea069a1dbc03b655c15f900db93306ea764ec106684183b00a9322045a69ae4ca81072d41cbfbad543a040298848157a066fc00631b81e27d9f878c198aa8719f986b9fa1306ec81974068b0206df819b2063c15dc0074c9e1b70620611e167d1e27c194aa451ad5467e57e706ec41a2b29db9351ce4417a061f7b67d52c14f306d898e550a81006d1b0627c6f86fd9e9c2a6a7b954a046a4e065d41dad00ba97605f81f881c38a3b942a054e0328c860100ca73404067470ffed5429055b8192d066ad68001aa0749c6d99c86dd33d91ae694181cef0739dee9d8d48ccf881a206e909071c87067f9698196e641950b04457356a6e8327641a0419fa574070d002e60c8152b638061bc1b39001d231a63c6c86cd9b90581ceb00ca976041ce27b54fe17d 0x400c2075800111481e001021e60052019f90040e0067e8011000a84160400c981bec2c0010b0b74ec00429f061b80101df6005073a40141ce40077c02a1c8810060ad065e40142b067f30062366f1076007070d80181ce70067046260060b17a90060ae06ec80142b41bb500506d004070b40101be80030788c00c1e40082b4193701134295550e1c2ac90a66e42297244a8072b81cac5a2a76b85b055d32e3b56c106bf01bc19be066e819f80cb721806df550a81b7d942a041ba5064)))))

theorem ok : empty (outer blk 26 700 27 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_case1Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 26 700 27 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v582 : CC8.value h 582 = h 2 4 6 := CC8.value_turn h 2 4 6
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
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
        exists_eq_left, v582]
      cases h 2 4 6 <;> cases h 10 11 12 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2748]
      cases h 2 4 6 <;> cases h 10 11 12 <;> decide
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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,false),(3038,false)],[(3021,false)],[(564,false)],[(3038,false),(18,false)],[(3038,true)],[(582,false),(2748,false)],[(582,true)]]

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
  (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x43b6d8e01004fc3b6d4e01004982e190e01004e032d90a01004d836990a01004d02e990a01004c82e590a01004c02a590a01004b832190a01004b02e190a01004a82a190a01004a031d90a01004982dd90a010049029d90a01004882d9086010048021908601003f81d908601003a01d90c201003e81d90820100500fedc40400f900fedb4040503dc03b72d41003c403b2e8c1003bd000dcba50400ed380372e8c100c00dcb970400e900cba950400e700cba93040180372e1c100400dcb77040000009f040372dd41002f8032e9d41001dc02e61cc1001d402e61c41001cc02a61d41001c402a61cc100d00b98610402c02a6194101a00d87650406002e1d94101600b87630405002e1d8410120630098765040401840261d8c101f0098757040740261d54101b009875304020021d9541006008765304010021d914100000003c10087643040400261cdc100e00987350407802d90d0101c00a64300406801d90d0101800764300405801950cc100000007c10098725040065007642204006300764200400610065423040580390c94101400d4325040480290c9410100094325040380210c94100c540190c94100a00543250404401908481006004321304010010c81c10000002bc100432030402801084141008004210304018010840410000003bc100000df04000000cf0400002fc1 (cond (Nat.blt j 2) 0x1267ed943290402652289874329040263f954329040261d95432904023f98543290401ef220a9876190402631a4dcba9090402611a2dcba6090401e91faa98760904017edcb95090401f6a9875090401e31f49876509040169dca64090401aea9864090401bd1ee98764090401ec98754090401eaa9873090401b71e8987630904022eeda210904022cfe9210904022afd92109040228ed92109040226a982109040224a9721090402221ba9872109040220da621090401fe17498621090401fcd9521090401fa98521090401f8a6521090401f6fe421090401f4fd421090401f2ed421090401f0db421090401eefa421090401ecea421090401eada421090401e8f9421090401e6e9421090401e4d9421090401e2a9421090401e0a8421090401be98421090401bcf5421090401bae5421090401b895421090401b6a9321090401b498321090401b21a7f4321090401b01a5e4321090401ae1a3d4321090401ac1a1a4321090401aa17f94321090401a817d54321090401a70fedb980400af0fedc880401a30fedb880401a10edb98804017f0fedb780400a70edc87804017b0edb8780401790fedb680401770edb7680401750fedb580401730edb9580401710edb85804016f0edb75804016d0fedb4804016b0fedb380401690edb9380401670edb8380401650edb73804006d0edc638040161 0x4037e421920b04037c218740a04037a218640a040378218540a0402fd768520a040374521760b040372421760b040370321760b04036e217640a04036c217540a04036a321650b040368521640b040366321640b040364216540a040360316420a040360321540b04033bfecba9904033927adcba969040337278dcba7690402b0276dcb97690402bd274dcb87690402bb2eced987690402b92eadc987690402b72e8db987690402b52e6fa987690402b32e4da98769040327268dcba959040325266dcba659040264dcb8659040233dca8659040260dcb7659040278db976590402a5db876590402a3da876590402a12b2d98765904027f2b0b9876590402f3fecba490402f1232dcba9490402ef230dcba6490401ffdca864904022cdcb7649040264db97649040271db8764904026f2a0f98764904026d27ed98764904026b27ca9876490402bf220dcba5490401fedcb9549040276a9875490401ebdca6549040230a98654904023f27098765490402b31f4dcba93904023b26ca98763904026aa98753904023726898765390402ab1ecdcba929040233264d987629040231262a9876290401e6dcb85290401b5dca84290401b3dca542904023a98754290401afdca83290401bcdcb73290401f2a9863290402212329876329040230987532904026bfed4329040269eda4329040)) (cond (Nat.blt j 4) 0x4fc32f661281010de1dae92c1010d61dae52c1010ce1daa52c10118a61e992c1010bd1821da612c1010b50fa1da552c100f8b2db64ec1011fcf832eb50ec100efb2e350ec100eb72a350ec100eeb2df50ec100ee32f690e810118ae3590e81010ba61e98ec1010b261e90ec1010f262990e81010ea56990e81010e1d6990e8100fcd0921da54ec100fc508a1da50ec1010c90821e590e81010c1d6590e8100ff21e550e8100fa5da150e81010d610f64ac1010cd50f64ac1010c610f54ac100de32f690a81010d8ddb2f590a81010d2e3590a81010ca63590a810109d0ee10a810109610ea4ac10108d50ea4ac100f9261e90ac100f8a61e8cac10109a62990a81010925e990a8101089d6990a81010824e990a8100e9cee21da54ac100eda1ce54ac100dca18e54ac100e84eca1da50ac100ec21d650ac100eba1ce50ac100daa18e50ac100de4eaa1da4cac100fb8ea21e590a8100fb1ce590a8100fa94e590a8100d821a54ca8100f99ce190a8100db5da150a8100f894dd90a8100dea1ce546c100d9cde21da506c100d94dda1da486c100cca18e486c100d85da10868100ee086d9028100ed9886a42c100ed1086a42c100ec9486982c100ec1086982c100eb8c86982c100eb2486902c100ea9486902c100ea0c86902c100e9a086542c100e91086542c100e8a086502c100e80c86502c1 (cond (Nat.blt j 5) 0x40365094100d9525043fc3852c42d950a013fc00ce45a50a4d8500fd53f012e03fb2de010fecb68043fb69e010feda88043fb6a6012a1000003f04000013c12b12a92af6c3fb6620100ba8740470ba7618042e9d8a010ba7638047a06d0cb04f0df8ff00364c9410b6321804480047b0fda76d94b069db656c1ed9542907b65502410654208048ebb65082410b76218046880577ecbfdab040575cbfedaa040573cbafe9b040571cbafd9b04056fcbaed9b04056d4aecbad98b0404accbda98a0405694aacbad87b0404a8cbda87a0404e0c97ed6b0404beb97ed6b0404eb4fc987ed6b0404bac97ea6b0404e787eda6a0404e587ed96a04047acb9da6b040478cb8da6b040476cb7da6b0404aeb97da6b0404bbc87da6b0404b9b87da6b0404b7a87da6b0404b54e6987da6b0404b3b87d96b040468cbda96a040466cbda86a0404ad87cb96a0404ab4bc987ba6b0404a94ba987a76b0404fdcbaed5b04043ccb8da5b0404f943acbad95b040438cb8d95b040427ca8d95b040434cb7d95b040432cb6d95b040479876d95b04042ecbd965a040475876a95b0404a4987a65b0404714a2876985b0404e5cbaed4b040424cb9da4b040422cb8da4b040420cb6da4b040436986da4b040465876da4b0404b93facbad94b0403e9ca8d94b0403f6cb7d94b0403f4cb6d94b0404b13f2cbad54b040 0x4be81e42e98ca0100ff0bb0de81f06d01f48474004ac48d200f378534000005f04e852d4cac02ea60415a54bc5a95a306a52c0b865380549548d084bac1f48bc8b51bd1b4029084c100da645045dd0a43fc2b80368c9415c3f2dd601d96ea4b06dd768ec1b7da43a06df6596814a5a965329041d4c8601013890f83f2d0a010674ab4af0a20a3596b8ccccbcce4c8c2ec2f45ec3f2e1e0113e46e3260ba842804a1a547307808784468b137187017bcee11908403f2dda010bf016a4c8850cb76380402dd8c8106b0fcb63804017e33612ddb652c1102950fc72bf2d7013d0ca02c8b2f832e3bc5f85b24fa320b76d95b043f2dce010fcb72804eb7da62a06df698e812674450a143700d9545076a3a52c186a954a04600bfc2a400001fc12ee12a0ba873805684c8d8ea50a8130eb7da86a051951876a390ec10ba832804000ba866052ef69b952c1da6e94b050d50a42a550a010702aa0b86218042e98860186a942a0541f700a6324041d8c8601da6e43b050e004ed6170fecb88043fb2ca012af1ad50500eda9505b3382fe0b657f4e4182e1d0a013f9081d401381b614627400aacf195ccbccafc2a42e1d0e014e054036991c11353f5eda6409046c89c02e1c860100a2a806c52f4b44ae2f813645206eeda9549043b41c7b6a192410ba8628042ea18e013ba746f86e02dd8c6011fb3af))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x5394b943c19e832dcca01da6e42b05a0bd6c390de43c403be1680e13ae1ea0e25b200a765304ebd6843c45956bd4e42dc03b654c12458003fa55413b35b96af66513d2c2a5506012c015040412ff950424152aed9510904a0e20e92ef63a952a0432dcc6010b3003a14b14c151201211223a21231240b762f3b43b03b23ba3a413c13e0a31260ba874804e9d0f55fc2e9d0e0141a88763c5a612c182a5502010a95438042c4015080415210f2ed9520904380ab000ac1294e33630bb0bd0f02b30bf4f7367209019f8fd98948813b99c46124243fc48512e623ced94109053ee9d7652c10653218042e9d4e0142a007ece9c4c42a8ddceb42841fc48d0bd2f4cf48dc2d42dc3a8ab42e53c4d8765790ec10a953280400760fc1a80f90a323442c017f15f451f73fb0fe07d0fd0750f61a72bf1d1d42dd08601a74d92b0404f436a313f0b57a5fd3b63b41f442a0ef0f012a0f13ba0a35f91b006542180402ea54c13f60f91aa07807012e1a200b7544042dd50e010b74308066150c241e954309042ea15201da8e95b0404ea3600fcb98804cdd3b599418955b442d3ab62c2fd0b974280534bb69952411a1087542804025d50413ab38cd43f2e0a010fcb858048cc02e6088100b9850042a48fe62994a813f2eda420904dcc2a0bf661690ec10875218065d690ac10b97538049f4214c86014b0 (cond (Nat.blt j 8) 0x42c97ac90b87528042880321d501cbfed8a04888fa0de03214860162d4261690ac1215b8a016dc89c1f9ba45c52f58e5795ad0036614010cb8758041ec3fb616011fc37262800b863404a0b8321804ab5d863a0660e90ac1d86ea4b0559405bc00db95105afc59cfec1d108d9d18bd8cc2886dd6a4ffd6b43cbb698ca41b87d95b05aecadd9303b82d4c86010e9b5d983a06d7690e810cb985804adc394fc72ff6a68116b973a42b0769bf92c13b8b5d973a054bc2e5c8601d97e42b0400670e86bf0b70751aa0b66675fc3e862657c3f233e0087532042802e614e0100a97570445e90610e91623b70bb0bd953a42b042f432e54e010bd3e5012e10a9d52982c12f334e3a300f99f5f25fa06d5743ea57857c00d985407657b52c117ad95e64b07657a92c152452a6b92ea2a20b30873218042dadcf50ac13305cef87890cbfed7a072dff9ac100fe645053ef65790ac110ff8ba2616992c10b9821804dd80481805d42cc28488559cef55ad6dcf1303a50b95218042a90b149d90281d75e42b0432e60e01839520a06e35d4e810cb8308040605b42ac1e47e559d5ec32dd4e0100cb73406dd750ac10cb321806cf660a812b83ee1230ba6528041f4ddc01220b8753804dc4ffc05b45b65bc66c3c5903d94f84c44c8394f8863ba0bc3e83b216a16816c3b41ee0e6143844fb657f92c14f7377 0x614e90ac1004988ed8d4c4ef2281bc56d3ff4ed2634bf3270ba8728056c032dc8601b7da42a0403b691415bd7701b23f91b96b762d4e50feb87805ccee1b50ec1b86e94b06e1b50ac1086321805791ce1886811b40fb1ad018891e1899d85aa1a891b840ed16e6ef73c157a0660f7093640098641059e4227526d06201a811b03ad66204766a673f0ba742805bb002a1d1c15e40b9842804a5c02615181168736859543a04588ef4480cf42b40259504146c73d6780f32285fe62216313446a2b41351360a51330d97428059a438519c03b65d411e1da6e64b0769bb52c14340b4839640a056a44e42d82a02d42dc2c82a96942ac072a0bf286c85819c99e83b48897d11a97f07c72ffb668126b0cb9828042c01c003b698c100eda65044a81a4db84c4d8a61698ec100ea6430403b591412a71b642b1345a11313af0b298d753a042bc2802842a42895f0052f0e41f95eb4615ef5e55e14212fd0b8732804021cc88123d0b983280469cbf11f06c44c10a004390b21334b36655eb074788ec8d553d4bd2eca8432dd420113e0cd8194e90ac1144cc8c405ec0af1304b0b7d865a059848c579c8ddad19a42f17c55fd5f6d97692c12432e1ca010cb873804dd94d04cc32dcc2011351360cb653806df594e81cbfed6a07597a92c1002cc52264189005bb22b5bd22d0a46ef1774e34fd63f)) (cond (Nat.blt j 10) 0x40449fc7c000001bc14f93256e15e553700ba932044b9090ed909825d486010983218043a4c860147300e9834060ee94a812bf6bdfed6549044fed640904faee17592c10d2a004a54b70cb821806e3594a8100b98b8032e5ce01019e05b4a881cddf54d94d0dd14c16a89bc9c0aa888c02ea1d812a316e00a764105498029951011c5508a769ba56c100fe94507fa5502415fe4b013c229001b14bc9a07f13a54b49a8db56f59d59a598d2b4ea42dd8ca011f22741734b2174005901a94b49987e89ed58cc9d4ac9a0a8499cdac9e59cd9e59f5bb45e402d9510127130bf87c0bf03fb61e012961e94314355bf5e75e342d5364ac1d84e92b06db610e813bcb6da84a045ec5e9686db550e810cb543807553a4ac1cbfed5a0401397d4888ec7bc9c0d83fa550a414ff23c2667645634f13392fb27526d27b2ef17517017457b01d5202395341621ed4f03387654fe23b27423a33c33e13726c6667bc62c6261ba242a52f8590327a00da865047a48ad7f5794fa49a006d3f88e08bc4d48dc7ac9b14d09a99a89286f0032dd9014213fb5b12832d8c2011e6d85e94b04bb6d853a0614ea4ac10154f626c3345fe1b24f82323366242292311e55764287b452c13a12f26623363a4f226463e66400cb87404913b0cb76180432dd8a013f93f3135fe9410906e17652c11bd0cb853806db6a1681 (cond (Nat.blt j 11) 0x100a6407053e94f00290c14147d2ed0f937773926326626a6f74fbedaf43b06df68ca8101ff42b41a0bed789388e915b17f0186112226c0618c25d50a0100a754105789fac485ea0187e6627e55743a056e7326605b200ba95005d06982c100a8641050ccfdd0c42e9d4a0198ba75a043a54ca010953218054a42614860100e985405bb5ba4ca1d06814ec3363f80cb83280616e8ca8131ca10801e13f94c81eee358ca8101fb582eb5ec060c5eec376046e3ec6321a90ff4fa53e974a60b048a007eb6f47a656258ba56c1de0186e7745a200da643048f576a9060d890cb9758045a83b2e620122e2326e36bf5ee5f50ec10c973280423277cbd5a060231529001d5af01bbb5bd0ec152700da633048b800727e234b8169ddac8d5a84182e3f743f614e54fd78588d8a5fa14cce0b97528053d8a5342ae00b8754043e801d884014fa0b852180401d8c8014f666662c5c4b44ec0298c9410ec985806d7298e81343fb2d60101ee01a14a402e5d50134025d95412b4533cbeda9a055e9cf88a19d01821762060e36990424156b2780ecb858047d87e47f5ab9aa8c9d906810b973280725f50ec10ec975807b3f6a681da6f43b0471f84f001cfeda64904325d4e017b018baf2dfb5ac10fec988045b8add4eff699024175ba42a0539c9015ed6fd4b04d6394e51eb16ca75d42b045a72fb69e81 0x56fc1d94ca0101340d3c49018606315fd5e5b97d65b076e5d52417ff7fb3700ab1a42e10609d3cc18b80fa6292e52b03b587ba65a05cc03fae6201536995024100feba504df56affa9952410e63b40c9721806e5f50ac197ba42a07fb50824142a0025bf00206088009dbc0117d8fa8d8d7f1798ad01833975a64b0508418aa2a2002061940061882b418683602b1060c9984fa418a8062996c419c59c1a05a18a4a1eb0975328049a48b96d04d423e66a65f81f006a5aa0e10018600f020aa465b10b70ab33e3e75af2686257e17e92af76907917200cb98204036e5d414bf0752b16fd0b32a2fda654904036994c136b0e40b537d01fd0036e98c13ad3bf7630018390a43375fe7ba5b60609c183f4fe75d881b4eb0ea828c60711c295dd1750a8c5007321205af55cc025cc9416a885b973a05ec5dbce94eb46a40060d4394280ccd7e93e9ed990693a673e3a806d5b200b9752043b2dd60107f76e07d44e27d6282f43a07a83ae7bc06084ee96898c8187713800a974705be418a0060e04acafadf650a8100a632107fb68ca41149d4187b00da43504fc616e50e817663a46e81a01f2fb66281002ed7c1ed03b66160100b985207fb659241ed9fa4b05d81b88e91290bd000b65eb66d7236fd53f207d89fbfb69024100a6401054954fc70fd002cd7a1e90dd1dd1eb1eb802990141)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x5889ef1ee0dd939139b69be52c12110eca878048060e818b83dda8306267c061d93e1f98e8c2dd50a014a70018f11a30663f1063edda1a890b0e959c92b8e99699ed0fd0bec029d94410660eda878058f81868009864705eecdbc036a10c1ed8f94b055e4025084c10095217057dd9b4183f637423fed9519052a6d954a04c7bb40a0c75428076a1502414cc4400a51774b473ba42a04182b062a419606753ff3786654a13795793e72ee0054205040150c1410b65408050a550281738542a04dbea17652c1477c76d95b051d02ea14a010ba853805db096283f4cbed87a043fb1da01fed920904a82dd764ac1853d92b0431d48601c7ed85a0400ecb73804eb919fb2be52c12e70b7521805d7290a812b70ec753807b3f69e81004f81b41a1b2fd061f19cd8ac1837060bd2319effb6996410717e997692c1543e1dac18f85294e12782615ff22f3700eb97380402e5cc810fdebfda9a04c0feb73804ab7eca6a057908b725f50ac197ca42a05cebb2bf52c101d7c1844cc1887668060b0187100a975304bc418e85ff43f249bc021d4d012bf5f47aa5d50241dc97549048b43d4bc97a09a83adcf88d0d8cb9c888b983b25ce015bf0f10f801988182a064801826061aca0cb9728044ad3fcbbc3a5cec18e81ff4b1231150e65e994e810875328054c9906c101dccb9c00000bc12699750ec1 (cond (Nat.blt j 14) 0x5fcdeb6dd364ac1a84d92b07b63e56c10c74218042ea10e01c7ed84a056d401296fa4a47aa0615818295364ac123a7eb635007e42f11a018ee22337a063c919cfedba1491be12891a8dc41e02f41e4a2c94f84fe0ecb6180518836dd76b854a05d004902e5190196e46537776d063bd5a5bd51fcfe1b9548519cd8ddfcd90db81d41925064adbb53e402dd84813793786307a47a037337dda6f95b053d41c019df8cdcf1d364ac10b50ec74380401f16f047a3f36e04fc00ba872043b2e1e010659dd9818e85623f25ea6205c186e064803aea1e01fed954905fa9de9d78dc7aebf66c139b8c3fadda01291dc854290402ea1501b7ca85a06dfb216810ba5438072bb66281ecfd98a05ce43fb2960101b851acf91ac53b4f942e150e0157873265ce1486810018b853240f76c3e16ae4ea6be468063b83b2dda0142776ba84a05daea16813f6a150a415d5c9b91cd1cb8ff4f4114801ba07d4286b94633bc6a94e53bd5eb00873230418e84284c18b233a0ba4218054ac029508c100ba5440402ea11014fa00a8541052c402a108c1fed542905cff65508241fd9542905ce1086814a85661cfe3b2bf66c129addc9cfc02ea0c601638421a04c610828107631080406a07243ec0b73108058fc0063d469c1a8fd5a990c0ea59d92c8ea96a8fe0bfc606b1d9e0186a664061b88063fcfd819767e2 0x166800542130418670019344b746b7385747684f276e065e019e34b866e4ab73e4784690e54760bc6fefd954090405f676ba43a041a245a3061ec07644ee4677345703b27ee00b743405ced6945061e57cc1a220098c02dd4d011254b046473156d7614eb4b33ba0e11260e20730638419730754b1064ecf8d6d4b281d9fbc2cc1950c2010762ad19ce16f802dd8d01076fed4309057dae17b52c10a407500ba856041d81dc1e01e41e9ec81ec0064d56bc2b01a287e90688819b673b4e543e72b56706d06e72f469064cc1fc1f82840218c8410a10763208057c407384e243b72856406a06b53c53807c07e06307f008e019315ab0fb4a73b90095425052950e5cf02a50860100b765105c91581cd12f9298eb42d03e42d419af6f04bc105532194e94e11dc800193d1622340f74a27334bd43672353f4a53ac0b3725063dcfdc3e02d10dc19ac066b928c963762f07b0618c192d064a4ed569c8f9eadc6ef4bb00fed9507fb654a41fed9429049994e14baa1b656c15354720c3972dfa56c13b37be7ba31100193722e0f147d3af0649d1f10c1bf54e5cb52dd1fce982b43c82b8036995416fe37a7b677800dba670432dd0e0144776ba54a057d51065431805781fe83819982802e98c601431920b069b650e810089418fab6d854a0418fd57700db7640498cfd8032dd80163d6615b90b8)) (cond (Nat.blt j 16) 0x113700a98450418ec069cc19a6576308f87cd7a1d6e50e8100353c0051bd57500457c003065c400819b81e6006f46f0900975330402614dc1093e98cc346f0030688dfd0182c422006e419e87bf0c19a30699818b9006e018f8063d98e25d690ec100765370419e54f500a985a53d12a018637a5066d5dd54bd6c53dcbb92a4ff81a35068a44945a8498a063dc18f5063c418ed063adcd4fd98d52b439d8ca012ada8d943a057fddec480476ed95a054a93b03db657d0ec16cff5cec02a1063a3b67d0ec1fed940905bd9be0ca8d932a040067ac9f45813ad1fddb16a1df14993b8fd43f05843f5ce819640fe060c11a01a8f0c7321804031d4d0165b8018b6068dd1a83f5731cd94884068918a955ee068e7fb650e412bb00cb7620418ba6f4062a84bdab04c03f04a84d04b44c8027813b4e647a253fd18c194a5947675a37775214e93f00f713c0f8769064ecb801a27067c92a51ac2f471290dbb460ff069062e52e98e150a81009d99eea3650a814b70ba821804195b9ffb654241009c818a7ed9f54b059d818ae4b347d0620a5009c04cd2f90edd0b7321804d2d1c418226b4068adcf95e9db93e1380f9c3b84cc3bdd8019320a0067a4285d882c92e02d094a00c3d81815b818b04b10b85428059cc3fc18a30019384bb76c4f646f065e8506289b8aa1b652c146a060952b82e550a01 (cond (Nat.blt j 17) 0x1b5d942a0432d48601001e8ca83b650a0126e00d964104db3b5be92c1b85da4b0723b596810c854380400760733234e2061881a6700b873204eb0ed819b70075320057809993889a93ad3a80069b81b81ccd5bd067946858cc1a6a131875b94b061ee596815bf115b01a8193506af21ee50a8187b943a043013f5899fa805684b9068faa5950241965da4b05e94d843a1c86015b20c19ac20ff019647b0965a43b047c802f523533f23f0648000698819c62235b1066e45d589c1a6c1eb4311e40a87538055841a3d63e00a9877052c5e5b3067ac1aa8064a50a1282dd7692c11e206699ea9cee50a813f5001a3d0621fe1fa6a206706517053d068b41824060d9b3419e8067801926396c01aad4a600975250418e33370c036e50c122d681978001a3a1fb70bb1f1f75c1894e81821067941a2a06506aa018f767f16d60192306aa819e900a42030418c94a50622c19ba060c13f0183200db947048d018f31c8bffb6882413ac5b0065c88b616e58e815fb3e58f68ac15bac7ed96a04e00c875204f380501a321f31ef5cf694c9fe419bd06889d06a8018ef060adca97532904014c848147967566e5b692c11623418f8066c0036a60417adc7eda6a049ef2fb6a281cbeda4a0432e50a015af37f75cb42a076e7e92c10ec8758056803fb1d601ecfdb8a040247941a241e231491fac19af669 0x48d9ef20c6482c11f5007c87cc7d0006a943bc1aea0ae2a737c0ea639069847f4036e90c1066d95a8d07c067e8b4b13019b27f00e75e95ea57d06bd459c284e064b8186a6223e357e1fbedafd9b05efc4a0197106bf41b36719fcf8ee3690e81068e0f8c19fc1be133196a98ee90a81068c6db690a81b6d954a0432d88601066d8306ce400678c19b928bd59cd3380065b818280cb86280576711b2003918818c81dc1a625bf0629800e306af82889ecdc02f81b2e6ff071067bd8b41a351f1066ad4fc036a11414a5562556f56f95c41ae90751b400dba91041921062c41873060f57d4ed95c47b8036a51c100a94300616a50e8100fed93041af906bb6e3650e8164a24576e86a943a055e56a477770b853280657690e81665002ccd941a305a7565066985e48662feda549042e950a010019b37fb4b20fb1d984688006bfdbc052e2766066995c800b33605ffb86d95b04cec3b5ec800ac5a00cb8638055b18e15a83c1fca152a42c1001b49a42b8ced9b81af900b94340419dcedb066e41a6b5ff5f7067fd3e41a7e0609c182566706b9c18792f6ecbfa9b043fb21e01581abb6bd06bd019a50658d3e948c2e4c86010648aa614ca4153b942a040260c9c1067bc192715d4fe4f50c86538057cb23b65a8132e27cb8d942a040330067d42e594e010b965280594f68ac1064b84276277636))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x16dc003f8be8bddc0711c026150c1b95da4b0539d606bdd7b18e16a4192900a9855041b2d3d6d17e82d1fd93944a56adaf122019b40699848d6cf217692c10b60ec8538042d802f20f82f149606b4c1af35e8634132067f44ad694192506df01b2a3036150a010086541040361950106ab0a06dfc1a30067b96956b97d04a819ae21dd048dad8c0cb965804032e5901068f83ed6ac037219c10af476c65da4b042a11c43b194e01ecfdb6a04012b0ee2e7301841ae95be0076536042068a17b073ba4e07e60fb6ae1050f50aa004a4b98b94629f4eb06b9d6f18a002a60d413b81dcf88067f12f9f903e5ab032e58e010ec8738065b690e810a500490b84ed4b8056832e6120106b856d988848019eb0f90e806bc8eccbf84d819bf06dc129ee7690e817380cb9328052dc182b0038cec41aaa06a981b2d0639818e27246ec6e8064e97fd8818f96cd4c93fc18fc061b18e00369d141201a331af26618699398fc168dfac19a11b01b3c7eda4a046b7da85a048765064e5de7b6be56c1b7da54a0403ab6cdebb6be62c1001ab23a90f706a89bf06f5a9818be5f75ab063d0193c06a80f6f2068a2e1b692c15f75291ec1ed17f771854a92b05dc950aa42c173d1e6085431805a901a432e10e01140218c4c10cb8318047e4a431a90b0400ee3a0069e418b55ee0a65a306c8c4b84d92b041970 (cond (Nat.blt j 20) 0x49cd5956cd6c88ec1b64066f819ba5ad061a96df6a3e56c172f2f02aa23d2a123c067f4006cd8206c981962642cddd88fdae19ec4cc2f4ab49c198c294033817f06de85e983b56e906bc4ab5cfc4b41a6723e06fb17edd842f9fcca0bc2cba4c06eb44069e41a717ab00b8322043b2cca01005dc5f01b7733513b42917954ec84a88edcf9b981aee2aa069901be95f80bb0b926c3d9c81aa806ce9ba01af4417d18e94ee10a81103b2d4e0110c08186c28b2646b24019a400cc85e41b741744262d23af6e306baca9c1a615f50b812723873b06f982d89a4c63763b842a043b2d8e016f573b00b8434053a5cd9fa802e50d812bf00b9730041ba26e006bb13a5f81ab03b2c8601101861864a90b0401713fe6bd068a4186323fb6a42417266ec6a85e75bc5be064f0012e16a16f06da8ca05b083a50fd22e7316b906b849f41a3706ef17ac2b82b08fddae10e8162c5e6664069e81b2c6ba06b9b21b692c127a244801a256685b906cf818e7065dc193900eda94043b218e015b92355e2d96fa4b043b6596010019420059cbfc498c8058c1e41b212e90615f6662696cc1b3806cc85801933067a41a2b13900db9450419fc1d6f989086ac0eda428072fb69a811350fb067f18f2d0a817f987cb42a044d81aa612f44e5b90bd4a54b23b69a814a00b74802f92f84fe06be97bd8ed5068e81a30 0x529432dd82011ec061fc18a32fa068d4992a1764ac17fe2642660639b1fb55281266267fed520905ff801b34601ae06ce419756ae16614b817a0036a15417b266119b989cdcf1ab9780f22f4766a127006af81bb7066d819f2075431805fd49f802150c8127873c0ba0b82640be2f40bb2b12b41ba23700d9ce43c06cd5ebc19716ab5bd31aa98f83bffb690a416712a422b778005b01b33065bdaa56edaa025701ff222006b069c6a41b32065b9a9c4fc9a81ab806da81bb16a85ba066c09b01b2e46363b7ac06ffdbe9adc811cf89a419e62aa0076326056f1fbc9b49f89bc9b89c2db2a1681271272273274066b09d401681a93641a41a615bdc1b6b06cbc196b6a406eb9a956dc19ad13c26963806ff98848fd36a026262a061c5f8c4067949f16e89b9ce49bc9c7f654ca41271066a89aadfb2968126a006841b2c06ebc19bc065a1a844e5a916841bab6a25b4066a98d41b627a65bb7ea0678019be1fb734196d8abd6c4a981a222615b22622f500d810c86801b6706cac1bae066ec19676a01386a35a006ea9a856cc19a97a50095423041b262212657747721f967b5af5b65b5543920b0419bf066ecb9d6e0323e5af2f223f001b3833b16133d17d0b56cee04f0406ca01b2406eac19647a276a778766066e19f59f9af09848e19e55f58c44d56c1ae82801b3e0669838d8b430e11f7)) (cond (Nat.blt j 22) 0x5a88e060d052b37a428966a10182e239070f48989f818fa06ac1ef0cc0cd8c88cc8cccce01a7e08b896d4193a46a33533933a007b81c01bec1f147e1ec3ac4c6c11243060b4894cbccc41a7d7674b506dace06ae59b5ef4be85070f01aaf321da8f94b046f9bb0c0da8018322b17a26ee5f5141be36eb332239339001bea06e1ef1ec451f0f1ea1871bd6eb2c2d950e0176467e060c0abde812c81b682c1ab666a00da84105ba19f0196900da867041bbf0ba865805ae9aa4187d22706aa5ed4ca4bec484af41d59accb401ea06f947952b9ae436b8101ae606af07dc7d19f8006f90798b1e94761e473f67914182b2aa06adc4b46ddb919e01965065ec1a294ad6b8009863505ad80261894100dba80057ec182a1fd6a406b887cc4804ac01e506f8078074724a906cfc0261914106ab1981acc1c3506b881ab27e4a8d954a041bf923f6a1061b40081c2b003060069f40081c3c006e91b01b6506fa019a17bf067d5ae9aed9b81be41725ed6bd7019e35ba44bb136f323c2a0110edeb5dbd7a82dd0c6015ef5ea543921b041a3b011a4ddc6dc1b627bc065f9add9ac5bce2e941bc09f5d98192406f85ae17a819e01019f82af26f0c7543804ab71fb696811ef2fd006d11981b3f06f8819ef23c7b9065edad19a05b0b2e635bb49e9d8c1921066c57b8036a14c11819f0060c099c8f01ae8 (cond (Nat.blt j 23) 0x47ac00b92387c8d8fc87e5d23a4e7181e9cd419fc066d03bd0ccf065c94c1a9871a4070aceb8a4e506df0c06eb2df699681b7da52a04c42e064d036594e0138d0024e317a008c81d0fb47d08d4fc42d13888cc1d48c515dcc01c260708019f70619ce6a15aa5e700a6541043a0c86015b300e8734042e5cc2010ed9738052eddd801d4c08197da65a0509c5e194e902c100a6403046ac1964965a42b056b81d94860197da52a0419250089429d2d4f8079c8a019ca723060e83b660a0100a9825041a6a06fdc3b660e0106c8c1af998a543a04193a53b0e8732805da4ff108818fd06484029500c1b9da32a0419670cb921804e90ea5da86c06e003b715ab86c84fccb1b8800c6f57840081be2002139007e01bf6747ec7d964bf7711e976f6e96ea6f606a8d46aa06edc1a3b065dca72f2ba081abd0719818a7062b4183772625ae5da4bb48981af306bbc1aed6f16af0608cc90bec59c89d88c006fd47d47dc7e86e5a6dc2403b661014bd06dcd606b859d479dbd5bd1dbc2ea1d60117d0df90192006ad81af4321259c0276626106dd88ddfe0cbc1ae66a3069a81c697a8629007d87dc7c87d165d9183b650e0106bc9f80791bc5a95ca92e9b901a7e00ba86004b95bac8f1dae90a816b20e76218048d07f801ef1f206fb41c51511fc7b4eb46c524b606db0f06ae99b861e06ed6a16ee768 0x10020c18419ae003154c80141d14d4adc01477ee368ca810044c18ab0033dc1e9004714c1288010760b06d7c1841806f000d3065fc0081b740021dcf4008b064c000c1a5669b70a7820bf1e600327706036e0047531ea00407f568004062d4010191494ce4010192300307384011272e0040b606cc80194801aa30060b406cf00283c13fbb6be52c10080ee4fc4680070ed5660060ec4faedaf54b040141c7b005072980141b7500806e3750072626f700626153b0052603230070678001819f500506a880147d00101a2e00307198009bb40242f08ec1841f53a8fd47f01f08f5ce1aa41c2e070a019ff066dc18b7061bca0f243649c065d58982e9c860100a9727041935096ed7b41b2f064e419a143a6cefcf91c1f37a5)))))

theorem ok : empty (outer blk 24 700 25 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_case2Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 24 700 25 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v582 : CC8.value h 582 = h 2 4 6 := CC8.value_turn h 2 4 6
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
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
        exists_eq_left, v582, v2748]
      cases h 2 4 6 <;> cases h 10 11 12 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v582]
      cases h 2 4 6 <;> decide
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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,false),(3038,false)],[(3021,false)],[(564,false)],[(3038,false),(18,false)],[(3038,true)],[(582,false),(2748,false)],[(582,false)],[(2748,true)]]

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
  (cond (Nat.blt j 14) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x10be0cba4380400bc0fcba280400ba0cba7280400b80cba6280400b60cba5280400b40cba4280400b20cba3280400b00cba7180400ae0cba5180400ac0cba3180400aa0cba2180400a80cba60804012a00fedb404006012800edcb50400a200dcba00400a000cba9404012200edb84040600372e1c101600dcb8504007800cba8604007600cba8404007400cba82040380372ddc1001c0032e9d01001dc02e61cc1001d402e61c41001cc02a61d41001c402a61cc100000027c100dcb6704006300cba6604006100cba64040340366184100b00a98650402c02a5d84101600c87630405002e1d84101200a876104041c009876504039a00987630400b300edb5404034032e958100b00cba54040480261d5410040087655040000000f04021d94c10000003fc100cba46040200261d1c10060098745040100261d0c100000007c1009873704006700d642504006500a642504006300a642104006100964250407c025908c101d00864230406c019509c101900654220402c0358c9410090065322040400210c84100e00743250403001d0c84100a340190c8410080054325040180150c841007006421304000000af04010c84c10000003bc10064203040440288414100f0062105040340188404100b0052105040240148404100700421030401400c840c1003003210104000000cf0400002fc1 (cond (Nat.blt j 2) 0x1da62109040277ba621090402751e09862109040273fe52109040271fd5210904026fed5210904026ddb5210904026bf952109040269e952109040267d952109040265b9521090402639852109040261f65210904023fd65210904023da65210904023ba942109040239227f642109040237225d642109040235223a64210904023365421090402311fc64321090402300fedba80401aa0fecba804022c0fedb980401230edca980402280edba980401a20fcba980401a00ecba980402220fedb880400f90edca880401fe0edba880401780fcba880401760ecba880400f10edc9880401f60edb9880400ed0fedc780401f20fedb780400e90edca780401ee0edba780401680fcba780401660ecba780401e80edb9780400bf0edc8780401e40edb87804013e0cba8780400b90fedc680401be0fedb680401380fcba680401360cba8680401b80fedb580400af0edc9580401b40edb95804012e0cba95804012c0cba8580401ae0edb7580401280cba7580401260cba6580401a80fedb480401a60edba480401200fcba480400fe0ecba480400790edc9480400fa0cba94804017c0edb8480400f60cba8480401780edb7480400f20cba7480400f00cba6480400ee0cba5480401700edb8380400ea0cba83804016c0edb7380400e60cba7380400e40cba6380400e20cba5380401640edb438040 0x1b987659040331a9875490402f4a986549040321db876290402ff32ba9876290402bcdcb95290402fb32798765290402b8dcb9429040323a987429040369fed6429040367eda6429040365dba6429040363db96429040361ed8642904033fdc8642904033ddb8642904033bba864290403392b6a9864290403372e32ef98764290402eda987329040327fed6329040325eda6329040323dba6329040321db963290402ffed863290402fddc863290402fbdb863290402f9ba863290402f72a0a9863290402f52ad2b998763290402fceda43290402fadca43290402f8dba43290402f6db943290402f4db843290402f2a9843290402f0db743290402eeda743290402eca9743290402ea2a598743290402e8fd643290402e6ed643290402e4db643290402e2da643290402e0ba643290402bed9643290402bca9643290402ba23a98643290402b8fd543290402b6db543290402b4da543290402b2f9543290402b0d9543290402aea9543290402aca8543290402aaf6543290402a8d6543290402a6a65432904023323fa9876090401f0dcb950904022f23b9876509040239987520904027c65432090402affed21090402adfda21090402abeda21090402a9dba21090402a7fd921090402a5ed921090402a3db921090402a1fd6210904027fed6210904027ddc6210904027bdb62109040279)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x14aa43b862a0404a843b952a0404a643b852a0404a4943a62b0404a2843a62b0404a0743a62b04047e543a62b04047c843a52b04047a43a762a04046f63a852a04047643a752a04047443a652a04042142d876952b04042b875952b040429874952b04046f3ec864952b040425873952b04043f3e8863952b040466843952b040464743952b040462643952b0404633e0864942b04043e643852b04043c543762b0403f5987a21b0403f3873951b0403f1873921b0403b4863921b0403ed879631a0403eb879431a0403e9879521a0403e7879421a04043f521a60b04043d421a60b04043b21a650a0403a4862950b040425642950b040435821950b040433621950b0403fc432760b04042f521760b04042d421760b0403f6432650b0404293f7421650b0404273e9321650b040425521640b040423521630b040421521620b04036cfec976904036afdb9769040375334dcb8769040373dba876904037137ddc9876904036f37bdb9876904036d379da9876904036b377ca98769040328fdcb959040326dcb9659040324dcb8659040322dcb7659040334fd97659040332ed97659040330db9765904032eba97659040339ed87659040337dc87659040335db87659040333ca87659040331ba8765904032f33bf98765904032d339e98765904032b337d987659040329335c987659040327333 0x1b97ed6b04056dc87ed6b04056b577987ed6b0405f0caedb6a0405eec8edb6a0405eca8edb6a04056387eda6a040534b97da6b04053fb87da6b04053d569987da6b04053b567987cb6b040539565987ca6b04053a52898cba6a04053853587cba6a04053387cb96a04053187ca96a04052f53b987ba6b04052d539987a76b04052b876ed5b0405b0c9edb5a0405ae76edb5a0404e4cb8d95b0404e2cb7d95b040521876d95b0404becb7d65b040529987d65b0404fb876cb5b0404fc98cba5a0404fa76cba5a040521987ba5b0404f3876b95b0404f1876a95b0404fb987a65b0404ed4f9876985b040572c8edb4a0404a8cb7d64b0404a6cb5d64b0404a4cb8d54b0404a2cbd974a0404a0cbd874a04047ecbd964a04047ccbd864a0401f9bad764a0404bc98cba4a0404ba95cba4a0404b875cba4a0404bf987a64b0404bd987a54b0404b294cba3a040221a4b763a0404b7987a63b0404b5987a53b0404b3879643a0404b1879543a0404f7b64ed2b0404f5b64da2b0404f0b43da2b0404ee943da2b0404ec643da2b0404eaa43d62b040436cb8d52b040434cb6d52b0404e7c64d52b0404e5b64d52b0404e3a64d52b0404e1964d52b0404bca43d52b0404ba943d52b04046a54cba2a0404b964cb52a040463876b92b0404b2743b62b04043f876b52b0404b1a64b52b0404ac643b52b040) (cond (Nat.blt j 6) 0x1550e90c5942c123fd84e52b042dcc4201b7d843a04000a87120432e1c6012ed5ab019e9c65482812610b8710804033936f0076535058e8bc01bfb654ca410076545058d3b6550a4146f501ad4a54d4bf57d800001fc106847c4aa610d81fb6ea54a413f712574a953a042a550e014b900a8732076ea1964122d201d10c5482c10a86438041d8c42010c7310804c948af1f618e810cb863804bfcb00ca1c47047e07643180431d0c601074310804dff1f61928106a0a8631804ccccbd1140338322590f11a9390029d8d0165a6c2dca3b52e92b92af26161c241a432e1d201cbfed8a04aa6eb61d2811205261b81e000d952504ffc19cf8418818c32d0c6010a7310806d361ce811f800be4cbc2bc00000fc12ae2e03ac5b948dc8029d8c814f92d0c50fd1beddb656c1b86d95b0530cb76380432e192012211b30a65208072ffb5e81cbfe98a054b13e120f8fe95209075dba56c100c8cbb509d3dd2cd1ed1ad0ed0c4ca48f400001bc15ad3a02b42a4dba7659048ac3fb662010a7631804029d91010a76438049ac29d08601360bad974a06eb6192811c29ae9b656c10fed8780429948601d86e95b06eb654a813bf0060a87438046b4efc7436521a04c59482810a4310804032317f0a7430807b6548241436520a0405fecaedb8a0405fcc9edb7a04057657f98cba7a040564c97ed6b040562 0x15e566752f1266370cb9528043e4d99453836455980198bd82d05d1b5cf81843eb95d64b0419db98a653a04789b3f498a631a0578c32e6120142e3b05265644302a00cb74180402e989414bc065417620a052a50dd88681095410804210c4201754a21b07b58c4241531620b0432dd5201087531806dd758ec1003a13f4ccc3d189432e616013340feda980549402ea604162c48b88280580f8a61698ec10cb983804eaa62990e814f10853218040254c94100eda6505090eeda6549046a47956ac32e606013784ee52c5421d0c601591f662988681543621b04c0875438050c5882c13c254c42010cb7538054dd88681013a4bfc3817c432e60a010b3000005f05a950e538d484019484c14b44b22f02ec2e256817c0fed658076e988241dba640906629d4a8146e1b4ba7d65b059cd7e55dc32dd4a01236b75d64b0432dd0e01087542806dd358ac14b4087421804063137c07b4b64e452652806963d0097653050bc198ccccc4c8cca42c76ea596412ba6780b15b056e00ed9530403b6554100a97120402a5d08163d789989908f82e1d0e0169ad7b6544241589e91b8035509411e51e32c32e1ce010cb843806e1354ac10a8421806ea3552c14f687a964a048fe1e990e810cb643804032990c15ed015a4aa41f53856e4b9c1ac1e859c02ea1d410b864380403fa55410b84218042e10c601))) (cond (Nat.blt j 10) (cond (Nat.blt j 8) 0x117147c5a63bc0ad6b81603be0ac0e05b0142cc3fb592010e1b8fed6a047b07a95e13c83ee1ce0117c2ca8c4c405a20e91796aa7d00075436042214b40732b95d62b0432e54e01953d62b0657590e810753218055d400e1215e8ec05c5a881fc594285ab02d1691db01d508601ed6542906a6150a410c2a42a87fee1f596c116f0e7124276002bda0a54e50087544048a8046b298a58d5aac4f95ccea45a99ec1a91dc1e02881e9a94eac1e4fe5ac42b59d43fae620157c5ac007643004021d0cc100a7431051e4b9401950dc11314680cb9748046ce997692c11a23fe4344feeda6209048849061066401a0c941a81ac1b01b41b800a256a3a016167206f0610730a366c0feba98044d0fbd2ec28c4a95956f402e9d941ba7ed6b04fef6e995241070107f11d911b6e9d4a411c818d8cbfcb24a30181b893c4d38007c56437a13b66c0696c1b41f44bc1ad9d8df01a8fa92d81f95815b96e0cb03a86a8fd81c41ba616992c147300d654504c0a2ba7d64b06629d528198a742a06629d0e812f833c98a543a042150c6010854218076e950a4155add39832d50e01b54d62b04012253736d12e63f70dbdd561799a41bcbfc2f45f4ffdf0603e90615310620710651ed08752180418d19832e6020198a640a048997b14c15b99b16d066001d509810874208041d00190804106706e753a62b0405af (cond (Nat.blt j 9) 0x117373e6661af7e266a066db9542904c84036e55415605764221e35e63a81fda7cb54a058ed1cc59c3d8ebc5c4ecee3659281fed965904ff4ea429cc82011be0cb9648056e54dc7ac036e194152c77dfdb865904036e54c100cb9740479802dd94c117c3e07224644701ee456c96c2e1bb56c1b96ed5b0403f655410feb87807adbf56c126132d4a81a84b52b043b210e010ca843807b3f66281caeb98a043fb29e01004f47a8cb54a0723ad92812092804a84be1a81be1737a653c3e862e6f243472262a136b94d52b044e29ee50e811380c8421804bff2a3552c1c8ed94a043b2a1e010fec87807b3f6ea81011fc5a9d81db2e56813031d90e014f70065432046a94806a004b15f35b517a4421b11a66f11a8009182e1d520162b3c95b73ed1a21ae0f13ef0be26d6bf0bd6e900a654505498032e550113b5ab07d37176d5368ac15340046272c55bd423b87d95b046a4395ae98b13e832e55201011c9890800db951056bcf956ad6e401d95001007654704000013c11a306369ba90c8f902cd0b1ad18b02c9af850b50b13c7c90f91d19909f82da5d6992c10b30bb5a50097532042d41ed4f039c3842f84016a4efd6956cd78c3c05d06810bcf842c1ac42bdaec2c82b8181b858a57110a432e1d6011ee43a0b547066027a0b20b00b85a24b80b30ea0be07953a0e50bf0bc08531080400ed 0x4056957f5256bd2340619c29f6e54824100b952504e948e98b48f119c00ec5664fa00dba8307b6be62c1060948d8198c8845be583dd90e0176fd95a0405610e75773237a552922c060880219500107a00a8642042e150e0100a854005ccdcd43b69520127a00a765104fec02e9d50100da75405d84036e9d4100dca77049d2eb655281261c76d95b07fb6196415b62610ec76380761be56c1cbed87a07b3f61e8166c014bc2d41813ada8c1d8c947f12dc18295a9423060cc8a49a42cd4dba8329069dae56c14cbe5572d26bfed94290402a5cc8173972d7f87ff00a863004f998c05ba5d92b06e9364ac143a521a05cbc00ac53c5e84003b649414255bf1faba8d21b060c6482c1431920b0402a0c401bad943a05ce804ff0a540036ea1417bf22a4ac1e97fc1ff22c7e75783e60764308048dc28439d90e0100a765305db2e168176ed95a076e150a411ffb6482410a854380550e482c1843920b06e36552811a3007dae1764ac1ba8d95b048b8eb1bc804b77b05691fd4ff1fb1ed6c33bd5f1fd95209048cc8d07a8017d0a84318045f48c579004eb7a0071171671763204801b57bcee45ecef4c3528eebb66281395f90a87acec0895d919b095e65641791b57e820ca15a117ab2866660feba78046effae5964100a86440432a192011786951776d75be652013edde81ad395cf4032e6101)) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x10a8742804c9dedc18eb1fc2f94ad7a70a873180692e1ce81317620a04c9c0061d05959cd3fd3060bc18a053d00ba86305298ac92c12814b15d8991f90b8c3f2d0e0152d3660a81581b84a03fbfb6542416b3b4d962a053b90993c002ea08c11f243a821a04991f811faeb6592812f27334800fdb4d952a05185eec05ea13a27d062d8ea9ae80214c9410608d99d3cd3d418746b56b137506e37172fa7b853a0518029cc86017b773b852a05eb818242bb07c2bd07e15bb02801f7b63e56c13b5b4d852a0432d0860101580186decbf98b041f03b2d0e010793b0004bc191fb41940372a1c1534061a49e98f13a15815c17589f05526cbfd98a0597256e3a7b864a043e4b843b21d20146b5ef6a70cba8012a5a44d4f01865276482fd82780be0a75325606f856c209a0a94ac97b96d0a8854aa2e90b90a74318049f89fd78c031d91012e8a7cb84a05a0f612450012606184e2ae00b8653042894b4a803f2e1e010ecb878049bc9c54d7b7f662810ed864804036e19c15ea242d4e62e4ba0b422c0fd984805456167b46743f2290ad2b484b952a072dbf56c1cb9fd5b069f2d92810ab0eaecbfd5b0400f957300fed9304d0757b652452a061b17b15b10eb6ea10a4126b2ab0f56732a7dca765905dc1bc09872fb662812671c3cbb2ff66c10e3caed98a05db2a16810bedba8529050e148681 0x112d5ff018e06f97a0dc9dd17d1eb16f98817990a0e917f802e548c10f01ac0cb9738069db2d6c1332d7b4ac16286ee4700096432042a1cc2010710cb943805ce590681b94d21b04b739410a0405e97a15b31ff0cb9718057d03fb2a2011a05bba7cb96a057f98d14b1d258c6810a871080401d04081719430a050594828166300964120432e50601018e18886a115be7765a82eb064916e96f17a818b3062b4cb0c88ce8cede13d00a9636041fd38d9ad13220b55e34a13f14a56e75e7db95329042e7f6e54a410ecb97804d90d942a4c42013234fb203fb262010feca4806932e4e81a4c953a06e4f486c16b2c95ed2b040ecfdb8a07fb2d4a410ec873804eec01786285f25aa5ae5ba12f060f95815f895b81c4fed95290428dee5dc5cb4394ca4ca8caccd81bd8ec406d0ecb7480458d5c048d098cd8cdc05ef625114f4183f5b7062b82a8eb5ecddac532732832933406d63900b874205f80be4bed090eb8cd42dd486013336a3017b03060f0f89bc996ee4e20a73aa326768a76b85b040060e818ab56835699cf99f94a96c92c8af8309e2ef54cbcc00187e16f060e418aa567312c4af52ec183557557b67d5295a126f3ed12b07b7697250643244af32d0654b913c3e956b0018a95664b400b8634052a418375795355a312400b8430051c11c92d1ae99e018af0a76218053d402a1d081) (cond (Nat.blt j 13) 0x5981fe18a8196566a06e0a60a70b146c070060a1ff8537867c0c021d8c0113b00de83b218e0167b0ad0018280cdc87fc88406e91920609c2b98edfcd89599c19606f93ad1479896650691380a128f902882b01f8ded19c1acf9418237f90cdf772a196413701fd1ff01ab5aac2a43b21920101bd5b94196408e0608c2a9cbd6ec193c46b0c18210ff1b51fd32d12e1ad00d060882a5cb96e9988193b39bd0ea03a86b95b051a46cdffcde8cace9419626e377b1ab10ef83c41e1fd45b401fe31bc9ed0b6347ec5fe6306601bfdb95219058f41844c029c019484813bb2683e1075186e9a80412a1eb07c06a0623bc0633bd37273007d6e007f0a8740805d24c42810032a1c6010d5d1af0ee0db806eb7f962d7e56296396656e70684211e61f11252c6b032a1d2016a26ba0c8631804daced4033b6204607ba33c019b47cda8d8a5f84ce0196b064b8d9ce9c7c51122346d06ad8cee5754ac112507c25ee17f8a1244aa2ccfd9a0d8432190e010929d8fc01f00cb963804fe47a721bb56c1c8ed96a0403b54941963d21b05bfc006494cc4cc90d9fb032a1ce013350fb0ca863804066132c064fccb802ea54c11344327bc7e80fb0b80f6762fd95429043daa2e552811b0018f478cddc1b17e5ec57d4032ea00114bad1e18c021b10f006c1a30f71307b8018ec2dd90e015ba37400cba70050 0x15ae0fb7a062c6a823006077ecb9ed5b04df403fb54c1067b847343eb6780639018b883b962a0402e610815fe5b63211fd01ded89cde5f5b90f63b466f6af0a97438050a819ad0d6d0186c1fa00197a6a1060e4891d5b70f46ad36b6819ac5b55b3310a9f84366170183516967787b964a050a00065e15adb5b5066903c92e4b30d5ab67f060dd9a5ddd88cda439889cf4056754275a94cff8186716f060f41907f4dd430ef234232c84d52b045bdee8077562137367d060d599c3903c1aa59bc7d47dc5b80774620616a07e8dc96c019a70ef1e31381f200197467b060cdba5dcd884d94eb0186f0619c182b065c0d98fd4dcd1062fc3a1d0e01087321805cea58a81474b96d52b05ed40065bd23c19a15a85aa5ac065ec3a52c0026148c10cb85280402e1944157f673060ad8f4cf4e90c9401d0c4811eb1f0242e47ebfb2d9641fdb965905af8036e5941723a8cb64a061f2d92817fb0c8731805166287a963a05feccd8062a16a2e592817fd002ec45783a4064ed8b19a0182063227e00b974207fb2e56410bb002e1995ff58bd8f59c5c4047232da3aa0e6ecaf98b051e03b29d2011ee459b41c523ec0aa0b40a607301a99af0d64182e0b53710669019673a03e022a1ac1ad0d1d8e17a229060b04a8de818221396a01611b50681b976837e0b9543805694de0de806a46ba3be37e2d70b3)))) (cond (Nat.blt j 21) (cond (Nat.blt j 17) (cond (Nat.blt j 15) 0x10639418a913300a98420419ed52e3e347262adba95090402a590810ca964804fb41939064b4192fca9ed5b04ef0021d0d813e274a962a041b58999b0e911ecfd0182e087310806e9b54ac173a621a0400679cae01b819f31615280aa07a07b07c6ee06299ae1f999c9ba9be8ee1b9019dab9d0a00633673242747a26206224765f846d08f90a90188798998a9c6f06f8006799cc4adcb8df959c42a5b8dbb418a56b73b70666ad3236214755f746c00a7544047d81f9e801844fd7f10a002ea19c17a306b26e067c14941dc1e01e57dc9a470661b9a86fd5b04d07e0fa8718043faa1e012ac632ea6fd5b041827c8ea64a049e8a980066f8abc2857c498daecfd9b94187d00dba9104eb9d4c9a803b6a5410eda8780419e7066b47cda88ced7d03b610e0100da84705aa83e4181ee1988e15ff18a83f43aa1c6013e9a86ed5b07fb548241015e03290c60119cf588c0250c4810f70cb931805c64c8281b93d52b0400eaa8cb94a055cc3bf2bb65281009f419ac6a906f6b3061ad9f4df4c6732e95e743b00db963048e038522357aa6366be43b3b47f27ee2662720c9c039a1f2e528156f275273017f1ce5086810ec00731020400696ad3265bf061959dc3f2e5e01066c43fd399865a7a46306b800a9841048909842a50860143343a263a7cb94a045e499c5ddf94027267e2018280645be (cond (Nat.blt j 16) 0x72fb65a811ec001a3a7a50664bf060e5b9d0ad1c8192d063c55dd0b12ec1adc066c419a56b7069edaed60e900a732104d5327760c02990c812019ab001a377a232846d06a80192a574067d018818f246f063b9473e063d818d0a10a597764c6c50c5cc121782d4d01affb550a41063bd4c48b14bddcdca52ed2dc19a127747b0f9061e4285ce548681649520a041acc6990281471066e2eb550e81001a6e8f54ac1ba4d52b041a019b406631a420a040778068b4bf8906391194192056a7993fe3ff3c1a6e6ae7204b24ae065e09b9cd018ec071feda9590419e9063843bd8fc4b41a381a50e80c87308044bf23b69a81063739520a041d329b54ac15e70ca64380400e817d52117f010f418bc063e158bf6ea56410e76374036190e01124423760067cd3f109018f200dc8670435bf5bd4e930bb7b3f6da81001a2076b7a12f1062dd0e018f353d44c4653f13f20a96438041a62dba9429061ea50e81431950b050f09b148c2fd0e54868106188fedce1c8818ba73a062d018b618ab58b83f01a27060faea7f56c11f0ed9fd5b043efb3ee9a811f00ec64380578000b9629090d41a2242e1220e9533063a40776429069882e0ea85bdfd01a2142d67e0c4854c14c8fbd18418e862a068ac3a0a8c2869ee54e81062ec0067ccb902d98c1fc99f90adb99c98f9000000bc10793019af064b418ed 0x55c80081ab20062432e19601006066e801419ef004067e800c1a6d00c064f0040476b0114dee80401af5010064e803c193d00e066b803419e100c068e80316a402dda0029da4025ed0021fb401c187e006069a40141a6a004069d000d18800d3f80093c407e706aa0187b7a3729064ec7d84fdacdabd2fc2a0bb002190c014ba5a20a60627780b84b806588b6b062223606afa9ed90e811418e1219ad8dccfc1d0956353f0ea8438042e4d8c3b059dcf8193eeafdc6a069f190e8163201f85df419350a2197f5ed41ab975dcc4e5aa52d52ec7c1b9c1f05c12961ee50e81a8cb96a05ea407be1ed1366aa4b6682c1dc01fcb8d5e93e0b91a992c81a7f062e818b8062d99902f43a990e010b20b300d89876e1346a407d4b0069eda807adde01a7d46b1fb34c0fa873805da42e82b819b500b9832044062c82ea0e548681317520a04c01edccf537694a812f67f0784ab069e07fea8659043fa9ce011f4771064a41d4bf13bc40c1aab62b6eba7ed96a047e80069a01d1dbc19277390619dbcd0e4a1a172f1a317e32d0e1001a677e807312a67a4a639d903aa1ce0152f6234675ff1e046073f066ac02a1cd011ef37e4f467676c064901c0bdd9f12a01a3f73067273643647d83b621a05ced886810a83108043b2dce011ed317420a0450620b9643806ea588241725739621a045cc032d5fd6b9)) (cond (Nat.blt j 19) (cond (Nat.blt j 18) 0x41aae3a0002b42a02d82e02f82b8753344806cf09281b602e0e94868107206dd1b06e92e9758ec177b542760b0402950c014a312506aa4260c420106ae849c4a000a70a30a84252c3b54860106cd4036d48c10cb5218041b37ba5d52b040294848106ad8032e150106706da59d402e150c147cbad542a0419a7ed5f64b04007d0ac0a80780ae07e06306d9419a17af669401bb7066adec53dc1b7b541760b047dba7549051c5d00a7522051cc1aa20983218048066a4ca950681bad643a041aa3001d82882841ddea0197a068b9ec93a9088325d4a010d97528041ae2069816f13ac029d5041066f53aee97592c16d6e01a7ac75d64b049b9dcc3b1d4a01fdba60905a001e41b81fc1f4fb01bdb065c81a267aa4e26767acdba6309059f5eb53818e5dfc196d6c1b770054212053a0365086010c9421804014c84811a5007542504025d08c100d9744040325d1010075325052b418f46f2068d0036e94c1dbaf65b07b6bd96c1092dc1aaf1806c1c60e9d4a8198a753a04260c820101c00d6521041a330689d68e9cf58ac16e60669327b69e814b200dc977048d4cc74d52b07b3f6de810ec74380407c1954658541801938067b1dd129daf07f1dc12a18f1d98035948c1064e6529d4a8194b752a052b529d7b65d298ac1067f15e1af0197a0c97438052a325354ac1b74d52b043b250e01 0x106bfdf6fb578066c43b818021d50601068f1ce16a81c2e070d36e94ca41070dc2d402a0c8c142e8f58ac12419bdba3d21b0402a0c4c10e98318041d02859e19c01b55fb6e9cca41541620b04cfd3f42610420184a731a0400f91251240fd00ed62504e672cb7ed6b059bd4e046a16693b2dbb4ac1576066753b62b0590048d4f4186a493515004b84883ec3f83e04b03fd4f0186906bb4d6e9566065fc2f0e301aeb06cbc0294c48106307583a421a04900ba84604192eba4d62b0402e90dc100b8433060e90c68153e066e32fb596816656636e632d528120928b003e11c43f04884903b43d00299504106b80029950c16bd53a06c8d806a530060f41ae10af065cc2c42c0321d52016fa56cbada65a0402a1504106bb8e0ec98380403260c81ecfdb9a043fb20e01638c8eda7a0418e51019b15365314ab4fca74d63b06129d4e8106acd4f400e00e10f777083a621a0432610e010669a61298ac1725437c8eda4a0400ea0ec0e20bb43f06b84182b6296e306a8f6e9d0a415366ec00a743205dd4250c42014ef7f03b006fc019a8ba5d62b05d9ffb5882410e98438058ac00e90bb0b4006543505950c42414ee00a4312054a818eb76100843120490c9831805adc00b40ae0e50b50a260f06d8c036d94413d006d99100ba65105d899f92cc029d48c100d75230444a7bad754a042610c601) (cond (Nat.blt j 20) 0x563c3c81a30068a8187a060e01b627760087546041f02e8029d5001069cbf6e98a415fa5b60669c036e98c10a157c5ee068f9edbfb698a410874108041bf26ec00eda94065d2886c15b906bb01b019819bc16b5b55b85baa975329076dd4ca41dc7532904325d52016e40ec754804de85a001792372950a41070b0c0fd5438055e01c2900fdb5107f6d50a41b5fdb4a04036d5041006906986803885d93cc5f85c0035950c106a881c7a06d91df8036e95410675ef00db54304e0618801d509c10ff0e956b1ed0ed54380418a200a7436041ba100ed65404998029cc481102c42c81a2f3a6547621a043960e950681005942fcc69482810e2005c45cd3985a458d0dd88281431760b042ac2fc1b81b0016c4e3176166174071ac1b3565ddc48c036a5581069c9db97801d01d9cc01cc1b325d6b41d42b019e606fa7b67d96c11221235525b900a7533041bb006cb9aa95e8c065f027ee068a96d56a95e15d4016217016d06aac036e99415a60874308056e169d50d882c1068901a2812f0ed9748044bc4983c74d62b056dc4a1a8849cce404b913d0a0067eda94ce3b2ff5ac1ec7fd6b05d32d8a81124004f01d1590032610810ec984804021d0c01062801a819720fec848041ac016313613313b16112c5290f5009843605ee419f95a457e321294c68130012a4ad13013e138160129 0x48a07d87e07f88a81a01901941cae7e55b94c4a4e55e95dfc1fc0321950106d901ca97725f63e544957b109f0ff97570060b818ea214b81aac0a0b9fda6a0403ee5501015cc88489bfb68824106aaa5c6882c106394321c4201007c07c48807b88887c8181ef44841dc1ca25ef2ddf41b3d28036e55c1573072956c036150e0100d865405dd01b6a27adc65429049da6542907b23f56c12818bd06a8c1a7f060ffb3f69a812803b19501007947a07d87b47dd5987ac7e47a5ed154d4dba652905dcc1b332eaed9fa6b0550f606c071dd791db01c7b5a60c8543804800da9510723b656810ec8718054e818b4069e818360ec543807b3f6d681ecfda5a055881a73007bc7b46fcd0d89dea880eefdba5490401e21e81e11bdfdba769041b71a97542905d5298ac10cb9758052063f1d901b24007946f07a079aa5950a410cb965805dede841b21fa65429076e7e9ac1007846ac6ec6d478d4c06cc806b801cb8068e01a32062881a30068981b6a77e28035d508100d9542049958b02060f832801be1b81b0061fc1a3306dfc1add0689401a71b752c1af1bd1b01bf1ba068d01b66066b9ef8977a061f82fc1a2e0f6060f01a261c1a78621280369d5c10ee5f5cbeda7a05bd15b978c1af6076067b019e60705bf1755e25e430d38f6f240ea45dc01a41b41ba1ac5291b21bc1b7072c403595041))) (cond (Nat.blt j 24) (cond (Nat.blt j 22) 0x59a315358ac17fa0a84650a90098c9a89b49a48f57949e09a02d81bdac01a1fb5006cc42bc1bfd12806cb4806fec92a55298ac10c9543805724a2c1d77fecb769045906a4463e661a54d62b041825c9eda5a050fc026c23d2675bf27023c26206dbc2c01a5aa8190189f9ca06cac2a41bf71a2075cc698912206c9dd52d8ac106fd0036e9c41feda76905000cb85206152d8ac10985438042150c2010611f3065b01f46cc3cc6bc1c3a17e7fc13d175009a88d08e98c85ec6c81c3913f161009908e56d88fc9a4984a65ef82cc29c181a841fc1ec1d3e246f930a007299e802d01ba200c9852042d6a614ca410ed9758057947f9a8b71d50a416a00ec753804325d4e01db75429047e47f10b8023926123122b07f5d98586790e54c1be6385c41c2c62962d1a90e6009808c08a08e107b5074d41f976781e845200ca851041a832950e015ed4d8a81af76a0070f41c291c1be300a751204b16d126517620a059e032144201098531806169cc681211858e4f008816948e08b08a01d818d79d988197321eb4288d0a33d9c01a86b769d50a4176e13e0ec9858043fb2160113a008908b07f01bb900a75320458d9be169d0e815b1008c47e48948848a41d2606f219a46e401d4c841067e401d508c1067880321d5010c8743804d9585bc854a62b058d9e9c1ae566e62c43405431080402271fa1f9 (cond (Nat.blt j 23) 0x41cbe072d81caa0a32350ad067814c5d82c1098521804292169d0a810ab066fc19bb06b9c5985062bc606afc6ac7d61690c681072f120a051a320a047b85fc062630aa89f8aa4a855a41bb2069b8255086017237f71a795cb74a0479c3a614e0106b8429402b31c82a12af2b527f2a57ec060a19d418706ed22a0985428041a99f99fc186598ca75a04010c404113c06eac19b5230ca7d64b048959e60e9d0a8122706ebc8a08a41cab0020768802ac2a02a827827e06eac1da70ec0a56e60a01f407e0608cc12e9b58ac15c3902550c601070c44d891bc1bd223071ec5c068c5c4bec1cad009d0aac9ec9cca8c907b060801da00e90a26e323307c15f888805d031ad63a0a06776ed072a92cc1bc1cc1c026144201009e89b97d8a849e439c281b8437e05390681d9cde060e8e675178068f86f456e231a540a048841ca900a9c9fd7d050680770e507e6bf0b9060636671107885e4c61502817e3547620a046e4027e2a4274084b81d1fe41a3d0e207b6bc0766b366c6bd1b46e6070a42ec027e27326e275274064581cdfe04cc1cea073dc3841e9aec2e5b06ce01b3c06cd974cd754c62b057340325d501286101b3206cc1ee91b44dc4e1532d8a8100ec754042b8026926e2700bc06e7f3581b372036550e010746b512d06cc8d7904521a632dd68106ed4037255c100cb7540599c50ac 0x1a64310904195fc418e4233064c048402fe2f40773242fd67131b9c1bff6b106aa41abd061e43dc321d4e010660c853180661690ec11c1d6d0098545041b29149431a20b07690c424147b77b00da64704186006498dc03e402ec06f2fc06b8cbd4bc01bf76a906a841ab5061c43b21d601061d81c367bc6c1b34064a8032191010618cdb52d83d402ed2e12f96662f42ef2ec2e92f16dc8c2c960e4061d01ab206ba058c18f05c18f8181aaed643109041b2b060c5cb403f6994106c9bb3f6a6812a10e20c94318041832065b10b5cdd3f400662e82f42bc2ef2e46616fe061bc1ae3063cd6441aad481bf33ff063ac03261501a853109043254c60113b068b01c6e075d5ca42f02a8b7260e50e095b743a05ca5ad418b1732072dc1c75973a62b069d7592c111cc6982c126efeda609047c47cc2e006380c973180432dcc6017fe0608adcf58ac11fc00aecb9cb84add8d0afdbc4186206ad818e61310688890b20a0171081ca2065881af41307291321ec4ef0b33ff1ee00ae8b98aecab8af8ad8abd8cc80c9851804b6ef061801ab40639032614e01069f616990e8106f88fb819fe0ae07c00dba73043dc6ac1d079c2a82b93a9c90193b0c84318047bf23b59281063c47d002bd44aa0afcae522b02a42a72b762c2af067e018327f6070e99fc1a7856f061e818b66f72342c785a8876a423d)) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x106c981b3c2ee064a019647a539de832614a017761251370c985080429c1aa6270137081c2407989daded84e04fc1f89c803680bc33333236a36533a35ca819257a206c8c19610678e16988281275079b09db6e9842411c032a5c410dcb1d0e986c1073ac4e81e49b4032d33f6b23350aa00ca744041a670ca421805a982909c49dc197423a074c806af33c32a3322f9061ec1d49d81ce77270a706996169086816a423826f074c0197200ceccd8cf82c853600b333a330720063edde01c791ad06be5aec3ecbe0afce2be074ac1f4214c820172229ca81e3b06989e84b724075f01ce473507277a0fc0fd7a62f62f952b0040b0134003079a00081e69002b42b8cec1f4f008543405c9402150901070d037690085320041c3721d9c033132d3320aa3353370a93272dc881c326a7063c9dbc1c30079071c1ac881a40f22ef2b614ad41d220854208041e32073cdde01a3953a742a05be81d72072e9cac1a1cf1dc03c83cd4c6982c177b2eb2b52ee52000ccc294bf4299bf20e950a810c9832804067d320070ac1ced17a0709c197b6bd92c106888036e90c10749c02fd0a02f832732d2f932132867a54e6f006cd81c2806b99ae818a8062881ab2071a130c87508043fca6aa06f2cc06cb41db7240369904100da643041875061cc1d391624bc0ed8758065d6882c1a973109050fe1f590e81 0x100dc64305de2617192c10638ddc418ae7707f116317b179070f43dc18eb00e90dfcdece99be0dd8eac3f8b07c73806cc1ca4a077dc1db0075a01926064803801ce60b100c875204321d4601063c818f41e1565762076e17759421a0468c1bb70a0070bee5368ac117b5d4f99066d035240609018ea00db6430403a20683796f206f9146b087d964a047846b95df1fb652815000f53773723a236a6ef37d1340e1074f41dbf07376d06cec7b019797651ed7b47ed16d61a067f4ad8d89fa8d8dfb018b700dfce843ccdf0dd4dd8da4190dc4b76106ce88c55064f019787b96fc1b915eac4e85b1706af0716d2a606ac86d87abf6e98641074ed86ff6d88241360974b62b05fa41c75069c43075dc037d0f036d1d106db01b367607aa768781c74069c36ebd92c1075d403790ed37036b36337b78dcc573b064d9ecc1b6a08a882b81d201b0760705a9ea1ded0442dc1c3448037836a0ed74dc8de81a0be01d7110e069ac1b33065c5ce8193516d16e0c852180432150a0177873b070c4e0b43c00ea37736237237468d9cdac1d34063c818ec071c81b41b81cb272406a0638003b69901062f41afb065ac6b9cbc3b590e010e8751805bc81ea5d6886c106e881bb2fa643190418bd06fe45999f46bd5961d2e8ac10fec7580431d08601c7eda4a04036b33d0bf36d36140d9536cbac1d3872d) (cond (Nat.blt j 27) 0x1681a70005680321d101004241bd816c0064c1cb800806b765008076f0020194cd4020e1290073ee00dba670401c188ff1efc01c8006341a750053e2069c80101880369888100207abc0143072b81cac065c0193e074c003bd3f4641a6d3213290043e77ac004741c250043e90b47f10033eb06ffc0081bec7a400258fb944ced990cef8f907881963064ac1ba72387b113912c1bd07084bf83e019251a71b91ba0f90023ed06e80006eccef0f542c8fb0f94fa42bd73e039ce4183707e0678d8c81ba50659c19610749dfd83c818c6fc3a84706c8507bac3569070ac1c2507b067edbdc19372291e85bfc7eda6a041f000b03533ba3be3ea7370ad3e0060d419e106e8c19657f4064fc6f43a14dd08681646be616886c107b9c39c3f21d6010ed074881e33064a881e3071a8036884c14390719f6990c641859643a04186106dfc19ebc8eb96a0723fada81ebfda9a0402c19ef067a4183d0023aa73d0053be06d8c014e88eb8ab001018fb00412e7a600312d76700472606db800c1cb1002079b803018ed0800793b537f3af3a577a081ab807a88499df4cb003a01273ac0773a53797213a437c07a2819251c8063ad9901aed074bddfc60fd24cc819a7075fc57b4db74319041eb40fd2a22e72aa07353a421a044a4014c408100eb8df048ce80de01d82950860132d075e850648003729941 0x400c2450944e800d31f9004147e4018d07098cb74a040141c819670063803261401005)))))

theorem ok : empty (outer blk 28 700 29 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_case3Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 28 700 29 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v582 : CC8.value h 582 = h 2 4 6 := CC8.value_turn h 2 4 6
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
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
        exists_eq_left, v582, v2748]
      cases h 2 4 6 <;> cases h 10 11 12 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v582]
      cases h 2 4 6 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2748]
      cases h 10 11 12 <;> decide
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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,false),(3038,false)],[(3021,false)],[(564,false)],[(3038,false),(18,false)],[(3038,true)],[(582,false),(2748,false)],[(582,false)],[(2748,false)]]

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
  (cond (Nat.blt j 20) (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x401620edb9480401600edb84804013e0edb74804013c0edb54804013a0edb9380401380edb8380401360edb7380401340edb6380401320edb5380401300edb43804012e0edb92804012c0edb8180400c03fb7101001804a003b72d4100185e00dcba50407dc00dcba304012200edb94040600372e5c101600dcb950405c032ea4c101200dcb87040400372ddc1001cc02e61d41001c402e61cc1001bc02e61c41001b402a61d41001ac02a61cc1001a402a61c4100000027c100dcb6704000000ff04032e994101100d98610403c02a6194100d00a98630403402e5d94100b00b97610402402a5d84100c00b87630402802e1d841008440261d9410063c0261d8c100d0098755040000000f04021d94c10080098747040180261d1410040098743040000001f040261cd41001b002990941001a8029908c1001a002990841001980259094100190025908c1001880259084100180021908c101e0065427040700195088101100a63250403c0194c88101f00a4325040740250c94101b00843210406401d0c94101700743230405401d0c841013280190c84101100543250403c0150c8c100d005432104000000ef04019084c1008004321704018010c8541004004321304000000af04010c80c100b00a210504024028840c1007006210504014010840c1003003210104000000cf0400002fc1 0x40267a6543290401e61efa9876190401eda9874190401eb9874319040167dca62190401a51a2dcba9090401a31a0dcba6090401ba1e3d9876090401b81e1a9876090401b61bf987650904013bdca62090401aba986209040226da64209040224a96420904022ba6432090402296543209040233fed2109040231fea210904022ffda210904022deda210904022bfd92109040229ed92109040227a982109040225da72109040223a972109040221fe621090401fffd621090401fded621090401fbdb621090401f9fa621090401f7ea621090401f5da621090401f3a9621090401f113f98621090401effe521090401eded521090401ebda521090401e9f9521090401e7d9521090401e5a9521090401e3a8521090401e1f6521090401bfd6521090401bda6521090401bba9421090401b91a4f6421090401b71a2e6421090401b51a0d6421090401b317ea6421090401b117c96421090401af65421090401ad1a194321090401ab17f64321090401a917d54321090400a10fedc980401a60fedb9804007d0fedc880401a20fedb880400790edc98804017e0edb9880400750fedc7804017a0fedb780401780edb97804006f0edc8780401740edb87804006b0fedc580401700fedb5804016e0edb9580400650edc85804016a0edb8580401680edb7580407c3fb71201005903fb6d201) (cond (Nat.blt j 3) 0x1009ff72a1964100aeb72dd964100bd36e1d964100bcb6a1d964100bc0be7661d964100ad4acb72ea524100ac372e1d24100abb72dd524100bc6a61d524100aab72d9524100bb6a61d4e4100aa4a9b72ea4a4100a9ca9372e98a4100a8b72e58a4100af0b97661d8a4100ae8b8ea61d8a41009fc9f372e94a41009eb72e54a41009e372e14a41008e772a14a41009d372dd4a4100adea61d4a41008cf72994a41009c72e994a4100aa0ac661d94a41009b49ab72e90a41009a372e50a410099b72e10a410089f72a10a410098b72dd0a4100a96a61d0a4100bc3fb590a4100bb88f372d90a4100bb3fa990a4100babf6990a4100ba3b6990a4100b987df72990a4100b908d72e990a4100b8bfa590a4100b8372590a4100afb6e590a4100af3b6190a4100ae88f6a6190a4100ae09889ae61d90a410089372d50a410079772950a410088372e0ca41007fb72dcca4100986a61cca4100a8ffb58ca4100a87b698ca41009ff6a18ca41009f48a6a618ca41009ec8b88de61d8ca4100aaf6e10ca4100aa76a10ca4100a9ea610ca4100a976dd0ca4100a8ea5d0ca4100a848ae61d0ca41009ffb590ca41009f7e990ca41009ef6990ca41009e6a590ca41009dc7c66190ca41009d7b550ca41009cf6950ca41009c6a550ca41009be6150ca41009b7d950ca41009af9950ca41009a75950ca41 (cond (Nat.blt j 4) 0x10129e50e98ac10129610e98ac10128dd0e98ac10128550e98ac1011da59290ac1011d192a54a81011ed0ea54a81011e550e58ac100fe10861da54ac1011b0fbe19254ac100ff61ce54ac1011c610e54ac1011bd90e54ac1011b50e5d4a81011ad50e18ac1011a590e14ac10119d0e1d4a81011950e1d0a810118d50dd8ac100e9b2e7686c100fa661e886c100f9e1ce486c100ed618e486c100f8e1e5486810118c876982810118486dd8281010fe086a42c1010f5486a42c100ee661e982c100e9e61a982c1010de486982c1010d6086982c1010cdc86982c1010c5886982c1010bd486982c1010b5086982c100ea661e882c1010a4865502810109cc86182c101094861d02810108c8615028100fd50c9d82c100ffd485d82c100ff5085d82c100fecc85d82c1004b4c5d9028100fdcf89085942c100fd4edcc85942c100fcd485882c100fc4ef1085882c100fbcc85502c100ca7fb2e9a4100c9cc93f72e9a4100c94c8b72ea1a4100c8cc8372e9da4100cd7fb65da4100cccbf372e5da4100cd8beb72e1da4100cd3f6a1da4100ccbb6a1da4100cc0ce7b661da4100cb8cdfb261da4100cb0cd77261da4100ca8ccf6e61da4100ca0cc72e61da4100c98cbfea61da4100c90cb7aa61da4100c88caf6a61da4100c80ca6ea61da4100b94b8b72ea564100b8cb8372e9964100afb72e19641 0x10139f29f596c10148b2f6a5681014832f661681013fb2f69d681013f32f65d681013eb2f699681014f661ed96c1014ca1daa56c1014e661e996c1014b94de1da616c1013cd3c32eb592c1013bb2e7592c1013b32e3592c1013ab2df592c1014b661f592c10139b2d7592c10139d3932eb552c10138b2e3552c1013832f6a5281012fb2f661281012f32f69d281012eb2f65d281012e32f699281012db2f659281012d32f695281012cb2f655281013d661ed92c1013ce61e992c1012b32df58ec1013be61e98ec1013b661e90ec1013ae1e590e81013a61e550e81014d3193b4ac1014cad93b4ac10149e98fb4ac1014bb193a8ac1011eb2db68ac1014ab19368ac1014a2d9368ac10149a59368ac1013eed8f68ac1013e658f68ac1014a650f68ac10149d90f68ac1011ab2e364ac1011a32d764ac10119b2df58ac1011932d758ac10118b2d358ac1013ee90f58ac1013e5d0f58ac1010f32f698a81013d5d0ee8ac1013ce10ed8ac1013c550ed8ac10139992ea0a81013b50ee5ca81013ad0ee1ca81013a50ee98a810139d0ee58a81013950ee18a810138d0edd8a81012e192e94a81012b58ee94a81012f50ee94a81012ed0ee54a810129d8ee14a81012dd0ee14a81012d50edd4a81012aa192a4ac1011fe18ea4ac1012be10ea4ac1012b590ea4ac1012ad50ea4ac1010ce61e98ac1))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x40299514117b1350b87438042e1d0a010b875480402e1d481007643004bb89f002e5d58143f0b95438044f02d5086010b543180655358ac1437621a053a003f742b0feda78043fb6a2010feda9804cd000000fc147f3ad36536333f2eb5c02ea1d010ba8738042ea1d20100b76340402dd91010b76438042e9d8e0142c0b73218042dd0c601a76d95b048dd0d9486814ee017bfb2ff6ac1017b72ffb6a81017af2ebfa6c10179b72fea6c10179f2ebb66c10179578b2eb662c101aa327b6de8101a9988e63b6de810188663b2de81016eb2f6a5e81016e32f6a1e81017ee632e5e81016df2ebf5ac1017a7a5ff5ac10179f65fe9ac1017aa1ff69a81016bf2ebb5ac10178725fb5ac10179321fb5ac1017897ae61fb5ac1016ef65fa9ac1016fb61fa9ac1016f321fa9ac10199b23b6da81019916e21fb6da81016da1fb2da81016d21fb69a81016ca1fb65a81016c21fb25a81015cb2e769ac1015c32e369ac1015bb2df69ac10168f25f69ac101686e5f69ac10169321f69ac10168ae1f69ac1016816a661f69ac10158b2f6a5a81015f169661f29ac1015ea1f2e5a81015e168661ee9ac1015d95fe61e9dac10188263b6d681014db2e3696c1014dd4d32eb656c1014cb2e7656c1014c32e3656c1014bb2db656c1014bd4b32eb596c1014ab2e7596c1014a32e3596c10149b2df596c1 0x10b36d7f8fb83f2e62013bf6216290610620fcb7580402e5cc814efb7d984a06df6616814eb4d7cd3e6df65928100ed965053c47b75d64b0455402e1d0810af1ab2251bf5e752707542180428aa6150a410029c035951416a7169b87d64b06e1f596c100874360421d0c20108754380421cc8601543620b065ce98ac1eda620904047d67d6a5e990e8146e13e13414047d4b10e10fed988057a17c02a8000013c17daed49d0d4fa5bdcfecefcdc43f2e1e0100ba876046a4f842bbb69d964100da870043fb61e01583f2dce010fcb748043f2dda01b76d85b06ddb656c100ed85507b6550a410a95438052e86c9b6f4212e11a8ae81d90c601b7d863a07b654824100d9525050c5482c152d076310804bb80302e190e0132df6a0e81b7da84a060ea54a812755690b84318041ec046114e945c5a84eb42bc1d474ab1804605aa6240fecb480590fecb680565d0a01a150a21a6164141b000001fc167d3a93a107116d4a70ab0ba864807b6a19641010e8d9976664383e2008654504b1a71650f70f10ef5734b306c0b762180402e1950100b8646042dd086010b84218054b8a3faa9842090615258ac1b5c874a042d50820100edcc3ffeda654906616992c113f3802e1d5012aa0b8543804043e5ee0fecb780530fecb8804cd03fb2d6014af3ad3793390e9543fb6560100eda6504fd4000017c1) (cond (Nat.blt j 8) 0x54c5882c13bf0875318041bea5d4ca4101a812c05b08815b261698ec10853218044e54b04e89b8ad1ce938821d0c6011428c2f150d886c10720b70853108049537621a04a001a12a400001bc100ba976042e9d0e011621311f65241322662ac73206606767266a08754280769f992c1975a64b066369d6810b9753805d4e98ac1015854b59d51941e50dd9e42c41e051301610af1e500b9734053f0a9262990e8112a00b9830050d85001d02b51a52c56cdc9c4982b99c51841d50cc3a99d5a9d9ac1983f2e1a010af0fcb818043f2e0e010fcb848043f2e160173c1e400b9812054e6e36a5281b8da95a0402e61481cb7ed6b054b53bd5849ec9de629906810f207623a23607c1fa52639e994f0fbae365d281085421807b65cca410b9731804406207b123317620a04210c420100cc655298ac10b94308043eb9950c241372d97e65b042e5d5201002e5d0e01127141c25d298ac12c21d08601d97e64b0588c0501b4036989410064211050c5882c15a90b50b73108065ce886c1ed9742906e365ce81013918991b15b9b88fc0d00b8736042e0c8601105e83d4db82acb803f2c86010fcb43804aa88b96d97e85882b08b12993f82fc03eb4670bb4af0b15212371e51f90be0fcb538043f2d5201b5d983a06d7661281983a62b053d3b69886410780e2013b03a802e1cc8116f2334e501a6e2 (cond (Nat.blt j 9) 0x10eaed97529059d878c1e8310c42010873108071365ce810f1014f86cca2d388ad06b29950c2414332e71b6017a101f077800fecb205c9c5ddfcd5b5494b9d4cd3dc7d47dc026150c12e21720ba85480478832dd8e017f55f01600cb7438046b7da86a045acef0f8150b843080432e10e01162436520a053cc59805aaeda8429045bfb6a14a41185b5080fe01d90c20113d438520a0405a56ed4bd6f16f90f14af166386c46c86bd3944c84cc6cc4ac02e5d0815e01341687e463053e4f64f206081f9d4913a07991e87a04ac4d884ec1375f02e81711c2ea10e013f313913a667843921b041d0c4201135316520a057a82e18c6011645af016c803b655415b5a84d52b06a1364ac184a952a044e59e98f84c06cc4c84d44ccea10802ea18e0101af92b9b812c01b18813f93a92a88e86985cd6995a05d5de0bd05d8bc12a0aa8b4a417716a0b87318045dc02e1d10117700c985405194fcc32550e0116195da84a0430bb0f417c07b05431080403ad984a62b042e610e01001893805f05ac8c14f85b0a8128003b6a54116800da952043fb6520100da94205ac92882d91d1559da15e05993c17c9ad819419819c02e60c8157f00b9842041a5e98a653a04b13b6a95a9302fc9fc98ca7ef43706c14e94e841ca6369d28107216b0733e4da7e65b042e9d5201002ac3905b01b02150c601 0x163e5e857e00ba9810550bd0f10b31fe0b40ef22d07256bcbfed8a04280c0754208048b96dc2e1d4e0121888ed14dd0868162b2f11f6643a21b06990c42416f50b5310807613a8ac1b5d843a040234b5d874a05b2b8079008242a14fc7c81906e16ec183f2307b1a96542904790036594010fed658041ec69802150cc1061b4cd46b08007542306d5358ac15f36fd22c236019802a09a1fc01e9e808e86c87c15f818a826e2701be1ec1bc07d01ea56cdc665009854704186d17033000975400432d50e014a6007d028c98ddcddede95ec425508601062e81cc8d03c488c18245ae0ba954805000db9510597655281b7d954a04dd836550e010cb9548047b032d0860147d6795295e5b4d952a044b4cc0021d50017250bf1fe0680875218042f4af1d975a62b045f04c50dd882816ba0cb43080654e886c1b4d953a0400632241c7cc18706a0061f1cf94b9e80e2c0299494113c0a6985a62b04c9ad3660e810a533b46d0cb4318053810e148681001b08b1ce14a1488acb2ffb66815fd00cb98404c984a63b0418801e9009654304036595015285727e8061f9eb8199873252277216f00d985407b654ca4113a5ea614ca41ed654290510085430057fd18d8fd8ec01950d41060a432e612012f5d9ea65a072e7996c10087432053ab2ffaa6810087536050e003a989416b3fea6209042e54c601)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x449cb9dfdc1a44d8dacb5e90ed302f56d56dd100842120567f25e20b98218046f0a989f0eed8c418a76bf064f402150841008542304900985240402e1490100a985504252220aa45d9b1af246fc5886d400ff0b55ad246d8afca81fbc1844b8d8c9d8ed418a12201b21b11a76e11b51ff224222003f8af9fb81804b4d8803b698c15bf0e300fea65042c96c96a861b327d2733b2670061f8e989d0697f9950a41087f06b86b468daf46c47ec8807f806b227b0fa2ba7ea704a4cf89e8466e0b05b03a42721a30b937a064edab058858d6f8e896a06c49c4ec1898187c6b44fca97542904a885bce9c6a001d94c011b713a1ad003dcadc9e1f9d912633b26e3ad66b725061e5ec5ee55ac5a45ac25a50ad3d03a51af003d8ad9ec0d99681c915a82e9d0a011687ed7b12767e533926c3ab7b71671ec064bc7859a5a9d695f856c432e60a010cb98380432e6160173c1bd16c26a13a0cb82180402e0c9017b60b85428044e2e369d6811650cb753806e35d4e81cbfed7a075d7992c100186b0e92a97b92c3e0cb58f49a8980dfdeac4ec4f419231b56f753d7a37a55796a31e87eb57707f0b97428042e5d4a0117f539b8d975a0432d486010cb8538054e1d0a8100b532406d765ce81b5d643a04791e98788011df54e5bbc9c5bb4eed4cc021d08812620cb8428055b400bc27c7a85787be22d695 0x11b41ac67d0ba65380428019b76ea7282ee1be1b91bf57828007f066d85d4cd4bd818650b71a43b92ec6e97272f56253e56a1061858c418770700a50610a30a41b31ef2ed1bd73b1fe406f89c4fccf255dc6e02e950e013216bb6950a4123f7e70a623e0eb0a40f0b8d543a072ffb5681cbfda5a0755398ac1da7fe6b05ef8016d32d2ee2e44233bd5f7679060f42bdc9c1865b8d754a049b46b5d986b2e369d28152d7e72702f81f81af1b0db7532907b5d4ca410cb7548041f800a9167327060dc5d8eadaec18336230762bf00b8544041c07bdbe06b81d07f4b9caf4ff0b99ba002e1910106484ed57bc183d1b62651afeda7429041dca265543610b05950c42411adeda610905ed660e986c1b74d62b049135b8d743a041d32dff9ac1d74e62b05eb0013b2fb6af1b5667060ac1833db7542905d5298ac17b523e1f31f577d1a5983a21b046942e0c420106c06bed75429041b007c7b04d4bd418250771643796a92b565bbc8d17dc18b7060857c418375e30eb0fb5eb6983819691be2ad0b98538043f661601538421a0432d4c6011fa1ab6f73ed0dbcff65d0a411e617a0702351ea1ec7740fd1ee0190b9421805ff81c1ba08b4196f23013d3727fa5ea16b00a9845058e44b4bb4182f1e21b51b71b8153ac2e50c601b5d943a04ae365398ac177a01e948b8ad86d44f006e02c032e5541) (cond (Nat.blt j 13) 0x13770c186d216d432dcca0101237306695adcea418ad67d1231fe13a0098541046d002a194416a91bf37f29ccc18ddc42e98c6013266a64720ba87180418ad6af1ec7a1064946bce8ca6fb5e937a2f71e11e200d36e7ec6361353246a42f3064906f06b8e8818ac0fe24791eb12882e90860100ed95304df003fa5541379062c41863060ed68f69394ac1b7da43a04073a76e1cda1ab0df8bf99f91a8da84bcbb43e018a66a800b87460418fd1b51a737b6b9b8d954a0418acb7da64a055ad5ecbacbb4bb8bbdfecbc16ed8ea4868126fb7da63a0400f21b03700628018a6062a018b233106581cc81b0196c49ec9be92b0186e72400742100431d086013f23e83ea0cb87380432e1d6010cb87180432dc86017386a84605b000b732404a88031d51017a6ea6542905faedf550e810f9c7d965a052aed5368ac1954da2b044832ff656814b67fa9a81d54ea2b05f8006ab06484c80186b63b0e11bc061bdce45fccfc187f1ae27e3e32ff6f32f64350a92362c9b84da2b046cdfc9f89a90a8c2e990e01149f479d72a023962b13327e16a23223c1f123b0d97538071765ce811e80c53108040179339061a42ec6a0ef418656351b6146b89f8be437ed7332780a3066e89eda9418fb73b326221226225082a189c4bc89088c0178338061a02e869cef0be04b84d62b05fada8cc90be0bb81863633 (cond (Nat.blt j 14) 0x1531a60b0428ee3694e81b85d62b0432e0c601318520a04006791bd1bc83b2e12010780ecb7380539a12dd4e8198b754a041a8007d2cad83e1d97fb698a413d2b01cc07e107b069f0fdd8bc1e8fbcef818394bb4ad6e762b63f27e060d41a736c2e54860137406098ef93c8794025d48c100b97540419ba6ea6e80c95218041975066cfb6bd96c1060a8a27d0ba53180771d4ca4100b75350769d4ca41fda5329043b1d52010ebecfda7a072fb69e813ad01ecc1b5bcc3b6a52013667f852a2783af006543704573300da623051e8032e60010601ed7e92b826ffda620904190fa018c18400674af4a75eb5e70eda748043a50c601094310805ca75d62b049a5f790a403a6110149365b3e201eec1841a623bd5f50603b54736ad3a40688418315f10698002dd8c0106580193e005321004014c84810054212040150c4810095425057fdfedfe5fd59bc019484c167a4b247a0075325042e9d4e01061c0021d510137e5f747f56d263066cc2a10c60109843180402e9518100a9847042e90c6013c18705b85b65b298ba54a066329d2810e70c943180418e5b9ca74a0403255101b9da54a06e769d2810ecb98804af01872da7f65b055ccea45f83fb26201cbfda4a0727b59681532fed6209040422b7da65a043e4032c6ba6ac3ac4783780018b31e33a312550dd44f0cadae506ab3ab477327 0x10f47bb47d47f1c1d91b1e9c187b46e47200183a0f406891306583fb654a413ed0628c1af446f4fb95da62a051f0ff4036a194115194fec3c0036ea4c17b6873a92b04ba43b6a1e010018330619c3b42b819ed353f419a34ef4f50ed984804f98187c06bb51a10bc1a3e068c1ee9dc8183c061b0187a3f133b585a81a6a4e84ea12206d353c801d0c481a97310904ce019b4061b8d0ed973804029880c185b974a053872fb6a6812eb87b965a07fb6882416a822f975da2b04ce00060f0182806b8d0f8ef028c19e267a6760e14364250a2301a4d068e8600dba61052fd2ed3c432dcc601065d9ce5486814e10cb97380400608c1f41901abe4396710bc4314ef7293b7061a55ecba4509543180656e9d28195ba64a058f9e880068e5ffc2e41e41801aba43566d0b842d3fc3b306194ff54c489018418819fb72b7294eb725066dd5dcb94183b00ba746059c00259514100b9654041a2e060069d8025948410098623041a99901aac678061c99c0adc32e152016485c25d4c60144600cb7440469c89add758ac10dcb938019a277847000ba940058bc2ac1b0ad407f40ae3a83f1064066232060b8bf4ad02a82a51b829d7b10b819c07f30ad4bf6f92b000da75504fbc186a3a60624f27cbd3fb69824141d4a982c163008196022e07f16016162a002a5c9cc065ec1d652dd4e8128194197c2ae))) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x52856d4aa01aa15fb369063855bdea5f8c182b06cf1b84aa4227e0a206cddc8418fb3603b23760bc0028a576a52810ecb95805ae9ea87c402e5d10100187e138077066901981912b10c819418e447b47c5b02a35f636456a7a47be333068d906bc14cf41f51c81fa5769d28100db95207fb69da417b307022600187a134069e0a810b818e05f23606b806aa002a188c100a95230418224754765aa56477e0e8060801b2a6f6063a1bb91e4cd4e9de90dade8828021d4c20133827895ba62a053c0612c98a620a054e9882813340cb9808043a9eae52e94e81067f80061c44ad09418b746e46f5a33327f96ef47277d06a9d4f5ddccb83a41f0398887fb694a4107e00186f1290689d08c18b55e7335062ac1a6d062b51b11b5685ebdfdc1a01b2806ca9fc42b83814e419019bf0cb981804ab07e4a8432e5d2010629d1876e5d4a41375008543604dc0ca8cc0025508416e8062e818e20c97548049a84db953290418c5f41c8dc02c09dc3f8ca41d53903b254e010018661203fa062c018a042517e069fa629d528136e1b50698c18ab5bd32b0628d18918d5dc2d5e9559428819b51cd9c03fb58c1119fa629886811b4064c6e5358ac1003ec2802c960ae0f72620aa32100b9751041a40066bc1a2d0f043876936ec97d65b04c809903b25d2012feecfda9a04bf02bc0060ec1af64713ff7ad 0x1632098532804d006b8021d4c8100b753004d0ecb538055c58c418b90001d4c9c17bd098521804306899ef98aa16dd0a810069825d08601062be62dd0e8185b743a042614c2010985318043a614e01537620a054c5d82c15640983108045e60ed086816a6001aab063d42b12953bc18bf0765438052a01868065a83ed4b01ae213b0ecb6380568c1af35c1a7906b8c1b6906d9d388193f063f53a001d50c0100754320418e77ad0649419b71250097545043800365d5012f206b94800dca61055f15c9680bc81af26b8068a0036e18814a30ecb438055c81aac4ae6265764a7063f03b21ce014bd52decfd98a06d725d2814af0018e8069f9ee802e9d5811bc07e4774e1064f41b3b7a34b6063e419ab6f100a754704506ab262e9d6817bd098543804b85ba74a040069e05a01e51c92f1b98d8c19fe13f069f1ee1f912c92ccee523b34b451288288825ee82e1c8601338065d51ea6129cac133cb5c984a043b6a12014a47b806f0018a916306d910f52fc2881c419af070063bc1bd2dd2981aa7060c5fa418b36214a736f5bb0639cab8c0e4060ec7060ad5cc19f9069ddefc63684b033847d85ba64a043b2616010ecb85805ec8cc0eb83e4193406bb5ca64a051fc0062904d5eb90e03d01b36722063f1294ecdec0d982f8198380eb400628c4f4607c066a41ac1a52c50dc1a818e94a0) (cond (Nat.blt j 18) 0x1428001b290075436044a54895b018e66ac6b642e53253d47110186a470314dc18e0068d8512323e4271b1426476001b2706ab41b2b12852156b0679c1f96a41bf3069dc1a75069c41a7b060b5aad0b54c52d725f592c16782ea068d002150d010ec9758058e01854ccfc83fd0c369fd92c1069ecff94edd0a8142b068660001b21065ac5c86c81e419211224fb5655fb06dac183d0780d7547a018615a3429081a715354276694b4001b20065a85c46c41e019201214fa5645fa06da8183c07700b65450554c1aa506c8c7996841bf256b064fc7521063eea5d08241466dc97429054c83a1d0e0106da0183e5ea52b068a830639999001d50801380060e90892b4fc4ad10806063f833790f51c006be4192f060e50843e93cd4f558818f35e74626a706dec18fdda643190419e00689894a44a3062a3725d52413ee0e8753804c550828137408bc03c018a1524003b25ce015bb06485ce5886810b964380418ab010ac021d5181da65429058d8006bed9e402e5d0c1063998f90d41a3a004f01b68432520060ac182d1b2217ad8bc19a7063d418a347e1c1c81c4995d52982c1425068e1f818d98f20ee90a8158260c860106981ff1d6990e81087532804042c060946b179418ef06d893e818270760ecb83804cecdbc02dd0c010620628419a313400b8541053b05080308068bc01d4c8c1 (cond (Nat.blt j 19) 0x45d889c5dc990026b5b2062f42e0ed8edd38018bb26223b98b753a043a610e010ed62f83b521a04991dc00066b41967266063e5fed7841ab35e60019ac1e70c18ec5ba532063e001950c815bf0019be06dd09908943b019741e512217566e56e06ef96e03ac18b00760ea0aa0a806be81b780638080c98538040326148106f9802e6150100b985004ef84802d04859a018b25a5065b1bf9b901ae0065d01a38065b81c6336c16b5bc5a00fec8580419af62342fb5c873a04194db4006db419b723d1be1fe0e5065b45b959d6c599c1bb7062a43901bc28c2841af306dc42ac3b11c019a15ef06d066067071816e419ad0653d8ec1971076068d52414f83ad90e0107185191d6590e81975a43b04025d4d41975a63b04214c82016002e590c1065d3690c42415616d90e8100eb96404f881a330f4292cdc8418a5303ee1ce015ae3fa9a8113c068cd5c6e3fb1a81720480065d41bab5a8574561064ec006cf819a8065d08b86bc7bc2d8193e072225061f83ae5d60106efc1ae306d844f94dd68418fb065841981a2500da64504036990c1069a7aff6a6810c76438041c2e064dd0e03fadce012d7a84cc0325d4815665670fec75806e325d68100ec765042e14c601985a43b04e8a90f486c10b53208041a20b5c643a05ba40065915e0bb7ec96a07725cca4140193a469859643a04c5d08281 0x60edc868183a621a05f801af000486e3690a8106ed002b76e90648c193d4b2070ac19215fa071dc1aa706517506c9418eb27e06cb41b2b06ca42e9d4a0172e6f6ed9f65b04187558021d4881cbed97a051dc1c2f06494a85ac53ec32e14a0106bc019e00719018327340ed943805157432000754250401d509c1975d64b069d7592c1271071ecea49801b27063f488ffb695241edaf64b0432e54a010f1062b818b0181b60127143ce0ee94a8106e96e17592c1b8da52a0418b7379001b2e063a83c03c40b9da42a06e57592c10cb92180418ac00a841a71062d57901c6106bddbe42e1d4a0106ff13a019ae72206fd018ea061811909b899d9f81abe060801af46e6063c90ee12dd4a81062fc9effb2dda4106bc1ac018ea064901a6006f881c7440182406c88261086015af2204f506ccc8d49d88063b432e50e01b9d754a046809c3b5fd96c10c942180489327b5d28122b7a6a74d62b052a8027617000b9746046c0ca87ac88253694a81061e00067b49cc4c48d01b731f4381c6b071a41afd5ef3579d6d81bb70698c1a35063e5a94bd12835950c641f654319069950c641069b81af4543761b0418bb071ec1aa76af6b56e75b62394727a506fac18e14e80ecb548059b02ec7b96b41aac7a24e67f44a71018a27e083b752a043f0260c82017240c7dc1b2226306e8018bc4e14e31757f0))))) (cond (Nat.blt j 30) (cond (Nat.blt j 25) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x173c37227353b3fd5aa859543a054e4032a73c065d8bcc1a387a600cb974041c6b065ec19f70629d61bf1e0201b3f32543a621a054dc01d8808195ba43a04698c85ba43a04c61c82815a206fb8a86e3590e8100c8818a0068c1e918d1995876207495cd0196e071d8196c060a0a46326895ba84a04029d09410629018418a2064805f41892ec5a418002ea14010ba8538041be8538721a04da6e0f58ac10953108049e0c610828102152dcac13b806f88032e15013634364b254ba72a050e1c8681063d402f463729cd0d8c1a2272606ea8ab07a01cae769d6812ec1e54344e61bf2efa54d62b0727b6968100bc08adcc81989dc700bbdc84193b066b468c2e948601066b90e419bc63134c00a75250499002a149c1063b018ea207061a8dd818701a6071a14d019fafed654905db5f16827e06e84506d9418f106195da42a0419c9c4025480810cb920805ca80071e5e941c2b53256062153f3b853e064dc02e6063a17d5b914b89ac19f42796802e5065ac19b30819ad0639dbd57d0ed5b8c8809a802e412b00a75450419a300a8750041c7406180db1d17c12b070f8193452a3b4067c1cf96275081b3c063a182802e1067bdd8c183f17b064cc1865071cc1c35064ac1c255f352c539742a60b057e94dc19303b0064f81ba695b743a04254c8601853a62b04ef04f560f906ee458402ea0c81 0x4bb01a72074f01aa47a80ed9608043b6546010ed9538043b661601cbed98a040365954143d985a60b0432e1c2012b4951a60b0539832e142010875108065d6886c11ca2c2e59020106c854cd9b650e982c10e16e50e8157f00dc019e0068f9afd79c1d6c0738818c19f6072d0c531960b055d84d83b65d60100b97520470ecb75804a9cb97da64a041cff00a640507fb690a410668e5f690e815b5001d3b0063213050c6982c1060a58a419b5068cdad16f1aa15c99d01d61067add8c1ab310a803b6a560112895a621a0449182245b1066d54cc0362072981a782e7060816e96ec0361072cd4541cb973f6a45a9069bce7b906acc18211ff09890b0f100d801cb24d4072e16a01ab2060802a87f819e653b73e00da633041a6d07589dc419ab068b41c5132800db950048a432e54e0100cb9540419ba95d643a0654e982c142b0cb53080558d592d4f58ac106db8cd159d6d9598033767a072a4a2c1caf57f06d77d06aa5fdc2842dd486011f43802e5d4c17330698e997592c17ac071d819a67660668025d50a015f6536074b4ed158019c193506da41933062c418b956c2f1060e5f2e600b9723053b4af50e5c8681b8da54a042d41c2c32507606f986d039c032f0728402a580c10cb9608041ca5575069fdfb41dc7adcac1a3b1230b073f065e419fb063c5f2f61019f5064bc02988141) (cond (Nat.blt j 23) 0x1062feda2190418f37edc8ed96a043fa1d60100fec840400748cfcc1c41da90ab00dba63041822072a1fd01dee06b801d6473562162a0949ca6ad7e806ac88b407f90764b4074d43b6596012818e806fd819b853f653a21b0509e1ee54e8197da65a055f0c959b403ec06cc81d3006dc01b1cbc1dac7e606d33806af81da806bc01a7232706a07688291fd003fb6941068ec1ab96fa074f419e30be066ec3801a81df3417e1545cd98f41b41c41a257699281965da4b041c8280029901c10b96538042e59420187b943a041cc0290c14100a650506593486c195da43a041d90420156c00a4105057b9796576906813bb56d73b951a041cbb001b22074b9ad97a01b6a061e81a81cc0076bceedc3c03fb6541619077881cfe681d76942a60b042b81b3d57107406a9c1d2b000002f0650e886c1281cd8d5894187b0d9643805698361cc6012f606bc5eecf841c7f07284195d6e50e815bf141d94c6015baa965329061f659681001d226f31ec5b64e50e965380403ae06ca0ffed9629041d69fed942904a2c1db4066901da8069e81af0073c01cfe6ef6ab963a21b042e58c20100a630504186b53862963d0729cee41801abb0b86408072e3a9ac141eb41c715d6d56d91f6dd7652c1b7d965a059812e8006ba83698860100a6207041daa073d01d4197a0739802a5d1416e407585dec2e588601 (cond (Nat.blt j 24) 0x100cb85204e9e1ee5928161b8dad446e162200d974505d2e58a810fb072a14c99d5cac006fadd0ee46c17b50ed9748041d3b0729552e58a810d6bc32dd4a01072e518403a0b75da2b05ad8032dd501068915fc0075bc3b659201064e8036e88c17a03a73a806194dc81bbd0e25200c84318056c723b652810669c197b741ca9c96da2b061f25928187c963a04db1991bf2dcf68ac1065a41d2d010d9de4e801c019b606c901d7a070f0dcc19fe985a21b041fcdb91b432e146016a363a37085b964a058e98e01e2b067dd8edaa0006de10c8183a3674e806dd81da4775072d01be072c64700cb9640432e59601060f86d432d90e015640796ea06bbc3b21d6017fcc8eda6a0419235c0074f01b7242c075f81bba726077901c6c76f441c260097640041b6f739060cc2c432e19601076a0182833f4e00af4ed64183a07380182c06ab01ab0365ecbfa9b05e36a50c42410ea54c42412630ab46753c364061118b4006db10981d78066b82f9da4b301b6a06ed0d720072a01e294e906bd01d6a06f0745b265b943a0457418fd070acd8819ed00a62010654e882c1431a20b050e99c0884cf99bd8b4bc82ed8a82d407f7332fb65a810fec87804c87cb65a04a001b633fd76000965410402e5514106cfc1d6d06ea432190e016f406088cbd2c0807531080589c1abd4307ff0738c2a616e58e81 0x4a903fadd601199f1cf0acc8e89c16ec037254c100c985004da83fa616013b400fea9405fa09a81bba26b061d004a706fadea01b2d06fdc196b065b42dcc82012a606f92df190e8107294aa4196f3b0276012901b2a4293bf073881ea006fa1f9c1b243650ecb87805ba8906584b901bb72bc73f14473e06d8c387b643a041bb2061d050ae001e754a1072fc1e7d06c841b274263bc3626e87e41cb89cf5cf01b6106f94193f2ba0e86438041bb4cbfda9a041c7706bbc1b6d7ee6ac2637337be13a076d5d8c1bed2a4134101baf061c7a3f2da810fe87380401462b7011ec1b69072e5fa81b214203b67be6a806beccf1b888fc02dd0d017b906ba9bc41e76076f81db06f32af008743404ab0ab41ba3061ac4b81ba9081b73063c4abcaf0006ba04b1eeda941afe076f01dae73b2af6ae75b643a04ac007b9078d81cb443d5e106bf01b64076e81dac06bc81ae606bd81bf65fd077fd9d43b2612017e46383f50ecb748041ae606db1990cddf859a4cc1b89ed10b4dfc0473073e41e3d7fb77d7e706be4eb82a41af506b06b8c1d650769c1bb77b67a106d841db707794187b061b43e0ea03e41881bf352906a62e067cc1ceb077c41871781971cbed94a0540bc079f01c74feda109057ec1a3714183d5c3210860184b962a052d01caf074bdef860c874380403b7078b41bc8bc032e1c01))) (cond (Nat.blt j 27) (cond (Nat.blt j 26) 0x106ac019644b6001c654eb06ee41e2f078f4182e060d01c6f071e5ab8eccf950950d41de107800b94320418e4078068a81d2a13e060e4599bbd5941aae013a4182c060b419610669c1bb7072e432e1d201060b4182e060bc182307ae01afe06ab01c3806091ae01822151b418f0065f018e416d630081a2a074a81cbe060ddcd9af404e706ed41e39077ad8f018360749c1d21b4d962a07b67e9ac10139018f63b0069881a6837e068801974077a18b2d3698a81b4da72a050e01ae2013841e73065fc1ea50668c1a3f06d857a418f306d9c1cb1078941e27077dc1b3d06cc50075a5e95e9ddd49bc18fb1c1b3337b06099ac81827067f402e1cd01071901af2069901af636f765065c819707f3065b1db41b2e3ac073b9addad81a600ec98380458c5f254e9cac100c984404de8afad7250e8106cc1ff0f9c04bb077fc1e7f065f5dfde85dbc9a5bd9ff81e7b62d064cc1e6d43b37c00ba8420402ea148185b973a0529802a615c16e2068de54e98ac100b94300402e54c8113836332a06c88196e0649002550d416e9776001c2c065c1fedbb9fddac01b242ff012c41b3706dfdfd01cef436381ead7e006081af8fb01b237f6065bcbc81be52ea072a4a98a9c1bbf061dc2078d41b7176d76c001eb57f5065b81bbc06cd01b36077981b2c06cc03ae1d6015ba7f70fb87580403ae61015b9162 0x41ca507a941eb3079fc1dfd2dd43b6ba7dddde62b073955e01ef507785eb050659c1e2b0c7e5c063064074b96da2b044b84c0196e073b84cc59c4c8192e068d80076fc1be500eda9404193234dcce4c18c3d41b04b4053d07bbd94a01c18f3077e41c71073a41d7b074d4cc818bd53618196b071f4c8c32590e0106889d8cde1badce59068137aa64d21b0725bb4ac1074e40071f94e01c7c13f330060c83b2e5e01062dd3077cc1bbd079ec321d4e010fc87580492fc2fb330335071d71fae5a81074d0490cac49b23fada81067fc0071e01e7606498d9c3a1d460113d070f46f95981d3500c76440418b0c7eda6a044f003b21d4132900c8752040076b01ebe31ea01a22068981932064832fb69a8100eda6404cfcd943f1d72d8e81070d61f2d9281072c81a2853d0fb3b1fb592813cc880526079a832e5d60173b076957bddc01eb707ae41be50798d9f94f0ffc1ca900975430402a5d5410cb9628041dbe00db96504036e58c11f84a51b80649ae57692c11e30cb9518051067d08759621a05d6508681074d8adb9fa6b0572a075cb94a047067e01de2063f83b42b7b3f6e28107094bd14bb1fb65281001d771a30c875180432dd4601063e41dbd85cb94a06e5368ac1539421a05be41f1be81cee2bc519320a06172e4e81b93da2b0404ee073d10ac5ee546882c1179001bba060bc1cac) (cond (Nat.blt j 28) 0x43d419ad0668c8a81f230618418b506384049fd5b8c19ee001c21066cc1e69071ad3a41b27001c7006d9819b406fb81d7210eb818bc46206ff81eb807ad81899cc1e6807b9019b206fd01d6e071a81b2006c990e93a0ab1b8d39c02550d016e0431760b04aaca981ba02a4001c6d06d8c19b106fac57ea6e0062e58b802614c813fd06ff819ae0054302049841d694e3743a60b04007bbc1be527e0c18b5854a62b058a41c62066a8007af41cfd4a30719c1b3d070e41cbd062f018a7430062d5df83a150e01062a018b30639c03a1d50107bd41be90659c1daf754b62b04206be81db4074f81976066881e2a001ea107ba41bbf2780bf07de1e811fc03b72581068c81c6206ce019a606f801bfa07ae8ac90a81e2a52c07aa15b41974076c82fc7e10b4bdc1bba13554ba62a05ac805fb066901bbe07181e94d115acbd41bb8063c9ca99a003f699415f574ba62a041da452977f7ee77e015bc1c3d06ccc19311727b69e811a44f3fea742905ef97df27a9d68173f015ac197d06edc1c39da7542904bd14cd5981da07797e8778001ce356907afc1efb077a41ca3072841f6c065e41975077fd5818e8196b072a41c7d073d41da707584cfcdbc1a2f063a418b2071dc182d562064af6e5cca410c9753804325d0e010c9731805dd36e5d0a4136b772025d6e92c1778071901ef6015841c21 (cond (Nat.blt j 29) 0x106fc158005e9079fc1efd07cb5ffc1a39070df2fb65681064ac192c068e8032e55811725758ac13650095212040067d81c30067d11e81db02f60178c032e5d8106a80192807cf8d941c34067d01c2e079e15e9acae75d0a815ba7fded7f64b041e68c9ed75a042d4c8601753d62b05698cc4bbc1c14cc00729019ec079c81ef0070e01caa06e801c6207c801f2e063fdbc5bd5a98a0db54380402d50d010649dbe402dd50c100db7540402dd4d8106885252200db953054fc02e6158107cb4d8c1c25066dc1c81b616d50e81077c97e81923063001ef767d6ec071ec19e3079a41ee7070bc1ca106ddc1cfb30346a252bdee0867653c66f066d4036e5d4106f06a5a9077c17e01921061016c4c881fab0075321041d206e9072f01c78067801c7e06dd01c70070d8186c6706a17f7079e847a5094d53ad1c44ec1cb6062d40071f419b50e877f066adff552e18a81076900071d419bd7f4079dd9f81c7b07bfc3f419a7066cc5a818f2077b418fc001c7a06dc01ef06761dbac5201e786e5079881ee0070a01c6c46300854320529dec1466e54306b5a226f066b41a018e56990e81077a19063e405a9071dd52dd8a8107cf81efa06fe03e1f8019a606688197c165260077a018f77b77607b6b74da2b05391380699fd56cd3a005a600b9750041ce9063a018b3166073b49a819f5063c81bf3 0x1068cc1c6d07594192f077c41eb719e95bc9de97e1bc41da16e41f807dfcd6ef064ec183d06388187a4fd07aa418e507ff41e7f079ec1c63060b01e3f06a9c5b01c072e5062e8806c37f0c9542804a5fcb73d62b042070ccda46f405fe07ad01abc061dc1ffa078f1bbdb85bb8183a07a99e881d7e064e13e818291692e200db955041c3f00cb982057cc1d60064fc192a7751f307de81a2e071a1ba81e76079e82f01ac18b5b97d64b04325d0a01117d8b8c195be002e549c1b5d742a05959bb8183170c99a4265f1065e00060fc19b96ed5f0060c01977325425001ce407ce81e76062c42d82d02b800738c1de507ce41c2b007542204183f0b4064b82c82b005f31c193607ecc1a25071e41de307cdc1c730718c58c4cd4b81fa576506dc52fc193556912b069ac1d21071941827069bc1a79060a5bbc1c276f1081c29061ac183e32d52d06ddc1ebd06a8d9adcedeb8bfc1e2306fcc1b2d13207bdc05f212a071901ab007cd8186b6ed079b01bf8974a60b04d9c1fb906ffed7690a816e207bc8ce4ce14ee90a8107ae42e60ca012ea060a9fe41e76017b41fe3071cc1dbd07cc419305032d50a01064e4193807fa01e6c079a81e66070881aaa064c018aa07ee8193206eb81a64068f81f68070f9e9c182043b00b75410418214a21720cb7428041a3a3ae070e03060c8cd01e201c22fb525)))) (cond (Nat.blt j 35) (cond (Nat.blt j 32) (cond (Nat.blt j 31) 0x1062e165ab019a41f41dc1d01b27066b019ad06b84187d06912907eac1cbb3c1ce707cbc1a7b072d41e39071fdea96bc029d08c1075a81a78078d0ea41fac074c018e00e6123062cc1d01fb5074a81cb00a0f81fbc072c86c06072b81a2856b075d8f841f643ad0c19f6081e7c3613af5cd913b13a12900078dc1c7d069dc1d2f078cc1ce507cb5bacd99ffc06661be4e70e985080574e385a620a0419f06606e8001fa7062ec3a5d0e010a0d01a74072b92a01db0067c803b2dd011b90e98518043b1d0e01067e7a7f71e8185a621a071d358ac1079c00069ac1e27062d01eb9071841ab706b8428232844fc4b14a833706d4a34ad0e983280663b2d681001a6a07291c981a680789018b10a1988072d81f3207ad81ab4070f890a08074c1cb207bf8ccc2826070c81e28071f8a2c19e618254c820137a4a20cb532804286607af81c6e07189ce52e6df590e810cb8328041a686353324b406ad81efe4b20018ac07ac41aaf0698c1dff070e41ffb98ba43a041c78069901c7e7200a181d06982c1072bc1f2b93ba42a04b072a803fb25010fe98380419bc0639c1f60072d81f3400ba922041c290ed9218041ef295ba42a0403654901077e9ca9c72985ba42a041cc23730664a20079a632dd681070ed280000c9834043260ca010c9321804ca1d0681018841964301965069e418350e106afd5 0x106a802c81d6c079b81fe207fc02870076a81cb44b40ab077b818e9075e04f81a78146f84066b419ed069f12cc3e1d0e011383325fe069b41a6f068ed2c1d6e59281064c01dac078a88226060ac18a34b8019ec1e6b072c41da706a8c1fbf07fb41ebb07ad4283323406eec9a48a14a81f65069e41b3107ed51b46dc1a7f077fc9b819b1237066ec1a3752c001faa67a38aa41aaa07cc01a7c0a713a079a81cb0076981aa2074801d6807ef96d42073b01a76320066fc6dc1ce8077f819e906cb01ebc7e21b406ef0007ea59e4d2a806aa41f2f069ec2984e41cff5b400feda3041a724ae075c81e68072b818e30a1a81de8076901dbc066ec19a6074801d6607ef01fea26f1b107fd81a7e069d81fa007d8818bc85ba94a049956c6629086810a0c0282e079c01e24077e8cb81d7a07ad92ac182e26506998bac407dd01f62064a82060949bd2c8b8c187d0018f573b621a041e7806da81b66266019cedd7692c1b74d92b043add9ffb648241079d8187f009620304ae4bfedf650e81061f16bc18bc019b42842863069fc1cb9074ec1e3d066c01ec1e01b2b066c41ae5062844b41b41faf073ac1a7d072fc1f33078e41d3506fad30728c18b87ae0eb5b318db81d6f071b4500b875705dac8e54b418af07ce0dc0021d4481072c41a2b0688c5075e41e7f66736475a621a04d94d84dc018e8) (cond (Nat.blt j 33) 0x107db81aba06b8028ae074f818ec17806ac9d07e90333d09bbccf8db51f01ab6068c000a0cc9b81ab5064c03b81f376e7001fe62e506b981f6c06ae05d81ab06c1fa24f6074f05e426e61ee0ed0a0c81ab401ad41f35078fc19e71f1065b0007f91ad160682e306b901f6a06ad81abc074e828b0064b4196f067981b72075d05d01aae335217bcba834f426b65f85bac1fa007ad8ce8196bd96ea2b04007f89ac8198cc028682e106b881f6806ad028ae065b45c81d38197b4da9b074d0aa81aac3330a1b81db6075c81da0067841ab007fd81ae4073f947a01c1df60a0901eac07980a8419b32b932706ab9ba41ab807df018f91030818e036247f2fc06ea0af002aa4b8497c81f7d0640028ac065ad3b03001a7f069f4aecaf00075b81d7c07fc88062f418377a44e9060f5d069f81fac681962001fbd0612bc06af41f6306abc28a9065a05b41aa732e0a1a41db1074bc1a33075b41d7b066f01aab07fc41abf073e4f77b00a9747041df007ff8d858b403b2dc8100b87500419f23c193e00eb8750418f007a8c1e3700ecb86048a49ec1aac07dc0912a614c641062d818304e20f87538041835069d81a64480077fc19a4062b018b322f75b963a0617190e81076ccbe41a752afe8fda6a07a3f71a8107a941b75009e52f0bb418a7001faf07eb5300dca63041aaa07cc81a7e2ad06ab81f34 (cond (Nat.blt j 34) 0x1256b5cee98a810f006a981f22001e336ed06bfc1d39063e41c7100ba742041fe2068bca07dc019650a2f819e66a20a3981d74076e82830075a81afc16a101fbe06ab18c466b800ba942041caf5a9072ac1c6b063b83b418376a806491b9d8e818f1001afc074d8283e074d1b859a81afa231076c81c6c071b9ada62e9d28100282c063d01e6c068ac607db019610a2e81d6e075a01d38062ad6c1dfc36231ab22827512d078d818265a60ed95480406e6075b01db40a0a99ad8f01c6407199df01b720b984280418bd060e828b1072941bff065c81831182e60c601064e4f841ca8062e406e306bd41d2f075a428270a2e4b3028e2062e018e86281c1ba1067f4193c063bc28b50799c585ed0192a074cc1fad5ab77a141d3506ba56917f96bd9a18e41c610718c19a906dbc1930060e1cc6982c106ff2e369ce81972a60b058f4ef400a2d472018e40c19f906bc41d2b62406df418eb13d7b00a2f819380a2c41e2f075947dc18b05fa0eda6480419e31fe269001e236bd0a0bc51819b7079ac28b30638818b2063c41dab078d41e690e80799c1ae506adc18802e590812aa07ea01fa606b89bcc1ab80629019eda9631090419e0078ec1b695f0060c07dc1bff06ff6df658e8106ae01eb05fb064a00067f01d7906cc41974067f41f39001fe8078c8282a141ef80a1c1a0a2981b0b9c1ae8 0x4321c4201001d03b21c601337073f41ab507ce5dd315368ac1ecfdb5a043b150e01001a740a3c41ba9078bc1b6106f57406cadca01fe7231db65429041e2a07e9801d4848106cc42e5c8601079c81a3c07bb828b2067a832150e0100c8654041fb00a4bc1a770095432041bf34b0067bc025cc84108880bf8cb56e80729069b028e90789c1b397f900a9835041995ac1fbe06ca99ae99508241654a42b041f7c24286a3be0c18b56680669ae5768ac132f01c90366123623218c650828100c864c6882c1b9da43a0432e4c601001a610c1dbe06dd81d50c60107af400798819f6681b2e075a02860068fc70a2b81e36078d01ea816106cb01b28066fc1a636e6063fc021d508107ec41faf07aec2877075b4192700a9757059a01afcc9da65a041b6b06bdc1eaf00c954204032d518122d061b0006ed020a0e01a3d22e1b664f00282506ecc19210a1c41d6708c901ba906bec1af306c94186a07efc1fab22b06bdc0078e9bd0283806ec81920079e01a37481f78065b428e6068e019ee6aa0a3b81d7a357b8b141dbc1396ab67906c925ee99681066d818311b607ea418775f107ac4d162079cd6c4196200b7431041e6076d76b661063e1995bb83b25520106acc06f00a0d018fc079d17a81a33381f74065a428e206c881d3c071d0507f98036e5c41074f437e05e806685ec97cc1960))) (cond (Nat.blt j 37) (cond (Nat.blt j 36) 0x174ba52a04894ba52a054852f4192b4f74fb7ee073ddd8dd90036dd4410a0a13e5da1da81af276b06cd13eddb81ca00028a10a2d4907406ad0197e07ebc2bc1ff52a6067a819e9520181bb366b073dce07ccd48c1dc1bb100dba67041fa85b3975b62b06e5f596c107c062e41d2e0a0901f3a063fdcf81d724f284ba52a04076c0a2c0406f06abc197907ea82a81ff02a10679419e406df81db807cb93f8196f0730a2f81fac073e93f01df2062cc1dbc2ac0678419e36a7062e10dd48681073bd8ddb85bd81fb906fec1d6f072dc18b3b4da52a04286e002879181b01aac37806de41fff06dac306d8c8a4183a068b0182c4fa07bfee7699681062bc00a1dcdd81b7707ff41b69101a828b906aa8294187c07fac296107ca5ac83065d13e13e49f01fa706ab819bc06781d4e58ac10a388bfdd8c283c0020a3077ac1a2806ac06a878807640a2d81aa70a2061e41ea8069c81de6077a828e806ef01a2007c9169c6601aa0069d01b6011a80cd5abc282400cb87204fb0b841aaeb8d965a041d6a33a67d27e67f3647a228076106a901fc1bb95a40a4841e3f06dc41ff706d8c1e3d06db41ff507a941a6f07c8428e5067f555836150e01fa654290428a326006ce49949edcd832e5c6013b72550a41db95429045da1f2e5681061e81ff900dc85704532ec8ed95a05de41f3f676074865c6882c1 0x400a48c3f489018f8068dc3881ead0a7adac41b2e6b3068d81e2f003f01bf0078a81ec1aa1223061a002e9d501060b01f2700ba7520428a8074e829306aa0a5b818f50bf06bfc28600a6d81e260799028fc078e81bec672078b828a267300ba95204988c981a2c4bd00ca850052f419ad0a2919ed3900326158106de418f8078ccf4e4238076e45cd2f514bf068dcc61882814b6735001bd60740ba06be83d4283b06fa41e2307de428fb067915995a4bb029e307fd41fef06fdc19ba068c01d35074f41ced0a6a41a2f0a2bc1b01bf9063e9ac418019224eb781db74e309e9d5bc1b7d06d94f1b9728565060c91dc006e07fd01af90f40a0e8286c7ad069a08951d8183179c9c1b6e07fa807b5edaf95b0407b367f01ecbfb65964101ec3fb65524101eb9a9407ad6bb01eb108407ab07ae407aa13b01ea5e94007c881b23001eed0e7643804007bac1aff001eea069f8007bf41aa20028b24c00a48c025d94c1001ee5007654704007bdc1af5001ef6007653504077a07d99bc01baa75ba62a05dc1fd019e172c77573701de1007b06aec19a507ed81cfe0c1d7c07f81bb83b6952010028a677606ae41e5494b06ee0607d981daa074c13ed307ce14a01f01d360649d9d0e1c19a307eb81cac0a1b818b90b407fe8aac19ef0a5a01ba807788197906ef81fb4073f01bb60a689499cee94a81) (cond (Nat.blt j 38) 0x42fc1a2f078b400c1a819a14ea4ac1003063067d000c19c1db900206b07fd00073069065060074072068681c419dc5f70748c2dc2d41eed1c82b1067fc676ed95a041be2fd9542904edc1b7707b9fb2bf66c106ce43b2a1e010a7d41f3f001901b81bdb060063601b1a497c82c9daea1681854a92b041b702aa073f01950c6010a40a8b86d95b041c6e06ccc32e18e01067b029efb84d92b0429c283a077f02ba0c6482c1431920b05eaee3650e8100207ae0018190029d94c10050a58c0141fae0040a6c80101fc01028e5005241b7b004201b780031c02ea1c81008641c76008182a50860100b0a6b00301ba600e0a7840381e3601007a8c03c1eb200e07af40341fe000c0a4b403029b600c7f200b071b00281ea900907bc00201c401c1cc0181fbf00506c0040a5c400c1af400306ad40081b3c001b2a0a4e41eb506fe449418fc0a40c29630a4fc02e9d84106cb5cc41daa0a2002881b281230a1a41bf7078c429293c1aa8063f818af22a061bc29b728207ec41bf52730f80a10a1ec192423176e2303a606c801e35573068b55a01e374f200488284e06a9c8a4708c91eec00a0341aa61850a1e41bf5078bc4848a0186d1c1832201d610e60a6f42937078b446d3c82064893b818fd0778c28e51e74ef3300669ccb819b90629818a367a001c30cbeda5a04f001a2806e80e849b818ff (cond (Nat.blt j 39) 0x43c828f0002ec2bc2a81a41a02c01ace0a106a401ce3074072f44881ba6477077e41dbd077ac1a73079e41e7b1c3b6a1a010f7b6da54a0429a311e06e844841e6f63b821a0428acb85d92b041da37ef001901f15c5a067d81cb6068ec00b507b0a90aa0a4065072dca072f51c41de5079d41b81ba0077cc1a6d0fc158e148681067d03f01a62954310906a365528100299e061116a85d92b041b780a2903e01e660020ae0e80020af070800613342072d4918b0f4002bc2a01dc2b01ec02dd944100b76530418ef0f0070a02824a86d95b041b7e001dc2a01c574d507d602ac83f007c81007de002e150016243402ea15810a8f01fbc6f80ecb6480402e18c01076d81dbc64b853a041e632039c1b6b503ac1e3963b521a042876075c0006a0a10a43e907be495f90ef07bf41ba9102001d81ac190d07906f247068b8026148c107cfc1a2e06d9930a1c52001f819c1841881b41c8b07307910f981ef6181f6e0e5068b81b6d07fe01dfe06dcc28b4076f82e148601068be14aa42c1068b4006407e79f06a07b06f0660710763e307bcc307dac1f39072857cc3a41ef706e8c20e2068ac1b6a07fd41dfb06dc01ef5076ecf068b4e068b05001a5e083068a01dfa066e828b0001a82a2106dd818e1001a818c1b81cc806c06707da81a2f3028ae06cfcb06f84286afd95209041b6206cfc1db5 0x400840bc4660040ac73236592810031c2e81a7f003181e690030b5069d000c29018f50030a8079900082d41e370025448000a70e10b00b50a406e0b60bc07a1c283b06ed85078841ce7069cc2070a81941a71066069c80502bc3802982c41b42d55073a01e460a0e802e1908100cb6440419f00cb8648041ce306ec95cbeda8a0428f6079f01df60a6a84f419ef))))))

theorem ok : empty (outer blk 40 700 41 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_case4Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.H4]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 40 700 41 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v582 : CC8.value h 582 = h 2 4 6 := CC8.value_turn h 2 4 6
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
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
        exists_eq_left, v582, v2748]
      cases h 2 4 6 <;> cases h 10 11 12 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v582]
      cases h 2 4 6 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2748]
      cases h 10 11 12 <;> decide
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


theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1.H2 :=
  OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.main OMACombCase1.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_case1Proof OMACombCase2.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_case2Proof OMACombCase3.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_case3Proof OMACombCase4.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_case4Proof
