import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-! Split the case by a decision list of fixed values: part i assumes that the first i - 1 listed
conditions fail and the i-th holds; the last part assumes that all of them fail. -/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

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
  h 1 2 3 = true ∧ h 11 13 14 = true →
  h 1 2 4 = true ∧ h 11 12 13 = true →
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
  h 1 2 3 = true ∧ h 11 13 14 = true →
  ¬ (h 1 2 4 = true ∧ h 11 12 13 = true) →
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
  ∀ h : C, packet h → h 6 7 8 = true → h 7 8 9 = true →
  ¬ (h 0 1 2 = false ∧ h 1 2 3 = false ∧ h 2 3 4 = false) →
  ¬ (h 11 12 13 = false ∧ h 12 13 14 = false ∧ h 13 14 15 = false) →
  h 4 5 6 = false ∧ h 9 10 11 = false →
  h 1 2 3 = true ∧ h 11 13 14 = true →
  ¬ (h 1 2 4 = true ∧ h 11 12 13 = true) →
  ¬ (h 1 2 4 = true) →
  h 0 1 2 = true →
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
  h 1 2 3 = true ∧ h 11 13 14 = true →
  ¬ (h 1 2 4 = true ∧ h 11 12 13 = true) →
  ¬ (h 1 2 4 = true) →
  ¬ (h 0 1 2 = true) →
  cupCap6 h

theorem main :
    H1 → H2 → H3 → H4 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro p1 p2 p3 p4 g
  dsimp only
  intro hp h67 h78 hl hr d1 d2
  by_cases c0 : g 1 2 4 = true ∧ g 11 12 13 = true
  · exact p1 g hp h67 h78 hl hr d1 d2 c0
  by_cases c1 : g 1 2 4 = true
  · exact p2 g hp h67 h78 hl hr d1 d2 c0 c1
  by_cases c2 : g 0 1 2 = true
  · exact p3 g hp h67 h78 hl hr d1 d2 c0 c1 c2
  exact p4 g hp h67 h78 hl hr d1 d2 c0 c1 c2

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1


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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,false)],[(2475,false)],[(291,true)],[(3038,true)],[(292,true)],[(3021,true)]]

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
  (cond (Nat.blt j 16) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1003f4261c4201004e829084201004e025084201004d821084201004d01d084201004c819084201004c015084201004c42cc84201004bc28c84201004b424c84201004ac1cc84201004a418c842010049c14c842010049410c8420100300fecb40400a606400edcb004006200edba604006000edba40407803b6e881001f80372e901001f00372e881001e80372e581001e00372e501001d80372e481001bc036ea4c1001b4036ea441001ac032ea44100c00edb8404006c00dcb8404006a00dcb8204006300ba98504006100ba983040000007f0403b6dd01001840372dd01001e003261c0101d00dcb620405802ea594100f00a976404007300d876204007100c876204006f00b876204006d00a876204006b00a876004006906600987640400670640098762040240372d48100000017c100ba955040740261d58100000027c100dcb42040600261d1810160098744040500261d08101c00b654104068029950c101800a654104058025950410140076541040200261cd0101000654350403801950cc100000007c10098724040000000f04021d8981006006542504010019508c100000013c100654150405001d085010120074212040400150850100e0054212040300150840100d00832120402c01cc848100900532120401c010c850100000023c10042102040000006f0400c84081 0x1006e43fb6d601007e43b72d601006d43b6e9601007d4372e9601006c43b6e5601007c4372e5601006b43b6e1601007b4372e1601006a43b6d9601007a4372d96010088c880261d96010068c3fb6d2010078c3b72d201005fc3b6e9201006fc372e9201006f4372e5201005e43b6e12010021e9007d07c4261d9201006d8372d5201005c83fb6ce01006c83b72ce01006c0372e8e01007a879c261d8e01005a83b6d4e010078c261d4e01005f026194e01006fc261d0e01005e026190e01006f86ec261d8a01006e4261d4a01006e86dc261d8601006d4261d4601005b826194601006c4261d0601005a826190601006b4261cc601005982618c601006a4261c86010058826188601007902e908601007882a5086010078032108601006f826108601006f031d08601006e829d08601006e025d08601006d821d08601006d035908601006c82d908601006c029908601006b825908601006b021908601006a831508601006a02d5086010069829508601006902550860100688215086010068c2a4c860100684260c8601005fc2dcc8601005f429cc8601005ec2d8c8601005e4298c8601005dc2d4c8601005d4294c8601005cc254c8601005c41d4c8601005bc194c8601005b42d0c8601005ac290c8601005a4250c86010059c190c860100594150c860100490484261d8201003fc261c8201) (cond (Nat.blt j 3) 0x1005cf2dd50a41005c721d50a4100daae9950a4100da325950a4100d9ae1950a4100d904efdd950a4100d884e79d950a4100d804df5d950a4100cf84d71d950a4100cf04cedd950a41003e76ea0ca41003df2ea0ca41003dcbbaea60ca41004afdd94ca41003c6ea10ca41004dbdd90ca41004d39d90ca41004cb5d90ca41004c31d90ca41004badd90ca4100c983f5d950ca4100394af36ea606410038caeb2ea6064100c803df1d95064100493dd90c64100bf03cdd950c641002ecacaea608641002deea1c8641002dcabb6ea60241002d4ab32ea6024100bc83a5d950c241002beea1c8241002b6ea1082410038dd94c824100387dd944241002fdd94c4241003b1d90c4241002edd9484241009fc3fb72e01008ec3fb6ea01009ec3f72ea01009e43b72ea01008d43fb6e601009d43b72e601009cc3b72e201009c43b72de01008b43fb6da01009b43b72da01008a43b6e9a01009a4372e9a01008943b6e5a0100994372e5a01008843b6e1a01006f03b2e1a01008fc372e1a01007ec3b6dda01008ec372dda01008bc3b65da01008b43725da01008ac3ae5da01008a43aa5da010089c36a5da01009ac3fa1da01009a43b61da010099c3b21da01009943721da010098c36a1da01009848f83a61da01008fc8f03661da01008f48e83261da010031b80021b9008e48d82a61da01 0x52c4ab18dd08681012bd4dd08681012c09bd95cc8681012ad4d908681012b11d1518c8681011c9952602c1011995261c281011914e61c281011890a61c28101180ca61c281010f94661c281011999521c2c1011908ed951cc2c1011888e5951c82c1008dd94dc82c10099190dc82c100989905c82c1009a98c5c82c1008f990dc42c1008b595cc4281008ad95c84281010c9518c8281007b7fb726241007bffb6a6241007b7b72a6241007acf8bfaea62410078ffb6612410079cefbaea6124100794ef36ea612410078ceeb2ea6124100ee32ea5d24100edb2ea59241006f4ed2ea615241007ff2e9d5241007f72e5d5241007effa1d5241007e7721d524100fcb2e99524100fc0ea2ea59524100fbb6e19524100fb32e19524100fa86a6ea19524100fa06fff9d9524100f986f7f1d9524100f906ef71d9524100f886e72dd9524100684de36ea60e41005fcddb2ea60e4100dd32ea50e41005ecdcaea610e4100dc2ea5d0e4100dbaea550e41006e721d50e4100ecae9950e4100ec2e1950e4100eb8697dd950e4100eb068f5d950e4100ea86871d950e4100ea05fedd950e410059ccfb6ea60a4100594cf32ea60a4100ceb2ea5ca41004ff6ea1ca41005d76dd94a41005cf2dd94a4100ccb2ea50a41004df6ea10a41004dccbaea610a4100cb2ea5d0a41004c6ea190a4100ca2ea550a41)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x403b5975c84b0405aeb65c84b0405aca65c84b0405aa965c84b0405a837f765c84b04053eba9c74b0403a9975c74b0405a265c974a040538a97b84b04057ea65b84b04057c965b84b04057a371765b84b040339530a98b74b04052ea96b74b04052ca95b74b040572a65b74b040570865b74b04056e365765a84b04056c65a974a04056a65a874a04053e568659874a040327a98dc3b040564654dc3b0404faba9d83b0404f8ba9c83b0404f6ba9c73b04053c654c73b0402fba98c43b0402f94f0a98b73b0404eea94b73b0404eca94b63b0404eaa96b43b0404e8a95b43b0404e6a9b873a04052c654a83b04052a654983b0404fe659873a0404fc649873a0404fa549873a040522654873b040520654dc2b0404bb87dcb2a0404fc654c82b0404fa654c72b0404b0a96b72b0404aea94b72b0404f4654b72b0404aaa93b72b0404a8a94b62b0404ee654a82b0404ec654982b0404e0659872a0404be649872a0404bc549872a0404ba639872a0404b8539872a0404b6439872a0404be654872b0402b3653742b0404ba2b1654732b0404ed53c421a0404ee2f676c321a0402ab765b21b0404e7a5b421a0404e8468a9b321a0404e365a421a0404e153a421a0404aa654981b0404bd728421a0404a627d654721b04027b653721b0402a8643721b040277657431a0404b3275657421a040 0x100fccfd4ac54b01ccd3fb5fc6222a90fdca68044a03f7296015f412b0ad2f356aedc8329043ee996010adba6c84b04a5351e80a964380460fba5480695320ec15a0643872b04dfa972192811c03e83ea2a6521068edc8429040321d1c1edc8729057a2e971d2c15353641e8dc8e76b06eb219681018eaebfb6681018e2ebfb2681018daebf72681018d2ebb72681010df727fa2c1010e58c2ea7fa2c1010dbae7f62c1010d58b2ea7f62c1010b7b67f22c1010c3ae7f22c1010bfaa7f22c101097a7f2e281010ad88aea7b62c1010a6a7b722810178509ea7b6e281015f0fff67b2e2810108d7eaea7722c1017f5086a772e281017eea772de81017e6a372de81017caea721ec1018c7b7e1da81018bf73a1da81018b76ba1da81018af2ba1da81018a767a1da810189f27a1da8101792ea75dac10188f2b61da81018872761da81016faea71dac1017f6eb21da81017eee721da81017e6a721da81017dd6daa6e1da8100ef56d2a62dd6c1016caa6e1d681016c2a6e19681015c65bb6d28100ed6a63712c100fdedd7712c100fd69d7712c100fce5d7712c100fc61d7712c1017aa597712c1017a2197712c1015faea7612c100fa6dd7612c100f9e9d7612c101782997612c1016fa597612c1015e69f72d281015de5b72d281016e19771d281015baea7212c100ee6dd7212c100ede9d7212c1) (cond (Nat.blt j 7) 0x1011c99cc4b91c11e19e59fcc98cb96a4ee8790b313d1b98f0a20630ba2ba2b44419ed721ce81065a6c874a06d721d2815f00dca538042e990e010b54318054ea1ca812a9fe87219040251a59a849519d1bd9c19d8bf4c95680ec46ec3729da0100ca871043941fc5fc484d9d6f8fb41d87f47ec1ed52a1ce810a9651804372996010740feca5804aac2ac3c7fa1cca41011bda850fd184bf55e02fc1e45cd9883f4b46766866e2f542b4f96bc6e7069341a81d0372952010ba652804aecab49e4fe429c1fd8c97a90edc86602c1b4c873a042e948601a5c972a07fa1cc2410ec4037259601011999e10d90e0bd15bc2d81c05a85c10f98fd994bb18e48481945b110f400ba65604827fedc7329045742e950601795989bcfbc6e69321ca8162757a1c842410bd010c10c8bb95a42c01a85a83f71da0143763863e2e5785958c8a0ed0ba6518049cbb71d0a410ba653805a07007670cb9695d368062a5c874a05783fa1d0a410b6dc9e87b04c16965c743a05d0e60ac101406a07042642e62f6352bc583f7292014276282e353e0a57c4c54e8c9d5f961a757cedc870904183b721d241dc8e87b05b27a2784fb17c00fe87504bef7279dac100c9652043f719601194a5c964a056c87dff9d0ca410c642080771b9d2c10002e951010ba5408042e950e012a63e61f40ba43080693258e81 0x16a5074602bc48838c3946804c82c06903983d0021d09c1643982b0429060ba530804188dbcce4021c80c1a64c82b07b7208241013ac5a50953a456bc09821080694f20ac1edc82190401793295354e76e84e53a35fe1650ff1f15fa421142bfb7250a410bca5c943a04a0bd325250e6086811818403255314e36e44e13e363a1610f22636383fd565659821a0594e60ac17998b24fa0ac1c74e82b06d7724e81a5c743a042cc2d69725d28101d52907366e07b4b94bb3775f21390f34e16e26e836f42322d0741e96bc161793a5bec7b45dc294eed8c83a88ecfd54f5f1ef22f2af0dca638043fb29a010b17a067e62600a9630041f6d772928134900a953004506465a843a05969d0e81060ca7e84b0402e6539821a07293a0ac13404fd0ba5318041849cae875a04a753821b04057a6704a94ab3675e21290e34b16b26b833f3f31fd0641b94b96eb1bd3e5007653104029d4c810a753180402d94d016b297a0ac1ca5e84b07fa084241fe84209058e608681315420a042d8c42010176327d1f51fcced6d83f42dd295a99ab0cccf9c7c581ad6a012500a97560583402a594011f31f11b30fec968042366195bc006447b3375b23e31ed4790f90b367c0e30e10fba76805382e9f212c1ec97429056cc000e874505291ad91d11d8cc96b43d02b86a01affa10ca412bb659843a042d94c601))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x42d944201014f9cfc7907e8fe99d5298ac15b1df94f06f05d89c10f9ad53911e03945b803ee99010e52f12b10fb6538042a5bbc4d0053b73c5393f76721b917326500a954704912366d2721f443a6b11692ba5bc7ae0087327041a5998cccbd40321d0012b06fd6a56eb0bc0ea3381334d23ac4306c28c5d0cd886b916db5d943a045a76539cac132e1742c59ae9b1d2c1003f54d1cd54c8fc19ac6c85b08f999c9b07b90d1aac58cad16d9ea01884bc5bbb721ce4112f385a8e9d980aad0adea42dc5bcd07e3317246b458a00a954004cb0bb99fdb96d7219281331166b5c943a0458b2539cac100c942304c985bb7139cac10a64208044f2e9b712c1003cd4a86a18154a05918ddcad0a9a844e4aa840753286fb34585fe43bd0885999fc494e814c1cc5cdcef84c84f43acde8e90ee05c85ab2979cac1403fb292010149549c6943c3723f9ec13fe1627273e263d13e23e1e012227e0a96538044fd8c88bd8e0480de44f14adcb1cc8ee56f5e8002994c41581dc3ee94e010b66a2375653870b054d9082814f913f2f9133344a93952ec2d0c42016f3b4d953a07f9c84241b4c863a0767a19681863e72b0401211234e81241200f90dc95480727a19681a4c863a07fa18ca410002950d4112a6a7129013c53ccebd8a85c44ac8ac3fb1da015207322244f86f96ff3a642c6f31ae0bc0b20aa 0x1643c82b045bc3bc80a9431804fea50f20ac11b1f87432906d7725281b5c974a07727e1ec1016d1ed48e89c16c91c1bac8c87b0af9b9d3b95f83c61d0c4241601825d320ac1316420a057dc80eca6c943a040060cc591bc8fb438c58c05685ae7af5ac22c1e826a46a6e51e60e30e70e1008721304fa4300b543404584d210c850c03ed5655ab7ac26762d7ff13d2c34310ba63180403f106c1e75a97aa22f5a74656e02271e14e362ba6c843a069b21ce81731820b050c6082c10a9731804f93b65cca4117bb5d974a0400641bf5a17a22274bb6230b5310804150c4201429743821b05ce6086810a9743806d765ce81ed9742904057977a5771f77c6cc7fd0d5ac06c4a8c18169dee4aad1e5bc06a0be55fde81e990b52cc3f4ab4bb4db43805c4388c1270f30c2b82c8021080c10f70f80f9015ddde15d50cdab87d46bca85aa8025d09c156073b13919ac42e9d0e01742980b06e9f20ac10f363a721a043cc056f57142d6a81ef1a957777877e4254b92e312a27f7720f9a74c82b042e9d4e013b5015b15d1dd5ded0895b90a9a947b0698a88037298810feda6805913500fdc830403fb21c14b22bc1232785787aa27c76b2744a45345ec0b665a943a042a42d83d50ca602c16e90f0da7e84b042e9d4601b5da73a045a73c82b041e41f50e6082810a2517430a0440145cc82813a8) (cond (Nat.blt j 11) 0x10609988d385cf08f4cf4afd495df08d0e95de96ad8ac182c060c92e57bda9c18796bd0eb56523f2e12ab31fe1ee1ed9ec0eecee48e6d5320ec154a973a046f86fc780037294810097327051a699320ec10601e3732980b046f82e9906012aa438b4da63a042d5042014a0416320a044b9c130017e17e89e03808d02f48e1feca80ad988018210609d2b94d16d97919f1b8d6d02886dd31eb1ed1a92aa06d290d91904b86b84aed7659281a5d964a05d942d50c2015d24792a31ba729810a05ef50d884281edc810906cf698a81a62c81b0400b75ef5f77f87fe4a50791ae5f17f226f22b2ad2878879019003b721415aa17f00ed8730418350fed768050c02c48b12a9c9489ae97212c10ba1b60a30a42f772052766f06184580506eb53c82b04185ef45f81b05a46d74e82b042d6d75d0e814878935155800af5e75ef7f07f647d0711a65e97ea2672232a50ba6508046e46edb5a21772720ab22626e0b51b107e07f4a46ff2202f26fb5b2062f8c165d94e82b0437346552a5ca811a90178c9bd09d795f989aca856bd99c18395f317728b1790f9210c6602c14a97650e81b6d943a0419c3fb6960173e06e26da63c82b0500da63180401a75be7bf5bc47a6f523c1f62e84f8660060c853fe186d872092803ff5775bd7be5bb23b1f72791a64796f41f52e74f763f060c513c5bed7719281 0x1721c80b04031d09413a50ed65280403b5950167754672372132106292eb71d28107852c7ab060b69371ca8143a972a043b690e01001929771d2812fd6e9062990062fdad4cdc036e94c1a54b73b0696e5d281061b5a901825703b6a5a013bf72a771d2810eda65805e8a9b71d28194dc72a05ec83b650e0164dc72a0650edcac10ed643805ca45e8c9e96e5928101b8d56bb061e0032e1cc1062c1a98ca0032608c1063aded002a5958143043842854dc72a042a5486016f40da9658048a43b5506010ed5438065771ca81b6dc72a053bd2a57dc3b69520131fa69771ca81220badc65a05bda92e5ce81a4b963a04036e5c412f5ed9f87b05b883b655201954b62b0406eb661639633631062b81873060e818345fd56d4ef2b106181da89ad39cd947f03a44803a8f7a21f4063b50e509cb10bbc3d87f49c47fc8f11fd1b57b418267be62f1f61f71f81f91f22292e31fbb4d963a0658f20ac100862e6302ae31dfd6b89b18d81837060f53907c47e418314ec7672683682ea5307a723f3b07a56b222b26a12b26712a4a673d238263168a5c863a052f49b418207b00086327050a98861c2c1130b5d963a042a588601d96e72b0401f26292a7563627162dc8e72b044fc226212373512b0189589ca944f036350619d38dcf88fcce418282e300c8724047c04e48b929000f26252a31ee0bb0bc)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x176f5b57275e1060e9bbde9ffb610a41066a73d82b04f4354754f3a65d82b043b729a012f70eda6380480c18395622c9fedb29ce8100ba74d82b06db1d0e810ca7438049eb29f60ac11a701cc6602c10ca73180729f612c1060bc984684a889d000a52e42e653552fc74d82b04300b6531045c8186e30f16801aa8596d71d0e8113a2e701db02f1bc8dd1ce96817c018653aa6ba772762063fc2a4ec0032ea04100ca87304187f061f5ae9289280c803a8a9d52a58e810e82a707d4cbec3b7296010ef5323603360043100043aff61cca41fed8329058c6602c137ca64d83b044f0329906015680ea1f7a63d82b04701cf82c0192a07e066bc19a54fa2b0d87210905c86082c1f872109040321094172efed82090547777616ed6e10edc76804fb9aa0de0d88f989fca98c7ef009732504025d094156c42e0eba658049ed5bcbf5ad43fad9601370c94d82b049f0606098a8cb801f12ad48d9c69765ca8106184286d3258e810ed96580658f60ac100281098a9436a5ca015630630ec0af7fe061903f2d725928100dc971047801e898e99360ac17f14f8b6ed94a0488250f60ac153a972a045f0182c01c981e0cc8196d00721050401d081c1065d401cc81c16fb062e018818f16e9b74c82b06dcf20ac16e5db72109041814d3fb72024132dedcf87b05ba25cb202c1973c80b065d3202c1 0x1954b82b04182943b1c186a06095e868ee58a81a54b82b058ad00a5430804d8a59320ac1962c81b04ea869007f31650b6065a9cc4193e1eb13356b6fb7b900cb871050e002a594811356271277e9068c5ccd0c4fec02e995010bc37d3eaa54c82b046bbfb61ca4154394c986060f5fd82a6d5320ac142717bb3ca62a057c85f05ee98b606c1fed810904013b5fdfedc81905eca5cb206c1004e1db98a018a10690a9730805de51eded57edcd51f52f54ed96a5ce8146806a3602f62e206b007430204ac05068a1d06602c1749821a04010c40411c1a40131621061e8189185cbc32eb061f98e9d06811ef2e32e2004bc7cc2e9d06015a6da7420904194afffb6086412bf2bd004ad8fc18b472900753210401d4c981062d968c0194c901ba7c83b047ecca87c43ae9da011f13ae1f90721f3a75d83b0407b27b4066a0491ce98e00261cc0149bbcfc5d957cc186c0784672ff73d3bb0a9721806e5f20ac177b7a70659019c1a0197f77f5e50eda76804197a0777b60ed065f1dd0032a08c10ed0ad973c82b04a3cc42e0082105058e6082811b20ba63080440c2fcbfa9b610e811a82e156c177324006bc2dcc420172e5e8061846cd0d1ce90f1bd90f91f93f196a086812cc84aa47ad32b700ba7330478078c79879c077737d0600feba5804dc00065dc3cc025d8d8153e067b5cd10d82d948601) (cond (Nat.blt j 15) 0x17714e37a13828a152dcac14e6062b818ac06cb8dc76a041b003b71d41fedc70907fb71ca41fed721906e1b1cac1854d72b041926064621c70b046e153718a8100789de075e0062981aae5ea5f65ee066ac1aa8060d9d992e019e7066c4cadeb97d0032084c10985438041d7fb708641854dc2b041c12e16e0258842011001bc063ec19a5060b818301edcb706c11c01ba770060b9da1a6ea7b616810ea9438056e96d2d8b706c1b72c10b07fb704241006d3fb721e41463061ac18a106781d87b73ddac1768060901a7e00c8725047516f57956bc806ab818751a856db720a812019655e011ef819b5065f690ed8ac1a4dc82a045a801ad5a30dc6538050f019b906191d89ffadf720a81a54b72b04684d06a9cea5dc83a04193e7af5e17fd1375630dc86580403218d41009863005690186a54dc82a05ca51edccc2614860185dc82a04576f605dd1f403b6150100db86107b63ddac1005fc37208601069ec0320c941b6dc83a050b0186a066a4250c8201064e94e45d83b6a520100db96106a7719681ed9f76b045a03b654e0195dc82a040060885d1ca9fa05895e81a60451a06149b968152e1ca8120186c76973f3352a6065e019263697a15a3060fc5918d65721ca810dc95380407fe17013e5767267e43519002a5950100cb87604032e08c17f3068ec2f81972065a1ce42a550e01 0x1069adfc02e1761a4fa0ac4ea6c19380648adcf70ac11e86258f70ac12402e1ccc1873dc2b04036e1d0153953d0639d2a42a58c2010f9139007630104036e08c1873c10b043e43dc2b43e818fd27f71f780260068ddf060e818e83923428a1cb1c6c17f5062c41a64060ac1a34068f0b0eda938043b6a560163d6217bffdb7219042890db87219042550c20100fdb840429418a900c710305f91bc83f6196010658a19370ac1001936235068b14872c21b041d81a292ba060b18ebf21c86414b31b2964dc2b0428138818ea064800321c8c1edc721904182a062e3b6bf22c17e3068d1fec19fc067f9386a5370ac1061cb8721905f471a5b873a0438401d90c410eda5380721d0ca41a54dc2b0656e1d2810e00638daec996e771da81872c10b0692e58a81070962dc1b04063a06584406b8819ab081b2a0610af06f00885edc1997fc18e563900b732505b898b0ce81aec6280087325058cc193e7ad06e061c5ecc182d4dfac19e0066f96ed10a954180436a552010ea9548047b59e92b92a02ad8a81a92b01d418eaa4b873a047d8036e1c410a20a41f895dc62a04830f1ee0a96318049fc7210905c87042c1ed8fc7b041843b619601863dc1b0401f228b3e18f1cac1064ca92e18e812c01ef77d79e85e8c2852d419fc076078a9dc76a057987007b5e8d25eb062c58857e4192c77b701861)))) (cond (Nat.blt j 24) (cond (Nat.blt j 20) (cond (Nat.blt j 18) (cond (Nat.blt j 17) 0x172600ed985055b46bbf21cca410f36ba0e124294c42010610019e1065e0ba81a6b06280193e0edc748043a1c841ba12b806e8c1a600727ab00c7645040371d9012b51372386bd6ed065b45e9ccd384ae49dc5ec3a81cc029504814e41a07aa17c0eda41804af94a490668c19b37355b50a543180418b006a8cafe9371ce812e5732c80b04be8000c764605d0f20ac106a901aa227f964c83b041a82a590601641c80b0402bb4a972f00c742107fb710a4100c72130419f70087421043c0495c9d3ecd53723696dc74a065b721281c743109041a019bdc8742090430bc76b335872c20b04284600ac65b710e8196d843a050c7082c11bffedc20904192f874dc2b040fc8742907f21c8241066c90c5c82c1001a6c060b419ac066e98c4183100c8745041fa1d3086c10dc9638047531720b042994c601461c8431090610f082c16f23710a65108040332490f4e00a6534054dd042810a6310806107082c1639841a04027806e801b7d069f41a6f069a41864060b018267f432c0e735b91cd831c84201095410804295042010dc6508042b5fd99a8a063e9491fe81aa1062e0197961ff14dc842810a600a6502042994c2010a96508043b69420142e068a5dc84a042c210f086c1009b01a6306b0c18f20fdfedc829040068c49a81a610692f0061899c01820062f1ff81a6f060d81a37068fc1a69 0x10643108042610c6017b35280087437055a8fb4ef4fbf725cca4100cf81820065d17d98b018ac067d0fccfd7725d0a410ed725ce813ef7f43ea3e5263001bbf26a3f12607f72613e9262001b317f87600eb00ce56981b6c06d98197f3c19bf06df00321d18100cb84305aacbedabc19ab065b43b6e1f20ac162a0bf2a71ea2e606bedfe019ae00c974304bd8bccbe83b69460106aae96dc868100a6512040190c841b72c80b0445741ea964b82b054a41979659721a048b80066ecbec1af247077d0dc964804f80cb9f904d4006888cac19b7069d81af00074321055dc19607ec066899e01bb516b0b306cf41b37065c018d70fa6058c1a336b4a5b874a04b9c480e309b85c74b072e1cca4100cb8770419e606984700db87306e1f70ac16a21e50780e8604dca8c1bd5a1dd0ee1cc7082c17bb96dc73a044ac06ab5b35af0e52a067f141b0032dd0c1069e419745b6063a83b6a1a01068a8187f0019202656a1d2815af0e100bf01a7f0095434042550c601062c018a276a065b002994c8106890481d9e1b71d2811b90953108044901c018a3cb8720904196400bd41a26341f81a6006eb41a762e472d0f4302ac197b5a5c872109040321d0c1066adcfd9f43d81fd085d846272794dd77637a9004310204f0616e0066c8732090721cc42413280076311042a03e00065e8bb81a6f062901960) (cond (Nat.blt j 19) 0x107036b074068e9494cc98e0ca0037f068b41a2f071b5fac1a2506f88db19cd5b5fe435cb96a0f20ac122236c370061888f0d881a34066d09819b08f4be15f1898b8c196a5657ee15590c8c00688c1be036a67156b7f17f722f14f17f1c1ae224217c7a9069a48c95cc196906ce8037c06bfc1afb76a56006d841a327ae060f85001ca306dc8183922800de81a2006ef4d9d9b88b0197022f36c060f88e0cf95a1fb92a04ac32a5960106fd419ed2ef26e4e24e838c99bcc1ae22aa2419f15730dc943804fe45a9c874a065b21d28106aed6ea5321ca817e52e60019fa06edcd859a1589fa01bf0067a0c8528864292e54b942b7e262c068b819baa5b743a069add0e810a806c8c182a37417b0019f706ed089596e08281068d83008742504b812d1ef520019fe36e060c01a24067d01bb12b4270b6c874a054c41ae206bb1de4af92c9ef4800db019f206ebcce5980cf8183022a33053a7e07e647a0fd37912200dc82307720842410087321042cc19ff065fcfbc1923063958dd885ed5edc8a0b8d59d7c56fcad49e88a8afc03720cc14ad2ad09ee0b52e180064cdf8473fb7b952e57152b3e42093f43f6001a733660076421041b28701827065ed8cd4ac1c295fd06df01ba4637062cc1b7a06e881829067ec1c2e00864210418e076a7680f55324723282be7b25ec2752252baa6d874a046 0x1677068f418a3062bc1b28063cc1b686ad3ad06cb9d950a97897916ccce4e8c19599cbc043306d72be060b41b3e06e9325f60ac1dc9720905684cccac81dc28007e40600018ef06d919cdaa4243c7614265af3350616310ccb1f8df001a6a062a81b2332f069801bfd320321070e01caf06c9c25746302b5001a693b9062a41b2232e6f506bf81825072d01a3f06ff0e981c35068b5bdc2dd486016702b76a6401b7d2fe2ff070d9ab0187a368fedca89041a2f3695a2975c82b040325c8c10a97538042a5d46011ec2890f500c9747051a650b202c143206bf81825060a545d0828156a5b34a4090a91e8a9c1b6b00ac91f90f8c5d0828106531080596e9ce8100eac1a29061bc1dcdc1cc4dbc006dbc1b2157007a07e001a393a9141b2a7f506ba01a2f06fb0dd99f4bbc19750818bd66106cc9dc4ee48b4c5772ee0608c186b2ac0688403a806fac1a62066fa952e0ec110032e0cc1001a33068d41aa63a57f1068ac1be82eb2a72393733720708419f967906ffc1c737bd7ab7a91cccc8dc1867335fedc8390469c19fc57e23a2a723e069883a17a19d05e84065c1dc81b630c1a74068f8dfc3908f0e982c04c0ef0cd7e1cc8241019c18e8984ec968003a1068bc1a2706f90db99d41c6f36f7a70c186357b23b5e57f12357ed2331a4237068fd9c419f94af7ef33106d980150c9810bd)) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x13aa062f01c7413b13c742c80b051c429c2a18f41baa0949d7cc18672b33fb12f47b22201d81965d0e81174176639721a056a05f003f506ee818b7069b4bd12b01844dc8b82f403f46e26ac4c1a6c062d81aaa0dde91c57a01b7364200a901bc0063881b3b072994d030803622a206fa00069f81aa03f0071d09061a819ee352bc025d9181071a4e0699c18b1366068c41aa5069d41c32335336071b5a9c1a6d062ccbc1af4bc4ef4ef1b8c2d819c1bb45f95322ec061856d402a5cc81b6c973a042c8029d0c0106dec1b7f097c4d98ec0183a53e67447f07337133c46e475001a79063fc1b7426f77d062ec1b343603b9060bcad2e9320ac16720eba438040069d81a783e8062e01b31071f14a8cf5c901b2d4a515ad870698018aa068a9cb17901c6233f069b81c2b32e32f07199a801a66062b0ba418fc06dc49b1de81ac19e62ea3b6072e17ad2f03ad946010738979403ae9901005210204ca99b56e82f0b88ab80069c81a743e406ae818b406cb4ce43068f018a606899ca01c3e33b069a81c2732a32b071899f01a62062a0b95c80ec41c60068e1c8818f806db49a1dd9ac8b98ec81cb90075423041bb606cc018376c1cbc57d5e606ea0c2f32be2b92e066b2ac00f8818b206caccddbf81b2767a724408062901a247261118c0325d141060d7725082414b4440069b4efc5062841a75 0x106699c9822f60ed3b25a16e032d001ae743706af4c1ed069e4277b071e8df4df81cb5069b5bbc1ab5063ecce0192706e81c9419a50ed060f41c2e0ee5a8194ac1c41ba40725f16bf3ad3684f27670a8524010d81abc2c7b01a6c064981b7f72406ae8037210c1fec842904d941c3b6bc0feba6804006b890c81ab81c7a01a686ea720066801838070a43a568d8d5ee0025d08c1066a4bfc19657f906fd98ec1c74377378072bc1aaf063d4cc8192106de81a730e73fe72577577752506b36506c6b93a736276176336600a96320425f05bc320016b93e7729d0a414fe0ca7518053f8042c06ac9906989306dcc30087420042f42bded4006ae10a97069c01ab0071b41a60443d1df818ec06a89db0032610c13b93f66fd070e8e06b8c1ca5069ed90a106fb884aaa97c84b04187c0750763275f61aa06281df869c1a72060f979cca01bbda5b973a04ca81bb24fa432c80b07e10c8241b7dc43a07b73e12c1010881b2306aa01c653ef3c1abc401ba30fa481e81be7070d41c2f069a01a38243b1dd8f9818e46f6070cc7071f81a7606dc4ebce2060ea23923b3b3fed742907e1d0824147ba6d743a047d42b41bb02198d4b57e65931cac1061b10804d089d28003fd06a8c1c603ea6f1281c2e0dca968041ab6068c8c074281b7d22a5f20ac1071dc1a6f06da8ea01be006987fb7212410e476e) (cond (Nat.blt j 23) 0x13385b436417ea5b864a04ed91a4ab1bb0036e10c12b06e82ae062b81bfb064829b7212810a953180610f1cac1062c696e10e81070d4006847f2c1b6b06cd41ab51419b318c681c28066b41ba8060a4d80faddaccc44e31d360ec1ba6c83b055ec1c2e06fd018ab0629c191b842069a41a3f6e43322fe062a5f06ff15fc006547c00edc8405633c062a5707191806ac419af07090f9c4d003721d41066a1d998fed8739041b65070f81c38066f418693e1ba4c83b04be41b666aeb619681703ae9520147e6ec640791d41ce906aec1ab9066a41965072c1c941bfe06ef819392e3dc8742904f06d801b2a7fe3266625a2332063b8fb8ccf721cca416fb6e93343bf3a4fed8719050381c3b06089df81c3dfed710904e06fe01bb6c94d72b0418f8063d8a0a95108072575c6c1141c33070ac19b2060f2d3254e812ee0a9540804187c38192c06ffd1061ead7258e8147338046a068d8187c2ff56d061d81bfd06db41be9061e81a280c9530804ba95eed7619281061c9abdab004119c03721cc100ed87504c981c2efed720907fb61c2412b106be41b2f069ad458c8281516420a0418eb2e2061bc186b00a951204037218c16a312c1b25b5cac14660c1a2a6a5679a5d864a040071841bf946257200863250403b83bd06fdc1bb90689818662ef002072a4043806af81c7b42572c347b83b81a6e 0x14351fb062c4bc91a259360ec122c520641c20b04a808ec00af4e60749c1d2b1e1067d81b38068181cab14e9cbb4cd1dd81cf34a806df86f85821d30cac100db83307fb70ca4142f061bc1c6c002ad388cc1dc81b7a07084c9cb841de12e30718d28804e107488470036e18c1fed864904d801bea06a8404be06efc29c1aaa06032c76e073ad2801b76267073fc1d231b9067b81b301eb22837f3ef2e56dfb024dc88ad0192e2b61fb1b6012f42981a4183122732d00c8421048901a382651e9064a01aa806199fc08dc8ccad1cf01b3200ed964043b658e017be349a88e48f83b594e0100543020473a70054102048f42dd442010e10cbe08a88ca1d7086c123806ee8022a5f70ac156a012c81ec183c22973206ca08807f01a2ec8741090431418a3639741a059888d804af078060e48a819712f12231fe236229237661235001dd2b8183822572e06c908a5a060882e19b41820974dc2b043ecbbc8849848b818ff57e22f001d52b01a78601ced1f63bd24182047b361073c469c19bc06bf8db4acc9f0e2351b92fa73c06d919e96e818fa1489c88ca907e9cb018fe42b13b7084241b74dc2b049e44e04e47801c3b52c2632b3012a41c8bddce41b611ef23d1bf2800711a096d874a046e9098006f4a620bd1cd81b3e072cc8bc1ce7073ac68419b606be01be51382a5074e018300709c1bef))) (cond (Nat.blt j 28) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x123e743dc2b0401d080c1a87dc2b05423906bdc1ab71f75dd0ec86c196ed74a05151eec006ff14d002dd95413752a700cb21304032c80c1065bdd46c82c10965108040070fc1c2f076901aac076f81c77060881a302b70617b6074e41c6d1e032d070dc1e27072c4259486013802dd854100b7635041aa106bd402dc844100b743104032e1d41075d9ef01c332282ec743c72b05d0f2cac122a26ffcb210905eec1edeac3b6a1201226b43dc2b043fa5960106c981aa27fe096420804006eb13234064c939cbfc1ca31b2070a41c3f7f45637b006ee0aa5ea01d2b0ac06dd0d972dd0ca41061f4187b2e3071e1ec54a64b72b04d070a43a990e01cb8642905206da0994c981cb6e3f1ec12e6a9ed86a043faa560100feba407abf6da81eb8fc7b06d9370ac100eb864043ad90e01013c9e909ec1aba06ad1ce4c94d841b8ca8caccb590f1cac1070caa771928132d070d653718a81002dd3b81d2f074cc7a419fe06d801c09dccf1df81cfb06e9857e22f53af2fa070b4cccbb4d2f800b7425041c70071b81cb2061ac18692b10719aa7721a81864c72b041bf606706ab4c36c001be10b306fed3a81b0ce1de81ba206ee09cc1d2b074bc79419fa06cf01d8a077b41caf072b41ca9076b01a2a4b9247dcae8eac1936064e0c8cbc4bb4bc05071ac7d89d87f4192200c7641047e06847e47e81aa5 0x102e131cac10fd0fe001c28071f45955f02bc18240769c753e060b81d612735bf060b01c343252b012837206d92e990ca4106cf4dcc02a591813e9064909c81cbf0ea9658049cc1825072d02066adf815803d42acebcec4ec8ed8ed01cba001c79161578074f4db8dc09c0c84a949b89d419e800c743504bad8ac9d4013f576071dc1d3b0a95b9060981c2e2ff7fe076841a4a8cd989b0ebc236c06d801b3e067981bea3a927d07833a063d0013e575077ac1af3078941cbe3e50ba2bd061a4bf82a1ff41da00728043390609ea5b712c1141ced381c7d079743c21b041bbf0e9270001df413b572069d0026195813b2061941d36149b32e1d0a41071e41c818ee073cccdf2e150a41743c20b041c2e2e226b015b44d81c780778c1aeb077f41cb63bd0b22b57b80a006fbc19612f627a061841a6f06ef5106f841bbf00cb74704f3ae2e06caee10b082c10c1e270639c1aed06d0974318045064b0192a07484b18ddc720929bf000096434042590c601b43c21b041928073f470ed863804dca18ec86c106bc2e194ca410963108042594c6016f300186a0719c19ae26a2b3067e21b710e81071f000710b5062e818e0072dcdacca40070cc4994f41c3407006efc1ca63ad0a22a50618c1c70007542704b949a401d484c13c192f7e30759802dd914106bc01aae072f41da51cabc1c6323d) (cond (Nat.blt j 27) 0x1001caf1a25b91001d50cc10eb070e83d21d370ec10f5016d85fc3a57e41866071b8cfc1a78060f81de1070e07079b81d372f33b52e33a6320068981b3208b90cac188fe0ca95e0c9418683300674005b517e18bc8cf81d363b42e2068941ce03a53ee00a54340439c1cbd0cb80af418ee062a0f8403b619010fb06cfc1a210708cba4af8cb0017b070f96c8394b98193c531073a4333b074ccec4afc19fe33e2ef068881e6c074a5e741c20b05fd4c94e8001795b0075d4a9c38d7cc1860071a0ce41838076ec1c3213c6d5c8186255fd0d4202bd2fa2a60f57fb2f8062d81ce31803210cc1cb8432904031d0dc1064842064dca95aec9067ec01755ac0bf070b8e90c84fb8c80d80cb419fe67d32e001c375ab1740be070b41d705907ef20bd4fec3c0bcc18b1072c17b8183b0718ca85fd81b2737b3342b8060cc1db656d060f41a6d2bf1370984308049a836cbe0bfe9ae1d6813eb2fd3250cbe018b13237680f032832c73b016a01cb1064c8a81b40bf018342a5005c0ce1ad4bb419f50698caf61cf086c137b005b96941c7937527f2a207380f9cbe43f4a8d8e40070c05b42dc182c076bd59818365e7060d01c3c32d2b80738c8d819ae078d8192e073ec1ced43631ac918948c183006880bc048c19b4074e472ed3ae0fa00fc87506e1370ac10609848c3fa99601843dc2b069bb61281 0x6e971cec136433d3a0007bc1cb4075941e2dfec87290403b261410ec96580440619c1a736b706aed0b325b60ec1b96c83b05c140c96d74b072e590a41643ae5960100795b070c81968075846a1be81d73070d81cb212f062909068b81a26068a19d402a50c01060fc1df2075f01bef2330709c1862401868bac864a06e531cac1ba4c72b043ae94e01524383ae50e01068f0187845aa526f95069c01be070ac1be507bb01a61068f41a2107ddc8721904187e006f05fd2070a41af306c9c1c2d126061ec1bbf06cec1b3906cdc19bb077e01db4076c95a818bf0a96528041b2800dc735057801e41bff00c873306e931cec15e0061e419bd066fc3fae92016ef3f1077d45e41a3abac965a04183cdc7210907b27ddac1dc8f76b06e571cac10ec9548043ae55201061a7aff72681c8fd76a072575cac1fd72109040071b97886ac3d4186a077b41c642f616e36b625061c81c7a341ea606cb01b2a06c88484bbcec819b6068b8feca065b15846120964dc3b0425a35b07af325061ccf901a3b066bcdf0aeccd4ae4cc0db41a77017806a41b2a0ff3b03f93692ed068b01c32070d01bac076841b2806ed81ea4061a01deb062d0fcd19ce90197c06bf01d6336b067e0bbcde32dcc4241333073e8cb8ae41a75070bc1cf806c8619370ec13eb00031cc84100cb321041a35067f5ea43b6a46013ed)) (cond (Nat.blt j 30) (cond (Nat.blt j 29) 0x45fc18f4073b81c3806ec01a3a068f01e71078ac1e2900a9542041c790a01f663c00c73250428818b907c0640a40a107d077fc18e60a5069e803f61d411fd0a70a60030a7071f81b38076c47d01b6806ed85ec1cea073903c1906ee019f2069b967aa078fcced6e80087cc2981c7d06d9c5e81ce95be501c3906fec18f107d881e3e0738c3bd84c1bb7069bd55b933a001d3d1c7c82941ca406dd802e9d841071ec1ca107aec1939064c41b390f637e06fe41bad06dcc1aa1076f81d6e078f01de8078a8a00dc32504b166067881c2c16c0a643180459c3c403a9d90133abf71e81001d61074dc1fc1c76071f01c7e1ec06e07894b07ad81934064b01b340f100c763304de01bf306db41b6b0709c1db80f90964308041d6700dc635041e3407782a7b71e81b8edc7a041d66cba6429044fc3a32dd0c241066dc5845984f41ca5167eafdc6a044fbf7084241161163001907881d41c6c06cd85a41cb86254eb06207cc429948601116b003721dc106fa018be078ac1cb00bc141ba4068f03a9946015a5326007ec6f81c41c6806cc818818c4066f019fc1bf0ea65380418bb00ea964040074c07e00371cdc100d7635041b01c637419e16c6e41b2d5fc4e2077c81c67160062d5cec2d418b71ba00dc8370403720d41074d06b8035d0d4172807684f075a41a78fdc872907721c82410d4d41875 0x65ae1d681079ee14f10ac100c8755040061073cc196706ebc1d3900a95c065875c42b06e1f10ac1076fc4c81b324390022a2792c40081e7b001db875241c6ca81adcf601812b40190c941008643307fb590e41dc87439041bed079e01beb0ed6518041962074b81bf0077ec1a60073d8193c07797fb70c24106fc610b0c2c143232100307cbc00cd52b00406ed40281ba200b2744fb00b076fc0389c90900381dfb00d078800301e2100c0788802c1e2500a078a00241f7b009077800241af400806bd401c1deb006077b00141ded004076a0cdc00c1d702b800207db802612241ab064802dc1d2e072c81cae06de13667491064888941da106888186606bc88981db3282941c01c41ae447b069981e3d2ddd81def368141a6406ba0183f3b572c5fb063941b30dc7310905691282e5b1cec1dc96329041e42c0023d0b3072a8880d063f8f221067f8186206bb88881b74663182841ae0477069881e39075f4e1ddc81deb364cba63290538c1be133a32a7a106b841b01ac1cad074a469818fb062dd1b96c74b04fac1d8fe0ea1c941823228a5b963a0772590a4157d0ab008e02b88063e47f01d78247ec1ca506dbca63e076b84078d149371d0ca4106a81db019ba00a9434041de4072069dc1c33062c40235076ac2ac5063d871f9067d8183a06b987e81ec61f8072881b6c63b072981d38) (cond (Nat.blt j 31) 0x41e7c070c461c1e62078e018f206eac1eee3a762a3a62e1079b807320af0c1f6106ff819baba5d84b041e7a662002c4289cc01e42bc2a02e4be418fe62b1403fb70c10758c1cc1bff0709c1c2ddc84329041e77181e33063b77210824106e941ee83a13a0624079a0aec00ad07e0a30ac0b10ab0b02f572c07cddbb819be427070f01d7e070c81d7862d063e849019bc075c01c13068a81a2e068b2a5f712c1b87dc4b041e730a752180491ae5f712c100b9753041d6f0a97508041a7c067875c20b046911e400ad2ec06df0606ceb25d4ca414a2a6b975a0402ea72107898dbbf21d4a410689019a0075d800680a00a80776ff079a01eba07ad018be2f9172fc8432907210c8241069c4197d47f075cc1a210b9751804db5fbc6ca5cf70ac146f001f2306c07d0700636fa06d07a2e307b0f27819aa074f81f256bc066b0032e09c15fa068bc03b2e9810eca9680418e5fdc432907fb71024143d00cb433041aac00cb421047681e7c06cccf811074f4607ab81eac07aa01abda65b43b061d710ec1569873c42b051c81e23832c40b05f88006a0646ee07706d2b7061063070233078dc1bb807592e1710ac147fb715241065f01d3006c89100875220425d48601341be43214b102c10985318069ae14e8106c851b65f714e81317520a042e5cc60100194190ab018b14ec965b43b065ae14e81 0x400c2077c80241fb0005081a74079cc0283b5176d0f668390c4c2d41b611b32ab06f948b6196d0ec130183d875dc3b041e7e00239da92c8010c00cb423040182f81c6b0050bd2e196d0ac10030bb26196ccac10038839ce762181db2076b82a594aa0057610aa0c4b43c20b048f92d00182e41a3b0070b8069d80201d730090bb2300080bc22d0070bb0e96518040142e4365946010040b0070a800c1a29002070d800b407c0ab0bc2fc064842077b41deb0708c19e3)))))

theorem ok : empty (outer blk 32 700 33 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_case1Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 32 700 33 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v291]
      cases h 1 2 3 <;> cases h 11 13 14 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 1 2 3 <;> cases h 11 13 14 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292]
      cases h 1 2 4 <;> cases h 11 12 13 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021]
      cases h 1 2 4 <;> cases h 11 12 13 <;> decide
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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,false)],[(2475,false)],[(291,true)],[(3038,true)],[(292,false),(3021,false)],[(292,true)]]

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
  (cond (Nat.blt j 24) (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x1004f428c84201004ec24c84201004e414c84201004dc10c8420100500fedc40407003fb6d01004cda00edcb50406003b6e98101600edba404012d00dcba70404803b6e501004a40372e5c10049c0372e541001e403aea4c1001dc036ea441001d4032ea44100600edb860401003b6e1010000001fc100edb820400f800dcb870400f600dcb8304006800ba98504006600ba98304006400ba97504006200ba96704006000ba9650407802ea58c101500c98600404c02a6180101300c97640404402a5d90100f00a976004007500c876204007300c876004007100b876204006f00b876004006d00a876404006b072009876404006907000987620401002ea554100000017c100ba95304006900987540400670098746040065009874404006a00a654504006800a654304006600a6541040064009654504006200965430400600096541040780219514101c0086543040680219504101800765410403c0261cd8100d00987340402c0261cc8100000003c100876360403401950cc10040098726040000001f040261c901006006542704010019508c100000013c100654150406c0350848101900842120405c01d0848101500742100404c0150848101100542100403001cc848100a007321004020018c8501006005321404010014c84010000001bc10032102040000009f04000023c1 (cond (Nat.blt j 2) 0x1005f43b6dd601005883b719601005e43b6d96010089c8b8261d9601005d43fb6d201004e83b729201005c43b6e9201004d83b725201005b43b6e5201005ac3b6e12010021f0007e07fc261d9201004b43b728e01005903b6e4e01005883b6e0e01005803b6d8e01007b87d4261d8e01004f03b6d4e01007c4261d4e01005f826194e01004d83b6d0e01007ac261d0e01005e026190e01004c03b6e4a01004b83b6e0a01006f078c261d8a0100784261d4a01006e06fc261d8601006f4261d4601005a826194601005a026190601006dc261cc601005902618c601006cc261c8601007d032508601007c82a508601007c036108601007b826108601007b02dd08601007a829d08601007a025d086010079821d086010079031908601007882d9086010078029908601006f825908601006f021908601006e82d508601006e029508601006d825508601006c42e0c8601006bc260c8601006b42dcc8601006ac29cc8601006a425cc86010069c21cc860100694298c86010068c258c860100684294c8601005fc254c8601005f4194c8601005ec2d0c8601005e4290c8601005dc250c8601005d4210c8601005cc1d0c8601005c4190c8601005bc150c8601004984b4261d8201004ac261cc201004a4261c8201005a829084201005a025084201005981d08420100590190842010058815084201 0x772e0c64100bf2ea54c641004dfdd94c641004d75d94c641004cedd94c64100d944c5d950c64100dfb72e08641003dcbc2ea60864100deb72dc8641003c6ea1c8641003beea188641003b8dd372e60241003b772a60241003acb936ea6024100dbb72e1c241007fbfb5d824100dab72e102410038caf2ea61024100384aeaea60c241003d75d94c24100d8b72d0c24100c943c5d950c24100cfb72e08241002dcac2ea60824100ceb72dc824100ce372d08241002beea10824100be4395d95082410038dd94c824100cc372e0424100cbb72dc424100bc42f5d9504241002edd94c4241003a1d90c424100c9b72c84241002d5d9484241008a43fb6ea010089c3fb6e601007b03b72a6010088c3fb6e201008843fb6de01007fc3fb6da01007903b729a01007ec3b6e9a01007803b725a01007dc3b6e5a01006f03b721a01007cc3b6e1a01006e03b71da01007bc3b6dda01008d43b25da01008cc32e5da01008c43ea5da01008bc3aa5da01008b432a5da01009cc3f61da01009c43b61da01009bc3b21da01009b43ae1da01009ac32e1da01009a43aa1da010099c32a1da01009949b03a61da010098c9a83661da01009849a03261da010031b50021b6008f49902a61da01006ac3fb6d601005c03b7296010069c3b6e9601005b03b7256010068c3b6e5601005a03b721601005fc3b6e1601)) (cond (Nat.blt j 4) 0x40430ba9643904042eba95439040231ba85439040275d875439040479ba65439040477b965439040475b86543904047323ff76543904047123de76543904046f23bd76543904046d239b7654390402204a6dcb98290401ffdca98290401fd3f6dba98290404a0fdcb72904047edcb97290403f0dba972904047adcb8729040478dcb85290401efba875290401edba86529040223fd76529040221db7652904046efdcb42904046cdcb94290403bedba9429040468dcb84290401bfdba84290401bf3b8ba98429040462dcb74290403b4ba974290401b7ba8742904043cdcb64290401b3ba864290403acba954290401afba854290401f3db754290401f1d8754290403f5dc654290403f3db654290403f1ba654290403efb9654290403edd8654290403ebb8654290403e91b5f7654290403e71b3e7654290403e51b1d7654290403e31afb765429040370dba93290403fadcb8329040171dba832904017136aba983290403f4dcb7329040366ba97329040169ba873290403eedcb6329040360ba96329040163ba863290401b2ed763290401b0db76329040175f765329040173d765329040171b7653290403bedcb4329040135ba8432904017af764329040178d764329040176b764329040379165765432904012c3b2dcb98190403b0dcb8719040322ba95419040371ba654190403aa (cond (Nat.blt j 5) 0x1017aced18dd08681017a54dd0868101790ddd95cc868101788e8d51cc86810178d4d908681016f9695518c8681016f14d8c868101685952082c100de9905cc2c1015f4da5951c82c100dd990dc82c100d95945c82c100dc9905c82c100de98c5c82c100db990dc42c100cf595d0c28100ced95d0828100ea185d0828100e9985cc828100cd595cc428100ccd95c8428101595518c828100be3fb2e624100bdffb6a624100bd53b95eb72ea6241015e3f72e1e4100bc15db72e6124100bbf72a6124100bb539b6ea61241013936ea5d241015bb72e1d241013836ea59241015ab72e55241012f3aea55241012eb6ea552410159372e1524100af52daea61524100bfd58372dd524100bf7729d524100bef6e9d524100be76e5d524100bdd2b2ea5d524100bd7f61d524100bcfb61d524100bc7721d524100bbfae1d524100bb76e1d524100baca96ea1d5241013bd4ab72d95241013b772995241013afae995241013a76e9952410139f72595241013976e5952410138d1caea5952410138772195241012ffee195241012f7ae195241012ef6e195241012e49b6ea195241012dca8fb5d95241012d4a8771d95241012cc9ffedd95241012c49f76dd95241012bc9eee9d95241009893a372e60e410098772a60e41008fd0e36ea60e41010db6ea5ce410138372e1ce41010cb6ea58e41 0x5d9750ec1019d2a5ee0ec1012bdd96e0ec101b85952e0ec1019baa52dcec101af5952dcec1011c59aaa62d0ec1019a2a5ed0ec1011aea1ed0ec101992a5ad0ec10198aa56d0ec101196a16d0ec1011edd96d0ec1018f2a6e1ce81018eaa6e10e81018e2a6d90e8101a9d952a0ec101a9595260ec101a8d9525cec1019e99661ce81019e19261ce81019d95261ce81019ed9521cec1010af263b4ac101acb2df60ac101ac32db60ac101abb2d760ac101ab32d360ac101aab2e35cac101aa32db5cac101a9b2d35cac101a932e350ac1017daa5ee0ac1017d2a52e0ac1017caa56dcac100fd6a16dcac1017baa52dcac100fc6a12dcac1018ed952dcac100fbd7a2a62d0ac1018dd95260ac1018d59525cac1018b19261ca81018a95261ca81018a18e61ca81018994e61ca81018910e61ca81018a59521cac100fcd94dd0ac101894fc5951ccac100ed7263486c101099d8f486c1016baa56c86c100fa5d96c86c101081d8ec86c1016a2a6d0c681018ce5ad08681018c656d08681018bd96d08681018b54e908681017a14e61c681018a5965086810189d8e508681018954e50868101881964c868101885d6108681017fd96108681017f5ce108681017ed8e108681017e54e108681017d1ce0c8681016e4e95951c86c100e8d94dc86c100ec190dc86c100dfd95d0c681017b4df595d08681))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x6ea761ec1001836dcbf76b04073bcaedb6a040739a9edb6a0407e7cae876a040060bb2e761ac100182ccb9d76b04077eba9d76b040060a32e35dac101ef41826cbd876a0407bbcad876a0407b9bad876a0407b7c9d876a0407b5b9d876a0407b3a9d876a0407b1b9c876a0407afa9c876a0407ad76aa9b876a0406fbcaedb5a0407f2cbd875a040764a9b875a040762a9b865a040563c98ed4b040565a98ed4b0406efc9edb4a0406eda9edb4a0406eba6edb4a0406e996edb4a04053ba98db4b04057d875db4b0407a1a65db4b0407bacb9d84b0407b8cb7d84b040575b75d84b040779b65d84b040777a65d84b040724ba9d74b0407aecb6d74b0407accb5d74b040525a98cb4b040567875cb4b04076ba65cb4b040769965cb4b040767865cb4b040765a65c84b04076365cb94a04076165ca74a0406eea95ba4b0406eca97b84b0406eaa95b84b040533a75b84b040531975b84b040735a65b84b040733965b84b0404e76e0a98b74b0406bea96b74b0404e1a86b74b0406baa95b74b0404bda85b74b040727a65b74b040725965b74b040723865b74b0406b0a95b64b0404b3a85b64b0406fd65b974a0406aaa9b874a0406a8a9b864a0406f74e3765a84b0406f565a974a0406f365a874a0406ea6f1659874a04067eba9d83b040728cb7d83b040726cb8d43b040724cb7d43b0404b3 (cond (Nat.blt j 8) 0x43f01c41892290b0180032e61410f11587284a348029d50417657332bc2aa067ed87329042e594e016ed1400a95408041981a8d80ce159082ae77da4b963a04037c4990f400ed875048dba542904f23c2a832200a5434042950c601ed8720904294c4201431720b04073973723639df4f00dcc181ed81857b41e41bd258fb403723c3a8ee1bb4fa0837a6ffba5d84b0696e1d281ed84209054517420a04bf02994420100db090e40fcba580418b9062c7b61c8641ed8731907b61d064127622a6b572b771ba5d74b07b5d0ca4100d956f43f2e9a013ba4402a595810bb5bd0fcb968043f2e56013bb2c2a5946010a96528043ea596015b42ec681882a548601ed8742906e575cac1ed7210905afcb810e82a55060195b874a0407787704fddb95429042a550e0100cd1ddc3fb2ea015ab5b13ef3610b70a37286f04e5423cb8ed7b05cec3f2e1a014f3db86429059fc07afcaedb9a040620cb9fe8b0405fbec9fd8b0405fccb9fd8b0405fbea9fd8b0405f9a9fed8a0405f7a9fec8a0405ede9fdc8a0405ebe9fdb8a0405f1a9fcb8a0405eecb9ed8b0405edca9ed8b0405eb7e4ba9ed8b0405e9ca9eb8b040773caedb8a0407715e1c9edb8a04076f5e3a9edb8a0405e1a9ecb8a0405bfca9db8b0400618b72fe1ec101d9f2bb6de8101d96a7b6de8101d8ea3b6de8100183acb9d87b0407ac 0x43b802a595015a300a9540042b43c83d832e952013eb3af5ef2ed0b3061a81826bad865a059f83bc3b0035cc9410edba5d73b0432e552017fc0fd069337d8fe76a06d3654e81060d95e72b0400a74a91714677784b77ea4290a100d87350401d4c8413b3ed8320904194c82010be26b2b7659843a04406097b610ca41019c82812885a9181d85089e9ddec57670bf00d874504eace9c2ac2e8c5d082812b606531080403f62b87ff66e42a07c47e166670060ec1842c4990782e575d2c129df83fae560128b7af0632032e59601b96d74b07ae58ca41068063082a01ecdeceec18407752fe324060a432e50e010b6b94d72b0403ed665421608ec02a594010cba65804ab5fd01c429ae9b5d2c17a5676e98ca411b377200943210559803b61cc10636bd0bb2c03fa1d4125dacbd0be9ffde9c1cc02a50c010acfe72109046c832e94e010cba43806e935cac1d94e72b04cbad7650e813003be6b2ffb66810b163506346512d208ac90a9650805f941dc1cc19b61fa0ac13b336337dfe8210905507410032e95010cb54080400087435048902a594e0133d7706ab0c68ca0cb53180407bc76e006432104150c42010a6431804de89c02a58c601b5d964a07b658ca4101891291a8983360a63108042a590e01639821a07b6590a41b5d963a04038f45200e959e1af57f51f43f2e92010613fa)) (cond (Nat.blt j 10) 0x4b901a92e94c818655fe5746f66fc6fe063841c141f81f41f01be7620feb968042c505ad0b03333a30629018b4063444b42841ad40a0061a019edb61d68138a102f9cc0a8bae5cca4118a753821b0428428804776ef47f060916acafc194b1d2d41ac6e4c1ef0ad0ac52d061817e4cbc18a07c1f41f1bdcf73d5a9415bcdfc18b03419c7ad16f1063b87d520644c19bf0a7521805be056c281ce608681427582a5d4e01ed975290404726ea47a7ff5a62ba0601b6e9d0a410651e54af1b3187a429c29949c183a5f3329061e9907707675bc497375a328183e1235693796f3601e970a9731805d6610e81ed97329050011b4184785b951d5fe9684ad5b4ab1af00a97560479028828548818355ee324061d540720716018672b656437406294036109416dd26086816ea00db87105cbd5ee9ee10e810fa0cba63805b8418be1e500a96320530cb631804385b9dfd829d04201db9742907b61042416f80a6ed9742906db65ce81b6d975a05ce610681753982b0429cc42010a7531804c5508281010e5ac53bc18225bb1b106f2f1061894c45eca8dd0e60ac11ac4607e556c2a019aeae9f612c11fd65a743a0432d94e01010d10f1f855a09f032e9da0152b63d0668c2ad8ea5ca81ed8210905c86602c1ba7d82b058e9c8681010b42a5a95a9dce42cd2d45f4d7fe50192c064a9fc802a59101 (cond (Nat.blt j 11) 0x17ef249841fdfcc87f7258ca411a03d343c4620659c3b250e01db72109072535cac194cb72a04aecbfd7b0407fb0fe6ee1f40ea9658048e403ae61410eb96580419a07e57e9307ef6e58ca4100fd875045d44fd87219050c10d8193b134fd72109044d00062952a861704ea025b2e1281db96429050a4ddb87219076e1c8241ecfdb9a052885d44a5cb84a0401f60feca5807213b4ac1a5c843a0407ba38c92a5bb52c10818c1c01941860008887d03b2596010fe9658065b29d28196ea74a0425533c19b206062a060ec024de5f2dc9489dd86a572d2c10feca9805d0f2cac1ecfdb7a065bb1d2810018360629032590e01626547d8b2fa95a743a0656a10e81743b21b055a84ed2b05cd83faa1a0137abf6de810eca8680403b29cc14a5729ce814807b01ec1ee76a00a9857043faa5601eafdb8a043aa196010ea843806196c86c172aa84cb2b04032a61410eca8580461c801de0036e1dc138689ffb27ae1a811f6dd0ca412e320032a5481ecfdbaa043fb2560101fe92e41868245f0da9cb86a072bae1a810eca958040063b1c9dc95bfd4d52bc18345bb2ef123306c468f2ffb62810feba6805cf5dad2bc1838db8742904bc859d5812c87d01879061858d97f95d36e990a41cbfed7a041867062aea72dda814b56630fca9580432990e01cafed7a040329d901011f03e1bd129018295b0 0x1fed72190693218e81c8ed76a0400ff061a4192a06baf6e1d06413f20712b017a1f0267069dc1931701a92c1e066066ed4f0035c84c10a953180484b40ab065e40061d01a670fb06ab019fc061843c590098642041aa55b8061901ec29429802e1c8c106667f2c1ec9881b07909807ac1e41ac194aad5dd4b549cacd906d0fc0087421041a71063ad70f022a0983108048a050a70a6a5cb83a07fb484241b83d21b040fecb729065b2dd281a6cb74a04298193107d07a003bee1f50ac16746c18f55e0062ecf890c83c402e1d141065b94945f42994c6010985318045eb6e14ca41db8420907fb508241a6cb85a065b2e1681063e5fc15d15c8be83b2a5a010fec968042f80068bc182d0699081e0189ec406e6694f33c2610c601db84329040068b018390610eb9648046f1c9cacdca5fddcac1a6013b2310ea9648049d832a5920126f723064806c84e018ec00986460418ef0fa96480418e646f24197a06490b58acca643b72b049909d06b84d72b05fcbfd76a06572d9281a5cb64a0418380663801c826725526d7ff2818f61bf6e1ca414661b16fa643872b076e3ddac10eb8648040060a402a594810ca9658049803b299601a6cb84a0418ed1a11286f81fe95cb84a04182d2c9946bea7ae1281062e5fd07c52f89882b4187d17c2cc4869c2698063cc6e50f92e9500495bd47ec19aa)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x5106295b8c1a240ea96180402618481062cd8ed585da4ca418a7069d018b906aac2c018a53bf6d0824100fdb4507f6d0ca4186b431a051f51ec18bf0679025cc4201322dc8732907f6dcca411b9fd431090429f2a76dec10975318061d750ec1061ca9b21d6810018be062fcbf8398036e6141061d5acc19f40fea96804036ea14113113d062c41fd1c4ee5e940162062b18d0193f1ff6e1ce41db8732906e1f50ec11e7066d15e419e02a6433073db874390419e9fed4329041f47a17acdccdc4187d46977f3b33b907907a1370018a662e06ac420e706e0625681b8067acaa92900062c418a5065981b27781ab442f065b82ec2b4b00ecb8105789bc803b261410eb8438043b870679c1d93a81979a6eb84a043fa99601eafdc9a04ad725b612c1fd843290406a847c32a340061ec193c06bf544251ad0b1279068c818772eb2420678036a347b0a0300061e8193b06bf134240b02ea0a20a32e20a406aa419630648c1a31061d84981b84a01f13881e019ed065c42d81842b80062a08cc1ae0065f849419f6066f819b6060ac2a91dc9e46c440b52c9ee532e0e810bb063985c95d72b0400b00aa2a895cb72a043b255201004a41873064d01af530ff41f0aec6949c81aba065e0ab43fb292012819b7066b59f91c11ca932e0e812300eb865806e0f5cac1db83209056936e18ca41 (cond (Nat.blt j 14) 0x1cb8ed4b041a849e1d750ac1001b386721ec064e01d01b756aa5301211220b6531804021d4dc16e0a6b875a04032e98010ecba680418f3675677237067e81929fed842907f6108241373ecbfd8b043fb29a0100186e3a8742980b052a4006498db361d08241063ec19f85f76a54671f2006f81ae300db84507ae10824100db4230419ee0f43f1001933064c81b2606bd01901aa90eda868041e01d41dc18ed37136f063a41d81801983aa58e011387ae5a6009863205f4ab069d9af4c066f93ec40638573730f40f31b1ecafb8b041926a87db4b049064011066ed0b9d98032d0941061ec18ad863b21b043a98c6011418ff583a6c873a04067ddc8742904197b23d5e623e01a85dbc197a23c5e523d0019240649418f606b36412c068062f1be81a3b4a0b8743290418eb361069541a7a58a0e84419be1a596d0ec1659743a05faea5f6d2c1a97cb4b0580e31a10018ff141abe062e0cf038ccf818e666e126062062d9df01b74097521804c068983a994e0122c7b46018f4063b0ce3fb210a410bf42333f062b40063ecce8489e062c9bc01a313d5c097c18e206ab0032a58013fd00eca6305cc9f8803fb29014ad4abfecb4290418ec067cc03b2e101eafdc8a050063900063d018f306b9da33300ea964043e80261948173557b0ea6518055f003aea141069983b6a5a013b60638002e1ccc1 0x107f065c499c19753f17e36f36fffeb87490419a05f2069dc19b072a06c8c021d09c17fbd872109042069ed9e93a89d403ed065f419a728a941f9e07f7e53ef539721a0432a54e01001baa6e45320087437041a645a14c2c402a1cd0100a843004c802881b6006d8c2b41bee32c4838c1be46f906bb81b7b2af2eb1701712ea0073101041c48f41c83d019a65720740659b6e9c424118197ffd87429041d41d8f9832a50e010ca931805fb0c650828101ae88d1ec963fcbad873a0402a5c5810cba3180402a4c40131a420a04c6608281ba4d82b07fb608241001b7722b0720b373306dcc196306ef93fcbf0025d0c0156e06eb41b2f248b76dd0824106b742840b053a0196e42230193827ab95d84b0419819632bf36e5d08241db942090460a9743805880021d4d413eb1386c192f01aa01b6e222063b81bf00690aa72a06da8193a06eadb813d81bb506c9c1b6227606fb01a3b068e41a37638068b4be84d0196e96b873a041931598e4025d4c01067b4efed874906e761ce81299fed84090403b61141068bc4d5aa9a981928064e032e54e010cb9318069ae1ce816bfb95d42b04bd01d0c6548281752840b04043f43d0cb753804067906780192306ba818bf06f85a06ccc99c19396bd111fd1ed4224226367dc9752904db83b25ce01007c01920062f01bbe541a2367a064b03b2e5a016b5)) (cond (Nat.blt j 16) 0x41ed91432e992010678c1c36060d5d95dc41aea0f23ed37b00a953205aa94e6086810a91402b45f85a80b64ae3262f2068801c673a50ab06aed2c82f01ba506cb43b698e014d60ee061ad3fd4855941a7a5c19e32060660087213041936fed8219058fc1b702fe3ad6abb94d82b04da0193c47632763b972a0402ae5a2443a41c310b02ec067e81866560066f82a029423aa2fb63c63e060a0700ab568500e8070c02bcbac19f9061954fc19bd0a700b96320428c1958edc86811018256393a906da8c857e6dd360ac10cb74380402a806790d802bae5f612c1b97d82b0429d607b00ed825052741820b046c14e504281b94d21b0406b733037d001bec063076128070a5cf95d0dc41aa70e706e95b081c6a6b632f06aacdf06c82a000e65733700626819e50755e3070881c3206e90a88021d08c14419ea0a6060d94a14c14b819ae0a65308043e81b741243d0a419b954b84325d0e010792b61d04241874d21b04367725c864106ce18a402786a4005410204ec5965c8681a97ed2b04684f954dc8428107a075018e5d0681539741a04db41dcaf8f880066817f872bd36c01bd4197f06d99db558d8008742504f88280fa9fa019a80ec9638057ef725d0a4106cacae42e5d0e0128d9dfb4401a8019a60cb963804ab4d9d8e5c8681065db821090579406ec3f6066b14e81be906de0032e9881 (cond (Nat.blt j 17) 0x4021884c10a9653821b0403e1c9010a96218041cf300d872405bb1ba1bb832e1960100fd877042608420100a96340552b80a9310804fd5a9cec24ee0868106b981af3b96d72b0696e5928143606dddb88032d7b3174070c81d8ffd1d1d841c419a7ed8f76b04036e18c173976976d068841d23072f01b7afed832904036e0cc162b069849ec36a596017ac0eda65804f8ce8c9e81c6737b00db8230698f60ac1a64d82b0594ee0ac100a96360402a5918106abc1a6d8f60ac144cfae1f60ac16b14dadcff002a54c013e20d999ac81bad06d9c9b296e1928100bf1e88f80dec1ab2fed87090508d1a51b53b419ef065ec19671210a9410804290c420106f82e7619681a4b863a041ab146f0086327043b294e01621870b072b61968194b621a041aa6662a4cb63a04006ae5dd801d94c410ed00ba871044653872b054ea1ca813b036b42306a881b3515a801b7143e064e002eb00d872504021c85414e34e74f7401a7f069a692e1ce813ff06db41b31064d10e832d50e010ca5438042950c201434cad875a05cd81a6806a94021c40c14e5fed810904dd8196e4a854b972a04ce01ba2436210a068f2d8a81b62d81b04006a98af5badbeceb8b801c02fc01d90c4165b873a04a4b5069a4b0cb643806d9360ac1001c2473e2b806afc3fc1c3b1605ac5fc7e007c0708019f00ae12c07d07e37d 0x41d6006ff829829dac41ae732146b1a41bfb61ca41008720304fad69d6ac3cc1b2d06cee96e1ce81b6d873a052f0fb5fec0073d8ea81830074ec1bf917f0083203044943e47c01cae0a00f20098656041acafae1760ec14232ac0758c1c81bb273f0754b307090acd3d06063e5bbdbc41f12c13d402a5508100a9544041ed5060941a7942307159cec2b1bec1be96e58e8194b821a041d41b3d00e88182807b0609b63b68a810fd0f1074f41bcab4036884c10cba218045d1399ecc4c81cf806ec8021080c106ea41a7b63f9ec1460d84e72b0478ee139cac14a74e8fed742904fd89fdcc81bf700fed8504bad0d4bb01c2873318407481946082c12e6551d5ca81bb943506be185be42cb96d84b041afb4ef58badbb4bb0000b865004400dd3fb61924106806da019b901fe01b2007085cb0fb89ddca81bef2e442e4b91b9071dc1a00361898174035884c16e66802ea084128872106ec01bae516420a04c590828142a5bf28ebc1aed0ecb65804bb6d843a04b06bbffa10ca41cb9e84b05b3fd00f8d1942a50c601068fc07ec06fd5c80f889adbf81be32b84220053102050ec2a54420143a821a0656e0868142706b9943f65a8a5b943a041ae1ba6d84b06eb61928106e80ab5bc50f0033e7e400fed8304298ee50bc6901c62074d41a33066dddfddeddad24d10aded8f82b0403618901))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x1073fc1d2206fa5c873a047a5b863a043937218c641863d72b043b2196012f437b56aec8fd7b055a00073e17aee3b5da812fd53f2ee0018773f113a3630ea061d43ad2b54e0182546d4e3364076881c60238073d83a03a5bcc1b290b42f60631686a5070908b2e1360ac169ea0c072d41c6d643d98ba5d83b041901ba52019617376f3a54b83b0438d4f01a93d81b7c0eda548041ae1060b56fe97618e810f3b63d72b051b43dae5760ec10f706e915883e43b295201739240a5b843a054b9fec5e80361d00100d872005184cdcd94ce08b01cea071d13cddfc1c90ca1c2c10a40ba62a0e84783324e1a5b643a05dd41b58d41c2406d9d4eccdf29b612c133706d80186aa5cb63a0697250e810c1b6e7b27341c55fc5fa2ab06fbcab325360ac100036d91410beb43d82b05458c8281a5cb43a041ddcd1ea803b9060fc8801cbe1224ab5207ed32b4750b2060f42cc1f10d4af8b0c1d6a070a02c02c5aec1af113066d06fb07d10dc1b39501e9abdc841bfa071a1daddcc1992d91ecc9d1f81ec03f65b6341b38001ba00e91b50ee0b95b15b55e5a6d873a043f256e1ce8106dac1b354a8070b81b6306ce43b8a0b65b7070e81c320ca531805394fd91a01a2006a8800c84001068fd5e54ee5ca814290e96e5d2812fc1f10f9065001d2f4bf06fc5f803e03dc0060d4ebc1c83e12847d81cb4 (cond (Nat.blt j 20) 0x5fedfe41c7a074981ca80629419ff36c7ff073902877210ca410cd94fb16ecfa96e97981cccc69bb2128100035d0941843d72b0729b5d2c1a6ed84a06a7b6128106ef4ca81c6e0a032b3bb010f869d2e96c01ced3b03b106e5ec3b22a50758c1ba44345a5061c94c14a41cb5077bc1baa501db7070c41c714363432e18e010cb86480455390cf9dfc1fb81cfb071f4ec6e13b4ac13a336733f001bb343a53e4ee441ba6073a41d3f0719418b8061a2e1fb4ac13e53613a653a3653673e93e718de15acd8d5a8d98d9001a15a15e206e90eac1a17989fc1d3d77e3a60086431042a5906013e23e1feb872907ae10ca4106288186044295042013e33e1010c81b7e073841d3714187fb5cca410b8b86d73b048070e41c253b708eec1cef7e4007b847e3071e0042e72c069d8bc81c23b86ed4b04042c06de3ae1d0a41076901c3e00ecb82041d2f0b1577b86d74b04dc41bfe3b7069bcee4500fecb504017037a5d6d41b6d4a356f570076e01c7626e074b01d2f069cc197d065e5dbddc41cee072b15d42883b61960106c881866060c9e5701e57bc4fe341ca37be2045b00f257ae3ddac157200fecb704c80bf4bf80062a57ec4570384b4032e908120beffb2e1e410018a65751063a612a2c00629656e1ca81137224116a800628c032e1cc15715700ecba480481251c500fe818a0076ac1c69 0x15b33bb06c0639004819f5079aa5ae1d681766965b73b041a6b074d018b9d875329056aa5add4e81001d25063a890097534065f1d0e815f5007532304032dd1c1074b41aee323001bf16372e8fecb849041be6fd87329041cfe073f001d0c8c197b843a069f5d0e8137400d8747040064a87b4fdd7ad48018b80b406fa98c8600cba52054843b2e96014320fd62e7ea536074c4194288afca889ad5e9db13072c55fc25d09c18f2062c95e00060ee52e1ca81538007a0fc82bd8b579818b34fb079074b97c4188f57c06b9d9dc20689418333ed073a068c00719c192447e06f901d2d1e3d874329041ae50f2597b16d002950c011b300d8721041bff073916a86dd5803b290e01075c772550a41062a48e0ff8de01d301ba150bd1d3725886412b5a4b962a043b2e560166a0018fbc9ed76a057c293258a815e7db96219057f94980063dc1ad41ba4ed5e307480f8cf902857fcf941bb75b806294fc558cae07071f0187f067dcdd83982f56881bf5075a050d09d7b57957f54965ae1d2812703fa2b25681240018f51b83e152b277073a01fc1bb55b60628c73e8072c159e9ae1d2811222b0008dbf61c8241070fd68d5b40063c41bb114422a3f01ba074a01aed964b82b041b7a4fe075857db72590a415bd3ff5e5007edff15fc1cb10119c18ed06eb41d6c075bdd067b418ef06c077801821)) (cond (Nat.blt j 22) 0x5aae5add0e8133a5f40b200763110419295d8b000738c19a063e23f5f7079fd9b9a981c36066e819018c1c603614374f500fec9204de4032a588100cb96204032a540100cb9520403f2a54106507200feca6041aff3b07d8e9794192706ac42a5e06484fe00071a8197807684ce41df7070e13a01a2620906f078c95981a01c4cb19066c802e9d4415c1dea068a4197b075801d2406bdc1aa97a1181d6607590192d064ac1a9fc69edd0e8152f07b818a9ce3610c8241520517320a04ef02a5d46016692fc0709c0071901972069333077c4036ea041070c4036a1dc1075e4180c910065d01cfd06a89de81de34e0067f91077c8188df99981c326f007090da3725cca411def41b460748818ffb97c84b069ae5ce810b973180578b61cc424100196a7b82fe06a889e4c98833c2763f900196925ba4bf4196d073d81a7b7736276352d0dc1dbc32a077a01c294b9067dca0620ecba38041d717c1a22629478063d81aa0101997e65b21d2815f01fd5be063c4a801da2222a3b962a041a40072a189818f343f5b162307095c3262240087434069add0e81a5b743a056e4bf81d35072074435063a96d17b45c00065841ca4322077801c214b1067bc3b2dda01065e9900ecba4041d685819f906fd4bac190032e5d8100b975304806b8c35fe5a9437429533063ad0ad8a41a756266c7f256dd0e81 (cond (Nat.blt j 23) 0x1241d3d00db425049074e15b01b2b5b67e7072e4ff0a071edbf4eed4943b298e01072c3b3f6e281a63b21b07f6c84241006079e01a6606ee01f341c806ce01e2306089db81ea206e981c2c3b200b743306996d0ec1061c8186e070f01d350965318056b8fd0258c42013b4065d8192a072c158d59829dbd0f8d3f00079cc1a6106ecc1f2f096521806996d0ac17fb767067f41afb1802e1d4c1065c01c24074f425944201674001ea80097636043079b418697f706a94032dd1410779c1b7a014dc1eea37e4a9078f0182b0c1de6101ca3b87ed4b04fe0fe8006a841875071841a710019ba534071e81ba00b80636a86e0071c002e5ccc197b743a04182e2cfd800729419b75310606a56bd07a0778003b661415c03b72401141da400974340725f50ec1c97ed4b04fc00066c41ce952b076e9a499fdadc1c67067ac1d41d01c710a8873d42b041b36ec9732904706b9f2dfb52c10075423041de2064ecfad18003b5094166043263f873d21b041d260b7310804ef55c4ef00066a56fc28019926776af070fc1db20698c1c69074e002e1d18100b974304194d8c247415abc1fd2c40073a4bf59909957f41ea507d0637b2378070c0ae0032e59012a343437c5713a608ab4a94a98aa002bd06e901dbd062a000668c1ce6073f01881d326612625fa07a899c5aa41c6307a3644705ef47d5b1 0x419f15b30790fec868051077c87ed4b041e36db43209065721ce810e806f940071060b81cbe07ba01ba8077fc1864061c81ac1f2f7be06ad81ef206dd01f2b0779c53acb87420906e99082414ea071f08077d5da0996ca84a0559c007bb801d0c84106ef41b02062fc194007b881ba2077e41e6d06aa01e7d07ca4906aa8186c06507bb01ebe7b806ac1b0768445a60c819d91590276e45a5a9001ee106abc1901ba1077e01c2107df41c0186b681da05a507bac1ebdba74329041a41826072da56a1d281ca8db7b05ed0036e1d4173f4c1a6e994ca410789ddabedd0ca4106d9c1efe076e81f22ba64329041d7b079941aa206af180eca8480403b2a10156cdcafb7b041be70ec8438041aae06da02610c2014e00769025908201564535710c72136cac17bd725536001d73578ecafb7b050b81821254d5f841d290ec9518041dbf065881b6260f931936cac1da8fb7b043b190e01ecfda6a040072bc1bf506fbc1d660ec9538041b2295ca74a054f5cd4045fb81c7e2c1ea806da01dbf52f07ac81ea406aa81a6e0798c3b69da01078c8183177d069d4fa55d81b35079d8036a1d01073881cb800dca8705c961d36cac13e352c0eca768041cb727729d0a41fdb742904ff895be073ddebcd753b21b041d390002a595c1079f81b3e076d5495f901a6c06ef81f3a34e078a41828774201d3b))))) (cond (Nat.blt j 36) (cond (Nat.blt j 30) (cond (Nat.blt j 27) (cond (Nat.blt j 25) 0x16c1e3806bddc060cc1f3306af43bc1fe34710bb641e36078b81e307ff070dc180036d0cc14a546e061c9c4b80ca9518041d25ca6ed4b056b83077cc1dbf125068a82c819b0079c656a1ce814b24a50ab074e402c18680aa074e00076b41dea241a23077c802a194c10ca651804032a1901481e2f06bb93060a81f2a06ad03981fba4680b2078ddfd81a627250096502041dec19e8ddfc3aa54201081c2c47b5a5061896981d320a4001da77f307c9c1ab10e307edd1941aeb067f42bdc881dea101cfd077b019ff063e6196d0ec10a90a8635001de207c941aaf7f106ba41efb07e070ec1bbb07edc1e324630a45a250d067f419fb078a81dea382b41865060941cf90dc801de806dc76e1d4a4106ad01d36074b9de96882811dc29418f60a60a7633001de048b078a01ae7067e4c0608c2adfbc1ef920206adc1de6076c819fd0a51c29129900f8001dbf1c1d3444a0789c1ae6067e0b060881ef8070e01fb40a70a847300b4203042801de6061841cf596ecb4a042a01e41bb6078b55f41f2006aa90f9dd95fbfb2c824107b074a61d72cac1077841dad067e028196a1ce8107e473283c80076e56f81ae02c19f20096512041df60c96518041ef807bc01c3007eb01fc28001d90841077f83a5946017f84204f30af7d1a41dc1dbd060e01b660a0077d41ab606abaa1f2d2c1076e81da65a1 (cond (Nat.blt j 26) 0x156907c8ceae172dd281663073cc9315a8007ed19a0183e077a01f39072a01da007106da8b841cb4063061c81f7066b5f3078ec1a2206880df19810a8187a06490192233e06181efd6dc1eb30c95438042550c20133b078ef72150a4106600c965404032e15810cb853804df0b63c0fec85804537ca54b72b04036dc8c15ba53e07be0e807b158185b994c862a04063d00ca656072bb61681caed76a0614f5cac1538001830681d3a0eca938058ad7cf2a35dac1356c694edcac10eda53804037295c1156e56c6e3f5da8154cb72a07b3ee1681140b54d72b07b3f6d6810ec5438071535cac1001eed36b93a862a076e188641001f73627074a4193707d95006f9c1f7e078e81841b292a0071cc26150e01060c01df500965320436994e010ca65380563e500da86404037299c159ff42c485f7624077d17e418bb079b019bddb85429041bf006fe01ba627356d0ecb858043b194e01caed86a072fb61a815b866eecfdb6a041bed001deb077cc1d2e7ae00b84210418bb06fcd6d42c42dc1eb8077b10ed1b19981d610ba0b30ad0b5074c419e3001db6077cd207cd81ae0060881afa0f2781e31068b01fe6078ec1dfb7cc4742c183634a1030b8068c01de54e1d6d0ac17ab072fd2991c485b3001af8068a9a077e41820078c41aa8066d0f079d57cc1928100076cc1df05f53c1a29077e0824a 0x57fcf941f7607cc01f2e62c0678cbae992dcac16b75f86b8cafd76a058d40062901fec0b7071b828250098432051dd7b01baf505b419e30779418b731ac01ea06a50658c1ef007b801824181ea200c96520403259101073c41901eb807dc01a3162600dd818bc07188032a55012e32f6001b2e6a81f006281ffc32e10e01079f3f6e10a415ee00b6431041d7d67f5a4188cb2fb5da8195cb63a059f8007fb81dfb077e81ba42458819b8076e8bed6e01fe00ab071881ff907ad41cee07d53e5600799c1db6060e01e652c2ecc5e11225fc081836077c97071901e7567a064e0193a07b941e77073a81ab2580077e41da3066d54fc1f72484c41e29066dc1db96a063d066cc1f200953108041d6e853b72b04bb57e81eaa0c1de74f2dc87209041e717b0001fa200ecb86044d96ac4c3f6dc82413f37ad001fe6077cc1d7c07ee028c1c3a07fc41ead0b406df0bcc1ce60750a1c81d01aa806ae01cba073d81cf4076c8187007dacdd01eb7194c641494d41e3e078841dad060bc1e3c00b8431042c402e50c410f75f12c1859d98cc22a313112b381931241ee2005079ac1c3cdc8642904032a188100dca8504000b6433041937064d43b6a160166407aec481b854b72b057a81f323b0067dc8621904066d060841dbd0ca86580432a10e01070b41c31067cc1e3e07980d5e6073c7f6dc8641662)) (cond (Nat.blt j 28) 0x16f007b81b9419a307cc028215c1da1073b41c7b074d59061881fac07ce01ee25f96680669c186479bd0032e19016f44336eab64ed2b07ae3f5ec1cafeb6a0406e8201c419d8a01bea06f1a8067f81e20063c83c5bac1ebb6e0065f81f2b726067e01d3407ff01ef3071b99d0032e11010cb43080432d0c601181b2f7f707ae9a9802190c010651a52419f695cb83a0426bf062e4aac1aa75ef01b8818ec62f335071a03adaddaf0aa9af57b841406e106f8c1a068419f7077e418eb0ea0606e407ad1ae4197707c901fff07fc4825bfc19f1072842838074b5880584707bb10dc8428106bc01c6633366c62d07ad5a85fc8183706137c1a12a41419f21a66b91018b66b56ba2a86bb5ecc9ed86a0618f486c101af41d29009543405607fe83941c7c0a0cc4f17ec1fec06399afc1eaf13107bbc1bbe07fc019ba06a816817a0a899bdae0006d841eba079e9aec1ff90e4071ec283213b5fa22307fac18e569af81eae00b74310402e9ccc112e06eec1805e419ef077c5ac5bdc3cc28b30a65218041eeb07fb0800d761504035d9141075a81cb6071901cf4066d01cfe075c8035c8441d74310904182907dcc1eff00fdb75041f325770053100056f8c065b05e09e1995ab80062ed063c07fbc2e81c710a0a0547b06ecd81710679c1de96b407a91aa4196707bd01ee407f9418a7078c44065f48 (cond (Nat.blt j 29) 0x41ae3064941eaf0a194192336d476069ac1fac06b9d8d14d43aa54e0177b24ff8ed58b5f801aa607bc64ed88681001936075e01a3c07e9cc1a413572f07bfdc9019e207dbcb6b7075d02f19e819220a2cc1eac081924430064f81f75061f81ae0002877ca9d76b041ea8064d1ad41c2c3a3075d8494466a00b854505adea72e168107dc4187a06af000a1cdc9c28651300739c287e07ce8193117f070edcb41dad06abdac81ae172a07be9bfc1c293a0075cc489bdc2859bd89aa7b5da810ea9438041aaba9cb64a041fbd0a16aa12666d125eafcb8a041f6e6f0066f40064b01f2d072a1bfc187962007bdc1f2b6a9004a84ec192b0708c1e230a81e1068dc1e390a072407bd1be419b707d9057206750eca918041a3200dca65041aeb07df82801d3d074ef7194ca41060c02ddaa81f29001bff0a41bd068cc1e350649c4981f1c801ef06f5066cc1f6073b1370a3dc1982831758f566a806add39d1063cc1e7d319e001c840c106d06a8b6e1c424107ca01c440c2590c601722280075941df1667060a153fd4c18f101be01e7807fa41d64060a41e5fb81826068a83b6a56016f0141d3d643871b06a76192813f93a26646ef6f02a2c9ed84a057ccacc06fb0c00a3b81fb707306aa806f107b982e018bd5f0864d72b06d935cac10f332d3f5060810c61c2c1001b7307bb1bb48d418f70f6 0x7fb21ca4177437a074b01cee068901a2607ec5cf43e97cc006df41f6200b864304197607ddd9d01a7e1401950841075b41d65074bddc41f3aa9cb65a041d28078c01b7865b743a04187b0ea001a78071a8282707ecc1a22723074981e305b676e079881a7e06cc88a08a5ed400a2cc1ee02818ff62307ca83c418c1eef067065bc5c01c693e0076cc58871aa72dd28176c00b74250488c1d6700b7213041f370a08c1e3e874cb2b040074801de8067f03d01fad0028ad07ae81844063f41ebf07c983a8287f16a0748428b807dd01f3a1695fd07b9418f907ba41a710718cee81dad13c51cb802594c01069d81e78766077981ae80f2953b72b05cbc1ffe07ef1cb4e982b41ab96e5001efd73e06f91e065981a6e07ee459c1daa065a028720a1986d9d841c7207cc5d91cd819f407e8428fd75ba41de40af4c1f330652818b50ea73b076b851c2a41df2073b02ac18b3cb8fd7b0418b12bc36aa9ec86a04f72906ccbabf2da81061b01cff3790019f4a9c865a041fa406bd4073860f07ad8d07cb419621b016173b07cadcc019ee07dec18af735077a990a1c2c10a1d41cf70a2b81f6a008642704286a071a9cf01da2069981fb1541dbc0a70ea643805b8018a706ba41ff44621c36346bb43abf5da817210002d908c10a1a01901aa806ab0036e5941063fcde01eb5101fae953b82b04072f))) (cond (Nat.blt j 33) (cond (Nat.blt j 31) 0x1201de9076c41ce1077e419716660a1b81fa40ea951804285dec1f2c1f206f06dd81dee07aa0282ba64cb2b061932cac1a5c643a041dc1ebd00ea76407723edec1770149948bc007e8d8077a9307fac187d077d018fa066c828bc7ae481e2e6b00f906cf01ff12de941c301c035d8941065f41f8287807c9c03b728014aa6f4201c81db83bc065d1dcd8a3abf71a813a5c64d72b0403b2d90122b01e881c28481de415dfc032e11c1077b418f3066ade9cb0789daa41b3507fa828600a2d4c07f903c81876066a5a81c9c18f6065063d4c80eb9295bbc0321914100b6430041ac1901db176c065001ef77a4201dea063c019a807891a981b320a0f428c1e7007f9c28bc1a7074f828f507ec41b2607ad8e07780907f86192dcac107dc81de50778db901d0197507307bedcad8e419356e8843b72b041f2006f00ea95405da0196576b953b71b043a94c6015fe76772bc84d72b04399bf8007bc46801d351c1db9a96cb4b041fb9061ac197e7690778819a007e841d59f81eaa064b8192a078f01cf6068e1d8d7e093a2101f6b06e98186c06f981f7f076b37218ca410ea8648057e40a86cb4b043f9d857dc007cbc1eeb0a2bc5e81d310a3a01fa40075427046a8197a06a801c1d8c19784c1f6907cd41ea4064a019241780f96af281f7b0075213041b7f6770b807d90306273c417c41aa51a8 (cond (Nat.blt j 32) 0x5b71fb828a407febfb5c82411220e901e7e67ec0a4ac7d81dad0a5902820078e4283207f8818e2078dc1e3507c9419e3101fa90668c19a17e80ca864805f981e2207fd421a317206ff01c3c06388006dcc1c068407ea078d9b16252507efc1e32067801f6a4ee078d01f22078c0282f062fc29281f3076a829610098640041ceb7e200c9650056a8791f9c1e019f26e673707fc5f89dbdf8ddcc6841ba20a2b56c9d8c1b6e07fd41a2013eb43d72b04dd1b9800a38428b50f0067a9ecc7078c819381ef067c06078b80190c941006432305ccae190ca41066e41df7075a4ebc1ef773076e7b876a0c9631804007cdc7ec28bc0a2c12edeb803fae90145ee4032615c107d941ce10ca9508047d07b0889ef41e2a064c01b819e800b643204807bd470a081df85a437e500ca8660419a8065c03b819337ba3a80f307f9c1b707620a1ec0076841ef30679428ef2defc4b027b67b517207f981c3972827707bbc196f7ac170001970c9eb76a041930feb720905ebc286d3a40087b07b61e0067841c6b069b5ebc9ac1faa7b17ba7b2065b400e01f04b0072e070ca952804025948811e21f87ad7b30640a3c828e4073a819be076d81d6406df0287322c00dba75041973065a5ef5eb9eedeb59909bea5b6d2c1a64db2b041ff4001801df20a3b828e0073981cb200ca9650419b7681ff2062901de3 0x52901e772260a4ec28e00a0d96f83a81ffe2a0381f2d1429ec0a3a0286e0a1b029f90a1d81ae196a874a05f885cc1822067a81f622a177e7fe2a62b4ca6db4b0402a19441079b0ba1ae4282b7672a8079a1ef428a7001f7f07ca41ffa07ebc39819bd6e50c1ae1077bc9f438dffc28e6067ac1f3f27e079c41ffc077b403aa19017ee06798ac818210e30f2060801d8b88007df4182507c9db8c28f6066ec1f3907eb41e710a1c07801e27078941def1b7077fc1f3d1b61e71bc7a07fd2b56028e81bd1c1ffa56611ffc19b91e50fec93805972507aba4f218a81001f7a07c91b8028f31b32b21ec7be7f62bca8cb76a043b2192011f81b3001ab71ab1b442b066ccae5eec0242b81e607b90609028690788000a5a48079a42b402d50c01225236073f91d47dc1a260a4909d1ffc1fef7f406ac81ab60a0fc28671610954318041dfb077dc0150c8411fb1b6067c028eb4f40c282506ed81fe9068b0032194011b2067c43c807f8101d7e46b7657a37a40f1070a0192a07be81fed1791f8065bc1c26077a01a2a1f600b6532047e81def077a47ec7f5ecc07f606880a4419ae00db873044763d8643290519ea7b61a8101fc863419aa0a4c019b4702835065a6a7ae1a810639819bf073cc18942270a1067ec1cd50f8427435b43d21b0423b877b6fc071b807ef0a4b432819b10669c1cf1060)) (cond (Nat.blt j 34) 0x41a2707c8c3b21520106f803aa15201060a5b806a72175cac17e0001a6307a949883a41e7b064741f6d3dd84c0dfd1c0a2905f9f077dc1eff078cc02dd0c810a09c196a071986e400a68c1faf07fd49c49803a0a0e91a006984d73f6dbd429285310a5d42967075b4b941d39067b5fb41892c01ea32322428f60a2881af1201f6f07a842067ac19f707e9c1861077e4183f26b0a0a81bff2ac2e37ef060c8287a060c429cbcc007fd029a207eb88fda0a5d02966075b1bd029272e406107a881d384af23106980c73e249c039c3a05fc80a2841af01c1f6e07a80282b0a1fc28f507ce019ec067b83981df60a6b428692e87aa7f22e90cb80182a7fe2b22f676c3e16990e81077ec1e79079d428383428787742b50a2d1b99fa80dca872904784aa5a99aa41f7b7f52ed0a2c9b901e73ca5db4b0402994c8153d001f32060a0b902823077c8afc1fa02e006791a8dfb01f782ea001fa707cc5bb4292007d8c3941e31077dc1df9078a41f67174547801ffe070fcafc1c3d0a0906c01df51bb1e443b0678c6cdfac00a5e81fa6068e047360a5b0293e0759126ec0a3fcaf01fb6648dc1d304a7079e88a41eb60edb87210904af01f7d4028ec067841f2f078bdfa4af41f65dc872190478c1f742e600297707e8c994f6e90a3f14941d2d06785f8419e307ecd60bb0a5a48d01deb0a688283e (cond (Nat.blt j 35) 0x10018b77f00018b6fed3209040062d17cc0062cdefc0074e01a26001d376eb001d36064900074d50b80074d0196a001d33065c40074c81971001d310cba518040074bd9e400a5d403b7290100297300edca2040074a8fb000628d59c007fec19a6001d2763d001d263fe001ff900a98550400a7a53d800a7a1c9000a0ac029d9441001fed00d98330400a1816a400a0d001d50cc1001fed00b98230400a1b401d8c84100282e00754170400a1b4dd000a1b001d884410130a3e81a7518206ecdcb01dab0729418680a1b81d7500186a4829310a3dc1dae0a2b42a2907d983066d050a3e41de016107ff829a0068f828ef069d029a80a2d5398a063b019b8070a81a3816507cf81caa071d81e785717690a7e528019b60a2e55e8282476606f89d915e41efc069895de56e18a810029b4061a034028f707780186e075a9384292f0a3d41dac0a2ac2a2707d905076f828ef069c81dae0a2cc1c28079d1ca41b7006db81bb20ff069e81a60161269b85d72b049281caf071cc1f2d07a7ed06fac589ec0d2059400a6c81fbf3828f5076eb2a79dac1076f4186b0759d2f8292c0a3c81da90a2a02a2407d842614860107df01db60a3adc801fec07de019fc07fa01db40a19c1c7e079c01b6c954b73b041b69854b73b043aa552010fea94804261502010985418044983d5b801ca6071abb23ddac1 0x40254c8410a6a801882c187b0a1a81f36071a829b77e90a1d01bfc0619029508da91cec286e06ec01c62066d92b3610c424109743180400c2a2d0040aae40102a2800407300447e0037670020a8fc00e60a6b42d070a0c81e6e0a4841d38081c66079901f2e063f4286e06ac800e50a6b060a0c41e6d0a4801d370a2942cc1dff0a10a79029aa0798429600aaf01ff90ba079d428350a69029680c1d29061e0b07284abc1c230ca854804c06ac000e30a6a840a0bc1e6b0a3f81d350a28c2c41ffd079c41af10a7b01e730a0cc1fbb077f41fc2f860798c2e8010c40012ab7afdb7310904ea4292007ca5eb428690a1841aad3b3062d400ae0e00a69429a706c88e0a58c5072e1ee41c6206cab6e190e410a3f030a4881d230628c255042010759000bd0a6901e670ab2c32a5520106bf8293f072d1ed41c3e06c997a8d0618c1e6a06bb01df60780a6ec29a1078e029370aacc1ff00b106ba81e6c0a0b0297b061bc02dcc941071d41bf90c95218043b2a520100ca94204ab418ea0fec9480727b6168147b495854d73b0429c32e15201002842cc297a06bd41ded070cc1e317ac2f907494cbc0063abb67e1ec10018e85bd0018e7fed854904006397fb61ce410018e3fed843904006387fb614a410018bf6fa0018be5b50018bd4ad0018bc7a00018bb62b0018ba7b90018b96bd0018b86ad)))) (cond (Nat.blt j 42) (cond (Nat.blt j 39) (cond (Nat.blt j 37) 0x1fd821090419e902eb610e81ba3d82b042d02ddae90c6082c1067f4006e0a1d8ff818e07aaca7d84b041a2606fec1c3b0a6881bfd0bb0a1ec1ded066bc28a7001a01a81b42975242060ac28b606be018be7a8068950d91e4006706a0a1cc1df50a5f029bedca97390428a6101f2000db84307fae10a4106bc02a158c1af47a4001901a0286f079fc1d7f06ab01ca50a7d0edc297a3790a6e029b400b8747041bf40a2c02870ba7d83b042981af14727a10019418018c1d6e0acc81aac0a290c062d4dc1c901e2a0e7070d8025d4481079ac2aa90a1e440a6d829b2075ec1e7f071b4036dcd413740a1b0036d0c4107aad40a7b90a8290006179c2028a07ff1c2b240c2b025c84201076ec1ee12c286948069c7c18af0a1f81f6a071f829eb7fd0a2a01c30061e02e42a3b0a1e060a59d0df2e3b4ac176e0e8072e41be3009721205bec297300982160456704bd77b7307b1723067a41cb972549c9006d80a1e81f664610a1982a370a1d018ab00ca964041cf90d0cc8009731204da9c84c01354021cc8c17f50a2801f3a07d881c76070a0287a06bf0286024cc832994201367965b83b059660428107595965cc6816bb0a1801f41ef06ab00d821505e9c1e1d0e086c1731820b041a2300287806ef1d901ee4074b0024b07ce41c6d0a6e9fb01bff4af875d21b05d882836076e81f2e7a2 (cond (Nat.blt j 38) 0x1064f1691058c8281002a6606b954ec1aee002d82d02e43c81b6400dca75041ee50798429e800dca95041f300a6fc4fc29a706988806ddca97490772a5ca410a89c29eb0ad076061cc28fe07da93857b03fb1da010658610f486c1a5c743a043f71d3b4ac1002ac2b82b42c029a0068ec4e01abb0a8e018e20668c1ee10e90a781ea85077841af406b9c02994481068dd9a03b2946015784bd4e7064e41c3d067891ec28bb4f206cdc28e7070e76e5cca414be4bd002a82b029c4d01ab74ee0a5f02a343fb57f43c07d9dcfb729cca410a3d134ef07d812dc1b345e2064e028e40a2a5c973a0772950a41974b82b0419f00a991cfc19b70028829018c1db00a6bc28ae07af81e3007c8029f30a6ddc061942aea0a3c028bc07ea81f3c6c380398aca9d84b042a5c86010a6c5706be81ba41c3d4e801c0ed80329950106dfc1daf076d4329506010a4817b56cc2a2f103983a596608681068cc1b6507ccd7bd8fc19ee439820a041df201bd1be13897b419ec001e81ec1f028a66d30b8ca9d87b041e270a6b82f43e429a64c183c0a39c1f3307bdc28290769c2b6b0abe01a36467070ac1c6bca5d84b041d280a8a428a60ca5218042a38067a36e9cca41067a01aae00a74300429d0c6010679c29ad0ea0eb0a7dded9b840294c841183b4029cc481081a240687660bd768001c9afd4e9c8681 0x1c96ed2b0697258e81003c03c83d42fc18b30a4f81ff807ff02baa0a2c8283e07da01d32073d989570a9dcdbc1aa60a6817802976722643e76d8c424106ba400ec0ee0f00f3515a04b02f418b10a4f01ff606290293807febfb20ca414fe060b01b6b954c83b042ba60a0e81f64074b988535790669029700a9cd6f01be2dc96439041af75b8065996003b83b43b019f616c077e02bbc0a7dc1ee4079e01f6806fa01eae0a7fc4a019fd06df01b7a0c816d16213e0feba5804197b0605b7078942937563060a000ea0ed0e8126077d829f50af880150c5c10054312041df6069c01aba00a65340418a8072ec1d750a4cf61d0c6410aa941f7e4f5071e04d428f606dc818277770038c3943a01df10aed41ea7067d84841e710a7e01eff0a8d1207d8418fa182a6206bd80194c8c1069b194e60ac14ff062914ec1b2a1760a4bc1abb07fa41f7b064f0197906cfc4c81b6f069de5ae10e810659658ee0ac10a59428a306cc060750a9c01df3565003802f81efa0a8bcd077b0b0c20a9bca5390628400e20bd0bf0fb0a8b81cff06c981df9062814dd3dc292b0a3e41fe506cec412e0a58c1b6b5828fb002f02f83843e82a33061fd4db61cc82410a4a41fe31c2b750a1f41cff5f0954b83b06992e0ec15a90a4fc29fc0e24f716e06acc2069bc1b6712a06cdc1971573064d16984002f6592e0ec1)) (cond (Nat.blt j 40) 0x42bc19c2b250a6c829e80a7986b46c82c221ef0a8f4a16e5290761760631a1062d01bbe063bc296e0610ab849079801b24074996d870a5894f01ef80a9065bc18ae141fea0738818737b65220690afb01d7edb97209042063914b45fc2af07be07ffc29fe014c5c82c1069f0183c07fec012e0a98402150841078c41c63063805dc1a7a004a44bc1cbe07f901e32078d01b2496b853a04012812a12d078d81b780e90a77c29be0abf429aa06e00d8733045b42a340a6fda17816506ed585200f6063a829750a0bc28390a69c6a4192e201cfb072e69b2e5681a65b83b041fbf060e82aa806addea85c76e54ca41079f8c61082810a4d42a58420196b831a0401201221250aac44f85c41bae0a4f93e43bc18e30a5b828280ada0293a0a8b46a01937069b84073d83c5698293252c4f2061e81e4193f069981e36077801b3c0a9fc1f13dc59c5b2dd750ec106ce832dd4601003f43ec3fc4884ec5b81bab062cc2b6106f06380296b1b36e9078ac2a2a06ba81b6606acc1e7d078cc192807edc306dba56e10e8106ab16881e3006f0f816c06cbc1c41c000f90fd078c44e45b01ba90a4e418b10acfc1b43a85f429a100b965704032e55015270abc81c8032d9401067d43fb1960114197c602a7223600a6536069b190e816b1bb61281068078a01a419c59000f80f506bb46a13c54c458c1b26 (cond (Nat.blt j 41) 0x7e1d082411a21380a1c59f82afa065c06b81c65a5cb93a056bdaaa1d0c82417bf06d84606ec03b65960106bf258f60ac1b96d83b05ab029ea72395b721a0401337ef0a5d01b7e67bb93d82b0432e54601519320a0400a9d41dfe072a02abd10013d13f1620a4ac2aa80a69419200ae9429770a6ac28eb07ee41ee9070942a726af07fdc685b88187f073bc6a02a74079cc1974b73d82b041ca606e941f2972dce810aae8013a13c1292c29a217f070d818fd0ae8829740a6a02e46f01e6806ea86f81e6a06ab84081ee6061ec2a6f0a9c41e7417e061a0013e13913b1bd0799c1ba90b81bb063f029a70ae842973284a029a117e0c29270aa907f81ef7079a41b2d40296b0fa0700a6e42c2b06e947e02977a5cb94a047060d81e3606180cb41863060d0d17c004f01e651fc07bd41e6706cace0a5a4406a981de706ea828fd07ecc183f531820b0402614c81004e42966070c01e6406aa01b28079881b82ae50a5e8297c082972073f81fb007b801aa5077902a690abd41fee178073981ca20700a7f41b327ab7ac079b01b340e67ad07691eb801381350798c1b27074a41c2f06a9c1e6106d06e0a5e4297b06feee5f60ec10639c1e3807fb05d81ce47ae060b81ca07b806e0a9b4183a0a7ec0150c0817a67f43741267ae0e3004c04d44c86d01e3e1f5063cc297e07bb82b780a5a81ba00f1 0x429b317206db81bea07c844954b82b04dcc2aeb0abfc19ed643b82b041b7e63873473e75d804c41901def065005f068c6805f819419a50658429ec0aaac90fd064d05b428a606f0a79878c66b70a6c05bc1b6b07bd819a90a0e028c7881efe06f9c1eac06fb83941bef0af9829b813f0b50a7f9dec183a0a589ff1bd07b81eec73d0c1b7606ec41efc173b73d21b057a818c1ce7005f05f8193f0af9029b613217206eb41eb095b731a06dd360ec10a2a0e005f45f81aa51fb0abf14ec19b006cac1d6f074ac19350a0cdd4e10ac10aab5ff41d81ae607c901ef2a7cb95a041d9ac01dc29a9005d05d85e1d065f459419c29be1bb064e429e40a1f82bbe0a6c0192c07a901be61370f50ad0adac29f80a7d87e029640ab84d6829b4202aab0aaa5fec1e7c0a4c01cee061f41eac732840b04293f1e10788e5ced0ac1b73d42b041df106ab05801df3061f020abd819aa36606e005dc1bbba65b73b04589006eb429a31bc6aa519820a051005bc5c43b87c41e7d06efc4c029829ef0ad9029f1060593065d819320a6f428296f40748429350a4cc19a6082aee0af36206c9429f5071cc016c16e1701730ed1f0079f01bbe12f0a50a7b82b630a7c1f5520a6b029b66f31b90a4f02ab9064c42bb60a6a06c829bc0a0a01d20066953441868a5cb74a041dbd00b972304036e5c41064869721d281))) (cond (Nat.blt j 45) (cond (Nat.blt j 43) 0x122c22b141de1101d2f1c3a90ca602c15fb0079479c78c7a81ef3070d46985903f02bba0a99c2a650a9ec99c19a81b4065ec2c2d0a8cc28f10a7fc28ed0b60a8b42a2b073848a82b019ec07006d2710e1b75d83b041902a6a073a180a5c8286007dc01cac0abe48a01d2c201c2d0cb6518041bff0789448c1dad65b973a0596e50e8177f0adc82b6006cc9cc6602c1627074a838c32dcc601517430a0428c58c8a401bd1bf2c6b088819a00a8ac28e50b09429f70a3a41eeb4002e594810a9b0032d95010cb54180470adac2b690ad85bbd52e5ce81b64d83b05fa9aa1cca602c10cb6418041efe121739820a05ee088001b307ba82e5c8601147ec7f84439821a05dd01be5631820b0459c1af57690028fe06f841ee472206c8400a3f5c884d419fc0acb81be27f90ee7657b206bcc007b901df0078f83b84c82b3f0adbc2af90acb45804d001af0a8cc8e429eb975b83b041b41ec5b81b62076881dee0acf4010c80c12429710a4c4206f9c1ee117e06bc4684192506e8c680023107bc01da00a7a00150400106f90182806bbc025d04810648832e50601743820b06e5360ec1519430a0400e30ac89c081bbf0655018c7b80078c82b6307a884981884d001a117f1a31a6120064dc19640a7bc5c028a90720a7a47981a019a8309071f429e70afa429bb07abc1bf11620b80a8843a1ae82b32 (cond (Nat.blt j 44) 0x42f500a9bc2a6d06d9c03721c412620a9d29f614e8119a815e57e8597d843a05a818268064ac2ba716007cb89ad30ff068ac1e20a97d43b049a254ed0ac10a9902a8196700891bc019f1076d4187d0a8cc02250a8f81c69077d82bb10aeac286e079882870260070f0aa829bc0a4b02a32061f003b60d41db95439042b390bf742830b0402614481519420a05460c8281b94d32b0499801fd1fb0ac9500a8d81f34071841dee07ae82b63182ba90ae9428660a191cb42868eb87439041c330abe82a29064ac2a6562cdb97439072e3b4ec10acc098a1d34cac1007d47cc7e01f2f070f01de906e8c8c42b202c2a310abe01fff0b0f4a902b6e0adc02b6a567299bc70add84bc1b7d0085321056ec2af10097522058e81fe500d8755041fb80a8f82a2207eb828aa0a3e029a80649439c3a14ca102c106e8614f50ac107da88e83b43b03b801f2070d89e41b7a075942931975b43b041dfa5ad065958882a2e16d070a029fe0709c1d24b97d42b048dc01ed0ad859956fc1f266b95fe075f01d7a075d01c266205ff007a47ac7b81f250abb81ff50b0cc1c32076fc9e82b640ad809a8282307dd41e2b0abf82b7a0a28c1d7b1250709422275b8071dd8c801e81ed1e90acf49a41f740abf428a2075d8029d4d0107c8c1c300a0841e290ade02b380a5d42aec07fcc2c310a8842b3a0a8bc1ce3 0x42d344c2d2c07bc01df407ce82d300b0842bab0a9c8019485010648150aa9caa818b2241d3f0ab8420a9f5ec429ed341bb8008f89802d32442d344930a7901eee0affc18ff074f82d2c2f1548d41f640aab028f8077c82a700b38c2aa62caa0193a50aa42ce107da8296a07a802bef643982b07e1c842410a7802ca40a9d83c81d24db9f87b04d274076fc1bf50aaee50f60ac1074e01b6406ac2992e0ac106cd42b78163c6ed94a0402390b4aca063e0ab02a650a7a41d2106ec196a5ca81008d48dc8e8f0b4ac92829bb07cecc0aa8c28ef0b4a480b4842cfa071f81ca507b941de90afd82a67063d9c86102c10a9f09f819300c1de60a98829e6073f81bad07898025d0941008dc8d02d26142d281870a6e01c7b07b882bf3063cc1d2e070e872109042cf60b48d1f159c6a01d231a90c2a6f65b972a0429be06ea4022f2310b48c021cc9410b490021cc54100872110429b207af02bed063b42a74721820b049db6e1cc6410a9e1c86042c10a7ec2a6f07cbc28e3076f42a3b07cd42935079ac2bba0add01dff0b3dc1cf1974b81b043c419300e9061ec1f26068fc19a20a60e2008ac8b089c8948a8aac2b3407cd42cf92ec071dcb981c731e81a62a913e0aff0a882aa70aaa56dc19b40632b80adf82b7c07d8c1ee90ae882b2c071c02b720a0cc282d0b1c42c6d0a9842a3f7c2a650f0)) (cond (Nat.blt j 47) (cond (Nat.blt j 46) 0x1075e018bd0ad842b2c0abd81c2aa43b82b0694ee0ac1a54b82b0429e1074e41ca4062b818af53b971a041d7e062cc1fe4719810a05be0afa932d8a81062cc026d26f272381ae106bbc1c6106b8990670b58c1902abb0610620a7c42cb50aa9c40a7942d610600b4e4192e063481aea0aad41d692b842b2c1d710b1902b290abcc1ce712806b8c1d6b0abb4a0aee82bb81b412106ae82bfe074b43be50ee0ac1071ac40aebc1fac069cd0fc2beb7af081f6007b89ed5ecc1da6076a81b24068e41d6e068e8026b27026d0650b4fde064b0c06afc1ae0241d6f073941ae1075a42aeb0759c2af10b5841882ab97c18029ef070fc2ab30612b60b188498021cc4c10a78870aedc6c42bfb0aed41ab70ec071a659360ac107ea41a7043c0afa1eac1cba0b4d42cb10aa8c1ae64276b6123743d82b042ba70fc072c82a66072d02b6100b9521041ebb3130abdc5c1ff9eb3b2fe1ec12af170c6ed74a040264269266782d385c1925141ab806ae42075a01cbe06ae81d620abe82aea0aab1a2af075802d3a6c2cac0a9f81ae10aac986429e80e507bc01cb8072d02af40a6c81fa60afac1867061d80265268101ab72b8742d375819240758c2ae50abec1d3f0b4bc1bf90a80a7c41d2b0a906ef0025cc9414292e5ce817b30afa02bac0a6bc18a3061f4026026231a0b4d945429e607d9970aab828fa 0x41aa7068ac2b312ba32f0a5b4297d0975108054610828196b851a04006438b91f50afcb0672e264b8580a38428a714406bf7297b52c132506a8aa5750ec10bb0acac1def0b0f8297772e067c01fe3069dc1a72070b000612d13c180af0af977d90620645870a29002a5d5010b2d028bb06de029ff07b9d9f01ee90b0b02c3e0b0c8021cc9c1069f5acc7b42b28077b01af90a5d1cac03b2a4411ae069cc008716e0040abc402043750092ba069880282cfe00a0a1cc0282af000b2b1067dc028ac09b00282da100a0aaf002c2c7e00b0b0f4034aac28b700c0b4d403100a18402d00a5c8028f078cc024e0a7e8020d0a18401cc078b0018b0a0f401876700050b4800141e760043260030b48c014a881ce30042a106fe800c2ced0020b3b8027927b27e0730b5bc2d6d07006c0ab9da071b4d0b1882c600a79c29b9081d751732b72bf6aa4f82ea009e09e89f4c0b18429e6073b02c390720b5b81bc2ae606c06d0a7f03e42afe0b1c5c899071b02c3f061e029b80b0c42c3706bb42d6c06b060bc37202e02e10ab801d2807499aa5bc81a73070b81b2a06dd5c981b24727071de97259281062e818b5009d89ec9e0a0b0fc29e45c1c6a0700b5b01b42ae406a06b0a7e82c3d061d82f018b20b0dc1cea0f70abf02b260b0bc2c350b5d01aea2eb0b5aa1cf60ac1062fed5360ac10aaf01d74) (cond (Nat.blt j 48) 0x41d25f60868100507436b0053d11b100532c0748401580040adb40102ca700a3220a0ac00aa32707c07730a0a72db3c2b6606d8028ec3a1068dce3691f906af41abc0020a50746e20050750a990018c8428250050b7a001c1dc2ab500607600cb845040101d029b40030640a68c00c2801e2a0020ad9402f82f62f907706b06ae9b8ccf402fa2f706007d0792f406a2f806f06838032a554106cc8dcc2b380a2f8032995410a4d4297d0a6b41a2807894ba81ffb33a0689920ca6318041aad4a9ae14e8106aac0214c54101968180bc4191b0777819c2b37070bc5331333067d8ce82b3d07fd4cd81eeb4c2c3e0b1c01869178102b210a2dee5f50ec106aa0aec1ff8067dee7614e810165cbb0bb8185d074601c4bbc199b2f1a9d875a042b3332f067c8cc8f0b1b05d01ff132d0c1c2b0ace47881aa50a2d42b2d070902068c05e01fbb0a19c7a8006b06f54ba946df07258bbc2b32067c4cc4e070a82b3832c00db853047815b01ee532d065b828631e71e81e900ba8bac1c01b1b741acbb4a0abe8506c981ba50a8b01ef46a907bf02c390b1ac40acd938c28baeb8532904021d4d8100b9d0064741b41a8199f4cba8c8c29270a5bc29ed0a5fdcb41df71bc065a819fa0f606bf55a03e0cc4283f1e31e41e500190ba592e62e4501a173de182af6322075d070aca032a5860132a0a2b41fb3 0x400836c283e003301aed0032850660020a00a3e40082b6201724e4cc2270641610020a6068dc00cf009731004018e))))))

theorem ok : empty (outer blk 49 700 50 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_case2Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 49 700 50 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v291]
      cases h 1 2 3 <;> cases h 11 13 14 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 1 2 3 <;> cases h 11 13 14 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292, v3021]
      cases h 1 2 4 <;> cases h 11 12 13 <;> decide
    · revert c3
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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,false)],[(2475,false)],[(291,true)],[(3038,true)],[(292,false),(3021,false)],[(292,false)],[(18,true)]]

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
  (cond (Nat.blt j 18) (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1095310804013906531080401380a9210804013609821080401340b721080401320a72108040130097210804012e087210804012c0b6210804012a0a6210804012809621080401260a52108040124095210804012206521080401201210b321080400fe0ff0a321080400fc0fd09321080400fa0fb08321080400f80f907321080400f60f706321080400f40f5053210804007e00fedb404007c00edcb704007a00edcb504007800edcb004007600edba404007100eba9304006f00dba9304006d00cba9304006b00cba9104006c00edb8404006700ba98504006500ba98304006300ba97304007a00d987004007800b98700407402ea59c101b00ba9650406402ea58c101100c9860040440325d90100f00a9764040380361d80100c00c87600402802e1d88100800b87600401802a1d8810040600098764040000000f05d0098762040000005f0402ea55c10000001fc100edb44040540261d18101300987440403002d9504100a00a6543040200259504100600865430401001d9504100000013c10065437040100261c98100000007c10098724040540210c9410130054325040500310854101200c42110404002d0854100e00842150403001d0854100a00742130402001d084410060064211040284004321204020000027c100432100400c014c41010000002bc1000006f0400c84081 0x126bcb74219040269da74219040267f874219040265e874219040263d874219040261c87421904023fb87421904023dd86421904008898023a1fc0ab76542190400b6ed7630904007b1e4ba98109040077ba841090401e30fedba80401e10fedb980401bf0fedb880401bd0fedb780401bb0fedb680401b90edba680401b70edb9680401b50edb8680401b30edb7680401aa0ed97680401a80ec97680401a60dc97680401a40cb97680401a20ea97680401a00ca976804017f0ed876804017d0ec876804017b0dc87680401790eb87680401770db87680401750cb87680401730ea87680401710ca876804016f1ab0e9876804016d1a90d9876804016b1a70c987680400c49800849c01671a30a9876804016b0fedb580401690edba580401670edb9580401650edb8580401630edb65804013b1770987658040085b40138174098764804013c0fedb3804013a0edba380401380edb9380401360edb63804012e16a09876380401680987538040127098653804012e0edb4380401620987438040121098643804012213e098762804013c098752804013a09874280400f909864280400fa1360987618040134098741804013209874080400f1098630804012e098720804012c09871080400eb098610804016509831080401630b631080401610a6310804013f096310804013d0b5310804013b) (cond (Nat.blt j 3) 0x40328ba965290402a2dca93290402a0324dba932904027e322cba9329040088c8027d1b62ffba9832904027ddb9732904027b2fbba9732904027bdba6329040279dc96329040277db963290402752f3ba963290402731e1ed763290402711bffc7632904026f1bddb7632904026d1bbba7632904026ddb9532904026b2e7ba95329040269dc85329040267db85329040265db75329040263da75329040261c87532904023fb87532904023db86532904023b17af765329040239178e765329040237176d765329040235174c765329040233172b765329040163ecb9819040161dcb9819040160dca981904013e2a7dba981904013c2a5cba981904013a2a3ba98419040136ba874190402b3b86541904016dfc7631904016bdc7631904013ce76531904013ad765319040138b7653190402e4db64319040126dba821904012626fba9821904026dba97219040120ba872190400feba86219040163db76219040128c7652190402b5fed42190402b3fdc42190402b1edc42190402affdb42190402addcb42190402abdb942190402a9fe842190402a7fd842190402a5ed842190402a3dc842190402a1db8421904027fcb8421904027d0e0ba8421904027bfe74219040279fd74219040277ed74219040275fc74219040273ec74219040271dc7421904026ffb7421904026ddb74219040 0x1012b250b106c100bbd0e2a62d06c1012a1d0a606c1011b54e61c681011ad8a61c681011a54a61c6810119d2810a61c681011f990a1c6c1011f1d0a106c100bad94dc86c1011f54e48428100b9d94dc82c100b9594dc42c100b99909c42c100bb98dd0828100bb18dd4428100ba98dd04281011bcba18dc84281011b54dc84281011ad4d88428100a97fb72624100a9bfb2e624100a97fb6a624100a8ffb2a624100a87f72a6241009ffb72a6241009f4f9bb2ea6241009ecf9372ea6241009e4f8b6ea61641009db72e61241009d772a61241009ccef36ea61241009c4eeb2ea61241009b72ea1d24100edb2ea55241009aced2ea615241009dfb71d5241009d772dd5241009cff69d5241009c76e9d5241009bfb65d5241009b7725d5241009af6e5d5241009a72e5d52410099ce8aea5d524100997f61d52410098fb61d524100987f21d5241008ff721d5241008f76e1d5241008ef2e1d5241008e48a6ea1d524100e9b72d9524100e93fa99524100e8bb299524100e837299524100dfb6e99524100df32e99524100debb659524100de37259524100ddb6e59524100dd32e59524100dc8cfaea59524100dc3b619524100dbb7219524100db36e19524100dab2e19524100da07a6ea195241007a372e60a410079ccc36ea60a4100794cbb2ea60a4100cb36ea54a4100cab2ea54a41)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x55c2a4edcac1013ca14edcac1013c194edcac1013ba14ed8ac100ffd5a2a62d0ac10138959aa4ed0ac10139a98ed0ac10139258ed0ac10138a18ed0ac1013810b9d8ed0ac10138294ed0ac1012fa14ed0ac1012f1d4ed0ac1012c28ee5ca81012ba8ee1ca81012ba4ee1ca81012aa8ee58a81012a28ee18a810129a8ee54a81012928ee14a81012924ee14a81012828edd4a81011fa8ed94a81011f28ee50a81012898ee50a81012894ee50a81011da8ee10a81011d28edd0a81011ca8ed90a81011ca4ed90a81011d8f91d8ea0ac1011d994ea0ac1011c98ea5ca81011c94ea5ca81011a24ea1ca81011b18ea1ca81011b14ea58a810118a4ea18a81011a14ea18a81010fa4ea14a81011898ea50a81011894ea50a81010e24ea10a81010f18ea10a81010d24e9d0a81010e18e9d0a81010e14e9d0a81010ba4e990a8100ba50b24e950a81010c994e60ac1010c194e5cac10138d9661ca81013850a98e61ca81012fd0a94e61ca81010998e614a81010918e5d4a81010898e610a81010894e610a8100ff98e5d0a8100ff94e5d0a8100ff1d4e1cac100fe994e1cac10138d90e1cac100fd9d4e10ac100fd194e10ac100fc8cc594dd0ac1012fa10b706c1012f1d0b706c1012ea50b206c1012e1d0b206c1012dad0b1c6c1012d190b1c6c100bdea63106c1012c2d0b106c1012ba90b106c1 0x162ab53d82b0406f3743d82b040626853d72b0405faca3d42b0405fcb83d42b0405feb63d42b0405fc863d42b0405fa568763d42b0405eeb3da72a0405ecb3d972a0405f653d972a0405e8b3da62a0405e6b3d962a0405e4b3d952a0405e4ba3c82b0405e8a73c82b0405e8b63c82b0405e6a63c82b0405e4532763c82b0405e4b53c82b0405e2a53c82b0405e0953c82b0405be653c82b0406a7a43c82b0405b2a93c72b0405b8a53c72b0405b6953c72b0405b4653c72b0404e5a98c42b0405a8a93c42b0405aca63c42b0405aa863c42b0405a84f6763c42b0405a8753c42b04057ca3cb92a04057aa3cb82a04057a93cb82a040576a3cb72a040572b3ca72a04057493ca72a04056eb3c972a04056ea3c972a04056ab3c872a04056aa3c872a04056a93c872a040566a3cb62a04056693cb62a040560b3ca62a04053eb3c962a04053ea3c962a04053ca3c862a04053c93c862a040536b3c952a040536a3c952a040532b3c852a040532a3c852a04052eb3c752a04052ea3c652a04052ab3c942a04052aa3c942a040526b3c842a040526a3c842a040524a3c742a0405f743c742a04052a53c642a0403bd4fcb3c542a0403bb4fca3c542a0405a0a97b82b0404fa57ea93b82b0404fea63b82b0404fc963b82b0404fca53b82b0404fa953b82b0404f8653b82b040429572a98b72b0404ec) (cond (Nat.blt j 7) 0x1bac876a0407b9b9c876a0407b7a9c876a0407b57b8a9b876a0407b9caedb5a0407b4ba9d75b0407b2ba9c85b04066398ca75a0406657aea98b75b0407aca9b875a0407aaa9b865a04063bc98ed4b04063da98ed4b0407b8c65ed4b0407b6b65ed4b0407b4a65ed4b0407a1c8edb4a04077f62b98edb4a04077dc7edb4a04077b7ac65edb4a0407aa65ec74a04062ba98dc4b040637b75dc4b040635a75dc4b040633975dc4b040631875dc4b04077ea65dc4b04077c965dc4b04077a865dc4b0405f7c98db4b040776a65db4b040774865db4b04073eba9d84b040621b75d84b0405ffa75d84b04076cb65d84b04076aa65d84b040768965d84b040732ba9d74b040764c65d74b040762b65d74b040760865d74b04073e65dc94a04073c65dc74a0405bda98cb4b040738a65cb4b040736965cb4b040734865cb4b0406feba9c84b0405e1a75c84b0405bf975c84b04072ca65c84b04072a965c84b0406f4ba9c74b040726a65c74b040724865c74b04072265cb74a04072065ca74a0406fe65c874a0406e8a97b84b0406e6a95b84b0405a9a75b84b0406f6a65b84b0406f4965b84b0406bea96b74b040571a86b74b0406baa95b74b04056da85b74b0406eaa65b74b0406e8965b74b0406e6865b74b0406e465b974a0406e265a974a0406e065a874a0406e36be659874a04062aa63d82b040 (cond (Nat.blt j 8) 0x52b4d4eb01c801d81c03f2e56010fcb968057cd79ce01bcc3c55c53fc75ea0eb00a9656042a550a01103f258e010fc9658050dc68da90000ed875056f95c42a58c2010a96538052ed197b61c86416ad42cc95d74b043f254e0101bbdbcc3ea54e010fa9638056843e43d42f41820ed75219057e72e3b5ec177e0fcb868055c80062a2ebfb66810018a6bafec9a04006292ebf726810018a2baedc9a0400628f2bb6e68101cd4187eba9fe8b04072fec9fd8b040730eb9fd8b04072ecb9fd8b04072dca9fd8b04072b061d2ea7f62c101c8fb67f22c101c9bae7f22c101c96a7fb628101c8ea7fb228101bf727f2e28101bfb2e7b62c101bf72a7b62c101bec1864ba9ed8b0406f9a9edc8a0400618f2bb6e2810018616f1c9edb8a040060fdbcea7b6e28101bc6a7b2e28101bbc1838ba9dc8b0406edca9db8b0406eba9dcb8a040060d72bb6de81001833c9edb7a040060c723b6de8100182fa8edb7a040060aaea761ec1001828ba9c87b0400608fb7e1da81001821ecf876a040060972bb6da81001823a9edb6a0407fbdce876a0407f9cbe876a0407f7dae876a0407f5cae876a0407f3d9e876a0407f1c9e876a0407f2ba9d86b0407f0ba9d76b0407ebcbd876a0407e9cad876a0407e7bad876a0407e5c9d876a0407e3b9d876a0407e1a9d876a0407e2ba9c86b0407e0ba9c76b0407bb 0x1edc84190418bd752841b0406b14f832c53edc8e76b043f719601166771192f8dc93b8297b721c641bac865a055b83ee94e0152f0bd37ddc9e76b040edc872907fa1c8641bac874a042f83ee90e0101de98a8187b6e957e63677c7a20fedc98043fb72e015740fecba8041a8b00a9635052b99852d857231fe0d3a1190197e0cba658042905ac00a20cb653804aa45941b00772622062dc3b83a83903fae9a010cb96580403ea59015e54a10fa653804076d62977366077130d5e32c2ff2ffb62810fa9308041fdecc0258c08113a764677b8fed7a072ffb5e817fb0ca653806a72dda815ee0fca938072bee1a8101cedd8d7fc02a58c010cba638044dd6dd595d8dfa01b568d8c1fc84c41a01b81a54a41c11ec02a54c010610cba53804806d2755bd475ed874190570cb96380402994901537410a07b6104241281867629841a056ccaac0730472060cc191ce1ce9efd9fd2a92893d9bceeb619681ed8710906e575d2c1ba5d74b0432e54e0100a5424041eb2ffb66810618b63f9da814e06e72a4d95e74b04052a72e5327346210fcb7680490fcba68054f17cd688488f9818213d85fb0fc4c31d2bad963a04046246a639841a0586b6064cc0361d14100874120405220fcba380515f400fcb94072e75dac13b30794002e58c814ea0fcb63805056f43b3ad3bd0a953080772e1c641435)))) (cond (Nat.blt j 13) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x41829721d2810054302057c9f743810b05cfec81090658b206c101fe818221aa6b20648c900fedc4041901879065a8a3a1063e9da83fb5da015727bb2ae72b07c00fedc60418212419745f537d0611ff5fd06306422d062981f4288c5b15ab35ed94844801f837294e015ea07e4e972192815ab13556936fd96e74b042a590e0101fc9fe9aa818fb7695f878689ccdff018720628428419637dd00dcb32040372d48100dcb92059225375377065b03fc3fb1da01063bd7b819507215685284e45ae0725a07b50dca65804b847073dc8fe7b0569968194e1c6c17aa4f5421072dc9e74b041c837254e0112bc95e74b0407e71f13bd00ba654043ee996010ba5428044b84981c06d06e03fb296010dc9658069725d281dc9e87b04016f677063a0a7364b30dca76804cf8d90192f207997a9a89bfc3d0bf1b1e817e70be15c070dca638043fb29a010a34ee524773ba7c84b043ee9ce01ca7e84b05da848c07b8064a40372e88116766f06383b720864133c1be0ec2f44c78141765bc098542807b72152413e25e03382a44d40fba638042e98c201edc8409052063b83ec3cd6840194c081753840b05ca610681fe85219042a5d4e0137ec97e85b0403301b20fdc768056fc3f729a010fdca38043f7292010fdca5804edccd4cbc80bb2e3edc8749046b82e994e01273a65c82b069b21d681 0x42b4fa09a85e0e80926c0e0068d1ee54d8186c074066fd8f8a66e6321775aa7f916e97212c132d0da7538041858c803c186706e067066c02a47bdd6f7065a02a8f9499c5d4df462690bd1ff7b6533061a41c419bc63b1c1a58f418ee06f66b72338ec425a74791260e00a30ad0b20bf17f3b35b567d0b400186677f381b419819af0a81ee71bd819670a93e426617437c149a02f07f8de17c01a01868070066ed8f1d00edc8505fd1fc9fb8cb4bbc2843fb69a0156e2400618ddf0b06a063066b02947ad96f306590298f8498c5c4de7fb21d2412640b81fa3745ec7b152e061901b019b76360eca76804ee418d8dd86656fd061a418e800a753004484f895b168803729481b6dca5a05f9cb0b653080769fa12c1626539810a04e958a72c81b040060c4181b060ed90668818c19ae62f060e4785ba4193a07c062c4188ee41932063801851d4f401edea1dc818617a25ab5275f16978dfd0194b9d823b4271f106d0087421042f05c1f87717a12c130ee54e54a403729401ed97219043fb69601b5d974a06db65d2811f800b5422042d50820100b642604dfd0a604281064e698b206c1280060901823062cc182c6bc064b5ded3e9330197506e2c8b81805906d01bc18a454eb019255e400edc830403fb214148fe02b87d0df1d7dd8d5f16d07882a5d0e0153b2c182b4c197e5ff302e94c201) (cond (Nat.blt j 12) 0x4195d9832594e010965308041a6d1a82dda8036e1cc1fdb87490432e18e01fed874904b305060effb504241423a72d41b0727b61a814a3280c97ed4b049212ac0068063988e88e032a18e0153700db42307f6d08241060cbb3f6ea810fec868043fb24e01c87ed4b0528c0060976e1c8641063ec8bc0641932064f5c00ca764041b52007543704193d4801d90c416f70ca64380418f622a6f2063c8ac8032e11c100a9642041a743032e9da0100dcba405ae8e88182b064bc18b0dcb8419054869d6d0ac10ca6308059ac26a5062fc46e15e10100fca768041857843b032a58e0152afca9549046fdae402a5d4010082cd064b9d6e9063a47f5b94a9403729c810ca753805ab403f72941067b5a819d87d0032a5dc15b90fdcb3807fb6106414611a40e263f003103b69da010040678599819e50018e7068a9da002ea1d41001869063e01873061c5cb5c859d59bc7e419720b5078071073066e82d82d019c1e41ec2ccfbd1dc19e6271008521705999817e3a63c9c88a0398728500851030435af4a112e17c0e80ab6330e7759841a056f02ec007406d061b47d441fb720424129e954066d42b8189bf0196d0af3ea26c17a3a22c9b8388890df97d81a367bb538061b81d819e1660301b9989fec710cc0cb8cd050650a8537420a055ade00848186a07106a066cc2b07c8181be8196b 0x10ec066c990b107567e06afda6dc22206b843f82bc1c0183f36e1a2542ac73a00df93b23ddac1067c01866003a839c18bf5be065b02c03f019c406494192100ca744051950fc032a11c11f40636aa0019f86ab07a067b0289f940066b039839438c0329d8814d400cb766041a21678068c41a03d803b2a14106684700ec864043b2196017bf6a30eda868043b194e01425063e819f0a87db4b041c41e400ba00cb86005ed019e1061e418376a0064fb6e3ddac1063dbf6dc8241066a8557e0ec8538040064882d4507d060acce85b840fec858041de1729d2817ae063c419bb67a001979063fc2d4197b0b40b70b200dc843041e5d66606a9c02ea1dc100cba7104032e5d411e706a99f0e3074665067f8182433316700c8541041d8032611c1363480261d001066fc0321d10100c974404032a1dc12af0a50638832a54e014264244221b60eda6580432a14e0100c9542041862060899a432a196013fc00da8610403219101ed8f76b0723b5da81fed7219040369c8c14304bac9ed85a0418000a0630098420804766106689deddd587773d1489a41c1dc4d11ec9eb86a054b87ed4b050cc186a001f0032a4c814bd5656d6061a0007807a075638782a81bc1ab006ab818276f06ee32e6ec008742304021d04c100cba760418f1639065e8685dcddb69ae1d68100cb875056066c17f401d08081)) (cond (Nat.blt j 15) (cond (Nat.blt j 14) 0x5bc03ed0b0013c13f118069881b7d00dca9505ec0ca018682ee29bb8b2bc26d313901a49c83c4e88d26806a4386fc1381fb1f97ea7e6638578068dce06091ea89b8013d13a00edca7041b6d064a43dd89954ec00ca930043b724e014f2481a3d06de329f612c1feca74907f729d24100d8423043d477a83202e6ca9d76b05b97fb6152410e712e2b2263b96d85b04ddf2a761ec11ed749988f1e6f01ef7be7ba62c56c068ac3b72ce017f777d261004b44c01a33322060a01b61063f43ad7e83b6a4e0106bd03f72e6010c18203a637a0bcdcb8749043802fc38d38c0066e1ee8032a59010fc2356b36bb6b90ec062e1dfc19a50b6a65b42b047d01aaf004984a403b7280106e801a7d00a74240729f50ac1ca7ed4b0418f2004881ab70ff12112406f0f91340e7007532504187444a06dec1a7a73d007521305b903294c2010e65308041aa50af3b8060a25b29d681659842a043b6a5a0177176f0679c19a95f1a97d42b0418ef063a42e4e903fb25a01003e019be0f70fa0650bd6b80be12a0a16aa1c02ea1cc137100ca870043a402a58c810692e10eda638041f82a5ae29b61d6811ff003c83bc193c066e03d1f0b707b6a6068fda901d8186500ca7540432950a016b00b612206b8de7c1808c08981b2006b9457b822fbad875a047ec18aa6b3331fd7420904387b63f5ec12b9003a41936 0x772e086410edca380594a1c6c16666304babf5da814c19bc4b30018e21af1b206fd01abb538330550a01ae7070b01baf065d41bf706c8d0a82e594e0106e901ab806b801ab406de3fb60c64159c00db8750418a713fb74d83b04fb0036e08c1539a9cb86a07fb61c641ed8fc7b054901aa363c7ae063ac19b70ea653805b841ecfe53a6a7721a81fedc879043b72ea01fdcb879072db5d2c12a24a63b40fea9380403fb2901eafdc6a07fb2e1e414a000ecb64042fc017b17e077368ca9d86b043005f05e41d01d41bbe06a943068a0d981923fed8649044b81b7a3bf74a9419784fd0634757750a66f5005dc1c9f064f5806efc1aeb081b3f06cf4c341d8f419068d82d8da88113065ec4ec33f2005d85e41c8d8c1a04b0006ee87b81bb44e20ed06e72e2a2066dd398df819f2005dc1a7a061bdc9dbb5bac036108012a6fed821904cfc5983ec18673ed1231260f9caeb86a043dc9f84cc183a13101494306ef4f00b8430041a7700a065c8b87ed42a04b3a837627a067a92f8016f16c067ecd501b340edcb980419819c1b7f064ec03b691814402a1d04100a87430403aa11010689803b2a1c133914021d09c1065a40361084100d872504ea8db09c019e04b4005893f41a6806184291e00dca870443bc3a4125603d4394484006de41b7700a974305e18013e4f90da065132580372a5c1) (cond (Nat.blt j 16) 0x10dca938043b72a6017ad6f76eda5dcb4a069761d2817f7fedc719069771d28106506606706876d42d008948a01b2b06490281c3321802994c815ad3a546506c801c2606cf01ca10709019ea071b01b7847f701b3606cf81c6906cc110f9473110ddda9ed76a041f3fb5d0241060a549dcf4c8c2880221069b08903d91c0192000ca864051841afc07089a0a1071068b2a575d2c10095424041ba41018f90c842fcaed86a054881d9cb01b4006ff91dc28c1d01a001fe06ff41b01a2706806f941a7c3ee00db866043b618e0157a6ecb865219043b2a4e01ca9db6b041a2c067b91bc1954a59d454f9dc8fb7b041e001f706106cb01c717776e16b7067b372dc86415260edc868043739dc87219046d48f85007cc1b28071b41b223f7068a0036dc8c1a5cb74a045bc3b294e01ca8ed7b040068d47b81af1063a803aa1901573009653205b36aa9ed86a043aa54e0142806b8c03b619010ed6538041be73b4069d90f85dc8cc02594d0106cb81afc071841aee06bd8c0611da9d787b71c86414ee743c10b07fb704241872dc1b06dcb706c17263e6006f959ccfd0e41af006b902cdf3bd6803fae9013818ba520067a41a3e067b47eb8fc7b04700eb864053803ad94e01010d170edcb880418e942b0638418b564196e06cf81a39276e3f1ec10669419e3eafdb6a05b952ec01b8000003f053329 (cond (Nat.blt j 17) 0x13f022006ee41c65071bc1c6d694f15895d8d068fce643a829840ed066813893801a2767c065a2a7b71e81069803bfabf72281009bc1b72065ad7d42fc1c621fd071a9753f53906df95cca068f0b5839c28cde41b41a41a7a069e0196343b3ed4e7062ec1e49761617b41aed00dcb870419641c032dd90100cb86404192a00cb87104fc42bcd942bbb23f5ec132a7b21a810aa0e7009a01b6b06ddc2457997b8f993802e01c3b1f60718d053853256c0c1a3510f06206590dc81983801f01c81a73069c4d98b4f620026706da97b4f952fc2dc1c3a1f507188f53753106dd95ac035d08c1068cc03b7114131f06584dbc18c2f41e41bc1a70069b81ca706db81aaa00b6422041a39068dc032d91413614f1183064ed0dfabf6e2810e0012e42d81a0db43bb2bfada81eb8fd7b0404b6cb8fd7b04f8fabf2da81a9ecb6a042e4006dbc1cb406da419365be064816d01922067fc3069bc2d41a2f068b50e95995a861c81f71f81f943c67c008d88d08e56fc79c1c340a9070b0edc1b68069c81b6e072cc1b3c064d45e11dc95bd5b3067f81a7000b7423041a6d069aea372de81068b10df6a3edec10a05625660edca68072a36dec10eca868050c55dc5cc5c10d59d47c87c3b3f69a81068954800069e08b88c56dcebd1bc7809f01b66072ac1b3806cd0192d0a92c1943b694e01240372e981062 0x1064981d2e066362074a01bef1f04e8067981b6a07b07546a96b875a041b67b95dc4b04192800dca90056c5b27c5a5073b81b693c4a002dd0801241b7a4e006f841b627e47ecfc872190457fd7fb7b34a5b74dc1b041ae3070ac1b68698e5d0681972dc1b0497be001ae6b84dc1b047954a6106810719802e02bd063f81b662ffb7212412d5325cb206c1341872a97c84b06e5f612c17fc7b61e706ed47a1488e8802bb06ef0b8418f906d849b8037105010f700c410304261042013ee2b200db84304700dc87307fb72064196c875a065d3206c10dc9638041866001b634a900c8745041ba925f90006dbcabd5ade00ed985041b3c0ed9638041aec3f6571060f4186100dc84004037211c106eb0186fa97dc4b052881b3406c911e08d439c2994c201842c10b04ab802a42a22a7581baa0668c79819794ff23606ba87066d5dc5ffc4881cf9a7dcb4a04032d04c1fedc41906a1f712c131f9c1c6a06cc559c1ba4062f4aa4386d0b042c10bf009f8a8419732304f9401ba4065f45cd3b51f48d0193b065eee1f1d2c146c06e841afe24c065d830fe201b3a0ea86380418f76a70fa069c0027e0b446cfedc40907fb71d241753c40b061b71d68100806bdee1f712c106dec2e46feb8749043ae18e01009d53b51c4032e1cc14e20ed0ef0ee00196967b101a62009c81b75065b81ba15f80ac0e2))))) (cond (Nat.blt j 27) (cond (Nat.blt j 22) (cond (Nat.blt j 20) (cond (Nat.blt j 19) 0x47062a10f4ef018be06cb4032d32a3f31a8068bc1c7e075bc29ce8c1d690669c19a306ae03b72da011fc2c2ec1c792bf1b800dc82305bd41c6e070a05fed840904c914e61068147147a2334a62340eba6380419602343e34b63e27623e5066c003ed06e857fc233b00c8cc84c98037210415fb5f75ff63d2300f1061fc18751ed2fb73b064fccae9cb606c1367fed81090402ff322070941f08993f819fc06e801d64378074f92802c57a82ac1d0ad4917d95edc4a043b710e0100edc840403b7218106aa721ba56c1068073f95bd4943b71da013e267e00dc7450418f57a300bdcbe81d07f91e17881bfd4f6067d01b780a90a306c073fc1b7a5b85b634a20406eb13cb21d4c241066b41b73a6b753a052d81c3d06de81b11816e818ac2f23b51002f72f406fe81c47ed3cc19f106dd51d56fc2982801a4714a064d41b7d2aa6418c1b4032e10c163062c66606506dc818aa6ea5f612c10b9753804192e5dfb8183406fb47fd4e96e8ee802ee2f02f3064c56cc29d4c20106a1018b0069956e17e01af306bbc1ba41fd660781b6c062e9790186200bb8bc44064bc1ac7d51bd6e41bf44ed067ac1b6f0a007a063074ccd9c1d2da95dc4b056b050680d65308051816d49e97d418a11fa06da41aec4e75e16c183f062dc02ee07d06ca41b2f4f8edcf87b041b7f1265f56418b700ba4bb01bed 0x12332b22fb33700de4dd81e1f066dc80f600dc94404196e0c1bf243e0dcba68055bc2e5aa5abc18e742300dccdd81d4b703cc1968066d01bfc0a9143c09e95c93d01862422107c0e882e17a0285ac1ab9ab0372e8e016e5062a43903b41bf106dc819290a10ba432061bc19af972c41b0403703736403b729413fe27d072dc1c41b630ef0ec27656e4f0121071d41db0067b81c2456a301c6b0f71a9b71d681a6dc85a0699710ac177b073d01c70852c41b041a22063e94b1100da8db41c3f565071981bff06c00dcb440520e90e806cf41c6f0e6270568069981d7106fb13a83ec029d94410e310036e1c4106198f072fc19a42c1c6b875c42b040365070a0da01bfa00c8743043b14fc1c6026b066941fdda41cb8563074d8be82e8a063be58ed06c187dc82a04a0dcb96804032084c1072e81cb8065f7fb708641b97c42b04029d490106d975dc2b0404bb0b2065da5b71d681872c41b05da01838070f419f6002d46d8353352906ed403aa5901068886c803390b34b71ec068a46d019af2290e8070f01a2f074e9e256ac1a21067bc2ab721d0641fdc87490403721c410ae070dc1b3546c2e9063988e7721042415210eb9638051a41cb146c77e060d01a200feba3807aff72681006b01abc0e006eacfdc206dc0192b5376b300cc01baa1ab0bf093f0b8c453600cb419a5068f43ae9da01) (cond (Nat.blt j 21) 0x772a1064106ee0193becfdb8a041be5001cf63a400762110419fa075844065ca5b210a810c9630804006f901be000a8747056b81c7a001ca13bd065068a45b002ea19c1076c41c36101c3a2e606d941a30065b01e3006ef47141bfb36f525071d0197006eddc906071a11a569803bb072f81ab700a8632041881a26169078b019b20629018a6062a93a41c340ecba68041c37068b41969078b41bba00b8745041c700c1bf736b521065b1c801bb307193b2ff62c15a146400ed0ed81df03a0071916f0ec1ce2e97612c1ba7d84b0419ae4e6064c003b03b307885b067fc1cf82be4e36a100ba65305c801a78069c166be0646ea6f006e9c4b81d3706ec4032104c100c741304187a143a98c2010cb6308041a6e63e22c06dedd896f94ac1936064f81a721f50ac1067f41c29475070d41a37477064ec03ac51ae01ba1061d01cfd072bc1aa21f6069c07e1fe9e074c46801a7207295c99be84ec19e406788b069886e41cb9337064d1d4ad06c127fa6cb75a05ee8506a8ae0b506c10ecb86804cf32dfb52c1001c2457a862b41b043aa58e010748ea5b10ac100e89ab81b77061d01c221ec069987b91a9f891b21cad06c1062ac1c3906885ed43b2dda01b72d41b072e3b52c1332001ca0069cc4b03b298e0136a221081b7b279001c3d066cc032610c10a50eb070c81c2a06ef4cec19ac 0x4a9c182c2a60109509c6d82bcbec1c6a614c4facab05fc1d2a06bf41e6e075e07063c48b823e55ca9818ad060dc18672a507806af4f9d7ec1d2807f53d3bb001ce8066b86d480ae2fa074a41afc141abc4350749cf0ec86380418fd4818f507e27afecb7490568a5b2dd681010881ce71b10aa2f60c19aa53626c06188e26e3b35fc01084ffc1ce61b00a92f500cb9850419a853400b8743041c62414a4f8ca909dc03a9d901074841afa1fc079b01af426806fcc032d0841a87cb4b04032dd141064fc888a0ceb01bee5f5c87db4b04998183a001cbb066846a0542800ec985045726576a96cb2b054886bc1d7606f809d7abf6de8100fd4197d07d23f060dd9acaf15cc1ae106b8c3b258e01ecfdb9a0403f2077cd1b4ec03fb28e01061dc18316a73b13ac06ef803ed3f0078f81cf306b981e08e85fc1aec32f79fd86f1616c114062f018a406ad85072a03075a4aa4193606ab372a1d241330073c06f41be22743ac3763ad370001cb0705f41e3c7f4505a8032d09814418a100cb825041ca4070bc196673a062e060798022712e90732803eb3e917a070b819650732351b73fb478181bbe0cde81abd2f50eca96804197a6f4002181c79069fc7d81cea0688c006a80ea81ce90688803e73e5176070a8196106f231078d5fb46cc1cea06b8c1b745c4e01c7714fdc6d51d329f6d2c1)) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x14764785a26f036e069a01eba4ee07ad17d81e7b073e089d0f0bf47c01ee61200799580a8101cb7069f81cad074981a5fd11c818a6073d2e57612c15b54ad06a845d6e4b606c1011cd1d43f41ae122457f4392fa07b8dbb4dad50a5115bc1d2d061dc1de62e0064941dec2ed13c5f3079e01cf5063ec3983064adf946ae596e0ac15f14600f7077e41aaa53e428065f83d81af4062a004714730fb06afc032e8c8157c43600ca971041aff078f87a41ced065c460dee6a5fb52c143c070f472c0659742a058a5d06815a2077a80065d819fa06bb1680032e5dc1011a81d6b5a03fe872d41b05ab9d875a0418765a6b92d41b041a71001b7b078cc3b81db3753841b061d750ac152e009753005407799686e5750ac1003a41cf90618c1db22ac063c41db8078b9ae56fc1e6407384b091140073e01e6306ab1ec05da596d0ac142b141de40ecba38042fd4a01abe065a00078a81cb900dcb97041b280ce570fecb8490419ef7a300bdcb974907f61c8641067b17b019400639c1e240bf070b002e109c16aa5f2d2c17a514025d0801067a002e5080156700cb9250400b91e0071c01c6c0719b2e761ec163c0ecb96804dbfb2fe1ec1770010b50ade2271bc5373f12b223e1a52a5079ec2d49dc7066621072dc3d050650c8848d019ad063df2976d2c106ffc0a97c42b05a801da1237003fb2a601 0x4c9cf0eb6ff401cfa06bcc1fc291212566f07e0ad074fc28f725c8641066d000698419b5066dc1f01a01db40e906e9c1af95ed012d85801b242670e95e247c33d0ac730636081a60066d019b607b067076cc3a01ba606be17b00073f92d52dc4fc1d6f07c95785cbceb418b9078a0c898d41dba07bd772e1524107ae41d3626547a33b2b000a5430043b290e0106aa08b002994d0106bfdc1802e59541065a018221e806e81f62f47e072d41f41a70076b42994820106ba41c95b819b9528410a056a838002e5d44113206cbd18c18e3131012b81cf54ac07bf0e9018b0077fc1a7e23d4723334f9077cc4d81afa2f8074a81cd41442fa0eca308042f5bc40298c08106b901d43d81bc1f81d0b0669804ab0a97428058a04c81d2606f06dd81d2a06bd99064c019e00fb301d32066901afa241d386ec3365a81818be15291df9e8b2e7612c10cb7538041da5066e01ae24ae4ebb72d81b0469405ee56162306af804a5cb7d82b072df612c1077d91f54f804a212a06bb88c50d59a95f048c1b22066b0206af04bc1ac1d26636001da253e06cc7725d4a4163407490047f073ec1b290671e453c071062b41ab95b5a72c41b076e5c86411418b9077b1743100ed845050d01d2a3a20650e6011ec48cb948a81cba069d4029d0841074a1af1af938802a5c9815772e54e5077a1fe45dc1a840629c0) (cond (Nat.blt j 25) 0x11774a8013cddad9c45ec1df607cc41dab781da706cfccf45077b81d6f067ec1863b8edc4a04032e11414bd00dc413041ce50b20b10605ea0611734a4013bdd078d099c1ef2075bdd9c5dc1b3b27e541f915e9081c7406cfdadd289cc43817b419e9061bc1a81ae94e906895f8c1b419c1923068067f41b294f55320691ed001d354ee51d999b01bbc1760b326653907cc15901f2a07cf89f41d76622063f01c2100db92304037249c100dc2150403710441181d2906bc01d784e407462806bd01d47a14d9d0a042c10097430054e5082810cb9438041cbd013941b6f73d66316d0aa06ec473eb06cc4b07423d069e48ab6e5d06410819f8060b0ebd6841cb106bf91f01a019200138538c5ac1b2f156f4973b66106ec49c97b529cda0b33b1aa075ed2bc5981cb0477b97d42b05ca104281078e02a5c820106e0059c1b2b141b9cdd8f41bad07b881d3f075dc20a506bfc4a419f30759d7cc1cba0af069cc89004be16606ca8406d73663c06eb028c8d81d7607b844fc2c01b3e06ef019e8078bcca42078d41e3106be0196e6de36a075b004bb16573563b06eac2bc1b2d071881ee013e06ca4306c0a206ea49b179d284d8852c1e22074f420a40ad01cd01d74164066d970d2a01d60067c19c01cb75b968183c067c81ab6012ed2e5ccd8e41ba91630a006c9c9a97951fcd803241d73325 (cond (Nat.blt j 26) 0x14fc3bd369070d0cd8021d05c11bf3a120295042010cca86a95c84b041d340372a1c64172d12833a12c067f41a7716b07498017b445014c54bc1cbe06b8c1ae12e0158ed3d4ed8aa52078d01c271b937b32537d066d47f44076bdc94a07388da01d26095410806a572d2c1001be6301e2f664014b4af0e17600b8413041cb91b4420078bc1c2237607da81ba818183806fc01bee061929b2e16810748372d042412fe074a41a2006ae82614c201081be11c1e2a63f0019f207699bf019f83a61a51243a777e53701490706fb4ad88170090c86adfd405265241ae3702f22b51c5bc1d69067c81aa00c2074945a09dd4d96cc1db6161163073e40072c8ad01ab5069ed0bc5841d7306fdc1de14b406f841cb463b078980072c4acc5b41bbcdb87419041d24db84109041e2306ac98e10b12c41bf4006a41b6d6313059400691a806db01db83824ec061b98c0b164001a0c075ecd07d85ddd5d41f3b1a7078881f3d076dc1a81b6b2ae07dcc53fc4e700dc84504e8c1cf33c31660e10f03f506dbb72e5524107a888f41a21001db400c84120538c1cf000ecb450440e0fec4109042e104201013dc1daf06d8d69049c032e98810a506191284fb419fc179079ed2a97808fc19c1b660975208041d7d06dfc04f476c672076a01dac17c06d80cf8a8c18640c44e0141ce947d067882d59c57b81b2a 0x1079c41c66071a91acfcccf01fac0085413040315040117e06ac10f8dcd0b4f85ba81c38659841a041c3917800c963204031944811777f50fec6380405672f61ef06843b079a86070fc7805a42c0e06d06a078153ec784ee41bff079a01cb60718c1fbb4643ec3353b17f10c6801af137ea9cb75a04ce8db45e01aaa015942b8c06b0680760d3e5fbc1def07de4bd07b41990e41e68101c3d1be1671bf3b706ff41e66072d01fb94623ea3af2bd4f41bc070dccc45f372a5d2410158c22f2281fb70ac0694603e81eb0644373ad079981fa106efcab166caed3c81cb0070d5917a32f06ed40079941c3e2f1241fb60ab06843f3e73304eb1ea07780210aac1b787f6079ec1a32074dc1d35167321077f00735079901c3d2f0201fb50aa06743e3e632f0623bf0fea968044070c864ef001dbd079881c3b2ee181fb30a806543c3e432d070d479cef819c03b21141077b84e85941a2e074c41d332fd163077e0053d1e53a73293310779c1e60070e4bb0407ec429818d0e8f88cade076801a27074c818691621293b506a84025d090122307acdec8da40075f85b5cd4d884d01a2506acc1a7f173176074b8053a5386c788e90ba41e3d070d8439990ec8cd0ac93f8ce0efcdac972e22108898aadec0cb8d84706ae805395372e868d2b121cb4ec48801c76009653004dbc1e3b076d81ce9332662)))) (cond (Nat.blt j 31) (cond (Nat.blt j 29) (cond (Nat.blt j 28) 0x107af81e7742200dc61405b00c710304031840c106df01f210dc865806e1b1c6c1862c71b041ae1001801856f8ff443fb001841a8195f0605bd06fa41e6f077f8196307b901eab7b14494270dcb768043069f0feedcb042c13f8016e96dc18574244ac74ea93a05ed6a771da81dc7e74b06e171d2c100f65c077f5549706245a7a906f84806cfcfb0192b3b507ce01e67077d8193b24182507a8c1be30a0e11c90c0d3a93b72dc42413bf852b71b0594edc6c1069c83aa14a01a9cb65a050bb72fddac13600114955ae40e2c1e60077bc19347a20ea965805ff4036e1d810798802e1c8c13e9872c10b04f9d0943b7216013b485cb74a0400d6903b6a16010021418fd002077b18e00081825005341cf1005101db600407fd800c1ff7006077f80281b3f009073d40201cf8007073e40181cfa00507cac0194c941003079d401d94c41015c55d01e36079dc1c704b33231fc3be140372614143000dcb8504c94df9d804dcd981e2a077c018a2077b85d01d67069901a3c069881a603f02f41ef32367dfdcb7490400715c1fe43ca06c8021a96294ff6ed07188056f078c5607f8c906bfcbf87dc1c118c1e72381c671e81710b80750720a03548c7a4f841c27079c01cbe3b908d8ceecf9019af6ed52f16d17817c015b81e3356b2fd1f606f46216f541fe2201afe6a20b707407107f31488d4ff 0x5b64e060b897b17b27ab06f917f21cb1c6c1373a6b874a0696e1d2817d0b9fd4029508810a54208041f21700299098131e07ec42ac1b34471962dc1b0400b763262f0b90b40bf18182600eda9205006c00fedc5051062a2a7b1da815f1fec7219041bb8068b9dfc19c062d0b50b10b40af079d58a8c47707200fedc304d07af81e6d066c828018a420032dc8c106efdc7219041f650074203041c81dee0954208043b6a560195a874a04006b941ec3aa4c20106eb80254c081002982802881fc2a429030fa07ad01e63066a1fc01e81d81ec187247d0b142d00cb852041ae30029029c1eb20798419a60643b3091edfb81870074002a828c2b029c2841e675ff0a60633b2064070ec1c2b070b41eb10798019a57f707be01d7206206af41f7064a23843d008721707f21c8241062843b61d2012e7008710305ee5dccbe43b65960195b874a0658b606c107b901af8b9dc76a0405f307e0a307907b078f97d81e9006ef01c2268ea5b641aba07b981ab64e8070c81c240a1e5fb81eef06e801af206ec0ab76e1c4241541bf306bd4036e5841ed9f76b043b654e0118187806bd1da94862dc1b040371c5410ed8658065771d281465077ec00720745ed07a078d48b86d74b06e371da8107bf0f881bb9653c71b0657719281a9dc65a05d80006c5e7074edcf76b04a00dcb80041c2106fc41bf37bd) (cond (Nat.blt j 30) 0x41824060ac02a594816280ca9658059cc1f696ea0087215052f4031d884100c742104031c84c100c6217040315088106300dc76407fb718641c72d81b040371c8c16255a5721d2810ae581f72409bffb61ca4106184186f729063dc1b94813c0c06f06cf41c00294c0810710cba30804282015df43b2e5601060d9fc03b25960106e877258864100494ba418670fec95805dff27b5da81db96219040325888100032e94810ecba5805bf8b88067707afc1f00361d101c5d874a071b61d2815203720edc538041afd067ec1e41ca37dad1d141f3d003fd9c9907ae83d81e3306fd01eb107c813f81e6f3704e6368067e86a81b2c06999e6b307cf83b725601062eddc8307da81f3b068dd3b01df6262071ae96e5d281003cc1df8062d418752bb071a5dfdae01cbb06ec43b72d601c97d82b06d725d281003b43e120ef66b0087213051dc1a60066c0d801ea94f607be000f607ced00eb0f00ed669078a81beb00a965405ee4031d94410edc658041ffd5c1ca46f93b24a1641eec6ed00cb82304ea01c2f06bfc18ff07cc41bc707a80186f00ed656043b54c20106887b67e1ec106996dc74a0460a2f5abc1ba906d85aa81f3abadc75a04007ccc021d514196c874a042a5906010a2e1aa81ba406cf1a947feeb21d681002e82f01ea20be0e163a07bb01832079ec1f3307c901eb40678019b4 0x16700a1d44bc18e0062f0f88adc18b40758019667e3c8fd76a07f21c42415e2dc8f76b041efa073c41b633e0061c4017417b17307ce01ca8008742504e993941beb77407fa17fc0177081c78071d0183f0a701ba81fbf17a16f0b41716ed6af4fa7260a407e941eae071bdc7429998c183e0a30a76c0321c84100c7425041ae90a706e9c1ba507edd407de4193500fed85055d81ee77eb7be07b8cc0ecb65804192b181d2d0eca65804192c0c1d2643476f102a8286507c8e9b71ca813fb001d95846064b8506b89cbc01696e50748ddb029dccc1f20070b41be53f972e07ef8298007cb1b901a6c07dc82d419def83fb2ce01073063fc1e6ebac965a0419fe07eb1d9dcac1d01ab4070d028fa7227230edca5805c8dc9019250a0f0efc1b29a62d81b04016c16307c9dafc1f6d06dec1faf074a418f3079881cffcb9e87b072e7a12c17b900cb654041cb6a6b974a0419210cb5308041fa4069901bec06dc81ad6e829429819340a76fd2ea0a0dcee01afeb62d81b04016513c07f6b813a07c804f81fa406f079e41c3a07dc13941ef72a100d8723053061cc4061c58d418a173b067064a4281e0a106dbc28940a4543f28c2010a0cc2320061f997b769b06c88007c6b513bedcfd8b054bdeb93061a01822501bb454007a6b016007ef84dc4e84d5acc1efb13906906a079d01c3506c)) (cond (Nat.blt j 33) (cond (Nat.blt j 32) 0x16c187f6a5061f4dbc0760074f83fb14e0136f06fb41bab06eb717b5d281c96e74b05f0a964280618b5c6c1074ff17619281007987881fa17367391be0738c1ce100a963404186907690186a529069072f83c418b0729073c818e80648818746b40628c1876061cb2e7ddac10a0c01c3701cd84c9fd74a0599c18e906ed418ff365006e1cd06d0192806b801f3d07cfd78003f61d41063f44062e4d30206e84d8c18e76034401b81b20a4adabc2d818f60ec95380563c01b81b60f7075f0ec419262f3060a939904e7070c99b8f01cb06bc3d86c46f06cc1cb90616148018003721dc107cfc29750a1fc1ce8075a81d3c064883f97bc18bc5f50be57a0eba538041b6f2d7dc87109052075e00372e5415362ba00cb932041bee1d9a01b7a95c864a076e188641074b032e196010718425a407cc01f324be062b41821006cdc981ff6075881d34781b6c062b2d8b5c6c11c01a61a41b10eb7241aa1a895cb74a054b81be707fcc1d3f074c418f7dc86219041c24cb8d76b041b33063dee0b5c6c1fed7109072fb5da8167b95cb64a0418e107aebb2ff5ec10a0941f25131001f631a00e2062a56b95dae571d2c1ba5c74b05fa04060e090a1e8fa01cf93e706ff406f80bf074d95c9de01cc01a46f717d17c0be17b0728490ff0eb953804183406fc81fef072c1de41830a5b872a04037219c1 0x1064b9ab419e812f061fcdbc01ff16422a77a07f94888885df44d01f3e073fc4d818f50ec6f30b0076ac3b868c1fe9075dc4cd6a8ed81db92018fc62947b5f106c94037204c1070e01d660a1b05076e86dc18237ea073915b4406086eb7196810a1d01c7b067bc6a0372e56011a81a2070d01fb51a94ae1ad01de47f55c55bd2b41fb401dd41fe01fc7786ee0b95f3668067a81be07fb471066f1ff419265e40b80608019e07e200dc973041be307ec86804d85f8013d06589e883ae996015f00679c01fd22107ef1dc44ec7e1dd07e819680a7076c01da20a6ec1cfe073f02981cfa0a39418f874b0a1ec4b418a5063b159429419c1fa507d06628292f6275ef66407b06ec83ee54e0107e068075c41bbd0c1aff07df17fc186e7f5da81064f81928071c918007711f600dc963045f85fc18f0c96d74b05fbac953a053281d7200fecb4065761928143a6e8064e007681f407ecc7e07a1dac7bc7c0193f07e073cc18ef65a963a041cf44c187b073c048c18e2701f01cd4ec1ec287173b0a6c428bb074901da6075e01db6061f01d05d81d6c075a17b85d74b0418e900b865005800c95320418e80f54803fb5dc107db4e57713b27ddac1141f4ca0032e58410719001f00a0944a9d8c7a4db01daf076075fc1d7137310bc81bb70626e00758c1c650650a39018c192972e0a81007997881da1) (cond (Nat.blt j 34) 0x428335eb0070a0c8025508810050a0c032550a010040a0b402550c0100326406ce80081f2c0122c9906a4d5f9075b1e8d7bc3b2a5601068dc009f818a802671c87bf1a622463a57563900726147500626807cc80188f01b3600623b06cb401498019fa004260068a400c1a300020a6b0008622a002262074e40088d81f770030a0f4008297101eb88e1ec45e0684e06884353d62cfedc86904023023c2317ac23407fddebc8d45fcc5aa72d20292e0668c1a27771075a41d392419fb066fc29a65f9063f418ed19cad896a761968100db86106e76196810a3a4192472195b864a0428a60ad677076bc29d7dc1ce506fbd8a0023022c7aa237228065f8706889db01d345a5728082b01db82a2063ec1b3818022a22622b7a67a922f196fd7cc5e5691c9ea5b5cac10a49c29a507dac29ed0a3e4197cfed741905f067fdda41d310679c28a00a806d072a429c32e14e0106ed81b345f2a9ed85a059c5be8016b07fb08c48a0899e908a819780b7076c81db00778113bd5b10f513b008720304283b1a907d901d250f20f313c063ec75ed077bf72e08241070f82872102830065b01fe1872d71b04da83f06a428c4c4286d08fac19691243b1062884944981bed00d8c3b0022c22322177f07f9c1deb061ed7a41feb075e44d81f600748418fe47d0678419e50e70a1a41be35eb0678c2e003299501 (cond (Nat.blt j 35) 0x12c1dbd0062e00a06690052e02bf58010afd9ac0102ac8e00108841fa50040a90a22350030762360022b532f0032e307990006a081e65001e0af01fcad81d4b842901d81841cc7ecac4ac0ae0ae87a9c875a04193e6ff66063e2a067f077b41cf3073dc1ab96b12a4133dcb621905e701cf85c3aa14e010a0ebabf2e281cbfd76a0407c1bcac8ac41c0ac1c1f52ae2bb2aa2b46d21b262210283700fdb75050076b41ced075ec7638dc85219047218f0c0a2a8b07e8ce63d425351a49075e1da8a01c2b11f22a82ad2ae3c6bd02c28f9098c8e504001aca9c7c4adcab41b0ab0aa8a98ac1738f2828a807e857f81daa073ab2975d2c1fdb72190402dc854163200b7103043b2dd2011076363fe1918bfb2c4241075c1d8a18b2c6c10132af0692a83c28a007de4699efc19f276a7e177b77f07fa41c720120622a306a2ae06038a989f41a0a9d7d4695f8c1dbb06a9c3e9d944075af2a35dac10eca85805ef1d9def9df01c6f00195895e91eedef4027f27e7fd0601e427a2a02aa06d701b1f781a0a8d62a206477b0770ff62c167c85d74b04036dc4c1072ec1db567906a858f03efae3ddac111b81999b9988430a3a327ae168173d7b87b6009d49d02c01cba067a1dbc058500ca934041c6ea9cb85a0498c00c29730090a5d80258009642604025c00c965404025e0ea94380402428341e5008 0x10020cb3880660030ab17f0043060650061cb929b2dd2810050752e2a9cb74a04014b8818607be005))))))

theorem ok : empty (outer blk 36 700 37 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_case3Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 36 700 37 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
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
        exists_eq_left, v291]
      cases h 1 2 3 <;> cases h 11 13 14 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 1 2 3 <;> cases h 11 13 14 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292, v3021]
      cases h 1 2 4 <;> cases h 11 12 13 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292]
      cases h 1 2 4 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18]
      cases h 0 1 2 <;> decide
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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,false)],[(2475,false)],[(291,true)],[(3038,true)],[(292,false),(3021,false)],[(292,false)],[(18,false)]]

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
  (cond (Nat.blt j 19) (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x401300a5321804012e095321804012c075321804012a06532180400af09874080400ad09872080400a600fedb40400a400edcb50400a200edcb00400a000edba604007e00edba404007c00edba204007a00edb9604007800edb940407003aea44101a00dba9504060036ea4c101600dba9104050032ea441001b003b6e181001a803b6e10100e00ba9850403002ea60c100a00ba97504006700c987004006000edb640401002ea594100000017c100ba9630404c02e6180101100a98600404402a5d90100f00a9760040380321d88100c00c87600402802e1d88100800b87600401802a1d801004300261d90100000003c1240261d8810000001fc100edb44040100261d18100000007c100987440402802995041008009654304018025950410040086541040000004f0401d95041001a40390c9410019c0350c941001940350c8410018c0310c9410018402d0c94101f00a4325040740250c94101b0084325040640210c8410170074325040540190c941013005432504006700d421304006500c4213040063008421304006100842110407c01d084c101d00742110402401cc84810070053212040157004321204008b0000001bc14c010c840100d00842030402c02108041009007420104024010c41c100800821050401801c8404100414010841410000002bc1000009f04010840c1 0x10079c3fb6da01007943b6e9a010078c3b6e5a01007843b6e1a01006fc3b6dda01006e43b65da01006dc3b25da01006d43725da01006cc32e5da01006c43ea5da01006bc3aa5da01006b436a5da01006ac32a5da01006a83b61da01006a03f21da01006983b21da01006903721da010068836e1da010068032e1da01005f83aa1da01005f032a1da01005e86883a61da01005e06803661da01005d85f83261da01003130002131005c85e82a61da01005cc3fb6d601005c43b6e9601005bc3b6e5601005b43b6e1601005ac3b6dd601005a43b6d9601005905b0261d9601005943fb6d2010058c3b6e9201005843b6e1201004fc3b6dd20100216c004e4584261d9201004e83fb6ce01004e03b6e4e01004d83b6e0e01004d03b6d8e01004bc4dc261d8e01004c03b6d4e01004cc261d4e010049826194e01004a83b6d0e01004a03b6e8a010048c4ac261d8a01004a4261d4a01003f026194a01004803b6d0a010048c261d0a01003d826190a01003dc3fc261d8601003f4261d4601003ec261d0601003b82618c601003dc261c8601003a826188601005b03b0c8601005a83ecc8601005a03acc8601005983e8c8601005902e8c8601005882a4c860100580260c8601004f82dcc8601004f029cc8601004e825cc8601004e02d8c8601004d8298c8601004d0258c8601004c82d4c8601) (cond (Nat.blt j 3) 0x4dbffb50c24100db7b710c24100daf72d0c24100da7fa10c24100d9fb610c24100ddf72d0424100dd7b650424100dcf7250424100dc76e50424100dbfb610424100db7f9d0424100daff5d0424100da771d0424100d9f6dd0424100d972dd0424100d8cb945bdd950424100d8bfb48424100d83b708424100cfb7248424100cf36e48424100cebfa08424100ce3b608424100cdb7208424100cd36e08424100ccb6dc8424100cc361c8424100cbb21c8424100cb2e1c8424100ca85db5d88424100ca36548424100c9b6148424100c932148424100c8bdd48424100c835d48424100bfb1d48424100bf2dd48424100bea1d48424100be048dd948424100bd8bdff908424100bd0bd7f508424100bc8bcfb508424100bc0bc7f108424100bb8bbf7108424100bb0bb7ed08424100ba8bafad08424100ba0ba76d08424100b98b9f2d08424100b90b96e908424100b88b8f2508424100b80b87e108424100af8affa108424100af0af76108424100ae8aef2108424100ae0ae6e108424100ad8adea108424100ad0ad7dd08424100ac8acf9d08424100ac0ac75d08424100ab8abf1d08424100ab0ab6dd08424100aa8aae1d0842410022260030fd00223d00a94a982edd908424100223c00a88a8c88d95084241007c43fb6ea01007bc3fb6e601007b43fb6e201007ac3fb6de01007a43b6e9e01 0x122cfed864904022aedc8649040228feb8649040226fdb8649040224dcb86490402222a3dba86490402202a1cba86490403bbdba95490403b9cba95490401f9fed85490401f7fec85490401f5edc85490401f3dcb85490401f12753afba985490402abfdc75490402a9edc75490402a7fdb75490402a5dcb75490402a3dba75490402a1cba754904027fed9754904027ddc9754904027bdb97549040279cb97549040277379ba97549040275fe87549040273fd87549040271ed8754904026ffc8754904026ddc8754904026bdb87549040269cb8754904026722dba875490403b1fdb65490403affcb65490403addcb65490403abdba65490403a9cba65490403a7dc965490403a5db965490403a3339ba965490403a1ed8654904037ffc8654904037ddc8654904037bdb86549040379cb865490403771f1ba865490403751fffd765490403731fded765490403711fbdc7654904036f1f9db7654904036d1f7cb7654904036b1f5ba765490401bffed98390401bffec98390401e12fbdba98390401bf2f9cba98390402f7cba96390401bb2f5ba983290402f3ba953290401e5d7653290401e3b7653290401e1b7653190401b0dcb98090401afeca98090401ad2e7eba98090401ab2e5dba98090401a92e3cba98090402e1dba94090401a52bfba984090402bdba9740904017fba87409040)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x1a85b42b0403ef765b42b040422763b42b0404f7a9b852a0404f5a9b652a0404f3a9b942a0404f1a9b842a0404efa9b742a0403324eda9b642a04033383b542a04057d43a942a040526659872a040524639872a040522539872a040133639852a040573439842a040571743842b0403af653742b0405a342d841a0403e0763b41b0403a9653721b0403bc637521a0405693a5657321a040565943c80b040576577421c80b040574575421c70b040572821c40b040570721c40b04056e521c40b04056c56d421b70b04056a521b40b040567641980b040566721980b040564621980b040562563421980b040560721940b0404b4659870a0404b2549870a0404b0639870a0404ae539870a0404ac619870a0404aa534219870a040532219840a040530219740a04052e621870b04052c521870b04052a52b421870b040528721840b040526621840b040524521840b04032d651740b040360631740b0404fe36a621740b0404fc521740b040325653720b040338637520a04036e617520a0402ff657320a04036a617320a0402e9fedc9890402eafecb9890402e9feda9890402e7edca9890402e53fffeba9890402e33fddcba9890402bbfed98490402bbfec98490402bcdcb98490402bbdca98490402b93f3dba98490402b73f1cba98490403efdba97490402b1dba87490402afcba8749040 0x4067bc65d74b040679b65d74b040677865d74b04067565dcb4a04067365dc84a04046a86dc74a04066f65dc74a0404e9a98cb4b040464a86cb4b040461a85cb4b0404fb875cb4b040665865cb4b0406634ed765cb4b0405f7ba9c84b0404f3975c84b04063db65c84b04063ba65c84b040639965c84b0406374e1765c84b0405ebba9c74b0404adba8c74b04042ab86c74b040427b85c74b04062d865c74b04062b65cb84a04062965c874a0405bda97b84b0405bba95b84b040623a65b84b040621965b84b0405ff4a9765b84b0405b3a96b74b0403f4475a86b74b0405afa95b74b0403ef471a85b74b0405f5a65b74b0405f3865b74b0405f147b765a84b0405ef65a874a0405e25ed659874a040467a98ed3b04057fba9d43b040463a98d43b04046f765d43b040579ba9c83b0403bba5c643a040575a95b83b040439573a98b43b040571a97b43b04056fa96b43b04056da95b43b04043f765b43b040569a9b853a040567a9b843a0403a9a5b643a0403a795a643a0405a0659873a04053fba9d42b040431765d42b0405efb43d42b0405ed843d42b0405eb43d842a0405e943d742a040378bad642a040425765c42b040438763c42b04046276c842a04052ba95b72b0403ef529a98b42b040527a97b42b0403e9a87b42b040523a96b42b0403e5a86b42b0404ffa95b42b0403e1) (cond (Nat.blt j 7) 0x5da6ea7722c1018b72a76e2c1018aea772e28101df723b6de8101d86ea761ec101cfeea721ec101dd3b7e1da8101ceeea79dac101dcf2bb6da8101dc6a7b6da8101db32ba1da8101dab67a1da8101cc6ea761ac101cbeea75dac101d8eeb65da8101d8b2f61da8101d832b61da8101cfaeb61da8101cf32761da8101ceae761da8101ce2a761da8101cdae361da8101bf6ea721ac101beeea71dac101cc2eb21da8101cbae721da8101cb2a721da8101ca9bcea6e1da8101bc6ea75d6c101bbeea7216c101bb6ea71d6c101baea6e1d68101ba6a6e1968101cc6997f92c1014a361bdd2c10149b21bdd2c10148f617dd2c101687263b52c10168ea63b52c1013fb61bb52c1013f2e1bb52c1016d69d7b52c101bfe997b52c101bf569dd97b52c101ac6ea7a12c1013cb61b9d2c101bdd97b7128101b972bb6d28101b8f23b6d28101b8559663b6d28101afe97b6d28101af5bb597b6d2810159ea63712c101386e17712c1015eedd7712c1015e65d7712c1015de1d7712c101b86d97712c101afe997712c101af6597712c101aee197712c1014d6a636d2c1012c321b6d2c1012bae1b6d2c1012b2a1b6d2c1015961d76d2c101abe1976d2c10198eea7612c101aaed97612c101aa6997612c101a9e597612c1018eeea75d2c1011f321b5d2c1011eae1b5d2c1011df2175d2c1011d6e175d2c1 (cond (Nat.blt j 8) 0x440b96538050987ed872090404e276b2b2965d42b07b61d02410a6521804ffc0376653872b0599eeb6196811a0019f54a5a610c5b719dd5a4ed59e43f250a015a25830b00ac0fcb9280419d6e4066f199d1542e58491e5220fc7c562200ed8450725bb52c11ec0fc9658040670450a924e60f8703fb65a010fed958043f2e9601499bc18712a5ba6d43b06e9750ec17787a47aab93d42b0658f50ac1953d42b043f2e4e010fc9638043f254e01cb9d76b052fb25750ac10b965280525ea018f19843fb72e013fa0fcba68043bd2d59953c43f2dda010fecba8043fb7260163e00ecb95043fb24a010fec968043f2e560157a4b2281b803b61d414e50bf0a964280402a595810a965280725b5d2c15bb00ed745042a5486015bfb95d42b0400fa9218043ea506012a51a95bb5fdcb7ed4b04bd007e1bafed9a0407bfbafec9a0407bdbafdc9a0407bbbaedc9a0407f3caedb9a04067ccb9fe8b04067b7b5ba9fe8b040675ec9fd8b040676eb9fd8b040674cb9fd8b040673ea9fd8b0406717abba9fd8b040669ed9fc8b04066ceb9fc8b040667ec9fb8b040665c9fed8a040667a9fed8a040665a9fec8a040662cb9ed8b040661ca9ed8b04063f779ba9ed8b04063da9edc8a0407afcaedb8a0407ad633d9edb8a0407ab633c9edb8a0407a9635a9edb8a040633a9ecb8a040631ca9dc8b04062f 0x44a6d875a045f9ab82a5d4a01015a82adfcd2a80725064a4cf4187016313b0feba380403ea4d01ba3d42b04182b01c8dc857cd0ff2ffb66810cb9428058b42c56ec182e7ab6b7723061ab2ffb528183cb42a043fb20e01656572543fb61201131cbfed8a05af9cd83b9da13889d9ba83a5fb43fb5da014e3c87ed4b06e1fb52c1db87409059b1da1cf03fae0e010feb868072bfae2814637f4c8fed4a076e0c8241577db86209043f2996010e2a6c842a05ecc3e988201a9cb42a056ca9bfb52810fca95804254c820133d01b8dba018336ea143fae9a011771e307516d26100d8747042c45b96d74b0406bf1e81221600720af23eb96d84b0432e59601002891ec295b856ccffc03f2e901074181a97643f294a01ba5d42b0696e50a8166bcb9ed4b0407316b66bb47507d16516b5315ad3f94eeb650a8106e0fcba38051f5aec900ed9450403b65d41665565062ec4fcbbc1b01b4289f91fc1fd81b81c41d06118bad965a04ecb65bdd2c16a1011e0ba1716eb658e8167718072800ed9850452e5500361d1410fd9638059cd8e610a8100e0fd965804ea365b9d2c167901aa81ad1901b04e94803f2e8a0132d755ecf9c18b771b4c03f2e5010bc0725360651d8d803b59141c9fed4a0540fed6580697250e813a21fe7e30639055ec653d82b04006c53012a06e0629987e16c2a54c201)))) (cond (Nat.blt j 14) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x1063b5d4e10ac1739842a042a5d4e01b6d973a056e80062e818d8ea5ca8163a721a052ec07f677b7a0578065a14e832e9da010668ee9f50ec1062c43b99c12f019ac7a07fc873d42b0403b61cc116662a224167065dd2d15e0181e1a417c00fd8750403fa1d412018e1061d4eb819ee6ae6ac383f32e75d2c10ef429ae50e810e33ae9b5d2c1062c032e94e0153a641a0519c32d4c6013807e976e7730e313d6211fb13e065b95bd4b54ddfc5da54f43901b83e361ff92c17361624f46fc7b61f90ac1d96e42b0765790ac1062e019e9ed8710904900a96500436594e01cbd965a0432e996014660cb5218043f802d4c90106286d7658e810ba01d994a9dc0ef196610a81062a83ac2d9486011d6e96dadb654e810cba6380432d8c60163a871a04073a73f1295ed1e712a064e94ed48dd841f8dcced42c1a06291c8c4bd4e610a8112f3007b37381280ad062d0720972b4bf060c0388073773e062f5cf018a700eda95043b83b5c0feda6805a6e8064f8dc818670f10feb93805518187e375965d43b047801dc48c7b2e5b50ac1b96e74b042a5886017234b7060a02e8041cd9db95b9cd03b432e54e011241002a5d5011f81a8753d42b055d5fd0072e73276a56a7304f40a95428043fee57612c1b95d74b05ad5bc5bf40194c9417fb7ff5ac1b20a965380569c32e58e0107d0618c02994d01 0x10b1b6c973a06db724e8106301aacbec39d19d85b5697dc1a63659843a0419770f52aa62a067e9ca6c852a042ad6b42b4885c529840a0429d486015b95b76630ba6108042e98c2010fba768069b208681a6c953a048b0889dc3257a0ac10019750602766e4064dfb720ca41465064d17dc19e90695eb0fdc768058c83f7296010fdca38043f729a0158037211c17e64a07327224fb7210241dc8e74b04ca6102817ed063cbb721d241008741304021d00c12742ba0a97418055f42e9886011a9b1d4a81a65c43b069b21d681759842a04193b07207000e0ba6508042e994e011ed57f4efedc9749041b41931a5c973a04016eb210e81063e8023c00dc84304ecc4067f68f210a81bad843a0418f600193700dcba205aed49c8ddead4fd22a70fba6580402e995010ba652804781dbb727a12c10ba52180697250a8101f81ef4c7e22305b2066903fb1da0100edc770403b7214100d5422040359088176b00ed545044d83fb50e011691aa00edc55044d90e90f00371940152f7af3b1edc87090407b76a94f51780f707c0c036508817640ff01ed56b4197d56f5da9d3cdefc19b942dba7d42b0570639d522a2642600cba628041c81a802a588014ee0cb621806db650a816ba3870cb65180432d94a0165a941a05969c868165a972a05a853ac07aa22056e7b4320b65d43b06db61d68176c) (cond (Nat.blt j 12) 0x10bfb5d843a042e418019ad06794b58c34ca8aa8e6e812f3d3402ac19a34bc7ba17e448bc2e9506010018a406ad818a67785e406ad03c019f30be2f4762066d428139002a50c010629c1981a2863b0dca43805aa0db05d99d0cf8192200dcb5204193a00dcb3204391740f00ca84106cf210a810b2b5c843a042c019a4066f03fb28e0100fba34054ea10a812fe27e0dca53805aec48a97210a811438fb721ca4107c065d12b5eac5bf2979d2c11ff0ba5408056ec0334bac875a042c02c9ff400be061d819e15419f762a2437299601061ccb842d5e8c2c81b02adcbc19a206d4b1066818dc18f10730743c1d418617fd065981d81dc1e0baccc41e57d42b02802b82841e89ad7fc0299484156eca6e42b05b0ec00a5324042d4c82010feca5806d7724e8107d07c00186c2ba0b60ae77c00ed843041a7b061b419b83019ee6210aa0640a3727065e81952a4197866f333061d4e73d5a962f0ff47f659841a041b41b8b881c057f4081a81b0a010bd0a6db210e81398ea50a81065f80dc8fe4b0403fa114133442826600fba66043ed94601002ac18612af665066b81e4ca43d51d41918e41a290618c0372e4810678d7d83729da016fb065b9947d065b0186900dcb62058881a60dc8e42b04b00ca9670437298e010feca680488802a58c01ca7e43b0724f90ac11aa065a82d8c8201 (cond (Nat.blt j 13) 0x106c84d94eac1b3f062b519ed7250e810a97438042e994601fec820907b27e12c127a5ee063fb65fa12c1973c82b06d765ce810020639103c1a310fc3326b437e0c6e83c93e0e8840018e33313ce6e7068c03eceadaccdf403b720c125ae81aaa6a6063b05d9ce93dbfb21d2413390c1a261529c3ac18a70e107d13b1a40e6061ac4f598c3b03a02c58f4ac42cd795bd42a58c6010b52332b6067dc5c85f80062fccb4b29b8c1a2c0f73a717377b067b82e5ec57f41aed6a3302b91fc03210d410092018bf068a81f81a6067300dca64042840372580126d062ec3ccca5ddc19ea0b54f90a10a36bf3a3063941f803fb718167e067fc4062802e81d88b45f41864067c6db214e811770085327045a98d0aa00062dc300fedc4041a230ee063801e5ea17d11d91e81c04067b40062d5e9d7cc1ae3062dc18bf0ff068881e01d83b41a3866b28187b475479111ed96a50e8107a00b6534041b419ea0018ad062f03f019ff0751c1878476062c83a8c818a03ecdc002e995810ba642804187206bb818b2071068cd999db019bf0aa4ee066f5e897b8192e783a43ac2fb29ba12c1a6c874a04ac0a98183606106291fd03ad6ab24fa0ac10eb067a81843a4006499fa03d818ae067e41b41a2f662062b0390be99f0d9818b606f0ee77e5ea062c0036ea041064a4196206aec600da843042facf610a81 0x106af1bbcdfc2c4aadca5bdc1a78067f07f9300dc87307fb721e4100dc86307fb61c2414c1a2a56b0648c03dd514100f764507b63dd2c1ed9f75b07b67ddac10a9b5d842a043654c2010d96528047902d194e1c2c1062d83b694e011e5a5d842a047885a43b72ea01bac865a040065fcc36d27972900db85304cd9db802e1d401066b419f406a801aa86e3375064cc7067b1ea6a7721a811fc53a1e2fed874907f21d024100db87105a9e9ae1d6812a8017f594e10ac1063b0372196013f300197c0648018fe36c06a069065069ac581bb81f02fc4d8ee01aa16b46cf2eb0629851670a6121dc8ec7b07723f9ec16720698c19f706cb3fb1d0241060b53a43f01f41a382a20a01380a10a20018f5063e81981941a671323686ea3b42ca6205c18fc0bb069f5ac180a87b6068a43d14e01a2764c065e01e0185af9fb0dc8ee01ac4cc1b4bc018f05f6068ded721ce81008732707fa1cca4137b1b10096327058c83f442291710f60b2499b818a0d97e42b042a5c86010018ee065c5f781a60071063cdf958c41b214018f50b4069d9aa510a112b3b1064066063a57bc1a3020dac2a5d0a0112b2e83606e23ac0c2a5946015f7401b61062cc92c4b4d064a4c001b3c34e7018f033e6cf00fec85041a3c127065b41b44c5f858b41afd6b35230be653942b0418e4380210c14106bf5fcdfc41a2a))) (cond (Nat.blt j 16) (cond (Nat.blt j 15) 0x43b6196012a3865c71b042c407bd0b806f941f508c1a3506bd01e01bfd0985218041af506bdc1af9067801b27301ac19e800c87430402e1d041fedc74905a067d61f72d281065a81bba66a5f45fc0605fa0eda858041abe06784cd43b6a5601141994701aa700c8323061d770ec1fedc3290400ad000003f04fec462f3aa771da81678203b659601001938064d8aa87dc4b076dff12c13ec067d03faa5601eafdb8a0400a4cb8740905c889b03aa5960196dc72a04f9ae1f712c1064bd1b87c42b05ab01a7b001f81aba06b8018cfa419fb43f4c90ca873dc2b041bb6062e8007c67f0a9305a0e4af3cd001ec180f9819a4067e01aff07400db84304036e114100db87307b63f12c1064b0c064901b7e00c8735061cf10ac106de96da996d0ec106a999de1d710ec1069fe5f710e810a65108041a67fedc4090545cc8281832c40b040067801b41b7a06b8cae818227263ae37806badda81a797b0063141906067c07068c4448ee018819ea06abc1aa91393485c1936068f41981a108296e1ce81079fc87329059b80066f41a8d06ddceacaddffc1a76fed832904036e0cc100b8430041a2b06aec1abf06af41ae53a42ce0606b0068dc193044036e1041177a9d842a054ee10a810e300a9212041a7f0edcb580696e10e816f8066f832e88601bad842a040066c419b5067bc19f0781ab4 0x1a7b853a04372e5a017c1b64061b4c5d48281973c42b042e5cc601001a3906e8019b354ecc19bf56f5670eda638069add4e81001b2306bdc4a4f3b006d8c01d48441066ac197b96dc75a05be83b658e01004a41f91e019fc72206bac18ae068d818700a70aa06bcc1ae9066e02e9ea9d4f10ac10aaa9dc75a041b236f83f4734525771ca810018a04e674186c0a306bbde980124079473602e03a50067ddbf41ae6062a41a3106f07108bdd3941e8295a9c19b3001aeb1235c2dc3a0f067d9bf11b81a2c601e11c9d066ea996d0ac10a65318041a7ea53b42b0402994d81007652105aa5eacaddbad4c40321c941066b02ba1d710ac1965c42b05c9a1cb102c106ae837258e01639821a054c5c82c10a63108040067b43d41be606b95898ad419e4066f81b03b654e01347065e443bc00a9654065b71d2813bf4446fb001aa30f10664605be00c7645041983a0f5e16f94bb95dc42a04ef0006af819bd5ff06ae8ee16fc39800679c3b42c90e01a6a06cf437210a010610a006fe41c3106ca81b280095434042ad8e9406ef01abb5fc00984340419bb066e419b30965218041801af55eeedcf74b05843700cb847056d96d0197e069a296e18e8106ad01b6e371d281008632704036d90410adfedc70907fb71c641ed6f74b040321c0c16e872e65dc42a061b710a8196dc42a043b594601) (cond (Nat.blt j 17) 0x5da019660638019205660096536041bbc6120ee0bc1c0372d1811340bc00edc45055068dc1a6b068b41be673d77b0ed06ac41b640ef17d3e19750ac117a06ab85b87d42b04506df19771ca817ac005f83cca06dd81b6e072fc1a6f069b41a6b0699c1b2d067a4406aad5a44942e85f17845a02f403b619017a60ed6538042fc017b0f06685f8863b72b04372e160106ff50853b72b058943b614e010b685dc42a05dfc0069a03d9db81bf906a881b3706ada196d0ac10e2068ac01730e8067e1fd019f406cfdcc81af60dcb758045b455b55af0708045fb068a430f016b0dcb8680481c0170067d5cbd6b41bfe0ed6528041b3b06d9c1b3f066981a3e67a5fe069f02b96902c5cb1f80016e0ff0a7441a3706cf8006bf85b401d509c106cd9206cf018b362306fc01a790688c1aad863b42b056983b618e010fb35de5fa61b714a8106d9c0068f45a01f04b41f403215041fedc549052c41a6b069bc1ae30bb0fa069dc1bf24b500cb877041fc18f6067f01a74066071068e02c1cf82c81b27063a81a7206206133875900c87550721d4ca41508066f00214c94111973506de29ae1ce813059c4dd5d8183e0f206a89dc21f714a81004fd6803c21d3102c176d7bd96dc52a04c980061844f02c429825d4860173c574179067a83b214f10ac1b85c42b0614b102c196b853a069ae14e81 (cond (Nat.blt j 18) 0x432e10a0106cb43aa54e0100b8641046141be006795fddff41b2d06bac1a69cb6d74b0594edcac1a9cb65a0400a76b306ac40063f81b34064d02fc1841b2600dcb85041b6316206f904c1ac5c8c197306abcc7af875b42b043aa14e0106ed8e753b42b07f72dd2412401a706a066c802614c010ff068069dc1a673e406ef9906ea81aff5376fd06b8c1be200c8745044065d81aa006400dc845040372d14149aa0006afc1bbe7b7069cc1bba2c184a0fea96804306edc186e069b8188e86cb75a04f001936064c1a881b380edc83807abf72281fdcb54907f72d024183cb52a05fe4006ceae0f10ac15c1a6906ec0193f0096534041bfb0c186406eb60edd4a810649d9e418ef101a7919df48001b3606ac81bb15b72dd024100dc985043b721a0100dca90059da18f10ac1a9cb76a0419e006ed5ee0006d841a3f06e9902c0372e1c1063f81ba3060e81a3638035d954106ea1ba41aa506a84ead0d98fd8e55e51c9c8c32e14e01dcb8709041be0cb8d74b05ff8182693b852a05ddd29032e4860106da6a7f61a81b9d852a05690006d8868c206e81b841a7f3a30e1569001aa70edcb88046841a330aa4760729818a90ea9528053a818f2dc87409041b76060b400bf1419020018af0085323041bb50098534040069f018ac1a70bb16c0bc0610624f206fdc3f03b6a4a010f606b8c3b6a5a01 0x10eba5380400a10e90720805d6dc26ef067d41b3f070d0186b001b6c271064a08943a01a300a017e2002e19501070c832e1960163a7ba061a10f94f01c7906cf01b3895d842a042e88e11303e01c2443966100dcb97056932575d2c152d0ec9538055b00065bc9a8f066bc8b819211b40e1068a41e49a019eb48196d7b5071d0a070e9026362b63343d53796b875a041b741444340fcb968054db2e3f52c106bc00063f4192357d3ff153a4988006ef58b94c802e610c195b842a04ff10b93995e88fc3b2e9a01001bf326106cd01b2e06ca9dc8035d91416e70ac4334be4faa9ed86a064ee10a8122822506fd018a7b9d842a042ac00658419a11a60b3067ec1ac2c9e6252989c19bd1029f72e1d241062901c2b0ea9218041b277fd0a6001b666828c3b2e1a011e06b9b85d42b041aec06c901ae206b801c2743d443fb21a0185cb42a07b2ff52c100193806ca42a819f2062545f41ce800b864304192507c29cf41b230708819b5c87db4b041ae67e80be29c169570066b03b2a5a010640ea9638055f06ae58ed0ac10edca680403f6d1410718a9b214e8106ad321750ac100192e241beb067c01822060a01b3806be81af606bc81a747306a86a46aa3832a14e010ec853806a721968106ead5943fb2a601db6f74b07b3f6e28100192706ddc1af80985318041e019e04018ca06906453e065))))) (cond (Nat.blt j 28) (cond (Nat.blt j 23) (cond (Nat.blt j 21) (cond (Nat.blt j 20) 0x4ce003725541b6c875a051891901a2006ff8ed3fb255241c95ed4b0518403fb2d0106dcc1e2b073e13ff14f50ac15a2ba7c53b058856cc2e9c8601067881a8193ea7d852a040077c019a63af074959f98e01da00edc768041a3d075f43b725a015ba96c875a04032a58010eba768053d43ae98e01434ba7c43b050d69b1d4e81073ac19f4067890cc3ae5ce01ebfdc9a040070b4ae01bb007795c1ed411060941ce207b1cf065949f4906fb59d5ddc8076c1ec4c06eac63a477d073e87811e14a037254e01073b657210a81a6b843a05688372e9a016292e04ab7c1935001bab2b32819601e82782cc077801820072f41d8372e4e0166f0b9642804506e901d3167006f9bfb7202414a31818a996c842a041ceb47826f064b8372e96016588cae807be96c874a0437259601001c212aa1bf00dcb8404032e10c1076d5fd41cb206b070f81d26064e4032ea04100ca84304182d2790edcb68043b72ce0126363d3b2bac842a04ec9d90ce4c84c883b728e01071a01cb6072981cbc63a842a0403ae8d013221725bb2710c1c707b10087426041b6847256952326906c909c4ee4006fcc9f8197b060958dc032610c106dc02b49d818766386284703a84366f2437fed84090418f537ea6d852a0418fa0ca6218040639752a058e5d0a81063e25d3202c1009d4186e27306d881b3e6f023f2695b0 0x10eda8680476a6678071903aa50a012b906abc18236fb6f306bdc1c2906a8c031d9541075c41d290748c1bb8062f81a2200b8743056ec1be707294ac2a3b712811e395a843a041d74001c2d1ab62e067e119859803721d4106f8c1ae1078e5bb57f149c988b58e075c0f301d6a356904074b01d2406d9c1bfdb96c74b07723dd2c1441e801a65c19b00794fa0eb963804d001ca40709c19f200c9847041be9078e4b883b650e01070f85bc03725dc100dc947050f0bbc1ab806ee9b901e305f34fe23900a965204c075981d64ba5c43b04a6640feba58043ae99601ba6c43b041d3c576b5c963a057c01bf2073d45e819a44eeb96c42b0725b50ac10eb9658041bab62500fd8450403202f92ea073c01be90019e24bf0ab1002fe067078ac1df4060bcc1742f107a3819e1067e4fa92dc1d604be0a953180402a54c810fe63912d2e0069845c7f721d24106ea8bd01ce5072ed4c5d02c1635065ec29d79d5f6e9710ac1b95c42b041a6d0eb9538054b9b6247d8e948681c87fd4b042d8c420106df485af00bcc1a6e076b81824077a5c078801d3f070e9093fb7212411232e506e0edcb98041ba0066d1999ab01df63bd070b8ff01d33066883b69da0138307491580cb802a58c811e14d8a819ec2e80744e53f1466065b91a0fccfdc1d418f0065a002ee066c41d304ae067a5aa598edb254e81) (cond (Nat.blt j 22) 0x418a1a5b743a041a320f66d962800db745041cb9b7dc94a0419aa066a2dd3202c1b4dc42a04b901ea6a5b943a0419ff2e6a6dc43a04036e5041567066841db470b8ced89d696e5ce8117012726ab97c84b040736ba7c84b041d1969d0e81001c703785c1c3d0dcb848058738070d01c36070e01c3a07b901de300ecba2041de806d8dac5de5badcc41df2066c4f3e40689c1ea1079aae97212c11c18a6060e81c683a10c1a223c3c4cd0183608e94efc1daf3a95ce9c1978411072993011fcefdfa41da826642b00dcc1b60066b81e7e077941def068901c32776070c01c36072a19b037258a01060c438c8066ad5a419790fd476067cc94ac1a97710a813bb362076cd4ea50a81001c67073d8dbc1de1077ac1a203bd3819e26aa336070b0025d944156137b065065c43b699601a6d874a041c3f378065941da6101ca16650bdedcf84b0419720f6a6dc42a0419e946e00da41b36066901e74201eb66a4fed8209041c25070a419f5c97d84b04c989379973d82b04037250c10ed975807b67e12c100d882ac1946072a40321d1810b9472070070c0032e1cc13332ff72106bec1a236b56fb53336d5c1d6c476064e41963699a41d7a4b867b639060b5c973a04d903901be8365c97d42b0419b3368001cb207390180299006fe01e6a1b33302fc0edcb78046bc1b01a3306bb41c6b398d41daa 0x11632351a8068f40241cbf283b72120114036190c148036d91c10729c1c7b175131853b42b05ac81d667b00618803e400db86104ca9eb8ea9ac01a3612e003069e4008f84cd80072d8f801fc1efb07bbc1ca50728c1ca1068cc1d6d18b070a402e0c941241d2672a061a8ef87bc1e2f076dc1f20070b827a03b736832f3a6063f898c1dfd264664001cb4072d41cb6201d2507d072847b81db607bfc1c2d729078b81ca30739c18b9072a6dc84a0402990d01077c819ab063b41d3900c864504ee9a8d6ba5b72128163f331077d81e30a5b963a06e7721a81001cac072b4edc1caf076071e003619141071e4187d00c8545041a2807b901ef006ff00320c941200321d1c11e34f9fdc8709040321d5c13752b506388e90dc0385de0de1589da9bb0be02ad9e56918dae9b20ec107e077b01dea077982bee9720ec1065f82a02ac3df25b612c1001d2407294eb41b01c725c49c1b8032a1cc176d674542071fc18bb1200a6068e5d9cdfc00728d406a071c1506c76c071b83066915f81870081b7c061a1d9819e670fe44e01e7f5c03aa0690719c311c848bc1c6d071bc3dcdf418a5068dc3ec1815fc1cbf2b2066c4bb41de0061a44c98b403a906807198021d088100f874505bf81eb8071b818b4403a81df5071b1106876807b881bee06298372dda01072d41c6907bac1de807788c0f30f9379)) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x107806d909e09d81ab8001b7b2ab078801ab7001d41df706ec0db422e2065808f01cea074989e01860078941d7a225001d41baf36c073dc1df67f507b901ef7075841d6327c56506ed51073a4ccd2401d21078907e83f7f6e1d24100cb866041a47ed9141d7708acc9078b8b071f40072f01cba638ec8fd4b072bae1a8122b001df006ebc4071e41e2ac87d42b061f2d0a81072dc1cb51f96321f7004b65d42b041cb56306fc00ec8640444c07a3224fecb74904f65cb72a050001d7c06606507ad41ba033d074c8036e11c1072e4c8c32994e014767e43ac12400eda85042d802594c810778c0361d04100db7410418a6077bc02dd09811e0caed86a041ce61ff06698025484811e30678c19bf220268db8f74b0432d94e0144187f247dbb3f6da8100dca67043b194e01061e805dedc1ea85e806eec19ef06ee41c7b074941f35073a41ce70738dac1dec1c610719c18f9079987ec19e767b0bc5e1181cb900c87440421a77e02616e21b3001cea5541e3061c47e01d7573927d1f61a31fa00dca87043b72a6010120739c19ea0738818f47b207cc01c626760ca8658041ea206ecdaa819e15bb06ed41cff070ec7d41d753eb072e41cbd5e2071d560ec8658042307682c1eb81cb01f01a11f2061b1cb87b07ac7b40073a4f7af0c954280468c32548601063c5cbc32a54e01061a2a72e1a81 0x107f3fd3fc074a85d81c4dd01d620730799418c22f506c07907d271001cff073f59eee1ff52c1065ecfb86a049b800b2078cc7a8af08dc1ae406ae81e6107df81a34238066f88c41e7b001df70b106fac1ecab81ea8078c8183107c801cf54cd07ccc1d7d075fc1bb7079981e3a36506bc41ced072ed9e0ae698edcac10799c1e3f7f4072901d3c07afc1978063d8d841b420a6060b8ae81ae206b80ad8cb800ae46e06ed41e3806bbd9d81e3e074ecfdc1cf307d077063c43b194a010c9a5fa01c418f2434068b01ab60ca9218040077c81bb2078d41aec673078ec1d38063b01ce600f7655041cefecaf76b043b2a4a01068941a2706ae418edfdb8709041bc0074f029c2981be10712a4079f81981e282bd0609c1ef600c8641041d28441cea009652204707c9c1d71075ccab0fb41bab575078b85941ae566c078f01e34070071e41d31074b4aac196d063ac18e54aa06222606ad4021484c10672652ae072b2a72e168163cb82a048f43b718e01ec6f74b0418e2069001bb906927c079d9e07880ad41be1065a41df67a3074bc9801e2e20606afc01d484c1072f81c3607782a72dd681271076aff6dd024107299de8b888dc3b218e01238001e41ebd075e81df106ed01909dc1e712b00788c9e01ba4062981da8073b9de019f4075a09fc1b6406823500dca85048d81b7d075f40) (cond (Nat.blt j 26) 0x1183b29da010eca958041a250678c1fe5076bc1d7307fbf29f6d2c195a743a040076c43e81e300fb3c1f6b2aa401d7407f91d076801fe8701ef907dd01f65071b8a64b00c9857041b6f0edc858041f271ea1c1d6e075a9184192006399fe0fc01e2807b9420ea17f06791e076a81ea9001c3f066ec19230ea076a43b6a0e01ecfda8a060e9d0a81da7fb4b0400f200ecba40403fb2d4106e801f33077c81c2c481ff63e907ee01a6a33e067d81de007ba4d9c3ecfdbaa041ba17ef0e1066cc1a6307607ab81b2f001ba4060d0b070e3b2bf62c1631001da307cf49f002e991c1075941fb5341eea07fc4186d2a8283843fb256017ee00db875041927063cc1c39075dc1d3f079e81fb1068ec1a3f1736b2067bdaf81b2907b881ea80c96218076e18ca41b86d42b041a3ac9eb76a041d31074bc32a18e01eb7fd4b04187f6af0257290e8100ca9520418aa067a01d3607ea00075d81df706fec2ac1e620709db44ee0800b8645041c2232c066a81d6400dba85041f22074cc1d2f075bc3b210a01201eed076f83e818ec079b429c58dfbaa1f6d2c1d87fb4b04183a077abb3f61a817b9276001d6f47950290183a07ca41da6422242c030a0081d3e074e81aec065d0196c0e4063b134600770a307d0a12750028c18394c1da542120032e190107e0ae06fc883af078e41f2765c842a0596e10a81 (cond (Nat.blt j 27) 0x1068b4e078d52c4286d0a800ca954041a8329486010c1f0b4f04ed4ad06de696e10a81001eb61630730639441ed07bd01df12e5062a7fb2e1e410740800638c21eb07bc81deb201e2f1280bc32306dd40162521063887078b92a81fe4078c01c7c0a20a1990e41f3f077c85f81ef1076d8b9d3e9ca43bc282806ac8acc4e01ba0069a01e4025884810a00630b5101dab076a5c9c2bb27ae1a81075ecafb8b041bc1e6d06f94037d069cb27b61a8106d072004f04ec1c7607c0a1810cc1f3707ce41bee70c0a0881ab43a8069801a6236107cccec4732833c06de81ef906ab97183069cb21b50ac11c94c0076901da27ebcb7fd4b04183feafcb8a051c80136060cccb91c40077ac1ea7135136181ffc068e81f2d3ab07607ccc1a3c071c0283a42d3a2581dc1f31461067e01ee5441de2076f8ad81972ca9d76b041839351be972d0e81a5c863a0772fdd2c1065b0ca40077a81de6079a44c04c51062bc032a6141071076d01ffc07dfcaf81901c01f2b00a5434041f2c4240a0cc1da50768c1d7f06bfc19a9a95cb4b0419a206680036d914100dba450418fa22a061a32a76dac107ce83a9486014640edca58050de97210e81063c85076e01db4067ca972dd2810f80ea865807f72dc241064fcbf0007ace971d0a812b2067dc7fb4b041e2e2f9001dba12006107bf8fd81f7907da81c730ef 0x41dfca6b821a072e350ac101e0a1ece070bcc63a07ec0075b341a7e33e07ef48cc24f50f2062b01ebc01c56c07ef0fa01e7507ba4e301bab181bb5121069f41eab0729d233d0788428734f907eb91b45a9d852a041bbc43137507cacddc1eee5665643f5caed85a04699107bac1baf1381a00bb06bfc182f17fc9ed85a040079818079c4a201ba70ca6508041dfc0a1b93d01fa9281baa2c1a783032990a010a0e83f2a5a0133610dca5fd4b041ded00e070901c3c7231790123432a5960107a801df60a1a01aa407dce1ced0ac106acc1fa200ca9640432a58e0106e843298c201069b8021d014100ca96204cb01eb8079910f03294c20106dfc5c01aef081de50778ccbc2adffc187d272072845bc1f2406eec0070fa14f50ac142308187707a9ccc41ca306bbc1f224a206ee40070f01c7e32107c852841bb80030a0b80105d1ad00101e2c7fc00307fa80081fed001e2b078a41e2807b8d4c418f20b207dbc1f6d4675d11fa068c81a3607dd41f212860a2881dfe07da4bc818b607ab91b050b107424e863d72b0429bfb5c8241c9ed76a040078901ebf16e16d063b8d1f607bf41dfa0ae07da4bb818b207aa81a7c331068b802590d0107d91216364ddcde01941b7f63b842a06972d8e81001e23078841ebb529063a891f207be41df62ea062b81ea6077c81a2a0c96428042a41f6643e)))) (cond (Nat.blt j 33) (cond (Nat.blt j 30) (cond (Nat.blt j 29) 0x142d07cf01e6a0a2e8f4040a3d81ff307fbd9f44bc19f624032a5581079941b29342ad4f41b7d00a652204007c07e07c9d6b8c35706107ff90a89d01eb706e06afc1d01c4dfc1eed1c287d00a98430419f2076901e6214a06df81b7c1e307f8c1b6207500da853042061c418ef535073cd6941f76064070b478400fcfeca84904590e8c1f2b1e6001e41ff9425067b81bcde81e34078c8197e37e061b83e800780731876c1ff842406806ae41b8de5da06f84078f41b3d081e33078c4df43e4186d063acb801cef7b01bd07dc81c29001c81dd69dd9c6f5a07fdd08c3078f01b3c06a7f707ef45181eb006706ae01b4de02530073b9ebc5d56801f7106f0f8070a0186c1bc7c0071076641ff64227661bca95db4b041e3a0687f507eec3101eae06506ad8dd8282907c9818e41e107bd10bc1d7e06d001b3342507bcc18e3001cc1efb581eac0a2c018c194d801a7e66f1a1007841c828691e307bb41ca50a18c1eb1541eab30d3730f107b841cbd062064065cb8eb4b07b2e1024140032e1141078c81bf6078a81d7e06cb0c98da6b852a041bf306fdd965c8681639721a05188329946010ca631806dd750ac157552646c07eedbc001b70680a0fc6e4b07a8432a58a01009862204d9c39432a586015c1bbe06f901bbc12a2fc0ca6108041b37229ae1ca8107af8021c81c1cb8ed4b0428e6 0x10cb642804007bb03997d81b277e907fb82937141eb7261071a56f41e6353d061ec007bac8d0394407ad89801de4069981c3006f80a9832e90e0177c7c187a0a3a002e9910106680186107fac1b240a4d1f981e60061e0007bb08cc2fc8c5407acc28340a0b849450a1b01de100dcba7041a6270182c070b3297612c10ecba580428fa67f639071f9e8c182b065f01b20060f4007ba08bc1f660bb0a0a84842933401eb307dec1c6107abc1f6b07bdc1ae9061c43b299601201afe00d87400584371a600cb985065b2e1281a5cb84a0418250ec9658059e01821ecfdb9a0405e62260b622707a9c1b35cb6d84b041eaa06b901ef40a3d0293207ae018330a3d81f26065c09855f49f83fb2df612c1a5cb73a06dcf60ac107fd01be55ef73106afc1eedb97d83b041ef8076a8806ff196e50a81007fd6fcc07adc7f88801ea407db01c32079f81ea02018ba076a818f8241bfa5a60a3a95a0196aca9d87b041e460a0801ffa628772a6b874a06e9b612c107abc1f395e823db97d84b072e7612c107bc40196e47e41eb11f800edca2041c2b063c55fc19630730a2b01e7d07d955841da306fcc1e77ca9e84b041e7826873fba5d84b0696e1d28107af81ea806ac01bae1b3002901fc1ef307406b941ea70a3944079e41aab06ab5965d0e811e907fd54e5d0a81002841c4e8828be0640a0841eba) (cond (Nat.blt j 31) 0x17be06ee9db588dcd18981cbebad852a04066306612e0b02a41330a0941fa40a39c1de60a4981f725ec07eb81d606394ba0645ea6418ee07bb90060e14b98fdaa54ca102c17b9072ed4d41d6f0ea00db755043b2dda01526b53d42b07fb2e124111ffa9ae54e81dcb9549041f73075cc1f67064ddc803105181ce71c8002a09ec9f04ac1cfa073e10bc1f72a6cb73a069b2d4e81075c2dcf50ac1cb5d42b041f620738a5ad486810a961080406345828281245c9d41f750a2e155bb062fc1ebf5bd07dfca007621105ff12a97ad7b17b41ff707ba01ff5076d828f607d881d306290a1a40258c841241cab398b9ea436700b9425062881f3d073bc7a6cb95a04027163b721a041c30cb7d42b042d832dd4e01018b09b41f6307db428b05b507ddf72e10241074a1884286163b852a041ca35b1062d41eb5066ec18f8062f81d613d8e5486810cb9318053b94cdd4a102c1319520a0400f520999fe002a594415240629c18f17bd965b42b041ce007cb81f3a063c6e5f50ac17ed539721a04008336c0f60a0d8008292c003b88fc293907b8c1ebf07eac1e6734a07dec1f27a53b82b041af84ff0a0cc407bc0186b06fd819a67f022406be81a7007ca01fb700b963204e981881f330779418c1c3763b942a0400ea23b07bc890a4d41ebf07e9c1e6306cadfb594ee0ac107df840668adb61d281 (cond (Nat.blt j 32) 0x100a96340428b247a067b41e210a0f830a1c80361d541077b81efe07fc93d01daa001d2707ca418ae43e003c9a945d42a0b98283f0a2e5367e0678028f3521066f81f78071f818781c183e063d4183f064a0edd1ddb8c1df6077c83b298e01072943b2d8e01066e81877077f3abf6e6810fea638041aa0a6ed85a041f2b169350b9e9c007dd41da40ec2bf16f2e05e9063b4036190410a0e00372d9c100dc647041f2b2b707cc428b0074f41d3b074e41fa547018346e6ba061c019e107a466063fe9b2e1681071f1184767700aec28ae101d3707ec658f10ac1071a11b0032e598107b941fa3060d43f41dc007fc059c3ac1f2207c801a6e4ab469ea8fd4b041c6507f8c1c25001fed07fa8ad0fe50c91fe1d750ac157907efc1eff07bf41fb9124265064d400e00766732b407d981c6c0a0d41fb4067f028f7075c09e81df60a4d81fa22828a70a0b6a72d8e81060bdfa01ae57e93f7063f5dd01efd073c41cef7bf0a9310806db61ca81b6d852a041ce4073a01c700f706306293b721a042824067fc2074ac1fa5061881b43cc00702ae062f5dd418610b97538072e761ec100aac407eac28ee5f307ed41ac80600a6b41cbf0087325058ee1ca815280a1f8013213366706a2a607ea01d640cba648041f6f0a4e81d27074fc1d75066e4182636b7ee0b1bad875a04fa818f07bc072c01ef0 0x419370a0d028324a12e60ee07df830ea00ba65705b902f97a57a9fa828fe075a4284193807cd41c839006e71341b70ea3260a0c81fba0738018ba0756e006880a0884a607fc1eac1da8502a818a77528c00a2e83a4c941b21073078941b33d87520904021d494107dcc1f6f07db41f7907cc57a41c13b82c82829061f4282f0a65208041ae20ea6218044a6b842a04032e988147f7a43402fe43816f2b00668006be1ae1ad2ff06c6b707ec41cb70a28028a8601dfd116901cbf7ad0b75218041df86fb077a81ff80688819e4079801e240fea76804297f0a09c1ab907d076fc1f67067cc6941ff35a6077cc1fe701aec6ac2f8bec4a0bf0be81a41dfa541fae072d0e726078b1ad019f60a4a54dc19f4062b81f3257a4690a080c241dbaa9c853a0428e493c852a043b724e0100ec934041e2e0a2dcc072a828ed00c6320052b0032988814a9068881dfc0a0801db8ecbfd8b044dd1cc06b31201a32f46ac067b003fb2901065dd398032e5801067d89077e15ec1ffc076d002f1067cc19b1077dddd01ffb00cba60041db257a0a60a394017e6ae2ef2ed71a9c1fa10729c18a10a388a1020a1e0807c941ca1181fb90628918819e507894196f0c19af01ab45f4bb4bb036a627107cc01efa071f11fc5067a818a127806790fb8196e0ec96380419ad001deafd87409042874074ac01792ea))) (cond (Nat.blt j 35) (cond (Nat.blt j 34) 0x14b256c6bd0a2f83077adbab2f6196816ec062d001211ee33f1eb33d081c2f0a3b81feb067a01fa362c067ac18f14a00668d9f41a6306ded2c15a92f0287d4b2067a44dc29ef062f818e907f9d9941a3506bb419bf067fc01ed06054f98207df81d7e0a2801ef606494b8c286a069899e54c406fc1691ec0ff33d0a1d01e2133c513884c90062f018e707fbc1cf5063bc18b50aa6f5068d59989065fc1b2d06c8c1fb107eac80819e94fe101a614b24e61c289f8006fb1eb1680fe33c4d3841fee073d018ee0a96f4068d1e581a360a5a55dcaeaa721d6813364a800598ce6a5710ac1066cd3e90e01a3d96cb85a0538401e1068e50b4b90cac4c019e4003e1bd47947805881fe8073b818e80a36ee068b984028b52418ae0e65218041b2507ea54801977062d0c3bd065881f7f07df4fd03067d454aa22895cb42a0419e000cc419b37b6067929b2dd68101bc07803cccc484b600cb846041f5ba01a2a0a4f55ad2f0b803b2e16010a0ccca91f006ed1bd13a32d401edb981a280a4ed5a41fe0073981ee2076b01b7e06c81fbc8981fa407df01d6ea53c42b0425ee0c292207601bac6eccac4e03b8cb01b7c07e881daa4bf0d2c41fbe0739018be0796e406890e181a260a4e559dfc81c51e4c9c01ba062f4196d0e6072dc1f3701ba44d86e4ca83b01fbc0738818bc0776e206888c11c734 0x400a39869001ba00ca9770403aa00cba520403a900edc440402370e0005a0021d0d810059c0361088100590184e848c81e2306bbc182e063d90e403a11ae7612301640607458ce805074e0800dca91041df147106a8cd840369d0c100d874305b94f99bf818f20a2ec1aeb008b48a8df9916037c73d2c19fe0a8b8292d071b802610881074c428290a0950cc18f0081975065e01a7306385c981cfd3bd0a2e5bf9bf41ae96fa72307694022837b1a813d60df1773b241c6c00edc9204292a0a09c1a2500c9652043fb196010a8a59bc29640a5f02aa9069ec28b7068ce56e10e817e75a3071d2972e0e81c6ed74a06e0f5cac12260028a8484d48804d81a761c1dee068d01eea7ff0a4fc824a065bc40c292396b874a041fff07fec8c0196b53316c338007f110a2990133134221068c81dec7fd141ee80a4f461c800ecb9404196c4673650c287b0f34ee96b842a0428ae063e01ae0076b829800a28cd1301fe077a5fe81a2f00ec985041ee40a4e7fb20ca4100c84300420659c1a3a069b819332f92b9076a85941fb4063d018f2007e828a21cda44b0636b737074b4582e5710ec1076e002e5940113a0ecb65805b9c1ab0573fd87329041ff36bb0a3d93b001829610050a58801029630030a5900082a66007c1c80d8448c40a3c01c314a207fb41fe9063cc19ea67f066941fa5069941b7d) (cond (Nat.blt j 36) 0x429740640c00ec0f60a506dac2e8707b381b3f062e02f9f06f142bc1a64078ac30a2ccae01a2e0a5cc18f6e1cca41002b2706aeae5b50ec10a8bc2fc00f20a10e80c1dc1b3b0a4ec1c01c41bf90a2bc1f819a5b97d43b042a35003883c01fc1b650a58c1bb77ab06ecc2ae50a5b4293100db7470428b60aca01d620a8b41d81dcf0e00a5f8292a0680677c1e4ac418270a2b01e76141b81cc1c828829380cb95180572601ff06ad02a322a4732840b05ebd464c8281002f0297a0a4068e41e2006e181b0188026906bdc026806cd0026706d8c026606d9804391ae010e01ba0010dd98802e206b8002610729400f0b95d83b040432cb7d43b0400eb06a8800eba95d43b0400eab75d43b0400e6a5cb93a0400e40b30038c89400e2a5c873a0400e02f20038a996e0ec1002f81d28002fddb400be965b43b0400bc0749800b8460002dddc001bc0b677a002d86ec28c00b595b743a0400b20749400b4074a000b31b60628003f41a6006d4192a006d01da800fc41e6d007f01e6e01eb9e9c03ee57301eb1d9003ecdcb83290403ea17f00fa57a407a707e8803e707e9407a507f8003e30699403e256200f8938802715fd00f80ae403be1b1009b83ea59601009b1bec017e57c009a9e9c0269065880078069940077067e803b600edca60401e100eca950401bf00dca950403b15790028e4063 (cond (Nat.blt j 37) 0x10be0f610206ee000630612cc0c3c81920143c43fc3882f4aa41f0293d0a9803dc1e730770e41b20b60a6d7721cca410080617c9063f830ef0fd0e00bb2a707a0a4ec2a3e07646b0a48c8c58ec29b996cb42a041a750f507bb00103c82cc6e43b8010800ed3250401035690060e40061240050a3bc01028f00030ad9c0082b7a0134950ad8c30e3063c83c42d01ab29f50ec10ae0a9c49e81bf053f06d067883a4292e07b802a311b8069a429ac0a71ae0e3002b610f60a72040819e10a6842ae406badf9c0342a710798aa5f50ec10e50a5e42ac1c3500f0acf82b29076d8284296c072102a6f0a9ac1e60c97d43b041b038c2ee5b2dd68100c0acec3c01b029630ac981db307b0e407e0a5a43c828e90a3bc20a172922307f0740c01c3bc2802b3a075c02a650a507f0be06df8d0720ad0640a8a429260060a60ace41d6f0a9901ac3cc183e2f9066e5e9029a30620610b10b007ab441fb0ecb968044c41e596dc86810bd00806be8eadcec032e54810bb2c1eaf280082cc00c2f400c39400c2f40082962001b710fc0f207e1c29ad0a4e53076077062f9ed828e30acd41d6f07206e0700a8e8293d0b70b5078c460a2e6e0f50ac11f60660670a10a50a607b95b872a041ea707a842a54420195b721a04008293406db029a80717b10a2f82b3006b0b0078b03dce062e43b42982ecae41a2f 0x400c21c906194010c06188011623720c824100307ac800cb060e4008a49f0046c3c80102aa10050aad8014f0fd005341fed006143a00141de70050a9d401429e90051210050fd0050a5b8019c6ce1e200535b32f00430c8000cb0a800212d0115542d65c29e60b41841201220fe06f801dae079f91e02aa70750a4c05a02d82ba200ed725042dd99f2fb5d28106eb82966069fc2a6901415306bcb6ed4b0439030a41e766406cf0012906ef41803ec2002dc3883c028800c2fc0082e80084a000f20e3))))))

theorem ok : empty (outer blk 38 700 39 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_case4Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H4]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 38 700 39 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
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
        exists_eq_left, v291]
      cases h 1 2 3 <;> cases h 11 13 14 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 1 2 3 <;> cases h 11 13 14 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292, v3021]
      cases h 1 2 4 <;> cases h 11 12 13 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292]
      cases h 1 2 4 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18]
      cases h 0 1 2 <;> decide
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


theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 :=
  OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.main OMACombCase1.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_case1Proof OMACombCase2.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_case2Proof OMACombCase3.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_case3Proof OMACombCase4.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_case4Proof
