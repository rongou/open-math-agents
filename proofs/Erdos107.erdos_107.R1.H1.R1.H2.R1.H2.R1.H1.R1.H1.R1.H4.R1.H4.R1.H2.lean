import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-! Split the case by a decision list of fixed values: part i assumes that the first i - 1 listed
conditions fail and the i-th holds; the last part assumes that all of them fail. -/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1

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
  ¬ (h 11 13 14 = true) →
  ¬ (h 0 1 3 = true ∧ h 0 1 2 = true) →
  h 0 1 3 = true →
  h 9 11 13 = true ∧ h 5 7 8 = true →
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
  ¬ (h 11 13 14 = true) →
  ¬ (h 0 1 3 = true ∧ h 0 1 2 = true) →
  h 0 1 3 = true →
  ¬ (h 9 11 13 = true ∧ h 5 7 8 = true) →
  h 9 11 13 = true →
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
  ¬ (h 11 13 14 = true) →
  ¬ (h 0 1 3 = true ∧ h 0 1 2 = true) →
  h 0 1 3 = true →
  ¬ (h 9 11 13 = true ∧ h 5 7 8 = true) →
  ¬ (h 9 11 13 = true) →
  h 10 11 13 = true →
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
  ¬ (h 11 13 14 = true) →
  ¬ (h 0 1 3 = true ∧ h 0 1 2 = true) →
  h 0 1 3 = true →
  ¬ (h 9 11 13 = true ∧ h 5 7 8 = true) →
  ¬ (h 9 11 13 = true) →
  ¬ (h 10 11 13 = true) →
  cupCap6 h

theorem main :
    H1 → H2 → H3 → H4 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
  intro p1 p2 p3 p4 g
  dsimp only
  intro hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 d8
  by_cases c0 : g 9 11 13 = true ∧ g 5 7 8 = true
  · exact p1 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 d8 c0
  by_cases c1 : g 9 11 13 = true
  · exact p2 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 d8 c0 c1
  by_cases c2 : g 10 11 13 = true
  · exact p3 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 d8 c0 c1 c2
  exact p4 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 d8 c0 c1 c2

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1


namespace OMACombCase1


-- Machine-checked case refutation. The case split (the parent reduction) is by `fastnormal1`. The checking
-- framework (CC8: premise codes, mask resolution, trie database, token stream) is copied unchanged from
-- the merged sibling proofs by `fastnormal1`; only the pins, the certificate blocks and the final
-- assembly differ. The certificate was found with CaDiCaL (LRAT output) and re-encoded as linear
-- resolution chains.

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,false)],[(3038,false)],[(19,false),(18,false)],[(19,true)],[(2493,true)],[(1400,true)]]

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
  (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1009c87e89c09848e48c87ec9989b08e03cc5bc1905c84e06c46c86cc6d43dc032590c100c6424050cb96209072ea58a41b96c52b04019080c185a964a041f82f82150820107b1b71781b506912b12c12ecb75429043ad50d886c100c6540042a5952010fec548072e594a41ec52109041d948601009848fc7a47d07c08a07d87a88d45cc49c680684692165886810a96218043bc1d46cc8120785b41c0010c4081849653a042150420100653170469c01948441782c32e5d4a41007e07fc2cc191ce588681749621a0421cc420100731040421d0420100874340401d0c0c100431000401fe1e61be1f600c962306e3188681839621a0436e0420100831020402292271ef2231b11e91bc1b21b81f01ed0aa1fd1290ef12616816916a13d16c1270ae0fecb38044f45c84f84fc1ccf0744114836cc82010711770087546045883905cc2880150c9c1069b3c642a04a0e5cb97329042a5d0e0184a973a05208432080550dd86c1437652a042a5d5201060b97c65b0401f51fb1a31bf1ef1bb1a41e21aa1b01e113a12f132ba9c63b042a4c8201b93c62b04036e4d010db3108041841884d84dc36e5d20113d0b70b80b906d0875208041a8014840413edd318ac10ad743961b04210c420100b43100612a58e81b84c63b0402e104810b5cba96590436e10a01849651a05486582c1ec651090612a54a81070006946ac6e46fc29c1801fc36dd0a01421650b0595084241cb9650906df195281739652a0403194941006dc6c45f42cc031909c1007642004031508c107ab96c54b06e5f152c1493006d46dc4fc5ed81b117d17e1ab1601770b40f60eb1210eeb87c63b0421cc82010ea0eb0a30b507b0f50f60f76985c4c32e595241502a84c41d908201004210107b1904241282972ea592410a30a965280616a58e810a9721805485902c10f90620875218054dd9068106cb75c62b041b4013b16816c17c739642a043d836e5ce010853208072e5d5241537642a042a5d4e01005fc68400000bc112916412812f13317416016606d0875438041d950e0107eba9c62b041e82f02c42d018c3fb2de010fecb58042b6ea7192c1b75c64b0403195141ba9c65b042a550e01b95c64b04036e55010db543806d5318ac13c36e146010db8528042b216a4868185a961a0560b585a942a0616a5d28156e5f18ac10b0743962b05086582c12fb248424108742180436dd0e01b74c92b0401640ec12b12a1381240630b8b85c63b04215086010af702a5d0a01b97c64b042a0036e5d01753961b0436dd4e01004e848b2ea5da4185a962a0616a5ca81cba960905c86582c1004d82fc3f43e83ac3944a84c03a42f83f01d41d81dc1e150dba85805a6dd7c1801c02942c0150c82013ee588424107d843962b06e1f18ac10db843805fb84c62b0485d90281cb964090616590a8100c642505dba8c64b042a1d0a010a8421805085d82c1004982bc3b42b82e4d068069101c53501cd55976029c28c1d400ff0f90b41250ae0eb0f40ec0ad0b80fecb880418c19019419819f2e1d8641cb87609043fb2ea010feda58043fb6a20100dba5204036ea001cba8769042a1d4a010a87538042a1d520100a875405485d82c10a8521805400ec9650500650702018001d88401437621a041802a1c86010a8743806e1f10ac1b87c64b041c01b1e003b81d82c82d03883a01f42d4284d076320804018840c15b2e58424100c6325047ba5c63b0436e14e01062853961b0400e606e0750ac2540db8548051b85c62b04e0038c1ac2f42dc28c3842a41d82ab2e1d8e410763108072e58c641cb87649072e1d8a410fec978043fb26201985c42b0661718ac16cf0db975806e5fb1ac1ec62109054dd88681547621a04214c42010a854180616590e81854963b06617192c12cd001db2e150e41b85c64b04828007307906bc97531905d5258ec1975c64b05d6590e810a5310804150c4201cb6431907b190c64100a543406976d9281dbfec6a04007407a066cb9642906e5bb12c1076421807b1084241004183721d60100000037c11c36e1d6010074c0372618101306700fdcb40404818c036e610101006100db98204039f0db985804031d0db984804029b0db98380402190db98280401970db981804011800dcb9104000000cf0520fdb98804014600321030400c4003210104000000bf0400002bc10075003261841005500325d84100838032e594100630032e58c100440fcb98769040000008f047000005f07b72e5a410041802e618410000001bc11402e5d841004140261d94100000007c1000000f040261d8c1 0x4fb441459cb90af06272a798ac128c00fd8fc8fb4e94fb0facee0efbb2e58241ecb97690458cb80ae036dc860100dcba40438038fb2ea5a410eecb7e62b072e798ac10dcb7380436e4860173ba92a06486982c100df4ef4fb0f98fa85a4e94ec0eb0ea4ec8f80dfce8ce84dececcdd0f84dd43fae62010fed98804b9cba8ca42c0ca8cac4c049818c03b298410ae06400fea650403fae98100feca405d06506f00eca93042bc032a60810e90af0b0edca619042c3b72992410710b03270b20b30b40b522d0b61ae22e0b7973a61b05c86982c123b0dc97380403b25d4150ca02e49d2165c86810ba849721a049b02ec36e106010b42790b9b8ca74a047b8c9dce99068173a642a05ce994a811e8753a61b07b719064100e64250403994941743a61b06e31d4e812e3c75e64b0772b996c10874308048c2e3295281543a60b0403623721a006e0aa0a900cc849cea0ea8cf4ce4dc4cfcccc32a72e92ea2ed2a82aa22f1292752701e013d1fbbafec9a04ac8ab82f8684ad85a45a87f4d23913138becc985e86906e85b85c85b4bd4f16f1ad41164388033036f3a237c3683313a82a52e72e82e92ea2a80ba96380512722b02ac0bc17f16913613300cb848cd98e90e98ce4cd4db4ceccbc03fb68010fea98804a84b8cb90b9ca88a908a4d00dba9004036ea5c10e2fda976907b6a59641eda96290448b6a7f9ac12692a72a30b31762ab13e13f1f200ec643048b4497f990c2412ee2f916d1771ad1611651602e800cb971045845ffb25d4641c97e65b0490b200de0c80dd8cdccfccf03d4c84cf8ce0db4c94c9dd275787f42ac2e4036ea5416c3f858c78d83cb8494baa5d4641ea975090527baa5cc641782b4861d42811ee7bb7299641061066fe65109041ac199ca99468100cccbdccbcbe0cd43d86ec29402ea5c81073230eca9659041d88c46bc79478f994842411a5ca9e65b042ea54a0100da4bc4f13b00ca62704207e06d13206f00390bc0bd0cf0cb7b2a5d641ea9752906a5f996c1386e93dcae52b07f948424100fe6550403602e82e932433e0bd3352ed2f92ef3262f73270e71ac12c1461bf0b9753804720928b30e3d0493516644d1ce98868175c00cf4bf4cec2e8ba8cc8bd8b94c90c84c8cbc0bb002a5d84127b27cb87ca6b05b0ba975804a8bb2a5da4100ea97504372a6201edca76907b7298241edca6290403729941dcafe6b0402a580c100a962307b718c641821960b045e436e086010f9179b8ca72a0401d4c5c1ea721090440eb75a621a046e6e329d68100bb4becaf8bb89c7f98842411bca73e62b060e5c8681b8ca73a042e0c420100b94c84becbd4b84aa8b8caa4ba0b9c9809849888d7b65d4e41ea9753904036e5d810da974806e32a5e81eca961907b2a58a41eca964907b2a582411bb2710053102040190c9c13dd64c868137b2a4ca4123e75ba93a047a436dd520122426926d1221ad1211ace642109046a72a7992c10ba94280402ee06b2ec2772b51ee00da98404f1f21ea06c1b80dba848046c81fc39036a5ce010da9758042d1d65886810b50b60875108041bc01d4c0c100531000402ae2b42a426e0622e500ec865047c003b29941dafec8a076bfb2681dbfecaa0436a1d6010da963805d1e3ba9ec6b043faea20100ad4abc9e982aa2b926427b2a22ba2a12bb2631b81fa1fb1fc1fd65b1b75c3fb192011e687fec6a0488b6a7b1ac11fc0f87528043e1d4e010f875480436e5ca010e01fcc972109065d710ac175a963a0725d50e410f87218048c03f69d601229879642a0769fb1ac1c974319071908424100a876304029d91011b80a74218072e1d0a41008b49fc99000000fc12a22a423723326b27822d1a400fdba50436ea62011680fda988045f878078478878c7905fc5b06abb6a1da410fda848041dc6b03cce2c1801844bfb6a59241180190c5c11ef1fa0ed0780ae06206607d1e9cb97319042801a32e5d4e41008753404022c27826023926d22223f1e8879643a0479419078c1883dc3cc182e5fb16c1b97c52b043b14009a49bc8f08b96c42b0429c7d42942a590e011f0) (cond (Nat.blt j 3) 0x5ced94a813a0014c54994b549d3cd3e41c59448b858c5944f44f8a80ff4fd44fc589e12a12b0b006c75ba62a07f2ea5a41fcba60905d6ea4a81163013b93d14a14893ed2d92dd40f006c308a44f858086594281fcb6509042a002ea1dc1a8b652a042c83a0e8005234fd4f04ef4f64e84fc4b24ed3c19c2943b03803845182b02b440fda738049ec2b402a1d4813730a1014913b14813cd3953e53a93e939949538d3b52bcc00fdba70403f2e8c10a80fa062cb9fe6b047f84cc4d486590281fcb6409044ac4b09b8facf8c4b44c0c0e406700e6325072e798ec107dc97e62b041e82d42d8de43801ec3ec1c029cc820133f37716b0b016a0bc0b10a70f02770af082d89fc2b42e82a4cb8ef02e4937f013d93e93c12f129538c49d190ca02fc3e50910b11cccb11dc04f54f94ef4bb4fa4a44e26449918cc9c2f43c42f81e03e1d4002a5910136c0ad0a94218042dc3a4dbd2189b03b09cc2ac2421429470329474013953d92f92853c93b12e13e12d53ac5402ed6685c86881d42e8da82d8db9124a2c2842883c518848d180c0ee342ac2a5906010bf07326f0b03829c1ec28c2e0ed8372dd6010ac754b62b04047c4f24ba4b44ee4e84b147d4f44e74bb302dd25832a58e0100dca95041bc2d0d902c0da0b0dca758045ac5ec36e9d60100a9654042a5486010770780e74380f9436975c62b0438c2a590a0107f2f80e60e90e022e26487a964a07b2e9da413a406e0770ab0a00a54610784652fa013a51c538d2f52c12a51c872c1982accec29ccfdd6a58a810ab00a9634042a4c4201ecb9319042fcac4e87a963a0562262370b8012f53852dd28d3891b12a83b90accf81821e5886812ac1fa2ae0073102047e8b538710a047ec04bd47f4b94b34a54a14ac4b20e90ea22c3a93a10eb0b60b7102a1a00cba6106df298a810e20ee012e92f12a52892d92ed1912811f92c11f128d2bd1941fc258c82010b20b300a632504fbfb2d842410b24230700710b30b40e44210af5838ca9429cc420123f0087536049821ee98e81753960b0478002e984c11ef0053200041987b1d65086811be0a22bb0db9438061f6e4e81a7db93a06176e4e810d8754804361482015d08c02150901426943a61b0616ea52810b730da75b63b06a1ed8ec11fa1e907b012990b92911b12811a11cc88d1e51991b51e90bc1fcfc32d8842410b03ed2b132007f06707b068ecb96290428403b2e54106cec9731905ce4c86810682e32fb069a64c62b042a45aaa4f18ac10740dcba7804372ea201a73b62b043729ce017192f1739521a069d6d8ac1ecb95290436e5520135d5258ac13ed3f12a62418ccd419aa16d92c1101a46dc190cbd0a74c62b04369d0e01010c91951c47941943f6a16011eba8dcb7a061d258ac137f011a10d11890b81e05f8c9b2e7992c10db942804046543f4383f442843238258c4201ecb631904198bacdc6a3725e810da7548076bf2de81543961b0479c9daa12d8ec1010f50a50dd08c1b43e09f32e7996c10db952804042243e42043a4344273e9426ecb9659041a8ae882a13213a726becb963905b10be49b8ee4ed45b7b2dd4a41cb7e65b04ac83c4043b3e343a3fd4394354284213e442f3fb44198ad9ce590681ecb64190401cc85012b2561ce586c147b2dd0a41cb7e64b04594bbdce5086811ae008754406a1ed92c1ecb9429069d6d92c10da8738069f6e52811a1dafcb8a04042c42a3ec4264201a93f33f23eb3b43b53ffecb96490562a62a5cb9ea6b07a9884241cb9ec6b04dcbb2e1da410dcb85804372e12012e736d231ecb96190403b2e9414468a16ea4e8184ba93a04db88c8b908c4b94af080fcdbafe6b061ee9928175ba64a05d2e98a8173ba62a0421d50a01308dc03f83ba3e03f43ee (cond (Nat.blt j 4) 0x163267a6d9859eda81a8598d8d199d9d59a36dfb1ac12b7064645e83ccfcd6a43a82cc4b802a14c810ec067a5db73a05300b9627041b61da486c1853921b04e943d038d0f0506638c739310a042a5c4201007310004066b67163ed96ec2b0764fb0ac16f2e58c2415b50063100056cc29d84201a76d93b040664630637b97c21b06e4f086c15b6759310a0405f463387b621a05ced886810a87108046a405f95f75f163566866263d666628000009f058a58ed9997e98b98b45842e803fb69810fea75804ee02ea1d60100dba85055b15ad5a95a41d83c49e94c46fc018c84010063212055d838402d8c9415a10725760ae0feda48055815881c003b718c1d97ec6b0418d6dcd9c854c42810a30a9a5d963a06976d8e81a5d973a042c9590031884c1edb6109041fffb08424100b932506e4f10ac10097327041f003b10941cb921090765bb12c10097213054914f8e007542104021d09010a85428061d258ec157b07431080435a83a1a5dc64a0405bb859421a07653b0ac1a5d943a04dfe9fae5281943b61b0405ab6215e25e952a1b40a87418054c4242d56943157857c017d179d788e965ced8ac13105cc4281547321a04b0a541080405bd5bb5f95e25ae5e15ef00532140401d4c4c14bca53b62b055803fa94e0138df11d69365ce8158fe1760536d537421a058cb97429069765d281017c17996e08a5ec64a052c944b14eb015e57c17bd7a96c17b96d979149a61d8424100a9871043a002a5d5814f64f44f306ffec61090534af534cb97609072e5d9241461fec6419052a92a538c34f3b95c62b043ec05705ae57a5a75bb4f0393bc36e546010db9538040254c441b93c61b06936e4e810a4310804f8c2a150e01854962b0429508601539421a06976e5281b94c62b0405a157a5ae56d57c5342e41d33e3859321a0405615b657c57f5784bf0a87508054813fdd64c8281479b93ec2b054be976e4e81016b569d4f16914ed6cd6896c55cd5e55e96c92ecbd4f4124f5153f52fd3f0ca36bb25e8154ef93e829d90a0132a32252932832b52cc98742904c9938005a95a35af5385375625ad57e56c5754b84b52cbc4c4ae4b94ba47f4f64be490146479016a16894dd5fd6b94d95856b15f55ad5d12dd2d0bc1c2818b6bfb628128c4ac4b74b814d2361fb1ac1391f13cd2ecf37fb2582410dc9728051d0053257d53c5705a35315a94e84e94ea4ec4b24b14b02eb4f44f52b34f70a85108053e0da548ffae58a414a206a4805775a057a5a652e52f56c5a45394af4acfecb96904b9f6bb2e2814a34ae4af00cb875076bae628100621050452274eafec976907fb188241daec98a05394052657d56357153d56453057756c5254b24b34bc4bd4be4a64a347c4a74a84bf4a52bf3a94e54f44f83ad0d87438052b85471feb964907fb2592414fb76e3b25e812e8014815e14f95cbfb190a4146db87ec6b07f188424163ae7f1ac1013e53f14e54cd59d4c15b55c5200fecb40403fb2d8100ecb93045ec5e85b44cc5982b81a1b06e00feb9504af0ded2dc036e5c8100feda205326843700dc976043fc6e45f05fbfa4842410cf2ad47a2aac87e62b040530dafec7a0769f992c1c75e62b04b80371d5201c74e92b052ec371d0e014be373013ad3a94d54a14f14d94895805dc5b45b0abd0910b05b82801a01808f45c41b5a36dd798ac100eb875076bfade810f6bfae2812a0013d94a94ed3f548d4dd4c53e94c149059c5a0aa909c369c86014a41321dd6590a810ee061079648d85ac5b5a6cff459c5a81982e5e1344a522e3670fe1380f40da821804400ba752043cff2e9ca414af0bc1654b31270683683f20e60e5014a822850bb014d14a53f14c14a948d2fd3d93e9c0f8074508c45985a0a2c580584a8d080fe058859459c3e41f1760eb0361d4a010f30a6 0x6e57086c100db952040365940137873b0ec4b80b427c1610fed65804912f1330e970999a5ae4d457a17f00edc61044d1dc09d8238884077a7b277e859610a0401d84001549610a0436e1420116f4dba97c64b05d844c5bd0056276e7ac7b87747e327337c4ef4fe7325643696e96b16ab6e76384d5e3fb18c6414fc52d4fb01eddef5ea9f8ded85c1c905c5c8c2a584201ba87639072ea58e41364014f1da1eb1dfdefded1ee5ecddc9e993a53e0254c420172b13153d375b63c21b042d6e5718ec136628485aa1d803f89235a8db97a06a1f71ac157bcb9751907b7190a4156a0097542059e151d882811210a8540805b8dc95cc0076777b07f0a00a17240a372f0f401de9cf1e99ec5dcde9d2f53b1c8189aa16d8ec13365656784ea85a973a05be6e5f18ec1019a4b01dca152d8ec185ba74a059e5d0e98ac101dc1ea8591df9da9df5cf5dc5cfdce43f548915b80792ff0d8510804fb468c7bcbe436e53a46f972407d943c61b059e43859e82f8076d16185ba72a04190f9c1a0077f76777976576c72e4af4be6f20753108048c88806c5bb19992c16b4bdc1cc35b46ff6fb2f84b30beb75c63b04022763d0bc5b101d9ddd5dfdd859edd0a586c11b65ac01d85d95cc8c6685f06376ee00943250590f18ac185a943a0588c0135edba76904385ba73a04073a73e13215468f85c3e500a432505885ba43a0406fe7756fb73776f73c7247357287697734f212f6e20043212042f00310c941b96c43b057961db10ec16b14fe0043210051e92a54c4019084414a75ff006431505ad9af616990e81b97ca6b056f698f086c14ea85ba63a04601bc5da5cf139848dcbdaac025d9041876a64b061dae92c13615b74e5edba64907b6e9024185ba62a05886902c1003edc9f6eb992c1edba6090616e90a81421a60b0406e57307367236f16eb7290f673c72f7206ef7221ea127b96c21b046dc03b2c90100cb213042b18e92e918c369442010fd5ae6a50da85280436a1520100da8520436a146010da8508043fb61601859310a043900258c40100963170402e58dc167e6a95fb843961b057f836a10e0107106c2a800c6211043d002d8844100c63150403b18901541c0932300ba850041e3b6e94641ba87609049fea1ed8ac100dcba6057f55bc372a16011052069c6a87c64b057d0601c81b91acdaa1b997fd8c55ad7e95b2165d0a8100743250441a30d87218058bd7c3fb19024101bd5ba9b85ab9bbdaec25f05ef1a25ee14cfc8bd6c598c06ee6ba6e96e06b7471f642109056e95d25cf18ac1d8ec97a045b7b27d92c15ae0dc94280406ba6e16a76e86e767c6f26e36b16b42701a20064210043b44ac02d9054113826200db9440650f18ac11002e1d5c12ea1fa00cb8450588178095a810a4fd1c5bc590b374356c16a406e76e16eb6bc6aa06017b1697aa12d8ac12bb0d84218056940361d101d8ecb4a0763b25281d8ecb7a06d0f18ac116713c4f50db4308043725d20185b743a05d0e582c101aa1aedab9ad1b859d1ad54198b92891b892199598d8c18f590f086c10caed1ba8762904ab97b55e4590a0c3b006be6666716b26215f05ec5781632763ae5e810ea01991af1abeea1d92415fd30ad806a16636a96ae6b467a46700c42130459cd3e33f2626304cc5975c21b04262001ad59a9aad40ee6205e563b859743a045815dc063da8ec97a044f03faa16010feb8580403fae0812eb00ba8520403eea141018dd9d59f59fdaa19859d04f0fc16d56dc19ca3b812746f17fb258a415ae12c130b96ec2b06617086c107601aa58cd9a99c19f99c56c418c66245b30f40bd1380f10f72803b1894107471a1e4009310405000a973404025cc0c13c066b6796656a562d6a35f0cb97629061dae4ac15eb073753921b04062a67f))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x1439510a040768062d018ae061c018e1062ec18a7664061bc18bc062d9826340182712b060a19b9acc361d4e017ed4242bd6f7748753a04c0b676012b6ae0097311065cf086c10a827606e84db93a065ce886c1107096ad798295ef862351eb0018a0062e8187f27a062bd5a802ea58815e60a76200ab233107a40062e018b2062f818ad0b17e347b7be0eda848048c439c79c3fb61201018e018ae63a43f5f066e6ee01cec18a70628418b80618c18ae062d0186f061a49d018ad6372c8d9bae125d4e8167c007653605fe03f05b5a81af45b9cb994f086c100c5213059e99aa125886816774fb0a841080402a594c184ba63a051bfb6e996414356306e70018aa0629c1839062c018a4062b818770618c183f26a1760a57fd5ba5e907e00ba862049b002a1d84106c0684650ba135108ac58c5903060a59c5ff9fa99cc595fe980ba7548056940062a8187f06298187306280183f7f907a43007513808b8c1830060b9fec8a47b5ee9db47dc0060d0186b265061fc18a5060f8183a061f81833062ac18721710a00695b55e40792680650b753506652a0747f86fe46242f13707c7f333e5d78cfe8036a5d810bb06f57b490d15513975a21b04590182d060adfe0b40513f34a1604ab85da73a0402a5cd817e34a2176854a93b05fa4bec18217b432b00182d061e0182e061b018a5061e418657f256b00eca60051fc37ff7fb68fe18d87ea6b048d85c8fd80061a5fbc0150c4c16924c023a061e81874060a41860061cc182f060a018a00619dfa16a96e41b90901a44b1e16607523d682b14a9b3ef20913b060901822759641a05fb1bc96dd5c0976143632d0fc135feca62906993086c13e8284d11fd9a56b11e0ba73c21b05fcdefc5af63b29e817f67a9320001869060e81823234061e81822061b8182d061b41829061d018617e70683fe063126605801bd6916cc8dd40a652455f88fa402a50841edba429044cdff1fe9f9dbad6c15a7b6e98a4170032884c1067009751104298ffcc8c7a46f8bf5cdd0b03c82c8bfc412b75ba63a044ad68d1bc036e14811e27ea1622ed7ee1b601fe818720619418327fb060e403b25d01537111b0f905805ecf95fa1fb002150d012616e992810018627f7060d48847fd524c42810ec75080421d50201754c63b05d72992817e4643a21b04006184182e5e4060ec18657ef0619c1827221060a5ea0295e9d7982ea486015857aeedba329055c402a4c84101fb01837060f4182a5e07eb0618c7f5122012911e90285e8d78a1dae8ec1fedba390407e9060cd6f4183e060801827060d0938f915a95e5eb4fddacc2196fdc997cc2c15e18a9ea0e807c87a00060f56f1ffc1834060cc183900ca965043cd4a1e9bfb728a41575b96ca2b0401f5060c16e1fa9fb87fedba690450f05240f1fca962905ba57e80060c8182c7e77e17eb7ff060adf80182d1f2060e061f573c0fe7240ba8508046a049d0c84a53f4293fb729a41edbfcab044d3f2a1da4101fe9e8020a2140060b1ffdfe418320609818307bb7f2125076772072cb97639049ec36e5c6011e101ef9eddff87a418247b806081fd9ed418297e20608c182d7ef5392a85f05bc177622fcb96290402e588c10f30096210050f8032e49410f3564321a75b21b047a1e91ddc02e58cc15403fb6d41fedb62907fb718a41fedc429049fc7b0d5672a40eda548043b69d60100a8542069f6d8e8177136a77c873c21b0427a47a276f16111cc1cb98c05f58b007a77ff761876dc4b0441407a572f87dc64a07b7f2e2810ed87380407f96fea87db6b07b7f2ea810eda8580407e87e25727bc7a87b57f57ef7e90653108072e594e414fd57258ea97a95b63b042a544201 0x106185fb2e5f10ac1cb97209041834fc4210907b6ff12c1c5421090725ff12c100fc64506e5ff12c197db42a057abb7ee6281061803b61d60106185be402a5d4810ed9758061f6d0a8187db43a04cebb6bf26c11bbed9fc6b042a1c82017a7064a369ff1ac1a87d96b05cf88a55a40066b0dc9cd419b626d6a66a25d80a564690789cdc187e00193d066dc1977066c4196e065f81960066ac19ac066d4dc5cd1527d063906b17a44a0ccc295607b26c69950bfc019084c1763b9c642a05ea9f30182b006521306e7194a81145fbfb71924167c07f485f930da921805cc06eeea710ac1001960066b41975060c17990f4dcfb1bd52c1fec654907d50842410765428040064cc19aa0668c197d066a1c9cd9018b1722b75c42b04186d073a8b753a050d94b0186e72722f06ea75c42b05d6990a8106ffeca649040065e019a4064a81979066881935721876c21b0418b00f42ff071146fcb97690531cd94d9aa5f71ac15b80eda988046a80065cc19287f37fe72a7670ea7f50019720649c18c365c86017657287f30e800193c065e8196f3360658c1933065c0197606495ff4d00cba96052e4187b4ff0693b2063fc3b0bddc89d9dc802d4be018a9353ac2a1e3b7425060f01827097421804188aedb742906a2dd0e810a8310805db20e550681839741a05c9dca418e1417620a042fdfd82a50420173272ca9c654a04d00196f064e01931063e9fc819650e22ed6f873d7dbd82acbb8187f0d3855060d4182c72921fcc2f1ca9cc05300065c01937064c018f906591fc419656ed32a064bc1921065b8384bb1bddcf1e6f50aa2ed061f8025d0c014bf2244c18766e745fc54f5ca150f086c1060a2e71952817b676c0d974380418326eb1f30ba74380440609add314ac10b5729edc6529058dd8cd66311356aa5a010cb403220658418f97e948ba55fcfd803b19541fec6529041d94820174a652a07fb148241feca659069d314ac1d9eca7a040064fc18e80649818ff064f5af019332f9064e0dd818e36e672b6e4009753004de87cc032e5d4106191ad5ee9ef0365d4e0106089aec78c2e9d4e011df8df9e9d7192c17fe0954218076fb29e81fedb76905d5298ac10b93e400192a6b22ef063d018e6064cc5f988d7fff2a5da415fc12067556b3be2f80018e6063e818f37b46b00649c192d0649818bc06d0a42af6ba6ff060e87e4186d7ae7f51796fd7f721b81b9c9ec1f9481bc9bc146b24418b7062d454b76e66ee6e973a961a05badfc436e9ce017b36e900cba750400638818e47b006489ab019290648c18ef063d818fc062dc18b82e90a02ab6b66fb7aa6f96bc277060d93f106ae3418b3062c53dad93086c122c6e20796ed6eb061b65c21b044804847cc19c8845cc88818670da853805fb9fc04854f84887d11a908aa2d952814b7a73b21b05b8dfa52c1eb1b8b29d50a410da7538076bb2de81060a4487b7f2de8175db64a043b5d4e01001923063d89a61daa52c14a6cba94290400639cae818fa0648018f5062a418a8063d018e077b07127c6a76ec6ea6ad2684ed0e572c6c21d4c2011e50f45a90610ba5f00a70a90a81ba0628c18a14e62038a1f729a81290edca429053ad3fe1f6e5281009754104b22e57292c1539410a04cd407792b2063e018a0063c818ec062e018bf062841a49d19fdb91dcdb89a949813946f83b56882cc2802846cc187c061e92fda5e90a26ac0636b76b52dee9ef1207ca65c21b053e82e9952017786af00abc18f5061f4187e062f018ef672063a818b5063a4f1bb72172556806627167c6e17706bf6a223d4e20ea57f0b007d07e1b0061e418774bc5d7982e96fc75e219196e53086c1b9ca64a04025d04c1641a20b05afc0062b5dc59b418b7063a818e5061e418b0063901849b19ddaf1dadae82d56ebb72882416a369ab9ab1ce5946810793a13a30dc75380471b3943a21b05d72a528176d6a44a70ca6548051d1946882c10fa) (cond (Nat.blt j 8) 0x1068e81990c17b819e652d53d001a7d06ab01ab7069f81a6047106aa01ab1069dc1ab506a901a6a06aacaa8aac3067dc19f81210e907606a06b7f9066fd0a8ac0ae4ac54c41a3b536068e4ad41a260819ff4340688c1941a330679419108818314e4001ab6069f41ab006aa81a3f06a8c1a3e429066f8021d8d41067d419f6181d0025d5141754921b04185d0e486c1068b819e27e1f6d9281060acae0182c2b7001aa4069d81aaa4a00096212041c00069c01aad068d81aa2069d19de1ce486c1873b92b051f0006aa41aa0069b41a7106aa81aab068d11941aa5069f01a72069fc1a6b0f50bc0bd0be12b4277b57e4067e1b7018770973108057cd7a90c99a94dc2b0517b57e1a93dc2b049f01a6a5b70ac147742c1c37e95a13fa2a052152614a941a2200743130513d9e4006a941a79069fc1a6c5e2876a93b0419e5067900068b01a74069dc1a7d069a9f9419ab57d522067e8a850c019e44310678d0ca9db70ec1001a67069d81a68069841aa006a841a2a43b069c81a6e069d41a7b068d0ff419ee0eb0b30605150097431057c01f8c0a9430805d6a50e811c029d8d017bf3f0276277feb9429053ec9ea9db712c12019ffcb643090419fc067a40068e41a3b069801a73069981a2c069b41a77068881a6a4336019e10b9061f4fd89a52c01877551f419b9067f419ba067ec19e81c19a7067d4f90029d0d01064e402e5d141067d32e50c641066fe1ea50e817b73e84f426f273a7db64a040068e81a26067b818360678c18380019fb068d01a700699c1a71068c81a39069981a6c068941a3f069c90b01a380bc0a30a40a50f23fa43700c3212040370c9412b3a95dc3b05689de5ea019bc380310848100dc4250519e1e5086815745bb009542104b8c361c42010f8710806a5370ec1a9dc64a0419af064989a8250c420197b621a0419e90679c19b40678419e285db64a05eb36dbb0ac142e001a37068901a31068bc1a61067cc1a22068a018e3068d81a3c0698819eb068a42b01cc1d01d419cbbcbd01a01a41b81a81bc1acb941b41b018019a20668d56794f03b542d2a93ba06591edca6bc7a5060915b15fdbb36a7b0ac100b962505fb4fac18a8060b10c1107973a921a076a7b12c10b412e87a942a0418aa3610096524052c42a4cac18b285d963a069d6d0ac10669c4cced80068981a37067a81a24067ec19e20688019f9068b41a33067fcb9828de2eb7c1a01a4cf0c67006a4e74243b13fd0ee0650660ced5f803f818250818b40608d8808345001a2c067f819e10628418b507163e0019f9068901a35067a01a26068dc1a36067f819ea067801a31067f419f7068ac285c2e975e7c180184a66e0684e54223af3fb0bb0630642e82ea00421050419a376006695dbcaca421090440d9621805db1094197cfec4209041a00068981a2c7af3ec7bf525ae90a81fec421905ebf6ebb12c10019fb067f419f4067c01a2e068b419ee067d41a22068a019b70688cfa1eacaec1e132e051558ac4c065b8196f69b2bf2e148197610ea819a72dce2e5b292c1770766fedca4905d91bd87d07e0e7ab0019f8067e81a2b068a819eb067c819f13e5062b019ff0689419b43c18a607540af514935035d886015977b17f67f45f17bc7b7061c818418c1881942825b6d0a81ed7fc6b0418750d96508044900194804175db42a0418320019f1067cc19e6068901a230679019eb067e019ea3be067f819f5066b5a8da888065b0ac41b892b628b30a9e1da50ec10658c196430d3d02b42b637f065f0197072d00b964307f2e5924173afedb64905ce1eb6a5ad0ac15818725ee5bf12c1063a9c22674192d0600019f2067a019ea066fc19ec067f0edc19e3067b819a60679019fd067c419c031884012ae00c641404032591c1c942109061da50ac100762120429d886012a300cb647072d08424100b432504031d91c1c74210904bd003188481edc2109040371894100cb973056 (cond (Nat.blt j 9) 0x419e81c4d018fb1b11786905324bf441b803f195410648d206494006cf93fc1b2b06ce81b3f06ce41b6506bb84901d882a063fb61da410ed8538046b45d43d83dcd981ae706b943066068884c0cd88b41a2775d964a0418fa23f23d001b2806ba81b6106c9c1b3606cec1b2106cd541201ab1730f40f507227c36406b941ae3063a0192d069a05c85d07099dd0064ac19bc066f86a819e0001ae906d801b3a06cd01b3506c981b200711801d50dc11a948852a0fe1710f20f327a36206b8c1ae10087532045bc5c41a653a5233067e0f393a4d5f1063d003b65d01067f08e9d5370ac1001b3b066f01b3506cbc1b3006c841ae406c88694e114981b0a901a7b069f05b05b45b81a623a2066f5ca4c4e628187e00eda9504227e063cc196d065ac006cb81b2606cb41b33066e81aff4f32018ed1a316a3003fb71415234b00ec654804032d95c1063c418f3063d4183f148424196db52a07b6ff16c1001b2c06c981af806c9c18af17c1642f70677fc142b0be86cc1bc006bdc1b2606c94417b16216316417a53e064c0006ae41b3006bd81b2506b941b2406bdc3bc19ea0c5e85881849acf161163068dcddc18b7063f09f018fa063e436a1060117853c064bc192e065801a3d001b2d06c8c1abf06bd01b2c06cb81aee06c881af506adc5e0581f2693418b5063e81fd2cc1a3b0ed13f7655bc4f94a64f25a31b21f3273141b018f8066a61365ce81062e019aa063d4193e3dbec19a3068ef65bb16c1067985e4785d2594a81001aff06c8c1af106ca818a74e406acc1afe06c901af0066adb26517413b5b84f54a257f3f926f4ab067b83a44f02f42f8cb41aae06ab09cc1a6a069ac90f738b28d062f8bbc19e4064ec19e931f068e08b419e50662018a9063dbaec5b05d52e8ac174ba52a0419a9063800299500134372952010638b294842410638c006bc01aea06be01b2306ab01ae306bd81afd066901af706ba54068a8187b16d13413513636a068956c53b91ec187823e876dc2b049ac1a620698d5dc99e13658e81064c81a2f6af0e00b40b532406a941aa30d96438041a7c0ed062d003b149413ee85d964a0419bd87d964a0419b71f606e2c197f062d950e486c100b654004365952016a40dcb5480418b61b5062e32e548241cb5210905d2a54a81a96b52b076a7b16c1060dc006b99d6a59281ba754290418a4674001ae5065c41ab6061b41ae306adc1ae406ba81aa306bc01a7906af42bc4e8484488346c2fe068f56171060904060c8f2b515ee8ae0d57e392ed1a02061bc18a3674330432436068c01a74068c41a720b6068fcefd5959901a3c07e069b019fe6bf575001abe06ac41ae4065c0186c06ad52a41ab606b8c1ae906a881aef069e01a771390ae0a2545c001d94c812fc0da965804c0ff2b200dca2505ed8ad0957a4b74bb07c00ec325043f118c900ca96705eed1981a37ba6dc2b076ebb0ac1dbaec3b042e61dae8ac12a53a1068981a6a0689c1a680ac068d4ed54ed8e81a32074067d32990c64156a6e7001abe06ae11f818612b72ee2b0061dc1863001a7406aa5be95c51b92b8006adc183f069ac1aa2069cc1abc06aa01a7506b801ab606aa41aaf47c21fd8182443e7ec7fb068bd30a112c0f30f40f50097623040258850106285fe09e8ce01a287f767785dc63a053d84a01a636f656d069852a8bf01a2e4a385d973a04365d5201061881a295fd06b0d97108048f01a3807826d07907a001aa106ac01aa206ae41a6e4377e5068a04943b03b43b84ed108187c062954d0cac006a801aaf069e81aa1069b41aae06ad01aba40d1819fa067edce5ce10d9f901a272c1e44903ac3b03b4ab54060a8192d533066992d043211b83fc066fcb94e94e98036a1501068f4b8e152486c13a737d 0x419e20ed070e01c2b00cb6430403b6e9412e446e067887f41ab67ef06bddf9c1afb06cb00070903a01bf70f4070c41c605fc070cc1beb0eb070a41c260f0070d81c2807606b914d82a0b859e19e53dc1abf49bbb718842410f50bc00fca6506e5ff1ac12a842b27d065d81abe27e78a8dd76d8e8187db62a061f6d8e8184db62a04e0689c1aa73c19e054db62a043101afb06be81b3406ccc1af9a8dc64a041aee464003981c2c070c81bfe06ff0614706cb01ab606cac1ab406d9d2a01b244600038c3941bfd070ac1962643b62b0419ad1a606bc01b2f06bd598ea36d928106ba918000e20db6438041aac00b642504006fcc1bba070bc2f41bf5070981bf7070941c2b66806506acc1dc1b6806b9d2886081b274b52a027a06a941aaa06c901b25001bf20b606f941bbf070942f01c2906fdc1bb906fd01be306fd81c2406fc17a819ad070b81c230b906406ac81aad791880365d40100ed754043b550e016692f72f106d911f825cc8201b73c62b04036dcc8100ed734043b4c420106af92f4fcc18f263e2a74fc06be41b81ae93c1aa40d5320806176dce8157100d5317054a1d36dce8100d8512041afd0619d7f4e669203b610e0184db72a041afa008421206a36e52816e608bb0fac197e06b95e8d0a50a91b8006ff02a81bf206ef81b3546f27d062c51b818a806ba90a6ea318ac14270108b63b5d28106bb54c4006fcd6d01bf806eb42a41ba906f841be006fb81bba06aec1ab06302be2792e4853962b054e5d0a8106cc41b6506bc94e5c868163bcb72109058f1536dca8106ad2176e528106da02c8fe80069d01b7c07f06f9c1bb706ca81a75069c01a764380953208042069ec3001bef06f941be662806b9c9801a6f23a069c0006fa41b7906f941be406fb96a8196d2244a53bb062e8032a5dc12b326e069c4ae41a7b069dcad81a7a623a9db75a04aec9bcee8fe0196d069e0006f981d01baf07307b06ecc1be25a706fac1bad06f84196a4cadc19ef435321a0557a8063eddd9d4ed8ac1381a2aa654319071950c6412ee7299681cb9f65b07b73d96c13b1062c072aa067ac1a6522f2b3fedc61904f80ec550f186c1b75c61b041962439751a041aa87323ec6282636eaa9dc54a04006ecc1b7506e9c1ba206406da41ba006606e57a07206e981bb40fd950c6414c7066e852019fe069e52cc3729066addedda460e7068e819eb067bc1d01801d5a0e966b7665f8001881941bb706c06e801bb106dec1901b7306d9c1ba207006ecc1bad06e915e01bb206df92c802150c41727068a5de43725520176600432140550ed8ac10e22a4066f018e9543861b0419b4005432504285000c9651042843719520126afec621907fb7182417697245ed00c9603041a6b439652a050e548681069aedd484241f652109042e50e5d4a81edbf65b07b7d9528143db52a0419b00610ed43080419b67d3a4006df958db06dbc1a2a06da7fb7196411bfb6d9641edbfc6b0402e59441631067a019a80679c1a201ee97b654a0419a3001a24441b6906df41b6306ddc36d9520100b65250419a459d36d8a81068e86e419e80819e2067ec7a419e9065fc006dcc1b79068801b6506cfc19bf00976500419bc067e019f91671e7065f400c1b380098611040181b7506dbc1ab100506de81b795ac00606dcc1b6d06ae8018453900906cf57dc0201b3c06aac01c1b3753500606cd94cc0141b3906d81bbc0101b3806db01a6000306cdc1b71876210904006dbc1b6406be01b3e06cd81b3c06d8c1b69067c01b355291b91a11a01a212e1221230a02b8069d8aa81aaf3b600d8763041b4dc41aaf06bc81af00615d4e5398e13b07206489d068a018b12819f01403f259411661b12b106680197e069ec19260ed74380560735c1929064ac1d9874db52a059001b6a06cc01b3f067ac1b6406cf81b2a06bcc1b311819ec07b2b306aa81aab284dd97e47f433d74d1b417b17c17d069c4ec48fc40648ff1950e41065e8abc197cba8c65b04ab0dc8006cf01b3b06d841b2d)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x41d3506dfc0074d1d900074cc190c4201001d31073940074c01b2c001d2f06ce40074b5cc80074b01d3b378001d2beda2109040074a41d37733001d2816d001d27ca72109040074947c41a3a001d241f0ed62109040074887b9fa00074847b41ca5001d201ec0af001cff1ebca62109040073f48d00073f2a5484241001cfa0739e61484241001cf80af001cf71a3001cf6c652109040073d299484241001cf20052105040073c0014840c1001cee33f001ced2f3001cec072ee61084241001cea62c001ce9068cc0073a01a79001ce70ba001ce6339001ce595421090400738c1b3c001ce25401a1073d1ad41ce8073bc1cbb073c01cea1ad073841ca4069e01ca33e50ba06c9c1b2b06ed84bc1b7d4210718c1a6800edb770478c1aaa0b706e9818ba73606b1671364f5edcfa6b0459c1b81be306cc81b6f7bf641a78201c2b09dace067001ce7072f81c7e072841cb8073b21d318ac1070fdef41a6416506f8433360d87518041913f1fc018d3d01a700619418e973c001ce4073a41cbb073a85ec1cb5072f01ce8070f5eec1a6216306efcfe9cec35fd3d0461f710a813f10708c1bb753a060a818e3071853fd5d81878001cba071f1cdc1862067f41a2c001ca71a1071ec5e01cbf073841a6f072e41cf2073981cb8072c81ce5069c42c41a3f16006ef03b5c86010ae06bf41b211a612506dcc1c39061f01b6c4e25e5064776070841abd1ae00d8727054d90b4036a088172d1c1bae06ea418bc74db92a05cd1af83ec3b614601093e0187906dfc187106dc40172072c81ce0071d41cbb072b02ac1c34069f04801b6e06be0fc81b78062b01b2506d89ec81afc1a100eda7704e0ea743804016f071f81c72072e01a66072bc1cbe072f41cb0072a41a680a8070c41a790fd06dac1af53ef06dd418a913706c881b3f7af5bd0042103057c01ba0421c60b054edcf64b04187b75dc42a072e5042413e1753941b041c30061060d818c206ebd3b839d3b40072bc1cb507f061b81b76061981b69001ca167b071a459c1ca800a642504196a4a74ac0639018e27af06de83add4e0107206e891c01c2c001cad072ac1cb3068ec1ca41a773007b069b81a3d1d3a2e9f192c106d901b617ee1ec75a942a07fb6a5a4106dcdd36a4a8187da94a041b73001cab14206dc9fb818a77a8060f00165166072aa9d2d8ac174a962a0418387a5001c7a5bc7c0070f01c3b16116266d072981a302f25b706e8e1ee98a815af87a962a052dd1e01835068c1e840072941c65071f41c70072bc4d81c77071d01c38070e41c7f072901caa162071d99a81a2d1380728c1bc1bf80e406cc81c2800c9875041b01abb06afd68c5e0a2ceb0c06dc81bfc070a4d070b4e6a73c906bedecc021d0d812374b306f8142ed062a7b7f262814b316179ce7e988424156a473068ac26fe7e9061eddf01830001c344a900eda840402a1d40100da85504006ca01ca1071ec1c6e12d070f01c300719c1ca6136139071b41a2406606fbc2ec1b2975dc64a043b5d4a019752109055e0e841b6706fc402150d8185dc64a043614860106ab41ab113606c901aee873962b05672c74dc62a05cf718a810ed73080401d0c0812c19fb18506cd819f62a9f71928100a8732043b69ce01001c3e070e0f5a05034be47c06dc00071b019f4070f41c770ff067d8e1606e9141b3157f092841b7c06d8c1aea4f9001c70071a81c3c070dbf2e58241cb9f64b041b2c060a40071881c600719900688dea51dc18627637f7001c3262c06fe81c66071b037190e012018fb43843d101b2b475061cf2e7e9ac1fa64309040071a01c6106fd81c343b05761d0801869065cf2a7d92c1fca960904197e06c900070e81c380f9070c419e8625070f81bf3071ac37190a010fe00fcb65043911b43a81b7906c8d2c299084241111c8ab05f020679d0bd0d0fe890618c192e001c2d06cc01aee06bfc36a50a01001c325ff 0x1001fa507e90850c4281001fb14a50019757b4001fad062e0007eb00372e881001f7707184007d941974001f6407ae4007e9c1b38001f6406fa8007e8c1be8001d2e632001d2d0fca988040074ac3b2a6201001d29071d80074a01d2a001f7d06cb4007da41cac001f68079a8007d9c1a3a001f7a66a001f795b9001f3500d987604007e8419b5001f7606590007db4ce0007db00372d841001f72768001936763001f6a42f001f3700dc96604007dc81f6c067d0007d992b8007dc1ae0007da81f60fedc76904007db0192d63d00192c7f9001f6f067c8007dbbfae5da41001f6c07d897b4007dad8e8007da81e32001f6b428001f6a3fd001f6900d876104007d9c1eeffcb876904007d941ce6001f64731001f63079a0007d881cba001f36fedca5904007cc8372e9601001efd00db95604007cbc032e5541001ee86e7001f2b06ccc007ba803661441001f2806980007bd01e7c001ebc572001ebb00d875404007ae40361d401001eb700b875004007ad41c6e001eb4063a0007acc1e33001eb20688c007ac4a80007bf0e80006380e80007bc8032d94c10018bd673001ef1fec965904007be81ef4fcb965904007be002e594c1001efa009765704007bbd3bc007bb0372e9201001ea600db84204007ba01af1001eb1060c4007acc1cff001ee75610018ab4f2001ebd2ad0018a97ab001ebd065d4007af01c7d001ee607b813b0007b953a8007ba01ebe06484007ba41e71078ac007a94cb4007a9c1a71001e75078880079e802615041001eb7075800079ac1a36001e6a077a40079a41cbb001e6806ab400799c021d5081001eb607ac01d29001d3c0076542040079e41d3400d801bfb001eaa0dcb538040079d418f1001e63077b40078f01bfe001e3b0e87538040078e57ac0078e01db6001e37067e00078d81c34001e3536f001e6b067ec0078e41d7b00cc802d90d4100cbc02590d41001e2e0749c0074941d27001e6306fc00078fc37254a01001e60069800079cff2e54a41001e2c074b80078d402614841001e6e071880078881965001e21075f80079b14bc03242f600c9002594801001e33068a0007998187f00bfc9800079a81e64077c802ff0076425040077d81a73001ced4e2001e3f071a402f6065ac02f50768002f4066bc0077c021d4ca0100bc40194c9c100bbc1b6e00bb80190c801001e20631001e2c00cb6130402e30da96180402bf0ed8618040077e41874001de10a87518040078c01e2acb96519040077d036e50601001de1069e00078ac1e25cb964190402b500964150402b300964100402b20076415040077f41bae00ad599402b400a6315040077e4ec002b106ea000778c1a3500ad1fac0076a81c77001ca106efc02b100642120402af72b001dbe0873218040076f0214c8601001dba0053212040076e0014c8401001db60843218040076d08e00076cd9f8007797fb72824101ea3fb6d824101e99ab80076e81861001de4076f85d800778c02e580c1001de000b76030400778c1db97fb001dbe076e01c24001db8fedc409040076dbb729024101de59f00076e01db2072c80075995cc0076c0b940075901be800990019481c1001d7c06f800075ec2a0c8201001d790d73208040075dc6a00075d81bfe001d751e0001d74070b00075cc014c8081001d7106eb80075c01d0c8201001d6e071dc0075b4010c8101001d7cedca1090402307ba008bffad84241008b4029840c1001d74cb951090400749c1ab7001d64062e000758c360c4201001d61424001d600d73108040074f818e0001d3d06d880074f018b5001d3b0d53108040074e56d40074e01cbe001d37069e80074d9ebc0) (cond (Nat.blt j 13) 0x10a0f0ffc03285b836162d37633e3b10a3bc33f93a187dc63a0519c283a0a1c858d0ec03f92e437575dc62a041cbc063cc3b5d420132b32a1272313254a50ba181e8bf040828e106bd132b2001e4bec9a46c87fca9649049a510019faa85b93b0403263203254330819f62be1b60a3fc8c44d81d04ad0b803270b12300a3f8007e1ac23b069c0067577b019d19c81a3e019d01a3e019c99c01a61019c59bc1a65019b81a68019e41a7f019e01af3019d42829019cc28a9001b7d066bc006df18f400a6ec1c6e0029ba0a6d32e7f1ac10029b7eb7fc6b0400a6e95f8006dd7b6fe9ac10029a8ec9fa6b0400a6c429ab5680029abdcaec6b04006dbb6ebb1ac10029b006dd800a6bc28fa0029aea97ec6b0400a6b81c230029ada87ec6b0400a6ac19f20029aa066cc00a69c297d068f800a6a02930079b800a5ed784006d836eb996c1001b3edb7e65b0400a5f02976b96ca5b0400a5d01fa50029797a2001b38068fc00a5f419a00029760a5c1dc000a5bc283c0029220a2b000a5b4282500296c07f8400a5c4296b07efc00a5a819e7002969066e805fda97b63b0405fb073b005fa0678005f9074b405f80a3de1d2d8ec1017d9d52d8ec1017cc296a06d8405f20a3f428ba017c428e0001b22dbae62b0400a4eae5728ac1002938b94ca2b0400a4dae4f28ac100293407fd800a39c282f00293206ddc00a4c41ba300293007d9400a3b828a100292e06c9c05e7a97b62b0405e5068d005e4a95b62b0405e2a85b62b0405e0072e805bfa94b62b0405bd0699005bc479016ec28b5874b62b0405b9a54b62b0405b7070d405b6a93b62b0405b4072ac05b306cb805b2953b62b0405b0a43b62b0405af0a3fc1cb2016b828b206d8405ad072a405ac753962b0405ab543762b0400a3b6e4f286c10028ebb97c61b0400a3a41b33015e828a7854961b040578754961b0405760a28c282a015d41fb2015d028a306788057307bf40572072a0057207bb400a39028beb96ca0b0400a2b95e9887282c10028e00a2eae5b102c10028aa576621c40b0400a2a01d230028a7521a60b0400a29419a30028a4570621a50b0400a2895b8197b0028a107e9400a2801ef300287f07dc400a1f81fe200287d07bd400a1f01f2b0028a66f3001e31edfa98a0400a28c1b31002871063dc00a2c21ffb5a810028ae87eca6a0400a2b1ebc00a1a2a3725681002869a8db95a0400a1eee729d6810028794be002864071dc00a18dea000a1881ae70028614ae002874b9ca54a0400a1cae71d528100287073000282387ba94a0400a0841c7b002877879654a0404ffd7eb63a0400a0d01be500283306f9800a0c9d76e4e8100283006abc00a0bdeb800a0b9536e4e81013d4186c013d10c004f385db63a0404f142b013c2136d8e81013b58ac04ec06e8404eb07ad804ea079d4007fd9ea4007fd41e2400283e077a0007fc41fad001ffd75db92a0404e93ff013a2176d8a8101399d76d8a81013912dc00a0a6e7294a810028276a1002826b9c742a0400a0919f0007edcdf8007eda1ee90a81012ecdf004ba07bc804b906d8c04b884a962a0404b6373012d552a58a81001fbb839752a04007ede12594a81001fb306488007ec81ef4001e7f0788404a383a961a04007eb81c3f001faf070fc007ec01cf6001fad849521a04007eb60e548681001fa7067b8007ed41cff001fb407e9e124c8681001fb2749321a04007ec1524c8681001fae06db00079b10dd94681001fab067b4007eb81abc001fad219540a04007ea41a30001fa8549320a04007ea01e63217650a04007e981eb3001fa607e9419a4 (cond (Nat.blt j 14) 0x153f0a3d0038b90cc8ed0380ff4eb4db1590c47f0759475ec4213eb5ad1630cefc1cf113700eda74054d47ec6c81ff80a6b85c800be56233036a3b2291f41d635ea3fb14ffcfa56ac5850b52d078ccdcd9839d590eacb88c98cac7b57acccc7ec2937117f4185cec1b3b1343225342f31b15e60a4e01e2b85a743a07f2dd0a41065d41aa600cb47a82ed4fcd9cebc747a0758179cfe0025d48413fb3e55a713d3b34290e35602be3223273251f90a4e05f12f4fd41d3507ea0ad86b9d7298a810759c28f013d52b2fc2fd2262ee5285e11aa0dca748069d718ac184a753a041e2f066e4196f00c9cef0dd52ad5851f46ec0214c9413f43e60ed4e25630a2d4006b52752652552a0a63ec4303ea1240a181336d0b80b14a53755395374aa23342b42e14c94cb0e80cfcdf8a8c68419e11373b22f73311e22e85bb0dba74807f2e9da412bd6c19b45a60ea7548044f91bd4fc6d83a4fc000675213cda4dc48bc2b54cd09894a14a85251255262fc3442e90e60ef12f0f920bc88b92f0b8c01d4c9c16633211b684db73a042a932e227b27327532113152b12f58790a0a5dcc88c400281913f8c36636e22c0aa5304231909d1f928c2c54c93fc3f548c283907f2ae2f93e93793381bb1b127c17a5b913007de931fd547e81ba148ca5094346b53b1b23ec009532504189c2ee0a3d0afcb801842a000a852e0af530074e08b4bb949cafc1f7e84a921a0428ec0060604fa20d88da88a02994b0ffc03194d414794a04fd0fd2f42e10e707be449c3c402a5d5010a9752804ab828b80a1901bbe1ad52307de52b41d77322129127386f0036a1cc10a5b8be431c00d1d51f028549db4f90f937d2f02e13eb3a23391ab0f60fa0a5b4cb8cbc297f123069a028b619486176dca810194f70f737b2a30740054214053c8b8450f7277007542504cacbc51e818a73f407bc469c283e2a807dcc33350a5a48943b6152011a90698c288297a522002ccbe819a0069980513cd3b87d43610420126927d06dc0af0de8de43b5d52010b02221f247f4393f319084ee80254844117f4f646f0709042ae08bd8292107db48c002a406986a12e4ec1065e8016c4662aa27f0732e05ea004c51e4c2b82a91c8cccd460caa8afc1cbf2a59641002065d87c438c286827f00cc81a3bfeda9590428663f40030a1a89e41f64065ccbb41a39013f93fc2a030ba953804286827707d8819712eb068dc0a9dc65a072a7d96c127a068068d0a8028b4005f8694ba53f02a08a0063c3a45e73362f5064b84f1af4633c3390b052e3a900a975507ea5d5241975a64b053c05c9094bce5d698ac1073a93ad4901a87bddd028be01788cc44ddae18dcdfcbc0498dac9a4b13c4e84342a92a4063062278207b81849e4718508f84287d1e542800184ec948428e10a2f01fb8772ba9fc6b04bbfb7eea28100bd82bc2b92bd1b84c42879063f0ebc18fb00bdc28ea06898bcce9c5b41ce4067f0eb93f5eac1f78004d90b89c9388a8c03f2a541689c84e50e9b262709f56ecba4d918c0de4d850fcfb108034eb1e5063e44b92b06cd5f022f50a3a01a242f116b067e86c5299dbc19fe23d0a4ac788ba85a15c01f83893d400ab1b92680a1b003fa3a21651b0 0x4deaa76dd281078c47b51fc21ba2e9069b46a85fd08c05bb57c33e106a5dec037d4b03e53bc0670ba84280438c29261a75b9fc6510904cec03b20b30a6067fc644015084012304640a6f429320a6f94b88d11d95c9be51ad0c4fc0df402e5cd812362347e65b54744730b7272070e03b0f8024a32690ee3780a0dc29eb2e100e52c2324745705f652a0a31fe5660ee0f90f33a83fb3a50a6affb6596413753760a5884f97c03dc028c52a23047256e0ae0a1067e8eb44e024673ec0a5e48c429f50a78c29a74b34610a4ec018eb04dc293b6232d49c2b54e802e5d1c12664a50db752804ecc02e5d5c1063d1ca7f19042410a3d86817f829ba27f0658cfd0013252910652422a46c5a44f64ed539641a041ebf4e5464460726006543304327c1a03f10a6dc19600035212274695655394e64a71a02614fa4b54a25f7543c62b051d92a9c8d0e90f429370028c1d819ef3a24f406a0680a5b029b80653e23abfed76490425538d0a45e13dc296a4233fa5a316a12006fc9d3b013100e802841d019ed4f20680660a5a836dd42010a6d59c423be32d2231b65a127f001fc1c819eb4f00660640a5a0df829fba8db75a059bc1ffe4f00a4c929ffb5d4a4100db75604ccc594df85b86b85e0dc54ecd89b8dba14f9bf45ccb14fd4ce81af733d068c5c805f81e205a05611b02231ec4390a5ec3b690e016f36f56e000da54104493b7f2d681074b4297900cfd3a8292c3a70a5ccdf81ffe077f0297e0a6a54ea5ca810a3a06ac48437294e0157a42100eb9540429a500cba57047e83ad50e010a5cc032d1210ba972804dd8033707fd8dda12a5ca8101036d06e061066e92fd54c293707fb9190b84688fe435760f31761770a33ac07f1a057e549721a0404d14621a04290a6cc1b0e3ab37425691f066e0dacc893b07c1af083a606decd8860f600743210428eb6b20a5dc7c0fa8fa45f4db0256c77a6e607c57b0113c5f0cc4c06a7419b63696b65ef2e82e117f57a4316bb06fb1af029b4a8ec94a043aa0860121af0336e1a632600cb893a63660676819b34b838c0a4c0297c072acae41e2e13e3a52281ea568083ad7dc297217c2360190a68c1ae237506b8401e942d30a43b1793f01eb0a6b019473a436ded7fa6b055f12d573632fb12e0a7c84f029a733942232a0c28f22b60a5bc4ec1af05b23a2225eb7f64b057d0ca839c29a006afcdc81abe010801895066b8d843b028e20a6b1ad0296ea8db74a041d791e63e06b53660f032836737406af002ea144106af0018446848d981ab637f3e817263006ed029ed2f13fd3eb4f327316700c6435055984d8788361d0a0106f9509439c1be40a680036c3dc1e65724be33306298c882c8d940369d8c10ea4723cc881ab6063c0da8fd42b42b0035a2f13a132a3eb3a33a22f6072fc29b6076f845703310eb062903abb7f25e813624701f606ac03bcf88ee0ddc35d90a011610a8850e95802b06f46a829b900fa0c9d72819a333616b3f408aa8353f13f1603e33750a7945a41aae0a3f01b159c1a003264ea0b84250a3ecef8ba001b954bac1cf824c94297c0c600a9742048884ac5a4dc96cc01930bd5a10a5f3b5fd92c112a00d8741041aa86a10002a1d1811b33f72ff3c2065eccb81ffa0a5e468429720a6c01aa61b467f3ae6a0161))) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x428e90028c280f429656c54e050e5063d53dd66647e90a8fd0b48a56c81a6c1fc4267e30a7d19d88850807d02a3a069d99e53a17fc44274601fe4952e98a81068d19c0a00a7325054cc1c376200a8b5ab9bc02a6e06d84007f0a20a007d5fc596b94d40365d4815ae069a14dc88c2aaf0a4880369d581063c13c9163f7e40da5438042a34069c138802ea5dc12a50dca81b2363a5fb0a8a1aa41db653985d974a042a6827f3a446b0a3c90f828bf001e81e41f06416a429eb66d0698c7e0fdc7ad4c87f82aaa5a852f063b13b82a31420081a2c2700a2fc28f137d37e072b01c741fb071dc007b4be4223e86665ea1673a9071d9a9b63add28100742120402dd0941001d41dc1d0b5a452d1f9201c780aa9568d4a818e74e90a8b01a3e4ba7a200d8434047d589d1c5c8821ef14fbc9b09d01ca6072e0f8da85794e900073256881a3c19e807d11c1c853e16854a018e54e70a8a87e59a52e25ee98a8184ba62a041a23072d4f819f9788e84006f43c3f40dba838050c8e8428b40a398006d06e070115f429bf661068dc7b0fac6fd4987c82a7e1f057c523063807d1990abd8cc6c08cc8c0ed12dc3aa15201531061bc1ae0d8eb75a05be81c382673701e73e70a38cfc028b042f001b56d5690b88aa94853b18915c471fa66a535081997b57c4ce8186d6325b606af8580ee07b0e818fc8e8006b06a067187e59a54d12d92e983e51f06605311e71d8f818ffb1946412383b637e0a7ac18d5982ea1060142b5743ec3674252e00a8c03068b0eb18a612994e8106b911cc00660671e363a068c41f21068cc1a350019818819533e057c5af2bc06a1eb3ee4783330a7c8d5e74281e23e96394220d99019e778dd8bf0eb01a2957108d90af42a2d0a6881a2c0a8b800650640661e1076a819e45760019018018d6b4ae913be57a0680a7c1098f9d080a3315e57e44e72c780025d490157b2a14e35fb568068cd2f07a129cbd481a96740ba74280548c029d5041081c732b93af33c695b000607c7d41a34068bbfb295241feca60905d52982c12aa3a433656801d61b71694ac893b65720600a7a0ff8efcfe02e9d4a010d97528046d98b4c9d6edee92f48ad78c85fa3b30a9a46fd8bd5a4194d068a4019509c1fe654190538529cba18d769f996c1543a62b0429fd20b90aecaf65b04a0688c1ef007bbc04d2515a95f4aa9856c3bc3d7d16d4e1b062700fec65056f0a4657b333d4b65aa224066e4032dd4c1210ecb92a2d94e814fafe6531904aa18b46e81c62ec7f65b051b429e407cad3c198029f60d9421804296ad9ec74a0429f5743c61b0402ca3069d7f98a419ac0ccecb84dc419e15360a59c29f2066a8a88ca402892c55ab106997f47e0ec91d46e11e58a3fb194241339375009721204cf54cd6f019be0a59029ef0669c9fcc98053d57027d2c19f94721b5476625337067a538c18fd0a7b8018753e2644a65be52b53c56f27c292ec998bcc7917acdd86d01aa00a8b1890cc95c0dc8ce87d17e46886981827069e000cfc400cee80101ca3003076f4008df000bc6989035f20a13b34f64b60a4c975109049d4fe55a00618894d02e82b41a263b94e334923846c0a794293a0a79885671a31ec1b62743af4b44b3007532504dfcf841a0192310ddc1b34 0x5bf52c539765798ec12e000953130654f186c1060f13d95b0cf9a541c7c06ddcf91b94da02ae00a80a35939d2a138599d52e9ca81370004898a5bd9b81afdeb8ef8af0d8cbd55a899118c01211220fe2403b65d4127d0ef6f063207998ad01ab5d74e62b05aa5899bcca95bd55a4ad55e434f53ad2f143a079c5af5afa175d0e813ba07a94988ce0af12edac11e52882a33003f83f43e83fc527a62f0798d59cacd5ddbc4bb1a9c2cca8dbcd29d2edeac1cfa082af32f84784e04a14ba2626bc33c060d55e01ca5003f03ec3f98b81e625662b257632c079b4b85bc024e60acac1e713a9079b8bb800fb0fd6e033c5a06a06a55eb6ef073f81afe073d899000f947e4e62650abd000f90f80fb27f6ef4a34b753e4a247f59bb5a8cba0cc41aab4686e6074b0ab418c19c9802903b4bad5f462be32906a6be079a835508601073d4ce41c7f078d357b25281074f82b260fed538041d3a4e053d971a041cf86b406823a470163003d03d83cc3c515396e82e306a9918c1d272a8788ed7ecab42a98896a4196627a6ea53d0ab8447a20d8543804021509813366b2078ac1de24bc073acbb51b45812bc1c7a003c43cc3b8e6e50a75ff5a65d82e253918547a2e006a8daf97e0aa82a774770731330658d1ed2bc71bf065881b640aca99c018f31316b20ac84cd76bb256810aab01d02aad54a972a04bcd59d2fd2c91cd2b18c94ee9ca8133b003b43bca5326e12bc069fd0f01d202a15c8d028d7ed689350af94d49cd9dc747306f12f064fdb8d6d11dd2ac65360aae81cb9072c81b255318ac177a6aa0aaa363b2568153ba61a04cb81b3d6ab84db53a0400e80ea26e159c8032984c10dba618051bdae8ad41a786b352b435073e49e9007122d00ca643051adaed1bd28d606e948a9581a90c9000e10e626a6ba46e26223d4670609094a123f073069d9ac8506e5a1482e252e9ca810d4b12e4aa01ce06a8d8eb94a04c8c1d26567072003802f838c99dadc623c070069cc206b57e06a916a1d63d46b23a46406085abc1851f91bc9942af10a591b4670775ef576063123064cc1cad22576f0aab9606006cd02a7d64bd57f005252666b6148ec1bc1a7242f63146a23946306081ab81d97b95d461e56e98a815395fd226249ce5ee992816eb643a72b0493ae5f2001c97a95c40365d5010d95218053fd0f8acce2b000da973041a6b0da95380509d8a451ff0d97428049aea5ed92c16e353c539642a04e997a800b30b643d43820aa81a666a147742f4a4233391888e02ae42c8d81a97895a4192643a795c5f00d97440429cac430aa8019cadcab89c577616322f720af59d01b2684da53a0400b327685db74a059d41cad2f1d8ea94a041cb2073cea12dcac1002bc2b10c52198a4ad90ec8c42abd1c18d6ed5893c828f20a490ec0322ed8ec65a041cbe73a3fb3b05fd072942aa607bc09c44b41cf16711f32ed073c01caf2ac002a02a82b50e48bc2abb0615b95600a3c02922176bb196810a4b418fc069f53bc1afd0729e1369ce810728c1b3066a6676282ed0a8b82a35356a4ec8296d0a9d87c1ad82a7723d002a829d0d88b02ab8796d94f56b898d98428ed3730a3fc00a70a90a6756d54f090fed758056d48b19f15b41a6f53e22422a4230aad845ac97ba63a058f98ed8fc880dc0cf818f84290a3f18c2a5ed86c1) (cond (Nat.blt j 18) 0x4409ea81ded3a907ccc1dee070a57b91d867773f80a1c81ba10d7894e801b20601b76323620dab98ddcc98d02a38336070a17b453305390828712734f93be77612d00ed52f14e42af8006cdea50910d3fb29424101e6780a38c1c2e0ade9dc93d4006063272d19e8c4005421305f85ef83f1952013667ad0acd82afe4266f901a7437a162f72a0adfd9c19bd8802afd08ca028be7bb0acd5bf8d81099ed5aed707ea9bf508005c6a5c62e72966f5ff0abf19b827a00a8bc1bb3530242b346fd4256ba3a94b15310acac0746ad66d8b5ca01de2314bc02ea5cc1082b326fb5ec5eb2f407c9d9b41bb15fd0abe908dae0e9d2bd4bc2b2901564a52d7b20da842805eed8a9c95081bcc2af86610abe456fa66a005410105eddee57bc1bab19cd948836e90a0142a951a042b3d0111a23dec598998d4a1899c842b760ace81bac06eac19e10a28d4a41ba20ace42b7b73a942a04fe40bac654a041ba54fc00d41af9889bf42b724f853918fe1eb9eb5eb1baccc42af00abc446ae7a10db8c297e3f63f563c62f4333367b2739542a04006edc28af7b066000b9001d509811828ad3ec6bf0082d3cd4d17f5be02b6d0ac8c031908016eb33232d00a964304032908c11b25b86235eb0aba0fc5a981f7575ba42a04fa9b9c0085e02ba60071743f30064fb00556e0045ae0035e700263f005c05bd3e16d0bd44959f58901dcbb1d8c03fb18c167548a33f32807ebd29dbb08e1c8c300fc64705de1dd02af906bc8016916d16c40acc4881d0ba5d80833d0095212059dd1a1291c819e58801fac2356723256e90b24f40abc4bc7b1fd92c1d9ec75a05d4f18ac106bbd38d4ad3b14941b3c22106cdc4b3b2bd92c13b775ca42a04016616524ab01b4b899b0bf83ed6a96fc1b360c2b7e09c8db902aea061f01eab2f900594590584553a201b0b859acbf5b804cdcd1ce0ba9ce98ac1d29073e0a953a0016416316006b2e066a2fc5bd06cd03e59c57e18e45114e472aa6bf1327337373322e97395a885dc62a051c41d2e2f607aa371908641075d02ae6471112c1bfd1d41cf507ba13949d4016116216010a9c1a0af599cbe5af1cd13ac3d99b97d56954e1fb81d3d0a746f3312f4075d18d81d7307398025d4481517640a04013e13f13c13a0652ba73132c0f32e37334e67569845357eb0d85418041a828ccb56911f46b4dfccbdca5bf0fec1e2c526074d6a16dcac14b60624f80738c013b13a13c682b275a30622b76e44e44f864800ba85704cf4262f5b35a107a91637306f06eb0fe5be8df01ea80bd3bd06a0ada401394e10ee6660602b572c0aaf94b0ca42af546f4716eda8b543a04300a8434041bb13776fc00bd2a2dd52816f5378004d04cc4d44c1b2b063a2ec6af0e96621227230a2bcae5af41b5aa04b1c9d9857a12b92b42b63356b4c901f7446a0abad8c12dd3c0af02e948601da5e62b04711bc8ffe12e9ce810a2a69cf18ac13b7004b84bcad162ab6b80680fd6fe7220e463c062b16c8dc950e986c106ebcef079b29798ac106bec012c12b1280e14caa1bfcbf01c8ac5c856d42bc1b24a54c62b04ecb67b29681feca7690401271281291244a10acdd288f2a40f66f75ec6fb2f66b162e0bd6355bc2ad (cond (Nat.blt j 19) 0x10050734f800406d4f6006060a4018194398287a00506342a0052367e000423573c0032342230020609c00650612347c3808c438578096f885ec63a041aa10e85208041e2d3b109d8028247a13e36018385a65a83ab5e937857f079894c14c528de800708b0185b0be23122e0ba0625bd19bd41a7f078b0ec108b57b18e810fed548053b9fc91bc1fe043c0aac028e93661a8d7ec63a05e9803b188816ea6e90b0bc286f0a4a0d3e00aa89698b622061f41839063cc1de14e15af07788022a0b70b922c5c2d48a5e0b8756e1ff5cddfc870a99c63f01a57ef073a51b140789ceac1fbd439116b924fb07ff8286e6b00aa842a7c0a49c3aea16010a9f1690ddc20619494273c1dbc733001835063c005da2272290b42260b6502d440a990fb5fb11a56d5cd1fbc1ce6441e243a807ee818b557d57f3a25e04bd36f0949c1876078e41ffb576778008988a02cc2d594c2d030a98cfb1fad1a16d1ccdfb81ce5401e233a707ee50d5eac036dd4811a07ee7fb4785bd5a8069a1dccee13d81ff92018331c5002c02c970af2264117317ed0c18b00738c1dfd3ea4f03e26710a9ed5fce941c770684e4cba932904fc169c1a6637e4a60a081fe402220b1224582c0884f5588dcbdfa9fd56c19ccf9df9de9d190c621077fc5f4e8c1fb543125cd1cc8183e0d7421805c95c85afc035d9101d7ec64a053c028630a3f190f28ac1079f403b28941d7eca6a05fc81ff93775a03fa0a9b81daf0a9bdc98dab5fae5281002a070c1fee3ad06088290237576a07fdd1b40307e1da95f4cb41e6c0afcd5a0fc41e2b007dc28daddad8182606094283c0a3d429290a9bd5ccdcc18e057c003287e0b10294ef1ef138418a44a54b37213ec85d943a041ef307bfc1ef5060c81fea0608c00c28d4c4011c88011e90021dc802158401debc019ea8015eb00141f4025d4c410030793fd00207842a001d81d41e41d07ad9b19ad9a19942bbb06fb1e891a1ee9a6fb6f90a391ba5a9c6142bb66f70a28c2aad56411ef4037188413690a8fc1de585da94a051d41bf53b256b068a8d891a81fe47bd001cc1d87907a170c015084816f30aec999ddf828e00aedd990edc2b6b473078b41de2001cc1c41d0791566677d0aed8fd0fa98cd9b82bac3c65680dee06cc97b47a50a58109909cdb42bad62c62b067b0ed428797e57bc43246e00ca9570469d59001e407106f0721159933f26310aea8d0aed0fa19b18f9185ecd991ded9855c0d8ccf403718981070d027a24234240aea98a428f37b746446b06891f88ea82876001c57e1989de41c2b63f070f5281ba1a9cfd9db5ed9da118c006f06c06e1e106b06a40fbd8b82ba7282bb13e566966177852263e3e619085e8047b3360070c8036a108184da93a052a82a34001a41b06f86e86f18f9dd53fdce42bae63b077ccebd1f01c2f077d01e247200ad89ba9ee90c7b27d96c16680019c6e06dc195df02ba33fd08287606f882a3d0abddeb8006406962172e3ba4e153e0c2a300da954804ec42b700a1b5edc01b73b853c7ab1b03a80adbc19f0006d81981846e01958e1dbd3e5ccd8cd8d42b266af3635e3 0x400837aa0036d90641161256828c9d81eaa0027d4c001032f50037c4882a81849d4ed8008181e1210a92743b80102703ce2715137dc0a44354a00a2d4296e426060cd7b19a01ef01d7997d57d0ecbfb2a5a4107085a421a075fb29281ba4c62b0690f186c107894021307e381dc3d81fc3e59349ad0819890bdfb91e978d0c93fc297885ba21a0428fa060d17b4037288c11018a50694346ed07aa250e98ac1d7ec94a04183c3bd001e43501c822c70f43fb63d5be0a5cc28f65e56b56b6061d01e340649cdc0018d0a78001520b1a0011c8400dc84009c84006d0ee26010923f143bddc028347b13f36a1061a01e780685b65b85f93a80e85af6a0079c95815852cdec00149846e80141bc1de400423f078e800c1b018ea)))))

theorem ok : empty (outer blk 20 700 21 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_case1Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H1]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 20 700 21 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v19 : CC8.value h 19 = h 0 1 3 := CC8.value_turn h 0 1 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2492 : CC8.value h 2492 = h 9 11 12 := CC8.value_turn h 9 11 12
    have v2493 : CC8.value h 2493 = h 9 11 13 := CC8.value_turn h 9 11 13
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · revert x0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1656]
      cases h 6 7 8 <;> decide
    · revert x1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1929]
      cases h 7 8 9 <;> decide
    · revert x2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1383]
      cases h 5 6 7 <;> decide
    · revert x3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2202]
      cases h 8 9 10 <;> decide
    · revert x4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2748, v3294]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert x5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
    · revert x6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1691]
      cases h 6 9 11 <;> decide
    · revert x7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564, v2492]
      cases h 9 11 12 <;> cases h 2 3 4 <;> decide
    · revert x8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2492]
      cases h 9 11 12 <;> decide
    · revert x9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 13 14 <;> decide
    · revert x10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18, v19]
      cases h 0 1 3 <;> cases h 0 1 2 <;> decide
    · revert x11
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v19]
      cases h 0 1 3 <;> decide
    · revert x12
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2493]
      cases h 9 11 13 <;> cases h 5 7 8 <;> decide
    · revert x12
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400]
      cases h 9 11 13 <;> cases h 5 7 8 <;> decide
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


-- Machine-checked case refutation. The case split (the parent reduction) is by `fastnormal1`. The checking
-- framework (CC8: premise codes, mask resolution, trie database, token stream) is copied unchanged from
-- the merged sibling proofs by `fastnormal1`; only the pins, the certificate blocks and the final
-- assembly differ. The certificate was found with CaDiCaL (LRAT output) and re-encoded as linear
-- resolution chains.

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,false)],[(3038,false)],[(19,false),(18,false)],[(19,true)],[(2493,false),(1400,false)],[(2493,true)]]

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
  (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x11fc23100c96470403195141203985cc010c8501143982e03a42e439ee1314ac11b11ea439621a042a5952011a9008848bc7ec7d48d08e08a920f200964220437250e0113916613a00c96270610e58ac116f0b1439652a04c17a0e0421650b0401fc0fd2281e61fd2211ec23622d2312241f21f41ee1fa22300fdba5043f82bae5f196c116370036e5d0112a0731720ad12b0ae0f80f200dba700403f69d0106412f13c512130553875962b0550be06a0fd75280551aa06a5a10e586c106d0a6b84c92b04d0dc9428043882a420b70ae0b60750b4073007847e07c82b21ea54a8187a954a072ea5824100b95250550e586c1421960b04036e55010770db543806d5324ac1007cc3a06e47b07f08847bc6f47a07b87e06dc4c03e03e43fc02e4c94100b9635042b45e83f80248414100962020401884041cb961090614e586c107451516d1251390760e3ba9c65b041c84a950b400c942504032509c150865082815001084041077cb94109041fe1ea5068107487a953a06ea7192c1cba9649054e590a817000b51e01791aa1e51e91a61bc1b51a41ee1bb0670fd0680690e5879310a041a43f82d83e43f5d46010780076536045981d8c4201853921b072e58c6411e1d258ec1074310805c00ec9450428036e50e01081981bc1941b44bc1ac1884d401791b517b1b11a31b01ba1be1e30db853805b0f171d0db8728061e594a8100a8534044b0d130b94c62b06e1718ac1839421a042a1486012d95084241521640b042a150a01cb9640906e17192c1879642a04031908c1005ac6946806a86b86cc5a4c0e234e0f21383d14ae5b10ac14bb1084241cb85429054d9086810754218072e590a41875964b04007217d1691631781ab161843921b0436e10e0100c9653042dc36e1d201879654a0436e1c60106eb85c94b0470f5879621a0550d886c10ed0a85438061ea59681ba8c65b04a0019458837250601009421104196e1318ac1ba9c62b042a10860187a921a06ea3252c10dba87804017512b16c17016313e167139875943b061d658ec10094317072e58c241cb9632904018c4001546321a0470dc9408040325914175dc94a04025900811801904041004d85a03fbb2504241ec94319041d50420105431080661d50e41004a44e44c04bc5883e180fda758072e9cc6416a9f6e4e81537310a04184014c4001068067069004a849c4f04cc4a44dc1e9761969b004bc00000fc1000009f044e84ac3c43bc49c4904e44c04984d036ea62010fecba8043fb2e2010feb988043fb69e010feda880403b6e9c10feda5804036e9c810af0feba08043fae8e010aebac320a041b83fb2620175c6506ee9f196c10db8708061e4c82812661d4c64100a75340419429cc8201873921b061ce58ac1cb921090402e58941003bc3a03e04842dc3b8294c42011a976e4e8126e4f24ac1289003bc3ac3a83f42cce44293b194ca410770053102040314c801cba753904032549c10a7510807b2484241875921b0400ac0e20aa008753505206eb87c65b041e4007c0e30f10bf0bc0b10be00ec965041d94ca01bac653a04032595c111607261969b720e594a817403194941003843942dc1d42e02883a8ccb96519041ccc0765108040314c94133b2544241ba7c53b06e1f14ac10a731080436e1ce01873951b0400780e10b70bb06b0ad0e07c1819486cb96509041a485d94281987c52b042a1c8601001dc2ec2a42981ec2a0026194410a86538042a594e0176a3fb1a81cba96290402a1cd010a83108042a0c8201839621a0660f18ac1ec6210904007d0af06507a07f07c075241d4c820124bc9875290530065325053c6521090540a75218069f6d9681001802a41d41a9e0760640a807806ec987539041d4c4201c9853190661f196c1c98210904036ea001cba8769043ea086010fa8538043ea1ce01ba8c52b047879653a072d94c641ec6531906a36d9681dbfec6a04006e072000002f0418f2e594a41b96ec5b041d948601ec521090401cd009875104025300dc9860404c18c03f72d0101200000cf04041d00db98404039b00db9820403190db98580402970db98480402150db98380401930db982804011400dcb9104000000df04e0fdb98804014600321030400c4003210104000000bf0400002bc100830032e594100628032e58c100438dcb98769040000008f045000005f07b72e5a410000001bc11402e5d841004140261d94100000007c1000000f040261d8c1 0x107900dc8ef8ed8eb0ead122a70c56df2a4a81edca6290772bf9ac1ea921090402a58841fe6431904ad08d920b7310807f9884241b7ca43a0690f98ac100e80ecf2a7992c1eca94290799084241879421a0403a600a964307b2a59241edca64904372a5e0100e872a3992c1dcae64b04372a1e0100ddccf4cece94dccdc8d84db04d89bc1f81fc9c0280185d1fe50c88ad06b49e8884794b907fc70751b617ecba961904bbc8c87e61e590e812212feec6431904bcc6a46c831be23d1bf87a943a046fc8b088c036e36733836437736d1f8226704c45d488c5f09f8aac8a05d88a88ac033137137f33536d36a33b33736636c26a2ae2762772fc2741f734e1f81300dc8438049a07fc8a488090096327042a58860122a2ed2f72ef222853962b046e836a14e01dafec8a0403b211411b61b5a8db94a048c87fc7d06f8780032e37136d36333d37632c3643322601f82612a52b50087431048e8029d0d012f12691ecb8c654a043fb19601123cb96219049c07c09bc7c46909b435cc420100d7434075ffb1281088a46ac7ecba46986b0032336d33132532933b2791eaa7dc94a047d86ac369d460175a843a04688b94033d3373603640fa2352041c36a58a012f2b96c52b04032d00dba9505807c0bf00cd872751222395c1c436a5960100cd8cc0cf48a4be0c90d8cd88cbc02ea59c10f222d0f700a9866045c44e46d6086582c1383fb19201dafec6a06ea7b1ac12a60feba58043faea2012bb0fa843804ae402a1c90100a8744045e068c6cb2e994a4171800da654046a036950e01cba54290403313242e83323202fd2bdcba9639046fcab09f039c9941a81a4ae002594c812b506a06b07700c9547041b01981b76bfb268106f0da95380436a5ce01cba954905ce550a8100bf4bbc7c0ca0afcca4bdcbd0ad0bd8c80bc07cc3fb2de010fecb58047c83fb2d2011f20f25c7bdf1ec583fb252011fa27f10a88a812342d8313627045d2ac2aa7c1801b018418803b151410620630640650661e017706706817406906a07300bc4c8cbb8ae4afcbc0bf89a89f49d89f8a83261d52411a326b0e50fda87804aa194f10ac10bfc654319076a3b1ac100a8654045f726150a4116f16cc64210906e5bb12c107200780abcbe8be4bd0bc0adcb9f261d8e4112f131272273275272610c6410b113226927e0fda748076a7b1ac10ad00bd0aa8aecac8afc9b899c9f81948b84c661314ec1943c52b041c402b71b82e32bf2ba2f227c2e82ec0bd1ba0fda988048842ec8901a871ad12b0a1094310804287b1950e41077cba9439042a50420106994c321a049ac2902802849d47f489488828829c28c02e92bc2b82b52ea2a02752b72e12b11261fb00ec655072ea5da411a312517526326f648c49b43e48cc21cc42010873208044ecd00c654707b150c641076543807b1950241ec6541907b1950a41217540a045ec4c82a5c8601ec64109044b5ce590681b97c42b04a00a8c9c0ae8a9cac4a842ac1e85ec65219047bd0dd4868122919ce5886811c6009849f4ab50dd94a81739652a042a5d0e010db973806e5f152c1008eca9caac9f47cb2e595241065239076542806e5314ac100c542506e5b152c1ba9c54b042a590a010a94218041c8016e26b2792752722a227423227e26e1bb1b817007c06d13c06500c9545041ac19402550c814c36ea120112f3402150c4150210c820108532080491e31b95c8ac1ad0dd9468187a964a046e421d08601009743006e5f14ec1b74c52b041a436dd0e0100999c0621e41af6c7a8023627822e2660db4bb6a58e411fe1251f2008849909b49c4b3001d94d0184a963a042ac2b4013a26523a27426123c1fe26a26e00cb94104036e51013d01a513a1f10fb382b0210c420100431020436d04201b4c321a046cb96539072ea596411f517d1a51a2b96c53b04674a963a0402682260e3849653a0402a1d08116a0dba74804022823622d222) (cond (Nat.blt j 3) 0x41f52b82bc03b295414e9474b87c53b049cd1a05ac03b29941005210307b19442414b14bd3ff1200e50e687ba75a043f85b44890e594681739651a044843d83abb2a5d64113f161013f939d3a52f13f13fc32e22b01bd27d470cb87529050fc9e529803f652152a4ba52652752f5304e74003b2a4c1b9ea96a044f0032a608142143d14b8402e595410e30765318072e54c64113606613b3a3013993814a0b8823a23ce8c04bd4f50694364a24ae013e93b0fb53914993d12f92f149cfc0fc4884fc8290288c1c294fbc32bc1e71f62e03b43604a13a04354ad1eb4701ed0fa87480529404ba5254f24ef3eb4e23ed28784e20a841983d90cf2e1d0e414a3191f91d836a1d2014a900da98404aec7d10e004fb3e75214b64ee4eb4be184d04d43b03f0c00dcba1044b81e0927c0d1fc02ea1dc10600f042d4794714a54352b8012d53a13f53e13d0fd0ddcfd4cdc42ff2e0b93c52b0529804e94e64b94f24e84f63360763722e33f93fa013a13c53d53e92c138e61d0c241987431904cc8a3b53a93b63ab3b400ef92b4f832ea10e412a13a1377012d53c0ef1380ef52ad3892c52f12b538d3d53b13b402610c411b00be06d6048c02a61181ea94309041c802a50d4100a943304010c4001004320004eacca4850c4281edba439042e9082013a933e00a942704e984c6152486c10db854806e32a5681ea954290436e5520118ef0cfcbe61d254ec100a931306e5728ec1edca3190404e14764ae4b8cb87539043c4fb90e83b119a12994e81012912a11ed2ad2d12e12f51d51cd2d51c52a802ea508126c0dca94805c0db84080436e10a01849310a06124c828198421090436d08601b4ca92a043ec02a4c84132aedca32904bb42d0c4201b96ca3b04baad32a4e81329a93e52b06e1f296c1edca5290772bf96c193a521a07f9484241011991d91cd2a10f91802e3b2a58e4128984cd49bd0881d0c820142d2e03b5320011e51cd1c0db12811ad1a51dd1c90ed0f52951b003fb68013700b80fea988042e05f05f4db85f8bec8d08883fcdb01b76ffb2a8107e409dc9a0cdc8c7aa50c6412f6231b8ca94a042c3b2a58241eca96290499c9e8980bc4fbced2d0f18ac1b54c62b04eac4a836d0c2013ba121e550e8127800b9545049d80473062eca9619079950c241271ca9e65b042ea55201010e91b91cd1850ad1d10a4ced1acff8ce90f91c8cf1d00a976107b6e9da410a50a606d75c69e32c0602fe876943b05e0603eb0ba753804a9828972af0610a137e064eca631904fd45edba6590418fb299524107987ba63a046a41e86986a01941ec6d8046546b42033243043533146242a43837907c50ccc02a594c1061068edba649076ebf9ac11a11a200a9641048075edca75905eedc651905ce994681839651a06e329ce810b8310804043e42c642b82bc2ea5ce0100fe64305ce508681739642a07d9084241010810d0fc50e90990e509d0910c4fbcf90c84c810e002ea610100ba96204c80036ea1c100eca9704bc0b88036ea4010da94380403b250c100ea94704190eb09b4194198d30ab72e1d5241b87c95b04184cfa1eea4a8136bb87c42b0403b255413b33b627c3b126d27f166167eca652907b7194a4116b87ba65a0403729941166257165070eca9769045b804213f43f34263fd3b63ed0623a169b00eca6704e3433ac1f20db9708047c8806200eecbacfc21e994e810ba653804d83b6e98a41b87c62b061e98868136f00eb4b90ec4ca8183b2a5c241a97e65b04afe653190418003f03f83e00d81e75803ef3f73bf643b97ca6b0481e55403ee3f62bdeca651907b7299641879651a04372a6201eca96590403f13a83bd3f03e73ebb87ca6b04f32e44dd09b4de42a403bc3a63bb3ee3e53e936900eb9630403aa59c100a9871042ea1ce0100ba8720436a1ca010da871804036e1d0198721090436dd4e010db7218046b7ca65a06df298a81ea6531907a988424136423d369 0x185a962a06a16d8ac1fcba969041d4067b67766767c66a6656696736636326720ab0770ad52a5ef7c28c36e5ca01721960b04f06b0a20aa7104b40a43108050ad0749621a0502ba46936e4e810feda4804a12787db95a0530680d87218043f61d201067136bf2e28117106987a962a041a41a8067137b00fda84050abb6a1da410188d8e19b58d99a19b18d18ed9918ad8e81d036e5d20107c743961b04ff4ff01f129421d04201749321a07b2e4ca4184db93a04361042014f45b9079749653a056e81f81be1254868107b018f98e97e598d8a98c01ad0d060db9528069f6e5681521960b056dc063f62d63a5fb5f763562a62f5f562c62663606e681bc1c13b56e91991f96c81c52d10067ecb9609046e418bb2d90a415c02d95001069006542704b6c3b0dcb62109049f0d38bd894e500ba8570434ac4352aa0db942805b017cd8b615258ac14b6a8dcb5a04cd76bf2d681a54b62b04c8006205ff62d6325fd6295f95e8628061346b5631f00cb955043881892fd6932e7a9ac1616ad4e588681271953a62b061eea568187dcb5a04361d0e0176a1ee56c13ac0dcba8807b2ea5a41018897f96f57c97f589d60dcb8780574b45796435ab87b543a055e85017fd88d7c97bd7ad7ec5fc82cdcd733e33f371151844422009543005083b2e54e41017f17b17a17b97e05f0928713d60b017fd79d7dd7b4736fecb9429072e7992c11e326f017e17f17d17917f57a0436c3c0190c9411e227a337017d97e97997897c97a57ec4845d90dbb2e5da4136937b2e58a41543962b044d11cb9e65b05ce54868138cc11c4021d0d81017bd7ad6a97d178464693b2d7992c1466264016a17b56b97cd6a97817c96fd7a56e7b2e58641ecb9639051f95acfdd0bfb2e59241464ecb965907b2e1da4100cb855072e3996c146742b46543742c425466e652109050979950c64106c06823aecb9529050ecf97b2d50a413e5016e96d17855f95f16896cd6bd7992b52c8b852c4b80afd2c0af838403fb688100feca40403fb29810b33fe0e923f1ac1ad0a24ba43f4235221fe1ff221461d484241985210904014c84010db7528042ea14a011c1f828c1fd58c7972a3996c10c7b08e05a41a42ea54a01016cd6a0188185486982c1b7ca52a04047f5b05af5b35a55b81c7dc7e079e994842413f8b96ca5b05583b729424126f621a50b050c8057e56b53e47a5695a15ab5aa5ae57a5b35a03ee0723f31ef1ee1f14aa4ab42d4f242f17d0b942b12e561494fd4e10b9100ca96506e32992811321f5307803fe9950ca410ff12143e52b1ed653a21b0594e906c1dca210907b7290641b95ca2b06e5b292c1b75ca4b04e98fd4e9e99084241b54ca2b04fe805a653c57d5a157e0dca658046b50c90ce50e8cac10f50f3011a94b95f95e95c54ed4e559d5ed5c168cef8188ff54c54bcff8ffe1e5486813e21be1bd1e00a83fa00b8746053811e05a82ea10e0116a060061306d87ccfd47f836dd52011e81f800e6545047d87e6df290a8100dca950772b996c124783b7298241421a60b046b7ca54a04fad50e986c1954a62b043f4056052d53957552b56343c53c56d56c781ecfb43c0ec0c24ced08848d3c06c81a2df2a56811a3edca619046e05b254e986c187a620a0436e54e01edc620906e5718ac1014ed4e15950d03a0ea250e98ac1ca94319046c05e805655205375311340ba942804c0ea875a94b07f2a58241fca962907f2a58641eca952904d80c983c402ea54813b64b433e3600e8361014f55850a558d4c13b53e14bd0a90ac4b03c43c84ac2905d11c45e8e4bd00eca6304a4e800fea65045193b84db19798ac11370f61aa1600ba94380402a588c12ff0108d4d05b03d05ac5a4052253653a42353c5284f15265294eb533422)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x17bc7b37b77a37aa7727a56a36a463698753090401d94c81cb975390599e1d6e8ec10054303055b05b0ba58e05b929c5bda8002ea4881324edba3290407aa76c7a17b57b47b376e7a277f73f7af7a47ab67b76a00875450401d50c81cb95439042ab65fadac10eb62180402e589c16ac876921b0401d884010d972180589468dc99bf8c73973762cda9fe6b0436a5520119cbf67ad9681a9eb65a04365486013241fc0ac26719900eba6304df4076277276b77b7a353e160535139437621a072e5d8a4101db99a02907cc7c07d4ec0073a72b76b76e73e77776d66877b0e4079006521304019484416f34ea4ff4fd5305381351e96c81bfb148641d96ec5b0418c3658860196ba52a040774770760433b97c52b044844b4076d63e16f6604f40a201d99cfddb5dc5dd9cb1d8c4f42dd6bd8916c001d50c0127400a87530428c400eb62204ef803fad94101ce9c9ddc58e1cf1cfdd8ddb1bf18e5ce1da1dc1cf9cbdca42c96a97fdbb09a56ad7adb902b1588018c84810b400e6325041d18e03aea620133800feba5041948ddf6e24b900e6530053ac2d0c8201004320204010c8101db4e53b0548821d082012796a9fea965907fb2596411b02fd0fc6a8ca5210904be080f936eca62109040298c94197ba62a0612e98e81849721a0436e1060101ce1cd1bcdcf5ca1c99895ca9c901f95d97adac130a10f5974a52b049edba509076ebb16c11a7fec5109061ee98a8193ba62a065d3146c10e30f0d8ec97a046021ee94a8128380036e1001d8ea97a043fb6120101be9be1ca9cbdb9dc99afdb95bd9c957ddbf1bf41c15a15a56a56f5a89f53559a945e76eb996c14fb63d3260e30dcb84807b6e982410e21734bd00a53250612e94e8101b8dbd9bd1b85bc9afdca5ad1c91bddb9dae5bc1c801a95896dda9088558d68d9f01913e81b43fb662016b60654716b44b94ba4e20bf193d42f521bbd95e62b07fb18864174d953a075fb196815c05eb6fb6b95ea6f5fec65290594f28ac1dbaec6b0772b98ac12f732eca6532904032a59c101bc9b8dbedba5ba83d0ee10d51e48cba95290548c600e6525059c36a7996c14620da9748052a9d25486810ae01a85b85ad19ad1891d52c128406e36e06a06e284a953a05d2a54e814a44724af43c43f5e966901ba1bc9ba5aa9b81aa1ae5bb5afd5b0018840c14f7313883a42c08b479c1f53b15c80361d08100d8744052843fb5d2010a920388ea939ffaea5a4146a0ae84a521a0492b5fae9681eb9fc6b06e9718ac1fc621090406b06be67d6e76b26ae6b46e21780a6214815d58eae58842414b7a952109042e035d486011f5fae5681eb9fa6b0406aa6e16ac6b86bc6ae6770063210053e55b98cf2e7e9ac1063fa62109042c82c406b367366f6bd6aa6a46a86ab6b86b46bc3003fb2d0100fecb6043881f838c3b02b03a8c0615690b606263662e245b019c1e500ad0685a82e22fd3260ae0af093d59069681b0d8c6e82c81ac2cdf019f9aa1aa9a95a85a9d9c1ae9ad5ac59d9ac03883b14bc1f43ad5a18b4816b4ec482f428d2d94b42941e41ed2dd0458d42b0284036e548100dc95604c0e70b30dcb858042982dcbbc37150e0153607ec54e62b0428428ced4e8b6bfb168101aa99f828c19c8b82b42dc380067d6a90ed082881988b42b02d82fc067c6b167f6696ac6a16676a867867e66d6a70ec5b2e7f9ac10bf0ab0e00e153e62b4b74ef096310807b2d8c6416210e052307f0b607106d13f4ab681b00259480106e0096530052f81f836d486015782b20722ed2f607ecb5e62b040399094107d0dcb538042aed4f98ac10704a34fa072121d2d8ec10750a62be52606e0720743a6373dafeb5a04063663a67a0dc8748051c87e65b053d8feb5a04ca436148601327 0x1062f818ba061b9eac18ac0628418aa7f50b4061bda22717f7af061b4182506099b5dfed9919d01871061c1643b5155f14cbfc1e83b4f88b16d57f4ad47b4775f5b94c53b059c8384fd09e4021d91410076432059b02a00190c9c16a966257932a00ca52305fddce171a00f6309ce5d314ac11a1b8ec97a050bc3fae120184ba93a040062b418ba06290187706281e97eea1da410bca87b53b0403fae9810f00fea848057c05dea3b25e81b97e52b065cf14ac16210018a3061f818a5062b018a8060f0187f061dc186f061e818780a27e96326621f5076530804777c060f7fb14c2415bd060ec183d00fec55050988d9fc02b4f8067e0060e2d4f14ac11696791370b10fda848042c418c5237b93e52b048d40061901870060d41877061e018a5061f81868061cc1871062847b868c1f19d847ec7e2060d98fc2a2e5b2d6c10a862a0a9060ddeed8d4eed8e88c42a84cdb802ac28db882b41f82b88d2124c86812320623ad12d0b101db818a7060f41e56e02c47ac1e057755a77286315b3da9eb6b05cd003fb1941feb6539042dc2800060ec186e061a8187b061c01871061e8187e0628c18390740750ad6fd0f11e7076065238a8db97a058f42a1d02010a87418042a1d0a015aa007540205d2594281749310a05d24c8281749651a05d2594a812dea01b48909221223b93c62b0565c037189410dc6548061f719681a7dc65a05518c4281a4d873a05aadcddc81db00060e81868060f8186c63115d0e58ac176e76f001827060e8183d060941866060f01e5ba46cd865c320a05f905e031f65b7743921b04376b001826060f8186c060881833060e818390618c186777d1b01651df8df818f61d6e4ac1daec98a05da07d5dd87d1dd08516310a0566a2d96ec2b0693658e810018207f1060b4183e060cc1834060f46a84fc029d9501225da7ec6b047bc7bae4f086c1edc210904f00dc325051a75dc3b04f7bb33801fe5fbc182a060d81833060f8182c060b5ff468c4e32e5d8e41cb975290429402e5d541629feb9759072e5d0e41076320805ed0cc7fb194e41653c21b04c00653270765fb1ac1fec2109046fdeaaa365d28157c1bb5e5a4d953a057d95ec2b047b807fd7bb7e00609df9818307fb7fe7f7060adfb82b47b17a85ac7957856bd8857f55e55f1e98006099f9c18237e5060b8182a7fd7f665aa45cffb2e5a4126a1b6bb2e281daeb98a05cecdbbfae5da4124589e98783f194c6411e601efdfddf9dfe5fd9fd1ed1332850511e91ebc30a65e31f05a800b6525055d007f77f206089ec9fd5fd1f95ef5ff91326ba8753905de6a1ed96c100cb655045a1d99cf1ec3fae59641766437650a0568c1d9482017af3335b2cb521090402d4c941a87b52b06a12d4ec11aa0a8410804036a10810bd0ecd8eb97a0761fb16c10a2fec52090407a27f27ee7e57f76312fe63067262e5ac5a301ec1fb1eb1f85fb5f8de85f91ef5ed1fc5fd5eb9af88c82847b83bc190bd41958158b1da4962d73872e7a27395777a40a05a707700edba1052c41ac2dc2a4eff65fa9ac10b73acfea631904e9c2d007aa7a87b97bd66c875b93b0560db9208057c4024c808101ea1f91e99ee5df9e91fb5ef01e41acbb59bd9a07984c839dda5d84fd5d8f65f996c124f942101ad5f95fc31a401acdcdcac01fd001fa9ea5ec9f89dedacdac8025d88c11bc849621a045c801d884810da8418045f1d0f45b40ef0e60f00e8cba972905abc07777b07e077b7bc7e47ac7b376000653150419dcdc58819039c7875ca2b04fb54b05e15d45b05e807b97bd6a97af1b4ca953190654e886c10cfbc8d007b577776a7aa7ad7a67b67ba6a677534e6391b706e452117d5ce9cc8c5f62702b55f81341b1660b96ca2b05ca4a89e071feba62904ed4077476776c) (cond (Nat.blt j 7) 0x50060c802595101009654006df195281b9c654a042e99520100874340421d0c2014ec0dcb73805fb1ba6e57086c173ba21a05ced94681439510a07b6e88241651a20b040065f019a8065d8196f0668c197f061d01adf8cd2419232ec0609c8064b59e56a1b890e5952886c100ca653051d1ce5506810aa65a421a06e57292c1feca4290402850019a0064d8182d060b80250c4c10096317040065e01974064e41935064cee5b086c17a33ee953c21b05ee95cee3b256810feb878040064fc1966064b81930065bc1978429095310804fa5fa55bce062d8c4fe001971064b8192c065d81964064f0193d065b4196e0658d5651f1ec4ae9ce1fd018237f2063c4da109cd9ad4f086c16bf6af007310204e8018f90d87108043a1c420187b654a044ee1f6e4e8187db53a05fb9b0fb12d36b4f60093102076d7f92c1b95c64b0436e44201fec642906e71886817bbdc6e42b07f908424100193d063d819657330a097b654a07fb19524100193e064e41937063e41963064c4192a064e818f313f62a060bccec02e594c17e3cba97490418ac6316266a47ef062f0ccc3063999edaadac1cba5ed94a8123f001926064b41e04a1ab9d9daa5db99e40064c8193506494192c0609418fc064e4192b064b818f4064d0a882d4182a0796f30772f30ee6ef070849651a05c0609871750c4a81cc27be139062a0cd40064b818f4063e81937064a41930064a819330648ca802cc18280770752f10ec6ed06e185d2e5bb0ac11281657b5fec962905bb0bc65d3086c107e07fb84c21b04b804ac2e10dc2f44b03d8b8cb880063bc1920063d41925064adff819320649c193706488192e063f818ed064b4192458182027b0ae0608c1c81c0bb1bb058439d1adae82fdba01a42c0afdec46944a89c8bf9ca16ec4c1f9418aa2018ad36e0619ae1f996c175e87ec65a042c418a65a00be2ef2bf2262e0d87e65b044a0036a1d814320da754805ecc4b8ca88ddcac0254c9c12f2001924063dc18fe0649c18fd13a2740a77fc06b0692e50e06e22e723a0cf8ee57b0ac10640fc0018e6063f818fc064941922063ec1929064b818f506390192f2696ff062949c8295fe81a419cb8db8c4e02f9189ac42d8bd449cd6bf060185f05f5ea0ae8bb88fcaf1fec984afc47af42d2bddafeb8a0509ee1fb1ac10018e30648418f806498192b7f206384999bf09a00372e98153900fecb705e8d7abfb2a5a41d7eca5a0421234262b662a42101fb418ef063f018f32677ef2fe5ed6a35eb23bfec6319041876a54c63b048f036e952010018ba063e018f6063c018ed063bc1923063d018fd063e418e9062e09981e5fb9d6caddadc4b02c90d9a942a9ad0ae5acd417017177c456f924ec4c4c4187d061d50353e994e98ac136b562fa653190468088d886842c1229b87ea6b07b27e9ac1b9eca6a07fb28424137100feb8404eac3fa1d201953ca1b061fb256810018f1063b418ac062b818e4063a9ef818bc0638c18bd448e81b5f88f2ab0a66a72041207705b22ea6ab42a67907e164165edba639052be55298ec153f4301ec1e60018ab063b818e7062e818e9062c418a97bb00dcba2043f0580586eb6e62810ba8748043fd6b12e9da84a04b0ed13a13c400629c18ea062d818b8062f018bf0639818bd06395ed9edc18a520a91a903e44f44f9da40210c5416a02a50f32a95b82a876f0752a6b93ec2b041d82e8031884c1b65c21b042a49d039c2a4c42013ae2e2cba9329043e1ec84953a93840062fc18780639dad6e5fb1ac10b00018ba062c418b8061c418b40629018e1061f9eb818b3062f418e5062b5d7b20f022a5dfe19c82ddbf42b818287fe061c8688cc5e061cc1870060a5ffd99c1874646b98a53c52b05967643d5f354c841f0f90d16f5a14af47d4790c6a06f06986ac69298f146c13314ee16526a00187b062b818e4062c418b0062dc18b5 0x54f818a9ca543190419bb87ba54a07fb6e9641001ae6069fc1ae7066d819b706bb802e5c90100a972405bdf2ea5d6410ae066d5bec2f3f2a5da41001aaa06ae01ae006a801ae206bac1ab3066c819b106ba41ae106b941aba06ac41aea064f8193f064f5cf0192f068dcf41a4b306a4e22e600cb65307fb6d96413ffb719641a87db6b0436a04201a8b321a07fb6cca411c3b6a62010a6fcb976907f2e59641fcb652907f2d08241473064e4998de00069f41ab806ad01a7306af41a6806af01aab06ab41931064c8193072f064881a2a008310204021c41812cadf2d950a417f8060cea536cec1a97dc6b06a76d92817e900a9744072d908241cb5431904025d08c136da87b54b040069fc2a1c420100a873605cea1c2810073100040069a01a7a069dc1a6c069cc1aa3069e41aa7065d01aa04753002a61441063b419f8067e418f0067820e590a815018f4063c82a548601063bc353ab95c42b05c5db581c41c00069d41a72065bc1a7406a881a7b4940609c214c4201953c42b056641b544c0069e81aa5069a01aa4068e81a72069bc1a60068f01a7b065b01a6b069e01a7f069c61da50ac10076420051e91ac032e51410dc95280437254e0100cb953061f7256810096522051cc361d0a012a5062db2e50c6410649c19f5067b54e508681853942b0418aacb421090418b60638402e590c1fcb96490418bdfedb64905869b062e8573b7ee6281068b96fc4b06e1710ac1140064e01a60068f41a67069ad985db62a07b6ff12c1435fc42109050fc18bc001a240699c1a6c068881a63064d01a33069901a39068f8fe10ac18abb96421904a2d8c818e0308250ac188e3d14818b4062d81813515062c5642c5c0068881a2e069a81a20069841932064c41a60068c41a62068dc1a3c433b9ca64a050a002550841060f40254c8410094327053de54f18ac13f106291ae418ba061dc29d50a010d75428040319094100b6425058a10872e7d92c15ffb729a41edbf64b059b4d2d0dbb7f2ea81a87b64b043b6a1e01a8db95a0418a306294f0ed853806176d0a8185dc64a04187dfedc60904fdc032580c1001a21067b01a2aba7c95b04182c18fd0197242e141877062d418790018f9063e818fb4eaedbfcab072a7d92c10019f66eb060fc18ba6af0019e4422064f402ea1c01060f7b7f2e2816ac0ed87380400678819e6067e01a200678003261541061a0db5f063dbb27d92c11bfd8ec95a075fb256816ad0d854280403614d010fed73806a16d92c1061b4360c420100d873004fe0fee1eea0e813f383a941a04182e0019b7067cc19b3066d419f80679019f4066b419fc0639418e40a2647e4197c063acfd42f0187e3612f62726022320a876c7ea0b90ba1e92fe72927306399bc88e00066d819a7067f019ea067dc19f30678c2ec2fc18373602f511ce818770670680d96548042dc1a81ac1b14ddda9cd41b82993a48f9d7818f67b29a816de7c1801c818370700019b30679c19e4067d018e00678019f8066a419f000ba96504aacab01f4025884010ba92180418bf489ac2e41831077065a419710b52ef061d4a57fa9952412342224a626b08281d917fc573b0de061a00067bc19f4066b019e2067ac19f3066ec186323775c27406e065e4193372e0c18673329950a4106f5fd7620019e90668819a8066e418bacb97549061d6e92c173fedba429056d002a508410019bb066a419e30669419e8067b419a3067901c82c0182806e065a1fd0182c5e55ed061a4192c3e800db87204186a5730fed87804183afeb9629053060f0183e060fc183d060ef2e550a410d854380763ae56810019b1066d019a2065f819e5066e818ad066b419bd0678418ae065f01ac025d84c123a0a80608019819607ec0609019380a406198ca418b10a3062b8281cd1ecc1c1db018342284a939798c1435bd5e506d1afb8ec65a0400678c19aa066c419ba066f8b00a965704989c2230659d1cdbf12c1e7c50600e706100196c0678419af066f019b8066a090a47fc3256ff060f0c350543a21b050453f1be934ae00a651306997086c10e3feca51907fb288241b9ca54a0537f8440066b019b5066e819b00668419a8066c418a20651fd00ca21304182800c421304bf01fc1dc0259490107a2b6))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x46802b45bc369d0a01067c4608c9819f61701a807106906a062801b4006ea81bba06eec1bb006aa81b7b5ac0064213058ec18e87a917a063f868c691280699fc56d6ea3192c1ba7c64b046bc6c86cc1aff001bba06e981aa706a981b7506ed41bac56b6b567000edba50469003b6a10106a996d01a3e1b35b5067b86bc19ef0638c006e8c1baa06e941b7a06ec81bb706ecc1aa306ea41bac06df01b7206ef01ba7064f04dd6942c4294299f5b42019a606389e8c1afe27117d1a00fb141a23b65c64b040150c9c1839542a04ed5d801b2706c94006e841b6306ebc1bb806ec01ba506edc1ba30a11889803195001068c8015084410f05e206cb03fc18f106484006ed81bb506dac1ba006eac1ba306d801ba206eb41b7c069f01bac06ed04c02a9858372ea60107c5a46019ea37c57d1341321332f61c1d950601064988872d504241071f542109043aea5ad52c1cb9f54b041805cc18fe0ee063fc3e01fc006e901ba906db81bae06de41b7506e941b3e06d901ba606df81a7506dec1bad5a61380648060688c49436590a01060ade06bec18fc06be6a2d90e81fcb97590419783a700cb641045b83901ac1b03a418ec0f3063b4006dfc1ba006e901b7b069c41a7006ea01ba106de41ba906cd01b7606ddd6844d04d4032590c113516cfedc649043983c018ea5b712c1fedc40907fb710641101b2ab65c40b06d97106c106c9c1ae5062f018e5670064001b3737d06ca459c0069a01b6d06cac1b7706dec1b3606dc02063e04ac4b018f612d1647c18f3063c81a2106ba45981b2606ca0006de81b7606db01969062941ae1234065886067987001b6906cd01b2906db01b6506de41b7506dac3e41cc021d4cc1066cc19b4066d8d9490ba96380436a58e01060dc4063cc1965062841abd230064f802a59501067842a550a01001a6006d941b2306dbc1b7306cb81b6806da848c18ee1255c18eb063a819f906b841a2306bf819fa06c80dbc4f803f25941edafc9b04006dd81b7506cac1b3e06d881b3c06db14f9d066881803f03d43fc1843cdc0f42b7080342001a3b068e81b6b06db81b6a06ce850638845ea06693fb729241068ede8458bf2a59241001b7006cedfb9cd818ab001b6e06bfc1b67068d81b6606dbc1b3d77917f064f04c42a5df837190e011002ea5c8110197ecb9731905fa818a6001afb06da81a32068cc2802841a3413b001b2c06da81b2a06cd41af506cdc1b3a068c81b2072d060fc1963065ec18e118182c066d8384930021c85811818bc062b01a418ab24a06f066001b6706ca01b6806cd81b3306cbc1b3f06bcc1b3506ce01a3006bf82ea5060173500a9645041822061fc036a58c1066e82f1f8d50d8320804187e061fc0361cd0159ca57062c81a39062cd4c5421090418b51018a506293f1950241cb6540904199d001b2606cd81b2c0689c18ae062943cc03f191410f1ed9fc6b065f6d0a810ed973804006bc01b2306be01b3506cc81a2106ce41b2706cc41b2106ce948c010840c106598010c8481843942b04010c84010bd00a87510418ff5ae060edbf01a770ed1ea0f7009542605d8c48dfc0192d061b41964009760305085d82c10a9742806e5f192c1061fc253c122066ac19b2063bc006bf41afa06bf01869061a9cea50681539061ec36e9ce0106a8c1a23001aec06cb01afa06b9019f406bf01b2d06adc1b2306c9d3f0197177e062941a79071066a01c81f0806506ac819c1a070076544041d908601065f802a591010935c18ac001afe5207ea2d08681001b2106bd81b2606bd01afd06ad81aed061e01b41aab065e418601366eb061d4006af41ae506bcc1b2506c801afb067b41abb06bf1ddc196a125141a7206a06b07506684187e1e432187db65a0419a54fc0b13a1d6d92c1062981976444ec700a954404006bbc6bc0361c48100d8736046b0035cc541001ab30679419e4edbfa6b07b6ff1ac1fa6542907f1950a416f106487fb6e9a4106784006af81aa700942120436e48601061b8025d084106219f0ff240069f81af306b841aea06bb819ba066ec18312fd065b8192e 0x15ad070bc1afe23f00965460418819bad95ec4b061f6596810d9653805e0feb97804b941c3506bdd4a826302e9688a16263001c79071a81c66071d41ca9072941c7b072901b7606dd41d5c95067722e2380b9070848dc1aeda85b42b0616e90a816a4dbaec4b041abc06dd00071e01c64071d41c66071c41c3a070d41ca5072881ca9072841c7006dc41c7767322a0712340b506ff48cc2d97b968c1ae047207094ae91bc1a777a2065067e85ecb169066c0c067f499cfb019fc28d9d1d9b520067c32e5c82413cc23d06be4ddb6fc4b041b7135406ff841c197c065f6a56d0ac11385225803659501001c3f072981ca557e06dc81b73a7d965a046fd30a87208041aef001c70071a01b69071a41ca1070f01c7a071f41c2d071b41c3e071bc1c32071e41c76070e01c72069bc2b41bf522b0ae069745cc19a806ae11a8f9019f2161067d419f4edc654905794cf9257a46d4f70679c1af166a22122bb97ca4b072908424197ba42a048cb6ebf12c106d9aa5ed0ac1201bf23b606da25ed90a81eb6fc4b041bf546f0669b6a7b12c1064801afa06f8a16a50a8100da872041bfd5f82add8eb65a040070bc1c75071d95b82a594a0106ad436594a0106ee365bb12c1a87dc6b044881b3f06598197d001c37070981c70071ac1c2a06fec1c2c071bc1c64070e41c3d0719c1c60070c01c36070ec1b37070801ec1be31f907c5b4068f572c19e012f0678ccb4ea81b3c56943c067890d4a80187a639138069f61d6506c100732100401d48401066bc4881be3cb95409072995024112b12c06e803cc2e994a010680eb6528041bb706cc93e2a365ce81064fe65409041b35064f15bc0070801c31070881c6506fc41c33070b41c3d20d07106ee47bc1c96a94fc025d09810d97428050c0c87fb194241066d81ba6068b42cc025c8481ec6f54b045b6e7190a81001c2a06fec1c2c070d81bef181a81bb21e806b322974210905085d42c10b97438072e5d4241001c3706fd01c2506fd81bfa070841c28070ec1c31070e41be5070c01bea06c841b2206506eb478c198bf55f94cc1a70422863942b045901a7e3819b216506e9802a18d0100a876104b1641a516a00d974404684032e5d41060fc1a22421d97ec5b054cd0d10f419baa8b743a058ac5a01afc7e30ba7438069d314ac174a652a0767b29e81feca65904006f9c1bf806fa41bed06fec1bf4070b01c25070901c2806f8c1c2d06ff41bbd06fcc1af4061fc1a7206de85c85cc5f419a60d9421805706dfc6d5857052509742180419ae2819657f0065eb2e5d9241060d08e819f7065e83ec4841a7dedc542907fb150a412bf069f2a1f716c100d9644043f81af44ab064c81aa1063ec5b48d04baa5ed96c197ba65a076ebf1ac106bb0006eb41bbe06fb41bba06fa41be206fc01bfd06fe41bf8070881bf206fbc1bb806ba41be8061d01a6706dbc59c5a05c8d06df46a9acc1a7e06dd46ace2e577d068f41a38068e41a3b068c61ea58e812c1a75069d8187f069d32d90c6412381e57a75f81c1a7b069ffd950c641a6543190419205e57f60689802e988c106b9950e98ac1dbaf65b044ac006fc41bf506e941ae106f9c1ae206e99995ec819b006ea01ae34b77ae643a52b061ee99281001bf706e881bee06fc81a690ee06df03b41969001ba606fd81bac06ef41bed06f8c1be45bf43e06a8d5f05f448c1a3172a065e5080006ef01bad06f8c1be006af41ba006fb01bb506ee41be206fa41bf05be175068d05c0d0ba8538041a3606d841b62068e45f8316b068f85fc196a1a10b30659c196616906ca45d85c41a3c00cba85041a391a41a31bb1a71a11a2001bb606ea81ba806eb81ab906ef41bb406f801bb206fb41bbf06fa41bb906fa96eca068d01b3f068dc2e819ff17217c2c1b6000843270418786f10a853080459802a1d5410ca8538041a2d0678c19b8063d1ed402d9084106cbc6b96068d01d41a362a2068e19f8788032ea1c11b41b61b7fedc6290654f182c117f001bab06eb41bb406dd01bb706dfc1b7906ed81be006f901bb006d067fc1a2006888ec419691645b2169066f8026108410b43569d9e5c915d16a06bc025d49c11a116f00c95410436a10a010f2) (cond (Nat.blt j 11) 0x106b880075d50d00075d01bbd001d73074800075c81b35001d7106ef80075c01c3f001d6f06ccc0075b818b2001d6c56c001d6b074cbf7084241001d69075d14ec0075a3f2884241001d66075c01c77001d650678c007593b5884241001d626ae001d61073940075801d6373a001d3f6b5001d3e62f001d3d075adaac0074f19fc0074eff1484241001d39073ec0074e15b00074dd89c0074d82b80074d41cfe7a7001d34f652109040074c9df00074c41cba001d30b652109040074b9eac0074b401484141001d2bc942109040074a6e5084241001d27a942109040074941a3e001d241f6001d239542109040074841b7b001d201fb001cfd073b81cff074a41cf9074c81d24073a1800dba970418fe6fa2b10f82bb13c07290ae84f59d4d66e0075212041ca700542130520a929f81aedbbcd95af01bfc14aae61f10ac10c1b607fb6a592413274e406eb9ab819b406ee02840073c01cf7073a01cf30748c1cf96f50f31f406ce44dc1c7f2b513806c841a32070063ccc8c0073bc1ce1073c81cf60739c1cff074981d2b073e04d81c7e2b41371c1ca26eb06fe03b5adcac43c99bc1b202bf06dec40b30dab02d019b25204e2068ca61f192c1076068c00072fc1cf0073b41cf4073941d24073d84d01c7c2b213566d06bf83c0af7b27f12c13714f506de1ad0cf9ee5bc4c88d88b901a2f00ec625041cc1bc1a2d001cf4073c41ce2073801d26073f41cf306fb81cbc073d81cfa3091f3875942b041c7c07c0ec130071e0ab84c57f81ca027ecb9520904ee4ae01b74dc421090401d48081068a2e57b12c106d95b642a041c85ec2bf6dbb12c10a6071a01bc1ec1ca53354f40a70aa066982a1a800073a41cba073b01cfe073944a41c790e51690054317041d01a6c071c0a984a49d5ca1df01a373aa26e062911f3b6a5524106fa80072981cb5073981cb7073881cf6073ac1ce9073a01cf2073ec1cb306f8c1cf106f89b9038878c1b28504981c6e2a412763f5f406cc538c1b327fb066e5a06689706d95dc818b606807d56d8f10ac144d873941b041c7e3a6071b994e90ac106d808271b9ca65a055c9dda98f10ac1d9ec65a041b71064bce8c18ab3f1a87b63b061f6a4e81062b1baeea718ec106eec0072a41ce3072f01cad073b01ce8072f81cb80739c1ca70b87680730fc071909e83f58d7fb2592416b927027a06cbde859f254e90ac126b3252e967006327f6e76ea06c81b8c006ed41caa073a41cbe072981cbc072e41cbb073901ce5072901cb514898a7650f9071849dc3e98c82d46d9b18032904c118706cdc19ab7ed064068f01c68070b01a27068a036a1ce01068e53a01b346e46f706bf4995b81df654e906c1001ce5072981cbc073a81cb1072e01cb5073841cb70f5070f49cc3d98b82c46c865ffb104241004210507fb10824106cc5e068d81c6206fec19e8953c41b041c6b777068801a2123f6f1068cc1b2e001cac06eb01ca1071c01ce5072f01cb2072c03c01c3826e7e5065b1c00db97204036a5d810da94280419a0068c42a43b8e95fa0183d6ab39cec19e8100299500112b12f32f06cf0c9c4b1bb55f81c37067f25ce94ac1068ac0072981c75072b01cb6072fc1caa0a62c19e506cd16068b83a81c3206c984989f41a7e08dd01866066d819fa001ca2071d81ca9071e81cb5072941c74072ac1ba6072d01ba50a50fd6a773727657c23e2680f206296d90842410678d407f1a506ba83a01c302660e962106bf01ab267c76e6696b02632f32b4274c95210904032a54815b65f400ca94706e7b19281d8ec65a05a28ad18e7aff192812b6336ebad2c16ae06dfc1ae6001c60072801c7c301a240e006bad1f4fdc5980072881c6e06dec1c7f071c01caf071a81ca4072ac1ca10bf0709c8f5ed0193b065c8b07b0e0 0x166c001fe872e001feeb94c21b04007ecc1de8001fb006cb0007ebc1e2b001fbf521c60b04007ef41a37001fbc068f0007eed886882c1001fb9065cc007ee019ac001fb707798007ed81db3001fb5078c0007ed1485842c1001fb2421510b04007ea41b62001fb6570001ea8edfa98a04007ecded0007e96a76e5e81001fa373b001ea3dbec65a04007dbda94007dfea76e5681001f7d57d001f7c065d4007da81f7b06580007da5cfc007da12bc007d9cc84007e9cae8007d9419a3001f3e3ab001f6306e94007d881e2d001f72070d4007dc69f6e5281001f6f87db94a04007db6176e5281001f7b5f2001fa3077f8007e881f27001fa106ffc007e801b27001f6654db92a04007d928f6e4a81001f260739c007cea0e550681001f36060e8007cdc1ee6001f76067d4007ccc1932001f34839521a04007cec1e25001f3c96a320a04007cf5bd0007cec1ef907ac4007cec1f3a06a84007d9003fb7141001e3200fedb5040078c0eac007cac19ec001f2d07088007cecec8007cec032ea441001efa07b84007cdc1939001efa060e4007be403b66101001f31078a400788c03aa6101001e21479001e20068e40077fc1b67001dfe078800077f432ea6201001f2a0dcba7804007be4036e5d81001ef7073f8007b9d590007c901929001f2500edc6304007bec03f2d941001df1432001efa3b2001f2207bf9be8007be0182a001f2006f94007bfc1aee001efe00ba96004007bec1de9fedb76904007c801e7f001ef6fedca5904007bc8372e9601001ee1073dc007b801861001eef063a0007a9c02e5d441001ea500a975504007aa40361d4c1001ea700b875504007a972ea1d641001ea32ff001ea2779001ee3425001db2423001db1069f4007ae9e90007ae41d60001ee16e4001ee007af1098007afc02e595c1001ebd5a1001ea8071c4007a9c036e5081001eb47b2001ea4061c80079d01d36001e79009874104007ad01eb0465001eb300b964704007ac402e59141001eb5ba87649040079d837255201001e77067b000798437215201001e65067980079a802615041001e3a07a852e80078e4025d51c1001ea2079f81bf9001e310076546040079e93d80079a81bf2001e3a077840079a01932001e38072fc0078bc1e766e7001e34067800079f41e33077dc00789c1cb2001e62072e00078c81cf2001e2f079e41d37001e70fedca29040078f5ff00079b4aac0074f3fb6d8a41001e64539001e6c079a3f2e58a41001e6a075b80079a402e588c1001d34fedb529040078c41829001e60fcb9529040077dc025d48c1001dfb064d80079901dfa076e00078f81e3a077bc0078a4182b001e38fcb9429040078db2e5d0a41001e38078d01cb1001e33474001df7f985429040077d41b3e001dee078e261d50a41001e2637d001de006ea00078b3fb70ca41001e29cb97329040078ac1e270738400789b2e54ca41001df40db9518040078981e22cb9641904007883f2e4c641001e22077f81c60001dfd063f80076ec1e25073f80077d01daa001dfa3aa001df2223001df9edca219040077dfb7188641001df8077d01aad001df3cb95219040076941da8001de2087321804007781aa00076fdcdc0076f8014c8481001dbc060d00076ecaec0077a4ef00072e3fb6d8241001cb66e3001dbffec96090400779bfae58241001de407783f2e58241001de2076f9ea800778402e580c1001cac6aa001dbe076e81d25001d6d0d76508040075ac29d94201001db9076d41c28001db8076d32e588241001db3edc5209040076c32e508241001da206bc80076855f80076801d28001d7f06ccc0075f8192e001d7d66a001dac076a01bb7001da0cb65109040076941bbb001d7dcb64109040075e4eac0075e01cf7001d772ee001d76)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x12232211fb6fe5f0002a8aa8cf81e0d9ccd4af8e90988fbc02d509413332622a72ad0a33213f5066e85c8fd8fd0fc8fe002d948410ed0e51a83e7067d81d41c419611363b53a5070f429d086012bd00a754404723143ba62a0612e98a8194ba62a0469836e98e0106fbc194adc9c46a8890806cbc1be5072dc1cb2072eb2a7d96c116e0aa71d981891e4180ef400a0064e41c352b637d3bf2a02383e527e38ab88888846c14d2e32952813e50e21f7103c41f26067072e87e03fb2a2012250ae0ba65d8cee8694ba52a04180ac9e70007c2b227a2a0181a6f7615c50df74036151014733b712068ac0084ba52a05d0bd07ecc02ae0ec681faf062f81fad07fd0ca418b400ab49dc2d09ec2c47f81fb10c1fae07eb1e3b276e7f196811640002a15101201fa56e96e700192c070a0dc09cc2c039c1a702710e407fb4e347dae7b196811670ec6538041fc2845b818ad1e407bf801950c411e9601d7a07ea94d073abebfc65a0446f36e207955b92136d8a81a8db54a041fa4001fe8731062cb63ad528134e3c006a643c62b043b8e07f95cb818afd8ec64a04a2cc0019c99499c1a640b807f87b27d96c1063fc1bfb3633730a30ba3a2fec6109043a8032984c127916c16a943a61b0650f18ac187ba94a046b46ac6a89075ac1f7b525181fbd7260629f63b252810da84380436108601a84b62b0400766e06af0ed843805ac2136d4a8113f07dc400b007b806a01ef0002a09c8e81222c079a84ec2a433350e8743804b12e373008a08a9ea01c06f5ae8713487db52a04bd4bfc3e428291f90ac1a4217a019f000e802909b8e8cdf4dfce841965009652604dec5803b195201061b100fe654805cbc8941e6336d3690a222314cb9e8c19b22f12f00696b51aa2fb0ef0ed8748043d21f714a810a08c7cc2985f802ea108107b9419e9001f4880186d007432104b079887c028edd318ac117a23707ec002e9cc8173a952a041ee01a20652eb73ba52a043a001cb943b4dece8ce84ea03c8bc48f088489d0e590a810ed5372f300a9603050a594681131079f0c907e0dcc36d952011262e32e577517c0a87438041eaa079171011dc22ee22a0e827c3fc37a07a010988b51d92e8becdf840830783783fb2f20e80a0901dfc12e2b700df5094ed03c51d52e4be82d52e9dc41bb42fc26d37b37812b12c36b06ae81df92b6010908ad2e0be53d01da412e2b500decec89ad1ccde8bfd2dcbe02cd2e1dbcca8aa8a8098c8b03e43d40255044163066436300954310438cbb41d4fd835d50e010a7541804df43d0007dbd9dc007db96b000a1ad28c00a1fc19bb001f6b5a800287adcaec6b04007da019a100287e061ac00a1f579c00a1f90b4007d93b6ff16c1002875b96fc5b0400a1c3b73d96c1001f3eedbf65b0400a0e91e800a1ab2e7d96c1001f39064e0007ce36dfb16c1001ffe43b00286506bcc007cd0193f001f33db7e65b04007fe6a5f716c1001ffd461001ff6a97db5b04007fd0283bb97ca5b0400a0f4283906ab4007fdc1c33001ff00a0dc1e2d001ff507db8007fd2a1f196c100283c07fc81fb9001ff1068c8007fa90d8007fbc183500282f6ed0028320a0b81dad001fec0a0d81eab001feb875dc3b04007fa4283307b84007fa0283207afc00a0b1bdc00a0ac2827061cc00a0981aa5002825b94ca2b0400a08c1abf002822079b800a0a81f6e0028240a0801ce3001fffb95c52b04007ff41d7a001ffcb95c32b04007ee42823077d000a08a1d258ac1001fbc067ac007eec1ca5001ffe874952b04007eea10e54ac1001fb65a3001ff0 0x107bec28a43fb4a64a51be0669899c3fc3e43f0af403ff3b606cf018bb4761682761d298ae59fc237e26f0620a395d54ad001684a51ed1ea064b129128d1f11e403728941d94ec2b04af8036550012ef4a40e31702be641a6f2a127f52046b078b81ef6a8d543a0400a1c41bf02730a9543804ddc293d0a87308043aa1ce016764662b4276279a96ec2b050c91c1505882c11f7654c21b05ce5042811ac369004ecced5062b51a13438005432104eec1b2d2aa3f03a713423e30cbc99c1fe13b41b12a92a80a2dc60a1a1fb41be726a0d95438051a80318848136d46056200ec5250419b64e01b9741bf100eca25041eba3637ec1ac7f32af238166004d4cd4347400a621304af88d0ab1798f8c1be11b6369004ccccc3309b4da06e02c4f911bd1b84f8207bb8ab01bed07adc6a4043a43b262061bc1ee322f006d41ae695ba62a051acaa44ec03e537c233062841ce407d841bea06ed10dc8b8633c3222af223072b01be907d9428ac1b01b3111b053c246b001ee907ac44faa56d8ac12a6001aff27c07c94197443d1e47bf001afe27b46a1ed7e17ff00187c06bf49e85e8dec1ab807f13b004a46c46cd0e54868133d0049cc9cb80afc484eed1b01fc1ecdd05d51b5a06be818792ef43448e07ce401d0c9811c6b46c0cecbd81f390097432041f7600d974504e8819222a21f807ce828a11b6bb25e811875a374a962a049f81f6727b2e93ee74ba62a047880061c85b9198fb4fc0ba4ef4eaccd10a8ea51c0fd51905a45801ee70a1f41f36065b1d2e94a810da7438044f69d2d4ac174a952a049d49e36a7b16c107d818c00061b01caf33026a1684602e83723240f46a036d07cadbe09a41f3f2730d0f90f02933068b84e49b4864ba52a0428497be0bc2800f8061a81cad32e3f506bacb80dc0c883c99f8dac688cb488002590c8107ad5ef16b42e09e42e81f67003d89061a01cab32c3f306ba4af8f8c8e03c028ea0f51a8070086805f0cac7f87f01eb47bb0a1c82dc193c0b90b8201f66076f49e000619c3d01caa32b42226516343b2e336d2ff0ef67b3684394370a4b81a292680d96438061f659281a7d964a07adbf16c137f7b60a1b763ad92811e10b30b2078a84b52b044b8282900eec8c0adcae4af0cecea4197f2342b32b42b83c93eb3ea3ec0669c1a273fe066841b340668802a1d0012251828e1071ec41be42f0eda748044884829f6d4e811b90b70a0fddc002be0688509e1f6d8a810a2d42e9db400fb2790eda84805ce802b42ac2752b13330e017a1fb3f207bf0f2fb181ef806daca8c442816d07bec1f37edfcb7a05089374db62a0400f7ed7fc5b0524002b92f63ed088e889caacdf8db0bd4facda8ce4bac2ed99ccd061b20a3107004b89c88e08a83a49b3f2a5964100aa5cc48dc1ff807c8c1ff75f3fc94319057dc02b42f13e82f22aa2a22a73342e60b666232f2242350c58c1f2d3f909cc47841ff307cb01bdd80288007bb1cbc1f2022a008c10a8cc8b902d1980cb4ebcff2a5b716c10ef0ed07ba869dcb81fc6f82801ff0002e0f90498ff8e94e98a84cc0b882c98f8cac588d95c3fc3fa0f70ee00fc655043ac8c0697b5ff1ac194db52a06a52d4ac107a0ed7438043b650e01074bc1e5d36d4a81624edafb9b06a5b6d6c107f981ee1a8d964a041ebf723002b4ff4da0c94adc29d8cc40a2c41b22064b46ec6e8ea8e981ebf07c941ea906390b88ae81eaa0d97438044d8bec3e0e84fc0037295410f20ed) (cond (Nat.blt j 15) 0x10b70654642ec3ff2a0071c41ca852d0a3fc18b82ea2c03f2d501edfcb5a0763b2d681303b61c60124bf47e47d948d4a949c1c6e2ed14206184984292433b0a48800603d3a01ca3edafc5b05307d9952a58a8100cf9536a4a81060e828fd01b43a2762938c1c7e0a3d4b80df0287343e0075436053c0fd01c6652237c3ef1bf76b438481df9073b9480ff4db47bccf5536d8a81ca95429043b550e012e300ed95405cd0433707cb8036a5581060cd207cf3b7ee968107cf006f8729060ccb880490c4ae402550941069d4192e3b01ad0948ca848ad28c1860010ccf946d5d850b9020942f2b7069d0a2cbe50ecebc192d1ac2aa30af0bfcd90f88361d02012fb19dc5522b3f94612670a780ad4508af82821075a03bc1a3d00192b06fb3fb6a5a413340eda74b93b040069bcea819282d0a8ac869ca950b851872b73e01b073c4290ccb41f23075901be922b325010b4efc6bdced0a0a009654704025950814272af069b0361d0601007541204bbd0c4e9419231a22a0fa9541904ac4c84ce0cd5c8c190ff029b62ab10c98c9c1efd0608c1d3eba9fc6b04dc3b7eea2810018ff6f86e707fd038800a64623f90614c53f52e82e60096521052c1ce82069901a2b07e8d2e81bf106f8cdf8ef07ed2d81a314371b52a9006a829032e42e64af7397d180fdc6912dc28cefc8bc8b0fe4f94f88a9cc88407e9c22b74247612a81b4001fbb062a0fe92c4ed81c6300f742890f8fd4ea0688fbc8cc8a5b22c4243e03ec3e332014407ee832232a54b373f432068b81ffa068a0ad92c0207e94fe4ed41d2507e84fa81cf23e41b12a6321260252f01f2b2006ec1b97fa2fd00de81c2b17706898182a3b81f74b1068b0009a3a52293e0301fd0ecfc81a3e2b24b20a2cdcf0ad41b4a88182a0cbd802d907e43a3f13a417e1ae0c1a3d2b14b13fe0a2c8a88ad01b01829fed952904bd002233ba2fa32c1c6acbec6b0ca953e622d3fe3e94383ef07ed054ad42c186841c2706284a98a812a8333d07c941f7f3f33af073fc1f7b23aa96dc2b052cc006cd5fccbd87aaa5770ac107df12ccfc08dceb01cfc00ec47e5216f010ccfa819fd3711fe3b52f532700fca6504694bd4698c90f8d0990a09e85b418203e70a68829a308b06cc4bc9fbc007bf81b386b50b000f0744303e737a4ba4b743443322700b6325041a214220a5fc7d929108c54a64a54a8068c819f906efc43211a32770a682136d8e8116906f8899cacc03f2a5c11a02f006b07be81b346b10ac010c0ffc7cd2852c419fc1fa1e606cbcda4017506f42b4b2067f4a375085cc5fd2c07e47e81b8ea8006e4b422107db0937416e10207fedded306fe47e01f253af271001b50a52c019fb16d2031ea2e23e027737342d3fc1f047e3fd10282a7dca8ba45f6a76d9681012b8308194ab4aad1dd1e1dc1d9804263bd6a637042a3f91ed47b3fa4ad067e0ba8ba5c2b8012c11b88a8dbd0a4fe07b11e8fe52b0c9cdcc577638ae4ed802e548c11f276a07bfc28a83b24a91e20fa2f61780a297b7f2628112013300199088ee4db0c90da85981b3f062f91e51a41d214cfb5216b2793e6292b12a47e47e829720e6102ea54e0177228ad47bffb254a41766 (cond (Nat.blt j 16) 0x13f114297a351f8bc81ff83a64a54eb47200964270429374a657f077d1ff55b83dcf99459082815aa47232d136739510a04027461b10fa9efcef0fb5156f33a2d7a028fc3b35ab07aacf8ce9d2d4ba43fb68e01324063a3fb65824136c3e30a5a818e937c013509c5560e56c57c06ac01e264a73fd3750a9a4eec9c029ab00ba8470453361d7917894e94dd69d1a91a01ea73784b12ea321062f1280236b0639429ec36a5300a5a01fc297c0639c18f401326f58fecee465a64b02836e94e012ff5e207a951a0cd14d54dd7804071894cd4c4cfcc07e92e97252c16c18e0063e01932064d804c296e0a5b4b992fc026b3b1070f8cc4025084c15bc52d5a1baec94a0474aa00feba40697b2528153a962a043fa94e0100606a8cb882813c4af90f802898c70a542180436950a015b3daec95a04286a00346600446700423d0095422040092d804b24642347e04ad0af0a74ae4693f033607e0765655428e7381c2d063fcf8c62ea072ec296906488cd01b81923079b95d419fe26656b2c233e07207fa41fb6071940202b92b4fbd40a398d070b0f88cd418fe14ba4192106d075892c518c8cdefd2b0298fc0036594010fed658041ec1cd5891981cb8570079ac037188410f03ae074337063fd5c49881be05730623310a6c81faa07fc41fab077072cc1fb2004241c280aa4a94ad40184cc029b143f22f7bb4a8464079071560539641a0539d1d51c8706c895ac18fc3352f12f04ab0a5fc1a7a53707daa16a59281063842a2d3a2012a81d81b94f4ed022e20a4c91cd1895a4bbc03b30a64a532d1418f607090f9cc0a2f92a41d41b54f11810d018f9073d418fa079944072c95b019f523d562065a2d53b0ac100eb8550400a34a232a0818f3063dc1c214a607206a53943d46c2ad062dd4fc19630080a24a13294a54372277b34a007a10dd4e98ee030a4f0c9dc8018a2062c8cc4a8a1e950e8137b07ea41c3f3133ae0128c1bc19d4d8aed1b11a958922e83ad43b0a4ac036e3b307f47e3e01428b74a206e06653543910ef8187d469fcb5429041caadaecb5a055941fa407294047f09306b06353207c47b4364312217ad47a0740ce3d1981f74072a01bf6001a94cd1f90c0881eb11e41ec1cc1d028b00a4d149559c047d42f1ff7ab4784333343a707a4793bb3bc0a2c8606e06607e841fa214ec152e98a8137d22d0ca901d2d2b400cb85705090047a066794b41dd1d90c50e94dcde83bc1d6c0728c00764753b70a2b8d9d1e4195d52c4303a806b94de8ac41ca242453e073941e3553c22b0737818c18004780754308050a47e5e9418d3f00190c84147e694a41db307347242d47106b3ab7333223a57380a4e0e987fc6430906ea3256c16eb0a4ac6f91c7b6be62c100d811c9e5949549c1bd1b90a50907d1e811b419c1a0b4ad0a4a01ae81852fd10186d081abe07d9c047175552406e46d4284231f377f46c066733062fc9531904bf01875061ec046f4211f177d46a06c0646d352246b426212a81ae500a965004be419148c29240a7543804bc10d94b0ac90dd0c4ed0cec3b69ce0110edc292300a87320428f3322061dd284186a85db64a0400664653bd4693fb1eb77746478badc8018663602f506ad4033437946850c4fb4ed 0x4008306b0a69800d2e800cf940096bc02a0064067755ed02463665d7d17c95a559fb6a582415b647707ad828a93f64e037b33007ed420a49cfb829f8063c8192d56206590192a064a0006227e0656d5e44556d52fccbd2b97c81eb537a5f400a9545057bc28a736334fd8dfa16ea52813fe0649c1e65077941ead2a5369065854fc1925001889ede7442d85a60a5f504a12f53a967b4a8520472157f92a568c1df800642100402a589413f0064dd8f4fc85b82939063b007db2782155a33e03ee)))))

theorem ok : empty (outer blk 17 700 18 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_case2Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H2]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 17 700 18 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v19 : CC8.value h 19 = h 0 1 3 := CC8.value_turn h 0 1 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2492 : CC8.value h 2492 = h 9 11 12 := CC8.value_turn h 9 11 12
    have v2493 : CC8.value h 2493 = h 9 11 13 := CC8.value_turn h 9 11 13
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · revert x0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1656]
      cases h 6 7 8 <;> decide
    · revert x1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1929]
      cases h 7 8 9 <;> decide
    · revert x2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1383]
      cases h 5 6 7 <;> decide
    · revert x3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2202]
      cases h 8 9 10 <;> decide
    · revert x4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2748, v3294]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert x5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
    · revert x6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1691]
      cases h 6 9 11 <;> decide
    · revert x7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564, v2492]
      cases h 9 11 12 <;> cases h 2 3 4 <;> decide
    · revert x8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2492]
      cases h 9 11 12 <;> decide
    · revert x9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 13 14 <;> decide
    · revert x10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18, v19]
      cases h 0 1 3 <;> cases h 0 1 2 <;> decide
    · revert x11
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v19]
      cases h 0 1 3 <;> decide
    · revert x12
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400, v2493]
      cases h 9 11 13 <;> cases h 5 7 8 <;> decide
    · revert x13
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

end OMACombCase2


namespace OMACombCase3


-- Machine-checked case refutation. The checking framework (CC8: premise codes, mask resolution, trie
-- database, token stream) is copied unchanged from the merged sibling proofs by `fastnormal1`; only the
-- pins, the certificate blocks and the final assembly differ. The certificate was found with CaDiCaL
-- (LRAT output) and re-encoded as linear resolution chains.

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,false)],[(3038,false)],[(19,false),(18,false)],[(19,true)],[(2493,false),(1400,false)],[(2493,false)],[(2749,true)]]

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
  (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x42804e8d384d1d06878f007d08908d88c08e89a89e88c88e09ac9fc8d07a098c9e42ed71aa1ab1ac12106800dc98604372612010dc98580437260e010dc9728043725d2010dc97580469c4d04986a44d86bae1f18ac1245bc5cc7859643a0614e586c107d13007512f0dc87580436e1d60112741b4721f992c1008f48a89c4890214c4201184b44c84bc023b26f2241b823326923a07616006d13e0dc87480436e1d201134295071c87e62b0402241fc26b2221b42360dc8538042981d1400cba85045841dc59437210e011281670c02a1cc81545904a05a04a84ac01f92661ff2321af22a260231879643a044e44dc4d44af6e7f9ac1068fe643190470a85428044982a108601b84c62b0721398ac10db843804602e17192c1c85e64b0436e14e01dbfec8a0401ad22122c1eb1e92381ed2241f12331a12231f31ef0740baba8c64b0458858c5943a41c81c436e9c2010dba7180436e9ca010dba7380436e9d2010dba75804036e9d0100a87020402a1c48100a87220402a1cc0100a87400402a1d481879610a061e588281879650a045800261c9410b70660098735040261d1410ab874963b040261d541875963b07b7184241edc620907b7194241fe6210905c983e62b0436dd02010743108041d4c4201ba8c61b04182ea3196c100e64250403994941cbae98b0610e586c153a821a0402a084010a00640fecb78042a10c2010dba538041e01eedf255281ba5c64b041dd50e582c10a54218042a150e01854962b04013c1bb1781a21e21e717e1b31a01621b2130079dc9fe6b041a03c436ea1e010b50b70b90e206b0a8742804381d0098727041c6086582c10f8879652a061ca582c1edc6529042814361d658ac10a875480470543108042d10dd886810b20ec0dba43806ea318ac143a821a04016c12054a873a05d5258ec10dba548041b4016e17e1ae0a752080429d48601fe6520905486582c1dc9e65b06eb254a81003d436e8820100ba72504029c8081003c44ac5cd085d82c1009742505207d40036e910121a760a0436d08601ecba76906d325ca810fecb4804017a0f016a17f132edc640907b7190a41217640a04d0b2004c83904d85985d85ec4b81ea1d2582c121a740a0429d082010790dba21805086582c1bac972a06eb250a81721960b07727992c10a8fe64209061e590a810059c2e03f85c05b83904ec4a05a84804985bc4884e81cc1d03f6e8e01543f6e96014c1cc1d1200fdc940767f71a81dc98769057075bac983a04182eb25d6815c1d2e9718ec1601d0294c4201799839651a05d4e586c10607bb71946410a87538061e5952810607ae9f196c1875964b0418029d50a0165421090400a51340e113d13b1300b11251280f50ef13712113c0f31270600610620630fdba78043f6e92010fdcb88043f660e0100fd98405aec98769043f726201edc976904037259417ae9318ec17ae9f18ec10a4310805d7829cc42017a0e590681873961b05e0fd873806e0f18ac1bac974a05d0e586c1839642a07b71906410fdb838042a1d0e01ba7c64b0403b6e141874962b0761f992c10a7421807990842410019c3fc3d83e03e41cc3a839c2d43a43f72ea0100fdcb4043f6ea201cba8769043fb25e010fec98804ab9fdc6a07b718c641ba8c63b042a0c42010a83208060e588681983c62b0771884241002b01e02e83bc2982ec3ee5ca010fb97380725c842410a872180661f18ac1ec62109061e588681739621a042a1c420100731020402428402ea5cc100a20372a62010090ba0a4b9dba6a0401c288036ea581005000003f0436ea62010000003bc10b000dcba60402c18c1efb6d8c641001942c4026194c1001942bc026190c10018c2bc025d90c10018c1dc258c8201001841e0258c420101f0a700986330407c294026188c101d0a5009762304074284026184c101b0a100976130406c1f4026180c101907d00976030406c1f41f3b661da4101e0747f6e7b5ac101c072776e7b1ac101a0706f6e7adac101806e00db965040581b0036e58c101406a57b6e596410120684fb6e5924101006647b6e58e4100e0643fb6e58a4100c06237b6e5864100a0602fb6e5824100806327b6e5da410061c03b6e5410041403b6e4c100000037c15c000027c1fedb96904014600321030400c4003210104000000bf0400002bc10074003261841005400325d84100824032e59410061c032e58c100430bcb98769040000008f0400001bc1000005f07b72e5a41004140261d94100000007c1000000f040261d8c1 0x4ed8ecccccfa8e844f05acbe0d2f63889a1ce58ac1008743606a1f18ec106100a87430401d0c8410feca8804aca7e64b0403753ab006432504aeae3190e810c03683bf3723a81371382b817b0b832080402e1cd0100cbce94dbce9ce80ed8c944f42587e0ba0ba8ad479caf8780af45e4ae4a8803a637f3b53240dc6428044dcaf05e0aec5dcadca8003ba2ff37d3b33a03703ad36236c36a36e3b93a52fe3743a43723222e21292e0069401b42d0afc1a83cd51761f806b0e14479c5f019039d41ea07407534a9c4a8588b2f11bd09616d1675d826a1f91b9644c47903e07841dc1f43f0595a6dc17d26475e7c18018418818c03a832b3a136b3692fd3213733a313900dc765041b81bdce590a81739652a044b47803d01e44cc371952010c688695cea50a810b823e0b60aa00df8dacdf42d89ccabe169d0e8116226e0a7082e02a42dc9d02a09d4037b0b50ff0b30780a727327400d98decebcd88ce0ba0ba4406916b00874340449c4b003ae2f62f33a83223363783ad379364602ecad01801a82a0ae032e52e62bc0db8718041e418c1f4198b9803723642f13ac3763662e82f42b20a66dc1ea7560b90ba2390dba848043906e05b4010c85017436002a5d4810e11780770be07400bb4ea0e84dacce0cf0ce8e9ce88dccbb0d88dc8d80bc121b80fecb58042d0ab4ab058da00a98520428036e1ca0113813200db8740436e1ce012331e21a213e873960b0489478c6a44fdf0650e412db7c853a061ea50a8187a954a045888a550e586c10854218061e950e81b54c62b072e950a410db543804036e950100ddcaeccacafcd88cbc02a1d8c10a21f487a963a04588e73a961a0402b82bb2e732d33d32933e36d32527d06d0dba8280402a608811af0db82180436ea0e012c9d036ea160107c20412e1fb24700842160419420ea1ef26635e39d00ac4c88cdcb80cd0c98cd8d98bf81949dae1f18ec1087320806dcf18ac1087310806e325d281743962b041d07cc02a60c81381a436dcc201066687b80250c94114795ce590281839640a0510db83080402a332a3392f732962ea7192c1b8c642a0616a50e81421650b043ac4f47dc1f8f0a91feb75c64b0421d50a0100cc4becab0a80bb8ba8ba0c8ccc8bc0c889883d04a1e06d83a721a06169c86810b8310804020c40810db851806e31d0e81b8c973a04e07226a739641a05ce594681382fc4cbf99042411eb3c7a93b8c654a047b4371d4e010874218071d7992c11ed1ec009c4c88bb09e4bccc8c032e1d4122d0e400dba840418c1d9042010084102047f836e042010a1b8c621a06e31c868108742080449371f98ac1b74c62b04371d0e010db7438071d398ac1dbfec7a04023f2f92ae2aa26e23e2e52b02b22b42e42f42624c4f84801ac1b215258ec10f684a963a0520db85480421d042010a9ecba969043fb2e201124b8c972a04b1a0287f7b7194e41b84c63b0524d40db84280436e102010db8418041f94849620a0541a913e0eeba7c62b0570bcb75c62b059008bc9e8af4a809c88f08b08b8ad4a88a90ad08cae325d68100a98420612594e81006532704010840411b206c749621a047ec19003194941a9dc62a0613718e81b85c63b06ea7196c1b87c65b04361082010d84108041b212a54a8184a721a0612a4868117512aa7dc62a07b2484241087521804036e9d81b75c92b0436dd4e01007e89fca949b0ac49909f49a08e89f08903b41a53345fd5597603725ce0161913e1e61611c210c42010043102072ea10e410a8410806125886811e33157402332752aa23d2611403190941ec64319047801907882a1cc601009d08dc8f48bc9c47e48fc9c8a988ec7bc9a8a805f86885982d0037219410e1741bc37190e01b87c64b040319514100a8434046b86c06e40318c94140c0a813b) (cond (Nat.blt j 3) 0x4fd5094bc4299e360462361007542304da44e401d50cc136f4402e950413696e60e81a5b873a0696e10e8117f2f91bddb8e64b045ec01cc40012f943d0b8710804dd61e508681b8dc94a07b2e50a41ec943190696e50e81014813f52953bd3fd3e53e14b0fbc1d94dd086810fc3be435232d7992c12419404ec4fa4a24fc4f64f55315290098743041b5a3e236700a543404ee81c5d4e50ac10f7430f642109076e7992c1987e64b04ae94ee50a812b77773fa6281cbe975a07a5fd92c1013f93c52cd3ad4992f53c93b4018840c1edb61090418480dcba48044e46a4b873a0690ed86c1139274547321a0429504201013dd18d2c528539d1f53a92d53e53f53c93fd3d93f93a5b0dcba58044cc194ddccd0efc02e1d4810dcb75805f00b875404372e9e0100ba871043fb2ea0100ecb9504f84ea0f9c3bc02950d81129005432104ebd90b8543804cb09e0f80cb8bdf2df98ac1954e62b048fe98769072fa616810dcb538054ee1ca8153b721a0661c84241013a92952d43fa61601dcfe95a0661f98ac10dc543804ff15325ca8137301a0804ae4664e34344284624764e44a84ac4af43646c42c4a768eb83fb2560100fec94076ffb26813a73743e63e72cfe0984fb0ebcde8fb8ec42e4294c82013b53ba07120e843cc2e1d4e01a9b875a042a550e010a5954c62b048ce61f192c12ef0b8742804bc0ccc04a34610694b84693ef3ee2fc077307dfb19502410793773b3010d51a51cd2891b50c519d2d90fc01d884013ee3eb3f02a83663f100a731504019084c13ed00a87360692e5ce81a5b973a04ef4e84dacefcbd930fe983804eacdbba61d524136e987c65b051ec654290403f41b92631362e7012a52950951d5184f9d1d92ad0cd2a90f43c8ddc8c08bc8b8ecc03b25d4150031d88013e0ec7210904eda165886810613b3c97e42b04b1f72250ceb09bc02a1cd011fd26000fb119d1f51811bd1b8ff8f8128d0d0ba419c2afb25d0a4117d3a81710f423f85b973a0403f99141231fe42109054dd8868117506633e702c01d508601fe6542904043243442c4303f63b83e443f4754671f12a91b62e01ee1a40854108047bd51d886811ed0ac37fec97539042a88d4a83f994c641011d51c50ed1dd0f50a509d0e91c0efceccfe51850cd0bd0ad1882f8d8c7f07ec7e8dfc198806518020c850136e07836b1ed3702322793ca80a860ea5ca8107c0a612707d073a8b975a048f4bb41c48cc1c08d216e5ca8123517d2a017b2b700f911c90d91c11b10d10d51ad0f50e8ee90f000000bc13ad0b833d1f6060edb876905e3781f0126129ec9731907b2e1da410e837a13a3790e412100dba8204dca12a5ce8185a973a043fb6a2012261bb0610853208049b325f98ac10a97218054ea5ca81278ba5c62b04bec97549041d485d5028126e00e652707f9950241437652a041d950a010a974380403950941c97e54b0403ab3b93773bd425642a5d4e0106c5d4dd90a8106c0da52180498ae3150e81da5e64b05d78abc9b02f315398ac10bddbfec5a0403e93fe361131120130010c10b0e90dd90c4fa0ff46caea718ec10a93108041dcbf06d4436833e93c621a0428c3eee3724e8100ec50ad09cfd50b0f84ef4dfcdd4fc1098ebcfdcda46b41d0be46c46c06bccd4c0543208041d0c8201084320804290c82011312261632f70dc8548046ec58c03194d412ed1211e31ee23022ac85e62b048c42a14860159485d82c10a975280404203fc3ed3b24213ec3e53fb36a3b83a433e0692ee1a71a61a500ca97004ca610e58ac1171061796839652a044f450632293202fd2221b2246ec3e42e10c2012e42b1227348c88d08d88d550dd82c1e65430904e3403e63f93f537f37d3b53373793b13633be3f43e50622e717d1b316c17f17e323c97e64b042a5d0a010098741049c46ac02e1d1010f100ba843042e1086011fe00a84320610a582c1239bac654a0403995141c97e65b042a5d5201543761b0489489829508201a5b874a049fc6a06cc7bc6b4033d (cond (Nat.blt j 4) 0x11bb135a85b63b048d829c19802e610811a61a70a24e000a8744055dc2c92f82e02d0fb4fba12e54e813ef0a3849521a04067166e66c67067267963d63c62f67862d6616640087540050d02841e1c743f61d2015284b10730741b31a01a117400a98510510a952180418c2b92e15c12dd1d21f7256810b00a50ac5640ae019a999199978d9c98956e98dd7fd8f589d8ad8f94912b43a06bc5e801d950015332a23bda75b62b043729d60147b6d90a41570365a74c62b04700a8746041855a023f53f44b85644b10199198d7b98c98a01d41a141a81751761ea1928c2a15060126f16b47cec973290612e5ce81019818fd8ed9858ad6c19a1891090b4f94a20710641a41711720fe5842251e61f585b974a043ea15201017ecfb6a3725e81754962b043f6a16012e6a85b64b0406376355f25fc06971d17c0f659123c1ed018dd8d18a57e58c98d98e188969d7bd7d57cd8a98f98fd8c17c57ecfec03f6e9010677ae1ff9ac100fdb86053b51d8372e0a0100b9822051e165c372e12011751621630ef4f853743600b8741049a10f82f924f900b754104e883f61d60187dc94a043fc8a87b64b06a1ff9ac1ecb6429043ea086011dd6590a8100a8524046f006256235e05f96265f85ca2c5a84dc4c53b002a1d5010f9229a53b61b043de16590a810053102043cd4ac2a144201859421a0405fc5bf6265b95f15bd5fe5f25ff874961b04f0dcb8580402e614810dcb8380402e60c810dcb878044f44a84ac2dc21d50e01007541606a1ed96c10075210043f6a1e015314ac4fd17f434433a8dcb5a0512a107607787b954a0549bb2e54a41077017e16817884d04846ac252f2005ef5f75755ee5b15e25715ea5a75ad5f65a91330fe0ff1201214e10fa0f44a816252f52c53100b8712052990d42ed4c402dcc5410dcb71804584019484c127200b8736043c02d0af93892b14810dc5d0ddd3b52c10b12c50d12cda1750ac176017a57c57a16a56e56956856ad58d6f16ed7917c16d56d04b43e03e86903e43ec3b92882b50d0fbcfc0fe01d4c820137b2c7987a0fb43ba92e14e810da8748061e594e8126c071b85c62b04c9c2c41885d47a02c909aa3725681879521a07b254ca41edb95290692e54e81016dd7995f16c57955d85d96c16816f44883b43bc5e43b82890a50a0f91b0e3212d874a55869d0dd48681005210305a851960b072f99528106643b851a04f013f15d17816c55e96a96ad6dd5e16fd5d81f03f02f55a43b62b052bde0e60e81720e74223bd0671623f7006421204ef50821d6586c11ef07a46e0065427050c87e65b041d661f996c10b75218069edd4e8100b7544050edd4681427f652109052982dd086010dcb438052992c43721ce010b87438042a1d0e54ac1e97f65b072fa5d281016916956b56b15f95dd5c16996815e13c4032d88c10e80b50b647606243de65210905112f0c75218042dcd98f90032dd5c10fdb87804cb6e372568122dec9542906a2d50e810e94b1a95b62b060e548681014d96895e54e96854c95b4a1250be0a90ab1350aa3e53a03a13a932d44372dd20100b87320402e1d08147243e470a7b853a072e3996c100cb855079950c641221a7b543a04057953f4f94be57852953356353d53c5645700b50a00a212c0a13bc2ce004210304b421860b05084ecc2a610a01234435841960b050e09191d81a46972e3992c1a7b943a04d4640dcb73805cee10681015a15c14d94a94815bd4e959d4e148958c2b01dc1e0ece1d6582c1421750b04ea90b50c42dd50a010043212041d41d90d8372ea2013fc1aa3fb3264a000b872206a2e1ce811270dcb728051d72df996c143f1272ec3a1014a94a54f5a51c078014f15953ed3e54b53f54e93dd3fd4a54c14bd4e15914f42841b803b2e1410f706e067061 0x144989ade1ed486815370064327041f8a90a896941e09bc372d520100dcb54041de1ee50a8100b9540043fb69e016202f9a54c62b0443f857b572a74b63b0549869c3f69d2011b907901ca1da5d9c5ec5b85bd6a96a4ab036950e01da8e65b04cf05d76bfb168101d99d8dbe9cc9ae1db5c81cd1c89ca9ce5cd9c99ce1d945dc5b801cc81012322a9223424a87b63b05a9a1ecc8681217320a059fd49402d90d410a732080498c9905905941ac9c49c89bd8a69d6d92c12674f30da8758044ea1ed506810fb46d0ff5a933a63c3a000a743405e22e1159f2cf98ac14f7a7dcb3a041a0601ce5ce9cd05a97cb2e7f9ac157adafcb8a069f7252810fda7580407346e86ff7207337247276f672672f6786ba73c6f807723723816513813a2782652661f22395ed00b9732042d8aa8ae87a999d9a18ac7d60ee5ca8106600b8751060edd46815e55a906126653b5724a8ec9751904da4b90da83ea14e0156d1240f038ad0025d0dc13c072c6e06f87256ff6fc6fe6f772d7276ec6ea6ee7336e672b36b3ed1a927023b06b0ae0b006f22f2300b113d00dcb82044cc4bc4c48f08f5790df41a4b957801a18fd981c7d6920ed48681503f69ce010fda838041f02a1cc2010fa873804a5314ea568a8fe65a0403f6e1014b44b36201d6c849d8a84cc3e001d0c0010074310047d14fd58402e150c10d7aa1f72d6811221f601bf9badba898c8c08a97943e87cc7ec7c806bc6ba6ee6210ae3e15712fb01ba5ba1b85afdbbdae5bf1bc1af5c91aec4b848d157626122e23352fcb5e62b046cc6908a47e29f72d68138d2d5c96b5595ced08681565cb4e62b055b29f72d2815646205f75fe5fb01ad5bf9bd9ae599db85b89be1ba5bfd55ac12800dcb8404cd45b438403fb68814b952013b6a1da41dafec8a058c12bc06ef6b06f96eb6a66616b66626ac6be6f16e26e46b46bd6f36fa6646e56b23d89c48c3e0d902f52d93f54907ba0ee50a815a307307550f5a662583b721a048d08848987f402e5d40117700b9742041a60ee54a815660dca838042985a47ecb38cac7bc7c01c42e82ed4c86aae76a1a815836a1ce01061ca8e62b042f83d03fb296013e643b0a30a0081cd2816b0184f9419806e66e46a36ba6a70f80eb0ec0da85380533cfd96a14c9796971d0e8160fc819406e16e36bd6286b46a26eb6e467e6786b06a66336346af6e56b66a06a46b70097325055e0cd41f489c7d07d4c88e909f45807ca9ced8ac100a9736042a4c82010dca7380418418f6e7996c11e11e20630ef0ac0ad5240e20e30ae06a17c262a8b953a06a2d90e810b10e70095327054d10b81cd00dca8580402a14d01853b61b042dc2e216dc86812c36a0860107d00a8526042811e538040da85480436a10e013e34e84ff01ac5889acd8919d9a959c99f99f59d1a901f51d87d85c06f5aa8b974a050a96c2a31d0e814751aca5b942a05584eb41a8ef0369d0e013806ac6a867f1f11be566072253bc78d2e0062a6b466067867067c6ab5fe67f66c66a66e67e1f016a3910b700a86340402a1d8410641bb23f541c91889a95baa2dd4e810da753807b2dd4a4100dcb7406a372de813a20cc36a2e552813fd32f0ad12806a3305365ad167019d769ff9ac1dafec7a052b31d798ac1019f99f17e5a999bd98d8dc2c029429878c4f4f88aa42ed6d0cfaa2e5ce812f1019f19f59a58c59bd9a19f99e17b57857bd9c06806847846b86bc4ed4dbb6d94a410fa4af4a74604be06706648ad8c1829cfbc297b25d4a410600fda84806a12d8ec1a8b654a04fc449806745e967666767e63566a677))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x106200183b06098fd1ff9fb01863060b82f018627ac2f600dba4205636019bc053b672306821a750a07fb25da416ea6ec002e1fa0fc0182a5e95a3775fec65090485d9428101f942bdebc1825060a018327f97ed060f418200b17f70609dffc18217a7060f1fcc183472d6a128ee5da9da45b13d19801dc1e01e5dd292e60e813ab33a490f8025cc9c13ec6796666e84ec17677000b87210578c2f76df98ac123706b6aa128302869361ce81a4db73a04b4ef33c754b63b059e59e04bc01d4c80107e01ef0299e99f91fdddf1df9fb9ff9fe9dc1fa818337e87ff7fc7ec0a40a87f87f6060ad8dc1b81bc1c1dac9a12cdc9d1ac1c4be5c945bddb8967863a7245a663100a874204999885c8a9ee54e8132f335170a54b63b05a88cc8cc518d9d00261d5c167262f67f6372615bb262db8e65b057893942d01841dc3fb692010b9a4db53a044ac1d807fd7b87b47f47e67f607e77e7ef7f07f27687bc7e0060adef9fddf89f901f1dd0291fb9a62f0662600691675e706a3200670686270098327059a5bf9bf02c7fb190e41987c63b05990c90c95d801b128113ec72449ba18d802a10c0166e3d7f989989dba58bd6cc02a14c016393473aa63f141c92abd950c6416f566dbac954a048168ec9f65b042bc901ecdeac1edeec18227ee0777fa7e56f66f4237fec6539042c98e58acca4aa52a01c44802b407bb7eb7f87697e30796ab2f44bfa8b942a04ab802a0848116232600dba7205a9daa82a7b27d92c1daec98a0407f27b57e57d8bcdf8c89a94aa52e407a20727e27ac06c76c7bd7e57367b27627f97ae7b47e406a06e7be7bc7f16ed007431304ef00261d1c16256e90b54772bd7325fb496cd62ec4d42f31d79c029d4d0100a754604a929ee10e815f454ae56882c19fd2ac61c8242829f6d0e8130b01dec1adeedcedea5cf5eac195d95ed9eb5ef5fc9e95ee418c19dedded5ef9fa91c8ae1cb57d8d5ae44b9db99b902ad0a98b8e3cbbbfb1842414dbf5150be5267c2dacc2b0bc95fc2b4798029d4d814a787b421a076bb2e2811a51ebdb4e62b043fb69601854b93b06a36d0e8162f2bcb43c61b069772d28101ee5dc1dd1e8187bf77a73077869ce9eadec9e89df9ec1ecdf9ddf1c7ac5eb00e6325076e798ec10b93208047e403994d410ff5ff12012263557f00e643504adea2e50e810094327059adbb0b9002ea0cc1db8e63b050f8a91be5ac9ac0ae8aedbdb2d8842416213616205bda54b62b058b17907b86c802a14d812875e25b956f0ea8748047b8182a3b2d681db5e62b06d4f18ac1a8db53a0407ad76e2bd2b32b543900a7436069ee552810077aa77522f063439daecb5a042c1d009739725fec63190401dcdc03fb19410057a67a5fecb9690400ddb403fb718101cc5dcc26e00c077f77d7a776473e7736f21b11a61a72e423e6e06b66b41236e14616e375b88077f77e77c73376b76f76173d7a673b77176a7a077a6ef7696f177273f1211241b01a31a40751a72e32b02b123d2ae6381230e206c07443e79c87b953a05aec95f7657a57a16957d56b54c7b254c6411d6a15856fc5a01ea9f7256810dc9548044c06a110fd8538044b0d0fed8780523969d0916e05ef617992c101cc5bc5cd5d9dcadb99d8dd89dd9d85ce5da5cddda9df9ccdba49e89ecaeca888d43e43ec1901b10d941a817f0ba59ad21ee54a815ef457855f56945cc37294e015bf5ec (cond (Nat.blt j 7) 0x46b9a1debddc9fd5fe4fa9f81de4de83956b4186d47e1235ed739006521204ce5d80186adb7e65b05f9036dc860173d42642773b942a046ecf856c2df250a810a41350018b81a2063cc1878061b018f4063a818fa064bc18e6063a069147737725621210bf0fd6e96fd0ea873805cc819018664b27671002e5480100b9527045d5df8da41828060ac182d17a5b07645b51745b30018f7061d018b4063c81868063d85f81923063c018ef064ac18e206391cbcdbdcd90802cd053e0fd4af76476f76e0bb5a30618d1d03e5b95be52a018382d6bc932a0ed5aa3f007f53819cdc99c5e4182c060a818270608c23680018e5063d468c1922063bd477c37712837d43b952a04de2d3254a817a6dbe974a040062dc1873061b212594a81438652a042c00063bc18ec063e418b4062f818ee176063a018e7060c418303231f37bf361775fe65109048bc8f804b217a062a85d018e60639418f9062f018ec0765438050bbfb1952414a40f223b57e0b9543805988025509c12fc76f1ed0018a50639c5bc18af061ec1839063d018b5062e418e8062cc18e1063f018fd1750ac720060d1ef94c1bccbc4199cd1184195081135fe1fd0ade96e5d2813ed7327b673446125abf6e398ac11568f6fa61681dbec95a050a403fb25410018ec062c418e1063b952e60a8157c73442853b821a040063ac18b8063d018ae062f818b02f04a567d00db85404182857b7a054b972a040163062dc18a3062ec1879063c018a7062f059418b3062d418e8060a0533466864fd1ec9ebc2815a02f91b5ff4881bd1fbcebcef9c9deacecd9b8bbc48e0ed08681124123128a5db43a06d0f18ac100187513f062c018b8062cc187f061bc18ec0629c18b5060f418b71631650639018b154fc1eb81f53a9eac1f15902e91a5fe9699bc36e798ac13e70fb3757657767285aa00b942005dc4372d0a012d0acc4b20dc7408040321d0c100cb74104eeb73f21e8153b742a0403fb21c13f6e87f64b06d71d0a81dbe875a04700187c061c818a40628c4c90c0ead6c4ed16cc0061e418aa0629c182f0619c4c418a9062f818a2062d84dc18a376936877942041d4f186c14a6416c4ec5090ecbb1fd92c11e53b3dbec75a04ae8fb836d48601638b5c942a0599c2f8d00187f060dc186b7f5061ec1821129062e418a4060a44c41861060ec18a3062e0187d77a6af00a9756041a12d499019d3acab1bbddd94bc2959c5a95bcdfbdbfd9bc195bf8f0feda28043fb68e010ea00dba2204036e8c8100dba5204dbac873a05dac032e954106376b537641a07fb1906416e30db95ca1bacfd58b36fb2628163b001871854c62b054cb6fb21681533001872061c1fc818aa7fa122060c818a9060b018747ef7e165b95bc576f0ba4c62b054801d99899d9095ed86e0e902e040ab7320c2b8e7bf6def9cb4d6723ef6e5722459a13984c62b0544c006294183906298183d0618418710ff06773277d7345627bc7a27377a55fe7a37a773137a7330ab01fd0182e0fe0629018700f80618096e4280260c941009852705e806bac984a042a189c02610d41062218430a05dddc99d0e582c177b0018397ed0609c187e0f7061fc1837060841869060edf9086190281fec640905aec03261cc13e239dddae1dcdbd402e5d1010b9421804369086010098427076bb212810a984380610f186c100183a7b9060b8183e4eb6bc43a982a05ac407fa060f418697ba060d1fd0183c061c83a818700e27b77d8ad8fc685ea5ad9af1af9636f410b819490a8752806eb21d6816b326446dfec876905ae10e11acfdaec85a041ce15318ec1985c62b042a615201001861060b018207fa061a5ec9fc82f01824060d0388874d9d5fda9402ea11c12316ab2860b8721804029c84816a677d6f0fec6529041adc99ad5acdadcac837254a01 0x1067c0196f0689419e9279067f019e70e800ba873056d4192a527061a07d1dd949499ea1ed8ac1060988f48f88fd48018f35721e9062c1521c868172c00ba8750480ed37e42476c3b12b66ba064e0369d52010dcdb6bb2de813735b60019ba065c019e10679819e8064e819b60678819b8067a4196863023823923a56d1e4062ae92dd4e810db75480401d4c5c1062dc78c185eaccf4df8fcc0065b019e426c067e419aa5aa067941936066d81962067c419fa0bd7fd2344377d1151c08dc3e3f995064142d062e1ac9bbdbadd2594a815bb437651a05da018e75ac56666d4f4063f40066f09a01978064c819e0066c0197c066e4193a066f8193e066e819f6066e019e10619db2cc4335f35f471fe44ac3a41e81942e403b594c13300630656ac0667e24fd5a61c036ea0012f9a87d65b04cbcda07983c1eca936e0e8184b952a0418e17b3438751a040065dc19b5066dc19b9066a419b2066cc1933064dc19b132a741860073782c9f6a60607bc06b5a60818af0c0066e019a8066d019e5066d81c8183f74185290188ca818c1900066cc19a5065d419b0066c41931065bc19a7066dc19ed066e01935265064a50a97a97ad35920b0060f801508481009542504c99966d6e10ed067005421005d52586c106d60014841414e31f7063b98fa12a54e81738543c61b050e9d4681060ae92e54a811e05f3bac754a045ac6fb6bb15281ec7f65b046fbfb148241daec74a04b743c61b065d314ac15a000193e063e08b819a2064f01976065fc19200669c19a40668019bc06490197e23406590192c06698196e7bf0f16c182d79f3f95b95ba751960b042b9f281f91c1194186506a6796dc6572f624b67467231ea138d5b1df56061f80150c9410a01c187a0638029d50e010da75180599d5b20a9d468156e668084ec4a4183b45aa01d00065c019a022e063f8d0637eadaec97a041a01f4183e060a00064d818f0064f81977063e018fc066d01978064d0197a065f0196e066ac1922065f88b0193c61968bbc02ea54c1060900254c94187a953a059a1cea54a8177d4b856177600eb653056b16b4372e8e01464a3b952a04ec0ba4368c82013ad0a900da83405d52582c13a8098ec4b5b12e76e001963064ac18e5065cc19a3221064c455a65a77fa06ab8c952a05485902c17f912b364500064b81966065f403b194c1b9e654a059e16cce890e828478c0063d41923065a41925064f419660639c7d419a2065b81933063ac19670668c7ec192b533065b418bf7a60b800ba92304182c00a94200436e90a017f95a87f100a95200436e94a01071005321205486182c10085325055e15e4ee1e1b53f11b80793af63466d65da128d4b1d849194f65f195281f542109044efb1bd52c113b63e53297c642a0401e8062c818e6065807b818fe07753697c652a054bdfe54cc3e65d7192c10018f3064e418e3523064b47ac18fb1e5064bc196a064f50a0ff40210c94173400fe65505b8467f51347fe0f5133154c434272ec06e36f73548861502816210018b7064e5fe9e8dfe086950281001964064a59855f0dad08c1a8ba00064d81926063f0196b062a13f01930064bc1966062d019280658ca7397ab7f63f50087212057f08076541807f9504241db9e54b07727952c1a7b942a06e3250a810ff3637ee0627f12e03fb0018a0064a018f01bc063b018ac06480193b00a973205cc3b6d95241063a7b652a06e3194a810fa33e7e976eb194a812ba3f50018e60648419240638018f8064d419221b0064f418ee064a1d841cc187512b4ba0ed5b50627a14a63deddde9ff4182125ebd16ccf002e1cc010fe3ec5bb0b008ecd3f5df13ec1872001878064ec18ff064806d018f606498fc15b84b49dc912e0b95428042e150a01fec954906152582c1b7c952a053d45006a018fe062f818fc063b818f0062e018e6064d418e80648018f9064b418fa)) (cond (Nat.blt j 9) 0x1069881ab106a941aa206a901a7406ae41a70069b0cc819f8069c81a22069f018fc6818c196406406507157076d5b52e9067c48063b01926252ed1e1cf8a2c7065d94e908681a53c61b04361d4e0100a7532048b80329d54148d40006aac1a3c326069dc1a78067e01a7c067d01a7e069b81a66067c8cb01a7f067f01a7606acc1a6a06b76774193e5018f6ba6210905d7950e98ac14b347073685a964a07fb2a5a41062cc2dc5f018bb3eb0fe00a954204025d51c1769060801888815916a4af419e5060f9295bf421d44201066a4187ca75c62b05d6908681223063c5d76e928185dba4a0690f186c10fed758043fb61601d7eca4a0763b29e810d7421804361d0e01066800069ac1a78068ec19e6068a4be419e9069b01a39066f5fcd51f361bddee8b843960b054d9ccc19b76f8061bded4197c1c18b21018306ef008543604197685a974a0400698c19b9068dc1a670053214054e9c8681636064a00069c419e2068f01a22068d019b6067e01a6506990bb01a3d068f8bc81a78061f428459818a53b57ec6ac6ad17c0c1924387b1162e631530066c58d818ae064c998c18b023a5bfdaec95a040068e81a20066f01a6f067e81a630698019e006988bc019b43d4b9fa8c1ea73b004310004010c810162a62d72907d1622311395712a5066b5cd02a50860173a87a943a0418ed060918b1cad4ea50a816e006294186062f064cc196f63c00a52120418e10da74280418fa063f6eb190a81bac742a055886cc9cf6bb1d6810ba1b1358d40067d4b941a64066c81a6c068e019bd066a419b5067fc47206e85230741392280064217040190c54106099fd5c91fedcf06f04a58c8183843c064ac18ba0019f6068b81a6a066d01a61068c01a24068d01a35066e819fc066981c44d8f9c4b419702ff46d56d7237b5313fd3cc18f47281ab0649030064215046e90e98c00067c019ea069a01a2e066c81a33068fc19f42ba068b01a2b066b41a30068881a32068901a62284acbf5c853c53f418f2726209466065b95ac6a56a418e106f1343e546b7b30655f90bb061ac18733a30b9521804197eedb641905ce50cd4e94e1d0a81a3b942a042a614e01060a42e07811e02e418a163f6f45f00ff975c62b0418f03ff0019fd067cc1a2506890accef0a81cc94d5cd00068a819fa068d41a2b068a019f22b2068901a2343f063a93a4196c065b419323687335340019e72b1068fc19eb0689c1a2a068d819f9068a419f70688c19fb066f41984884acef1189ea9c5f0065955881862065d9288fc50b1cd4f7b063606084b0ce95ef9ff8ecc196b7ff84b972a05dd1d810f018eb18d9c19352263f80636712002af068801a280689419e9068841a3d0679419f9067cc19f5067dc1a272b1068d019ff065d0481a0658d581280fbd0a9cccd6345ee7ff25eb81860172769d2e4ac1061994c078decc18c4a0ee50fc18673773a43b1009742705bda5d318ac16bd0639ce950ec543809cf1c3ae5f10019fd06891cf6a2dd0e8122006590d840067b419f36bb061b8fd57900067b1fe9db9ae8fd00068d419f9068b019f10688019eb5e600b8757050c1fe94e5fd1cd9fcd4e10868137b063b5bba96dd0e810019b90688819bd067d41a312a9065ec19e90689819eb067ec19ed068a03d0b98e5e200dcb86051fc788193653352b52ca87b61b049c8d5819663af1c183c843b61b050e148681438721a0696e612813f3062e0186146013a7352b2543871b045f80066c4a849ec197b067b019f1067e819f40678c19f3065cc19bd067941a20068a419eb067b43b0af9b8865ba064bd4b14989b07060b098c9909954908e0186d063e5dec7e55e1df54a87be5cf186c1062d47732107cc187352d5b5760b73c61b04db0fbccb212dc86811f91ee1f00019ad066c419e1277065dc19e8067b419bf067bc19f6 (cond (Nat.blt j 10) 0x10c1975065dc006cac1aba481af206cfc1af64cee01ae80c19a406694a069d41a3b067c01a3e6adfec6429041a3f068ec03ae06ae01b29069e81aa606cf9006bb81b3d06bd113b606b988068b41a2f069dc3066a819f7067e1b802062bdbcded01a64069cc19fc065f419a056c2f9066b419fe001aa106ca0eb41b2506bcc1ab7069e41b3c06a94b06bb5006c9ced41ae51c1a2c068b81a7654a973a0419a8067d59f40150c9c172b2019a0543621b0402a50c016fc067e0197f7682fb2f4729650a0458419ac060b9a947803a478403a7069fc6069cc1ae93af06afc1a7b281aed06c881b3606badc9c1922064901925064a402a5cc0100a9742041a6e061c9fb818f032c7f80e2439621a04193a062981931060fc0141a6f6ed00506ba01b31069a80101aad0086210040081aad67a001ab63a006bc81af1069c81b2506be01af906b981a760699419311f11351fa064e51a45f03957901996dcd6ea141934070065d0a98321ec418fa7b000a742104182300df81aef069f01b2306bd81ab406bdc1af03a406ca81a7406b901a630e35e22dba04cc3064c81b819722a427c0645b50609c9f8196006589ec98b4192f1f8064dd19cb9c7bc8b9ec5ed19c5f948d1ce9086812eb063e019e3067ac58c5cc037c06bb4de81a7a06bd01ab206c841b2906af81af506b881a7206bb8e881b280e15e0249e81a610625b3060949f0193e06581ec1b9819e3064b44c47d819354650649c183574a521a0418f70c196d22b00a543005ec019ff66d065b88c019fe2e8001af106abcdfc1a6f06bf8ddc1aa506aec1af20698c2f96f419f6067e0677d62233609ce81972061e019bf6bc12000de01ae937637e06bc01aae06bf41a6206ba81af106af81a6e0bd5bc00cba75041a3c12c1f12e0067941974060ec4066f819bf6e177b064a019304600bf73712a0e4067876fb25e8184a753a041a018747a60652ff065a4006aa81aae06b981a6206be41a6706bb0dc81aed37a069801ab606ba01a6a06b901b2106ae1a5ab0b97b577d5b81295fd5fe00ba613041a38065b4f543a61b0695318ec10609d52a58e8106490186f7a26a406f063ed154a321a05fcc029d5001ba3c62b052ba136e8e8174dba3a043fb612010fed748041d35fb296810d875480435d48601064d800698c1a7b068dc1aea06af81abb068bc1aa536b068c41aad06af41a3b06ad41af206aa4193f06494b57c0aa5a97ee2657b607f7a60fa5ee322068a819376e828183e4f418015085817760054102041d01841942ddeb0188197e0818260638019819c9a4193706806906a06b06c06d06e06f070067bc0068e01ae7069801a7836806aec87eb2620a75a67a30ba7218041d419eb061fdcf80068b81a7606b941a33068a81aa4068d81aa806ae060a57a17695a406895c754a62b0552a5ca810649018bb065e59c8182154a721a040069c81a2f06ad01a7e06ba41a7c069e81a3206ad4d881a2806ab01aa0063f025730a177d7651ad5e52f9063a419ab0c4063c59b5b36a4c1922185001a29069c41a2e06ac41aa306acc1a7d06ba01a7b069e41ab43610689c1a7f068c41aab0a077c7640f01ac5e42f85c1cc1d01c81973201834063a019aa87a965a0418ef66b6419201418fa064d21f6e96814163670d854380763b29681001aae33606a9c1aa8068a01abb069b0cf01a2c06abc1a7c0eb1b027f07b57a0c19330669018b1060d94801e08d818e7063bcffc4c869c19fb6a0063e1ce94868177c768735766765001ab906a901aad069a8ce8cd01aa506a981aac06b841a2a069e01a7c0e9063946b818ed3fd07c062009752704196e06a065ac1833075233078675678577067e019230a0219f418f500a7521050e948681063d4369c8601064911f04a821d50601c95e62b05506582c12b70019fa 0x1003081816e800c1b6e215d800d20aa07e003067060e800c76c18a900214190197800206ea96c4015106000506bb5de00152065d80191065c401c1b640a106af001c1b270a072f00606c901fd4e18868100506c881f50e18868100406dcc1ab400406dc81a6100406dc41a7600506d85c520004741b606f4003741b3f6f200206cf8f00206cdc1d01aba00306dac183900306dfc1b6373000306ba1543300255a94006b0c1af606f06cc81b6706ce1506ad81a3a06addbf81ab5068d9bb000c1b233f333600406cc01b79066f000c1af3007652004006acc1a41981b2906cc4806ccd106d881b2d06bc41b6e06dd81b271c1a8fa41b3b775007521604d9c506ac02a1d460163a06ac01a367f406ab9be1bc402e5cd016e3066b01aa0069901aa2066e402e60c01069b95c41a32063c1a6f77f16a0365001abc10306ca01b2e301b3d06bb01aae06c881b3606bf8194942753f060ac186806aadb841a62066ddcd45ed3bd6815d418bd00406be4fa530030636bd00206bec1b33521001abe06b801b2206db41801b6e1de06ce41ae806d941aaa06c801b386fe06cc81afa3e606bd850610764208041d9086013f2067f018a8009643004192606a80c9018246fc2ac12b7fc068944b1bb55a5cc8182f53c1f41f372d22a26c56e22c062d95e40141b6162000406d819c000c1b3f66b00206cf9990040201806ab41af75c1afb06a841abf06cc01b6506d901aed3bd6f53b5068d01a36069f88265266068946b41a26181a6b7f86fb063d5b9dcb1d658868100a751404300a7210054cc19eb062b48915c0006d84ec41af7069f41b2c06aedbc41aa950ee41ae92c4261262068841a30068c81a7a081a677f46f7063c5b8c2b019731a97284ff6ae))))

theorem ok : empty (outer blk 11 700 12 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_case3Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H3]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 11 700 12 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v19 : CC8.value h 19 = h 0 1 3 := CC8.value_turn h 0 1 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2492 : CC8.value h 2492 = h 9 11 12 := CC8.value_turn h 9 11 12
    have v2493 : CC8.value h 2493 = h 9 11 13 := CC8.value_turn h 9 11 13
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v2749 : CC8.value h 2749 = h 10 11 13 := CC8.value_turn h 10 11 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · revert x0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1656]
      cases h 6 7 8 <;> decide
    · revert x1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1929]
      cases h 7 8 9 <;> decide
    · revert x2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1383]
      cases h 5 6 7 <;> decide
    · revert x3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2202]
      cases h 8 9 10 <;> decide
    · revert x4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2748, v3294]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert x5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
    · revert x6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1691]
      cases h 6 9 11 <;> decide
    · revert x7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564, v2492]
      cases h 9 11 12 <;> cases h 2 3 4 <;> decide
    · revert x8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2492]
      cases h 9 11 12 <;> decide
    · revert x9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 13 14 <;> decide
    · revert x10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18, v19]
      cases h 0 1 3 <;> cases h 0 1 2 <;> decide
    · revert x11
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v19]
      cases h 0 1 3 <;> decide
    · revert x12
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400, v2493]
      cases h 9 11 13 <;> cases h 5 7 8 <;> decide
    · revert x13
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2493]
      cases h 9 11 13 <;> decide
    · revert x14
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2749]
      cases h 10 11 13 <;> decide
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


-- Machine-checked case refutation. The case split (the parent reduction) is by `fastnormal1`. The checking
-- framework (CC8: premise codes, mask resolution, trie database, token stream) is copied unchanged from
-- the merged sibling proofs by `fastnormal1`; only the pins, the certificate blocks and the final
-- assembly differ. The certificate was found with CaDiCaL (LRAT output) and re-encoded as linear
-- resolution chains.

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,false)],[(3038,false)],[(19,false),(18,false)],[(19,true)],[(2493,false),(1400,false)],[(2493,false)],[(2749,false)]]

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
  (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x10ba9728042ea5ce01c972109053987c62b0428c289ce5886810a007f0088499498c8d86a089c6a47d47f48b48f07cc7dc9908b84c43f003b724410790ff07a00ec987042e8187b6e94e41edba549044eaebf71681dbae65b04294c4201e975319042902e1d4e011622c1e43f720a01ec82109042ea08601a8c972a05c86582c10b87218061e594a81edc652906a1f196c10a00a10a20ba164145940171232000002f047cc5d45e47e560ee201d950e01138083f56160604f84e84b8022e1bf1f81f7226782ea1ca010f6879642a043d04de9f150e81138edc54290401ec16e1b82291bc1f309007707807913c13b005bc7c47c88802a194a014402a1950112e1390a8521804290c420106fa4c853a0401f81f41f61e91622231ec1e516717716b1691fa17d222642e81ed700b87340402e60d810b83108042e0c82010b9310807b724c641280372a1810e00b90e20a92c2a82ac2b3b6ea1a410a86208042a190a010a8654807b7188241082a44a42a03eda004d46a86f87d41ac2a42a82ac4804882b01b02a1d4e01004cc7d06a05e06f110fdc838042ea1ce0100c9830042ba0e5886810fda83804ba83c62b0401be13b1e41ed1391a117117b17f1ec17d1b61b5dc987690418c03725941edc6319042842c9ba87c63b0401cc4081682e1c4201879621a07b18842410eebf722814419524c1ac3a03a83d43b83d83c01d99004bc6ac4886e85c47885d46b21e594e810065327042a42a11a54c63b041903f6952010620a875480438a1d658ec10e40753108042e948601e98531907b6948241a7c853a07b7214a410a852080402ea15410ba8748061e595281874963b0439038c01610fd1b117a1671791a81b01730f5075879643a040190c9c10770760ab879543a04180026151c1a54c62b05f513542d970b85ba61d524134c005fc2f83b43a44e86a85b03b84f05cc6a45805c86843f72d2010a98538042a61520100987550402a614810ba98580418c194021d4c810087542043f6a16010b7063782901942ea1d601edba84904b067066547310a042e950201a5c984a0552a58e81381de61f992c1843961b0428e9f210e810a8421807b7210a41004f83bc2d05d04a44f5bb4c873a042e94c6010fda538042d0c4201543761b042e950e01a5c874a07697992c1874962b041d94dd08681001f85a02a42b45845a84b02b84cc5a41ff6ebb26c1ec98769043f726201edc9769041e4036ea1c1eda876907b6e1da4134e3003261481a7c985a06eb2616810fdc85804f0fba53807b721da41edba739069721ce810a7310807a61cc641001b03a03e81f04804dc3eea1e01dbae98b0403a61d41edba859041a41a97502e1d520100a8752043ee9d601edba749041ac6060985e64b0590a74218049e987429042a1d0e01001f41bba5d50e4154a763a06eb25d6810fba5480400ef0bc58150c42014dd0e586c10a54218069725d2810150af0b51200b10e90e30650b30ea5970a96548042a594a010a964280661f996c1875962b061d6592c1e65210904039951410a752180799084241edba759041d5086010fba74807a6150a4174a963a042a150e010743108079950c6410000000fc10ed07f0af442d828c3eea6201edba969043f6a1a010fda8780402a1d84187a963a07b6e9da410873108043ee9ce0173a961a0401829003b6e9410040a200edba304000000ef042c80372e881001a42dc026194c1001a42d4026190c10019c2d4025d90c10019c1ec258c8201001941f0258c42010018c2b402618cc1001842b4025d8cc1001842a4026188c101f0a900976230407c294026184c101d0a5009761304074284026180c101b0a1009760304074284283b661da41001801e41876e7b5ac101e0777f6e7b1ac101c075776e7a9ac101a0736f6e7a5ac101807100db965040581bc036e58c101406d57b6e5964101206b4fb6e5924101006947b6e58e4100e0673fb6e58a4100c06537b6e5864100a0632fb6e5824100806527b6e5da410061c03b6e5410041403b6e4c100000037c168000027c1fedb96904014600321030400c4003210104000000bf0400002bc10074803261841005480325d84100830032e594100628032e58c100438dcb98769040000008f045000005f07b72e5a410000001bc10c02e61841004140261d94100000007c1000000f040261d8c1 (cond (Nat.blt j 2) 0x4b9489032e22e03c92e7067edca85904ba09b8ba8bc0bb0bb803bb37f3213b437536b3a52fc3bc3a61712f30bd1741751a71a81a92e40b7521806df2a5681eda952905ce548681879521a047c47c8036936536d3b63a01fb1fc87a965a0460ca873806df294e8127c0ac00ea0b9cec4e90c84ea8bc8eccda4df09b41d1f1e91ea1661670f53c8d09c07948cc8160ea5868153a961a046cae3294e8100dc4bcce98d94b942bc2ea5d601b8ca97a043a85c803a12e037533e3a33702eb2280ee06e0fc07500531020616a58e810f80b85108042a6164c8681b5ca93a07b6a4ca4100de8d9cba4c94e84bb4c8ccdcdb8e90cecdb4df019dc23f4120664c7f489c6afb6ea1e415078402a618411ab00ca870042a1d4a011ad1e4521760b0479860690682682230ca5408048949ec02d50d0162d72612812242252a7b5c843a0489889c02ef2e32f33642f53792ba36333137a1a30a8621804192d3294e81228229da5e62b048a7f9884241229508ad52a127422d26c26b00dacae8bd8598bb0b80ce0db4dd8be0cfcbb8bc0ad4cf8dd5700fdca00403f72c8100fcba60551eb07507667b729d241645e02d6ebf662811ae0a765280429d94e010a765480429d886010a76428048cc8a88c3b58842412334c7e141fb547e8b00cba5104526e2381fb1fca54d62b047f49cc8f02d50860123cb5c874a04036432e3652fcfe65319049b49df65ff9ac126e1f6237a5d974a048dc9802e1d0e0100ce0ca4d80a90d389a09a869cf40033527433e27f3222a40f30f40a20fdcb5805a1e116500cba81048a4e0c3f72920106107e00a88cf0c94ad0cccc90cec9fc4d53edca73907b729d6411fe221222b5c873a042d4c420153a861a043f294e01edca5290772b996c123b23d17ae98752906eb21d68100c989e4aa4a84be8cc0b9cbe4ca04e43f72de01343f29d20135cea1868100a974205d2a18e8100a8740040372a1410b73108040261d1c12391af1b0232b7c843a046c46c8023a2ff2fd2b82bc2ef0fca988041b070fca738043f729e01edca86907b72a5a410fca878048e88f88f002f82ff2f6066238edca769043f7296010fdca88048008bcbe48e8af48fc9fcb8cbe8abcb902b82bc3fb292010feca58043fb29e010feca880403b728411ad5c78420ab1b00ac07a0ad0ae0af0e10b01321310b113012f00bb8bd48e4adcb9898ca94ab4984a8caa4bd0a9caf8aac8d0af4bb1c22e2301ac12b12c44f16612d873960b0459803190d4122b1600ba8708045cc2e9cc2010098745044f84fe1e58828116a1332200f9134177853961b042ea10e010ba8538076a3992c1da8e65b06a17192c11f31fb0854218042f44f42f85e82a402ba2ad2262e72b02be0e60f60e70e80e91a40ea00dca81043a83cc02ba2be2292e32b62332a72e52ab2792752732ae2692ad2bc27b2240fb0fc1a0307f88801a871a335124a2c8841c4e3d24130a059751512169b1e2753961b05d7c2c8185c063087430805f065e6543090421d50e0100ad47d0afcae4b80a88890af8ac48b8a98aa49d09c09b8990aa0adc7fc5dc1cc1943f72e2011ab07117d00dba85043f6e0e010fdb848043f6e160100ba8620402ea1c811f21f4745cc5d03bee325ce81b8c974a06e325d6810edb87c63b06e1318ec1b85c63b047bdf084310804214c420106c739641a05ce594681e974319041c83a8018840c1edc641907b71946410ba7438042e9d4e01a73c62b07b7184241b87c64b069d7192c1073b8c654a069d3186c10fda7380421d0420108754180769f996c1e65410904027b2291eb1bc27d23f27227027427c26626323122126500fdcb4044e83f6e020100b980204036a59c1eda631904cedc98090403261d4130e106c821cc8201425cf18ac10b0009c89a87861ee98e81987c63b06ebf71a810a70068c9b46b87cc8dc9b888c8e04983f6a6201eda97690490fdc9780449aebf72681 0x1b5c943a045846e004b74b447e4e54b62f0839642a04bbbb7250a41dc9e64b060e5086813f4012f8ff52c918d1fd19d2c528cd986acd84a86d325ce81b5c973a04ddc6c0de07e82e150e011fb854a62b0443ef0b9a97e64b042e5d0a0100de05efaa5d0a41b5c974a0404b44bd3f34714b64a74be4a546d28de8884c8c76840e63e6006532504e2fd2e026a227739652a0404b13f046c46e4744a54a246a47e4b34724a44bb4700052103043a43a3aa5442412fe0753208040254c9413be0098753042ea60e0123b1f81a732eb87c95b059062b8c953a04d906b162b643c951a05cf254681839652a043f710e010fdc73804edb73995281a97e65b054dc7e65b042ea5d2010b7542804031d51013a665421090459c31d0860133c011ed1dd0e90e09d90d91f51bd2950d11a0ba8baceb0eacaf08ac7a05dcbf81d9486010ea0075212049c43aae1f196c1ea95319049b49d8d0b873080402e1cc8127f0fdb73804a820e54868132d3254e8132d437521a044ec01d0c0812e90f6df996c1011846e0e8432550e013a2ea9542904e8c042e42c43f47546d1a30a00073100045b4abedf254e810bdedc952904046742447142242043b42843a42646916337537437320bb4ddcad8de02f4adc388694737937a37c37e854962b04337a0fdc878044dc3bc04644373fd4313b342342546e4214384663713763701602e70ae33c06c27e2bc0d85218041e0af4037215c116537e26337f0ab0118d0b8ec10d51ad088dc04e4cdc2e49ec5901d804603f93ff42d46b42343346236d3251f01ad081b41941ec29cca4dc81e41c41c81cc043f43b3b83fa3f842c3ae46a4614693fe3e442e43336c36d3242a02a112c3cbb09c039ccd4a9c9d8ab4cb84a8c2f42f5244cc4c83bc7873962b06d5318ec12f9547321a042d504201004310204042d3600e7e9843190439c04373f83b642b3bc1242ba0b2183a952a18a812f10ca543804bc403a34213bd42743e32a0bc3694cb982a1d0a01010f0bcc3d8cc43dc043143a43537b3ee3ec3a043343c3f04253b63f23fe3f43ba42400a9765047805f43f4acc688af0dd0be0dd61ea58a8187a964a04dd04f0dd42e9d4a011b00ba75480523750b817d4ed329ce81b5ca73a04bcd22e50fe0fdb538047fc2e1d02010b8742804036a15012e216edbe975a07a5c8424174a960a05085d82c10da54380552a5ca81b5ca74a0438c03fe33d3eb36d4283a73f13684293bd16b1bc12f00eca9704b84b883a42d1b2f312a4c632d0a975a962a04aa2e329d6812e30b8521804a9616a58a8100fe1084d88cdd088ecced4fb0ee4ec4f9508ceecfacfe86d83902bce3243253261251b71a81650f40a9752804329d4a01009875705d6a5828175a964a05d6a58e8126213006d1322ac00dca570450673182ba323283f6e0a01dc9e65b06e3254a8100cdceb8fdcea8f84f80fbccc089c9944be1ce586c12662ff0ef328321329323547b403eb3f43b833a3ed3f53aa3353ae3be1aa1380e732c0f606a14bedada9e65b042ea54a0169486582c16003363b43e93f03e73bb3311341a60f20663280650b40b875080418dd64c42810b9eda9319041a403e33223ec32d36e3b73e52a80af07a1a11a21300bf0793c2ebb7294e41edca549040329d50100dca55072b6616810b600a7523046ac029d50c122e0839cb6c03bb3763ae3743bd3a832a3e53783af0b723e2e92e82e72ed2ee087521804bbd02f12fd2f31bb00dca870432b11f32312ac2330bc2f5b7c543a04bd403b93ab1bd2f222c2f4b4c853a049c403b52f43743723bf37036e3763b73a83a927a0a106c1731220b1238388eee1f296c12e32e4223)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x45d05e85f9913d33975b007210107b25c42410fc4210a20ea0eb1790733b00ea982806086582c11710db821806e329ca810720730740750763f80773f953b971a044fc591b0dc9538065729ca8108066d62363f142e5d4a0100b975404c902e548601017ad1c589d9a58ec85d942810ab217640a041d44b7b25d464197ca75a0725f996c1ec975490401d48401217510a043883e04943d805fe5ac62667763063e5e463a5bc66763266f5e666066e66113c13f13d1631670fec9880458dd16112569b4b63a44260073202052d8888c0ab0b9720804d00dca6504d4ab2fe3e0c97e62b0403994941743725d6010f6975a63b0438e1ee54e814b4953a61b0405a15f366b63e6645bb5fd66c62562f5b16276355b96636626361311370fb5284a34a449000b8733052f4ee0de4fed2f971f8edba61907b6e98a410b97108065e9886812f200e6325043f32df98ec1cb9e64b04372dd20187b943a0402e5d001974a63b0402a5d141571943a61b0406276245f25e462657a3ea3f9973a62b044f805706365fa63a6336316256225e26245a65f65ec07907a1201231280dca98804cf802e5cc813a30dcb73804372e12010dcb858043fb2e20184b973a0616e5ce813a3084320804e8c214c820106e4401d95001ecb754905c0ca65280490ca62080401884041fea6109042e7fa990241fea6419048521640b054dd9068126d0b8120015f57856dd6b7fa98824134019480c10b90b75208042d03f02cffa990a41017814d97e56f16c16a373aa62810ea9838040261cc410dc873805d783881c07a0025d4d41441e87974a62b05d2594a81fea621907fa994a41313339543621b0405e63e75f65a55bf57d309fea650907fa9952410765428051881c3d5084241421650b07a9bd52c10ba64280405b787ca65a04806406506a167016f158cef56d55cd788032e98410075430050dd8868106b0ebfea6519050ee98a810680ca6548041c3d950c64106e06c013e55ad6fd68d78d6f15fced6e7aa5a8100a976104b9803aea44100ba976042941bfb72982410b0edca62907b7299241edca659041a8f1a74a5d6986c13402e1d4c1cb7e65b0430665dc13ffe652190405a0572fe6542907f99502414be07542080485d50281fe64209042e5c860197a642a04057856a0b975480402a5d541975a60b065d698ac100875440421d50a0108752080479421d44201952a60b05486982c14050874218042e5d0e01974a52b04052837256a57857741d0e98ac1437651a050dd94a81fe6510907d9484241cb9e65b07a9fd96c143b952a072fa9d2810dcb43804053f5310f0421750b065e9952810b3012a13e93b92f93a95a54b94f1800fea65065d6992c14230b97538040325d5010f9537642a05d4e986c1537621a047dc03990941cb7e62b0460dcb538054ee5ca8153b721a06a5c84241011e93914b8acbea95a072fa9d681cb5e64b0655298ac11fbf642109044d7a9fd92c10ca74280405335204e44ac47252753553c2a02e3403faa620100ea984076faa628100feca40403fb2981eafdc6a07fa98c64100eca8304c27a00eca930403f7288136bb8ca63a04032a60011a627eedca61904fad1b4fb25ce986c1279014911b94bd4b51cd18d2fd38539d3e13953c53dd4994b8ad09c47c449c03f6e98100fdca4048e0498f98f9cfa02f118c8b42ea612013a906e2c9d4717f1a017e0fdb878042e1d4a013f83291f3759642a0512364251ac0b53b148d8c02e10d014b6e3992c1650c5c1404fb5244f74744b64724b84ef4ee5254fd33c33d3e12681e84d1887f8cfcddc9c8021d4d0100b753104cf8dd8fc873a72094201a706534184e42e5a1e5086816004f75204364f94664615214e84b64b24e45224a84ea4b44eb22d0fb3bb3bc43822206437f06d00a986604c9cef0a9898c78cc88c8c994cc953bfea62109042e1d46013ed2e400b875405644c2479d0105c4b3a10b854080615258ec13f817f185012bd2b5391d5258ac1754963b046c8fd6d72a5281ea94319040168007531107aa5cc641013a13a92e528d0dd2d509d0c93cd3c92dd1c52ad2ed2b52f07f83b0eb0eb50a5e18bd471f3548d46d4ff4010c84810e6421960b04f009432504d 0x15ec5b05eb4be33d01d99bd1b91c99da9dc9ec1de5d90990980181b998b538ca943c41ad9b83d4d17b1826ec56b5681007ae73d7335ee060ec6531904cb007277767237677756e1068307f0f2701794fc1e422a2ed2ea46a5fb12c12281d3205c807257656ef76d7ab73973d7aa73b77473f7a272f6bf7730f96db84a1fa5f95fa5266bc00ec64507b190c6415fa6e5564561307fcc9fb7195241ec65429044d1acc5b7b1084241a97c42b0406fe6e87a47667796e773876d6b86fa73e7a373272a5bf66200dcb860419136b92780e40e82372330076210047c5d26500ecba504f6bd53c53916deca975906a5f90ac1ea9754904bc93b45906d47ecaf8aeea5fa92c111aa47e57ac7cc79fa9950a41dcafe6b046b8076276bfe4210907a908424100fe6450772bf92c1dc9fe6b065f290a810aa01ca5a9dc85cadbe5da5cb5dc9cd5addc9dcf14e5886810a9621805a9d7b92916c01851f8021d4d81122ea6531904befb2e5524187ba65a044957804904982c4b8dd24c4281749621a0450087434053a801d0c14100431000406f57666f97305b55b617067801ad1bb19e9cedbe9d95bd1cf5cbdcf08a85988b47d08c08c84b01883aa5ce010ea975805b3b812fcbea97a044ac372dd601255f53f5d65886810dc8718059f21f2a4e8187ca63a055f46802895844009531304fe402e54d011e101c91ce9bb5680ec55fc6d0066e6a87226e06fc67e7231fe2244ae12f13b6e982414e873ba61a059d006f566b6bd6f86f97206fd6ff1fb1e53e1305d846734e373b921a05ceea4a8106801bc9bd5bd99a1ae9a81be9b89ca9bf1bf5ccdb987e0788ef83bb2e798ec10b9320804717157187ba93a0403994d4100a9325046d0188385d6e48681095cce915c869c06f56616b36ee6ef7221f11bb3b7db9e62b052804854ee486810be1e21e7019e1bb1bfd8f9b81af9b89af1ae1ac1bcdc85bc9ca46dbea97a047b47c07b87d07e02cc7d43bc1f81fc7bc2807cc6dc61c824b0db87280573158d0d61d6582c156b4f3383f0ec4d0db7508055ac2d4e36c3f31670b93cacc685036f019cdb9dbe98e5aedae5af5addad5acdaadbb9bf1bb5c907a47b07a87c07d02bc7c43ac1e81ec7ac1f07bc6cd00dcb8780436e1c2010db87180436e1ce0100db8740436e1d6010db874804d879610a061e5902815374290db7308049954fd8855a43fb2de010ef0f03a416d53f163b7ca63a042b0f984e8a9ae3294a81c95e62b045c8d80067c6b86ae6f06b46f46eb62a6f66aa6bf6be6b06ed1331341ba1bd1e20bc3f91bb1e11e50a006b06c1bc06d1a40f734372e0e014f600db8340402e1cd41cbea98a06e32a4a810697d48836cc42010b30fecb38044c0de5c921a60b044f6cf24868107bdc9e62b043725ce01018e17f99c1ab18b9b859f9ba9ac1acd981a906b86c46bc6d46e41d06d82c06d03a86c082470e50f10a112c849620a06165882814775836e102010dc8508042a42c42ca17298e810aa4340b34350e417906b17501a899a97e19e1a998a1ab58e99f81e06a06ac6a46bc6cc1b85c86a83aa616010ea9848044841ac02e5cd010a64e43212588681859621a042e98860193a621a0436e106010db851807b6e99241edba6590612ea4e8185ba93a0509909c3b85ac4d059c58dc7448005ea62063c67e6ad6b667f6706ab7c5e85f45ec6846941806881f05910a8d802ac190188494960a0ac23fa9c8241721a60b043d6e1f29ac197ca64a041ec1f44bc1f90850ee5c681743a61b044e44e006716676a966d6ad6a66356775e36756786696a4173176) (cond (Nat.blt j 6) 0x1061c418a6061edfac3f8ee03e1bccdea12e98e812a21ff2eb0f4a93c62b044ec9ec00619818b37e8061f41862060e01820061d4187a062a418767f8062c8186c061f018680fb6f00f46237230717ea3a90640650aa0bf2a362476416f53e57026e0611a30fa1fd74ba93a049f0a0a207d1b65f80b94310a7b4ca93a072a798ac10690e54be5244bf753962b053b2d31d4e8175ba92a071d798ac10db7538076ffb1e8100182e060f1fd8186b061c1fb81873061b018aa0618818a9060f81860062a1ef818640628418724660677e05f91650f15342645c5e43c07cc2e1042017a507f3ae3a96af0e437e2e70b42780f56e536c0ed76756125486814a4a95e62b0614a582c1a85e62b06a1718ac10ba9538056b654f98ac1209fde9ddc02cd3d7faa5da4100ea975042d2a5f98ac154994bb837214e015a1ea72109061729ca81001864061c0183d2380710a672bcb7e95b076dfa56c107f0fdb748052e36ffb2281c85e62b0407f90608c1836060edee5f84183e060dc18357f3060bc182d060f5ea5c942f13fc8bc1b927ab5e4130db9e63b0458c2e86f4036e10010fed848041a01f5788d9e12594e8152d6ad0b100c653505ac0dc19d9af4ccd3c51f8bd07b4d9d1f7aa7d96c13e363da87e65b0761f996c100ea9550588d5db73faa281ea52109058d32a7996c10dc874804361c860122d87ca52a0772bd96c101ff1fc818647a8060d4186306099f88182c681bc2acc9cc0a9653805bedbf057304e05a607972e0a85308043bbf994c2414eb7654261798ac14e043c4e101fc418287a3060e1fb5fcc1820060e41821060fdef4182763b0d6b8415ced53645a66ac07a7784aa43c0925a46fd36233643b4e00018337ec7f47f27f07a20609dfd9ea81820060f9ef018266ee63aedba439056b212a58e8100ba84005089dd9dd5dddde4b62572a961a0529488c2ea582016f173a214310a05cd0e33d5713f43c1fca893887c9148378acb8e65b04cb90cd2e00060b5fc018367b47fe77a7f8b4ca72a0595381ba0dca848046c7b2a1da414b41d0bd5e36e3996c10018267f3060c5fc8182b7757f91fa0785fc0ba721805bbbb2e1da41574576e7f9ac1dbfecaa04fe12df29f98ac101fd1cfdeadef4182b7fc7777e37f37bf060a9fb5dbcf9c010840416ba7260712ed6a46a56a725d81b89ac1b8c2e9506011c2d52cc78f6d398ec10db42080445f1548721a04fb661f98ac16a66f001fb1e81e91fe5ce1da1f9818227fb0608c18246a16bc6bd0dc985805afaeb66168100ba5420530a9852805486182c16650ca985804b86d325ca81a5c972a043fb2d2010dca548072fa61681dcafe9b07fa61da4101df1de9ef9de1d89fd5efdeb1ef1fadee9fb5fd9ea1ee1ce9fd0ec9595bc9d4ac00d6325058c552f658be94a002614d41985c63b05f6384bc4690b963749cbcd6b1b85d63b05b817c552e1ce81469754961b057c8372d5201468b5ca63a052d9ac8a18325194b7244f8461eca97690407ae7307bd7b44cabeeb7262816b6077983e62b051d006fd7b140290ab06be172a4e8106e391c8076d76b7337a17797ab7bc7a972b6fb7af3988c72e820288aa94a8194b0ba854804372152011b253343ca85c63b04481ce4c86811ac6f94ed12c2091a946d06901da1d99cb9f85dd9df1e99f89dd1e91c99bd9ea895fe00c632504b880298c94107b2a337837a2326ae0c8754805889d64c868167c0a16f85f60db854805bcd39c49fb2a4ca41a93e62b0468519418406ee7ba76a76e77c6fe7307a377407506a6f06370fc299e0b12052a0a0859643a046981e55d08ad0b1bd57c951d8868117017116f147bfaa5d0e4137385b974a042150420101df5ce9b941afa990c64187ba64a0406f57736e57657b076977a0616e72fc5e25b2 0x4197f1f14ab26546d0e40ac0629d0a82cd0b02d15f82d41d98d0ce500e576c0613273fc62b0be329060f365798ac1452a418bf3e77af47e4ff0ac12912a12b6bd3f812d386f4dbdab080619046e21f4373b8ca94a042e6a1398ac1244f42ac0a54e62b055325ca81dcfea5a042e8006488193c065dc0372618100dc956042902de1329ca8154ca72a042bdadee329d2811e8367001920063e818f206591db01932065e818bb064c01960062c0193e063801936111f1e882d81f818b247107f6b0061e53c9cc0ff878c1a1898cadcf933ee0b0060b88dc2955c029829ea5398ac17b76a36a516f7f007a6b40ac1e6b8da94a05b800064bc18fd063ac18f7063bc193d769064c4192d065e01979064a41933065c019770658418bd064ec2cc1ecfec78019588cca1ced03eb0ad060ac2895b5149351ed41fc3fb1d201061d4580a53e06606c060c1ac4183185a964a047888060c8c940372a5410661ac0a972180610e5cac170372a1601ec7210905a987a84c72b04594289add1ac006388192806399d801934064e018ee06498192a06594196f065c018b4064c819240aa061b41c81e5590fc86ddc5fa2ff7321cf8829018220646a91bb33a31148fe58a5e0ca9608047209290c92c0186e6b90fecb58059d81ff2d398ac1ca4e62b05e554175176060df6fa6128167f06e01ce818bc064b818e80648018f8064fc1961064881932063f8192c062b82901b01cd4f801d90c0157f990c641dbae64b042e9086013e81ad5f02f5dbae62b0418622204280097545052e001d50c814b90ca9748040150c4c1061ddfe59f886a5828106184e2e543ba21a04de8190fa1598456d4e4539975e62b05adb6eba5ec10018fea4c952a06d3254a810dca4380436d08601161dbe974a07a5fd96c10018e7063ac18b9725063e418b3063d8192f064881926064d018ed064b819350638c18f7061e418ef063a418fd06f5de5293b717c7716c18327a43f812870786eb71d28164b061a9fb10ea58a817ec0ba43080437261201167843960b059dddf5990186957b84a962a04186a060b8dc74a059d05e599d52a58a810fb25d4a412b1568060cc00639418a137d21f2def406fa062b818e0063b818f2062a01924063ac18fb062f81869060f819280628018e43ed1b60fd0643134fe0609d4545c5d98eb0031949413fe00ba98404da11f8b6bc63c246b8bbaa5318ac113ba97c65b0436a50e0162d62f37700b97520650f18ac1a84c62b05600ba7560527b359dd999d8e85b006f006298187e063e818e1063b418e80629018f1062d81834062d018e4063ac18ba061d8f8c1a1a004321404fd210e58ac10dc843805fe86a43725d201163738743c62b0771ff9ac100dc744043b001d0c9414ec00b9744042e5086013f737800a6525046c25f29968184ca62a050f298a8194ca62a04e84d8c2e10860175dc43a0437250e01543762b06e372528100dc75604fd58c437150e0185ba94a0553298a8162100186d061ac18790639818b0062b4182b061d418330638418b20619418af0628418a8061fc18a90639dfedcd84b9c8c49cfa04a0ea98d82f43c8ad8290f9dff5bb4ef1cd01ddc9c6078502e8f0a0150b55a13d5fb89910c13d36e7996c1751960b0612e54e816297a23e66b22f75ee16a07c2aa0018a9061a418270629418ac061c418ab0619c182f062f418a4062d018ae061d41879063881877061f5fdc18a77323a640b07c16f0b612a6ff1236320a07f93b80730743e412400a653505ef82e0f9cf89ba03f5cbc3b4ac51f84b99889875961b05f99abcbd09a14997ac59ccc0a9ea5f18ac1436749521a05d24c8681eca95290496cb953c62b04196df72568100186006288183e062d0187b0629418a3061f018ba061c018b87ee37ddc8fe6b05c0ac1206f53ba16a7f50d7f9ddcef1e9d2d43a9685ca62a054ad7884f83b09f80060ec187f060f41823))) (cond (Nat.blt j 11) (cond (Nat.blt j 9) (cond (Nat.blt j 8) 0x11a3066c5ca94d44e84ed544a4fc063b82953a90a86ec186226f0ef10191337d576b8c954a049ccea44d08dd0ea54a81166001a210699419ff068c41a3f067841cc74f90682e4733062e4192f735171063c803729581066c9e906cd91ecc54e62b055c552ea4a81dbfec5a0436d50e010019fd068fc19fb068c41a3d069d81a25068e419bb068ac3b83913d0af818b3578064b11f65d398ac173542513a7ed2a9d318ac1066addf83729d60122c754a62b05887ba95a0550e58ac17b1001a39068a81a36067f81a6f068c41a67069a41a70068981a65068c819b40689050660e70bd4ed769173066854cddc09e4197216427a3ff064ec6ac183223f73d7b7064882fee3295281066a1336c066aa1ee552817e54ea74a962a040069ac1a26068c81a62066bc19fa068801a2e068d41a63068881a613270e30b95c2a508601009432104ac139d0ac181d8c5b4197b52d00cba9106eb2a5e810ca94380432a5d6017bd439652a055b0fd08d02d02f8d890c21eea52813344e0066802a0b0dc7438040372dd01dcfea7a056dbb2dcc6410c754380402dd0c01543961b053982ea55201cbe654a047b51d80067ec19fc068881a2f32f07774ca92a0403b2dd41ea9210904ffcc8800668019fe067e019f70a227d2f109b813ac2f01d45840066ec19fd066e41979067dc19fe0689819692f00ac065994fd127c061c54d93e0b845a0212f1653fb2bb0019b8067e8197e066e81a2a067b819e2067d819f5065a019fc068cc19fd289ed4d428160ab0a14b1061c13dc0255084113e009742304025508c1b9ca64a0401d084814ab00b954404ad11f4187c1693f416f0065427041934e65432905f90187f674065a000679419b1065d419af067b019f3067e819ed065bc193f2720619c1dc1ad4b0d0a24a84ee005421205d8c255086010649fb6e552417e83a759ac8900ba8570616e9928106d43bedba94904aacfaea5718ac1a97c64b043f46859d94e508681759421a04b9c00679819a6065a819a4066c019fa0678419e8067c419f50688019e2065901934066d019ff067a484e326739aa8ab07cc192c06498183c06c06052100a6425041d81b0fa5d941a6e3299281062f04cc18a82a400b874405f883ec187f3e3062ca61f192c1061f418b21fa1ddb19c9c982a99d09859421a07b2a50a4100197f0658c197d066a419f3066e819ea0678419e4066cc19bf066ec19f9064f4192d067e019ad067881c01991d9bc83f12f098076a31610fd2a51ec0649418ff732060d419594fa06700b9841044a419c1a048e61318ac1125062d41b48b49f5ef1ad818783bd062b2a1f192c10f0062b01a4291d9adf72528185a943a043c80066b419b9064f419a3066d019e8067cc1937067c819a7066ac19b5063fc18f96ac72c7c1a81811c1bb03d8ab92a12530db5e64b043f41e10247f018bd72664188ac481230610e4062c019287b76b10ba94380599018a6943e62b05d4e582c1062cb7e94b0436d4c2010620a0063672177c84e62b040066cc196f06694197f066c419eb064bc1935066b0197b067a819e0066b419b4063dc18f17242a65d280a0f60712403faa5411f4062d5168aa4ed018574676e30ed6fe0a40a54b107f231060993913cb8e64b04badcbc36e14e0107bb87ca4b054e1086814626af26d71d0e812b1d398ac113a0019ab0659c197306788192d0669019bc0678c19a50649c19b827e3d1e36e7992c10ed06807c063b818e86fb2297fe00c64250583002ea11c14ba7272e2063e418fb7371cea9c98032e1d4173a43bb74c62b069d398ac10db7438076ffa9e8100196a065f018fe00ba852043c418c18ef00196c066b4197a063f2e1318ac10a93a1063b43bc0065c0197c065981920066d818fa066d4196a065e01d90860146a0638418bb6ee0743208050c5ab42dc02e151410e40db84380402e1d401984e62b04186e061ed9bc183106196a1f992c10b74218076ffaa281db7e64b043f6dd601001930065b8196077a065ac1928064801966065b018ee064f81972062f819a1066a01964 0x15b1060b48dc18686646653c5853f8187ab8ca42a04c9f72b992c1ca8e64b046fc006ba81ae806bd81b2906cc01b2a06c841af106be41af2069d01abe06be01ae606b801c9b061dc1a69069ac69c5f59819856b57ccc8cef1a401a3a16f62a061d9898b0ad0628030699819e8068c5def25f992c16a84bf5a6061b1cc818a7001ab406ac81aac06ba01b2706cb81b2806bbc1ab606b981af4069c81af006be41abc069881af65f1276070381a381e81a517b3e963e00fe965043fa50a0100ea94704ed00290c9412fd518918821ee90e8152c062d54061c01a62069902996999998e9bf4dc0196562a139063859b48d4884353b3af4ef067a9c654a0418326a1063d95fc006bd01ae106af41b2106afc1aed06bbc1ae806bc01b2006c9c1a6b06ba41a3b06948186e069801a621c1a3116617e1746376382fa45884186d85b943a0418765a33e16637790618c187e5e922d0dc7538044d719084241a64210905d7299281061f8ea0182b4e8060001aa506bc81b2006b8c1a6506ac41ae7069ac18f1068d41aa706aec1ae95e43ad06317816e57e368064f5888ef00190c9410688c03190801065c01a35062ac197c739642a04d9818b64344eda97e54b056bf950842415ac52937f11388e888a65f298a81ea65409055a559c0069f41ab306b847d0dd7b1950241567565001ab106aac1af706af41af606a941abf06a9c1ab9068ec1a2b64216e1645747f01fa1665f0066d418f97b60659432e6067fc1a21067e98ac1a2d662001ab8068e81a3e063f1ae018fe001ae006b981aad06af81ae806abc1aa906aec1af506a8c1af406adc1a39068a41aa5069e41a7b06af41aab5c5b05895c9fb87e059019b37b40658d9b802e615810b95428042e150a015eb063d018f36225b537e0dc9428048e5888010840c13ab3c1a2663b065b44820e590681623ec6410907a9904241067dd8aaa57992c173f11ffc182926f0608418b1c85e64b04182355fd61f2a568120006ac41aa106a8c1a7d06abc1ae906aac1ab206ba01a7b1601365667e21ec1380669dea0b5f95fa0f200b943404edc192d060e0192c065a43721d6010f2c87e64b061f2992817ef0fec858072a7992c12fb001a7a069c81aa4068981ae1069e0aa9aa85b0197a0658dfdfb2504241064f088614e506c13a6001a7906a941aa106af81abf06ac01a23069cc4d84b14f1ee07896882d4b1819f5065dc197808dacaf4bd59bdfcc71b11f0001aa7069e01abd06a901a6e06a981a7206a801a220b41419f41b20a9643804913412a53a7b61e0067b8c91d9c5d85dc02e9500100b8546047b06b44b1fbc19a6001a3e06a8c1a7406a801a6e069c01a7c06ae81ab9069a019ee06a941aa2182942c04c449d4ddecc6f419eb321063d8dd55f419371b30ea66a7ee0765f500b854404bf41f47a8197707e1b87787e30649cb4f447f87ca94a049a83fb21e01086ec9b47fc4c5d840068f01a7e2fd5b75791e40eb33c760001a3b06a901a7d068e41a6f069ec1a7e06a881aa606ad41a63069a41a77067e41a6b067a42804b04882acb067994c8bf018f1cb62109056d4dbd5de14ed8ac10608d41ba33f0712019a877252f00a8763065d318ac14b7067b118418285b80657419e77ba0e1141d41d8374ca62a051d8cd80069dc7cc99d0e548681066d407ed19c62c0019f6069d01a30069c81aa6069b41a7d069801aab069b819f056f34ce09fc1dc48c3e42880150c8412f20639c3dc3ac19600b0065f90d4197c2475a1b8dc95a047bfb2550a410095430042a550e010b7edba959040068d41a67067a402ea1c0106166c066e80069ac1a29069b01a69068c41aa20679c1a65063c43e83c019b42ea5a4066d550e98ac1061909c61ee95281577001a69068e81a340699819ea068901a68068b81a7f069841a62068d81a75067901d8b9c18bc0ec0e00f70ed4fd779) (cond (Nat.blt j 10) 0x157d068ac18e7065a41a2c76657166f572061915cc006e89a06cac1b7306cbc1b2306ee01b6906cfc1ba15bb5a55a65bc064a09c89c58d896691c01d908016b00d78832990a015a706af56b578dfcd6a56bc006eb5706dc01b7806ddc1b7e6295fa5f75f96626656265ff006542305890bc038d88a552982c1001b2506db41b7b06ce41baa501b7506dd18989ad8c01abd5b10ca6438059857d17d81abe5b763e6715fc62e2ed165001b7a06ddc1b2706bed206de56801921665663060ed99803c1b6a06de41b7606c981afa441b780ea5f18ec163f57c063fd5f998d984183966400d06ddd306cc8197e06da2a5318ec12a8094310807fb194641fec654907b1bf16c162a065ebf150c641625a97c54b04006dbc1b6c06ce81b361c1b6e064c81ae2065842a4183063b00a06e8c03fb2941feca96904c8dfdc01c1b2606bc3fb18c64100506c9003fb194100306cf803fb7181001ab006dec1b6506cb01ae606cd8196c06d910dcf8c7cd7e41aad0be0ad06d060999067e42235067067b4f901ab8063b018ed575064d18b0280bf8ffdbc02857ad6a57a579c006cd41aaf06d8c1b3306cf41b3c06dc01b6106de81b2d06afc7c87a02f5aadab181ab067e17e10d86e9ae05076853942b05591b8819be0818e047c36e7ee0b8001afd06cbc1b2906ab41ae506d841b3106cfc1b7906cec7c07982edaa5aa961a9434067d833e1067ad8e51062b0f2cc00ea6410428d8ec1a36672060dc2c07a8cb8006dc01abb06cf41afb06cc41b2f06d801b2d06ddc1b2506c9c1b3f06dd81b393541ee5f44326b4064b819617ea247902e5a9daa069c28818be06ac01ab263a0639c18b4063bc21c1a35060d8196206794193c1a21e9065adbc01a7f062858dce3660b53c2b0298cb42b8be83842b4006b881b2e06cdc1b3006dbc1b7606ae81b3806cfc1b3c06c981b2406dac1b3e0b80a1062f41aaf06ac418ee4c7b57cd0c5acc192e2301b50a71e36a66a71a628ef419c18205303234653bc00a9430058e11c95801b41ab106484a0786b953d6355245bc13e36a79952816ed6eba75e64b071d7992c113206e001abd06bd41b3206cac1b7006c941b2906da01aa506ad41b3a06cdc1aff06ccc1b39382ea60a014e64e71e71bd5ed061a49cc6fc642b6ad064a06bc03b190c10b167f6a017f00ea94504fdc1ffaa5042413b479fdc19a93ad6dc5330ab061d81877361063a419a506aa418f973b941a05ac1bb89913edbcc18e96e36e5001a7f06c8c1b6006bf41af906bec1b3106ccc1b2106da81b2d06abc7886e02b59ed9f0817b067a0ec9c7f5076426062cc19ec066e0193e4682ab066bc19b9064fd0c5acdb918ac187e261e550a81ea9f64b04187e07e0fea87804b9aa17992c12e66a2db8e95b06e32a568163b0a3339001b2a06cb01afe06cb41af206be81b3906d8c1afc06bd01b2606aa0ead57ee0a606f0751bb1b1069e8e069981a653d3cdaf419260054325042e950a01116d001d50d8106285ae1d8819a67ac6e8061d1ec418a9065c0187643e061b87ad19d9f0cc0cad8dd1a0cd5ebb297992c1001b3806cd41af706be41aed06a8c1b3e06bbc1abd06c9c1b2106cfc1b2806bd41b3406cd8e9907e9069d41a614ee064846d96f019f70a107024a441a625ff2200f71fb06a062981a78069e99bd8881a6576206781ca018b77277e07fe0669419fd1c18af1787af53ba21a04187b5f54ee062a59d14a697250a81cbe975a0437294e01e97f64b04d8c006bcc1b3806bb41aff06ba41afa06c841af106cc81b3906bec1b2e069f41b301b07f8067dc1ec19018a0069c81a74062c01a6f72c218740a052bc90690a9641807f9904241175edba90905086a42c11301a1 0x43fb616010d842180650f186c1066f363b25281fec976904006fd41ba3070dc1c270708c1c33070941bfd06fcc1c38070a41be5070c41c6d0f40a977f27f6af06bb1d90f0717ff24dc41af7439651a048a802150d810e35fc066f456bf3633a106b8802a551c10c7d4edbeca5a04fac3a0006fc01bee070ac1c2c06eb81c3f070c94fca06c34e1f153272157d560001c23070b41c2a06df41c2b070841c3e070c41c603a436b62a6e66be3647bd7ee62fdbea94a041876064d4cc5bbdbc41c01bdb8daa4006ecc1bed06fd41bab070ac1c29070a01c21070c04069621066d818236333f73b24b362b5385fd06084e89ae4e917e1ae81aac5fa001bea06ec81c27070b01c60071901dc1c2806ff81be4070881c2e06de81bec070f41c2f070801c2a0f75bc7605bd00ba96205a8da941ae25ff3f2534a63e62b044066697d5785ad978818e55e32bc30194ba8cf802a50941727629638065988065f06ac2625066c9ffd8bd2bd89dff4006fa01be60708c1bc1bbc070ac1c2406e981c37070a94dc03b188c10630b613c06bc819b10d9543805bff6faa56811e854ba62a06d5318ac15256f4570533001c3b06d06ff81bee070941c22070c41a81bf673606a814f9d841b380543208057f42625066d8afdaddaed981ae0006706fd01c231354a5066a98fc1af0001bb706406fcc19c1b6d06efc1c3006a070841c2206606fec1c2e5b75b6062e96e11009432004d8c8985a4182c6f87763610ba742805dd08d5bed7f41f98b1be049864931256211320669dba94ee50681dbea75a05bb036d48601b5ca42a04006fb01b767c2dc1bfb06fd01c2706132f4f14fa2edf2992812345a02765fbdbec97a044ac03fb2541065fc3d94ee986817ff6e50db542806d7299281001b7706f8c1bf406fc41b3f07089806ea5606f941bb1701bf306fb01bed06dbc2c1a070802f1685c956899adc81794ee13e8d6bb069c1dcc19a307e67e6a06ba5f1072953a62b043e429d7fc9009432704cd1ff58e1d9d8d1ad41b317a23641377a06a07b00d3c7fb2982414bc22b525001bef06fc01bfc504e1086982c1941a60b041c83cd9c948836dc86015e2b7ca42a041b3f5eb0b8001ba806fa828c1bb0067c81be810306cb9b84b0818be5b13b26a45f0001b6d06e9c1be206fa81bf606f8c1bf806fa6a50842415ba3ad00ea6230403a994c1339063ae52994a8133a065b15b96fde8802e50c016a06a56a2dbea74a04b92d3298a81b4ca52a058e99d0006ec81bbe06fdc1ba6241bba06ee41bef06fb59d49957f59d01a6606c80ccc18e50b95438046a85d93d06a4006d881b6c141bf506ee01b3a06e981bbc101b6006ca81bb0069a1f06be41801a6773406cb019a2069cc3e50f819ae5e51f46a85bc6a606100606ce41bb72af00506ed41bb623300406ddc29400c1b7800ea64304006cd01ba806fc01bee07106c901bb206ea81d41b7406ce81bb815bc01b26067d828545661819b86b606ab8dc11801b41a2c061e97dbeca8a04cc1a92a3190a8163dfec6409055bc006e801b7c06d06ed11f01aef061d9a84006dec1b2e06fa41c01b7d06bfc1a81bb406c06ecc1ba506dfc03a590011c03aa5081cba976904da1af47e02ea50a0106400964300402590801309f99e97064d0186f5b152652a001bb906e981b2806be01941bac06ce01be306dd11887801a61206061b99e402190801066de16590a810db8428052e836e14a0118006ed01af306c8c1ba106dcc6ec3068f002a6110143c42e4ff52052352410006ef01b6d06cac1b2906e99e06e941b71733065d58068b80190c5c1068b89d429d9c41ab8061991d91c8193c001aef06006ca41b6106dac1bba06dcc1b2706e901b7d06bfc1b75701ba31b7726316843b2a62015da902)) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x41a745ef06985bb11e48065a81c307e3001ca9073901cad072ec4d01ce9072c46a01ca70738c1cec072e41ce50719c1ceb073e02b81e5d7fd06ae81aed061e4197606aed55f80e31253276c3d04814070fc1aaf069d4186717942f401a7207080198da01842c0036e1481359b01a72068fd1dc95ea0ddf9d2ea4a813646346e95ec001cb812d073d41cf7131073a01c3412e060c03edcee50a816e70fdb7c654a06dd7192c11ec061d9b8dce550a81773a95c64b04aa8012907389d2e98a815ad0ba654805d6e9928177376e061c00071e81c62072dc1cbc070a81c7c072e01c3a17b125073adac128d7942d91894f04f5ee9bac25be0ef5bf0e66be001c79071841cb6072dc1cbb070a44981cec073a81cbd6af4a25e40b54616bb1e45e75ea6285e06bd0f33380f0771001c7a071801cb5072e81cbd072d81c38072f1ab928578d7a42c4963d43f062c17996f189e12e486815be0d8410806136dce81001c76070f01cb6071e81c74175121073bc1c7e070d01cb2072c41cb8072e41ca2073941ec198a7ea56e4a92f40658fb6d842416a947c5be5e40ac0af06cb96fd6c81a7e0087436056fd0e9780032984c15b5843b61b0509d7fc1be8062a19f9fd01a6c0db754805d2e486815bd6a75b0064c19f40168072bc1a76974c63b041a7457f001c33071ac1bfb072bc1c7f072a41cb0069f81ab1060f5ef018320a76a11c60f6e398ec106e06b9c1b00072e81ca56ae125497a0021d0881473508d11fb63b25e81001c740f0073841cab072901c7806cc4b9c1bf306a06da8cc40071941cbb071ec1bf5071e41ce1071bc1ce0071d41ca9071dc1ca3166069e01aab060dc193417263772107d3ba7b60a154d00edb85041b7e06aac1aacd87e62b059b92b8906d9c1bbc067cc361d0e0106cb01b73087b5fe418372a26f93ef2a33bd4700f013b001c6106fc41c71071fc3ac1cbc071cced81b3a07d061b430efa87c62b0419f406cf419f13fc067bd6880072d45803a01cb007713813910f98cb81be736175ba94a06df2a5281578001c700e307281fa1de03c85c0006fac1cb10708c1c7d072dc1c3b071e01ca0071a41cac072d81c6b071e44f1998fc8606dd59c51916993f41ccec01bb306fa1efc1b2642506e941b2467406ef01aa50e9134135098d818fc431063f40071b81c7e06391ce818e3468001caa0718c1c6b071d41c39071f81cb40719c1c6d071f44e99f81d43d4c918b0036e1081849652a041b3b462c65e62b041bae06f8dee81b21061f16d6e1f18ac1060bc4b51af63b29e81a75c62b0418eb062f5ccc18b7ec9f65b040072881c6f06f841c63071d81cac070fd9d9dcc03b2a4412fb064801b345af06ef41afb001bf7070c41ca0071841c3912a071d01caa070f41c2f071ac1ca2130072a41c6d06efc1c63071cc4f18841b287a07f6581a02b59955674401b3343b984c63b041ba606eec1b3a7af06be59a928ffb194e4157a4374380da3ae00ca9730418af0ef12542876e5ff4ec5ab062c019f30609818b66fd063900070b41c3f072841ca5071f01c68071a41bbb071f81c6f3e26700636e51385fd0a93d7f93ad6aae3298a8106090709bece8418e266c065cdb9d6bdc840070ac1c29124071ac1c3f0708c1c6d12a06ee419f3674065b85c62b04299885cd01925753a62b058881836061fb63aa5681feca769049f83a00070901c61071881c750ff071981c7e06f841c3a06ff81c68669067b99bceec181081fd003fae9415fc0feb8480418ffb8ec95a057f0f88fdcfec006ec01c65070f84841c7a2eb775762069f4ff0ff660f186c10f800eca72076fb2628100ca971049001bfb06eac1bb60a3070bc1c3f070a41c60071b01c370fc071d41a2b06bd3fb184241590f112a60b06377a62019af77b3ae85da94a04af81b7163f 0x1065cc186039ce94b59bc18b01780043210050ea586811402e5cc0107f0098737041b280098327049cdbc59e1bc8b001d781ff075cc1d7a072f81d3c075e41d30074c81d2a1a8073e01d62075bc69c1d63070c85b16901c6506b841cb3072d44ac1cb043b762069c8b066905dc1ba906d91f9c029c844106584197c07d26206588036dd5016ef067e4596e325ca81b5c942a05d80182d27153ba71a041ae5001ce0074d41cf81a5074b05fc1d3c072a07e41d3a074d86841d6972e5216632256ea2c3fc3a9e06cac2b81b3e061b9bac606290183416c1aeec9f64b04032a50c1b8c942a046e19b87b9cbc2e81afd66907316e739b7c942a040073f41d6e24206ef40072e81d2f074d01cb6073c81cfe074c01cfc074dc1d361f3148009654004cc83e038c29c021950012b4063881b2459c993e58edfa05664db7e63b05dc56c53941a636fa6b4066cc1aba7ef1c2f90001cf0072d81d2b074b01d32073a01d24074cc1cfe7244f706db45b01abe0076100056e5ab5c858e5c881ca506c841b24001d2a073c87b41cec074c41cfe07a0f30be079062f82881ca4075281ab73ad071940074841d61073ac1d3c071ec7b01ced176178074a41cab1271237a70bd062f43c828513cd731066e8a1ae1e473c09e5b63bc62f064001cb20749c1d2c073c05c45dc1d20075801d3b073a87ac1d28074bc3c42f019b90a040498489e9818bc38c730241c6e33a0787204f3635081ab56af5ac63e077073072880074b41cfd172074981c791ea0749c1d2e074e81cfb7e11ac1e24a047006bf01b2f062ec19b8060e81bed071881e01ca11ceaa16dd0e8100edb75058ef6df98ac1063a41ab23e80ad7fb0669cdc9b85fe75d798ac14bb0619c35d50e01325324001ce50738c1d20074d01d210728c1d276340ff1613a27c19dc9d89d8a99c80073881caa073fc1d20071c85ac1d27073c81cf41e3191a50ddbe13ac1b610fea93c61b042c90dda99a9cdb4e901aac06ab41a7606190ac4c85de0c882c0032a54c1006e85a41d241e0073c41cfd06aa0df419af06ad81aaa1b97b7070e0df81ab23a02e7dbeca7a040072fc1cbd071b41d33074b81ce90739c5a81cef071f41d38073ec6f818330f506ed83e44ed8d98ed8f18e51e41c3f06e9d7fc1c65071841a6c0f006becdc8206eb01beb2e27f806eb87d43bc6dc0169073e81ce6074dc1d2d1b7074841cee1bd63506a941aa7060c98ec1ba62fc7732ba0ab001cbd072ec6f05a01ce5074d81ce9074801cf9071ec1d2c166073dc1d2e071ac5903882b41c418310f7139541ba506e981c68197fe12e98a815a563338ce4f7776fc091843910c0398d983940166073d81cf7073b41cfd070f51c01865062b85bc98c032a51411a90b186c1001c7e073801d31073cc1cb61b7163073d01cea073e85801d27073e04fc1cfb073a02a01ae906bf02f41b1024e9c4bc1ba0070e91b7197992c1060ac19a406ba5bad2f98800298414118186012b062a44a08f8206aadbb9be81abc22b441aa04a5069b40073dc1ce7074901d2e073bc1d261600718c1ce513d1e06a56a606eb18b18c471fd46f207f97d5bd41a6254da12b6e17192c1953c61b0436150a011c0072c41caf073d01cbd073c41cb913c073b01ced138074801d2a072ec1ceb072fc1c3f074881b79070cd19802e1d04137f06de4ddc1c3b060901ba70ea12c4351d89d8b0036e1c81373070bc3fb61e010b6070d02e018b80b700d854404cdf63b25681420954c62b05bac4bc19f22a42b7001caa072a01cb6072c81d23135073941ce6131073b01ced072e81cf913242f06dc81c2c43f06dcc1c355f90e41262e1069fcaddb98ff8389bb9b887fd8dc1c60) (cond (Nat.blt j 14) 0x42123781d81b0827b004e8e0b10ba3c2d04982556f81e81be1594801801cfa0770b8071e019c2dc2b9f56f0620ec06e6b1576004e42ccd0b00b93849554ff7c1cf90760b40b80b507a0708c2d880ba6f02ed00db8540419c9e05073120061081bf501c1370b10ab56c0e92c2d048d3e4036e1101572438721a04189ab001340ae0ec060d8b202c43859fc381a8ad725ca81060004c82b060a90b21c3f8e4f8601cf20650ad0b10ae07306ff03ad30f40760ea060d0c0af0b64ec85ba73a041bbd0f60730e12e9ce810b506fb9706fec1bc28c1ae80a5783edfe8606aac012f0a90e7060c46074d030a60af102a82b82ac2fc28c3ec3ac29d40f50ef07456461b062f55e03841a6c141b820689dd00c915980077901e62074e000778c1e61075a803231f1001de1078fc1c3f001e3d078f96dc0078f59a80078f01a2100aa81e3b065cc02a9078e93b402a8077f6997992c100a901924001e24079cc1d7a001e35129001e24079c41ce1001e23065d80078881978001db3078c54ac0078881e6d0748c00788c1baa001e22073d00078841d68001de2543861b040077881cf9001e2f077fc1c31001e2e077f81a74001e2d0778599c0078b01de206b940078976fa61681001def06ab00078893d80077bc1a27001df8060a8026a7fb009a4cdc0077b58800077b01d69001deb072fc0077997a00077ac19fe001dea068cc0077a41a2f001de8526001de73e7001de6526001dbf060dc0077981d6e001de50b2001de2770001de16ed001de076d001dbf6e1001dbe06f940076f5ae00076f10e588681001d7a438621a040075e99b40075e418b7001d78060e40076e41a23001de8076e138400779c861d428100a887bc0077c8ed00074bc18bf001d3e076f01d30001df206d800074f01dba074cc0077d49f06a00077d81db8072d00077d41d2e001df4077cd7f80077a1ef40074981c6f001de66b0001d34076c8fb0007791ee001fa5b4001d2106388007785ea401f700ba740040077a01afa001dbd5fa007cccb00076801838007d81ced001d72073940075f41873001db7061ac0075ec183e001bb006ec400758c5fc0074881da0775001d637e5001d6a072f800749ddd40075819b00075b59a401e447300788019084c1001d794b7001d7a7a2001d6d76b001d7b06aa80075e81ced001d7906fa40075e01aff001d7706bf40075d81cbe001d75072a00075d01967001d7222b068d00075c4182d001cf4075a41d6e074d81da7076841da8073b01d241b3075888b41d601b9074e01d26075c06d41d71074f81d6a075f55071805e96c81c7306bbc1ce10738c1cbe072a9cdc1b6a072a51a5d894d59dd190197c421860b0418b70619c02908441063fc18e41700ba8428045f5326c00a84130498c19771436e910fe4192b07b0b75408049b019a66fa065b01afb4c1a2476d27e06bcc1ae0266065d0183a170380227074801d6a073981d30075981da2075901d32076841d38062c4f072e01ca3063ec98019764ab070e85d16b01c6d07291cc41c605710698418bd065a90b01c2306adc1bfd4e206ad59a00075941d37073b41d621ac073fc8981d7a076841d2f073941d631ae076801d671ad074e41d69075d8e072dc1ca373006d8c1ca2063e898152a58281070e05c96a81c6b06b9c1cb9072ec197416a 0x400840c199ed8010d067f401531670051620050c01d4c5410037e20030611018b40040600ee004167005681a6e005132005167004165004683a801190f0004603a4014a071c4010873c0042c2c800ce0b700316300213f0051113420e60ea063d07f84ac4ec2ec3881ca3068ac19770f112f003341966003201e4008e7a200234928b12813c1230710e006c0ac0ab2f11391370e50bf0be125665071fc1cc1df30709c19a677b12a0031c182c00318182a003282dc00c90b80040f10030f50040eb0040e600412800372d002124002132003f01b059c4cc3ac385b0bb0ff0be0e4061a439de70d104bc1d6c57c0a90f906fcc1de65210670e8074ed4a82901f03a819364fd4ff00db744041bd6881c2300b842205af02941c81bec440164602ec39190be13007f0f10f01420e27c85e8074902903bc1beb06c0058c2f570ba0e360406d6f10a10be0e20bf06f06a80288307106bc90e14868107552406ff45f80161542ec3c42063bd70660b55760f307c0b80e1582f03802f44816a82984b43f42e4395457b06a57d070acc0a217d064c10c001600ba07b0ed0ec502dc38150bb0bf0bc0f8127126062079074803981cc39440be081c01b84ac1a7c582cc1abb0b5060a8013f0b907a0ec0eb4c2d82fd4126061073fc30bd1250780e50e40790e80e707207c142f03d01aeeb75c62b0479c4e81889f81bfc2dbd4013d0b707007a0d10ba071ec19a700b8752041a41b04e0a27c004ecf0b20bb402d43cc183d1275d4841841cfb07806e0c2e54066941ac1aaa0796e9))))

theorem ok : empty (outer blk 15 700 16 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_case4Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H4]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 15 700 16 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v19 : CC8.value h 19 = h 0 1 3 := CC8.value_turn h 0 1 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2492 : CC8.value h 2492 = h 9 11 12 := CC8.value_turn h 9 11 12
    have v2493 : CC8.value h 2493 = h 9 11 13 := CC8.value_turn h 9 11 13
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v2749 : CC8.value h 2749 = h 10 11 13 := CC8.value_turn h 10 11 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · revert x0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1656]
      cases h 6 7 8 <;> decide
    · revert x1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1929]
      cases h 7 8 9 <;> decide
    · revert x2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1383]
      cases h 5 6 7 <;> decide
    · revert x3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2202]
      cases h 8 9 10 <;> decide
    · revert x4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2748, v3294]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert x5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
    · revert x6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1691]
      cases h 6 9 11 <;> decide
    · revert x7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564, v2492]
      cases h 9 11 12 <;> cases h 2 3 4 <;> decide
    · revert x8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2492]
      cases h 9 11 12 <;> decide
    · revert x9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 13 14 <;> decide
    · revert x10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18, v19]
      cases h 0 1 3 <;> cases h 0 1 2 <;> decide
    · revert x11
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v19]
      cases h 0 1 3 <;> decide
    · revert x12
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400, v2493]
      cases h 9 11 13 <;> cases h 5 7 8 <;> decide
    · revert x13
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2493]
      cases h 9 11 13 <;> decide
    · revert x14
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2749]
      cases h 10 11 13 <;> decide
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


theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 :=
  OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.main OMACombCase1.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_case1Proof OMACombCase2.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_case2Proof OMACombCase3.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_case3Proof OMACombCase4.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_case4Proof
