import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-! Split the case by a decision list of fixed values: part i assumes that the first i - 1 listed
conditions fail and the i-th holds; the last part assumes that all of them fail. -/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1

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
  h 0 1 3 = true ∧ h 0 1 2 = true →
  h 3 4 5 = true ∧ h 9 11 13 = true →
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
  h 0 1 3 = true ∧ h 0 1 2 = true →
  ¬ (h 3 4 5 = true ∧ h 9 11 13 = true) →
  h 3 4 5 = true →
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
  h 0 1 3 = true ∧ h 0 1 2 = true →
  ¬ (h 3 4 5 = true ∧ h 9 11 13 = true) →
  ¬ (h 3 4 5 = true) →
  h 9 10 11 = true →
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
  h 0 1 3 = true ∧ h 0 1 2 = true →
  ¬ (h 3 4 5 = true ∧ h 9 11 13 = true) →
  ¬ (h 3 4 5 = true) →
  ¬ (h 9 10 11 = true) →
  cupCap6 h

theorem main :
    H1 → H2 → H3 → H4 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
  intro p1 p2 p3 p4 g
  dsimp only
  intro hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7
  by_cases c0 : g 3 4 5 = true ∧ g 9 11 13 = true
  · exact p1 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 c0
  by_cases c1 : g 3 4 5 = true
  · exact p2 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 c0 c1
  by_cases c2 : g 9 10 11 = true
  · exact p3 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 c0 c1 c2
  exact p4 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 c0 c1 c2

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1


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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,false)],[(3038,false)],[(19,true)],[(18,true)],[(837,true)],[(2493,true)]]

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
  (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x10096430047a437250e010e10764108042ffb2504241135853941b0402221ed1f12322381300790db8528041de14a586c10f00fd0753208050c9842c1008e08b48cc8846d02a61ce58ac10bb1be1200754308050d884281006bc7e88907c87dc7d48d48d07a08887f48a48bc6c02d42b83f6a62010fec658041e85e36a7b1ac1da8ec6b043d429002a195010f51b7c985319072d94c6410f51601230f6a7db65a07194c86410fda738046cdcea58a81007986e08a47e089c79c7b403f6e9410dba878041ac1b43c402a1d4810ac0fda758042b02bcb0fec648041ac3d769fb1ac10e60db974804029d8d010a7643804029d91010f7c9743190429cc86011a60a743280401aa1fb1761ae1e31b01bf1ef1f50a10a40e20e30a50a30e60e80e50e4503e03c09139327641a041e616590e810ebb87c64b045f04c50c9d86c10543208042a10ca010b5843961b042d401f31ed1e71b81a607a07e07f0a00a10fe0ae1200a2005b06846e87c87a47987b05b46dc69436ea62015570feda38043fb696010feda78043fb6a20100dba3204036e948100dba7204f1673490b30b40b50700b70710720730740750b1076cb86319042c45083981e449c1d81dc3d02903d81e0016317b1770b60b80bc07c0bb0db853806e17192c1006d078c68c6a8c142d82a297618e810bec9753190428001b11a21e11aa188109d8fec6a042969f6196811670f2006f869069c5d869971cf2018890f129b2cc34e005b46f86b468c5d46f46986943fb2ea0100dba80044e43fb2e20107d00ec96505f4b2e9cca4100a8736042a0c42011e0e590681643a1200c654507b1950641ec64109041d504201005d86ac4b05cc6946c058112b2e590a4113350190842010a96538072e508641221ce50ac1b87c65b0436e1ce01005b84905ac5c46a05f468c90753108043984c21e594e81ec6531906e9f196c10b70a75328047532641b072e590641005a46805d45945ec01d50d01875943b061d6592c10ac00b964504012b16417c0f717017616112f0650660670db8758041a32e1d8e41cb87619072e1d8a41cb87649041d8c4201772e58c6411c50b3cb8731906e1f18ec107e382821658ca810001d8c8012401691630ea1221645dd7c1b028c84201062853962b06e8f18ac17c3f614e01edc62190617719281004b43ec4f05894c9d86c1ec6321905bba5c63b04294c42010a532080614e586c1327610a072e584241004f84fc4cc4e449c4f448c2e83c83fb25e010fec98807261d8a41c987649041d884201cb962190429c1a82a1d4a010a875380402a1d5010fd8758042a150e01854962b06617192c1054210805906f3c9b97ec6b07b190c641ec64219054dd90a81282a14ca01985c43b041d90ca010a10039c29036e5ce010db97580725cc8641c9753290414c84201003f438048c2e03c003b19141b96ec4b06a3fb1a81065d87ec6b04026190410a86428043fb61601cb6421906176d9281002b83e02f81d02dc3b42f42b02d81d7261cc64107d00874360549cc428107e87db94a042a148201cb943190419a1650ca810677e1f6d0e81069002b83bc2e01dc29d50e01079a7db95a044879543a05ab95ec4b0400b30ea0660ad0a20b80a8c9875390401d50c010a8743807261d0641c987529041d484201987c65b041ac2a1cca0100a8734043f61ce012020c84201839652a07b1948641cb65219076ffb1a8187db65a0400710a1c98321904c9d506810a832080719504241327410a0400b33d919c2c00770680710b2381ec1c0f4d45403ea1d01a8db94a07261cc2415661f10ec15803ae51410fa73080555fad0c8641a7db43a07b10c8641dbfec4a0400a806c7400000fc10690a600000bf041bb2610c641cba87690403ea61010fa9658043ea10e010fa8738043ea1d601cba964906ea3192c1c987329061e590e81c987549041cc84201c643219041d50ca01007440372618101106700fdcb40404018c036e610100e06100db98204031f0db985804029d0db984804021b0db98380401990db982804011a00dcb9104000000df0540fdb9880400dd00986530401994f2e59524100500000af04150c420100000033c1000002f041d950e01005500325d84100838032e594100630032e58c100440fcb98769040000008f047000005f07b72e5a410041802e618410000001bc11402e5d841004140261d94100000007c1000000f040261d8c1 (cond (Nat.blt j 2) 0x4e90da3b2a59241eca9429044b0284af803ac3b93b23ea3be3e437d3a13793af3e83650aa3819c1989c04f49cee1f29ac11f22b02b124c2e632a27d12a2231232240d20da9728041c04e84e44a84b803613bc3a537e3bb0adb8ca97a06e32a5681418064b8ca75a07a9d50a410f7839542a043d4033b3b606200a96130429bb729864100e804b4dd4db4ef0ce0ecc1f802a5d8411ededba7690524ee3190e8121cca586c10ba973807b2a5da412c1fba9cc8641edca76906e329ce8100d8cda4de4de0784af84ec36e10e010e00ba732807b29cc641b8ca74a0450e7ea74319042fc03aa5d4100a974204036333b3263a1832961b0436e0ca0112f305c5ceca610904c432a61b041bae3290e81dcae64b04036736c37436a33436d36337937f3a432000c9643047c019089089c7e87f42dd50e0116d32d1fa2b73290b616e0b726bea95319045aedf2a5681329eca961904497990c8641472a7992c100bdccfc3b0deccc8d84cecd90be0cb0df1d00da98407b6ea5a410fe074cba962904bf436a5d60100da97204694036e5d810da84380500dba858045bc31e1083dc7acbf47b04f8033c2ef0e70740ef2711280ec00cd4dc4cdcdc8ce0bb83d836a5ce010da97180512f4cba9639049884b8bd836a50e010f6cba9419072ea50a410097311043d425084201cba9319046e08f436a4ca01329410a041d01d4036732b3662e42eb0da8738048e0bb003343223272bf1ac00eca67048a36bfb2681dbfecaa0436a59601171ba9ec6b06a7fb1a810feba8804adc02fa2ea2b732c2ec2b833133733d1a10ec1a313600fdca5044a45b0372a620100ca967045a43a002a1d8c1eda87690403f6a1010fda838043f6a16010b11bb1be1fc1fd2803b2994187fec6a044884c43fb29e0100f8754043e1d4a0185a962a044ac3e148201ca7520904032a2bb32c3203262ee2f10a81b21b31b71b81b60af06a0c6acabc5fca1aa066062537641a0402ef2a52b932a3283242ee2f22fe2e80ad1b01b20651b31f11f21b11b51b607d287ac02590501cba961904019040c187a964a042a590e0185a964a0616a58e810874108047d1f181f43a47f01e42d8a07a00ba4ac0c84bfcb94c80ad0b989f0bd429069c6a5c0a51ab074407cc7d0a9c4a616590a810a7062272e5d5241cb97319072e5d06410a97528042a5d4e010a3527641a047b85a0214c820126500b80af0aacaf4bdc9ccad828c1b47a8481227e06b0db9728047c07c5ca590681739642a041b8d163087320804a325410a0402a12f22f02b62b92ba2e62b02b707517817a35d0e586c113d0fa07eba9c65b042a550e01b95c64b0436e54e01532961b0421d4ca014c21d0ca011e406f753961b0616a50e8108531080402ae4a16a5d2810ef08543280402e32bd27627227a2ab23e2a12b716916c1aa1ab16a587808905de0ea58a8183a972a043ec5ddf061839642a052085210806176e4a8100b972104b183e02150c2010085424050dc842812c61b4b97c64b04027c2332ac2761aa1ab00764300469c1d0842010a97438046cb97429046b802a7000009f049c08b48edb7219046ac9754962b04190680b1a3009dc9888a8a8c9b421d50e0107300875260421c84201cb9721904694036e5d01753962b05d52586c17001508401b75c64b045e402202a426723c23487a965a07b6a58641eda962907b6a59241070875962b046f022281e10691e20f71e30f6009f499c98c8f49cc8b89989f89849904888a43fc3e32ea5da410043211050ca586c10db9438043bc5383c439c3d83a03d47903a821cc42010a973280439dce590681009da1e590a8187a942a045a2ea7192c1008c07b48f08e08888d47b89c899c9b48981b028c2dc3fb2de010b806c0fda878041a43c4d0ea0fc0fd742cc02ea1dc100dba740436e1ca010e50db7538061e58ca810e60e7ba8c65b046a04bd31f30063213044c840edb75c94b043a039cf13e326410a04a24023022922c22e22f26622223b2611fa0e00053211044cc38001d94d810f00f10076541047b87 0x53b12b12dae5f29ac1b5ca64a06df2996812620db543804036dd501011892f51f52c12b11dd1ec6b839c5884a04a8bd45844d8896e32a5281322943a61b04aa8fd404b447c4784744ad1622261e613c2a912b32000643250488404a74e143d4a84b74bd3499ce32900ec64304ed0ed403a991c1fea431904577faa5da41128976a43b071baa52811a33680b936900c80c8830f72c03b2a5410ad076011a52e51f91fd2b92d128d1f10d08f8eb4eb09b4cc4d80994cd0ce8ce4cf89d8ce0fa0cb8d94cdc1e036a50a0136500a7654045e02d03b45f804b74a647b4664b64ab4b143200feca4042a4be8994bf0ecc743e3f7987632904a0aa3a714332c43b43a32a326379ec9421904c9802f72f906f0ee0a500eca9304047542c4ab4a54af0632108072e58ca413a126d00a9765048c42d42ea50e01011cd1dd1ed2992ad1850fd0ed28118d1d12a909928509c2d0fb50d0ea5c2f8684a6cf190a8134dcffa988641273843962b04cf4eb3ca62a04bfc3d8b887c2e5f196c12fd839742a04609754380402a5d8c10ed16a0ef0e60f50e1742a61b05d5298ac137200ff10fd284f88df910791ed00dba950554cff4781d011fd0b91f919cfe8d98019084c132736e2f532498754290508c99c9a003f746343a47b42b4641f33762e84243792651f42f32302f21f71ef011b0fd51e51891991a918d1d51ed0a8fd91bd0e4afc8a8b843fae620100eb963043faa620100ea9670403fb6801132068066062134fda97690402ea59c13cb80031d90c10f01a41a51a61a728ba8bf0188ce8798cef2e9886411cfbc83c3f810c8420136e3b21b11b0853a62b047b8aa83539642a04784aa86ec6c46dc6d4da4780042c4364623e93a6743962b04a989b06c878c6d00266272011acfa05883dc04314393f942e0e72b610bc09ccbdc021d0d01007431304042546642f3e243b4613ed4d72e71e32ea22f2612313ef1fd23222132f010910d50a9195198f84fd566dc7443633ee3a708af4bb08b804233e042d43943f3fc4654552ee2ef50cb06e0cb46b8ce4698cbcfa0f8869036ea0e010109d0850a1188fc918d0dd0f5a2ee2ef1e93353624c018c844198762190450f4cb94109042a50ca013b608ad8b9cba4c1ff13b2be010810f50c90e0fb4ae0f9082bd3e12e42bc10af87dc89003fb42143c43d3ff4314373ec4223f01e133032f33c261da506c124abc2a58ca01137006432004bd4ae4ec403194d412b7121ea58e81b87c43b048c4af47b4adccb0ac07e403f43f83e54363fb2a92b400dba9704ab0afc423c16b37312b3b216f0e113300fc8fe10ccf9cfe4f8cff10a06e0c9cc9841b21b43ba23c2ab1bb26e0c69c4f44d04d84dc02ea14011391bb2e300fc0036ea4011ad27300ba8700403f13ec3fe42f4234293f33a942d42e3be3f43f60fecb38049c86f49d03b81c82c88f83b403b2a5c106400c964704bfbb250c641876943b042f0ad4ad911ae2fd183c01cc2adf0b900ba97204ebc4c8a806c21eea568127e1b1eca9549049d09d42550420100ed0fe9090fa81c0707c071115597edc641904ea9ce9906811aa01088ec5085ab8ca63a046d3a98c86411b500ed8fccfe4fd20ca506c113f00a941306e5b292c1edca4190403743fa3a93753f93ee3f43ef3a233b0b3210804d0bfb3ca92a0474036e1c20126e879210a046fc02a484c1b96ca2b07b728864100f9cea7b729924100dca650402a59041edc6429044bc0)) (cond (Nat.blt j 4) 0x57d56fd5f03953ed40a80e70e644bf96a0e3a93a83ab2b7ecb9419046515149a09dd4fccb9d2ba0da832807f9904241ea64109047141ec1e83bd0b805e25fb5ea5f75bb5f15785ba5775fc5f00e23093a328acc3813d968ce90e9bb2d906413734f60e53b02f8642896914f4ca3a99086411234ee0ba6438041d90a83ad9077a7b643a06a2d90e810d1ed93734e26ea372de816cb8805e35f45f55f05be5b45ea5ad5bd0bb009643204defb2e50a4157a0760b74ed48d9d49942af71d739420a04fa54982ec2bc8c81a005ec5e65e55b65b95f256d5ba56c5af0740aa07f0780a706a0bc30029951413019d6295b81fc253220cc0d903882ad0841b405ea5b55ee5ae5e45b40b30db971804194dd8a93b2e4c6410db932804fb02c4bf53988d09bc361cca013230094322053dd3e405e45e85be5a85655645a70ad3614e407f4e752b36232937e0bb75ba64a04fe419405af5b55ac5e25e65bc5a65bb5b05630ab06e00e64350403a98dc170ba8db97a072e7b1ac14b66c1e41a5d3e30a82f433b4beecb654904372e9e017ea1ed96c17ccd0be29d6d92c12624bd521338a83b62b04dcc369d4e012a9339dafcb7a0405b65a05ba5375bb5a457a5a35b0573781fceec280bb12d92d42841c7b2e582412764f400a8732053e02a1cc201dafcb8a061d2582c13ad1fe739210a052cd3dd1a7b2e4864132da3db92a069f6e4a8147d00eda320429c84201434872961b053882a1c8201da7e65b0538401d08001e654209041d07ac05605a95a55785265685735255aa57e56957f56f075cb64319050ea6431904b06178eecb6219041ace9c1b0ae0ed52881b61ced8ac113f52f87ba64a048a36ebf9ac152f3b13b542818372ea201a87b64b0436a1d60146b4f2759432a052bc057a574573098066060071645a4057957356353457f52e57e4fa5670633ac1ed06450928fd9094da149508949c8854a404f956357857253356557e52d56257d0623ab1ec06409631080520962108072e7a9ac106000feba6041fc2803c7fa98c64100fcba2044ecb8769072e3992c13ed0604fc015bd5cd4cd4a14dd4e94f53c15a15a582ec46f46e68a0dcb83804c5002ea0c81291c13ed2d109cbac9fdce594a8183ba62a04ac0aacc9418418852e42e2ecb754904189180372dce0106207773b942a05a0159d5b13a14ad587b2e58a412ed1654a81ff994864127f1c056456853d52e52c52f53252853e5695314e528372e1e0100ba87204b27234c2ec1cfa21ee996813ea2e43e05d3c582ec1602ed953a61b05227a06e3b2e7996c12f0fe6541904ae5ca550681014f15814a949949d4d94d5480b98032ea1410dcb8580402ea1481ecb976904ad4cf7b2e5864126d690dfb2e59241ecb963904ab8025d5041ecb9549049b49b89bdd6590e81270fe64319049c72df992c1cb9e64b0616e98e812320dcb7580436e50a01ecba61907b2ea5a4175ba94a0650a986c1013f949d3f14b14b42d02d47c42cc03fb68810770cdcc7e4fc261f29ac1009e548d4a92912e53b13b93bd3fd3f94914a53c92941d4ae4dc0d0b400eca61076dfa9ac10771601ee13237f0db874804eb61e5942813a0987431904e9436dd0e0137d2b8b7ca64a05965a210a0594e906c112f12712e126b75ca4b04ba52992a92a2990c8641013953893c93e12b52d41a4ab4d903fb2d601fea65490403fa994106527f657fea642907f9908641303b9ca96a04813816f16e013992f92fd2d52980399514117333a2a533c065732a7996c10e72270e50e10acc95e64b04daee1f256c10800a80a7013812d53ad3951ad3985b8d0730064217040190c44137b1b5205a804e2 (cond (Nat.blt j 5) 0x10fed538043fb5ce01196f51ad7b7fae5da41daeb98a0757ae5281521a3d542a0406e26b06ed6b66ac6e847400954320402e551410095430042855bcbfecb969055b57f035d50e015fcd7eb95a053efae7f1ac1daecb8a07f194c64153b01a89af9ab1b8d8fd5a11a858cdfc36a1c2015662ee66d00962170519d2ad9a8006708067e6bf6a863b6a46b46a76ad6b36756ba6be00fecb40403fb2d8100ecb93046806845c868880fb13f07d07100feb95053a45845d03ec4e44d5c1e7206a05e1188036e5501787cb2d7a52c128213466243f6644e653d62a13901a81acd9f5addab59dd9919f9a998d1ab1a85ae05f12e05f4fa57c869436e506010096410072e7adac100eb643056bd6b83cc5e85a9043c2cebfb2d84241a73b61b057c4db902fa456c12a50ae9f72d68157c5e4535019d59b19bd9e58b10dc036e5c8100dc976052b8efd6a43ac4b43bcf990890d01fd6b17c109c3c4371d4e010f1379c75e94b076bfb1e81019bd9a59cd8998f90c52a8eed69450e71290eb3e23fe4304245a80854108054faa16d92c10da85380406326a66650dc8738056fcd843b61d2586c1c87e64b076bfb22810a74108051e14019ed9fd995a818fd9999d59b85912815eb2e7a5ac116500e9647045a7fa50c64162442442507e4270097413042881fcdf1ce5042810fa0e4018e57d99bd9a19819e99b99d59e45bc4f85802b55d018db3c2e836210a742242142433007b0a81670a007d0ae3311a30a30af3a70a7320804ccc066067767366663d66d66c6616375f4678061343d82e190fb13112e0fe0f213c3f047813d3a91760b713e0f000654300458951631641341663fe3ac113ec2e2e1f996c15a96215aa3fc5ff46006533246ddafeb8a04062a63963d5f06333fb4743a54a256f3e83e6065b75e64b05591d0a586c10dd4ed8ac156f3f747e3a95e20f00f1018bd7b0e9c2d14ece9b6bfade81a7db94a042ad6c0cea0e9d0a81019ad99d8d59858ad8bd8c5980d0ef1303e446c13137d16a0f313230f804d3f2e552413a0009653204800ea6530440e21341351380a2fcba62907f2e98e410f4019859959998b18958ec4a95855804b17b41cc4c0fb8fb421d4c2013ef066132068539410a04062b6286295f716ffe65319044b4df51ac066063c63562462a6206616366276290e40fa1220fbcb9fe6b044914e84983d9390ef97aff2ea5a4118019509c10096520045ec36e54a015e31250f93e4739541a043e4062e62063562f63a5b60f03bc5774bb4b40bd0f30e1ea65219043b83d04a8063362c5b362062d5b46216225f70bb0f10ee0fd0bc1e2605904943d4efc36e55201a95e64b04e3bc5bf18ea95a48c06806e04ecba7690449c36e9ce0142c018856bd8b98cd7f17ed8a17c989d313f0f00d59959ce9c3a4480ee83e0b3b95bc3fd0b60b90ad0720730b1a73b62b041cd0a4bb81f005ff5f65ad62c6306266315f06250f552c0e7443f8ee03d893b752f3aa5733a943136212f0fd0b70ab0f74b54fc06e0c1c42be9d6e52c10730742fc075017dd6ad7d18b97b988d8a98917d57f43d82d3b2d8c6410f23a642e0f333f12c383e83f42d403a990c106600ba633043882c829802e988c10f83b20cec6997992c10ad0b80b70eb0620b9016fd8918a17a17f97c98a57957b803b2e541203d4ebc7fc036e51010eb4270ec3384350ed5b20d8432804cf836d0ca014a987dc94a07b2d0c6414f0d8fcb4a0405fc6206215e75ef5f65b95e0 0x4a439210a05b94d3d4b55917f15cc70e672212653a5a273e83d972a060f6e4a81d97ec6b06e4b186c1fec61090407eb7bb7b57f17bf7727ac7aa7a67e87ea7f567b57d2235e26bf12b12c1c95275f632bca64319050e5842816220b32e40eb0610ec1ef6e357a6e56f26a8842961b05aa28f610a8162d6240e312316c52f16b270cba6109055d4b94f01ebdfc1ee5e91db19d02f95c84a5dec399cb44a95d839d6d83fdde5cf614a8101eddeb5da95d4025d0c8100b974505b9d5802a94f8285af42885ed15726ea72e56583d742a042b42d42cc07b27e57af7a97eb7b37bf0bc5710ff1200a9559bc7dc4d02f5ab02f93942dd4f82a01fc28028428835fd5ff0ea227da87619043a93b429028807b07ad7b17a77e377c76477e7787bc7e97bd66d1320bb6aa4e356f1f50a74c3f43f82d54f02981f41f81fc2819bcbed9d4ae12077503c9bb9506f6b167d6e644b009432304d803890d830899418499828828074eb0af01f9dd91380801ee5f9a1eea528185ba94a04a959b0bf81fb2a4c864107b0d87438065eea4e810a801df954bd36146c01db9ecde8de99df5ee5e9ddd1efdec9dc9e8598d5947ac1f490f30f40ab06d1ca0e86e42c4a02c5a812e54c81f01cc1d01d41d9994c34e2f62f166b5ea0d54328046e035d0ca010ee843910b041d8e561daa46c1388e3b6a44241669451e807a076877d7b37ad73476e7a176c7a67ac77763d2a80096422054f87904842a8ba99901d802d951410eb0ec0a363d0085434042fdaef63ae52816d9f59a5ac99d92bd4a01c81a41a81ac1b0036e508100d954504036e55812e90d5430805a0e29843219043fb54a015ba00d8522058f72d8c8241148a840ba962805732d0dba8480401528c07a973c77dba8761906a1ed8ec16671bc141b92a807a077a4f57797a67207393e76675b600eba90041d062663bd63262d3e56650eca988046e6165cca81ca973190763aa5e8101d913bc02e151c126c843ba1b058ca842c1edba1090406f677b76e73f4ea6f56622fd566876ba2b06ea1d8a4123a0d84308047d616ea128184a963a0610e886c146eedba21905690073576776d6ee73b7314f90a91295f717f0c663b536210a054f4b4b707b01ce5cbc0150c8814ad0d85328041e0076873276c76272c7365f20b706062f4684e12c3fb5d601d7eb94a0435d042010074311053c05d94c51c854e266406f46d06e0097430043614c201437610a041c12b0076072472e7396e14b975eb94a05d76e52814ea07a00b96470579c025d4c81009753004361d4e0100d7532065f9d4e81975b64b052b81a803ae5d81daeb97a0763ae5e8106b0eb7538045f03fb60e0117975a964a060f550a8117567742f408a006f36f772872972f6af6fd7346e84a46b06e45f65b55b817587db95a052c41b13f9af86c4937506d4ff4fb42d281897f13e9590b00d8732053f179fb6e986416ba56c85ba64a048cc06ee6f872472a72f6e36ab6bb4b60640655b413c0790096412041bd55f0feb9619050a0c1ad3e900da872056b56c03fb61e014f66b657bd8eb95a053d93c836150e015f24f04f35be0a36b20dc85380509b2a150641a94321906172a5281feca969043b2a1e0101bd1bad9f9c89bf5ad9b85bddc852a576169c4bca4d4d54da976e52816350a54308042950ca0100a5434058c53a939968979d6f57a56cd1dc2a14c2015f8537610a072e5d864101ac1afdb8dbbdbd59d9ab9be9b81aa9ae5be5bb1284f415fc49d4a1866ba8db95a042a10c2015255e64e447e85db94a057817d5a816ad7996b13850c803614d0100d8532055b40361cc01))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x10aa27006706826712d19a9c5101832796b5df2df190e81b7c653a04fe0bac28c4a45e5b899a19980064b419270648418f5063a018eb063f018a8063c829c9b49904a9c7b87b90a87f47f5060bdb38995aa0b0790dc975804032e5c410626a20636bf0db75280436dd42016a1759632a043bc1825fe63219044c15bb61f98ec10db732805ab2dcf186c1001923063f4187e063ac18e10648418f7062d8036614410d95438058d18d41f1fa1fa47e1fbdfc40361d5c1238101e8980182206806706d6dfe86fd0d19a06859743a046c46e1ee54e5d0a8122212707007747c0018ec063f418f70639818fb0638418bb063c41878062c818b0062b018e50787e47e507723d7ff0652cc57a060d599c01d94c813e62b96c182a2320e0441a5bfdbeee5f18ac1212adfe11ce50f18ac1077953c62b0559ee3b2528107700feb84047b83fa14e0185ec94a040062e418f2063d018bc062c818e8063b818a9062e01b88d090617f600fec6507b61d8e4163c3bc4489818203e1009542705df3fb18c6415d9d1be9bed8b47e447b10f96fd942c61b04ba763b2528101eb460018ec0629c18b0062ec1988b03725d201d8ec97a057ebfb2586410018b0062b018a6062f0187b007543205baa5d7192c16e5009752206e5f18ec1527610a0458590018e2062a818a0062d8183d061d5c22275ea5f90a2480eb17c6270954308040250c081557cc36e4c2012a3b93c62b054a50c28109321080526e67eb001876062e418360628818bb061fc18a3061b81879062bc18a0ed8761904f942d98b541fa55e85ef3fb18864163fb94c62b055b9509d86c10097431043725ce01fec976904025d0cc100974260761fa9ac12a4b9ca64a05fa0032984c1743a61b0476b85eb095432804b8def3617992c15bf2e00d85208049bee4f186c1529310a040061cc187506288183b060fc1837061b418700608c187c061981868062a17dc187b062981822fed87690479c6fbb61d8a4176d76e7a800cb643050cde89f99ce214e5cac14e36be5be5b75b8953c61b0763b2568117913b6bb85ba74a054e4842810a82ed6b11bb0da8658047e002a1d8411f65ba4e32fb6216ae001871061b0187b061dc183b06185fe018644fa3a80617ab1bd1b41ac06b20aeb9f64b05dd59eddd97cc85327040c1824196a0ab3e99086410018794e174abc1820001861061e018232f96fc0d87528040061c4183e060ec187506098183c061d9fc8186a7f15e6060fc1835061ac6999d8e89bfeb941905d0e506c10b4feb9429054a9db9db6e7b1928106406300cb94504032d90416bd1b11a876e7f97b27244d8e84c9ba17e0361cc201875942b04ca5b94ae9ce5842811f37aa2fb06efeb6109041d8ae802e984c167d1a75272ea2e92fa83a942a057e19ed1936eb992c1dbae65b07b6e98241952a61b060ee90a810ba543805506982c1228a42c61b048a2e57292c1001828060c1ef12f8db361f992c16d5dd7d0ca5d4e50ac1f64321905cec0060c5fc8183b060dc1825060f1fec182117d1745e36e123626907366a785b05dd8f1cdca56d6c56270e60db430805b6bf1467681c361d4201064759610a040060b5fb9fdc18337b47fd5daf56fc9941bda173199988c85e45c0195d6455be233234d8ecb4a0763b19281b43c61b05f001829060bc18337f97f37e4060d1ec018287fd4c1ad61646345656b95bb26116ffc6431907ae7e9ac1fa6431907fae58a412b600eb96507fad886415a67291201630ed16f1663bf72c7b77705a75f873db92a05789a944f0906d0ef2ac529874962b04aa18d9ac0aa95e0888ae859550a586c1943a62b04ae60e950a81066ba5c64b07faea5a41d7eba5a0407eed87e65b0763b2de8157757f0018217e777e7e16441326225335a90f80ec72f53a08743080569c6763feb921904701f91ed5fa1ef98b425650a912906c72501ec1fe5f8df9dde9ef5ff5fcd6944cc4d1a8c8ac4fc3fb662015e9 (cond (Nat.blt j 8) 0x10ef06084ed01dc4b0481bcdbd048419db4fa4bc0dcba58041f4032ea44100dca95041f03803ec19736e11bc06912043fb19524113f4ae063ce1ce586c12f2064981a0372a1e01a7db93a04b4770fa832804ec018a80eda758069d6d8ec1063b019320c3a87e83f2a17d92c17a50659de99e9c0069941a6b7e0cb964090402e590c10a5fedb649041963a8db65a040068b81a60069981a2a068c419e7067fc1a39068c01a6b068ed900b963704b9418e50fb065413a92063ac7f418e40669c192aa53b61b0402a14d013e1a85c64b052fc02d9054106f067b418e507007f0da53280654b106c1daec95a040068d819f2066f81a28068841a62068c9380036e4d010db31080402e0c5c1062dc18e64f800db8720402ea1cc1062f87c02ec18b7065e818a80bc0085311041820a8db93a0402e14501067843b6a1e01fcb85490418bb7f2ea810b432d0019ee067981a31068ac19fb067b01a26067d41a2a067f11641f42e1eb8193067e133616e02a4db83980250c54100c943005aadab32e4c864100b9635045d40258c0810b82dee429cc42010073102061f6e4e81ba7c63b04361c42010d7f818274e5ba8c43b042a41876021ea5868187a941a0419ac7b674f0019f7067ec032584c100732110448c372dca0100cba750402e9c88172a941a05caa586817ae066902a81e00066dc19b5066f8197a067bc19f4067e819b3067fc19af067cc19e5329610a04194281dd818f86660fb063e4cd88a02b9ae01c4024c84c10096210045941901959cd9d04ac32ea6201060b01ac187fb1902410a400c642704031905c137fb2592415fdb8ec93a04032904c1932a41b0437b7061b8185d6ea4e81061e93881883c5dec0066d419b8762066c419e769b0096322058ca906c1768063a98e03b418eb329651a05ca81c037773d072645c94186e7240ba653805149300197d066cc19ed066c019e1067a019e2728060a0ca5902810619e1ee98e81532640b0528c3fae1e01009532004032e1541feb964906e5710ac1b53c61b0403ae55010eb5328040065c419a706681cc419b6060e5da4fdd1f1cee906812aeedba40906e57186c1651a40b04ca544281001973066801971066ac19b0065ac19a1066ec197a009854105cfde7c024c85410096317058bd8d9bb106ed3bb6ee11fcdbcc9acaa5912e4bb6ef0ed832804193e2a500d8734040065d0197a065a419aa066d41965065edce9968bfdef9de12e0182f127875963b0449c183b2dcee9868187ba93a05ce80065a41961065d8192c066b019a6721065c01965065b419a5065dcba418731bb0612fb00ba94205f852062adcd54559a837250601932c61b058958982f7b6e99241ba6c61b07fb6e9a415be625932a61b04ca5906814ceb1af4585af9afc02a54d4121ec617724e8185ba43a045a818ac468ec9f64b0763b24e81b83c61b04360c42010019310659c19757bc6bc7bd753941b050e5add5e8006594197a0659019a0065fc196d065d0193e064cc192f065cc197e063e9bbe61d842417232b6061806a0e0094215040250c8017a7636006310007fb18c241cb97649052b82dc025cc8817a0fec641906d93186c1a64c61b05aa5af9aa9b881e0ca5d06816aa4f27af061a8994bb4fc9be1e956e84b82e9d0e01741a60b0400649c193f064e819716e1065ac19300659419700659819360659c032d84c177e44025905c16f63696f5063e9ab4dacda9fcc9e44ec4e43b61d601061d0187bfedb76905a959f9d0ed86c176c0dcb74807f2e5da41b97c61b07b7f2d281329710a043b50ca0143dc61a050f6dc681fedc60906dc7182c100192a0648019362762dba2e53186c15fa080064f81934064a018fe10183a4bccb9760905505d82c100192a064f018ec064901931063ec1930062ddab01925a6541090418707b366e00cb653052d4025d50c1060cdab5684fd0187837a3b766b76a0f20f30f60f7001920064b418f73f62f7329541a06e7194e8136b0018fd064d8192a063d018fe062c440b02760b17fd060e01f8191e892c01c65d718ac163f6a8061c65f194a811303ea001933064b41927063b818f10648818ae063e018fa1d70ad27326a1300ae7fa060d41ec1856c01fc8241a9aa81ad0c2dd318ac167d0ce85db73a058f59ad0e59a50f1b944b00063dc18eb064a81924063b818ff064c018f4063e018f5 0x100b910307fb6c4241001b24067ec1a2287db63a07b7f2e281225001b7206ce81b7106d981b6c06c9c1b3606bbd8c819fa067fc1ab00c197d0e3068c99b81a3300a874404197e065f4006dc019f8065e81af906aa41979001b6e06bf81ae9062f81b6906d901b6206d8c1aea06cb42a8197f0ab066f819f2067d5398025cc5410608c19a20f00740e74a50c484c2d398f402f02981cd7acb9418fb069ad6882a5042017b41fc061e8006d801b2a062ec1ae606cfc1b6b06bfc1ae706ce419bb067bc1c87f938c3b818691330a7065f0186f06998614187a097a418657f30f5068ac18bd061e54068f01878069cc1a72001ae606ce2ea150a414e2ba87319041a39069bc1876061d40062dc1ae206cd41b2c06cec1b87e83a81865065f028c19780a4061f82a98c418615bf5e54e0001b25062d81ae106cb01b3406ce81b2b06b8818640a2065dc28c1a610659819e0062858c16faa76d92814be87db64a04187e5e2060f9fb01875062f4187c0698818ea001b3806c881af306d8c18b306cf81b2906afc1b280679c7d819ea0619c1a3e0658c2e7fb6d8641fedb62907fb6d824100b9613061ced86c100b96230402e580c1061b418ae068b44066d81877062d58981a3a32a7a47a1f719281061a41875061cd0ca582c1001aed4b1067e41f03b614e010619c19f10619bf190864106190006ac41b2406bfc1afc06be418a606bf8031950c100cb65704032d51c106681a065a03ec1bc19640700629c1abe066d418b1cb43219041abc066b08062e9a739651a041e43062ec2069e029c295006684006be01afe38dec19a00a3001b2a061fc1b2506bf4388a0e3fedc4190436d94e01b65c41b04006cac1affa87b43b041ab15a806ab8006bc81aec06bf81aef06bfc1aee06ca41a62061d818306a4060b01872061f41ab406acc18a714182db97c43b0418b0edc4319041aaea96dc4b04006bb81abd06bcc1aed061d4187900987310418ad301a6ecb6541907f1950641069a41e0006bd81aea06b8037190e01066e6a7719281060cc183d060d018a52e3060d418a687a943a04a9018350e87328061fae5681001a7606bd4186b06bc41aeb06abc1ae1069dc1aba06bc003b6a1010ed873804192e1ad503855064a818a10684d247b73f9ac10f31019ad060cce52b067c819f37ae060c49c018ad52d1c2068e8182e760060b41826060b07846e0006b9c1ae506bac1aec06ad81ae000cb62304032588c1060d54e15cc18270628d2dc18282acedfcb7a04182823e0ed753804f84ec41867001ae206ae81ae006aec1ab1069b81ae6b65c64b043b07bedd718ac1061b0032dd5411ec068b01863b52c61b05cd8ef14bc02e548c1068bd5ae0ea54a817fe001a6606b94183b06b841ab706ad01a6706b801abf06ba8192068031d84c1fedc65907fb719241fedc629045ec3b6a0e0100edba50418f60eda98805c63f1eb661097210804183fb72c61b041877a9db72a04197c0a92108041a222e9a83b92b04182053d0618c006ae0182e06ad01aa4069f41ab3172253cc4348d82a4c4201773a9db73a053bc6e94001aa5068dc1a6f06a801a7a06ac01aba20197b7e4066e41d94ca014ca7f67eb09fc5fcc19b57e016211f88006a9c1829062b41a2087dc65a04e3f5001aac06a9418277bb7bc06080186006890928b06984d300069a81a7f068c81a7506ab01ab506aac1aa4060980150c98106698014c8581065d1ef419b2343b72e5486413a17ea7ec066b87c04ededdeec4f0afedc61906a5f71ac17ed009743505ed5fe401d0c881067f01a39cb6410907f19042410db643807b6ff1ac1001aa47fa06a801aa506aa41a7f00cb97504025d84c100fedc504efc4ec4dc0319054112a7607ef12b133062c72dd042415a3001a6c069c81a7f069e41a3c069d01a3a069e01a63069801a6a07f0a76fb3bc1340f71350726cd16b0eb126065f8197f7fc6ec00c9735046801b938d4848076060ac19e21a13f24e4a8dc97a04369cca014a3daecb7a06a2d94e810eda85806a16d8ec13f67b8603f818fc7b4001a64069a81a32068e01a70068d01a2c069b01a61069dc1a3f069f01a62068c01a71068ec1a81ad4858f01965)) (cond (Nat.blt j 10) 0x10698d9ec1ba0542610b04197f062ac0070bc1c380718019ba070a41c32070fc1c22067bc1b7106fd018681341bf1e0069fa9f71968106df41f41f818a9001c31070d01c670709c1bf8070f81c69070f41c631e1b96c41b043b1cb05f81a731c1ba106c981a2ea5db93a041ae706bb5b981aef5a2069e46d44e43d4be61db712c112b0076414041bee06b91cb8006efc1c63071901c29070e01c3e06cac1823876932b05b9c8c08c40070801c60070d81a6c9743219055981a60001c2806fd41c2506fdc1c3f06ff81c2d070d01c3a06ee88b9b91ffc1b2806b801a6b4b113c06da81a292325579cbc81b3a1eb1c032d91c106fa04b5ca1c9021346be068e818e41ec066fc006fb41c23070e01c32070f41bfc22c6e27fd06c981a275e51e906af81ae400b873504182675a963a05aec7a48855dc1ba6cb83219040070881be906f941c29070b81c3406ae83721d60106afc1aba062da1f190e810698418ba5b50818215226b71e5068d15cd6d95bc0070901be6070a81bff06ec41c284a206adc1abd06981be2e17992c13b206adc02a619810c19e66b36766b41e2068c418bafeda869055916fc19b23b8001bf107099ed1ac018bf064b019e0066e0196c001bfa070c01bff06f941c2c0709819a106eb01a3d068f32e5d8e412b80763208042dcc064e019f633206dcb9753906e5f292c106ab4783290c8641068d1f00b9735044925ee90e811f806e8b6ebb12c10a93208076dbb12c1068e2a76d8e81a97b63b0418ae001bea06fe41c2406f9c1abf0c192800975340419ab77e069f819f9001be706fa81c2106ee81be006ff01bb406df4197206fac1bf706f841abd005321505cd85e41a2d068b019a64e2064d8c069b81935065a9df0196e0d9743805df5df8dac197c0618019b506dacad36dff9ac16d08d580ba01a303b806194ef02e9d4e01a75c64b0767b29e81feca61907fb295241532a61b05d52986c1b9ca53a04b858b0006efc1bbc06fc41bec06dc41bb406ea01bf5065981beb06ef89f89067f81a760973108047c4196c72a06885fcc1b7f0609c18f2062f072c1a267eefca976904183eedbfcab0418b33f727d3fbdbaec6b04997ba65a0418f4ca65419041b3a001bb406eb81bea06da81bee06fbc1bb706f901ba727709732080419f6069b92bc19230eb065cc4ac913e06ae41b2e063d41a7206ce5da41b38c654219072e550641060b0006df41bea06f80a8843ef52c275066ecfcc18250d975380418eda97b65b042e8006f9ffb6a5a411b106084196b001be706d841be57848c19fb0ed1360be001bad06ee81bae06ee44f41a32063e5d8018f8762063dc1961663a8b753a04006ddc1bb8067b0b981b6d064b0006f841be206ef41ba106f8c1b7606ee01bb74419ea40226506a9019ed060a8306af05941ab868b95f80192b001bb606f801ba0066a41aa26ab4e706af0006f801bae064c01b3b06efc1ba606f841b7f06ed41bb60fc067c43f51493068139060a01aa1067ac1aba00ba97706e9cc86410eda73804036a1c412458018f70ff067c544e47ba5f2e54c641753c61b040254c881a8dc75a057b6e7190e81b9c743a041839dc7e64b040064901b2f06ea01b6406ecc3c019e5632067e81938067a418f00fe001bb306ed01bae06ea0192306cb81b7c06e841ba706ec81b780ef06790193800976430419ba0064211041a7a987321904021d8d41007632205b8418ec3230064322043fd896a56d92c10a95328042524629064bcf9818e8062f00063e81b7306eac1ba906e941ba006d801b6906dfc1b6f06dc01b3e063a0398183712d06ca109179ea1f71ac1069a99b403b718c1edc6319041a69edc61090419ebb95c63b0419b312256a066c96e81af62fd06ad0bf81ab506acc006e941b7906dfc1ba408196c2270699819af12e06af81ae352106bc4006e8c1b7806da01b62069b43104c420f5066a4192c5360629c1ab2069f9890006cc81ba206ce01b6706df41b3606dc01b7706e841b6106e8c18f200a98710402a1d40112e0689d9f769d0c6414002a5d181066add8419ac06ab41a6006000b961507f2e5864147c066bc3b694a016802a14881068ab2d8c8641181ab8068e81a2247f201a7322c732910b061db6c6c1 (cond (Nat.blt j 11) 0x41e2d4f0001e3406a84006eb5cb40078b15d40078d9cbc0078d41e2f2bf001e34078b818fe001e332fa001e3106e9fb6dd8641001e2f00b7613040078c81e28739001e313ab001e32579001e31072e40078c1aa40078bc6cc006df7b6e94641001dea0db9518040077a86bc0077c86d80077c401d94501001dfb2f8001dfa068ac006dcfb6e90641001df606c980077d819fe001b6fedb6419040077aff2d90641001df6077c01c7b001def22f001de12f8001de007798bd80076fc8a00077b3b728c641001de906be00077a49b4006d8bb6d8c641001deb077941c7d001df0077be61d8c641001de2233001da006efc0076e41bbf001db40765318040076b7fb10c641001dab076f0b800076a81dba073d00076a72a50c641001da7ed74319040076972dd0c641001da306f880076881977001da1674001da0062980075fd6a00075f81cac001d7d076981830001d7c5a7001d7b060bc0075e97840075e41dafb964319040075dc0190c541001d750064313040075cc18e1001da3fedc2190400768419ba001afa638001d7e06c800075f81c60001af7edb6219040076801d7a071b80076941da4065940075e0bc40075c01ce7001af1edb4219040075d01bf4001d6c072940074c661508641001d63f654219040075846b400758299508641001d6b364001d631fd001d280f8001d295e5001d370043216040074d41af5001d2e0db9708040073f41978001d62edca60904006ae94900075901d3efcb9609040075a2ea1d8241001cf50db8508040074e7b7290241001d3c074d8bcc0074a59840074a01aa5001d2706ca40074980150c081001d36074c32e588241001d2ecb94209040073b6610c8241001cfe06d840074abb7284241001aa25b8001d271ac001d2b074941bf2001d30074bcec8007493b7104241001d21063b80073e49f80073c81c76001cf13ef001cee0d93108040073b09a80073ace900073a81b6f001ce92f4001ce812e001ce706aa4007398298c4201001ce47a3001ce30863108040073841ba7001ce00063102040072f81bb6001cbd0953108040072ec1a30001cba06db80071bc8d00071b88c00071b41a67001c6c0a62108040071a9dd00071a41bb5001c6800621020400719801884001001c640952108040071881a29001c610708800718001484081001c3e065e40070f421084201001c3b068ac0070e81b31001c3906eb80070e001084081001c360042100040070d01b6c001c3306fe40070c81c3f001c3106ecc0070c01865001c790032106040070b400c84101001c67071e41cb0072a81c690718c1c3f071c01c72072bc1ca4071b81ca3071e01b41b780098621040218c9c1328631a0401d8c44141906e981ba5064884c00260c841278008632005ff018ad06fb0188d975321905006b8c1b7306cb0b5d0ad5f4196462206ef41b23070bc2f6994c8641066f3254c86410dcfdd804daea15064126f57d1c0071fc1c79071b41c7a067d002a184c112852e329968157a063948b7f2a186410c2bc9ac1a7cba8c95b040071bd7815d4ee0ffc0071a01c7f070fc1c7d071cc1c79070c81c2e070f41c61070d81c7e0719e614c864106ae01f49b07d9d88021d84c10086516041861249841be606ef8306bfc82bb6a146415b606da0b001c74071e41c3c070e01c6e0053213041af806bf41af7060e802594c0106bc949904281066adafc791ce548281001c75070f81c60071cc1c6f071a41c24070cc1c2c071d01c3c071a81c3d23a06efc1aaf1ed0f91ab007651604bd81a7f065b019b506bdc1ba6007541404906afc406a98786a371968106cff2e15064106ca43fc4e40070d01c6f070e01c2e070dc1c64067d07ec1ba35f70b50668c381699ce550a816b7067d4406b8d9f40071b81c6c071b41c2c070d41c6207094798bc19e8196a06fd019f4fda961905ad5ad01ae1 0x42877759310a0400a1d5ca4c42810028730609800a0a1d648428100282606bd800a094182b002824062b400a1b41fb3002822537210a0400a0801dec001fff0a1ad51884281001ffd064c4007ff01e6c0028755f9001dee00fedb5040077b16e000a0dd88c00a0e41c6700283806fec00a0dc1c6900286c5fe00282607af000a1a41af3002826061e000a1941bfb001fed06ff0007fb16b8007fac1cf6001fea063b4007fa41d35001fe8079f800a1801aac00282a073d800a0a41de2002828066ec00a0f578000a0f0032e5cc1001ff562800283806bf400a0d402e61d810028614e10028364b900282d00fcb650400a0ac0372d841002831fedca69040076a5abc00a098032e984100282600fc9650400a0901e7c00282e0a0a0196b002822073e800a0b01bbf00282b00ba9620400a0a01d7e6e2001d7d071cc00a0adde800a0a828206e2002829437002828076b400a09c1b7c0028287a200282700d87630400a0940361d841002823073b000a0881f7f002821073a4007fcd694007ef41965001fbc00db95204007fc0032e5541001fee00cb95304007e9c036e1481001fe906adc007ea002a61441001fe606b84007eb5b9c007ebc1eeb001f7f079d8007e880261d441001fba6b3001fae00e965004007eb01caa001fab0ba965804007ea402a59501001fa500d865404007e8dd94007e881db3001faa06ca8007ea4029d9401001fb3fedca4904007de819b5001faf76a001f78076e4007eb93c400749d5ac007e90032d9141001fa2731001fa906f90007489898007e856ec007e801c2e001faa07e93f2e59241001fa8061b0007e9c1e31001fa653e001fa400b764704007e9c1f7d630001fa63f6001fa7078c4007e9aea1d9241001f79edca549040073c7b6e95241001f355e6001f7307284007df41f25001f64525001f6307dc7b7195241001f6107798007d801ce8edb654904007d901f3efcb654904007cf1efc007cec02d95041001f39fca654904007cdc19a0001f3600a654304007cd002995041001f32008654104007cc01d26001ef700db83204007ce419f3001efc00a983104007cd819f5001f20078ec007bc01db8001ef743c001caeedba63904007bd002618c41001f3907cbccac007ce81de1001f39ba8763904007cdcea0007bc437254e01001ef2071a0007af8182b001ee1075b0007ba002614c41001f23321001ef00d9653804007bb81d7f001eed009653404007bac18bf001ee80a8653804007b9802194d81001eed0a7653804007bac1cbe001eea626001ebb072fc007af41ca5001ead06db0007bcbb7190e41001ef507bbf2e590e41001ee1068c0007b8036950e01001ebe6b2001ebd7f7001ebc5f4001ebb07094007ae81826001eb90609c007ae1f9c007adc1dbc001eb6739001eb5008543004007acc1823001eb2077f0007ac41a65001eb0070ec007abc1d68001eae620001ead077f4007aac01950dc1001eaa061ac0079fc1beb001e6f071cc007ab0fa4007acfb7298a41001c2bedba62904007aa7fb258a41001eb237b001eb507aaf2e5d8a41001eb5074f8007ad1cf0007acc1eb2075e00079b437254a01001e6e061d00078f81c73001e670098521040079b836594a01001e6c0096522040079c401d94981001e7bedca42904006fcfb6e90a41001e60065c40079d41bee001e7fc987429040079e01e72073bc0079c72e550a41001e7a067fc0079841e67cb65429040078ff29950a41001e3d060e00078cc18a9001e2d1ea001e67cb97329040079ac1e650678c0079932e54ca41001e373b4001e3576e001e345e0001e3306ea00078c81df4001e313b4001e306f9001e3cfedca1904006ed3fb6e8641001e21061d40078dcec0006ec0bfc0)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x107ea8aa80090bd9f88a55d138d39179cfb8c348667062f405a53ab353e88b15dd098cc4bc4ca1506814e132433b4bf142d01dbbc9754190429bd4f91a53e0252cffb5d864175db64a05ff806680a6a8c812f400fb4a92a11b7074bff2a586412793c1fe72a100afc28a175dc64a0428677f97f8005a56ecf8d4c9842c16643a0328641a053b8880fe9a995915e41c2966a4ad1a6069a10881bb23a200da832060cae86c1ba83219042825832a61b049c01fbe2784a85b309ad0297f068bc9ec2879101cfd1405744b14ad2f463c97542190428770854208041cfa642a10b0400a0bdbb400a9b372bf9ac1002a7a074e400a0ac1831002ab506fd400aae2e5ff1ac1002aadedcfa6b0400a097b6fe9ac1002aa3ec9fa6b0400aab02aa6cb9fa6b0400aac361fe9ac1002aa3dcaec6b04007fedae800aa901ffadb7ec6b0400aa9c1ab0002aa60a5e400aa96a5fb1ac1002aa50a69c00aa92e1fb1ac1002aa2a87ec6b0400aa8019f0002a7d7ee002a7e6f5002a7da87db6b0400a9e42a6f076bc00a9e81eb2001fe8edbf65b04007f981a2f002a6a077c000a9d029b2001fe3edbf64b0400a99b2e7d92c1001fbf667001fbe668002a680a5b8007ef01a24002a616b7002a3fb97cb4b0400a98c2a3d079b800a8f01a27002a3b07ebc00a8e81f79002a65876ba4b0400a98e1daa52c1002a600a39000a8d2e5728ec1002a32065ec00a8c5ae000a7be61718ec1002a2e732002a330a8b6e5b10ec1002a2bb95c43b0400a8d61daa4ec1002a330a8c81e2a002a32876dc2b0400a8a82a24078f400a88ee5728ac1002a21b94ca2b0400a7fc19310029feb95c62b0400a7f019710029be983c62b0400a8941aac002a24876a92b0400a6d4197f002a2007e8800a7fc19f40029b20a3b400a7f41fe70029b00a2c400a6c41d740029fb0a7ea1da50ac10029f8066ac00a7dc286d0029aa853942b0400a7bc29e9b96ca1b0400a79ee53286c10029e5b93ca1b0400a6ce50f286c10029e1b92ca1b0400a6fc18ab0029be0658400a6b419b40029bc067c000a78429bb5a00029bab95c41b0400a6c5ae000a6dee53106c10029b5b93c41b0400a6cee4b106c10029b70a6c6e5b086c10029bb876ba1b0400a6e419ff0029b8876a61b0400a5e81cf1002979064a000a6d21da906c1002976643a41b0400a6c21da8c6c10029ae876a21b0400a5cd952886c100296e643a21b0400a69dcc400a4e8286600296a0a4ec1fb300296907ad400a4dc1f6900293a077e400a68829a1876951b0400a680297f0759400a5fa1ce506c100293007cfc00a5f0297b876921b0400a585509906c100293f542621b0400a4f5952842c100293b529002964edfb98a0400a5881aa100296306de800a4a9bb400a4b01baa00296d87fca6a0400a5ae1fb29a8100296987dca6a04007adb6fb2968100293806ad000a3fe1f725681002920069a400a3fc28740028fe97db95a0400a3f01a2b002931b9ca75a0400a4bee72996810028fb07ad800a3d81aea0028f50a18c00a3d01a350028f3068f800a3c819f1002927b9ca74a0400a49418a20028ee6bb0028ed4e90028ec85db93a0400a4814d400a3fdfd400a3fae7290e810028fc5720028fb5700028e80a4941fa00028e7749653a0400a2d818250029210a2a000a2d01f290028e80a3fc28340028e70a2ca16550e810028e5759543a0400a38dd2550e810028ec83dcb2a0400a2d41e3a0028b406d8c00a2cc18fb0028ee96ba92a0400a3b25ae90a810028a7839752a0400a29428b00a0c000a2bc1b7c0028a30719c00a3a81e760028a1078ac00a2801d2800287b0659800a3981e7c00287907dd400a3921e54ca810028e2879432a0400a1d01ff00028770a28a0e5946810028a05ad00287f729651a0400a1c81f26002871839541a0400a0ce1e8842810028b5879610a0400a1e42867859310a040 (cond (Nat.blt j 14) 0x549db9c1ad5c4ed08a55c92f428f55ff6b73231a02c1d3f079b4c9035751f71a132f5facba921904cd8066246257256f4615705690a0f41dea072f5ce50c2810a6cd6f09b00218b9b880190c84152f5226e256c3af56d5661a227e5fa2ff6b207c859859818fcea9496152e8ac1144077f42a1d4201072e1d650c2810a6b96dc99c056956c1ee07d90c997c4287432e006f95817b41828169068b000c5f06897d13897e81efc00b642404fac0695912dc025cc8413a656453d1f756e46043667567b7e85665a6142831076f81dbd072c5ee43095ecfa8466a5f770292f06ce1b85881cb805623a55636660a1b44d4286f7e40a8fc2a605f00a3b41e3e6e05ff72d0a4f1fc54a404ab72223457a01a1f45783e71d99c043c6775a24324991f35603725631ba2fdcba761904d4aa18c9036e9d6010a1a72ea44241070e5cd0025040c1573074a54d90428100c212946d06d46e46fd4f0ddc6c94e4df10ad4d54bd5a57898e84a05a002a440c172767e7f35705e66360a1dc510021d4c810a3f81c2b074941da25396c2a818322300a92364375eb539420a0406330a3801e316b30a1c01e6a47b070e00394d0ddcfe194e842c10748428be078bdac41e68014d8bc06b86c86acc5330a7948b401d4c8810a0f4bdd49d5858c81dfe120875ba4b04fd1af1bfc1d5082016ab5670a227900452e37152f4e807f5e4c95421906e55086411e84784714701fc5ba1fe6e016207fe81c4052b36e3a53fd1bd1e352c62f46c46d23f07894988991bc0de002a5454143f3fd4761ea07df97096f97941d6b077dc1da552052e2f02e80a0d8052a5233fc52c0a6881f7d0d9f59e84c172ed32a4e5077d93fcbbc28352e752d0a9d41da413d0075302056d8ae805273a13f9532570432236007531105098367c67a4bd0074326041cfd4005254fe2323f75270a5f46e10b51d028f543962b17d42c40d5304345c0299444142e4234e95233f54ff6275b754d5272e10a0bcba53e54cd4a58901968074f43c9185bc94ecb0db7308043e1cc2010e873080450a181b95cee90a810a0f83aff2908641ca642190479001ba0a0f54532a10b054dcca5502811e34b97332220089cfb06b53e9084500a94110424fc2b60a090af94a039db9d4c05c57e50a0b4ee064f46d91a01d324210a3a50b57fd2f93e0fa97f01d39241ad00a0dc2838006ad08119c28e842c5fe4223f722542a4f73e95220a7d01d720a9a04c88f826656b85a70ea6b552f6b4013dd3c0890fa53e4296f1ae3fe00a96150402a484413fd4640a3950a4ffcfd109074f436e2233fa3e64f252f52d7fa6b94e72b3199a19943effb288641d9eca6a054b819374e82b807ff8ac13d82a3e075b61d2d8ac1739540a055f0a8005f31af3fa3ef3273f843f0a381090ffc029d84c11fc3f64ee3e04614ef5a25a9cb5421904025d0841074b419310874208041d664e1a87b54b04ac0aa01ff60130a0a8fd1488fa40093a17b018e207ed99b07d9200237b4a75a422d4e73b917b4f25eb5a63f55fd52a2c6b429e46a167c0ba45aa0fc9480f9c04a65a34e63b84eb4f05ea4b25a942b3af1914fe230150c90c022a91ac67f67b6af0a381ab00110c53a90a8cdd9d451795e95a80cf950a13f8fe87e48c15e4ee01fb35a01a5076c93a42a5082014ba2a2 0x5180025484c1073ec1cfc0a5c40365d54192ba61a05e91e8cfbcd9829ee735079c80299054137f4a8fca9649045e41d2106dbc6d25cf18ac106dfc000a6215055e9da42e98420100242000ecc1d72012752961b05db021d44201759641a05da1d6590a815664af56d0097521041a7c43d3fc3bf3b1191e57b95bcfc45fc5ba5d6992c173b00a9623041d6a06dc81ab30a194297b22106bd50d5db53dc2b2f07cc8cd06f830a6881de53a1539610a049881c3201bcddcc29300a2841aa2015801aee4386f23ef2f71ae00a6413050c402a505c16211be4f209dc029eb07c9c1eee014f5298ee840cde0dec1afc076fc1eed753ba2b049e99e40075843f02ed9dc1dbd1f60ba01ba0c16122b06f8c5c9bb41dbc0aadcde0cac8d40069c14e5288ed92fd5816f81ae757973b0087524041ba806bd9b00875220401d509c1007542505cbdcac015080810053202040214c94173a67400972110429230a5c0021d4d810a49029232c283e7601852e7fa64209044dba99082411646e1176229642ca1b04c801cbd13d12800ee028220a0906b81abe564072f042ff6e222c014ad1d12c4283973b66d53206ae4e94e90aa838c1e2a3b9167074c81b3a069ec29641ad06af52c158c1cbb73ba92a054a58428183dc62a06a4b186c16bd00ef4e807e4282e5b0078944b7299082416b82a4016e56e0fec19dcd5ea199903fc5bb3f6296f08d0dd897a75f063d5fb0c28f80087534041fb30a30a38d6b4df401de958ed7e57b885ba37423223a38fe96e4fd08bc195ccde999902c16d8fe52a16ddae848028ff0097531041eb10a6bd5f81c2237b5ab6b6072e18cc02990d41643a10b04ed01c6a37806afcc857c01b6f0875208046996d14d83b614a0106ca0ac17fc0096d0db88c083f426417f1a15e00a1d8dd801d6bcfc898c2aab1179d0d97f5ad86c1b9d7c8206aec297b01d182aab007532304191ca96b4fc0477866a016b569843f05af078f81cfa0630aaa9b0abf53e1ca59bd6b0fbdac10e028b72be0076416058c028b86225ee06a759320a0429a4060e55c4061c996a87a1ab42a3c50e312a4a17c2bb5730a68c29a2668736083886215d81ce673d017725245ed5c824bd072d42a3b6ac4cae829a20a68599d2a8b4a8735352e9b817ac289b9d7c16a56b01fa40ed36673c0a2d13b01bf80167240a8e9aad220ae45e95c429a10a6819992a4a4a7a95321905ccd3c0fe42e42b6207aec281b957b969d7d0aa55ec35aa0eb062ec1ca5364073e4296657e57d07ec819f0b8ec95a0404dc8475280a8ddaa0f14ad85dd5b8297e0a5f40254c8416606624a54a373007ae119d6b9d9085a34755a457c5a806581ce02f0fd01d2f065f4360c8201731072fc032ea1c1735065f400d4914a850a8cd2c9ae178cf6fd77062e1b307a2345b84270a8c5a9c297973d0a5b001d480812ec0c00c92b20a8c5af4d6fb07857e4f15a95e45b773f1715b67c2a2f18bb4361c82010072b00760a8bdaed7912b9ad0b6f957c4ef2305a736a2720abd57896d56f5cf41b45be1d6d92c15b34b47002d90dc10a8adca54c2810a9530804b9cf9402a55141077f01fae061fd69ccf400a8a5ad4507057757067a4690a2d818ac076f82ae75791ef0e026c57a1f61f22710a7bd6f0cd028a27f033c53556c5a66770798c19f2994c64153f23e432a10b07fb29064127d001b01a0d6e86e65291820a8949a13841b3606f901ac698c918800151915d0c6e6)) (cond (Nat.blt j 16) 0x42a315e909fec2a290a6c42aa506e94adc1dc1be4074941bbb3336a800ff21e990e812b5761002b795f87fe683921d698ac1060cd4a855b74ae08186206fd02a2d06d95795fdcfe4fcc2b82b760e0010ae1ce98ac100a6525056d41faf0038d5b09fc1923395e169969594a986c100a651705fc09a15c42e9095cee9468106fb42af8060e801264e04a30bb0e70a4c538d4841e1a0bd87ba62a05fd5ff900a306c91d6e98e817ed06cec55662745e00a39881899029bb2670a0981bea47f4e422f47a073bc999ca40365cd0100d975405f917e4e67807c8820af802ba62f02018355bb0a20a4076f01db55fd077880563060d940abc818aa4dbc1fd81928016a53e92802a6206f9818350a4c400b80ff06fdd1f02d1fe41c314d2f01c57a42d9fbcd38f417d18892e4292a3645ec84ba62a041827070c890bf46c5600a3825ee98e811c2bbb0ae85d4e98ac12ea00a6425042bb807fb4182e5b4074da5e64b04ff0fe41f740a7076d00369d40127e6d5f95f1ff57d00361d58163306f981c7c076ac28fe2234b8003dc2c0b0ae073a9f9c0298c5414734b30684b00a484182b062bc37eb5f307eb41ae177b66c42d93ba61a0400ad5be0ab7e400ba6120402d8c54100b65350402e9958128653ba61a04a0db5328052e8dc8df05003b42991a92a9f5b70a27e74a70a3e0cc91f9495db48b07ed5e518c029d90c107306ff81e737b626006f9d78565a82ac2794dd4e986c10a6ac1b3e1cde49c3fb29da415e1669d9eca5a0695318ac13ea7fb0628478cd0ba5328041cbaa53c61b0400e507e26932957e7bf06fdca95ef51a128da915f00254c441539741a0467f97f87f606ec01bb515d0e98ac1070b16f5db41c2b075981d75072d5594ee20ee9ca812e4a72c61b05088de16b0006cd81d610a09d6adf9ca8800be077262061dc42f406cd81d600974328056a42072c0af4af82960633001aa80a9b58c8e80006cc81c25061918ec07af7ad5b72a33a42687ef6eb4a723e00d975004e841d3706189b84bbc1e7d0708c0361d1814ab06e982ba7001c10d07d958de841bb24714ef787951a095ba4b206c0780a3895813a12c42e8bf429f20a7e429b907daa5d718ec126406cb5f8dfadeadb95b9d7c41ffe5b32340c57bb0ba7528045012a529c2aa70ae8c361d0a0106dac05af072e41af62e70a3d41efc001a818fb7e646b0a2f214a986c1117b02d81ccfb42ac1a7b0728d898ac405b242c0644690a2e81e340b0130074e829af061edde15a01ff87bc4d7b17a97a1ec42ea54a010a7b1d4a986c17a6110f93947b108d4081b3e4f92320a6802b6a002b01953e8187e1129818ac3a77bf06194187d09888db0dac2af4061f01aff061e81879001901b3e06aa48c01a7b002a81876061f0029d50c162c5af06c801ae01928d2882979062a4e913ac7e5ef01862061e829a10d0953c1381c9cda25ee9928106c817f81afe00181e00ca9770519818731b10afe4ff01e771e8601c790a9de9cf186c10a2f8075cae9868161df41b344effec95490656e992815ab52a4213af06d9c029945410a2c4cc1ecd2de0f6dca813fbfca9549046a41d3106dfc791206ec003fa483081ab428b5257a153446a070841d263428e73fc0a7ec055dc8fe517764360a29d0b52d06ec306eb88f54cc1d253bd78297b1c1c6f7af06bbc9fc1b31372074bc051dc4fe107754350a298742c4b31ba00a9643041baca95c62b042ea54e0100a975004ee190a5d94e590681071a5ea41ae927906cacdb01d2900e3f229dbd0bc28a085ba62a0656e98a8177752a (cond (Nat.blt j 17) 0x16b137d4af062d1ed0206681806f90287c0aaf16e82bb6629005f5ecd4e9a81590025d4d410b0b56f8406b06f88380287a0ad9818ac5bb5b6062842cb2732941b041ca807f86dcf106c1079c81f8cf801797ba7afca632090698f106c10d96328041ca0d96ec4b04789ef81e699710ec1064bc2e994a01006e56cd6c99a57ecca4197276500ca64505fb54d02aec4a20b1e45ac4cd28018617a7065d8b8cc9d902810ad854b429f00c18a0061fe1ee90e813673310b3dc016e7aba73c41b05e071d97ec4b0401b216b0aff16b5abdad94bdcfd5b02e99060107ecc1fa207fd81e6b7ed5a9060d9bb5699691eac021d40814b532100d875005cec1cebca63219054a81bad061dc70d6a02ea5d6017a312656d4b04752b80b0dc1936078ac2c7c0619c1da07b53f22f30f607dc401ac00975450432b60b1e823f17b7061941caa0b0d41faa002aab076cdf070fc07355252a67c1d3a006a0192f7ed562525060f42a7f0658419310b3ec35a2076c41c3d0a90b1dca94acc01a7062f0192e7ec72452406c7345614f9641abd7a161689aa82aa750612e07ea41f7807fb15fc4060f02a7e065802a79064c02cfacb73219058bd681498fa81daf070ec1c60a973219048a02c7457a2b00a6a8a88013d1a449cc42724078f9b815e55dcfacbd4183e7327300b0b94801fa34a7077b4a8429f62af0aeb02c7307294013c73007dd0192c0acd0183d0abc82aa566f57d43d0fc072fd9065b41d762ae2e54f9002aa257d6ff51df1df418b7064a5c382ab60aca99b820a9d040d8ac81a535dfdaf403ef46b0a5bddc1da02a6132700257a06fa82833060f9dbc2b23004e0d5e12ef7750a8fc032990c1fca6419072990424106fbca9d3c8af86065982cb2765004d097757e07e10afd80258c8010ba632805bbd0f41c3c5735bb2e976f0a8e7f298c6410d97328041bea2b92a24ed01adc1c7c17c06f802829060d1d9418ea005d428617aa7a91793ae060a9bd5bd14b4b953c55bdcec2a772f8060bcdadac02bff6f9060ac1f7417a0778cb801c380b1905ed0ac1ca377a0001d4c4c156e4f061c817f859c1b720afaa1cee86c1873a41b045d1d9d9b9599bdc182973876e56b078acbddab02a317600a0907d1e945d81dbf070d01ce41772bc071fc2c60776427004a5bb40194c4c17690629018f67b46f14ec6fc0aee4ce42aff1f6007542005076b3fb07db42f0d6794f44721818211d8eee329928107cf81ca9c643209042afd5bd0609bf2984241074f8ebc9d81de7078ab63b1968101ba819a62f36390048548802a591c153307a061f13902833a943209050bd8c9cd4ba02ae906090ed17fc1de206da6d4f106c106087fb10424100dca4504b812fc1e230f6078889b804bf0a4941fa7953a41b072a54c6417274bc1e87266e12e20a0b10a400f80aea47982aef061d1af1194197066a060e1ad41fe35ba0a0a4689c993dcabc79d2ed9a5b81c94282b2e14204234280a8d068c1a2c06ec9fd61fb19681653ca1b0405265c2ba6060c886b9653a61b04206d07efc1b999949d185ce000f34f40a59549150ae90183037e181db60aba8186f6b74b70ef34183f5364eb572279268875a64b0569c1ee16ba2ae2ad0aaa1b841cd8914e99068106eac1f41d2b0c9201ce56733e506df654b186c1077d81ca0002ba0060b1781ffc28f90a6d41fbb3370659dab000ee4ff402b7f060ad2c83a88060e94c4182f4ef0a580756d2742630bc5a30719caa9af56f84061a41868433282a2b07ed56fffb190a412a80a3dd8a41fb95eb62e2b96204362f7542a61b04183b003ad681ad42963 0x4be82cab0b6943dc3f02be5008a8193a070d819e318186409af5dedbe95fd5bc30ada04b82b69008a418630b2a42da312d0faa65c41b055f007796f856e533060f42cb601f88ca3299486411ec0a3c14ddbd806236255e872d7e64f65ea0818e53660ada819af0b2cc2be9368060e8dd829e73260a1b41f2576e7664f8066d80076065f85101e7d082a2d6f45f04370a6d818af01f913d17a1cad799991db02065d82ba4062b819665b242f07fb818a97ccb40081e7b0770a6d42924062b42be60aea807b46a5065cc18b2007fc1979065e9f853c57941c8025d4dc17275fd5ff5b75e2435065b41df1438065882be36ef062a82a2876807fa81ef00a19d698c8029e1060d19f87e0b8cdc16ec507be20f658a8183da92a042a2a4b106c10ff007e81d623a71f5075cc0067064d5be41c56f4495fb56bdfb107a9430065a0193d06294180187f290c8196511bdc18421202720609819743e242d3ea6ea760062002a650a8897940720065dccfc2b3d063e004f76bb6a43ad6e64ed062bc43e0528066e419260acd0025cc4c107fac18fd09ec93ed0d8be418f200be42abe4b0433063c406a10608018e10f800a5413042923113f94d94dc1922065b02b30566532a41b042b30071953dc18f47ae43d0719803a75b70778c2bb56e073a22b073a0192056411bb818273ba4e73f37fd062f83d419390719194a906c11f25340097513042b2c43a0acb418f1007b41de007afc1fb977d6f6555d4ad80325d5410818223b566c2b10b1ec3c59801d340659818ef07b990fd4a407350a6b88c07b02b31065a401e91ea0f67bd3a15b16625a061cbdbf819266ea0627b45eb00a9617056b5ef4d7330738497753b23b30798db9dbc8714192c0adc829ae0adad007ed41ebb0aeb828f7064f4186f062f428320a3ec187b076801df76fc4e7369367943ca2b041ef3943a10b041b250658418e606c90191d0ae86c107b801e2c0018713e7575061ac1fb12f0753921b0400ca94380428e5078c01fff0ae9c18b40adad5cc186e002521102b6a0a3902ba60169002ea510176d00a9423040556843a5ec424fb24c76b01ebde99681ec018ff009642704029884413ab06181c84efdbb5bec1ff7953ca2b0426aa5a63ed0b4064d028ec006e1de92b1b8429e20a28cdc08c7e994ca41064c8cdccd4faf5fb2568106bb81eb5069d41ef500edd3d4183b76100a4213054b8df41929061e0e94287f0b0d10e802d5dc2fde9cfa0fb8ed53c402a50841760242c63063bc400a87550614e886c1573060d803e4060ecfa9ac16c32a54ca410a6e15ec317c96a642a042960016ac2b41828ca94219052f018fe73f00efc1836063b9bb97b09c9c9cedcddc2caf5e6060c5cf81eab4320a290056d0b577d5ba5ad5aa76d064941a818e6063942c3a5eb7d80cbec256c5a81a30609428a301bcc1942c395ea6265fc7733603713e50a2890d418210a2ec18220abc0ca0c901a67069d41c6b0069c18e46f20645a80a80b0e17a418e34ba6eb063841975060cca56a62533f5e30a29616ea4e8120636f975ca4b04dbc287f7270a2e1ffcc8c4078e818a23e2432077e830a0d9fc4fa128f5fb25281079a40063802c34062fc1d3d1f0073ad49c2cb93e44a700689ff0c8018237e3070072b1cfc1d3c1ef073a94982cb83e347f061fdfb87b81cf701eb829829b606f881bbe7ec73e37a37c072adc8c7b94954a5042813f10628c0065b4182b061ec9a41eaa36837e7ac066841be0002c2f5e057d7eb7fa))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x1065a3f194864100c6523041962063a90b9fe41bfdfec5219041b3c0b3f36a7b16c15ff0ade4196ea94b62b041a240066a5381a2e0626bc0afadb919b02aa266f076b187828a007e99afd18450b9a028a60adb02ba65fc0b0d82ba8068a01967101bae0d0abb5ff1ac13f406fc400b3dc1fac0b2c950b763a361002c6f3f6079e01ee00658c07b60b081980193c009068a5afdd6670a9f454c287b07e8420027b40aff98f8193a00ab5ad42be47624696740b1c82bef7ec0aedc2e610ad957d419f01e1078991e42c39076a6ea718ac106f99ea81fa6067a8ad57a41ee64f600aad97600afb5fa9acc2be246777b077a85068957bc1a267f8067a1aed98c2a796657f57f25a40aed42e3f0a1f42b6307ee17cc19ee4bf4bc1bf07891df019f70b1a51dc2d320a5c81e7257f4b507bec1be3079b41faa7be4bd06da81e6f07fa828e8067f41ea007b975fb29681064801eb00adf88b01eb20dba53806e97992c100a9d56af0aef819681dcf118c2be97f87777e609fc4186f5a00aec42e3b0b0f42aff7ba064e42c620679c2be3075842c6547306ee95ec28ed00a9946ae0aef4673b462776061d41de54d9b02c6b0678da98a0afb4bb819b60c2bb00b8e82c601bccba64190402a47aa0b4cc18ba074f81f7f0b0c0329d4e0100cba770403daa4e6670b1986142be8061ac37a70b4c018b707df02bae00ba752042e3a072b82c2c0040cd9c1f7142c06de0b9c19af0af98186935a9c2bb6075dc929dbd9c1abd8e82ba90b8cc2b710b0a42af70af942c390adcc2bbd0da9538041bae0aef42c7e0b8e019a4070882ce30708cfd002d5d91b82e3100776c7ed061ad0b19b419b96ac63729f9818645750ae982e300adb949c2c320abd02b70102c7c00eda86041b7606dd2a77196811a47b906eb81baa5aa0b8d000acf02c370acf42e335a9066a42bb70a2fc1ca50acfe1f6a568106fc42b60cba9549042b600a5982b61065f80667119f9f8c2bf30aeb5a998b82a6472900b9755041ae143c06b81efc183d0b8bd5b81b740b1d41b7b0acd419a5062c802740aead8f02b2e7274307be72a72956d06afc2c74009cda918dd9dc5fc18670eb59ad1acdef04b90a8186663623567a3e56300819ed3b506a981aba06a9cff1ca01d2d0690b4881cb601acd0a418656356793e462f7ed066d818fe4a7066b9dc9ac88d02e418f9060f12a01df56fb061996d96d0019485c136d061d5eb520b5d82b78ca7532904f6e276e6a30e308fe46009bcad81de807aa4032988c107e8d4ee98a810db530804067e7a47e6066bc18f73f53f662900eb952058a5ac01e3f1c19be066f019ba54ba62a051f25d2e8ac10a7c1ea8193a069e763a996815f40ed84380418ee84d972a0403fb063d8d981f652247a60779363aa5681079e41f3d01a8def419a63f967a1c23eb1a87a07f7229066d8d900261076e81cfb1e142d5aa00981a85eec19a4069cc1aa7a75c62b04fa01db8002d98fc5a81d988818320ac73e065e81998858f5b73c73a77f0097533048b4032a55c176f2019b7066d968040c18ee066c1fdb2a550a410a4995b5cb0047447372b06698292558023957d198e1e8c282507cac1d316ec0a289fb87fc88dca419ad3ab063acced7d91c1684197d061bc18e506007ccdc8dd0a3e839698b106c1fec4219044ee99710ac12fb071e4000b9751058cd7e019edca53219072a5486417b6009752304377b26c0aed81d296e40a1e81971061a07ed7e4e8d7b820619c2ce0735071d02f4801de9b8de849882b6c0adbc3f0022f067a018f0282e990a016f36be2028f987ba53a072994ca4106198032994c16eb064edcbdb80df57a0ed023ed0b7 (cond (Nat.blt j 20) 0x16dbd41c220b1dc297f0819766a35c28e206480187d0b4c41a75300066c5a6f47790828e1063fc187c0b4c01a74068e42ca100cddde196f3066c029e66160b9b5cf07d41e7d00cd8df5d94391bc1bb186fb06284e066bc29a80dca75805bc429e4477060b81bb8ca732190419f01018240b8f42bac068d419290b8976bb25e81068bc2c6c85da73a041b220bbb02e6807e881e3700de0cc5bb819b06ed06cc42e22068c96f44069b41ce5482e67081deb0bbad2f8293c0c04fb078d58fc0361d10106bfc293a00cb81a2f5bd0a581bdc19a74706ea7605b90a2e028b7063d41afe0bba01f22a8b743a053e0032dd0c106cf7b1fd92c14b407d9418fd06e881cf3daec75a041cf600ca51acb6e5060881a3f065a9ed42dc2ca40b8c42cf8060f1e801c28070c01a39074d491830699440b1882c30064fc2a2376a72f066c4196614293b0a58de981a2f0778c206dc9b992c81b3a1fa064e42ea600a6e47b40b8c01821068f819690b3dc183b77f0709c5a85b43b041a630b0b91a40214c8810829380a581e8c1937070b41a36064f02a207670658c2c3f6e606dd52e42cbf012e57d41936065a58c01b7d06388032419b81ec02e2c7fd068e819650b3cc183777b0708c1c2b068d1199d842e2a06ea98d4193a7a67a40b4f0296a0c1827065859b81a6f0da8528042c3b4b7079c01961062953e0032211af9fec1a387635e60c1cb5073f02e38079a92bcad01e6400c8436bd7ad0b8a5fe81a37065882cf0060d1de01c20070a01a3172a0b0b819377a37a10b0a02d39068f42cba0a59c2c30064f9d89794036a1481072cc1cfa0b8d81e684ad2b20798803660ad6b773072f7270aef01851069e42c6b1030b0b019357a4065ad3f81a35065801af50b0b8f841a3bcba7649042c25010fc197a0b0ac18e4061842eb7068e42c364e80b3d5cf819fe0b198036372c0aa6b40aee5c90e069d82c68790f82dad6b70b0982eb0252b0373d0aed539c1f610b3f019680b5842881dbf081975065cc2eb64720abbc1be8018b18ac1a37068ac1c6e00d8470afb02bee6b20aeddc882c660b09169d6982eae0619429f20a40b6adad42c630a7d01a36065cc183e1819714710bad02c620a49430659829610a6ac1eb310d9c1be70af891c19f82d3f0da9528042cf9017cc1f75076ec00af8216a4ca810b3d82d3b07c46c3640b8b806e606bd02c3d0a4801beb07bc01db800cecbccbd1ab02bb16fc0b1802bfe5a15a00aed81a270baa10d8183f0a7b01f81b7a06b882da5078d81e6d4e9061d837350b0f429ee068c3fb190e410b2c41af20b0f42c3b0a3f8193f7695ee0a3fc1db607ba81eed07bad4f01f2d00bc93e52f616a5ca81076ac1a3c529641a0402ef45bfc1f5a9c2abd6f7062b42c600d3b01a25064c0a068c82c3f0afe55f81a6b0b1e1cc13d82079a0007c6f66fe6a60aeadbb818accba9329053a81a23064b88068c02aad3c2abb0b0f42bf757c069a42c7672e0b0f819750c2ba67fe006531704a068dc2d7d6a747c0b3b01c81daf0b4c44001a3f068f615298ac1061ec19bc0b19d9dc03306f10b0e82c390afcd5e01a650b1c9ca81971068a42e7d631060d01e64065f02c600b0d801d084c114021d090143d06ed00201d19f9bdc19720adf81a2a06af32e9d8a413a7002c6d0b0d1c942e784af62c06ef8000753250401948441007521304196c065a02c6972101bbc1b59dc2aad067f0182c641a3a068e588d16b0301829060996e02e730a2c42b770aec589c1a224f34f00aecc2a217b0068ac1be0181f2f06fdc1fbe4f1068c4407ffbb7eea28106df6ea7f1ac10b5905018835fb196810c19734326240a09419419690708002ba5fe6720aaa19d56b81c330b8c418fe 0x41af57ee068e019ef060f8192f6ed6b553206c8c1ab90b7849e82d636fd2355f72ad00ea0e765502a9d90192606bb018343c2cef3f006ae02060ec19e50a1e01bef062994c4183d07c856c01af10b381ba81b220b8dc2de06af07984196500e9d33ef06adc28790a9763060ccd0b5e0182206090192506baddb0187766b0b5842dec0609c607c802eb7063e8aaea1ed8ac1225cf106c106b969cad06c1141eec072074d0287e0b6f20f69ca8106bf403a26660b79ce3ea06ac88061c82d3c0a1d02ce90a473e060b82d73064801ae6006421005ff1cf9d99ec94b82db00a1ed3ac406bec2e300b6e418a5074c48b69ced06c12a400cb41304037e0a073a063f01ae2068a8689adea0ed0ac122900cb42104598037b067d1fe1ce0707d7377601297ac066c419ad06a841e356ac6ab0b2a14c14901aab0a4942de006f882daa0b5ec29ef16ea1d5241ba9754906e9d506410b2fc2c380a4802cb7070fc0079733063841c780a7a00078732063d01aba06888192e0b3e029e7063800375077731063cc1ab90688418214c1af10b3f82e7a7b60aaddcf827fc7f2068a019e6078bc1ae7064982cf206e9904fe73200eecdd01d9cc018f206ae01a20481af00b3f5ed1de418200b9e42ab65a906bc56a81aee062fc186d0a88c50b3bc1cf90a6b81fe4067f840de8c2c300a3f92faa12d8ac10a3f0286d06b8c18b507c8d4801eee07bb01e2d6bc07ab14fc187100ee4207472e061ac1aa8066cc30b58418a5063c01ab67fe401aee0b9dc2ab4067f969c1aeb06bb018bd0b6dd499d8c19fb0668cc57c53e06b85aec1eed001cdcb420a6ac186a0b3b018ef06ad419fd3c1aed0b3e9ec9ce9dddff42e760aacc1aeb774075ac2a7f072f149419fa066881e7153c6b700e06bb01c9cb018ee06ad019fc0b3e5ec5ce72dd4ca4177506ba968dcd2e9d4ca415a306ba07066fc3771075a1cb81d2c06f8dde01c6785db74a0418b0068fcf6fa0728c1cb8067d54802cbe00ecc1b9ca018ea06ac1fe0a06ba02e710aab819f85a106aa01ae506b9818b709481dedcf419f5065f46066c14e018ad6b5061fc1ee757606aec036b728101b5c9c18e906abc19f7241ae70b3d1eb16801ae50b7f028f50a3d018ad068f40361d5016f7067c820a1913dc1e7f07800da41adc9418e706ab52cc1f7f0a6f13c818bc07b8803683af06a7240a7dc18e606ab019f4181ae40b3c5ea1db41ae357c069e1ea419a557d06b841ae2062cc1fb80a0c4187b102ce506de5ab837254f107b841d818bb5720a6ec1ab707b8dac54d0186607a8427770a3c92c828f10a18818aa07be003ae367061942dac0b6a58dda8c287b0a1f1bbc1fa15b101cbddb01a1c8818e406aa9da41d600a9d1c981e664f9067bc03650677210a7d018e306aa419f10c1ae10b3b9e99dadfc42e6a0aa9c1abf0f3530063daa5ed92c1077f8187907e4f14f806a9019ec0b2d52b81caf0a0f81d3e00195bfdb066f029f2281c2c09da41a2b064e818337bb0aeed7c02ca10b2ac1c3a07cdc187652300191bf9a066ec29f125c9c18ad0a6d019bf4a419d941d3c722074801bb7142efc00643230419fd081cf4073d41a7d0b1e81cb40b4e41a62001b3062462206eb82cec0b99aa36dd68101d84181be829ed141a3a064941bbc0a39c1e6b073c53c9880192e079b003a433d7dbe55066d829ec101d69066f019ba47f142da20b6818853c41b3d06794197a72e065b81bac009732005a9949c18f9081b2c0648c19220648428e55286380b9e818be066a01eb16e00a09d6901f7600cec1e7a066c42ca366a6650b4cc1a770b9854841f7506ed01bb2001a6a066b82b230047686f64419b2)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x5cac192c0bda02a7206aac2c7106ef02a3806be9adc0515065902d750658c19607ad0b88ce7b50b8f02e3a6e9241a2e068a41be0202f67081ab90bdc81ab006bfc1a2f06eec18e8070e81a280bdd405070a9c01b7106dc1cfc031908c10c1aec06a88019080c106ce5e8d3941970066a818e55240113f4065802f3e064f98958981b6006d981aa206ab06fa8f654a8173cd95ec4b040066e41ae47217a20beac1a7d06db189403f0341938142df5064ec1b2d6e1068d019310648daf418b90b7841981b6706bd418ae5b3cb54209041ae7068e0bcc19c1b3b0818e16fb6a26295e706bf41b6a06581bc42e7e66073c7710a9c802c18b7064dc2f3d0a99c2e2606da01b6773272a652c41b059816a5dd018bd009064dc1b29062d419a4068c81ced0646f806ce02f3b069ec2e2473006d98020193606ca018b4064cc1de37ab141af80c186f069901865081db00b7c01cef070fc2a636fb068847b02dbc62506bc01b666a00b9e82ef101cf0193506c9c1a30073ac18f0761073b00181862064c5df82df406298186f7c26f9075b82a6153f070f41d6d06ec42e690688401419b006aec1930779068fc2fa2069d14f81b630b7b57f01c3c0a98001019af06ae9df02df2076fc2f37082a217780be841a7306d897ec00c193106c8c2f366f2068b018af061a81a3f06181bd81dab067f01daf0b6dd9ec1aeb0027b500399e8100c192e0a8d6ea1d4a41061f8187c060a01b2f076f5edd5e01a727a3073e9c9d5d81b3d073bc1cbe00806e39f942da70e477e7a77f308183f0b5b829fc0a8d1a901d2d0a8d8b001b438ddf41a10a41af1345081dbb7e70618c18b10b5ec00e277c064f81b2410180c060e55d01b019d0a01af00b49de801d2b5730b3dc1873062c02d7a734081b3a0b9bc18e60738800e177b064f41b23069ac2d2f063a96db4b041a6e0022418365710690bf77906442506bb42d24064a819f3067c41ae3076dddf55c02d3a0b3d02ab5068061c01b31062b41a70072802ba0067d018bb00ef08060d55c020680be7787a17ed4829f60a8b81e760749c2a300b7ac01c19c19280bd777068d01a3a0a9a8194282b7e6081a325311294fc073e400660bc77f068cc1a390640a8b0029d4c817ea142a2dfeda769043b694e011657717b6068ccb982cfe06491dcc2a660ae81ee82d7c0b58de819e4182f7f8073b41d220aabc1893f2977192815a2066b41fbe062d01b300b3f000610b777177a7e63018720a89818ff0a89c2a292c30708829ef082dfa569677067982d6100ecced01d650b78c2d600e200ec8ecdf0b577829dbc18700a89018fd0a8942a277e410277a6770b5e02df8075902de20b4fc38403f93b20c1922061fc1abd782d1db89061bc2a230b3e418fc063fc2a610b3e81e5dbc193006bd81865067bc28a206fe4287b062c14ec18e50619c1ef107cac383f994ca415bb57d06c801f2c6fa06cac2f2c0b6a41ab207fad7e41ea1065b803b03f70b276c1c6061b42a21063e8183676d7018a906b9819f1064b81af40b5fc2cbd0638c40818630a2801bf7062b94e41f29079a96e95f01aff6f907cac03ae3af0b176b1856ddd0186c0a88018f90a8842a2377777667300da976042d730b7cc2dae074fc1e680b4e803f43ad0af769064ac1af1074c81a37201aed062981ae3067b82d7c063801aba0d9061a829fe0b3d018f7069dc29bf0ea8328042f2767056053c1b6068d019bd062a9add5e0196972407107a802e7d0b1d81fe65f3001831068a9c8829e506ae003aa767581ae70ac766064a01aee060d90299882d7b0c18f400754240429fa 0x106a8c18f3063c81ab966c06e8c1aae40a0bda42e790bd9c1e2b0c18f60ba9549d902810b8942faa06aa5991ee01b7a0bfd01b28118bc00a846b202e77078a42f655205418f006add9a81ba106ab018f1060064ec18ac07dd5fac1b2710bc5d65042810bee5bf41b7876ca7db63a05ae98b0db400a54af142f624818ed06ad199c1b7e06aa41f72081ba10b9d01e264fd069f9d07ca9adc1b6d06da42e390b8c834bd101b23069d1dac2eab002912b840b9cc1e25702f625a90bd8c2f6d0bd853f11063b01ab366606df41aa8069f42d6e6f26fc063c01b686b206db018a80a76108041f70a76dc4b042e2f069c52e82f340baa01b2076800284e063a41ab066306de81aa5069e819c1e3c0629c2ef5063dc1ba1064d05068a02e3b06aa830eda728042ea72c1e247ae6f80b8b41b68002ef30650629418f5064c830bbc019b306dfdcce9d7712c106a943072e419fe001f4a063941aac63f06dd81aa1069d950bbbddb02faf2e67a506fe0007c241a75501afa4fb0beb9dac2eee7ac0ab89f85395ac14901b62001ec80638c1aaa63d06dd01a7f064cc1975069d01e36068a01ce20bd982190ca010aa91eb01a210a863280418e5a86dc4b07f6a19241067dc2abd00a87220419aa061e9eec3f69ca0107d89aa42f3206cec2ee94fd06dd42ee64be069f1ca40074698a02f330b98c1df5181ced073b837a81c1aa306d941aab73100a7434040072102e78618982f31282f305770bcedd981aae0b9841df3061dc1c250a0a41cf70728c2f7f5f30649418760c2cad0b7ac2fa4065a086bf062b32d0c824106d882fbb001a2c068a81a24073c81d2007bd8006f4795588c2f2e1c2f2d5740bce0306d882fa1081c220728019a3064893b82caa06bb41b337350bc8c2f21001b946220bcb460bcb15cc2f3776206ac81a7206cb419f6072fc006d1536210bcad5c82f2c0bcd9d844069f02f2a06488207eb01871069b41c7e7ba7a10bdb8006c1126200bca95c42f2b0bcd5d803069ec2f294e47af0ab802fe9082e2706cc1ae81b68065b1cc81e99dc1b2f001ac2f2a0c2f295700bcd138df8dfc928c1c2006ba4006581ca419f2065a82de30bbf01b2e0b89400693c1ba70818fe660666067ac1b2206ae08b428a6061b41b7306dc02bbf5fd453841afd4e20a0901a784e47280b9bc006842b06e95dbc1ba406e9ce063f02aa40aa8c1c7f1c1a61066fc18b1062b48b19881b6f06adc6063ec186c7b20b6d02f26cb875490598c1b7606ae447e70b9b28f658a817652b567c32d06f9029d4820106f91be41ab60018a1073981d3f0bdf80062062bc18b90bcac2d3d001881b7e06dfc1ba1217d9db42f200bc8419680d8e82dae638142939061981b790bca41cff7b006ab41ab857d095edb902f3d073f807e10b9996b460018065f40bbf819340bbfc1af906abc1b6a06d9decc2bb6065f8293706b9418f37340097301041fe67b34ba06bcc1f740b995bf81a6e01e742efd060f819605ed065902efc06de81b7d6360b6a819210a4d418620b9b5eb018277ea5ec06aa42d7e069c82060901ce00b5073e807bd0b9882ea8f65ca815a801a6cff8196606bc4196a065a42f680b5ec1b3b1c18b6061fd7a418ee101b7906ddc30a9dc2a767a5071c9bbdbac1be6069897a9fbc193f06f854b419317ac06aa81aa7630b54c62b0589c1b6f064d82a3c06acdaed6d828370b8fd99dce4072c6307ad06aa005d80659c2d781179818eb061f0196606ce019e30658c1df30c18f96eb6ec064f81c6f0b8fc2a7372b09a982d610bc840061dc1afb067cc19f10b7c819eb0b7c42f3206adc1cf3063e81cb90b9980581aba068f5794193a) (cond (Nat.blt j 24) 0x1068c4032a15c107280af01ee8660266cba5419040341bcb3d3b0c201ac1c8281af41ab47fc0a3802067f81f7806efc187d0a1943f1ae019ea06fb42ee40bb8c282507ae81a2607f06ea42a76067fdab01b78064d430b7e818a4264068b828f5071f81ee600b06a293acc06e1c1c41fdaf01bbe7fb061f01b770fb06acc40ba84506fb01ae206b801eb90bb8c1f81a250bb881ba80a9d43064d14ea58a810b7e018a2262068b028f3071f01ee4008241b01a054e9281bc1f4c12606a0676ba06ac42e7f06af81f1fe41bea0bb842ee006e982a73067a41ba70b695c981ae0c94321904032551410f76b3067942bfa06d802d395f1401a29071e4187a07b841ab20b6c82df1062a8e2e43c00819c2eb20020718001080037ef0027f4003f818034e0075066c82dad0bda02a2d0027d9f40092fc1974003ed60b6a83070e4201c6f72be6ae0e206ec000f95db75f5100609ceec2da8072a81b6809bc5d9ddc42eb306ef42eb47ec06bc819610ba981be1016681841bc3e1c6533c18263ba06de42d770b69df9dfb419bb0a994e182f6a06bc5ab1fac3ac1b340afb9a9c19b9071982e2106ac9be050648c2d2d5e51019fd071b4186e07ad41aa60e1c02de5061f83aea1e012b7feba6190400f50a98429b90bb8c1aac003d01add06ab8186e0badc2ee20b7942e7e067e41eb1071a40703cd706a389daec65a042a3f0a5e01ea13b30a6ec3061b02eb50bb814ea586810b9ec1aab07ab803964819c3c02eaa182a3d1dff8ec81b710b5bc2d7f063ec46a47e30e30af982eabf643209041bb30a8802e686727b30b5d41eac062a03867061d42ebdca9f64b0588c02cf4c1903b515847fd06bd02ea77fb3af0b5f0193267947e07aa819240b9dc3864079ac032ea0013af003ac93513d2b940620da872805fe0eb02d797b90659429fa653c41b042eb20e19818a7061f8296f0ba8dfe5ef01af006b899d42e7606ebcec0ec59c0186f0a6cc03f2a5410a6c57f41ea5edafc9b04186e0e0f818f201d205292a5106298186a76a0baa9c0baa419b3063e41a2866606bb81a3b067b01bed0a7d819a90bebc1bfb06cd58802eaf653c42b041c232720bac2e17b12c10bab82a6300306b9c0143882fef00606ee80182fc2dba0050bf0bdf401019ee00306ef400819af002ed1f46482f2f063802b2e0bde82eaa0bde1cfc29ea402eab067ec1976062fc1be206ed01b2a06afc2e2707ea01bfa0be903061ed8b110a8e99d17d7f18c8641011ec2e5047c0bcb42f780acb0e062f418be0a7a019f906f801b280b8942fa206fe0197406ec8196c0bdd81fbe0baed9c82feb3c2cf4069c400c2e0036a1c01011e0d0b62829e52c18ba101bf50818bb0bdd019f60b8881bbd06c9400b5477311e0306fcc90a7902064b42eff635065a4b6ac067c000b42c8061d02ea62818e8064ac19bf002c82cd1d8a00da974046102f700c2064a82e7b0b9d4197b011cc84740a7802efb6310659477a643a069a419700b6e801d1cc1bb0068dc2f21063902af70ba882a6207ec80471182bc31018ea0a6f82f23062d018fd08186f0ba845802ea40ba941ae5074d02ea8011c02b8547100da8740429bc0bc8418b2065a01ba60bda82f6c0818b1065801fb20babd0882fbf13e0b3a01a65011b91bc30ac0a6edcc0183d060e419ea065997e4187406ecc1ba5064901fb107fa36bb262810bbd59e59902f690bda81be85b00bdd000aa0a90625c1b3d 0x10031020e47c00d5241ad307d0032c2bdc0030b30a8cc00d207be001034828bb003442f81ef80033c29ec0040630c1ef50040a87bc00406aa0010a525429003341c290030a406d9c00c5302eec0031c186e00207b061ac00c4f01cc0102842ef50040b1782c0011f0e0b00157642faa0054fa065e8010197a003065f40081b2d001d565571334f6653d41f01dd20aa6e706af818261260a3a9b8819f4064a4c068a41a286b607e882a42eb70a99467a10b8f018720a6e51c0293073d07d8f6bf2d681d8ecb5a041ee00a7e94ea50681061feda9490405104f1441c1207412e07734295b881ab90608428e51c1a2307df42902eb20b0901a247f26b11216bd067bc1be406288286a06dc01b6a06fc8025904410bba02dfb0bb9c2f7006eb42829067c019ef0a9e81ebe068a85072d42d620b5842db36418b20a7fbf2a50641)))))

theorem ok : empty (outer blk 25 700 26 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_case1Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H1]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 25 700 26 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v19 : CC8.value h 19 = h 0 1 3 := CC8.value_turn h 0 1 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v837 : CC8.value h 837 = h 3 4 5 := CC8.value_turn h 3 4 5
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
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
        exists_eq_left, v19]
      cases h 0 1 3 <;> cases h 0 1 2 <;> decide
    · revert x10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18]
      cases h 0 1 3 <;> cases h 0 1 2 <;> decide
    · revert x11
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v837]
      cases h 3 4 5 <;> cases h 9 11 13 <;> decide
    · revert x11
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2493]
      cases h 3 4 5 <;> cases h 9 11 13 <;> decide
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,false)],[(3038,false)],[(19,true)],[(18,true)],[(837,false),(2493,false)],[(837,true)]]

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
  (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x126e2771ee23e27912e22023d22e2602701e91630ad07c16d07d07e2c1d0c07507600fda84041d81dc3f60ca013885d40630fea728043fa9d6011b772a961a0560fdc6480419571a40fdca78041ae9d718ec1008d49bc8b889421cc42010073211044b83ae1ca0107b00edb87044e363a5ce81009a03fc6fc8bc98c1f81944d01b44f81b803aa5c011802e1cd010fb8738042e0c4201b8fdc6a05f009883e48f48e46e48889907ac8a08ac8b07848a44b84e41e019802ea188100a8761043fc1944d819819c1cae32a5e810fdb85804c1a200c654506e17192c1b87c65b042150ca010085434054432761b04280dea75319042e9d0e01da7e64b043f69d601008cc8a87f88d43a87907cc8b07e86f07a84a510fda8580402a6148107653280449c19945560a964380616590e810e7edca96904214c42010ba9758043f72a201ec6531905d4e586c1a87c65b0421d4ca01008947f02f06f079489c7f83edb0ba873807b6a1da410fda8380402a60c81832961b043f6a060100a9812043d43f6ea2010fda98807b6a5da410fdcb8804020c85810098311060ea58681eda9319042bc2ea5ce010ba932807a5cc86410873208042e1cca01329610a07b6e1da41edc6109043f6e0a01b82c61b0401e20a21ed1eb1be1b41e413d1b51b21391ab16217e0f90a50a30fa0bf0e90ec0ed0fc0fe0ff1220670a83108042f0194190180036ea1410a20a8643807b6e1524107d442cc2e14ca01104b81d82c5d6a58e8100ba7540401e417a1a9480261ccc100873170401d0c441007431304025d0d010087414040261d1c1987e64b0610e586c1e643219042a10ca01006a86801b86b86846c05dc6e05f84b85b82a520ab0b50e506f0b90e8ba9c65b042a550e01edc9549043f72de0123a61cc641e987329042dcc4201073210806df254e81532961b04017f1751a317606313112516c1ae1a512312b07eedba869054ea18a810fda53805f0a8653804180187b6ea1241dbae98b042d01e82902a02dc2e82a150e010b407b06000a8732043ee9ce010fda738041a81b3b7215241101a019b994c86414769f996c1005fc4f84843d419ecf214a81e987219044edba52906eb6616810a03c016312e0fc130403c02e950e010ba53080552a58a81a5d984a054dc8428105421080610a586c10087530042e9d4e0175a842a042a614e01075210807a6148641005885ac00000fc112a13113412116b0fb0e50e90e116316c00ba98405bedba96905c0660690760770fdcb58043f72ce01edba72907b6e9ce41edba75907b6e9da410620a721080429cc4201065872961b061ce586c10650a6078254e9d8a81532761b043ee94e010b3210806ebf72281b3c872a07b721da41002b43b43f414c842010ba532805cca586c153a961a06d725ce810b531080401311260cd75e18c0fdba7804e004984afb7261a415cb004883a83ac4b403f72d01603fb69e010feda880403b6e94100dba7204036ea0810fdba58053103f72620100fdc9404d004843d03a83e81dc3ac1e04882c82e3b725da4100dc96505046e9f196c1ba5c62b0429d50e010a52108061d6592c10a8752806eb25d681752961b0400f80ed0790f20bf06c0ef0680f70770fd9858043f660e010fdcba8072ea1da413ee7f71a81edc654907b7188641edc631906ea3196c1987c65b0660f18ac1ba8c63b0661718ec10a85328042a1d4e010a83208054c9d82c1001fc1ec1e42a9b0e506d0750fb9738043ee5d201743961b042a1d0e01987c64b061d258ac1ec64319041d084201879643a07b19086410a8732805ce590a8100d064077edb621904006207e075edb65490400640b100986430400620b1009764304006207609631080400600ad009763304006000000bf042588420101d0a600986230406c298025d88c101b0a2009861304064288025d84c10190a000976030406c2801ffb661da4101e07a0098653040781d9adb9ed6b040701d18db9ec6b040681c96db9ea6b040601c0036e594101606e00db963040501b10edb9649040481a8eedb9639040401a0cedb962904038198aedb9619040301908edb9609040281986edb976904020400edb9504019e000009f07fb6e5a410086d7cb965490401c000033c100500000af04150c420100000037c1000002f041d950e010074803261841005480325d84100830032e594100628032e58c100438dcb98769040000008f045000005f07b72e5a410000001bc10c02e61841004140261d94100000007c1000000f040261d8c1 (cond (Nat.blt j 2) 0x185a964a0403b036432f37037f3b22703793bb3b933058d2eb2b01e02742721ad0ba984804b1ff2b62b92830ea27f0f10f80f0487a84fea9219043d078c3d4037d37626d36d3b616a16b0ce1e640a93faa5da411e100dd0ed8eb479ae1f29ac11751e7edca619065ca986c1b8c972a0403a633a3213603b03663753763a836f26600ca98204ab0beafdc6a04b8003fa99412a31b31fa2f226f28021d0c41fe64319047ec3f6e1e012f6e3992c1436faa6281202e10ca0117aa50ca4100dece98ddcbd8cecce4cb4becd908ecda8df4db8e94cd4dac9e89ec6ac7c82902d428428c29429829ca88a98add22ea2670f4b87c63b04b9c7d07947d4b288f05dc19adf2a5281ea9431906df250e81dc9e64b0479c3f059a1650ca812a51630b85208042e1d4a01527310a04032332f2f136137123137c33136032d37336437b32b07a2700ab07907b07c07d1e8208f46f07ac02dd0d01b7c984a046fc3a07a8af8af0a990ea586810fbb7ca43a0772b992c11bd0f21be27cba8c64b043b8037322a37537436636a33e33a36c33d3242f23282ea32a0a407226a070242e9d9601edca769041c499c1c81cc1d09bc9cc9c86fc8ac8b049530a96108042e868edcf186c1077242f1d6a59281186ac523353a962a048d07decf29ca811f90fb00cacdb4d988a88844b04ac00b11a723500dacca4a8c7e802a1d8c122700cf8ca4bf0da0be0bf8c9ccc4d80af82a594e0123d00fdba6041888800261d54187a965a041f89a8580aac7dc01d4c8010e9edba859048a614a586c106b1bc1e11e02271e400cd8cfcce07d8be8c98bfcd84bd8bc8bc0ca4ca0d81f235070781801841888f49808d9c1661f91fa1f8742ea61601682e5cca0116922db8c973a048b41d214e586c116d2c4f02e0c8201250875961b050260452327510a052327541a07aa5442417799504241874951b04c9d0428100acc1a0526e16d00cc4ca8aa08c87e2cf25ca81ea9721904406500b8754046ec2e14c20100b84afcbd8cb4c94a8cbd47cde00987530419a1d658ec1a97e65b0402a5d5411bc0075430053395874952b045cc9ad54c03272ec2fe2fc1bc2eb2bc2ac2ba3262b627c2ef2e52ee1fc5803f6e9011bd0ba98380403f729010f60b60fea988047dc03b7284100eca9707b261da411fc1251b9ea97319043cc2ea5d2010be23c644b002e1cc810b874380581e82630fdb738048f0794b1e023e399ed6421904e5d31ff1ac07fb7da95a076df996c1ea952190799508641b3c952a060e550a81c95d64b0402e72f01a72672b22a52b02f22e92661e61e70f70f50f61260f4064783b43b83bc3c110832108046da0e594a8183a962a0469838c3e5d4e58ac1182e1d4e010f87538043f120fdb838047eee0f18ac100af8ba09f09c08f8b806f43b868a1d658ac117aec65219042ac2fc2e1cc2010bb739210a042dfb6a48641b3ca92a0402e01772bb2e22b72aa23f2772a0271380150c8811b60f50e307f0a017e0e41b50e51a40a81700aa0c6b402a5cc810ea13d1770aa0b012600ad0a90afc9b89d0a98ad8a9c1c43903b43e1cca010a97328042e9cca0107c87fdc6a05ce59068173a961a042ac7a3b719064106707ca75c64b0421d50e01009d4ad09a08a88c03a46a61e594e81873962b04f123314ca186c11310ba8538076a3996c1008909989d09a09909ccab88f89dc38c68c5e571f3873960b045bc01cc40010ec0b9710804025d05010ee0f00ba84380460ba8758043f6a1e011adda8e64b041d50ca010ec00a8c4e87d48e89a48b09e88d898c9f09b49a8a908d02a87a479c598394021d0d01b87c64b0511b40f21770a6879543a07b6a552411760b50a30a50eda87c63b061ea58e81074136071073b7ca93a06df2a56810a60b7543805d64c42811a00b87508040 0x12444a73ae0b9123013f54b07ceeb2612813ae3ac014b94ed3ed4a94e42950ca01cb8e64b072eb992c11bc0dcba5804e9e96e61281014f94814a13bd49139d2f549d4893f94954fd4d53d41b04943f4cc12883f8ea83845d0e98c9c4983885f838c391d0dca878051f91fcaf4e8c1c019819d93b80dba32804d0e80dcba7805e372a7b943a0403b2e141ecb831904fe721f992c100b832204fe43721ce010c873280448373fa6281421e97f64b072fa5ce81013e52b53e94a54c539d3dd0ca186c10b32f34631bc3abbac973a06eb254e81bac943a04bc4fe8e806b803b2514136633b0dc985807b10c86411ef3ec0703ea75a843a06e9f10ec10dba7580404e55264b84ec4bc1330dba878049faa3254e811201fa3773f006a3f2012ed2852d53912cd3a52e5491399388bad00ba9608046e8a946fc4c8ad48a09acccfb2e1da410db8328043fb2ea010fecb58050b04dbfec9a076ebb26c12ff012f11e53e93912ad3cd2e92c53852b4bb0d881fae3250e8117b2661ac07c2e207f0b9365c95e64b0725f992c1b8c953a043725d6013691ac2f03b42ee0dba85804ba56013cd2912812e52d53ad1c92a92cd2dd2c12e90fd2f52b13a82c82e81c82cccfc1d01d7b6e552411a344b901d44a02d02d4372e1e0100cb987042d002e614010fec98804c0690683362b7072ecb3219041c81cc1d0032e8dc10740770780793234271ea1ed96c1a8dcb7a048dd507c83b741a041ddd06582c10f1325410a041dd08004bd42e427732b61b0402e1d0c107d3c04704ad47e4aa4e44764a34a747a4744ba4a9174edb610904372e1201843b61b0428caa216a58e81853b61b0616e5d28100ba8520402ea1401075310804294c42013f9badcb8a046be96dd0e8125ccb7e64b0696e50e810dcb7580582fd2439436a1d6013bba8dcb4a05d6d0ca81ecb43190404734ab4a247546000a964404a80bd84942a50ca012f60874328076e7f9ac1dc9fe6b07b250c6410ba1a6a8dc94a0488c043846d43e4694714700672f320927908bbc40e7011c10dc0150c80126c3be0ec012910d51a91991b908d0ed1911a11851ad1ec1ac9e4dcc0294c9810dca3280403294d010612ed00432110550a586c127100a976504b9899d0ca586c1db9e64b042a5d0e0187b943a0765f992c15036e94a01cbae65b04372ea20136a2e50e810da832804aac683b541a041f0372d4a01a8dcb5a0402d4c8413a90109a152586c1754961b042a150a01a8d975a04043442c4611b71f1128cb7e65b04ec4372dce0100b732304042643000dcba00418803b2e9412edca5e64b0404353f342442842b42242c3f73b94293f94393fb00a965404ab48cc3adc681dd975b0b80a10637819002e90d012e92eb2ee78f0dcb83804372e16010fecb88060ee90a8185ba43a045b48c0caa58681f64321904ca002e8c8810ba320807a57d92c13230dcb328054ca582c1cbe953a04043443342b3eb4253f83fb4293f23fc3e73f93e93e33a9288901a0d382a41c8f2bb2bd2e04152a5868154a960a049281bf72ba62c12aa0bb0b9070387b0f23941d181886841d82e150201328541a072e3996c12f352cf2a0a8101094fccefcff4fc108cfc4f84f8d0b10acfa8fd0eece850840372e9817c32a58201dcafe9b04198a887e4032a5801dcafe6b041f02c42bc1987888bd3065dbae65b04ab4abcac90aa58681b8ca42a042e08420182a961a047807842c0aff6eb992c10ba4328042ec18c5e036d50e013802a1c9c118ba0b8d4ee9ca810b00dcb538043fb2ce01cb5e64b0403763ae1e0328741a04785d2a5868100ef4eecfd8eacef8fd4ed0e94dacdcc6c47f82ea0ca014c3f6d0e0112adbe984a0488c1a952a05d8163102b9616b521ea5928153b842a043d8aec6e003a33653a5853962b0402614d412b81ed00f88dd8e90ec4fb0fb4ed0f90ec8eace88ed4df0a947c803f72c812e100fecb60419803fae98100feca605c00fdba20403f72881343aa5820106e1b600fea9505afe98769040399514106d23cb8ca43a06d7290e810f70fdb53804abf6e3996c1dbe985a042882e150e0112d)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x58fd8a19a99a58c8036a61010fe00a9866041c839fb2ea5a41ecba869048854f8ed9ca8dc95a0518103e40ba952804f9005ad6625f65b86381802e8c8c11eb1765a15a35a510dc802a0c881173a8dcb3a04063f5f25ee63e6276345f45b45a7635626ecba3290448958d584ddd3c03cccfc37260e0143c4ada73b62b052e481c5ecb9549072e7996c1367365018dd7e57dd7f98b97c98bd8e57ed8cd8a97b18e17a16b98849b46e87dd28c5987d82e948d2a4da42a0bac29cdac5fc1b818c7887cc4ea8ee54a81a3b972a043b0ce091ab1ac33212c4b443426810637053c4e953aec95219069f725681017a57b56a50ad813e0a85308042a92f805fa37d315abb25d5241a8dc97a04062d5f15ed5f45f35ef5f762f5be5e25a45e46266240641301b80ee647b02c0cfcd841ed3e4b845d41f802a589010a9210807b6e486413fc1ad2a15522e8eca87690402ea1cc13750feca38044a0ae87a8b0075437042a5d4e010da7538046a9d5258ac14b10aa468f1d0a8116ddc7e64b044e0371d4e013ffc75e64b076bfb1e81017d179d6e159d6d15d1d4ee4ac13f5169a8b975a045991dc913f854b62b042852a005bf5e35705b45fa5b05f05fb53a2f35399875319042c802a1d50106d47306e13b4b91ba0790f8016f16f56e16ad5b56b55817dd69d7817b4ac41e5388aa84f8188fa09b4d0f90dcba380519c194d941986d51840261d141537225539a3b742a0436a1ce011744a113da3b542a068ee10a8113d1f90af753b62b040372e1015280ba4f5c87e65b053cb6bfb2281a7dcb5a051a805735b35b157f5b457b5615eb5a15ae5e65b01a906d2fc2fe612d89f84c90f1a33a6cef14b8eb88819180261d0c152b52c3691fa0fc3e64fd4653ae11c753b2e9f192c14ed00a7424053b929cbf52a4f8019d3c04f43c48f8056f5a65e75b95ac52a528461390b04f48f4057e5a757c5ac53c57a5e65e75a55ab5af5765b81a40684b12793c4b4bdcbe50dd558edc9bca803947ed20ebedba32904b9c02ea0c0100ba73004b2fa2ea3f400edb7504ba3b5d0c641007543206dd75d2c100b87560488c8902134142d0cbc7c005be5bd5735a257c5a65335b55bc4fc2bf233206f86e42e90c2014644a9725d2814bb4eeb7262810b050cac057a56957f52f56d57c5b457e5785a21776d2909b037294e010ff3a927212ddbfecaa048b7f994c6411731b243e015954f55f55a56b55f94ad5ad5e16c16d56d95e85cd72e62e80dca83804032ea1c142473a962a051f499428c842013a24f437423a0dba4380580dba7380436e94e01bac874a052ed3801912b11d93b50a02950c2014eb370437210a043725d20146b242b83fcab3b25c86411ffbac985a0614e5cac10dc85380436e14e01c85e64b076ffb22810158568c3f6e8e01363a3b872a04ec4057e52f52b56457f5754fd5355a053e22f0bd3701210ff1654802a0c8c1832b61b04df44f8700b8730044d0d3e3364121742961b04707d102a1d0a011a32324a84380dba83804053d520528578537009873504da12e92e069cef2eb260e8137268fc0057652b57556b0750bf0b87428061d2586c13b832b741a072fa60e8113c014d54994814e55c15c55915983887e4d0e31721402610dc127140a3c05245374fe52d5335600e033f1f71a340cd0b0e11701b40c394607a16fbadc94a0478c38c05244fc5314f456352f52b33d4af06b00ecb95041bc1c01b519ee97192c1013e53c54c95a55a94fd48d4f53fd4b87c8b16b181d849cce92b05f89ac3241ae96e5d281 0x6a5f196c12ed63a12d3ee3a23f5fe652190654e986c1db9e65b0772b996c147a0b95328041b0fed4ca986c1954a61b04a851a6e3294e814622ae973a61b061ee54e8153001d91bc9d85db1be9cd9c99d95ced8c9dc92b4bf02e4285b0730ca6538053098fdb5fb1267034724e73f407827c2aa06101cc1da9cfdde9ca9dc1d8dbe1d81bc1cd18c1c91dc8be82dd80713e26285e007343c07f59a825d6992c10b9752804d33a85ba64a054f54f8021509815bd53e33d56a085320804214842010ac53e432610b04a472ea7f64b07fa98424153ca61a05d4a986c10dc53280773a9d68101db5cad889ba9c98a3b96036e1d6013e53e45b2533a97e64b0428806bf6f35ff73972e6f972f73f7696ff76a06042b47a2e90a606e53e46d5746a863618566f75ba64a05588ad1582df29928153b3ee85b743a056d8ca18a0ecd5d4073572e72b73b6fb712c41d8188aac9d10a9f57f01cb1cd1cedae9ca5be9bb97e9c8dce9cb51d4b911a07a81a4d3828432990e0168019509c14a30065321056d16a3a98c864100b9532042c4d94db5ca64a04edf6faa5e8123e0db742806e3298e8100b7541049a5299701cd1cc1bb5b8d7bdce9c95cc5cbdc89ce1abdce5ba5bbc18d4b113a05f03fb3a143606253936b3d6a92a9eb9ca65a042e550e01301c81c57906c97941d05a773aa62815ff0abb8ca64a05436673b842a06a57992c1a85e64b07723992c13372e94b6dcfea8a06d7210a814b537a0b52108058d148d8dc321d4a0101c9dcadc91bf1b89a89b81cb1af1c89a85ad9bd5789b990a55454b15f51ecfb8cf80214c88100cba6105454ee436ea620137000ba97604db6e32996812e883ba62a048d7fa98864187ba65a051c024230af4f94806b76796ad4375b3144816c3f99086417e9d7992c11773fa9e8112001bb5badba1acd9d5aa44dc7fe6b041cc3f87a42891a83edd72992815aa6806e46726a6ea6542904029951415a75c06eb6f46f86f16ba6ad6e56a95af6b366f6a33bb36d3752f43f642a839642a041b578ccac5cd242a00ba9620402a5d8413a526c3f55210a710287aa5d4a4197ca65a0569d501af1ba59a5ab403aa5d41085430804cd801d50d01ea7532904021d5041b8ca75a04aba0ee5ca813bd087210804584021d09010b9743807aa5d0a41019ed8f59c615258ac185ca64a055cba990864101ae9af9a99ad5abd9dd9cdb8dab19e5a919b55e5aad8e57a41d50c2013fc5752f75c6b48e08dc2ac1f4efc9f85e16bdce594a813f2ea6521904190aec19b2a7f9ac12a1ff29681eca52190462c02a54981439210a0583cfa7b2a50a413e609421080406af56e66a6686a16ae6b96b866c62e6a05be43e3ae3b13f256b3b516e1e0eea4a813be2781c6dc28cef41d57e545fb3e53e3015b19a19999fd9b1ad99a98b19f968cf9d6f10f0eb0ebcecc3e1cc2010f8743804fc57dbb2a486415f773ba92a04ef8ee4f82df7256813bb254c6410ba95380406a056467a6746646ae67766863e6766385b442a2310ba943805181187723f9ac11773203ab2224bb36f0d8732804fbe1eea56813ad3f287dc95a061ff996810ba972804b993b88729541a041d504201eca954907a99042410dca978065729928127c018a98a19a19e14dba9950641ec6541904da61f29968187dc65a049dcf98372a6201a9c643a07b2a506414a5329410a04052d67263a63163d66e67862b6276605ed6365e267762d63f57d3f33b152a12d379706f42e5d4e01009875704ce8db87a8f00dca80076a3f9ac12d200a4323043888c91c864e71a75645b2120156e402a1cd0153e33a5ab0dc973804cf725f996c133a017f99b98918d18b58c47c56cd4c12d54b87c84d0066e66d5fd00cba8004032ea08100ba836045a84a50912c56bc06604ff) (cond (Nat.blt j 6) 0x11e3ea7431905fa46f46f800618c186d7fe7fa062901834061a8183e7f3060b8186c73a44a66a0ec17c5cb5a10076420046b21e590a810ac0ba6428042e5d0a015b10db872805f918c845620aa1c91fd22157e17c28021d51810874108040060b018267325e457f195ec0060e8182f060c5fc41860061ec1861060d4182b06095cc438c5cceedba619054f06d50b1c9cef449031b77bf62d094f57895f4457900183e060a5fbc182372f060cdfa03855d86896a94efa990c64166a0a3561fea6419047d55dbaa5d06410a7563221122537642a040060b9ca81824060a9ff070bc53616c2f00db85280436e142016344a40bc859610a043dbb298424100ca61304ae4e001824724060b418280619018377ec061b4182c7f6060cc2d8599d9d9cd2d9ad01881b02e5d06011a53c02e5d1016ac00ba746043b94b8c0be63342d4b00543208041fd1b13903610ca01327610a041f2e32a5281b8da94a06176a52812989c3fb616012aed8eca4a07fb184241a43c61b0407ff7b306095fd1bd818297b67fa7fe7b57e8060fde1782a100b97420402dd514100b97560449d57a00a51357366624ff4524dca15b91c16b901e3eca976906a57192c100ca973046b092b637d0d85438045a4abd2a05b8036e0c8156f0fed83804a87fb188641fec97690654f18ac1d8ec95a0407f17fbb8da95a076fb2a281475a85c64b0407f77a17a47e27e806099fcdfb5b90182d00ba9710402a61d8100ba875041cd3b5bd90f95f010c84201494ec81621401d90c015221213ab211c12e10911fc34a24741370f885ca74a043e4a8c07bd7ec7bb6bd7fd7f07e177d06f4e96f243a538144fdd0e986c146e66c0db843804a86e329d2813673e513413927a4730018227787790608deddecdeadeb5fadfedf99f89ae5fe5fb1ef5006b4e55200fb3a500a9763041dd0766942a61b04d56243424567253257012a76713e5e40631a74684b03fc1203a50b883b942a051e4f849f036e1ce011335e4753a62b055a86a429807fc77b7b37b77a57e66b37bc7e07e553e141953e83d4dfd7f5b859c06a05bc33c2941d470684e04e61a007e0770e71a307a4643f8fe654190407e076a7fb7ab7b57e1006431504573f4bd5ad07d01ef1fd1dbdfe5ea5da1efdecc186e7729a810e007d529200190c94125cf0c9d906815a94b907901aadd99da9efdeade95dadebdd9002988541974a62b05cdc1a506d2d53c178daf802994d415f21500770ae0ca642805bea97549040299054107c0786c07647a47a87787b477e7767b37ad7b16a47e67e4593adae57b818e50e986c14af4ec4664612ee157856fdcc118cf3711730b943280616e50e81476432a61b04eb10a8067f77377f7387a37a87ac4e843d1402e5d5010671737904aa0e04ad5c190d07406b612ad94b553ba61a054edba60904da9401cd9ebdeade91ea16d40298c5410d2f0ca81808bc18c18407ad7e27a976b6795b342e43f0e5d698ec14b932822d5b93bd705a007e06777a67717a773077b76942c43da97ec4b041dc84a206916b1c59aa5f192c17220764328056c0ad56c81aaa5f10ec1537641a051ffb19042414a8019c1ec9dfdda9cc1dd1ca402ea5cc147b3b4edca649042dd0ba16590a815a997a643a0418c1891e549d906814a2fe6410904076977276d478007531305e395dbea95a051d036d4ca01114ee5068101da1cb1ddc398bc55d95d0000a9745065d2986c1941a60b051dc076e7317717a47a973d6ff76c7a177276863f76377f76f382cc2852e8ca5bbd5b01a13d425d50e010b94e24a0 0x477a61402ea48c100ba93304182c4fc46e06e75a932a041bc1fc0064881972064ec18fc063e819680ae064c41935064a01937060a018b56f17780fb2dacc1d92807c5bb81878767070061ec69c1f93d81b97a0cc15b6a5718ec12f70018fa0659818f8063f01968064bc1933064d42b018b30656ef7760f9252b9e881b44060a01b86940250c8814f377b5e5a93c61b055a4bb40510c690ad86c100a4320040064cc192f06480196212107518b77a77c0018f3064c818f9063c41921065a4192f064b018ff064a018f5064b8193f062b1b94186f1ff6e852b0f287ba64a05aa5d89eb1eb9ec10943fdaf0182a6bd060a0029d4c410675bd4eb4ed5bb6e4c6410642c1c616e4ca817754a310cb94a12d4c801b92cd3bc361c42014b1a87b61b040064e4193d063a81927064e01920fecb96904482d0f186c175dcb4a075fb2d2810fed758040064b0193c063ec18ad063901932064d01921063c8b7fe061fc187d061291b9187fb18c6411c19cf06188e421f6e9281067943c61b0538ddacfc32e90c641439610a052fd4a90c2810018ab063ec18eb071063bc192b1e27f55ba060f81a8633a42f4bfba7c63b040064cc18a9063e018f9063a41bc18ed06394192b064a418f21e0009431305fd1fc8021d4d8143a4a8116d8183a06600a9752050eccd51c464ba7e8ba7c93b050a40063f818f3062d818e00628c1924063b418f4063901926061c5368361d4a01060d21f71928159abd9060f7b724c6414b5ba5c93b05f8aea718ac187dba3a052c002a5480152a310a054a584281ba3c61b05cd807b90638818e81fb87ba94a042a44d80063c418ab063a818b1062dc1921062a418e4063f018f37b70639818f70639df8c186467d0609c6dda81c9d38c2a80372e1810dc8758061f299281060fc2550ca01cb643190403fb19414704f64712e44be42d00fdb8404a803f61d6010bf87dcb4a061f72528146746e85b432a049087520805ff2a1ed92c1a87c64b051f43fb2a2012ad87ba93a04abfb2a4c641529310a040062d0a062a018e4461573759432a042a1482016e12f1ecba949051d40062cc187a063ac18a9063a818a0062c01874062b418e5062f018af6667f06b06fb723562dbec98a05be15b402e1d48153e7aa56d53c43d56b5640fdb758050f6df7252813bc43d56800187f0629018e6060ec187b061d4186f061b418aa06395dec18bd12d1bd5e252d72b07806c3dbd827366f46e5060a9006e060a0bf019449c5a89ad4cc0061f8187a06394186c0639018a906188183a061e018a30638dde8839bd41dc4b14b1ca96982e02e42e870609c598743190402e1d10153c0b8430805aa587ac5f24f46320b30b20a60722671a901dd8187f061e83294e451f8007432205800187d061d01872774060d01831061e018681265a0087e5dad1c06d81c41942d941f61fb0660018bc773062f8187c061bc18a6061dc1833062f418710628c186d0619c18a51dbb94d84946d41c0191ed9b89b856e9489a8d4816bd3f16cd6d87d47d81821198b3aa5cca41676559e12839641a047e3f6990641062b8da65a048ec0060b818b8061a1ca5b9dbfdff40061c5db4187c062dc186b060b4186d0ff4ff6fd5b40647540d898021d0d817271e96b612e00187e76b060a8183f061bc1833061d121ba006421704185a67b67a1e40fc1ac0676c2a02d86c58817256cc6c1e164282e99020113b006410104916023d599f04f94dd84281fea7419042cd4ee98a810db5308076fa9d681001872762061ac1875060a8182206198187a060d091b10f41a47d30ae1a95f863f6526721bc5af0bd237182e990e011078c3f90dd842813207755bb57b1b81bf00ca76705781a6cbcc1a00061881830061b5cf9fac3c04fc3a9bbd3f88b86c007f6060c4186c7fd061846d8029d9001))) (cond (Nat.blt j 11) (cond (Nat.blt j 9) (cond (Nat.blt j 8) 0x10019f70689c19f05bd0619d59d5a2dd7192c10a40db7538040067dc19ed066f9de818e66e56e0013c52802b53900067c819e60688819e20689019eb3a00ca943805ffc18250658c182375a943a050bf6fa5d6815b327a4fd064c402e94c81063d9fec18e00dca758053ae9f250e8100a7322040067b019e7067a41a250678c197a066e819be0689019ed067f019ea067e9dc1b9c19018750609018355255a46632a12ee5a55a83ed21a954ad79979d4d48e9fe033783bf5ae5af5b0060e94e96d56c5a918b002dcc8815b15b25b3064ec0065e019bc0688819ea0679419e1067ac19fa066e04f9db99849fcbb1699b941881873060881ac032a50c17f62a63a05b47f9edca60905fe818735393722772ee077cbea97a0432dcca01001973066dc19fd0678019fe066f019b30678c19f3139062ccf98182e5a16e074186e7fd5283ef0dc9538056a0186f5a77f67f47f02325be7be7bd0819572f44660019ba36f85a943a0418b25260019a1066cc19be065bc19bc067e419af066fc19b8067bc19f1061a81f0186057d5e057c331060f4183f064f0193a06736f062ed5fc18696a006d0cabc4c84c55944cedf210e816782e8483e91d93840066c419bf0678019b3065b419ba066d819a9067dc19ad061a01e8183e57b57a06536d57d6362742e1d95e64b05ae567f66ec1a1e5842812a30db8708041d4c82016b9b8d953a0418650019ab066e419b6066d019e7066c019af0668419a50659c19a3066dc19a7067c419ba065e419e912d6ad6e75376b672b06291ac418f707406189f3673a4060e018b3061859e0194036e9c010639d5d15cd5d93fd2d43fb61e01060d01932064c18b89b0ae40190c8c1ec63219056d07dcc941831060cdac0d7ed48da49589c834ee17b11ec53fc6d46b06ec5fe54f186c122333e62c1b267736b0019b3066b819b40628419aa066858a89a0ad59918b8ae4182533d060f8006780197c066c019a0067a818a0066c819ad066cc19a96292672b44f256e4cb89a99b814c1abd3e402e10d014f000b8534053c9983b27d92c163e431ca9e64b045dd126200197f0679419ad066b8193b066a019bb0669019ab065ed5a4183656856b4f43784aa6242622af6a815f94ce4c18caa5068153a941a042060f4187b5bf4e85f07ec062bd3addfc18364ed001938065e0197c0678819aa0669419a1066ac19b84f162123f2ac6a500987370418327e14bd4a5063dd5b434ea4e94b10034bc063d95b0e876bb262814a30d2cc0065f41974066901838061d938d7adf9fb25042417794e400196606684196406690197f066c8197b065c819a55624eb2392a6063fddfc594b8d5b8025504c1060d988018ee5fe2b563214332f87a943a052d818725b65a9061880061bc02ea50c110ac000f3066bccdae32a568162423700193d33da94c61b04ff85cc0064f419a3064ec196d065e01929065ec1976065f01969065c41979064fc19ab066a41972066cc19634610609167fa5f223027d5375362eb7f77f9063d82e04f02a361f992c116f00edb8504036e14811ac00db8720479402e1d0410675347a2db7e64b05d8018f47bb0db7328056f02e402a1d0c123973b941a054d13a1ef32e9842413e163a6ef4f551d4ed86c10a51018601e30a71ff0818ae2ff3242290019706f37a10075413052fc0064f41b11a6e93186c132a410a05506582c132a541a050e21f6e96813f377a532a41b040064a0196e0649819380658c1967065f81964064b81974065d818ef0658418f4064f419342b67e27e40638428c49dfbd3f99844d5be90ec2dd0ca010a74328053c035d0ca015f50628418bc0b207c23107d6fa07e53d4dcb818e22f1007321604025cc4c10097315056a02942841b4025c84414948418a936d42e3af6bd00a731304d223 0x41a3b0076320040068d41a7106afc1aa5065d41a79069bc1a67069a41a7506a881a7e1fb7a2064c01b41c16068901872063b418271d53b73b8062d10cc1ac196f0608840c1b0c950f48d4df4be8cd82062e419324312a543e6ba32c6633ad1363a3134001a6606a901a78069a01974069c01a6e06af87e81aa606a841a7d06c06f0688c18ec194062cc1a8306b550c8ed9e841871060990f08d0be4cd4df0c91ce5506813b6065b41820063b01bd0d0a8d0f1ae0ca9bf1985f9c4d04c80068c81aa2065c81a6c06af01a761f8069981a7206ad01aa5069ec1a7f06a901a641123b506a06d0688418b1068065b1ffc18223b477f061bc1824063a90c818eb064b50f90fd9bc18283b946143326306098cf69f190e813a53382e01e142e0feca78040069f81a75069fc1a65069a41a2f069bc1a7306ae41a2406a881a3706ae81a78069f01ab106abddf03e4192a062e419c1a819fe063a018ea5ba061b018214bb65cc6410639819ff3f06385eda8b643a041823663542761b04025d50411d78dffee3190e816765e585b643a0599040854108057aea16d92c1067a4006ac41a7606aa01a26069981a6a069801ab006a981a68069bde061067d419f77730f00648418b063c5e60618dfe2a1f71ac17f9b7c643a0448c3ea0ca01a87fe6b0418e2062ec18bd5ad3e45e42f95e3120001a2106ab01a3906a981a37068ec1aab069c41a65069b81a6a068f41aa1069a41a73069841aa3069d197002590c0176d067bc183d13216513700a943004187a065853e9fc7b6d9064100ba9670402e990c100dba9104036a59c1062cc18b5062c8fe818f562e00dba800418a6065ecc0619aeb190e8100c64340437190e01063a959018eb07c00a9322072e9cc641062b8036e9d01577eda61090418ae0f175a643a0520f800b753405f9818740f8b75410904be41b40069e01a3e068c81a70069a81a3b068a01a20069801a2e06985cec62419bd060adf8018a63ee7e2fec641904af4197857bec9731905685d6590e8108fe18a0fe9f840069d01a243f05ad065e8186e001a38069cc1a3c1af068b41a69069d01a32068a418b4066c801d0c8c1064d1dd8183852f066e616a5d28152a729531065fd5f41929064bdee9edc00679819fa068a81a350689819f8068e01a33068e41a2c068d819fc069c01a20068c41a66068b81a68068bc19b3060cc7e4ddc18e13a8062d018b60f35f30a3062dc291abd7d0bb4ce81ec1e06ec19b0776381823061f8bf96b89065d802e1d4c136ca87b95b06a1f656c172a00a875304fc5dd802e984c15f50658c18ec061f4380a8910e20f61680819232a63bf3e22e22ec3e7001a224bb0eb52e0e7ba5c63b0439dd0e80019be068b81a22069a01a2d067f81a31068fc19f0068ac1a691a40689c3ace8018ac062b81c06cc18762f67fb76e066a018b962f062bd7ac9c819ab7b4413f8422756c0fec978055a65d7192c1065d0183b061a55ac0067bc1a280699819f1068b81a65066ec19ff068a819ed068841a23068ec1a2b067ec1a24066a0df43a09bc18b65e8062b18b01b419a576b062a418ab1b07f8061ccbccd00edc9105ec168818750d874380579c7b1c9828c1863973c61b0763b25e81a8ec97a076fb25e810ec9758050c07ec3aa0ca010b25f0064d42b97a02d1bbb6bb25e812725e65a80da732804182f0b42f47a40e6060d42cc4e0aed5d0f063cc9d9d6ea52812b10019f50688419fc068e819af067cc1a390688819e1068bc19ff067bc1a31067e05d5e95bf01e418aa060e4186a53a6782b63235e05bd562561587e01cc03fb254153ffe97319057e49b4182b142817060b0af0ed83b2a5e015e9060b9700feca504182fea9f64b055b4be0aac2a42ac0066a41a33067f019f6067c81a25066c419ed067a419eb068a56dd4e97d49a5dfdbd81cc18a4060cc93a700ca967047907063d8ac8ef57955ad5a85096f56f14986) (cond (Nat.blt j 10) 0x17e453b841a04fc0006d981af406cc81b7406cf01b6706dd81b7f068d01b3d06df5ef5f85f8c19af062cc1a69062bd7b818b2357fd6a4036e8c81634bac875a041aa40feda380436950e010698c2068b17d41f57dcac97e0d98006de41b3c06bb81b2106de9ead7c8187b67d364fec87690614f18ac1daec85a04006bac1b7506cb42942992ac1a34292b29ee10a815a0842960b04006dcc1b310b106da01b7206ca0036ea1010668aa2e1ce8100a87300578559d8bd78969d4ea1ca8153a742a041a2e007421304006ccc1b2306da81b6b06d941aff06db01b3006ba41afb06c841ae106d841b2a06cd1ea81a640688d9c04f9db1d9f6ebfa6c17f353341a960a04cd5e9ddac19e3064a018e2064a61ea58a81778065941a2647e063d9cae906811419787aa00b872604186c7ab76506a94192e7ac766068c418770da8538054eea0a8177676a7a821d9c006ca01af906ae41af706ca41b3906cb01afb7ec765073760201a2e061d14ee90a81061da0ee9ca81767068c5c8ae325d68100db854056edd894e1d0681b5c974a059d4007a07e06ae81af206cc81b22062941a29765068818f41a28060801a2a6fe064c04001b2307906cec1b2006cd41b3c06be81ab106ae41b2106bc4f77a06106b1019f366012e73c7377e452473806291cf402e90c81123768778769066d019a0063e5d985c818fa6fe7b2067e0186b063f019fe85ba73a041a25064b41a27001ae006b901b2106ad81b3906ab81aec06a841afe06bdc1b2e301a018a40a306767637e34193b060d08065a418fa061bd9a470688c186976b660ed50a81064ac1935db5e64b05de022701af127069bd9b0007306bd01ae906bb41aef06bfbb6dcc6411a800b75300450619d9ad4e19d819ae001ae807406bb01aea06be01af1067fd9b4e950060e59a819681a6669001c01afa06bdc1ae506cc41aa706bc01aaf06b9c1a2d5b1064d0ccc1836061981823529286841838776219e0697617992c15be069c8197553b741a054f1dc55fddcc19f37f40d8532804006adc1ab506bc01b2806bfc1aec06cb81b01af306cb41ae306b9c1aa34c2a4dcc010c40013797a02326a17a84f56a2067936a7f9ac1064b96ac1a27201862064f01860523119c83081a6c62163d4f07f04f9064ad3d95ec006bcc1b2a06b801aa806a801a6a1968179c19eb063c96ad5e8006806bbc19bf069fc1abf06ca41af2a5b873a059bc2a60ca01060e1fb5fd5fb17f41a6898c643a0696e1d281065b1788006bb41aff06b9c1aae06bd818c1ae306c941a7a06606ae81abe06a89de1e819e99e41870062f81935063998d44060d419f1a8b973a0616e5ce814b36ae0bd192b41a3a06798006aa41aab06bcc1a6a06aec1ae706ba81b2277577d677227a83b62b05cc90d418fe063d04065ec3ea14e01985c64b041cd8c01a374ec001ae606adc18695265224ef0b8001ae206ad81ab2063c13ac5521063d0006a8c1ae406ad48dc1ab106aadd06abc1aba06bf01aa506af81af66819b1069c4186728d84b3f4063c019262419e80698c19e6060b0182f0d8753804182f0c875380419a908753080419290618c032a1dc108fd9dad9b1dcc182e3f56f246147d2bd391a49001af106aec1ab0069f81af723206ab01aaa066b01ab506ae41a6c06bb9806bb01ab47b80648419e306785ca4192757233c3ef063ac182a0669818613ee067bfb69d52417f9068d018bf00a7541041825009754304ff4019040c1004210204010840016742d1894e4842812018e200dca76053b93bc543d4386a62b7060942fcae038363b29e81dbfec7a07fb2a5a41001a72438a92c61b047e0aa00069f8a068f81a7c06aac8901abe06a9d9b018bd063cc19b5066cdff1fe5fb15b919c2cc4ccec09e5aa4ba60edd0a812e713b0ae0b9001a7c201a3c22206af81abc063c419b37f700a954704aad19018a63ad0e66a6942a60b04b940081aa9061d80101a7606b881831003 0x1070e41c38071c06c81c33071aceb01be6070bc1c2a141b761a077e4ed06aec18af065f0193b4bd879542a05ce550a81064ddf8d6901a796be5e9edba959058e1bb40070d41c2b070bc1c26066e0277a4a517a001bf306fdc1be9070a81c2e06ed0e9c1c3406f841c25070f41c610718c1c6c070a45ec19b71b617a7a94b11e413f7ef1310bb5210ac06cd8197c6bb0626760dcba4805ca9fd18d59e4d2ff16b009421304025085c107d009410304706a07506b720a8b974a041b01d59ac3b402a109810a306b802a0842016bb1287a706d941826069d9d901a78daecb5a068f6e0a810e8001bed070901c2a06ea81c27070801bf7070ddc8694ed8ac17a7066b1c969d6d92c17e366aa3b942a05fa1df1b919acac9240adc1a367aa00cb7450427a773f001c2106fc81c33070dc1be417b070c81bfa06ec8e6e206decbf0fee50b186c100c9745047f7fb244241b42c61b04566606de019b77fadaecb8a0614ed0ac10bc13b1c1ae2b72c91b04006df41baa070d41bf2a87b62b04d815a54e1d0a81b72c61b043b68f6dca81068b42d8006fe01c25065ec021d4c8106d9c8803a87fdd90006fd81be706f841c2306fac1c24070a00372dd81065e18d58c4196062862c1fe62d1fd76206c901a2adaecb7a058b4bac006fcc1ba806dcc1c2506ed81be906fbc1be006ef81bf006e801bb206fa01ac193b06bd41e93804c03f83c03804e5da069078002e988c1139065d45d11bcb06da1abc96b17356c193c83a742a0614e98ac16be5e263f067ed9e86adc85d4e986c112d12f1f853a210a047d83fb2de01d8ecb7a04f88fb6e8b186c17c007088032ea14106cb8197f06d80006df41bfa06eac1bbe06fd41bb733b06dd41be506fa01bb506ef41bff070801be206dd01ba706066f064c01aea06f3203211250f30e50b512e73d1791b512f065ac5a91944c02a5d020128025d514100742010401d04041221ca582c1cba72090402a5c9815ed0c1998842ad9981a7373f66b066f1abd9d01fc18bd0a067107e063e81f1bf2e8f18ac13e2001bf733206ec01b6c06efc1bee06ed002a5d0810dba748042a5d060100742110418aa06c83b2e9da416796fd0dba848060e950a8183a972a045fa10a986c16a6009721704ed11dc036e95010dba51804025c40c14767ec00a52110466f30acedc91090763b2d681ba2c91b04ebe0f6e8a81001ba606dafb25c4241972c61b05b94e80006da01bbb06db01b7f06dd84881b7806f84bf100e60b40a60760ef6fe13a17642606ab48632097e076a45946f806bb90cdbb18f09001b6b06df81b6712106e941b7506e901b7706cf41bb506de41aac3d1d42cd0944e19fdda696e5ce81725101afd6f6081afe06bdd79c193d06a89e801af60bd001ba606dcc3fc1b7506cec1b7706aa82ec19292ea0a07e70e26be1ad753960b041aa05e106bd0006dd41b3906e913cd9d019a3678001b3006e8c1b7006ed41b6606de43f01b7406ce01bbb06de0bd81ba006dc81b7d06d883802b82801c03a5be04d05c1cca986c162b06a98946f06494ffc3a57c5aac5d15901a7d438181ae706ad1b941ab185a973a0419ac067c90adbc1b854e9d06816bb0da532804dd76bb256811ea003cc1b7a06cc81b7d06db81b6a06de41b720ca8758056f158c02a1d181620068b419e8064c58e41af2638065e99bc19fa66b067e031442c006c9c1b3906de41bb206de81b770f006ec43cc1ba706dbc1b6706dd81b7006cbc1b6b0b70a50770677f00e03f70e10678818290617f4065ac18818e65a97f6065b418d88dd069c94069f81a75067ad067100dba52057a03fb696010d9cda8480098545042c419f42e6060a1adc19764e6001bad06d94caa1c68132a741a061c6582c1007410304006cf83a839c1ba006e9c1ba806dac1b3006ea41a3e06db81a75bac873a059e41aa767d062a5aacd990983c61b04a8c280368c4201832c61b076bb20e81003841b6806ce01ba206ce81b6107707b6e900a53220418666650785ad0679a106582c1)) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x17ee001da05ac001db7066880071d81abd001db5065dc0075e002e5cc81013e036a5ce01013d81be5013d41afb00bdc59002f65b900bd5f9002f406ec402f376400bc81c2f00bc499000769c19b7001d6a73b00bb83e002ed070f400748001d94c01001d656e300ba4021d0dc1001cfb5a0001d70066a80075bc8b40075b81c2d001d6d00a5430040075ad9b00075a81bec001d69568001d680679000759c1bf9001d660e7001d65072800075901ae7001d63069cc0073885c404b40a97428040074982a590a01001cee4f2001d3b073efb1950a41001d307ad00ac801d4c881001d2d4f5001d30074b3b6e50641001d2aedb74190404a5177001cf00a52f2002901d3f06ac40074b95ac0074b41ced6e8001d2c073b9b980074981d223fe00a802f00073a41b38001d2500943110400748c1ce6072840073941cb2528001cb1074d01c6d001cb000c6215040073841c7f001ce2675001cff0698c027406ba80275072f4da40073e4010c8581001cf7062c80073e9e980073e59800073e19b80073dd3940072d53b00074901b3e001981cb3ec651090400680a941080400660a841080400640b741080400620a741080400604a501f0b54108040742950420101b26b01a677001ce006cc00072fc1aed001cbe060f80071b42d00071b01bb5001c6b62b001c6a06e9c0071a429084201001c670842108040071941c33001c6406dec00718dcf400718824c84201001c60067ec0070fc1bb4001c3e4bf004071cc1ca6260003072b8019505c1003070cc1d904201001c381f2282001ca9071a41ca4073841ce2072dc1c7b071c41ca0070c01c373fd1ff2230064215042a5906014ea0689d0f81baa067c1cbc1aeaa9b973a041a205f446a5e706dd8029d4c01729641a0402a60c0172d72e6a67636e673b06fa41bf406ee9a8019bd06fbdefffb195241001c610718c1c6d071a41ca2071bc1c711fb070bc1ca1072e41caf06dbc1c781f81e94ff637069f17801b81975067cc1bbf0087537041b6b06ef01a3e00854300419770a98438041b640675a0060dccd4197f0679dc981b7c065523063d661f996c17064b7066e8192e064b4186d5a36e5068e8186c6e006edc5119bc7ad298206ca81aae06ac401f316472600ba8350459401f0071a01c731f1071c419fb065bdc901aae06cb00071e41c70071e818f0063d018f672f062e1cb81b34001c3c071901c62071a81c66071a01c60072c01c79070e81c78070e01c26071cc1c6f072c41c6e0729c1cab072987c81bf906fec7bc7813d98b96dc1941855e81bb632f065e419e17207d3f41834063bc18310669819a95e87e8241bb4067a81b631bf7ee069cc8a41ae15ad069d4ec4998187177b83b952a052c1b88025484c1952a61b0419a1f2a56816230661196e100d873204bd7ecb5a04da99cd995dbc18346707bf06ca1ae1af80070fc79c1c3d06ffc1c39072a41c72071c41c311eb0719c7a01c6a071fc1c68061a85cc5d018e806ebc35d50e01067881b3b065bc01d4c401062bc186a466952c61b06d4b186c183db52a068f6d4a8173db52a051b04a03fb5ce01d87e65b041ab5fb256810d8741805ab0198eac193b060a002ea0c8106cd46cc2bf5fb29681733a53c91b05bb80070b81c62070a81c7a0718c6f01c391b9071c01c7206fbc1ba00688018b90669019b4064e019a100fdb7205ced50a81065f403ee1d4116200fdb860418b80fd8738061f72d6815f9b53c62b041ba4001c3a070881c72070ec1bfc06fe81c6d070f81c641b106ca01c35070c41b7806dd81a3506e9818e63787e7063b98ede9179dfa1cf57d8186d5f8438087b81b2a16806d91bc81b74635774001c2506f9c1c21071c41c3a1b006ddc19f7066ac1b245e862f065d98f419785e1001c20 0x11f8106cc5e05f86943cc1f02841f41ec025d04c127607298a908945ac8e48e819ed7fb074d616ea52812231b077077100591b064e02e83a43e059c1dab00ba530041d381ea1be07f0f843226f005ac8f02946d0d085885903e07e019360b713f26d061b03d81881d3706dbc2a400a41fd1c6d019be00ba8710459451680650ad16d26b07a8cec42e02e4684ed8294c820116d074b01e8036a150112976568623e070b6e13186c1069a4488007f1f80097535046b84c41d69069c82dc1da07f27b912612907700a74300419b6081a37069c01a291390f323a5e2025d3186c1ec97419048d82800181e46a46a079c1f01e8014c84c11b1071d4a914cc1cc1bc4e819b3265263126066f031fa1f91340dc6538050063c01dbf3fb063c5a07d0758801a11a0067d54bc1d2212917e0aa83b752a041e77005dc5d87e07a85e08c84c0192526226f224602f821d442011a21a0063b04c041ac264079d3b25d46411fa2c1e36bfb2681074f02a01d37007989ac5d08806b02f803194d4126f223011e11d41874001ef4068e8007bcc1dae001f2506aa4007cb41ef506a9c007bf418a6001f314a2001ef207bb9eb0007bb41b71001e7806988007bac1b2d001eee07ba81aaf001ee906e88007ba15f4007ca01e69009858d00260476001eb507c941e2b001eb607c901bfa001e6c2f1001e6ba54b62b040079a41926001e68a93b62b040079990fc18e3001e65064b4007abc1efb070d4007ab81efa078f0007ab41834001eac063d4007aac1b2a001eaa070a8007aac1ef506ef0007aa81ef406688007aa41aa5001ea806a94007ad81ea7074dc007ad41ea6078bc007a941eef076c0007a901df7001ea3075ec007a881972001ea1069b0007a801cea001e7f42b076d80079901c38001e65432001e64076a800798c1cad001e7c07b90cec007a9819e7001ebd07a96e76e9a81001eb6069bc0079e418e4001e7f06dec0079dc9e00079d81975001e75067f805f646a017d5d6a5d281001e6706b9c0079981b68001e6f3b3001e6e2f7001e6d3b2001dfda8b653a0405ec2f9001e69061e803f01e873b642a0405e884a972a0405e62bd001e3d84a962a040078ec1b3a00fa1cea50a8100f99ce990a8100f901e637e2001e3107a858800078c1ea403e1078bc1de7001e2e539642a0403be22f001dea627016d9d6a5c681001e2e06a8c0078b41a66001e3b078b01aff006d14e904281006c93c40077a10e884281001e26539610a040078914e000788d0a584281006a94e504281001de5438610a0401a6328410a040076ed0e084281001de15b3001de05b9001dbf3a35fa005fd4dd0428100e805f41b2b001db3073a40076c818b2005e81974001e30068c40078bc0372e881001e2d070f40078b019e0001ceb7bb001cea72c001ce9073a80078a018f7015b5ec00077b91880076dd4d40076e01aa2001dff074b80077ac1ce4001dea072800077a41ce8001e285f5001e292b1001e28077981c38001e27064980078981c22001e25074c80078901abb001e23078881a60001e22078841b23001dbe272001df5062fc0077d019e0001df100b9852040072c41abd001cb000a9856040077b81964001db100b975204053106fa80077d1e800077cc1aaf001d7600a8654040076b83fb61201014a81af2014a402a5d181001deb070bc0077a9fd80123364001dab0769c18f6001daf075bc4b80076b81dbe073d80076b41ba8001da226a001db9) (cond (Nat.blt j 14) 0x12f71ba32b07ccc19e8070ac7f47f0213117b32d2e1075e03c81a3106bbc8dc39c1a7a2006c99481251bb07cc81a2107cc46e419e7070a88948883fcca8bd09901ee9081ef47321650f00af17e2e0063dc3c43981aee01a2641c4906e81f31068801f301b8067981c291fb1fa1fe2772300b9530804bd09901a68081d75068b89807e031631790ad00abcab87a44cc1aeb1f50172620699842611211b707cb819fd07cb46d419e3070987e07dc38c30fb3262f226b2bc063cc1a2c0eb4771f6a5b843a044b82a802290f93241261721242ba063c4bf41d7147f23c0e901423f0698c19fa27407ca88f81f311221373419b20831b11b01af2e42e1073904b44d81c233291f30699129048cbf042b62b51e512f06b9c7c40121069bc1eec1221351b52e0012067e09c81f2f120135069d88f41a6107ca031212fa2ba1b31b44a432707388afcc883e43b911f12b5ba7c62b040250067d89c01f2d0fe1331f01b400a87240492f62ff2fa2b954a872a043cd0ea1ca812652ed301a3b0dca43804abe153186c1077f292e1ca81a4c872a0501e01e106ba0e946fc88d1c40201f250f60c19ee2682322ec2f906aa44850acae01e2d1e743607b846943d47990e10f801c02a1d1012bd5419ec26607c8c3d04a41a6a270231068d41efc230066901a620b20638834380fe0ff4290fa12007becad87941bf732a710a0468991001019ea2640f2127069807908e8a90be51911d08ad28c1a3d068d06f08ec3ac4988f0ac4b906803077d6d53186c137f37e1fd00ad0acc6cc3f41ab51bf009901c8bdcbd8bd4bc81b01a5f08e26b1316488000731b70e10fc2651bb2f02ef2ed2eb0e62c6a01de006ba4fb8fb4ede15298ac1843a62b044cc4c0b8c8f0ab1edc40c5e88c41dc1a2c14a809fc6bc3e41ae6ec974290402ae2ad4c6b43dc5f81ae422f078005fc6909f87ba4c62b041b7a068a13b48d059a94f186c13b5d8eca5a06136e8a811e5006c02c43d47c46d4afc8d84942c82d08b8a8c6d81d7506b1af0a41f0278372b84c62b05eb85a85b8c0779804819c6adc7c194b94ba0ba48dc3acf809e510b60bc1ba32e9d086410e51e42260c6c85ec3d43c83d08aca808ccaa81a05bc3d8021084411ab0a01b21ec2a436e0778c02a60094211043b06a81db006ae41a350f43bf12454ac82150820116000a54130588ced85ba7c61b0589d0a9c42810dba42804027c27b17b0e506ac819ff0031a3cba7419041a2d37e008b542380b134788d9c19b1138b74c61b07b2dd064127606a90009717b0a530f54ae089c7c87d0b94e942c019fd067d02d8a98a901d65068e07845b12ec1f08dcdcc02262c01d505c10ac342f86dc89c5b132b62b716e523069e419f13ac0ea1260e77a2754a62b047b43ec029d04c1064e0025d04414a356e2af26400a4211072ea5064156b0af83a942a04dd8ddc21d0820123c1b712c83dc62a04ed09b0dd80102d46b87f8a2ab1630782ad2ae1fc27627407d0704a32a8161067fa0e990a8123d068b019ad067a01a6f00a953005ddd1f51ec4804958ed9a49a57c401caa8aac5c47e45a8222b2734bf07a0bd2a51681b417f0f407e23b23c47c072a11ec1cf262c6726761b313d226773774227069129061c818e506db9ce458c02a62222a92aa 0x10020caa801437670051240660679001048d4b8dc65a0400c4ac00cbd400d52f500328008b00d4520fc7973132241cbc84a44a8ad8a84183367d077f0be0bd5b9045ea17a222067c81bfa2fb085b4d9cd942842801aa832b5af1ea00c0fb4d845d58b18bc44a035e922107ce01aa827e16e36d1fd2221791292a0077ec88c19f106fe55b0ad59f0ba99fc6c41abe151a07ab2e9506413296b606aa0280898284029b483e4b58f12727e077e49d0498acd9e8ba09fca841f74175a8dc65a045804e87d8d941f6d169060d01d5082014fc1e60733270080f6518224223120072b419fa078d03fc4841f6412506ccc9f019bb0043d05c3d4e1f822627c1732252771af0c18ab222083ecd881bf3137077d41d36003388588949ec5c88909d86b82062a859cd8cd98be46d0ef800841d5248909e85c488c480484ab49e0192b06694b8418af00423c0042ad0032ad0022ad0043c4dc00cb94020aac020cb001cbdc018aa4018aa8018cbc018b8001c9c80183ec0143ec01048c00c4a00088a40749987a020e71ef0e61f90678d78c0701a2207cc899c9989941eea069ac91261201bc))))

theorem ok : empty (outer blk 15 700 16 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_case2Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H2]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 15 700 16 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v19 : CC8.value h 19 = h 0 1 3 := CC8.value_turn h 0 1 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v837 : CC8.value h 837 = h 3 4 5 := CC8.value_turn h 3 4 5
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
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
        exists_eq_left, v19]
      cases h 0 1 3 <;> cases h 0 1 2 <;> decide
    · revert x10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18]
      cases h 0 1 3 <;> cases h 0 1 2 <;> decide
    · revert x11
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v837, v2493]
      cases h 3 4 5 <;> cases h 9 11 13 <;> decide
    · revert x12
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v837]
      cases h 3 4 5 <;> decide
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,false)],[(3038,false)],[(19,true)],[(18,true)],[(837,false),(2493,false)],[(837,false)],[(2475,true)]]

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
  (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x4372dce010a0181e41e82d20ee98a81327610a05b08432080540ba0750ca65480402601eb000002f047ac0150c54106a543a61b072fa9528100fea5507f950c641cb7e54b072e7952c100b8741042e50c2010b9432804a130974a62b065d2986c183b742a0421d0420124015040c1327651a0429ff9944241cbe654a0401b71e8743a62b043f43f32fa9d281083210807fa9c864183ba72a0401b122f1e71f722617700fea65065ce98ac10732108052073879643a061ee98e81edba61904a1a309431080449e5d298ec1ecb9439072d398ec10b9742807f98c86410e794a632a042e508201007dff990c641943a61b072e7992c187b943a0401fa1fb1e51f316317e0b4873961b05ce594681061087320807fa994641ecba61907fa9842416c32994e0185ba63a0612e98e8187ba65a054c9842c106708431080421d4ca01543761b06a5d4c641077006dc7b078c4cc372a62010bd0e738f4114801bf1bd1e416b1a31e81bb1a11b51e11310fdcb38043983f72de010fd13213313516bdb9ea6b044d44cc2f003f729010be00ca982042f01a43dc4e4d0fea988076faa6281fea6219043f6e0a010fdb838051b8ca62a06e325ce810bab87c63b07b72986410873108065ce986c1006b06cc5c05c848068c6c04ec4e82c44903b5c00654350481310bc1361320f8b7c954a042dd0c2010b74328050d4842816543219041901f6cf254a81006906ac4cc5b86bc6c05ec6a05c03e05a04c950fc1340b70e50690fe602e81f43f6e1e010b071d344d81d210e58ac106b06c0ad06e0ae070441c81c610a586c138fb4c972a04c076181ac1b40254c4c170214c4201ea9753907b6e14e414c41401a61a212a16513f12912b0ae3c1876e3996c1442e150201547210a0400eb17b125601f4299d0a586c10600a1edc9319042d0842010a0b4c932a07aa4c8641005c45e04d44dc5f05f45a03fc3945d7b725da410750e8edb964904025d90c11230fe0e80afedb97690401d9500100965400449c2e5d52010f10670630b87548042e1d0a0100b8744061d658ac1875963b043f81d4c4201ea9521907aa54c641183d5d2594e81743962b04199d254ca81241a8ab4c953a042ac01680eb1290b1009761306a5f996c13212594e81843952b0610e586c104321080418b994c8641b4c973a061254ca81ea97319042e108201427310a0400be0b84308042e10ca01437210a050c9d86c1ea97219042cc84201b3c972a0400ec13506f443f6e1201ea9743906e325d281003a84c44a092c2e5d0e01b87ca6b04bedca659065e995281004843fc49838c3dc3884a83d84b048c3944ac1d81dc2d0180185c0740b2072ec98769043f7262013d5edca96904511d0e586c12c2e1d0e010b6003e44802f43c03ec4904942f01b41b9bb8ca97a042ac1bc1c02a03f72d20107d0b4310804cb4ca93a042e1d0201eda931905d24c4281002803a02d150e586c107b077079003d82cc2e42dc3ec2c818c1f81fe15258ec10ba854804289d0fda878042a21d258ec1da8e65b041c01d400e10f40ac0e00e70eb0e90f00ad0770ed1018018418c190806919e7c1faa1f18ac1081b41c81c000e50bf0f20be0760a60e90e70ee0aa0ab0f40750eb79f07c0fdca880540fdca78041d43f6a6201641d41d82e9d520175e00dc9650418a9d718ac1edb9619043f72e20146a1f196c13c2e1d4a01087542806a1318ac1edb876904210842010db84280799508641542961b06e3255281dc9e65b0400bf07b0760e006fa8c654a042ea1d2010fda84807b6a1da41002c02b82d41c82e42ec2e9c00000af042901c02c5c079eda976905f0ba97280403f72d010fdb988059096310807b6e58a41096210805b0fec958043fb25e010fec98805087fdc6a07b7188641edc63190661f18ac1974c63b0655318ec10872108041d0c42010ba954805ca594681da9e65b07b7194641e6543190663195281001ac1ed800000bf04000037c107eedb9639042ea5d601754963b042ea5d201db9ec6b07b6e596410f8754807261d4a41987c65b041d484201ec6543907b1948641879654a05d2594a810f874280400d61bb6e9da4100606b00a976104048000027c100edba50404818802ea58810104402ea610100e3c2ea6160100c342ea6120100a2c2ea60e01008242ea60a010061c3aea62010041436ea62010000003bc1000003f0432ea6201005480325d84100830032e594100628032e58c100438dcb98769040000008f045000005f07b72e5a410000001bc10c02e61841004140261d94100000007c1000000f040261d8c1 (cond (Nat.blt j 2) 0x1879310a0661d50e410fecb78043a036dd5201b7ca93a06df2a568100a931307b728c641b96ca3b04bf4c804b4dc036dd0e01a95431906df2a528123e00ec95507b150c641b96c54b047985879432a048f90c9946c137ecb965190403e43e33e736f3ec1ef943a51b048c7b7294641b8ca65a06e5b296c1a65431904ddc037e3b23bd3e13e536817f3b132e3693bc00feca40403b2a4c12213361fb2231fc0f20dcb83804372e12010dcb858043fb2e2010b80bf0be0b70700bd0a527932f32d2200a619cca586c11a80ba9738045c05bc7a07c05c47c89a422a71364d216d00d80abc01d0c8812b122b00ee8ed8ec8eecdcce8ce94cf4c8ce98cf8eac2c8ca02802846b8a0b80b34c6e41d8c8201202f06cbb2e9924133218aacccc43233350c59c1e4187b2d8424100ec8ed8bfceb8cc419c8f81a01c06e45e86ec03b13b53ad2fe0ae1660ad32307b07c1a90b30b51bc97a643a044987f06d803373723b33af37c36c3ab2fc3aa0ab32107907a1a7306c82e98ca011ab0770ab1632ba0097633042bc2c4025d0c410074323046ac61b61aa1ad2740854208046bd51d8ca811ad239cbea94a043f4372d0a0100e98e88eacdd8cb8e84d8c288ad42a02a8cc8cc04b02b08fccc43fc2d00194c8c11310f612106212f00ea0e90de4bc4ea4dd0d84dc4dfce801b4280bd8d06e06f17c0a6642a02843d02e4c4201009321107b6e486412402e1ccc117b0fa17c0740725c02d94d4117c0dcb728043dc372dd6011a60e100b97200402e5d4811a50b932080439c1cd830900df4de4b98da4db8dd0c84dd4da0188d07612e0752ebecb63190418818c5c0d22407a07c1e41a61a3739641a04690b98c843f7fa990641ecb6519043b940e21c019440c112728b17d13c0c1b9287ba64a0468c02fa37733f32f2fd2a129d2e98e8107f2c69c5b83f43ec3882e54ca0100dccbdcdbcc9cdacdd0af0cf0cb002e9d08106a2f900db965057165ecb9649047e01c05f4c441d90ca0100e6435045cc4c8827974b653a05d0e986c107600e6535045f83cf6eb996c10f084ba53a05d2e54e810af0b500ac0cccb89d16b1c036233e2ff2af332304e8198e173edb61090429612ea4e81545dc2fc50094320059942a61b061eea528100cf0ce0c8ccb0cdc1801dde550cad86c10ba943804372d0e010e700ce0a94cd0c9d42aacb9ea6b07fa98c64112e6831390a6141fc59859c4c8ca584281163003298ca01381a8033233632d2ba32232e3c036e5d010db73280540a0cb7e63b041e02a01cd53aa4e8187ba93a05d2ea4e810f10d873280436e50e0187db94a050ca586c1087432804032a2ae3262ad32327332232becb963907b2e5da410db975804ab836e5d2010db97180436e5ca01ecb965907b2e58a41ecb9619040258c801749632a061e58ca81063278ecb9319049e8025cc441729310a049e858c361c8201b9c653a04400754360419888c28021d08201008fcbb86a0021d4d0106d87db95a072e7996c100afcaa0bd0bb8ab4ac49d8ad48ecaacbc8bacba84abb729da41cb87639047901d8c42011361e400dca650772bf9ac1cb963190402a584c12611f3832961b044c036e152010db8328044c2e329d681b85c63b06e32a4e81b8ca73a043efb25cc64173a651a044ea4ca986c1732a61b048fdd4e986c1070b8c653a06e1f196c1166543c436e4ca01dcae65b054ca986c1b9ca53a0402b074b632a05d2e4ca810b5cb9e63b0402a0753961b0654e986c10e687ba95a0402b02a71f92b10a416a00a9745065d698ec100b9740044fc372dd20115d0b30f4879653a061edd4e81fe65319048001887c41f2a5cc8641071682e9e004321105c0b3975a61b050add4681327510a072df996c106d009f49b49e08948908e87c150e58ac11fc228cbea97a044d530874308043b7f9948641952a61b076e7996c173b952a0401e227a12b425310a044a46c8026f2781fa1fba94321907950c86410e500843210552250600087426041e47b41f47c10c9442c17402712681ba23c26a1f42c7d41944ac1902e5cca0100b97320612e5ce81 0x52f1347f11d013b93f93e94993a94c52d1d06d370a97ec6b044368eca9769059691cd1f12fcee12f4eef2a5d4a41013e92c52c14954b41a4db0d992112ecdf3aa5d4a413f30b97538043ec8905b404f74e50663690b13632ae288f8b8804e44f54f652a4e25254ad4ac3e80653680c41529582ff0b0362492c5158d84a0664ba091e0efcab0de0ab4923d2e1013d13d538d2b14a53f54812ad3c4f9d70643670af00ea9630403a595c1e95432905284bece4ad352192d8188cf72e5cca412f433d0fdb9780470db9548043f83985903842fca9ba99486416570128d3b53e12e53f13ed3d4ce0bc0bd8efcce402e594c11fd4a900b865704580036e61010ee0e1013d51fc2f82fc4d02f594a946c122f00ca6540404e64e54e24ee4b24f54ba4fa4b647d47c2ef54ce3aa5cca414a03b70feca88076ffb2a814634654a047f36a3ac4d29c2ea10e012784393644a5011e139d2bd3d52b53d92f51dd380032a59c13b2e65432904b88ba003b299c1eca962907b2a59641eca9529050f8e90b47f0abeca6219040299494126f3e827047c0ba65480509ea7195281dbafe6b046b0cb10e48428183ba92a07b2a48641011a12c92c51a52813944881e01b41ac1bc71291833a42bb266739652a051802941c4bf02843268011f938d2bd2f12c0407606b12730d06e1201260ce2296cbed4ca9e65b04047c4e14ad42a4e246446506946942c0c1ac41461d1c90f41b81841f8e265239208dcdd90ecbac6dd0f89c0ab0047b4e04ac4294e146346407306846812442bea9fe6b041a41a803faa5410622ae1211803a59401fe6543907fa550e4146c4370686c1e0823f233879652a048c0dbd0d0b906c10dc9a4a94043c4744b94a54224ba06c0610fd06474aa43f003faa4c1a9fec6a0418403b194c138758190194032a5541095310804ecbfa94c6410ca5328042e1cca014889c046f4b046b4344b14694b23f947c2584364373b86c2ea54e0142b532961b04ed10a4ee433ea1f21e620b8891fc28c9a16ea4e81011952b4fd51ac2a0ce4ca0cf42e14ca0133d853961b0404a94644a04a142d3f24757142ffaa58e41410b90bc3a028c3a86d862f3150907e0eb821d502012ba549310a0458ffaa4c6410044c4c45010f928d2911bcb42b37faa5924132d4333fe178fea953905033612ef65321904042346b1742ef162a9e654a04047d43143846846043e4693e642042147e47400cba5307faa58a413eb00ea96504aeffaa5da4100ba97005083faa59641fea9619046b4cd47dcba8cb0180fc8aa437295201fea95290403aa5541ea9f65b04ff65431907fa94864142136283ba52a042b8046743b42d46546a3f146f43143a3f24274374660ab2a70ac2aedcea98a04a9419ccb014c8420126223c44691d402ac2b85ac5a84c8ef01807b582602ad0dc873804f9d5953a62b047fc98cb87ca54a0431ee1ed83b952a045d804633eb4673ea43f16016600976230550dd8ac12f13f30952108065d698ac1ecb95290478836e54e01010e4f8fb7294a411a50a521080478803fc43f4354393e13f83fe4203e04369854329045d32e1d8a4132f076210807b7298a4132e16c16dcb962190550e98ac100a965304eacaaa0e594a81b85c62b0436e10e01085210806e32952811b517700ff509d0c4ecd0a10b10a49a0b3d0b8ca95a061ce54ac1873962b061e48428100a952506e5b28ac100a921307b728864100f80ff8fd1080f98dc0ead0a0ffd08c190194994de88fc99c18c372e1e010db874804036e1d010db87280436e1ce010db87080436e1d601cbea98a0661cc8641)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x56f97ed7fc657f17513f462381e50f049c7fcdcc20c72fb332265017bd6f57e97f84f9184d07843b1cc88cc499005ee5e05f65f85ed6215a55f956a12552933913d460301dd0e85d149d0d50d023302612632be2fa4a52fb3665a832517b17c018816915a57b03c969969cdb85e91e05ec5d3b2a4c641017ad7a97cd6e57fd68959d5e84e90f49104885eca963907b2a58641527522577016d17dd5fd7f15914c56814854995d805e65b957e5f25f60704330cda8ca4021d518123b5212f1017bd7e56dd5f17c17d07cc7e47d47a87f47fccc08854807f8bc005b257b5b85e45ec5b05605f05ef5f813343617e12716200eca97041ac2d41b10bc691b1350098541050b4cecf0087541061e5d5281b97c65b04800b985604bfcddee729968146c1f62322bcedca63904c88bf8298c42015641bf1ecb95c63b04aea1e54ca8171b0169179d7897b15b94d16b03a880a052153a5701e6874962b053d41d084201564ea54219052986e12c0056b57d5b45e05e35a05e75be5b356a5a85303ff32d2f712342631c74af5b4704fd56c36d4a13402e551010b95408042e550a012cea0856c0b047f4700ba542761b0551cc4281532761b053f92909ba125cca81474ea73219049b5ca73a0405785615aa5b45260f93fcea954390402e550810dcb54804fc85a101613f30097437052a4025d50414b31fb3eb151b0a0b5310804cfcbacb86d7298e812b8ea632190405ab4fd5b584b953a049809b07cfa94c86413274b0b7ca53a044842dcc42013b8015f050eb3eea95e63b05188eb4cd8ac0ae005a25a50cf982c42b06a4af0aec7bc05795305675655750e83eb13306b08ff04b8388b88e94052e56657752f46a0713c20ea0bc52732c015dd4f95cd5fd6996ad5d959d58d6b14b94b4a53246938b4bd0600065433071950ca410fec65807b190ca4106c37637c13b0e23e50feca78042bc2c329d4ca414f14f332a32517843a520552f2a1f192c10b8753804c952f8fc4f950d44ec056e52456a53a5a15764601420670bd3e043c07342d0ac42a4ee014915b16825d50ca4113b525ca9762904052056a56952157d43c0b93bc3b5061090a548c4e41a8053b5785745695205685374ff5750623b42e2482e0eec48db0632108072e58ca4143913f466521435522391e109c80fecb3806cf2a4a811019c02a58841546210a044f8fcc6bc05624f85365765614be5324f96cdad0d02c4ed0eb8bd8fa45a50ad3c4ea06471123ea5431904612c1c4a804f656b56f57453064da42bceb09c803b2e141166c87e65b042ea1ce01126a87e65b0773faa281014e95915a55954e53c53c1333d42c0a93ac1ac1681af26c27b2ee42312687b954a053a0bbcffceec056952a56d52e56c52453452652c5285385374ef4ee5625630a73aa42a005432504ce8191000e9653044d401950841ea96429044b003a6184100e865304021951810087643043a803a994c13ec3ed0fe6548053c81dd2f403fb1901edba629042a802a588c13b206a4a206807d37608fa8fe5398fd0b850c0eb45f4680fc43dc9b004e05354f653d53232d3fc3762363e600b9876045f818048005282f54bf4ef4a45274be4f64fc4fe4f453753053b52432b0f03fa07737a0e254039d94015403a995c1068e754329054ea54329051a92cfaa54ca410a3385e803aa5d41ea9762907a9d4c6410faea9621904e9820fe 0x15a3095e10d41a95d14fc2e188d088ffc062f6a56e76b90ac13c5a606a4ff5784fa23d0a043e23c67342adc9fe6b058e0b855cee372568157bec9531904067d6b96e267b6be6a362b6af00b8740050d8c8419429c4dc7f54809a13ebaa5d86415aa5a8115a59a95b15f14e56815c82dd4ca01074079437b7ca65a04294fc93d806aa6b26a66bd1331f94fc4f662a1e11e82b90e81af3ec019d5ae1af57c933b700b98710406a766e6bb62363e4746a66b26736ba6af6a35e55ed782804c07d93e55a524ed63a437651a0401d0c4c13d5c96cd6899811bc693a9d0c6411558cec1580be5892e319528120784beca75190425d4420101a8199daad9b1acdaa19f07bd3c95dbaa5d4641190c02e9cca01462ecb9759054e4bc97f6e329d2811baeca731904066867a441cc7a53b08d139bb1944241477ea65109041c918d38cefc06ac6636a667f6735e65e00a95f71b501991999aa9aad9899b19e9a85aa59d99d57c96d14e1794606f3510ff1e54e82304e240d981a0cfd5a4407a0f54a80751c03194d414b82ea1b248e841f4ef14d13801bc70aaeca9539058bc753e24ec406616a766366966762967f6a667e6a26776736725ef5f406c28e0650065317043ed594d88c00ba842056bd4cc78138c8ad2f5c2578588d7e81c2a1318ec12e51ad37c3a352f194d573fb34edd2ec1aaa5318ec10a462a0ba942805d0a4c6c1429310a04ea4066a4f73ec6264263a03a8019a98e18d99e59999c86e52f08906b58986a17a806375e563f63d67d67e63567366f66966d67c6756745b05a752b5b80725037210a010098431057a01803c06d92e488403b195c1614e4f4b10eca98804eac1b41dc032e9841b97ca6b0613298e8152100a6531040298c4c1edca539049f46975ca3b04025d4cc10dc974806e5728ec10b2016d93fd287a994c64147d018dd8919ad9818d11093dd7c53d04f56e05d8062b5ed849632a05699d658ca8117b194c6412ca5a60d874280401d50801016b58c13d8fb32a5d4e4136d5eb36500ff188d8e98f82e01d94ca014fdec5321904cfae1314ec12a1003719520187dc65a055ed5d806245f863063b6375fa5bf5f463d5ef6275a40b10b0382dc5946166156a13915c5781790f8558c698957737f52a063331115b939ea5f196c15e253546d182a0b1ad33c46e364ca7531904f84062563863a5f562162d6345f15f75bc6245a10ad2c58d6956f558178468c588032ea0010ad14dedf32d5735262a756d4f14e00feca98045c91d56f51ad6f11a549ae1318ec13e84331b2a5cc6412a84f92a7018cd8a18bd6dd7c97b17d15f18d17c16816e14ed4f16f05f8a8d5a53b52992bc2e150a0100b8544053e53bd6b14f15d95a42c12f81c4a9469fb18c8641a85c63b04062a6305e75b25ed6255fa57762f62e5fb6275e40a30a416a46d606811324315916cc6854d8356a4aa1a31a44ab00b8542056d06901b01d16cc1dd0d43e43fc5f51941bccf41c005e762c5eb6285e55f96235b05f85755a8295894c90fd6c54d02885f85fd2d4f16846b5c6cd1940372e1812273630dc874804de90f8b46233926a2e73bd4ae156c56c13e93b6a5f98ec14274714ee27c549632a041d109e1f298e8133b018895bd6fd6a54f068158068559bb6e4c64156284b932a0405f05f85ef) (cond (Nat.blt j 6) 0x407b47b07777a107b77d73776d72372473dfec6219041ad7bdcf58f0dfc8a97c62b057a84ecdcc1b60f294a815f256636f5aa73f52a610a054d14d42e54820153501eb9ea9ec1dc5dec1d5e95cc5d9dba9cdc199bf5bf97a9ce18dc666d57e37afec6529045d17944d8dc41a0fb17b96ea0ee5ca8136a972a61b05ce5c954bd4c14c61ee54a8101e95db158ddd9e89cfc1c1ea5e81cf5bc9d89dc9cc8185795afd8c93815cd38bfb19464116f5e01314b80633305b55b34ef4e95243ed974a53b053910c9d46c100b974404f955a612e9ce815b753b5a8522dbea94a055b836d0ca0152843ba61a050ee54681edba60906546982c101dfdde5cd9cf1c85c81b99dd0191df5c89a95ae52d5bb0ce1acd8ddc998981b9c916c8ce41996c18f06f50a933216e5ce8152f52d5f40853208043614ca013ba00db842054bee325d6810fed84807fb184241fec97690654f186c1d8ec95a0407726bb76e73e73f73b6f672b6f76f96f86e06a862c5ae00a9733058d16e96c15a95f90e3fa9cc64154ba63a0551d84281754a63b076fa9d68130072a76776b6ee73776273849bbdcd1d91ad1c91ae8c98c9d8a9a858956815f97d1bc1bc946f16dae5bd3fb18c64100fec65059c56956c425cc42011a74385aea97c63b0468ce9c3c003fb294142dfea9739055d558255298ec153d562dbea95a0773aa56814a26270db540804371502013b354b932a055318ca81db9e63b054f000dce1cd3fb2e5a4101c9d3d1c99c95cc5cc9ce9af9a8c9d95e4480885128556d41b85b80437a06300dcb8204dec98d0c84b802e5d5014eb17d5fb174177013c5bd9ce1c8daedc91cddccdbc1ce5a809cd5d8e1cd6be6bd62766263f3a70fd1fee754319055a4427b0ba1ac07a5bfdb9fe6b054cc26716241214e81265f83a95fa3a801c81cd1bb1c85ba93b9ae1bcdcd59f43e8b0076542049e096ba6b967d665da7fe6b049b95c401d50cc16210761fd6391a71f80075435079d4c864133400b8754056ac488a905b43f6d52012a453517727db5da73a045b806f86af72c6e67236e472767472072d08cc099d5a854236b043d36d22f43c32c01391c89c99b8dbfdcb1bcdb95cad9cdbddc8c9995a401d9518133aa58c241ea963190402a58cc13fe6ab3320063100050dfb6e98e413666712280ba61080401d90d81433876953b048b0c843d802a585c107a32400a9311054dcca806eb6676b917423a53d66c0063211047b150806fc6b56f46bd102a5d0e010098741057b4fcd68ccf1e01ad1989b91bd5af1ae9be99f1bc5b95bc1b999f42fd9d19e45bd1d08d54e0a814c862f400cba8704ce81bc888fd90bd6d95b5aa4021d0d814a53ed671005432305288fad6d8b4b73b966133a00b943204c6723383b952d47f4ff4294a452306b018f59e1bb1ab5bc12b9bbdba5af5abdb85bd42e81e01f19bcc94632667416a23053315a944aee1f152c1ea96519047d0fc19f12f07d4be18fc7d8ef89887f4bc036dd0a014e822332032552932732401ba1af5bc98e5af1ae59d1b95aa5bb02d81d01e19acc86e5f152c166f16522b52e3e55e15eb008743204021d0d01479525629064535a97e54b04ae8f8401cc844163632f58eb8cbb2a7952c14f41f54796377d9d199c06ea6e06b56be6b26a46aa0af13f5f440ca486710d6c426361ed1f42e56270be5e70631fb5ab5a55a901ad59b1a9dafdad1b91aa5ba58c5a85ba8f13e5f31d9c25d0c86415af66d3275ef06b2235265fd671 0x44b5faded1fbc3f5a894b403298cc112006f004ac186406181eb5f9dff5de8eddbb5bc1fb43f1fa56916c5bd8281599b9198de844a09840060fc18647e6060c1ff0182c7ac7b24376397795e987b953a04ed5f9dec19f9bf5a854a58e96d58edbd16bc0060f44a018617fa7e506189ea8182e060b5ba9bb5fa83e5f99ebd9f5fadddce996e53ddfc9bcd9807901f5a8158d4a1fa56d00060f0186206180182c1277fb060b5f8dfe418617e4060ddfd1ea5d0e47736e96ec0a177c2367e90f87e57ae67c7ea7766683f607a66923c06f0eb06b7e8068140299454140a06c67773d47e47f258d59a4314dfce918a877f05ee52c5350636f45b45b74f54ee6f163e07b74a632a040060e5fd9f85e9818297e27ab00a631505dc9d883e59bd6b13e48dd5f00060ddfd018277a47be5e16317e37717b72f0094c5cd99b93e0aa55ed6a88e1bb5de01ddaec07bd060edef9fcc18236626646305e93bc6aadbea97a04dbd4982edcee546810bb003f818330608deedee9fc1e99e9c97e00ef7e176d47a3746f66273f85b86ed4213ef7b35ba6a65bb5bc5bd3f0001838060d9fa818320608dfdc18227b97ef7ff060b5ee83f5e95e999c82e937696bf6e20770657bf0e17880617be55f818fc2bddc82903b9db06fd24793736f56265b76aa6ec4207b242428b30fcd6e8d4ed3e887ba54a051d0036e0c810d87438045f83fb60e013363b25e81300060c818307e4060b1fddff5fc5ff1ecdfa5fe418277b40f777f7a066c0b435d8dae5af01c5f7b90bb600298854139ee58e02a1dac1f439dd9403fae9410e91b7291c4dadbb57f96bda88fe1ea8ff03b29520100ca95306a5718ac13e85afa52c61b05384ef11a43fae0e01174b8ec97a07d950ca41ec9f65b0400609c18267f20608418250ec7b976e7a97fc7f17be00fedc6042a1cddab5ac0195e7ad4c2bc6b6a4f186c17a5cf186c17ac62b73862a73e7a77700b90ba1720087322053cd8ac01cc8581a73c61b054e0bdbeca7a052ed3ad8c6dcf186c172347c779a95c61b05cae54681329510a0568179400e062600ca613042cc03b2988101f8dae58fd8d588c07f77ae7ec0bc7b073143507d62c07ffeca9690763b29e81002e5fd1fa5fc9fb9ed5ecdef9fcddd5dd9eadeedca17e99ed9f9cb87a1dec2a98b9df19e5d85761969b2d7f10d4cbdce590a816b05e157276d79de5a9c422867157472e660543610b055d0bc0c995d97a612e54a81574002d5fa9ec5fc1dc5e9dca9c91355ddc29801d5098122577bfe64219055c36e7992c157183b942a049fd0a5842814f3002bdfa1f91ea5fa9db1daded1cc5ec5e85c91bf8e45dc97c51c4025cc4c11e367067377007f6235764af0ba93280478dc8c45f80ddb9998267817a53e5bf56c53347301f85f95df9f999b99c5da9bed3b94cdbc15b53bc07e072d7b177d7ad7697326206a762d6235bd4ab17853701efddf1d9de91f91cb1ec02a9ebddb1c5ff76d6f962e67fa9c653a05dcd7d45ad2e01f5af57b5daa5e994e8101ef1f81f89de5eddeb1e8de85d8d5e9d91f85eb5bf06d999d9a1bd99e97f1da99a5090025d4d4157000a97570401d4c881420e584281849610a055c436e0c2010dc83080436e1020156b56f156a1688c9d906816276a1006410305d9daa4fed5fbaa5d06415e05f4))) (cond (Nat.blt j 11) (cond (Nat.blt j 9) (cond (Nat.blt j 8) 0x5d0e54ac10dff800638818e17a9074a65321905ff006f6064a018e0062941934075420804a061d536ab76c00a9547055d650a842c173365700192d063cc1925064e81934064e018ec062ec7fc1931063c419216f2062f018a1064c06c55b419d9a87bc7c0595dc19b50f14dde81fc9b70029cc441feca3190586287605fe67b63e7684018bd365069631632cb9543904da58e9288b99fb2e4f286c16ac76836cfeca109057a99e4819cb1d903076542804956d49cb0b0018b4064c8da550a842c1a654219058e418e0004542a61b040064903e16636305900062bc1923061d0025508810ba54280496e5b94ca3b05c880064a419230639818bb0649c1920063a018aa062ac1870063fd7e49ddf85663963c060bddbd88425d4ca012b1cb9731905db0d99ce9842810618457393626fe577b94c63b050a5cc2810db9428040062d018f8061a418334d988cd11b40062e818ec0638018f4063fc18f7063e079818a2062cdee401d840810ba71080508458c5996985d84a9cd5accb0db9738072e5d8a412a632a4e249d889a05a4029d4441feca5190427b86b063a1760018f4061f018ac063c0187b4bf4e14b44e2679060aee72952813f65eab95c62b050e5d4a814b2752a61b040063a018b2062b818e0063d418ef1ba063ac1876062f818f4060f01877062b018bc16c5280087635058906a46a83fdca989dfe8fd93c6e5f18ec106c53442e5ec5eb5bd0d8730805ebd2c49061dd1d436dd020108406281fe8bdc2ec5061a9c81aadba003ed5fb549610a0519c0062801835061c018e41b3146320439129950ca410fc2fc66efeca62905ae00061f418e10628818b2749610a042e9d0201516e8766a743ba2b05dedad3b6e886413a7653a21b04fe800638c18b60619818a4060b06a818670639018bb72b54c16f20e349d450fd6ec184f03724ca010c5b56a9bb1495e8598dcd9de0e6f50bd472061ccf6655b5439610a040062cc18e01a5060a469c18640638418b872848916c0dc9738043e7fb24c64100cb9330455a926f1ffb2586410d3fd6b96a4380b16684db93a05bb9f85ed870b646b061b085b15ae5b00018ad062e8684183e062ec5fc183d062c8c16600cb973056940372e44126afec965907fb258a417756a663776c0dc9548053882c02bc1866b9c654a06df1952810a16365a6d8ecb7a04fac286e4b186c183db92a040062ac186c7f8061c81868176061a818af061f0187b060c9f95ff81834060e418387ff1670fd06938d80ffc2e1cc20100b8734052b02e0c42016ec839651a044905136983c61b05c13608f1650b74326e24ee4ed3e767a46b42e00186806198182d7b17b27e1a8c975a05cd4182f001874061a818730619018a716e06181b9dd85ce5842810eb63c4ea0ba8308042e0c820142ca83c62b044f8800182606184187e7eb0628c183f061e4183b16971d0609dfc0182b1397aa7b86aa2f32cc2a1e5842810ba87080528002e1c081a87c63b04372dc201dbeca8a06df298e81feca619040061d4183216006089ad44902840061e5ff1f851f4adc5adbd407fa061cdf8018787fb060c0186e13e7ad67f2e87e646b66d060857b5ff1f94182012e987c63b05047172359c9d7f002dd4d01db7e65b04036e1c010fed87804b0095435053f8ab0fc8546d00b8742076fb262815e406ab7c953a040061b9fc5ed9fc0182e060e44d178d18598cfb9ff9de0a91af5fa01d0c82012a463072a67067e7340d84328047ac3d9eb250b186c1065d8ec94a040061901821061a5ec418347ed6f56f96fa77e3bb5b73bd7e426e0018670618c4b9ec01868060f9fa8183006080183309fb1ed5fc03f9fc5ed9bc03ac86f36af5376ad43b5bd63f4a763d6601d7b4519fbc40018627ff7af 0x1068841a34068c019ed066e0bec1a2d068b019b7ea6543904186f2cef9cb8c3bc061ac3d89060b43fcf35952886c10fd62b12b3e50f3132063a4025508014691230019b3067a5fa81a2c068c419eb067f41a29065e41a28066d002a595c1063b8d064ea1d254ec198743190419b2639a95321904010c40813ebcb965390419bbca6543904032a5941061818cd9528c6c195a310a04255042010db9508043c00065b019a70689019f4067fdef419fb06790ba819f0066f819ec066f0bcc197e2fb0043216058f5ad03c419b3558dd491063c47295086414521b73bfb14424100eca5506a5bb16c1db6ec5b076ebb16c13a5060ec036d910187db64a07f2a59641278edbfcab050ee946811a6fea51090763a952810019e5066f5eb81978067d419f0067b0193d066d419eb2bb066b4196f62f0669402e595416280765108072e544241843951b0418b8edba65904afcb9da872d90c64100ba646042e90ca0162600ca5130690f146c1643a51b059cd790032e1141b8ca64a06d0f146c1feca659049936fb292810019ba064b19bdeedce0182bb73c51b040065d4197c06788197a066a819b92a8064a9decabc18f45ac4f75019722637ba2be4113f41332784e035adc212e0bf23a7bb32900197b066d41963066b019e1065e419a9064a4a9c19b8061fcfd14b44c93916f09e1bd96ac3803060a09e5ac1cd83c1c81ce1aedc959de1ee94e81726061d9ba47dcd849a8a001979066cc1961066fc1927065dc19a7066d8a944c02f9ac5ad0187d3f252b7204e22766f45a97e62c3f023ed6b96ba0e3062e41873064d9b8d885fc5cd9ac19d46b89a09984919d89725269061d47d9ba00065f819262a4066d42e2125d4e817ef7730094313050e5d4681751a60b0422646a17eb6fe6e10019b0b95c61b06e4f186c11bd6fb0019b6065c09f0193876f065a4197e065b81976063f819ad4eb7ae2a3063a054771888d68081049d2d03815c83891e01966060a4afdff436b008488f91aa03840065bc9ec1977065a0193776e57f22d2286f35a03247a477e001937063f01974065b819b4065b0197c27a064d819ab4e9fedba69076ebb1ac157c065891cd1d018252bb0ef7f90a62108047f950f18ac12ac3e22660096542044812b4f893ede9db90b80186467a0b35bb73117c7b72270fb0e697c654a05a808e05f5a893985f1df43f43f802730669403fb704100192d061a5a801b8183f00197e066ac18f20659019a5065881972270066a4197c06684192c064b56f82e1aec981af83ed2b56a18c81c956bf51359e884c01dd70b13346a46a30ae064c01b921750ba5408042ca5b29528167a0a73418324bd4a63bb1400c8410173567c060ed94e842c1069429530a04183b6ae0018ec0649c1926065ed3c1eb574e0652a10b04015080416ab1447247f0439520a072e548641001976065e89941833060d02ed5d5e001920060f001d0c901060060c40065c0197b065f418e4063fc18fe065dc9881972260065cc2a9ab5ac03b4c999d419226675a267647f57a1ac542610b04a4256fd6a43ab7ab2bd5631e867c47925bbc3a4183000ca6260589488d5730282fcb001937065e01933065841931065e818e1065b418fc23f065d018fb065bc19700ea47c5770a76aa22f6ae771b96ca1b0419402a5854100965160402a54441edba51905aa03e8bf99b418fa618fd5e99b82c4187b24d30190a2c837b4ed0d87548059f1bd516740609c18ea485895a47f01828060c45654a10b04e88ad11c1b997f4d728549320a042dae4f28ac10019667f94a446d2523a228254c8201001961065b818b5063c01968726065b48cc1964063bc02950cc1feca43906e5b292c1543a10b0402950d4107667967c46b5667f877800a6537056668632a10b041d4c82011c1d9502017ee063d1528842814616e5feca21906e5728ac17f5) (cond (Nat.blt j 10) 0x54d418bd067ecf5a81c183600cba13047941ae26ae7626b51ea065bdd4ee86c16b5126066c889c3b61520185db93a04006ae81b2f06cdc39c1abb6fe5e223d6b1060c41abe001aff06bbc1b3206ae41aba06cbc1b3806cb83983069cce30186b52f43366c0669890e25a2008432404182f141abc0eb06d6af1e41f11211e63bf649ec006bf41aed06cc01ab706ae01b2d06cd81b2c0e430a061a54b50c59a96b00190c5c10064211041a726fb1bc062cc19f1142f95f8182c0dca658041ab80e70696ab1e01ed0fd1e2063a0eed5277001aef06ad03801b28060a81ab7060ac1a385387a8060c94a41964060e98bd38418b8cb9531904006bdc1ae706cc01b2f07606c981b2e181e01d10ad2e65ee996810b90d9754805e80006cb41b2c07306c9c1aea06ab81aaf06bdc2ec1b2b06c8cfc81af8069d01860068cd4cc1d4bc01c57881a6577e067a8182106ac81ab1060952d8c2b20b70d97428052cc1c419ef4f707f001ae406ab41b2a06ca41b250b906c842d81b2b06b881af206ab01a7242663f5a1cb964390661d90e411c1a01839069d5518c42812661d8ca414240ac1d6ac406081ffc9721064d82e99fcc0e7754932b04d72e054210804f4a4060b4006b8c1afe0b2069ac1afa06c8c1aa50af06aec1aeb0ba6528058dd0a01a2ccb9743904183500b963505fe5498c4281cb93219061d24cac1534542631b0466fc0875208061d2e8ec17a3759642a042e990a8c6c1001a7a0a3068fc1af76fb0649c6f1bd1098c4281879642a040069dc6dd23fe01a069d81aea06bb818ac06bcdc064f4349115c90206a8dc9c18bc726063a5f90194006bc818ab641a3a069d41af306bb45981aea06ba4285b00a65340500d9743804ec543219050807cdfac90608c02594c016ad0765308040150c1c144ffcae43a1d0e01064c9d4200699c3061e5cc818f407672d6270600751745efedca109047cc59def00069b01aa006ba81e01ae000a651306950c86410f65fb6944241432951b05a00dca5305ed87b400b37b8001ae2069f01ae106ab81abd061ec1aba07106ae41a2a4a13e56aa46f7f600a96370419eb142e51ac18f87bb6eb065d8025d0cc11361b86f46f91bf0ee59bdd8932a51b058ca946c106089efd87e743f001abe101abd06c068941ab41a61d8c6410675c01d8c881065bc18303ded419221b6001a41aae00db98204006706abc1aa0069c0df81ab700db97205187f298c6412710be36c0fed9880765fb1ac1001a73067ec188186c06ac81aaa065b8196706395eb4fe90f72e5d4641ca651090421d442010019f706aa8186806ac01aa706a99e063d9f8c02a58c016e26e70bc061dc18b70d9732804b98887dca6a0403729541edca50907b7144241932a50b06e4f146c17eb001aa1069f4183f36c6ba0b47baa63c51b0500a50d963280765bb16c1001a7d068e81a6a368067a81a7906a841a244402994d4100a6533041d81876ebb0ec100a5313050affb0c864106095ebae570cac17a5cb97639058dddd594a8c6c1068ac014cfc19e1069941a7a069c01a746740ba310804c1627a942087eca6a05eaf298c8641432004069a55e000c1a6b1bc0020699c19bf001a2a069b7fb6e5a411e2001a6d068a81a6f069a81a383360699c1a6b066e019f3069a01a28068f01a710698018a206198654390521310667003ea59410663f84018a906294fd9d9d9a5a06a0683c4e21dae8ec167877e067cccfedca1907b6fe9ac1edfa98a043b6196010ed8748040361d841773ed7fa6b041879b63ca1b043b5d520175db63a040068d01a3c068a819aa067f01a2e328069841a39067941a3d067e8f061f593ec73b68fa9379c12c66d067a158255328ec1edba319076e3a9ac163afa6543907b27e9ac10ff1c3ac0361d081875ba3b043fb5d2010d75328075fb256810019f10688c1a36066e81a32067bc1a38065fcbf41a2e10187238f85cc0f3bf2134448598819bd535763d87ea6b056bcafc3956c05ec48c4880065f419ef 0x1001c3406bec023f066b0023b062b00071d81c6676f001c6776f001c6100a7623040072a41ca13af001c7107187b6e94a41001c6b0098521040071f32e5d4a41015a53d80071f41c790f9001a3a0076526040068e03d4022d37d008a41bba001c2f0ba7428040068ccda00228066f40070ad79c0071c81c6e6fd001c77071d85c40071b32e54ca41001a2c632001bf50ed001bf4070bc1835001bf3469001bf26e7001c66223007f01968014c8fc800718c1ab1001c32070881a62001c3b52f3ad001c22fca961904007080197b001bfa00a7613040071881c3acb97619040070a41bf92ee001c371af014952dc0070e41c35061c80067d801d9448101484c940070881bf21fb013fd3bc0070cc1c2f065b00070b84a000709b2d94c641001c2bcb9431904006ed43a8006ed32550c641001bb206eb8006ec71950c641001baf0619800708c1823001c21cb972190404ee475001bff06dec0070841bfd7ee013ac2f8006feca940066f01d948601001ba4f54321904006e884c4006e841a6d006a5ff0006fd3b7298241001be206ec91ec006f841bb1edba5090401a61f3001bee12d012ed1fc006fbc1bebcb9610904006fcc1bf298761090404b61f00019a81fd001b364a6001b35068d0006cd17f8006ccc1b38001b32063ec006cc5cd4006cc01a3f001b2f069e0006cb819bf001b2d067dc006cb01b3e001b2b004310404006ca4010c4001001b610ba210804006cfc1b36001b3e22c001b3d7a1001b3c77c001b3b775001b3a06d94006ce401484081001b3706bc4006cd97ac006cd419a2001b340669c006ccd8d8006cc9d90006cc41a6d001af628006cbc89c006d981af4065941bab06e8c1ba713b06eb01b2f06cb84e01bad06d901b74068f01a3d06be419c5f41a6a2e11daa81f46772007652404ac32e594a4100652130418a306ce419f77a4064ae1dae8ac1068f0b8cb90006dbc1b3f06bbc4cc1b6106e981b7313646d06ca81b6906e9c1b7e06e881b2906dfc1885e01a65a95432905a90aec00c84181065d0197a3694a176d00a6211041a3377706cc5e89717c52e066ed4b0187e061fcaa1df10f81a39543ca2b0418697b4839642a0440c1b325b8060adeed6e5ee590a946c1001ba106488db4816b001b2106c881b7706dd81b7a06dbc1b6106cdc1a3d2b4065bbfb7296411337b7b62ca1b05da002d94941fa652190436d9520113000193206b843801b3b1ed06dc41afc12806dc019e02360e53674cba46764066859f43652ca1b042bc7d48c0186a2a1004981b6f06be41b6e0ec654804b894e47b41868edc610905ab4b90006dbc192d43a06bd848c1b6b06ce1ea1eb43c8688032949c1173b92c51b04025c84416a906ba81863063fae5314ac1009842104006db83e81af006cb81ab60649c1b3006bc50d02d41b2806c981b3606ce81b6f068b019e106680196376176c064f57cc9ca6521904032995410b7a63c52b050dd94a81735ca54319045c7fb1486410b416a16c0e606698cce0f658a81060b4cd0cd44c8006cb81afe06c901b3c0f206ab81ae806ba41b6606cf41b6146267b74187a069b4187d0c197676076376476177e061a01a700f106b80193b543621b05ce1cb4006cb01afc06cfc1b3b0ab06d901b6506b981ae76c2b4187846067964d98762190425955c1a216fe001b2006cf50a01afa06ca82a43c41b6306b941ae406ce59155c82b45a82b8bf4fe08b50f99dc18762dca97069a55a41c8183c496a83b47c01a20064c761fb1ac1067d96e4cbc18e3d9ec65a060f654a81066b4780006bf02941b2606bd81ae006ca01b3906b841b3f06a981b350ed43a6735418721dc9930a700db976041a6463b6fc)) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x48dd4891d90bc6c4036a2e507c2e93242c247f0eb2b200da422a343f00225ec0aa0183a3684ff206b8400c3671a60ed974805c3b924018a3651bc3b706dfdef59dcee0af84b83b65c6010ed9738041cb006eb0f3e0fca9319042d44bc1cb023a06ba429004f81a7270074ec300780184ecc4a4c16317312d00f941d384fa26fca65319041d39009532204ca44e41bab22a0b112a2680652254fe1204fd0a02ad00fa0fa8042f568010b95fc042d5a6010b16c404f00668004274ef068f80078c81e624a2001e61427066c00079c372bb1ac1001e3e078b93940079d0f880079d4cd00079cb65fa9ac1001e7243c001e6f0799dfe80079c01d6201cd19a00733ec7f65b040078cc1e2346f001e2446c001e6106eb80078c01e2006bf80078fae5f296c1001e60078f01a7e001e3b061c80729ec6f54b040078e1dc80078ec1e37069c40078d9fc40078d54d80078d15b00078cd4e40076fa95318ec1001e3a3ed001dbb6f4001dba6ea001db9654a63b040078d01ce4001e33074f40076d41df0074e40076d01db7001e2753a001e2a0789ae5b14ac1001db0067d80078b61da94ac1001e2a067f40077a41c7c001dab06ea000789e1d254ac1001da8067800077fc1dfb4ad001dfa4ef001df946c001df8570001df7b94c51b040077d4de00077b6d8b146c1001d7e06ed80076e81cb7001d7c073f80075ec1c2c001d7a2b3001d79543620b040075dd8900075d81ba1001daadbeca6a040077c4de80077c0d90007796e729d681001de37fc001db606ce800768b6fb1d281001dbf4f1001de296ba54a040077941d75001daf064dc0076b81a7f001d7585ba73a040075cd8f00075881d7254ba73a040075f50840075f01c77001dbb06ec4036952a001d79849752a040075e60e5d4a81001d77066800075da0e5d0a81001db22be001d717f1001d72839732a040076b9f880075b41c6e001dac066f8006d90988006d8dbc4006d8909d94681001b6006dc00073b8e800076954900073b018fe001ceb724001d24062e8006ce8c9d94281001d21074881bed019918e002e42e9001d680fca98804007599c880075941bb000c9c1a63001d6e4be001d29063f8032100db8720406370ecb8780400759c196b001d68fedca69040074981d363bc001d3d6f6001d26632578001d250758c1c64001d24362001cfe075841a78001d3600ca767040075958b17c4007593f2a5da41001d3b1e6001cfa074abfb6e964100bbc036e5501001d2900ba9540402eb068d40074981ce000b98193a001d31070b40074801cf0369001d295fd4a0001d2800c9653040074bcd840073b4ce80073b0c8c0073ac18fb001ae900a76500402bd00db944040073dc02ea508100ad96c40073fc1968001cfe069f002b6068840073c41cad00ac41920001ce0071a000738d8a40073e1da002ae46c00abdff80073a81c7a00aa81a35001cb9070940072bc1c2e01787fb195241001ab25f0001ab15e500a8d38c05ba0ecb838040073a8193200a88fdc027e063c00072cc0261cc41001ca922f001ca85e8009e837254e01009e818aa001cac0098531040071ec2e9d4e01001ce1072f4af00069f801d94d81001a7c0076534040270066cc0072899980071c82e9d0e01001c605a3fec5439040070f81c72eda5439040070f0dc80070ecdb40070e81cae3a2001c39465001c38072d418b9001c377f8001c36071b6a5950e41 0x10729c00a90780ae07606eeda00c6325051071841d7a3a554ee8014c844126554ca499818178d9881d6237f223207cc1af62f02270f21ef0f90f73ccb4032994411275a90ba6538041d792853b54341b11adca752190419a726d0ba532805fe694f186c1372001c02988fcf38ecca070ea9d318ec12e920c98484c8bd9508641066809a0600ca753046983d8df81cf8073dcdb9da5d0f186c17e01787bf00ba425cc82011af7603ab36b065f01d70264075ca9d718ec1006dc6d46b4ea4014ea88d83b4be8cfc1e2533c57b27e46d061380329d141ca7f54b043846f8398bf03e01b6d00ca64105d001d01e41848ca5ee98e810e82ae2f5232075946a00214c881190a4680413223b42a0c032988c1079a41ce96c9886f42ec022e2ab37a0e522f32e32d071983806f06e07c02ec03a50084322041971176005f88ac3888b07e46e47b42e06d44085f469cbd0e8c6ac00712210fa0e100ca65304f8cab4de02ecaad08c02292280bf1f61b61ea0b51b24ca94dd09c10fe9d318ac10b932601506d0748cbb0a90388a465373109c0ca09074d4698df8de86889b830ec179469d314ac10144d506b20a88029948c12e9462074806074c868cddc5d47ccdec5fdbd81cab0fe36f0bf33b33a12d00ba62604da8dbcc903e879c6b0cf0af08da5cf146c16f66f52313e116e072eced298b146c12fc0dca63804034194f0ba00ba65404b8d0f0cd4cd099ccac029940c11e500a9503041cf83353751a1060d8aaa9cf146c1143806a41bec53d06fd50ca542c1432650b048f82e990e010fe1001f71f600ca975042b068c78c0142c08f82ecc882e8025d04c126a0738082400c7d00087d00214d44c9398ae49d49e0cf0bc422250ed3652f806ca42dc4f005951c4c49d0bcc788bc83bcd88ae0c9d4d16bc8f46f87cc1cec06df9b80ca402990d412fc2b40aa009643004dcc8dcc908cc2d02cc3d0588a9c990884cdc1bf7729641a05c843d5906942c1073e89e4ca50428100d3c2f4cb018f62e42e10a8081cff6ba2a60f500c28e063d42f0cacb8c90f82e92e123e23c0bb32817e17a2602f21fdcb8531904390cf0bc0589a84ae822a41a00782a867b0f56a01ef160070ec034584ae46fdda9daca845cc3168073f4a90a944fddc81ce56e98e816791ec7782bb01bc8bdcbdbf29842410f10f00701ea67e677b9ec65a0763ae528100217a06bf81cf61740031e80021e80030b20032f70021f400dece092c018e727000de822b447000c3791ad2651e756c28b2f56a278933032f32c33126d1bf26a1f510223d07a2bc2601343243ef2b933b37106f0f00ef2721ec17c2b416133f06e90020cb8de06b0cbc9b06f89a4bd4cac798990a2f474ec4186a2c912908a8c3b8dc5b13f42b070fc01cca84a0a32d3771ab32e26b1bd2681f3008753604bbcbcccb898882f21ed00ca9350403298d4116116006a13c1b326d1e706dfd4ec1ce1070ec4ec01948441652a21b04ce4ac8ab4ce001bf23d0cbb563aa0618c9f440e875480512149cbb50f46d81dc0085ecdbc68c8fc7c81f0c909ed0cc4bcaf8036e1ff1bb149f08f4ba8c8c7c47bc01d90d01432631b047b00190c4c14a04611ac) (cond (Nat.blt j 14) 0x11f23bb1f42ee2ed06cdc8849c4490012b0f412c12712a0f648ccda941dfb33430d4b43e632c1e3077ea52e98e812e217c089c81bbb2a227b1733a03ef1b30748cec98a8bac012512a0f212940cc5a8c1df933228b4b23e41e143b14fd81df74220cab81d36077f0e06cec032a55c12fc0048c3c049c4a01df62be36b38cbda841df73302094b03e21bf4390cfd8cb41df54202722714ba0ed2a32a222b16e0689819ae061c0186d23b00da750041873078061c85ccfc801210f012630cb861ccb59fc1df3063887c81d6714b80afc2b8e8c5d82bd2e10ccde89b03ac2421077d08a4da41a24235061a81d7a007b729d0c64100a75400400ea0ec12112220ca802990dc100a6540047b01d61071a8ae018bc327679077bd2a0ee802994c81076d65ee99281079c8a889990bc6b5bb8b881be366b6f52418ff077c0dc81deeca532190498c1de5075c80329d5413741057e81620619000fa0e30e50fb0af076c419c1889fc98cba06a81be01915f9072077a99a01ded24ef41caf07194acdbac18fc1418b7077adbc8dbc1de3075c0dc898725cc8641cb7321906136dce813707a613e0618000bf0e10f60f70ab063788fc9ec6981bbc357d453b9072ac1c612af063e01b9d6e98e81077941de806cd41dac3e9063a998cb8cc98f881eaf06fdc1b273f107284ba41de473ba61a0459caac3b0713b060f403f11e007ab4f8000bb0f20bd241de25f147b3ad0a77da2771a26603233664244203633641ab0799cad0accac81d341e71652341bf1bd3af32c008752604fd51846239ca9f65b043084dc023377d1f64711af4703bb004eddf4eea5cb186c1002d772988241131074fcad800b30ea0eb0b507f5d22b833e076849e54a85d45cd2f4aaca3f93f83fd0cdb41e3e06b981d2c7770a222c00a5213043c90f41aa83a40a53c4e4dfd0ad0c400b10e907d075fcef0ee8db01db03f2007521504c9cfb4e88212e42927522f002c4fe0c947f1dcc5889c0fd0fd443a200ca523065cf14ac106cd5dccab9dc8022726e00ec655054804bd0f1dc000aa0ac0e252132f63b07638922a075e0ed480c1c765f77fa36426b13d00ca97004ec87e87dc1c71071b0ef1dbc3076bc4277127060a400a80e00bb0aa076b4ee1526e1682a00743072ad2285f71b9075d8ecc18b876c101da8071ac6b5cee946814b606ec41da6204ebf29442415b21243ae2214fb002f02f429c18b576926b16527d4fc4af1f606ef8cfd2d05e41ab81aa4300780eca63804480e986d17e0aec00a30bb0b6076a0ecd006f1e5ee952812a71b3075c0eb48c48c88850b4196510de418b22bb0601201fd087cc1ab533c008c4eb0c841da10791a63a94e806eac1da00d96438053d4007f0a10b722e1fe4f6324075b4ea81c6b5ec3392643a81f01ed0fd2ff0719cec81dc1da53a726d12d7ffd8ea97a0400b526e12579d3e2647213a07b8cdc24673354f44e41b9073c41d2a002bc1f02d09b8622b1fb22f0fa06bf8726d075a8e9dc3e1062a0da8cc41a17ad9a81da13ac4670d97538040365d481066b81823066c0ef5fdcb84d972a040361d58129fe0dec3f000af0aa4c9a03fc9a41d7c3a707307446d4611f63240f31a72617ec7ed3aa075f46c89981caf 0x400c24bd00334b9000d807c06ab000c1d0195c0031dd8c008db80201dc51a918907807107a41206d2c1f8ed4cb036d4ca01091d9df418a1064a41cbc2ac12b076a803841a5061a8aacaa0da128ad4f186c10033ea00447900406b22a004071381aa30040696818fc00447d0044b300432600806c26800706923a00617d22d007443b29d60100517700a87510400ccf4008dc0017713f0690621720653488094a80ce847fc025d508106e9c9ac1da106eb91b8ac9da09c91841832001944fc1901a1a5419d82c18d61c1d2933633506dfea5718ec16731f946b3281f800ba544041d7300ca945051b0250c820157166432ba43c61b0419f543b7290798000601050614984c4e5579d3d0c4efc89c8891f51f0cc0cb81bb90608c7851d9ce89e07acca0cf01ee3973c62b041daf7fa7fc23a7fb4393370608c1bbe0032e10022e100d45470f412584d4e68ac8ac4788ab453242b3338090b488c7f81ebf47947832b263076b1fdc1c36077f81bad1fb1ae36a2a90b607c005a45a90684d197459c4c8f55c6042ee1f932e32347b073f95a81e2307707c8c7b81f26469465669321085410804ca4cf899a552986c106de41d6623d078e8ebc1ba06b51a92a443322600944b6064d265713159531a2ae1be2be2ad1ea1e03361a91a7432088bc8b08b8cac8fcc9d99802c58581634774614601ea3a80c1d3e2382fd326266263075941d64549732a04eb01c762232a2016504b934895c59002a5d4016621eb323003160065f000c6e4018dbc030536b00c10c8c02c53f500a13a3e300b63900a2e900a43d00936b00836b0083b00073b000817b00717d0062a40052b90043620033a50023f4004b533346a620fe42428))))

theorem ok : empty (outer blk 15 700 16 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_case3Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H3]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 15 700 16 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v19 : CC8.value h 19 = h 0 1 3 := CC8.value_turn h 0 1 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v837 : CC8.value h 837 = h 3 4 5 := CC8.value_turn h 3 4 5
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2492 : CC8.value h 2492 = h 9 11 12 := CC8.value_turn h 9 11 12
    have v2493 : CC8.value h 2493 = h 9 11 13 := CC8.value_turn h 9 11 13
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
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
        exists_eq_left, v19]
      cases h 0 1 3 <;> cases h 0 1 2 <;> decide
    · revert x10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18]
      cases h 0 1 3 <;> cases h 0 1 2 <;> decide
    · revert x11
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v837, v2493]
      cases h 3 4 5 <;> cases h 9 11 13 <;> decide
    · revert x12
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v837]
      cases h 3 4 5 <;> decide
    · revert x13
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475]
      cases h 9 10 11 <;> decide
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,false)],[(3038,false)],[(19,true)],[(18,true)],[(837,false),(2493,false)],[(837,false)],[(2475,false)]]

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
  (cond (Nat.blt j 20) (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x400a800dcb910400f900dba950400f70a400cba910400bd00da9840400a000cb97704007e00cb97504007c00cb9730400ed00ba9770400eb00ba9730400b600e98750400b400a9871040000005f0403b718c100000027c100edb650403c03f2d94100d00ecb650402c0372d84100c00fc9650402803b2594100800dc9650400e000db9650400be78032e59410022000bb6c032e58c1002e42b002ea59c100500ba862040340326184100b0b300b98610402402a618410090af00b97610402002a1d8c100600a8761040101a40261d94100000003c1066009876304010032e554100000023c100cb9530407c0261d5c101d00987550406c0261d4c1001e402e595c1001dc02e59541001d402e594c1001ec031d94010019002ea50c100a00a9842040340261d1c100b00987450400710076542040000003f0402a60c810040098735040000001f040261ccc101f00b96370407402e58d4101b00b963304006100765340407002150cc101a00754350406001950d41016006543304000000ef0402ea48c101400765260404801d9490100d00543270402c0150c9410090054323040000006f0402e584c1004005431504000000df040150c4c10000000bc1007650404018014c4081004004310404000000af04010c408100800621000401801484081004005210004000000bf0401084101 0x11e0cb932190401fe987321904017fcb6321904023ff54321904023de54321904023bc543219040239954321904023775432190402356543219040176161edba60904022c13fedb96090401fdcba9609040138edc65090402261a6cb96509040229fc54309040227ec543090402201a0cb9620904012eedc610904012fedb61090401fa17acb96109040128edc5109040129edb5109040174cb95109040135cb651090401ab0eda9880401a90a985480401f40d765480401f20a765480401a30a984280401ee076542804017f0a983280401ea07653280401e807651080401ed0a931080401eb0a831080401e90b731080401e70a731080401e508731080401e309631080401e107631080401bf0d531080401bd0b531080401bb0a531080401b909531080401b708531080401b507531080401b30b431080401b10a431080401af09431080401ad08431080401ab07431080401a906431080401b00a821080401ae08721080401ac09621080401aa07621080401a80a521080401a609521080401a408521080401a207521080401a0065210804017e0a4210804017c094210804017a0842108040178074210804017605421080401740b321080401720a32108040170083210804016e073210804016c063210804016a0532108040168043210804006100edba50407c03b6e541002a803b2e541) (cond (Nat.blt j 3) 0x40379c954329040377e654329040375c65432904027efedc61904027ffedb6190402b227dedba6190402aefec96190402ac276edc9619040364277edb96190403622e2fcb96190403602e0ecb9619040331cba96190402b62bccb976190402b5cb876190402b3ba87619040266fedc519040264edc9519040265edb95190402b0cb9751904023eedc651904023fedb651904026decb65190403282a8cb965190402a6cb95419040234fedc319040232edc9319040233edb931904027eecb93190402efcba931904027acb973190402ebba97319040226edc6319040227edb63190402f2272cb9631904026b2b09876319040221edb531904026ccb953190402aa987531904022bcb65319040266cb943190402a49874319040225cb6431904023898643190402e3fe543190402e1fc543190402bfec543190402bddc543190402bbcb543190402b9ca543190402b7ba543190402b5c9543190402b3a8543190402b198543190402afc7543190402adb7543190402abf6543190402a9e6543190402a7d6543190402a5c6543190402a396543190401afedb921904026dcba92190401f8cb972190401a6edc62190401a7edb62190401b5ecb62190401b8cba621904026e1eecb9621904023fba962190401eacb952190401abcb652190401e6cb942190402249874219040172edc3219040 (cond (Nat.blt j 4) 0x100fefb2e1da4100fe7b6a1da4100fdfb2a1da4100fd76ea1da4100fcf2ea1da4100fc50dbfa61da4100fbd0d3b661da4100fb50cbb261da4100fad0c37261da4100fa50b8fbb2e61da4100dffb6ea164100debfb71964100deffb6d964100eb3fb25964100ea8dd3b725964101188dd7b6e5964101180f83f2e59641010f8efbb2e59641010bf2ea5964100db7b6ea1241010acdafb6ea4e4100da7b6e9ce41010d0d9fb6e58e41010c8ecbf2e58e41010c0ec3b2e58e41010872ea58e4100e98eb32e5d8e4100e972e1d8e4100e8eea1d8e4100e84f9b261d8e4100e93b2e54e4100e8b2e5d4e4100f83a61d4e4100efb261d4e4100cb3b7194e4100cb7b6d94e4100ceff2d94e4100ce7b2d94e4100fd0dd32e594e4100c97b6e50e4100dc32e5d0e4100fb8dbb2e590e4100d9ceb261d90e4100fbf2e950e4100fb4da32e550e4100faee9d50e4100fa4e9261d50e4100f9ff9950e4100f97f1950e4100f8fb1950e4100f84bff2d950e4100ee8bb7b6e58a4100ee0ce3b2e58a4100ea72ea58a4100cb8cd32e5d8a4100cb6ea1d8a4100b8fb6e54a4100e872ea54a4100cb32e5d4a4100af7b6d94a4100ea0ca32e594a4100e98c9b2e590a4100ddf2ea4ca4100c8b2e5cca4100dceea5cca4100df8bfb2e58ca4100bdccf261d8ca4100af72d94ca4100be32e50ca4100deee950ca41 0x61da4cac1015ca1d24cac1015c21e594a81015ba1e590a81015b21e54ca81015aa1e50ca81016b550dd8ac1016ad50dccac1016b10dd94a810148ae4f186c101482e4b186c1015f93fae5b146c1012fed93146c1013eae4f146c1013e2e4b146c1013dae4f0c6c10159ea56d86c101596a5ad46c1015d550e986c1014ba1d6586c1014b21ce586c1015bd50e586c1014a21d2546c10149a1ce546c1015a550e186c10159d50dd86c1015a10dd946810159909d9468101590c9d94681014fd50d8c6c1014f550d886c101595528c42810158d0a8c4281015a90e884281013c21d6582c1014f5d64c4281014edd24c4281014e5524c4281014ddca4c4281014d50a4c4281014f1ce484281014e90e484281014bd0a0c42810148d50dd82c1014910dd942810148909d942810149d51cc42810149509cc4281014b151c84281014a90dc84281013d550d842c1013f5518c4281013ed498c4281013e5098c42810148151884281013f94d884281013a50c9442c1013c5094c4281013e13950d484281012f8fc7fb6e5a41012f10f3fb2e5a41012e90e8fabb72e5a4100ed7fb2a5a41012a4fa7b6ea5a410129fb2ea5a4101090f97fb6dda4100f8fb6e9da41010a3fb25da4101098ef3b725da4101090ef7b6e5da41010890a3f2e5da410108109bb2e5da4100ff91df2ea5da4100ff4ed7b6e1da41))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x1db6ec5b0406eab96ec5b0405f8dcae65b0405f9dbae65b0405f4dc9e65b0405f5db9e65b040660cb9e65b0405eedc8e65b0405efdb8e65b0405eddb7e65b040678987e65b0405e9dbe975a040674987d65b0401f9a8dcb5a0401f7a7dcb5a0406a1ba9c65b04062cb97c65b04066a987c65b04067ba97b65b040626cb9e54b0405b7dbe984a040675ba9c64b040673ba9c54b0405feb97c54b04067c5fcb96c54b0405fab9c754a0405f8b9c654a040573a9c654a040667a97b54b040665a9b654a0405eb630876954b04062e879654a04057fdb9e63b04057ddb8e63b0405e3876dc3b04066b754dc3b040669b54c93b040635ba9c63b0405e0b97c63b0405fe987c63b0405bcb95c63b0405bab94c63b04063da54c63b04063b954c63b0405b4b97c53b0405b2b9c653a0405b0b9c643a040633a54b73b0405ffa95b63b0405fda94b63b04062da54b63b04062b854b63b040629754b63b0401b5a4b983a040625854a63b040623754a63b04062154a873a0405ff54a963a0405b8875963b0405b6874963b0405f9854963b0405f7754963b0405b0879653a0405f3549653a0405ac879643a0405ef548653a0405f05ed547653a040566b95c62b040564b94c62b040562b93c62b0405e5543a92b04057e875962b04057c873962b0405bf543962b040578874952b040576873952b04052f574 0x460a87538044a003253714d437d1cca42a594e016b236a47a0f8bad985a07994c8641853961b042a14ca0100bfcd1440fdc9880403f725012803682fc38a0fdba8804cf43f6e9e010fdba3804837f5ff3f963f46f6f132753d4bdba3c62b06e9f18ec16775f92653aeb25ce81732961b0407272f436000fdcb4043f6e62016a03380fd9838043f660a010fdcba804cc4dd57d4fbd8d5194025d84c1241e14c92ca60f18ac1ba8c62b045a2ea318ec162d0a87328042a0c8201982c61b04c9d842815a3001d0bd8cf8db03ee5d2010fb9758046b02a1d520137f0f35f73bfec65319044b9d2594e810a87438040675dcafe9b0407696a9dbaed9b0407676a7dbaec9b040325edfb98a040323dafb98a0406a1dbae98b04067fdbec98a0402fddaeb98a0402afa8dcb7a0406aedbafe6b0406aadc9fe6b040762db9fe6b0407606e0cb9fe6b0406a3dc8fe6b0406b7a87fe6b04066dedbfc6b04072bba9fc6b0406a8eb7fc6b0406aeb97fc6b0406ad87fec6a040730b9fdc6a040676661dbaec6b04072c63fdb9ec6b0406fdba9ec6b04067663bdb8ec6b040678639db7ec6b04067ed97ec6b04067cb97ec6b04067bd87ec6b040678d97eb6b040676a97dc6b040675a87dc6b0406736b8987dc6b040670a97db6b040627edbfc5b0406f2b96fc5b040623edbf65b04066ecb9f65b0405ff) (cond (Nat.blt j 8) 0x6dd318ec1b84c63b050ea58a81343f6dd2010fdb84805c9c2a4ed42e1d520106e4c8f8ba946b067c06353a961a06df694e8101eb0f94de429c1981ecfed9d42fcf841f14c47bc3f6d52013a60a73fe37c2384780604ee0ab0aa0fdcb88043f72d2012ee2a823e6ac720b8c975a06eb25d681178b4c973a04036e15010620633aa3340642e001e90dc4ef41fc280fdc1ccdd48c5bf539c29136054672e90ba875805ab0eb212a58e810fda84804036d3b9381bc1ec1f0fccdc48b4f51dc1df0ddcf95806a45d6a58e81156881adaa821d4ca0122f87a965a042ea1d20100da0ed01d81dcfb81a8db08a0a3c1e8df82a5d52017a222d0ba854805da5dd4dc0a6f24664bc336a3996c10fda728043f6a1e0172a961a061ea58a816a501dccd80eb01881b81bcf98d908803f69520119d89db8da4edca6eb43f1dba5b8d29c9c5cea58a810ba7548043f69ce01da7e65b04076d33a3a60680693b270cf8543a009762304de429426e34a126b13b07700ce0e91a0a46fc00dba8504dbcddc194198ef58f4394ebccec2a5952014320fdc658053e41ecdf583631f54ab0670fdcb580476686626603eeba5c63b06d725ce810700ba540807a5cc86412f20b87328049f4076132e37a40cc9c75290caa5868107936d37b3a529ae56ec025d80c1eda531904700ba534042e94ca010ba3208054c9d82c1 (cond (Nat.blt j 9) 0x5d314cd6ed195dcc372e1201672843b62b045223a8b954a0436a10e01185e50858752961b041a0063ba8b654a043ea10e010a8430804680ff01a0047f47d0fecba80407a936f0fec97805fd0a5de81b1c200ff4376dba8752904be0e52000fefb194864166c26a1ed96c124b3ff002a1cc2013ad009621704bc8d76600fd402e1d4c100ec65306e1f196c10fecb88053ccfdf2df996c11ea7360dcba8804372dd20187b954a06a1ee56c1634743b62b044b007d0620160236344ace01fe90d5e009873005233e6b476876a7720db8738041b002e1cc810b8730805037b4e543d6232e1839652a04186f7342be40d3e800dba840436e9520100ba8730460fdb738043a28edd4a811bf157d44d48ac3725d2010ff743962b0404283bc1d2f0ae1cb1cf1d984d0dfe6521904e1b93c02ea1441206d90ea14a8120b2404247e93b8009861304cb5a8c036e61014b62b2726852961b050b4280d06c5eb0ba8738046c86da8ee14a810ff0dcba38042e836e90e01dbfec8a06eb215281c87e65b046a83721ce0100eb0fe02e83f72ce010bd0ba5214230ad3af0f10763f30ae6c03f7290120be90ea586815bf17f17bbac954a042e90ca010ba4308058c0e81c914aa58681b3ca52a0403a33ef2c2c42c90a5aa44c4fec294e9c1b91fc1bd59c3a4fac298ec528d3e4d0fdcb7804d6e06be6ba6b8266 0x4186d7654bd0dcb838058b8029d80c112f1a24736ed1712ab0b200ba544044c1d80183a3b412316d13b0f87548050e1d4a814ec4ee0a40660760018e62bf00a954205bf1bf819256029c0260c8c14b562d7210095213057981f836ea1e010ee1e2832961b0566ee87a954a044e90941837060c52a610ea4ac100874360429a0e9d4a81ba7c65b0436e9ce010dba7480402a5cc01743a62b041b917929e9cf18ac1d8eca7a05183dba2a0430f2bac654a043e91ac188180000a94300509d0e584281ba2c61b05c00f6e883a962a057dcfadbb56b418712290ec97480436e55201743961b05ba01b4a93f19486416b12e30db654804af81a4361d0e011f522f0feda88043fb60e01da9ec6b060f6a4a810da943805ac10a00006521305aeb2e10c641008432204db1e063bc02e1510100652150403fb1941fec62190450aeb83c62b040210c0812640db8308040fec651904726f42d677fec610907b27d96c1952c61b0469953404a106f1e706246e32952810654ae3195281269673488bca00ba83204372a0e010fdb838051e36ffb2a810018690704700716c182e0c9754805cec284eb4e9dee5f850ed7074739651a058174008754604b43b4775390650dba8380436ea1201061fa10e586c10db843806e325d281b8c954a041cc21d0c20142857b254864123983a952a04042b37b7ab7b507a)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x10bb07f0149499c7b0773700193363223347856223e094909b07acc89cd80064c9723247756123d12e32f6314f95351b90fa066b4186776b46f085dc7a85bdcd5ccc5e0bd5b0720628c187f3fd13926d1680bf00192f064c5623147656023c12d32eba8c65b072ea0ca414f65321b60f7066a818647681664727e816846c7ac4a6101bc18a606280590fe85b04d81f05d49a9cc9cc325f996c12f10bb0dc97380438c016e4f3065bd500a8730049b81c44f81c0bb90e9d4281170167001927064a554f052c22946e1b00f106690183e762066cc5811b1f887d8c066a0d214e0b234063b95b15811884cc9420362bac983a053e402a1c8812350dba3280436e9ca014b04287a400a4322041a50e9d468100312c0a965280419614f20bb015ad5941cc18a10ba0018ff063f418eb5382c19a91364627b81ec008532204197d0065425053914807f51886903941978060c9cd94b0032ea14122743510a77d561009651704a4a613320c6e8229061b2e1f152c13e51210048ccc837260e012262f543f437510a07b1944241014b818e17a263e63c6383fe4ac061d84b436e60e011ac06490032594c17746725f200ec655051f5ee4196f6bf7a5fec51090418262fc832951b043b5ca42a590e010618018bb190c6413b90a80f54fdb87c64b047ec04b90e02e5062f018e806c7255eb4ef2070a607e 0x1061cc00b05ba068d612594e812622b6532610b053e01e9f887e01920074320804181daf2e1486410db8748042a1482011a16f2527610a042a1d4a010019a25bb06b4905b12a24bf4e73b92ad0764308052e82d0e9aea3192c10a94308045ac4ec19bb2cab402a1d08166b5e30074313053903911992e018ba2a1132e90c64107a0fdba48043804985bdbd019c69419605b00a4016cc6667463062dd6fc6dc737716e0a5439652a04c9d442810a432080405af0db9848056e819ff1ba23f1b22a1bac984a04dc40063d1590a91781ad86e16984fc6ec4beeb66128101a119c02063c9ab9589ad12a06d88a46e5dd02a4cc800c1960065b098c4a836ea16010ae7680c0067ac1b418a37a700196b595c019f766c0098653040219518108643080588c1f4dbd20688c014c84410629818a20628018e066214700a9750047bc36e9d6014accba76190400096540050c52cddf400a954080402a550010a216d121ba5c62b0420b61716a97791f84ff018e802a5d0010db9748042918ab2e9d4a41061bc29d4420176c0e106480716bec97519040064e41979094f02e44b5dc9dc0cc82b1a888e51d81e51f81e818b01e00f91210a207d0a007e00193853b4ff06423847547d1bf120066cc186d418dc4b0cc4606d00ca970040325d5410c8a43c019760f807a0767730f707b0629c2af6ffb268107b) (cond (Nat.blt j 13) 0x45c470bf177060a9bd85d4192c064e0021d4901060e45c61f6d968136601d37317a069e460ab006542105be02cc5b1bd8dc06c4dd8036ea0015f95bd060cc18351681b83ef7fd16d42f16e42b3631701720da9748045cf25d0ca4157916d06084dec5c45bc062c067cd836e120066a0e88dc98883e082f31335380659019602fe1419e9061c1b918f92f12f87f419303c7e81832da8ec6b047b9fe45a50ac6f05a8c806f8cfdd0e582c15a64930b5374a3d972a05ffc0628067bcbbd4d0be8db8da977ea6857e006690df82a58420106a9418754b9287947d47a9fd4a99db54d4bf001d0c0810f4061c818703aa3a232a34e80c88b30062544dacd9d47e75c3c4032e15417bc16d00ba85705bed7e43dc197f379061ddccc22a25a17f11b60bb640061a9da1ba1b069d94c019280095215043e401d840012f5064e019345264b800741060436a1ce011bc1ec0074300043ac18690619ce84de4c84437787db54a04be03b61ce0101b801a3e063d9fe83fb662010feda380765bb16c1a3d962a0405f5069982941b0384032ea0c10ad6818687246fe6fc00db982047c819836e6160100dc98605ecc372152010db854804032a15c1cb8531905e9c2dc710682ea3152c100a854605dfc28c3840183209a495206dfaa10e58ac10019bf72e0618818760002a10c01843951b042066f1cac183f (cond (Nat.blt j 14) 0x15b9061bc18730638dc94182100a9644053e02a50ca01701aba0b843280491ec0b843413a07420da41f0ab96b8ac03690ca012ef1a046342933b1a787a964a0421d0ca011bc12abac974a058b8f804e06fc4c76bb252811f0943c61b04006ae018297c19b1062e540a843280402a19101068f018675ad7f54ed0af131084320804186800a9654041ab266106ba018eb7a10b6066fc2a54ca0126917c7f8cba531904032e95412bf00db95404af436d4ca0100a753304029d4c41b5ca73a043c0032e9dc10f0cb75319055e4036dd4010db754804ae40365d4c100db97604057c7e43052ae107a82ea0ca01066be0ea58681770001a2c0084313048065e818a2060c01832069fc010c844163912fcba8319043e86a8cb8308ca47949b95b8cd09c02d0ff02e0066106ac818b576b0a02600702f60608c1d41cc066006ac4e98e8836e10a010b206e842961b041820062c81c01f41c8bcc063d06ab81a4e8cdfcdf42c01b1ffc1bc41e0079062c5db41d8025944812ed2bb0065311055c418297b7060eca841cc6f58c449c1bc4941e81edf941f5dbc7f959ccb4006637a3c2d06edc8021742b9060e95c00068806881aa1382cca7210bc6230653791ba83a972a044f8df8a37a7682ff5642a6203610c2010818253f73f913f0e21be1740019fd2fd5622a46fc3780ec6548050d46f00361d101 0x10db6538048ed0b08e404391e92691671aa5fb25cc64100183506a84bb068c18331a04371a8267001abb06506091ab1d6ea27606bcc9dc1f5af82e01a2a06213f0073211048c18221cba72190402a5c9813b85fd00a754004b8c1b6133e5019340ae4b01fc594ca586c12cb981c81a7b0dba428050aa5468142a751a041826751960b06eb254e811ac00a932004ca944281329610a06e97186c1064d8006ab1667d6af7f54c888a1f31f139aec99c1ae426806e3ac5f13330a9067ec7bac653a0437194e0197c653a046902a5cca0132a751a04eb88064c0006a99067721ad4036ea0817ee307edaa0e957a8cb12805a59b87fd0801b2f753961b0402a5d0811ea1e80a75328048f41aba23e06437500a974405807e067c0db43e45d05b48b65d7186c1785f9d640069fdae097e81848d6e9798186237f5e467007c067b802a1d1013a93a200a873405d5b63763a200a8322048e04945dc4a0dd0fdd9dc69c37261201478001a7811f8cac56f56ddb959ad9f42a5d0e01501ab34b223506281947200a8544046e45a46dc06b0074067981b8c32f7f672a6bc0e95be06b9419f82af123842951b04196b0eb071060ac2a58ca0118954872e1b42c02ea11c10e22c3e41861060d4d431a8db94a076bae52810eda878040063850c9946c147a1a1000190c88121c987001a6c069066ed9bc1ae2))) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x106a901aa2620a83b62b060e590a81434fec642904400974300419da53a5f4839742a041a7367901da0d9ccd81834973c52b04450a43c76b23587dc64a07b7f2e28116b01be0ca859c3b6a0e0100da83206a1ed52c1edfcbaa04a88a8363b25e8101b2f6bb262812fb1666a7a3db92a058c8073b6ef22f262065bd9b42d10cad46c1356f0372d0e0100cb641055d819f0423a8b643a0490da832804025cc881a8db97a0418a801ccc89cd439651a04c8c36e50e010699c196706594ca5946810a94f80db932804b915b7b1bd52c101b84733006df9f85ce5bc51bc1a2706a8d0816ac19e514019485c12ab5ea06c068918f9ca594681068fe8ee5ca8101af41b7a46b3fc735060cc1ab7063dc32ef061a4186b1fb27b06ad4aeaa2d94e816b22bd3f4069b1c901d47e0aacbe4aecb8dad8006bb81b766f10eb068f41e1afc18377393ee30196524193f432961b054981d53d13d802a50c8126a3fa3296fb2390683bf1819436e5ce01636466061907d89d81ab00054103046d86f821d04201ec9741904006b9cf9d0c9d86c1064f53fc021d0d01066d8ef89f421cc82016a7065e47bc523c26043123e001ae306d060b01b6d0e0068c85edb98f8d8a0da8aadad01a859d8a88e43bc195bc89f9f3b606bec9fc2949060f01aa82f32061a7061c1c0075320045af194c8641065d87b3f1944241 0x106ae01ae87302a5066e8bc819aa0eb654804bc803fad9414e6fe65109046e46eb65f996c11a801d8c1b62070804062a428cbac1931065f42a4dd4187b23a0d986ea1cca41666066b819b206ad018745ae62c61cd9701d841b3d7ad06d801879061ec29da06cc4d881b3706ff8032595c106298280ba0192e2a03ab1ba6c1964065e8dc81bfb37a4c18f2061c9ee8795ae9af81ab21ac06b881ae0299881b01aba0f7068f8700c52150403150541983c51b055ec189ce590a81642c51b04073a063b1ad0280db0198d906846a41a347b427d067f14a92a86b421ac4a2062522274067c001aa87dc54a053f8193601e8c186906f9c1a7f0668c1aa97b106c9cce01b2d1b14782e30704f10862bd0610620642e501cd81a3a368b52c51b065cf146c1a83b52b05c00186406f881a7a065f818e4068b1eb09d419f4a96dc5b043b6a5e0174690af869a0f658a810018662253f957a739652a04437146d065ec1a75721060d5d254c2810a8740804046b2fd008743004189c8cc8c197b326001a01b6f064e0196206e06f8c1be54670818ba2662e63f35745f20726fe32907307806ae018a273c1ff0710744342f101c9ddcc1b232690649d59419c99c032d95c1064a81b0ce01a206a006fd01bf2ec65209041bb5069b419717de85dfcc98af9de49a3fb14864100cb62304032d44c163e501aa6) (cond (Nat.blt j 18) 0x10e8068e9ef04b82e5d520101ea81ba906e99fd81c600f03bc0dcba78041a829019e3063bc19ad069e43a488ccc42881b793aa5801d0c8c106cb01a2c0fb501b6a24506ab03e0677e07900da974042d09fcb5109069ced46c1001a285e266e672064d85a407ef06c9ce0ec0689d78498a610c864106a992e4b0bb37c37f31fd059cdb436d90e010716bf0649407ec0e91fa1f4141aa20da73280429cc8201da7ec6b05dccca81a630b66f14b4001b20068816ea9ed94e81141a751600d96438059a29ed90e81069f5ce5906813636b61ee2bb001929068fd985db439c013a461064a007a75b1104c0006dc1f802e81b41b6437506cf02d0ad0efc7b81bc1978070bd2342f4eb8187a7a606af019e01019266ee6f206bd81af40c36a5ce0112e5af065d5606368be4a2ff53352d07d07e0a0321001b3a5b8530201a3c52807f1e601dc5ef42c48c0f0ba061dc1ab9066f47d41a94a4906ee019a1525173070b81b2d1717a306ce47ac19ab0b73a35bd214c4dacdb85feb65290419e206b80187e0a9753804365d4e0152c52a068e07881ec07b977f2ad1e76a33aa06bbc19f16eb5a9063effad946411270d97438054bd49c1a351bf07801ed82a88a42cc187006ac819b61ee0635220feb9880418e72a90098731047881baf065e019a206cb92986dd2a43f90899912e1b899f82d8d9c18f2 (cond (Nat.blt j 19) 0x1973c62b043e50cc3b036dcc201068b81a2c7ae23f5f25e47e23f906ad0ee1cc84844a44a04c49b54d94e578909c9a44809a8006fcdfdc1863072ac4f51981b9e3c1b77a3b652a048cc192a2e506de10a1c06ec81974063f0182a060a01826064b9891db81b3e3f72703362b527137e0098751052bc365d5201839752a041a3f2775311c46e7241b3fa8b754a04fc4fb047bc5b212e06ab98c9d4b186c1001a343a95ae5a606ae89903f403ee3e97e97b97a75af060af2dd4864106aa87c1ca1fd83fc98c006fa5462f0dc654804fa44a01a303eb3e60ef7a4b75c62b050dd84281060987b01aa67f272423f0fb01fa44bcfec180f069cd8ac30659dfe6e5cc86411361240eb001be606f8df9c4b4372e9201ba4321905c069bd8a402a50d8106b80fd8b3e100a8436049068fc1a691ed32407280236b12c066c42d8006f841bf506fcdf881a6a601ae0323069b18b9d801a70064e0197c4f542c4ee130432861b0402e5cc01254842e5d0e013bd0dcb73805fd9d0a586c153b38eb503a132683b742a053d1ec84f81e115bc001bba06edc032d94c12fb007432105206cf5bb41a635fb6253b60b874380449d3e4021d0881438742a0436a10a010fa84280402a10d017eb0087322044894914c01ab006aa036e0ca017a7b7c654a060e5946810db743804019440c1069069b56b43d20edd4681 0x106e891d109918ccc11a40070c01c2d060c529835bf064c419a71774a006906ec5b1740a807870dc918c193b62906df41a6747767d42e3e95a743206f8418791ea42042d4304685727f9ec97219040070b81c2b060bc187b641ce317547e0a607606706ebda26c0658cbf81bb1461075370073b01be147a36f3b7326178501c65067f41a33441a7b72d4734690c4881c21481a73069941a63069d4032e1d4106fa15898a17e84b90bcfb84dd6804f90e15bdf909d5fe01aea76813f2a35f813627f2a000182d061e41c2947817343f0a40733c1a7972b4675cc911c41ce147c07406506eb5826a06584bf0ed41c63068c41bb3065a516f506efd21762a706ebc1881a630698589d7e50b8fb481391664203b90609c1a7d0c4e823e612b544b44d805e610006bd44d6a77196813ff009f4edf67b1968183d952a040069c95909d5c898d90d61f71968113527700d8732044b03fb5ce01278a3d752a068f718a81d7ec65a04ee4006ff81bfb7ff072f01cb316546e0760665c1b7f288f019332ee3a7067b491682f643106536006d9de84192766b0f20f56e90f47f3001bfd061a81bfa7fe06fc01cb216446d075065581b7e248ec19322ed3a6070d01a2206e90193a2036e5d6016e5072e819eb06ebc372552011652f300db97404ced1981b7d42d06133c0699c1a3f06985be50fd4bedcf18ac1))))) (cond (Nat.blt j 30) (cond (Nat.blt j 25) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x4cd43f26120133300fec9706146582c1131062e59cdaad0ee146810db43280400728c1ca5061c8fe98801cb5446e0372e9601069e402ea544100a9546048e46a90b419e5074b0187f5a27e70e51ff0698d2851a09890f802e610014650e6a7b954a0429d0ca013237ba06cf92d9f889d41afa0043216041bf50a64a52e947a521428751a047a07b292e54e81326110a0ca1842812f30b8b8c653a040b83c61b06e17186c10b4328510a040061881c3e071d41c731a84744b1073d82e42a42a01e81be206d27f065d8cc41b14070f019b806588183e5f05754ac06ea1d81ee9ee01aa80b806cb9243b44e06180fe8feca4a246aa87b62b04187906e94afc443c4a73ae183aa10e01a8ecb7a040060f81bac060e2e1718ac143c434435011f8ea421d4820163b435529610a057e8187606bd8abc5100070d41c6c060e55b02801915dcaa1cd41ba947b4a547f4a763963747346846d430daecb8a055e50c0ab51b90dd8a3db72a051a9ffc1badcb186c106bc80070c41835147070bc193506dec1a7b17b4670ac07b733073a52901f01b41bb5060272065a4c910d820c1e11a11c11ad1a55d80070c018340719de1819aa5677ac0aa17a4a30ab07b06c06ed1f064d01b7a17546647442a001c32070bc1c66060cc1be31794a206b06ecc3a3b952a05c1019a85657aa0a8064c82a41e5d37357072e 0x7b7f2de810ed754804006388192e441941832068e0cf41af052d068e81ba2075e82848a01c81aea0748d24d4066b8ec81afc07495eb9506aa81c6c620061247bc1a302a5a8db65a042a150a01549632a041b3d101ab536b36a2eb5e01e785db63a043b61520100da83b61d2014ea1e300192674182a068c095f8641d7706aa81ae43353c8801a344bb068b01b7a073f5e981e565031ea3836a1d20136406abcd94006490ccc1c620feda48043fb69e01a7db95a0499e614c864133fa4d853a04dc00062c95060881a280711f806206ae81cf300ba65104029951810a64328040190c4c1069d81826776068b02c80062b418f9401ab77fd0688cca00326154106ae87c81a264ad067f81a24701ab44be124075a46f36bb256810da8548055b2ea14c6410d853280763b256810fed848043fb61e0100da84204036a1c8187db95a041a245387faba75319042c0369d52012a0dafcb7a040072c53cc187e07385d1e4381aa63d02681b9069c944b00f60b94264774819f4062b89c535b146d3354277f645fb002e5d0814744b0151f81c2d062dc18e552256f188d9fa4ce97ccce44e52b99fd0add4681cbe984a04372d0a01001cac061e41caa421067bd38dfbc1b65606fc3c4d38cc1f9d6b1fc52ad1c89b11a189c1b27072f0906a84a2c98c6d02d10dd0c48062c53f95ae92e1ce816a87e4) (cond (Nat.blt j 23) 0x13204ee00192e060075901b320ed27456006b8019aa070a018a852f2fc066888e836a1ca010ab060f42a41b21d8ec94a049943c51b05bed1b80064a83a5c067f1dd01d90ca0106c8419f5074fc9bd4ec1be906a8c18653b452a26e00cb65104606ae81c22062891acbd9be1bd8dfa1f6d928100d9644042883650ca01d8eb94a041af8001923076a89a41a7d52406f8c3894d4025945015ff7ec76e4e0eda9619041c253702ef6b706a8d9858ecd80365cca0106b8804ee3a706efce90ea8ea40063f8196a3bd076ed006bb01d340bd072a0fa49914c0bcceec254c82013a90043202053af2610c641ba8431904e8bb690c641cb53219041aee069c82a10820137c06ef4036a10014f7849652a041c01a6706d9c895d069dd3f6a1ed4ec1532761b0421d442011498a125d4e81069ec7fc8eb25cc86410018ef0ae071e48d41fc1af7521074c81d307c18018419bb06206adc1c8efc1af97bb060fc1b2906ebc1a69069953c01a617876fd3ed393dc8a040d875480501fc06db0247b06906206b37924b8c0063b42b01c7707023307d06bd41d2e75e7c1801ab5713fcc4f5087542804e06da85901ae4a87b64b04ae6e9d0c641066d8ee81b24009754205bdc1839068fc8883bcbac1a6106ea41da1074b1ed41da61f6068dc3b6a12010eda74806a12d8ec148aecdc49e0b99d76d8e81 (cond (Nat.blt j 24) 0x41ca02f1729510a0488d381dac0065f02b81db206e801e3906da8b896b81c740d953280418a90095322041b6c2b8206a55dcceea36d528106ebc1bb306db41b6577317200b7533055e425d4ca0162d7a557f0db9728042a1c82010649dca50c281062b0193e5330019bf432078c02941b612c4c802a6104136507c33c56106d981c320db9428069f6e528112506d9840097422042a1d0a01068e0a9c0749532a0509d8428146206ba40066d90a41e2707c06ce04a4707188d861254ca81009653304cf8233b1b4537074801a000659c19b3078901c3f06ce41e5706cd402614cc1667061d0ab15e05d558c1b7c622695b97f0025d4cc136552f073fc00659019b0067423673123076068d9eb9c06cf1406dc8aa86f0198cdc7320a8db64a076a3952c1065f97f81b3e00a8746041b77db6fe5b069ed952810019aa0fd3fd0610603310d84328053c8edcec59b01bca8c9d1440253e065c5cdd0d01b734e67a932b00193c4c1b81d722a256e16b00cb751043e8a3293f2062d5392a2e5d28106be8227f4c1c224f86f01676cac8fd80064e41d350f80738c9fc5d0ab3d94c86413e3766ec7f65b04591bb53d8032d84c1743c61b0690ed86c1daec74a04bfc0064c8197e1419002e6150106cfc03615101075981b34075a03bc9d9589df08f01db706d901b6a102b8eed3c018600ac1763b19681 0x41bf730e47c0ef17c3235ef079e802e594415b95673af73c46610028c0678cef41e780ed06ea4c841d77067b4eecba01ca5101cb33b206506eb6a76d96817e873afc65319040066e01a24076d0bf872419ea2e50728819e03ba079d41d743b84771770ea06aa818220b006ec01dee075897a8384656d3ad3ab34decbbc3b8394e981cbc064c9006de2a76dd2813a1107f9f94bf19c50e5d4681461774b75c61b041c710019b40cbe97981bee06d816c5dc81c7c66e36006cf91c00172074f50ec38d0e1f850f4c9800e406f90192a00b9756041b2f0019fc42a42446f16f074e819c3e83ed4f5514e8d0e02c90d51b50f10ea936e4e8106e94c881c290c1d752a5669749320a05ef12940066b419f916c074dd1b10d50c90dcc80bcd6fc1b2f2e60bb7bb0bd0019ac16b0be069f9fd82901ba4069e01de206ec0bc96f81e691bb36d501a81ba0062f0dd80250c88100a954404dccba050e02e376a6fc378066f81d72064932dd0c6415aa567561a8db74a041830fe6531905e9c0067c819a61652ec5b80ad37b0b807606ed0d881dbc074c02bc7f81d6c0660ea872805163fa74b53b0401d0c8816ba32f0ce06d8c18297b107297b14c82412f522877000b9c1933062e41b3d06385688342c729610a04186a063a01b32071901c7a00197f13e074a4b947dc1c3f53e070f418eda8ec65a0418e4))) (cond (Nat.blt j 27) (cond (Nat.blt j 26) 0x13bb069a94845e178654f186c1001e33078853501a204402e988c16e707ad610e98ac1a43b62b059fc192f579ec65329048dc1a205765745ea43a752a041a3d063ddce40078841dfb3419fa38b7a806be81b7000ba653041e3e00b86530418ea063a292d94e814a16f406385d2994e8184a653a041ce1230067e55bd78d2b81a3773372c063c41961075959842075fc192b63d5fc4f901e881972096c81ba04f3077b01a3c3ad015acdf0e8148401c1abe00606afc0201d28007074a40181d2a005074ac0101d2c00307ac00081eb10019e963e32f2245fb1a8075cc3ec60778c1b3f0698419f977706dc5f8402e5d5010097513041bfd060cced51f81961570064d41b750ae3ba5b6438751a057b9bf5bca92e5ce814a24a15232a17f573b37e0019e40778131a30f606ad8182e0bc06ef01dfa06fa01ea106ec8ca97d95287a12ec280522b1020eb5e13b906fe1ec1eb8bc41b0e9c3e97b0ec99e95b51bc1ca4001a2f076fc1de20c422a252512898b81ea00f506ec4688ca4ed96c81e7b00c9613041ca206ce81b3006cb8bbc1cac0fb24becee5c811b46f91b849c1bb80019e1068b41dbd088a1280680c9d7cc1e68116f8ed00067801a2c192dcf451fc3c81df606f905fcc997c81e7d06fe8406ec81cb80cecd508eb8bb0182c3a3068e8bb40064e5bfc1b71011991a118c0066f41a29 0x185dba3a058c1e014f4e001ea20a30a006dbdff41e69076d41cb5070077e41af5064cc1d75781a7f06f942acb77b070cc1981841e67006532305c909064d951d8ca810dc975804456b0fdba5805dc41b3b06ab4295082010fd7a1068b819b8001f41a7906bbc1ab1ec9743904efc1802e5d0a01068ac192d4c007a07706bb01d6c7f4ba4c63b05c064a41a7506eecaec5e9e8cfd41aa7068f5dac21d08201563146433001e64077076241e3d06ba41d69070a402e98cc17f0069c81bb83e14fb25006a918c149e129d4e81063ec42b73be3f16a0075bdcbc1c25613078e5581d258ca816a3ec9753904007207106ed01a6e07880376a1057ec06b902075801a2206881da0a530406800079c01c41c01a6d077fe12a5ce81cba743904029d088106ec1db5fa32e9cc64184a732a04029cc881076bd595509d86c127a0854208043ac19bbba3c61b041cf05f3078b14cd9dceac0079981993b01ab90097633041ba87657e006989dc1cb402a1d50113f42873218197f063bdda0a670007632205cf3b18c86413661318ec1074f2eb26168172d001ab2074c9ee81d2e067b9cd82a15020106fbffb18c641063c01e225290dc9858041a71001e3b06ab818f006890036e90811714e00dba408041b7c7397b4068d818e473d66500a540205cc5ac951d84281a5b973a041a31074c43694ca01) (cond (Nat.blt j 28) 0x16e87ba6335677b86310609d6fc029d4d01465076e97981a267e37ef7e4003b83ac3a0197b07bd01979077adedc30639c1ef642247676e7ab74a961a042a1db87f97918c01c96e9f802c1edc1db82207b506890f996f1fb5f85f88006ae5db1db41b2306085ed818b77b4001ee707ad439c1ab40e5729063801bb4061881eae077e81cfa0b5078f81b3a076e81c7a073070a9f9c1ae469dfd1cdd9819740a607000ba54004372d5201401f37065e8196e1e00637f806be8806cd81abc076d01ee107afc1a2007ad5fa5ff8e7be06bd81ae0060a29325ce8100fec9505fc9cf7f98c86410feca4804372952017a5ca5e63b04007af9fc41af37be07cc06e4196b00ba75405de82e950a017a1069bc1a6b72f768281dbb076d42e9c82012a16a58e817b377606ad7b25c8241badc98a041f61525cac173f002d01aa37c02ea10016792f87277e006aeae1f18ec107ab81ae3725076959bdfd5cea586817e606aa81b785a67640ba732805d6a586817aa328751a06e325ce812ec002b41e7c0af0629c1b7b060a41e75077841ce107c078941b21076841c61681b6307b90193f06fc41a7f06a84d3159c19375f3008754005bfc21d502011ae1ac00dba74057c81ab047a74a953a053d4fd5cb51cd09c1da9069bd474a632a041a1d92e1718ec1b75c63b05acda9363b2de81566067dc6dd52584281 (cond (Nat.blt j 29) 0x419b7141e7753222d081e3717d063ecaed285ee5cac6d8183a06b9c1a71001f35060d48c0352a16d8ec14b1078cc006084984182006be0006dac1aff13007be41ba5078941ce50dcb8580419b200b98520418ab0f46b506bec1bfd0798c1d631240fe07a9c1c7306cb4ce04e418292ad066bdcbe92d8ca81a4b732a041b4196900e65350692e4ca81063c4ac51de92d4ca81201e2c078a81e26066eaa16e4ec10ed26e2e00eda5480697718e81101867a87b63b041df8464b73c61b051e41daf001830060a41ab406980012506ddc19b5061fc1b210719dfc5fc8214c8201a8b975a051d51fdab9e96d4f186c16f6063d88d801211200fe06fb4187b07b9c1e33074cc3b81e7706bf41eaf06dcc19b1077cc1ae90718c18f9681f2a066bc1e217ed65706bcd56bb72b7f384a953a042c42b15e8186446a009531305fdd98dbe85941d4c8201263072a01b1991be83841aec0a6469241dee157e21f6e8e8100a53220499138363b29681726065a400fa06db019aa061d01c3c1028dd2a4ca81291ac0294c4c16a30b1003d41bab07cb03061c41c39069a4a0b06a2003d83cc3d03d41baa07cac1f918402a5088106d9c19a506af41c37068bc029cc4c10d87328061f6e9681d87e65b04ae5eac8e1d294ca8184dba3a041e02a10a584281075d8007bd81ded7b9063a41a2507be01afb5f15bd56f 0x106db85e8186a06f901a22ecb8419041b7700ecb850402e1d00100ba87104c2e376d06aa01e3a06bfb2df98ec11252632018b5062c418af0dc874805eed3c6df724e81566ec93219041eaa781cf00819f87a9079a8183506c1ee0002e1d5010630b8540804007d941c32063801f2c079e01d7813307af01bb81213029019f40e67b7001f6406cc45881c31062fc1f2b079dc1d7713813207aec1ca706d841f7606536c16d060f419e96a406edc1e37073dcb8419e376306191ba44a0e2c19f323f181e63442f42067dc49d6bc1801b69771001f6316406cc058418be6e8072981b6036b16c060f019e86a307ca81bb6078d81cf62e0067881ef2067d03fc186307dac1dfc7ea101b680b8742804ae01a7d06bcc39838c3e82841ea3065fe92e0ca81001f3e16116006ecc1e33062ec491eb819f10728dddd6ecdf54ec2b450e406b9c62e96ec001f3d13f13d06ec81e32062e848deb41ca277606cf12f001d4c4c1741a79060b0ad0182b0085313041b62077d8de94e1521cca812e50e06e8428610a04013b1380709c18b507c841e6d075b44a01eb106eb419eb06cdc1c7d078ec2e5d4e011a007d8418fe06098afa92e14e814a30648deed6cdcd0013813706c901b70135062c9af01c2407bf81e6a075a84ac4941eae071e81b3433f160060c01baa078a81cea73623f067a1bec700b9842047)))) (cond (Nat.blt j 35) (cond (Nat.blt j 32) (cond (Nat.blt j 31) 0x41fec079bc02195081061941eae07ab05b0fc01b7206df81a3c1372a9062e04ec193a4f22f1062801e801ad06f95fb81b791aa1a007dcc1bff079fc1d3f068f41ba9073bc1fbe0ad3b4329068ac1a5de81f2906f84307ed01f45c402e5d48107b063b8706ec81a8c841ae6079e01b3c06012f067006a86a01b7707ef05f82ac19dde01c77064941f7107af41dbd17807c841ced06e9cec86cc18a306ff41e7d074f5ea4ac8fbc1a3d65db88068e4025d4c41075070b0a8212dcca81085942905ac006dd01f6e06fe81e7a074e81cea0a1079e3b2dcc6410dcb7580418e400b975004ba14841c41ea30069068c1b70073985dc1c70063f81f6a07ad81db617107be81fb50a40607717670c1bf6079d81d367a22ab3e8a74b63b04ea8406095ddc01a14ec061b612e54e810659c006db06805f41ea006fc81a3000dcb84054762071ac18f907d941eb1076c45b01ef5073841b7b1a7061dc1e71074c4acc7f818a206ae41e6d06cbc2d09d612d8ca81142f079321f98ec10658f6bfb228132015398197284b532a046001b6606ec9eec1cbc73d06457507ae81ef60719818f407d801eac076b059c1ef00638018bcdafcb8a043f69d201a7dc93a04196d3bb2d4c64184b932a041a802e54d81060fc1938005cc5d85c01b3f7b407bbc1ba70a84108041c3e063b01f3807a901da413f07ba01cb4 0x101ea43faa12010ba06ff3a9ff1ac13324e6d8ea75a04ccc01ea07a84c841975064dc18ff17c2fb2f02faa8db75a0418b7007a41c211e807fe9967463f072ec1efd078858e41f3f528071fc1ee923f063d07f419e700b9755057cc1da25ab26c5aa1fb07cb0af9d8c1934078a15d5d84006ffc1fb21e71e60a0c81a7747407fe1767263d62e3b76aa069ece07b9c18f21fb07ea41fa120bb8700a874004be92a0407cf149499c507680bb2a36e56814e1062cb2614c641001bfb1e21e307fd1366e6397f3073d41dfb73706e8c1d7d4a4001ee2263560075f0be80453981bef7b532a2e62e04ba0659cca001e006fe01bac1bf07fc5066b63607b807d018eb069c189c1f607be77a060f81d28072c0193c064b8fc018ac63007c901f364ff84a532a0418610e853280568ba3ee968187eba5a043fa1d201001bf206e986e42825299f459cea81a6e4ef621069b01feb665630301f3a069a1106390ae44b81a344bf2fd19ee1dd01838074881caa3ea53662a07bf81eb807cc05e3f18c8641064fcba6176e4e812e7077f8192484a932a05cc01d6173206ccc36a55201006d028200698c18bf07eb802ea1d412bb0a0a75b63b04183207ac4c8369ff1ac11e6001fa41b107f886981f77071f41c2306eb4192b07b8c1ea3069841de30758c6900194c5c117d07c984071e018bb074a1ae803194d41) (cond (Nat.blt j 33) 0x4183206681eb5ebe136a4e810da9428041dbc06ec80071a428ed0a16780a1f01ae307ee425fd157fc1a1a33e008c01ce62a60075322041a2d0a97428056981bbe076e8022c06fe41fb55f90ef5fb076e56008542205190ccc6f4182a070b800718c8b88ad9c8287606af4507cac1f2907c9c1bef06ae41aa507baccb02a550a013370d8542804606af41da90653383f9065d41cbf7a2380226228071808ac89c8901e19bc287306ae82150420106adc1aa30a0e1ac99f41cb10790a0e8f1b01bf061073e41f3b078fd9dc1f7d7c1cab381f2507c84a07af419b1062b4d06aa50754c32b07b1950641fc65419041f68079a019a4065d8377d00eda8404196f333332008841cf407cd81e3a67207de01faaa84dc3b058064dc02a150011e2062b81baea5db73a041dab289007f87f41cf007cc81e3666e07dd01cb40a1a435a63612f4064ea1258ca81066846ec006fa07e028671620e87fa06ff989c18a27770076540041ce3007e07e81c321f71f906f98286506aa868d407e981a760a942080510670a0a81a5a919bc1ceb07cb41e3166907dbd4e01bf70758c1fa166006aac6c41ca30a0b01f79064917942ec8b41979065f579c1da5065ad1f71d508641065a01f3c849732a072dcc8641a4db73a06136dce812b6badd681064bc6f8cd8c9d4e9d8681a8eb75a0431a2a84b73b041bf27ee (cond (Nat.blt j 34) 0x41fe90075402041b76564001cb90f1691c418b80a0841fe907d841d6700c6545041d680a1802862601e3407dd01c38074810642c31b041c3b2372220754208041d600db875804b00ba877041cfa074f036a1d6010a87508055d9d65082810eda758041eb82f5a5db94a0429d082010feda58041eb7077dfb7f2628106ac8e980070fc9b81871724073ae16a59281009b01c3d078941f650e12e84610a9642805d6590a8106d9c20739cb9c186d073b400be0a1fc01d48081729540a041d2a0709836e54a0100965220404428e907efc1eb3081f3b401dfb00283f26826726b07281000b7637042ddab9bc9ab41fef074e41ce10719c1c65073f41f7b07cec1e7f077ec1df96b706be497be07ef4184a06307ac41c819eb06b4eb07eacd307fc2071a43009981cfc656f81bf6077c804623320d97428041df206fd002620a0ac1c7b2c02d94d815290a1cc2c9bb5ae1aa5aa0196d0065313043b3f2d4c641077d81df4077c81af20db652805ed803194941075d01fb457d0063211041ea71fa06107e87195086411f40c19e0353803f803fb2d010779d6ccca01c3d438008e81aea0aa42a6fd06bb879ccec5661001c7123723923b070948e0286c0a1a82a5b91abc28a406ad41ae948010c8001c65320904d065889ac19b71c1c51b4ad8361d0a0153b066f11b83b610a01062cccf2136d8e81 0x41ff60e80a4d41bc19436e54e0118e9018f7067b8ee10dc1ae906aec18ff4b84344390fed74804d513bcb9418a74440051716367e40770a4c81b01893a5ca11b01f3107aec4063d4e80e8819ec2310cd87db93a0519c1a23078e819f80a6900071e41be30708ccf81fa7776001d05b8287e064062e01af670007316d0087402056f86621063c119c36a1020106107ad41af364064195f7036e5020107cc4282d072dc1deb0095402053a01db606eb09b01dd18c361d020100bcccd002f484db93a0402f212000bbe93718e8100bbc2f402eca4d753a0402ea27500ba81b3800bae5d318ec100ba03e802e73ef00b9aa12d4ec100b909d802e30658802e21e400b881b7200b80ef402bf73600af9cbc02be06f8002bd075cc02ba077a800729c18b9001cf253e001cf1066d00072910d00073bdbf80073b9d8402b80af001cec063ac0073adbe400a1e8032d95410028784e300aa9dac00a1d8032d8cc10028ab26700aac3ec1cc1a4191db8b071bc207df41b3b078f48d01822238077841ef50a0840071d8a0fa06347a0720a3c428bb078f81db207df81ffc07bc03081d28062a01d2206584192d071887f800710a3c01db107fec1eef06dec1fbd07b843e41891e49754932b041e3c76b0a2e419b206dc01fe4140259508106afdfecc995a41ee3749652a05d2548281070fc0542631b041c3b))) (cond (Nat.blt j 37) (cond (Nat.blt j 36) 0x4c88a9aa1758ec1062e818b8006b819428b4061842a01bf007d0a2f94c14b8182106fc9cb092b2069a10f598d28433e61c283c07488a90b9cbac1fa806ee08a829018f8074c01ea656e0a288246e1a746d07e906a01ba207ba0bf06981cba06aa86a418b7062e402b706b8cad8bec01ac0a606fb94b01bf0069999851fd0ed9c5ffc2c8296d0a707d0a2e819be008753404ae81a263f007e9436a56437254e01741b2006bc81cc182a17a43f4a30649d8ccbe018e64a107063400296a1a90a407a2b807e8c28c1beb47c0af0a2e41fe5079fc1e7d0dec018f343e4a2675060a50d81926632079dd2818cc00a50777b20a2e1c90f81ad13dc1ef2079f81e7c062b0ac91981fa20818f243d4a1060f11fd8c40074070079fc1f401a67f90a0a03e81d42b01be40a0d9a59207bc018aa6fc21bf430fec65804d001be20d75328041c904650a0cc28250a91a307d0a0073f424644948042f606e8c0079d83cc19fed8ecb5a051d804fd245001b8c0a517f07c7a9064a81b2b0a5801e81c028211a0c953219059e00254c8c107ee41e73079c41f7356d064a50f98079acc463d7ec95a058a035d4420143fba875190419ad070079c8007f1790767a3064901cc293a064941e6f067d419f616543d066b018f9001cf20799b5fb2d681749610a0489418b1001903c00361d08107a17407177e063fc1bb2 0x41a6c4e51bb4a44e86784e6003adfa03a092f63604e1533367073e89d4282a064a41a6a072882878a5db93a040203883c9f06dd829a7075e87b028c28f20e6070b83c43a832fc07f98207ca0286c074a9d33e268007ac3a5e075e43c41b751c206bfc3843901ee50a20a3c43982ed1d429a60a48c3941c2d0f00a6fc54ab0c00a4b81a2057306c901afc0a0c1ee99cc006be4292d0bf0ef1e90e42f933007f8c28bd0b21a31a40a7493801a66672a8dc65a051f4006bdc3b479c3841afd4354762a51d2f0688d82a16dcec106fb828224b9069881ab20a1c09b45e00601ebf1e507c0a3ac3803ac1b6f0b546f0a68028fd0e20bf0709defc3a81d77067ecbd4cb028b93c0318c8c13321bc07ee01af806b981bb40bb06b90800d8756043b61d6010d8540804036150814b506a901cfe3390fed548041efb07fedb9c1a3b17a0a19757adce81006f42e82dc1bff7b707adc2e038c1b670ad4671ccac1aed1b507edc1d6f067cc29780a3d41af347d141ef90a0f41cfb87db63a040215008106adc3b610201140075ac2fc6e428e96e10a51740648e176dce81060e01a35001d690bd1b70a39c1bad0a3064841837061ac1a342bf002d1e981fb00aa075a1dc42c01bf80b300db842041d81c428fc07eafb58c864184d932a04232106ea41dc1fcab8006b900365cd0107bb42831073bc021d4d81) (cond (Nat.blt j 38) 0x1075ac4b402200c1f640a2901e2a5a0078901e260a7e43f429300a3e02870075a05801d6c36833313313e079c81e2e13413613700a8752041e2b5640749c4dc4e01cbf07fbd0b04e44e84ec1ff16a307cc53841bed004907f83e03f028a00718090b53429244bb1a33661c2936076b81dac0f206ea029b936a182074f8507ce80187f43dc1c3f0f920c0054216046852e42a2a0f97f60ff0e10664280f20095420043901fe75e31e7001f3a06cd97883981dac06cd03c019770a180388db5a8c6d5fa91dc1b2c003dd09c5f05990941dab0be065d81f3936c06ccc1b2b0a0fdfa5a8800a1e87e030af0a3f85b070e7578070f12a401d50881070d45c828a70a70039428780fc1f60f10a4903e169c18fa57707cd81bf00a2882a420a3f03a01fbe0a2e81e78079e818696681e40028770fb5a607cd47d43dc18f906fbc2a0196e06ecd085ea429e2081b7f0c1a2b0769c00a1d85a028a00e31f45740619d0b01a42a029028000f91f30ee07bb41da30e706df419704210e347d4273f64796ad4230748c1ca7064b801f20ec070d028740f80ed0a90a3e0194292c0a4a81eec076881da00e606df03891f0e0e8065bc1d7a1cd943d42dc1be80bb3fe10025d5001063d41beb4253f44776ab542610b041d2007290192b003943c82e03a01bfd065b03a8cd828e34231a906fa46a818f306fbc24e4 (cond (Nat.blt j 39) 0x41d34078c01e32444d418ad06207dd81d321f40a4b8007b9c4b0293f0a0cc907d9c1d331dc94bdc28b90a2bc1e2f078c4a401f7d0a5a44b56ec36dcca011049419a24ed531077d9b854bc19b5d8eb97a04d841ba3b73c51b0418f5001ee31280a4ec282f078ac1e2f066c44ac1e250fe4ea52e6be52c06dadaffb18c82410fa010079d428a707b8449829394b810a07ddd2f21ea58e81128078b0007cfc1ebf1240a4dc1d2b0789c1e290a1842204b04b9fadb981b6d0fa12507dc590709c1d6d1eb4b700b3c4b4707dd03fc183a12b06ba93d1d8818626a243f071b828e007df828a41210a1801f3e07af81e28060c41d6c0a29848d2d829361e4074a8282a1ea06b8c1d200a2b85ec5321906e1f14ec1066e95cc18ed4e4a7db93a041c2f073a418a0074dc02c1b7806dd81af8a7db63a0538400c61091428ae0a2b02a2707b901e3476db93a041e6b07ddc292b061f01a7006fc41d7d07ffc1e31362072ac3fc4d028ed078dc1ff707fc41ae30a3d41ca10040a1c800c28770020a7cc0101e7f0031230021240029e32221429fb07d981eba0a2982924078b01ff85a20c4ac2078c03e01e2a069a41a35075a8c980221101f650a2941e2b5a10a7e81eb90a48c1ff7084a829e20fc0f2171075d41ca30a3941fe9061d02931063bc1abb12e065e81c7912306fa529c28ed064959cd2a41fed 0x400c4302e5cca0100320b066c400c70758c00c28e80030a5b400c7072b00104e001818c1ea000506207db40101841eee004077b400c1e340020a6d4075865c13613c139541fa212d104bc1fac00b6535041ef9079f41e7b23e0a9f028ed076c42961071ecdd828374e837a731069cc1def074066ebfb194e4101831207dfc4d81ee9079f44b828af0a585380212f0dbc1dd87bc1e356231311250080a2e81f6807ba04b42960))))))

theorem ok : empty (outer blk 40 700 41 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_case4Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H4]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 40 700 41 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v19 : CC8.value h 19 = h 0 1 3 := CC8.value_turn h 0 1 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v837 : CC8.value h 837 = h 3 4 5 := CC8.value_turn h 3 4 5
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2492 : CC8.value h 2492 = h 9 11 12 := CC8.value_turn h 9 11 12
    have v2493 : CC8.value h 2493 = h 9 11 13 := CC8.value_turn h 9 11 13
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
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
        exists_eq_left, v19]
      cases h 0 1 3 <;> cases h 0 1 2 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18]
      cases h 0 1 3 <;> cases h 0 1 2 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v837, v2493]
      cases h 3 4 5 <;> cases h 9 11 13 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v837]
      cases h 3 4 5 <;> decide
    · revert c9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475]
      cases h 9 10 11 <;> decide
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


theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 :=
  OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.main OMACombCase1.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_case1Proof OMACombCase2.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_case2Proof OMACombCase3.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_case3Proof OMACombCase4.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_case4Proof
