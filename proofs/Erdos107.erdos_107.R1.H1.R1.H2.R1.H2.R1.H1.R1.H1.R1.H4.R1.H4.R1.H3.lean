import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-! Split the case by a decision list of fixed values: part i assumes that the first i - 1 listed
conditions fail and the i-th holds; the last part assumes that all of them fail. -/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1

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
  ¬ (h 0 1 3 = true) →
  h 1 2 4 = true →
  h 1 2 3 = true ∧ h 9 10 11 = true →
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
  ¬ (h 0 1 3 = true) →
  h 1 2 4 = true →
  ¬ (h 1 2 3 = true ∧ h 9 10 11 = true) →
  h 1 2 3 = true →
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
  ¬ (h 0 1 3 = true) →
  h 1 2 4 = true →
  ¬ (h 1 2 3 = true ∧ h 9 10 11 = true) →
  ¬ (h 1 2 3 = true) →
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
  ∀ h : C, packet h → h 6 7 8 = false → h 7 8 9 = false →
  h 5 6 7 = true → h 8 9 10 = true →
  ¬ (h 12 13 14 = true ∧ h 10 11 12 = true) →
  ¬ (h 12 13 14 = true) →
  ¬ (h 6 9 11 = true) →
  ¬ (h 9 11 12 = true ∧ h 2 3 4 = true) →
  ¬ (h 9 11 12 = true) →
  ¬ (h 11 13 14 = true) →
  ¬ (h 0 1 3 = true ∧ h 0 1 2 = true) →
  ¬ (h 0 1 3 = true) →
  h 1 2 4 = true →
  ¬ (h 1 2 3 = true ∧ h 9 10 11 = true) →
  ¬ (h 1 2 3 = true) →
  ¬ (h 9 11 13 = true) →
  cupCap6 h

theorem main :
    H1 → H2 → H3 → H4 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.H3 := by
  intro p1 p2 p3 p4 g
  dsimp only
  intro hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 d8 d9
  by_cases c0 : g 1 2 3 = true ∧ g 9 10 11 = true
  · exact p1 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 d8 d9 c0
  by_cases c1 : g 1 2 3 = true
  · exact p2 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 d8 d9 c0 c1
  by_cases c2 : g 9 11 13 = true
  · exact p3 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 d8 d9 c0 c1 c2
  exact p4 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 d8 d9 c0 c1 c2

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1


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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,false)],[(3038,false)],[(19,false),(18,false)],[(19,false)],[(292,true)],[(291,true)],[(2475,true)]]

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
  (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x7fa994a41fea620905397a653a050c5882c1531620b0612e98e8185ba64a0616e98e8187ba65a044e0210c86010e008753180550dd8ac1a9753290438002372332381fc1ec22d22c221ecb9639046ebb2e596414fb2e5da410e816000b8731061ee98e81ecba62904e0e01a20943218042b65d298ec1ecb9439042e5d060100b974004372dd201cb7e63b07f98c82410a80854108042fc2c25d698ec10e10e2cb7e65b07f994ca41008808945807e87abb2e58a4112f0b1fe64329058cb9e64b061eea528187b943a0650e98ac1007fc7d079ee1f29ac1cb8763904f00dca65041d8c8601973a62b045f85803c001ec1ea1f31e11a81f71e81a61be1ee1330fb17817917a0fadb9ea6b045e83bc3e03a43a83f83ac3b100ed0f0343faa6201dbea98a07fa98ca410fdb838043f6e12010b3b8ca63a06e325d2810f8b87c64b07b7298a41974a62b0421d08601006fc6f47985e46c45ec7846d06d43b02f42f83c85ac5b04a83b81944c8312cea97329043cc3c801e81791af1b91bd1bb1e41bf1ae1b217f17d1771ea1a11b11241e91b316916a0eb0e10ea0bb0bc0f00bd0be0bf0e2edc97690449e0c6582c1742a44a81883a81c83f72d2010b9731804496d325ce81b5c973a06e325ce810b43218042d4c86010db8318042e0c8601843962b0614e58ac1edb8769060e594a813f99484241242d821508601101ec3af99508241317420a04017f0b87438041990c5d82c10b843180401ac13f1b016517b0f01cc202e1486012614a582c11cc5d48281ea975290401a71ab13a1760eb009760304607a282e14c6010b97538054c5d82c1006984dc5b45dc5ec5e46885f469c4ec5b04d45c049c4a04a44a82a01e41e82b81ec1f01f44b01a43a839bb6e5da410a9641f42c419c1982d924d4854963b04f741960b0505cc82810a90c1caa5f996c1289600000002f045a44b8039d9401e653209058085321807aa5d4e41edb8539042e5d52010b85418079d5042410049c4f459c5a45c85b45ac5dc5804945844b43f72d6010f60f70f80f907706806907d06a06b06c0fb0b90a107906d582e1d0a01007432104150c8601b54c63b0402e1d0810fdb7480402e1d10107b461e594e810720b54108042e104201547321a042e1d5201875963b0402dd4d01075321806df2a5681db7e65b07aa54ca41e653109061254c681003c449c4c44d44f05844a84dc1f04ac4cc3d43bc3843882901b01b419038c3901893501a155970e6603f6e1e0106206aedb96590418e1e5952810710ac0750aeb7ca94a07aa50ca41b7c943a07b7250a41dc9e64b042e508601859421a07990c424106f00b9846046e654329066150ca41db8e65b0402e15101001ac3803d84803e44984904884ac2f84c02c02c41cdb4c2c82cd10fda9880403f7290154032a60810fdc98804037259410b0b87c63b04c096421807b7190a410754318042150c601875964b06e17192c10b87518042e144201517320a0400f40f20fb0ff0e50ea0f60b00ad0b21206c3a42b828028428828fb6e59241062783f72e2010fdcb78041d190ba971805c0ba9748058715edca96906e32a5e810b87318061e590e81873962b042dcc8601b7ca93a041bdd24c8681879321a042e1d06016c2e1c420100b8712061d258ac1874a63b05c64c82810fdb718042dd086016b6df992c1e6432090400e60700770bb0b90e207507900000cf043982f01cc2bc2ac2c019819c1a01a4036a5941eda63290418c3f718e01edb96090590ba973805cc6582c10ba731807b6e58a410fdca48043f729e010fdca88051087321806a1f18ec10ba8708042ea1c6010ba8748061e588281879421a061d258ec13fb6a50a410743218042ea50e0100ba9440690f18ac1431960b042e90c601002a980a1070075eda9769042ea5ca010097321069cf18ac1eda932907b71882410ba931804c6588281001d81d01f5006b07806c06000fdcb4043f6e6201edb963904258c8601db9ec6b07b718ca41ec6310906ebf71a810ba63180400da1bb6e9da4100607500a976104058000027c100edba5040581b002ea58810145402ea61010124c2ea61601010442ea6120100e3c2ea60e0100c342ea60a0100a2c2ea60601008243eea62010061c3aea62010041436ea62010000003bc1000003f0432ea620100000037c100000bf0400c84081005500325d84100838032e594100630032e58c100440fcb98769040000008f047000005f07b72e5a410041802e618410000001bc11402e5d841004140261d94100000007c1000000f040261d8c1 0x13a63b31a736022300dcb86043721d2010f22e90f012507c1b2641b438c42750ed17a994ca4187ca65a047b003b33ad3b81a21b52700f912512300e80eb09c45806c849803763a83b73b53643b137806b00feba5043fae62011b81403b29941b97ec6b04cd9f0fdb97804033e3b137636036437937a3750651bb1b51b7587d8f2f7009732304798ad42e0adc8eca960907b2a58a41eca965904183b2a586410f40fe32823906a227331075b85c63b0403194d4122d0710ea16f12226712307200ea4ce0db8db4da8de8cd8e8cdc0cc4dc8dc5d1b31cbbc6fc2c4ab86b46bce0aa1ee4d454ca46dcb9cbac9a8ba43883c43ecba88d85b4c882e6e1318ec1ec62109042e9d520132b749621a040194c4c10ed488f45a5106b00e8ccc8de0da0cd8d9cd90dd0e84cc0df4e88dad71ad1a71a9206981f49e72e1cca413261801d0c8c11a622e0a81fc10a9bb2a5ce4130c807e89845c88c87f45dc8d4898892a5f196c12383002b832d36737337e36336232633f36f32b37837d3661a11a21a42743221a30a5ec6320904c882afaa58ca411b007dea9742905d258c6810a20e3759631a042a42e9d4601243fb29e010feca88076ffb2a812f52362270c8b829bb194ca416c0ca75329072a1d4e410bb0bd00cd3b2a50e41eca9329041a81b402f536d33233c36b2fc33536c33106e06f07007107200ec965041b018c18980642e32712ee5c3fc9cc606aca9e63b04b8c9e0584ac49d03cb87439041902cc1941a419803312b82fb190ca4117900bd8a84d94caccc1e26e4c8f81bc9b1ffea965905c7ffaa586414803faa5412e0009631007fa4c4241fe631090450c5805c90ec6420905100bb8cf49e4ca0c8d62b6305cc394025d08412b134ab8033d2ea2f03263213251a20af0a5c65e93b0403994d411e8b87c65b072a7996c11b40b20db8548042c216ea4e810fc1ba07700cd0b949c0cd8ca4bf8be8bfffaa5924122c30ab0dfea960907b2e1da410e420a88544abc3fea942904a884c4a942e0026b2fa3251f9319420a044b82c802f732332e0652a700943230402e50d0127312b23612a00ca8aeccacbc0bd0c83faa58e412adfea9769048bfaa7f9ac1fea962904025d0c4127406ffea9439043a82ea5060184ba93a07faa4ca41648c1706c0f9419320a0403212a92e62f62fb2ea2f42e43202e92e52f500ba8700403fb2901eca876904032a60010fec9880403b2a4410dca988042a49c47fc2ea5d601dcea97a047fc2ac1b83842b03882b72faa5e812372790ae1230dcb738043a8372dd6010dc731804c1fd1a60e187ba93a07b2e982410e00ed17f261754963b048f841aa0087534043a81e9e07b87b953a0402e82ed2e22b60b72700ea1a539a0c8cb9e63b047e838d65c02b52b4342e4c8601364ca982c14d40088cb8caf8ac8ac4ab4af41f82801f47802cc395f22f2610a3732960b07b2e4ca410a207373ca62a07b72982410ea1bd48021d4d41759643a05d6ea4e81753962b064c6982c174b931a04522e0075436042edd6ea52810bb0be75b943a0402a3008743505d0e58ac1087410804595054c8281754b93b0421d5060100ab89f0aa07b84d0acc9f41f85b49cb9e65b06e57192c1fe65209042ac25508601749653a07f9950a410765438045bd44c02a62a027027f1e62750601a3ecb960905cee54a81494c6582c10ba95380402e54c0174b953a0654a982c10dcb538047954a62b042d508601315420a072d7992c1fe6420904026787b954a042e550e010874318050c5482c1009848f44c9e0b95318061eea5681953a62b04026f26923d23823e787dca0a14418c2e994e015dd6e98e81498009949989b09c06b08d48ec8e81d0372e0e010dcb84804372e16010fecb8805906a5fb2e592415f2e7a9ac10097623047b458803fa9941076fea6429065e990e81406b9ce594a8106e) (cond (Nat.blt j 3) 0x7b6e8ca4131a620a0402e8c4810dcb31804b910c6982c10f40f53a93a20f00fb0fe1213e04d2c12b5d0a982c10f00f10f64b34612641ff0ec27c16512846313f2ef2afcbe653a04be869005214e94ed53a4fb52252e5234e23ba5384744fe4e70f237f0ed1b40f80fb0fe3bdfeca42907b2bf9ac156e7290e8100652030544b32bd4770db931804aa5ce9882813ae0b9730804ce88ec9cc3fc4d83f4a98af76e7996c12b02b7014c52e51ad3d92f93c93813e93d4390d9439c029d094100a76210401d0c9812b40e20e30eca98804dedba6090448802a580c1fec6429051f51e860eca73804032a5d4173a972a047a829c42e54a4a9c643a0528804ee4ad0a3fec620904c5d882812e1464a7c643a0404a94ae4fa4e80b70be0f90f82c3d81fc5ec043a4a84e94e15203a04e74ad4f92a6581c8a9c3a1d0e010b50b30b43330694d287eca6a043b29520100ca65307299482410765218072948424119d2e94a810efdbeca7a043b29d314ac100ec655046012852d52f7b6e94241dbaec5b04029940c1fec5209055a64c52b05b013b90a12bd1f52cd3b11ed3a12dd38938c9d018180ba654807d50c4241a543109049ca550c424107e07f0a42fe00feca507fb2a5a41feca6290501eeb97ca6b04bbc1d036e552010eccb9520904800a964006a50c4241066b94c52b06e7295281edc52090403729541012992c52dd2909550c5942c1060cb96509050e548681061a6521090404794654a1edba62907a9bd52c12720ba6438049cc043c3ee47d47b4b44a84ae006421004010c40c106887fec6a044afb1904241384e9a237654310907950c42410f2988424107e2b0262260010d0f992811c5284188a13607f242a508201373ca9e54b06e7299281b9c654a046bfb729964100c652505d2994a81010b11e10cd1a11b5aa74c62b044b6e5318ac10ea5318ac10f33f13f4011a11a51d11e8fbc33f32a11f6b8ca94a048c8046347c42b4784712a61a50db94380402e50c812f633d2a50dcb438049749652a04ab7a99482413a00e022c0afcbe654a047a0042a2f747146043e43b43c46b27f2210098751047a80319514113cb97c65b0489c2e5d0e011e922807a3e6064ea6542904f887c02e41ec7dc5e47802a0794046b46547142043c2794364244353fe4323f94393ab43a2f12a5dc7fe6b04371d0e010770a51762a217700a962304021d9141076421805f0ba743804029d08c1edba429041c0ee00250c8412b42ad1eecb96429050e58868143a621a042e988601859621a05d65886813b2edba6590570db8518043a652994a81068ca9420905285ba43a04019484c10e654afc5f087c4123ec6520907b1950a411e11ae0108821d4860108754380729d482411bd010d0ff9d5258ac132f1b41f901098f88fe90b0f80fd0db4ea9621090401908481ea62109040259094117700a642504700fec65076dfb1ac1dbaec6b0436dd0e0119d2e98a8123d00fecfacff1088fd48c0fb5098d88fc109cfc4fb0032ea1c10dcb878046e06e42c45f07c0c2e887ba64a0489156c4b3b2a5da410b734d8ce804c83b9ce5086810f40f8731804a944009754104bf3b2a552411791781281601e500ce41d50860100875440499a1ff9968100cd4f9088cefcf808bc684025d08c174ca62a04db0f369120eca94290403be3bf3e032407307e071ea631090442721ba0043101044f421d0c20100edcee0f807ec3c2a4f18ac11b20f900cba6104700efced0ed47e3727f9ac12f40dc974807b2a5d64197ca65a043cf72bf9ac100fa0f90ef8eb8fa4ec86ccdb06d06d442ef85b974a046ec7fea5f98ec132e1be27a2651bf27d26e26626c1e22a100c84f84ec0eb8ebceeceac6c46c078c4f43847ec1b44bc4e43bc9d06ac3dc393aa4c424110cb170ff1c806212f389fc7804d212e54e81009531304a806a45b803723bd2fd3aa3ab3a73b71f70690eb1bf00ea965045ea9320906a4f98ac1fe6210905b1281c9e03c06e45a44b49ec3c403be36b3b13b83b23a73a3 0x46fc59c052e5e35bb5f45b55b85e55a15ee5bd06213e07f37a460428285a0916400eca610471ae56309827f0d3e15cce4b437a16517a17b127017c16d87bc7ed5a4ad405eb5e55ba57952b5b25e05b85a45f157e5b95b543d4367c71651851af1b24251a71a81a93771ac56100ca94507290c42411b34721a31a41a9509e4bdf29d0824132e1ba015f15e979d6b96f89814bc9e55b405ec5265e65e05ad5b35bb46c5795e55b05eb57b5b568032a59c100ca623044f84d0dc10d85f85fc69048c3acd3ccf86fcbc87c643109044d4c9f299082410d38c6d0eb72a5882413673a60cdd0046652033a1e91b0ca6542904ea004645ad5b85be33822997192c10ec643804e94e806b32e58824175ba64a045fc36dd46010169c2d42ec032990c137b129013d95b56f15a16855915a56b56e95f4d885c949bb6a1da4100da980045b85bcfb890b3ca9762907f2a5da411660d9743807b6ff2ac14300fed988054d765fb1ac12600ab0b0013b55d15816c5690f9c70c6c32a5d0a410a216023e42c532016ad6956c55815d55d14f95c95e15e54e53ad0c55e851643e51671681693fd3f633716516616b5282b92741003b2e9410b00a03630a51701a6488e88f01d41d04b08a83f6e160117316e17443223823e17b1b2177276176175323336014f55dd5c88806dd4853f804e757257653c53a56e3333e10a12cf8020e526f1441a45201a50a30a2015c5399684f80a3bf0a02b370e00ca62205498ec005aa5a453253956f56e57f56b3b257e57d4e453742a5734fa3be20ef4ac86c41f8ac44f4cc03e4580fd84f84fc5936faa5e812b21a013b1a11b107e1690631bf06e941a60b04492dd318ac11260db941804ac8bac5c86a420752f92f62fa32d015994c94d15b95a45f41e81edd2e54a8132c2fc2fd322320327015f568d5a14ad2f54c16855e14c94e95b15dcedc4e44e8aa9f0770740753ef3e807632913713813d0a97438044c0025d0c813fb0bc125dcaec6b04af03e81d81941903f0ee41a8f841b1b2710670ff0159d2e549d5915fd5814b15e55a158d598e9d5a8ecc1c8a3254ee3eb4f64be4a400ba970049853d88c8ea21ffa9a81101c84e85d45d0036e5d014ba4ef4ec0fca94e62b052886f44b05a44b4057a52253b52952757453f56d5624b456353e56e3e64b922e3a43ae4f123d0f92a247f12d1301311323bf00874320436e10e010c87438043e1d0e012fc12a12b13006c6da4e94e60fa0f643727d47d0fd32832900a6525044e4fe0ad45845e020e713f2ff0e22f31252fa2e82e300fd14f4df0ba2a79952810ca654804be46a0b8805714ab5384f94fe53253a3f13a512712800a87400402a109c100a862105f0603ba3b306117b2f40062105041ac2e98820143a620a0402988101318620a052a84a4ea9ce994a810d318bbcaf0056153b5344a14ef4fe5675284f44f652e52b52c53c5303e72ed71d4ba4b73b33ac3a03a80fd37b1270e32cc13d1776190fe683ec3f0484784e092f88a85c09b8db1389214bb8aec04ee52b53b53a5640fc0fd16337926d0f4edca42904cc2e3290e812f7014f54dd3c93d958d4ad3ad4913c14d949d1f54b0ddc3e5458029cc841)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x43b5cc60173d962a0406a46b262d6a26b86ea6a06ed6f36bb6e86e75734a807c07d1d3d92981f879cfe8184bd8a9caa0ab48c53f018d8f41d42bd3e42d3fb28c241876a53b0480a1edca53904816b231541a30b05043b654a32b052c406e76e167e6796ac6e46276e26b267c56d6ed67a6ae6b56cbc01d81dccb13ddd2a10b50a36371331342a22a779f06006106220fd12c4fbc4e04e470714f30076534041c40194c8c11ab07164a321a042b01d9042010d964180484324ab43401af9885aa19e19cd9d9ab1ac1b9da99b859d1abd3c17489ec2bc1f699314ec107d7184aa3254f064fa18c04b04b49eda131132201c942e906f07066838db7298c824142eca641090440ea654805298019504c142e015859d83f41d95060142a18724a01af5a9dacdae59d32e5d8e4197ba65a072e5d4e414e25757bfb14ca41ca65329043658c601d96ec5b0612594e81017c199dad99899edaa9ad19dd98c46200fc0fd26a26b53c0d97548047c365fa9ac1204803fc066463f6726626aa5ed6a867c67867466067a6b26b36776b167b6a76ad66626726806726d1f106807b06906a00a764005b70bc52f003ae98c15fb0f70f80a65ac6372ba9ac1ca6432907b2990e410bcfca6429069930cac1ca6310904ec94e0eb43db2a484241ca65439043d61da486c10ba6518043d001d8c4010d973180483adca97439045f72a5cca41ca9763904365d06015364a7ca74109072e58ca414764fa018b59f98ad8fd998ebb2a58ca414a3876ba3b044f36ebb0ec17dd061060062019c59e58a59e19e98fd9b59bd6d18b59d189d8ed9899b88b88bc8d01bc02595141574346dce26cdb8ea6b0436e1d2014a042c7d2ac032a59411b147937d16a0db9748041c109d0a04c49f09d41a436e5460100965120452603bb4bb5204ee854ba3b04e13246528c8681b94c32b043ac066f5a96646386696635c025d0cc122222300a64230489c6ac02a509c100764320402990d4123db96c32b06e5b28ac1edca209058c6882c116e5b28ec1b94ca3b04bac2fceb6506882c1018dd8ab72bb0ec1feca32907fb0c824100a63210402a4c841516320a05d64c868108751080406395735fa5fe62e6376386325e662262d6331ed1ee1f346d3bf0a71a306636046b1741e72605d4d0c3e6136dfa9ac146122f4c6176645dcdd86f0ff72e5082413f6223077017dd78d8d98c18d58d17ed6f95c18ad8a97fd1a87b07b418ccf43c82911a05c47914236287a87ac7c14c4680ef069460bb45222d117ea6410904dcd4e5906813f9018981d2df29928133e017e57c98bd8958998c58916f98ad7e95ad7d97d4f47d07f78ce118d0d0f8c5b06fc5ecedd6811955cc3ea6432904fb8fc4fb11e10e87f4ad8ce0062f5f06295bc62462d6235695f45f346307d70cd91845a86f55b47571345e478c7907a45ecf9d0e4ad4cdcdb47ec062e62d62c5f35b65686236225bd5e15f65bb6285f74ae4621e41e56ccd43a81f11805a46f0c22eb95ca4b0478478879d4a001d950013b200a965704b3216590e814ad115a10cdd0a582c11b826f3a907653180405f00db97580436e54e01363a95310904fa405e45ab6235e85f862153d4a35b05fd5ec5f743707140ca90d44f86c48a91bd0986e46e82fc3dc5b4361d0e013a81b61b71bc22538d3b51233761ec1b100a6545050aa990c424187db95a072e550a411402590c81feca20904682e5328ac1017b978d0c6882c1654a20b04388c65502810e3017a97c11d96fcf80eac5f46945f8da8df405be3b8129 0x1117cc1e56d1db135eb477457972a4c42412652f14a193ba62a04de007fd7f77ec7e71a517913f4a00a54aa5e80ba9548055ac3bb2a54ca4156b01efdfe5f95fa5eb5f85ebc18207e80dca648054987a05bc980984794300a9637045d174a62be1a21a362401ef1ea5f95fc1eb1f99ef9ea9ff419cb16d00a9633057a54b1bd9aa56f6176992815635ad235fca9629072e1d8a412f72640d87318043fb616010f501ed5e89fbdee9fd9fa9fc1ef9ef5edde8defde946fdd2ea4e810db74180418003b698c11630ec0efb7ea65a054c43c16dd6c48c94e91b96d8d9a13698e8173ba62a043dc3adcc60123a72ffca96090407ac7b67e477a7b277977c7e27ed7e07277e17e742c5f71761771b5652857d9885a1e85c1884f586f313e5f057f5ae6356e7244ad6c021a94fd7c07b400ca63404032a4d011ab00a63230402a4c8c1546321a05d524cac153201e91ef1ea9bfddc5efddc9dd1ee9eb5ee4e5ee684d8cf498105f9cb9653904dad08d7b85b45b86b104781340ba6418046e49bc02a5514100a962704bf460ae1a11a20f01a41a5652a30b05bb54a5058c8281419520a04682e570cac101e95e91ec1ec42cc254c860107507606a5242a74ba419530a042f994e882c117301ec5bc9d9ddf5d91ee1ebdd95eadddde85e81eb5eb1ec98e1dac6825d0c4241127305805844a16e95a55e1ac5780cbc8c803b728413f55e00097435051a57a72e5d0a411af17d36836936e164745c13902b461b40616c02994d410f4009654004036614410730ed954804076e7a87a27af73c7707777a47a37a97781780a81205b80ff5720a90aa0ab4fb2eb1ab5a30ad442bdd2e98e810721690a1168743ba2b042c55c41f02cd8c02d028885722d49406e673d73876b7a57a373b7aa7ac7717747a17a67a07737797757391351365b55611750fc3601741626f61f21f33613662ea37f1630fa602943dc3804dcb9d6bd2cc4e0036e5c0153e13e0b972d16e505a0898036e50810664fc483fb6520100ed9840403b65d01fedca0907fb728a410690ed754806e5b282c113c295981f53bc19836e54a012be549620a05486582c1549631a06d8b282c1367fa6310905d76d8a81edbfa6b040729763162145c070714e6754fc194076176e77072873e7796b377776d7737265a20ad2b412516132d32e3332b736c1244a052e12212357c52c12c0a76fb13cedca329044d47cd44ea0db9738049ac38839401d50c810087540044ac4b01b424e15c073d77373c72376376873906b13c1271311ef62b62dfa6532906994c824100fa96507b27e9ac12435d4c601705c4aac3b61d20100d87420655328ec1edfa98a043fb5d201d7ec95a04073c73d749531a040254c4814af23246512406a12001795ce9cb1ce5cfcc6ceedca5090772bb16c1274621a50b06506942c1b96c52b04ef12a407386ec6ee73f7287277337395bf135128615a1b087540805c0ed854804d214891b946a33ae0d2bd4844437652a0406f07355bb72f0a5cb9652907fb6596410a2076520805f2697ae4f14ac101b8dbddcadca9bf8025d4cc1b95ca3b049c14954a20b0460ed2175b685db93a0406f96be6f272572b6fa07985d963a043ad8c6942c15b2edba20907fb294241753ba2b06e5b296c14f047da6531090406e86637226b86ee7277207236fc7296f06fd6f16ea6b66f24be0b20b3754b12f14c89902d42d07f50c01d03c81dc36dd52012bc2bd2fb0780f04eb0a2b9ca65a06df2996810d87548051c42dc9850c00361d8c1d87ea6b051ad52588681549321a05397e988424100a62130772884241b93ca2b061f6e4e8184db93a059843fb61201fedba0907b5fe9ac1ed9fa6b05cc6e82c1) (cond (Nat.blt j 7) 0x15aa060edc882e1c8601060d528569d5bea1f18ac1873a62b055b36fb2a281060d518c18360018ed0648c18e0063c418bc062f818f2063b818b60649dda1bb5ed8182e2b506d0619c186b062a9fa818ac77e762062ade909cd3f7fb18ca41a65c63b0403298cc1984c63b050e418ac6e5fe6543905790fcf6d398ec100db840048a4572ddbec98a057e01d01890e403b29c8100ca971040063c418e50639818fc062cc18e3063cc18e76be6affec653904a9dcf979836e102010b26e96be849620a042c8186177e3f846fb83c62b05c84360c860173473700d8534059d8ec95a0654f18ac167f76ef65310904cb8c753a055d81b17ecfa003b29dc162fd8ea73a05cc6982c100187f062d0187d063b818e10628c18b87700639018ea062e418b706295fd540f507c76a0a50a40a348d77d6b476b6b05b90a60db84280526b1340361d0017713ec0bb1a532e4340a5849652a051841da5ee98a8153ba62a06125d4e81849721a05d87b5c842417a60db53180654f5cac100db956040063901871062d418e2062e018be062b418792ac07973173e181dc1e0186b47827a27b0c1c9c9da90c901e8f8a125cc6810018a6061bc18b3062d818e000cb97307fb25da4173a00db98405f90300db84204400187e061a818b2062ec18a2328fedca6904c9578c0061b018670628018bb062e418af73b061fc1868061b818a40677e02a31a006400d8744041bdc9c1b91b89c018243203213260614ae57a6b72402e1504167adb5e64b051e4036e1401859431a06165cc6810bf3b3d8ec94a04ec650f18ac10018b006299cc9fb0183a061dc187b061d89e85ddc3b763f3e679b0676ff0666fa7ac0054321059dfd950ca4152b1fc00a975704c6b93e700ea97506a7b29681a9eca7a069d798ec100ca75104eec7f65b059a0e99d0f18ac1a75c62b06a7b1d281439752a05fd40060c49b3a9fd96c11367b29e813bc743a62b04710600182d061a4c268ca74329054bb6fa9d28109753180436d0c60163b43ba62a058dc0061e81878d87ec6b04b9828c794963f77300186c060f418761bc425633fec652905a86a5fb1ac1001826061d41821060901834061b0186f060e4186a060e81836060881873060f5bd41869060f88f5efcaecaf12d07947f99f99fc3a9977a2212893b06e21e62a300eca63055ed5d8db4af4afcb80b847d111c7c066380d84318044e363a9928107c85d974a05dad8dc6f72e5d4a411b46e237601fec18667fc061b4182e060e1bbc18690618c1837060881824060d86fe5ee98e811ea6ced32e5d8a4136b2ad1b06731ef3a8cb97609047d41e86d9abd8b01f02e9be436e106011721af6e6849621a0763a996810d97528054c4ef1485d82c185ba62a0436148601001862060f9fb8182d7f7060e0182c1a766a1e637f00a7637046e45ff29cc4241859631a046f508ae5f14ec1cb9732905881e95af0021d0c416351a06f31aa01fb8183d7e97fc7ec060d1fa818376bd060941822665060c018240608418320609818310b21e61e747c6676661ad2257a72a32a40a94f1388d85c96bd98c4904cc6fcd9048b294c4241620974a53b0475627621ac0f8dcafe5b057acecbf94842415365f92b4dcae52b064c6942c1129632a50b04c892f44e95fd4d407f47e1060bc18297fe6b506091f91fd9f88183537b317650a041886909abf2a5964127e27f0988018dc13a13100182c06099ac9fec3e43ec6d06a298f14ac117936217a01f85ef0182706090182a7f576a7bf6b0060c1ef5fc5fe11bd8e86e46e87e01f13918e59901f48ac295de89d89dc1b4edc1914dd2450cc2f0b22626ca65c53b07f2994a41a65c32b0402994cc107a17300a9537045b0365952012756e36ad276008543604362f7ab1aed96ec3b04ba07a81845a1cd55c407fb0608418261a915af807e57eb7607fd7ff7b37ee7ef7fa06081fb47bc7b86bc6c01ed8bd8e81cc885a1c3fc852d0721761645e9572060 0x17a81ff731001975066e419730679019e3066b419ac065dc1970066a41971066f419e2066a019b8066f818fe170317bc79c1edbac780433f20b0bf060a4192e42a42b5783ac37a06598691fc02f569457ee5b943016f1b3063a5bb1cd99ad9b1cb5098333672c7a5425424060b04d0cad3e1e9d505882c172f001973065b819e0066dc19a7065c419e20678419a6066ac19aa065d418fc16e297b42f47941e5ba46fa1da4c6c133c1480658c2e9fb5fac5b018e666872a3a9064ad09d0a003fb694142c1af73200c653105b9fa98c8241326061ade8818396ee06098bf9e846f1ca80066c819a2065b019a50746e4eca632907b2a58e41064f40065f4197b066ac1967066e0e890ad999db4193a624060d1fd40065a819b9066dc197a0659819b3065f819a1060e419a27fe56d3a136f0648cdc0196022c7a6063fd93dd14fb5dbc4336ca9760905084cd96d4d90182500feca605fc998c193a7e17e542921de1dec18b127c77d060f58e4182a57d060a40065e819a9065f8df818f5062ed881bf9d9dde9dd80066d41962065e819aa7bd064fc1964065f0196c065f819797fa6bc314bdf9dbc57add895a15c8029d80c14aa67467a5f606085fb597f50818b906a6fc00193d065f019a6065ec18ed31ba60a051d4029d88c17b87ec0e131d89d8dd9212e5ce81771cb3e62b05dcc18a900b432105ebddd032d08601cbea94a041832060a80064e01933065fc197c065b019ab066a41970064d419a07b3064e8197206588197406599dd8182542e0eb73e064ad8ddab96a1abdac9ac3b729da417bc6e65e000ec975055991fd7adf8b1cf98ac17e9b8ca93a06e329ce816e70b6732a60b051c6e31cc6811a10db810806064c82810019a15353693373380e5ee992810b100197f0659dffc1963065e41934065a01964065d0197d064b1db018e553336733533600ba644047c402e5d1812c988806288ca438418bb062fc19207f27337e01277ea12b063c42e50c6010da8d1c1eb92d0489df59cc4876faa52810019780649819290658c18f04b32f8ca94329057eded1ffd1ddcfd1d81873063ae176a5281d8eca4a0468407f6064e8196a065c01965065ac193b0649419370648c1969065d8193f23b23d7631e917b1e07666bec97432905b9d9f4ed54a018b715cd078de9cfe9ce19f1ce85f1c8cf809b9a94186f73685db74a05c985f85f0547217d00193b0659819370659c196d065881922064f019340648019737600a63218045ddedcce9ffdcd81a9cc887627230b567a17a6a214ecbfb258a4117846f3bc17a278d8ec97a043e25d318ec1068001923064d4192d7ee064dc18fd064bc18fb065b9ecc2c449019843361ba0fa6c61253f3b87ec6b05384f616e0913a062b7fa99424117f72f3b72682730f4001933064c01960064f9cbc18ba672edca63905ce9ca818716fb001969065a018a3064c419307e9064c81938063e0193c064a818f60658c190c86019876439053f10f8eac695f062d86cd72f150fb0d89dedcadfd0d5244935e184db73a0436dcc601a96310904aea5d318ac11300628d9cdc8ffb194241fec9609045d08e9bcae3b25e813ab6ee6270feb84804998361d4e01feb96090763ae5e810018750648818ff76f5620e74af3725b74386a4168419620a046b58d803a98cc152a530cac100ec6370502f91790018fe063fd3cc59c018c8401061ecaadc88006384192e063f418bc0649c18fc063a418e30628c681be3fb6e5a41061c418b4062d81873062d4c061d0e7236f37206e4601d8187913c060e9923a46c430d8eca7a0418ab0018e2061ac1922063d81931064a0192b063e81924063e018be063e418e0765009742504187a07273b775db8ec6b04186d061c4183e7be523721960b04186e))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x418e906ac03ac2a9b901967065dc1978065e81981a230668818ea06990192554e068c018a5068b90ac1a2b067c1c9ddbaa1f196c15f4987c65b046d86fc4060c8197c6f16f0064d4de6e3725681ec9532904006ad81a6d069a41aa0063901aa106a941ab10689818e7067e819aa064c2a1f996c1064c419fa060cc79c19fb060d3aa7d96c106789e8803aa5541dcfea8a05effa94c42416fcdcae65b061f294e8100193406ac81aae067b81a67069a41ab306984807d6b76419f6854962b0419f1064a018bc065d19668063d818fe065d59882066b01921065fc19a2066840068fc1a3e069ed8902e150e01065fee369968100e654507b6990a41065e17e8006a801a64064b41aa70679c1a75069d01a62069d81aac068e81d9366248036e59410a70a8067a818e5065b419ee6af6a743650196c0ac063b419f9065bb6e7e9ac1db9fc6b076e7f9ac1067d41c419f83aafc6210905fedbabb6e50a41063a88b552e98a8152f2019f95f8b8c943a061e550e810db54380725398ac1954c62b076fb25681001a2c0698c19f3124065e089019f10628150e58ac1dbeca4a057fc9f1d940069bc18fc066d81a6d069901a70069d81a2f069c41a61068ac1a6b068f41a29069ec1a65065064c81933064d401d9518163063567e676067ec6f5094036e1c810db8738041e419e6066881e819e8717f4036e5101492e18acce50c41836065c47f41965761cb8532904b3ed062a5df92ac9f849d3899216ac1824c654329041835879531a043614c60195ba63a0763b1968117c5ae067de55318ec1001a6f069901a6a063c01a37067f41a314ac00ca6550419313363385765a057757e43ba52a040067f01a32069b01a62068d01a610699c18ed3f8b8ca65a05dce9950ca4100dca2504192cedc210904cc0031484c156f0019a10699819fc068b819f6068b01a30068f019b33c18aa4f000cb845044621a20b056e4fc0c76c4663ff1eab43ca2b040065f41a2c067c81a24067c01a321e90619212e98a811e75e40d842180419b4c943109052cc9cdbb12ac4803fb61e011ac001978068bc1a27068c81a38068941a3d066a81929cb943290652e98a81879431a050f1fe6e329928147a5ae879621a040068b01a21068c81a37065c81a290c5e9f6019330669195f200b964505b4210019e0068ac1a30068d019ff068a419fb067a41a35067f819700678c183e2dcf42b41974065e01937060fc18ab064c4500b875204181c062b5d841860062ad0b030668819672419a4065ac18fd426423db9e64b059a818310019f8068c41a2d0678019e80679819f70689819fb068c819fc065d41934064b9e065c418a80b875380418aa062a01876061c99060f418e3061f41875062fc18ad76200b85400418b87390dcb5480418e51a3b5ca73a041939ea731090419360019f2068b019f50659c1a22060d419f4734065e8193f065f019633fe3fb063c0183f6634b35ea66f001a21066ec19f4067c019fd0688c1a26066e419e1068ac1966067cc1932680261d041065e0197a532a5d5241065a4916cedb864904036e19410fa065a819293421908601edb64290418690648402e9918106489d65086815e347767e065e01872065dae372928100193c0688419b1067ac90db87180418fc065b61e58c681ca964290402a59141316420a057800067d819e5066b419fb066a4193a063f4193c063dc19240ba87580436e1d6010648c3c5acea1f192c10019f7066f019a5067c81932066ac02e61c415a26ff3f2061b802e1d501465a97c64b0418f6065e14dd086816ad061a8fac00679019ea067b419f3066a019bb0669819a4066dc19f1066f019a0009763304ee8df1d6e1d2810075437044cbb6e182410e100b875604193000876030418380619418300618c187a061a1bf42ea15201061cdbd151d8c6815e8065c038aa1718ec1001923066f819ae066c81978061a419e70678819e9066f419e3066b41976066a819b1067a15f55f968c5d5ff511ec5f40a00b56f05a61e522924d90d40636d7ef006432104bf4d9ccafb6dd8e4136c061d02fc891bbd29d5b888018f43ad73042908ef018e242833f33c36136a0019ae0679819a7065cc192006199fb0dacdb0becbf17a424221ba3273a87300019ad4f9 0x42b8481df5cbdcd1937d00a6325040299084130b774065dc1ae577c06b9c193b2819a12148dacc187f66c422634111b81a3a12e06a069c5add5e5bf01aa106af9fa43664061a64c6882c157d531001b6a06cfc1b6b66047a57e530001b6906cf91a7fb294a4133e643a52b058fc1b18f50c6942c1001b7106d881b3906cc81afe06dc02944775064d05401c81af3066d81cd6b3f298ca414e85bb068c96f0cfc006dbc1afc06d801b3706aa41b3806bec1b6e0a309dcc19320ce77207006bc419b4071065edde9bf86c1a9d2dc1a315bb07433e001b3608d06f06bc0288be8698197a06b6a6001afa06cd41aa706cd81afc06db01b6b06db41b3206d801b6206d841b67065d41b3c31dc01ac1b81aef17c0a1066c895352f93f91a500eca600419780697771af060d53de61f29ac16a6065b819750076312041871061bc19f0063ec18fd06694fcc18e00659819347a177c1027e7064b5dec192f7f17b2062cc006ce01971067a41b3177b2f56f84aa7af0688818b3975ca3b0418b177b772001b6606cbc19f9062e41aad77aec97329040069fc1b3906cfc1b64768079769064a02063e0192f063e81a276f40019e4069f81b3e06ce01b6306cb01b6406cb41941ab106acc1e1d803a9be5bf81967195fd2db150c4241700067881b6106ca81aff06cd81b3c06307634b062d99d9864506abda068901ab1bafec5a04192bec543290418f3b87c54b04006cf01b3e066f81b3106cc81b3806c981b2306c9c76723ac076530804014c40411c1c0192906a89490ba05d0ebfa9944241676064f86fd0dd946810678018eb063b46fc18fa064d81924063f86950e594a816e1063d01963065bc19ac065d019ab0019b806b801a7206cd81b3806cac1b2c06cc81b2006bf41b2106b94306c065f5df0192511cedecc2f895202e43e41704ee3e36e7060859cc193b77f006543705aa418f9066f418e8063a819ba063dc1933063ec68818770688caa019b5063f01961063d8ad418f32bd2b72bc2ba0019b6069c01b2a06cd01b3606ca41afe06cc01ae306bfc1a8197b77a0648c3721ce010bb6ea2864fd2e13e116d44f80ea127fe670064e1df018e2561064a59b418f7066ec18e6430066e1da818f542e063e56eb6fb25e812a5069d803fb2541061cc187be97f65b0418f7dbe974a0418f02b6063b4adc0066c01a6a06af41b2a06be41b2406c942d9b95ba9ccd106472c7344e44e7063cc953437e6bfa654209055ac02594c01064dc37298e01214a5ac57a57e54c1ff94d14cd39c006cac1aed06ae41b26066b01b2006bd5b9818018a066000a65370402950d4119c9a1ee95281067ad3818dd8e0fc019ea0964318054b190a942c13f06ab634638b9ca63a059997c9fdc006c941af806bb419a5653b4ac44f4192800eca620418b563c0639018bf063a0fa4006bac406a942e8c860133a00ba63404006bc41ae8066801b2006bd01afa06b841aad068e81aff50196500db9800528418e8064950d019234a433c062c96fffb6e8e4156a11c844e90c419e02f52aa136fea65390767b29a81634001a3506a8c1afb06af01aaa06be41af506bd01aa806be81abf06b8c1aef47d064844d41a7c43e4f600a963504e47f5ba3334e053c7fb876a43b07b6e90e41876ba4b07b6e8c24100a4303041d90c201cb9643905aa00290c8c1065fd1e11f818bb063d818a56f2067b54cc1836cb95439052e190a8c2c14a047d56b519420a05464c828147f4b0001a7a06ad81abe065b41aed069f01ae706b841ae206ac81aec06ac41ab50f7372e58c64146e00b9635041a6c4a71b7063c72e4c424122c56f6a73ff876943b04024c84014720ef0e8328325875921b0419a9067d52ad4a4c872e4c824136f7ed0e61d50e41060a4197216d001964067f81ab806af81ae306a0754108059e0c959f61e5906810019fb06aec1a7406aa41a76069c81ae0069b81aaa) (cond (Nat.blt j 11) 0x106dc01bf2060901b78064c01bb506ae57b41aaa001bfb071a01c6c071b81c6106ea01c32070d81c37070cc3d45bc1bf027d1a206b711181bb0069dc1a24158d8a981a71067fc1a20081a2f06ad81b68060ec1a34065d81a32068b8afc1879069e8ac4a901a78069941aa40c1aeb069800071ac1c30071b41ba7071841c6706fe81c35070d81c32070801c31118d45069d9b401a839c5981b641a10e81770f416e27c63e624068941afa061e01a7706ba0197d2a3069901975639ea974390401d90481068f40070f81c6406fdc1c69070c82069cc19d80e416316b17e061981bb763b06ee40070b01c31071a41c3c070b41c32070f41c6306fd81c2a070f973019838c5885f43c03903945a9990e065e5cd4036e4c8106d881af50054312040250c48100d94350402e50d4100db94606176e52813e71ef3e8069d01a65067cc19f40688c192c6330ec067dcfb94d57f0a843ba2b047f83b61d6013eed8ecb4a040070f01c3206fcc5c9de6e5f292c1275233001bff070d81c24070c41c3c070941c2f070c19282d84d45c038c2dc2e04f57a18dc36e5ca01060ec196b62f06cd41ae85e811fd10e14fc1a6d5f5068f84d97d819ed0638c19fc6220d87518058ac73e6161f6e52811fd001bfb070c81c2006dc81c2d070b02fc4e4196806b955182c84c45b02cc2d00250c941063e88d01a6b5fe060cd4650c281a6432090590e882c11675ee538001bfb06f881bbd070801ab3070c41be0070b41b6d0709c1c28404c52f0aa81b390ba13406ed41afb72906416eeedca439040329d10100ca944041a1700a74130402a504c10ba4218041a40310c5010075413040250c4012ac225b64c41b040150c4016802990cc10064310057f9d803f81bac481b263819ea6206f14f1222417b16c84e04dd1064001bb106fb41a2c4c5dcafe4b046fe43109076e790ec1001be906fd41bfe06fd01bfa06ffc1be813406a7fc4dcecf00b9734058801e41b81b2806d94006f981be206ff01be7069f81bf206fcc4c81a1fe917395f90a500765420402995041edca54904ab9ca53a043d419f90f84a30fb06df126b64c03290dc1558ca902c1531a40b054061fd7c045be066f138ee5710ec15a3129128b93c42b054001bf306ef03d44a01aab066dc1aad653a42b04006ed81bf106fc01bf206f941ba5069c81b7f06cb01bba06de81bec06f9c1be606eedd841e5c00875410661504241005421005bd848dfafb7299241067c419a072998741090401d084010b972180419ea0ec4f2e5906417a406bac191ce1795ad91d3b72902416a500dca4505e940258c48100a9403058c6902c100a9423047a1cc6502c1066c019a51e0edc420904fac1a65061aee5b10ac1753a42b041b3d00a6203055e440668978594a902c114c6548281001af606ec1e9419a1009752104cb95ca2b056d8006e881bb706bcc1bae0ed0ded56e8025d90c106abd5b0367414006e801bab06ed41b6406ec43ad5fc7bd0841a246f2563068b01af5001baa06ed01b6306ec01bb506dfd5b1c895fb72990a416f043f067c01af7066f81ae72c19ff001bae06ea01b7d06ecc1b7c383a002e5cd41155edebd6d0206af01af9001b7606dec1b7506cfc1bac06e981aec6447607b25a60e657a066c5bc5eb96ccd38c2c032e88c11819ba5ac7355ad063bd6dc1976539421a04006dcc1b783f90074313041ab3a97310904006ce41bac06dbc1ba606e801ae606cfc1b7106dd41b70181aa30e04c7202d819f15626f85a357406593a99082410db853804e066d2152e8ac1066fc1929062c4196e0639c006cdc1b3206dac1ae206df41b7c06dc01b3506e881b3b06dc41b6d06db2e5b292c1069f82ece00cba43061d6e92c10ca4218047ec1aaa00ca924040329c90153c00a420304029c80c100a9203050c5c82c156672c77a008754605df55f95c55d01a20081abf066983ac1935063f419a70658819b3062f418a5001b65577578062e94c6482c1065800067e81ab406cf81b2706ca41b7806cfc1b7406de41b6206d8c1b6e06dbc1ec1afc 0x106dc002e1c081070fc1b39879420a04bd5ecc196f001881d2b071981a41c01cfd06fb89fb2a7992c108192e32a33046d001cbd072dc1b81cf1074a41a09e0025508c106ec018a906fdc19a33292f1001f1e06b0749c1cf0079073b01cfd060073c41881981c6206c06dd5bc01c3a06dc81bea7ec3c1c6e531072801b2f068c0307081d801a66063d0192b064b018ef87dc65a040701e81cef069074941cf9073b81c60073a81a81cc1dc1901801b736ee070e01b707ea354bc1be8061e1406cde1f71928106adc18e906ea01a65063c41928064a41aaf06a8c1aaa081a78063e418fe001981cb1062073b41cf9073e01c777f3069c818a806adc27f00728419f5071fc18a3001cf7073b019d3b93c62b041ae07ff001ce55c191f072d81959068072d01d20072b81ce2073a41d41c3b073d418c1cea06db9ba41c33070dc1be3071d01c71062bdf9610a582c12c19e1ed64209042e10860106f981be7071a88dbae64b076e3992c126e070ccba43c4bf018bddbae65b05bd96945ee1ee90e81062f87c8bdc1c3a5ed06df550a982c173b5225ee063f01a6a875d64b041abd0699c1a706f401906b070c41cf6072a1a3c1ceb6c1aff062072fc1901a15441cbc073d41cbb073801b646bf066e01c6a0719e50a982c1071881c3f2fe06195dbc025084010ba9218041c260c74218041bbd069d61e990e81b9c643a0418e50649c1a27065f018ea067e018eeeca9209041b21070bdcc6482c106fdc0401cb7072941b2700f072d01ca6821960b0405c1c7a00a9653040581c230a64218040501c7600a9643040501cad374013071cd3a40501c72061d804c1c6c332013071ac029d84c1013071b9ed40481c6832b012071f81c6a062cc0441c7d071a76eba5ac100f071dc3bafed6a040341c65071e7fb6e9a4100b0728c18e600a071d81c62061d40241c7507187b6e99241007071cc1c3fedba639040141c71070f5fe80101c70070f3b6e98641002071b81c3a7a2001c74071c41c7b072941ca6071f41caa072b01c70070e41c6d06cb01be61e01ad070b84cc2c1f066cdb88b901aab159d41ab5439070b0193808186151e1b62819b40619127b30e92a96ee3cb30d068e81a39069bc1a71380071f01c60071cc1c70071e81cab072941caa071b01c38072a41c74071fc406ad06fde066c9b84b8c18a71ac06fe01bfa5fd6c4c8a8418ab06bc06b57061958fd7fdb91806e9818636f67fa6bd6f75e85f809a067a41a70678068ada9dab80071f81c734f797ba43a041af3625001c3d0729c1c70071dc1c35070c01c7c071e41be2071a41c6d072986f1b066bdaf8b8018a41a906fd41bf75fa27e141b2272bcb97649041c27eca974904183b4c1932a64c62b041a3d6e806abd0c00070b01c6c071a41c73071a01ca4070cc1c31071941b2406ef86e17066adae8af01aa312b0a81a50709819a54d27293c183906decc246b88005421204192e060ec97aa0e02a06e51bfb108241a63c42b0699710ac1068b81a2d0698d4d908681069900070fc1c2b071b41c7d071981c7e070981bb8070b41c630719c1afe4419a506dd7b2a592411b1065f81832ca8764904192717d6b22b406fa41beb1a6dbaec4b07fb10ca41060c84841f8019508c1067e59c829a99710ec163f5f2516420a040070ac1c3e070ec1c65071d81c70071d41c3f071a841aa24197d6ac2ae061c85dc1be306f957a03f49b01876987642904182f6ae0764318041b6f066c9f8c1a39660661067d19c19dc0071c81c3b070e01c62070801c6d06eb469c6065e9aa4aac186f17406f801be25e50c40fa06ed41b7406fd81b6a066c41934060fc00709c1c37071841c36071c01bff071b01bac071c41c3a070ec6985065e5aa0aa8186e17306efc1be15e400ca6450403299041266065e19adaff2a5d9241)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x40077e01e3e075bc0077c81e3d4bf001e65077d01ce1001e64078e81c31001e6306cf00079881a61001e63077c01ca8001e3506fd00077a402e9d581001e2306d9c0077c419e900699d900078bc1bed001e2e070bc00778802e9d181001dfc074f40077a01da1001deb42c001df9634001dbc06abc0076ec02e9cd81001df5075c00077d01da0001e23cb97439040077c41da4001e21edca52904016e5b4001dfeedc6529040076d0e84013e16a063f4013d077e81cfd001df96ad0059c4fd3f0013e077dc1da6004f40318c9410058c1aac004e80194c9c1001df03e0004fc1ab4001dbe073f80076f42f80076f01af4001dbb075cc0129070dc0075f41d36004d1dbc012d2ec0049836e08601001d780ba721804012e0076210040074983bc0074943e400749025d08601001d2206ff000748401d08481001cff1fa001cfe070b00076ac328c8601001da92e0001da806bd800769d39c0076981ce9001da509732180400768c1d21001da20073210040076817f80075fc1c3a001d7e071bc0075f41ba4001d7c06de00075ec1d22001d7a070fc00f5062b80076941d2b003cc1975001da2778003941b2f003c03901a6d0038c019080c1003941b7f003903b01a2c001d70ec93109040075b81a65001d6d0e8074a40075a819e5001d690e9ed621090400759c39019fa001cb900421060400ba074c01d7d074a81cb70ee0f1075981d6206e943a01d705c1bb106ec1d95cc01be206fe01a662c02a50dc100a7437052ac1bb64c1aa2061bc1ca2066c41b2c081a76066c818b306cb800b0072d03ac1d3e0b7074fc3941ba20749c2fc1d6306fe82d81aa1066c08501bae06eb41aa206aa9d881aec7f26731003a595c147606dcc1c36068fc03aa54816b906db8d06b881ae1001d2a074f03882cc1d6c072c43a01d3b0b4074901d380eb075802d41d3f0bb074f81d6b075a9106eac1baa069fc1aa767073f72a069f81b7c073ec8071f81b28153dc1b3b06ae01bf207d18710206b801b6e067cc1ca43019f1076070c41ab906dac00ea0748c1d750b30e77ef541a60b05fc01ae1061901c2c06bf4006df02fc1d69075a01d35074f01d3d0e50e80b00748402a5d04173b4f306cdc1e612e94e81531a60b05c901b76073d6e5318ec10669802a551810ba541804306add5edf9dfa4183d066a81af906ae01aa306d936e798ec1002dc2a02a81d34075842c01d33075802f43801d3f06dc41cf074a321a0419e7071e18957d019e563806bd81a81af306a82dd718ec106cf800a50ad0c5065c8ec118aa5318ec1002901d6607d074bc2e01cf4074a01cb4070a41cb6070cd50e98ac106c23e001cf8071fc1d290a2075901ec1d2d073c81d2606f801bad068a1d06de55901cb20709c032a5541072cf2950ca41070bc8ec1a4007c073a81d26074a81c7c0a606da82b41d610780749c1cef0748c1a6323b063e89ac02e9d101072c819418f817e0a43218041b3d06dd019f9064d0197607088da019eb0699c300a5433041c2b237065001d3c071e01d3d07807488193b06998cec1c370954318041c38064f9c902ea5460126e001f81f41b81d3a0710738c1d24073b82a01d23073fc1d41e41c7507f074c01cc1ce8073f01d2006d8c2981ba8072b80210c441722063a01caa0087413041c6b06fec5b818ab16f641ba306dd04068e92063c5d1760708c1a2a06873006bc81cb556206ef01a61069e41925064f0193d06480029508c1482e950e01070bdd060c81aaa068f8196d002a81cfa06c079070073fc1cfe0780a106cf81d290690738c1cfb074d41d01cfd06e8dbf81c6806e801bf8062a01ca907299fe818a50043214041930070f41c3e070fcac81bfff643109041c3f541960b048068e81969dcaf64b06df290e817ee0dcb70804372dc601 0x42177197d01c7b06fdc7c06a81c732380c5a819af00ab59b07d41805f41de4068067881ab3065d1d650c6810a7066b48dc5a002ab1f31eb06d06df82174781de206606780197213d4f8066b00a95c64b057bc7ac6953d84ec19aa006801f41cab27c1fb066a84a42986901f89982c47ac8bc8171184ec1f3a13d7782280f87418041d2a073808e84239088b01cf20798c1be6001e418ac074b2a5718ec113b1ab008dc7fc1ca406e6c9b42e48a489c1dc1c81d2a06be84e80066942b08a818290e317b088f84c84cddcc1d260fc161071c08b589000e21e8066905e81beb0fa0fb2227e51a16ff07cd41c261a01736ab0019a30aa2281f407f17d127122173505c41ee21a00fa0ba245a43a418b4141d2413113623c23a23907c00e6525041aa6073f17606809a42edfcf28f58ac1b75ca3b04f003d82d86d84ec8a0323322f070d01cb607806a8c2222074841c01d230028c1db0354003d02d018c1c7b1f5489902d82072d01d81aa14cc06e0a2074841cff002b440af1f51ff1fd781b41a01d2006bc04c00065ec2888807b01dc5ac1eba1780f2304f9ffc1bea00ea935041d6506ba81cb012d073ec1cb122afea320905d1ef00c84bb94c802ec57d00bad6b402ea5bb00bdd9f002e52e92fc2f806e9002fb074c802ec077d002f3076c01bbe001f682fcdbafe6b04007dd01dad06edc007d941f312aa001f30069c8007dd81b2f001f6207cb8a94007cb55b4007dcc1d7d001f2b2a3001f71b97c64b04007dea61f192c1001f6d073a002b207ddc1e73001f24db9ea3b04007dab72b98ec1001f3407c836eb98ec1001efe225001f64060f4007d8ee5f18ec1001f61b95c63b04007cfc7f002b90758802b8074e402a507d9c1dff00a901f6607ad002a307be41de100a881c75001f38b97c62b04007cdae5718ac1001f3423f00ac25d698ac100ab81d7000ab41d6300ab01ce600aadd4e98ac100aa41d3900aa1adc027407cd41e60009cc1ee8075e40272071d0027107ba01d76009c01c7a009bd2d0026f073d802a1974a61b0402a1972a60b04027f0729c027e752a60b04027c070fc027b5a3009e94ca982c1009e10ca982c1001eeb2760718c007ba89d58c4007ba49d06c0007b989cdc86982c1008fc1eb21fe008f818f4001ee423d078ec007b848f17b4007b888f01d71001ee123b07594007b801cb6001eb706e88007a897b0007ae41ea1073fc007a80196b001ee6b9ca75a040073e373fa9281001e7b472001e7a573001ee0b9ca74a04007ab81ce9001e7185ba74a0401fd07b981da9001eba2ed001eb9b9c653a04007a9c1bf1001ea606efc0079a616e9ce81001e6784ba73a040079c97d001f207aec1d6e001e701f10609401f0070b00079850ee9ca810088e5e994a81007ac1a3c001d34779001eb2479001e655fd001e64859721a0400799179c01ec07ab51d801eb079801a6b007a81e61663007a41b27001de407aa41df6001de34a6001e70078f6124c8681001e6e076cc0079b5e9401e3547621a040079a81d37007ca52988281006f546588281006ed5900079946e81df9001e642bf006e505d88281001e611b7065d80079801ce9001e226e1001e66077d40079956d80078e01c7d001e3706de4007994032e5d41001df7063c80079841a69001df506db801b00698001b6071c00077e419a3) (cond (Nat.blt j 15) 0x46bc1b601f91fa2e513301454b80afc40c8888b08a4d272129073b01aee0db9408041e25247c8b88044f22e32a17c26f0103932bd1b62732be2622bf12b27900a974704025d048114bbc41fd0dca748048a85e09ac990af43b07d06c41e64a75c63b047a48e4020e30ae0bb078018211ad16b27e27c1b126e2ba12622126a2632bc0fd0ea1f22af1af079881b2a107a09a01ba72380fc1322b400d24b2b71b026d2b912526a06f943f03a4ab86badcf18ac12372a9107e088899831ab1a816916316806cd44a81d6807981525cc68106e905dc3e44bcac4010322c7fd346e45a401491832b31ac26906f843946a85b8998bf4898f0f82aa2b5121074bc1b3f22307efc6a0699ea4ac17cc8a8e340089d00147c40107bc0147c80107cc00c7e80087e80408c91d0a949e89c45809ac5904f84c0afcaec1987f09b49a60ee5ca8127f1cab0aa83e068c5fc1d26072d08881e6b7a085b973a06e329ca810b51ff2a57641f4078d47a82e07e01cbdd8eca5a045fa94f18ac11610ba53180402fd251b49c402e5c88100b742505ae5ae87f01fa92682b613722943b972a041fa6943a72b05ee059859c7c07bc7887b02b10f29ca812b00dc43180690f98ac116100bd492a52a41421342680e91662e9079809f43e01f282f311ad0fa82e0a8c2bc2c42c01fa3077881afb12c27f0f006b007dc99448801d080c10078422a12f223a1310fb2652621632e6078f43d41f252f00a2076fdac42d42b81a01f64004bc980a80a84ab4bc48e5307af113c3942c48c86e89e4407d8c1e280a70a51e007bac1d30b8dc64a048ec94109049e8842117723307ce41c3807cf4012c23d07ae43889d85886ed78c2a15e82ad8a01ec5fc5ec9ecaa44079004b8bb48d511ba6fb3cd22e1f71e912d07cbcb1b6203d48b41e750087436042b178458030788c2995e02a58981e45e45d0a9c8aed0f18ac1076003c81e720a007e1b91b007b901d29b8dc94a07b250ca411706a707cc87f1c6508281004981f280eb26316526f26e0bc0ba07ad87a88e41f2f07abc19aa0b917617b1ad07526b2a10ec6be070bdbd43fb25e0122912b279564077e41ec1e6df724e8107ab800c7b448c1f250e82601b5076083ac9ac2dc1f2c07ab019a71731781e312a27b07ca41c3e001d46d06bc8a89a41e6a077e41b7e07f0e55fc16a008a42cc02a5d1412680e82200e3079a18985a06a57e81cc1f41df7007907881c44fc21a806d07abc1e7f0b2071ec9907ec01e307013e0668849419a41e11b107106a07ab81e7e0b1079d898c1df200af46d4f1e21e022e0668cd077a45859f0c0b2206986c01c032640e80e707a8c3801e7d1e30bc0b9078c86841d670ed075079d50ee54a8112a77b006cc8804ec2666078c06e83d59c000b900a9735048e42079e45c81dea079c03b09ac8d028c00a900a9755048f02dc1deb0748c1bc013a1ae1ad1c9c4595e98323d1326610f0a97c63b058d87b400bf079e81e740b3071c32a5d4a41078a08fc5dc02b200b9744059c06d08e81ee50b90b40708c1e391aa06eb01b6d13fa97c62b049ac02af2a807cf45f47dc823807b88ab42e07bc010c80c1071070066c17c03fc9b42c439d9b44 0x1003081d01b2e003305a000c90640032af00335406500226400223c00206c06e94006b141a503c206e10e26423a2686c6d8ad0aa4beca888bc6d44a81ea2060bc8a01809e00147c00141b09ec01458c014bcc010bcc00cbcc008bcc0063061207066241904388c81b7c2601ae27e2a12f327a12713522c22812226e009732604ab81b6e265069aa9f194e8137f16b1ab1b9079981f7b585c89b8009d071840087cc00cbfc00dd1e70027c4e406d969e609188a81b742381a62762790ff2660698c6932dd0ca411641e726127107fb83e48f4426b1e900a9430041aaa070eaa7194e8107fa86c0ba01f721a2169078f4994d01755a5181422262341a22720fb262068fc7909b83d85846809d41b7027c7f36207fc1bf1791e7070e06bc1f7116826431fc5fecb9c7f06841b631b301365716406bfc8bc8b09c83e89841a3e17f1601e31abb8ca74a049b5be97f88d03d1fe86b5fc46f4ac81f6f00a752105f905945909a49841bb013b16b7f8175))))

theorem ok : empty (outer blk 16 700 17 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_case1Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1.H1]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 16 700 17 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v19 : CC8.value h 19 = h 0 1 3 := CC8.value_turn h 0 1 3
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2492 : CC8.value h 2492 = h 9 11 12 := CC8.value_turn h 9 11 12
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
        exists_eq_left, v18, v19]
      cases h 0 1 3 <;> cases h 0 1 2 <;> decide
    · revert x11
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v19]
      cases h 0 1 3 <;> decide
    · revert x12
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292]
      cases h 1 2 4 <;> decide
    · revert x13
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> cases h 9 10 11 <;> decide
    · revert x13
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475]
      cases h 1 2 3 <;> cases h 9 10 11 <;> decide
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,false)],[(3038,false)],[(19,false),(18,false)],[(19,false)],[(292,true)],[(291,false),(2475,false)],[(291,true)]]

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
  (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x107c1301221250a96438041f01ac21d0c6010b87438043e1d0e010a974380448d0c5942c1edb8769061ffb1a810a7cb96509048942e61ea59681b93c62b06e5318ac1974c62b05950c4241087543804906c075ecba7690616a586810740fecb880436e14601085421806e325d681754962b04023423a2262602252272331b86bb2e582416c389d0a582c10dcb82804372e0e0100b943006a2e50e8100b983004372d0e0113b0b400b8321043ea0c601a87fe6b07f9884241cb4e62b072cf98ac131b420a04372cc601007d07f000000bc12281f522222c22e22106f076cb621090438c02a1d8c1743b62b050dd94a810bdcb96529041d091ac3068402ea1cc10fecba807b2e5da41ecb876906a2e5d2810dcb8480469610ed8ac1007d47fc6987ec5f32e5d82411ad0db97480401fc1f11a31e30dcba880402a5910100a9765042a50c601683e90c601bac974a0402e9d18100fa74404ea7fec6a0436ea16011ab85a964a0650f18ac10854318043fb252010b4076c97e65b042a5d5201007806f879c7906c07b07b45c86c87ac78858c6cc6d02dd90fdcb88045c85cc5e45d85d0594385316712d0a03c02ea188144398f00a87610428d548fedba7690521344c4e1d00fdca407b729da41261ea58e8106f0873218041c1cea58a81072b4ca73a041d002e9d1010b51650ba4318050ea58a81006906c06e46c86885906fc6f86944d46986d05941cc3f6ea201dbaec9b07b261da41127edba949041d058b6e7b5ac11640b50a9621807b5884241c94d62b042b02a59520112f13e1630fdcb7804a30d00ca87004d127383b03b4f0fdc87804f4110ee493510ca582c10ef07583a962a0540c832080403214d014f723996c15001ac173123174502ea1ce010fda878042ea1d2010ba8758040261cd410fb874963b042fc3821d6592c1831960b042dcc86010743218042f81d5086010ba831806df250e810bd06300a8534050c6582c10a54318076a3996c1e65432904017a0f0160eda8769061ea592810fda8480421d0860184a962a0612a58e8174a962a042e1086010843218042e9d0e01b8c974a05d0e58ac1005a45ac5804f859c4f04c03c800000fc11330e216116c13216b0f20f30e50e60f60097623043e0026180c17c3841bd40e20a90b50ba0e7ba9c64b042a508601edc942904d062061edba85904f0620a984380403261001b5c984a041e90c6182c10fdc848042d5086010b5431805f06a54a962a0550dd8ac1bac875a041c8f07038c004ec4b81e82982c82cc3843f6e8e010fdba780429c013612712913212b0fb0bd0ae13712d1380ff0fe0af0be0bf0b10b20770a30a80b50b80b00e50b30e20fdcb4805244c6a582812bb6e9ce41edba7490428829829d086010fba31807a61cca41874962b0590b16c2ced321ce810b10b4321805f004a43c028c3f03d04803f849c2c84ac4b44884b03cc2cc2d02e82a02902941b01e01f7b6e596410a50a60a90ac0a842180612594a81edc652906ea3196c1dbae98b07b6ea5a410a9653805c0a87538054c5d82c100a8750042a1d5201edba869042a02a42e2ea318ec10a832180402618cc10a70fdcb580402e9d5010fba758042e94c601bafdc8a054ea58a81edc876907b7210a410b5321806d7210e81b5c873a06d7260e81e9843290418e0ca582c105432080551cc868154a863a042e950601003901bc3a42c02c41c81d00261d541875963b0661f996c1075321807994c4241853962b042a14c601002d42cc19c3883842dc2f81a01a4417b7261a4158d3800b30b10bf0650e006606700edb9507b661da41543fb68e010feda78043fb6a20100edba504036e8c8100dba7204036ea0813c50fdc9880403f72501283f661201002982902b580b10a20a80790b207a65a6dc74180aedc97690403725941069ba7c63b0429cc8601873962b06eb25ce810617c00aa07207d44000033c10ab07e0a50a00aa0720fdcba8072ea1da413d0edb964904259086013d050025d80c12ae7f71a8177b7190a41984c63b0661f192c1ba8c64b042a1d0e010a84318050c5d82c1001ec1e41c01b81dc000027c106206306107107b00fdcb4043f6e6201edb963904258c8601edb962904026188c1db9ec6b07b6e58241edb9769043ee5ca010fb973805c86582c1731960b042a1c86010a873180661f18ac1987c63b07b1884241edc6329061e5886810a8621806a3f71a810fa871804015300ca96704015c00ba9670400d400cba9104010000037c10000003bc100000bf0400c840810075003261841005500325d84100838032e594100630032e58c100440fcb98769040000008f047000005f07b72e5a410041802e618410000001bc11402e5d841004140261d94100000007c1000000f040261d8c1 0x1070ec9742904685b974a04ab48b4b8403a13fa3f03e23aa1301250db95480616a5d28184a973a048a4aa550e58ac100ef47a8cc830765318044e01841c8036b2aa3f33b83e93bb3bc330402a0dc112a0244a72e5d4a41b97c65b06e5fb16c11a100a974405cec5310904dcddb97c53b047d89fc2f90e594a8106006c00d8cfacec0ec8780ed04c2e3254e811c1fc9dc67c02e5d10100b9746046b41c8025d0cc1b74c62b041f05d0dfc6a01e01a019019419819c1fc027c3e53aa3ae1ba3ad322cba9769041e402a610812681713480875208041d430065325046e9027300e94edce9cea018399484241071ba9c65b07727996c1376149bc9c87b83b87c07c403a13a40097523072ea54a4184a953a049aca26e26d1bdec9752905300ee0dfcecc6b0e832e1d4a415003b194c1ec6532905d2594e81849653a061e594e811b52630b84318047b8a2c6a4993f9948241ec9732904c5d4828107e00eb0dc4c90ea0dcc684dd42e50860100ba94304c9c6cc36e50e01b8c943a04cb76e7f9ac1dbfec9a07b2508241c94e62b044d5a1733859961ae1f196c1ec6542907b1948241076543805900da04e9261600bd8de8d8cdf8e80d98dccdb4dd0d9c8ac5ec58bb2e58e410b9ecba9690492f93270dcba7804685f0b517a060a84b63b045e0025d09410097423044f5d2594a811b52290b6516748b17a8b654a042cc4904c07ec4c47402e8b304e0022c2ed37537137733a33d36436b36a33e449b42b88c02c0bbc5c17171605c84e42c45cd94802ea5cc11740b3652546ca10a582c126c6520b04ce843962b04bd836a10e012f61f60be12285b943a044cc019484c1087521807b2dd4a411c2c42a5d4e01315420a044b5d4a582c10b75438050c5482c100cc099d22a700ce4d987f4cecaf8d88cf0cd4da0cb8cbcb805882888f858459059802a61181220ecb94290402e6100123cecb652906a1ed96c113e84b972a06ea1d8e41076321807b2d8ca41a87b63b045e8025cc84107807a00b9852043f881ec248bc1e818a12d94e812ed077141f440b30a1279849621a049dc2d5054c828100bf82b81dc1e41e003312fe32b0f907a27307b07c00ab0bf4bf0ca8aeccc0be4cd82f82fc3807845a85f87901f81a02d44a0150c86011e50a432180489c78419420f62e112e0b12ac06b00498cb4c9ccc4c98be8cccbe44cc5ec1ec1947805b85bc5c04e5b0a9731804c5d942810e40e55d42c4b04b403b2e0c154b973a0419c4a100b875380402e1d48100eba8404372d5201348a402e9d58100ecba7045e48c46b5ca83a048c88d403212fc2ea3262ee2ac3272ed16f06f6458858c5903f04843fb2d20127e164745805a8372a120116aeca876906d3260e81dbfecaa045f83f6e12011a10b217100b8734042e0c860100bfbb2e10e4100ba842043d89d002ee2ef2f90f90b784b973a043d402bf2ed27e2f32f92e82e02be2ec1350610eecb97329041d0aa940fa00b974204e0b8731804a88372dd20126d2ac06c0ef973c62b0402dcc4810ef0dc97480438c3c3727f9ac106a782f81b018038018418802ee2bd2ea2f02b52e32b62b72e413862e58c424117c12a12b12c06f0700710720730e300b6325043d038f2e5d0a410097435041a036e9ce010dba8480402ea1c41ba87609049803882abb2e596413838fb2e4ca41278732960b047841e49f038c372e1601854b63b0550f626a16e4ec1085321805d4e58ac10875318054c6582c11fa84b953a072e7996c100a84ad4abcaeca88a80abb2e7b1ac127100632100436a152010fa8548044fea372de810a20feda4804cfe63109042869372ce81332d398ec10a134372d060141b320a0402a2754b63b05d5258ec10dcb75806a2e5d681b73c62b042a15060184b731a05505d82c10a8410804026822a27f26c00dba95042f08c42e9cc60123500a809a0a8889c9f099c9d89a49d47e03a8018c848100a9622040298c94100a9636042a4c86010a962080401884041cb9610904021d91410764218072e590a41) (cond (Nat.blt j 3) 0x156856e53b651c4fbc2fc8d43f8fb8fc92b12bc2f9b403cc2b0a006543704316754716846c220cb85329052c03d048c04e753856556b3f0501b03e4031951410f2469854962b042a150e01014d0c94584f4ef46600a854404056a53233e53f53c5650b51ea0e52fe36300b965504a90be81d9482010fdcb952090448610e54ac11d3a46ba8c54b04053952b56153633856453f4623e0582c08983bcefcf8d9ecb8759047802f6e1f152c1603ddb0fc107882f7b150ca41b96ec5b0404b652753f3bf1bdc6543290560754318043ea1ce01601d4032f53b5305360680690b60602e611800ba87204b00cba8504052a5305334af4ff4be5205380a30bddb8ec6b053893810a4ec91c5098ed802a1d4813af1e4101b064b7152e50c7990c4241987e64b04052e5285304aa5334b94fb4222be14d06c4354e80dba758041b2e9f192c10ad014ad4954b53dd3e14c152bb0098643042a72e1d0a41cb874390402e1d1410f03abcb84329043ea1d6010ea3fb1a810a57c18c1892f804f00a864380402a19101c643109052a005244ff4eb4f9073621e4c8681879641a050f0df82b402e58d41546321a072e4c8241075410805058c8281011cd2893d13dd38d3c53f13f4a98b477987643904b00b964504184190c8601cb9432904ad61d650ec10782c00780804b94ed47b4f646c4f04ea2e94db5cac801d94c81cb9653904527d0864218051b41cfb6e19241cba96490442a5013b93c13a91d52cd3952fd3bd2dd2d9390d54ab11a17444ae61d90a412793783ea0740a70ac0aa3323e036942836d0db87580419d1ac03b19141ec643290419d0f01d90c601759643a061e590e81317420a07b10c42410dc975804c886d6e5f10ec11360e713e012dd3910e92c4ba0afaea1d9241a87b64b049afb2d90a4100acd2992e92d138119528cb1a106a4381c527c08eec1949012cd1912e50d52c0da32e590641437006421004184c95b012c12d91ffb2e5924113e364001d003b2e8c106d00aad2c92b11f92e12dd0b91ed1f51fd0c01cc0261d1410076536045dc180cc0cd058c36e10e0100cb84504c0db87180436e1ca01461e50868146a87a421a061ea58a8107a06506c87a943a05194cc6e9318ac1b43c62b04036e91010db43180404a74a947d4a346c4a83ff0e413c26e1f192c12312323317c1961e595281ec64209042122321123325011b0021d51011e6264138011991dd1f4fe528c6208fccb0af88b436e1ce0122bcb876490403f642547147e4634a046627347447a46727522822922a4f2e588241ecb9629050a09e124c8e87ec036e61010b83f5cba9629056786ccaa489f2e1d8a41cb8763904aa10c5882c1317620a044e4aa089059f2e58ca4174a963a042a58c6012b03220dba74804ac0c92e9fb1ac117c26a33706a27500db974049a82f836dd5201225531620b06dd718ec11b100f90fcd1b90fd1b0c8d0d50d10c4be44e4da43e03bc9a003fb2d010fecb78048a029cf932ea58241cba9659072ea58e410feb988043faea20127400dba8404aa436ea0e013e0ba9ec6b04600a983204afc36e0c60106c14d8060f30c29c02a5d5010a500ed90f908d09d0d109836e1d201cb8753904ee4cf0014c84010ee3e60782e80a95218042a54c6015c5ee16a5ce813ec0073210042a5c86010097421072ea50a4185a943a04ae0316906213eb97c63b0436c99cda0c18500ea4ba0ee10a1088fe46fc5cd03bc2be182a5d0601234642afb6e54a411873e924e845801e12264365417320a042150420100e90fd0fd45b8edcae4b843ea15258ec10db854806e1718ec1ec6310907b18c8241749631a0421d042010ef0875418045e881e507f2402ba3ec3f900a98520401d4c8c1360164cb953290436e14e011e008e906c04d440c1e803fe3e62332b61436e5d601078 (cond (Nat.blt j 4) 0x439c4b006a467e6786715fa6a366a6776730a5421805480c958b0d943c93a089a9d6d8ec15bb00a8756056856d4fd0295042013f83f5271132281e3f98c82413af019959e19c99919f5180f848843b56e55ed6d96efb254ca41096ec066f66b663a8dcb5a07b2d4ca4174b531a06a37256813a43a8cb7e63b04f90067563c5af33f5763ee5aa019d59bd9a58ed8e19d18f19907e17a179c3912e8bdcbe09ecba7390488261f98ec12203e040e8c066c6666706656356716726336396384345ed0e14b73ac1f546d62662400b9734042d9033d33e54a873a0692e5ce810dcba4804bc72eba62c1ecba859055a3fa61da415a2dcafe9b0559c3729520132156713b2e94e41bac985a0575a4018ed99036e9520156dbadc98a069725ce815b2019898f19818d90d58c58d59858a50f50917d01a41a8ddd6f57947953e02c529d0e4bbc372612013715c32e96e5d2814e452456014ac8ac02884018e58cd888788b8b2eb992c147f47e018dd8c58f07821d658ac157643b752a072fa612810cb431804062c6326365bd6385ff62962b5fe6216276375ae1a20ae0dcba5804aed0ed0c42990c8fe46e8ae45f4dc51f16c94a12c56c46c5c4b52e4540372e0813e700ecb850495e933600b87320696e1ce815c5b002e60d8168294c86016818883610dc8738048853942b04b9d4b12ab21f996c14ad0610189d88568d7e98b57cd6c97d17d97f18b0ef85cd69c5b52ac1f11c86c05956815fd2aa9ee10e810a80f7fe6432907723f9ac133a0dc985806e3725281079879431a061650c6810dc871805900cb8700418c05f65fd5f75796225e95ea5a816d0793fd1a62a547d4a12b04f44f133d17d3e54272a716f066349dc7576575a7b943a051c529434a822b6e9ee55281015d97b57997e97d17fd7cc5a81d8fe868ca891e91f8ab56885995e858109038da47b4fd0741330f0a8dcb4a04cf01ca16d0c681017ed7dd7c57915cd7c17b02dd086011625763be3f706b5b00da8738044d16b4a9c9d402e5cc814f006c0dcb73804ca72df992c12405f55e45f15eb5ea5e85ba5bd5be57c5e65f656d16117a2794714752a4163684f55c44dccc45c53a0ee55c8fc819802a61c412b174598593b2e1d2413322ba859421a04b202fe16590e8112ba9b643a05698dd84ad693b6e4ca41fe6420904aa0c813b4a8c3725ce0146a42146ee6542090405b35ec46b09643180401d0c4814d5fc553e015bd50e50ac146f7b6e7996c1017982a8fdd18aa16d92c10a87518042a144201517320a0405a846000754310519c02dd4d01cb7e65b0405bc5b85a45bd5345a55b226043843c1243a03b90db97180436e5ce0156e5700f4249dfb2e50e41cb9e64b044a8297990c82410a87108040250c481719320a0436e4c6012f0015e96b95ed6cd69d6a00372e4410fd13623542d4312602ed12d0f937500ecb95048a0036e5101434ec943290449d4caa3725281ecb43290436a1d6010fa428441c10cc6d8bca1ee55281014856a95fd6ad5c95f16954c15b95c4df81c03d89b04d443350bb0b10f152433413736712f316420a044ab2e5082410f70f900ded5f15b93f95e55fd4b568969c1b43cc9a44c90890992953803c908d09c712c07153247d23568488894271285b015e16856995a93f55b94b04ad4c4ff080ba8438042f92850c90d76e3992c100b8544041bf6e3996c1066429015a15955d549d5f15a568559d5dc19d2f4f0ba872804fd836ea1e010ba8718041940261c9413f74792fb0dcb878043f6e1e015295264711f427b821960b04fdd4d12947a7f994ca413670ba8218044e2e3294e81ca8e62b0772b996c10dca87804036753a573 0x406fa77e76a7a376b7297a20e506e5fb2ccc41d9cc5bfdc95c9dc999e9cb1cb5cc1672e63a26b6a66a76f56f66f773832d736060b83c62b047984c62b0402610d415fd36000a8312076fb26281062fec976905bc8077c76477b7777227630677297276337257263c2f97d0432a6ee6ef6f073132665746aba4c63b04036e90810d39c073d6ff77977a5be67406313001cfdddd5b1dcdbf9d81de1c95cb51a4a071072317610a07fb1842417247294518c4a02e17b9bc9c94c904cc38296e5ce81ba5c61b045600294c40131a750a059c61d6582c166f01cd1ce1591dadbd9d99dbddc5cdddc0585bf5c95187fb1942416fd7226f86f9fec632906ea718ec14f217e6e96f86fc6e2bac873a04f6bcfec876904368c860112b00da534041bf6bb21681666853c62b05080076176572c6bd7666ec72a72e1720a800a974605bcdb85b9dba55b57c5bc17f1bc9bd02e9ae5be8bbffb1882415742caf10ee5ca812b96f500cba4505bd82e9086015a2872960b040290c8415a1ba3c62b058e836e8c6012eb31a720a06e9f18ac101b81ce9cef6fb25281dbe984a0403fb25410ee015ac984201be5aedcd9cd5bf5cd1cc1bf1c9dab03fc1ad2f97856b432a1d2010da874805ad41d460076432042943fb2d60152c2e642d4ee2eb0680660d93fe09b81afdaf1ab5795ad5ad16d97d0efc3cd7c15dcead5d81bc07227316f872572b0dac852b52f32b71876b46e56b32ba3be2b301bd9c85cc148dbddc91ca802a1d1016b00715a666a62c00875470450db984804ac4bbcc8b2e1d8241cb8732904e9c6e9ab9afc1e5ab4fecde12f806a06af7247286f16ff6f94fd6f06fb72972a1353bd6276206b7edb961905acd7f9ad5a90025d84c167b0ed6ab6bc00a873404de5aa401d8c4013f66b86292fd197ffb719424100c653504e899d0dc53ee0e594a810e33f0a4b983a0559cf01ba1beda99b9dbd9bfdc81c85b99ab98e614a582c167b6a36ac5f56aa6ae0a852180423ec5f20b128c66e5645310bf33f5f6013c5bf53d4ead0ea14a8137b53d987c65b06eb26128101bd1be1be5b859fdbe98cd7e947543109059eca6a76a66a36745af66c5f76ad0aa6376ab85b973a04ffc74a9096f006f167c6ec6f56f66f76bd6a16a53e45ea5e9622b4c973a042a00372a1416640ad094e83b42c18c838c39406796b736d5380fdba480406f16f200dba8504fc4b982b4da8b942ad4d806e16e46ee6b746420b2742f22e42e54f1b97ec6b0519d7b551d8c68162c2e52e40198dacce5780a8741804180c3b80c06bf6706e56b16bc6eb2756733ac26f2722ad01ba1ac1aedb919bdafdae5ba5ba98f0025d8cc167200a7634058857a06c802a1d5015fb43f2bb0db9858059c844fe63767e2be6362b70be06752bcba543904cf83f6e9601019a1a989c17a56f97e552a58e8101a9db81a91999ae18cc02a1d0810fa8748054d97e96f0029d4d015f61402ea1dc126a27f43a5b75785beedb8659057cc2a194e0101a81aa58b13dae9f14ec1ba7c65b0453231803b25941c985329043fb262010129dacd9edab8afcc88b945d006af67a986532904bf7194c42411a85ef00a86540406a96af6ad67c6ae6a26756a367667e0fe4712323313e94f462a63863237163179888bf58854b031cc8601007432104de59077331a54b63b0495e700c7534045a7b953a04fbc4c579b994c82413b927a069424849531a0406a167b67466d67a6760e85e23296303690f628b00c9757049fdd2d8c6813b43b13b5))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x4ba8bbdc65082814a707f2e100db98204bc80372618127f4273f10db972805ca508681060d11adcb1ce85ac39cd3ee1f18ac1603a801d951816fe7e46280616290afb9c643a058cda8cba463f86313aba96dc5b050c9942c14a7dc5310905be61d314ec100186d061cc183f061e15098c2c16543209072e58c2416f46f00018741310aa54182e2be00183b7ea061a0eb512ec01998186d061c8183a7e90619dd91d844f42d81c02e53cb2e595241fec65490474ed6f000a7544042e9ed69f6e5281a7db95a072e550a41879543a0418203a524b9000619c18657e1061a81831060fdfd81a04d4e009875305b9661d50e41cb97549072e5902413aa5f10096427054c8aa8aacea8dd00250c9413b5739421a05ff8db4ab436a1c6017f7eda864905df5c65882817b44af7a6532640b043f1eca9f6e4e812aa5f400182f060f5ed0183206091cbdcb0029d50410087541041852645dc99c4989e1ce45d8ac14dd086817792855276b942fcb97439040258c9c143b759321a040060a01836060ddff4182b12bba743290538c9b1ee1496a36e528133d876943b05d650c6814f44350e54200018237f9060b1ea01826060c05b4010c40c114bf3f990424123e3745ba759621a056e10c72e5d92410018277fe060b1ff1fd1e8c182100ec961040261d0c11660f507100e96430403b190c1237b97c64b04e84ec10a81c8391d65086810feda58056f2976e528101ff818227eb7a97f777a0608c3b9ec9ec43f1eb9df5be5ec1dfddf819d45cdba1d2586c16f437d15edd9e001d0c40133b7b45ba4ae2331b26b1289f88ece842e550e0137a542960b054f59fc4a59ed2e1bf407e57f97f27a47e67fe7757a93697a767967d4ac6f43797ab062778779063edb642905eaccd9dc47d36e7992c1148d8c4a100ba87004336846b27a2e45b40b8543805be1ccd9d8ab59e807ed7f97707bd77f7e127e00e654505dcc92750db870804cae1e5882816720b3676b84c62b05bb1dd89ddbc76eb992c1dbae65b058d5add8d02e950e015ab01da1ee1dddee5fc5f95f8dd90cf11fdb8db81db3fb190a4100ba874047c07947bcfe49b19cd8fcacc8a9dc99ac990c8c7c8da54b52d47ce165886813641007ec7e87737b47b57e17bf7767770b877a0a045de1a91df02a1d020112266412e0bf07437a06a1b7142a7fb188641749620a04dd105d882811ab77e5651d2c57a0301f95f8df9dee9ef1ebd6f19f9fa1ec1db81986cc5f04a82cd9801c0dd87d0291dd9d91da9db17c1dc5dc9dd41ecc77377467f7772802e61081a5b984a057959ac477b4b77790781794b45be543862b05aa97d466e60ac1ab46233d4383a84360e726443b852a0407e07be7ab6797e37aa7690f976c76d6e86b976e63d73743235cd8e9835311663b51656f8548631a05b8c36fc6fe26a7202617c07e07bc7676777a87346390f776a76c76f77025d54981391e6f43b31636f66c2a61520116c6fe6fc01ed1ee9ef9eb5cd9efdd95e9decde98032d88c1706a45c84802a58d8198db02c5db1ce9d81d89d842b03d1d9dda1dac1c403fb194100db96507b6d8ca416b176676afecb969051a10a129d2a04c05b44e5db5dbdcb9cb50db9e63b0551f3a4b953a053f0b37bb87c63b056d93d76bb2e281854b62b0403fb69011600fea74805bbc3dd4ca582c1a7ecb5a04e8ed4f18ac152c84b531a0407a97347370e40a1118985db8e63b0402ea0cc101dc9dcdcd53e44b8437d52701ea5e95dc9dc5cc1bf5a801f5ce1c99cb1cb9cb4fe0b6220e073373573900a983105ab54b9af06e8dec4ad495afa1258c6810087540053d40261510113200e653505b84891b8e9ee14e81 (cond (Nat.blt j 7) 0x402e551412fb125a8db95a046e9cdc6ee6150ca410618800668c19b7066c4fc939138d39407af066e819bc065fc1961066b419af066ac19a2061c419a1066d819bb066c019660658c19627396f356667d67c2a77c3f50816f81d93a418003258cc14ba06000c9623059d02941cda99a1350ff286d418ff6c1881c803b1894100ec635054c85abfb084241fec3209041a2e5b086c10760a44b84b30773fe0075102041dc1801e0025944010db9518040064d819a27a4066ac19ad0669819b1065dc19b0066952894ed9c81ad2f8026194c108632180402194c414f94ad064e14c8ba53fcb962907fb70ca41876dc3b06a1b70ec1a85dc3b042a1906010a865480529d28dbfd4ba15370ec1edfcb8a043b6146010ed875806164c86817fd4a34a44a501dd0197b066801967065d5989b4ae26e13f3f54fb47e47f7fc4a14a24a34a4001965773065f819a00658c1925065c41973065bc197a065981835065d41974065fd4a9966c6610076431041a819290649819256fc6b663f26afec9629042fcf8968184abc987639051f1866e5b0cac14fe0f70e1177063844653d94062069007410207b70c824147d6dc74ed9e7f512d12b001977063f81979065e01973064fddb0196e06580196d499941911f8192363a0ba77b4d2986b4ab801d904810b4749651a04025d04c1477516320a05d2544281191dc5c0bd51d029d952010096540069db70ec15777ee570c6c101d8819690658c1934065901936064d58c0947ccb9410906e53086c177b70842416aa5b70ac1a54dc3b05ed4bad1a80064b9cf01967063b81963064bc18bf065a0193d060dc0190c8c16344c18f26290a93ac56a0076534051d002e58941cb921090539e1d2486c14be874932b0429d04201541620b05189191518c828143e759641a04ea0dedc65502817b9cb954390429d506010ef0018e07f0064a81921064e81935064c01922064bc02a1d1413a34370073101042a1cc2015f206390a881ec032591c12018b92d0f9ed72e590e41c98743905ebd0cc1e92fd0d0187a4360e7a74dc3b050dfb70c42410a9410806e530c6c100192f064c018f6063dc1924064a92e3250c42414670fc6b900a9645057bce952e12e80063f01927062c818fe0648418b92212770098433072610ca414330700bd061c00063e41921062bc18ff062801926064a818fb0649018ef062d418200732818b61fe3f327426b4ecb87ec6b0480eda748043f69d201da8ec6b04a06bdafeb8a0418bf1a4eb9fc6b07f18842410018f1063bc18f9063dc18fc0629c18f3064881920063a018e90648418ae1f606ba87dc6b0418a21cfa938c8d803b2d94126a1f69fb1ac1daec97a045a36bae62814a422f236362061bf25cc4241061bc18b00018e27ae5a86fb061f4187e0018f4061fc18eb063bc18fa063e018bf0638018ee0638418f90f5666063987dc6b043fb66201d97ec6b0478418a32321eb5e35e4a4db93a0693718e81a4d973a072e4c424100973130418a6061941864342e8fcee4f14ac14e5a7d963a0538402a1500100ed965049bd9a418225b51667ee73700c631304182600dc62607fb0c4241060988b80371494107d6a93714e814e826200ec535048e365bb16c15350018b7060f1ae418ba0638018e5062b018392211ba749321a06124c86816e6a5d974a058f89852d105d9428137467553009f887f1fd98e80062fc18bb0638018b50629f2e5d8e415a146a0777f94ee7fbc653209040062b418b3062f47228060f69f719281daec98a0418210018ac062dddc018b06ae062d41831062bc18ba0628418660b832069af4bfd2f58329650fc7d8694485dd14bd295d250868142a0b40777653230ea8718041dd09cad4bd4186d55427e4c03b718c12c01d95081007541305cc72e1d524106d064005421004fdd8f83f968148829d486013f73e17f83bb061b6a1bb12c1a7dc65a04eebfb1082417eb653c42b0407630609018ad0628818a86a1061d418a3061d15a2a3b192813dcb18d8cfc015080c16363616b13e4a8ec65a07195082414243b7392d50edc5209050643c52b05c980061e1cf1ff418a6061ec18a167a061b8186d0a42ec064060edfe9fe4fdc194036a6101 0x41ab26605f6666069a19899841938064f02f820eb064e56a14c97c53e96c8ab1798aa89c01a600b95b3328001ab206a801aae06ac01aac069881aa406adc1ab106af01aa3064dc193b63f0699cc07d07c66e6e3069901a633a8160060e94f8fe3b7258a411306b0c954329040150c8c10087546061f7256810b20608428aea14ca41ba8c95b07b7f2ea810d85318042ab63b2568100206954006a881a36069d01aaf0689c1aab069e01ab0069dc1aa5063298cc1a3a101a3b060b94c8fb0a91ee8183a060ed7a58e522032a7064ac02e5d141064b96e0006a881aad068941a75069c81aa9068d01aa0069d81aa306ab81a393ea060b14c18c41a3800632030418077b72a1060dc18385e66363da882f41a35068d0de4e8b2e58864137f3e237a1bf2e406b42e060a18f951d88681425066b1aac19e50753208040069f41a7b06aa01a20069c41aa4069c01aa9069dc1a7e068bd8b09f41833060d17898c82e402e61d810098733041a32068bc1a2e3730db98380402610c41094321804025d0d8147e0087436041a251419670097544049801a1ac0183b6d94e415632c0069981a7f069b41a745b876c235cb64329043812e569d1e80069bc1871069e01a6b069841933069901a72069f41a236a95ab009652604f0689d8857fd9fd384187f3419b867ccb65329040254c501661879531a05d254c681a95b42b048d9799384eb43f87ce1ed95281063c44dc18f50095410042d55f9c650c281543620b048a4286a576d2c106aedb4209047b80069c019e7068dc1a65068e019aa065c52b4025d50417e426a06f0b173c0735785a723e5f8001a69067d01a6e0698c1a3647a067e57c41a230a87328041ad2c92cc5009731105ce54c68117a00b9535040067bc183d069901a69067801a3e068c419f44af5ec5fb24a15ba40150c4810095430047dc8e1af9ad84a019fc225739541a052fc7edbec0068dc1a39067ac19bc060e41a3a069801a65068b419f0146061a19a019ed067b0cc57a1ee801950d411e77ee7ef303067e5cd5fe0019480416b05be6fb7f00018f8060d81a38068dc19e8068f41a62068d01a30068a81a291be067b402594c010db953804cd4a5e36af579060e402e594c15e84f81b8353e47936dbb16c14ff873952b057a858819b0069a7db63a0402d90d41135a8db64a0579819bd062e53d40066fc1a2b068b41a2006884182d068e419ff068b819fd068d0032e55410678c19e0066fcc90cb6e5b14ac15ba3250eda878050f47d4036a1c815b0062c15b8182e062d16f93b81d94860142ffec5209053b72d484241fc52109054e93c93b2a5ad4ac1b96fc5b043610c6010da964807b6bee6c1d8eb94a043fb61e010019af067c1ff41a24068a419fe458d55d5bad6d01927066d018a559ed0d4a2536420a0531e74720dc654c2816270019ec0689819ac067e019fa067d9fe81a21067ed8c8c5b1066c419ae066b4bc82a90c96acd8838838d6a41a419653f937216c2c19240649d3c54e918d8943b69d6010d8a1d52486c17790c00688819f8067ad372d5ad6f30019fd067d019f6067c819e9067c019f7067a819a806889bbc19ad066a819a92ee0a633e07771695d658c6813454305aa1f052a406d01816ac29d0c6017019b598743290532f60ed8748041ec0067e019e5067c9ea14911d51d807f00668819ee067a819fc067dc19f10679019a73383ef6280065323056995f86cc193500875370435d4c601506b43b69c60100a8712061e58c681cb6310904e0c187175db94a05dfd1b51b007e7065a819bb067a019ee067cc5d92dddf55f1df94b000679019e60678819f1067b419b90679c19f2065e019f3067a019ba065f72e5d8a41437c987629041978065dcaf01d150bc57500c96250419096bc4b30054314053dc186a35488a57506b06d87db63a061db70ac106687fb708241731920b04032480c10019bd0678c19ba067a0196e065cd5b4c91d00b9623056f1cf16f418e84770648429d4c60117a064b3fb6d8a4106285db63a043b6152010019b40db94180402550481)) (cond (Nat.blt j 9) 0x12fd4bb1f4723581a2b064b018b4437620a04b14186b773ca7543905dc0ed4025d048176c0d97418046ed5076065d90b81e4a985dca943a0006c801b6c06de41b6206dd41b6f6fd1aa72406c952d82f5a8c1a3f062906e88066ae165cc681009541706176e5281009751204361442010b4001afa06d981aeb06cf01b6f06cec1b6206ce01b6806dd41b6a06da5bddbf42d81aef0a406bfd2c03c4197c5700f7068e5d802550c6010669019785af0da8518056c09cd4650c28106bbc786e57192c1001b6a06bd41b3606ccc1b6406be819296ed0d875480418fb1018b1503ac025d0c41065d42d56cea6dd528106d70006d981af106cf41b3206ccc1b2f06cc4193f06d801b6106da81a2107806bd8ba529c781bbc025d89c16ed6fc9853109044a4021d4d81129066944c48178166061c9bcb2ea5ca41a97b52b04365cc601009731204193f1335b1131b9c653a07fb194a41068ec9b41849b01b82bc006b9c1b36064d41b2706ca01b2506cf01b6206bb01b84844884a81c418bf12b1b63819647ae064e84b81939130ec521090419f1131621067bb63ae5e81061dc036a10810eda848041ab60fed848042a4006cd81ae106ce81b3c06bfc1b3006c89ae4021d508173606706a06b9418b86ff061f5fb1f0ba754804477506ac9afc032e9d41065b0196685a963a05d9418786e71dba0006cac1b3106ab41b2a06c901afe06bf41abc6c369d5201067841941ae01aa6b916f064e8ca8db97a05cddb901937061f8025d4cc16e4204fea16d8ec1061cf2dd4ca41daecb7a041a7716cedfcb7a05d76d8e810ed754804006ac81af306c9c1b216af641ab60a006add5258c68172573272672b7f4001ab006bf01af206bf81b2b06c941aff6ad68192fba87629054dd882816b26ac0648c1ab33fd060f51009754004193b72e16e5318ec1b95c63b045165419530a04006c901aea06be41b22066e5006ab53063e41abc3b6a97dc6b04894e001af606b8ca064d4032e5d41a97c63b05aca125cc681a8b754a041879001aee06b8c1af706b801af006a881aea06b901af106bec19b267f241aa607006a9c9e85c5a81d6a58e816a17a0063d91eee9d4ca4136000cb63304495f88eb1bd1bcc18fccb9753904192c0d9754806a5f6dac12210eda988047fc1880069e81abc063a01af406bd41ae806ae01ae906bbc1abb1018ea069fc187267f5f47b62231af7b52e2622063e45139cba763905ab06fd78818a8064fdd6a592815f36ee001a7706b8c1ae506b841ab9063941af006bc81aec069a019a706b9c1ab806b981af1069f01a79069e05dd9d0ef45d4a67c5f17b31642201ac1762332bf5ff6f45360094313044d57d86f002190c411a9061e45c1ef0019080c126a23413f1342ea068d0f8402a1d1812baa84dc3b0599c5fc5d17b46b822a527e5ef2a05f01b15eb1b0536002a1d4201527759410a046b17b40069b81aaf06ba41a3f065f81abd06b8c1ae806ad81ab04f4069cd9ac1a727180a90a867a141871065d0eec1a6a3b6061c9e8cedc38c4ac18736717c18f00688819e952509bac3a09060f43d01a7d0f7672001ae2069b41ab906af01ae606ab81a7242366a0f70e5547620a050ec2a1502017b26ba001abf06ae41a3b06b9199c9093aca8d4e43c98d43bc19600e8001ab5069a41aa906b881a3a06aa81ab806af81ae306aac193e065885fc680684ae99981a6e4c29028d9d41a6d5d3bcffc2f8499a067f548036e60f32b70e15545d88281061b018ff5eb520061b57ed2f99ac00699c1ab306aa01abc06ad81ae1068e01aa9664069ad56019fb4fe060881a6c3fd2bc0e10e54f0099a81a762e1001aa606ac81a6606aec1ab506aa01ae006a9d98c1a6b402842819c81a6a51994ed45f05f5990025909815f86680da88186c42178eb42e960608019f9067813f02f018347ac007432304ebc6d4ca42f46e000698c1aaf06a941ab806a901abd (cond (Nat.blt j 10) 0x45841876069d41b740629c6f818a4fc65329061f6d9681da9ec6b07b6ff1ac106dec006ee41c2e06fe81bc1bfb759620a04906efd3f43c53955f2e9718ec100a8751052fd8853d01972bac653a0419727e1001bf406906a070801bb4070a5e521564466066a818f6523150b0006fcc1c2c068067070b81c22070a01bf406ecc1c2106906fd41a26066e8c61882817b6294701ba50689818ed5f7066f818ee7ec7b71a0063442e5cc6013bfb6e5a4106db51bc1bb74f54700e94bd063b9681f0699fb65cca410097323058e450608d6a8c548731a041a257fd0668e12e4c68106895ff6e3194e81062f9edc1968001c237de06ae81bec060769620a050ed061882810a80a984180436e10601061b402e150417b147a0658818b8063a41b3d065e018e8001be406f99a381821068841973061add25886817f97af7f80658018e6064fc006f881bfd06fdc1bf106fb81be306e89706fec1ab20714c183a062f418be7a7301bab3e4060a94e1fc43068e418e0462090d1fbc5c81a301261271c4a0006fe81ab10a17eb1849849c0541bfb06f841bec06f801bf906e801bf006f881ab0581bef281ba94ef06388c65882816660fa062e818bb7a31f70648c2d441251240f843f06bc81bb20b77ab064f1eb03062d0197506885065882810f3238001bbe48187d0fb06aa01abc001bbc06ef41beb06df01be8481bf706fd41be406ef9106e953ae125882810db9818060658828106db019ef067b83d3f2e5da41067b019a42818b3062d1df001884141069e84f836a042010da840804be6a2dcc6812f90ad4a12edf194e81b54c63b04187677ea8b541a04192e1612ac0eb001bb2141bbc06fac1bb806dc01bea06f941bb106efc1aa006fa418ab062b1dd419e4065f0036e600106d8819e277306c8c18a806c9418a7fcb652904516e2819e30a7060d4183742d067ac1a251e6063c83cc2903d0bcc4d4bc800c1be406dcc0081be5069f4006edc1be006f941b3c06f981bb306eb41bac06ee81ba906eac19b906dac1be4069edda01f1da48e81b703630f50f2281970441aff069841b2106994906cf82f418a406781dbc032d94c15c5a987f0061932d4c4241a87b53b0402d50d41067f9ca87b54b043065b42806f818ea07b07c1af1adedb6529041f83a8ba83acba44b0006ee41bb306ef81b3506eb01ba606e8819b206e903065a4a068e81a3e0ee08187d48183e45d85d9c1876065a931af1ab1ad001b6306ec41ba106ec81bb806e941ba4066c42065a090ea0ed06da0193b7600678818f57630699c1972065a41a6b066d9d981a6e065a819b5001b6206edc1b3306ec41bbb06ec01ba006e901bbd0e90ecb96c42b041b660659419646fa3af876a94b05b9819bf620cba940905cfdcc6502c1067d1d943a1cc60162f876ec4b04ca0006ec01b3b06e9c1b2c06ed41b7c06de41ba906ed81b7d06ea81bab06ed01a6b0e506d80ccc8a9ce5ce01b302dbb81961067c9cec19ba066c02b5cfc21b3062fc1c81c5888ce41b333e60b42e00e12bf122001b2b06ecc1b7806ea01bb506ebc1ba906ed01b3a06e881b7a066a01b7c29bb5cdc390196073a066e42b1cf8021cc4811a4009764305ba41b2d0e506cf41fded436a0c6016e9a8b643a0418f33b47620619436d94e0100cb655072d950a4117c060b45e81865006520304006e981b31065fc1b7306dc81b7906e801bac06dbc2e02ec1b36064a5cb9cd1d2f663a73d063b8a064e090787ae066b819207e4061e019bc0eec974329044b5acd40f8081b23730066e01d0006e901b7e06df41baa06de41b710b91fe72d72c066b819a40a15e5ba87329048b1cc83b6a16010d87318043cf63b25e810fed85804006de020ac0c006e881b6906d981b7006dd82bc2c819fd068b01a217281250669db88006c9c1b7306da41b6306df01af806da01b6506dd81ba00f61b10f700cb97304032a5dc17227280ac06ca41b2a 0x418ee06ee819f6066b81a6c066ec42c8120276063064b3f2d88241069f69d6d8ac11f3001d27073b41cfb072b01d210679c19e8062c4361c86011b8a87b62b041a79edb6209041926568001d23073a41cfd073dc4f81cea073c17c019e30679018ad06ecc19ef17f1e700da852047901a780669c1aff069d81a6332dcb632090418fc063e819e9063ec0073e81cf4074801ced073981cef5660678019e1d87ec6b059d8eca7a056e9582d8f18ac10668819e00b400da844041b38169069ce9cf18ac1068a05aa92dcc68106f3fda83b62b043690420151060c8281068cc0073d01ce90739c1cf6072f41cbc1310738c1cbb073a81cf00678c1ba606dd0197a6e06a906ea802a5d841ba53109041b81c7b5e8060531630b040194c4c1662f653109072d94c64147b2fba74b63b041974301a28066b419b206fb4361d4e0106caa92dd4e815f6dfd96c1063e86e19f828c1b761ae1af066cc1ae0a73b62b0460db731805fda7fc6b07fb69da413e65b21ac068fd4bb63b2de81001cad072e81ce0072d41c783eb06aa0806b808cbfb2582411a9160001caa072d41b790738c1cab072e01cbe071a418680629819b106dd019b06ef5af5f95b152a43f3261cc42410073103048cb97109049d59cc18e33ef071cc1a353ec00b960307f2e58241eda9609041bbe068abfb6d8241064e429cce43b61ce01001caf07288025d05416fe06ae818e806ee0196d001caa072e03d01c7f072b81cad5ad0075313041c6c849753a041bb4070a818e5064cc1c2906ae5484029d4d813f23af426478301a6b001ca8072981ca2072bc1c7c071e01c7a070ac1aa806da81cb40f0071ec1ca966806688f5a923106d941b33064e500648849c1a6806ab419ef0f206694019480012a006aba9d2d4ec15ea52d4ec12a006dac55e70ea8748055f81c653f000ea984050ac1c23068aea5bb16c1201c213ec27c3a83bf471001c7f072a01c75071d01aa1072b81ca3072881a61065f96883b01aeaa73b52b04369cc6010d1cc19b51ae0689c18cfaceb04c3b71882412ea069840071b4193517600da974045b3b6a59641001ca5072841c6d071b81c2c07d070d41c34070bc1b7c4eb4a4639067a81c304ec4ef065a9b801ae306f8cca4b653a0439c0071a02fc3801a78072941c78071e41c6c071ac1c760728c1c2a071fc1ba0060b8182d068c41dcf4c9c401d9488100652060402594801069e4186600532120401d4c941531650b040254c94106cb87e8196b7e9064fc706fd98c53989982ec2f2a12d4ec106ae43571070ac1b72072739652a040071801c20071d41c7b0b6071bc2a82981962063a03aa10201067d419b406dbea1fb1ac10a1069cd4acae05cc006ff41c6b070ec1b2d06dcc1a7c066bc182f062d018e5001c3e070f41c640b2071a81c3a071d5ffc196312406a9c1afb22f0064321046e07e01b29a95b64b04183b081a7906a8818b0061f00070ec2b81c6706fe41c72071942bc1c74071a41c687fd06fb1abd8f98d41c22065f56bc3edac448883742e3070b05bc0070e01c66071cc1c6d070e41c640ae0ad0719c1bf8071c41b28065067fc288d06606fac1a6c064cc2a4372d46010dcb53804196723963b06888193200b95120402e54c8100b954204295fe1465882810095431050061d421d4420106bed0f4353f5a6061b4193247d060fc1a660794326a8060f41a652ad0734a20da841804aa418390ef063bc5912bd3f05d0dd05d4dcc6d800719c1c6306fb81c3c0a27c1bf74ad06fd54cc19bf4ae4fb067856f819a75ea0669819ee1318ec1068001c2c070b81c3a071941afc070a82842881c3b070b41c3c06fb01c61068fdfc01d81b62069ac1a7406ec4197e06289ffc18640628c193606fc0183b064b83e86eb2ea50e41201b91f402a504810da941804361d0601060c836e9060106bd50a418ae064bd39c1bfa08191806fb94b13d00071801c27070b81be606dea1f71968106dec18ab24794b281ba6300070901c39070f41c2207a079070cc1c25070f81c2c06f91fdc1be8061e82cc1a3706e06ce81839060c436104201061549621a046c80361d10100a97420436a5d20100a9540041a6c7e65f5181a3b061981867236)))) (cond (Nat.blt j 16) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x1078d81bb8001e35075f00078d0183e001e330953218040078c41bab001e30076940078bc1a2d001e2e06cd40078b4f8c0078b01cf6001e2b0738c0078a8196b001e2906cbc0078a02f80078dbfb718241001de41a3001e2d17a001e2c00c9603040078d41de0077a00078d01e2e17c001e3317a001dfb067b80078cc1cee001e34078a81c37001e33076c00078d36a1d8241001e3206dac0076d83980078a81e2406f8c007893fb710241001e22edc540904006ff81d950201001e23077f56d00077f45f80076b04900077972e988241008fc1ba9008f802588101008ec29d88201001df4577001df2062dc0077a83a00077c01874001de80bf001def4a1001de60f9001df8077de61d84241001dea4a9001dbc077a548c0076ef2dcc4241001db94f7001db8130001db7fc63109040076d41dbb3f9001db40779c1aff001db3229001db2b753109040076c1ce40076bf2d0c4241001dad4b8001dac9743109040076abd90c4241001da8062b000769f590c4241001da5062e4007691a001da36800768a550c4241001da006dc40075fd6a00075f10840075ef2dc84241001d7906e840075e12c40075dc1d7f06e980075d87800075d41b36001d7437d001d73f652109040075c4d001dab075c41d72071801da5074841d7e075c01d3006b91485d82c1005421205521d4a812f0070cc01d5094106d80021d95c106dfc1b3707a0043214041d28c54310906d50c424106ced0e1d4a81069e01c3e063b8dc151cd8c1a2b071e01a30071e612dd4a8106bb31948424106782df195281db7e65b0436dd0e01001cf2075881d76075c01d61075f01d690758c1ab5073fd00052105041a3b068f01925062e41b2406f06dc06dcd141c2347d0b400ec65505990d9d8aed9314ac106ca4c61942811e81e7001c2c073b41cfc075c41d3e075ac1d6c06c84a88563206c981c30b97c54b0419fe06ca41c6b06c98989606c841cbc067b13eae5314ac1fedc529040075c41cf8075a01b66074e81d6700ba971065e9d0e8127b26f073fc6073b81a6106c853d08b5ef40075c01b63073981d35074dc1d64075a81cf5074f41d6e070941901ce806d941a2e0661ac1e2065eca1ad1af1b006fec9cb6521904cf69d2d4ac1141afa0da7438041afd06c83b6d94241ecb65090419f306d941afa5fc27546d276001d3d075a81d30074b41ce0074ec1d3e075901b3d074c41d681a806e981975068a81a2b07389bf5e06d841bfa2e6068dc3b82e43901c600708d8f81c610f006bf41aa40bd068e81b6406dc01a39973b52b048d48b18001cbe075a01d390759c1d2e06cec1ced074d41d2f0758868c1d3c075981bfd781973068986e86946981ba400654300469869c1d94c2010053101072d9442411a072906cf41af517b062881aed072f0cc001948401386905ec1a2006eac19fa066d569c1b3d0bf06e06bbc8841bf606d941a6c068c87f89b51b49b91b0abc0074a01d62072e01d3c074d81ce7074941d6117d0749c1b35074a41d2f062801aeb06bb01a220688c18ec5818780096430041aec1b106ca3f2d90a4100cb6430402d90941cb6420907b6e50a4156c06cc0193e12743e061cc36a50e010da753806a52d4ac115bf819f787fcb5a0401d508011aa325066d8c8c19eecb65209040170074a41cfa073f01a77539621a0419e82f406bd0bf01aed322067ac19e5ba75209040074c81ca8073e05b4187006aec1839081ab70ae001d24074c41cf7073f81b24073e01d25074ac1be1577072a446e41260c19ef1c68c193c16e702d45bc1ae51f31abfcb965905127c1f4005a01d22074bc1d290748c5a81cf5073f01cf406efc19fb067bc19f0062e55d41ca700ecba405b8402ea1d410da8628041b63121063d060cd5c1b6706dd01bb906da01b201ee0621f00a1065001d2b074941cff074a81cf1073e019eb067b018b50719019e907198ac00073f41d2a073c01cfe072bc1d24073dd7dc19ea067ac18b46bd067ddaf018f2 0x14f10a2d12cc04f0839620a0404ee739620a0404ec061c404eb4640028764ea4b6002875319420a0400a1ccc61d42810028714e347e002870318520a0400a1b8c6108281001e78427650a0400a1a81e76075cc00a19c1e75217650a0404ba427620a0404b85bc0028644b70709800a1852d885d88281002861073b000a1801bb200283f074b000a1b003fb7141001ffa00fedb50400a1981fea00286500dcba60400a1901abe002832077b000a0c4036ea4c100282f00dba910400a0f40372e18100283b079b000a0e01c2000283706fa800a0d9f8800a0d51ec007be15b8007bddef4007bd8036a60810028320738c00a0c94f800a0c52f4007ff52f4007ff802ea5dc1001ffc0739000a0dc03261d4100282b77f00282800dcb660400a0800372d84100282000fc9650400a0a41fb4425002828061c800a09c2821061cc007fb7fb2a5a41001feb07fffb72a5a41001febfeba96904007fa41fab07c84007fa3f2ea5a41001fa807c90007adc02a61981001ff900eb76504007fdc1fa3fedb76904007e841e34001ff9061f8007fe01f7f07ea0007fdc1fed427001ff607fb01df3001ff5eda976904007fcc1fb8070c0007fc81dfa001ff12ff001ff2fed876904007fc01f7507684007fbc1e77001fee07d98007fb402a1d941001feb07780007fa81e21001fbc066cc007ef0032e55c1001fba5ae001fa800ba95704007ed81d20001fb3063f40079d836a61601001e7406ef0007ec41d33001fbc009875704007ee81ef3001fb9771001fa642b001fa53f4001fb107cf01eac001fb0577001f7806db000769c02dd9401001fa506594007e94032e5141001f7207090007e841dac001f7e0628400798436a61201001e3f07190007ea00261d1c1001fa677d001f2bfedb64904007dc4998007d80032990c1001f7000c964304007de41f2407be0007de002e591c1001f7600b964304007cf41aaa001f6400c764304007dd41f6b76a001f7606ad0007dd41cfd001f67071a8007cdb2ea55241001f6572a001f65edc654904007da01f626fd001d606ef001d3f0076544040074f5ad0007cf01d2e001f394e2001f3800b9832040077e836a60e01001f3046a001f31fec963904007ce81ee507ba0007ce41a3e001f2106bd8007cec1f3167e001f3c06ff0007cb8bac007bf72ea54e41001f2c460001f2cedc653904007cbc1f290698800749c1a7f001d265ed001ef52ed001de6077b4007c91bdc007cb97ec007ca01f225f9001f2d07cb01a32001ef9cb65439040073f41ba9001ef676b00d8c36a58a01001efb1b3001ef906cc8007aa4d94007bf41ef7073ec007b941aed001ef5070d4007bd41e7d001ea4722001eeb1bf001eea068f4007bd81ef00729803366b600ccc02190801001eec6ac001ee436a001e7b06498007ae32ea4ca41001ee706ff0007b9c1eaa001e76736001eafcba632904007ba01ee2069e003286b500c9c0258c801001ebe06ba4007ab2ea54ca41001eb446c001ebbedc432904007ae019ec001ea6ba9432904007ab918c007acc9bc007ae41eb3068880075cc2a60c601001eb607ac32e58c641001ea71eb001cac06b90007a972d90c64100bc41cfe00bb81e6f001ea1166001ca647f001e28771001e270d94218040078941b23001e240759c00788c36108601001e210768400788035d08601001dfe062b40077f41d75001dfc074c40077ec01d08401001df9077f40077e019b0001df7070a80077d819e4001df57fd001df4070f00077cc1cfc001df20f4001e6106ffc0079801b7c001e3f075f00078f81dea001e3d0973218040078ec1cb1001e3a068f00078e41dfc001e384e4001e3706cc80) (cond (Nat.blt j 14) 0x4fa802a191411a73e80087417046a4db0bc002190c8126e5f747500c9c5b8ad58b4ab4ac95b8ac18c5cf5cf0620036a1d815b206d8dcf49b763b2d6815b2daecb5a043614860124a4e5004dd5b8026151c14e31a100c8059cab9898ce108ce98a98aadcf80369d50107f983694c60100b975004acc34bf07e8e94ed8ac10d0941b7173d005ec5f44e0400cc8ff4e80a80a955a41fa0a85b62b041be107ed436950601548721a046ac1e3e4b5a83b72b04aa1ae10bc3e802f33e836d071f53e41ef953c4370054310043f5ffc83a832d2f42a25f800b7532057e552e54e81009531104032dd5411720ee0f646f1234b23fe42aa84b93b0428ec53bdafcb7a054a002eb3e0365071d53c50bc3d95cdfe01ef13ae2c9ccabc9d91d58cc23fb3f956b5e45ba26d13c07bcd49ccf1cb01ca572372257b57952f06ca800a0e09c0ba8efcd901c744f00087532041e3e0075437047e89c039c32662652642203390a0dcac4287076645d82dd718ac143506be0189d1fa06595ea000a0f428380b97538048b10808b573b00a6f01b2407bbd0d01af600843210428382ac06adee1718ac1077dc6c004aa4ac0f33bc4260ef4b13efba8743904b84ed8cec1c6b4e70a0bc99c7b49a4a9428ea00dca8005c42e0cfb95816bc989c842a5d4a01064012c9d0f18ac10a6d2a371d281a8c754a0771fd96c1019a41925019a019330199c1972019981ee3019941ef30029ec0a6b8286d0029ad5f4002a210649000a7ffadff1ac10029fe0a6a429b00029e60778000a7ec29a7db7ec6b0400a7f8192a0029fd06cc400a7f2a5fb1ac10029fc4fe0029f96f90029fa063e800a7ddc8c00a7e2a1f6dac100297b7b800297a0688800a5e41c2d0029784760029b5078cc00a7941dff002975edbf64b0400a5cc19fa002972067c400a782e5f2d2c10029ad0a28800a6f419e20029e70a59c00a6ed9dc00a6a6ea7152c10029b846f0029a6a97b64b0400a780283c0029a3069cc00a6cc1dac0029b26b90029b1077bc00a5fea5ed0ec10029b90a3cc00a6e028330029b80a6dc19a50029acdc9e62b0400a6a6e5718ac1002974a95c62b0400a6941f67002971a94c62b0400a6881f6300297a4b10029a0b97c52b0400a5f90d800a5d90c400a5f2e530cac1002969a94b62b0400a59ea4ed8ac1016f429a10a1cc05bc0a5f619258ac1016e81c31016e41f3e016e0297c0a3c005b70a5e218e58ac1016d428b7016d01eba016cc1e25016c8282a016c41d7f016bc2839002968b97c61b0400a4fed8b102c100293707fb000a4d8292100293507ac400a4d01ff00029330a0ac00a4c828690029310a3b400a4b8f8000a4bc1ef800292e073e000a4b41cee00292a521620b0400a4a81dfa0029330619800a4d01eac00293306b9800a4c29ee61681002930a9dcb4a0400a4ba1f72d28100292db9c654a0400a4a019710028f9a9b974a0400a4ce1e5d5281002931072b000a49418b40028f1a9c643a0400a3fc1a2d0028fe54b983a0400a3b81b3a0028eda9b543a0400a49c1c60002926062f00561071e0056075a962a04053e07ebc053d07ec0053c07dc4053b07cf4053a0a0a4053907cfc007bc01ef400287253a421a0400a381528c86810028f706bc805320a3d828b0014c41928014c018e7014bc1dbb014b93d8052d4b6014b20e588681014a90e5886810028630a3b01c3d00286206be400a18418e5002860539421a0400a2b828e706f9400a2b418b00028ac0608c00a2ac18210028aa549321a0400a2a10e4c86810028a6548321a0404f86330028330628c00a2881ff00028a231a520a0400a280c6908281013c828b6063840 (cond (Nat.blt j 15) 0x4aec28600a9ccfb52e50f1ac81f316e943797db63a052d14ed4c0021d4d014b807be0fc01ef90a4e89a8028afccc8cb4ae02a703b04a6150ace8069429af078c44f86107fd2c90d01ff50da973804ab5bc14aff19082410a9a81f83f401cf9d2cd0d85ad2fcdf4187446013b3ad4a30064207041e2dfec64090509829aa2ba32d3282b30a9ad59134610a4a01b81de4975b64b0466eb202a660f900252800256f015b53e9e5cddc5f01ae2512422060bd313d2a61b80a0fc73243ee3e6135061b8cf12e41e323c03190cc143922743c4370a48c4e836a5d6010a9751805b96a76d928127c0f2074d82a3fa85dc4b0404f42f2081d782c29ab00b3104f324ee44f92c90d973700629ce90fec4d85d51c01aba2f1566381e352220a981ab0361d460126687db64a0402a544810da95180436e94601ba5c64b041e25fc6432905ae83a02a350031082a727c082e41e2d4aa42e00753d1f7271074d82aa106ee08f41aef074c4053c1f64e946c46a37636e373074c0a948f0ddc1d3500c145a801d508c136426e3ef7fc12a1e32734760a9f81ff50a0b01df52fb07884a9c22f20639c488fe0bd8fac1afa7a50f00eb2a8067cc1836003077d05a118d398b90ac41eeb00a975204aec3941db63ea06be01e27076dca84021390dcd18919c9a0fb198c2065077f804614e33724666624a3070e89ac60b97218041fa923c06ecc28722f607a910a08c4b808c08dc1ee70ac2b72b80e206ebcf9c1af53f072e3190e810633220ba83080616d90e810b800db52f91858f41baf0a1b8bc89f89941df7750f11f81c352bc2382332ea2e92e83e1062f818c1d2d7662ed7301b10a2ec1801af10e70e227f067a8182d008dd2f4dd118030b97548046b028f22e663b50bac184f849e1cb9cbc052e1e84bb384f41e3b43700b75440434f3124007543604e951d0df4dfc1d2042a27522c6f20749402ccd4bfd0fd4ac7948952e0ea11c91ac588fb848d1dc52ae0cc8cf94ec86ab2d50ca413262736fa141d2327922a181cfe0f7001e3636d4393be23d2234b66a372a7331731b20639829f73f91aa36d96810c01ccc50ecbec4e4dad0dd2d0ac949c7848ec884ee461720a39c4074e036a1c201073fc2a6a0a5a89d48981ba106ae01cfa0f3083981d78012ac6901a394a9004fc1df387a954a049b0388bfc1d751a2008d8cb0d990c8ed03c01fa1220078bcedd0d92bcab48906ac6a0197b72c192076f41df106dd49ac29fc079b8bf93446841ae267367d0c29f80ab00d950c50d52b8ab08d52bc88d4850b1a8d8b41de706dfcd3063b31a714307d85c94eb81f3116f07dbcea029fb079b5067207cbbf1950a4167b0a90a7d802263f24ac2aa22108ec0e17f437073ec1bad2f90088069036a4c6012244aa0b40b36fc079f1bf41f352662f900d812a50b18a01b7a1c7f81de20094311053d10992ac9e451080dc643804eb89a199ce8402d951014ed1672f10e46fd26b0a28cfdc1ab94fb066ad4f14f403344284a56240db6438043fc9e81b750d87438048a81dbc0074311053b90811881bf97b73aa0ab079d018a207a9c1dbc0c237c1636f94a707cb41a29010a01964079fceb99b800e312607f948b0026e3a33a41736f200a9312048e81b64bac643a0401f16715fb073ac2985bce8003f43a54ed 0x49a85b74b06176dd281066a86cc1caaa8db74a041830d8eb74a04fa41922060c80cb754390402dd5141571cb7432904043b5314b63b83f03743fe4bb4a600b6545054d15b96d91813c0ce425d4c601076f4187e565001e01dd1c94f9384ed4da8ed9195108fdd3a11e075651f54770aab829e1062dcf846d06bcdb01ab7063e80415e0ed14a12b4e264341d828360acbc22751c19ec011c14f036d952014bb0740a0d0e5763b25264ab30988b43552b4b0068e81fb122b0086540051852f4ff91d025615601f1061e02aaa0a3cc6c40073fec6539052fddc41d211a173f17b002ad4fceb90c549d2b01a3607eb51ad4dcfed5c8371952011b657f4b56f01f21e9849521a054e40254c4810a3fd4c9d82c1077bd064c82811f5001a93a160a0a82b23011dc292c240150c4c107fd56dc99c00a20683a54284fe4a3068b41fa43b947530eb0df53e51f819c1f51894b92c4fc8d91398b227101c6b0a0b028270c292a1c292d5e723c5e207fd16896a53b17c17d18c58bd8c98a18b188c1aa073bba86509041f41c391ee2f926e2f00f10019559c8cca804d53a4007f0643a23ef42533a183071a49fc5bd2ec019481c10a08c196056a001f418d3d11e4188e810c8cf02afa0097432045fc1fee363571260060d81fb1071daa2dd0e814ff001e93c41cea4a4110813d8ce8ceccf159d1d0f841afa2f46e327a5780a1942922a74c52b0588c00784bc09d37b3e852f67f07f84f800077753b91cdc4375234a63a04be27207bfc29225e25a61029be56447143f3be2f22f16e000b65200402d94c0107ce828606281e647f1b5070f82b25064f93e81cbe23017c069a819350194345204a307bf168d3ac9bd1c0df428ff514ac1ff552e072bcddcebc1f6452907cfcfe93c11d428fb077f8a33b1721828b916322f0eda5480440aab47d948a976d8e81a5dc63a045995f803733e05372225a46b617c013991acde01f3a26a0a3e8f529524510bd3ed1f81ef757e52607fc053363723aa07cfd3b91d418340c2d2a371968113d0bb16301242d4f947c07bd55f13909a11a4dd828f8354901fee3f34e946e0a3d14d0dc41c36060b0182b37c5fa062d4182d16e00d8754059ec18b51fe001ac1a913fa00a965404fc1398019509c14bb4294f547836c3a407ce402a58d014ea37134ee01c2006fb818221b706f8c7c45d1aa8036e4c81069b84c01f13ec1f2900d95350418f800db9560436d4c601081ce00668818290e74f606ec00253dcd98be81f343233653670a2a01c610a9f41aa412885db93a0428aa066e8197b0018473e74bd4620a5894a07d0296436a3213631bd3643b126113147a26043b078dc1b290da43180429a737300da7440430a5ac29697b4daec94a041a3c0a5a41bf6007941dfb0a5b05a4008ff13a11accfcba948cbc41db90a594286f4cd912cd0e028e707cfc7bc29680c50a7953cc8f07910d8296b0a68c5a01dfa00b841c2100fe93981be800fec63045dc607cf53c004ff2ed3604af4340a38c7accecb98296107cec29646fb07c8c286b0a9f8fe139119cbfdbfc2a7a00eda840419351844ee6bc07cedbcc5d51840318c941fc63209052f55fc1f222c1f233fa2740a59004300a2fc1ca42341bc43e0a58c1fff42c1602b7fc652090402e733a42e6f500da963053e028bc1e43342bf0a4e81f340a4f41efc126ed9fc6b043b65d2010d3981c7f22f1b74390a4f81ffa42797db65a04ac54b802e2335330))) (cond (Nat.blt j 19) (cond (Nat.blt j 17) 0x122b005a44b81c51e11b45066c508d1a01dc9d53bd7942e04857814a57d55e11b12912e58c10a09b18f95d0287e2a70af6e95ef5bb2fc23922f0a6f01b81ce41fe6235fea4db73a06a76dce812280a0dd7a6a36dd6811242b5005944ac1b42d16f15851a0fccfc13ad7854957c52812d58b1090198c00dca82051c899c9a41c2c070ed0ad5858e55bd5c01ca30a1e4ac2a1318ec10a93745fa1c02615041a85c64b049dc1e7a06ab019fd3740adec1e2f0a45f0432760b06976e4e81519320a04ab4046007094aa44898916f01eeefe6542904be49990064ec1861542760b04cb8ea96f41ea32aa00481b43d3f206cfc1881a09996c54d83fd3e9798fe475ec1402150d8100854340428b94f2563073988d88d4fb818b9064f7fad8ca410a0434074004d83f17f50e51c56b54c835e80792e94bc5b2537079803ecfd90e13d978959529828265f02bb572068901e6d7f77310638018ae078b763b252812360a9801ced004d03e90dcfb01b395ab5300f946f3f32b70640cac81e00150c8010a1a01f81ceb065230004c83e02b744d0d4fa81b370f7691851f41808f82842f13c96f8efd7e56c4f2e473900975320428e00d975380437254e0143522c4640da9538041ce652227e278b54c62b0690ed8ac1199c01831f6543290429b30ec00cb75107b1fd96c11f4daec74a0403d523346a0ec42a4bc0a8cea2d50e81678061c60e548681004903a9223046742743f2a7062e16b14b853bc06ca55ed4803a57acf8c1c80214c481063b8186e0648822ab0a8bcad950a92200a0e01cbb003a039d3896b8f856f16e41827a84b73b052ed8a81caf062e07f801200e6381bd2bc394f810893816b14bd08d0ed1c047b30a2a818be17f2a50a1a42c418e00a4bd6e81d7507fc02965063a96c81969065ab63b19681953c62b041cb6003f5790b22942046d56f849752a04ac11bd5acea8e9c28f4103852f16a10dd0a87fc1bf30a5917c549c9a08e8286e068dc1bf40097430055e4ab86c07ac9e41a56c01b2226a3320a5c81d81d56b56aea1718ec12390a5b81ffc333003e42fc722543c0a33f44b95a55283fc4344695e03b80739c2b76073882af20abd42a1d4a01074b87a0aa8ab01cf65b25ad0acc81fe827b06c98296c5a73390a5b89e0296f0aea0cbd88431e7072c261718ac126606bf82d403f5feda86906976dce810a2002e4189f3f642e46306dfcb276081ce10adc01cbc1e31e25ad5aa07c342907a02b2d138002e03c0fd50b4a27547856e0610aa66306df91fde07c5694ee0b73aa5b93b13f64211f50a2b036a14e010a1f93a401d4c8414fa1dedc19380e806bd47bc7b4365d0e0100d97540418f306294a8468c3654c601541ce4064d94857f21765d281d8ea95a0429f7062adfc018a900e9018a91ec0a5d429f907fb41fee27d0a7d96849c800af601b754760ae4a95754f83ec3a13ed57c22c4ae082ae50a7e018ee3f81eb1e63a306bb81931002b9706dd0798df95e8afc65439046f802150c414a65724f53e942107ed94f538895792295754730703e10ab37e3a53ea3823f50c1fb10619c7a078ce801aeb064b80072cc1cae073ec1af31b406af029391ba073073d01d17d000a94a45704f33e737c4343e83f31e70a4a418ae5f35e8070e01cf37770d85418041fb1d8eb75a041faf0ed8418053ae1365ce8107f906f47881ae537a064a000a5381e6c3e23fa46553b4e0077a57f94d92ee165d0e8106da86f0dd06e428d0b8df4f895e029ea2630ec1ae (cond (Nat.blt j 18) 0x10abdc296b0dc9438041a6f37e564ec9f64b042c7406a72c37232c3e266d73b07e9042e83636ec076bc1c3787dc64a041c350b0dc1ae80a68018bdd8ec64a04fbd99403746794978cc861f6d0e81a7db43a04733e18fe1cf5cf12f8b9fb7f19681edfc98a043b550e0106da5536d8a8132a66e001ca706bc81c2e06bc4063b3fcda9f64b041af00fda7180401e91af0721d9fd8942aec3ee0094314041f2e3a83af1ec06dbcdb9af81ce30a9c0cfc42fba9dc64a051f1af028220a0e02c7707cb0ae0283a07394bd01f2707cbfd90c824133507cb401e51ab06e0d8847a5aeccf16d02ae6fec6439047c8af418ab2b92b50b09819ac00507bd01ff50864318043190c60106c85c5725de008654104009decfe97bc00651be1a467732366a78cfc2a6925353a538537402a653b31c1d764b54b1211340372a18107aa8563463322607fe16c11c81f6a6a20a0b4ba08e81fa8227075f01fa742175a643a041cb963c63a875c64b047a029f90dba53804eec00601b917f06253300a6432054d02a3f4af0dba43804bf198cce002190c010a58002ea104100dba860543a91c6075b14e029d90e010a8f8cb829360a8f4bfc29254a16750afd42a721159d5a4d8018fe76e4680a08c8c0fdc1d7201b17852e0a8e52952a4df8452b0afe01bd9ec197a0aa9c1fed6744bf6290a9c41ffa0d3b07b4a913e02936275065b08b2a1f196c17230a4b401761b00ec6438041d671e8072d8286a425002c2b0b0f8ca4247c0729c0581eee0a3fc1c3600b1890801ab5045e95ac52c5295ad628626065cc9f17cea1b712c15216780db621804cd0016e44bb4862237d5a5072d0aaca842c250b0e01ee90a3e8c8c1c31005b426210a8b81cb3061b805e4eda9649058897b00069a82be6063e5388c8989025e25a56216205eb52b52743900c4710a2857f41fb61fd6a517c1f92780091682cb9c01d90c010a8b18e988055295f80aff87e17f41df10a4916895f81cad0a8a0a909e818680af8c287f07b8828f33202f4578070841822095d02a361c183e0001950cc133900c6544059f85b03c09cc01858d7f18d8be01c3e067854b57e55f95e81ca90a890dc89d8186407af828ef070982c2d063cc18e206594183a0aefc35701e51e633787ec54a04bc01a65016847a0186127000343e004fd1a4013d2d3b8bccac4728807ecd7dc1c3997b754a04d8002e5d5c12a257b09ad95a4db01be90b098fe80088105070d8cf8a853ac19e25356215a42b962d5ae2ae4fb5f15760a9e02aa10a9d81f331bd004e470c607ebd3a819e15346205a32b862c5ad2a842f16c070ba5ed90e813786b2004e13e17b854e82a6071f95bd4c97f9684ad98a8a8cbb51d50a91d91e8ab09d19d16b90b0fd81fa4066e9a9c1b772b326f064a404744ac2ef5f14fd5315fd5a00a18444e7066f8ad58a56a8a94bb04d93dd7b55c829203b10c1fac07aa02bab079edac3190c824107a881e6707a982c202f0014bd7ed5f822b36272ea4f55eb5706715ab3f33640a4e97dd5e401334f45ea4725e556a07647d2819b64281818e3081ea50a1c55b09c8013207547c4712419b51418e242707b2795e456952d5f9634082909bd5dc28380a9f17d4eb8292c0a0ed9c4283a005b04c41d11ed1c08066d04064ad0991ac1e89e178d4b17e18cd0ad0d19855e028a10a3b6a76dd2816eb6222fe0a9b82a77439752a04186f 0x58dcc0a688d9cae5d99984df5db1cb8a801e3c078c81de34366b12ca73e73b739fe65439041e24195e82bac0aad8286d064fa15298ec10a6982cef43072700a7312042aaa0aae41e60bac975a041e3e07ce1068c82814a20a5b402645b00aed41eb90b09dc9802e950010aac11e9898dc4e942af557f0b286d725ce8147a72a0048908c1f6d0ae9d084297e0ae915c8ea91e82bb7002b2206dd82bff0a1955c42864009e48fc2dd9a0ed54b8c399a5bd49d093f85ed6f721ced8d95a0dc82ae976f275078c5ccca98ffcff82be40ac841b7506d9c2bfe0a1915c028632a51c28ea0a3b002d0c5010a3a802e904c116c00a431005d690c681078d01927078cd468c8281003ed0d4506fb400fb0fa2722383f16f10097545057942bd980eb54984193fc1a390ade82b7b6300ab85cadaa8fdcfd81fbd0abe41b3f0a3921f6e528106fa88eb63b2d281064d828e00789c02340f70c2b18f5ca5eb5acd1f0ff9ee5cc1cb454fc0a5b02b6c068d843ed3f46ed0948c2b777330ade00060f428a807e91b9019e206e071b1ff400f526c2320aa63b7226a80a47ab7a6073593e93e4296a0ada829be068d01d4fc96e01d9e8476f42466bb3b876d078903975c64b04b94fbdbf429330add019e00a2981c6a064c9b89fed19803ff737093fdcbc2afa0aec42aff7ae003c81ce47f67bb0abf829f67ab423009752104296a767003c02941fde981b910a6e56cddf026ef11cac1a2f7a36fd6a326b41c942ca902a1ed0ec10a2d13e8de000ed0a207c06b381fa53f21018b50a3bc18770a6d81cbf7a36fa6a046108ec0b6b3522377003b098c8a42858c8237f07b06a35e882b6106bc0de41aff3f20aa843738077ec1f4192a06906ce800eb2622280a007a069301fa33f00818b3068a829b40a580fddcbde843213dcdd5ac428b13ae6ea066e1cdc1dfa0638d0fc7064a418fe063fc2ca47f83fc762230064a0cdc00ea26107f0790682c28ec07e88fbc18740a6cd6b5dd81a29072f0293f4ef3f672e77b7a06f767d009643104036a1c410b29070b2848a419b436c06d06e6e785a731a0418bf06edc573385dc64a05af0ef020abb418f9063e9fccfddcf48ac1923332002af10a6e1e81eb508007e87ad0a6dc03a60aab42920067f9ac53bc2875008e47fc1dc1c418030a6ad5addd76a7992c1070d9a9c1df03a4002f8fb1c91dcddd1dd9df1bb59cd899495be5bfcfa82ae219abd41402a1d0c1a87d64b0769f992c10b1d801f92330ba6226e966f77276f3e87206f56fb3e67780aaf9d06582c16aa3cd89a80cac1dea5205646a90aaec2ae50abc54fc556100dba80042c73eda7429042bbd00a7412054c018ea2401f422e0b50b76f06f43bf6f63e10aadd4ec28760aae5a942aed76a33e00b943404c981de54fc7235fc5614e2a5b943a042aef7b96bb6b077e0a6e443e82ed081d335660cbf8bbca9829a8002d19f52841a2a0a3981da5565853b62b04bf0bb4a9000a6cc1974a84b62b051f801ed5360a1dc2c6d46b0b1a41de60709aeb250e81fec94290401ea2243345720a1cdab072fd076f13cdbe9ed0369c860100a732104467900a7423069d2d8ac13fb4be4f70a1c01a801e51ff32f56d00a943204286d2f7076d9b81ad02ba33e9a87c64b0499828384f44f0074840372a1014b106632507ba4286c07f9c1dba073e01fe6076edd6a50e8143f073e19ed9e41848a02a390623fc0024e8073cc00a21f91bf5d13ae6e67337386af4a65ae)) (cond (Nat.blt j 20) 0x13302f66f17bc73f0b0958f58fd9919ed9818a96edfedfa9f9419374ff07ef82b6e14db82a2e0ae89fc97fd0a4372a16014bc4bd73b07b9c1ebd079baa1f18ac1a87c63b0429e807df9ed41a210ad951f09199f01a29061d81ea756c064cc1faa00cb0bc9bb5ee1cec2c2163966c0adf12c029fc0a88def829fd09fb97ed0952e9ce01ee407ae82aeb0aab41af60a7f9ed02b7167b0ad913a02af00adfc2ba30ae8401b47bd6ec7b773a0b0a41af30adc01af5060e8182f0a8802aef0a88402f01b36eb7b67396390b2bc29b20aec818392c2aab099e82a280a1ac1af23fa06ba41ae87e4063d42b7a065841ab800ca4bbc6c8a6ea7b57380b181ec429b1060e0b89ead481dc02bfe63663863d6747f47eb42273007b841eb7079a018721cd9c24ae4b14ef0b2a401b13667e27bda54b93b053d81fb54b44b50acc02b3f0a789ec0293e46d0d9d81a230af8ae0f24ac10a7dc192c3b907e8c01ae0aa982b73066ea152e4ec163e00c8cba46b1b91ebcff01eb107aedcc8af1e95ca9f9429ab060c840aa902c3a7ab0afe18c18c99b9fb998c27bd7b80adcc29f307ec419790a7e829f44b10acec2b614a73f63f50ab9c2b680a7d42b7a4bf6720ade02b7600c8836316364a7521061f53a002950d813bf7b04a5006a5edc2d7e4a60afe401a61a82ff2e50b20b413d6ee5b407c77f0b0b98fd1f42ea152011dd942ca37ab0ae98182e06b8dec128830b29ded42a694fd4a400b8744042c390afed8a97acfd81eb50b0a03b42d3f2c02e27637a9060b02c337a44f962e0acbc2afd5aa3f05fd0add19adef99897f82e9d4e01b8c973a042baa75a960a05df15a93d42c75005fc684be0af82ac1d428b70b09d6b5fbc2b44d97bdef59802d3e21cd150e98ac10a898d801faf27a0adfd1f5d0e98ac10afd0297f5e43ef0b4e01eae07a8ee9718ac10b0801f3a0dd804fc1eb243a752a041eb20aa941eb353600ae72e90ca410afdcacd7d0ad402f11782b717a5a66b077b5e80ac902d377b60b081dc5fa1ea5ea1e990d4197671e944079c9bf0af01e7f3ea066e02bef0b4ccaec1bef066b429e80acbd1d5e803cba5429049f980aad029e64fa0a794183a7ff3e527f00ad41e7d3ea0a5ecfa189cc3c1d7e005d45dcbb8ad1ecd97a26ad7780063207040194c1c14305bd5e30afedf8c19a76829770a5e1162407e909075ec184c429062a74c63b05db47066cbfb6a5a4107a890e5d36e4e8184db93a043fb5d20106a9f5fb29681063941be9069d10a4016e0a5c0297100ba750057f01d7307df0ab8506f881ab31829bb0ac8952a4c68175db93a05fa802a75b807de4ab01e6f066a02d232ab00eda74041bbe06abe1f6e96810a6d82a6c54a621a041829060a1d76d8a813b200594a882bba5b3065dd9edd9802e9514100a541204343e76906694a941e68066842cfc268082a7e0a6c139029af06091fa4ebc9a402a57bd3ae268009f9df436777625af76b0abdb2e94ca410db881e65065cc197e06ed4a8404657ea0a7e0f840141eae3e007be829f70a4f9190fd070abcc196f87db95a04013a2b32796723f773d7785aa0af88eb01e6b079841e603be0a7d51886065f9d880294c481436077f06d41e7184a753a041e6fba7c95b0520a4e429a674a531a0401352ae27466d7383a7078f01e6657d6ba3f25a65a15a50aef57b81f6600dba5404029d5001a54c63b049a018b900dba7404293615cf42ae842d077da1f72968106bcb63f2d6810fd874804012d2a626c12e66573037f078d01e3e57457d0aed4fa50a82934068d0297d738062f12a419fe07992176e8e81004b4a909a84ad4e570e267472027f673 (cond (Nat.blt j 21) 0x44066562003065063cc0081902aee001a81981881bc187153e18a6616ae14187e5675840729c37b441d074ccdeb63ae92810e7001841b4180190188186f0dce84061f159540a8c01c647612aa5660afd429ea7f32018265e94ea3bf3e53e04ac001801b1f06306109ce4186e0c187b5644c2a2f0718dd80aa55942bf40a7a46063d418254e9001a98061b42199a81bfd73c0a7c018317b401e0667c188181a37a23d0695c1a01964061b0182b0b0f02c3e0acdc46726691b5063fd7816f01aff0da751804196e7ef16ba75b64b0407819c18767ac561065cc075908f359954f81875012682a2809991cd829ea060ac18b17eb7b04290a788075844dd196c190eb82a27070ec1db37316bd061cdce018282a13b953d0afb029e17ea1019704e17a907ae818ed23f7fa5e04a80a3d367ad9281068fc2a633fd270feb62090549407018503ab3716018700a891499ff94c1f954ee1f6a528139d76a5281071dcda81d230fed7580763b29281a43c62b042d41f3ed7eba4a051fc0687443639727061a5380206599ef54d1c8c29633ed010319098e1c992fc18236eb56e7fd112d9e805578060ac1af9069dc1a607ab077d8fcd7c8015ca4192f06afaea1d52410acec29b30638818217a77740037a277b4bc63506080192d06af02b3a0a2c418e17a677300231eec18be3e80a4f804543c630d9130a3ec28a0078e01f67071956cd6b9691eb9e8018e94e25734f5060d8036a5101064fd48829e50ac9df1762727ed33e062f14b418b40b7e41860060f01be5269071bc024d899b4021a9403888c2a2500d63000e1ff37000d1fe068e80307f4de002c7f019e900a76900962e00862e0076ad0066e10057270045fd0035fe002626019097e430a3a0c018e01e63007c87c4cbd7201fa607de81f3707cc9ae58802a670b19c28aa4390a89d6855cc182306081ff9de9de5fd82bb90b5945074f81eaf0c2df907ab81ef7061d90e3b6bf26c163400cb418734f5061cb2e1c4241060958ac5e801ee32b07dd82c6357d7754a85fc0a88c28a66b50c1d6c0788dfa93942df55bf4f3061c001d4c481060c418270609018230758c2aad0aeb01878060802abc068841cbc0718801ec36332907dd02c6157b77456d062b82b720a28c1f3107cb0186b4b206fcc1efb062b42df34324e34387e80708c03283621eb40681cc52f5299cc1ee018367a37717206ff7726fd006320005fb9fb5fb01cbd0a8fc28a15765777a972b072d028a61750a1e5ca41864077bd1f54b12d9f841de6076e401e8326383d5fe0b942dbd7796b44e52028720aaacd0b7c002ea11c1070941df90b2c41e3d5650a2ac18aa0a6c88d0c836bb2d281daeb94a0429ae0629c031884c14320628b6bfad281b43ec2b0402ff159ec5ddca11d5ee52dc3b9fc5dc870b6d93b93a4187006099ff1fedfe14903a8187d0a39402550c810a39c36150e0173c00c9545041c7406e801bfc070a01b7e00bec30b6c92c1eadfb43a8ae9aa52e9db85cc28a50a3ec2061d13951a9fddfd01de3075d81c2c00be82db10a1982db20b7901dfc078c801717220e65418e02827eb0aeeddbc296e00cc86e5bcdef9d859859991d930d2dc18ad4f83f07b00b2c80150c8414b94b50b18001b9 0x400830724c197c00207b5940710bd0026a2001bc1fd40773ce0760a207c0a00793ec3b26fb062c5eadb902bff069c54c02c3c1370c5981aa606de98901c7052f7f4061fe576a4e8156e18e9c1c344e53a816407e8c1f37012441f41b4c0770740a0062bdbe41a6f0aff44d5ed41aa37a952e0c187d0b0a21f6a56817fd4f4071b4d881e270aafd0e4d91fc400752c1cc1bc1c4a07e2703ae7a70b0e02a74061c94ac70aafc67ab21885fc2136a4e8106e9d3a019fd07dd42a7500e076079069201cc1c018ab6f5069ac2bf9131569070bde954a81ce406a9c1aa0d8eba5a046d04bc1aa484a531a040073181d8198507006c06e079062a1bc81a680afd84b9e882c330aacc1b710aae82c216ee0097531055981cfb7a5061d036a5520185da93a057e5fa00101876003061e000c4073f40)))))

theorem ok : empty (outer blk 22 700 23 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_case2Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1.H2]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 22 700 23 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v19 : CC8.value h 19 = h 0 1 3 := CC8.value_turn h 0 1 3
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2492 : CC8.value h 2492 = h 9 11 12 := CC8.value_turn h 9 11 12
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
        exists_eq_left, v18, v19]
      cases h 0 1 3 <;> cases h 0 1 2 <;> decide
    · revert x11
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v19]
      cases h 0 1 3 <;> decide
    · revert x12
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292]
      cases h 1 2 4 <;> decide
    · revert x13
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291, v2475]
      cases h 1 2 3 <;> cases h 9 10 11 <;> decide
    · revert x14
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,false)],[(3038,false)],[(19,false),(18,false)],[(19,false)],[(292,true)],[(291,false),(2475,false)],[(291,false)],[(2493,true)]]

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
  (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x7b19082411270065427042a5c8601ec62109042a508201b97c32b04019484c11220a5759432a0421d48601cb87549043e55ec654290402290b7da9ec6b047a82a58ca01008c47f47d48982cc2945803883fae62016175830b3da8ec6b047982d001ea1ee22422323c2372312202223c3e801d0c4810fb06a1a21a41a61e200964300402590dc168788f321650b042d43fc03990d4106a0db8758061e595281879653a061d6592c1c65e64b0594c8424107542180419a15258ac106749d006f08bc7d87887d43cc49c3c83d04ac02ea11c10f70fc0feb848043d798c84241b87e63b0401e71f11ed1bb22922a1bf1b71ea13c1eb1fe2241bd1f00fda878041b836ea1e011280aa12d1af0842108040150c901007432407b6a10a410f2854963b0438002a1d001006321304018c85410db85480438c3f69d20107a00631030402ea15c1cb87619072e584241832961b0436e0ca0100ba837072e8c86413c4d02f2e9718ec1b85c63b042a1cc60100a532604c5d942810a52108072e594241849652a07b19486410a1ba8c65b042a1d4e010a85328054c9d86c1007986983e86b83fb19601b97ec6b0769fb1ac10db97580429d94e0100a765405d5258ac1c653219043b029d4ca01cb8753904017a13516a1a21bd16c1ac1721a31a400fdba50436ea62010bb743fb686010feda48043fb696010feda78043fb6a20100dba1204036e908100dba5204036e9c8107dbac431a044b9200fd9840403f6a1812002618c4106a0fec63805d0e0d8fec6a04f0a863280403618d010a8132a4d832a041e0016e1a71351a816f16917c1a20ba0a8281ec1f0c34e12b3d0876932b05d06b073581f460ac07607621080570b1cb962190570b1a4d962a058d9fec6a042c42c82e82f82cc2f401a2168441dc3d43aae1f0cac1005bc5e85845d068059c4b45982801ac3f43fb2e2010690fec98804e681c41c802e58d41b96c53b06e5bb0ec10fecb93109072e4c86413c2a1d0a01701901c0194706e074427630a0450a54208041ee976e12810e8b84c32b04016217312e1340a516716dcb876390403b25941cba5429041ec2950420107b87dc95a06e1f196c100ec955041e829c28c2981f0012913116a12e13f132874931b061d24cac10af0b00f00b10b20bc0b3b94c32b072ea50e410a9421804012a12c12b164221d258ec10a743180401d0c501ba7c64b0429c03190dc10a8ec632190439400eb13e0f10fe1211241250db8748055cb87609058281eae1f18ec1ba4c63b042a1cca0124c85d82c11c00e41370fc0ea1240fd0f70fe0f40fa5c036ea0010b30a207a0a8741804d0fd874805034e2c1f06849632a041c02ec1c42908420107200a432406936d8e81004bc3d03883d83804b83c048c4a4184828ecb96309072e58ca410b0217630a0505d8c2814124d655761c65a0620666c194012a0f00bf0ef0bd0f10bb1290eb0fe124701b802a1d1010a843180661318ec1984c53b042a108601984c32b07260c8641c987639043fb2ea010fecb3807261c8641008732105f004210204150842010a72108042a104201c98542904029cc901008541205307d547632a041e42a1d5201987c65b045ec654190403b1954124dcb9653904b002b42f43b03a800000bc10b0a8fec6a04e87db65a072d950a410a86548042a595201c98653906e5bb16c1076531807b14c4241002c829428b2d8c8241ec63209069f6d8e81dbfec6a0400a607dcb3210905287db32a054002901ec2802f028f261d064106100742100429d086010610a87218069f6e5281879432a047b94ec3b049001d81a81cc2d01f01ec1c915565c03ea1d01a8db93a058c9872090661f0cac100eb9350570fa720807b0c84241eb32109069f6cca81dbfec3a04006b7c2a82901f800000fc10a807006fc987649041d908601cb9642907260c4241cba87690403ea61010fa9648043ea0c6010fa8748043ea1ca01cba963906ea318ec1c987429061e58ca8107421080718c842410074c0372618101306900fdcb404048194036e610101006300db9820403818436e6160100c7c36e6120100a7436e60e010086c36e60a010066436e60601004680372e4410000003fc1503f6e620100700000bf0400c841c100414010c84c10000003bc100000cf04010c84410075003261841005500325d84100838032e594100630032e58c100440fcb98769040000008f047000005f07b72e5a410041802e618410000001bc11402e5d841004140261d94100000007c1000000f040261d8c1 0x14201f31312b33315976029803fb68010662765052e0ba9ec6b06a7fb1a812b10feba8804e9003fd3f342a42b3a43e33b93ed3f242c2725059c6a06a4ec86e4598bd46946846987b818449403b18cc11a93a837e0fd17a1c1e003f98d41da9fe6b0761ff9ac10da9728054729631a0404234243b83b63b23ec3e33f93eb337859632a0436e14a012f10d8421804ea05d46bc5c81b44a46c542bd1a11a6b94e32b04684cb363ee52811a11a7b97f53b046dc69c6a3d4c842411b31a41a91a800ef8fecfb8fdcdd4fc44d8eecff4ea8f88f90f8cbf49fc6fc03ae58c10fea9880403aa59c1409832ea582411351701a61332e217213b2a016e0964318045b83bc3e07e0e807b43f49b03f84ec4f46b836a4c6010ad178234721960b04b37387a931a044cc39c1d8361c86010f385a931a0468b63fa9e810db8518045c04de9d398ec1b85c64b044d84dc36e9d2011721381bdba7c65b048b48bc4e43fc01e51b000e80fa4ea0ea4eacd8cf80ec4e88de002a5d8419832109047c81881c803b299c137a98c82411bcb8ca63a047061dcae63b07b729824100a960304c86982c10fdb8ca32a044f403a6ca9e63b07b2a582410ba9328043e4037a3bb3693bc3a13a33793a206536212fcb8764905a335076431807b2990a411c4e21ee99281167dbafc6b071938cac1c64fe3b07f8c8424100d98de8ec8d80eccec4cacea0ce449922a10b84218044c82ea5d201eca976904bedca76904cb8ca74a05d298ca8100dc8af8e80e98da4c90e84eb0d8cce4eac9fca808c08c6e5b28ec123123360bf84c4194aed032e00a96330402a58d411efdbfecaa07b2a58e410dca98807b728c241edca6390402a4c0c1b87ca6b060864c2c10db8718043f21e588681b8ca62a07a988424100d88dd8dacdc0ce8bbd60ba96280436a58a015402a595015c036ea541dafec9a0562271c4b4824a4003253673332ee33c2a837036a3653763743343752761f80761380fed988046e81906ec6e418c9a09a47e47e87ecbe07f5dc53210904b9c3e8e009653104a8ceeda9539050442a548601b95c32b0436e5520100db9540471241fe87fec6a046a03fb25e011ef0db97280725c842412ba0f8721804032e36233c2f536832f3262bbb96c32b042a5886010064210072e5906410a96528054858c2c10ac1cafc1b81c540b50fd06f1f1b75c62b043949b002dd50810ac0097540065f6d528100db97604032233b3232e92ed2af1351bb1711260a85218044a2e170cac112a13c0c02f63202ea3382e63392fa32d33326b1b317e23d23e2e01331b4854932b047c06d0215042011fb84a962a05d2a58a811e4184e029d8c20123f2b11702601e826226326b26f26426e00bc0aaccc4cccbe8bd8cc8b80bd0b98c9cbc4be48cc5e05e43803f6a62011b4483ccabfb6a1da410dba8480436ea160100fda8404d2332b512812a0084324047ec7aa12a58e8184a973a044b07bf2ea58a410a0eda9619043a3b18c4241849653a041a803194d4116372ea7196c11b916584a953a041c14ca586c1541c402f33202e52fc2af2e93222e82f62e02220af1a40fecb78043fb2d6010e20be06f0064320040190c8810fe2a60f3321610b043949e05e42cc03190d41ba9c63b044884b6ea7192c11b5b94c62b051009650607b6a58241eda9509061ea58a8185a964a042a594e0187a965a041941d83841806ded5318ac10a9532806dd718ec11b8d95e63b0419c036e55814036d5060112900db97405d52586c15802e72a02762bd000009f04a98ab4abcab8025d80c1821960b04c86582c11ae0610fd821805b87a932a0616a4ca816c02e1c90100d85240402e5cc41b97c63b041b6176e5281db7e63b05d0f96c21d0c6017dd2594a81749653a06dd318ac10f800c6525042983fadd2010db7548045a6dd798ec108753280402b02b126523f2702792781e42a6009763305e2370710096322045f801d8c8810db8728043f61ca01cba9649072ea596410db932804021084810a97328042590860100ba9370436e086010b0b8c632a0403b18d411f63c21d08601749632a0436e5d20185a974a06e5f94ec15821508601e5321090511a70765328042a5d5201b97c65b072e5d4e41ec653090485d4c281009cc9d09a48cc8e08f32ea5da41874a32b06e1f192c187db94a05c00742120403190941) (cond (Nat.blt j 3) 0x53b54bd4f94f14954853f94912d93ad4cd3fd3f13c4c807a8b23e3e043e1e90a6064602a46f4d3003fa9941245d038081e61734e43370683b80a71ab23100b432407b2988641063479fe63219042986d42d829c6b05de5d298ac1b4ca73a042dcae42e6e5f98ec1012b94d14d94a93d138d3ed3f13f4ee05f05f4fed0d88d8df02e85acb8c4f88b4ab0ffc4ad2cc9c8abccd92f88a0bb08ec8f09e49d4b94adcdcc9b04d0ad49f09f49f85a0a80c94ae8fa8a90dd89a0a8805264e45335354f54f652952f4f34fa4fc4fb3b70fecb48048d10d06fc7801f0e17a4ae4af686cc03b2994100eca6304fdc03fb68812f300a976504d0be0bf1b93f91a51652a90e90ea2f04ad87a964a043ac8a0bdc3b48808849d43b89c8d848908f08b9d2a58e8136b23c23d0d8431804ac403fb6081d8fa74a04be8dac03fa9dc1278d8e754a079d7d8ec1013e12d148539403fae9812e812b1c600ba9600402ea588100ea960042c6ebfb1a811ab1771370e2013c92b939d1e53a14813d53ed3d836e1ce01987321904036e1d010db732804f8436e1c20100feca404af5700eba910403b2a4c133f17400ca98206df2a4e8137a211f82d084201879210a059b4ca92a0402a484c1b96ca2b07b7288641011f52ad2d93bd2b92dd3913a93945c4d263a932109049983724ca0100ec9350518069ce985bc036e51010db421804416106e167b4ca62a058868c2c10139d2b91b83fa98c84241b9ea63a0404b64bf4724e44aa4ac4ab166879421a04ea08dc03fb29812a50e800fea93043a7faa58e41fea942907faa58241fea9629042c4ded1921d258ac10b743180518edf2a52810f11f7079ca9f63b043bc7e004aa4b34314a047c4764774664b84793b933b1b927b0be0bf0e006f4602b5067744c85883c8337d376371131ea9320904047e47a4b746846a4774784ab4b146446c47d4b54750ee2b11ab43e2b33bccb87629044d4cc4cc8a9cae193a42b73f42bab84c63b04b88af036e106012bc008532604214842013448c3d44882ea5d60100ba97205d4a586c11e50db7528047803eca9659047d4046d1a7360087531807994c4241531960b072a7996c10ba95380404a64a047a46c43b4333fe47b4314674392aa2ad2ae2af125121b8ca97a043dc38b72bf9ac1b8ca73a05cc6982c1fe6310906125cc681a97e63b0403f64730f80f50f90fb01191180fd50b91f10c90f50c10a918d1b09dc5c50909e4e889e0df4bfc5f4b8d0802945d07cf2ea5864136a27a339832960b045d49f4cfc233d32b06d06e2fe06f3f2011850f4fc91e11b91810e0025d84c12bf22627316d37e1742a633f17532d00873260421c84201105a212a5ca81173cb97219045ccac86ac78cad478469c047443a3f12a92aa2ab2ac010e90c51890e50911c90811cd0d0e9519d1b473ee26d3fa3783772036a592010fb0fc32214d98bd8bdcbe8bb04ecca8bb44f0cd8bb8c844f4df458cfbc36a1d20137ddafeb8a04c92e1fb16c137d3aa3a63a937f010c50d50b1084ffd1b50b8fed1b8e810bd1891a10d0190842013e80ba9648043d4998580fcc9a0dc499cce89a8ca4584ea89b8cc04f49e49c8cc8fa49e89f09f85e859cc80a84a88a8ca9003e343c42042c42b43046546b43f3f8432431460429708b41c01c41c8dacbb45ac28c9d0381b0ba96380436a58e010a96308042a58c6012270f0225006310104018c8041006431004fb08e7d8c8424122b07826acb96209043fc9d0efe1ea58e8117016f0e90dba828044c802e1cd0122e17082a961a0616a58e8113c16a3220d85328046aae5718ec11b71bf32400d8754043b363ee5681b8c732a05525cca81d8fec7a06e5fd8ec1dc7e63b071d798ec12700dc7548049c8042b4223a9 (cond (Nat.blt j 4) 0x401cc84c1327610a05590cb489ffb18424157f569854972b047daeb98a06a36e56814bf0a85408042f552484281b92c61b0400da854804036a1081a85b63b043fb612010d853180763ae5681017ed9b0e957918a99a98fd9817fd8cc384be03e1d520187fed6a0403b58cc1a75d63b042e9d5201edba769052b0800cb975072e5d0a413ed3263eb0d9754804bd4fc365fb1ac10f5238228374849532a06a2dd528153c018e58cd8fd7f58942d05fecb96904efcdd1a3be3aa4a943f47adaecb7a07fb18c64136e00f0805f862d62062762e5fb5fa5fd6395f562163463800fecb40403fb2d810e90f40f80f70af0a5cb9eb6b042a83c963019cee11d0036e5c8136c0a253a53b5bd430525067731960b0403725d811384744301783b437b32822337c57143526e572069feb6529042d50dc2841a81acb06d3aa06e0650700a5341d039439839c1f033c2c02cc6a512210aedafec7a0405ba6300dc8748050f87814f321f98ec1dafec8a042bd0c42cc062c6205f35eb5fa6215ee5ed6275f05f462b0f00be0e90ed0ec0a407a0a074eb91a8d8de1310e8079314c54c96d109d3f1c46d4291713ad374321cb9fe6b07f2d94a4137356842c2655690600ad42f079062063b84e63b07f2d842410633a00646edd398ec106507a84ba93a041a02e42e82ec1c021b75331b80a842a0ac01792a36e5e810a20a517bdafeb7a069d6e4ec107e018817f17bd8857d57a55e97817d97a16b56fd8882f4372e1e01ecb964904debb2d90a410b03a02b50be0bb33b22a3765f2e7a8ec13f3ea3210904ef4df568cdf15948aaa1ed92c13ac00cba80042bbb2e506410feca88042980250840143e0db921806e728ca81cb9e32b049887b372bf8ec106387dca6a048f08ec05f05ec5b95b55b35bf5b25e65b05b85e55f15f20ad782b828c36e5ce01732960b04c983d02c01e90b4dc418dd0670af4f44f55773ea4bf46b3eb4303ec1343703372e44e006833852d3f122a52e0693f479600ba613041c4014c85414e12d4ca81fe63209072d798ec1cb7e63b072e798ec10dcb54804372dd20133e84db93a06936e4e81932a61b05642c54ba93a044076303068dafcb7a0418c1893b8ac805b40737052c4dc05ba5b40a0ecba429041b002e9d0012aa016c01bc1c01c5a3e016d074016ed5f16895f56a568d5fd6d95e54d16c15e96e96bd306d33d5633b8324781eccf0ef4f83b2d842413b52af0761c81f5241ec1950d9332250e4f94f80ff3f84e03fb4aa4bf27129084190594b074a4db92a04b4223051f106706c06da72b61b06a12d8ec15924c1be9d6d8ec116712d5005765b05a95795735b45aa57457d5b55b64ba3b006726c2aa0710dcb848072e7a9ac107333553b3341ee84ba63a076ebf9ac16c4f0025c84c106a84db92a043610420118eacbdd1cb9ec6b053b01b8fad2ccfb9d27972a961a049f8348b3802a1d8c14b8016a95e15c95b96a55a56955ffb2e596416ccad4c4e98bc8c06a51097b2d886412f000b6525043b0f952b4fa018c19c3f69ca010da754805d75a963a044d43eea1ed96c10168968f69ff9ac11c3f6a1201875963b049c12b0057956057353d6c3d83df2e7996c10db953804052f57053a849531a0429d4c601160a7db95a04057256c57653f4f05773be4ff60025d88c118747d00a7624044ecba76907b2ea5a411a7260014d94e95c55814cd4a15b55c959959d4c7b2e58641872961b051dcd0f70fa43b2e5da412f14f72f04ad402d0db0b0dcba7804372ea201a74b63b06a1ed8ec10fc0a87408076bf2e281749210a04db3b2e48641a7db92a04056053a5274fb5664f356552c52decb9609060c6582c10db831807b2e58e41ecb962907b2e1da41cb8e63b04ac908d39428ccd13980 0x1cb953090568c488682e5f296c1ca5310904e72e5f14ec197b653a065ee94e814a5ec53209072d94864177d5f0671dbaec5b046c98a19c58ef65bb16c1a97b53b0613658a810da97480468f6a7b16c106387a953a0429407207b47e87b57a17b11246b7b9651090579d39d384077b7ad77d7bd7ea7e06fe7b25250098751055c43c06c51dce00b9876045b6e5f29ac152c571204ec60fffec65190729944241dbaec6b061ee9968101dcddddf89eadbd9ea9ee1e886a91c03cc51681a35befec6509043d16ac3d43d87b407a77a37af6f47a87757e00e70e623fcb65109043dc365cca01164d97eb6b043ac077977f7ad6f07a377c7b27b87b17ab7b37a47a57a10e20eb007654405092d9318ec100c653004032d8cc1502fdcd1cd40259500146bcb9510904372552010be1e7538732951b0419ce5e80af101a01989a403b2d8410eb6328049a43e55f01a96b81b52a0598601e89eb5e9dea1de5de9ec9dd9d81ecde98f00ca53305790c0f326400ba87504a0f60ec6328055e1cdd6a8bd12919d213718e81161d87ec6b04192e1f14ec187ba53a047e32e94424100ba84204e01ea1db95d13c53bc077777b7a26ba76e7a777c76676376f23a52900c9633045b56e403259441b96ca5b05ad3fb14424100ca51306e5b146c12402a1d1c1155ec2c95a5485c9c2d1480eb86ae1f7252810094212065318ca8101ddddc5d81cc1d8dd91bd5df12d9cab2e594a415ae0bd47066a84a652a0519958c74f17225e12bf258fc7a4a0eb444b5401c9dd81dd1d85db92cdce16b13ec580369d0a0100a874304369d02013aa4f763b749610a04ffd4f98ca946c10fc27256f22d00a965304487b6e996411e487ba63a0449082c072f76476b7377380da7328053c6e9f14ec1a7b653a048841f84f003ad9541172222feb5219053ac361cca01a74b52b052c53a80369d101062569531d8eb97a07fad886415610f9a84b62b04036a100101ce1d91ccdd8dc95ca59d9ca91f5c89cf86e44a849c2a028419c03fb194100ec96104ce003ad8cc100e96330550a1875962b04e341d94c2016784e400e653004014c404106000e54350475a60a5eda760904dda7e54b07f99442415f606e0a5edba7590424b8391fd001ca91e41a82a018806e26f3735729620131da87609051dc1a0180072800a8753041d803b719c100e65350759798ec1da7e65b06a1f596c157801cb1ba9c99bc5bcdbc9b9c1c0c886843c81ac1b4e4ad569128577eda7649076bae5e81371feb960907fae596414f1da7e64b059b979529e5d318ec146edaec97a04313827b0ba56562a4612e3238ec9f63b0406e46be27bf6531090437254e01ec9f65b0406ff6f96fd6f36e46e06e66e56ac4380632f50e500fec6304385b1730a1461580150c4810053103054c5d82c1005321104014841c1467093cc55e25e406b5640b406306601aedaacfb0c849753a06e5d4824101af189daedba5acd7c53bd6f939001950d41a8b654a04025cc901feb65090485d942814b8009721206e718ca810f801a81b857fdace125d4a81070474327651a07f194424101ba5b8db9daf5ac1abc2bcdcb976490598bfb190a41b97c64b0425d086010a800ecb6607fad90a412c02e58cc10cae04dc3d48e090775401d509c101ad1ae9a809fc0258c90100632030406b26bd13200edc63053e2a1f71ac152601ae0fcda81a859ad9b5ab999cff5dfeb9769043b169149003b69cc12b69f98ec100edba1041c403fae9410ba732805957dfea7219056e12b52901ce12e9ca814b427800db8420616e9ce8106206306401a8989dab59d59c99d85893d4e810f10a0e955e0e8d2a4063d6a76ac67163f67567367466c6a23f14402dd8cc1073339383d8e8529d5d9485d82c1859732a04dc6a16d92c142e0854318056d09cdd5318ec14a826633afec6219049b6e5718ac10d953180402548481d9ec75a042b7b1fd8ec1b9c732a04067e63366066666763167163e6743e3cb97619072e5d82410b106457a7a125cca81263))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x5cd0bf8bed7e94cb9743904b919b4ea1a8cba59a763b2de8100192666e063d818f5063ec1933063f01924063981934064d41929063cdcd81b4bec181d00feb8405bdba98c424146d53e98c8641281836060dc18b900ca61607b27e9ac176d7217704745fa087410805519786553286c187ec95a04b0d8754804ae361fa9ac12b82bd37c001928063a018fe063aee5fa9ac16aa4efb9ea65a05d254c681a6531090400638d6de1f6e56812b00875408040063cc18e3063d818f70648018e0061e98ec18e2063a418fc0648418e806489c8dc99ca5a2e86e426773d4f4332768732961b044f0dbd0ef298c8241632a10b0418a6b9eca6a07fb284241461632ca1b043fa1d20116d87ec63a04ab06c05b40062f018f3063b418bf2bc5ed00ecb8206e13b0ec17a444062f063a418e7062dc18bc063c018bd063d418a3063d818a9062d018ea38af1ae018267294d18cd89ba9407532937c3402e6158100cb953052eae57b0ec1fec953907fb0c42412c0318c4c15a1849631a0612548681849520a05f8194b0c6c15ab070061cde4307b077b7a0073527630a058e4d22066c6740018bb0628418bd623062a0187f062e418ea061f418e90639018b1062c0187b061dc03fb6d412af3356bd0682fc1874116ab57b59485bc85779b8ec63a057061c1ac9ed9ad5db9ae3fb0c86416b8954c32b05ba1b00187c062ac18b8062d018e4061c818e5062b018780628c18b93310db840806125882810622f6415d50c0a2d4549fec6309061258c2816466b16ae6ab00b874505dbc19d8fded65d318ac1849721a058fee5f18ac100186d061a5ab4f6be440061c818aa061b818a1062e818a2061b01868009842104025909c11337a74771026a36a66a96aa31aece0018b8061f8186b061d818ac77d76c7de8589a5d718ec123b6f45fa0018a5061f01871fec9609046c97c4fa00061ec1865062cc1861062d018b20628c186f061c959836e54a017b8060e9a90fddad5ddee1fb1ac100cb87507fb194e41fec620905d8e55318ac1b85c62b057eee3b256813fbfec976907fb258641fec9639054a58c6810dc975804032e5c4126b3f85bc5b83f90018630db53180402e54cc153600183306288187c0618c1868060d41869060f418760619418a106180182f5763b194c42410065313045fd4c5842c10db853806e3b19681262987610905a8c032e154107d0dacd9a95e4694182217b6236773bf17c5fc17673fb8ec97a040060b0186d060dc8e436d4ca01cb95319054a80061c01827060dc183c060a4183d060c4186a060e4183417517d9853109055a48e09b0f843fae1e01bafeb8a076bb2e28136d0da8538043faa1201a8ecb5a041c6d4b186c12a26a663d56c532c61b045ddfd05b57d59a61d2d4ac116d5ed3fca8ec97a065d314ec1001863060f56883b81983803dc3bc07f7060b5fe41826060a5de8183c0618818350619c182f7f5060edf81684182e061a0183d16c1750ac4af7e25ee16f16d17012500da87505ac48b53cc1f41f10f771b98ec10645e70be67813f0e206c00a543504e63f7ed4f217600c543505ba6d9314ec10d9632805889789fa01bd8857856d51bffb14824126687ba54a061f6a528187dc64a04bc6ea7152c16a3078edba50905294c86942c1a64c52b059328ca8126747501f9dfb5f95da9ffdfe5fd9ff5fed5c5ff9fac182c060c84f05956e42c04f41f1ec9ecc2813a82849a028d0ba0ca546c166061913e596f538d4ae1250ca8100b84310765398ec1db4e63b04036590010fed648047a4b09ee52f9bfdad800608dfdc182f7bd569060c1fb5fd9fc5f8c1824060a8b8c2b16404d5eddaae1d254ac16ab6f3301a841e10a20e50a40be0a5dbafc5b042ebf14c42416fb6b201fbdfc9480036e100184d632a0613694e81277eda5109042d00a87b53b06a12d4ec10bb1b50be1b701df1fdd9a8add3d55e93bc07357e87e106089ec818217e47e97e37f07ea53c7b67f77fd77b0608d2bc7884a849c4c019ddf5df81ad2d72e548641876952b04032e5541cb5310904014c4141 (cond (Nat.blt j 7) 0x14bb1e6062912fc0068a9dc81a2d067e41a331713ff7fb6f337afec32090418be0019fa067b81a28067e01a35067d419af067a81a2b068c419fd77062b16f3fd7f90659c186a17e72b1622ae72213f0641e41240e100fec35045985c018ef0614c1871628135061cc187c064909c419296ac07a0640f40653c1876119fc4f0206f27206c06e06d0019e8067b01a24068cc1a26068b9db81a2f068a419f311fdc1870061c818757a17b6063945f018ee16d3fb3f8061a0d12707b215b4032a594113720a6e616f070128244a43fc4c0f9829529400679819ea068881a31068901a2c76c068b419fa068c81a27067c76dfb1ac17f4061b4186f061c9df9ecc18e217917a063add785a8fe0fd4186500a9640069930c6c1063a94c32b044c8700a62130559bfb288641066d15c43fc4cc36bf168069121b7ca95a044843dc4a0ef81f51f40068a419e9067fc18667acb9ec65a041f04fc1f400679d9683ec19dee40066fc19ef0679819ee066ec5bc5c1351eb0192d76c719d55803fb616016a12588681d84e32b051dc0067d419fb0689019bb067a819e5067f819f8066dc1a22065f1cf419eb13c3ea3e70ae00ecb34044cc032cc4c113c12d12a3c9e5bb45a4025908010e60e75f57e32bf1722c8e5ea5ee69930cac13355abeba97690418653ba081e850797a34c00678419fc067c819eb066f819e42366f2064ee98f0cac14e400b6316051a83810b80067e419ef066b88cf2e5d8e41063a0192557d3b4b9eca7a069d70cac10019ba067a819b8066b819aa067ac19f1066f5cc019b5066f84bcef45a0ad44f84fc2844c418b00db941804025904811251200fd0e21a20feb858049ad7a129c19240609dba1dd4183172a07606b46261752e0638818e766aa32c31b042c7b6e8c24152a749621a05d65886810db751804d77f0e1641a30b0616e9928175ba64a05dc050ba65480489d5058c2c108754180400669819bc00a96500594a8c2c1954a32b05065482816766750019e2066a8361d46010d87418061d6e52c11fc7ab7b0654a32b040066e01971066f1bdc19a5066f419ab065fc19ad066c8197c0e984ba62a043d4e8c3942a85a919c18ed7f00638418e20659018387fd521b62c31b04cda98b0c6c10ad0e100ca6210403b2990100feca507fa988641182b21d6d8ac11f20752108042c0afa65219042b80328c4c10a44829d9944980066b019656eb0668c19b2065c019a60669c19737740ea06389f942a0d9108e13718a81b92c31b042b02a6e5728ac10a6749521a0771ba8ec1652a31b07fa8c424100196d6e3065c01971064f4197e065a18cd9fae9b0cac1ba6c31b04197b6e98e4184a632a05e9cb46d00c6311049db6eb98ec106006206300ca3230578819018a83637e3b95ca3b058d255298ac187ba95a041d5bb81a40065881979065c818f7064c81973064fc1965064f41966065fae5b0c6c13ae07e2deed9a4d919c8d7e45f967a5a6eba963904d67a061ad9ed8cb0c6c13ee9f18ec16a17a75ae31035adc0324c8413b5061fc1921a74c92b04cadee69530cac14bc381f81b5000193a065a1ac0192a064e0197106590196a063bc196b064dc193d064d4193e065d82bccf42881fc1907b99895ad0a9ce59adff418657782ba006320505de9df41d439c3a0bf42d403b18dc13c998184f8ce9d93a57b207584a732a06e9f98ec1300372e9817b85a55ed66e67857afeca969059ba12a4ca8166ecb9320905aae1294ca813a9061cc18f577a3207ae4b2a74c62b0436e95201072d8eca7a0695318ac17e1fb29681001939064d5a841929064b8192f0648c18fb064ac196706498032d84c137907f32d06f51ca58ed7c36ebb0ec1dbae65b07b6e9824133e84ba32a0612e94e815a1931a60b054ca986c10619418e70dc931804bfdce9dfd28d1cc1b41957c655318ec14936ac1c0064801934064f41931064ec18f00648d9d802ea188100a8761058bcaf9094afcab5cca986c12f584ba73a040064c818ff063ec192c063d97a818bf 0x44e849049827720fc1611b53791bc472131531001ab3b9ca65a05dbc4cd3001ab7069f41aa306af01ab1b9632090418bd16153d1386a21b11a501fd01aac06ad41a7c06a881a6c069f81aba06ae41aaa069d81aaf069b81aa8069ec1aa1067ac18ee1f3061f52851f803fb2dc10a25641e50a41e22685b50600b81ea1f44419675d200cba85049a8f066f419be0698019340678018aa062d57f419e3077108bc8948c43725d2012320633b606699d258c681063dc19f413c1334f753c072479001a7d06aa81ab6069d01a3d47c19da1d9cb1eb0ad4300d99aea1d824126b107dc1836001aae069ec1aa806ac81a720668d1e91dc98c18fc4fb125769210a042060d12bd5ad5a40069d41ab0069c81a6506a99e982e4183a3bc3e77c34721e3678001aab069e01aa5069bc19a0066d91dd1d07b01a91810f09810f418f91224f8001a6e06a9151d8c681527631a04025d5081095210805cf9cf40069f01a78069881a69069b01aa57e406aa41a71069fc1a3e0730751e34711b61b32395a646e442a46eeccb0c6c1a84b32b048e87c078c19620b4064d82a6d930cac1175235061a819b8062ec187746828442b0af0638c02e5d141060fc19700097412050a9fa4794197b065f07a419ad001a720698c1a3806a941a6cb65c32b051a818251c36a1060107e08a4a806023906088ff47940069a41a3306a841a60069d81a3507d0e34ff061c98c81873061b50c419ac654c31b04198feda954c31b05cc8fed9986cc6fdcfc0069b81a32069947dc7a8196d63d001a65069e01a7d069c81a3c062edffd1911851e88b418e7063a070679c60679418be5e2066a8690196a360086cdcf5e065c46f53fd99018e0526001a71068ec3c029d4860172d524001a3e069b01a6f7b4069d41a2e069a01a3b069841a62068e418c1946cd18469868c8a55d88a1143e060f4999dbc1921067981969066e13908b177f95e7405061a98e4e7e91e6062e07948c419a70da87580418ba2290a542180418e2a5db94a040068e01a64069c41a687b0068e81a3e068a01a75068f41a37068a81a6b068d5f1a276b1af43d17f061224341839063f41965066d13808955c88a137f55e3061e0187b3fe061dcfc47a10e8197c0659818681c032e5cc13f929ff87b0fe8e81ccb186c1532760b0403b1cc01433b95e73b05c90794b4213fd2213fe062e8ffd2e40069c41a70069941a37068c81a31068f81a6b069881a247aa068d01a38068bc19f8065d86645f1d946a50dc5e5b1fe1c1833063dc193f066b92e87fd5b0888d7ef5bd061c818753f8061c4fac3f478818781f64347f2062b9e9cc1b3062c6a3b2de8146c2267bc062ed692dd724ec11fa5e5001a62069b01a3406884fc6e5fb0ec1064d8fc40068b41a2c068e41a66068f5e941a2f069ac1a60068cc19fd068c819ff068a941777601a4432174587e402ea1dc1060b418f1064e419a84b41f95661fc1dfa56dc1965061b0186f3f2061acf946f08d819b600eb96506d97b0ec127f0aa4e64ea7f1060e5fa8183a101838627429062ac6d05ddbed3c46f018b3a8ec95a076bb262813f601dfc1a60068b41a65068e81a24385f90b10a419ed064d56a97d93f07d53f818ae3f34ad01df81a36068941a32068fc1a390698c1a65068ac1a2c068a01a64068981a23061981869061b019a20609c18eb132345f418a0a87ec6b051d1f9418a1164064b05065a01969067ac196b0629018605a8008741204196f4f75f3169875ec3b061fb196815f21e1061904ed3a05bd3a40068e81a34067d41a26068fc19f1068841861061901867061a109908c182f067a213b18e8173a5aba8ec63a045943fa10601a8ec65a0436a0ca010fe87580418711e9)) (cond (Nat.blt j 9) 0x106e95eb4187a370061e43e91854a103e9305bc2950c60127b066dd5250ca81549632a04a9ca067c019e65c19e5063e419e8067ac706abcaa419bd068bcc2aa87a531a042e43b61c601065c8afc196173874a532a05fd0032e9d41cba76090418f1531064ac1922063d819fc02ea3256c1125067d019ea001bab06ee818f506cd01ba306dfc1b6d06eec1b7c06ec01ba206de83bc1a22065a418e2061bcca90d93f5335d841ae006b841b63066d819b7066b5172022d5318ec106294826d063f8aeea36d5281267067dc03b6a1011c18f00e620ad8381cbc9001ba706ed818f106cc01bab06dfc1b7b06da41bb706d941b7806eb01b7e06dd83ac19fe0659418be77e3264324f95f100cba55041a2500ba5420419ff3cd73b0a61c1aba06aec1b3d066c019b10669cb6fa54a973a0419b7061fc02a15001266063dcad0ce898419f10e0a7db93a0418ea0e000eda7404abc2e5ca1d76e4e81001bae06ca01b7506e901b7606ddc1baf06db81b3d06ec019f61c19257b9062d418b70a9431806e5318ec17b6063a018b4521960b0418e9069d952a4ca81065f01930065e418f0065d836148601063a8187d06ca03cc1a73069c4006de41b7106df81ba406ea41b3706ea81b704244eb0619552a58a81061941979064b41aae061981976062d81973061ec1b260f1069b81a6f069c81a71001b6d06da52b1c8152a58e817af001b6b06cdc1b7a06d901b7906bf818bf06db01b6d06d9ccc9dad2a8f76c6fe0095313041838068b0cb818fc54db93a04e994c6e82c15bcdaecb5a0763b2d6810da532806e94c424153a961a04372e96017a50678d6effb6e82416ae0fed548054b41975ed53109061354ca81001b2906cd81b2b06db01b3f06dac1b2706bc018b106ce4c9019afda8e65b057ed4dc18a80d95328040254c8813760b8063b76a7996c10da932804dd436a086012fba8b532a0596247fd537061dc19b722d0ba5328054c6982c1375feca6090767b29681001b3b06db01b2d06d981b2706ccc1b6b06cbc1b2c06bfc1b6006ca81b32062941ae406cf41b3f2ee065ccbc51adb8c99c18673e64ad06690186a064ed7c11b01af306598db5a0af065a1ac018600b2cb5320904a475532eb9f65b0418f246b395e818eb0da7538049a51906225066bc377c0eda74805df13c57ec285be0d88006cea9d2d4ec174a953a057dc186100187d0dba538045076001b3c06cd81afd06ca01b2306ae819690618118888cda37298424100ca95705eec006c941af406c981b2e06cf81b3206bb0ee52801ae66a30688c19673b41fe3f55ab4afd8ec97a041d13c0006bc01b2306bf81b2c06cf01b2406c801afb06cc81b31068b01a2d3b747e06b91a8418be068ac193e065850d040669419a85a4a4dc63a054e3b71842415f14e85f3001b2906bb41b2006bec1b3406cb81ae7061cc1af8067f8ed01a28064ec193e065855a88ebb6fd96c1a7db53a047941b14d01a20067fa1f6d4e81063064001b3006ba41af406bdc1b2afcb960907f2e596416ac060b96e10cf2e7d96c1001aaa06afc1ae506be01af3067d81978062a3f2ea5a41739060ac182c060b436a54e0100da95404182d6a70da531804187c064ea1f6e968106785a64006c94186506c981af306bfc1b2106bcbfb6dda41fedba3907fb6e9a4106500ba7300589090dcb758059e818730659c1a2c6616e5575975a63b06df298e81ca7f63b055c1a81b0dca75807f2a5824166975a932a04183d001aed06b981af406be8183906b9cd9c183275ba63a047b98e72e7e9ac1edbfa6b041a22edfcb7a05d76d8e81064ec3b5d5201001aac06bb41af3060c81ab706bb159419e784b632a07f2e58e41fedb63907b7f2e2810ed8748041a28068813c025a7341b08001ae606bb41ae706ba01a6b769fedca3905db54f9a08da5ef40069a4182a069d3f2a58e41064d8c0018280699c1ae200edba5043b6a1201064cc02ea10c17b757f069bc0069f01aeb06ac81aea069e01ae00698c1824069c98bc19af76afedca6905d948ebf2e1da41067b818ba063afb7f2ea81edaf65b059b8036e94c1edbfcab0402ea5401ca9f65b04006b841a6f06aa41ab5069d41abc068e9fec1ab606a81df0ce5eb55d419e7063fc1922069a589819a60962108047067c418f4066bc4f1cdffae58e410698c4f84b81926 (cond (Nat.blt j 10) 0x1072901c7f072ec1ca7072a01ce0071c81cb4072d41cb606a06ea54ed88818f906ba81bb900a8746041824069c41c28070a81c6613306a9dfe81aa8061faa36e5281070a01af10b50b226657006aac7e01aac36506ab81841aaf00ba870061e54ca8106ab9af418a300a85440418f70a91f3001caa072b81cb4070cc1cbb072881ca0071f81ca8072d419f4071e41ca1072bc1a3f6c6c4032ea58176d76c5345fb521063ba876490419204fe6be068e019ff76d172343b6a06011ec0eda82806a2d8c6816ffa8b632a04018c8441066a01a7c061c81cc1ae60b1101a3506bc419fb067f01af472d06a8d606881cc41a22749532a0419e5061e46e01942caa2d48681001caa071e01c76072c41c6f072bc1ca5067a87f58a41a351a73e966d067d0187b068a819632c1877fedb6590403b6d8c172c5bb0678019fda9db75a0419e0001ca0071ac1ca1071801c74a8dcb7a05aa02d819efa8db74a058bc1ba7001c79072901c71072a41c3b070dc1c70071f819e3071a019e600b96430548d2065c98801a7938196f069d818a65ff069cc1867067b0298193f6a5062d01b7106fc41b6f06fb06d51001c7b070801ca6071ac1c6e072881c75071f01c6f071981ca7070d41c6321cec4b13bd1501aea5f6dac1066a419aa06a9c1a41a200708819ac4ec066068067a81a77068ac1ae4069d17fa5d7192c1069c0b0a206db8d06db0e1b2001c3a071e01bb7071d019be071e81bfd071a01c6b071fc1c72071a81c79071b01ca4070c81ca506efdce04a53b0e062f41d45c4032580c1b96c40b042946f029bfb710241383b6a62010dc43180419a20668c1aa0060f81b6106fed395f00f653506a77192810f00f12697718e817de069b41a21069a97d01a670eda85806a1f6dac106d8e1f6d8e8106d803b61d6011a5001c36071d81c6c070f81b619732109057e9a9c0071941c6906ea01c6a0718c1c34070f41c270708d2f436d8ca011ae060ec1baf00dcba405c9d3b96d459c7f47f01a65069d8206106aac1aa10a91a00a6001c36071801c38065d92e12e802d94d416776ef066e019e007b080071941c640686ab62d00b9742040070d41c2d070f81c36070d01c200718c1c3c071a419a8071881c6f4e96f3009653004032a59c1a65c63b0525ad3ba00965200402e595c100b9655052c001508401005421205485842c1529621a07994842410b80054314041a34069ab2d88424148c064066c001d50c411672460e56f417aa54b62b046b03b6952015b4a5db63a043b5d4a01066162001c31070d81c3006fe81c226e0953210904ea403fb71415fd0740c2d45d01a6612d001bf7065c81c33063885d5cd84e002ed0a9001c31070ac1c2c070a8197006ebee5b282c1fedca090418b06b206591ba04d0183d171069ec00dca878044001bbf070b0196b068d01a69181a3f0a613e00b96030418d3066001bee065a56eb2a3d96c10eda878047d05a859c1bb20689c006ee81a2f0699018f3068ea176cca81138780070941bff06fc41be90f724196706688006fe41bfd06fbc1bf7070a41be506fc41963070901bfe06fc01be84715a2124754b63b04032e5dc15e44a26a900a753304021d518106cc9a8419a5a8dc97a0579c4e4ae019ff7e3edbf63b0431290f0cb9f63b04193f065e8006fbc1bf5064ec1bf706fa11a44a5d772ce8112775dc63a041b62fedb60907fb71824174db32a05d76cca81521b60b04c87182c10ed7418045f4006f9c1bbf06f941beb06ed81bec06fd81bb97be49aa90fdab02c5a801a3a065f11c94e6dd318ec1064a4300b7540041a36068cd5e434fc001bbc06f901bbb06fbc1be906fa01bb606ecd1bdeec18a7065e52067d819f9067f018a837e62e064a8fdc2068c8192b064b01961001be706e841be306ed41bee06fa01bb406ee81bbb06e941bf206ec80294c90146d7b90629419774019f4067dc19fa067d4d6a6fcb9769055d419357bccb73209041aba067ac1ae0068884dca9214a586c153812457a0689c19fd103b615201a4d852a043e81a36001bba064981be643485db63a0617718e8185db73a0403b6d94100edc61042f95a4006ed81bac06de01baa06eb41ba806f841b7406ef81be7064801be006eb81bbb 0x11f67aacadb92a041ae3621b94ca2b040075b01d2e075c41d2a074ec1d64068997dc4065e9ac2a718ca81065e9e98d5fe00a9425040075a41d61074e01d7806acc1d3d075801d6e075d01d79074fc1d2b0749c1a23061dc19b17355f46bb06dac4d01b6a3dd8048c1a7c069f41938073d41a7f4e506d9c1b6406cd48a97c64b06a5f18ec100ca9750425d0c6016eca74c63b04197385ba74a040075881d24074e81d6d075c41aac074d81d67074c41d66074d019fc061c019aa72e5ed6b406d901b6300ba9700418e206aa03b41b2c061d8796a5318ec106ad616ea528175ba94a04da41f09a48c81c35cb7310904361cc601001d3b073f41d32074cd799ab4306cf5a325421a040074bc1d6a075901d30074a01d3e074fc1ce206a8c1d6807a0f36e2581ce71c1b3206df0306ce59dd7881aeb6ed5a206ab4a85af01ae306794a9bf2a5da41001d2d075881c7a074f01d2606a841d3b074f41ce0074b85069b01b6f06cf418a22546e006bb81a630a40ea6392304f110192e12d067c4980a9152e98e817a0b5ca63a049f419e112e062b41aa2066a800748c1d39074e81cbd069f9fa47c41a762a8069849f01bab066a419e02a1062b00074c41d33074ac1d22074e41d37074e01d2a069f4506ba16f9a956ac0258c8011a06766952d8ca8106ae419f476c1c595dec1928209b53c60b041b300e34ea229001d2b074bc1d2d074e41d27074fc1ced073f81d35074d01d26069e41cb8301ae42365a75ba00c76330403e58c01063f3e4c8424117a0738c1c68670503a41ab4067bc1ab006aa5d9ffb719641544f81922219530a06e7194e81753b60b07e994c24106c9c1aa6069a55d01a3423006df80074981d35074c41cfd074d81cfe073d41d2b5b116622312d067b41ab8063d41962072f59a81ab706591d841ab676006b9ff2e50641001d24074a01d35073e81d22073f01d29074cc1cf3073ec1956bdfa01f4197c57a73a06ad0216412b06ad818f306ad4007a26d001d20074881c65073e81d26074cc1cf8073901cf906ae418d6b59d15e81b240ed0df981ec197a00b643505aa419f860192f128063c000718c1a6a072a41ab7068b0226416b06ddc1a62068b40074c01cf7073fc1ce1073d41ca85aa06cb98d19c41b210ea2b80607a50b9feda76907fb6952415bf22106ce8406dd05fc02ea55c10b95218040073e81a64073c41cbc073fc1cb8073a41d20073c96959b01afc2232418e9064a18f83718ca01064a1cd3fb719241edcfa6b04cf0025884810c6421807e988424100a6425040073a81a3c073a01cf7073f41d22071ec1ce9fedba49042e90c60123d0bb06bc47fb293d8ec1b96ca4b041aec06ae82065e87f439c18661ff068ec0073cc1cf8073f01cbc073c81ce40ea2350e9536068e81b3b069d5d658ca81b9ca63a041836001ce2073a81ce0072a01cac073841cef073d41cb9068d01cee073ec1cf057506be57fd8f01aec0b52c02a1d9410a300a86570402a6144100a87550419bd0a95318041ae0063cd9b018bc067e818b406bac1a3906bf41e179dbc81ec8bc1c730bb00ba852048c4372e1601fca87690419720dca858048a40072981c7e072e81ce0072d81cbe073ac1cf0072901ce5073901cb2072881cb8072bc1cb7068a95ad8c803218cc1079064a01af906ee10281bec06fa45881bbe0086430052ec5881ab7062b54d3fb6d0e4106c80390182406ae81abd0706ae062d077a107b2270bb06c951e8506afc9d82a002d508012760690eda5380418c194c86d82c10ed001cb70688c1ca8071fc1cb1072e41c7d073901cbe073a41c77072c01cbd07306ec9590a06f981bb806ac81afc06ad81ab90648818a80e006c6aa062c030770b706c850e039d4c41aec0b906bdc1c2c1f685dcb3a043ec0071f41c75072dc1ce20739c1cae072bc1cbc071ec1ca6068841cbb072f4800a9841041be307006ebd5841bb506abc1af906acc1ab66a7062b4197900a9545041abb5b7062901a0182000a65350661fd8ec1067a01aeb063f01aed0fe0a9edaf98b04196c1ff2a926a364ca8f63b05b882c018fd1f9001c76071b81cb0)))) (cond (Nat.blt j 16) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x4007cec1cf4001f7607dc01e70001ead07484007cf40310c881001f3b068f4007ce81e67001f39071a8007ce01d71001f37075bc007cc436e5c601001efe06fc8007ca402618441001f2c0db951804007be41b7c001f29576001f280db9318040079e81ea2001f2c0a6431804007ca81b6e001f29086431804007c9c1ba9001f26006431404007c9018b7001f23075431804007be81966001f2f06b9c007cbfb7188641001c71edb621904007cc01f2a076c8007ca5cd0007c85cfc0079941d948601001ef80d9421804007bd81dea001ef57b0001ef4064d8007bcc1b2b001ef20789c007bc41ca2001ef0079c0007bbc1864001eee07298007bb401d08501001eeb072d4007ba81e69001ee9079f0007ba01bbd001ee74a8001ee6095421804007b901ca1001ee3073b0007b88ad4007b84acc007afd8cc007af81ea3fdc321904007af01eebedc321904007aebfacc8641001eb8070afb6cc8641001eb607b901d78001eb5ca9321904007acc024c8541001eb1009321304007abc024c8441001eadca7321904007aaee9cc8641001ea9066a8007aa3f18c8641001ea607ab72d8c8641001ea45ad001ea3ca6321904007a841cbc001ea0072e80079fc18ec001ead2a4001bf02b9001eab06bcc006fb95c8007a8d880007ab4a8c007ac01ea6060d4006fa99d8007a97b7194241001be7edb650904007a981ea0072f8007a83fb70c241001be24b8001e7dedc630904006effb6d8c241001e7e079e01d77001e70cb65309040076cdd900079d7b710c241001e72cb94309040079d81e70068ec0076b41d948201001e39462001e380788ff70c8241001e36079afb70c8241001e3406eb7b6cc8241001e32fe93209040078c01e64522001e2fca93209040078b49f40078b3b58c8241001e2afc63209040078a3718c8241001e26078cc1da3001e25078fcea80078919b800788f714c8241001e212f7001e20f653209040077fb194c8241001dfca653209040078bfb7284241001e2d2fe001e31078ac1c3e001e36078d56ec0078abb7144241001df4563001df30789fb70c4241001df1eda3109040077bf2e8c4241001ded00a3103040077ac1dfe072c40077ab29cc4241001de8077d32d8c4241001de6077fee58c4241001de40709c00778ff94c4241001de15f4001de0074e80076fd8800076f988c0076f71d4c4241001dbb6f9001dba065c00076e55e00076e13c80076ddaec0077a72e484241001df29872109040076f86c00076dc18fb001db6072f80076d41be8001db4075d00076cc19a0001db2073c00076c41cee001daf068d80076bbf0c84241001dac074e40076ac1d27001daa7e8001da9ca321090400769c29400769b24c84241001da4065f000768c1bb2001da20759000768418f5001da0066f40075fc1b3e001d7e069940075f694c84241001d7b06e9000768c1d7d075a41db4075941d7b0769c1db3076c81d6f075e81a5de819ec0e5008632604021d88c162c6f313b06e8c1ba216c201865085101b7f5284fd06db54b019700b6001d76076c41db0075d01d78067e01b770f90076427041cfa073e01b61001d7e075d81d7c076b81d72075801da3075b58a5bc01ba016933706dfd7d802590d4106acd7cc1b7b985c64b05c901a73859432a05c887fc1aef06bc0cd41be93a606fd449cd989bcccd9881861001d7a074f01d72075c41cbd0748c206fc5895bb01b7c06106cc41aa61653331fc06a9c1a3b001d79074881d6d075c01da4074d41da90759c1d71074dc1d7d074ec1d7e075a1891bac1b7b06de84cce06894b06ab01aad0639019680749402990d4100f64350772bd8ec106dd36ebd92c106dc02e9086010c19a30b26fb064841ae8975a64b041be1001abc075a41d77075841a2c50edd18019e200a942705eb6486982c17ab001d6f074c41d3e0759c1d745fa6e106dc44e8197d6b3 0x429f30a7b6e72a5a810029ea87dcb5a0400a6cc1b7f0029b2071f000a6c418f00029e67350029af5330029ae07e8000a6b5de000a6b01f320029ec07ee000a6ab2b6e4e810029a885db93a0400a6998e000a6941c230029a40708400a68d98800a6e13a400a6dd2a800a6f25ae94e810029ba96b653a0400a5c41ae80029bc07ea400a5bc1eb60029790708800a5e01c2b00297774db92a0400a6aee7194a810029a906f8000a6a01b340029a706b9800a5d429a6b9c432a0400a5cdd710ca810029a896ba32a0400a68e1ae8ca8100296d0a6925ad0ca8100296b75b432a0400a5a59690ca8100293706ae400a68a1e594a8100293407ed000a4cc1b2400297e0a49400a4bc1d7b0029300a1ac00a5ed38000a4b81b3b00293d0a5e428e400293c0a4b0196400292b06ff800a4a2165c8681002928062e000a5cc1df600292676e002971879521a0400a4dc296f072b400a4d82920859421a0400a4d1d6508681002931328531a0400a4bcc9d8c68100292d0a4b0c990c6810029250a1dcc9d942810029240a1d41f73002937529001e7a061e40079e59cc00a4c9fb800a4c40372e8810028fa00dba970400a3e01de300292c0dcba980400a3800372a0010028e20a08000a49c1be70028e2076fc00a38403b6610100292107bc800a29d2bc00a298036a61010028a40769c00a28c3aea62010028a107dbc00a28002ea61010028f906ee000a3801af20028e2078e800a3841aee0028f606af800a2b8036e1c810028f206bfc00a3f403661c410028fb00a98710400a3bc1a3f001e3246b0028e50659000a3b18b80078bd7b800a39003f259410028ed00db9610400a3ac28e506ad000a2fd29000a3a41bec0028e806fa800a3a40366184100286300a98660400a2f828b4fedc7690400a3801e205bd001dff06a8400a38c183b0028e2068b000a38428b74f20028e037a0028bf079b800a2f81bb10028bd00a97630400a2ec1cf40028bcfed87690400a2e80361d8c10028b800d87610400a2d81da60028b53e30028b40a0c400a2cc1b280028b27780028a6fedca590400a28def000a284eec00a0f80366144100283c3b40028650609000a19c1ee6002835079c800a0e018bd00287b36b001dbe3f600287100cb6550400a1bc032d94c100286ffec96590400a1b4032594c1002876065d400a1d4286f56800287400b96530400a1bc02e194c100282700986510400a0c81ba900283100db94204007ff819e100286306af000a088ea400a1841aa80028285b600282a077b4007fe01f2f00283700cb64304007687b6e992410028600a0ebf2e5924100283e0a0e01a6500283d00b964504007fd002619041002838075e3b6dd924100283b0a0c4197600283c0728800a0ec283a07ed0007fe01cec001fe6078ec00a0b32e5d52410028300a0ab2e595241001f66007654604007d901876001f6300765420400a09003b70cc100282253c00282000cb93304007e8802a60d81001fbd009873104007feffb718e41001d3d52f001ff000cb63704007fb81868001d3967a001fee777001fed00c963704007fac1876001ff553c001ff407fb9490007fcc02e58dc1001ff1079ec007fc01935001fe02b7001ff207fa17ec007fc41d63001ff207a84007fc6ea1d8e41001fef008763304007f8bfb714e41001fa9069bc007efbf2e54e41001fbc075c4007ef3b7194e41001cfeedb653904007ef41fb707bcc007bd001d94d81001ef2007653204007ecffb710e41001cf5edba43904007ed01faecb9643904007ee01fb7987643904007dc43725ca01001f72071a8007d801d26001facfeb962904007d9c02618841001fac07e8b2e5d8a41001facda8762904007eaaea1d8a41001f666f6001f3406e94007e801f7a060ac007adc01d94901001f7706580007df01f7607bf4007dd72e550a41001f6c07ad0007ce41ab1) (cond (Nat.blt j 14) 0x13ab72f192f91ad0f47cc78c1d2510ceca943ecdfc1be307dc02a6e0a51e436d3205f20fc0a3d018310a2e01d24073fc1d3b0a3c81e21a75c63b0469c1838ecaf63b045d87c000d2e52ecea01ce413133942f345ed3e13a96cd7a4e5f04a763866d3a34210a3a828eb2fb2a0077f17bc29e30a3bdbc43e5ffd0d86c41ef90095211042aae0759028b406290293d077f4cd41af2062881de20a2a09e82f53b8617400e981ce212f33742d2c5e53d93a16c579cc5d7b918d2958d99ace856b47a43fb5d20114cd4be09f89f428e70a3a029e027c0a3b01df95ec07dbdbb83d8fe4d9c6b81a630aab028eed7ec95a056901d610a2c418a100da75604cc41aee061c41dbe0a6a9d9c2e53a9d2e8ca8116f016a065e05e94a063107588e85c949ed3ac1b03c4dd41bb907d98025cc8810a98c1e8d88ffcbd43c402e549411b8660073dd7981cef3801d509410a2ac1d2e07bb01df4ca7530904d17a060ac0357911ed8b0df01cb83773a37201fb6357b40aa88794346d46c46e3fb33e43c0ed46a63d06fe841461c86e31a84710a3dccb139819c3b0906ed01ce9286d41d8ac938d78cb074c4c00c5e347a62b37637b3a26ff6395b95b61fa7b30aa8479029d8ca013f946b46a46c33c43a0eb46863b06fe252d8ca81a8ec94a0763b252810ea8218043fb61e016bc1a146a0a3c0c952fc18039403298cc106eb01ce10ba6328046b01b4aa52e96e825d4ca010749dd4e982c1018801d313702a74b806ad8ed8bfc5841f765ae0a3acfb87b46e51941e7f07de10c14e45f10fc4ac00a28c18a60028a2edbfc6b0400ac901fb1002b60eb9fc6b0400acf7adff1ac1002b60b97fc6b0400a1e41864002b39eb9fa6b0400accb72bb1ac100287406dd800accc2873064a400acdc1cf8002b36a97ec6b0400acd81ba9002b33a97dc6b0400accc1c79002b326b8002b2f0ac941b69002abbdc6fe5b0400a19fb6ff16c1002ae906bfc00ac96e5bf16c1002862db6ec5b0400ac842a6000283f0678800abfc2af9b96cb5b0400abf42af706dfc00abd828aa002afbb96fc4b0400abe6e5bb12c1002afd876ec4b0400abee1db712c1002af9876db4b0400abc42aeb5f9002aea070c400abd261f192c1002ae7b95c64b0400abc61dae92c1002aef876a94b0400abb028ba002825edbfc3b0400aa9f6ebf0ec1002ae2b96fc3b0400aa8f6ebd8ec1001ffd065fc00aae371bb0ec1001ffadb6ec3b0400aae42965001ff7db4ec3b0400aac41930002ab007bdc00aabf72b94ec1002aaddc6e53b04007fbf6db94ec1002ab4876dc3b0400aa9ae5f28ec1002aaa0aa901f26002aa3064b800aa8ae5328ec1002aa007fbc00a9fc1e71002a7e06ac400aa8c2a7d0a4b800a9f2e5314ec1002a390a68400a9c81a63002a7e0a9e2e5b10ec1002aa2876ba3b0400aa821daa4ec1002a7d073fc00a9f0293a002a700678000a9bc1fa3002a6e0a0c800a9cc2a6d07ccc00a9b01f29002a647f4002a6a0a4bc00a989fb800a9cc1b36002a72076dc00a88c2863002a710a9c028eb002a6f875932b0400a9b429260029fe07cd800a8c81971002a3f06fe000a8fae4b146c1002a2e632c51b0400a8eae5f0c6c1002a3e0a8e018e7002a30b65c31b0400a8d6e530c6c1002a33062c000a8901c7b002a2306ba400a88829f10a19000a8841f39002a39875931b0400a8dc28ef002a33862931b0400a7ec286d0029f4632ca0b0400a8b02a26b96c30b0400a7c41daf0029f5079b800a7d019f40029ed064bc00a7b41da40029f107d9c00a7ac1b300029ef07fc400a7a14c9842c10029e7066a000a7ac1f290029f5edfb98a0400a5ebb7ea62810029f106ea4007ce36fb29e810029bb06fe400a7f21fb29a810029fa070a00 (cond (Nat.blt j 15) 0x14652ab3a006ae82ae806bfc9fc1e2d54836b0b08405680654e41b15a222c4650e44a06be22e4e657c6ad00b6425041e6247a6b86e1070ed7e47d07b51f9b95ae94892e902802d951410a4e81a20402ae51c18f100854260419e04a027b85ba32a041e28421698ca8185a962a04d902bfa36f4785ef85ba62a041fae002f1ae81c341ed6be4fb4b300d9654057c436594a010a4c8365486012039c21fb06eb50e400b86b637f7fd070c1ab1aa86cc436200484dcccf984b70b74736b122046e6ac6b5241e4a0a1f4bc91ec7a0785ae5ab93d92b8bb82a293c7e01a382e36ab6a91ad0a7b90d86ec3b07adbf0ec13660d96548051fc1d451a11fe0a5f15c819f20a9988853be9f659681d8eb65a042ab5063842a2ea85b32b041df90114b036c0b046c6aa1f9007621204365c86016ac0a1d0ba46fdac13b529464656a31ef6a21b86a52ba1a433f06f3351c29e506cf0282e547621a042b710d85418055982972a5d964a0429360aab6a1eccac10a89819ea001e284645bf33030bbf65bb0ec107d00d8712055a03fb5c6011e64ed3f43b7069bc1a70069fc01d04081069f49c81a751720d75418055882fd5098c2c106dddc65082810095412047953c004f84f64f54f94283fd3f65394243b1413b002594481287812a5cc8365886012e4069a01853f139ca98ff02ab91cc9765bb12c1fec4309054590c28108751080401d4408126006e011d3fb619241136061bc00764326701bf4ef52f3d3b9a814b0ff8fe93ac4e4fa93b10b59ad6e92d99a99a01c003290dc1441f62484d1566c13213012e0a0ec194bfcad4a94a854ebafc3b045c05a8c8d50fa965806a53f0ec113d0a891851559d5dff82f01964013a4fe53a81a54c41c50b59ac6e94a835d886013ed3a14764e53e43e637b00b9756040325d44118e8029e23ec0097521049fc9dc2aa81af5ae169244bb5dbb12c17ad00d87520419300fed7580404e13f14e20615294f00694256631b25220a76218059c93f8fb12f4ef0efd2f9294ffd8f5999e0a0b8aa0a8c5d002e50c4100c9431056898f4185a5aa63a63806016116200ec435041f3200fc43506e53f0ec12ed120eb4fc3b0525a026e1322f32a9db712c1a96b32b04b982928182a1886010d8621806a1b6d2c1d86eb4b05fa0298192e00f8cefcdfceeaa1accac11819ad0a8f44a07c082402ea3e13bd37d3b43b8cba764904036e9c010a59428ff0a7a72ea192410da8658042a1882010669c2a371221ea86db32a043b619601012a93a929d0ec9dc3a1886010fe871807a1bf12c101294ea91d12993985b85bc9cc90d871080404a33b34a40d3ad2c91f8b903a83d022b124af10a4df48fc1c2001288ec928c019504c14e94b03a64704e23af632ba87549044f803710d415614eb526430a0459c5a1c654828126b0a8710804047b3a13ab3a747806490293100ba8720428ea001902274018991ec18c6c54b904b31ed073998954817a52f5952d8ac1654c63b05ec92d17ed7f59b0a958bc29a01c512d23c0a3a018624250abfc1fe4d9ec65a041fff078cc79c296c2a313c0a2c92a4ab91ec2c54881b771a8a54c63b048861f7296810fa01e62c746ad4a0a4ad1e700f6545057d8297b00e65450428b60bd5fe473072f97f57dd95298ec14b400754230529c029d51017a91aa578064376663075d0af8eb909cdd46f06ee55298ec1069c1e0a7df63b256810659b6bb25681060981d3e074e8187e074f029b82782ad0a6dc1a2c7742720141a24ff0605f746c4ae63f3af073adccc4e052ad071800361d10100d8742041be91ec47d243f57d08b8c803f829e836f069f41a6b12b2835d4ca010105ea5ec457cd1a12a98ec1d6c274 0x13ff4c2a2e27742a76f22d06dd01cf3075b95298ca81532001ef61dbf8bb4025884015f46372b70a7a83dd5e18b8aedc0ade818d15762635f24a942f1767745e85b500c531305de1dd9dd40314c8412a5073a7b1bd4ec10abac1d2a3d3842aac626073b61f6d92812764d08c7c59ec29742fe073c8ddccc89c805c2b7578c17152d76b2ba0e30f257123e62f3344a442a07bc0fe15cd8a5dbc2aa8296955a08a1ac17e178d6c32d484241ca52109041d2677100b542504029509414bb27e0aa981e67073942ae63a8620060801d330ab943a1c86010739aa1ed52c15e90739019b23f1ba9c53b04fec7a59cc296c2f6073a8dbcca003b28d41005a1491d88ac42e8fbc2a7f1e90bb062a81d62548fe1f719681342b6b00da8720439d5988cd789891d90e0a8b82fc2abe07981fe436a486010dcf07152cff1950a410a9f4cc57dc0654ca3b049a8cbd2c17d42a7b003895848b97fcfe8585cfc34af0a9e97d0cb95f01b3c0b0b81d3623a1b4a9b632a04fc400e053f22c5fd13f4f673473d97b632a065ee8ca812362330b0a8fb95e2a5eccac1329074957bc2a75004ed3ddcd4a902b483e273900da8770430a9c41e370b0ecdd49ac2cdcf21f65968157853000eec2e54e08957d8507adc4e01abc5f972912a1f196c11be23952a00e5323055d4027637b1354f172f27e0a77333f30b0d84c82aa337027566b26657c4a373706bf95d02bba52c3222ff0b32790b400eec2d54d04d13c1cb95c5b913adca5cc81989948f9cd9cad5cd4ad1e0953e008652404021949813602b527306acd4e82aa47260ab2283e30f3087fc9f029fa5f0069c02ae427f0a00a20acd41e7a2ec004c5cbc18c989ccd5c0600863240402194c41179539270723d85ec3b041e53a9ca09dd5adaf8ac42fc1aaf5360af52e4a706ef039028839428db27b07f5e80da86480482e70acbc012c72a788f5cb95ad9885d82b54b1294f3f90d8630804036191010d86208043b0036591010655b6666616c50e81a2700854200578539a976192810aca0b814069995194b050a3b02bb4721930b048f53b88fc293ceda930904eabfae8c2410a1ac2c3f3b2010d1bac8b1be4b28d0a79dbd8ea07e02c3e3b301ba8485bfd36374e71aa0aebf298842410a39a1ee98a812829e44b93a53b00b0ec00fe6fc418d01fd3f81a0e5bc1eb06bd8287e10da4dac3614420142e517630a05388007c4fb0652d6e47a02c42c96e8287b064a90b56d56e1b915fcff43edbe4d2256f26311653a21c2ba90a38440dbbc1d01987c41c41902b2a3ac0abf76a3adac1068e850a6fce802c36010ac88dbc21ee8ca816e157c079dcf843e1bd82b3123c4242e30abe81c60068e21e98ca81a87b62b0429bb37c0b0c8e9d2c189da07f9c0427079d0ef81d93d53812f48b75dbb0ec14205b52382bf0abd81c3c0da8628041a3300a8633052ecde1edc29b80b0b8e8d2b188d607f8c05750f14ad6eb52e6a16ef089c41b7f0aed42aea4b7422015d03c1bb8213a060c81d3f06ba0d28600cb0ca95f55fc28b500d8724043fc0361d0415a474d821a040135079a8dc98847f1298191bb43e56b14a81bbf4e20c2963006542504c8cadd5e03ec046922b3a5007521004cc1b0bd22852f43606bd01ae10642b506606ae019c1a08b14dc00684e71b45a522f4680e74a36e123107998db91f9af1b94fd00361510100d9655055ccb88c8819e42fe5fb1ef79290293d6bc5a60688cd063d089c2965))) (cond (Nat.blt j 19) (cond (Nat.blt j 17) 0x162b6e10ad801efc6ea5792ed00ca6430593686ba0add820b3b1b941f3806fd52b94852e53f1788186e0a8d400acb01fa14ad5204b84fb07de81be96cf8bfb298e4100181c060a82b2c157dc1fa44ac225097521804365d4a012a4073ec1d2d219630a042a7a6a042501c2217ff56f5320c18be0ace82b756b46b56e16801d504c100681885add50adb12d54c1895a07df97fdcd4ca42a777f60adcc6cc76e0364361319adaa91a91b00255084107e00a9644059ac1be81a40a8751805ae5abc2a2c314650828107ee52842d374ac72c5b5642a30b041be701417a5fb6b13c2b6672f0a9c42b6d3237f04af52a0e64a05f91f95b07ee5b57f30acc05c89f41bac85d964a05ad5d524cac10b2f02afc3b407bd070afec282b2eda75b32b041aaf4a74aada9ec3b042d310a4f405fa3c5d57d9ab0a0ad85ca82a6c0ada06a0bf9fac1f735af4aa5250e14bd1f47f2335975c32b04cd4cdc1a6f57306e98efdac02bec0b2e01be40abe0ec15258868175ba32a06dd70cac10afd1ee41f6d0a091d6a58a81a75b62b05d698ca814a10b4a51f9bf969c28be75ba62a0405395f109788607da91c85b17ac7adfa41dec1383b856b67e0ac902aeb7211640a98dab02b3f32d17f00507da51c45ac7a9fa18f18a579001950dc17eb7ea7e90aee15c8be8bac1dc9c0021d51012690afb19ec365d4e01075f82b20535002cd1fc1f6546d1675e867e5e61e67e4064a0acd988195ebc490362507ab1fa5fa1f981d3b2f70740acfd08499c1de02f6534077dc2aff67967c075802ce707e911b02af54772656ef0a7a1886942c1061ec01655e667c0637ad1225e42b16606a20b147d46b1e47e2064996ec2b0c7287b82470abec4f4a07e2650acf4ffc1dbe0a207c20394187a154c82afd67767a3b13ae0730a7982ce5c65420904af08d8e808a51d02be700942020428c2b3a0da92080404671e021ed02af72610ad7240c1e8585780ab59f95f1ee8ca97899e1ef820acb57ed10b2b4f2b91330a3011982b16d829c77b31bf7bd1605bf2ac63b72300dc635041e04dc19200abd48fc1db807c076d9eca6a05ed0fe99b02b36700318c801fc621090441474ee4743a8259b82bbf5f20accc1da407d12e0abfdbc93a97b65b041daf46b22d011802996c028403b659415c4e56e0a959d86e15d1ec8c893ad1c5ed8c5630abbcabf597b0ec113000ec322061d770ec123906f3f20acb910fed82805b66323d2f45aa35952810075212042af60aed8036a0881c65210905b9c7202b28a8b652a041da40a5890d488b2ea5d64143f01690c12e5ad27a66b4e007a46607cb10d06b5eac18ef06cc5cd1df8946557323626557f3213f2dc842414c1cb66620b0e82af0974b72b042c7b22c6e16e2fc65309072994c2410768c0365d1013e50b1d41d7d6316376bc1fb2ec3714390aeb2a5ed8ec10abfc36a5c60100db0b9c4996949c998c6957b0237236f20c2e97cfbdadc68848c490043a4f21a47a26370aaf42aa46ba2ae0a7f0b9ddec29ed06ec029e5142c290a6d07841fba42a0b3810d54f9ad5d2e98a810a1d001a25397771235a226f66006f3691d2d41f2153e77c2eb7a00f406875206c9998ddccb8cb9029f6315e45635116a13c10e0025d08410aae82aa106da8b95adcaac29b12e40db7418041c2b5ef77707ed86f44801b7642606dc02cbc43153a6b106dbc1b74001efe4262372bf072a43c888003610ff57e26b63cb54c32b045f54d1dc8d92552ccac143577a36987a954a051654c32b059538cac1 (cond (Nat.blt j 18) 0x13f40accd3e81b78061f01a7e85db62a04007b2b166806298dfce8c1a3f467069f00102bfe3e1062c99c01e88c5ac0ac199c18a5062b82bb715a8829b90afc029d4c0fc02d747f406289db6a5b70ec137d3a10add424650b6c019f00b6ac02ae0786623352000773b763a53b66d2ad6615a733206dd94e01b7f00ab018aa20ef418ae6eb6a307667066266c7e257f22d6ae764668062997e96f47061d47a830a9c82dad13b73f082bac142b247690b0802d81a02bb106db01b6a2c2b250f200ed58e19ac19730d6c0bec05bc07466e66066a060067ac1b6f4600b38cdf0187c011983001c8ec98d54d88a5aa02b6e07ee01b7152e0019e50acc81b795ad016dd7d0a9818a40d7632804ebc1bc899a958f0187a1c187700fc63504dc8dd803f28d41ed7fc6b050e0bc819e35330b5f82da343f0c2d6673f7610afd81a605c1c6c2630a7a82b68edafb9b0419bf00ec418a26bf6777b62a0637061d42e41b60733068f82ba00afd02af8014d96c17b4ec018a16be6760696636357b52206a17373e03e4071a41c68222071dc1984b803b65d01731074a530adf9d76d92813e0071b836d95201071b007b127b06562f4f44f31fc67d73367b061e54f42bb207db9cf0ef153680b4fdce1cda177192813616e61d6ac407bb7fad882410718d465882811ff01eb49dc1858ad3bcea018796b60768580abbc7e19dd13640afad9e5cbc1f6a75dc64a042bad73707cc98e98b036d88601202ec3017d8ed01852dc5e45e0074df58813b18c98cd59969070a4070f9380edcb064ed0c2a3ae5e81a87c62b055d819af008721204b801b622b90abeeea30cac1007bd9b8833b5a026e0ae95863262462e7a40b5bc2ca6101b33066bc057e57f5cddd7e98c588d8b41b2b075d83b5d460106cc52e419ad3b087db62a042d6c4280c1933066a4032ea1c106cf004cdcd7d93dc7a99a42b2fa85b94b041b314ee01df499d15fb4bf378061a5a981d71202abf0adf9ca0ea18ad7f589d4e988c18610adb1057810ec4025d48c1077070dcea01b245e606c981d5d76d8a81060b80392f0dd418666a3075b89902b7b72577a5f8142abc5370ada4d6ab620060f9c88ec4e958ec2bb80075216043f45ec2a2967c074dc307dd81d6e4a9719620a048dc07772612d7d52e4dc818636a0075ac37194a010aae02b777213a1620114b02b255240afc830aafea3719681068f019eb06cc405bf23e217c860aaf81a2906c8c01cd9d7a93ad7f48f57c41b264e306cbea1ee56c14e7067a0036a58c1420fed9639042ab94e285dc62a041a24013c0bc01a55006e18e5bbc8dc183507ed81c81b8183c0acf974ef5fd2e062927c1ddb42ce5182b6e07ca81d617be6f840eacddc025c84010ae911e51edad14c10e42a660aab82baa0749419c20b3e81b63416d96842cf63786e1070b0de9a9406a35a56f26f007088bf17bda85398025d448152d1394ba0a85108041f630125f809da02ce006d069060dc2b396240ff4b91b3632232060c0accad81fa91a506f942cf63726ef06099b1ab0115f77394e907ec08c4182f46d341f3f0698056e70b2fc2981d2900b74250402dd49412af85db74a042b336eb0b3c8006822d060ad1a4d735241f3b0aab002a1d5010ae94ad403298dc10608818818300acc97f52c978818200cab01f2817e0b0b8dac3bc2ba37ff3210da9758052ec3bc02290609d1949731141f370aaa18f1199ae17bc9b8ac93841fa81aa 0x1070bc1b2306ae2976dce8101784286606d5bb0ba973804079c4532d9a818a324a52d52c7650b5b5ef5285bfc2dfd062b4f884bf1bae4e81060c1498ee0ec179818a30d3b8606c8c0214c90106c9c06b70b4dc28a14f00a28c287e0aad216a5ce810a1fe16ea4e8162d5ba0163456643bc00fca6504ea802e5cd4100b973705bd82df40629018386276b976b3a14e63a00670a0ec1b200a4c82d2012507b63606ff41c2200c484e5d5258ec1061e1bc400d1076e00099ec0306477468061d5bb8021db0021db00215a401ddac01ddac01dcf401dda802018ed007063b401818ed005063b401018ed003063b400818ed00bf020018f94db88666962c0b0d019b87ae4380c54370075436042c6e0b6f9ee402f9063dd122b0e36ad1199c2c327ac079d49e818fb063e50bb193d4ec11a736900bdc18f53c26650b0c1ea88a4385aac9e1bddcd82bfe6ee3e41b14e47b57321b40b790da0024bd818f4388a02c6f079b8381aa9ab418eb068e075a137b0b0a02c644261b9436063e1b8dab018e8a96dc5b041c8f8fb67f1ac197db32a043b65d6010ed9748059cdb8c2c2a7af0afe1e902dbe4be72c002e8de56cd5f8bc039818e75e70c18ee208882c69068c81be21020b0882c3e0a7e839d0810c02bff6e2063c818e40afdc6c805e75e833f5a000bb818ec182c670b87a40b09d8f0ddd6c55f040ffb6a5a4107ad9795798cf55f802ec063a8452977b6a806399ca4187c7a346e0b5f425f27a20b0958e96905842d96fdacd4a07f97a830bd0bf7a90b6c02bf10be13b7f46a056657707fdcdc4ff02c2c063b9af8e91cac2c3013d0608c58d333d0036b22eb063a42d56f949c7f57a43b614a017a00b08d8e16884fc2ec2f5e9c2dae52777a67e7796a606391c9c187a7a146c0b5ecdc41b325e10b5e01a2c57006ef019ef5757fe36f0aff02c2a3fa6bc063b02bf10b0b9ca42db70608400b37ff6a90c18b00b5ddbc1abdac5bbc1bae0aab43b61ca014703ee7f700fe018e97266be0b13f16745756ab67d6a72e76a306384d6ad6355f81850f10a109106ec15b41bb95724193c182900b99a8818e031ab17dc40f04333f7063a1c95af58a8500a8654057b58cc2bcfbd9c95cdfec2daa069e41d736ae7783eb56b0af95ea41baecba7639042b3c4250a0dc2c380f6002242b4fb59c15c4991b8de85e80ec02ba90b806eb1ab15a4021aa0fcc18e47216b90ac53b6a17f82636e22e267e062f10ad7c580b78d3e42b3a0acac2b61150bde80ebc02a1d40107085847b062a83b69d601279062a76dc3b05e84067e0a82be675062cc2ea152010a094b28d56f569062bc9f8f3ff0a07ec63d621c30b043ac03c2c293ec062f5be9ac8294f959a15a59fd9c59edfc48f1aecaed9dc18b56f8061ad9c818b006130ea10edde50a0506e915854f01bad27c56634285dfc288fed58d8a41aa60c36d94a010b69c30acc87c82b39203a490628c06f43fc4a60aee5db000a3b830699002b7673062c48e1adce91dd5090fa018b96f66ae0a167b66d6775a30a7fc2b7f0b69ccd82c696f212a36d9681069881ba8edafc9b042ca357a17201fa8f9418b66f36ab0acac2b2c0b6918d41f99e19a99d019b20accc2a1506010728c2d730c18a5)) (cond (Nat.blt j 20) 0x41c79065fc29680a0a000f60fc065c1fd81cfb0a5f15a81d52802d740a59e136d8e8184da92a0613654a81061ec26aa478072d018f65a65b9065e400fda95b62b05807c0a4f000f00f60fb7f0073d429766bf7b95ea6330a5841cf3079e91e8197d0b3842d2d003ac3d43e83bc3a81881ea36f50bae9bf0e6347ef073d1b99ba1bcc2b7d0b3e81be0066cd1feb753905f7e65b100eb970048064f418e07b67b45e55e300963120428ec62f072c99842af9066a45c7b7fa5e810abe419740658419390abf02cbc071fc1caf6a2081a7c0a8942a260a7d01c7a6a5003c01cbd00eda7606129d4a81a75e93b0400f10ec0e6642eb162b5def96a41e7a7e67e36255350b8801870006521704e07a803081cb8501e35064fc29ed06067143c06ef8193b01bc43f81a754429fe7aa0a7fc00bf0ee0e95320b7f4186d7bb6a0008754005b981bb36bb0b3b59cc1c2f00da9760429fb099ec1cb90a7a9e9c18e1624003883983802ec2b2e00b753505b943622099d9aa41c73072804002ca31004ed072b1dc19c40062fd5a168818e4002f43843982b290bbf42affcba9219057f6176a4a81064cc18b70ab9d0c04f82aea071f81b3c00385fdd3b53a5eb9dad9b04669063072c3f2a54e41cba9539050b19b400e00bb5240b7bc183f578081ca8101e25064bc18b3410b000ba638072b3fb6a4e416bf0788c2c63002b82e17d41ca50728c2c3c12aa96db3b04193f061ec187f52e0b7f41c7801aa42cbb0b3d8800b9750050e9391da400b70b90b45f37ae072cc29340a66e566c062f1f81de985640b7a02e78060e019284fc0712da9ca66519515fb538c3aa552010a9540804b062a90d1967742a423060c43f95a02af606df41c7f06e82a36dd6810b684006491cc040c19200056606e06a663a1a607285aa000ab0ae6664bc078a97a01c818fb002c82c02b5ee42de1060c53d59c9094ff83e558ea76d8e8106ddc1df606de81c790b5f15c406bc43466e63962762b0bd0aad000a70af0ad0aa7e7064e81f1aeded82dbe060b93c9caddc02e6e4330629c96a05e90a4a9b00c632307fb18ca410628018e94284253fe070fc500dba750509a56e98e8197ba63a05f5bf061e000a50a10a70a40a90a362b5e3d95ec3b050901d5ad1ebc2db70609d3adda42e6742c06281d5298ec1063d9ee58cc36e9d601a95b63b0437b92818755ba1fa07da4256553a0a3902da11d07ff001fc2da31ab077a42c290a39800a10a307d07e6253ff0706af7aa0b6c818224e67640b98818f3636cb754290436a552010d954080551c842817f92a1365ca810b5e828e45330b3c763add6810a3802af60abd4007c07a0717a30b6adfed2fc187f11c9c02a5cc410a286a365ce810a5dc28bc001dc1d01e41cde802da87f84bc00a9322041dbd00a7326042bfc0a2e42e3152c7f10b5ce9365ca81001c01c419c1d41cc1b41a81d01a17dc189a85df02da47f44b80afcdbc5cd82e340639002d90dc13f8061b0187767f0a1a16b91f91f5bbc025cc58137b549731a04800ca9770418fd1840a1dc296e0a1e02e2c0a2cd8b0fb61365c6815f706fa6a765ce815405e763dbada97a0598c0061077a028716b00ab9428b20a2d0006b0690607720b5e9fa92b9b9cfbd7d149ee32a56815e0061a5989abd8e53bc1de6001901a419dc7818566757700b5e1fa12b1ca82e28062e168c1e790718d8e8fb418ae53900b9537054d94dd44db8cb076fc706e8828ae3b57ae4e81d8eb93a04182c4bd00d5312040360c5815edca6d81b0407418818177690b5c5f85295af8f9818655f563457c6306205eb0c293f06ce41b63 (cond (Nat.blt j 21) 0x117f17a0616da073dc19f9066901a3c068a018ef15211f9df9566a30ed8618069f6196810b9f82ae3067fc1d270bbc01d68006945e05ddedc18bd06fa82f72063d019b07e16f90b9a41be2075a18e01d675310a2bc1a3c005dc695d1a01791a11a6075067d8297b5e707a9819a0068e019f55c2f320bd842af072c6fb7280a8802ea20ba9da802f2b7622c70768003fad941065dc50a92108042af07ed53706984025484c1a9d952a05afc2d69006805c981a117407217b6f60b9f42ea248197b068cc29fb67b067c02f261a92d94e81722067c029755e107a810073b42f2c0bced7d97a81a220a6ec30aaedaf59843e41920a4d952a04017166c068a41a3b072b91f693654e81005b45f02ae6735061b019a3528063a5bb8019440010a2b01a310a97318057956942ae67e3005b85a8a0aef5d8c036a18c16fe2390679c47ab06eede9c19ac671068dc19a117ffed96590419f76e96fa5e40b8e41d3887dc63a04016a305981986141ce27b066e102f3da7db65a041d350b9a82aafed8fc6b041cbc065980171163245c859c5b418418c5b9a999ac19e20a59d6cc1e720c02a1d081072f82efd0bcb12f4196f101964065cd4902aaa7ba072e97e81b73005845945c0716b6e56fc6f6142e6f071b01d38074c58c846f13d9a5a902d330a90b3edaa16c419bf079c01bb3063c02f3884a952a052ec2cfffc6521904016216d168061e02a6a075e42e7c0658819ae063b1a942c82cec00316c1671666ec6ea061d58913b93bc2a7d3310b9ec1971060e93c418e777c6bc062e419ff5a56ee0b9a1a8765f94ec10f601b13f1650b5b02e34184663065cde85ae99fc33d5d42e69066f13b00371954101913d0b5a826614f8066f1e8c40b8c8777807fe13ac1d30018584f036ed0b8c42b710b5a44066f97d01cb04fa0679419b45ff5e1a9dc65a041d2e0b3dc0584e82b6f07390f0b8bc2d67181d32766118f80194c8c1066ed7c41cad07e06788193700ca632056f5c8c4b46a92b81ce86ef0b3cc016213d061c53d018727660b9c5bac18e107fcdaf52b5ca3f2a596410113c4ecb067fc2e2a0ada829ba0c19634f3067f4282707fc99d7b1bf16c156a067d003c4b44e44cc29b8202b680b581e9c7676074f019f0066f16e018280d8dc1d38066dc19b3066d41ca7621072a42c81cb10a2af6bb196810a68c1fe9004dc4acd13c132061f8021d4d017a4101d39067b419b95b40ade02b790097211059c8292f0a6d05067e4476f0829a04b9072c42b828e9004d029b36bb63407ff16901ffa0a1a802481381336ba0d875380421d4c2010b4e01967061bd5880194c0c100763240419a50096534042e624e107fd018b20a2801ff60a5e400c49d8a4008182400182508a5b05bd066bc012a12f1200ff060901d290a6a9bcc182166373d875b93b055942e25875ba3b061d6d8ec17f9063c5f9d5c15c42e3b078b018ab062b44141f6f0adc02cefba87539061d698ec16ab0bd8419b16b6078cdefc1ffa003e81ce97ba073a82ef1004883e44a1dc5aa82e240b89c2e396225e037c0a9c819aa0a9d15f8012266106f0bb9c1eb007ae4e6a9096fc40b89800f5122121126007541205fe81cff0a681f9818377f20b1ec29776367a04a152f0b4dc297e063841d2a003fc491c8da99fe41cfe0a5fdad42d242818e95680b8cc18a30d8f1ef828710a5a9da0296807f9f65bacec13770639019a5062fc1d2f073d800fe0f80fd1220f76b30b48880639d5982e317ab76b6a47f7073f0297d065c81971063f01cfa0a5e019b4066902a310aba81ec2a320a881ac420a2c54b01e7f 0x10020d0003082d02de00031ed0b18000c6444d000c1b1abc00cf06b0779800cc062c800818b20021f172e007d47a87c0794b0ac1e6069941a640a7a98d81ef50c2c391c46ee7290b6e1ed01c380a3941ef600fa965055a5a9c2fbc076d401819471e30aa1ee6a80a0d8182c5620bcedc9c29800641e70e30a92078ddf819ec06a901a700698446eb0b6d41c352210ac8ddcc1d75068f54faea7f1ac10bee7b7eea281076c400611418290ae076f1fc000dec800dd84009cfc01e00bc1bc1e61e31bb0a24c18266e40779510679ce7252c2c2f0abf02dae76c1018a40b5e97d5c8c2f3306199ab418304f80a3d94801f32402eab561d7eba5a0419e1feba969053c41efe006f46e41fc6e078c80b0b100608db841de20a98850a2e0372013c068ccaebafc6b05dc401bb1e11b707d3860b0a82af7767060842da96bf077802cf10bff7fae98e4176f002d479161bf2819e0141ee431ffdbe01eedca65219041a6c069a1ea1db01a3e00dca33058ad79dbe801b61bc0b21e14c6c41e07066f401d4c90107b8087fb6b9076e9bd02a3a7a46750a08d4bc2f28073006d02c111ba0761b01bd1419bb6f90d753180467f96b7076e02aef0b685cfc2e310bfd43f9bda1f6a568113d068a13a818f152c4f2d7eb95a0401ab1b6346b01c86c037f66b40a8d5dfc1ff0069e41a78069ac28ab0bc8dbcc182007ff82bff0abb02d7e73c0a398212f5357670b1dc2d6b6640b5b001af3027f56b3669068e01a75069d81a780a8d1df81d23073a401aa1af1a92c6d01c06b82a3324187806ff029ae6f1067b419266b2069e019e256b7ee7296ee197a17901e27060882bfd0a0901ff40a08c29690c28ea6260a3ac28b06310b9842abb0a097eea1d6410aad42b6707ff401a81ab1ae1ac246dc6c87061d9bbc45e47f90a0e8283b068802a3106fe9ac1fb17981e250afedfe019e07276ec5e20a6b0025949c10648c02d94dc17e85630bde028630a0e801a9186941ac406fddab41921067a02a2e141a69562739669eb6fc5b042bf700eb632041fff002841a06c46886b028031a67e27e40a8ac186d068fc19a6065d9bf5ba41f97d96f42ee007ac41930064c9b9418a35630679418fefec5309041a68069941a6753e0bdcda8d9954e42bf40a18428620a0f801aa07f1a91af06076819b9c1f02ebe064b837310a8a42a02eab0bb81aa508c1a31065ad8957a8c00a972404007d07e1ad1a817e102db30075326041eac6e45b8061add0bca0183d09ef4192d6e0061f818f9069841a63533536074a98f41d6d005f06981f026e371b073e1a8180680ba84017b07b)))))

theorem ok : empty (outer blk 22 700 23 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_case3Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1.H3]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 22 700 23 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v19 : CC8.value h 19 = h 0 1 3 := CC8.value_turn h 0 1 3
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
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
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v292]
      cases h 1 2 4 <;> decide
    · revert x13
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291, v2475]
      cases h 1 2 3 <;> cases h 9 10 11 <;> decide
    · revert x14
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert x15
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,false)],[(3038,false)],[(19,false),(18,false)],[(19,false)],[(292,true)],[(291,false),(2475,false)],[(291,false)],[(2493,false)]]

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
  (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x43ac03a61d41282f802d0c901b4c983a041d81e7a61c86410be0e10fdc8580439e15318ac10e70e80a85408043a05bc3a7a5d502410e90b87548043a45d401e422e263321760b043d82edd008dc8cc6d889c8e49847e03a48907e88b05845f81842943e4298018c8541170006310307b71842410a106206b50f00a9866042dfb6ea1a41103bc3c02ea4ca01da9e63b04022f2252391ee2310fdcb78041a001c840810b72108044f02e1c42010b87408048a87c61b05d24842810e00a00beb7ca92a0401f81e91f50b81a52222282261e32301e51fb1fc07413016d0e8075160401cd45565d969b702b490fda878042ea0ca010ba8748076a398ec11320e07002211fd1e41f622312b07013b0eb1630fdba78043f6e8a0175a0bc0bd182fc01ed0b017d1fa1fe1f41f31e12282201eb06c1281650e006d138201acc34e3c580707a0bb0bc21a960a0661f98ec10bc0fda2180428eeb24ca8100dba220401b91ea1e71770aa1b12221f41f81bb1ed1fa13a1220fda988041921e594a8112fba8c65b0418c4f02e6ea318ec10b606312eb87c62b061ca582c10073201042e1cc201879653a040261d1c1879432a0402610dc1832960b061ca586c16830a70a8b4c932a042a401e81be1751a71b81a91ea12a601881d0842010a721080552a0ca8174a832a06e9f18ac10fda748041b41acaa7d985a05d6a58a81da7e65b041d48420106c852961b042a14c601b4c852a07b7214e41002e9d520100ba7540551c842810ba54080401bd1331b41a91b01a816d1771a31aa1b61bf1711a11a41731be0be0fdcb88043e81d4018c84c10ec0760bb07c0f40fdcb48041a81dc1d001d0c501009741504025d09410e4009743504025c8441721960b05cca582c1eda921907b7248641054210804210842010e50b4210806e1324ac10e1b4ca92a06d321ca810fdb848043f6e9201edc876905b0b8732804fedba9690552a58a8174a962a061ea58e813f6eba62c1bafdc8a043ee952010fba748076eb996c10a8edba75907994c42410a70a75318042aba61d4e410000000fc117417100ba9840402ea58810ba872807b72a5a41a87c63b043f72a201004d45cc4ac4f45a8021c84813821c84201edb876904c86582c1e6321090436e08601dc9e63b06e324ca81005a43f04d570b65401d08481185004b43b84c859c3e84cc2c42c9d258c681502cc01d08401442e1c8601b87c64b04013813a13f0e51251631280e912d1620f500fdcb407b7261a414d2501dc3f6ea201dbaec9b042ea5d2010ba97280450fdc638061ff71a810a40a50a60a70f872180401300ad1381241220eb0fd00c9875041d261f192c108742180421d0c601749632a065d318ec10750049c3c83d04c44c82d01a481c9183f72620100fdc9407b261da410fd98480419000ed0ef12d12b0fe0a10f60bb0e112412c0bf0f80f700edba5043fb6a20100dba82041883fb69e0100dba72043fb6960100dba52043fb6920100dba4207b725da4100dc96505eba5c64b06e9f192c10a542180429d086010a74318061d258ac10a8741806eb25d281bac975a05d5258ac1749652a05d2594e81749621a042a1d5201edc652907b7188641875963b06e9f196c1ba4c62b0429d4ca010a421080594c84241003ac380394389f0b60b407d0af0fdcba8072ea1da410fec978043fb262012ae7f71a81edc642906ea3192c10a84218042a10c601849632a0661318ec1dc632090400780a30640a80bd0700fb9728043ee5ce01c973219042a1cca01987c63b07b18c4241ec6321905ca58c681879632a042a1c86010077c1d7b6d90a4101f0ad00986530407c1e02590c60101d07809642180407429c02618cc101b0a700976330406c294025d88c101b0a300976130406c1fc026180c101907f00976030406c1fc1fbb661da4101e0777f6e7b5ac101c075776e7b1ac101a0736f6e7adac1018071676e7a9ac101606f00db965040501b55edb9659040481ad3edb9649040401a51edb96390403819cfedb962904030194dedb96190402818cbedb9609040201949edb976904018700edb9504010500edb9304000000ff05a000009f07fb6e5a4100700000bf0400c841c100414010c84c10000003bc100000cf04010c8441005400326184100830032e594100628032e58c100438dcb98769040000008f045000005f07b72e5a410000001bc10c02e61841004140261d94100000007c1000000f040261d8c1 (cond (Nat.blt j 2) 0x510db8548043f85851126b8ca75a044c8381d1210690dc97480725f996c100fe90c50810850c8f9909d08d09829829c0372e9810dcb84804372e16010dcb878043fb2e2010a0587dc3f47e02dffa98424114a980210c90184b932a0612ea4e810f600fc0fe4fd90a0ec8fa8ef0ff0ff509cfb01f43e02c89dbfa988641ea63209043b41e802ea5d811ed2e1321650b07d8c842411360ba732805d2e4ca81fea650907a9fd8ec13f2faa5e810ea06234cf42a4fcb7e65b0552e4ca8112a0dcb548052cbea75a04e754a62b0403ac3e03b64212a93f937c3ed37a3b43bc3e73f7dcea98a04c983721d2010bc06a06b00dcba40401d8c8012eb33e12700b974204b8216e5d28126c0dcb7480421508601547632a055258ca810b97548042ea5520106c542e98ca01068975a63b0418885d4c28127b2e98241fe63109065ce982c1cbe632a072df98ec10dcb2180486dcc28100f88f843298c601edca60907b729964197a653a0654e982c1fe65309040194c4c10b953180419c03b93ac000002f04daffa98c2410a1ea6f53b07d4c84241076532807fa994e410ca6528061f299681521630b04190036237636637237a3a236a32c3b73683a33ae00eba910429803fa99412a10b31e526e521eea528187ba64a042e5c8601006542707b6e98a41edba63904dfe63219065e98ca8194a632a043aa5d60145d658ca813403990941fe6210904019484c14d4565698ca81582e548601fe6542904900db8cc8bd8de8de4cf0e8ccd0dbe1e5952810065437048d01eb2e798ec100e6535072e7992c1cb7e64b072e7996c10b9421804372dd60187b954a05d6e4ca81009542705486582c10875218061eea5681875964b0655298ac107542180403333622e51f833c32933b3682702ad783aa60a01cbea98a043fb2d2011025d0860117c2241ff821960b047fc880884888036932d1f233032333236a2ff36b3352fd33632f36200edca30560ea9838060c6582c15436e0c601b8ca93a049903aa612010074324049a436e1d201b87ca6b055edca61907b7298e41974a63b064ca986c10e40e600db844049f436d08601fe63209045a07c0032f2fc2e41e12ae33133832517d1f92290ba00fdba40403f7290100edca104d0fea9880403b2a4c1dbea98a07abf71a81fea642904032a60810fdb878046949b2e32992811ff1ecb8ca97a07b7298a4122b1f8974a62b042c803202ab2e52e32f02f527d32232b2f632a2bf2bd2ed1ea16e0f300eca97047f07e990e81bc4c1d080b51bd00e6435046fadf24ca811be0fdb728043f6e0a01db7e64b046d82dd0860106f0e12291a01a10f700be0c84b94be8bb8aed222116617c1ae082a491bb16e16b00bdc6a4bb4bacc84ad0ac0bb01a83a82a82e10c601249848c46d03849653a048d40849532a042dd4ca01a95e63b05e00be4bb09bcbc8b94be8b887e88dc7e4286e32a52811b11ad1a81c48c02ee2792b31a02e22ab2bb2f92e32ad2e40610b70b97328046dc1e402e6104107f16c0b94318048d869c6a42caa5f98ec1a94e63b0418ed72a52811fc07a00b9cbc0b8caf49b0ae4aa8adcbc8a80ba45e4a98af0bc4ad07c47c06c44d42e84dc01084081160120161225162076210807b7290a410a41fe62dd318ac1b84c62b0570fdb748045842e10420100edb85045ed50f1edc65390418c5885d110ba985804e854962b07aa4c86412c6882c060087521061d64cac1edb8529041fc2e15020112200a8ca98ae03e402dd4901b7ca95a076df996c150586df254a8151600ae89d09a858ca8cac4af09c0aec9c8a84acc4841c6d32a4e81ea93109042ea612011b7b4c973a05cc6582c10b87318042f6d325ca81872931b07aa5c86411270ba9758044a46ece00fdc84041b43f61ca01875961b0761f996c187ca95a0401d4840112fea95219061254c68184c952a07b7254e41009f09c88d48e49a4a9c8eca989b08f49f82b82d86b03e03dc3d86f83b0485512300ca840041e43f7212010a61220fc0f90b10b50b80e200a8750042e80261d541987e65b042e84942ec2f02f42f8027612827f27222f23526c2682392652782a12632662a02331701601b80e40fdcb58043941ffb6a5da4113d16f17d17e780261d0c1b5c974a0469002a5d08113fb8c974a042d5086010f00f30b84218043b83cc2a5882010a96308042a58ca010a96508042a594e0184a962a04493b7188241edc630907b71942410fda84807b6a1da4106107006f 0x12b52742262f526d26e00a6535047b465ceecded1c41d05c850ed76e329968122527022bb8ca53a049b54ca986c1014fd3f0fbd4a95a13a14814894b54c8ceca84a8b72b996c12321283f8342e14c2010e90053101041e03881dc2e5d4e010ba953806a1f996c1a97e65b0403aa5541ea9510905b074ea5310905cca546c113e3b587ca53a0404e53e253a4ed5325254ef4f52742752a30f6226985321905323c85ca73a0617298e814681f82f4732a61b05180980a9898c05214a84ff3bd4e44f74f84b64f04fb5204ee4ea5354e627e22122e0a826126323d2362371b7db9e65b04af610a582c126d1fb2f23e646923d2f90b95328049f48fc03aa4d412373f6225ea3210906e32a568137b27b84ca32a04f3eb0fec8480721798ec187ca32a0452660754208046e02b43721d601a87e63b045002b437215201a85e63b0773faa281013e53ed1d93953a12c93f54912913b92f92f139948d2d12d93bd2e07f01d86a43803a8d1eb0ca96080502ae2b007bdcafe9b0438068c1b8dfc1bc1c01c432e00f643722b0f707607c0a832a0a00a136d1b73b03b60a20a30a40b85328049fc6b82946c02988ec04fe4e44eb4ff4f54b24ae5204b44b84a04e53402a5d94136e32e3703909029c3ecbc86c8dec1982a0fcbe985a049a502382684428e16a5ce810a0011c12993e939d3ed2c138d3cd2f92d13812a93c53f12b91f138438859c7ac2ac1b019c1a0de5a22c36b32b36c43036d42122e2b12ef00ca64007faa1da415038402e1d0010a30ff1bfdbae63b042d36d398ec10db410804a31a960a04caa582812a16ed328c68154ba32a045cc6943b81ef2e3996c1cbea85a042e1d4e01073531760b041c404eb4b44e24af4e437447b4a14a54b24ec47f4a34b70b31c2d02e5d36637823523c0ba9738046fc7b4fd48d88dcaa0ff07b94ca586c1f653219061ea54e81ea9f65b0404714e74e64ae4ba47947b4ab4a94a80b349336413200b98420402ea10814252731ab33e202cc2cbfaa4ca41011b538538d2e12b52951d51c50dd3891cd2b92e42a41c8e3cd81312e342ac2b02b402ea14810c4d09b4cece948c4ebc4e0eb45804b84c4616716413913a13b16d16e16ffea9529045c04f04f459404be4784604bf4b94e04324a14a24ab4aa4722cc33d34e3c02ea1c0127d0b43713c6df6e798ec14058ffaa50a4108cd8e80a884a503a80b13aa011d11b11a929929d1b92c4db899c9a616a5928187a965a042b8fbc38421d4ca010b10b475a963a042d02d404614b54714374b04b74ac43d4294ae4784654a147c46f4794b64674694a246b07d06600fea9507fa61da4133200ba8620402a1d841edba769049c029c6ecd93faa5da410fc706a719398ec106cdb9e64b044d192f30a3127ea9f63b07a5fd8ec12720ca93280402a4c881324edba959040372a5410670a96528048d5cea5828100e652504eec2a54ca01531960b04a2ac009742704026109c12ed13733033687a962a076e3996c10ba8758042e14c6011fc12b85a963a044b02ea152011b6011e90f51990b51ec7fb6fa5d28126d13f2f6b4ca32a049fc4b3b2e1da41010a50e4888cb8bc0ce804284604383fc3ea0e800fe63504883f8c842412edc64e32b04cd8ca803e643443046c2f943747042a3fc43c47142443d46942c1610bd12913e12312a12e0ea9858044fae7aa5a8116012912a00a976104ea7b729da414c3f8e123322b8ca72a04700ea637042fbfa8c86413ab3b7247cc36e1ca01edca309044ec4f1c868c2c11290bb0b600fc50f90c403a98cc1dcae63b06e3298e81b8ca32a041ecc86982c1010b0eed180fd50a0fccfbcfad094fec2b0ac09c0ac45c85ec3f8d98d3a1)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x100ba953049ac7e436e8ca014603ab3ec321860b0403ad8cc14f84a7c65e63b04c816d07ec5fc7f2a1ed8ec10645952a4ca810dba54804e0975318053fcdfc0261d5c13bd3b4853960b0436dcc6012a62e6009872704cb002a084810dba218044bac832a0569772398ec146916d5459c063363463d6671b50dcba7804ea7b854a04a8d5cc9d899805f55ef62963663063162766466e6215e76236395211b226a26b06d42d37800ec633053996d96a01a11a0cd55f801d50c41429874963b049d15d49815d0900ecb850429cf1bf26cdcfe98a0405bb5ef5f963e6685fd6343c6e8d84be15acfc0bd802a1d48100b87500436e9d6012ec1159a96e1d2810fecba8055a4b9cd8405b55e963862e6625f71b40dcba58043f6e9601cbae63b055876ffb22810fecb580558721f98ec1b5c874a05584063a5eb5ef6260db8758047ecee0b9cdd0ba4000dba840436ea16010db85280616a4ca81017d56d17b17897f97fd8cd7917d9799398fc85dc1a53d92b46acefcf84ad55a52d46c325798ec124b888e8b805e4372a160100ba8500423ee4a94ae4ad1b3017c98c13861ee4ca8100dba85043f6e16014b747b2a1da41015f57d98ad8a96ad7956c56e57d57c98897c178d6fd7b4ee1580ab12b02e94ca010a9621807b18842413e6331c97e63b053e4bff6eb992c10ba421805a00dcba0052d80150c90147d0ba54180437295201ca5e63b043fb292010feca88076ffb2a81a4c932a0693254a8100cba87052bfb24c42412a3badc97a0437261601badc98a043725520106f854931b042e948601954e63b053ec5dd4aa5828142fa85c62b042e148201425db8e95b049e4afee1f256c1011cd6fd7b16b55b16997895f15e96d96dd6b96815f9785690acc7b86c83c4adc19c372e0a011b21b31b400cba85040372e1011b300b98220449049c02ea1c8100a8763044d4d1292d0d8e911e0bbc406a43f0e537137312c12d1ba2674fb1ed12e13a4671e146012f1e2427424cbe975a05d52582c1014d56916955ed58d5f51a96b96b15c55dd6b56e0ab8e84bb0bbd1d4aec4d4bb8bc049a16ea528122e4a53311e94ad4ae4ed4eb1b82634f74201e800ecb75046ecb969d798ec1c75e63b0773fa9e810dc75480405a357057e5a01a836a1a9435ea93209046a405ad5a55a156c56457e5a90f540442a1a64fa1ab2a084ba63a041ac032e9841015bd6854bd5c55a56896d95955856b5a26c46a0dc8218054886f86fc0321c9011bf1834a24a023323cea65429048e07ec8c019805335655b21f35a453d56d57d4e33712bc1680a3591d86073207dc3641945d87eba994c2411e022024b13f2805311f157b56b36f2ba1061f513d1ed13e1bf207fc053056a57b56257a1ba36e2b90087544051e91f11caa5f94ec1ea975390794c842410f4014d56a94ed4f55d95955d55f0e16023a1b23fa208e06c10f81ec8d91e088518cbe87e6a5f8cac1137136dcafe3b04f97ca32a043725d601016816915f49b59250bc2138139010b16914d55bd4dd4fd5c15f082be308d06b0fd00150848123143722f859632a047e42e1486010b975180458ee17292c175a421a04ac4057357456053056f56316400cba9104fd83d42a58c601dc9fe6b046ac042152e56452c5285795305205652e22b32b4290b53992e8c8ae329d281187de1d2586c1008754607b1950a41431b87c65b050c4053f57456b43f00b874405d298ca81231233014f15c14954e148d3fd3ed4d54f95c53c54d8e80f851d84f52c49c85888dc6dc8fe6b0772bf9ac117006922e146d980a10f20a2013813e14bd5b0fd54994cd4dd3f14e55b548958d4c15954e01cc8e44d08d49984a44a83809e49ec1accc4480f9cfe4cc84842ea60e01 0x16fb76007c5ec5302a56af06812e7c1999dc1c96a9a810e4300ba8530458d5b57ccbf8b84bf4ab0ab407396ff76476077972d72b73e73176377873b77007a6ad06612c757a94b8a8c1919d41c01b19ad6a19f90dd7a4d957a06b85a2a1318ec100a8740043729d2013c3f59fd2c14c8beda98b231232851960b04caa1468114fd53cd7c43cd7aaeb214e81135dc8e65b0721f996c137201b81dbdbf9cc9c99ce9d9ddb82a194e015764705335e70dc9848043b5566cbac973a0406e2731008653006614c424150fad7b85b329f996c101bb9ccdcbdca9ca1c89ba1cb5cfdda1d9dcc81a56e53f49c99f150fb3136647c02ea5cc15b616517c0a97538040261d4c127800b875404b9df3859b29f98ec113800eca850455b9bac875a04916216119529cca8198732190407206fe6e472972573e73d6f26f472873573c7d9c8b0f1ba4c63b056b93c899c863951062f56c6623fb5ac13b17233e444851dd6d552a1ce81166bac985a05cca586c113a6380ba5318069725ce8101af5c89bf9be5bddcddcd9badcb9cd5bbdbf185a84ec26100dba40058c8d258a15958ecfd11982e90420166900a43240568c4c839e93260e813eca4c831a04380ccc646c854c63b044ec3fb2160162e0f4a4c973a051e91e406ef6f007e5f05a4016d1bbc2a6152012b1226985e63b047fd6a03b568406f16f57295b16e26ee6b86be6b06ec7286e46aa6ef2d4e58bcfa15e8bd95e42f44fcc1be4724635b253542b4644fc0ac3ab2af4fe2ab00dca8604ca855ececa976906a5f196c112a1e4a85c63b048e4aa406776ab5ac6f06ec6b36ea6b97246b76e76bd6e9195d4bc51b5098e994d18a96b53e002e1d0813e23e15732750b71391aa5f192c156c47246d62c46e4bf5af0e76331260e5ca9e65b050dc7811954ca582c1425019c9b85b89ba5a81ae1ae969da99ab9ba9bfdac1badad04d4372a62010b23f727142aa94c63b049852f16c109ea5f18ec13832ea52010dba948050d168d3816f91a802ea5181ca9e63b043d43ec3fb29e010fb0fca4c632a043f94ec3c040e856f4fe5a362c2791f73a43a643100feca4043faa1e011f027a019999e9af99d1ab9afdaa1bcda89ad8b992c899429c4ccbed7f54ca9d718ec1095acf913e89d0dd006bd6bb6a06bc5af5bd5be5fc5fd00c6525058985f48e406746626706b56f06e36e56b967e6ba6b16b26a86aa63e6a46bb4ae3f943a5a23e8262375233d64e63b0419a16e4ca8154372ea2010aa0694c9d82fc48cad0498ae8e898ac36a086010fa821806a2e5d281a8dcb4a0499f2d398ec153300b4314058d002d08401a87d64b06a372de812f85b02f72f65ef974e63b041b0adcd917e2a3fa5e811ae4251b0e95f63b06a2dd5281cbe952a04da42a148601a8b975a06a16d92c15e52e301ac1ae99a4a914cc7ad388cf0063a67b6726b96686606a467c455b07f552300a7651e01b41eca92e1718ec1154c5381b33a5ee23a0a85328049bd2e61ea4ca810dba87804063566f67a67766d62767e6b56766a066966363b67f2263159c7e1022b0a2501d89fee17192c12bb0fecb78051c4ef0ff4198b570315fd7ad5d036ea1201dbfec9a0612a4ca810aa438b8c975a050d56e16eae31d52814178c4e87dadd718ec10ef0db7548076ffb1e81018c19d18a99919bd9899ad9b19fdaa81dc7b454683b33f453c749c81c84233b87c63b041982a1cc6015e0018bd89589d9f19e99a18d58b59c59b19a58ed985a998fd9f87a94e402ea4cc107306ea8b932a0402e61581) (cond (Nat.blt j 6) 0x4d43106527a1675ad7a5594adbe05a576740ba9718056cd486dd318ec15780daec021cc9816f36f26b76ac0aa550b16440060ec1822060c818257e7060a1fcc182b060b1fd418606e87f906098182306185ba41856a5e85bd19c1d998d1ac1da90b527a277b5285272e74c9d858dbb42ac99080b684a952a04ef425fc69bc546b54c07f3060f9fc61d658ac176e676ec95219042dd4c601b7dc95a04006085fa1ff90994ed213953d4c06e006080182e7f37f17eb7e77bf0608df95fe818330609018387ed7fb7fd425649b84ec372dc6010dcb738050f52f4694032e9d4100b97120402e5cc8143800b97520403b2e94100ba742059f58e5dc54cbb18c82416744f66e37f6e7f9ac167e63e6250657346aa33712c6a884ba92a07b2a486416775fb6bd0f8740804021cc901152de1ff99681eca953907994c824152b00021d4d01087540804025d4cc1549210a06a5718ec142d01aa1f8df89fb018207b57e87bb7e57f67b97e62361233641225316306717263ed087410804181a3e73ed4b2a4c824166b3ed490c909431e00a474ba31a04ca807a57f07ab7be7e27777a97e47b77e17b57e87bf7f20fe66d5cf90fa4f669436df98ec100dcb76054b0a66a6d0b9285123f3364fc47c2e730de212594a81edb65290558c5e86a44b6a12d8ac1185c44d6a1ed96c15a9075a75b63b048e0369d5201dafec7a04077b7a77b87ad7e67a17b47ba7b77ab7be76d77f7b57f27a57e80f4524edb62190588468a9d2d8ac112545984ef4b3b832c4f24722bd84b953a043c212e5ce8163b84b732a05084fd1d2d4ca81cb5e63b058ed1c9d52d8ac13686f02233ec16c16e1af0da874805bdf6bfb22816f95fd66da7dcb5a0407b27ae7e77bc7ba77d7b11c3a1bec2d0dc32e398ec106a0dcba480692e0ca81a4b983a060ca586c101d9deb1ea1e8de89f81f85de5e99dd5dddeadee1efc3898c95d98c4eb58c05d0690eac5f91d090656721396361316b357747a47b14e8802e14d814fa548732a047a4299af6d725ce8101991e85df9ef1e91ea1d8def5dc5dfddd5e885e8184e9c2f98b98b4ea45c0566e63212d6af470572573476477704fc9a50f97a04d44ad8b07c82fc494b31611012f00dc97405499b948804d5bd071e00e41b10bb195a9163533969d6ea4e811fd13013101985dc9df1dedee5e85e95d81ce9dfddd1ee1ee85b4e904885dde0bb62b62a3a6b84c63b059a98b84a5aad1b15b95bd1c91cd813b26543a1ee0bb1b337d2762ec5f30fd00a87540431bc0b11ad24372a120101e858f5da82dd89836ea62011240958c077f77b7b47b377676c77873a73477976e0b56e80a11670780a76a606e619958955a5890e818b5912237e46712c0fc56a46d5bf46e00853260421484201444d10ceea7196c123d0c6acdd612a5ce8106b0ff2e30f45ea01dd9dcdd95ebdd9ddd0deee325ce811204f85fa2849db983f6129cca8184a953a06e9f18ec132800dba740480db7528043f4072e77376f7a677f73c73e76076d0a95f953d5f713b6a6dc9e65b043e6d3254e816af752961b04c8ad31d4a810875318043dc7943e03e403e276772873076c779076530806e3194e814a123cec65109052329651a058cd6ac073172376876473d77d73f77c72b73376777477b07e5ee5322a76b106a1300610686795ed3695ac6a243b07407066f0cbf8ff94a96911fbb2ea5a415f43d0bc18d9e9394072f77a72176676273b73d72d729 0x1063e018e8062acb13514182da4b972a04ad41864a4b632a05e9fb2d8c641061840063ac1875062b418ba062bc18e0061b418ea0639818f50628c18f40629c18bf1cac803b2e5417e62282b30f45bb6b27a75fd061818f847e14f800b9744048aa96e5d2814f8060c1fd018324fa0a91a54b937847b63d7ae6ae6f90608818275205f652e4ec0018bc060fdef1ea6a1ed92c1060f40063b818b10628418ba061d41863062e418ef062c018e90ef06973f7a267a060ece7681744b909ef1e99e9d1f4183c47c0609d1edec03840061b818b00628018af062e41866062e018a8103b81a1cf9e859e4d1734b87671a86ac5f7676060b19d0894ae1ebe16a5d28123d4f41d3d4d893dd0d7b25d4e4100186b062b418b5062d818ea06284187d0629418710639418ac52b062c03ac195ceddf99d8a1704b57646a95f4673060a5fec77a67a34f93747b83796712223777ac00ec653041cc2f08e81d94c60100fe6550725f94ec1fe53109040061ac18a7061d4187f0639418e4061cc18bf0629818b0061dc18af5725740e57dcd5de19c0416a4af73e060c45199b54cde8418323717fd654c32b05e955882d88d1ebd1c1ec51c59ab25f8cac101da41872061d0187a063841870061a018a4062b418ac0e2775060b803b18dc1ec3210904bd478969c4b0d56d56f4e94eb00ca955069530cac129e85e89eadca5ea5de94f14aa1ee95281368a94c32b05cf6eb7196810094212059538cac14660ba92180771bf8ec1a9c632a040061fc18350619c18b4061bd3d4183b7e51716735be2c31af5231138d3e5e00187e060d0186e73b061997b4cc99c96f44a97c53b04700c532304fe800618c187c77462077e52777c0074214054ecc8801d504c10054210040060b41825061e01867ca9753906a5f0cac10b97528052d13e1485d82c14b17643284b0ca97419052b4072e7ff06084183d061c4182d061ac1872061a018a1061e0186e061a418a7060d418a50618418a60609c186c0a720af06a55b91ccb9873209052a4816d0087437041d95adbd1ee42dc1dccaca8c5c9be887366fb15699f9803194d412ae2af854973b059d90a023b817c17d2a636013f17e3b616042600183c06190183006088186713c6fb3a63e93b413f3b542501fec1865061c9fe4186c061a0186b060dc183b7280628018a11680a100e7630079cc842417b316ca4b973a05595285590c917984c45c5dc00060dc18620619c183f724060adfe418357f1061f4183e061a1fd4182f061f0182307d5a65e76097306287e97bd6f612200a9842047ad4bded07d5fa5a8c01d884016e627400c642504476c1ea23a77a77c4a27a77aa987c65b0529fb194c24100186e061d41862204a8036e910177453b5e2001860061bc1836060fc183a061d41874061b018730609d00756e60819c79539d295d9d881f85ed44a03e9c95dcd4a1f8178406fb060ec1835060d8182e061cc18743c312e46057d40928aa45d883803b2a5410dd9400619c182643943c2a93ae0f7620001866060f81862060ec1c54e08bac984a04032610811224366e500c864704bd0fe13800060941827060d0182e060e0186d060c9fcc1837061b1ffc182f7a1210e55d89009843107b6e50e415b526d26e2721402e610016bf6fb5b50decded0bbded9b8e92e1ca816bf001867060b0183906852f1727b052e0fb2ee001821060b1ffdfec1866060c8182e7ed060ac1838060a418677f977b13467676c095c16c50cc19d4b9e9d852d7a812b0af2ed6bd6bc2726e06f863a5b26e300182006195ff9bb5fe1fb0182a060c01827061801831060b41828061995bc0261cdc1670))) (cond (Nat.blt j 10) (cond (Nat.blt j 8) 0x5ee14e81a81fc2cc024c84c1279062a3b6e48641edb6519041823060b29d2e4ac10b41fd063e3f994864136b6b04be87b953a0428d5b8bc418ed00feda4041874a4b532a043fa9d201a7ecb5a076d798ec1b52c61b06936d4a81002e4196f067a0197b066cc19ab065d58a45fec6319045ec6f53b058064c819330e5061dc7c58a82998ac0065e0196c0b60669c19a807d4b20e0245fec630907fb18ca41529630a058e429c0065f019a90669c19b10ac06698196e0668c19a4065e819ac066b419760668819b714abc1e52b8653f26034bd8594182e06500cb633043ac18256a71f05241e607d061cc1830060c418ea1ea063b8cd81d4cd43fb612012fd00da8420400669419b3065e0197e065801970065902a019a20668c197f0668019b5065d819a8066a4aac1d52aa92e54e812bd20bc458018290605e71ab66360c85f2cc98c803fb616016f300d985204036e14814381ab77a6a085dc63a05de93f06f9dec1d6176dca8150186a0625418277f8854b92b05dc40065f4298197a064f0a8c1ec9ebfb0c824100ec635040065e81978065ac196d066c81975064fc19655bd2a01366fd0bc2f728cb036a1d6011018fe0bc0b0edb630905ca58c281001976066881935079065cc193b065c019710659c1979065e819a407b065bc19ae065949f07b5ee87b0681fcd9d46f93cb6e398ec1d87e63b041a4dd0183f3257fc575060854b62b0418a8766a4d872a05fadedc00659019aa063e0197f065d41979065b8c2ee1786305b4063882ecda418750f2d8c82410ccb0006480193a065cc19625b0061d418aa0b700196e065841c4196b065b01968065a41dc192d064fc1971065c819a727412a7f317d28032dcd4176666c7674e91ab3818accb186c1060dc02e4c8417f3060d029484201a54b92b04790c4e976dca817340eda548040065981963064dc1974064e4196a063dc1933065b81a41964065f8193506494196106f064fcb8c5b58943d8ffc9b0489fae92dcca816e80a70f1527421a0549d8c68100752110418a0cb631090418e373b5aa7a6fec6109045f84c65cb186c1b72c61b043b25d601a4db72a0403fb2541061c3fa5c864114bdb6a3a5ec1548731a0436a1520101b1a62e8daecb8a04b98064361d52012e1d8ecb7a04afc0064c545aa064bc18f6064b0192b063e0192e2370a31c28a92d94e810a4edb6509076e794ec1329650a0692e4ca81016901926063c018ea064a4e501963063d81939064b818bc064bc18fe00e7650041b3b6d94e415e3e65fe3b0692d94a810a05b2570fe6520907fb0c8641062a818a9087520806e930cac17ec5b22fb2704e956600e9752041ad58e5d38cac1060f01a402418bf062b7fb190a41007062f403fb1941005064bc192bfecb9690400c18f300fedc6040064981927064c01931063f018ab063cc18bd063d41922063957e04c418c994bb9e0608dd7a0662160657dcedcced9acc7e11c2060f85e9dc5bac0064981930063ec18f7062f818aa062f01925063d019210639018f5064bc18f2063c57dc4c185f63b6153cc188991c66113f2df8066f90a8710805dfd3ecbb1c060847898c0186316b1eb0f200c9755053c9d983c9ec48879531a053001926063c018fd064b018f7063cc18ba0629818b806484192b0638018ee063b41922063c5e260618f44ec77bca87b62b05cedded3dcba187fd5f212b4d7c4ec46f98b1ce8aec4ecd80ca03f57cdcfd8ec183012c060fdde859fb25d0a413a4060cc18370ed76200a7524069f7256810eca4b952a04d5ab39ea800638019200628018b2063ec18ea063dc18f1063b418b4062f01926062e81925062f818e80639c18fc063ad27764f260b8d37f85ed126397b0eb06e589c8e98dc4d44bccecc8c3e17b9ae18d9cd4182b127162060e8f775732ec97219042f4dfd3a2a3725e817b5060b42a1c8201060c1de003f6e101875960b043f61d2010075200061f725681ec952090612e54a81edb9539055fdd254c68177d0018e4063b818b3 (cond (Nat.blt j 9) 0x167b065b90cc861942811720bb2e3740068d8193f069f41a701a2069f01aa2068a86a01a3e069e41aaf069c81a3006a8c1a7a06ae01aad0e2067b10e1d771065a82a02a432908601063eddf5aa9aaffb1886417ae5f90b8628dcae64b052c0ef0dbc2902801b91d0fa50c4372a0a0100a8216041a0525cd003995141007653006a31952815e2067b8196167d76a677331001a79068bc1a740699c1a70069c41aa617f06a901a7606ab81a63069e81a695f2061b5ee1fe41961065902d434a1106fd9d9db019b467c067b4f9802a1d101065f06ac006ab01a6f7f8474067d42c80068b01a2a064cc1a71069901a6e06ab05d01a75069d81a77069990b11765061a9ed5fd8193d424065a5d99094197832d1a906784197a5f41bb075066b8fc0bb8fd59b4fd00068ac1a7a068dc1a31069bc19fd069b01a751750699c5ec19f9069b41aab069d81a650698c1aa0063bdc8ddc5e8d7f5cc365398ac167d0ac5ed2b967e0ea061a1ecc193c0dc9328043b24ca011355fc4402ea1cc11b842a17d064e0197274c932a0436ad066a148ea17652c11b43e8063b4ee018f066d064cc0068901a6e068f01a79069bc1a7b068e0193606188b995324ca816641d9a99c019e1a8dc54a06a371d281dce975a0771f996c1066a2a31d52810019fd068dc19fb064901a620699c1a353fd0a9832805cd5cd8183a7a500c973504192d2fc064c4f8cfb419b0064bd78c8614c281753960b040069881a32068f41a30067e01a63068b01a6d068e818367a17e2064a8fc419a50a8752804b81bfc7bdbf4ee9dc0ea98fee1f24ec143ddb8e64b05ff45065dd9c0197e671dbe975a06d724ca810db5218040069901a70068941a29068f01a3342da5b984a061d2582c1065d14f001d0800176b0db720805da40068dc036a11813a084da81a04021084010019e6068b41a20130068fc1a32138068c41a28069a01a22068cc19e860fd0ca9086813e6065ec18257707b1063e4f9d8bac732a04fceeb194e81061841966ec7f63b04fc8197906a065a00369d1015ab14193900da874049065e819302d0b05d86e59a46e8029508411c36948601001a3f068f81a2100dca80041935465065d8edc19a63b60634250019ff5be00dba8004183d4733a53a40019f5daec97a076bb1d681975c63b05d5318ac16610019b6067b81a20066a019fa120067dc19f8068ac19ff0688456fc57972e5a833d3b1060190c4f88196a061e9abb6e798ac10639dfccf958a8fc002e9c9812f839d6a4ca81774063fdaf8fb52f52c01f40066c819ea067f019b8067b019a4067d83f01a310678819fd0689c19f2122067d019f3067edbe15d5ca9690ce4eb4bb1c00a4212050b0ef419656244d89418e37ef0da421805af5afd100a5423040369510124d88fe0de4192500ba82604bc6eb195281060a002a1d4413750648402e1c901654e63b04f064e93d76bb256815fd44029d0c416ae063cc00669819e0066c819ea0f0065e019f1066b019b4067c019e80679c19eb0689419be067ec19e60f65f9206b9bb1bf95e1aac2fd5a57e9f91cbddc018b83a223037f060b5a9c193b4f24f45a30cec056bb3b6063fccec1822063f8cdaec98a040067b819b60688c19be066f019ef0679819f9064d1e8818b60a97218056858c5e98ce8eac19615a65f05a45ea6e14af0019a8067ac19b2066d819b40668819bc0679c19b0067983b019e3067b01a21066e819e40f2067b419f7062d1ba15969ee4ca817bf72a76b37a060a1a881931064d9c95d9019344ed77f6ae6b073b0754318057cffb1942411a75f33a9061a9ad036dc8601065ac369c86013ef115fb6fb262813adec9f63b0418fe6f45f16210019ef067e419ae067c419e55e3062b9ae018b0063fc18af063f43ce9ee55281954c63b040066f819b1067a819ec066a419e60e7065f419a50678419a30678819f6066ac38419b8066f019af066ec19b70e3066e4b904805e88d5d84182223406232b3a7486e819273d71217b76bd 0x15a86b048036ea581a9dba4a0402a5d0010dba748046069f858ddc1f8c994029cc8014eb1280b26b40f477500a9540053c1cc9a981aab066ec2aee9718ec14f621a530a04006cf41b3b06be81b33067bc1af67a806cc88e01aee6c93b472f6a306aa019b816afec6519041b803b19541219650a041d9442017a8fec510905e9aea7146c117c00a9210042853b4006ccc1b3506cac1ab806be81b3f06bc81b2206b981aea23006ca88a819e772872931d95d9dda1da9ed9da5c9d9ec1aa0066c01aac5782418eb066e41a2376b181a7011ec5bee1ee9968127f00ea653048856b8aa8182946077d001ab706bdc89c1aff06bf9d8018667697b013b6e982417aa77676a0a277877762862a001ab506cb81b2606acc1af506bb41b3006bf41b257241c18e6066d019fe723760762763765722676069ec19ab73e061903767768edba65905a89dd01a6f001b3806cb01aeb06cb81af306c901ab106b8c19e006c8dc85c88573e760761720674069e419a95aa06091d8debc1aa55710dc872805ddfa9bf0ec1439fc3210904a8c006b9c1aef241b2006cd01ae51fd066f01af722506aa41abf06a8418e0068881a20067b5e8c361c860187dba4a0419ac11f89f80a8d0c5e983b2a62017a300feca505df81820001abe06cbc1ae21fa06bc81af17ae7397ac7b75fc00306be94ac0081b2336a001aa506bdddb47f41ab306c881b2c06af41abf06bbc1aee06be04dc1a61585a45a859c94c1a797706ba069e819e977151146112215ee802a1d4c17bb068f5cd49d002e9d1015f700a742305ec419f5001af3769069f41aaf1f906a841afe06b8c1abb06bd07c41aeb06bc04cc1a3d4859458ddb1db50350f43f9de1dc4f777062cc599ed1dfd6a5ccd6adcc5cc046f172e067d81a2c068a939019a2edba439049e25e90ca81001af006b881af106ab07d81ab806c941b2606ba07b81ae0069f8a3c58c1a72130068e8588c0678819b7774ec6fe3b05acb65f8cac100a42140419ba4700b9741806eb65d2810db85080505d8c2814e985a410a04006b9dcf41a7506bf01abf06a8c7b41a7306bf41ae806adc1aaf06bc849c1a31184e48618c281139069a085d8c281066dc19ac066bc4d5cf9cfffb194e410699dda01a3222a704c92e419e7173068e08a1c901a3a7702b17a56e1762b8c652a04006b881a7806ac81abd06b9c1aac06b8c197f06bb41aa606bdc1aaa1e206ac01aba122068b018b60608418620e9138061069911252dd0b08a1a067f45c41a3600da84405c84b632a04fadaf6e318ca81081860062c5ecc19b1063f01a257236dcc51f59d97d4006af81a7406ab81ab906ab01af4069901ab606a807901a7a06bac18b27fd060f819a546c066a11b4861cc2816c025cc0c11ab0f4edc930904bec1980069c01a3e06afc1a6806a881a641ba069881aba06ae41aaa069f81aef06a801abb06ac81ab1641a3c061ec29d8ca012d4e0c12f0f90688c18ad0bf34eccf47b63e065a13a9b9002e9d181fe6420904e0e774b632a0401d08081678066dc2e5c82010b8720805d9dcf08e5dd9dd5de1ddc8c5dc16d40068f01aa0069a01a3606adc1abd069e81a761b2068e81aa206ac81ae7069e01ab306aa81aa91284402d8c8810dcb32804187100ba646054b803298cc10ee067e018a27ed065d82d00299084106900cb9310456a96ab6af0688043f6bac632a0419e846d066b8193a4bc066b0197973fe64fe3b05cb99b5ccc8c1db5db1dbddb88a1d9d6b0006af81a79069c41a2b1ef3f6066b0006a8c1aa906aa01a3e1a606acc1a78069b01abd069c01a761a806a803a019f2061f1f9c1907068a81828065d42e5d0a010618019e447c3f11366e700875400518c30609c187877a065e018e3067b00194c8c16e94636f75bb63c001a3a069d01a7f06a901a7206ae81a2a069f01a661aa06980196c065c018787e306090196b432)) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x41bab06facbc42801be306acc19e6066fc192a065adfd5fd0398186e85ba64a041aeb0609dfd9fec18267fc3085220ef060e03c25f298e81b7ca63a06d7298e817707f45a60ba6538042fb6faa5e81181b307632a80db532804182776e1a7001e41b7906ecc1be30772e907106ec41bbb06aac19be066dc19227ed4fd00ca933041abb06af07fa5d318ac10698b6fb25e811f900afc1c81b7f06dd41baf07506decb941b81be006a06eb41bea06edc1bec06efc1a7c07307406ea41aa7061881ae07eb7fb7e81f7066cc18fe64186d00b7324076df98ac1b7c652a06df298a81b7c653a04029949410609c1b240b14f17374f375ba63a04193d56306bdc006dac1a7406ec818c1bb806dfdf06e941bb706ebc1b01a01be206e065d45e41aa156d1720629818a7069fdbd81a69541a663f2066c9476b068e07c10064f05ca3210905eac032a4d410b00dca97804f7a47b3001bb306e85f06eac1bb406fa01b79781bbe06f80191a067069c01971175069ec2061e1fc19981876061d16c01871561061bdec546287a54ec4eb001a01941b7206ecde06d981bad06e801ba906ea81b7606f9c1bb206ebc1b7c06ef418c1ba8069bcae019819ef06bf418696b46b656816d0628419701740628903ed069069f0361086012deec1a795e50085423041aef00d8544054e857ae00db87205df81a7a0fed878053947a763b256813e11eb7ed001b6f06f801ba206e8c1bac06ed81bb8701a687c19e806189ab4306ab1d2e8ca817e62d4d1df0eed388186c3bf019a41866061ac186d01b06da01b6c06ef41b7f41406cf01ba306dd8a981a6506ed59741ba006ea01bb306de1706ea54f858c1877065985a8187818f8dcf01a291e106794183f6aa7c1a72ea62109052ec18b24bf06aa1de5ddde9a1ee98e810618c285dec706188eaa5d6992c12c186a061a40401b3806dfc1b7206dec1b6806ee59601a6106df1506ec41ba406e94f06ebc1b7406ce819e106bbc183b6a66a853a13f061cc598187400b873104ef81977063881a6b0b9743805ef01a7b008743105ef52ed7fcffd2e41f1dfddcdda9dd9ef2df28ca817bd1b97b1721a60b05ec6d729ca810ccace88cb0036dd50116201100a975505ef9fb1efc00c1b79062ec0081b7a060d00101b6f06dc1c800101b3327d23500706db41b6e6ef00606bf418a300606dbc196b00606cbc9e43d001c1afa00a6435040181b6a270061b00141b6f065940101b6e067a000c1b6706ca4dd00081b6606cb1dcc006e809a41b3306db01b6306e841b2706be49c41b6b06cec1b78068a0192c2c1a38064903067e9cac18e906b841929067c40210848162e068c4183f068d02b06f07b429898dfb9fccbd818614a2001af906ce41b6406cdc99c1b6007306da81af7068981b7f06cb41b7e06cc49bc1b25072241a367a2062a018e94114930819ee067bde9c1abf3244ee06add3e01aac066981aaf0a60e506ac81ab0001af806ce01b6306dcc1b7806da41b3f07226606df41b3607106df88068d4f41148ca41863764b9dca6a05e8018a60639c60ba0bd3f30a952900b842004869cc28184a632a061ce582c14e84f206ac4006ddc98019ff06bb81b627b806b06ce81b7826806bf81b6306bc01b3206ca8f910c82068bc1ae41b41b207e07d7bb06b941a347bc06ac01a2907f562068b1890ab0281dfdf81e8018237a27ee001b6c06da81b6206bbc19fe06ce01ac1b3126706bf41b2906a73e73f7606b206adc19e706377c77e77f7a17ed60f8c8250c4a2d006aa09bc29d4860100a97260451b1219630a05ef002a48481bac652a053f8006d901b2306bac1b3206506ca41b6606cf01ae906cac191ce5ce9d77677877977b 0x41c65071b01c76070bc3f01c62072841c63070e41c66070cc1c35070dc1c6b141b3206be81a2e06489db4e06bc1ea9eb9ec0187d06bc612e8ca810619c1b62181aaf06e94c069cdf9c1afc7ed7ee7ef76e7e87fd7e906af81ba95f206184036e15014e10db5318055953840070bc1c2b071f01c7b36d070c43e01c68071c81c35071881bfd071841c33070fca06bb1e981af67aa7ac061e419ad06bdc2950420106cfbfb25da4106aa81ba01c1a6e7e206bdc506799eb419e5532760b04fe52f5ffc286152586c1dbe985a040071881c3e071d81c770f236706bf81c39101ae70618df8e61398ec1323066f81b38001afc070dc1c74071d4d941afd06bc81b377e1322003d01c74070d8266706bc41b25068c400f306fc41c38071b01c73071a01c21071c81c23070cc3a41c2b070f41c3c070d03b81afa363070d43c57cc7e0192c0619c1b2506da1f802ea0c6017e00699876ac069941afc15fd0036a1c81060e818ef0098725041a77063f42b86fc192506e949c5cf1cf825b87f140192a06c90182a06c995c89d91bc1b320af061ec9e4006fbc1bfd0e4070e41c2706ffc1c23071a01c6f071b81c3a070841c317bc7bd11fc419ed063f018fe066a5fd01b21061a82ea1ce01069d41ba3068b1ef4186300b854605db419f57f10c1ae6003b01c3606fb03841c6106ff81c2433c070b81c6c068a9eec1861061801afe3c1839060cc9081ae506cb81ae87e627206b905e81b2206bf41b20003ac3801c350708c1c600e306bc81c2d33b06bf41838060c8183f066cc1a30984c62b046064dc9bc03aa4cc17bc26f00ec930044e0032a4c4100eca3404006bb01bfd0e31018fa06be58acc5bd00390cb83841be2070a41c2b0b9070e4cb01c2d06ff01bf2070b81c25070982fc1c2406baccd03881af6060c4182b060c17907a418fd062f018385b15ac08543180450ba98280419aa063dd1a419637bd06dddcb9f8dcc03614ca01063ec1af500db84205fe81af62a156226607f43f269061ac03290bc070a42fc1be506fb4cbc2f41c21060c898418b7060cc1ab806c85ee1e98995ee878df80006fd82f81bf80b406fb01bee32e070a01bf0070a41bbe0b306fc81c330708019fc7ad060cc1967060c81af0067982fc7a81af2072141ab706c8019eb7a587a964a04ba898c1b7206ca1ec41af37a506ae018257a685ba74a042e9d4a01069e418623b3060d81b64060dc7a07a47a800ba06ee01c2406ee81bf406ffc1bf2070bc2d4c881bfa06b84ca81c230b8067e0196306690361cc60106ac56e46f818f2063cc182d06bac306084a81fcc1aef06bd89f94ec8fc1b25d8ec97a054f01b2606bec03210b406f842dc1ba906edc1bf106ff01c2106fe41abe070b82c81c2c0ac06f94c9c2a41bef070d81be70708819f50658019a10e8731804321cca0106ab4182900f6435041e018ac06b99cf547f32c18885367f007f94ca32a041839062e4182975ba32a041afd062c21fb2528100f654507b27d96c187c954a0418b7062e018b9062ec18ba062f418bc001bad06f9c2b41bb32fd06f942941fc1bf706fe02881be1070882ac1abf067c8182022f067ac193653116a7194e8106bbc197b061e19ac1b6106bdc183306089d254ca8106cd0183142a5a0062dd5fddcc006fd01be20a207c06fd41abc067bc3a94c62b051061d41af4001bae06fb42a01aaf06ffcbe01be006fc828c1e81bea06fa41bf307d06f881bfd06ea0372dca017e67fa00a65050419e4064bc19702287fa06ae14a03d5f883d9de5ff835af2295c1a7106cec18a70ca972805e8dbc4182a6f3060b01d0182037c3f306084df41cc31b4001bbc0a106eb81e81bee07f06fbc28c1e41bbe06fe41ba406f9819e2064b41a01ab6281920060f8192106ce418a5063e41967060a41928060ac18317ff37b060b8182037c0608ad728ca811b2dbea75a0400a106e841bbb06f981bb907a06fb01d81bf606aa01bf8) (cond (Nat.blt j 13) 0x10e35b16ac071d55d01ca4339072940074e90b01d250749c1d3b073b01c81cbc074981f41cf622f074f01cf4074841bc6e81c28070a838819eb0658c1bab067a51c01afa726069941c7406a98fb8ac00073cc1d3a07c074ec8b81d2006f1b0073d41d25072ec1d261b91b6074c81c4500a9752041c627b46f56bf06fbd6c0206ea5c06be01bec0698d9b5c881b3606a901c726e66b31e01e2001d2006f073bc1d237375fa54a973a057fc0073f81d3707206d06b073941cfb074841b909c1cbd074881d81ceb073bc1cfc1b50781af22a1ab0770648c1c225d2071bda9802a610015a76a706b914f41ba206fa028c2a56a81a6606e956996b14dc1c3f5ab1ea062ce9d318ac174a531a047adae695318ac11ee8b186c154a210a05d288428152c87dca5a04361d0201001b81ced074b01cbf74dba2a06136e8a810fed74804daf5fb29681d8eca7a0435d4c6013bc070dc0073ac1d25072f87e41cf00671401cc40c1069be1c6582c15b832a871a05a880546801d21072c05f41ce467b3b406ca419e00668c18a3001cea073a01d20073d85e45fc1cec072846841ceb541cb9505d4fc41887d1aa01bea063b41bed063a41a35060a4fa74c63b046d15d8706dbc0215080106af41bb1063cc026149410da732805b9419b22e4ba8c61b0402a084013216a706bdc0073cd6072b81cfa6c1cbc072c81cf9072b0fa81ca0072f87b402e195c100ba653059fc1c21068c818b906ea5b84bf41ab43f8070a03070a4be87fcca9942815a8001cba072b171e907380f981c2932a750a04182b6745a6bac953a04182b0e6001ce84c7072ac1cbd501cbe0729c18f906ef8032e9c4157d56957c74a932a06a36dd28106e88036ea18106cf818b0068a40181cae06fa80307805aeea718ec100a072956940281b715ec00a1bd06f980246f036e90201007106e85e00181cbf0729ae76e9a81004072905d000c1b6952e002072d818a7001cab072fc1cba071b81c66072d41ce0071d01ca23b013b06d9c1b41b2f06bbc1b3006f941b01ab3581a2806da539d325fa080639819ad06dc4406fa41a7ca87c65b076fb2a2811ae2dfc97800071c41cbc072c81ca4071ac1b64135072a01c7f3ad072eceac4e01a81b2d4c1a2507414b8818c18a9066f8193e060f819aa06bb01be219f9418e306906cb01bb2068b1cdc1a3f00ca97304032a5c41060ac0372a581773001c6d072e01b60072901c67070fcea41cae0818a006606ca4f06885380c06ba01bbe065ddd944001ca3071fc4b44dc1c7a07288e06506ca018a406295c8018a6edba61904197a001caf072d81cb0072d41b3d072844b81c76072d04d41c6a3a6134071e087fe06306c94c067bc19f0061dc1ae506eec197406cfc188182306090182506c9819ea5fe0770762f700d87540446d89c18e206ef819a806bccda7fb2a5a415e2dbeca7a040072ac1c79071804b41c73071d01cb2072c44981c66071f44a81c72071b04c01b39072a5f06c8819e60732f3101b212019eb067b018735fa072b85c62b054801ae006ed8196f065c05061f419f9066c8193277d77f75ff9ffdabc3c01e8ae89e818bc4284b0752a61b056c818720618c0070d41c76070f44a81c70071c41c7a0718c1cae071d01c67070ac1c65071a41ca4072bc1c6f12337f071e44b41ca606cd85763065a01969701abe06ed0196d06bfc187b067dc19b0064c1ded2dbfb194a41065ac77e47e576b4bf061d41bc196d73a34bbc032984c10d87538041f9d901d5d8c1b7a76606dbd6b96980126071d81c3f072a81ca4072941c63071bc1c39072801c6d072ac1c27071841c70071d4ded77f87f97fa601aba06ec01a7e06beded002ea59c106c8c1b6c16f7b7068ddfc4b061c4e06ceca0053215054c9d86c17be7bf0053103042e9d4e01751a60b04ca1d46810760db832806e3254e81001c7a072801c7f371 0x4008335ccc0103a1ccc0109e47faea318ac1003082e8394890888a37f0030e46ee00309cec0102d436eb0040e173b005075a41d37070c4014926b005270465071f80181d34081a31007075981baa007075941c350070b200a7402040187a418f600726a0b7264006074a41d74071e80141d2a075cdff40101d2b075c8c9400c1d7100987450401f00a4073d82c01d3a075b91809881d30264074ec2c47b898c1d28070ec8072b86a81be02e30708819630659018e60a03726ef0dca3280488c1ca032becaf63b0579098c1ca3062d840f437406da9dcdbeb63b292813b285dba4a04197351bc41c742232f4224001d250748c1fc7ac1cf1074d41d36074c01ceb43b0ac1e307e1e923e0c1bbb064f8db41bfd06385ba8c9c1ca0072a4af81c3607b1ff071f098018b3061f81b295e106f069d0193f332400325ccc148c9dbbccc08849001d32074c01d671e1066a41cff439073bc1fc1d21075a41d330aa075a07901d2e073a41d2d23c07c1e71bd06fc01c35064d4f0ef00c9871041c36fec8769041aec1fb5bd30f6ecba5c62b047f4a007321504c9d9468162b06c881807f96d4f88185acc1c7c57b0623606e34ec3200a875380419e4061d83a8c9c3694c601063976bb21681985c63b0614b186c10a98528040074ed0b41d2607307e230074f41c06ec1d3c070a43070ac1ae21f15b3))))

theorem ok : empty (outer blk 14 700 15 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_case4Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1.H4]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 14 700 15 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v19 : CC8.value h 19 = h 0 1 3 := CC8.value_turn h 0 1 3
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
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
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v292]
      cases h 1 2 4 <;> decide
    · revert x13
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291, v2475]
      cases h 1 2 3 <;> cases h 9 10 11 <;> decide
    · revert x14
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert x15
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


theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.H3 :=
  OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1.main OMACombCase1.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_case1Proof OMACombCase2.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_case2Proof OMACombCase3.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_case3Proof OMACombCase4.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_case4Proof
