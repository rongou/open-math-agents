import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-! Split the case by a decision list of fixed values: part i assumes that the first i - 1 listed
conditions fail and the i-th holds; the last part assumes that all of them fail. -/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1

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
  ¬ (h 1 2 4 = true) →
  h 4 5 7 = true ∧ h 1 3 4 = true →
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
  ¬ (h 1 2 4 = true) →
  ¬ (h 4 5 7 = true ∧ h 1 3 4 = true) →
  h 4 5 7 = true →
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
  ¬ (h 1 2 4 = true) →
  ¬ (h 4 5 7 = true ∧ h 1 3 4 = true) →
  ¬ (h 4 5 7 = true) →
  h 1 3 4 = true →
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
  ¬ (h 1 2 4 = true) →
  ¬ (h 4 5 7 = true ∧ h 1 3 4 = true) →
  ¬ (h 4 5 7 = true) →
  ¬ (h 1 3 4 = true) →
  cupCap6 h

theorem main :
    H1 → H2 → H3 → H4 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.H4 := by
  intro p1 p2 p3 p4 g
  dsimp only
  intro hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 d8 d9
  by_cases c0 : g 4 5 7 = true ∧ g 1 3 4 = true
  · exact p1 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 d8 d9 c0
  by_cases c1 : g 4 5 7 = true
  · exact p2 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 d8 d9 c0 c1
  by_cases c2 : g 1 3 4 = true
  · exact p3 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 d8 d9 c0 c1 c2
  exact p4 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 d8 d9 c0 c1 c2

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1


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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,false)],[(3038,false)],[(19,false),(18,false)],[(19,false)],[(292,false)],[(1111,true)],[(308,true)]]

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
  (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1edca659040372994194a653a07b7194e41007987907b47a86c82d06e87c85e47cc7a06d83d42f45e85ec5f36e7a9ac11621350aa0a907965a1714803fa99413cc0b84003f99541070741d950a0117dfe5421905edc9e54b041fee1f29ac10fdb828041e7b7298641b8c942a06e32a5281942a61b0401e01b71e41bb1a81e50a71e61ac16c0ae16e12d12e16f12c13716906ab8c954a041c81cc1db6faa6281076078063542a84883ec3f801e11e21b41bd17c1a61a21a916916b12912a12b12c12d16e1340f816516ffe65439042bc4182c45006fc7806d06c86ec6e06d82885e869068069c59c4901e41e01a08245805a05a449c4a04a44a84ac5b04c82ac38c71baa550e410f516216c0ad0e10b85428042b83883f6e1e017b6e3996c10a4006d86bc6b46886e86cc6ac5e46c41f45f85886f03faa62010fe073072062edca86904032a600113800dc96507b7190e41edc9769044f44f83f43f83f049c2802e1c5836a60a010da9848053283b040665c18baa5d0e41b8c974a0401ab1371771b017317416813a0f70b875480402e1d1010a0875963b05d427531a0612594e810eb006945b85a85886a84c44d03c44e6e1f192c16c1cc4af9950c2410e80b95428042dbb6e54e410b700b8724060a54c681217430a042e084201005dc5945906840372a441a97e65b0448c36a5d201b8ca97a06df255281742961b04906d34016c17517216e16117013d17a12117b4803f729011210bd0624935151220e0edb96090418c1ec1802df72b996c10b200a954206df295281b8ca54a042b02dd0c6010fdb848042e10c60175a960a061d258ec1edb8769041982e1d42010ba8748043faa1201a87e65b04016816912913b16416116a13d1302c4b03c03c42b5200ba8620402a1d841edba769042e9d52010ee0ac0ad0ae0af0b020934a0a4da7e65b04a0fda74804487a954a041f41ec1e9d2a58e810000000fc113e13f13313113a0ff1231260e60e70e80a60a70a80a90aa0a30ba8548043f6a6201176a3996c10fda878041e840e50ad3c2f81f09721ea59681072004e04e44b44ac4d03c44803803cc3f43f04bc3e438438838c1f43f6ea20106c00654350438c3901f81fc2802842882a83f72e201642e00399514107500754220421d50a01008542206e1f196c10ba8428042e1d0a01736a550e410095433041b8e0650a96428061ea5928154a963a0612a58e81e642109042ea1ca010fba87804e728431a06ebf716810b7210807b7150e41b7c542a0400f20a70f40e70fb0f60e40e00b80b75428043f72de01b7ca95a042942982a419002ea588100ba95405eedca969042e950a01429631a043f729601a54c63b07b18c4241003cc3d090a95428061e550a81ba9c65b04f0b87218042ea5ca01729531a0400ec0a70ed0740b00a50b1eda976904025950010a96548041e7b6ea5a410874318042ea5d2010ba954805d2594e81009743307b6a54e41da9e65b07994c4241eda9439050a54c6810ba94280400ba0bc0a40bd07d0b10af0b80be0a10640650661051872019c1a106018c92837c1adcedba86904c002f02e82881ec1fc2bc2b42d82ec2c418818c190dedb963907b6e5da410b97548040261d5c1854963b04945cba8c65b042a150a015d0454987e65b057dbae98b0570fdba480400a40a20ab5c2c42c01dc1d0299867b6e586410fdcba8043fb692010feda78043fb6a20100edba504036e908100dba7204036ea081cba8769042a1d52012e61f196c1ba7c65b06eb1952810fdc9880429d50a01e6542190550a586c1dc9e65b06eb255281001bc1b41d8000027c1077681e8189e07000fdcb4043f6e6201edb965904026194c1db9ec6b07b1950e410a86548061e5952810a87428043ea1d201427651a06a3f71a81edc6519040181a4026190c100600000bf0400c841c1005062732e590e4100824010c8401006241d90c601004201d50c6010000003bc100000cf04010c85c100000037c1000002f0401d951810075003261841005500325d84100838032e594100630032e58c100440fcb98769040000008f047000005f07b72e5a410041802e618410000001bc11402e5d841004140261d94100000007c1000000f040261d8c1 0x10e60aad8ec65a041d43fb61e011ebedbfc6b07b7f1968154db63a043b550a0100e84aba16a592810780a100a9c49ea5b70ec1edfcbaa043b6a620100e8402ea1c812a600ba855076bf99681a54b63b0436950a0100288a8bb6bf26c10eda87804037837033f3b037c3b8372654ec3b04a8c7dc7fec31090403fb1941db8ec6b0403b190814990b0c6c148037f3a13753783a33383ac3b13a736f37133327e2a31f10a624a00fedb5046ff727f9ac127d06f18ce07ccbd8cecbe8cf07cae371968132bb8dc95a047e02c437260a01ec954390488803783713a236436e37f36a3663aa26c3a536232c27727c27806a07f00eb652047a403fad94165e964a0403fa59412a80075424049c6e5950e41db8fe6b042e036e1ca012b1879642a04180019084c12790db952804036e5501cb96219041d4842010db5428059328406f965c032ea1015ed5318ec1b54ca3b043fb2de01ec6321904a885879632a042c09e82c42cfb28c4241278952a31b04033437232c336879432a076ebfa6c10dba878072ea50e4126487a942a042bc9d8032c367361324cb8543904ad836e14a0100b96350614a4c6c1cb931090403262b31a92b200cb855044afb2d50e4100ca8d8cce0cb4cccc8c8972e550e4123000987550403b219417c1906a4032a6081c9854390403b2a141ca9543904aa41e2a36e56810761036a58a01221dafec9a047fc03262f800ecb65043f6a7fb1a81ba9ec6b0403ea55010feba58043e950a01cba54390403311f232d2fe2f02f42f73300f571b0e60b70b00a9842804c00985410661950e41cb6543904ae719508641dbfec6a047e036150a0123887db65a04036195010fd87280763fb1a8100bd8bb0bd0c94c8cc90bfcba03a4f0feb988044d8d00ec965061ffb1a81b9fec6a06e5fb1ac10fec978043fb262010fb97480725d086410f8742804aa661f152c1b96ec5b043cc02ba2f827e2bf2ed2e72bb2f21b92f62ec12a0bc00fecb4043fb2d20107c0750bb0fecb2804032e1d411290bacb87619046943b03b6e1f152c122a0bb7401d8c4010f12a026b0feba880403b6e9c15c3bb2e594e410fb0af2241370f90f10f70f31c4843ff6e7f9ac108734e3c3d104801f6ebf9ac1eca6539042e995201006a4aac7f870dba988076ffb2a811f9ca9e54b07b2a58e410da9428047ac02e02b6cba9769072ea58e410a974280439b2e5d0e410dc97280436e5ca01c97e54b076ffb268100ac89c0a90ab8a802dadd314ec1187203a49c74e53b04a2cc34e3d0511553009e4abca84aac9b49f47841c2dd318ec10765308042cc1bc29499436dd0a01dbfec7a076dff9ac10e20a1fe53109071d398ec10dc742806e31d0a8100dc7650771f94ec10db821804036e0901edc650904021c8481317650a0485d94281b2c731a0436c8420100a889a49949dc8e48f41a01943fae120100b874506e1fb1ac10087422048bc1f88c41bc6a43718ca010715cc994c681008849ec9848f48c88f81844b403b19481169087541804598021d50810054211047e036e15201cb8521905d00875260436e10a0100db84404021d08010db4318041c2d3194e8117a1aeb85c63b050a14c681009b08f47c89984b48bc8c904428520fe1f40fa1f73c194edcafe6b041d024c4e87b04e0023b2641f022926922c22d2211f21f51f31b01f61f81a24c7285c990063103045d1a00651070403194d410053101040194c101009887a86ac02e5d101edb9439045f8023f26022023223b2232611e71f82282241e91ec1ed0736c7a87bc5dc69c6a192cc1bb1291b71781741a371d785b0180187b194c241062063064065066067008c08e47f88988f88888848fc7943c43b72e1086411e61e7ecb8769043fb2ea01071cb876390403fb198107906b06c1701e8b8c654a041b0021d09813d0060182e508201086c43fc6b45b85a85e4d008c06f07f08d47f47e478469c6c47961d6586c11e6427510a045008b46e47d87a86f86f05e44ed0a594681fe6310907b1944241c65e31b0403994dc10053103040394c481008a48947a86c47b47887c87b81a9d71edb9e54b042e50c6011b400ec65707b150864116d16ea94c53b06a5318ec1ec5310907f18c424107653180509d8c681fe65309042e5d0a01421530b06a5f152c108721080436a5ca01729631a0400ba1ee0dca988051) (cond (Nat.blt j 3) 0x43fb2e2014c05304f653c52352452a4fc4f44fa4e336f2310054327041d94ca014281ba42f472075452cd25d806b0b746a0f44e70e20e30e446d360748cfb6d90e4116fa9b642a052b852770da9218047a88650c281014a53bd4d53f53f14a93d52f14c108cda06d50a91b41c0c4ae3524c1989dc2c87d10a42a07a09d044e24e1da9ec6b043e803b6a101067013c93e13e53b14c8fd13a86c81d41d81dc1e11f48a9080233a43e064166065066013ad4c53bd49d3c46c4cdd406487dba5a04defb718c2411ffbac642a055258c2815886950281014813fd3a54992c93954ad3c93ed3ad484fe46ad08118c19802a1c8814a300da87504036ea1811a700ba967058cba6439040299088106100ba9750402a5c881cba960904990032ea44100ca967041f503cfd150e582c134c94361c86010e87218061f72568187ec65a07b7250e41bac942a0436e8860100a9212048690c28153fb18c241219630a0404e74b34b94ba4ad4f33b54e34ab0c9542804032595c117151559743c1e93bf0dcba7804f9472f83fcdc631090448e1f7196810ed87280403ae4734ac2271bb6e98e411004aa4714ad00ca6330655298ec187ba95a04ffc36e9ca010dba42805ca90c681ba4c63b0404a847c4b04a04bd4b84a93a44e24b64a246947a4b246c829651a040190c9c146c427829631a04fac9911cc3c44fc01d90881007542604021d48010a985280509bfb6e5a412e900764240401d8c8014344680da872804ec42a1cca0146500ba984061e594e816c0194c8c14202f6a8dcb5a044e84e0a32f22a56d8ec10dcb82804efa0ad4c681954c63b076d798ec1a8dc95a049f43f8008dec04310f31292ef012911850c0cc8fa54c6582c1db9e65b042e54ca01010fd0b12811b51dd1ed1e91a0de802590881cb96509046dd0b6a5b716c11ff1f05436e50a01edc530905eb94c53b060a50c681010c91811ad1e11bd0d50911c90f429d0c6010a86428045c0d94019508c1427fc65439071950c241c65310904f9108ea3fb1a81da8ec6b04bcea36d968113a1c2fc3b69ca01442a44ca9f6552812ef0fed98807657b0ec1010d90f50dd1a91851911bd1c10bcfd8cc518ced836e60a012a10eb009653604ac04a72d50c24107a6c584ce8ce6d530c6c12c3b44a8de4dea0a5506810e92a033aca6543904fd9087ba65a0419868f2ea54e410dcba8805da8b652a04fd42a1c86010a82108072e1d0e412e0010a10a50850d8fa10f01bca903f6d4b0c6c10db5208043a00328c4c13a52710bb32c32bcb9520904025948810ea87db95a0594b0c6c118361d0a0106e1c380259d33e7c02fa3f21730ea17a32e00ffd094fcd0c90b0fecfdcef8fc50dcff8be450be0b306527a18c94c9c2d82dc3cc2fc9a84b0e90b0e20e361a0bc37e3660f60b927b0e00b4081c45c85e403bd4313ee37d4ccec5c85d038ee32a56810e300fb10901fc518700fed084fbd0b90a0fdcfccee8fb50ccfe8fad08c2bc1849d8036e15413203220b10b20ee0ba26512737f182f42f93542dcde4d843c43e02d003b18d413330600612c4a480ec37d07907cfec9639041ba54b0c6c1064d8ec95a0403b43f44233ed32f6dc2fb2fd7403b718c1a8dc65a04662a1ed96c137600ba85306ea150e410700e4120fcb543905b0657003fe3ed3e03e64263fb4213ea3ad3fc2e82f42f60730a50a60db871804ec4c9d35150e50a100dba95076ebb1ac132854ba63a049879631a072e58c241b96ca3b050858c2c10a30b30f6493edbfcab07fb728e41fca96390489403e13fa3f53b22bc3f03ba2e80bab96310907298c4241631a30b04d88032a59412392200b2edca309041f803ec3bb3b63f42b63ae3b83e23ac37b3b407b2e22e40610730a42f6edb543904036dd54100db87004af8b8c2c44b028c290b9c2942f44ccbe803aea10133bcb63109043ae15201 (cond (Nat.blt j 4) 0x59a06d9c4a636832a5ed96c13b51381395f32f21b61b71b81f81bc0fa8728045a1922e074217fbb71952411f91fa5fc1fc987dc6b048887f5032e57d00985430423b43b21f24ec108b089406636255a042a5770ec1654c31b043a8063263162466a63c62d62a66062263f2ea2271610a87208046cd7a825d50a0153647b1e5b97c65b04e00db98404798eb0b95ca50c681535b94c63b07b2e50e41daecb8a047c29f719681a7db95a0403718d411312fe0be729541a06e530c6c1541630b05ca504281013f18898858817d18d58e98b98b17e9784ae87dc02a1c90117c5e952746c17d17e17f4e25a05a44eb47c1af1aa385e07dd2dc4ed2c92cc6cc05ed5f25f65fe62862662d6386376336395ff62c62a5fc5bf5f01a01791a11b50a717b446fc019508410b81f23c032594c100cb65306e71952815e30a51f01b45265e40a40fa8428055ed2f15e939aa372de8122932a1ff9ac157a0bf3e0b7c654a045f9cc6582c13f837e0875328045fdd4e582c100b9822050c07aa0adcc68116ddb7e63b04fec05ef5ed5fe6245ff62962a0aa1b00054213045ad508cf10d96dc55b8017b57856f13a57ed89d7a98a17f57956b98997bd6fd7e57f07881d8be46905a8dd509c95b647d5605b70a843180558aa1f6dac1a87dc6b041d509c3b3b6d94641edb6509076dbb16c146c569066437650a04ff8a1b31a01a2305803ac6f805b95ff5f34e15a65fa5f15f55ed5e26205bd5f400da984046e49f93cc5ed15a817d3e41b117eedc5219045fad9314ec117e06117f1780ea8218046e2a1fb1ac1a8db97a04186e5f14ac1b9c642a04025c84810db92180405ba5a95ae5f45e85b85b75e257b5ef5bc5ac5e65e97c1801d46bc5ec1f89d13a45c418c4dc1904f81941854b5e3623f40bb3b0cb53109072d944241a74b53b04369d0a010ea742805016decb9659055e002a594c13693b31a016d14fc002ea5cc152900ea974045b6a5bb16c12405af5e45be5705a75e84ab0e3a64b53b0436990a0112a00cb97504ca8ca6a5ed4ec1829731a048a8b742a04832d0abfec5329049da6ec5b0488005a657a5b45b25b55675bf57e4a217b13d0621234fc3233e3ecb97690549ce945c84fc3fc032e51410da821806a2d90a810a400cb64106a5f6dac1fec6439047e369fb1ac1015f55b15c56dd6ad5e96b54f96c96955bd5ed6b16d91e5817200cb657072d5086412350ffa87b54b053b5e00ba871044e8021908810da842806a2d9528100da98005489f0f22e33bdecb653907f2d94e41edb65390402d94d417cdc4188036e59411bc3ae3b014bc0bb8bb4365d0a01a97dc6b0765fb1ac11e61371e5015815d15f14f836590a0147a3ad729651a06d970c6c1edc3109047b46fb65bb0ec1131015994e95fd4f968158d5d56855d95ed5915b94e149d0127291d52e01e83a03843a48803f429d90a010e238180b84b801e94b8b882a5cca0107a4b747052e0ba40b8b2e9d0e414b94304f84fc2300fa742804cdcea8036ea0012baa7fdc6a0515260672e04f00cdf8e80e886b0de436d8ca011af015993fcc34e1ae014f55c94d55ad4c55dd4e94bd4ed5953f91b12bc1c42fc2e03807dc3d02e802ea5dc10a70dba748041c82c13b83f6e9e013770b97328072ea596414cad01b41a41c01a93e81b81ac2b87c520f9549642a0552990a814ef4ff4a9009743104029d0cc14aa2210ac0f82ad15b21391284dd0dcb2d94c241fc653090436d952011a103fb194e4100ec65304c2390159d4855894f14ad4d53fd3b8390025508411e643b4f24c7a12f03b695201cb9530904da0da8db1ca94c681175362a5db63a045e005354e84fb5615285211e143647907c612e99687801cbb2ea5a410bd42e151b90d0c1f3b87c95b0402a50901 0x592b64636be4363af203a8eb9ae1adcab0abc3f06fd9a0553266c0ed1e642f4751ac2700af46aedba659042e98ca012796276a4105fc6a45336a65c31b04cc14d0ddcaf06b006f172c5ed6ff6fd6e572672b6ee7206b272a54ac90fdae9990aa042ab0f83ab0e63aa6b46b31bb0ab2776254666a2eda8769045f09b45b01851b8787f2994e411a132d1a32b901bb9b89c9dabdc8dca1badb81bb17a922af0a83a826b67066f6b253852b6b76616641402994d41ea6530904193a98c424152956c52b57452d63701af9b89c91b9dbfdc8dba9ba1799aac99d9b149dab8e2ab6b363d66026527227c26b5336b00a41b463f2a166743f3a4210f41c0552a5284e6953a60b06a71952810b95318054ac9ed2e148c07206e36fb6ff6e66be6ba5e26b86a76f406926106a0a006b43b28a9d0e41b24c6982c126266752297a654a058c0329952016a76ac63663926b27563a26452c6a96641ad63827a6606305256294b84fa5274b44eea95e63b076e798ec1dbea97a05cae4c6814680dcb728043a406be6bf6f267e6b76ec5b90771bd52a0b01be50f5710c8f949da8c9bd5c89c549996a462a537258a52baa5f196c152001abdbd56ddaf5af1b9dae1bd1ba9ad59f120ae5e35280754303750b0374082c50ecc0af2ad6a22ae2f301ac9af1aedb99ab9bd16d9b919edad1ab1ba4dd02bcdcc9c49d0c56e442b578949dd235781d1f42f0b1069093f87d4ab0ab4bc88a9a858801842b93f10e806ab6e96b36e8edca3190403728d4117000c6313045b9ca65a0772bb1ac1edca639059e9a0a74f543301ab1b85baca919528c6c1b97ca6b042b50c006a36e96af6b06bb6be6a95ab6a122c22d1801d484815b60683682653a75bc0c28c9a0da8d9dd2223ad3764f2dca31090406ac6a06e65a86ae6ad66d6e16a66ba5b44f906636622922a22b22c62d4f6672631219cd4a48f0372e1e011fa27e019f9b91aadab1ae5a916999adafc6a86ad6c8190d917d479c7f833a35261f92aa52b27d4f4fea65390406b66aa6a967c6e26a06b86bd6696a25a43621e55b04f5619bc7d54b57cd6c96b41888b96f2a1f196c10c87218053988f588d4e884f023aea65439054e13fe1f29968132a4750feca880539fb2a50e41a9c642a046982ea48601015eda85a819cdae59ddaad981abdab99e4ce46f169d3b0f6661ec5240e35ea4bf64fd18c0025909011f90096320042ea4ca0123363f2360e254626f1ec3ededba6090402a58c414f41e1dbae65b046956ec1c150e982c117d01ab19c5a9da98cb886594281eda6509069950c2412c037299811782b9b94ca3b04056d6736726656ab6a663266966b6ac6a166f6a032b1af1ae5bc4b15794be2cf998dcaa46c49c42e990a01263654ca3b04da002990cc126087dca6a07b7290e412b2421a30b059528c2c1b9ca42a04865502810ae0199d8eda859a59a19bda899d59859f18fd8a0c855d848c4ac1a92d15bd888dd8f0ef27853423c1275ff62e22936d3b3eb9fc6b0441a33791682b6a7b642a057d4369c86010e7019ad8d59959919c98f57f802e9d54136c0ea5428045845897e48952b888d8a0dc142b2e9c8641196a003aa5501338ea9fc6b069fae56810fea7280405fc22f5a847c162a9db65a057a8aa8062862d63a63b66163953566962b5fa66e673674665633))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x10608dff5ebdfadfb018280a853c0aa00b95440425e53a17607a97b60018277f87ea7be06095fedeb5ba1fa5fb4e0691e107d607cd5098c6c142e30032e5cc123f1be00ca977042a5d52010d975480425d4ca0100a97630451bca75c63b06dd718ec16b96b8538078a9b754a0407e97b37fa42d7275fa27524eac07be7f57e87bd7ef7f07b27a16bc7fb7e1390b10880361d8c107953f1b51b694ba63a04ba9c917dccacfd9dd07ad4cc02a1d8c11ffa94b63b054d4476c23f2e30da754805d6a58e8101de9ee90a7b5ff1ac175db63a043b5d520101fa9f85f8dec5f91fbdec81f5ecdfc1f95e9dac41bd0452a5de1ddd20715234e572677e5280da654805c9cc0063105043614cc5657d7b190864143b4f31d3b09ad0dd0a4942b01f85fa9f81ebddc9ab57e48b50cb97639054b8a857acfa1352501eedeadf91fa5eb1eb5ef9dc1ef5eddefde85aad3f5de1c89c801a4a2d28ddc9dc402e61101009842305252d4dc917bc991ddc69402a58cc11ee27d2fc2360fec6480548149ce808d898c9910c108b69bb0ec142301ed5edde9dee5ef9dedee1f88db57c55f92e5db1dac194f90227a6ef2255eb52901ed1e91e95f8df89ef5ef1da5ea5a91e99ec1de9eddf84f8e61d8c2414f57706fa00943200436e4ca0147900db982041806dc290ef036dd52014f81ff2e5da411f7520cb752190445bc6303edcb97539048c02a5d4a017c8c93e007b767a4fb2304f92312323f73683f601ec9eb1edddede95dbdcf93add99bb836e5d2014fc742931b05ba16f5d94f9d6d06f48acc949ac36a552013ea2a172a01e94185ce9dddea1ec886ac3b62c944a1c6516dd01a0268421760b065d084241b9fc64a072e5d82414b401dd9dd5e91dc5e8d7859f059c81682e14f42a016a16b01b77f77177577477b7a37ad7a276d7707347a166f00b984605a976e3992c100db872048c64210904eb001d084c1156ed9d91f59d00319514136d2ba4662796b61646b23640a9431805ab8df43d0d85386ea7192c101dfd27767787687a477977277a73c72b7a566667ddb9e64b05cb1caf2e7992c1cb94219052d59508424123b00954230568dcb92e05b10848d88f08cc8a1299cbd6b4ca403194cc137c47e0a95318045e92e3fb14c2416f2a9b654a076a7b16c14b900477476e3fd00673c006421504011ce8fdc00dce5d8f2d90864101ce5dcd8d5cb5d95d9dbe9cd9cddda0ad87d4bc0fcc3cd2b8afd8b99b42e9d0a0107c2f922206b6fb12d2f26fa3f113f152ae1e99528136f4a86aa22a5a374a653a0569089f2e7952c101db9ca1cc9d8dcd9d91dbcbac19cbb81e0fb8c57427157211e0c8d5cca6530905c0e7018b9bcddb1cc1c99db5d89ca1ca9d84ba4194bb01d8fb0a572a54210905b26e0eb4a67838b94c84241c5321090492eb0e3edca5090772b94ec1321a50b0590e942c1b9ca32a048bc5c007297357636fd73862572b7216fb6ff6ea73d7260e347e582e81b4ba8b81c2e31303e30fe3e22a640f56322a3003299541a64c53b0729508241ca5310907b14c864100ec655076ebb16c1db7ec6b061ee952814a967374ba53a0406f27375fa6fb72d72e6ef2b544ae18b4d8c1bd5891f83d0ae82b40314c8c1067edc32090406fb6ef7307356f873672b72a2b238ad5f2bc2780764208051a002994cc16e266c2fb254d99c02a050adedca53904cfae7295281542a30b0405f16ed6f27237216e973072a72472f6f56b66e7272 0x11355ad513d13d95e16b0ab832b02b1061d16c865752b4061a025eb5274e34e04bd3b70018e4062c818e62ad5a95a8708b8ac509df4ef4eb4ad4bb005e418780638418a9063c418ec0639818b117f062d432ae061b925b15620a507464291f85bc15c13b53c418204f25b04f40695765e95a6005e018b7062c818b0063c018e5063ac5f818b47bd4b8077456c1091495681ffcab7f2e50e415b400b954104c57a4ef4f15735a709a0018e3063a018e2175063b45ec18b1062ec5e018740629c18e138b5794ee4f057220753cb62c31b0617719281060e11f538489d291097fb6e9a410df82a1ed8ac162b4a4015e94c055260018af062d418bd061fc18a7062ec186efedc6390403fb71416f85ba364530412d418324bb4b922147e3ff4e35217ac57752d00cba85054880062c4187a061a818a3cb63209041b93e53e13ed3e80062f018be062cc18a9062a05bc18a5062c418b70628c18e1062d818a1169061a1e8c18af061e5eb92a418626f416112212357b27c474068875962b05683299086415f3061a91a4186c13946752e13707200fcb650403f2994133c5625765742d5b5fb15f14fc9f86060a96d568c4553c948d3857e13e54a58c6814ee0e75fb570da9fc6b05e840062b018721620618d1feb9439054915dc0062a0183f061e018ac5b757b85ba64a041822854dc3b052d03b614a01069060a819436a14a014ad46f47d0018b3061e81877161061ec18a3061d818a8061cc186b6e643b06612d12b522061816c835d50a01655c803661cc13e55ac4c0361c90100ed984043608420143172b10036614415a507257056c5b10614f8444d7eb95a040061cc186f1390618c18a0061adaf84953e818385a55a74f6b94ec3b050ef63ae568106e5680018a3061b0187a062a0187d0e11280e20fd5bc0818372756726fb3ab0ba00186e061a41879062881875060fc18a7061ac186a061f049cd894a4032e55412f20fb0bf0e00085423041ec49c39839d4fc03661c410a42c4955e81826f654219041fc8f72e7996c1cb9f65b052a52cc2d52a83b179dbd43b435d4ca0146819a98ed00361c8813f523bedfcb8a043fb5ca0136123ad7ec65a04ea00060fc1862060f4187b061c01832061ac1822061b5cf4183e0d8754805bb829d4ca017f60b20f90b3529879532a054908d4287718c8241ec6320907f18c8241235574b9ec65a051c95c96bfaff196813e37320e02054a87e8d8eb54a076bb262810d8431804b81da00061bc183f0f77f600fc96505fafb7f262814b34a31d18c8180061a5fcc036a58c133800d9861052c9efd183b63f1ac147f0a85328043b61520185db63a040061801827060b1fb0183a060941865060a4183b5790b3159ac2f8021d09014f4008754405fc888188d0a5489dc94e5f376edc6319040060f01829060a03bc182f060d41861060cc18367f97237e8060855d5a6744bd72f1fa0065420054d45e61f72d6815383fb5950e41987d65b04f7e63f01f84230b44fc3f676b0d954280402a5950120f95fa0f8c031950c1421531438470fec5439052915d0fa76dbb0ec13a81e700ed95505da9ad3553b0ec163d3f40bda8d542a05eac07fc0608818267fb7f47f87f6060d0182a7f27f77ec7bb060a5bd818280b40750764ee872931b05c84fe53c87ba1f6e168166552752b00edb65047a8d90e9c7ac03b7184167b5760a31ec1f30641f51ee1ed6382f442006b47b3661f456b1f65721e83eb4270018217f77f6060b82f5fcc182f7ff060a9fa5ed9fbdfc9bf53bd988290dd9ddde85dd9eec2b57bd8f97ba1ca586c17790637bbfe64219042a07a6a5f192c100b854405ea0e851dd1f558002a5910173c2ee47f7624e73ad6f33e8a8b542a040) (cond (Nat.blt j 8) 0x10dc954804cf94cc6674060fc19a7065dc7d9fcdec418600619cc9cb064f42065c4193a28c014f53e802a10881da8e64b040067f819e10679419a5066f819f20638019f9066d81965062c018ac0e50f0061e568d5955c43d9352f00dba7004197211ce12a95b5cc818bc7ee6af0f2ba8c63b046b036a0c6010019ba067b819b2067d418bc06684cd8187556d061d1ecd5841829066981961065a42ea14a0111bf43b9fa9ec1cb81823060f48060f819340b8532804193085a963a040065f419ba062e019ec3effec953904e0e855149e902ea54a01542a61b06a5718ec1061fdff0187c0019a8066c419f10679419b4067b019a9066d419ad065e019e7062cc19380628d5d8197b53e67d006321505ea4197c17b6b0064ec187900532110559d5a0192ff653109041a15a0193c87b953a069ee55281328647881f41829060c4f9c5f4183000a854406a2e552816ff7bb2dccb63b25281fec61090650b186c1532c61b04032984c1952c61b054ca986c13653294e81dbaec9b04186b06491fadef40066d819a47fd06593b25486410a8c94e63b0437250a011dbe72a3996c1eca61090427f67f5000372a54140372a1e01061dc0061e5bc99a402ea54c187a952a040066a01977064ec19aa061d819af065b1394183d52d4fb7e306191d8dfc829cc00c985104193700ec953041ec1f003aa55c1075ea531090613294e81060e5ee4406282eb72628143b6e307a77fc84e63b040a84c63b04a2efca9e65b040065a4186b065f4196c064c0196100b84220418dcddf981838009543504194198192c06b73906cdbe954a04036e910100fe9550418f36f6061d6a1394ec184a953a0773faa281ea9f65b040065e8192606598193f065fc19670658c193712606399fcc192b064a4192c064b959c19317f4771774001965065e4196c064f8193606598193a065f8196e0658819720649419614e57ad064a0182712536a063ec1b137733018684eb064b4361cc6010d8732804c007310304c9d9468112b871960b0612d94e817ee1c372612010619d7a50ae1c681fe65109050dbe654a05c9dc980064e8192f064d41937065b8192a063e81967064d818e50612818f62c3e864ed14186306b0dcb848040361d10184b953a044840064bc1931064ac1927065a81926064d81963065bc1932063d819330f677994c8241062f3d94c824162d7f6005321505d86146582c1062f40150c801063b54ca586c10639818b0062d12c1de03985a57a197ae704fd0ae14681c97e65b05fdc372d0a0131fd1fe14b9fb03725d201dc9f65b0613254e81b4c953a05bd36fa61281dbe974a0610a586c1e97f65b0437210a01dcfe98a040064bc192206388193126400b754405efedf2152812fb27d96c1dc8e65b04b0dc8728076ffb2281c87e65b040063cc18fa063ec1933063d818ba0649c18f7064b818eb0ba062c11e82d42dd0d82918b8187a7a75f3061f818bd06294fe92ac2d02dd4ca017a74fa06385f91f808060892a15ed6c402e1c88100b985105dcf6df996c1dbec98a048dd2a418b112a0fdb72805ec998b25798ec16fd00192b063f418ef062c818ff0638c18eb064801926061c9ef418b5062e818b7061f5ed11f099c0372e0812ff4d8fdda92921ee55281062b10ad885e9c1f11ad1ec18356fa954e63b048b91f363fa568182b931a040372d5815abfe931090437150a015abc54e93b075fb2d681d8fec5a07fb2e5a410018f3063c018e50629418be1ac0638818e10638018fe063a018f96321730ba0a55be211941865062a85f1afae761d28172c061a04c83c61e50c6815ac062ac3c85db723f9ac16300fd8718051c00372e00100fdb84040063c869418bb062f818af063b018f7062e418ba0740f7177138658ac4e56c41c172b163d2025a72b33fa0018bd063ac18b6062b818b2063d81cc3d8ac18f01f56d8acc2061857b94a818225a16fe5a23f9005f418e7062dc18bd062f018f01a3062e418f5062b418ea2b30650670720f52af63b7e24bd7281751361375af2b007c596d53d92a53e15e96b96b03060902e8fe0361c820146a4a52b73b82b953f2ba2b80018ba0639418ee1a117b062dc18b5062ac18f3063a018b35b3173134 (cond (Nat.blt j 9) 0x49ac1909c8182173d26373e00ec01b2806bac1ae23b306bb01aef06c8c1afd06b801af80648429c36e50201009640205a981e4ab499df981e0495ea41a3c372e584241ecb961907f2e58641b96c31b04018840c100631010418b9006410105e90c718c2812fa0689c1d504201067a9e8ded5bfdb95eddeda1524c6c155fd1bbffb2586416e55bf001afa06bb01abd06ad01ae106ba81ae806bbc1af53a806af81aee06ae818f307906d0f9068c01b1df53992d41c4a85ee86f01a7d063901a7b7a01c1b81bde89706994193a00eb6500418a50699b2e7f9ac100ecb5205ecdef41cd0cc1dc1d58b030e06b273b06673c066f76bf2d681001ae54e0069cd6d97066f0037c06bd01ae606aec1ab706ba41aef3a206ae01ae4063b41cc19c3cc1a77069d69f72568106577677906a1b5062f59cd2b89e88d1eccf6f410b6f5009631705bd5dddeacb241a6709fa9b95b8daf16d8006bb01ae606b8c1ab137d37f06ad41abf06aa52b1ea3b2e58e41854ba3b047f802e990c1642a31b04032e9901cba310904006b941abf06b801abafcb9639048949b1ae9df9af1f84006abc1abe066a81ab84b326f6fd2346ed063c97a4032a54c100ca653047e8006ab01aa506aa41ae5069f49b1e941a30067b9dc5ef419f12236f96fa001ae406ad81aab06a9c1ab406ac81ab806ae81abf069f81aa637206aa01ab9069f01aa4062f418d67675c38c1a6776a06995b1a6062b80372550100dc650048c80372618166147c2687a1556769068b019ea061b437215201068b5df1e98ff116f51fc1e2381a3e00ba8700419b587a432a057f21ee90a811fe9908641697c6ea718ec1fcba969050aa4c68119dcdbc9536e4e81001aac06ac81a3e069df2e7e9ac1edbfa6b07b7f2d6816ec6ed001aa7069cc1f19b9bdea1ee52c16f76fadaecb5a040069b01a6e06a801ab006a881aa506aaccec1a7e069c0cf81a74069a01a6a06a90032e54c173200dcb91042b41a3173473646976e00c96330419f8060e5da4fa419fa7737a500cb6330403190d410db9848045b01839061d037254e0116127c67cd8ed65a041c3b58c4241ecb9609072e7a9ac1ecb621905698487ba64a056e1a801a018746e3065e46ed5918f80069a41a29069f41a62330069941a68068e41a70069dc1a7606a881a66068f88a5d887fd7a419f4067a41a2c062c81a2e6b7067b7a9908641123067f84909d1cb401cc84410074211048a82c048c365d06010d87418040261d1c1068ac192e13e62170029d91012ba98c824100a654504032e984100cba6606e9f29ac13a862f3b2b8ca65a05afae3299281062dc19e2067dc7c83844a4dd257298e8107100be8bf41a29068b81a72069881a6d320068d81934068c81a2a067e418fb0098735060c6582c1067e819ff067f019b76fc1fb4e74dcc019bb5b7061fc6c42804947e418eb3819f2062c0193c066f418b3063a9af1b8818277a5065a578c3fb256015e46e3061e418b36f4061b1687ba94a059f003f6d5010fd54280553724e81ec9310904600dba5507b6ea4e4187ba52a054aa4c6810003f6e901064b4192a17c00bb8bc41a31067fc1a26068a819fa0698c1a270688c19ea067ec1a33068f87b018be066a9bbf298c8241063d018f0129722066b402150981db9ed6b07b58c8241070067ac7a85f819b12322744b6edb621905694186d0639c19ac1300db721804181b067814fd5d94066a9cd418a063006289fb1308182e6af7725b206284192667d175001a3c067cc1a2a063f819e3068c41a37067f01a307776e817b07f20de21ed4ca8187b542a056b9b884d96a763b2d68113713b583064c19f53e8372e9601019f07dafec5a0418fc0019f8067d41a29067e4eb84c63b05af10bdae8036e9581a54d63b061e950a816e3ba8c64b055869ed50a810a7210805086582c1218430a0418657a4001a2b066c819ff0689819e3067adbac1972065d8186e061c1c8c32150a01378064c81921064d41962d8eca5a0558cd94186d5f500cb857072e3996c173cfeca96905ab9fddac1ab01926dbfec5a0715398ec1001a230679819ea067dc19f32b10679c19bb0639419aa062d418b10ea0f55a8060c83ed8 0x106fb01bed070941bfa4b306f941bf906eb01be906ef41c2007c735067f8691e957801bae3ac36606394182206ca8e0754208041a3706ccc18a106ec51f818e30f806088187347c642ca1b0418a6062a08062a402a5940100ca95205cec182000ca6520403f2a541ca9ec6b054e8182706088193a062cc1b27060cc1869063dae5bb0ec1375001bbc06af81bf200a95450418e0942a10b041a24edca10904006fa81bbb06ef01bf806f801baf06fb41bf306ed01b7f067c45ddfd41afd16f061067881bc18ee066060b41ba7064b01b5aff294c824112e5b14ec196ba53a052e12e8006f981bb606fa41bbc06dec1bf406ad81bac06f901bb706ee01bef7f106be58a139ce3c5add181c16bc19a377406df41afd0628050db931804221bd0f7fc064bc2e123a422b0b74c18fc50006fb41bba06ad01bae06fa01be730d6260670665819fc5c19fdb9ca63a04006ecc1bb206f881bb806fac1b7706f941ba806ac81be606eb01bb406f91fb41af56244e328b0655ab167640210c8010db832804197d00db94404197f76d06dd818a7610bc6067dc3f2a6201067df7294424135042ba91a06d3298e812a4001bbd06ec01ba006ee01bab06eb01be3cb96519041d94420106bafb2a59641ca9310904192084ba93a07fb2596413731fa0a6942c51b0418eafec510904006dec1bb3fca910907f2944241632a51b064ca946c187ba63a06e32a4e814f5001bb306dc01bad06df09e82a02d002e58541061c4024c40c10b700b96370646d8c281001b7706ce81bb006ecc18a95ac7b7181b3e879652a041b610d8654807f19486410ed874804d9c006e8c1ba9069c01ba4fca965906e5b296c1066dbfb729641001b7106df01b7a06de01b6206e941b6606ea81b6e06d841b7f06e801a6c06db41b310668c4a5ca848436e60e01330061a55d0288032e55c107906353b0625a1cb95219041d41ab0060cdee419600a3832961b049a0de5f008732604196f381b34068dccb8c8c195cab2d4c82413244b6067201b1ee7fb729a412419ad84db53a055f46e2a36e528111efc1aed0ddf9e94bca9f65b0400698418ba060c41aaf1eb001b6c06c941a6006dc95a81af57e6062e47a9dd41aae739001b7806dbc1b6d06df41b6106dc81b2406d8176fd615a01b2c2fb2fd5380f407923f064b002e55001101af166a2ffedbf65b06a36d5281167575001b7406dac1b3706da41b7906cf41b6e06cf136f9515901b28652ac1afb2f82f7b95c63b043b94cc3bc1d08e8192706c84400ba952041a36774060a425725e7164536001b3906ce87d459cc9c193c388fc6bc6b86c0006da81a3706da41b3806ce5ab4bd0196e00a9856041a395e42c2062bc1aa472f064e9a23d1ad3251ac1ae001afa06cd938473245fae7d96c1086b86e06ac18ae001af806cb41b6506cd52fc6bc19ac87ba53a052b03fae1e01066a479818ab2381a8b8ec94a046a0006bd01b244a12e94e814b8532a60b04006ca01b60068b01b2d06cf83811f763b19281065ccbe819661363d295c903f01a79001b3606ce81b6306da01b2f06cf81b2406ce01b2c06cf41b2006cac1aef068a81b3c0658439cb94da1488ecdba01a710648419019ee0bf22a77a5232ef060a13ec18f40db9548040255088106b8c1a723250659718c84241061919acbc83b195201b8ec65a04bd83a1d0a01a654219043ae10a0113347200a742405da0a8e9f6e528114bcb63ae528106ac8bb8bb612e98e815ac73a068d2a12d8ec1061d98a1bd8ea01a6b001b2106ca81b2806b841afd3e63e2067f09f4bb5494b843b610a0176e73d76f061d2136d8e81533a8db64a05df430699ea77196817747750019f43a277dfeda96904006cb81b2806bac1b3306bdf2e58c6417ea32e7ec06b8610a4c6c1063ec03b806c881af306cc01af706cac1b2606c941ae8067c81b2006bc0ef81af424adc1aad4fb064a42bdac13ac9c5fc1fbf255086416a200c954507f2550e417a3954ca3b05ebc19f906ab5ec81a325084241942c31b0403f2e541060b5bc53a9f85eb96a1dd1f8d0e5be5f8819337e062a7ee)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x4197906ea486c5d0187d00d952304193b00dc95604193d3b5102063ac19af0708879c0072d81cb1072ac1ca63b8171601976088a879818a6066b818a3001c79071b41c75070801bbe066b41be127d064f40071e01ca9072bc1c74071b1de0794197106ffc1bbd066b363f2d6813b41bc2b006a900072c81ca4071d41cad071e41ca7071d81aab23166d60193143906e88efc898742190401d080814202231f037b4327e4060c0f410b81c320d74318046ac035d5101070c45a21f25528142d42c430771431376432d7ec94a04b94b980071f41c6e071c88883d01be4061cccec1b780ca001c71071f01c64072a81c6d071881c7f071b81aa32292210f3060a909d2a81be0070e4590187233a43b0d84208041aff301beb069f818331998c74f4001c7a071bd4c01c6b071881ca8071801c7d071b10bcfa4e3b5007520205eec1aa02261fe0f00609d09129ddd4036a1cc112677d6a10a8420804183306bec5a0182a18406eec1c34204fc186d06f9c1a7a060bf2e54424163e742951b053b80071a41c77071f41c3a072881c663ff4a2065e1509842c147d63b17d062a53b01b3306c9c1869001c67071d41c210095420059801863001c65070e01c7e070d81c7307188fed1f81bb4070b44e0186600b953505ce909d4c281064d938d3a139c0070f81c6d071a41b3d071881c7b529070fc1c6b071c548c1c3b071d81c70070cc1a741fa1f20e40697fb4223bc064ec3c9b981a65077066d92062e86070a819714f50608c1bfc06ea818ea4f342e064e81a9be8192063c06fc0306384196106fa0193e85db94a041be542e3e6064c81933064d00070801c3d0719c1c31070e418af42f062dbb67f1ac106e8403b65501062a418b0062bc0071a01c71070f81c6b070b81c76070e41c30522071a98c47b42fc1a257f6066a802e595410678c1a757326a3874953b05fe44dc1be90d9bc3d018bc06daaa1ed92c1722060b80070e81bf90719c1c6d070d81c60070a8afedb6590419a5069c5c13f14c424107bb84c53b041b783f2062844dc4e00071a41bf507182e5bf16c1edbfc5b07b7ee62810ea133001c3a070e01b2c071a81c32070881c2e070fc1c26070853c81c65070f13d81c2d066066941a631e91e10b3068d0385ad5de9fa97125065801bf9065f802e594c1069a5cc19dc906dc81d2a5ad4ec152bfc5320904192e2003b25541065bc03f25541063dcc0658c18ac6b5eb6fc5b041879a84b53b0763ad92813f3001b23070cc1c61070f01c36070bd3a41c31070941bf9070901a3a1e01b80aa068ac2e1f84e0fc064dc1bf067474197c5fc067c018732c192887a962a0418f20c1fc193fec9421905c8c1a2506dac322c63a001c21070c01c39070cc1c22241a371bd1b50a77be15ab84061cc187c06296ea3252c1fc9421904006ff81bff6ab1213ec109cc1ec0070b01c35070e81bfedaeb98a04fa41962065841a34001c2d070801bfb070cc1c81cdaa01afe0fe06480fa41e43f01961001c29070b01bff070ac1af90709c1bfa070c81bfb071072fcb9659059a41a2f1b51ad07f7b66e5eda965905fc019fb061cd8e01d0186a6a50fb3e60f926d064f81d41d8006fed2f01c34070901bf7070981af6070a41bee06fe01c2206fb01bbb06fd10065bc1a2d1b31ab07d067f82add90036e50817b33ba374063cc18f206da4d12500d95450449449818a8062d41bbf7ba128129062e018b7281b7d06cec1b7f064a81864063e066ff063faea7f1ac100da956041875061d363ae9681061901865edfba5a0418660619c04b506f941c2806fb418f406bd01b2406bcc1872063d76bae5681061dd6b6d53b0ec1dafeb5a04006fc01c2906fa41be306ff92c41be10709003b2e54112000965470418e63ae0639c18bf0638418e013706dd018ff063b42063b81aee061b41aed060f018ef37f061c8b001bfc06ef81c216a5061881968060ec19ec37e061c4a012b41bf706fa01bf5 0x15b3001e75060f80079d01be3001e3c3f4001e3d00c5435040078ec1b6b001e3a00a5435040078e01aee001e37079b01b36001e36ba95439040078d13b80078cc1d67001e32072c80078c41dfe001e30078f81b65001e2f7b1001e2e068980078b6e9950e41001e2b079981ae8001e2a0799c1b3e001e29074cc0078f019b9001e39067e80078e0183b001e3976e01bb01b2b01bac2ea58a01001e350dcb528040078cd3e80078956b40078901d3f001e23076f40078881d29001e21065f80078801d26001e20071ac06bf7a1001e2bcb95329040077f018fb001df50d94328040077cc2a50ca01001df1670001df00a84328040077b88f80077b429d0ca01001deb0874328040077a401d0c801001de5063ac0077992ec0077e41c3b001df8076d80077bfb2d94641001dfa077d08e406a7077d3b7190641001de30975418040077881d950601001de006fe00076e81ba9001db90da4318040076dc2e90c601001db50d94318040076cc1be9001db266a001db10094314040076bd5f40076b81c7b001dad7e5001dac13b001dab071d80076a8196c001da909743180400769c1cfd001db823d001da61a4001da5076d99840076932a508641001da2cb74219040076819a96c00075fd9a57c00075f99a0ce80075f599d3ec0075f01824001d7b535001d7a074e00075e41aab001d78274001d777ac001d7606cf40075b7298c8641001d6b3e0001d6afc53219040075a19bc00759f2d4c8641001d65c6532190400758d0f00075f3b7298241001d2b6f0001d73fec9609040075c41d77edc9609040075e81d26070a00075e41d732f9001d7c075c97bc0075ef2a5d8241001d790097603040075b98c40075b41af1001d71075ac18f4001d6b066840075a81866001d6e075a01974001d68063cc007598182e001d3e060900074dc1abd001d3516b001d2400a32050400748bf98c8241001d20123001cffec53209040073f478c0073f05bc0073ef254c8241001cf9c653209040073de994c8241001cf50053205040074cbb7184241001ce1edb61090400749bb2d84241001d31074ac8c80074a82c8007489d8c0073ac197e001cea074a1ec40073a7f28c4241001ce700a3105040073941d220679c0073901afd001ce306ca80073881c36001ce1060ec0073801cf6064e80072fd88c0072f8192f001cbd07480192d001cbc06af40072ec2d00072e81b20001cb972f001cb85e2001cb7c953109040072d65d4c4241001cb332e001cb2070e80072c418a3001cb0a653109040072b8014c4141001cac06ba40072ac1aaf001cb6562001cb557f06fa80072d15f95a00072cd5f699084241001cb1e542109040072bd5b00072b41cbc072f81cbf073941ca4072e81ae3269071cda941c72070065a4d6fd0e40c4a725b996c17ad066e80072815d81cba072b01cb00738c1cbd072ac1ca206b8499cb244881c7a062c018686a306e0659c48c84a913dca54219056b82072067ec1ae76f5182b8280183106ef4006ea01caa0cba988049e32e944241942a51b040570072f41cb7072a81ca6072941c7a072c01abb261061881beb063d050fc071d018aa061801a3e366cb965290528ae5b2d6c106606b0a70aa060aa1ea58e81001ca1072c01ca556656c072f81ca2072b81cb3071f81cb94653ff0643eb61f857dc1ab723d679064f5fc8183e065f9754019509c14cd384066cc1865071a818a4652ca1b05e17746f066ec38418a07f6064fc2d019620709c1c29066d019a2434060982c18f6a1ee56c10669c19ed001cac072855881cba071f41caf071e81ab32394504d184fec180f9d47bd5f343c00d7520059d01938066d1fb5ff8183922c) (cond (Nat.blt j 13) 0x52d000a2936fb29e810028a20688800a3b81ae90028fa87dba6a0400a3c828ecb9ca96a0400a1f36fb196810028e7062d400a39c1a24002878dbea74a0400a1d9ec00065eb67ad92810019784ab001977d7eb64a0400a1c1dd800a2f2a372d2810028ba87dcb4a040065c2a76d928100196e5ac00196da7db64a040065ae1f6d92810028b2b9ca74a0400a2c2e725d2810028aeb9ca64a0400a2b019a70028abb9c954a0400a1eeeb1d52810028790a29ee71d5281002877b8c754a0400a28c1a7b002874062c800a1cea2dd528100286407e8000a2a4283800287db9c653a0400a2852c800a1941f7c0028a406fc400a1e01a21002877064fc00a2853c000a2801d2c0028610a1fc1d2f002873b9ca31a0400a1810ae5468100283e42b751a0400a0f10ae8c68100283972b431a0400a0e10aa5868100283642a851a0400a0d10a9d468100283242a631a0400a0c10a94c68100282e429751a0400a0b01e3800282b07dc000a0a81fa80028280a195da800a09c1be7002826067fc00a0990a1d4681002824428731a0400a088282607fc000a0841e3e00282007ac4007ffc18e9426531a04007fc4c6a5828100282d77300282c00fedc10400a0a01fbc00282900edca70400a09c03b7294100282500edca304007ed01fa400282000dcba604007ff80372e881001faf00edb9504007fecffc007fe40372e581001ff8576001ff706c88007fdc03b72141001fa600edb8704007e9003b6e141001fef07b98007fb81bb5001feb073dc007fa81fa1001fe9066c8007fa01839001fe700db98004007fa0032e61c1001eb3078e0007ac81c2f001eb106984007ac108c007abc1df7001eae072b8007ab43aea6201001eab07490007aa8c90007aa41b33001fba00dcb7604007ee01af5001fb800cb97704007ed9ef8007ed018fc001fbf73c001fb406ecc007ec40372d981001fb1439001fa8563001fa9072e0007eb81fa8fedc96904007ec41f3d06bf4007ec01a2c001faf07ea5ad8007ea41eba001fa206acc007ce01ee9001fab06aa8007ea81eb4001fa60799c0079bc02a61981001fa507ccbfb6dda41001f7fedca76904007cb81e62001fa5fec976904007e8c1f2b07bb0007e881f787e8001fa107ddc19e4001fa007ad8007dfff2a5da41001f7deca976904007dec1cbd001f7a00a976504007de002a5d841001f78fed876904007dd9df4007dd41efb0789c007dd01d38001f73061a4007dcbb2a1da41001f7007ba8007dbdde0007db81e27001f6d07db3fa61da41001f6b07dabb261da41001eef00edb5304007ce94bc007ce8ef8007ce5afc007ce12d400789032a61601001f6007aa8007cfc0261d4c1001ee42ed001f2a064a0007cc41d66001ee1060b4007ca4de0007ca01923001f3207af81ee1001f3107cacc84007cc01f2a065a0007cbcbb0007bec029d9501001f250dcba4804007c90032e50c1001f23edca94904007acbb6ea5241001efd5b8001efa47f001ef977c001ef873f001de70ca9848040077942ea61201001ef50dcb74804007bfd290007bf80261d0c1001eb66f3001eb00da864804007bb4372d5201001db90a9854804007af09a0007aec371d5201001eb9736001eb85b8001eb76fc001eb6076ac007ad4029d5101001eb36ec001eb20c9754804007ac01e32001eaf6e7001eae009754404007ab0025d5001001eaa66a001ea9074d0007aa01e3d001ea767e01dac02d95001001e77077cc0079c402195001001ea20a7654804007ab81abd001ead5f2001eac7ea001e3c067ac007a901eaaedc963904007ab41e39077e4007ab01ea63e9001eab07a94f84007aa81b67001ead07a8db94007ab0025d8cc1001ea177a001e31074940079f9bc00079f81cb6001e2e063f0007a841e7b06ee80079b401d94d01001e79066a80078a41c62001e76 (cond (Nat.blt j 14) 0x56e092234204e1074f01f2333e3733ff0dc952804488dedba4fecdb42d92a56815fd5f968429d8f030a22b8101fbf07cd0207ad58cd2dc6fc1ee707ba005b61c884484fe92a15f82d568252e94e810a04be3fd074e41f2033b57e2b6a94b53b041f3107cbd5ecda8294a958e8290de1b98021d084100b9435055bc4f94985e0186e73d1bb07a08b8c286517e1b00a7c12c19898e41ceb016c421fc0fc0f53756e30a1915c45847b47c81b3e3f5579260016c12e4edc1d7c44a88a8d626607be0d0d3941afb20df07c423f4114ac1b3d541afe00ff03e82f88d81fbe00b3d0c56b91cd1811910b95fc19e500a38a801ef527f2635ad075e53067e01daa4b64e2074c41af807be051ee3f147f095d08075067e85e4000fec64041d380fe6548041f640063b05a94b2464281ab456613327c07bc41d7536d6bb078e819222350097421052997a51cc1fb70a39c283f06d06a8f299442410079e1ed952813e95204774fe06bcd5b03d41d92989d86918ac0149dc1eec065e81d70067bc1da15a44ad2af3a23ab1e00a40a4f41fb322b729420a0439cfb019ef067c025eb1334a4563378067c40067b4327507ba8ea4293b075fd6881d6e2ad3a00a207ec48a4fac19ee067bc38840a307dbccd10b81976067c12cc4a3b3f29a8153a0018eb063b002b0075ad5fcce8e989c49989c88d41ee7142074b04074a8fc40fec943904b848901fab003074a402e33e507ea888800a4cc1f34073f000a7a41e660029e80628400a79c29af0029e6edbfe6b0400a8b7b27f9ac1002a2b07ab400a8d41f6f002a340a8b9d8800a89371ff9ac1002a3007e9c00a8d81c250029bb079a800a8a41b660029b9078c000a8b029b80a6f400a8ac2a25cb9ec6b0400a8a029b506bd000a8b01ca7002a2b07cb800a8b361fb1ac1002a240a6c02839002a270728400a8a01c24002a270a8981bb8002a240a7e81b3c002a250a0e800a6a96e000a7f56d800a6a1a9c00a7d419a00029a606b9000a6976e7b16c10029a3db8ec5b0400a6841bfa0029f407c8800a7b828a200297e06d9400a7b0297a00297c075bc00a7a419730029e9dc7e65b0400a5e018e30029f00a4f800a79771b996c10029e2b97ca5b0400a79829e06600029bf06e9000a7a429660029bedcae64b0400a5b76eb992c10029badc9e64b0400a5a41a600029b60698000a59f6df992c100296507ed800a6cae5f192c10029b0b97c54b0400699559c00a6bb72b98ec100293ddbae63b0400a6ab72798ec100293906ae000a4e01ba80029a6dc6e63b0400a4d41d220029a30699c00a686e5728ec100297f06bfc00a5f98c800a5dad9718ec100297b06d8c00a5941e2d0029640a2bc00a58c1cf6002962654c63b0400a5ec29755ab0029740748400a4f81cb700297d07fc400a5f0282e00293b0a39800a5e949c00a5e82979876943b0400a4edd0b186c1002931532c51b0400a5a2e570c6c100293f06fbc00a4d019fe076fc00a4ad4cb0c6c1002931a42b61b0400a4bdd0ad86c100292d842a61b0400a4add0a986c1002929773002928067c99e000a49c1fe90029260a39400a3f5fe400a5821d64c6c100293e064b000a48419a9002920542931b0400a3f819360028f906aa000a3bd7b800a3bc1a390028ee531a60b0400a3e1086982c10028ea631a50b040066f990a8c2c10028ee070c000a395af800a3901afe0028e30729000a3b9bf800a394c86582c10028bf531760b0400a3a419740028e8066c9085942c10028e6066c01d250028b8532610b0400a38c1f230028f0 0x14b71b357862500653110652d94e8162c5ae06d945b43b5d0a010a1ec3940078841d7d07594bdc3914d8287a0a9ac5ad68000a64f33f026100b9522053e01ded0029054b207f9028f73ec06cf18a82d4e892c0ce8bf82dd8952c46b01b4cd41ba833d42c77a5a76314fe3d2b01a347304e5ba6530904186b00ba651052e93e0a9c365952014a823056b0a3e09ac293406d90cfc287406de01f6c076ac1ebe1be076b97f0006933133953f4bb06611e57216c33608be8c001fccc0ce01a1d57116b33553e0604ba0650cab81ba35743643660a1a02a26082a69569062a8fcc3ed6a41bbc287d52ed2cc4d81bf30019d4f4cbccddc5707c5a8cd028674303b33a556b4fd06db52e4190032a55c1539565270401841b283ab0e907ae83f8808017fb194641ec6fc5b04ba96fc1bb6a74c53b04052227427827e1ec56f2255fc30193ea74c63b04d06ecc6b804f0068981dbb060f800755671614bc2bf5624f406d90588a912c14c54d01b7932e37344ca428e8414f49a01b6d3603a05a634292807b807101d600a1b0306ce16d16c41ba700dc655041be506da805f52801a75314e72e22e356b5f806e9402d94dc15eb65b531a058a8006f56113b06d9cde8988ce80365d10113b0a384c889bcdb10809a89b81ae84aa1e256512b5f85f0ec7f65b04453da9db74a04ca81f3707aa43b767b1d281064c46880532074d428645ee16806d8000691f31f2089bc183106d90057ffec6509041b3d012b4ac09d42a3053013b072ec1eb007ac4ac58902839137012b0abd49128002a551013f627306db41da00a884dd93d14dd88880a3dc1eaf0a8b8abc1cb952e0a0dc3ac9a43981d7c53d071d400635223f50b8ca9fe6b042079fc2b82c4c9c8c48b14b0c802a2c07cb46374013f54808841f672f6117f97fc4b84b72a7992c1d9ec64a04bd41f380a2c8282806da0c90026d4fd0a3c4aa432f40a80a0c43814c41f3712f0a2c402a5d10106d98db4c882826009ac28ef4774fba9c954a04e901ae23b20a2983d01aba52553326000cc049028f652c0ad00192e3ba4644b60182e906cf14952dcbe47bccacead0c02cc28f14e356036d0a3d03fb60a010fed808054a4cec287a00db82204036e008122552617b1211200fa4a806c8ca138263140298c0010828e61bd1ad56a348f88e41da4073b01b2e448a86a00494903f89f41b320a0945ec48c8a53e83a10d41b700a3840294c081004d08fd3c0ac94883e13a83f03f548d6bd5c6e328c2811c8fc8ec1da00db9108041ce7009410204b0a3809e028200fe4f506dac1d7222d0f14694bf0e3541a30b0488c02cbb0ab53f43cd3943c4ea83d43dc3e13e12a832a4ca010709078448158c4ad6b15b40290c0c10ba6318049a08dae3290a81232075e01ce092a631a04032a48810c1f370a2e019f706c07cd14fb24a8143b47e075a08901a7e178006bc1d7b076f04ac008cec05e5588c04950b444aa47747b091843066e01ee32e23f70035605e4548bc490bf07d4b845f94e40091d51892a11e578d422e42b4f4067b019b701789322d455fd0a8498e99bd1281c9c28754eb3e9075981b2d07cb4da13d122f32ee2c88c8a1de53dc5c93e08b00258c58112f0e21b6068dd68d6806e41a234fa4e4a7db54a04ac41a37b9fc65a0419ec16856306ac7aebf1ac194eb53a05db4af03fa50a011a8068d09e9fc65a0429f94b90ea94280403aa54c1068c81921073c80))) (cond (Nat.blt j 18) (cond (Nat.blt j 16) 0x12a82fe01ba9ae0bdd1d5084f8919c32a5d2012f22aa069b41c7b0a58373fa9e811b4a74e63b05afc05281e63ef1e5521182e54c20175ca63a065d698ec14f32ec1af073adaec015499889384182e4a44028029736331e14fd3f9632529114d06f4c073801d23072fcb9c21d4c2013f46be0a7abaa5d4e410a7ac90105ff07d881c2d061f0dec2afe6206a36eb0cdf41c242376b6073c99b8a99ac44149c0600f1344a0318bc6f50a0fd4a3390a3e97f8607d841c2c07e9cde82afd5ff6a26ea009532004dec1c222356b4073c19b0a91abd9468c2c10874208049b10a544281012e0182547b1c53340a6997e508c28f51b852b1b42600c1cb66e5072dc1cfa6b63a12be3ec0a6fc29e20a8ac29e40ca972804066c0abd9ba029bdea6510904df0012b625623073ec900dc87204edc03fd57f57c094946b88f15a029f9065881f6f3f700312857b07cd41f7b061c14fc0097940090886bcbecf997e89c1b946ada8c28f922a3353710a6e401254a40ec18032995c12fb3240cf94f983b56bc2b3126d0a5a15dd58361f996c1004897bd2843a829a1f7296812f9574070c001205ed4a7490dc68c29bc5f3115e94a033e1601ab05fb560063a01c2f0718563255262af32d0a882e77192810a6c81e63169003f82578410d429ba0a6dc6d0296252453a2fe003f4f4340a6e468169d89045bc4af4320cef91c372bd96c1421076f57cdabcbb4c841c3a5a1003ecd17e0969450cf80062122222967e06a5fc06b06c0a68400f92d0c029b508ec4ec02dc29401e80bd6b900207e851e948d5d000f63771795e35753bd3f5290acff4463c2255b233f0ba8718050c4ed01af40b35e71e1d87e64b042d4ea81be35be0a2f45079003cd7815f41c2206de91e91edfa41afc06dd98f05d95c869468f61fb16c100eca5504680ea8e9c1be04bf0a2eb63b29e8112006bbd6e81d55ac00b80701fe1c83b4098e17c43fc5f800ee37f3a70b71873b306f00ba94207f2a50e4113807ca53e0e881cbe0a2d579c1bf05e15660774f4069f05a05b41c73070b729948641063d99cc9e8be16d4297e0828be4eb4fa33c077c0052a06a077d0297f071b01df7665015c94fd58d4a41a79003a16d418c19428b40694f41f71f00b14670af078c01bf70f6310dc800eda85051e8036a1c81427098c17a08941bfa6620a8c81d355b007a995070dc180053f4ed069d402a59481eda653904036a59410038455ae06fc1c781893b41f6b3bf37733b37206f94de82a96d86114ed3a41a71522a65b63b05e062a196a50a8120b919949b8bb18ed6a429721fd06e881ba4002f90b5f1ed1e65ab657958997816f87f47dd9e18e81d2d079f98a961726382ad32e5a80abec90ab8511691005aa61a0a2a5e4e907d9ceec7b07956c92a92ad69c81c2ae00eda648052cc58928836245bc1f53c59dd36d4e8101189ec0021508410a3d1a4e50a2533074e53841a694be5e99770ec10a2ac99d8d0296b070e81de20184e35a4077fc1fe61e61bf0a00d4bc2aa25314bf0699dd8c05c7946f93901fc2abd13d3f53a60749429290616321f50128d5fd288fd4f891ec025d4cc1074d021d4c6015b506f9dd2a54e81318d803b18cc10a4e00194c4c100e65340400ad1bd5ae10bf8031944811803f1954106da000aa5b2665 (cond (Nat.blt j 17) 0x400e91ee1ed5bd5a35e26ed6656a46685f777b0095323050f865675645632b000e96530403ad94410a007cc4aa803b194417780e96318054bdacc2c262703f12f712f2786e91624ae13e07294182f0afb18cc1ebf0aed41ea713800fb42bb166d014596b99edb8c029950015b763c6e55ee07f844dcfac2baa0794e10dca5480453717a1374ca5210905bfc2c21ca9530905c85c8002a549814290aea81929312fdbc48fc1fab0798c1f280afb84c11d828660100bc1e1570062dcf982a380ae94585d3a600db940056c42a73156fd6f96f56f01ca80a1cdd851d91dc1fed0a6cccc50e81ce44260aff41e7507af4407c987e424a50a6bd1d01ebe2fd73c73b0a2a41eed0c0356e08ac29a50fed948043d402c1ca552f066941ebb0a68d1c56d829ac4a2002dd5ac18b23e10a8cc2a6f0ae8185a36bb423759631a05d258ca810a9bc1fe70ace402a5c9010ade002e5c8812354f200a9420052d18801efd0a7cc1fa0078d42a2d0af8c29b35fd46b27482b751a06a2e50a810a080009aa40092bc00ad0ac1b247336942f4e70665255aa141c7a21ac4fe508cf801fbf0a8a864bc0ae802a6c5770a9881801fad1232e20c286f089ac1941b370aae41899f0d841c02a650a50a99c00ab0ac3684e64720655a9107422071e4fe01fbe4bb0a98549050a9adac0efd2902a6d0a7d57b42a6062707584d802902a640a99800aa0ab3674e54710645a80c6421071e0fdc1fbd4ba0a98148c40a9a9abcef928c2a6c0a7d1a889f99d81b828c2a650a98c25ec0a8fd898cfc00aa3664e44700635a700a76330443ff071d8fd41fbb4b80a8f92842a6a0a7c9a809f19d01b0d8432a50a0126aa9e654a057f4c80046c7d1f82a670a7bcd898d8b6b35a34e042d4b256a2456203fb2f62f206d0d2d55c01ce5d6986c13fc76432206b8c98099c2ab93be4675f93d984dbcd9da841a800a446a742a620cfe58d4d818d095fe2f51c891cb5ac52f90ad2c15a01fb67c18f026d2ae3ed3f1751a60b05d8800a214407ed1d00974220402e5d14100ced195862f1024770a98029e87264f767627266a4b94264ab073801ce23c9857d4bc1d23a6ac57c4ae23d0a8d0188cdc1d36074c4bf1cdd1065001f868d19174760a8fc29e733a4f6079919e10bc286008a66d5716019ae3a807d956fc1b2823c001f54f918d64750a8f829e67242780a8ed1cdcb1bd9bd0ce58b402a584c16a95f63f12ec2e42ed52e00db744059b75ca3b06dd7186c16353f07382f606ade546982c1233b4ca53a057ac02e508813ad3bf23423c071cc017a075523061c0283743b3fc391b42a360a6f9bf09ca1d2e8ec10a7c11847d1bf5a855c53b0cc12b9280fd90941cb50690a5d4297a072dc02e5d00174ba93a04297100e6535054f4bb76a798ec15be22b74ca53a04ba8bb072791022a40a9ec18bb3232700a89c1d29005ccca90d0767b10ffc2b3b1550a582c15e5005c4ca10c8567900a9603041df1073ec1df087da95a0400693b607dd81f7b227001a05b53d8186342e4611f615a957f15d53908c0bdcef5ab21f6e528100db97404293e00dca5505a818d029e10a599a9829fd149e029ff2e6012d41847c94b90f4c811f90a8fad1c14a165355371f36333fc481cfa3256612bd6606f36e12b50ca95480418af6771ed6ef74ca63a05d2e98e814f3b7ca65a05484a720751960b04de16cc18295fb165d298ec10a9c829f3420fea610907a9fd96c1 0x4ba9da5fe4d972df992c1cb5e63b0510a4c9af81ae84ad0a2fc006576c3e032e06ce0027316e5b70a5d5ae19844a21f7252810a091cf8df42f81b3632b676060982beb0adf0182f0a2f4006216b06516c271066009743705e80fc93e16d0df17fc19663bb6b50678c372a120100a8424041f6b07ba422e12e70a5c18ec2cab0a08048ce80de5cd41b30327672060882be70ade0182b0a2e4006326d73f7ef110d45e8021d0dc1213f61f6e0e811800b29c2be9078dcff9695af556b0060b41eed0a2d401646858df46e2cf0a1d83bd5cdde0b99ae1fb4972d197e0ed0193f0098437042ca50af9c1ee33e95a75a22e10db8318042aba7e900b8431072d398ec1004fda18a0a1c55b8b85fa047286290ea6b34694bb0ac803b41d17c52d140aadd0cbe974a052d65d798ec131f901bab2b502a2e5d28107cf81e4d980488fd8c14f14f52d82afb4f300dba840436ea120107eaf2e984241075801fad3a12750a6e82a7807e882ab200e452851812c82af72d6e02aae56776b6e87b107bf4efc1f3937c6ff00a84260428a509b842a6b0b1dc2bb907da81f3707ad55d4ef0fb8acda81ef01ebd14030a38f2b77bd5655fe7af76947f3a437c5e6152852ac025d4dc1369975c63b04ee588c1ba05722aa67d7b907aeb2df98ec1015857e92f55e5d95fbc3c84cbe654a072df996c16a246701fb1f981b6b0acd4a941b690066235e852e53257007ef57f82c6f0b1b8d8828694a37eb0aac01b740b0f42c2a07fe91b400dea00141f5edc011ee000decc009ed4022b3c762a6296277ac4e14e21244a5074bcdf4207df029a9008a84944656e419200a6198998a5eacdec2fc2c6707afc1f2712337e062942837627086a82bee4700a7e52f81f283677a67a50a3cc1f3706d008a44908a03158a1ea9894488dec193b5be065c180a537a0be0b1981ebe6f333763157f7686bf074edd99ed9ed01d7a061bc5f99cc20b0b0ad01ce516f1a2008a048d71189dea4de58902f42c655686f207bf81d3c07b985dc02271220760d8841afc6230a0d1bd5899ea0480de402a550010627613b2556d418fc0bb0a9f42ab937a0a20a7e418a14bc3344eb5250a7c41cee0a2e429ef06862e7656bc074e1ed0ad50b801200740ff25472446c4330a0c93f4a882ae16f80729c34e80af902bf50aae81df70aabc2be30aae003b2e9c17e13b00adf41fbd5f507dd429a2003f91a828304fb0aafca813f15e9272206a256c818f9099817d10a1c0b1802ba262a62907d9caa81f7107c812dc1f21003f484ff46900ba9430402a5088107fa4282d103099999a01fef0a1ac1b12d02b760b0b09d18f000fa0a566e0a0b15d83396b82a330abf428f5424003e55c1194282b57572d35bf419425e57bb0addd9d108d70b0a8eb42c3b16f4b2079fc28a216c001ac7f43e0c6fc398ed8f4dc59c99c19bd9b83d8aec3ecae93d528dcb17e49e8ad803b660c10a2e47982a58c60146242907d842b220a1840366088100b9424041fb9549631a04de01fba07f9c02ea48c14f406107dd41fe010ca424ab067cc18c28610a1882b22002c2162907ef840aaa4e89cc01fe1bac632a041fad07eac01f407dc81fb46be0b0c428784a80affd89c1f2d07ef01f3472a541a041fbe0aa99cb4dfc00918d7cd7c97b81cea003b02aa106c4fb07ff807c35f828fd72a5d0e41674)) (cond (Nat.blt j 19) 0x403fb25c10b39802a5d4010b2f8187f5fa7f43f50b1c41db7572071b54cc1f7d4bc76c46a7b4071a400d7d80095cc00ef0eb1695710aed8195d918b54d1b816655d403b6a5415018f65f996c163241b95dadb998e1191f882c657ef28ec081d7feeb65d2816b600ba42205d6a58681ca7e65b05d8d58080acc372bfa6c10aef41c630a1902c400e308d10ea8a76543e3916bf62f75cf41d1cbc1cd4b15d028bb0a40b4902cd69800e60e230357a3aa3a97096bf7bb0b0f9d910f4d41af98b98c54ada810f019e7078b432a10a015f706ed028b95a40b48800e40e513e0e01418716876bd7b90b0f0b39d6226b5281c3606f901c3800dc974043729d20143800eca75042aed0abb000e113a0e01390bc5836b97b50b0e1ae18ac72995fe6b1181c3206d061bd5882ba733e0acbc1c344360789d7c8e0700a0f15ffb2e9da4100ba4414856472c502c3d1e706fdaea87a0403b6a1c1002f0b982068061a91729074e54f42ba27227be3397390b28428783f1002e4b9500b2a5bb58fd8f98f002d94c010a9f0283557a57b0feb538041de70f90a9b400b82e2354e42b7e725064074d4186609bf9ee8cd5cd42c7d0a1d0fb400b21bc0b731cb018dbf8188186507ac95817d1a9d3ed4e02b7d1c472766657c48032ea0010a0c42a710687f00709c5a43c0285fd01c2966d4697a40a733384b973a04292a061851841f620aa002d02bc94f80a29c87290606fb7c18627b15f16a400a9612042a785f80b0e82be20acc1aa9e9d2dd7f02ab73780b0cc2428076d5d002c82ab80aaf42ab93340aaf0183e002c02c42b055f5060fdeb8707ab065ee6a14e472653f53c3280aa90dc8c00cba77041c210b1bd0982bbf0afd8036ea1417a30ae8898eeb725e81077d02bb542300adda8c1dbb1b5568002b06c049429cad94b42b725eb5b1395ed5e56f4660183a6f30ad8030b30a9fc3fb29e010a0995ad6fd9e81e6d0b1f10801df123f77f77b06bd59c829720a6acdc801ae1230a52b40acf82ca457900eca9504236a06edc2c7b3ff7260b1a06ccef402b26ee7aa325725067e828646e8006ac4808255dda882c7910032ea1c107a857801ea206ed3b2a54e410b1d82c7f4f70e80618c00a41a80fd199fc2c76158e419a45750b0b15cd4942b6a10cac18320ace01b6a0b1f93d93d018680acb663195281a8c654a042b22079f5dbc1bb007b00aac3e95855882a74076bc1baf0a8d400f9095bd88419735600a9cc00c2001818841fe40abec01a207a07d4fe0ad8c9060adb90b6701300b7066e58d1bf18f0186a77f219b01d7f5a07fb158914ec2afa3e806852f07506e76b06fb828f206fc0be818294c36ed62c0a29a12dd4e81060dc02a55e000ecb83059c14cc68800790762a35a11418271db804075ed5f1fdc02e984c16670b26f777a57f07fc02a3a07fcc20635e176666f06bf06802ab0531001901942bf73e60a9d82abd06fa02b7e016b0d902af36665b200bf03fb19601177777003b01b89f41cd8b019733e857a5786ad3a9094c41802bf307fac1da10aae42a3607fb829b447b0ae882ab17673380a9dc2a7e0a9e4bd42a7a7ff0a9f4006d27c0716ac3e7116ec036a1c010b2e02ca13adba7c64b05bf4006f2796b74f00acd558c2aec52125cf5cf067226ec4340a3f46d002a1d10143e00b8741045 (cond (Nat.blt j 20) 0x4319ac81ee72fa00ca95504193826507bfdbf91841ee8064f807837e30658c998025d44c1062dc192106bbc0705e0e9c19384f4064d94a828270a4e418b401c65766b7e0242061c02de31c31028640a5bcd064edfac6fdc81bf9bf48f0283b0ae882da92c02a03a50ac23a6fc4225aa0a9f9f843bd0f81d2a015682adbfd9a4193c14029d08810a184296c0b3b769fb16c10a1e09064d81eb47bf1bb974c53b05bd8e005d45d160b3b69d2d8ec12ee6690b4f028bb064d02d68005cd444f0a317473c7f073e5bc0619429674b00b6edaf85061dc19331b76f86f66f52340a0cc2b7a0c2da1daecb7a0428730addc1921005c0d37b1726ed74db63a04bd01e371418fe0add4027516f405c0b3794ac0b6ddae9ed01aac72f0649dbc02d63064b8192d142063f818fd5330a1c0b802d7d2f3078d8016e3ca4ab0b6da5d318ec1102d7b67067b42506afc2b742be4260adc8bc7b7f2de810071490b3d5ac02bb20b6cdec02d7d0a0ad0bc1c3a072d1fd80101f1ac76bb25e810a1c41cea6bf0b6981c386280031684a6006069a0019afc0185852ec0149a44800109a47a800dbf0009ccc013e16107217b7e05bb065257fc2d72181e636633e80b5b8bc41c31063bd28830a4d02d775650a4d818620608cbff6bb1d281001c04fc99018dcc98b85a459036e95201197f0307980f9418ecba5c63b05d0a2805dd6dcbb42d72061d99e5cb56956a48901921001b41818ac45fa6780b1d9cb02d6d1765b67f57bb42a76b060fcbb16e02d2a0a3801920063ec2d6906383f19442410db653804ef8006a758a05cd6cdfc9ee037ef060f0ba4f81ba41e3b66e09da16d418fd063e018bd0b19828617e300fa9ca1c919d0fa0f8d880297f0a8b403611715b17b672a2c2ad9ed7e826313be06aac292106aa01e39060e1cb8fbd095a81c9dc8cf9cf897fc297e0a8b0023b0671331361705b0282a99e9ca4b0ec9548043b25d2011e76eb0709018e21c6063b43422975c61b041e350fe061b0fd81821071ed10ade50896a401ab237722721061b999938db882969849753a055fdfff2dd4424153c005a5c8818605ab1ec12343e6fe06a8198c0168721063cc18f2062a16a87ac4890f5bf41a7f66201e12d0adb02a30062e41c701e2063c56a80129745996999e98ac186163e3a72bc06ff188dbe41c7f078b83ddfe8b00a9751044fec951904fb02a544201071b0022d1281236449c4998e97fc3cdfd8589e9c182d6f5752961b04183c061952e8e8818b3626062d5684add9d46e9af9be99f057e75a31bc4620097535041de107a6fd4b26eca8b752a059a6a1ed8ec157c42b0a5e42b6a07ec42bf87740137bc0639d2c03f07a81c6b0776b26670b2a82b695790089c481232c197c44b002a5d0010a1916b5f13b57b7baa75b63b040329d4c1215ed2b03e01ccf84f90f881c7400dc877041c66071e5ab55d02ca500e0d7b8dd4dd19a403fb2541005d0c1735a61355757b477a6b56250b19d9999858b1791b906141c6e076c18b4dc82cec6333710a588307af72a5d4e417fd2aa5763a0062f82aea362007f8a0f66e86e562d3a40a4c01be9567a75c61b0401701d6882c2f3743b90b389cf4016f1870f60f50f16206616276bf6b00b1896844c15c1ebddd5ba41bac0fc9548041ae6060b02c2d372 0x10020c186f0033159000cfe819829780020650b20023450b200206c6390020620a6fc008a1429e0007a8bbc21e515f5070690c61e8065e019774710a884bb58f15e15814f429f10b29c1eee0a4fc296e0a4f42df60a5811b8008878297f0065879c2d3f0055429310051e3686d4015b0b7d4011a0a6d800d90a498009ad803c1f0784a34fa86fc181a06d0a2a44065bc1970065b828e14720b7b81ea64650a75318069f6d968101b65d717286e42c300b227b4ed082a6c10183b063dd4d01b2f006eda07d4cb1b8078241c02c2f0690650a6c028a567b0b7b82df200cba75042df2060e02be0062f54c82be20726e90b7a40616681dd4646d81e81d03b021c6ec90765670b0b42bc9e13a82a69060e028655310a1981b2c072a55d118818a90a3885e02abe070fd5e42a300659c182b0aefc28680af853880081cc2c200046fd004722004072078ac00c1c42d3f0020700b7f00086cd3c002b8346b8390e1b33bd48c0629c18a47ab272657895e018ec43a52953d7fa062c02ab60658429c193f4e84e61270a4b03070c418234bd0a6f02164671079882a610a8a02a270b3a0030d1ad2b70e31b23bc4487aa0a4e89c50e42ab5064f95dc19604e587db54a052ec02e94cc159394296c4b45265bf7f70a4124070b818e953a87dba4a05a8c29a10a69029240b1b14f82971bac932a04296e0033b756c00267b00ac051a61ab06318890abced58d82061fc9a915ba4325217f2064e42daf07f0b0fc2d270ff2f006fd56e5ac801a90651a61aa1c2ec52482231a54e60b7c42d336f46bb07bc02d216b1082bb026f430064e028f907e267071c02d7c0a5ed4801827006a02e88886a42d20070ed0cd590193733d0051a60a2d4011ee40146980194c4010030619000818b4006847ec2cdd1a219f988061d82de96ec1076b307ba02cf9070d020aea10b14f4193033601c1fa17d15f947061d42de86eb)))))

theorem ok : empty (outer blk 21 700 22 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_case1Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1.H1]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 21 700 22 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v19 : CC8.value h 19 = h 0 1 3 := CC8.value_turn h 0 1 3
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v308 : CC8.value h 308 = h 1 3 4 := CC8.value_turn h 1 3 4
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1111 : CC8.value h 1111 = h 4 5 7 := CC8.value_turn h 4 5 7
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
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
        exists_eq_left, v1111]
      cases h 4 5 7 <;> cases h 1 3 4 <;> decide
    · revert x13
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v308]
      cases h 4 5 7 <;> cases h 1 3 4 <;> decide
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,false)],[(3038,false)],[(19,false),(18,false)],[(19,false)],[(292,false)],[(1111,false),(308,false)],[(1111,true)]]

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
  (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x47a87ec7d06f44c06f82a1cc6010a873280402a1cc8100a8734044b87883f69ce01063cb7e65b07f9950241130131dc9fe6b044c69f7256810dc9838042a0c8601ec95409044b801ff1ae0fb1adecb8769043fb2ea01007b47d85d84b47c47846fc5e05e44cc5d04dc3dc4e018419081ad13da9c654a0771b952c1ca9e54b07b7194241350c5942c1a8c643a0401f11f31b31261e61ef1be1bd1f41b51ba1b81b71ea16f1711720f069d0a712c131ea94109041c05c85cc5d05d41c41c849849c1cc1d05dc5e4f13613c1aa138a97c65b042ec4c04cc4d86b83d3b190c241166431620b0580e7db8e64b072a7992c1edc6209076e3996c15c3fb2a20166a0f18ac1a85c64b043e41b81c01c41c801e51e71a71ba1e31b11e81ae1ab1bc1631ac07b16506516716616816916a06606716b0075436043e83ec19c1a03fc5b05b41a403f72dc10750740e31771780754328041bc372dce0100cb877043fb2de0198fcb7a0402e5cc810e70fec8780772be62c10098737045e42fc032ea041831960b044c3d90c4241541960b042ea0c601cb8e64b042b82e802e10d01cb8e65b0402e0c4810b8541804372cc601c85e64b072fa50e81303b03b42ea54e01ea9f64b054c6582c10b853180614e58ac107532180514e14a586c13837214a01a85e64b0773faa281006945a45ac6905906804805b85a3b6e58641123122124125126742961b0401d509810b97548040261d5c1126edb962904a83a962a0616a59281242b42ea14a01fe941090590c84241852941b041d484201005a45c85ac3c85dc5e060f40fc0fd0f50710ca96080419f72bfa6c10e7fe9876904016516e1670ee17400dcba6043bc3dc3e03c3b6e1da4100cb87504036ea141069060005a45805b43a45bc2804d04c85904dc3ac3b43b03b83bc3c124c03fb29015803b2a4c1601ac372a6201edca659040372994197a654a043e83fc2c42b4013b13916212d12b13f1661370e207916813d12a0fdcb78041fc38838c3903b03af6e7a9ac107d0bf0bb0b300ba862041d403f72901edca86904032a60010fdc98807b725da4100dc96504f6580fea988076faa628100fea65043f6e06010fdb838043f6e1e01b8c971a06e3250e81b87ca6b054dc9e64b07b7299241fe64109065e990681003cc3d83d04c04983e42ac1d82a590e0107741a960a042ea1c6010a20bf871960b0772b992c100e654504fb7ca41a0540db71080401260ea0f91220a20fd643c449c3b43ac29029429829c2a02a42a82b018fb72a5a410ba98380450680b60670b8741806a5f952c1b8ca97a0400f30fc07c0f70ea1210e70e507e0a70b30b806a1819adf2a5681102f21e550e81074a95e64b0400e30e10780e00bc0e60af0b75438041802e1cca0100b87320402e1cd010b40fdb73807aa550241db7e65b0799504241e65421904c9d50681839542a042e0c8601003b42b83903883ac00000fc10ee06a0b50b30b90b80ef0f00e506b06c06d0098603050c6182c10a984380610a582c1642ea10a01060431960b041b81bc3f72e2010fda98807b6a5da4140cedba969042ea50e010ba9738076a7952c1da9e64b05cc6582c1e543109054076543804707a0b87318041eae1f196c1076073001fc2842921ea596810a965480421d50e0106a002dc1f41ec2ea1ce010fda878041c76a3992c12400b00b20760a70a50ae382cc1e41dc93d04524d455664026190c1edba86907b6ea1e41dbae98b042a190e017a61f992c1e6431090400aa06e07f07d0a6182841c42b01d01bc2ac720928b30d38f411483f6e8e010fdba78043f6ea2015d865a6dc75e7c18018418818c19019400a606a07b0790a2000009f041f01b029c1bc1a829803f72d010fdb98807b6e58241edb976904025d80c1431760b042e5d0e01741960b076e7b1ac1edb965907b6e592410fdcba8043fb68e010feda78043fb6a20100edba504036e8c8100dba7204036ea081cba8769042a1d0601879654a05950c42410a7543806eb150e81ba7c65b04031951c1edc654907b1950241c643109061ff71a81317540a061e590e810f8731804018000033c1004210704018400431050401000002fc1004310304010000037c10000003bc1000002f0401d95181005480326184100838032e594100630032e58c100440fcb98769040000008f047000005f07b72e5a410041802e618410000001bc11402e5d841004140261d94100000007c1000000f040261d8c1 0x132b2ab0700717801d9088100a98320498836e60e012a12e42e32ea0dba838042e5d0a012f41662e600cb0c98ca0cf4cdcd88a941a81ac23c1f9300bfccc4c94cf0d84c80cacc9cd889ccd80cd82bc0150c4410e5c65310904888a88a8419c38c015080412f71690fec648072e5942410bfec6520904a8cbb21e594e81427651a050dd94681439651a0419821d0ca0113a2220b413b1ee0a91ec0a80620605560a9742805761a6402f23222f3cb64209041a036d90e01069dbfec6a04032b3202fc2f62f42f83303312f326232f3250ad0dc872804021d89411f1597270007642004025908810a964280437190a010dc942804b8b250c424170b916cb87619044ac7cee1f152c112b1be0f87428046ee1ffb1a817001d904013c36ea6201cba9769042a5d0601b97c54b046c97e54b076ffb26810db97380436e5ca0165c06e75500af8b80bd4bbf150c4241b96c54b043725ce010dc97280545c1a58400dbfecaa041d83f48c400b874280436e1ce01c87e54b076ffb228100b809a4ba4bb4ad8ab4ac4ae0bb8ad0ac89ac9b49b09d09cc9c89b89bc9c09c468429570764328046fcaa437190e0100ec64507b1908641ec6410907b10c424110322b27922a0eb1e626106a20898918a6d50c8424100b94ae0b84b98ab0984abcaa8b9c7e0ac098c9b21e590a812690ab2642770af22e309f4a802e5cc6012280bb739642a046bc2b9617b23c179065a97c43b042ea5ca01729641a0421c84201e43210904c85502c1c65e43b041d94ca0100a8c6fc88c7fd900b8722042b002b727b2aa2b32332792b827e27c2a123523623723823923a23b1f023c23d0e84832302310a00a80bb0b326926a06426ba7dc65a04027f2b127c2a82b523127a2a02b627516923323523423623723822ba97e64b043bc4d44d88e84dce12c0032102044a880765418047ed82640054211054c65210904021d0d011ee739652a0421cc8601009f49b89fcaa08a09cc9d8ab49c48888a88c42f45c08ac8fd91f6b9dc65a041e07c42e550e01078174c95e64b0418037254e010fe0fd009aca9c9d09e09a49e8a8c88c9b89b09c4aa099c8948987808b02e2e77192810b94328047ec5a437250e0100dc865044dc48488c89089489848848c89c4904948a50c9946c112a12c0fb0fc188d4f1ec1a806f1e8b7dc65a041bd716b1abec9421904499cee50a8128e1bdba9dc6b04026826107654080437195201005410107b1944241008fc8f49888ac51e287dc65a0401f227826023d23b27723a1270b87548045cc5f089c8a0031951411772c2f45e038c2b43942ac2dc2a21f2a56810098c9b89949c88f07b88e48dc9d09cc8d87c07c83cc3d03c03ac4d87c47cc7d07d47d87dc7e07e42ea582011b80a96528046e76ebb26c1220068ec6521904887b261da41b87c64b045beeb7262811350b40f1b8dc65a043bc2e4026717c22826922923c26526023022e26a23322d1e51e70e71e91e81ea1eb1ec0e80e917d17e17f1a03c7b42903a83ac6887bc7c03b028ce1b00a965080402a595010a96408044e402a591011ae0a87548047d4372a1e0106eedc6409046e02a50ca011f41a7444e46d859c2a550e0112a16c0760a9073505a82bdcee10a81501e031b81b20e50ba8538042dc2d43a02d8398023b2222241701fc17117217317417638f4130e5008f08808e87ec8bc8e05bc8cc8988f488c8846e01d83cc6e86ec5c05c45c85ce106582c11bb1bc1bd1be1bf17400db965047807842f402a619810601aa1b200fdba405c0087544047a47abb6d952411ee0731ea13ca87b65b0661f196c117a1ea0fec988043f59287c21ce58ac11a8db9e64b044a41929ee50e8113ca7b842a0429cc86010fdb728042d5cae106810a721080401f11ef1ff1ee) (cond (Nat.blt j 3) 0x47c41b8cbc1f41e804be4394321eb4302cfd42e404a14a34a64b247c4bd4ad4384b84af00c9643042804b42844bccec4a91b90e85d02d02bc2c048831e913b298864100fb06e44942c42bc04b44ae12a1e60b2eca610904047d47b4ac4b20a3b7ca64a0442f532aecb96090403e647a47836a2712e70a90aa0b43ec011c92cd1f11dd1e45d10a01fc498cca1f299281b8ca65a04bccbfcc98c84c9cca8ca0ca4ce0ce8046f47947642b4ab4a24b04a53e24a64740fe0aa177ec631090403194d410dc63280530fe43f07012712032c3f60b40b54661e300c6437051a02d42e10c82e82ec2f8ac45904ec1c82fee5718ec10e80e914828d84d8fb7290241b5ca63a058c6902c1011f128919829038001884001ec4210904047947f3ff47642a13c0ad0ee0ea0e9b85c43b04be4394be8bec38ccb003fd47d4281af0e90ea0eb00ff119d1951cd1d91f12840190c44138843c1b64261b91380b7066879631a04046e4614744644621b100fdc630403f25841183b8018c40c10eb00c631404031905010b3dc6fe4b042b804364604674693a946f47243a43d4773f246b43b0e54293790ef00987350590f00e92f568488efc1f4dec1f8ac81ed812e00edb8504ce869f6e3f9ac13f22f63fa3ac2bc2392ba2624303e92bb006431304a94f9cda898b21f992c1fe6310904af36ffa628137b2a52bde95f64b0582bd2bed85e64b04af8c2622310dcba780482accbae98b072fa54e812bf0d8531804b80b84bc4bccb88bbe16a50e81a85e63b04aef6ffaa281010bd198ebc1b41b8a8adf214a81b7c853a04af0ae8bb4aecbac04374634390dcb72804cb7c843a049dc8e64b044c8043a43442f3fe42843f4353714254230ad3f10075432042e00261d141062842961b04e94fcc8a08a4cf82d161230af2bb0be0eb0db871804036e1d01872961b0436dcc6010db721805b3f3dc6431906990c42413aa266b8ca64a049f86ac9a0032988c100ca613049c48dedf254a81b7c953a04912fba9c64b047b85c64b042a150e0107307887a964a061ea50e81cba960904d8803f24293ed3ef4243fe23a18dc90449941ac82a127f2b22a02b000ff4fc50a0fb0fb8e8d08c2a8df49c899c1d8ee8dc4f409932e5952411342b933eca8e64b04236206d36c3a41e32f700fe9080facfa48db2e58824137906d149ec9ea54e98ac10db853804197b2a5824123433933e00f90f98dd4a9d0ca586c12a833c277952a61b048c418018403e63f13ed3783bc3e33e13f23f33fd3f800c9613041a8ecc0372d9813ad36400987550401d50d01cb96409072e59064100b964307b2e5924137b96fec4a06e5b292c1531640b0403190401db6fe4b043fb2d6011f4128879531a040310854100ca41307f90c4241b96c43b06e5710ec1b96c42b0771b90ec1879632a0436e54a0100db9540436d4c601b53c42b048e4c85902c126a239952a41b0436e14a01b8ca95a06e1718ec10a8531806ea3196c1143a0036ea541eca96490402ea588100ba42d836ea1e01cba9649061ea58a8100df4dd8ea4dc8ea0eb8de4ddceccbd82ecbd42f01c86eda006421504019040c1cb9610907b71842410cd8261d086411620730651b90be36a00ddcdb0e8cdd8dccdc4ca0ea0eb4d0074215041d08a801d0c441edc65190661cc42416c700b9871044cc2e1d0e010db9748050c5d42c1323875960b0402fe3a4369367233591324008743004037736b3673652e42e31a9602c0021d08810db842806e1f186c1406a0c5d942811a800873100510db831804033d37237536f36437036237a2ac37b36033e2bd2bc1a20a20a3b86c54b043f43fd30086422042d2e3190a810a9842806610c42413a0e590a812c36e10e010db87280436e086010db832806e3195281cb8760904488020c8481b8c643a07719442412ec583a4033c36b2e536536a00db984047e4bb81e0be8033033232c32e33d27a33a3672e3363368 0x56c16ac7cd2e5d70c8c2e4bec2b81b919d75795300a10a22025a233a324325016a96b16bd6b93e15e14bcc9d906810b973280433263250ca9728041941cd29c37828c05aa5ac2f60a732632807906306d0a200ba6430405bb5a45a65a95b557252941c3bd0a0cb9e65b07b2e98241334954a60b0405bb5b75b15a05a25a65a55aa1284f453ca8b942a06a2e50e810a8210804ee8bccc85d82c14fb5213b010e8c05b65ac57d5a15a55ab5a057b5b25320a175b07e1237bb2e502416d3e13e53ffb2d9524110372ea20137f3ab56f4f5009540304ae0ca42941b0ec005b15a657a5ad57c5715754e457b5785765a707c5974f44fb4f5cb9ea6b0403a991c1ea43109046ed491284b8c0372e101501d43721ce01510b403b2e941ecba96904195184e0ca6438061f299681ea6421907a9904241fea654907a99502414695602e22e32f85851bbdcafe4b076e7f92c1b9ca43a054015ae99790ec1a97e43b04b94afc1d8057957d56857456153c5645735725675620680fecb88072e7952c14be4e50dcb8780564beecb9769043993e93ed3f002e5d04100b7544053b5f466dcafe6b0656990e81067465fe64209046af2e790ec10c02e5cc012b03b052e36f370014e95b559d5c95985f8ab8a9a5e990e812af2b12e42b2329641a04ac836e4ca0100b93220530dcb328044532641b0418f2f994e81368014d1394ac02e54ca013f6e7996c1011e54c14dd4a949959d4c52c21eea56812654a900ca96705deca9549072a7996c1eca654905280a891b91be1ee99681729541a061e550a81739542a076ebf9ac127f2b033af43210904a83997d0ec12a1014d54e94bd4813f82991c859a1ee50e814f5cb9e64b052b404fb4fd46952d53852026a1a54e94a068ced08d1f32e1d464133b4ed3ee3ec543b87c43b041849b89014a93f54d53dd4a54d13f93e93e14bd39825d50e012c2a5cc6014e92be4eb1ff36e12c3294ef47822fc65e64b04526926a18726f26d2a4109dc9d859c9d003f99141272db9fe6b049c08d405244f152f4f24f45234eb22bc65ec4b0499ae5f10ec12b82644e44e34e51f91c3232010f42a85dc8a8052a26626827d26b26e26c010ef2ea5d641eca9759048988d004f64fc5274e95254a15215264ec4ea2b24e322323e4be4bd4bf1f33e922a4a54acdb9fc6b04988987197f92c126213a277c97e43b0499c8b899499004eb4e64f00075310052f078f2d9502414b80db6538047bc04e44fe4e74e24f04f64f947923116c4b0467125111888b92e46d82acbed1f0cce152582c10b854380404e44e74eb4fb4b94ba4e14bf4f04f642d4ef22e1694ad0be1750bf1a74641224204ae1233371733fd07e2783be0dc843804634371842010fe842c61b0433d022d74a9261f192c14110e346c2612762e40f4489b8c35326f0613af3ad6950ab2fc50d8404bc4ba4714eb4f14e84f6092bc8b019d2c88bd1f04b46b81e02f004e54e34f54e74bb4b94f01b900ec9650403b2d9414ac2e000fecb4052ba61f10ec10feb988048a6e5bb12c1012dd2e93b92f92b12b52d12c938d3a5081388ec49ac4f1280fc05983a06d42c45a02c85e90dc3d4fcd2843d8ca81b81d01804fe61f18ec10600b22ba23726c0da73180436dd0e0170371902010dc6418047f8e006420104019084410b343c0e400a6545048f437254a0123d3cdf4dec80c1e4baa9ee10e8132e012892b12f92e138cfd52a529c7890e04ec2b04d04d8d8829c5bc4c51d473fb23f00ca94707290c42410dba438042cb2eb992c10b52fe12a1250b30b20b7)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x16c18838c3ad6b97856f03b16cd6e56e11fd4b0032e61c14620fc5f7378ecb9619053c8021d09010e34710fd37a0ea0ed018d58e18d969058d584aa0ecc2c03d04894d82a4067066c66366563a6665ec5a363462f63763513b0f507f0a10a20f71380665ee0a01bd4b74d4556742f81e16f16dc39c3983903943849f43e188d6e95d84b0400ea653042c95ec4b84c03a0f9918d5e54982ccd00b9722052c03e42cc1a54f83ed7905983e849c066d66966363763262d1380f227a0f55653d8a4eac4007321504eaceeb99084241019998f58fd8d19a99818b98a58c58bd5f44d43bc3c8c6263a85625e007907b07c0f11320605e807a1b74b134e3d05c2e01c96d96c43857f56d04983802f82fc2ec9dcef870c4f14e83dca843f152d48429802e590010ed0e20e50ea52e018ed9918c99a18f98f58e55ed8a18b19a98bd8b44cc3bc3b44c053bc0f029890e982e55802e82ed6f95d57ed2941dc1e41e9e5e60781b54af2cc34e542d81c16d16bc2fc2f89d519d4bd4b441a41280e20e387dca6a043a09f8eac394eaa5f290e813a8372019858e18bd9958ed8e95e18a84c03b03a84b4021cc9013b80ec6203a2073075076697881d06c52ac72092910b206c5b05ab0bb5ae1204a10ba0b80b91250bdecba649043b83d13e8e90484494c65502813a50ba931804e972a790ec1018a58ed8d58c98d188d7fd8918998d95c98fd4dd6d55b55b04a83901b81c01c439849d55bd06f1ac4a60087316040372e08100fdb84043f61c601202a418d69d6882c97b96943dc2c42bc2c32e7b1ac10ab5f30065403042d81ecf8c3e82c8fe01f43901f93c3b2a5da41a9c643a055d82ea4ca010fa329541a04ea4062763463062a5fb6235f96295f85f45fe1a10bc0641579c2855f94e90821f72d68142e42b42c5ef575ecb5409051d11c10bd4fd5815860ed50a81433018b18998c17ed8c57d17dd7d56b18958c97c05f56c56c91dd5a583b537f5745e23b73a05730a8743804bef6e7952c14c1d940fa8318056a87fe6b0565c3105072017f97c17c988589d8817d97bd7ac3d82c82c03cc5e1591369b71d643d507ce9d10fe181e453b037a50ec8ded55a0e594a81429651a060a59468106e0189d88d7f57b97d97c57f17b05d02bd6e81d13fd5c54b4fcd090ffd1955a51a406225fc5ed5eb5f05fb5ea5e517353f0f03a26b2e7adac100eb643042ac3b01d4c00cba85055bd5a81e958475b64fba65e64b055b14a0ffc38c2f8789180198192506982c1942a60b05cae5068187b942a04e80d84dc8d89299e017e57cd7897917a17856f57c85a94d839c02e50c810dcb43804ddc02e50d01ecb965904df8da32f99528144dfcda3f994864136afe6510904da8dd4ca594681cbe643a042a02a405e65e95bc5ef5b75b25b35f45e85be5ba5b85260be07a0780bb16052c0642200dcb8380402e60c810dcb8280402e608815653244e26802e591c10db9438043802fd2f41e88920a590681429641a04ca09e51641841894a4652f52ef54310904fd0332933e32532d32c241b41ed2bfa9bd52c1017917a16f96bd6cd6b53ed4b14ac1c04d55a55a95ad932652726d4e74a24adfea65090405e65af5e75e25bc5ad 0x1532a61b050ca986c14ba2aeb1952812b86b3edba60905acdad05d6a799528157c732961b045d76faa5e816290db732804cc772b996c1b7ca53a040764763b9c654a04372e8e011baa32b61b06a2d952811b200a83260436a106011b1a8dcb7a060add0681b7c654a04072f72872972b76073a76531cddcedd91d99ccdb819dd5c10a9bd8efd7d4036e60010a11354e84ea6ac1c18ced5bf4cc02f02e428aa1f71ac10b36ed3654e1da9ec6b041cf2994424107b0ba654806a6d952810a743e01c9c572472273e57a4296f06ef004725007643604009c915d407206fe72f7396b57350b66bb6bacb9760905adced0072e6b373972d7337377216fe7386fc72a5f20b9542e803f991010af6bb6f05620733fc07407554365d5201355c83650ca010fe432805b980150c4c1431510b04ff10fb186816e20fe654804b00c651104feb994c424163fb144241749653a048f6e5fb16c13a601c89a95c95bfdc81cadca9ca5bc1bb9ba5bcd7902ac70a20660670685353ef24dedb8c2806111dc1e9af12c92d99508424106b06c0075424041b8c80bec06ff6a26f97226fd7287277266fc6e66f06ed6eb0d7842a0407f06306406518de076ab0666e007d5ae329312944e81ece3d69505a6456c15fcda4be826b94af4b306d06906a01bc1ba5bd12a964ac5c06e66a06f77207246fb7267256e96eb6fa6e46ee6ef6e86f36be5bf0a600fec65041f018018767b1928106152e3e8534320431610b04dce61d84241d643109043fb592016a378baf2d90c241b9643090585a42ff432761b051e84bc1c32e504241b9ec64a06e5f192c15770feb978055dc03fad94100feb67055fc03b6d84156d52d941a043fb54a01d5ec64a0444760eb6548051df2d94424101ba9b91b95ad5acdae19a9885b8c5d419d6a41c0f6a100b6545051d88a51e98dda843f550e01a7db65a04e3c6b003f6150167445358fa836a14a0100fda8405856dda9fb6b044d436a50e012b901b85ae1af1b9db99b95ab1abd985aedaa9ae85b1e987dc6b043fb66201d97ec6b0599c36e6160157c063fecb9690516734691fc46d2a42e962a6740d75438043fb61e01d8ec65a0767b196814276d4d05f75fb196810d854380436550e01663530dbaec6b043fb5ce01b95c64b076bb2e28126d00d8732061ee54e810da85380549ea16d92c10ff1f901ab18b1a8d9dd9d5ac59c19eda98ff98d4833d3ff66244031950013ff008743604ffd0890dd94a814200d9743804ec8ebc06a26a767e6a462767a6ab6a16a067267667066bdb8ec6b058bc36e6120133633800edc6304032e9841b97ca6b049d2e729928132112c0b99743109061ee992810d8743804db90ad0e594a812a43f00ec654804fb8fc0fc405b266466663e6636a066a67467267f67b67516a0b00ae1260631240b10af1ec0a70f06205b84e66211670620755fd06406506c0ed5eb0f55e60f65bd4109178d8c42e1098d8d788dad2a54d8607a0fe6438044a432995201ea6510907a99482413fa3ee3ef019959b59bd6b58e59d99c19858fd8e85943fc3ac4ea64209042a02a82ac4805841bd7dc2a4799381c75e7c19839c3bd6c82857957803c16dca5bd5bc4a35305effe64219043c048c063767867766263e67366d63c66a66c1620fc0a60a80a90fe13f06d5f50a71e44be69b71d0640e50ed5b007f5e35be0ee5b5216ed6e92857e17e58a4d8c50ff5fa4f6182b82c03a0a9033b63eb3b23ba081c87018d99859a59ad6a59dd9c99b19d98ed8f599d8e85843ec78d7dd7e01f8762836200643250429029829c3f04f41ad7cc2952f1865a) (cond (Nat.blt j 7) 0x106d0ef06b2c2ea54a0173b21bec006191efc4a81838776060e8182a060a18c36fb262810ec983805aa13a02f5de9ae598d4ee50a812a82ae7f63d6e657299281c95f64b0463272e57282dac6a57192c16f4734edca60906e3290e81431a60b0400608dff95a96b4be96edd8d08dfd5dec51c02ea5cc10dba7380402a5cc8101da1ec54d5aa03849e80060a4a8b6ebf26c142647f42a01fddeb9a9c1851c76fb2568101ffc182c7fa060c4182306099fc9fddfd418210f706095bac6c998907ea06e5bd7e377a5fd42e3df90ff4db1ca04d05918f13d83d04c12884d53a50a419cccb9430906a50c424152876743100954300402550c8100b9545061f6e528100c954507fb2582416a0345ad07b216fdaec98a0616ea5281351b89d0db807a17f87ef06085fa9fb1fe818267fb0ec0637b812547763742376f112f8ff876e01a714195bf5cadcc58c53ac3a59b5efd68880cab0036e1c015353f816772716b16f3124612936ae67c6ac01f95fc9f8dfb5ffdfa1fa9fe018247f90ea7bd1234750616354217b676d875962b05af4693fb188241235cb94219059a00372e44157cec9f64b04906433978fac5ea98b186c13ed1211316f53395aa51095ec58a538c3844f96c8af8626b5e95f6720168545ae9f6e568143913f7a61680d9d1a91a999d654b186c11330c5ac58807e47fb764422671245a763b25681169160007d8900ba8720407bd7e07f77bb7b67ec5a37a92e50684fc1387600075320061ce50ac10a25620ed2b813f3036e54e01160953c62b044f35fb2568101ed5eddee82ddfc5f99ce9ea826685646f33e713b3e313e2ac3ef01ed1ed9fadf95dadc897ed2d42cdea59dc1e4487ba43a04f976eb992c13e04ed01ed9f89bfdda1ec0aede4f37360d87328046a0352e1362ad5ac113ac507718801ea9ebdec5f99ed02c9f81efdbf5d99ea5eb8ae5c4f04f10ea43c76d6697345f64b00ae7a41691bc53c46517987db95a056d4aa84d08dd6aaea7196c14e8dbae65b041cc2e950e01542a60b05506982c12a82a653852766c01ea1ea9efdf91f95ed9ec9ee42adcfdf8d7bd2a438c2b59f8595dd40399500143d6730a012007ffec610907fb19424100cb613041cc4d97e54b05d84025d0c8173d1f101df1e9ddf9eade85e8def5ef9ebde98291ec9ce1ee1ec57a1289db90dd9b5e46b46f1eb1ec0700e07c1801854b94ad1f9c942800190c5412f60a713034e1ef678300194c54100652170435381b052d5bb52ca8b653a04622606301df1df978ce907c4032994c100feca5043b29920101dcdcbd0a99468166c0dba42805bc1bb8077b77407877a7a677277f7a50b44d4541f2e5f196c1084914d14d86e8701de5ebc1d9db9e91dd5ea9dcdca9e8db842b90816e91d1d8106e43741a04fd4fe6f70726e712e3b172d00a9603053eea36e5e81a6521090436a10a0106c061587e12a8e88077477077f7aa7ab7a576d76e76907177e7255b546f73b42463a2d0e10f06e1d4fb4f84f952e5306f21bd72866626372d12e06b663253dd3f5086582c1521960b05cee54a8183b942a0578d69c186a2dd0e810db7418047c523906e100a943205afcb90076c7617637707a376676877d7777a20697656fd6b477677800ba613056b1199cc8021d0c816b54c6cdbf9594fe98c10b90c86c028c02d950010dcb54804032d944107c3ee3620087426045b5f0765428040150c8416e2621 (cond (Nat.blt j 8) 0x4192a063d418f3061c818776375f463873a060840063bc18fe063d018f20648c19290ff62700b964504032591c1009643205addcd818735f00018fa063c018ee063d018ed063fc192500c965705a943aa50e0126200eda9707b6bf26c100fc9650403f2514100fc95507f10c42415390a9631807f18c42414730a96538057913e7fb65964172966c0d9643807f15042416250018be062e818e40639418f0063d818fb060fb195086411f3c6541090401d5050106185cd1e84014c8441007521004a0765318054b11a318c84241254bc6cc2a1c8601061f6a1f596c10018ba063c418e6063b0183a4f872d008532605de216590e817784f800a9645054bb10c842410a963280548c0062ec18e0063ac03b2584100ec6430403a590c1232062903fc3f40062d418a8062b418ab062c018e7062dc18bd062fc18e2062f018627f9062ec6c01f07ac7a92cc18a01e66f86f25384e45ac1aa124061e41f59cc1830061e81f93b8395acc89053f423f23d061ac8ad9bd8c52fc8b88a4187023122a0e00f422d85ba64a052e48b8885795db53a14ca586c176e0d8532805cf07ec8cd1f0cc52d80062e018a4062c418be062a5fd418a2060f818a6062b018a7062dc481ee818757e87ee77d0c7543805ca403d95141dc7f65b041829061e59b12b0fec78c7cdbad69468c6fd4c49842c0183e77c6af3797f8636542961b05c9c19438485be7bb7fc72500ca943043b2a6201128730fea610905e8650a986c15617a636137b3a33762bd1662ba2ff061d8371cc6014a373c942a05762c4787602ba5fb0018a117f062e01877062cc18ad061f818ac060cc187c7f01b75293a6129060e81cd1f5ef5f8df061ac18216e357d061c6a6e50e8119ff0dfcb9453240e0061b177fd7f30a06802a5cc017f706306406532a541a05ce950a81627001879061f01877061c9fad9f8be9aadf85881ad04ac4b80061cc18ad0629c187b061e05e01871062c81876062a018a66dfa9fed2e5b8d2bc6d8ce1df4e5ff7297e212a72883c942a060ea50a81255b402ea1cc12f51d0e99f5bd5a84020c84010dc8318059f402a0848146d4600dba21806eb210a810018a9060901872061b5fc92c16e5a81af818643ae3ad0018a8061c41823061b1fc457fa7e40e166a6f10e272c318540a0552a5828100186606280187a061ac186e062941869061e418207bd7aa7b06b64a27ee0a34ac987e65b05abd5a459c68d3d46a1cadec9cb44ccc6fcb7c943a05b9d189ba5cae0c6815286776b46b76733a7436bac943a0427f37bd72672501498036ea1010dba3280402ea0cc132a831a040060f01869061c01861060f81876060e81864060fdfd8187b061bc1adfe42e0182d7723345f16e37b366a7351fc6ac07a17a0ba060d189cda43b1e81e98036e5c017e31633d0446dd9991dc1e0182d4663b517d1ad6a553f13d4eb6e14984d1c945dc85ea0365cca017ba2d8a802ea50c110bf949d1ad1821ea50a8146b66c4e2a7b942a052f10a80061a4cf49dd9b0361cc6015b663f87dba5a04b82e97192c10609dca9506810dba728040060f4182e061bc1864061a81833060d418387ea060c9e8418650618c2b1d98182177477a7dfb4ca1795add0ec18286b63aa5fb7b806088cf4381ca47c1a801b98f84e041461ac1c5b82b9e9c824c77d0fe67a5341326f60b056e7ac0ccbc9c4ca83bc3e96c520f826e72527076542eb7ca43a040134060b1fa01836060c41833061a01862061b418610618ddfd9f91a82a9ffded81ad9e14c84c10e418266b43a85f906080cec2f9d91dc9de1c9c7b81b1d7eb63c3265e313600fed6407597992c1987d65b0469c03b724411680a87a10ec94380650b186c111bb9bc18cc519ab53b5fa40261d1c14f24f44b743e2ec0624334391a84351ac 0x419f80678c19e1067c819e02e30ef5f70658cfb99c0187c066bc19b0065983fdfa41ad4a8dd46f1e99d9c307e33f0669818ef3601f66260f162cb94310904c881816cc18735b40ae33312c0019f3067c419fb0678419e4065d8b8419eb067d819bf067c019be0ed5f506584a069363666066b419647e75281ba24197f3713730667c1872219b002e584c10755a000641010402d8c50152f7b200b9637043b03af2e4c42412fc832931b0500019f4066e019ba066f419e4067a819ec065bcae819b7067a419ef06236a065e3727b1ac10e55ed064e402ea580133a63d756061a41d4c82010668c193a7bd4fe1b03692b4832961b057c9db108cbd8bcb963090449090d8c420a806d0bd115b43802fc0067a419e3066d019b207b0b70638018350019b1066cc19ec067a019e22b4066b019ed066d82fd79c19333be660061b0ac02ac2b0186e065fc18750fd061d818740019e285dc43a0617718e81fedc409058cb102c10019e606788ab819a60679c19b02ad066f019ad066ac19620c4060f82e41979064c1ecd784192d3b863a0619852aa0a50a6061a03983ec3907061c03888060fc2c82e01942d82d402ad0669419e6066bcab019a7066ec19e1066b019aa06584032e51c1cb4310904183b0b65be064a8ed58dc18630da9658041975006430305c0f25f90e10bfedbfc4b042f3b7f2628196db43a042a82c2a36596810ad0ac0019bc0669819bd064e019a1066e019b2065f02bd6dddd8180b06585db4192307b07c060f85597618b9d1018f6bb196810a7a8db95a058801831604140065f819b5066bc19790ac5b476a00653210524d462a21d009621704025084c10019b5065fc19b6066901977065f0197a066ac19b10a8065a16c1dbddd82e018fc074075060de614c42415e45b45be0629cae0196e2ff1e2c95310904182814707e5fa0a007f0019b227a065c819b3065f09dc9e419a3066a419ab064b819a1065d01979066a019ae065dc2956b418f93a4626060c8196576c773071072060d17f1b2c182a30d3989120740750770780795fe2818a52b6065b1fe9f916acbf43cd6c06c8780182953a962a04780307c5f807d07eedaf65b0445c18250019740669419ab064ad6917d568c182400b960307f2e58241fedb609041f6176d92810ed8538040066a41973066a89c09b819a5065e8196e065fc19690668120763218072e58ca410a9630804018c40417fd1419c7941e16802a018ec0640650609d6bc1e93ac85b51a6fedc649041c214e50ac1a8dc65a057a00065a0196b063f4197d065981977074064d0193557c0a473b060f0c8c7843061d16ac1928116c4192b1469b2e54ca410019660659018f50ba00197a065bc1963065d0193e0715790a17385a85a90734d6b96bc5fc2a54c6015b253a942a0654f10ac10da5318076bb25681009801938065e41962064fc18f4065d0196f065ac1967064f4196e064f019690b006b064ac18e2765573062fcda97b1fe0192c07b7325e2003210705400e96470403b191c1063afa50c42416ae0619d6b15f96801a7f2e59241063ebb72592410730a8532640b056849e018ef62e62a5b9060cf2d8c42414e35b10a95328060ca506c13645ba7f84e507ffec410907fb2592411a41715a95af952c41b0422ae063d45cc59548ca8d49000639bfb6d92410d4616b9a85db63a05a0130da8328053ba8c43b040065908b0192406594192e064cc192b064a41935064ec1960064f418e0064e803b2d84107b594f818aa3355b77e3063d9bf5c9089c02a5d9410a9754805f8d6ac1e81ecab018347a926107c7e9edbf64b056c803fb7141fedc9690403fb6d41fedb96907fb6e1a41fedba9905f914f54cc5ebfad8424136d1675765a57b2432b61b072e7d92c107413d16a372568157d0eda87807b7f2ea81014a02a14ca0152685db43a07b7f2e2810ed8528040063e41924)))) (cond (Nat.blt j 14) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x4187976f069bdd800361cd010d83218040241ab0069e0dbfb6a59241fec640905fa885d902810d87218040101aaa00a97610400819bb061c0006a9c1a7106aa01a7c0688c1aa3069e81a6c36e069f41a671666f117a1676a2064a439819ee061846a81848c6ea508641541862602e9bc9ac01a2d6b673f12a19fd018fecb421090449848db8da95badb9002ea15c10eba53b42b045bc19f012a4f6bf2d6815ff6e2001a77069f419fd6c183d6ad17467c067a038018860c4e7fb6a524106c16c001a72069c0d9c1a3f06a801a69069d019fb069ec1a66069901a63069d45c99e86899060edaa5abc506799ba4e6eb0be442f44a85b43b046f11c1bc818fe5c1928060e048819f542013306894036e60815e33bb0733e02a50763e17b47b71316b61336ba001a63067e01a61364068f01a60069e01a7c069981a7d069c84ec4f018fe6e659416f6770678d1b9bc018fc541926064945fc18386a66ac00532150418350ff068881a2e068bc5a823b320306895ad0a800069ac1a715018365e00f72c0068f81a600698c1a6a069d41a70068ec19f569b8d32019f03fb060d56fda945b01a2c068b7b710c241fec43090403719141db6ec4b0463ab067fc0067c01a65068f41a70069a81a75068ec1a3916766f066ece060c19f8c5d90281061adaf7b6ea5241067a4fd049c2c49b36a7b12c15a27ab0019a3069941a66338068c01a34069b01a70068e81a71068dc1a35067b04bc4c018f26ba28816366b066dd189b9018f02418fa063e42bea772d2810ad00da9450402a6118100da84104316c0aded8fc4b044ec4f40068bccc81a2a068b81a6a068d01a6b067981a3d069801a66101826067c5c8c4a44a818ec6b4ba94109044f199019b043b6bd063a42063cc18f26ac0f31f307d6a15e817f13a07f13b001a3e069902060919c84ed98ccb05f5aa5a805f800699ccbc1a27069a01a31068e01a36068b81a2c0698c1a3d068ac19e332e068f84e998819ae4396bb0639c19fa06084182816a7f8126127063a41b0580032d95c113a00c654305fc9ca0f00cb5470419fe00753120439c2841936060ed566f13836a404ec3ec4bcc062ec3d85d043c2a1482011594b102c107a001a3c068d8ca01a20069841a2a068bc4cd8ec19a74326b40638058dfc4c92d9710ec17c5d018e9001a2f066e81a250688c4b42a148601fc65219044e4212e12c07307d13c001a2e068dc1a3c068881a20edfb98a041f2e5bf12c156a139001a38068881a39067e019b4068a419fd067fc1a2f068d01a2e0689c4ad8cc197f7419eb7f27f9131edc9549044ac412f1237e4067c4192a6630ef12c23813a6fa0f60f7062e72d94ca410b4a8db65a059ec0067f819f9067ec19b00689c1a292fb068a819f3068c049d97e1067b81927066ec19b2066c50a98bdfb84ddbdc2e019e7067a05062b194f10ac107b0b4fec4209042e48dd5976bae5681066ec02f8067c01a30067e819ac068941a27068c81a31067dc19f50689819f4068b01a2312362b7ea13355bcc2d1ef419ea0648c19e836d36e18dcc19b7066b819ad4261253370ef0f0062c802614dc1123065d9085a8c18af0678819e37e00e21602179c361486015e73cd983886561a7d965a076bae6281066d80067d41a270669c1a21067c819f0066c819be065d589a1f659681262d96ec4b05989d8c02f0067a01a29067c819ed067bc19a4067ec19fd0689019fe068983ed88c026194c100d865405ecc19e0063e419ad0669019a33fcfec654905efc4a1ba02a4196c3f767906295ed8190ba419b800ed865043062b84adda359790ec100197e067dc19f10679819fe067d419f8067a419e7066a419a0065fcfe18bb2d948641652c41b0763ad96810b3532531d8eb95a07adbf12c16360fd00b9019bc0679819fd067b419f3 0x41b750087530042a614e01526146eda9609056a1aec1b687ab06da4006ba01bb712e12f47d06ed81b7f06de81a7053723700a985204700da98407b6a1da41da8e65b076a3b1ac1eda9659044896852b41b6c06d8419a7066b41b6b011cd1d41ae106e8c1baa12806ddc1b7806dd41b7306db81b2a06e901bae0689818fc227069a54c08c01a93b03a4036e5841edb63290402d90c015b11270667b5009764005ed89fc3f43b46884e0025d51013aa0f20638dc9803fb1141226fe42109076db90ac1099f0fe03b0689394046c06c841b6e06d941b7b06db01b6f06e841ab80ff06de81b6a06e98ae402a590417b0068fd49818138839c3b402995041062b418ac06bb402e594c1063c1ec7290842412763a27ab12f06ca019f900db97204036a5d816b524187f7ec0dcba5805ccd7b03f29ed94e81065a5eb436a1c601223879321a05ebc036a5581a93b62b06576a4e81010f81b6006da81af306de01b3c06db0a060c1ddc49419ef068c93e7b6e95241edba649047063a4183d7a5653a42b05cb02e94c601634a53c42b057e4dbdb8d2d7fb299241d8eca5a04006dc01aeb06d941b3400db97405ce018ac37b00973230418e073ba42a041ab12fab93c42b07b6e9024162b3a25d94a902c1b95c42b04c6548281010ac1b6206d901a7906d9c1b2506cbc1ae206d981b2d06cac1b3106cc01b3c00da9800528c79c6f86fc02618cc100864300436a10e01067f53901aff0da87380418b514019081410ee319640a04187e061f42941abf47e305ec6f54b055d41aa262d13a3b0001b2206c841afc06cf81b3f06ccc1b3406ae41b3906bf46fc1afa062c418ab067e12fc5999dfb6d9024143d7ae06c0b043a33c061cae7190e8140ba44245065981ae1421650b047061e4025cc481001aff06bf41b2206cb81b3406ad01af843606bad0c44d01aa2627068f8ea81876061dd7f138528c1a30370069901ab7064a1c88ec418ba001b3806c881af706cb81afc06acc1b371b906bd018ab0629818a7141962dc6521904c6594281062a036e4c601061c81ab400fe01b3406bf81af806ca41b3306cbcfec1af306abc1b2806284ee9e1b506bc018a71ac1ad06f067b92d4f9d59c1ab306ac81ab6061c4eb1d061c818b54bc6fd00b7312076f990e81dbec97a0419a00db321807b27d52c1b3c942a0403f106ca01af606bdc1af106c88fd01aa806cb019e74ae42a1ae1a51a6068061e801d8c40106b9dec1af0db01886d97ea6b0765f98ec120908ef5253d06ab01aa9001aef06bb41af206aec19265f7d97e65b0403eb06bc4fb81af006bac1aa206c881af706b981afc7ab06b886a05fc6801881874067852a11ee5d0842410669420699c1aa42fe5393263b933000fa41afa3eb06c801aeb06ba41aee3ec06be41aa007e3f03764791a617d17e060061c819bf4a600975300418290659419e006587a98c424100a643004a06ad018ff57e069ac1ab50689f69f996c15bab7ca65a0418eb0da743804187500ca643055aee9f192c156b0ba6438040250c1812e6cba9309041a362652e3001ae306ae01aed069d01c81a2b37f97c654a04ebbd50842410ec97380558c03fb254137fe97f54b058d41a30068c803aa5cc1066b019b752c001aec06bb41acee41ab106aec1abc06ad81ae706bc41a24069b76dfb1ac1069d50bc3b190e013af3bb464c64210905ced90a81060b1addfcc36a5ce0106aa1dc519ea5ed92c1edb650905faa5ed95281432ca65409065ee9968100eb4eac1ae106b881ae706ac01aaf06aac1ab506ac41ae606a98eb81abc16813f160009643004193d060cc19a046700db7650418ab00dcb6105ecd3ddfe522e41612c606a80183706089fa4032e5d410c1a7e0705e458da5087150842414367e4001ae0069fdaa86b73c42b04ff82b9fd803a506a9c1aa506a8c1aa906ad01aba06afc1abe069f81aad064d82a4032d94c1060adb9df9c1adf981a216b80b90d9653805e90fec2d018300d97318058e0182eb65c42b0403a006a801aa306abc1a7e069e01a7906ad41aac13b7a9064c41827065d10ecfe802d951015bb00db654041a6a068861f6d96813f911b81b999b9bd763b2d6810b76f50a4fc421090579c2e1798006abc1aa6069cc1aa206ad1e8f2d908641) (cond (Nat.blt j 12) 0x41ca5071b81c70071cc1c69072a81c78071f888c1bbc070941cab071fc1ca00054215041c3b06fc818a307100a9605053ec9077329066f00259504106ea5da59c80255018100954040402590101069ed0c41be873600a940105e901a6e1ed6f0167061ea5ed90e810668419a852d763762067906ea90c8424163a7207f8001ca0564071a01c7b071c81c741f906ec81bfb072841c76071981c64071a81c69071d41c6306f06ce9884c8418f8070070ec8b41924701826062a46ec18f140d223064e1acd6f419b006231ce59068106f814b13c92d0369cca0100a650106e9cc4241060c01873065ed49c68729904241634edca50906e7295281a543109041bbb06f852bdce01be99504241739541a04053c071a81c3e070e01c3b070e41c3f5e9560065e8ff5398197706e8cdf4197d06ee0053a538071cc1c6f53b070f41c3c070f81c37070e81c3806fbc7b441760647fa2311418c1b2e5f52f506fcc1bf206cc01bf806fd81bb55714b36b106e89ac0a06af1bb97e19f9badcb41863067aa9ee55281732a61b041c2443b06cac1bae06ec0053706e8d4d41c66071c01c6c070e81c39070ec1c34070dc1c3506fb07a81c7153807194185fdc18e22f2346b018e9063c01ba6063d4193622e0053103047f5f06ca97c769cc424100a74300511803b6e54106fb01beb068cc1bf106fbc1a3206eb868fb6d842415691bf4ac4ab06fbdaa419a106de9aa0c9d9468106acc1b3a675d97e64b05c8c3ac3067801ba806ff01ba606fec18be7ab63b67a4f44fc014b41c64070ed4c01c3e070c81c2c070bc1c2d070ccc2ea6451a4601b235ea1ec67c5a62d4d16f43a8036a5cc10c1ba9065b42a5cca014b8065a41b7536f065bc1baa001c66070e14a81c2a071846fc1c3b06c8179cb9d6b963109046819e07a168877eb062d801cc40c1062f1396a210a042b41bed0feda28068b65c681cb97109052d01965068e13b40070a01c23070a41c3e070d018e306fe95f54f11fc4dd3c80070994881c22070e46d01c280709c1c2c070f81c301b706ee41b70070c81c3300da76504d7e3062b818e1064881bf8062d4c2be065c4197706e801ba672b06fc1cfb6995024157100edb6507b59502413f15772018f243e065a916fa067e860096506052b13901938cba950905a941a23068c1394c85d42c1064f32e5d4241001bfd06fe41c2a070d040c7881aef5b62b606ed4c86582c106dd59f5b98ef03e55c869c006eb81c2e070c81bf706ec81bb106ecc1b7467c670001c324f606fe81bfc06fd81c27070b41c33070a01bfb06fc41c2606bb16ccacc197f07406ef1706eed82818aa0076312041bec1be062d5edc18f60628854ef4eada876090419ee068e818a2421760b041a3ba87c64b056068bc18d4993a418a206b63c013d01c2d06fcc1bf106fd81c28070841ba806fb0197a5fe0689c1bbe068b81bbf52506f80306eac1bb152a1a0068a9b98e9419a3067859ed8efb6e502414a74a4001bfd0708018e742f06ceb2e550241013bc1ba4070906881bfb06ffc1be806ff81c2906b06ed01bb206ed83fb6a601069fc1ae25a92a9007321004b00a98710419fd0a97218041be1060b8be41baba96dc4b0509069fb710864142f560b97c42b0419f41640db9718069f6e4e810a30b52af0a5719320a042a1c4201001be14e306ff81bf306ef01be706f805d81b7806cbc9f9f06e9c1ba806eace00edca5040372a081063e81a72065a01ab557ca87db5b052e019e5a87c65b050edb5329055c04b819e2ec6fb5b07b1bf96c1a87b53b042ec1963fb5410907f950424132a5ad52c1302a60c60130187e067c8006ed01bb606ee52d81be406fc41baf06f981b6b061981865007531604193c0b87518042a1d4e01087542804021d4d01069ed2a5292a1f6dac1e54210904021cc481db6e54b0419ef061b6a2d90e81b7c643a0419e67ae83b742a076df952c1001af406f882a6146017e8008751204006e941b7e06ea01bbf260284060d41834068f834f644021d48817e5001aef06ef84d81bbd28b12f066d01b79004d01ba54a206bb81bbd1354a306ef01ba206e8002a195c100a9653041832 (cond (Nat.blt j 13) 0x1001d662a0001d650649c007590fec00758c1a61001d6212f001d610758c19b3001d60075891ec0074fc1d6106ad00074f81d600e7001d3d074fced80074f01d3e062e00074ec1d3d069c00074e81d3c37b001d39074ec1bbc001d38074e81d2d001d37074e4193f001d36074e1ea00074d41d37072cc0074d01d36069e00074cc1d350f8001d32074d01d20001d3bcb62109040074a8adc0074a4b940074a3d9084241001d26279001d25a6421090400748d8f000749cfb00074981aaf001d33075801d27074941d2b074a81d362e467e0e206fedb88f881a7e2a622867f22d22622377707290182f33c5b2001d28074c989c1d2a074981d24074ec1d35075801d2e074d0ae41c72072ec1d23074d81d615b3067f04bcf8456663f20e16f4069d0025d0d010c1ca20e80699c1a790e7069a01a61073ec1a6506cd93b1bed6cc1aa13f906a801845e9eb01936068f97a8991906942c10e40e56f7001d32074e01d23074841d26074f41d2b074801d31072e0ad81c6f5b03be082f81937073bc4941ca60c1c3f0b90b406cd01ca1060f839c1b287fd7aa5e8064d01a3c001d3743076f432001d23621074b41d24073f81d21073fc1d30074d81d3b073b41cee072901935067cc4a82f1bbc2885b4ef01a6f00cb94505980ddd257153e567065d99f139c1ce300965320402594881073d05f019610659c206f8518d1b019782ad065bc1973017f41cfb073f4ac01c69074b01d32072c81cf8065941877126532941b042dc5a05d41bf06b706ef8197866d2c19a2068d4396ba43a04196c0782be001d24074bc1d29073e01cfa07198ab41caf5a7068cd6fc1962061d0187952c2d4a58c681142470331676001cad073da16e90e8185ba63a0479818a9001cf30748ceabfb18c24156d00c6417054c81962534065b818e47e8065c5ecc0073f01d202a5073c1491de4372ea6012ad111a00258c1015313283a552f66d569001cf1074901cf2073f81cfd073fc1cea073bc1ced2a2074a41d2a072ec1c720648c3c55f02a83e0ea81a3d06f8daa99cc481aa96b43b0418ffa97b43b040258c1817733cab8abd0950e8ac030da9728045bc4881caf0738578c1afc017a81cf9073a01ce3073c81ce727d074903cc295ae01ac1badcb9521904e907340254c0812a56d90e810fa9528049bb2d904241a96fc4b041a3f068e81a60001cfd073c81cf827637ecb9510904c072e01926a96ec4b0490ea951806a56d0ec1001cbe073841ced072f01cf8271072ec1caa0718439cde5fb41930067f81a4014c40410c7141cb3a964109040072f81cbf073d41ce3068e485d50281068e892b542206afc0073a01cee072dc1cf3063b4388dd03072bc19ba063f1ea0192221ca54c681068d00073b01ce6072d41cb7072e81cbf0728c1c3a063ac3801c9a941ae86ad06af01a33622067001ce2072d01cb6070881c6b073941cb32818300e763a27362d066a02fc1baa671371067bc02ea548157a1f44019f520192714e88031904c1099494001ced7ad14197c7a2879532a040073801bfd072ec1cae36c1f0143882e8600eca4504842e068b9e981c1077f0ba6538040072c01cbd072f81ca9072b81cac0718c1bfa072e01cabb95ca4b0418270b6368067ec1ba166826f2703e63fb4f657b12c126a57b12c106dee56e90e8106ea1e803654ca01ea6fc4b041a1ddc80ea6538040072d41ca1070eded65ee90e81268dbaec4b040072941ca70ac33e067c41a213f10688e99710ec1016841cbb071f82a9c66f0075326041b7463b06d8f299486410d9652804d067e8e067e6997106c12ae36a001ca6072d41be8071d41c7c071e81cac071e41cab072d81ca077263006db019bc060b4037291410b3dc4310907b710424116b063aee57106c10095204040254c10100951040459994e902c1651a40b061e594a81067c9ca594681067bc19ed001c72 0x4007e9c1b3c001fa5078a8007e941f22001fa4078d0007e8c1fa507bdc007e881fa4077a4007df128c007de9509902c1001f7e06fa4007df41f7f077a8007df01f7e062dc007dd9085842c1001f300618c007ed61fb29a81001fb3065ac007e98192c001fa5338001fa406188007eb81f3f001fa2b9ca63a04007e82e7194e81001f7e068a0007df51b4007e889cc007e981c6d001fa507d84007e901ea6001f78b9ca32a04007ddae718ca81001f7f2f4001f7e072e8007df41a3f001f7c06edc007decac0007dea1e50ca81001f3e439641a04007dd81af8001f3e07a8c04ed96a530a04007cd90cc007cd4192f001f70879630a04007dba1e584281001f3007cd81bf0001f2f07ccd3e0007cb81f3307c94007cc89d8007cf98a4007b898a8007ce819b3001f37069d8007cd81bfc001f354e6001f347ff001e73078940079c803aa6101001e700eda988040079b8ea40079b59fc0079b01df0001e6b0eba988040079a41c36001f2b474001f2b062b4007c897c4007c851c0007ca3fb729a41001eabfedba6904007bf98a8007ca01ea85f1001f27073c804a4feda9690404a200da96304007bdc19e3011fc1ea107988007bf41ea05ea001efe079fffb6dda41001f21079f41ea1001f2007bdbf2e5da41001efefca976904007bf01bfd001ef037e001ef000cb95504007bac1838001eeefedc659040079c7fb6d9641001ee2437001e6eedba65904007b857a4007b80032594c1001ee9079a41e73001ee800b965704007b98da40463cba965904046132f001ebd00edc4304007aeffb729241001eb81aa001eb4060e4007add4f40078ed5dc007ab4032d91c1001eab00cb643040078d8d98007aa95b8007aa419fe001eb3078cc1e3e001eb207ab1590007ac418e8001eb05a9001eaf06afc042cfca964904042a06bf404295e3010a002a590c1001e28fedb54904007898cd40079fff2e55241001e71064c40079c01c70001e7c078f40079cff2d95241001e7e079e01a7d001e7d4ac01d9c025d4d0101d94ad40765066d007647f101d8c2a5d0e0101d844f007607f7001e617b9001e60075f00078fc1e29001e3e0658c0078f41dbd001e3d076d800799818a2001e65068c00077affb6d8a41001e6900b9623040078d4a840078d01cea001e3fcb9732904072c007632604072c1ad001e2f06eac072b06cbc0078ac1b77001e2b071f80076f3fb6d8641001e3a466001e34edc6419040078dc1e3106998007891590072026c01bfcfd80077f81aae001e2ccb97219040078c01e2acb96219040078a04c40077c41e28230001df0078998c40077bc1aa5001dee0074213040077b3f1908641001dea069e80077a41964001de8f654219040077f32e4c864101bac1c7c001dfafedca09040077e3fb718241001d7b474001df55e3001d796a9001ded00c9603040077d81d76075e40077d41def46d001df446b00dc7f2a5824100dbc19ed001d70fedb509040077a45e80077b41de706adc00779d0a40077981967001d6a2a5001de406eb00077a01de2067d800778478c0076e418ec001db406db80076fb2e54c241001da8076f4dbc00769c0150c041001d3ffedb209040076f41db7066fc0075fc1daf06abc0075fbe9908241001d7cf654209040074dffb6c4241001d3516f001db4076b81a2a001da66e9001d7a46a001d79076b04900075e3b2904241001d76076a1ae40075d41ca1001d74fc64109040075c81d7d0b1001d71fa64109040075bc1826001d6e131001d6d3230b5001d6c0064105040075a819f7001d694ae001d6812f001d6706ca800759c1d783ae))) (cond (Nat.blt j 16) (cond (Nat.blt j 15) 0x1011a4dec9d0a0a9078947d49d52dc1fa2069a5da4c8c1aaf2fc16407afc18752c282c07acc1e7187ec65a04688be819e4160bac643a041ee31cbb01e828d2cc1a77078f01b7906e9802e8c9810c6bc1ba0062c0ba254e982c10002ea49411bd00a9320041864012bce841b724ad00dc89b11812b9d809f41f7906981ae81b8dfc184e80f07ad8186c0e87318042822064c818f50a1a01b8943e7f24ab0bd06dc036a4ca011351c5e2ea710ec11a606a06df045f4654a40b044a3fb29024101ce89dd2a10e4de4de92981b6b131077f01dfd3fd2751282ea0b43d0b04dd04402ee0b8077f09d0036a26407a88f8cbb4036926343718186307dc01a376b1065601ead064a82860066152941a6a069c81dbc079887e0cf8cc41df806ddc41a0a95b64b072ea552413bc32616f3e33e2337001f6d068d1ab8188d989810d030618018ea541db932e06dd02948c50a41eaa0649c283d06387da95a041ff622d06a067bdccc1816dc1b723eb0b13e1335426065c8b8c484007dac1a326ac0604c1db77323762ff22c069067b81888bd2810c81a6526c2784f012d12c28b949d82881b660f817b33a7c507ce81f39073cc21331376b16a62fb067cc1e1abce841c68001d3f077c818e287ba63a041d8b84cd43b42b5ca58c681001f67068b9aa1c185ddb72e12907e3362e122b1283c1db336d36e228065067a9f36023a47c26b077c1f85c86582c1073b02a81c76131077d188418be06db1a84af8fc4c86902c13fe0fa219530a0429436e4860112701ca4490af0db4798cc11dd0a41a3c26326f0a91f81630c207cc5ecc1ce87b612d01ca0db0794cbc48c7dc58aa1ed0ec10a72ba2241210ed06fe51d49ac1b3b3391231b6201dac07d801a271c29832f0632c41b05ce84a81ce17b30a43b4010949ad38dc94da4bc81f2c1201f11e232c162067846f81b01b4efe1f710e810db65280458cf8019e40ea8528059fd88c1c380108499d2fdc84d94bb81f280fc2b41fe0fb0e746f26506cd4ccc3f48b46f8ca04f819bd2ba32606e6773bb1653e96763be066dc19e267e622070dc03321fd72036433f22606c9c7e07fc6f4c9c4f419bc46e420068cc8e88f41f39068801f0ff802e5d5c106d7cae0c91ec8bc0c9d9e47e41f273bf26c1683780c3e83e43ec1b01b333b90da952804eece94032f2291fa46b3fd068c01e73060a41a384d9c81dbe0a0999cc1dbd30de0007fdbb6ff2ac1001ff4edbfe6b04007fcbb6ff1ac1001ff0edbfa6b04007fb819bb00286d07fb41ff6017a8193000286807fac19e600286907fa95fc00a1b419ac00286807fa01f2900286ba97dc6b0400a1ac192800286a0a1a419a50028670a0f419e200283ccb9f65b04007f80187e001fbf06bf4007ef81f6e016eea5b6d6c1002835062c4007ee99fc007ee5bf800a0c9c98007edfb6fd52c1001fb537d001fb45e4016c4cf8007ec81e2600282cdc9e54b04007ebc1a26016b10c000a09ee5f292c100282b0a0941c3e002824369001ffcb65ca4b0400a086e57252c1001fff064c8007ff81973001ffd074a800a0881ffc074c0007ff372b90ec1001ff906be4007ff81ff8070e8007fdc1c3a001fef5e2015e4be40578a96db2b04007fad58c007faad8f10ac1015cea5b6c6c1001fedb92c61b04007f92d97106c1001ff406ef0007fce1ca506c1001fec07f9ae5b282c1001fea07f92e5b102c10159aa5ad42c101592a5ac82c10158aa5ac42c1001faa06798007eaa4c6982c1001fa72a7 0x11840096316047dc41ff43b00a64100418a8074e81aae066a801681e43f013100b2263fc2f62337ea5384ea06bf41c4907aac1b251e52bb2af32407fc8b9c7ad706fec622f2634b1070a436e1c2010072102048941aa40a91bd42537b7f61ed73c0d87108041aa81373ef1ad0a0801ae72ad32d5a542b3b407fb81da81bf1eb1f11f7150d656e98e81062881da106aa10dc07e55334e506be01b201e02b613507ff81ae55f33b0ecafc4b046dcfa18ca906c11601e70028cf0c1bf31b77e24263af1ff069f8fd0bb44881e671fe0694e216f08dd44c8acc6a0fa8a9d1c02c9cd818ee01f84e081bf21b93f32ec0a212107998bb53846f01ea1063b4c8c1ee90019d380fc8bac2844801e7c26c2ea2ec52e06bcdf80bf41ff906b80aa03cc3b86ec1a3c07cd828a306bec1f2a07a847e828f424edc1ea043b972a042e5c82011403a990c1070b4f802226079f0a881bbe06ff07f01bb7008d90d418ec00a972204006fa5ca990281079e018e923300fa8b901e49912e1ee0a806cc1f2e07c887c9f52606bac1af3079e4287b0c87318041ff006adc3941a330ea10b883dc1e732e02b46a91af07106fa41c81d01b2006fc41aff1fd1fc066841bb1fea6409041bad06f941be0337079d51905c12acee1cae4c68106cf8b903c95c01cfd012d0f98afc1d43d01e70694881ae72ec6cb2ff2602bd2be2e007fb41ab47b430866e0c9f039c3886bc7881be43a8068c01f2a063801aef6a63a263807bf81e750a0a83f47b83c43c028e8073f01ea956f1722e300ba722041b330638818e1063808b4cd4286f16c012c8be15c14801ae52ec641fba2ea24bf4a2cec4de41fa97b232b2b05a60733e42ba2bc2be3ef1ee075cc51fd06b069d83b194e0107ae41e7a6c3fb5ca01069c428b81ab00d8722041a715723620ff2a006995ef4edc186b6b01e9075e09d0ff404fc009321505406e2393bf2b94ad06b801fe606ab41a29092986a46f01af71bb07c8c287007ca4ea19fc1ef706fb019601e7013e8024c84c107f901aab4ab06af8b8d2076210804bd40258c9c1329631a04e9c196613006891ea0fb0dd4bb9598b881fb036f07dfc7901d693212a657c3e5329630a04ee4acca90183c7b137537006edcce89b83dc9dc9b41d3b00a9541064ca906c1101ae013287db92a045f81ef8069941bb816aa7db92a0480a2ac19273f4566064a49c81a39072e46f5a9004f006ec89cc3c86f89fc1b2c06322e3b42ae4a2076c0507bb06f09c47ae1eea4e8106eec9989d818ad00a95370402a54d414325ab065a0e845b51c8cbc04ec47e06ac4ae0507e98ec0aa09eddf81ef40da8728045dd5801bb10a2940254c801063fcba403203bb011e8eb0a95b0ba078d93a022f34e668bfc03ab2a56911b00927792b64e7060b03d88941fb2069e5066b141d38285f46cc182607b8c07782b54e6060ac3d51e01aab0e87328043a1c860117117a329074d401be4e3078e0ac06b1dd4ac818280f206ee41fae069d419f11d99c1bba074d02c05e45d02e94ca010b872180599c1bad0c192906a0f1069694e99028106ec48dc02ac06ed82901ba706a841b7b06ec08d803a227a4428a41cea52f88078cddc0ab4182306ed09f01fa9069c07a81927508fc287c7a04c287866007f061f7b1bd0ec1661ba5c43b054e590281074b08694c281bac632a04186000276a2a74b8078b11a8df09d4b0aa078987d89d81fa3069a88c48b57e858859419e6281b7c07b80282d07d07ad01b281a406e9041c5) (cond (Nat.blt j 17) 0x49c86e928803c180194207cd91bd0f48881ea410293a46732207b91cfd28471b90639407c190332132542836136033e0096544048e0cd1184ea1cf4884507a8818e30a4e0031f1d2941f7e46d37f47f3b84b7063f51808805081f334260caa0006147e46346107b805ec006033d33173a16f065f43b61ca017b37b42e20087834693b4063e4db1590c881b2136a1e14371f93bc46032a47143907cbcad53f4cf06f05d0ac45c8ae018bacba953904070642337a46947d1e607cb50f822f743507aed5888bcfec015b422468321115845d7f19442410160d94204663b307bb89f88a4fe0fc54fcfa90c836d9520101407bb4936c08780dd51e004d607bb08241f720c1cb53ae27d4683fcfc65409041ce716f00b45407ba864e02bc2af00cb745051ac7811a01ac697b67f1ac197db43a043b65ca0100f08ba042bf2e3174062aca8801402e5d1c117e22f36947000c1752ab2a32a600ba97204584af4018cf40189dc014b80010bd8018ac8014ac8010aa000c9b40089ac00a1ac183206cc8dbd6814c8de81b653a206033f079a11891851801eeb1ab22d0629d006db41e6207bccf2b016516007bb81aae67397c643a041e6533f18025cc9c106d841eba33f17a5eb82b731a041bf6a8b732a049a03a2eb25ca810ea0a3a41eec063bc1c3c06cec1c40060b14b0dd0df1a079895e8ce50f069489ca078f0286506cb10e8913a66d07980ce81ee006aa0aa81ee843b17813f2a02be36907b941b3f06d9c1eed008731404021d040126806b983a590e0100ed967041f7e009643404187c3bd4230f907b9d3f1099094fec1e3c3efed65109041baf3ec6a46aa070d41a37068bc1ce62a03a80a3886fc1fac068c41ba626c1f1335cad654a041d6d064dc01d5c8182436148cc41ebd52406cdd0d05f47fc1b3f07b941f7a328731a0418780a0f01b234674621f417f07aa019f607b8c292c060f0fd16f48f4326cba9c54b04ae01abb4f71310c006085484f32e43117a1fc064b50c91947c55bccf81eba06cd01b3c07b88446017d07a981ee10da947c8283a06c84ab84b8ae7fb1946414f500fd06ec7b4eb0056c7fe33b30cac1eb74fe06cc50b85dc7e41b3907afc192a07dd018a1061ccd98db81e3423c06ae8ed0fe8283706bf8edd08d0890cb146c1432ca1b0403190c8172407ac003f19141069b44c04a04b365bb16c1d9ec54a04292143c2fb1273e5b9ec54a045bc1ab0cad941a048c43ae5ca011e34ea068d0ef41a35068dbaebf1ac123b015853cc1b2632d4307f30b407a07fec181443707090ac07a0fe8614e981821107e11e821713603ac0f61600044c8bc1aae0b37c1c231e756042f3a50608031f776606acdfc90d8abcfe451721f6006321504fc0b808ac282a06bc4add3c4cdd6bc1b2432b07807fe4ef81ff84232fb065d01dac0a3e56d01aa76f2062b41ab3065dc19af065d404222fc0b127c0c22bf22a07ce9d441c211e53a31b62fb130079d41dcbe93c1fc01eb107447e2345b313d0a3e0fd8197316e001d94f53bc1b227ef1ea3c1b2a07ac003c8a93b8cd16b14f01b2132807507fd9fb90c8eec1ff5076bc2bdb06ffc78cfac8ac1aaa4202fa2eb42b0a09c1aee237341eaf1c1b291ef1e93a133213e2bf7fc3f62b31f376206abc8288cc99d2d41c2d (cond (Nat.blt j 18) 0x12fc0073213054e14c21f6d0a8123b23a53052e87b642a049ecee1f84007e0e20b00e30e65504243f4061b10d41aad0743b407ee14b54cce07084d0a61c64ab32d078fc547207fa41d6d07fa10b5ea4195bd8edc03b65d017bf0ed7318049e1cf6d0a81529235001e83881fb4310810c510669851bb3bf7bc3b3001e4908b3ff07ecd4b97ac1d34101fe4002f42a8380a3fe3c1f750b297b642a041d3e3b03267b94a5001d82ec2f82a083fc341aa507ec14ac642d06fe4507e006541304eb41ff62f9074c819a10097324046d5ed87d82a3197d0ec10758909c006e0ba0b726107d84988b8c1f6f469074b41cfc46e07ef58dc00b40b60710b9065dc1fab0cfdc806a80036e1c814a852252306dec1ff42600768c28330a0a01d2832333906a80cc8006b0b70b406e0b606f18194e953bd3e93e13d8ae49808b0dc1b9c36d0ca0187db43a04343b07507dea1f7192812a706fc91cc1aa407e981bb407df800670b006b4f423c07da08f4b981fa107e941fb607df403ea093d53ccad48f11c4bdca9419ef2be001a42c5ed9f3ef3bf1cd9c60c02e550412384752323b40702f737c436067b4c9cb8caeceb91d0a9c7981e7e32a3b0064b0c8c8b90bd39c1e7f23f2e60019c2a42bcfb5ed0026150412bb2e206e9194a1ed8f65b0403b31f62e04340018dd0a8652a5399ec0b89300b9755041a6707cfc9ec9e819e708e907f8ad939807c2902982a41a665d390b8043ea3f937a1e51e33ec3fb3a62bc2b547a42d4e5078c4aa4ca0c803061fcd3021bf078acc8c00a82f30649040648c00a70a07538c7e8dd52fd29418a80a2b50cc19240a2f828bf0a38000a30a607e07f701a633e1068e943744be4a4324190b0ae51a889cdc8bf4e906f0c808dce98aecbc41922a87b95b04be03b69c201063fc02a1c08132b221061e4b93fb65924136c421079dd2ccc076b08dc28a8063a90b81923079c828ba0a2ec05c1f0284efd2f0ae11fd0852a128c18402590441009642604aac1fbb4bd4bb0789c9fcbf8bd86062b43ca9f64b0431b42f8001f52e0ff41b67066dcc8c18f8001f2a7719281077f4bb818f7001e81cd0077f8187b077f470a28018fa063ed09828b20a2c428b30110710740760790723ddf8ec50c50c10b48ec8e50a90a10e5098bc10c86bcbcd0d09848fc8f4b9018f546e4664352ec23022b1e83211f727cfed960904aad2ec03b661014673fd0ed8738041ef5a87b64b0552a2077f418f01fd061ac1a32077e4187685dc64a04287a063d508028ac0a2ac28ad001a81b01b8b07307036f36e070d819d3a0994ab12c09b09ac9990ad0a88ccfe91ad1890c90910801ae62ea078941ba242c4e23ff1a94b70a1e4bb402d94941078850b41a7476c3272bd063b92d5dde94ed8ac1a87b62b0419f32ad063ad0e018710619801590097524040117009742404008ec4008fb004c198832a06af0607ce91cd184226b441c2c5f3077ec04818c1a0194507ce51c91808941ea71d2ace94293d081c2b4a223a067b0ffc7b418e8068bca0018819d1064101f3847143f22407a9864aa3a40a4f073243e107bf033f81a317f3ff46a46623716c074c828ee5f106eac1cb7081a2e1ef27407fb81a2b07f88ac8040198307cdd1c10f888c80668c18e6 0x1003084895e800c51094c48c1af800348c94010480b065e4010912006bc400c3fc1bad00237c0052c408d0c1bfe0054bc0060f972c0061d5940147381fe400510bb401032f20050ab2a00060ae07fa001c22418c01d18401d4d00194d401829c021d49010044210033f800242a0039c3a43b01e8ee9491b541ab3590a8fe832f72f9609d08f94a54861ed90e8127b3bc7e5003942883a944283f86530783b8141c36)))))

theorem ok : empty (outer blk 19 700 20 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_case2Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1.H2]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 19 700 20 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v19 : CC8.value h 19 = h 0 1 3 := CC8.value_turn h 0 1 3
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v308 : CC8.value h 308 = h 1 3 4 := CC8.value_turn h 1 3 4
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1111 : CC8.value h 1111 = h 4 5 7 := CC8.value_turn h 4 5 7
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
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
        exists_eq_left, v308, v1111]
      cases h 4 5 7 <;> cases h 1 3 4 <;> decide
    · revert x14
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1111]
      cases h 4 5 7 <;> decide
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,false)],[(3038,false)],[(19,false),(18,false)],[(19,false)],[(292,false)],[(1111,false),(308,false)],[(1111,false)],[(308,true)]]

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
  (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x49848fc9987e48c88a80372e58100db96507b72592411faedb643904c1ea16d92c11ed130003e1b105007f87f48e029d90a96318043d990a85218044faa2e5d681ecba96904372ea201008c08f458c7b07f87f07e07dc8c87f7fa990e411b01b1edb97690402e6148100eba910432ea62010dba9880419c48848c4ba16e5d28185ba64a0616ea5281edb9549041afb2e98241ecba619041fa50a986c10094320042ea4ca01931a60b04c0875218047fe63209042fdd658ca810797c18019e5e98ca810630af0b97218046217430a04c007f07ec7982bd575b932a05fcbea97a072df992c10600a9008887887dc6f47a84f54852931b04021d49812e54a986c100b9522041932d7992c10a6fe64309041801a90975a64b048550c2810ea97280421c84201729631a0401eb1b11ec0ea9528054529631a05a614ae4c681cb9e63b0401f11b91e81b21e61ac009760304025d8cc10075431045d82945dc2e5d4a010ea97580402e5d48100b9754043fb2e201008542404372dd6010b95428050954a63b065d298ec1dcea95a072faa56810b974280437150a01427631a05085d82c1fe6310904ccb7e63b04372d4a0154c973a054adcc681731960b040178fea630907fa98c641ecba6390549d8c6810a30852108050858c2c10069468c6b05e05c44fc2d869c6c05c02984a45805844844a058b6e7a9ac11211621220fe06b00fdba40403f7290100edca10470fea9880403b2a4c1dbea98a07abf71a8100ca982042844f438c1f84cc1c9e005ec5e46886985dc5b859c6a059469c4d458c5985f44d84dc3dc3e03e44e04e43d83f83fc1f018c2b803b2a5c10bf0e113100dc965044eadd7192c10fdb75805906d1290bd079edca549042f83881ec2fc3901f401d0c8010b87528042e1d0a010b87328061d258ec10b743180438b6df992c10b852180403990d4120600dba91042ac1a82c21ea58e8100ca850042dc2803f7216010bd0a40bf0a50e1001e45bc4c85a84c04d0e00ba962045181c070b40740bb108005985905b44805c41dc4c84c05a04b84844883a43a81e4b00a974504bea94219061650ca81859632a07b7250e410aeb5c942a042d0013216a0700f20f4b8c975a041f02e150a01643c72ea5da410ba985804016613a13816112606b1651281670f412d0f50f60b60b70b80f70b50bd0be0fdcb7804b381a43ea196010e700a8761043907edba769044cb7543905100ba756041c8013e06413313113a12613f1600fe0ed1350ff0ee0ef0f00ae0630e20680fda858042d82fc3f6ea20100db963043f6a620100da967043b3b6990e41eda9769043b02150c601095431804d23b6a552410680ea0eb0fba95806ebf71a810ba64280400f80bf54a963a042dc18cc0048c4844a83d84bd40bd1301250ee0e900a9852042f42f82fc1f76e7b5ac10a40fdcb88053b85c64b0616a592810b2a85c64b043f6e16016c1883f72a201edb8769042ea5d601edca969042e1d4601759631a05d650c681b5ca94a07b58c4241a94d63b0400fa0f10ef0f80e4000003f042a83f43ec2e02f03f02ec3c82ac2b01b01b41b82b41ac1cc02618cc10730fdcb580403f6a0810a6eda8769042ea1d6010a875280402a1d48100a87540402ea6101ba8c64b041d82a10c601783f6e96010ba542807b6ea5a41edba869076eba62c1dbaec9b0552a18e810a9632807b261da410b54318043f726201b5c984a041c210a586c1984e63b07a610c241b5c974a0798c84241742961b042a1d0a01e9874390429d0c201527431a06e9f192c10b52108043ee9d601b5c842a06ebf72281edc84390400af0a80a60620b50b407307b0aa0b306306424a2cc65a6dc75e7c18000730710a70a50ae0b30610b407207a0a90b2062063064875964b07b6e58641009761305509d86c100543200421d4ca0100edb9507b661da41edb9639043f72ea010feda58043fb69e010feda880403b6e94100dba5204036e9c8100dba82072e9d4e41cba87690402a1d5810fa8758042a150a012ae97192c10a5431805d5258ec1854963b06eb25d6810fd985807b725da4100fdc9404007106806606f000009f0520694c03f72d010fdb98807b6e59241096431804026190c1db9ec6b07b7190e41ec6421906a3f71a810a864280401000002fc10032107040105004321004000000ff04000033c100432170400dc00986530400d84b2e5952410000003bc1000002f0401d950810075003261841005500325d84100838032e594100630032e58c100440fcb98769040000008f047000005f07b72e5a410041802e618410000001bc11402e5d841004140261d94100000007c1000000f040261d8c1 0x41ac6e41b87d47ac8c07b0c147b47bd4ae1c6810073103061c6582c100de8e8cd90dacdfcde4d8ce90e941accd88b01b0bd4bd9d787d003b2d5411a6cbe985a04af3fa61da41954e63b0715398ec1dcfe95a046f8037837233c3710600653250be2b71c680788037b36c37237d37737136337c2a133c33b3700632eb50a0f81fd315587b02e8c9df06406226f00ba8530616a6128127132200cba8404ad8acc4e850b85208047fc02e14881752960b04af06ec9c8ad9100dacccccbcdd8dc0da8cf0da49e8cc4cd0dd4cd4dd09a1c2e400b8750046b4372e160100ecb85072faa62810ed5c68592e22e32e42e50790b853180492878132233ff98c864136a1798ec1cb8e64b045a82e10c6011f11211f00eb1eedcfea8a04ab438c2ea5d20100da0ce4d90cf8cfccec9b8c9ccf4ca0ca4c97fb2e5a4100fedc5046dc294e2f928f404b42904c521bc2a917a17c1e71a0243f48f84a44a098faa5d0e41a97e64b04aaf993f8ec1fe642190459e16590a811b0fe32109044eaa5f8cac113800ce8cd0cf8cc4990be4497b2e58e4116f1c3a89b002ea5cc1086803e86a802fc2fa32333c2f633733133b330ecb9609045afb2e592412a9ecb961904aa8aacab0ab41841941a3b2e5da4107c1a017c06d85b732a045f03d85f8032832a2e43352f632632c2fd33623b2f40731ab0a716d0ef2a50ad2a72a82a92aa0ed0fb1a60740fc6da12a0f30c1c19083d403362f53342e332723a32532b2fc2f33293352f40720ee2a40a616c1aa1a5073644a5d650ca810fa0eb0f90ab2a52a62a72a8643c41b9700a8750043fa9d6010bd2e41ba0fc2742ba2b80ab22d0ac0dc87580616d0ca8185b742a072d398ec112ba5dcb4a04a9880da8758049bc6c321f992c10a74318076bfb2281da7e64b043f69d60100be8b940372dd010dc742806a1f2d2c14d41e6a74e63b071d398ec10da7428076bfb1e8100bb8bd0bc82dc2d02a038002bc2f82ef2ab2fc2bd2bb2ed2f32e42fd2f12b70b626c07426e26f270271ea97539042cc384398388a901b4372e0a0100b9822041b44a94c5d82c10b12ab0b31752ae69e0f9224102bd00bb0fa97280428934baa50c24113a0fd1200ff00ad4af4ba8ac02882a14c6017402a14901a87b64b0402e14cc1a8dcb7a0421d0c60116d743960b0402dd48810f41330a82108072d798ec1829631a044b802a92bc2ba2e02b12ea2be2a40a32390b00612c3a89c89f02807842b01d02ac2ea5ca0113ea50c241a94e63b043b44a83bc3c002a52bb069729431a0419c3b43a43ac02722e42b42ba2b62e32a42a227e2ab2b82a3541841883edb23523607d27616027923307b0a965a134dc9fe6b057589b82a43d003fb69010a56803faa5414e14a586c138026150410a9fea9549048804f82e5cca0112521d4a586c1fe975490479b6a3a5ec10da8528041bc6c01ec18c1e9d0ba9528054a50c681009d49c0aa83a43ac7f048c3bffa5d0e410f8cbe975a043e03e43ec02a32a92b227327227527a2b42a7288908948f88dc5f402a1950106823917007400a9752048e976878c68402af2a02a627726f06926212c26523b1671a623717a009d48f4ab89fca94abca849bca90aa8ac0a8c9b89d81a07f828c1988ebb7258241dc9ea6b0403b7254100edb91048f449c983b72586411fb1fc06dfea97690402e1d5011a300dcb860401950dc106b06cecb876904372e120100b98420478037210a017c4a803994d4100ea633072e7992c10b9431807faa50e4136e72a1a8113a1d27bb2e9da41cbae65b046b0416416a754a63b0436e9d6010018c5b98009a802ea14810dca85804032ea0c100dcba404023000feca60403fb2901cafec8a072a3992c1c84e63b045f0026a23b) (cond (Nat.blt j 3) 0x4fd42ac1d459c1e4ee01d8ef07f85990c45a0c9c264f849a44b44b84cc8d04d0046c42c47f47e4794733a343d4724650770c03fa99412f216442f3251ff2201b70770603b60a9705801d5094edca80fb01c41c8fcc1cc5b5d1361ae174173184141b81a81ac8fca1ab177172175010a91dd1f51f11c50ed0d91a90f11c118c1d8ed42a1b13f0744243b61633eb0700713f207216c42e701d44d541ad17328c9299398ec11fd17127e1fe0fec85804032e140170991da7dc94a04c006310307b2d8424100ba6130499419818818c8de9d6d92c11a216e16916c011c91b91a11d10b50b11cd0c90e8b06d3ac07f484d84f0ad89a0c9880c9ecb849f0ee4c2a6ec9754904046c430470466244e8190ac01f44e108c1ac3269289ab25f992c1274010d90b91c10a11bd0a50bd1a91910ac03f98d4112e07a1312b1429631a051262879632a04198e94b0643f41333fe3bbc97e32b041989848fc9c469bb250c241010c10a51911a91a10f91a508d0884c9c2a80633a2075204b0184fc44c4180e984c0ee04bcbb4706517b0dc97280418c22ab23d27123e27023c26e010f50d518919d1a11990f109d0990ec1cc1844c0a9818c03725d011631292ea2e81e20f4009743304361d0a013a712c37d6ce84021d09810dc985805a3ea37c1293f4ecb6439043e83ef2e7adac164498ba078403ad8cc1c94e63b044f89849e837250a0185dc94a043fb1ca0100ecb7505086582c10fed85804032dc88123fd8ea97a05cad0c68116f12818032e95410dcba78047d69d2d8ec11ed0ea7428046f04b0042b425424203dc1e002ea14011b9010b50a508cef10bd0b8fb8fa1088fb4600ecb930403b6e5c13a260037261810f314d90372612013671a90ed23b0640650f306626b36c0e826d1f40b80b90be1bf0bf010a5090ff8facfa10a8ff4fa4fc10a0cb8ffcf8d50f137a37b0e20e32790f03780ec23acb9ea6b043c403b2e5413ab2bf50bc45d86804e0eb8b9468c8f08f43725d6011e6260ec9743904032ea0011e6ec95439049883fb2a2011a800dc95404988b88987a98c424133254ca63a0469c6a0bbfb2a5da410dca9880772bf9ac1edca76907b729824123d54ca73a0725f98ec1731a60b042e5cc60100fc0fa8facfd0f94ed0ef0be8ed4ebc2f4d98d9c2b82bc9942e08982f8e804cc72ad008754104af85884c4494dec02ea5c412682282b40ae325232234236a97e63b0695398ec1237dcfea5a048c003ad3a93bf3ea3e43e53f02f43ab3ae3ef3af3e33b63ee0a80a923f12d0b51ff0b633e0b73603613623630f70b20a707d0a007c16b07f22807406727620ddc026151412a10ad37432b0a00ac985e63b042847a82889c89c49be96e1d28132e50025d51410610625ea1398ec11ab0fea85804b9458403e73a73e93b83e33bd3be2ed3a83e83bc0a10a22381260a00600761640af37aecb962904025d88c10a92a0182907a801d908010a96428061e590a812651a40b8721804998a1bb20600f80ea0ec4ef0ed8edcb98dece80ed4f84f88dbce8432a6160127a07907a2300fe0786029ccbc1b47e41b84f0dac2a0cc4cc828c7c42987c01d06f41d499499098801d084c1220321221872961b048842948420100a54240696e1ca81a5c974a04372e96010feca58045e72eb992c142a961a0612a58e810ba43180402e90881ca4e63b050ea582810dcb4280437290a010a2dcafe9b0436d0c201376fa61281cbae98b04ba02ea10a0100da0decea0da4ea8e90df8dc0df4d8cea41c0be1712522a587881c4be8bec02e615811e233a 0x15795b55af5a856807b0a00a20b807d0691f70a91c1b4ecff190c241cb6430907b190c2410db6428076a7b1ac10ae530015c96a55c15d158a5ed0ca81068b97c42b04eec4210907f1084241db4ec3b076a7b12c1067529069ed9fc4b04056c5ac5ad5ab56b5a25a05a156806d0720aa06f56106a4b92db06e2bd0087546072e50c24120e8c736ccba9749072ea50e416d697b642a05cb64ec3b07b0c84241015896916955e558d5e94c82b55d92a568c19802e50cc10640690665380614b0a87dc6b0418419ff2e5d24100b432004cef2ea152413390a3fec6439041ac1bbfad90e412c8a97db6b06a5eccac10eda98804365c8601edfcbaa0765fadac1071015ad4c8ea89a94ec3b04afec321904053357253256e56852f5215196d6c6421090436590a011ae00c64350508036a50a010a97218076a7adac1b97c32b0539ff0c84241fedb4390403f18d4197db42a07b67f1ac10ed975804056546a52452353a56053352552c56453b06e4ff5374f323c065edba54904cb41889d40261d4c11a73b1060edb97490402ea5dc1cb976490402e5d141b97c64b0436e6160100db982041d90c601cb9421904fb32e590e411f8cb64219053bbf1908641642c31b06a5ed92c10e2b97ec6b07b70c42410da9758043fae6201a94dc3b0403fb2d0185a942a07fb0c424100ba854048e88876bae62810eda758069f6d9281edbfc6b043fb662014a0d94ec3b0697650a81013ad3fd38d4913e0d4e24e04b24be4e43721680974318043f80325d1411f900a7541048c836e5d6014774b12b84b44b22baa5b642a052d529261f192c12e00fecba8042f0ae4ebc018c8541edb943904294183fb184241942c61b0404f74f94f84e64f34ec4bf4b74b44b64b84ed0f21e11bb1bf4314674aa0b81240b70f04a047e07dcb9fe6b041e41808a07b93ecb854904306b0e42b80a32b12241eb421dafcb8a050ecac47bcad10d81f8e9c4e560686804f34a24f54bb4f44ef4e94b33f94ea4b441d2250ed0790783691bb4630e80e946a1200ea1e40ee42d0b31ad1ae3644a61bd0e500ea94504b0f70f887ca64a041b4800a6433046c3b7290e4110b90cf81b0ba7a90842410ea2e797ca42a0404ec4ab4b44ee4ad4ed4a74e84e24ac0e61b447f00a6435043b419c4aba990c241503950903dc2a86b838d1cd0e86cd0f10f50f90fc6d10c4bc4bf8bcfb25d4e412f30a3013912c13a93a53a12f92f52a129c4c450baecba94905c1b14450f30e24210f40bf0e022a1af437eca954907b2a5ce41708bcf888c06ccae804bb4734e04ac4e54e64bd4a44a34a54ba47e4a13ea4b93801d0c4813691f50660691ab4330b80b943a0f00ba1b40be3fd0a317d17e334cb9ec6b042f06985c45c08fcd3640b8731804e428360369b7dc94a04dccdd3b25086414fa98c8241ec6320904ffe1f298e811210e2a5b942a04380490fb6a5318ec1202ea50a013e427b87a964a04047f4ae4664b34ad4b84b04784774ac4724b93bd4b7742c8fc43901dc5ec2c11810f82b02b50b82b86802bcfd48dc5c45c8ca05fd09cba42c4cf091662340db875804ce402e1d1010ebdb8fe6b04bd8fdc5a83f4f982d89badc98a0613298e813bd0b8eca8769042d88fc2d616a5d281012bd1dd0f91bd1f12992c52c12ad294ed51c11a85e02a8fa42f029cfb45cccd01b82a5550c945a45a8c8371ff9ac106e0a74374350a30a44250a51763fe1751782793f10ab1e106b1ac0680aaecb943904b00ecba507b2e9524107d33deca94390616e50a810ae0dc8528042ba1729928174ca63a07a99086410a7759642a04ab89e4ab4aac04634a546447f4a447947847243d0b007e0a016732816c3e63e7a8dc97a0402a1d8c11c1e8eec1845a50d01881c09908f4d947ab69ff9ac13341a2cb63209041bc047e47a47442d4a047f43f47343e077073074)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x17c5ed59eeb190a8101badad9ba9bd57eda91af4c06b5383802a5d8c1112dd6b92f86c96d0029d50c100ba7540406e46f16a06e76f31fb6b24b73419c853438ad8f1b60680085212046069634289065206d8b0a66721f571b1436a08601a8b742a06a2d90a810e453d5406ac6ee6ec6bf1f667b6e26ad6e36b44b20db9848041841932e5d824152d62e66c1ef7c01d90c0107f1af0a9742804365d0a01485ac032e5d411ab752980372e441009742204aa4032e51c13d1fd6b9692a36dd681a8db95a07b6dd0e4195b742a04025484810db921806e7190a81b9c742a054afb71d0e41fec630906a371d681754c63b0406ad6b65bc503f43f06c44f858001bf6645bb6b51ba47000cb641044e84e04f03ec4f86bc06706a85b96626b36a666e6a96af674005421304014c84c12f652000a532404bdbb6e94a4100853240539c2800372e98147707e2a90bd07a473cb97639072e5d0e41170859742a053b32dd086412347979c29550c0261d041019999f5a8d9d99a19e19f98d99e9989a9da8999daa41e48c9c5e5cb63109051b05ad4e5c0087645045b05b8d945bd900ec9650403b718c1171db7ec6b045ce976dd28185db74a04dfc6310906e5ff1ac1eb7fc6b050e455ae06800a874406a36dd281d8eb74a057f018c990490066c628a84b63b041805bd7cbb7ee628117176136d8e81019a99d50e05ad4bc798066766a669634139985c63b06e9718ec12d0d50b908024845a34c063165a6c3edc23bd8eb94a04062f3d15a05e984dc63a0525005fc62c66966063c62866366217766d62a62e62d63a6641377c7e32e5842415aa4321314fffcb97690588818d7c6617192c1b97c63b06e5318ec142b16d859732a0436e50a0185db94a06976e5281420fec9769045adccb186c13f016b26a36e5281572b84c63b076bb262815b9fedc76907b7f2e28184dc73a043b610a01017e836a10a010eda85806a1318ec10e10d843180488363b25281018c178d7bd7d44da96e5ce81216ad7a0025d0c41974c63b044e091771e60188d89d8856fd8c18c58957c57ae96e612813e73a727727b1ac13f456c4b3464a5b972a0696e5d2811eb46656f435a5b742a050d6dd318ec1ec631090406296286245e85f95fd5e75e31325ff5b75e90e733a5ce58d3e05b43a0edc963904f852911e0fb4f816c55956e8d990f4f88fa9184ef8cd983e72fd2c9b296d0ca81a5b842a044a0b9018f727992c1385a85bc6e6e1f252c11ae467daecb8a07b7184241db4e63b055ead0b186c1a5db42a0405fe5fd5f45ee5bd5f25acfedc969051b4ceced96bd1e56c8ed0f88dc0cb80261d1414a118fd5c86582c1843960b04ffa16e5ca812ae2a7db8e64b0521620179d6d57dd7b56dd694da86fcec154c8d52acdb7c942a051f036dc8601016ed3e57a57bd6cd6896d17d0bac3d02c4ef431d0c6010f13240b11ee00cb977043c4032dd1c10ad172d084241483c5684ea1691688ea8b0f620fa4fa0307f00ec643048b4e34bf405b55ad5ee5ae5e257c0ec0edc94210904b903b4bfa5f190a815710efe64210904eb45f0be44244d61ee50a81016a16c17a55dd6f4b803a4be9f4c6815b83b36fb262813aa1323a3b87c64b04e989d44f805e15a55a45745a25e657757837e3a057a53d2f7369879432a076e7992c146c5250cbc8e802a1c86011a23bc0e63405a95705a15b65bd57e5735745762b90e207f3a44a6567db9fe6b04b06427e3badbfec9a04a80ee05d805bf57d56d5b15b557f5b45ba5e057e5ad0e84e45be0600bd07d7c1f828028828c2902955d01b829c9f8df93b1e502a50c6010d943180440630a956a5f71ac11438018ced5f0650640b6d97ec6b04057a5b9 0x43f6e5e010ee53533fa7db94a04cb8af8432f3e3009642604cbdad4cf92a81d5c67ddbfec6a049fdfec00608018640608c186536d060e4183f060e818240a5243a0ca83b99ec7cb9620906e5b10ac10a7620807b7108641a76dc4b040060e5fb018307b53230f30ea4a206d5007f9060f418337eb060bc182b7fd060c818387fc060f81fb2e4c86410e10fd7b30a37680e33a6b96c43b0419819403fb6d41381abfae58e4132f3303313223b53212ff0e3387f01bc07f67ff73d060b1f99fddfe0182a060e0182d060ccd84182e060e44bd1b82814943e46982e00148408147b6a547c1a866f1aa6200ac5e422c17700dcb7604036e5c0153200d987504031d0cc130bec2eff2e592417e3009643704bdcbe02e03921da50ac10af37a525781d8842010b97b2e58864166522c13fb710e411f0876dc4b04188006081f94c95e9297658a816f65bb0ec16cbf40060a1fbdfd8cc5fa018297fd7b60608dfe10f81c07f42a1442012fc0e10e20e30e87763a3859641a0421d442014f32ee0064213044c81d0ca1b7611ff2dd9cf84e8c900da852047ac539de8f069fec621904aae5d718ac13ead8ec97a0407e67ed7b83287b94350675f56fe3a03ee520da7ec6b076bb2de811f41f301fc5fc1ff5ea9fddee02f418d4b09eddcc7cb718c86415f101fe9fd5fa9ea1ed1fbf261d0e4167d00874330549802e58cc1fcb963905db7fb258e41edb8439053a42a1d420133d1b4759210a041985fedb63905176a2e5a5db92a06e4b0c6c102976d928187db64a05d943b61d6011ae00bcdee1ef1f81de1f95efde91fa8bb92e05f802e584c1fcb961905ce2e5b0c6c1371006410306db18c68106c2b32b90096314065ad8c68132d00ec635076dbb0ec100b963506176d92812854ed4e1d24c6c14b30a7410804ba69d370ec14b601ef1bf8de2a36e5e8148688e8c98c07b47737ae7796fb742931b045b002e58541cb9310904024c40c100631010402e58dc191b630a04073f7a97b277176b7a67ac00cba8505cc5cd5d9b6e3b1ac12f9cb87639072e1d0e416f05ee6ef33716101dcdda9e81eb1de9d95e85db1e9deb5ce91e4f88a2743286a327556756ecba963904891cc32ea5864162e5a027d7602746ec36732b27173ed87ec6b06ea7f1ac185a742a04588dc0ddbb7ee9e8127f0ed742805d36d8e8101d89df9de1d8de8de91ddc9a5cd4b26a875942b049d5abc7ed156401cfdcf5e85d85dcddf1d81dd9d9caa9cbddc5a99e89dd41e11b9a00c96370718c84241c932109055d21da4cac1875932b072e58c2416f25ea00db98404bd8b9098802e5914123f0a64318042bc7bf2e1d924100a6541048590c2815ac2320a7621807fb2592410e653c11a82ea1d9241876a94b054cc7a8077077176576b766729c987649050f53f32a1d92414630a87518044b9d6588681263b96c32b069db70ec1edc320904072672873473873673d76872f72772476973c6f67637c025d50c1009875704026151c1984210904dea5d084241009752304026149c142ecb9752904014c844100c763304d00cb633043d44b01d1785b914cc02d90d411ed5be31899b8bd8c842416361f86e00ae4fd4f64674e84fa0cfa4c244c418ce821960b04e5007392626f972e6e773472972d23d216f59f0ac10ac5b4025084c132012ecb9210907f2e5824143fb25824146585db92a043e807237337346e172e6f300c9633056d96d18b4321d0a0100cb87706e1718ec11256280db742804036e5d01dbfc97a046c94f63b04bccf00488201bfdbf48c9ca9addba5b95ba1ca5c99ca1c901d940eb9758048a4bf7b6e5824167e6b86bb537009860304bb98b16a9ae0c85d82c1567421860b051a158d69999c3c90dbb65d0e415fe229bad975a0436e10a0126600a52120436e88601212fda812f888c9d8688eb440660ee0bf2fa218430a056c86b8c942a0406bc56b218630a06e3190a810db82180406f36a66b76ec6b86a96aa6ac4ba5bc6a12f40e7139) (cond (Nat.blt j 7) 0x4db8db0eb8e9d4990c2811bb44532d425eda864906e53b0ec11cea6e1b0cac10018f30648018ea0648418eb0649818fd062e418ed3f348fc418bc00a76540470eb37b0eca86dc4b06e5bf12c1062882a1886012b03be0ed8658061b6d0a810018f9063fc1924b95c42b0438a9f6e5681443b69c60100a8712040063fe1e548681719520a042a1c42010018bd062e818fb063c018f6062ec2190c6017c036a1c810eda8780436a1c601a86b42b072ea19241879431a04df4dac3fb61e0117f879621a04361886010b0d86ec4b04d800063bc18b6062cc18e3060faea1d524187a965a05abf2ea592410018a7062a418aa7f0063ac18bf061e418e60638018ab062c88e87896e02d17f178913eb3a86b47041f908e060e919d7817e4d6ad3e06e1364061c0de818a152f739061fc8ecef8ec8b0a53cf880062b018b8062a818ea062fc18e5062a418eb062f8f7a810eccec51985a4ec96fcec05e72e9d92416ab0018a6061d9fb418b6062a018e8062f418e30629c18bc063a4e95ac56d4300b964704ec0eb918c59853af5bc3603ad6a917601fac18e6062e818e7062ec18a6061d018ad06384029d48c13a26ae20f9d1c8183475a964a052c96e4186533d061a5d6a50a81061e4eb4ea81877ba9ec6b044edd76e528187db94a04d0f607338f400062e818b300b9643057b1099a804d00061f018a4061adf88187f062f818ab061ec18bd062c41879061d818b2061f418b83836a1960177a0a55b33bc3796a50d74318057b06c96a08a8192e58c824143b00643220418c2a45faa52d8ec15ad4205e667a3ad26613a3fb06a726324ba7ec6b06e9ff1ac13a987da94a043faea20137b0ea067edfba8a075fae52810fed758040061b8186f061dc18af062c0187e061a4186c060f818a83b90795a73b036d5e14bd1a74e60f873057d1ff64182f0646e169a9976d0c4ed41945d59ad6f95f9817fb6e1a413f908e98ab5f0018a9060f018a3061a3fb6e5a413a50673a626522e001865061e81873061ac18ac3b5061a818a00619818a1061a0183a0629c186c1fb5468c1d56f568c18163ac369060ad2e55e536a242d17166757a66b3b143660953a00cb987040372e1016e12a857b00dc98004e8018225e83a3a7dcb4a055dc327f3af00fec65048fcaa14e498cff8a9c6851bcaa53ac0060d018a1061ec186606180183aa7ec64a05f33437036c4e93793a13a00018a4061c81863061ac1862060f41832061fc187906190186017b4ba0ec72406d5b557b3a43610608d5c582d9e90945a56c8c1f334e4b163f57216528dedff4df003b6d941ed63209065d758ec10fed978043444880318c8c13e24e3060cd865b36632c37b37a001837061b0183c060f4183a061e41873061f81865061d81872060e0e9c186e060f8182c17513813913a0675af575499d0e8d0a08c9eecdf8cedff52ad5ac53ff16363963d1605aa5ac287b4720fa002e1d4810ef6b6274060cc8a818222b63a12bfb250e4153a4252a527f2774e000187a060d01869060e4183a060dc1876061c0187b061881873060d4e90186b060ec18291721351361370645ac5723d9c4e810948bdee12c438dbecdecce1fe95a002590c013fb13f5a80a87328047a001d4c901875963b052918c95944e568daa001d90d412c0190c80114efc39c9b0182b2227fa236379ec9fe6b054c89f7697992c126e0da52180400618c182a061c8186c367b87c63b04ecff18c8241141cbae7f1ac1155a007fb060a4186d376060fc182c061881868060b4186e12e0ae7e4483d02d03c8edc1ec485de51149acd8c3dca9d533300a764404cd0fa01822b87ec6b041bb6bfae2815640018277f7060ec1825061a4183e061901837372060a42a8e0ee7e00f03b332e12a 0x17f81616f3063e500f6060bcb5fd7f106b2beba876390419294f4061ec2cc186111dd9cec9d5cf92b419a50678d3064b41924062ac0190c0c1733060ce0add46817600019ea067fd4d01a20067ac19b9068941a26067e41a21067953cd4bdfb418f57e6064893d3f2d90e417e44734ba00db76505f84182f1f50e3060c5ca590681060c6d930c6c14f54fb0ea1ff0eda9780469d2bc00679019b3064a81a26066ad389fb8606d0ec0669819aa4fa0669018e9080067a019e30819b60bd1390e00019e2067e019f9067cc1a22066c419fe067a818eecba95490418ec4ea066dc18f9061f89e01833060b8186f38183508182a060ac2f16ec19b65b14a54630019e1067bc19af0609d2c11a91ad1a51b11b53e8197c0019ee067d419e60688019e0066f819f6066e819fb067c819250679c1a21067d019ae066fc1a039c290de82e115aa006310504b902d81c0ecc02d95141065b4197000ba656041970065c4aedc630904fccdf51ec19b0dbaec6b052fd3f1f91cf01ec025d4cc106686a56d8ec17610d875280418e27b3063bc9c1ee83b614a012394f0065c918e176a52810da9528051b9cfc0066b819ef067a419e6066d019a2067d419b3067a15f8ea05702ed294a062fc197ab95c64b04f901978064c1784f063b8bcc3734528431a0573b26a00019af066fc19b0067c819e5067b019ab065fc0190c48136a2b5612846065d819757b26fe7215be3018eb3e4238061c1cd018ba7ab0b70757380fa852805bf018e52366ffa87fe6b05bd0ba0f901831720060d8b85fd36df98ec172182b731a040066e419eb066ac19b2065e419ec066fc19e60678419a5067a95d5c064f4d941bd356a065ca952d8ec1333754b63b05ffd3a832950a010da5428040329d5810629c182013a064ecb817b002ea1c4106293b6550e413418bf18196c065a1e91e98036ea0010629c196c5b0064f908c196e6f6bb2568106094037255815cdf81821dbfec5a05988006390197900ba9510460a52002a6140100b985005da4036e1501a87c63b050213060880066801979066e019b4065e018be066e819b90659c19730a006506f0639418e40639819818ff65806099d563060f4a063f0192b221064f41ad777e065b4eb4ec0193f0658655318ec10a98528047063c003261d41987c63b076fb25681528731a049c97310904b0019a6066c01970065c41978066b12e819a1066c419b20668c196b06694196d064fc1e019c18bc4507fe5418be53b9876109041922064d018f6060d018f31f839dd4e901936064e1de98f819643a712406080aa8d92eb26168156e0ec9858052c9bb003fb25417f062ddbe985a0436d50a0154b983a06d5318ec154b973a060c6582c17ec732961b054ae0c68112ddb8e63b044d53b806418ae0c64a4001977066841930065f5eccbd818f94a300197c064ec19766e6752931b04cd06e07ad4a802d8c5011ed00197e06594193e065cc1979064f41970065f4193821ba08951894062a418e4062acc67328cccae0ad0e2f22f36a6063c1facad9aa81922b9631090549cbd019253310648daf836e14a0100a85220440fda528043b694a014a546f26b466370001926065c8196d064c8bdccd0bd8cc0dbc0065dc1969064f81965064dc196c064c41936064941971065d8ab036e60a013018a1062f002a61c410628402a5d5810a8753804187d00985210502317a82ac2a8cb9761904b94b999e418e37be2e92a90a95318042a550a01008542004ba0bc8b96e5718ec1cb9543904187c3632ed063c90e4ba8bb8bacbcc0064c818f906598196b064bc192a061c01961064941960429062e99cb96419050c87c818fb0064310054990c6810db972804025948810a96528061e594a810db952804e842a1c82010da872805ca59468167c76900da98404edaa5b70ec1516430a050adca544281b95c31b04006488192e0648418fa064d418e8063e4183f064e818f8064bd18c192c063d819320765218041bdcb425d486010a752180435d4860107521080401d484810628f2e5d524126075dcb4a04d8cfe86e848418e33ef6436e5c6016fa0630dba878056))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x11a41a3068ec3f5198ec41a6d4737e1067f2a36d92815e15e4069900081abe732001a7706ba01ab006aec1ae906af81ae406a8c6c01e818ae43d1b75ad5a70c1bc021d4881060a4193547c672001ae606ae41a75067b17c01aad06a8c1ae806af41aae06af01e018ac5ac1721b543b3fd42147c12f6661ae3419a7390f019a80669818b0065069a17ad107906f070071a8b752a050890c0691283fb19524117a297a951d8c681829541a05fdcfd158860e8547630a054858c2c1219540a06e7194a81422001ab3476b9c632a046420001aae06af01a7a069a81abb069f01aaa069d81aa306ac45b01a2e062846a81985e85c45b801d50cc143006d3f74753f1543760b041a2d578068b9f885950d12c438908d1c87b9c752a05fb4ff08650c281001a6506aa41ab7069dc1a7506ad81a7e06ae01aa5069c41aac0ff541a380683f1065dd63ed167068a41a2a1a5575068adefc187c57c16242b46c17e06491485d82c14300ed0f05cd190812b4500cb955045a44b60a54c681a8b542a05f9c05bb06ab419b706acc1aa0069c81a79069801aa406a9c1ab1069f81aa8069b018d19c18775773ec065c91162068910b03a43b1324036a5c410f93c1a323fb4a8630065c81970061eaa5ed8ec1574134068e01a347d6d11b45dc36e552010f216d44fb83e0036a5501529731a0448c3b13c84941a28fedc609051b88731c60b0443c006aad6cc1aa5068e01a7c069e01aa9069a81a71069901a7f069981a7606a81b13a067f1090384390186f56e12e068c81a2e634643c88068ad6b919c5e10fca13c13f30fa448044a15b14610f31220a97328043a119c1a2446b155371ce8130006aa01a7506a881a79068d41aa6069f01a67069b81a7d069858137067e4186c243f55ac4ac1a2f068acf98f841967190842f8384843c0ef6264242aa0688844280ff54dc63a07b7f2d681240069e41a64069ac1aa3068c84d019f642657d1c92000698c1a6a06a9019a8069dc1a71069e01a3d06a881a310eb62250ef41963065901962061b002e9d441132067d05c0fd81867169061901a2166f064ec1bcb00a9754042ec18ee13300da75404fe84d4036e55010f50f74764202a2421067ebb7ee56815770ed542805536d8e81001a62068a419a0069bc1a70068e8c169162065941a21538061902060f50993ccfc04067840069841a28069b01a79068e41a7b5a3069bc19652d4ed580183f53f16842f0e2161067ed5f8506a0d97528042a5d4a013e24fb0097522042944d40069d41a6b068d41a64068c01a771019601d4dd4f02f8fc11b4ceea1fb1ac1060c03aa14a01001a650688419780698c1a61069a15f01a32069c819f9530060f0193e064f44060e0be83e14d14e54dceb4032e5cc1139361523b64c63b054d01fc196742756f3fc12f062a119c182c7bb061f50b83e9ee43dd0c83e40068b01a36068c01a2e068dc1a60068f81975069c01a710699419fe069ac1a64068bc2e04dc1c55d490678c18001d509c10628818ae32a0601c1939067d41854b0cf8cccf881838061ed890196e1a106b065b419e3060c4196a0762fea8b631a06a2d8ca810f21215330dca818044a93f4d981962a87c64b05dc5df20ad8c68177c77e061c00068a41a2f0689c1a31069a41a25069901a3e0688d5c81a39068f41a37067dc1a3013006a56e64187c32468c8d5098c6c1066ec1d94ca010af00654310419edd9754390725d50e410f952c26e2a526f066ec036e5d811212ae2aa0db7528054a590681754931b05ea019200fecb78049acb62d06086e9d50e41ba8543904369d4a010854108076bb25e81cb641090419b4269edfcb7a05d76d92810ed7528040067f32e950e4100cba7704d82eb29d681002c4187e0b0001a25067a81a2b060bc18e327b271001934067b81a30066f41a2a0689419f60688c1dc19b54ec 0x1065c58c802a5910100a984407b6ea524100d98410402a5d84106a8c1aa8069ec1d9634c064cc19bd068dc1a70062d9c06afe16e9d28100b97500419fe06880d841a2a498936eb992c16e7060cc3b5aa7299042416e3066c16ee9d318ec1edba6090558d086982c1743a60b076fb29e81129060bd48ee7290a81001b7d06ee41b6c06b8c1b7806ecc7b07bc192727c1ccc81a2f5fb7e2068b9efc1a666f306884a7e3001b7b06df01bb806dac1ae206ec81a7706a069bc196006aa07b8d66e1eb275005431404361486010d851080419240054102041922277a95c64b04cb01a295f57bc068a3a9904241fe6410906e72992817ba001baa531d8ec64a061771928178006dfc1b7806ea41bac06ec41bb206e8c1b7106db41b3f0e906ec01b6b06e981b6f06dc09a49a01b2052b2350054312041a7b069e969d4c5f0b542206d901800310c40106cfd9cc19900042103050c01ae60db6328041a606a63692326a7fec41090429b657b12c106ad47a43654c60106c957d870ba0ba6328042c40298c4c1dbfca6a042bbf28c42410646a7b95ca3b041872263065e418ef001b7f06de41b6b06e901aa90bc0bb06e8c1b6306d888f08ec1af3065b436e94a0107100ba955041a3b00a9522059c018eb061b81975001b6e06d9c1ba006df41b7006cf01b7206d801b3a06dec1b7506cb81b3f0b706e85ca94d15dc1b344b506af436e60e01832961b059893fdd58018c8441862961b048d08cc1aeb1ad4f6461062c03608420100a84240402a1890100d83240403618901159c018bb63f1ac13b80ac0ed851804186a859431a041af5063062069ac006cc81b6806ce81b6e06c841b2d06dcc1b720ab0aa06dd3718c4241987dc6b055a01b2522922806b819ad6dc3141aee06bab6a3b1ac1061941af17de0699c006d841b6f06cb41b2e06d901b366335b35ab068840365d101065d819bc72a062a81ab42280f623c001b6506cfc1afb06cb01b6806d881b3406db41a7206cf41b2706db88948901abc56406c841a01a7706bf53b81f4efdadcb24a07507f87ba63a0549c0361cd017343e3001b6206cc41b6a06dac1af806cf01b2a06cfc2841a6f06ce81b2406ca41b656f44fe56106bf91fc1aa722222106ae4ef1ad0c801b87d41afa4eb258c7282c117a06a8c1a33829431a05fcba8219060aa58681069c140764440fca98804032a59c106c679076077064bd3fd4b8181cb53d0bdc006c881b2a06d8c1b3e06bc41b2f06ccc1afd06ce41a6806d881b3806bfc1b640686314e400fc9650403f1d94153806bd52f47e47e01ab01636eb1e5ca8fc7b04d06900ca98005d8c3b2a620106563ca60a043fb2620100dca35058f002984041b94ca3b07fb2842414f3632ca1b05c80192d3af160001b2c06b901a3bfedca0904191ce403f2a541001b2106bb41a3806cc81a81ac1b2e06ccc1b3406b852d14a92b46dc18fc06ac036ea1601067ad6ac9c4eada883fae96013792e41419b56ee00d876304ea03629ed7fc6b04eb0eac006a9dbdd5e84e4006b9c1aec06bd01b2206bb52b9490183e2730c1aa65795bf75da94a057cc9f09ec006b941af906ba81b2606c801af206cac1ab91e31e2069e84f1294fc09e5890d84d80006be01b2406c881ab806bfc1af106b901841b2b06206c941afc06ca81ae95211e21e1069e4df19d0b801abe4a84ab13b4a43ef1ae3436e5d2013713fc1802ea154100ba857041aa8badb98a05fd03fae16017fa069a01aa22b85fb066a57f01a7e7fc278001af206bf01af906bac1b2406bfc1ab206bd81af806c941abe06b8d3ec1ab806ad06f06ec1a7337666e4a513547e3e945250182a00ba64606e1f29ac176f2802990dc174ba63a061ee99281060c0006bd81ae506bf81aff06af81af906bcc1afd06bc189c1ab8581aac06af5aa12c93d41ab2433068ec6d86d41a6d3706682b40eb8428041aad00c6313051f44b403190c41b97ca6b0579d1f3298c424100fca65057a17a97b003b10d41db5ec4b04036e94012836ea0a0100ba82207b6ff2ac1dbafc6b04036e088194ba63a0612e98e810fed828052dd1f4006ae81ab306bb01aac06a981ae706b84306bb41aab06af81a7a6764a04e306a810841a2946d) (cond (Nat.blt j 11) 0x41a380638c03fae9410ef1bb7e667c7e7b8ec94a04006f881c7d071f03aa61201d8ea94a041bf86a55bb67b001c6806efc1cb00608019f4062f81b31063816eae329d281001cb3072b41c7f072e01c76071c81c66071dc2a0637036f0709c1c2c128381afb073089dc186266c067e41bfe140071d81cac072dc1c75072c87bc1cab1ee071941c7e071cc1c710a706ca018b80ea12714dbcdb81c26070ac186133b00ba750050e8d07c2090aa0f406fa4a0b907506aa5b06ac61ee4ca81281aa906af41abb001cb3071cc1caf072a41cb4071c81c7b072a01c62071b82900150c88136b36a070881c27123241af606e2e406cec036e9dc100db977041b22062c9f98183b069a7b6d842415aa069d509038d9a0cd01b7a06ac0806a909889bc9d57a4707675a963a0419e10dcb728043b01be106ad1d6ea4e8106ad41aa072b931a040070e41ca67b4070fd095bac9b41b29b75c63b040070dc1bae072a0bcc1c25985e64b041bbd0ba8528041b7ea85e64b041bb90d00ec326752b61b041ba106c8c1ae1069bcca81afc06e067f40070c81c64071e05061b4685da64a0588c1a6f1d9e41a7306af1f001c7d071dc1c69072881c61070c1eac1c62070f01ba7071e01c76070f8ce8ce41bf1069d8acc1af30628dedcfd81af2070d98e81bfe733060b019b334b00eda850403b6e1414b6061a419757ea00db852061f6992817e61a06b8eda6109041bb00bb06ad01fcfddf8c1a6d943a60b041abf0628187f3dcae63b041ab406ba4c86982c1069cedf28ca816a5001c6d070fc1c78070c81c37071cc1c26070e1e84fb01ae82a906ba418797ad0ccc0cbc1be7069b01c2c7291c1ae606bfc2f83ac1b6ed85e64b043881aae3f1001c71071ac1c3d071d81c35071a81c6c070c01c6606dec1c3607090a9dc9c19a777906beccb8cb41be5060800372dc81b7dc64a041afab7ca64a059c81afb06ad819b1061e1f81ecc187706df5dedee5eedee81ba6001c6d070801c31070b1dec19a307098a8dc8c4d87e64b04036e1c0106be1aa81ab306a9cfa80071901c36071bc1c6a070a41c2e070f46981bfd7ac0db7318041abf061bc1bea27f6ff32632506ef5fe03f61d6010d8731804f00cba6105f1003f6e10106ba3b6e15241063d80070f41c270718c1c22071a01c6906fd81c3c070bc1aed065e58801be42796f93202ff06eddfc9aa01aab987e63b076e798ec106dec1b7006dbdeb87f01b791c3069fdd6e50a81068076001c2006fc81b69070e2df2a4e81364ca986c1065f216e4ca8106ae018ef7ab3f2001c3606fb81b3d7a63018819307aac87e63b04630a001c2c070cc1c25070f81c3906ff41c32070fc1b6306fb01c3606fe01c3406ff81ae3065bcbd8bd41bad26f5b852300ba8670402ea580113a0f175ba63a041b65062a1e941a7406ae41b641f106acb6fb2a2817a6069f6a1f98ec1065cc18a8dbfea8a06df2a528106cd3fb2a5a4100dca860418a7dbfec8a041924fea42190721fa92c1001bff070c41c2306fe01b36168070c81c300709c1c2573a06fc41beb070981c2c070841bf00a10645e92626e22e92e806e81eed6acad42881bb706bed2e17b4dc57ad7b1dec3614c6014250a8c6c1775067fc180028c40c1060cb2e98424112c134edca1090418ba0698c49148250b286c185ba63a051cbe98c42414fccb9fa6b07b27e9ac10c193836d368d7ec94a050f0dd97a4007095cb81c2606ecc1aa95fb7e2d8ecb7a043d5fb7b5fe9ac1edbfa6b051f91fc006ff01bf606fcc1be806fd41be0070801be14a85b553606cf9484036ea54106ec019ec87ba94a05d6ea5281062b0192f068dd6fae32a52815f35e71c57e60c032a5cc17ff31c8d6e5c9179c000ba9720418b14ee4624ed001bf306e9c1bf8fedb7690449d3ac3460062bc006fc81bf106e941bf606a955d41953a83a90fc49818aefca976904006e8fb2984241fca610904032984c1dbfecaa04481be1ee9f001bb006bd5cd819e07f4dca610904006fa41bb506fb81af306eb1bdc1be206ea01bed06eb41bae06df01be306ae47fde67f1fc2a62a506cf41ab8631 0x10a706efc1af413706ee41841bbc3f2065f8fd019a306f841b6f06ea40074e41d3a075d81d6b075f01d7b074ecacc1d7a074d41d62075c01ca0075c419253ec073b41cad6d9a81d22433432073a81cee073bc187c6b12a206a8c03298cc106c8867347320095431050a82e54c60100ca95506e729d681065e8197c001d3300943240469400758c1d74075ccaac1d6e071e01d21074c81d3a075c81d68074cc187c074b41b3c070846ac1c32063f4f901ce50729598802a55001062e656ea5281201c3b341cf807184bcc187200a974704f989ddc9cfa152e9ce81429731a041f729cc4241065dc3b29d201feca609040074e81d2a074901d69071bc1cf8074a41d65074fc1d31075a81d3e422421072e418b416c06ccc1bf81a2070a418f46fe0a50729d9a81c2463906cd81cf2067e04e9ca91001d29073dc1b27063f41c7c062c000758c1cf6074bc1d68074f01d27074a01c6d067f41ae5073e41cb7072e018b26687a20087422050a18c6810728d6b82841c80074d41d2c27d075801d24074941d64071a81cf3074e81cff06ed81966072d41cb6072dc1c774b906ed58fd8d01c2f0085422041b7c070d41c34664071dc18ab064b01bb20c19671c19680ffb9ca63a04196806e980074f41d61074881d2927a0719c1cf0072c81cb3072d01c74a54c63b041b26224dbeca5a06a5f18ec13b53b8009d81c630619c1d3d073b01d34073e01d32071c002a551c106580196116106dd01a01ab506deb6faa568106df0ec8193e54ca93a04ecc196206cb81ba006da00074d49c81ce8073ac2064b01b26070c41c6d001d29074801d390739c1cf8074b41d34073cc1d2f073e41cea073ac1baa064e8186e0638dc8c0361d101069a41ca70628819ed7e94ac627067982e81c31b8ca64a04032e1d4113a063fc589dd9cb01b7900ba74604774a963a045c41c3100dca7405d0a986c1d8eca7a041a2e6240fc068c76ffb1e81001cf6074bc1d2a072f528c2c418f8073801c7e0738d8a42e9d0a01064576001ce7073b41ceb074a01d22073d01cff072ec1d2e264074b41cec77033e7be3e53e4071f018b737e071fc1ca007284ec56d01c2806eb82070f419e2070f01878101bb1071cc2b00073e81d21073cc1d24073f81cba0749c9901ce6074b01c31073b098c1ceb074b56cd8995f91f8cf5ef418b637d071f8f90f8c1c7b6e06a63b0541c3d072a4036e950100dba8405da81ca33a0223072adac81b6d067e01ab3071c6e9f18ec1068801bad302a610a0128182f842c61b04636e9318ec1343690c601fec8769076bb21281001ce2074881cbc42a871a050a9cc681065f0197b001828073fc1d2039d801c3b070e00236072f81cac235073d01cff073f41bf906e815981c2f070ee61318ec100a842205cd436e90a01bac874a048edc876905ad81a780e606ab80072c81cb8072d81cea073e41ca6073cc1ced072fc1cf8072dcec0ebc1c6706fcc1b7957f73b06288da41c6a071ac1c6c37c095801b7a06df01c3e077001cb1073c81cec073a41bfc072dc1cb6072941cf6060801b6e57e06285aacdec3481bb10709419ae070d01c7f069bc196e070c5b802f803fb2941063e4506fdc0073c01cea072bc1cbc22d0728c1cf5073d81cb4073ac1cf4072d4187f3660719c1c276a93794c1c2b070a01be5070b81961065801c2f182072801862063b0196c070c8022b7fd073d01cf5072881cb4bac974a041c33065843fb2d6010fdb42804d941971070981966065a01c2e001ce5072dc1ceb073c01cf1073901cb0072a81c7e072bc1ce6073bd7a81c2331a960a041c25070a0e9ce981c3e061e5a8cdcdcbf6ebfa6c106cc4196edbae63b041c2242ba31a041bf60658c193d06dd85070a41b340658418e3181c77200073981ce0072b41caa072941bf0071e41ceb073b01cab073841cea072fc197967f060d4036ea1c106f8d1ed0bc19bf06ea0e1d7a8036e1101428731a041c250db4318041b2f0ba9848041bfc06fe41bff064c418bd064d01c71064ded325ce81001cb8072e81c720738c1ce5065c843018ea0f6ea5da4106fe418336a0069c03cc1832001c70072d81ce10728819700e6b8c974a0403b6e8c10609c1977)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x40078e41dec73800dd01a00078d81deaedb7609040077a3b6e90241001e2eedca309040078b10ec0078c01e2a6bb001e2aedc43090400789c18a9001deb064940077a81e26063f80077a4aa80077a3b28c4241001de6078859dc007795eb00077901821001de3077dde8c0077881a29001de132f001de0078852a80077941875001de4060d400778f29084241001dbd06b840076f0187c001dbb6a2001dba6a0001ded077c81dfd077901df8076f41dfc074881dfe076ac1df5076dc1dbc06499bb12d50b819a74b446e7b1075b01d6f141be6138072dc1cab078074e88d41c74073e36e3a9ac106dd419fd072d019310f0076901e01d3622f0eca63806d729928106df84a44940077a41dfa077e4cc41df8076e01de0076cccc01db90668d1a81d6b074adba01cb21850738c1cea073a552a5ce8107b754a93b072ea58241070f83c41b7f0fc0ee0f7001de5077c01dbc077d01db40779ccb418fe32c076d41dea076bc1df5426062981b018387adba9c63b041cad352b12ac1d63065f9ea1b8c3a0193e29ca47d41d312726f40612e3073ac1964fcba969058ec18b575b9c1c2a6e61be1c36e9d20106ded00ed0f842a931a058f03071d5f9dd36e4e81066b59b173b9001db6063e01dae076bc1c2652f06c814d54c1895ec94ff5fb192812c18f5280324076b0032e9d41074cdf881ae300c881daa076b41dec3fc061f01882fc2122061530072a40076e81deb077a41dbe076fc1d78322077941da4063cc1dea076a4c841db1076a81d7e53e4a24a1074e4fec187b0610be06d901aba064d0182d065d002ea59c11bd07288032ea441439074e9adc9981cf90be060a10f81c2b6965582b7064e18c1206ffc18ef1b3241c6c00a8741054b41d2e06dc050e20ed75dba4a0690b186c1535d7eca4a040076841da275a432a054a90c68106ed402f8075e81dbb075b81d7f07680bddae8025d0dc10709d89d4cc1d3c074e08f41af0065f01af17ae182c98e4029d088106afc2d8390e954a9cc6810b8066801c2b066948690c281bac942a05af402f11f700a7433042a42d019a285dba4a040075d81cad7f10a243c06ba18c5eb402e9d0c16a900dba740402eb075cd8941ce3774073900076a0bac1dae075841da7075b41db4075cc1d722ea527074c01d2c073901d6776706cc1acd5901cf00ec842a61b042d01a2d0dba848042b818b8cb87109041d310aa0b00ae0b60ac0ab001d69076901d76076bc1daa074f41da32e6075b8b9c1db0075bd48c1d2c074a01ce00758d19d1981cfe06ca41a7f063e419397633e0061801ca6067e819a127e0b5068f41cbe0aa072fc2addbf6bae12816aefeb8769041cea27d0af0aa062d2ebb212810a6001d75075ec1da6076801d72076acb881d6a074e4ef0183cba9c64b041f91891841cf967900c863304380036ea141072ec1841c67069f418f000ba842041b819f3001d76075941d7b075b41da6072ac1d66076941d34076841d60075d01da7075e90f90f41cf5063c0193073a3b767506dbc3841c60070d01ce31be508074b85d81bf70669c18bb084f0a941b71068d00076981d650758c1d64075e81d6c076941da4072a81d75076801d3f075e41d336741c1d2d17506fd819a64f906fd46e018eb268066a41b6a43d43c073d0192f3f6073dc1cf8073e46c819aa06fa05801abf0ef06ef865ed125d698ec1dbea97a043b19d8489de400768c1d62075801d77075a41da2076841d7d074c01d3c075841bf30668c1b6743a439073c4192c3f3073d01cf5073d832a5d60106ed01bbd0739c4800075801d7406efc1b6a06f068b839c0075bc1da0075fcadc1d3e075981d7a072901d3f062a01d7e074b41d75075cc1d39064a4fc01cf1072c59b81c37066b01c6906edc1ab0074981c6f00a54330402a50dc10c1b6267706fb81d31701bb306eb4197e066801bb706ee419a106ee01bbcb8ca95a041bbe06ecc1bea4f6 0x166907be805af6750028255a600287106ad800a08d9ec00a1bc28220a0a000a1b42821067c400a1c41ab800287006cf800a1c418e800286a07ff41ee000286807ff36dfa9ac100286d06bac00a1a8286057200286b569001ff7dbaec4b04007fd41aa40028610a0eee5b2d2c100283f0a0e6e5b292c1002837b95ca4b0405772b7015d81fa600283306c8400a0c99ac00a08e5d7192c100283b876ba4b04007ffe1d6e92c100283706398007ff01e3a001ffb875a64b04007fe4283207e8400a0b02826b96ca3b04056623c01596e9b18ec10028216e001588c98007ffc19e200282407ff9fbc007ff6e5710ec1001fed63e001fec076b400a0901ea8001fea07ea8007fddc80007fd81ab6001ffb07fd418b6001fff06290007fcee530c6c1001fbc642a31b04007ee81f37001fe05ba001fb807efc1f6a001fb707ef56c0007ef54f4007ed41e64001fe606ba8007fd21fb29a81001ff287dca6a04052787dba5a04007f861772d281001fe576ba94a04007ec1d6e99281001fae724001fe196ba93a0404fc07efe5ae94e81001fb7b9ca52a0404f7226013d818e9001fb30648804f4bac632a04007ec13fc007de01fafb9c432a04007ece5ae90a81001f7495a432a04007dc99690ca81001f7607ec99bc007ec41b66001f6e07ec019ec001f6d071f0007db86f8007eb61e58c681001f6b06cfc007da41faa6b7001fa96b8001f68263001f67077a0007d88c9d8c681001f6363d001f7900edca504007cbc1efd001aa9076dc04b67f0001f7007cb8007dbc1824001f6e06984007a801df0001e7f00da982040079f50d00079f10e80079ec1b7a001e7a074f8007da418ae001f69063c0007d8818ee001f61077b4007d810b4007bf41ea2001f691a6001f68077ec007be81ea0001f6300ba86204007bdc1e28001f6707bd81d2d001f66078c0007d94dc4007d901b68001f6347b077f4007d901ef1078f8007d8d1e41ee3001f62077fc007d841f60079e40477079c0047607aec047500ba9570404733ba001f2e06fa00471433011c01b2a001f29067ec0078ec1df0001f29075b8007cd019f2001ef507288007c9c032e5141001f22061940078d032a61201001f23edca64904007ae7b6e99241001f2407adc1eba001f2307bf5bdc007c89ebc043d63b001f2407be819e6001f257ae001f2407c8ded4007c8c021d90c1001eae2b8001ee607bd17b4007b97aa5d5241001ee37b6001ee2009754104007b80021d50c1001ebe06c90007af10c8007aec02995141001eb90086541040079fdc84007af9ed0007b97b7298e41001e7bedba63904007aedbdc007ae9dac007ae5ee0007b8c1e76078fc007b89ca0007b85bc003fc73b001eae13c001eaf7a600fe72e9d8e41001ebf073c4007b81cc8007ad019ef001e6bedba43904007ac41d6f00fc4193300fc32e9d0e41001eac060b0007ab01e6b00fb32e990e41001eae07aa0197b001ea7567001e78075c40079df29d50e41001e753f4001e73ca65439040079c401950cc1001dae0ba98280403bf325001e6a562001e69560001da917d00eec1db5001e6a43c001e3f071c80078f81df3001e7a078b41def001e7d079cd4b80079f01dee00ed036e94601001e3e0096512040079cc1e6dcb96319040078d41bf9001e3406db00078cc1972001e3206e900078c43190c601001e2f6f9001e2e078840078b55d40078b01933001e2b47d001e2a074d40078c94c80078a41e3e064c00078a01dfe001e27078d41930001e26ca642190400789261508641001dfeec63219040077f01965001ded27d) (cond (Nat.blt j 15) 0x4bc44c400680658cc94beca1a81ee1a77a3070945f82e8490025d080106af47c8c802143981a797a85690c0529068e81b6426c00190194c8c71a41be1ad07bcc407bb08d435702ec12d1640699002a58c41060006f06ac9a81ba2554bc6a86ec0eca643904032990c152c06dfc07c6d0af89f48d07cc2b42a09fc8f03a8ab4ae8bc9d0a0cc5ac5d45bc1d2607ce9317b1ad3b31e607eb828a30a37a0073101ae9078b7b6a50e41081f2007bb81ef007fd81f36076d48b86801ee507af8007d9c1f216e907c881f2c107f03945fc1ebd01c2310a52b70a0c101aa1e307eac5e06c48e4bbc5c81f371fe1681f02aa0e70aa2a6181ff707bb8361d460107bac1f23079801fe30c1efd07bfc1f200da9728047e43885f01eba0191ed2a70a26e906cfcb821f7192810172ea16d07cc81f2607fbc1f600f85218041f6000f8754045068e01b74217630a043f2a5f192c107b9c5e65e990a813f907ac8027b16e87fec4a041b260a32e823706cd80372994107b905d81ee3a97c42b040341d803b18cc12bf2a71e027a0b72211a11742621aa1ae56807307bd01c7b07af01ebe0c1e71089d02a88cc1b6b06cc85e01b290738c6a41ca707dec1f3607b84ba01ee0071f802c5cc6b41d0a988806fc2d8af898559c1ef307aec1ebd00a9750041e6f1a817f22716007c95d258c6812672691c1cf013b0e206acc8b4282822c00a74120468c02a505815b206ed81f311019e500a9210048658c2812ac068a05c41b22072f01cbd0041f906d2b716c1a623a56007bb04d85e498899001d8c401073a81aad2262201390bc0a0885f96b81bb207cb49f86dc2b81eb307ad46841efe271120225072e81cbb06c801a2606d883ac4840087d401fb1f51ee2e127e137079ec0258c4811320db6318043fc52c59c8d4036e9901066f05dc2b06d49f94aa4c6816819f112c0a826b07ab5d698ca813be06da41e610ae07907a2640b5077a81ffb2fd17707c9969c1bab00aec3848d47bc4b47d44c87849b49942d4ce82b44170077ec1aa50ccdc1fa706ff4ef402a5088100ae42fc1f6d1ed26b0b31bf2631f312f085b81ef406a901f6c13607bb41ee807c881f231e60b01a106aac19a80681e326837407bc4f802a01eff079e41fa40e1009a87c8ae04b86f89887942bc6801aaa0669c9e42fc2f88c8cdc2a87b02c81eec12a489d41a6e06ed57dc02ea51c106907c844fcce9a8c5ac2bc2e9d4a01007a4ad49c81e6f16317c07d904947b82a18c6011650ba8718042e48c08b83d571c617c07e07c07887ba95a046c0698187e1a42751f20f92019f187ba65a05dad4fd94e902c10a1219530a0401e22ae0fe26b079a04f05d41f3d4836e1c6013610b322a07ff4623d23b00c643004182f1a406f1a006ea4036e5c8126e6ae0f953900a9403041fc1e7a521940b05d8c01e12a80fd221077986f09941e6213616f07cdc7883f829d8c60113b3760e90f906cd019c3761068f419e607abc1e81e7707bc43d57b01ba464198ca88c02e98c6014e226400a9442621b9078fc4cc7e41db716c07cd09066a451227fb1873391bf0fb0fc1b213a4c1de507b803079d41eef079dc1f7d36312b3ac079941e6c00ba633049881ebc079dc1e78079e50941ea422b680444e01b302a30ec6318048fc6d81e3c1301f6076d05a41f311819a6b8c632a043f9fde1658c6810db85180428231b80f41f8076f4ccc3ad9ac1ea707ab81de44e41253a6078fc1e6606723d0ca9728041ea307a881ea03ff079f88954003f44dc5e85c41f20068 (cond (Nat.blt j 16) 0x1496a48f1522c60bd85dc1cf2689c88ac5e0194af0407fd81e670c1f736aa26f52a2ea13f2222ba06bf81d6523397ba64a04a2c1ca85b71312bd075c04e019a8070a85b003611ab23737822f00f0ab5a62390622b954bcc02590d811bf07d17444d945cd627507b988a08a49b889ddd5dd0182907e91eb4407dbc1fac341c340c186207bb458cb9c8bc6d01cbefca9549042996cc4b41c7d132065edcacdcca948060f5df000a848bc05c85c4f7720e8752804b5a223578ad4894d889addc8182607db0a0096422041b3a070c021d482017a822422273f148a86bfb2a58e41fca9639069930c6c15ac12636c071d8197401984d90db19068c2c117d529410a04033317d1a636b0043381cb941f498488cbc48f57dc27f576807e8c8d93c4acc286e00bec888333707c1fa18b905941ce0209801fe4078d428292b21b00a1b48fd99402a1448123c23410adc1e6a0c00b807a23e36f5e40a3f0032d1ff2302360f81ed2ae06aacaf44d8bfccb048c6801c6a0a3b01c6b2a3002d822e01610799c4060f81e07d81cbc23c071cd9a819ba0a2d419e62fe2e5064997883dc00c1dc7d4c94c8c9b49ac3acca588cbc421fd26c2b82ec13c1ee06188183d1f317326e072ec032226a3282f007608c909b03a98881c711f45711a624a060f0ad07b44dc6fdd002c81d48e4cb0bc0bb87cc7c8dc55364647f87f4a3232fe2e532426d26b63409fb41f6e1ec07dd48b84913a4bac6f83e0182d707ec4d83ec49ccd9d7c3906d85a01ab20e5002c82c4c889a81828071bcc8cbfcdc143711f2325086063d41f6407ddc1f62062002c0c84dbc7e4216f1bf072dcad09a84e07bc2877007e08c82a5486013222fd1263682642652ff2692fc07cfc1835060e0187d7c183c061c4ce802e50c4106cac19f60618000ac3202fb1263672fd265071a8be8dac7b55a85fc207cf4183675f0c6c8ab4016a1ba072c802a50cc112e2ab01006c1ea1eb2302b41352c1f3a14cc85c81da30ec6428041e2407384a8402a58cc17e97e3071947c062780750fa2a807cbc4fca643904d843b47070f41beb0f200298ac04c4707cd8c1f03650681e61e722c2a30a3a81ff507ce16c9f9d6a01c631bc1b81765b10f833f00ca6470403b299417ccf87a87f47ec7b03a83b01c3a0bf07cac3bc02990c411e1765d2812a22a897ba42a041f3606f94007f0a02aa12b66218188cf836e4ca0133022c079f46fc8941f3a7e010c9c28e35ab07d85cac1f673287647f91ff0fa1e700dca45043985a81f25ca64309040788a41e7a72c67807cf8ad0a9dfd80748a01e7924308c8dcad9dc1f3d2b32a67f5001e9c20232d227079e088028be07d881f3c7f406e803e800791b92e92e72e62e42ab1b2201f3b2b01a42300db8728047803ec8c48a8bec6d42e994a01521a40b048f41a79fec4309040329944116f128069cc1c00073065b8cc04c151b32e62cb8cb84b80af803b1914132a201f227fb0818fe1001a417e0a50d87218043cc4f88889c02805e402bd2252bf2fa066dc68c2a5886010a226600a9635043c06d402a50c4126c001a8aec88c1c282b922132912917906798bd849819b30db95180419bb2ad06489fa800693282730f407be4207bec1ca1 0x1003082b4282c0030a73c1db300307011dd80081bc98406df0a42c1b4420a44283c0a288182d060902edfcc9b0008ebc00c1a418f00030a97f70050c7bc01c1888dc018ccc018188fd8015c36f00506206bfc01018418e4003060074a800d02380021bd00407a0c80607d13382b1081a81ccddc28f51752327f60a1d0021c5c1dc909f41e62c101af91280a3d08f48c5f9028737f500220ce0011e0e0001d8519c0720770a3f8dd86b83c0222e762075f81ff6004501e4520c071686b46bc28fd2297e707ce428290a1bdfe9fc58f5f808e400cad000c52b7002557fc0601b570d620aa4ddcce48dc1e3a07e98029d488122833b0a1a4286a0052bb006070076e00181b80361d5010062e500a06e0a0b80241b52c80201b036150a0100606a0a5d801c19402950c410062720063e30061f70071bc0062280053230043230033710023b301e5c4a9a3271e42c9a81ce720da4cc0ab87bc18243640a2dc25ed072d41afe2aa2603be3bd3bc070c9d8c2961004a591e3281ce63681ee2723352ca889c443bc3bf17317100db7540552e98e81060e406935941261c99842aa2782a227f26e27a2621e00738cd947ac1ffa26520c8c8f12d450c5846f85b9e9c390282f0a0c023ad06ca43e17c89b49f80187b44848901b2401845412427d26c2601499036e152012a727527f2773202394b2eda7439046f01cbf32806bdcd8479c1ff626326110a2f22f00a2b49a49e89e4032a5d415ed16732e072dde885b0282a06c90282b1e90048103422fd27533e1690f43603b31e523633a07fec28ac2c1ff82672ee00f453343fc72e71b926c1710dca6480403298c810ca642804aa90e01cb923633a16a16527233c1bf3b11e10085426041d750a1bc2fee32996811e223706bf40247186ccbd81cea3212680a2c4216b072d859c1f793ae23b22f079c01ff400714632026726023426e23b36f2a80720076422048f84f72a5d0e41072b01ff106bac9ac5848d42d400cbfc018cf8018d88014ab4014d8c010ad000cad4008ae000af22c27a27322e22d07badb65636a4d6a820a0f07e4182e07fdc1fb177907ed41fb20619c186307b845b44fcaac2adcc44d44e01f740728c19c4cc00ae)))))

theorem ok : empty (outer blk 17 700 18 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_case3Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1.H3]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 17 700 18 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v19 : CC8.value h 19 = h 0 1 3 := CC8.value_turn h 0 1 3
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v308 : CC8.value h 308 = h 1 3 4 := CC8.value_turn h 1 3 4
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1111 : CC8.value h 1111 = h 4 5 7 := CC8.value_turn h 4 5 7
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2492 : CC8.value h 2492 = h 9 11 12 := CC8.value_turn h 9 11 12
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
        exists_eq_left, v308, v1111]
      cases h 4 5 7 <;> cases h 1 3 4 <;> decide
    · revert x14
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1111]
      cases h 4 5 7 <;> decide
    · revert x15
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v308]
      cases h 1 3 4 <;> decide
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,false)],[(3038,false)],[(19,false),(18,false)],[(19,false)],[(292,false)],[(1111,false),(308,false)],[(1111,false)],[(308,false)]]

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
  (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x11770b700fedb1043fae620100743150401d0854113300ea94307aa50424100eb94707ad0c42410dcb4380511330650cb74180616dd0e8185b742a0403b2dd41302f04b71d7992c10bd12f753962b041d40190c4c106e076fe63109042ec21484201752941b042e9d4a010dc7528069d798ec1dcfea7a0401e917d1ed1ac1a81af1b01a0704dc68c18418818c49419019448019819c1a01a401ec1ed1af1b61ab1a713d13817412220a120754960b04a34b31f0613904524c01ea1e61bb1bf17a1ad1b41a91a51eb13a00b985005317c13a1341330e50a500b8743061f72d281854960b044acf0fd087532804021d4d010b97538043e7aa5d52410f60ba9728042ea5ce01a95e64b05355ca590681879642a05ce590a8108721080421cc8601321540b0401b41681b81a91ae17717317a17bdc9fe6b045a8612114032e5041cb9e64b07727f92c116a20a2c5a03b0c0e734e3d0006bc58c6cc6a05c85b85d45d8598025d90c10fd1240fc75b943a0616e50e810dcb758072df992c1164fe641090403f99141fe642190438ff90c4241537642a042f0214c8601a97e43b04c9d906810b973280401a41a016e1a51340e716616717b1370f50780e10ef0f60f00db875805b75e35f12b0600e80610b5137139f643109044eaa1f992c1ea9f64b0617250e81dcfea8a043fb216010dc87580721f992c1005bc5b45d84f04f44e45cc5f04a82f45c45e8e12b12c0e40e512d0e60e70e80b40e307020706e2428fb72a1a4124500ca980076faa62811300fdb87804d060004fc4d05a85a05c45b85d85dc5b05d44942e04c04dc4e01ac03f729011251261270bf0be0e00e10e20ae00fdba40419c02ea188107bedca769043882b803b728410e2edb962907b6e586410fdcb88043f72d60100eca97041a8493b725da41502e1d06010b87528042e1d4e0100b87540418a1ea592810ed0b85318042a42ea616010750f7853962b043c7aa5086410f70c9432806d7250e81b5c942a06a5f992c10720b532180436a5d601643210905d4a586c10b5210804012a1330e713912112e0e90eaedb876906e1f29ac10fdb85807b7299241b8c975a06e329d681975a64b05db8ca97a07b72a5a41002f7b6ea1e4106e06a003d44b03b44ac4803f849c2ec3a84b43b82f02f41d81d41dc1e01e41942f81f01f41f81fc280b0fd9438042dbb6504241183f6e86014aeb2506810a90650ac00a875404021d51810ad0b40af0038c49019c3e43dc4804943b839839c3a44982d02d42d81bc2dc506e0700710720731947b6ebb26c1068ec98769041a4f6c2e102512ce3400e01210640f60f40fd1220f80ea0e61230b10eb0e30e40b20b306c0b40fda988041a81b01b41b81bfb6a552413d900db963041cc2b367f71a81dc9876907b71952415002a19501ba8c65b0402a1d8410fdba8807b6e9da410ba741805a71d6a592810aa0fda7580769f992c1002ec3c83c42cc2d3b6a5da410610620ba9438042ea5d6010ba9538076a7992c1531960b0428421d4c601759643a0400b20e90aa0e80a70bd0bb0e40780a90ea0ab07907a4d251559d06582c107a619703f6a160106deda8769042ea1d6010a87418041a01ac1b450fdba38043f6e9601060bac985a041bc0000003f041b82fc28028402ea6101edba969076eba62c10a964380661f992c106f002e42d01e82e02b42ac1a02882e81e41ec2bc1a41abb6e5da41edb960904025d80c1431760b042e5d0e01009754107b6e55241064875964b050c6582c100edb9507b661da410fdcba8043fb68e010feda58043fb69e010feda880403b6e94100dba3204036e948100dba7204036ea081bac943a06eb21d681cba7549072ea1da41edc87690402a1d5810a87538043f7216010a85438054c5d82c10b95318042a14c60118032614010fd985807b7254e4100fdc9404006706506e000009f053501a003f72d010fdb98807b6e59241859643a07190c4241e64310906617192c1dc9e64b043f72620100600000cf04010841c10061c010c414100414010c40c10000003fc100000bf04765431090400da00986530400d6432e5952410000003bc1000002f0401d95081005500325d84100838032e594100630032e58c100440fcb98769040000008f047000005f07b72e5a410041802e618410000001bc11402e5d841004140261d94100000007c1000000f040261d8c1 0x47207c01a0037033e36732437436536b2b733633733332f3753693763262be1702e32e43271e32bf2e022b1be602cd55d665f0610a975380402e5d4812fa0a648ac89f07a8b975a04288bec53271e51e7325879643a047a06a090690b873280696e1ce811e906100ca0cdcc9cda4db4bf4dbcdb8d90cbccc0d88892eb25d68107d2b72b616800987470610a582c12fd2bb2bc16a0ed32207c0ee1bb687b296dd0a810dcb858047b01848821d2582c11ed2af31b740a047ac4eb723992c1dcfe98a043dacf210a811e213413d13c13b00b5321058548a4033d32432332b3343322a436133a3633202f13380a01f80dca98804032a5cc11a92f100dca9604aa04e8ab7b725524100ca9530472402a5d4810752a62ad2ee22f1b82a01ea22612426407b1af26600ba83204bc899aa3250e81ca7e64b043fb2a20100cc8b98ba4a8436ea56012652af00bbccc0cd4cd0c9ccacbf8b90bd8bdcca4cd8b989f84c0a8ca90b9ca949fca9879879c4d150b72ec975e64b041802dc8ff6eba5ec127127223c1e02b1a5b943a04190188198b06c26913c1a106e13d00a5322040294c9010a53218046804ec02a0c9811f4cb7e63b0580a52108060adcc6811f20dcb8280478bb2e1da4100ca0c8cba4be8ba8bf0adcca4bc4ae42a89c89e5a13d2ba278087530804588aac780014c40416c7c1d46582c1ecb7549045d8906382b751a06a2dd0a810a734b16900c84ba8bf0b88afcaecb8cac0c88bccac89ac4d8acc9c4ad85d05d899c8e1d6590a8126423613b1b90875218048a08d07a54a590681a8b953a043f6e0a016e0ee54a81a8b952a0402e608810a83218060a59068113e0a821080402b72b62e72f02be2f52eb2a42e92a62a726523f2660772ac2fb6e9d241ba7c94b0402e9d0c11fb17f0fecba8076df992c1162a8b943a043f6dd6010fda838044f2a372de8127000af4b98ab09e8ad0ab49f08d48f09f43f6e9e0126322e1f81f60da7538043729d6010097535069f250e81731960b042e9cc60100af8ad4b88accaecae4b90894aaca94adc9c8ab0a849f4b8c4b05e49d08b02f88c48c89d48cc8b48b818c2fc3802881f46d85c47ac7b45c87b84fc6b46b03f6e0e011ae0fecb88043e01e018003aea4412d39853109049987d0021d4d810f90fb00b9532043c8372d4e01246dbea97a043f6dd20100b7541072d7992c112b12d0fb0fc203f8027f2a0279fea6549046988414c5902c100abc98cacc9d89f499848941fd0b97318043ccc5d902811a23002ac2602b02630ff1fa0f8532641b044a83d44ac3ca5e994e810ee00aa4ab8ab49dc8f47c09bc9c09b09a0d1f70a91fc1fd0e52601fe0fc38790c26312112307643280498079049216590a81486f849149d906811250b8126f432109065e990e81ea6f43b07fa990241ecba64904c85902c10ba63280402652642a21e527e2a323227726c23d2351f31b90fea988043c07b07cf6e7a9ac11ea0a000ea643076e7992c10b94328043b43b83bc3c32faa5e810a483b742a045b02e5d4a012420c842010f20f153b742a07d908424100642130432d4c60127fa9886412dd4e98ac1008d08d499ccadd06810dcb328072f990e810ee431610b044d7a9fd92c1fea6109041e8191d4a986c1064cbea75a04022426923a26026226b23c2651f926a23f23322b22c22823e1fb1fc1ba13400fdb84043f61d60100dcba6044e83d45bc5c45c8029d5041edba549044c402ea14011a000edca5040372e9010ab1ab746c06b06cc6b7b6e58e410f27c1801dc21d0ca01008743404021d090160032ea441ecba9690772bfa6c10a96318042a59060117f16531a960a0616a58a8185a963a041882a42d019402e9d4810ba7538072eb98ec1da5e64b07a5fd92c10a21b800ba312043694c6010a10dcb318054ea58a81cbe943a04293fa5042410f1614add068160372d4a01cbe975a0401e12222271f72261f91b61e51fb1f01e81e91b81700b97418045d05d5d06f1b8176170) (cond (Nat.blt j 3) 0x4eb8ebf6e7f9ac123f3af2b73b21e60ed0773b344fec93eb37b75b643a04ad031f42b52361f300b5312043f07c47a83ecae8be4ac84e83e803f04620fecb58046805c0c84cb83d036d4c60100db85404036e95013272b900fad0f50950c0ff8dc8021d4c812f427837032527017f0db8538045fc517ab85c94b05a318540a0436e0c601010a8fe079c5fc8a4c6d5028100ff50d0fd8e901f41a0dacda4da8042543242e3e24333f53fc3753e437c37d3e51b30aa22e3a33a10bf0780623ac0600e334da49b89c0da09a0d9819ccd080dc9728042b81906a95c64b043c420641003ea4300064215049c49c89cc9d09d49d803ec50a8524403e73eb42d07907a27027126f27327227400f98fa8db90b0fd7b25d52410a50b007707806a26eca975490436a5ca010da9738049a89b09b49b89bc03f04263f94223b63e83e93e13e53690b306c2e43b83b950ee89d45ecdc0888dd4dd8dc4dc81f8eb8cf8ebc6b4ce41c1000ec64707b10c4241141c41c89f05e85ec9f48c89ff90c8424127fa97c43b0725f90ec10610a701085088f8cfa9080fccff0ec0d8ceecefcec81e0da87f02b4e36f37036b36c3a83a93b333806a28198cccdc4af8ed0d2eb2ed16026f1a1b8c643a05e97c643a044fc2fc9e86dcafe6b0432990e01ea6421907a990424127227527300cf0eecef0fd4ea4fe4d90d94e84d8c7d4daccac80cba988048b05b000700a195c643a043fb2560100edcab8abcdf0ac403ae3f43ef3e63f33bd3a33f53b53b63ea3363a533d1ef33e36564c9402a5d0413a536333632f0dba98804dac1a00325d04136336406627533f1f034e94e985cf71f992c12fe341a8b803fb25e01c95e64b041a837254e0112932232323c204808f44ccae403aa51412b6ea4310904a882e1cc601a87c64b061f290e810b1dcae64b04b0a700f94ebcf98ee0f84e9cea0ee8dd4ddccc0cdcdec5a05a4dea990c424137733533027627736c2342a12360f827f0f61ec1ef148f47c8aac03a63a53263793782f636a5f192c106c00ca9820419c03aa2b12a81f10da7528047a69d7192c11e70feca78043fb2a7992c12ae00eecef0eb8edced0e94dd8df4df8dacef4db4c98cb5236e32c3251b726d26e1cabcc83b6ea52412b82692f73212e72760a9432807b25086412e136e2702e313b0622a31a61e80dc975804a907889fe16e50a8122722f1e427d00ec4dfcea0ed4ddcd94edcde0ed8dc0dd0d9cbfc1846c4c90c94da0c98890c80c84d2f52bf28dac18019842a026d26f27006806733d272369718ec6421907b190424122b22e0a600eb8d88df0ecce94dd4ed0d90d94c8cbf43c89fc02e60c811e9831960b04d9042e82e73352e6a87fe6b042d03ea0c60100ea4cf4eb4dc0be0be4bddb74cd4cdc03663ac36f36e37f3a83ad33c3ae37636d23a2b62ec33e33f2fd2ff32000dc986048c0bd8bf437250e012f41a62f92fa0600612f6db9ec6b048ec03b190c112b12c0780bb0bd209ce1ee50e812741bf0d1975c64b04c58cf4cb403680dc973806a3725e810e00a873180403313a23643600cb8758047f88e08e48e88ef6e3992c1225987c64b04c988ee96e10a8122100ecb85043fb262010dc98580617190e810aaec941090725f992c1236306981a81b48f803723693763383353313773393263782a02b63282e000ba97304ca0790b80b84cac7a47ac1d860c52fd1ed2ff3291ad262260 (cond (Nat.blt j 4) 0x13b6016e56cd6f56896fd69d5e15fd6816c84f14a559559d3913994bd5cd0a50b50bcd84fa44b3a98c4241431620b072e58824136d0a2439975a63b04f90a9ccf90c8f4a0fe942190403fa51412e33e542ea8b942a051f849bb2e9da413e575a943a069d790ec1434dbfea7a04057a5615b35b15ad5a757257b5745a62d3a05e11ad1f05e4a2f212f130cb9e65b04fb93982e550e013e527d2f42f52f90db54080402dd50c117a00db75404e836ffa5e81cbe953a07a57d92c1015c56a94e15c95fd1cc0399514100cb875072e3996c1b85c64b044d03fb2ce01138dbfec7a04eb0371d4e01b8c753a046c8036e0d010db832806cf1d0a81328541a0436cc8601015b55ed5f14a95e92f55c15c55905a43b82e44f0aecaac03fb2d0112537706d48fa13a93808a82952c0ed53f90cca4fb464465272ea582414bd0a80dba838042a5d060122400a9832053932e5d52413aa0b613fb8c953a048dc3905a84c03cc36e5ca01164014852d15c54ed4e5906811a00ba98380528c2811e82c51ec4e8cac42300a1eca9549042ea5d2014bc0158fb7295241439b8ca53a054e990681013e14ed4a94f95912ad4fd5a95a54ade4fbb96ca4b05e7c3c83c4590184906d47906c071228435edca409050c802a500c10db8718060c6502c1879631a044b58c6902c1b8ca63a0404fa4ef53252253553b526529560653c83a42e55cb942190537c1802a594e010a96308042a58ca012a80063101051c72e58424187a965a04021d50c1875942b0436ea1e01cba8549052fae1710ec1853942b0436e14a0107532180614a586c12ac07521080404e84bd5204ef52e5294f052f523120632e59024100b9645052fae5bb12c1b943109042cc49a1d650ec13a6b96c43b06dd710ec1cb8764906e1f10ec13f037c2741a34a630fd82a5cc601782942e436dd4a01759632a049e0600dba95072ea592410dba85804ba8ddc0214c90127a32b010fd3e04b002ea588133b2a59241013c10f13e402a5d9412002a590c11273e5206e09012c52993b13a53d90e53b43a4d950b829d90e01537641a04db0a210fae5f29ac106d4a73b036c36e0a97328072ea5da41121dbfecaa07b2a5da411b037f3bd3bf75a643a0404ee4ef4e44ed33c06f3690aa3683ec3b2366b5c973a05280e8c5cc04a64eb4ec47b4ed4e14e74ad4ae4e217c33a0be31ce59068132f304883e1cc6013303b487fec6a04b0b30ea16100ec64504392e5f10ec126d06823d0a30a433b33d0e61303b5dc9e43b042a6d724ca810db521804047d4e24ac4b84be4e34a54724e44b70b50600613caf90b8cc50a42590ca011724303d307f291a4fe4ce49a08e070098737047f4c960e5906810f73263aa1b8329641a042a45dcbd91c88d11a0bb05b88d8edb9f43b04a8c02e4c8810e426d26e012ed2dd2c4ff92c0842232a64cdccd8cd06b91be96e5ce813780dcba58049fc04b84a24b44734b94ae47b4ba4ab4ad3fb182ac52fc4293275d63ef3722f63ee1b10dcb8380449e0e590a8108cc8cc47806ec627c2eb224236012d51c11fd2d92dd2a12c52ad2a8fe3b2e5924142536e1ad1ac1bd1bf0a748bc86d86dc6e132ea2f03ebecb954904bdf2e7a9ac12f70a42f92fa1be1ba0dcba88049dcb98bc48c47f000a012d0a2011e52c11c908110db953804f98f90f94047c4ae46c4a44a04ad4a94704774a307c068065006410304ff41941983e837190e01b9c643a07b718424106000dcb910530db98580510db93180663190e8143932312b06dec9310904decb976907b2e582410db97380436e5d2010db9758046f00325cd413ed3b60075316041aee57192c1087510807b25442410db951804046b47a46243b46e00db9840436e60e011b70fecb78041df2e1d8241b87c64b06e17186c1b75c64b05c0085310060e5d0681318740a04fdb2e5d02410db753804036e5d01010950e51991a90a50d0fe91850b51ad1b10fd9cb641090436d90e01dbfec6a042d6e5904241009643204ed89976ffb2681 0x41fc1d93e41dee58c424147f3294eb0770740db743804582df299281b7ea64a07298c4241682cfa98842412589189402a1d4816282740dba7580558ee9f18ec1edb8609043903e94c6182c1873962b04a92d721ce8101aedad5b85ad9a85a8869c02a1d8c1660307bdfeca610906df2a1281843a61b04574bdbb729824100a7603050c6982c16600b327b0199dab99e59e87a128e14e98ac15fb57b6ad7210e810fd37153a0b65335a72faeca96090579989805f66756762e30e41b6ba9c64b0436e1460185a961a05313962201a959b1aadac19e59c19c99c59a9ac5a9839d99184bb65a0085434052b839d9914b43a17fc3f91845da1d90c2410076416052ad4c9d86c10db532804e0a13e50f20a0009854505cca586c11e6842961b06d7210a8136252b0a7524b87c63b048cd5dc2a1cca01466626455998f00372a5410cdb46d2a17192c11a501a8fb2a1da412e50dca8580616a50e81018b59e58fd9819d11f025e8117bcb9d4fd8d4066f6721f61fe6ae5f192c1018a99e88dd790c911d8066f63667567a63466363b67463c6296796702681200b162e0fec64805293b18c4241b85c63b041fc3f88888983fadd6013a62374750ae62b4f40af5e60e542813d47410e9d7f5d643060432961b0512315be4702fe2be62c235019a59b98c19bd8f58b98d988d8d59d11c98a4e95a6d1cc2b18a13c82b579038fb6dd82415fadb7fe6b043c02dc2e00190c5410064211054dbf9884241063c73e62b04031d0c010fec43804522e530538742a054a661fd92c1dbf985a04062962a63e5f76673790e64664c03b1d0c11ba50c42415275fd2af088896bcbbd18406371be0a3859743a0402e5d0410188d8917c58f403a5d1c100ec9410403ae5c415201f45b05a9017e98f97e18cd89d7b58e57fd8810f17ccdbc543d0765f24bc0775ae0ad0a30a4451a0ae07cc9c16a16bd30c03b250c14fe5948549548c06315eb5f863763c5fe5fd6255f663d43b0745f05f14ba0755ac0ab3763c7c5698de0ca42c42842891990e8db402dd0d010b74328042e0fb048428c23895205bb6c05fb5f362f0073215053f000c84081b5c743a07f9084241266c73e42b04371cc6010189d8b57b18b17857ed7d17cd79cbfc29c1ed2a10f76dfa9ac107507837700ea94704999790aa898803b251c122b07710da72e5d4e411e357836a57f0730744380b732180444f3017b97b58857a189d7d58b16ed8b41955f00261d4013bd0f20fc4f20fa4e34f5018815b02e1486014f100b5324053aad7290e815be2612e70c19cd904df29f90ec126a33f07202eb725e81ba7c43b04496169cca81016c188874eb4a64b8016e9880ffc02dd09010b72108061ca586c153a0a87528050d138d1e53936ffb2281b5c872a051fc05b55e25f45ee5fa5f85ba5a85bb5b35ed5f91e707f40fe115ad5ae477495a41a0eac38003b2e5411751764632f000ecb83049ed3d4fc95895a1537a4664744ae4af22300edb870519d1ed4f4abf61f992c1467479dbfe98a04ab9100dc98404f8cf991bf2fa5ce813e700dba8405132d672eba62c1a7b943a04361cc601135873942b0696e50a8127f0a73218052c92c4b8005a65ea5b35a45bf5e95ab5e55ac5be3e90075413055f55f919ee590c2415385cfccafc4c4a80ca05990cd4cd4e4643743856f1a54393f443a2bc14fbe0add06810cc84a3233bc00b731204ee405ad5e457f5e05ba5a75a65a95e65745b916353657a43043556e4eb4ed3e43ec0db741804d9c36e50e011603be209711849c84c8ecbae65b053b4036e9d010ba531804cf928d3c94936ebfa6c13b33af4373b84a53b73ec))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x4025cc841c43210905be4cb024e37791af2bb60e8800609c182d32600a9645056b4bd807f1060bc1825060ac18307f906090183112abadb97a04b1c1c98b4c0a7432804d3af06c00963200445a96f3987640904c80cddd8ddf32e9d82417af37a4007fa060a5ffc182b768320a0448cea1abc389dd0953223fa8db93a0725cc824177fdaec97a0407bf7f77f506091f99fac18267e77ee06095fe8182006862300a743404029d51410da7418043f0e84e8daa02eddb7fb258241c98760904ea81d97fe0e594a810098321060e9d0a812a6ba8760904036a1d01daec98a05dc169832109048bcd2e0204e11dc025cc4c1cb9310906976e4e814e862077a766875962b04ba429d48601521640b0407e77ed7ac7f27f323800962170401d881010094213061da50ac101fb5fb9fa1f8a1da482c100621010401d841010096202061da486c100b9625072e48424101ee9f81e8de9c00c840011aecb93209060ca586c1832941b0402e58d412a7419630a04a94077f7a07b37bd07d0e5d0c424172933d0b701eb9ef1df5ef5ed9de9e95ec5dadbf9eedec1df82c02c41d8f07b00db982043fb6620136466007306457b0fc0630ef1682cdbcf427163266384fc4f8c290a8355b90fa4ba4ca567c71a400832150407b77ad77607736d2e500db976051741a60b0767b29e813407a67a977633e4242836a0c60100a8324052f5233632459b9dcec07a37ac77277a7ab7b17b276f7606f37b07a57737a60a50a606b0e6db7ec6b04ff41bcd944d42a5d0e012b723b1330720a00064311044dee5f18ec12ba13b541760b0560ee56d0a24fb0a32733360db98280402a580c1feca609076fb29e81ca74109042e9d0e016b03b52b52f5a8b743a065aa0c281008310104816d0082102041d20a5506813252f3532961b042a14ca010da832806a36e568101db9cd9dc4c981b01a9295988c85d82c12f100973220436e4ca0101de5dcdde1db5cd9ce5ce9db1d841b02a1d0e0106c06d4e606e23e597f50fecb9690418c02dd05410dcb738057941812a402e5c48100b973205ba8025d04414addaecb7a072e5042410da7438046b2e9d0424174a961a06a50c42410dcba78047c9d6ea528101cf5c99d89ca9ca5ce9d8dda5da01a9c79d4b70076412048ec66f82c700e9640056e44843d46901ed300b741304bc3b2d0424100cb9450406f173d7617207237246ab6ac6ad67b6ae6af01cd9bc1cf1bfc50f2e5d06416792be6aa2eb2f5341d4072072173f76073a7346fd0d35154ae5889801d040c11daac42992c06fe6ff733729b74310905aa0f1006ea73c7317270b87438053624edc760904801ce1ce5b9dcb5cddca9bd9be5be9cb8c0b87428042e5d0a016202b367f00cb97504f4752bfcb7410905a820e5d0a81186d4d91c01bcdbb1bd1b85cc5c9dc919f8a421760b059f83ecab99eb2e5c42414702ba832971b0581b101cb9cbdbb1ba1bbdbc1c8dcb5af5ca661d0424100876450401d0c44147a0064101047c48742961b0440dc7438059d19cf2e5d82416712a701b81b9dba3b1d08641c74310904689901b8436dd0a010dc7428045ffb1d0424101ae5be9aedbfdb9dba1ab9c81afdbd1bf9985bd5b81b853f93f44dd509d06c12ec1a413733a6b26b357c66e00a6545045d85b04d04950b4aa0ab10396df6e3996c11782a808543280402150501008542405a80aa4b8ee31d0e813291ee329968114707c1a10097412048942ea506013242253393b532f6ee3290e817006b56b46ee6e81381394a51ba4fd5ba56b5205b901aec7c14885c13ec05bf27207701ac99fdba1bc56b0add9dcd00876030406e36aa6e96a86b76af67d6e66b06ee0f61751746a227927d0793fe2af2bc1254ed1266a356c12763e13d13313407e 0x11f34bb061c55d9ee0ba9c2eb7ab4ef4383aecb96219049b87139ec9f64b0418a95ae00192c063e018f997ba43a06e5f292c1ca43109040063d018f5063f05d9cc55bc18e773e97ba64a04a2684b30d8741805bc89a5ced6af63b25e81283fb6160120036e14010018ff064b01927064b418f7063d8192e064881928063b81921062f018ef4b617072b7b31e6061e089caee1da502c17274ad4ab3ba261061e82c44ec2b438c19478c2e9d9601060d89c9b99f6da7a84b75e358394ffca06189cd559c18bf736ba5c64b04677b42826014b87ba64a05ba8326185ba63a04042a2350018fa061a06f54d4984eb840018ee062d0186700ba75004675a963a0443ab5320018f60619018b10638c18e4063ac18f70648c18e01b973d73e0e87538052d5bb8182d3a95301b9edba609046d9d6e9928133d1b1214ca506c1470b95ca4b072e550241feca409053b21fb29a81ca64109040062e818b22e273ea64210905cec0063dc18a5060e21daa52c1876ba4b072ea50241114880063c418f30639c18ed060d018a1062ec18b8063ca1da902c10720620a8076120060f0ee418610ae3793e54d483b6e90241875ba4b0436e1ce010a30a722d0690613be0a90018e7061f018ec062f418b1063b818e1062d818ed0638818e8186907fc3b9dcc69818380ed27b00dba700418630f30da8658072ea1824106b0a106f0ba8738057060e4298ef4b640062c818e9062e018e70638c18aa063a018ae062f41a41fc1b43dc78919ddb868418330e80e90754cd3bc009643704920ac473bf0f35c01d481012625640da873805ce594a810eb0f2060ec3c5ce548681772e5482410018e20638418b10638018a3062d823090eb0660f01bb46276717a060b038438818653dbac3a16cc18370ec0018b20638418e0062c018bf0628818bb062d41945009641704ecc3b8a1c3a459c2cc6e50f9181d945e0182a0bf0e0468237698ec8ec1d1687db93a04e0e5875b93b0418332e207b7a45b20018bd062b018bb061f818bc0629418b1061d871039859018419d9dc3ac6d90f5d885d418270bc0bd060b018602e129fcdb99e8c38c1832a5db94a04398df56b56b00250c8017a05af0018a3062e818a9062e0187a061cc18ae062d018a2062e5a29e0671b343843a73f172060902e42e81983f06f00250c441703850c8a5362ec2c3d843ac060a15a052bd187759432a042f9df4182d0660790018b7062a87e02ec2b10940061fc18a5062d018b0062d418b6062a818ab061cc1bd606c686bd0d9cec5b818200b50b6062141c82a1d46012b90da875805d64c86817793b10b9358b818280615a70700760710720730018b20628418b0061cc186b061dc18b1062981a92007630104025085412e30073204041a57e86a0cf1cd059dfe42b82bc01d4c0810a7531804df070a872180436a1ca01729531a042c32e54c2417ffa7db95a0400629418a1061ec18a61dd2c025d84c10076106061e58ca81872941b057f801c840810018620628018a1061845006310505500963100510094313040061f0187d061dc1871060fa1da442c136200b961504d802c646d8c281876931b0402e58dc10a100186806180183f060dc1830061d41838060f01871061d81877061ac186c060d05c01a01c81b82e59d4029d09016730680730743f43f6007650604ff45ddbe84b43fdda5842810a2688f5d6484281768210a0429c842011fc1e882a741a049ce1da50ec10dba8280436e1ca010076304041c0fdf2e58c2410701e6daecb8a061e594e817be28cf001d90101532640b0429d4ca01875963b049a5cad4e69761ca811e1db712c1b92c41b07b7104241001828060fc1820060841834060d5ebd3bc991fcdc994d002950901a5db92a0697719281b92c61b04ec80060e418347e97fc7fb060bc1835060e8183b060b81f58e07a05bc02e9d1c1ba43109044c98cd19802a50d812802ea5d812e47a11c2a4c8601) (cond (Nat.blt j 8) 0x419fc068d81a30068bd28128419ef062e41ec2942ada0660ce3e05bc06195654b94195ff01c018660e35aa07e5c2854e42dc4d40067d01a2e068bc19f6068a01a35067f019fb068d019e90688c1bc19ee062e01e82902a990655547fb00dcb6104c3be5ba6f123fb6e9a417ea4ff33000cba850402ea14810e62b185a742a06169d0e8100cba7504d857894c40067d019f3068cc1a32067b019fb067c9f9261d84241542761b059b04ca16e9928152d3a133733d001a29068a01a23067a01a24068b419bd065c018c1b88363078065eca8002e5d00153aa97dc6b053bbfb729a416c36a50a016ea06dca9f64b054e3b6ff2ac16370019e8067a419fc068989ac19735a73210019f4067a019e7067f819b5067881a21067bc1a2643f065d81a818a3062901981c019ba0765b3381bc1b80067f41a25067e419ed0659c19e5067e819e1067cc1a20066d019ee0679819e7066fc1a26066e418a306506f0754802e580c1fedb60905d76d928134195200b654506a76d968165690ade9d6d92c10eda758069f6d928156c436065b4184187a4624637af4e4060a029402dd51415ab00b97570402e5d4012bf474355e818241ed06330bc81883d21f6d92810750a8742805ea87db6b040067c019a5066fcb5aa0ed75380569080019b0067d019ef067b819a3066d419b6067a419bd25442d0659019a8065950c835a8064a968c19292e056600b9744055dc19610019ec064d019f1067b419a10679c19b3066d019bb4819634302b04c193d061c1c543b6a620140606694197875db43a044393b83b5d4a0157eedfcb7a040066fc19ec0679c19e8065f019af066b819b6066ac19a6066b419e2061acc34193e42b2ab38ffedb769041937064e0c8559419a056d3702b837157b2b9cb7420906165d0a81a9db75a042a550e010a95318055ad4e5d0a810db952804183d529741a0418aa7f10019b1066e419b3066ec197f0678c19b7066f819b8065c819a50669019ac066841861edbf64b07fb6e5a41064c8ffc9ff2d0c42410db4328049edfcbaa054b4fdc192efedb86904183afedc96905085089f9c1901970598d9f982d818f5603b6a1601638636063e21f6d0e815670ed875807b7f2e2810019b2066b01978065e7f2e58241cb9f64b0419263f30019b4065f419a9066a01975065d819a27bf709ae9d6d8ec1065a10fc192308ee17d1806384192b00197b066c81974065cc19a00669819a7065b94872d90c24106484e9c025d50c1009854706610c4241207c8676f0a84328043dea1ed92c1cb94309043e6a36e52810019770658c196b065a8197d06690197e065ec1972066a418f95320609818fd2622344f85e50dba64805d88fb4fb9ec9b89ce91bcce0ce5ecd0064f18881826064f4025d51411eb9754219050c8282a16d8ec13260dd9cc494c8186b0a87508043c84cc4f059818fa00197e065841977065d41971065e0196552c060808e88dc18f723c22e18db59d5fa72d884241a73b62b042062f83bd7fd4b84e46a818f71ab1ac001962065c055b8063e06070062b81c8369cc6010706bb17f0019734f62f632a2fa0d87328057cea36e5e8106500da852041b01b40065a01975065e8193c064ec196c064e81929065b81970065bd48dfdc192e1bd77873c5276323bf3e02b97a47a5cb6310904192e7ff23222466b0d7321804eb802950d0100d7434045cc8dbae64b0454e4a87b63b043883844b038c18ea13917fedc620906e4f18ac100196c062cc1932064cd681df0a941925ba7c64b04af81acaacef018e100193d0658c1930064c418fe00cba6105fd089c372e920185ba43a05900a431304acf2e8c42411e206b75dba3a075fb292810fed75804006594192f064ec1927064a0192206598193406491ed0fcb2e5cca412ea47f063e4a5f56b9063e25ed90e81d97ec4b05ea4021cc8810085326053e0365d4a0112e6b676d001920064e818a1064d018fb063b8689cf4025d0d017e41f700ba967055b044771ffb10c241dbaec4b0400648c18f4064b8192f064d4192a063ec18fc4b217d7387e0 (cond (Nat.blt j 9) 0x1536062896dc18fa066ddf89f9419b6001aab06ae01af006b841a7e06ba81ab006bbc1ab11050a4065d4ea0cc94a01a3f065b41aa3069c05fc2e41a2c77167c065b19e36fb26281068e06dc1a3f7a7069b0c69d0281066001aad06b8020a132f063a98ed7b85f01a02e4006ab01aa706b981aeb068b41abf06ad01aad06295eadbe8280cb948c19713a4524068ec1a7f06884d13c7656bb2c463a069a01a63066064801a207c1847881e0029d50c106100da75404188b9018c184006ad81ae906a901ae806af41aa9069dc1ae306ac41abc06aa81a7c762139574521068e1ab819a1066c9abc19fe069b0192307d065b8e841a7d138483a818201d9dd9f0ea8b752a05fe19f01e81a317c18fc067f026306b15636b0001aa606a801aba07b3290639401950c01061a95c9fb9ef194c842414fe7ef001aa533111ab0e001abd06adc1ab6065a0decdb4dcdfdc1a3a001aaf06a8c1aa2069ec1ae2069f41abc06b841a23069c01ab506aa9bc034fa068c5a9c197a066adaa01a650763240638018730b10b2069d81a751314883e9063a0c7f20da8538059d1fd59bc0069ec1aba06a841aa006b801abf069e41a6e06ad01abe06ac41aa806acc18710af0b04f8068bc18fa0054320041ccc8418bd069c818fb76b0097534041a263a93b74625ec33366766c829741a04ea98aea2dd4e8132a3607e6001aa8069ec1a7606ad41aba06aec1a6906abc1aa3069f01ab006aa93cc1a2a065cc19a4067c01bc1960373061b16841a6f069b84a84adcd019a163e005321104b0a8521804900ba87706a16d92c10b87ee1419ebc95310907b72582412b4a8dc95a04ab81a2b001aad069841a7b069b01a746247b6067f018347bb0639c583b942a059e99ec0067c81a7106a941a6c06aac1ab006a901a79069a81a724e90688019e6061895dc1977315210a041a63061a5dbc4819fdca5af819019353685fe068b0ff41a272818e406791086582c100a953205d6a50a810dba53805f8c688a98c6950281fec95490436e8c601bac953a040069881aa1069d81a6f6c192c33f4bf2a652e2a1066c9ef80068fc1a7d06a981a6d0679c1aa4069981a6768ba018a36b45b42f70688819fd068e5b701933066b42ea14e010628c192a33d4e9060d84d0bfccdc9dc1c09eb69fb1ac1068abfb184241fec6209042ecf3af1818f953a742a0654f18ac14e0061c5ccf6bb25681fec9749040068f81a65068f512bf061e89bd2d01922335063e81a3006588ca9d0681062a0f52a741a05d4b186c1bac743a0436e94a01ec7f64b045b76bb1d6810da5418040068bc1a73069b81a68066d41a72068d41a34068f01a220689c82b6061c448cbb81858889989c1a8968818f932c060954e92b019e3063c5dd401d4c9c10a97528055bc014c840100a732205ba76fb25e813fa0dba328044d819eb001a28069b01a340699819fb0699c1a2d068981a62066b81a6b068b01a61069801a2e068d41a2000c65450529019bb063a5a9c2ac2802a8194c0690681819bc0780ad4a952d14185cac967aba9c65b055e4ee028caf17b8fbc35bc5eb72250197f5419a03ec85a942a043e4ddcb9159d75f8001a60068901a68068841a62068f41a3e066a819f70698c1a29068c41a69068a89066065066e41d419fc063982a1299a92e729928175c9c56763b5302990c6d82c10a807b06037b742b60b0402dd80c147d066d02a018e14be5f15f32ee5f85620679419eb0f45664503720780019f2fedba4905b00ba940059001a3a068e019fc069801a2e068d41a61068a41a20067bc1a3b068841a220a0691e419b00a4062f418be0aa0754a54a67f2527067d19f02c087db06b2ea0608533e55e1064c0186a1819e11d2e819315ef53e13a3b24bc3ad25900dba970402ea5801fca96090550da94380419ad001a35068f01a24067dc1a29067a819fd 0x106de44b819ff4323bc5b206ba4192b06cb81b2d0af0ab6e04303818a8062a8406b8dfc018fb06b901aea0f8063f019e806c801868074067a99dc3b250e01942c61b041856b01a3d0a8065067d01a2e0aa7f9001b3206dc41b2506da81b3706da01b3806cfc1b7506cc01b6b06cd84ac19fc42f067d019300a822a33f0dca43804a00ca741043fc1b2942b0628c18a5064bdaec2a42a8edc1972065cc192606ca16b5bb0fa9bb4ee89a0784eec1afb7bd6f54f8653e41afd72300cb7450419425d0ca010b71a9a8db75a059bc1901ae90da8218043bc193fb42c61b041961a53b42b0419e6068d0197b1ab0f6061d418dbc836550e01001b2606cb41afb06d9c1b3c06cf81b2e06d841b6b0a10a21213af065a8196b067c90956c419ea06c80ffccfcf06ad8db0ec8980ecc1af320fd82ac76ed4f04f1788bdf0ec10fc41a323e80679018069dd4f18ac10f60d9531805f001b3206ce41b6806d901af806cec1b2a06cac1b3e0fe067bd08818fb301ab33af3b03ac0659c1afd3fc36914fcc46ea4ee6dc0e83bf0ae4ed0a86f823d07e07f5a10679ce994cd966c329741a041975061ccfc069428ae71d0e81061b83bc3c9badc74006ca01b2706cec1b2f0fb06be97c9f807acd841abe001b3306c841b6606bfc1b3506c981b3706d801af406c9c1b6506ce81b2e07b0fa201aaf23906bb036e61201063d802584041067a4ff0d8ce98196133607813313462a57c06acc19e106bdc6cc0261d041008754105f8c6d93982b0abdb89b801aea3687bb06adc30689c79002484081322001afb06ca01b3f06c801b3a06cd01b215a45a5075065a5dec6e03d15e01aaf1e6060c5ef4da8da0da4006c801afa06ce41b2706bfc1aed06cf83cce84193c33157706ab81af2642066ec19f50717e0001b3106bfc1afe06ccc1b3e06cbc1af706cf01afd06cc81aec0f23a0064eccc18541cc1aa806b901aae33a06f6a4072064f019e33f65a206bc81af10689cc3a451e98032e5dc1281a220af5721818be6bd4e04e11f8066d0e1773e13c1ae4a8b543a042ec032e5541db5e64b06d4f18ac16fa001af906be01aff06cc81ae60ec066f4fc01aec5b057c57506099ebb6e7996c1060a02d81abe53b942a042ddbdf6fb25681001a7506bd01b3406c941af506b881b3206c9c3a019fd00db98004de41aa3069f41919e419c1a1d84dd41ae636f532760b04256f060801a7a06089ef018267a406685fa5881af94001af906bc41af206afc1aee06c881b2f06c953e81ae46bf0e5373568064b819b63e90638819ae06b9418b23e23a66ba6b14b43704b563337d0d97438041d0193c3abd97ec6b04183916b00cb743042b019c18340b80b56b1d9ec75a0436550601001ae606c941aff06cac1ae406bb01aeb06c801af306ca81ab900edc93041a7a0be36c064a0ad419272fc3263bc062ec3e43e95b95bd7c01abe06af5d9558819f97a300a972604c8c1a7e06a81e95e8d19de854f818aa067b8ba82a484201001ae206bbc1b2606c841a6806b9c1b2506bec1ae806be9c069c41aad069dd866d6c18e07e60bb066b0efcda55ad5b14fc1a7606690e1ef7e73159019757f5065dedf250e812819a20c0214c4817776ee060f8192e1fe181860065f1e7fb7fa067a8182f001abd06c801ae506b901af806bdc0372e181201a733019210668c19720dc852805ee6e1f252c1b8c943a052d54a1d06815a07f07ef7f3321860b04006ae01ae506bf01ab606bdc1af9068f81aba06bec1af106af81abd06bf41aab06bc0e663069b42c419a23b5065e8794032e50c17ea00fec9504cf7fb25da410c974180418e80098603050c6182c10a9843806106582c1062996ed1b4a068fc1a7b52d069901aa9066f9dd419ac777176fa5d6816b553b842a0419b37e4063a819b852b841a05f98006ac81ab106bac1ae5535)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x436a7061990e419f406cfc1b63241b2806ae41a7f7e00649c1b61068cc1b7d067d41a740fd0fe0679ae325ce81123062b5edc19fb065f41a6d001bf306ed41bae06fbc1bb606fa01ba306cf8f16706d941ba9065d8197706ae81f0a801b81bc6a50dc19f206cf41b61069e92b41a7206ce01af1066f43ecaf419e50679019e7dbe973a06cf250a81677001be606eb41be906fc81bb306fc01bb206eac1bec06e804065c5685688c52a06ce81e41b6a06e986990d18a81ae4069fc1af906bec1afc06bfd8d98dc193f273973a62b05cea58a8106c841b33001baa06f981bef06ebc1ba806fa41bb706ec01b7d06ce0916106cfc1ba3065c0197106ad068c1a744a7633061945b81d81b6743162706b841a7c06bd81af806be41afc069b0182a06af86064a0192a270117894a73c62b05cea50a81064c91941a6c5c006e9c1beb06ed01be606eb41bac06efc1b7a06cd41b3c06e80196d0609c1abb0c1a3a068f01b7f061950065b8606ac46801a714a4630061885ad8901b3b069a439edcf18ac12b3068c03f418630699c006fa41ba506f841bea06fa01bb106ea41bab06ea81ba306f901bbd06ec81b7806ccc413c06ce81b7e065ac196c06abd9882d18e85f81a6f4a206180506cc81c58890b01abc069dc1af106bcc1b3906df41a2506a881aff066d81a2f87b942a041af473b942a041b2b474067eddd8192d77b001be606eec1ba206ef81be706f941be106e9c1bae06e981ba806dd41bbc06ebc1bba06e901b7b63f0b163717b069b11fc183d00fec65041b2f06cd8196706cb81b57f90a01ab8069cc1aed06bbc19776ac06cd41b79060850896bc9068801a2106bec19b206889198c948428106bc01ab406aac1b280087524041af4067dc1af6068a01929dcea97a05ec9dd99843b2a5e0177075ca64a050e0372dca0106572b941a04006de41bb206ef01bb806df81ba606ef41b7f06ec41b6c5a73fa06c9c1b2e06dc8193f065801b281720698d1d9080196f6a45f606cb41a3b06dc41a2c0ad068b8c060dc18f700c98750418f85340d8c1ae836dcc6012b50b7068aca9018732ae0ee2ad068e0ab1da0aac006e8c1bb206ee81bb906dec1ba206df01b7606ed41b6906eec1bae5f316f3fd06206ab41b2406dbd8cc2941b2506d841b6200987570402614dc1060a02ea0c60106cc01a6506afc1ae106b881ae5063c418f323906dac18317f306a9c1b28064e4193a06c9c1af3068f51c01a35063f45a8a8018f243000feca5041a3606b9e1ea50e8162106be41866067920ea58281069f8ab836e0c2010688c2d4186b001b6e06dec1bb206dcc1bad06ec41b7406bd01bb306d84fbc1afc06bf42881b391673f5066c01afb06bfd7ac1b22681aa506bb81b672c2241a3b069f01a75069a41ae4069b41af6001bac06dcc1b7206ec01ba506d801afa064dc5981a3746a0658c18281303f4066bc1afe068bc4e419a8066a467730bfdbec75a0403a5d0c1065fc4e803b1d0010b57be00ec94404006e9c1b6e06db41b3b066dc192c5f006bd81afd505841a32465068a81a6db5ca63a049d0d06aa0006d901b6b06d981ba506dcc1baa06db01b7e06eac1b3913f3ed5745e306be81a2706788ca1d068162b06bcc1afa4419a8068bd1881a27069c419b65a2066c01861069d02acb27206a98006df41ba806d901ba006ea41ba706e8c1b6906dc41b3706d881b6a06df01af206be41b3d064a819f7067e41af306cbd023400b94320402e90d8113b3e95bf069e41a3406ab81ab006ac41af606b881a2c43f064e19b41a247e2063b818b74bc06e768201aea06a8d0aa58681065b9d2a58281068fc9b5cd8361d020106990036e1dc1065e9db14ae8c6810a3066b8183985ba42a04006df81b7a06d801b6106ce41b2e06b841b7506cf41b7306ba41af006cd01921064895a44d01a25438064c5fd83f8032984c1432a61b04f80197b06b981aea06cc58b81aaf06ab9fb5eec1a60942a61b04183c06895ed9389d992a55da506982c1060cc19737e552b941a0419a7001b3506d881b7406de01b3a06cec1b6d06ccc1b28 0x106eec1c362092e05cb95cf4dc5cc0183977953606ac94a58c6817a132b06077d1478818e4a75b43b04e814e5e8c18b1edba64904ec9d6e98e8173f001c7a071d01c2e4ca3cac902b1001c67070e01c74071b99071b01c60071cc1c79070b4025d4cc1b95c43b041bb3070b9483b7259241975c43b043f725e01532fec964905db5ce9d4e50ac1723060b0b00b9643072e590a4176e00a964105df5e9a16990e8185a642a05cd81a3906ba9ce0be9185ce41a7f06ce418b377046d76c06fa8a97fb6d92412a375db63a040071901c30070c41c6a06ff81c6107085fe01aecb96cb4b04abff2e592411bf10c4241b96fc4b07b6ff12c1edfb98a04ac0ac4076487dc43a04ac0abc0070881c66070e01c61070bc1c3b06fd41c27070a19fc1bfa06fec1ae46ab06ed9ab07ec1aec4ff0ee2f20627be7ef76606b8ddac76f22b706381fedf95fa8036e5501141a6f3273665ad4bc75ba43a041bb50668018ba0ba4328061ee90e8176067532b33c3332f7334335001bfd071841c3c070881c360708c1c2a06fc1d06fd422b27e57b36ed7f60e976176667a06ec4187d06dddfd41b763634b8362001c2106ff01c3b071801c6106fbc1ba2070fc1c2206fe81c35070a5c1f50e806ee59e41bb04a306ccc1b7c06dec18929c1a3e068fc1ae64f906af81bf47e15e476d5e51321d2b1a4b8653a03e58a81ab806827bb9ca42a05ec436e48601b9ca75a05f85d52982c1219540a04006fd01bf6070d41c32070ec1be906fec1c2f0708c1bfc06fb967bb5bf1ef47d068e16f8cb83899cc1b2d06ba01b6206d901a39061f01a2706f8434e27b40f30095312041ab1274001bf2070dc1c3806de81c2106fe41bfa06fd01c33070c01c3906f9c1c2d0e06711ed47b06cac1ae606d801b6251ee4cca73109042e9cca0106af13bc1ab406d840329d0c11e006fa41877068899e81bae06e941b7106dc1747c068cd6e849c4a06d56e41a342e4101aad0d93218049bc3a803654d01128001bec070901c3106fb81c2d06fec1c32070cc1be106dd01bf406fcc1bf20709c79c1ab84eb067902e81bab66b06e891d41b2506db81b6d511e41a301241251b139eac1a312690e106f981af8732c61b041a3e00c753506e7b1ce8126c1240eb952804389ec80070941be706ffc1c2c06fa41c28070b41c2e06ef01bef06fb81c2206dbc1bf606fb47881ab34e66720b506e999981b7d47006c801b6906da0f474068ac1be15b20ff1201ad066fc6b097a6068b09902f0bc1ce9cb41be206aec1b3506cdc1b3806cec1aab009731204ab9e983986dc50eca988051dc186d7c1a3a0973218041af0068dc99c6c82ea54a010fe7f90bd001bfd06fa41bea1bd06ab93841aa6ecaf64b051fee7290e8156e001be106fb81c24070801be606fe41be7070941bb41ba06aad2f98f81b75068c01aa306ee81b6e06dbc187c0669c1b765ae066a01801aeb6018b3069d860c1961541ac1a6b121987c63b04187d2ed06a844dc006efc1bfb070901c2206ef41bfe06f901bf706ec81b6506fe41be506ee019a506db41b7406699e06ba45d81b6e06db16069801baa062c446777e50ef069ec1a73062ec183f069d06e11999814e41a2106dc18f02ac1af606ac41b2b06edc197141ad01b35061cc186106b9818e306ab01ab25697edb8ca73a05cc6982c1001be806f801bbc06fa41c20070841bfb06ffc1baf06d881bf606f841be206ee81bf406da81b6b06da53068f41ba706dc41bb50668819a36c1ae61b50a806de58e41b7046306bcc1b3c06cec036a60014666780ea670d95e64b041a2906a912dc1875681a2a067f01b6b06ec8183a064bc95f238193a2dabc1b30061b8183c06b8418be06a9c18387e8203d83b25d60100dc956065f2992810dc531805581589086982c152653ca42a0418b0069c019fe001bb106ee01b3906ee41bf206fd81ba606fac1b6106da01bac065e4197a481abd068886b01a7d4b0061b930688f6df98ec15ea181932) (cond (Nat.blt j 13) 0x41ebc074e4007b9ccbc007b980261d4c1001eaa0da965804007aa02ea59601001ea600a965404007aa0035d9501001ea60da765804007ac3fb729241001eaefedc64904007994998007a8c032d91c1001ea100cb64304007a9c1d7e001e3f230001e7f238001e7e07a908d00079f4032591c1001e7b00c964304007a93fae59241001ea2078d81e39001ea1079ec8e8007a801e7a067c40079fc02e591c1001e7d065dc0079f08b00079f4026190c1001e6a00c7643040079d802dd90c1001e79079bf2e5d9241001e77ca97649040079d4025d91c1001e73073880079d0196e001e73ba87649040079c41e70c987649040079bc021d90c1001dfbfedb5490400798018ff001df8070940078f81b2b001df6076d80078bc1bae001e2eeda7549040078b0de80078ac1bfd001e2a078d818ed001e29071f80078a01a36001e27ba97549040078941daa001e24ba87549040078e41e22c987549040078801920001dfefec6549040077f01e2a074e40077ec1de2edb6549040077e41b7c001df40086546040078881977001dff066dc0078b0196c001df10d96538040077bc18ec001dee0096532040077c001d94d81001dee00765320401bd0fe64380401bb0fc64380401b90ec64380401b700c64300401b5066c801b4067f401b30ba64380401b10d964380401af074e801ae066b801ad0d764380401ab063ec01aa0076432040076d801d50dc1001dbf06b880076f19800076ec1af1001dbc22a001dbb06efc0074a02a614a01001dbf076e45c00076e11fc0076f41db7cb96329040076d72e54ca41001da80765328040177063ec017606cbc0076e41dafcb97619040076cc1dadcb96419040076801d94c601001daf076a51f00076872d948641001d6b127001d6a0769bb7108641001d68dca4219040075981da1061b80075953f40075901ba9001d63fc64219040075841d75cb64219040074ff29908641001d71cb63219040074ec010c8481001d2e37d001d746e4001d2c47e001d77074ac1ce6001d76378001d79075bd9d00075e01ce4001d6efedc40904007497fb6d0241001d6a060b80074892900075a3b7190241001cffedb6409040075a41d63061880075b81d6d562001d61471001d33fc65409040074c41d37cb65409040074bc019500c1001d60074e93f00074e52f40073fc1d39edc4309040073ebfb108241001cf8074d7b7108241001cf6373001cf5fe64209040073cfa9908241001d33074b5ffc0074b32e544241001d23cb65109040073c7fb104241001cef0749d3c80073bb72904241001ceccba4109040073a81d215be001ce95f8001ce806df400739ff1904241001ce5065d00073901cf4062f400738c192b001ce242c001ce1073f818bd001ce00064105040072f81874001ce1073d14a40073832dcc4241001cbec973109040072f01cfa9873109040072e801cc40c1001cb8fc63109040072d81ce237c001cb50063103040072cdedc0072caa54c4241001cb00053103040072b819e7001cad072b01b61001cac072ac1fc0072ac1caa063940072a81ca9dc43109040072a01ca7327001ca70729818fb001ca607294ec40072941ca4c9431090400728c1ca27b8001c7afc42109040071e32d084241001c76ca42109040071d325084241001c72e642109040071c319084241001c760032107040071d19f00071cd3b80072801ca6072c01cab071c81c7106b072901bf2071a81c3f072941be776937d06d7a47a577269ea51b419b27af2d65d856907189454183778cb01a7b29ffc3658c601009631205d658c6817aed96ec4b041826060c418bbfec421904b3bcb93c42b04b519320a058ca902c1001881ca2071f01c69071a01be9071ec1bbe7603740647a0283062d8c8c1a727f67a8001afe7a9068881ab3001c340719c53b619d900071881c6d07195f071fc1c79072901c72071e01be6070cc1c661ddf51841b7e (cond (Nat.blt j 14) 0x44081eb1062901e270e10ce980078a418e30789418f8a5dc43a043a908c0a7db93a04193c06d9c1e2207ab41e26010dc193906ab10c81aa8064ec1e2200aa8abcf889e9de1dde1f6d8e81076b06b43a81bcee402672ed4a1859631a0418790da851805ec000a2e5c8c00a2e028260028b7edbfc6b0400a3dbb27f1ac1002925a87fc6b0400a2c76ebb1ac10028fb0a2bc1d770028f70a2bb6e3b1ac10028f70a2b0196e0028fb5ef0028fcd87ec6b0400a3a428efdc9ea6b0400a3c828a6079dc00a3d5bac00a3daa1f71ac10028f2a97db6b0400a3c028e606ff800a1fd29c00a3a929400a1f5ed000a1f36dbb12c10028e606f8400a1e76dba92c1002877774002876079a400a398282d0028e60629000a2b69d7712c10028ab875dc4b0400a3861db6d2c10028b90a2cd1c400a2e028b206dd800a2c5f8000a2925d7292c10028a10a29ed97292c10028ac068f000a2d81d380028aa070e400a1f41c6300287c073d400a1ec1d2c0028b27be0028797e20028786b100287707df800a1da1d6992c10028740a2ac1ffb0028a0dcae43b0400a0df6e790ec1002835db7e43b0400a1eb71b90ec1002877b95c63b0400a1d41bba00287a0a1d01b7800287342300286bb65c43b0400a1f0287b060b800a1e81b7200286eb95c42b0400a196d9710ac100286a3ec002862b63c42b0400a1cc28720629400a1c41aa5002865b97c41b0400a1a42863b96c41b0400a186e57106c100283f060a800a1a61d6506c10028620a0f2e5b102c1002827731b40b0400a0b10a000a0813a000a08d184007fe91a000a0864c6902c1001fff06bf0007ff94c6902c100283a073cc00a0881e6e002838871960b04007fe01d72001ff707da8007fb969c007fd41af0001ff4731940b04007fa41ff9542760b04007fb01ff70628c007fbc1fb4001fee075e0007ff76bae6281001f6b07fff73aa6281001f6907ed81eb0001fb5075b000a099cb000a0961f729a81001fb1dbea95a04007ebf6fa61681001fe406b98007fe25aea5281001ff0b9ca63a04007fbae7294e81001fecb9c653a04007fa8fc003afbac643a0403ad07f9c1b6800eb01bf200eae9f190e81001fe996ba43a0403a7a8b643a0403a56a700e9296d90e8100e8a16d90e8100e801d3d00dfe56990e8100df4dc0037c06bcc007e981fe077900de81fbf071bc037907dc4037807bd0007ec6e7194a81001fafb9ca32a04007eb6e718ca81001f7c07eda1e594a81001f7a6f1001fb3731001fb2879532a04007dd9ca594681001fae069b0007eb61e54c681001f6d4bf001f6c521001f6b319640a04007da4c6550281001f67319520a04007d941b6c001f64073c4007ddc03fb7141001f7500fedc104007cb003fb6d41001f6f07cac007dc003b728c1001f2707bc4007dac1eeb001f6a074c0007c901ee7001f680dcba9804007d9c1d36001f6506b80007d881d6d001f6107c80007d801af7001f3f7b3001eae073ac007ab41e6b001eac57a001eab00da98404007aa4036a6081001ea733b001ea607090007a941b72001f367f9001f36060b4007cd0372e1e01001f3e00d987504007cf0e840079f402a61d81001f2700fcb6504007c953fc007cb14b0007c9403f25941001f2300ec96504007cb01ee0571001f2b00db96504007ca41f237b9001f23077fc007bf0032a59c1001eb9079b8007c917b4007c8c1a2d001eff07ad95ac007c801eb553b001efb076d0007acc1e2e001f22fed976904007c801ef7076dc007bfc1eaf079a4007bf81ef4fcb976904007bf3faa5da41001efa078ac007be7f2a5da41001ef70689c007bd819ff001ef500a976304007bcc02a5d841001ef307ba01e74001ef207a801dbb001ef1079c4007bc01831001ee2068d4007b841ba5001ebe069940078b41da8001e2c00a9852040 0x42891e53ccbe03dc3c41cf45304217819a97391b1066077f0186107fa5dcc1fe8001a018ac147f83f53d4b6c9e54e4cd09b81a2126c260069ccce53e85850bd5905a52bd1b4a111e0efd3c83dbfb18ca4152e3ea85d963a0428305336c1fe6736077e401c19418a90fed8780475c9987e8cd53d84f50ad5803e53c52accc11a41ef0376141fe453107e382a8183c00da850052dc183a00da877040258c441060c0192007f007d83d53b434c9c54c4180cc53c84e4dc8cb01d6706edc1cb0077cc1cac6f1007d43d13b02489c14c0cac995f067e0cc13c44e0dc41d66381cb052606ed81caf077c93a41cab6f001e1f432a262236069a4c88cbd3c04dc98c282d0f44ed07ba89b8aa46d07072e4c850313a14dcb43e071ac5fc20628418a2060d94b41eb2141caf00361d460106f8548a1ee98e81171007c10fccad0854d949cc988f88c81a6526a20ff04e54c13904bd5a03c11e8032904c12a4072d0bf08f8036ea1c123e6019f136a074fc187d060c2176e4e81062893e84d58ca906c10db75180418f6007a8c814a824be12956252d0ea4e319423822c068fcbe0c953984b48e428233fb530366074ed1ed0e43d958d5948941ca406ee41fb4072941877521061e0183b061e401e90e94e214bfc8e53067b0c913944b08e028223fa52f365074e91e8c950e02ec2e53e82e13dc3658ca010f45615634b1223072881bb707ecb63ae5e814fe061d6176d8e810048c6d12e42d001e42fa2343819e72ff4e01271263f512f4752f6072801ca12bd1d0f0efc48829d8c2010664b70b5072e13d026fd285d41beb0779818ed07780196d2b007eb41fac07285cdc043c33e0a3d828f50a3d01823a76dc4b041ba23e307eac196b0762108041e713e9a5d962a0401be071ec82f94ba1212f422d07fdcfbd4911bcbe90b41eb433a070fc1f614a74a84631028f20a3c0036ea0017fe06a76306df81df707e9c1c754b10ada5db63a041841e6907bd01e6d006ec1c78061d49070f0ad0bc41c772f64b70fe3ec52146c42a3370d2bc2b76a7b12c1145b01db7063901fa42a74f1071e01af8006e4bbc89c7ec1a2e2e74284fc06dcc19702ba7f7cba7649047cc01b72f24b30fa2ed22607fc0bb90981ead3331f72eb789daeb97a05ed5fd054a906dc020f41000b52b822e22f26a068fca96490402e9071bc1c7006aa8186d00ba5ec42c828003f29141edafb9b0418caa48a81c6d00cac6bcb941d2007a94ff8b98ba92ac3c87f81fe8596c4bacad8f813d5108fa4a741de90719d3f5290007a906b8ff4b94ba52a83c4b907f41fe754ba8ad4ca836d8ca0147609d7af0eb7ee4270779d3ec01ac2e74a80ee0d7632804ef13c43b8b9cac81ea13fa2e22e11fa07f91234d902a92887c08948fc7210f0af4307dd53911f803f191410772ddddde000799c18af0719039d1f0193307607dca9b6d0e8185a632a0403221a62bc7e77a833f0a547d1eb22023aa65b43b043b69960127200da76104af8ed13a51fc398afcaa81e793f22ba1f207ef0a14df8018c85413bc4ef092e4607ca47b81c3f00684af10c81f6b4ba76f362ed7fc6b0519c01e41f92ba47b0e107e4763b02b52fb0763218041fb23790defde82a16d0ec107c907a41c3a0018a5069c81db64ac73b0e8465a7db63a041b6d006d4484b903c1dfcefddf81c80181db30e5))) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x4006afc2d0506742936a17d1a119a80ec419701d6855fcafc9c0365cca010600630a582a5ed92c14f45750a3c428f40a3c800b108191099f14be003b133807c9800a3f41b3006ae81882bc5e05f0eb01df80d97418041e4193100c94cd0181089b381daeec6fe4b04e5ac5aa0a3ac1d6e1402ea5c413744aa3a807df4ad81fe80a3ac20a2801f7e07fa5eb404b7219640a041a18d006cac81ea73a03203a34b53f13fd0a8060801d6d07f9828b41f10a2d81df107bfc1db21e97b9a5b932a0616e4ca8107d8ce888619028107fa41fe40db821804192e318ca810154772f933e3610a3c01b234af2ac3f70a2373073c8292f00a9754041f2e7f94f107e881ba423d0628cb07b9c1d6637a0a7981d6b0a784e8122ac24ffec6419041da1fec642905ce59028107ef15f828aa539642a041fba5e00718c28ab0a1c8869cc28107eec36e886016eeb18ca81009b89c9ee8029cc48100a46c2ee33307736807c901f7800cba77041ce64e623233506de4292333606a852d428e406bdcfad1c0af55872e99024100b7535044fec6409049a018ec15ed0ac48881ae536c00a5312041d3c7bb2790a2c8046613d13ada9ec6b04db429b027b6e80a7840264063a1fadef4006e4e947f4733b03a92e846d36b2ea076dc1e7f2bc2f63bd16606bbd19cad428ad70f1b7074c01d330633606e7074fffb2992412f100ca977069d710ec1101a7a1568cc9d90281859732a04283e07e9c286076b32e2e12ef074c803ab3b037b0e013e3392e7061cc03a94e2076c0ed8ab86c0025cc501217640a04025c84015ef074a4cd81d352bf3617c1b7b3d1c8af8ac81ae513c3ab56c1b23b7063a84c51f030f30a29298f10ac17419242bb37c074b0ba4007e981fa1273ec6f43b0404bb0603a2076a4ebca9d1b90dce9d5a06b8af05acea0eccd8d3995814fc4f8ae7adbf12c11d5a819f50ee466101a6e063955f00365d481255e018e0464533062bf5fad8e8100de82fc3a56d84d43b5cc6010a1a5cf6d0a8100ddd4e02f14e52fc764dec1da23a84303a04761b016453c46a0a646e0c3984c82d018322b80619c1833a96dc4b041f7607fa8282d00df91d06b82911b0dd41d3833a065b52c8de41da03a627e16253a16353c2b353f3aa468069982977062f55d018e00d97318041f74063a4282b13185d962a04aec18efa97b43b0448828e1070bc29d9a004384cdd41d7c3a20a1c92b89e9184de94ec6851c06a8abcdc4e99190cd8acc64b953300dc64506a5f712c112f1257a91ef079dc1f6f5ab06980296f56e0819e707e07bb91981fc00bf07ba90de97658e8100dc0aa41f8ab90cce075dcdf4286d4a9537640a049d0ad50b0a9cfc87a8dd45d81cef073ca0a5cc6811220ffdb6fe4b04f814a45c050a5f0286b069dda8c1bbc17216e0ea2dcca8107bf41a200c8dd6d40073d15b01ffe23a5b4219530a0403693244a2075c0dd89b85c2165cc6811315293e20098531042d45c02a144201075cd45d90281009751204022d07c8d1f0da0d8c4b10f94a52f89ed4915cc5c09bc1aa233b077681a89e4e105ad5c1864ab818ba07fdc361d42016cb759630a0419354f7067b92c0293e0a4f42cc036552616c43b1751295214bb4793a64a44fe0fc06400d875204361d4a01061f81ff21c19321ba0a4ec293a181a35dbb12c10a7632806975d8e81a5d762a041eb207ad41f3c00ce49cc1a264f753433f0f333e43416e4b44723f023e0620a500db6a1ed0ec123c06fc002200ff4f735d27b53b33627006a0688cced3f058c5890c45ad2c4cc87062b834783fb13ea96b43b05d 0x41bee548d81d730778d8a81b7510b66b00ec4320403fb11410149c1b72488ccf901c01a350a28c1bd9941ea452a3735202775e7072b81c43a1cca010a5e01f2222e0a5d83ea0ca013a1a8b653a04efc1e303ed242e994e01ca6510905946902c1328068c800720a6c41be42c8b0ef48bd5b829662af2a15be32028036e1c0187db95a049e8ab0de01aa10a5b81a7fa87b65b04ee01ab6ebf1ac15b587ba65a04c86902c1a65c43b0594e902c132013427a6e636a001a429a806eec293d2784a21fd00fec630488c88852355ef5b42b94e906af4a8c5b0b2a4064f41a7b0a9e01b2806e90736f0a1f58cb106c1077caa3f18e81603ea14a01077b4a0019029382735b02b54e55602a106ae429a306ed89fd3a7db65a0459c2a7306c8c627f064e0236a0a1e01dee541deb1080018829360087527045077a436a14a01007521004401e53a0a4c89b56a8bb0d981a6f0d8721804070293026b2396325385a82ea4bf277143614c601066a46f028bf07784e90ed579c1df5952a41b061eea568103617b12c1d8ec95a056f654b106c1013509bc1dfb007532604ed0ee01f794264ac06cf92c4db0ef079479c1d2a075e9784952f0a49c9c12d098a1f6d9681edfc98a055f43b61ca013375670a1941dbb852941b045e03b614a011bf1661c1b69377064aaa36d96814ac0eda87804000532150419e60a0d17d81e35324115e0021cc9015ae0a4a4ccc292700837f0c28fc0a3f428324b90db6538041de157807ac4018df4da88d41de007680b88032ea1c10dca8780400d2dc0093bc00f20a54674ff1cd98fbcdb81e3b2fd06c854845070bc1dbd0c186a086cd3856d428300a4d028e7077a01aa823b0020c40f118d941e3a0a44665b11740a4cd7c01de723a00536436c06bfc24210f0078e47a0e8cdd4ee878cefcdbc6bc18fb3763e10020ef0600a24644e910d8cdac1afe3b206fb16b41e382e622106cfddc000ee0cd881e3753d2aa36a06bf428518d3a0ec41beb47146b079e1f57a3eb2f96250a4b8292d6212e522000b95300418f0001fd1853992fc3b033343a43b2ed9fc6b04fa01e347a52f61fd065b96ad4ad90a4a8292d0a4ac00ea6c1f50fd03703e82f50c6d86cdc1b1078cd6d52ec78836dcca0152d5ae0a4ac29280a4a4007b38f98bcd0f5384db8eb4ce43a029e20a4d81b694f56ec101d81a41de907ca1d06a32f5e85e60a49c282507fb769f90ec10a49c23b01b90a388283507ff4d9028252eb62a0a2f1080282c0a0982828001e50eccb43981e2f746f88bc28bb0b10a0901eef2ee07c07a06be8007843a06bc01c215240a4cc1b660e52bc081e2e066841b350789c7dca85d999d42925063a000774394be0e43ad5311b60a7e4353407ba8a80da02a346f73b0097ec29242790a48d5cd5c4ba4798aadde01e6e00ebc1d90e12f12f429f807ba4da0e9c38c02e5d50127e0a8c8283006ffc1dad152c8b98b9d4b41ff80a494aa56cc9a81b30079b25c6982c1b5ca73a0428b552b971a053840076a53ad0cc032990c15a107ffc1ffb6200a2c83298ca0107fec1ffd001b90c01ae606fdd3e8292906cf0b942eda3b633321afcb3f12bb2b81ce914a01f2e52b07bd89dcb98606fe01f740caf41eba008731204ed8ec8ac81e6c012f14a56a89b09a81daf85b973a04ed028fa06c995dc1f757a31eb078b46ec1f2652b871a04a80dfd2e41e61076cc00692e152352627242b5ed07dc09ac28f5070d158c6e46e09fdda81e6000ab0fac1ae00684e20b5077f8197106c9479cad1cd81b225ec) (cond (Nat.blt j 18) 0x42aee37c00fa41932064d41ab3433004844881c2d5a03cc9d4c57a4cc429f6396f12ac2a61071d003fb19c10dac4bd02a734ea0a2d1bbc286763f0a2d84078f0fa97c0e882a217271467f80a7fc1c790abc179cff15e98c20ae506817fc0a3917c81e2332646907db4ed029ed4b01a3077e400fe0ff314b8cb82a714e80a2c9bb42865070a95f4c9179829f32d8f428b4328751a041e393e75ed5ef37f0a7f9c90014c80c1752960b05fcc29fa532960b05784fd8c8d4894dc2a2e07c9028be0a7d9cad9068107b855b028be0a7c832a5ca0100a9722057a8df2df254e811bf4a74a40dca728045bd0fc0077b01f206a306ac400f40a0e939d5b53e5ba01889a1b91b0a8cc1c6635b8cc66052d52c5274ff6a25a146007cb01e3b06fb418c38885f00a7a01b690b13a22e167b3601c3079fc1e7e08cc0ff01b250a7c800f343f079ec29e757406da02a320719429019e806c987dc2e02b230b406ecc00f263e3a02ef6e852543e0a8c41c6447e32d06de829277383f906d801ea776a0c3b50ed5c41b2206c841b63217530a041b220ac8599c1b24010f01b3e4fa6370a40799029429829dc86502c147d0b34650a02ff32b3ef1b976b00cac1d230a0e01a2b0cbec280be01fd0dcca83a41aff4f86350a7b028828c290294e906e0bf9da8fb800ec0ed154959ec283356652007c95c07cec3d95e81be6078d18e5980ba949940a8b01c3f6d9f81bf856b0e40a3dc38c29ed6b957e3e75742ba07abc1d220087326059cc1a2a0a7a87ec1c283f6077fc65109050d1007a956f5189cae906814f4631076078003a03a5723d402a28070ec03fb11c16b76790a0b95841bf356652e5222f73e35ae759641a040259050107b8429f9328641a0429b90a8dc1f2306ffc1eac0a3bd2b81e202d88c9fcbdd4e0d995a459002e4c90107dc429e497c653a06e3194e81519640a0402e5c8010a6e2a6e5ca8107d9d6b96c51bc02a4c80153082b951a06df194e81064a418ef0a28109469000ba0bb2ea0a6bced8282153406f994e41e2207b981f65629002e8866b0a0814cd18d2f01ef20788432e93b50a6b828e407d9037194e01628002dc2e1395abd1841daf66607ff94c41ef01c2981dff46b3f1188b1aa0bcd9a52ac1be35366244f14ec2214e34bc2690ae0b15b40a6b01b2d421066d0bd4d981d94dc3b69c6010eda728042ac02a1c48100a8722042a0f80eec2af667a67b0a3a47b18d81e3f078f81e3c0a7078e819b6002c82cd2e1a9d381aa81ff94a652c06ef94c50e0a418813fd3f53e53c54f53ad3992fd9841eeb077e82b24732941b041c240a05da6296a36a25ae0a6981b270d7532804a989f8cfca9d2b4035d90c114f27a0a01fced6fc4b05976d0e81066a4284ff83b594a0106cd0b167078e01be83695b40a10a2021650ca8107d06cc81e36002a42a81ff052306ed54a19858f99918f4031904c12b856f56962b2636320a5f4361d4e010ab94283b23a06f88fcc19e667607acc2ab962b2a612a0da95180403729141a95b64b04cecff18ed85670028c29168d0a52a59e12c59ec1fea4774fd06ebd48829b7072079ac95fb67567406cac1e76078bc8f8fbc1d7b077acf8d8c81bf6301d9680297806be549549cacc9f09e97c12f4cc89c4326e0741f00750773f43a885db43a044f56a81bbe33f077078009fd9e01e7423d078a88f0fb52bc03b251414a66756781a50aac41ac1b610670fd85280418419ee072ec88403f6a101dbafc4b076a7f12c13e63f4473078dc007b07c0798d4a81a92859c12a59cc1fe246f4f506e9d3e81a429bb (cond (Nat.blt j 19) 0x55a13c01cff4f6093f53f81aa9072a41cad36b22c5b43b047b07fdc1cb40061ac1d4907cd5993c98a0025d4c8107ed98e01baf4354374f436f3726f36f54733b0479073b20e550a81329541a04296b00356c0025260069828ec5790a17ae07cbc1cd6cd6ade99e881f2d06a6f25bb5b94f14e5073e16c4657e6375a0337434069e42b7506ed02be86a04625fd7fb0738c1f2a0a0845ec02ea1541063c42a30daecb5a07697b12c1b53c42b05aac01a10656ed0a39d5d01f01f2a7a906e5ae7a107ca1699df5dd5438347b0a5f50bc207b895b53a818ed6200a8b1c00191bb0247a42e07d896cd3ad2fc1cf25ab07b7a837d77e4ec4f72e95aa069005fcc4f006307d841e9e9cdf1df56c93adbac1f2806dac1b740c1a50b401d4c4810adb41e6a5fd1323764e75a8770179001e02a7c293b81b720615b04e906da53b41f3f4e84bc073bd3a9e958b026f67777ab2e9071f4017c0605af62e07e9dba01dde9028e25f507ed12881c630097323053992e81ced5a607b898a1ad00310c941973c42b04ef0ef8eeaa3b25e8107eac025d4841839521a052ac3aa0c6010a4c0480dfd2f85c15fdaf04a5d005c85d01bcbd19b07009630604f9828b95ec5d6981fab5ab7216bf77b28036a594122c45ad02ba30ae881ab00aebcf8c30a2a42a710075310051dcffc1c3862306da01f7c3b2005c145a36bc06b778755f5dc01ef946a3b906f901e3f009320404be0ed0016e0a2d179d25a10db971805ae55801a01ef6775695e9db41ef4572769761492c539138c032a51c176a07c994e12d418b8351989a41be058fe82bae0a7dc03699501286eda9649048904fdbcc1ca73b86640095310051d81f7c0a8710804eb5c64c8281012dc036a55010da871806a56d0ec147000607c91d76a6bd73c1fcda6fc4b052c00160152dc407be92a52e028a65b957307de0025901c13e75ec3e66ab69d9cc56473b0a1d82a3e5be069f51969ced0ac10acb41c65069e4fb110e91f83a16b9004f5876529d8428a35b65a34380a8f02a3a0a5901f754754e62f70a9f06f01caf01776425d813b02a35090dc2a390a8ec013b47d5214f10a7856c0036a5c014b64ea0a8ccef82a3255d8828a05b36a656d3372a307bf12981fa87380a9e41c3a564060e41cac5650cefcfa01f655e94340e67680a8e598c1be046024dfcdeda841f6d46f652a40b0401380a9dc1caa0a1f94ad307b85d80556573807afd8f02b270fe653a42b056e83ac036e1c8107aac8e918c4804858fe54f10ac1004cc4d0f73c0a1e96b41c3f5b256336342f5fa0aa982b230a8cc44e40a8b41af60a8c57d9cd99c57b0c981c643ae87ba42a05cee90a810a7fced8f981831004c435605f7301eba7390a1dd2a01e72074e0ec8edd4ea50a8138012f53e33e0adb14d97bd7d428755a84a747833a0a480036a5d010cebd9b59b3b6a58241668069ac2b3e004b075333fa0a3b828724ff53b42833b0a9f93d41fac0c87538053cc2b687335a4064881a6915cb60f190a8183b642a043720c6015b443f078f4012612709cbd994eb54d8cd82af63ac52e3f50a3a4286d4fa4230a9e53c01fa7070c9694cb0be8192f064c01e3c5b3004944981c315a40a1b1353552d5e232b3355ed5ec0a7e82a780ad8c28b94ef6f4492bd990ba42a653a70a2ec1c780a898907984fbd7d486e06bb064f979d7a01862532a61b04408347d46e3303f30a3d81c2d063f428e932b0a2f004b4661 0x10020d80adb80082fc1bc2d83201d818c1994541cc68001445760040c254c86010034529c0101c5c13400506d0601fa00606c47200606106b87ca65a0401900d8710804011c07ee000da0dc871804008a56c0023d2f000984fd004502870009060ac028182d00a592d40282d0d972a41b0402829cdc002c2c46971a40b04028f7f72bf92c1008346b401cc7770062dee8014a73b00406090010f07dd000ce0e000942800863d0084ba0074bb007098c001d5f00201a802a54dc100743200707d67c00607c42d00507b67b00467800606207be00147f42bec0041fc097531804009bf8079f8c30804a62800c18418819c7dc1c8456d6725b7481ace9cff81cf72763b5002531014b81d670acd00534063e0473c27300dca6504eb4ef1ad01ffe0a0b0029900c167006ec4fc00712e425ab3ba07ff0282472d3f6468524007bc7c01ac2bf60ab999b8ff0fd42a2307fececc01ef06a09595590362b5fe4b75275200a0895e16a4ec82b2e0ab9429f60758429f2063cc0069796b8837e01c52d094ec18f10acc41d3f01563c0d8953f4273246a4ad07ffcb5a6007adcf9e8d395b9c33b4102ae16743ea3ac07fd007a2342b29074f0b3ba7bf115814fc7063b8f9c032991c14ae4fa0ca6538041ffb6713ab0110621e7542b26074e41ce762966200ca975053f9a0a6f0e929f194e8166900d1c2b23074d9df053b176b52463472a063a1189294357e62442e07fdd3f0025cc401007892742ab83ee5ec16e66b3a507fd41ffa43d00a9735040286fc781b0c2aff074c81ce05f676e4ba6bc56a5631ba1283e166437e065ad463e63963b07fe01f275366ec973a42b042abe1b500e64db97895f86e14d0efd6f8018d62e0075c02a5d5c10065402a5d1c100463000452a0041b60a8f000c6d01ce90033d5cc00cc5690024f40025280022d5c80246bca5274f84f54f21f662e5f762b074855a95a42b7e0c19ac4fc0939d0f4183d07f891c98d58ccdccdb53fc1caf06aac01ae254987d55a13ed8ed3d18a8365d4e01)))))

theorem ok : empty (outer blk 20 700 21 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_case4Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1.H4]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 20 700 21 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v19 : CC8.value h 19 = h 0 1 3 := CC8.value_turn h 0 1 3
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v308 : CC8.value h 308 = h 1 3 4 := CC8.value_turn h 1 3 4
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1111 : CC8.value h 1111 = h 4 5 7 := CC8.value_turn h 4 5 7
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2492 : CC8.value h 2492 = h 9 11 12 := CC8.value_turn h 9 11 12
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
        exists_eq_left, v308, v1111]
      cases h 4 5 7 <;> cases h 1 3 4 <;> decide
    · revert x14
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1111]
      cases h 4 5 7 <;> decide
    · revert x15
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v308]
      cases h 1 3 4 <;> decide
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


theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.H4 :=
  OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1.main OMACombCase1.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_case1Proof OMACombCase2.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_case2Proof OMACombCase3.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_case3Proof OMACombCase4.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_case4Proof
