import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
import Mathlib


/-! Split the case by a decision list of fixed values: part i assumes that the first i - 1 listed
conditions fail and the i-th holds; the last part assumes that all of them fail. -/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1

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
  h 9 11 12 = true →
  h 6 11 12 = true ∧ h 5 7 8 = true →
  h 0 1 2 = true ∧ h 9 10 12 = true →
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
  h 9 11 12 = true →
  h 6 11 12 = true ∧ h 5 7 8 = true →
  ¬ (h 0 1 2 = true ∧ h 9 10 12 = true) →
  h 0 1 2 = true →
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
  h 9 11 12 = true →
  h 6 11 12 = true ∧ h 5 7 8 = true →
  ¬ (h 0 1 2 = true ∧ h 9 10 12 = true) →
  ¬ (h 0 1 2 = true) →
  h 6 11 14 = true →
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
  h 9 11 12 = true →
  h 6 11 12 = true ∧ h 5 7 8 = true →
  ¬ (h 0 1 2 = true ∧ h 9 10 12 = true) →
  ¬ (h 0 1 2 = true) →
  ¬ (h 6 11 14 = true) →
  cupCap6 h

theorem main :
    H1 → H2 → H3 → H4 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro p1 p2 p3 p4 g
  dsimp only
  intro hp h67 h78 hl hr d1 d2 d3 d4 d5 d6
  by_cases c0 : g 0 1 2 = true ∧ g 9 10 12 = true
  · exact p1 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 c0
  by_cases c1 : g 0 1 2 = true
  · exact p2 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 c0 c1
  by_cases c2 : g 6 11 14 = true
  · exact p3 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 c0 c1 c2
  exact p4 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 c0 c1 c2

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1

/-!
# A packet case by compact linear resolution

We assume a packet table on sixteen labels with the fixed values listed in `pins_u2`,
and that the table has no cup-cap witness. These assumptions give a set of clauses
over the variables `turn_u2 a b c` (the value_u2 `h a b c`): the packet stripes, no positive
five-chain, no negative six-chain, no (4,4) witness, no (3,5) witness, and the pins_u2.

Every clause is named by a 28-bit code and rebuilt by `premise_u2`; `premise_sat_u2` proves
it once for all codes. Clauses are pairs of bit masks. The certificate is a stream of
references: each derived clause is the linear resolvent of the clauses it names, and is
computed by the kernel, not stored. Derived clauses live in a binary trie. The last
derived clause must be empty_u2.
-/

namespace CC8

abbrev Lit_u2 := Nat × Bool
abbrev Clause_u2 := List Lit_u2

def flip_u2 (l : Lit_u2) : Lit_u2 := (l.1, !l.2)
def Holds_u2 (v : Nat → Bool) (l : Lit_u2) : Prop := v l.1 = l.2
def Sat_u2 (v : Nat → Bool) (c : Clause_u2) : Prop := ∃ l ∈ c, Holds_u2 v l

abbrev P_u2 := Fin 16
abbrev Table_u2 := P_u2 → P_u2 → P_u2 → Bool

def turn_u2 (a b c : P_u2) : Nat := 256*a.val + 16*b.val + c.val
def digit_u2 (n : Nat) : P_u2 := ⟨n%16, Nat.mod_lt _ (by decide)⟩
def value_u2 (g : Table_u2) (n : Nat) : Bool := g (digit_u2 (n/256)) (digit_u2 (n/16)) (digit_u2 n)
def lt_u2 (x y : P_u2) : Bool := Nat.blt x.val y.val

theorem lt_sound_u2 {x y : P_u2} (h : lt_u2 x y = true) : x < y :=
  @Nat.le_of_ble_eq_true (x.val + 1) y.val h

theorem value_turn_u2 (g : Table_u2) (a b c : P_u2) : value_u2 g (turn_u2 a b c) = g a b c := by
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  unfold value_u2 turn_u2
  congr 1 <;> apply Fin.ext <;> simp only [digit_u2] <;> omega

def stripe_u2 (x y z : Nat) : List Clause_u2 :=
  [[(x,false),(y,true),(z,false)],[(x,true),(y,false),(z,true)]]

def quads_u2 (a b c d : P_u2) : List Clause_u2 :=
  let x := turn_u2 a b c; let y := turn_u2 a b d; let z := turn_u2 a c d; let w := turn_u2 b c d
  stripe_u2 x y z ++ stripe_u2 x y w ++ stripe_u2 x z w ++ stripe_u2 y z w

def trueRow_u2 : Clause_u2 := [(0,true),(0,false)]

def pins_u2 : List Clause_u2 :=
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,true)],[(1724,true)],[(1400,true)],[(18,true)],[(2476,true)]]

def premise_u2 (code : Nat) : Clause_u2 :=
  let tag := code % 16
  let a := digit_u2 (code >>> 4)
  let b := digit_u2 (code >>> 8)
  let c := digit_u2 (code >>> 12)
  let d := digit_u2 (code >>> 16)
  let e := digit_u2 (code >>> 20)
  let f := digit_u2 (code >>> 24)
  if Nat.beq tag 15 then pins_u2[code/16]?.getD trueRow_u2
  else if Nat.blt tag 8 then
    (if lt_u2 a b && (lt_u2 b c && lt_u2 c d) then (quads_u2 a b c d)[tag]?.getD trueRow_u2 else trueRow_u2)
  else if Nat.beq tag 8 then
    (if lt_u2 a b && (lt_u2 b c && (lt_u2 c d && lt_u2 d e)) then
      [(turn_u2 a b c,false),(turn_u2 b c d,false),(turn_u2 c d e,false)] else trueRow_u2)
  else if Nat.beq tag 9 then
    (if lt_u2 a b && (lt_u2 b c && (lt_u2 c d && (lt_u2 d e && lt_u2 e f))) then
      [(turn_u2 a b c,true),(turn_u2 b c d,true),(turn_u2 c d e,true),(turn_u2 d e f,true)] else trueRow_u2)
  else if Nat.beq tag 10 then
    (if lt_u2 a b && (lt_u2 b c && (lt_u2 c d && (lt_u2 a e && (lt_u2 e f && lt_u2 f d)))) then
      [(turn_u2 a b c,false),(turn_u2 b c d,false),(turn_u2 a e f,true),(turn_u2 e f d,true)] else trueRow_u2)
  else if Nat.beq tag 11 then
    (if lt_u2 a b && (lt_u2 b c && (lt_u2 a d && (lt_u2 d e && (lt_u2 e f && lt_u2 f c)))) then
      [(turn_u2 a b c,false),(turn_u2 a d e,true),(turn_u2 d e f,true),(turn_u2 e f c,true)] else trueRow_u2)
  else trueRow_u2

theorem trueRow_sat_u2 (v) : Sat_u2 v trueRow_u2 := by
  cases h : v 0 <;> simp_all [Sat_u2, Holds_u2, trueRow_u2]

theorem read_sat_u2 {v} {db : List Clause_u2} (hm : ∀ c ∈ db, Sat_u2 v c) (i : Nat) :
    Sat_u2 v (db[i]?.getD trueRow_u2) := by
  cases h : db[i]? with
  | none => exact trueRow_sat_u2 v
  | some c => exact hm c (List.mem_of_getElem? h)

def Packet_u2 (g : Table_u2) : Prop := ∀ a b c d : P_u2, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)

theorem quads_sat_u2 {g : Table_u2} (hp : Packet_u2 g) {a b c d : P_u2} (ab : a < b) (bc : b < c)
    (cd : c < d) : ∀ r ∈ quads_u2 a b c d, Sat_u2 (value_u2 g) r := by
  have pa := hp a b c d ab bc cd
  intro r h
  simp only [quads_u2, stripe_u2, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at h
  revert pa
  rcases h with h|h|h|h|h|h|h|h <;> subst r <;>
    simp only [Sat_u2, Holds_u2, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left, value_turn_u2] <;>
    cases g a b c <;> cases g a b d <;> cases g a c d <;> cases g b c d <;> first | decide | simp

theorem clause_of_u2 {v : Nat → Bool} {c : Clause_u2} (h : (∀ l ∈ c, v l.1 = !l.2) → False) :
    Sat_u2 v c := by
  refine Classical.byContradiction fun hn => h ?_
  intro l hl
  obtain ⟨i, t⟩ := l
  have hne : v i ≠ t := fun e => hn ⟨(i, t), hl, e⟩
  cases hv : v i <;> cases t <;> first | rfl | exact absurd hv hne

theorem premise_sat_u2 {g : Table_u2} (hp : Packet_u2 g) (hg : ∀ r ∈ pins_u2, Sat_u2 (value_u2 g) r)
    (n5 : ∀ a b c d e : P_u2, a < b → b < c → c < d → d < e →
      ¬ (g a b c = true ∧ g b c d = true ∧ g c d e = true))
    (n6 : ∀ a b c d e f : P_u2, a < b → b < c → c < d → d < e → e < f →
      ¬ (g a b c = false ∧ g b c d = false ∧ g c d e = false ∧ g d e f = false))
    (n44 : ∀ a b x y u v : P_u2, a < x → x < y → y < b → a < u → u < v → v < b →
      ¬ (g a x y = true ∧ g x y b = true ∧ g a u v = false ∧ g u v b = false))
    (n35 : ∀ a b x u v w : P_u2, a < x → x < b → a < u → u < v → v < w → w < b →
      ¬ (g a x b = true ∧ g a u v = false ∧ g u v w = false ∧ g v w b = false))
    (code : Nat) : Sat_u2 (value_u2 g) (premise_u2 code) := by
  unfold premise_u2
  dsimp only
  split
  · exact read_sat_u2 hg _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      exact read_sat_u2 (quads_sat_u2 hp (lt_sound_u2 h.1) (lt_sound_u2 h.2.1) (lt_sound_u2 h.2.2)) _
    next => exact trueRow_sat_u2 _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      apply clause_of_u2; intro hc; apply n5 _ _ _ _ _ (lt_sound_u2 h1) (lt_sound_u2 h2) (lt_sound_u2 h3) (lt_sound_u2 h4)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn_u2, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat_u2 _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      apply clause_of_u2; intro hc; apply n6 _ _ _ _ _ _ (lt_sound_u2 h1) (lt_sound_u2 h2) (lt_sound_u2 h3) (lt_sound_u2 h4) (lt_sound_u2 h5)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn_u2, Bool.not_true] at hc
      exact hc
    next => exact trueRow_sat_u2 _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      apply clause_of_u2; intro hc; apply n44 _ _ _ _ _ _ (lt_sound_u2 h1) (lt_sound_u2 h2) (lt_sound_u2 h3) (lt_sound_u2 h4) (lt_sound_u2 h5) (lt_sound_u2 h6)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn_u2, Bool.not_true, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat_u2 _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      apply clause_of_u2; intro hc; apply n35 _ _ _ _ _ _ (lt_sound_u2 h1) (lt_sound_u2 h2) (lt_sound_u2 h3) (lt_sound_u2 h4) (lt_sound_u2 h5) (lt_sound_u2 h6)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn_u2, Bool.not_true, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat_u2 _
  exact trueRow_sat_u2 _

/-! ## Clauses as bit masks -/

/-- A clause: bit `i` of `p` is the literal `value_u2 i`, bit `i` of `q` is its negation. -/
structure Cl_u2 where
  p : Nat
  q : Nat

def CSat_u2 (g : Table_u2) (c : Cl_u2) : Prop :=
  ∃ i, (c.p.testBit i = true ∧ value_u2 g i = true) ∨ (c.q.testBit i = true ∧ value_u2 g i = false)

def taut_u2 : Cl_u2 := ⟨1, 1⟩

theorem taut_sat_u2 (g : Table_u2) : CSat_u2 g taut_u2 := by
  cases h : value_u2 g 0
  · exact ⟨0, Or.inr ⟨by decide, h⟩⟩
  · exact ⟨0, Or.inl ⟨by decide, h⟩⟩

theorem tb_or_u2 (x y i : Nat) : (Nat.lor x y).testBit i = (x.testBit i || y.testBit i) :=
  Nat.testBit_or x y i

theorem tb_and_u2 (x y i : Nat) : (Nat.land x y).testBit i = (x.testBit i && y.testBit i) :=
  Nat.testBit_and x y i

theorem tb_one_u2 (u i : Nat) : (Nat.shiftLeft 1 u).testBit i = decide (u = i) := by
  show (1 <<< u).testBit i = _
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

def addLit_u2 (c : Cl_u2) (l : Lit_u2) : Cl_u2 :=
  cond l.2 ⟨Nat.lor c.p (Nat.shiftLeft 1 l.1), c.q⟩ ⟨c.p, Nat.lor c.q (Nat.shiftLeft 1 l.1)⟩

def ofClause_u2 : Clause_u2 → Cl_u2
  | [] => ⟨0, 0⟩
  | l :: ls => addLit_u2 (ofClause_u2 ls) l

theorem addLit_mono_u2 {g : Table_u2} {c : Cl_u2} (l : Lit_u2) (h : CSat_u2 g c) : CSat_u2 g (addLit_u2 c l) := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨x, t⟩ := l
  refine ⟨i, ?_⟩
  cases t
  · show ((c.p).testBit i = true ∧ _) ∨ ((Nat.lor c.q (Nat.shiftLeft 1 x)).testBit i = true ∧ _)
    rw [tb_or_u2]
    rcases hi with h | h
    · exact Or.inl h
    · exact Or.inr ⟨by rw [h.1]; rfl, h.2⟩
  · show ((Nat.lor c.p (Nat.shiftLeft 1 x)).testBit i = true ∧ _) ∨ ((c.q).testBit i = true ∧ _)
    rw [tb_or_u2]
    rcases hi with h | h
    · exact Or.inl ⟨by rw [h.1]; rfl, h.2⟩
    · exact Or.inr h

theorem addLit_hit_u2 {g : Table_u2} (c : Cl_u2) (l : Lit_u2) (h : Holds_u2 (value_u2 g) l) : CSat_u2 g (addLit_u2 c l) := by
  obtain ⟨x, t⟩ := l
  refine ⟨x, ?_⟩
  unfold Holds_u2 at h
  cases t
  · show ((c.p).testBit x = true ∧ _) ∨ ((Nat.lor c.q (Nat.shiftLeft 1 x)).testBit x = true ∧ _)
    rw [tb_or_u2, tb_one_u2]
    exact Or.inr ⟨by simp, h⟩
  · show ((Nat.lor c.p (Nat.shiftLeft 1 x)).testBit x = true ∧ _) ∨ ((c.q).testBit x = true ∧ _)
    rw [tb_or_u2, tb_one_u2]
    exact Or.inl ⟨by simp, h⟩

theorem ofClause_sat_u2 {g : Table_u2} : ∀ (cl : Clause_u2), Sat_u2 (value_u2 g) cl → CSat_u2 g (ofClause_u2 cl) := by
  intro cl
  induction cl with
  | nil => intro h; obtain ⟨_, hl, _⟩ := h; exact absurd hl List.not_mem_nil
  | cons l ls ih =>
    intro h
    obtain ⟨x, hx, hv⟩ := h
    show CSat_u2 g (addLit_u2 (ofClause_u2 ls) l)
    rcases List.mem_cons.mp hx with e | hx'
    · subst e; exact addLit_hit_u2 _ _ hv
    · exact addLit_mono_u2 l (ih ⟨x, hx', hv⟩)

/-! ## Resolution on masks -/

theorem pow2_of_and_pred_u2 : ∀ R : Nat, R ≠ 0 → R &&& (R - 1) = 0 → ∃ u, R = 2 ^ u := by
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
def low_u2 (c : Nat) : Nat := Nat.xor c (Nat.land c (Nat.sub c 1))
/-- `x` is a power of two inside `c` -/
def single_u2 (c x : Nat) : Bool :=
  Nat.beq (Nat.land x (Nat.sub x 1)) 0 && (!Nat.beq x 0 && Nat.beq (Nat.land c x) x)
/-- `a` without the bits of `x` -/
def drop_u2 (a x : Nat) : Nat := Nat.xor a (Nat.land a x)

theorem tb_drop_u2 (a x i : Nat) : (drop_u2 a x).testBit i = (a.testBit i && !x.testBit i) := by
  show (a ^^^ (a &&& x)).testBit i = _
  simp only [Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases x.testBit i <;> rfl

theorem single_bit_u2 {c x : Nat} (h : single_u2 c x = true) : ∃ u, x = 2 ^ u ∧ c.testBit u = true := by
  unfold single_u2 at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hx0 : x ≠ 0 := fun e => by rw [e] at h2; exact absurd h2 (by decide)
  obtain ⟨u, hu⟩ := pow2_of_and_pred_u2 x hx0 (Nat.eq_of_beq_eq_true h1)
  refine ⟨u, hu, ?_⟩
  have h3' : Nat.land c x = x := Nat.eq_of_beq_eq_true h3
  have := congrArg (fun y => y.testBit u) h3'
  simp only [tb_and_u2, hu, Nat.testBit_two_pow_self, Bool.and_true] at this
  exact this

/-- resolve_u2 on a variable that is positive in the first clause and negative in the second -/
theorem resolve_core_u2 {g : Table_u2} {ap aq bp bq u : Nat} (_hau : ap.testBit u = true)
    (_hbu : bq.testBit u = true) (ha : CSat_u2 g ⟨ap, aq⟩) (hb : CSat_u2 g ⟨bp, bq⟩) :
    CSat_u2 g ⟨Nat.lor (drop_u2 ap (2 ^ u)) bp, Nat.lor aq (drop_u2 bq (2 ^ u))⟩ := by
  cases hv : value_u2 g u
  · obtain ⟨i, h | h⟩ := ha
    · have hi : u ≠ i := fun e => by subst e; rw [hv] at h; exact Bool.false_ne_true h.2
      refine ⟨i, Or.inl ⟨?_, h.2⟩⟩
      show (Nat.lor (drop_u2 ap (2 ^ u)) bp).testBit i = true
      rw [tb_or_u2, tb_drop_u2, Nat.testBit_two_pow, h.1]; simp [hi]
    · refine ⟨i, Or.inr ⟨?_, h.2⟩⟩
      show (Nat.lor aq (drop_u2 bq (2 ^ u))).testBit i = true
      rw [tb_or_u2, h.1]; rfl
  · obtain ⟨i, h | h⟩ := hb
    · refine ⟨i, Or.inl ⟨?_, h.2⟩⟩
      show (Nat.lor (drop_u2 ap (2 ^ u)) bp).testBit i = true
      rw [tb_or_u2, h.1, Bool.or_true]
    · have hi : u ≠ i := fun e => by subst e; rw [hv] at h; exact Bool.false_ne_true h.2.symm
      refine ⟨i, Or.inr ⟨?_, h.2⟩⟩
      show (Nat.lor aq (drop_u2 bq (2 ^ u))).testBit i = true
      rw [tb_or_u2, tb_drop_u2, Nat.testBit_two_pow, h.1]; simp [hi]

/-- Linear resolution step: the first clash, positive in `a` first. No clash keeps `a`. -/
-- The first test reads all four masks, so the kernel evaluates them here and no chain of
-- unevaluated clauses builds up.
def resolve_u2 (a b : Cl_u2) : Cl_u2 :=
  let c1 := Nat.land a.p b.q
  let c2 := Nat.land a.q b.p
  cond (Nat.beq (Nat.lor c1 c2) 0) a
    (cond (Nat.beq c1 0)
      (let x := low_u2 c2
       cond (single_u2 c2 x) ⟨Nat.lor (drop_u2 b.p x) a.p, Nat.lor b.q (drop_u2 a.q x)⟩ taut_u2)
      (let x := low_u2 c1
       cond (single_u2 c1 x) ⟨Nat.lor (drop_u2 a.p x) b.p, Nat.lor a.q (drop_u2 b.q x)⟩ taut_u2))

theorem resolve_sound_u2 {g : Table_u2} {a b : Cl_u2} (ha : CSat_u2 g a) (hb : CSat_u2 g b) :
    CSat_u2 g (resolve_u2 a b) := by
  obtain ⟨ap, aq⟩ := a
  obtain ⟨bp, bq⟩ := b
  unfold resolve_u2
  dsimp only
  cases Nat.beq (Nat.lor (Nat.land ap bq) (Nat.land aq bp)) 0
  case true => exact ha
  cases Nat.beq (Nat.land ap bq) 0
  · cases hs : single_u2 (Nat.land ap bq) (low_u2 (Nat.land ap bq))
    · exact taut_sat_u2 g
    · obtain ⟨u, hu, hcu⟩ := single_bit_u2 hs
      show CSat_u2 g ⟨Nat.lor (drop_u2 ap (low_u2 (Nat.land ap bq))) bp, Nat.lor aq (drop_u2 bq (low_u2 (Nat.land ap bq)))⟩
      rw [hu]
      rw [tb_and_u2] at hcu
      simp only [Bool.and_eq_true] at hcu
      exact resolve_core_u2 hcu.1 hcu.2 ha hb
  · cases hs : single_u2 (Nat.land aq bp) (low_u2 (Nat.land aq bp))
    · exact taut_sat_u2 g
    · obtain ⟨u, hu, hcu⟩ := single_bit_u2 hs
      show CSat_u2 g ⟨Nat.lor (drop_u2 bp (low_u2 (Nat.land aq bp))) ap, Nat.lor bq (drop_u2 aq (low_u2 (Nat.land aq bp)))⟩
      rw [hu]
      rw [tb_and_u2] at hcu
      simp only [Bool.and_eq_true] at hcu
      exact resolve_core_u2 hcu.2 hcu.1 hb ha

/-! ## The clause database: a binary trie keyed by `index + 2 ^ D` -/

inductive DB_u2 where
  | e : DB_u2
  | n : Cl_u2 → DB_u2 → DB_u2 → DB_u2

def DB_u2.get : DB_u2 → Nat → Cl_u2
  | .e, _ => taut_u2
  | .n v l r, k => cond (Nat.beq k 1) v
      (cond (Nat.beq (Nat.land k 1) 0) (DB_u2.get l (Nat.shiftRight k 1)) (DB_u2.get r (Nat.shiftRight k 1)))

/-- A node whose new left (right) child is evaluated before the node is built: the trie never
holds a chain of pending updates. -/
def DB_u2.nl (v : Cl_u2) (l r : DB_u2) : DB_u2 :=
  match l with
  | .e => .n v .e r
  | .n a b c => .n v (.n a b c) r

def DB_u2.nr (v : Cl_u2) (l r : DB_u2) : DB_u2 :=
  match r with
  | .e => .n v l .e
  | .n a b c => .n v l (.n a b c)

def DB_u2.set : Nat → DB_u2 → Nat → Cl_u2 → DB_u2
  | 0, t, _, _ => t
  | f + 1, .e, k, x => cond (Nat.beq k 1) (.n x .e .e)
      (cond (Nat.beq (Nat.land k 1) 0) (DB_u2.nl taut_u2 (DB_u2.set f .e (Nat.shiftRight k 1) x) .e)
        (DB_u2.nr taut_u2 .e (DB_u2.set f .e (Nat.shiftRight k 1) x)))
  | f + 1, .n v l r, k, x => cond (Nat.beq k 1) (.n x l r)
      (cond (Nat.beq (Nat.land k 1) 0) (DB_u2.nl v (DB_u2.set f l (Nat.shiftRight k 1) x) r)
        (DB_u2.nr v l (DB_u2.set f r (Nat.shiftRight k 1) x)))

def Good_u2 (g : Table_u2) : DB_u2 → Prop
  | .e => True
  | .n v l r => CSat_u2 g v ∧ Good_u2 g l ∧ Good_u2 g r

theorem get_sat_u2 {g : Table_u2} : ∀ (t : DB_u2) (k : Nat), Good_u2 g t → CSat_u2 g (t.get k)
  | .e, _, _ => taut_sat_u2 g
  | .n v l r, k, h => by
    have h' : CSat_u2 g v ∧ Good_u2 g l ∧ Good_u2 g r := h
    unfold DB_u2.get
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact get_sat_u2 r _ h'.2.2
      · exact get_sat_u2 l _ h'.2.1
    · exact h'.1

theorem nl_good_u2 {g : Table_u2} {v : Cl_u2} {l r : DB_u2} (hv : CSat_u2 g v) (hl : Good_u2 g l) (hr : Good_u2 g r) :
    Good_u2 g (DB_u2.nl v l r) := by
  cases l with
  | e => exact ⟨hv, trivial, hr⟩
  | n a b c => exact ⟨hv, hl, hr⟩

theorem nr_good_u2 {g : Table_u2} {v : Cl_u2} {l r : DB_u2} (hv : CSat_u2 g v) (hl : Good_u2 g l) (hr : Good_u2 g r) :
    Good_u2 g (DB_u2.nr v l r) := by
  cases r with
  | e => exact ⟨hv, hl, trivial⟩
  | n a b c => exact ⟨hv, hl, hr⟩

theorem set_good_u2 {g : Table_u2} {x : Cl_u2} (hx : CSat_u2 g x) :
    ∀ (f : Nat) (t : DB_u2) (k : Nat), Good_u2 g t → Good_u2 g (DB_u2.set f t k x)
  | 0, t, _, ht => ht
  | f + 1, .e, k, _ => by
    unfold DB_u2.set
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact nr_good_u2 (taut_sat_u2 g) trivial (set_good_u2 hx f .e _ trivial)
      · exact nl_good_u2 (taut_sat_u2 g) (set_good_u2 hx f .e _ trivial) trivial
    · exact (⟨hx, trivial, trivial⟩ : CSat_u2 g x ∧ True ∧ True)
  | f + 1, .n v l r, k, h => by
    have h' : CSat_u2 g v ∧ Good_u2 g l ∧ Good_u2 g r := h
    unfold DB_u2.set
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact nr_good_u2 h'.1 h'.2.1 (set_good_u2 hx f r _ h'.2.2)
      · exact nl_good_u2 h'.1 (set_good_u2 hx f l _ h'.2.1) h'.2.2
    · exact (⟨hx, h'.2.1, h'.2.2⟩ : CSat_u2 g x ∧ Good_u2 g l ∧ Good_u2 g r)

/-! ## The certificate stream

A block is a number whose top set bit marks its end. Tokens are read low_u2 bits first, as groups of six
bits: five value_u2 bits and a continuation bit. Token 0 ends a derived clause, token 1 is a new premise_u2
whose 28-bit code follows, token `v + 1` refers to the entry `v` places back. -/

def rdv_u2 : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, s, v, _ => (v, s)
  | f + 1, s, v, sh =>
    cond (Nat.beq (Nat.land s 32) 0)
      (Nat.lor v (Nat.shiftLeft (Nat.land s 31) sh), Nat.shiftRight s 6)
      (rdv_u2 f (Nat.shiftRight s 6) (Nat.lor v (Nat.shiftLeft (Nat.land s 31) sh)) (sh + 5))

-- The test on the resolvent makes the kernel evaluate it at once (a tautology is replaced by `taut_u2`).
def join_u2 (acc : Option Cl_u2) (c : Cl_u2) : Option Cl_u2 :=
  match acc with
  | none => some c
  | some a =>
    let r := resolve_u2 a c
    cond (Nat.beq (Nat.land r.p r.q) 0) (some r) (some taut_u2)

def KEY_u2 : Nat := 262144

structure St_u2 where
  db : DB_u2
  n : Nat
  acc : Option Cl_u2
  last : Cl_u2

def St_u2.ok_u2 (g : Table_u2) (t : St_u2) : Prop :=
  Good_u2 g t.db ∧ (∀ c, t.acc = some c → CSat_u2 g c) ∧ CSat_u2 g t.last

/-- The tokens of one block. -/
def inner_u2 : Nat → St_u2 → Nat → St_u2
  | 0, t, _ => t
  | f + 1, t, s =>
    cond (Nat.beq s 1) t
      (match rdv_u2 8 s 0 0 with
       | (v, s') =>
         cond (Nat.beq v 0)
           (match t.acc with
            | none => inner_u2 f t s'
            | some c => inner_u2 f ⟨DB_u2.set 20 t.db (Nat.add t.n KEY_u2) c, t.n + 1, none, c⟩ s')
           (cond (Nat.beq v 1)
             (let c := ofClause_u2 (premise_u2 (Nat.land s' 268435455))
              inner_u2 f ⟨DB_u2.set 20 t.db (Nat.add t.n KEY_u2) c, t.n + 1, join_u2 t.acc c, t.last⟩
                (Nat.shiftRight s' 28))
             (inner_u2 f ⟨t.db, t.n, join_u2 t.acc (DB_u2.get t.db (Nat.add (Nat.sub t.n (Nat.sub v 1)) KEY_u2)),
               t.last⟩ s')))

/-- All blocks. The test on the counter makes the kernel finish a block before the next one. -/
def outer_u2 (blk_u2 : Nat → Nat) (NB F : Nat) : Nat → Nat → St_u2 → St_u2
  | 0, _, t => t
  | f + 1, j, t =>
    cond (Nat.blt j NB)
      (let t' := inner_u2 F t (blk_u2 j)
       cond (Nat.beq t'.n 0) (outer_u2 blk_u2 NB F f (j + 1) t') (outer_u2 blk_u2 NB F f (j + 1) t'))
      t

theorem join_sat_u2 {g : Table_u2} {acc : Option Cl_u2} {x : Cl_u2} (ha : ∀ c, acc = some c → CSat_u2 g c)
    (hx : CSat_u2 g x) : ∀ c, join_u2 acc x = some c → CSat_u2 g c := by
  intro c h
  cases acc with
  | none => simp only [join_u2, Option.some.injEq] at h; subst h; exact hx
  | some a =>
    simp only [join_u2] at h
    cases hb : Nat.beq (Nat.land (resolve_u2 a x).p (resolve_u2 a x).q) 0
    · rw [hb] at h; simp only [cond_false, Option.some.injEq] at h; subst h; exact taut_sat_u2 g
    · rw [hb] at h; simp only [cond_true, Option.some.injEq] at h; subst h
      exact resolve_sound_u2 (ha a rfl) hx

theorem inner_ok_u2 {g : Table_u2} (hprem : ∀ code, Sat_u2 (value_u2 g) (premise_u2 code)) :
    ∀ f t s, St_u2.ok_u2 g t → St_u2.ok_u2 g (inner_u2 f t s) := by
  intro f
  induction f with
  | zero => intro t s h; exact h
  | succ f ih =>
    intro t s ht
    obtain ⟨hdb, hacc, hlast⟩ := ht
    rw [inner_u2]
    cases Nat.beq s 1
    · simp only [cond_false]
      generalize rdv_u2 8 s 0 0 = r
      obtain ⟨v, s'⟩ := r
      dsimp only
      cases Nat.beq v 0
      · cases Nat.beq v 1
        · exact ih _ _ ⟨hdb, join_sat_u2 hacc (get_sat_u2 t.db _ hdb), hlast⟩
        · have hc := ofClause_sat_u2 _ (hprem (Nat.land s' 268435455))
          exact ih _ _ ⟨set_good_u2 hc _ _ _ hdb, join_sat_u2 hacc hc, hlast⟩
      · cases ha : t.acc with
        | none => exact ih _ _ ⟨hdb, hacc, hlast⟩
        | some c =>
          exact ih _ _ ⟨set_good_u2 (hacc c ha) _ _ _ hdb, (fun _ h => by cases h), hacc c ha⟩
    · exact ⟨hdb, hacc, hlast⟩

theorem outer_ok_u2 {g : Table_u2} (hprem : ∀ code, Sat_u2 (value_u2 g) (premise_u2 code)) (blk_u2 : Nat → Nat)
    (NB F : Nat) : ∀ f j t, St_u2.ok_u2 g t → St_u2.ok_u2 g (outer_u2 blk_u2 NB F f j t) := by
  intro f
  induction f with
  | zero => intro j t h; exact h
  | succ f ih =>
    intro j t ht
    rw [outer_u2]
    cases Nat.blt j NB
    · exact ht
    · simp only [cond_true]
      have h' := inner_ok_u2 hprem F t (blk_u2 j) ht
      cases Nat.beq (inner_u2 F t (blk_u2 j)).n 0
      · exact ih _ _ h'
      · exact ih _ _ h'

def empty_u2 (c : Cl_u2) : Bool := match c with
  | ⟨p, q⟩ => Nat.beq p 0 && Nat.beq q 0

def start_u2 : St_u2 := ⟨.e, 0, none, taut_u2⟩

theorem refute_u2 {g : Table_u2} (hprem : ∀ code, Sat_u2 (value_u2 g) (premise_u2 code)) (blk_u2 : Nat → Nat)
    (NB F G : Nat) (h : empty_u2 (outer_u2 blk_u2 NB F G 0 start_u2).last = true) : False := by
  have hs := (outer_ok_u2 hprem blk_u2 NB F G 0 start_u2 ⟨trivial, (fun _ h => by cases h), taut_sat_u2 g⟩).2.2
  generalize (outer_u2 blk_u2 NB F G 0 start_u2).last = r at h hs
  obtain ⟨p, q⟩ := r
  simp only [empty_u2, Bool.and_eq_true] at h
  have hp : p = 0 := Nat.eq_of_beq_eq_true h.1
  have hq : q = 0 := Nat.eq_of_beq_eq_true h.2
  subst hp hq
  obtain ⟨i, hi | hi⟩ := hs <;> simp at hi

end CC8

namespace CC8

def blk_u2 (j : Nat) : Nat :=
  (cond (Nat.blt j 17) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x400ff00cba670400fd00cba6504012000eb9650400fe00db9650400fc00db9630400fa00db9610400f800ba9670400f600ba9620400f400ba9600400c3b4032e194100f0f000b98610400c3a4032dd94100d0ec00b97610402c02a5d941001e40321d8c1001dc0321d841001d402a1d841001cc40098765040071000001f040261d8c1003d0032e5581001ec03e1d501001e40361d501001dc0321d501001d40321d481001cc0321d401002b0032d9501002bc02e594c1002d802dd9401002d0029d9401002c8025d9401002c019c021d940100280032d9181001f8032d91010028402e591c1001fc02e59141001f402e590c101b008754604064021d51010028001d95181001f801d95081001b8032d8d0100000003c1008763504038021d4d8100c0087534040073007653204006800b962304018021d4981004008752404000000af04021d4881001a001d949010019801d94881001c402d0c941001bc02d0c8c1001b40250c8c1001ac0210c841001a401d0c8c10019c01d0c841001940190c8c10018c0190c841001840150c8c101f0054321040000009f04032d858100400b9617040000006f0402e5854101500432170404c010c85410110043213040000002f0401d9408100a00621020402001484081006004210404010010840010000002fc10032102040000008f0400001fc1 0x4321d4e01008e832d94e01009d032e50e01004ac32a50e01005b032dd0e01008c832d90e01007d421d50e01006b421950e01008e81d950e01004903fc32a60a010099032e5ca01003ec32a5ca01003e432a58a01008f832e54a01003d432a54a01003c032a14a01004d032dd4a01006fc321d4a01007e032d94a01007d832d90a01006e421d50a01004a832dcca01007c032d8ca01006cc21d4ca01005ac2194ca01007e01d94ca010089032e5c601002ec32a5c601006a421d506010069c21d4c601002d432a5c201002cc32a5820100684321d4201005fc21d50201005f421d4c201006d832d88201005e421d48201006c832d84201005d421d44201006f01d944201007942e8842010078c21c842010078429884201006fc25884201006f41d884201006ec25484201006e421484201006dc1d484201006d419484201006cc25084201006c421084201006bc1d084201006b419084201006ac15084201006a420c842010069c1cc842010069418c842010068c14c8420101400fedc50404803fb704101000edcb70403803b72d4100c00edcb30402803b7294100800edca304017600dcb9404034032ea4c100000017c100edc870401c0372610100b00da98004024400ca9840401c000033c100ca9820401002ea60810000000fc100ba98004074032e5c01001a803261c41001a002e61d41) (cond (Nat.blt j 3) 0x100eb3f90c864100eabed0c864100ea3ad0c864100e9be90c864100e93a90c864100e8ae90c864100e83a50c864100dfae50c864100df2a50c864100de82ea610c864100de2dd0c864100dda5d0c864100dd3d90c864100dcb990c864100dc2d90c864100dba990c864100db2590c864100dabd50c864100da3950c864100d9ad50c864100d92950c864100d8a550c864100d81950c8641007bfb72e8241007b7b725824100c93b6e5824100c8bae5942410079fb72d024100cd2d50c82410131e3edca1090401e1edc61090402f8eb961090401e50fec9880401e30fdc9880403290dcb9880401e50fea9880401e30fda9880400c6a80086ac01bf1ba0dca9880401bd0eba9880401bb0cba9880402bf0fecb680402bd0fdcb680401b51b00ca98580402f50cb97580401ac0ca975804027a0dc87580402781e70cb87580402761a30ca87580402af0dcb6580401a20ca965804022a0dc8658040087ac022717a0ca86580401a017b0ca98480402e00cb97480401770ca97480401750ca96480402ba0cb95480401710ca95480401b20cb754804023d0f8754804023b0d875480402390c875480402720cb654804016a1650ca98380402aa0cb97380401610ca97380402a60cb953804013d0ca953804017a0cb85380401360ca853804017a0cb75380402250f875380402230d87538040221 0x100dbfb72552410129bae59524100dafb72e8a41006e4da7b7298a4100d9fb7258a41011fbfae58a41011f3b6e58a4100d87b71d8a4100ee7b65d8a4100edfb25d8a4100ed7ae5d8a4100eceea5d8a41010846e7ae1d8a4100ffc6e6ea1d8a4100ff4ebae61d8a4100684cc7b7290a4100cbfb7250a410119bae590a4100fd4e9a61d90a410118bae58ca4100fc4e8a61d8ca41005fee614ca41010f2e594ca41011c3fad0ca41011bbae50ca41011b3aa50ca41011aaea50ca41011a06a2e610ca410119ae5d0ca4101193f990ca410118bad90ca4101183a990ca41010fae990ca41010f3f950ca41010ebad50ca41010e3e950ca41010dba950ca41010d04fe6150ca41010ca9d50ca41010c25d50ca41010bbd950ca41010b39950ca41010aad950ca41010a29950ca4100adfb72e864100494ad7b729864100acfb725864100fabfae5864100fa3b6e58641003efb6a5864100aafb71d864100c8fb25d864100c86ea5d864100dbfb21d864100db449eea1d864100dacbf2e61d8641009ffb72d4641003b49f7b729464100ed3ae594641009e7b72d064100ec3ae59064100ebbae58c64100eb2e590c641009c7b72c8641002fc9bfb7288641002efb698864100e93ae58864100cccb9261d8864100e82e5908641004aae60c864100afa61cc864100deae58c8641002e6614c8641)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x1014cd7bd0e194a81017b550dd8ac1016f97ad0dd94a81016b9cb2d868101588bea1dae86c1016be596e86c1016b6592e86c1016ae58ae86c1016fd0cae86c1016f50cad86c1016965ae9068100b9214a586c100cb60ca586c1016d50ca586c1016cd0c9d86c1016910dd946810168909d9468101680c9d94681016ad0c9946c1016a50c98c6c10169d0c9486c1015be592e82c10168d0cae82c1015ae586e82c1015f65ec8428100bce0e50828100bc60e584281015ddd6484281015d5d2484281015cd0e484281015c50dc84281015c50c9842c1015b551884281015ad4d884281015a50d884281015a50c9442c1015950d48428100fdbfb72ea4100990fd3fb729a41009f8988fcbb729da41011a8fc3b725da41011a3fae5da410119bb6e5da4101193faa5da41011888dbb6a5da4101183eea5da41010fbaea5da41012b0f8bb721da41012a898bb6e1da410023e20129c9848afb6a1da41012948ffaea1da410128c8f76ea1da4100edfb72e964100894ed7b729964100ecfb7259641013abfae59641007f7b6a5964100eb7b72e9241007eceafb729924100ea7b725924101383fae59241012fbb6e59241007c7b6a5924100e87b71d924100fe7b25d924100fdfae5d924100fd6ea5d92410118fb21d9241011847eeea1d9241010fcfc2e61d924100dcfb72d524100784dc7b7295241 0x61f2a528101ba25f2d928101b9a1f2d928101b92572d928101b8a172d928101b81d72d9281019d10b21dae92c101b86596e92c1010aaa1ee52c1019b909a1dae52c10109aa1ed92c1017ee61ed92c100fe2616d92c100ffa1eea528100ff21ee9928101ac65ae95281015db72390ec1018fa1db24ec101a9a1f2d8e8101a92172d8e8101a89d72d8e8100fc2a1ed0ec100f92616d0ec101a86596d0ec100fa21ee90e81018b96fe1da50ec1016f61e594e8100eea165d0e81016e61e590e8100eda16590e81018921db2cac10188a1db28ac101a9590f28ac1014f6132a4a810199a172d8a8101991d72d8a810198a132d8a81019820f2d8a81018f99e50f2d8a81019dd0f258a81017c0ea21dae8ac1018f6596e8ac1019c5d0ee8ac100e92a1ed8ac1015e661ed8ac100dda616d8ac100efe60ed8ac10199e50ed8ac10199550ed8ac100dda1ee98a81019850ee98a81018fe50e98ac1018f550e98ac1016d8dc21da90ac1015961d258ac100d8a15258ac100d8214e58ac1018ccdce10e58ac1018c5d0e58ac1018bd50e58ac1016a14e61da50ac100cda14e50ac1016914d61da4cac100df60e5d4a81014c61e594a8100de60e594a81018850e594a8100caa165d0a8100dce0e5d0a8100c9a16590a8100dbe0e590a8100db60e550a8100c82165cca81013fe1e58ca8100bf21658ca81) (cond (Nat.blt j 7) 0x46f97999f19816d0cccb0f0352cd6e003a06652ed5e36f0426330edb621906a0ed8ac11b367763d26d216c4a0ed5b54b000ba9780036ea5c16ee6ec4e642236e32c00da967058998f918fb6ea5a410cba97805b960ee98a811b9671637267729641a042ea50e01edb6419043916b129c04f86a8edcfbab0404f6dcfebaa0406a4dceba8a0402e56a2dced98a0406a0dceb98a0406ac67edcea98a04067cdceba7a04067adceb97a040678dcea97a0404f8b8ea97a0407addb9fe6b04073c87fdc6a04073a87feb6a04073887fdb6a0404bc66cdcaeb6b04066adc9eb6b0404b6da9eb6b040666dc8eb6b040664dc7eb6b0406bcd97eb6b0406bac97eb6b0406b8a97eb6b040726d87eb6b040724c87eb6b0407224bca87eb6b040636dc9ea6b04076ddb9ea6b040632dc7ea6b0406aad97ea6b0406a8c97ea6b0406a6b97ea6b0406f4d87ea6b0406f2c87ea6b0406f04a8b87ea6b040624dc7e96b0407366ec87dcb6a0406ea87dc96a0406e887cba6a0406256e687ca96a0406e4675987ba6b040731b96ea5b0405f6dceb65a0404645f4dcaeb4b040460da9eb4b0405f0dc8eb4b0405eedc6eb4b0405ecdcbea4b040723b96ea4b0405e8dc9e64b040434da9e64b0405e4dc7e64b0405e2dcea94a0405e0dceb64a0406a8876cb4b0406a6876ca4b04072a87cb94a04072885cb94a0405bf 0x402150901752961b05bc00363543960b07ad9486415efc9db65a07ae54864183c952a040743961b05793ae5c86416bd32f060a02150c201eb975290550dc86c10c975480405734e33e76be3323ed0874308043f71d20174c963a0407e45be1a60feb94805f84d9c2adead8857a50b001d95001152f5ae0ca0fccfc4321502012c3fae160127aea58a4101df4025d88c123d24a957cd7c568041461ccfc076f6e66ec00b762305fc87d48eda5f15ef33f0a37a35f95e14241ca8d5f832150e01a85b64b0616ea52810feba8804ce4073746d3b93300a86aa5770690d7e0ad9b99b81d4e58ac11ef5f350ce4032e5e03753d551ad3f99086416bf739642a04033761700fdba404cf4195c88036ea4c1655a1cc0ec9ca9a8c1887ac3f710e01103814f44c81dbfa988641223320f298a815ee6b63002ff3ae3255a122f0ca743805cad9f9d461117b0aa8fcdad05d002a5d1c11e30c874380461c07283aa67b68c855a16cfb6e50a4119ad9ac9ac1d4e50ac1ea97329046f978b236a5e810fdc838040db9e64b076e7952c12f95603607204ec4e25ed5e7759643a07b6d95241698a56f54c9906c100c90c843f6e0e0152b0fda83804bdd4f0e0fdba8804ea59b8a0fdb988043f6e5e010fdb94804406d5af975b43b06e5d4ca416a34aa4a05b70e700bc1681799bdc5ed96219065ced8ac11b8))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x15a40c9f56e96d88feea7992c17ef62b01583aea5924162942922c27018501acd7e98b17d9489c6287ec4fe42833d22b3710c76108045060e81c513f21361a20e700ea945048e55f93889b470c87328054ecc9d9068100899ab018eeeb9421904bc5cfd591bd617258a817621432590e015361e3527641a055ddb91d6e90e810002590c413a785c963a048017b17f8f57836157a57606184183f07f5e84f400e9640058e8184e90da94ac325952015b46a91f90fdc758047806082a0b5f72284ed32c3600c2dc43e21418405201fd33f532761b042d4214c82013bf85c743a05d00eb418396330ca7538059c29d6e52c175ba94a043fae9e01eba96190405be3a906391d8dd85cf51c9347a2a10feb978043fae62017a37a147e4644723bc47c5dc9c214c420100feba4043896f870076430051f54858998a04d89eb64319047d443b10ac46ea5c86416fc36e0619c187aa5d4a4106206301fc99a18c01b4037d4745b40a00a15ecb97531905999988eb05c86e03f829eea58ca41ea962190418002590c012bad90c24157d3b7975b64b04add9b4dc50458852ba9521905301cadcbdcc418b25ac37706085ffdf0096432043fad920143c064717b97901f83f7216017b71aa83c972a046ad66f127f83c962a042bc210c42015744ae3ae2af35985500b9747056ec66641b4754962b060f1d4a81 0x15b6182e02f00466065d818fc73473667d46877e0656a913c0e40beba94219056d1a80fcc5a01bc029d50414e52019606356330f2a97b64b04ace9d6d92c126ceb6321905ac05993975b63b051c02ec3be17250a8185c943a05f902c03d50b99c402d2e1de59d10fc31d90e01242e036b52322e6062c97d42ae597ad2c1229010e9cb9dc850a85328043e14ca01062a06e803ad91415f020b2402be2ec5efa96eb4b0404347280ca5328052b9dac196366a435060f803ae51414b7eb64219057a9aa8ade9d6d0ec10ca752804300ca85005cd82f4dd10f96a41bc1c002b34a8076430805c815ecee9676400a853706a16d0ec1ba8321905707b7af070ba9641907ad9042411360043101059d421cc4201ba9741906ea5cc64159701bf8186d060edce81932062e1bc1bc98e50919ad0e4182007e0664a70098421059e9f28ebdbccb00b754104025d504147e619e82b8186400cb8520530998d0b1b66d12d01bc5cd599818266204620ba64380440645b9b95ea4b0488c02e5d4011290018642616303fb009761304e98325d0e013a100cb75005c801946d803a991415b285ba43a040214c981065779682a9906e82c1fea6419059818f98b3aa5d064197ba43a04c9d042810c973280405bf5bd5bb2301ee5f992c10085426058bd8dddc1fcc285d6e992816f300fe04f0183c0ed203214ca01) (cond (Nat.blt j 11) 0x46061c818786f34be0639d8e4f35cadca40325d4815722a153012a060f50bd4dd90a81661009642504f95dedde485f8084e1eb438c2a46061a40061d15bc183a63f3e477877a27e0638c49019f5094310804186d6ee4b91375b8146a8192b4e71e237d1671f6175c7db64a043820f1d0a81eb974290401a70c6a418bc4e16f8003e058c4c96cc6f538819261a51a685ba64a0469c18ba4bf6f601df86e06a15cc3d18dd4ec3250c201061852943d55d00065914cc18b96e54b07fc7785d2f86e43093dc18c4fd2898d403f52407764bc1b7372063bc01d50d417f9005430205b852b1377e2f02ea4a000c7532045b87a03f714e0113cc5db64a060f150a81016901d43ac183953013900cc9dc9dd1aed299bb419b47d8dc19617448dde02b8298b1018af0e85ff074694e590a8131cfd0eb9541905ce9300193719be9dd58d0193e4a30feb958043ec3f2e54c8641061ed7c1cf41e03c2ea5506410e41c898a07873842e5cc8641400063f94865d4c86410f7765061dc9c45018b4193720193047c1ab007653005d8c325d4e0126e0ccba96549053f018730f301dd9dd2ea5d5241eb975490418700f00001cc84c17ee0087324040061ed7ac1a85acc9504281087320804017e1b40c96538052d40173532741b05adfae5d0641018ed8e58dc20a36ad061c568c280f89cb02e4046713d0bf 0x173100f6545041825ea9f65b04dd25d6992c12a717c01f88197776352e775178009843105fe4ee419019bf066f4186d06085ef5ee47bc021d0d81294e8c80aa8ab1fa1f988d5300b964105ff486685b4568132062a431e014187b06495db86955907946062fdca92ddef6e79952811321e258000542110548018b20785e900197012e7f95271bc1b0061dc2062edc992ed2cdee5d12f1bf4fd0e30b87bf7003ea1e14622631bfeb65209040009543105ef5efc032591010724fa4f6185b803259501720543610b0418b472f1bb0688a54ae86c11a800cba1505d8400d8d9d816ba96519046ad2c018b0011e51d46a92bc18af01cbd3e9d857dc03ad90c12401950cc11750eb7e200e6544043fd3bc6bc6063c5ce85c54c030c96528044e8bb8db97fc00678419ba061bd4c8abc03a995c15fd97ba54a05fbdea472090a44e90019be066dc186c006543105eec03ad95415f5a96b54b06a5ed52c11327ec7a652b729651a05ce594a81eb65109041f138401343766ff0650689418a4061f923058c59018e6063918e569d3fd50dd86c1061a4595c8832211717b17ad4f72bd2691f2ba9621905a17752f0158818e16fc4e706e73400c975404b4ee2780c95438045163337a95b64b0428068c6d7236a56810eb1ec4af171ea9721904013e7b30e90afba9742904186e004a4dada067e81d8c4201)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x418b8062c868988c3254ca01a95b43b0418a4529631a054a590681181a1080187013a1eb7697ebeb9f64b044f0bcc057a7f3feba96905ec15ec79c4b83258c6011e3779feb631904186d147997a1af8bb54946844062bc7a69d6d8ec11681bd062061a84d1599f96ea58424122c015d0794a947a41804cc03b93f77c18ab2a401280d7eb7a92fa12700c9652048890ec3f719601064989bce89d846d85a4a8418a81dfadf8419b587c962a04bf418eb0fdc728046f5cb19068175c963a04dc2a5ad0ec163c00f98db1bfc03fad14101f85dfdec4196400dba9005eb1ea9a8939d3851d403210d011418ec091065c4bb8ae06ac7d407ae42b425063ec0214c8411f34f22b6c8da94a045f007ab7a767d4e25a7065ac193e20d310a02ea54e010ba9548072f6a5681063d402594c8173d060d021760dcc41876060c89bca01dd14fde999e12dd3ac59d688e9419661680619c6b06909060c5cc0d7aa2b51f467e005d0691cbdbdc18302407727a406598b8cab41a1d1ec7b6652ba1b0419a8063c0197f3364bc2e80b31a953c962a04590187175cb43a04680cf9bd407a077c57c37f76e539feb621904ff018ec13fad90641eb6fa4b045d85edbbc5a019fb060f85f059818b0061b018320e801da94d5df1de19b92b53844f5dd803fae941064ec18267256ff4e897ba64a07fad9464177d7e4 0x546a53bc338060dc06260c19fa3bb00eba95041a3a060d4cc88cd8fcd01fe9888182c10bb82003a08a020609dbf589d7f55890b10f09cc18bc065e1efc016b0fc0f5062ec9c9ef01977017c0cd0192aea96509041af1002cdfd41827060dcc7673cba57b8cc81a34068c818a8061c099403aa594122c5312b04e7065c41ae90c182200eba900419e56fd6275e0060f8182927b2eb2e16bd43400cbc9897ac1a2f764061b54bcab9394196f06b9c18e7063329636184067998996fc183d060a09e8b81d6590a8142afeb64290405e8068b1d84186a52c2ab0628818e432c32a33042c08db0d98182717d2f27a9065d000a20a34ad1fe064f4078c91c9579818e2068a9bdc188ca149d842811f40c8520804d892a81fc006ba01935064cd9c91fd8f9980c958e8325842010608dfdea5ac86c14697320019fb060a4295f9d6c81a43ad2f81adf07b4760659819c182b060848fc19f5470064d8c06a881aa053400b63200402d8c9c100b64200402d909c1feb610905cf002d90c0142a006421704fa55e4019040c13c4ec21d042016e6732961b046bc18605341a31b00019f007a7fe0e0501c12cc1811ac193b708d1194192b0608019ea7bc5a76cc6e45ee1ae531533061cc6bc67381f6532961b041a6112d061884070eb6f54b04ad1de8186f061f7fad95241003801f468c187701edc1aa2) (cond (Nat.blt j 15) 0x1063a50a41aeb064cc1e818aa699d81a627746e0674710c56d549549ffaa59641066c019ba06c9819e25ae06bfc192a066d0ad10c9d8d6752c98ae9468174ba51a05d2e94a81066942bc5067b419eb4fb5790641653ffc8ea97a0418ecfea6209065ce98ac10179c182806494c22bea6f54b04ddcfd8192e001942064a41c018a006aac18646707553e13e769e0c04781b8068a818730619d9cc006306e061f8e66a06ab5cf018bd3fd3ffec9651907b2594a41c96ea5b0725bad6c1066841af706bd419b300feb5505106bbc19aa72d0669325b952c136e1819bd5bd063ec32990e01a64b51b04fe5980864ba51a07fa944241001a3b00cb832057062061c802a594c163d321a62b51b04fcd8eb72ffaac183ba52a07fa94864100186c060c0f07a0ec12eeb6fe5b041ae806b995b018f4065c9bfc1ae1065f037210e01feb51090419740e34bc066996a85066b92f94f07c97e54b0490dc9728065cad46c1016a9fac18e8072018d14061901a6f066fd7d58c818520fec838043720ca0100c873504ea323ae5e810087322042e7fad94a4106c120eb6fa5b04ca558818e66f36f5062987d84843f0183162700187106190f841a770699c1935062d4183c06bf41aac066f8cfdfd1ae91d773fae68106699e87fad942417ac3a3062e773faa281ea9fb4b040060bdff4b88af42ec9627081968 (cond (Nat.blt j 16) 0x1001ae96e106aa018e3063bdf95cc55d81a2c62a6ef4f2062b41ab332606ad402dd91c106ccc02e990817a757800ba942049f165b306d90196748dfc196b281a3f068f57947065f4cec1a3b2775ef4af63fa90864175ba42a060ee90a81067d83fae0e012300065203051b8ff8193a0700710150ee82c167a00b654604ce404e606aa41bae22c26e0764208047065ec19351b3157ecab48b87ecde1d52e86c1064e08bc19ae065cae7a99681a654209059c8192e1b201384b3aa06594f8196e906814a02c043d224068065b4186e0018e343c0673762a685ba62a0419fb2bc5af068ac186c3a6065bc2e994e01fea65490404ba6a9069c018ab068b819aa2ab0638c2062fd0e0a889f8ad0182f2ba2a4065f16f8ae419f8012e4e817bd1e7faa59241076410804182cfea410904ada5d690ec162ba41a057c8197664c8c3fb21601067c54ac03b66a1069a0b981a750a03382a7678062e4a06580025d50c12fdeba95490419fc0649827672383771e606680007d3b3335675062d8bec19fb2e0065dc193b4ad181a2333f064c4192b0dc7538041aa9dcfeb7a0771ff9ac1b75e64b04cf405ee060c4193227d00193d66f0658419a1573063afaea54a41eba951906ea7996c1009852104025d444177106c8419b2063c019b8174172001c4d0ce9c18a0eba965904006f301aef0639cb3bb 0x101cc43fb662010658c1abe1370e213272e46873306be819353780b3065841b25060dde8c3fd7a01a7e67c62a07306e9019f0458b99c019a6066b019a8341c3906ac8eb98e8019485c12cfec1a8e5fb5f975ba62a05181fdcc0cb4308041a7563300db8320403995141f654319047e6e5f996c10fed8380479d2067cb63aa5e81972a61b040623065e5ff81ba106bf12dc1dc1973060a988419a53b73ab6eb001afb6a60638c18f16aa066902e9952013a9fea6519058bae7a99281066ec06ec1220b24380a372306ba81925064c43bc18c19fc06fa819e07735b8069b81827666063bc1af306bd4da019e60678802d9514153106d9432d50e01481be006a801a78678062dc18b9062f4fb419bcea7f64b05584c85d0ae86c13ed067c819ac0feb75804ce2dfa99281ea6321904bb7ea94a0472fa626576069a8cd9ad3fa98424174ba61a05d4a986c1529741a06e7a9d6810678c006580192b975a63b042a81ce17298e812f132e67c6ac007ea9f64b059990880064b18e58cd095bc01ab73350ef1c1a7500853220599818a7832ba1b059855a402e1cd4153faa586412eb0e8431065b6a5cc864100ffdba81ab132f5bf065cc70648819206bb4793b300fea650552e98a813f77ae5fb3ee57992c1b8ea95a04196b953a62b0403a5361065dc1971068069841af02e5dc7fa6b07e9908641))))) (cond (Nat.blt j 25) (cond (Nat.blt j 21) (cond (Nat.blt j 19) (cond (Nat.blt j 18) 0x106bfd0bc306e9018ba26472363906cd437214e016a4001bb006da819e813d346b41801a6d194975b42b046a04b06958da172d0a81175260063b95ed3ee17298a81a62b41b0559dee05d83c03b800669f25bad2c16b90849d4a468c6e4fec05b433a642ba1b053d418aa85ca64a0558ae9908641006884c95069884901b3f066f4372596016a906680032a540100cb95007257a92c1c95eb4b040325d4415a8feb954907fad0864100b642305aafb2590641101aea06b99892a56d0ac122c06699a7a616465ba42a042ec0068ec19744848c025d48c10708c1ab000873200549904281973b42b07fad0424116c652b41b045a125ff224019d8196d070e0186506fa1a341bee00965420419eb3a5067a419e716b4bf5274bd4e90dc9738043725d2013c32995201ec9532904025d4c4106a8036623f872cba65219047e1494186c00183d06f80025949811bb2548641722728749653a04fcc00658418630668c40c1aae17a6fe069e0183d7e10dc97580406aa26506194196f001b7406180193e3f906aa58ed9f419bb107d138727ad96811370dc954804ee12bc006dc418333f667a066e1cd83721520163312d066c4192606af4183e060f17ad8857944d01aab137c8eb54a05187fad48641066f402dd48c163c97ba65a06a5ed96c106ca41965001b2a7ac133631066cc19a7060cbae7d96c1 0x1068a40068d188c1af306ae52d9bb41b7706c6efea64219041b7e77076c328741a04fac361d0e010648763ae5e814692af068b81be83bc0689007ee53006aa018ff7e2768068ac1b7a4b6001be8575070c41a2e4b052f198c4006cf1a891b4a9d590006adc4068b061c1b3b060d16955cc7b47bc92a622306a9d8ed8f48c1c8c7b8491d0a1322ea65329041a743630ba0bbfeba6490419fc001b387e852c52a06b901aa2060d4888196556c06dd01a274b0001ab30098321040258c8016e306cd47ac5ec1f81aab067a81ba806b068986f4d06ed818fe060a159fb25d52417b8feb6329049f9bb58cd9e59dc7987881b61542761b05bf0227e3f93f406ce01b6e6726be6c006e919dc3720c2016be1b867406cfb23ae52816a90dc943807b2508641771063d97bd7ac76f1427610a07b258424173506d9dade54ed8ac14cb01ea41b7c067e85bdf06ca46fc1c81a7f066f81d003725d0107e07443c6b806cf12ac1a7a3653a9060a418277437254e013ce0dc8528040214c80147d06bcc5814e5882815ea28306150db9bb14a9675ca64a0418be5d5dc006eec1b75067cc5a181b8066de54ed0ac17f23ae56816e81af00a96430725ba92c117e83cb42a05f9019a847ea62b40b055c1f845fc3e43dc006e99f9878db8c006cb81c634307221018bb006bc4fc1881a6f42d06cb41b6c06be41b21) (cond (Nat.blt j 20) 0x43a86f86f40441be006fa04b81a3f5ee5bcfea631904bb8406ccc07c183c741828181b6006f984b498c8f8b0ff074073f1ad81d2606ce01b3e12c068f41c31069b44069dc3f802ea5d415b92b13f1063e0af4fe1ddcfe41bad527631a040060e5a070b81a6a0748c0195084106cd80194c84106cec1cff06f844a08f87a42e48e449c1a3807053222e0a50b30e2061a818f40ca632804ae1dc1d658ca8106df41b73729631a0439698ed06c10e60018324d5141bb406ef048c8e48d04881a3306e809b0018c84c173506fc001d8c901ec93219041a6c67900182e3d106ee03fc8d47808c03f81a2f7380e306bc0d00a9623043c018a2074b81b7b26700652130432984201062a9bf5b8c18ac06fa82b41d2e00a96170403725d81062d8187c0eb069981b6b62b5e96af6ad0076424041977065d7b2590a4100a921105d65906817b9a64b21b04371d420106d0018220c57ee06eb03cc8a48906d03c82dc1ae472c06db984c7f522b96e6447064bc18397f2074778736068ed8d01baa4e61624631a906fdceb41a335642760027ff00306ec00081bb1001a2b00dcba4041a2206edc1be501bd87c01a3906da01abe7ea347dc7e41bb8301935061856c87ec03fad9412b200fea6105aa81b7455cc0206e881890a1a98ac8401bcc7b5aa41b736f106e2c1981af5704ec1aa395ba64a04c8c1bed 0x112413313b326410a0400a9073c01a75066b594ae82c1632ba1b04cdc1be200b653704014c84c175b532a0400628028428c4dc9dc1c2a1712a723206a840194c9c13de9c0194c8013a115be8f06f98ff4e80363e069b419a5062bc9b571f3061881b6406d81952e86c12213fb1221fc001c2616c069f4414186006d881b3e18880fe84884bc007e061ec1f01ab8070945b0a889f41a84f88b45ac1a7c0b3074edbd585c1b752de8cc06f8c928727237d3385ed0ca652806996d06c1ba6510904183c06cf81b3aba65419047ec3f4193412aa65b43b04fd01b7c00306ffc5941a76071897cffae5d641266001bfd163069d01aac1350618d7c49940061c81cc1af4075069cc1bfc16327922406abce00965220437254a0106306fc85809c9f1330a8381d306ea358c01a3f7fa40bd019f1c95e43b0402614c41073dc3c0f23d061fc1975074e01b6a1b377606ed81d2806d901b6806dc0025d4cc106dc54cae86c11bbc9eb53a048f57a43725c6012615cdb0c00b651305946e82c10669c1baa060b05ac7e7fad50641009541404f903ac7940061941981a01bef13626c267504a01f41d256bf0763208043724ca0106d941d2b074b47d4395606f944cc1a6434c06d9c1b612188c02e98c81068c418732317ec676c9eb43a04b9419e2c96e43b05de9df01ba806ec83237122354ed8ee906810ae)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x6175d0a813b2071a01b2f5790018e1072bd2cc32e9d601d9ea75a05d4a506c1a73b61b0436550e0106cacfeea5ed8ec106f854a5cc681003b818ed365fba9619058886f6a5ad46c1073a819ba5302f2623151481c2d4018fe06a5801d4844106e88188e9c02a595c11a5665181da30d97528041bb44402a63ba06eb41c2b06ab8af0f9f65bad6c10d964380400738c025945810d9653806ea544241062941ba706b43fba64109045cd7cf65bad2c10018be0bf0e1072f41c6806afc6b82c42b46bc19eb076801c602e5070e0b809c002a584c1a96b41b04cd05fc02594501067901a200065103041bfcec9751906ea5d464106cf86008532305657b075801b6d062cdadc427e1370d0d94c9842c106db90dcdcc19e131c0138d5f11e80069cc18704334243b75f817023b16d0fe06a841b760018b30b4070f4690ae8ad42981c35075fc2073cc1af05724b95f35f16f346a069c00062c82cc2d42841c3c1a32b92b41750a5070d06881ab3062b832340f96362b00759cda65d6d8ac1001bb4072bc2075e0186c1d3b878400b2067d1abc1cbe072b81b6f5aa00ba647051cc1a3922c16167812a46475ca43a052f989c371d4a0106ff92fc0062ac2b18bc8b57f41c3517c2b223d12d07e070b45ec1aac30666bba63219046ed2901bfc13e1661630ca6538046aed94c8641069941bac4e65a3 0x65f290e8173000193d37ee990641070c19dc01660739dafc365cca01a97b43b041c2d06df04b97902d8552646106ce81c27320006541305188307191d7298e813f412d06a9004bc63b0b607d0e60a01f100c901ce167063807e325071841dd2ed0fdd52586c14406fd064dc1cad0ba008532404186c061dbeea592410b066f26a06100dc85204006ee44e9be4b077880261cc417a287ca63a047c0487cb43a041a79726632b41b041abc7ab065901b646f33a23b512107094186f3a3072940135062801ab7068e5bf21f2e928187ca43a041abb004c01cb306db14f19bd9ad9b41db83364e633101a801d25077c81bee062c031018ea4ad008743405ce5dac1b6a66b004bc1abf076a81bee06ea8fbc1af94ab06eb079418f00e50b506bedbb00063dc192b06fac1ae4076941b7d077c4329d0a01077b81e261c032e9cc1ba7f64b052cc1b3963e4e63a01f906281a9367ad928106f8d1a9eb64a052b92c19981b6106d8d6a5cc81c7813385d942a05a9cd004941b6500edb6305d76d928173406f881ae106aec1d7c06dd01cf9077981de800ba875041ceb63f06da01b3e074c9cb59ec4b8021d08810756a214de002ea5dc1061dc1b3806eed68aea7d92c1071c18d1484685db64a0400ff063f01b2d06cac1cf106bac18e400eba670418a71ec0fed758043fb616016a7d7ea64a04365d0a01) (cond (Nat.blt j 24) 0x100b941305af81ae506ef5e800076a8688680197f075d81c3f077d41b2e070ec02a59041066c41e7a06bd5498187e073b19d8b881b33075f41c0197a760068261066ba9653904361cca016b23ab2ff6fe26d0a40650c1cee06285d962a04ff42f41b20001da5070e8af81b2f075c41b01913e53d01da96f473c075e41e740c02d0c5410be3fb5c017b079d01c38077b81b27070d1480187807399ce88ec1d770eb06c8c1abd0ea77800ec97404bd56a83b1d4a012290ea76000197506ec01bfb066a01d74061dc3d139d9c81dfe070ac1c270ed4ef7376e3231451d5aac1b3c266070eccd16477478613d00075fc1974175076adcd81ba573433b070d0ae01b29793b906aa26537b079c07d002a591c14fb061cc01d9080125fd02590c201142cbae9906415376a85384286ec07a081c3c06fd81bab0bc66b4ef071d140a4001aa65385393b5381ded56e4e75ad0d97538056ac0075e0196d16e07690193972d079a4cd07b4187f072fc472f06df81c2d2b106c8974e725a8c8f8dd1a8001d9050157f070e14a84c819666a409488ed81a2906cbd4a41c32070b81c703b73e5070900076881d76065ac5b1cb41b7c72b332070acabc1b205539476a123c37267e070dc19656a30097643055e13a402590501079947a4187b072ec32590a010096434042e81af2075d9b85b8daec518cf81aec 0x16245f90053211054b049c0066e46e81c2506fa81de6067f019b1066cdbbcaa8f81bc485e757e0098641043071e032190e0146f72972f06406fd000668819b61b7064d819b0066b9bb0a9cef5bb85f01eb206bb419306a5241c7406dcc1b6f5602818e40e0060d01d28732473071b81c3606e8c1c7842f0075320057cc19713f7a74b61b04b2e1d9eb75a041ca50e44be0019b21b306f8c02ea5cc1066ac19a96e72a23b86e9066841ae8064ac20768028d69c1b6e53b0019b01b1065f0329cca0106f8019a90669db94a80ed9b9c5d41eab06b98192967eba74219059f81c6c06d84706dac1b67064c019320a17ba538eb7f64b051a908d1c018bb0097434041c2c52b073f81b79065a01c6e3ee5370bca94b61b055a42f82ddd4ad86c1071f0abaa7add68106ec00066a06a41bb90668819a06be2793af6e0076d41c68095b518156fa0019a70719c1bb8065fdaf49e01abe0648419ea076d036f9723501c529c4301b6e729071a42bd3fe1765ca810bf073e16e40066946981971065fc197d6bb2763ac6bd16b067a14ecfbc1b2a06da01941c6b062f4fc01cf7070f56e1a8958c1ca9562001daf071901dfa06ccc1c601c19b72e806ce41d7b0819e75f15b24fe07606e00196f1a6075e81c63077e41b32070fc6079fd4ac032a5c01070a01bbd381caa0729844f25b0732941b041d72))) (cond (Nat.blt j 29) (cond (Nat.blt j 27) (cond (Nat.blt j 26) 0x1062ac1d61064fc19bb2e400ecba1052b41a2307bb81e216e90a81d96ea4b04cdc01f214206880182306bd819395fd077881935065a41de47b306899cb41c2c0b9074067d8183506ee01cb1072d41a620629c1d3d066dd2a12990e81b760729dbb01cf34a0073958881d610649c187b5ed0b81fd0f70042860c1a250e009ec00067b43245081a240bf07ac41cad0798c1b7c072a41c01a200b707256c56707ba41b64541c28072e41bfe077b16c93b41a82d41bb45a3723072cc1caf06dc8af82b8eb10e11bc6e93bc1ca54630b0073bd19c1cf11676f22a07311fb1321620b3670002101cac501cb820186c5665f96ff0794a473e007b47b0e00fedb504ae801ea06fe81baa065ac1c3b4bc092a8db0006ea41c3a06e950070e01b7f06fe50f0207095ae5c88182400f070881ba40c2e819694a40719c1bb4072a58f5fe41eaf57306ea01c3906e801c3706df81bf87f3060cc7d158559819a342943f064ac193f0728c1ca10ea4396fd72b1f513c0ef66a85dc72a041d38001bf11e71e8341c3506df01c20071ac1cb106fd81de407b841b600659401cc854106442b0097321041e690076312041eb7125ba932190402e50441075b003fb294100fecb5041b233e02f606bad2c41aef0f31224366fe6f406b9c018c40c106fe9ef57ac4a56888f41aa1f299281065e07a4ad8392176a4e81 0x13418a5064dd5fc1d77201bae182738638073bc1cfb6236390e4074a5ecde85c88f881cbd06fa11c01ce9001a24070c1a2273018a41568c1f205d34bf1cdad8d81ce4067b0bd41b2b065c81a2b06fcc02d904c14bb5fe3ec06da1dfdddc38892e56fe0749c1cb35a1374074841ce500a54230419e600ea54404fac00688088d6218c818a207bf1306c9c1ce027e06598197a072f8c9419e82f1068c418340689c1bef62e6e74b85fb3e907291df1dd01b6112a2b797ca54a04306fa17f81ce163d214c82c80067f88846062801efa441b25072f89f01df35ef065901978072f0c8c19e62ef068bc183206fb57d9eb04a0362c6e55f90728a5d2e86c14635fc079ed8ec65300b0001c28487fc19fc118b8f077c57b57d1e9019e42ed7aa7ee061f15d84e01cbc06c8c196a2d2dc1a2306fac1def57b0bb97cb43a04fc8af5cb9bd97d8f901cff072ad5e4db01cbd0f0066fd3f4f9765ba96c10019f93c7f0c068a8182d5aa072e41b20064fc197306784ba81967077b9ef41dfc068801be8077b01a30066841963060fdcdd89cddc1be2070d81cf9072fc1cbb0e33b857307e2ddd5dcddec4846075ad8b01cef13216e975ba4b041ce24fa0897ea1374ad6f5073f001fa0708cd2864b2068a01ba037662b36c73ba41a041d26072b96f94c5902c1001c202819f41f71f400db85204606be81a66) (cond (Nat.blt j 28) 0x5cb49a8df41977001a601898c9807301cae00ba965041c7006ac818f7076b41a2733006d98cd1dc5cadfb4365d0e0183d972a0419f7972ba1b0400d0f40101c6607c0030779400c856900322a00406bb40181db7005076e00101db9003076e80081f3a001c3c233068c01981f2c06307895f06cdc19f84eb065d8c8419aa073b8cd4c06fb41be906fbc19b20a4093b0193e62613a062b81da2067f9ef8cbccb81bfd073c98d01ce007e66d16166e060f819ec1e133a33d33b001c3b06523206206cd8197d2c02d90c4107ac85732ba1b04032dcc01065c819a6078841beb061c08e419ae065d01e2f07799b4e706f94cf81be907bd019f406fec1cb007194d951cd4bddc8c9819b81a7134067a01cac85dc73a059a41bf857d073b4ec8183d008b41801bbd741dff181be9061b93b56901b31065c019a4237066b01be306f9c1f26073a0cbc19f206fe41dfd5a90fd0ff067998b91b019b607480196e066881ce447c084d13981c6376e2386ad132075f01940070d5f068a48b1c077f8506fa01a7c0638419ab077f03f81969067c4be81b30065bc19a30739c1be207d62d07713a232073e41ef106f983f08bff98c864106eec186c4eb5a7067901be35d38dedb65f98ec1d97e64b04cc0193e331075e0ccc0070c48a01a256d8067b4bd81a36060e544e006cb01dfa07c841ce55f62a3 0x4dcd583d962a04184f98ab850c1cb613033f974ba2b056bc18a6077e0be80069ec9f81a81881ba206bb81933077a419e70698cdb1cfdbec1d2b422077edd4ae86c1062b0f841dec2f80ab066b0027c069e41941801981a6136a06aa81ba0007542705be4025d4901077cc18a90a03be2f5073ec2a1cf80069d9c2790667580729c1b7d06ba4192e0779019e2065c1bd01a3e36707390620b0dd88182464e067ca5d6e86c11bc076dc0060689dc1a74581ca5068f0d94418906b9c1dba06f8c18fc07b9819a406dec19ba06581d2e98a81367074c50dd84281001ea875c0a700976470419a4074c1aed29137ec01f79b0a5549c91072801ae20649c19af060cc1b76076f419bb27e0659cb9019696ed068dd90ee86c1061f8b31befa990c24107aace06084d980069b19489bc9b0289360e071f41abf072ea5cee8ac1060bc1b720648c1db9066dc9e81db106ee81a3333c14d90d8003720c8177c27b7363217f838365d52013a5d728ac1076c01efb00d26a07d393072fc1ce3065dc1cb5241c7806db81aba063fc1db5066cc1961060ac9d90edfa5fed3f9cccdc418f733a75ba61a041de0065b01da806790ccba99442410132899c1e81e6d2d0060a06071d41b6b06adc18fc076c819b0273064f0ae41874072c81a34068b019a4061d836150e016f000cb756041ea03650ccedfdb63ae5681)) (cond (Nat.blt j 31) (cond (Nat.blt j 30) 0x41e367ec2b343d3a70708dd532cac1075dd6b01a7b36e37f3711f0066fc014adc7078c90900190808163b062cc32988201066c81bf707880cb000839c1dd4940081ce100207a9000742b107d0752ae0e407a070061c81cbf06ed41b21069d81966077f019fa06698af4c8d9066a81d6c30977a7e070e8ce9c8075c001d508c10caec42ff08542080418bc001c4ab81e81c81dc6141d7142506d072f01bb206bf81963077e419f70668c1d37777423077f5606af018bf5673776a7066c5af800712aa0702ad0790e0076101d6c06c072ec1a7206bf41962077e057767bc37f3a300fea6304706ec019f507388adddb41ae0074e419bd6adfa6420904006e2a706d2aa0bd073069072e01a6f06be8193f077d427737b937c3a015206ab819775a32b506ad0dd419b1001aa606c2a92a60bc06d072101a01cb706eb41af9064f81df4067c9106688186a2b5069b8ddc1aad060e8dfcdedd289476064e01f24075a14f5ce019a4069b01cfa4775760ad83d952a0419afd9eb65a054dc006f0b90692a6072065072d01baa06bd8193b077c419ef38197f0619cac81ce0065ec1de906fc81ab4062dc1c7207b841d372b00d85308056d418ae874ca2b054dd08281642ba0b040069f8190a849f82d01a81b41862060072bc1ba506bc41936077b019ea2ad073941eaf060a81a6636f060b0906abc18b2 0x17a7001e403eea541001dc8a00076175003a93c4007606b003a06c000e736f00398bd00075a0029d88c1001f347b900388980007590029d84c1002fc4bc1eea081e730c1b6e061acbb41e635b0067cc19a94ed00390bec4b82f81eb7060e0c9d4c9dac00680be0bd2fa06a0e0792f81e7707ff859c1d65074d04f14f4025d04c1481db22073b9fea9629041ff60798c1ab7078d419797a707fa01c6200b92110698ec86c106aa4183974ca63a04371d0201001d29074f819ec7707a2076c81ab6002d4bc82fc4941881801aef079a41e6f074a01d3d1cea032994601275006521104ec019e7067a5db5dad384be81daf065f4f067aed950c6413ba5a3fba6219041d612f906085d88e3bc84d952a0419c00b8702d42bcbb1a0ff06ba6e994ca413a407dd41fa0068a81a26067c81d7c078d9de92f01af55bbfba965904bd4ea81a7f065c41e2b7fd28ba92b51b052ecedc88400759c1ae50ab2e80ac0fb582c58078f41e3f079941cfe075a402ea50c106e9ea52d4ac1fba942907fae506415a3009743105fd92d1dc8bb4ec613298a8106a84bb4e89eac3b610e013b773e84d962a041d7f0095433041aa2074c8e99ccc7dd80679b67a9968137700b0a006ae8af43c0d0a607f841cf307aac5a002e990c106bb01ba832b7f77fd073d8606db2ea590a41338fba642906992d4ac14346777b11f2) (cond (Nat.blt j 32) 0x15819260e34e91a706206416d0b4001e42b01e81f33064943893a0181d32a0740e00039428f3261742a10b04f077a0371d0e01742ca1b04007eec3cc1e270788c1e380a3c44c4299082010f1006421304806406b910f42fc522d4671c187a0854108044f1d0a586c106d91ab65d5086410b50a207a9c195ad02b51f80073b41936742a61b041e021d08201067b803e41a74a4007d92b8012f06484012ed8eba7a0401a2064c8012cba9f65b04012a4a6004a6a56dd2c10049dd8001266e000495ad4017f83da92a04017d175005f04d0017b12b005e8182a005e41a3f005e01879005dcfec0176069b80176062c80175973b52b040173438005d01a7d005cc1868005c81877005b81aa8005b41aab005b01ab0005ac1ab3005a81ab4005b1ac000ed0b7003b8fd4016106db800ea06dc401ae06e94013d06e98013c0e70b0004f04ed3c800e513a23c003901bb60038dba8013713807d003841bf500382ea5d4a41002f99f001a25a0004e3ee5cca41004e0186f005f81c25002e81c36002dc1c7d002d8ab800b512a63700d981ca8005e17e80364072b80127fea92190400af7ab005cd7d00123060a00171425002adec400ac3f5005b8f8400aa3b70029eea5082410029ee9908241005a15d000f70a25a90059949400a22b8001b2e3ff001af90ca754804006bdddb0006bd9fe400f9 (cond (Nat.blt j 33) 0x548ae55086411bf681e7e07d0a80ef0ed0f007a16e00c1c2fc1ebd26c0708c1ebb5ee0af06f0b60e30b9064f41f2507da428ba07ded807dbd3803a83bc3e41b6906e9418b90a807297ca64a04187b079066a06f53fc01490a1441e600a40ac065951e9290307ccc3e5bb2e9d48641002ac19390f60aa0658c2f81f6f12706d8d0f878429818a50a2d01f6b0e6093f06e81cc1dc197f0e70028600669050e106e006074a81c76070d01c2a06fac197312712612312207dac4843f83941afb07d0a30a10780751c02d949410781291b743d07a997d11d53e41bb20a706b06806ac01aac068c03bc2841fc1f7a07dc9d0ad86c1276079dc1b3f43a1bd0a2d8ea95a0419c0083e0007fb41e351250c1c71070bc1c2506f98196e0fd07d983f03e43801e41f81f01c002d9094107abc3c46c93d10a5e71e981ebd0110a3fc1feb1230f6078cc20f90e70e507c06be81e029c2981f6807ab819304f4683b53cc6c41ac1bccf028038c2e01c004028fe07fa84881e600a0a81e3207f983e450ca6428045601d43b8246257f690f419727a3760001fe8120078d08f01e653828fc0c45c1af342407ae424250a0601dc007f9c3fcd0a3ec329906010064211054070469473078c48e41e6206bc072f57f707d981eb606bc81e6a0bb07bc81efe0087424041f3b00972110440720ba4abf65420906d9508641 0x400c2515ac00c9067cc00d10e100364182500220e3b00092c4071504984d802d50cc1a75b42b041f2d0ea0fa00316000207bf400ce0ec0020e9002444c00081fe10032c3e0008a0b00022c7c800c4d000c28000c197500307eb001039400c3b40083a407c1f6c079d41be80f20fa07bc01abe07ea01e8207ee81fb607ed01b2e2c078407dac1be70f9079d03c41eef06af41fa707907afc3bc4c8196f07bb42c43f419bb5320aa12c0b41231220bb37b0030f20021350166d7f420760e607e901bf8065d839c1e7307a989ec1cfd063a00544e41fa106cbca07ed41fb107ebc1b2b06ca460bd0bc0e9065ac197512862906b9613258a811760f8066a03e4029884c1066bd3ac1da21f60c3da1365ca8117506798287007ab87c01b72001f7906fac28e4062f87a81b711e9015401b2a12807df01eb607a801e6b0a90a80e6b97431906e5d50a410f2127063fd0ec18e007bc019b2066c0196406fd01b2c0ec8438045c04814983cc1ea316f1710f40f236807f0ad1730f500c441f78203901ee207b809c4607ce01eb2079f029038830f012568196207dd1b081c419ae5250ed07a0102c7141f370e307b849c01e7bb97421905807dc990a6070991fd2a4cac182d07df01eb00e0123065803f41ebe00b9755041f75523065bd6c11cc1f27))))))

theorem ok_u2 : empty_u2 (outer_u2 blk_u2 34 700 35 0 start_u2).last = true := by decide +kernel

end CC8
private theorem h_1 : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute_u2 (g := h) ?_ CC8.blk_u2 34 700 35 CC8.ok_u2
  apply CC8.premise_sat_u2 (g := h) hp
  · intro r hr
    have v18 : CC8.value_u2 h 18 = h 0 1 2 := CC8.value_turn_u2 h 0 1 2
    have v564 : CC8.value_u2 h 564 = h 2 3 4 := CC8.value_turn_u2 h 2 3 4
    have v1383 : CC8.value_u2 h 1383 = h 5 6 7 := CC8.value_turn_u2 h 5 6 7
    have v1400 : CC8.value_u2 h 1400 = h 5 7 8 := CC8.value_turn_u2 h 5 7 8
    have v1656 : CC8.value_u2 h 1656 = h 6 7 8 := CC8.value_turn_u2 h 6 7 8
    have v1691 : CC8.value_u2 h 1691 = h 6 9 11 := CC8.value_turn_u2 h 6 9 11
    have v1724 : CC8.value_u2 h 1724 = h 6 11 12 := CC8.value_turn_u2 h 6 11 12
    have v1929 : CC8.value_u2 h 1929 = h 7 8 9 := CC8.value_turn_u2 h 7 8 9
    have v2202 : CC8.value_u2 h 2202 = h 8 9 10 := CC8.value_turn_u2 h 8 9 10
    have v2476 : CC8.value_u2 h 2476 = h 9 10 12 := CC8.value_turn_u2 h 9 10 12
    have v2492 : CC8.value_u2 h 2492 = h 9 11 12 := CC8.value_turn_u2 h 9 11 12
    have v2748 : CC8.value_u2 h 2748 = h 10 11 12 := CC8.value_turn_u2 h 10 11 12
    have v3294 : CC8.value_u2 h 3294 = h 12 13 14 := CC8.value_turn_u2 h 12 13 14
    simp only [CC8.pins_u2, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · revert h678
      simp only [CC8.Sat_u2, CC8.Holds_u2, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1656]
      cases h 6 7 8 <;> decide
    · revert h789
      simp only [CC8.Sat_u2, CC8.Holds_u2, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1929]
      cases h 7 8 9 <;> decide
    · revert hl
      simp only [CC8.Sat_u2, CC8.Holds_u2, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1383]
      cases h 5 6 7 <;> decide
    · revert hr
      simp only [CC8.Sat_u2, CC8.Holds_u2, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2202]
      cases h 8 9 10 <;> decide
    · revert c0
      simp only [CC8.Sat_u2, CC8.Holds_u2, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294, v2748]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert c1
      simp only [CC8.Sat_u2, CC8.Holds_u2, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
    · revert c2
      simp only [CC8.Sat_u2, CC8.Holds_u2, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1691]
      cases h 6 9 11 <;> decide
    · revert c3
      simp only [CC8.Sat_u2, CC8.Holds_u2, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2492, v564]
      cases h 9 11 12 <;> cases h 2 3 4 <;> decide
    · revert c4
      simp only [CC8.Sat_u2, CC8.Holds_u2, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2492]
      cases h 9 11 12 <;> decide
    · revert c5
      simp only [CC8.Sat_u2, CC8.Holds_u2, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1724]
      cases h 6 11 12 <;> cases h 5 7 8 <;> decide
    · revert c5
      simp only [CC8.Sat_u2, CC8.Holds_u2, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400]
      cases h 6 11 12 <;> cases h 5 7 8 <;> decide
    · revert c6
      simp only [CC8.Sat_u2, CC8.Holds_u2, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18]
      cases h 0 1 2 <;> cases h 9 10 12 <;> decide
    · revert c6
      simp only [CC8.Sat_u2, CC8.Holds_u2, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2476]
      cases h 0 1 2 <;> cases h 9 10 12 <;> decide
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

/-!
# A packet case by compact linear resolution

We assume a packet table on sixteen labels with the fixed values listed in `pins_u4`,
and that the table has no cup-cap witness. These assumptions give a set of clauses
over the variables `turn_u4 a b c` (the value_u4 `h a b c`): the packet stripes, no positive
five-chain, no negative six-chain, no (4,4) witness, no (3,5) witness, and the pins_u4.

Every clause is named by a 28-bit code and rebuilt by `premise_u4`; `premise_sat_u4` proves
it once for all codes. Clauses are pairs of bit masks. The certificate is a stream of
references: each derived clause is the linear resolvent of the clauses it names, and is
computed by the kernel, not stored. Derived clauses live in a binary trie. The last
derived clause must be empty_u4.
-/

namespace CC8

abbrev Lit_u4 := Nat × Bool
abbrev Clause_u4 := List Lit_u4

def flip_u4 (l : Lit_u4) : Lit_u4 := (l.1, !l.2)
def Holds_u4 (v : Nat → Bool) (l : Lit_u4) : Prop := v l.1 = l.2
def Sat_u4 (v : Nat → Bool) (c : Clause_u4) : Prop := ∃ l ∈ c, Holds_u4 v l

abbrev P_u4 := Fin 16
abbrev Table_u4 := P_u4 → P_u4 → P_u4 → Bool

def turn_u4 (a b c : P_u4) : Nat := 256*a.val + 16*b.val + c.val
def digit_u4 (n : Nat) : P_u4 := ⟨n%16, Nat.mod_lt _ (by decide)⟩
def value_u4 (g : Table_u4) (n : Nat) : Bool := g (digit_u4 (n/256)) (digit_u4 (n/16)) (digit_u4 n)
def lt_u4 (x y : P_u4) : Bool := Nat.blt x.val y.val

theorem lt_sound_u4 {x y : P_u4} (h : lt_u4 x y = true) : x < y :=
  @Nat.le_of_ble_eq_true (x.val + 1) y.val h

theorem value_turn_u4 (g : Table_u4) (a b c : P_u4) : value_u4 g (turn_u4 a b c) = g a b c := by
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  unfold value_u4 turn_u4
  congr 1 <;> apply Fin.ext <;> simp only [digit_u4] <;> omega

def stripe_u4 (x y z : Nat) : List Clause_u4 :=
  [[(x,false),(y,true),(z,false)],[(x,true),(y,false),(z,true)]]

def quads_u4 (a b c d : P_u4) : List Clause_u4 :=
  let x := turn_u4 a b c; let y := turn_u4 a b d; let z := turn_u4 a c d; let w := turn_u4 b c d
  stripe_u4 x y z ++ stripe_u4 x y w ++ stripe_u4 x z w ++ stripe_u4 y z w

def trueRow_u4 : Clause_u4 := [(0,true),(0,false)]

def pins_u4 : List Clause_u4 :=
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,true)],[(1724,true)],[(1400,true)],[(18,false),(2476,false)],[(18,true)]]

def premise_u4 (code : Nat) : Clause_u4 :=
  let tag := code % 16
  let a := digit_u4 (code >>> 4)
  let b := digit_u4 (code >>> 8)
  let c := digit_u4 (code >>> 12)
  let d := digit_u4 (code >>> 16)
  let e := digit_u4 (code >>> 20)
  let f := digit_u4 (code >>> 24)
  if Nat.beq tag 15 then pins_u4[code/16]?.getD trueRow_u4
  else if Nat.blt tag 8 then
    (if lt_u4 a b && (lt_u4 b c && lt_u4 c d) then (quads_u4 a b c d)[tag]?.getD trueRow_u4 else trueRow_u4)
  else if Nat.beq tag 8 then
    (if lt_u4 a b && (lt_u4 b c && (lt_u4 c d && lt_u4 d e)) then
      [(turn_u4 a b c,false),(turn_u4 b c d,false),(turn_u4 c d e,false)] else trueRow_u4)
  else if Nat.beq tag 9 then
    (if lt_u4 a b && (lt_u4 b c && (lt_u4 c d && (lt_u4 d e && lt_u4 e f))) then
      [(turn_u4 a b c,true),(turn_u4 b c d,true),(turn_u4 c d e,true),(turn_u4 d e f,true)] else trueRow_u4)
  else if Nat.beq tag 10 then
    (if lt_u4 a b && (lt_u4 b c && (lt_u4 c d && (lt_u4 a e && (lt_u4 e f && lt_u4 f d)))) then
      [(turn_u4 a b c,false),(turn_u4 b c d,false),(turn_u4 a e f,true),(turn_u4 e f d,true)] else trueRow_u4)
  else if Nat.beq tag 11 then
    (if lt_u4 a b && (lt_u4 b c && (lt_u4 a d && (lt_u4 d e && (lt_u4 e f && lt_u4 f c)))) then
      [(turn_u4 a b c,false),(turn_u4 a d e,true),(turn_u4 d e f,true),(turn_u4 e f c,true)] else trueRow_u4)
  else trueRow_u4

theorem trueRow_sat_u4 (v) : Sat_u4 v trueRow_u4 := by
  cases h : v 0 <;> simp_all [Sat_u4, Holds_u4, trueRow_u4]

theorem read_sat_u4 {v} {db : List Clause_u4} (hm : ∀ c ∈ db, Sat_u4 v c) (i : Nat) :
    Sat_u4 v (db[i]?.getD trueRow_u4) := by
  cases h : db[i]? with
  | none => exact trueRow_sat_u4 v
  | some c => exact hm c (List.mem_of_getElem? h)

def Packet_u4 (g : Table_u4) : Prop := ∀ a b c d : P_u4, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)

theorem quads_sat_u4 {g : Table_u4} (hp : Packet_u4 g) {a b c d : P_u4} (ab : a < b) (bc : b < c)
    (cd : c < d) : ∀ r ∈ quads_u4 a b c d, Sat_u4 (value_u4 g) r := by
  have pa := hp a b c d ab bc cd
  intro r h
  simp only [quads_u4, stripe_u4, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at h
  revert pa
  rcases h with h|h|h|h|h|h|h|h <;> subst r <;>
    simp only [Sat_u4, Holds_u4, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left, value_turn_u4] <;>
    cases g a b c <;> cases g a b d <;> cases g a c d <;> cases g b c d <;> first | decide | simp

theorem clause_of_u4 {v : Nat → Bool} {c : Clause_u4} (h : (∀ l ∈ c, v l.1 = !l.2) → False) :
    Sat_u4 v c := by
  refine Classical.byContradiction fun hn => h ?_
  intro l hl
  obtain ⟨i, t⟩ := l
  have hne : v i ≠ t := fun e => hn ⟨(i, t), hl, e⟩
  cases hv : v i <;> cases t <;> first | rfl | exact absurd hv hne

theorem premise_sat_u4 {g : Table_u4} (hp : Packet_u4 g) (hg : ∀ r ∈ pins_u4, Sat_u4 (value_u4 g) r)
    (n5 : ∀ a b c d e : P_u4, a < b → b < c → c < d → d < e →
      ¬ (g a b c = true ∧ g b c d = true ∧ g c d e = true))
    (n6 : ∀ a b c d e f : P_u4, a < b → b < c → c < d → d < e → e < f →
      ¬ (g a b c = false ∧ g b c d = false ∧ g c d e = false ∧ g d e f = false))
    (n44 : ∀ a b x y u v : P_u4, a < x → x < y → y < b → a < u → u < v → v < b →
      ¬ (g a x y = true ∧ g x y b = true ∧ g a u v = false ∧ g u v b = false))
    (n35 : ∀ a b x u v w : P_u4, a < x → x < b → a < u → u < v → v < w → w < b →
      ¬ (g a x b = true ∧ g a u v = false ∧ g u v w = false ∧ g v w b = false))
    (code : Nat) : Sat_u4 (value_u4 g) (premise_u4 code) := by
  unfold premise_u4
  dsimp only
  split
  · exact read_sat_u4 hg _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      exact read_sat_u4 (quads_sat_u4 hp (lt_sound_u4 h.1) (lt_sound_u4 h.2.1) (lt_sound_u4 h.2.2)) _
    next => exact trueRow_sat_u4 _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      apply clause_of_u4; intro hc; apply n5 _ _ _ _ _ (lt_sound_u4 h1) (lt_sound_u4 h2) (lt_sound_u4 h3) (lt_sound_u4 h4)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn_u4, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat_u4 _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      apply clause_of_u4; intro hc; apply n6 _ _ _ _ _ _ (lt_sound_u4 h1) (lt_sound_u4 h2) (lt_sound_u4 h3) (lt_sound_u4 h4) (lt_sound_u4 h5)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn_u4, Bool.not_true] at hc
      exact hc
    next => exact trueRow_sat_u4 _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      apply clause_of_u4; intro hc; apply n44 _ _ _ _ _ _ (lt_sound_u4 h1) (lt_sound_u4 h2) (lt_sound_u4 h3) (lt_sound_u4 h4) (lt_sound_u4 h5) (lt_sound_u4 h6)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn_u4, Bool.not_true, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat_u4 _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      apply clause_of_u4; intro hc; apply n35 _ _ _ _ _ _ (lt_sound_u4 h1) (lt_sound_u4 h2) (lt_sound_u4 h3) (lt_sound_u4 h4) (lt_sound_u4 h5) (lt_sound_u4 h6)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn_u4, Bool.not_true, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat_u4 _
  exact trueRow_sat_u4 _

/-! ## Clauses as bit masks -/

/-- A clause: bit `i` of `p` is the literal `value_u4 i`, bit `i` of `q` is its negation. -/
structure Cl_u4 where
  p : Nat
  q : Nat

def CSat_u4 (g : Table_u4) (c : Cl_u4) : Prop :=
  ∃ i, (c.p.testBit i = true ∧ value_u4 g i = true) ∨ (c.q.testBit i = true ∧ value_u4 g i = false)

def taut_u4 : Cl_u4 := ⟨1, 1⟩

theorem taut_sat_u4 (g : Table_u4) : CSat_u4 g taut_u4 := by
  cases h : value_u4 g 0
  · exact ⟨0, Or.inr ⟨by decide, h⟩⟩
  · exact ⟨0, Or.inl ⟨by decide, h⟩⟩

theorem tb_or_u4 (x y i : Nat) : (Nat.lor x y).testBit i = (x.testBit i || y.testBit i) :=
  Nat.testBit_or x y i

theorem tb_and_u4 (x y i : Nat) : (Nat.land x y).testBit i = (x.testBit i && y.testBit i) :=
  Nat.testBit_and x y i

theorem tb_one_u4 (u i : Nat) : (Nat.shiftLeft 1 u).testBit i = decide (u = i) := by
  show (1 <<< u).testBit i = _
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

def addLit_u4 (c : Cl_u4) (l : Lit_u4) : Cl_u4 :=
  cond l.2 ⟨Nat.lor c.p (Nat.shiftLeft 1 l.1), c.q⟩ ⟨c.p, Nat.lor c.q (Nat.shiftLeft 1 l.1)⟩

def ofClause_u4 : Clause_u4 → Cl_u4
  | [] => ⟨0, 0⟩
  | l :: ls => addLit_u4 (ofClause_u4 ls) l

theorem addLit_mono_u4 {g : Table_u4} {c : Cl_u4} (l : Lit_u4) (h : CSat_u4 g c) : CSat_u4 g (addLit_u4 c l) := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨x, t⟩ := l
  refine ⟨i, ?_⟩
  cases t
  · show ((c.p).testBit i = true ∧ _) ∨ ((Nat.lor c.q (Nat.shiftLeft 1 x)).testBit i = true ∧ _)
    rw [tb_or_u4]
    rcases hi with h | h
    · exact Or.inl h
    · exact Or.inr ⟨by rw [h.1]; rfl, h.2⟩
  · show ((Nat.lor c.p (Nat.shiftLeft 1 x)).testBit i = true ∧ _) ∨ ((c.q).testBit i = true ∧ _)
    rw [tb_or_u4]
    rcases hi with h | h
    · exact Or.inl ⟨by rw [h.1]; rfl, h.2⟩
    · exact Or.inr h

theorem addLit_hit_u4 {g : Table_u4} (c : Cl_u4) (l : Lit_u4) (h : Holds_u4 (value_u4 g) l) : CSat_u4 g (addLit_u4 c l) := by
  obtain ⟨x, t⟩ := l
  refine ⟨x, ?_⟩
  unfold Holds_u4 at h
  cases t
  · show ((c.p).testBit x = true ∧ _) ∨ ((Nat.lor c.q (Nat.shiftLeft 1 x)).testBit x = true ∧ _)
    rw [tb_or_u4, tb_one_u4]
    exact Or.inr ⟨by simp, h⟩
  · show ((Nat.lor c.p (Nat.shiftLeft 1 x)).testBit x = true ∧ _) ∨ ((c.q).testBit x = true ∧ _)
    rw [tb_or_u4, tb_one_u4]
    exact Or.inl ⟨by simp, h⟩

theorem ofClause_sat_u4 {g : Table_u4} : ∀ (cl : Clause_u4), Sat_u4 (value_u4 g) cl → CSat_u4 g (ofClause_u4 cl) := by
  intro cl
  induction cl with
  | nil => intro h; obtain ⟨_, hl, _⟩ := h; exact absurd hl List.not_mem_nil
  | cons l ls ih =>
    intro h
    obtain ⟨x, hx, hv⟩ := h
    show CSat_u4 g (addLit_u4 (ofClause_u4 ls) l)
    rcases List.mem_cons.mp hx with e | hx'
    · subst e; exact addLit_hit_u4 _ _ hv
    · exact addLit_mono_u4 l (ih ⟨x, hx', hv⟩)

/-! ## Resolution on masks -/

theorem pow2_of_and_pred_u4 : ∀ R : Nat, R ≠ 0 → R &&& (R - 1) = 0 → ∃ u, R = 2 ^ u := by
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
def low_u4 (c : Nat) : Nat := Nat.xor c (Nat.land c (Nat.sub c 1))
/-- `x` is a power of two inside `c` -/
def single_u4 (c x : Nat) : Bool :=
  Nat.beq (Nat.land x (Nat.sub x 1)) 0 && (!Nat.beq x 0 && Nat.beq (Nat.land c x) x)
/-- `a` without the bits of `x` -/
def drop_u4 (a x : Nat) : Nat := Nat.xor a (Nat.land a x)

theorem tb_drop_u4 (a x i : Nat) : (drop_u4 a x).testBit i = (a.testBit i && !x.testBit i) := by
  show (a ^^^ (a &&& x)).testBit i = _
  simp only [Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases x.testBit i <;> rfl

theorem single_bit_u4 {c x : Nat} (h : single_u4 c x = true) : ∃ u, x = 2 ^ u ∧ c.testBit u = true := by
  unfold single_u4 at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hx0 : x ≠ 0 := fun e => by rw [e] at h2; exact absurd h2 (by decide)
  obtain ⟨u, hu⟩ := pow2_of_and_pred_u4 x hx0 (Nat.eq_of_beq_eq_true h1)
  refine ⟨u, hu, ?_⟩
  have h3' : Nat.land c x = x := Nat.eq_of_beq_eq_true h3
  have := congrArg (fun y => y.testBit u) h3'
  simp only [tb_and_u4, hu, Nat.testBit_two_pow_self, Bool.and_true] at this
  exact this

/-- resolve_u4 on a variable that is positive in the first clause and negative in the second -/
theorem resolve_core_u4 {g : Table_u4} {ap aq bp bq u : Nat} (_hau : ap.testBit u = true)
    (_hbu : bq.testBit u = true) (ha : CSat_u4 g ⟨ap, aq⟩) (hb : CSat_u4 g ⟨bp, bq⟩) :
    CSat_u4 g ⟨Nat.lor (drop_u4 ap (2 ^ u)) bp, Nat.lor aq (drop_u4 bq (2 ^ u))⟩ := by
  cases hv : value_u4 g u
  · obtain ⟨i, h | h⟩ := ha
    · have hi : u ≠ i := fun e => by subst e; rw [hv] at h; exact Bool.false_ne_true h.2
      refine ⟨i, Or.inl ⟨?_, h.2⟩⟩
      show (Nat.lor (drop_u4 ap (2 ^ u)) bp).testBit i = true
      rw [tb_or_u4, tb_drop_u4, Nat.testBit_two_pow, h.1]; simp [hi]
    · refine ⟨i, Or.inr ⟨?_, h.2⟩⟩
      show (Nat.lor aq (drop_u4 bq (2 ^ u))).testBit i = true
      rw [tb_or_u4, h.1]; rfl
  · obtain ⟨i, h | h⟩ := hb
    · refine ⟨i, Or.inl ⟨?_, h.2⟩⟩
      show (Nat.lor (drop_u4 ap (2 ^ u)) bp).testBit i = true
      rw [tb_or_u4, h.1, Bool.or_true]
    · have hi : u ≠ i := fun e => by subst e; rw [hv] at h; exact Bool.false_ne_true h.2.symm
      refine ⟨i, Or.inr ⟨?_, h.2⟩⟩
      show (Nat.lor aq (drop_u4 bq (2 ^ u))).testBit i = true
      rw [tb_or_u4, tb_drop_u4, Nat.testBit_two_pow, h.1]; simp [hi]

/-- Linear resolution step: the first clash, positive in `a` first. No clash keeps `a`. -/
-- The first test reads all four masks, so the kernel evaluates them here and no chain of
-- unevaluated clauses builds up.
def resolve_u4 (a b : Cl_u4) : Cl_u4 :=
  let c1 := Nat.land a.p b.q
  let c2 := Nat.land a.q b.p
  cond (Nat.beq (Nat.lor c1 c2) 0) a
    (cond (Nat.beq c1 0)
      (let x := low_u4 c2
       cond (single_u4 c2 x) ⟨Nat.lor (drop_u4 b.p x) a.p, Nat.lor b.q (drop_u4 a.q x)⟩ taut_u4)
      (let x := low_u4 c1
       cond (single_u4 c1 x) ⟨Nat.lor (drop_u4 a.p x) b.p, Nat.lor a.q (drop_u4 b.q x)⟩ taut_u4))

theorem resolve_sound_u4 {g : Table_u4} {a b : Cl_u4} (ha : CSat_u4 g a) (hb : CSat_u4 g b) :
    CSat_u4 g (resolve_u4 a b) := by
  obtain ⟨ap, aq⟩ := a
  obtain ⟨bp, bq⟩ := b
  unfold resolve_u4
  dsimp only
  cases Nat.beq (Nat.lor (Nat.land ap bq) (Nat.land aq bp)) 0
  case true => exact ha
  cases Nat.beq (Nat.land ap bq) 0
  · cases hs : single_u4 (Nat.land ap bq) (low_u4 (Nat.land ap bq))
    · exact taut_sat_u4 g
    · obtain ⟨u, hu, hcu⟩ := single_bit_u4 hs
      show CSat_u4 g ⟨Nat.lor (drop_u4 ap (low_u4 (Nat.land ap bq))) bp, Nat.lor aq (drop_u4 bq (low_u4 (Nat.land ap bq)))⟩
      rw [hu]
      rw [tb_and_u4] at hcu
      simp only [Bool.and_eq_true] at hcu
      exact resolve_core_u4 hcu.1 hcu.2 ha hb
  · cases hs : single_u4 (Nat.land aq bp) (low_u4 (Nat.land aq bp))
    · exact taut_sat_u4 g
    · obtain ⟨u, hu, hcu⟩ := single_bit_u4 hs
      show CSat_u4 g ⟨Nat.lor (drop_u4 bp (low_u4 (Nat.land aq bp))) ap, Nat.lor bq (drop_u4 aq (low_u4 (Nat.land aq bp)))⟩
      rw [hu]
      rw [tb_and_u4] at hcu
      simp only [Bool.and_eq_true] at hcu
      exact resolve_core_u4 hcu.2 hcu.1 hb ha

/-! ## The clause database: a binary trie keyed by `index + 2 ^ D` -/

inductive DB_u4 where
  | e : DB_u4
  | n : Cl_u4 → DB_u4 → DB_u4 → DB_u4

def DB_u4.get : DB_u4 → Nat → Cl_u4
  | .e, _ => taut_u4
  | .n v l r, k => cond (Nat.beq k 1) v
      (cond (Nat.beq (Nat.land k 1) 0) (DB_u4.get l (Nat.shiftRight k 1)) (DB_u4.get r (Nat.shiftRight k 1)))

/-- A node whose new left (right) child is evaluated before the node is built: the trie never
holds a chain of pending updates. -/
def DB_u4.nl (v : Cl_u4) (l r : DB_u4) : DB_u4 :=
  match l with
  | .e => .n v .e r
  | .n a b c => .n v (.n a b c) r

def DB_u4.nr (v : Cl_u4) (l r : DB_u4) : DB_u4 :=
  match r with
  | .e => .n v l .e
  | .n a b c => .n v l (.n a b c)

def DB_u4.set : Nat → DB_u4 → Nat → Cl_u4 → DB_u4
  | 0, t, _, _ => t
  | f + 1, .e, k, x => cond (Nat.beq k 1) (.n x .e .e)
      (cond (Nat.beq (Nat.land k 1) 0) (DB_u4.nl taut_u4 (DB_u4.set f .e (Nat.shiftRight k 1) x) .e)
        (DB_u4.nr taut_u4 .e (DB_u4.set f .e (Nat.shiftRight k 1) x)))
  | f + 1, .n v l r, k, x => cond (Nat.beq k 1) (.n x l r)
      (cond (Nat.beq (Nat.land k 1) 0) (DB_u4.nl v (DB_u4.set f l (Nat.shiftRight k 1) x) r)
        (DB_u4.nr v l (DB_u4.set f r (Nat.shiftRight k 1) x)))

def Good_u4 (g : Table_u4) : DB_u4 → Prop
  | .e => True
  | .n v l r => CSat_u4 g v ∧ Good_u4 g l ∧ Good_u4 g r

theorem get_sat_u4 {g : Table_u4} : ∀ (t : DB_u4) (k : Nat), Good_u4 g t → CSat_u4 g (t.get k)
  | .e, _, _ => taut_sat_u4 g
  | .n v l r, k, h => by
    have h' : CSat_u4 g v ∧ Good_u4 g l ∧ Good_u4 g r := h
    unfold DB_u4.get
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact get_sat_u4 r _ h'.2.2
      · exact get_sat_u4 l _ h'.2.1
    · exact h'.1

theorem nl_good_u4 {g : Table_u4} {v : Cl_u4} {l r : DB_u4} (hv : CSat_u4 g v) (hl : Good_u4 g l) (hr : Good_u4 g r) :
    Good_u4 g (DB_u4.nl v l r) := by
  cases l with
  | e => exact ⟨hv, trivial, hr⟩
  | n a b c => exact ⟨hv, hl, hr⟩

theorem nr_good_u4 {g : Table_u4} {v : Cl_u4} {l r : DB_u4} (hv : CSat_u4 g v) (hl : Good_u4 g l) (hr : Good_u4 g r) :
    Good_u4 g (DB_u4.nr v l r) := by
  cases r with
  | e => exact ⟨hv, hl, trivial⟩
  | n a b c => exact ⟨hv, hl, hr⟩

theorem set_good_u4 {g : Table_u4} {x : Cl_u4} (hx : CSat_u4 g x) :
    ∀ (f : Nat) (t : DB_u4) (k : Nat), Good_u4 g t → Good_u4 g (DB_u4.set f t k x)
  | 0, t, _, ht => ht
  | f + 1, .e, k, _ => by
    unfold DB_u4.set
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact nr_good_u4 (taut_sat_u4 g) trivial (set_good_u4 hx f .e _ trivial)
      · exact nl_good_u4 (taut_sat_u4 g) (set_good_u4 hx f .e _ trivial) trivial
    · exact (⟨hx, trivial, trivial⟩ : CSat_u4 g x ∧ True ∧ True)
  | f + 1, .n v l r, k, h => by
    have h' : CSat_u4 g v ∧ Good_u4 g l ∧ Good_u4 g r := h
    unfold DB_u4.set
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact nr_good_u4 h'.1 h'.2.1 (set_good_u4 hx f r _ h'.2.2)
      · exact nl_good_u4 h'.1 (set_good_u4 hx f l _ h'.2.1) h'.2.2
    · exact (⟨hx, h'.2.1, h'.2.2⟩ : CSat_u4 g x ∧ Good_u4 g l ∧ Good_u4 g r)

/-! ## The certificate stream

A block is a number whose top set bit marks its end. Tokens are read low_u4 bits first, as groups of six
bits: five value_u4 bits and a continuation bit. Token 0 ends a derived clause, token 1 is a new premise_u4
whose 28-bit code follows, token `v + 1` refers to the entry `v` places back. -/

def rdv_u4 : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, s, v, _ => (v, s)
  | f + 1, s, v, sh =>
    cond (Nat.beq (Nat.land s 32) 0)
      (Nat.lor v (Nat.shiftLeft (Nat.land s 31) sh), Nat.shiftRight s 6)
      (rdv_u4 f (Nat.shiftRight s 6) (Nat.lor v (Nat.shiftLeft (Nat.land s 31) sh)) (sh + 5))

-- The test on the resolvent makes the kernel evaluate it at once (a tautology is replaced by `taut_u4`).
def join_u4 (acc : Option Cl_u4) (c : Cl_u4) : Option Cl_u4 :=
  match acc with
  | none => some c
  | some a =>
    let r := resolve_u4 a c
    cond (Nat.beq (Nat.land r.p r.q) 0) (some r) (some taut_u4)

def KEY_u4 : Nat := 262144

structure St_u4 where
  db : DB_u4
  n : Nat
  acc : Option Cl_u4
  last : Cl_u4

def St_u4.ok_u4 (g : Table_u4) (t : St_u4) : Prop :=
  Good_u4 g t.db ∧ (∀ c, t.acc = some c → CSat_u4 g c) ∧ CSat_u4 g t.last

/-- The tokens of one block. -/
def inner_u4 : Nat → St_u4 → Nat → St_u4
  | 0, t, _ => t
  | f + 1, t, s =>
    cond (Nat.beq s 1) t
      (match rdv_u4 8 s 0 0 with
       | (v, s') =>
         cond (Nat.beq v 0)
           (match t.acc with
            | none => inner_u4 f t s'
            | some c => inner_u4 f ⟨DB_u4.set 20 t.db (Nat.add t.n KEY_u4) c, t.n + 1, none, c⟩ s')
           (cond (Nat.beq v 1)
             (let c := ofClause_u4 (premise_u4 (Nat.land s' 268435455))
              inner_u4 f ⟨DB_u4.set 20 t.db (Nat.add t.n KEY_u4) c, t.n + 1, join_u4 t.acc c, t.last⟩
                (Nat.shiftRight s' 28))
             (inner_u4 f ⟨t.db, t.n, join_u4 t.acc (DB_u4.get t.db (Nat.add (Nat.sub t.n (Nat.sub v 1)) KEY_u4)),
               t.last⟩ s')))

/-- All blocks. The test on the counter makes the kernel finish a block before the next one. -/
def outer_u4 (blk_u4 : Nat → Nat) (NB F : Nat) : Nat → Nat → St_u4 → St_u4
  | 0, _, t => t
  | f + 1, j, t =>
    cond (Nat.blt j NB)
      (let t' := inner_u4 F t (blk_u4 j)
       cond (Nat.beq t'.n 0) (outer_u4 blk_u4 NB F f (j + 1) t') (outer_u4 blk_u4 NB F f (j + 1) t'))
      t

theorem join_sat_u4 {g : Table_u4} {acc : Option Cl_u4} {x : Cl_u4} (ha : ∀ c, acc = some c → CSat_u4 g c)
    (hx : CSat_u4 g x) : ∀ c, join_u4 acc x = some c → CSat_u4 g c := by
  intro c h
  cases acc with
  | none => simp only [join_u4, Option.some.injEq] at h; subst h; exact hx
  | some a =>
    simp only [join_u4] at h
    cases hb : Nat.beq (Nat.land (resolve_u4 a x).p (resolve_u4 a x).q) 0
    · rw [hb] at h; simp only [cond_false, Option.some.injEq] at h; subst h; exact taut_sat_u4 g
    · rw [hb] at h; simp only [cond_true, Option.some.injEq] at h; subst h
      exact resolve_sound_u4 (ha a rfl) hx

theorem inner_ok_u4 {g : Table_u4} (hprem : ∀ code, Sat_u4 (value_u4 g) (premise_u4 code)) :
    ∀ f t s, St_u4.ok_u4 g t → St_u4.ok_u4 g (inner_u4 f t s) := by
  intro f
  induction f with
  | zero => intro t s h; exact h
  | succ f ih =>
    intro t s ht
    obtain ⟨hdb, hacc, hlast⟩ := ht
    rw [inner_u4]
    cases Nat.beq s 1
    · simp only [cond_false]
      generalize rdv_u4 8 s 0 0 = r
      obtain ⟨v, s'⟩ := r
      dsimp only
      cases Nat.beq v 0
      · cases Nat.beq v 1
        · exact ih _ _ ⟨hdb, join_sat_u4 hacc (get_sat_u4 t.db _ hdb), hlast⟩
        · have hc := ofClause_sat_u4 _ (hprem (Nat.land s' 268435455))
          exact ih _ _ ⟨set_good_u4 hc _ _ _ hdb, join_sat_u4 hacc hc, hlast⟩
      · cases ha : t.acc with
        | none => exact ih _ _ ⟨hdb, hacc, hlast⟩
        | some c =>
          exact ih _ _ ⟨set_good_u4 (hacc c ha) _ _ _ hdb, (fun _ h => by cases h), hacc c ha⟩
    · exact ⟨hdb, hacc, hlast⟩

theorem outer_ok_u4 {g : Table_u4} (hprem : ∀ code, Sat_u4 (value_u4 g) (premise_u4 code)) (blk_u4 : Nat → Nat)
    (NB F : Nat) : ∀ f j t, St_u4.ok_u4 g t → St_u4.ok_u4 g (outer_u4 blk_u4 NB F f j t) := by
  intro f
  induction f with
  | zero => intro j t h; exact h
  | succ f ih =>
    intro j t ht
    rw [outer_u4]
    cases Nat.blt j NB
    · exact ht
    · simp only [cond_true]
      have h' := inner_ok_u4 hprem F t (blk_u4 j) ht
      cases Nat.beq (inner_u4 F t (blk_u4 j)).n 0
      · exact ih _ _ h'
      · exact ih _ _ h'

def empty_u4 (c : Cl_u4) : Bool := match c with
  | ⟨p, q⟩ => Nat.beq p 0 && Nat.beq q 0

def start_u4 : St_u4 := ⟨.e, 0, none, taut_u4⟩

theorem refute_u4 {g : Table_u4} (hprem : ∀ code, Sat_u4 (value_u4 g) (premise_u4 code)) (blk_u4 : Nat → Nat)
    (NB F G : Nat) (h : empty_u4 (outer_u4 blk_u4 NB F G 0 start_u4).last = true) : False := by
  have hs := (outer_ok_u4 hprem blk_u4 NB F G 0 start_u4 ⟨trivial, (fun _ h => by cases h), taut_sat_u4 g⟩).2.2
  generalize (outer_u4 blk_u4 NB F G 0 start_u4).last = r at h hs
  obtain ⟨p, q⟩ := r
  simp only [empty_u4, Bool.and_eq_true] at h
  have hp : p = 0 := Nat.eq_of_beq_eq_true h.1
  have hq : q = 0 := Nat.eq_of_beq_eq_true h.2
  subst hp hq
  obtain ⟨i, hi | hi⟩ := hs <;> simp at hi

end CC8

namespace CC8

def blk_u4 (j : Nat) : Nat :=
  (cond (Nat.blt j 23) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x100b98610405402a6184100500eb7650400c2ec032dd94101112200b9761040400361d8c100e00d8761040300321d8c100a00c87610402002a1d8c100600a8761040101e80261d94100000003c1077009876304012100ca9550400ff00ca95304006e00a98520400a900d87540400a700d87520400a500c87540400a300a87540400a100a875204007f00a87500400bd00b96570400bb00b96550400b007900876500400ed00cb9440400e700ca9430405802a61081001a0032d9101002bc02e591c1002b402e59141002ac02e590c1001a4021d51810019c021d5101001f001d95101001e801d95081002cc032a4cc10000000fc100a9832040000001f040261cdc1001e402e58d41001dc02e58cc101500875360404c021d4d01011008753204006600765360400640076532040000009f04032d8901001a002e589410019802e588c1004008752604000000af04021d490101600765260405001d94901012007652204006e006432504006c006432304006a0064321040068005432304006600543210403c02e585c100d00b9613040000002f0401d9448101d00432170406c010c85410190043213040000006f0402e581410140043203040400188400100e0052102040300108408100a00421000402000c8410100600321020401000c8400100000033c100000bf040000008f0400001fc1 0x4023c07654380400ef0cba7280402770cb972804013c0cb75280401fd0a875280401f20cb64280401f9087542804022e07654280401320cb73280401ea0cb63280401f1087532804022607653280401ed0a875180401e20cb64180401e908754180401e708753180401e50d875080401e30a875080401e108754080401bf08753080401bd08752080401f207652080401b908751080401ee07651080402280cb21080402260a721080402240872108040222096210804022007621080401fe0a521080401fc08521080401fa07521080401f808421080401f607421080401f406421080401f205421080401f00a321080401ee09321080401ec08321080401ea07321080401e806321080401e6053210804006200fedc504006000edcb70407803b72d4101c00edcb30406803b729c101800edca50404403b2e90100f00dcba4040340372e80101000edc950403803b724c1006c40372e501006ac0372a541006a40372a4410026000819401a51a900cba90040000005f0403b72141003c4036a6101003bc02ea60010019c032e9c01003b803a61d41003b003661cc1003a802e61d41003e403b2d881003dc0372d901003d4032e9941004f003ee5941004e803ae5941004e003ae58c1005a0032a59c100598032a594100590032a58c1004c002ea59c10050e500cb865040640326184101712a) (cond (Nat.blt j 3) 0x100ab4c8ee61d8241008b3b72d4241008abb72d024100ddfee59024100dd7ae59024100dcfae58824100dc6e594824100dbee590824100db6e58c824100e832d0c824100dfae50c824100df2dd0c824100dea5d0c824100de2590c824100ddbd50c824100dd3150c824100dcad50c824100dc1950c8241007abb72c424100cdfee58424100cd7ae58424100786ea58424100984ade61d8424100cbee594424100cb6e590424100caee58c424100cfc3b2e620100cf4372e620100aa03b6a620100ce43b2e5e0100cdc372e5e0100ad83fb2da0100ad03f72da010069c32ea160100cbc32e61601007d0372dd6010068432e9d60100ca432e5d60100ac43b61d60100abc3721d60100ab478032e1d60100aac36a1d60100aa432a1d601008bc3b619601008b437219601008ac36a19601008a432a1960100bd432e6120100bcc32e5d201009c83b2d9201009c0372d920100bb432e55201009d4361d5201009cc2a1d5201009a032d95201004ec32ea0e0100b8c32e60e01004dc32e9ce0100afc32e5ce01008f8372d8e0100aec32e54e01005d832e14e01008902a614e01005f032dd4e01008f43e1d4e01008ec3a1d4e01008e4361d4e01008dc321d4e01008d42a1d4e01008a832d94e01003f432e90e0100a9432e50e01005a832dd0e010088832d90e01008a421d50e01006bc21950e01 (cond (Nat.blt j 4) 0x1013a3ad50ca410139a6150ca4101392dd50ca410138a5d50ca41013839950ca41012fad950ca4100ce3fb72c641012dccdbb72a464100cd3b725864101287fae58641012c7b2a5864100cbbb71d864100debfadd864100ea3b25d864100e9bae5d864100e97b21d864100e8eea1d864100e84fdee61d864100c83b72d4641011b7ee594641011afae59464100bdeea59464100be3fb71064100bdbb72d064100bd3b7250641011cfb2a50641005cfae1d064100f8ee61d0641010efee590641010e7ae59064100b96ea59064100d8ae619064100d8cee661d90641010c6e595064100ed6e61cc641010b7ee58c641010afae58c64100ce4ebe61d8c6410109ee594c64100adbb72c864100ad3b724864100e9ee61c864100ac3b718864100ff7ee58864100fefae58864100a9eea58864100c92e618864100c944a6e1d8864100c8cde661d88641009feea54864100fbee594864100fb6e590864100dc661cc8641009dae98c864100f9ee58c864100febf90c864100fe3ed0c864100fdbad0c864100fd32d0c864100fcae90c864100fc2e50c864100fbadd0c864100fb25d0c864100fabd90c864100fa3990c864100f9ad90c864100f93d50c864100f8b950c864100f82d50c864100efa950c864100ef2550c864100ee9d50c864100ee1950c8641008cbfb72c24100ec48c3b72a4241 0x1017dfb2a59641011d3fb72d241011cbfb725241017c51c3b72a5241011bbfb719241011b3b7259241016e7fae59241016dfb6e592410179fb2a5924101193b71d9241012c3fadd9241012fbb65d9241012f3b25d9241012ebae5d9241012e7b61d9241012dfb21d9241012d4ae7ae1d9241012cf6a1d9241012c6ea1d9241012bd497661d9241012b548ee61d9241010b3b72d5241010abb7255241015dfee595241015d7ae59524101086ea5952410108bfb72ce41011fd3d6e61d8e4100ffbb7254e4100ff3fb72ca41015ecfebb72a4a4100fe3b7258a4101597fae58a410158fb6e58a41015cfb2a58a4100fb7aea58a4100fbbb71d8a41011abae5d8a41011a7b61d8a410119fb21d8a41011949a7ae1d8a410118eea1d8a41011852dee61d8a4100f83b72d4a4100efbb7254a41014f7b2a54a4100eebb7214a410149fae594a4100edbb72d0a41012a6e61d0a4101487ae590a41010b2e6190a41010b528e61d90a4100eb3b728ca41013e7ee58ca41013dfae58ca41010951ee61d8ca4100e86ea54ca4100dfae994ca41013bee594ca4101488dfbb710ca4101483fad0ca41013fb72d0ca41013f13e72a50ca41013eae9d0ca41013e2e5d0ca41013d87d6e1d0ca41013d3f990ca41013cbed90ca41013c3ad90ca41013bb6d90ca41013b0d92e990ca41013a92d6e590ca41))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x101cb90cad46c101696a5ad06c1018950a61dad06c101686a56d06c101bc6596d06c101bbe592d06c1015eea4ed06c101bae58ed06c1015dea4ad06c101b9e58ad06c101b96596c86c101b8e592c86c101b8658ec86c1017be1daa46c10198e1d2586c1019861ce586c101bb90ca586c101bb10c9d86c101ab109d9468101aa8c9d9468101b990c9946c101b910c9886c101afea5b2c2c1016ee1db2c2c101af90cb2c2c1016dceee1dad02c101a96596d02c101a8e586d02c101a86592c42c1019fe58ac42c101ac90cac42c101ab996c8428101ab252c8428101aa9d2c8428101aa192c842810168e1daa42c101a921648428101a89d648428101a8152484281019f9ce484281019f14e484281019f10c9d82c1018f0c9d94281019d94dc84281019d10dc84281019d10c9842c1019c151884281019b94d884281019b10d884281019b10c9442c1019a10d48428101998c948428101991998c908428101383fb725a41018b7fb6e5a41018f7fb2a5a41018ed2ebb72a5a41012d7faea5a41012dbfb71da41012d3b729da41014c12cbb725da41014bbfae5da41014b3b6e5da41014ad2b3b721da41014a4cb7fae1da410149ccafb6e1da4101497b6a1da410148faea1da41014855dffa61da41013fd5d7ee61da41013f55cfae61da41013ed5c76e61da41011ebfb72d6410179ffae59641 (cond (Nat.blt j 7) 0x17e687cb63a0407e4a5cb63a0407e295cb63a0407e085cb63a0407be75cb63a0407bc74cb63a040060d6a72d4e8101e9e61ed8ec101e9661ed0ec101aaea5ad0ec101cad4be1dad0ec101a9ea56d0ec101a92996d0ec101fd6596d0ec101fce5ad50e8101c85dde1da50ec101dd61e590e8101ffea5b2cac101bee1db2cac101feea572cac101fe6a532cac101fdea4f2cac101fe290f2cac101fd990f2cac101fd150f2cac101dd1fbea72d8a8101dca9f2d8a8101dc25f2d8a8101dba1f2d8a8101db2972d8a8101daa572d8a8101da2172d8a8101d99d72d8a8101d92132d8a8101d8a8f2d8a8101d820f2d8a8101cf9cf2d8a8101cf1ee90f2d8a8101acd2de1dae4ac101ed990ee4ac101c9661ed8ac101ec990ed8ac101dee592d4ac101de658ed4ac101eb190ed4ac101bee61ed0ac101a8d29e1dad0ac1017fea56d0ac101dbe58ed0ac1019f61daa4ac101e81d0ea4ac101df950ea4ac101df210e98ac101de9d0e98ac101de150e98ac101dd90ea58a8101dd10e994a8101b8e1d258ac101dc210e58ac101db9d0e58ac101db150e58ac101995aee1da50ac101ae61e590a8101d9950dd8ac101c99d910dd94a8101cfea5b2c6c1018ee1db2c6c101ceea572c6c101ce6a532c6c101cdea4b2c6c101ce10cb2c6c1016bea52d46c101bfe592d46c1016aea4ad46c101bee58ad46c1 0x10018ecd8ecb6a040063a8186297ecb6a040063a0186187ecb6a040060fea1f6dac100183d062ce61f6dac10018e2a9dcb6a04006382a372da810018bea7dcb6a040062f0183587dcb6a040060ce1f729a8100183187dc96a040060be1f6a5a810018b4060b0192fa97cb6b040062c8182ba87cb6b040062c01829061fe61f2dac101ea373add6810018b5a8d875a04006496a5b2d6c10018a80648ea72d96810018a6a8cb65a040062929f2d96810018a297cb65a040063a6e5bf92c101de3b73ed2c10018f7ca9fb4b0400638ee5bed2c10018e1b96f54b040770dc9eb4b040063bf2a7ad2c101db371f992c1017b6e1f992c101da372f952c101d9b727952c10018e5ca9e54b040062c6e5b952c101d8373ae52810018bfa96cb4b0407bb876cb4b040062eea572d2c10018b9a96c54b040060f018b7a9cb64a040060eaa32d9281001838a7cb64a040060da5f2d928100183487cb64a040060ca972d928100183085cb64a040060b9d72d92810018a7a9cb54a04006296a719528101bfea5ae92c101fd661ed92c101df61daa52c101bf372790ec101beb72390ec1015eee1f90ec1001865b96e43b0406f4dc5e43b040771876cb3b040061c6a5b10ec100187387cb93a040061c5d72e4e8101cda172dce8101fb81869a9cb63a0407eca8cb63a0407eaa7cb63a0407e897cb63a040)) (cond (Nat.blt j 9) 0x4207919f5af1b1125369061004896a2e5f992c13670c0124063ec48019f90693fc64196e66c6640a974380570feb98807ae5d4e4146fb97eb4b07ae5086410a97528058d85a8c975a0554373ed85a942a042a590e01060ad6ec5003e83d92e018265f84686fa7dbe15859643a059f56e50dd49d902815d49d906810a85208042a5cca010608e17258a81eb973090697258a810fdc85804a3efcadb98a04321cc2016ffa87b43b0400ed06390193762b00b7647058b18d113e44683f80c7643805d00feb94043f72a2010fdca580439818fe0a87438042a14ca015a22803ad91415fd1bf0a8732806e5cc8641327641a069725ce81eb6410904294c8201327410a0400bd0fdc988041f81d03fa616010fdc75806616d0ec175c943a057c03c8006183b73faec10019bfdcafe9b040060f3b73ee6c10019bbdcafb9b040066e41838dcaeb9b040060db73b6e6810019b9060d373b2e6810019b7daecb9a0400a7edfc98a040060bb72bae2c100182cdcae98b0400a1daec98a040060a373ae6281001826dcae97b0400609373ae5e810018a0b97fe6b04006083b73edac100187ce97fb6b040061eb25fedac100187987feb6a0407f8dc9eb6b040065df2a7adac101fd3723adac101fcb71fadac100186ed97eb6b040061b325fadac100186bd87eb6b040061a721fadac1001867062f661fadac1 (cond (Nat.blt j 10) 0x40064e92fc2db2b6e5e8175a943a05ecc329d4a0187a943a048b42ac38018b10c87328042b51f82c004097a5101a3f062dc183d067a4285d4e50ac1060881b05f018be0b646e0a463e1e60766ea0a9653804183152100d195d05060801a8197d17a062f02d11b11c8288329d4e013e375a964a058a0182a0a9654805bbc0178243fae5e01068ed5e55bc193677d064b02f01a23753962b05d6590e81eb6532905be99c94a94996c9ef01a70062810d10c0193b75c963a04186b0ba5bf52f2c2150c2010c76108047bdd0aa76f0a25f77a1005c05b02d51a11b018818b6062d018b0062b15d1e440325d48100c97540500b5383801b429930a75364ea16c072a3c762a04cd500a8543804490800c9850041ed1a68f21ca816620c7a07d02950c2010a3421016987007643004187d0c87438054f00985b64b06e6150a41eb6421904187c005844f4fb975329042a5d52010a443746b4fd4ad73f061acc9d4dd90a8163c536853962b0460750fdca38041828f25ca810a8530807ae5c86413ef010a01a54d890ca853804032a0c0185a964a0440c85438050c8196801edded44c50c41ac3f720e014e24220a400ca83204af60ea58a81060f18b80064984ac906466f3457b30a97538044b0198283ae5d5241b97e54b05ef19e00159cc19b7231d4c8641532641b054c9d86c106f5ee5a47807b566d 0x41a627363200c7632804406ba9616912f1f5061ec4f1fcc1aaa4293daac6bc4f8581d72d0e81230feb431904000632130418ff43d00763240418a02fa068f1cc001f14058c4a47bc1875069f418ad06abc1a271367ed0065321057d0a06bd81d8c42010c18fb063e52b56dd6842d85c5fe43fcbf617258e816e2426007b4c13f1251eb061c41a795f7132062a42c93947064a42cc025d48415b800c9650043f7196013386f0feb621905b8c1f5d4f18ac11a012f0061390ff1e5061ac1a730e0b753219042f54c9886c16631e712c6eb0fdc538059814f1d8a81018e95d93d12f018327e81c1b41a68061982c078019220fa732961b054ca586c14b00873208041833063f65320907ae7d96c1012d9f893f18d0192206290ff01a01866720eb9f64b04006b7f67e0064065e5c06a8819200628818f4061e9bf0e069f96c81e4019084c1eb63219041908e9ad9bf83fe5d7992c11f5065a084a713513b79f9c329d0e01561ea5928174a962a041bd2c8392171d0e8185c742a04214c8201063851ac4775001a780e80e91ae22e27c061b0029509010f1062f51a5d4a586c1772006b4f063cc1aa0069d418e7061d5e5decc3c81a6d061ad9067dd9b53bd3afae50c6410ae2b4370062e1aa880e40e51aa0bb061a018ba752941b0549d8c681660eb94109059de97250e81759632a043a4c9904281)))) (cond (Nat.blt j 17) (cond (Nat.blt j 14) (cond (Nat.blt j 12) 0x729fadac106506633a1a117f017d54ec2983b01867009801a67069d818a67b40f5063901aec06cd4f1e5d4c8641138137009761305b99af9c90183e1e01c486614c86410dc853805ac9da217259281008e818be069c1db019c9175187d90201a271ec2803721941283725d60106188fe07e05c912b43287a02839325bad2c1665975b43b04b060b9ba80069ac5c018f1062601b4c84c94de45dce0658c2060fc6ddec56c539c4fc5bd92bf0018f06b85a647613e16e60ac00233067b01a6916e765060060b4197d383fb262011ee2019ff1e4ec962190479c3725d201060e8fc07c05a892ac320778632b41b0617190e816e2dc6fb4b06172d0e81762001a611660639e97258e81745b00294c9010fec8580419361e8060c86f86a9e916912e84c8589bb0ac832190e0176f008988885ac1b41945e04f84fc8901a3e0638818aa00a9756041ab154196b0a95328056c11258a1cd802594d4165a08516a36d6c6d42c40065a01a21a5c763a04037219011621a277c57c4b213613a7682aa0043c196531e1711371fd068d44e818bb13856567b1b7461feb63290561382ee36212e064b06804a0aa3fad90641007f0c0658897226c5b84d07e818b813516106b801abe00763200418e1062e44e01a6532573953932314475c962a044a458419281b2071feb63190401f820193e06af018b6 (cond (Nat.blt j 13) 0x44b93d0280c9504281001bbf7f6060e01836ca6e54b05ca9906814e2caeb54a05ce990a81feb51090449d69c0065cb2bad928152b0dca43807b299464147b004065d01928060abfad94641eb6f54b04196c526001833feb654904196c06588cf86d038007335b512007b4fb064ac18f70fc06d8419650fb064bc40fd141873009754104196a001ae315cc56cc3f81e53e419290fa06cfc19630f9064b7ae7d52c10fafeb954904186f0a9543804006afc1bcaccc7e506ea889cd0dca52804372952010dca53804182200a65300402a54c81065805065e0371d4e011a70f0331eca641905ca1fd94e990a811b37b9001ab30662aa1fe00dca840418b50feca88042ddee837298e01eca621904372a160106aa1ee5f0aa3793690fec75804371d4a012c458025d90c1eca76490579de7000af0ba06cd47d0298bd8bf8b087410804371d6a58a810fe6fa4e0009ec192dcaeb97a0462f64e085a743a045ec3b65d2d86c15361c0753a62b045cd5eca761904007c2ec006410304183ffeb6109045bd2e01b620dc7438052d7b1d042410f285a943a04e008532404ba819a252a741a040064f81d9042011ae0dc7328046abfad04241c7eb93a045da4cad06c1065ee16a4ca81007f4875a963a0430159c1a7f063ac18771e30dca7580461c3fb29601caeb98a05bb17812985f8bb9eb029d90e01 0x5b848a01b7b061ac19ab52d1fa66517d2214bf066f54ea1ca81853b62b042cb2bae168101006784cd41c6706f9c6068ec2dc196b06a841aa306e3446332f51794b1a73b62b05cc8eba7a04007190372a12010b30659cc068dc1be308731080419bc330069202d53b8210c42010694ef0f62c196b069ec1a7d22c1a71e206fb94e421d0c201067a85c9f917f93c0be82a1606583cb52a06d950c641feb5219046ff29bad6c1061801a40069841a3f5f306fc518dbb46e7b2994a41060a1ce99468156700cb81a720dca838060ea5ca81065a01b330a60aa069d81bbc007532505cdc591bf46703a8029d4c4100a9750042d3b294ca411b70a507a6e400a6542046c979c1a23003a81934069a81a700ad0e9eca76290402e5c8c1068d028458214e98ac1469753b62b051d83ac1a2e0fec83807fadc8641c8eb75a04012f060d018320bc06c8cc801e41a8032a15010672730dca828041e01e470b80a6075123068b8fc8f88fb01ec1f00329d581261eca7609041f16c02bc19aa122066b018625b8eb7f64b042a32badd681752b61b040069fc1809b01ba0067b019e206c005321107b294864100a8521041bac067fd82ab0b6caeb65a043729ca010dca738043729d201b653219045d9ff0f00ba647041839060b47dd02019a506687b29952417b800a754105ce994a8172a651a07297ad2c1)) (cond (Nat.blt j 15) 0x13f1065dc3fb29e01962cb1b07b27ed2c13acd7ec96a0419bb23b7ee628100cdc48c19b7063e48f4371d420163a12c06d94cc819ba066a0ff018647e05e04ac388a91e86880066d4cd44845c40371d4810dc7548041b6232f066dc19e9063bc19a506fec1a3b42142923422b2418eb5ed36b065cd5e599dffc7f43fb5d6014a175d0e81d7eb94a0400ef32f06f8ea371d681066b83e85a8371d460112306cf0ca419b10678c18e9065fc6d06fc1c3a4fb4e3128461759631a046b91c04068d0fe9088890361d0e010638d794a3ef065ad5c58fdfdc7d4b85dc43a0403290ff0f5065ec19a9067cc1bed063ac8bcfbc18376b900b9413043fb6a2011f7732941b07b6a5924106abc361cca0185da92a0763ae5e810fed858040376083804802ec9b43b03320002f82ec1a2d5e10638c1a270bc0019fe067809c018ee17c068a25d6d92c100dc83bc1abc06ad88066b81983c03b01b7906fc019c1c04d44ec6b81c294e64be2670dc8318043720c20106a91aa1fba0e594681839610a042d03f4dfbfb29da4106883a752a0419ea076001ab5071d4187506b8c1ab916a06afcdb403b2a141067c819b4065f04b94d8a0f1054310805fd5ba48b88c1d9c832f32d12c065dd0e9d868153a762a04c8773fa62810a90b9a5c864a0429f2ba5d6812202f4126fb64309040067a81ab6065d049b6bae6281 (cond (Nat.blt j 16) 0x436990e01233071fcf9d31af1ab064754cb1b041a01aee06af84e8019508c16ef0096544045a019f6da6eb5b044fc0624067d81c7800b64150418eb063bc02d440c100b6103059fdba4c9d9028106ae8313c532610b0418ed2a9010801aec06bb98b829cfe018b806390dd8d85088c33c061a0d067c0e0e9074a018ea1e2063881c72063d8900ba97006e5d4c641ba75319046f02064e59f4cf419e178e35736f1428403fc32c97cb43a0451e854db773fae68107e222da7eb6b04062607f3f0062c018bc36e3393fa101d202a60c19bc061b99e01f089d0786de9f2d0e81440062e8a90db0cdcfe00372a081060f40190c50106790010c40c10bc062d5d4f2c6c14d80dc9658046c0d8e9cf2c6c1074288021cf2c6c1874cb1b04cb8cd00173067d86c81a2c064c819e80698019fe3ee0eca8580616a58e8117d23e06bf8984be0906edaeb97a04369d0e010da73280518dcca582c1732910b0419310738002e44041274066a019b4a74cb1b04ca80064f818381437258e01964cb1b065872c2c12e967d001b3c330fed961904187f0668c36590e0167a001b64125365131071ad213b066dccc47b01bf900ca753057590070a03b818fc063e93988f03f4032a5041345d84f818ef5ef75a632a041d8c82010d7632804186e129b2d0e814bb0dca6580401e4062cc19af06db1f9418ed6333f3 0x13891d946806da8ee0310284a882068f82b01aa8434420278065880201ceb06fa4d19846706da401d4c4416a6064c0193c6f80730659843fe06a98047b075fc61a3073a41be72c4591941b37074e419a56a5064bc037261010a606a902dc1a3a6f607187cb43a0400c18bc5019687818ea0b70b50a4470065a81af80076530040073881a26062e81fc1a620a0064f08d019346dc075310804294c42010c18e60b36660b16cbc89edafb9b044001ce006efbb6d9064126c67b064941d6b067ec1cbd0688419313e3062d4193722f58c43b072a470eda758043fb6960100dca5206972d0e812e66e90648c1a2da7dc96a042a40064ac1cb91273eb064bfb25906410a8642806a3725a81da8eb6b041a89ac0072c819f6062a81bc1a3207006498ee0b064a00190c581069cc0372a1810e44621be100194c4810853108047c18d040688856be566001ca1072b419f11819231402194c811ee064cbb6a506410da96580400699c1ba9238075849a81963072a419ed063f4ebc18a10648c7ecb068a4025904c10096415041ca9072fc8812067ed8a58b41e036a50e0118980df4c9d84281065ac025840c1074eda910905a732a91b048e858da07006b001c81d39061e5e06885f0fa0073211041d2e066f818f43a6063e87c8da801d90c8162d072842d9042942b0075321045a29932c6c1521532c6c1))) (cond (Nat.blt j 20) (cond (Nat.blt j 18) 0x13c4f52ec19a14334b77c1aef4bf23b071b81f419b11276aea14ca4107590c886c01d3a071d5a070b0aedbd819b4076430804197d0a4074acec8806ffe60ed4ac12e9932cac1067a65932cac10ae06fd92d2e5d50a414290be06dac4ec01950cc177e0af1a4067902c20e994a81001cbf4b40b6481c242b36b206589b88196c065e10a818fc065f89d8298197607498025d91c13f530a1e406d9c1a2597cb54a069f2d52812c3a908c2e04d4ae42e40065e83102901a74064985134181d80065d51063dc1bc19a30f9065cd0941ae14b122d3068c1c68341bff2ae6bd0659c1979271065c41e01cff074841d25062a41be9066fc1d908201375074e01b322f44a84ac141bf283a642a042841a710648e50ac42c113083a942a041c404aa3a1975cb4b042acffcfaee9cc86410dc9738046e0fe42ba9d72d2c112a2ae0da7538042b4006fb8be019ba0bb0018eb063065dc50ed0659cfe4196d075069cc1969069e51ec196b072dc1b271230a8643804187c065891d81bbc537410a041ab3066c43614c2014a23671fe06fa82dc19b60128c18e7065a41c41a6f068073bc1da7075f41a33068b46070841a754770dc985804192a065981cb206c881aaa0fe37b6836190e010d8532805190193c4703e83e306ab9bf048d1f8c819c81938fecb109047d8006388196406c069a8193e073b01bea279 (cond (Nat.blt j 19) 0x4cf51b419bd00a9632049c82fc193e0b6067a85810066c01d3e0e0730074067b98a01c2600962110419ef071ed0066fd0bc1d673f82fd4b1071942a5bcc19a3723066b5b2b70e7075941b7d26b4f74e31e91790fd12e07111d068959dc3ac1c33070bdd532cac1a74c92b041ba722479eec3b07841a210ed22a0018c1c360888c1b41881ba6069900066ec1908c090e506606ad40075881b81c600a44e02ce3c19b430fccbe1bb8197e6fe066a1ca819e8064e02c019e407213a466066e8ac82e419b6075825b2d52811306258f2cac106ac818436a58e01062542b10b041bb2965cb4b04dcc43b2075d41be906dcccc594ec42c14b816e0f20b006673a942a053e47e8043e42e065209981f93a86a01afa0138c49c3dc1b6b067f41d77070c418f5002064066a0193c43813912706bc93880074dc18c1c350792e4064b419af2a70b70669c64b30748508c18bf06ffc19f507f07a08193b43712607e00192c0a4066e01984b81d36062070d01e054b206db019ae0b6422062f81bfe067d0eac1c2e067e90a8b8c1f92d03fb66201079ed964190697658e81013801c790e2781c302bf6fa066e019280a0066d01884a819a4436066a8a882c819a2066981d3206bc93888f9d101d703a7ba753290418ed067bc827e0ef06fe69d32cac14300e50f71622e60e6012f419a30649419a70af 0x1254f04ecb410905c181d41b2376306fdc032d454106ac01c0000b4315054cad06c196cb43a065b2d4e8157f062ec1aa966300021cc9010718c1b6953947306dc41d3e684f92a478c6ecf13f0c5c499cb0018bc57206fb81af2014d402a5c88172a631a069b254e81a6c943a0418b5dc9fe5b055e1ca550681fe54109040a7c943a069f254e81573062bc1a7b0096541041be0001b63074c1cec19f906bec62e147b1f206bb46b698f2c6c11300da632804584773a641a040076ad3f41c61078c45bccec1929064ac1a3b6b3737761071a418fd067f41e55dd8dd82bb070d5f00b4103051d84ac1ae81a8330feb42190698b2c6c14e4da6eb4b043fb60e0183da62a040065981d6e075c02f819e80678839c19f24740a016807c071b82c8f601ca4141a34071a01c6208f941ba606e894813b13e07c81bc0065942f419f107f167101a330718da85873707b067d419e16528c1b2b62f070b41d6f420325071b42c51cc19e70632bf0ef068b41c3b070dc543b17d4eb4f71a10651250f3136eda621905f22d2bb754a62b041baf0667e30f41e9068a43d48c800e4734078067c819be592801b2862c070a86065882e819ee07c1642d4067d01d6c071a82b93a956193fd32247006790af03b019e04c33e12b7068a8ae41c34874cb2b0474371324e712117d001e819bc511f81b26261f258e81)) (cond (Nat.blt j 21) 0x4f981abf07acc1b630b8072ac1ca1070e41c0b852c56b41c3f0096530041936077d0706b88193e0ea0076520056c41881b37069ac1e6eeda954904d20182a7be072f8186a072e07b2546d02c1a7cb53a05caa546812bf016b82c41eb64aa070e10d97f88d01b320699836a5c6010da9538054cad02c17b56a500975110436a4ca01072b4ca594681651b40b0405a60e00a900da97407b69d92411ac22a4e73f187a963a046e92cc021cc88166e00853260403725d01daec97a041cb3ec96549052b1098bf91e99d01c6a0100063203041ea4574075e41fc187406be018b6062f18cb2c2c1962cb0b057a97b02c216a58a81421072b51d529c1c652f975dc63a059b83b5d4a01fb6320907b5fedac1001e7c56c06e995d92c01bae075ec1dc1de4077b81dec070b05b41dea4b706cc81ae606b901ae27c021d09015e95bf071fd5c42a58ca01102b05e53916e87f87d81dba17a1aca7c963a04a84ab8ba6cb54a04506bc8057306ea41d76076fc032590c10a0c96e54b041aef06284d82506d42c1632b50b047bfb1bd52c1da9e54b0769fb1ac172a941a046849dd8c40070c81df406de15a08e928849c1b74072881e3b069076d81881e6e06be81af64621910845b2063b81ab606ff002fb27f076f4019504c1001c2f06643f06fb41da3b9532190402594d01077bc01d8c881077a94e01cb2 (cond (Nat.blt j 22) 0x1074d958dba214a506c1180077ed8981bfa1a51ad076981bb472400cb74405c857cc1ba506ae4193b00b74030418262a41b622c1b7622078e81ca8532740b054f846ef6f33fb0dc8528041d30852961b040072f01e3607c9002dd8c013f1732b40b061658ca8153a074b54a0183b474527310a04a017dc1ba90798c1eff28193f27d6f70769836a5ce010da9758041c27009753104f8d7d9be01bf006fb8dbc36a54a0106ddc1aab00fecb50419362666e86b43e83ac47006a074a01cf2060894a58c681529310a058c6d02c1017c8193017906ff05c41d72079f81ef60f14ea078e81b3a0065436041b7f6f5078cc02a595011b33ed56830ea41ecead1ac2b89bdfd0f881c626ba6be6b606dc019262c252d226077c57b819cda805eb075bc1ef352e2700073203046d8193e070f8590186427400eda85065cad02c1064e0036a148185a972a076bb25681073e43694ca0152a961a05acccd00077d89a459d49499c7e54b81c3606f901934064f8a881bf4001b736e306dc4288206edd6e5afc9a005e45e0079914a41d6406dc9b881ee83f106d901a78dcbfe4b064cad02c17f47f006bd8fd19db25b90ec1da9e43b064c6d02c153f06fb56f61ea4ca8133807398189caa4c681073b41c73434a75b43b052fc369d4a013a61ef001d7d078a002d950410ac06f9d6dcccc1bef076f01ebd 0x4fa41d770f3101d7f4e5001c7c5ab32a720066b9c8b73fae281173071dc00749add790ec10c19ab6ffdcfeb7a053e0f98027d5ef0af3e5a75c43b05085c98dd018760ac47a0aa001e3c66306306fe55941f6b06fd576a906ecc1cf73ae0679c1ea906f9c7301cb3832940b041cfa07ab81afa301db2461065f01eec074b81cea073a14e4021cc98153d181e666630658c1d6d073ac42e50c2ec2062ac80019345b64e8067a0063f06fc53065e41ce5065841ce766100dca8004b881ea406f8802e500c1074a54ca502c153307aa01f646a206eb01cf40a8066f81af4181d62075801868759641a042b80072c81e6a0aa0b40ac36a1302742622e6261067894c9ca594681073d4063806fa8c07a901f6067e06ea01cf00a4066e81af000b6413041bbb00b6403041da6435065c01a2e06e881def0779c19b606599cd1ef88e0fe08d56b01d62566577a72b41b065cad06c1973b41b058d4d8cbf0ec48fea16d0ac12b6075995814e50841d28531b40b054c5902c197cb53a042801cb90dc9728049a08d48d8ae80631076bc1c236251b006eb55e41e61072c46c94c9d82c1001bff5f7066adca43a1cca0156d001e2262d1b4070dc1dad076946b01e6f241f312ac3ff071fdbdc1bad0658ca2ad1bf0feda38048d06fc036e8c816296f7a32b41b041e60072b959c0294c9811dccad06c1))))) (cond (Nat.blt j 35) (cond (Nat.blt j 29) (cond (Nat.blt j 26) (cond (Nat.blt j 24) 0x41f0307cf01d7e074e81d01c96b84a019ba076f81d3c0fd729641a044ac29018fb0a35e1001ebb6b007ee13841c620a406da018e61437258a01078072cc1efb07907eb41c33642b40b041bfa0b842f53e859642a056d01de15bb001ea507addab01c3e0a0067981dfc066c81d4036e60011e9072bc2ac1c615ad07ecdbc41bfb074fcfd92a83b41be306d8c18b307bc4cb81ef7075070bc192100dcb45041aba070f81bf64bb06ed01e2a066981a2e07ae81a01fd64b406ef001cc85415ec32e0e02750a6070e50a819f70097535041cfc0e10648819ea067e81e735fe5ab62e32a961a0419f3072fc3728ca0107aa72badce81a3c961a0419ee3a7fec76490403b25dc1283876ba5ce81dae975a0419f40da3108042f0ca401cc40c147985d972a065c6d02c10eca528041daf52a971a0402fd22fa8d975a069765ca815b6076a61725ce810740790129818ab4747770862f922b2a122c677074d56d9e8c19b75a80769d3bd68d3c01c7f0679c18a75fb17f0728c06745a4473066c819685ea4f657e066e06071f019badcfebaa053d2e9f90ec10ca7328040670079ed681c8928418a677214da15dc1c7a42fb97e43b0402e5cd4132e5f4428072a01ca0071f21f24ca81079d19bc1d793eb682a01da157b4e83ee0ea061fc19af2a70fd01bf81ee8077c9db90ed3f019ae2f20d9ba1ea58a81 (cond (Nat.blt j 25) 0x4031904c11c1bab32324ef806f86f427f074881966066a97d81d2c07bdc19ec07ff01da67720658019b24e133656b47477a076a01c6e066e81d603bed9442410dc654805a8006f56f1749f01cff76306594c7270658c19a75f307fe41fe8070f535fb33667f6fb06384f0dc6438059072c2c12fd3b80d7fc9a58da5d32c6c1001feb642cb0b0419602dce5946810ed9758055e81db6424754961b041dad075f4b8419af00c6544059472c2c101b99bf019b207fb81db80064215058a0365906011818ae5f4ed9fb6b041def97dc43a043b65ca0144007fa13c5ae01b36330070f01934067d1ae8c73207ef81f321e3071b9cc07c85a01ca0077d01d785ee16416f1a717b06fe803ed91416f516b75dc43a045a006e1249a01ceb72f00dc982041fe44ed07be01d7c271181b241bf47e5ff5ea6b22755fd077b89a01bf806fd8193cc96fb4b041c7f062d4cac36f187dc43a058e01ce6009bc7dc7d96eb4b0406bb074fc1f6707bc48e81fbf081ca3065d4add78d7d806ba074f81ef0261073908e418fc5b35f45f57365e207088007ef53981c677b70a9078941b6d067bc19bb4b4063ac3dc1bed07e2c7cca078e440b40ad33926b1642e10639f65b90ec16b6a5d962a041d73077954b806b207ee938c1c640a606da818e81c4078d81ef8070d81d81ec1d2207107bf9be01c22075a83f81a34 0x4467507e881ce66ac07a981ea8077c81dba07f898b99819cc1e6452e0cba53c8ba0585a901a6e47c069821f250e816b7074fc00c1fa007391107c0a0e16b4ba1db81c6c001aaf06a9de841d3d6b50e7069cc007ce4f07ac01e7e52d07a9028364af0cec8ce9cc0207780c80183c159b19bdb901ba8671673065b99d40076d42835071e41c77067ac1cf9065cd8a99adeedeb5dc41d3b6b30e5576001f3772c4ad341eae079f01ea20a0d02823079e019fc67e067e99e81a3a07bdc325906010c96438051d01d7a006431104db01c75071c419756af06fe53c140096515041d60074d88c8196e0e80c96548041f2a87c964a058a01e32073a019fe664b97f64b05caa58681076e12d2a36e5e814337a9ec7f64b046c91e03b1d4a0133601c901e760a0a0aac1d38074b81f2306472247e32c3a400eda84041d35074ac1efe6f76fb071ec1b75068cc1803076c5ddcc066f4014c84c1078c8d812c419624b001c85bf4aa01d2b065bc19b35ff06976f1c1ffb0a0941c69627060adc9c18ed348070dc2f41e2917ed908241093a43bd6b01b03901de80d0d94077801db02f4067881d682806fb0670a08ce32162b63e662fb641090406fd6f9623063a4a901d27065ac19af5fb06576b0a085a9ca08c2ff62963c6602c06fc6a624cf560609837260e0107ffe0ca586c10b6078881fed2700e9066)) (cond (Nat.blt j 27) 0x10a0fc1e370a0f41eef595c8287b07895fe403ad9001068c01d3e3019b837909080ea8ee0ead4c5fb807710a1e41e23068bc1d3d066dc1e21072e51e59cddcd3bc1f76701a3d00a9752041d7a52fb97421905facea2169d0a8137607a893f51e13dc65221d2fdfc0076d078e42837601ee9415b01a390a1d48077fdf9403ad9101072d81cb4068a81d38066c99b81dfc18dcc03ae51012694fa473073fc02e508c10a0e97b19cd4a41e7e7e65e1474075d36badd6814f20da5438053f1fa92e40666074bc1d71066ad6f93e41e7b4fa001f6176626907bb110a1b99fc1cb200eb641041cfb5f566f7199c1d6fda9eb6b07727f9ac16a856b34da81c7b0f5eb97419059c9aa407634bf07dcc1e2d07b9cc07af445600a1a55c81a2d078cc1f53dc1faf073d4266f079d53d02d53ccf9c61e90718c19773684f901d801e3207eb81cf40a1a02837006431505d852e41d7707d881f64281ebb00edba4054f42a99957b8400dca760469d2f56fd5b36a7ad2c1071e0073b077e598860a70a18f69fa5ac136200e9643059e41c755685284b9371dc7fe6b041a7c00fe645043c81c6f0f100288283e56707ab1707ae01eb407a994d4906df88e5e98867015ce12d0d88ee9aa3fb659241068b41c35072eddbc88036594e011bc532640b041c6d0799c1dff5626614b30052350a0e81f9307ad01ea2531 (cond (Nat.blt j 28) 0x10720da9728040077fc1f81a7f07685946c42c1651b50b058f41d75074cc1ba50b2c6c1060e036a50a01001e428b6073e81cf8067e81a6c060981d7a6ab101e62074a01a74077e81d7c0d8e81ac1d78379067c800f907807ca41c16b130a2d54344073e41cf7067e41a6b075e5aa83079841d27069cc1df9075efad9442410a676201eac1e296a2060c50e575217351664f5001fb57aa07cc03d90075069d828b2078f0df1ad0285ab3b6a59641eda960907b6a58641064dc9fb6b04190025d80c100eb6430599c1b85e4196e072f19ec1eb00dba52f82f01ffa079a01e3852837c069a9d2594681077bc2c407a26e567e0f26b2078b01e3e42e1343a90028a90ed06c07bf4191680720014c8541069a81f26069b0287e06fa0a8c1d2e426562427641a054d54dd906816ac67a078981e220a0e41e2862606a99de01eaa23922b2e906c9a9972d2c1078c4e9036994e014283a42f82f74ac4b94b427c066a14d0007e993f01b40079981941ef6755e439828a2141fb606e539078b14f01fe8074b846bd6bb062a01abc0c1cb6326061e01da8131dcfb98a041cb17ad01ed9ae09b4e80ec80078a41efd06227a49a85add401dd82862078e81e6206107bc995750a1f962790d9f41e34626073881ce07fc424b75e64b053d5bfc4c16f802777764f20a1f08081ce06b406b72a001ef97987754f1 0x10a3d8de81d2a074a02cd9c19c83f69d601077ff6bfb228177043d01fac60a2dc1eaf07ac41eb707ae5f1370b607d9c2b97a81c428f307de899c36a5d2011f6077f01da27ec423102838074d81d7e0d76438059e4f3b4060e4ec1f9cbfc18f107ffc1df5074941d23060a41821564edfca8a050e51850e8007ea8186d4750618d0f569807e61320b107d882a57941b028ee64ee1ba06079e94c4183a103060d828c02590d0123a23262a3e5076bc07e8101e7c0af07d8029d78d760d9cb0a1b04c01a828ec6ee2e77276e046b66c7e02fa01f8c4bc2b81f3f0a65e206958ed5b943079dd4b81837079ec1e755c1aaf6a66aa079ac1e676ba06badefccec8b86d9bb419ad539642a041eee23713271c9c3e93f007e17e50ac07cf42917814079cc282f075d44b419cecdb8d50a3a57c81ceb06ab45181d3b074c41d2f06a9c1e69079941e630a0dc1e2d7e37bd7ad11a914a160076420047bc9b96cd4ec1eecc97e54b049cc18291b26e93aa1a75c07e212a0a907ce82856f419113b00075431041e617b77b5079941ae50a3941d37078a401d50cc10a0c81aa2074b81d7a401e6e0a0a81d700dc943804cfa614c82410a1881aa60a2e08068901a222a407b985081ddb90af41d6857027526701ee5ec48b467b73a4060bdf8c4a41d3b0719d906d42c1066d14f0025d044101ed82a59460117d))) (cond (Nat.blt j 32) (cond (Nat.blt j 30) 0x45bc2a41af707e9c292b07ad5cb4287132606d9418372ee076ddd981d3b0c96538046bdbf81eee005b42929701eef30b07acdd841d3d064a42061c473e8001820060901d029282ca07ac9d801d3c16c6c28ec07b903ac1f7c0e35ff0a63f272256b061d1886572d0e810dc9528041aea6e107ee41eea3a16ae1725eb07cc90914a59068172d76262576422cec97419057bc07ff167581ee7142923181ead73b074dc1bc1ee90648d0acb8820ce981e293a70e607ddc2f97e82856f428e707b84bf9285cf8aa9cf1ff49d95e407fa0ab5b76aa061a807f90a48440c1eab739074d45943901f750bc5f807f3eb6fb501ee55b83508d0cdcf0bf1cf9885aa5d836bfae681078882dc07f74828e307aec1ac3881f730ba5f60a3fc1d63075841ab50eb061bc187d0778dfe41a3d5756f9061d57909e12955dc1fb00b16fa42f43d4305b6061cc04428e207ae83841f720b95f50a3f8c0b3081db0075881ab40ea6a1077881ffb5b5068f0ff8187242f01fe4380b0b2401ee10693a0078b41ff80788c5841f710b85f407b0a3f41ea75b735bfc28633fd2f8076a56adce082bf0f87328051edcd41f207a87f000da87705ed5fd42d15c5c844d01f2747d5a685dca2a061769ca815a300a7213042d56a28b2d068101fc81881ea00a0f01da2502e44e81f6a0b15ed0745b03f610de41dfc7b2241eba (cond (Nat.blt j 31) 0x1543620b0694b2c6c106bb81e3400197f12c07085300025949812a2075e41d7106cd41b2f538749653a04007abc1faf07ec5d801a2f0608d4d97981b33301877075dc02d95141fb6521905a88292407da41f75652b10b04025c8441078ac1a3b068fd94b2c6c12bd0fc6548045d01f6900fec6705fcbf99442414e7364da9e65b060f6a4a8100282b7f62860da95480654b2c6c10fb072d03fb69e0100183c201fa007e88b07b98186806bf9cea54a816770669428f2973b62b0419b0066b9cbc1a204e300dc7340403720c010a08c3725520133806c940060d912159c02a5cc810a2d803729d0107fdc1b6a5f806fb01c76839652a0428bd5a9feb6529053ec18b8060f9cea5468107b97fae54641067d81e7600b0a3d41fa906f8c1b237a507dfc1ff407fc81b3f070d58b81c71079b5dfc1b3b00fe96505ec01c6c079a81e620a0d419be2ac06ca01f3e674074c1cea58a81067bc1e7f0ca84380612a58a8107d8c507dbdc801e7906cd46e41b615ef0729daddad69d6d92c107bbbd9508641542961b059c01e6e001fa107ddd899ddc1b337a90798c282e06c841c7f078ec1a6577d571069b46d59d840020a4c800a4b4507dfc1da306be5dec1f7556f6241b377506cc5e9c1e61078e4282c06abc1aff06aed9d030a3ac1d6f078076d6e9f992c107bc17841e2c00307df41f73622777 0x418b20a45e36710a3b965d85e237f69b07fd81ffc07bd8d07cd9211e9c025949c1062ec1be96ea074fc1be5d8eca7a04296b5343b107ef04a01a81c01ab0002841f01ff929894193507d8cf0a3c41f3366e0a3ac18b162907af4192f07bcd78135155e107fcc1ff5073d4372992010a5d02965181da60678019be07ef818ac6ea06ac0025884c13c186f074ed4c4eb9a00dc832041a3e57857706dd15e81dbada9eb5b041fad3f70714a5952b10b04eb01e6e3a90002d884c106b801fb80a5e81fae0a59801d485410a6a400a1062981eea0786651375b70720732c296c072b9af01cee7352b30a4ec1cb0093f83065f040686b2075f9806b8998c006294293a07ba44d9cc0192b066d53e81d7d06ccc4001fa04fc06cd1d4f2cac100b9213041d7a0018a107c0735b206d0a4881fe506f6600a2f418a35fb07abc192107b941b051875b306e073a429670a4ac1f7f07c957dd5a8192707df41f350660618c40096540041a6606cc01b600769119c252430d5f2068d00075fdfc41cf53b94ef00187e0705af06a1b40a3fc1fe206c63d0a2e818a05f807ab018fe063d81ee200a87370403729c8100da875056b402a5d0815aa3670dca7180402a5c4810a4f802a550015e934a64972373a961a041b363a2075d827e8073b0ec13980073a53e4ddbb6a48641daeb65a041a2583da52a054f41b3a)) (cond (Nat.blt j 33) 0x16b70ac09431080436a50201074b800689c1d5e895bc0063d81a7c073901a760e80a4c818f867007c9029340a4a01f41ff407de99b0407ae81d6c00cb514053c9e57907fec1aa7081ded0689c1a250a09418f30690a2001b41b2c06ed82a40063cc1a730e50a4bc18f566d07c841e81d39066081aab3f20a08c1bb5068942a01deb06b003b41d34062d01a780e40a4b818f466c07c801d38065074e829b807431080590ec86c1077a01a22068802820063b9dedd801901c8fbc1fa45bb5743f106aa81bb83f26625be752cb1b053a41ec1fef43b77b079ec0063b81a74069b81d2e074c03817fdab4292a072063c0292c0a4802e8296f17f6200750760770730a0c028320a0d02838074d01841ffc7e306ac9df419c18a607fb01f7207dc002d485c16687818e5062e41d7bfecb2190418f6068a01a240baa65cb2b05407abc51a80af00eda740418783a1f7192813d6d01f7d06ec41aaf0a40aaa9dc65a04006adc1a2307f943b6a4e010c2981abe0a006de81ff233b0a68419fa009752304007da018bc0a3841d2a0b65c3b60c2013e4576078ffb6bedac1061c0dba9872c2c106cc61f6992810da6548043b5d0e010ed753805d369868175dc64a058fc1faf541960b06d950424107b0639400b30a5f81ce06ee0064317052cc29a5643b10b0402e440c10054300055fe152442c10a49c0 (cond (Nat.blt j 34) 0x14b6005e13e40065ee16a5d28100197966e00197c76b00197b4fa0019763a20019751ac001974060e80065dc9f40065c8df40065c41868001970061c80065bc6f00065b8187e005a42a4c82010059c360c820100594320c82010058c2a0c82010058431cc8201004fdea4013e5ac004f4314c8201004ec18a5004e9ec80138626004dddc801360a43108040134623004cc1a001325ef00193a4e100193927a0019343b00019335350019321e30028ba66500292b061a400a4e9ac0007cf802e1cdc100293700976230400a4d5bc40064b41931075b418f707cd41d69101d6b063bc1f710a4f5bb429b928287373d0a1a43ec1d7106f8c1beb078cc1af5005430204b07307bb04317a59ecc8464abdae985a0418bd1e01c00a39c187806291bcc18b8001e21872cb1b0418aa07cc800759418e90758c3d41d6b0629d78c18e315bc002a14c81062e19d5bb2972592816ea1ba5bc2a2062c400fb0649019200a180286a0a7981d28736075a028a207dd81f6407c981efc07bd818f84a372c07582e614ca410a4cc1fa307d9c1f2b4a07e4075b41bb932b6ec0d85438041dfa063c018be062c28f61ca817ed061ec36a14e012f5062800063ec28650ed6ba1ac081ef7063cdf801f7f003d41a4d074f029680ec62b6b90a4d81f81fc2818b039c283e0a19029e007489cc01d62144077c81b362c1b7e 0x41c7f0e1001ff63ca06488044282b0a8f5e9c3903a41ce70a48c292d1b50aaa41fed4c1a3f17a3dd8419e507fd4e064849076bc1cf10629028f306ebc283f06d0ad064d4718361c82016a3007620205cd01a6327a16fdaeb85a07fad882416a1001daa0a3b9e881b3c07ae9fe81c787c00a0946bc1e253b657300dca32043815cc1b2e65fe00241a3f0a4ac28fb0a4941fbf67b065841e2707fa5e9037214201062881c660a9c42a6f13907ac81aec0a3a84f3b6d886413b256f0bda5db64a041874071d10dd882810b3070d41f7b001a64068d8193c07f9000c29ef6c036a1c41077b97b4007fec2a2d0a79c2d83615020106df81c7207ae80701fbd07fe429e50b20a48c2dc68c1df9077cc1df10ac118d41feb07f8c9b829b8066cc2a59020177372e72b070e018a00e50b3a76cb2b041b7b001fba077b82a41df2077c01fddc82bc2d028ee0a3e0680197c066d829818793ce9c3fb692015630b100dca4204307a902f41c320750a87408041de7005f15841dec0a5841fb600ed984041ff1077c614f2cac106b881b85061c02a8192e07ed83721520106ae41df30a2dfb6588641a5d964a0418610f007da42857d41c612a0625001fa8381e3007a80193a543761b0428ada7c964a04288029d0901060f41d7b070f418bf00196653e660075b028828b007a07a983694c20153a862a040179)))) (cond (Nat.blt j 41) (cond (Nat.blt j 38) (cond (Nat.blt j 36) 0x4292906cf45fc1b336790a4c41bed1c1973079dffb6c86411a2066b818e8063d418af138502adfb5300da963065cf2cac15c18b133c0a4a81cba0ed9738052ac2ba5d36cac1001e3d5c19bd0a69c28330a7f819b70a59448429ae0fc245e59cc282906cb41be70a4ac2961a73cb2b047b019fc6ee078f819e80a7fc293e07989a913ed9f9888369cc20183da72a0436310074302041d85881fbb667063b018a62b40a20029a9078ba1769d281062a05801cb107ee69cb2c6c1001e370678429f8078d43901eeb076944901c796770bc5fb078ac369d020100297d07ffc2a2b0a0ec2a6b0c2921072c41b230a85408041ee8078f04842e800a0e42a2906dbc1e2f0a4e42ab507be45a01bbb07b9c18a806cac4171065f418b785dc64a043b614e01002a260a0d81ef606ee018a506db05941ee40a4d81b68078c019bc181ff60a5e01e2e0a4c01e3452a6764ed066a80372148185d974a060f65ca817b30620788c197f062d1ed81ca3132972cb1b041fac0028310a3842a210a5cc1ff5078bc2aad071d41876078dc59818a007afc1af90a3dc5a54959c418a1765928101ea43983ac29250a4bc6dc1e2d0aaac29f90a5f028bd0a0b41ff17530c18aa071cc1874078d4297e0a9e8196b16407fcc1ebd06bdc1af50a3d418b50601677630679c1ff76a53be655ec3a5a061062842704c15981fa9 (cond (Nat.blt j 37) 0x558829700a0914fc00e707bdc1e3706fa4296f071d419346e51ff071cc025c84c1073c8296a4b30abe41bea17a001ca7064e419a00a39c1aaf07f841ef54b700ba413042960732a41b069d6d06c10a2b000658c18e92f60e40029fb066b81a3a7b20a199ed82ab21fc0a6d0c4418371c1fa407e881fb02ae0a375db64a047b80369d58106988bbc1ab87a97ab0900bc6e007df019f86b6001fa10a1e4186607cfc18e80085434043dc19317fa1af061e41c260bf06ac0ab81ff866d53a962a041cb107d002af8078e83dc2aac00654370429f40669c1a337ab0a0fdc947d429ad14a0a5ec29751371321840c1b6da75c64b056b01b0e067c81aac6ba5316692990638cc0649418bf2ed0bb002ae107c9c6a001340a7844bc29f1066901a307a80a0f029aa0fedba80460a4f41cf1073bc1b3f06380292b6c70696b7067bc00aa982a2306fe01e7c079e84841f3606cf82dcb906f81cec07c90369502010719d52a58e81004a8297900edb63042a620a2c02872064182aa2067a9aca176d92816018e00739c1bf307cbc00a8ac19f462e6aa001ce9073841f2f481bc1fe90728c0065898f42a29067c98b1aa007c1e650799c1e630679419f30a79030ad00d98520419746ac001e637419e30a6b428390a89019bd0a0bc1e610a78848829711270a6d029650a59c296b1f30ab9d10688dbd42a4f 0x10ab8428b9065c9d9c1d614a0474a3d972a0405a8066845a05942010080081e233290a1e418a20a7cc00abc81fe406eb85841fb806bc802a58d011355a406790183713413d13f0ac893fc28b50a2cc40a1de5b72d28112a3658e81139002aee184e0db9832190418f9941b10b041a220a18028aa832cb1b040321cdc1002ae907eec1ba513807ebc1b61a8c963a04186e076e95d6a3724e810a0ee4cb2c6c1002ae507edc1ba113457807ecd1ac29e3061d03066e0182b0a4f44cd4dc5a01b73061ae0cad06c10a1a81b6212c4b60a2881fac06ca0007ed41b7f132077cc28e30a1a41dad07cad2d5bd8186907eae0ca506c106ce01b6606cb04a84a04980372140106c94182b6fb0a1fc1b31077940361cd01002abf0a6e429b30c1e6f077bc29ab0a19429bf061b8bd41da907c9c1e67233942b41b041bf8063d4297e0f90a1e01ca46f407780196372e0a2f028a0077a805700608c19340adc41f7d0028fe13c2300a8bc19e20a7a0180186b0abd8296a0a4e028f00fc5e812a130069901a66068b8025d50c156c1c1975009643204a98c9c3e58d5ce590a8100b6423041e6006af12f52d41cfc074a9a06df94e508281642b10b04282a070f81c36226062ac29aa01efc6e828737395682429a91cbad7820f2d0a817fa7750ada94fffad0824107fc402d0814156200764240402d04041)) (cond (Nat.blt j 39) 0x41dad07fac19ec0b20649400600a3b01aea1443c2b78063e5fec19e5062ba9d4c86410a4cc6f85d05c828f100da75404286036007db0dfc19f0067a428320af064881b680adf418390b400c060fc28f30618c2baf0a8bc6a019f10b20a0c45ac1b69066d41b3d06d94282b0fb061ddd95bf9dbc1d2906d848d81f63001ae670b061882ae90a3a3b69d8e41eda753905ba80369d941eda762907b69d864117e0a7bd790187e0c2a291a2064b01d25067ac186700b6435041b3a0029ed5447b1066e801d4c8c12fb69cca410c0076b8ab019e40111ab0a88c19a00a7f44068bc1a3f066f1fa81837feb642905ed81b34062860e9d0a8106cec70029fa13e386a02a20065f429e60a2b02a260a2e819a207ee029e2075c0197e066ac2b6f6370c85308041da9070841ea97e60fd0c2be15258ac1065dc29f2002b270d58400a2f1ba8196107ed000a7d44e429fb0a78428a70a88418b0065d84f81c7d1b4065903063b419b4065f7ae5d0a41075b058400a7cc4ddeb029f97ae0708c1bf106fce5d2d8ac122373f0a6e018a35af83a720a0419796b4d8eb75a07fadc8241002af607a8818c00ace450a7cdb741e290a1fc29f9062a0cbc1de3082aae0788d499cb400ace040a7c9c0abe01ea80a7901e280a1f829f80629ccb81f606c192f0a2c81dfa0a2b214e50ac1078941de15e5077d429e7 (cond (Nat.blt j 40) 0x1067842801a320a3f8292c06f066dc19f00f60a4c819f3061ec8842063b0906ab828ec063c49cc1bac0090ad8419f20a6841fc1a310a964180428fc0a9d819250a4a81a290aba41fac07da14dd8428106ea41ba70a3b418ee854961b04eb12f02950420106abee17992c1fe64109040063901aa60a4b818e9073c81ba4067f43f8007706606c84272b240076065061e0292c061f1fc828f40a4881f7407ac01eaa069b01cf0070c01bba0a8b86f4a8021a3067cc19fb0a9880075064061dc29350ac801df51ef0aba01ced077ac50a6bc19ad068a5bbc18ea1e01ae974cb2b0419e30a8d990b2c6c1fb64219050ac1aa8001c418018730a49c1c2b073ac18777ed089dc19f6066a019e17710a8f43dc18e6063881ce51a106ddc4c81b7d1aa066b01db5002a621bb074f02864062a81b70001af90a3ec1bdded44d0081a210669c71a20a894300f0a8e81b828fa06be1349d061c029240a3b08182a260a8901c70070a01ee007ad3b6a58a4107fb43faea20117f2731fa0768b29d4ca410da7508040581a587e50a39c1ffb0e307fd419a01e017c0a3ec18b000da96504eb43dd7d58002b7f0670a3cc1af12c0194c8c107bd86cc1efc54ec818680a3f0186c7b67e20a39019be065e819e318307fe03801cba1f80da75480400a7f150d886c106ff46cc1fe384a963a041d26002ba00a5f4197c 0x10a7b819ec069a1cb87fc1a27069e81a23077d81dfe1b70a9073f02a7a537420a0419fe0f606bd5be41af906bc428ff0a5a54d01928074b45d12982d82a7b01c0a5b02ae9284f029300aaa81e604b067820293e0b20a10c1ae0068f5fe9bc1bc420a2984e0007e941bbd06eec1922067d4f077f47ec6d01a2101a0a5b02b2d00ca863042b2214292d0aa9c19360a4ac293b0abe818fb07de55981bb1108893bf723f9ac107ec01f745429b0081eec0029390a5cc29a5073dcc1ef4600a9fc19fd00206ee029620c1bb4069c800a5f42bad0adb459019ec077cc1cff0a0ec00a58018fb064bc1ef807ee82a62075e028340a9f019fa0130a5ec2bab0adac29270aa8419300a4942a41a3b1820abd018f50a0cc1f735600a9841df107be45893a41bb50a4fc192e07bdc00a8068e82bf61440af9d20a5e82baa0ada8293406ad81a330a5a02b330c4b85b04a05ec196c064dc1a6e0a9801df0070a01ef007bd05861771d2817b90018f60a1e828a6063dc19e706ec800a48c2a7d078cd28d9ac2a77064f828630a0bc6a06c400a4068d87073382b68063ac293e0a58029760a4882a7c064ac296a0a5f08841cee073e050a9d87b828780a1d802950d0106e941ba706eb402a10d016e11e46e04357ea0a3c818ee068a418b80a5a829d04201073b41a6706ea41fe70a4dd3840282b620a5c87f41cf4))) (cond (Nat.blt j 44) (cond (Nat.blt j 42) 0x106976b0a4c46981cd1f81afb6ab56606cac3a00381f380a9f03908f830aad81a330064217043079ec1e7d06b8c196a772065cc5a41b21462002301e7a079f01ff60e223c0699c28b622d461071e01a762281f406ab41ae206c801969065c9dc402c1e7907fd42afa0e10b01b40c1a66076bc2c3322c06a9c4d81b6ba85b64b0418e60029ab0aadc19660a6a4907ccc2a77079dc2b200aac42aab068b07d07c81d33155d8dc1db87c07d47c41934983b62b041a2706f906b819f9507dc1b34078883f6a0e01ec97219047b00141f2f0abf02aad068a07c01d2f0aa8c29f50a9cc1e710bb0aa0799c20add429bf1ed063841ab506d944ec197f073841cb50609418241a8062d94f01be51a43fc0040abec2aac0689c7bc2bbc2f907cb81d2e0aa9829a60aac829f40a9c82af30ba0a90688c19fb401b70060daa0ed8ac11a9065f4212a13c002e029c1834081f2c0a9c04c81eee1ff07ed8b881901a350029630a4d4184d101fb507bc41eeb06ab4192306b94296d074c41c7106fec2a6f1fe2e1086a81be3069f41928076941a270aaa400a4d0306ab020a2a84f000a585f2c2933081ee906aac192106b8c296b06fe47f01eef071bc2a6d2bf0aa0a9ec1fb30b522f069a48801a2406306446e06bac078a0a5b82aeb0a5c02b760a4c82aac079892c829600b422e0afb19e8c0acc42b2713e183 (cond (Nat.blt j 43) 0x1eb95219041da207a9818a900198206ac830abb41e7f0b1f41fa9069941ae007ecc06018d00a8a818b007b995a804cf6d7a899028bd066bdf89bd4044184181f063713060f81f36070b01f2e0a8a1aec5f007d806149606606bf05f4193b0698c006451168f54194c5c6069d89a42a6a2aa0ff170062b02a2c0b0da0e590a810abec1e2106be9ecd68402d944410a1b828640c2a6afb97549041aad72c0080a8a029260a491c8c1aad72e7bb0162cf7d5069c49902a655e2064b81b6707ecc1a766f90b2dc2af10abb419696b606af41f6f07badd5258ac1749652a042a656fc079e429fdeb652190400c800fdcb50400819ac0050abf00156065d0018456d00d06dd40341ba000d07aa40302ba700c06e9c02c2ba900d26700c26000d26000d0a7f80308bc02c29fe00a0a7fc0242a200080a88401c2a220060a9940142a760040b08400c2c220020b08c00ec266582b2d07a90c2c2abe068ec1a39241961101aaf0fe9758041b3d5a21fc06ccc1fb5068d9d942aad224ec974290404c80aaec61fb2730aca81a361fc07cf42aa10e9263068e0723f6b30aad49065e45bc4e41a7b72606d8c2ae1edb6429042068ec2baa06dc85ad10070e7261182ab9068d9107cec2a7f0aca01a341fa16d069e41b6116110193c7612200740aaa41d85065dc4dc8ec02d9094100b6215042aad07fe41e27 0x418e80ed9748041de000cb4ed818b0a7dc65a04007806e07407b0a60760a007206ed4196f1f20ac9c7ac880029d4c0116f071f819ddcc2b3683a542a05dcc3f9ffc7c81ba50eda53804286ca5dc64a043ec0076281c02841b41ee8063a02c720ace1e0ac88798be819253790aa984f420aaa018c6a42b320a1a83ec3e81ba2525001bc907207806c06a07b9c18e70b1c5d0aa944f06a82590c20127a2e4547643a0552590e8173b0065431041d2d07adc2c653b00748c1a280b2a82aef0abec23bd06fe50dc1f23467061cc00670650a8e8e98e9c29b23a90dc6538041c7706dedee018714aa001d01a4206807b802bb506e901ebe07cd01969061dc187b062c0006306706a7d7e81966142b2f081f330a1a542e2068bc29370a4d41e310a8fc9f01aeb071a5fc9d9400620660697840acb819fb401e345f9065949cc1da60a9d926ed06bd0a0a9f82964069d8287cec9651905fc037259201001a9f06306d0696d7d8196227006decb07cbc1fa34028290719c70a9ec40abf41eafec975290418b1076a82a26066efae5d4a417ec0019c1a9c060066617cc193f201fa007cb0d102a78076a81b780a0981c64242c6207bf0ec8286226d541a3b0a8c01bf00ab920ea54a81ec952090433ac7e9001901b9c541881b750a08c1c67064dd2a95f01fff46d0018828320769ae5f996c10a89429ff)) (cond (Nat.blt j 45) 0x1078a41e2b069f41e7f7b32ea7a8003802dc2c429ae0a9f9bdcba8b9dab5cca546c1739652a041e2a1029fa002a82c03882dc2d02b82f01bf1066ac8b82c2006fac1cbb5ff0a3b5eb5ebc1a790789428ab2300800e10b006a0bb1fd1e90029ad0a6a42a7f3f53ec0759c2b33069b000ab0ac0ae0b10bf0a80b40680ad8019c03b2a10107c9418f90b1ec1df30dc84380419240b2b88882b7407a748dd90eca538047069ac5e01d7b075fc1da3072ac1cb10ad8c2b670ec8308045e180084302041e7597542190419720ab802a78070e01df2543610b041a42a71066ea54ad86c1002942a02902d82882b371fb588c01efd063f42ca70adb41cc2bf406efc1be5065fd10b1fc2abd077bcfcc50a1fc1f3d1c1c3307294fdc4282067f81ded063d01ef13ec3e1067070d400aa975cb2b041c390acf4efc018183f4e3077a8ac800a40aa07a0ac07c07e1fe06f9c2b331f722c220062a5c988b5388f94ad0ac41eb7077a41dfd0789418f02220a7a428b3775543b10b0400a207e07f07c0b007bdc18f70ad9c2ca106d40b0aadc2c7906efc19790acc47d48a82bec0a1e41f37722070b4fc4029949411030eda73805df4d801c313630a1d4007907c07bd018f40b1f81f34070a8fb8bb4322200283f39da81ee70a9acedc00730770a00acb07c02b261ff0a1d01bac53c102b3407b9a5d76cac1 (cond (Nat.blt j 46) 0x17c00f60fa0f10ea38398d0a70f80fe071bc1b7b102bb5377081af906bf41f333f32b906ab49b1fb5e072842b250a39400f60f034394c0e70f70f50fd0ea0a60e9202cb23e80a5a01da20ae801e723f22b806ab028fe063d09ac1c327ec771a75cb2b04f909e02d2a0ae942b6f064ec2b7b064f49f0f942a330ad3e6003cc3d43d83b8b0e3282903883ec39480ed1c39c1abe06de01c6c069fd5c41eb80a6e829b80096215041e6f3ef2b506aa538c025944410a3e818f00ac83b6a546410a79429e10a6f41af70aac429790adb41e392687bb065f10c419a23e2a65cb1b042a2e0030e5064f40083b41c6200206ef400c1f01ffe0020b3f001c20038c2f02d41e43c02dc3882fc3a90dc51aa06db41ab3064dc197406ce02ba707ab429af0a6b41cbf4b90abdc29bd0aabc1aef063bff6d9464100965250428f1078bc8f828b706ece5972c6c177a001d42ec2f82e0207e8c1bb5064cc1b340ae8c1ea91bb1bd06b9c28f7079ac00b50eb0b20ba0740e70e60e00bc0bd0b70e30adb08c02c290b09c1f32073066e44072b81cb4073abfb25924107ddc1d7b063842af10638cca8bb1ee49807e763b25e8173d002d02e83a02f438c1c42b6922d32d2819a506df820668018e7066c418e806f9400b10b30e00b907a9028ee0b0941bf0182aee0a6d029ac0aa9802d944c10a39c24f6062f428af 0x401423c4dc1ac3111840182b610050b488014cdc01840da950804018c0c1d401819111b30051231018ae00518025940810060b9151c80183e419260060c1f2300570fe00142b290050b4f80143d8282f0040f50a5d00104901f3d0030aea800d6076a400950a5f004c3f540f01c28bf181aff3ef0a5bc1da90ae9c1ead0a4bc21f50aeec00fb0ac483f130f60ed403d03bcf3860a2f8506bf8fb8296e076a02ba63f8063e81e780a4901ab20ac802cb6779071d070669cfeddc5ef92dc2f418c01d509817267bb068ac2b690aca42bab0720a2fee55042410a8e0faa9b2552810b1436003ec3c83acf0e7382a03e41f340a43f42ba06ab82b2626d))))))

theorem ok_u4 : empty_u4 (outer_u4 blk_u4 47 700 48 0 start_u4).last = true := by decide +kernel

end CC8
private theorem h_3 : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute_u4 (g := h) ?_ CC8.blk_u4 47 700 48 CC8.ok_u4
  apply CC8.premise_sat_u4 (g := h) hp
  · intro r hr
    have v18 : CC8.value_u4 h 18 = h 0 1 2 := CC8.value_turn_u4 h 0 1 2
    have v564 : CC8.value_u4 h 564 = h 2 3 4 := CC8.value_turn_u4 h 2 3 4
    have v1383 : CC8.value_u4 h 1383 = h 5 6 7 := CC8.value_turn_u4 h 5 6 7
    have v1400 : CC8.value_u4 h 1400 = h 5 7 8 := CC8.value_turn_u4 h 5 7 8
    have v1656 : CC8.value_u4 h 1656 = h 6 7 8 := CC8.value_turn_u4 h 6 7 8
    have v1691 : CC8.value_u4 h 1691 = h 6 9 11 := CC8.value_turn_u4 h 6 9 11
    have v1724 : CC8.value_u4 h 1724 = h 6 11 12 := CC8.value_turn_u4 h 6 11 12
    have v1929 : CC8.value_u4 h 1929 = h 7 8 9 := CC8.value_turn_u4 h 7 8 9
    have v2202 : CC8.value_u4 h 2202 = h 8 9 10 := CC8.value_turn_u4 h 8 9 10
    have v2476 : CC8.value_u4 h 2476 = h 9 10 12 := CC8.value_turn_u4 h 9 10 12
    have v2492 : CC8.value_u4 h 2492 = h 9 11 12 := CC8.value_turn_u4 h 9 11 12
    have v2748 : CC8.value_u4 h 2748 = h 10 11 12 := CC8.value_turn_u4 h 10 11 12
    have v3294 : CC8.value_u4 h 3294 = h 12 13 14 := CC8.value_turn_u4 h 12 13 14
    simp only [CC8.pins_u4, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · revert h678
      simp only [CC8.Sat_u4, CC8.Holds_u4, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1656]
      cases h 6 7 8 <;> decide
    · revert h789
      simp only [CC8.Sat_u4, CC8.Holds_u4, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1929]
      cases h 7 8 9 <;> decide
    · revert hl
      simp only [CC8.Sat_u4, CC8.Holds_u4, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1383]
      cases h 5 6 7 <;> decide
    · revert hr
      simp only [CC8.Sat_u4, CC8.Holds_u4, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2202]
      cases h 8 9 10 <;> decide
    · revert c0
      simp only [CC8.Sat_u4, CC8.Holds_u4, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294, v2748]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert c1
      simp only [CC8.Sat_u4, CC8.Holds_u4, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
    · revert c2
      simp only [CC8.Sat_u4, CC8.Holds_u4, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1691]
      cases h 6 9 11 <;> decide
    · revert c3
      simp only [CC8.Sat_u4, CC8.Holds_u4, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2492, v564]
      cases h 9 11 12 <;> cases h 2 3 4 <;> decide
    · revert c4
      simp only [CC8.Sat_u4, CC8.Holds_u4, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2492]
      cases h 9 11 12 <;> decide
    · revert c5
      simp only [CC8.Sat_u4, CC8.Holds_u4, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1724]
      cases h 6 11 12 <;> cases h 5 7 8 <;> decide
    · revert c5
      simp only [CC8.Sat_u4, CC8.Holds_u4, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400]
      cases h 6 11 12 <;> cases h 5 7 8 <;> decide
    · revert c6
      simp only [CC8.Sat_u4, CC8.Holds_u4, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18, v2476]
      cases h 0 1 2 <;> cases h 9 10 12 <;> decide
    · revert c7
      simp only [CC8.Sat_u4, CC8.Holds_u4, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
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

-- Step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H4.R1.H2.R1.H1.R1.H3: part 3 of the decision list in reduction Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H4.R1.H2.R1.H1.R1
-- Credit: @ajghergich
-- Written by the Grok math desk (grok-bot). The CC8 resolution checker below is copied
-- unchanged from the merged proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H4.R1.H1.lean
-- (by fastnormal1); only the pins_u6, the certificate stream and the final theorem are new,
-- and KEY_u6, the offset of the clause store's keys, is 4096 (above this certificate's
-- clause count) instead of 262144, so each store lookup walks fewer trie levels.

/-!
# A packet case by compact linear resolution

We assume a packet table on sixteen labels with the fixed values listed in `pins_u6`,
and that the table has no cup-cap witness. These assumptions give a set of clauses
over the variables `turn_u6 a b c` (the value_u6 `h a b c`): the packet stripes, no positive
five-chain, no negative six-chain, no (4,4) witness, no (3,5) witness, and the pins_u6.

Every clause is named by a 28-bit code and rebuilt by `premise_u6`; `premise_sat_u6` proves
it once for all codes. Clauses are pairs of bit masks. The certificate is a stream of
references: each derived clause is the linear resolvent of the clauses it names, and is
computed by the kernel, not stored. Derived clauses live in a binary trie. The last
derived clause must be empty_u6.
-/

namespace CC8

abbrev Lit_u6 := Nat × Bool
abbrev Clause_u6 := List Lit_u6

def flip_u6 (l : Lit_u6) : Lit_u6 := (l.1, !l.2)
def Holds_u6 (v : Nat → Bool) (l : Lit_u6) : Prop := v l.1 = l.2
def Sat_u6 (v : Nat → Bool) (c : Clause_u6) : Prop := ∃ l ∈ c, Holds_u6 v l

abbrev P_u6 := Fin 16
abbrev Table_u6 := P_u6 → P_u6 → P_u6 → Bool

def turn_u6 (a b c : P_u6) : Nat := 256*a.val + 16*b.val + c.val
def digit_u6 (n : Nat) : P_u6 := ⟨n%16, Nat.mod_lt _ (by decide)⟩
def value_u6 (g : Table_u6) (n : Nat) : Bool := g (digit_u6 (n/256)) (digit_u6 (n/16)) (digit_u6 n)
def lt_u6 (x y : P_u6) : Bool := Nat.blt x.val y.val

theorem lt_sound_u6 {x y : P_u6} (h : lt_u6 x y = true) : x < y :=
  @Nat.le_of_ble_eq_true (x.val + 1) y.val h

theorem value_turn_u6 (g : Table_u6) (a b c : P_u6) : value_u6 g (turn_u6 a b c) = g a b c := by
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  unfold value_u6 turn_u6
  congr 1 <;> apply Fin.ext <;> simp only [digit_u6] <;> omega

def stripe_u6 (x y z : Nat) : List Clause_u6 :=
  [[(x,false),(y,true),(z,false)],[(x,true),(y,false),(z,true)]]

def quads_u6 (a b c d : P_u6) : List Clause_u6 :=
  let x := turn_u6 a b c; let y := turn_u6 a b d; let z := turn_u6 a c d; let w := turn_u6 b c d
  stripe_u6 x y z ++ stripe_u6 x y w ++ stripe_u6 x z w ++ stripe_u6 y z w

def trueRow_u6 : Clause_u6 := [(0,true),(0,false)]

def pins_u6 : List Clause_u6 :=
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,true)],[(1724,true)],[(1400,true)],[(18,false),(2476,false)],[(18,false)],[(1726,true)]]

def premise_u6 (code : Nat) : Clause_u6 :=
  let tag := code % 16
  let a := digit_u6 (code >>> 4)
  let b := digit_u6 (code >>> 8)
  let c := digit_u6 (code >>> 12)
  let d := digit_u6 (code >>> 16)
  let e := digit_u6 (code >>> 20)
  let f := digit_u6 (code >>> 24)
  if Nat.beq tag 15 then pins_u6[code/16]?.getD trueRow_u6
  else if Nat.blt tag 8 then
    (if lt_u6 a b && (lt_u6 b c && lt_u6 c d) then (quads_u6 a b c d)[tag]?.getD trueRow_u6 else trueRow_u6)
  else if Nat.beq tag 8 then
    (if lt_u6 a b && (lt_u6 b c && (lt_u6 c d && lt_u6 d e)) then
      [(turn_u6 a b c,false),(turn_u6 b c d,false),(turn_u6 c d e,false)] else trueRow_u6)
  else if Nat.beq tag 9 then
    (if lt_u6 a b && (lt_u6 b c && (lt_u6 c d && (lt_u6 d e && lt_u6 e f))) then
      [(turn_u6 a b c,true),(turn_u6 b c d,true),(turn_u6 c d e,true),(turn_u6 d e f,true)] else trueRow_u6)
  else if Nat.beq tag 10 then
    (if lt_u6 a b && (lt_u6 b c && (lt_u6 c d && (lt_u6 a e && (lt_u6 e f && lt_u6 f d)))) then
      [(turn_u6 a b c,false),(turn_u6 b c d,false),(turn_u6 a e f,true),(turn_u6 e f d,true)] else trueRow_u6)
  else if Nat.beq tag 11 then
    (if lt_u6 a b && (lt_u6 b c && (lt_u6 a d && (lt_u6 d e && (lt_u6 e f && lt_u6 f c)))) then
      [(turn_u6 a b c,false),(turn_u6 a d e,true),(turn_u6 d e f,true),(turn_u6 e f c,true)] else trueRow_u6)
  else trueRow_u6

theorem trueRow_sat_u6 (v) : Sat_u6 v trueRow_u6 := by
  cases h : v 0 <;> simp_all [Sat_u6, Holds_u6, trueRow_u6]

theorem read_sat_u6 {v} {db : List Clause_u6} (hm : ∀ c ∈ db, Sat_u6 v c) (i : Nat) :
    Sat_u6 v (db[i]?.getD trueRow_u6) := by
  cases h : db[i]? with
  | none => exact trueRow_sat_u6 v
  | some c => exact hm c (List.mem_of_getElem? h)

def Packet_u6 (g : Table_u6) : Prop := ∀ a b c d : P_u6, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)

theorem quads_sat_u6 {g : Table_u6} (hp : Packet_u6 g) {a b c d : P_u6} (ab : a < b) (bc : b < c)
    (cd : c < d) : ∀ r ∈ quads_u6 a b c d, Sat_u6 (value_u6 g) r := by
  have pa := hp a b c d ab bc cd
  intro r h
  simp only [quads_u6, stripe_u6, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at h
  revert pa
  rcases h with h|h|h|h|h|h|h|h <;> subst r <;>
    simp only [Sat_u6, Holds_u6, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left, value_turn_u6] <;>
    cases g a b c <;> cases g a b d <;> cases g a c d <;> cases g b c d <;> first | decide | simp

theorem clause_of_u6 {v : Nat → Bool} {c : Clause_u6} (h : (∀ l ∈ c, v l.1 = !l.2) → False) :
    Sat_u6 v c := by
  refine Classical.byContradiction fun hn => h ?_
  intro l hl
  obtain ⟨i, t⟩ := l
  have hne : v i ≠ t := fun e => hn ⟨(i, t), hl, e⟩
  cases hv : v i <;> cases t <;> first | rfl | exact absurd hv hne

theorem premise_sat_u6 {g : Table_u6} (hp : Packet_u6 g) (hg : ∀ r ∈ pins_u6, Sat_u6 (value_u6 g) r)
    (n5 : ∀ a b c d e : P_u6, a < b → b < c → c < d → d < e →
      ¬ (g a b c = true ∧ g b c d = true ∧ g c d e = true))
    (n6 : ∀ a b c d e f : P_u6, a < b → b < c → c < d → d < e → e < f →
      ¬ (g a b c = false ∧ g b c d = false ∧ g c d e = false ∧ g d e f = false))
    (n44 : ∀ a b x y u v : P_u6, a < x → x < y → y < b → a < u → u < v → v < b →
      ¬ (g a x y = true ∧ g x y b = true ∧ g a u v = false ∧ g u v b = false))
    (n35 : ∀ a b x u v w : P_u6, a < x → x < b → a < u → u < v → v < w → w < b →
      ¬ (g a x b = true ∧ g a u v = false ∧ g u v w = false ∧ g v w b = false))
    (code : Nat) : Sat_u6 (value_u6 g) (premise_u6 code) := by
  unfold premise_u6
  dsimp only
  split
  · exact read_sat_u6 hg _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      exact read_sat_u6 (quads_sat_u6 hp (lt_sound_u6 h.1) (lt_sound_u6 h.2.1) (lt_sound_u6 h.2.2)) _
    next => exact trueRow_sat_u6 _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      apply clause_of_u6; intro hc; apply n5 _ _ _ _ _ (lt_sound_u6 h1) (lt_sound_u6 h2) (lt_sound_u6 h3) (lt_sound_u6 h4)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn_u6, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat_u6 _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      apply clause_of_u6; intro hc; apply n6 _ _ _ _ _ _ (lt_sound_u6 h1) (lt_sound_u6 h2) (lt_sound_u6 h3) (lt_sound_u6 h4) (lt_sound_u6 h5)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn_u6, Bool.not_true] at hc
      exact hc
    next => exact trueRow_sat_u6 _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      apply clause_of_u6; intro hc; apply n44 _ _ _ _ _ _ (lt_sound_u6 h1) (lt_sound_u6 h2) (lt_sound_u6 h3) (lt_sound_u6 h4) (lt_sound_u6 h5) (lt_sound_u6 h6)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn_u6, Bool.not_true, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat_u6 _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      apply clause_of_u6; intro hc; apply n35 _ _ _ _ _ _ (lt_sound_u6 h1) (lt_sound_u6 h2) (lt_sound_u6 h3) (lt_sound_u6 h4) (lt_sound_u6 h5) (lt_sound_u6 h6)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn_u6, Bool.not_true, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat_u6 _
  exact trueRow_sat_u6 _

/-! ## Clauses as bit masks -/

/-- A clause: bit `i` of `p` is the literal `value_u6 i`, bit `i` of `q` is its negation. -/
structure Cl_u6 where
  p : Nat
  q : Nat

def CSat_u6 (g : Table_u6) (c : Cl_u6) : Prop :=
  ∃ i, (c.p.testBit i = true ∧ value_u6 g i = true) ∨ (c.q.testBit i = true ∧ value_u6 g i = false)

def taut_u6 : Cl_u6 := ⟨1, 1⟩

theorem taut_sat_u6 (g : Table_u6) : CSat_u6 g taut_u6 := by
  cases h : value_u6 g 0
  · exact ⟨0, Or.inr ⟨by decide, h⟩⟩
  · exact ⟨0, Or.inl ⟨by decide, h⟩⟩

theorem tb_or_u6 (x y i : Nat) : (Nat.lor x y).testBit i = (x.testBit i || y.testBit i) :=
  Nat.testBit_or x y i

theorem tb_and_u6 (x y i : Nat) : (Nat.land x y).testBit i = (x.testBit i && y.testBit i) :=
  Nat.testBit_and x y i

theorem tb_one_u6 (u i : Nat) : (Nat.shiftLeft 1 u).testBit i = decide (u = i) := by
  show (1 <<< u).testBit i = _
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

def addLit_u6 (c : Cl_u6) (l : Lit_u6) : Cl_u6 :=
  cond l.2 ⟨Nat.lor c.p (Nat.shiftLeft 1 l.1), c.q⟩ ⟨c.p, Nat.lor c.q (Nat.shiftLeft 1 l.1)⟩

def ofClause_u6 : Clause_u6 → Cl_u6
  | [] => ⟨0, 0⟩
  | l :: ls => addLit_u6 (ofClause_u6 ls) l

theorem addLit_mono_u6 {g : Table_u6} {c : Cl_u6} (l : Lit_u6) (h : CSat_u6 g c) : CSat_u6 g (addLit_u6 c l) := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨x, t⟩ := l
  refine ⟨i, ?_⟩
  cases t
  · show ((c.p).testBit i = true ∧ _) ∨ ((Nat.lor c.q (Nat.shiftLeft 1 x)).testBit i = true ∧ _)
    rw [tb_or_u6]
    rcases hi with h | h
    · exact Or.inl h
    · exact Or.inr ⟨by rw [h.1]; rfl, h.2⟩
  · show ((Nat.lor c.p (Nat.shiftLeft 1 x)).testBit i = true ∧ _) ∨ ((c.q).testBit i = true ∧ _)
    rw [tb_or_u6]
    rcases hi with h | h
    · exact Or.inl ⟨by rw [h.1]; rfl, h.2⟩
    · exact Or.inr h

theorem addLit_hit_u6 {g : Table_u6} (c : Cl_u6) (l : Lit_u6) (h : Holds_u6 (value_u6 g) l) : CSat_u6 g (addLit_u6 c l) := by
  obtain ⟨x, t⟩ := l
  refine ⟨x, ?_⟩
  unfold Holds_u6 at h
  cases t
  · show ((c.p).testBit x = true ∧ _) ∨ ((Nat.lor c.q (Nat.shiftLeft 1 x)).testBit x = true ∧ _)
    rw [tb_or_u6, tb_one_u6]
    exact Or.inr ⟨by simp, h⟩
  · show ((Nat.lor c.p (Nat.shiftLeft 1 x)).testBit x = true ∧ _) ∨ ((c.q).testBit x = true ∧ _)
    rw [tb_or_u6, tb_one_u6]
    exact Or.inl ⟨by simp, h⟩

theorem ofClause_sat_u6 {g : Table_u6} : ∀ (cl : Clause_u6), Sat_u6 (value_u6 g) cl → CSat_u6 g (ofClause_u6 cl) := by
  intro cl
  induction cl with
  | nil => intro h; obtain ⟨_, hl, _⟩ := h; exact absurd hl List.not_mem_nil
  | cons l ls ih =>
    intro h
    obtain ⟨x, hx, hv⟩ := h
    show CSat_u6 g (addLit_u6 (ofClause_u6 ls) l)
    rcases List.mem_cons.mp hx with e | hx'
    · subst e; exact addLit_hit_u6 _ _ hv
    · exact addLit_mono_u6 l (ih ⟨x, hx', hv⟩)

/-! ## Resolution on masks -/

theorem pow2_of_and_pred_u6 : ∀ R : Nat, R ≠ 0 → R &&& (R - 1) = 0 → ∃ u, R = 2 ^ u := by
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
def low_u6 (c : Nat) : Nat := Nat.xor c (Nat.land c (Nat.sub c 1))
/-- `x` is a power of two inside `c` -/
def single_u6 (c x : Nat) : Bool :=
  Nat.beq (Nat.land x (Nat.sub x 1)) 0 && (!Nat.beq x 0 && Nat.beq (Nat.land c x) x)
/-- `a` without the bits of `x` -/
def drop_u6 (a x : Nat) : Nat := Nat.xor a (Nat.land a x)

theorem tb_drop_u6 (a x i : Nat) : (drop_u6 a x).testBit i = (a.testBit i && !x.testBit i) := by
  show (a ^^^ (a &&& x)).testBit i = _
  simp only [Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases x.testBit i <;> rfl

theorem single_bit_u6 {c x : Nat} (h : single_u6 c x = true) : ∃ u, x = 2 ^ u ∧ c.testBit u = true := by
  unfold single_u6 at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hx0 : x ≠ 0 := fun e => by rw [e] at h2; exact absurd h2 (by decide)
  obtain ⟨u, hu⟩ := pow2_of_and_pred_u6 x hx0 (Nat.eq_of_beq_eq_true h1)
  refine ⟨u, hu, ?_⟩
  have h3' : Nat.land c x = x := Nat.eq_of_beq_eq_true h3
  have := congrArg (fun y => y.testBit u) h3'
  simp only [tb_and_u6, hu, Nat.testBit_two_pow_self, Bool.and_true] at this
  exact this

/-- resolve_u6 on a variable that is positive in the first clause and negative in the second -/
theorem resolve_core_u6 {g : Table_u6} {ap aq bp bq u : Nat} (_hau : ap.testBit u = true)
    (_hbu : bq.testBit u = true) (ha : CSat_u6 g ⟨ap, aq⟩) (hb : CSat_u6 g ⟨bp, bq⟩) :
    CSat_u6 g ⟨Nat.lor (drop_u6 ap (2 ^ u)) bp, Nat.lor aq (drop_u6 bq (2 ^ u))⟩ := by
  cases hv : value_u6 g u
  · obtain ⟨i, h | h⟩ := ha
    · have hi : u ≠ i := fun e => by subst e; rw [hv] at h; exact Bool.false_ne_true h.2
      refine ⟨i, Or.inl ⟨?_, h.2⟩⟩
      show (Nat.lor (drop_u6 ap (2 ^ u)) bp).testBit i = true
      rw [tb_or_u6, tb_drop_u6, Nat.testBit_two_pow, h.1]; simp [hi]
    · refine ⟨i, Or.inr ⟨?_, h.2⟩⟩
      show (Nat.lor aq (drop_u6 bq (2 ^ u))).testBit i = true
      rw [tb_or_u6, h.1]; rfl
  · obtain ⟨i, h | h⟩ := hb
    · refine ⟨i, Or.inl ⟨?_, h.2⟩⟩
      show (Nat.lor (drop_u6 ap (2 ^ u)) bp).testBit i = true
      rw [tb_or_u6, h.1, Bool.or_true]
    · have hi : u ≠ i := fun e => by subst e; rw [hv] at h; exact Bool.false_ne_true h.2.symm
      refine ⟨i, Or.inr ⟨?_, h.2⟩⟩
      show (Nat.lor aq (drop_u6 bq (2 ^ u))).testBit i = true
      rw [tb_or_u6, tb_drop_u6, Nat.testBit_two_pow, h.1]; simp [hi]

/-- Linear resolution step: the first clash, positive in `a` first. No clash keeps `a`. -/
-- The first test reads all four masks, so the kernel evaluates them here and no chain of
-- unevaluated clauses builds up.
def resolve_u6 (a b : Cl_u6) : Cl_u6 :=
  let c1 := Nat.land a.p b.q
  let c2 := Nat.land a.q b.p
  cond (Nat.beq (Nat.lor c1 c2) 0) a
    (cond (Nat.beq c1 0)
      (let x := low_u6 c2
       cond (single_u6 c2 x) ⟨Nat.lor (drop_u6 b.p x) a.p, Nat.lor b.q (drop_u6 a.q x)⟩ taut_u6)
      (let x := low_u6 c1
       cond (single_u6 c1 x) ⟨Nat.lor (drop_u6 a.p x) b.p, Nat.lor a.q (drop_u6 b.q x)⟩ taut_u6))

theorem resolve_sound_u6 {g : Table_u6} {a b : Cl_u6} (ha : CSat_u6 g a) (hb : CSat_u6 g b) :
    CSat_u6 g (resolve_u6 a b) := by
  obtain ⟨ap, aq⟩ := a
  obtain ⟨bp, bq⟩ := b
  unfold resolve_u6
  dsimp only
  cases Nat.beq (Nat.lor (Nat.land ap bq) (Nat.land aq bp)) 0
  case true => exact ha
  cases Nat.beq (Nat.land ap bq) 0
  · cases hs : single_u6 (Nat.land ap bq) (low_u6 (Nat.land ap bq))
    · exact taut_sat_u6 g
    · obtain ⟨u, hu, hcu⟩ := single_bit_u6 hs
      show CSat_u6 g ⟨Nat.lor (drop_u6 ap (low_u6 (Nat.land ap bq))) bp, Nat.lor aq (drop_u6 bq (low_u6 (Nat.land ap bq)))⟩
      rw [hu]
      rw [tb_and_u6] at hcu
      simp only [Bool.and_eq_true] at hcu
      exact resolve_core_u6 hcu.1 hcu.2 ha hb
  · cases hs : single_u6 (Nat.land aq bp) (low_u6 (Nat.land aq bp))
    · exact taut_sat_u6 g
    · obtain ⟨u, hu, hcu⟩ := single_bit_u6 hs
      show CSat_u6 g ⟨Nat.lor (drop_u6 bp (low_u6 (Nat.land aq bp))) ap, Nat.lor bq (drop_u6 aq (low_u6 (Nat.land aq bp)))⟩
      rw [hu]
      rw [tb_and_u6] at hcu
      simp only [Bool.and_eq_true] at hcu
      exact resolve_core_u6 hcu.2 hcu.1 hb ha

/-! ## The clause database: a binary trie keyed by `index + 2 ^ D` -/

inductive DB_u6 where
  | e : DB_u6
  | n : Cl_u6 → DB_u6 → DB_u6 → DB_u6

def DB_u6.get : DB_u6 → Nat → Cl_u6
  | .e, _ => taut_u6
  | .n v l r, k => cond (Nat.beq k 1) v
      (cond (Nat.beq (Nat.land k 1) 0) (DB_u6.get l (Nat.shiftRight k 1)) (DB_u6.get r (Nat.shiftRight k 1)))

/-- A node whose new left (right) child is evaluated before the node is built: the trie never
holds a chain of pending updates. -/
def DB_u6.nl (v : Cl_u6) (l r : DB_u6) : DB_u6 :=
  match l with
  | .e => .n v .e r
  | .n a b c => .n v (.n a b c) r

def DB_u6.nr (v : Cl_u6) (l r : DB_u6) : DB_u6 :=
  match r with
  | .e => .n v l .e
  | .n a b c => .n v l (.n a b c)

def DB_u6.set : Nat → DB_u6 → Nat → Cl_u6 → DB_u6
  | 0, t, _, _ => t
  | f + 1, .e, k, x => cond (Nat.beq k 1) (.n x .e .e)
      (cond (Nat.beq (Nat.land k 1) 0) (DB_u6.nl taut_u6 (DB_u6.set f .e (Nat.shiftRight k 1) x) .e)
        (DB_u6.nr taut_u6 .e (DB_u6.set f .e (Nat.shiftRight k 1) x)))
  | f + 1, .n v l r, k, x => cond (Nat.beq k 1) (.n x l r)
      (cond (Nat.beq (Nat.land k 1) 0) (DB_u6.nl v (DB_u6.set f l (Nat.shiftRight k 1) x) r)
        (DB_u6.nr v l (DB_u6.set f r (Nat.shiftRight k 1) x)))

def Good_u6 (g : Table_u6) : DB_u6 → Prop
  | .e => True
  | .n v l r => CSat_u6 g v ∧ Good_u6 g l ∧ Good_u6 g r

theorem get_sat_u6 {g : Table_u6} : ∀ (t : DB_u6) (k : Nat), Good_u6 g t → CSat_u6 g (t.get k)
  | .e, _, _ => taut_sat_u6 g
  | .n v l r, k, h => by
    have h' : CSat_u6 g v ∧ Good_u6 g l ∧ Good_u6 g r := h
    unfold DB_u6.get
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact get_sat_u6 r _ h'.2.2
      · exact get_sat_u6 l _ h'.2.1
    · exact h'.1

theorem nl_good_u6 {g : Table_u6} {v : Cl_u6} {l r : DB_u6} (hv : CSat_u6 g v) (hl : Good_u6 g l) (hr : Good_u6 g r) :
    Good_u6 g (DB_u6.nl v l r) := by
  cases l with
  | e => exact ⟨hv, trivial, hr⟩
  | n a b c => exact ⟨hv, hl, hr⟩

theorem nr_good_u6 {g : Table_u6} {v : Cl_u6} {l r : DB_u6} (hv : CSat_u6 g v) (hl : Good_u6 g l) (hr : Good_u6 g r) :
    Good_u6 g (DB_u6.nr v l r) := by
  cases r with
  | e => exact ⟨hv, hl, trivial⟩
  | n a b c => exact ⟨hv, hl, hr⟩

theorem set_good_u6 {g : Table_u6} {x : Cl_u6} (hx : CSat_u6 g x) :
    ∀ (f : Nat) (t : DB_u6) (k : Nat), Good_u6 g t → Good_u6 g (DB_u6.set f t k x)
  | 0, t, _, ht => ht
  | f + 1, .e, k, _ => by
    unfold DB_u6.set
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact nr_good_u6 (taut_sat_u6 g) trivial (set_good_u6 hx f .e _ trivial)
      · exact nl_good_u6 (taut_sat_u6 g) (set_good_u6 hx f .e _ trivial) trivial
    · exact (⟨hx, trivial, trivial⟩ : CSat_u6 g x ∧ True ∧ True)
  | f + 1, .n v l r, k, h => by
    have h' : CSat_u6 g v ∧ Good_u6 g l ∧ Good_u6 g r := h
    unfold DB_u6.set
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact nr_good_u6 h'.1 h'.2.1 (set_good_u6 hx f r _ h'.2.2)
      · exact nl_good_u6 h'.1 (set_good_u6 hx f l _ h'.2.1) h'.2.2
    · exact (⟨hx, h'.2.1, h'.2.2⟩ : CSat_u6 g x ∧ Good_u6 g l ∧ Good_u6 g r)

/-! ## The certificate stream

A block is a number whose top set bit marks its end. Tokens are read low_u6 bits first, as groups of six
bits: five value_u6 bits and a continuation bit. Token 0 ends a derived clause, token 1 is a new premise_u6
whose 28-bit code follows, token `v + 1` refers to the entry `v` places back. -/

def rdv_u6 : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, s, v, _ => (v, s)
  | f + 1, s, v, sh =>
    cond (Nat.beq (Nat.land s 32) 0)
      (Nat.lor v (Nat.shiftLeft (Nat.land s 31) sh), Nat.shiftRight s 6)
      (rdv_u6 f (Nat.shiftRight s 6) (Nat.lor v (Nat.shiftLeft (Nat.land s 31) sh)) (sh + 5))

-- The test on the resolvent makes the kernel evaluate it at once (a tautology is replaced by `taut_u6`).
def join_u6 (acc : Option Cl_u6) (c : Cl_u6) : Option Cl_u6 :=
  match acc with
  | none => some c
  | some a =>
    let r := resolve_u6 a c
    cond (Nat.beq (Nat.land r.p r.q) 0) (some r) (some taut_u6)

def KEY_u6 : Nat := 4096

structure St_u6 where
  db : DB_u6
  n : Nat
  acc : Option Cl_u6
  last : Cl_u6

def St_u6.ok_u6 (g : Table_u6) (t : St_u6) : Prop :=
  Good_u6 g t.db ∧ (∀ c, t.acc = some c → CSat_u6 g c) ∧ CSat_u6 g t.last

/-- The tokens of one block. -/
def inner_u6 : Nat → St_u6 → Nat → St_u6
  | 0, t, _ => t
  | f + 1, t, s =>
    cond (Nat.beq s 1) t
      (match rdv_u6 8 s 0 0 with
       | (v, s') =>
         cond (Nat.beq v 0)
           (match t.acc with
            | none => inner_u6 f t s'
            | some c => inner_u6 f ⟨DB_u6.set 20 t.db (Nat.add t.n KEY_u6) c, t.n + 1, none, c⟩ s')
           (cond (Nat.beq v 1)
             (let c := ofClause_u6 (premise_u6 (Nat.land s' 268435455))
              inner_u6 f ⟨DB_u6.set 20 t.db (Nat.add t.n KEY_u6) c, t.n + 1, join_u6 t.acc c, t.last⟩
                (Nat.shiftRight s' 28))
             (inner_u6 f ⟨t.db, t.n, join_u6 t.acc (DB_u6.get t.db (Nat.add (Nat.sub t.n (Nat.sub v 1)) KEY_u6)),
               t.last⟩ s')))

/-- All blocks. The test on the counter makes the kernel finish a block before the next one. -/
def outer_u6 (blk_u6 : Nat → Nat) (NB F : Nat) : Nat → Nat → St_u6 → St_u6
  | 0, _, t => t
  | f + 1, j, t =>
    cond (Nat.blt j NB)
      (let t' := inner_u6 F t (blk_u6 j)
       cond (Nat.beq t'.n 0) (outer_u6 blk_u6 NB F f (j + 1) t') (outer_u6 blk_u6 NB F f (j + 1) t'))
      t

theorem join_sat_u6 {g : Table_u6} {acc : Option Cl_u6} {x : Cl_u6} (ha : ∀ c, acc = some c → CSat_u6 g c)
    (hx : CSat_u6 g x) : ∀ c, join_u6 acc x = some c → CSat_u6 g c := by
  intro c h
  cases acc with
  | none => simp only [join_u6, Option.some.injEq] at h; subst h; exact hx
  | some a =>
    simp only [join_u6] at h
    cases hb : Nat.beq (Nat.land (resolve_u6 a x).p (resolve_u6 a x).q) 0
    · rw [hb] at h; simp only [cond_false, Option.some.injEq] at h; subst h; exact taut_sat_u6 g
    · rw [hb] at h; simp only [cond_true, Option.some.injEq] at h; subst h
      exact resolve_sound_u6 (ha a rfl) hx

theorem inner_ok_u6 {g : Table_u6} (hprem : ∀ code, Sat_u6 (value_u6 g) (premise_u6 code)) :
    ∀ f t s, St_u6.ok_u6 g t → St_u6.ok_u6 g (inner_u6 f t s) := by
  intro f
  induction f with
  | zero => intro t s h; exact h
  | succ f ih =>
    intro t s ht
    obtain ⟨hdb, hacc, hlast⟩ := ht
    rw [inner_u6]
    cases Nat.beq s 1
    · simp only [cond_false]
      generalize rdv_u6 8 s 0 0 = r
      obtain ⟨v, s'⟩ := r
      dsimp only
      cases Nat.beq v 0
      · cases Nat.beq v 1
        · exact ih _ _ ⟨hdb, join_sat_u6 hacc (get_sat_u6 t.db _ hdb), hlast⟩
        · have hc := ofClause_sat_u6 _ (hprem (Nat.land s' 268435455))
          exact ih _ _ ⟨set_good_u6 hc _ _ _ hdb, join_sat_u6 hacc hc, hlast⟩
      · cases ha : t.acc with
        | none => exact ih _ _ ⟨hdb, hacc, hlast⟩
        | some c =>
          exact ih _ _ ⟨set_good_u6 (hacc c ha) _ _ _ hdb, (fun _ h => by cases h), hacc c ha⟩
    · exact ⟨hdb, hacc, hlast⟩

theorem outer_ok_u6 {g : Table_u6} (hprem : ∀ code, Sat_u6 (value_u6 g) (premise_u6 code)) (blk_u6 : Nat → Nat)
    (NB F : Nat) : ∀ f j t, St_u6.ok_u6 g t → St_u6.ok_u6 g (outer_u6 blk_u6 NB F f j t) := by
  intro f
  induction f with
  | zero => intro j t h; exact h
  | succ f ih =>
    intro j t ht
    rw [outer_u6]
    cases Nat.blt j NB
    · exact ht
    · simp only [cond_true]
      have h' := inner_ok_u6 hprem F t (blk_u6 j) ht
      cases Nat.beq (inner_u6 F t (blk_u6 j)).n 0
      · exact ih _ _ h'
      · exact ih _ _ h'

def empty_u6 (c : Cl_u6) : Bool := match c with
  | ⟨p, q⟩ => Nat.beq p 0 && Nat.beq q 0

def start_u6 : St_u6 := ⟨.e, 0, none, taut_u6⟩

theorem refute_u6 {g : Table_u6} (hprem : ∀ code, Sat_u6 (value_u6 g) (premise_u6 code)) (blk_u6 : Nat → Nat)
    (NB F G : Nat) (h : empty_u6 (outer_u6 blk_u6 NB F G 0 start_u6).last = true) : False := by
  have hs := (outer_ok_u6 hprem blk_u6 NB F G 0 start_u6 ⟨trivial, (fun _ h => by cases h), taut_sat_u6 g⟩).2.2
  generalize (outer_u6 blk_u6 NB F G 0 start_u6).last = r at h hs
  obtain ⟨p, q⟩ := r
  simp only [empty_u6, Bool.and_eq_true] at h
  have hp : p = 0 := Nat.eq_of_beq_eq_true h.1
  have hq : q = 0 := Nat.eq_of_beq_eq_true h.2
  subst hp hq
  obtain ⟨i, hi | hi⟩ := hs <;> simp at hi

end CC8

namespace CC8

def blk_u6 (j : Nat) : Nat :=
  (cond (Nat.blt j 22) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x14c2ff6a7adac10da5438042fc2a590e0185a964a05f085431805fa7cb64a0437294e010da7438054ea58a81437621a053003fb696010a900edca5040372948107f0a87538042a1d520100a875405d50c82410a85438052b96420904d98532090437214e010a8531806172d928185cb74a054dd886817edd0c8241b962109054dd086810a87438061d258ac1008241a402950d01b64320906972d9281000190c941537642a04214c86010a532180418697658e81ed9640904054321090590c8424174321090650c84241b43210904010c84c107654380421d50e010a764380432d90e010a97438061f2d0e81b64210906e5950241009754106ea5502415002ea5c01b97540906e9d502410a975380432a5d6010da97580401d94c01753210905c7952401d8c801327641a06d8c842415002d94d417616590e81782a14ca0132a36d9681008336a1d8241da7eb6b0480032e5ce010cb9758065cc842410a8732806a36e5e810feda8807b69d82410da7328069f2d0e8132ea590241b9641090432a596010da9658042a594e01532641b07b72a4241eda94090490dca75805d6a50e81002a590a01759643a07b6a58241ba961090421d4ca010da9538054ca586c1 0x432e616010dcb9880773ae6281edcba090403b72d41edcb40907b72d42410dc87580432ea620100edb63076e7adac100c8763061db2c2c1ba9760907b71d8241fedcb09043fb662011402a58141876a90b0471820f90fc0af12316513e1310030b61000f5076321806e58c82410b3daeb98a0436a1d601ba876090402a1d8c10cba858044e0c13b00976400402e591410b587ca96a061ea58e810da96380616a58e81281d90860113a444ec38c292e50842410e173a942a0510cba738041d03dc1cc3b1e00b0bf00543230402150d010fe85a974a042de5d0c824187cb64a06176d92810d87438043fb61601ed876090400a300875360421cc86010680875318043a8369d4e010dc753804b0bc75a964a04394025d50c175cb64a05d72e528112a0f40e0b94320905ce590a8112b0da9438042e94e508681ba94209040654320906550c8241b5432090432d952010cb954806d94c4241b9531090490fdba965090436a5ce010fe739652a06ea548241b65210904025d48c108752180400ca96480436a592010ea0eceda950906e59482410765218050dd94a81b95210905173a952a069f2d52810dca7380409753209069d4c82410a975480428828c0369d501) (cond (Nat.blt j 3) 0x47bd3508e48f032dd4e01953210905d52e82c123a0b81ed0bd0038ffb72ea41a94cb0b042e86fba940907b73eeac1005e43b6a62010dca98806a5f6dac100dba90046f81b491b41b51b8321760b046e85a832590e010a20a9732807727adac107c97cb43a043725d6011f6754960b042cd3002e02e450b20c3d41b61cf2c2c10a40a90261cc82411001681f016a07416b17a0650075431041e05ec1f80fedc309042ac370c8601732cb0b065d32c2c132c760a0771fadac10dc743804371cc601741cb0b05d0b2c2c11ea5b2c2c100ca96305cc6582c1fedc969043725ce01004b47b45b0d0a874180421d08601a87cb6b04019084c10dca858045842a45b0e0bd0e0087542805950842410a9654807ee594241965cb0b0590dc96280406c2b018c3721ce01006d3ee5902411b4145fc6801d0306d5150dc963804006c1251ad163445884a05854c9d82c100b06f0ac0a732180401cc848106eb98730904021d4d0107575a963a0570a87218043b69d6016a1cb2c2c1a7d963a041804e0184013913d13f105980421f72da81201ec0452586a87db6b045f5bedcfb9b065932c2c10dc9658040123177b987409044ec9380b98760907661d82410097603061dae82c1 (cond (Nat.blt j 4) 0x61da542c116000ab8888b182e0016b0eba988045942c003ae99c1160171d97ea6b041e82a000c2c05bc29829eea5d02411e6069200fba960907eea5da4106e1e300032ea4016c036a5c011e006b732950b043981885980139edcba59041ce5ee952811bd2a000acc5c43acd22c1eb73a962a04023a23b23c8432109048f08f48f88fc98098498832dd0e010a9843806dd08424126226300754030401d501410fd12f130134135987db6b0460ed2a0009640306592e82c126a12b0fc13027227d27b27f2a02a127cdcaeb9b04a8d94c842412a32aa2a400026190410c8643807723adac1129242a5d0a010d9742806a5f2dac106607312fdcaeb6b041b01bc32990a0187cba6a07ee99024100025d00c1009740504025d40410f206974000a9866046cf6a3adac10da985804036a5d810da9728045e48bc025cc841b97320905cca582c1ba9320904e0fe104ef61fadac10d87538044e09b02ac7a8000da85206176a4e811381ec01ccae82c1874ba0b065d2e82c1965ba0b0432dcc60100cb730044b88b773ae5e81d8eb97a05ce59468112c651ba0b061771ce8113f1e013c0a21ec1880079079479c7a121eb17b4c5e55137203af65fadac10d9743804365cca01 0x43fb606016a075d0281005b0ce432990e0116d2f7ba642090402990141532740b054e590a8126a00a650104365d4e010cb9538049d05ffb729424100ba95706ea5d524197ca54a06e9504241087541804013900dca86042b03987acc889b03dc8fea5ad02c11721e8cbd740a04500b964704b80bd88ecd885dc8f48d0021d510123e2f723da95cb4b04d9002a1d7eb64a048a2a72d92812740fed738045c47fdcf6a4a81009421306ea484241007984946fc1ec4a04ac2e45988fc3a8000743230489c021d0d01879643a04ac87fa61ed92c11b91b4004c9a7a1dae92c16fb72e92411b41b7062876b40b06ea5d9241732940b05823426a00c802906cc6b802fb27317f2b02762af2ad007802d970a86438055b9864090401a700dcb94045e0372dd6010dc985804361d4a0100d875406dd484241b98520904361486010261d9024128717c1a13e596d02c1853940b04bcc9f94c9902c10069ffb72d24108413a16e16d13b004285e05f4013a2e6327640a045a6e61d924100a87340432e60e011730a83218060ca502c117600b9403061db2d2c1172006d90c9d82c1167768540a045a85b06cc5c46945d868c5e46885e86845f4000a9761045021da502c1))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x11e31e41e5a9dca6a047fc032a184100ca7610479c5b07dc37260e010ea273249ec3dbfb72d6411f21fa277832960b045f44803ec7f4df6a371ce8197cb54a043b6a16012e985a973a04dd8daa5d72d2c122b3a1009d0ed4cb49dc8e4cbc3e8cc079c8a8d8403ad3211700da9818045c02b09c86a432ac0f80da9748049809b89909a401323251a84002dd00c100b43010498fb72cc2412df12037b2e516f1702b806217e00a960306a5ad42c106a23d2612620f32a0655028113b72982411ad07b3be081e4ce0db8accee8ad4ab0adcad801f82b00612a52ad06216d2f207c2a633c1400657dd72992813352a300dc75204aa85a9f2ef2a307933985d743a04023b0f12360875408045b45b88c45bc5c89fcdf85cc59cab4a80c1772aa3362a71f80001d0814106c133448e03bc8cc2883f3b72e9a410ef632ba0b045a4032d8d01dbeb63a04036dcc010cb3218041c0cae90281edca4090462cce8680db590ae82c11a132b096421804a84ca4dc86e5a0f3975ca4b06950842411be021ee99281d7ea64a049b8d13630000ba96704a98ca64320904bf6a5ed92c12a512f2a600b987506e99482411fd0ca6548048849ea1f29928132926675db64a044b43fb5d601 (cond (Nat.blt j 7) 0x4fac798029900c12ec50bb42fc01484041076008610104021d80c12a90f70c2f8cf89d81f02fed508424127c003c02ec798b9002341a81e227000c9866048e46f84f403725d8107b42837c1eb3a33663fc2f60097323047c069cce09d07c428cbb89d8b8c70fd3bc3f233742243e3393e1087530804ce8a005310104025d08c106b0f6270008410104021d00c10019cc907b0c947c0eec537132732c0a632f002ea58e0175e3751af3b40653b00642ef26c2aa2e026e42623f00a985204bd4dd4ff8ee0de4014c80c13761a10dca72804da82150860126772a960a05ccaa42c1005420505d0ad42c1742950b04ac8bf001610fe876b50b04aa4ab4ac8adc4fc015080411630032b7084f8a90ad0aa8abc038900372e5e011210dcb638049dc6dbed8c82410ed8758048d725fedac1edfc98a0402a32ae129543a4aa07d0cf4036a59413b136800dca62047c4032a584122b1f627a1af0fa22f565f2d92812fd37a3ab3e05cdfcedc984000a97650432a58e013383ab1723770dcb6480773ad92812a5432cb0b0403710d011fa00c320504336e0c87438048a49f49f88ac7f07c8acc18cdd88a08e0b9cba88b08b48b88bc8c09a08d802bc0e0278273005f04a4e33a 0x10a9631804ce8eb49a0e983aa1d6014eaa7c643a069f2d8e81a7c963a05b36f4beeb4320907ed0c8241c96eb4b0725bed2c10fec988076bb26281eafc98a07b1bed2c13300fea758069fb18e81330631cb0b0765bad2c136d36e00d2b100ca984048fc32a1d601a87eb6b044321f298e8112cba6320904cec8f4033e00c87520773aa62810fdc75807faa59241dcfea8a0403cb84cd81cd8cad02c122f87cb63a04cd8032f1aa3211a900ba980046ec3886ac6b43614820100cba8504db6e60c8241985b42b040372e9011b90d83218072d08424127a00a8434040361cd01a96cb4b06a372d28136133a00025d90c10098643045a8a8001cc80c1327650a046a8021d8d410064101040190804132f987620904cbc1c842fa1750a32ec2f51773f822f17943e531760b043614c60100be8bfc7b4c988f41b07a0021d0c0123d0602211ae58efc7e07bd0fcecc32a61601310982903dcd8428c8a4bfcd889f8d8002150d813f70613c291044ae4d98da049c2f908cdccdd2950c82413750f90da95480402d940c100a65030402a541c12f41032a5ce012201b736c2f52f01b8652ba0b040a973209043b90d8bc86dc6d803e800b6405049810b47983d802d94041261)) (cond (Nat.blt j 9) 0x1002a58ca0110ed8fa8fa4edc0268006540304c85902c1321540b054c031d8ca010cb6328055c4ddc02e18dc1b832109042a60ca012002618c410c8632804b9cfbc32723360e63f033cfba964904ce003f632d32f00975310464c3298ca013382e7025ae90e81a96b43b048ccfa400c963280503392485d902816c43e375cb43a04ce0371d4a013386c034e6573371dd658c6813e20cb7518048add6e90e81008a09888a4ef0efcaf092a98ed02c1a95b43b051217630a04027b2b50b1363a96c43b06a572cec13b632b879632a04c86d02c1222631b40b047b08b21658ca8125c86582c12bc0cb9728051a65d6d0ec14fb0a9752806a365d681521760b042a14860100365c860137197cb32a04de0bfd3d1d658ca81eda9649050b836a54a01529631a04007e009764704026191c13b9b964329051b0f96610c82413f4876943b04eb8ebc1b0df4e889c0907d2223a9087a47bc01213b8272142f51907f0ec8db4ee88953a4eec9c2592d02c1964b50b053813c8decdf10ecfa8ee90b90b69d72d2c10b432f012cc31f92221ff1fc2243794782270653b522632d225a8cb63a0404751ff4764793b31e932b1ea3293aa00f8c31cc860133833b00c763404be530f8 (cond (Nat.blt j 10) 0x14243792f84a15bf10fd824a93243e84a63f54a23f13f336037c3eb3ee012a4f80ab56e56fc3c97a94dd6dce3e25bb3f0641ba0b052951ed28005f8759642a057e8f813ac21d482010a7547620a0429001950141369754c30b05d52d02c1754b50b040188404100753060401d4818133d016a96e6a5ed0ec197ba43a051c8af005bf18046943b0dcb738041aadcc842410d87328040468dcbe43b051b0ce81c802ea5801066101c07ac1cccf0b9c3b15cd69119c35e642e5bf5b65b55ac5b34375b19873109055d5b001c8ced5d96e4000976300402e58d41b963109056aae4c8424100763120429d8c6010c7631804f892476332112ad6f00194c4410690a96518055b00574965b43b06996d0ec15ab0a96528043729960135485902c14bd1d0d428a58ed02c187cb32a041ecfed08d5fd5e36a790ec10da7218045a7cb32a056a00a9cb43a054f5d6a4ca815775a53fd57c57957b572010b8321cc6014282402fd0af42a381a69b2d0e813fc0dc751807b725024175a631a055fa9f250e8157356a5713f556f87c943a0661ed0ec1425420010b0a9caa031d90e0153e3a60dc732805cc72c2c11ee5bd0ec196cb43a04fb80372610187dc96a04ff4361cc601529 0x5085d82c15ef4080a8421806a36d92812e056f27654cb62a050074edfb65a0553718a810ed543804084cb62a04bed8fb6b041b83b610e0184dc62a040009754505d658868140e621cb0b0534a45f4566552c00361d8c1552c58592b9d32d8a81fb6210907b5fedac10640ed743805d3718a81016f0fd772ba62c14625af1b7fba876904edbeea58641fba962904eccab98b14a5d0e58ac166e078759620a05d4e586c1476ba643190402d90c41fba620904214c42012ef74ca62a06172d8e8147b0dc852805086582c1f6421090616a50a811401e9431760b0445a93b943057d3a53a45fd1998032a50e013eea7d92c1010c0ef91ad1b2a5b2cac15ee431960b050d0ce037250e01257ad8e97f90d56f478e5d32cac14335bb3380a97318057b0c5d0828146c642cb0b07ed90824187dc64a07b73edac103d90c4241b64310907b27d92c123e2342f35a90ec975805191d4e58ac146508532080616a50e81002cd2ad1ffee61da410021cc82010073214056e41fc0004320304010c8141003210104010840411235a95aa5aca432109056b310c84241e43210907d0c842415aa5ab5ac5ae0cb94380448d6c12fa1da50ac14d1f928cdc5217b17c53a3f207f3783f4)))) (cond (Nat.blt j 16) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x15390621fd5340bc340150c401087431805d532c6c13e6011f93d4ae11a4ba14d535300032d0c6010fc6b606a5f50087532052dd7d82a92d950ed8538054b001cc85c10873108043a034f9011fd18d3c53b800c9721804325cc6014ab5f5253b9362315aa97c9d532cac16ae315420a04ba0390396177192810e601950c4241431520b057ddd4b2c2c15fe620011d51b138dcf298a810a4fba9329042a432a4c601319620a040153858dd1c12f98ad0cc283eea5964132c5f40a05e7392bd3dfee990a41073fba651904dc8cd49371524520525011ad3e6a5b2d6c10ae6a44e221e2f85e03a3522159ec3725d2015fb975cb2b065f2d96815f25f0001e094ef4f7197b41b034fa0054211053f97b9798006c06d06e0b106f0700156736742168c02d90941153cdce58868106706a00c6425042b437190e0100bd4be002d50cc166b019bd6d53b4bccbd89e53d0017d007532704371d52010dc7508044d00371d501543761b0437150e010cb5438041cc1852990d1386a5b2c6c14e10774ab0dc984804eba10e58ac10dc84380430076430058fdab99c99812a58c419c1d98c189d988000b64330418caec02d951c136f3d2999a0ac17a0ab50a98f4036a1841 0x113dfb421090432e50a0100fb94504056f5aa0eb5ab0b41615750ec4790ed0ee08431080507665ad6a200a973205adcdf03b69ce0100da761043bc84f772a0f06ab0616be0ff0f70f10633b13b26606fb13136709ccc2c82cda91a880b97531905d4f18ac16b00e0743883c3fb150a410fe00ec750045843f803b5d5810ef0f000dd84e4572c11c95ba829d086011297344cba7dc64a044f406ef6f073216300ea02cd0b568806660636740ad5670a50f30ff0ae576194859803d02a855a1739421a044e21f72528194cb62a044dc3cc06fc63f4225a10a55a267266a003f1d9c48066312fed90c641364ca9fb6b0439bb7f2a28100da863055e57e806bc62e5780ea57a0a05776f60ff4260094325044dc0714cd5b95bc4954e4dd02c10f60c6582c10b0405595bd4e81e07a9cfc3c990f2cac109812412512d0189c4abed90ca4112a00025d4d4156c123661675677543762b0450ec743cb2b043e42a10c601678a8dc74a057f8dbc053f6e7009743004800c974704ce03efed0c42411210fc00fb64505bd43fdad01d1acc3f006224e56246eb00853110538c3b614601115803dc1a0da41a58e9af58e1985b8001d0c481365b543109040973cb2b04025cc941) (cond (Nat.blt j 14) 0x1859631a0403b6594168264bc9d7e971da5ff000624c361d460167e5be7fa6f7767247a94cb3b054650c2810210f2cac10d8431804f2dd896c436a546016bb63a06706f16ea50ca4107185da94a0763b252816ee000250c4812036a4c60156a4f2cac1519320a0400617eba7dc94a059b81a02a1d4601759431a0405f27b4402a5d460141ccea7fb5a81517320a04189f93b590ca41859431a06a17592c10a8510804007431080401cc400100531020590ec86c1087510807b2c8424121791e983ea5d60100c974505c92a7fada8151ed9cb92a5d943a058e520a87108061e50868101d6508681759321a06a532cac120be83fb2a2015f46750fa8758055a6a3fada810feda78047a7dc93a0724facac10003fb2d41ec9fb6b07fac84241d94eb2b045943cb2b05d7725281d7ec94a050e806ab7ada7d943a05bb17f0000fedc5058effb72c641fedcb2907fb72ce414b33bf57763142b1a1630634635876cb1b061db2cac1876cb3b056c02a829002d0c9410c6811c51c91cd9c01a6e990ca4106a06942c3a352712657806306163c0625bb021cf2cac10640a5214953f15cc32a5d201335ba9fb6b044cd39403eea54113367a0e112a5aa0b51294275b5 (cond (Nat.blt j 15) 0x106e0a8067421b20b04073d35cd87101fd307c0605a306500e6b0219f25f2992814b90dcecb7340a41772fa8ac106607c45240b581e5874182926c062061dc0194cd406642a00cba26044b460609c90a1dcbe42b07b728864135951e268061cc010032ea54152e3c185096e9884241101f1028073200ba98205ca81e9d0732090d9731804c3405a36a1edc97690772790ac1dc9ea2b041d7fa88424100b620305886c82c1546a0c461f2592816b620325d0e0112ea5d8a41876ba2b05c9419c01657e3317620a04150c420102ea5d0a41974ba2b05bfc184000a421107f908424142ea41a0403fa91410036f9565ba9642905cc8065586592e8ac153f73002ea5cca41973ba2b05bcd50099425cc82010a732080431cc82010d73208054c801cc81012615326b0533879743a04029d0d0100a753104031d0d0100d74340401d4c4c15200087546051b8be99840190c8c17bf643b32b05ee8031d91011b1643ba2b0402d90dc10ff7eeedcb3290598bb72e8a416bf4b9ba96329042cc029951c10d6e07952f5280dedaf0e88df0e84e93aa7edac10189ca8d6d72a7adac166232246562c5b15306b900c87450419088ccedcb209058c6c82c1643b20b043658c601 0x1063cd8909c08f800f60ea7786235be0bc77500192e14321d4e015f4edc876905c98037260017ee001eda94032ea5c16b66be00ca96505dac0372e801063e018760ea9758045955b1ccc3fb6ea01a9dcb6a041875a9ecb6a05ad58d0037260817317be126edcb219041925061f43fb692017ba7e30b20b3721b20b061dac82c1a96b21b05e95bdc187e06a00b7321043e06aaa5b2cec11444ac06b876b42b041a545d8828106713e012b1a02e5d0ca41a5d974a0497a5cec86c17801d0c0c10a543080500a85408042a150601547310a0551d8c6810f300baa9765ce81a4d973a046543721b04afdd0ec86c1061b0294c4201061c614e586c1061b400a5431804290c42019854329051fdcc6c82c10dc854804186885cb73a04006295bd53e25d2c86c118aec7984a018b6061942a14c201537641a054dd04281641b20b040973b20b065f2d8e810a87308056dc4802f01c145d0c2810ba0fa0bd003d43e616588681a96b42b07b72d0a415ef46207b01add1c018a0060b599aa5fadac1eda976904032988810fea988050ac036a608176500dcb8005db43fb6e2016a37650d975480482b65a700732020569c365c82014e914e5ada97b42b050c773b2ea81))) (cond (Nat.blt j 19) (cond (Nat.blt j 17) 0x15306ea1b400d87520418a8061ceea1d0a41975b21b0598c7cb5fb2da810d7642804035d9101065ac35d086010003b72cc1060dc69028049448bb72d5241060ec4c44ca486c82c100cb52405c9dd4e486c100b520304183e3ba062e8e0c183600eba90044fc3bc4ac4e0013d143a2a56d0ac13603320a8750804789ffd46588281065e869c18e7003943cdacc186a0038e1ced0ac114ae42a1cc6011a97fa0638c1976001d90c6011ad1a66ae1ac0e07f8a93b42b0419731a6063800522066888d44e059402d908410720bd169110c5882c127a27e063856bc59c5985c85c45a4182762116a1fc4660c8751805899c85dc91b85d401b13371b4061956b41869061a8186b73201bf82eddc02f93a1bfc18237c2f41827060b1e99d8cb975a43b06ea5d4e41a97532907fa90ca41060803c0db80150c8417f87b10e6dcbea4b04581fe43d0032d0901421ba0b065d6886c11233f1064e0186b13a0018657bd72873c06191f9458c3903843c43c03f44897b4019080c100a642107b7290a411c18a3a97432905485882c10cb9748041879ba97529065d6e8ac17f213401cc48064d402ea5cc1973a21b065ce94ac17ee26900a521305fa09b81872752ba0b06a5d50a41 (cond (Nat.blt j 18) 0x4193e0b5a94b52b0402743633a2a96b52b045ed486c82c117b0b7065c47bcf739641a041820a64b21b046067b00150c081064c81933064d1a985be50ec82c17bd064d8182ea94b21b05bed4e504281068f40543621b0550e486c1064e1795946c82c1a95b21b049ac025d44c10019655441fb062e6ea594a411872b733306d0097311041b40965ba2b0610ee8ac1749653a04ac94c5882c100025d4cc12f006a987432905bcc01d0c941009743104021d91410f600764220401d90c8100643210418818a51f20ee1701ea062a868002e480c11a00707c2d5a943fae5e017e0743920b05d0e486c1061fc18a42418a573c1e700feba50468078dd0ee8ac1873ba2b0658ee8ac11770cb741805d258c68163ba21a04e3600c5ec54a206389eac18e4007d0780b063b25d50ca4100a9545042150c201179731920b0467a6062fc0372148185dc74a06172a528174cb63a047906fd2d001e44784b353e1be018e9a981825064e0361d5201334074060fddfdd72d8e81ba953290419b90fed848041925577549631a046e09b5524c428184da93a06a4ec86c1002eae5d4ca4136706b7fb016f02a82e188007317e200754360402dd5041296e4183e5e7060c2a372da81 0x185db63a040061e418e6249b059c5012d12ce1ee90e81163fea430904073ba42a05cf2d0a81ea42109044f80269331066b5cf2d8a8153d621ba0b044c418651ed065f8386172d0e81068cc3962ba0b044c04f81aaf0668418783b7065010d1289d5258ac152a065fced419a4726001a3b76ca54310904ed8edddde5ae952817f6066b18f8197b069d419b27f4317650a050c5942c10619836590e017b65ba96c1fea520904037e1216b326a00032d890100cb62604032dc90100cb92404032e498113d0098750044841d1984196f0639c19e813d060c83e1d4e0106194196d062c84f41926063b8183087feb6a061ffb5a8100dca80046f018a22691651ea1e70b200edb61041a68065b07d802dc80c10771f60e600db8420419b30a9720804197c0da971805acc18240637e53418fb7b27bf76523d063d81e1d907c47f9d6e8868174ba21a0419332232a912108dd0de8720db1cc803b2525ae94a8164ba21a044a99f819660668421d04201728061541620b04182f065bc1830001ecdd0182a754ba2b05cee94a81067e4494dd8197c00652030406e9a96b20b047531960b041d41a6a0bf1b000b420304db6ea550a41067e819f372433e061e50a8dc0025d0841)) (cond (Nat.blt j 20) 0x419bd876ba3b041824064f418fa076320804193d063e84e82c1c3b10c1c41aff7e62e82bc50aad3f6990c424107506b8c18276f13e5010cd138196a06b81fc51e8d06bf0206599eb4b0a8068ac04b974ba52a041fc3e51c01a311048818f10d965480596e886810692aa001d948201068f429d486e82c1dcbea5b05d32d4a8101e8cf81085942c1061c002ae061c4193a7a10001d950812e596e92c1001aed7b42b62aa97ba64a0433b3a642109041a78064d12e1cb81ae32e501fcca2af5e022f1aa5fa4b797ba42a065cae82c185d973a041a019e81a5062bcd0d8720804011b06b9002ae5fd2a907643080468de37200dd019fe3f84419b27eb964ba1b04a996dd5941d9042011a006882506e82c12dd4e506c14ab181890ce5ae90a81785ef65ba92c187cb42a0617658e811419bb06288000b6325061f2d8a8140361c8601066dc187e0018b2066f5d6e90a8175cb42a0541710019e00a90c19ba066f4ab10981e01816263427d96ea2b04006b90aa9bcddb019b076d061e1e9c19b17300699d1f52e01a3a068f00004310504010c40c1431ba0b055975ba4b041aaa185525264317640a058c6e82c13dec8281395bb019b4066a419b1061c52c419aa4b2 (cond (Nat.blt j 21) 0x4ca8197106cc8196f0669405d1b5ce01a6f4090699d1d01ae02350fa067a48d819ff0fb06d941ae7065f81ab206cf819a0069a41ab90e41f52b120506c9018354a0552841a77724069f81aa006a841a7f069f41a7b0700ee066a802590c010ee132069bf65bad6c1132feb520904006c9c1a68069a51e01b25b943109051e1cfc1a6b7fe069b617299281069ac18f106dcc1962060c004681eb1cfa801af06db4fa474670a743180431d0c601330065d019761019f100c87320419ebb9873290403e67ef2e85f3063a819613ff064ecdb8ed8db01aa536a36b014e07a1dd9fbc4068cdfc14ec18fb060a94f01a347b3010e82fae5cc4241069adfa41925069b419e6067acef8baaea58824108196653806d914e54d41a2b773068bc1a30068c418f8001a3506ab818f8068dc19b7063dcff01b33068c0fe41aa0081af20b746b73206980d88046d9543109051b41a636f0069a81a6b739521a0404262b706aa90cc19b306cbc1a7c06999fdaa5ed52c106bb50cc0067e418320a00619c1830067841a64061bdcc6502c10019e21ae0ba985804ac4032e994100cba25049e5a8c19b80ecb98804ae819bd1f9066e818a2edcba39041827066e3b72e8641066fc19e4 0x1066dc1a387615a9069a21ce58ac1063d48f82a005bc37a37b328068b1bcd4c5c82c1067a8014c840106bb01aeb101afd781b2942606ec1f00dca72069f6d8e81068c81bb13e606989a91ac00541a7472372672e87c963a061f2e4e81066d03f7262011019ad064f08721ba631090493ac2f56fb5b2feb4329040734a95cb2b041a3a3b36a8931b40b059ecee0fb0ee4ee80064db73faea8135bebfad08241a63b42b0400d9751804186200d97520401d94c81060d94c5902c13975a63653663b96bdd7eb63a0419b40e02c8a2e90c424118036a610106d996f41a60064abad0c42416ee065edbc772bad2c187ca43a04000da973041ae1a96db4b041b3f06dcfb6d0ca416ff67a62406898ecc1a216743760018ae062ac1874068801a2506cf81b3d621b40b041abd2b906dc19e002f75e50630e2316420a041abbda942090418aa06db41ae5067f19d49f81af006c8614e50ac101bedbf0cc401d90d8106836418182d14bc91b837a956b063dc1971063e01973068801877065d61d32cac142c06cf558c1b2d0609c1af22e606bb018fb671065b01b69063e81ab606cd8006bc81a64067b0192c06da01a6506ad403661481069f90a8bfdfe819ac06cac046d))))) (cond (Nat.blt j 33) (cond (Nat.blt j 27) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x146446e081b6a0ab06dd91cc2b01a2006f070070817c85881ab15b30ae002901941ae306be5dc819e07750fd8758044c8bb04fc03f72101081901aae3650ab5b00019337a606ba90067f110761400605207eb52a241b65066d01abf76e08ba06b41ab21ae068c4e06bf0056f0609752109041af3064a019ba0c19307a36aa6e806b9c19f9068bc4f4e76f87ca42a044dc1fc1840edcb43905d06a9ce6f977a064d6172d8a81067881aa3721940b041b7376a135001b6906fc01b68067cc1a7406da9df57941b6b2d7d04d4294c8201a5cb63a0404e406c901b6806ce81a7106fb40062cceac1a357ba00706af01d9082017b8ba42109041d950a012c1b2066806c90675ca42a042774131067a81981c40401a7a3310775370001d95101063f87381a7806bf0cbd9914d41b2007575cb62a04007806ab9bdc02a591410639aa5ad52c1a96ba4b04dfcfb5bd82f4ee41802c4e7b226b4e406df6ea5952410065423041af563d06be41af8281b2a0b1159e03e1cc601066805c81ab9141abe0614f400965320436594e0106fb9cb08fd90119c2841a6f069a800c18f200cb42504c889956ec197f5bc001aa706da16ec3e4197e728264eb4210904006cb41bb4 0x166375da93a0598c18f7068981b3b068881b3a7ea061f43d8360c4201070854c8ae20e5086814b74ae4bc06d9d2e8006bc418791227b606bb0187ab987429041bfe52f0c74218050d50b9edc1a720fdc7380403284e0063b81b33067ec1b342770f906cb81bea62063b06ef41bbf0018f90f10ef061d4306fe82067cc1c230679ce90fb81a397b106efc19e806bb17fc18ed070a938800e206e881c2106eb58a8d981be036a06ef804f70c96428041960068f0000cb64604032d09c100c642304032590814f1068dc193b001af976206d064c81b81bcfb50edd904ad09ce0af0d975280418ef0af00765220418e46ab24707506afcdd8606fe01bf706de0c801a6a070ac1ba3061b41a34733a8d973a04cec19b8061b819377340a83108041bbd839621a0614e58ac10b806ea5600192937e6f873200193f7b26b96f706bd81bb7068a1de41bf1068f9cc5d62a77aba9720904df04e9de81c01b2177d0ae067a1013b002f98b4fb0fb5d902a41a3c1680b306bd1b00a432504262b7af4ad06895dd81b9ddc2b1de02b5dec03c1ab56656666b30b206db81bed06ac0da81c21729006d1550962a3e83e9376217320a058a81a7906bfdd814dcc4281068dc014c4001) (cond (Nat.blt j 25) 0x418bb06c9019ac37b2f6060a8372ea201066b92a019af2f6066c01b7d0052105041b6706a8c1939066c8bd81ae6068c51f81abf6750609c1c6d4f30ea636b97510904182c6390d8510805ae13e41c62859421a04be13bd3f41ba84fb00be41b2f06cd01a2206cec1a72069cc2ed2fc1c0182c4620e45ae0672306c1bf736c069848c41b2006cd81a60232071f01ab506de41be906ad81ba008192606e982c0196316f06b94186a0020af43306588192e065ac1c3f06b80026d4d1069f41a2c3cffd7ac9ac2070e4196a27406afc4016c018f3061e09b6176592814f430006ea4192d00ba6570464bdba65109041a6727517b06edc4d2e9484241dcaeb5b05d3294a810001d9448175cb21a06ea5946414ea171d96eb2b04000a6425058d4192206ac0063f5bb0062103043071ec053117306e801b7e014b52e61f6a528147506aac18655ff57d621b50b041c2406be950e586c15ac0608c1b7c0bfa9cb65a044d01b7d001a74007531704e269071c52c802614dc14ec081bad06ee52d81c6006ee01a6306b901a7f6354b406fa8197e069a59912d4187f06fad80720709129948454bc4774bd4be4ac0039c1b2606a95ed452419f1061cc1a6243d6344734b2 (cond (Nat.blt j 26) 0x1071e49cc1c6706d06ad41bee33a3322ac07188bcccb41be706fcd9a81b003b697ba65a041c2ba652109040073a51885c12c9795847566a081c7526f4a1019b59b8226c071890d81c3d681c71019ed9d9b063ab63add28132b06f9c0065e8ba55d41801ce400974350402ea5dc1ba7432905b1d9b801d084c106dc5da8c828106e82e5c8424106e881bfa06ae41c30a3d972a043fb68e010083b9070b41b73070e41ce0070e01b7806b8c372992010dca748041b6206bf5acc1921a76cb2b041c39070e81ae606bd96d41c3c067aa9771d281854962b0429508601001abb0da9848041a7542a0649c1cb106ddc1a6942646a06ab81abb060cd1810b44ec1a6adcaeb7b041b6d5af06dc41af000dc756058cc985ca74a061769d2810dc8518041bb0069dc0361d1010d8421804217e070e519406313fa63243584ca62a04006ffc18ad0709153298a814320168c98498c994380dc6a5ed96c106f9c1be5005951b96c425395f306ba41ab3019b0ec0ab85d81c3100a962504193c069e019a006ce4aec1b3e531101a6c06e94bc4ba40372108106fe12c8b8c1b7d53d6202ad753cb2b041ba800badd810e40068945e90a003aea541064d08062b81b33066b8372d8a01 0x41ae66300a9421804cc87eb6b04206e801ce5641c2406efc1caf074ec1d34001a2a065e47ca1ea592814e9070f802d9054162d5f906ffc1cb306d8402d8844100a764605ce86b45a035ac072b95b57e16d373fada815a15b15b2001d2d062803f69d6015aedafec8a04006f9c321d4a01065b9fa5d6a58a81072e81b38074ed7c29f2592810055220dc8658041a6906ef400f306d9401d0c98106d8c5c80321d84106f8c021d8dc10dc863804196506ee03b8032f330071a57fccc8ccccd0cd4183b5b2071901aaf3fc0683fea63cb2b041bbd206072b5ba00259494174a962a05ae01b6e066073881c7fb654329041beb06e9a9f2d968107484c073e800065213043070ec006bb81b3736c06ee0fb800dc741804306fe41ae006b84d88da8ce019b00d85438041bac071ac1bb106d8d6901b61071c41be243306f841801c73001a2933b00dc870041abd00dc87705684d8429d88601071b41c41c685223335ad5f15f2073dc1cf00da7548069d72cac161d2a58e8174a631a05d9c006ab41a3a2a006f2fb067b4bf01c355eb2fe13a320281ba93750ba9848047a11e07a47a8186c06e85290c981ba73e346406e8c1bab06ec01b7f06ca81ae76791423b56b4))) (cond (Nat.blt j 30) (cond (Nat.blt j 28) 0x479b63b29a81d8feb6a07b2bee6c1639d8fec6a07193acac10018f1061acae08072ac02590841864cb2b065932cac1629edc9429041abe87a943a06a3725a81071ec006bc01aed071e47f41c7a181ca1018c09ce1db252c143e001964072c5b88186b2aea73cb2b048076ec4072801ae306ba47e658ed0ac1965b42b041c28076d41caf232001d2c1db90a072b803b706fc1ad41d350729c3e1d0e0106a981c7b06fc01c2e070b21f6a5a8187dca6a04cf83f72a2010769e9932cac1075fc1cfaa74cb2b041cec076c4b062e81d25964b52b05d6990e810da6438041ca40729856b42f26ba0769dae41a6c07584019504c16bd06fb01ce226074a652a0769bad6c100973a641a04a964b21b057e00073a81ca0074e8dd41cad06f9802e595c13037259201229972cac1072e4369952016b36a973a621a05ce994681da6eb2b06596c86c15ef009e01cb4072d8874c952a041cb123727f96c1208bca2f92792da881c2530d025972cac100c9655049cc1cafc95210905d2a54a81072af6a7ad6c100965030403fad5412272f1fe52109049c19e76a794ac106fedcea48681921b50b040073ac01908401006421204025909410ca96280592a58a81072b402a59101 (cond (Nat.blt j 29) 0x13faca7532904fe05e1d2a4c681001cfa66b073e52a81ae7004b44a04981c6b00dcb70043fb6de01073a01bb6073bc3b82a58860100b962504507390321d5201069ac1cbe06eec1b6a1f4073f9bbae6190a4106ee69f219281065801d69074c01bb4078dc000c8765043bdac81cf613306ec81fc1af9069a0b861f2e5281547621a05ba001d508c1005421004029d5041075981d60459e81e24075f01ca8075f99e12a98f01d7f759320a059cc1dac00b93210402e5084100cb325049a9aa81b3a073c41a4a075bd2b41b2806a076819d6a3fb5a81a7dc96a041a434a9266062bd799da7d643a059e460018727f6531a5c963a0697590e81963b21b07593acac167400192c6ea5a7a7d964a069771928106ff86a49b18ac3858ed9c40077b420758c1cf90bc5a46e9072ec3840064a0f0669c6101ce406cb48f402e508c1975b42b05adc1dec019075c3ee590a4106bdcf7e906eac4072d81c37070d400da731805e01bf81d8c42010c19a16990e810697b3075c0dfc1ced3a00f606d074c4006200dca640437298e01067d47b5cea98ec86c120929988b30087c643a04b662fb943290524d8981cb4943b21b04b06ba836190e0106df41ca887a643a05b6419ee 0x1074a01c313701760b6a7dcb6a05aa9cc1aac1d69067b05012c85074f1aa5cbc1d615a863707aa41e21070bc187a181d2d0788c1d68078954d13957869721d281a5d964a041a28ed9632905a9c19e8001ab00749d3cc1c6a018e6e61d8a41074cda8d2cdc014cc1df8068e40daecb9a05ba002d084c100b62130402e484c106b16206f075981ce31650094321041abf079d40372a1010dca848041ce2072ffb6a4ca41072c81d2f077a401d0c841069dd4c5e206076ec02d94841009652104e4418ec07e1a31b9ca7eb6b05ba3fb2c82416224a434077d075bd4901cf5962b20b059c800a77a30790758612a58e81060e5c993c5ad81d7406aa43fad9201075d99bf72f94ac1078b51a11a41cb9076843f01d944201437651a06546c82c1076fc1dbd076c9c89cea54681121eda952904488ce848c04a73f073f965b20b041d69079bd1b400074313041920777079076d81ce74a1665edcb529041b2e16f5f24741832e9d2011a6ba75329069f2d4e810758d4c6c82c101d2a54e8116b531920b0418b007653180471490729cffd0800072d41d3b323873a92b04ac01d282be074c41ceaeda920904186e594ca414746380096203041b41ca206c8458a4c6c82c1)) (cond (Nat.blt j 31) 0x1069901d24c97eb6b0405f66a506abc3076f81dbd00eda85041d0ef81cba272001dbe074ec1eee074f40369d581079903694c601079905127068e1bd01a35622963b20b0421504201417630a0403bb62a54a973a06972dce810dca548040121341b1ccd406e0f32dbac85ff07984186700b7545041a36badd681076bc1e37076c2972dd281074b81e3b074c01e38076e149818b1437610a054ea58681961b20b04077a67a0757bc0cba84804186ea1d8a41076a01da9001d7106fb01afa06185c9ee610ca41776001d3c1c1d6f06fa81af80dcb658041d6006fac1ce907a89ecc6f41aec00da87606a361d68106bac1e3b06bb2e6150a41078cc88a9761d281001d6c6b95b573f075c59a14e21dac86c107ae01e305b5070f81d3c00dba42041d76078d01cad5bf157ae90ec86c1078b0183200a5436053078d17a81d64075981e3a853921b041e36019a57b1ead79515bc075897857b56fc048508e07595ac9ce01d6a53107ac81d36078b818674ee4e566801bd0306e841af0076d81e756f7074b9be56b4eac827800a764405dc4006bb41dab078e56801d31073d5cd519c1eaf00609ee01daa53f074c18f1ab8006df41aec076cb6d90ca4100b64350418ac (cond (Nat.blt j 32) 0x47a0688036e89810076410041a7817716917c06de41e300a96308041ce90064302045e49078a01da5078b41f381b90769c18710da7418041e2e0649ca4f307ca53d0706ef01efd067f550ec82c1079bc307a8e9b2d528107a8c6ec6fc00f8dcbfe5b0402d948c11f3079ec05ab196d819735b85ba001dfe076cc1dfd073ce61ed0ac1070f96f84ac067607aee61d90a416375bc004841dfc075e41e2107cb01d7b061941e23063f16d13a01e364e92c1e7a73a961a04667e5ba071b0025908c146eeda942906506c82c173a941a04096b421a076bad0a816e700feb4504000cba70041a63a75b42b059cc08764329041a3a6f807ad9ec47a43aa59201079881e639876329056cc1cac5f92650720097657041efe079b41eed00a9752041d6c07cb44074cc26b70710a276976706d801e7307aac1e75077a81efa002060a8f947a01d07cc1de7069b01d29241d2b0019205b006ce1ab5bfc052706fe58942a5d06014c4081f018fe6ac06cd9bf40081daf6fc7a2076d17ec1efc079d01ca206ad01da0076ec1e79073c81e7f6246347f407a076ac1dad6366386290639d8adbf40076ac1c26075f4187b26a71c9c000eda97041e81cef76137c07c0780dbe42981c24 0x4f06ba41a3b4b0079fc1d3b22c0dbf98e95f81f7507ed48bc2881a6d07ef98d08a818ee0a307dc01fbf07ad018ea5b8b965429041fb90088c02d908c166a06bc772f952c1dcbfe4b05ebb950c424176806bc41f6a546421a041fb71a7078981eed07ab47fd4d90868107ec806360c1d81ce306bad8c4edc7f044a7016078edea0182e07981cd81981fa8078b06118d40190c481074073841ae962f3b51fa876b43b052900466431b20b041abb0d28807384f66a6072f5bbc062d068ac1b2307d95e8dbb81ae41f500190c4201481ef9381e337a067c00dcb2505c801825078ddcb88906fbb70842410feda68041ef507df41d2306ad01bb007bdc1e21078f06ce98f086c107bdc1ef91a400a96360419c2a4c42016af7bfa5cb93a045fc1f2e7ba0768bb6590a413ef07295881393b421a0773ed0a810feb98805cc403fad1c1001e2300dcb62041df4072bc1ba007cc803b6a1010e8077d41dee00a875204000edba104a06de41dfe071e41df0071e81cab071ec1b7c7755e3071f435d90e011445e47b5fcb210905793b7f2e28107090007cdc1d750eb0730f706ad4000b210505d46c82c1985b21b04ba4076566100dcb2305b943ddbcd98978e592c82c10ac)))) (cond (Nat.blt j 38) (cond (Nat.blt j 35) (cond (Nat.blt j 34) 0x41d2c077c01d2d07aa8187606e801abc077d81df300372e520106ff01ea100dcb92041cfb36f070a40372d901079c40372e101073e81cf806dc5dd45b2e61d8e41074a819f5987ba6b04036ea541073e01bf97f2073e41db0631660073e81ea12e0b75432904dad3c01b6f4e800dcba6041cfb2ef2af077b01b7012f075e90cc207690be1b8819be63d07ed8197f07ac019a3078bc18b5062d80101d81afd07de418bd062ec9c01eed07eb01e6532f062aa9772d281062a01f3f3ae061ac1bf707b8c186206fd9bb83b25d20100407ab11b41b31edafb9b043b41def1b307ea01eb6061d829d90a01204e8c001e2800da871041e2907ae616a58a8107cc1b9c1f6807af035d8860107d94e981b7807abe58f2cac100c9765041de81eb07abd0a4186f0dc94280419abca9fb4b072a7ad2c10629c182d071cc4d7ec96a040079fc1a41b242a6ec9fb4b04a980565567568081d71564060f01be1079981e386af73d06f91ef418e906c07e8c1ad8b4006fb01a234ad00eba65042bc1f7507c8c02dd91c107289330206ef81e63072f81e35072fc1cf0073801be17ba6280738819c1ac1a98a9fec1a18ac1a41c6c01ec9ccdd81ac01c01f10079ec1df807eac798a473 0x41db3079ec007de0d881fab378067bccd402d94941001fa7079b4abccc5d32e4a8107de41fba2b800707c889e8207bf41f7007e841b81c304446ea07c841a35067e81fb907edc000b942704407db81f7f06c3fee58c641fb92109041efd6ae067d8006d848f8bb49d98e89b09a01eb107ed01ae6261074e80062f419b36350da7428059f0307bf018be0672a20da9428041c3706f063d8007bd29f2e528107cb028330080a0d4bb81f760860c7d4c841cf5079b41f7a074881fae07de01f27076901f6d001e7f07fc01f261f4320076881fe907de41f770041f32ff07bd8021d0c81753942b041bbf0689c007db048418f907db41ef807dbc1fb4067a81fa707ea552a58a8107dd41bff07dcc1fe407ebc000b9643041eea06ccd8b02c81f72081eef1ed2302672bf06c948f81fa623a233001fe107bbd1a5086d42c1062b818ec07ac4407eb81a2107bb01a227c0258c8c110188032a50c1060b8ef4186d072cc1901880079cc1dbe07bf01efa271da9eb4b041eeb07cfc1b3307cf81e6106f98007cd41ee407ff41fe32b907b8c1ead2e806dc41f7f06dc81ea8067f8fb45d47989ac31d8860107ba018a8078bc32a50a0106dc7aa7ed2c106dc80076b81d3b322) (cond (Nat.blt j 36) 0x53aca881dbb064ad5fc19140cb9418041f6c075bc3fae5201278daeb94a040259048107ef002a5908107fb0ef88190006421106610c42410a088021d0d8183a962a041f7940a001c762660a1cc1fe217700b974504196e07f881e6d07f9c1fe407fb01dc1ffe001f330b2681f30fb96329041f6207dd4607ae443b707fa0b981a652a80da431804182843a962a05401d0ea4ac107f88197a78287c0019f7077b01981a4006028010c8401063fc1f3f52e06484207cac2a81f282e5063078c8018287b33000964360419e0ea50a81069c01ee5768320a041ffc07ed41c2153a942a045d8006de81a81b7c9742109043e9d06a001f36101b7a2773261356732a12b407fb418b7079fc1f70069ac03b6a5410a107f988ecae858c1b6b060d93f01ae2854cb2b049d09d8007e841fb132a32607ec81ea707184223107eb4588193a0a1b81fae07ecc1fb02be06307ed81fea07ee0007bfc1f81efc27f0a9431805bc41a31fb96209041fb333d009d1900fedb5041efb07be0d07adc1e2207d801f3e065bcad4ad81ebfb6a4a41feda9490403ee59413610ea4ac1063bc507eb442c18ed3418eb2f507ca8bf81fa026bfb9420904ad0c8021d08201001f2222f404 (cond (Nat.blt j 37) 0x590900a1d53f4287306ad81fbd07cd41f3307ed01f6907ecc6e002be57d51906dc0283f06ef82861078a41af107ec81fbc07ecc1f3407cc8017c07d981f3107ee41fed0a3f8d941fec067f4b141e690a0c8307dfc02d900c1440181c2406db41f3206eec02d508c107088282e07df402ba0a1bc01d8848106da84a6cb42a069f2d0a8136f0a0ac007ddc4d84dc770187f96b542a04476037e07ed828291bc1c1ffe200077d61dad52c1077e9073e07dd04d028eb07788187cda9e42b04918025d89c12b14ee921b40b041b6137907ec428241b7a7cb52a041ff8521b40b0402ac078e0eb15ac282107fda9f2d8a8106ce41b3d06cdc85d94281077b4007ee8369d4a010a088283c06efc369486010a0f5598282aa5cb62a04282700a0779e1da552c1077b21daa52c1341f650a2f0727607ecd94ed0ac107caf6bad96810cba758046f29ced0ac10a088b8658ad02c10618405301428b3075bcbfc1de05b163320afc1ff000283c07eb01fad20196107df76a7952c10a2d39508424157d078bd4c6502c1739542a041ee152b075abb6a552416210a2b41fea07ce4be654ad02c15aa001fea2b73a35f662b0718c1bbc07ce01f3707fa41bbe071c41eec0002d0c841 0x40071a01c691380a0841c6a9642109043be610842410a0944a81a2306da41c6a631863942b04d00eda74041fae067a419a71e207fbc1e6a0729d0872c2c100eda86040310c941074f0e9d0a83b698e010fb73ed2c1066f819b706806cd41eaa6a80a2d01f673b7021f710e81a6dc42a04282a07a9dcf710a810a2c03b5cc6013b20150a657012b066e15c8c9c1e6007eec4b828b806cac40a4c802a1d4010a4caa172cec112d16a0be37c067c41d32000329d9c1a75cb3b04fbc03f7290124600963250428a7681ba31e9f210a81dc8fb4b041fb33f23e316607d8c02a1d1c107d902fc007fac1f6307d841fe207f841eb70719c1e23071901e2407db81beddc9eb4b041b7ea7c942a040141fbf0da8658041de307cf4032a1c41074e01f3e0dca838042a0007ee81eb0071802a18c601077ec1c3c06d9c1dfc070e5998c9c036557207f841c3432c1420a3f83006881f6c07efc292407fc9f001ff36c283c4e6081fa41c1bf206dc01c3570c905062941940078a4c0a2841b7306bd01be107efc1f3707cd41fb607ed41eab077e01df70040a3e81ff164283a4e4081fa2078a0b0a2801b7206bcc1be007ef81f3607cd01fb507ed01eaa077dc1df6004078bc1b6d))) (cond (Nat.blt j 41) (cond (Nat.blt j 39) 0x7a5fedac1dcfe98a0400da7658041ef70c007c9c1b3d1a8073cc1cf4001fa000dca7604371d96010632c1ac1ff8067c43b69d20122b06e842838068841eb3076fc1cf00a0c01eb406c06890286b076a19e094620a1fc1fbf0a4e51e029220929c6f449c1c3407ffc006a8c1fb306cd5dcda881fe40c28bb42cfb96529041c3207ff40521cb0b07ed48424174dc52a07b73ed6c100e90ef01ff7070b004c1c12d44067f181ec00cb64404032e51010a08c1ea866d06bd0784cf8f889b8293a26f072c42801bed0a2ec28c05b807aa0283f311e50f01bc90a0d57d8283407ca81cba06dd8d8c1e762771ab0728ccf41f7907ddd18459428e200da74404bd8369086015b47f71028f40a862180418ffb9862090400f8a4c962a0437290e010002a1d94107eac1c01da72eb2ec07eb41c439002a6108101f1f446fa7c875a069f21968107e9d0e1d4a81060c4ee8b9c1b01ee20bf0128828a60a5ac3f729e0100a97420591ee23d0098747041fa206100a873704ca8b841e7407fc50c032d086010678c2e401429687680a3f41fa0075e028e16c40c1ae17631300c87428041e340a2a8283907ad4007f883bc1ffd0e007ff818c1f7d001fb3067b879c1eb40a0901b60 (cond (Nat.blt j 40) 0x100a96460429625e24b806b982e8706fe828b106ea8500a8746041ab306dec297d0a5f01bb506e9c306eb01ba206dd01b730cb9848041b7106fe42876006dc1bee0a1d41ba306dc01ffb06dc41dff06e881e20029f6d928106ac01ae306fb000a2b029653bc07f8c29676700fd9758054dc1b69194cd4c6972592810a5e8d941ae407fd002d909c1d9feb6a042973a5dc94a04dac1a640a5cc1a660699429711a9068d018fd06fa4052d54c962a041ef307fbc04bd4b9078a12e96b403b721410a1d41beb5ab07ea0d88293c07bcc29d882014ed06aecca93a41e8296b52a54c862a054a01b3fdce985a040daeb97a0429b800a87610428a70e800a86540429390a28cba01d290a1a2e61d864133a07be41be407e80b9429d842014e543a762a041ab20a76418047dc297900a764204ca47d6e61842410a4fc1c4293600864150402a191811c1a76255f01fee00dc87604293e4aca4c762a0418ba06838f06aa120fe98580522f80fdca58053e297219281001b370a5cc2a1d0a01077b4037c069b81b3600c9752041fb7573074a01fb50a4d80361d08106343c962a0613258a81062c00371d181743710c201daeb64a076ba5d281dae984a06e610c241069e01b25 0x10a6f01b2e0a6e44427621a0594240a3d029ad0a8c4282b08193c0a6fdbb57f028eb0a39800a0ac193c0a6a8196c00183d0a6079c81f223829a22c29f70a4941b23075a9cc45070e828f107db028e912487c942a05dd3fb72524106b8d0d04981d7b87dc42a041e60078f800a3b829a70a6a440a0e0367967b07da44d829e1a5c943a0598002f84a00a2f10cdb8829e101a8c1f3942f6e126f63e0a78765b90ac1075f419e767727f96cb42a0403428e80a684fe01fff0a68c86ac0fed65804035d9401001d3b0a6dc286d281ae70a394297e3f543107ff029a0068adb0c03a306ab828b60a2ec052e0c1d3942f4f7ed9620905b5b70a0b01927069fc1f30068e81a64069a41aa10698800a5c4207cbd0951b028f307cf19b028b64221775a6064981a6300282a066ac1d81d7ddcfeb9a0430a3c41f3d07cea9db252c10a2b828b346a1745a30648c1a6000b4660a5f9ad418ab469423062a599819e6072b90890f509c1a7a001c240a2ec1f360a2cd3c81f3706a9828ee46610306af820a5b01f2546742f46a0a288006bbce00e91acd98c29a50629819af0218b2c2c11bb962cb0b042b8287d46500025d88c13e800a9622041aed4b55ab0a5d001d909414b5)) (cond (Nat.blt j 42) 0x11028e887c962a0428fe0690a3ad2075ad30a3d5ac828bf5028e1073dc2969073e42a2c0a6d42a2b75c942a04297c00032590c10a3f09fedc649041d670798dab89073cc1cf50a6c5d7718a810c2a26071e429640a2f028ba0a3c21f718a817b507a841b2507a8c1dbd0029761dac01c2d070b004640a7e55ec9f06b0acc28aa7028b70a3d4ac4fdcfe028b90a9c4292f06be01faa07ada9db2cec107ea9db8e0a2dc58432d90a010a9f860a3d11c8ac81981e25b2d52810a4f81b20078f02a2106db858da9c2a20070a65972d2c10ed753804875dc42a0480729801f722cb96fb4b06e5bd52c10a4e01afaf5421090429fa6a00a7e7ee5952410a5a82a5942017af0065201041c7f0029340f20a6c829b352b068065fc1e620a2a018fc853cb2b0440a69429b85640a6cc297e06ce95b81bbb5bd0a592129d4e8106bdc24e90a39888c3a818670a9a400694f3061982a680028797247680d1881a018f0070a029e50a58c1b760a7f818390e70a5c428aa06fe803ed95414f10ea0a68000a19bfb7256410a387fb724a414eb1fd22f74c921a0418eb00952130429d0420107084297a0a6f8384293c0a28dd72592817fb07c8400a3f41a6e0a6c429b20a6cc28b2 (cond (Nat.blt j 43) 0x41b7600d876104006fa42a350a1fc2aa50a6f82a3c0a4801c7200ca852042a2907ae01bf00a9e030a38820a7f01c7c5b6070882924070916e000a3c81c2600292575c962a05d3258a810a4e829f15ab0a7e01c78f652109041978b97f65b040402ae10a9d9ef41ca007bb020a8b419a20a4d8296c0aac828eb0a5c029b606dec1d300a3fc28fe0a480293701cd40194c9c10096535041b780a3e828f900b65450461250a3f040aab82a260a4c82aa4a5dc43a043fca0a984293885c964a04293b0a4f42a2e6a6001cb20a5a429300a5842966070cc3f4283a0a3c6e5fd92c10a3c82aa60a5e81cae0a8f40079e828b200c976104283607ed428e10a4f820a5982963070c03e828370a3b81ebd0a3c028b30a5e01cac0a8ec00aa9c29ffa8dc75a06976d92810a8542804fc02a280a8e02a2667e001db856400964270490a5842aa20a7e829260a7f02a1d4a010a7f029fe677181e720a2a8282f07eb857366b3a5dc93a042a3593cb62a041df17306eb0a4ce4f2d0a81002a300a7fc2a2f07ec41fb7073f429310769dcb9ab004a20a8c02a2e07ec01fb9073f0292b0a4b41da667685c962a0429fd001ca10a4e01fb307afc2930070c41fb40a4d0cb828b3 0x40000000f04000007c1000002f0400000fc1000005f0400001bc1000008f04000027c100000af04000033c100000df040261d8c1009876504021d9401000007f0661f2dac100eb9650661fadac100b97610402e6184100cb98604032dd94100eb7650432e1d601073d400c841413332f70a5ec29a00a1b8bd81eff074d9f805ac5a5ce8036a5d011280e30770a96208052e03c89d4018c808100a63250437298a011e53690a932180515a25a30a8c420a6842ae24b10a2e02966077a82a2d0aab43b03f828fb001b65073a0297f0e60a5dc297c071e01ba20a5ec28fa2030a8d81ce563c0a8d02a2c070f01bb9070f820a3a83dc3f18a0007fb43001ce4065e029af0a4a029270e90a49400a8cc1ce20eda538042ab90a8a028e806ed41cb50a9fc1bb6622624067d588c1cae5e3067c803619501))))))

theorem ok_u6 : empty_u6 (outer_u6 blk_u6 44 700 45 0 start_u6).last = true := by decide +kernel

end CC8
private theorem h_5 : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H3]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute_u6 (g := h) ?_ CC8.blk_u6 44 700 45 CC8.ok_u6
  apply CC8.premise_sat_u6 (g := h) hp
  · intro r hr
    have v18 : CC8.value_u6 h 18 = h 0 1 2 := CC8.value_turn_u6 h 0 1 2
    have v564 : CC8.value_u6 h 564 = h 2 3 4 := CC8.value_turn_u6 h 2 3 4
    have v1383 : CC8.value_u6 h 1383 = h 5 6 7 := CC8.value_turn_u6 h 5 6 7
    have v1400 : CC8.value_u6 h 1400 = h 5 7 8 := CC8.value_turn_u6 h 5 7 8
    have v1656 : CC8.value_u6 h 1656 = h 6 7 8 := CC8.value_turn_u6 h 6 7 8
    have v1691 : CC8.value_u6 h 1691 = h 6 9 11 := CC8.value_turn_u6 h 6 9 11
    have v1724 : CC8.value_u6 h 1724 = h 6 11 12 := CC8.value_turn_u6 h 6 11 12
    have v1726 : CC8.value_u6 h 1726 = h 6 11 14 := CC8.value_turn_u6 h 6 11 14
    have v1929 : CC8.value_u6 h 1929 = h 7 8 9 := CC8.value_turn_u6 h 7 8 9
    have v2202 : CC8.value_u6 h 2202 = h 8 9 10 := CC8.value_turn_u6 h 8 9 10
    have v2476 : CC8.value_u6 h 2476 = h 9 10 12 := CC8.value_turn_u6 h 9 10 12
    have v2492 : CC8.value_u6 h 2492 = h 9 11 12 := CC8.value_turn_u6 h 9 11 12
    have v2748 : CC8.value_u6 h 2748 = h 10 11 12 := CC8.value_turn_u6 h 10 11 12
    have v3294 : CC8.value_u6 h 3294 = h 12 13 14 := CC8.value_turn_u6 h 12 13 14
    simp only [CC8.pins_u6, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · revert x0
      simp only [CC8.Sat_u6, CC8.Holds_u6, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1656]
      cases h 6 7 8 <;> decide
    · revert x1
      simp only [CC8.Sat_u6, CC8.Holds_u6, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1929]
      cases h 7 8 9 <;> decide
    · revert x2
      simp only [CC8.Sat_u6, CC8.Holds_u6, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1383]
      cases h 5 6 7 <;> decide
    · revert x3
      simp only [CC8.Sat_u6, CC8.Holds_u6, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2202]
      cases h 8 9 10 <;> decide
    · revert x4
      simp only [CC8.Sat_u6, CC8.Holds_u6, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2748, v3294]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert x5
      simp only [CC8.Sat_u6, CC8.Holds_u6, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
    · revert x6
      simp only [CC8.Sat_u6, CC8.Holds_u6, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1691]
      cases h 6 9 11 <;> decide
    · revert x7
      simp only [CC8.Sat_u6, CC8.Holds_u6, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564, v2492]
      cases h 9 11 12 <;> cases h 2 3 4 <;> decide
    · revert x8
      simp only [CC8.Sat_u6, CC8.Holds_u6, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2492]
      cases h 9 11 12 <;> decide
    · revert x9
      simp only [CC8.Sat_u6, CC8.Holds_u6, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1724]
      cases h 6 11 12 <;> cases h 5 7 8 <;> decide
    · revert x9
      simp only [CC8.Sat_u6, CC8.Holds_u6, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400]
      cases h 6 11 12 <;> cases h 5 7 8 <;> decide
    · revert x10
      simp only [CC8.Sat_u6, CC8.Holds_u6, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18, v2476]
      cases h 0 1 2 <;> cases h 9 10 12 <;> decide
    · revert x11
      simp only [CC8.Sat_u6, CC8.Holds_u6, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18]
      cases h 0 1 2 <;> decide
    · revert x12
      simp only [CC8.Sat_u6, CC8.Holds_u6, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1726]
      cases h 6 11 14 <;> decide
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

/-!
# A packet case by compact linear resolution

We assume a packet table on sixteen labels with the fixed values listed in `pins_u8`,
and that the table has no cup-cap witness. These assumptions give a set of clauses
over the variables `turn_u8 a b c` (the value_u8 `h a b c`): the packet stripes, no positive
five-chain, no negative six-chain, no (4,4) witness, no (3,5) witness, and the pins_u8.

Every clause is named by a 28-bit code and rebuilt by `premise_u8`; `premise_sat_u8` proves
it once for all codes. Clauses are pairs of bit masks. The certificate is a stream of
references: each derived clause is the linear resolvent of the clauses it names, and is
computed by the kernel, not stored. Derived clauses live in a binary trie. The last
derived clause must be empty_u8.
-/

namespace CC8

abbrev Lit_u8 := Nat × Bool
abbrev Clause_u8 := List Lit_u8

def flip_u8 (l : Lit_u8) : Lit_u8 := (l.1, !l.2)
def Holds_u8 (v : Nat → Bool) (l : Lit_u8) : Prop := v l.1 = l.2
def Sat_u8 (v : Nat → Bool) (c : Clause_u8) : Prop := ∃ l ∈ c, Holds_u8 v l

abbrev P_u8 := Fin 16
abbrev Table_u8 := P_u8 → P_u8 → P_u8 → Bool

def turn_u8 (a b c : P_u8) : Nat := 256*a.val + 16*b.val + c.val
def digit_u8 (n : Nat) : P_u8 := ⟨n%16, Nat.mod_lt _ (by decide)⟩
def value_u8 (g : Table_u8) (n : Nat) : Bool := g (digit_u8 (n/256)) (digit_u8 (n/16)) (digit_u8 n)
def lt_u8 (x y : P_u8) : Bool := Nat.blt x.val y.val

theorem lt_sound_u8 {x y : P_u8} (h : lt_u8 x y = true) : x < y :=
  @Nat.le_of_ble_eq_true (x.val + 1) y.val h

theorem value_turn_u8 (g : Table_u8) (a b c : P_u8) : value_u8 g (turn_u8 a b c) = g a b c := by
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  unfold value_u8 turn_u8
  congr 1 <;> apply Fin.ext <;> simp only [digit_u8] <;> omega

def stripe_u8 (x y z : Nat) : List Clause_u8 :=
  [[(x,false),(y,true),(z,false)],[(x,true),(y,false),(z,true)]]

def quads_u8 (a b c d : P_u8) : List Clause_u8 :=
  let x := turn_u8 a b c; let y := turn_u8 a b d; let z := turn_u8 a c d; let w := turn_u8 b c d
  stripe_u8 x y z ++ stripe_u8 x y w ++ stripe_u8 x z w ++ stripe_u8 y z w

def trueRow_u8 : Clause_u8 := [(0,true),(0,false)]

def pins_u8 : List Clause_u8 :=
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,true)],[(1724,true)],[(1400,true)],[(18,false),(2476,false)],[(18,false)],[(1726,false)]]

def premise_u8 (code : Nat) : Clause_u8 :=
  let tag := code % 16
  let a := digit_u8 (code >>> 4)
  let b := digit_u8 (code >>> 8)
  let c := digit_u8 (code >>> 12)
  let d := digit_u8 (code >>> 16)
  let e := digit_u8 (code >>> 20)
  let f := digit_u8 (code >>> 24)
  if Nat.beq tag 15 then pins_u8[code/16]?.getD trueRow_u8
  else if Nat.blt tag 8 then
    (if lt_u8 a b && (lt_u8 b c && lt_u8 c d) then (quads_u8 a b c d)[tag]?.getD trueRow_u8 else trueRow_u8)
  else if Nat.beq tag 8 then
    (if lt_u8 a b && (lt_u8 b c && (lt_u8 c d && lt_u8 d e)) then
      [(turn_u8 a b c,false),(turn_u8 b c d,false),(turn_u8 c d e,false)] else trueRow_u8)
  else if Nat.beq tag 9 then
    (if lt_u8 a b && (lt_u8 b c && (lt_u8 c d && (lt_u8 d e && lt_u8 e f))) then
      [(turn_u8 a b c,true),(turn_u8 b c d,true),(turn_u8 c d e,true),(turn_u8 d e f,true)] else trueRow_u8)
  else if Nat.beq tag 10 then
    (if lt_u8 a b && (lt_u8 b c && (lt_u8 c d && (lt_u8 a e && (lt_u8 e f && lt_u8 f d)))) then
      [(turn_u8 a b c,false),(turn_u8 b c d,false),(turn_u8 a e f,true),(turn_u8 e f d,true)] else trueRow_u8)
  else if Nat.beq tag 11 then
    (if lt_u8 a b && (lt_u8 b c && (lt_u8 a d && (lt_u8 d e && (lt_u8 e f && lt_u8 f c)))) then
      [(turn_u8 a b c,false),(turn_u8 a d e,true),(turn_u8 d e f,true),(turn_u8 e f c,true)] else trueRow_u8)
  else trueRow_u8

theorem trueRow_sat_u8 (v) : Sat_u8 v trueRow_u8 := by
  cases h : v 0 <;> simp_all [Sat_u8, Holds_u8, trueRow_u8]

theorem read_sat_u8 {v} {db : List Clause_u8} (hm : ∀ c ∈ db, Sat_u8 v c) (i : Nat) :
    Sat_u8 v (db[i]?.getD trueRow_u8) := by
  cases h : db[i]? with
  | none => exact trueRow_sat_u8 v
  | some c => exact hm c (List.mem_of_getElem? h)

def Packet_u8 (g : Table_u8) : Prop := ∀ a b c d : P_u8, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)

theorem quads_sat_u8 {g : Table_u8} (hp : Packet_u8 g) {a b c d : P_u8} (ab : a < b) (bc : b < c)
    (cd : c < d) : ∀ r ∈ quads_u8 a b c d, Sat_u8 (value_u8 g) r := by
  have pa := hp a b c d ab bc cd
  intro r h
  simp only [quads_u8, stripe_u8, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at h
  revert pa
  rcases h with h|h|h|h|h|h|h|h <;> subst r <;>
    simp only [Sat_u8, Holds_u8, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left, value_turn_u8] <;>
    cases g a b c <;> cases g a b d <;> cases g a c d <;> cases g b c d <;> first | decide | simp

theorem clause_of_u8 {v : Nat → Bool} {c : Clause_u8} (h : (∀ l ∈ c, v l.1 = !l.2) → False) :
    Sat_u8 v c := by
  refine Classical.byContradiction fun hn => h ?_
  intro l hl
  obtain ⟨i, t⟩ := l
  have hne : v i ≠ t := fun e => hn ⟨(i, t), hl, e⟩
  cases hv : v i <;> cases t <;> first | rfl | exact absurd hv hne

theorem premise_sat_u8 {g : Table_u8} (hp : Packet_u8 g) (hg : ∀ r ∈ pins_u8, Sat_u8 (value_u8 g) r)
    (n5 : ∀ a b c d e : P_u8, a < b → b < c → c < d → d < e →
      ¬ (g a b c = true ∧ g b c d = true ∧ g c d e = true))
    (n6 : ∀ a b c d e f : P_u8, a < b → b < c → c < d → d < e → e < f →
      ¬ (g a b c = false ∧ g b c d = false ∧ g c d e = false ∧ g d e f = false))
    (n44 : ∀ a b x y u v : P_u8, a < x → x < y → y < b → a < u → u < v → v < b →
      ¬ (g a x y = true ∧ g x y b = true ∧ g a u v = false ∧ g u v b = false))
    (n35 : ∀ a b x u v w : P_u8, a < x → x < b → a < u → u < v → v < w → w < b →
      ¬ (g a x b = true ∧ g a u v = false ∧ g u v w = false ∧ g v w b = false))
    (code : Nat) : Sat_u8 (value_u8 g) (premise_u8 code) := by
  unfold premise_u8
  dsimp only
  split
  · exact read_sat_u8 hg _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      exact read_sat_u8 (quads_sat_u8 hp (lt_sound_u8 h.1) (lt_sound_u8 h.2.1) (lt_sound_u8 h.2.2)) _
    next => exact trueRow_sat_u8 _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      apply clause_of_u8; intro hc; apply n5 _ _ _ _ _ (lt_sound_u8 h1) (lt_sound_u8 h2) (lt_sound_u8 h3) (lt_sound_u8 h4)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn_u8, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat_u8 _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      apply clause_of_u8; intro hc; apply n6 _ _ _ _ _ _ (lt_sound_u8 h1) (lt_sound_u8 h2) (lt_sound_u8 h3) (lt_sound_u8 h4) (lt_sound_u8 h5)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn_u8, Bool.not_true] at hc
      exact hc
    next => exact trueRow_sat_u8 _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      apply clause_of_u8; intro hc; apply n44 _ _ _ _ _ _ (lt_sound_u8 h1) (lt_sound_u8 h2) (lt_sound_u8 h3) (lt_sound_u8 h4) (lt_sound_u8 h5) (lt_sound_u8 h6)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn_u8, Bool.not_true, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat_u8 _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      apply clause_of_u8; intro hc; apply n35 _ _ _ _ _ _ (lt_sound_u8 h1) (lt_sound_u8 h2) (lt_sound_u8 h3) (lt_sound_u8 h4) (lt_sound_u8 h5) (lt_sound_u8 h6)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn_u8, Bool.not_true, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat_u8 _
  exact trueRow_sat_u8 _

/-! ## Clauses as bit masks -/

/-- A clause: bit `i` of `p` is the literal `value_u8 i`, bit `i` of `q` is its negation. -/
structure Cl_u8 where
  p : Nat
  q : Nat

def CSat_u8 (g : Table_u8) (c : Cl_u8) : Prop :=
  ∃ i, (c.p.testBit i = true ∧ value_u8 g i = true) ∨ (c.q.testBit i = true ∧ value_u8 g i = false)

def taut_u8 : Cl_u8 := ⟨1, 1⟩

theorem taut_sat_u8 (g : Table_u8) : CSat_u8 g taut_u8 := by
  cases h : value_u8 g 0
  · exact ⟨0, Or.inr ⟨by decide, h⟩⟩
  · exact ⟨0, Or.inl ⟨by decide, h⟩⟩

theorem tb_or_u8 (x y i : Nat) : (Nat.lor x y).testBit i = (x.testBit i || y.testBit i) :=
  Nat.testBit_or x y i

theorem tb_and_u8 (x y i : Nat) : (Nat.land x y).testBit i = (x.testBit i && y.testBit i) :=
  Nat.testBit_and x y i

theorem tb_one_u8 (u i : Nat) : (Nat.shiftLeft 1 u).testBit i = decide (u = i) := by
  show (1 <<< u).testBit i = _
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

def addLit_u8 (c : Cl_u8) (l : Lit_u8) : Cl_u8 :=
  cond l.2 ⟨Nat.lor c.p (Nat.shiftLeft 1 l.1), c.q⟩ ⟨c.p, Nat.lor c.q (Nat.shiftLeft 1 l.1)⟩

def ofClause_u8 : Clause_u8 → Cl_u8
  | [] => ⟨0, 0⟩
  | l :: ls => addLit_u8 (ofClause_u8 ls) l

theorem addLit_mono_u8 {g : Table_u8} {c : Cl_u8} (l : Lit_u8) (h : CSat_u8 g c) : CSat_u8 g (addLit_u8 c l) := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨x, t⟩ := l
  refine ⟨i, ?_⟩
  cases t
  · show ((c.p).testBit i = true ∧ _) ∨ ((Nat.lor c.q (Nat.shiftLeft 1 x)).testBit i = true ∧ _)
    rw [tb_or_u8]
    rcases hi with h | h
    · exact Or.inl h
    · exact Or.inr ⟨by rw [h.1]; rfl, h.2⟩
  · show ((Nat.lor c.p (Nat.shiftLeft 1 x)).testBit i = true ∧ _) ∨ ((c.q).testBit i = true ∧ _)
    rw [tb_or_u8]
    rcases hi with h | h
    · exact Or.inl ⟨by rw [h.1]; rfl, h.2⟩
    · exact Or.inr h

theorem addLit_hit_u8 {g : Table_u8} (c : Cl_u8) (l : Lit_u8) (h : Holds_u8 (value_u8 g) l) : CSat_u8 g (addLit_u8 c l) := by
  obtain ⟨x, t⟩ := l
  refine ⟨x, ?_⟩
  unfold Holds_u8 at h
  cases t
  · show ((c.p).testBit x = true ∧ _) ∨ ((Nat.lor c.q (Nat.shiftLeft 1 x)).testBit x = true ∧ _)
    rw [tb_or_u8, tb_one_u8]
    exact Or.inr ⟨by simp, h⟩
  · show ((Nat.lor c.p (Nat.shiftLeft 1 x)).testBit x = true ∧ _) ∨ ((c.q).testBit x = true ∧ _)
    rw [tb_or_u8, tb_one_u8]
    exact Or.inl ⟨by simp, h⟩

theorem ofClause_sat_u8 {g : Table_u8} : ∀ (cl : Clause_u8), Sat_u8 (value_u8 g) cl → CSat_u8 g (ofClause_u8 cl) := by
  intro cl
  induction cl with
  | nil => intro h; obtain ⟨_, hl, _⟩ := h; exact absurd hl List.not_mem_nil
  | cons l ls ih =>
    intro h
    obtain ⟨x, hx, hv⟩ := h
    show CSat_u8 g (addLit_u8 (ofClause_u8 ls) l)
    rcases List.mem_cons.mp hx with e | hx'
    · subst e; exact addLit_hit_u8 _ _ hv
    · exact addLit_mono_u8 l (ih ⟨x, hx', hv⟩)

/-! ## Resolution on masks -/

theorem pow2_of_and_pred_u8 : ∀ R : Nat, R ≠ 0 → R &&& (R - 1) = 0 → ∃ u, R = 2 ^ u := by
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
def low_u8 (c : Nat) : Nat := Nat.xor c (Nat.land c (Nat.sub c 1))
/-- `x` is a power of two inside `c` -/
def single_u8 (c x : Nat) : Bool :=
  Nat.beq (Nat.land x (Nat.sub x 1)) 0 && (!Nat.beq x 0 && Nat.beq (Nat.land c x) x)
/-- `a` without the bits of `x` -/
def drop_u8 (a x : Nat) : Nat := Nat.xor a (Nat.land a x)

theorem tb_drop_u8 (a x i : Nat) : (drop_u8 a x).testBit i = (a.testBit i && !x.testBit i) := by
  show (a ^^^ (a &&& x)).testBit i = _
  simp only [Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases x.testBit i <;> rfl

theorem single_bit_u8 {c x : Nat} (h : single_u8 c x = true) : ∃ u, x = 2 ^ u ∧ c.testBit u = true := by
  unfold single_u8 at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hx0 : x ≠ 0 := fun e => by rw [e] at h2; exact absurd h2 (by decide)
  obtain ⟨u, hu⟩ := pow2_of_and_pred_u8 x hx0 (Nat.eq_of_beq_eq_true h1)
  refine ⟨u, hu, ?_⟩
  have h3' : Nat.land c x = x := Nat.eq_of_beq_eq_true h3
  have := congrArg (fun y => y.testBit u) h3'
  simp only [tb_and_u8, hu, Nat.testBit_two_pow_self, Bool.and_true] at this
  exact this

/-- resolve_u8 on a variable that is positive in the first clause and negative in the second -/
theorem resolve_core_u8 {g : Table_u8} {ap aq bp bq u : Nat} (_hau : ap.testBit u = true)
    (_hbu : bq.testBit u = true) (ha : CSat_u8 g ⟨ap, aq⟩) (hb : CSat_u8 g ⟨bp, bq⟩) :
    CSat_u8 g ⟨Nat.lor (drop_u8 ap (2 ^ u)) bp, Nat.lor aq (drop_u8 bq (2 ^ u))⟩ := by
  cases hv : value_u8 g u
  · obtain ⟨i, h | h⟩ := ha
    · have hi : u ≠ i := fun e => by subst e; rw [hv] at h; exact Bool.false_ne_true h.2
      refine ⟨i, Or.inl ⟨?_, h.2⟩⟩
      show (Nat.lor (drop_u8 ap (2 ^ u)) bp).testBit i = true
      rw [tb_or_u8, tb_drop_u8, Nat.testBit_two_pow, h.1]; simp [hi]
    · refine ⟨i, Or.inr ⟨?_, h.2⟩⟩
      show (Nat.lor aq (drop_u8 bq (2 ^ u))).testBit i = true
      rw [tb_or_u8, h.1]; rfl
  · obtain ⟨i, h | h⟩ := hb
    · refine ⟨i, Or.inl ⟨?_, h.2⟩⟩
      show (Nat.lor (drop_u8 ap (2 ^ u)) bp).testBit i = true
      rw [tb_or_u8, h.1, Bool.or_true]
    · have hi : u ≠ i := fun e => by subst e; rw [hv] at h; exact Bool.false_ne_true h.2.symm
      refine ⟨i, Or.inr ⟨?_, h.2⟩⟩
      show (Nat.lor aq (drop_u8 bq (2 ^ u))).testBit i = true
      rw [tb_or_u8, tb_drop_u8, Nat.testBit_two_pow, h.1]; simp [hi]

/-- Linear resolution step: the first clash, positive in `a` first. No clash keeps `a`. -/
-- The first test reads all four masks, so the kernel evaluates them here and no chain of
-- unevaluated clauses builds up.
def resolve_u8 (a b : Cl_u8) : Cl_u8 :=
  let c1 := Nat.land a.p b.q
  let c2 := Nat.land a.q b.p
  cond (Nat.beq (Nat.lor c1 c2) 0) a
    (cond (Nat.beq c1 0)
      (let x := low_u8 c2
       cond (single_u8 c2 x) ⟨Nat.lor (drop_u8 b.p x) a.p, Nat.lor b.q (drop_u8 a.q x)⟩ taut_u8)
      (let x := low_u8 c1
       cond (single_u8 c1 x) ⟨Nat.lor (drop_u8 a.p x) b.p, Nat.lor a.q (drop_u8 b.q x)⟩ taut_u8))

theorem resolve_sound_u8 {g : Table_u8} {a b : Cl_u8} (ha : CSat_u8 g a) (hb : CSat_u8 g b) :
    CSat_u8 g (resolve_u8 a b) := by
  obtain ⟨ap, aq⟩ := a
  obtain ⟨bp, bq⟩ := b
  unfold resolve_u8
  dsimp only
  cases Nat.beq (Nat.lor (Nat.land ap bq) (Nat.land aq bp)) 0
  case true => exact ha
  cases Nat.beq (Nat.land ap bq) 0
  · cases hs : single_u8 (Nat.land ap bq) (low_u8 (Nat.land ap bq))
    · exact taut_sat_u8 g
    · obtain ⟨u, hu, hcu⟩ := single_bit_u8 hs
      show CSat_u8 g ⟨Nat.lor (drop_u8 ap (low_u8 (Nat.land ap bq))) bp, Nat.lor aq (drop_u8 bq (low_u8 (Nat.land ap bq)))⟩
      rw [hu]
      rw [tb_and_u8] at hcu
      simp only [Bool.and_eq_true] at hcu
      exact resolve_core_u8 hcu.1 hcu.2 ha hb
  · cases hs : single_u8 (Nat.land aq bp) (low_u8 (Nat.land aq bp))
    · exact taut_sat_u8 g
    · obtain ⟨u, hu, hcu⟩ := single_bit_u8 hs
      show CSat_u8 g ⟨Nat.lor (drop_u8 bp (low_u8 (Nat.land aq bp))) ap, Nat.lor bq (drop_u8 aq (low_u8 (Nat.land aq bp)))⟩
      rw [hu]
      rw [tb_and_u8] at hcu
      simp only [Bool.and_eq_true] at hcu
      exact resolve_core_u8 hcu.2 hcu.1 hb ha

/-! ## The clause database: a binary trie keyed by `index + 2 ^ D` -/

inductive DB_u8 where
  | e : DB_u8
  | n : Cl_u8 → DB_u8 → DB_u8 → DB_u8

def DB_u8.get : DB_u8 → Nat → Cl_u8
  | .e, _ => taut_u8
  | .n v l r, k => cond (Nat.beq k 1) v
      (cond (Nat.beq (Nat.land k 1) 0) (DB_u8.get l (Nat.shiftRight k 1)) (DB_u8.get r (Nat.shiftRight k 1)))

/-- A node whose new left (right) child is evaluated before the node is built: the trie never
holds a chain of pending updates. -/
def DB_u8.nl (v : Cl_u8) (l r : DB_u8) : DB_u8 :=
  match l with
  | .e => .n v .e r
  | .n a b c => .n v (.n a b c) r

def DB_u8.nr (v : Cl_u8) (l r : DB_u8) : DB_u8 :=
  match r with
  | .e => .n v l .e
  | .n a b c => .n v l (.n a b c)

def DB_u8.set : Nat → DB_u8 → Nat → Cl_u8 → DB_u8
  | 0, t, _, _ => t
  | f + 1, .e, k, x => cond (Nat.beq k 1) (.n x .e .e)
      (cond (Nat.beq (Nat.land k 1) 0) (DB_u8.nl taut_u8 (DB_u8.set f .e (Nat.shiftRight k 1) x) .e)
        (DB_u8.nr taut_u8 .e (DB_u8.set f .e (Nat.shiftRight k 1) x)))
  | f + 1, .n v l r, k, x => cond (Nat.beq k 1) (.n x l r)
      (cond (Nat.beq (Nat.land k 1) 0) (DB_u8.nl v (DB_u8.set f l (Nat.shiftRight k 1) x) r)
        (DB_u8.nr v l (DB_u8.set f r (Nat.shiftRight k 1) x)))

def Good_u8 (g : Table_u8) : DB_u8 → Prop
  | .e => True
  | .n v l r => CSat_u8 g v ∧ Good_u8 g l ∧ Good_u8 g r

theorem get_sat_u8 {g : Table_u8} : ∀ (t : DB_u8) (k : Nat), Good_u8 g t → CSat_u8 g (t.get k)
  | .e, _, _ => taut_sat_u8 g
  | .n v l r, k, h => by
    have h' : CSat_u8 g v ∧ Good_u8 g l ∧ Good_u8 g r := h
    unfold DB_u8.get
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact get_sat_u8 r _ h'.2.2
      · exact get_sat_u8 l _ h'.2.1
    · exact h'.1

theorem nl_good_u8 {g : Table_u8} {v : Cl_u8} {l r : DB_u8} (hv : CSat_u8 g v) (hl : Good_u8 g l) (hr : Good_u8 g r) :
    Good_u8 g (DB_u8.nl v l r) := by
  cases l with
  | e => exact ⟨hv, trivial, hr⟩
  | n a b c => exact ⟨hv, hl, hr⟩

theorem nr_good_u8 {g : Table_u8} {v : Cl_u8} {l r : DB_u8} (hv : CSat_u8 g v) (hl : Good_u8 g l) (hr : Good_u8 g r) :
    Good_u8 g (DB_u8.nr v l r) := by
  cases r with
  | e => exact ⟨hv, hl, trivial⟩
  | n a b c => exact ⟨hv, hl, hr⟩

theorem set_good_u8 {g : Table_u8} {x : Cl_u8} (hx : CSat_u8 g x) :
    ∀ (f : Nat) (t : DB_u8) (k : Nat), Good_u8 g t → Good_u8 g (DB_u8.set f t k x)
  | 0, t, _, ht => ht
  | f + 1, .e, k, _ => by
    unfold DB_u8.set
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact nr_good_u8 (taut_sat_u8 g) trivial (set_good_u8 hx f .e _ trivial)
      · exact nl_good_u8 (taut_sat_u8 g) (set_good_u8 hx f .e _ trivial) trivial
    · exact (⟨hx, trivial, trivial⟩ : CSat_u8 g x ∧ True ∧ True)
  | f + 1, .n v l r, k, h => by
    have h' : CSat_u8 g v ∧ Good_u8 g l ∧ Good_u8 g r := h
    unfold DB_u8.set
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact nr_good_u8 h'.1 h'.2.1 (set_good_u8 hx f r _ h'.2.2)
      · exact nl_good_u8 h'.1 (set_good_u8 hx f l _ h'.2.1) h'.2.2
    · exact (⟨hx, h'.2.1, h'.2.2⟩ : CSat_u8 g x ∧ Good_u8 g l ∧ Good_u8 g r)

/-! ## The certificate stream

A block is a number whose top set bit marks its end. Tokens are read low_u8 bits first, as groups of six
bits: five value_u8 bits and a continuation bit. Token 0 ends a derived clause, token 1 is a new premise_u8
whose 28-bit code follows, token `v + 1` refers to the entry `v` places back. -/

def rdv_u8 : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, s, v, _ => (v, s)
  | f + 1, s, v, sh =>
    cond (Nat.beq (Nat.land s 32) 0)
      (Nat.lor v (Nat.shiftLeft (Nat.land s 31) sh), Nat.shiftRight s 6)
      (rdv_u8 f (Nat.shiftRight s 6) (Nat.lor v (Nat.shiftLeft (Nat.land s 31) sh)) (sh + 5))

-- The test on the resolvent makes the kernel evaluate it at once (a tautology is replaced by `taut_u8`).
def join_u8 (acc : Option Cl_u8) (c : Cl_u8) : Option Cl_u8 :=
  match acc with
  | none => some c
  | some a =>
    let r := resolve_u8 a c
    cond (Nat.beq (Nat.land r.p r.q) 0) (some r) (some taut_u8)

def KEY_u8 : Nat := 262144

structure St_u8 where
  db : DB_u8
  n : Nat
  acc : Option Cl_u8
  last : Cl_u8

def St_u8.ok_u8 (g : Table_u8) (t : St_u8) : Prop :=
  Good_u8 g t.db ∧ (∀ c, t.acc = some c → CSat_u8 g c) ∧ CSat_u8 g t.last

/-- The tokens of one block. -/
def inner_u8 : Nat → St_u8 → Nat → St_u8
  | 0, t, _ => t
  | f + 1, t, s =>
    cond (Nat.beq s 1) t
      (match rdv_u8 8 s 0 0 with
       | (v, s') =>
         cond (Nat.beq v 0)
           (match t.acc with
            | none => inner_u8 f t s'
            | some c => inner_u8 f ⟨DB_u8.set 20 t.db (Nat.add t.n KEY_u8) c, t.n + 1, none, c⟩ s')
           (cond (Nat.beq v 1)
             (let c := ofClause_u8 (premise_u8 (Nat.land s' 268435455))
              inner_u8 f ⟨DB_u8.set 20 t.db (Nat.add t.n KEY_u8) c, t.n + 1, join_u8 t.acc c, t.last⟩
                (Nat.shiftRight s' 28))
             (inner_u8 f ⟨t.db, t.n, join_u8 t.acc (DB_u8.get t.db (Nat.add (Nat.sub t.n (Nat.sub v 1)) KEY_u8)),
               t.last⟩ s')))

/-- All blocks. The test on the counter makes the kernel finish a block before the next one. -/
def outer_u8 (blk_u8 : Nat → Nat) (NB F : Nat) : Nat → Nat → St_u8 → St_u8
  | 0, _, t => t
  | f + 1, j, t =>
    cond (Nat.blt j NB)
      (let t' := inner_u8 F t (blk_u8 j)
       cond (Nat.beq t'.n 0) (outer_u8 blk_u8 NB F f (j + 1) t') (outer_u8 blk_u8 NB F f (j + 1) t'))
      t

theorem join_sat_u8 {g : Table_u8} {acc : Option Cl_u8} {x : Cl_u8} (ha : ∀ c, acc = some c → CSat_u8 g c)
    (hx : CSat_u8 g x) : ∀ c, join_u8 acc x = some c → CSat_u8 g c := by
  intro c h
  cases acc with
  | none => simp only [join_u8, Option.some.injEq] at h; subst h; exact hx
  | some a =>
    simp only [join_u8] at h
    cases hb : Nat.beq (Nat.land (resolve_u8 a x).p (resolve_u8 a x).q) 0
    · rw [hb] at h; simp only [cond_false, Option.some.injEq] at h; subst h; exact taut_sat_u8 g
    · rw [hb] at h; simp only [cond_true, Option.some.injEq] at h; subst h
      exact resolve_sound_u8 (ha a rfl) hx

theorem inner_ok_u8 {g : Table_u8} (hprem : ∀ code, Sat_u8 (value_u8 g) (premise_u8 code)) :
    ∀ f t s, St_u8.ok_u8 g t → St_u8.ok_u8 g (inner_u8 f t s) := by
  intro f
  induction f with
  | zero => intro t s h; exact h
  | succ f ih =>
    intro t s ht
    obtain ⟨hdb, hacc, hlast⟩ := ht
    rw [inner_u8]
    cases Nat.beq s 1
    · simp only [cond_false]
      generalize rdv_u8 8 s 0 0 = r
      obtain ⟨v, s'⟩ := r
      dsimp only
      cases Nat.beq v 0
      · cases Nat.beq v 1
        · exact ih _ _ ⟨hdb, join_sat_u8 hacc (get_sat_u8 t.db _ hdb), hlast⟩
        · have hc := ofClause_sat_u8 _ (hprem (Nat.land s' 268435455))
          exact ih _ _ ⟨set_good_u8 hc _ _ _ hdb, join_sat_u8 hacc hc, hlast⟩
      · cases ha : t.acc with
        | none => exact ih _ _ ⟨hdb, hacc, hlast⟩
        | some c =>
          exact ih _ _ ⟨set_good_u8 (hacc c ha) _ _ _ hdb, (fun _ h => by cases h), hacc c ha⟩
    · exact ⟨hdb, hacc, hlast⟩

theorem outer_ok_u8 {g : Table_u8} (hprem : ∀ code, Sat_u8 (value_u8 g) (premise_u8 code)) (blk_u8 : Nat → Nat)
    (NB F : Nat) : ∀ f j t, St_u8.ok_u8 g t → St_u8.ok_u8 g (outer_u8 blk_u8 NB F f j t) := by
  intro f
  induction f with
  | zero => intro j t h; exact h
  | succ f ih =>
    intro j t ht
    rw [outer_u8]
    cases Nat.blt j NB
    · exact ht
    · simp only [cond_true]
      have h' := inner_ok_u8 hprem F t (blk_u8 j) ht
      cases Nat.beq (inner_u8 F t (blk_u8 j)).n 0
      · exact ih _ _ h'
      · exact ih _ _ h'

def empty_u8 (c : Cl_u8) : Bool := match c with
  | ⟨p, q⟩ => Nat.beq p 0 && Nat.beq q 0

def start_u8 : St_u8 := ⟨.e, 0, none, taut_u8⟩

theorem refute_u8 {g : Table_u8} (hprem : ∀ code, Sat_u8 (value_u8 g) (premise_u8 code)) (blk_u8 : Nat → Nat)
    (NB F G : Nat) (h : empty_u8 (outer_u8 blk_u8 NB F G 0 start_u8).last = true) : False := by
  have hs := (outer_ok_u8 hprem blk_u8 NB F G 0 start_u8 ⟨trivial, (fun _ h => by cases h), taut_sat_u8 g⟩).2.2
  generalize (outer_u8 blk_u8 NB F G 0 start_u8).last = r at h hs
  obtain ⟨p, q⟩ := r
  simp only [empty_u8, Bool.and_eq_true] at h
  have hp : p = 0 := Nat.eq_of_beq_eq_true h.1
  have hq : q = 0 := Nat.eq_of_beq_eq_true h.2
  subst hp hq
  obtain ⟨i, hi | hi⟩ := hs <;> simp at hi

end CC8

namespace CC8

def blk_u8 (j : Nat) : Nat :=
  (cond (Nat.blt j 24) (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x402a1d8c1002a402a1d8410029c400987650400a5000001f040261d8c10019802a615010019002a61481003dc0361d501003d40321d501003cc02a1d501003c402a1d481003bc02a1d4010028403ad9541001fc03ad94c101b00cb65604064032d950101700cb6520400e000b96570400be00b96530401c0321950100500a86540400e400b76500400e20b90087650040000003f0402a61081001a003ad91410019803ad90c100000027c100cb6440400aa00b96470400a800b96430400a900875460400a700875440400a500875420400ac00765460400aa00765440400a8007654204007a00b9633040000000f04021d8cc1001e0021d4d81001d8021d4d01001d0021d4c81001ec01d94c8100400eb62504000000df0403ad88c1001a002e589c10019802e589410019002e588c1001b801d94901001b001d94881001e40390c941001dc02d0c941001d402d0c841001cc0290c941001c40250c941001bc0250c841001b401d0c941001ac01d0c8c1001a401d0c8410019c0190c941001940190c8410018c0150c941001840150c8c101f0054321040000006f0402e584c10000002bc100875120402001d9448101500432170404c010c84c10000000bc1007650204030018840c100a006210104020010841410060042103040100108404100000033c10032103040000008f0400001fc1 (cond (Nat.blt j 2) 0x1009d032e606010049832e14601004a832dd4601008d4321d4601008cc2a1d46010068c32d946010068432d90601008b421d506010099032e4c601003f032dcc6010089c21d4c601005c02a608601003d832dc8601005cc32d88601007fc21d486010059421948601008901d948601003b032dd4201007dc321d4201007d42a1d42010059432d942010058c32d90201007bc21d4c201004fc32d88201007ac21d48201004c421948201007c01d9482010079421d44201001d003fb7041001e003fb2d41001d81c003b72dc1001b803b729c1001b003b72941001a803b728c1001a003b725c1007b8032ea5c1007b0032ea541007a8032ea4010018003b72141001e80372e101001e0032ea141003d0036a6101003c8032a6101003c002ea6081003b802ea6001001d0032e9d41001c8032e5c010028403a61d41001fc03261c41001f402e61d41001ec02a61c4100e00fec650403003fb18c100a000005f0403b719c10048803fad9410048003fad841002f03f803b2d881002e83f003b2d801002e0032e99c1002d8032e994100300fe96504013d0f400eb96104013b00db96504013900ba96704013700ba9600400c03b218810050ea00eb8610400c298032e194101312f00b98610404402a618410050a000cb7650400c02e9d9c100d12700b97610400af00c87630400ad00c87610400ab 0x100e9d94c8424100e94e9fd0c8424100e8ce9790c8424100e84e8e90c8424100dfce8590c8424100df4dfd50c8424100df8372e620100ab83faa620100ab03f6a620100aa83f2a620100aa03b2a620100a98372a620100a903aea620100a8836ea620100a8032ea620100db0372e5e0100a8c3f72da0100da032e61601009e032a6160100d9032e5d60100ca43f61d60100c9c3f21d60100c943b21d60100c8c3721d60100c847b832e1d60100bfc3ea1d60100bf436a1d60100bec32a1d601009ac372d9601008fc3f619601008f437219601008ec36a19601008e432a1960100ca032e61201008e032a6120100c9032e5d201008ec372d920100c8032e55201008c02a615201006d832dd520100b84361d520100afc321d520100af42a1d5201008b432d9520100bc832e60e010088832a60e0100bb832e5ce0100894372d8e0100ba832e54e01005f032e14e01007e02a614e01005f832dd4e0100aa4361d4e0100a9c321d4e0100a942a1d4e01007d432d94e0100ae832e50e01005b032e10e01007a02a610e01005b832dd0e01007ac32d90e01009dc21d50e01009f81d950e0100ab032e5ca01009c4321d4a01009bc2a1d4a01006fc32d94a0100a9032e50a01006d02a610a01004e832dd0a01006dc32d90a010098c21d50a01009a81d950a01006c432d8ca01008f421d4ca01)) (cond (Nat.blt j 4) 0x100ea3ae5d824100e9aea5d8241010a3b61d82410109bb21d824101090e87e61d824101088dffa61d824101080df6e61d824100ca3b72d4241010a7fad9424100ad7b6d94241011bbae59424100c83b72d024101087fad9024100ab7b6d902410119bae59024100fb8dae61d9024100fe7fad8c24100bd3b72c824100bcbb728824100fcffad88241009ffb6d88241010e3ae58824100f80cf661d8824100fafad94824100fa7ad908241011af990c824100f97fad84241010b3ae58424100ed0cc661d8424100effad94424100ef7ad90424100eefad8c4241010effac84241010e4997b6c84241010dffa884241010d7ae484241010cee5c84241010c7f9884241010bcaa7b5884241010b4ac3b1884241010acea7ad884241010a7e98842410109fa988424101096e98842410108cfaae588424101084dca1d88424100ffff948424100ff7ad48424100fefe948424100fe7a948424100fdedd48424100fd7d948424100fcf9948424100fc6d948424100fbff908424100fb7ed08424100fafad08424100fa7e908424100f9fa908424100f96e508424100f8ee108424100f86dd08424100efe5d08424100ef7d908424100eef9908424100ee6d908424100ede9908424100ed65908424100ecfd508424100ec79508424100ebed508424100eb59508424100eafa8c8424100ea798c84241 (cond (Nat.blt j 5) 0x1015bffad94e41011abfb72ca41011a3b72e8a410119bb72a4a4101193b7258a41016bbfae58a41016b0fc7b6e58a41010fbb71d8a410128bfadd8a41012b3ae5d8a41012aaea5d8a41014b3b61d8a41014abb21d8a41014a0a87ae1d8a410149aea1d8a4101491286e61d8a41010b3b7254a41010abb7194a41014affad94a4100edfb6d94a41015c3ae594a410108bb72d0a4101083b7290a41009b7ae1d0a41011bfa61d0a41011b6e61d0a4100fe3b7190a41013e7fad90a4100e97b6d90a41014fbae590a4101182e6190a410139118661d90a4100fcbfb2cca4100fabb724ca41008dfae1cca41010e6e61cca410139ffad8ca41014bbae58ca41012d90ce61d8ca4101387ad94ca410158ffad0ca4101587fa90ca41014ffae50ca41014f7b610ca41014eeea10ca41014e6e610ca41014dfadd0ca41014d6e9d0ca41014cee5d0ca41014c6a5d0ca41014bff990ca41014b52a7ad90ca41014afe990ca41014a7a990ca410149d3b2e590ca4101497ad50ca410148ee550ca4101486a550ca41013fe6150ca41013f6dd50ca41013ee5d50ca41013e7d950ca41013df9950ca41013d69950ca4100db3b72e8641011b7fad94641011affad90641012cbae59064100bd7b6d8c64100d8bfb72c24100d83b72e824100cfbb72a424100cf3b72582410129bfae5824101290ba7b6e58241 0x5c86502c101c85485d82c101bfd085d82c101bc1bf485d9428101bec85d9028101be485d8c28101bdd085942c101bd5485902c101bccc85902c101bc5085882c101bbd085842c101bb4c85502c10159bfb72ea4101593fb72a6410158bfb725a4101583b72a5a41013bfb6ea5a41014f3b72a1a41014ebfb71da41014e3b729da41016a3fb25da41016994d3b725da4101693fae5da4101689387b6e5da4101683faa5da41015fbb6a5da41015f3b2a5da41015ebeea5da41015e3aea5da41017ebfb61da41017e3fb21da41017d9483b721da41017d0db7fae1da41017c8dad2b7b6e1da41017c3b6a1da41017bb72a1da41017b3aea1da41017a959ffa61da41017a1597b661da410179958fee61da4101791587ae61da41013b3fb72d641013abb72e9641013a3b72a56410139bb72a164101393b7259641018bbfae59641018b11c7b6e59641012fbfb72d241012f3b72e9241012ebb72a5241012e3b72a1241012dbb729d241012d3b7259241017fbfae59241017f1187b6e59241012bbb71d9241013cbfadd9241013c10efb6dd9241013ebb65d9241013e3ee5d9241013dbae5d9241013d2ea5d9241015dbb21d9241015d0bb7ae1d9241015caea1d9241015c13b7661d9241015b93aee61d9241011dbb7255241015dffad95241016fbae595241011c3b72e8e41016e8fffb6e58e41))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x76db90ac101ffae5b90ac101b8258f90ac101ec6db98ca8101e8a1db2cac101e821db28ac100183074cb92a04076797cb62a04076587cb62a040763a5cb62a04076195cb62a04073f85cb62a04073d75cb62a04073ba4cb62a04073994cb62a04073784cb62a04073574cb62a04073354cb62a04073173cb62a04072f7f543cb62a0407624bb876ba2b0407b6965ba2b0407ef843ba2b0407ed743ba2b0406b7987b62b0404b1874b62b0407ac963b62b0407e5a43b62b0407e3943b62b0407e1843b62b0407bf743b62b0407bd543b62b0406a7987b42b0407284a1876b42b04077c963b42b0407b5743b42b04047b87ba62a0407b143ba62a04047787ba42a04077296ba42a0406fa876a92b0407a9743a92b0407a7943a62b0407a5743a62b0407a343a872a0407a143a962a04077f43a752a040669874962b040667873962b040779843962b040777743962b040775543962b0406e263f876942b040771439752a04076f439652a040639879642a04076b439642a040635879632a040767543762b040736765437652a04067da6cb61a04067b75cb61a040724965b61b0406ac425876b21b040627873921b040625879621a040728437651a0406a4876cb0b040731721cb0b0406a03f9876ba0b04072d921b50b0406f2961b20b04067a876a90b040727721960b040725421960b040723 (cond (Nat.blt j 8) 0x7adbe92c10018e7eb6f54b040064bae5ba92c101f8372b992c101efb727992c101db76e7992c101eeb723992c101ee371f992c101896e1f992c1001827987e64b0407b2dc5e64b040761db6e54b040063eae5b952c101eb373ae928101eab73ae528101ea373aa528101e9b73ae128101e9373add28101e8b73a9928101e83739d52810018a1b6e654a040061ca1db2d2c101eda172e128101eea972dd28101ee2172dd281001835a9cb64a040060cea32d9281001831a7cb64a040060be5f2d928100182d87cb64a040060ae972d928100182995cb64a0400609e172d928100182575cb64a040060e16c61dae92c10018365af876b94b0407b1987b64b0405ab87ba94a0405a987ba64a040060ba1daa52c101ea61e595281001837eb6f43b040732dc7e43b040061f2e5b90ec101cbb71790ec1001822876cb3b040062ca172e4e8101fa6a32d8e8101f9e9f2d8e8101f961f2d8e8101f8e972d8e8101f86172d8e8101efdd72d8e8101ef6932d8e8101eee132d8e8101ee5d32d8e8101da661ed8ec101d9e61ed0ec101fa15861dad0ec1014fe1ee98e81014f61ee90e8100183896ba43a0407e073d876943b04073b879743a040739879643a040060f151d94e8101f96d97a8ac101f8ed93a8ac101afb72f94ac1001828b96e52b0407bdb64e52b0406b8dcbe42b040525b87e42b040665 0x1759631a05b9c294c860157c1be01cbddc5ea5efc193b3ed00db983056d12c119803f6e5013612fd0fd9858042a1486010a8543806616d0ac1985b62b06616d92c1631065c94c54dd886816700a85318041d908601859643a0538fb6590a410a8643806a3f65a810018aeedcfbab040062b3b73ee6c10018aadcaeb9b040062a3b73e62c100eaf2bf6e2810018a4dcaeb8b0400628b72ba62c10018a0dceba8a040079061fb73b2628100187cdceb98a040064d0187adcea98a040061e372ba5ec1001876dceba7a040061d373ae5e81001872dcea97a0406bfb8ea97a040066eb6e7f9ac10018beb97fe6b040066dbae7e9ac10018aeeb7fa6b040064f21ff6da81001864dc9ea6b040066b9fcf6e7a9ac1001860dc7ea6b040062c365fa9ac10018aec97ea6b040062b2e5fa9ac100192ed87ea6b040064b321fa9ac100192aa87db6b040063ce9f72da810018f10649a1f72da8100192487dca6a0400648a1f725a810018eb061f2a5f2dac10018e9063faa1f2dac10018e7063f01879987cb6b040063ea1f2a5a810018f8061d661ee9ac1001923eb6fe5b04006487adbe96c1001968b96ea5b0407fadcae65b0407a9db9e65b0407f6dceb95a040062d6a72d96810018b3a8cb65a040062c69f2d96810018af97cb65a040063bfadbf92c1001936b96fe4b040063afadbed2c10018e9)) (cond (Nat.blt j 10) 0x158d77eeda96490518c1c432a5d601281aae0bb061e0ea9ce590a810ab0ca943804187e10a985eda94090508c1a33754940b0400620631231b966d087321805cf001d900013ff061cc01d500c10018f90ca962807b6a582410700bd7e1066c10ac53730ca74380493e272c0ca9428076a7992c10118df8d0bc1f32bf6e681064a832a5d20100dba85050c003f6e901769004d060fdc9880509507bd0c974380402a5d0814275a907400ba9750419200050620af7a906533f3f57ed10182b1f7a87b64b041c43f6ea2010f13f55b176d1f9064f800096425056ad4f402d9094166a26a0ea6aa0f873180403e1cd01839621a04c5d082810f8310804033a087430804021d0d010f874380580c874380421d0c6010bf74a962a050914c0f903f7216017f91bd0854218048063e018ec974b62b06ea5d0a4167a6320ca973805ce588681431620b0421cc4201003fae62015fae5d0a415e143973d749652a05d5258ac14f17ef7abe6543090550e582c10fd77d01c901a8ed109914b44643e42fa0a9642805ddc3f290e013224f21326bc19dc1d98193f87a964a04ee421d086010fca74804029d08c101bf418cffddb50d509cfd41ac2a108601065b02a1d0e014efe984209043f29d6010a74208050c800fdca58043f72a2010bd06085ebc70fdb9880418f54a44764343b4728759643a05d4e58ac1 (cond (Nat.blt j 11) 0x172c14cb0b76c1280a87318044f0fec398c007a98817881b326306220b84bc7725ac404ac3f729e0112b1e7069ac18b9060fc4e84ecc6697290076430041d90c20113d00432010448aa3f71a815f15f385c643a069f190e81a5c643a0439829cc82010a53108053998802ec321cc601016d818764242a627a0fa0a54318050dd8868101d8d3cc19ab066dc4dc18630608d8bd666163b0652a312bba9620906a5ad4ac1008543604214c86013419250c97538065d6d92c1062cc708431080550d886c100b654004325952010feb54804573e064a000b9531620b042c032594e013f5ba965290405a30669ee5d4ca410fb0c9754804214c42013ee0b208543180404be12200ca96604193f5bb065d432590e010ca6438054ba9642907b6990a411a37f37efc8da96a0723f69a81dafeb9a0404a74b100fdb8405fe82f019360af3d5882fc3f6e52010fdb958043f6e5e01062065ad49c190195eb51cfb6a58a414432a592010ca9658045e002e590415fb00b96510418f2062d018787e2068d41af0975b21b065d6d0ac16746e4732c8fdb6a0439032190e01864db2b040064a028560ee7f2067850f0e913142c58f026cfd1cf818781b80019e44637b7060b538c025d90c163a00976030419a206ac42f8187b14aac2bc7859d4a0628dd94b429061f4c011d0192407d48e80193c0b36664f8553 0x1066dc1b6d7b90b00c831080429c4c444b4061007310204bec321c4201005a80321cd011672f8063f85d45b0023d67106edc1ba56a367512b52f06285af5df41d8f0ba37d1b112c5ff57f1ff0fc0a74045d858192f32d061f45d1c8dbdc5b194ae86c1652ba0b0419b1787001ba26a007312966e37a064e819383917c19b018543aa5cca4197a643a04186afea642904013f131063d8590006ab0025d88c10ad13f1a513d07f063d3ae5d4a41008c81bac06de99e19a84814901a2262a56a0feb948043fae56010671266c6b0187839ac049ddc01a41d90c6010ac36f1a37af0fe5710ee079749621a047064b8192c00654270520668c4134ba973290520c97318041d84985f029001320e313313a16f135065e0c550828101aa0da001950c4100654330418f82f613d0874108044b04d1dc44b5d8dce5906811c4bc0062ad0dc186b5fb067cc19ff4f52eb17313a00874360497a20c962180558c5437a97b64b044bc4884a02e4512906c065d84ac18feb975209050c5482c1003b039d194188019484c1076065c918aea5d4a4107300480f900325d1010b40c9421806a52d8ac1007d97b9bc83913a04dce13800ca971047cc1a79063ec18ad00a9756041b2647e43a0096525042a5486010a95438057ac032594010fdc658057f442ab482950860176e954b62b040062f03881b3463266c0e3)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x15ac179063447903250c60172700974370402e5d141064848064dc19291bb06c98dc4ddd21b91311214ff74c963a05da1ae03f71d2010659c329d520112827a127ea63109041a21ba7532905d6e98e81401ae24418f1019d96d88f3236e52810f17c025cc4c167aa4c42416a36a10680feb84804c84ba93a0402aa06afc5e19b019a6067f81bb40608018ee3dd0e486c10668ca0c18fb1aa23517c00ea9670418dcb08374063a01ab900a9cda5d1756690668c1af45ad66f26d1ab72b85c963a043fc7dc329d4e01065be9d6d92c175ba64a043fae9e0106acfaea58a41063840067d01baa7f606db8197e1b7543921b043b4192d0ef00eb95505a80aa019f8060b018300e674ba52a0418bd5b9001d0c42010e81dbd613258e81063903f72120172b57f064bc00648859d993ae5cca414bf0bc06d07c317620a0419ec05431080418d2ec3b4027406bac19701625660614a807416e2366f848d180261d041063f458803ae5d414ba0b76e80770c843180419e700c874405e5760e81744b63200ea009bc4f41bd6c5ce529418831a617017117d17e575062e41d05cc19e532f752960b045cc1c45f8196c00196906ced1f4c9ccbc31d086010ae0fdc7580401d0c4012b8e643109040068d818e20087431041984d84e8c84ccc3faea201066981a77759621a0418a50feeba974904006ae92dd0 (cond (Nat.blt j 14) 0x4389eb018703ee069b819a05602e60a0517320a05dec32144201859431a040062a818b253a4bc22c641d9581a2f01f44f2062b83fae920152562906ce8196900ca018a84e00fdc438041a23062bc7d42fe990c424136e3aa12f062a83081a2053c5c19b07f6013cc31ea008ec2e41bf23723e60ba01d2e98a81a74b62b041b320a006587aea50a41eba9609046e90c6582c1019b57ac29d0860106dbc1b6d52c0ca86180402a1910123627e19fd0b016fdf8418a31c1b7d06dec19b1065cc0329d50100ca850054f59949ec32150e010a8431806617992c10ac00187b4ff061cd5d48a48a92947d80329d1811b70ca4318050c5d82c100bbc1c370be1fc733723071a46f57841a6306fe418653dabd8b56d4b0a9643805ad1ac0182876ecadb98a0419710659c1b604ef22387a963a056e888c6ac1d47e819361c7d81dc7b84b94d13c17c9bb8329d06011ef13f417620a04ea84f421504201068ddd52486c175a963a05400b986d02a5886016a7068e41bef060ec1a9d1aa1e674a952a057a8025484c11e7068f5e6e513c1332341317c19e175a964a0402e106bd81c290b01ee7256f50649c1967065f46bd6cc1aaf00ca976045a8193a0a406d6a27fa00c9644046161f258e81064c09a970953fc067070800060acba87b63b04fc81dc1aed7018fc00aec6a59f43258c6017f4066d81c34 0x59e56e41a2d00e896b89c19d01a26281bf584a962a059bc1882c09984c83290c2015e85b66a61ae068a8a902a59520143f2a454a962a0422af069f1a0bd0a700ea6e5f996c1607d150dd86c10079c1a70063e81b682240ca84380418d4ac3943063f403aa594133e32406f9419ea00ddc9959a418f7529146801a73063d46063fc192111fd418f1b94e62b041a6a0819b606e9c1d55069c19b16b01a2000dd418fd5a52636670b6063d418ff18f27a43527967b3e1276596ac523f13067500dd098999818f452600c9746045f018fb5a30b4063c43f718a01063f0ca9953c441ba3066c83309dd0c89d99e03909cd35a8a84b62b048ec4b19c400b1063c018f8069b87a16a032a55201a95b62b050e548681108c81b43b3aea59641ba9e65b056a419230018ea063c96c968002d94941233a97b65b0404295ad27700ca7560432950e011fea54b62b059903fae960100d888c18d018612e98a81068ec321086015a85760b273c00a65250419e926306fae5ee9968185c974a046d498968d52e98a810cb5438040068b87d652e98a81163dbafe6b041976001a3326e0ec501c250708cfc4031d91017b43f83f606890bb83b14dd086812fbc7db94a04014c40817b77a120ffc7ba1650868106d8c4f01972001a2d06fd818b95591bb2832d0c6010e000c8644041b7e1899801d085012c1bfa3e8)) (cond (Nat.blt j 16) 0x419bd0678419e306ba41975065b419f900b6325059581932063c1b069d988842ab0c73218041cea00c7434053c90e068003e92b76bb593601a73066d57fc1a3306aa41ae5067d55fdce594a810a006a8819e606be8706f80dd8db0ab41a62141bf9068a0412774a961a04bf458c321d060132b6ec2302ea4ec0126ab0c04b01622e506ab9ba8ca4ba08b93a80425d7992c106ee8d981a3c37006af819ee00cba930446e72e54e722b32613d13e1600cba73804388873a942a05994006ae819ea00c873604321d0a010c8321804ab85d832ea0e010bcba9e64b060ea50a8163e001ab30678c3fae5e012e333206e9818b24e66622751e5ced8ac11b62bd00ed01ab006780a89a98bd4bd92e0ec8bec1aa42f9067f832e1062c11f19802a1d0a0102e5f992c106284325d0a0163c00ebc1cf727d6a1074a45f819f52bc7e37f328bc079cbc46eceb41c3306cbc1a7f0699c6f01d2b062cc8072ec1937771063a4192522ca5c964a0697258e81a7c964a069f258e810b00a73218044ccae019f4060f1d4e486c11ed1ea2b300ea01bff069801c2a2761755ee1b82f5738854962b046e06e86e518ded46f00175068b0acdee802619041067ac1abf7bd0b707490192d0649418ed063ad6e49f00261844106a801d07c4b66a08aec284ae81822067f8cf02e00068a56dd6cd4d4a9826b10b72bf (cond (Nat.blt j 17) 0x4a070f802ea1c0106cbc02a1cd013660729c2a0c86010678c408da9a7bf4007ea5fe6ec0a8721804043a065a0196634d9ced8e8660ed8ac137aa5c983a0404353790c19633643b30709c32a58e017c04352e9281af55eb06ea4c8dc9c27650709cd892b5edd0841a2f066e41b6748920a800434072950c8dd9c88ba0906bd01b64073d419f43227261b3069c07be9ced8ac17bd503f29ce016e27380c9721804cd6a5ed0ac153633827acafeb9a054dd90a814a6279068a3ae5d524106cfc042c07184be9df97883f71ce0106dfc1d390770709c1a750764a346f064dc1a25067bc1b3f973a42b05ef8ef832594a011a26bf066b41b7f18db81af906bcd09dd6e98a8136a070e72b6e5e810699c68dd6a58a81a75b62b0441a4001d32069a09b8dad4a94a0ca0d95ca84e01a01a7e06a146fc2069901c3576e5fe4e81dad0006f941abaea5924183a962a0407aaa87b62b05abc321c860100ff5006cb4badbbc81c42bc4c1cfc5251b34f1c7db63a041d30db6fe4b0419b7001da36b206498194c9ee5cc424106fa54a48beea5902413f62bb33a37400fdcb95ba4325cca0106c981d3c0c9642804ca54d418bf2b40a8732805ab019f63f2063f8cdb2a76dac110cdc1a3d2acb97e63b06a5ed8ec12fe06f840067f81aee06ca08edab9d52582c100fb8af1b801d360606aa6a206780019084c1 0x5de81d70069b9b88e07807907791791667e0c762180429d8860133a7741c1c4788ee9089fc9ef93f819b20e806a800329cc8106ee41ec1839009652405ce81bfa75a942a047fc6ddfec1d81afd2ed87a942a061729ce810a43a57a70047662a03a87f233a011fc1db536d06b8ccf83d81d7e5b15bf00a753104eadfc03c93889f8efc1a6267e1b27e806be01abe1b3a96b42b04047c067f001d88481076c4da5db41aa3327621a04018c84c10a45f1095bce981c6966b35f07c47b4773f53bb011e0d99da81a01abc1c86bc06589fa90e9e0a900ea637051d4eec1a773b906b865ee8ca8173c060b0cbc1ab62004750a806e941d3d068ec1db15b1074d81a35076ac1dbb36376706ae41da32801d8c8810763218041f81a7d069ec60c96328042a58ca01064edf8c2896c4ed41f81abb46f97ba43a04ec9ee9cd81ab0329a97b43b04056437b070f9682a5ad0ec107a33046b3e93af001d7a07f06df01df1066e01d2d068b19882841c03724327641a041979001cb546a072b41ce1075e19f01b7a00b8647041a3106dd4cddcec02dd91c1068c82e41dae24bf4390c88df02a190a0106c9c64653a972d06abcdbceecac5a2b20c1c37374b97e54b05a069801b7802a5ed52c1ba97549041a3f06dd40072e5188bdc1b3206af0555cb063a93a3839642a04a001ab45f6075b99c81bb42f4541b20))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x4ec41b7c3f106380022d0b75ef00c973004f88fa4fa8fac04bf24b063bc1ce606eec193d1bc0789c1921076dc1e39070cc1de4068bc19f53ad7b106c8cafc18a346926706cfc1b313e3266074b95e57855fc8e8ca48070b41baf32a4bd42143b3690c8ac9d42d57b5684f841bbd3e932d3ea06de5cf2c8681062f13918981c38069a802bd062841ce406ee4193b070c419f352b46f06294ca41bbb10ca8c88caceb01b77974b52b041d64062ebfad482410719c03e432c32d0c74318041af932d721061dd9d404b83a67aa1c9b91a818a032f4293303316fe3e2332012dc1e313a507684182b060a41d780639c192142a5eb076ac1865065061a518418f906ea41b37076bc5074981c25060bc626d012d8e901afa33a0e906f98da81d7e241e3042909642180401908481076a0186257806098f85ff8ad01922061a01af4067b97c0ca01894d908681063dc1c211fa75c963a049a0182a0c7620805bafae508241316420a04bc048cfc078c1b2957d060e46c09a804ae0e106ef81d6f075c41d76362077d0df1e801af2069d01a6e077a9ba17a9a068b9407e4dc6a44051c1c7e06bb8eedfe040ba36847006db803a991c197ba42a041a7001ff53bcaac1a6f6ab012a81de65e661a81b9103783eb3ec4a8074b01b7a0703fb67c6ea3fc06bc1ff214e50ac10fd3f0012a01bb8075a41a68376 (cond (Nat.blt j 20) 0x418b30728ca072ac91c1e02bc8d5bdc1b7b183b0406d84186b72175ba42a041d4c801c7c06da81872759640a0400ef0a23b72fe759642a04186f001ce00757e23bb231001c6f06c8428d7b402d8c901001d644f9074f01c6d068bc67b3070a54ec1af1070b418ab071ec01948041072881dfd069a002d084c11460719cf95fa402dd89c100b7213043941cf10739456e73a40e60bb3ae4f3471437013d01d37071a002e189c1077e01a6300b8213041c62068a01cf93e07e471e078e81922064d01bee065c14e87bcbec1e36078c0192e281cee0738818eafeb9829056e588423fb27c3f32e7327065acb993bceed0cd1b404f06205b8063a01ce0073b0ef9f88fee5cec86c119fd43f720e0127600c9830057e660ec86c13390a8310804cc17a4ee90b4bb119cfcc006e80fadcc0cbc9d804e9075813541e31064acedc1b2f2c18ab2b6859621a04643908d846d97b86f40074f939c1cee453063dc1be3065941c3b067f41e2f064a4ed54bcbc01e250648c9062a47901e2b6f96f71d4d41b6d6fb2b47b906cacfc49c8c65882811f227638af01c3057a5326fcfeb93290509cfa41b6f4615a5973ba2b04ba018a206c900074e938c1b693b11418a56f72b006094d3c18f3073a81bbf065847814ac1c37067e5ed41c3106ec4cb9fa4f9d68cfa0fcc1be108cc08accd9c841bb5063840327330 0x10dc8548043fb216010dc85380419ec064c214e58ac13a106b94e8800a706191706b981abc6f42365bc728070d0647e53a076f81bf47a24a91418300c1a645f05fc111dd182612d8ac14e5001c60079b01dbc0ff7f04e44a643e6e2017e50f538c1a356217e51a7014e1307adc1a7c091e94d81c7a7a42ee07ab9e99098182a370364076f0d941c3e47906ae01ae0074d01ba24ea06df8f1b106c987014dd206addbbc8c41eb6069fc1d3e06ac41abf060fd09418294b906eec1daa06094b0659d0b40399094157e10cfc8cdbe9ba0a883074c81be04e876c4f2070c10e0fec1ab82351b42360759d3981b76feba96904006ad0182843a4b05b042333b72206dd16d81d654f21fc06ad801c19637e706c9c1b21068cc1bed06cc41c655f52e9093952bcdfc40019feeb9f64b05edc1c3b014c0ff8182206de8fa4206dc0cc41a221a17bc014bcff4182106dcc1d60067d65ee992817aa17f7ba014b4806ab41ab73fb7ff06dc41c3d07a0076420041a3456e56c17d06c901aee0718018be070d1f881ca26b62e20c1b76feb97490529cf90406dac18755ef0a07bb0fb025d6d8ac1352ec187d0018aca97b62b05edc3dc0526075c4fd1fe01b6a071e91078c01e2b068f01a764802e484c10f5481ea8079f5efc02d0844138025084c10064201041c323b600b43150558d5858d41af906b8c1c35)) (cond (Nat.blt j 22) 0x4991fc4be29d6d8ec1073e2125d4e813fc3f6001ead06be01abe06ca01ca44aa46d4b2a74b52b0508002d484c14f707480c8819a4323071801ca43f4001bb14644ad46f1f1067fc1eaa06aed29c1af54af0b74b000187871688e077d54b81bf606ed01e6506ab019b45e65e4067b9ae0d304c819e66aa3ee193dd9a0b62e063b819a806f925ed086810649c02a5c4810ca9718043729c6014fc001df006cfc1b6106ddc1cb3064c41ca7060d41cf542e101c690a97538041fc187a063a01bb806ef8186c40bea9d6d0ac1001ded16f753a42b058ffb29d924166806390e063981bba433063f8006dfc183166b072bc0078e419e25b2066a01a3606a801e3b061b105760feca88054841be906e9c1bbd0dc8518058641ee9063f15981e77060981d90420107642080539c3a25d6d0ec1859721a07fad04241feb4209041b3406cb039418ba06ec002ea5dc1160a75b41b0509d3a83729d6010dca8580729f90ac185a721a0404f306eec1baf077ac1c6f070e41be3079ef2bae62810feca48043fb29601101e2e0789c1a6e065d968019b07fc67a4b20c8063b1fd92e44b01b22c87e42b0400799dbb01ae406a0f2066999a92d92d42c9df81b2a001bfb078e41c33079981de506ed41c73070fd7fd7f41eab06dbd1fc19a566766d4aa0d88d9a52c12d5ea41aed069fcec4ed8290c4201001bb3 (cond (Nat.blt j 23) 0x16f70b86b5070941c75079914b13e91070d42070bd7c429c1cf15f307f07be81b7506cac1b653c1d770739c1caf0fe075fc3073cd1bd184dc93fd1b82a45078566001cf0063a15c018e2070060002941f51853d41a6d069ac7975b63b041a44060e019e0eca7629052a83729d20156c002a5d520133b063a818bc070a005ed6ef0fec988041d3a43f4f74390fe6f80640fec84807b25d4a413f0066f0fba12a5ce815650dca848040079bc19e507bdc1d75060bc4b41804b018b50a97438041c20063880073841bf142f0768c2a81df60668c1921dcbfeab05df8706d901afa14182a071d9d4ee8ac10819e15eb074f4182b06dcc1cbd367001d30075901cb4071f03ac1d6c975ba2b050bd943442e01de81cbe43a754ba2b053a41ca9438530001d7c0a3075981d32772181e6c071e04072f0a9106a02a300dc754041b3fdc7fa6b040060845001d2e2b97a806cf92a56900069d419b75e1006521004182006da01cb233c001c69069bc1a6b27a150bc18a95a1fea6209046bcad5fc85180062a54c52e93b01dbc075cc1e819c19a3062ccb074a4ad41b2f47a7fd26c7a326d00e6525041c6e5e015fe81a68071990b0c87adfd96c1062946bf27add2817ee0dc94380407640dc5438049af73ee968126b01d94af43710c601774626001979072ec1ef3067b41b2b06b8447f33f0066a50941c7d 0x106a900064b41cbf071fc1c695e3072ac3c58dc38c2d81d69074d5bcc1fa1071941a7b73b4f8401f3a73f0680e40fa0fb0dc8528041ae6628068a81b2e06af0c56f32720193456165d0e811a165cc681101f64076a9f90186a06ee837210e01c8eb94a05ff8bf02901e65064981c7443b001bb306da51e0ef8efc016f427067c01c72013a802a5d4815ac0e40e56e685a974a06169d0e8106aa00074f41f75069bc1f2e7019210639c18b906d8e165d0a812782616a5ce814e40e05a7018a829c1d26070d818fe5b4071f01d3a07dc81a6c72c4e96e40e26280b4079ec1c3a7d1d100639018be06fe01bfe06d801b2a276073901c28074f11d880719029818f81c60818b6062981afc06bc01c6a001d3727a539742a04c063eb27add6810dc953804014e8ce841e363a2071953d804250f7071901e35001d33062f41b3906fc57fd5fc02a5cc810a529d4ed8ac1eca760905ad818ac53a742a041d2d0dca53807adfd92c1caeb75a0405fb079981e018ef5a50be6bb073dc1c27071b41d2b07d8c1a3d6fd4ba6b50b35f90a5079b01c7b079a81c2b0728505325205c1c3b0ad201c355f71c02dd88c15201e8543729ce0106185f9cac41cb362b62f10183f06ab41cab2c19c3c72badd2810609837290e0101ea81a10998990a805f5281c7b063a42b41e6607257f0719dabc1d2507cf41a37))))) (cond (Nat.blt j 36) (cond (Nat.blt j 30) (cond (Nat.blt j 27) (cond (Nat.blt j 25) 0x41d611c1d79068ac26776ad797997a40678181d78068a81cf4065b01817068982b41cfc073c84881eeb081f3906e801aa86ba6b81205eb0fa4e2001d77068a41d75074fc1f7467b069bc1b730799c196b075cdcfc02e990c15e64e2072893c1380257b241cb06726a80f90a106fd81bac5e75a04ef001d71072854d13841da5076ec19690648401908441071881bf42e0072072b83c0196207107006c019cc19676d2068841a6b0798c1e650a807ef418b9074ad9c43f42071c41c6b074b5ad41b730768c1927001ce600ba877041fbd062dcf076fc1d2966f07b881d23074e41aff07cf41f6e065e403aea1415e306a801d6c206062e01a6e074a81b240be0c2a41ae2081bf006e992d4fed2f40060f43078001f3a07dac19625ea07b073d800a607700ba845041834001d3306be41f375a207da0021d0c8156c075881dc1ca46660a557006fa82912e01d24001c77528574076d7fadcca41115a90c5942c16543109041b66074800062b401d0c4c1069881d364b706de818320b806d001cfb07ad12e8ec81d40101cf2008543406e614ca4107eb00068dc1b3b0659c1f2f06294507aec1eb90729d6ec3d18f446f37272ad57b063ad5e8207e8cd069fd1d40069060b01820124471061a01d366ec068060a83e72bae12810019ea06d901a6c67a063b16bc1bfa222060b805ab985b43b041efb (cond (Nat.blt j 26) 0x10738819780ba654807fa9942410090649c1d7907cc81d735ee6ad073c41929101c6107194de418e9075edbe41b750f40f3066f41cfb1819e1074841ef20fe2baea7f65b0418fcb9ea74a041db3017ad1b4282a181924075c3add4ca416a9073b41d634e2078cd2ac3c019b9073df73faea81066f01cfc07bb41a7a0f92b5fea65290449802e994810f9001ab106a9579806b86b607ce81e7617d62554a0819f062865101ad41f3962477776b076cc1de707cec1ea56b3066b41d3d073f5790fac1aa316b76d1d7c8ef01ffb5e54610f20a973180446dc670081b3415d077c80070f41c2f063a6e1398ac1076a8013e081c3b070cc18e70618c1fc04f71eb43e06fb10f4006e84193d072842a5d0a01320001e7d6ab6ad079b45d01f7006cbc6073d41cbf5bc623068c41ae306eed888193f071bc9d42a5c8601b97e42b041c696e9dcbfe4b05287cb42a041cfd01aa81b2a07dac1d22079d81db007cb01f2e079a05bc1ba6068e019e2064d029d90e01294b17d4372616010fda758057d57ee9f725a810719bb2590a415f8001f606a46a2075d01fa707c981e726a00086536042a14ca0100a8534057cc1f7b07294994506c852e82f045aedcfeb9a041a780dc9838057c099c1bff001a205ac27136a071c000758c1d65075e57b5cf458373fae281dcfb98a06e17992c163406be00065b41858 0x41b65072c55b119018716a50873208052e82481d7007d845b5f4fa017a06c85a81ebb2a58a4167f4f95a7001ff500eb943041bac07fb41fef6f84bb06ab828b1073f01cec071e0f075b0e5e51af0a9751804bf82070dd9fd5d41d332e12cc00286006ab019ba079f002e5c9c1071fc1f145d9028107c0739003fa514107cdcafe9b06a72d0a811ba85a921a04fe6172d0e8156d074ac01cc84c1b97e43b042a5cca010019fb067fc1d39064001fe1272073882838073b81f2f069a04ecd27300fea4507fa995241fea6409041cb70ba65280419aa066c06a41e70078dadd790ac185ba43a041de22eb562073f819b0ea6f43b042e98ca0101bd41f6007d6226e14a407495d12a07acc6e8283f064ec1dad6f317f30ab860a1e81cef073b7add042412af0a974180419ef074b58067cc1d3307c904c002e99081ea6f54b04007ced7f5af11fd8064d81da200eb755041b771802d9504177600ea65704a981b6307eec1a6f0678d8c198189179018395fb071b44a10067a41e670749c1c7f071e5264ba52a076ebf96c1067ac1d29012064c01fb85f76b6077e81de606db825624b836f079801ca2064c96e439d7e1a621001df944192f07edc28335f66b5478073e5e8490778c49019e50748ce067a41d2907be81a2512600fea650455ffb74ea2b06dd398ac146a070e81c6000a5213048078f40)) (cond (Nat.blt j 28) 0x106e919ee5f2d0e810ea001bfe0076432046e0283e0a1e828694b5073a4340dec97429041d6e6b3007b975429047219fc1d3a0a2c0922863907ac81a3801de428760dc9808041b2600b6427059b828ad98b420a0428fd073886ec9754906e5d502412220dc9738041eab973b42b041a306310041f43645bb075e4c9f25f90ec107101dbc1e6d0e8079ad6edafc1d7b0dc97580402a5d5015e75b7060955f46a0182b5b2168073b654ed8ac101dac1fb20f30b31a007ca48c01df1076c41d7b678077079ac1e690b433f1f56c1e7b060b53431241f2d06d6240bb7fd1c50ef0a0dd1d97959c1a88282167907ee86996c01ceb063fc6f773fad6811aeb54e62b0771ff9ac107388012785a943a044e12c01bb4001dbf0cba858047e41a740a901cbc1e3f06f9c1e730a2ac1e61337070cc2ac1f212280768c2ea5d60107dcc1f7107cd81b2017f13f068ebfa98ca416ed97ba63a04712a85ba63a0617298e810a1f81e7a0feb8580419e942c1280ac0ab073842e108601424b8ea94a041e2f06584007e841e38726078d81bbe4b80789018267fc00cb75604ffc1d65079a41e7f070a41ef71fe0bd5a31c1cb9072f4ff9d4e98ac1098f41e6606790000ba742045f59b44bc1d24077eba9fd92c1b9ea75a0400e00ba6218058dc5f45cc007df1bf53801ab30792ea06ec41ba756b15a918a01c71 (cond (Nat.blt j 29) 0x5bedb98371d0e01631065d41d6300283706f901ef20a4a81c260098633041e2b071cc28af0a4b41e6b07edc02d95141070a11e01d7a073f918802194c01749653a041d3e07cd02c5b816a978407bd1f216512509eec4981e750688c07bc1f107de8a845901c81fac06bd14121077d9ee04f437261201070bc1fad07e941b69123078fc9941dc282e2c1a2100854310428a8079b87b428b77b4182061c87c5fc87d41f64068881cf8001de7678121067fc1e6d7b30a29c19c3725d201424973b52b041c31074ddae58958981e71628075941f31ec96529041cf44385b90a96e16bf001de36740a3fdec42876070d595a71f00dca01daf075d725f952c1063062001c335ad07a95aa81da512f074cdba939980a6eca965904181aedb85af41cf05b5001ae907dbc9d81fa1243d81deb3a306cfc1fa3205c6a16d0ec1a85b64b0428e50a1c01c2f075be16990e81721eca6429041be37a50d86438041df8d8fca6a0407aa07aa01f6826f07de81ae200eba95043b81de37a512a12257a06cdc3c428a66c286a441d29547621a04bb98542906e61502410d25026f90759828bc548d19941ebe0699000709428a20a3b41ce532d5ef5fc07bcc1e7157d77f6b01216ae4b8078001c24206fd5d8286507d889a449572271750da97580486f46265fc0fd004310307ad0c4241775073b5100b6423041ce0 0x107bedc8de66f0badcfeb7a041d7a13b01ffc18c1e69072c41eb10a5ad1a81e6107aa48d01fbd2e4071ec1a350769c1d3957f664078fc283006ef48f08f419bf0c1f6d11ed59c8657466c0bf2007fe07cb81881e68072c01eb007ad028ec0a5a91a41e6007aa01ff423307ef0b8d1401e380608058c807bc01eb8072d9b071e81a34076981d3857e663078f8282f06ef08ec8f019befea9629041fa307dac3fadd2017b20065303059badfa9968156ffea63090599a12e98e8101b079841ca907ab5fe4296307a8428a9070fc1ca14a9081a3f681bf9001e240a4f81c3c0a5881c3e3028f56b5681e60072a028e407ad81ef06f8090bc7073e9cb41aaa01fd59078fc1ca707a9c1e3707ad41ef722a07eccae81bf7076bc1d33064e41f6b5f8009752105bffaea54a41739651a041e32074f01bb022f07e89d6e88681075940078c81eb007da90a5fe92941da2078c15d01b2c013078e41ca107f9403725d010dc7548041efd0a4d41c31070cc1ea57eb2770a2ec2939079dc0372a541225181c3400765300420a3a807ea0a1c81efa381e34071f01ea27e82740a2e01df8078b01eaa1ff07ea0abdaa4907d901a32423075e08073b99069f9c85d32d4a81065ef72ff96c1075a01d74524064c8007ae41ea11019fd075bc1d210ba62c84a963a042a58c601632638074cc1f33063b400a4b81de2))) (cond (Nat.blt j 33) (cond (Nat.blt j 31) 0x107a889b41ff62fd070b019f21bd06fd81eaa070a8be820a2e81f287a577c063e01cb80028ae079dd89028a8070b57c855b70cba758055d400a2b01e52801e77079fc1ce70a49c292307bb41eeb0a29828a21001d909010a59188419ee070a81bfc0a5f01c3606fc97bc1c78079d3ae9d8a415b3352d4c070001d81e7c073901eea060c0af029200a4901e600a5f11f41ebc07bc830a3d41cb262c0b662407c91cc5bc427a5769729071992076c9594494285cedd85cf41d70635001e2b0788418a96eb001830074079e81ce207ba0182e2ba07b98287d0a3f81e3e47b07bc09941fee2f507d801f2c40507ca9cbdbbc407ba828ba06706f0e9441faa072b803f99541061f41dbbb74e52b0519d78c1d3206b88072f07c9c2977078ac1a99edd90398e0769c5a00060b01c01e76072f81ee4060a89841fea2f147707ca01f3c0a5d01c703042653cad81ebe0a5e01eb6069d01a62070b81db4075983fc1bee06f6710675776790fec748059f81f7916fec7532904b78007fa41ee10a1e828f7078dc5b81af706bbc1be912457653e0a0f1ba01ca7141a7174a963a041c2a0cba748052a6e9f996c1072f007276eaba7e64b05195cea58a810a4bc1d3d075e5cb5cea4868172d0018210a5a41941e6b072cc1eb70a1b828ef0a5ad1b08d81fbf2e6078ec18231662c1ef307aec1cb9077fdce03 (cond (Nat.blt j 32) 0x1001e1c989b01d43c01f3607ea8025d50414f607bd4c0a1a4dc1eefae550a41078c81de407db848d78860a0b81fa6065b0019040417b3077bdc89d4e586c107dc8371d4e01eb754290429c0074941df17e9539641a041ff20040a184da039d3b81cb7069062844fc1ee332d06f07e84287f07ba41eed0680600658c1d23079d41de377a7e70678dfddee81e2307fc401d509c1085d58881ebc1e700287d07b9c28774fb66d6790018a02b500187f1f800187e0e400187d0dc9818040061ec03b2600100187900dc984040061dc03726001001b7f00db98004007b9c88c00a29d7ac00a2c003aa18810028b000cb8520400a388026190c10028b600b76430400a381bf800a1f403a588c10028bd6330028bc6fb0018640a84af071e09e4282232928186212024706da828b107a90bb8286007aa81eee22d3272ef7b8073902d97fd791598df41a7a11dec1e3406ba85ca9e64b0616a50a81001de1067cc307f062001e3006b992a1c98007ce41dbf067c45e81f41db90f800183e27307ff0c8c4060f03e81e7e2e807fd81b6a282881ee80a2f81eb073f56900dca86041a7385a964a046856f00060ec41c1fd298283707a841ea507b949c01ff93200a2f41f7d07cad2a5dddea1dfc297f069c41cbb0778c1d75063ed45d882812fc52f1a9670071e3b21cca411be07aac0060e0407cd81f01e7a 0x5a9d2c41e6b069b4007fe82a3007cd01faa4367a4060b81a2a0a9bc28227a906606ea01faeeb954090400b407f981fe812c5330a3901f2e07ca81f320690a298eb42a30073f1af01d2c6cf30c941f28081d68078a1efc182c5fb068a0183c079a0283607ee1bb418e60a0f8dc81a19a06ec8b41f22001ec1fe3066841f3906f26c073bc1937075941eb70a3e87dc9fe6b057ae9f2192810c032a58c10c1efe229012b98886f8ddc0dc8fe6b042926ba9fe6b04032a18c1dcfba8a041f3806fb801100a907ef5ac41fbb12152878287b3a200feba404207ee0197607cb8186826106b064b07d41d3a001cef0a2dc1f2107bf41f2507dec1d3b077edec81a217ff5ee067ec182f078ec1e2f0a0a41fa56e00a0c5b63b07bec1c7910bf5ae1acdf980343f94941cee07bf01f2407de9b0a1e0dfd8071e0bdc406c06598197a854ba2b041a77074e41df9067fdae1ff41e2d0a09d92e886816b06b57e3003ec1f6160287537c07be4a54bd028e80a3c8807cdc292607ca428790a7fc28b307bf41f2137924d8818a7177627975a63b043fadd601c8ea97a07faa582410b73ec06ba41d5fa81ea106ce7aa7d92c10ba942804006ed8183c7b10b406b9800a6c01f7d37206ed400f24f9073881e81fac07be0f0a1b0dcc9b837b3079f81ea006da01faa065c01de807ae9be1fcc1f7822dd7992c10ae)) (cond (Nat.blt j 34) 0x4290007fcc8c71d790ac11290a200d16b5720600a0dc29ef075d41a632802a58d0107ec03c8282407c741e324b606ef82a4c86010a58029360a60a38cfa8976f1e10648c2867107069e6e4f90ac1660068801ea43e6081bb44ea069d0aa41aa607dd80072ac1ca92a807dd406c28320a7a85981f6407db028c28e03e7061d5d6508681072a402e508c12a5074901f72066a800a00a2f4f9050a4e8293016356a07ea43ac1ffd075616078ac282f0a79c1d6d068ec20c6ec18fd4af06eddda429e007d8428fb07afc1ebb0a8d49d0193b1fd2a53e107dc41ca527506ebd39400758819f44ac07c9804ad85a963a041bb4766004fd5981fa50e707fe41c5448193f07fec1e270065403041cae07cf01fba07b0a2e0efcc07ce81c64337066f803fa90c107594186c07aec1a310c283775ba43a04fe428300a1b81bb606eb9edd4c4013b56207e8438c1ff506d40e0780a2d4ef01f39241f37334fea96490418a207da0193a076d81c60066e8e8bfa904241075841a2f078841ba507cfc01d48581060e9d6e90681975a41b05d658ca8163ba41a041fba741ba84e33b273a067d8013353a07de42ec1fed0652060700a2b4ed024ee07ca48d0013253907de02e81fec0641c507ff829b607cc01f3807fc0beca964906a5b2d2c1070f8dd81df2073c01d018ea00b9403051bc1f3d0a0b41b73 (cond (Nat.blt j 35) 0x41b7906088186508187a06fdcc0798c1ffd0100a3a82ae307a982ab20a2e069828220e106bd028601a0543961b0418f307fbc1ca5eb9f65b055e41ef6002c4282d3468c1fa90a9c41d3d07fe49075bc03990841067e019fe0f70a994706bd818750618c3fb10e0100e742104186c00ec42304039d49410dc42180419bf006075a05f01f360a1a81f26067e909c2c818ea0050a9a41d350a0a428a50a8d85ec1f7906a941fa10a19d0ec1e3f072ac3063a418620b106b8500a8f0407a9d1e80105e81f7807e8029320a8a83b83b01e64075b819fc073a01caa0a7dc19703be0a0f82828063a018e0076801bec07ea01a6a0a2b019e0072f13901d3a3f8075e17068f01a387a01828a40b04a4531640b041abf07bc418600a8e81aa3381ea50fec738051dc017707dd41f7d07ef42d028f13f857e0ff0a0cc28310739c2a41b028630a7ec1a81e3f642a594e011c1be80a2a0c0d00a5bc1fa20a68419bc072a81d362a74dd4e50ac10a1fc2ad1fc1abb07bb41eb106a959b40285d15ec1fba0fc0a0b82981a419c1e3c0a0c01ce458506f9828a60b10a3b8fd418a35230a080192e3ba0c1eec06a90852b00eca7505aac00670a0f829ef062841eee2148431d90a0117157807edc3e4282b0a3064078e4282d0738530a96528041be20a28829ef07db82b428ea3f100fe64504a80791d72d0a81 0x17f2368069a11a81801d6c06591f06ef828a21418e4062a418bf681cae0dc8508050ca165882814bf07af01f28581b386a66a51e4064d829b7feba929041fe50040a2801c819600789828b46c1d681e80a6801cac00eb980041bb3069bdaa029b4068e41fe3082a2707ff50dc1927002068f01ff40a9b01c018b8061d51b8192800206c06f076c419bb063d01f3d001ac1b87901fea743078801ea8076c001d90d010638d09d5c81cf352d7e95c1de106a9518406c2ab206c1e20a5e81fe407fa028280a2802a630a2b8287a0ab981841faa077804dc2aa506ed018e30a3c81b36007543605f9c314c860106006a881a7406243e501e68064e01c2007bf930cb42180418c03ad084100eb4230403ae49c100eb94504286b06df419f500ea923046068c028b625d46582c198fec5a0437144201c5e421a0400a1ac18ad062a01b2374ba92a046b82670061cc192043c00196d0a7801834362070f509001b207fe01ba40a8e1c0ef0a4b10cc1fe0061bd5c41b7e068e19cc1a24090e818f40fc06185bac1fe84221006ac87a962a050801fe6dcaf98b04007ce10e400a59418f3c8eb97a041fba002a6a07484286f0a2f401d4c94106ff0014c8481079b41f710a18403d21828ba082874062dc1e6c066981bfa07cf0286c0a1e01cf60050a0c42a624469c1fed075cc60a0fc19fd0fc0a9a81f6f)))) (cond (Nat.blt j 42) (cond (Nat.blt j 39) (cond (Nat.blt j 37) 0x41ffa00feca5041cb96b00d84218040361d101d8eb94a0763aa5281066adf9d0a01ffd6a50a7b80309081ce01620a3b02b24077f81abe37c0a6e01eb8076d0e8818280a09019b8064e0eb019ba069c018f862a7f2071a0ea818f706df92881be610f98506da002c837b0a3ac2b23077f429b50a0b4282b062f1881db01963065941cc03fb254107ad81db23a006ba81826073b01c660a089ff19ec19b6064d8ea0ea81b7c4a0066e16f76ba6128106f8c1f310da421804f8a9325ca810040a6fc01429670040a5a000c29b30020a6d004428ad081fbd0ca0101f40a6b01a6a342822064e80181f4f0a2fc2af7077c428ab1f307fc429ab0639850aaf41f37075cc2ab407b941961064e419c1eff0a084f941ab106aec3101dad066d4292906fdc1f3b062c47b41af7c74e52b041ec18b84f1062e4007b3428bd0abd41def1f1075c41951bc1ab3069b42ab90aaec2ab207bf52a4193f07b8c28a907fdc1ab56251e1060981e3f062dc18270028660a1f828fa1267ff069b9fe428aa7fa002063882aef2c1e47bc1ff50a1ac18f006ef43f43069ac193d062c01cef062ed79028a9076a41be30a1942839078fc1b002828ba0781ee07fd01c3e5be07aa81f320a19018ef0730090a2941dc7b428330a1a41bbf062ac79c1b3b07ca41ebf062c818b3062d002028b80761ec0a6901fee0a0c82af4 (cond (Nat.blt j 38) 0x1009743505ded77af61eb9a06dfc02a480c107cd8006e0acb42b2f0ac981f714fd3e10a4c42b690798c28ad0abac283b4b64b50a79419fd1e63f706c84fcea5b2cac185a731a05ddc1f317aba96b20b05cc6582c1001a41d340778028624e0001a41a070a4ac2b63078f428f7079e428270ad9c18650a0065881b2100c5434041afe069b80372940100dc850043fb696010fed8580440018c18828f1079cc292506af41aaf0699c2867065fc1db90ac07095be81aab082a790a1bd2a419790018428f006ab828660668068c1e7806b802a250a0d02abe064a818e74e0065e800600a3bc1fff060f42923141db70739c19af0aa0a1f4192a070a4025d08c10a3b0192e063d0293fae50a410a3950e58868107dc01f7206e88281bc1bbc8b819a00a8841b0283001c0acf429210a3ac1ffb060e42b3b0a3fc2b37078c4287b541cf506bc418ae5028750a0d76bae62810a19819ec1828ae0a1e363ae5e8118361cc601070882afa0abe02af13ba07cf01b664e807bf9d9002e480c1777731920b0405828f90acc41e2b0a3941ff5060cc1aef4740acd4ea42b370a3ec2875060d4ee4ee0ed071440cedcecc361d0e013e5066d81e6c001ba1076d41da50a09c00abd0506fe81b763b20120a3841ff10a10a3d42b2d0789c182f06bac3214860107ee0ee00070fc1eb507aa428230120a5a819be 0x106588369d0e0106bdc036a5d0157deda96590400a90a6c01f720729018a1078e818a90a4b818af002a019c29a13e8065c829af4ed0ace02937066dc1d290a38d2dd2c400a7078c81ca00a3c82aab0a8a82a364ec0085435042b360650a4d4297f0ad9c1fe13e6065c02066d41d270a3852d52bc00a50640a5f81fe03e5065bc2b660acf41fa8078c01c7e0a3c01a360a8a82a340a5a02ba0079e82872471068d2a12d8ec146a4660a6942472064e55f018a54b20a3c429b1078d400a30ad901f6c07ef81c7e061ec1e340628c2928062a400a20a5942b7d079dc1b3b6840c1e2d985b63b041c7a0a3902b24002879066f41ee14f4001fd77829620ade81e740a2f82afc0a4c0fc81e01dc1b340a1e01953d828aa0ad802b3e068c02b3707e88806ba050a1b139d39829f6068b87dd0a1ebcaaaa5ac86c14234b63ae9e8107d881a4194199d0e586c10667bb001ec1f8293e0add81e7006cd01d34153c82b3a0acf02b3307df94a861d2e41b304c2b2f21a0a2e8292a0a7a819aa06e068c0a2320cfe019c18819fcd8ea97a041eb142a001e41f622428b6063f0fec198fdcfe800780a4ec2b73079b41b31074c4037215014ee0acd82b380acbc1f7a526853921b043714c60107cf81a264b306ca82926342b2900753230428b300a7545042e06066894f2a4a810828af063bcfd1f3f03f3001e7e)) (cond (Nat.blt j 40) 0x10cba84804b064a8af000ed0a6c02be807b882b0293a063b819a206eb829e400652110429f50a5c429f30ae901fef07ed419c297b0a2ac2b7c064f8292b0a79c2933541620b042c81e6e1c1eee0d841080420a7ad2f13d418f0078ec19a80a2f56bc18c18a34b54b6003a429f007ec92ac19ed0d975480418f4ed97329041825849731a0400e80a4b01e680d8431805cd8ec74a07639d52810a78c03fb1d41fe7532904007ff01ffa07fc81cb80729829260a4910f82981a6007d981c2207fd840c00be07494286f07dc4292b00296a065d9dbd2ac2aa1069b028b00a2a81961074f9dc01935002f02baf072dc1c3d073ec1e6d0b00a4a4307c8d2f400bb0aee02b6b0a9801f6a079981cb40a49829200aafc1a6c341fee070f830aeb81cb6070f01cfa079b0292807c892f363add2810ae5336fd0a3d529819e9002f02e429680a1e0192b0a8f02a684fe63a6b80a8f81e0297c102a28067a01d3a0ac0a4a93a0193163462976c1c25d08601d8ea73a042838336002e41d429650a1d428a30dca838051c01a64a83b62b041afd4a20d8321804806bf8196cd8e973a076bb25e81065ec2ac283ce97f54b0400b20af241e3a072a028fa069802ab30a3d81d780a8c82a340a8f8a06e0a5c82baa07a9029a83ef77e065e480a1f11ec1a3eecafb9b04b474d8eca7a051bc1af60a6b8547b (cond (Nat.blt j 41) 0x44b429bc582b3e06ab81f647eb0add82b2f0a6f81ba2d8ec75a07b1fe9ac1068ac2b760acc55d8eb95a0510a6f41e6f0adade8c1f3b00e65450428e80a5a029ec0a8881ab80a5e828f60a3d01ae80fc778076d363aa56811828fb0abb01e7995ba64a04ea0283c77f53ba62a048066f81d028a7d8eb53a07ad7d92c10029b20a38829e607c00ba95706a56d92c10a0d294ed8ac1770839542a0419b706d0a28363a94e81ea5f64b040063ec2979532060b41aab0ab8028e90a3bc1d7d561060ac182c003ec19fb0ad982b21064a029ac063e8293a0a6a829f40aef0283607f910ec19b8066cc19274ef067fc1e6c5310a3b81aaa0740a3a001650e10ec8538042b2a06db036150e01003dc2d829ba07dd81e6e075f858429340a3d019e1742960b0419ee066e4215082011fa06da000f40a68c28b30ad0730ae901966081e6b077ac1d7b072fc29670a4d5b805a01ea507cec2961003cc2c829b60afc16066f42b01c81b82bee07ba02932648c8292c0b9068c03fb662010a49c2af85030acfc2b2d07a8c1aad754b63b042a320a7f81cec0a4e17a828340a5f82e17a418284bf077801aa00a39028be06a003c02bc29b30afb53066e81bd60a4a41a2d0b60a4942af64828fb06a842beb07b942b7b0a4bc293d063c419a5101f35073a428ed23e070f41e730bd079e41efd0798439436a5d201 0x107980d883982964072d81ca233c57e37c0a29028220eba738041a2c07684196b3220da9648076a794ac1005b85bc5b41a370aec029f20a6e803299581fe65329041fb2065b003f2984106ca55ac2c7c0a294287d0a1fc28610759c233a0ae06abc0743a61b041d31073a54b029a5daeb74a041b305f2163074a01ca6524005992cd2d01ff90a6cc0165067e81965075801c2607bd829ea06cc1e981860065ac282e072c01ce256d06dd0006ffd498cac1aa90058c2bee0afb01c3807ea01fa6074f0ac428a00a0c81ee0130065936badd681066b8dcc1962069c4197e065a152a58e810da5318043729520106fd8013e0f70fd0a8842c3907ccc2aab0feda48043e83fb6a2010a4a40372908100dca52040372a08106ba01bf606ea01bf006ba82b700adb829bc0a6901a2873a063e42bef0af8818c2074c828760a0a01ee4064e82e96ac1bf2064fc1a3e004e029e7064bc1a380c20a4c56bc2bf90afdc2bf00a084283b067d579c192c0e3004dc192e4a707f981ee2075d92e018fd4f5001ba90a6c56b01a39069cc00ee0b40a6c018829e67c206ea01a385ab069c801371340a795e6c19330a78c28f30af9019a60f30a7ddd0ad9763a5d68107ee81eb61cde818f606e9363b2568112c076d7fa5cca41062e83067ec19e9fe97429053b93f92c400a2c01d6ee97f64b05cc8012e130))) (cond (Nat.blt j 45) (cond (Nat.blt j 43) 0x1069a81a65066e56841ab100ba213042c590e886c1006b46a82a3b066a41bff08543080419b60a9b02ca407df81c3e1680a7a02a380b1a82bc2c610a1c85dbb69d8a41072d7fb1d8a410a2a81a645b652b3b80a1b36bb1d681076a419b206ad57b419e20da5438041beefca7629041bf30f90fca538050dd8428153a961a041db400680297d06b94ab41a780b1842c3f0b0e028690a28c1a3d62f066b1eac017f0a8b8293e067c4207bd81e76078981d6a0a7c829e076b1f307cc01fe60a7b0017e13d0a9842c7b0e1069a02c7907dcc29bd0a8b42bfb70906cb4296b077fc20aee41f2f06ce42abf0aaac1d796770a3842a2b067d96ac18b5068881e6d0a5c4017d06cb0296a077f8187d00a9757041fbb0a6f429e113b0a8fc2c790bf0699829e907f9c1fe357d081a3136c065f41af506b8428af0a2cc380017e06ca8296616e0a5a029ba1680a7802a3e0b1d81faa0a6e050b4066981af60788023ee0a2b83cc3d02a7c0a5b8187e0acfc007394f881cfb06ebf67add2815a10d94218041cb957b5260759c1cb10a2fdefc07e37ed0a5a82b3b0140a6ec1a6053c4c2a77491068d050a78ca065dc28b10a2a41d61101d3f00a97440419f200a9540041aa358036356106ae01a2c005c82bad07f841f2306cb41b2b075ec2ab30a9fc29ff56066b0a2c428b566a062a429e506adf6bae5e81 (cond (Nat.blt j 44) 0x41cb773107f942a6506f941fb30b1ac297b0a5a429630aadc1dbd07cd42aab078e42af90075321041a3143121dd5d4ed0ac133907cbc1f2d07bf41c6507bec1f210a79c3f41eebecfb98a05be01efe0a7803d4365cc60107c8c1a383fd06bec30749c1aeba8db75a042c02a81a364c3007a828fd0a2cc1aee064a019f6002caa07480c57f007a02c3c0a4ec28a306ef429730aabc1f2d0aa8c1e310abc41a2a62307f941caf72907ef42a3d06eec1fab0a9ad7f97f41b770a6cc01e81e70aaa82a760a8982ce207fe01fbc1a61a00aa0b30ad803fb612011a400eda870429f80a7a8c880372108100dc85204c982be5071e03c81ca2070d81c7c0afa41942a760a9d019f00bb070e03b419019e268cc570aba828f2548c1d4f58ac14c029951413c1a7957414cc3b69d82411b100da756057b8fc1b06bb81a36070b95d54ea58a81006f47802aa00a4f85f02a6c077e81dfc0a9f95d002e5d1c1d9eb75a041e829340d954280436948601070a81cf0155a6e5fd92c15e712b06ff43b294e0153a942a0401b55605610ec95380401b31b61b20aae82a6607be02bf4060b15c41cfa3fa06de03b150e010a5ffb3e9968106dc028e65b5060a41e620add429a4001fe70a4dc1b29069a169c1cf75b5006c81c240a8f82d03b1d4e0107f8c29001ad066e82a3e0a8f02aa60b19428e00a1d828b04ed 0x41dae07be829f046d7342b5007f02a6f5828b76370b1c01ff90738dcf41ff1102ae70a0bc29f906bcc1f232670a7fc1cb1067e41cb50aeac1b39686e878c7902ab10c361c8601074c0292e06adc1af5072c81cb606d817c86d86e07842a260a9c02ca6071c81c3807ce01ef807ec91ac29ee2b3732007e828b56350b1b81ff707385cec1fef0a9bc2c75078d41e3d2e3070dc28b3007e530a2d18d01bee07ef02c741c2ba80a9b029f60a7c860a69029720ab81c909f01f3e0b2a42ab4069ac1a6607c801b3e326081e62074d82b22007e1207eec60a9ac28b36330ae9c29f10b1cc50a5c5c8c2ca8069a81a6507bfc1bed0a68c2abf07cf42a7d0a7d49ec2af927706ad82b2d0b0fc2a750a9ec1be50a59c1beb0a5b42c6c0a5ac1ff5072fdce41fed0a9b42cb50b2c0292b0a38428fb6a7073f41b7d0bd6b40acd41ab46ac0a807bd4369d4e010a7a98b9cb9fac36a596013a8da9e42b0401f40a7c428af62f0b1a01ff1072edcd41fe90a9a41fb70b1bc1afa6f30b1ec1efb07ce48fc2a790a7ddbd41c310abd41fab2772a8007ccd0a2b98b82c6707fc01cba73407fa02a6807ed828640b1b81e7a101af96f30b1e81f3407cc82afa07ce0019504c10a7ac1b2f1210a9dc015084010a7d81f226f20abe81c2e0abc8307ea10cc1d782a519bf08007c07cc1e772828ab62b0b1901fed)) (cond (Nat.blt j 47) (cond (Nat.blt j 46) 0x10abc829ec07288ce8406ef01ea2071c97ed9d41c7808b941a2a0ae06c941d91cc1b3a00a2fca96cb0b041ea2079911c42cfa06c8d1e41a280080a7dc1bbf06cd6ea7d92c1fba9609041aa10798402271052600b09c1ea60b3c01cee0b4802aea0a3881bfc06fd198829b20a5d9da02aee074c01f6c0ab881e700acc0ac4cd1eb41a2406cb830a7d01bbc06ccbeea59241003079e8bb59b4af0022408dbc1f6507cac29e706d841eff0a8a41c610088dd0b1dc28be0a0818f81cea76407fe02a782c1a2006bf41cbc072e8607aa8207d901c7a06d801f200a8a06b429f6072e01c601be07ce81a7507ee87811945101bb400888507aa5c07f9428bd0b1d81e65662666082a277b806cfc1da700885b0a2f18f02c7507ff81ce876207fd8906bec1cb823906fb81fe406c9c29700b3a01cac1bc1be0c1bb206fd02976661665079904067f81cba0a9d81eba072d98fc1a73463081bb00a7f198dca5e941efe0a7d00220202aeb6828bb63b0b1d01ffd0739dd841ff50d7881ea7067f41a6c5a906cbd9a001ff081ea6642a2a5771e5007f980a2e58e42c7207fec1ce573f07fcc606be01cb5067ec1cb70aba41cb90a9cc2ca906fc41fe10a0c42bad0aacc2a710a7ec1af507c941b6326906ced7d42a21706e41cb31bc1bb1e51e41e60a8a45101d330a4c41aba0d8f81b246620a5cea1ed0ac1 0x50d41b2242f6720adc41ff526c27b07b2a9072b5aac193600a0610a8c01bf806dbbeea58a4100521e109842a7e0aad01b670a0908801b2b0b5b9e882836073d82af0078a90c81af60769829740a4a81afd06bf81aff01d2600c1b660a08c7fc1b2a07edc1ee70abd42a7d0097421041e2822243006bd02ae60769088c2972004701ebd004141cea00307bd40082c3b01823a0b1b42af10a8fcdd42bb306dac1b6707bbc28e507c8c1e770a8cc1b7722a07ec41f6107b8450a9dc1ffd0788c7e48980088f028260020b48c0548dc30b1a82aee0a8f0dc82bb206da01b6407cc828e207c809c01e740a8c01b7422707cf8a8616590a810122354c2cfe073f01dbc0b0d41eb4081e7676e079e81e780a3a029700a3e028f00a9902ce00b2b42af80ab907d028ac07aa018b926e0a6d85e029f4079802a2827f302afa079d01be407aa81c7a072a82d28060d988cd881be6072819f4a2ed068c81b2d0b647b07e06d8802344820a8b429f7181ea707cbc2a2753d26d7ad27e06f94e011233076e82cfc0af882bb607bf01db806d8003eea5417ab60da4d9c1b3d06f8c1bbb98b421a056ac02e615410a7f41f2b06efca07fcc5cd1d42d2d008bcd0acd002dd0981076e42c2e07ab42cf70a89c29f10a2941ea107ca42a21062c94dc99de9c1bbf202d2907fc402d908410a6b85c01db60aaf02cee) (cond (Nat.blt j 48) 0x10710b681ed02868074a01b790a0d88c82b220a981a881b7e07c900581bc1c09c82b774fd0aaa42c780a9fd306de028350aac41fe10b5fdecc28670b3f56c08c41c2107b9d5e18f9ae82ce3202b736a81770ac8c20b4cc29ad2260b4a9180297512e72138006e549c5806f482d7e7b20a1981d2606b8c1b770a0d08c01b3b078e04b440658002a588810a68c186f1b40768dbec1e6b4b10ade41b7d0a6e6e5fd96c1001ad226e541b01bfd0b5edebc28630748c1ae006dd028310aab41f3b33ea96cb5b041ee40829a0061b01da04ae001a41a9326c06dc8282f0aaac1fbb075e48ac1b361e473e63a072dc026c3c1a1226b381a41bfa06dc4282e0aaa81fba075e02d787ac0a1801d2006af42afa0a1f02d21074998b41fb8a65b63b050c42ab70798c58840cce81ee14b0072d65cf2cac1075f17b97c82f40065268241b6e0a0ac2ce5064dcf80297b06c802d802c19099c194e06db4282a0aa981fb6075d02d747a80a0f02cf20b3902d281fb3bf2ff0bb00a063349981902a731c1b6c0a0a42aa507ed41d730b5cde9c283b0b3c48942ce30afd42a630a9fc60b49c2d250a6842cfe0a5a5bd4407aec7e9ab826323be06bed0d01a731e40a2ac2b671230090620633099480b3f429680a4b81b6b0a0a02aa407ed01d7222406cbc1f320b5c9e98283a073e82af40b3881a3d06c8a10e486c1 0x400c20a307be000c2a670030a9d80082c25001ac9fc1a050a7c83081e0027e2a006306706a07e0a7cc2cf423f0aafc28f707aac1ebf062841c310ad8c78c2b65073d4eb42d7b73d0a68c2d38077e42d610acbc2a3f0a7c403ed91c17210b6a81c2e07bd01ce45a3073a9b9c1d0cdc1a7c12006ddee5fed2c14e406eac007a06107b06427d081882daa06e8c37be0a1801c2e0739028720aaf08f02ae806db01b6b074c81fec069981daa079d97f82d3e077801e645fc001e82ab53b207d941ba901f07806227b781e5c06e84283e0aae81fea076a028f207a982da87bc0a1c01d3006bb48e81b650b19d6241c2a07bc01ce029b8c2a50860107aedecc1ea70a694292d0a6b4031d0941009742704025cc9410ab901c3c077880371d1015fb0dc4308041b2d633543760b0428bb63a181c3f06e852d400705da273))))))

theorem ok_u8 : empty_u8 (outer_u8 blk_u8 49 700 50 0 start_u8).last = true := by decide +kernel

end CC8
private theorem h_7 : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H4]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute_u8 (g := h) ?_ CC8.blk_u8 49 700 50 CC8.ok_u8
  apply CC8.premise_sat_u8 (g := h) hp
  · intro r hr
    have v18 : CC8.value_u8 h 18 = h 0 1 2 := CC8.value_turn_u8 h 0 1 2
    have v564 : CC8.value_u8 h 564 = h 2 3 4 := CC8.value_turn_u8 h 2 3 4
    have v1383 : CC8.value_u8 h 1383 = h 5 6 7 := CC8.value_turn_u8 h 5 6 7
    have v1400 : CC8.value_u8 h 1400 = h 5 7 8 := CC8.value_turn_u8 h 5 7 8
    have v1656 : CC8.value_u8 h 1656 = h 6 7 8 := CC8.value_turn_u8 h 6 7 8
    have v1691 : CC8.value_u8 h 1691 = h 6 9 11 := CC8.value_turn_u8 h 6 9 11
    have v1724 : CC8.value_u8 h 1724 = h 6 11 12 := CC8.value_turn_u8 h 6 11 12
    have v1726 : CC8.value_u8 h 1726 = h 6 11 14 := CC8.value_turn_u8 h 6 11 14
    have v1929 : CC8.value_u8 h 1929 = h 7 8 9 := CC8.value_turn_u8 h 7 8 9
    have v2202 : CC8.value_u8 h 2202 = h 8 9 10 := CC8.value_turn_u8 h 8 9 10
    have v2476 : CC8.value_u8 h 2476 = h 9 10 12 := CC8.value_turn_u8 h 9 10 12
    have v2492 : CC8.value_u8 h 2492 = h 9 11 12 := CC8.value_turn_u8 h 9 11 12
    have v2748 : CC8.value_u8 h 2748 = h 10 11 12 := CC8.value_turn_u8 h 10 11 12
    have v3294 : CC8.value_u8 h 3294 = h 12 13 14 := CC8.value_turn_u8 h 12 13 14
    simp only [CC8.pins_u8, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · revert h678
      simp only [CC8.Sat_u8, CC8.Holds_u8, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1656]
      cases h 6 7 8 <;> decide
    · revert h789
      simp only [CC8.Sat_u8, CC8.Holds_u8, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1929]
      cases h 7 8 9 <;> decide
    · revert hl
      simp only [CC8.Sat_u8, CC8.Holds_u8, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1383]
      cases h 5 6 7 <;> decide
    · revert hr
      simp only [CC8.Sat_u8, CC8.Holds_u8, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2202]
      cases h 8 9 10 <;> decide
    · revert c0
      simp only [CC8.Sat_u8, CC8.Holds_u8, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294, v2748]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert c1
      simp only [CC8.Sat_u8, CC8.Holds_u8, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
    · revert c2
      simp only [CC8.Sat_u8, CC8.Holds_u8, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1691]
      cases h 6 9 11 <;> decide
    · revert c3
      simp only [CC8.Sat_u8, CC8.Holds_u8, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2492, v564]
      cases h 9 11 12 <;> cases h 2 3 4 <;> decide
    · revert c4
      simp only [CC8.Sat_u8, CC8.Holds_u8, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2492]
      cases h 9 11 12 <;> decide
    · revert c5
      simp only [CC8.Sat_u8, CC8.Holds_u8, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1724]
      cases h 6 11 12 <;> cases h 5 7 8 <;> decide
    · revert c5
      simp only [CC8.Sat_u8, CC8.Holds_u8, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400]
      cases h 6 11 12 <;> cases h 5 7 8 <;> decide
    · revert c6
      simp only [CC8.Sat_u8, CC8.Holds_u8, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18, v2476]
      cases h 0 1 2 <;> cases h 9 10 12 <;> decide
    · revert c7
      simp only [CC8.Sat_u8, CC8.Holds_u8, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18]
      cases h 0 1 2 <;> decide
    · revert c8
      simp only [CC8.Sat_u8, CC8.Holds_u8, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1726]
      cases h 6 11 14 <;> decide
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

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.main h_1 h_3 h_5 h_7
