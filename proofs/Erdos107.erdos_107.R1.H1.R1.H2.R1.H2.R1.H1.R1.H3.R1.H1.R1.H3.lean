import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-! Split the case by a decision list of fixed values: part i assumes that the first i - 1 listed
conditions fail and the i-th holds; the last part assumes that all of them fail. -/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1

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
  h 11 12 13 = true ∧ h 11 13 14 = true →
  ¬ (h 1 2 3 = true ∧ h 10 12 13 = true) →
  ¬ (h 1 2 3 = true) →
  h 12 13 14 = true →
  h 2 3 6 = true ∧ h 9 13 14 = true →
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
  h 11 12 13 = true ∧ h 11 13 14 = true →
  ¬ (h 1 2 3 = true ∧ h 10 12 13 = true) →
  ¬ (h 1 2 3 = true) →
  h 12 13 14 = true →
  ¬ (h 2 3 6 = true ∧ h 9 13 14 = true) →
  h 2 3 6 = true →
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
  h 11 12 13 = true ∧ h 11 13 14 = true →
  ¬ (h 1 2 3 = true ∧ h 10 12 13 = true) →
  ¬ (h 1 2 3 = true) →
  h 12 13 14 = true →
  ¬ (h 2 3 6 = true ∧ h 9 13 14 = true) →
  ¬ (h 2 3 6 = true) →
  cupCap6 h

theorem main :
    H1 → H2 → H3 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
  intro p1 p2 p3 g
  dsimp only
  intro hp h67 h78 hl hr d1 d2 d3 d4 d5
  by_cases c0 : g 2 3 6 = true ∧ g 9 13 14 = true
  · exact p1 g hp h67 h78 hl hr d1 d2 d3 d4 d5 c0
  by_cases c1 : g 2 3 6 = true
  · exact p2 g hp h67 h78 hl hr d1 d2 d3 d4 d5 c0 c1
  exact p3 g hp h67 h78 hl hr d1 d2 d3 d4 d5 c0 c1

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1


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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,true)],[(3038,true)],[(291,false),(2765,false)],[(291,false)],[(3294,true)],[(566,true)],[(2526,true)]]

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
  (cond (Nat.blt j 18) (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x400720edc7680400b30edb7680400b406e0edcb5804006c0edca5804006a0edc9580400680edc8580400eb0ed98580400e90ed97580400a80620edcb480400600edc948040783b721201003843b661201002fc3b659201002f43b655201001f160edcb380400b90ed98380400b70ed95380400b50ed9438040383b724a0100c0edc82804006d0edb8280400ad0ed98280400ab0ed97280400a90ed942804000000cf043b70ca01002903b64ca01003843ad8ca01002fc3a98ca01002f43698ca01002ec3298ca01002e42e98ca01002dc2e58ca01002d42a58ca01002cc2e18ca01002c42a18ca01002bc2dd8ca01002b429d8ca01002ac298c8201002a41d8c820100300fecb40401c400edcb0040000009f0403b6e88100000023c100dcba60407803b7240101c00eda950406803b6610101d00b98710406c02a61d4101900a98730401402a6194100300a9863040593009876504051100987630403c0261d541010008765504038021d94c100c008764504000000ef0403b64d010040098735040000001f040261c94100000003c10087625040580298c90101400a6322040480218c88101000863200403801d8c90100c00763220402801d8c8010080065323040180194c841004006432304000000df040190c841008005321304018010c8541004004321304000000bf04010c8441 0x661cc8641009cfb54c8641009c7714c8641009bf694c8641009b7e54c8641009af654c8641009a7254c86410099ea54c864100996614c86410098ff50c864100987710c8641008ff690c8641008f7e50c8641008ef650c8641008e7250c8641008de610c8641008d65d0c8641008cf550c8641008c7150c8641008be550c8641008b5950c8641002affb698241007a479aa61d8241002a72ea542410079478a61d942410028ffb68c241006faa61cc241001fffb58c241001ff2e98c2410069aa618c241006e46da61d8c241001dffb54c241001d7fb50c241005fa6190c241001c7fb684241001c72e984241001b7fb544241001affb504241001a7fb4c4241001a72e8c42410068a61c84241005ba6188424100787f4c84241006ff70c84241006f7e8c84241006ef68c84241006e7e4c84241006df64c84241006d6a4c84241006cea0c84241006c660c84241006bfd4c84241006b754c84241006ae54c84241006a750c842410069e90c842410069650c842410068d50c84241003e82d03fb72e01003e02c83b72ea01003d82c03b72e601002b83b72a601003c82b03b72e201002a83b72a201003ac3b6ea201002983b7262010039c3b6e6201003a02883b72de01002803b729e01003843b6e9e01001f03b721e01002f43b6e1e01002f81e03b72da01001d83b729a01002dc3b6e9a01) (cond (Nat.blt j 3) 0x40363360d98765904036133ec9876590401fffeda64904033d33ac98764904033b338a9876490401fbcba9549040334a9875490401f7cba65490402fea98654904033132e98765490401effeda6390401efcba963904032bdc87639040329326d987639040327324c987639040325322a9876390401e5cba95390401e3cba85390402fca9875390402fd2fa98765390401bdcba94390401bbcba74390402f4a9874390401b5fed64390401b5cba64390401b9cb864390402baa9864390402ed2ea98764390401abfed54390401abcba54390401afcb854390401b7cb754390402e098754390402e12bec9876290402bf2bca9876290402baa9875290402bb2b898765290402b6a9874290402a2a9864290402b52b29876429040173feda6190402b12aea987619040171cba95190402ad2aa98765190402a8a9874190402a92a69876419040167feda3190402a2a987319040163fed6319040163cba631904026aa98631904027d27a987631904013bfed531904013dcb9531904027498753190402729874319040135cba621904023ca98621904026f26c987621904012dfed52190402689875219040266987421904023298642190402a5125fed32190402a3fda32190402a1eda321904027fdca321904027d0ffcba321904027bfd93219040279dc93219040277a983219040275232 0x6d3214a8100ceae71d4a8100cf2e31d4a8100d92df250a8100ddad7190a8100dd2d728ca8100cfadf24ca8100dc2d724ca81011fe5318ca8100ce2df10ca8100ddad310ca81010fe61e98ac1010f661e8cac1011d66298ca81011ce1e98ca81011c65698ca81011be1698ca81011b65298ca81011ae1298ca81011a5d298ca81010b61d254ac100fe619254ac1010b10a61da50ac1010a909e1da4cac1010961d24cac100fc61924cac1010861e550a81010e4ffe1e58ca81010de1658ca81010d61258ca81010cd5258ca8100fde1e54ca8100f8e1a54ca8100fd9da150a81010ad5218ca8100fc9da14ca8100fc1da10ca810109551d8ca810108d0dd8ca8100f9e61e8c6c100f961ce546c100f8e1ca546c100ebe18a546c1010890ca546c100ef61ca506c100ea618a506c100ef0ee61da4c6c100ede1d24c6c100ed61ca4c6c100e8618a4c6c100ed1da10868100fc90c94c6c100fc0c86542c100fb8c85502c1009b3fb69da4100ddffb25da4100dd7fae5da4100e9bf721da4100e9372a1da4100e88dff7261da4100227000dfcdf098f2e61da4100df4debaa61da4100decde36a61da4100de4ddb2a61da41008e72ea59641008df2ea19641008d72e9d964100cfbf65d964100cf3725d964100db7721d964100dac8cf2e1d964100da76a1d964100d9f2a1d964100d94d8be61d9641)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x15b05ad876954b0405a6c8ed93a0405a4a8ed93a0405a7987da3b040229b95da3b040573976d93b040225b95d63b040223b94d63b040464b96ca3b040466b85ca3b04046eb75ca3b04046cb74ca3b04047eb54ca3b040438ba8c93b040436ba6c93b04043ab86c93b040438b85c93b040460b75c93b04043eb74c93b040470b54c93b04042aba9c53b040428ba6c53b040428b96c53b04042ab86c53b04043cb64c53b040420ba9c43b0403feba6c43b040422b86c43b04042ab76c43b0403fab95c43b040426b75c43b04042eb65c43b04042cb64c43b040460b4ca53a0403eebac953a04043cb4c953a0403eabac853a040438b4c853a0403e6bac943a0403eab8c943a0403f2b7c943a040424b5c943a0403bebac843a0403f6b6c843a0403f4b6c743a0403beb8c643a0404f1987a63b0404bd986a63b0404ed987a53b0404eb987a43b0404ec4e9876953b0404e7874953b0404b3864953b0404e64e3876943b0404e1879643a0404bf879543a0404ab869543a0404be768543a04037eba7c32b0403a2b86c32b0403aab75c32b0403a8b74c32b0403bab5c982a0403e4b4c982a040378b8ca72a0403e0b4ca72a0403b2b5c972a0403bcb4c972a0403bab4c872a040378b7ca62a040376b7c962a0403a8b5c962a040372b7c862a0403a4b5c862a0403aeb4c762a040362b8c952a0403aa 0x1b8ed96a0406bea8ed96a0406bcb7ed96a0406afc97da6b0406e06bd987da6b0406bec87d96b0406bc5a4b87ca6b0406ba6b7987ca6b0405aab7ca86a0406b66b3987a76b040627a6edc5a0406aacaed95a0406a8c8ed95a0406a6b8ed95a0406a4a8ed95a0406a2c7ed95a0406a0b7ed95a04067eb6ed95a04067ca6ed95a040574b76ca5b040562ba9c95b040560ba8c95b04053eba7c95b040562b87c95b04053aba6c95b04053eb86c95b040566b76c95b040672876c95b040562b76c85b04056ab6ca85a040534b8ca75a040532b8c965a04053ab7c965a040666876a95b040661987a65b04066263f876985b040520ed5fd4b0405b1b8edc4a0405afa6edc4a040632c7ed94a040630b7ed94a0404fab96ca4b0404fcb85ca4b04052eb65ca4b0404f2ba6c94b0404f6b85c94b0404f0b95c64b0404f2b85c64b0404eaba9c54b0404e8ba6c54b0404ecb86c54b0404f4b76c54b0404f2b7ca84a040524b5ca84a040522b5c984a0404e2b8ca74a0404feb5ca74a0404beb8c974a0404fab5c974a0404bab8ca64a0404e2b7ca64a0404f4b5ca64a0404beb7c964a0404f0b5c964a0404aabac864a0404b8b7c864a0404eab5c864a0404beb6ca54a0404a2bac954a0404a6b8c954a0404aeb7c954a0404b6b6c854a0404a0b8c754a0404b2b6c754a0405b4876a94b0405af987a64b040) (cond (Nat.blt j 7) 0x40421530b042c41d9086010b74218042a588601964d32b0725b4cac11e000afe0a54c6813b000b8724042e1c86010b821080470109e62990e8183a642a042e60ca010108d1f485d8c281421630b04021c848198a642a042e608601011841d50ca016d1912b3193b4ec10fb8758042e190a01b8fec6a040760009653204026195c1601d94ca0100a9855055ac0000006f043c04a802a37783752c1d8842016fc2ac1be1aa1bb56c10a74f228c38d2075e03a7962d51b042e9c8601a7c962a04027d6f70ba862804a3a42a0dc95109047432510b0405f83b7c96d53b0772550241a7c964a04a806c97fc1d90ca01279964d53b042ea192010790000000fc13fc62a3f2460000004f05bb03fae920128fa1b949d49bc9515593522739a4b872a040250c8c1601950ca016372550e410a42108050994c6810a764280469006e30feba7804efdaf09992d43fae9a010feba38043b90cc2f82e03fb21e0100a6534042994c6010a6532804298c42019853109053fc8881e806b323d3e85f642c00c9535077254c241dc95319053b4194c42012fbdc9310904029d89010a7621804da88594c2810a721080406f6caed98a0406f4baed98a04066db9edc7a04066bb8edc7a0406e3c97ed6b0406e1b97ed6b0406f2b87ed6b0406f087eba6a0406e6caed96a0406e4baed96a0406e2c8ed96a0406e0 (cond (Nat.blt j 8) 0x1a74d32b0729f4cac1a75d32b049b02e9d52010754750138db72715fc818c84e0283b2612010138596939dc94037298c1530fdca639054e418d00614402e5d5017ed791bc2e550a01feca639052e4026151c100eca94043b261601012e019c1a10452f01b124fc0a84c18680875328054c41d8c42013f54bc6fa7f74c21c8420106f0ae466972a31b04ea42ad20695421484201527631a05adca753904e88556e7b69e81482e5d52013f725d4e41012b451bf69d4e415baff6a6816a1352138012a99683ae6120100b9842052b1c3e7000005f053ac1dc019509c14ac6ea5200b98208042a029829015084201790d4dc4021d50810b87548051fd7734ebfdc9a066168cac10feb848040214808112bb8eda7a0549d8c281ed652090403b58d4194a752a059bf29f596c1a72d31b065329ca81011d51e51edfdced8c801e1cfc02108481984a32b04ef802e611011f30b94218042d5086013b9548732a04032a50810eda948042e6152016fe43f620985a63b051a26369d681753a60b04cd88614c2810b421080406a87b100976530400001fc146c76500d9635051fdcb4032ea4414e45665ae62a00ed535042f00194c08157a63600d9323040364c4c13b34f72a54e411760a954280432a1ca010ca874805084ec4806c0742108042dc84201962d31b0428bf95086413310a964280725b952c1 0x4192eca6d93b0729b54ec17777a14e44f41332a81f72990e41dca6419041a40190840133b0b762180772550a4127501ead5f419002a1d0415a67b4125127062e402a1918100a864104029d9041dca86590402e191010eca878043f2a1e0126a1f200eca950729bb56c1ca6fe5b0469c3e400640b7061f96dd68558c186a061904b5e841a819c2e01f81b41b01ac1fc1a4ca96b49e01a25d28cac1427630a041843a55084210804b8dce84e41c01c90841cc9061a54bc771b4eb0eb754804c83adff5ac1ebfdc7a071d74cac100fd63505ccc05340eb9858041ec2cd4c005322ff30d5360eda958056ac40c2d428850a385b974a053851014bc3fae62015a81c3fae16010feb8180402e6148100b981204c98a721a04a3ec4ba06607b0651b46630b0014a0bd42e10860100b874405152c76a0638d5a81d90c60157f1b22665af0ac00dc641058f9e0602a998a754a05e4b495a721a04255086010854218049ce616992c10b95108042e614601518420a0404fb52173f00ca635055d37298c641064dca3109052b53f195680ac53c0e8dca642904b9021d08601070dca6549048c01822dca3209050cd6dca63090729b70ec1ca6d63b041b0183206a0a00b9841804021d0401417630a042e504201064982a31b0556ec0eb521630b0438e529c8681087521804eb25d68cac120606a17506f622)))) (cond (Nat.blt j 13) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x418f5018bc183d673c95d93b0725770ec12687f77ef426530a049b559559c29d0820122e068a86c32b04c00183d7e522030183f00dc95307fae19641ebfd98a0403f65541069ebfdc8a043ae9d20134f41fdc03f54d417ec5697e253d23da7c864a0498b21b4cac10b86218040641855956bdfc0181a0028c88818275f7060c4197c0bb1af5fd060ad7cd984193006200eb874043ae1d2010eb8728043add92012e62325e7060bc97ded421f0754715816a9fadb540497903ae99201ba6dc3b06e9b54ec1ba6d93b05ed9fa1ef94ed4bc8bc3ae1920123447a0a862180405f17ff67717b06521080548772548641001d07cd7b9ff07d0180196b1f85e4063fc1921065b5f57b0aa701dc021508c10aa00a854405b00874230419802a1d4416869177fe7f45e4507d488cded6e05f02a0784021908c106900a8644056d03aea1e011c430bfdc953907727d4ec152c7b70018f15e47f21621635ae628063dc8f6e1bb56c108595db5afc5cc0063bc5805856b018a55e27f01e01e41e20018ee7f513f1605ab06291785fbd6dc7ec03258d41a7c932a054986fd5c1ecc787f7254241237ebfdcaa043fae1e01029930cac1a64c93b05dec03724d41009f29db256c10ba76180407b8686e56a80210850106f07000874130401d0840116b682a1086015b07be5f41e412f1311b6065421804192c1b9 0x16e32b3ca6d95b0729b716c11690f11a11842e20f01fc1c197a063d47f819b00619c18715b65b8208c0a8088c3f0de0ef890fea84d32b0729bb4ec177700187e63b061f018019721f9101977678063c99e818a86be2ae1fb066b4b0a43634754672b30aa7aa7a2668156cd6d4aa8880ad48b4dd4aecfd460fb0a31c3e41d42a7657f4ec107a060e40061f18e49f47dc036ea441065d19d418ef1f867714186b849532a047f0dc43b6a1e01500372a1c12b966827807e5ccf56540061d59a44c01e49fc7bc010840810b8410804a2003b2e84100eba84041e6a2e1d28100a874004cd83b29d2012a5dca7659040668063887a4abc93656a81a1254c68172f019a0187663a4ff63e1e722227052163c00dca8504190032a1c8126d3616a4ba9ed5b05ca54c68172a003a49a198c18716a7277639661061b58f419cb1c2ea1d20100a874204a98995f62f064b09e92d819a007c27cfec953904a8003b261012a00ec8748049a99d0999b2650038c989a849c450611ef066e81c00210c9012620ae066ec021d09c10087437041a9d984001863633061b58dcc88290400a764204406227d001861631061ac3d58dc186567b26b63507d10c802881842e9d920127b00ba874040060f818680f2634061898c99e0196700dc955049b1884b263278152b15e92a88d9d8c29d0c601007432606a1b14ec106d) (cond (Nat.blt j 12) 0x418f2063c1ba84e819e54fdc86d53b044ac3e80068a49e89edb9819bf6fc064a81a2f000002f040250c88106089aac18e400c943504187327942a3f436e0a6431804bf03ae8ca011316e3066f9398556c57052c06788497fb2542416e40b83260ec86480721b64ec11370f101bcc19217370e6063a4ef0ca406b3069bc5e0bdcbe09c41a237366f26f06e83f12fc16407c326064829b260e81067c0196976f067b84921250ca8173679ea1df12851f459c2990860106421080459c02550d41079a6c754a0418bc3bb3b93b5063883b60ca010648c58c2e98860100dc837058818e29b20ca81062a818b2062c003650d4100d953506a1764ec1c85d93b044dd1df723e4ec10ec85280418f69852109044b03326125243fadda013e90018ff2f00eba76806e9f656c10a753280429d48601564c75d93b045905980063b43cc90ba8328043f06dd1b43fadd201a75c32b06dfaa16810b752180400e61392b86f72e700ca65505aa1ac1ce08c45ec1a2f2640701251261b67b455617e6d92f700ba876041f019d323b22d0e20e1874a32b057a402d0c901dca521904df4ded395ed08c818e60b600b764205f8faebf66c17a80b10b6532805d214ca810feb64804fb85ed3b043fb29e0112800ba85607b3f66281dca8539042e948201b6ec85a042ea14a01dc852090400628d980494a919f42c88c5d 0x16746727f10b7060dd662a73d085d45ac490ea858dccc1a3037e5ba5fe36d1a073936c1620118dd89ea01a770688c1a3143343142f42d57b065f05b292dd8a8168de4ea2614c8241061e0187636957dc76d95b07723e56c11ec001c9fadcd402e1d08100b7644045b50a80069a5cf0196a76c1ae06ae4d98ae8aedc99ce9e801a6f067ec1aa006aec18419f16731418fe25de8193200d9531050d8dc5090d98dd85d93b0df0bb4ded9d9ca422ee18336b17513872716916a5e2019cd9a43e44e0dfc037a00dc9370418fa5e34b30cda05c9c9059d6fc4e459818f813300fd9350403abba6ed5b04b94adc1831001a6106acc1ab1069e019f364ac8acdbf819f773406589d90cf9cc81a13947c923793a921ca040f30ba8728056a99e82dd0ca0106498cc0cd129c06f2068f8abcac1beca0bb068b9c9dca4b0eda84804ba97a58f5200b7423047ac02e1d181001a3a7235a2067e0029d94c1067acafeba659045c1ca4dc002ea198106a9dce8cd1e4bb06aa41a6e3c0254c9812a72a86f300a9636045e8197e06580472287a932a04032a10812e0633207881dc78c01e30e400ca870055ed8d45843cc006a881aa00699c19e221ccccb574b42b563e578067b9bc5c8c1931066e003654d0100dc95705bdc1a340ff33100eba74058bc01d084812b22b90eb7218051e588d9957cc4e0182e)) (cond (Nat.blt j 15) (cond (Nat.blt j 14) 0x41b446e606e06f06b77e0d0c90b81e43b260a013247a10019e17a30618c1b2f62e0c8732804bf1ea019e62ae4bd62f06c98dfdc06cc0bb01b3607aca6421905a06700dc87505b955b421d0ca016e006806b89b89de8186d064d403fb5941fe6421904b07095ca84a06e57992c106d6e60b95208049f01a01a41a8021d4801528431a0549d84281431760b05a528310a0660e986c101dcdad01a3d2ed779066dc9fd2b90f1ddc02550d010095436049087542804ad1d5298ec100b9854041874569325324085310807b58c424173f92a631a043b6a4a0101da5dbc032a54812e2066b09d128d7d41aec36598a653a041af52b16a8068c4037299417e079bdd5098c6c16f006184be803718cc16661758ec1c95d63b054fc19f4066b99e6631d52810b9420804e542610b050a14c681dca61090654e986c101cec1a7c975a63b05fe81ae65e50b87328059e83ae60a012b400b9822041a7a73d065edcc9ec419fd067ac19e100ca822041bc032a148182a630a059fd9ec2e610a010b985280661298ec12330b84328042150ca01954a63b0440feb82804ee8ed018edc75d63b0549d3cc9c1af40feb953905c849b89f1aec0076068981a2208db0a8c1a6c7e976d72f3f277306ad4be4196d4642a472406ae4ad49cc072706aa01ae32e576676473c0f0065d01a632cbc07bc1e4dc8b8829884201 0x15a10a87efdca731904288bae569cca8101fe41b7b7380e80a10ac7fd0639c1af206bd819e90639428cba4281cf807f806ce42fc0325d4015f26a406decfd01b3a73a06cf002a58cc17fa0639002550c41b54d63b057c4406c0e40e206506a0a10680b5420805df9dd8ea02ea55201182dc07f167e06dd4fb9cc81abb67c4ba7f50669d314380e994a1cc68177b3340e32e07e3066926369ce81731a60b0407ed3fb3a30e00b05ae0bb0be0bd01fb16e41b8cd99e41b703e972d06ad82d42d9fc81a30062b01b784b57f006688d98025d4c4100985310402614d81859532a042e5cca010b8532804ba1ef51c51ac2e02e94071202a42d02d82dc60638870eca92806e3b2928192a431a0729358ec1001dc1f41e01c9ed01ccde00067f81976531760b05c801aa97e50688d2a1f8c18390b45a6770071754d63b04dd53c6e3b5d6817b0ca7d63b0403fb5d41072b8eda5a064a9cc681fe73109064a94c681a54d63b072979cec10ca54280407b366006cdcec01af66f647c7b7060b418a12fe067062bf71d4c6412802610c410a15ae07f0087420040215080176015c753a61b050a0c42810da7548041b5dfdbd4d80006aa0197b061dd09d8428133e06b6f3001e8210c420156f543761b0407a606b9cc81eb019ea2b24e163306ca8e8c1801b342f006d00c975405e07d141b39061941b31630) (cond (Nat.blt j 16) 0x1062fcc06d804f41b3e07a0a513b0e013906e4f2065840061901ba506d84ef818ae57f6f106fa11843f81bf23ae29e0075431065d298ec1551c04d418a64a17418f27a312b4652c19f806cf44e81b3b00654230401d908810086422043c032550a010b97428044ad50dd82c14e74e112c70c0710ea00183b06ce0ed418a56e806efd0e03d41be938fc41d95d8e94f1e200ba98305dec48c03aea50143c06eedde10e818f906f95b9048402e60901122060f81a7c060f0187c06cc41b3306d8c1bec06fa8010c8141431061df729902412eafeba64906e9bb52c10eb217640a054dd90681126067f02e4842010e54be3b5a75d43b04398c5d90281064ad5881dc1d00060b802ea60416ba06ec46d01833069c41baf76c061c41b280e00fc3e20b57b83710ddc8480a1d49d9068106f801bbe2e042600182b6b806ebd0a130b83e07b60b9853805dac1af46b54f3060b8183006c944881b230e32fa06ac9ff419be061a81827710941bbc1002150c410f90f75ac428731a0566c1f000609c186b46600a6435057cc2a1acc1baa42306da4182c069a8182176706bc10a418e606ec9ac53bc182a066f01aff0f80b5432804c9d6982e03d1dc03cc3d43d8d0b2182c02b82e5486017690bd2f406ab1fdc19b80608496ef743a60b042d484201218430a04005431080421cc4201743a61b066369d281 (cond (Nat.blt j 17) 0x4006fdc1813bc192e06e9c6913dc18ea06be11a01ba906edc90f654c82415254ff5b2001bf5793b41bfb063981be706e9468819e20ed864804036194c1063981af400dc96704037195c1d9642190518403659541064993bd18418ac06e941ba173706eb418b01b7261ea592817381b06364bfdc963190419a64f71acdc5310907f54c42414ee2f86bb2ba062a83ae592012b806e93ae7f56c12ea86b953a040061ec1be7412fc1ba51af062a10e10e418a406df49901bb7062c018b8065b81b7717406de4c3777e9427631a04ade58f546c14fd1a4277069b018b0426510a046a02e1082017e3001be2064a4b4ba062d41ae3433434061fc1a3106fa01b7216f06dd051918d68938040698f6590c241643950b046528068b4187f5ae2ed001bbf212dc192606dbc5b01a2e421650b042dd90a0157d0629930b87428050b50b8187943d062bc1abd06f881b6e0d1813a9c99ca040a86428051a0187a7b37f52e806a8948d2c000628d0b1fa90d119c18eb217430a05c8c0061b41b6816506da8f9c1a23062c5eb818b7591c16a134ac06706863a15d421760b05950842410087422043ec4e0f13a06a00186919c4773c18c4f018ad4a80647aa13306cc41b3300d985304036e15c146a0098525040214848106e981b623bf062bd681bc81be94620ff06fccebc4b0192506fc5bc04b44b94b81869 0x7fb255241063f8bd01bf90ec862805cc1832e32cc86d43b07657f52c11c00a45334ad06f9d4d0e5bb301ca906fb59a77150c6410648d8f81a757a8071e46ddeb0193562806fe018fb06fe98cb710c82415f5064b01b3a065c01c3f071b95a325750ec156573656806c8fb50c8241fd432090559e9bae56811e40b7c95fd4b0418b2537361ebfc98a07ae7f52c1063c4c86b943a041beb001e54a0192306cc54a41be252d114902990ca016b300a6544054b17a80070b41d94951f91fc18ea292b94994a81be3063f81bac064801b2e063d8196406efc1c62065d01b06f14b87d772590e41095915d07ad1fd48528419e506aa41a2d53c4a206add2d92912ac193d7bc5fa4aa1ed062a00074523065c81bd7ad4b018ec071806e818fe06cb0196200a6530054b43ae9ca0114196c77553853633753972a531a054e529818a67bc0eb86280772190e412f6001b93f418ee070ad3881acbc818e42ff3327fd001b53f018f706c94193b070a91d81bb41b106ed81c3b067c5490e06dc55b190a546c14fa220066a17c4cc018e206ef42a190201201b7776a649530a059254ca817281f306ef81a23fdc9519053b7fb254641062fdbc0014c40412b25202fe3fd1fc2eddc863190400644f3063b81afc064c819a2070841bab1a806eb54a96f56dc1b2642a651a0548c3ae90a010688999721b656c1))))) (cond (Nat.blt j 27) (cond (Nat.blt j 22) (cond (Nat.blt j 20) (cond (Nat.blt j 19) 0x106dcb25b552c156e22f096e17a08fc9841b27063b95a53f81830001cb4070243a15dc196807399c8c01d90d01072f47edfc01b6f22d065c41b7f070f95b55b018ee063c3d50c824106af81ce657e064f8196e06fa2610c824106ea41cb357327957f7ac7b4078dc9f54b07b23d52c1b86d54b05c073c86d54b04da000e056f065a81b78363070dc1a0010c80c1071f13a15bc197100d95450561f257712c15664598b650c8241dc9420905a41f80187a441c30064cc356957537f501931327070b1db02063a14e41b3d063e1b062b800620ba569065881c31501acd84cfd559c001c700b95680658c1b7100c9545055a0c34e56d0a6543805380196963cc95d54b054fde4be064a81c23064f81bff072896956d48b08b998403b55141063801a7d06bd725b50ec153257506c1282a544201063bc1af01f84e75327f9001c68641cb60b15604b94ba064941bfe064ec1b69064c4193956106fd01bfa071f5b67666c6245e83c1aa37b60729c795ee8196353a158d861ce0a95318047063b47d8357f2260e9228068801af0062ed4e1395fdd6be58b506c1002b94f4193806d981bf766953e618841bf15e5581cb367330192e06a81ecc1ca41e27b7dc954190419504201dc94109041c775344b4064f480a953280418e71f0062dc1a6462ffdc9549041bfe064857c01931071981c2053756336d 0x5d79c065adda950a81623068f5ef003ae95010eb5428040073b41c2c0649d731585b85abd15b33fc6a50cc94b8cb6a1524cac1241ae97ac001aca073c41a3e06cc8f068d1376b068917d1aa57c5b069b01cf56ad072a5afc19b6066f8bd01c2a066b9a95e0a7541804029d5101063d429d0ca0106b95ec833e23b8066b7f6550641399cc006fb403b2dc41060301ab27752ed06e90006995daa1528145806ea0bac0063f16f16a53cc1cbe067cc197f1610eba95806a5950e41072901bbb0eb9658065528cac17744a201d067d99fd7981c7b3ba67b007643604ac8eec19f900a7640040072e84c53ad6d19f04801a230b6432805ce43aea620157e3e74818f20098637041bf627b069e0190c4201150d43add86010eb762804f064b81aa15e72bc77477c06de41b7f76a832a04bb4bad9b40481bb91294e35ac067ad6ed9c16e03ae98a0167506ef8b2a7ebfd97a04032e9c41065c99a4029d8881062e81aa91be55086419854219041a797280ec7428049871d364ec142b008e0ac40329d9c106dcc1bbf2e22e401cb5c85bf43fc3add0a010b000eba420403ae9d8100a74220403a9d141001c350ec57b57c074073b0266363f0e759c9c1ae8001ca26c3ad5e93cd3d0193f073073ad48c1ce9065d41ba3065ac1973070d01c62072dcc7261568c1ce126a1ff87a643a05fcc1ae2570) (cond (Nat.blt j 21) 0x1070f15ca995086412b37324ff5766ba001c7a0650df943ae552010a21bd625001d3d062180150c90100543260402550941076b01da5076846c402594881357f1bec2b81cf7062c40074e82e1d2d6b01d3e0097655041ab2069c01a3c068a9bedbe57f4025d51c163f6350728c1c63073d01c6f46506dddbd01b75062981c6b598f01b710709c1b6f0738aea3652c143b061cc187176a843a041aff730dc8f94b04dac3b1d4a016ec060c75d94b06dd7652c14b10eb7528040071a419e5071b546285f50765438046e019ea1ac0eba948041b01a2f3b30709d2c43ae54e0106ce82194ca011d38c2075cd1d1799a901a29140067802a419e6070901a3a073b41aa0075b06d0ec01a24074957fc70728880f30608c182d0eba65804866edca653904825a84186f061e43ae1d60106fd49726069fc1d4842010672400a4068d41ce8069ec1d6707480ab4f075b6a50c8241071f0037251c10ec7fc0609803ae99016670eb6528043a1cca010619c187106fbb290c82416fe523060a965219040070dc19b307c00cb95104c90f217d57896f06981a2c066e002ea55811796801950c413a0072f41bf42d1f83ae54a012ea6150e417b54af0085424052e818ec3f26704b54bb4604f85ab4b64fb952a31b040070cd5a01cfa6e86b6616e81a67068f508c29d50a016ab6ad0a8542804ca8ba26150c641 0x1001b2c077e0cd01861073e01881db15e60f60bf342e150a0173c7a04b0073067a0006ca81df6332060fc1cf66780748002a61141069bc1cad7cf063e80290c9c1dca4219041ae1075d15d01c2506aaea5084241071f9085cc2c16a41f506bd41aed060c8dca9908424166c1c98002dd5181009543306a550c241954da3b0725368ec11f2736065b0e80006a881afe077a8c9818ef071d99f41bf40619598ccc01aa67a90b8752804285485d82c16f3210004901ab5075881afb0779c1da000a9637041a7e068dc1df733262a0754218057a96d8015084815346fb06c801aa07f37bb07188c8002e1d48100b8754041e82e148601201c39070dc182a241ce16f06eaa985209043fadd60100eb754043b21d6010eb520805bc4196546bdc9fa3b0403266f1065b56f18994a12e92f14a52ec0964da3b0418217e1072e14066ac0068c41c6f06a941d32074e01a2f06bac1d6c075c169419ae006542506a5950a41066e92076e4025d508132000a975505ba82cd6994d01aa776206098a2c2c9cf8f06d941c2b06d8edfb69a816385ee57cdc9621904eb5d2e58a81001a7d074c15f41cab0c9543805f8c3b2552011e400965430401950d41066c01dad20bdd3e5b895f81a7f73a0b753280769950a41654a32b05ccdaef27b69a81072c7b68c8241065ef25b68ec1003841a72066a419fe)) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x4006ed01afe077fd49d0c681527310a04ab549d04281a643109041801971001b756e706f8c18aa075ac1b41d6106599b06cbc1de206be41dfa62f079b03e988cad001d4c90106dd81a3300b53240419b4062d82ec1868066c2a59086411dd0a600d96450658b686c10ec965805bb86a10ca842c1064bc1c7cc9eda4a04006c981db3076e41b6c078e01af076776176307a0eb7328041edacddb01b3b4e66ea283c9c064a800eb8528043b6a614864106da83b4071e06d9c1e3336f061f01d3d7c1938358841aad073ac1f41b4180185fd01b21076d16d01dff06fbc1af3077b08062a1fc80214c9813785f4078e050ed0658547bb443cdcf43c14a5320601a06d941e3136d061e81d3b7419362c1ec1aff076c97fc1af112100b54240403ad95012a227f078d7e90c82410e9064f501f657e92c11002e195017b52dcdfaff65a81522003e81b3e078a8d981873074a8192f117e01aea06b881de3505187209cc1881ae60b7542805ed080ea73424006cf01e28364064b403690d41064d890f7061c01d276a95f506b9c1abf077801d3b06fcc84403ae1501a985419042d504201a964109049b1b06bdc1e9eba597692c10e372d0b8652804006cd01e2033c064bf25b692c1077ac1bbb076e17b5d91ea13d83ae0ca010bf0768418fb063bfb1be92c1dc9fa4b043b194a01ebfdc6a07197692c1 0x41db0070885d58901ac1e252fe06d00a3105049062b01a41cbd974da3b0407be076ac1da70fd0f5079919e41b7f06d9c489c906a45c82d018360b506fdc496e3b25681001b6173c06ef59dd434e3cab41ba50650e106d9418387221c01e506ef01ea83e4066b43c83881b22075801b76078a59d81b6806c801e610b56290b6623061a5f00da431041cff00da323041c36070e01c341c1bbc06d8818355c4fc1ec567057d361b8eda6a0403695141da6543905bf01c77001af6114ec1a73063d403ae59011a013f162001af406be02f831380e200eb984059a400b667106ec81e7e3ba0668c2e01b6c077e41af606bbc3b4c07a909da64219076990c6410076420049fc1b77007543305663c2ed067f5bcbb3f6a681635b7ec96a0616590a8122b006cc1baa079d8ec81be406d9018b7061ec9e8be09c109cc4281da631090401b006d841df406cadc9802990d011003699141001e8197506cf81df163e06cc01e29078c41ba606cb04dc4a41a1ba5d079e01e76da43209050f590a810fb852804197c00da64706e3f69a8106d06b7f612c0069d8e01ae4074882d02901b7e079a8e98196f077078060ac1b38077ad7ad7941dfd2f806ca81dff0788c19018b3c97da3b041d6907407264186e061a2a5d0864126c06ec01b645932150b8520804207f06c8df6e0079b419760697f2066128772067) (cond (Nat.blt j 25) 0x41bb6159d19d81baa7f36ea6ed072801d3c19e957e41bf07646b26f0110c01a3598a742a0729f592c1008b01b63077ade985844e4f061a0fd01b690769c18266a406ecdb9dfc01ba7ca6d43b059c9ba41c7c00d432305e801beba75d64b041bba079b599d9b41a7f12666e5f373e6686ab66906d918c0fdd51d8c68116a079c81b3c00b982605cdccb99ce4a9d4681068a145d8c28133b0c9510805aa82e9d4a013e2ba7d64b050a2569d0681985a74b059a821504201001db91fe076f5de04cc4ac3ec691d946942e950a0106ce81d7806fd01ee006de01bae06cc4ff019e5652069cddcd5e5cb1cacd00dca330403298c4128600dca6704363adc6310904ad8b801bb8063f578cc50b8ccbdca419fb665007e01b35075cc1ba906fbd9e98dc199f060061074310804af81bb6001b33075c5a9c1b797ec543b699601076e01e2f0ad0b86ad070b01c83e1498c4281652a31b058cc01f206e8c1b79073941c217e8101df372863e722007c41a6772056d06db01be807ad0fc019b919d9c1ce6076c04983f83b81ba200ca4350440e37262b7073ac0298c0c106eb818f3078a4ae76990c241341ce10ba0e8321007b41a3562b0698dbed5a41b6806f901eb03ec066d40290c8c1762066c80294c8c106ff01daa1200f80e806df01e636fb32119f85efc1dec076b98dda8c40e60ed63b6710b8068 (cond (Nat.blt j 26) 0x1062cc1eaf06985d955c01ee37b75721b306f90182b078f81d38074c01d2c069a42ea10e01a85d94b072a3652c1062d8061d85ecc6bc1be00609d6841cba062bc1eab0729819730659c933330d001ba25dd815ac1ebe7b256d1ae06efc1826063809842ea1520100da8550769508641062ac1ea7069841ef11c1d30a86d95b072a3656c17bf0eca868041cb5061a8cb0193a070bc8b804018a707a8c1a2f06ff81e36065acc32b7e700990f7387aa1a606eddff95e01cb1062981ea2068b81c7d06ff5fb54f05d954219041969064f4ca42dd082017e4426310a04800980b06fe5fa54e149018a2079f81a2a068c06881bb37fa07ba018a04ac7347a606f941c3b33a006542004036550c126c0ba6428041cf86277bcd954319041c27dca5439048998d1fd953109058c14a802ea1501a86c95b041c2752a7a706be18a14c681624008d81df57b006f9c1b7306dc41db116b1631336418306746ae67506ef5ae18f59d880c41e2069c83b254a014606b3079edac4023406dc41daf06f941e7867267806aa8a67906ebc1da17697aa5fe008cc1db01403b2e04154182c6707ac06dbc1dad06f8d9c5ad19c81e7667606aa01eaa077c41b666b56b73686b66ea068f0032614016b00fec858041b3c008bc1b667a906db01daa06f801e7348182966d67306a959b9ac41dee16413c12c2ec6a7 0x1570002901cb463f7ad7ff1fb070b018735ed064b41c3e601fad07ead3a1585a81ea96f53c1ee01950c601072e55fc02dd90010b74108041bb20c1b0026150c12c006fa81fdea1fe87d81c27061b97a01b62063d81ef2069f96cc1f265b5da85219041a81af119aa4257f074f81d3a062dc1a3b001e2b06fa01f5e996c41f247f85b37a8063d81c6b563da8531905eac1d2c0618c1dbeecafd9b07217b4ec1060dc0079063c01eec069e07c01c21061a0032a194106757f060941d38648532a04006f841d87b41bfe061941bf65705eb66b063b58a1dfd6a81efd7f15ac063bc1e38063fc1bfc071936a150a41dc854290402150d41074e55cc18f006180a0feca680403b29d010ec7648043fd954290418b44b95716a5001b81bf67771e556d574570577001bb806d071f58a1dd96841ef47e85a31e406fd4183c0639018f606fcc1c2707ca01e61597491060840150c801071d0f13c281c70da85439055c018e85750a4060e372be62c1852931b0419003b29501060c2dfb296810ec54280419e753126822e56506c9faff71681073d715364ec10018c18ba07ad81a6276c7be1ba06fac18324bb06ce059402dd890126477706296dfb2568106dd1dec9310905ca14c681066e807818b5071b95339070f018e7070b01ef9060948f81cb2223606b41b3306284980006ea1d06fdc61c2d950a01)))) (cond (Nat.blt j 31) (cond (Nat.blt j 29) (cond (Nat.blt j 28) 0x41e725ec5bf06280700854330428402a195410659c186e078c9bb01bab075f01e3e632a364ec10ba8428041eb09842109054ac00e67ef061848f41c6e062d58bc193d0b12866e800b762204019084811402d9094106df802dd91817ff001c2c0e1064e01f3406b80a07985fa97d41f68060f17dc1ba206ee81e355a7001c2b24381fa57d01f67060ed7d88dc1c68062bc1cfe07df41e280065210041863d952109042b00101ea50bd07de01c77064d01f3006b8860798c1871073941def0a6060a429cee01bb21ad072edafcafc8590c281063ff6550c2410032310ba0718818a9070e96d13f82b028c1e78954210905ab81bae2802ed0b87e1060cc8bc1c600629d884192f07cac1931079e81c385b207298187607ab1507a801e76079b18a93f1ab41cee067cc1d3a242e9d0a01074cc1b780b62108041d6800b6424069d324ec1101ae106ea41fc19e5076c029caf41baf52d063cd3fea1324ec1b7ea84a05a815f4006ff0b98e079bc8a02c41c39062801c315ab07db01ce166c074c43901ea5079e53d5a982e9d8a0106dbf72508641a75c94b041b6f07581edd7881f350eda768040369d541079801e7e0648c1eff06ac41925079b81eae064d41c7a2b6065a6a17252c117b5b00ba85380438c1d70a54c93b04036950c1065320805fe0bb01d7b075d4036551c1a6c843a048a018e8673 0x1075981a9b9064256a0077881aad32d158a15068137b069882a550e01400681eb7071c4ce90062841fe2071ec1cad063d06063c81caf07af41d630676e10d0881f76075841ced072dc1c2c06ca01a6006cc002a18881062bc6acca41dfe067a4060ce0187f072b41ebb67b073c41be000a86420456b6566075b01aa73c18b93ee073a9ee41b21001eb3581c6d30187d072ac1eb9074fc18daf4032ea041072a018ed066a452e40a85438043563703b299201300301c69488061e41ca707ad5c801a380669802a6144143c0729018eb062a99d01d3a79ae01fb9071c81977073ab715086412018b33f8071cc19e2062d453720a85328040150c841062fc18bd6befec85390418a3062fc18e0070b4ea4dc99fcea800718ccb0c00ba986041872072801eae66e071f818e5076e01db006bd41af9069ec1f6f06284bec187c62a951a04187a00932966c062ad92a54a81062e5a9cda81a78076b401c607d95bd02c41cb8072d81cb406bdc1af10628418a207aa818b8062dc18b67fb0738018b9062f41da4062e81cba0609c18a5065dc1c2506298182400a87220418a6062f8029d8801068ac3b298a013ea533062980081fe600207f841cf706eb81aec07a941d7f062c40070dc1ee02630ec7f507ea41cba072981c740658d880186707bd81eee062ec1f3f07dcd8881af106bad5079b01e66) (cond (Nat.blt j 30) 0x41a6b069b57ac02dd0d8106dc82dcc42010628d1b07d41cf24625eb061d9eda12a4ca81072a8087a953a0592a54e816b50699c1b6d5e5001e81f8281c064801aa600c54310403254cc1063b0187200c5433041a2b481afb07f8402ea59c107ec81ce757b00ba96504282300ba767042865e54320904dfc18ea071f41c6307bb3550c8241061ec4f018e80ba743804de81c6b4a1aa50e815b907ec01c66061d802dcc90106e9c1b2b37d201b01ba5ca6e54b0729b552c107bf1cb018bb72d0fea87806e3b25a8100feca407b27d52c1001cb9061899fffaea5641079d9c9c18b8064ec006a07cfc1981aea07ec0186006b90032d0c41072d95a99c9be8badb9c19bb5ba07ddc1e3a073f81ce8077a002d90c41069c01b3e00c95300418bf00c5435050ca542c1067d61ea50e81001c7c0653656d1c018ac063801fed072e81cb8066e41ca607ba018ff082c418e53793743a406390e941dfa3a606afc1c3d33534007b841c7b06478d90b6818ab07fb01ca5072dc18fe4018fc072e41ee7075b41c5bacd42c46f062f41cfd062fcf073e483a6063d5bd19e818f612e67b0a8620804b3a8006420204cc81abc0819f6067d019f206394ef86d01ca53bf0639dad000616a4dc542090403715141060ef710c4241062f829c007ae81c7433d7444c18a407f941c7e072c018f72418f5072c81ee0 0x4196b005210104015040c1063e01d90420108196606f918f01d85003dc1db0063ac19a80669819a9065e419aa07c906eeea7b4ec164a931a040074a818a5065b818e86f30a1981a646f50790a0a81d3f0a1f08430541d0014c40c154282d1b7061d5f9d2a5eb01abd7ad4a60678400f20a2ec1ea73f700dc94504283500c9432041961073901960003bc196f3fe065b81ea4003b01d240e80ee061fc1968063881cc28246ed0a1801d395ed075842862074d41a220a1d82e9952010a906dac28310a2541be1065b10c1084196142c00c9543050881d6900c9433048595028142a068e90ad8b5bac1ce2073803b618a01064e018e900da86704c210cd0d10d7257b52c1ba9ed4b050d43fb25e01070ebafc9b07b17f52c107ff5df6e1bb16c100ff61aa54e8107fe827b477977a773066b8fdc1dfb07bac19333fd06fc803bf00dca8205ed1e9dedc1df9004c41bed7b362a541a0698b506c1ca5ed4b041ee5002dc1cef07eb02e42ccee41d41b818ad06cc41b3706f6b80a0ac1d245b8064e5b741abf701a670649c02a18dc164192e0a94328041c270ec4328041c2800c4322043ed0ca0100a64310403190c4106ce003250c4162e07ee003ed910100ca4310403298cc100ec9440403ee990100ca8350403728d01201e79076c5aedeba9fe5b041c770feb72804ae8197a061ea99354ec1)) (cond (Nat.blt j 33) (cond (Nat.blt j 32) 0x41925078e81dea076901d7c0b713e0a0c81ffe6307b806406306cdcf070941f200600669c7660139101cb77b6064e5886542c106bd992a58a81001d64128064881de106fe02872078d5cb428a0076841ffb075e43a999818607627a9060fc1d7b73572e67473f0e207ace12a58a816ec06dec19ff0aa065e0ca54428107cd40129076f81bf562a078c81cf907be82c02861842951b043060f13c53a939c9e58c6542c1004a01dbb078bc2b4283e0ae76b06fd19b0372f7b73a87a44bd073912a01ead0eb6428041b7d001db906fd01e2d7370ba079bdf803064a41965067d0197d079840354c94107c901931063f404a4066981aee078fc1977003f44841d3912359506ca418b4065f41e2c1307aa063dc2a028397220a1d41d6e6220a2ad70aa0bf069cdec9cdd999c901ca91380e9481979141cf543d0fa073cc197286a954a04343e06306fb8288280190283c6661e66317f64a207eac1ff106bb1edbf7258e41078f1ee9ed1eec0120063d02981d6b076e428a8066c419b07b0066d818ff0648019a2070c019231e4064fd1ddfa81c327b97ba7b3067b81f29065ac00ff4910c18b0065e41e2812c7a60bb069bdccc1ca57ae101b2514196f0861c1be9063f882400fc0fe45006c90390d065d02a550601062b81977078984a9e902e41a6d7310728deb02a5482010759d7ed2832574c6c1 0x1006c65729ca81006b909d88681012b41e34012b01925006ac1a2b006a81878012a418e8012a01ebd0069c1a380069819fa012941f7e006901a34001dba062b40076e418a7001db86a1001db76a6001db6066cc017c67d005ec2a1cca01005e81a30005e419e3001daf778001ff1065b800a0a0032e9841005bc3f001747b7005cd98c01726c00a3cc1964011c018ae011bc02e98d41011b42d8046c00a76370400a3b0025d8cc1011a019f10119cae401650076212040075ec5904f910a4a419bf076841fbf077d428a8075fc28e0075e0d3cc06791094fb803259501141d2b3a3063e41ab52a437f068e418a70a0c040074324041e3f06df818747bd061cca9dd8b25768ec137f07ad0dcc18ee72000193f6b707dec196f37f073d000a2d419ba0a2dc1de2073c418ba32c7bb065b8196d062e4bdcd86a5d50e4106ac001d5088127ea654319069950c241522068c49e81dfa0a0f09a89954941b69a65310904196a0659c0137139076d019af638075d81fb40a2c41d6d00c98540662950e8137d070ac1973660334273076d81870063bccc8ce4182133a0629c9c97a81a2b004d019b163506ff830a3ec1eff12943a542a049a81c29271010d04c84d019af075c41faf077942878076e4197836d066f40150c881061d81a2d63206fec1c272a8c95da4b04012f1317740ed0638819ab) (cond (Nat.blt j 34) 0x4038296f0a2881eae079e01e7406bec1a7972e078f0287a3c1dc19775bc082897981ce70708cdc018e9002a9cb41e3b0a1e41d96ec8cc19af065842dc29e306dc0197f43e6e6065d81c819a00a5882bc19620660676f00730a5d8bac7069d018e807089875ba64a05adb729d0e410c19a2008752205746d07c501ab7063f01e40075b8197d095210804197e069066c46063f4192406af419b4066dc19ba0a09800a5c029e80a78ccb5591594db80190c4413003f5914130037191c106ae41faa071dc3621065e819ad85ba62a0418f8063fc03d1941ab5501c4007e078982843881a6d0a5c0296a07a8c1e2f078b41f370a60a4d8286d0a6bc1d02fc29b70af06bb1c8428d1b0aff72988641681a419696e4064d41b630759661698ac1065c8191ae01971065cc1975064c019bb065d81974942a31b04bb428f20a3d3729d524100dc977051b060a6e029b632253953a36307e8819fe975a43b0403b59141071b729bf52c1181aac43cebfca7a0419c00742e6078942863060079e4b84196071bdcad41e630a5801a3e062ca5d6992c1064802e9906010b9752805bb8b9f71d50e41da7543904019040c107490196a6bd067c818a60a986c1006e818e0006e41abd006e01af2012f6e9bb4ec1006ef257b4ec1012e41920012e0ab801b7522012d81bf8012d41c25012d01c2e006cf2574cac1 (cond (Nat.blt j 35) 0x1068d14d818e07745a806bec1d41e2f0a0f81a31068c81d630120ba73f07b07c07d0ac0a91ec066c830bd06b8c1fb55e7081aaa06aac1a240e007ba41ea3079ec5881e6f06ac829310b3070d81a33068f01d240ad07b8c4fc1ae606e801aa6062fddcd69c1afa074078b8283d068c01a31075880081e630be443842a019b10a0f87ac28b04028c2e5cf81f7207c0ab0678029a707aa81e6a2fc0768d1bc1801eb06fd067e819b2066d01ba1061066cc19b56f70a4d029323284ae06307f901aa507bc81c33069065a1ba01adce0cc41b01979075c41d6f068fd8d8197b242bc1eec066dccb41b40401ec2e028b107a9c1ea306aa01e6b0a2a430e806a9329b712c107f880382942d9cec28af07a841aa646c066f41ead06df9bd0c941e690a29c284292700ca92204be029a31e70a2b0c07f0a70a7d01eee070bc195b906066c510670ac06591cd0cb41efc065d51f430a90ab064b2631d4a81067001e7e06a8c1e660a29019b106b9419c19a6329d681075a0d62f92a741a0400a7bc28a9079ec1aa0201ee9070a9afc2c1cd41fd78c60798c28a16f807b2f307da41d7a066a42d11981e3f0a5d819a81e20a29c707a0b807dfce066ae569d0a8195a642a052bc19bc277190864106ebc288192707300eba9604192d066066f4282f0678c01bd0a288300dba630428d79c1ce807090dc41ee3 0x10031020623600037a100306bac00c1b6c00207b9000828f101970e1002a1cdc10a2bc3b8206b9819fd33912906d9806420f807ad8e069e8069864b143dc29e41c1ae50c1ae9103801c70077f01ae0069c039c1e2607fbc2da99314ec10a40165c50ec0a2ec28b5074f02c838c1e24079c00557588006421104329906010ef0a6fc1abf07ac01efe0a7b41a390a872180429f506afc2d82a1d0a010064213041ae10b8071a01df406ae0015084c10699c2f87841d2f13a62907a88038f0ed0a8c9dbc1b3a0e3069bc29ef0fd067c4192706ae82dc1a3407acc28c1c660e90e80a6d01ab60699c29b20c18611029ec07ec4287f0ae077c17bc5e69934cac122d070941af70699c1a3d077940341a3206eb8282d07bc41e64077e9eb41fe3072b00060f8222b0708c1af5064d5e841a3b0a3074a402c1b360bf0a7ac28a10a3bd92a0ca810c036a194107c22423d077a828790081b3a64d93b0428a10a1dd9294ca810779f297b4ec1220064b0aa80083a80102e800c3b80082e401ed4c2ec1f81f1d8020e807b881ee0073ec1aab06ab028b40ab0ae068941eea16306b8c1ae707ae81ee406acc1c3706b901ba1))))))

theorem ok : empty (outer blk 36 700 37 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_case1Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 36 700 37 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v566 : CC8.value h 566 = h 2 3 6 := CC8.value_turn h 2 3 6
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2526 : CC8.value h 2526 = h 9 13 14 := CC8.value_turn h 9 13 14
    have v2765 : CC8.value h 2765 = h 10 12 13 := CC8.value_turn h 10 12 13
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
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
        exists_eq_left, v3021]
      cases h 11 12 13 <;> cases h 11 13 14 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 12 13 <;> cases h 11 13 14 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291, v2765]
      cases h 1 2 3 <;> cases h 10 12 13 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v566]
      cases h 2 3 6 <;> cases h 9 13 14 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2526]
      cases h 2 3 6 <;> cases h 9 13 14 <;> decide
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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,true)],[(3038,true)],[(291,false),(2765,false)],[(291,false)],[(3294,true)],[(566,false),(2526,false)],[(566,true)]]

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
  (cond (Nat.blt j 20) (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1005802e98ca01004f83658ca01004f02a58ca01004e83618ca01004e03218ca01004d82e18ca01004d02a18ca01004c831d8ca01004c02dd8ca01004b829d8ca01004b01d8c8201001b003fb700100300fecb40407dc00edcb004006600edca604006400edca404006200edca20405003b6e88101500dcba60400f900fed950400f700fed930401003f724410021000f25403b72501003c003b7244100400fdb91040085003ac000027c100edb94040000008f040372e4810039403b6a50100600edc860401003b7210100000033c100edc7604007200a987504007000a987304006e00a98710400b600ed9650403402a61941001ac0321d941001a40321d8c10019c02e1d8410019402a1d8c10018c02a1d84100185e00987650407dc00987630400a400ed9550406c021d95410190087653040500261d1c101200987450404c021d91c101100876450403c021d90c1001d003b64cc100b008763704024021d8d410040098725040000001f040261c8c100000003c1008762504006700b632404006500a6322040063009632004006100763240407c01d8c88101d00763200406c0194c8c101900653210405c0190c8c1015006432104040024c854100e009321304030024c844100a005321504020014c84c1006004321504010010c84c10000002fc1003210304000000ef04000037c1 0x1008a889e61d94241008a089661d9024100297fb68c241009ac28ffb64c241005dffb24c241007f6a61cc241007f87ee61d8c241001effb54c241007de61d4c241007d661d0c241008f41d7fb648241007c6a61c8241007c87be61d88241008dc1bffb644241001bf2ea44241007b07a661d84241001a7fb5442410079661d042410078e61cc42410078661c842410068a6188424100897e8c842410088fe4c842410088764c84241007fea4c84241007f660c84241007ee5cc84241007e7d4c84241007df54c84241007d694c84241007ce54c84241007c690c84241007be50c84241007b550c842410040f90030ff0030f30020f40048c4b03fb72e01004844a83b72ea01003fc4a03b72e201004983b72a201003e03b6ea201003e44883b72de01004803b729e01003c83b6e9e01003f03b721e01003b83b6e1e01003bc3e03b72da01003d83b729a01003a03b6e9a01003983b6dda010039c3c03b72d601003b83b729601003b03b721601003843a83b72d201003a03b729201002e83b6e9201003903b721201003883b71d201002d03b6dd201002f83b719201002f03b715201002e83b720e01002e03b728a01002a83b6e8a01002d03b720a01002c83b71ca01002903b6dca01002b83b718a01002803b6d8a01005a03b18ca01005983ad8ca01005903698ca01005883298ca01) (cond (Nat.blt j 3) 0x100ce8cde61d90e41006dffb550e41006e72e150e4100cc661d50e4100cc8cbea61d8a4100ddc6bffb654a4100a8ffb254a4100ca6a61d4a4100ca8c9e61d94a4100c96a61d0a4100b9aa6190a4100c90c8661d90a4100da4687fb64ca41005fffb6a4641005f7fb69864100d8c5effb654641009bffb25464100bd6a61d464100bd8bce61d94641005d72ea5064100bbe61d50641005bffb68c64100cd45b7fb64c641005b72ea4c64100b9ea61cc64100aa2a618c64100b98b8e61d8c6410058ffb54c64100afe61d4c641004f7fa50c64100aee61d0c64100c8c4effb648641008bffb24864100ad6a61c8641009daa618864100ad0ac661d88641004c7fb54864100ab661d4864100aae61d08641009b26190864100bbffb0c864100bb4497fa4c864100bacbb7b64c864100ba47eb724c864100b9eea4c864100b97720c864100b8f6a0c864100b849e661cc864100afff94c864100af7b54c864100aef714c864100ae44bf2d4c864100adfe54c864100ad7254c864100ace614c864100ac44b72d0c864100abfe90c864100ab7e50c864100aafa50c864100aa7250c864100a9ea50c864100a96610c864100a8e5d0c864100a861d0c8641009ffd50c8641009f7150c8641009ee550c8641002cffb6a4241002c7fb698241008c08b6a61d8241009d42b7fb65424100687fb254241 (cond (Nat.blt j 4) 0x1012b4c86a42c10119918e1da542c1011861d2542c1010fe1ce542c10108218e542c1010ee1ca542c101284c86542c1010e90de1da4c2c1010d61d64c2c1010ce1d24c2c100fd218a4c2c100fca1864c2c1010c10b61da482c1010b90ae1da442c100fb2192442c100faa18a442c1010961e54c2810108e1e544281010861e48428100537800dc9730400cdf4036e5cc100f811949f7fb65da4100ff3fb21da4100febb2a1da4100fe0fd50ffb661da4100fd8fccdb37261da4100fd0fc4dc32e61da4100fc8fbfaa61da41009bffb6a5641009b7fb699641010cc9affb65964100cfffb259641009a72ea5964100997fb619641009972ea196410098f2e9d964100e8aea5d964100efbb21d964100ef3721d964100ee88f72e1d964100ee3aa1d964100edb6a1d964100ed32a1d964100ec8ebfe61d9641008bffb69924100eb8eaea61d924100fcc8affb65524100bfffb255241008a72ea5524100e8ea61d524100d92a619524100e88dfe61d95241007fffb6a4e41007f7fb698e4100f8c7effb658e4100bbffb258e4100de0dd6a61d8e4100ef47d7fb654e4100ba7fb254e41007cf2ea54e4100db6a61d4e4100db8dae61d94e41007affb690e4100ec47a7fb650e4100af7fb250e410079f2ea50e41007972ea10e410078f2e9d0e4100cf6a61d0e41006f7fb590e4100bf2a6190e41 0x1010fed32a0a81005ecffee325ca81005e50d6d725ca8100fe6eb21ca81010c6d721ca81010d6d321ca81010ced3298a8100fc6eb218a8100fdedf218a81010b6d3218a8100faeeb1d8a81010a6d31d8a810109ed3294a8100fdedb214a810108ed3214a8100fcedb1d4a8100ffed31d4a8100f96df194a8100fb6db290a8100f86df250a8100fa6db210a8100f9edb1d0a8100ed6e3190a8100ee6df190a8100fa6d7190a8100efedb150a8100ecedf28ca8100ec6df24ca8100ebedf20ca8100ededb20ca8100ed6db1cca8100f86d31cca810159a9f18ca8100e96df14ca8100eeed314ca81013d661e8cac1014fa6298ca81014f25e98ca81014ea1e98ca81014e21298ca81014d9d298ca81013b13a61da54ac10139e1d254ac1013a13961da4cac10138e1d24cac1014b13861e58ca81012fe1e54ca8101381da150a8101499d218ca81012f1da14ca81012e9da10ca810148151d8ca81010b324b646c1013e68cb646c100cceeb25468100ce6df24c681013ce0caa46c1013c54caa46c1013bd0caa46c1013b4ca9946810128e1d2546c1012861ce546c10118a18e546c1011f61ca546c1010fa18a546c1013860ca546c1012fdcca546c1012f50ca546c1012edcca506c1011d11c61da4c6c1011be1ca4c6c1010c218a4c6c1011ae1e54c681011b1da10c68100baeeb254281))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x7b6be52c1014c7b63e52c101bdd4bfb67d52c10188fb27d52c1014b6ea3252c1014aee9f252c1014a6e9b252c101a9a1db252c1014b6dd7252c10148eea7152c101486ea3152c1013fee9f152c101496df2a1281014b6db2a1281014aedb29d281009d54c6d725d281013d6eb21d281014b6d721d281013e6df299281013dedf259281013b6eb219281013cedf219281013a6eb1d9281013e6db29528101396eb255281013aedf255281013a6df215281013c6db215281013bedb1d5281018de61ea52c1018d661e992c1018d98ce1da612c1018d18c61da552c1019e52c7b67e8ec101697b27e8ec1012b7b6be4ec1012afb63e4ec1019c52a7b67d4ec1015f7b27d4ec1019b767adce81018921db64ec10128eea324ec101286e9f24ec10129eddb24ec1017f21db24ec1011eee9724ec101286dd324ec1011fedd320ec1011d6ea714ec1011d6e1b14ec10128edb2a0e81012bed32a0e81012b6d3294e81011cedf254e81011a6eb214e81011e6db214e8101296d3214e81011aedf194e81011cedb290e810119edf250e81011bedb210e81016de61e98ec1016d661e94ec1016ce61e90ec1016d16c61da60ec1016c96be1da54ec1016b61d254ec1015ba19254ec1016b16a61da50ec10169e1d250ec1016961e550e810159a1a550e8101691da150e810108ee9324ac1010ced9320ac1 0x45f953109042bc032a413503ee8ca0159953fbad853a042b00724000003f043d11812912e1dd4000013c10feba08043fae86010feba38043fae92010feba68043fae9e013e56e14e11fb1f543d43100dc94304037254c10fd0b733b2f31610b16330a651080402994d010a6543804299486010a65318042994ca01c86d95b04025440410a6310806550c4241009521106614c42415eb12d5a90a6431804b886c10f87db721442410a764280429084201642851b0405f1edaf98b0405efedfca8a0406f8caedc8a0406f6baedc8a0405e9edfa87a0406f2baedc7a0407ad5e5ed9fa6b0406b9ec9fa6b0405e1ed8fa6b0406eabaedc6a0406e8b8edc6a0406e6a8edc6a0406e4b7edc6a04073887eda6a040736c87da6b040734c87d96b040732a87d96b0407305b3b87ca6b0405afba8c96b0405b5b7ca86a04072a87ca86a04076f5a7ed9fe5b0405a5edaf95b0405a3ed8f95b0405a1ed7f95b0406aab7edc5a0406a8a7edc5a040763d9eb75a0406fa876d95b040579ba8c95b040577ba7c95b040575ba6c95b040575b86c95b040579b76c95b0406ee876c95b04056dba9c85b04056bba7c85b040571b76c85b040579b6ca85a0402e3567b8c975a04056bb7ca65a040569b7c965a0406be876a95b0406b9987a65b0406ba6b7876985b0406ff537ed9fa4b04062bec9fa4b040533) (cond (Nat.blt j 8) 0x10feca28041dde842cc1e11d41d9dfc4ceebfb2281bafdc8a05dcd284ffcef4837d0054323042a1c8601a4c872a041b580e82ae402a190a014190a546c1a7c964a0404e22a653c3b60763108058a4fdd2ac88d49cdadfe81874061c96fd694014c40c1c86d53b06ea354ac166a3c2a084201063c82d51b04ed0032188012e1a4c862a05cb02e8842010bba2c631a0509d8c6810ba7428069f21928127d076431807d50c4241431950b045e31b650e8101ded2c09d17e19c885d8c2813e91fb0ba7218069f24ca8100dc9330407e267d776510bc1d03fb2a20146c0feca78043fb29a0173e070490c930fba878043bdcc42c43a43fb21e013803ee9d010fba728043ee9d2010fba7680402a1c88100a8742069db256c10715e74f94e547f4690ed3b73b132933326f1e157b0fb7208043edd0201c86e53b04a906a0dd09901d8842010764328059a0066d66b7b076400fea9404ff0184025d94c142100dc963042f9c81f855c003fb694172b7403b6e80113047c4e04f47af782890a1c914908f88e11d01983c2ea3656c1ba7d95b071db656c1baed87a043fb1da01503c43ee982010fba628043ee9920100a7602069b1cca813b23a6c7eda3a057bd6eccaf1cf646c1ba7d93b04d0a7310804856e0a75328071d764ec1a6c752a069b1d52815284a40652108041950ca0162c002a14c601 (cond (Nat.blt j 9) 0x5ab45b8abc01352281360095432044b0580026151c16a06781ec22e7e800dc843069b210e8101cedce418320bf0e00f04eb13052376d2235b30628818a41310f3067139b86d95b047b87b03a1fb9da9fd1dd002e9d9810ba7608042e9d8a010ba7648043b69da010fea7680418ab32a3247be4a847c6e4062956c95f0a88a818e95b002990d016e56b10ba6208042e9cca01503f4190842016226240ba7528042986ce9d364ec1183eccb19c19a3217652c1a7d843a069b214a811fb852d91b054019d715364ec13f00b74328069b150a81c84d93b0661508641f954219069b210a81b7d854a0610b646c117ea7ed84a04006184183f3b80f3702d12e1eb002618dc1061903cdb9dbc5bd5b869b20ca813e20e900dc8330721764ec1568270a6c854a042e9d5201a7ed85a0615364ec101fb018386f36f50ad0aa4a50ea0784e30eda878043faa1e01077442a52b5e8524a90aa060e199d5e55953fd3a4fecea4b8c98532ed402ea1c2010ba8748042ea1ca0146c46a42e3a8061ad0d0ec1aa19d82e9d02010ba720805815af10d2086542c1265a8d932a042ea0860100db81f01d0842013ed482ea18a01a7c642a044b719354ec1c63d51b05e45f0601b706101eedb9018276e24ba0794740b90674b2000007f041e51f5dc4025d8dc15683ea0a8732804aec8bd3b4ac58d418c1943fb29201 0x43f29d601522ca7d93b05cd407e027e5ea662063f4032e9c411ef575061c59c4e957848f45c05c83ca6d95b052b86d06dc91bb1be1a4408c80061bcea57af29f652c1064adae0e883f2982010fca648045c8029d90015214f7064817dcbedcedcb729f64ac100a7320043f28ca010db99bb89f32b610e81005dc29d0ca010b64328057d99b0bb8190c42011700a75318046c05db2b614e8122301e89e90187b13c061984e54d05e04f45e49b16e018eb061903983944a449d5c84981a802ea1d011bd5630e7060fdc9d8fcde4dcd6ed6bee9f652c11a022a13d13e13f0635f00a7542804184b185063c9bed7fc2e99020116b0c1c429d0860177343b167765168001ec1f02987f0d014f4183936d5a91391aa2b7351016a2e9b652c1202990ca0117a17d5e200643030468068c5a4acc2e90c201187d87014dc18333675a313313263323f5ab2e5bad954a0468c2e90ca01149ba6d95b045d05dc5ec5f859293214e811f100dc853040062d018b20af12752b7ff0756e973b421650b042e908601129320ca814280747322e4014b4182933d579129063999cd8a48d568579418b413963f24e96931d8a810e017a0ba4208068b1d8681426531a05098c42816fe7241721380ba6108069b1cc6811479006f53ff5198d9844a04bcb9c4b829cc820112c9853209059cf1f614e811e00018f6)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x1064d911f45ef2342352331f71f8482a85f47d57e418ed16317e627061c419a8067d02a590a01009864704623b2e5ba9d95b0448cbbb2bb61e812ff063bc48d354adca8639042e99520155d00192f067ac037255c16bd62d53f53d5613a50b87328041d90c20142fdc5430905df0cd0c9a1ea50e81230543f2a1e01a8c943a0429802a0c881001972065c0182f060b47916fc89089488c79c7a003b7280107916c1e45e8062f04c97901975065dc03b6a101064d57a48fc9f4036a18c100dc8630418bb06689cc43ec1c8029d944106e00fca72043f29c6010fca768043f29d20100fea760402a1c4811b1065c48065a5de1aa98c17e9490fd14e0fd8dc90805c1b8a0c6542c1ca8d53b0402a0c4810fca31804376852a2f2cad943a0400f81b13363f20018f42e56a91fbca8d95b041a4ab83f298a01062d43fadda0100a862204fbddaa14e8163072cca8d94b05daa10e817381e3302dd882010b76218043f9d8a0156b561006521005176eda3a05e8ddbe94b646c14be0fca528041908ca3d91b058a94c68162a310a047d80064b8192c064c98e57fc194c82011281a05a4061e03b9291da94ca816e5ca5d93b072a364ec10fca54805daa0ca81a54d93b05eba0ca442c176eda5a06dfb696817750fe7648042dd50a0163d542a91b042bc0eca76590729f656c10a472f4f7002e9d4201 0x6ea7552c15bf6ed4b1733577060d418392796ad6ab0af0eda828043b6a120100fea84057a002a6088100a9840054066401a002e1d101074007642004c90b26c095b0c208c0906b00197706e18c842951b04ca5442810b4210804186e4e6a62d51b040182e108201229427310a07698c4241005857d82e10860184a932a0406a33fb2606b96ff73306084193b06847f643950b05b70699d2482f65c3fa1ca0106187a932a041917c00062a58b418a76b5479067b88f98e49f99c41821261066b4d060bdd9c1940194c001829531a042a5c86014ac22418075a3b7014d20a98c68100b872404f0b821080485d0c2810188c19e2061f4187f23707223462f2732382741bd235639064b599c3fae1e01062c019e50679c9d019a200da973043a1f26a6eb1a60740e10750760fca728041d81dc1e002a5c88100a97420419e56c19bf7ee7206ec6a667046a3e8064d08b51b990692f000fca820403faa18152ea754ec124192bb8eda6a04e0e72d4a94982e1d0a010b8721804f46672a631a0590e546c10743108058c6542c10002a18cc1b86d53b0729b54ec10b86428042f192a4ca81a64d53b056bc32b30fe874804087a964a053f86bc5f8076f7eb525729530a042e1c8201017a89dbb2a19641787b818f75754336ff0641af018a01872066a45f85127324063d0f1c190006688183f060f419a0) (cond (Nat.blt j 13) 0x1a6d843a041950420156b0eda6280418e2118a9d0681007bc7d87e07c19e87edfd018b83f60b62108048bd58c7f00067ec1a670699419220649019e61a10a62bc0f72b96b42f82bd2f92622ba6be066c88a098dae8aedbb029c1a6d069a418787aa7767306fa37e62c62a5ba4f44720ef067819913fbf29d96416e30ba730805db0188f00ca870048b8f2a80e1066dd8849b43fc64f3158ac1869063ede3f30f2123a7d943a055e03b69ca0165caa0c6810019b32b0213c499405fc63e064b13b0aa42a1d0a010eda748049c025ba260528278065018ec182326708aac1917f54bc063e063989d91c09de9f64ca81007c03e50a8a9d9254ca817fd001a37063c8aa5a90ba48c81a396ea6bc2aa6ae066888cdde97f02fd3b9cf944627200e24d7f93a0a9c0063cc18f7068d818f1068d0aa1a8cba08c4aa5ab419a11f77795f90ca832805bf938819ac36825ba1ae88c57e82f53b1181d901866068ddaa0aa88807fc32a1c2010ca87480432a1ca01335a8eda6a059a01a3b5a64e0069a57c16b818742ca842a50ca011e72287250690cfcd5fc89402108481632062e88891908840063bc032ea041770060f930ca842806a365928123153a0b72108047ed086542c11fca8d942a0405ee060b2a3650e813b50018e20689418e02776722b72200689dae1aa89e19f019702217685ea0ad4bc72c (cond (Nat.blt j 14) 0x4db8e753981a0d949c87c07c5f9802dd5101b7eda4a051b8029d51011b520193f065a4326126223e23f6bd06bd58bd8ec18f3064cc193927c2f44b9a7d832a049fd3a89f801ec086818b58ec6bc186f6c6b51ec0064c88590c2810ca8628066150c241174640065b8196c06994c8dbf8d8cdb10801a285647a636b1e646606ad4d90cedef031d0ca0100c75440401d90c411e4265412e5ccc197d06ad08c819ff06b881871007432604c889dea1b656c13fd065e44f10c4a854a76d95b041a83b69c2012f300a870205b90182c345c802dd890117207f6757f91a24a117e72a531a0483ee16927d46a6bca84d92b04b063d40210c801628431a042ea0ca01368a83d91b058a0c42810001d90d81185966150c6413650eb017d18881836a84d93b045d9185da950a8113d23576a854a040064d819342eb6e632c3232ee12932b3fe2231ff2202daa99f818245f05fe00ec7550418e7062cd1060bf153a4ec1a42d91b048bd5ed6a55fc8c08c48d32b6152812343b0001931068a0192f069f8b99b84c98cbcf8c19eb5277696f90658c1a7a1f8067941aa8060dcba4ba89bc3d8fd48f8f9419613b91243f97a9069e0c9c1af4061cc1929061b4186b061f4bf403a551413310b65438054b41821ca6e95b06a17652c122122a066d4fa44dc4e07e47e803b29dc11cb9cba46ac6b0ff1ef31d7a52c1 0x10172b2060a54bcaf88e8afd4950fc9c00069e96c0193e062f0187472c67c009531304bc4984de89dc8fd5542931b054b007fd2b02a6064edc94006acc19bc066e8dc5db0ec41b23060d0ea018ae3b206488ea418a006c94dd0be8685280ba41d0ee91b9291fc01d403b69c810bd0e200fea7404d986060e018222ab2332340c3d002dd49010751f90a0001c42fc2e9e8019ea06c849fc1a6c06cbc021d0c4147f6e7061ac1fd2fc6f07c5d2a14e811f23e01e40731f51ef1f34f2001a6f282dd90201284062a0e6700ff062c818b05341ee196e1ca99208428106596a0b646c100186d2e90b742080418a62682690ba864804ee4da46e0006bc41aef06a941af57fc063d01af73672ec1734722bb0663ac460069a15f90d8d91da01a3c2b24767e2064981978066882d94ca01281982d061402dd91010b76428042dd0860123b01fc5701d2a0ca81663748532a0418a2a85d93b046fd1840065e0ea07c4192e063a8cf49c003729dc121fac029d908100a764404eb89b03b69920123133b33d22236863c064a01964216530a053d432988601a6d832a040065c01b611f53138829d88601635661061dc193f3a526e36400f9535052907d729fe56c1001abb06ae41978065d81a6f32d72836d37642a068c95b9ec0dd41ae13303312b613d43c2a5415a10b019a816b32e732068989f11801abf))) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x107e07b6b207c066f15b803e3162063a59e58ed8c5ac418f33e03bf064ac19272b6475001b3906cdc19f606bb419f43ab7a63eb3f44a806ac17b0182e7be068a01b3f2bd06aa81b6d063f179818b24aa068991f8eb87a4ebccd0eb1ec01aa42fa4be060a8186e06cf4fb01fc193c3e3061901a4f8818e82c4063c824303b13b32753bc3b22762b3588d01874066a14c0a89116167863a3bb3bf3bd2713e64204742b5001b3806cd819f506bb019f33aa7a53ea3f34a90689418f75a17bd0689c1b3e2bc06aa41b6c7ceb4ccc6e92e4c8818f900a843504ea9eb81aa22f800983230418ed063bc186b3bf06ce8fa419393e0061842ad2941aad4bb0609c5061c4af82b29dba4ec10620f96418e623313d23100b4324056947d9c064948a1d294ca8122e229066898b08840062cc19350652e0060dc18e326826936600b742405f4f62e11281f30f02ba0b866615082413f722f0aa22d22622a5290019ec06b8c19ea3a177c3e106ccc18643b8062f8f8819323b9060e9ed019fe06cd4acc1aa006d8c18f23ea4a0067f11f91d0e90e952d0182044ae01a8ea1008adcd8c186a06380af403a4301aa55bb0629ce98ea0ec49acb061a5929cca8152406b276144d58b9890ecc18b83b20a621080418f90085321069b614a814650018ba27e00a74220429d082010eda428049f0eccfb518693614e81 0x10b9852804006cd8dd818283c27ea4684fc4c006cb81b7a06be5a541b2306ea133224418bd7ff3753ed7f106b94dd9cfc889cd45f402e1d08100ba7460419a90618589481a70629dbac1aef06de83fadd2011e0007642205fa4fa8900feca6044c1fd019aab7eda6a0421734a11313611364a506b9c06204cd06be81af2381afc17584a972a05b847ac6e46805dcf84006cb01b7106dfdfd82e1d0601007641204da8f89f981abaa9b874a045c46dc036ea44106dcc01908441063dc1bb61f472737f7291ba06afc5e1f9c5dcafcce45c90aa546817f416d7ba16a01fdcd947b03813aced036a1d20112d43601e9c1a2f06da01b7406dd8800feca4041aee06b9803fae90106bbc02ea5d8126e43c000006f049981b683b7061e418357f17e94e906d801abd42e0a07b700ba8760436a1920106de018bb5ef5ed06ed10d50bc1925060ad1b428129cee8eed4b4420aac92b7062fcf9c1933064bd1f5e19d1c0067f819fc06d841b3f06bd41ae03b63b37ae3f333c06d9c1b653b4061d818327e64e67b8068c01aac3223f23b727b1f11a00fb3fc4a61e32e54b24b04e206ac81ab822506dd418ba5ee06490906dbceac4914b00321d0810ed8748041c89b848c01d0c8412a7069941f02d0edcb98ed8414acc18bb3e3064bc192b4796a9b614e81610a98c6810019e2067b0ff0f8099419a007a) (cond (Nat.blt j 18) 0x14710649036190a01193e53f41b690d964280402590c41a9643090418f223b4b7267724069a21f650a813840018ac064a01c652a36a406ab91ac9fa64309041a79238761264001beb06f0ed872804d7730639c18b1062ec180f06240006eac1be900a96370418a706c071d8fac1d9086011290074212041a7948192d5e923e068fddbdcec18b7069cd1a003e98d416205e44315c0259094172986c932a06a58842410db720804019484c10d86218053a83b61d601063fc18a50b75218041d50ca0152a5950e4100182f060a42a02881b6f06fd81b91e9e06ec9d063d4036a5c4106ea01c310da73280402a5cdc1601b2a4f4062988b81b42e1d020106f06bb4019509c1070c4e202d5086010542108056a96b81a660097425065d28cac14e8a972109041a3d06e8c8a17ac2821f64ca810018a306eb92a96542905d88a00754020418a953d0b7532807e9950241b7d965a052c000638c1c2023e064ac187d06e801ba830fa6a5d08641155f87842d508201a65421905ce94d82e1d520103e98c4241a963109052a01af801fd5fb5fe418bb06fe02e5cca0100da983041b6d06dd8000017c1dca654904037298c197a653a054ac19b5063a4186906fd021d4ca01973a60b065ce986c16f06ee62a975a63b0401d4c0c16680b9821804861cc2814fc0b52108042e14c201528731a0661698ec1 (cond (Nat.blt j 19) 0x419ae064d018fe060c0182e060c9be0bccbd81be4061a1c8818e822622706c881a702285fa06ce08a723650e817a3261060a52cc36a1ca01228536001c6806ff118d2ec18bf06ecd19018ed066cc1961625060c5bec1a6f2f006efdbfd6dc18fb5230018ae0a012712106fb81be406f982f42f01974064b82e8197e065999b99b01922070a01cb106ef81bac576063d8a9cbbdbc01c4195f00b8722041b7f0feb728055a8d0fd8728040361c90106c00fdc8404037208c156a00c872005ca41b770e1141cb2068d4019508c100fa645054ec1babb7d865a0419b433c4018f6440063b41c2e0b24ac1ad3f32c193fc7d864a06df6592815371053818f35bd0713c006280197063e065981ca32e16e2063064e1981744ad02b81bfa063a81c23070acf4a9221f6592814ea590c64110b527431a042ddbedd9e5ca8c2c1441a6e001c260aa063b61f65968106a06b0018e34a2063e41c240a8070894ac1933fa6421907e990c64100dc643049f1d801fc2c149d8c6810b875280418e65b0064fa65439040068a01a2087d943a056c40061c01bbd063c01ba4064d81c7307e06fa818ba06fec19b07a4770220063b3b68c824100b7324043dd1ed7e2a5908641735091d81a23067eda9d6b53800064a319368ec1277525001bb7064c01c6d2ab6aa6ac062d01bf506acaa508424106ad699084241 0x4197706cfd5a57f402dd888137706fa87b0c1e51419b26b83e31faf9543090550ea42c15e4b6da54a0401bc1bb3f71bd001ba1065e4032e14415fe06ff8dc5cd07981b38182e14ca01001c607d4dd2804e418f462616513f070b0193257240032a1c8106dc419630678c1aaf537394b81975066e41cea7fb73128187b06c941b356b51b50609ddb68ca815fc853a90b0721768ec1854a93b06a17e4ec10054303059fd5cc2d90c2010ed76480419a101fc81a3407385ca01a26524234072ec02d949016e95f3060ae14aa46c17b477443d7fc06998182c5b2c8da53a040070c81c2b454a51c84ac192452a13713106ff81bf6132070801ce9354c8be57997e01bee1aa72a6a206cb01a6e06a80899cc87066d9591888182c00dca8304037290c176da43a057b5bcea17e52c1072cd5a08b03b5d8a01067f40070944c44acb5240738d48c752c5e01a467c069e94bc1cef06fa1c9019f01ff22106ed97881b3e06599cb10897d81cf142b071d419a606c993e81a20220069a018f606d801c773f506f881ca5068d01bf033512c06fe91b0bcd7c96d82a81c7b069c01bf843b2225ea3383393fa1ac117f93acfdcfe108018a2067f29d7652c122906afcdbddaedfb616814230088b1f610e812237aa00a76220489419f7001c6b071a454fd111992f818e206ed90b119c18f0063e04ac3dc1a7c))))) (cond (Nat.blt j 30) (cond (Nat.blt j 25) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x58d11cd9c01aa866063e071812e41bbc0719888721b64ec1263081a7f2f61bb76943a6295684762643b42b23b01f773f06abc00699829d5fc1cf3066d824e8066e99b92dc9898c81a28077672066f84981c6c1ad1a8071d93887e81aa047522a6e05674361e5001ca7072802995fc1d95d95f939c6819c41979066f41cf21251ac1a6071cc1c6b1a7071d4193b068ad6e59b41ddc00da872041a01bb80674726819b45a6658e81c6206f88a06ae00150c9c1061f588c02950d4100dca5305db694e81b7da54a05db294e810747bc00ed874056e4bb0786a1be56c1069d07c00071f41c7641e07c5744419ab57d63123b2b94bd176064c598c196f5af07a066cc1a211a217c071a41b5f06ebc18af068cce57506c56c0668418c19f756b06a728541a049728531a05406ff41aeb0f91f81441f306795bacfd8fdfe550c641543a91b057dd5001c34068d819f84331ef1eb014c6a42c15680da5328057cc0853a91b051f00150c4416b87b40b6431804af819bb42b1e9018e819a60da8538058b41aa51e500217316d070e81b559419605a07819a406d9061e462c001c6d17216c070e41b15901cb6565714f019bd070c45b41c3b4ad166064858cc193f57fbada87a051dcd9419221290ea009543505cfdaed19d4819fd92a54e81001c6907188a0685604a916206ae55858538065fc1ae30e7 0x7fa9d0e410ea7608049f82dd84201a76d94b04be819302e272a861a040072d42ed6cc1d255b40ab5ab068b0413a7b0067a96f19c08d01a2643772407280f941bf8593f019ee6a24eb1e11bc1bb072a06b48c4021d0cc16a5072a4a96dd364ec11ee5f65775a55a4001cb24c2e16c42a16a16c01a33074881d241371be1b8072941c7d1b90729c6a88068e471819e75b966f66d06fac1c752305e027122e5a7481aad06abc187732606addffc22e22392745a44a65a3576001cfd073ec1cb1136142dd6bc1d23067996e19b81bea5bf66c071d01a3822f5b00a75a7071f06f46e06dc1ca41a948727022d44187606ad81aae325068c969819ee188b802dd90810feb64806dbb696814f50679d9ed390fb95b41971071952ec8c07a0fd4fc01b697f33e8001cf9072b420a30b35ab56c065b15b44c9ea0b892c1ba80073e01cac073d82c96a93cd5ac196f0718c2880190c9010fa067b16c41a32316a9684196a56b065f01cfd1301b71b1201a1e91e9803255001074f81c6f071b49a90ad2b41c23065cd995b9c1abf5b1125761073e01b27068e4026189c1063c190a542c14fa0074200053a0db938c1b7e063d9391ca0c9cae92f43b69c6014e436e0ca82180400aa5a267506b841a2b141e8197506efc19e1073d93ac4a46c06a81c77071bc6ac1c79066e419bd06e840254c8c106af81abc) (cond (Nat.blt j 23) 0x14ec27e27c0c1bbc097c0edd6b5a99a91ad81c223f92684ff2aa26a4be4bb4bc064e81d72062b018b806dc01bb006ed93e55c5cd09fd3f5da039c0074d02383b97994bd69c19ab5ced02f819b906d9419fd0679c18b173f37e5a4372366001d330bd353a83b57954b969819aa58ecc1a01c7e066e01d391f31ed072e81cb2081d3506d901a76067f019e67e0062c1cf81caa0ee36f5a30ef37036537f7e41e03a05383a1066b948419bc33133436d36a36c06ab800739954e00ec5e4074d97942f16f01a3d313a49e519c9ec19dadc1d3852d072c47c87b41cbb5ed3b4116a9a8da85acc506ffcfd89953f01a276712a72d3a022a84b906af418b52eb4f606195cc53b00073941cb01f11ec072e83ad78d4b0ecc6f41a665ba0bb2d3a17b1a8002dd91815e35ba074d01a3b2770653f442d4652795a84c98c3654ca010095431041a23074d1abd3e0a8c7428727fca52190402a549810a92108041aae1e5072c90841ca27284b96b04b42ea2af3f42a43f53222a52ac6723eda85d92b05481bb40214c801064f8ab8a9c1b782a62a85ee2a9001b6306b841a79064b4187f063cd2b8a84518bfc19352e71c0072eca703856e41d2b5ba0b15b1068c819f8074b548858079c7841cae072987881cb01b37bc7b6067f019f0067d17888ddaa19d93c48e89f0706d881ae0069e0894192c061f818f2 (cond (Nat.blt j 24) 0x48f0bc800749c1d20604997f906276bb0738dfe43d81bc9fc1a7118706eedaf41c395ff5f66f106cf4d4828c9a43b61520100dc857041fc1ce922a2256af5e406cd47209281a3f075c01cf35653ec6eb5342bf06352077542e4f8194a0b9830a843280418ee7285b843253f2e72e82e62e962e001d23073f01ace4f6504897e8c6236b7072fdfd43c89ec1a6d0643208054ca442c106ed41ce542a6eb5f95f007d6b7070cc98edfb6128152307a2252206aa5bf06cc002d50d4100db9530402e551810b94328041a360759c1cea53c3e36e252b2b6681b2e06cc802150d414f92e5061a6dfaa12812f8ea8f95b041ae92e54e5001d3d0c90f75ef5385b0066d0180ef41c839c1ca8072f019e237d070b01d631761fd1f7073901d3f06db81aa00689819f006c91fb1da13d16b5fb8ea4ec1588ea98f8e94eb819b83ab535376061b0186a33437a728631a04ddd4a8ce819e5001d3b073bc70f55ed5365ae066c9e3bb0705ee0e55e5072e819e037b066b81d61174075947ec7d41ce21f6073901bec06fa01be60ac7e87ea00d54350403d50d4176e764072c0cd9ba16a4595aa1fa97d0eb14f81b6a63adca865904da8cc319364ec13753a1075be1ea50a81329520001d35074cc1ce9601a83bd79c1d395e80bf5bf069814c16a019ac072813d9ae81d3b1f51ef072f01cb41f0072f8f46a 0x1074b01b2e06fd819599c1dbb061901a7e874c93b041ca1676069fd6bd89c1a2b073fd6c0025d0c4106aa81aa8076dd9998f41abe06981a81ce01aa40eca768054e4029d8901166a74c93b05be4029d08014ec0eca428043074dda958a189caad3c02e0a981cf500a6431040183ae90a0176277e4ef06cf81ab02be0019f171a63c5a5a9b762a041fc1b2e0fd074801a746f0069c9cb81a7a57e6743b10076427041865275061fc1cab38453013d67f63f0eba6280504f166806de01b740608b723e56c1001c66067b17074e41cfc5e3558dc1a32379359c9ca81a7600ba763069db64ec1a76c93b051a003ae9d01365071a81b72ebaf98b04ac49b8c391d800679915ee072a0f6310768c1aaa068b19b01a28724068901a70076948f55b1498182e069a01a6a2f4b76d95b057a4ab42ea18601573073d11983c41c66008621104196b066c41aed06fac9acaa01b2f3a4061cc183dc76d93b0772be62c1ecaf98b050efaff71e810ba85380402ea15010feb628041b660ba532804a951aadbb296810019b900da9810588c19fa00a8744041a6b2f553e06ca41ae1063a4193d260367001d2a0748c1cee22f22a229073e01cf61a812962162256a075d41d736f40f95f9069e82901c9b06ce8298c553358a9ad0fc4e6e06be6f03c1c3c4332a2539069909b0b917a41a0400b8741054942e10ca01))) (cond (Nat.blt j 27) (cond (Nat.blt j 26) 0x1373077adac59c81a74078941962101caa5f4002c10ca4c2c107088187e7ae00fb59b00250c4c1062b11c021d0c60187c964a0590a4c6c15fd0649c2e990a01069c97bc3aea1e016f50029c18a2075b8029d94c106d941bad065ad98c03654d01077d46feca659041a6f072f57b41a71069dc1cb516fdca765904a43446a43872a931a0509021c84201001da80a0061ec1d67069ac1cb95e900cba91041a6c069c81de100ca867040329d94116876cfeca959043b298a010eca728058aa4c68142a42e460001a2f07823c00ca98104025950c10729dd8c8ddafdbcdd842e1cc2011b8061e80068a41de2075d81d01c99d18d41a3767566c0699cb0760710646f3074d41a6f6af069ad880a13fadd96417300608addbb56c167106fcc1b2506aac1d396b3068f41a633a2001d73076fc1ca0068981c41bd9c41a6c3b3067069a18a43b29d2010698c1cad631068cdbbc1d31b86d93b041de94305fb0789dd881aae077841d34061a9fe01820701aa827f072a83b21d2017a75633135257254ed5310eca328041b3866006eb01ba86f6ec8f95b053cd4941cbb001db9071e81a2006b075b57dc1a59ac1a6666c663068f802e1d18106c06768eb01818ac1a2d6e9073841dbc06b8da95cf41aa90619e1d364ec1101aa007291a074b8e06da0351600dba74041c7f2e32a5001db5067067f01b66 0x176f075ec03260881063b81af6078dc1aa8078a03ae1ca014a026d4a122c23a982a31b0403725941075b5ac81bb106a23e23d001aa2079840365cd01071ec025cc0c1061d018ec06d06bc9e881e9bc58e9ac81ae406ba81ab606b076a81cea00963030419bb6794a8001df10ef078ac1e296ef06b881ae07ae6f806ca01e3f063a81db606ae8309cc0a79a9d28018ec4b64c00ee077c02078a1bb9eb5bdc1e3e06c9c1ae162962a063ac1e76492d40078ec1d2206a901def0ed0789dbb5eb01af006db019ae07a958e018f206c9818e8076d01ab848186606af81d6a00c9832041b7f067f563f75c1dbd624071b5ab41aaf078c00329d9c1078b59dc03254dc1201eb006ef440636256263b6066b41821f24ca81067d90c41a3a0eb721805a998ad463c06594180481cd400e7766728076a03ae9d2015419f1062869d324ac163a67063c068d98a18e529a19324ec166866a669062cdf8c0077f5b8c1abe3ee87c931a0419bfa7c931a042ea1c6010feb718043ae9c6010ad001cf2076f82f41dbf062e01da4077ddaf41aa8073d98991c81e730eb732804187f00dc9550403714cc100ec955041abc624062fbfb150e417e300ecb7104f8803b29d410769c1ab168182f070dc1d7f070fc1b75060e47674a64c53b04d8451bf0eb7208041a2372a930a057bc3ae9ca010a1001dff0b1062b01e67) (cond (Nat.blt j 28) 0x49c01834ec7fa6b071f650e810ec730804006bc01af20e5075b0bf1ee01dee2f44f2062b81bb66f8070c8bf81e6a07bcd4c4193206df0bfc1c302a14a030a8c197a0c70649b197692c1001aee06bc04e438c1d6a2fa7b6077b0bc93c018ac06ed1bd81c3007bc54bc193006db81e222fc079a01e79073c81a22067b89fc01c840010a506dac9fdb0eb710804197606fb01bb800b751404037219410752108041821c65da3b06a59486410668c006ba01e330bb07588bc9eb81de42ea4e8062901bac07ba549c1928079ada27706900eb87405af0b001ae61c02a611410b8074fcbbc1de1072ac1d21143421760b053901b7a062889e4006b8c2d81d3d2ed076fca912a4021d08c147c001ae112a00c9842061324ca81984a32b0418a4073d0012606af41abb062841c2d062b5406cfc699f95c982c0ba41d37078d4b9de8c5076e52f4bf11dcac41b352bf075f4ae5df528cad01d710085420041cf200c9850066168cac1001e2306adc1ab906ac44891072ad20ac074ccb8ddfc2b818f92e5078c41b3707988b981ea200ec937041c2406f821d30cac106db41875061cc1afd076c49e09b09067a49981b330096313043ae1d60167506c961f2596812a30754308041d50c601009430307e90c4241063a1fc000f806abc1aad077e81b65061b4186b2bb0789c1af5076a42881d292b9775264 (cond (Nat.blt j 29) 0x41d3a63046076b5bd6a0727069a81a7200a7431041caf072b41cab273163061ac1dbb17aca4d93b0459000c1eee6b100207bbdbac0141e3900b076f00441b3f01017d06d8003d206d840441da300fba910403c1ea237b00e07a803e8040186a00f301b6300e06da00341b6f00c06df802c1bb100a06fd00241c27008073c801c1ebc72f00607afc0141ee00046b4003000002f04006bfdda03c81ce5075e4ca41dfb7e50c2713fc1bb5062f418bb2b4001af406bf81afc76732a079d83c41d78328077e81b767e4079fc1be207bfcdc8dc5988bc42641dba7be53d064f01d642bf06fb0cf4bc818a2076f8be8bd0006bf43c01d773277e332a09aa5988bd01beb2f233c2f107c881dbd2f9001afc16506f801efd0ef075d8c99f894ec193c077e01ea53292fe4fc062e0407ca41ef7070e003258941081d7f06d070e4aa92a419cab01b6b0682ea2e90729c1caf060ec1933001af806be858c3b41d743247e0077d8bf13e818b6062e01bb006ef9c801c3a07bed4e4193a073c0c981e7206dc81b7807899ee8906e26c065e83101dea3326e0077a01dec2792ba276072981cae274060e061c8001af91620ec075ccc8defc1df52fb4f9062dc1baf06ef5bfc1c3907be94e01939073bc1b77078952075f4806d26b065e40321c90100c8722041de732f6bd077941de92762b72730094323041ca2 0x12f52a000aa59f11e01c6a002887d82b02bc2901f81e01c31063941e6d070b479c1c2f1ad1f80065422041ae20b8542804021508810a85428040150c801472629062981c6472d0ba8428059d52ac7b54d5ca01b2b075a4a8c1caf27fb85d93b04007c0a20780a71ee07b7e60719d4cdbd98ed9e4187b0629444f50739db8de9c206ca54ade947905d4007b0a36f27e5079901cae072b0af05eadf6a16810002dd8801069ac1aaf6ee071d4007807907d0750a207f1e90a07e00739801d4c8015be0c65328051998a41f3f074d018819ec06fa81be80629818a4061e81e2207ab019e8067c01c2ac943209041d2b432910b05b9003e551410768fb1be56c1441e70063b0de4407dc41a30068b019b440ae5ac8c1ba062a818be7e27ab6e075a843a069d7252c15f6077e000700741e0067841c236bf7b7072f539c1cb91d4066c5500c7622041e6eecfd87a041e67d85f94b071b610e81b6ed85a0418b6006e80321d04133723e52c1ec7f94b06dbb216810ec7528046bf1d7652c11ab006cc2dd50e010c7543806dfb21681ec7f95b07b23e52c176c843a04197e0ec7628041f3a072952cc006ce0b5c02e5d181072a41da1421a90b055fc5066982e54ca016ad00b9545040150c941066ac05057974d96c6952075f1091ed01bbc06ef85d8183e079a89ac1de8066981bf8076a1df5aa81bfe)))) (cond (Nat.blt j 35) (cond (Nat.blt j 32) (cond (Nat.blt j 31) 0x10e50eb0ed0f00e12370e04b96d1d41eae0ae1ee5ee07ebc182f73c239265072c01a34071e81c70071c818f6064981e722402150dc173573e069075d5a8e610842410ab0b10a6feca90907a908424100a84220403b2a18100ea8450400bd0e30e50e80bb0e10be0e45e6734073f81ea6068b01c66220641c6a063f81827072a001d509814b0491b12a860653c1eb90ed752806db5d5281061bdac01c7f2f24ad074b50994c2816ee0095303041825076ccad86dd0dc00b70bd0e20b50bf2290e00b34675e072e068981dbe073e1407a801c601fa4c1c62063a01e64060841ca21e022b4ab341d2206bb801d908410076426041fe9074c01d2e071e819a0009310305cb5aaa5508424172e07790197452c6731ba1ee069f81a7c065b31d364ec1842a91b07b2be56c11f907bcc1821baec87a05e8d0f87801e38002e42b02c91f10f96ddc9419fd076d41cef2c015080c14a10054215041e75070d47bc80eb7428058d422e34b8071c000aa0b00b21fc0a90a60b50ab721067e41db1073ac7070d418bb078dc1c37063ac1c33062bc1e731ed7f4071d55843068c42f54e4c89eccdcc1e7d07a847c86a519df8c68d1a01ca5a7c764a0400b01fa0b30a20a9070cc18b9078d41e71070c47ac1ebf070d418e96ff06cd41cb91a773200dca8104acc1d720729a14aa42c12ae2a77f32ac0628c187f 0x40084b81cf3002127061c400fd07f981fe412412227813112812c1250a19828386663999c1de707794f35d7de071ec1937064d41eb307cf41ebd6aa069e41cbb079edddc186f075d43add4a01b75d94b0429d50e01064e046ab0ba8438043ae9da01262001fbe0f707f803f84a03f09c84ac488480756f5d9071d4192f07cdc1a73079d418690a0c998080778490a18180eb7608041bf0078c03add8a01075a403add9010eb621804192d07aa41cb176d06adcd901935076cd8f41dbb07bf41a3f0b7076dda801c73064f4196f6a31e7ebfdcaa0400f107ee81eb926c0f80eb0a0e8282c63a0097647041dba0b87438041d6918032dd041077801dbc079b819e2066d019680659bb1fd52c1194e01de9073ec282007cc4a63e241a3787c943a044ac1b703af07a881eec296b0db1cb20c68166f003f83c49943997f128c1a539cf0a0941da6076d802dd0d81289076ec1db7066f419610076424054cd39031d90a0107fe81f2b063fc18b5fec7659058dc1de2073d03b1cca01432950b041b681237e60b73108041ee30798d7e9cb18c6815a2008f03d43a01a6507fc81f21632063e41a61070fc00e90f40e523b07ecc1da800985430402150cc1761070f01c3a5360c654380418f7063d418eb079cc1efd068e41c7b078ec1d7d737070075075dc2981d819ff07b941fe60790038c1be4) (cond (Nat.blt j 33) 0x16a06e7060c8013c07ee8ae01845c458c5901fab07be41eef7f0408c4193707de490818e1073c41cbb0a0a01ab3068c41f7f07df418760728c9981ab71f32271ea060ed9a41ef3060c59fc0170166167060065d81974061c01f7c06506ac8196e066e9ce85065c019bc0a653080418e500a652405d9c2b01eb44f8074a01e3e076b94d43add920126101c16269cd81f7806ab81cea07be01ef6146730062a53fc1d3c32306f076c9ebc1eb20629add764ec1062983add52012a8005a5913f5c4bc6065bc196d061a41eeb07dd41ef5781d7706aac19b30739dccc4065a41ef32780eba64804eca9b21d28172b06dcd3e81d372fe06a076b5ea81ea3079f5ef94004f04f84dc18b8062ec18bc06ec818bf062a01dec0eba328049d41a7100aad4164160073901cae06a981a2407dc81f70061a41c7623906aa87986f4182e07b9bf7219641004d84fd0485881fab2a907ae81ee027877faea56417317e37e40b900ba84405eec1fff73e6a9feba659041f3b202ea1520100ca853043062b41e25074dc1d23072f58ea542815f706d981b6e7e6060ac013b07ae41ef10658693254e81060e81ebc776fdc8539049a41b71076ec027f1381c4a43f81eb607ba01eee066073d81ca200ba85604193d060dc1eb977377406d8c1d270769e95324ec10ba542805e91de1ce41e71079adceb723e4ec1 (cond (Nat.blt j 34) 0x7faea4a41065066ec19b907cdc1fe106bdc1d3376d355f15f42dd906010680b7127006541207afea1e8106f801df8078809063c19bd4d070eca878041ab706fdc4854a92b07ea1486413ac57c078c41bf70f506adc01a4066f032a14a0157353800bcc6806b0ba4ba072ea0ec76480418b9005c06801bb8077e01ee607bc01ee05bd5705773e1736066e001a90772f017d16f17a0790780609019ad07ed41aeb0749dd8419af07cac286e0758c02a1914177306888b943dcb91bfcab0b9c1acba01e2e2ea081ee4572001d45e01d81f33060881fb306ba41d2573f00eca740428220ed754804036dd5c107ef01d743327e72dcbdfcc03b29501303b150a01ebfdc5a05fb0007bd05d06801c01b8b9c1bc5985c5007f80d00edba1048fc3b2a12017fd2ba00dca8504c06684197907ea41f29242860075b41d37768068d472b2072501d01d5be16e4036dd541070d81e22079b01e6e726ba8d93b06d5364ec1069d1ca003ae950107ad43ad50a017bb7e7005dc1ef306716d065065ec1fa306ae41cf507c8c1fb7735065d419e100dca7505d814a4cb418b1079062c01dbc07af1ee4007ba41ef1175065e403b2e84120aa5cc81ca6155943b299201004f41fbb2b9172164165062072a88c8193807de818e2078e81d6c074e01cf2072f0282906de81ab4068c81fa0072908a17a59a81ab6 0x1143650ca010c1b390095437041b3a0a0881ab6101862067e818fb062801a7c077c01b3c062c418b0007cc6fc7a4cf07d438c798394390cc8282d435ca8d96b04193a0a0c81d72075d1dac19f80a081db450074324057edef4183f62a061f5fb1ef9f91ed17bf29b652c13a02f67a4b7eca5a04af989d8a9df1dc1ddc00a0e47c03802f819f407df02828064fc2077801daa060cdeec1e3606aa03cc1e8e9cdf800bf1e61e0768064b56d82dd90e013a80f13a906fe01bfc0095213041e3b07894b841e2d57763bca6d92b050a01e8cbd6f592a14e81776079c5dd403311ba1b00ba68032a10810698c1a6166c39ed03b018350768c1e2f06cb4207c941c2f6a606bbd5ac007cf86e02d8cbc7a06f46fc6f99ac1bf2076b819ec55606fd81e36007542205733fb2a4a413f807da19bd95c0321500107e9c50798d6c8183e0819233e2422006d0790cac1bf20f8071c01efa6cfcbb2be4ec111db28ca816001b13281e106fbc1e2f0789c3d4567e07c9d85aeecfa87a04183900c85310553ed76c832a0401ad0ad324feca919054f81bb6078f81c2412206b9001af0a090c886846b8192a06b70bc4183d060f82ea106010a1e428a910192a07a881db4074e82871841950b041c310709db9d7b02dd04201729068c001b40a0806ac2946dc6b06b829c6b4bf8192660bb5e9c1832060e7faea4641))) (cond (Nat.blt j 37) (cond (Nat.blt j 36) 0x41dfe0b64218057801ae5065a001f22220fa3730a0e01b6e07dc81daa07da018a7061a41868063d402e9d1010a3b81c370718c1e71060bd6f81f61060c018a4a75d93b04c5271e2007f428723701f42293660a1841d69065e41ef10788c1def076a428e0070c41b6b06db42837064a018ab074ec19ef2ab0a0c419b16a00758401fc1f20a1c4dbc8a043650a1801d68542b02830075802068b0197807bc01e22077b81da80a2fc1c3006da81b6c0a0d99fc1d3a007ecdb87b47c47b88947f43d889c7f03d4332a076c41d677a306d065b540a19c1f633640a0fc283306da41da507db4197d7e60b52f400a864205e8028e707ce17ade95f8c1c32062841e76079d1ef81b227b22fe1295f2007e47acdb08948847d83d43d01f6107594d88283d06291fbc906b941d6f075b44068a6a1b256c1076b827e55ee328007a43cc3c43c888cda8706b8c1d6d068a41fa50095433041dac7ec62076b068881a20068982939065f0186e07cf81d6207ea81fa006488183d0ba761804183d072ec1ca907c8c1c2d07bc41ef3a84c93b04186e061841f36066061ddde7b23e4ec1b7ec84a0401e81fd0ed1f91f0364061a41aa37e75e4064897bc1a21074bc1ee5075f41cb56e47726f0fec865905bec18ed0a3a41c2e062881f3c0ec8218041ae706b94032a09c1063b32b64ca8107ddc01e21f80e81e333f 0x41ba3063dc1d6d3bb00da86504bf018bf07ee8292b073c9da818e1766063a0bec18e9067c0022e3a212a23b144e4d075ec1da568193b077941fb97b70640a1008b88e84a0e844a48ac4a84062998d8c068063901824075e8ddc2872062e402e9d8810a19ccf41876061d0187500ba764041ba0078a01cfe073c81f3a079e01c72077881de407cf01f28061e5a99fe41aa667207f801fba07e06299ec41bf6068b018ab0628cea418a55ea008dcf068ec286306de41db5101fb70828fa5a3061d0022a37d1fd236339077801d76381a3a0a18829215f23730a1b818b5099c01f01fe23ed1390c87c1e7c07ed01879064d81e26061cc022937c1fc231235081fb5341a390a1841b77076cd2338076fc73720a1b41ea33e35fc061c84e16841c63008a07ec89c4888c8dec8d08bc8ac8948a8490c068e0286006dd81db2068b828ff07ab01a3a07ed8cdc1de0076f86065c81e78075d0dc4286c062cd69c1a32069f0182600a7524041e402a1c981065e1eac18f4066f81961179fec821904193f5e306e956b4edc019084c1060e81e705e4324078d802233761f622d0ff22f2250fd36c0a19c1d6f2ccc81db9201ff507f941fb707eb47068d41a33064bc1fb10a0ec186d06dc57941dad07dd402a1d181068a019a4074068b819747a707ee03068b019ba064f41820065a0182a060905c428f1) (cond (Nat.blt j 38) 0x176ca83a042ec1bb81790086431041cbb0728c2b81ee30638c0085901979009c09ccee898c58c9a96078b41b33060f81dbf076f41aed06aa41a790e307fd42e06081c7f072b52b81ee16ad063c8026726f27226216254ee45845078b0183d06bb01b32076f81aa80e20b7206dc906a80e4a806ca02937071077f01dbc069e01ff418699bd81a766a07f06fe073d01e78063ad1a041b836e1c3b210a01062fc1aff628430a051ec013e06cbd1d41e29466066c4183b009ac9b88f898d113e13d3b5101e28060e45069f01b2e076e81aa40be292901b240a4cc1b41df8076e01a7407fc321b652c1069c46c01ca17ec07dfd9bc3b218a01476368009a09ac8ecec8980e13a13b07894183600b6544041a7806ca81db606a802e864a006c801db4069c01fec069b91c01e3a00642120418ac7e807ebc1c75072841eb7063880089a0932d00620eb88dc4dc4d88f8a0a3e028f60a1d418a40628818a3068c43b2a1a0107d06ea01e20074801ca007fa3fb2a4e410aa5e4060c01f35072ad9fc2e018e447b4a006bec1fab062f81c7d0022647ad002131062f80108d56d400c1fbb00307ee00081fb56e8004b84b028a63a512d20182863c081a3c06ad0bb4bb8023123d22812d0a298e908e48c07062a41ae33c1ac18e7075f4de82875062f040c1afd06bbc1962066b41f25078dc1dbd0a3d018f8 (cond (Nat.blt j 39) 0x10e100eca840428bf3a786a953a0402a82b907c2a942007606606af41e3906ffdc68036a4cc10c1df04a02eb70ec81cee4371bb084a0e90df12fc1b3c00ff8a8c1eb1074ac1e7d07dfde801d6f7637e3071ec00a3fc18c9fc1bcad8ff4a986981d81dcaccaa4a88292e06ae81e3606ff03b61920100db867055b64d93b0403654c01066941e7807ab01f7a0a0d1c901ae837e34c33187a432a041cb3075a729354ec1ba6d93b05ed8d145bcc00eba64043ae1d2010eb642805ee0060aac9ecfc89f89dc1ae1377078ac1bf1079c41ea57a05eab8eca4a06e3b29a8100b874005ec1ed000a3c0a9c9dcfb81809e49e89bc1a028296f906af4dccdd5dfff72a564106aa819f60a4f41ea007db9ed8be13d9e95ca544281ebfdc8a041fae4f5b7eca6a05ea8297a7a337e7a6ca3d51b05ca8c428100f9c9a0a8018c9cc1e2006f881f7006da8be020a088d841fe0065c01cb277f0028e83e627f272309a81b6907a941dff06f943b219201067b82935079901e78076d8ac43b21ca013770a5b01cf1072bc1ca77ab07ef46801927064a9ca41b2307184cec027728f8dc589f00321d4410828a766206ef45f81df9077ec1efd5e706a859a01ca907ff418f4079b4026707fa01feb27669427a3e126a1db74800fa9530403f254c100fd953048c01aad069f41a7b069e578c3b439c1ff90a28d8f8287d 0x10020d10a0402d42ccb12b00330e064fc00c4074d80101f3d004259b4010af50d04c8010a073e80102b82b048800c2b44e800cba428c2a58d4010ba01afe006079940181cc1c8018b881aed0050a1d80147980141c240050a39c0141940101b5a9800c28ea0020a5a802bc2b807f4232ac06b801aa4078f04))))))

theorem ok : empty (outer blk 40 700 41 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_case2Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 40 700 41 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v566 : CC8.value h 566 = h 2 3 6 := CC8.value_turn h 2 3 6
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2526 : CC8.value h 2526 = h 9 13 14 := CC8.value_turn h 9 13 14
    have v2765 : CC8.value h 2765 = h 10 12 13 := CC8.value_turn h 10 12 13
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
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
        exists_eq_left, v3021]
      cases h 11 12 13 <;> cases h 11 13 14 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 12 13 <;> cases h 11 13 14 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291, v2765]
      cases h 1 2 3 <;> cases h 10 12 13 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v566, v2526]
      cases h 2 3 6 <;> cases h 9 13 14 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v566]
      cases h 2 3 6 <;> decide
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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,true)],[(3038,true)],[(291,false),(2765,false)],[(291,false)],[(3294,true)],[(566,false),(2526,false)],[(566,false)]]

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
  (cond (Nat.blt j 19) (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x107c0e20edcb780400e00edca780400be0edc9780400bc0edc8780400750edb8780400720b80edcb680400b60edc96804006e0b40edcb580400b20edc95804006b0edb8580400680ae0edcb480400ac0edca480400aa0edc9480400a80edc8480400a60edc7480407c3b6dd20101c0a20edcb380406c3b6e0e010190edb73804007c0edc638040543b6d8e010130edb538040443b6d0e0100f0edb828040343b6dca0100b0edb42804006e00fedc00401403fb2d0100300fecb2040000008f04000027c100edcb004006400edca604006200edca204006000edc960407803b72501001a002a61d410019802a61cc10019002a61c4101100d98650403c02a6194100f00d9763040340325d84100b00a97650402402a5d8c101300b87630404402e1d84100f480261d94100d400261d8c100000033c100edc540402c0261d5c1009009875504010021d954100000003c10087653040000001f040261cdc1001c40358c841001bc0258c8c1001b40194c881001ac0194c801001a40190c8810019c0190c80101900a63150405c0298c44101500653170404c0194c4810110064317040440298854100f0065217040340194848100b006521004024019085c100c00732130402801cc844100834018c85410062c018c84c1004004321504000000bf04010c84c1004006320704000000ef04018c8141 0x40268a9732190402661f99873219040264269fe63219040262267fd63219040260265ed6321904023e263dc63219040085a8023b26012bcb6321904023923efa6321904023723cda6321904023523aca63219040233238d963219040231236a96321904022f2341b1986321904022d2321bd876321904022bfe53219040229fd53219040227dc53219040225f953219040223d953219040221c9532190401ffa7532190401fdf6532190401fbd6532190401f9a6532190401f70f1cb432190401f5da432190401f3a9432190401f1a8432190401eff6432190401edd6432190401ebc6432190401e9a6432190401e7d5432190401e595432190401e36543219040077feda909040075feda60904016d170a987609040071fed9509040071cba950904016716a987650904006bfed6409040069feda309040164a987209040065feda109040063fed610904012da98610904013913c987610904077fb544241004e261d44241019fed4109040075cb54109040178ed63109040178ca6210904017b1a0f63210904017917ed63210904017717cc63210904017517aa6321090401736532109040171a43210904016f643210904016d54321090400ac0f20fedcb80400aa0f00edcba80400a80ee0edcb980400ec0edca980400a40ea0edcb880400e80edca880400e60edc98804007f0edb988040) (cond (Nat.blt j 3) 0x100ca0cac8cb2e61da4100c98ca7ea61da4100c90c9faa61da4100c88c976a61da4100c80c8f2a61da4100893fb6a56410088bfb69964100883fb659641008832ea59641007f3fb619641007f32ea19641007eb2e9d964100b93725d964100b8aea5d964100bb3721d964100ba87e32e1d964100ba36a1d964100b9b2a1d964100b90b9fe61d964100b88b97661d964100b80b8f261d964100793fb69d2410078bfb69924100ae8af6a61d9241006fbfb695241006f3fb655241006f32ea5524100ad6a61d5241006dbfb59524100a82a619524100ab0abe61d9524100ab6a61d4e4100aaea61d0e41006c32e550e4100a9ea61d4a4100bdc6a3fb58ca410069bfb6a464100693fb698641009f09fea61d864100683fb694641005fbfb654641005fb2ea54641005ebfb594641009c89d661d94641005dbfb650641009c6a61d0641005cbfb590641005e32e190641008eaa6190641009989a661d90641005abfb550641005e32dd506410098e61d5064100593fb68c6410058bfb64c64100583fb5cc641005832e9cc641008e6a61cc641004ebfb54c641008d6a61c8641009ec4dbfb588641009e7b2988641009df72988641009d48a88b661d88641008ae61d08641005ab2d508641009d3728c8641009c84ab2e8c8641009c3724c8641009b84b32e0c8641009b2a60c8641009ab69cc8641 0x4daee31d4a8100e96d31d4a8100df6d7290a8100db6df250a8100de6d7250a8100dded71d0a8100ceee7150a8100d96df150a8100ceee328ca8100dbed728ca8100db6d71cca8100cd6e314ca8100ceedf14ca810109a61e98ac10109261e8cac1011d18ea54a81010821d254ac100ffa1e550a81011a60cb586c100ceed53286c100ce6d53186c10118cda6ccb146c1011851998caa46c1010fe4ca986c1010f60ca986c1010edcca986c1010e54ca986c1010dd0ca986c1010d4ca9d8681010cccaa54681010c4ca994681010bccaa5068100ef4f821da546c100efa1d6546c100ef21d2546c100ea6192546c100ee21ce546c100eda1ca546c1010860ca546c100ffdcca546c100ff50898ca546c100fecca19468100fe4ca1d068100fdcca15068100fd54c9d86c100fcd0c9d86c100fc50c9d46c100fbd4c9d06c100fb4c9d9468100facc9d9068100fa4c9d5068100f9d0c9946c100f94fa8c995068100f8d0c9506c100f850c9486c100efcc86982c100f898ca842c100cf6192542c100db21ce542c100ce6186542c100ed4c85d82c100eccee0c85942c100ec4ed8c85902c100ed0c994428100ec8c990428100987fb69da4100cb48fffb65da4100caffb25da4100ca7fae5da4100c9c8ef2ea5da4100cc7fae1da4100cbf72a1da4100cb48d72ea1da4100caccbb7261da4100223d)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x1edaf63b040576987d63b0403b3cad863a0403b1a4d863a04047bb87ca3b04056e987ca3b04047fb74ca3b04046fba4c93b04046dba7c63b04046db97c63b04046fb87c63b040469b95c63b040473b75c63b040463ba4c63b040463b94c63b040465b84c63b04046bb74c63b040477b54c63b040439ba4c53b04043db84c53b040463b7ca83a040475b4ca83a040473b4c983a040435b8ca73a040469b5ca73a04046db4ca73a040465b5c973a040469b4c973a04042bb8ca63a040431b7ca63a04043db5ca63a040461b4ca63a0403fdbac963a040421b8c963a040427b7c963a040433b5c963a040437b4c963a04032d3f3bac863a04032b433b4c863a040329a4c863a0403293edbac763a0403edb9ca53a0403efb8ca53a040429b4ca53a0403e5bac953a0403e9b8c753a0403e7b8ca43a0403fbb5ca43a0403e3b8c943a0403e1b8c743a0403f5b5c643a0404b2987a63b0404b0987a43b0402ed74a863a0404ac875963b0404aa874963b0404a8874953b0404a6879653a0404a4879643a0404a2879543a040175b9d532a0403b1b74c62b0403afb74c32b0403e1b4ca82a0403bfb4c982a0403b7b5ca72a0403bbb4ca72a0403b9b4c972a0403b7b4c872a0403b5b4ca62a040260371bac762a04023e3b1b4c762a04023ca3c762a0403adb4ca52a0403abb4c952a0403a9b4c852a040 0x15bbb87c96b0406ab6ae987a76b0405afedaf95b0405aded8f95b0405abed7f95b0405a9ed6f95b0405a7edaf65b0405a5edfa95a0405a3edf985a040672d9edc5a040670b9edc5a04066eb8edc5a04066ca6edc5a04066a86edc5a040671876dc5b04066f876d95b040365b9da75a040363b9da65a040571ba8c95b04056fba7c95b04056dba6c95b040571b86c95b040577b76c95b04063f876c95b040565ba7c65b040565b97c65b040567b87c65b040565b8ca75a040563b8c975a04053db9ca65a04053fb8ca65a04053db8c965a040563b7c965a04062b876a95b04062c987a65b04062762a876985b04052bedaf64b040529ed5f64b0402f9b9da74a0402f7b9da54a040525ba7c64b040529b87c64b040523b95c64b040525b85c64b04052bb75c64b0404fbba8c54b0404f9ba7c54b040525b7ca84a040531b5ca84a04052fb5c984a0404f3b9ca74a0404f5b8ca74a040529b5ca74a0404ebbac974a0404ebb9c974a0404edb8c974a040521b5c974a0404e9b8ca64a0404efb7ca64a0404fbb5ca64a0404bdbac964a0404e1b8c964a0404e7b7c964a0404f3b5c964a0404b5bac864a0404e1b7c864a0404edb5c864a0404afbac764a0404afb9ca54a0404b1b8ca54a0404a9bac954a0404b5b7c954a0404a7b9c754a0404a9b8c754a04057c987a64b04057757a876954b04047b) (cond (Nat.blt j 7) 0x176a5ba4b76a87d1f418d495dd42e9d8e013a9db256c112006206b62a4fd1fe3e8a4c963a04f0ba7308042e9cca014293f70ba873804ee91f42a190e013f90096435042e90ca011b901d812b59f92ad50fba638043eea1e01baed98a051c1618029d94c1477ba6d95b043ee9ce014efa7c963a04ee4000ba764041a430fba32804bf8df843a64eb01cd4a46827dbad963a071db656c13b34e801cc96883fb2a60143e000003f051f59b91b401d94d417645f53f9000004f04f983fb2a2014744e8009765305cddb903fae8e010feba48043fae9e0126b1734641438c943c00dc96304980ea12f403725441c86d95b043d19b8057300ec863043fa18e0100fec8404052c0bb86ed95a055d95e87f09c00290c981dc9541904290842011b300a76440429d90e013b10a432080429d0ca013e72a1dc95109042a1d0a01742951b0406f8baedc9a040625edaf98b040623edfa87a0406f2baedc7a0406f0b9edc7a0406eeb8edc7a0406f898eda7a0406e7b97fe6b0405f7ed9fa6b0405f5ed8fa6b0406ed6f0987fa6b0406bfc97ed6b0406bdb97ed6b0406e7b87ed6b0406e56e8987ed6b0406bacaedc6a0406e187eda6a0406b3c97da6b0406bdc87da6b0406bbb87da6b0406b96bc987da6b0406b7a87d96b0406a95bfb97ca6b0406b35e1b87ca6b0406b16b4987ca6b0405b7ba9c96b0406ad (cond (Nat.blt j 8) 0x5cb77298424131d4a986c101484000017c14598cde4021cc8810b983280662994e810873208047ed5a9eff72990241dca6419053854c9902c108521080421d4ca01527641a065d698ec10b97528040dc965490402a594c172adca65490459c07ea442fd4d54b54a7b29d96414fecaed98a043f29ce010fca8780402a5cc811e757c46546387a963a042e1cca0101f898c97958c1bd003fb69417770feca28043fb28e010feca48043fb29a010feca78042c02b18913a43fa98e010ac0ae000007f05f942bda802b001d949415745265245204714ee4a37fc7ee06091bdc3fb262010fea8780429803b6e801077681e83b6612010ba863805a0ba8728041c02ea1d201a86c95b06a1bb56c1a8ed96a057982cb7254c641dc952190403fb55415755f606833a3343bc5feba9d54b041cc1d08420100e54350725b952c10a96438050f42a50ca0107432080725394ec14720ad67a3fe842951b0429c842010ba8428069f250a81a8ed94a0650b546c101df57ad3a9aed98d19de995a9ea002194dc15370714af0754c02ea1d010ad4b6bafdc8a050138075ba7d95b0419eebb61e8100c863204af429d50a010a7543804cecce5bf42d0842010ba2108068b19468100dc653045f954219058a03e83d9ea50baed64a0593614e810088eeb6552810723108805204e23eb221141c5084a2c78c0 0x10b2078016b02b488c2f4aadbbd094188384186f282b82c41802be5e994e811900b807e754a63b0432418840aa0a90630640a8432610b0429401eb1bb6e00750169dba90802a42a9f0a70b00600617b00a3001882c01d02913965d6986c10663772944241002907e82d0a89b997c58bc18666b14e05301b60a10aa0fe9858041b0c9d84281985c63b0661298ec1085320804210c82016f67320b97538041d41d80167401f1ed07c82b09e82c056a94b8526067079006510304b0875108041ac025d44c1015dc3fa546012c1ddebc7b429c9d46edac19c11edae4fbdf8cc0fca72804183807707a07807906008d201d54f1de8e3c1fc1ac2841980574061d002e6150100e9854042e5d46010b951080468f69d44241015b82e5cca0100edca0041b5e9478c1f5abcf941b81bc1c01c418e726b1b16a66667ad7b90fca758043f29d201060b661698ac106907298a643a04bde616992c1006430705c5e5d718ec17c1bded6532090526f906208743280528a5ce986c1974a63b043f294e010873108042e5d0a01eca5219072bb59681735742a61b069d358ec10842108045b261294ac10fe9848040175b9eda7a059b69d758ec179ce54c9842c1087210805bf69cb586c10002e5d5010b97548042e550a01754a62b040954c63b04025505410875438065d6992c10854108042150ca014801904041)))) (cond (Nat.blt j 14) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x106b0b9843804884a753a056e806366e27f100754350550dd86c1754d63b056db2bb5d68184a532a066294ca816fe0620b98218043b660a01984d73b060a94c6810843108054c5d82c1018a418367741641630be062f019c6f04ec7d44a818ee7e46b567763162d6220fca958041943f2a12010fca858041880329d941ca7ed6b05d9dbf9cf19f329f58ec1ca7d65b046e402e9d5010ba7538042e9d52015e25ac5a26bb0ba53280729f592c1ca5d63b0402e9d1010ba7438043f29520157e1b4ca4d63b043f290a010ce2ee7b69681017d598d6883f1ec16e1a840150c9010543208043bc150842010720ac0f07bd071842a61b0690b586c10b984280663b69281017b59e615298ec1954a63b0695358ec10b98548042f663b69681542761b042c42be61298ac101795fc86c418b072c5ed5155e900fea940418a70e50ff0fe079061dc3fae620106f0f80794578049c8c9eda6a05bb9c8c3f298e0143a0f2008732604afc390d11bc1bb83f25ce01c9eda7a0400be0ee2bc5ba0fc983805ba03f261601985a63b040214c981061f01b42e4da040fc9758043f25d2010b10770b007576c007cf25f58ec163b002801fdb882e400690e87c1a05fc2d0187e6fa5bb00fca94043f258e010bf0fca91805fc5fa489dbcdaa87d43850a52d5ba8abd600965120402a544410c7b41e9989af29f594e81 0x10018f206081bac029d8c810f406c76a066e8db729b656c1caed87a057e5b903f28ca0146801fec01d90d414600678c186201ab819651e8067065843b0298327a6f46ec26d00ba876040063a418b90658dab019479c1a01a4197906a7ed0ec7a62b906b7e646f0641f21611ad065c418677386fa6b03295256a50e90660fca83804198295f8de8dc8ee9f58ac10a9061231282bc1c8394366d6371727660e4220e950a81146b006a87e00ad6f61aa06c1ab0b9820806629d4e8198a543a060a94c281ca5d64b054dd902810619406a1065999e81f1aa41e9cb45883f294a0100a753004029d48016213c3ee60a01060b9fca5a042e54ca0122569cca8185a732a042e5486010b95208046527610a042bc1861a52d61b0406747ac064e59b41bc1b99f01b5b89c818845edcc01e2569d0e815f816f07f12d07d0b98528041ee1690ca81019c0193566906b6be6fc517f5cb01d055f585a743a06629d0e810085322045c007a4064c59941981e26290ca810750740019210629d9a83fc032e9c4116a00ecba604b96e9fb5ac16bf06677f064b19801881843f2a0a0166e7c1821baeda7a06ebb65e81064c40369d9c17a40a373d27000dc76705df109401950cc107600c6435041e0dac506800a7540041d81e01a83fa60a0107298a732a05880063c6e806112629d52811c65be82a731a04b300639) (cond (Nat.blt j 12) 0x59fcf8418f100ed9550418f46f82757637717e9068e5bf0192400dc5130599c02dcc98100b4326041e0ae1a9507662401d90c012a40b87438059f442772662676bb327410a05906542c101c99cfc1d0b903b69ca016e720c9d902812e001ae4b891fd1f51ec18c2e10ca012e274a963a0612a58e8121b0eda848052a7d963a04dd0ae89b068dcddb910aa186810019fc065c9dcd2c9ec59b19f019e20617272ed2f172f2f57b72b242a761a04c84032e904135ac0aea93658e810018667fb75c8cba41a212eb6b07e5062f9b89ecc1a23066f898c036a54c100dc95304ed0fe0f90f88c064f8d2f126300a8632054e6ea3656c10eda63804800da764042e9d8a0100dca77049e09e4af89f1c9d6d81989f4bd91d9a98ac02d0c82014ad6bd0eda4280418e642a751a040060f0af419f70eda87806a1b656c100b763405e929db656c10eda738043b69d20100a87320559dff02dcc82011402dd91010b76438042dd0ca0167700acd9e0ac4f99e9ddaa152816af9854109040063bc19bd060b4182b1fd1fc1775403b6a50106689ac1b9c036a5cc12ac2222b006284ab5bf9bc1bb9a9419fe2b4289cf729d964127f16b1f41f615dc5dbc0254c4413bb31ea87d03fb2a364ec100a86300406366344f21f400b7324047c82dc8420100a8722058b40066c8a9db95bb43767632622cad963a057e46 (cond (Nat.blt j 13) 0x12e76206a80b82f42ef4b67662fafc9510904196d6f12fa0e466d001a7636b2bd7ab7b97bb87a964a041dc02e1d101075073001a2f066941ab410acc4c48b5b2c01950dc17283312784ee4ec3630b20712b97bd5fa3f02ab0730ca8748041cded80068b019a2062f8ac04b88a98062f018ba6f0069801a3e3612a92b73c18272e24722ba001a2b066841a6f068a42cc03f2e9812ae2ad22812c14ad4d8dfbcdeaebfb26817a2c96ed5b05c90b981835c96d54b04076f06aaccedbe89c01a3a7e927d6ec5f42722a82733e42a0001a25065ecaa449c88d13e90c96438056916883fadce0131cd443380b7651805bdadfb69a812a3062ad78c0068801976062c9680f90a904887f8c0ed963804aa81a6e064a5f91eb8f85cb5bec9f0c9c32a18e01101e0ab0ac0bfcacc1879060ac19380aea86d54b0450ae728641a0402a646127c7b8ba9ed5b049f13d019346f0964d51b0400792418736ec2a37a72750ed98380432a1ce016b643c7f1001a39061e8187b2a407e067fdd90ca8cb0a801a6406988cb9fd1df1bc5db019a300db96104cc402e58d8100ba93305f25fadeb5ffdad9aa13b0ab2e3658e813225715751c1c82e0c82010ba3208041941aa46e56af6a16e96bf6ad6a900a983005fbca2f00eda83806a1f652c176927e001a2f061fc19f507473a3203247623287e46af56f56b7a64e5 0x401d50c416a047e0609c5843b6a52013c3b65d60194a532a065d358ec12226e2617987364291b16c88d4193e0702322742330eca858043b6a16010eda75804b064a152084281717faa0b586c11f50678c0279984c63b041937068bc8d50fc3b25d20101fd002614dc1063fdfe43b6a56011327fa068951bc187e2f300985470523380b95408050fe61758ec1da65409051064bc8d8189394bb0994bdc02e1d501952a61b052f5acff729da41c95d63b07aff726810feb848050a6e3b69681066c85cc07e62202ae16c0095324061254ca812722b609521080615254ac10b98408043ae612013ff0085402047a951d8428116a066a407bd0eda6480418fd2bd00a6545052e9f843b6a4a0106198197500543270421d50a012ac008542205ab8b846907887a42e4842011ed2380ca5428046ac6e86b24a94c68101950842410075425042e50860153b01ebd8a05cd521cca811ac1e647f1f50b853280401350b52108065690ca816791b3016e8ff93e91f81f02e1d4e010b8754804b81cb1ca9da802d0c9010b54328044accb46ee57298e811be0c95428040068e41a7d066cc19af2bc38af44ec8dc1941a370e1401a3506ba81ae606ad018f72c1a7150f00c765304b8cdc419627e773233b00c965704032ea4413a639ebcf7642b333e2ee00fca950402a591012ed2f3063a8bd432e22e6))) (cond (Nat.blt j 16) (cond (Nat.blt j 15) 0x419a87b7fdca619041923365b8eda7a04e0feb85807725d06410ae001875576461061f41aa80638c182237c068c0183806485fe81b3824bd4dce612986c17b1487974a61b04ca10428120365d0e013744b0061808901a3c5a9d3586c198da73a040061b95bd0e81b310eb985806a5d042410b97438051eb71d0424114329d0e01da7410905d06982c117c06880006198bd01b68493567432063c9fa47b0186e069e538c186c00dca73040329d0c1060c47c81cc00618d5910bd7c818ef7e8061ac1a7606d94f41f987c9f894a1d06813650b81f52fb00b532407590c824166326400183f0d5810adae01b612cc063adf8818ad66e4b438de04c9fb018f95ee133da64109040060f54f90a5ad81865069c01b3f24a063a5f8018ab06ca0706ab084ac4aa66c0ed985804dd4b7e915f844bc18f65eb1304aa5904241fa641090436590e01470001838270539424067cdac402e6148106a99290dc1fe8183f069a8037298c166706ce02e614e0100875320418e07b766300b532204490eec2d4c82012b2067fd50a186c10db532804af800001bc100ba956048c402994dc1060bc1b6100743200402990d41064aed76992810a20a64b354da63a043b550a01001827062cdea80150c8412602ee0084324057d81af0065b0eb42819801aea060b41a387fe6b60942108041ae7a975429040150c981 0x4029d04c13e106abb293586c10608e60e986c10727320085311041a42d4c4201069e1cc6982c10018bdb8eca7a056f52a018e406bbc19b87e1064a81bbe26b641928ca6ed4b04f84f8819018a2076410804f94ea44c01aaf76fa72d41b040062e13a56e529018e006bac19b47bd267667371077069841ae13303a712e3b606a8dedddb5fe4ea31f690e810605ba0018b65b74a2062f81ae906de41a81bb606da418a9062b4da8425ca45068fccbbb27d92c13b331fd863211c3b40062d16d528018bc06b9c1b7706807e06ed13d53cde0eb832804d9dc98697a643a041cc1a3b32ac9ed64a04ebc87f297ca43a04bf372bd92c10e70018ae06d856bd1e818b606b841881baefdca64907fb2992410e400eca9404bdc3b25d6010018a95aa475062bdd0730678419bf4ea00fda65052ebfda9a0400629969d1c818ae06ae5a07800eba940548818ab063cc1ba7234008752204329cca010da7328050e4a9818ec23c0b106994193e229061a4eb43800062856891b4192d0609818a906ad0037299c106e881b01b41823063b8182d3a762f301bc5087410805ff8019040c1dc6410904e80dedbd08c1ee81a286a02a100187c57d46806cfc19ac6a332a06df81a01a419287ff222062901aaf4f906288367f63729d0641061a08a42a80061e95ed19818a206ab418e80609ce858a45b4e064) (cond (Nat.blt j 17) 0x13610eb5208041b2e063a8182edcaf63b040064bcef4d9d8c13edea068908d0c50c83cd1a029d6901a01c631256be3ed06fd0193706d8819285ac064d419bb06ba81c312be0ac0ae2b7063f04d44f8d94ad86acae0ae59a8aeaa1358ec142c06006e431760b054a0c428100192b3b936362c4f77a417e3ff0ef4640a3064070fc485ae8fa4193306cf81931329084e82d0d84fc869d9b8006cdc192a62b4f6064c81b3d0ee7a34630a2328063070f8481ae4fa0029d0c410aa0698dbb15a803fb5941068f14e71d358ec157c0688d0a50a8cfc5e81bea3e72b6066c41ae0da4e63b0419883a836150394365d06010ba74180418f3543a433330084212041b20062f0bd5ad9b0019223e87f7178421a60b05798da42a04bc80063fccc456620b54208048428310a050a1cc6817c0063eccb4021d088100a874004efc02a109413270b54218041af4821a60b0418af6336a92e898ca32a0403728cc10018f30b706ab0197d5f44bf06ed8c0709c3a5a88ec4ecc2f41b622a23750a01edb8d974a058cc18e1743a61b05d0e982c10aa0b5528431a04021040810b981080422fc1633b37e2001ae9218430a0418a467e0098214066368ca810018e80ac5e94b4761063c01afb065d02e6146010b1061b0021d0c012af00a9845041a6a0a70653ea3fe3e73e827806074b8d2401bc937e38cf401d0c581 (cond (Nat.blt j 18) 0x48e93c4e8c58953658e81139071f8792a5908641b5d964a040065959994c4196d06de17881967067c41b200719cdf4a3f307e071e44edbd108cf064a0900a7435043064c4481da5a9c6fc7813b15369ce8137d43713c3795ec00196214866352e06bf4c064941ec1c761386f14201260709c196a06dd4193b065a019ee2f13f0171106f8dc0dbd9f4f88dc4dc8dd00210c8013e346423b0a11e9b8eda4a042e16841b2b3711b51750722ea51500193f66052b065945b8306be89064881e0196706dc848c3801a790709019385bc067ac1c61377104ac4b0fb4dd0dd45910ccde44e539c1a771ba33c76400193e218fd4a81dc1c721346ed1227b7071804a84ac19ea06384fb04c04c4d844c8196606dc4196406be4dd83067a05b46d90f0ef8684db05bcdd00064f4763e529076071c44cdbb0485ed81c3f12912a067a418e03eb12f130360131065941b700658c1af83750087542041a6a061e419e616b1631b43b343a36a3bc00193b63c52706ff85069aded0196306db81c3d1271280679c18be5b80ef1250e50eb873804506fb56bc3ad4ca01760064a83b261601064d45c05b8381cec187500193763852306fe81c01c6b12d6e63f53f70fb7b0064fc1b6a0eb36f1214701aa5ac0af24cd4d0e100eb8540419290eb542804fe0fa5a819e0e845b7f72982410bc742a60b04fe401508081 0x12e4064a1aa81a3f001af7067d01be506af818355aa6732bf00b764204b8c1a6d065d8006bd55d81cae578064f41a72530067c81be3067a019ee072c13b01c6e1bb56c10b864380480ef739ba9541905695a919b99a99a14fc36a1ce010eba638055894e2ebf66281ba8ed5b056b3f65506412b20019e906ee938c1a63063c8aec1a336680a95428055f8006aec98c1cf506a841cf3281ae64e123856b0765438041c3f068a819ec5720648dedd7e5ed5bdc9c41bff068e037f74b7064ac5909c85b419271f7067d0192d447b7d965a04006ae01ae3235070f55c1ed41c236f55f72601d2f95a019f6067a81abb181aae064a41a3c162b5d864a049bd6d05a83b61ce010648c7ce1f659681067bea59506410649c006acc1ab606de81abe230070e15adeb81bf85f27b023b00ba963052e158819e44af00b732204af01a673002d4c9812bc0b73108047a41a690043103043b61ca011375aa47cb7d865a042e1d4a010b754280419e400196d071bcbf04e59b83a84e94e41c38067e419bb06ad018f0241b7006ac01aae06ab17917896f01ba61325a45617a613c12d1e3478068b45063c89801a276fc06bf088436190e011325a52600ed8758052921f658e8100196966a535070d01ab0141aa806aa96e04b96816917d019f5071ace84e06db04d44d818ec06ab17801ba253d7a21377a4))))) (cond (Nat.blt j 29) (cond (Nat.blt j 24) (cond (Nat.blt j 21) (cond (Nat.blt j 20) 0x12ef0087434045f53d024fd5204fe4733ae4f93ff79bb00067e81a22070b41aa6091e93e069dd1a96eb4fd1a03ad0019f90ad072f10068841c2c1e4676067fc1aa547c065f11f8365d4e010679c306c881b2400b98360512b8618d819ea06f8955df6c19e406a859680067d81abc0eb7538041cb8311e819fd070a13e0af4dc018626371d5064117c623ebfdc7a050c400a6072f53cc1ec519bac7101b3506ccc1b31669667661629070acb94acf7259064106aac1afd061e14a802e1cd012e42b80019ef0a3a985419042e150e014ee00654130419f406ffd9a419f2069e01caf061952b81d3a06b8956eb6e34e52201b700dca65053caa5d506414a300b98320402e60d014eb0eb9838041c66008532004021cc801b8d975a041967066cd1a4a9588c19b706a801baf0feb83804037190c1462427610a042e4c8201204066b41a6a98da75a05d52986c1003b6a4e012f193a742a069d7592c16e53bb0018f606b9c1a63162001831067801beb4b94e9da6541907e99506417e162b6255ed2a94ef277069c01ae22aa27e001cb00c1afa06cd81c3e101d2b06add68568d3dd69419fb065a05187067941bac069e402a58c8124b001aef06bc01afe06cd01c3c00db541041d2806ad01c7b276277501c7d57e5a04f4065950d950a810a654380402d9500127506e981a7310600a76300402a58c01 0x418f206fba597692c1c96da4b05d900069a03f02d15acf9002a60d41069bc1c7a06bcc19ec074a95a01be8073c02d81baa23207d06d8d5e12b81ba14ff76656b56073729d52414dfd54813fd580ce41e81bef06fcc1bf1071bd2f81d3b00f654505da9de0f8c2b15b958c19a6564065f95c8365d4a014c1829068cd71d5b819a3062a418ab0eb93280402e0c90152e2803b69541982a61b0663694e81432001a3e0a556100a753505d4e986c14c647a66b528c75d64b041bf473e064985fa63690e810b82108050b20a5cc681001ceaeb8f65b0469018ab06297b1fd92c11a71c18c5003a01a34068f01c6753556573306cc13b01a81b6e1ff06a8b72990e4153953a1a7069fcdb419fa53b32b53c53d53353e7fe0eb75280454ff4fe4700739418069f1d758ec100eca74043b1d4a01001a2e06d981b6466deb7fd6b051ac00e0068b01a34070fc1b284e406206d981b6f47306ae019b13bf068c81a7a3a7066bca81bf47a10c01a7606edc9cd3954c94cc19f3537641a054d0214c4201535317640a042e9d4a0198a752a05fa802e6090192a731a049c000b8068901c01ce9068b01c37067f5cfc1bab3ed06ac019a9525072075e81b26075e0015085810054316041bf9064d4193356a6148641a985319042bc037285414c02e15001085420804037184412c1bab06ea41ba72627ab7696fb) (cond (Nat.blt j 22) 0x54ede895f0e3c600a7640041c16a16a402e990c100ba74304ee81a67068b42e994e015a857f5a46365aa07247d07806c004c81a7e301b2a077d01aa6072c55fd6bddf55dd2e06841a2306f8418f71b946706de94d819a34e50b42696fb06a901c3907584182d5385783710b2202cc61440b60b75a10b8073f42e42e82ec1a21069b548ccfdaf41b3a0bd0a51e613586c10e022cb8da75a042f41a69066d4384012f069ec01d504c1070d5505d82c106c9419fe060a0db01bbc063c86d11893801aa1072b09901b94c82f01c2607090036984c157607f4f057d004ac1a7706c8c19fc06098da81d6c5310ab074e81a7f072a95e16a1dd95c15c4500b7541043add0e0106dc54b42ac1baf06ee12f09802d504201067d55dce3f006952d076d01bfd06ffc1c7d1f740fc82ed5f55c819b5573066b56851060e419c1a635d5f819b3062e418bb493560701ae4556467001a731270e10bf57406b841a7b072981c0506ed969018ec77256c095e01a2057a52d067d15b95d8cec7d81a15c4e066c01874004982f81a7a072943801bc406db94a8197706b80b0ad0ae067ccc9504281067f94af299042410048c1abd06bec1bb4077941b710778db99b91f801ca806ff8506b94a8c484ba019f22e3985a43b041be16590e8106fc01c741418a622d1af2e30fc578d96410904056c067e83f969018e6 (cond (Nat.blt j 23) 0x1070d05fc1aea79addae58b41df1077bc1b33069f9906ecc1d240d75438054450a02a150e010fd201972163d95410905b9be55042417e47ae7a676a0b76418058b83b5d8e013f73f6071f1d91506a42c176da54a04006b880150414106bfd88c3ee1ce011a75f900fb98405dc01a6c00fba910771504241061bbea55024100c954305ee1de99cc00709446a8069b5a981dbe06e899841b22073cc1afe06c817f02d90420122012e061a84cdadded9e81de99c44d0fc19b1de1b883ae9ce013e867706ca8006ad81c22076c9a8da9d7e41ae76a50065432058ac01d94dc10075430041af23a706bf01ced00dba91041a6606bb41db906dd5ad0fb5de9ac4193c0a95438057ac38c1c7106d901abc3a7068841a2b0688ce997a59acde8f9c1ae6068a7f69d964166900a9832043f6a0e0106bbc0701e245af075e41b3a068ccb7257230739ce841b68060f41c3d2060b7543805eb06103275064d018d7982f83dc3e2995042413a06fb6e337436d06ee002710bb61e984d00078816ac1b36068bcdf4021d51017a8a654219041837070dc1b2206bd81d73077f02f41a35797849c01921132004ec1b33068b0de81836070d81b6106bd41d72077f41afd4e148aec4e4c8002d509010b74108041a282f9619072b09acbed6c0013806ab01cb706cc01a294969402d9504106bc41be606dfd6d018fc 0x10eb7328041b72081927660001c74061073818b1bdd1f01be106af1195fc81b7307591825a72c06d841b710eca8380515403b261010ec86380456706e16e706f9b721906416fa0eb863807aff72281001dff681cb96256f066606ed8182147506ee81ab543e7eb06db01d3dfdc9519052072d1bcc1b336783b406d841e2906cdf2a190641dca8659043aea1e01179ebfdcaa06e3b25a810feb878040481cb15fd6e863e241bae7f906d901d3506acd1b41bb206ab50d9f8d9adbf41b3206d881c2e73a952a05acc191ae80401caf5fb6e606d881d3346b06ec01aab4347e1420379180077d0f072b97e9b941b61074c91a81baf06aa90cdf8066fd432510b04ff81ca96e863a06ca19b4ea43b258e01064b8192cfec951904ed8dd403fb2901001def281ca95f56e006ce8ed4306cf01d2d07295b918d81b2406ea81aa56693a5077e81a6f069941a6b064a4eb45b4ef0988ecc5b01abd073940077b82241ca85f46bf06cec1d2c46406ea41aa442d7ba3f96e363506c8d9a01aa80c2a0fa1bdc1cb0069b8eb00077b480729d7cdaf81b3a074ad18c1ba806a8d0b1ee4fe1bcc1b280728db898d01b226673a306cb01b3006cd81b3806a9c1cfd239069fc015040c10a97328058a5a9dbd01df9069ad0d81a67064958a1acc2e9c86010eca72804ed81a630ca87280436a1ca016206f53b9001c36))) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x1854963b041dec0b8542805efd6b83b4321d5201061c80078a41b7174b52b078bd0d4306df0381ad1cf99ccff01bfe074b419eb00a653504d9c18703e90648000789c8901cbb06dbc1cb96dd254a41e2d43300a985505cedac41e75074c1cf01bb3061b02f41b34079fdde01bf70da86380436a1d20106a9002a194c136206de0cdc197d062ecf9d29dbd1d3698e81067b81c6b0ed7428041cbd775a86f95b0400798ce541e27078a41e232be06dc1cd01e6e73806dd9cf0b101bf846e060c41dab73e0669c18e30eb432805c8803ae91010669d0a41db9001ca125242900b9646042e50ca0106af81aa800964370419750dba328043b28ca01bad964a052a9be81db26f4001e392c1dff077f4ad01b6672a72e06db1cc9a801df947e46306fc10ac1ab946b065e40201c7a00b6435040181ca40086435040141c3700764250400c1ea1003079a80081e6b001e2f06ccc1ea806a073a52941ce5635720676078e9c901bea06df01b720a206d901ae5075b5aa51b8f95fed0e818c18878c306f901aaf06a94196b6ed1e206da01aa71fb6ec00eba84041b75060c01d6a06cf4fd80071ec1a01ce76336fe06de81d6b06ba528c1be806b8d1b1fe5a859d1f06f90182f068eda071dc65c7064fc5caed96a0402a18d010eca87805631a001911fc1ce362f6fa06f901abf468581c73b7ed96a052 0x10feb728051d400aa0a8072ec9c41bb26ff7a906f941df06be46772f0074324041ead0748c1a3d5eb5e9068764437067dc19fb6a407ca1aad490021cc90106b8802dd8901068cc1cbe073ec1cf9065dc1975065e41df30eb874807727e9ac13c1c3c070d81d48420100b7524046d81a7f062d41d35111b723b69a81283b21d2010b07ff001c7d080301cf306085be4fbf25768ec1069e01d4c820106dac1d79952da1b06e3b65681b7ed95a050843fadd201c85da3b0429c04243be547210a042e150201001e3e06e981d01e68060560079911a9806ec43d5ba5dcc1e72073b87096381ce672f7be42277b067880078f41ba50c67d4fc1e634695c1bb00f46e8772079a4dc41ca0070c01aab972a61b059d00072884079941b73181a3d0c9720805cac01d880810c0078e01ba006c235694e81e3e464481bab0ef6e376d6a242b079901e6206dc03076901da65e844fd418a0061d1aadab40078dc1b7f06a23406d06e819539078f518d106ea83b9b89db01c2c0798da841e6106dbc03725cc1181ce236a6b0eca620905a941c28061f58d8192d63c63e0639d1e18816c002150801428751a056d97e0365d5201001e3106de419419c8b93533078dd0f4b06e903a1af1d981e6507385cd19ed09002594d41070941e3a7ee076f88072e81cb87b076db8d965a06e3659281063c11c4fce13258e81) (cond (Nat.blt j 27) 0x16f0060e50f5bc41d38b8eca5a050f4329d5201ca7e63b056b6529cc681077ad1001d37074d41860378438379003ac3a41ab707cd81a7707d801b23070981e316ff4a8072a91e41ba1075ec1d7906cf55e57f47801a6706ad41a230629772bd96c166a6ee0b972080725f596c172a610a050c90cc183b3a307795ba800e60e42ad07da41bf906fb9cedf941c21078b1be928c0108408162762507ba41d3f0a46f30065415041bfd0728c1ebe06fc82ea1520100a985704fc80250c9016bc3f077c46f07cb98073a8e281ee9061a41d373bf073c08a9bc8df01a6d63b62a676071f81d2e199ec02e610814334343f46b567b435436101b76075c1b86529d4e815f16f706aa419f7074898fc8e819fb6e342bdc97519050a4007d801be57327bc06fd8fc4018c40c11e6071edbe59c819baa975319059b83add52016e094a732a046fdae01cbc6b95ee002e01949fc1be072d7b706fcc1dfe071dc1ebc074c81dd1981a264653ff464a9754390418c1b6d3ec42d43e6e800a6103058c01860074a81e22060c81aa2360972da1b0589c1db1002d02c9dbc1bbc7297b32c1cbd06a881bef077e9ba11c5ce4c07ae01d2e069a11881a225f65f46af071ac1c65063980321d54141bdf69950e41654a63b07e9950e4107588183a060e0182e0b75328041dfb00b874204900b87220402dd9501202ecd (cond (Nat.blt j 28) 0x107ce04a9f95ebdc94183c4b80a243900a432405207bfc182877e07d88182c060a41ca21aa071b01f6c00eda950437fa081938071ec1ced53806ed94dc056b200126076881ca1079c81c7707cfc1a7807e0c1f670758419fa060ac81340a1063f81abc00c9535040079982c41a7607cf403b2e84106083fb219641071f41e6e071cd3b81ab600dc967041f01d6e201a21060980075f1deddf55941ab6076a00074c02b01d77c8ed96a041bac77407ddc1c7707cdfaff662810c1c6c060981f7f654864106ce80071d81e67079c44a818f712c001f28071d41e667fd069a01aaefdc9659041e44a01c68003e0afd8e98e1407bf01c20075c9db42ddfddc99cb01cb755307d8c4672064a8243f4a447f06eb800f7070a8290af9206ffddb1fd81f6c06cbdbe4299bc9995dc51ad8070c81e3d7b206b9cfd5b89ccd2941ef10708c1a2706d95cb5cad363963707bec1d710b6725503064a41c25556101f62070c01efd35cd1cd8c081bf726c7296fb06bdc18391fa0028c3d8af41c2906ff9dadfd41c2f070c41e3c7b1441f6b06b98fd1bc5991746a2c1f6172a498e18d81efa075c02d5c91300a651504192707bbc1c234d4954a61b052881c20068901b6272a06cb1bd9db828ca73173366e47b07bf002e611010b94108048ec1d3f0fb984805af1cb508509509cff98a5bdc1ae90618c1bf7 0x1170feca6590729bb56c10fec878041d6f079b07c8ed94a05fe01b6b001de416507dd05984fc3cc18697bb072a4606fd01cbf7e07f2060e1fd15d55cc02e19101073801eb1642951b041cb540606be16c819ee06c074b5fb81c604fb7ed061901fb507df41eb617917bb8ed94a04bb81d6a0799f25354ec17f37f1001dbf075c85801c730ee076f4585ed8789a072f01ead7b73c186107e901cba074a81f7a0749819715a50818337bc6d6996bdfad1070f419fd061e00076f84e45801cb1302e1d0a01060fc1fa207de065019ed1418750a74208041af4004320207654c8241077981865064e01eb2001c6d0e8076dc4d84ec1f747b007480196b16f072881cb42031bc515fc4076bcba81cb607a9c1d24061b81aeb060b9f941931070dc1872001c6c0e7076d84e81f737af073fc196a16e072841cb31c3b618e011ba495f4036a19c1076b0b9c4072cc1ea4074850a99468100a742204192c06b98186d7e0070c80076cc1d661340e2135072c01ea1072801cae00ed98405ea801950801060cc1f76072901d664ee0ed8748054fc18fe063f365508641076d477ae00a87420418220eba748041c780c27fd0fd283f0012e072a41e7a073dc1a38067a01863061941c2a001bab0619958419a50eba42804007ce41c3d0b87a01ac10182e071b8193b071f81cf053b06ee54e800b7070f01da8)))) (cond (Nat.blt j 34) (cond (Nat.blt j 31) (cond (Nat.blt j 30) 0x14600ec982804f98a542a04f07ecc1e2f1f207e8c2b16842d771908641078841efa07eaaa5d0864100754200401d508814f04eedc975290419f6064b16f76990864106b77c07ee5ef81ab7dc954390772950e413ac7b400eca540403add5017b00ec542804ac315358ec100698dbc4d46a0282b4418a707f072e01ce34310ec984806a610864107e901e205720a6077cc1eec7ba56316b075941f7c6f3232d65421906a550864167d066d83b2996016b522e530077e41db20eca74804a99dcc1faa3fa6fc7757370ec7548041aa7403b65d201067f1cdc03725dc10b87a30dde1ec0391e80aa5ef371d4c641003add0a010ec742804a84ea000c18797ae0714e10eb87280419ab06ee4894007e981df6076a44945dc5c41eba17806f7ed07ec4187b061e1fb81cf3073c41ce9072ec1fbb06607b91fc8191281a7e4603b6546010709540608c037255c17e106ca81dfadc542190418ab5e3066fc1a25067fc1f48073061c86a4187b074066f43b210a010a84328041a7f0eb842807aff262811a0c96fd5b0721354ec1077c40077b05b45b01f7c169077a85b83ec1cbf065690381bfc06c8818a4062841861074ddfe01c6a061c5f8c1cb164a963a056ec19ef29491fd91d5ee5ee01ce67e77f9073a01eb9061b41fbe07e98183f7e87e97fb06fd55f1fe97a03210ca011d7845fc032a1c01 0x1079ec2a9bfbb29842417f77b90688950a986c17f90c97428058bc2e9d0a0106ae4c9c03729441ecaf65b05fe419b9061d9dd401fd1ab1fe3e51fc0a80a90f50a7063f41ffc079e17a83f81ac1d3907d909381da7202550ca01060b01a3f7ea6b67e12fe0095315040148408100531020419a2a643109042ecef81dac527431a0401a41f73be1f6074a80150c80107f063d41d7f060cc3b41ff4079c17883d818c1a3c0798c1d3107cf0182a0768c6ec1fec98a765a05a06bf44fd4a06d4fd019fb00b8654041ab725d0e41065bc1ffd7e90799c194be5cf1df41adfe819f706785b073cd356a0eb98280401ef1f11f017e07b07a063c018255ae07fbc1e6b5bd0f1078f8f1ac56d54edc1d5082010075424041a21067c69950c641067f05ac4f559c2c002548541065bd90a8c2c1075fdbc81d0c4201a6531090447655368ec10ec9528041ee073a001c277ee00b8724041ae22e1829531a0401711e21e31e43ab06e06f06d0638dfe16841fe2078f96c03901e3100c6535042e90073cc1cfe07ca51b0e0ec951805b32629d0a8121ec81aa306884b89300eca6404193c00c975405dec2e1d46010759c1d50ca01a98543904f17c063b8ec65a0401b73a11ba073d41f2007ee01e3406db81f01962066f3729d0e41078bdfcd4d43b29d6017a57627e7005906d86c0df86dc18018b60739c1cf2) (cond (Nat.blt j 32) 0x100d8537041da107eb01d7f078941f34061e9eccbc8015084c1069dcde17c8286d067b41b3f07aedefc55794882f71d4864173d06c89ea56e08d51f0e1a6073e9db8ec8187a0818753b71a82400ec065884ea50a986c14b51d1e40428261075d03a81960078804e1eb818752ed069cd7b819e907addeec1d7c07e9d4fd906d075841dfe067ed4c0369d5201060e403694c8106acc1cb166c061f1fd0cdde90900282842523e075c439c193d077f44d5eac18722ea069c17ac19e607ad1ee01b380a0d02b1ca81d7707cb01a95c8b11dcdcde529d4a8172a16b7a20b94208048b46605f9907ce9d981c7e473061c92bc0239422075b88eda90390193a077e84c9ea0186f2e7069b57a019e307ac5ed41b35067a53e654219057dc1d73ca7e65b0769fd96c106ab19955d5df56b07c10a14c6814e4a75d61b0769d4c6415a1061c819a907ccc1836675061b41b6d079d802322312340759d78419bc0bd064cc4ac01d084c1078f06ac1d6e07de418670065417057bc029d0cc100a742504029d0dc1060a0029d5101060fffb2986417e707fcdfa1fc5df9fa418327ad00fcc8a86e41d3f22c0690b60b70b5064ac18605e90a0a81ea65f812c079e41a81d3c00a9853041dea0a084488e7782b7a85421907d95086410075421041a3a008754604fb1fe118421d082010a0b819ae06cb1dad509842c1 (cond (Nat.blt j 33) 0x10b7527310a042d401a3942da1b0725368ec1943da1b041caf0b263200286e2b7ec8fa6b041a250ec87580402a42a32a523212e0669018b96620a28c1eff6711a507bc838c980019509c1078c41dbd062cd326406eb018e00b106ac128cc62006ad81aa61f31f5652a31b042d85941a251ff078d9ea42e42e82f41e3800eb95404818ae44a803ae1d0152e07deff68c42410eb72080715368ec1072a8022a223b8eda6a042d01e79001a3febfdc5a04ac40460279239062a0488197823e0788828d78003725541068818a41eee7e1010f88909dce0a2120065d8287507bc598c5dc1ee423c078d81f650a1b45b839439839c9078b801d4c901062948d9dd96f419fe07bb1efc182b061f5dfc1b727a0009531404043b27322107ed05ac3f419730a1c81eee6601740e107b841daf07ee81e330a1a82803f83fc2c41a43883d43d8d0e30e4078ac1aba00975450453aa0085424048c853e5062b81a7800feda3041d71067b7f698424153f062881a74010d89bc9b83e0196e1660b4060f17f83841aed067ac043526e26d076843dc196d076a41fb4062881dfb23307a165061f43a150a0122d06dd403a1d50107946b0679828760e207b802f9ed5fd81873069c01871feca76904dc428310e35e27bc001d7d4317af00985450579801f542f268075ec3c419670a0f84fc2d83c803661441 0x428bc07a941833371062dd9cc1a6e07cf018b91671683421d482010065203042970060f84f41dff0a0a81fb20c018c4041063d018bc0a97bc225060a1fb42b402e04a926f077d4b885ac19e1077ed7d8a9c6e41bcd13f0ed95480403654dc100da9320402a50c410a2f01f386aa1be07cac1be00a2d01e7d060ac18f236a06bc0da418af66b069981f34062c44fc5805060e01df90a0916f01bb80a3984dd9ec18b30818ef0b24310a29028c182f2220a2062fc2901875063d82c01be243962a00af49a81df0166066f01df65f10a2ec1f376a91bd07ca81bbf0a2cc1e7c1b4060a818f136906bbcda018ae66a069941f33062c04d81ded062da50e986c10a20b4310805ed01bed060801e404a12ba077b458c19b90a2c01e791b10609c18ee36606bb0d9418ab667069881f30062b4183406ed01a680a3881d8fb41df50a0801df307ea001d50981076a975219041e01b7806dd818be5ec6e52a95f57fd62c4f00a2062df69d486411f9075b5f8509418ed075063a10a87ec1f002b52af2ad26347d2b62b41ad13f066d428b407cc1a886d848c1df107ff128c1816f920fb0628c1afa0fa7f76653b75bf128fa642190590a8c6c1078f41afa06d981b60068f01da2230176064811e43ae1d601079981eb872100b764604b0feb75806dfb6528167a07ab41fac161650ca81063ac2e148201))) (cond (Nat.blt j 36) (cond (Nat.blt j 35) 0x46c01a260a4941fa16f322717407dd028ff284c81c9ab9f803b54ca0100d5322040354c901074e85843e41b6806d9803b695010a588036948c10a3885c45c8025d50c1b75d62b061d694ac10b201394bf01e312ab2fe2c0250c8810ed93280403724dc100dc53104bac02e611812272c68819f8064b5ad803594c41078a01e330a0f83b81eb70a3b87bc18653a40ef0bf0f017106ed9fc41b2a0eda6580402e1510100c7533042f4e801f6906bfc193206d9c18e6063a018f6063bc1b6f06498186b0f3065b01bab0f7012ecbc8a84bd01e2717d067cc28f207db9b807d01f61078bc283a064a1ac4ae41eb30a3a87ac28402a544c1781860060ccdfc0150854116b06c900255044137c67e063881a7907d9c18e4172173148009543104b84250c82010094314041e87f01bac7e71710b4064ad4c418ef063fc007880bb45d819ec078a0283307ab0790183a06484de41aff67a069d57ac1f633780ad07ab81fb95270e800dca530550a982c1060c01ba306281be002e82ea277077f45cc19e90a3a01f646b61ea07cdc1bec0a3801ea91e1077541837063f8dd81afc375062ed9dc1a7207d8018bd6a712815490394025d0881062fc182e0e50eb9428041ae80639c1a3a7e10097512041fe50b2012b4b989ccb941df916f067941dff5fa063e818c6f41cd137206be028e407d81ac87981f33 0x107f064f0196500d8cd941ea00a2ac1979722065d84e419660a4ac18fc6b1071a402f152b079dc7b41a6307c8c8ec5062c419783f006dd9bc41aec120477079f466786be0a5881fbe73026407ec56071981c41e7f0a2a828327c1d22066852c8189b88035d4cc1065e403694cc100da75105b859dc183a061ac49818a613d0ff065c802ed360081b47a41a3f0a4f81fba72c26007eb4293623716b0ab6c3705f44d4297007480297f1ae1af1b00a3b81843c83b81ef70f301498bb0cfd106c1e8068f8293d07ee5cac8fc1e7a0a2945ac1e3f245a82ab1b54ca81687a04cc1cfe0a5f403654cc12b51ac1ad0a3ade009543005fd401d50dc100b9756041b2800d7531041abf0638f29b5cec1013f8b901e6a3371e0068d858c1e370640799c1e720a1f4bf01ef6065ac8b818a43e312f1b40f806da41af10776e406c0f106afc03614cc107eb18d0282207bce616986c113306fb5d8818ea0b98418041879066b8021084412eb0fd427751a60b050a81cf8065bc28f40769109ed3694e810659ddc4ca14428100cbc6e01a2e0658c898c8060ceec49c1f6406ba402e5518106da81afe12c07bac007980ae93d0cb4bf86d81a2c139101e2d06d9da4524d4548904e01e30f54ca81075804841cee0a3a8192500b8746041aab07ba003292b74f132a5ce3c03654c41009853304e00dc53604e1fe) (cond (Nat.blt j 37) 0x100a7533041975062b818e76ea98ca54a06631d528117247762f4b500dc4dc0dcc1ea61fc069c81eae0a2e419a73828bf06bf419b706e941f3226a06381c807bc28e74bc07f8019ad070d419642c1fe9073fd9c428ef730078a46062942066918b819747b3064a819ab072ac1c776b04ee6bf6e76be00dbcdc81ea51fb069c41ead0a2e09a419a61ee07cc418bf078a0506290d0a2f81afc066d81ba46ff0a5e85a828e64bb07efc19ac070d01963281c780779040eca538051d47c0aa0196a1f60659c7d6e7b29e814b106384036c36f1f8069b81eaa0a2d419a32828bb06be419b306e841f2e266062f1bf029771670a38d2e01fbc066a41c31065807184d44001ea136e1f7069b41ea92428f600ca9420418662af27b33e00da4db070a3807d41a6b07a9c28b20a2e01af64b507ee419a6070b8193d101c722630659b69d086411f0065851c4036836736a079f450a2f87cc1a6907a9428b00a2d81af44b307edc19a4070b0193b974c63b041f7807684197d066b41b7b07efc1cf57260a584980036a1d417b07727b16a2766076e01961076d819a0064f8197e0659a63294e81062e05a4292d00d90bccd987bc1a650a5901fe0732065e9c8c1e7f07c94293c23d26607ecc1cc1bd8071a0867a1c18b33f21bf06de01c0fc5bcc1fba064dc1aee064e43077f0aa04b0196062208494193f (cond (Nat.blt j 38) 0x402c28fe00b681ead00c41cbc02cecddc80315ece0668402cd071d40292579064b00251074f40215dcdd401c1ee800607ba4014287b0040a68800c19bf003571086d80081aa80040a1f001ce95ac001c28a8008079f401c28b40060a2d401428b60040a2dc00c2a25006210304037b37e56507ac49d489c1a7d1aa066c81eb90a39190a49828ea481b2807fd19f019e2066e01bb0065ac19ad101e7e0a1a81f3b66d06a13d98ca75a0419276f917517b06cdc2c81bb92458818e2428510a04cd01ac037a37856237b07ab960a3ec8901a7a07ad828e10a39c1b254e407fa019b5065a019aa066941ca32721e8066bc19bf06eb41ff107ca069c46f733b57a066881be1064946a01887c41b7f0a695285b903063b06a848a63150a811f200de0de4dd95808881a78066b41f2607ad028bf5028e506c8c19b30659823391a60a68d3881fe6066a01ca15782701e6066f41bab6f506efc7bc28f90668c19a006047f6f006cec7c4053f07aac8841a7707acc28be4c28e406c881fa70658d3841fe5066b019bc06ea81fee063c81d240a480c07cdc28660a5b89bc18e57250a6806066d539819ae0818712a6062f5bb16c058818a2136066a45d0af04f4007aa88801a7607ac828bd066ad20a38c1b21066ec1ba907cd89b818e47240a5fd3801fe41419b4071d4af8296d07fb419b6065f51f41977 0x400c20600036400c1d800d40031018c01190030620035800c1b80087d000c1941bc406606b06929550806a073f110a7a15f4190f69d328ca81001c0906b2ce003081a3806decf38a1cd06b501c867400818c075e241b1506f201e653d3067581801a43ae086016a118188b3c1cf60b842180400b70aa7b5002c41f41e82cc2ac1f1ee0007507106e068d8007506dd40071070d000ac073d400770ab632002ac1d8193e002a81b94bc00a906d068ac00a20aa066fc00710a9066cc00670a0065d8007f071063f8007036e0019dd4e982c1002981eef001c42948614c2810028d9a40073067543760b0400a0071521760b04007207bec06828e600189e5f9001ec1b9de8007ca81968001a1ca803a2069bc007c9dda0040ce8007c9488405ddb40681aba001f22063d007021d086010156bb0018002ea5c410126290030085210040116b5e0b2007065681a2400606307388020190c067d001c19428f000629afc01cf7670061419fc0063de0649c01cd068a401cc08d58a71741d9c019306fb4019d0a3c8018ee419e8))))))

theorem ok : empty (outer blk 39 700 40 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_case3Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 39 700 40 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v566 : CC8.value h 566 = h 2 3 6 := CC8.value_turn h 2 3 6
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2526 : CC8.value h 2526 = h 9 13 14 := CC8.value_turn h 9 13 14
    have v2765 : CC8.value h 2765 = h 10 12 13 := CC8.value_turn h 10 12 13
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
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
        exists_eq_left, v3021]
      cases h 11 12 13 <;> cases h 11 13 14 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 12 13 <;> cases h 11 13 14 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291, v2765]
      cases h 1 2 3 <;> cases h 10 12 13 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v566, v2526]
      cases h 2 3 6 <;> cases h 9 13 14 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v566]
      cases h 2 3 6 <;> decide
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


theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 :=
  OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.main OMACombCase1.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_case1Proof OMACombCase2.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_case2Proof OMACombCase3.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_case3Proof
