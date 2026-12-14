import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-! Split the case by a decision list of fixed values: part i assumes that the first i - 1 listed
conditions fail and the i-th holds; the last part assumes that all of them fail. -/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1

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
  h 1 2 3 = true →
  h 1 2 4 = true ∧ h 6 10 12 = true →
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
  h 1 2 3 = true →
  ¬ (h 1 2 4 = true ∧ h 6 10 12 = true) →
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
  ∀ h : C, packet h → h 6 7 8 = false → h 7 8 9 = false → h 5 6 7 ≠ h 8 9 10 → h 4 5 6 = h 8 9 10 →
  h 9 10 11 = h 5 6 7 →
  h 11 12 13 = true ∧ h 11 13 14 = true →
  ¬ (h 1 2 3 = true ∧ h 10 12 13 = true) →
  h 1 2 3 = true →
  ¬ (h 1 2 4 = true ∧ h 6 10 12 = true) →
  ¬ (h 1 2 4 = true) →
  cupCap6 h

theorem main :
    H1 → H2 → H3 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro p1 p2 p3 g
  dsimp only
  intro hp h67 h78 hl hr d1 d2 d3 d4
  by_cases c0 : g 1 2 4 = true ∧ g 6 10 12 = true
  · exact p1 g hp h67 h78 hl hr d1 d2 d3 d4 c0
  by_cases c1 : g 1 2 4 = true
  · exact p2 g hp h67 h78 hl hr d1 d2 d3 d4 c0 c1
  exact p3 g hp h67 h78 hl hr d1 d2 d3 d4 c0 c1

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1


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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,true)],[(3038,true)],[(291,false),(2765,false)],[(291,true)],[(292,true)],[(1708,true)]]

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
  (cond (Nat.blt j 21) (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x4013e0b3210804013c083210804013a07321080401380632108040136053210804013404321080400b000fedb40400c03fb2d01003ac2b003b72c01004ac03f72941004a403b729410049c03b728c100314009e0048c3840372e901004840372e841003fc0372a541001f003b6e101002e40372e101002dc0372e081003dc0372a1c1003d40372a141003cc0372a0c1002bc0372dc81001ec02a61d41001e402a61cc1002a40372d8810028003729801001f8032e98c1001f0032a59c1001e8032a19c1001e0032a1941001d8032a180101700a98650405402a618c1001c00329d9c1001b80329d80101100d97650403c0325d84100d00b97610400a800d87610400a600c87610400a400b87630400a200b87610400a04c0261d941001f910098763040000009f0403b6d58101e00dcb5204007e00dca5704007c00dca5504007a00dca53040100261d5c100000007c1009875504006c008765504006a0087653040340372d08100400ca64404000000df040329908100184021d914101f0087643040000008f040372cc8101a008762304060021d84c101900742120405c0190850101500642120404c01508501011005421004050028c8481012007321204040018c850100e005321204030010c850100000003c1008760304000000cf0401084081004003210204000000bf0400002bc1 0x47c661884241008cc3fb72e01007c83fb6e201008bc3b72e201007b83b6e6201008ac372e6201007a83fb6de010089c3b72de01007983b6e1e01007903fb6da01008843b72da01007e03fb29a01004f03fae9a01006f03b6dda01006e83fb6d601007dc3b72d601006d83b6e1601007cc372e1601006c83b6dd601006c03b6d9601006b83fb6d201007ac3b72d201006a83b6e12010079c372e1201006983b6dd201006903b6d9201006e83b299201003f83ae99201003f02e995201005f03fb6ce01006e43b72ce01006dc372e0e01005d83b6d8e01006b03b298e01003c03ae98e01003b82e990e01005b83b6d8601005b03b6d0601003a02e990601003982e9886010078c2e908601007842e508601006fc2a508601006f42e108601006ec2a108601006e42dd08601006dc29d08601006d421d08601006cc2d908601006c421908601006bc1d908601006b42d508601006ac25508601006a4215086010069c1d5086010069419508601006a0328c8601006982e4c8601006902e0c8601006882a0c8601006802dcc8601005f821cc8601005f02d8c8601005e8218c8601005e01d8c8601005d82d4c8601005d01d4c8601005c8194c8601005c02d0c8601005b8210c8601005b01d0c8601005a8190c8601005a0150c8601001882e98c201004fc1d084201004f419084201004ec15084201) (cond (Nat.blt j 3) 0x403a0333f98764904037e331e98764904037c32fd98764904037a32da98764904032bd987549040329a9875490402f5a9865490403723259876549040377fedca3904036e321e98763904036c2ffa98763904026fcba95390402fba9875390403662f998765390402f7a9874390402e3a9864390403602f398764390402f198754390402bd9865439040361fedca2904033ffdca92904033dedca9290403342e7a987629040237cba9529040337dca85290402e1a98752904032c2bf9876529040331edca42904022dcba94290402b9a9874290402a5a9864290403222b598764290402b39875429040325edca329040221cba83290402ade9873290402aba987329040277a9863290402f42a798763290402f9dca53290402a398753290402f5dca432904027f987432904026b98643290402effedca190402ededca9190402e4277a9876190402e227598765190402e0273987631904027198743190402e3edca2190401bfcba921904026ba987219040237a98621904026798752190402b9fedca090402b7edca9090402ae261a9876090401b1cba95090402aa23d987650904023ba987409040239a9873090402a423798763090402a9fdca2090402a7edca2090401ffa98620904022f987520904022d98732090401f9a9861090401f798641090401f59863109040279dca2109040 (cond (Nat.blt j 4) 0x6d3298e810119661e98ec1012c21da94ec10118661e90ec1012b10fe1da54ec1010f61d254ec1012a10ee1da50ec1010e61e590e81010de1e550e8101289da150e810129f29764ac100e86e9764ac10128f29364ac100dfeea728ac100df6ea714ac1010d253298a81010ca13298a81010c153298a81010bacf298a810108661e98ac1011b0ffe1da54ac100ff61d254ac100fa619254ac100fe61ce54ac100f9618e54ac1010814f29868100fce61e886c10119a628c868100ef618a546c1010e8fb61da486c100fae1d2486c100ede192486c100f9e1ce486c100ece18e486c100f8e1e58868100f861e548681010bcefe1e508681010b616508681010add6508681010a5ce508681010b0ede1e4c8681010a9d24c868101081da14868101084ff9da10868100ffdce10868100ff58e10868101081d20c868100ff9920c868100fdd4dd0868100fe951cc868100fe10d4c868100dbe18e542c100db618a542c100dae186482c100fbffb72a64100da7b725da4100f93fb61da4100f8bb721da4100f83faa1da4100efbf6a1da4100ef0dbffa61da4100ee8db7ea61da4100ee0dafaa61da4100ed8da76a61da4100eeff72a564100ee7b72a564100ec3b21d964100ebb721d964100eb36a1d964100ea8cf7e61d964100ea0cefa61d964100e98ce7661d964100eaffb72924100ea7b72a5241 0x1138b4c653a044b6d31d8e81b4c863a07b654ca41dc6e95b058ea48681c76d95b05db2a1681e95210907b64842410fdc74807aa14ca41638521a0721764ac174c853a040073000007f042c4032ea4411fe016d7b73faac1016cf72bfa6c1016c772be62c10019fb7f26281016b772ba62c1015a6a372de8101497a5fe9ac10148f25fe9ac1015f94c661fe9ac1015f321fb5ac1013f765fa9ac1013ef25fa9ac1015db61fa9ac1015d321fa9ac1015c949661fa9ac1013cf25f69ac1015bb21f69ac1015b2e1f69ac1015a93f661f69ac1015a21f725a81014913a48b97ca6b040522564b87ca6b0405205624f5987ca6b0400cbe4008be8046253e4f1987ba6b04053c4ef987a76b040561dcae95b04043bba9dc5b04053dca8d95b040534876d95b040532876ca5b040435ba9c95b040433ba8c95b040431ba7c95b04052a876c95b0404e6b9ca65a0404e4b8ca65a0404e297ca65a0404e087ca65a040520876a95b0404b1987a65b0404fc4af876985b040521ca7d54b0403fdba7c94b0403fbba9c54b0404b2b9ca64a0404b0b8ca64a0404aeb7ca64a0404ac97ca64a0404aa87ca64a0404a8b5ca64a0404a685ca64a040479987a94b0404e4876a94b040475987a64b040473987a54b0404be471876954b0403e1ba8c53b040478b8ca63a040476b7ca63a040474b5ca63a040472))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x1ec6543904cb46f6d325ce811720fdc658042e1d060100a632507a98c824143b718ca4154010c8101b54c63b0551d886810b5410804010c4001417320a06a5cc424136a0b8731804012332e000005f04fd55bc3f50b57a3a990ca4100a6545045f45d45844dc2e1d0e014b40b875480550dd8ac10b54318042e550e01437621a0655298ac1ea621090400f40f74e606b3e85363f256c3f857242e5ee5700fea8780400000fc1000004f041b428d7a4c9caaca8c2901c02b41b8bf4ac4a8432a1ce010ca8748041b51d4032e1841edc942905930cb592a54a8106406506600b7642042dd906010b76438052cc02e19181643a92b04ebd1bd3f41a1dedc8429041a5306f00c8640041c993214e8128b648521a041b404a23e053a3e65603b64ea478474166b76c94b0402d9510100954250596adb2a1681ea8542906db215281edc852907723a56c1064e95420905ce148681316420a042dcc4201002d4ea56b53dd126749326f0712eb30ecd4b50856e96cd0b449c3f7192014601ac30d391f8df0a32c32a0ca8648042dd0c2010b7431806a1ba56c1436521a0594bb436210a06cf218a81ea862190400ae0ab3a952337f0fdc98807b7254a41b76c95b0402dd8d014710b76318055f93a003b2a1c12370fdc87807b72196415562af23d7d1d4ae40194c80127e3bc57c0074322052dc2d0c8201 0x460643208056ccededd324ec10eb0b7410805058c828100ffc0190c8c1e9543290401d90d0123201284c4a35fd1ab4bb6764f96b20ba13e0bc3bb2d78d6e56dd6cc1d88420127eb3c762a04f9c029884c10af430068b54ca2b05d0f28ac11343c1b42ac2b81a42bc1842d50c201221437210a043f72160142f325b3c872a04047700edc97042bc4cc2c4cb195743ee3b062e0a44785f21a04bc67c396915f2a5950e4122f1241250fe9658041d80298c8c100ec96704f88406306e0aa0a47c1801e6a6150e410b8541804017b0f24715eb17946f2b71fa9ac1dc8ea6b043f71d6010f5754ca3b061f25968107c005d41dccf54ac019509c12fe0fea95804a5ff0ea4715eb467408dc9ea6b069948424114e94cf42dd4860152eb7c965a06a5950a41001bc3fa99601a65432904bd403faa50113a30cc9480ea17d91816e85a11e18cd22ee3fa9a810b85438047a98542906a590ca414feb5c964a04032c4fa3a243a5b416247262d4380650076430042e190e014ba067ea6420904df462402e1d50124728ab83fa61601282e14c6012ea614ca4153101e1a0328ea65429053e404305aa1384385b246862342e0fb8758042e1d4e01b8fdc6a04a97b7190a41b7c643a06d7190e814fe0b5310804decc5d0828148013133f5ab4d0942a0ab509d6844bd0fd7e91ad8ad4cd4bd4afa9950e41) (cond (Nat.blt j 8) 0x10b87218061f258a8134b0096521043b2a59082411a80ef103ec735cf1082810b873080406b912f1210f700c9650043d02fcfe01d508201008a93f8684e99a6e667e1a706e1bb1393f25e030a83fa990a410b00fdc738040325cc816b3494959fd18d6cc2dadf2592810e162c6a00625f84fc6762240fe0f100c6430061f190e810fdc4380448f713a8ac1973a21b07fa884241007fca0fdc84804032610814f167117a0611ae12ca984329050a99d8c6b81733784f266c1fa00b87440448168c2e10c601a97432904b9c48c0325d081fea62190468c1f801f6497a05b53b19987d13d19b94c1bc13a97e17d97d17c0a905e7fa98ca410776a51e50a407c4391b1b4c963a046801f6dd328ec10096323041f15f9a203f721a0116e07700ca870061d324ec11a00b87408043f401d500810ef679a96540904036b00c874205098a88b883e773aa6281fea952904ff8031d94c117019db2a568116518fc85b04b47133123007a47a13a598d7f43fae62014b84323ba3b827a5b20f31a01763e0175205dc03aea4415bb24580fbc03faa541125fe953290614ea4ac11272401bf1364bd6374e363d4b34d0b4ed4ecc9d57c56b43b83bc5efb7254e413ba16f57e00ca8720432a1c6010ee1355b400b6534043a44e0be40254c9410fdedc9329045983f6db214e812780fe0ffe95320904585d2148681 (cond (Nat.blt j 9) 0x12a657a12557c6f62a45a46fe5b476f1fd0e80e26780b1073069067308904bbb7218a41edc861907b721824106e77b00fea65042b9ea9eb1f88be8bd06c7f990ca4132d63962d1a342b4bd16600e65450469469b727996c11a60f91a70c9543804c34efea610907fa98824116a37c1a7690009ec2987c81a1e713cc2dd9b55e5bcd5bd300c86420589879c01d0c8413851a80b14af43322a0b82351aa1ab3751e54efdcea87a047a01c47a9cf194a81fe95219047f005736ed4ed3588568dcf8b56b6e52735e177a5691775294f34a33ff4e14b1179b5c863a045e4ae05e85ec3b85f10dd84281437620a050c5d82c153b53513f43c861a054f2186811e306d359ef73a99281dcea95a045b8026c26f07757a7351e364f35392d72192816230054321055a1b8adf2192815f500c8644054f9ae14f3fa990e411a12374731fa1f91761694754a343500c874006e32196811f10ec53c762a043f714e01dcea65a0773a616810f70fb0fa014d16e0a2c32190e0100984b5626bc5325f45f04264222e216d16e0761fa1f07345fe17f07d1f14a01a1fe95429051a6db1d5281dc7e95b0468a152a4ac10fdc76805db215281014d5abd4ad1dd1d4cc45bc5986bc6c00edc8649042f57a4d008d1f1ab52a6a42325326ac5286a80641b16f00781e51631366e03fc5ea4720e158aa91c0c7605e00e30bb 0x48b84ac4a613258e81725ed963290469868ae36596811a61ac1fc227003725d201127974a21b05cd1be03fed3724e817d0f405f276c2fa5f01ab1a784c962a06e32596812201e30b85308046f14dd88281537621a04025880c1067edc920905cadbfe15324ac11fb1ad00bd9ebde8dde4a95fad3bca90a99bac490894aa5d3ab1337805e87622f05f076a00b76440402e1d0814ee3a81ff4ec2696e8ec953290402f10a82b80695e473e2ec5ec7665e26ec1f3228a643209053dca809fc7f07bdde5d9d4a569c6a1bcd9e43a05f1c0dc9718043725ce01b7dc94a0510b87108043721c601007410005c64c8281ec941090460e6975a21b0590e886c10b87518052b8c881d50c6011770324fa8ac11c3724c601b7dc93a04fe40250c401227a6431090403f03bcc94ea2b042e802b82bb77476873e1535b67305ac32a6641079c9a9ec13b92d09a49adac03a47a89b83fb21e013afc86e95b043d8184db88a089802b55b372d3276615e377e32d0fec988056a9c90ac97b9eb96a06d9d81cb93892a93c06e1a986e4be0bc06ea5d6992c1146e9ba5ab4d842fc9f44ec3725d60120584a802fc7009632504caea58842411351ab00acc6c46ccbcdcad0c52f54b558d99c4a46dc02d50d0116771d785a0ca05f02e614e010fec85804327a1340dc875804038f853a61b04de773aa16810dc5438040)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x10ea0660ed0f013500de1c855dd9a4a90a94c9c186d5ab52f3bb326006543204c9ccc0a997c0ca91b085ec5ea985432905b2e12e30ca854807faa196412e30fa852a91b043ec371d0e012b674c852a0403700618d5a5d956fd984bfcc815e549cca4bf89fda9c18677a376b767425286b44ccc2f61aeb4c853a04acd4b4dc83a052dd1df20fa4ac138036c56b6ff0e46677e16a30618d8f448c029909413383243c9dcbe8183e5642f92fb7601ad27a7b25fa5744f82fe5ba4a62a264a953a07f724ca4177c7647600781a61b3621a90b06d31d4e812bd12a36c27b0b7621804371d920176ca52a0592a48681641a90b04ba1486a42c1fe92109046ac5f86a3617a4ac1b4d853a04053c6f06307aa3386387b26680608d9d0183462e7b456853057872c0dc8648043bc3c569773fa62816f06e42bcb7c863a055cdcc5c848f04ffe990ca415a02f6236dce974a0445f95e1317620a048f82d0c4201019b0182c52872457e2b672c6287a22345200ee33062654c862a050f218a810dc43180421e80a91e90ef014f08c29950c641234371233014e9ce0684a816e0032b52d0780a65ff1aa62177b3296650740e50f62f579a6b700b874605ac9823922c7b67a45385660065437047f83721d2012f60fec848041f0032614811c6d4c0c1ddce87aaa594ca412803241284fa6f65327b0226774322 0x46a418ba1c03b254413e933233ab7ca54a04a2e953a4ac147f0a333a4ef0018243e16b23703715ea060a1590de8dbc32a1ca015ad77d062d4032ea0c17bc6ba060d1b80183a0087421052ccccccd0bcd7ed0fdf8ddb45fedb2a12812fb3e232ba84e92b04bf2db2952810ba8638041ec5f950ea4ac14e647633100ed4ee04884c1acc182d6a97832e4367062b57ad5bcd98da0dc4b8cb9d784dac262d2ef62b3234273253267613274ad16000edced1aa1fd9d12108b8cd94b88cc04bcd98d9cda95b8dc0b996c1eb16d9ac8182c7b20e246c0680e62eb32d00ecc4b9aa418233b16a76ed2b5060fd7856a54f5e94e5ff0dc981804f392d97d8c7e87b47b07ae7ac654ca3b048d48c56be61298ec1b4d863a04372596012a4ec963290422722b92b326e2a823200dd8ed8fea6a043e83f61d201754963b061f7196812ae00e9c4894c773faa6810dc985804372612017fe060c0a999e9fd1a89ac88fc6a43725920100ec96507b190ca4100c65450472a323536adcfea6a048d43bad7719281b7dc65a042dd50e01734a97542904027c3783ea27e985a64b04680ed48c81b0037837c0e50f366e7e83766767f06a606185ac8187266c06e0fec8680403b721c139bd0fb8fa1cb822787f262a5f45a456c3f656427a4f876827b1323ba5e227c2fa12377027d1f027e22f12412512623063a264) (cond (Nat.blt j 13) 0x132f0fb873804fe0af482e6164165248b85d88bc042d0797a517a723061f50adc85cad533c32f062e418a75f55b76694af006543305f88b8c18327b800a64230488d9a598cfd47b47d87510dc9ea5b07b2550a41c9ea65a044f84fd39a995082411fa327739420a048985b889c04255ed7bb6632e477d1fd060ad08df8df857c6e17292c12ec1632ed17ab8fec6a055c4fc4b985e03fa17190e81ec6420907193a8ac1517420a048802e144201985a21b0406fa061d1bc0abc01d508c10a0b7dc95a04ab0aa403fc6ed57f3b50657f96f7061c5bf418773ab063c57a4ea8eb1ee48f5d0618d89458d032711e95f4f137137233163947d06085eac6f4180ce8591084633c0621e0064fea542904cf52e3723a96c13721c8527302ec03f63f96ea57c3b23a723a160063b1799ed98e0ea0ea5699889aa01860063b8189db9fd858c5c5bd0186eb7ca84a052843a92b0521bbb7c854a049dc95429046d8dac4f4fe8ce448930dc86380437210e016306d50aa42c17f74af0b7630804da58e1082814fdc84e92b042c0046f15e84632000fa8fb5af95c0e98dec8b84d018e05ba7aa62c37c37d57a060d167627ea1371656e806188d7f07761c800ea8530403b215c1106b11b2df25528177dfdc952904bec0060acfa1b8c183d6b956b3a1062ed6d5e9589c02dd5101b7ca85a0403aa15413743755ee (cond (Nat.blt j 14) 0x1076431805dd418ef47d062061fddf418f77ad062dc192b6bb4fb6bd17206294984cf89a94060f4183b66bb75ca4b041ecd986f4d9c7d03fadd601b8fed6a057a8cfcc06432b87c964a04025908c126bfec9429046943a21b06a50c4241278365d64ea2b06d7590e8101da818e44727a2064f61f250e81b5c943a04dc8d80d8404713a90609c3b261601b7ec96a05d964ca2b07259082416f306f071070011b11bdd8818bc46a3daa0197823a6aa32b061c8db8be418f84003fb7181062a5f8ff6990a414620fed98805cf418ab00feca504981d98bed806e06d683b574acb7d965a043b260e010602f6ed964290548402e1cd013643330b831080660e886c1839521a05cc6e5728ac1954ca2b04da00064fcd8c301ccc18ad43b0a90c193e362007643204043b43e0a71a81b6731062ad0e4f3f13ee3ed36a33d0639d9dd00659c8a4408b06034c80043a43d72e0a67b21a71b538fc0fb4fb0da5889fc106726765e4730062a90e1ce1fe1fd989973235a82fd082d47ed6010e4dc5fbc2d451c6010ed0e02906946ccc3ee3eb3ea3676207ee6762f772c7b0399c0dc0ce8d67472e062a10d9cd80326150119fd5fcdfc588d4edc954904bfedf725a815a3ec9642904bde16590e8101ca018a2430064f8881ef81838062b018be3347267302e5007542104900c965404021d49014ed2f4473222 0x10b9721804adadf258e81009752104dd42e058dac94a9b8018a4376062f10a212548681a65320905688de818e206381b8ae1328ec13b80b8410804f8004e40a57b50648defc193947367b47247447d3263f200eca95059c17fbfb24ca4116ddb24ec1437062c3fb254a415b963a952a0418a6566012f9ebd1b018fb55af59d51dca2cc34e3ed066c5adc18b372d07f07146d46e4716e776d066cdfd419b51eb3f2253062e418b5573b4ca83a045dcbe8f2a04e212c179b4ca53a05188be85fc4532a90b04c99e90c9d09a18ea4ac10188178002a0c8c117900a5327045dcbfc5e404b67a746466d46f3e5060fd6ac18f335ad4032a1d010ca764807b69d964100da870043fb61e0107206446046146472a6e406699fe818e4062e8194842017257232383fb3fcd86e95b04ffecf618a81862a91b0404ac77d43a6634653bb060d56841b5f43b43c43f73b6bf066843063ac189c85bfcfdcfe44e4fec8c88d05b04ed2c5d3294a81012a81add77d063ddeac192577b7a50629c76e766f66d66b52b062bc18393b63b77d18cfa10e50e018673ea43a3b8ed954290418f07386b243cb76d95b049b09a52b43b83c0029509410b656433d1673ff3fe3ee3ef5b23ededc921906e1724ac101291fe4195777f063e5dd418373b908ec10ccfe90d018eb6310bc3b601dd1fe018360766b8063881919278))) (cond (Nat.blt j 18) (cond (Nat.blt j 16) 0x41820065b83c03941b10edc8818fe06308ce029819b83e773a06088197c52a060e819f55705682eb4323e52a61323e67681a84313bb3e80d0d09f50d8052f52b7ff065b43bc3901ad0e819a76ad0a542d2237397a97bf066dc1821065ed4a41839067d045b71568d6ad59c18e33a54334303e42b92ba2bb4353e53f927c27f1a72a23ba2ea54c962a04a90052c0a306943842b221060dc19f20618c1a2310500a6435056d802994d4157f0648558418bf790c11a400664357fc065d94901824065f8193c064c0192c751a1976242b014854a1fe419670e90be7fb065d548dd452063a40254c80107e0644334261fc00a653107fa94ca417b63018fc64456653c0b87528046521760b040065914893fdfcdfd4196f4fd0795d92e1ce8100ba64604187f7350ba6ff062cdd42c3ff3aa4213ad0b952180432548601b95ca4b043c42550c6010dc9838048f82e02d804f37eb064e42ec2c174266ed063a4c8c2b41935fda6329053b82b92f9fb019664f43802e1cc8100b97360418b8009532704fcc1b5bd418a93f53a0060b6d365ce81b4d953a05ce548681d9ea65a04dfc04ea3f700754320402e5d581cb7542904028fe5be0fb1f80193a4e83f13a03f052e013953a493f86bf062ec18dbac187f3eb3762b92391e17bd064ac2b4289efc19394e77e7065855e5cccdacbd41a21063e418b372d (cond (Nat.blt j 17) 0x1064a04d049819ae07b568066c84a4df01866067815b8196e76e46506699df819fc0087540050a47ac036614813fd2cded4eaa58c824137c009632706d361ce812bc7b5466469467002a91e5de019e4060f819ac12e1230618019ba568066a81878068cc18b6069bc2848065d81974065c0efd8f1e98f84dd3b698864146e7ef3f056137107d3e1754ca2b04480f8ae371d68152f3e24207f185d974a06cf61ca810fed858054c00066a158c18370619c19e10bdcb643290419818e477a0790a2471067b8ff5ce01934066f04983e019a0066903ec1838066c95801870068ad836e06d3e953a0fa52a3c1920063f818fa72e13f5bab5d974a04ff4a810a89d4da4fc11986f6d772528177c6ae423424064d2d765ce811cf7ff2ad7650e810d9e99d90f8585ea145cc8281014fc2d81830065f84803d46d94ea2b042e50c60133b278014f145d0c28113b67013c060a2e5328ac1943ca2b042e50c201014d01828065d83e03b41d118dca8192606b28d802b819e03ef4360618819fd250e033ac3f07f63e3106c02150c2013ed014d54c81c91850d074360609819740f60eb728064901a4833e0e8065c1d52a0ea4fa29d8019ac066f82b01828066894c0eb10e990e882c17f10f243a0f313676d43633906543b009754705d765d2812a0b8d975a040371d5813e62a73e7106a4ef0052c 0x5cd55b95b53a92f5ea5d8fb73ea6c100dc9840437219601069d3fb71da412337df941a31060c4186706ba52caa5d50641754ca1b06a6150641621ca0b0402e5d50100dc7520436150e014b900d8654052e81a69fa6210907b5fe9ac1edcfa6b0403b5d50154dc62a043b550e010018f4062d8187c06ab41a71067a85b0584489ea83a12dd2a81a347a81518df069901a3eb5c764a049f03b2192010ec964804193d23007a23d4a9003912cdde819767b24a6061e819f45a2062c81a6d062f81a7e061e019ba0669819a2065f9e898c91e50991e9fa15141866060a8029880c1621a20b0505d8828147d47c1129d79405a4078066d83812bd01c8245904d819be776065c818ba069e8197a62e0ab578138065f9df818747ec524067884e4eb10a09e41876067c15f91d52881a2c06689080187e1929801d504815e37b377942a654a21b050bc197442d37f1a5d95ea2b0654f28ac10ac015fc1cc19b10bb4aa2c2e61520100a985506a5484241061b018b2069c9db8196a7e4065c93f019ba13c1316263a44200dc8548044b419b50a256f12f53f0a6062941a60065e4fe5eec8064bde9419f10688c186d0679d5d41875067bc2b6a5d50e4100b875604fe82e14860146f6e42e5973ca2b0617258a812e1421015c4187f068e81973061942c5281d9c1963062ac1a6b065ad7fcfcded6d5328ec1)) (cond (Nat.blt j 19) 0x11205630b974380552be975ca4b0419f30ec9738049643ca0b053c1d77192810ed7518043b5d4e01759621a05d6e50e8120196685b964a041841963066ed8b4186b5340029d8c5ea17857814f5fd819e4061b1ed81d418360d8643807b63e9ac10616261bf0b9643805b9dd6590e81b96ca2b0421d4c601739621a04c5508281087310804062707d62406ba1881df96dd6d94cdeb01aca81fb019ba060c8182c009765705d0b9753804dc49d4193832c974ca2b046d019ad4d90f28ac11ee6bc08531080419eb4ee0ad0b973180406200767775b05af52c7a5064069dcdad9c4db000750818ac06a06f1805fb0745fe7755ae5ad52a7a306227800a984505f8819b02b3943a62b0599c37250e01065f1b9005f75fa5f90707715aa5a95264f97bf066b5291a00c642505fb019e800c63250418234fc7e177d709c8fe81833069bc1a995c19b1066b61771928127734025d51413fb181a3f77100db85504361d0e0100b875004182c06498197cb7dc64a0400670ed8648043b61d60106a9a1f7192817c197b0ed743805d3718a810018579002e5d401336063f56a6df718e815a0066c03b614e010ed8438065cf18ac185b973a0613718a81063cc1969b8dc64a0405e25e161ce55c95c53b9385e9c197546c00c6525053b9dc65a05399d944068ddf9498d417f32c555ffb7f25681016ed6f96dd4 (cond (Nat.blt j 20) 0x17f86316305ad061981a34062f018260e506be1680192e0d875480421d50e01008754405fe54c5ae4df528c21d0c601543621b0439c3b03b82b000f167867b6747f262b62a5a7060802fcbd0186e0629818f606280186457f0be06eb021d4860107c2c6c06c88e0a081814d5684d8912ff003bd9e497f06296285a506188183e068b018b47fe0bd06bc01834061f81e8d87e990824153415f3ab08bec8a0402e3725a8166d06afc2a0067506872e06906a06b06c06d06e019d19c41b350ea66d7eb6246235a07f90b82ed060e41a27061fc187906f0703e006e2e437b071fedc6490488e5f190e8123d07207153e019a99c439d9c1fa18858815f4187c575577063b001d884011a6060e5fd42d018350688c182b061d418fd0e215200974260419f0009542306e771928106b2c19dd50e8006690e266c6657e35fc5fb578061dd5c15ac18377f10b00b10b206c942ccb991b86480325d0015720854318051ba16e5d281b8dc74a041977002f599def97dd7d95cc1872282e1fb02add7725281441b02e0182f060ac19f906af4186b063cd1ac025d0dc100c974504ec0b9d1067f590c18990b282c14c006bac37190e014f975b964a04f065cc197106f63b067a55881879002d58e18fc18641267b65ef5ee56b061a835d886010af0b00609c1ab506b9dfe418eb00fedc50478849650b282c1125 0x10b3063fc1afd0688d8763068c5bec02ea1d816002ea15810ba7638041ac8b54d92b0402e1518106a8053a6f95432904d89daa15281b6da54a05c84190cf0185f01bd85b5a98f00da923041be9064d418ab5ac3780ba5438052e695364ac1b7da85a06dfb69681edaf98b04006fec0190c40106a89dc2550c42416355a498542090406eb1620639401950c0106ba818019e8661620064a019e006f82e1b256c15a66796f9729062dc1aa746a07d62906afdebc036ea4416e46fa5274ad0ba87380402150c017a413557d0ba8438043add8e0163d63cb85ca2b0403ae1d0155bb2e3b65681fed942904f1d8a419ac6280ca863807e5508241a86d94b0481c3b618e012092ec86da54a0401317fe621a84d92b07e54842410eda87807b63e56c1feda90907b6be56c10ef37584da52a040129fed920907fb648641009420305eed7dd7e005eed95420907654842415f45f35f501ab048818b10608d8f18ed6e16ac1b35061c41831068fc3c018e7481a6753c0cbf08f0227e07d76539bb440fe07e3221806a81216ab060898ed8e96dc18300ef324441a665625aa062c195328ac106ccd4e8187563b064dc2a096eb5ab53dfa6542904f983dd4fc3ecf903e2e37196812fe4a607a0669c3b61ce010ed8718061ed50e8187b965a06d53a8ac107806d99ec83e03b83dc06a267b0f8202e5d52010a4))))) (cond (Nat.blt j 32) (cond (Nat.blt j 26) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x4fdc036dd541069ddc8c2b01b236b2064cc1fc1e715364ac15370eb543806dfb716816b10feb76805c97aff71681007902f42f90c6482c1853921b04194c420101d9c7801b6f06bf4196906d9c2fc1a677c181fac188dd9b801a736f96a9065ddea41c7706bec0219510100b8655042e188601070e819a67aa0fa064981a76071f819e6078008632104289af5ab935fc3e80a75438040215094177798521090419c7064061a76d95b04036ea041066901c43b69ce0100a873005ce9486810ac7ff06801cf1ce81b6206bc0193c06ce82c924def953697726372150a41b7ec85a05ba99e8196877a068f81cc1aea679063f803b6a541b7ed95a0428bf6550a41da8542907b3f66281676068ef2bb6628101cc41b3906b9c193306cc42a41a3124a7b530d81aa819b34c1c1da4f068dc1ae30709c19734f67776723bf6cb676dc8f95b047c7ed95a06dbb656810ec7638043fad8e016b4ebfdc7a04072a1a30065423041abf007654404192a06ca1eb36550ca4173506cbc1fc1a270edc98804cd59fc19a8201a7806ae1db0ed2db6152813c1c81a2b66a070cda543921b041c3e73c0edc87805ad59941933765101d9cddac8e63a852a049069e2ebb61e8101c89c8c5e41b7c63006ac99858bdac9acc187a068801b6a06ad9e90cbd9e419a200b7632041a7100db655059e1dfed9549041a29 0x41a75c954329043a83b44c82ec1e81ec3fae1a010eb743807aebf66c1b8fd95a06dd324ac1641b7900fba8505ff818340fba768043d007eb26177a77b065881ae07e606ba01c32067f81d26061068d81883a847612f40c1c81bf833c063937254864101fa48fc1c2b778779065801abe7e407491f068d002dd8c012f106b9439dcfad8f14ac1068901c2e071a002e98c81843921b04021d0c4100b7434056ed90e486c10764308050e484281dc52109050e548681067af725482417fc619b63c21b05d8018e900dc2130402a18c81fed21090402ea1941ba9ed2b043aea1e0101ed5ed1ed8196e00ed984043b6152017620eb07a76306fe819e65f9073b802e615810eb85480402e14d0100ba9530402e18c017ed0f706ff4036a15c1da5432904900643210419f6b63c92b058ee14a81dc8521907721482412f8431520b04d07631080418b2001cbf06ea41b3706ccc18253ea07b07ecaed95a04b0eca87804c7ab06aa42ea14e01baed98a04077c06e901b32065f81b7c0f4069f01d01d418200773ab6f559bdc19ea06da818367b407a06a881aac071c819be7e20065436041961634065431804ffedb150e810615e220f060343add86010628372484241fd9210906d5324ac1ebfd98a04600eb85404077477206de81b28065d01b720ea069c81a81adfd81b4e85bac1a7e071a019b4) (cond (Nat.blt j 24) 0x43b61d20100a764004187206eb3fb654a410e7001d26072a018652bb7f47f5066f01b6238196aa9b761a04c0628c032e94c1067f01a7606be0025d94c113c543a91b0418e20eba54805dd50c5942c17ae7a70095213041969064c45dd3e42fc025884c1fed96590403658901001839060e8ac1fa5fa8032a5541061e019b006cdaddb296c106cec5c019f1069ac1d2d06af46a12803fd1f91d83b2952011a006f9848c1a7476576676c064c01aaa06ab1e91e89e9aa1b656c11aa0018352ab7e47e5066b01cff00dc85704186112f00aa418337e27e3071e9d066a8187698543190419eb6c19a1005431305d0d20670e6070d81be00b8773853c92b040060bc182c2a57be061e01bb27bf06699b06c90182a071d818e6009543106db250e8106ff019adb1d8e81b6c953a0403261181c94d52b0403250941062331072d61ea50e816351c1a42b860a30a2d543109041abfb548241064db23b552810ec871804027807191d0677a6064bc1a01a41a81ac1b01b4006085ec1ec41c68068d01c2e372063e98001c627fd074eedb260e81680250c4c100983170457296fc063f93b550d8cac11a100a632705fdad8f28ac166e06bbc1a7d01fe49bc1d347a8066c9ea418620ed9848041c3f065bc037249c1dc94329041af306bac3b7152017f006127e2c1bfa06ea01ba6073cc1876061c2e1b152c1 (cond (Nat.blt j 25) 0x41c75063ec037214c100db853044e1fe15840062d4cac1864061941a2c06ec81cfc00dc95304182a06b9c1ab30608d7842e9d9201060805c81b260eda748041a80062c4c9c1860061841a2806ed01bea076901a7e071b81af0063d0029d954100a87510429d4820100a7542045a41d3c0a85218043b695201536fed8529041d7200dc85105fac1c3806b983fdef81af406084182908006aec1d7b06dac1b3345fdd5cc00629818a72fd060d8183706f0639818b4067f81ba407006ea81bf21bf069801aba075f0906cb07dd3bc5b93b53941c47c01c36070c05cc1ae462c7b57b67bc06e066801afa06bf01cb03f800d952105fc9fc7fb5486417f5436520a041bf6a188641fd9520905fcfb2bf66c1c86ed5b0579c007388187f2f5060b8182f067d818ac17a06eb32d50ca417002e9518106de81981941bb6068d81ab0075c819a2123282e90c601481aed181c6706b9dfd0f066a43a7fb6196411ea00dc86304025480c17fa316520a0558c0061d818772ed060981827067b81b7406006db0187206de81d6a069e06bc5d81ae26e543700b6434041ae94bc7e34be0eb4b0feda929046900061d0ba819790608c1824067ac1b7174032a55c106dd8f16d43b761a0402dd8d81b6c954a0402d90d8100b9018ad0689c0190c4810ca4318041a6b43a952a055e1ee01abe0ba87480402a1d081 0x178a56700dca5107b2be56c126b074d89a03fae1e010e92655650660728c1a63068fee3b55281061d418c3e41b6872a0f54ac10739da001df906db81bfe3c02a1510122243a852a0550f64ac1071fc1da7c84d92b04e081ce206d887cc7ec1c6a1f402db290e81b6c743a06db210e813210f64ac1071f72bb61281064d83b29da010018ef36506af01cac1ac061f8197028192e061fc1a6606fc81de206cb81b2c071f9ac41aa81be16d0ec7438041c3f16d063dc2a150e010ba8548047d07a05b41d7b072dc3ae9da010edc768041931071d429d0c601c74d92b042d800639ccf41ab4072906901876061dc1a3e06f901d2e065a13cc183dba95429041925279060941b23073ac1de606eec18e106fa4dc01a256c5b018f72241ff088946f419a3060f8183d23800cec1a242da2250a0228063b94b0d061c01a3a060f48d01b30066881cb0954320906db2a0e81618320a06a0f64ac10018e0336061bc1aed063fc8a41d2f061c01a3706ef41d27069e41db3076d44b41981ec5341836101ba30a752180418f22dfd01afc065808fed8549048a151e54c197b063bc1836525061a40062f4ccc186c061b41a3406ee81d24281833226076c818c036a18c1074acc063bc87f106be454c19fb442dd84201063b1861482810ba8618040062e0cb81c670619c1868068bc1bad062cc1bb706eec1aa5))) (cond (Nat.blt j 29) (cond (Nat.blt j 27) 0x1078b002a148c1063882c06f8a957068effb694a4107b27e06aa848032a18601001932064c0ea419b40c8e81af8060fc19765be061801cf006dc01d382a822b53f065901c30062a418e206e065c8b98187226b070d81ce2078cc1bc1a7227c00b7612042f89f81ca957a23b001930064b8e9c1b6e074d8a981c340738019b206bd8183e073b818700ec064e95d4183d063801b0197022953d065889a81b2a074980254c841fed93290403724cc12e126e00dc943041962228076070a818a3070881928070b09941e2d1afb85c93b06e17252c1265067a018a3062889e6e1764ac12700c1981872273061c49d49b14e49d836950e0100192837e062dc18b8069fc1c2b06d941cb706bd41ce51e5061a81d6f066a54d0193d2230710f42bb0619c1d2d078981b7b0eb27c16a06eb46bc41210da00ca850055b4556f23c00192506498df01b63062d418b6069f41af30738c1d6d0669d4c8193b22106f074ac186526e27027a064c4a803c85a0031509410e806ea87881c22061ec18019642b8072d01e25070a08f49949d4b064d8192e56952f26b1019e223ab7c543a04187c00ca52604186b101bee26f26426c266001922378062c418b2069e41c2506cfc1cb156606bbc1cbf0668dd0658468418610e506e9c1d2726a2760052105041d6852d064d87f01a83b41bfe061dc1bf6063f01df6569 (cond (Nat.blt j 28) 0x41cb6072d07c8aa84a02ea19201069a41be300d95230418bc062ec18be2e3fd95219043a81d77062f83b83b1ad418bf0ef00196c06cc819ee061e4187a063f01d2a2a50a8066b0b2342b60819829c0065ac196906cc41878067b41879074a418fb0a7066ac1ba9075c4b849915e05065f4a94a90a2332b5236071a418e2071841b7fda852090421ed068a139c18e3063887c83d01a76062cc0065a41b2f061d819eb061dc1d27063e429419a90c1b791e92a2208c4acea1764ac12600e31e7001967065941b2d061d01ba5075b4af418750749419e9260574065f498c2c418f70a30669ca80622f2b11bc134070f41c6b066ac1cf7062981e6606eec1b2b062a082345f30095433077150ca4123d1bb072dc4c018a807b26e17123600a7632047981dc1c2007b063c43ad8c201066ac4c81f00065801b28061bc1ba0075a0ae018700748019e423b56f065e08f82b01c382c036a14810846c1f000751e3cb85429040064f0ed47241b7c07590ad01b24061ac186c073f019e023756b065d08e81b38074d01c62066881cee06cf97a802550d41062837214ca41063a42a14c6011e42ab531920b048d4190c4201001afe0619424870019353ae06dd41d3d2ad070ec1ce706bf41864065ec85e3061e819b9061941cf5061dc3cc196100fed93048bd58c196c2320a0123070d018ad063981c81976 0x1a4d852a04ae8c9c007794192c06aae98b646c10019ba077f10c01b81d6d230070942064c41da1065a4196a078a41b6b06db41b7306fb41eaf2231a52f306706acc5d40066d81e7a42f077ec1e2806db96072d81cbc073c81d242e9065a002ea594106da41b6b06dc41beb1773fd064b8f4744b9074dc2221605bc1900077e50b41c2c12406b075a88b402ea1801078f4e06776b073ec3b699201074f88d8185ce85e85c3fb654641fed950904321d0e0106ab41aa506aac19330a873180440d886542c106acc1db9064840269062d81b2267a679010ea58a81a4d962a043b690e010019a7420077e4fbc1b3f1c1ca7064803dde074f41bbd196d81b63064e48801bf5073fd4a4500a864206df2a1a81069fc1bb5407b06fc58c2a550e012224f827322322e073e01ab41ee0019a63fc0668c1de8694941cfb074e41bb90065420041df43ea06cebb73e62c10728418fa5b0b76c85b0403721541072941931064c81b351eb0789c036a19410fba878042ea1c6012b81fea64d92b0699354ac1068e05f52ed81018af06abaea7f56c1fd521090403f017a0e700c9525046f7257b4ac11331ff1f31e016606a8c2d8c4201a63d21b0418be067f4006fa05067901cfe063841a6a0f21b90019713ea1e10778cee403b72541072f87074987a41bbe062a1a8018ea06fa01d3a3a400da867076990ca41)) (cond (Nat.blt j 30) 0x1016f81c370639c18e80779418e90719418ea063ec0473d9853290579e617486c1077b372590a41262063916a7193b4ac13d7d00063dc1bbf068e41db3da65429040067cdbb9691da0c001e36067d419f246b079910e8c064841b7a439074881d60079b81b7606df8307a801d41c20063d040798819f0069c818f6069a818f7068d81a2c068b81daa063e018f9063ec186c063e818ab063f418fc062b01a6c2095a3281dfe061b4b071f1d9c186f066e00078d419f146a0798d0e4b064801b79438074841d3f079b41b7506df43f6a5601079f81cc18f206ef81bfe00dba87041e3f067b42981eaf07a9c02dd948106499ab002e1950100b9656041fc1a6c063c01a64063c41a300769018f2063cc18f50619818a5063dc18a606998036988c1da62109055effb588641077d41864ecfda9a041c7273d0619419ae0019e707aac1e2c460078e50bc1f819791a906ff41ba306dfc1b7d06ded32fa067074d41d230739d2063fc18fd6f7070fd3ac1d69441881ed407b8c1d2f5819fb067e49ac6bdd101abdb3c952a045fda901df27daa4d952a056010f41a2a06fe81c6407ae81ec68819f2101c3a17f1a01361282a6181c72135067e90e9d4a81703290c2010c518a32d2a332f24043a075b41931064c01933436510a0402548541009510307fb64424114ca09f83a1d2a14a81542e9d0e01 (cond (Nat.blt j 31) 0x655368ac1065cc0069a5388d901a3b075a41d7962c072941a6107bd41de100a9647041ca650192707b881c6206ed81a019297a7b8eda6a06e3b71a8134037190c1c64da2b0771908241061feda21907fb68824166300ed867041b625e9663475778664971a20b049b5c971a0403b659410db51080445e337f87d943a053f8193b064a4192a012cc1c34063ed7f41c7606ea018fd076c81ee60649c1801e2e060acf9818fe0d9643807b67e9ac10ed9858040068d92bc3b41dec076b9bbc1c740e864380418f4065b41be13865ec481e75075941d35074b4cc01a335f8071c41e3b14a804063f945418fd063d81ba3ebfda8a0418f7696e1f00ec867058c41841b1885795d00193406ff81a76077c1f012a81de7076a5babfb698a41079c01d28068b97cc1c6c075801bbc00eda940699368ac12ca5b0072b0036884c1a64d21b05006b817a4192c00763100418fa0b95e906add7a818f90ed9838054dd906815418f2001e6c068a01a2c4a10bf076f9a079e81e7847006898188193707ad81ea406ed01bb007198036a60410aa06eac19e546e074dd7582e8036990c100da64507699082415e75a60638df9bfb590a41070fc1e293c18ec00b8752043ae1d601063a418e276006dbc03ae61016220638faff6a6816225a318d0679403b21941109269a43d21b041ab1063f6d721ce81063ac18ea 0x13733ea1a80eb730805d0758c01c19a807ab01ce2066ac2066b16e81aea064f004fe070b46153b01db507bfc1eab0738419aa062b41a77b5c974a041df207ac01cb2071c019ab0659418fe064f418ff85c974a041d2d0edc8580418ff069d8006a841ea7072f418a7066981eab6fe6fd06298193b062a1dd16d4193a071b41962001aa44f9069f01aa3441c2807be819a2069f81a76077c01de0076d01d7807bb002e61081441cf90729cfdd39818a45274a007f941eaf07ab41ea907a95c80210c4201073a01cba3fb389421423a9543290437255201064c81ab606aea0ee54a8177d952ca1b06a5d0c641435210a0421d0c201013bc1a7a069c81d6e3ee07ee41e7c072c821d04201076a47079fc192f077941ea383b972a041bfc4bb073b81ca207bb8197b6fa5627e3974ca1b065cb286c143b063b404ea065cc1ab56ea3ec4e6001a6c069d13a41bf807ba819721276356654396c4069b81a66076901d6807af002e61481071dcf9d2d81fb2079fc1e79079d41cb9064a4fa51bcfb0215042017bd4b93f306ac9b9cfa538c0069b41a694e6069c18069944901e23072ac192c065bd9897bc18fa07be58c01ca9079ccf941d6d368151b0193607cf81c3906ac41e2b6f26673e8063f419200649c18ff06498037258c1076541b280630eb8738058a0196b14eb4193a62962a62b074eca62c)))) (cond (Nat.blt j 37) (cond (Nat.blt j 34) (cond (Nat.blt j 33) 0x1067cc1b6e074a9ee41e7a0b720006bb41ae9566181cfb7019f406e072e43b188819f60684653e806afc1dfd071d41f6707de418f506a07a9419f5067dc183e1158019f854da62a07b7ea56815630158fb7e996810b256114006ba15841cf65c19ef069072d019a90668439c1dfe0634603e3077e01f740790668c19ea067b1ecc1aac142c41f6df6592810668c1e73079fc19ef0748c19a1067b3b7e61681067c14f8183754d962a04006b914f41d419e6067a1fe1ebc00000bc100a7650041cf04419e9063072b819a3065ec18210e20e1066add43a3bd06ad01df206ae81f6e065f45e41e78074801f3c0ac065f01e7a061e1f065f818ea4c19e7073f81e6e070c1fc819a5066981eb6b5c973a04b25996dfb652810c1fc281b91d46882c16e20250f68ac166cc94da2b041bf406fd9afc3b65d60157f973da2b04007bcc7ec8fa6b041aac140b7eda6a0723b69a816390ec875807aff7228106a9c006ac81aae52b06ad4d42a3ad076c81de24c1db406aa819b407cf818c196d0096545045a01e67064f81e6f434066dc1fa206bd41ce5065ac19b50659d0b01961065891ac196a0658dfbdfddec7727e9ac1076801e419280a7362132e550a4112e3b716813631b4001ab0066d81b6b66e66a66d66b0149419ae071e83801c38066d403ae55010c1abf68842410640ac1b00018315368ac1 0x4032a54c10eda8380402a60c8107ebc036994c100dc657041ca7078941b2b078b41e3307ddc5e41d631e407b8c02a588810096421041d65201a301ba0708e1ea5928107a89ab01f30642950b046c052a836e32d9314ac100eba64043ad90e0100dadb94c89b881a256e3067d0006c9d5f4a068cc1ab60fd068d01e6efeda659051bc1b65074cc1bf90eda8480402a61081843952b041ab3071e81df806bf81da01b707ad8de41d6e066f81d761b3064981e680649c2e10c201ba9ed5b041a2813fa62d51b07fb544241015d0b081af9077cc1f3b5210ec001afd06bf81afa573067f02aca1ad067f81b3406de83a41b20072881ca6074a01dae0688019bb067fc1a210688c19b37a2061b9dd95841e2a06dc81eb2061b41a22065d018aa0689019e8204c41bee068954e1c86810eda95804efeda76907fb69824156e721a60b055369ca81001af356c071eddbd4e81e61071fc1eff065b81be5075f44a7f6988641065bc4a84801ab8001af107cd95a81f7d0a2066b06a01ea7074bc1cff07dac1ae907206c469078841df73ec5b006b8d7d41e73060072f419f8066e83c03c419b2060c019aa283b6996010c2e819aa77807aa1eec1824062981b419ac063e018419f5601d2c674079f01c3e4419b3066d01ee44130af0b06f400a420305bc9bc4056706f741cba0ed078901f7a07f066a42) (cond (Nat.blt j 35) 0x41b6d5e4222164071069e81afd0a18c1da106bf92981fb5073941e6b441bad252dc1de14354b9206f0aec1ae406a8c187b0778c1ef706aec60718c1abd14182e4b6a86f95b052e7b7ea1e8174da52a055fc006da41b6a5e01601fe06d069d81af906be81ce10799c1fb14a2341ba94b3431106e0adc1ae0069fc1dbf0da8648044076f0187606ad4283e07ef019aa46427fb6a464107acc1f7106ae01ab96bc001b6606d9d6f41a81a7306bd81af7072f84f41fba281ba6066a11891fd2c0bcd0b836a1d201076e436a1ce01078e81b60079901e62075e0283a1f907be0607d981bec07cb01cb6070f9298c8002548141864a92b06e1b656c1c86d95b0419fd063d8af81aad001b6006cfd6d818c1a6c06bbd1e04d8306dfd2a509c1af0072dc1e3d07e9c7d01ef33b6076ada898ea542812fa76f2ac06ad4006cf41b3e5b407e808061069a81aed06bb81cb5078cc1b390798469d1d84d07c81ef13b4077c41d6bfeda959041b64070d1298b0eda638046a0b63a962a0402a590813590e54ac1381d706b8067d5be43c01c2e23c07cf12feba95904de8f390001f7906cdd6b5a0698c1ae606b9c1cae078b01ea21a0069901e7e12d1eb07ba8eb524a0141b76077a83068a81eb4070981bbc07d801efa1a883a962a04006cd56ac1f77601a6106b904ac1a62079f1047e06dd01d62077a01ae5 (cond (Nat.blt j 36) 0x400fe062fc00fe874a53b0400fc74a853a0400fa0748400f52ee001c6a63f003ced9328ac1003c6d9324ac1003bd92a14a81003d1ab800f30648800f22b2003c5cf806b5076d806b46a501acc1db801ac848006b1078a806b0feda6390406aefed95390400e4078c400e5dc854390400e306ad000e2dc754390400e06b8002fc1e30002fbe9950e41002f01aa9002ec1e2e01a801e2f019fcf90067e37f002c5eec00b007984067bfeda329040679fed8329040677fed63290406751bb019d15b80673379019c81ea9019c559806701b7019bcfd400a966e460002a01ee40029c18b7002991f400a547b0029198c00a322600288193f002841ebf002810c4007fda5210904007d534001f14fc007b670001e929c0079069d4006f912fc006f8c183f001be2060fc006f0ec764804006d0fb764804006b0eb764804006932c001bb653d001bb50b9741804006506bb8062f57d018b803fb6541001bb54ee001bb506d94007fddfd8006ec17e0006ecc03ee6101001ff300cba7304006eb4036e58c1001fee1f5001ba80628c00a1acda4006e9819aa013062d40481aba01100a76420403ccf8007f98032e8cc1001fe400cba2304024029908410070689c01c01d9048100c0043102040249e00081f2a005075d40201f6c00707db40181f6e00507dbc0101f7000307e8c00828aa001b6e 0x100db76104283d0a5a41942a82b12e45cc2dcab418ca164411265f7196810a0f828320ed974805d2e54a811346a4482ee12588681514e5886810ed841804a8dbc0199d4ee8ac13d0004f018819790a61cb67f0a8c4007ba828e60ee06fd829a00ec079f150659e58f28ac13c1cf10a0cc2805a5907e13eec9fa6b0571300e30fa0e00a288296c0e60ec9758048ddbc5dfe5f718e811380798092a306fb801360875418043b5d5201975ca3b05d4e58ac175dc63a05d7718a81067ad8cb282c10a9415320a05d258868106cd00281e6d1848c2d828a106f9c2b9d16c0b30a4fc1fe7067d9984282706da84065a528490729c1a34065ac1beb074a41ef912106dd8007bc81be6fa65419043d01d2706ef81be9001e6a0c4802cc287e06f902ada0ea07bc01f760a927253306fa1f881bbd0a60a376f85dc62a04073972701ce0cfc07375f101cd81c7701cd5cc407342a401ccdabc073272d01cc589c0730624001cb86fa001cb8073bc0165b74da3b04016284dc63a04013fb4d963a04013db4da53a04013b065c8013c06ae4013d06cd0013c063e40139b74c53b0401357ed004d01b78004ced321ce81004c41d30004c01aae004bc1c24004b9f9c012db4c953a04012c84c953a040129064bc0128064d8012b654ba3b040071c849a12e5ce810049212e58e810048a12e54e810048212dd4e81))) (cond (Nat.blt j 40) (cond (Nat.blt j 38) 0x43a81e2c0a4a01c2b0699c1b3c3c7fc6f803aea1012a30f82383019f32a0a63d52b044ec4fc1870416520a0418720029be0a6b01fe607d801f281301200a49019fa0a7b910a1b8282a16f1852b10b1074c06ac1c280709c1b381230a2e968d03ca101c38060c84981c2d07a883d85901ba91657bf074901a3885d962a042b41841df27b69a81276135277004b419f70a7ace0a09c1d2d0fd07090ab86a0480c07c9429210a1ac2b81c2534806cd41a600edc848046a403b721014e916a068981c2f0a6e44946d09ac1d7107d841f272fc06ee21f659681185a1ebc1bbd0a4889f41c8186b061a002dd95012790feb748049d57d44bc6142b400f70749c3ae1d20106cb8282a1a3070a829b41201af12133c06fa41d64068a01f222f7a6541090458dea81b428fd2e106198186312c669c95da2b0654f68ac10aa01e981ba90f906f940074841c250f9060074fc1ba8003c028b207be028f40709029ae0fa07aa81f300a5f03f03ac18c3a058458019750b50f3401bf8103e3e98c82411320759420f507806ff01a702b406e99c85eec5a4283f06ffc2b1ebc006c1674c1c26074f81cfe0688828600ad0af0ba25b6f92ac59a001ea706013d0f00a2ec4f82c8293f0e80a3843f803698d41070805fc29c283607bd028f00f80a6a83d8197131e981d86844983b028ae0630696829bc073f01cf4 (cond (Nat.blt j 39) 0x16cf001d361f200da953041fb351d2548681001b01a41fb7006521204292000da625041f3b5ab074c47dc2a58860107cc81f360e00a2e83ec7b42a220fe1f800d9655040365894100fd96305130507400c87440589c28a45fe534076f0283007ea81f72079d818b6078c0321042010a5ac1c77632950b0400620617c1fad381f2f0b90a1dc287d0a2cc1f730a5bc1f3312f874a21b041ea006f8495c036484c11a5073b86844c86e5ad9888287f657e44b6ec85a043ed98b6a14ca410a1ec1cb666201d074907841f2660206af029f84f55f401c1605d2a419fb07e8d3d17cc06da07ca02c828ac0ef0a1c01f6c0a5a01f240c874180449f7254ca41d953209041ce61b71e906eec7dc1bbcda63109041fba0739c059307e842d94860107c882b028a60a9801f660a5881fbc0f20a1a82870073f06e41efe07c982a620aa805dc0294848133da2d521a04032a494100ca325044840329494117100a9527042e80329d5c152f0e500ed525041da41b61ac1a41a6da53209043f6a1e0100fba7405a82ebf662815eb4f80feb64806dbb2968162b4bf071fc1aa606df538038c2f7217b4ac1071e41ba6072a41ba9da86329041ba9002074dc00c29a60021a80029aa1a6141c65073a01f6c07cc86946906b8292e0fb0a1c8282e258d02d41d341b106de81d66075e01fa607fb01f6607b903f81de8 0x40329d001539a76d83b043b71d20122bc75d92b041dfa529002b82b48bc1f7b1250a3fc5882ab907efc29bb0a0d45ac1f77078a41bfa073d55f8a842a6b26312662d0a4a50c94d7b2be62c10fec7480451bc077bd4c5a8c1ded57d227539077dc6f549829d4c601a6d853a071d7a4ac16761ec001c2407aec1e730a6bc00a70a4073ac1f7007dd03f828f8139075b88ac2a6013c22a077f81f720a1c81fec07ed0690aec1eb8079c85d0af029ae072c418c18f8065064072e800a6073a81d6d22907dbcd00da967042a6e0e0081dfc07fa81fb2645c81b000a40a3075ac89da8c3b69860142723600a7617040369d94107fb01b41f6e0f80a2d81fb20a6b81f727224002a1c48143816d07ba50c01a01d2e2321ff1f923107c8428a10708c400da957042c102c03f6a541001f41f6a0f40a3b82aa807eb829aa0a0904e9a95a901d87cbaff69e81074e7f6a0ca416a612b075a0007a079072f81fe540292f0758489c03ea580107d983c028ae07ea829a6072f828f807da82aa400da6550403f698c138c0a9802c89077b82a5486011458de074907bc21f5227701bf9676079070f02871001d41d01f620ec0a2a81fa60a688589d0748c7b829e807f8018428e60aa801ffc1320a2c01eb41ba167099f59f01b87a9a801d3200036549410c0072e55899d889c28ed001fa20a5f84fbf654ca41)) (cond (Nat.blt j 41) 0x10fb8748049f003eea44107f845ac29650a0942a21079bc99071b007ef43f21d20100fc855055d01fe300fa9530403f2544116f0799c6a17841fc1e331f1003b83bc1fbc1660a49028200a7f02960079a88fc0214c9411aa4a523800c5325045ec29ae076d01eec56f0abe86ea1d2a4ac107be42d08e579c8e81d7a16b078bcb909ac688876d5ef6782372468c20a7a41f6d07a9d2d400086327048cc1abd101e2b17a0fca878055872bf6568122c006eddaa14a810a58c985bec00e507ec84f0293607fd829f2076b09a088c58c6f02ae900a5325045ec00e20e30749c1fb013a0a3e0293407fd029f0076a89981e3e0a0b82aee0abc1e7561b00ab1e4075c4aec5e472622740719802dd04812a10e50a38c29730a39428bd075c94f02865078b41c660ba741807e54c82419853209045a46a84f81e28060a12a1789d807f44f4193d86da53a0400bc0bd074841faa1340a3c81fee0a7a97406a82941d6b23623e0a0a02a4292e0aba0286417a0a3e01da427a07cf01efc070f4287a1f8222220076846bc5e42936070ce14f64ac1074d2db6a1681076a04cc443f64a521a041eb117115c86dbb69681071fc2c8b6e4002e01cfc0a08c1b8296d27207acc1fa512f0a4a45b02ae307fa429e50a0fc5d41cfd0a4dc18698f64ac11a5a53d92b0429bd0a4c45b7297a4ac1caed85a05d29486811e9 (cond (Nat.blt j 42) 0x106426d3bf00dc977049a81e70079b11887d40321d5812680a3843215060107f98039f0605cc245802b6826a07ae4286f464072a42a6b079a5952882c1074e01a47ecf8321768ac127d0074c4ec4e8e75c30d13c2418ff0085427052941d3207ab5ecc5b8286b46016b063d02a67079a50ac19b027667d066b45b45b07d000ce0759800c4e97e40147b401441ee0070a7d0020297b0070a69801d40a2d40284c01c7b00912f16000812e071b001c4b41d3a00712e1a50080a8d402cc23a00b2e800a23900a22d00907f980201fe90070a0c801828690050a3b80102ab30030ab900081d39004841d65075981de80a1b0283207fc81fee0a680a902a2e1780a5c8a0b707b0a6d891ee071f4372007e7a20aa0b8081fa00ad0a72331b10a5f1c9400ff12007590907a081f41fed1770a4d428310a8b481ed0e8076b8ac49e49fc286b0acac3981ca37201230739828fb003f83fc1d6307fb05d829340a0c02a2c1c7b039c1dad2b027e21d0a1a83d94860100fa657041dc296e1b1079e02b280aca81847f81ca070af048028fe0a6bbe98c42410a3dc1dac5760a1fc1e67072809ddd7be94c824176a853a046881e631784e377b5fd001d3d081cc1fea0a806c003e01fe516f0a5a46b028290a8941dbf27b07f842b252b9283b21d201089901c029fc1ad065c56c07d08dcde03e400f60f3076f48 0x400c216e0669800c1c01ee900306b2680020632bf002180065505b1806c485a5306306047326b079d47f828eb0c6f81ff11e81e70c87548058f05d400615418c5a9606a6c1a1d491c49a41e731fc0a3a46075ec02d50481075f029fa064c85f87bc7900641a1f4d40616c18d038594c241da3074f852af00da6330419a7da63209041d7627e074809b12a41e611f8b5c874a0428e4075d81d780018458c5910))))))

theorem ok : empty (outer blk 43 700 44 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_case1Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 43 700 44 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1708 : CC8.value h 1708 = h 6 10 12 := CC8.value_turn h 6 10 12
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2765 : CC8.value h 2765 = h 10 12 13 := CC8.value_turn h 10 12 13
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v292]
      cases h 1 2 4 <;> cases h 6 10 12 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1708]
      cases h 1 2 4 <;> cases h 6 10 12 <;> decide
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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,true)],[(3038,true)],[(291,false),(2765,false)],[(291,true)],[(292,false),(1708,false)],[(292,true)]]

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
  (cond (Nat.blt j 15) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x4250c8601004f0210c8601004e81d0c8601004e0190c8601004d8150c8601004c429084201004bc21084201004b41d084201004ac19084201004a415084201004a82cc84201004a020c84201004981cc842010049018c842010048810c8420100300fecb40400bc4403b72c0100500edba10401003b2e8410021000f60b500dcba40400f400dcba10400b100dcb920400f000dca97040000009f0403b6e081002a80372e081003a40372a1c10039c0372a141002900372dc810038c03729dc10038403729d41002fc03729cc1001fc02a61d41001f402a61cc100707800dcb640401c03f6994100500eda650400b00b300dca650400ae0b100dca630400ac00ca8660400aa00ca8640400a800ca8610403402a6194100b00a98630400a200ca7640400a000ca76104006800b876304006600a87610400647c0261d94100189d0098763040600372d481001dc03729541001c8032995c1001c003299541018008765504058021d94c100c00dcb4204006b00dca430402c0261d1c1009009874504030021d90c100000023c100dcb32040000001f040261cdc101a00ca625040000000f04021d88c1016008421204050019084810120064210040400150850101100832120403c018c848100d00632100402c014c850100900432140401c00c8408100000037c100000cf04000000bf0400002bc1 (cond (Nat.blt j 2) 0x1dca53190401f39864319040178cba92190401b9edc6219040266269dca621904022e2299876219040265dca52190401b3feda60904023e261fdca60904023c23fedca6090402241ffa987609040166cba95090402201fb9876509040234237dca6409040232235dca63090401a1edc620904022e231dca62090401f61f198762090401ef987520904022822bdca61090401f01eb9876109040227dca2109040173dc62109040220ca621090401a598621090401be0fedcb80401310fedb980401ba0edcb9804012d0fedb880401b60edcb880401290edb9880401270fedb780401b00edcb780401230edb8780401210fedb580401aa0edcb580400fd0fedb480401a60edcb480400f90edb8480400f70edb5480400f50fedb3804017e0edcb380400f10edb8380401b90ba42180401b70b942180401b50a942180401b30b842180401b10a842180401af09842180401ad0b742180401ab0a742180401a908742180401a70a642180401a508642180401a307642180401a10b5421804017f095421804017d085421804017b0754218040179065421804017a0ba32180401780b932180401760b8321804017409832180401720b732180401700a7321804016e087321804016c0a6321804016a07632180401680b53218040166085321804016406532180401620b432180401600a4321804013e 0x4036433fea9876904036233dda9876904036033bca987690402e7feda659040372feca659040370373edca65904027ccba965904036fdca8659040278cba865904036bdca7659040274cba76590402eddc976590402ebba9765904032adc87659040328cb87659040326da87659040324ba876590403222fdf9876590403202fbe9876590402fe2f9d9876590402fc2f7c9876590402a3feda64904032e331edca6490402f62f1a98764904032dedca54904032bdca7549040326329dca6549040277feda639040322325edca6390402ea2e5a9876390402e82e398765390402ffedca4390402fa2fddca64390402e22bd9876439040269feda6290402f4feca6290402f22f5fdca6290402f02f3edca6290401fccba96290401facba76290402b42afa9876290401f6cba95290402e9dca85290402e7dca75290402ac2a798765290402e3edca4290402e1dca74290401eacba742904022bedc64290402b82bbdca64290402a027b98764290402b7dca542904027798754290402b3dca83290401bccba83290402afdca73290401b8cba73290401f9edc63290402a62a9dca632904022ba98632904026c26798763290402a3dca532904026398743290401eddc6432904022198643290401ebfeda619040276279edca61904023e239a9876190401a0cba9519040270273dca6419040271)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x52c729b552c1012bf2b65928100edeeb65928100edaea3192c100ed2ea7152c100ecaeb26128100ec2eb21d28100ebaeb21928100eb2eb1d9281011f29b1d9281011ea9b255281010f661e992c1011810ee1da552c100e8aeb1d8e8100e82eb210e81010d661e98ec1010e21da94ec1010d90c61da54ec1010be1d254ec100fbe19254ec1010ae1e550e81010b9da150e810119729f58ac10118f29758ac100daee9758ac1010ff29358ac100eaf19358ac1010e10ef29b54ac100e9f19354ac1010df28f54ac100d82eb1d8a8100cfaeb1d4a8100fce61e98ac100ece61a98ac100fbe1d658ac100fb61d258ac100eb619258ac100fa61ce58ac100fb0f9e1da54ac100f961d254ac100e9619254ac100f861ce54ac100e8618e54ac100fe65690868100fde0e90868100ee61ca546c100de618a546c100ed61ce486c100dd618e486c100ec61e54868100fad4e10868100fb1520c868100db661a982c100dae18a542c100f88f97fb729a4100f8fb72a1a4100f87f729da4100effb729da4100d8ffb65da4100d87fb25da4100cffb725da4100cf7fae5da4100df3f721da4100debb721da4100de3faa1da4100ddbf6a1da4100dd0eb772a1da4100dc8ad76ea1da4100dc0dafb661da4100db8da7b261da4100db0d9f7261da4100da8d976e61da4100da0d8f2e61da4100d98d87ea61da41 0x419c2e610e010680c87438053984a62b047b02e1082010fdc8580470650630854208041802e614e0176171d0e81b9fdc7a07b71d0a4100de018d45cce0df92b01879950ca41b8ca54a042980375060452dca8498c3e4fa65d298ac126e12042607e1b43ea4c019509c11ff0b5333443f29ce013dcca982c132e7f29e810b9743805346d054320805d5298ec10b97548065d698ac108752180799484241521a60b041e03f294a0100d991000003f041bc6943f29d2010fca758047bc2948c439c000017c123c26e3223641be0fb9848043ee61601984a63b06616992c14223be743a62b05d5298ac108743080421d50e01e6543090550e982c10680fca5480402303ea2b01e200a7651047ec1e401d94dc10ca753804300ca87404052fdcae98b040437bada87a040436baca87a040526529dcafe6b0404adb97fe6b0404abe97fd6b0404a9b97fd6b0404a7c97ed6b0404a5b97ed6b0404e4b87ed6b0404e24bd987ed6b0404f64f9dcaea6b0404f4caed96a0404bc4b7987a76b0404f3dcaf65b0404eeca6ed5b0404efdcae65b0404ea4edca6dc5b0403f5ba8d95b0404e64e9ca6d95b0404ae876d95b0404e5ca7d65b0403eeba7c95b0403ecba6c95b0404a6876a95b04047f987a65b0404a2876a65b0404a047b876985b0404b7dcae64b0403bfba9d54b0404b3ca8d54b0404ae) (cond (Nat.blt j 6) 0x1380150c981854a62b0773aa568100ca850043f714e010a553c872a049b404200eb0bc12a2602ee1a432c4325a624a26c0e40a30a600ffcbb43a82ec68d1cc4a48fca84cad0849ed4b10954cd0c56943faa52010fea95805b4ae729d68134e0a4313982e550e01954a62b042e150e014750bcb5c874a06d729d28107c2630bb07a07d00fd83842c95b88c8c88ed8fe09c90a15f01d402e6110143b942a60b041cad72a12810b542080403f12eb0bc0ad17d4a30fb23100ca752043f71d601edc732904329d4a013f3521b8ca75a04fe1498032e9c410ba754804bf0eb0bd8fb09990815f150dd8ac14e74a7521760b06d321ce810b85218048ca61698ac1068561531cec100f8c2b81fc3b488c9bc494288bbce8cf948fd3c0fa53dce943a62b05d00a7545040329d081b8ca74a06e729d2813c294321d52010fdc748050982e50c201005430104190899b753a60b0530fdc84805784c753a0403b62620a10720f800a8750053dcb84abc58519e5ce98ac12a242a0730623743b62303ea5664b247e478472854a63b0419c1d6d325ce810b985480421d502010701f6985a63b043f724e01468753a62b06d31d4e811002e5cd010604330610620630640bb93ca52a0400740650680a143f9950241dc7e65b0403a636627407106212a3fa742a60b0402a1d0014e62b0448c0398e9888210e98ac1 0x13224b862c0f216b0e657a52612216a1690043203044dc4a82e614601165068853a62b06169886810b53208041aad71d0e81c74e62b04047e16913a1a82be5f62ba32a1e03aa26e3b013d42443e4a02fa4a45b24b46300b6543a62b0550e18ac11260ca7548043ac6ac2dc4993943f00210c8410f9983a62b050e1d4a810b98308042e60c601752a61b058318520a050e1486810b4310806d32a0e81b43c62b060e98828143b01d16446e13912a5b037a3681fa5200bb1782ae2fa1b012d5223e242e4702ea57b4a05f44a462056c53853253052e52cb54c63b07f9950e4112eb94c63b04dac2ead329ce814e617a0b98418044a4abc029cc94100a732306d3294e810dc984805c86982c100a532704aec3f03fb256010fec948043e255318ec100ca940043d4a0ab124752a60b05a0f30aeb9fec7a041e42bd061482814f60b94108042be5298868194c753a07f9884241c75e62b0404361210f21602763622244382b25636e6329d6810b9541804291521c86810024fc07d062010c44dd300fea6504af03ec3b05c8d883bc600654330419dffe64329041c81b05d89e802a611c107600ca84004042b2b70f60e716d0f2082981ac042a4365640f50e613426a0602f84a036c2b616c0f1b75c64b0402e9d5810ba543804be46ad1ecccc7d4aa50a4a8d4d10b54edc3183cd643a82bc2b084a3))) (cond (Nat.blt j 11) (cond (Nat.blt j 9) (cond (Nat.blt j 8) 0x4ef0656e1b11733fa52067437456a0600f916f3201f832e0f81b24ae27256216a4f4b5d743a06e35d0e810b53108055d4c61082810720750044e93751b41a522b06c1b062d3c5d403fb29c13361f23286603243f42b64a84ea3644ee5fc4fa66e1ad0fd0f00e44f73aa16811684c59941650a40f559501398dc86c46888a01a46b47c0c98fc8ad11b13a0d897cd3e19b1491a896f16e96d029884201b3c872a046a45951e0cc03a458ed5318ac1843c62b043a02d50c20195dc84a050e0842810fed9580660a986c1333b3d982a0404e75f54bb1a61771e52fb0f13671fd3e72a95fd3a95313fd4614bd5e84f967706e786882cc2d02d4eb560e00e1156c56bd6a421c842010e113b972a61b051b3c972a041dcbf8cc01d0006a692e57912dc6885cc784bdd20bc0bd4bd5eb0ec0bf62f2f33e32a53394773334e963d1c021508c10bd1370b31350dc5438044cd5329ca810e20710b54318050e1c8681012cccb52c45f05b4dfc19144b75e51bb2f1303982e45d0e1360e20fec758056f42d52f17a8399498fc8cf07c85dc2a02a42a8e881fc6997c8ef08d14904f4cd91c13898d94b2d72a5281b5c974a042e02e4bd04a85c84bc372616012bf518420a04c902e54c6010b95108041a4032a540195c743a0656988681241c004a63321711621e864916d07517c5e83b237422a4fa1334664a8 0x4b1f9d65210907d94842411f91b798da52a049afb6bd96c1ebfdc9a043fae0e0123eb8eda7a07fb588241a73d62b049cc3c0020f0fb9838043ae60e011ec1eb232b9edc7a07f5884241c75d62b040094f0008ebc01d4d00194dc0154f001158400d5900095ac008d90053f53b52b5296bb6af3a54e94354233b55bd47d1f41e51e866b2332f72b526b3695bb0f81ff5189d7cd7b579c2f42f87ac3808e47a438838c39039839c7887806fcb0f21500f7242e5d4e01b4d753a055d75e62b04041495394ffc7c0784ac56dd4edadc8bcd9578c2f06d4010c81015263a05e81e60bc67c3600b44300043100049831a60b042a82b40317fd485384fec7b06f4ab56cd4ddacc8acd856fc2e02e82f979478d98d0b45b85c0d9c2f548cdf4026150011700eb1721745ba014d5ac4a5bd4ff0ee1f51ea1bb1be5e90b422f0ba4bf3f92ab5b122933f0b61af52137b5e31e10b767733b0af5316a55b34730b33ab26142b2ef43153a621a060e98868108753180429c291060c82810b541080551d88681548621a041f85a05b05a8214c8201003947b13d87846c98e1088f909e95a868c880cd8df12d93e0dc94a19f11395d95c86e41a01a44805ec6dc484cf0029d08c11711b9176069431087431804698c9ae7fb5e811b5d398ac10bb43a621a06d7290e8198ca43a04507a1804f036a4ee1b91aa) (cond (Nat.blt j 10) 0x402610c0127e4b532146507c07a43907267d168519dcba518c1cc1c10ffb7ea528100a7525050f69ca8153da72a055369ca8106600ed434043b50c60100ed530043b550e010095430050c6582c10e5310807b7ea5681953a61b0400a66a60f2b3c982a043cc00a20a507e0a61ba22d136138160497a9dec1958d84e4df0df92a9991491bc9080ae07d03b8600853120438c7fed7260e81b5d983a047ed0947e44c05e419466a906916806a264f29ca816ca2c1c4c002801f81e42844c44cc4ecd3773796ed3fb2b377e308b87e402a14c41538721a044944b14d46943b2a16016a46640edc8580418c589800dc9810418e6369ca8198ca72a053ca7ed6b043b6a1601067a83d62b04006e0730750761261290a212813000a83250555bf06823c4732bf2a753f1b93e0e9d4a81206ed9e98e86d4f83a521a046d8fd459c02e1d501b8da75a0543b729d789eee3b696817e94f58ac133394ca53a04006c06d06a27f3f93fb4a74894063ef0da75480471ac632001ac9f4fde529d4e810da7538045feda76904006406722e4652b13f32341e310fa6d3260e8162c0fd0f71ad0fc0eda948043e53c40063701901848ad188ab82e1d520100b9834057c9500b9832051957fd2fcbd57ed0e578c7dcfbdaac03b725010edc938043b7252010ed983804032a508112c1a3662622821a60b042e608601 0x42fc4cd2984d03c018c3883c49f0cb83c89f8d0623c184e0bb1e3564003edde448048d49db8568c6d40218c0812e97a05a000a96330402590c010065437040194c1c17e50613b21b1543c42f93f0da14e123d30b8753804900da623057c96e94b94a8019480414c1d8842014c21d482011b05390b41b847b0e50e63230e700ed625069cf486c1fed21090400ed0f22bc4f333f7bc6062801d50dc1087541805d2e60e8100b75400571c691a95cf51ac8e1adc6a43e01b000ec0ef0f00e80ed2b74ee33a10991db92691f11f87b02d42b05a802a151410b257b4fd67326747160f2330aa1b46b50852108045fc68800e90ed47947b0a3082a459c2853ed9c44d4e0039002610dc17b2393bdaa55a4dfc5f8021cc48117c4e266c5363765244052315e05a8317620a046437621a04150c42011489c984623f0038c2f85e59e85e12f99a14c8dc93a9a91591cc9181481ae1ab152e60e8117d0ec0eb0f40605bb5a3537620a043d00214c0810087540048f08e800b90e00e10be1742a84bf32b46d46f0a607d0a44ef4633b722507c1386a71781721761ac002f02fc2f42e1cf802a580c13fd25ca538d9f54f4dcd9e48d0025d0c013b42a54bc32872a43846c56e437610a0610e982c1943a60b056dc7c42801f90f41d9a845b14106804c84c550e182c106e2321a51fe438520a0400b40b70b50b8)) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x11692245ab57529cbd55ef6e342522000b8734042e1cc6011ff0b831080599029807e77f5775000007f04029d94c1feba959053f0ec83b2a1e0101580fd1ba96d0013f1617b153f6e95b33f36e32fc49cc44e849cde53cdecc4d1dbfaff6a6814b67b64be00b974404bfc3b6a12016b23302ea2eb0eb843804bb2e325d2812ac7384ae4a81370ec9438044b725358ac1004dc4ed3acd7a95376e15ab3eb6bb2f443729ca44c87c9ead2e4dc4ca87b0bb002e61481449b09b5b889d0b90b94b9dac11e002e1d1011bb953a62b05bf2d72a0e810b84694bd0c3fae16014aa1262f44a032626c004e44d6e3b69281362127420a43d62b045c0013613312e0f56e61291e96ea0f653a6f45b47a24b04e262000943270535fb5f90eda938043c03b6a5601390a49e8029881017387246f8954a63b047a43b12cc3f43f8a0eda758064e9d4a812700bd0c02e615012a62232a4103004b44a94c5bad6acbd14acddca9c9c5bbc9c02f02f8cdc3f0fc42fc7c0012c7784a633e0af0b50b40b60fb004a848d2b43ba5329ca811feda7210904a847fc012812552c6e65a63bc6e22ef5263722e40e63320f6fed6549043d83dcda4798077c0fe1261234b2117a83897b14a9b916986e052ed7a45a41872093ba1b975fb41a401d0c5c10f80e54fd6a75713b152336f53f297ed78cb7505d882812dd31e1bb060 0x4800a8734042e42e91c21ea592816f3663642950b054a8c5d082817fd0b8621950b060e54868122f4d3bc0062b87f0886e3b71281cb8432904f9179818018b8066000004f05eac3b6a6201060d58672061e19820e994a8143b0ac4ab77f66900a8643042c50db7150ca4147976b061ce1b2a1681062b99a802a150c10a6516be0ea58a8100a98320418302c1ac1b003658941141b2a0f54ac187a943a043b6a1e01007cbfb54864106d06e0652108043ec1d41a4036484c10b731080548801e81ed5d867fb65424100dc941053cd9832950b042dcc820162df250e81619692d819401e1061cc78879d7b5eac1f0025d94c157c5ac628061f9ffc9d40210c8c17e5777008532305cd88dc1d402e1cd8100a85340402e1d18100a865104ff81b59880218c8c100b76340402e18d01b76c95b06e1bb56c1dc9542907fb550a41467477b86d54b050a9ce9ca0bfed942907fb654a41fed965906e3650e81b8d964a0590e54ac1086430806df190e81439520a051f4c006a2e3b65a81b8ed94a045943d52b0725354ac1b8c943a0401a81a372a00fed5305897f548424100ed52507fb5482410af24298c420108431080658f486c1436521a06df258e810a964380772590a41005dd0c5482c1316520a041d90c6010a96318076590ca41dc9632906df259281000190c8417316f5433421d954329040) (cond (Nat.blt j 14) 0x54e3fb219641014b187fe00aac193d2ac47577f527060bc025909411650eb666133432650b059d5f9d5f56b45cc02e19101b84d52b0429c18215295210eba878042ea1ce0113f5ab0feb8780438828adf2a0e8100a88183200d5425051b858261294ac198a754a040359504100d654505ffdfd53941e8fb40843962b04cc824684eb67f00192c2a04640ba9848042e99c59bd8d53fc3b66120143a962a05fa43a43b690e01a4d962a040064989e49c49d09c89e09e8182400543210614e58ac100edc5404037148c100976230558401d948010076527055b4035d48c100c752304035948c143498a765a042a1d5201008753606e75d5281b8c754a0403b595017346fa3ae5e47bc2f93f32fa3f1135008743004fbcedc2e50c6011ac2fe764fed610904ea0bec18652b11fcb3ca82a047fea0b586c1122009917d3fb5d96410f900eda75040369d881008e88f89818983c9a883d54b1ec8bbdad9906c83a762a0418e0ea54a8100ba876057e57b5ca5bbc3e8025d44c100a98400610ea4ac1842950b042e10c2010b8431804a501835060becf29ca81874a62b042e1d0e01420437510a050dc842810eda74807fb544241a72d51b0404fa73a621a048e45983b69ce010bf0ba7438069d354ac1180223062d48a4fb418e106f66b2ded4c0618018cd4670b84b77ab0be0645bf497bd30ed 0x100c91fa0bb5394bbcbb80065dcc8cbecbf4bfc83e3061e54d4af0196b7235b7062f41975062fffb58ca4100dc63305cbdf951e431ec3b13b0062cd8f418f3b8ca73a04ef12e0cbccb802f72fb2ff2fe4771f2110cd2994c4ae0196b67972d5f56a77ab7e3063a51b42e1294eb0dd90d50b418a342e95ca84a049d43b72560127067f26c2763e200bf0becbe0bd8bd0196672a1b5061e12c54b8ad419646ac5664e36f06fc7e04e64a5063a0186e4664e83304a03314b60d9743807fb690a41664066d8b4e92418a24e54a70eb9858043b6616016322ec0f1d358ac13a060cd418a93363a73aa00bd8bc8bb819b2724065a3fb5886412e432d32e98da43a04cc8e9cc618828100bb018643654bf00b8544050b802ea2f02ef6fe37c24032950014a22ba0edc548040372944100bac19762e72e42e6009862304de118c1c96dcddc1875065561061a41d41d803b6950100da523041a11c0d4b0064cc688190189b9d1ffd950ca410619019b7060e82e14cadd314ac147c1ab47a4b34a62b54fb4a10eb743804019484c117f0eb821806e7b69e8137300b8324043fae6201b8c743a07aff71e81c74d52b040065a4af54cc183b396ed2845c819750f86ad67306106234182f84a962a042ea10e010ca84380418fac84d52b043b210e0156a061996a07124baed98a072bb662810eba438043fb28e01)))) (cond (Nat.blt j 23) (cond (Nat.blt j 19) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x17c5d019a80fd0ff761060fc1a290f00f50e30f60e01bd4169c3b29ce0173a962a04197108732080469801884041061be1ea58e81b7c843a047b77258424117822200986130419a77210ba86180402a191810b1062ec3fae9e01b84c62b042b488c783aff6628100fd955040067b8d885914987dc5f5be07068cc2cc79401950c817a300652120418ec067d9ec8e1700750019e9067accf0cfd48c7d05e9bd44068c02c1d9419231465f7161063ac75ed72f341d419e724a066e42ea18a01063d818b8065f98f98e9c8928178019240e20e30aa0ad0a81aa0019e933a33d5211f21786f30a96218041a2d0ad76206480025949c10095325057c84f018e600954250579dca5dec19f11d6947bc800a865304598029d8d0100a76440402ea1901065cc18ed062bdbe58d58c51dd6dc18fb43a652a042e428028c1f868003336e3153dc4d5bfd5fc7a42e995201edaf98b054ac02e9d9010019bb066e4cbcc9dafdc8dcbdcf5fcc1942ed5855e4ba144b6463353e92a51cc18b700854320421f9063e11f0efd1b89d8b8cfe4032532732c32d063bc02e61081061b83ae61201739065d5cad6fc18e54a053d2e4065cdbfc18a94f24e16bb575065f4eec1a22064ac18bd2f2b8d973a0402e14d016734660ac4f64a5336b8c753a0454e74e600a752305393fb694a412fa98da53a04beccc11 0x12a1064dd99419774f3065ec9f019b7065ad5e1ea419335677af5fb067ec182930ce949d4a54ac5062d401884141525460527065882a13b55f4aa50066e1c81bf15b4856e73256f37c379061d9c897915c43b72120184ca52a040068e4e941a2355ec4196b060ac197f07b20cd948d49549c196f065e55dd1b4021504812696600659818260a20a15737aa5f673a13884a621a04eecac018a17bd3694ea10de4b066ccdddeedcb403b2a5010ec98480403a03a87ac065981826065d15c81f81f55bc52aa066b98f019627a65f2734fda73290492623b41ca5b12cac0ac4ac80068c81a3037e3a639ea81964060918e81960467060801d1cc89d01978276065c95c12e802e5500107b46507a56c006432204a9819aa7a25ee067c02e84c0036a1d416fb373da73209049e88f43fae12011c6061dd061882813af3b13b04f833e4bf4fa5aa06588aa769d4ca412aa3ac2a9531620b0421cc420100dd047a0064e9fe8196856643c4b00659899c1a9ca0ce10b11acea91a8037b061fc29d9c56942e1c8601001a2537637906753d22e1b477f76972f7c193d781801a7221b7377351c196706594193f63374a963a0612a58e814361670eba748048ce9f658e8173d1e10ba8748042f80067fcdccdb819fd36d53755cbdcc575b12281ae729601a640e41f6069981827069b00258c9417b44c2a588201) (cond (Nat.blt j 18) 0x1508061fc7431620b051b10ac2150c601a974329056fee17192c146e0fb2ba5f93bf0ec985805dd00069f4fb0fa530797e9065cc183d77f3a62990e81061e13c018e6839620a043ae0c2010608018ac068e25d6992c17f1066ac186b6a117907110312d2b45f585b973a04fb52400069dcf8cf941cdfbc19a9061a59fc1bdce588681b8c973a045d4b5293233227e1065ac18352a20659440f15b4563065c4f343add4e010e112adc754290405ee3b25a0dc974290403bc7f63a43b73b1067b0ec1fd1d99b0ec9838040069b81a6c101a89ec3e05b89c86bd6b818b8062803c0becbf000c1a56a1efd8adef588d6c35950ca4100ef019d699edc19615757bd6290679419a53d1f827ff62157e3a7001a6a069a0ed8e0ac06676a2ac7e2065f0183c066c0ab819aa5a84f2691f819a837a0f416a3741418b4061f1f537621a052acfb2529cc6813ed2f45340853108054d4006206690a942a1d98aa1ef81978060e019ac2aa5a15caf019e046a0d4d04065f14c9882c129e00ec0aad4c12b5bd003b43af7c19a12a24670628419bd0a57633737bb065d418350668d6853ac192594a752a053dcdb02ac197c06880600a9733054b179d1d1bec4551d54bcaa4197794a521a054c9d82c14a13e100ea82a019ba37e6fe7342803a93ae3ab3b065ed4196f060bc197d57b0a70a60649c1fdcf49fc19a3 0x15e11b93a2da752090404311260e07e43f407a095fc1e0bc51b47c589168c006b850d10c42fd7f818356a15989801950d413f4076078060e819f4062d1ba84905b0192c063d0186808621080550d886c1191842dc250c42014ea0b72b24f206a1b323426f0cbf8b9a0e588681010ad0c41a42802c4ffee0fb4ac133a33b001abb42a4284274290b72e85f6060b59e4e33d06495505882c1087410804183f063acdb16941bc19b71b51b63eb06acc1831067ac18ab6e10679c1a770fb1b9975a63b041c32dd4ca410ad5e80710eb7548047e8fe32e5cca4116736174a631a045a03fa125cc681eb7fd6b045a03ae10601fd63109071d758ec11b9001aae3f94223fa0640aa7fa06690186e0f07ae00eda9405ebc1a6b1ad555855a43b65d60100db97705e206b75d64b0463ec1018f4062f018306cf4110c4f0ffc18822e12e506898fa8182e7a00753407f5065fc18690608419bb061ed7a15dc906320006aa0fd0fd9e1a853c0a47f4065f818680608019ba061e84f049179d5d819a4207062060543d44f9600fecfcc28dfcc197d13fb590a41a75d64b05585b06194ac819750698c39d6b97997956cc19a11375e4121001aa43f0686914e158170a07f0065e818642b1065d01a62622096b57957916c819a06205e3120001aa33f13f33ef6468d4dc1fdfbc19790618cac1e941a61063b41829)) (cond (Nat.blt j 21) (cond (Nat.blt j 20) 0x590bb121061f41a37063ddcb41a33167060950d5aad9806bc89425265b90665f15b81f55f3063ccc5ad5394682320fa42f5670bd0be0bf3b1001b2447147447047844599836906af02e8480187c068d818f672c068c81870067e818e463f061d9b881ae47f26aa2246674a820ec771d0ca414ed3b109543180428ae571d2c15a7660063b53e82065ad1913f0ff4fe0006c801afe1620fc06080d886a8880eb14618828195a731a053c4006bf41afb471469283e41869067cc18bd13f7fd33e33f6a31a71fd26795a743a06629d0e81ba7ed6b050b54850f402e54c0117b4ab0b93108054e18868193a741a057dcd9d8d421504201001af406bc91851891811a11904d883390aa0f0061b01a2606399bf01860067a818b432106791fd0cd85f87d018b0062b8029d5101fda742904cda74329042e9d4e015715a15a423147957462f16c2ff32b66e36d170433402a0dbd38a56990e8106e0e74a136db5ca73a04043b43c4390a30e9628060fdaacbe819bd06ab41818c0ffc5e81ae72d3b4a38800a8747058b179979d7a41a36066c819621f65f3b74c62b059cc5e8417f0699da1a1ec7f65b050cc3b1d0e01167010f03901aa62f5066e065f107e0d8a17d988c183a6a66d8ac5244a85e99929d358ac1167010cd0d10c8388bcd93795b2115f84a1f98fd81f16841e96956908a96a019ac5e3 0x4dec8001b6406d892c12e12d869858018644740fa4419765ff06c881e0b06c901832371065a019a21ee2645655f86302346755fc63f5ec1ae2370087432058f49c1895afcfecdd15b49c57e01ab5521272273001b624b64ae3c4f81b20076243e098878825f62326731ac6be001b614b54ad38785b8468c4f418614710f7065cd7f01b802a5d041062b01a3606480e88980667f3773a71bc0fe985805785aed788dbd9b41aaf621437620a0529cdd01b226b456236d00e9744041a63378b8e943a0404af4a94a74ab206ec196d13706be41bc02a5d4c1675062b1be05f0183a37c6e0068d86856f96f58d50f57ad6f18ddae002e5d50106a8cd9dad419af4a298a543a047b13cb29ff5ac1063ec3ad50e01ebfca5a04006cd12801841a03a84c018a0068a818f400ba983048cc33c03aea50147917c1ae608899c4efd7982c8006cc41b2f06bed1f91f44b59b018a36ef061f41a2763b1e1664785cc194dd81ae933e068841831372373065bc6ec8c4ea91ec6bd49e4e988681141c4ef50e18868167256e71d0e816295355d8ac6c1384d91509d82c1068a4006cb01af647947747816e128060b10f0388e9579c18780688818ec062901a3e063f8ce4196a22c4b5239432760b05d0f58ac15b2b9c754a0599d6f40210c4811c2a14bee575d2c166652b4fa520518320a04006c941b23471479) (cond (Nat.blt j 22) 0x1065881b74201928066d019ec6bd063d1d8019302364e91ec12711b801ae2065f8323809b943e97d84e84bc0293c01ae106dcc7066cc19eb6bc063cdcfc192f6350e20ec3740eb1785220094ec4ee1418f806ac819721ea6be3b206b81aec18f24e798a653a059ad9b41ab506dc45066c419e973d064b436330e02a9372dc75329045d53fc0193a53ac03ae610106db802a588c106ee41929066b4fd819ef4e2983a21b043ae0c601063941a6f064e43f99941a750678dad018eb7376bc0f11271311e6013913a13986e85d018e46fe069b819380ac3bd06cc029419419aa5d54d9d41ae2068f98d818327ae208b03ae606014be1f398a721a055e9ad771c84241069ec1a71b54c72b06e3150e81788ebfdc5a0404bf1b316d061c52841f927819a3319b81a373a46f762f060ac18bd0699c1931081a6d6b0281aed4b1060c418670f40138d2f52f05b019ae37d06981aac18e272e35acc01d509c17019a1299b01ab9624386c4186f3b03b10635f25f1b9edc5a06e7b69681c54d62b0695358ac1b9c543a0578137a457193a521a053f01c804b44b654590197a0d9941ab212d068b818b4068f877a60750fe064a06a818683aa06699a9c3a8df8ebd584e8c1b95b0e95e069b818ce9ae3290e8153a7a37e7001b664b20c6a058818664760fc4c19786213732666615ee00984360431ac627 0x4ff41aff3f07e106b9c193f6f707706fad985198b9968d19cfe16a2d7261281a9831090518c5e818ad3bb0ba3f222f0668d3e65729d2810e601e521064b41ae70669c1ba76c19e70658cb099a54e41af517e6f35e901489481d528521062d01ba66819364e4067f81962064b01ae606699a81a88416e4607bc06b882e14c60109990197f16c6ee06495dc54d01ae93f806dad64350ab0fa5f501b5264fe06dc0192a06b9019a46ed06491dc025330fb21167e6a006ba01ba46019341a86e22646e3001b7b525693f5489bb01ba35c19e31c3c83c0192906b8c19a367d67f06b9c1bef064fd0b01a250648ddbe5a994a81067e8019480c142b7b7064c4193500da96104036588c106dac5946910943bd6e0694e80fb12de5ce886c16ea4c1960677069d87d45bcecd6fc6803c13b96bc5e40513fd3e13e53dca67706a9c18ab06df51064b4fb018f706a84196b066f419f56e6063f5da4ee01a7b064e41b696ee62f13352f547620a042d8fec7138185893fee71d4e8123bda7542906629d4e816385ae06584c61502810b10af00e4f1063f41ab7065dd9cc18f1069ec196506ddcb067bd1d43f56b04a80353c13ddafc18f67626284a706d8818f0069e819646e712c0d9c01b762819b6067b818a6064cae3b71e814eb1344f812813b0fb00b4ee4f1063e81ab4065d19b99c01ab8063b81a78))) (cond (Nat.blt j 27) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x101256300dba91040441af60117b701038192a00f561064b4038193200d064d4030193600b065a402819a4009068bc0201bec0097655040181bea37900506fcc0101bf40033f000333c0026fd001b54e14c14d01bb606e881972064f0193006390fc41a81af606ae81a2e067d8196a0659819b606691099fb01af2411ddc8d5a1b94fed0ac980962d17c4285b60f61c9d8516347056d5ae3ea0b97318065d298ec15b1524dc9732904ff1484006953452c530064b01ab606680c6ff23c06ec819819620c9c818e0422064e01af2066c819f2065b8fb51cd59109d8a5091fa1b8451783f706ff90ec1a34065981ab006df91b86e15c91b55b5c973a04c81bb54845bcfe93fc006ea019d4a94b94c8192a06ad0197e29bf50941bb0064067c0196c064d81af0066c1f99afc31765b0062f819604203eb47156262742223a3f543945206ab8246c1b657046b0e3065e03b43c4fb50f0fe50f50ecbfdcf0052906653152b0c18bd06ebc18c193f3ff064a41ab3065f496fc424067bc196b064d41aef066bdf95af8021d4c011745ae0ee06899bdc192e77a5b50c45af3e946f56062542006c881aea13b4685652fa0bf0ec066a19e8052f06452752b52e0649c1ab1065ec76fa42206eb41841a25065a5bd8192d7795b400875120545d882815ac062e4193b3fb064c41aeb066ac19eb3e646c53d622 0x1073a11dc1827068950d325754ac1c95d92b0403254941060b82a550e01dc9210904fc8d063e818f8843921b041c213f600b743406df218e81dc8642904e065e8cd52baed96a04fb805b90a606e075072bc1b60065061b108d0940070cc1f56e02941991cdfec1cbe0614040d0882dd90e01063068a81cad001c310a307407b07206b431650b04190ddcebc02a5cc814200619c1b3b06894300a8732045061d9843e001fc1f41c5ffe1e990e8106a891a1cc6542c1001c2a07c0795b45af062e82a190e01065b419ff0ba643805c36f0eda71805a46732700a871204c9418b8063a2e9bb56c106d94efd080187d001c240760670680755a90708838c1b4189e5ae07344dec1b7c061981b6c60dacdf802a5d081071ad64637eb06543180402550d41060e50cc18670b7431806df255281b7c864a0474343a200dc9610725b54ac142b1908e10e54ac17bb0a84318050f002a19101064ec00685a2481a818419cfc50b019be3eddc9520905ec5fa50a10e41be1064e77218ca410a8631804006fd0199220cecdb889c18381803cd578065709937254ca41d95210904f808f02dd88601001bef2d30617c0369d90142e070b019fc00da76604cd0d9c02a1d0810b8741805ef4182b069841b33631950b0419f216d0036c193300c06aa80395c03b72620100d06ccc04850678004c28819a3) (cond (Nat.blt j 26) 0x41d384b60a4310805bb5ef10e9d8a81b43c92b053c419f200dc9230419fb2befed921904afcdf000729c3e42ecfb90841d4b0c2070dd4e1ff41aef001ca60e90ea0f81650f6630074281d0c42010043102042e0facff82882dd390186c0b2063a1d2a54e810b80eb8748042e13c1ec41af8069a019f600eba8405d25486810b841080509aea7b56c127e438063d00070dc1c7d0ef0e00ee0e1622071ec4f189c3982dc2ec3a83b038d8843902c4f90fdc1ec1ce53fc0b04bd061841865072ed706a069d41d264b5501aa506afcb9d2a01ae9743a52b04fccb06ff81b7e0acdc52109042851d0192f4b13ff07fdc96209041ff25b64ac106c46f43247e060e725bf56c14ba066e82ea18e010a8620804daae1b14ac12ba0eb864807aff26281002b17f02e03841cb006af8183a874a52b0418ff46600d952304842a0618018300eba638052c4d8c19b10ba864804012c5f7d96210904fcc1f10ad1943b659201002b97bc2cc2902f04a42e9706988c64f850e432b5dc952190418f706006fac183b3f006afc0070881c680ab0a60ba0b80ac0b75f2475581f0ebcf881981cb03e7681ed2a0036e9cc1501a3d4f81818f7782e190e01060e002a1cdc1681abb0eb8738051fd280fa50d1ce5486813e03fd0028c2c97b02d179c2c42ac1f02801a3a450c50cc01d90d010763108041a366401d90c81 0x1b8c643a053c41c334b2066951e91e14bcfcd1c01a656c0162164130136469066801c6a06ba02a548601066cc1b670ba8718041a62474613a5925486814740e483a641a054a54a94ad1d0013167713d13667213f12e1270670ba06b950ec5630194b51901d37201ae306acc3f418bf3383ed0fe4bc4be0f70b20b30b4066ac2e9cc6010c2990c6010aa4fb004f04ac4e99bc4cc4904a01ab00640b706b882e9d9201a76d95b0430f83330f94b74b90ae0f2468071814813cc1afc0640e90eb4f70f1a7d964a04066e67012066b13866a13512a13712c060072d02cc1abe3fe071d81c74071b81c6807190b06bb9840943d065d12ec1fbf65486414b4b86c95b043add8a010b2a4b762a0403ae1d0106bd4ca01c03fae92013393b400ba8660400fc127666072f04b84899a04a44c05f41c6641142556f06c9802994801441b213f50752108041c68071b02a41ab200a9646041aeb694a44068bc1a2d062b61ce94ac1683b6a0e01069fdc4f4473424001cb61276600fe12a241c6806ba121fe07180a2cffc1ca6c76d95b055a11bcbb81c7f067ec1a250638da9823ab2ec3ad067fcd0198048c1c6406b8801d90c0107197fb6546414aa065c190e546c1065b418b543a862a050ac3290c201005bd8e01cae6370ea12263a0f6071801ae0287d81c38b3c762a040371d8413f553f06bd8025884c1)) (cond (Nat.blt j 29) (cond (Nat.blt j 28) 0x469c691af85ec689afc1d331f41790700af12206cb41b41b858c1977071f419e93019792c1a79baedc8a050a05814a803b655414f21374ba5f60a862180419fc0c1ca27730074323057cc19e356d01addaead3258e81b4c863a058e548681c86d52b05398016f0aa3600ab160068c4016e17217c6af1681641e96ae1700650a40f706c801ca24a1562075d01b3200a653004c073843b294e01075889061069c003ae9d010eba71804dacfac5066d84b0306ce13fd4f12a84ad094484192c067a01c240ac52bb84c52b04db55b4db001731680fc0bf069a3fae196414220e00f8005985d058c5c84f03bc1c7a53a06ca850b40d58818f24f3069a83ae9ce01072dd1e01d6b701af706b9d812b5c39c3814c401691720c1c786c1e81cee0ed06be029d90e01141d4da82ccfd41a4192f004dc59058c5c1aa05b41c76641e01cec0eb06bd8900dba8104fc4ddc74f20639d60670ba76280429d88601071064aeebb61e8106ea90a41bf0fed86590693618a81004ec5984f4591a8423eb4ed068ed1b81c6f0710e40669419a706fec3bd14f0005945a04e99ec4d04c06d5a8038c1c6e52e46d07006bb9190e5366392819a4066a81bf80a0068e14d0fdc5093bd4b11e83ed4e12c018b6004cd9e99e59fc6d04e459c38819a506f06bb518cd638394d5006bacb5220ee0b00f14af065b659354ac14ef 0x124c00c7653041de106dfd5d01975137581c2106ffc1b39066e42dd8c2010b76408041cfd5bc3dda950e812801bb5879c41b10bd139074beebf66281065c01ba80fba6380401e751300a6524042994860176a1ac001d731bf1e41e1401da900cb761043ae9da011419a90eb76480460b90b80a6520804efbf6548241006bc6d86c81b2b066b41cef5665ae0658c29d50e01006ac80ec76480419a40668803b25d010eba648042c419600748bfb254a410021e0065800086f41b33005067e00101bb500306fb00081dbf006b06c46e9bbc4d41b600a37c4a8c06ac002ea1c41063b4706d074c4e941dec3b206ad41bef20eec1ca9085dc3ec19f9072dc1833006e06c040a10e0074d02c0192e06788869942810eba2180401a717c1a82221ac1a51a91b56ea6ed1b207e1c1aab0693ae98521090429d8820137f06fa41de600763150539c1bf04ae0643ba0ba074b84b41b384344ff064a82a81926067b4c763a04196f067072bc1c3543a852a0419d1b401ad6e71af1a3501e02dc4a81b3507507616b066853081b23532064bd0c4dd001a01ae1ac1fb17a6e36e64c1dc2d84a41b3407407516a0668125aa172065f81ca467f06a881b320a247420dcc1aae064b968c1bb20bf4ac4e35ff4b0370162632950b041cab7a4142f505cc8281417520a069cf54ac153f01b84cde12548681066b13c00) (cond (Nat.blt j 30) 0x402dd90810b764180419b60feb648058dc3fb29e0106cdbb3f662811a6b6ec85a0592148681dc85329041bb80ba853804023f20b7734428d023722822c097e41ba4073e90e189989c1c2206ff86847bc5a81df41f01f71f81a45fd0029828901ce06e8c01d909811fc075f01d7a070801bf417b006076cc0188ac1be400607c4e900522c53600407a3fe00507957e0060788c0188a8f4b80052294f000422100eda950400c18c0081d1da56d001f876322f22d226076f81d01cdd9c922322023076876522700dc9530419a7066956b00299510143542f0600612802e9d9810738c036a19017a8281d20baedc7a043801bb143307806f9448fb63e56c107a067a01d28072b90be93614a814e6001bc8807fc7f81b41b08901ac8a0b065f9da994a8100a650405879900a6534041dbf00a620005e801c36f952109041cf7076843ae88201068b81bbc0fa0ec76380419e9ec7f95b043fae8e01074fc07c7f87b47a01847981947d5ccc1d645ee075d81afa4ab3159c757d1bb1b61710679019ee173007632604406db41baf0ad0a76318056d56edfac29cc4201061d41a67007ddcc87b9b747a4788791c72d1f10c6dc19ea073c15e419e0072d05b86c929c85632d5f52d41d605ea075c81aec074f8ef42882a04991b41d20081bbc5b31ab1241b35b91b401c06df42f45996dc01e772b1f8 0x4010307600ba854040101b818e3005071277da854290400c9d979854329040081d55669001a8a8c3a8a81ed43a41ac9c83989e83949ac1c01bc1c95069070f41c390ba7638041b76101e7c074e87ac1945b6e1b24ac11be6202395ea1f51f60a906bb4329cc601009b81c09fdec899c3881a8f06b1a610c4241313f08d802a190415fa070841a3f3365508241316420a04027a7ad0e12690bd0bc2710652621e9117deddb24ac15f81bf86a954a057846c07b41ae6009202e81a1c23f74189ea47d17c81bfd068f57881da963e06b8c8d418b11ec738521a0402ea1581b85c92b0400c9a9923b2627a6273631632069a42dd8c6015f15ef009c03081887f98c58e01a37002075e0058999723706006826d7a226f7a7782c09b098c8e53681bb313506d8d10b6521804f075d01a60fd95329048a803654cc1ebafd9b057a3fb54ca41)))))

theorem ok : empty (outer blk 31 700 32 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_case2Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 31 700 32 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1708 : CC8.value h 1708 = h 6 10 12 := CC8.value_turn h 6 10 12
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2765 : CC8.value h 2765 = h 10 12 13 := CC8.value_turn h 10 12 13
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v292, v1708]
      cases h 1 2 4 <;> cases h 6 10 12 <;> decide
    · revert c5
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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,true)],[(3038,true)],[(291,false),(2765,false)],[(291,true)],[(292,false),(1708,false)],[(292,false)]]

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
  (cond (Nat.blt j 25) (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x1004f403729dc1004ec03729d41002ac03661d41002a403261c410029c02e61c410029402a61d410028c02a61cc10028402a61c41001c00372d881004ac03729941004a4037298c100f00a98650403402a618c100d00a976104007600d876104007400c876104007200b876304007000a876304006e06b009876504006c0690098763040600372d481001940261d5c10018c0261d54100190021d954100188021d94c1003ac03729141003a4037290c101900987470405c0261d141018008764504058021d90c100000023c100dcb320400bc00dca33040300261cd4100d00876370402c021d8d4100900876330400b200dca23040000001f040261c8c100000003c1008762704007f00c432504007d00a432504007b00943250400790084325040077007432504007500743230400730064325040071006432304006f005432504006f00a431504006d009431504006b0084315040069005431504006c00a421504006a00a421304006800a421104006600942130400640094211040062008421304006000842110407801d084c101c00742110406801908541018006421304058019084410140054213040480150844101500832120404c020c840101100732120403c018c840100d20010c848100b18010c8401004004210504000000df04010840c1004003210204000000bf0400002bc1 (cond (Nat.blt j 2) 0x1009ce99084241009c659084241009bfd5084241009b755084241009af15084241009a6550842410099d95084241006b03fb72e01003fc3fb6e601006a03b72e601003ec3fb6e201006903b72e201003dc3b6e620100680372e6201003cc3fb6de01005f03b72de01003bc3b6e1e01003b43fb6da01005d83b72da01003a43b6dda010039c3fb6d601005c03b72d601005b8372e1601003843b6dd601002fc3b6d9601002f43fb6ce01005983b72ce01002e43b6e0e0100588372e0e01002d43b6dce01002cc3b6d4e01002c43b6d0a01007e03ecc8601007d83acc8601007d02e8c8601007c82e4c8601007c0360c8601007b82e0c8601007b02dcc8601007a829cc8601007a025cc86010079821cc8601007902d8c860100788218c8601007801d8c8601006f82d4c8601006f0254c8601006e8214c8601006e01d4c8601006d8194c8601006d02cc84201006c828c84201006c024c84201006b820c84201006b01cc84201006a818c84201006a014c8420101d00fedb40400c03fb2d0100391900edcb004017f00edca504017d00edca3040084005e82f40372e901005e00372e841002e40372e581002dc0372e501002d40372e481005c00372a5c1005b80372a54100400edb86040000009f0403b6e081002a80372e081005940372a1c10058c0372a141005840372a0c1002880372dc81 0x7f690864100e9fb690864100e94ea77290864100e8c8bb2e90864100e87fa50864100dfff650864100df7b650864100def7250864100de76a10864100ddea610864100dd6a5d0864100dccba661d0864100dc7f990864100dbfb590864100db7b190864100daf7190864100da7e990864100d9fa990864100d976990864100d8f2990864100d86a590864100cfc9ae6190864100cf4ada1d90864100ceff550864100ce7b550864100cdf7150864100cd76950864100ccfe550864100cc7a550864100cbf6550864100cb66150864100cafd950864100ca79950864100c9f5950864100c969950864100c9ffb72824100c97b72a424100c8ff729824100c87b7298241009d09c6a61d8241006932ea54241009c09b661d9424100be7729d0241009a6a61d024100bd772990241007eea61902410099898e61d902410098661d50241008fea61c8241009808f661d88241007c66190824100b9ff728424100b97b7284241005ab2ea4424100b877298424100aff72904241008be61c842410078e6188424100ad7f508424100acfb508424100ac7b108424100abf7108424100ab7e908424100aafa908424100aa76908424100a9fe508424100a97a508424100a8f6508424100a8725084241009fea5084241009f661084241009ee5d084241009e7d9084241009df99084241009d759084241)) (cond (Nat.blt j 4) 0x1434dc87659040432cb87659040430da8765904042eba8765904042c429f98765904042a427e987659040428425d9876590404b1fedca490404afedca9490404adfdca6490404abedca6490403fecb876490403fc3f9d9876490403fa3f7a98764904032acba95490404a1dca75490403f1a98754904047ddca65490403a3a9865490403ee3eb9876549040477edca739040475edca6390403e83e5d9876390403e63e3a9876390403e1a9875390403e23bf987653904046bfedca29040469edca929040467edca6290403bacb876290403b83b5a9876290402e8cba95290403b1a9875290403b23af987652904043bfdca3290403aba987329040437dca632904033da9863290403a83a598763290403a3987532904042ffedca1904042dedca91904042bfdca619040429edca61904037ccb8761904037a377a9876190402aacba951904037637398765190402a6cba94190403fddca641904037036d98763190403f0fea43190403eeeda43190403ecfe943190403eacb843190403e8a9843190403e6fa643190403e4dc543190403e2f9543190403e0d9543190403bea9543190403bcf6543190403bad6543190403b8a6543190403bfedca219040264cba921904032da9872190403b9dca62190402bfa98621904032a327987621904032598752190403adfed42190403abfea42190403a9 (cond (Nat.blt j 5) 0x405f3ca4d51b0405ed942d51b0405eb942ca1b0405e9642ca1b0405e7842a91b0405e5642a91b0405e3542a91b0405bc543a61b0405bf942a61b0405bd842a61b0405bb742a61b0405b9542a61b0405b742a951a0405b542a651a040529872951b0404bd862951b0405af842951b0405ad642951b040521872941b0404b5862941b0405a7429541a0405a5428751a04057e543761b0405a1542761b04057a543641b040428ba9ca0b04057b421ca0b040579421ba0b040577421a90b040575421a60b040573421a20b04047d864950b0404e5872950b04056d421950b040477863910b040475862910b040567421760b040565421650b040563421610b040561421540b040563fedca99040561fedca6904053fedca86904053dfdca76904053bedca769040463fed9769040461fec976904043ffdc976904043dedc976904043bfeb97690404a4edc87690404a2eda87690404a052bdca876904047e47bed9876904047c479ec9876904047a477dc98769040478475db98769040476473cb98769040474471fa9876904047246fea9876904047046dda9876904046e46bca987690404f7fedca590404f5fdca9590404f3edca9590404f1edca6590404efdca9659040374cba96590404ebdca8659040370cba86590404e7dca765904036ccba76590403eddc97659040436ec87659040 0x1019ee61f692c101c9f29b692c101c972a3652c101c8f29f652c1019da1db652c101bff297652c101bf729f592c101686e9f592c101be729b592c101bdf297592c101bd729b552c101bcf2b66128101bc72b65928101bbf2b69528101bb72b65528101baf2b61528101ba72b5d5281018e661f292c1018ea1db292c1015aae9f192c1015a2ea7152c10159aea3152c101592e9f152c10158aeb255281018ae61ea52c1018a661e992c1018a989e1da612c1018a18961da552c101ac72b654e81014daeb21ce81017fe61e98ec1017f661e90ec1017f97ee1da54ec1017f17e61da50ec1017de1e5d0e81017d61e590e81017ce1e550e81017d1da150e81019f728f64ac1019ef28f54ac1019e729f50ac1019df29b50ac1019aa10f18ac1013eaea710ac1013e2e9f10ac1017921daa4ac101989d0ea4ac10198190ea4ac1016ee61e98ac1018f250e98ac1018ea10e98ac1018e150e98ac1016ce61e90ac1016d16c61da54ac1016be1ce54ac10158e18e54ac1018ba10e54ac1018b190e54ac1016a969e1da50ac1016961ce50ac1014e618e50ac10189150e50ac1015fe1e590a81018810e590a81015ee1e550a81017f150e18ac1017e90e1d4a81017e10e1d0a81015d9da150a81017d150dd8ac1017c90dd90a81017c150d90ac1017d690b646c1017cd50b646c1017c690b586c1))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x10953108042e60c2010fb9838043f69d601753a61b060e984281b9fda7a07b71842410b97428042e5d4e01974c61b065d6992c108741080421d50601e65410905506982c10b297ca54a0405ba07e3785225bc3202aa821a60b042e60860198a642a0663290a815a40f201bacedcea65ce98ac117063801fef72bfa6c101fe772be62c101fdf72ba62c101d9e632a5e8101fcf72bf9ac101bef25ff9ac101be6e5ff9ac101bdf25ff5ac101bd725fe9ac101bcf25fb5ac101bc6e5fb5ac101ceb21fb5ac101ce2e1fb5ac101cd9cce61fb1ac101ba765fa9ac101b9f25fa9ac101cc361fa9ac101cbb21fa9ac101cb1ca661fa9ac101caae1f71ac101af725f69ac101c9b21f69ac101c92e1f69ac101c89bfe61f69ac101c821f725a8101acee5f29ac101bf2e1f29ac101be9bde61f29ac1018aaea325ac101bdae1f25ac101a9e632a5a8101bc9bbe61ee9ac101bc1bb661e9dac101de772be56c101ddf72bd96c101dd772ba56c101dcf72b996c1018a61fb6d68101dbf2a3656c101db729f656c1017c6e9f656c101da729b656c1017b6e9b656c101aea1db656c101d8f29f596c101ace61f596c10179aea3256c101792e9f256c10178ae9b256c101aba1db256c101ab21daa56c101a9e61e996c101aa1a961da616c101cc772bd92c101cbf72ba52c101cb772b992c101caf29b712c1 (cond (Nat.blt j 8) 0x5bb403edcd0100183a983a42b048d9bd002e1cd0101064f903f6a520163b060e19d4194ed41a01a4eadeac032a5c415be3720ca742805cf59e5dd5995984dd43f699201224da7e64b07727992c1eda6109048b8fda7a06e3250e81983a61b043ee0c601016d0da10b9ed82dd90a010b87428058e87e807b97367b766773166973e6757712df8c025d94c15b43fa2cf88d982e0ef02a590a012c5dc026191c1318b0e0ba8428042ea18a013b6a3a52c15ef6210b76218049d0072e63f72966173666d7696a37e96ff6f54753800000fc1000007f05ee4fc4032ea4410ae3b200cba8306cf2a0a8116c0fda87807b6a08641eda8659042ea18e01b7ca86a058e0842810b763080406e86ee6f06f4061e18c9700edc9504dc5bed8ddccd9d5eedb77343737f4613ff076210806cf1d8a8100fda94043f660e010fd985805fa985329052efb69886410853108043ac3f6996010fb873806e3f69a810b8653807a994c641a9653290771fa9ac1dc9ea6b043f6596010fdc73805cf258a81ed962190405fc6e65fe3626f76f50fdc978043f7262010e406e0fda988043f6a560172a0bc73e732000005f04cc5cd54fd0dcfe4ed4dbcc94ccc3f720e011f61a812a0fda848043f6a0a010fda838049ec2e610a0198ca74a049ed8060ddacdab421c84201953a62b0660e98ac183ca72a07b69c8641 0x16225fc87c964a043f401264ea4e0060f9ee1ef81d60e590a81075edc9649054921f259681283dea59486410f483c652a06e3f71a811404b90ff7ab7b7739061fdbd7723a9ac100dc865057c7b719524106bb3c652a041ad3ec8941d484201ea652190406f07e56ee0b22200b346400183f7bc060f5bb5ee5bbdf91bedfddc841829682c0000013c10b0061a029d8e92802c51a0fb04f98c12991882a02c8ee87f82a43fa90a0100ca872042ea1ce010fea87805ac003b291c10fdc878059ebb721964100cb8610432190a0111a8c18a634a95cfddb402e18d81b63c42b04006295bb9fa9bd1ff1b82a1ba52c1dc8e94b042aadb210e8107576327363c842a05ae003a551410fdc6380431950a01dc6e95b04083a942a04bb2df2a0e8173301ae9ed9b89ef9ad1fe0ef8700cb871045d4fb57ec3fc3f720a010bd3a200ca822043e02e003260c813e666e325ce8172b00fe83faa520167300fea94057d8ea818d1c02d9b9818206ac06523e46a67e1700b325998ad140b8721806d7260e810fe983805cd44ed4dd90a810b87538051c46ec85d50281ea654090400619dac9eb9ba0182e6a400ea645046b7fea6a04721bd0901a85dada9de8dabdeadb94182b0a60713e10636c190fbc1d0d0fd9828041d199818635cb0ea43e162214f98e803699141dc9ea4b06dff69a81b3c942a06df250e81)) (cond (Nat.blt j 10) 0x5de468c18bb4e55a90ed3ff5b923d23b1a01732c69150b40ea07e67d00965450456760fea658045ddade17259281b8c965a046008d96e05f9385ca64a04a9ee32996810b87548042e150a0143401ecc18f9060955d45818841a9dbd2a41eecf21ca813205fc0c8742804197400183b1320a006088182a77a061d9ec018f676c3a03a20f113d0a407f12f4b85fe0e10670661fe1f411298187e0ba00c9746041dc0321d0812fc00183812f0609cdfc2841f04b1da418b747706095dbc186b1740a400ca83204383a642a054948ac8a45b82e05841b000fdc858043f72120116f061e85b9ea018ee7fab3ca72a04ddc4d03a1ffc18210609438dd952a5d8d9858ec029951412f40fdc648049d7b7188641334853c62b042e610e010b9853804026108c10087426045b0029c84c15e44803f7250113f160973ca2b047f05a260f18ac198ca75a043f65ce0167d5755373bf16d753a62b06cf1d0a810d89c6b45c45ca5d2986c117317417517617722817801cc47d55c5feddd418bb00e6545049b371f992c1225b3ca42a06e7f71e8198ca54a057a85acee25d7692c1087542804046d241ebf698864113b01dac18b17bd5b9b3c862a0418687e27267f072c060a03fa6020107d98a210a044dd6b96d03ee60f28ac11e512a0fd439edc9409072769928100c974404025d00c10b8740804a129643 (cond (Nat.blt j 11) 0x13c18bb062a498261698ec100c9852040317b818a05ba7607f6068069060901920060a81932060c0196a5301640a81ad4f400cb761042a4e9d6cdf9c700c875204321d4e010fdc758045ac7c4187efea632906d7298e810051f97fd063e5fbd4a44f4285fb56f41841896e4c8c2dd50a01fea654906df2196810f901fadd7818af7ed5310feb9880418e17f8063d1ff819261ad0ff786b819666325f65e63200fd1f11af00eba9104187d0691200ca873805cb18917a14f803faa541853a92b044844891dcea87a0479c3f71da011801948401602a5486014b0edc95290591a23f576ca42a05e80be807ed063a5efe14aa46c114193fa548641fe9532904fa0df0183a0619adf218e813e902df214e8173c852a0418360019a620e84186101fa818f27b6203ac5e4bb16064c9f9018e0fea865907faa15241ea8f95b0432a18e010ca8648045f5adc5a4d9db8d8bd8e150a8137a060e804ed2210639d58c5c80061f43881864061b1ef018b87e2063a9fc819387ae174063585c438c032a6001064a56e4b8c3806d0194842010e30e40ba874804390398edd9f439f725486410a5b76c95b049ea8521906cf214a812ccf6df2552810076426044f42dd08201175724ea86219042ea192010018701670ba854806db2a16816b70b65428040edc854907723a56c1738542a05ab800ad060dddfc187b 0x11f82667300dc8538043f0c72915db489c7a2df725a811e8965ca4b059dce860e594a8117d17e009949d58e419a12f7dcfea6a06e3fa9a81d8fea6a0462640fd8738046653ca2b061f7196811bf00192006498197a26e1e22f00dc975806a5d4ca411bc62c3767a2839542a041d3257a92c1b7dc95a0400628819e8063d2cf298a8132166322e5a96a1065fc99cc0618c193f060f773faa6817cbb08f03fb20e010fec858046ac789bd0273e0e30e51620e60ea0eb4fe0018f7669233063d418fb2636275fd065ec18390619c019508c11b183c642a046c771ba92c162013e069234b7dc65a048c7197a92c1b8fec6a040060c829018fe060e019340a5068065d01968748f43bc3f721a0116c30197b34b00eca63048bcbd0bc83f71ca010fdc748043fb2620123417e2b922d1b500c9722040325d0816e56fb1ae1e412f72f0818e913063b22501fc2a5c8424187c942a045f8074182707948390032a108100a9847045d05d57f418af064ec8bc1e018f10609d5ac182b0649c03b299c15183e0338105f8021d4c012e50e76635e1252a42ec9a8182122a0fa0b4539264b8c975a040063c018210730745d7e418ab449eafdc6a04b0bc2ee52e00cba730578d98c1821565060941921178068b1bf4383fa9886410e00eb0e20ba754806e329d681985a64b052f42e150e0101fe41ac41681690b5)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x100c6325045238237065aad7718e81b5c643a07b71902410019f0067f0b91a90fb850018235b727246b062ac187f069f09c019ef0678c1a724e14f5061c41873c96ea4b041af727e92c10ae23d064064d5b9c022c0dc8728041aee0ad230009732506a595024122f1bb33f2b30dc97380400858d200197f063d01a3a062c0df96f8196616e065b02c819e62ba07f062c97d818b6066c8dc8d91bc1ac99b98a0c992c0b8cf90b84a20b24c5e47a40601a13a60cbcc69c2d01ae353c752a61b046913cc5c80065a818ae062d019b03706b02e107d063c81a380659019e46ee4ae2bf1875e2797c1937c5bc6f2062c019a5572154e0029d51415ee729d6810b954280400678018aa062c019ac36c6682eb6ee56e06599ab0af41e418ee068d019606ea4aa2bb972a61b06cf25ca815bc60bf8cf0dd96d8599ca990681edc641906cf190a817790629d7acaf50dc1967173538742a045d85a02a85bc4d45c6e371d6812e2c75e64b06e7fb1e810018e4064dacf720a81061fcdb56b5b8c19b32dafda858f57dd1fd0c4ecc02e1c90123712e00b8752042e08420152653e00b97560660a986c10b95438040326088195ca74a056e43fb256010019336a50dc87380418b8064a99e8995c9acf618a81064bc193563727d062061e41975067f4187306284cdd706700a621305bf150dc98380437261601 (cond (Nat.blt j 14) 0x419fc50ba0ba4ba9d8465a517723829fdc8f070f4373068804f81939069848e90ec695cc41933068bc196906abc19e50678c19bb17a73b53b5311f31687e917c16917fdc7e94b045f0fe3217a52c10dc763804ae9db2952811a85a30019ef064805c8f2e32332370fec8780403b721c1069e81932068e88cd0d05f802a194416750ca874805fb83ac18fe067ccb80b84da9ce04d4186a2e2064a81a2606580329906010ca64280432990201b7ca64a041b277fe5f80065400045d05d819b5066b401508041862a91b0548428ffa548241d86e95b0400e1063d18e018f8067d0192c0699818f22fc060f0f8188018818f05f028ed0183a6b066a33e5e24a4426065d01ab31e9143e06d81bc197eb5ca73a06d7290e8173a642a050ac18bd0019bd06890cbd6f81aaf2f8063b018ee3bc5fc1602b4063c18d018f4067c05fc3cc3b5d52982c1621218540a04cd42ea08601335332062e41ed09c9d2e3290e81065980060cd95e72f30639dadd8d5ab42e018f7067cc18e92a247b6a7062eceb4562300dc984042b42065d09843d9ac8ff03ec3f03f47d406bf065c5bec1921068ec18e7b5c863a043dc7cc3d8006394182f5578c9f91dda8cea42e418b706ac019fb3b35f327300a974705af0196e6a87280b3063f81a38063c8c23a0fb87280401d88401217640a0418370b86428042bbb1884241 0x10018b966d065d41a7143132852106584577f2f9067ad0ccde4196d32673358196f065f419a91220ff00dc98204bd89d1906da4182e064a0a7f812236df659681b5d963a045fc19f87362e52e6012065ac1a377403fb294100fedc6041a33065bc1a6b065dc1a7306e881b32067b419eb0679d4b4021d0d0106ba8193006cb6df210e812091cca9494ecd3e53dc1b387b97b7429064e41b644a7dc8ea4b04af1fc115a20aed96ea4b0403b72441b7d963a043da58f28ac1001a30066fc01d8c8c100b763404193f066fdcc458401d8c8410ba762804193f068d0196b0699cc84029d94c11b43216b4068ddac9017c63a952a04006de41b7d00431070419391ab065b41a7506c9819e30678419bf007643405cc1cb93e802d90d014ed2fa26c0fed988041b2906be7b650c24100b65440419302f873006cd418f447c1b617eba921090419e70fed87807617a52c116cb6d853a040064bc684193106898193d068e41963069ac3f9e2f22642f306aad194bd06bc18736e937d4da9cb5fd06bc05066b6df290e81b7ca63a0519c18ed7a163a942a053b819b600192b064b41a2268bb8bbcbc0186f1d7e41aec767316ac1a2617d23e164064fc1a672604611ab064e41a35561537063ac5ad19468dcf290a81b6ca43a04b843fb1ce01066b92fb1dba52c173d0648c61ae163a85e94b040064941927)) (cond (Nat.blt j 16) 0x52906c88f821d50e0100a9757051b9fb1eb98c03fa54a986c13be5efb3c952a049b7727996c127e139001a77141a687be068f81a66066a01a7407a7c1807e8db81a72066a81a7f066d81ab2066f01ae4067b0dacaf47ccdb01b247b44be2bb00eda830478cdb07f089c7802b0036a1c810a506a85f88fd07a56f16c818780751e6b3d852a0418691e91fd0750b347922c1336270a522133d376062ac2c48900066901a700766c7d819a6069ec19b206ab819b806b801ada7ba10d9cae47bcda018f24ba2b71e03696a42241bd0a3069fc18e85ba5b01e4672065907f12f8cf07954e8d9419a0216540a048aa152a42c10170736419a36e7066ec1af506684eac18eb46f065fd9fdabc2063a5cfdbe59c54cd2d41b622780b41a72650fe068b42c42c82cd2f4196f001ab6063a99f819a046e6ae32e0bd3aa065f9db9d901a6c0725d8066981aa2066b81aaa462339532065c921845a80e8064e1ae82e803e99141068af723e9ac12f71b31ac1b17680018e767b0668c1a7f43f33652f065bdd84f3432590a0106e065f003b724c100fec9505ac0da907aa324067d9ef81ab006af01a664419b406bb8bc02e45c82eaa58842410e6063bcaed9640907fa59024183d962a06d725ce812b30fed838041a20dc8e96b05084bb02e8361d4e01001963065c41a3d06320dc49e3fa9902415ac0b02e6 (cond (Nat.blt j 17) 0x100b752405fa07801d5082011d90a842c106680007406cc41e01ab106af43b42cc1a3f062a6cf61ca810b87208065ca842c1065e8a952ca1b046d61f7256811b5370001b8183906cac1c81ab70e70ad067ec1af732655ffee1728ac136e0b85308046c94dd84281537210a046bc029840c1972ca1b041971001841a3206de019ee26006b06a90ed419c02a609c13c02a5484100a5424052e5be4aa41b2106a9c1aad0bd0a306ad419ed731064cc182b7ed7a97634615eb3fe57d4ff062fcff108908c5ecb8b697992c12b13ff42b061d060fed95805ca6cf660a8116f06fb42e6106013f76711642ab5261698ac1180600255090106106a9819e672a00da950065769d281619b02148420113e985ca2b04a90061c069d41a7b0709419bf0688ecf654a810df8063f109831080403d9069c81a78066f01aa80ae073068801b664a01a016c06f00a6421045ec2981875d95ea4b040581a6f067f41b634025484201069e80254c9412819b741295b941aed0a906f066e5bf418ff7f777572f42d36c5694eb062acfb8fbc59cab8fe040098533044cc02e6150163f12b13f0019b435289b891069a819b66fa067e09e00214c08127e753a60b04490fc6cf5d4a81b9fed7a075d7992c1001a7d066b8747c6bc1b07f206b90ee0b069901a6a066c1bd019b406ac019f206ce01bbf063b818ea6724e2 0x419bb008751207aff726811a5517640a043fae16010b95108053a2e3b69e8195a721a0403b59141063dd8be9cf50ac195ca73a0400618801d908014650609d5bdffced4fd0ed17b56f41afd066bc18fb17b6633b1001a7e068e81be40b706bc02cd4a1da0be0c1b6081b78060f1fe06d58e86d11ac00699c2c9ff4b3f1087b02d81afb3b20ac46306bd41a3906c944ac3c01a3f06ced3f53ec7a43b0eccf84cfc4901823063e418f326c1ed0f50ed002d41afa0b17fc28ec4183e429462060981af6061a01b7a06bb81a3806c904a83bc1a3e06ce81a7c06f89df2cf260a814a17f54f91fb2e94313b123a1e406184182143736830cfe58a906c1434a96541904cf90c41d504201b3d652a06e3fb5a81fea410907597a92c1002a01b650ac06b941a7306ee41a2f2dd946a02061bc18311a762f460004801a2e282d02d4ff829d0e01b70064c8adc1a720ab06b90286cf550a8106ff018333fe06bac183d06bbc1af90e4068cc1b2f06edd3bc7c4afc8c06e90b6cf258a813302b8430fe9621904f908cb57a59281070c6176592810fed5380418b60fed858054f61ca814b4001e02881f8182b3f606aec1ae7068941af10f70bc068ac1b27069a41baf068cc19d84e94e71e906a1b613e2281b400a621505c3fa4ae062b86dacf65ca812b03ea6148641202dc84201432007521304021d4981))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x1008430204906e98a754a059c1eba4e9d0a810854208064e950a81427610a058e09b3ca52a0694b586c1002abfb5952415e8a75d64b04dfc4d69cb586c1543610b07fb584241001bac0a406ee1f943b724e0100ca932041abf0608c1ad1fd1f939418a75ef062cc1b65063b59dc1b01b2106fec187f72947312f0a006a4342b937f28187762b0649c1d403299141341d904201065e41b7506dcc1b6f6e1351893a83e419002e60c81527641a041cc3fae0e0193a752a054ec1d4187d077373fed4109069cb506c1001c7d93a642a0662990e8106ca002e60d01001d5ed81ab27f6062981b38063819a8ab0dc92e0187a5e206af81bee061c81be4061a97f97c17b01a01a22069a81a641ee6b6985a42b04021c84814f598a652a05485902c10875218065d690ac1527640a0454e6184068e41a3706900fd645054a3adff5ac12bc001ab4b75c42b043add4e0106a99fa8cb9eda7a06e7b71e81a75d42b04d0ba753806629d4e81b9c753a059d02e60c60193a721a04c61482810b931080402ae0eb983807aff71e8198c753a071d750ac1001b61641b6d00cba93050d50d1de43b726201541c3b061a01afa062898b01af40edc95804032a5481069c9ed91e0183a5a206eb01bae060c81b3006bf81afc27795c643a0656990e8100b9852042dc2e6146010eb985804037190c106093fb699241 (cond (Nat.blt j 20) 0x10759819e9071dc1a33068ec1c34061841f81fc1b3d062843a53f53f158c192566d064c41be3065adbd43a81b6106da41c6f3374b33fd174441b3706ca41b2543057a155e02e0406ec42ac2f95b02f5f075b81e590ba3c3ae0860136f060a2e3290a810e366f003f4183e06d99580192266a06cd10b6dd7192c10b4069fc183306ce4187d06f06d6a76bb6a193ca52a042de4f29ca81073241823521a60b05c86982c193ca42a042a01cb0072b99a1d4a982c1edaf64b041ae40ae0ab36506afbaff69e8100fda450400f2060cc1b2f061cc1c6b069c7fb6982410aa3610b50b60b74000f006fe01c240b94ed4ec06d074d819b9060c41b2d061c4192106ecc193b6e53273ed164068accbc3b72520100ca94205ca5c9c1c65068841bab06c06d531063cd8ec03b725010b7071981c3c06f881be006ef14dc5994e54f42c41bc3b660e010c1c0183d0e15640658d59a5d6986c13fb7e4068f9ec14cd7d8fe400ea070ec186193ca82a051f01d2f06c98186a06da17c14b16a2e3b71e81067dffb5886412ffb69da41feda61904369d4e0126f761b3c752a04eff1d7592c198da74a04fc5e901a347a693c742a07b6bd96c1c7da54a0400bd47057c5200b6a73d62b04029d4c010eda538048073a002150c01009843305bd41cf600b9844043b6a12010b9430806a0b586c13d0002cc19304f63af 0x43944c9ad018e80e61330e4076b41aa2068c81a307320684c1c62070f01c3a5b246d5b307f0ed9538044a83a01ec44633a546a0818ab13b0ea318941a75010b802e1d501060fce900163070f818a406e8018e4065d01c26066b81cb4062e99a819e02f93a5853a62b0479c2e6152010eca858042e54c2017ba538210a04698bfc1aff06084c846db29fb5ac10780b90eda858042a4013b57e00d654504187b06ddc18bb070bd6996a81cab062c41c2d072070d5180193f6a7661066dd0dc784de46ba6369d6811a11b207406be82060d82a50886b16857e01d777fa0b50a60a4004e02ad089b8ee3b69681b8ed65a05c0ac0b2004d41c3d071a43f94c94c4196606fe019a072a06fc960075327042c41a6f6ff075e819fd061d43fc4801b71062d55dc19396a10b20fe072ac1cad06adc1b6b061ac1b3d06ce771884241521760b051881d325242ae44e12718342f1a6436008521205ad96ccf004c01ab30619d4881d3072506fb41b6d062c41b712e6372141bf71b512795a743a0451d7b81a1ad01a4812c0740eda75805e681837209004b41b6a06db90cc2981bf606fd2e1718ec195c743a06e5718ec11210b95218041884880371d141614060c40372904195ca42a0400eb9828043d6629d0a813656a806fb109d0a401220618c1b3f06a859cc182b073f0cb9ca43a041bb2001c2812007d)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x419c0072dc1cb01af189072901a5ab0de5606c8170676aa179066801b2a65ad01bf43780738c5e16b16ad7c801950dc1007653205c5607419b04ec1ea642ca0b041ae10dc64380418801aa072c81cab06449a941cbe1735a75a6101ca1067cc02e1cc81070b81ca46a6173065e81d245ec3765e03750b76538040072bc69c1cbf0616a4171065e01cbb1705a45a3066e01c6a067d17a819ae074895dc3374373681c205bc75b863a056f41c71001cad07298694d741bb07da88db81cbd16f06c8018a8075f41cb916e5a25a16a056606dd924c1c3a4e4065d8cb85ca4b04db819a10dc965804dc6593282c1c96fa4b04be84c7b7f2628152f0b85218061f710a8185dc42a043b61d6010ed85380419ae5aa071980072881c7b17a00ecb820514d9d8d881cad16257657567453a072c458c196a066c01af40dc9848041a29069fc032e98c167c06ef16e8197e067d002150d810085426051070f9b881aee43f1c8362181ba0061e01b66075b48c3b73e92c12cab8dc43a04d9c1c280b96538052c6e5b292c1001c78170072904e55b55b16cca66d13a06584197700b865406e3725a8133b06784cdc1c631e733c652ca1b07e9948641b8dc65a07b73e9ac1001c710d998aecccc1c7d13256656542f3a80dc8548040071bc59c1c7b130564563072e018be66e067916a818a8065b01ba413107b 0x1fedc6190464ec4ba66e761b9ca65a041c762a052306ab81e3d070a837255201952c61b041ce683b952a040073dc7bc037259010a86eb1b8fedc64904032590c10a30766f1070c5b948664066f4ed41d201b55e95e862f06c841a7f52b7eb073841ca9739642a04dce5f299681975ca4b065f190a81fa65409055ec2e5c8601007941fdb886bca08d06be81f001e4073b01f90073e06b578578019f735afc1c676e11ae627067accd8372196010759bfb71da4106c6e70709daec19f906cf41ac1a733ac068fc1b65074c50841b41cab753ca2b04ee4371d52013b7062f65f29928113163600742030418f5972ca0b041cb2200073906f01d9ae469819f3073c06956e56e019ed071fc8073c819ef0616b32b415adc1c33066b4199b841c213a6066e41de056e0729616590e8185b963a041a801b9073841cc5073b46896d96d419ec0eb875805acc1c3b073b9d6af0626bd06ff5ac5ad46881a2b06106afc1dfe061b41be3161f719281072c81cac152da0ee5ca813ad620221001cbd072d86d41bdac85fc1a2837f073a45f96c96c419b2067d1d6b006d70f072c16fd790c4e58b286c11159d599d4e58ac1061a01ae83aa06a66a85dc64a053600072e41cb21b106b6ae17b067a0b072b033a565ab01ce517a5ae5ad072a019fa241c3606689838ded7807e01b22066d1bf8ff7e994c2413b5) (cond (Nat.blt j 24) 0x196ca42a050d801948041070c83dcbf03b81cac06687b965a041a021d4820175dc42a040075948f43ddce889c1bb86c1960079074a01d7122663a639076e19d259690ac1070b43a5465dc42a058001d6223a0f473722406ed4032e80c15c193e0738829437260a01075b08858d58d2a6084241139064e81841c620e000a9845041c35679071b41c81d21075b01a274200620e073b071e41c7b3ff076c57e10bd5d41c27b95ca4b0439438ae3710a81b9dc42a060f710a81072cc3b60c60183b642a0570614a0ee4868100db64104036e5041a952109065b710a81921ca0b07b5be92c1ed9fa4b041d94860165dc92a043b6596010ed6538058ec0074ac88cd381bc1d39074dc7b18817fc2f5c80fb5f073b98c82a41a34073981a700ed8638041da31ec067cc1a750ab06ca4e0ac727071941c673eb069859941cf9073dd8b01a6b0eb8738043b61ce016fb6f70728c1b60ee58a810af53e062d01b3400c6545041b6e7719281ed7fa6b06e77196813f00a783b942a043b5d4e01289c818ac75dc94a048eca94706acc01f7073fc2c5bd0da41d2b1e05f45f33e14c1ce26263e20a16fc070f1bc19bc7841a6a0c1d6663a4ef4bd671764141c7a2a452706ac81e61070b8623a073b08001cfe1f60b06f3368074a86fd7cd7c8f81207385894f84281bec1c3b6ef66e00a9855046fc1d64638 0x4b00fa65507b67e9ac1001db32ab1657a8275076fc9d1aa1a9dbb82d82d42a41cb634e3c1eaf0709819ae00a6541041ab13fc0e8078b43a4398b1347af073bde8dc883d81de0069ec290f4110e56c4e818ff2818a925223b0759d1fc38087bb65ca42a04036e5441071e403e95141134ed9fa5b065f710a810ed9738040076aca8c3bc1db90ad0a1072b84f44b5ea01ce87a026d069d14133063e03b61ca010ad77b0be6fa759642a048c91d81bfc076d49a99f99f5b901aa83f30bf07890380371d4e010dc64280403195041fedc549043714860100c752705c87282c10e87218041d64539642a0437254e0107138197a16f00b9650041cf100db961045c01c66c65fa4b04487b67f1ac195dc42a061fb65681001d78270076908e59b41a8706e07b0bc66c12a76d43a0ac074ed9fcc0fa775072d5da5ba01aa1074cc1abd076981bc1df123a06a9c1beb076fc3fcb4640b9621804495887282c1072e4f1ff975a62b05d7718a81fa62109041cc1c0026a075c91073f4491d9c8d01be5481a0196f073cc1d01c75079b81d7e233667666069ec1d2d06adc2d83ae18e01068e9ab10d8d0fc760701cb400d8734061ed90e81001d6e26612076323006f8419019690700710b2075e88bd98d9890c02881d316750eb8538041a76074a01ab2075ec1901de6068d81a7c0e30b96508043ce58b282c1))))) (cond (Nat.blt j 37) (cond (Nat.blt j 31) (cond (Nat.blt j 28) (cond (Nat.blt j 26) 0x7fb654241a7d942a041a6200cc002550941954ca0b0591a9f654a81061c82e9c8601001b0188cac1af672806db16ef65484241061d56edbec18f9074fc29d50a01061b96a76d95b0443e035cea14a81243b69ce01002a150a015e40619d9d4006232306469c80036ea44106bb43b690a0100da42207b6be62c1feda95904036ea0410da852804186766d3b4065856f325750ac1074c16b018ea6ec00be9bdc1f74005420504ec029d502010d7540804197006bdbfb65524106186ddb656c1060b1bbc2e9d8e0106584193776a852a041974073b81ceaf95210906a17652c1ed7f95b043b6a1e010ed763807b6be52c176da42a040181d2c005074cc0101d38003074f40081d6600b987077b81a25edcfa9b04ab81a686e26e1004069940101a60003077b80081def001de82e0077d0aa5af5af1c8c5e85a9ef5f952a82a4aa81d250ec070ec1ab112c077d83ac3a82f81ceb0aa07b9018878818c19160052103042d0b0dc952806e3714a81951ca0b041d271c2e590e0100965410429a1ee546810ed871805ebd2944dc2e594a01267001dbe2b60b41707b32a0070c4c521ca0b041de927e6b26b16f80e00bf07381761907ae44fdee81cfa7ae0f172d069801aa6073e0036e58c1164062cc1d710ea43c0eb0eca6521090437194a01654ca0b059943b25f294a8197dc52a07e9484241 (cond (Nat.blt j 27) 0x5e8c19f6076902e418c1903ae98e01001f320e83a7063c9deffb65964100dc963041d2c06af81b70074fed9529042bc1ab5067a41b41bc19736f506e076cc1c018a30a607106d842a190a0107e06ac01cd3f01e000b807cb438c2e42f02f4e881e65063c66148424177577e06cd81d2806ae9dd81b6606ea81f3407cd818be4018ea6320edc8780436dd8e0100b763205dbf21b656c1065b01db24c1e418e4062d802e98d81290cc3218860149dd41f70074c819e8075801d7a075d81d72c85d94b058b58f214a81078983b718e0100eba3404a44032981810aa00c6204071b690a81002d0037254c106e07c941d2506a062dc1fc1ac30a406dda85409041ac00af37076d06f06ceffb6a4241071427074002bc294db9dac1a6f06ce41bbd075edbf54062e4f5fe521940b041917fbfb650241062a5cf4193b0768429950a01067062c8b073f90882e988601764066dc1d61101b01f81bc1fea17e52c107cedfa87a04036706ed81e41dd8ea14a810740eda638041ca9b614a81baed87a07fb615241001a1700d801d6d0668c206b06c73a3f7073cc8001eea075b0025d91c10097541042a55020110007a33b738681ce006ce9e069b019b4064a9cea50a81075a4654706bd4a200339065f81b2406291cea54a810da87380594880a954280419250759429d90a01ed9f54b041aef34329c8601 0x1064dc283807ff01c6d6630a0d81c2107ae5fa43ac193b06edc1bf507e0ee53fb6a4a4106bc81f2c0b50656a473b068e9aac1e98fc1b01de20a367c6c3fc291f944803f8012007dd5ef9f9c1b7f071ad9842a588601009762704283206eb41d6d06f9dc86542c106981dd800fc1210fd127075b41aff06eadf8c01484141301dfa077e01df4066d03b71520106695ed771484241674b73c52b077254824100b8736041a25079d45081ba7064acb07595d901af1003d8480efc1d6606be1ec19c01b82ac1b7c06eb81f7400a873205cbc2e43ae9ce0106dd916c2b02a81aea06bb82b54d82c800fb0f23bc0c1af9077ac192b701ba10789c1d6306bd5ee42ec1bbb6bd52c106b882e400f93ba0f506fbc1ea7064a5a21edc2e41ba507f88306c0bc0bd00eda95041ae007be819244d872925a003b81b7d7b5000002f04406df819220eda838041bf706ed402a60c81067e96b9de01e6a001fbc06fa41ea10648d40085325041d3a06bb01f687b00e507bc032c50aa074e01bb2067e01a2c06689c902a1c860106dad4ad006afc00e907df41c20066d01a20079c01dacb6c853a05700ebc1e83841eec06dc81bb8065063f8f06df01b7e079c870ba0a6067d12b9c803b21ce0106686ebb6628100ec986043fae8e01101eaa063cbfb255241003a83801e6c0bb06ec9f06399806391763a0a5460060)) (cond (Nat.blt j 29) 0x1b8ed96a06e3b58e8112412206d998f650a81001fbe43317416a06fe81f70071a01f202c1a2c07bd8389707ba81827060c01be8070881c3c07fa0c344f81e2e4ea00ed984041aa306a2316b100da867048c96d42b0698f50ac1c86d42b06df258e8153a3658f50ac106f8f2bb65a8128016a07ed41fb316142a16b160070fc1ef7dc95329041a2207bb3257652c10788c1a79070c7725502414be0b61327fb060901bbc076b81b607fc7fd078a028252c1ebe4fa07d9003721141077d41bed07afc029d8d0106f88182306fd01fba077c01dee2803f6514100eca95043b2a1e0106ee42a18860106096e1b10ac10741b80feba7807aff66281004f8ff41bea6028675019680e8675484bc1f3a06f8040700720f257b52c1122073b4007e981fa41323fb41648196609e07f9cd0b7071f19c81c6011fbdfe01bb0076881b347f07f1077f1ab019627ec7f50b2069a0e077d81df23c197c1fc001fa507e8c4c44c954419653c4b028640e5071ed9c41c3f0b6521804299486017ec7f506eb41d7f06cc5fb5fb81df907eac1c2d07b941c690699dae01df5077cc1def00c954504036551411266a7064f419336b17f00ad065cdcea10a8176a842a043bc1f39141c6307acedb1d4e81b6ca73a071d7652c1064983a403f00fd00a7630042ac1a29b610a810aced8f94b04012b12412d1271233ec1c3 (cond (Nat.blt j 30) 0x10c87218041ca4060d401e14a01b71c187c07fbc1e2306edc1be90d974280402a5d141079f4287a060f4037250c100dc945049d41e6b079b6dcf10ac10a1d41f38069c800a09428231b547a1b21b1061dc282d061b81e21072bc1c69070bc1bb307d9c186f073ac4f41870079f41e7b0a1e8287807e07ccc1f3100a743404d00b7434055ac02dd4d0100b7651049066fdc9dca819bb0f757107aad10710a1901cfd069c41e656f90a3a828a20a1c81aa5061c028b0079c41e6d0fd067d42a9bddba9cc419f3061b54ea10a810a2b7ca53a043ae9da010eca768072bb616810e5853d92b07b6484241006b46bd1b869450a0841ca307cec1cbf07207c9c029d4d0100a7651041f23061a45ac3ec1901a6507cbc517e16ffeda659042cc1fe40e857856a006801c2f06e0a2f1fe41867066d41def071a41b7b06b8e1ea50a81079f01a2a005f81ff307fc46a45fd1a01c7d07cd41801a6107cac3dc1def06e84286c06c07bfedf190e81060ec186406ff0183c060f41e680a1954e81c2c0a2e5fd81ffc0a38c1fa4070b8037210c106100da8470403719041078e4283e570481abd0a2b81e75079cdbd325b552c1ed8f54b07b5bd52c106aa152606e000dc8670721b552c1dc64109042a1906015b706fd1c7e2ecaf54b072bb5528107cebfb5486410feb87806a0f54ac1963d52b041eec 0x6df194e81181ec1d240ec87580723b69a8123fb688241963da2b040223b75ca3b04907ed819220088c8ac8846071063981e6d07085edc1ab507bd4192d07c841cf10739ed721ce8113c07eb8187b730074b01cec06773506ca81b3e73707afb23b65a81c96da4b06597692c11001fc2261fb06c063841e6806ff1ec81ab007bc028e9079c0186c064a01efc0a1819b0019500c159eb5cc01a31b7c965a0769950241dc964090419b606b80fdae321ce817ff07dd401fe2201f51f81fa4bf066062ec1e6206fd8192207bd81ce6071901cbc0a0b8283a070a171ea581841881ebe0a2ec1801f7607d9002e5cd810749c1f6ffed93290403724cc100c9430043b710e013c037250410629ad7250e8107db41f7d83c942a05319e901aa207b8818696fe073e81cba06891c8edf61968109463d2f05a322b012d5c062c41af687d942a041ea52b556fed8fa6b0404b21ef6418ae078d41be95018f507ba428210668f21f652c138f8529199df865d2982c17ad064a801d500c16eec8d975a0432150201007ac7b47947887a879d2b0d07d8c1bf500dc97304036e5cc11b54418a6070bc03b6a581063b01ee0072981ff813e2a2ed9f64b04025500c1079e01eac06ba25ce90ac156b060c41f6b07cec1838061a018fe060c10e03b720e010c1976c87d95b051dded018fe00a061fc321d4a01))) (cond (Nat.blt j 34) (cond (Nat.blt j 32) 0x10a2e01ce6074f01eec532feca6490729bb52c16b6318640a04a73b078b53fa4e994a81067e323b69e8106d953ea4e9886814e906da91cc84f5a75d62b0400a3889e09c09b54dc9d02f81933065e81f6e0c95428041e0032e5441072f01d320a29028b01f807d896541f347c1801f24501d41bdab81f2a0a4bc1b7606cb018e44e307fc81a30066dcc9d902810a2b41d395274e30eda93804b4e30b75218053953900325d40122d4f10ac10638a54e90ac100b95360419a6765b8c753a043ae54e014e5b97ed4b04182807f801dfc4b8063b53993a939d3b01b3c4ed4eb0098c99c9a14a89801cb10eda9580428780a48c1b2007f982901ff207fba61690ec15ed062e13e03b261601c97ed4b0727b69e810639c1df607ee9460c82815204fcb8ca73a053f41b2c008e08ec98d4882a418fe0a1f402a5914107c8028fd00a9643041f2d0658c1f3776c0748c9074c41fe307a8c1c37063c01cfd0688418f2062ccda418b207f941a6d7258e81963a42b041ef3070a41eef062e721f692c16a0ebfdc8a043fadd601b7eda6a06dfb65a8130d008cc8e48bd3e01fc18f4074a41fbb075941e7b070bc2873064ec187f1797e506b8c1ae107c8c1ef70a3f03b650a0100dc947041ee50a3b8d0a2f81af506bb41d3f062dc0365904100ca431041fab07ba41bff00da64705dc8d060e839f197692c1 (cond (Nat.blt j 33) 0x106c0e306d07c901cb80a68429a9074a028f006db19cc19730a0f81a7c46e470479181bc1e54a6569d0a810a7981fa906c941e690689820a0d419ec064c0286573606298187d7be7bf7e000ad4b80af15fc297f064a9b07dc97d64b0419e9067d42867859743a055b81a385364b74e200ae4ac95f048c197807bfc1cb306d9c196e069dc28f506a8d2dd2b01ca50a5d8300a983504193d5230a0c01fa06eb4a70a4d002b32b82b7064a92bc283f753a42b05cbd184187600ab8adcad95e0ad43fc1974066ec1faf7e4075ec18c2e81d2100ca9560432950a0107be41cad0a3941929381a71061cc28ef3a22c03695141064c019ef7b4065067b4325d4e0100975320432150a01066b97da4b04c0a09a0e5d0a81072ec18fa4a576fc8eda5a051fc1c78954a60b0663690a816bb067bc00a3d4a94ab4a88aa4aa95b03cc1968066bc1fa35c2b81eef0728c296c7b8075bc021d4d01008743004186633507da41d01d41f3900875320418663755402dd4c816c1ff90a0cd20098643041c01cee073c028b607cf190ec953806e3254e816803b2a50107fe41926523063b91e46066f819bc067fc2079cc1f69470493f52d52f41aeb52000a8158c3a8193f06cb81a6a073a93b019e64419e547efeda40904861d02814a100a740304027553f07fc0398193b066881f767ab0758818f2068e81d64 0x5c30d07f8c3b83bc1fb30a6f0e0a2bc2d42dc287557b075ac2c827a157506afc1de907dc42a95d003242fa2f92828786c5a819bf068981ffa0ae125075b0b301fe20ed0ee07ec95e83b029325c3009752004eddfcdfc85065c41c3700bdcbf05a019bd06cb81de4541a2407fe02b048c3aa0f254a8187c952a044ec196e06ac019730fe00bd4bd0bd8bfc03259041455164066e41a2007fd02a03fc1d6614607ef039c3a01fac5740a6d43981de40a4e0edc01d48481b65c42b04196a06ff01eb407ec01fac2c3d4e73e063f03c03d819f04111a60ea1a34802f82f12f32f22fb2f00a6f829858419b6067f41ff10a50fc0758d2b7ca95a0402a5514107edc38838c1fa70a6c2dd710ec10a2882a02a8286856e0a6cedf2616810098547041e660a4c002e10d01b8c643a041bc19a033c009532704290e9c1eab07e9c1fa356300ca43606d97292c10eab8eda4a071bb69281731b87c95b043885d43ad94e010ec653807aff71a810b900b98b9cb896a4afc4c019a5067b01fe00740eb075074c01da67f5076b01cd2241fb40a6b41c20064ec1ba80a1c8286e0a198fbc3c819397273bf5790ed9858042883f26160100fc9450418e598d643a059a95e41a7a00fc641042839068e41a3d57700fd64707fb59024107a07e07dadbed5e15f95e82815f01bab00ae8afcaf8adc4a0197d067901fb8)) (cond (Nat.blt j 35) 0x152206ea4186257d064a83e028b97fd5e85395bd534530074b42e00364360339623361606a819ff0a5c81a7dc9d975a0403725dc14c282a56000c98560418e60a9981ee907e8c1d3706fac1c7f4c183f4ab0a3a41a630a0dc18ea2c18f8505c8606a893f81fa9060fb69d5024176c064954bc3b1d4e010fa00eca7404182afeca60904033c33b33940d0a093257592c11a1067d81f7d074c41be5071e4d060e529428e30a9d9505d82c1008541204021505810a5981a7100c9754041a39063b8a06bf41d7d0a998f8002148401839541a043b260a014e2b9c983a0401d4c9410a28820bf0ed57656a017c14ad4814b5cf4033032d32c5ef176067ac1f72074981bba071b8400c985404182d4790a2dc1a310639b2769968106bd01d74077a81a70575065fc1a6f0bb73b5284fd52a73a00c945cc19e8068bc28230a7d0293b0b806400b97500420638c1a6506ce19e003213230a3c97a8c80c94c88cac5c419e6075cc1d0032e94c1068b028200b412b06145207fa03cc3d01fb80a78530a2d02e802e94d810a1dd5fc3c41def0a4dc296307fcc55bbfeda32904296006af01ab80a6b41ae24fc163065e819a807b801fbc07ee180c67f87f7065d9da81c3c121064a03f048819fc706c86bcf9de87c653a043d402fb66818284287a00becc94bf4be81fef0b016b067801a2707fec2bc4981d6d (cond (Nat.blt j 36) 0x41aacfed541905ca55068100337937d66200707ab4024292c0080a4b401c292e0060a4bc01429300040a4c400c29320020aad4036b3733706351bc068c41a780a6c01a961428fe201e3806e881e3a06cc03071d819f60679019bf067a46c5ef05d11bc1b26c8d965a044f4ea403693746331ba068bc1fb6075a81a760c28fc181ba0078e01b2e06894029950c10672e10a1a42a3a0a09c2823101bab3ac070cceb419f55670a39c182b00dbcdc81981906e01a2d069d028680a8e616550e81129c95da4b042a290a090036462e36f36536b36c1b5068a81a710a194193e2c2839063061076d41e2b0a5f41a3d06780021d4d810678028ea06ca029a6078c96b41fba06ed81ba462007c99e981ffc00eda94043e81c6d1a75b95ba3a906ab8c5bb5bc5bd5e35be5bf5e406a9051179d7a17a41c3d5eb00c9834057ad7b0324c420100d986c01a25067e41ff407fc98916f41ae45be061e4062833e33f3663651af0689029775a807c856e81aa006dfc1ff75bf5e075b5b507ed41a6b078b41c6907895e856d81aaa5b75b84aa0618029a15fb00dca710448d7801834061dc3abaff29e812b29bf52c1201fee5ec00d88d94ce8d8589191571ab068801fa7074ec1a670a0ec2973063f01bef069f81863063a980728c33d2bc18ee075b440a3b560a9a8282d0a0a41eed2d58c29c1a7b09dc81aa6 0x10678c1c6c00dc957041ca500b8756055c92d54b5d6e1ce8100875430401d50c010b87438041fbc0659801d5098106ae819fa7c1a71062a41aac067f81ff706ab42a6506a901e6f06906ab8ebc1e6507cbc1c710618829d90e010b76438041e3b3b10a964380402a509810799c1e69075f42a484201066881d9082013bb67f56c17bfb64864107fac1cad09ba41974493079ac1e6f586b4bcc6065ec6bc1c351018a500f99a9cf841ac29af07c981d74066ece98ea893d5181c3400ca8670418a306a9698b546c1446b3faea56410feb7380400693bd065d61e990a8100ca8300419f11fc078e4988bf800673ba237366067c0b8c1e38baedc8a04bf09800069e81efc079b11f43b650e0114207dec327f249f80063233362067b0afcbbc067a074ad0a5442811c03b970ec8eddf678069d4ddcdec1e37060a81ef76b900a872205ca544281078fc1e3d00eba8404b82ea7b56c1067e3fb5442410749003b067278eb16065f81c270a8a43b260e010d6981e6006d981bb2069b495e9072c81bbe06ca81abbda654190418224403ad3aa3b03a94d9bc19f91eb0a95438041c6f076dffb65464100ed95507b67d96c11e1074e08c9ff4197f201fbe00d5425041aad07654380401950c810865438048a4acc36a60e010a8643804da01dfe2b0066d81e2c00df8841992cf150a81072f003715041)))) (cond (Nat.blt j 43) (cond (Nat.blt j 40) (cond (Nat.blt j 38) 0x1066b41d6006c9c1d620ac941a2906d9c19e92c1af906be81af107b881ee007af8ff01eb24fd57573e0a8f09e403b2a001007620204196d067b403aea1810aa841c6583a962a041d82981eb40a1f81f783fc629510a041d8283d067bc2981da7962d51b05ca9042810729d906542c1062a02dd90601072847ec18f1070002fd0d02d42e90a50c5bcc2f50b50c02ec2dc2e419ff0ac8c2b3f0668c1d36075d81cac06bf42aed00a5433041ca50abe8029508411242e977506cd01e7a079e1606acd95290ac107ebc1fad077bd1ccb06d80c94c983a041fc1c3c00a65260727b59681ec9f65b058bbfb5906416250a7a86e5d4f58ac166e62e002cc2c0ffd09909c2d42ad08c2b5ba50a83f0b85db4026150c1072dc19f44818a9441f6307c941ead06f8c1af206b92629d968107f0a9802a3e07bb01fb0079c01d2806aa59d01c3400ca946041b3006cdae3260e816a90fc9838041d1cf5dc46841de13a800975430662950a81067f002e5d50106dc81b7a00ec975041e315fa6641c1b6307fcc1fed07fbc1878ca5e64b057f58d035fa5fbc9da75a041869001fcfdcfe829428428daf5d9002a608c10798c6aae7b696815ff63172363701ae81f0fd01f81e631770a8cdab41f3f17e1b663b63d66098a752a059801eba066c000a98cfe4fe0fdc2901f5ae01fcfc81f018f806b0095432041cb8 (cond (Nat.blt j 39) 0x4bf81f0369d4a010a62108042aac0a0d0406dc804a012a07dbc5069c82bac006542204d0a0c828b43c1b70c76d95b041c7d0aaac186200ca76404012647c762479478069b81d31073dcd22d7f2074a4032551010aeac1c7f654864100d9523043ee90a0107900a952304c901ee606ce41aab0abc81f2c067b81ca8b86c95b06ebf6628106cb002ea19810a1e4029908c10ba65480419f000ca64405607bb8cd800fa4704744770f80fe0ab851b0489cd83ec1a62073ac2841d2516906f06e0ad982b3e07fac2ba2067981d790098521041d7a06cfd9075d8021d484106cc01b310aba41b2807c8c1ef907ba41cf50738d4d16b01d7d501e23077fc1a3300874210429c8420176b00a742404029d490100a76240402dd8901073ccb8c1ee92802a615810c1ef687a964a042e01dfd0b90a32f30a1c41d330a601cac28b0073b0db81a7c065f4dbc0329cd010fca738041cecca8fd5b04df02d42a1082010a1a8e882841cb8642950b0400aac03c43b50fc3a5c941d6806cbc1df2068e41ef406be42aba075a81c703ee62a951a041a75065d8da03b29ce01064801ebc0a988ddf29bb56c137d0a19c1cb32e4075b42f804627210e907bc01fa206bf81d6607e83725442410b4071acfa41a710738cdd02a10c201363436510a041ebb070003950f83a42aa843343c4380e46fd4370e10acb42b69 0x45e93c12c81fbf069c860699d0e50073fd0dc1ffb069901bb34b5074941fa10788c50abf418470c1a6f301a6943dfdc85490428b677a062061005dd3b85e1ed02afb7c1e210abd41c3d4b6779060061b6eda5a0428b4074d81d307283e020706a013c45f93b53a45e85d53b05d93a9ec81dff4ae07eec1a6e0654208041a622c2a22073e90c82b6407fd81a3f0a281bbc1bae4b007df01b965c28b23e1438067f52a41a64073d92f9da950a81074cdc946069aedf6a1681074b12c4ef2dfb69681842910b0694b646c106301eaf6a148641068992f3fb6a46410138d2fd3805ad3885b05d1ea01a3906306de50ac1baf0eb7638041cf04280ace81fec068d428766e506606e901fa6073c81cf60acf01ab30a3d8029508c10b60a3c428f70738d0a803295101074e01caeedaf95b041d3b06ae12dbb63e56c1a86d95b05a072ec197f401bac0b621080402d9090100b652406db215281dc85219047683b1d8e01c7ed95a07b1fe56c10feca68072bb61e810d2981cbb072ac1b7c06de01b7e07aacd3c013a4b113b1637770aaf9cf0329d8e010feb6380528edbb65681072dc1ca706de01b7406de81ea724b012b44dd2b84eddcc28600086213041b7d0b7620804029d8881341ea576a854a043b71ce0107285cf2a0a8136ca82d91b072bb65681fed91090401354a312d0abf01fae067dc2838)) (cond (Nat.blt j 41) 0x1c87ed5b04af5cc04b1dc818a31dfa1dbc183e7b22ae076d41af373a985a74b0401e01bb53252f5351b67f452e1b81c1bf0078d41ae006ed81b7e370073942cc02a6094100a9421041e651a2070f0283106ff01fef0ad841c3506bf87e4fdd1a428e3067c4035908c1072b81c7476972b127074c8036988c1771061f419ed0a6cc4de5ca906c10668407ee1b652f5281b21ba0ad06fac283307fdc1fbd07fb41a7c074e4547d3f8dc95419041a7d4f80654108041e2f078c52d77250424106cf01a3d43f0aca90bc1fae07ea01ab70bd07af82e8052052a5291b65215251b21ad52b7ea1ae5240a906f9c1fe9074d41af607ee41d790a0bc1a784e906fa01faf07fcc187a074cc1a7b46b06446d00eb874041891fc1aa54e5074c11b8d4f43f40aa3ec07543f43d06ce802ea1d01078dd3d428eb00d9423041fa20a2e06069eb217b52c106487b2bf66c10ba852804f8ea17252c1013e81998b6ec85a041a7cecfd98a072bb662810feca780404fc4f41a94f81a01a54f57bd4f71a14b907f981a79473069b91817074990f82822069ac1bba4bc07ea02b72461073d81af1201be706fa01b41eb207a00ca767041ef10a0fc03b71d0106e4ee00ca73205ce950a814a00c1a3b3c1a7476da85a041c614ba77d0640651828b906f074ecd72d010f830a2e1df019018c04f51a24f14ed17e1794ee (cond (Nat.blt j 42) 0x4297a00c9650043b71960100dc861049072942923074d5bddbd818a1069e418a3953a10b0429720a5b82920074a0e9c1b250ec97580419ea6be074a418690edc858056b01afb0ed97580727b69a81972da1b07fb684241015cd5a15b55b07d818320aeb4296f4e10a2bdbb4bb803254d0100c9530041f790aac43b714e01b8d975a04365d520107ca87ac1af7c5d964a041a6b5a10a58401429240040a49400c2c3b0020b0f001ee5655625681eb5615641f30609da0708c1fae079a01be906bcc1bb13a3073e094b6062dc306c9002614c016327b36e1061fc7ec18b5762007b47a54fc7b158d58159818251ef1d8070841be706ebce841b3100ca98104032a118107eb04f8286c074a81faa0a0802b72068e81bb50eb062881dee066e4292c00a7423072365d281c9da74a041f6973b6bb2f8071ac01e35391e753c1eb1e91e1481bfb0a1a01fa607ff0287c06cac32f10818787ac062901afc6e1068d9b881bb10619c19bf0e70a7803a401ea5341e01e753c5391e51e87fe53853b1e61e21e4441bfa07e94036a54812ef06efc2f14a1cc81e3e06ba41ba7379073b87cc2b7832000c9630052941fa51ac2b928b079bc1b2813712e138071b01c660a0ec1c2616107fe428790aed49062b03254c201952d61b042f254a906c13e0feda4190429bbfeca41904b95de02af6067d9dec1cb4 0x162b5eb018ac1ce9002bf100dba8304062600ec98404062300eb98404062100ba9830405fd12801888b84062143601880037259c1017f94e405fd227017f15a805f33a6017dcae805f606bec00b1881cab002b0032a51c1002ac02ea5141002a0032a11c10029c02ea1141017ac02e61181002880329d1c100280182a002c32071fc007e00ca5470405e4070c002685280099d2d802651e8001f0036908c1001e803690841001e002a50881001d802a10881001d002a10801008e802610901001c002990881001b802990801001a8029905c1008e08e96988f08dd6c418700682355aa2345ab07fdcb00a985304036a1541071f428ad071e01cb10a1d428b70afa4025d4c01068072e02936075a02e1cc20166c6e406ffdce4842810abc028ae0a1b81db806ed41b630a4b070628c506bf8906ea84fed9649048fc78d3981937073079bcdfc1bac071fc1bb3b8edc6a04de002300625a922d0a1ac1cab076d429290b75438041fee00da95604036995410a1b028ae0af8061c78d2e3aff6a281074d4293936937e0a2ac1ba537937f071e50bc022b57a0618d6902ae80a2b02bbe07298019509c10a5dc1ba4064bce816df727e9ac1b7ed95a0723b656811bd4b2364074c0022122857422a57f578222579060f81c6d4ed0a1f41c680a4a41b720a2ec2bad0aee401d94c010a1c01a3506fbc1c74))) (cond (Nat.blt j 46) (cond (Nat.blt j 44) 0x4ea254f58ac100e841fe300e95bd2d4f28ac100df5bcc1cb000df1bc81b6a00dedbc41ca300de9bc01bb300de5bbc1ce900de1bb81dbf01bb4ddc1a6301bb0dd81c6501bacdd418ef00dd1ba81cf900dcdba6cf210a8100dc5b9c1cb400dc1b98da80373873a92b040370077d40372077cc0371072b4036e07fac036c07390036b06df4036d06ce4036a07188036b074cc017a0a0a40361982d61b0401770a0a8033e06cf001750a18801740a18c033b829541a040363060e80362066fc0065d418b00019740a2f40065cd9d80065c94a006b20a4c006a60a4d406a50a5a00065b99e406aedc96549040065ad7a00164065abfb690a4100cc029b100cc41d7600cc01b3e00cbc29b600cbb6994ca410019621ba001961061f4006580bd00137064fc5a00064f89d00064f4bf406720a7ac0134064effb688641001939061cc0064e13fc067806f9c0064d82a27004bc2a2a004b82a2b0019336220019321200019311e8001930062b00064bcaf406695af019a03dc066a426019983b71d601003fc3fb2920101991f9c06614a20198cad40661063a0063e1b600b958d402e40fb76380402e217900b846a406380ef018e41bf9018e01bf7018dc196d018d81d6900aec1cff00b882d4c420100b841ab300b80192d00afc1d3d00af85c802bd073ec02bc065c802bb065a002ba070e002b906dec0 (cond (Nat.blt j 45) 0x107ec03dc2d428fa0bc065dc2e731e0005f02a751660ef0a6f42ab3282de70b7944ec4c05fc4ad4981c6d0087542044a44ac2d429320c18f04ae0ae07ca82afe0adb81d672660700a083b3f6a6810fc1c2c81c34061dc1ef10afa41f800a6e82da20e04281740f907c0b88c1e44f4307ff94e1d06810b9d02af906f8c1f03c81f230029b84260f70b8841dc2cb80b6b02b6e0ada82b6607c89207bb5d964a071f6592810af902d5082010a2061c4017307b0a9b04f42af80790e60a6d02da8079c07c06f81b818e806d1fd07ff87f82cb20ba4220b2b84c4365d4e01182b69073b80365940100dc656047c431a10acfd134b076f4182b87d965a0400b5dc1e6b074801ea207dd41ea4076ec2e7407bec1ab70e80029ae3fc0e90e0079a86c828ae17e381827076e82a6a0a8a81f7413a1e10d588800965220418bb001e680a8b02da016906bc94e81d67078e81d8953400fa8fa0fb1d85cf8196801cec1cbc01ce01ce8001a21723001a2077501d806fc0067f95b007381b501cf41eeb01cec1ef401cc01ef50019f92760019f8064e80067dceb4072db76ca5b04072b072940729070ac072953001cc94ac07313e200795cbc187f00791c92e1b292c100789c8eddb292c1007801fa7006fdca5ed40720b6ca84a0406ffb5ca64a0406fcb6ca54a0407206f82fe01bdd1f406f7b7c953a040 0x107d906bc2ba80759c283a072b81fbc3bf075b802150901075f81d45f06801ee80acdc1ee60e60a2a42b45ac1f290a6fc4d84c419f2066b42f820fa12e064d81bf9003945d44981ca41eb0a7d14ec1a800aaac5f029f30aba41eaf0bad82bbf0af8c2be50a5a41fb9074d41af90730b7942b350e40a2ac5d019a10c19e7066ec2e7a1310baa86fc3c419b812c0a29c3b6a5201002aa917a0accc3885987942c2b06be43bc2e02ea80ba98dfcdf85c42f01c6913b98da54a043b41c89002aa71780ab942db71241230c2965502e5d520116106d1210acc02fc3845bc590197c066dc1aee07c885b81aaf1380ba943a400b6d44840365d5011210b7802ba21aa0ab882e830b6f81f3a06ac5da64a041ad2f42b48b41c87cc19200fe06aac3bc1aac0acac8c41aae0ae13307cd48c04e01d28002e02db20fe0aa885cc1f6a0ab802b7c106b0032151c10610fc072842b2b074b02e82f01c05a86f44f8197707bec29ad06ba4192a071841aaa0eec8eda4a044c839400a0ac2a7f1700a79c2abd1a800c8542046981c7e16413400d9854042f02e7e0ac942a03064803a01aa60e30e0fda6109044b8a07be81c3d009802d41fc1d6e124241ef9070f0007d8829e20a7902ab81780b6a8684600a97550418660ca9538042ea5520153052813d1a14e60097542043e438c4b44ac2dc2934152c01f2c)) (cond (Nat.blt j 48) (cond (Nat.blt j 47) 0x4681cc41bf20f900c07aa01ea91e10a9dc30eda648044e42ac1ff6775005281ea613b064882d2f062a82e7407a9c7dc8b42ee20adbc2aef1be1e01f40a8f46fc02a590810a380884ff002190c010b30b57b42211723a812e0a5dc4d88b6a3b692815ae3ae42542400607a884dc18fe062982e7007a8c7cc8a42ebe0adac5c85cc036991010fda6380428bb00a863204fd8036a19415a923f420001ee40b7f02ae00a8a04e82aa81b1067308b08b84841ca3079c829261f80a807ad018a1063e41e343f11bc0ab902aa407fb86d01ced2c4d080fd0b31420778c2c02c45b45b865a83ff003c42e194a010a3b8eda6a056b44d40078e01daf13a147f3aff6a68107ac4192b0ed1673fa13016dfb25a81072881a00176066bc1f6f07fcc1dac137da65219047e01981eae0ea16407283197b52c1003d028f01f20e1070cc5c868c1f680ff428002df107ae48d42bb3074e030848c4a44b02801dd21a70accced0192b06c8c1fe3001eb80b7c02bb2074dc036595011b60ae9c29fb2781b90aacc6902b3f0e012d6be3490b9f03a4f8f176a52811419a80eb0f00acf01e81873063ac1e263e30aad82a760a0f86981cbf06ac02bac0aea002dd95010a106ac01d025a45796e53f007d8d5dc01331600a2952da1b042f80128072982e77066dc5d42b763be1740bacc2aae17f07dd82dbe07ac82db8 0x45dc5d87f08cc2a7916d12f2690bbf82bab5c5d4f0639871fd7b04720b9b428310a3e42aa10ad951cc7d84b841f406c9d1c46e29cb546c14610eda748049c428f90a6d50d0ee4006307afc2b281f707b805d0c0638c41fa46f7ad0a0b91c06b04a08c09982ae20a6e869c2b6416a505c81a2e00a9842042b610a6c42efa0ae9c28f51f200ba8760419391f722b0a9d02e760a6b01de01ee3b63b40a6c90e10ec006007af05c49064e02d650b7f42aa70aa8dc8c1e31074c84a80321cc8173223c2301bd1f82640857eb37c07ac04b02f250aeb0022f2630acfc5942aad0ed984805cc4bfc29ac7361b50a093fb254641005f06a429aa0a69829ea0b9e02efb0074206042a1d020101807ad02b3913f2459c1eb522523b0bbc02b7d0abf47b07b82aa70b0fc2e6d13312e1a27ea0a0843941fff07aa42efe0afdc2bf10ae9473680065200040254814110690ddcde1ca85fc1d6e0a9b76a1886416b41212f1c86ed5b041bef01307abc2af81e712e17d0e007a902ef90ae80d8c2b3413a07fe840afb03ae992010afc45841eaf1ff2350bba82b771287e40b7bc2aa10b99dcd8cc41feb0fe075a83f429e7726a62d91b046840401eac07ab47f48cc2ee80add42af51e41e50a9ec2e650b8a4512b12617a0bd07a8508c2bef0a39c616f6f80b01660da86480420bbd400adec3ecbcc032a1c01) (cond (Nat.blt j 49) 0x1077d2dfb552810b2e8fa82cae061f41f6c00fda57048a6e3e952810a890006707475f07206907561c07a07b0641ba2b71663be1b71c82499cbbc41fb34eb09d1400b8424048dee3b552810a7c4006407107c701c95641dc30b0c89d0f986dcad1d9058cbb1eb418772f81cb988c023a93fb0b2b8688006307061b077652701d4588ee86cdd8c1db61d09478ce80dfc1c7f001881bc1b41901cc1ec1c9a5c1d9845b0741b52b21613b91b200dc853040361d441760076ccba06b8fc492ca26d2003b5d54123f15ea018722f300da82504b808a83d95420904ffc6f4de8de41c79001a8d441bc1e0e84fcc2ca6071d80069301b81bde077407bce8080b3ec8b029f73f124186e00eda5504007206a0693c8067281b01b5c0753802dd888100b862604990fa0019080011a42203f93f437b00ed954049d42ca1542910b048d02cf42250a7c0fa9db695281061984f0010198025509c100306473b0062b300727a00723100a68287800c26000d27800c23f00b23f00b27d00f6c03ee1d0100e64cf403c600ba9530403c287100e0ad980342eb300c07bf00305c803090b865480402c9dc02888c0247e40207e80207a80244b802c1e6300a07bc00302bfe00c12500c12600b12700a0a2f002428bd00817f0070ab9c0182ae80050b0ac0102c7a0030ba9c0082ea8001981ee207b8c8c02b67 0x10020c2ad0c4014307d2870ae07807907b0b93e300607f0b87a600638021508010050ac0b65438040141b01cd0fc0102c02cec0030af0b0d40081a48c400a706a06e0ac081e41b42d4ef828ad0b3ad0b0008300406c06f0b1f42a2f062a88dc00ae0b21b076ca84a04fdc78ca942c63001a818c1981a42bc1f0be8b98823e00d9521050d80365094178406294036a1141a86d94b047c81f752610aa900065782881901801f428c19c1e832394323b40b2ec7888bc5e02a2bc8da54a04007507c07a0770a10720620650681e02bd1d8e1082810788cef42e108201))))))

theorem ok : empty (outer blk 50 700 51 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_case3Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 50 700 51 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1708 : CC8.value h 1708 = h 6 10 12 := CC8.value_turn h 6 10 12
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2765 : CC8.value h 2765 = h 10 12 13 := CC8.value_turn h 10 12 13
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v292, v1708]
      cases h 1 2 4 <;> cases h 6 10 12 <;> decide
    · revert c5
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

end OMACombCase3


theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 :=
  OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.main OMACombCase1.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_case1Proof OMACombCase2.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_case2Proof OMACombCase3.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_case3Proof
