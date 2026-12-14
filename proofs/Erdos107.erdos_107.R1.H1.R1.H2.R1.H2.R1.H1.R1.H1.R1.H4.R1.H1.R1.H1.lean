import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-! Split the case by a decision list of fixed values: part i assumes that the first i - 1 listed
conditions fail and the i-th holds; the last part assumes that all of them fail. -/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1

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
  h 9 11 12 = true ∧ h 2 3 4 = true →
  h 6 11 12 = true ∧ h 5 7 8 = true →
  h 4 5 7 = true →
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
  h 9 11 12 = true ∧ h 2 3 4 = true →
  h 6 11 12 = true ∧ h 5 7 8 = true →
  ¬ (h 4 5 7 = true) →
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
  ∀ h : C, packet h → h 6 7 8 = false → h 7 8 9 = false →
  h 5 6 7 = true → h 8 9 10 = true →
  ¬ (h 12 13 14 = true ∧ h 10 11 12 = true) →
  ¬ (h 12 13 14 = true) →
  ¬ (h 6 9 11 = true) →
  h 9 11 12 = true ∧ h 2 3 4 = true →
  h 6 11 12 = true ∧ h 5 7 8 = true →
  ¬ (h 4 5 7 = true) →
  ¬ (h 1 2 4 = true) →
  cupCap6 h

theorem main :
    H1 → H2 → H3 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro p1 p2 p3 g
  dsimp only
  intro hp h67 h78 hl hr d1 d2 d3 d4 d5
  by_cases c0 : g 4 5 7 = true
  · exact p1 g hp h67 h78 hl hr d1 d2 d3 d4 d5 c0
  by_cases c1 : g 1 2 4 = true
  · exact p2 g hp h67 h78 hl hr d1 d2 d3 d4 d5 c0 c1
  exact p3 g hp h67 h78 hl hr d1 d2 d3 d4 d5 c0 c1

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1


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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,true)],[(564,true)],[(1724,true)],[(1400,true)],[(1111,true)]]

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
  (cond (Nat.blt j 24) (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x40127087510804012a07651080400e4087410804013804321080406403fb714101700fedc10405403b72d4101300edcb30404403b7294100f00edca3040000007f04032ea54101e00dcb800400a400ea9800400a200ba9820400a000ba980040000005f0403b71dc101900cba750405c032e9c01001e8032e9941003b403ee5941003ac03ae5941003a403ae58410039c02ea59c10039402ea58810038c02ea580100306c00cb865040542fc02e6184100900db7650401c198032dd94101100d97650403c0325d94100d0b500b97610402c02a5d941001c80361d8c1001c00321d8c1001b802a1d8c1001b04009876504006a000001f040261d8c101100cb6540400a400b96570400a200b96550400a000b9653040075009765004007306e0087650040000003f0402a6108100000027c100cb6460402c7008764004028029d5101008009754004018180021d510100478021d50810000002fc1060007654604006700b963704006500b963504006300b9633040000000f04021d8cc1010008753604038021d4d0101100765340403c01d94c8101600b96250405002e588c1004008752604000000af04021d49010040076524040000002f0401d9488101100843240403c0210c88100400b9615040000006f0402e584c1008004321604018010c84810040043204040000008f04010c8081 (cond (Nat.blt j 2) 0x1007f47c02a615201007f83f5d5201007f03b5d5201007e83b1d5201007e0371d5201007d869032dd5201007d0369d5201007c8329d5201007c02e9d5201007b8365d5201007b0325d5201007a82e5d5201007a02a5d5201007988803e1d520100217c0078c7f4361d520100217b007807e8321d5201006f87e02e1d5201002178006ec7d42a1d5201006b032d952010069c32a60e01003f832e5ce01003f032e54e010069032d94e01005fc32a60a01003d832e5ca01003d032e54a01005f032d94a01003c032e50a01004b432e10a01004c432dd0a01005d032d90a01005fc6e421d50a010039832e4ca01005ac2a60ca01005b032d8ca01006c421d4ca01005882194ca01006c81d94ca01007883710ca010078032d0ca01006f83690ca01006f03290ca01006e83650ca01006e03250ca01006d83210ca01006d02e10ca01006c84f021d0ca01006c04f81d90ca01006b84f41d50ca01004b832d946010038432e10601004dc5c421d50601004a032d8c601005b421d4c601003f82194c601005b81d94c601002ec32dc86010059421d48601003d821948601005981d9486010048021d08601005d0210c8601003d032d94201003fc4e421d50201003c032d8c201004d421d4c201004e01d94c201003a832d88201004bc21d48201004c81d948201003b021d0820100580210c8201 0x100e82e594c641007dae5d0c64100aa3b72c864100debee58864100de3ae58864100cdcbbe61d88641004dfadd4864100dcae5948641006aae5508641006a3d95086410069b9950864100692d95086410068a9950864100d9ae58c86410049edd4c8641009bbfb72c241009b3b72e8241009abb725824100cf3fae5824100cebb6e5824100ac3ae5d824100abaea5d824100bd4ab6e61d8241008fbb72d4241008f3b719424100cbbee59424100cb3ae59424100793ae5502410078bf995024100783ed950241006fbad950241006f3a9950241006eae9950241006e0bfae5950241008a3b72cc24100bebee58c24100be3ae58c24100adc9be61d8c24100bd2e594c241007fbb72c824100bc3ae588241007ebb71482410049ae5508241004939950824100ba2e58c8241007cbb72c424100b93ee58424100b8bae58424100b82e594424100582e5504241004fb99504241004f2d950424100ae2e58c424100adae5884241001dedd484241003b2d5084241003aa55084241003a195084241008d03faa6201008c83f6a6201008c03f2a6201008b83b2a6201008b0372a6201008a83aea6201008a036ea62010089832ea6201005f432e5d601005ec32e612010088036a61201007f832a61201007f02ea61201005cc32e5d201005c432e552010088c3b6152010088437215201007fc32a15201)) (cond (Nat.blt j 4) 0x1010abb6e5da41010a3b6a5da410109bb2a5da4101093eea5da410108baea5da41011a49fbfb61da4100323b0023a8011949f4ec3b721da410118ca83faa1da41011849fbeea1da41010fc9f3aea1da41010f49eb6ea1da41010ecfcfee61da41010e4fc7ae61da4100e8bfb72d64100e83b72e964100dfbfb72564100df3b72a564100debb7259641011b3fae59641011abb6e5964100dd3fb72ce4100dcbb72e8e4100dc3b72a4e4100dbbb7298e4100db3b7258e41010fbfae58e41010f3b6e58e41008c8d9bb71d8e4100ec2ea5d8e4100fdc8b3b61d8e4100fd48caea1d8e4100cfbb72d4e41007cffadd4e41007c7b6dd4e41010b3ee594e41010abae594e4100a83fadd0e41009fbb69d0e41009f3b25d0e41009ebee5d0e41009e3ae5d0e41009e0cabb7190e41009dbfad90e41009d3b2990e41009c8fe3ae590e4100c8bfb72ca4100c83b72e8a4100bfbb7258a4100fc3fae58a4100fbbb6e58a4100eb478bb61d8a4100eac7a2ea1d8a4100bd3b72d4a4100bcbb72cca4100f93ee58ca4100f8bae58ca4100e84ce661d8ca4100efae594ca4100ba3fb72c64100b9bb72e864100b93b725864100edbfae5864100ed3b6e5864100afbb72d4641005cfb6dd464100ebbee59464100eb3ae594641008b3ad95064100ad3b72cc64100e9bee58c64100e93ae58c64100597add4c641 (cond (Nat.blt j 5) 0x1017a2596cc6c1011a1952cc6c10179258acc6c100ff150acc6c101782596c86c101182552c86c1010f9952c86c1016ea58ec86c100dedd6e98681010b9d0e586c100fb950a586c1010a9d0e546c1010c95258c681010c152588681010b9524c8681015f10a1d4681014b50a194681015f4ff90dd94681015ed09d94681015e4c9d9468100ee95098c6c100ee1509886c100ff9518c8681014ecdce1db2c2c10148d4f2d8281014dcdc61dae82c1015d2596e82c1010b1952e82c1015c258ee82c100cc5d4ee82c1015b2586e82c1015aa596d42c1015a2596cc2c101082552cc2c10159258acc2c100df150acc2c100fea552c82c100fe1952c82c1014f258ec82c1014ea596c42c100fca552c42c100fc1952c42c1014d258ec42c1014ca58ac42c100ec9506582c100fa15259428100f995258c28100f915258828100f89524c828100f815258428100ef9524c428100ef152484281013dcc9d94281013d4c5d94281013cc85d9428100df15058c2c100de9505882c100cc1509842c100eb9518c828100eb1518c428100ea95188428100ca10854c2c100c99085442c100db1054c828100c89094c428100fcbfb72ea4100fc3fb72a64100fbbfb729a4100fb3b72a5a4100ad8fabfb71da4100ae4fa3b729da4100adfb6e9da41010c3fb65da41010b8f8bb725da41010b3fae5da41 0x101a9d5d1d32d8e81015c9d3298e81015c1d3258e81015b9d32d4e81015b1d3294e81015a9d3254e8101ac53ae1dae8ec101bba596e8ec1015925d2e8ec101599952e8ec1015829d2d8ec1014fa5d2d8ec101582952d8ec1014ea9d2d4ec1014e25d2d4ec1014e1afa592d4ec1011fdd6e98e81014c9d2e98e8101ae25ae94e81014b9d2e94e81019d52ca1daa4ec1014aa5d298ec1014a1d2a58e8101499d2a54e8101491d2994e8101489d2594e810149152594e81011a6dd798ac1016c372f8cac101a8ae5b8cac10118edd78cac1018fd1de1db2cac1011d61cf2cac1007d614f2cac10188d1c61f2d8a81018847c6172d8a81017fdd72d8a81017f6132d8a81017edd32d8a81012a153258a810079e172cca81018ad1961dae8ac1019a2596e8ac10199a58ee8ac10109dd4ee8ac10198a58ed4ac1018850ee1daccac1018fa596ccac1011d9952ccac1018ea58eccac100fedd6e98a81018da5ae94a8100fddd6e8ca81011b19528cac1011a95298ca81017bd69e1da4cac10119952594a810168e1e58ca8100f861658ca81011815258ca81018b5795da10ca81011e9d0f2c6c1016add72d8681016a5d32d86810169d0b2d8681017ea596e86c1017e258ee86c100ee5d4ee86c1011b1d0ee86c1017ca58ae86c100ecdd4ae86c1017ba58ed86c1017b258ed46c1017aa58ad46c1))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x725fadac101e8ea5fadac101fa97ff61fadac101ccf727a9ac1017f5cc771fa9ac101def65fa9ac101de725fa9ac101ddee5fa9ac101ef97cf61fa9ac101ef17d321fa9ac1017db69fa5ac101ee17b761fa5ac10036ed0026ee01df9ed17a61f72da8101ec979e1f729a8101ec17961f725a8101eb978e1f6a5a8101dd9d8ea5f2dac10045a000336500dca800407717a75e4a87cb6b0400cd840372600101db5e8dcee61f2dac101e856e61f2e9a8101dfd6de1f2a5a8101df5cd661ee9ac101b9bb73ed6c101ee2e5bed6c1015e7adfd96c101b8372bad6c101afb727ad6c101ec2e5bad6c101aeb72fa96c101ae3727a96c101eaae5ba96c101ad371f996c1015a76df996c101ac373ad968101abb73a996810158edfa9968101ca6a72d968101c9e9f2d968101c965f2d968101a93b73ecec101ddae5bd4ec101a8372bacec1019fb727acec1019f372fa8ec1019eb727a8ec101db2e5ba8ec1014b6dd7a8ec1014aedd798ec1016fadd398ec1019c372f94ec1019bb71b94ec101d82e5b94ec1016db1d394ec1016d2dd394ec1016d2d9394ec1016c1d3718e81016b9d3714e8101bd54b61db2cec1016aa5d32cec1018c5d72e4e8101699d32a4e8101ade9f2d8e8101ad65f2d8e8101ace972d8e8101ac6572d8e8101abc9fe172d8e8101ab5d72d8e8101aae932d8e8101aa6132d8e81 (cond (Nat.blt j 8) 0x5e7d78559dd43b4cb175da9e65b043f6dd2010ca954804fc8fa3b6d84241eda610905f969d2d86c174ba61a043f6e9e0106093b6ea5a41674003f129d0fd9fc99ca6f04b552300e6535058d1899691efdeddd258c681749621a05d258ca81edb631907b6d886411ed2797a03398c842410119448c3d11fd0dd9dc8ffb6d94e416f74fa5342d0b1ab8c0ca740804329d0a0139d2588281742961b07b69d4a4137b6d8824176f270e6521090421084201010ec3e43a94ad0b59b4ca51d48d528c3f72a2014226a40fdc84804032a108122c84a963a05d6a58e810fda74804210c420173dda7e65b07994c424100380fe58b43f29d2013f42c8910f11e03f6e6201002ff72ffaac101eefb73eeac1002edee772fb6ac101edfb73ee6c101ed772bae6c101ecf73ae9e81019ef63ae9e81019f323ae9e8101eb773ae5e81019d763ae5e81019cf63aa5e81019d323aa5e81019d2e3aa5e81019bf71ff9ac101f876dff9ac1001834669d87fe6b04077dedcfb6b040664ed7fb6b040665dc7fb6b040060b198761fedac1001869eb9fa6b04063fdc7fa6b040060998e21ffb5a8100182463687fec6a040060898d21ff71a8100182063287feb6a0407fe63087fdb6a0407fc62e87fda6a040765dcaeb6b040763dc9eb6b04062d761dc7eb6b040630da7eb6b04062eca7eb6b0407a7d97eb6b0407a5 0x5ec1bf4b8418ac0069432595201240325950162cb97e65b041b5c94195be418a895ba63a04af077ab602cdad00321650b042ad9919a2e5798ec100c96560432594e010c95328041a404eb1ad17a17c577582cce4d184767f5f75a157d0065201051f9c060c5bc14a0ce89f8346274018c8041060d805aa220076321807a8c842410069d39418a81740ad00cb84204f43e3ba18b06580bda13258a810a64149c580036e9941060dcd83a98c864184ba63a0404bf1a116e56b1caec02595001242997e8f88eb96f9a816b96a8cf102f445b903f715201060a818721bfea63209054c9842c12a37a0012e85f05e1ee5ddc5a4ec1598025951c133100954250402550d4107e47f7210fdc988041f9fb41ec018840c1eb62109059d8ba03f71d201132ea621090487e3521630b05486582c163c5fa5f632e00dba950613258e8100a632505acdf981862532961b049d1dc4013a75a962a04bd9d060fdac004a91380710f02003f6e9014b0060d01e97c95e14f93c13891e9c6ba1a6db9e65b04a8403f6dd016ba6e44244203fe3fa376324501a4d7f932c2b822c0fec748041a9ef81833653210905f769d75e63b04016077d1310690720e967c476332bf6e6810fdb9780459832a5ce010ca974807b6a58e410097431048ebb6a50e41edb63090530ca9418050658c28139fac04771351260e06710be)) (cond (Nat.blt j 10) 0x45981853fc325cc601015dc213f0ea07f015d88e089489c3844f9c899d98e16f96e8ab83a1df18996d1698ec0ca8d881d8c82010af097bc9bc183e0610028032594a014770c1d88420113767e0b0002b0384f8418a2015c08c8884299e902ed4f9f804e00326108106f5ff5ad4cbd4389695ad58ed88612594e810c1833975ba3b05ff1dfcb008b95b07ec4d0bc82dc18254ee8ac1eb6532907b6d8ca4184c953a07276d96810001d4c8c1066b421cc820100182865d4e586c117ad8c8641eb632090402d8c941062d13e42b018b20f600ee03d818a9061d53e93d13595007fc7b81938755b418f20737710a852b7ad066e418aa061d81955cda8c6e8025d80c1241873121321760b04d0ddb4cd43cc2e01edd254ca8106903ae5d4e41b97ea5b065ee94e817fbea53209040064bc182f1b162067a56a00874310419b1008732604ec8186b0097633053fde84f071007632005fcc325cca0120325d0a013285b23fc006532305ef03e9fcbad8c4241753960b05ca58c6814e008721080400e9427631a05ce7a98c4241eb973190421cc4201006817bd4e53c5dccbb45c9db74a05fdc01b04eb7270cba748042ccbd0094ba63a04ba1ecdedd0a5946810be72feb97519065ee99681061aba9944241006ec18320619819750644e776913c2a50c96328041985dd8202f420069825ef5313f7069 (cond (Nat.blt j 11) 0x7ad4c82413a00b416506301784a8c9fc6a16a48904b06a440678dae58ed7dcad52fc18ee0ea1341ae068f418faeb53109043c06953805fced0e8baea596416805be27c2a02231295ac060b869569869850e71310f20eb068e8192b063dc1fda7f008491e8151330619c05a50609c18a20f2346a1361687aea58641eba9609045a12ac680c17634e016e89e09f07fc4956a0182a1a21a306c1a17206a666c1cd806901b55f84061feea5d4e410ca9728044ec1d802795b726617f33d1225a50609c2add4e58ac106d07607806e062fc192b123070539621a041b802722760ff6666a06fa1f917b57c7fe5a2060901a300648418ed2002e5d541060f1f9c18627e5532960b050c12881877070177a75b63b045f0c86582c116b2d5d032a4ca01ba9e63b04026b26f0639818fa0f863f6796f31f21745757f757b7fd72714b24183c7bf10187206b0097533045dea56d8ec156f1380003ae55410638818f6068949eb9532904512516d16916737e36aba9e65b043fae9e01001b82cc186ae6532090402612650ee5717f316a061b0182e0a9653804df3ad4c86415657b31240a6a97b53b0418ef072eb6510905284057e26022f22d1e30e956c7ee16641698192a0feb988042cdec4807d396b419646715f327b1ac063b018be131fe6510907f994c24100db97404187b478edb65090435af3018e6 0x12fd2266a523a3250c200bbc198fd0186467c00bec1a652ee2246a323832300a9655041a6000a9633041aa706a9402194d010659c192306a881d8c4201a95310904d00feb5507fad4c64160183c6664220db9a94c8424147316f009dc19a9003210004ca18c68112112afe5320904dcdcb18c6810fdc72804ab803a94c4100ea6350402ee17700eb65504bf49e8ef45e402ec62a2e81f15f2061d07c87cc5d42b4182e601a6966e20bc19a98f8894fe9ed9ca9bb0db82d8593ae4c824184a932a05d6a4ca81064e04068a5a84196a063c3ae54c241e53210904fec7a87903fc00b21301745281e900b949a110699003ad8d4116d666fba963907aea58e41a96b53b06ea58c241ba9631906ea58ca4100feba6041d83faea2017f26b466a0a61340eea594e415c18e26005f82b61bf5e0061887802984913f04168eb32109041928a75b32b0400a41baba96219044c802b15f32b523813e5e10618c6ec2946e9300eba95043fae5e011ec00feba405fa0b08dd858c28dcd9af1a89a062d58645cc2b80067a82fd6f4183f064f0192821cd5aeda8450af00763220438025c5c4fa02b0388056a5fad6c106d062c4b00183b3a916eba97519044a97b63b0419380bb06b4eb003c43d02a5b88e9aa5ed96c116a01798aa0ab04c56d06b97f002594d41ba9650906a5bad6c10ec136062b019300a4567)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x1feb6319046849632a05d658ca81064ec192b066e56b07e09b406a73691f224bd1ce5dcdfb5af5bad9d418f726f677064d818b94a1090b43c459403353686a636426d26e26f207c5ba9af1fb052f3359d818b84a0feb653904192806084e8c4d818a935dc55cc193473766d063bd9cc18f5066f89c83066b8014c854116242c0f41f22a100c34192c38066a063b0032a588126b26c12027c067b81966f653209043bcb064a4067f33d266667063a499ce42b1f200ca7460419eb065bc40ca9638049a09e019a606589f95dadad43b10ea586811b0064949a461c033d33967b32a2909c7a4ba803fad9412f91a32621ed0679c6fc4ec19b3261662063907959a18f867e27686b266a1a61ae062b1fd95a0de099c4ac187efeba969049d83a419a2531960b07d94c424106483ae7d96c100b90bd018e52780ab44187b061b41a2a97ba63a045e859bfa99464157500cc08e5ae09b4ce030803220754fd061ddcec067033232e2376b626b33600a9635041ab01ba2374402594d010fc17a0065313055c4197606690807c0700725fd575ba93209053881e06f0197d0818b02bb26906b07501d7258a8175c932a06a5accac137afeb32090403282f706a94aa5bb01a731b1634062d803aea401061ac183d7a96f56a34a33f90f90f1268932ba0b046c8032dd00174c932a05d2e8ca81377fea3209040 (cond (Nat.blt j 14) 0x123e001aaa0668855f7066c0ad8371d0a014e04ee2f3feba6590403b63b2066dc1a33068b41a6106dc1148196806591ba8ddc18f42396bc14197ffeb651907fad942415f02232bf2b70063101057c419aa2b076d4ad1800659019b3068f41960373235064e8b066d5af81a2906db08d81c49b7fad842413bd2b4112ae9d6d86c12ad19d0ad86c11c600193c36f6ba0658126403fae941063c7fa984241069fd6d92d10a5d4681c9eb74a0437250a01004d92b93069ec18ec00e9ce8cdd819fe06d843fb2a2010fec98805869300eb63304387adbf8ec1feb3219048064d019306b63630638003a98dc16a7064a46065c819625e32a422f16ffe321090419ef6fca75e32b043a018e3ba9ea7b0727ae9e810019b736b0c1afd067cc1a2706cd960b01019e70668c29452c9fc6d019732794a847c6ea1c18e00019b4066d8da894002190c4106bec6981b361a7067c41a2506cd0b502bbadbe96c10679019a00a2fa5320904727b1ae1b01ad065bc19654a447a6e60a974280418bb00ba97507b2a5d641475062cc9c99ec06b237437006ab49e87f49e49eda80192222a0a951bd9ba1fe0cbcbfc689167630606cb819ff067ac427adbd4ec110d065e92afd4c842411a32751aa00dc47e99f419724371f41fd6c0064c419610c41475b2066fc9cc7f8036f13f433160feb630907fad8ca41 0x1068c71fad9681c7eb63a04014c40412e60dc7328059aa5cc84241fb6510904192a0dc9738049e7727edac10108419a9069f01bbf0a007f068993acafc1c1d06006bd002e9d5c14fe065a05327273f632109041c019ec2be06898a1b1066af2bae5e81062a3ae7d8ec11b0067f804e60c02d94d4106b63d2fc068725064f4fd82a53ed4dcd81dd403fa06984015084410680e2078067b819e6066f91945d7f9948641061c0a436081aa522d6e84f806c33d06ef03958a8196e003067fa5d6d8ec1065a8cecbe41826010941a7006a909f6e94c864106806ee01a9898bdca065a819682b90e1975b61b04cc037294e012c0329d44142a751a0403ef066d018673ff066f12e41a6a069f81b81975700371d1014b2067ec19f527606206ec96e01916d14cad86c15ff2f00fec428072badd281069f019612b0c4eb53a042dcc9d0cbfad442410dca428050aa5468100b9513040069801a7406e8c9b298c842413a52eb065a91c7ea65a0589418614c19a80019700679c1a3d069c41ba008ba48d53066bca8419e92ef4a64ec065a01ab9321064a82b004ab341fc9066f0306ae06224742a61b0403b200a65350432e98e014e72250618c19e4064c4994b818dc000ba61307fae9864138be49881960067851f804a34e500ba742041aaf4ee064802884d0bdc02a5d081064f4447b2ba066faea584241)) (cond (Nat.blt j 16) 0x106cbc1c3e00c974204ad01d4cf50b81dc40c5c4690aec1aaa3a6b532109046b07896b019e67f0001bb04a50e73ba6801712eab653209058941aa2177c75eb3b04047b47d4794770feda88044a43dc3e03fb6620107706dc90a10b90c10b019fd0689c1ad3da9eb6b0425603340e306e6b8063c81f102e45b242506c001ab606ac91e51d43d01b7042a45b066dd08909819fb0f542e2a5070d4a981b24008543105b2ae48214c42012b23a26b3349066ed1e475af11a8ee994c64106bfc2f43299520176100dccda82eee98c82412f775ca63a041a750018c36a5d2013fb1e82ba063a0006df10f93063c41877732ba0b058cae82c163b27d069925cee86c1362066f0043aba96519058c819ae061c8012b57b3a20dca7480403f4067a433f253175c963a04c802bc1ae506ab5a6a4711065a0ae004654614340e03f60e13fa3f24385c3725ca01279631ba0b04018c40c106393b2584241463360ba6310904cf42a55c94a32a7adac13e8065f4006dac1a7700b763704fc81ab406ba0196f003210104197073036dcc84241067f00258c9012a126a3e52fd0dc954804bec9530904025d4c41069f81a3ab653109045c15bb25394ec1ec96509042b1085942c100964200404310ad3e606aa01beb06fd01aa633433c12d8c842412773263bb0dc974804042e3bb066c02a8f8d3d13b8ba01aad (cond (Nat.blt j 17) 0x1067955c402d8c0c1621b30b04badf94187906eb81a613f21f400e56c0dc96580406f6197c81901b69ba321090559dd728ca81001ab8009654204d82d9484241061dc706d902f550097523072578cac1174001b2b06cb53845e41c731f806df419ec1e332406bd4bf81cae2ff73406acccf01f81874ec963090725ba8ec1c96eb3b042b14dd8c28161f88c91ca594681a65b31b053b818683fd65ba31a07fa8c4241011e93b42a5952014214b90a110196072acaeb65a07b298c641399e0006cf01c7f06ce8fa1d2a58a815819f0ca6eb3b07b298c24100feb3505ea45881b72ca6e32b05d2988681012e81afb06bdc18622ea071e8bac1b3506713906688b1bf0648019ac4e206c941a0fdc029d4cc14ae0760dca7280418a4eca653904029950010dca54807297acec1feb3109044d9ac58edca99468174a652a04bac1b2a7a9012d12c01bf406cfc19ae060e04bc4c01aff06aec9212e0fb52941b57a3b2a54641ca9eb5b05b886e8ef4a066f329394ec1ca6e53b04395d298ca8142a631a041b23001ae806fb41b3806ad2e54c824106bdc4cc1c2d06c8c1c6617a1b220ebcb903d55f0547fc96eb5b0725b94ec11b2fe5310904047706bcc1b294be4b8ea5310907fad4c2415b01e67f4067a80474106bc7956bc19e97f3001abf4a44a0473431068983fd0d44810e4182812b070941afb 0x106ab81b6d0fc62a001b3256006bed6c44eddd41a69eca961904fb02a58ca0106da8d9989c04e92b4328341c30062a8e06a914f41af85ae138662066a8de51c4009e9c406c9800668bb258c641294d8006e954c41ca0066d0599397ad948641275067fc99cde46a875e35b7141bac00965310418f83aa07906389f264069f90ac18e0203b3aea54e4106a8c18bb470076fea6539041d13fc1c83ec052c2bc0b5629dcbfe5b0402a92fddcfeb9a041c2452d061fb73faea81069dd4c181e30a96528058ebb2594e412b606e80053406dbc1b71071bd4946f41cb7362073c8d8c1bad073c02f02e8025d8dc1072d018b9447a07a878c9cbadbe8ec11b223a07e1b3207b89a3adbf96c106df81b3afeb5329042a87856c365f94ec143436736972cb31a04365d0a010fec728058c16c91bc5dc05294fc06e901ce71a806bf81aee76f7f543006efbe8c842411ad3ba06dedae818a8069c09e4306ab919d1b49d65d6ccac106acc1abd060c4183f069a404f9668678c75e32b0403ad89413e2feb210905d32c86810148d4954853fc1b6006cf93d06b01ca606ec02a419ff276062a41ca2072901b7c072fc2a86c86806842ad2c92e12d12e92d81aa706ac41aab0da732804029d0c410a00666fb2a58e412261f00698018a2228441b77425749652a06e4c842412870f43ba6721fd145fdd32cca81))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x10750730ab06ba45f568bb25d4e4106cf0006f881bec57852c3b507594ed81c341ad2401d084413be0dc7418045b01abb06adc187b06da03fad5201eb6530907ad48424106fbc1bab00b53250419d9bd8ac1a3306df002d940c1170016855f41bbc524228074887f07f5d28ad4418ee4ed81b781ea06db830658c03ae5d4156322a626062d01901abe06fac1a018b806b901c734b12018c0361066071a44f018e3064f419c8a41abd062cc05214a911ee8bb0d80194cf819e2071a05c01c2b0638bb25d464106506cbc1abb062c4006bf8ebd9898f07941bfb7ba17233c001bb84fe1241254a6eb6531905ed819b033a6b20709c1aea53d3bd06cb018ae06ae018818b206af81c6d4ab00ba65204994006be93ec1c2306d841b397ba4c3062901b2633206ba024a37a4069e019a23fc13306dec01363aa069dd8f51d8780057657206dc41b377b8453d41b67006542107b1908641072fc1b7f067a019ea067b81b3d06bd93dc1bff1ef1f0567144cce9c4d18e98d1e890b86f41bf31ae47316a06b93b1d4424132d1e906c947ac18a706ac50f818796ccac1afb06add293a9fd96c11e7c9ea74a046b8006eb41ba906ce53cc1bfb37c0f90fa3ab47b201aae574061d9806be2e9f996c118032a5c0152f00ec975047e3b1d4c64106ac01b6f070fd1f4fc10ee986811e0004f1dd81a6a2ed3ee (cond (Nat.blt j 20) 0x419390bd001dae071ad3dd18c05f35e15ef06926eeca9659042b09b82e54ad79461bf4fa076b01c694f5461017c41b392c193b0b8001c6534f94b84233c1c05eb07190c3e472706cfffad94a4123b063f03074d81b3a0dca8480549803bd849652a041c624ee43a27a06fb09e405b85e672206ce81809943064d01a7406cc8eec1da4071853b4fb8c92e5f94ec11018fd064841b270b1016d97a1e2647203aa0af335069d8372612011b90af3b806c941da1070f96f93a8facc842a5cca01c97e53b0405b15b25e45e006a881beb27e4bf1e6695a49808fcbe571c1c6918e982ac1cae072b16dc1928ec96529042ac3f01b212ca5ba07ceca9609041b74ec9752904025d49411b23bc016b01be62794bad9482410718c02d94941b65ea2b052dd584bc6d97a8ec11bd069e419730f4301b2b181aff0c24b13ba3b9062cc1c6e071b11992c005a85b6408d4be42e42881af80169d6d4f234eba962907b2a58a4107f06bd405a50669019324e765ba32a04ad3fa8c8641062b01c6707197fa884241749651a0596e88681015f96b15f52ad4d4b94622beb97529055c81b610638c1aed0770639c1af3072893817072015f16a95ec1bb54a95332e3108a41bb1070d4014c80810819650ad06bf4d9d5c01b3f063841aeb075063941af1072812f95070015e96b003fb2d4122736d072071d55f818ef 0x10748939c21cc8601fa52109041933fe5210904c81cee94a817f7072e36df94ac172e84db73a04372102017c1861258828106262c5aafea6209065ee98a81018c58cc1a327be073ac19bc57406b9818b21fa066c81d37072e50990959f15d7faa59641fea531907fa948241141ca2070d83fae12015a9974a52b041baf46897ba52a05a64187e064901cf101d9c1cb284ba53a0612e94a81072c81a14f94c42e98ca012e906eaba9bd4ec15fc018998958c81cad07542d0728c1de0074c403ad94c100e965704da819c30ac00fedb50571ba2e2018c18b81941cf5072a41c50a41dbc3682a00672a1123066a81ce3077a41cbb268feb52090530d4e9f0670eda848041974064e15ad5947a81b7e1c4018ac50669c1d7943eea59641346d7b6a5964111bccb8caf4258c86012e42bd531001de707291a530070b8af0aec0065a8037210810dc84180437210a010fed848055adca86e6a5ed4ac13e6849721a06125cca81063ac1865072e005f3065c14dea5b2d6c106d8400bc52a3c05fd07680d85e84abd8951e4ac14e9490fb9584a962a05fe005ed5ff5ee073801d49eca2486230bc32537e1c5dc03fa55410e3dcafe9b065b2d4e815ed5efa6cb53a0438819fb47384a632a04cd13f405e75f906f27567b1700e05ec00ae82c94806141aae017957cc1b49c8637706cd42fc05f20cba848049)) (cond (Nat.blt j 22) 0x41d2284da63a0613694e8153a621a0769bacac101ac1a95ad08e12bc1d2d66f0af23c66984d973a04025cc8c10759c0194c9411bf07489c06a841bf7070feea5d4a4163f84dc73a048d9accd4e36343f423884d963a04986136a4e81141bed63823b73ca62a041bb6062d2e9884241074f869d68b65bacac1019e81de9a93cb2b041b7a653b20b04192b074a0843cca9532904007489a9d9d9a852634070a401950141064e8d218c4380c06fa9aa07073f51dee994ca410065305048c01d2362d753cb2b041be1069bd9e88a01c3522a4360da954806ea54ca4101a819bc606f90b1d8ac2e82a594201b65321905ed91bc9c01e38074a568419601fd0c19ea97cb53a042e19d019b306eed6c0067a67622222162f223188b50ec067b66a67918325942016250b4075b41a68067a0197600eba600594ee8ac11fe6377b046906fa01e320748c1cef57b064e8e88365cca014a0019959901ceb0600b346b7c1d3e06f901bba075a419e45ab0fe15eb82a119c1be60ec438078c01d21073b41cad63932357900532030403a995c15a537e53fa9942415c0661066bdb06ed8196e067801a6006bd01d6506ec81bb406f801d3a075bc1ce70af467077f01df8072f41dfa22806381fb01ce53cbe858019e82e60661018b2fa5321905ded600db842041c6506932606c6355b34ee33b018f019ad (cond (Nat.blt j 23) 0x4ac88b406f36f47236a800ecba3041ba606a801a20378065d0aa926b7072c13d81c742245fa170d96ea3b045c006fc003210305a91bd87a88e88b41bbd063f418a7075c09afecc842410ca95abf6a7acec1072950dc06ed06df99c5da0c872c2c1071edd770ca8101bd5ba9a901c396f2072b4032a58416a50ca849fc1a74975cb3b0432eb5ef01b9dbbc1caa078d8aa47e17b8892a5b2cec1075981bbd06bcc8901973a95b32b041d406f36f7070e59e01bb7fba653904365952016262796a6071fd1e4a907cd7a6996ccac1d96eb3b04fa406f06ee6bf07b07acc1a85bc1ba01c1b6e073075bd2b5588182867b2e212a4e107aa818ae5fb5f32e626f07419b9da9c1c2e070999e432994e0107d081e5ab89d419eb622070cc1a2501af53f4192e327651ba0b06e994424106db8cb006e56ba12627c4ef272064cc9c01b6b01ba81d61094f12ed9d449006b86e5075801d7c676071ac9afed94ca41593e81c53841dbd1f406ad81d37070b003eea541201b6706acd8e98e17e97f8194182d07195d7718a81070903e9ae41d2d621cb0b05af258f2cac12af84a973a057ad3faa5b2cac1739621a0406ba6af075cce1ec074bc9892e53c81d3766d0718998d9e41db72650b966f0719a1369ce8100a75230496e21f773a962a057d819610638c1be96ae06eb46ddba63cb2b07697acac1 0x127a001dea2fa0e51c0760761075e4dd01bc1bf406d80f9819e2621ba0b04c9418ed975ba2b041f81a68073801e2166466563ba21a0765ba8ac11bc01c801cf90053212041dbb095321804214c8601077f41d6d6f7073b1c8c1cbe6ed072b9db13c12b4bee17658e810c3a0b0729dbc8be042f70bd069841dfa63d63ea63b21b042f49880736077e9bd01ce96ea067a4196b065f41c6b070dc9842f81df80bc072958f1bc02edd7298a8101d95d85cfdcd01d81d6c367075a03c1bc81ce76fe07a8c1dba799a01eff341be100b632307ed8c8641632ba1b04bf41b3e06da9bb5d905f2e98c8641849532a04bbdba41c7e174a95cb3b0599c42e41382e684da92a042f419e8067f81c3aa92cb1b04072b06d89abdab58cb2c6c1072e5d7718e8101ce55071f5cec85a32722646e41733ef429427477ba932190418ec525085b806ba0df94c52143d42f2a1062b44085210804072472f06dbc1b3106abd94acc6c12b9095210804ae9e0b201c85cb9cb1ad5bac1e2906fb8192e062e019be068901a200789c03ee994106dad0a41c2d19cd59a8595c884e04ca98b2c6c1962cb1b048d5998ad04a369bacec184da62a0407286e547709ad41c6a160581e743e201ca5bf0032a594163d071d8ac048cf8213658a816406b5072a9ee8ca9aac8003210504be08a060c1c6b35be01de42ae4c32994a01))))) (cond (Nat.blt j 36) (cond (Nat.blt j 30) (cond (Nat.blt j 27) (cond (Nat.blt j 25) 0x41cb33641b812ca93c52b04d944c007b97ac76007ad1f85bd87c5b94a064f4032a54c100b5203046a5fac1cab7ae0f801ed9ea5ed01e3b009652304193306e9c1cfdba9652905ef1eb5bc47b1ea612994e81a65cb2b041ca606e8a54ec82c133a84a953a07b6a54a4101e85eb0862a079941c7673507aa41db9076d40194c80152b4b206d9c19350096525041caa7b406eb01cbc06aa1ba65972cec107981e81e8a9972cec16e50da654804cc9cf01d3320d98bbdd29946810f6066b8a98077a07ccc183906ebc1ba7060064bc1dfc01de44d41dff0bb076b41981e3d7c1dfd1019f06222e3061f0183806c981ba6073b9eb196cc86810b80af0ca65180407a57a1776701dfa1eb077d9e078e81dae3a9076a9d801cfb72a079f81ee506406e8c432d32c1a073a736074cc1d2d5a9d72cec151ea8afd8edafc1a2a072b819ac072c9ddccfc1c76078dca803acba03c217698e8101dcddc5df41841ba00769dcc41d2673d073e01aa0fedb329041ce740cfa16a58e8169cb4a1c1a7a078cc5081d3477906ae01ce06b501dc01c210a9975db3b04dc803b65d01073f59d0a0bb6f00ba01db41a7a073881b6afba9629042f1ac01cbb01dac1bfc218cb2c2c16ec85dc63a040768581b75075f01aa307494287b67edac1fed962904da7ed884241fb63209059a81a6d07898076306d801b720b16ab (cond (Nat.blt j 26) 0x13b822c7e2388a41db9341e3a078d802d94cc15330096533041be1060d41826eda953905da418211437335fd23184a652a041a2d0a2071a407fd061521b30b045073ccf982a007fb076c828c1f6a07a8402e548c184cb52a05d2a54a8172c3e20a4a7cb52a041cee381aa206bb80060841b657f61b27e02201fd00da84204eaded41e2707e858d41f6407d5c1f6a7a907bf41e7bb953219057f81c8d060a5fe9cfbb6a54641da9eb5b07b6a542410097513054a4bc0025940c107ab54b98434061fb6a794ec1072be4cad46c174a932a054d0ed9c801ae3321b50b04369c8601a7cb32a0407f71a47b21f237f62807cdc1c0a77c079b823755396fc5e62e85644c3c407f637e77b6ee0d96328045f112e601f8dfd01e7d7797af201c7206600653270402594c0160ea81ea3068d17b43074e07947c4de87b4a165632b51b04d42701efdf85eac4071d01aee3a61eb2007e056c068fc1d35071cc07bd7bf77377d7a900edb63041ee607a881e66065667781bf307de41f751a2581e760798ae54842410095325051301d2b776081ae91ea074c46f807ea06ca9eecdc879478a136d8e8113b5e284ca63a04584cb53a05cf2d4a812b739fe365bad6c1072ddee84e049007b506f81fea98ed4ac1ea5210905f998ee94a8106cc407be7b17bc77b7b9fca9659046fc3f2a120100dcb55041b2b0fd 0x10053213040254c90107ad402594dc156a5a597acec107390186c3ed060c5e841dee060e5d698ca810ba13a0bb001835061802f47c41f3d07e901ebb07ae4b0a0801e7b769081e6d079a5556759306fd8186a060ecfaddfdfd57077b1b640060d0a07ffdda01ffa07e8c7c02f01d93d0406d841da909ad0d060e1ab1df018b1001833073901cf8965cb0b05de8183600183c07e807b42e41cc1ee91c1ffc7650c1d6406a881f393e77f133f102072f89bcfe81c80060fc183b07dfc7b02e01c8607fedd90f99fc01ee80052101041d6206a80cf4207ad4f99fcc7a8457a07fd41f37079841a01fbb0619018353617790623f906400182e579062f4efa9f2d4e81073b8af418c1b2406506400182c56707ce81da106d3b906eadab1ccd9981dad001b7906de8182b07de879c2cc1b5fd419c307ce41da053d071901baa06ce01fe40798d4cae86c12346251ec231220073665061bc006de018361e50b107de01ac1941fef07cc481c1e61582060b5a85dc41baa0629818646314e9148c989d5e81ca2060f88eddcc9b80060a02c06079801ba507ddc02ea55c11e3069108a403ee95412f1fb53219048ec00609018310ac081e3c06e841c3b07dcc7801988c9da0bbc9a48e8ed1ce18888d849c00608c1bae06fa8299dac182700182d06dc418221be0aa07dc4191e07a981fe87ec07ca81ea8)) (cond (Nat.blt j 28) 0x7b258ca410019754bc078ddfd80062b818b00c18b87ed7b907f8c1e664390686b2106daeb97a051b01e39063e40062b818b67eb2e67b7066079cded41ba42b31c05ee065063e41ea207c997e65d2ccac13a64a207bfcdddcf958c0062a418ab07ac17b0282a369062cdfa1ed01fac5fc062910d018c1e7007bb81f2407ffc1c6b3ec00dca76041e300c1ba00065211057d41efc5f66667ea60a980061e818ac0a0ebfad88641321372527061fbb25886410018a306f9c1878061e8187e42e07ab1d079a81e7a07bf81862060d8182c060e01dfd2a2078ac1e2f27f065a4193b063bdec9188f9850749543fb07cb81ef8006520304019484c106c941b37076cc1d6d0768dea85e2132cca8117a52517900187407ce01aeb13c076c41ca7075fc0258c84106df3b6a4ca4107cd1d2a4c6813e400b9313048181d7d0c1aa9a63cb1b04de83f07a80061b81b6f74a631a064c6c82c11e2075b401802cc404106a8d684000b31050402cc41c157e00b2103041a7f0018720619428220619ddeca078dc1cf2181d3c072c372ff8ec1378069cc1b3d06d9c1f26921b30b053d5d2a48681da9e32b040061801ee63e3141e3206cfc18ff75cb32a0401d8c9014ee171162073370932b10b05dc58ec1d6a16213f00183c0619c1fab1f807d91fc03901d3107e2019f1072f42d53b01c6907af0014c8441 (cond (Nat.blt j 29) 0x56a1bc019b2079d1a060f4196c640063802941eb2201be37f4321061d01fe4071b41822067dc26ef76f066c418ae079cc0063d9ac82901eb107d941bbe5a6074b81966fea9639041bbf5ee426069fc1a7d5ed84ba32a058ae8c681849752a0482ad07dbdcc0192e060d4a9c1e3c974a62b040062e41f81eab07aec506589d8c1a7a064b03078b81fbd07199fec19f0fea630905adc00c19627e107ba41f3d32f7be078e026ef079e818bf070801e263b000186a6345cebc1e790789418be0018b4062d4780186933c07cece0feb748041e6706695589889b918b433e8076acf9ddff1d7a8ec173d5e2071801e2832b7ba078d0d958c543ac079d81e22062ec0062c418e3062c8ce54fc1dc1eb407ce1dc41f32101d159019353bb6b177d377070fd1841e277b932a0018af07b941d81ea307acc1fe107ed4c07ee41c2c2c707b8cdf14fd7fc1c68071981dac7f25f72ed158a9dc01f310c6563281a22079902a588601068bddb00062bc03f98d4106b060a81c01e61001c81e7f7e106ec0afc1d2801dad4f81f2c067fc0062e01fb3074e1ae8018c84c17e4065ec1d250798c1e3d06f85f80bbc18262bcfe6321905ef419344b8dcfeb7a052e41d3f07ad99a00062c41afe16f072e04dc0062cc18a5062dc1fe6079a418bb07ae81ac1e787f07bc2eb3c3101f2e06bf5efd5accb4df94cc18aa 0x15f20019757fe001cb2061e80065bce9c0065c03b661201001cae368001cad366001cac32700193a33900193a3e200193a00dcba50400658c03b6a101001f2600ba875040064c85dc007bf40371d94100193000ecb5304007b9002e5d5c1001c7c334001c7a2ee00283d7b700193513600192900dcb330400a1bc02618cc100286f764001f6e7f8001f714bd001ead00985230400a294021d09010028a300874220400a1ec02190881001f26006542504007c90ed400a1f0021d0481002874008641204007d9d4a0007ee96c00063c418e7071f81ff54418330729bfa988641061901aab6f3580063f82d01ee106fc92981f7507fed7999ac7070981c2207aa01e6c5b6072918917b81ca006fc042f9062e41863060f41da5d2d8ac1a75b62b05efd3676001c3b2f31f584ca62a048b298acc6c14650018f4063d818e947f0ae07dbc1e3832e063c4193e0a1896c01c7e7bc2244ab279074d01cf606b06ee8183da92b31b04bc86f00063c81c360639d1f42b1bd93a46dc18b147f7fb07480bc428b2078f018fa2ee1bb26a1b812f1e1062841e36064f09dc1bb806ec86f18cac42c1077cc0063c01e7a063c9547b07be41ef7066d81e78060c53cda9019f4079f81e7c06ff01e3432a43e063b419b007aa0036a5d0184a532a04183b6a582417f66a24f107bc13cc0061d4c8897f5081e36339))) (cond (Nat.blt j 33) (cond (Nat.blt j 31) 0x1001d240600ed842804590007a0e3105f0282713c0a0dc2073b1e07da85e4006dbc018c85810780e10064211045e42824006531104282b07e941c2a07ed5107106d99ec4296306b1233bd6e8062983cc19a9065f41f2e6f6677849621a05ec5ae9a07c9c072a2e36ff14197b2e53bb002d4617507e881cb30a4f802ea4dc14e807ffc4d0282f078f01fb134293f84ca32a04369c9cb801a2d00fb635041efc2e12e80fd002c4019084c117007fec4c0282b07df4293b137060492fc18c3ec1ca4061f9acc286d06fc018b133b07cb01a2000ba977041ef9724073841f6302a58c86410600b706314ec81f4207bf564018ea06ea43b0ac5098adc007b06ca04b8196507ce802d884c106116b07ea1c882e1be0abc18654bb4b12e70a099b00eb3250459c016907e980194c84107eddb0b20e366a074e0187607dd41ca207ed4282907580196d0b3063ddbc599c4a81ef80b66ac06c902d559419885d8c281a97b32b04eb400668019e500197f068880066a08b80065f41caa00197c073e40065ec1cfa00197a074940065e41d26001978074e40065dc1d74001976075d40065d41da2001974076ac0065cc1dac001972076cc0065c41dbc0019700779c0065bc1e2000196e078840065b41e2e00196c0798c0065ac1e6c00196a079dc0065d13fc0065d57d00065d0187d0019754fd001976 (cond (Nat.blt j 32) 0x1069bc1cb7070c57882bd5ac6aa58f2c6c136f067ecdc93bd48800a7b06ec1fe8071b41e2706e8c2841f6b76a068ac1960067e029692b40ae00963230419fb1a40b0ed9632904292e07ec459029a2b97532904196517207e981faa3a2069a82916f41c2c1a31a6001e7f0829ab07bbc1af506ac41835201e81f81e41f6706e942a81dad7f0073dc6dc5881fe406395be81ceb5b40a2d018f8001e7e0a5fc29a11b47ef2c2a460fa17c06f0670a1c45846d9c9818e407f8c5073a828b30c1f6606352a081f5da8cb1cfc1f60066bc1a7007e914ac06f8070d418f63a007dc41a6506707cfdda81d2707ea400a2077321ba0b05fb41c1cc46c019bc07e840071c1cfc2801f6200297c079e46bdfa860a70f307fb86c41881cf110282407bac0194c0c132aed9630904057957606bf82a590a0100018c8441073ec1e01ac1f790c286617107fa06ac182f073ad981d4f2c2c106b881ff9575001cf907ddc1ac698bd982f8002973101bc1aa20cfb43b61060106c0ee06cddf80f1a70a4d428322a0167061ac286248006d06a8029710aa077a019ab0f07bf72f73a061a81df26a64b90a7067941f44f4006dcc1b797be282d883ea075f419bc066d819aa061a403a58cc1670061a424048c1f3406700361086010fd8428052070c41ce106590193c07f981faefb65309044b81a7407fcd9b40394c8c1 0x16fc06da4187f6f1003187e858c1d3a074f15c820a5d54bc1f3407da0286d07291795e801b5bc18d01b68072f83a41b326af06ba019a7002147e41d395e10680a1b01a806428f70063212041f6f00963250400a08828320a780c0728c96f60819ee0e807f8c3001e7c0bc065dd9068cc00a0802830281ca1079f5cb41a63065e01a300a5b81ff106a9c1a34070cc0258c4c107da01eba0ab0a1841d2c0a6efb6a4c641181fe306a8d7d830e31be753cb1b056b81d360a394000b6103047b41d2623e0a38c0079ddc9c1a3d065c83883b93d83900079d9c981a3c065c438429b70679f6bb25e816ec4f4001eb20a30a0e4b24773a182f44d018f816507e801f419390639028a55c1f7a068e1dd4ea8507dd00372a581068b0cfc036a5c810b800dc976054dc1fb506e840074e01db207ee8bb41fb4066fc196d1a81350029c290cec1f7507dbddbc1964001eac07d0c50a6bc1a3416f074b82b02f82064cd0c41e783220659c1a2301b062f4287e001ef6445b42bc1965963cb0b041a2000a0a7c4780296e0a1ac1fed071c81e2c07c981ba82b90a7cc2982d81f7021dbc293516b07ee030a2f4010c4001073cc1f35072c41a02c028723a9201fad065b002029ef1be07fac1c70078a81ba60a407db9db41a2e0658c19fb0a5b0adc2c44a01ff30a28428bd5c3c040a2a4287184a753a04e6fb)) (cond (Nat.blt j 34) 0x55a81b7206ea01b281290fa931b50b044b0a9c7cdcaa4c6810da74280432e9ca0106e880081aa50a4f819ba06abc5fc1b23565010741808d029be07bf1db860a8a028eb0a29ddc4e061a9e9818b8b953109044f9ba11f41b6b06dbc1fbd531ba0b041aae06ab04801a7106db25b2e9681ba532090402019fe06b12576961b22f07bcddf0ea4eac20fa5e506ca5e84077b06a121064f1768ff4287d1241c1a2d0a098607ef818200da972805422d1760a6dc1eeb3f8ba95219045982a28062b96b01a7a5ad365a95b31b04dc89dc1a200a4901fb5651b30b04e803e800650ff49522907bb5dd8e8cdccfe02878081a280a0843f05cdd8d007bc43b0dc419a606d9c186716577b0a18818ab5ac5a95ab001903ec5c843d1508a05c5ea14d02a2b0a89818aa09cb84a52ec3fc3f01fb85300eb06d9800630fa1717610d04c89c29fb0a2f9de418ab7f26bc7b306cfd4dc1fb70e300ea5330439c1b7c00e441df9075d419fe0f87a516f067b019e600fb6530403e995c111cf5dd430a2ebe94c42417ed06de1eb838c1fb2002075c43d05ac19fa068a8a35c9d2d01fb10a580197e4f5530001d700f316a24c220169067e54b03d84a4297b535102873726ed96539041e2353200dc966040189067d90cc1d6d0f0167066d003f99541066f403ed954107b8c1def060c47ec29e623277506ba51bc19a8 (cond (Nat.blt j 35) 0x106acca57f07b07e27207cd97dcaac594abc1ae2079d819f70a8f402d94c411350781ba07cb42a740a9bc18f30a7ec1a6c6c60a5b05161951b30b041d3c72a951a069f2d52815ff00207607926d07cc5a5f214a985801a680a0fc1abd079c419f206aa90f028bc0741b607ca42a700a9ac18ef33432c5fe624001d41e09b01f30657c442a513f0699c283e068ec1efa0c2961076c81fe206af01e70067c41aa907ee81cb20a5944dd889d698c68132a3aa32b01706ae81cc1d89a81f2e5ef081e6e067bc1aa72a313d4390a2e46cc1f26073d13cc1cb0069944d4283c33132966f622001c81d49a41f2d597b81aaa06ae429f30aa07c841f31063902a340a8f428bc061fcac467bb07bcc1cab07d076067b84cdda84f01a640a0ed6c85073cc1fb700965130429612b106fa19b69d72c6c1276139532b10b0400a8e427b70721380a8c01e5d981ca712f06e0710a7bc28b82ad0a3f1206a98185be8b06df5ee8006d0704429af00ba6570428b66b80a7b4aac28fa0a4c02a3726307c9d7a01aa40a6f9f07ee418e76f873906dfc1b7d3c4e0a16e7e306afc1b7b06a8802d4c0c1fb53109054c6c42c1c96fb5b044bc4c41b3b532cb1b04413106acbb7f25e8106cd43b5d0a0100a941a3606eec50070a6d5cc166ef06106306623a1a307bf96fc1ef60a8f42a38062f029a50a5e41a7b0a88c1825 0x498800a0cc1aec0a29c68d306ce41b3d28296a2440a5b0d8820a99c28650a19c18fc062b028f800283206ce01aeb0a2981b3c20025d09411001a717a1a617b0828f5231221005fc282f066b019f42340aaad6a8cf819a40110a0b81b341a517806b9c28a21a60a0d05f85e429a30a59ccf419f85385a952f0cc9018a7061e4197f0a1883a0293f074901b36065ec03729d01070f4287100f3a5063a81bac00e1a21750a0ac1ae40a1fc68c283117b176060ed6d1aa9afc1be90678c7bc18eb0a6802964065e0ce819f55355a652c061dc18e90a4d0187600d0a0a81ae30a1f8a06cd01b300a2b46845dc5e82a341750aac41d2e143fae5601062b56c96981f3d984b63b05ac9a9daf0cdc18e8ec9531905ac818ea0091828a907cf82aad17d1700a0981abf0a1e85d85c419340a0e02066f819e707fa168419f00a5cd580196c068cc8c028eb22f06d8800a0941abe0a1e450a2a01f3d064cc2837074a42aac06cac5f05d45c029700a2f81db307f9c1cf50a0e42063e4b8ccd14fc1a3222f22e06d8c0073d028380a0901abd0a1e05bc28e90a953280418e2064d41dbffe63109055b81a2f00417816b16e0a0841aba16c2776e5062e15a94fc2aa852006385db418e40a2c15941ea50031ab0021ac001f42001fc9cc1f3706006b8d7e0b079dc19f816809de45d16985a81ab25a90090a59df)))) (cond (Nat.blt j 42) (cond (Nat.blt j 39) (cond (Nat.blt j 37) 0x1001bc790286c1b71bc0a1c81b251428f72e20abcc41e3081d6c0a495ee01c66538068d97a16981a7927627506ea800c7886d46e040a3d829ae06bf86ec6d818edeca651905c88dd96bc006c0828f42bf2285eb0ab882abd0abc02932060fc18e90a1a41b2277777807bc41d690a491ed5be41c63070b4196107a8428f8065801a6c7e077406fc4006b0a1a01b210a2f06e02a721e00a1b818a459f9028eb06db860a6f429a1075c01a327bc7be7f01ed1bd1bb06fa212a54a813e0104841b6f6db8828ab0708c1a665221aa3aca96cb0b0538819b7feb6209042976071d40272062bc1ef800286345efc1b6906bf028b73c50a4a01849c41be507adffae54e4107cc028a60a2902876078a1600eca71041d3100eba77048b4034b0a5984ac9dc2aaf101bfd0a0fdeec1b6506be028b31af066f060c2abb522071c4db879019b407cb6a5b2c6c10698c5f13e4006006fec1be5061e46c01a227b10a6a819a376f0aafc1d2d067f828717687e80698007c283c06bd428b029ee01b661ac0a1b9d91bc03b25d2016b606d8c81dc9029200f5066e3d94c86410aad829a76f8b97f65b0419fe065fc03fb2541068c5daba5fd96c11a0723dae974a05c94292572d06ee806037b10a0d41aee0a2a46942a3f063d5ea1eb4009ec0283406bb5cf1abc1b3c0a1981e240a2dc28a81a40a5b41d3c0ee7aa (cond (Nat.blt j 38) 0x428ae07a8818ed068a81d78068d58b0192273406494296d0070a7c82b320a5802b2e59c0a89899d8c41ead0a8cc192b0a8f01a7a071c440a7a0296c16ea6532190419ec2a0b9ea65a0428670a4b819fa0040a4f42a39071b990a88c9901a771e31e80a7bc8d9362e07aa82a30064a01dba074c81e3a07980197c086065e41b230709828e800298197a0769c29320ba6548041b276270028c2910582a2026162b079a428eb065ecf0a4901fbd142966069b01e651028a70a8d87801a74071a5d0ae86c1fea6319049f41ba3001e780638c1a21068fc00a030b0a4801fb548293007ecc70ac9029fc23d62707a8c2a29064855bc7cc197107ef4193d849753a041c22066a88847bc28ae537842961b06a5d0864106a8420a7f418bf5670699000a8e0287ffea9619041a6b001e419712360a7d88dd8841e7d0a88c18fb1ee078fc28e12260a7916c41af606a90a841fa70a6fbf99482415ea0c293b066f02838068dc28a8063c85f8287c0a8ac1a695e77ad07589dd5ebae7a9d2810a4a8006ec01f760736e000192a5720070a7c48c97f01e780a7f818f61e91bf5640a7cc29b50a3f4ba13f82075c818f407da9ca819255b7001d028fc2e70abe0293a1e81be0a7c08c558c1e392250a4a81a301e40719445ab0649019e453dc96ea5b042876ea53219046981c3d001a7b2780e906edbf94c8641 0x1072a429a6081ae60679c186e061bd5fc1de3001ef807eb81973068d429c2969061ac00740a8f89fc8d96c41b983350aaf4f0a9d02a621fe06ac82aa00cac029e80a690cd819b368d9c1a3c0a6075cc1aa40acecad8ee419e51028f106da0d072c41ae8067281a340ba95380400720a8f09f4d06ac02a600a9c963330a580297006c5af2340a8c829f607794a0a7981881871241c632310fec848049dc1b650a0f8a0819e20a3b8006d902a7c072b41ae4fea960907faa58a41069c01a280749429ea068abd94842410ba952807aa7d96c1001a82a3427506aa07c444295e5002dcd32a0a4dc1dbc0a8a41a42a33274101aa71f00a9a58f81eba0a9801938073d01c7c42dfea6329041c3306ce01974b63ea2b0428e4079b17882a25426069a00281982a3027163b07adc2a3d064d489c28b707aac29250829762b2065e8a896f018f6063dc29600a38c29800b30650a8bc9c18e828b607aa95f5f079e028fa2029fd065ac1a7a4b00c18f50a895cca586c1002c418c2a2d26e5a00a2d18e15ec1e760a3e1d1829fb069e16e41e7207aa12b819694bdeba932906132a4e812201ac1ff063c853220a4fc19f90829bd069c019fd064981980072ec28ef06ae0ad7f9884241072a000ac0a2bc19265fd0648c19aa071fc1c7d063e018ef002ad7742a27268632079c080a7cc1a670accc1c7c079b02)) (cond (Nat.blt j 40) 0x1328338074b019f86c292606f91289407298a94427c068842aac073d0292a062a01afd06bfc29645bb072881af50a797eea586415b2069d019b2073d439aea7d96c101f061ccc94cd41d29067d580a48c1be147f441ca32702a2074ad2a82c81ee50a59ee9d48641065b029e11cdc829a70e366d481af15b7181a62060b82b7ea72b61b04182e069c363a9ca810a68c36084201062901af406bf829a6064be0a5d46810708806419b21461c80a5f81afc06907f9402aa602ac1ebe0a5801df2077c0b06093ee9d4641fea75190419af06ba6e9cc86415aed8ea73a04360c820108297806bd818c1fbf0120a507b82e5cc864106ba81a710a5d01929839752a0400a207ad429370ada42a3a06ac87072a41aac08193d0a6c80381dec7fa0a5dc2841eb40a4d82cc1a3206eeae9fd96c17fd06b802b6d7bd7ff7fe23706ab0a0a3f429be07aee5cad86c1a94b53b041ae4064c832a50a01064881820003a891ef7e40a3bc020bb8bf81cf4473060f01c6e0a9ec2a770a9a48a88947ec28f6075e88c86071b01cf80a8cc1aab081b650c292a7f10a3e01c68077981aa70a6adfd01dfe0a5c41a2c0130c1cad0a6a80181b6306d95fbc29320779019ea7f20a0802967003982a30141839071ad1072b5f81fb42a81a2906ec5feb67add281076b829b57fa0679429770099829b823457c2b806da0f (cond (Nat.blt j 41) 0x418af072fcaf82be03af0ee281f210a68c2ab80aae8186f40f0a4ec1f97d01b3a066a42f81973081b3406cf81abc073dc013b082a7107a5ed062b81cbe2ac0aefceb829eb0aab43b4907c8029a20a2801fec2383702fd0a9a41aa90a10a7a418e3007080139067d81db008b068b801380ea1419f56b107be41dc1934061d81875062a81fbd0a7c01efd0a5fc2ab4421630b048658c281061d82a6a3a90ca921804e8c1aea0a795e941aa20a98ceb8193d1f5061fc2938004d0398207307be4297b0a7d04301a62060b018600a6f01aae0a7d81afc073e41cb3066842ae60a5d4293706cb818b9002aaf2f00a4f8293adcafb9b041f390038c2aad101c02aaf15aec1cb42a1081ef60a5e0186407306cbc197e0a7cc2a351fa3662f32b35e90a4c0c941bc1c3806ca41b3306590006f3a3060ec1e29004b44bc4b83842aab1c03fb694106d0aab003fb29416b706180292c0a4881ef2064a419ea06285a980218c881181a2007bb429ea735065c829372403aa5d41062801aed181e2c068881dea0610a6ac1ae7a7eb54a05f0628c19a70a7b801291280680bb07bb81f280aab870a7a5a881da0b6e983a04187c061d41ee9067f4258c42010a4c819fb061f0196d06ba50a58c6810789c19fd7029a60a6f0187f061b7adbed6c1061a42a2f1771380098431041cef648e029270048c1882d41876 0x4384426d0a9e4eb8aed5d82aaf074d81b3033c060ac0318c9414e40aac213718e8106ea40084f55c41b6a0a5d4b941c7b12f0130a788dac1be92e5001c7d13b0609c1b6c00a34fa02bf907ca022b52a8079f08fc80a8dc187d7b307480040f9c2bf853307c9c2aa2149e42ab83f42bd2ba06f981be20a6fee5d4c2410a9e42a357fd7b1074c8369d06011af6aa141e6fb9721090428bc0a4c86e019ed7b700c0a5cc296f0ac88ac4a98a8803ae99c1079e81d242b806fb429ba720069c9085d82c1a65210904f8029fd0040a6b4010297e00606eb00141bb500406f8000cb880082afc005943dc2913302be90a9ed7dcee018b80a9f41ce2073a12ecb9ca202149a829680abdc9f89dc1da25fd0e706fa41a685b20059072c2a7a0a35f6062dc1ce72b50aad83d9207ca429ab07fd41b7c261379fa621090420a9c41ab7075c01ab60a690296406cf418e80028428a7242be63b50a7c82ab406ac02a029f0063a801611080a9dc2817cc18b407390ac8b8c2be53b40a7c42a750aacc3ccf07c99ee01b6306d857e429a22734a307c801b330a5901c22068fc8fbeea58241fba6219052e42a6d06ab4294fd9f004f850a9d01f57c018b107384b802be23b10a7b82ab00f0301f230a6942aec066ac40a5843801b36065d41abe073e41b605f606cc3ee9d4a410700a9ac28c013c0c2a7207b5ee))) (cond (Nat.blt j 45) (cond (Nat.blt j 43) 0x41d2706ec01c704791f60a6efb27edac10dc9538041c72952cb1b042a2c150b828f207ae080dc6548045f59472c2c1975cb1b042b24001b0ba41c7856606ea429b4071b42a282f2185752cb1b0429b900fb65205e06006ddee5d08641006cc1a02b2553d428078b02a75074c94dd4c000671b206e4c297f36e425072bd02e40a6d4adcb1c2ae818806de494f400c975004037254010d96218041ea22c3b65520100afcbe99e01b7f07eb80149dcec42a6c00180b8c2ae15204b75e8072b898829a806f06df401aa2e20749654f2cac12740d8ec0741db54f20c1bba0a79407018c18370a5d0d8cfe82ba8076d13f538c06cb981db34f05a106ed968006869432b70a6a06fb97529055f41b762f1063e829713603f7072ac1b7a060d41d3f060d02aba06dad39829a10729d2c01db14eb4ec2604ee0aaa819ed01c7868df10297033f3f63232ec2e963b06fd767ad968106fc029ed0a79c18f87374f20729caf0aedfe429a50718dfa019b97f2074f418320aae13bd6c96ce13654e814fa5e05bf0196c681c3200aab91c91428ba5210904b0a8bc29ff00a65210429710aac832e72e463606fc01bec3200a7a429e3066d41ca37f57e47ee0da9528041d3806cc81ca0060b41aee0a5e82ab306f951cc00aaa880a8b0388d0870a7b41c3207dc4297906db8017b1c29fb0a5b8bec2aa946d302a2b (cond (Nat.blt j 44) 0x430acfa5d6e86c106894cb429f40179178c1cb1331002a02ac7bcce01c610a8e81cf64627a007bb029260aee5a9cdd0cd4183f060d41bb67687e70ace65972c6c13333b707cd41d6507dbdba000ad8460a8f85076a020ae841bfd06f8c1c7f061f91073d118029243d4002902842a05101da706db01fa9071f01d6b0aab81d71063d02a3d6cc901def069e0180c9c2b3e0c187d070d81be25b21b10a3cfee5d46416ab1af0acdc1bad0a9cc18a307ba00073c5343d0acd81ee70628800a51e9082a3a742bf032460c06bbc193e070cc1bab14306df81ee6061e81cf04818a10acd402fa0a7ac1c7e07ef429e506ee8007c0a31e70acbca0c1aed070c5d8163225520b0e01abc2f90a7a8bf02a38064c01d360a19818635e006aec1bb96a3fb631090429e3076f41f7f1a606adc1aa20aaa001e50a132051306bac1c2f07980186c2d90afb0193a06e9dcf8bdc1ca632506fd55d0406edc29e2071ec6942a360c37194e012c1ab50a3ec1ee50aa98e141aa00acb01f7d001e01fc78cbd41ca457206ed429e0071e5cf19fc1bf30dc6328042b3606ba064560afa4193706e901c2c2fd40d0b0cc1ab72f732210f074c41db90aca8183e653cb1b041f7a06ad58c72c2c1002a302fa2ff064a06881ebc2070acac034c2f0071fcbe4bf82b320acc0cf958d4ec2b7256206fb95b41bf006ed02aa0 0x41dac0acec2b6f0aadc2aa7074a8ccc1fb207ca02a240aba7b6584241071b81ae2061d01fbf0629818a30739cd9c010ec00142a330040a9c800c2aa60020aab402200bb0b80bc0ba3a050da4d981c72071b82a6b0a99450aa801d25061dc1866101db50ccd82b680acd019280a88c1ce10b2a029b507c852a18f81d230a7f41c68cadb65a041da6076b0187f26307ee02ae12c00ba0b91fe081db948d901c6c0a98c30748c187506d0adc01ac1bb33e6002e02e47f42c91363071ac2a62081d22061d018630aa94a366071bc2a6806c0adbc18ae061b41c67068d018770a8802abf0aebc5d41b20002d42e02dc7f0940d881c6a0a985ad0df91bc29330c1a41ef9062b41c6606db01b250ad9818710a6f418730ada29f258e812287b736007df01f62002c87e82d81a4e363071b02a6546d3b6b975219042c6a06bb8de4292a18cfc1c670ad8419217aa236076881dae077a81c6332f060fc1875072e98de5cacc6c106bb0cd83729531a041fb0578061dc29f4075f81c3f002b87d82c82b4dd8a33f071a1e9c1dab32c0a7e51f81db732d33c071908cc1de7063f82a610650ada2e5d4c641066f42ab7637062f41dec07689ac81ce20a7c800b020cf41c660a8fc1cfb4670c1841d63076d42b3c33732b07cce5f2d5281002b8633b071902a3d073e519429297a307bbc4072a029ef070e8183d)) (cond (Nat.blt j 46) 0x41c2607088200196907de02a663a4002c63062dd2d41f3f003e83f49843f1e0603a7072bc2aa66f93e606fd81c28062e02bab075992d0297806ffc1f3e060e42cbe0a8882bad26e3a600b9103050a5cca442c1076d1fec023e0fa08e905072b01e2f27b003d43c88f5d065941de20adc42ba53ec37d378082aff2e132707fd81ff006cc81b3107807e071b57841f000f50f423c70196436f0779cddc1ebb07784fb4cccfac9c9398187a0748c1b310769e13714e8106cbc9cc1c25076071b400f20f65d8065881dbf0ae882ce20adb8e8018a00d6e149d08cdd8ddcdfc1cfb5bf5b9077841ca20a8ddbdc7e81e3107c9d9e2a5718ec1074f01aab67b0abec00f05d80f423837e061f8e841960076f42b6c0ae80f9d4841eb367648d0a8ec1cf91818e1ba9531906ea54c24107fbc1fe906cac1b2a062bc02d8c4c1070062d4dcc1dbc5b6ecafb6b042a2f003ac3bd00ea3c8ccdf13f0de4187907ab99c4d202a3600963220436a4ca01064e41db60ad942b790adbc2af3673078a018a652a0adfc186b064901dbc166a93b51b04dc836a50a0112a429310a058c6d42c1003908b03a09064d01db5071d8ddc2ae236d36006ff01df7142b6a653ba0b07fa94c2410788765ba96c1003808a08364369064c01dad0acf02b703b707acc1f3b07f841fbb062941afd06bf000bf2270e3142f13c0192f (cond (Nat.blt j 47) 0x5edd7f00545802c6311af0186207df1af401624059114c5842984f4d0a52a87600683ee063b9ae4fc449c4a1ae15f41ee506bc1b94f87b65882413eb3e60aaa828306e6a93b21b042bf66e4070e42823631b20b04034580c13d3c373c3ed1231240643ea063a94e58428107ff82be16e107b81b88ef02aa6004ecb13c34a884e4e00963140443ea3e773906143e5766b17c1bea0096214057c9ad01839a96b21b042aa23b8071bd7c1eb00249f83c93071940144e41d7a0040abf000c2b230020aca80193b00142bac0052777290040aeb000c2be70020b3e002730705893ae0e7182b35141c3a0aef4407dc0206ed81e6a0a5982981c6907494006f543070c083b2961cb0b042a2e0748c1c67009c060e4081c370b3a430acc938c1c320abe01bea001b020acc4548e079984070b41be90c1c310b3a0006b26e1231110708c1ded5f25eb001a900c2070ad380c07990dfc2a700e123106efd5e41d7016d0a9a81c3f00df82a6f3a722c16b0a9a41c3e009ac4904941a049c1ace07080018c85413b007299c8bb58c86413eb00db63604fb88062b87078fc54305e607098e9060a9ac1d290639979c467953e5f0072c0025cc8410a99089ceb10c01aff07f80254c82016a45e7003e8fc42baf062b90b81ba83aa0ac9cba400fd0f90fe0611c40c1e3b6fc0778d4e42b260b2f42bae06ef81ba7 0x1003082a0a060a400dc519b400c9799ac00c3d85072b4008be03d41cab0020b19c00de0a2b401530a166400507f07e1b05e2004341ce300342b0024320020abcc007907d2871915cbbc6ad63c69084040b2a42c6f63c0ac801fe0082aec074dc193d669065bc19c286c001f0bb81b434828690a18c02d8c1417d0c81fe207ef9c8c1890c4286a0690020770dbf400c69cd064c401868de880150bc0110c40110c80150800141bc9071344fc01c6801d2e00706d06e880181b18f80182bef0062e01766370052bf3f00051732be064e00105c81e3c00406a6300030696310020adf0016e2b90670610640651cfc44b41ee06f6072802cfc0aefcdc17edcac1dbe1840a1d81dbc0dca73805791cea54a8106c801c251300af9402b60640b506116e0b37418840cfb81ebd0b3e5ca1b884a81c7d5f83e80aae42ab3072a3eea4ca41078a089dfb90941c6912e0af8c7ec1c231b526c00ad1f128071ecf982ab73f426c1750aac41ca6005b05b572b375e65b16b16f71f3fc3f976b073132470063e50d56a1b8c1e44cdb901c2306dc81cfd40c0afc42bb984d753a041fbb0698c0254c4c1d7eb65a0402d840410fed74804fcc0371d081a93cb1b0654f2c6c10aaa01932073cdd3298a81082aad3eb3e3071e97e57ec1f7d))))))

theorem ok : empty (outer blk 48 700 49 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_case1Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 48 700 49 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1111 : CC8.value h 1111 = h 4 5 7 := CC8.value_turn h 4 5 7
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1724 : CC8.value h 1724 = h 6 11 12 := CC8.value_turn h 6 11 12
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2492 : CC8.value h 2492 = h 9 11 12 := CC8.value_turn h 9 11 12
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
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
        exists_eq_left, v2492]
      cases h 9 11 12 <;> cases h 2 3 4 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 9 11 12 <;> cases h 2 3 4 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1724]
      cases h 6 11 12 <;> cases h 5 7 8 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400]
      cases h 6 11 12 <;> cases h 5 7 8 <;> decide
    · revert c5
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,true)],[(564,true)],[(1724,true)],[(1400,true)],[(1111,false)],[(292,true)]]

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
  (cond (Nat.blt j 22) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x404c0325d8410110e800b97610403c02a5d841002dc0361d841002d40321d8c1002cc0321d841002c402a1d8c1002bc02a1d841002b42dc0261d941002ac2d40261d8c10000000fc100a985204006200f875404006000e8754040780361d50101c00d8752040680361d40101800c8754040580321d40101400a87540404802a1d48101000a875004006900cb65404007d00b9653040240321950100700a865404007a00c765204007800c765004007600000af04021d9401001a8032e518101800cb64604006c00b964504006a00b964304007200c7543040070009754504006e008754104014025951410030086541040068061007654204018032d8d8100400cb634040000009f04032d8c8101500b96370404c02e58d4101100b9633040000000f04021d8d4101600754350405001d50cc10000001fc100cb926040000001f040261c8c10000001bc100b9623040000002f0401d9488100600754270401001d509410000002fc1007542304006800c432404006600b432004006400a432404006200843240400600064324040780190c88101c0054324040680150c8010170064314040540190c4810130054314040440150c40101300742120404401d0840100f0064212040340190840100b00542140402401508481007005421004014000023c1004321604000000cf0401084081 0x10ca421804027b0c942180402790a942180402770c842180402750a7421804027308742180402710a6421804026f096421804026d086421804026b07642180402690c542180402670b542180402650a542180402630954218040261085421804023c0a4321804023a08432180402380743218040236064321804023405432180402320643208040230054320804016a087510804022b054310804022d0c4210804022b0a42108040229084210804022706421080402250542108040220043210804006200fedc504006000fedc10407803b72dc101c00edcb50406803b72cc101800edca70405803b7294101400edca30404803b725c101000edc950403803b724c1005bc0372e501005b40372e401005ac032ea5c1005a4032ea5410059c032ea40100000017c100edc8504007100ecb8204006f00cba8504006d00cba800400ae00da9840400ac00da9800400aa00ca9840400a800ba9840400a600ba9820400a400ba98004006700cba7504006500cb97004012f00c987104012d00b987504012b00a98710400f600ecb620400f400cba6504012800fb96504012600eb96504012400eb96304012200eb96104012000db9650400fe00ba9670400fc00ba9620400fa00ba96004014388032e194101d00d98610406c3d002e6184100b00db765040242e8032dd94100700ba767040540325d941) (cond (Nat.blt j 3) 0x402a6b98630904033033a98763090401f2edcb209040339eb96209040337b964209040335b9632090401eaedcb109040331b96310904032fb9621090403270ecb9880403250dcb9880402750fea9880402730eca9880402710dca98804026f0fba98804026d0cba9880402f90ecb9780402f70dcb9780402e50fecb680402e30fdcb680402f10cb98580402610da985804023f0ca985804023d0ba98580402e90cb975804027c0fe875804027a0fd87580402780ed87580402760fc87580402740ec87580402720dc87580402701ea0cb875804026e0da875804026c0ca875804026a0ba87580402a30dcb6580402650ed86580402630dc86580402610ca86580402ab0cb98480401fb0ca98480401f90ba98480402a50cb97480402730dcb6480402a10cb95480401ae0cb85480401ef0a9854804026b0ecb6380402690dcb63804022c0a875380402750cb95280401aa0cb75280402260c875280402240a8752804026d0cb93280401a20cb73280402390cb63280401fc087532804026e076532804017a0cb75180401f60d875180401f40c875180401f20a8751804022b0cb63180402b10cb43180402af0c843180402ad08743180402ab09643180402a907643180402a70c543180402a50a543180402a308543180401f90cb62180401bc087521804022e076521804027f0cb421804027d (cond (Nat.blt j 4) 0x1011cfee590e41011c7ae590e4100edae6190e41011811aa61d90e41011d6e9d50e41011cee5d50e41010abf9950e41010a3ed950e410109bad950e4101091186e5950e4100bdbfb72ca4100bd3b72e8a4100bcbfb724a4100bc3b7258a41010dffae58a41010d7b6e58a4100babb71d8a4100debee5d8a4100de3ae5d8a4100ddaea5d8a4100ffbb21d8a4100ff2ea1d8a4100fe9092e61d8a4100af3b72d0a4101082e61d0a4100ae3b7190a4100fffee590a4100ff7ae590a4100d8ae6190a4100fb0fda61d90a4101087add50a4100ffee9d50a4100ff6e5d50a4100ed3ad950a4100ecae9950a4100ec0fb6e5950a4100a8bb72cca4100a83b724ca4100f92e61cca41009f3b718ca4100f8fee58ca4100f87ae58ca4100c9ae618ca4100ec0eea61d8ca41009cbfb72c641009c3b72e864100edfb6e5864100bfbae5d864100bf2ea5d864100e93b61d864100e8bb21d864100e80eaae61d86410098bb72cc64100df0e9a61d8c641008fbb72c864100e97ae58864100baae618864100e86e58c8641008dbfb72c241008d3b72e8241008cbb725824100de7fae5824100ddfb6e58241008b3b71d824100ab3fadd824100aebae5d824100ae2ea5d824100d83b21d824100cf82afae1d824100cf0d9ae61d824100d9fae590241007f3b72cc24100d8fee58c24100d87ae58c241 0x1016bd51cc4281016b551c84281015915058c2c1010dbfb72ea41010d3fb72a641010cbfb729a41010c3fb725a41010bbb72a5a41010b3fb721a41010abfb71da41010a3b729da41012e3fb25da41012d9093b725da41012d3fae5da41012cbb6e5da41012c3faa5da41012bbeea5da41012b3aea5da41014d3fb21da41014c8fdbb721da41014c09f7fae1da41014b89efb6e1da41014b3b6a1da41014ab72a1da41014a3eea1da410149baea1da41014914bbfa61da41014894b3b661da41014814abee61da41013f94a3ae61da4100f83b72a164100efbfb72d24100ef3fb72924100eebb72e924100ee3b729924100edbb7259241013f7b6e5924101193ae5d9241013b3b61d9241013aaea1d9241013a13cae61d924100eabb729524100ea3b725524100e9bb7215241013dfb65d5241012bbfad95241012b3b2595241012a939fee595241012a1397ae59524100debfb72ce4100de3b72e8e4100ddbfb724e4100dd3b72a4e4100dcbb7298e4100dc3b7258e41012dffae58e41012d7b6e58e4100dabb71d8e4100fabfadd8e4100fe3b65d8e4100fdbb25d8e4100fd3ae5d8e4100fcaea5d8e41011ebf21d8e41011e3b21d8e41011d878fae1d8e41011d2ea1d8e41011c91f3a61d8e41011c11eb661d8e41011b91e2e61d8e4100cc3b72d0e4100cbbb7250e41011cae61d0e41))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x5d5298ec101ada1d258ec101b85d5258ec101aa1aca1da50ec1015ab7278cac1015a371f8cac100fbee1f8cac101c819390ca81017d25db2cac1019f21db2cac1019ea1db24ac1019fd532e4a81019b6a72d8a81019ae9f2d8a81019a61f2d8a810199e972d8a8101996172d8a810198e932d8a8101985532d8a81019a0ed61dae8ac1019ce58ee8ac1019ba61eccac101988ebe1daccac1019b6596ccac1019ae592ccac1019cdd52ccac1018a9952ccac100e961ceccac100e8e1ee8ca8101ad29ed0ca8101ac8dfe1ed0ca8101ac29ad0ca8101ab98ee5ad0ca8101ab256d0ca8101aaa16d0ca81018fdd52a4ac1018f5d528cac101a91d690ca81018e5d5258ac1018aa1ce58ac1017f98a21da4cac10189a1d24cac1015ba1924cac1018bdd524cac1018821e58ca81019d21650ca81019c9d650ca810189d51d8ca81019b989551d0ca81017b21db2c6c1017a8cde1dae86c1017d658acc6c1017ce58ec86c10198e62d0c6810199662d08681017ddd52586c1017d5d524c6c1017cdd52486c1018f5d6508681017bd51d8c681017b551d88681017ad51cc868101689518c86810149a5db2c2c1016ba1db2c2c1016b0be61dae82c1016de58ee82c1016d658acc2c1016ce58ec82c1016ed50dd82c1016e5509d82c1016dd51d8c281016d551d88281016cd51cc8281016c551d84281 (cond (Nat.blt j 7) 0x406a8dc8e65b0406a6dce985a0406a4dceb75a04077adae875a0407b3a9cb65a0407b1a8cb65a0407e5b96eb4b04067adc5eb4b0407a4965eb4b040676dc5e64b040674dce984a0407e575da94a0407ac876cb4b0407aa876ca4b0407a8876c94b0407ada5cb94a0407ab85cb94a0407a97b975cb94a040777a8cb64a040775a7cb64a04077387cb64a040771a5cb64a04076f95cb64a04076d85cb64a04076b7ab75cb64a0407a975ca64a0407a775c964a04076e4bb876ba4b0407a3a75b64b0407a1975b64b040768876a94b04077d75a964a040771b96fe3b040626edcfb3b040624dcaeb3b040622dc9eb3b040620dc8eb3b0405fedc5eb3b04076f754eb3b0404a3b87e63b0405f8dc4e63b040732876cb3b040767754cb3b0406fe654cb3b04072c876ca3b04072a876c93b04073f754c93b04073d754c63b04072b54cb93a04066084cb73a0406f7a9cb63a0406f5a7cb63a0406f397cb63a0406f187cb63a0406efa5cb63a0406ed85cb63a0406eb75cb63a0406e9a4cb63a0406e784cb63a0406e564cb63a0406e354cb63a0406ea437876ba3b0406ff754ba3b0406b6654ba3b0406e4431876b93b0406ec987b63b0406ed965b63b0406eb964b63b0406f3754b63b0406ba427876b43b04042587ba93a04042387ba63a0406b4876a93b0406e9754a93b0406b0876a63b0406e5 0x17fa4e53fd2eb72172fedb6429045d803ab0fc9738043f25d6015234ad00b97350419627667346e8b932109065d6ccac10fc932807acc842411a601e9bb73eeac101e9372fb6ac101e8bb73ee6c101e8372bb26c101dfb72bae6c10018bfdaecb9a0400e9edfc98a040778dcaeb8b040776dcae98b0400e3774dcec98a0400e1daec98a040770dceb98a0400608ddbb73aa628101db372badec101dab73ae5e810018b1db9fe6b0407e8eb7fe6b0407f6b97fe6b040061fb61ff9ac101d83b73edac101f83adfedac101fbba5fedac101fb325fedac1001874e87fb6b040061ca1ffada8100187087fdb6a040732dcaeb6b040730dc9eb6b04072edc8eb6b04072cdc7eb6b0407bcd97eb6b0407bac97eb6b0407b8a97eb6b0400618361fadac100183ec87eb6b040060f2a1fadac100183a0619261fadac101bf3727a9ac101beb71fa9ac101eab65fa9ac101ea2e5fa9ac1001830d87ea6b040060bb21fa9ac101bc3723a5ac100182ad87e96b0407ffd7ecb6a0407fd0609a1fb2da8100182487ec96a0400608aa1f6dac1001820060aa61f6dac101fd6a772da8101fce9f72da8101fc5fea1f72da8101fe21f729a8101fda1f725a8101fd21f6a5a8101fa5da2a5f2dac101f9dfc2a1f2dac101f95fb9fe261f2dac101fb21f2e9a8101faa1f2a5a8101fa1fca61ee9ac101aab723a56c1)) (cond (Nat.blt j 9) 0x1431061f832a5ca016a6464006ad17f1066d42a90e5f00c97540419bc065e520feb95804186a5f757d52900eba95054c9d86c13a500feba4043254ca016771bad8c8641954b63b06a56d8ec127e0ca95480460b5006801fd0b80325d4810fdc758044904aa931d8a81283f7292010b0005ecf6a707a42900321030490feb988058ad3e59377301ac3b632109040060e2a5ed8ec12a20a873180432a5d6011720a80fdca880405fc4e248dc0506eb97e63b0400770feb93804325cca015f8380065fd5d4d8cac43fae5e01eb93219041933005a987ea43666a7be0680633fc5165fc4ea0fd9818043f6612010fd985804dcd00fd9758043b88065e15c0d903f6d9601edb6329049da612d8ec10fdb75804196e7767aa321760b05d6ebdb7e63b04060fc494657237655ad7ab76fb98543906616d92c177700b642705fb64eb3b07ad8842410b8065007621004c2e3004e18e1eb113ea0fdb988050f5cf43f6e4e0100fdb9404fd403f6e1016640fec98805ecd1854ec6dd3943f65ca010fd973804197977d51dcddbddadbfee5c842410aeb973109057603e1c86010f8731807b6cc82415f61facec1c9fdb3a05eea1f24ca81661018d0a5ac56c4ee46e3362f426c065c9dd1d89bd8c86582c1759632a05abb98c84241db9e63b0401230fdc98804ec003f261011d8d4ef43f721601103f6e5e01 (cond (Nat.blt j 10) 0x1071218c9080fd8db818f50bf63c5f05ec067c99918a0032e4c410c9641807ae4c8241076321805189058c8281329454fd06ff341c5d8d5fccfc1e7aea4ca41001a81835060dc187172f542ac18e46b55f75a307c46f07e6f51020020e02fe76e0a713601684ffc2f85008803fd2b828828c698286931d8e810ca42080401fd57d3fb543f12ac1fc19a30fdc658058c819bb067fd7d17c018bd068b989950e343426e6150a41854c63b05c883ec4b92d81fc3f729601a4c873a04321d0601a54cb3b058a8295042014401f40f34a20a854180533489f236d96810a074499007fba9742906ea5cca4118c007bd28560608c183d3ef067c01a210ee47d063912fd9e403ae5d415ba53eeb97439046a5bc5485d82c15f03ea0c974180589615258ec12402d8c9410a6eb63209042bc18f14202021504201c8db75a0505cc828143ae5cca4184c973a0407384b2062ddfd1fd818302e02be3419d1f8e064d0f40321506010c85218050c0fe1a8829fa988424185a962a06a16d8ac185ba62a051810062b432a5d2016b54730019ec066a41b9b991b018018220608019e6067910062bd2a98816994a85d9af94076210804edd8bd8cfa98c86415615258ac12b52b372d0fdc84805b472cadb98a0419270ca854804321502010c85328050aaa16d8ec185a963a0616e98e81eb97219043faea201 0x402d8c841001aba060d1f063c818b66c190197d06bb818745621ea06600ea9670403aa4d413bcea32109043b10ec5f9f73d0600018b2063b802e50d41060a4bacb17b1a2354f4edc184000eb4350403adcd4100eb935043facca01ba5eb3b04ac43fadd60106088c86e82c100ba75006a4c842411716f52ff0cba93807aea58241009d018a4062801aa806088d17306af018624705f8789065a418e00feba780439d5dd9941879060dd9c4b13a2401d884810ca751805863385c964a045c54b0ca87b32b04018c8441179060a003ad8d41014f1dc018a60670a36a6001ab3060e418b75fb2eda75b32b0418a4130175015b4186f069f5fdc025d4d4106ac01836061e018b400b642506a1ed8ac12be1675220c872180485d8c2816fe3a813f061f81f25cc84241a87b63b04321cca0101d9018ac06aa14c94905f02b02a1486017f7985e62b058906a05fe6210904023c13b06a90182a4385e00679c182e064c41868062a080ea06423a2b02a47f4121eb9430904489d65886815fc1dbb98e00190c001060fc29d8c201200237060b55b44d8025d8c415b2360578202a96c1dd05c83f729e01769725928127c6e86325beeb942090401908001060e0186ea76c94b04b0a762080508007313335697295a700eba8507aea58e4106391db432a596010ba36656a008ac19e812a72d068f4019508c1)))) (cond (Nat.blt j 16) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x1063dc6c4689bbdbac6901d41a7e1a11fc0638c7b5062b7eb20594754e0b3a85cb4b06a16dd2c117d00b7427055cbadc8424117a42a5eccac100bad6ec18f7063ec19371ea7a562d0a80b807c0f31ec1375a7060a429c1f402ea7e4064f9fd95f1fb818f6063e87a403b2e9c100edba7056805d436a5d6010d8a7b6a58e410b3483b8f1325ae060900063d41b2d242a58ca010a6568eca8549045c40063c98c81dc192e76c1a2175b97ea3b05f1711bd5e10639d6c5f941b2997ba32a0592e8ca810c9721804cd81ec3fdde21658ca8100af16b02c81af0061a81b2206be01b24062a818e8063b019281bb7be4b80756600699c18780a60a15e40ca5318041f018237f9067e95941c01e418650ca73280419d689b1e52470659baea50e410cba8580432e9d60133dba7e63b0418bc1b26b41b185a964a042a402b406ba0186206d0648018e406907206bf018a24b01b37b6066cdeb93066957b96b002ea4c8138ccc6d018b931ac402b20638819c6c41afa062812b98d818a8063f91f0606985ac2e538cac1062dff8c84241336330ba4fe3b07aea50a417a600ab41ae1060ec19818f9062f41881ac1af5061ed2a46b1ebccd4c1b575a932a0451ad5681f006c24a0869dd982801a5e981a17991900a63210904698f8aea798ec1065e9e8c006bc018764a462c068cc187a062e193205ea16d1a3 0x116114327e061d0213734fe1db007710d08cb846f8033a065d08e57a01a256ba6ec1351bcfeb6329046f0afc0069cc0372190127972b6b70c76218049060880258c941019e01afc06bf86ec00c8414123b1bc7fd13facc82410818b6061a9027431ac803312303e1069a8fd4f52f063fc1b7900cc19d08bd9c826b04762726b4061d81868376069ac19366784e01b33ae00cbd9cc8b99c41af9060c54b431d8ca01064f8306a888bc6c57a89c0ad12e3fad8c2410e90ea001a7e0bd4bc064c81b6e36e0c9621805ab53ac032a229065f84801b72065d8193a064e01936063e18d032548601606c46ec68419ea6a962f32f4eb1a2064bc691fece06bcd9ac913123d060c4032a59811eb065a819627f22300c76318045232985b32b06992ccac116685ca64a0403232220b73b32a975c932a046940321064b4196d2200608c3b92c5f95cc40150808112b064e88a08ac288ec297fad281a5c932a043e94820100bf1ff99f818ee62206381bc07ed6a802590d41188bc6a448cbe4dbe9725d2810e71bf6bc27c1e01e10a9749621a042a1c86010a87418052859f4888192d01ba9ea019b75a47fe1b91ba064c06ec02d90dc11b517e1a81f00c96328046849daa5facec11ba1fe0a221600bc87c419660e8064817f01922064f81b3a5a07f46285e200c965005fd43d967fd5a377b1246615f10a6) (cond (Nat.blt j 14) 0x418a90032a54a0184a952a04b806001b6806ef401950d4100b6535041a6c267a84b63b0418f42bc0dca84804e94eed52a1ca810a8532804747d203721520120006db539c18af06dc98fcb941af57f14af2611fd163063bc7cae5cc864137e2b6985b63b0552a5ce810dca5480418f7caeb85a06152d8ec100df0187c067c09ec8cc1ccc067a819e80679819e406789df81ba806e9860c247a4781e72212be2b023a063a00184001bac6281fc460570dc9321904006ea81afe1fb17d6e0795d8073b6275630628c006be81ab106a9c371d920117a7c4069a9ae7fad8c6410c963180402b62ba2b477a7666f21f357068006ad154d21421fa648066ac19a306bd41aac4b51731766c19652b52b31f276501444406e801b33470243f718e0106aa81aa864032191812b0064b0182047a22c12e062e88b8a8819a01f346a01fbd7f418794b10669fd8c84241266eb9f63b0418f300b061b07cc02d8c8c12419a377916e42900da0906de099d7d802d90d413e11ea2ed2af7ed3eb182f8c85842c1226feb6109047e25ced86c197ba63a047b41a342a5060f4187b1ee4371f01ef2773611f100197c065d81974464460065a86b4584a900087a87065ec036006a8c40097633048f818eb53706c53d63b2e1065bc19614ffad90a410fb3b60fa23f5fa00cf48f0183f06c9d9fda84a065ddbdc03259481 (cond (Nat.blt j 15) 0x54a81fcc2af0b2066c802e5cdc138cbd0d4f5037150601487063f0accdb05b43064801af70e4078549732a0419790002ea5dc12a22aeba7310904a89525cc68100cd13b828952a4ca8100ff81bbb38a9c2a0d064d93c81c305300b3075653210904bac1a7d06b801abe062bcaf419a70a8732805521cca81eb7f63b04fe01972065c367add6810feca880402e6154100ba857043654ca01caeb75a049ca952d8ec127207527332701ab8cd018a44fe2b21b200fc41d8afc1a3f068f41a39068dc1c2307b06ff58201abc7e57717f92395ef061a4186b26efb6321904d3a437a064a373fa628134cccdccd94dc4dee93218a8127b5cc88032a58c1cae975a0552a58e8106d00fa81a3206fd81a3606ff01a382b8064d018ba32c0648875e8849632a05cdd2952b5cfc18397f92d15755bf84c972a048c018f41a5cacc6c15ed7290872108061f258a8100f90ac8183e26152836e3740dc975804b36584c963a0404a54a3eca763905ccbb24c8641eca3219056d16989ac3729d6012f101ff9bd98cae86c14bf5b9001a2606fb01ba9068801be4068881be6064068a19e01ba4065d019664b84b616d0fec848043fb292015818f00dc8408041823377367231220feb6219054c8c0648018bacaeb98a047b002150081458a14d323ae568106f08521080654ad86c1121254ca8195ba63a048b81aa0 0x50bcc105011f81cb056800b932304f67b3b1479062acdac196d3bf062b419b542d0fec858061532cec12018a36675bf0659fb258ca410dc96580418ab00ca933056d02f32bae5e810a0a8c965a04a91aa1abb724842415e9011d10902f0d88ff8b0b20b83f60b37419600ca882a1502016ab6e15e56bb064cc04723603fc06fd2a325d68106ec01eb29fadac101fbc193f3b1061fc19a752b011b83e0e891a8f07280cf02a4c8601759321a058f002a5cd0100a975204025cc8c10ad6a310990018c84817e8188064e17f29db2cec1061dc05680096323044b553258e813ee3e60a2018cc18b57e300632100419660a762180450a226f06a475011801bfd06e8c3a81c630065425048d81bc390cb51067ad8f41c25121063f5efd58deb5ea4d9d4858c2c106588192e3a077862e634854932b0419a3065d41937065a4afc1ec1b784f97b37af77f7a5063cc186ddcbfe3b04290ba535ee974b32b046b0dbc371486012705a200ca9230445bd54c962a04667e670417620a049c40291c5eb92a05abd9b6486cc2c1621b30b061324868154a921a047ac2a1042010b247e759010bc1bec07184299f4c1bfe0b92fd06abe58c842412b71a50e35720a65305280fec54805c065cc1b684019312640aa5250a94615862edb7321090418b2062d317adce8100dc754043714ca01001be5064d01c3a53a))) (cond (Nat.blt j 19) (cond (Nat.blt j 17) 0x106ee019e10029c1af806be85c01ce7073e03d85adc072c17917884b84bd9dc7fb6b0771ff9ac146a47c065a818ac061e0be48068c019ec3a22fb42612e0dc8418045804c2125486810085412044bdcc5be4cfffad8824132236095ba62a06a56d8ac106ebc19b8001cbe073bc59c1af14019632f2062941aef5b95ef42577b4b93f100dca7404372906015ab0a73218049eca962905a9c6066f4fec494c8c4d84cf23add68184a973a07fadcca4100b973304006ddc4b44b92c8654a873a049d44d441366eb137281a2b200071f212a58e810e712b13300a5412043f32a3996c11326e7271133181a27100071ac1c7812512676c06fa41bbf070b819f43f00658018a236c2e3179067e8bbcf883883904c04c72bad96811310f806896616d8ac1004d4fcc18b306c06af41cbd0bb130141be606ef019f13ef3ed061fc182b1766a92ad065dcb8c5cc3d05dfed88424143e4360bc3374203be0be0bf0e012c001cbb5ab101a3f068f41a3b06f891f58ec18b90d59c371d4601010b5fbc5bda9404a65fc067130062d0dd0727b10a8418265aa7f46019767e054c972a0402e4c841065f86e59331001cb55a5062c45ad0b422c384a5e7001b284247eea58ca41629065ec183f012801cb256a5a206106ad04a82c0db91f0ed1311267e16842a0c1b6b062f018a854c863a042f508c1b25066dc18af (cond (Nat.blt j 18) 0x1004d1506cd01b2c481868074e01ab41c1b30152d01a3c4684664a800eba90041bee0628c18af3e6a5c864a04481529d8e81068a46062c50d42c85940441b30ec85439044bc1b27341863074cc1aaf00654310418ac06c9018b806ca8182e1e62b2eb6fa3b047c47801a3f072b95c43fb2960106dd88190c01a242f13bf23743e068d037214601061c723ae5e812f52b7062b07fa3210906165c868123223922d060c819f20019ed1fb2a58e41262013cc58418752f02b2feb3219047f59f80070d93cc6d58dc2c0ca819ff070e019fb0dc985805e890991d0372a16011b91e54ef6e92ae1fa013c0480ef81d2217a0b106c901b220680728cb0e70eb0dc540805cac192d73d18c9c6dd1e4206ee818e3063ddc9c4b419bb4711bb12e13747f0689d0cd1ecdf108c4013b8ef11e019be430068991f84d821ba736066e819ae726660018c44b04ad1bc04ec3ba4764a0073f85c41bb70638018f472412a066e018d1b86e04804ae93258e8112113313416d47b1200688d1843f400ab062071f450e10e572406bf01afe174073ac1cfc0fa7a8072d17f17a17984c84cc34e63fe40206eb4197c062f97d858cbfc5913a1816c0f743e4365c187e018b419f5067b50ac4d4c8059858d24d45405e6072c81a34067c0e98bfd0a81a201859418b84a8478065d84d9c8003fad8c12fc36532978636724a 0x14f94721b5012eb73faa281ea9fb3b04006d84ff11074e51ec1a69eca954904810abc1a3c0c1cec0a21b61be123063c829d8c601001a66ca9eb6b041cf107394aec1cae1201b300a975004b8ddab2a7acec1eca9439048ed7c9bf01b72001a613f407190187b2ffeb6fe3b048f81aac2bb255a00372a10107906a8402a61401101cc1ca5938cac1076a41b6d0a96218056a1c9818e800aa4a88e9bb2a592415bc06d9889c00629dfcd0f81a6f001cb806a80c901b818a6060c8a981a66001d27171441b7b46973107206db41983fb29e011695b453e0c187022306a881da206d98bbc4829db2d2c126806385bec016753c06306f06da81c33093b81a764a04e206191d06d90193e014f41b81da5072ccbfc1a7906bd41cb50748c5b4d06ddd195cb4f981b2b06da41b6d42b0e2dafec8a04f85c932a043f69d60127e1217258a81068943e54ae9f725a8122d5e8065013841c2c06dc41b75061e725bacec11743c8950fdda8a9f6bae5e81c94e32b043fb69601a5dc94a040531062075941ae106ce41b3b06d8458403fb2d813fe068c13fcb54390418bd06cd5d301a650b400c985204032e14010b35a55773f0854ba3b0403b2ccc100b642304b907b402e509c1067e4186300feb35052c819be064e14a83d8295ae07f4890186a2251664a80c4c54981ae00bd2ef279c96e32b04000eca8504f)) (cond (Nat.blt j 20) 0x14b50c1b7336c0feb638051fcfe481018a806af00061cf73fae281069999b91d8dd80075c81b6f077b401950dc11b842313906aa9a88d9c1aa026e075f81aec2316a806988ff91d01be01b96285b20b90e442585a932a07b2a582414ac016c50e773fae6811250bf006fc3801df70778c1bbf06edc1b3d241d7906da41b3b6b10779c98c1be92694ab1be32662700e6435041ae61333efc87e64b05a841a3b0b406db51b65d6d8ec1974b63b046c16a435a74bf85a974a042e8006ac50da165cca8143326606a881c79002e01def06dd41bb506edc6dc1d6d07706fa41be506f850c019c19554bb06abc533b0ab27b2760af093a418b32a23e80018b606ba12e81aae0b706ed86d81abe089a57f84ac2b018fc0ad36362a0af4332e72bb063801aa0001de706eac1ba56255e7061fc187d0649c329886015a67620168c18614bd06b846cd2ac2d01deb06dc41852dc32a4ca0106ec91c14b14894d09069c93901aba5325a612727f181daa0af32a00b3213041977067fffac842415e2069e81ba6ba9642906993acac132f5340691bc479017d549c9c93fc6ed1e1de725ba8ec100b943104be418fd5bd06e849dcaf55f418b5001aa20ab06ea81de2062816801ba0089d49d8eec9dc0579061fc1b3d070e919d48c2a81de106d9c1ba91a91fe0a6fb3210904306ac14a15f03f6ea590e41328062 (cond (Nat.blt j 21) 0x100fe9350403fa8d411eeb64fe3b04edf717f92c116406964cb32a061f2cca8175cb32a041afe62632d0d87218045f0bfd8855cc8b080c8520804037214010fd851804d9216588681129a96b32b0772bfa6c13f200784bc7727f9ac185cb32a065b2cca810d8521806177192813be2f4dc6fe3b048d372bedac197c632a041aea0a97218057bc0063881ae2634063c8197406bf81e1fb80151e83070849d819717256ad0659c1ae14791b6176065cc1ce6362669633b64e32b041bf60128dfb41afb065bc193f477001dab078d86c1fb06c41aac009c81ba706de41e254e92a75c1b2563f06fac3077b25d48424142106be01a7e069d91d00076a01ba50788ca949c01b774e7541b2363d06ead81ef362076d4f24a06ca418b3072b81aef4732198c5c10b10e81a794ab06447b06cee5d298ec1c8ea97a04206b8ccc8d850e973754e3001b7427d06d901cb9071d0a073a7faa58241ea9f63b053802ea4ca010373faea8106dbd2fcd00dca85041b20062a81ca546a06ca81d21061b0ce49dc1b3e06fc81bac47672206bb91c41a6c47200ca970052846f4187932806cd41abbb9ea75a0772ffaac1ea7f63b040075e81b77077d4a1e1181b694b9b65e63b049d8dbd28c9841ab25b873411ad18d08e01bec074f97c11c1e881cfb1e506ba0883b29d824147b0a9732805ab11a87e0b008f81b65 0x16711bf0032cc860132b078d00072a93e819fc06d881a20071e0bdc258c860146c0a63218041e38067a1dd019e00bb066a81b7c06ea19c9cb019e606a807d47d0db01866225072801c2836d66e066c09e45e8066f2f40a34f80a2101de106e9d2c0037261010b90bf06798193e06dcb73ee62813b16f706c94ef90a9ee50a4066c0a04f507e071f01fc1e32574060f0bc54e934f40bd241972205ec3fa4ca01071c41c2f061d4187752f181d03e148601076d81db285feb4a05985794faed398ca81065ebb2590a41572618ec0075b5998bacd4ee0749d2fc2901b3c0b70dc981804186f17400feb94041e13b41d029d8ca01078a55ac02e18dc15303a633d56d3e400eb835044b07a44a837258a0163867a06cb01b70d8fe96a04361886010d8f01db606de84976bfae281001ba426586a932a043bc006a063d81b938c1b01c66071a81b41c2807881588182a2bf074bc1970064a803ae4cc13bd00eb633041b3c06ca158c19c1c3e06ff01a3625aa9ac1ab01c361bd47913e13d5f837c00ea637041af13b53f41601cea321f8cac1b97e32b04cf81ba5633974a32b044f81b01c818fc081d353a007494df40427fea9639041b2c074008247d81ccd06cacce98bc4ec1bd5425426001d69070e01c6006306ff8ad403ad90c10603e9eb6420905df2d93a8ec137e4f432e00fe4350403f98d41))))) (cond (Nat.blt j 33) (cond (Nat.blt j 27) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x54bc3e4cd0cd4007b9819a21002ea5c8184a972a041d645c0065bc1bb1076a03e612e98e81328fea6109041969301c35952a61b05101acc2073ec1ebf074841cff0e507b94ce14ec490198306fad5c4bc006b23375a0064073b01ce8073985075f41d7306a981a32066881a38069914ad2b448c1cb00f00dc984804780bbc1ba756f57463bec9742905ab13a53a01a68495dc18e84be4ea6e44ec73b25cca41001801ce833306eb81d2206fe01b7e536741aec06ba118dfc81cbe070901bba07abc1a7a06ce138c3078801be64ef4ee0f9062b85e62b0418e55fb471001aea461072f01ead073981ae67f006ee01b364e1073893819a01a78070881da1069901e7b07380196832931ea9e81e9141ea54214c86010feb848047a87a539c18e25714ec060a9d4e98ac146bb8ea75a041dfe6bc503981970181d79075b43a87a802ea5c01fea7329041bfa064ea5529cec1b8ea95a04006df432ea1201064e87b0006eb58f41a6d06aec1d764ba4b953e568062e52bc7852edad46fc032a10811f0141b7a0c1b76319f12f42a5d06014bb002f32a76dac1064d54a80075b42f802e98c81fea6329040064d4bd81ca9079e81b234ae635069941cb3075b81a31072b5ddddb41c731b70873218046e12d418b053f4ba7f884ba62a050e41d68077b5aac1b710c2d4192f064fc78402ea1081001b6b2ef 0x58d08c216a5ce811764bd1750c400cb41c367f2071e840d873280763ae5e81171174016ed2e4193d0ca9738041b7806e981bf4001eb66f9181bfd5a26972ec3ad3281c8070c419b307ca4598bf4dc41c754703ae7fb060f54c01d210ec854805fc0dd1cb0824206fb1694bc56e0193a06e901b7606fc8007ad0ba8183b0708d681fe41cff46e060dc182907c9c590beceaceb1bcd8accedf9c25b737606dfcde0937929fb4007281529cca812fc3771dfac8001eb16f457d5522e73a832300dc980043fb66201070a9f981f2213f2f607280eb11a4e9c1dbd06e9059d6c81c7c2f72f92ec6f05fa00dca80043fb6a201101d20072e8ba4182206f936badd6812f00da532805f900076c2a16d92c15b01fc06fd188000758c1c6506f9c1bb96bf076b81abf069ac1e39076803fb5d60100ecba405abc1bbd11b9430feda48057f90881af0069e81d34074895c400d7632806935d8a81a4d763a041d2a073d95b4000fecb5041d756aa00feb84041bef00d944c8f074b81d2c07bc95d03c81eaf06fb053819b006c981b3606f914e94a81c3610197c12b074078c98b94bff98c8641b85e63b040074ac1d290ef0063213041b32066b01be0526070c81d24070981eee07aad5c01be806c894d8cb41ee8076c54e5ee99e14941bac069d0c98ce4ca5ed01934064c0ce00214c90152e078c5bbcca82) (cond (Nat.blt j 25) 0x57063b81a01968064c89f802a50d4175dac1d657af072a41d73074c427e50d0c00067073e01f32674064f02882b41d7c57a065a819a4060a0ce9201dac18eb066073dc1f3167323123e07a064ec2842b0cbc1d772dbe41eb9071ec28803f6610120500964270418f9070d5a1f20d7621805a6f5fb25a810029d3de97659281fec9639048c9a9000638d0c41e42902846d96fe3b050c52cc5a49207f4cc0042f0770a207f00fed84041801c6e213c61765928106a8765bacec185dc94a048d90b2532cca814adfecb3090765b8cac13281f5001bc1e818e928788b31c8c0071c13073901efe66016b06e0790764fa1610e85218041eb907ab41ea307a841e76735061d5cac19c19350680759d28debcbda7eb6b061769d28174a932a041f720da72180418eda7c932a07fb2d0e41773074dc1cf506387fb2cca411b9964cb3b07b27ecec16f80053f0073c41f6f76f1e806abc18ed001e6f06d06a13f073e87a9981ca0fb989d1a4192a466074f054ee56d07a89e91ca9c77b6a59241da9eb6b041cecfeb6439040079adca019204353ea072d11b21698ca812362376a97253fb4304e4001ee306706407cd96bcbe58891f45ccf80ee85e4ca8cd41cb4070f819e07fa778073993381cf0073b81cec77e77a7620ec85380437214a0100dc85204037294010fed858047bf6bae6281070f1bf836fc (cond (Nat.blt j 26) 0x43c03b42901cb7072953cdcbd7c029c1827001ef10a90ca6328041d390ee0eb091bc2895a81ca34a172d003b438829c1d3800ba63007fb2e8e411bd075e1c4f4073883a09a01f706b26c8a5af995eb0a42ba7a8073982ac1b2a2559d1f800a40b9079981f991bc075ddb073841d3507dbdac419790ea0e72675383692641a751a8419a7076d422770aa6e9064cc1f08c807a8073803a42f819680787ea075b01dae0a3074d01f6e6b06a00b60b7077e80369d501a5dcb4a04207736b064d93dc1881b401a16b0068060d41849b81dc07a40b47a20b20b3072f01fc1d3007da9ab11c82e83943881fe6071c14f802590941371069060fc19a1076bc227145f065d41981fe14721a117f003806d41d702600a36e215f18ef81c3e4ab53f003882fc03fb6d0100edb63041cbb07a1b2075b48f41cf1101c6b36d070d4183b065f41dab149b4281aff6a3adac16c2a18ca013b9070e52994e80077074a01f626a4065b02f42e86bc1d6a23a52b33c17a1d9d0197a076a2976d928126907c6bb064941b88900072d81d41d2607d81a88196a0bb0b81ad075a08e3adbecec123046d0712ba3e42224ea7eb0076202055a419b04a20a8720804029d8cc1417630a0418ffd87e32b056801d69761d28126101dc81e7500a96330402a58c4106b1a3074f9d698ca813b307d0729c2942c02b4988032e1481 0x1ba9630907fb2e82410738005ba5316f92f5001f277e40f20f30bf1f7075c04944892993c419e2077d030a08968444b876c76685d974a04bc87b149c007c942f529019e0077c93fc19ba1f5076c1af41cfa1231202a04eb7e00f20f30def9bd93f0bc82e42e08e41de4749632a052901dbf060cc007bcdf801f230bb066e06f9ed128819be077c07cc1dae6bb073b13b4a0ee0ef073e01d6c00b7637043d44803f41ce7072d548c8ec1aff620060dd2f1289d9dd84365c86013fc10ef01cb8070f01af85664ff97cb32a04b97b2fe8ec1001ee800ba737052dae8c842416e497ca32a041866001cef0b20758c1f7d6bf0669c3566377062066d41de70819af0ac246d41cad07f95eac8cc0081da20f70ec0b107588c347a41da4068520073b83d09d01f7c6be0670662352716ea065d81942997dc2d1fe02c02d81d7a2e67b4073c9d39d9007b50f60eb0b007584b307a01da30674ff073b41a6f101ff7072846073cc1e726f1142a8190a8d0c8037215010b3095b81828077817f819b2072e01b3401ecc2b84073c41e700a80f40e9074fc9287981da10654fd073ac1a6d00ec98005bb81842c02c81cee0f03fd7603d2002073b41c7d073a42b03c844ba6f13ed066a41b8007fc81c7c381ff407f983c43b82ac78c1d7e26e074f01f766b87ae063b819ae07780206106022f4fc6e42e00031e2))) (cond (Nat.blt j 30) (cond (Nat.blt j 28) 0x5ec9ee01b44a8025d484153e85da94a05ea95b32b05586a52ccac10da9518041a3907994df946508281221642b30b043a40060881abe7db1301310fd076b81fe872a067c858c5808d41df02e0138073b81a3a301e320819b22255800fc076b44dc5896a5cb1c5b50e4073edebca8c48438c0060816f07f9fd01abc7500a0b94a5ff84c04c43ec8cc014c84c1077bc0194c9010096531044ac4b019c1f3a0e87218041da807f89c9019ec13d13a077a8ae84c818207f6730eda953905fc4cacad070739c1a33141e2b3159dea419ab0e30fb726a64c93b0617699281da6eb3b0400679c1ffa067b4eec19f50748d8c41b633a9062ccef42f4365d0601068f0f8001332280778cacdfe5ca41de5009652504abc1c9d6a58a813d0dc1e23067c418afeda7639042e0380f80196c002833077dc183306dcc19b10cab004f97ee5ac06ab0480484d1ee7e413112e0eb223076f8ab81d7c1260782790c3c03b818684b30e4077daa5ad0ec1060c42fc006bf81f6c06bc03cc1df46f74b1065f8186612228bd01cf25292f752852301fb41def07edc1eae073dc1ce7072f41cbb67572f071ac1bab06c9c1a690798c8fc1d250fb065d418f10fc5e8067ac1e395755aa147ac22f14b02f5061943acbcc3b4bd83c94b80077b81b9de83b2176d92810ad52dd96ea3b055a0006684794bc4e003f84a41a2c (cond (Nat.blt j 29) 0x106cd418b3061cc1f32079d41d3f06bac1d69061c7eea58e4106c93eea58241fba642905ac9d9a1f2992812ea079a6ea7d8ec10aa4ff001f7006c94aa01db107ea01af31aa17f1640b30a61a7077d4029d8dc10a0c01bac227a73210905dec186b0a00db0ca7218045300622065a419210bc12b074fc02e4c0c106ed9c864c2c16b8001ee04c1afe07f2310ac06e881eb4074c8af81d300a0e0021cc901066f40321c8c1101e08f02dc499094186242e5b153c062f01d3a066a8ee498d5d589c3aa5d601001c89849814ecd9005e5768078063ae1f2e8e8114290006bdc9e81d7907c981efe07bf01bbb43900ba837041b20068e18d5d981ea6ba7210904284d87ca32a0419e206399d8c007cf84c81de307ff5cfc5e05d49a81e252f516d2c19f3127281e3d068ac7dae0c84241075b81d6c77a77800fec85041bb5066fc1a331f37602be079841e3d5b75e90639c186d7b93340c86328044cfa1becec1321da7e86b044829f20ca810c1eaf76500feca504abcaf402e7473060b41fa7001b34061c1dc01d66017a48ac1ae9060841a820caa5d0748c1ebb001f2b340534060a579c1ae713b13c0682297ff126076dc1ff1733566081e3b068841a29470565074941b7d00182a5e622806b9819d4cc182813a13b565074c090a806313813907d8c5ac5a04948f41df82e8160079f8a79b7b00ac 0x5ccc28e5066dc19b152a583614ca01582824061d8a72152a001db107de01da706ccc7e07d41b6706fc419bd078e419bf0a0cc1def06dc47801d3506be41b217e507dd81df706de41f721e607d941dab0a8071d41a3d07ea01dad0696ec07bac706bbc32d506013f66f054ba63a04fcce23c0668419b3061bdcc6e82c1632ba0b042f8d6ef973ba2b040077a41f3f0769c18c1ee5076ac1f72076841b2d1f206dac1da50a2074bc1fa2077fd886e82c16e8068c019ae2b930d07ff0fbce061bb63ae5681fea621904fc0007af428ae07cac7b81f81b611b61eb07b84bb01df507fb01b374ab6bd074e5b885feca62904182c00a9623055cc19a91c83ea849621a0484f53ed068a892b30018a907ae428aa074d5af81ee306bcc1c7707e986c87a879c6dc6e01ebd40c6ba24406b84fa5b8cf9c010c40010669925704a7060c0365cc601001ff207e8c79c791548f0ec841804037210813e30fed848041831d8ea95a053b4f9402aa0d854180617298a8106adce0025cc860106addca002a5cd416b6564ba9320905adc18230a6001eae849321a04edc197784ca63a061329ce8153fba63209040298c94100a632304029cc9c17fbba6210905a0b507d06aa8025cc8416ab6ad001b2c2af076b9df01aee06cd8187407ccc1d6006bb01d6a0c1b26066d1bf4006cacab81dad1ddec1b6506bbc1aed)) (cond (Nat.blt j 31) 0x428e1060841ee3741c3d00feda507b7f2ea8110b9aa5b2cec10b8070bbf2cc8641077cdff800c28ad0da9648044bc5063c41be1078bc7d000c1cee063c04078b81fab001ef712106fdc1de1001aa0073b0de7b6bee6c1063a436a4ca01078832a7ecec1edfca8a04007c9430bf22c281e2307ca41db107ace1ea58a81168078986985a4ee00063a41f2b076ccde41f23201e2107b076fc1f771f70a2c5fc41ab90a48c293307adc1eb907ac41eb3341c2d0a49da999e06123076d43d859c3dc49418e7078945471ec963090658f2c2c10609c3b69d601062e01d621f53b41068800a3fc292f07ad428ad07bfdfb41ab5674076c43c81eaf241c29101dfd077076ec1f736a20ff0a48c01d90801162120063881e20075f01f22076a81eac07d99fd3b658c24122417f1623b10018e207c901dac07bf060709828ac27506df81824071881bb07f20ac67f075f96d83218c60106194010307be82079b13bd5d00062fc28225a106dec9c837685ec06adc186167b5b367c001ee607bb8206780fb001fb22c001f7d076d81dac06ce07f47e8206de1ff81e6056637a07ca15c0007da41db1077cc20a3b41ef507c9c1b4007ff41db407dec1daa06cd87ec1df206dd07e01cfc06af81c7807eac1de4078a15f028ab0a2a419fe6f1067f01de607ba878c1eb806daa5d2e8ac106adc307c9c1f214fe (cond (Nat.blt j 32) 0x1731175063fd5969765d28137853c0a851080545d082810019730ec9858040065c52800065c03b26120100196e2be00196d1bc00196c2ff00196b00dc982040065a49dc007a8802ea1c0100196643900287000cb7520400a298025d8dc10028a46230028fd3ad0028fc5b60028fb00654330400a1f4026188c100287d00976230400a3d4019509c100287900976130400a1dd700192f099b460648c28f4071ac1d45c00069d8296c08297c07c800069d42963072079a41efb0a3981bb506cb4182c00974370402590c0122a7b86ed07aac19fd5e9076ac19a70688c622c534060a4df4192d43f015881bb2064a828636684e5063f95c832297b706ec01daa56ca76cb0b0419ff7ed37400286f064b01928666063f0036a58c15ed53f0a0f01baf07adccf81b2906d07cec1b81e6316806eb41bb30769c1d6b0739c1bff43a569a96cb0b04c872c2c1a96cb4b059b0a07ca9ba87c8ec4dfc19b400fb635065d32cac164dc32a07b67edac10a58a17b592810ed975804cc3b5becec197d632a040063fc28620a4e4296907bb41ee9077d418fb009760305ef8d950b4be8bed1dc353c067c0589e9ccb1988293e6e0974cb1b04dd000a4d8296607ba81ee67f6077c8025d49417f606cbdc86582c17a31bf623067a06f818f832342a368018078c41f330ab077bc1fa72418f507e8c29330a58c1ee7 0x41d6807f801ee66f40626f575b321a04ba929c1d6a371d6810617e606257c07f9005eb2019c283f066cc28650a5f41efd0a3c81eef07fbc1d6507ef41ce767f67a07be419e97b206fcd5c0d9c1a31569069cc1cff0a95418041fa252f06d894e8ee41cee068b13dddf6164c86810dc95180545d882816ed95b321a05e6eda8db95a04b880073c8193236067800a07fa43c83d01af307aed6b41db50f34e00a6c0cfd98c1fe107f8c1901c6b063cc18ed063c403fb2541079801c787e3099d8193a064c0183b5e20028ff7ee071ec18bd076841ab906aa4186b07be419eb070c5784037290015f00dca40804192d2e400ca871053e18b00295008106fe53a93f81b27dae985a0436948601003a83079f04e01ebe083a039d6d58c00081e7b13707af418e9079e43a4296f0e437447517600182b0a0c96e01c8296c2c2bc02a58d410739418ab3b626ea4c42415d207dc0e941eba0b21c2a0025d48c106ddc18aa06ec45ec1fb10a1a01e7f072e41e3713e13f17506bf55bce8dda129c1fe107ce419f9067ac01504081a8dc97a045f6506cc2c12af6b90da9418045e45e05e8006a0a0a96c01cbe441eb40ac0a7cb3210904df8b472a58ca413ad06ff8197607a99ad02a5d46016b4065a41cb1078bcae8aa0aa919c1c332a900dca520419760a3b9ce8207e91f88a848b41af8002ec19eb63a)))) (cond (Nat.blt j 38) (cond (Nat.blt j 35) (cond (Nat.blt j 34) 0x12f95b2001d2d0a5ec1bed5e10a994286907fac20c1d616b14bb005801d2c07cf9afcbd0bc02a3e0a0d0799eac00a6b018bf1400a791b8829b50a0a8183a07ff81bf80a5b1af41d78201a7432900ec7540440ec54180407ec064ac28270a08c8cc1a6b067d42801f334e52f80029e06be074e828e522006de82a588201536004e029be6bc074e029bc0a38c1bc282e0a0b1fbd390bb01d7406be3fb1d8e415a5069b4193526a0ec7518055d9c07bb169c187f0759000a10a70a1e5894292206c0a0a41d7f07fdc2e828e6065dc30a6e72a58c241516cc1fbe0188c2920065d42901f27065fc1fc2941c73067ac1a828230a09428290a4902bcdfc1b3306098df01efb7290a97528056958b0bdc39019be2e56320a3cc1dfe12906ab25d32cec136f2c1e69076a41c2da76cb2b041821142962067a8de01abe341c26533060981828fb63209058cb2c2c1064f29f718e8101fd9ea81c2006da14fd8872c2c1064e7b63edac185dc62a043b61520100283926507fd4bc8bd0bf0196b329365ce81a4db63a05fbd5bc1bf706fee5cf2cac107a801e34631b20b065cec86c1070d000718419b90a1ad807fd41d6b07f8c1903a1ee01bf90a6a41d3d56f06dcc1ead5613e00073212041cf4079c8fa8bac6d06d83571063941ffc07dd14d6a36e5e81701a350689cbb06e5e2b27c6dc6d86e00541ff2 0x1068c81f70001b59c419bf0258f2cac1079cd78c196b001dba06bd81f2a075c800a2a4ddc28a70a29428a10a9ac2a650a8a080a49028fa07a9c1db90749d30798418b3070dc03eea541065a1ec81eb2065903ac3a037258e01675564061b81f2d063d4296806bb41a336685b1771066a419af169065bc1f7b07da41d0296e068afb5fedac1075b81e7600ed756041af31953718e81243b5502016af072ac1f0928df000a1f82a640a884287a0a8f828a23706bc0a2801f3607c881974075a81e72072b81f7807da81af0068d0296d06bb81c341e3072e81c30062b01f2807ab2e98c8641632cb1b041a2c06dd0186706dc01f3c76a6ad674219842923066881960edfb98a0458613718e8166c06b0ed84080617718e816796a8072901d65cb2c6c10eda84804dcc00a1d42a3b0eb0a1c42a350a1dda841af906c85a941a3d6a33b584a732a05a9c0073d6612d8ac1064d82e40074d429a37fa06fd490a0d41fef6af0a7d019391028730a1b4286b061b59c029fe06e9c584a962a040372908107967d33c07b068841a3707cfcc901e710768c187d071c59fdbdda8c01829bd0a099b941a7c074c829a07f70a0c9ab0193636307d901bf21029ec5be435070801da2065901f6807ce99fc293d06af8957c401eb8070e81eee5f054a962a041ba16a37e306dfc1a81ecccb6bb1d68101cf002a58d01) (cond (Nat.blt j 36) 0x16828e23b0074c02066b01cf0065f81fb0074e0293507d881cee07db01d286c18ff076981eaa06ed818670a2b03b400aa844c990a384ebc1f67069b480a8ec1fed6e906dfc1ba172b72507bb41e2d06bac5073cc19a16a5074fc1af907dd419b36b507edc1fa906b8429ac06f8c1cb187c963a04286c073e02a6f66706294306dc81bb40629d9ac1f7c6ed072a01f3c538060c81aa46ea5e00a291c941930b97f63b052d800a2a02838064b8aa99cc1a6c001fe907ba42a3754489707e94297e072b41b61073d4371d4a010628420a29828360e7064b0aa19c41a6a001fe707b9c4801fa3072ac1e2706ef43ec2a3507d841a674c1baf06289aa5ba01b3d4b2064ac287f3f7069fc182d0a406fac1faf1019a3001f600699920a2e8ea018f37320628828a40a1f8287c381e24181bae1ad6a007dd81f4814407b9820ff0fa6a80c18a1072a01bba06689b9c187f07eb828c04419eb065e55fc293c078cd6bd7816e81ca1001bac0f86a6061fc1bb80678018765bf0728000a3b41fa9068eda941dfd07de419bf065fc00a8e41e22078981fa8068e9a901dfc07de019be065f80079f4a065d41e215ed068e7f258ca4107dd8197c001f390a3c42960079bc37299601079c0a0a2c8e8029e40a6e0032a1841068fc1ce76bb00dca82041f781c1c3e7281036a596015af079dc4171077ec03b6a101 (cond (Nat.blt j 37) 0x143b074070d9dd8dfc61ffb2e8a4137837f072d41cf507e9c1ce362d062881b352e906785bc418e7a74cb3b04ce0369d060100f20e34d9c4fc1fe2075904f828e00a39028f80a880286207fa01fe60679819ea5781331418a543707037bfcb210907fb2c8241874cb3b0418b2072bc1cef7b1072f4ccc18b30072892c1dea0a9b84ec1fbe13c3b51360a2f81e340a2b028f407b918e01b62073881c3262a070d8db018b40f263b66a5ac13207ec828b23610f4130ed96209040141d620061c03fb2cc10040a3d4010ef800c28f10033b40023be0028ec3ba0642d2bc286a53a081877077f018c19be07ed002428eb3b92818d2b828695390a09c2a610f6104f81e35084c04ad88c1fb3062071e428ab064f81f6b076cc1ef736d1731b52b7060e01a797a44775240c1b2706d1c1fad003078d04f41883d480a3a8ee094ad0a1a14e028260a9802920066a81db2075a01e2200fb935041f31066ed4881fb1475060071dc18360a2a5e88ad41a770018070a0902a3e0668061b71a007ec1f436141a760a7c06cc2561066a01db407cc01970060d5e8407c6146d81faf790d45fc4069d429ef1b2069a41ef316f076bc6c418347a047352006c8f25becec187dc32a0419ad07e9c009c0ef0a5cc6cc1fac1a40aa885f028f00a0f969157e05c1c24079c01fa60fa06690d981a6c0026dec108c3b80 0x41fe87663fd07dda97258a8113c063e04f400640660630670a3d028fa0a3f02930242966075c01e2407a90513307d884d51c81c262251a777c06f901bbe1af076b1dd84063dc3064b01fea07f981aee067d81bee3f66bd0e006b81521886813fa62f63813a76313b070fc00620610a4b87075b828fa078881c240c97528041f3f1ac063d08882ae207fad1bddcc28f313006ef7727edac1079d13901e7207a8069488c1a60079e02836081ff606ec919c3067c8282a062ccb0019ff12f06b9d5e018fe63463201d726739729074b17f41c3c973b62b04187d46706bbc075e6df0a7ac28ec0a3d0292817016f16a07fc81d7416e205e91a81bfe1fd063c519c1fe66f83ab075981b780c1ab8067d81ff6067e8fcc2e29372ce8106ed5e858cc3dc00a49828f21fb0aaec1bfc6f6168063bd1a07f45ac5b428ec1036a58e0162700dca9705cc005828e90a48c2074e41e5185df41ba7018641fe007fb01d6e0a4881faa065848a005185d616807fac58c29e40a3ac1e610a2e428ed079b429210a9ec1df72829f006ac4f8cf90607dc41f2507bc41bb766506fc59c81cef32a6370718c1fad06ad41e257af0c380ea840da9748041fa8101df227501651516607fa459cf805855b0bb4aec28e1002f41d000a99828bf0a2b41ca567507eec03cc491077c82a780a3a01e680a39028e60a3f018a9))) (cond (Nat.blt j 41) (cond (Nat.blt j 39) 0x1074f81d2e071e3fb2c864100293e07af850c1f62062e41a380a0b018f9064ec20029829da8c1cab07ff41dc007f0a30a50a6068f028600a680184293c07af018fd6bb4b2070981c3c7f807998de7fb2a4e416b307fec18f652400284293a07ae9f6a80a698296e6c1ee407fb1a0aba110678c1a620a0e03063edac81e746a47f50fc8518045ac007f0a20a10a31029380a5b1907fa983c19e107b881ff407ae1d6a64ab009632104fb81f2f064a1a9869a152a4ec15ea62c3fd06be82838001f02801fd607afc29350a5a41fe754c066f81a3d0a0cc2ae307ad5a5d80ec965805a88292c0a4c0292677c00a854305af4032a150167c07ca81af66aa874c93b0615324ec10a0c81820063c4fd0fdc1fbc24fd90bc1aba3050648a152486c1074bffb248641873c92b04007607537e064b81d3a873cb2b041a800740750a4a81eaa3cc341dba6780a5c81dbc0a48829260a8d46ac1ff400d9852041afb5ff07b8c1e6f079d4fbc1aed0749c18ea0a0adfe5ba81fb5fe96329041f2a06ac99c01ab00a0981da81436950601063e76bb21681064a10941f20a4d873a04006f37854a863a056df6a3a5ac1002935081fb3181fbd6fb0a3e429215fd063f9bf58b41feb63807aec1cff001a81ac507ef1be8292007a803f25960100fec97041dae0a7cc28f60a4c9ee99f5ec01c285fa063edbe860e2 (cond (Nat.blt j 40) 0x4ed8296c1b613c07a7be002f82fc3802f020ac8c1a63074ad7cc287366b0aa80283176f07bd5b8c29bd1fe07ba4296107ed41e7f060c41d73063a8d94cbc296b068ccddc1beb073ad9a000bb0bd0be0a5d01ef40796e20a6f170a5a828b27e40828e6064d41d766f30ac81bb0197a060c1af82aac364002e82f82f560a5a5f8c2b3a0a2c4297307bcc1e01d41d81e230a5ac296d0a69ce77866f201d731c28250749c206cdc1a756e40a1d5a9c4ddeed1c81dd0e81feb065b818fb1b36ae62106e06da5ac0c941ab3002972341c7c27d542aef0a4d81dc40ddb020029028a3002dd30a599f80296a0da981a6a7b0002d920a595efc29a31a75ed0ca9638041a680029670727720829656691c1d6b1800b63c296c07bb01c41b81bc032595016710c9541804197066efe95439041b37009cc29ba0a5a01c7206d0a5881efc07c8019bb4ad76267e002c42b82c8a0a4f5edc296707b9c1b01a41a81df70aa8c286b0a1a4193b069a41d6512b07c851990b800ad0af0b00ac4b93fd07da890a4f1ed8296607b981ac1a01a5ad029620a5e82af67f807fc9f6e82819e907fe01f3e064841a606b5071a1dc028420aa88193a07590707c802864069b800b00af0ae20296507b94293f0a9a01af71a243cda7e96b0428052ab0659363a596813b506594a9c1d7184da73a042869cf2cac1002a82a41d3c 0x10f00ef07f981eb00acd0a07ab90a488428a4081a7e2fe0a6e01d6a071c1bf8f8dbc02866075881ebe067e400ec483c01b69241ead22047b47c0a28c1fe507abc2b330a185f941b670829b70a6cc1d6907badbf41c270a0ec1cf76ef07eec19b3075841d71062945a018a60110eb0ef0ee0ed2003258d410a0fc032a4dc106d999e0522b07bd8296e07aa87f51e11e428a01f80aa941fe207ab02b301e3069c15ef28c842411634320c2977075941d2f6f90708cf841cf742d1e108283373516707395fa400e7341d360c1f20101ea806d901fe007aa81d7e0b600c07bfc78049c8a01ef30a5ace841a81cf51c1a7000b081ea61f90a1f01b620add8292e0a6c06fcbd82a63674274062c02b72073d10d87a802839c3a01b610acac60add4292d0a6bc6f81a6b2a20a9881d330a1ed1ccbd49cc1b674746730adc418af009643104f801cf20a0b81a6d1e85eb3fb063c6a532cec1335068e61ea4ca81433da9eb3b04fe41b7f476002fc38850a9ec1fb807a882b2807be1b9819429e40829bc069c8cbc19331b952d0a6a81aa2074f1e8c28760a0e1df800be101ef76e50a78c1b3b07edc1ea10a0cd7d5edddc428750829a90a6941d3b13a6ef06fe41ce907eb419a50758c00c2f43841b3a0fd46d66c0aa8428327701ff07ba829620a9e41fb60ac901a6456f1380a4a909c20a0a0ee8da818a8)) (cond (Nat.blt j 42) 0x11fb064f81aa85b37a50658920a6c029ac201e3c2b000c87330482370aeb4031d4c4111cc01aa92246274ad76a536cec14b8064c51801c310a5d50cd5f42aed4b408dc41a7547043706af51bd9ad0e400fd0631201210ad98f10506a9c193007b81cbb6cc842413429a70ad8c1aa3075ad00a2dc1ff5064a8acc2867a54db3b04fe59a000fa0fe0600fd301ff307af428b136306adc1abb1ec07be419360a0d4536606cec07c3f03e43f4d0a3f82b7407498a0a6902aee07fc8b5ab064e82b6006a801d681f30a9948c480a2d02b62078d01e322a823022c074a129c7141873074888a02a83fa61601062801eb947706498193487c964a0428620a0c8ad3fa58c241061a4aac2b01b39003d5b0f91c7bc02a591010a5ac8ad2882ba114297f0a68c80aba41fed5a6064d42b3b069ec28af07adc287747417d16f66142942f47143647366c06c8418e43f043a62e003cc3d83d43dd9078b88a928470a8fc8ac02ea5d012a10c297d107b028ad07ad41ef1070b51c85efb2ff8ec143663e064a818e142c73e43762b003c03d16102ae507fa425a2064c42b37069dc1eb3075b41eef0a1cc1ab17330a29d091fb01cef003bd50f30c28aa0ab901fe807ac82b360a6e829b4075b01eee07bb1c8028720a0f81ab046f47d6f20a29929c1eba732075901c2aa4d972a05bec287907ef41de57a7003b53 (cond (Nat.blt j 43) 0x136e36f01f06507106310182e06dc8c06fb81b2406090186a76001e06606e0b67c1c03060b41b710a3dc1a7c06898283706dec1a6906cccce0186c85c963a04016d17106406e701b02d1d641805c91bc906ee53f81beb06eed3f01b7500d9754042ab5079e81e7807aa09f01a23061a474e3064981be80a0d028e2069981b6c7f897ca63a0617298e8195ca63a061365ce81331366d8ec95a040067644c1cd84c4186000594589a705a9e0620665d00ac51916916846706ecd3d01b6d0acec29230a4841aff1028e94e6067f13f9dcc78c8948901e41e3d6fb061901b67078dc1823632b10b046ebfb2c424100589079245c6418c59c5942a546df00a874405ec828fd0acdd18c1baf4f006da4282f068ec727226f06c843b25d601984b32b06612d86c1067d53dfb2cc864176b125071078d41e311b300b61030428a4004e04fcd16070a4828f906bd42aa8069a01e6722e7f906cf5fbdbc5fc46e4183d4f4a5c963a053b76ba5d681daeb65a041b2e07db800ce073dc01428e20094c1f06940201ed3e40254073d40253073d80202ba00080aed80202bb90080aee8020d076ac01c4b41836006076ac0142bbc0060a7b401429ee0040a7bc00c29f20020afd0012906b147fd1fc18e10020aa8000cb9c008984012106712412523e0ada82b6807b901ffa542af60a9b48e428fe0a2f100a8e53 0x400c5384a5c973a040113576005060063900144a02b018e000608188ae40181f290060b50deb00142061880181a01d680052419c18bb0051be2ad00554ac00141ee60060ac06de40141b7400407bc400cba400ca37c003140082843e01aab00d0a5482c428ce2fb0a1fbb6a5864153077f0a5ac18a9070b401b21570f507e282ac6bdd401e470a935a300372158173f0a5941ee706a9c1ea1225063a458a5cad86c153f54a972a041d21062b4050b0f107a588181d429c2b76d85e63b04287306a8c8841a780030a50a721080400910768000c1bc1869003073064f800c1e01b3700206ff800700a21a517e0740780760e807107b3428020a5b429290a3d41aae068e0fc8187f0a1a41eb5061f81a7b073e4187236a06a80e8000c694df80106914e0010600dc84004008327100506c072d40181b01cf600506c073dc0101bc1cfa0040be06b539005063177061840101a45d818bd00317500feb65040182005d81801a01901c9c942069f8306df42b3d06cd41b7f))))))

theorem ok : empty (outer blk 44 700 45 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_case2Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 44 700 45 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1111 : CC8.value h 1111 = h 4 5 7 := CC8.value_turn h 4 5 7
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1724 : CC8.value h 1724 = h 6 11 12 := CC8.value_turn h 6 11 12
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2492 : CC8.value h 2492 = h 9 11 12 := CC8.value_turn h 9 11 12
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v2492]
      cases h 9 11 12 <;> cases h 2 3 4 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 9 11 12 <;> cases h 2 3 4 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1724]
      cases h 6 11 12 <;> cases h 5 7 8 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400]
      cases h 6 11 12 <;> cases h 5 7 8 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1111]
      cases h 4 5 7 <;> decide
    · revert c6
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,true)],[(564,true)],[(1724,true)],[(1400,true)],[(1111,false)],[(292,false)]]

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
  (cond (Nat.blt j 22) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x101500a97650404c02a5d841001fc0361d8c1001f40361d841001ec0321d941001e40321d8c1001dc0321d841001d402a1d8c1001cc02a1d841001c41a00261d941001bc1980261d8c10000000fc100a98520400fc00f87540400fa00d87540400f800d87520400f600d87500400f400c87540400f200c87520400f000a87540400ee00a87520400ec009875004010032d958100000027c100cb6540401402a1950100398025d940100390384021d94010040098747040000001f040261d141002ac02e591c1002a402e591410029c02e590c100000003c1008764504006b00975450400690097543040067009754104006500875410402402d9514100700b6541040140259514100300865410406c29001d950810000001fc100cb93604006d00b963704006b00b963504006900b96330404001d50dc100e00754330400720087524040070008752204007100765220401801d509c1004007542504000000bf0401d508c1001ac0250c881001a40250c8010019c01d0c8810019401d0c8010018c0190c901001840190c88101f0064320040740150c80100600b96170401002e585410000001bc100b96130405c01d0854101500642130404c0190844100500b32150400c018c854100d28010c84810000002bc10087502040000002f0401d9408100000023c1004320204000000cf0401084141 0x1009d03250ca01009c82a50ca01009c03610ca01009b83210ca01009b02a10ca01009a835d0ca01009a031d0ca010099829d0ca010099021d0ca01009882990ca01009802590ca01008f82190ca01008f01d90ca01008e82950ca01008e02150ca01008c0361d4601005a032d906010059832d8c601008a821d48601008a03e1d420100898361d42010089c1d94c2010088821d4820100898290c820100890210c8201008881d0c820100880150c8201007e021d44201001c003fb7041001b803b72dc1001b003b72d41001a803b72cc1001a003b729c10019803b729410019003b728c10018803b725c10018003b7254101e00edc9304016500dcb9404016300cba9704016100cba9504013f00cba900405003b72141001d00372e101001c8032ea141002dc036a6101002d4036a6081002cc036a6001002c4032a6101002bc02ea6081002b402ea600100000017c100edc7504006b00cba7504006900cb9700400e600d98710400e400c98710400e200b98750400b500ecb620400b300dcb640400b100cba670400af00cba6504016400fb96504016200eb96504016000eb96304013e00db96504013c00ba96704013a00ba96204013800ba9600400c1fc032e1941001844d002e6184101f00a98610402403edd94100700eb765040141d4032dd94101900c97650405c4a002e5d841) (cond (Nat.blt j 3) 0x100883b72c4241007fbb7284241007f3b724424100dc7ee58424100dbfae584241009eae618424100ba0afe61d8424100da6e58c424100dfff908424100df7ad08424100deee908424100de6e508424100dded908424100da7f8c8424100d9fecc8424100d97acc8424100d8fa8c8424100d86e4c8424100b94372e62010098c3faa6201009843f6a6201008fc3b6a6201008f43f2a6201008ec3b2a6201008e4372a6201008dc3aea6201008d432ea620100acc372e5e01009a03fb2da01009983f72da0100ab432e61601008ac36a61601008a432a616010089c2ea6160100a9432e5d60100c803f61d60100bf83b61d60100bf03f21d60100be83721d60100be06d032e1d60100bd83ea1d60100bd036a1d60100bc832a1d601008a8372d9601008b83b619601008b037219601008a836a19601009ac32e61201007a436a612010079c32a612010099432e5d201007e83b2d9201007e0372d9201006fc2a615201006f436a60e01008ec32e5ce0100ad8361d4e0100ad0321d4e01007b032d94e01008cc32e5ca01005a832e14a01006bc2a614a01005c032dd4a0100aa03e1d4a0100a98361d4a0100a90321d4a0100a882a1d4a010088c32e50a01004e832e10a01005fc2a610a010058032dd0a01006c832d90a01006c032d8ca01009d021d4ca01009d41d94ca01009d83690ca01 (cond (Nat.blt j 4) 0x7fae58641012a7b6e5864100cc3b71d864100dfbfadd864100ecbb65d864100ec3ae5d864100ebaea5d864100febb61d864100fe3b21d864100fd86c7ae1d864100fd2ea1d864100fc8fa6e61d864100bf3b72d064100bebb72cc64100be3b724c64100697ae1cc64100efee61cc64100bcbb718c6410119fee58c64101197ae58c64100dc2e618c64100ef8ed661d8c641010fee590c6410109a5d50c641010efae58864100ed8eb661d88641011bffad08641011b7ae508641011af2a508641011a6ea5086410119fa610864101196e61086410118fa9d0864101186e9d08641010fee5d08641010f6a5d08641010ecdde61d08641010e7f9908641010dfed908641010d7ad908641010cfa9908641010c6e9908641010bcfdee5908641010b4c8a61908641010ae61508641010a4eeb1d5086410109cee2dd50864101094eda5d5086410108cdead950864100fd7facc864100fcfb6cc864100fc7f2cc864100fbfb2cc864100fb7fa8c864100fafadcc864100fa6e9cc864100f9ee5cc864100f97f98c864100f8fed8c864100f87ad8c864100effa98c864100ef6e98c864100eecebee58c864100ee4aea618c8641008d3fb72c241008cbb72e824100e9ffae58241008bbb72d0241008b3b72cc24100e87ee58c24100dffae58c24100be8bc661d8c24100deee590c24100de6e5908241 0x4053afba8769040538eba876904053652ded9876904053452bfb98769040532529eb9876904043cfedcb4904043aedcba49040438edca949040436edca749040434edca649040432edc96490405a7feb96490405a5edb964904042cedc864904042aedc76490404aeeb976490404acba976490404f8ed876490404f62b1eb876490404f4da876490404f2ca876490404f0ba876490404ee4e5e9876490404ec4e3b9876490403f6edcb5490403f4edc9549040532edb7549040530ec9754904052eeb9754904052cba975490404f0ec965490404ee53ffb965490404ec53deb965490403e4fedcb390403e2edcba390403e0edca9390403beedca7390403bcedca6390403baedc963904052ffeb963904052dedb96390403b4edc7639040438eb97639040436ba976390404a2ed876390404a0ec8763904047e239eb8763904047cba8763904047a471b9876390403a4edc95390403a2edcb4390403a0edca43904037eedc943904037cedc843904037aedc7439040227eb87439040461b987439040374edc64390404e9fb964390404e7eb964390403f2b98643904046043798764390404aaed754390404a8eb754390404a6b97543904046aec654390404684b9b96543904043442bb98762904033eedcb32904033cfedcb1904033aedcba19040338fedc919040336edc96190404ab))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x590b2c6c101bf5ccb2c6c101bed8cb2c6c1019aa1db286c1019a21db246c1018ca1f2d868101bfd0b1d868101988ff61dae86c101b8e58ee86c101b8658ae86c101bdd90ae86c101ba58cae86c1018be61ed86c101bc650ad86c101bbe10ad86c100fb61ced06c101ace58ed06c10189661ecc6c1018b0f9e1dacc6c100f961d2cc6c101aae592cc6c100f861cacc6c101a9e58acc6c101af650acc6c101aedd0acc6c101ae590acc6c101aad8cacc6c101ad650a986c101acd0aa1c68101ac50aa5868101abd0aa1868101ab50a9d868101aad0a9cc68101aa610a586c101a9dd0a586c1019e5cca586c1016fe1ca4c6c101a8610a4c6c1019fdd0a4c6c1019f50a58c681018b150dd86c1019e58a9509d86c1019dd09d8c681019d57b15098c6c1019cd0872c2c1018e658ee82c1018de586e82c1019b5086e82c1018ce596d02c1018c658ed02c1018be592cc2c1018b6586cc2c10198d086cc2c101698d861dac42c10189e58ec42c1017b951cc8281018ed0858c2c1012abfb72ea41012a3fb72a6410129bfb725a4101293b72a5a410128bb72a1a4101283fb71da41011fbb729da41014891f3b725da4101483fae5da41013fbb6e5da41013f3faa5da41013ebb6a5da41013e3eea5da41013dbaea5da41015891bbb721da4101580beffae1da41014f8be7b6e1da41014f3b6a1da41 (cond (Nat.blt j 7) 0x407a4876cb4b0407eea75cb4b0407ec975cb4b04077e876c94b0407b185cb94a0407e675ca94a040764a8cb64a040762a7cb64a04076097cb64a04073e87cb64a04073ca5cb64a04073a95cb64a04073885cb64a0407367b675cb64a0407b475ca64a0407b275c964a0407644ff876ba4b0407aea75b94b040737987b64b0407aaa75b64b0407a8975b64b04076c7bd965b64b0404f387ba64a0407a275ba64a040734876a94b04077e75a964a04063cdc9eb3b04063adc4eb3b040638dcbe43b04072a876cb3b040774754cb3b040726876c93b04067c54cb73a0406eea7cb63a0406ec97cb63a0406ea87cb63a0406e8a5cb63a0406e685cb63a0406e4a4cb63a0406e284cb63a0406e074cb63a0406be54cb63a0406f04ab876ba3b0404a9874ba3b04076f964ba3b040736754ba3b0406bf987b63b0404a1874b63b0406e447f876b43b040765965b43b04047b87ba63a0406be876a93b0406b3874963b040726754963b0406b86af876943b04076ea7c432a04076c97c432a0406a9987b32b0406b046b876b32b040731965b32b04076497b432a04076246587b432a04076072b96b432a0406a667d876942b04067b879642a040679879632a040632769632a040736675879432a040734859432a040732759432a0406e4547632a040676876cb1b04072f942cb1b04072d742cb1b04072b 0x7b7f2e281003afb7f2628101efb72ba62c101ef373aea281003976bb2628101ee373ae628100183f7b6dcea98a0407b4dcaeb7b0407b2dcae97b0407b0dceba7a0407aedceb97a0407acdcea97a0407f6a9dcb7a040063ffae7f9ac10018fddb9fe6b040060aae5ff9ac101e8bb73edac1001826e97fb6b0400609325fedac100187087fec6a040061ba1ffada8100186c87fdb6a040776dcaeb6b040774dc9eb6b040772dc8eb6b040770dc7eb6b0407f4d97eb6b0407f2c97eb6b0407f0a97eb6b040060f361fadac100183ac87eb6b040060e2a1fadac1001836060b661fadac10018b7db9ea6b04073edc7ea6b0407e2d97ea6b0407e0b97ea6b040060b361fa9ac101fdb67b2da8101fd363b2da8101fcb5fb2da81001824a87dc6b0407b4a97db6b04006082a1f6dac101ff9fd661f6dac101fa2a772da8101f9aa372da8101f929f72da8101f89fda1f72da8101fd21f729a8101fca1f725a8101fc21f6a5a8101ee9e82a5f2dac101ee1fb2a1f2dac101ed9fa9f8661f2dac101fa21f2e9a8101f9a1f2a5a8101f91eee61ee9ac101bbb727ad6c101bb373ae568101bab73ae168101ba373a6168101b9b73ad968101e92a72d968101e8aa32d968101ed21dbf92c101afb727992c101af371f992c1015a6e1f992c101ae373a5d28101adb73ad928101fd1d76a528101fc9d7719281)) (cond (Nat.blt j 9) 0x5ca58c681005e51ddefd485a4310a9060a418690740648ddc5be582e9759642a053c003259141ba9643904032a5981c7da96a0432990a01dafeb9a07b6990e41c8fda6a0406bd7f73fb75ffdacafdb8a05be100720fdb9780403f6e481cafdb9a04183b46900fba9505ec003f6e9814f16a73eb0ca97480432a5d6015ad1f506c0e573b0f8742804ad939bb6a50e4177f1b587ca94a04031d91010fdc75805b883a323f6da815b10c864280403eb0fdb85804186d52247e4263bc0f47a07226f86b806333e33c26e7627a85b01bc85ba64a05d06190f95a9c321cca010c87428061ea58e81a87b64b07b6ea5a410fdba880406783a80663ee693e91d8ff8ed07b9bc03f29d6013333f53ad771062a898c2a1d0a0101a85eec3f7296010fdca88044bc18bd6b72c25418604713f93af7736ab589846adde401300fec98805f8cf8d9f5edc036e60c152642c00fdb9404ce5dcc3f6616012d2d2616d92c1b98543904f772c9fdb6a04fa5c964a05057e0049dab5c8418b30fdc98804e8003f261010fc9848043f25d6016a35a32733ab0a85428051e83f7216010fc9408045b2a3f2528117d16dedb940905d903f6e6201edb6439052914f2a3f6da810a84208042a190a015ed5690fc9648041e807ecedcfebb0407eaedcfbab0407e8edcfb9b0407e6dcaeb9b040063b76bb2e681001824 (cond (Nat.blt j 10) 0x100c9650042f03f71960157e1ad93acec107c07d66b5a97190a810e757a0700a5210805cb41c4cc42a1c8601013d46ac5f43fa61601a5c764a043b0183d007d17b10803bd1b8b0fdca7804032a5c410e21f00668002a5d5810a9542804197c0ef0bf0fdca480529c753f2790feb648049a09b02ec18360a54208043b4fecfdcd4750720a43108050a4c873a057b401ea4a2062e9a6dc983fae56015e13f553957f0e4463061e43e5cfd0066d0325d0a010a100c97540401d908013f44681720c95428058d42eea56d92c1060b832150a01085420804fb2552d8ec1c8da95a041943f72120108431080509cc428184c973a06ea5cc641006e91c83a9dc97e9bf12e018201e0062a818b90b5434620067dc325cca0121fdc1fc1d0021d0981b97430906e5d0c641974b63b06ea5d0e41064946e04c1206e7c989590f5dd0c96428058060953bda5d9006c91a8389bd1ca018a2bafeb9a0403fae9816ec4ae7f61b60ab42a53023a7ea06e2cd065a4325d4a010690ca9658044eaa5facec160e3e16590a81527431a04214842016be217430a06a5eccac10c972180405f65fa12ccafeb6a0489c19001a443c0b4061d12b832a5ca014a15237bd0617e922d00b643505be0197307907d290a8698288d85c964a04a2e74bd1237f3eb6431907ad90c2410543108048550c281eb631090421c84201 0x437eb7bae5cc6410a90b447e0f5009bc5a93a4b2ef12e062b57ac0325d181061c819da068e5d658ca81009742305ce99d04c92d949d8c6814f30e216b85c942a0404efeba94390432a5ce01121009743104ed818a4060f8af807915757b5244d04062ac18a75612eb17d5217ef7af2fb53f5230feba88042dfaea5924100988613113d4bc6ce065b5ac81a2467a3a607d07b06a94186800eb63505ecdec579c38838ed93a8ec1282d42b92c95f037ba0b20fa342d82dddd1dd82e02e82e65ee8ca817a957300e901aa10619019695660e736e060a818b00e10e20e30e40e5001a3823d58956d138065a1ab4019508c106a8418644b6067f99d0e801a7f00763200428c025d4c415ac780329958100ca9560434fa4aa061e02a590a015bd008d84c52c0f0feb9880419606a5067dd9b4de41c01b9e9c18c4948cc19e1060bc57af523eb9743904187a5ba0b60a9527430a042a148201001a3f067cd9a4dd4193c6a13a10ba5a9eb9430907ae50c6415b5a5c942a041d90c201526431a054a76c94b048590c2810a762180402281234a20649d8814993810d0186e00feb94041a6c5af783d950f75889419b506085eb570a95328055e13216da5d6d0ac1b97521904186c0c69aa3fada810fc12b679019c803ad9141129729a8fdc6a0485a21c05f742b066ac3f9fe53f418655b5066e00325d401)))) (cond (Nat.blt j 16) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x45ec2d42a019e906a9c6007542005c8d2e53a4897aa5842416e200ea9670509d842813e806c0f7064e9dc8cd993e21b817d5600019fc0609d7ac1cc02dd90c1062e8cd85d419bd08ec98c8ec02bc2885f01a2753e26e1b672833420da81920062a0f99e91af94801b04b40063cc18ef36717372726d002b428179049c1c0cd05cc18b87d16ec141c54ebaea58e41eba9619045ac5b0f892c018fc3301b253a1783e0063b31f6e52812eb2216fd00ac018340a907c6cd6e8065f8183a1ab52a06c330281e578048dc16f062d019bb11a997f95885e0ce12f0c063b9e2d8b09069ec376806477e6b84fa4be06617612753885c742a046bc0060c85d818ec6a400ba87704ca87b63b069d2d8ec1064b418f50ca742804ca12a06aaea584241531285b802a81a352206432800c9756041c01975060c59f52cc32950a0116e063914e03fae960107e0714032a50a016bc00dca940419337f5060ddff44f41c14942f08a54b63b06a5ed8ec10648c18eb0e92ff327610a04681dfb236a528147b062cc32a10a01a84b63b040060997a92a9a9003ae5d416714a70669802dd8c017320ff728859632a0438432a14a0126a16e52c10bb0b6009d81964060805c53c0032a5d814418e306b9daa4bd44d01b818419a06b1343fae9e0144c817884f0329d4a01062c57bc60628432508201a94b63b05ca570b9 0x4187e0b47e4067a018e057e85a962a04f10021509810ca854805d9c9840061e818bc06b066a8326036617992c12777730018b031bf07b40321d1011ea064e42982a418230a852100c9195ac06ab019e0065c81b76736064a01aea634061d818b81ff0096536041b257f166363f72b0096327040254c8c156b00ca963054c03214ca0113d85a964a0432ea16011019653771eccadb98a0418a687a964a059a47854a405a206a894a84e018e2063c8196806db1cb0de86e418fe007543107a6150e410085431059cd9c4563b665061c418a122f1e6371a5c962a044a83f9098c4281752931b0450018eb5210763108042a0031d09011b7eb93109043e031c842011b74f34f1a5c842a0432a1ca011bc22500db06ac18f006ac81abf061f07b01a3f36a6b262e064d93e07ac0215090106a88bfc1a621bb56353d00ca75604e881941e152a58e817b76f153307f160001a2d2e81e35620a43680621a706aec1a7c063b130e10b45f8060e8187c060e04ed5060c819ef6a45fc4703e24f40cb54280448d36633018611a15652a30b473912095ba64a053d1bb861281e6364064c04953c152e98e81ea6310907fa98c6411271267ffea973190449c04ed569c8db95a040321d1810fd063ce15258ec11a20658018ac0667783e884ba63a0468818bb792e5eec0060b19e11913a17c0ed819e307833c) (cond (Nat.blt j 14) 0x15880f85428041af02ea72206c882abfad50e413771ab0c22f52f122e3f300db86541abf142901b67066c819b8749a57a1e604065c8fb96e08b4794ad9ac1bf849078004651ad6cddc05bfad8c2411215b51e201f995d88a5cc00369417c46ac526906ae98264062e463e766b0d906ea819af066ad8d4ed58b48a1b843258ca0116b4b828196236c66027823800d9d7bc99c032614817e006eac196e2611a800c984204026150416663b206acc1ab5062d0ba8b9888c79059dd7258e817b914d9c9cc8ccd84193d063a5d7190a814b26ba3ae75c942a0419a75296e373d162864cb3b049a000c19a53e53a55fb6b3062a6a5ad0ec1010ec7a19c418a701ec818ac06c9019a20076422050e48a19bcce418a522b1e626b33f00906b901ae2062f07e49e89e0a89cc98e159819a01780ca2e02e61f80c76428052fc19737a711ae47fddfc7c8ddc9a4abc8a058c006b807062e89d9cc15905d9aa01ae21f75e222e3e2062b87f89a159889cec819a013fad8c6413772bd0fdc428052f00854b63b050b0d8037150a01001a3d6f46705f85ae2a0065d018ec062b3fad90e4152f461064d4ec4197b77d1f03af36b231065ad6e50fc7dc0129062883f01a3b0ec06bd8197e064d01ba27620690655b806ae0d10197a065e0ea87fd68850a963280520ba852805f987001c10f45ac18a75396f9001a37 (cond (Nat.blt j 15) 0x43cd91700643b006190638580ab0f4a073040006ff418bb7ed72300b6303041898e8eb89d8186210c2c3cea16d92c185a972a044f06acd72c3003ab06c80193706bd372ffaac197ba64a07fa988641fea9639041963975a62b0763aa5e8100f901941aa4a97b64b043a59df73faea81722d8eb97a04bce5cacc6c1260001a7b3630c96318043259060122d87c964a041c30117b018ae72e47e4a2628064c1ee877bc852931b0568c037294011e40e700cf452a83693b93420690be629680069d189819240bbfba9639044dcb94006b8c1a7206ed5ba9ed8a70d98361d0a015e55bd7274b145bac193f06485c95bf42ee16a5d281018f4037214810dc852804acc1b2273d069b41b7906ddc182973973707707642080773fae6812bf3b500a9652042803fb616012bf00ca94304cf8cf0372996010fec8580403fb2541fe96439046061d1e997a250acc2c156d85a942a04b1cc3a6064c0adaeb98a042a19020172e0019a9932cec12ac85a642a04372a16013a0a86cb3b041929728631a076a3a5ac1a5d872a043fb69601001a363e83e26f46f04ec4ea4ae063d84c92e87cc2a5c8601217630a04006a90adcbf59dc8e819bf721001aa3063e8ad8bf1ba1be03218ca0123d7a15a501482ea58c641731062fc00ca9648050aca8c3729d60100dc418bf067e49b088c188181806b88906d8819bb 0x1776974ba3b0419bb7fd5e906dd88759610a04784b8ffaa586410d8732806a5d0c641077001b63462065d9fe17919a05c819b206dc5be13881aa21202b15ea4ba7705366a8064816a819a2067d019f6859742a04bd19a439878c5f97ac1abd2819bd527199c4018c40c11bb087310806165cca81973ba1b0400dc8508040261d0416301216584281001b39438065b01abc6b03363723706b26ae067123010dc196b33107e0dc8428042894901a6200d87440433edd8eb94a0418e81000679c1ab76a93e900fedb5041a418e607e6be14b95ac8197606ccc18652e98e816abfea6109041a26d8ea94a057e4006b910904b01cc006a47f3a9061dc0527640a047cd98c4063bc006af018f67ae07022c27c217640a061d32cec1660063b0006df01a77071f819f726f071902e850668c025d8dc16fe4a6466065c8193a6bc063a1fe9dd0196a63c63a5baa97b43b04372596010a3001a210a50c1a636fb6f133b73b1b9dcfeb8a0403fb00dc98405e803a8ce01a87cc0267067f4fc4206aec285bac1a3f77f0e93370691f200fb0197a2f8081a8e99ba81a3e77e0e806801ac4c950f5dec1a3d001b3922f06ef8af0180b8c1a3c67e3ee2f600dc8540418c2067e498ddedde4194c8c39419ce8c007080fc8fb189036150a015018694c1863081b280a10f606be81c83dcc8da95cc50001c623ea3e6))) (cond (Nat.blt j 19) (cond (Nat.blt j 17) 0x13c59c80feda880769fadac1104f5490369d0a016bd427630a0466f4066900139ba9630904989bd8c8c0069a41aaf065b41865963cb0b0658f2c6c16f323f320003e03fae5e010dc9758054d0052506aa5f8c1973062b5bbcbf08ec1a770dc7528041832dcfeb7a0403bcfeba9690773eea281ba9fe6b0429018eb4bb001c2c068a04b5bc80070e81c6c06e901b3b0c1bb24a3067d577253bd3bb1018ef52f1b836300c8742046f19e81860011ec1ba206ec128419b573752106b844fdebd5d4183706ce419f36256a90d50a27233bb7b736100ea96504ba14b018ec0019fd06ec11e41ba047f066cdcd53fc1abf064f5ab40190c0c17ac572060d188869c0190c4c15ff6a3072f01a7f06eb04edb8c1b6e00ba870041b32066f01b2672406d883fb6620106ccc19ed06de8032e14812f44f285ca64a06152e8ec17ae62036d0d9642804b9829b65ba8ec1fea64390418fbfea3109050a192e8c681165d6e8ec1308b8365d4a012e10d9721804b84b8805af068d419e3729641a04bc4bb81aba2ec0019e906db81b7c46d06685c8d3b41aad12b77b5616b30608c1b250b53674c2d01c732bc07c073842e41cb75f55f34bf087bd7c59d42c50941ec18b9001aa406db51b019a006088192a072f00258c9415f51a8531119ed98dd0e586c1069982b8b9dd2e98e814211a0001ae406da51a0197c (cond (Nat.blt j 18) 0x1074815f1714eec31e61a55743e906a901ba6196b040ff3f2074176067c818b61a0762a5db64a041b8cbc04fa2e616a3f00dc9858040071cc1ab606e881cfcedb6319043f6d9201063f83dc547c063e878003258c411e600c9735041b40066c4e701cf706abc1ab106bdc1cb9440371d9414781469cc385f418fa063d86885fc58803258cc100dca71069f725a81001c6906bc819ac24c4a6065801be20ef06ab01b7806b981ae07767f25a213c06fd55b01a3806ce0187a0fd75280403f6dd01090d0182a0681bd015e402ea5dc10a97528055d539402a5ccc1276068b818200139c19a50c7632804446c073a81aa206ba81cac17b27c00fecb504cf0edc5d5cbfb258c241066c8e1340019a1301ce756306a841ae7072a4e8818046f12790d85218042a1486013380718cc07591cac19af066b5bd419a5068ad5070a05b885355374da3c5d8fbd244056006ac26371d68170df8197d218c41ce3069f41ae3072945a818e7070985b14cc7066d4187972506b527630a07b658c6410d8520804aae1765928118be8b382a5d0a01314c0b4c5bc0063841c7f069dc5905994b41af5062fc19bd53958de019770a76328058a81b26074a818ec27e072f01abc401bfb0dc96480503e516c16073f1255353b62f6a8dc75a0461c369cca011e9cf2c6c12f8001cb7533069c41ab7071e52ac03725d01 0x436a5d601764759210a049a869ea4acc6c13b306292176a4a811ad001abc3c1d201e85f210032a1c011e8665061bc047613d061d805ab06cecc0689de8567675b706bd41ae706ae49072a97dd6d41879068841933061a50d8dd89b40371d4816f4073b4284eb41cad0a6fca763907b69d8e4100da7560429436950a0127b5ac7720fca528054aa58681001ab15a710187f06b8c1d3106bb57bc192b00b931305cc8ddc1860061e18a0186206a801b32067f9de01aea073d03721520117b17a1a223017117f069231335061d4186b061ec6c01ab51b11a7014b0b73c074c01b7a075f81aea06cc01cf269ce89896a897b45a442c1793f91760087424044d94a418674c3c56842c44ec2981a755b9086e48b851aa009e05caa5b2cec1069bc5990d4186717b167006d97800372a5411b6009d3b2a58e41162069ac00dcd1223a73206b881bae061901b28073a81c2106a98fa8cf56b82a90a11881a6e061887d44a418a206d815e0222a3ec0a3001cb106ab46c88a0006dc01d74064d819e02e8074981ae006eb16881ce8064b86b4c064a81a26064a076747501b01af4302c8e10c95d8f848946841b3e254807b01aaa0a87328046a95e4fb843351c6976a3adac117a0a86328041929001c4d89d921cf2c6c1067cc04fc0738819ba66e288c81aba1a71ff064906a90b05ed3e86a55c01b38)) (cond (Nat.blt j 20) 0x41b3b06be5394d27b6c6b1507388c12a5a500dca8405fe078c1838127103168fba9619046e81aef01390182c1430168de060ad38495c6a11065dc1af5741d2b27706fb46a9ff41b61070b41ba73bc469127701aed0019e47a000ea975050e8077c06df80329d0812f62e17ad77d06ecc1b39843961b04f4f0421fe6310904057c5c18244badcfb98a04f1a0241ce406bb550748c9bc1be35f506cdc2dc3fb2960106cb8685fd0c99fc97b8032a1c4127aeca96190437294a010748c02a1d181dc9fe6b05dc402a1488106ea81b722fc141a2800e06b94d073ec99c1bbd06fd41c7c06c9c1b31201b77074e41ca862b2650a96318049d41c79fb63209049d49b09a978c8801ba75e563906eb59d50dc3069bddb5dbc1b6f06caee1398ec14e20689000658c4d8bc029cc4201433065b80201ce806afc77f5073d52ac9841bb706eec1dbf065fc1b6506cac03f72d4106fd81b70074c81a32064b9fa0025d84c106c941ae50ef769752960b041ab44300c85208059dc1ba55bd087dd8848f87e000c267606e916f01b6c0728c39c3ad0c0009c0c18b7062cd0001bec1f6001b23698fc187906abc18b506adc1b69068d5ebc191dd41d675e506bd41ae7072e16f589418a7065841877300371d5010dc750804381613b6a58e410b21e60ad1a74615bc5e000a5424046bcda469400629836a5d201 (cond (Nat.blt j 21) 0x434f6060e06e9d2a58e817e333c00a06d998f01c226ba076a89c8306cb8590d911f5f884d8371d0a0133952900866023006e801c6c06f9859869c0078b01dfe7e17bf0097535041ba4060f03071c13c11e8694186206ca8dc018640da9428053addcc8c46c8006c908f56ea16a5ce81001866081b3e6a8070998e87a01c24636221070f81cae066d01874061c92c87b93a81b322604ec23b5ba62e0bc06fc8cf5ac041ad7607727ae15106fa1ab80074d96ec1d81d551e20618c1d635019b3061cc18716657e722b4e94a12b73f906195fa41bef4b106cc53ad65b9181c3d0708d8d40372948123e10a90c6bc06ee91fcceffad8424176b76f7abdaeb84a04d06f91aa805b7086f94e43001d2f0715b6074c41c10060f8f66047c7e41bd061b88981860074f819ae7e23f41c1da92a22a05e653a2a434006ce56d46f0e061ad38c5071ac186906ff697661281238070d81ca6328660061b0183c074f019ac7e03f24aa06ca939098c1ba9f258e8100dca86042cca06ef881dea9ea048c1ab20fe333001d2a5b106b26a281869060e41d39066a5ef4fbd29c1b274e13188d8ecab41be51b80619d2fc02618cc106db81c3a0768c19f0984b63b0402a108810699bb6d8ca410dca428056f14c293258e8127954c863a041bb606fcb6bad92810af22d001d23063060c01d304e80620097633041b65 0x140828ac81b6806da9ad089c4b01a81ba66f0071b9a889c49c99f01c62078a81e6f0679a5b2a468106b0c7b0799bb45f83725d201446f09801b6c27407e52e001c6b67f0728c19c1ba306efce8819f37a97a1276066f41af9281b6b00a91030403b2a5c1067b4c0ea97380405fd0719c91254f30dc9848041881b7e6e867a228071919d89841c7e06ee97e99b81ba40fc070c9bc07b5fe01e67066f81909d8df4a81dc019b6003d57ddaac7f81841b7d673070e5bc5b9c1c65679268381c7d06ee41de127a78bf8999b945a997f907990292a5b2c6c10feca88041aef066cffb25864100b9103049a44d8ec97a046e40075c1b06dddb841c3f673221070f59bc8e89881c7706ecc1dbb6830ab77d777066dc19b5066c419b306bbc1b3f2672790678c19e526f1b806df5cca442c15f23ae100601b6506e9c1bf7141a3f62b07084186d641b756bf070f59c49806fc1c7566b070c41df9076e441e1374066d419b343b0f31b65f10c1b392a1481b3d37306f4ad4ff975b63b049908c005212f22702f4001d2906fd803fad94106a8d506dc599c1c2d6e566d23c0dc8538048f01df400b8643055078e1fa46f9b841c2306ffc02a1910163e00a8744041d622d0cc406cc49a979e169cca812356b27e800dca740470028c1bee399988d41b6a660070982881ba6071e018600ca73280769f98ec1))))) (cond (Nat.blt j 33) (cond (Nat.blt j 27) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x16aa06ed8eb64a05d07a2a900ca972041d55881ba0062e806352d1075801ec1bb7721071fdacc9841c7d6af27a072ddab5b941bf3141bbd06b135071ac3688e029cabcae41af7067be5872c2c17a83b50093c1d7207906ed430fb5756ff13306eec1d3e071f5ac48fc1c7b6ad278072d423b406cbd584adcab44d02ac1b33060a41c3f0a8725001a2a7b42ac067c0ad801cd074f01c7b077dd8bc206ddc18575b3001da518c074ec1c7a077d818a85602bd081b323a806f06de8014b074e94fc1ba5077d41da40629caf01d41c796ad27d072c424e81f406de419fd3af3b01f8001d01c786ac27c10a074e54f81ba477c00a9615041cbf06ebdbe49e81caf077cc025d0dc11e606dd82a14e09f96e87bceb4c65eb85d81b26003981c41bad6f7071ec1c756a9279071cda941cad06f9c1df11671322a00b20638c19fd06df4306ca47c8eb07cc4ac7d18a4ef01be51e506dd42268062f4de8cbccb8006dc0aa42cccb400e406f071cda9c9dc4c018e106dedddc1bbd070bc9d87d41bab6a106f9c7dc18251fa6fd070fc1c3b67b7c21fd06dbcaa08888ec00e306e06ea9a801c666fe071e01bb8075ec18261e5070a81992ac69b71ff9ac10abb74e63b040625076801ac1c6f6a32721f1609cc1ba767d0718c1e2b44a12d773241baf082ec7cc182106d587d9bbdbe47b81c37065018901dea 0x1061c0fb0066f16d0dca84804bc612a58e812bc078061bc06705c2d81cba6ee2be12a385e0fe01b26075e41c2e060801a2c06ee949c1cf2401b667ee06fc9f901c200778c1b285f65667202730756e8072b81e3606cc9793b7ee628157b74dc63a041bfc06fb01bb4076ee1f718e81669ed7fb6b043b5d0a017e323b6bee6c1081c5736d3eb105a98c000619c18652b40ed8428043b6a160184dc63a06a371d281071ec066063e12606b061880283f465e52fc06be41d6c095c400a806f901c20241ce40fc15790bed8cac42c106cdded5fc419fd06eac1cf9072adafd7c4ad8adc1af75b787c963a041d6b26c072a1ae8a94ab41e262b22e45ee0b8141c6c2312230b63e1096915c0bb41bf83b8060f00075a81ba50b406f63d06f9cae45801b3f060d40076e43e450a4072a1af0ab01ce006f81ad83e02e3ad8c82413e532f076e81bb306ebc18af063d4af0ab58ecc9d4a8186b003d96f8684c963a041c6d002801ca46b826607289ad09fca9c1bbc6b2071e01bea076b5cc10581d655e00781818380789435bc08ab0af840b2071b01c6672e72c22b060d81bf256a33b0af060b8007f06fdc1dff0629559c1ba3063bc1bed060d48a9cb41c6f6ab06906dfd3cd59418bd001db363807e06ee9ac01c7672e06fa01dab3945be0761018360ee07289ad8a941add5c183472222972c071b81c6a) (cond (Nat.blt j 25) 0x402ea5541001e2a16a16965efc1c2906fd55a4706fe419352ec064ac1d3f72f079d4cf41df80649cf981c6d5818bb42aeda543904795ce80369d4010f3070bdabc49ce062ec1ebd0708cfc0f8d3b01cb107a80928d84d89af58b4ded5329ce8154ca63a041b3bba6310904a4ee4f0001e241644c58c1bff3ec0719dee558d0062d53a0a00742030448818b607ae01f28079ec1e3c3e2070883b81c38077edca01daf06db01a642bd3e4972ba0b04f94c75d972a058f99880365d5811620d9542804dc8ce1da98c6e82c1732ba0b05398365cca0126b001dfb6a013b284e81bf63e3070f9ec14e87062b0ed81bfa0e607089be01cbe183e81ca407288306fa81da7066d018ec2b523e2607a022c101c7263a17fa98c241435063a53d80077e59f84e41be407990cb01de7063d8fd4813806fd0f841c3c7ae5381418aa3b406fe03901c206f6072f040f8072886d53ac192206491ca8fd0365d0a015a92ba42b229332625019f04dc38803726001070e418e72b02273b9635001822069a01a3606f90006294f892e00062b8fc01b3c06f8806770bd06fe5bbc4c5c9c1c35078f41cf9073841cbf6f56f12e52e42a32bc79507c17f27a3ff06cbc1b2d0609d7627068cc1b6d2ec06f859e5fafb27edac106cc872e82fa6240605b22e0072a01bfe674101bbc3245f687ca63a0613298e812372653f5 (cond (Nat.blt j 26) 0x1001e6f07dd06072c81d7e1ae16e064881807f81f818240636f01b713a071d81ee75f321ca2a36d96814762630c6a41867eda9619041be83e40b2001e6c1ac1ab07b060841c6b5354a216b063fcd0606ed1b4072bc18fb43a5344c2841be7da9eb6b0473ba269001e6a6ef07b89e72152076b6ca1a9169063f41e5ffc4d41c7f079881c7176f072b4196506aa57e46b018633b93bd063e553258e81064f87d89a50c59e0bf14b402150881d8ec95a04294452f53084d973a065cf2c6c1001ca706ead507307af0e3fb7ed968163c2153718e8101b981e611a0160063d01eb955be1b881c04b01c76078e41b01ca4075c11063c93dd200b6315047be576d9281309c03b66160100ed95404193806e901a7c4250ed5428054801a55371ce8100b610304183bfedb109047973db1b05487ed8c4241631cb0b058be5f718e81001e341741018e5145cc4cc18e721ad418c1d2707cac1aed6613a353e06dc51fc2a5cca01ed97319053ed3d8fe86f81c29065bc06b60fc701c38071d0182a06a801a70262005c1f7ad072ec1ea811b9c5bdf941c2f0fb071941e28079a5cd4fbd398e8cda45c819310afdcfeb5a041b68b54e63b040078b5ac85b45b1c7e2070b03e1812c732071c01e7806fe0d815b01dfb064a8fa59062f90b5306380a06ff01936064e16f8bbc8f8192e118e8df0d990c402a55081 0x40081f26001eab1eb074d07a86a85d81cb27a8075b82e81860072a81fdcb09a002a5d481141f635fc27607b07a91cb5e953f3ee5d0e4100dca8004aa0a998f58ecef0eb09f5e86169d0a8127e3e127d001ea61e50b5060ec1e9c9c7b81ca507bf81cf5341ba9064dc7841c2d06c8c1af74f763b06bcc918e976badd681641cb24627280dca548042e1fdc2e43694ca01076994c9842c1005b02c07808064c81afe071e11a47e847f6073901ca8061e81bfc065a81ae0072d81e7906bb1df81d6407cb1e989d86271532760b042a14ca01001e7e073845a41ca514192f061dc1bf91bd0ad060cc1c7d06bbc1afb17d061d41c9bfc7981dbf06eec38c1da10cdf54072ac2cc1af90cba848040075f42ac6ec3064b41af9071cd1901cbf1670728c187506aec1cb1079d01ae7701831071ede849c4b26c302a15020106ec81968001e7a6ff1b9179064b42a4182f06e6fb1e2072f41da907bc81ac8a510845a472f3ed49a8489d1897f8d26f4084371ee01bf86e41a82a06e14f431508201460401c6f225066d4db59fcf9c007984e06800b763705606a6f70a5161071f41d6907db41b2f072e41eee07dec754a973a041e87a5381ccac42c106ec41befdaeb65a04186c0feda48041921a4d973a054ac0079c06c1bd54e41846bc5bc192307f060941c6f13b4a609dcd0e07f0c847f4efcf8d9dc8))) (cond (Nat.blt j 30) (cond (Nat.blt j 28) 0x4c1c4b8d801b205f7620621072d188a5f290a81360001e41feb00963220554d7d5ca4025908811e8063b01eb7077a002d90cc106be5fbd562e062d41dff077dc406466e990c24100b4303055631071b4c723073a4007307f941eb300b6313041b7d1d892ea50c641ba64319058b5bfc1ce5211529430a051643b10b06a4f2c6c1071c8006cb643109043c43298ca016f9072fea572cec1a94cb3b049529431a04007bb87981beb3002590dc107edc1dba076e01fab3fe069c9fe81a3e0da9328041cad068bc1cf5072f5ee41a63070ec1b6d06b9c8daa4ed06c1009753305496a56d0ec1077a81de20da9528054a4c4281529631a058c6d02c1001a230729430096435041a30076c1fc01a640689949c1cb452800891a068841ca3079d01bb9076ad0e57a97ad4b01ce322c725765072bce9819ef072cc1e7037e00ba64204be8007b898222749631a041bb6073ba1e990a810769d79d0d55946fd7d0ed43f6a16013e2111b037ae27c4fa5bb5bc071b0faa5f2d0a8100af455eb5e9076d17a17980481da35e306ec4186fec974390421d042012ba0dc972807ad9042415e6061b4bd81daf5e35e1001f7007e841d660096535041ced07ac81ce30da9658050b19b01f7d06fc802d8c8c106ebc1e642aaecb3209050f8f94aa81d76a74cb3b0401c1ef8006079b802e191c1004079e002dd91c1 (cond (Nat.blt j 29) 0x42ac007d942f41c360a0802831077d01e01d6e42f34e063e81e6c1c1eb4075d1fa81eaa20abc6074e1f80907db81e62077881d6a074c91ae5d6c42c1674064ee5d6ccac1b97520905eace070dc2c8cb87c41cd1885d3fb2c424158193e002e01c31075a432aa07be01ffb0a0b01def07342a063d41e670da9638041eae075b9f901d2607ac01fb719b07ae01c34070e81a76604074b08a0d2d31ee171001ea307bd81eaf7e1069a58074ac1c3900dcba40590018f3078b41ef407fdc2828077ac1bc1e25601c37495074a400b342c0788089087419ea070c81c301397704341772c5e0e001f3a0b207bc81ff50a0981de906d0098643040361910107cb01e210759c2901d41d337bd07aadbf56ac1d614af501c2d070cc03ee994144a8418ee078a1007490372992014beca9eb6b0479059cb1fe85da94a04876987da94a050b03b614201077dc1c7b16eedafb6b061658c281a63cb0b045b1d3698e81001daa074c95a363b25281173064a41ca90028c197e06eb81ff7076e8189b064073801d2606fb1c07fac1920064881818a41e2c74015080816190ac42c1063072995001d316bb72f0ccf4fe4ff1cf508407aa073d1ae9cb8cea1f299281735077ac4c57e8007700ba947041ebc07efc1ff0076cd7077b41cff07fb97e5881cb4426e3267a7068bc1cf16b772b3374d8e5ccc02990c41 0x1081fae2c000b310305fa8aecb310905e065ec2bc99c02bf764dcfea8a07aa7edac1003c86071bc1f2a066bc1ff207ba41da9702dc1c6b0a0d42866078a42b41de338a30192f078e41ea17ff07bac1d3b73f06ef41da3075ac182346459dba9fb6b041c7400d85450492e207107e941df5075f5d075956cc6c49841906fc3fb5d601226073d06a41974d7ec94a0400ed0e807fb41ee40769170b20719828300a1841e240a8076f89147078f81e01d7053f064a81ee666a065899c5df8407bb01d66075901d36073801a6806ee003ae99c106dbce3a7843ba1b05ed19f45e02e418643b0670671672068c8ec42e0007fa81ee10768540af0718c282d0a0f81e210a5076ec600984310434a0075e8283b35400d874504ae81ded5ab0039cac41e3807af81d7e7f4075a81ef7071993981c59accc97888e041fe07ba3b2a50e41101d3b43200395fd0abc1c3e0a0a02839077f02801e3607af01d7c3c2a81fe5075a14dc407bd41c644e4675676064e99a4cc17811918dc36a14a016e507b959e3aea152410b142f06be01d382b57ee001f6a0e2070ec28250a0d81df907d481e2500c8644041e22078c81b018fe079c01fe1075914cc1eba774075c90cddc8507b801d3a074a81cb4068f01bac06d918cae82c1643ba0b04de8197c643ba1b04193557577563016b0ac060dce8d98d9919941a253a4)) (cond (Nat.blt j 31) 0x400ab16d006a190ecc2c100682506cc2c10069029001a3136005fdd0ac42c10068048000a126e005f41bad005f55f0017c7b0005efed90c641005e5ca40178073d40177073d80078074ec0077074f00174fb64309040172723001cc7940072724005bc4940168076a4016d076a8006d076cc0061e9db00061e4e840061e11fc01620ed0059c03ad90c1005944b4007fb81a0006500fb635040063630004e802e50cc101f00b943104054d004ec398013a00b64230400a1898b0060ce406068405c39003402dcc0c101447200283b12b4ca07698183c32207c8189428a5079a028b4068a0a88e106503b01e7e00b743104025d0cc1183a00065dc4901837065e41e33007652004007c8c1de3060e4ad81dbd076841efb3334fe0d3f72a590e41075d01ea006ce0012a060d4bf028263e96e27f907acc1eab17fb2cc241143a881c900a07df04f40127060c8be41fba061e0182a060c01ee232e4f84f9fecb439041cff070c5afaa572d2c1a94b31b041ead07a943954a504281529641a05906cc2c10020a0bc00ff6ad078d0286f001fa80fe07bd41db50680e3064ec1e6507ff81da1570060ac1def071dc28610a1c81e3507fb02e4025d90c100d76440585167bd4019f7071e4b07bf41efb060c41c6bb984319041aba071f9ab47076b1f07c46d3078c1d7006fca9fb6b048c7b7f2a2811b3 (cond (Nat.blt j 32) 0x107ad840c1ee40688801d8c90177c2e54e707aac5f97b588dbdded928000e9564071f1eb80100372a4c10658836a5920107afd58400a0901ee4064e81ea23b700dca96041eeb6c907aa4388d8d0dc888193500da96204f0fe071a81c6607ad8037259813c1de35390dc6428041f7e5f95b55363f29a81d8fec6a072bfae681c64eb3b041db8001e794c192f00da972041ffc1029a60f30f60fed9780403b6610142807ab81c62064900079d4192b3f20a3f01fef07fdc1eb7064b4ea81eb13c3e81e6f00dba930403b6e9010e70a5c81f370a5c0c1f40649c036a59010f0070e81a3407aa836990a01076c7b2bee6c1141e642bc00dcb33041c7d12c067a4196f0d76328041f6ed7eca6a056900070901f6c072b836190a01d8eca6a0418e65a1fecb31904007f88fe81cfe078f018f6070801ef807da1eadeb40063f4f8cf901fe10bb0a5981f290a5901fe907aa41feb13c0c6068c5d258ca811b607cf95a81f6a0e3063d04ac4003c83cc00f113c003c05c800ef1a800ed8fd803b552f00ed14d803b3dcafb9b0403b156600ec13e803afdcfe98a0403addcafb7b0403ab37c00eab727edac100ea373fada8100e9b72ff92c100e93727f92c100e8b72ff8ec1006cdd0ee86c1006d01a71006cd90ecc6c1006ac1aa8006b41aa9006bc1aaa002c01aab006b43bc00ae239002b24c6d02c1 0x1017065c5a0620a19c50cc85390207b9c1c230a10a50f20028a306fa028c4a54a14b8193600307d07ee4286307c8d5065d48c4196f63f06b85fa44f820a1ac1ee5767078fc1caf074dc3c03814ec2dc18fd0a1d01ef506aadff88e83840094065d0196e63e1f53bc5df0a191ccc1f82883bc04c1973065b58f47d0eec1abf5297e759e0a0ac4cc29be07e8428636989140096431041cb407be81cb206098a068e1a9c82fc00dc97604607b8419795bf07dba943090418a2522d96eb3b041df9feb310904c201fe652a4f1975cb3b041a352367f752b5b27f9001ca64f824296307d901fb07fb53207bb00081ebb06ef41e13f548c192b0028225b8076061f03953f018f8014241969281ca97fd0658c28210a0e41ca14fb0818f7064a43914841d41d81eb9004948065881e381ec074981d6a4c1968241ca87fc3c1ef06327bc072a81ab407388b2f20a4f4607fa01fe007d8149019b8231141eb8065c0aa64b31b054a5902815251fe7f2ba9543905fbc04f0071f81fb4069a8018bb43064f419635f407af5ef9fc81ee342c081eb34ef071f4293a52907e9c0072b9ed5f85bf93fdefdf80010c12107aec28e90a1881f3d57514920600a9633041ee807281fd0ba93b068c1968628078c03d1eee992cc2c14aa561001dae62a0a4b000a6981941aad5ad77e003f028e457007ce0283d1c29a5)))) (cond (Nat.blt j 39) (cond (Nat.blt j 36) (cond (Nat.blt j 34) 0x107cf028ff064c81f2e0ef0ea07cf829230a1d81d68076a01ef6066b81a6c1ad38b06ee8307fd81a6e06af11a41f2646f4e3066a0ccc1ef207090192c062e14e01934081bb8001ff57ea679320321078ecc88cadfbdfc40341e2006e1240a1c81f32125064f069c1f2c0ed076981a6a241bb80a6e8c0ac07fa01efe6ed0a0b050d1b51b1cf81ba80fd33307a815c41afe060b5cac01d0c4c156c4ad00a0aa0d5e81fba07bf1bac282a1cb077f81b0488287007cc048c193a1a507ca83981d64066a81ef207ce828ff07cf819a432f101eee077b01c20064a21729d2815f572f0798cccccd15a95e1ca01ba36ff005241dfc06a1200e4075881ef01a707b98286e07ce028fd1214f7064d040668802ea5d4107bac1de9062c61769d2815f60060fe064c4507bddb9828250829b3077e419c3f43841d3f07bb4691199195cddce03d81dbf079e47a4d817d41ee9062bc0102901fe0141df80660fc0a1a81f2a0fd064d05fc1f240e0074f819a4077d81eec1a307cc828f5064a01ee20a1b0f807d57b021d082014640a3b03cc1ab10a4079dc1feb743cb1b046fc1823002077d418c3e4286707c9c3e8193117c07c842f41d3b066841df307ba46803881d7b068fc1f2f0a3c81925078f51dd8a9a06bc41ee506eb41cb91f106885ad53f13cc01380a78c1fa6601972065e0207f8028d6899801f20 (cond (Nat.blt j 35) 0x113f6303e4065bc193d664063ec19e366907db4192101807bf81ce20a0a819b807ee82966071f0287e16c064c019b262e0759028203419b610297d53f2b65e73d0063d81873139065b8192007db1ba81eb6964cb3b05ec41e6d528985b32b0405429fe07bec1cbf066d58ac1d6107ff4a066cd4b429654af5a407cfc1fa707edc28a507d8c19af07cb47e080d0250bcb6b3062a0c344f84f41f69065c76bfb2281063f0dac04c1ef9072f428250759c19b307cec1f3d067941c75071dc28793c0372a4010a2881f6e0a384032a1801221a8dca6a041e3000fda84042902dc186a0b8078fc2c82a02980381e640798818ec063b98f80341f25066b41faf1f020293b1f14fe07bcc1cb7074e41ff500a76440419aa07ff81f7e071c019a60a1c98d69d72cec10eda758043f69d601061901e390c1e2b6bb4ff07cf725bacec1063c001c1eed072c41ff9074ec286d0c18bb6310668d8c81f3b066c40181eec072c01ff8066981f3007ea0286c00dca9704287507ccc197f479a8dca7a058fd2a403b6a1010789418e175a642a041e3862b00287507cd419ab401e231280f01270a6901c420a19c1ef907b9c19a15b00a1fc287d073f4293107e8c1f2b0a1cc7a81ef3066a47c86951c11bced46981afd077ccce06c17dc2bc1d2d079ad8e41fe50a66bc1a700f127078881c0498287407cd0193e1a9 0x12419f30a6d47185b1bc45cc1fa3074ec1de107dec6c41ce106f941b61076a41db10728c4d02a1c4201060c4193017d971b30b04187f528066b5cb25c681060b9aaa9771ca8100187a668076901f7601fc958d49d04281545c00701d41f7b077f45885901eeb1e1074cc1fa9571067fc1ca3539062ecbcc30a19c6e04075d4292c332064c42a58c2017ea67f6af0a906f8818bc4d9e41877071895500073681ca1077ec6f01ee91bf073f41ab5073b41f71064f418bb07e841b3106db41a657b5075cc187606cf5a99a9405c1c99074c15b81ca007e9819fc381f78071f0036ea4015340a4b8036ea5c100dcba3041df713e076cc1ee51b216513a170075bc5243072b7ae990e416fe67800485ed99e2a16ccac10002a1d0c1ba8743907ae9d0e417b100e52b07db44b41ebd061a4186a061ac1c3507c8d9e6e5f8cac12b00fd56d00a30194b07dac1ded13213307aec6bc1d230a6e4282f062dc18be0a0dc69c1c79067bc59c1d652e5066e55854a418ab0a97308054dcb89eae5d2cc6c12e27bc062acac43e04f59b99f949d90681667061941c30a7cb42a0421625290f81745682ae007060077a04bc29d90a0107ad4bf14f1ed4369c8601070a17a00104f400c28720020a1cc06828a007dc81f3207c8019ba064c85b96079a01ce40a5a01f645f4062f4282e0c1e306ac078b29761d281160)) (cond (Nat.blt j 37) 0x11b73735b30699818c182c0da75280419710ea0708c1aa9063f41d9042010dca728046adcaa506810639018e2521630b041df13000750770b0187cc1db01b207798d078e05f45fc7dc1d6e077d01f260a9a81bac273769063941b780a4ec1de2141de0060a018af1651b10c1a26116b018b3063e01c7e07175a942a041bdba80073075078d85f45f8b7ee0fb07ef01f240638c1c78101d6c1b006899798d077801df22710a4e47d5d9c7c41dae077901fe26b46be3c1c7c638381863001c81d02b41df10a99c1b750ca078d45f018e2da964390418ab076f05841ba81ae179075a81a3606889add6a1ac418f4001c88078cc5e85ec287d081ba77eb1e90f8076ac1fb9069f4006e0710aa0a1e0287c00cb534041eff00b53030428ac078c07c41d6606bc828a60a0b8282c0a0a01d2a069e81a6a5a4076a3b6a5924106ce41b3b0a9652805d841827fe4310904006b07be87c01faa4020a1d81d2e074981cfe07e88196e0a6f0282a07ec81a76076907901b3606df95cdffc006806a0a33c1e2b7c1bef1721731ea075841de707be41db91e61a516e0768c19fb067dc19f95bb5670a6ecd3077b7062901b83c01db5ed96439041c6c6a807ec1ac83071c18b21f2d0a81060d80067077901b66078a01d884201060cc1bf1a5d962a04006207d06407894791916817f067c55841ef306fa41db3 (cond (Nat.blt j 38) 0x1003c53074d46a01d7b0a38cd06633413e07ffc1aa1066b41e25066955f82825069edbf02cd7b89179074cc297c009752504acc187907c836a7acec106cd43063c9be4192b6f800dca66041a7016307fe01ff6167177165171007fee5c8424175a932a042b9c9a9f24ca81003a4b074b41d730a2ec578cb04d81ff7069e419a50b30a6e01ea307d9c02590cc1073d84c56ec2a632c1dfc065f02a82a2d5ac3665ef00a965005c885f81deb6e71e86f05e45745e507feccf41a71063a5bc9bc418ea1f7063ae9f250a810a9002b02ac70e5073cc4b96e01d6f0a2dc8a01de5079a41c7d0aad82879074a4183b53000da96504e8419201e51e95ac17b1f71f80639455a85eb974cb3b042a77063941d0c42010a2e16b87c3b6a15241327002074901d6a0a2c87845dc7b07941bb2079901c780aac428740a5ac3e81dfc063bccac7b800a40a60bf07cd41e67075f46b9c0a8e029fb541df52221e11b50a1076fc1ab5402a750a39428bd0a1941a355bbeda954904824296900b9855065d6cc6c1077e254acc2c10a3ac18eb0ca952806546cc2c1063ac197572a951a05a8c632706ab05bc41b95b5001f01f82dc1d75346e480a0f41a2d5b3078fc6881f2d1ad506981de9060b41826522001ec1f42d81d74306e070a0f01a2c5b20a0e828b40a9b07e41db6078f86941dec07807cb06b0888182e 0x107aac1cbf0a8fc19b20a7c078b6ba5d681dae974a0568028bd54a863a054982932525472072a8183107ac96c001230ea241f250759c8a8f81cf08a431e1a7c964a041b660aa94192107a981cba077f829ad074c02a2306ab17fd2f836200a3e018ed57d072f1f98ed47f81fb207d801fa4063c97e97ec01210630e81c1f23075948a0ef9ce889c29ea1bc06d942aa407a941cb9077f48d9ac0282f068f440f900da754055ec20a0d01aaa7b272b0a3a9ebcdd828f6063ad7f9f907f01cba62407e8800679c3b10d8010988307b808941dfa0a6a57ef69fad2c10a88029fe5f20a394283b07d9c1bb7067941976068cc1eef4a8003883f0207bf888cee41b60075801da60a69d790193722f0f4068c97e529c29fd0f107bb819750a3901e2801d0fb0769428ed078bc1d3f066bd70e50c7f019361b2a8dc96a041a7e0ec0a08806c3e41da30a3ad507acc29a4441e35064a01d3d06e33c1660a09c1aa9066d438c03b6a541077078b068019ac074e9694282c06a89c8c3069f05b02a260a3c0287a0a088282016d74af363fada811305e817072116e17a17e003d98076802e17cc28e848ce41eb00a684e078c8192507e981d3a06b1630a0901aa6066c81f74079e81cae0ab9c28aa0749002ea5c011ac142aab0a3cc2877061064941a770eb0649dbf818dca98c681176a72b31b0769bacec112b))) (cond (Nat.blt j 42) (cond (Nat.blt j 40) 0x4fd8286706e95cfc28770a8f18d81ae9067d4286d06b8dd911d0f341f3b0a1d42a38069ac6898dcc281fa3070dc2b2a0a3bc31029fa062c5dd050828bb0a18c28616e5070d44e0292b06684d9c19757a6079a5d882ac196806c1e11e22261ae1bc1721b01b2001e83fc4e0fd500a7bc1a2273e0a1d82a3b6350a1981ae8067d0286c06b891cdd8ce06e901fa2070d82b290a3b802594c41eda953905dc402a5d4010a3241f370a1c42a340699c5f98cc8181ab906adc40a49c1b2d06c9c7e41e3907ea41ebb078d41c2d070c41cfd071ec1be90a4cdfc02c02948a018b60659dcaa4c6810b0da9e43b04007407cd0a7380a19818aa07ec01eec73b065846d0de84c41fe20a4c0196206591ca990681781c7f06016a001c85e4283e0ab921532cec16ba7286e3725001c05dc2ab30aaac29240a3f828f872406df0e901ab063776973712d003d01f770076322058901c2a7657bb2c18f762a228073981fae07ef189418fc003c828397a985a963a051982af94e90a4d01f2c064d88a41b6e0a4801fac2dfb81c2a5a5073880129078941d6d3c1f2b23022f069a4f99d8891e72028f1078d470a0f558019a25b60a3ac1ce307afd6dc1f7347b0c1a2b0fe9848047841ef46a50049cd22d1c7941f29075ac8b8f91d8050a0ed6d01e231828ef078cc19a0073841ebd5b507dc548429b207be42a7e (cond (Nat.blt j 41) 0x428fe0a48018828682c1e321340e51660a4f3b69d924106cec1fbd07bbc1e6922b241d31072bcaa41c37070d418240718c8f0c7a40b72c29670b9063a8197b0e5597005a02a81d76149bc6c58ec9c4a949fc18028667e67ad061f0388293626926d2740638018b70a1b98b018e1065a8196b065b0282877a97cb32a06e5f90ac166d07fe088c03f99141005902984adc0a7ed0841a2e76a0a1c828a20a1e01bb006bd02a6706bb81a2066147f76f203062e81ba877d7f67f30650a4b8293a3ba662073f827e24a0060a0296e5bf263073f01fe607190012a07eb599c1c6107f94192e261004a429058866829f97680a2802a6563f3ff068b0287006bc819fe06eb828760a1801f6412c0acc4aa029347e00accc1b3406e9028f80a3d81fb607ba01e6222400cb43704dde5972cec1074a01ca6070b81c2c070e82edfec8cc377b0ae75a962a04293d0af0638019710bb30d002804d01bfe0aa12106281dc41961004f41fc49029f43fa541a270a1ac1aed067e5d8c287106b9dda11e0287b0a9818e81ba90a0ec1d6b4c1fa7070ec2b2e0a3c5107cfc6998ec513300ca76504ec82a029260c1ae008292e06cb81fb007b881d2407289db4007d07cf46918e4ec45c01fb907bd5d901e3f064f5d94193e26b064fc1d83f8007c12107cf02a686e60a4b01fb87636e176462b004e41ed10a7c01a23 0x110e9c1abf4620a2c41ca907fa4aa949cc82810110eb405c1a301bf50ab859d418eb2f10adf01924076f5e8cae121dcd01a2256b7fb0a5ac40a0ac1eef53f2a743f6e1752910b04e900150800106aec28ad07294a9829af075ed0f81fe5001ca6843cb1b041d3d00c8545041a2f00b16a0ada818fd62f27e6330a094034e0e4285a57d82aba0a4f81c7a0bb00a974606a725928174a872a04fd41aad0ada0acd8ac1c79063e99ac18f9066849e8ab82821218bc00c1af6003164079f40105849f800caf80081eb0002ec580a0ad90296b1e20788c2b620a1dc30698c28a706f941b6b07fb41eff079e41dbf2b9675071cc1dfb0aac428ff625063d19941cbd527310a0418ba26d00413e0a5a41df70a5941df1077a4287d063808bc1dfd0a29428fd06da41c73079dcadc0081afe0050a19c0144e403b6e9c10030a6b000829ad005c04dc1d7e0680a1b8d2772b60ad842926246f56ec287e1c30a5881b6207f901ef6079c01d38072d81c3e070903ac1c3c0dc962805e80296d0c2fc19a1005b8b2751d6e418e406626f07a8018e6004c84d02bc5b428ed0a3cca276274186e8287b06ee59896e01afd078e43f4a8cacc2b3e0a484506cfc1baf06cbc2e41fe107bcc1e6d076dc58c1cb300ba433042e8182772a431a048f839d86401310ac16a1c9cc9c431b70a1e01bb663f5b506380ac02b3b)) (cond (Nat.blt j 43) 0x41b250c29310a38cbe40366148106df81f68078981af27b0069f9f881d7c7b37f406bf8183e068f46b029b80669128d5004946a81d019950620abec2ae006bd41c2f06790ac870a1941f2936a2e17f34796fb061f81af70819a3141fef073841fe90669028e92e247047a076dc2821001c84916d69532cec1a5d964a0429ee6b02bf063d000a6cc197f9854319041f7a072f11ac28e42bd0a7981db247507ff0006e1a4066f8b8c2a720ad802af5072f41d75069a0b1650f2c6c1075c829ea0a6c030aed81fb20738001d0c44157d3d9ac297d7eb6675ea069d42829063a1da94d0006b0abd06c56901a331e77600a6883003ec1a9c066e81cbf2bf2a82ea0acf02af31b0181a3276473f0a68419bb0f8a7dc94a069f719281065ac7c01cb906addf9dbbe97650a81d94eb3b0400f67c1942aec072d01d6c068fc026151410a9a01bff075b41cb70818a20639c29a70c1cbd1c1d3d7e30aca81a6d06acdae93dc1ab7069d400f4063072d81bfe075b01cb2075a9ad83761065c81a6c19f8800621780a69419e015c91f841a6b07ffdd814a800f217706ff01ffa0a1818fc2958f00060583c42ae70aab01ae106fec1de37a95e8064a99ec3b694a01063c0bd82ba11819b07390689c18200c1cae072c81d66a5dc74a041a380a6841fc017374f67b2f80a0b81ef200b310105584aa5185b8c196c (cond (Nat.blt j 44) 0x106cdc1af106cd41b610a0ac282907eac1e69062d02b35076fc1ae106181f8418371265fa0a7be97219281060ec29fa0a1c81aa962906f8018a0002a82d02d82b2206cdd706ebc1b6306dec3b2a160100eda8605bfc293d0a4b42afc50206cc41abd067f42ab8329007a42b859130ae941f68074881dba0a1c01c6e7b12029ec1c2bfe333328074a258b2c6c106c855881bf100ed754053b030addc256253f074a819606a47240628819620688c00ab076a56c95e018ae5330079458078c2a4c901afe07d90286c72513c6f17f5076e029f4067a42f13913ad53658e812f94ef07494a4ec067b53c8b4ed0029c4f89941a316ef72313a007882ac4f428cc06df4182407d85e9a1f6592810c5067f0bf590f2c6c106be49b801bf07cf8bf81cfe06be21f719281006f42844e02864060801a2b067e5bf41db41419fa060a02c01cb80a09828b4070f8cc65f710a81ed9fb6b043b65d601006e41e828602fc643cb0b041af1266001e04c86dc6e9e981b74002801d84c41dc6d82aea060f01e230aea42b290ac9c29211e606e0612c1ff14320a1b41fa91b93352381b106a8dab41a7a069a1e941ef30e077aa8fed6a0419fd067c0287e101ffe87cb32a041cb585cb32a0419a1775001f01cdfef593acec1070c217590a81a5d642a05f98197c06c88be819ec87c932a04361c8601001a01d97 0x10020cb0678c00d32419e10035060699c00c6073fc044296237807aa0bec0086943bdb9c0090066e001a30e92c6388ac1f736ff2f80042c1ab90030a7940082b7600406f9c0103b43fb69e010030e95ee0061fe7ba0051fe7200050be1f900427f0040bd3610030bc33500233a005d02e87e07dc38438c7e42ae9302b2d061fc439be9ecc3fad960106ce4bc419a92e87373645e506184283f0acf42a3136506d9c1bbb061b81ab47380a58c2a253f3066ee977192810a2c81ae4074d800ba0b40b30e01f60bb1710b7242b2c06d841e630ab982bed0af9c2be50a8d429b50a6c5bcdce0182942b06ee41ba506da41c25071f4032a148172a0ed8528042a230a1ec1f737818bc5e96b106cec4711e0206cb4cc0ce81a3c002d02bfb2a10dc63280534fd068e801f10a1e0cc190b2c2c106ca617719281002cc2e02dc1b670aaf8293533c0a9d4183b))))))

theorem ok : empty (outer blk 45 700 46 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_case3Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 45 700 46 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1111 : CC8.value h 1111 = h 4 5 7 := CC8.value_turn h 4 5 7
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1724 : CC8.value h 1724 = h 6 11 12 := CC8.value_turn h 6 11 12
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2492 : CC8.value h 2492 = h 9 11 12 := CC8.value_turn h 9 11 12
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v2492]
      cases h 9 11 12 <;> cases h 2 3 4 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 9 11 12 <;> cases h 2 3 4 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1724]
      cases h 6 11 12 <;> cases h 5 7 8 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400]
      cases h 6 11 12 <;> cases h 5 7 8 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1111]
      cases h 4 5 7 <;> decide
    · revert c6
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


theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 :=
  OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.main OMACombCase1.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_case1Proof OMACombCase2.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_case2Proof OMACombCase3.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_case3Proof
