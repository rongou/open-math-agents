import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-! Split the case by a decision list of fixed values: part i assumes that the first i - 1 listed
conditions fail and the i-th holds; the last part assumes that all of them fail. -/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1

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
  ¬ (h 12 13 14 = true) →
  ¬ (h 13 14 15 = true ∧ h 9 12 13 = true) →
  ¬ (h 13 14 15 = true) →
  h 7 8 13 = true →
  h 7 10 11 = true →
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
  ¬ (h 12 13 14 = true) →
  ¬ (h 13 14 15 = true ∧ h 9 12 13 = true) →
  ¬ (h 13 14 15 = true) →
  h 7 8 13 = true →
  ¬ (h 7 10 11 = true) →
  cupCap6 h

theorem main :
    H1 → H2 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1.H3 := by
  intro p1 p2 g
  dsimp only
  intro hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 d8
  by_cases c0 : g 7 10 11 = true
  · exact p1 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 d8 c0
  exact p2 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 d8 c0

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1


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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,true)],[(3038,true)],[(291,false),(2765,false)],[(291,false)],[(3294,false)],[(3567,false),(2509,false)],[(3567,false)],[(1933,true)],[(1963,true)]]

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
  (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x10ed87580400f40edb8480400f20edb74804007f0dcb7480401200ed87480400ec0edb6480400b70ba76480400b50ba75480400b50ed98380400f60ed87380400e20edb6380400ad0ba76380400be0edb4380400ee0d874380400ba0edb7280400ea0ed87280400b60edb6280400a10ba762804007f0ba752804007d0ba742804007d0d983280400790ba73280400bc0d873280400ba0ed87180400730ba72180400b60d872180400b40d872080400b20d871080401003fb65410000003bc100fed930402c03b72541001dc03b6e50100400dcb94040000008f040372e48100000033c100edc8504006d00edb840406803b6610101800dc98604058036e604101400da98104006300edb7404048036e5cc1001c403b61d01001bc03721d81001b4036e1cc1001ac036a1cc100400ba875040000010f0402ea1c010019c19003661cc10019418803661c410018c02a61d410018402a61cc100a00edb640400c02a6194100d6c0261d94100b640261d8c100000027c100edb54040500261d5410040087655040000000f04021d94c100a00d87440402c0261d14100600d87340401c0261cd410000003fc100d8724040000001f040261c94101400c321304048024c84c101000932110403801cc844100c006321304028018c8441008005321304018010c8541004004321304000000bf04010c8441 (cond (Nat.blt j 2) 0x4023d987521904023b98742190401ff986421904026c1b4edc321904026afea3219040268fca32190402660fdcba3219040264ed93219040262fc93219040260a98321904023ea97321904023c227987321904023afa63219040238ca632190402361e79863219040234f953219040232c953219040230a95321904022e985321904022ca65321904022afc43219040228cb43219040226fa43219040224ca43219040222f943219040220c9432190401fea9432190401fca8432190401fa98432190401f8a6432190401f6f5432190401f4c5432190401f295432190401f0654321904013612afedca09040134128fedc9090401a71b5a987609040130124fedc509040122fed950904007bcba950904017f1ad98765090401280fcfedc4090401260fafedc30904016da9863090401a5a987209040120edc32090400fe0f2fedc1090400f0fed91090400faedc210904017b987210904013f98621090401acfc321090401aafa321090401a8ca321090401a6f9321090401a4c9321090401a298321090401a0a63210904017ef53210904017c953210904017af432109040178c432109040176a432109040174943210904017254321090401260edb9880400b30dcb9880400ef1220edba780400ed0af0dcba780400fe0edb8780400fc0edb7680400e90ed98580400f80edb758040128 0x100aebfb699641008cf2ea5964100adbfb619641008bf2ea1964100acbfb5d964100cc72e1d964100cbf2a1d964100cb4cefe61d964100cacce7261d964100ad0aa3fb72524100a9bfb6a524100ac0a93fb72124100ab8a8bfb71924100a83fb65924100bfccb6a61d924100aa09f3fb715241009ebfb655241009e3fb61524100c96a61d524100ba6a619524100bccc8661d95241009f09c3fb728e41009e89bbfb724e41009b3fb6a4e41009abfb658e4100ba4bdea61d8e41009c899bfb714e4100993fb654e41006f72ea54e4100bbea61d4e4100afcbb661d94e41009a08f3fb710e41008ebfb650e41006cf2ea50e41008dbfb610e4100b8ea61d0e4100a9ea6190e4100ac4afe61d90e41008bbfb550e4100aee61d50e41008d88abfb724a4100aa4adea61d8a4100ad6a61d4a4100a94ace61d94a4100ac6a61d0a4100a84abe61d90a41008a87fbfb728641008a07f3fb724641007ebfb6a4641009e4a9ea61d8641008887dbfb714641007d3fb654641005b72ea54641009c49fe61d94641007e87bbfb710641007b3fb650641007abfb610641009dea61d06410099c9d661d90641009ce61d50641007b878bfb70c641009bea61cc641008fc9b661d8c641009ae61d0c641008be6190c641007906e3fb708641004c72ea486410098ea61c86410089ea6188641008c48fe61d88641)) (cond (Nat.blt j 4) 0x51f661e98ec1011ee61e90ec1011ad1e61da54ec1011de1d254ec1010ee19254ec1011951ce1da50ec1011c61e594e81011be1e590e81011b61e550e81010c61a550e81010edda150e810119e61e8cac1011961d254ac1010d518e1da50ac1010cd1861da4cac1010fe1d24cac10108e1924cac1010ee1e594a81010e61e590a81010de1e550a81010d61e58ca81010ce1e54ca81010c61e50ca8101085da150a8100ffdda14ca8100ff5da10ca81010fa4cb286c1010f10cb286c100bc6ea7246c1010e20cb246c1010d94cb246c1010d10cb246c1010ca4cb146c1010c20cb146c1010b98cb146c1010b24cb106c1010aa0cb106c1010a24cb086c1010998caa46c1010910caa46c100ece18a546c1010820ca546c100ff90ca546c100eb618a506c100fea0ca506c100fe14ca506c100e9e18a4c6c100fd0ca15068100fc94c9d86c100fc10c9d86c100fb8c9d9068100fb10c9946c100fa8c995068100fa0c994868100f98c87282c100f90c87242c100f88c87142c100f80c87102c100ef8c86542c100e9e1e4c828100ee8c85d82c100ee0c85942c100ed8c85502c100bf0bc3fb72a64100be8bbbfb72a24100be0bb3fb729a4100daff2a1da4100da4ddff261da4100d9cdd7ea61da4100d94dcfaa61da4100d8cdc72a61da4100bb0b83fb72564100afbfb6a564100ba0af3fb719641 (cond (Nat.blt j 5) 0x100c953504032541411311ff0074326041d0c82010742108060ca542c10ba832806a3724e810eda878042921ea58e8187a964a04bf98ca542c1642951b061e98ca810ed6428069b724e8100eda640404e8edafc9b0404f24e6edcfa9b0404e4edfea9a0404e2edfca9a0404ec4e0edcf98b0404beedaf98b0404bcedfca8a0404baedfc98a040431badc98a0404b6edfca7a0405604e0dced87a0404b2ed9fc6b0404bc4b0edcfa6b0404aeed9fa6b0404aced8fa6b040521c97fa6b040421badc96a040527535987ca6b0404b04a4edcf95b0404a2edaf95b0404a0ed8f95b04047eed6f95b0403f5ba9dc5b0403f3badc85a0403f3ba9c95b0403f1ba8c95b0403efba6c95b0404f3876c95b0404ff987c65b0404ef876a95b0404fb987a65b0404eb4f9876985b040468ed9fc4b040472466edcfa4b040464ed9fa4b040462ed6fa4b04046c460edcf94b04043eed8f94b04043ced7f94b04046643aedcf54b040438ed8f54b0404e2a8d874a0404e3987ca4b0403adba8c94b0403abba9c54b0404af876a94b0404bb987a64b0404ab4b9876954b0404b7879654a040426ed9fc3b040430424edcfa3b04042e422edcf93b040420ed8f93b04042a3feedcf53b0404283fcedcf43b040373badc93a0404a7987ca3b040371ba8c93b04036fba9c53b0404a1987ba3b04047f987b43b040 0x5daea16816d306c4bb3f300c930105e2a20a4821930b050870c2c15aa3710a81002dd50a01008542206dfb61681854d93b040321142ad8a862068470af102e002a14d4126e00853220428d0ececc78c1b48017f85f82b0bf8372612010098541042ea152010dc9548056d590a50a62ec3666230b26170ba84280490ba8648041941991f8eb0cf01f08d08e01a2a1b14ec1842951b047c01a07f02ae58f142c1218630a05390a802ea0860117fa8dc32a0401b52d807642080610a4c6c1842910b040324c4c100c910104ed12908a83dc1b050a14c681428310a07254c4241006ad08c1b19214ca81476a85dc3b040a8dc63a0458c1c47955f80372a0015eba8dc64a049a84dc3b06a1314ec13e13a7323a84c32b04c0610ba86280550b0c6c10086421041d908601016e41c4190194aad78802190c410843208040210c90100a863406a3725a81a86dc5b050e4d9cbdd8cb142c100c95310659314ec10a96328046d42a590a01a8e964a0590b146c1e96f53b042108420147a011d60cb042c11ec0762108050fcd8ea13706c1a85dc4b04ca104281628541a072550424100c0bd3390af1f12af87a943a043e805ea371528154cc87b0032544c1005805e0ee24cb0c2c106532080405790dc932804ea89e037260e01000007f04025d94c12670ed7648041d90ca0176dc95a0593724e81))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x56bc1b1b67613e13f0a51600664c490b07f0c48bf2590e413f41721be1691ec004e97957ec6c41fd6d59fa1ee98a811ea87a942a054dd194fd46ed086542c1643951b049b54c4fbc4941d0c4201931c50b048fd8aa4c68100fcc4c89acfbc78c1a85832a190e412c5a03a8fb3f2550e414ff254c2410d9542804194c4201421530b07f24c42410fa2f801455666412c12e615f44a9a3eb47f21e1c4f002590941c964219050d46e59b04d968c03b6a54113e06c4324a82a1b654e8100963210418c04790a23d03e5426531a04d63d125127455e048d23325a6065432804fd56cc029d94415ac1f8368574450c1a9178802a59081584c1991812e57b3b3361137365c96fc5b05283f254c641b8da64a042a4c820127786a953a055fc53209042c41dc1e90a18c6815bf258c6415c2fc0000005f0400000fc162f0f70f90f85a04680ed74280402ea60015680f300cba9104c847a4ce5594036ea4414206745b226e0ef00c9435043d9d3724e8100943200489c3dc3b61920186dc93a04c20372592010fb00c9635058b8372a1e010f70b056412022e3725281142e10ca01067a84c93b0418c03f40e5243dcfc85d98a43cd5803f0afc95109042e18ca01326510a0400e6006432704025908810b86428043ca59324ec1b8dc96a058ad4dedb724e8187b632a04037a42c42e0076426042dd90a01 (cond (Nat.blt j 8) 0x16773330e7854c93b044c01c44132008432006a37252810ee1bf3f2171705d001b56ec1b473063d73513213e096a46d86e06acbad2ec4c05d401b400eda8505ae4591cb98edccd9959c5ba86b5ac12ccfbc199900dc842044b61bb612815232e700ed866044cc7844d593720e815bb3371b8a83d91b044e1006922664dc53a0400b40b51f462c0a847c0dc754804031d94413ea0b55fc1a70b63b67256e106657e4aa4383e600ca90304e2370be1b43c036a18810ba86380448803b619014f81b70dc64280491a41a512876da85a0593254e8113e64da83a05b0baa83c91b043ec4ac4a94c6a42c1f9531090593694e811f800294299be193b90a85ef17a0a93a900ca953048a82c6a1b256c11311a63ef42947b56f6780776b226d35876dca5a05db6a1281a54c93b042c1db6952811f100f954507e550c241f954319058a10c68113f218430a07e50842410f1a8c942a04026143b6a65f74bf0795ef43f6e66752b92ef4eb0a70e93a10b246c15e80feb76806df7212810b93261508641f954219052a8388788190c4201a85c93b05d3714e81531c90b043bc067c5ed4b506f06d0705b706e1620713716232bf4295b50720611c8dc8cc1e85c05e531660ed762804ab8ab0b9138bf250864107b07276ba84a042dd0ca015bbb7dc94a0405e74af06706a5b106813c06b36b2333a35fd2b9423 0x419c1a43b550a0100d542405f00ed85404036148c101cd4781adcc6ed3a913da86c94b04791d95cad8894b83803addb7212810e01a71651830bb1f90bc146b4c9ea324ca8166600bf42e150f246c12a21404250b81aa1a900be82d150f242c127f76dc54a0402f74f16ad008764105d85d943fae1e016a34f377a4b10614e3a86dc4b046e151704c1b4c17a37e0b85428056c954319072550c2410b7198846ca55370ec10acb8ed95a047a52ff250842410aba8d942a045ec04a81723e4c70c2c1954c30b04f8879058dd16417801bf46a13bf2a150e410085433042ea14a0113c1a766e0a85f652eb7dc85a0458e14b0c6c185dc42a04a13c019c13804f99e1dc05a82bc5d02905d94a84fc58215370ec10029325508641165a8dc95a0400f30f44e376667376b6a93657747221ea1eb491e491ec4ab205942ea10e011679842109046fc194842014ee1a817e16353a2fe16b12f576842950b044bc7af6a14864112b0085320047b806a233e2c03250c414a30eb0ec6fa1e24711e466b5331291e36e917422b6630bf4b365a4232b71e042773e76376c385d76a108641307ac8178704f45e85f45944a45d45d849c4a93f11e0032501c100c9507076a150e411651b400c420504ea0031501411291a913d218540a04017a17b4e14711a217e1a00038838db81bc46e5db7216811b916a7340b5)) (cond (Nat.blt j 10) 0x175dc32a0401ab1ac7fe4bf1ae6f52a01af4af1283311b8129531575677581950860117e7607b9784ee95324ac1296dd5f4dcc0190840106421080402550d416ae6e20ed721804fec035d89010b76218041d04944e86cc4a87ec1c1ad403e54d413742f40720eda8680401a01a17f34b41a36ea2751a44a40fd3261ad0fe0f26221f35265782cb81be05d15a03b83bd2e1ebc9dc9e08c4eba19324ec122400dc86005ae98890803c49f4bb9db714e810e90b76328043b590201b76c95b05920842816f7a82c91b05d2ea0a81005d85e5b805dc9ac5e91e9fa5e94326d26e0a40f50eb12a56e4fc4aa0f32fc1a32791270f40e81e90e72295e03a40e91a61f127f1e80ed1f70eea53c91b047dc3c03bcb9c05dbd16f1cc85d05ddaf85d49a45e11e1ca8f994c1f9c5a0cf8ce83aea1e011a0184e43c4884512756b4f94c70760f43c8122ca8f95b0502e225b90c344abaff29e81a74c93b0407e2339264ebafc9b044d03b07f1bb96d9cb1b994d9ef4f5664f438032a15410a70ee2550b246c10fbda8f95b0492bb76ba54a069f7152816bbebfda7a06df7152810eb74280400ba542804ee06afaebe56c11b50e70e8954f93b045c83a08983a59d06e8f01ae54a5ec1cfc6c46843bc289acc69c19c006b06d1a61a0b7dc95a05ac4013e13f1326b67ad6f43b00ab06c3284a55324ec11d53724e81 (cond (Nat.blt j 11) 0x49f5cd020a80af4a043476601dae0ca811bf1bd32032143632300bf0eb5f6fb32652101ec1a8818a27a632813332732173c432325323007e48948982c01f01d41a5eed1dcbe97842a50860122776e22852877c5ec7aa1f97a43f056076c2295ba6fa061dc18336d1a1198c8c6e5490bf4b81623128ac89ddcb91a839d886012b43ed0095427065530cac11e7c9521090418a466c72c32c7260fb323a85dc2b05dbb65681008521204fac9d6a364ca8100183476b3cbf87a968d4c4c9d4d61aa4ca810da6328045b86dc5b048ac2e1886011f2216530a046f4000ca86504037255816e35a15a3a63c50b049991882e18c20172b22bc96f53b0402e437587a932a04d98fb95f00061b8a95af55ec032540c14e22a6821950b050ec98dc94990f840061c19811c1bf98a0bd97a0ba41921d2a4ac1006432404bac3d4a809b08ec042b4290b742180419002dd888100b7646040190848100b6425040854a32b06152a4ec163100ba9350407ec7355a5395ccac8182c73d060d42ea14e0122c0eba858047ed9948a8d72d2ac0b6532804763000c9323051a5bb41b1ae57d4ae130e3b74dc2b056b2dbb6168100b7640043fad9201001e1d7724e810750b753280407087e07291a55790ed7548046c06c5ffdeb99f14d860b52201f0854932b043c1c843bc2d4a9968c94a3985210905b802dd4860137f 0x1fc65429050ac05b43b4062a56d8ed96e0ee19c818a7062e5b9938819306f66f40b87318052852acbccefc83a43663690b72108059dbf258864100b874205ffadf658a813e7d96ea3b05bfa1258ca8101eb1edb25be8ec14eb001862060c818267fc7f44ee063ac1ac18818e25f25aa4b84a266e63c5fa4243743aa6ee07543280401950dc147ca65431904180e31f8df848e81853841b4ef6994c424128dddea1e99ec2994842414259328ec14664e4b96dc3b061ee592817e47c2e14c6010b852180617728e8185dc32a05ce9588054fdfe9950e413b2ca654390418bca9854390418b24d7b29950864116300b865404f11ee95b8dca6a0595328ec15ec021ee59681b9dca6a05cbd7a64c7282c1b94ca3b06e5b28ec187b931a061ee50a81429631a06e7718e81631ca0b040000004f055a4da418a1a9654390437259601654c93b0403724c810fc263b8dc65a043f003658c017a506286d5358ec187b542a0407b2061848c88988cc8d4c9d889de88dc2f42a42881d8e10c9418ba67034c33533e0c58ccc42b11c189bf254864132832a008c08cdde88c4c948d14d1ec02ec280c3230dc93180418b766d248f1f952848d4186877f23d23e23fb8dc93a05dd88cc8882941c8933133a06e0ed85480617724e813f85687227b6062a0183b76252c73e2e8c96f93b049948faa1b24ec12b8)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x5de55ed9fd0841920064902d01c55cff1908641fa64219040319514146a46c0f1b8dc64a06df71928100db96304cc81879a9843190402e1d40175b964a04b842982c806e162d42d064898c50c5fb41920064c9085d82c10b8742805af5397f2990e41a642109051a4ccc36190a014343344622b5fa643090558c85d0c2810638800bd625425063e98a50a5a8dbcdf9418f8064a819ad241d50c6010054324059cd300b8752057c8186a062e13e8182c179b7dc96a041b818bd1c92932dfbd5343618ca01460350e8d83e9884241984a62b0400b56653a0006542704f981d57f0ff018f162042067a6ea7bc064d018ef064842d42d81a418ba062e002e1c88100762000401d0848100762100402dd0941061f4019481c100b874604bd82e10860124215086010b54218041508420107854b873a0485d8c2810dc98580539bf298c24142d0029019240a566a062fc18f106384400653230554d6667671b7d965a044ac00a15e93e90648428828c18be5ed3ed063ec18bc063b874293293f5984a63b0403f259417374cff508edf7196810dc975806a5d50e413d9a90f8495d880063dd6fdac418bc063a16f7f2994241fca621905ccc372a160143a854a62b0402e1d5010b87538042e615201574985a63b042e14ca01001c56e4ee58dc18ac062f818ae0d9632804c547632a04facbdc2e1d5201 (cond (Nat.blt j 14) 0x137900035d94c17e97b936036a47a330478420061acbe4cc93d53bcbad2a0012340df8dfcdc819ef76606490dcdae019a1065d51cce8dad0e0ba87480419f5065e0e85a84ea8197e067c1aec036e18c100ba86605b952d5daddfc187100ba632042e98c2010ba63280403698d010648c0194c0017f8676666006432206d9368ec12e600b864604bc4e8858cce96c55fe12a54e814714703e43a63e73a4001974065a1198dd819a64f700eda8405a980065c01976066881972135066c5dadbedb95a8519d2859e41e4c4a94bd677fca6549041cc372a12010bc4f55350be0e60678c1c5509d86c12ce264fca63190615298ec10b15700543208042e610a01064b210a986c1327610a07f2984241001b84a99c91c9bc1cc019a40659419776703b2a984219049723066e419c3610ca010d8420806a5d08641427631a042983725d2014a87bc3401d8c801427310a041920770004859a51a599c37260a01064ec19a06b04326fc06440bd4196d281b818ee7019b80d8210804193c087432804bc1482df619281b7d964a0402990d4147d6bffa64319060a58c6812f4fa63109040064c83dc197763f43f6a74296f36c74c193466346306590182f77156d00721000419ba00742110401d084c10ab77e063f02a82e1d060100b7424054a019a46ec4f4466100336365a96421904d8800ef63b43b565 0x41859c03b419b93e26e206e3eb7284f83b2066fc54713ed07d6362e24b600b854406e36152815725a65303a236036133ab8dc95a051a5c9cd851fcd88d8d0ccd900190b04fc19bd066c41b0ee8eed2bcefdbc1c893c019b53be6be06a3e77244f477807a3ea069fca843905cfc182f5fb065cc34b2a76c95b04db53d8013c0693b73b87214f1060b57e419b8068a9bd5c066e819ae066c92b0eedaecef1db4eacdf4df96850994c2814ae3ee37a004e819ced4ed819597fd065cc19b8066b12a8ee9cf5bf53ac19b03b96b93e26ff4ef3a9ca842190474ac0b64328055f4daadb6a128106490196ab7da84a047b4da57cc1827262087ccd88fe0d809814953bcc3b3004d4188e90ec0ec41a2177853a420b7da85a04cf4fd401330603ae3af6f84e879206898026108c136306881bac19b006691288ec9e9d063f0bc6e36f54e3066a0ec5ac4ee9d8ddc4928227832b0b43a53a0004c5e3ac3ad710068910a1fd019af0668c19a74a13b06b03b96f64e67623ff7f64273eb0d7642804faedf6a1a816ec06498eb1d2ea0e8108dc90a8dd0ce80066ac197f0668d1f4eb1ab183b56f24e2ca8531904dfdd3614e8147f4fa77e3202fe42800e816ccfe0012958e90e95da0cf002dd91013e30d7432804035d9101445067e4ff419a4065e0197c4763a56a53ae6eb4bb067d1afdcdc23f40a82ff374)) (cond (Nat.blt j 16) 0x12785265f9279ca8f93b05d760ca815612740018663b367806ac8193e0629b2a14864127b0b62108055d192e14a81b6d852a0419a0001806882bcff4ff81a7073b0688019f44f24227f70a06af12c7a500a963005cc82b02801a74067dd081c810a5b3f0069b5f9019a23f17665367b27303e246b5e646c4f44ad0784f72336606624fb46f2220019b57868019fe067c82b4fecff13c1081fd41f9ab419f63ff6ff0ab4287655355a57b1069b8de41911b8c0dc9538053cc35d8ca013ae0d76208049d435d88601060b41a2253534036dc8c123400b7620058ec19ad061aedb72568142f0b65318048e82d8c420136c985320904a808d801750a23f03f10698c19f30679c19eb4e53f46f40a03fd36e0ba86180419a961272d3f47e90726a10fe7257375250735797a5062edf9ddd4a2694b34ee2280086211041a89dc9e192ea0a81065ac196f2742720b7620804018c80810c8c2db6a1681061d08c4037a748532a04186c532c90b049d94dc9ad494df0016b067a419bd067841e0f98f9d2ecfa9ba81d8fcc43f6068e4d910e51d02ea1ce010698418fb063bd39898ea3254e8142437b06480dd51d51a401680753e33e40730ba8728058d019e5066e419bd4b73e66e63ef0660a1748432a051d95dd3800210848100f94350418f14372ac0058c1c0ef8efc1a316fc0678419b54b33e37b8 (cond (Nat.blt j 17) 0x52c403b615415b246e06090fb5ad8f92a3550a815214b53e40031e10ee43c43d06abdde83b1353f3d2bca0629838018a4068fc1edab917ec3ae068cc1a375314607604695340b247b4b74ef77e47cb76d95b051ad0f4fb019b74ad0b84bc0b30b4006fc3b10e90ec1aad7780ea454f4d4ad2018a4068f41e5ab0f7ea00eda86042f41ab17a156d00dc86605e895c90b01a287be062b99e819f2a76d95b0483ec5303fd621a8d954a052812c52a00324c141842930b0401b80e543343406a99dc438ca536192982dddf55b509c27b9062a49b59e51cd390d817f4fe401b70e42a9250990c90cc1aa37fa066e1de95996f043372774a2472062f0a90dcc19a4372a7dc85a04cdc03b69d0127f5272a1060909f8aa818fc06588a8dc91888a90a9401b40e142f4300bf06e6a106a89db4653200da863052843529068c41a25068a548d0c9cc90ecefc036a14c15a1062c5a8d2c8a9c1a000095437058e57d548c01af068b41a21068942f10a90ad3fd0b9cb82e90dddd15910bc1a2b060902b5af01b4e4001d8c90166b633061fc33ba219fc036e14c1062b15f001ac068a819fe068882e509d0a13f10adcac2dd0d0b359fddc55859a4187d43706a76f53d06306a8cfec1a787ef066b54ed6c5ef4cb09b11dd19c18b1368065e49b8cb41dedb721681275066a29d724ec12707f927f064ec1937 0x418ac7740d864380465a23c196d15094fe41929061dc1af80658d39c19f932c0f96b72f6064f419eb63dca8f94b04eddd7610e81063ac3b5d4a01069817882800064b419277632e85f74072124c0063f9bc9ab0e2420030095430040063edaa4b06bec02614c412e37bc272a150641a85c94b072a15024129da5df4b1aa53f737314a4060196006782a325528186a954a054f1498fa9cb818fa4aa3d0c9442c10018f26a0007632605ecdaac36150e015e8195d42c511ff2550241065410805d81dd3f25042411a053586a943a05cb13f8067973327f25506413ec0753e00619818f0a84c91b044534001a6f281aa1069d58a8036a10c10a746c061d589d8841abe064b419217a96a167b79f94ef418ed076320804bbd2a8fede7e65be0087541044a8d953a055a5cb14bfe5504241001a7b0ba8758041ab4069b9198306be558018e93264b17b1566a8c943a0401e8069981a3a068f83d518d1914e01ab64677a17670f30a24706b56959964b661fcca1024736bb067f4fe0d5001c94079c3d118918dea95d90d81ab3060a97b12d0fe419b408fc0e8d2a0da00198acf1e60f34614620f1615912c52a153f05b5007943c91811857a90d01ab1060a03c1756307f6b206acddf934b354753b38562a321060e0192c4ee0698c1a37068ed4d5191d911b5ea15d0e80cb0cc4cb8e84faddb615281))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x130186406c8c1aaa0b22019a8069f9bf13d4b381a6468197e3393419a46f8068f17a53e4f065c01b700a00ed7638056dd7b17b865a14655667a9065d418f5063cc2a85729597fd7d82b2a17652c15f35ba832910b056e819f55b8a84d91b0400ad066d41d82e97ed7c8006ce02b0032a11410668418c1a776f54ee5e35e2060a418f17b90a964380403e5914100cba8004032a10c100cb8470419786ec068c13b41b3bb87c93b041a37a87c93b041b6215bf019aaa86c54b056c42e190e015e74fe5f000fc963040060f05197b9794007f068cc2dd90e016aa06698183a142dd50e013a1c95f94b056e57a9ba1784d8ea1b656c1064fd0bc0063b067aa065d0d85bb00061c418ab06cb81e40150c8410065322056a9ca56d10dc3ad59c83be4f9068accf9ba4196f067f7250c824166c3e9063f950cde9d77252814fd0019a2062b90cb242c1852c91b05d7710e813b9322001c00150c8c14627274fd2265b20f7a8c543a04197c062a1ff0182842806d543714ca0100863110419f26e80763108055c51818a14c681001aae092b01aed7bd7b55bd01f13b06ab41aa106aac1a15fc1afd062b8182c7f463413a4af7e87765e40e90e67e07f81095a548197020343b0d85328053d47f97f56a83bd0b1fd4193f06600182a6327f25e206bec4e039c391d13906aac1a7f57d4ad7be7f67e6066 (cond (Nat.blt j 20) 0x10a306cf01ae306adc1aa506ea419a973506806773106df14b81a7d069d58881ba0532073066dcdc87393f18c10e91c18bd7e58a18b818a5067c5cdc3b654e017ea5e476200c9413051f41931066b57c4389fbcca150281954dc1b06553042c1068a800e506ee419f3063fc1873060ec2ec2b12942bd6d51e419ed066a5d842f82cc75eb5ef10010c40c15ed07a6270086313051f400be541c90b059cc37150e01002fc1a65068dc2f9888060187007606cbc1ab6069e02f94066d01aaa7285215da069c01999066c1c901a685f55256c1b7c5f3081a66068d81a3c7fa06089cd988449c19f20ae0b962c623001b690bd4c19b307506aa5c9d4817d57d0183b0648dfad45976019af7230699d4919069bda065ec1b7b06cb88066d5cbc37250e010aa317897dc37340678819e05ea621060d18ab25bd52c15370a46805f7072069d01b6b50186c06cac1ab20ba4019b006a99c913f53581a6c06206698d855066b1c801a645f152106dbcb89706de01876b86d95b0422f27d4b97f9fa589c2b805a846c7b6065f02c425fd6260ad0aa0a901ed41921061cc2c885fa5e12578819fd5e028006e06c9c1aa2065d10061a01aae069c02d8c066b1c813e4f481a687801d4c841074063edf8d00669dbec1a3f5ec4fc06da8af52066cd70dc9ddae10e81066b9490006b9c03f650c106a069b01b63 0x1060ac183106ae419a3066ad9a58f59caa3710e816324f6069a01a32008632105eedcbc4e90a039d8ca01932c10b05784e901aa36670796690019260094323041a37067d5389aada8805a106ba15fd9cd68818a2063a04f01b16ac1919a00071081b76062c5aac18ab57e6725a16f906285c8d6a8007013a77606a06cf003260d4106177d06b94257c67066557f5a8061fc077477c06b90032e4cc1068d4021d0d812b9000002f055dc1bbd0658c18ed00a984705df802a6154173d063d41a3d068bc1ab7068a41a27068d5eac02e50c01638b95ca4b0403e991417a60b306c8819b46b6b96ca4b05106ba4193f6f956a61486410ed852804d90806afc448cdde8403258dc1067e803194d412e2338002e194a010b9652805692597292c1021ee54e8187b643a04c8419ee00db641048076532805bd997724e810ed652804006d899edaa725be92c11e50d8652804c9c9b6a594864106ad01d48420175b862a0400f906ed41aff17706b94360c820106cf47a99d01b3153b06d9c1b7a068a018b0066d10c9d82c10608c3725ce0106ba82e5d0e016a1fc9741905bfbe9904241327410a0400f1101af716f06af59ac21e353400192e062a019aa7fa7fc62606b91a81bebf2990641001a7e06eb03066a14f54c4183462500cba9304006ea97e019a652f003ac190194184187d0660678419bd)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x5dd1de0193806cb81dee5b712c10771819bb06184183fb9dc43a0617710e8187b932a041b320770a5652ca1b05fcceb01a6d336001c265e065dca4a065b72928107d0ed96580428000818ee06ff818019620aa068d018e606d91bb807c19611795bc5be6b0070b8192506c8d780a89abc03260d817419201f6068d9b7ea1660cb0098321041861068bc19b76f36716a606fa199d4ac1a7d0e7068edfc5ac85c10f99ed7e405b970193e6c18fe5bb06c81ab56f5aec2063b80070856e81aff5b86ac5bc6c193d6818fd6ba6e31f3068cc5d587e71630ee063ec1b276ad063cc19bb0628c3b027ed069e44f82ec3d17c405b906bf96ddaad6eda064f19063f1ae419246e25a51f2068c85d177e6162203b418fa06c9819206aa070a4df019300bc119e835e91be16752b6af66485a943a042f04a96b40068d818a2526167532001aa906bc418b31bb6ac161c95f43b0418b40a953280406b15b15019364c18f61ec068b05b96cc1af86a55b545f804f003250d010ba87080418f8275289062a847e4199c81aec06bb9e98b06a98032500c106296086502c1625624001a6f069b59e1d941a7b210cb142c101aa81bfc16700c954104192066063618186442d1c19b007e5e83ab066b99b85670432c10b041fc1aa901a9c590a5a906bb969d9ed6ac192c2418ec1ea3650e811e106885ed44c41bf8 0x17f0301b2e0dc843806107242c162a841a0437298a01a6c943a069b2552812f306cc0193816701b0682dc07006006106f06e79f541879a7c943a0403729c812381755a7064cc1bf500a765305f982e990e0100654120592a14681854c91b06147242c10a85438047a800c1c21004072d80141ab9004072e002130dc87480401910dc873804010f0dc87280401c18decc019a7b60060617f5006060060c00194062bc0201c610080658c01c197a006066cc0141a2400406bdc019376000573d00559d9002550659c031ec002c196d00a065b802419b90080689801c1af7006071c40141c720063002ea61010043e20035fc005064800181c3b00606d90036ea0c100406d90032ea0c1002070ac01b11002ea108152106db01ab0070941c6a0b87438049d41b71062e4a8419ed5f2006b81d019765819ec065981ec18b806aa81ba2067f1ee15203071a81bb40b60b7062e9cf82f729904241001be506fa41964067a818b606e81ed81aae12f5ee065b819ba070d1fd8182206cc01aa206a8019626b27ae07e07d77e068c0cbc036e50c10ad87b943a041b6406cf019ba7740a10b00af07d7feb8d965a041f41a7785d943a04cfc00679418b106dedec41aa96d7a41969070bc196f06fb01b3d0ed9438041b7e06dc81b6006091fc1ff019b6770068e81b2a069f01a7a00c964104036590417e80aa) (cond (Nat.blt j 24) 0x10b00b90b6181bc1966303b6992010dca648069b254e8106d969b714e81060c000b60b70be0ab0b10e50e63c2d42d02f470ba6428041b22071e0c9c3729d2010065210041d8ab59c57f08a5d2a14a81853c90b0454e56ad7b9002ac2c02c42fd1482b42943802b82a02dc2bc1afd071ccc881ccaa99b97e57e8185ec699324ec164a853a041b214f246c100c8535058aa0c68167d831c90b0400c19ea0030a3060c400c2d97fc00c2d5a9000c1fd7f00081c330040ad069d00101f83250ca010020ae67d001e01ac1a81e82b82801d01f42b41f81d81fc1d3c064b0193c06d98519a1d8cce06cf81bec060f0186020906328b060a06d9db17a04069067237065d9b331729b710e810eda62804007f0a407a07306807c0750670ab07707d0ac07107b064e4029d0d810eda438040369d041201b38060e81b60064981836a7dc43a043b69da0176a843a046b56fc196b69ffdb06f8c1d33458a9daa10a81762301b6486c954a05435206bfd8aa1468123370898006e75f0a20720a10730a0070067062ad4070a489d526c1a95bb20473f308a81d90420165daa1528101a07f06f07007e06b06406e062a11489a46996e217250e810a85328041bbc065e17854c90b04007306e06906c0629019600a8643806193246c12837218e0122806bcc04c1a01d81bde077063062075066064f018a006ff8b 0x1002101aec0044803214cc1003240084c82b8ca8012828f12e242c44c44c0b1290ba32a06376a532a0419b876dc83a05954dc83a04182d5803b6950106ca57ed6bd50aa46c10029c4ac3d449c2ac4a03fc5323a7dc83a059cc19b261b0020643290020657f4003e44944981c370688c1cf7081ce90b0065c56071841921003cc80fd0631341261220a60c4903e81c6464a832a05733766d66e0744c2d5bddef80083e02dc00960020a00a32ff0041210dc8648040104b819800c4c4032a19c10130f6076543e83e01f04a81e03ec3f03e43cc19003299541a62c90b05a8c3b6952013046612f1061ec2882e94ca01a5dc83a04197f3282400f0341d83cc3a03d0f0f50ea0f2077789a6c532a041aab0a8a6c932a058f41a02a150a01065ec40708c19ef070b41ce3063b69f70ca81a6dc32a041e970a10627f100d0e70ef0be0ed7bc76a832a041c7b07806bad5c41b3f5ac072d56bc00f10ee2c3ac2e03883b41da606e801978070c81b7a0dc853805ee41865262a7dc53a05daa14a810740060620ba6318040141802e988601003075e80081d7b002f83cc3c8390385c0650ec0eb6c38838c2e01b30441ca63350a640af5a858b08e5250e74a853a04800ba64405fa0dcc2e90ca01067a5bf58cb242c1a4dc63a05f9829c3b690a0142a851a0400eb0bb)))))

theorem ok : empty (outer blk 25 700 26 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_case1Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 25 700 26 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1933 : CC8.value h 1933 = h 7 8 13 := CC8.value_turn h 7 8 13
    have v1963 : CC8.value h 1963 = h 7 10 11 := CC8.value_turn h 7 10 11
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2509 : CC8.value h 2509 = h 9 12 13 := CC8.value_turn h 9 12 13
    have v2765 : CC8.value h 2765 = h 10 12 13 := CC8.value_turn h 10 12 13
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v3567, v2509]
      cases h 13 14 15 <;> cases h 9 12 13 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3567]
      cases h 13 14 15 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1933]
      cases h 7 8 13 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1963]
      cases h 7 10 11 <;> decide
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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,true)],[(3038,true)],[(291,false),(2765,false)],[(291,false)],[(3294,false)],[(3567,false),(2509,false)],[(3567,false)],[(1933,true)],[(1963,false)]]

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
  (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x40160f93210904013ec93210904013c983210904013a97321090401389632109040136f532109040134c5321090401329532109040130943210904012e54321090400a40dcba980400a70edba880400a00dcba880400a30edb98804007c0dcb98804007f0edb8780400780dcb87804007b0edba680400790edba580400ae0ed87580400750edba480400730edb7480400a80fd87480400a60ed874804006d0edb5480400a20ed87380400a00ed872804007e0d8732804007c0ed871804007a0ed87080405ce00fedc504054c00fedc30407403fb6c010166c03b72c0100600feda50405c03b6e9810000003bc100fed950402003b7254101000edb94040240372e48100000033c100edc850402403b6e10100000023c100dcb820406003b6610100000027c100edb740405403b65d0101300ed97204044036e5cc101500ba9760403803b61d0100c00dc87604028036e1cc100d00ba8760402c02ea1c4101a1003661cc101800000ff0403661c4100a00a9861040000010f0402e9d94101500a87630404c02a1d841011300261d94100f280261d8c100800987550402c021d95410090087653040000001f040261d1410040087647040000000f04021d8dc101000c321304038024c854100c009321304028018c84c1008006321104018014c84c1004004321304000000bf0400c840c1 0x1008ec8da61d95241006f46d3fb724e41006ec6cbfb714e41006c3fb654e41008cc8ba61d94e41006d46b3fb710e41006abfb650e41006a3fb610e41008ac89a61d90e410089261d50e41006ac68bfb724a41006a4683fb714a410088c7fa61d94a41008847f261d90a410068c5ebfb724641006845e3fb714641005dbfb6546410059ffb254641005cbfb614641007d47c261d94641005dc5bbfb710641007c47b261d90641005cfb7150641007a261d50641005bc59bfb70c64100593fb64c6410079c78a61d8c6410078261d4c641006fa61d0c641005944f3fb708641004ebfb648641006f46e261d88641006da61d48641006d261d086410069e61908641007984e7b70c864100793fa4c86410078bb64c864100783f24c8641006fb724c8641006f32e4c8641006e869261cc8641006e3258c8641006d85d6618c8641006d068e1d8c8641006cbb14c8641006c32d4c8641006bbe54c8641006b3254c8641006aa614c8641006a3e50c86410069b250c864100692e50c86410068a610c864100682590c8641005fbd50c8641005f3150c8641005ea550c8641003ac38bfb724241003a4383fb714241002fbfb654241005844f261d942410038c2ebfb710241003842e3fb70c241002dbfb64c241004d261d4c241004ca61d0c241002e42c3fb7042410048e618842410058bf0c84241) (cond (Nat.blt j 3) 0x5da150e8100cde9d2d4ac100cd69ee58a8100cce9ee50a8100cc69ed50a8100cbe9ee4ca8100cb69ed4ca8100d84cf21da54ac100cea1d254ac100cb619254ac100ceccda1da50ac100ce4cd21da4cac100cca1d24cac100c961924cac100cba1e590a8100cb21e550a8100bfe1a550a8100ca21e58ca8100c9a1e54ca8100be61a54ca8100c8a1e50ca8100c95da14ca8100cd24cb706c100cca8cb246c100cc24cb246c100cb94cb246c100cb10cb246c100caa4cb146c100ca18cb146c100c990cb146c100c914cb106c100aee9ee1068100ae69ed8868100af6192546c100b9a1ca546c100ae618a546c100be20ca546c100bd9cca546c100bd18ca546c100bc90ca546c100abe18a506c100af4ae21da4c6c100ada1ca4c6c100aa618a4c6c100aca1e54c68100ac21e54868100b910c9946c100b88c995068100b80c87242c100af8c87142c100af0c86542c100aa4a921da4c2c100a9ca8a1da442c100a821e54c281009fa1e4c8281009f21e544281009ea1e4c4281009e21e48428100ab0c85942c100aa8c85502c1007ec7cbfb72a241007e47c3fb725641007dc7bbfb719641007b3fb659641007abfb619641008df2e9d9641008f7f25d9641009a6ea1d96410099c98be61d964100994983a61d96410098c8fb261d9641009848f2e61d96410078c6ebfb715241006e3fb655241 (cond (Nat.blt j 4) 0x400fa7328043e9d8201a7dc93a069fb64e811e516d16900c910304cd801f1cb95409043e02c8db01d90ca0100898dd0af04b8dc88d061ee5710ec11c8d49206b44dc2bcb28c00890dc8ae84b0032e4cc136f2310ed0e700c9431072e54c241cb95319048c0194c4201b95dc4b072e4c424112f0a71a50764218041d884201421530b0403bd3b4edcfe9b0403bb3b2edcf98b0403b0edaf98b0403aeedfe98a0403acedfc98a0403aaedfc97a0403a8edfc87a0403f03afdced87a0403ee3f3baed87a0403f1badc87a040420a98b97b0403a737eedcf95b04037ced8f95b04036fdcfb95a0403aba7edb5a0403a4a7dcb5a0403a276dcb5a0403f7876c95b0403bfa76b95b0403f3876b95b0403ec987a65b0403ef3ea876985b040371368edcf94b040366ed8f94b04036d364edcf54b040362ed8f54b0403afba7dc4b0403e3876c94b0403e1876b94b0403a9a7b964a0403a7a7b864a0403a5a7b954a0403a3a7b854a0403b73b2876954b040339330edcf93b04032eed8f93b04033532cedcf53b04033876dcb3a040377a76b93b0403ab876b93b040373a74b93b040371a74b53b04036fa7b963a04036da7b953a04036ba7b943a04037a874963b04037d378876953b040376874953b040369864953b040377372876943b040370879643a04036e879543a040361869543a04036f 0x41a02e0f84da47a5d0632690627c046827a3d188fa018d4cb042c11f101181191198ae90989f098960c9907c14c7102c13f73bb482f131a91635971a13af0b300ae1091098b982e02d018d92e832e442ed21e85535804e94714a90700fe762805dbb656810bd4a50ed762805db7256812af0e143f2b33ff2e12ff0097653045f05d82881d5a3780b12bc065320804b86e5b716c10fb9648041983ee4ca0156e4f706c11418c3e654b706c10a762180401948401010a46cc5b50bcaa4fd540ac2ff1b9202bc1d084201230642931b0550b0c6c10ed8628042a190a0186dc54a04042c2a23f03ee16634cbae570cac122d3a50a12af216530a054870c2c10a86218042001ea1b714a811a80ed864804000c953304a8c9e4f94f9c037145013a400c5103048dc40e3b95dc3b06e570c6c12eb009b81f91b8371d8a0100c7653049800371850137d00c6103049c0ef89f8dc029d882010a7610804019480011f1952c10b041c03ee54a0106d06c006a170108d0ec03fa5d010703fe0076326045bc4c4bf402e50d410fc0fa0feb878043b69da010fea768055a7fb93a069fee52810a7320804d17e00d943505dbb64e81b8ed93a06e3b652810fe7648043ee0ca010fb8438049e4dbcca4190842010a7432804afdd3b64e810fe74280403ee424700372450133f2a4cb042c11ec76dc93a043b5d8201))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x1432510b0402bd1634f552b0a80a92b300c951504032504413a74673a50b03394a73ef3331635330e70e83273351674b94bf4a500dc8600618b706c1463862c10b043a068802e54d41cb95219044dc7e88d89906f82b4f3be0b207642080550b042c100cc51fcf9ccb44fd2d4fa52c403fa610113833637c5680ac0fe8628043ee18a01b86dc5b051f45ee1d2e4ec100743260432a92bb272e5506412c7e1190a0a3420142a001314e306c076320805286ed93a043d89950cc03264724743720a30a864380590a546c13f6cb9510906e57706c1074320804c994428142c0630ef2802fb12d1274b94ef06c06d069455954991fd2943fa612012fe46a46c36a3fa36233a32048032544c1265b92c51b04032548c148ac47f48ac4841d153ee4a81272842951b045c41d43b610a0186dc93a0613724e81649d03ee58e01b96dc4b04026190410a964380402a1910127f0a843280402e90f94e907d07e2bd46f47547b2ef43b43d0622ad1f9b9dc63a04d3ea3322f82f013000c9503058cb142c1b93c51b041cc032550c1b9c543a04c1fd173b96c53b049685270621950b0418c1801841906bc387d50c824123213e86dc43a04046a1fa0ea0674200bc2781741ac86dc32a041a404f44621ec551b0b890b90c11b9dc53a0520fb96280520096321042a18ca010a76328044a424440e30603fb1f5 0x54b14c14c82bc6d1598ee8fe03ec025951c10b90dc964804ae09d83b6552010b93370ba288ac3b69d20117226e26a13046e00d953505184ec43de9db716c10ea42013d2b00a742080429d08601426310a050994c681c9531090405b20ef00c965104db4dec6b53fd494288dfd3ad3b51fc3c0f8ceecea428c2942e0a84accd94ba43e213718e810a60a7013f548548d148f84ee4e9cdfc28428c4942d132f327f27d26326b109a4cacadc59c7fc2d8ac4d8cb9c60f60b094dc63a049e0292a3b652812e30a40ac0a602e5b152c14524bd17f0a7210804f26e014943faea601000006f04dc468d3e50b53d53ed4bd5941e03fa60e0117c00fec9504db45f55b43faea20136a0fea8780549c3b6a1e0100feca7043f2a1e0136e4ba4bc3ba5a6384983f02ec3f42f0cf0da86dc5b06a3b25a814683b03a837636e0a00700720a3a86c54b049b48e450be07e2b527f0a40ac0bd962c51b0659314ec116f0864328052b004eb4ed3fd2af2fd54fb93a0403258d410be1bd07106d07206e273231070642c51b04bcaa3719281074015d05a93f14c82bc2c0d8803ee610133d16f4e74ad4af0b00ab0730630b206d0b34445ab1670b70a86318051d06b003254d410692750e513722700cf92b0fd05993e14b82ac2b0ce85b13892a8ad8b80518eb040ed86380438cfe428561a925b16022522b1e7137) (cond (Nat.blt j 8) 0x156b1a50dc5328044f0b806d8313f16086dc53a047cc1d85dc88470be2f7015f8fe95a10812d8ea82f83c45e0ba03016bc1b8fd489d5f52c55e55fc3a8884fe5594ffc18cccca1c6844e403150d41954c53b04af4aeca843b47847c69f71528127c2be0eda728045ec3fa192012f00ec0ef52e16d016b57946b0fbc8855ccfcd5850850c500c01d0c90147a2fc2b84a85264b80be1bb105888f90c84d86e06a46d405a70663ed1ff57732b009643704fd9a5aa5e21a95701f842e18c0065320040258c8c14aa0064320052cc2c51dcacc02550d411b60e72720085715753eb5375393f13f916406542180419d3f94a0bc8c804d44d832742701efb95fc3b047a45d0bd53e45a93b45bc5a45b0dd45b85ac0954dc2b065530cac1466628004a003254dc15fa3ea38ff15e993e01f256a57e3e45323f234190c82011bd26d3b2550c641c954219048b4190c42010a75428045f448e9fb65681954dc3b0655364ec14e017300c5303064c70c2c12e236000a7624044bc1884e803be0654328055c56a45c0ecc794edd494fd4fb45f448c5cb9543907655086412210065420048014cd4e4ecd3fcf84b8c51300b0482dc22e92790b317d0f92394bf0b200ec9480ffa54f706c11b24bd23713b350994428100f9401d909813ae4fc3bc2764380a76428047e46b46b81e46d06bc6c46cc3d005be3a81ba (cond (Nat.blt j 9) 0x15f90fa0f60f74630fb6210fc0fd0fe46b5b92bd4674716a10feba68058909e09c85b58f18e97b888d4883d1300cb953046dcadcad46d83b5d8e010ed7648056dc8913acdbc01d8c84133047cb8dc95a069f725681202b82882990ca0147b1faa6b854a043f9d5201008543505d7b64e815270a7532804052d52957fb8dc94a0429884201a6b843a040298c901019a97990d09996f13c16f84ec3944a49817c83990e16916992914e069d9c17b82e90982f02b4c53447c47446243a16c13c13e1e016f3b23ae33836e2fc3262e2286d48f4c808c8e90ee15f14b037250e0123d0e02af942c51b04eb8029cc90132db9dc43a06a3710e811af125b94c50b04cb82a0c82011290b92ed632940b0405af3310096425044accc869c6d15a8f885a0af85b06c405e30a242923b5b14e5433559ed3fc4a52dc62790a147d2b700c9545053e0bd85c0029d8d013bb1ecc95410904c9904281001f53e84910908d96b03e50a15d90b9198c06511a4e43b84e80fe8638043fa1bb152812f44fc013dc4850848cd6a52f401d0c8415aa4245701670c69c6805ac6880324c4c14f94792f31ae226339471371005959c13d03f92b0ff88c16992e96a10895c024b85360ee2e61bc0e5228010855b40250c841009432304ba458c1e8b2fb2f71fab9dc54a04cd13d0db0bb91b088400f90723f922b5a14b53fd569 0x5cb802a10881a42b51b0692e54a811fb00cb51304036e54c15375356bc1a5262671277a4b962a04edbf25886411ea16601a901a099d9a4b732a04fbe93724e8107966a00eda420599c03f6e181b8fea4a0402e1d0010139d8d55f401d949c16fc4ec1304fe4e44f45325e66fe00a76550402a1d58100a75440429d482010a7521804029d88812aa0fea62804b007532305690029d4d013a33a127e0a87428058f08806f5a892b8bb15e1288036e18c14b1fc951090692e18e810dc974805d0a546c100a4324050013b429d5020100953220488c1900254c8010750a85328045ce4cb0c2c127ffc9520907254842415b652a875b93b056c56e4af40150c0415fcb85dc3b04fa4e854d93b04b069a4b852a042990c2010a42108052f44983ec01311326bc4ac0f04be4a40dc984805b4a55f15f34b34e3718ec8fd4a4eb4da5bad4ed4ccce4cec98c984d16756b5375b91f558f84ad41948420106a273b85e93b069ae14a815aeb92dc1b0614b706c10ed8548069bb61681a7ed85a04026150410fea648042f6992e4ac10ba26301aac8cd1e579ce854bccbd7a4cb48d8cf53f5abd1fc38d2c4bad29c025d954100c97550479544c96642a9b7dc95a054a29add5281b7dc93a043b699201a6b732a069b7256815c2994ca015b0002c43b5d5201212b9290c34f9854219054d48d905a175dc93a040)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x100ecb92057d9e914f94b02f1bd87bd4e07c55986a95b9de03dc3fae92016f15f14a713d00ec93104db96896d1b91b887c97d82e41e143641700ac2ae0ad93c532a04a808a4cb0eacea59a5ab4be4bec694a851ecacae1b64ec10e01e55b60b30bd728541a04f26928adc41bb853dc1b059214ca811ad56f3e317a17801ae00150c441628531a06a16e4ec10ab0a85428043cc2b02990c6010ad5bb1a50219364ec186d954a043b85bc3bc5c6e17b0ec11af728531a0406ad2aa2b33b11f7a4b862a042986ad6d06b06a06a8052533572576153117556328b4f96e11bc52b67762b5f13ef1603b53253f3153c53858fc3718ca0126e00c963704dd6a3725a81609ad8988c9bccab807396b55ed52d17113c3b13213ef11484cc5c85cf54fc61d3d549428c6ddaf46e06e46e949d9cd9d55cd89c9d9cfccb433376a72ad3ed1fd2272f12a03ad091bd5ac6ec9e0888ea4020d248c48dc06b35eb52b16f13a3af2ff3ed3e97710094322054919c8032e55c14fd32d6fd73953b0dc754804031d94414ef4ff07d1b16b71b21b31b466d56d6217394f75b3fc95219041a403250d41a8dc94a048bc8a51243b690a0148290c82010c5d4b98f881859f0199b9c18d5887f69db656c123f00e80df8a00eb9530426bf4eb7c027e221222220fe95109054fd4f47e05ec8e807284f40724f6662265 0x47fc5c4e995bdbbe614842414680fc75dc32a0407b21745fa32777d1e30c6fd3d8037215012407387b067c6f83f63a11e36603a20ed742805d3714e81011e58bd6d5c8c5b508dc9d085de0ffcfbdca5cbcfadcb57b42d02d568d78dcd5cec0371d80132219199ab97d96f0032e4c41854c93b05146a6306bc3d7a0898300c85330553ef675348b48b88bc8c1e01dcddb7216815bd5ed5fb72f4f318c998cc91f70c8e0a4614f246c112622d128016edab5085942c132d229853c90b04700c812c9398c0d4f1af1db70ca81435004945ba14b246c112601c99cb1d214ca810782213088c04680076432045847910b458852c74e7292fc1d87acbe48b11000369d801465007643104da84f90a109ae1724ec11e9b71528176dc53a0550f246c1543c90b052fc6f12dd4c7242c11e22f006d2088c05a33b700cb533058f3e550c641f954309051d1db14ca811b62ebf953109048590c2810661fc01be1299ba9bd9da8021d8c412b412a2b577a0cee4ef4700cb951040000003f047e8000017c13bd6b3cba65490405373a37236eb7a356b53f3b76b96b51b65633f51fc3650641ff667575963c50b04bc8888a8c0190c0c142f3eb0a743080400dc862804b885b0a895a0efa1b150e8163901588dd1cbd0a16c16a82ac036e54413af4212a732426401bd87b47b96802fc3e17c003fae501) (cond (Nat.blt j 13) 0x12a81a30f21761751be00b8096aa732776758b1b906bc182a5fc43677e1c9c8029d90811cc241e42f068c5cca2c07746d1a9db18a9b886b57a17e90d0182a0eba86806eb72628176e2bc06099de92929ae552810ea7648049b003aa1d01194841cdaa5cac0324c8c1eafc98a05a842d05ec5afaff26281a6eb85a04026e26f27027127201da505f173f5ff77123c2bd3f147b6a726500a7644053e90994c28126b0018204247666260ed343b96f0394f5ba7745225ee73a73c33d4267a67e643a0a42394783e81a800c6431057f424b14a13bd3753786a35f76634f533e2681eb26636546f01d90b5ec73a4382374763e67380fc772520342881eddb1de0b9439d8ca011569d4852c52cc014c80413b4370367cb952090423221ef46b6e562d2fd2ed1bb01fe9da12b8ec9db1a80af9db93f91c8f89d8075e87343375f272633936146a23601fe5dad9fce851c4f85cfc65e77334330f77353363ff77f767771fdb953904db8aa0ac8dc57c97c19f1ba99c98f0cdc9853c0be0d987903b69c60123e57146723332c1fb33e537e7fdb6a04d9adb714a8101fd81d6629d96810737ea01781cb85e10b0c9129024283003f77775bf72d17742b37c42d7317a24293f97337b77375f71727f376367732c3b01794e71675775ff5f567377c6b96216e517d1948d3ec1845f84d8e0ed8528069f721681 (cond (Nat.blt j 14) 0x15bb2ec3bf22f53952326673f6a7432c50b04be4df84ece9407b90a06ad457bc18af6617ad7af061e51e5fe5f95f9c182452f218d52b5ead192e57152c1b95c94b0402e551416367606ac66e66072acb9421904bb8032504c14385265622f057233537f434532c40b051843d56f407be5287b20796a6297a018a86784727f2061b9ff418323f737e0a764380548d4adc95c9ddec7b48b92dd2e46d91cdeadafdeb6e17252c110367a1f575dc94a049e40060b9eb81d59d1481de06cdaf03b5d4a016ff4a9061a5fe15edd7710e8176dc43a04e81adc2b037214e010766fa1f501ea41c18dc227b01ea01bd8c1df98b91a19a01c57f018c183e37459aa93d172f27a67a406047e7a0305b81852d99c1999026f271dbfc98a04abc76b35376e57636a952e4ec13f71f46ba26ea6b542a043a950a01b54dc3b051bfabf6d6813e8009a09ab2550c241460060d8e7a00676287767ae0ea7628049bcee4df46ac019080810b40cabd6b03e48910a83c99f03cc40152e743d060ccb77d63d0646257736337a57ab3ef6a372f28452f52d18a84750def2550824127826663a1a82650b22a42ad5aa0f72224280f067a0f1854dc3b040487fc9543905e84fad9fdde41811bddc58bdb9cdc57b57fd0e4182f1c87752e36397a773530fc1ab5cb54fc46616373ea1bf2626a92612a10ea742804029d0901261 0x177f6bd6a567f7ed70ac48e9473b62f6653ec2535b915ad5110dd802550dc13b54ec4ea7624e83ec7f02744300af4bc4b87782d0fd1a1fe14cb242c1305c83a07dc39dc940650006432205fcc2e92c5ffdccc8d90a50a99a5ded985ae4ab52cc18337fb062d446bf4b95e573f00c6435055800371910136f46328fc93d4e85f84e899c4bf0ca8ea8cdc0062a9fc02ddad952aa061c1ff1cc08ccf95381ce92b909909d998183b7340dc863805ddd8f4c6777e33e6062bd2bc182f7f73e84c853153d874b53b04bbdcf1fa0bc538037255201b86c95b049a90992b9db90d5fb98cb242c1862c90b05d3718e811660bb1eb6f900435fa02bd9c1ef9af10e8dc13d8dc4db8006285f9c2b99d432b931cacccd7fdab4a859bdeedef5aecef818a77ef6e12783e05b32dac61b7256817345342a343836e4f436f36c01f942b19cca5fd6e17f1725007632305ae129018245fa190a4989442d6bc4f6264764263f9541090429d50e012274a87640dc543805507242c101fadefc299acd7d54cc472332b66d5f76677b5061fd1fdffd8ed2cdec4cf98fd4d4be1cf4bbc3b95c51b05aa8be8f90d8807bd0a4765098adfa5bf5fad6ed78cbb94848c407bc0a36647b07b26b047c7fc7e86fc7ea517c89854c0473c73a7a87384ee2ec4bc3001d90d012b66374af33c4697ad1fb32863b62f3612f45e35b9))) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x4006907007406a0a40a20610630a006272723356f2519d7b467ed36d12356d53d061dc187d343721c2015e67e62b327f6e67a400db923043213a91e89ecaa18ac5f4abdecc68e9b7216812b027876217a01d06a0a007e06c7c1c0199e07a07872322f56b1518d7a403e551417e83680fe5680dc87280469dcd57852e8da8cfcdc4ae958c585ccdc94cf93eed5324ec116b1a95f61e93a51e81ef001f01e81a0191b06c6960626ff22b5677b97b76ab6e12f11159465357b3061d52f07263209d43f954219042c0d9cbc8db9da80701817501e81e01881999601ec1941a9b6a9fc95419055883721d2016bd6fb2275637b52ed0dc873805eb8029cc8817b152f061bc8f40290c98126e77c4b5326540a04193b77732553a762a043b694e017b90e007b4ae531c86f95b04036a14415232a813943d74d863a05fa2153242c10a85438069f6152817e34b500906390025a6bf0095c036a58c100806622c00760036a18c1007593bc0193b001818d3c4028185ac002c185ac403d4c0039adc035ae8031ba402dbe0029c94025ee002018e9426007063b001818ed009000004f04021100dba9104018cf00199e401ce00dba810402024e80070628401c300cba810401818a60050629c0141867004061e4010186c003061fc00c18610030619c008186b0018770618818250608dffdfddcdc2f818b7 0x11ef13aa4b853a04ef8c92147242c107657d2e307a642851b0480039829c2b82c82e03a02942cc2d0298a2e47ed0617d6c568418e106b76b2775b306d4ab5244b532400a752404fbdbb1ef872a74b32c193357a2f6b76d93b041d8029951010a654380692dd8a810dc86480418392bb7eb2ff3b57770028c3842fc2882801fc1f82c4381a616a95e818b406610197f7f87642705ac4a462a009854705f8cb9cc8c00bf0bd0a007e07d0a40af07c6165a8578062c81903618ca01065f1fd5d849b56a528588589c187f061f4bb832e52ed27e0eda62804007b074065ac2842f02e82b02a01e81f81e42f42edcfc9ad69c1851fd894187d3a5497fc187b2ec0a963280402618dc1061bc3720ca01066a12416895c818ac060ca0c7242c11c372152015e1524cac10eda618041866a6b831a05784036e0cc1001bc2c41c41c02cc2c82c02881f81dc1e02b8182b6e373977373526157d5d1d57ec187337b225508424106682550c4241255bd7cc186f0d8532804657856806289800db853053aa1530cac11a20622eb4ad3a91fa1a36367622e6060f9583217e4ec1002ac2a41ec1a01a82b01d41a5d88456a00fc95305cb48e55d5398dac36150a012e516c177730002a02981e01d01bc1b9cac8dd5ccd46b5eb5f100f95350497f03701b110183862e47c47d1b4f95210905cec02550941378371) (cond (Nat.blt j 18) 0x41840104dc036e50c10031387ea0031367e70042d394014a0a94328040143b402a191810030e800a96460403c3a43f8312c12e1b100a8642057e19d0af1ee0008d5a5003c838c3b019ba0fb12512912b0e230f12c0ea12a0e87384b90d86438045c4026191c15f43602b87747ee062983725ce017236fb064bc1d904201674841950b0418795ffc96f54b04ca7dc96a05bcc6fc00c3fc032e15c10030bf06b0046290030e100985430400bf0fd0fb0bc0ed0e90fe0fc0ba0bb79e80ab17a02893819981d81d17996d818f07d67be1c19ea061b018746e20619837210e01659b57bd7c610b246c116800db843069ae10a8174cf81e5ff3217e52c14e45ab003e03d82d839c3dc3d438c2f42d42e42d107b807006e5e007565ce9fe01d96c018ea5b606a3e006d1427fa1ef06107732a32453f2fd003d83d03dc3d42d43983882f82cc2ec2d038443bf06c3debc186f601bc1b56fd6bc18e9063bc1fd6d41a56cdde4a957841ed2e5fbd4c949cad94a5a076854c92b0614b242c10a93322eb3312ed7a97fb3e73ef3f27fd3f11fa4c7dc29138169c00f40f20b20b40a90f30f10e30e40ba0bf0b80b50be0b17762a25be0dca768041dd5066c018290dc7328040329cdc125ec5abc1869481a419d6e56a418e95af0635ad4b37e90a6510804b00a6534042994c6012fd32a0a63108047c818337a1 (cond (Nat.blt j 19) 0x46062ddcb4013c17e0741622cc1642802a1d00147c36836c6e7749532a05598193e0a0c96f53b0401a116017120598182cfc9530904c956815d40086064d800c1a2f0097637040084d038800858df800160281f85c84f84e44d05e05e8dd8dcc2060ec694880be819736f92ee3275ff329771060fc013f244dc5a44e05c44f44ccdc8dd43068d44882e1989f90be47fdbe019725fe2ed862c91b04006d07707513d1c5dc4d45d85e00108408156e372b52c91b05ba029d0420126d42236d6b96fd874c91b0418a262c065b0da839ae1764ec163126d062d401364c4bc4ac19c1c45844f11bc187a0b06745ba1c3060c9ef098d2358e9d3614e81120239623004d04fd112912c13116d07316713312616806513612e14036614412fd061dd9c519a9db616c15b646b1781f33351419666b06b2a4b953a054bccc0bc0cd53b0cc80130344944d41bc58c4bc488591216b12a3c5b04ec184187466e5b446962a060d0021d44c118182b1751f0332fc953190419626ac6ae32d32133206590182e32f2a5b76d95b04c9d44281a4b763a04ba8012a1230ff6c4f84887126061b99a16b829118c632946000a74220418616a92e72700a431080518293618e81863c91b0400fe1300f70619c3a58a5ead298ca0ca40120060504bc4fc4f436190a014316a56297e92ed002064f801018002e55001004139 0x400c2499cc00c380fe000c2f851330032c6e464d20bd4481a32b3004063065b40102ec1881f51206acb2ae0042832b500325d88011f065dc01019d2cc01419a9005340142e1ae401068d9f80105c19ac00c5bc4e800c6a8f9c0085fd9e0015fe40101834003061b40081924002b86d450c20058c1fc1f9bb9bc17c9ab001a81a616517808183320cdd7919cc024e5e072e6ea064e93a000aa0751631651b10d1f824e7)))))

theorem ok : empty (outer blk 20 700 21 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_case2Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 20 700 21 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1933 : CC8.value h 1933 = h 7 8 13 := CC8.value_turn h 7 8 13
    have v1963 : CC8.value h 1963 = h 7 10 11 := CC8.value_turn h 7 10 11
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2509 : CC8.value h 2509 = h 9 12 13 := CC8.value_turn h 9 12 13
    have v2765 : CC8.value h 2765 = h 10 12 13 := CC8.value_turn h 10 12 13
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v3567, v2509]
      cases h 13 14 15 <;> cases h 9 12 13 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3567]
      cases h 13 14 15 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1933]
      cases h 7 8 13 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1963]
      cases h 7 10 11 <;> decide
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


theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1.H3 :=
  OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1.main OMACombCase1.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_case1Proof OMACombCase2.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_case2Proof
