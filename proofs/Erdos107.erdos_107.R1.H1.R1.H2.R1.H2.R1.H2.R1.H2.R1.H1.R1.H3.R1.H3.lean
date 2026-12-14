import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-! Split the case by a decision list of fixed values: part i assumes that the first i - 1 listed
conditions fail and the i-th holds; the last part assumes that all of them fail. -/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1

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
  ¬ (h 1 2 3 = true ∧ h 11 13 14 = true) →
  ¬ (h 1 2 3 = true) →
  h 2 3 4 = true →
  ¬ (h 2 3 7 = true ∧ h 7 8 11 = true) →
  ¬ (h 2 3 7 = true) →
  h 6 9 10 = true →
  h 11 13 14 = true →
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
  ¬ (h 1 2 3 = true ∧ h 11 13 14 = true) →
  ¬ (h 1 2 3 = true) →
  h 2 3 4 = true →
  ¬ (h 2 3 7 = true ∧ h 7 8 11 = true) →
  ¬ (h 2 3 7 = true) →
  h 6 9 10 = true →
  ¬ (h 11 13 14 = true) →
  cupCap6 h

theorem main :
    H1 → H2 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro p1 p2 g
  dsimp only
  intro hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7
  by_cases c0 : g 11 13 14 = true
  · exact p1 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 c0
  exact p2 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 c0

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1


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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,false)],[(2475,false)],[(291,false),(3038,false)],[(291,false)],[(564,true)],[(567,false),(1931,false)],[(567,false)],[(1690,true)],[(3038,true)]]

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
  (cond (Nat.blt j 16) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x100000033c100edb9404006d00dba9304006b00dba9104006900cba9504006700cba9304006500cba9104006300ba98504006100ba9830400b500d98700400b300b98700400b400ca9620400b200ca9600404402e6180100f0ae00a98600403c2b002a5d80100e00d8762040300321d88100a00b87640402002e1d88100600b8760040101f40261d90100000003c107a0098762040000005f0402ea55c1001e002a59581001d802a59501001d002a59481001bc0261d101001c002a59181001b802a591010019002d951410018802d95041001800259514101e0096543040700219514101a007654104006c00f743504006a00d743504006800c743504006600b743504006400a74350400620097435040060008743504078021d0c4101c00754370401801950dc10040065435040000004f0401950cc10040098724040000001f040261c8810000002fc100a9626040070008732504006e008732304006f00b432404006d00a432404006b009432004006906600743220400980019818c01d0c801001900190c901001880190c881001800190c80101e0054324040700150c88100d00d73130402c031cc54100900c73130401c021cc54100500873130401401d085c10082c01cc85410062401cc84c10040063213040000007f04018c84410000002bc10073203040000008f04010c8081 0x10fedb680401380edba680401360edb9680401fb0eda9680401f90eca9680401300edb86804012e0edb7680401680eda7680401660cba7680401720dc97680401700cb976804016e0ca976804016d0ed876804016b0ec87680401690dc87680401670db87680401650cb87680401630da87680401610ca876804013f1b80d9876804013d1b60c987680400c3f00083f401391b20a987680400ec0fedb580400ea0edba580400e80edb9580400e60edb6580401ab0fa96580401a90ea96580401a70da96580401a50ca96580401271a009876580400ba0fedb480400b80edba480400b60edb9480400b40edb648040085a80084dc00fb17409876480400ae0edb5480400ac0edb7380401710ea963804016f0ca96380400f116a098763804016b0a965380400ea09865380401670ca96280400e9162098762804007c0edb5280401610a9652804013f0a9642804013d0a963280400bc09863280401ad0cb43280401ab0ca43280401a90ba43280401a70b943280401a50a943280401a309843280401a10c6432804017f0b6432804017d0a6432804017b0b543280401790a54328040177095432804017508543280400ff0a9631804007e09863180400fb0a962180400f6098730804007809863080400f50a9620804016705432080400ee09871080402003b72dc100600edba40401003b6e581) (cond (Nat.blt j 3) 0x401752b0dba98190401732aecba9819040333fed7419040331edc741904032fed8741904032dcb874190401692a4ba983190402f317976543190401652a0ba98219040360fec721904033efdc721904033cedc721904033afd87219040338ed87219040336db87219040169f7652190402f8fe742190402f6fd7421904016ff76421904016de76421904016bd7642190402b713d765421904032bfe83219040329dc83219040327123ba83219040325328fe73219040323326fd73219040321324ed732190402ff322fc732190402fd320ec732190402fb2fedc732190402f92fcdb732190402f72facb732190402f52f8da732190402f32f6d9732190402f12f4f8732190402ef2f2e8732190402ed2f0d8732190402eb2eec8732190402e92ecb8732190402e72eaa8732190402e5db632190402e3ca632190402e1f8632190402bfc8632190402bd123f7632190402bb121e7632190402b90ffd7632190402b70fdc7632190402b50e5765321904023d0e3765430904023b0e176542090402b2fe732090402b0fc732090402aeb8732090400a71e2ba9810904026587431090400b57652109040264d7421090402a1d83210904027f2a2f73210904027d2a0e73210904027b27ed73210904027927cc73210904027727a87321090402750bb763210904013e0fedba804013c0fedb9804013a 0x100ee12a1ce618a81012a59650ca81010ad9521cac101181d0b706c1010f9d0b606c1011ed1f9ccb606c1011ca5cf206c1011cadcb206c1011c25cb206c1010d1d0b206c1011c51d1ccb206c1011bd8cb206c1011b58cb1c6c1011ad8cae06c1010a9d0aa06c1010a1d0a606c1011951a1cca606c10118d8ca606c100fc18e61c68100fb94e61c68100fb10e61c68100fa98a61c68100fa14a61c68100f990a61c68100f910d4ca61c68100d994a618681010c58ca1c6c1010bd0c9cca086c1010b4c871c2c1010b9ccb042c100ee18e61c28100ed90e61c28100ed18a61c28100ec8ca61c28100ec0c661c28100eb88661c28100ff4c861c2c100ff9cca0c2c100ff1cca042c100e8489d951c42c1008ed8c9c42c100df5518c828100ded51884281007a7fb726241007abfb2e6241007a3f72e62410079ffb6a624100797fb2a62410078ff72a624100787b72a6241006fcbebfaea6241006f4be3b2ea6241006ecbdb72ea6241006e4bd36ea61641006dcbcb6ea61241006d4bc2ea61524100cff6e99524100cf72e19524100cec787b1d95241006b4ba36ea60e4100cdc6f7dd950e4100cd46ef9d950e4100ccc6e75d950e4100cc46dedd950e410068cafb6ea60a4100684af32ea60a4100cac6c7dd950a4100ca46bf9d950a4100c9c6b75d950a41005e3f2e60641005df72a60641)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x1013c72f61da81013bf2b61da81013b6eb61da81013af2761da81013a6e761da810139aeb25da8101396eb21da810138ee721da8101386e321da81011d32bb6d68101382ea75d6c1012faea7216c100e852f2a62dd6c1012eaa6e19681011ab27b6d281011a29bb6d2810149597b292810148d97b212810148597b1d281012baea75d2c1013f6d975d2c1013ed9771d281013e4dfdd97292c10129aea7212c1013d6d97212c1013ccde5d97212c101282ea71d2c1013bed971d2c1013b69971d2c1013ae5971d2c1013a61971d2c10139d972dd281013959729d2810138d9725d28101386596e12c1012fcd95d96e12c100cc51b2a62dd2c1012ee996dd2c1012e6596dd2c1012dd96a5d281012e92d59661d2810139f1d360ec1012c595360ec1012bd9535cec1012b59531cec1012fdd32dce81012f5d321ce8100bed0daa62dcec100bdea16dcec1010caa52dcec101285952dcec1011fd952a0ec10129592a58e810128d52a58e8100fd152a18e81011dd95260ec1011e99661ce81011e129dd261ce81011d99261ce81011d15261ce81011b59521cec10128add360ac10138adcf60ac10119d95320ac1012f9cf218a810118d952e0ac101185952dcac1012ee96d0ca81012e596d0ca81010ed952a0ac10118552a58a8100ec952a18a81010d595260ac1010e15261ca8100ee952618a81 0x41cc32e596011ae5b5cec127552148adc043a4385ff13652cb94d73b052a41914850d4ad4150842013c9c89c032e50a010b5210804cb5d942a076539cec1012f50cd0c4035d4d410fc3341784ea3ee0a9532806e575cec13b45f52e4452cae975cec1580294c90152c2f41ba0a954080560cb954804a98fb01b32ffb6681ed871090763f9da8123b3750a53108053d95e73b054cd3bf2f65528100631010508432d08201ed861090429484201b4d952a048fc03fe0fcba48043f2e96010fcba6804ae42dd6a0e857b058d1d41a403b61d4136c5e1ba4d73b06e975d2c16244f81a81a6bad865a042a550a0133c0a4210804fccfad2ff61b9cec1015faebfb6681015f2ebfb2681015eaebf72681015e2ebb72681014a32bb6e681010e32e7fa2c1010dfaa7fa2c1010d55c2ea7fa2c1010bfb27f62c1010c3ae7f62c1010bb2e7f62c1010b7aa7f62c101097b67f22c1010a3ae7f22c10109faa7f22c101097aa7ee2c10108ea7fb628101086a7fb228100ffea7f2e28100ff32e7b62c100fef2a7b62c100fe54d2ea7b62c100fdd4caea7b22c100fd72a7ae2c100fcea7b72281012f8fc6a7b6e28100fbea7b2e28100fb54a2ea7722c10149aea761ec101492ea721ec1013ffb7e1da81013f773e1da81013ef6fe1da81013e773a1da81013df2ba1da81013d767a1da81013cf27a1da81) (cond (Nat.blt j 7) 0x7b721c24132c06237c5b8747b1e3f44e47d8a4dc81841b87a0a0fba5480697219281329531cac1642870b041f41842a5082010a80fdc948052c8ccb7239cec194c832a040bafe76a043aaebf71a814256b7179cec13a972592810fdc548055318c2810ba54080402c18018574b3397e0d843f728e014b05c4d0da9698b1b65a40fba648042e98ca010ea0e000ca63107b7250e41dc9e87b050bc1c48dcfe403259001dc6e73b043f7192010165cd4a712b36157dedc8439046c03f71da013a74a700dcb92057accd03f729a011b30fdca5804937e6b943a4322b26794601cb93b721c6411650fba6380402e995010b12b7279dac1a5c963a04043a2cc0fedcb8051ec3fc700dcba20402194d41a5c863a06eb2196810ba5328040edc8639077239dac153d42b012b8380fe13b198c6e800cf8c1e03fb5da015eb00c951bcdac9f51cd8d85bc412712b0f50cb653804465a973a04046c63316a32206f3f23701b45fd0cba65806e9b5d2c15661f62823d5b0d1fa074014bcdb46c4dfcfbd1a4c8d4fd1ad2ec7dc8cd5ed59ed7619281b5d964a0402190dc110252e2a82e47c04673765b9cec12dc00d9c6ac4439427389642871b041e9b24b80a52a013b4d946a403b61cc13763e646246062713e53429112c2f60634032e94a010cba5480402a5488100a9540047a88995b854324201c03fa1d41 0x43802d94c82b59dcf80a7d2892994d0b5301b43ea6260ab238310b0cf8fd168801950c412b5b54d73b0402950c4106400ba54604b07e13c152c12b86f878930dc9658069325ce81dc9f87b0404c18070b30b70b80ae52a0a566f3b80dca6580549c2b86acefc7207d43e54ac0372d8813e05fc0a122e0b65328048acacc3a84c084e70aaa5c873a0490a418d88d991c81df29b9cec124a30b340342b54882c42c82a46982a0ee82614ca01edc8539047b83c94881f599cec0ee97d81ec8986f0791298283723f9ec12ad33d46d0e412a7c372952014e012eca5e73b042e908201c95e73b043fb29201a4c932a0437255201dc9e73b0407334b46ef002902941ed3dc1c98f0e953d45e4ebd7ac1c07fc1c41ccfdc89436ee0a6532805cc400a20a30794f31773ad5e906e1fd06f3f54f507063a3a30712232c1b56ec1c819003b71dc14644680793ee3204b00096531041f0d1d7b6e9b1d2c10fba658041884ac48418f2575cec10644720b427643c00c9650041943f719601001e81ec1c53ac5bce957841987d419cfb53b41a18c8dec1a47ec3a64c73b044001e01e41bd3a45b41d4e8d6fc1901c01aee97212c10721a45e846e278015fc1d81dc1b53a41918b8ddc19939cf8cbd41c803294cc1a5c973a0551a146b2715ab0c039d8d413b84264ba0af016a5d5ab4e316707207306906a1a7))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x10f66e04290737625791201fd43366f0f427f66d5eb06600edc81051d0e99d9decdaa99d819885745204fc3f216323c2280eefec8109042a42e994a013419990b206c1942c81b0650f206c11a10ba6428045842a4580a13f001f19bda8deb04804843dd5cc3b9ae10841ad5d41b15c47d50ad99c3b09e41b43e09dd99578de7622f9558d42c03c4ef4f84e9c60ec965804f06600edc9704bec1e44f99ac7a6c932a04907f0ba6218046001dd5b10999896f83ec3f190f21f00f866a3849d9f9cf500ab458d03cc39c9c99803b0e88ee15c019c9d01a0bd18c1e9c2c803258cc10e3b5dc64a0466302f6666526431a041e81ec5dc4e043bf216430a065b20ca81671004c44cce884d0012464c832a044bcee804b972c0f20f30e95631e70ef0ea3fd6390be2695b541477e675661143f841ff2270744e90a20e306563f212c4bbd8ac2a58a6d72592810a5121fdc9639042944b113b70a801580fe98d96c83bc3c0d0e61e40ec63eb5c864a043e99c55842f1a98fbd90770e60ba2656330710ba6518045e85b05b8a72fb5c874a041f02f5f3a9632870b04dc92a98902bc150c4201672539cec10f73ac0feca580490f30632e5a5c931a054590c2810ba51080405a70e40e500dcb52054d10c0d89c8ed725d2810ba1b73ed6290b90ae23962773b4b747b0a9c94e83b06d772528101b0680bb0bf 0x4036e58412aaed9f76b04372e56010ed954806552dcec10030800ea5000e85e116c16d0b85bd2614776b31631382e50b95bf13a72446d2e71640664b93eb62f6613503ca8499481711680ef1ebd9ec76a04b1516ba06106352212b0bf4380f80b9dc9ec7b0418205b70b1008710305a43c0647258b206c1016e12d0f99e9c59c5a04fc9802a5d02015bb0b223b4716ad13d1322bf27b00ba65605dfcca9d321c2813b7edc810904021c404142d42f6e51226800bd5b21611621392366c03b21d412755b50ac46b6a713712c2b90ad4ad3bf2391650ba650804ae83fb1da0100edc73051c91f1880dd8cd0cd9966042816ab5a95ed771d2811773ac002d96ac4e84ec4c88bc4c518c2ac2b09e529cee5de9485dd0400a965004bc0bc88c80321d0c1002cd3f96a04dc4e04bc8b04b91802a02a49d96b028d1899f848cac02916a8495bbd0e0ab91b18b03804cc19864f60ee40cb99b0d4ee14cd85b45f83a02ac6d84b429439c4a0fa99c059445763fe0ba5218069720ca810054271cef400bc4fa00fec75053c4b213a568d19cca44c84cc4a989c0372d08112847e3b057e52a5260b42108049948a5eac2cc8b4c973a046b83bc3d88d0ff10881dad3658a81fec71090658b1c6c10029d5f04ac4b048c8804890d01f01f49a91e0ea869c2e950a0132954a973a0548888801281290ff57b) (cond (Nat.blt j 11) 0x1842c71b0449296e10a8126c002b0183b3b24ee1606e62ea7fd76066863e7347324ee1b5cec196c873a04e2ec41af12a5b864a04ab403219141864c73b0514944ab843c70b065b70ca810fc76d005b429019003fb1cc100fdc77056c15b96d8183b52c5263ae6705ba3b63bc3e66b87ef7246e06bcb64d73b048c53b4afc02550c413b806a3ee3ec2232342691614ba6205a40e1780321c4c1680372e08147fb721e41edcf76b04af8372196016bf258dd8b589dc8dc87b73dcec1c86f73b042a54860127c0ed9658041d65b71ce8195dc32a07fb71c241478001cd2cc8f618b1c6c146806ca4b862a041b2e1b1cec106c6f806e43495dc63a04006e46a6ac4ba6a838aa83b729201dc8f76b0501b40eba5480402e9510123c12ddc9f76b0693258a8112e0b743eec9f73b0529d7e400661934acdcbf76b04a1fa0ecb64804b34c01ab44b018c021d4d4100fedc7043f25721ce811a91270ec954806eb21d6814a00edcba804a4a3db8f76b0403b2e5011f00cb865807fb2e1e4195b873a0406a11205d3858955bcdacdede999cd1fc3b6996017a31e637066c3644ba00c7535057bd5ed5d58cca849fc9f403f72d410edc6580403b59501474fedc81907b73e1ec10e495dc73a069b71ca8154dc73a04298842010ed542805152f3ad1f50eda548069771ce81172badc75a059b292e58a81 0x6e7721a817f50a50a60a8153fc60777e3003e81f9ab028508018697365620e5061adeba9b71d2812429b213dcec100c8703053ecbed8861c2c10a07be072006f83d5bf41c9edd5bc6cc02194dc10628c18657a80b40720736223fa72e3320643f06e228b7b27e4063b58a09f456f233672679709f994c01d9977a065601fc1f800f3335725061c818a23f906189cbd4ec2f9cb4cc5dd44d1f652871b049bcac5dd81990f0195eb29b721281003c0187f3f65321a46e419cb14e1eb9f801d003b721411c806665dd4952b4ef33528b2a631df69361ce810eda4280400ec061ecfc94b8681b80183d7a00ac06a06b5fa72632a70fa1ae800000fc100dcb7205ca14d819dea1ee818e35fe7c9cca06efedc80904032e1c417d276e0dcba580548ccb6eb21d281971c80b050aa5c6817720dca428069321ce81006a9ba4385e062e97d4285f0605ef77f589a9e8d4ec5fc18703e76fb2ffb85d73b0402e194016f5064060c1dccf3bb6ad7613210656f124036e1c411c03b661410b9fed871907b63ddac10b67ad00db8610696e592810fa4508d22cc12f349e000b855dda96e1d281062c0980ef5bc4bd4182876b7a70775565e55eb061188c1cfc026190014f2060ac3df6e1c42417674794af94dc63a043b650a01002c818237663b86ec2f0b84d73b05ccc762325cdca2dcfedc7190610f1c6c1)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x164dc73a042ec3b590a01942b81b0590a606c10dcb948042c4fb40168065ea5cb202c1063b8fa4eb5cac36a5ca012b8badc74a056b44c1fce9b71ce81a4dc73a049d01dd5fc2801fc03ac13043643a438dcbf87b047df72be1ec11243320edca6804f850b58004f889c2ec18205b81fc7fc060b819370fe0bc0bd66c6720639418ed062bd191fc818ad7e077c7785aa37c1f60ae07f7cde95fdc853906972e12813d1415a8a062ec1a41ac6fdf8864a67f67f46945402e994811644255ab32d345cdfb43fad960150b8e9724ca81b6ec94a05ba83c80062b1eec984ad06d4b802a5086010edc94805b9d5a48eb723dcec10018e243977157f281d40321940112010aedbb9b91ee018b5dc6f73b0771bdd2c11a47e623a47a0018be43576936b76d57b1a9721d281fdc871907f721c241526091d9ec0aa58a88ac38404317695770edca580418791e27ac7e420032e98810eba658044c4fc8be9eebf7250e41531a5c942a054990c2810ba52080401f2a6b874a0439bf72e1e410048018af061c5ed03801f81fd8b9099ce8cf81c0ff1bb8186f73c5680eb7a207d7be063e58d018a75958971b4101d552a96745f85fe7a82bf7a4451a8032590c13610a57b900c864705cc0607206f071003f418ac42353f1b177f07a7bb63106290fbc0219494121ae1ab9e8828c1cc280cf9cb837b6466064 0x10a2a5d974a05df02a4036d91413028c19e8b43d81b04dd45e81876061eae5b5d2c1963d81b072d3606c1060841ba54ad06c106c007adfcd684036604c1732064a5ee1cb9f917b01c14e819ef6b006f4dbf819714f04ec52e652981b05ebc18a737ab92d81b072975d2c10760a9cb9d87b052d032e54a01a5cb94a042994820100b942504da819ae529431a0432e4ca0176ab93d81b054a4c42810003259501c95d74b04193800a8c6e9af9c8818f97a86fe7b45bc06052c065affb610e416ff7b77bb7737803fb70c16ec064fc3b7256010edc96804ea018e706395299290032a55c10648818377ef0ae36537eeafdc9a050da572dce81954c73b065721d2810fea658043f72ea0100cba5204187e061a90932d7612c15e595cb64a06572d8e8100cb950051dcb81090590ae06c156e00dc813054f72df606c1060a8182c964c73b0658f206c1060f90e2d0b606c114d887e654adc6c172c0a9520805498c4281013ee972d0a81cb4d73b04017c6b00648c3e41975061b0183a7dcd9c89b99b89b81af15f96d0c9418bb77c7a27a077a7763e4fed821905c8ffb6042415647684ea56600da81304036e04c15605c2b8186c5ba169fedca89042bddad0dc3b594e013c0372e8010dcba68043b2e9601061a51ce96e5d28173a13d00db97106a771d281078ed9f87b041821060a65371ce81) (cond (Nat.blt j 15) 0x1063d95a1ab14c325360ec12ac22e3a313c2a76b32a812a064cc18ff67b2e02ef0ea0fa00dc971057e0abc3d29935cec1063e6dbb652815650f606c1b5c942a04ad0fa4023d7617a5060fddc4180185e8418370688dd9c40e4675069c8192d0a54208055e2952e0ec13af061b52d4023a06188c8c2fc2b1df828c1c58998912131112c9008186c4b447e3ae53e00c881861239070066d03c032990a017a0065dc182677c060c98e82f96a14e9ff83294ca016235ed5a9068f3fb60c6417767f046e9760ec10e5db9f87b05fe03994d2992dcec10ca652804032994012018e70695bfecfdbaa04fbcee03fb19601a5b942a071bb65281942d81b040065e8186937f0eca65805290ff8183c4a814ebc1940060c4bc81817d56fddc418290b20ae07b76d0704a572d060ac19ba73d32e1320ec107b14eec029509010a9a5b973a0429018418c2f0036e51411207eb4b74ff27400890182c2ed06b7684a05b806800ca951041d9c9c32550a010c953280585eb5ed5b7769060842a9d8419607ef7f300dba7107b6be1ec10a407147506085ccc0321cc4100cb83305edc3b694a013bb00a9526042a48420140187c2ec1c032d9581060bc32d50a01109b85e06062da552e0ec154b973a04182a451d0dec07fd1f573d7f507e061dd94ae06c1060a8b5be5a873846a73473a6bc062c839cbfa972d9281 0x418e56f12a00ca064ac4b83c8fc88fd2fd1eeebb5da810c7b9ee0611ba0b99aa19f8192e0601403702a7212068d96b41929067d84b03c0f9c680fc12f51e51b07b3fb61c2411ec7b6a5d863a05a94192bc96d73b0426e42e267a7002a3060d4182f6b7ed8f73b04aea9760ca810018ea2a03692c1a2f5a6067bc18bc6e826b23f7201253ba00dc871069b61ce810dce9bc9480985b3af3e732066ca5d873a0419395bd2740018e63651c1a2b5a2062d92e8036e1cc1067a88e84803b4fbf2f61d6814f40cb53280418abb5d873a0478818e6064d952e1ce81009d83ec2fc1a79060c1f81ef9ef1ee99e0187a066d41876061d018707600fc06190c00db82304037208c15e638ff50f81a6d5fa5f45e85ec0678418aa24398fa13a93b81f03f2d9601062dc40fa2786ad4270cb540806552e0ac1062953bcfd9c9c2b18f41f00061e139818ae066f41a3a0a763ca4b973a042a8fd13b418a346326e0664234e76af223b62d81b06932d8a81009b0182618aa81a347b6061c1ec0186666e0f200da82304fd17adcd57c41a647ab7b1069b9bac3c0e942d1c9dafd3b52c58dc3f72d2013aa1632af2a943c37725399a91aa83f2d3258a8126e1f30f0962d81b040267069b1eac186149e9deb418216e70ec3a177b067b9dac2b938cb065a9c8daed4c53a52b40372a4416326300fdcb68043f72d601)))) (cond (Nat.blt j 24) (cond (Nat.blt j 20) (cond (Nat.blt j 18) (cond (Nat.blt j 17) 0x15f7064ad4b419730698819a5dc8431907721086413652634ae01fc11af2e35dac126500bb05c44d41dc1a7b5f2064994a01a3b066d81820069cc19ed76073e5b60a9065fae531cec1581ae4066ec19a90669ce36d351d0c1e454eeae9b1cec100fecb40419a3633065b4d99f9fb27ddac1196007310105c8c298c4201065b37258c641cb9631905a2407e56bd4600eb9428043b250a013612939c761fbc02e02c1ab9091a4197c7f40699d6a8197216573407d06106b069bd79819621294f64b24a52257f06b46ba1828c196046b7b833622662a437065910f402bf7f306998a065f6e971d2c1065e96a0197016373207b066fdf069069b57901a2d063e9c98aa4187a061d0187006592e5b1cec10eb9658045c94d73b058338625065d6e9b252c11b34f05596e46ee331a6d832a04cac02b81214aa383fae960100ad84edca81b5fa81a3d5a00ff061069956f018f04f2063c9bf81a2373e73a62462243946a47f2ad6f07ba414e0438ff83061c8186c064fb21b5cec100df4ad1ce04e5fa1788e9df62272806b73c068ed5f98810dc1a635ba068851a11f5ee1bb83f418ee4f0063c1bf0aace536dc8710904b3fb00dc861047e13a2e971cec1464461066cae571cec10eb9548051e4bb51b81a796a7ba4c73b06d3254a810feba4807aff726814b137cc8fd76a05ee003722a9501a385af 0x41b3f061c15d9487fb4c4241138a6cb74a07b2ff5ec13e556da5c842a07213b4ec100cf17736068b839c1aeb66206aac1c52c1a9819f623b1e11ae065e819be06ab419f0346b57c06067b9cc0ec93edae04bf72e50e414e0129b2e128113156e52e1a2b96d84b0403381bd06d1aa0e306b9d8f819760cc801868146f1380752c1bb3be00cdc19f10e206b998f41aa6206a17ac1a2906c4ab2361bc1a9065d419b906a901aa8067ac680ccb8ed7b0772e1c24106195fcffb5c4241ca9d74b06d0b5c6c12291b44f172a3a81b2431870b046c800bb06afd8d81a7f0654a4067a88bc196a065b94e94a003ee1cc100fe8770418281419e0ca9e74b06a72e128100feca404bcc032a0ab0b506ae58c0196452c00fd8750418371ae1767230678c1967066ac1a781726fd06f37f4e80fc27d2244b1fd84219047fd3f329b612c10fe00c99c8019f80b106ad58b01a756d1e99c019e0225066f86ac5e019605640a700db87704183d0669c1a76066e45b83b2dce010fecba80558c03b2e90123bdcb71090772e10e410f7409ec8fd7b04182d7fbca6d74b072db5d2c11f40ecb658059e994adc6c117f4baa6ecb4a06a7b2d2811f416a066adf1660019220a3662066c81aa75fe064c81a6717d00ec985043b210a01a6ec84a06a7b212813631653f64f6161fd842090725b612c100bc45d84e81f01aa0) (cond (Nat.blt j 19) 0x16a706bb818a556a6ed068fc1a712260b61f3122066fcb996d4538bac7d08bd09d6cfb2ff62c1525fd87109065ae1ce817ba06890037d066a84a01b2c6a3066ec3f8b896c4906dc01aea06285599ba41a3b069b419b75bb06bb81a310699c888032e6141065f9487f6e1c6412e70b57b73ff068859006431306572e128123edb96319043f7256013fd0b3ecfdb9a04f94037512006c919ec1ae2061e54f9b841ae40aa4e91fa1e70f6066bd6cc19b306b981a29068fc19f96bf068bc9d03dcb871904ae4b816a02b85acfe1b480067dc20fe6bd068b4d06da819f97633c00fd06c859e01ae10a74e66bc068b09c41a2a1f71e4067d01928064801d8278511e981dc700dc43f01b2006b881a25677066ad6bc19272e10f2066bc1ae00cb84280571059c3ad690036f1f40a41e10fa6b90689c18fd07306bf99d41abc067c418fb2f8064941abe4e3068a49b81ae00688dbcb8d73b05e890861c2c165b832a0656e0ca8106684197f17d4f057dcb9d74b046c819fab6d842a05dcc32d886013bf00d9c3c81af666d06ad81f12ec19a15a50e8063061fc1af0066941ab8067ec6e87d419794bcba6d84b0418621ae57a13d3ec1c800d943c1abc19ff06bd19ac1ab2061a54b9ac4197f5a30e6061061f41aee065f419a30679c1ab406ad819f906028036e10c1db8431904acf6e1086411aa3e63b8 0x5cc5cbc5b46067e4ea96b01c1f8cd8ceac73a02004c019084810f6234069fc73390086425040189903d08c45a81b6e6e5067e57f45802ec18f706cb1be5cb5cac5a552e18e813a55a706b0a97be0e354b632a072db5cec1003c08b8c26022d16606da81bb4069e5590c94b9829ca8003ba2c8fc3bc8b088c5941b696e0067d17d97e01b27065c018ea063a158c1bb3061b9ca1c985915b9fd1fe8c99ec01aa8183b8294032e1cc154b862a042d82eb721882410ec865804047e065ac5801b646bb06c88653e06eb9c855a5fd5c8c19f3136063955e97a418690638c2b55fc19ef5f30b1063b559419ed5f537cdb862190420765b0222376017851e323b5da81a4c862a04013b06cfdad819ea5ee067a01afd06c841a64062d15e5bf01a6e7018b2414b4a5e018036e1941db642190432731bc2fecbfd76a0418bb0019b93ac13706cedac819ea6018aa067997a8c5291832e1920100db86304bc16f8dbde90f53406be42fd3f8506bf41a3c22f1f6430502062e03c14c83a95004d01b386af0678c35e925e8c1af80be4fd54406bf01a3b5e712a0a5063842841ad696532dce810e800e9c2f04c81b366ad06bd93ed3ba64219041af919e8002a508810cba428054841a36062881af1062a15b5bc01a622291f6067882dc7dc8c819b6bad864a04ba56dd6d50a54b4dae52e1ce8100e844b01b30)) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x11c1bf85a8ba62109041bbf781bf1768066e81aa406a981abc17f6325f2179fed86390568cca0182f36500a9212041a2e0cba21806eb618a81001ba86ff068ddd952a95f072035ed00fe037c1a468c1ba76fe068c98d81a3606f36e06506a8019b4065b1684cf9df18b03b295201012fc1a6c1a106e941b6706aa9bf01a3063474d98035d8d4106627a12a26706d89694906cc819c4a4dac18eb6352ba06aec1a7d06ec41ab30709019b1065a419617614a60625bf098210804ee56a002e5508100db955059e8182c0fb2fddac107c2673b300fc01a2a62e068a1e4b50bda4cb82a06e0b5c6c100fb54789c84888fc5e01b7c6f30689d8ac5b83a4192506ce870eb0dc9dcedce45dd1f903c90688ced16856d81e846757ed0609d644be12c82e925b7b62d71b0468003eb12023e17606de81b3c069fdbc41a2562933b06dc1c27023d069b41be406aa4a5743352b006acc197decb8709041f5ff9fd81fc5068815bccc97f1cd05a41aa2b6d832a043b432d88201003f08e85c81b7606ce01a7b6ed06885894e33706db1826c239069a4506abc306f801aa55703312ac3af07a0b37fb07c96b832a043accb83a9cc01a7e00c26a0fa23717006dd1bac1b3273373116f3ac5795ae0780b10609552e0ca817f8005b81b7206cd01a776e9067f5884a333509a03e08d45902fc18fb06cc0306ed826fd 0x401ea481afb7ad2e41742b106fb9d941a7967d06b841bac067ec19eb06b9cfa0ed403618d41425067b83c43d005261e8401af97a906fb1d8c1baa5ed069ec0372a54152d3fe06eac5c56c01bb51c1baf5bf18199ea8a0ad2e12ae13a0ecb548058df2d75cec1a4b532a0588c19f5067ac1ae1d86f73b04052043716c1e206f99cf41ba65ab281bb000ba643041ba906bc9e896e56dde9029c2d5086010639419b52ba2a71b6069c4187d06e897941a7300edca0059a18a0de4de97941830cad865a057ed7a003295101069db2e75cec10ca42080692e4ca81010b81fc58c6bc6e41bbd73406df41a6a061d8fe41a6866c069b0acc9dc1d41bb364c943f160709d6dc01508481066fc32948601281af41998069c6ac183806180036e0cc117321a620a0696e0ca813c1a3bbad832a040069f509c6c81bb672d2ac0699522730b106e07806eb09c0bf83d4f070816c019e306ab46911d819b906b95313c279069859941b761fe4ad12a06b85dc48cb9d76b042a56b0fb02c4fbb6e3dcec11432e0ca01060e004231ae06ec9ca4aa01a61389bc2b41a81d01ba826c2fa0f12c1bfc5ac066fc1aa91a047206b84bb81a3d66106306fd9db4c152a440a65a9069a42ba52e18a81fdb870904cb001351ab06ebdc99694da018642ae00ffc6a81bae72506db84d15cc1c0198a068f41ba42a42682f60ed) (cond (Nat.blt j 23) 0x5dfc1be606cd5f958b418b90669c19a97e72e206acdad523b8429a4b873a07721886411620e2175179011d94fc8841c2577c06f8c1a41b327e262a062c1f901bef06af839c1881926064a81ab06b46262fb2bf060510a8e2d8ad0fc196c070c856198028c18b607180343d3ec0e306bf829c19e20a6a4cb63a04053d4741ff0708dde81be106706cc1f818a096290d6062d18918941aba43d3018ae0e506f8c6a57a01bed7c1be733f060064a0be4b986a04fc1cc58618b5c6c1014ed1c87f41c2177806ab1ac01bbf06506cb9ef989818ac6221d89d0ecef988c1ab800b953304bd8ae8f4250e206f806997941bea701be433c7bf06ae41abf2e31f23b80ed865806d7618e814366341ea061bc4884f252d8ca8194b832a042c818a1637062b4884288046c10684bc4ad4a420147ddf06ca1ee82f58063f01aba2be1ed06feddc81aee719f8ec479cec8186819e636067f819f8062807ac32d48601b5d832a04046953217e2ee2b21cff4032e90811f36c1b247b47b60b92ba06fdddb81bb55f81663b2f6196813802e54c41383b2e4e0162f00dcb95041a20067d94d41aec4263598001780c3b2e920118046152a1ec501afd7ad06fc1d9c1bae5f1069fc65324230b23418f106ec05d96d41bba301bb45e42c1adebcf3a7069ed9fd9cd7d97c90a8362b070af2935cec15254280eb427425 0x11b8001b3d0087621041ca2069e8182a061a01bae667063e818b822c001ae90635a606ff81aab067d46e81b691c806fa8942006684494e29f8d3acf2c1c2a06bec1af76f51ea303b29020166c304e050eb865804499946b06bfc8c1bf7fae1c641eb8fd7b0588c18b30679ce948956a81b6147b069d41863662001b225a1781ae44b8065f1ef81af200cba8104032a11c10fe4e41e306fdc1aa4067b86cc02ea1dc100cba710403b29d410eca428044b81c216ea3ab06bc0032a51c106ef8032e5c4100ec975053f819f777100b753505cf15b01a7a3bb7fc06df8906cd0506ebc032e90c106bc4889bbeeb71da8143006788de07c08a47c419baeb9fd7b0404019f27f806da019a0060e803259141065b5ebccdcfc6e7b1da8106e810c8237446c225135068f818a263100d4b80d0c800629818e23f20129419ed7f306dd4197b060d41a3d062ad8b89061fee1f706c10094a30ee3fc37f21886410edc84805b8da952c81ae506acd0ae92e18e813f8067c80295008106c9418bd42a0688c18a5ed8fc7b07fb7042413a18b706c1011ed590c80b908981c2a7a106fa01ab906ad5adc7f06c0bb43b01b819c1b37064bdfa5f9d8bc6068c419ab066a439d99418bb6601731af6af0d5803f1a06106342bb5c873a04417c0e5011e43a84068bd98c1c6306c065064b4bf86b8bac3946b48901c28))) (cond (Nat.blt j 28) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x10bd0a7a4b632a041a617734e152e4edb6dc73a0418bc002853ec1ba106cdc19634e67bd52b06ce419652f2066dddf418e73f462c731a6d973a069b21ce81678068e5dc4ead2b528d4a93a529018b9001af4730163068f8fc42845ec1b3c26d23d73a7726f62641f006898006c8d7801b6107d7b9527070e01ae5068bc1a9e94e06cd41961716d4182d41b06e8c184188d081af372f075068f4fc0281dc41b3b016fc1b6007c069a9ee14981c3706b901a2e0697a4341b34065801956d0182c3cbb5a06e8925244c24aa76e068e99d41fdcb02d4fbdde005be06cfc1ed3d51ec02e1948106ca81a6006ac01c3506b881a2c0677a22c1b30064f1e91a910a8193676242c5254e406ba16a003721dc1062cc18ab00cb8130418ae4f8062d139060dcba48041ca90ae06c14ea069819e5db93afb67e1ac1073a01b234ed954b63b0405b606d9d8d5ccd8da97718e814e3294c59d41bbc3a5001b3506da56d13ac1c41a3f06a9c1c2c06ae41a2379de40261940106ca0032a51417ab4f9064cd81655a77ff00a865004afd877867806d88b061d11e00218c941072942981b2b95b863a05ca05ec8f76b053cc03b21dc1060e98b1d99ca98b4ef58adbe83b998c182654a972a05cec1bb366c47706494fed3d01ab737c001aec06c99c907b01abe6fa00edc830403721cc12353ac092888c96c5af819ee 0x100b6535041bac06ea81876a9ec64a06a72d968106680b6e60a57ae1b2069e81a284ff6eb0628818be07099afc1972064c06e0006dfd7f82ec1b3f53506f841c7606c8c1a6d0a87e35f3072f88c81e57462341d2a06bc40194c881064d0b06cc860a80bd233541a78069d028c1e41834a4b730a041c7e32a6e37ab4e7065d51ad59148c1b27973c80b04032604c1063c4180b8c18ff523063dc188f8692e58e816b93e27ae074a54b81b64063017e02d54bc1b2d00ec87005fc14f83b41b72070c419ea7b0774070ac1978063e992a5ce8167f065d43b2992010eba648059add859d1aa9e8d2fc196d46353c4fb06bfc18eb0639d48d4881a55c1ad01bfb3e4001a700b3061e01b6e06fe9db01966278001b3506ccd7c802ea1cc106ed01c81cc1bae108c803b2a14106c8dcfdefc1af1069b440770b065a873a046a4186c06da89ecffd5d49adda1e81c901987f8fc81a342a3002ad7b9f9d4d54cc1881b23143901c280678419b376b065bc18f10747bb072c83994ca01060a0a2fb071fc18aa061a80329914106af4029908816ab3b90029d4841bad0750aa2200ecba68041aba069901bc182010bddde12d14c53c018e03c18ba15106cd9aa4187a001b695e80a54ff0637e152f06eac1c6006bb41a370727ad5bd060d5660c06cf41b35224065a41b8906e9c1ba523fb218e4152c6d2904) (cond (Nat.blt j 27) 0x55ccef559801277fb7e536d5ee6f300ba650041d11e41c38067c2dbb1d2814660199c4915f82594ca0166807a06532080418a2061f01836074ac1b600748c1ae0066d1ef8193c06dd908cfd80664121072f01b6906acc1d24501daa076a01c3f1402594d010c6532804187f061b402e1d0c1481c0006e8c3f50076901da6060e569c3843881cb806d94c06aec18bd06ed419e10eca418042ec3071a969cd0a40bf7b84fc0a306ee81ba84ef06eb292d8c6814ed07a0f706cb419b5001ba00fa241ab8062e81ce3341da3070e01c3a0768418360be0bf072d41b6206ab03b71da0100edc76043c81aa87377a846b1b2e3b1ec11b90ba57f0b71bcb8ec73a0403218d412bb069dc1b25a6b832a0558c0073d9077f26a065003c85075ec1c30075e4182e57c072b41b3a06a901cf506ce0bc835200819b6101c7106ab0f001b350688cc064dc056a06a881cf34a0070f92841880066cc1c6e06e9c1b6106cfc186b7ad06cbcce8cd800ee060a8d578072a41b3606a801cf1501c3c00ecb75054bc7a019abcbec76a07fb2e0241fecb819053e018380cb7308041b39973b80b048181be8141aa606a883066b01b3a7a606ef8cce58ae06c132e06c9c07b806cab2a761ec13366b10018a41e16e3001b6a0e36267ff00ec764041ce5060c03b194e0100b9813055a81d2f06bd81920064a1932dce81 0x429504201a4cb73a041bf607ab64d83b055f018355a3068857c13dd6bc1bb30af065fc19775b35b10e43710ed5408043891b819f8066b11c2dc7202c10ae5bb954b71b04183a06fc00070996ec5841b21073f01ba906bcd0074a9bec183d06bec1823061d403b5958100c75450403b1d50106e90cf8a06fd01a2006ea01af40758d68c1bf2075841abc0ec5428056b4437d1c1ca7076b01c71067bd34bf06cfd0a03a98ca015a70668819a0a6c973a051d049d0898901831016d04e81afa073bd7901bb006eb81db937f071c8de41b32063b818be54cb73a04010c800106c067a8add7e81828065c90916981aa057c019e84dd6c41cf206dfc1ae9181beba9ec74a041c6206bd81ceb5e006eb01af006df0cd802e1cd8106ea47375201c7f0679c1b374365f7065ed0e01965065bcea90fd1854e65935cec1070c93d909c1832060b01d2506fd81bf47fa4642392ee4fc22746106857f2b30edcb98041823019d44c96b01d353c18e00749c18ae063c018f206dc81da5071f01c6a06d981af206bc01aec0679019e27350739c1baa06e99fd01b34433fed8309051896ec1c01977425065843b190a0143f062065a81968a5ec74a043a94ca01201bba06db0bace8c18a837f0c1c6207043c0625790ecb968055acf8805a612c0729419ee571a6ec74a0430ea652805cb019320168d2ae9b2e5281)) (cond (Nat.blt j 30) (cond (Nat.blt j 29) 0x106cc81da306d0749c1b3a06d801d697ac06a80196a065a06b5ec1f941b7c06c81bf837e6068f01de653b75ac58a82d85b899d6f86996c47ed6b03b2e520137036c36d7f93712f36ec06ca401a00fec738041c7b075981bb506ebc1bab06e941ca13651e25a21bc2647f506ea723b1ce815ba95c832a0406bf17c5f6074dc1be406cb81ac1d637a6075fc1e418f4072a81be237c06fc10f8d076965761ce8165b873a056f41c2a070a2db61d281061c5de050fec748041a365af061a031335315b307282eb61d28152c0708d6d54ec1a33072bdae0193d017c01d7f060c81c34070885e54e81dba072b8193e064f15d9ee57b81af47f47ba06eb01ba2071e15e005ef075f81d7600c8740040321d08106bfc037210c100fc87504182d7ef06ff57a54d41937072a405ea06f901def06cc0ed41d2506fa02075c418f2066a81e16e806b216f5e906cbc1be706e8c1d2a06edc1b21781c25068c41d38101bfb73206a8c1863060b419b54e2baec74a041c7667d13a63706191ee97e56e019a8066912997813f16fe90b206c112577001abc5b01bf05e606c98182e06280d06ec81be0067a11b0dc81b2c06f901deb3b106e801d2706ed01afe6c1d35070881a2e06ed81b22075c40329d1011333bc074c9dd5c94183f0619c1c292c190842017ae76d0042102041db6076b41dbca54b82b04193a 0x5f8c1a69069bc031c40c11b31b2001cb51317f75b506efc01b2078dc2c9706dc01d6d06fe81b640a1071a81d7b13a63d45fc41862525401e25073a81ce82c1d74070f8dd81c6011ed401c840c106f9c1be106ef41cb3072c41db07b17a07b037007394183d060a419754b92ad1f4069fc18ad0ed86480476a73a71ef3735214ff4f4006bc2bd413739fb8183f20dcc1d6a06fdc1b6107e075e02a8d073941ce7073e54881c6306cfc1db007a072ed163a06db41cf3076e01db20ac4fb10aa29ae1ce81527073881972092d8aa41a6c0eb7b2072b81a2206990aa801ad072ac1d28069ec18a90629c41796a43653753610698cd881cad36436336c370006b01c330ac444d01b3c076b41d6706fd01b3e07b075d450a706da98dca073913e0b7eb060f0dc01d6e073881cf64ff071801dc1cb8073c01bf2074cc2d871774b40ecb958045dc1a7933c6f433b0edcb58041cbe065b81ca836257016b33e0698003ae614133e072a4da0d8001a80a8344c01b38076a46073801e81dfb0758c1bf006ce81dc1c3c073072d01dab064801cb6b84c73b058c81b65065a41db00728c1d7056b3644b000cb875057905c5480ab4bb05c819f466f08ccc1ca4065a81cba67607c0d1c55d0182246d2f932f01ea07cc1bb5068cc3a9486012b11f601b9868c812b00edc7105f841832074f41bea06cd01c41c36) (cond (Nat.blt j 31) 0x1002071c8ba800769dcb41cba1ea1c1d7706b8818ea101db1071f9fd018a20c1deb3d7d42d451bd074a81cec073d99d41e7306ef018a0cb8621904ddc2dced0de4ed4e886940076959885075fc18c1b7c072c96941ae00098652041c7b061fc1e6206ddc5bee371da81061f01bba101ce8b86dc3b0401e463e075fc1c2a070b01b760779c193c073c83902cc1dad076ac1ce0071e01a41ba2077b53070f018a0061e81c7066f2c1b620609c19aa074b81cfc5a85b67b71b9073908078fc1bf606dc01a64fedc319041cc780786e1370ec10619019ee1b94ad074b9ee41ce0066981cf6a6ed74a069bb61281327843d71b0610b706c16ae5ac7f7018dc1cad076981c73069fd8881dbe00c7635057854f97801cf0074c019a0b9dc76a055f40071f9bf58d06e81d75070881b6c0a9071b81870665061d81c66071e01b780768c1c70069f17fc1da17e41a706389bc81c20181dbb00ec734058954ec1901ced065f43560066841d23073c46b95ec1cb9b96ec3b056f41d2a5bc01be86dd8c41d7206ffc1b690a6076801c6d069e57f01c6b061b59881db8539073ac1d7e7e1623062061cc1c63071d41bfd13e5b70719d6ac4d96a41cef065f5f958bc1a6b074ac183557db9dc73a044068b01bec2227fa018bc1b73075c01bfd06d9c2901d7c078b81be706d85fe5ee06c96fc1e28065f4197b1e0 0x10040c1a83ae0ca0100307524b8400c606be00081c7500214186b0025c6060f80101c01ecd9800c1bc1e8afc0101a41a6e00425c3680040793320030786a2003241b01860002241a58bc0081be60020653af0025418b200206c7240036de96cb73a0400c1d38002074e4006b06006d0709036753360cb8638041aaf0019d9781a41c6a0c2067e81a36075f8183706ba81aa85fa01238c79b66f3ff062a4ce0183e3a506eec018d2da20fb0fac18a83373a4060d01bba002074bc00818c19f40020758c00c848da400d138c8000dc47d003074dc01d8062f80248a560f40082280b1008078a8021a00eb97504019900eb87504018d0d3a80142066ac0181bb20081ff00ecb77040187f44c4019106db0015000db8750400ce3f90053c18b2004062bc015ce418200062dfd00141ca8004072ac00c1db9002076e80081970002077e000c1bb0003070f400c1c68)))))

theorem ok : empty (outer blk 32 700 33 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_case1Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 32 700 33 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v567 : CC8.value h 567 = h 2 3 7 := CC8.value_turn h 2 3 7
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1690 : CC8.value h 1690 = h 6 9 10 := CC8.value_turn h 6 9 10
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1931 : CC8.value h 1931 = h 7 8 11 := CC8.value_turn h 7 8 11
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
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
        exists_eq_left, v291, v3038]
      cases h 1 2 3 <;> cases h 11 13 14 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 2 3 4 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v567, v1931]
      cases h 2 3 7 <;> cases h 7 8 11 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v567]
      cases h 2 3 7 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1690]
      cases h 6 9 10 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 13 14 <;> decide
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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,false)],[(2475,false)],[(291,false),(3038,false)],[(291,false)],[(564,true)],[(567,false),(1931,false)],[(567,false)],[(1690,true)],[(3038,false)]]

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
  (cond (Nat.blt j 17) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x4007d00edb7704007b00edb7504007900edb6704007700edb630400b100da9600405402e618010130ad00a98600404c2ac02a5d801003ac0361d901003a40361d8810039c0321d901003940321d8810038c02e1d9010038402e1d881002fc02e1d801002f41e00261d901002ec1d80261d88100000017c100ba95704007400a965604007200a965404007000a965204006b0098746040069009874404006a00a964604006800a964404006b009654504006900965410400670086545040065007654104000000cf0403b6cd4101b00a963204006c00e743504006a00d743504006800c743504006600b743504006400a7435040062009743504006000874350407801d50dc100e00654370403001950d4100000007c1009872404000000bf0402a589810150087425040000004f04019509c1001e4039cc8c1001dc021cc8c1001d4021cc84101300a4324040440250c80100f0084320040341b401d0c88100206400a06a0074320040200190c8810060064320040100150c90100000023c10054322040000000f04021d858101900e73130405c031cc4c101500c73110404c02dcc54101100b73130403c02dcc44100d00873150402c021cc44100b008721504024021c844100700742170402c02cc84c10091001cc854100700000af0401cc84c10040063211040000007f0400c840c1 0x4027226db73210904027026b873210904026e07e76321090401e80fda9680401e60dca96804013a0dca7680401380dba7680401680db97680401660cb97680401640ca97680401fc0fe87680401fa0fd87680401f80ed87680401f60dc87680401f40eb87680401f20db87680401f00cb87680401ee1a90d987680401ec1a70c98768040083b801e91a40a987680401a50fa96580401a30ea96580401a10da965804017f0ca96580401bf17a098765804017b0ca9648040105bc00c6b401d505c1002137006dc5c8261d9201005cc3ea58e01005c436a58e01005bc32a58e01006bc5a8261d8e01005ac2a594e01005a42a594a010059c2a590a01003ac26190a010058c2a58ca010039c2618ca01005f83710ca01005f03690ca01005e83290ca01005e02e50ca01005d82a50ca01005d02e10ca01005c82610ca01005c03590ca01005b83190ca01005b02d90ca01005a82990ca01005a03150ca01005982950ca01005902550ca010048c2a594601001d42a190601003fc2a58c601003f42a588601003ec2a594201003d8261cc201003dc2a588201004d0310c8201004c8290c8201004c0150c8201003b0261c4201002c403fb6d41002bc03b72d01002b403b72c41002ac03b6e5c1002a403b6e541001b8032ea4410029403b6e1c10028c03b6e1410028403b6e0c10019802ea60c1) (cond (Nat.blt j 3) 0x100ddbb21c864100dd3721c864100dcbae1c864100dc36e1c8641005d39d948641005cb1d94864100c8bf9d0864100c83add0864100bfb2dd0864100bf3a1d08641005c39d90864100b9c599d950864100d93fa0c864100d8b720c864100d83ae0c864100cf8ce7f9cc864100cf0cdfb5cc864100ce8cd7f1cc864100ce0ccfb1cc864100cd8cc771cc864100cd0cbfedcc864100cc8cb7adcc864100cc0caf6dcc864100cb8ca72dcc864100cb0c9ee9cc864100ca8c96e5cc864100ca0c8fe1cc864100c98c87a1cc864100c90bff61cc864100c88bf721cc864100c80beee1cc864100bfb718c864100bf3ad8c864100beb2d8c864100be3218c864100bdae18c864100bd0493dd8c864100bc848b9d8c864100bc04835d8c864100bb83fadd8c864100bb03b1d94c8641008abfb6e0241002efb7260241002ec89bb6e60241002e87af2ea602410088bfb6dc24100883b6e1c241008fc2fb9d950241008f42f1d950c241008ec2e9d950824100acff9cc824100ac7f1cc8241003931d8c8241002c9d94c8241007c3fb6c4241007bbb6e04241002886ceea604241007abb6dc4241008a42a1d9504241009fbadcc4241008ce1d0c424100289d9484241008cb9d084241009fb2cc84241009f2e0c84241009e89d7dcc84241009e09cf9cc84241009d89c75cc84241009d09bf1cc84241 0x52b52a1ccae06c1012ad8cae06c1012a60cadc6c10129d8cadc6c10108592a58681010d5d0a606c1012851f1cca606c1011fd8ca606c100fd98e61c68100fd14e61c68100fc90e61c68100fc18a61c68100fb94a61c68100fb10a61c68100fa91c4ca61c681011bd8ca1c6c1011b51a1cca086c1011acc86dc2c101191ccac42c101189cca602c100ef98e61c28100ef10e61c28100ee98a61c28100ee0ca61c28100ed8c661c28100ed08661c28100ee99521c2c1010c9cca1c2c1010d4c861c2c1010b9cca042c100ec88c5951c82c100ec08bd951c42c1008f58c9c42c100eb151884281007f3fb726241007f0d9ffb6e6241007ebfb2e6241007e3f72e6241007dbb72e6241007d7fb6a6241007cff72a6241007c7b72a62410023650020ed0021b2007b0bf4cdbb6ea6241007a8bef72ea624100ccbfb6e1e4100dc47c3f9d9524100cbbfb6d8e4100cb3fb6d0e4100cabb6e50e4100ca3b6e10e4100d9c79bdd950e4100d947939d950e4100d8c78b1d950e4100d84782dd950e4100cff71950a4100cf46f39d950a4100bebfb6e0641006b4be3b6e60641006b372a6064100bd3fb6dc64100bcbb6e1c64100698adeea61064100cffb61d064100cf76e1d064100babfb6cc64100ca46a1d950c64100b9bfb6c864100b93b6e08641005e0aa6ea60864100debb71c864100de3b61c8641)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x40521db8e74b0404ffdb6e74b0403b3a98d74b04053cc65d74b0401e4c5dba4a04053865db94a04053665db74a0405343b3765c84b0404b8ba9c74b040530a65c74b04052e65cb74a0401b352c65ca74a0404b0a95b84b040528a65b84b040526965b84b0405243a3765b84b0403774a8a98b74b040520a65b74b0404fe965b74b0404fc65b974a0404a0a9b874a0404f865a974a0404f665a874a0404ec4f4659874a0404b1edbf73b0404afdb4e83b0404fcc74e83b0404fab74e83b0404a9db9e73b0404a7db8e73b0404a5db6e73b0404a3db5e73b0404f0c74e73b0404eeb74e73b04033d765cb3b0404bc654c83b0404ba654c73b0404b8654b83b04032b43ca98b73b04043aa94b73b0404b2654b73b040436a9b873a0401364ae654a73b0404a764a963a0404a554a963a0404a8654983b04047e649873a04047c549873a040423549863a0404a0654873b0404f873e842a04047c654cb2b0402efa98c72b040478654b82b0403fca9b832a0404aea5b432a0404ac65b432a0404aa65a432a04046e654982b040464649872a040462549872a040460639872a0404a0659432a040464654872b0404e132ec71a0404bf4ba732dc1b0404bd4b8732db1b0404bb832cb1b0404b9632cb1b0404b74b2732c81b0404b5832c71b040434654b81b0403b8a93b81b0404a9972b81b040 0x122153fa5b874a0564293372a6389d82a508201253f478c2990c201526430a0729b5d2c10ca5208043f299601a5b942a072bf6e6812f70190a1c2c1377a5b864a042e4046543b2a81761460015084201005421205188a9432948601172a5b832a0405fc0feca58043fb29201ca5d74b072935cec152863b1b41b0cad865a042a550a0136b0a42108051890e13af61b9cec101283727fa2c1012836e7fa2c1011ff6a7fa2c1011f72a7fa2c101797b6ff22c1011d3b67f22c1011db6e7f22c1011c3b67ee2c1011cfaa7ee2c1011c6a7fb6281011bea7fb2281011b6a7f72281011aea7fae281011a6a7f6e281011996c76e7b22c1011976a7b22c101183727ae2c1011876a7ae2c1010ff2a7ae2c1010f6a7b72281010eea7b2e281010e72a7722c1010df2a76e2c1010d6a772e281015f7b6ff1ec1015efb6fe1ec1015e76e3b1ec1015df6e7a1ec1014f2ea7a1ec1014eaea721ec1015c7b6fddac1017b7b7e1da81017afb3e1da81017a7afe1da810179f2fe1da810159f6e79dac1015976e39dac10158f6fb1da81016ff73a1da81016f54ff6fa1da81016ef2fa1da81016e76ba1da81016deeba1da81016d767a1da81016cee7a1da81016c72f61da81016bf2b61da81016b6eb21da81016aee721da8100faddbf29681014a76fa19681013baa6e1d681014976e7a12c10148f6e79d2c1) (cond (Nat.blt j 7) 0x52f8fb0cecc94290c42013602432e94a01454aa4c681ba6e74b057ac9d717659281d96e73b056c54a83a431484201324c5d942a040a5b964a0696e4c68126e0ca5108054590c2810168e92e1ce81071ba4e73b052b8ef0bfc3fae8a010feba58042c0bed696e5b9cec12ee0cb9658041fa96e4ca8100ca5240429432884201526310a068ae4c681328014a83a51814edacc7c401109c03b61d410fed768058d8036a00fdba4053cc3f6e9a0107506c483fb71a016a21a01a25a6414845b00361cd8100fdb840403299581b84d83b04036e1cc11b51b10feb768041d432994a010ca65380508d1a43294ca01a5b873a05add0b53d44d0fbc3f6d96012212615bd1e32ffcafdb4a052955c8ac292e5ce810f90700fdb968054b06a80338673703fb72a015be4293af37f1ba63963753e52a4610ec0630a953280418599002a550010a95408042a5506015a007946b2fa4a122a46f3e3124ed871090432e196012b62accb8d73b05300ca654072975cec10730a53108048081c5aac1d12d52ad4f81d400fca4180558a92e0c681a4b863a07b60c424100d86350403262b2bfb6681cafdb5a072bf9da813bb1b6d95e73b0692d4c681cad954a043290420100bf83f6e92010fca548040329510144329082010e9a4b932a0432e59201cb9d73b0402f61794e9ca9d74b054c02a93f97dc3f6e96011e7 0x1c54d73b041bc4c97c4032951811fa06643d6340691fe3720e40db9658046ec07600098730071361ce8127cc5d874a059d57fd7ad9854f06b72a761ec10ba0b654a973a042e819000a80a90bf0fedc48042a53990f12b89ddcbdbd17ed79d3f86a44802fc036e1dc162e4b9243984d80294c90163d4242b72e92e51e3cadb65a044d82f84dcf3b84a14a90e013962294b863a055e03fae52010a52108043108420167836e0ecc4d952a0400b507e0a04a572643326e5be0f71a05f24f56ed4634bd07f6723ed4c2b910ff1f60f00fddb8f76b042d98c4af4bdcaed9ad8cd7d489cc0c2b848d4810b849590a1c6c100fa1d990c09adba9900ba65705b883fad96010feb95804556352312c473eb64219076ff9da81c5db64a0405e666c07647b6fc4292645b40ed5fc00e763504b3c01230670fca428053d108b6e3f9ec100a942204cfd1d03dc19419c006e42323e5e24e507e0a50704756f65ae0e75f61704ad00ed87305984ef03fb716010b5128cafeb9a0403fa1d4146f3bdb94e73b0469c5743fae92011f2ba5e73b057f432e952012a607f00ec8ec419d1b1bb4fe88d56942f97b4b5b94bc075ca9d73b04599acc36e996015ff4a272e00a54310402950d8162d5e55f7cadb94a045f08e8500ba871041c29ae1d281197c89f09296e94ccdd03c81e8cb94aa1c6812ca01c9f6539cec16e1))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x11633f73f50f50f401af0ac03b0673400d9647043c4036990c1a4b963a04032991016a6011b9addbbcbc5dc02fd9dc3b0cfdad43916912c9085094fae9ae4ca814c329882010ca6218050808590c281c5d962a043a40630468654a1bbd1a84c84882c01d5ccda26d0fe6d489c7a32a312506e7e253e53862c62023f753e8f4a81740723bd6a37ab2e70b912a17c57216412b267d94e83b044226a5b973a041942d1ab41c592e5ce816ae0a400ee4fb52e14e98997a81825186801e1fc4db713658a8106e0680ca5408050a50b4021c40c1962b81b056a003b47a22be1205356215e54ef0ca5428041a5afda9d0842f195a6642981b0650ee06c11540bd642f14990c68100f8d2b94c17f14a9781ba58c58b57b9da0af4d8cca47e4a9c5d9aeda8d50ca952804ff1684e8a50ae06c17b80ca94280432a4ca012f937b3670c652080431948601529310a054a50c6815a4017e43fb71e014f06b74320fa0ea07875c6fb00dc871048d03940321cd814e800c983305da09a03a937a75b35234fd7205f15ef5e52240edcb8d74b052f8adce7bb7b96ad6750c653280459cfb81a95d55cce80df990ae06c10ca64280456b85fc5bf5bd2a21ea1e80feb968043fae9a01c5db94a049d460e7337010948a84c4f66064a973a0596a5ce81666074137a6b974a041ac786e53a0ec1c6db94a0403ff2e82ee 0x12a436a46c37c7e76ee6ba6b45f14e22661b20fdca48043f729601dc8e73b0478ca155d08a8eddcbe972e12813003f72d01347bee971d2c1007f089cfb69324ca810fd9548077279cec100fdc940404bb47c4763bc0cb83280402a48481edcb8790436e886010fdcba806eb20ca810059dcec3843f03fb7260117d4b50a306c0fa1685a552b4fb56d7b93367ee6f27b57b36bc6ba6a66a41f35bd2681bf26017e4e10e16ee00feb85072575cec10fb5694b73602a2640372e4c10b500cb9560432d4ca0136145afdaf47da5ae1ce815e34f146073042a5f9244984b161ce80ee9bd82a04acdf81cc41e90a94218051b652e0ca81010b44ac4a90861c2c106096b842a05bf401731741ed0f55371e10bb472065962b71b0401b123a00eda95043fb6560117f0feda58046d8036e94011b36e83726ac085b45b86990f879803733ad95d864a05ba82dc7886e804e63210a377e6a55a81695705a0eb9f76b04242416c46446616a6fe370002b656e18e810760eb954805b8cdb404e12fc7796a05a316412e5337b466c1a522e6a256b72626832617814db05945986fc39d1814a45a0ff849c3cad965a043dda9d8802b02ac2b4fe4013a13ba5b963a056b03d46c11842a8fd54004a94bdec12f4be19a0685ac03b88a9dd559c18226f66e06be0c69daf0d983cc3e03d03c1a9002a548815fc43d1b0) (cond (Nat.blt j 11) 0x11800629cf94186276966c22d5645370ab00cba5205e26f7deb10d0006294f8c1860a4cb82a041f4a99ea97bd0c8a9400628c186477dedc8439040321d00107c7a756e433dc8e76b06eb21968101c8c29818723e836e00b983305dd4b061f4eec183873f7256622b722307500c87300491c1c5f9003b725410b40fdc95804695cb83a06e571cec107c0fdcb98040061d8ed0183173863b1fc07e40e7be0af00db95204066524052e6225fe7fd32300e87460510fdc768056dc7e84b057a4dd8fa372ba1ec1062e5ead74ed37167217b0a65328051c8cc1972dce8107360052672052717c061b0021d4d413a93a733572d6f96f31776305212a51f1062edc87090656e1ce8132b581bc32e552014f8014854885dcd06089de5ca5bd5bbd8b13f47b4884a2a17c36aa4e321a870a05cc01ac1d41b46b81b13d806db9003210d410fdc83804d843fb1da013b20d5e7b721c6414a141d0161e9321ce815aa061e098405ed5e965c870a04bb43f71960100de4f94183b7774b5013d510fdca6804cedfc85948e8bedfedcb819050f055e300873050772fa1ec10cb7308040060d0f8a9721d28173901bc93b018736e74ed57d16212e062b8021d05410087515051c11b8ec8da0db0be82d9c984f08c5398590584ef870fd942805cc5cd4f3bbdc9e76b06972592810139c18202fc3765fd5bd56753152b 0x14720bd6777a67e2062e418bf7f8303ac3dc1902f8194f470060f0d90d88ce819c4e03725960147f72dc241a5dc64a0725b9cec1522843b70b059320ca810fec958065720ca817bc0a95208065931cec12e001ecc3ec199dc1a9018f3062d10c5fb5edde85ded6a4cb43a80372e18107100dcb8104fbc2c19a921ed0e907221fe5fdc2f83a818970b162e139cec1008643704182d33332b5310fdc93807fadc42417b74f500c9631059720ca81142c007aa063a90a1dc8c907981adde168038438018a5462a54c73b051ed1dc2b802a551812732e9dc6e73b05af98c8ac452e972a7b394c632a06e1b9cec10fdc94804ca00063f29318ca81a4c863a059f0006380ff9db95d82dc2d9da0be8187b6f9633156c56b50e11c91b81842949ac9a0b8773adda8156562a1cb84bee93218a81eb8621904062f6f5062f0187d7b66cfe9d91e8019247e47e22b30a90b5dc8eb7b0402e10d4100feb75057f0bd6972dd281eb8421907ae10c641edcb7090697210a810543108060c6dc2c11a05ef652831b044c9223ca5c864a07ae190e41002d910805680818e263c638060ddc80cf41b17e81c9898fc4ecd095f063ddfa41d54acebdac06e41812c4dbc1842cc1e005676e5062b003a1cc81061b0fa5e95ce5ccd5d1584b8cb9428428803b21dc16230fdc738056e9184260842015b51020a20ae270)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x159726f06601fb5c95f9dbe419684a60648c182a72d2ee0604fa4f62f31217230c414eb0195601fb0182716f2630e87e66f80659d2941922060a5cb0bb5f07559c9054f94f52f2120722b95e73b0657218e810dc954804ea0185200182348037219c116a23e0e37e16f30658928018ff0707f05f66c186a292b060db86280436e18e01008632105685ac03ff2bae1a8112b33a01f8818795e17a006694cd018637bc6ee066853a41922060cdbe819a3064f51edfa556f8b8642190653218e81a5d864a045d0e804215e061c981701ef818755bd77c06684cc0183f7b86ea065f539418fe060bdbd819394777e7063e8183344282532e0e811313343a0eb87109055e55d432e18e010cb94280437250a01eb8f76b048e5001fc9ec5b8c1932470063bc181f81798b22e064984e9ff03065e9424cb91f0ef9c8d8c4d1340cb86480418335ad4bd3287f722401fe9ff04a1ebdb84193046e7b8063ad3892f8aec02a551012b733006b00b8635056c1c94dc8da8be1296c873a0540730fec948041825320ca8153301ebc032e61417a86ba064a519c9c5fcc9c1fd418e65dedd6f437299601063f0197028032a55c13234729b9d2c136e341828062292c836e19201dcfeb9a05fabfae1c241feb8719047d4be5ce55fbae3dcec10db83280400609418271270f777e6b0063fd0f5f85eacdc772f9cec1 0x438018643f606199098186842e00dcb8704187f065f018b5a5db84a069761d281069a5d964a04e964cb3b0418f554b068b610edc6c1744902ec2f841c032cc5016402cc40c100261086013a984cb32a057dc049127e421b70b048865b2d0a81062f80060b1cf819ad4eb060dcfe418393ff065b818a7dcb71090511887eb3a327a38d001a330639c182a73c066ad3a418373fd58be418353f7065b018a500b871304cd3b72dc641007310306132dce810f55ef843cb1b07fb2c424100182373506691388182e3f0060c0fd81868064fc18e2652871b042a54860195cb32a04737826fa5d842a0610b2c6c1842b71b07b72c424100b71030407ba5e196cb73a07fb2dc24101fedfddca419784b600dc985041ec186107e0618c18233e906084f8400000fc17fe064dc18703ae0a0c84e73b0721b9cec10dc865805494187b061e6572e1281a5dc84a042886acedc07f50687ef721065c12b8ae0196407e178282a86061b93f018360c183c060e8184adc03258cc1066dc1ccecc1b02ac1b41b9f2623667a65eb06f17100182e205d89a83bdfb41f07062a965f24b80cfdceb86a056bd701fc4182c17407a2680ed1418a85f07af066d0d8c187219cbc2b9badca5fadbf4196c4aa064a5fe98801941960dc6e74b04032990c1064b41860061a0188ae1c94e864b73b04f063b42e8bccd9569cec55) (cond (Nat.blt j 15) 0x1066fc2610820100dba5204f954e818a40638018f6063a5b842a05fb11ccfb4ba403fb1d41063810c969bb210c64127a0018b8061ec18717a7067e14d818a0066e418f2066cdd8cfe569818fe0a80a44301b506000dc8460418e5062851842843ecbcc032d0dc12e9772d28100cb840041a81ff72f9dac1064c4d86132d8e81217a01d01cc30dc8628041fc2cc18bb201b80063d8280186977f067c019b1063a81ad4b8187807c428061e90e981ad14198192e43c4045e8068d1ecd7ea19318ec11230b6d8eb76a040061c0186677c067b54ac1877066b818e7063cc1f46a8032e0dc1438061d01e10901d83c018b00669c18b8062d833ef0b3289b41acae81b01c8006191de819eb529061d50d419ac06395706f601c04e5600196a061b418f0068c81cc186977b067a94a01d03b818b40f1061d90f01874434075338062d8fb419a700a86560418ab7ae0a85328076179cec100dc8560419a7063808066e890e9061b9080c0ec952804037254011fd2fe0cdbc1c84810a87f8b302ac1d21932cec16419215ff5c1a39381a84c43a03ad150f067400061941a2a06185dcc19e2520061b10b81ac03fb2d4106b0e5062ae5b2e0e810668418ba061b10c90a81accbb6139cec1066cf72f9d2c10e1066a431f84240ef0bd0be96cb84a05fd018a33b42b000183f063881a24060eddb419bc4fa066 (cond (Nat.blt j 16) 0x13642250b006d43106ac070af5b2060e5d9d3813d019a6fec7109050ed98e10b1c6c10086427065ae0ca8143b621870b0419730018e5062edfc41a625a0063a81a23064f03b91e81aaa063b12b03b059818ee067f4243943a06294187f0e1064b1f4b44ae0791650e80e20018ba7f0069855fc18e906888193b0ed479063ad2ac18ed0e3112cc2dc590197f07701bec19660f0062e5fbc1a600a806542906aa15f818ea4aa063a018ec061e5ecd0dc4ec84219043851dc1992dc29b2e1086410e14b00b40e2065f038c006a9418764347b00658c3b41979062d9fb01a3d57b063951dc18e74a7063a419fe064dc1803cb84319042dd2b9b0e00b66a40018b47ea068ed5e418e3067f01935065843ac18747ae06a8d0c9e7244797d1d418e54a50639c18ff1a928ca5de0af373f9da813335e6160a5db64a0418ffcb642190590b2c6c100864230590ac42c100b8642042e0032e19414a50018ab7e10659801cc4041061a81a31067c8026109011a95e47a30698c1aa056e062e91e818b8064a82c494685cc7b1c2815ff00c7101041aa2fec310907613b0ec146200fed7507fb70424184ed73a057ec0a5dc82a0418a07b60689d59418e97ec2f1062bd18418b3067a0192100ec87507213acec177eb84c73b069771ce81475dcbfe7b060b2dc68107b069ec182cfeb31090773fade8101ae419fe 0x1060bd4b004e916e3f1da8123f060b40cb8f76b041a6f065d8187943a060b4f23d754d3b7f2e681065fc3b655201061a6576d8e810175fa52820076a5402e550814eeec8f76b044eb6ffb2681065e03f6d5201063b97e52b51aa92d4ca8100182206990196b061b90bc19312322ea0dcb948044d403218d412b84bf6a306101ffc1a614a77f142e726728065a0186b42c064c81a32068932e39dac15313b2e1c824152e065c01aac2818e722d4a61fd0fecb98076bb2e681707b82c71b06936e0a8100fb4182e069fd6f41a3a4a07ea42706584186442507adaec76a0763b1da814bd0feda480436e552012334f30db8658042003062f018b606596e1b1cec1011e5bf693618a81cb8621904072f079063b41823069d16c81920064e01a35065b819a8066c0197a43d54d0e31c64e600cb875041c187b800ec7330418af061b4782976dd2814e53bf0b30f233f7b02f24ff5fd641937061061e190adc6c10018e87fe069bc1a30202f905ad063e52e419690fa1723bd0780b101ca418e77fd069b81a2f1c2f41c81aab5ac065a019740fe3c3e92b8cb818f64a6073437063f12f003729481063dd2dc1931068a09982d09c56dc183e76c4e543f066ad6f47064ce10f1c6c15f8b96c74b04bb0372e56010e995b832a040723064a018e17f7069a16981a2906588196e0f8243d12a0ca018f04a0))))) (cond (Nat.blt j 25) (cond (Nat.blt j 21) (cond (Nat.blt j 19) (cond (Nat.blt j 18) 0x117477f2690679c48fb218c64100c8645040190c4410689007b2065c018a606bdd8d41ab2066e418bc47d065fc19a306ad1b0fc0a47e87e67e46a96a51a51e947f4f8779063b818624e1381930061a93e5df723f9da812d5a1b00fcb8504187800eb732041a680ea076061b41bc3ed4b3b21c4241ec862190696e18a81a4b862a0652e18a813bd4ae0fcb94805ca93f89dc36e54a0100196f0c183f17606594187b07967a1a967e17a7bd06bb18a81aa7066b818b1472065d1498a0eb0f331490186bc8eb76a040065b41963061e41aea62806a941dd9e13ac18351741a747267c1787b57b77bb06a9ce066b018af470065d14d01976066b8d70a88c2ee1751ed0f847543895cb63a044245848d5bcc19b51764ec52b06e0818f872f168169013a9db81ce18adc6c1005c50d1da01b3c00eb73304192416a0f8daeb76a05399da85a01a41bc5001966064f0187206b8d884196d52d16e4310689c1a7e0706714e4060b91add945b46819d45c5ec81aa01c19a5062a11a419803b2dd4106606795cb73a041b370648059938dd9c5941b218b2c6c1001962064e0186e06afd7f41a7a0668418a446506c7aa66d67116d4e0060a85a45f32579cec1409d86c018b54a84667607ab7ad7af069ec036995010659d49c196952f0dcb76804032e19c1060f8c20700edc7305c10995dc73a06576dce81 0x41b5be81bb406aa07064941a3637b060ac50638c03f21d415bf57996db73a043b659601021971cec10f00ee0018f506d981b27069809e01a3200986400419a8065881922063f1fa41b2a53c5e5068ee536d8e810de8818c3b650a0142f5750b00ae0b1062e9f0018f1cb8710907f21c42410db8738055ac010203fb218e410b0068a018f90019be7f6066d04d818b4063a81b3b6790679d6b419fd064801956067956941af606bf01a351e500fedc504dd0806294d53b0da54280418ac7fa061e9b9f21b9d2c1da9e74b05d068b4195dd48932539cec1081aec4fe0ed0ab4950055290fecba8042c007ee1419ac12e062b01868063881b33671066fd69419f5063e1d381aee52a535060a1bed44bb0ae0dba54805ee2e971cec10600dcba48041840065c81968067ec6f007e90669c18bd06cb81aef068a19b01ae96019ba00ec873050c94d43f69520135ae92683f694a0157d126062904a01b23769143b436e10a011300dcba58053c58a54bd0a019ff2252e1ce8101d9419a0062d81b27665066cd5e419e9063b110da532804b3819fc067b8186f4460c1aa40a25b00a416e531cec101efe96e18e813ef4eb0db9428054c807bc06af002a55081066b15c9d882a419ea4f495b864a0539c2d94bee5b1cec13be001976062b01afd63b066a41abe067dc495cd6a7721281067c8006e8c1a37) (cond (Nat.blt j 20) 0x12310b7651870b04369486012ff0da51080418241169d28dfb81a7673c06acae9b1d2c10a71b557f171b9dc84a040068c0186823706898193c06eb5bacac419e60679018292b46f5213b07575122001a2f0619c1a25064ec1bac6ea068e02d883e65ee0a07c8e9cf81bf46c1a6e065c429c1b694b82362b04bd52b3bb06ab95d11b1ce16c81a7200fe8730403fa1dc1063f4ac43fffb21c241fec8719051ed5fc19bf06093b23dcec10dc8328040067f81934608cdcdc1ae11c1ba56e3068c57dc182f465441a6f08ed004419fd064cc1ba46e2060b91901a305f65c623273606b810069b829c1b65069f86841b61060d9206fb130618e9b6e128106a95cbc1a69291d95e819ba11b0f1fcb8709072e3dcec17fd2a20019b76e0067e4192f06e81af81a2c5f24c37218e0122d73106aecb069a4c1af068a57a4a96dcb3a07fb71c241066c00321c0c196db32a044e41aab0019f3064a41b7a6b8060910e81f41a245e4fcb8719040321c4c10e6fedc71904f96dc73a0407f97b7500067b4192306dd1ac81b310688018260eda65804622172506abc1bbb0dc8648057906063d41b6c067f16f01be4066bc18e9fedc319055a075e557d57fa6db74a0419ed201a72964dc3b046068d41a394627f33c00679c18fd06db9ab019fa5e000cb8770418f0077068bc1b280b3416bd6b4e9c3b69520142c 0x48c4263763542b2f52b80c6b400689cbb8bc0186c3f20042e3275fdc8709065b2cca811ab06bf40069bc9d81a65065ec1bec72a069e01a76069d0bc18d98983d8036a55c12c6276069a90950918c58b47065a8206adc1ab52721ea064f89e14949e48a9df40069b4a141a690698c197906fa9ca01a760f4069d18d09d50918c0192306e941aac066bd5c09d01c30068b419a97b01f806ebc1ae010182c2b500eb86504197e94cb63a04480ad4a9418267b05bf00700dcb85041a65068fc197506f99c901a720f0069c18c09c50818b003ae1d410659189c1a7363300dca56043c88ec1866061a08f03715020106bfd532dce81003ac1a3a065c01be16ff069b41d018c9bddcc1afd74fed88c206aac18650608c3bc0068e4196f06f81bf81a6c0ea70fe98886ec193907326e772070a18c81aa406ded53528038c5dc4fc5ecb8709048f48f835b6067e0183bcb8e73b045d80069801a36065b01bbd06df81ab76fb069a58bc39d93f75ff1b8064d86e8a47d0e017406de01c09ac1aa1484f3b2e1c64123a23b95b842a07fb2e1e410692642be06ddd2b45f01aa076606af29b7212810fda658057836bfb2681fe842190725ba12c100186f068e49068b4196306ed01b7506ab9bc81a606260be40fb97d86bc192d1b106eb019c989d981bfc06306dc53801a7806af8036e6141062c819a4)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x106fc01bf406cb49072ac19b0061ec193a00fb87507b63edec1068cb2136cec16640fea658069bb61281842db1b0610f6c6c13794ad4fa001c6c0603fb76906bbc1bec06c941b692b20e22a006e84ab89d819a04acc84d73b053e0ddc006eec1c6a78fe5d9c1ab506adc1aed06f901bea06c8c1ca55c18bf5818b92b457143842d30197462a7b706cbc732d2fd26a36f066a0ac0a84dd41831118b1085dcc696c832a059b81b384621bc26f2efa5c832a049c8cbd3e81aed7b34a84794f501b00dc8750419a0065e0d98f001c653f406f941afe3603352f42684f706ba800719109cfcdd841be006ac418b92fc06f901afd071fd99c03ae1cc10ccf8cccbca9b2e12814f406c8c1ae77ad01500edc8304dd81978065c8d8149188c006ec01c3f071e8fb9cf018ae56642d42206ab018b406ee41c7e30a063cdf99fb16996a4962006290183814c8a93258a816613f333900eb86305880196fe8fe76a04006eb01c3b3cfa9ce01bb5071e867e25a2201c76062a95890a4ff9fa16945062817f0a97b7218e4106a9c18af06a94bb4cfc19782a027113333c00dca4204fb85f7723f9ec163d065a8ccc02cba41aba06ec41a2f068941a2b3ee33227532163a2b3001ba7070d8a3e506ed89901c71733062954f5090fe4a8003b7214106a801b38009863204295086015e9068ad7d4bd4a8c03fb7181 0x4406b8c18eaa4cb73a041a7200dcb73040073891c5efc1c3c074859e01869061bc183762962c3c1927062ec606edc0073851c1ef81c3b0748019a77e006add9dc1868061b98a18ac1926862b31b0400b3c86d73b04191b071b00862b70b0618ac42c1069a41a7b4a18b6c6c1067d83b619601068001c29072e02b01afa06f4677b506c941be76e70635fc06eec1901b21070c81c34070e01b71062ac29418b906ed41cf3067899e0182546406df41951c100ec9658040325948146900ec985043b7196017ff2ff06dd48195841aaab84f73b0426a412a001ab000b8433041935127068fcde0b8938a5b6d0a8106dfc0072bd0f9eb01b32070a41c2f06da018aa4ef37ab843109056e403b9a5c632a04bbbee108641069c4bbd9fb1b6dce81069a9b06799d65c001ca90604387a636f00edc96043fc60edc9580725b5cec1c96db3b0403b5cc41070c8006fd01ae70728c1dda4327a006bc01bb26b25e700eb985043ae5960100b963304192200dcb6304a072e81bf9066a58fdfb01b64a5cb64a041ba1290d81ac521fa41b23530642b31b06572192810658b21b6cec1001b9ddc1afd06fd01bfa06ccc1a74069a2e10842413cade57210a81001c7706b06ce0e42677406b901ba66a60edca58041b7900ecb83041cb006fbc197f6357e206ce90b508403721cc106dbd6e01aae06af41af7) (cond (Nat.blt j 24) 0x1dc8710907ee1c42414b3723074a86a5bcc6a01b3000494187e4bd070b01bf6c87db1b050e01af0073a41937001d2f06dcd6065e01b3b069d41c2e50021d0441067b81be7075bc19fc074e81c39feb861904faffb61c641071ec1b687a900cb7600419e10edc7680402e604c1063b018fa07388d06ca41a7173e76a7c5fdf9003b595017eb0ed6538041d1cc6db74a041be364db73a043b590a011c1ca006dbc5ec1975ed9f87b045c29b65ce810ca632805e8190ac3ff4296e206f981a2b54db73a043b550a01001ca4062854f1ad00072f037fa001cfc074dd2ac1c7c7f906ed42cc80801020003fb71014e0001c690ec06d943941bf706587fae18e41feb8439055d539019747253e523c0a10619d2b81bbb001cf50ac4a47f206cf01b62074c01be806fc81c246f0724639141a272aa3fc00ed73205cfadc2810629802dc404106ac80071881cf10a84a07ee06cf81c2072007c63506fd01f41b74071ac2f818f2074b01d3069321ac81aef06bac1ae706afdfc0cbcb11b885a059c1a7f063da576cca8132f13506efc7f81a801908481060f01a8187406ed12880073b91f41c6e06e9c1d29b86f73b05b6374a5060f81bb2000372dc4106243e600073a82f91e5f9c1b3706fe5be43b72920162d06fb01d41d28073869321ca813e63ea075200372ccc1a4cb32a041d2b066c00372c8c1 0x117d501caa16a23c419d0182a2602397fa176170452073e0ab41aeb2c1d623836e5ce01061f696e5d2816e806cc4372d960100db654041c6a075f41c7e632980b0552e5ce810db63280436d50a01b6c873a041aaa06e81d840074e0400b973304196d0db9748041a35001d3900b974304196a06e9c1a33005b81ceb1459c1c7b16100dcb8404032e18c10739c9f01aba074c418bb061a41c730dcba68041b237b4066801870074d0006ee81ec1db70699018c19e53e006e901abc074cdf06dd81ae606b801abe06ed1f95483b72e0e414fd06d064e01966074b8eec18380dc6528053e0037194810fed65804f063d418fd075728062be532dce810dc642805932dce81070c01c2aa6cb74a075bb25281101b73425201866063bbb27e1ec1ca9e87b042a1c9c0066fc1b7a5ae7a55addcfebaa075bae5281eb9f87b04006db8ff8032a5c41060f807b30649c1cfd0609c0371950100dc960041b700648c1aa8073fc1cbe06ebd9a509419b7dc9e87b04fe69b25ca81a6c973a069b25d2810a62108043698ca0106ff55ddec6592e0ec153427f363a4d962a041bff6fb1380699037150a01004b1d152dce8819a7073dcfac18353fb0fc9658058f9ce803f2e5015244f90f43f40f600fecb704e94012865b181c6306db81aa436a073cc19f0060c41c81cae06e85d8c1b02fc467b6f4065d41a3e))) (cond (Nat.blt j 29) (cond (Nat.blt j 27) (cond (Nat.blt j 26) 0x41bf1cb9421904aac1dea065ec36e4ca0106521080429948201b93c81b058d58d01bb800aa418a41c1e81fc0074ec1dea069906f8183b541ce5075073ac6ac1c971a827d0716b5061aca841caf772076a41a2706eb819bb0697019a34b806eb01df106fa9e801bfc076dc1de006bd95e41e2b06ae01b32077cd4f018818231b71b1073074e4bb960758ad971cec1060f2d8f206c118036d948127307c301d84061a99983a819720db642804a8472a40728650b206c10790036d94a01065f01da206f8cce402e59441070b4c816eceb4da6d0b206c1b64c73b04366d620952b81b041bab4aa6ea00193ba5db42a0418be001d2d076f01a361b0067072f45f4190917a26f0636a7060f49cc707285d901d7b06c901823072dc19f906e815ac1df9edc8319041dfc06aa41bbb4dfd06a06881901d2a2bf06bf41d747f0edfcbaa048c0ca489c3b694a01229071ead9320ec1a5b642a042e98d88b8183a2e4001a300749c6a81841cb71a317d79f07494ae8e00cb971041d5fb85d89a1c6a0060d89b01d2d06bdc03b2e04117200b8736041824063b81d78063f2952dcec1063ac02594c4106ff18c0c57f060d01824077b01bb106be4c9cbbdfe2552dcec12246f777042c067c419f506ae97a9dc7b7204241b62c81b06976d8a81a4db62a058e4bc254b206c17e02b80ed952804ac80073e81a23 0x41def064b41dac6fb0096536041da90ba0b700dcba6041d2f1fb00cb8730538018ae4f02bd2e45f206ed5cbddaded5fc01e250dca538041cf15b806bd0197d54b873a05fadbfc372d520106cd14c6602c1b5c873a05fa436d4c60106ff418aee86f73b0401f90c1b6f0779019220b0074981a6cfedc8790539d2dc0075d01a7d1f70ae4f11f0074907a82ac2b01d7232706d941dbc063c81cbc06aac7901c0784ad82a9bb818a42ba07b06e078a81cfe073a1eac1de20708c1b6b06981ee41d41be5066f1a359d05060e3b73e1ec10618c3fd9371ce81073889c49b81a72068071b32e7e1ec1063ac4001d70069e47cc1a81e260aa0748078029c1b06f4ac8299ba818a02b607391e9c1dbe06ffded53b41cfa068f01be1589670072901e87b07982a01d6e32306d841db8063b81cb8070c41dec077d41b2b00e8435041c01b6607606a0be06c06a9870dcb9680418e80e3072801c684e0072f994ae06c12276a90c187133a224ecbf87b0489002675f3a6dcb4a05c640075a41a721ec063077fc28c1cf91b90a00651b62ab07f6e3061e4abc1cbd7a0076dc1bf87ae4e6073cc1a3506ee8f0dcb648059a01a41b3f072f81bc18301e41be0a007598bec18c1b39076c018e6072c14d4187ab95c84b072e7a1ec16742e82a10aa16976e5281297b41caf061a6992dcec10da6428040066a81db0) (cond (Nat.blt j 28) 0x4193d0749d6b01ebc070f19801aa9431870b052ae5b210a813e31f5074ecf894d59f4cb803fb2141069e3fa10c2416e90b943180418f4001db923c0f3075a595be06606ec81e2706595a077888d48bc3c03c41db736c06ea81e21064dc1d215a63523103913c38c906dc81828066d41d2d0cbfdd948066cc1c3863a0749c18f5b6c842a0418f8073e93069d19e00076dc8e81ae01c3c41d673975e5068e41901bb007894196307789cc48cc8b43b83bc1db536a06ea01dff064d41cff5a45a522757c06dfae9b1cec127642a631a041d250dba4280419aebac964a0402357c1bab07880193e076ec206dac1821066b81d260ec07588918a2d25e0069801ce457e73e626066b08a81b7306d841968063b9da41cf46ee068e1a84006ae88d03ac1d612052515bf06cd9e06ea81dff064f41dba0dfd818210679cc81e9cbb81aa557d068e4bc292e58a81001daf23206ae03a48ac1d3f2250e60e7076b4d881ba0077dc192d46c701ba8077f4193b43b7254e4100dcb9404032e54c100b9650042d7b7258e4100cb963040372e581216b41cba525070bc1c2d070941a6c069c81dea064f97b81960066cadb20ca815f85fa5fc2ed5fb7f94432247e97333b106684ecc1cf50db62180418e6008a02fc1d35156cc1a3306ca952e4ca8106780a062ead720ca810db5218040076848901aaa381b7a 0x1073b09b89a04a44a81df03a506f8c1e3a065c01d3a5bf26256f5be060d1999ccc9a81d2606ecc1ba1067b019aa0758019320db630805349bfcb3f61c1d35a9dcb4a04ca2d0b1c6c16770cca94081a793f572b06ea83840077b89c44a01d7e06e5fc069c17cc1ec1be7078f0197a074801df726a264125126077b0e841bbf078d8196c074d95a12edea1af51001e81be6078ec1979073fc49f2db9cec1103d819fa001deb26e125075ec1ad7e41a7707806f916dd8fc98c1b7a267261122123078e41977077d01ba4060e819e7074fc182d72c073fc19e534c338074ed353d06eb15801ce5077d802e50cc10cc94a8b2d39cec12a00a0001de826b122075e01d41be1078d81974077c41ba1060dc19e40685f6069b96915956d18f09801ba9066809908f83fc4801d3c060a9ca41cfc07798dec1bb9078c01966074c16d41b7706788a25bdae5b212c10dcb928041a72066c802a509010a92108064ae0c68100831030438c1cf46b16fe074c9fe41b41cbc077b48c89dc73affe83109041dc02630600fa075c01b41bb95ac63423806e857b81a6e078b8196c073c81976063f1ddc1d226fc06999abc0076fc9881b01bb8078b4196b1d4c5f0f9075bd6ad8cc8dc1ba053453c065dd7b48ec8d43d83dc1de806de0182e066ec1d3306085c801cf3066e57901cf122f5a406e981dbd37206ec01e27)) (cond (Nat.blt j 31) (cond (Nat.blt j 30) 0x590096435040241ead00907ae00301e6600f0718c0381c6400d071940301c6600b073940281ee500907b980241f2c00906ce436e98e01008079e80241d35008074d801c1d37006075880141da5004079a000c1d3500976310402a813f076d42c81bfe079cc19b10a562a06d5773cc67927d06f999ac406ba41aef209b1a8c1da30096216041e350064210041a7d00a944f01db20a2259d89e81be3668361309b18c01dae441ab006e9c1a3a079e02b42bc1bfb079c019ae073f01e2b57f5e90619c187206df41a2a068e01833a4b632a044adfdc19b7066ed606bd5cbed8b1c6c1b96c83b0448cfb0fc802a113857b07e159c89d81bbf066d81dae6643640ab06fdc1e6c066a81995c188c1d300789c1ca3071ec1ae8c96f73b053a818655765610fc954804ae819f8a5dc94a041d6f009f41b23104d01daa07a5ff06ad01b7f068c829c1bf3079a019a607895dd09a96fc1be10655e633754a632a04183e072801ae321a630a058f99b59ac0077dc9e81b200a406fc01e650668df5691310769c1dc9858941da3181e2277127326d12e12f077d4ea81be8078fc1975074fd79179499d6f01bbe079072b01aa353200ca9470690b1c6c10620ccecad6eb21928107591cd55bc1d28001df32760a006fb01e61065fc1dfc06eb01862067bc1d6712d0768c1cc8f58841d7fedc7109057dc1aac07d 0x41aae0610629c1b2663a0748f236dda810169403fb7041627002981dc2841db80a006b07f078f001084081063b81f3f069fc29504201063e01f2f06be81afc06bd08079c003b2d8c100eb63205a64039d8c410dba41ba97be23b061c41ba5a5db63a04e9c007f06c32607907a069e7723ddac106e909a5a57b5a966a601c7b001c41c81e6f06e06d07706b3240787298ae06c100a8626042a08420100b8215041af13018e207ccc18ed00eb764044075a599c1c7b00b87150403ae1c41069e81b2a061cc1974064e0985af99a5685690ba56940598064070501e2b00ecb67041e3e1802e59501061b41b6700dcb83072e35dac1078c5c901b25dcb871904186c67a066801c6d071acfe8197e065a01964065995fd7c16fc0078959e919c1b6f06db41b6b5ef01f06306e063881ef9062dc1f28069b81c71071bc1c6b071a41b24074fc1d3d065e01bed10c08306599eddf9c197c72c001bb66a8227001b1d0670654418b507c981a6c071ac18e007bdc1c6d071bc1d3b06c881beb954b82b049065ec1a77071a0196f071981a6506b841ae3a4cb63a06936d8e810d5981b6d064c48d0dc1e9a976dce81060e00061308850f81b6f6a4daeb65a04372952013b2a5cb73a0406018c19773a646c721065e400c7060e800c1da9003079b401c1e760087802594d41006071cc01c1da700c681a3200b) (cond (Nat.blt j 32) 0x14f2778066936ba1d28162b62726a06ded7b98a8cf80503942b160e40e337106bb01e7806f801e62499f10060f01b7a101db9066b18989b0ad69772928106687b73ee2c1774001df90e2442a42d4381334183906ddc1ae900a5430041e7406ef0ea5c863a059dc021d8c4107a9019e2063818869361ce8119cb0ab81be3dcbfe8b07f72e02415be0768bfa1c42414b7176a7a1ec10c00a00b828183006db81e7e062e81be67f527842a971a041bb9073d81d7c971b80b040142d81be80b50a906af41e6906ec4366d12c0dca4280418bf065f019b80029c2a4d8050b20a60b407b07acdab1123a273070a01b6906ef419ab06cd4182b0eda428041c00081e0192a002071cc00a60b033c063f85071d80218c8c100c863404600dc86504706fdc00a20720ac3380700aa064062ac1ba5064941f3c063e81f6b069e461ec63200cb833041a7c1be072e4306d901c2123106eb95c83b05ae41cac072a819b3066d419a90674714a04704a646f001fc2b81bbb33507c07807989a847a47a818f707da01aa83ef064881f3900865350418b26a13f0001f41e4ccc2981ac29df064801f37063d41f661c33ff72e064106ec41d7c072b81aaf062a01cb863d5b92765ba5b66732fe001ec1ac1dc290294cc41e857418a406df818fe07cd418f307d91b841caf0c9901bf3065f01d7962c065b0afc1cad275 (cond (Nat.blt j 33) 0x107000ec84ac4981dc3ac3b95501b2507ae41c212e528291cf418eb00edc810402e95141101d2606a0738a5321ce81171065f8196366f67e664c9eb86a04012644484eb43e43fd00ed0722e006c801eb4632810b048a8506fec40689dd899f5ec419bd068b598403699101077d41df3079982e01b7aa42b81b04bcc1a80303dc3c81b0384ea41b83d43f43ecaf1cd01a3623d6a34b946c1a9073dc452b22672c07ac01e7a073fc1bf20689089c1d77642c81b041b796790dcb63805eb01a264f10030e20e70690ff06a1bd068d45e5edc18af1a7079ddcf952e58e81073ec8c41a2222d0040693a4dc842190400ce881cbc00207ea40103d019800c3cc1d250020f206eac00bc0600f10e40ea0eb37d0708c1899e81af807a901e6e06fb0407aa88c5ba48c8193c460068ab2e98864112627607dc85981ba500a94200400b90ed0e0677281e37141eb3101bfbcad864a04ab3b63ddac1001dfa0eb0b006ff42f82d9a701bff06bc81e686740819ee064d9af559c182e62d1c1e32079f81be615ce4cb81bf03d7b58b9df01ba0191002d590ea0e90bc6c388dd82fc1af1079f41be50799d9cc19b1097b019e132d3243256b24f2067075a00078802d01df8603a43a03982f02b839c2eda375065f803f72c41620066bd9bc1dbc101e2f06bbc1e7b06f8c1e6567100876410492a66bf6246af 0x100308e0b60034900af00324b1230031650718000c1ead00407bd80107372b6d928100416506cfc0182c04dc186800513e06eec014e00412e068cc00c4e41c64003081ca80032f8003137067fc0084d81c64004ec4d8194294f88d1c1b3507ba41c312bc081d3e2bd77a0743790049c1944e84d4190f844bc4b42983fcc181b3407ba01c302bb069b96068b01e29076bc183e5744a7092903064ac1d3500498b141a2b63636e37736f00188efc4e04884cc3e04942901a2a06ec119c02d94d41070cc36e58e01081b3007b901c2c2b7069b1484990182c068c11993d8007f1261200a007ab42950820100a5424041d7a06ccc010c8001061c81d35074c41d2d070881e21077ec19fa0689bfb6042410769994b606c106e98af0b90b940079541e8ba4e081ea706cbc1af7074c81d2c078801dfe068c5db038ca801ba52aa3e000ed448c4b84a41c3b6049c1e8ba0d070c01def0a7760069881b2807af01c2411695ee819e666a077ffb72e024106c07206e201bc32e90a01))))))

theorem ok : empty (outer blk 34 700 35 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_case2Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 34 700 35 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v567 : CC8.value h 567 = h 2 3 7 := CC8.value_turn h 2 3 7
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1690 : CC8.value h 1690 = h 6 9 10 := CC8.value_turn h 6 9 10
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1931 : CC8.value h 1931 = h 7 8 11 := CC8.value_turn h 7 8 11
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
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
        exists_eq_left, v291, v3038]
      cases h 1 2 3 <;> cases h 11 13 14 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 2 3 4 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v567, v1931]
      cases h 2 3 7 <;> cases h 7 8 11 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v567]
      cases h 2 3 7 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1690]
      cases h 6 9 10 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 13 14 <;> decide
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


theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 :=
  OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.main OMACombCase1.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_case1Proof OMACombCase2.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_case2Proof
