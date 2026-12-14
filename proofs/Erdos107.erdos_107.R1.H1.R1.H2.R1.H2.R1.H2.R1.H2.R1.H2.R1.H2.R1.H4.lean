import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-! Split the case by a decision list of fixed values: part i assumes that the first i - 1 listed
conditions fail and the i-th holds; the last part assumes that all of them fail. -/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1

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
  ¬ (h 4 5 6 = false ∧ h 9 10 11 = false) →
  h 4 5 6 = false →
  ¬ (h 1 2 3 = true ∧ h 11 12 13 = true) →
  h 1 2 3 = true →
  ¬ (h 8 10 11 = true ∧ h 4 7 10 = true) →
  ¬ (h 8 10 11 = true) →
  ¬ (h 4 7 8 = true) →
  h 13 14 15 = true →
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
  ¬ (h 4 5 6 = false ∧ h 9 10 11 = false) →
  h 4 5 6 = false →
  ¬ (h 1 2 3 = true ∧ h 11 12 13 = true) →
  h 1 2 3 = true →
  ¬ (h 8 10 11 = true ∧ h 4 7 10 = true) →
  ¬ (h 8 10 11 = true) →
  ¬ (h 4 7 8 = true) →
  ¬ (h 13 14 15 = true) →
  cupCap6 h

theorem main :
    H1 → H2 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro p1 p2 g
  dsimp only
  intro hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7
  by_cases c0 : g 13 14 15 = true
  · exact p1 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 c0
  exact p2 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 c0

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1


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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,false)],[(291,false),(3021,false)],[(291,true)],[(2219,false),(1146,false)],[(2219,false)],[(1144,false)],[(3567,true)]]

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
  (cond (Nat.blt j 21) (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x4013900dcb850400fa00eba850400f800eba830400f600dba850400f400dba810400f200cba85040084003bc4bc02ea6101003b402ea6041004ac02ea5d81003a402ea1dc10039c02ea1d410039402ea1cc10048c02ea59810048402ea5901003fc02ea5881002f402ea19c100f00c976404007100d876204006f00d876004006d00b876004006b00a876204006900a87600400670a600987640400650a400987620400eb00ba9520400a000987540400a700ba8450400a500ba8430400ba00f87450400b800e87450400b600d87450400b400b87450400b200b87430400b000a87450400ae00a87430400ac00a87410402002a1904100800b764104018029d91410032400c60024400a1000000f04021d9101001f8021d9041001f0021d50410029002d950c1002880299504100280025950c1001f802595041001f001d95041010009873404006e008743704006c008743504006a0087433040072006543704007000654350403402ea08c100000007c100987240407c021d09c101d00874250406c021d08c100000027c100ba81304058021d04c101b006321204064018c8401017005321404054014c8481013005321004044010c850100f004321204034010c8401004008740504000000af04021d00c100600321060401000c840810000001fc1000006f040000005f04000013c1 0x43fb65201009cc32ea5201009c42ea59201004c83fb70e01004c03fb6ce01004b83fb64e01009a43eea4e010099c36ea4e010099432ea4e01004983fb58e01009842ea58e01006dc7d8261d8e01008f42ea54e01007c8261d4e01005ac26194e01008dc3eea4a01006b47b0261d8a01007a8261d4a01006a47a0261d8601008bc2ea5460100790261d4601004f42619460100780261cc601006f8261c8601004dc261886010088432cc8601007fc324c8601007f42e4c8601007ec2a0c8601007e4260c8601007dc29cc8601007d425cc8601007cc318c8601007c42d8c8601007bc298c8601007b4258c8601007ac314c8601007a42d4c86010079c294c860100794254c86010078c214c860100784194c8601006fc310c8601006f42d0c8601006ec250c8601006e4210c8601006dc1d0c8601006d4190c8601006cc150c8601004ac5a8261d8201005a0261d42010038426194201006ac30c84201006a42cc842010069c24c842010069418c842010068c14c842010068410c842010019003fb71010018803fb6d810018003fb6d01005e003f72c41005d803b72d41005d003b72cc1005c803b72c41005c00372e9c1005b80372e5c1005b00372e541005b4036ea501005ac036ea481005a4036ea4010059c032ea50100594032ea4810058c032ea40100400fed8604000000bf0403fb6101) (cond (Nat.blt j 3) 0x13a8dcba8090403a6edcb409040367dba840904037cfe8740904037afd87409040378ed87409040376eb87409040374db8740904037233bba87409040376edcb309040139fe763090403760fb7654309040370edcb20904036edcb820904032fba84209040364e874209040362d874209040360b8742090403680ed765420904033c8743209040360edcb10904033edcb8109040336e874109040334b8741090400e1765310904033087431090400bd765210904032c87421090402aa76421090401f40fedca80401f20fedc980401f00fedb980401ee0feda980403290feba980403270fdba980403250fcba980401e60fedc880401e40feda880401e20fedc680401e00fedb680401be0fed9680402f90fba9680402f70dba9680402f50cba9680401b60fed8680401b40fed7680402230dc97680402210fb97680401ff0db97680401fd0cb97680401fb2e70ba976804023d0fe876804023b0fd87680402390ed87680402370dc87680402350eb87680402330db87680402310cb876804022f0ea876804022d0da876804022b0ca87680402292680d987680402272660c987680401700fedc5804016e0fedb5804016c0fed9580402a70fba9580402a50eba9580402a30dba9580402a10cba9580401620fed85804027d0ba96580401f3232098765804013c0fedc4804013a0fedb48040138 (cond (Nat.blt j 4) 0x404bcdcba7390404badcb96390404b8edcb439040479dba84390404aefe874390404acfd874390404aaed874390404a8eb874390404a6db874390404a446dba87439040421b8754390404aadc654390404a8db654390404a6a9654390404a4229e7654390404a2227d7654390404a0225b76543904047aedcb82904043bfdba829040439edba829040437474dcba829040472edcb729040470edcb42904046edcb842904042fdba8429040464fe87429040462fd87429040460ed8742904043edc8742904043ceb8742904043adb87429040438421ba874290403b5b87542904043edc6542904043cba6542904043aa965429040438b8654290404361bbb765429040430edcb32904042edcb83290403efeba83290403edba873290403ebba85329040163a9753290401ade7653290401abd7653290401a9b7653290401a7a7653290403bfba843290403f4f8743290403f2e8743290403f0c8743290403eeb8743290403f617b76543290403f0edcb8190403b1fdba8190403afedba8190403ad3eadcba8190403e8edcb4190403e0fd874190403beed874190403bc3a5ba874190403e4ba654190403b8e8743190403e016576543190403baedcb21904037bba87219040379ba842190403aef8742190403ace8742190403aab8742190403aeedcb80904036ffdba80904036dedba80904036b 0x58c5c82c100dd594dc42c100dcd95d0c28100dc595d0828100ee585d0828100edd85cc828100dad95d0428100e958dd0428100d9d95cc428100d9595c8428100dfd8dc84281016f1518c8281015e56dbb72ea241012a16d3b72e6241016cbb72e1241015cff6ea1241015c7b6ea1241015bd6b372ea1241016abb72dd241016a372e9d2410169b72e5d24100b87b6a5d24100aff72a5d241015ebfb21d241015e3fae1d241015dbb6e1d241015d15eb72e1d241015cbb6a1d241015c3b2a1d241015b94dfaea1d241015b14d76ea1d241015a94cf2ea1d241015bbb72d924101393f6e192410138bb6e19241013814afaea19241012f94a76ea1924101593b72d52410158b72e952410158372e55241012d7b6a15241012cf72a15241012c4abf72615241012c7fadd5241012bfb69d5241012b7729d5241012afae9d5241012a7fa1d52410129ff61d524101297b61d52410128fae1d5241012876e1d5241011fd3a6ea1d5241014a3b6d952410149948b72d9524101493b69952410148b7299524101483ae995241013fb72595241013f36a595241013ebfa195241013e3b6195241013db72195241013d3ae195241013c92c6ea195241013c09d7f9d95241013b89cff5d95241013b09c7b5d95241013a89bee9d9524101393b72e0e4101297f6ea0e410128fb6ea0e41012852fb72ea0e41))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x40728965a84b040726965a74b040475c98d43b0406fecbda63a0406fccbd963a0406f4874cb3b0406fc654b83b0406b9a85b43b04047d765b43b04042f974a83b0406f4654a83b0406f2654a73b04042997a843a0406ee654983b0406ec654973b0406a0659873a0406be874eb2b04046b765e42b0404a5763e42b0406becb8d72b0404a1763d42b0406be654cb2b0406bc654b82b0406ba654b72b040677a87b42b040675a86b42b040673a85b42b0406a8874b42b04066fa83b42b04046f763b42b0406a2874b32b0403e3974a82b0406a8654a82b0403bf973a82b0406a4654982b040638639872a040636539872a040423653742b0405f2643742b04067a3ff654732b040637a82b41b040635a85b21b04066a874b21b040433763b21b040670654a81b0403a7972a81b04066c654981b040660743821b040665758321a0406663eb654721b0403e9653721b0405b8643721b0403e5652721b0403e3657431a0403fd637521a0403bf657421a0403f9637421a0406333bb657321a040631634546321a04062f536321a040630654b80b040624874b40b040622874b20b040363974a80b0405fe743820b0405fc742820b0405fa741820b0405f8743810b0405f6742810b0403a3653740b0403a1651740b0403bb631740b0403e3621740b0405f637b654720b040379651720b0403b3 0x1060eb72f9dac101ecf73a1da8101ec76fa1da8101ebf2fa1da8101eb76ba1da8101eaf2ba1da8101ea6eba1da8101e9f67a1da8101e96e7a1da81001828cbad76b0400609b2e75dac1001824cbda86a04077d0608b2f61da8101def2b61da8101de6eb61da8101ddf2761da8101dd6e761da8101dcea761da8101dc6e721da8101dbea721da8101fcb2f6d968101fc32f69968101fbb72ff92c101f9ba1ff92c101f9361ff92c101f8ae1ff92c101f83a1fed2c101e9eea3b52c101ef361fb52c101eeb21fb52c101ee2e1fb52c1014bf663ad2c101ed361fad2c101ecae1fad2c101ec2a1fad2c101cb61d7ad2c101edb597ad2c101ed3197ad2c101eca997ad2c101ec2197ad2c1013f7663a92c101ea372fa12c101e8361fa12c101ea31976d2c101e9a5976d2c1013d7263692c101e8ad97692c101df32eb612c101deb2e7612c101df3197612c101dead97612c101de2597612c101dd93edd97612c101dd31975d2c101da2a1f2d2c101b8ea172d2c101b8e9d72d2c101b865d72d2c101daa9972d2c101da25972d2c101d9a1972d2c101d92597292c101d89972dd28101d819729d28101cd1bf6a1ee92c101ac69d6e12c101cea996e12c101ce2596e12c101cb1bd6a1edd2c101cd2996dd2c101cc5cc996ea528101cc196e9d28101cb996e5d28101cb196e99281019fd18e5d6a12c1) (cond (Nat.blt j 8) 0x10b965080580b963180402e58d0133f2a732b0b9310807b610424173793a841a06d72a4e8101f9c03b2a1c136f3b3060b4e9d7b57ec60ab0a107d0fca93804c6300fba768047d4dccdc43ee5960143e1220f272c4b413823c06193a742a04185dc406e8060e9546657853242e7600076411043bfb610ca410b964180402e59581226061e1bfbb61cca411c3f2a56010fca9680656a1ce811ea0b95308042e594e012f200da7b2a5524149af99c1465d0281659741a042d94420101ee8182a33a00a9843056dc3fb29a010feca9804f94d84706500ed875051f0fe825d082010b927b61082410ba65280599596610a81016bcced6f5aa59dd8e579f2a750ac1dca93290772a54e410e6ca9d76b05ccdbd51d52dc25d086016a2ed4210904f943dc3fb21a0101deb2ffb6a8101de32ffb66810018b3dceba9a040062c72b6ea6810018acdcbfe8b040061b76ebfa2c100186bcbafe8b04077acb9fe8b0400619f2ebf62c101da32ffb628101d9b2bfb628101d901861bafed8a0407625f1c9fed8a04076076eb9fed8a040061e372fb62c1001839dbaed8b040060df2ebb62c101d9b2e7b62c101d972a7b62c1001831dbaeb8b0405bfd9eca8a040061ab72fa1ec1016976a7a1ec1001866cb9da7b040061932eb61ec1001862cb9d87b04057dca9d87b040724cbfed6a0407b7ebf876a040 (cond (Nat.blt j 9) 0x12b67ae0b277c1d407507007a4a27b676406b554dd042812a327d5802d949010a27a006b0b6210806cf698a8162a841a0402b632271c89fe9ed080ba6518041e0e9ceccd95ebc2e9886010bbfe421090418b69b90ac1b5da63a04066c67c6740619cfa8ff01a848912723c18ba0b55304e65f846a4ae7e076673e16e0a32aa0737a27aa0a67703472fc59fd1ec82e9942013a195b873a04eb03f2e56010b416d96a842a042e588601019b85a0f902e994e010a4745a596a10a810fcb938042594860193b652a0567e501d919a0183b3f03be46865b873a0505d148016616e1002e5948100183a6643ba2604a8293c8186a061a1bb0b27c7b4245904903f2d960123b0b97538047badb61d68100ba65204af01bd96a10e812757a10b9731805d4e10ac1340060c98f128002a60cc16e32737ab061843f2e5a016ee06388ff1bf8183e3b0078062813d96f90c01a5cb1c909c196610e8176777b06b735390e43f2d8e0100ba63204763a842a054e610a817b36fd521740b0656a10a810b95218040074ed8421904c5d08281537421a04194c42010061c873e06f24006085bfce841a4ee59f57fc3fb2d6010fecb68043fb2e601428128061b8194f0aa0694e447a5ac5663fe46277459bc84917608f818b07360606866ec6b02640b653080402d94d01537420a05cdc1a18e610a81008865aa10e81 0x167c4ee127009875005fa5f848063edeedc9c02a591810b746c174164065e82e04d0cb08b92d81838060904a1fc83983cc2a10860153a842a041872060983841fadb694e810ba52180769790ac101399ee9f89fa18b99d08c16b15b818604f0064d8d00b96500402e5d501064a16120123060b0dd82594c2010965318041b82fc3c050619914137ac96a872a051844e4032e99410962108041f41bd3ac1b800b513407fb65d42b040062d51d018b1601938064919915f14c90f089002e99041066fc19a6060bc18a37a57696f57213d2edef5eddebe5aa1d681303d83e4182236c702f82d94c60100cba660469b2dbf92c1531740b042cc43ee0ad12c06a077ca6d42b05d93a621a05b0e1012cde9c1839537210a064ea1ca81ed872190407e73a9b97d43b04818701195c9c18a200eda85044d9ac1c893812c1eb8733e7f40eba95d43b07ae1cca41ed4320904e8d45cc8281096510804077c21388400e76f7336bf2ad104bdbec18f75715257fbdb843290447ec33677a19380032e19010018a20ea063c95a13f98c1289fe1df9dd82ecb8a56a10e817b97e90bd333532740b05e99dd832d94e010794b716d0984218064ea10a81cbfd86a0418220b93208046f41c8fb9d653a05bd65e42b040061e038018e81200fc0f013000fd8750588d6f54ed3c51d46e47f52e5fb5dcddaffa10ca4117a)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x7b69d0a410ba7318045a00065b402a608c1283b832d94a01465659821a04ec194e60ac113b3f34818f3062b43d06888b419c184c86db6a528177c74185f659742a04199d859650868100186306385d9c9dc9bdecddddfa53f49e41bc032d95010cb65180439432d942010076511050ec01d940412829cc064a07986e88a97e0fa82e5cc20118423f6e9fe87309051c2d761ce8106100dc4d963a0418a90019225f23e496a873a05bfe87329050d08e08246062c8026b7392697a57ef3ff637965a83b0432e59601063f46ec6bc7fd7b7fa1d42413be2341418ae0629152e5ce81b4d963a0432d506014d0b40063e12c17a19c9ed19a832d50e01b5da94a06d7659281943a82b06592a0ac12c18b5061bed7650e81b5d973a04c1321620b42bbd97e84b042e50c6010b97428042e5d0e016ff3eb0b9421807fa084241d94e82b0407a57e3006532304eca58ea0ac1b5d963a04cb832d4c2010cb5318041828536421a06cf658a816f4962a81b054d884281008adbed2ec193557f2a50e10bd061c4bffb690ca415b6476965a43b0418bd0cba7680418600cb9638053b43865a9d4e810018ea4a976b06399bc538dbbd6579061ac40661ab1a917b6f57377bb77f72b7675256a35bd4f523f7f37ed7e5063db87329044bc18383a238f0ed4c18767c1836e1c86410018ee576061a0bb0193e5b4 0x10698dae5e857cc18ef0639d622f063e47b47a47a018e5065ec19331eb1ea0096534065ae1ce811ea06a848240064f1fe1cc17e0036e99411ba4af6a5067a15fc186563b06485bb508c19693f3643a82b043f6d8e0156b7ed7fd2fd0c964380432594e01069f4fcc19fb062e418250fdb96807b6e5524108acce1a326d0019e8064d0f98fb88c0fa86c55c0a0cb97580401d4c8c1942a81b051bc02e5cd01063d03387ac5a018fec6da93a04037637400c6534058ee50a81063e803e14651a8064ac58986c01d4c841468206ecdc83194c60100a9bb6e5d241db9e87b0432e54e01539742a059e803b91a01a443d1b10019b67bc7b6061b01878060e9fa1ee05b403fb2c010e50608cafcb8c1c418a3061cc18677ef6f766d62353523922d27d00a9813041a46907f11e1180fd8192e643982b0432d90e0106636817c17d3b2247ad6b85f8fc89d818fe063aadb6a568113113fa10864105421080450019ae1f673a842a045ec6d13063a568edb69ce810019ab5a726f3eb00ed8430403fa11413af1f1784b001508401fe842090403610941097521807b6084241639821a0432d8c601b6da93a064ea0868128c5508281753821b0425cc42010c93108042e9d4e0173a821a072769ce81eda7529040065dc6fc2610c60137c1740975318043254c601fe4310905d6a10e81c9da75a0769f90ec1) (cond (Nat.blt j 13) 0x42d003b6e1c162a00edba7057941aa12af0feb7680403b6ddc16a906220193b1e72691ad26a67d36f066841ab572b7f36650659c1961064e401d4c44126326123e064c88e51b0884a947a4e983064b832e98e011b1247dd2bc0061a978099c197e237064e0d98b988819e19b88876e7a1ac1c9da63a043f6e4e01065b48840068f818666c7334081aac5bc2a60c6466230061e08947a4b8806a9066dc19b36e94796b96b50cd9c42252e101bc93b9d91c7226fedbae76b04d9432e996012222be001929583f6d960132e76c00764310418e906a94183f5b5060dc18b906784197f065f41979edba5390502de0084325048f86d4197500ba9500418e222940ce02e98c201142e590e0123eeda9649041961c5da93a046d00335db9e76b047a1f98ac803fa1d4100192600764210548425908601009651204c064a725b612c11a826100182f068817a41a6115af514ad6ed95b743a044883f6e56012ef3370f100182c067f57981a3e0fdb768056cc187966f064d5c85685ae4182342143762b065f550f81ee4596e50e81653a82b047b419ab00b8435040210c9c1238069bcec4cbc18652963f70c96518045061a36eba1ec11a83fddb7e84b05d0ea0ac1100069a1cbba108424165b743a053bbb6dd0a41017f8036e59416dc1bb659743a05ca00067cdfed7ec51c79d5c48ec19ec5a3064fc4 (cond (Nat.blt j 14) 0x459c1a293654ea0ac1001b3f066d419230736374e1063ac18e106ac003fb6c010737c4d96d819f4067d819fa069881bac06acfb6e10a410af0075423059e01af20730746fc67067c06bd81acef0ce9c89db1fd81838072069b049018b800ed87104ebc2ecdecf9c2e9d0a010f40fec9680432590a010c962180402a5d1c106d9093275a84ec0b5170264068a12a869de1819fe0eb0f20f50f92119b1b6a568153bc6db95a044a003a1094112923a22f1ad139130131133134136137b9e875a044c5a904d002790ac238db9e84b06e5fa12c1063bc0062c01a7f0633c19e4068c81901baa06ea03ed086a02c12a4743a81b07257a12c1cbae84b0769fa12c100a4325050e03254860195ba42a065ae90a810e10feb9580596e90e8100edb97044f15e14a31b65ce811760aa179169363015e019b606dd83d55e89dc2f10c00069ecb8c18a1541a70501f46c40210c801439842a049b92e41a21066e419b3066c402590d812a1c6d843a043ac1b2906a9c19290eec6da73a043fae5a012670ed66b00ecb970419e02281ab26ac6da53a0419651adeda9549046ac2c07d819a000c9534043075c9e875a043d88f807f966b266065ac02f05ea064a818a817bedba73907b6e9d241070dbafe7b0419a100a9741041ab813372c6aa2bf132402ec19aa208fc0069a4186f621068f81869061c41a62 0x41abc7e41e3061b803b6e8c1070b41927ed7421905044187c06ab93a14b03fb1960100cb65604032595812ab00db6540512c781200feba50419b900db9500419ac426c3d962a048b43188420122d00642130403190901226c6ea74a054ee9ca81fea721904006bf81bfe061b9ed06cc183e301878063e1d0aa06c1007421304fc84801aa606a901a7e0cba748053ed6f46cd9c50d419ad066ec18fb1fdc3db62a07276d96810c954380656e9d2810783f90db96380402e5888113c1fd53b972a047f47e0006fc41aad19cfc1a256710074325056901a3a068e02f42668064884068c1307801adc1b2f065fc7fa569d0e810a5001871069e419c1a3106ba1ac41b290aa0ab73306aa403fb2d4166c00edba505acc1b2b6a7065bc294280fc4316513e2a12e2c5da63a04f98a84187627f624001aa506ce4198f858ee90a81c5db63a04033d0742108053b418e7063dc4fd91612721e5151ef25f612c10c6530804325d4e012ea001b67068bcce19ad6ecc0638c18f30c318c420116412616c487001b653366692818e1063c43fc484589126116b2be1631671651666b7168169001e0706ae5a801afa07b07c724063999e1a901afe0733e436263c77407a06ad41e418e0063c019fa181b2e4207386bc13113a068d819e2066d0cd56d829d0860126a517420a04aed9989c01cc1a0aa831944201))) (cond (Nat.blt j 18) (cond (Nat.blt j 16) 0x1387d18ed2fc1c7c06785cbd6dc9982e990e011e5070f81c62edba54904b00c9654077254ca41dc95429072765d681c95d74b07257612c11230b15b126100d7425055ed7420904f807fd69c1a75146ed7210904a908c08066e9522822a0e522d131001ba5070a418671a90780b946947f47b43b061ac1bbb0678c183b00754270479d8b819a44b44ae62a066d01a267225aa3ec063907c48e41926581a72068d83f6a5a0100da960058b99988e819b6069005421204c8f1765d2812b95a01e2fda742904029d08c100a74250468c184793b6e90a41066097431804a0c7fc2e86126da5e82b048849e001fb431a80b046f089656e90e810e800dd02d71b5d0e81123d74e82b054ea08681271007c18e5c868126fd97e82b040067c41a255771a500c9652049bc5b81949c0036995012ca2419270629d53258e8106aeb136d8e81c4da63a058ee9ca81631a80b0520043100058c431504201008dcb009949983258c6011780064312048e09a07bc29c036a54010679d18717658e810c5310804c5908281064d1d0aa02c10ba743804006ad45b8b0c54218043150c60154ba72a05899c86a02c10019b8067d81ae206ae1ce0842811a7064210804186eedb8219048a5c954b82b0459cd165066e3176992814310c5430804c436210a048dc006cb9fc1090f91fd01b64065b0192e43e438064f819ee (cond (Nat.blt j 17) 0x14fc52223237422806cb07bd7e86941ae05a2498e5d4a8165ba42a05bd8319486013e6001c7206ba1290192e76c06ab819fe067b92b1458489a801ae40609063ac7fa1e41c1c7c060284dc0150c801264426d842109049918b0eace801b242600c888eb53f05f803b61cc1001ae406fa9da10c8f801abc3214a0064a81aaa067e819ea4a84120fe67c06b801820dbae86b04e9dfd46fc2e990a01071d9a101b76071e1fe97c05dc4d01ab63ef06c888985d85ccdb0c89ef81af632117817a1791ec8752109042e9d4a01019dc3fc31210ba5308055e0becefc006f8c1b65c3da62a043f01b6a5e842a157a81ab00613e9639742a0419f52322bac3d972a04365d4e016a132e002a594e011f34ed070b419257bd5633b806ac4de0da4bfffa10424136c001b6900feb85050f05c8006ee41aa906cd419b946f061fd3a539c1b754e5067a41a3b061bc9b818f9064ec3b41bb2061ed2bc6f52cc2b0506d848ac18ab6616650b13a40ca6538041b01a6a0b10752ba1a20c96308041c710076301042840070e418771b90a80e94af4ab061ad21f863f066d51ac187b4e54bf06795ccc193708183b5f90ad0699c19c0061d86e029c3a12b91a8187a4be067901a36064d8186a06cb840065430041bf7194ca410a9001bb1070d439418734754ab1b54a706cfc19b1467061dd3843f41be7067bc1867 0x418f1067ec19b106ad402dc80c1872b21b05ca431ddec51003620953108043f83698c601a6cb43a0698f2cac1431b20b0419f3007ac8e85e018f8001c3506ccc1c3d070ec1c7106aa41aa736218a063b5ed5eac5a51f4dac1ab7068d41ec1801bbf06e841b7d06ddc53e01a7073c509cccc3e81ae722a2e743ec9da76a071769ce810f12ba0076311040065ac1c39071b436e9da0133d7a66c1b7200c5434041b7300b5434041b760095434041b7906edc1d23070cc1a7f073068b41a3d06abdeb58cc584187b0639419b106a8403b6e14106f981c7a2a35b21a7cb5e84b076d7a12c15225244ee5e45be53a384fc39b176a52810699c7b08f8bf803f6e941c5d943a0421c06ac233c5d743a043a8c842ac2c829d3acc8cbc58ea0868143a821a065ae90e810e0001c212b622762112b96ba74a04af83ec1aa608bfcbf9b98adcbe8bb0300bf0aeb2e7a12c12ea001c6d5274726f36371381612bb06dcc325d460100531020596e9ce8117c731a80b050caa02c10c9731804dc1a84006fd81c7a4b47019f606899dd17f10f818ac12a4ac784fdaa0a06bb0182e070b81a3414de51ac4e039d086010751aa00ed747049c08dd9f84b403b610415a712e2371303f0001aec4a8064c9dc01ab20688819f24b061a1266a406ba0182828ec1ff87a0b07280190e5f8065d1ee01c307ac16a141c625a6)) (cond (Nat.blt j 19) 0x106bd032e99201954a73b047a4ee81c3206ab85d8bac5dc0068069ed7841d3106aac24395e76b72ed57f6bf06bc4006aa81bac063d01cf4075d80150c48106aac1ab5060acf8840cb74380402e9d0c1575064069d4006eb01aa606ea018f0073c01ab2060a0efc1c70071e01ab606bc802a18c810076321041db9074b8198186e06106032f412958ee10a81060a41b25241ba3062d402e1d541062c01b280728c187c062da8eb4b041ab363a852a05486102c160a873b42b04c981bb0317520a059b614ad02c1068b80007531304fc6e1cc4241076a41a390da8738058001b77161d6d0ac10629103c1c7706aa00069d41b77062fc1cbf06a85fdceb81c3f0719c1aa5071841c6d181af7064fc19ff67550fb0329d4e010da753807b729d2411fa0fdca9804bdd3f40068f01cf206be01c3a071881aa0069f01a7006dc818ba072e8014c40c1076901ced4210ad02c100b842307ae108241475067f81c6ddcaeb8b041b6b069f43729da01b87510907fad08241636da7eb4b04369d4601018e9d0a81075e5e998c6102c17670688e9d2e02c106ba019eceda8409041ae3462072fee1084241001a31742b80b041ae0067a0000b420304b2ea531720b05aec1b3b063e4193706af40073a41a7e46f06e9802190cc10da6438041af03e40a84318050bc36e996010dca658046a64b82b069932cac1 (cond (Nat.blt j 20) 0x100fca94041bacca8fe4b072a3ed2c1dca840905387ed084241078c1c86102c1a73b42b04183e0f80c951080769f90ac195a721a040071a01c6e565c5d873a0418b9677c5da83a07ad0842417a3001ba4074a81d28074f81b7442f0f316806a9818a20d3dc4b4df01cac071909e88e00076842c9b078a040d0b83c81877083b44b01afb072ac0072b81cb236b01907898010c8081068e02bc182e06b901b7406bb01deb060a01abc641de0075e13cc1ae006da0de01ae2628681d225e65e806ee81bac06ce0b94198fcdca18c9080cc432e50e013e906c84258c420136b62e0f906bf8c8110dc963804cc403258d016194ea06c12f937e606ec1ca30095310043a81af23f695a421a07693a0ac11c1b78c5db74a0717690e81c5dba4a07b6dc8241a43b72b040069bb727a12c1942b80b0432508601001ab206d881aae06ac085fc06bb02897816b81a6a39ae990ae02c1a72b80b0437194e012e0653a72b041ae2071c8006f841e01aab073f41b251617f106ab41b3d06a9698ee0ac1076a17c01aa80074203041aad581dee06afc255086011ab3875ac2c1b7206bf8aacc35bb81c3e4232f765a743a04b8c1ab9743b82b041c2a0964318047c96d74b065b2dd28106afd6840074f8fadaf81a62060d12985dc1b6053633dc5da74a045d7b69c8241001bb5075f4c5a3a73b82b041b68 0x46ce98ae06c1008077a01bec4e706dc81b6c241824071a07070e81baa06de9de8e84ea01cb26a2077881b20065c9b9069c1c6e0704f6567569072814cf27594e81332865b42b0403b69941c9db86a053d803f6e1415216af001b45dc006dbc1d2f06c27f001bec079a81aba072b04f07072d81e6806d91ff81b6a4bf30206ff01ba47b06325a6001e6706da41b637fd06fac1e6906ae41cab13b192f8b076fc1cb100421050426785b36ee5a406bd819ac5a7430062801bf606fd01bf2072a018ec66c074f41a13ec6b89f4f813f53f0076f0799c1ab7072a44e444bc078fc1b611ba2e50c1bf562f063ac1af596a742a04187e2b4001e6506ad41ca7137c5da84a052e41dba072b01e6206cf89cc9d568d4f1680021084c10f836b06ebff6084241c5db84a04af4036e08c112e0a7001c390b0071dc1c75060e41c7f77f066bc02590d0157706de0cddd98d840070dc1c7f072941ca90668c1b3d06efc1e3b076dc1da5062f418bb241beb06ddc1d212ba06d851a41a8a5b32dda725750ec1071c050c2b41836071f0cff25b50ec1001bbc078e01da218adc19c75b0161cf50ac1001ca0072881b3806ee95dd3063b01be85e885da83a0467b712454394006cd81e3406ee01d7eba4210904ac818803b691415aa00d432505cfc1c67062cc1be1073f41b316633ccd83f259601068d0021cc9c1))))) (cond (Nat.blt j 32) (cond (Nat.blt j 26) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x107d06f941c6907c061e40214c841781c721b707ac41eafdca832907b6a10a414018ae062c032550601470954a83b04c9d58988772a0824106cca8db2b04021c80c1edb21090418fa0b610192c2a00543108069cec86c11aa062891b8bb40074d418b5071070f5cc6082c1431820b06569cc6812a0062abb69cca41ba74329043e800619c1baf079f81a81c614b606b070dc1c6be87210906e1c84241ba72109048b5ab01c280eb953a72b05ffc5c10f83b12dc9a05c81cff2a106bac9e0aea5529cac1001941c29524070ac1deb06eb41baf06efc1d3b074e41d3506ba41901c77070ec1be71a04ff15afc642106a841aa52a70c9650804adc18fe954a82b04021c84c15c0074d41a71066ad3e4183d4f24e9001801d347c03b6e9014c1e23ba7421904183a074a81d2e074c0192806f881c7206e981ba806ee01c686b8c3d872a04ef4e0708d3bb2a36d2c100ca8450772a10641dca4219041e73963a42b0659690ac11eb06521080418f2063b1d4a106c1edb4109064e9d4a81a72b41b041972c3da72a040066801aee071bb1b61d6814e82b5001e7c06cb04b01bf200d06dd41b7706e9c1c37077b41bf306fc53b06074841cfd073e4c070fc1c2306ebd3eddfd5572dca8219041de672a2bb6a626e0c9530804eac18a7062d4182737547e079dc021c404106bc01aee13306fa99b81b62 0x1139001cb907f0e3072bc1abb061a41b01c6b1ec0c95408041a819819660668018f6075b81b81e41e9c981ca236106fa859c0070adced0b81f89f81c296f70fa0fc079841c69461067f41f4f0708d0065075cc1d6d072b449d9072dc1ca706495a0670fb0e10c186706a1ea0690649c18f552d0782e9725ba6310904cfc0070a5ce50b01f09f01c276f50f80fa078fc1c6743f067ec1ecd07084e063075c41d6b072ac4957079947e81cb50bf0a10729590768c7ec4dcc1f72ba1cc424106f731840b0468dbf7b2a10241071f3176d92810af06f8d90ee0ac1063ea9d2e0ac1a43b82b04ccc1bf806fb0b865690c6812bf0f9523240073f87bc1a4af83e1488193423b69d024106fa4cc00073f01e34070f01bfe72e434421071271067c01c032594a0106fd426148601581d3e1ee075d81bfa6e80eb0ed075901c7e0f8281e381ed072a018f6071a01c780b20f3163ba7320904196e9cc424113e1e90652b8063b13f1458c82810f195a821a042df6e08424100db826042d8036d0941b843109041bd5d00078bc7901c7f0a906b06fc41c6f063b4021cc8c13838819003b7284100a872605007bca8d42b0507914818b9064acd0e73a56a0c68119551756eeba7329043932a3ad2c1fca8429041bf1178318420a04007f071ac193734e062bc6dcbeb69fb52c147a63e062f80641c610718c1e23) (cond (Nat.blt j 24) 0x10ab071ec1cab074c59064b5b6791250042103077108424113206fbcf12216d0f40ae0f5ca8ed4b043ec032908c1381aa95be0f7066bdbb4f959965aa14a815b61ec16c2a8c6dba5a0694ed06c11c1a6ea75b42b041c790659c03fad1413b1006310205894ffc325842015aa96a521a040072981d3657d1ef175ca7d42b053ca4e9c8681001ea723c0f507b946e448438c1ce7071a43982f4493b6d082410f3071c81d32073916fc1c6a4a047977ac9dba6a041da9069a418eb07597276dda8163fdb7fe4b058a17ee996d0ac1d87e42b0436994e015b40f6075c97b03d0007b9c3e41cbd5b80718cb801f2e07cb01b290087521041fc1e78772061a81ca00b52b547846507c001a31063cc193963f16647096a853a041868538421a0772a10a41002841c75073a42bc3cc1cb75b2072e41c3b070f41cbf07d18e8b14f60ac1c53d42b048852e25aa0868123853c961a04599da44981aff068e5abc1d2d636001c36072d01f3f0083202041cc1dc8a41ec1db1079cc8a01c6f0738c2a43b41cb15ac070dc1f2d0768c1d7f23d5226765b1064c59cc1e6d767071d4aa84bc1804c42064b438448800ec072e03072814d369fa0ac12e21792310a0001ba2873eb2b04d911eba74290402e084c1070dffac84241001e6b220073dc2841cab070b4395f072c41f44941ca5281bed0b93a4e90868113b (cond (Nat.blt j 25) 0x163007bdc1d3d4be428066d419b14ab007432704196407ee85910c8ef52acfa8d8cdfdbb81e6a3b41e700fdba70403b690c100fea45059ac407df9acbe10842414be0720619b69fe12c13eb2a3077d4af4ad1a89685dfc04b66386bd077886ec0073acb0818bb001cea297e41cb206b90b070401eee2a316812a124072c01d2e06a884ec6984b41d419ea067a1080dc1a81d57a0735e10ed0ac532840b054c6102c100ba755041aa70eb0ca7318044065a53b42b0469019f57a5a94c6810038819f196a831a05b0020738419c193b1c4fc1d235fe07f7d7a01aa96a6075f40181ee4279072c01ce0074d04f84803e81d225fd074901ca6072a01df4077c0d6e7141f221311232cc287d81dfc5b3066f3b6d0ca415b34aa062fc1f41801aa76e3d87e43b041801da85fffe43209040081cbc074c04e81cfe5f9062b18901e81ef406c81af41dfa001ca172107afc9d01cbb074bc4e43ec3d41cfd5f8073fc1ca3069d41d2507ea8907dec1f79077bc1deb077942a0aa5b8881418ab5b95fd07da8197d065e4021cc8416be0be07ae1ec81ce00f51712f517317a0760b01ac077f03989d02ac6c00208414106e065073ac3bcbf15fc1cf70731ac063bd49b27690e8107f004d41c7d062dca8439072a3692c107da01df15a8065cd6a57dc0126160001eb726c072cc4c43cc3b41c79073dc1a6b 0x46b05a41f0b880075e06b01d7066b1680641f71ab079881eef6ccf01fee06d89785add007fb0bf19c019f0078e01bac066803369474101e36071e01f326230819ec2e206ee01ff2079c1fb0e3ab42e3b13ae06780f800075dc6ac1d6f66a1670631f61aa079841eee68cec1fed06d85781ad8f07facbed9bc19ef078dc1bab065ff1765ce81367472087ec1e22078d01a72071d81cf01ad46c46142a4e456e4e5678001b3f5be078941a7106ea41c33071d41f2f5bb963a81b0402a58d415f372d5ba07f94285e067b5fed3d50fc32d886010a15fd00b6521042d95b17b40360c941569db5e82b050fc187d10ae41ce74653f0611b11b41f393e80eb9658041d72eb9f87b05791798007f981e6400431020715360ec13a301517c078cc7a01b335b207b80c32d078a41b7d071a44e45f41d6163c0739c1d69241ce106eb41ba92b27f17f77fb7e12b337a33a4ea3fc079841e3f3be06784e82592a0ec13a40c964180579c19e11235b512454ba73a04036a5481732a80b041d68416320a05f84df31765928100d174078ac7801b2b5aa07ae043250789c1a3d131175074e58d01cbf0dfbdca81b3b061941c6d06c8c1e353ef66a067d52d1f8dba02e98c601168177077f86f40076dd2ccb172078a46f81b295a8077bc1eb600edb8304c881dfe078901a3a06dc81c3e17200edba1044b41d35))) (cond (Nat.blt j 29) (cond (Nat.blt j 27) 0x597290e81fea432906e90c82410e5b2a16816b133d6b013e070e41e3d00f07eb01bb807ab01c6606bb9ec83725960100dc96205c981d68062d80201d3d007075b00181dbf005077b00101df9004075d000c1ef900506a880101aa300307b800081ee1001d281be341f7e06fd81baa06b901abc079f81d62070e04067f81e2c06d98b52b098d1be98cc18b4001d2706be4c06fd41b2d077ec37240985318046f01aba074d81e7256a070a8a00a06af41d2b1bb06afc5f41ab906fcc1c6f07cb41d2507794707abc1ead07a9c5f019b7c3da82a041dfa06d88036a1881181d3f061d7fad08641065eb0f6d0a8107f9419af098210804da819b8069b068c01b5101ab917706aec1d3906c941dfb063c41ab306fb41cb307c9c1f75073fc1af1074bdbd86e078c7ac49019b1077d41b3dc9da86a054d05f8cc018a6c6da85a042d01979001efc1b2075f81f38075d99c45b81a81ef51fd1b106107ad81b68071f81bb2069e81e68078f8d89bb1d906629081dae064f9bb81e766a72e873507da91dc1cf6474062d1fd10ad1e41d3052947e5f55ba2419f606698007cdc500ba764041a07ec1ef37cd801ee81af078f01e6607fc01b6616c1b0075d19bc1cfa075f17954320674067d05060a81be0072a0183cfd873290419ef068c5ab5785ab02d41e396ae63a872a050b400651f807bc1c33d (cond (Nat.blt j 28) 0x10689c1a2d0da865806576a0e8123c078c767ae1a814e5b2dca8196cb42a0419400a0078841c2907bf4197907cc49cd4901ead06cfc1823074ec1abf07ebc1bed07ffc1db507bbc1c632a5421b10b049ec1964063f0cd01d72301be40c1a8cc5ba73cb1b041865741e2b001eae95ca43a061b290a8124037254810fdc9580437219601201e25dcfea8a0767a9da81ea7fb4b040074077d418f10793c1db77c18ed96ca42a065761ce810d96218041dfed9ea86a04006f06cb81d7c06df01e78071901e7a0dc6518052e41bb3dcea86a0773ae1a814b6063a4890c80006b0a1a81dec06de01fb817706ca81d7806fd01ee8065901c6007fa81da007ae81ebc07bf028683019ee066a01c2e54193232014bd565d96c44ef0985108048f41a2b0699c589bae90facac1064f1b001b75079c41f773756e8176071c41e750019c1f7606ed01c3c07f98372a1a012f806eaf29fad2c107bb01e70060b1972d028106abc1a65077c402d0804195da73a041d25a73cb2b04058180196106ba41be907af4193907bc4283d0a0fc62334e467339ca1972dca810c192465cb42a047263240741cea07081c86d02c1066ec1e6b01b06be81d6806da01e6406f901eb8064d01c30072b01f6a07ee81a380074210041e69066e41bfd063fd972d0e810dca85807fad0ca412e1062d372bad2c165ca73a043faa1601 0x41b77079cdf37c07bfddd85e41841801f2f001f6c00b843305e9a572e1281061e800f20e907cbc18bb729ce417780ca751807a10c824176f003a43943b8db0bb01e6b95ca73a041b6e55dfc1e3e061d01d28378525377003b028270648fb725ce41060b81f2a0039c3843a836d0860100dba440402e908c12f80cb421804032e51816b80b85ef47f00c96440538c186706b8596908681964b42b04b84ea145908281063981daa002f17079ec2ec3802dc025d944166273b6428226f3060941e620a3901de0313d53dc438b342c95900372a50106184eba7e84b05ef17b000b30bc0b74c28e1256060881e3f00edc95041e6806200db9520480759c19655e95ad76195b843a04906ce8d901e3695cb83a0418fd33e33677307b841ab925ce76a390ec173707bc20cad02c1002b02d41ff00a2e81db64eb4ed00b432504395cb43a04953807bc8cc5fd81e30063a81d381cdb41af2002a42c82b41eb30a2dc193d5e15a57390a08fb72a124106cc8cf01e2e063d8cbddb0ca41ab200e4325041ef70d965180765b90ec1001fe836572d0a8197cb43a05b4c1eea062c8ca59ec1e28060c800aa0a500edca5041db400dca9204006da01b6207dc81db2002981ef507cdc28a507ea01e27078841d61071ec1b650669c1ae5076cc182906cbc1eb706cedc3bf601aa706a8c1caf0a18c19f307b841e47)) (cond (Nat.blt j 30) 0x43f71960100dc950041ef2065b04063a373fae681ebaf87b040135325b29d28130d38f06cda5329ca812b6004fc4d8fa772ba1ec1576075e401390b413413d13800b4321041d3f073fc1fab7ddc01fed0a4e4f9cfb81829d72cec1082a4d004c84e84c44b41fa907fac3843725420106407b980259408163706ce4907ad41dbd073c418bf2c292172806cd5cd01921064fc8f437250e0156f37d3a00d9643804036591010d94318043650860106ca2532dca81721b80b04012713062307dfc1fe10a2a41d6f3ec56806de41b2d3cb077cc012f1260a6075c10a87076d01ce8062d9086e02c1432b80b05efc28a2063da572dd28195cb73a04dc558c8c16b81b283e17ac310e0de5cc6e02c12801200a01295fc075a90901ea65c1d683e5eb8432906e10c824153f0a08c1e340f13bc3bd2047a806c901b20a74cb2b0610ec86c1075f80124431517430a04e9a10ec82c10da7318041de40e1001b217a07a1003d81d83fc1ce2eda9539041e0186407a84286f37926206e06dfcc8c28f000dca96041e7a06be9df97f0806b0e7eb43209041e2907fe3ae1d4e4177907c91dec00f0071072ac1a2972d07dec036a114172b003d01eb30ef0f50f30f806f07f85dd01c8283b72c060f81e7b699ec6b5933c413441da5071cc19a3481f6f3290cb951804e3037254601241af777714e84193b09e (cond (Nat.blt j 31) 0x4282e67806ba001a81231a3060a01ffb0af1260a3bdf8018f207cbc283d0610a6c4282d0a0ac28290a09c1d2feda843905fa02979610f42bc27c2d8fedaa8506eb001aa0a5e0282b074f419a30a09c29af20406eac1b67060addbcfb81ae5073e41f270b8074d41fb3954cb3b041e66076b210acc2c106ccd7c800fe1a73f5a73b32b04598bdc1d3f076a41e6907c8e9d32cec106ec0369d0201005f85e83e868d0b82824074e828200a0881fe03f306ba001d0c8014692819a3065ac1e002dcc94100b7323041da306ae4907bdca081b712f507007bf41e25001fa417f062f8365506014257698e81079d81bb007bebb72082410788698f20ac1732b80b04784017907df83c01d622ed064801b6a07bd8b0a3d01b247f7079c81d7c0a1d418b8a64cb3b041ea50da641807fadd0a41daeb76a04016b07de45d1097b72a0e41066981cf807eb0ae41ab607bc0edd0e41d78074b01b30a64b83b04f8032990601062c0495ca63a04290ec9306dcc1e67095410804016e0dc954804ac818f006cf819722e1005a038c58c5905b1fa039828af7a007eec18b207bbc1ffd0a5ac0150c841074074b81b5fc8fedca82904fedd9818c28e3069941ee7077bc1d2374c07b089bc1b676666690750b807e78ee01ac0166160169076a9191cf16865729d281068fc1da3076841963065c403719501 0x171ff6e9d4ca4165ca8543b06f855d429d0c601779061a25d2e0ac177f075fd1f01f6397cb84a04388007eec6fc7904ed1bc28a7581b7d0a6d81db907d94ca029b4077dd77261818b74aa4ab0c1f610a4fc1b6900b8723041861079981eb00769828bf4a507bc01bc1b8007ee44e46f4784789accd51fa9572406dec1e67078941d7b065a5ec819e3066ac19e54a6436064cd2a802dd08c1111fffb2d0a414ac006e81fb61361bf6b046a0a288a45f9d272106de0307cf01e64078881d780659829a8061c5ebdb981a6a0678019a84a54a64a34334a7742b81b051f12a8007ed04d06f5ab8f077c91bd0077a880097536041b750a6b01def6fe0a4d402e1ccc1060e41e3e2ef0b70a2dd2a1d981e3407ba01bae7e8feb7319061cf2cac10b433506507cc0ffbb720864147c47fa64c82b04007eb46b06b44b46d8806dbc29a8076ac1f372fa07ce429a6077ac725be188818fc060f4297feda8219041b01d6e33146707cc81ba80a4bae1d4ca41060c83841fbd0a2c01ee1081df317e5ec4690af0b1078b418350b006eb401af07ea86cc6a44a86a850778b6a79dac106dac1da707cd57f81a42d81de7464063e01f330a68856f4238eda832905f9429a3a9653290428630a0c472f6064001fa61261ab1ad0076531041ffd1291280a3c5f88182a0b50c28ae07485ae57941fe7077a7b6e0ca41)))) (cond (Nat.blt j 37) (cond (Nat.blt j 34) (cond (Nat.blt j 33) 0x107fd839367ad9681580225229281ec1e3838b06f881dfe07eb0381cc1bdc18314ba077e81fa6077891acc0740065325043313c001950841060d0746b7bb07bc03f019f0008881ffd224226078078ec183a06efc1dfb07ea4b4b7077dc1fa3076fccad0079a42f5cb5bd01e670716f706fec1e61a72b81b041a22068803a01a2a00db6520403719581066993315329ca810bb466001b0182e5eb4ee007f08801c81e2f1772b9dac106ee01df407e882d9c99bb418274b0077c01f7c076e11843298c601079841ea30690a68c1852f0c8832990e014e5060a979d3a801f71fc17306e06ed429ee077c41f7d3600a7b01e2f0a2fd29c44c29bb65a873a05381385388207de0297606e819079f81dec07ba01dbe0a3dd2f41f280a70a6001ff11711f51f91fa6eb06506c060881bb3079fc1e3d076cc19a10778c19fb0678c19fd4be46e065ad389a752e1b4e6007bc5c07e41901ac1e280680fd0dc9538041e39067c41a41bb1078dc1e35078cc1f7507dbc19f9067cc19e1079f41db10a78594ee0ac143d6fe00cb652043ad2f42c036550e010954318042550c201a6cb74a0437150e0100d9654041c254b4067dfb720424106f901fba10287c5e893da62a0698b206c1001eed0bc43054cb72a0401e01e607f8428f107ce47905847a9c077fd1f0032a5c41078a81ba20a6ec1dbe07da8cb41938 0x41ff04fe181b3aa6cb52a041ef9521b40b04026a32c65ca42a041e2c46e06cd88d037298e01002263061ec00829ab003076a801428e50050a18001028b50030a8980082a2700283623a1b60a1908fc2c82c41bf87a1601e720a8bc1e342e507f802bc2a910a3c828e00a2f828bc07cf8806e882a201d3a949839c1a6006a8832d4860100b5321041e600e60e7065f02077d81fba3b207cd81c2e0ef008c88e06cc283323723c3828ef0a2e429fd0a2ec2b81e6f06fd42a2c1139c2bddf829c28bd141e3107ef4b882b01b7f5230e4068941a3d72a0ef541f3b0a2d418640ad00b8725051f41fb894da63a041ebf07fec1a6106b0bd2c1c2b284a800a0c08d48bc6c08e42ac1bf2078b81fba062d41e260aa2c28ec0a8a429028ba0095435042adde8af82a01b7b7260eb5b2069bc28b50a7e5107cdc28b107eec1e67061813a5a078a41fb507af41df147a94ca63a04037250810dc9418043f72520107fd402550481dcafe8b041c230608848819fb068e6572dca810620d9521804022b22f07a0a106fa01e2407ec81e3e068a01837079c140e64e045cd81e206fd07eb01de84714831d2897d5c7e333395cb64a04022922d07f07988186106f981e2207ec124be077f81faa07798cc97079c0391cd1bec1e6e07807cb81eae63907ab028ba0f0068c8993ca72a041f39066bc03724c81068894) (cond (Nat.blt j 35) 0x100b8c2848e8294af8e9d8cc1ea64e84bf06ed01b6a06cc36bb21a81dcfe86a0403fb21414ff068c41b6300eca650400a9a4af01f0ae42801d750097541042a7407abbae1c8241b87e42b041b36077f81de4068dc19764e0cadb86a04293f06c9559401d48041dcfb86a041afd0965208053d89e800710722af07422d0a58ca00da76404036a19010779c1db122e93a652a050f8192a0d85c01d5084107ac41ea314006f228072a2e1948641eb87219076bae1a81002a3606d06f2a62240690a4e8e0a9991dc28f4178009854104dc0036a1801641ea6077881efe07fb81d244ef0095422041fb713c0098426041d3e2b11819200759036a18e0110ab92863b42b041c6622593da82a042871009f818418fc06bf81b222c8d82870001eff33fa1c86410a088d00fea85041b270fea6380400601f72a00620a7ec2a3916b0a8dc1ff106a841a7b06a941aa700eb87304297636300da632052f41fab0a1a56ec1e7907bc428714e20095424044bca20292a0952108064f61ca81ba65219061cad06c193d652a07fad0424106be0041827633a0a7c4646934193e08f52707fe41f310768c19740a1e400a88172753390a7c04075901b6207c88b071f8a072d0700e0a7fd60a1e49d03698c20133700b7541041d6100ba7470401d884410a1fc1ce90da6218051886064dc01d484c10087524041d7a (cond (Nat.blt j 36) 0x419ab004c43b801365b3004d436d94e01004cc19fa004c90d001316bf004c01a33004bc36594e01004b418a8004a818e0004a48d001280629001290a65318040127066ac01260a653080401240669c012306998033b2a300ad819bb003e002ea1c4100ce0032e9901003d829c00f533e003d02b800f200ca76404033100cba5204033000cb95204032800a975104032600a96510400a3a0039d95410028e600a76510400a3909ac032600edb4304032500ecb430400be0b4002f402e9d14100be402a55041002aaa063002e95d400bf00a65340400bd060c400bc00965320400b84e2002aa27670028f756e002d0183f002c5f9c00b400543020400b12680b32f10ad0aaa92ec29380aaa1c101e2407bb01e2853507ff81da607c5302a52a600dca660568428730ca8638041b6c0694f4002a790ae2ec2ee2652e90b0641bc2a690a9cc1db3065dc1d77076942aa74b80a4d520aa958f8ec880aaf828fd069a850a8bc185517a0768c1fa5077dd5e7adc8424107fe828f000eba650419ea066d0abad9790ac152a06699406cd800ac0a62ea2e50a826163a14eb81d73078b429e657b07fdd5d484a2071cc6176feb7409041de40679c32dd4a010029c2a428cb9cb882948f98dc032a19013aa0a9fd2c0292d43b2429e2655dc1ff307b955c54a8447e071bc29948601171078077821edd4a81 0x1011ac1b22011d41c6e011d09d80473dceba6a0403e81e4011c08b1090022b42000f94be803e4071b80228071ec03e2daec85a04043f06adc046843300ef9b8803bd6fb0088c1cec011901cef0118f72ba12c100ee018e4007e8e9003b6da6e84b04043995cba4a0401f5074d80430075a4042f521010b81a6e007e50b65a994e81010ac1b6500eaf69facac100ea549403a8da8e42b0401e9534007b179801ec4a8007ae14ed0ac1007a5d4ed0ac100ffd68c03fd068c001e53fd061c803fb5ab00fec78e54e90ac100fec1a7900fea4ea14a8100fe05b403f706aa403f606ce803f593a642a0401b9076c401b806bd801b706bb401b1a74b81b0401af5a1006ba9d2c86c1006b1ab003f1079c803f036000fbc1e7800fb99e003eb1a7062a403ea07a8c036207a9803eaedca6490403e8edc954904033d07aec03e307bd0033b07bdc01a107c8803e207dec03e127800f801fa100effb729ca4100ef41fa000ccd4800332065d003b007edc017707ee0032feda63290401751701ef005c81ff400ed01ff700ecfb72a064100ec41ffc00ec0282900c987ec0168eba72190403aaedb421904016452a00ea4282e00ea0283500bf998803a60a1a402fceda82090402faeda420904013bba7420904037f0a1c8037e1b000ded49c01364f200dd81aec00dd58940135334004cd8a80373060f00373))) (cond (Nat.blt j 40) (cond (Nat.blt j 38) 0x127926c0c1ebb01306eedb901e40076ae9b2dd6811210b47630aae000fa1c6c85b85b42986b85d81c02b23142a390b0dc3c4036e19811690831f206b22207dc02972074d81fe41620a7a1b802abe1f006ee41ba31f106dd81d26074808911f85a000b0d41b828ab0a69c1e290aed81a829e71223655b20698c1b5b981e7f006a478c192206ef41eb806181b941a3c06989c005a41b02c2d1721aa0a216a0f60f11a60e80f7142c29062b81ba0101af508192107addb91cfc1a61005a01ac5a428a40a2801cea070f84f800b1b46e091790a8cc399d1230f5076cc3d05a059c1a82c2b1c306df82070c9be828a3078c41ce71660019e41006c196d070ec4ec1841ce71a807eef9d4842410aad8065b842a045841ce275c078881cfa06db000acf500b2073845801e2b652b81b048cc8d000b19c6dc2af51661b00b0a42c271ab1be1b2a63b42b07ae98ca410f50a29c28ff0f00a6e45d5bc088c2550820133d075e01f600a7b802d085414b0009742605ac002d040c106312a182b3509721080488c29220a8a8f130463a72cb1b0767b29a8193da72a042a6f002c3c1ac0aba82c3a73f67606dfc4742a2407ec01d68074802aa612b501ba1704c01b6b23b009851e15a4047a4775fe00fdd8c002396bb00fd5c8c047d73c011e11e88dc1936011ec1bfe011e81c35011e5ca8047807184047733a (cond (Nat.blt j 39) 0x10729c02e10881069dc0064fc1a77165166063d06c91f04f428ef0a9ec00b4b46f42baa0b90b7243904806c48901d240fd9538042c71075ef67fa1a810abd828e4069cc1bff004f82ba90b1dc28ef07ee44c0193b0a89c788297752016f0a8f41d73075dc20ac075c46b81c28077a5c9c00a0982af40ae982ae40a8d09fc1daa0a5d06e01b6f0018c2f130b1d42c290a6cc28ed0a0941fb712e0abec2af30a8942b47808901bf61631a80a8ec2921202b25347187c41d71075d42c430a90a8cc6941da996d873a046cc1bbf7cabdba800ba075b7657ad2c12e695ca42a05b9c1bf806df86d029bb06fdc06f87a706fdc1bf61b300d0b1c44a029c68802e995c1184902c2207ec029fe07e981e41ffe0b0f829ac0abd01bef5fd1b81a2079c16cc1e740ac801bb90ca8538045d65b6a16810e495ca72a042a292bfd9eb85a04007fe42c390a69c2aef06fa97e01ded0fe174076c41fa900ca873044bd2bc5c41f7e0bf85cb72a0428037294e010da521806972dca810110ff0a9a42a671a82c1de90a3841de307ff43e03d829f30a98c1f7b13206e16f1c6142b2d6f3693d84a98ec1db5076bc688e0a6cc1a6f6f2a63b21b058e9c86811355bc3bf0b10da74380400a98c3f47a02a82a41e849c3adcf02ac2dc1dab126003c42a3e0a9883f1df47b830aca079c2a42b41e41edcedb982d800fd7ae 0x12220aaa4dac0325d54113c2680097532046c83e01aea001ffe07af8394198016513d36707ff439000a80b1c05d81982bec0afa930b111da830b4a04f15942c6e0a6b8286a07ff05cc1e3e0ace02a6a2251e922416f13407fc82aa02b72eb96cb75a041faf1f02b84ba2e60ac9c1efb2b7002985d02c6e0640afa91963b42b05d9c2be707ae42abb17513a087e46001e38965b42b041e271686e01a896cb85a0614ad06c101e0af90b07af82a47a440ac8367adda81074ec2ca91c5c41e310a1acb885902a6107eb42ab1feb721904dc4021b0aefc1f45acca24f2d0a811a10ee105b97ccd9002594901a62b41b041b78002bbb07ab42aaf1f00ae074fc79402d908c11321bd0b42108046f86f44b858c3fc6cc2f090aaa44f01cb307c06a900502bb80761641f922b16f482aae0aab04a87b42ac1d3c1bb1e26c90abd82a664ff077e87a88e44065b01aa40a4b0492552dcac10a497ae950a411a516a1ba0a8d81f3877d0bc3b4002bb50c2aa51381750789590ae06c11b91b812c13e0e91ae20016a0aecc2c7f0a6a44a830b0882b82a331af52c077bc3803844a5ebc28c1c3306df210ac42c10a01a7009d8282d06de82aff001b84f0c282aa41e50a3074d06cd31ba0aec04887c488c7194a42a300affee97a12c12370a0e7ad9086411b31be1261381a8082a7e2730a0a81b770abf00130)) (cond (Nat.blt j 41) 0x1262060b4021081417b107e906302b70082b221c183406184280069b2632b523122d22b0b1f86d07f07c41d2b16a1b31ae06bf08161164060b41c370084101048982476072855981c6b002c2f06fe03fe9cb206c1002c7c161060c01af8a7cb84a041d26017495244986bc7b05948d0a908f48e84802be5060d81c7a7f027c1b1060b83f42cf71640abed8e9d4a81060947d46b290ae02c1084f4506aac1f6506fc80588bc2aa8129d9eba6a0418e82270ad941af237013833293ca42a041c610b0981c77004e41af006a9c1cff0b0943c83f724e011ea36c0023d1348dc6bc6d82d2f07c949fc8bc3b02bbd63577d1aa0101850abe042361a61b513c17022b0fc9538058cf27f6da810f80020abcc2ab937b489e5313912a1b717b00f0b3b829660a1f82830079a82b740adb02a7e0f727d37a4f80a5e85e05b82afe0adf81ef076407f071d41de8231179071d02a380051ac0040b4880149c40148900107f00106a00147d00108b800c7ec0082ca000a1020b38c293b0a1cc2825078fc2b690ad842a730ec27236f4ed0a5bc5b458c2af30adcc1ee5739074071a81dbd22616e071a42a2d0090ab9820aab0db8526c184b03f46a85b800ab948982ae7208943a8690287b13f1f6067ec8b81d770ade45dc2931168002bf01850ab982ae42250e3088901d7a1741f912a002bef1440ab8c2d72 (cond (Nat.blt j 42) 0x1181b710a9a5fd01b6112573c001f41f0a8d626e2f82742c27f306dc0e07d9000a007d103082b632320a9a429b707ea4491f23707cfc1b3f73b6be1231b3001e81f01c41f98e9d06810a74208049dc8ec8c08881d6a07fa82dac07cf829ac00542000418e613816b077a4cb12dc2b6f5a4741b80b050925769d2810054100041b38071812bc1be465a721a046b400730722ee26a26427927c3031ed1fc0759068c2e10820107cdc6b81b65073a5fa0186507eec5f01b34009dc9e8a0acf81982b3c0ace0fe427e711dec8c93073a0ad85d8186407a90006c06f06d8c02d508c107cc84f48d0006b06f682b3507edd8e10868107cf07f52c87f07ec8c88a18ea10681079fc78e106c82c1060f81c68001ac2b377df848fc2b351ef060c0afc31fb2c1eb3215420a0478c7001a42b35548ec20afe5ee4300adc3c05e02b2e0b48878400672300accd32392376c2b311eb2bb060b1780b0b4845a92e08a87808b82b2d1ac37623b7bd15c94182d109b018227bc07ebc3b5ed69f2d0a81228077d2086d02c1071a418b217e002b3061ee82b2a165077079f08987c4182d060ac18330aee81fa8060b1ee400042104043080072079e47b800630b0d8a849a08f42983fae1a015265ae0adccdf81e07e0cc04881bfe0097524042ba2060b40741856d88982b29248bc8b510ac9c5b41ca22ac26523a 0x1003084941d43c400cbf400c2c3300334a102f801070703e1004068061c800cbbc00d10a088010e07fdc010b6690030b3b40082cee001901b4d0710ea7db0693c1d3c17362232a42e62042f0749b67ae968196dca5a042b770030650da852804011a26a32dd6810030b88800db22d00206807ed000c9e0008a8c0081941ef70022b900206226301239471579740189330ae04060f062ee2eb074f01d33081d2d060881cf73e75f11e85f30638d7c8070d0e96418514c3060ec52e20b50afe5090bb41ce10b2ec4d41ca493db42a05088ac48e407ccc820b2ec3b81fe100a3916923de0b7265b29d6815fe0ad942de100ca87504ac81d277350c2062f41fa807eb02c3813a2ae1fe13c13d3fa017382d1954d0c1d261e1133002314074a9f9cb9c1d2b0020b0cc01580a8b8018ac401d30a2e001c9b401ccb40248c80282e86b40246900202b2a0080afdc01c2bfe0060b59c0301ef200b07be40288b402428b50080a48801c29e90060a9900142aad0040b48800c2d6d0020b5b800adc420b0d4bd1e1b52771ff002b700879dd22d276002941e028d7f1b0adbd92ab2a8149d45d07f48b01ce807dec5881b754a57f8063c03263eb84219041cf81b1061cc00a322a07de45c85a41b631bceb821090400a107f2a45c2b6b088a05c87ec8a81f77))))))

theorem ok : empty (outer blk 43 700 44 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_case1Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 43 700 44 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1144 : CC8.value h 1144 = h 4 7 8 := CC8.value_turn h 4 7 8
    have v1146 : CC8.value h 1146 = h 4 7 10 := CC8.value_turn h 4 7 10
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2219 : CC8.value h 2219 = h 8 10 11 := CC8.value_turn h 8 10 11
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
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
        exists_eq_left, v18, v291, v564]
      cases h 0 1 2 <;> cases h 1 2 3 <;> cases h 2 3 4 <;> decide
    · revert hr
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021, v3294, v3567]
      cases h 11 12 13 <;> cases h 12 13 14 <;> cases h 13 14 15 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110, v2475]
      cases h 4 5 6 <;> cases h 9 10 11 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110]
      cases h 4 5 6 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291, v3021]
      cases h 1 2 3 <;> cases h 11 12 13 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2219, v1146]
      cases h 8 10 11 <;> cases h 4 7 10 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2219]
      cases h 8 10 11 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1144]
      cases h 4 7 8 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3567]
      cases h 13 14 15 <;> decide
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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,false)],[(291,false),(3021,false)],[(291,true)],[(2219,false),(1146,false)],[(2219,false)],[(1144,false)],[(3567,false)]]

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
  (cond (Nat.blt j 21) (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1004e40372d9c1004e802ea588101100d97640403c0325d90100d00b976404007b00c876004007900b876004007700a876204007500a87600400730b800987640400710b6009876204012600ba9520400b200987560400b000987540400fd00dcb430400fe00ba9460400ef00ba8470400ed00ba8450400eb00ba8430400ec00f87450400ea00e87450400e800d87450400e600d87430400e400c87430400e200b87450400e000b87430400be00b87410400bc00a87450400ba00a874304028035d904100800a764104018025d90410032400c60025400af000000f04021d9101002b0021d9041002a8021d5041002cc02d950c1002c402d95041002bc029950c1002b402995041002ac025950c1002a4025950410029c01d950410029002ea4c81001d402ea0cc100e0098736040074008743704007200874350400700087433040079006543504006900ba823040000001f040261c9010019c021d09c100194021d09410018c021d08c101e00ba8130407c021d04c1001a0019505c100198019504c10018401cc848101f007321004074018c850101b006321204064018c8401017005321404054014c8481013005321004044010c848100f0043210040000009f0402ea00c10000002bc100874030401c00c840810000002fc10c00000fc10000001fc1000006f040000005f04000013c1 0x402730cba93804026b0edc63804026f0ba96380401b61fb09876380402650edc5380402690ba95380401f5098753804013c09865380402630ba94380401aa1ef09876280401ed09875280401a61eb09876180401e9098751804013009865180402370ba93180401e309873180401e10987218040128098621804022d0cb321804022b0ba32180402290b932180402270c832180402250a8321804022309832180402210b732180401ff0a732180401fd09732180401fb08732180401f90c632180401f70b632180401f50a632180401f309632180401f10c532180401ef0b532180401ed09532180401eb06532180401e909432180401e708432180401e507432180401e306432180401e1054321804012a16f098760804016d098730804016b09872080401b90b321080401b709321080401b507321080401b306321080401b105321080401af04321080401aa00fedb50401aa00edcb10401a800dcba70401a600dcba50401a400dcba304017f00edc940401a000dcb9504017e00dcb9304017f00dba9404017d00cba9404017b00cba9204017900cba9004017200fed8504016f00edc8404016600eba8304016400dba8504016200dba8304016000cba8504013e00cba83040084004ec5a002ea6101004e402ea6041005840372ddc1004fc0372dcc1004cc02ea1dc1004c402ea1d41) (cond (Nat.blt j 3) 0x7fb6d024100e93fb61024100e8bfb5d0241002f76a5d024100de7f61d024100ddf721d024100dd7ee1d024100dcf6e1d024100dc4dbaea1d024100dd3fb6cc24100dcbfb60c24100dc3fb6c824100dbbfb60824100dbb72e0824100d8b6ea0824100da3fb50824100da372d0824100cf2ea10824100cf7e1d0824100cef61d0824100ce6e1d0824100cf3fb4c824100cd61d0c824100ce3fb6c424100cdbfb60424100cdb72e0424100ccbfb50424100cafe1d0424100ca761d0424100c9ee1d0424100c961d0c424100ca3fb484241003afdd8842410028dd948424100bf61d08424100bfc3b72a60100c8c3faea60100c843b6ea60100bfc3f2ea60100bf43b2ea60100bd43b729a0100bcc3b725a0100bdc3eea5a0100bd436ea5a0100bcc32ea5a0100bac3b721a0100ba43b71da01007983b25da010079032e5da0100788ba42ea5da01008c03b61da01008b83b21da01008b036e1da01008a832e1da01008a036a1da010089832a1da01008909a43661da010088899c3261da0100ac43b72560100ad43eea560100acc3aea560100ac436ea560100abc32ea560100a9c3b72160100a943b71960100aa42ea59601007c08d4261d9601009fc3b72520100a8c3eea520100a8432ea5201009fc2ea59201009dc3b715201009d43b724e01009e43eea4e01009dc3aea4e01009d436ea4e01 (cond (Nat.blt j 4) 0x1fedb4390404bafed84390404b0dba84390404b1fd874390404af4acba874390404b4dcb54390403fcd8754390403fab8754390404b2a9654390404b0d8654390404ae227d7654390404a6fedb82904047c4a6dcba8290404a4dcba7290404a2dcb97290401bbdca972904047cfedb42904047afeda429040478fed8429040478dcb842904046cdba8429040472fed74290401adda97429040469fe87429040467fd87429040465dc87429040463fb87429040461db8742904043f43cba874290403aed8754290403acb875429040464a965429040462d86542904043afedb329040438fed8329040438dcb832904042cdba8329040432fed732904016dda97329040426ba8732904042edcb6329040422ba86329040420ba853290401a5d7653290401a3b765329040422fed43290403f8ba843290403f9f8743290403f7d8743290403f5b8743290403fe17776543290403f6fedb8190403ec3f6dcba8190403f2fedb4190403f0fed84190403e93e6ba87419040338b8754190403ecdcb63190403e8fed43190403e1d8743190403e4fedb2190403e2fed82190403e2dcb82190403b6dba82190400f9da972190403b2ba872190403b8fed42190403b8dcb42190403acba842190403adf8742190403abd8742190403a9b8742190402f7d8642190403aafedb8090403a03aadcba8090403a6 0x405e5874b20b040325974a80b040323972a80b0405bf742830b0405bd743820b0405bb741820b0405b9743810b0405b7742810b04037f621740b040371631720b040335657430a04036d637520a040331657210a040369637210a0405a65aefedba890405a4fecba890404675aafedb9890405a8fedb84904057e5a8dcba8490405a4fedb7490405a2feda7490405a2dcba7490405a0dcb97490402b9dca974904057557afed8749040573fec8749040571578dcb874904056fdca874904056d56afba874904056b568eba8749040569566dba8749040567564cba874904056cdcba64904056adcb96490404b1566fed86490404af566dcb86490404ad53aeba86490404ab538dba86490404a9536cba864904053cfedb54904053cdcb95490404a2538fed85490404a0dca854904047e52cdba854904047e532fed754904047cdca754904047adba7549040478fd87549040476dc87549040474fb87549040472db875490404704fcba87549040528524dcb6549040526dca6549040524dba6549040522cba6549040520dc965490404feda965490404fcfd865490404fadc865490404f8db865490404f64e8ba865490404f426dfd765490404f226bdc765490404f0269ba765490404e8fedb8390404be4e8dcba839040221dca97390404e4dcb96390404e2dcb95390404b6ba865390404bc))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x72eb60ec101c8b2e760ec101c832df60ec101bfb2eb50ec101bf32e750ec101beb2db50ec101be32d750ec1011cdd9750ec101be1952e0ec101ba2a1ed0ec1011b5d96d0ec1011add96a0ec10109e5d2a0ec101bb9952a0ec101bb19529cec10118dd9690ec100ffe5ea14e8101b9995260ec1019c59661ce8101ade1d3b4ac101ad61d36cac101aeb2e360ac101ae32df60ac100fc6a5f60ac1010c5d9750ac1011a5d8f50ac101aa61d34cac101ac9952e0ac101a8aa1ed0ac101a82a1ad0ac101095d96d0ac1019fe1d2d0ac1019eaa0ed0ac1010e5d8ed0ac1019e61d2ccac100ee65d2a0ac101a81952a0ac100ed65cea0ac1019f19529cac100ec65ce90ac100ebe5ea10a81019d995260ac1018859661ca81017fd8e61ca81017f54e61ca8100f9d94dd0ac1019b0f95951ccac1018fe1d3486c100fedd8f486c101999952e06c1018e61d2d06c1018d2a0ad06c100ee5d96c86c1018ce1d2c86c1018baa2d0868100dc65d2a06c100dbe5cea06c100db65caa06c1018c5968c8681018c9952606c101895d0e086c1015cd90e086c1018a5d60c86810189d7fdd20c868100e8594dd06c101898dfd951c86c100df594dc86c1015a590dc86c100de595d0c68100ec58dd0c68100ebd8dd4868100dcd95d0868100ead8dd08681017ccdbd95cc8681017c549cc8681017bd7c9518c8681 0x101e92eb61da8101e8b2761da8101e82e761da8101dfaa761da8101df2eb21da8101deae721da8101de2a721da8100182acbad85b040060a32e7616c1001826cbda75a0407fde87fd4b0407fbc87fd4b0407f9b87fd4b0407fcedafb4b0407faed8fb4b0407f8ed7fb4b0407f1d87fb4b0407efa87fb4b0407f2edbf84b0407f0edaf84b0407eeedfb84a040529a97ed4b0407e5c87ed4b0407e3b87ed4b040732875ed4b0407ea865ed4b04052fc98db4b0407bbc87db4b0407b9a87db4b040728c75db4b040726a75db4b040724875db4b0407bcc65db4b0407baa65db4b0407b8965db4b0407b6865db4b0407b452d765db4b0404f9c98da4b0407accbad84b0407aacb9d84b0407a8cb7d84b0404e1a97d84b0407a4cb5d84b0406ecb75d84b0406eaa75d84b0407a2c65d84b0407a0b65d84b04077ea65d84b04077187dba4a04076f87db94a04076d87db84a04077665db74a040770cbda74a0406b8975cb4b040770965cb4b04076e865cb4b04076c965ca4b04076a65cba4a04076865cb74a04073b738a87ba4b0406aaa75b84b040762a65b84b040760965b84b04073e4b7765b84b04073172ea87b74b04073973a65ba94a04073865ba74a04073665b974a04067a46b975a84b040732965a84b0407304a9765a84b04072e965a74b040721874db3b04072a654db3b040724) (cond (Nat.blt j 8) 0x16e30076421042e590a016b300b9634047c2a5bb52c16f5243faa4e012b21ddb3610842410025d08601063ad40bd060a96bd4bc036108c12201fe1fc72a7226f02ae639742a064ea10a810b9653805aa43b6a4e013fa01f890bc3942d4dcdc8529c49c984e5a901eb51b002a608c17655f37690feca38043fb29a010feca9804fb11b90a0dc1bc8c6880be0e20ba6528042e994e010ba6518059949ed965c8681653982b0761c8424173801ced7a5cfd79db47b0fb09742080401d0c80157b4e1ca3d42b04799ae807375e573b5e35d9b598d8c57bf2a750ec1dca94390772a54e410b4ca9d76b05bddbcd2dd2ed9f43ccfa43fb21a010018bf062ebb7eea6810018bdecfba9a040062bbaebf62c10018b4edafb8b040062aaebfb22810018a8cbaed8b04076bcb9ed8b04076aca9ed8b040062a418a2baedc8a0405f5c9eda8a040763062a32e7722c100187c0629b2eb6e2c100187a062932eb6a2c10018a0edafb7b040061fbb6fe1ec100187cedaf87b040061ebb67e1ec100187acbad87b040061e32e761ec1001874edaf76b040061cbb7ee9a81001870edfb86a040061bbb7ea1a8101ee8186cedf876a0407b8baf876a0407b6dbe876a0407b4cae876a0407b2d9e876a040061932eb61ac1001862cb9d86b040061832eb5dac100183ecb9d76b0407a8060f32f61da8101e9b2b61da81 (cond (Nat.blt j 9) 0x1d8731090545cc82810b9731804cb8006685fd42855e4016a062dd2882b1485d02c1659842a042d94860100196a07e44fe93f09d01a4280199fc0eb02a00060f059418b23f9271212e53ed7dcd4212b53233b70b9753805ef06065a0f07c089c819c1f8191fb8ea82980163062c11edbe491b157b00d843304a9196610e81077074531740b040060d93d4bf52ccabcfcc02a610c15a4064f8e98e805963a81b058e610a810fea968042806a56f4072a0762685ac0a227e32c7a801cad0c4186c0fea768044e11c0fb13b97a83a10881bd7894a160b96308042e58c60172626407e0df90190842015732472007367260076311058b419230a8007621104db0db81aa58aa02c1006320104b0076431042e590e01964a82b04c59082810b5310806d721ce81b5c743a061cf486c1c74ed2b058e40564007431704b6314ad0b54108040061c93ad6b57f418f300b965604186f3b64764b845ae02e59460196a873a065aa10e81963a82b04da361cc82417a736b0b9541804653a0543208052b6552a0ec1a9ed76a043faa56010025d0c60196a743a0610f486c1a74ed2b0589407e946600a98330529dd2bb26b054210805db01954b82e5d0e01292a42d94c6011d8e5c8681315420a042d8c4201003a818374223818f853e3464018ec7747300b9621804b00b6534065aa10a81659743a059f00 0x42594c201096531804183a1f663ba42a058ee9ca817b2258edd0a812a10cb7538054dd0828107a42a810a05086a02c16ed061bc1b24f2dca81b72d81b040742a81b05d0aa02c10f50f9721a80b04258c420163a821a058edc8681638b74d82b04d8c32dd0e01019cd5fd4f4caa1028163a842a042f4258c8201011e49bd5ed4e610a81753842b05eb6a761d6810018ac7b70619418a74ab063903b6dda01062bd4883fb1da015277eb0e36f10628dbbc58c187f0fecb38043fb2d6010fecb68043fb2e6011af46f00eda85043e403b2a1c113b0f706900fea85046065bd7a8021cc9c1060e41827060944814ccc94f942a1d85ade592a0ec10076411042e59060100187e7791a7063d018634bf43b2b306a53d63907907a4019a75f700b963605ee8a4e62b40fec96805dd43b6a5a01069372099f98b8d882cc00668c3a4fad0fffa1086410e47f25fa12c1060b41825b3c972a04dc97f82d94c201537210a040063a9ccc2e594a010e4070006542104336d0609dfa6d72a4e813e20bc0e100197907c0636235690aa06600186f7f0178063954b83910b018ce1028c372e07a07b4c295ef9aaadb1d0e81071005d92b8d802c42a42bdef02b02f02ad9c00061b0b175063892b50a4a85852b6274313333e70b97518042e5d4a0140e729294dd086813b80a50b6510804bb51005310207610c8241)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x117d1c62039df254d908681001987a72d81b042ae4ee9ca817bf064b40061e05e02e9d0e010cb643804386d9360ac11780018f2474069c9db9be85001cc18f91838ddb5be58ea0828195ba63a042069bc00087203041ad2e514ff011b93881928063b02d0c07a014eca8c3b6e560137a27a67c00ba630041bc32d942010cb65180432d94e010edb6580402994c41b6d873a06db610e810e80c19018c18ea4644b8063f818e20aa95ba43a041bc04ba53027050eb0873c6e8794ea086814a910e4af95b743a04184254c4201002e9d02010ba7418056010062cd2de5ae9ce8196b743a05ccaa02c1a73d82b04452db69d281506416320a04006785a062f818bc954b73b06d9360ec14032d90601641a80b0400cb7418041fc32dd02011c19ed8f60ac1062912a25b2dce8100c96540432550601954b83b045062c8e01c85ab5d2a082814ae00872130656e9d28146c0954108040b74d83b041c52cd1bdbeda9d0c6082c143a820a041b41b25ae90e8100dcc02e9940133206298fa9d0ea0ac15996e10e81653a82b0596dd0e8165ba43a040210c941062c018742b800a4325050caa02c16833e006412d67a43a821a0407fe2ba0cb7518044f119425908601009651204259442010c965180725b612c10dc95180545d082810ac95cb73a04021080c1b73d82b05b8402ae4b400965340432594e01 0x10ecb768051c819724f85f6336241ae35ea060460071066a13d13f9be0fa8fb94edd0a810ecb538040068a819eb5bf15ba49fd79c408af57cdbd534fb06e0003fb2d0117d0019320689c19e85bc0edb968041a325796e54f127b5e37e15691fe069f0fbcfb418a732f2f17c2e03b2d960122d7c19f60cb62180432d8c601061796d08c42e8f308f802e5d1010b97418046fc19552e5ce8100742110419a41207640640770b94318041cdcc6082c1943a82b06db69ce817f000a954504b852a43b6a56010018792e5065274659821a06e5f60ac177702db610a816b37af212ececc32e5ce015627c4d3e1084241b6da42a04d90000b96520596e5ce81232b97d84b040067b018f700743270401d084c11e106bcd4b56ccbcc8fc0372d8013b23b000cb654041e83fb196010cb5418055dc373a821a0567660b5002e9c86015ac00a74350552e9ce810659860064312058643982b055a832e5920153b2ab0b972180407215a52e54f552373dfe821090418428418adb65d281da7e82b04319086012a1c6ed94a0650f60ac1062ec4cbeda9a044ec32e596013eb00b9aa5360ac1061c5965086810019375792b90cb63080401d8c0414f173a820a05cc6a02c17a10710dd0ea06c14f2071440054310804010c408154cb63a043150420100193c064883b252e9ce8100a7325040061f418fb47d) (cond (Nat.blt j 13) 0x12a2068b01d84b81c0781c6cd800069e18d52b5984d948f88b8e84032e59410616f42b07362ec060c81960064d93e819fc0b90fd06cbd20bb00752110559dd850c50ddf352952a41ed4f50d596e50e810e1067c001d4c8c153f232188b02e50860106531080650aa02c1317420a040068c1891ef8182a942a81b054ee50a8163b942a053067fc6b41eed7690a813be001a6a51885ee402a604c1068a97f98c8dc83f03f83ec18196604281b63d81b041874001a667252bb064bdb8c9fc19254e9067ac2a18bcccc1a2d417f588c8c81a275fb7b506084dbc1b6d57957763b972a041b70067e019b20621ac00c64340490f70cb6528043e0032d948106c659841a054dadb65ce81b6da72a041e5f81ecbe1c8424132506a3270aa0b974280429c187e0a80ab065880068f17e51c5894ca47cc029d49412211489c19fc5f03267f646c06e46e066d96d86b091fc0a70edb538057eed769ca813780cb5218040068ddad0197876263c069cd8d0ce0a5f446c2236203226f67a63602d30ecb638051ed19c197b521143b2e5a0106732246c0684681fb1c19b05681a6753a82b054ee5ca811b9257d0dc806af065cdcf51cc38c196d067cd79d8dc1a6e62f333146a01a2d73f5fb2fd63d36d2f15ef6f17a17ed00ba960045f8036e10c13e90bf01bb9ab0197073a634069ad8b0cc002e9d801 (cond (Nat.blt j 14) 0x41a682600ba753805d6a10a8109752080425d4860152a840a046069ec1a77639752a064ee94a810cb9638043b6e4e013f5001bff6ac3ec6ee66c521840b042fedb614a81019f53d41aa16756a93e93ad2a60630be54600b6535052a2db61d6810065312041830753841b04006aec19b6064e82959c9a90f91e00cb632043fb18e013419fe069e99b8e0b7068a04ace999d8a95af81af577832e060a01c4187400a9803045ac5b0b5eb383b69da0112300da97104fa419af065fc1975639840a058e604281639820a056a98c6602c15e932f061c418bf0629c4a41a67471643981b041d01d44dcde818f264b972a043f83e419b50fa943d81b040066a419b976d4402dd8c41067c95e01a6e6620edb638059d4ed42a83f8de56069cc1d998cddd9a5fec1867069f4a903c18fc2a55f5ddc2e0384b9c03b40e413f069b1981da9fe96f84069881a607f65a60790cb5438055c41c4b946adfbed769d28137001fdd6ecec4384199d9d5cc1a6963d0618c18e71ef0711262429418e5631621a80b04dd988ad7698a812e106a0edb548043901b7e063982981a01a2a36c43b972a051e43b6d0e010cb421806d3698a8102db61ca8106106236601bec19bf7a94e1066edaa4eed99ce9c8068635068fd8cd8ed9d5cf5fb4183900b9632040258c9c114ebd2cc9a4aa258aa06c196a872a0439802e59401 0x116673a842a05ffc006ccc1af46e873806dbdcc10d0498aa41d019b000db971043f1ba5ebcdadfc4e9c18a10ea6fb3fd063b50ec1947943c07983c47905b018ca12d17517f13b1665b53af0eb665376659742a041ab606b98193e643972b041875065c49dc6d8fe468192e9ca8143ba72a0652e9ca8117600cb9440432e50e011750cb4318041f00068d1c69389bc90c86f19f06f5e981a6a060d15a81a6406ba9af9cb81b6572642a0fc27f3f47344647e8061e018e443a0f81b917b12700ba950046c4bfc595ba73a0478e54ea0ac100a7327045d81aba26c001a2f6ed42d0f31222fb06b95ae50d46d03b6e5201586d99d86dcfb9f881872062f81a7c1ab5fe653d82b046850081a7f17e17f17301ba90a9413a0eb6b83ec6fe4227e0062f0186c643a82b04186507795ba64a04fd832550e010954308042550c601c9ed65a05a819883fb24e010649c506aa50d88428193cb62a06d8b606c100193723d09542180552e9ca810018ae06189af0ff0ef83883c461a717b172069b17b85941ab46a842441ec81a761790064302044cc7cd9dc192b96ba74a0418fe1ae172636001af06b93f91a21a445db41a317fb531068adab4af01ab16a56ed3f1062bdeed9661028106fa819ae13c5ea23c420069a05fc5e803ddac1a2f7f96ab52306abda8dadcee5be50a52ded9760ec14018ac7b8))) (cond (Nat.blt j 18) (cond (Nat.blt j 16) 0x4d8ee90842412257690a811939d8e7ed08424100196b7674a700cb9600419ec481b680b92c5e019f25344fe061981864963a42b058d41b2f95d872a04cf03254860100bac5530fda4219040071c81af21260c953180449cba254e90ac152cfda42090402019e806cf9cf1df81b3c4a47767680af1e006ebd6aa5aa1d681060a432e9da0106efc186006bdae9f616c1dba4329065a9d4e81965a43b04b801ae801cd41b6706cb4182b7e943772106ab418790ad067a5a2210e15bd57d13b06bc459c6bc9b41c2c581ae740680b3a0440254c8c1143e890cb931806e4f60ac1b9d843a04193d264001b6773043206ca1bf151fc5780bc1361620a806790b17b441ae21aa0709c630700a742504192106095dc52849998bc18b52ab3a02ad3bb539821a054e5c8681063945bc006d8dcb10b81b246f8447e15d018fe0b813213e0a4067807177341abe1a60708ee57612c11d4e5d0a812a7570060801b3c7be06a88186e5b206b9859973b6319820a04c6508281064d2e5360ac1001b3d1c1ab806bf9bc8b0b212c1387ba069f8186857e1ee07e6fa572329726428768063f018282ac2af06bc032e54e01219840a06e761d6810cb921804ab2e7614a8106d07706e07001ed01a78061881e019b406be1bb050ac126132b97d83b041a7f7f56ff4211eb56706cc418635a706aec8ddbcd96e9ce81 (cond (Nat.blt j 17) 0x54e90828195cba4a076e90864100df41ba00a606ef81a3406b99ee91864ee10a81dca8419072a3612c1065073b403b61141537410a0419fd00db413061cad06c1069bde941a31bad875a06e8b506c10cba538054e884281001b6006006ba0183806ee1eb8e1418e458d2fd2fe2ff18df41ab2081b7437120196e003066c41ae7060dce94198853352d4b965d842a04a01eac036a1cc106b9018342f9c9da86a041aad7b1066b41d41bad0688d3ac32994e0106ec8867893c872a041b6d37f0965218059761ca81a65b42b043b594e014ab00a06cd059818ee06bb1ea9189eb81a2006af0182c06fd5e8965c48d6f018b80669942c1b81a7206eb003721cc196c875a065b61d681068943b658e0145f36d7540c9530804bcc366d963b42b05906d99a37403b6d0824153237f06d90dc914d8493e0006cac4f418e506b8c18af070c819af064fc584da04fc006ca81901a2406de87f1798306ae01ab07801d4c8412018ad0638c19ad064f41ae113f36613d01b1a8062068881b781fa5e406ff5da01a320e906de819f07b87ec00b8755041a37ca8d85b072a36d2c196a853a041870853b42b04007289c067f01b721f45be06fd5dc12c0b067d838c1aaa7fa06f8c1b220698001d4c9412f9133c9d875a05400da871041971775062e43b83f69da0142c06ad8d33b2c3b654e0114dc01b35 0x1a74db2b046001c01d63060cce895e41afb074e8e900150c4813a00fe06db018bc072943e55c8bf41c3606ab15d02ac1aee3c19b6064981a2279db01d3b720a74b82b04015084011730ab95ca74a04710eb8ebd8e9c86810679b29f60ac1012841a7c06991d0ae02c15270db7438040223721b80b054d9491976dca810a50140f206ac81e43b0dd01bb0377060981c2a06a815a01fe9b61d68106edc2dc1b3f062bc1c780ec3f41c1ae1a6b875a05fd819f4401cab421b80b058e9d0a813a8a74b80b0499cfe41caa5a907c52f65db42a041f8006ea41abf072c8510036a10c13a41c3b698e010784e33f5067f40072bee108424106af439c1bff069d419819f157bed42109041d6d0b3ca8d42b04fe8fc4de01d196a10a8165a872a041d029402e1c9410cba6380419e9375821b40b0400bf06fd5fcc1a7f0660b936253906bdc032e4c8106ae8d881ab206ad01b2c061f01c650b906fd81a6c53406b06bf81bfc06098037218c1070f81aa106edced24f2e8a8193a872a04bf772a086416ee43f5418f0341a6c2e4e9d0a8136393c742a0729f612c193ca72a069cae06c1065b41aa5c7db84a07ee1c8641842b10b052b01a28167a72db1b040066c019ac06a813c938019680625ee742b81b0404330ae06bf0186c070d42a41b747e246e9f612c1494e9d0a814ae8b606c10688ddf425508201)) (cond (Nat.blt j 19) 0x1103981e402dd09414f90ca7438042801ec1e804750a50bc081c6c4690bd0be021d4842412ea0a20ff62c0a5005bc1bbd064b41cf616a070d499cab875329041b6006cbae9d4ca4100a8753041b62072901afa42a0636ee3f0753820b041aada73b82b05d4e042c106b84187d3ec5e306d941ba13ee3eb5bd368065fd9f4021d4cc15be0f5075b41afa228ba5d84b042ec3b02f0d071843b42b02f40073bc1c2c23e16606ed01924073b4584187a5ba365071f81af406c987d03b41b3c1603e93e83ea3eb5e00098636041c2306d841bf3dca832904299a06bd803b6e1012235bbdba732904394036e1cc163b872a042803941b3200a85300454620720b30be069a41e9c86102c1ba7d42b054e9c8681001d76780150c08113a06ea018f8073844d4186e071c81ae85b00e706bc36e9d0a4106b954e9d068153a421a0483ea1c0208414106088182463b821a04853a410a072e3b4ac11ee93486c106ae00131069d41a71765186a02a8013006ad14c6082c100a7430041a6e0cba43806e9360ac1001b4183f12b06bac2c8494eb96941b273b03af3ad06bfc1b210718c1ab95a10b86c1b79063a41cb2681d71075bf72a10a41301a7a065c2e1c842415231be06110ef12c94c5c82c173c320dca82090407b4073b58ea106813040a563a741a06106c82c1101a61001aa4778366067b329f6cac1 (cond (Nat.blt j 20) 0x4589ba6e148424106af08078e45062980064ec1ba5064dd6ac5c46c41bb5073a41b3f064bc02a5d441063918981926dca740904d0628c1ab70678432988601348c18e9d4a81852b40b043929b614a81006a81ce206ce01b6a07595bf032e98a010e900a6321042ed1803c80062ed7ece99006fccb1a7072fc1b35063f4193106df45a01bf5065941d2e1a206f9c1ca152c93a852a043dc3b8206dd818ac07585bd9584e066f03c00071fc1bf1064bc1b791a0072f41b3306f94192b16557f23a14d93a752a0729f6d2c1875b42b0419b4019d41a3d066ce14ad06c1a75b42b041d48420101dfc19eb066941b6d0018b017c06cf0506fa0192606dc81cb406ca81de20736fe3ff5f606de0ff97c84a419b26b2077801b7006fa8193a0748c206db01a3e067a81aec067881d14955d90bc8c42d028dab01ec40790e6001d7417b06cec406f9c192506dc41cb306ca41de10726fd007542704b1293fc076f81db507d06fa01938074845d418ae5ee3795f01270628019a2069f9bb1ba81db777c0a30a60ba0ca7538050b02810b42841a65005e01be6064d81cff173076cc1c68062b01cb006c997b84941c3e06ce04f8c4cd2d0dbe1d4ca4106db41b6906d9c19ad06e066bd6e5be5ba44a4fe8fe4fecff02dd7c41c3534f8753109041bae07006ad81ab806bc10a5ea885a6069e9ad1d0ee0ac1 0x41bb1065e47fc32e99201078a42f032e9460100a75120418a80bd7e6073c01b74069dae9f60ec1072c4e801bbf0758c4d9e8470065315051dd48d468c8281751820b041ba006cf00290c481ba3d82b04f007e43b4192d6710cba65804193806fb84074c01ba665a431a04187b13e06b8d1943b01cf765a421a041ba20019291f5074b41ba366b06ed4196b0718c68819b3077e81d7c1f007e07184197f06fad506e9d9b47c44d47cc029d4c810a75318041cb117800a63230419b6e950a410ab17006bec1aaf0689d2a5d4a102c1752841b041e3500ca845049bad853a0432e8c6010d1fc18a81772908641015ccc694828106cbc8018e908681141abd180531840b054e10868147706ae98e948681ba5d42b04006ee41a85f81ca7073fc1929125075881ba5064dc036614c11519431d4c601098531805cc9ac018e4067c31f6e16811a10161bc073d01b6a064c81941c28065981bb217d06ec01c2a065e81d631b7063c18c81b7c06124191cb018e206eb0196217c5b62716ec6b006b981ae4069e019ee0798e14ed06c17418af17ea7d853a04d071e0329cc601118ea14a811cd061c0c5d4828146a0018ea1b6073b81b6462c064b03298c2010ed062bcb28039d07080193e06ea018e81b4073b01b6262a16106dd0192a064c86c81c722c18ba06e90193a1745ae1039d969d0a817390eb))))) (cond (Nat.blt j 32) (cond (Nat.blt j 26) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x16be06f20494182e074d81af65946783e7070981c86066995075981d2a09706e60ed44c50a418ea0099419796bd06e066cc1dec2601c490182d0095434041d3406ee01c069119419a44c021cc8c106ae6e9760ec10620708a5969cec14bb4ba6bb065070f46e9523e06851a430a041ba0064b00072948fc19736b7781e66066b41de623a0680768c1ac01d94c4106ff8cd81cf0063f01ebaba7d43b05f00ed835041b7806ac818e6185cc3d86c097be70029d0481072cd2d07a832e906015620a806eb01924ba4d32b0546908281006d81a2b06b8c1d2100021cc941072d41ea50019aa234066881dbb22f23000dba7305f065cc19676ab7196a1ce81441e39070a01d76075a81be006fc85a43b0699ed12413062e81aa80ef51fe01ce407488ecc1ae2664dbaf87b04e29969cc68108dfcfcc18b41770fb47e074c0022f22c7792419636a760e065bc1c256c8a01d6706ef41bef12906dbd1f49ee90f60ac1541d2e073c81bba95cba3a041c296a70ec96580432590e01ecfdb9a055c8ebcefb1bb69281008a0193c6a044196806ff81d6006ed8197e065d81daf2232241c1e2f0e2209062c0395fb81cf8140290c8c100a432705217a101a7c201cb83a706f981d6a13d7a8252811fc1ea46a0005210204a070841bb10f500890193867c350065c81dab1ff17865a743a04196306fe41d3b 0x41abc1bc26c06eba56a10e81071e40210c9c1079bc78802a7072ac1de5066ec8ee56a1ce810c9b81bbe067881ca233b065e99e9c8115041418aa738273002c418eb075a41da5064fc1de3066e48e45074061d65721ce81077e49b01bbc06781fc81ca0069a0ce4197867826f6fe3d296d872a065b690a8106299cd09bc00ad0639c1efd00652140402994941063fc02994d41064e01b74064f19a81b2a27e07288ffc1d6295a743a041d7d3c1c2f076d41c2b070f41afd078881c73071c49e32a350ec11b800ba74306596a0ec165a821a0419a3246c078c6d86ccfcc1e607ef739ba7f84b05cd01c68fb82109059ac1b7b12e0ed9658041efa1a895ca73a04cea5b6d0a81071c032588601c9db76a0400c1c23271070c5c954a48f81e2c873b42b04197607180007b26f0668c19e9066f419af6e7077d81e09a8879a1c1b478c4dc7b81b7906a9418b5075bc4c84658421a05969c868106d8c4c4007826c066e81df326706681b901d4406a134062c81d303819ac6c7801b76732840b047a819e12671ab46c241ae1281ac1b01c2b12a2d395391b941bd3a01c6706ec5fba3d42b040269075065f5b846a51a819a907260b1c1abf201a419b7077c09904a01831074e41c292419e300a86500434b606eb01b38064d194e086c1063acad90a8ed984e00c823d2641e00099819b4077b4984197a) (cond (Nat.blt j 24) 0x4509cb41c7b42b561066ac02b176dce8154cb73a041d300002dcc941732b80b0489019a553553b95ca63a054a298ee0ac1001ea90a607298bd01e2c072881e32068f08e01e75072e01a2806ea81ba806e902c41ce472406bf01bf800dcb710650ee0ac1a43b82b045f6572dd281060f32b6dd281073ac1cf70ca431805da3276dd281c6db74a043250860147f964b82b0438190ee0ac1065ec02e991811f572c94db72a05aec3b650e01001cbd0668c1dc1c770f12e5073a41cf74666b1064ac197f07d841de5076a4406914e26400edb45045181d7209b072e81e39060c81b6406aa0abc18b4780072ecb8c1cf5a942109040250c94100d98430402610d81075b41e72071071c43ac1df7071b41c7f0738c19f300b43250418ea95db43a06572d0e81063061f836548601072dcad9cd402e9d1412a5501b3a06b072c01caa23806efa56a10a811ed433066b418819dab41981900074a81ce4065d9a9039018fe076e01972004210504010c81c12b6072e90dc1d7a6819ea077b81c6472c6670ca64280419c1c67077cc19fd1f9078d81c7926906eaf1cf50ac100c8736041d3d3c029d944100a7653042e802a594410cba7580402e99141279201b2e0729057e9ced0ac1071f419b306ec41e681e11419a1ed843090451f642662e9be12c17670729d9fdc95665801c070f0aa81de2070e01cae (cond (Nat.blt j 25) 0x10738402594c41077d01e74067d01c81f7a5c1bac00dc83304cd41e6d0738c1b7f074ac7c839c1ce7079c41b7577b069a5eac1d39078941e23077f418fb6b013e181d2707494032e0cc106cf01c38063c018253298e8107587276d9681570324067811808fdd89dda576dca817252fb001da606de81d2407dd01b7622872a066f8e5743c1cb2517f00067b41ac1f7340cbc1e67072f41b79074947b01e65073dc1d33101dff077f4b6aa00b97470432e5520107bd8d073f40181a01cb832c079881cec138067a81f70341e64072e81b76074887a42cd3901eb13270be072f81d3e069801be2641be006ef03a402e9d1c1061d4a901cfb73b074cc1d2706f8c1b33070bf1b6e92817a4781f7207d9d2f81811e81843250c6010ff643a81b0419ba12723576c0626fc06300c9c1d2b078fc1cb506307db41b3d06dc41cfd2a507f07ab0c881cfb0b9072e419bb0ab22b06cbc1cf707bb81b6d843b21b05c801bf03bb227001d7b0678c1841f6918c941e3d072cc1b6f073ec7881b7b073e41a3977b074a41df5077cc18eb6a000b9544044073d01b6a1fc6fe066c83b699601567a64d83b041ca4197b80075dcc8419bf741f650087321041e38072b81b6a073d86f418e6129074919ec2c81cb2068d1dd81e3e069a09901ea1073901ae606ca01c24a64b83b0654ee0ac10ca6418041dbd5e9 0x610acc2c1066a57d80076f84a81d2a1a406ab0de01eb007499fb81eb40b406f881bb8075b9ef8c0a0881e7a079e01e72070b94ec5063198adaf819fe56b070b01c282bf075a81d685e6065b81c301a1482c1ef1db0d8a576d92813e53e60663ea076be98ae06c193ca62a040201ffe079d81c2a537079d02c01bbe075a8dd01eac074881d7806e3ba067e0aec006a9cdcc1eab07485fa581c1e6d079cc1ffd074cc5fc1a310af07edc1d01bbd075a48c03e84941d25795ed89959b2a360ac15e017b0e5141d64075881968070a9653d071b8b9290ae06c17a17b50a376593ca42a043ec1da896db74a05fa4594006ee01d62071b81bb46ae768181b00076ccdb41ea5073ec2a41fb306e8c1bb70758cbac1d6107ec45e41aa17e37d6181d3d07cd01c21072f41bb32656b306885d9c19fd495d6e10c424165a843a041a69b610e81194f5ace99360ac1005d1307898da01e7e378078b01cf40fa073e81ea406ea1eb81a7c07a801cf67be7bc06dc01c6c07e9594ee0ac15b500db652045bc1c83298c60122552e0ac10c5421804207b213bc752e56b0739dab01caf26d77326e02572d9281c5db64a0403254c810769c0076901bf40f0073c01a7233e079d81cec7b407da4eb8ed56d6992e0ac10ca643805a8819ee06fb09a5df9db1536dca8100ed654043b550e0100590a077f00194c941))) (cond (Nat.blt j 29) (cond (Nat.blt j 27) 0x46941e6e95ca83a06576a0e81070d8e881dbee10ca41b84320905ee11ce9d760ec14d45d0c2816e4843b20b069cf6cac1073e001a4341da916b075acee41ef10759c36d0860187b421a045a08d819bb00db846041cbe0ca8718041e2d17f13a6bd079848001de007bc81ae8368758b8182e076c04c45fc800dcb8106572e0e8162a07b80f1be1b562b6b70a0c0025d9441434076841f781630758cec41ee9074fc283306695d843a04186417a37dfb43109045808b819b30f30789c1da5072ddadc4d20cad02c1078e80077ccd079eceb46e560789c1b7d07cd0ea01ae1060856ac4fc1d3f17007b941d3b075b41db106dcc1ab306ed41cb107efa9d6e0ec15f906613306e801e70218998941f27060981da8184c0bd8329d4601137262078fdacfe10c8241432b80b04186597db43a04007b8c7079d41abb7fb416946cc4e41d3906ab57d3fa10ca4107d94e981d6606db01fb712d0d9651805fbd7f43b65460106eb1e079a01db607f853d002550d8195dba4a046957eda9c1eb853a07a881d260af0a090006ad5fd4a07fb56dd5fc4cc1d33081d7106d9c1ba9064f42e41e71001de607de093a0075801eb8074b802190cc106dcdb941b79075d4bf419215f81ab0065317040190c4c107ffc3610860106ac1fc83299460112d074b41f62070bc1e6b065841b7bca8db3b041df2072d01bee (cond (Nat.blt j 28) 0x107cd8182e07da01dbe065b0036dc90100db824041d6c073e0036d090100b72030402e080c100b4213041aa000b72130402e084c1069f01efe06b8b2b6dda81071c41c63077f4036a1c0100eda7504f9c406ad57f02ed8b438448dcc6c82c1a6db73a0403af6a665a841a04e84bfc040d1c1df007ad21f6d0e811c1d3d073a50c6c82c1873b21b0425cc420100b2003b6e141064d81dea0a0be1cf6cac1873b32b041d36073881c6c783cc19a006ab1d67100307fa000c1fb700207ee00101de0003077ac03b66141001e3706c94fc41f29075fc18671fd1b41a30768c1e81e6b0771f406f84286f07de0fb01c41ebf065077841fb8072947bc866a1ed2c1eb5068dd94e10ac12a4b865329058f41c39070d7729d0a4107090190182c0779130ed6518072a36cac165d843a041d294403ea1f6073079901bba07dc4f95e076e81fb30e006a07ae05f01d7c07c881d78076a8196c3e9071e002e90cc1dca432905bf01bba064c018b4076880077cc7cc19c01950c411a307c91a501eb406f1e90a1905e01d783e607bf81d7406be8de9666063e63f469061801ef40778818c58d54ce06fe002d0c841129070e4406c076ee572a128106db81c64071c81e3c55bb01878fb43209040078a0f881efa075c01af6060e01ac1a07b81881eb0581db2071d87809805b81fa9078f01bb207da45d01d74 0x107af81ee607907988283b06df01f78061c01faa07880707cc0183b0075213050804774072ec1a65072b41e6706c076bc1841b50cc1b35753b20b05e9402dd954172206936a0f53a7065a4007907b07e07af0196c070b01f74061b01fa6077f01b6e06698182443943b181926064817064f81e644307283ab3a63fb1c8065981831356001e01e81f4196307ae41d01e3d0a0d81b7707dcc186b07e941dfb06db419a50096536041f2a07cc1b95c069801ab206c981eba6ef6f0070a8196a6f63b27b61a813fd0ec95380551c506080d435437421f690a810648418fb481939078fd0adc8ce98e84fd8037299c1caed86a04193f060a863c0076073064f01eb207db0186407df81df406d066881b6607a901f6073d074ea1cb6c6c1078ec1dbb4273b406080007fdc1eb2066a81e26064c81c226e706d901ea263c872a041ea5064ec3b194e01081f3c3f03a8079e819323ee001c41b81b41ee1068078c4282a00b7427041eae064f803b619013f106ff4193f07ec81f65060f41f77005210106e9c8424142afb72109042594820165da72a0418f2063c01868ecfd86a043b6a1a017fb064a32bb5da813753e40018c192c07a881fe9753b42b04dab276dd6811b5079b0014840c193cb42a041f2c001841e3d75e0a10097536041ee4064981ea858286906b91107ab81e7c5c1e2007fe41b3a)) (cond (Nat.blt j 30) 0x173173223c07b947070dc1be706ac41f2107be428ec07cb41e61b6dd68106e43e101fa60982108064f2a0a8106bf007b5721b40b050dced800b70b407d941ab50a1079dc2870181e7d079ec1bff76e141ef387db85a04c954a14a4becbbcc84ef81fa0521b40b041b79a6db52a04bdc00b30b0079ddda81e79079cc1aad06ba41f6106ac41f50c0286c00b7403041b9089cb1ede9b6dd681077f41de773438ee61cb506c13bc87db82a05dd9cccf80007aa82b82ac2941e6e0a19c1ba807e90187c07ed81e2c0ee06f07cc81f62065d01ef60a4081ae4074a01ce8069c81e01e7406e460124134002b42a8197307ba41ef10a0c02901e6d0a1981ba707e8c187b07ed41e2b481f3b07d841eeb720065edf4d0bd40e1f6d0a8106806aa8ec41a41d90ac1eb442906b065d81f7625ea01db4002ac28720a80a0b81ee9067841e3d065a41c396fe3c197107bcc28819b700b8541041b7a07ae002d509c1141f73275517210a0402d4854100b5103041dec49090ef01eae0659908800a50a20a10a0a01ee3066ec1e370658c19735d09c1c336fa065ac1ee107ba4197507c079941fe807dec187307eb4a07ccc40a2e41ef54dde1907add188196d064b4192b51d060e1f422065bc20a1901dad06595e85e42406e85c002901e6863a872a05ce8eac00a207e07f079f9bd41ee0065c0825bddbd81968 (cond (Nat.blt j 31) 0x419bc066881ee8cbfe86a05f6f465b842a0405fb2ff52c107b91972d0a81066842c3b3ee1a81003f02827074c42003ec3e81efa070f028754e907a902830078f01d2a074d81ee04818b115e84f9f5d4c4241061db6e9c824100d7655041b230b5478003d83dc292507ee81d7c070e028714e53b237807498242a071e91dc2d0193206cd81abc079c000f63e63f006ccf29fb4ac1079b800f70f407fbc282b00dca87041f34581c2607f81ef50b07dc8721905c9c1967076d4407b0819654418aa42d06be41de3061a800f40f17bb07ef81c2442a7260a098407ad81db2065141fec181c320a1ac1e7a4bf232fb61a812018a65356e242e06b941868077850ac93118c1e3f003bdee4282407ef01c22428db87219041eb3062fd87219041fe8dca9329041f2d070b42866074c41864077841dbd93a642a05098a079d12e7b2ff62c1dba7219076e9d0641061f90ec1e37ca6ed4b06e9fb52c1ca7ed4b072e3b52c1464422068a54a727ae9a81003941bf507aac1c230a0f01fbd062cc1be35f81bb2bf62c16a20eca76807729c8641003841c6b0a3801ef107bb418af0ecb93804186e063fae7b21a810719c3fae4e0106298007ae42e828a40bd06207dac3f41f7107ecc1bad0b4062ac1eeb079f419e907f942876501e3b06edc1bff407a81db5075a41cbf301afd06adc1abb06bcc1efb730 0x10a2801dc1faa073d9f85f81efc18f8071f01f32072a828e307fe81fb007ea01d8e075981c64064e99fcc4eb1c1925081cea06dc11e418f2060fc1eaa075f818e50a97ef0aa345bd18dcb01d68005ac193967e0a18c287f07607ea41cf5072a428e24e806480032e99c100ba7640419b9073941c67075f41c6fc87d42b0450a74218045741ee70679460059819346790a1f01c6e0a5e91d196e1ca81060e018fa0eb65380419b4066901c6a06cc2ebb21a81641ee306787aff21a81005844f8192f67407c9c384183d063e81e63079842fc19b107e063d83b298e01072f8013c13b07cec18eb7b27b307dec1a41fa30a1c41f7d073aded01c6f07c94036e1dc107fb0286607b907063df6dc842410a5c4296f0bb0ba00b742004182f46c301cbc4b90d2ec1838d752109041e61078ec1e3706107bf43d41bc18ee004e81ee007de02188068729004d01dff3c348013306391eadeb01f7406207df1eb41c6807bf8286a07f981fa80b84b768182b0c1dfe38a00fd845040136071d028ad52107af01f74865d42b04fa418cfa9c912a802d948c1b65d42b04036e954100dba6704d8179c02994841004a84ac036e11c1db421090418b307acc1f6b072e403b5d14117f508424106be6e1f50ac1cbed76a041eeb6f806318007d9819e207ab01eae0a0c06062ef2a3b52c14344a4caeb86a04193e)))) (cond (Nat.blt j 37) (cond (Nat.blt j 34) (cond (Nat.blt j 33) 0x1076e81f640a1e81f7c077e81964076b81db4079c01ee00a6d81ce00a3e4026195810098536041ffe077a8282e07c995ac2d10e0193313a20193906ff81c20778566009531405eb002550401c9ed76a043b25060108dd41b3236a0a0f01dfe005e01fb1dba6329048e08982832062cc1dfc0c18b022f005d81faf0a1ac18a9077ec18af36722e372dba6429040174072d428ee0a1bc28ab0a20729c28a907dc41fb50648dfadfb02dcc181ceb073a41db3073bc19eb07ce4b07bf55882ac1ce7064a8fbc20a18418ec3e40799494af078f42c0017307dc0286e0a2a8284b073a819ea0a2a01cee07ce01ce8072981cb40a3b5fadfa85076c8a07bf02a819290829aa24192f005c81f6f0a1b428a90a0281ce9067a428a7073b41f370739c1ca5072cc28ec7ea7e9101db1241efb0a9064a00361d4c1073802822093c44b819ac06d881a2c07aa81e3a063b41c207f7005c1f9c8d875309041cb00a3a4286a07289f9c28a607d073981ce4076b8653d07388fa81f6c0679828a4073a81f3407be0298192500d8755041cbb07ffc1cf14a13aa3b5d852109061d750ac14ee3ad0a807a941e35063a01bfb7f2005ac1eac0750639dfc4016d16a07ccc1ffb064ec19bd6a0064882a81ceb0ab381cbb0eb5bd075a41c6b47007aac1e3b0639818e27f006499190016c1671690a5dc282c077b82864 0x508cfe002550a1c41df7074dc1ced06c941ff907cfc18b0072dc28fe0c1f6706bc65b2dd68107a905e000a4d06e47077d41d3507fdc18ae4c8567073ac1f3d07ffc1af907b8cf075a429b45750c1dbd06a9cb069ec1a7756217409842080559001b706c841ce907cec1cb3073ac1f69074cc1ff507ff41af707b8515730a1b45d402e908c106eb25b6dd6811740a09d4f95dc28a5062cd5e6576d0a8127607ab83fc01b53402594cc10a6b4286867e255e81cf80a2f81f321c1f361ab141dee074b81cbe0a4d41ff83e7562078a81e2496ca85a04282107cf59ff276e1681c95db4b054f159401b01ad0c1f321a72029a9141cf41c1f6006c8828ba07cb8286407dd95e81cf85620fb0a85318041db15630029271ab1802619481074ec29240a6982e54c601073c0357707cf02860072f01cfc5763aad8753290401aa07f9022eb072881978074b01afc6b16b5006986a41fbf0a0f44b828370ed07cac28bd0a2841cb90b407dbd306efc1ee7079dc1dbb076f480768c1977067e5f9daf039851871018bf0ba64380772990a4176206381dfc01a607fb068c3a81f280a1f828ba0b10a0e84ad006ef01dba1419f60a0d01da07e4076e01cb607db019746b90e30eca658077298ca410ba63180418b50a6dc29aa07894187a0a1d5dec193c0708c00a3ec5f85fc3981f240a2d02836127301bb8) (cond (Nat.blt j 35) 0x1009c81b3b009c41ba0009c21d750ec1009b210f6cac1009b21cf50ac1009a81c3d009a47d00268076f40267078c80266078dc0264079d00264079e402630bc00983f610ca41009801ee5008ff61d4c641008eff6108641008ec1f2c008e81f3d008dff6108241008dc1f78008d0192f008d41fa8008d019f0008c419bc008ccec002340ed86580402320ed863804022e27d008bc898022e06394007f9c032a5cc1008a003f61d41008a46ec00a6841f000a08cd9800a08899802200f8007fc036e1001007f4036a11c1007ec036a10810029390649401f900dc74704007ed402a5d0c1007cc03b591410029e000975450400a4c01969001fae00a97330401ef00d87330400a098029d8c41007a418f1002928065f400a0b801d8c8410029b400764130400a0b818a40028a900764010400a4f87881fff74c98207d9c1d650a2f428f7241fab459075cc293c0a1cc1ff906cdc1e255af0a5c01cbd4ac074f41f6b5b04f50a7ec1fa7074d43fd0a41dc1eab07bec1c71064f818680079078428ff201fa8061ec1faa401ffe70c9429bd0a2e81cb8072d06ec19b206bb81ff207dc81fa40a3b002e5504106cd56b41f61074955d772a1024112d075801d2a07ae81e6e077902a3900a985304fdd0c15d01b7d0a1bc28653620a0bc3090c803f942b4e80a2a81ca412c42312d001c670985218041861 (cond (Nat.blt j 36) 0x46981a78ec7fd4b043fae5601b9ec76a04034283c0a79029a606aa1507f7bf065b4a1c29620688dddb6a54ca4167c06fd446a60720651e80eca9580772a50a411bb6a60a3d4024283806a901ec1969076801bf81c30a4f9dc01ef619dc840a842180429f041eb9ee829a10a6fc1da907ad41da73819a01e477306c0028a00a0d81e3e0b20719029660643dee41d7e0a90a68029be066a81a25062076a078cd00287f0a0d41e3d0b10718c2965075f42a020a5d4293b070066a418e6005082834075f029c1e7e0b80a1f81a3c064c5db81bc2afe0040a1f42833078ec2bc1c610a58c1841a7f076065901d7b06fcc025d4c812ded4294297c0a6e82aec064bc2067e01da407ac09065d46fc18c0082aeb072d4287b0a0c41e7b0b5072bc29ea29ea01da1079fd9f19e41901ac19f60028ba0f80a9e439028660bd0a08829781820a0c070c90a391ecd61bd002ec2f028210e30eb0f7078078b429f606fc59a41d77799a99b41def0030a5b03d82a770a2e02ec28200a5d840e20a1903a8282e141d761c3d5ec41de21bb062614065e828ba0b952180419703b5068002e03d02a750a2d82e41ffe0a5d372a552410bf0a18439c30a0ac3b2a5a01075c8307d7ad0668c6dd441b0a2d8196d002d42d81ffb0778c29710bd0a0fc3943c41beb62c6390a88958129978c02780699802770699c02761fc 0x107ba82b01d722ae0a4f0412108ba968c2876002ac293b07684193c369067ac1ca90a0d72a3b4ec1001982a429390a3942af40a5d4296f2e757e0a1cc19ac0729c1a3c064e13a8192517a0ba3e5128001c451028e474286e0c2b265b7438123077e90ec2a656bb0ae07db0025d0d01068f918d69c28712e03fc001bdb0a1b01df80c20a3890e41aa1069d9ba540acf829be3fe0b958192f0a5c90d82807a01fb4001d81820001b418440e20b00a60a3079f01a746e73c29a80ad0a6f3fb2a12410a7076bc1a694330699c2a680a2fc1b2d0740ecb958040781a960a19c1df30a8f8e2262270604344a4302aff0b00ac07d07bf4bb16c10f41c3f4310a70a6ec29a90a69c2cc2841d670a4c46075dc1d210a4cc1931064c83a59460162f07af019e00a0aa553b4ec1e9fd86a043fa5460101907c0a4b3729cca412b9964a73b065529cec1071e42863064a018f513d0a7cc4ec2ab6e1cca410f90a2882e9906011f306cbc286501f2c283c077a1542900dca83042f00372a14106991adc025d08810acac29ab3eb0a6da4210904025d0d81063e83b290a010a4f1080032a1041dc87329041a028741acec8fd4b0402550a6f829bc0a806ca029b406ab1e079c829ae00dc975042a6807ed41ee77e6dca9639041a73069d372a592410798c3ac1a396ac0a4fc28a1079841c7f0b964080429a00a6))) (cond (Nat.blt j 40) (cond (Nat.blt j 38) 0x10600a3e41fe3539741a042ba007bf01f6c72d0a7a01ab16b1071e81e620a2d01e2c0a9cc2a2206ae82a7707b981e3e0abc44f02ab1009853204a3bfb29d24106bda1729ce814ab00ca732053cc29240a3e8032dcd81c9da76a052ac29a0072f01d2407dc0036d0d416e806fac1be9da7fb4b0428e8ecfda8a0400a95428ee0a0c01f627230a7e01dec0a5e81e360a2a01ab00ab9c2aeb00ca8640729bad2c1073f3fad086410029510a3a82a6907cf9bfc29f43429742b83c1eee0a6e81aa30f00a0b01de80a5d81eb80ab8c0329d8015660a2dc60f6077fc03729c4186da72a065b69ca8196da73a051ec3b91f429ad0a3ac1f7367b001fc70a5b8b0a3901ee807ce1be429b4069f43a900ac84297c0a09829ee077881c66078b828a0077e029a206a9861f207fd81cfa26732ea6db72a065b6dca813f50a3a0fa91ea996dcec1c9dba6a04007a1060a2fc2ab80660a1dd59c1bb947506bbc3001e431428be070d81f3206a81bcc29e86b3078a0287a06acc2ab70650a1d81cec0ad6a36b506de95981bb806bb91d03fb25601001dc30a2f01ee020297a07d9829ba070d01f30069f9bc429e66b10789828780a8ec1eaa062bd0ea9cec82c12a96b20a08c296532c0aa77a06ddc00690750610a1c81dfe0a9a4906a9c80a3a1afd0fd2bc70aca82dc2a02b56ec1c6643c1429e60a6d029b20be (cond (Nat.blt j 39) 0x116407ac832e5460118abc2921079e5ec080b9069cc00ef0fb06506474292248d00ca865041ea3402af0743c0adc292f4e407b9d79cdf3729d0e4107de81e220a8d028fa0aaa86073a938019e2067842c44d36e10ca4196cb84a04aa828fc96ecb4a041e730a2b42e9d46010678400e807dd428f50aa942afe079ac02e109c10a3e3fb2e0a4114293307ba42c829b973b0a7d419ba97cb43a041a68db43209040683bc2aa60a4d028f40acac1fa807ce01ee8079f81e7afecb429041df70a8a429b50a3bc1b330a6dc1feb07dbc29230728cb0a3fc29390a3dc1c2b4a295c843a052e41ca00a4a81fbc066d7b23ed2c10698cde400bf5828052a7072f03901d6c12012f077d029b2066dc19b30028f12c2003a4423c07da8d0a8d028ea0097530041d6d079dffb2a0a410a4b0044398cb02bb51611620a9dc1b3f0abb029370a39c28eb07ffffb2c86410f44ac6f60a4a81e7006ca828fac97db4b04292f953cb2b042a326fd6ff06693b2bed2c195ca43a0400b40e024282700ca9650428e600eca940428f3071bc2f021395ab0a3f49ec2aa007bc400b10ff23007cf82a2c0a2f83dc1d72079b1c982002f019ad0096530040102b802a590c100313d0020abec00b60a20a2cc18828fb0abd02a7a0a0f41f6f079941ee973006bc028b70a8941df90a69c30eca868049c81d2a5a26bf002d1e 0x44f01d2d144074bc0329d901feca649042ab307dc41eed12907cdcef02a3506dbc4c01def0798d4842aa95221a4002902884e44b4e0b0a05ec40add46e41d2a0a5f86ac02594c81077b42c230aa9dcd868819f806cd5b913fc8cc2b340a6ac18fa0a81600a2d4032a1dc10ed079e81c2806cc8012a13670b0b0953a0293d0ad802b3e07ab42b701fe102abb0a6a4293b77c0a5b4f0a9ac29777a40759430798e5ced0ac15350aedd3fc2a3207b901ee007af81db00a4d81b7a3e407ab95e429a0533004a01f84d1a242c230acf290ed0ac107aa829a61fb7790a9a01d6c7a10acf429383029740aff02b6dfecb749053902c230a4e419fb067e419fafec9649043b25460106a9139019fd2aefecb40907f50c4241731b40b0429fa074e94b429720a8b8388b2ea001d81dc1d44b0481206e0a4cc3ad08601077c81864301df40afa0d399fc29fc0a7e81da0075f82b210a5c01841b8484ba13d41ef83ad4c29d48601078cc2a65282b340acc81ea11f20a4bddc25a908681fecb8490403b2d1c12a50a8f03b2586010a59ffb10ca41965c43b057c949019ec0a7ac2a25069ef29f50ec1fd4320904006c0f506b06a1210a4a07077a2592a06c100642100429f0075d02af5077a001d084010a7b41d710a58d42bb182a393a00789c1eeb0600f4073bc3dd3941ae10679c19e50679802e108c1138)) (cond (Nat.blt j 41) 0x10a7c04a568d6880510746907f86886c42a6b3829a51f50a78c2b6607edc48429b722700dc433041b01e380b1b07b81efc0aeac2a6c069b01a6a069ac1fb0865d43b0619710ec11f106bd41a6d1ab0a6ca576e0e8195db73a044a003fb250113995ed43a0429321821ae0a9a95a41c41cba0a3d002300aa841af30aaa41da9a87d43b06e90c824196da43a05098ec41c7a00d1783020a5e429bd5627a956c1a90a3bc2a7306bbd0e803ca305dc5ac1f3407c98282007ef02b6d0a6f15842c2c0aac1f84bc01f660a1ca569d4e815a91a30a9dc2a3d7bf1a70a2ec292b079fc1a62068f800bc20914a175eca643904ca81f715c2ab10a1bcf075f729b50ec100db43304eac8881da10a9cceec283d07bac880297353c07c8400c2f002e5d0c10050a698014706e80010296a0040a6fc00c2af00020abc40083f00402002c059c2b8e202b7107af82ba10abb829ba0a5901f642878149e56994e810eca75804f9c1dfa0b0c1d8c20a5981ebe07f98eb81dbc004e02ac590c141ebb0abac2961182aa10a6dc1f615240adb829697429a51c032a58410acbc2af407bc81f3a52d0a8aae1f50ec11221f6079bc2a6d068a81bc1ab94f4061a6cb43a04afc01600a70a9201d331850ab9c29b30a594293d527dca64390729b6d2c11f00a9ec28391794ea2f10a4fe9f2e12810abb819800a30a61300a5 (cond (Nat.blt j 42) 0x10aab52e41aac7e2074c5dc01b3b23b22b4670ac8c1dbd1710a5b47dd2ec1ab00052750051e20ab005079060ac0142a250051bf0745a60041b2076bc00c1db00020afe000701bb06f0af8c19429bc0c2af00608422a30a880283c7ec001b86e820abbc1e6d0c19029bb07ecc1f630aee82a751297e50a2bc1ae6078b4a9c283b0a78c1cf5006b41b421828b60630a6e82be10609c1b3c46046107fe81d70073d029e2006e050620a6e48a429f70ade888c28430a7f428e70a1c41fb107acc1e6d1c2a7f0b2942b27ba7510905ed41a7f2801b606a2301b40c18029b72270a7d42b787e76fc07fdc2c6ba75b43b044001a02aef0abb41ffddca84390429f801e0fd0fb06506b1b21fd07b0799c2b210b1f5ec050a9ec1fbf3029e3069ec2b7e069e9c0a6cc2bba3c28adc97ed4b048e0da54f4ca84e90d11d829f6073b81cf057d3e90a28003b6914106c9d97690e815800631ae0626029af1ff0a7b42bb607aec1eb77e80829f35787bf5ae0a0bc00610f60661ad078d82c2f0aaa87f829ec0adbc1fe00a4d21ce90ac107bbc2a790a9f48679073ac507ee41e211f87e8421b10b061b690a810a5bc1cab062b81bff1335a5a73db1b040506a03c8032a18010a6e01ce43bf5730a7cb25b6d2c15a35a25747e20729c05591a50a4b01ee807cb81efe0a09828fc077f01df8078802a7443436d 0x400831fc2d7dc00db59ca400c2cc68c010b181b700042458b25bb52c1004641abe003601abe003392e400cc07bf000c2944ecea8010523b0053828eb004448d800d006ab800c2b3c0030ac9c010a07a80014a133dba74390400c81316ff0021c1fb60020a79c02c7181e080712361f100b84330428251ef0aaac2aa743907bc41ef3))))))

theorem ok : empty (outer blk 43 700 44 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_case2Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 43 700 44 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1144 : CC8.value h 1144 = h 4 7 8 := CC8.value_turn h 4 7 8
    have v1146 : CC8.value h 1146 = h 4 7 10 := CC8.value_turn h 4 7 10
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2219 : CC8.value h 2219 = h 8 10 11 := CC8.value_turn h 8 10 11
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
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
        exists_eq_left, v18, v291, v564]
      cases h 0 1 2 <;> cases h 1 2 3 <;> cases h 2 3 4 <;> decide
    · revert hr
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021, v3294, v3567]
      cases h 11 12 13 <;> cases h 12 13 14 <;> cases h 13 14 15 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110, v2475]
      cases h 4 5 6 <;> cases h 9 10 11 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110]
      cases h 4 5 6 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291, v3021]
      cases h 1 2 3 <;> cases h 11 12 13 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2219, v1146]
      cases h 8 10 11 <;> cases h 4 7 10 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2219]
      cases h 8 10 11 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1144]
      cases h 4 7 8 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3567]
      cases h 13 14 15 <;> decide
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


theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H4 :=
  OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.main OMACombCase1.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_case1Proof OMACombCase2.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_case2Proof
