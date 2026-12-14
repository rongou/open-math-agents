import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-! Split the case by a decision list of fixed values: part i assumes that the first i - 1 listed
conditions fail and the i-th holds; the last part assumes that all of them fail. -/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1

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
  ¬ (h 11 12 13 = true ∧ h 11 13 14 = true) →
  ¬ (h 11 12 13 = true) →
  h 2 3 4 = true →
  ¬ (h 2 3 6 = true ∧ h 13 14 15 = true) →
  ¬ (h 2 3 6 = true) →
  ¬ (h 0 1 2 = true) →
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
  ∀ h : C, packet h → h 6 7 8 = false → h 7 8 9 = false → h 5 6 7 ≠ h 8 9 10 → h 4 5 6 = h 8 9 10 →
  h 9 10 11 = h 5 6 7 →
  ¬ (h 11 12 13 = true ∧ h 11 13 14 = true) →
  ¬ (h 11 12 13 = true) →
  h 2 3 4 = true →
  ¬ (h 2 3 6 = true ∧ h 13 14 15 = true) →
  ¬ (h 2 3 6 = true) →
  ¬ (h 0 1 2 = true) →
  ¬ (h 13 14 15 = true) →
  cupCap6 h

theorem main :
    H1 → H2 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H4 := by
  intro p1 p2 g
  dsimp only
  intro hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7
  by_cases c0 : g 13 14 15 = true
  · exact p1 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 c0
  exact p2 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 c0

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1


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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,false),(3038,false)],[(3021,false)],[(564,true)],[(566,false),(3567,false)],[(566,false)],[(18,false)],[(3567,true)]]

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
  (cond (Nat.blt j 24) (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x4013705432180401350c43208040133084320804013105432080406803fb710101800fedb40400bd00fdcb50400bb00edcb50400b900edcb30404003fb6901002d40372e941002cc0372e8c100a00fed960402003fb6501002b40372e4c100400fed8404000000ef0403fb5d01002980372dd41001c003661d41001b803261cc1001b003261c41001a802e61cc1001a002e61c410019802a61d410019002a61cc10018802a61c4101500c98610404c02e6184101100a98650403c02a618c100f00b97630403402e5d84101700c87630405402e1d84101300a87630404402a1d84100f300261d94100d280261d8c101c00dcb5504024021d94c10040098747040000001f040261d14100000003c1008764704006e00e643504006c00d643504006a00b643504006800a6435040066007643504006400654370400620065430040000009f040372c8c101f006542704006400d632504006200d632304006000b63250407802d8c8c101c00a6325040680298c8c101800a6321040580258c9410140096323040480258c8410100086323040380218c84100c006532204044a00643220403c80064320040340150c88100b005432004000000cf04018c84c1006004321604010010c85010000002bc10043212040280288414100800921050401802084041004003210504000000df0400c84041 (cond (Nat.blt j 2) 0x1009e2e5884241009daa5884241009d06f261884241009cbf9484241009c3b5484241009bbad484241009b36d484241009abe5484241009a3a54842410099b6548424100992e54842410098aa54842410098261484241008fbd9484241008f399484241008ea99484241008e36d084241008daa1084241008d07ee99084241008c995084241008c2a4c84241008b87f3d8c84241008b07eb98c84241008a87e358c84241008a07dad8c84241008987d298c84241008907ca58c842410088994c84241004803fb72a01003f83fb6ea01003f03fb72601003e83fb6e601003e03fb6a601003d83fb72201003d03fb6e201003c83fb6a201003c03fb66201003b83fb71e01003b03fb6de01003a83fb69e01003a03fb65e01003983fb61e01003903fb71a01003883fb69a01003803fb71601002f83fb6d601002f03fb65601002e83fb61601002e03fb5d601002d83fb71201002d03fb6d201002c83fb69201002c03fb65201002b83fb61201002b03fb5d201002a83fb59201002a03fb64e01005ec3f10ca01005e432d0ca01005dc3250ca01005d43210ca01005cc2e10ca01005c42610ca01005bc2dd0ca01005b421d0ca01005ac3150ca01005a42550ca010059c2150ca01005941d50ca010058c310c8601005842d0c8601004fc290c8601004f4250c8601004ec210c8601004e41d0c8601 0x100ccbf72e8a4100cc3b72e8a4100cbbf72e4a4100cb3b72e4a4100cab72ea4a4100ca3b72d8a4100c9b72e98a4100c9372e18a4100bc4bbb661d8a4100bbcbb2a61d8a4100bfbb72d4a4100bf372e54a4100b9aa61d4a4100b9cb9261d94a4100cd8bdb72d90a4100cd3b6990a4100cc8acea6190a4100bc3b72cca4100bbb72e8ca4100ae2a61cca4100cc7fad8ca4100cbfb6d8ca4100cb4b9b72d8ca4100caffa98ca4100ca7b698ca4100c9fb298ca4100c97ae98ca4100c8f6e98ca4100c872e98ca4100bffb658ca4100bf7ae58ca4100beeea58ca4100be49cea618ca410022a900bd89f89ee61d8ca4100ab772d4ca41009e89dea61d8641009d6a61d4641009d89ce61d9464100a97f72e824100a8fb72e824100a87f72e4241009ffb72e4241009f772ea4241009efb72d8241009e772e982410099898f661d824100990986a61d8241009cfb72d4241009808f661d94241009bfb72c824100ad3b58c824100acba98c824100ac2e98c824100abaa58c824100997b72c4241008926190424100aebfac8424100ae3b6c8424100adbfa88424100ad3b688424100acbae88424100ac3fa48424100abbb648424100ab2a5c8424100aabf988424100aa3b588424100a9b7188424100a93ad88424100a8b6d88424100a83e9884241009fba9884241009f369884241009eae9884241)) (cond (Nat.blt j 4) 0x1012ad8ca542c1012ed886542c1010b21d2482c100ffe18e482c100ff618e442c1012cd486182c1012c5086182c1012bc861d4281012b4861cc281012ac8614c281012a48610c2810129d485d82c101295085d82c10128cc85d82c1012851a1085942c1011fd1b4c85942c1011f48550c2810108bb72ea64101083b72e9a4100ffbb72e1a4100ff372ea1a4100febb72dda4100fe372e9da4100ee7b725da4100edfb6e5da4100ed4fcb72e5da4100effb721da4100ef7b6e1da4100eecfb372e1da4100ee7b6a1da4100edf72a1da4100ed7aea1da4100ecf6ea1da4100ec4ebbb661da4100ebceb37261da4100eb4eabae61da4100eacea36e61da4100ea4e9baa61da4100e9ce936a61da4100e94e8b2a61da4100e8ce82ea61da4100ecbb72e564100ec372ea564100ebbb72d964100eb372e1964100eab72dd964100daffa5d964100da7b65d964100d9fae5d964100d976e5d964100d8eea5d964100db7b61d964100dafb21d964100da7721d964100d9fae1d964100d976e1d964100d8faa1d964100d876a1d964100cfeea1d964100cf4cebe61d964100cecce3a61d964100ce4cdb661d964100cdccd3261d964100cd4ccae61d964100d93b72e8e4100d8bb72e4e4100d83b72d4e4100cfb72e54e4100ca2a61d4e4100cebb72d0e4100ce372e10e4100c8b661d0e4100c82a61d0e41 (cond (Nat.blt j 5) 0x1015a261e996c1015a559a1da616c1015e32f661281015db2f69d281015d32f65d281015cb2f61d281014f261e992c1015bb72f98ec1015b32d364ec1015ab2e758ec1015a32d758ec10159b2d358ec1015932d354ec101681936a0e8100acb135d8e8100ac2d35d8e8100aba935d8e8100ab29f1d8e8100aaad31d8e8100aa2931d8e8100a9a131d8e81015c2592d4ec100a8a56dd8e8100a8292dd8e81009f952dd8e81013da61e98ec1009ea129d8e81013ca1d258ec1013c21d654ec1013ba1d254ec10159e98facac1013fb72fa8ac10158ed8f94ac1013eb2eb58ac1013e32f658a81014f658f2cac1014ee98ee8ac1014e658ee8ac1014de18ee4ac1012ea61ed8ac1012ee1dad4ac1014c698ed4ac1014be58ed4ac1014b698eccac1014ae18ea4ac1012ba61e98ac10149d8ea18a81014958ea14a81012ad2a21da54ac10129a1ce54ac1013fd1e618e54ac10128a61e886c1012821d2486c1011ce192486c1011f21ce486c1011be18e486c1013cd8cae82c10148d886e82c101485886e42c1013fd486e42c1013f6086d82c1013edc86d82c1013e5486d82c1013dcc86d82c10138d8cad42c1013cd886d42c1013c6886c82c1013bc86d08281013b5486a42c1012e58ca982c1013a6086982c10139dc86982c101395886982c10138d486982c101384c86982c1012fdc86582c1 0x101acb72faa6c101ac32f6ea6810189f2ffb6281018972bfb628101aab72fa62c101aa32eb662c101a9b2f6a6281017f72ffb5e81017ef2bfb5e81017e727fb5e81019fb72fa9ec1019f32eb65ec10199a636e9e8101992636a5e81019db2f6a1e8101982632e9e81019cb72ff9ac1018cf65ff9ac1018c725ff9ac1018ed8e261ff9ac1018e61ffa9a81018af65fadac1018a725fadac1018cf61fadac1018c721fadac10198372fa9ac10188765fa9ac1017fee5fa9ac1018a761fa9ac10189f21fa9ac101896e1fa9ac10188d88261fa9ac1017d65fae9a81017fe1fae9a81017f61fae5a81017ef21f6dac1017e57da61f6dac1018a32e769ac10189b2e369ac1018932df69ac1017c721f69ac1017bee1f69ac1017b57aa61f69ac1017af21f65ac1016f65f6e9a810179e1f6e9a81017961f6a5a810178d78261f2dac1017856fa61f29ac1016fe1f2e9a81016f61f2e5a81016ed6e261ee9ac1016e6a1ee5ac1016dd6d261e9dac10179b72ff96c1016ce1dbad6c10178b72fa56c10178372f996c1016b61db6d6c1016f32eb656c1016eb2e3656c1016e32db656c1016961db656c1016d32eb596c1016cb2e7596c1016c32f6a1681016bb2f661681016b32f69d681016ab2f65d681016a32f699681015d61db2d6c1015c261ee96c1015ba61ee56c1015be1dae56c1015b61daa56c1))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x167967742c4460fcb768043f2dd201b76d95b0402e1d001488f804af4b04ee33966c66e6743b91e546706237d00cb74504ed002dd9001541f88bc3f2d92010b73218041f83f2e92010770b23aa0be1bc07c0ba8738041e438dd27f237b4da73a041f46802d94860157056873a852a076a3a56c10129538ccb99859a401d94d4176e3ad1bfb4c873a047b07e87b8799cdd800d93270403b65541ed95329053e88b49fc02e1d0810b8741804032dd101749531a04e87b54c424100b7634042dcc4201011e1690d9d6c83fb2ca010fecb48043fb2d6010fecb68043fb2de010fecb88043fb2ea0142a33474933e07800ba8760418467400001fc14adeda765904dccdb4bdc69de63262a06074a953a047901871db656c100ce068920f6438426546a97d402e1d10100cb003b6a5415a007f0714a03f50f96a1000005f050d3b699524132b1eb17916500b8734042e1cca0100b8754042e1d52012e76285fe0b832180615298ec1b4c983a0660e98ac10b8540807b6988241547620a0403e96793271716a30b762180402e191814ea5e21ef984a63b0403b659415384b65f26e817f010d55cd5ad594cb000000fc14723793713392bd56c6c02ea1d010ba8748042dd8c2015f50ba7638046f40194c001a76d95b07b654c24101aeb72ffaac1018c72ffb6a8101adb72ffa6c1018b72ffb6681 (cond (Nat.blt j 8) 0x4066642b0763f569a919c15c13951f47a449400001bc10f176e42e00ba97605f99998036a5481eda652905484fe499cae4a3f700b8752043c42e1d4a010f10ef00b975604ec8ed82e1486016f62952e1ce810b9540805e0f422d0f30ef985a62b042e615201001a4fa1d80e6bb07200b9744050858e8391ecc1a43f2e160106985b974a043c9af9baa55298ec162d6233ac00b95400421d4ca010ba7328054975a63b0769f98ec12250b9754805d5298ec1001a83b0909abc370047923d6e27a3620013f0fa88d0fd18b54dc2e1d0a0107e0b337f0a006f0b84218042c6a610824100cb425043f2c860133100390fb989c2c5e9d299cb0f91894fa9562b66b67b0fcb418043f2d0a0100cb94505791fad80666a24402e1d18167d19eb57d5381ae45f802dd95012750ba0fcb548055ec7e05896fc7d82dd48601a975439052902b80662b4d983a0429ddd8f911f149d8dc02994d41271b4da63a042d47f829c2a03f661201b5d984a042a0db803f6a50100b54120429c03f698c1547621a042a15b403bb5f44fe6f95f23b70fcb98804e817dce985c83f2e12014af00b9842042ac86a3b8d974a056f0d9765f98ec10b973280403b45ed6f20fcb73804a00b974004416a4a8476974a63b047e421d0c6010002e1cc81648f10c96e59ec04b65ea5f262a5e85f04f44cfbcfaccfde803f2e1e01 0x10fb2c1b080aa0ab1a8586981a1060c8281618902e5d4e010e1532760b05505d82c10b532180432d50601324005d9e892cdbb003b698c100fea6507f9950e417235a677b1a34a60f15fb5950e416e64ab0cb984804ad11d0cf021cc86017720619828cba4183f5657eb72ab4d981a043bd2548321a042a402a61541985a63b04214c860109e2d88c05ea7e598a621a065ce98ac1953a62b058ad2b4d953a0765f996c1d95e62b042e5d4a010b95218050a4057400a6521058c85ac029484c10e11c29428c824a2cc3406f84710b847b6b457132913e060d01c4adc03b69941060b14c9ee1adee0f58ac1b83da2b045918857d4598019484c10bc0875218041fc1f7b65d4a41087531806d365ce81531620b065ce886c1087310804046f6a80cb83180432e0ca01983a21b044e179f69ba8ac1015cd1a9a8d4c04b402195141060881d519d5bda81195ab9b9832e1d2010f30f400cb984045c43fadd20116acbfea9a050ed467053b53973472a1f71e30a200b86540402e18d0154b863a06d361ce812a712a52da983209042dcc8201417320a043b82d504201347c551cc8681b4d871a0432dd520133cb7d985a06dfa9968175b863a056c98b81d4c820142a614ca41d85ea2b06d3614e8101e0f26e50be43266b4ea5756af2e01250f70f82723e06bf0fb06f06e0710fe0cb4108043fd05d88281)) (cond (Nat.blt j 10) 0x43f6e9e010fdba88069d2d4ec13220fca7480432a1d20123e019e138dfd0ea55fddc97c4036dd9c1edb76590418a14c036e1901c4d873a0403b6e14156601ea1dc1da1d89cf949c3f5c2211e6062a59c95dd5b55852f5fe1fc0e9595c8d54df2ffa62815640ea4cf802a0742a4280a73218069ee18e81114c0032ea101193ec02a1d081019b12ddfc8eed5cccfc7887f44235018b59ad2d9fc4ee95c9d957906ff6ea54a415bf24a33d1e06a61fb42b2330cba748076e9d9641a7b953a0429d8c6010a73108046018986b42dd8c60117a3faed952090403654941316520a059f06a9084062156673917e063ac68bfa54ca4116fd76e95b04622a017f98f129df8958dcd85ec18e80ae00cb87404ea8417e16c017f18e9295f81585cd05e418e60ad00cb974042ac32dd8e013a716917b01c9d3b1cb5cd5d8c6cc182e6334f00fc062a418a27297a90a74bc2a80e65e65b432c37e16051bfdbddbd51f83d4021cc881b75d63b043d4288b0cb98280418032e6160198a732a046f818e616992c10f20cb853805ea2e369d6810f20af1fc00b843406e35d5281d75e63b0404aa1e80b97428044bd1bc4bae365d681b5d974a0432e152010b5421805521cca81012f5bd96ccdac190c0e94bb5756207fb1a06f44b973073a7ac7a87a2446c04982e6106013c032e11010087412052806f81d92c0a0f7 (cond (Nat.blt j 11) 0x41d43f6e16014286bc00ba8220402ea10815320c98218056062e018b4095321806152d8ec1984b63b04326152010c98408043f26120100984260662e9d68184a620a047a9d4e98ac1edb62090612dd4e810c4b9ec8c9c5a08975b62b040dbae65b076df996c194ba52a0727f6de815250c97548045865d698ac100e83b6e982417b8523dbae63b0662e8ca81009cc1962062065a46f1ad975a678187f061e41873009543507b6e50e411b25313660e810680fdb548047c4d863a055dbea65a04ca1e7a106f204b363fa9a81653a21b07657a8ac17220002614c41268064dd3061c018741b1060f8193e63d40f84021d4d810f81c1942e54c6013c188bedb7329055b002e1cd810b87538049a54dd8868126b7320158802e5d50106034025d48c1771127008f8192d241866061a803b6e54157057a7b306f7fd0fdb8480403661081276e7a9ac1ea654390612e54e81268b9da65a059a807a27782403994d41db9e65b04000965330402594c4100b96540612e58e810b9532804183677a0018e467377b7a57e5225009765305ac07bd6ed69d3ec193c0fdb988041835060afb6e596413fdc4d953a04321d0a0100db95707b6d4ca414c3f6dd2011ed74b962a05d2e54e815a2edb950907b6e54a4100fdb84052cd0e43f61d2010a76218055d7729d964110036ea141edba959048c0dc80 0x163c0c1b18f989039cd98f0ae1c186b736064acfc03d4076863f061e18ec02ea60c106a26a63c6220e50db8748047d8ba04c87dc3f0d8c18b8302ac406880186873306480fbc2e1886017efdb7ea6b04ee4bac4bcae5c9c0630061d418b50c19290649418fd064c4da63a04c9dfb96001976264063c4aa032e5d2012fa067a49d51cd395de81866060f8183c5e523c4a52fd2a323e62100a973504a846df2365d68106a060d96fc3214860185b932a04023e063addd419700628c30649c1921063b55e018375e02a227ec5d974a049f0023c6e8736065b803b6e941061a90067d81800298814100a6207055e55f41a34063e14bca72300a630504f882e18c20100c874404321d06010c8710804ee87e65c6882c11e00c84108057c212e5c6810ad008c018bd2e7066d9af0196226227454ba63a0612e98e8143e0b97418042a47c97ac794ba4998022c062e4b8c19b2066e5d8c193e5f6061c4187b0678c0299494126f43b13d00b9742056a82f48060b418250608d6b088f15358ec1db7e63b049a088c3150860154b732a049950a01bc32d4ca01db5e63b040066e929418e2062e8ba81ac980b8c1fcb81784af00060ad7b818710ad2ec1e92b90658019343e60fdba980419aeedba86907b6e9da410640fdb978042ac3f6e5201064b4ef56edf6ededba62907b6e9964100dba65043f6e0a01)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x10cb863805be07caddba56c1db8e95b0432e14a0176cb85a0418b50dc763804031d8c810c7631804299486010c65218057a69b2e1681dc6e95b04183e0fdc638076e3a4ac1dcfeb7a0432e08201ebaf98b041ae3dceba7a07fae0424100ba76704ba63b81b04b0dca6380772ba5ec101ee8a91bf599ccdc1aa47f8663065f8efc9a959eea54ca414ea0cba878076eba62c11ba065d41a2c066a5516d179edb865905d2e18e81a76b95b041a7a0ca763807b6e0ca4100ca87406932e0e81dcae98b043f72920101eb5eb0d883f1d8e0176300fcb74040372dc412fc00edb7504bf06acbf418694a03220198d9ec49819e97e273767f67d2ab062e046692382ad32a06123962b13e00b974604183b7323a4069f8dbc02ea18410630647717732394312ea019f018b56787c2a19e9cd019e433f1230fdb818043f6e1e011220af00b981205700b9852041a751f30659c19630a922a6150e4107676d18df58427062c9dde1ee5968142cc8d965a04321d52010c8541804ae00066e8cd43e90069bc1961a965439059b43f6e0e0100b9832049ec19ad6333d90cb975807b6e58a410f72a8749621a04025884810e60f608741080432e48601edb953905293b6e482410cb95480421d50601541920b04026f063f0c9819fc0668419ab6277fe068b0025949410c32e596012c3acac5fd01a24019801879 (cond (Nat.blt j 14) 0x52edc743907b71d96410a000c76400431d906015ef0fdc648043a039dc0ca86280432a192010e10649c18bf0e00c762180431d042010b2182a81eb1b6e1681eba852907ae14ca410ca8538040064d0192c76a852a06ea3a56c1001869068f418a76f2068b5eb11b8be57d89b49c0fedbd8f981b330b157a0b2069e818dbdceb98a07ae54ca410ae07406af3b72196417ad0fdc988077254ca410fdc76805706274c863a040372e4417e406c9d882a0ee4ac115d32a0e81a76c95b042c03f729e0100183b060f0029d8c810a9cadb87a041fc186223300653100429d9060100a76440429d8c2010da76380418736be067e5de10e8b95788394ec81aff70f067cc36e18a010db86380436e1920106399a958cc187e1efedb91090429d04201243f721e010a25a8edc7629041883f71d20139d3214e81edc852907723a56c1638521a0418e900182876b42d00cb872044dcfe98a04ffc03721d0111a00182476742922700db87004196522722a06185ab019e72b35b006784e801aed224061ed44f025876cb95a05676cb52a04182f853b91b058a49b85e92b07617a4ac1daeb87a0693614e81065c807fb37806b9418396a4066fdcf9080aad6a00254c94152f7b1dceb87a057111748521a052feb8529040062f818b427ae3e56c101fd1cdcfe4dc41abe5297357ab069a403b6e0c17b6ffa6281 0x17f033d06bf0be802dd94c17f3064c1dec1ab206ad018212a10dc8748056c17e96c8192d0628818606b86b6a94b53b0612a58e81eda965906a5ad4ac1a96b50b0436a5ca010da97480436a5060173233b72996410dca9480477f806986136a4e81a9cb63a06a4ed4ac16f7419320a05d24c868117000361d0601245b21f2d8a816f40018fc76706a8213298e8100dc8420437210201068d6125882817eba62b50b04361c860187ca62a04027c2a81280dca748040062d01b2906aa02801e42e3fae196410018b2062c418f073b069c01a767f54b742f06df1b06be58ad50ae2b929fc5212007807c1221240f71250dca418042b0029d048108d802d98f4384ac4006c8018af063b5ce01a6d618a1fc877ee3c3f43fc484489fe01af60ab06823e7e65bedcfeb8a07fae542417aafeb965907fae54a410cb9628059f5bdd9001afa0639dcc1cc81a6b498903210860106bbc2910e9cd48df73aea2810f00cba84807aea596415b684a962a07aea54241eba952905bbd9d510018a17e4280329d8c100dca74043c5fa01ae607b61290032e1d812a5062f031d8c20146f72606984fe81b677be7bc26362aeb95309056ac3a420bd0770bc27d0ba0ad00187a061ed0b5ca0fe01b65062e5c901a3f7be4a032b6280e35ac0e40a227f2a2075068e56c0183206bc01aac069bc1b5456a1ae56c10e10a7)) (cond (Nat.blt j 16) 0x418a7da7eb6b041a7f00196806ee4bdc18ab56d3f8677061941bc1e18a59c418f900b9523042d81b7036e076061a019a57f006cadd32d8e81062b5cb5d3258e81edc9659044818b5c9c19a07eb087421805d32d8a817772ff06a06c00cba7007ae9d9641182d4031d08c106bec18b400cb7400418ad061dd3c1fadd2d486814419f3dc4e52b040062903fae62010feba8804186400eb9650418771f96eb0a87418047067b4006e9fb29d9641065cdef81af32e40dc7418040371d1011c183e0a81f400fecb5041c5d25486810feca480419e6a4cb93a06e4f94ac1001b7e6f4061d8ddc196b7b606bbd2fc183c2bc3050a800dba8005e06989f0614bf0620637750da7218046de9f2d8a8173f001872373061b81a61060c819677b206b9c1aeb061a2a12d4ec12cc069f803729001a4d973a06932d8e8106eedce1cea125886811b014794efa5ced4ac101ba419607ab06b801ae40619c1a3a061ad2d258ad42c154fa5307c0a8410804183f849521a0436a1d201066d36bae6281d96e52b041a72a4d963a04006dac183d4ff3aa6297f7060c41a418632a9060bc2cc50ee06d06f07006e0716ed7672b700a7653069f2e5a81080060e93f0e9c182e0664a9062060d98a04060b01c40321d081feba959043a41a0006d9418f44a67a1060ddf060cc1bc18c03729c01068c4183c4f83a3622 (cond (Nat.blt j 17) 0x47b07ac1be03be06dd418f8070b01bab06eb46ace06ea41b3335b986d84f87901bb90679419385b0853b92b04edda8f1dba56c13b76c035d8d010d7631805c9828835cc860106ca07c83fc7fc3ae9ce013a773a862a05d2a18e8174a853a041a62a85b92b0435d886011a41ac7b50019ab066a818f006b8d80fa0787a6068940371d08100d7640041b2706c94371d02017f71bd53a525071c819e6060c41b6c7351f076ca95a05ae06b81b65063c0193e06dec587ee54ca4123600b9533041a6906cdcaeb9b04036e49810d65218046affad4ca410dca878041c2dc76eb5b075dbad6c1953cb2b06a172cac10fec74805bbb5bb25681ecfb98a07fb24824106bbb5bb21681853c92b041e836a14e01001be5065d038c1b7d37b0a3061d419b27fd06cd818b75797fb32306da81bf04240cb864805a88187007a0a3062999f18d019af0649018e27361c180184606f81be8cc002ea18810a84218041a217a606984cb62a043943fb21201780065b81d41f99dc2f42162637062c55ccff818ff73167d2018bd066a8186b62f0629c1b7737507d061bd481fec1b64076641e0006ef8196d062c15c8ff41d01f59d818fe73067c061a98b9cd074ea070dc1be0edc53290419a8066a9fcca0bb06dd4dcc1ec186d7f506cc018b32fb2072c97a1128329635074076329d314ec1311064c0454369d0601 0x10d86218041ce75b126773007907c0a0caeb98a041a20a86cb5b041c2642412c063f819c2e01cb5066f01bbfa84cb3b041ee54ee4ac1076062a09901c740729836a18e010da864804036a1d010da84180478dc441fca00b9203041a36a83cb2b05c76206dcc407f0da8548061532cec10019f21f906adaea14ca410761e90085312059b953109040067b41cee841920b05fa81d9042010019eb13a06fd0fc83e818ec068a4187406ebd50a6072855f41878568072d41e1de08cdbf08d0192e5f02201ff071801bbf06f841bed067ec196e064e018e87f258b2321721f8385c41cb35e41ac3ec1ad1ca0ba0feb87806e1ba56c11aea7cb86a04e0feca7805aca8e95b04006794192a06bf55881caf0688c186e06ea41c9dc9599af81b27070e81932145ad6f8f9b61ba56c106ee04cc1bed3eb576061c48b1bd48b418e122b1f10659c1be606e881b3a06c8a93618e815b67a21a80019e2067c94fc1cac301a20061ac1ba606f76f064be1d2e4ec11675ba3e26ae74cb53a0402d4c9417e8065895c4186c2276f0228070d018bc16612e06fa0f983b818e007a071d5f982a188601072985fc1bb22251eb0648578c7cc7c8906f81d32e0e8112aa76cb5b040329d08134e5363c36a0c6011b2831b90b041d8c42010019b7569061914d01ca1067d4186006dec191d907fdba088018fa5bc126))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x106de01c34288b1398195c8c1baa5f3718f0c067c5b0698de0dc985804bc8c341a366b806bfe54eccac1068bc1d625730708019ff072947a975429056ac3725d6010854108065d32cec15340d9741804006353400ba952041d394bd636623073c81b6f070ae54ed8ac1067bdc8db6f906e808897a52632953ba2b0419e64002e98cc1068dc3faea601068a9ab01ca4a9653290500dc9658041d35ba6542905dd41c770d8754804365d52016aba975329041bb90875308053894e588281600194c4c1601aa606aaa58f2c6c1d96eb2b0613658e8101162553b6fb6f71f1168010624064b18d019e65f152100c984205280b6f9dceba9a07ae995241feba629041a24eba620905d9773fae68152b0fdc8480436550201063b97d4acc01d7ec192506cf97a01cbe066f41c634fb067ed7cc036989417605f752706a8437261201953a21b0418e4edc9539052b8325502015275ef36b001a28071f41a66068c169419bf065c4196d062c41cf206d801bec06f985dc8f42d5ed48bd6a5c841b6a7889c7882901aec0ef1e12600a824712c06df81b6e06d9819a9b7216815fa1f24205f91ef1ff953b10b0654ec86c1069bc1a73853cb1b07617acac1228001a22066e55fc1cec0698018ab06f982bdebc8a45c48dd822106b9801948481065981b395a26fa06d8c1c7607d065a86ec3a028761bad6c1 (cond (Nat.blt j 20) 0x106f8c1ab206dadf7a073006bb5d72d8e81063941d76002e1ab17881cea347bc2801c77679075bc19b8073d16a41cb5076cd581d068c96f5584dc90ec81ae07b0feca98041aaf06ab5e85df5dec6949e83fb26201eb9543906e57a8ac16b006206cb41aa6c9ea65a05952886c1002c5a941dac581a2b36b0e87548041dc1cec0785b552700dc97604371d52015b80087540041cbf00dc98604372152011e2073c59b01c6a33907006fc819a76af3690dbf41cb6070b03fa152011c0069d403fad8c106a85cb63a0403ee99016fc00feba7041a77002919e01ce0075fc95a94fb071b56b81ca100ecb630617ad8e81764075849941a68975cb3b043725d201101a7800feba505d941ab00688c18a90618c706e33420cc81af8d96ea2b04007d67163e074d14941d7807532180419f6525071956981cb8071e403b2e8c172175cba2a041ae7415320a04cba5d2886c132b062d802e884c106af81aec060dc1941980076567559a98dc1d26072f01d6f075b41ba368a908dd65d3c41c3f06d8c1a24067f1ce01c1cb81bb55fe067667066701b2b069b987b0641a53fc1a626cd007532105b8cbf4b00b6203041abb0ff060d03725520111a32d6e5549621a041bf3ed96209041800068981cac256cca0d8541805afe5cf2cac1d8ec95a061365ce8106fb40075881ad8fcb067e5cb54f18b01cfb 0x6a32cca811448c1c803726001187f01c6573aebd8ec1d9eba7a0401236f7068841c3a7f176565398ca75a06629d5281627edca76904784a732a04372a1201001d3b067ec1c34067a44c41b3e0085436055c936ed4360985218049f42610860173c06689084a752a0400f86ec7918419b809754180425d4ca01062881d34067d01c2d067898801a84a9f901cf1072fd5b55a1b9d5b002dcc8c100b7325043c03e61520106ae5ed5cd5cf4032d8d4106cb4ff81b7720906498b30369d5201079da7e62b04c84a721a040079345c41874066a96cc02dd4dc10ed6e1074ac19eb0709019b95f70611217bb073a01de8072d81c95901a673a728187995ba63a05589af54f819a24267ae72e06af01a7a06c9cfe29d6d8ec1a85b63b05d6d88681732b60b0436ea120184a751a041b82610420100391ae17b98068f8dbc19aa6819e206fec19e45b5073841ab877c0708dcf1ccbb65d4e4106ad5b42c1b90a60668cd06aec1ab97a97a76bf2a600389ad819be6e6074a1a8c1ca13703a05ec5819e006fe56cc1cbd0aa201da50768c1beb06ad819d4e47068f02d42a4db4df01aba7a07767a8edba3290570699e5d6e8ec106290ea217258e81edc962907727a9ac106ca01b6e065370372002f1ac02902075f41cee5e6072e51387ccf14306dc4189e88067c075ac1cf75f75e07f55be001d7b)) (cond (Nat.blt j 22) 0x42905f16c406720688032e9d60116973d5bf0769c1a67072801a3506bfc1baa075916c9ab02941bfe064f4617d0d98548052881d81a3c7f4075f0182a7b20739c1b3606fd41a2e06e8c1bed07fa73b62b042f4ba65369ce8185cb72a041d8197907700591ce01da263572c548721a0432ea1601068c84d43c04fa572dce810608c1b81b7c065d40160734075f10074b59e53883ad6dc1e62068f1d901af60788c1e2128510182a5733e820219a8c1bf17b67ba13032006dcc2d8196c0ba077f40eb9542904c12e06c98013d731075e41d2a67600d9754041dfd074941e3e666073cc1af262d06fc41b340fe06ea4192c67f0ff12f06cb01b220d95418041b270f57fd954cb3b043d83c43dcf88215086010f46285faa62b20b043a41b7f004ddcac1a35071b81b2b7ef071d81df8077e8706bb5be18a1ebde941b294e006fa19e8206cbc3e43e81b23004d9ca81a3273a074c418207f20cba65804032e6081074730954ba3b04bd832550601130002f01c02070e82d96a01b800630bb06f1b3062d819ec5f506413072463a0a4073bd8843bc1d6e068b81c67067f1bc41de006dc41d2d66c065631076061a819e66d1e425d50a013ba067bc1c2c067d42f4296572e8e815c1c35070c41c2f066ea572d8e81061d725798ec106d9e54ed82c10658e172cca813802614c81066b436a08601 (cond (Nat.blt j 23) 0x13170e007e0dc952805b0dca85806572dd28195da84a042d5d0ed82c106f0b30698006bfa73b60b065769d281068e41d2a0d98218041aaa001aa50b10741ac85a732a045ad07f6006cde9c1cbc064fc1bf4068fc6069e41a69072d01cba6a4061d44b45a83f7216011a51a9feba609042b419ff0cba328040076a9d072c81935069ac6bde8c1bf0068ed04b2072e0193b0c87328041a740e3069901cb507e06ec90069988c41b2467f16d6af6b6381988068d832d4860130015085815ed5eb12200b852704406f981fc3254860113895a732a045f05006a1df01be90768c1cab068d094ab0db7528041a2f063bd9e019bf066e41f82b6632dd681312f01ce55ba26e9f98ec10d95218045de572cca81131010072a41c9d52d8ec1072a86859c8581a881d7c072901927068f5dd41be2068b432dcca014a30b5068d818e806e9256e18e81076f41a7d072d81a6b06506ed95e63b0403254cc1071072f371798ec106ede636dd6810dc54180402e180c106f066c42614c20125532cca81008543105cf8255086015019f32836a10a010018c3f818f9068bc5cd9904c9d9c1db1069c41caa068fc1d6e075801d3c074e97a8014c84814c18fe0a76737635e85e4068a01e096025504201060098541806576a0e8100d985404e00c985405cd5fe4182f301b3b06bec1ba8a84b63b06a0ed8ac1 0x1065b81d27074b41f21079901b24074f41af27302eb74cb32a0430a03dd4ed82c10fe06aa03f40070f888dfdc19af076063a5c077f94981ae916912e0e86f40fe0dc9828047f8f941d6163698a532a0418650729850db75480767add681727eb7f63b042d87841e801fd7f1077e81f6dd798ec10fc1320f9ba5e63b043dc32e94a012f043f06998a9c5b425d48601c75e62b0401f77eb7b807a9c1d24074804f44881c3806a8c1cfa073f81c83d41dc07b707a981d23073fc4f04841cfd3826150a010f9073c801f47e8073f419a0070d41aa0073ec1e3206bc81d2b06b801af07f8009854305eed8d002150cc162507e062f01a7006aa01fc2c429c0068a47c5f941aed7f57b207a8475a20cb9638041e34078078f01aac070c41a7c071073cc1938079d81cf9065f01e7c073f43254ca01073c01cf66e01ae6f9076981dac076a989256e99281b95e64b0520a106a8d4060bc1a7f00ba737043c870e3007adaf06a9efdbd41da206fbc1c2c065c41b41aa7176079073d01cf2073b81cec069dc1e77065dc4801933b95e63b041aa0701da7076957fc2614ca015c1c2407100ba603041a20068d990e172dd2810be383b41a7901906ab0361cca01064b4795ee41e2306b8c1cfc06ac5bbc1d7c062cdad8037214810dc8528052074e01a3f3c6db63ae9e81179a74b63b06632cca8120329cca01))))) (cond (Nat.blt j 36) (cond (Nat.blt j 30) (cond (Nat.blt j 27) (cond (Nat.blt j 25) 0x1060ac1efa0a05fb07b07ab81b2272107c844d8193023a5f3fa65439041d3e37b3a00c875380418e8eb9fa6b041c233e10c7521805184031d9501dc7ea6b040060dc182407bcc02994c41733225d9eba6a0767ae9681ba65329041979d9ea65a05ba419f4a53b21b041cb2001c85573078948f01830067b8025d4cc1753b62b0539568c8881be8064801afa063f08d8182b13a070cae9d4ca41136008e0182c06cd0183c7f907ba01b97a41a41ea406bd01c79729078cc1d65075841d3f074ec1d3906b901a89067905f81ee25e50ab0b9203f458c1afe53b1c18fa1a095cb64a044c963fa077c81d7666ba7cb63a044063f030b66c329d52011a816b47a1320a513106a8c298055673c5c3b07dc2c0006ba4182f18950873b001e2d074d48c8182606cb818367f307b881a178c18c1e7e06bb81c7306af82cd4d41d3f074ec5e04f56fc193727996c10d95328056f01d31079d1c847bc1c6b0b806073174706e881ae600ba7300418f975ba63a043ec036e608138fc01d6c735060a767a9d681ea7f63b040074b41972071941a6222a7fe074cc19b6071ac1ab607d06bc06804841e250ab52d7eb07ae9d981964074c5cd01de15450749c1ab408754280432dd0a010a8b74e63b042b490759802267fa074bd9f01c61066c81c6706ac81e418ec7c1a74077068f9f9c1eb6074cc5b04c429c1d29 (cond (Nat.blt j 26) 0x10065303041e81e7a101e32441df05e87a2076068073072a49cc19eb274278feb6309041922003941e01e782213654e81078bc1e7b5fe174079bd99c3f654e01341dec2ad77e4c1e7406284186e07cf5fa4187e0cba6380419e6081c49cd4dd306dc9e61cd5755627f070e8aa0196e003841d17881fa4079e0aac187f07185df04add52d8ac17ed071e81d35065b003ae99412a527c0080779c2f81c41e755f8079c4aa1de4187c31d5254ec1127eb7543904025d504175b974a045a403ae5d41063c49cc1c6f266d9feb7a041c7a7e0061cc02a17721c2dc1a96e01e68061d41b7f076e0186207ce01b75064e403b72541077fddd01c7400dc9820419b9068ac196106385bc41c2d066139184e89da7e65b05c9c1d71009f41871060f81f2d0b362d00d965405db432ea52010645b2079881e64076e8182529d4e8145c066d09854941b6040186b7b8621077ec037211812c572213ae9d4a41a75b62b049a81c25273064e40276061a81b72061e9b9c1b6e07ac818b80b527206cd89b56fc9ad78005fc077d89d4186906dc418796e606db4183607cb01d660c18b70b427126c0e5ebaf65b041ae007b009cc1867060d01f2a075981969764ba7e65b049949b81934072b41aa8a75b60b06632d4a8106bc02ec000fdc960499b27f7128100c9840040241c63013078dc9a8183e77406d98186e 0x41bf80648018bd07eb04c9ab44b41f6006ed1ecc1f6806ee019ea072c81d3d07ce81a402e1d4c17e07f2301ba3067066063b0182376c1b306fccb06fac61ba0638c506fbc366102011b30085402045d018e62f52eb2ef2f07f42f15e406efc0321d501003801ee42f7063ac1bf3063ec18b807e9c4b5aa04a01f6306ecc191ef1fb818c1881f351c1be71b6062fc1ef47ff1af06797fae9da413ec00eba75041ebe063998b07201ebc072ac1d803b725c12f00fec948045b902211a4b73e62b04193c060d41d77002e81ebe2f1063941bed063d418b207e8449da884881f3d06eb5e7b67e875c7f91a907ae818e2762074c832dd4a0106de189c32dd4e01007532305cd802e5d44107ad01f2b06fac1e2406ee5ef81eea2b02e00dc953804a98ba01f22066b859c1bb226a071e81d2700985360403fad94106ac802e988c11a3098320804e06ef01e6700dc94206536a0e8194dc83a04682532dce8117a83cb72a07fadcca411a106bdb6badd681853a62b0653694e810985318054e9c868153a621a047b41d610036614e0116d0d95318044d94e1c868195cb72a041aeb00ad818aa06ed01ded7a7072a8196e077d41cae27817a279064901ca200ad418a9061d8684a958f8192f003a81f41ea16242b4062a01c6a345e8607dd423d045fdd2075a4a90014acc18a7061d01f630e9303654c201)) (cond (Nat.blt j 28) 0x41fee1746ef16f07e881bf67f5066f818c1bf4068a08ac49c1f2700dc98407b7210e414fc2a000c87400432588601535feb9629052cc0741cbe16e12166f3dd4ee8ac1072a41f24754ba3b041eff336064a81c32064e81bec06881e9c192707fdc18f7654ba3b041d68060fc28373fa07f95b985981f7906fb5fb1b941f3007798029884c106d81af019aa066d01ff13fa6eb1c60691ab278101bfa4f40ed4b12a1073c12b81dad0ef52fdbfea6a071f6d9681011a11f61f25968107ac4bdc19ac003e01ef832f0648c1c2b064cd406f9419f97a0064801ff00778019a5075881b3b07fb2132d8e81063bc1fbe1646be00c965404707dbd0db723a9ac10dc841804007c94ca818fe060d01c26064b818eb07ee8581aec4ec1f6e06f89f841bf23c1be0067d07079a43cc1ef377b063ec7dc1d3d07dd81be6073801d6b71e00cb75205a06ec4400c9756041be84eb064901cfa06680197e1ed0701a56a895cb62a041b3300c9818fa0759c1c22064a818e707ed84f1adc4dc1f7206f89706eb98009753105ff03b81eee281bbb067bddd818f607f981f20060bc1f6906ef5ef01bed00db980041e6307bc59d002615041074d81cb90c95318045e5a8a54ae82c1076c81db006cb41979065dc197b2b64e13ef07a889dfadfe9ac1d8eb75a06172d8a810d852080400e507b941ee92fc063c01826 (cond (Nat.blt j 29) 0x419600a0bc18bb07aa01f6c62d63d07da018705002ea558100ba6550402a595c1241d38071e81eb37e9068d01ebb067c832e54e010075435044cc361d4e010f8753804d88182307f981a3e067d019e40e8375135076ac1ef9077c4bae58ee82c136675cb62a04be41ba2539621a040374065a01c7207aac1a62da7ea6b044061f419f5065fc182a067cc807ca81c6f065dc1fb9064d1ff04b81ced06ab41aa787cb95a044b801d50c011294a34a812e5ff53156c62f12b4eb00dc01964071b019741432e54a01076c01fab078f01bf700a975704369d4a0100db01960071a01970064b41ffc0a08c1876076b41f671a26fd17d07ec01c240608c1c3413507cd5a8c1c41c22073c81a367bd069064f41eab0a0b418d62c67f4079841bf4077f41aa697ba65a044bae7a996810d87528042f363ae5e8107ba400819bd140366064e81c62065a81ac1bfc068c1edc4bc1f2f073b05f19f5d405072e01f334419372330649dbbc1d3806a8019625f17ef529070b1ba7b7254a4133d84c953a04030d8c1937070fc196706806fe41a2d7b412c07cb01ce917967a68d849753a041cb407cbcd07cf4186c0648c1ff26f317307e981bfa7f9070a9f07a84e151e61f2d96813280f8754805fadfa419bc066b0cb1b8c1ee14ac0b34dae18ee88681076e0033e064c81cf44f40fb061a01c3a0658818ff 0x106484de4010c4081061f9cc6e82c1973ba2b04365cc60100032151c152423f07ce418fbd8ea65a041be3182e803b6066a818c1d72068b01a78072c819ba063801ff20629daad3b59841f6507a3a900eba63041a7f060995d419a6068bc1ebe66607e8818ee00ed019a8061075c018a50695c1cb0066e019750a19018be07fc018f0601ebd069f81fa1093ad8fd5d018ed068b999403b30669c19740a18c18ef07af01fa0072bc19b7062901a165c1a7d7e663b07df01cb107ba81aa1061064068a41fef0a0841c79069e45c0ca41de630c9818ec664068b4406efc28700b60a60d85218053fb63ae568107cc800653b0066901cac066d01fec065c42860063b01eb907df41ffe16d062853501a7624c8c18e9661068a90072b81ee77fd069a01eef068a018ba07d9c1d22974ba3b04db00371d50107fd18f19b01d3406dc81de100a6545041ea8069ddf818d49d41f760688c80758c18f00cb621804d9c8cc187b54c963a05532d8e81337feb620904bb41bb3077c0ce8186a00ea0197c0729019ac07fb819690a0e018e407ac41f75636666074b81b6c0a1ac1fa9edca329041dba24c501d63072941ebe7f4068fc1ee6067fc19fd70032e548163f07f880325d40175c963a05d5328ec138db0b9d8f41901baf954a21b0419ee2f2331077ec3fae5601b96ea2b04037f065cc1c7b0668c1fe5))) (cond (Nat.blt j 33) (cond (Nat.blt j 31) 0x1c8db95a04325d06013ed062da1325ce816803f30679c1cef067dc18e4061a11060981ca906af400cfc819e6073b819f60a706d6ab078cc28380638c28e907f941fbf07ebc1e61078f41ef907bd41ef3071f888c287e06df8283e0a0d81827072b8182522a00c9850041ce906aec1ca723f3c1e2c279070a48a88b01c3f26200fc019e4073b81f27078c4183d0cd07ef41fad07be41c7c0a1f01b7c85da64a048ac1f64069ac064283c1ab3ee067881cea067c828346c96ac0c1ec1daa073b01f25060ec1aa607cb41a640a36a7063e01fa50a0a8611aa0ed4d84193c141b41a6a07907bdc1e6707dbc1fb7081e21075d01bfa06ec8df4ef4dc40683fa996013ec067802828073a019f00a16a500975420402a5d54107707699a901a41e6306e8818f407e84025d5001064dc1ef207ec8ec01a6507da801d50981974a62b0520a0d4690ce8282d00a9653041ce407bf41833069f81f25062dcac8db52079ec03ae88413b83743b33aa3b406e9403e4066e01ce0067a01e59f418b50c1c7a0cba9580418e407bb04b803e2066d81cbe067981ffe063ed9cc1ded543761b04c0729cedcea65a041cbe07bdc1aae06e071060b41a7807bfc1a3800ea7650419f7068d41d19e018e907dd81d7506aa4aadfc81d31077c81d65060d199d106380cd4df01ee807ea0784cb73a042c4287b06fa01bea (cond (Nat.blt j 32) 0x1a63b91b0713694e81549cafe98a0403fae5c167447c0feba6805db6e1681eb85409057dc32a15201639a85d92b0405c1e3f076901f77066f02929067818941a3207df419f467606dd0186007adc19bada5e92b041c2f63a521a041f25014078f135c1e7a0739428b1076841f74066e42926066f721b656c1067c19c403218d810c83218041e6167062107fcc1ba80768803b6e4410feb968054eddb6e5681110c8507a900401e73072f81fef075fa58ec86c1078b54e13ef136a0e8107a86a0facac1009078c44201bacc84d63b04fec1f2e07fd026fe064cc1da906ef419fd07da019ad0679428fa066c40181d6406af019fc0749819f907cfc1dfc004073f40289066d80241f3400807cdc01c1f3c00607d8c0141f6c00407dbc00c1f7800207fcc03fd067c418ee066f81cf9068842c9ad8e31e98b063f81bb31c1b376b707c08ba41df506efcf80e9c1e7200ff019f0073e81f33281cf8068802c5ad419bd34b7a506cd866b607b079dc1926370009854206632e56816a50738018fb0a2ec1eab3a907c8c1fe3077b028606a86b80768019f606ef96f4fcb25b68ac184c963a0403f7067ac1cf3067ec2b1ac061418f807c801fe02028b807aa01de90798819b87a0064841fae076b4283307fc819306a8072e4588193a06b84b8cb90182a075a41d7d067cd9fc1a56e8ec9a8c1cb7 0x59bc1be463c00da864044062d7a54c424107dccd0c7310805ba8187f4e97bb6c007ac42b01eef074e8286b0708001d94dc1da6e95b0418b100a76510403b69d410da75380400a20a30a707aac1fc298280293007ba41d340a1a41df007f8c1a280a5d41a2c069801c2457c00c76340431cc86010a18c1bf8076f81bbe077c81e6007f9c1a7c6f72094ac281bb86701c287900fecb10403fae5410629c18a8c4db73a0418a86b806acdcee14a810fca648041f6c3daf0007b07a07a8c2801e01de807eec1a200a5b41a240a3e01fe1069d9bc41dec076e0032a1d81cadb98a076e54ca4106ebd99ee1b656c107fd41ebd074981d280a0f41a3406fe0329086016a506ecc1de1078d4186b6e800dba42041bfea4b862a041f3062b0dad07257cafeb7a04187c6ac001f3a07d89ab1dae14a81001cc1c01b41e7807a801a2d6af66007ad81d210a0c81be7076ec1e2f6b0738521a0729b656c1eda8529043f298e013db918a1b8bae14c6416e04418356a2001a81a41e7206d07ac01cfb0a39c1db707ea819ef0a4f019f3601a276a865a079e9aa58e97d9b9d9e4282c06f841ba7076d4029d8c0163706f981a6400cba760403f29d0107eb41876066f81fab6b976dba5a05a4d8a01b7d5f56bb6402a18c81070f0182f073801c6e0086313041f2000fdb93058ec1ee55faa53b91b06a0ee46c1)) (cond (Nat.blt j 34) 0x107b063b818237307bc070c020639c1882841d6e062e80dbafe9b04296a078f81c300c00f90a2e18d5a63d63b003e03d5306fa01fb707cec1da60a2dc29bf0a6f41ce463a06df99077eda9509057901d695bd6ab063cb1f6e9a81c7db96a05d2988681ba6e52b076e7f96c107eb400a59c1ef60f10ed0eb078e403fa61010fe8748041bbf0fe9848055078a1f88321d020107cc01d7b0a2b01e370a0a81dfbc4d973a041a6e0a6ec1e2007aa018a00e14f1481e30078b81c2266c0a09c65f3739521a05781f88321cc601281ce4dca96590772a542410669d7fc1d380038439c02ea54c1dca952907b6a54a41a95eb2b06ea5482416660ca974807136a4e815ad63b56507ccc1b660718aa4ec86c10ca964805d24c428107af418e1749631a0400b50bd078941ff80788c1e290629818b206007b0a906295a061f818ad061f5f881cb36ef061e9dec1bef001ebf0ba07af82d01efd075a02879070b81e2407fdc1a3c0a6a41e22079d9c9db981a6006fc01bb80629418b100d874204029d90010a0e418bf062f81f7d0786f5681a000b40b307af01ebb0b70b906aa41efa0759428760a2801e2107fd01a390a6981e7307b9029310cba98804000013c10087435041c6607189c85b801a3a06fa81a6e07f7220fea87805bb8f6ef0c76408041f99fc0195008107e0657752243028b6bae5a81 (cond (Nat.blt j 35) 0x4287507dec1de60a3dc18ef00ed9530403fa5541201ea4063a829b000dca81041e21202e803b6a141064ac18ea079a8192f064902074b84064a15f019311418f20a7e41da6004ccb07ce01f760778428f2063a81e7d0a1c01eefd95e92b041934063c41faf064bde901d36064c01931064d801310a3c01d2d074ac18a3181925229ee58e8107fac60029a51c4bc4a41f72076f428ee0a3c81e7d0638c29a90a2a8286a7fd079c42e018fa06498cdca8659042cc18ec063b418e4074a81d26a4b963a04187f0a863180429f1639521a041d7d07f9818ed573063bb61b94ac1063d01b32004ac28fe063ec00a5f81f2d12912212a12806be81e720a1941f6b076d828e707307206f062fc1aad0a3ac28f106aa829f7079c01e76062f07601fe52329354ec15fd1428a20a1a82862a74d53b041e68063c41b02ac3994b818f00a52818f8063e9fd018f2062f02bc299cee58a81a4b953a041d760638800a5e41f280ff1230fd06e06bd41e3707d981db1078f41b5fdc1e6b51506fcc3faa6201481fe1281aa40a7c41e6c0a0fc28e1069062e41aa707efc0354c94107fa028ea062d58e4663874a963a05a803faa12010798c03b6a1c1063a41e340be063b818e8073e329f54ec1063c400f80fc0fe0f607cfc1daa0a2ec18c18b307f8c1cf407990d381bec07eec1e367f0079a829e1073a01ba2 0x41aa6002906901c74063d418f6063801df0006a869c68c1b6a0a8e41ae50738c1aac06acc29603e80eba85804fa12fb1769d281c8da75a04293f0c85328041b6d067ec18bf0003b6d84106fd41c2f0a490192a006945e58eea12d8ac1436ba8320904282b0a29c5bc1bf400c873404017807817c1a0079f028b506cfc2a2e0a8d41fbf17500c98460402d9484100b65230402e9498100ba521042a3600ba6260402e994c1539072c41d2306da032610a010c9841804286e84a521a04325086010a1981dfb062e0321d4a0194a752a07236e9e814a62f3069cf1369ce810a1f10a419e1005a05b4f9403261581079ac28a406cb85905981b3e67600c8756041f6075c841a041864c7da65a0401d50401a6541090400a6fc1f6e16507db45a45ac1845984f81b3b0b4068063f41fac06bac1f2507acc1e7d07a8c1df7077d42a380a2982a670a4a1b9c1e7707e0b307d060f401d904810af063fd20614c186f69100cba86041932067f01eab07a9c1c7d071edb9c03faa10100a9842041dc1c3507f074f470c2824115ab1db6d6c16f8001ac1d2f67b67a002823fdb5209059a105948281060dc05c192413400ba963041be46756e009b85add8ac013a074d41daf076b5bc41a03060d05fc19fc731950b041d36073004ee1298868166107fe41ff50749369b94ac17fd0029ae134132138401ea2)))) (cond (Nat.blt j 42) (cond (Nat.blt j 39) (cond (Nat.blt j 37) 0x10083102043064d8606a87f6d8824106a88006ef81ce207bd8283598a753a041931068ec1eb1068e4de4e94a621a0401ef0eb37b064c4029d48c10a1069efb6e94a4133498ba53a0401e71ef1eb0e7008321204192206eb429b9068ec1cb607ba829230a6b428770a1c44069d6629d4a8136e07d4a507c064dc1930078de62e94a810078c38c79c7ac1ee70a4801cb707bac282a0a6c87801b429aa079c75d798ac1c4d753a041927068bc1925068b41ea5063cc3250420136cc8dba5a0652948681a53b62b0769798ac11a3002ec6ec78c29a20a7f41d6d068cc1a3b0f80a6b81ba207afc28f80629c1a66068c41f770a08832e5ce010db9738043ee5ce0154b973a041ce106588183d00fdb97041eb007088192e068ac1ba6068e41ae3068ec1e64068f03063d802150481101afe065d02860068e400aaf019faa985429041a2d073841a24001a2d068b81a33068bc01b9fea620904286700ea62504019480c106a8c282d0875208043150420106bd41ab906adc1a3c068f43a41a3f069801a61002ac6c86ac6bdc00a84250402a611c100c9844041fef06ae0021d0881078ddb0a5801d3907aac28e406db82a3d0aae02aa80a2e828b40a2c01e390a0f8c4f342094a732a041b7006ac81e74110a1d0caa419fdc5d984a041e6f0a59018af06ac81a2a067b01ab3078cc18e5181876 (cond (Nat.blt j 38) 0x41a2a00adc1e2b00adb136d4e8100ad09cc02b3069a802b2c4d853a0402b00e80069f6eb98ac10069419b7006901f6c0068c1f71006881a6f00a8c78402a407f8802a4dc7543904017d066c8017c0698c027d1bf005e9780027bdca73290401770a1ac0176068e001750679c0174068e80173064c40172edb52090401700a3b402750a3f8027772d009b419af009d5bfc026b066ac00a1dc3f9d8e010028750db76380402660c985280402640f50098c3260ca01009843cc00a1b1fe0023f0c983180400a1a818a1008f01978008ec197c0028661b1008e43260c2010028647e8008d8198023e00feca6040133064a402335be004c419bc008cdff4022f00cb98604022d00ca98104012b00edb530402290e3008a138800aa9419e3008982c0022500c98340400a0c069c00a0bc186500282e1be00282d06ea800a0ac38000a0ac01d8c48100282800764020400fa2222211fa0a7842a3c0ab841dac069c81a7a1370ac06007b901a71073a81efe0a4dc18e606a9419f207d07b881cee07c882b2207bd003b65d41065c41b3d07506fa403f6e5010719019221419384b1069c93901b655298ac10698c8ec1ebb0a0ea62e9ce81732a60b0401f81f40aaec1da606f907a41f01ca40083214041a6b06ee82ab0063e41d330aaa429e21f007d069bc1a7000c853404c06a801a7106a8432604201 0x42aa10a0d82b20e9886810b0a861b2341bbf06f802c6b0acc8d8018e91c48c6a42ba30e10a916a133201e3313e1f70aba2536a0a810aa9c2aaf0f6074a42bff069a01ea20acd41aa6076901c7006aa36ebf9ac10ed0ba06ed829ec07eb570bb12617e83ba21a041fb20a7841bef975da2b045f81aae075ec00b0942b310a1882c660acb4cec18e4984a62b045902ab6070d81c6412d0db9848041e2c0a9e42b230aa06f9c1eee0a91bf07f07cd82ba00a0b82901c6c078c028f80f21356b6074a98c41ca506ed988029ed074b17e04e1884324c860107ffc297e93ba72a041fa800cf88e419ba008e019be008dcd841a66008d81aa7008d41ae7008d0cf01b2800cdc7a8023206b800332cb9ea6b040333076fc0332077a00331077b40331260008ac1a76008a81aa500cb87b8032c2fb00cb01ce900cab21f596c100ca0598032733400c9f1f6e568100c8f2769d68100c885fc0321067b403213f100bff2369968100bfb1f65968100beb257592c100bf3176e128100beb176a128100be05b402f4c8da74a0402f516e00bc72365d28100bbf236d528100bb72369528100baf235d5281007976d3a8ec100bab15368ec100b9721758ec100b9819e700b9b136e4e8100b9089402e3c4db83a0402e12b400b801a3000afc8fc02be16e00af47c802bc06ab002bb065fc02bac4d963a0402b8)) (cond (Nat.blt j 40) 0x1001d600b0d8287d0b2842b68376063fc5d02b6c0b1801a7f746801f2b07ae44e45a42afe0abc82abe78d071c81e2b072818adcd985429041bf41e71e406fd4188b13636d2200c1c261ab1ad0709c6e46b9505882c11a90091b113b36b1340b0f591e50600b1f82b65373063f1a17d1666c1e660a1e82ab30acf43901c2107ca038c7e44d86f01bee0aaec4a81d3d0b0cc1a7c07ad84a42b690a88c2a270b0d4506fac68c2af3076c803b69dc1754d63b0723a9ce8106b898cc1abc076d41c220ff06907f946c000b0e551e1702c7a0ad84dbc18f8585e42ab7078903f058970798849858c03f2e5011311b70af8428750aab82b380bf06ff01f230be1f40abd85074e02c2e069dc1eb10a1e42bb516c2250ad912b81dbf272ebf9ac141ce57f2536e8a81182865217d418f706af87e01ab80a8d81bfe002c35446f5806fa81beb0b1d82b3d36b063d1212e1b40aef828720aaac2b350bc06fe41f200bb1f11750abcc036a508106f942ab20abe81d340b0a81a7307ab42bb10a0fc2d41e610a1d42b3a074f45a44bc4d532c0214c0810a7e429fd6282428300e862c063d24f6e8a8198dba5a058ac7cc6b82fc64a7db7fe6b05cc91ec03ae95410a8bc1bf75f4eb75309069d758ac14f30028690aa8829ac074b02c6d0acd0d8818eb0ace01bba0a7c13b86a99cc7e01ff3002b2b0aea02868 (cond (Nat.blt j 41) 0x10a39c2b20073cc28eb0aea82bb20aed84c41dba0a9f01db51a3070b81cb80c1d2c0087542045e1b070f83070fc0677072a41ce806b8d0942977002ba71291f40ac942a270a1b81a028e40abf41cf00a3a0297c0aecddc829b012d1c1cb017607bb99e4036614017390ace81e610a9d81d28070c1aac2073981ae14230a5d400aec42ce41be0a6e029b60b10fea758055321ce812fbea73109048c109400aff002a5d4c107ab4029d95c10600a2f02af50a5d029e90b0902b7f0aeaca12f246e029b21600be5aa06aa4c0c854080551d8428106cf05a02a6d0a9c42a7500ca621042b01e336a785d962a04032e88c11260ffed96109054ee586813fd0a1069a000ae8c02150d415c28b30abb01ea30a2dc296b0adf8eb06a82b760fd076982a68076845d45bc1b35537620a052f120c85318050614c281075fcf0af1ed0ba754807b69cca410a1ba529cc681535002b7b068d900a2b02ae5072e028ae0a5902b773a51a30adbc2b750a2881e66078e85e02b2d0a6881d7a7a900da62305685b07ce41d7e0708c2a2800db627041e7606ff84e85b05981c23985a21b044d84a403f2a5014b206fbc1de6075dc1c791e5255da529d4681517620a0402144081fca7329045ae629cc68152c317620a041b2408531080400a4f828a00aae41d630b0c95abb69d4a41070b03981c2ea73b21b041c2f 0x4297d0adc08b02d223b0229125076e41fe50709c1ca333487a963a04c8c1e26070b41e3e002c381f90a3ccbd02ae8077a01e350b3d952e58a81078887d81def0a9bc292a0f10b2f8019501c1485082abe0af0ace828b9075dc29ff0acc1dcc1d7607ee44ac1c6e2a91bd0728c007d982a6d071e43f43e44f0036d510106ad82bba06ef8b0aeb01ea7082b340a2dc1fb767e002beb073b45c429f4001dea0b3c002e58d01654b93b0402e595810b2d82cbd074c02c62eda6509041bae075842afa654a32b05dcc3c41e7c0acb41ca40a9f42bed0af9c2be50b93218041b7b00ea325041bb516813800db84004025cc9c10ae842aa3079f0321c860116687b962a0429e8072d41ce107be9dc81aa9073d86b82978073a5e8c5bc1ce8001eb50acf028f9102c2607aac3836ffaa6810b96218042a7477e001ab8071ac38c18fe06ec5df53a02a730029af077a028f70acc01d230af98021d5141174074ec20a7b01eb00ca002be4301cff002cf643a0aedc2be30e313e07aa13fc032dd58106a841c60069f44081c2807afc0073f81aea0a986e98c4241072d07c029bd32c001cfc0bf06ba02c2e0b0e028b607a808d952e58e81a973109042a3f329072c429ba001c42cb40a3b42b260aee0f982bbc06ba08f849c3e40368c941984a21b042a680029a206e00a762004029d49010b0a002a1d4c1))) (cond (Nat.blt j 45) (cond (Nat.blt j 43) 0x1071d8f906e02c7a1b50a39c28e50a1d47f908fb6a442410abac03b6a04176ea85a0614ea46c11ab1ba068c41a731f1069a10ec2b34001e3c0aab428f80b0c429b207884ec5732222e0829ae070d50a8ccc0078ec70aab028f70b0a01e203b01b712e1ab0b0c163210b19878819791f612b06cf4df429b30ae9829771ad43e0b59c1ab7067a41c3f07dfcc941cfe00ba955046fce1ccacd90197f00eba5104f081f253713a432b006c0eb86ac2be70a1835faa5a81fea95290400aa9828f10b0886b48c418eb07ce42be43ab002c3f1bb06cd8dd82aa50a3c02c211ac0b0a48ec2d31077e429760a6c08d0c8030a9882a60064b821e50639c1f38063a8ea82be3006e81b3523b077e0ea048c2aa40a3bc2c284360b08029fd1ac07f8cc80e906fc00b0f42aa30a3b82bff0b09c29aa0adf41df70a5d029fc232065dc69c19e11b8065e365bad6c100feba404df85ec03ad4941feb520904e842aaf07180df8e800077c86c8dd82c382350a9f828e90b0890c02bfa2340b4a8296f0a7dc8b4ee08c44af1dba96c1063846f403fa954110bdc1fbb1e000db52504bdcbe47846d8dd41b2f37837b1750a8e0dea1258c68137b070ec01af0a9e428e400732120553b222b0a5fc2b720a58c2bf41790aff10a82d331220d61ba1b22f900297e077ac1e600a4e01e2807da80077a8bd82a760a3842bfc (cond (Nat.blt j 44) 0x11fc07a9402594dc10b2d42c7f1340b5dc2a6223307df15f850ad8c2b650ace41f2a0b5ac286e1f81ee06ed840bb22e077ac1fbe081d754f806d8c2901f6001c0b1f8c801cfc0bc0a0ec059b242c7d077a41d730a84f617a06d8403196880b1f0f94ab828c1ba506ce840a9ac2a2907fa59a818340a7061c05e06a002c76190b1ecf90ab42881ba40b606ce430a9a81fe86690aa070ddff4d9c6b41ba70b200d2955d806e8c31f61ec0b5e02b66060c02bac0b50ac981b38007541205fec1fe60064d5582d720aed82aa90ad902c78179074cc2cc1b3906cd86b42a676660034429760060b1800202bbf0110b4dc0402d3d01027300f076b80381f7100d0a5f8030297f00b0a6880282a350090a9880202aa10070aaf40182cb70050b2e00102cbf0030b3800081e38001e6a078bc2cf20aaec9c429e20a4982d670aed42c610b0e42c371e23c282a06a901dfe07dd85a82bbf26e23423107fd0fd44e07079d01ea40aabc2a22cbafe9b041f6f071f01c7d2281b9062e5daea168173ba52a046f81df5853a92b0428b40a190287a0628478d921486810abc01a7b001e640aad429200a6f02baf26b0b5842c3b242824077e05909a42cec16343e43f3be2313e20a9fc8b81a3f23407dc02bb90b0c46f01e2906afddb6a568100eda91041fa6069f01ffe0b0dcca01abe0b1b403faa541071d418b1 0x41ee4060e41df707adcaa90a1ba49acd9c297d102cfc0a6dc036e61c1077e47f02cab06fd81dfa074ce63a9d6812a1001e41a01d81b41d41c41eca9cd90297a0afe4287c0a5f01eb426807480aa01e3e0a6a82cf3075841bb807ee8d9c2b2d00cba6505184ba82a0660e982c1b6c830a04296e1f2973b60b041bef549732a041d2b0ba9548049e4c074fc296d001c41881941b41cc29a20b3ac2cef0a6f040b2dc2ca90b7d42bf10afa42bf50a5d0287407ae4182e27f071bc7c8025d4c8133b0b1a14c5d82c10a5c01bea0749c9d81d3b074f10452078c029aa074dc1fb033d0ac8c824296a002cec0a6e42cea4bc241af3101d65762482a3d778d95f63b046c12f41d350af949a2616d8ec1074e8006b0637419c1b41af00ba952804297b0b3902bb60a5a5dc01ffb0087522042be927507ac41826074d81d3f33c0a6908dc6e01d317f53370abf42ea08601953a60b0429620018c18830a5942baa0097522053cc0065518066061756542ce20a6bc2cbe4b2268206a01f394b40aabc1e7d2751e50a19c1ff507480213d0a9acc941fa50a5fc1d2c01751f0650b38429ae1e427132e0a5901bbe071842c3b0a1982bbb0af9c2966005321105ffc1cfa2690098527041d2e17d0d85318041d28d8e975a04297ae97f63b041dff01f6420aef429600a181c9c061e75065b1c1c6d0a4f4fa4ac89)) (cond (Nat.blt j 47) (cond (Nat.blt j 46) 0x1001fc2882a82802bc2c01f8a072d89b89d53f0be82cb21461e90a7e41ef7268075d41c7f0a09c443b06fec1cbf0793240a6bc3e5ec430acc8283f0a0dcef42bfa6bd061d0ef82b7e06ff81c7d0fd068bb6e7e9ac11e3002a02a42942b829f77b63b206eb98b1af029ab078f05c41bee7e80728c1dfe07dec2bb4002ac2802b01ec1fc2b41f070a7d89941c7c4f92f70b2bc02550c01072c89a81ef3075c49c5ed002550dc100c95400429bd0a6e42d222ac1ec07df53e07d02af32b90759031be07fa41c3d0aabc2b3c1a10b0b0dd81e22061753a60b0429a20028c1fc1e01dc2a029f1260071dc1c782741e336717f002902981d429c2881f81dc1d93ccaa552460b3a45f81baa0fe96580440b49029bf2e50a7bc03b659c1075a821e707de13cc7bc2aee0b5e089028a606fe0d9000a407e0740660afb829a10a0ccea000750a3085e82aa807f8854ef2e4075a41d2b076bd3c41d6d2705f50b0dc1942be55c00a007507107407c07d0780a24029b50a6c42cfa0b0802bf80b09029a30a28c1ee8060f41dfb07aecab90b1bb49bcdac29a10c1d6807f84db82b3464a0a5e47f65ce982c106fe8d074dce2a6641d6c0a5e800a007207a2ac3690a5fc28a107ae49b42cfe0a6e44077f07fc2cae06fe41dfd074d852a5001c81b81fc1c41e4d0a6c82cb500c8431042bfc0afd02c200a5fc287f 0x41db70a3b45d8bb01db81e0002fc2f43983ace00fea9405ccc7f81cf60b1f94e01f30070d42e200b1a02d2c0c1bea079e059c80fe9758042bf3068b01fe20638000e80b80e70b70b30b3f8a982d2a0ada82af90aadc28773f5063881ce60b0cae9950e41062ad8a9bddbf02bb923b653ba2b0400be0b10e50e40b70b4f4c8d20a8b910b0062f0c2a527c2a320553307cac2dfd0b7ec2c630acd8aec2d270a0918981a28073c4306f9428740738c1cb0628073f61f6d9681002f838c2d25079c458036e5d6010afa01fb1002d03802cc2ec38440a7d0bb597661281072f08fc1e731f43a90a0dc2cb6d9fea6a041ffe0a19829be0ab901c381b60c00be0b21f6138002b02dc2ac2e42f42c3b0b0d42c3f0a6f828be078d41e3676e075cc1e383a22e200a8747041da70fea74804eb0622d002b42a42e82a02d02b861c2a230a7b54982cfe0b3c02cb8742e3c0b0e02c320b0f029bb00fc8440428ba07bfc1874078c9e84286c060e41e34c8fea7a0403f2d101067a75e63b041de5226718a800b30a80af0a40b50a30829e80a7902d2d3c60b3ac2c330b0bc2c2d0b0dc29b61f007bedcf01870078b87a4bf01835078c01ff43a12642270ad9c1b0d0a6b800a20b40b20a78c2d2c5202fe2f30b2a02c6800db942041fe06fc0abf01ff207be42ab80ad94afc6a802a180c137e0a69652ea0a813b4) (cond (Nat.blt j 48) 0x100b10a8402cc8c0310135063c003448c03594d4100b0b8bc0303f84b01ef400b0b8c402c3f04a50c5d82c100a0ff071dc0283f81f3f00b1250a8b00283e42cac0090b2840202ca20070b28c0182ca40060ba9c0182d280050b4a40102d2a0030b4fc0082d66003c43f83fdb2d30618032e986010a0e41c690c18e200a62110439c5e800ea0f40ec0f20fc0fb0ed0ee610b41e282e92100a0ed9b82cb00b4c839cae9cc428374a737016535b982b6307fa4add5a02d3e241da406fe4032150010b9c81af0077841e7e08542080438c183b0b1901c6542200c8640040319514100cba6404032d95810acfc2be80af901ce32bb0bd1742e70bc0bb003ac39039c3bc38c3d43c516f000cba9405580cf82c720b1c02c6c0b1d829f50a3d41f3a062bdef0c801dba061d0ef429f33f73be079bc4071b41daa2f9076fcf94998187f00ba875048c032ea0a013be003c43ac2f42f829f20b1bc28f27b90b1b49b89ccedde98ef48b800e60bf0f00e20ea0be0bc0bd3168dbad4f0ce860a0bc40b1b82c6c0b1a02c720a7c428f107cd9ee0bf0bccee429ef3f33ba079ac20b3f89b49c8ed9e94ef08b400ef062a8186f0a3c01e657f007694bd01dba3e0261079b1a072b727fa9e81003b02f42ec3b42d2f0b48c79070afdcb819e8287c077a85a81deb06fb45ec8bc8b88a8bc82b3607cb8036d8941 0x1003081c92061a400c5c58b800c1c85a01ef500316c0aab001172fa0030761a62e9d281001bc5c41a440750c5881dc182a0a32b246137012c743a60b042a6f0020a2c8008d077e80082aaa00206607cbc009606707cb402458c4e81b8406406213c06606813b06b3ad0b4d836e6160107ad6576a0a81438060e4aa41ee706084bb00085060dc00dc06c528431a0400cdc800d62e00035c5981df00030b5d40082d7600270bd00281905844f0c0b5c040084210042a3c0b2cd50dd82c17ad004ad613f544b5969c7c55ca18032151810b5b0dc818ac7b30779f69798ec107ae0b90abe952d8ec107ae4aa0b950a01deb6ae3b30b3c001d2062ec02972bd00b6c0210c501))))))

theorem ok : empty (outer blk 49 700 50 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_case1Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 49 700 50 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v566 : CC8.value h 566 = h 2 3 6 := CC8.value_turn h 2 3 6
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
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
        exists_eq_left, v3021, v3038]
      cases h 11 12 13 <;> cases h 11 13 14 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021]
      cases h 11 12 13 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 2 3 4 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v566, v3567]
      cases h 2 3 6 <;> cases h 13 14 15 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v566]
      cases h 2 3 6 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18]
      cases h 0 1 2 <;> decide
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
  [[(1656,false)],[(1929,false)],[(1383,true),(2202,true)],[(1383,false),(2202,false)],[(1110,true),(2202,false)],[(1110,false),(2202,true)],[(2475,true),(1383,false)],[(2475,false),(1383,true)],[(3021,false),(3038,false)],[(3021,false)],[(564,true)],[(566,false),(3567,false)],[(566,false)],[(18,false)],[(3567,false)]]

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
  (cond (Nat.blt j 26) (cond (Nat.blt j 13) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x1003f80372dcc1001e803661c41001e003261cc1001d802e61d41001d002e61cc1001c802e61c41001c002a61d41001b802a61cc1003b80372d9c1003b00372d8c101b00d98610406402e6184101700a98650405402a618c101500d97610404c02e5d841001c40361d8c1001bc0361d841001b40321d8c1001ac02e1d8c1001a402e1d8410019c02a1d8c10019402a1d8410018ce0098765040061300261d8c1002b00372d4c100800987530406c021d95410190087653040000001f040261d141014008764704007f00dcb3304007800d643504007600b643504007400a64350400720076435040070006543704006e006543004007100dcb23040000000f04021d89c1001a4035909410019c0299094100194025909410018c019509c10018401950881001ac0358c941001a402d8c9410019c02d8c8c10019402d8c8410018c0298c941001840298c8c101f00a6321040740258c94101b0096321040640218c9410170086323040540218c8410130065322040580290c8810143c0190c881012340190c80100000027c100dcb1304020018c84c100b004321404024010c848100000033c1006320304010010c81810000002bc10043204040480288414101000921030403801c8414100c006210504028014840c100800421030401801084041004003210304000000df0400c84041 (cond (Nat.blt j 2) 0x40276235dcb2109040274fea2109040272fda2109040270eda210904026efba210904026cfe9210904026afd92109040268ed92109040266db92109040264ba92109040262da7210904026017d987210904023efd6210904023ced6210904023adc62109040238fb62109040236db62109040234fa62109040232da62109040230ba6210904022ea96210904022c13c986210904022afd52109040228ed52109040226db52109040224da52109040222f952109040220e9521090401fed9521090401fcc9521090401fab9521090401f8a9521090401f6a8521090401f498521090401f2f6521090401f0d6521090401eeb6521090401eca6521090401ea65421090401e81b0f6321090401e61aed6321090401e41acb6321090401e21aaa6321090401e065321090401ab09843280401a908743280401a70a543280401a509543280401a308543280401a1075432804017f0b4321804017d0a4321804017b0943218040179084321804017707432180401750543218040173084320804017105432080403003fb6d4100a00fedb304013d00fdcb104013b00edcb504013900edcb104000000ef0403fb6941004d00372e9c1004c80372e941004c00372e8c1004b80372e5c1004b00372e541004a80372e4c1004a00372e1c1004980372e141004900372e0c1004880372ddc1004800372dd41 0x772e98a41008cffb658a4100d9b72e58a4100bdcb8aa61d8a41008b7fb6d4a41008affb694a4100cfb72e94a410089ffb654a4100ceb72e54a4100ce372e14a4100ad2a61d4a41007fffb594a4100b94ac261d94a4100cb76e990a4100caf6e190a41007dffb6cca41007d7fb68ca4100ca372e8ca41007c7fb64ca4100c9372e4ca4100a82a61cca4100ca47affb58ca4100c9fb6d8ca4100c94bf372d8ca4100c8ffa98ca4100c87f698ca4100bffb698ca4100bf7f298ca4100bef7298ca4100be7ee98ca4100bdf6e98ca4100bd72e98ca4100bcf7258ca4100bc76e58ca4100bbf6e18ca4100bb48d6a618ca4100226c00ba89d08fe61d8ca41006abfb54ca4100af772d4ca410069bfb6d4641009b08de61d946410068bfb64c64100ad4683fb72c241005fbfb6e8241005f3fb6e424100abf72ea4241005e3fb6d8241005dbfb69824100aa772e9824100a9f72e58241008e088ea61d8241005bbfb6d4241005b3fb654241009ff72e54241008c07ee61d942410059bfb68c24100593fb64c2410058bfb5cc241007cea61cc241004fbfb6c8241004f3fb688241004ebfb648241004e3fb588241006f2a6188241004d3fb548241009c3e98c8241009bb698c8241009b2e98c8241009aaa58c8241004abfb6c4241004a3fb644241006b2618c4241009e8493fb484241009e3b6c84241)) (cond (Nat.blt j 4) 0x147a365fedcb69040363fedba69040476fdcba69040474dcba86904033dfedc76904033bfedb769040339feda76904046cdcba7690403bd335fed97690403bbfeb97690403b9466dcb97690403f732ffed87690403f5462dcb87690403f3fea87690403f1fda87690403efdca87690403edfba87690403ebdba87690403e93b4fd987690403e73b2dc987690403e53b0db987690403e33aecb987690403e13acfa987690403bf3aaea987690403bd3a8da987690403bb3a6ca987690403b93a4ba987690404242effedcb590402edfedba590402ebfedb9590403fefdcb9590402e7feda9590403fadcba9590402e3fedb6590402e1feda6590402bffed96590403f2dcb96590402bbfed86590403eedcb86590402b7fed76590403eadcb765904033bdc97659040339db97659040337ba97659040375dc87659040373eb87659040371db8765904036fda8765904036dca8765904036bba87659040369334f987659040367332d987659040365330c98765904036332eb98765904032ca987549040277fedba390403aadcba939040273feda739040271fed9539040322a98753904026dfed65390403a0dcba43904037edcb843904037cdcb74390402f8a987439040378dcb5439040376261fedcb2904023ffedba2904023dfedb929040370dcba929040239fedb629040237feda62904036a (cond (Nat.blt j 5) 0x1a64b92b0405b7a63b92b04052a987b62b0405b3a63b62b04053b876b52b0405afa63b52b0405ad963b52b0405aba63b32b0405a9863a92b0404fc987a62b0405a563a952a0405a363a852a0405a163a752a0405294f4876952b0404f2874952b0404f0873952b0405794e1863952b0404ec874921b0404bd864921b0404e8873921b0404b9863921b04056f632cb0b04056d632ba0b0405a3621ba0b0405a1521ba0b04057f521b90b04057d721b60b04057b521b60b040579321b60b04053f632b50b040575621b50b040573521a90b040571921a60b04056f821a60b04056d721a60b04056b521a60b040569321a60b04056721a760a04056521a650a04056321a730a04056121a430a04053f721960b04053d321960b0404ad478876950b040521632950b040537721950b040535621950b040533521930b04046e874920b04043f863920b04052d521920b04043b863910b040529219730a040527219530a040525219420a040523219320a040521421860b0404ff218750a0404fd218730a0404fb218530a0404f9218430a0404f7521760b0404f5421760b0404f3321760b0404f1421730b0401ee417630a0404ed4a9421650b0404eb4b3321650b0404e9521640b0404e74af321610b0404e5215430a0404a236dfedcba90404a036bfedcb99040369fedba9904047c367fedcb89040 0x406e8cb8d95b0406e6cb6d95b040637976d95b040675876d95b0406e0cbad65b0406becb9d65b0406bccb7d65b0406bacbda85a0406b8cbda75a0406b6cbd975a0406b4cbda65a0406b2cbd965a040663876cb5b040661876c95b04063f876ba5b04063d876b95b040626987b65b040639876a95b040622987a65b040635876a65b0406335fe876985b04067ecbda74a0403bb95b764a0405f8987a64b040563edbf63b040561edaf63b04053fed7f63b0403b2a4e763a04066ba64db3b04066ecb7da3b04066ccb5da3b04066acb4da3b040668cb4d93b040666cbad63b040664cb9d63b040662cb7d63b040660cb4d63b040639b64d53b040637a64d53b04063564cba3a04063364ca83a040376b4c763a040374a4c763a0405b0987ba3b04062ba64b93b0405ac987b63b04062764ba83a04036aa4b763a0405a6987a63b04036684a763a0405a2874963b0405a0874953b0405fb571864953b04062763ed92a040625a63db2b040623963db2b040621863db2b0405f6cb6da2b0405fdb63da2b0405fba63da2b0405f9963da2b0405eecb5d92b0405eccb3d92b0405f3b63d92b0405f1a63d92b0405ef963d92b0405ed863d92b0405e2cb7d62b0405e0cb6d52b0405e7b63d52b0405e5a63d52b0405e3963d52b0405e1a63cb2b0405bfa63ba2b0405bd963ba2b040565876b92b0405ad))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x7b73eeac101b9fb73ee6c101b97b6bee6c101b8fb73ea6c101b87b6fea6c101affb7eea68101fcb2eb6e6c101aefb73e62c101ae7b6fe62c101fb372fe62c101ad7b6be62c101acfb7eea28101ac7b7ee628101f932eb662c101ab7b7ee9e8101aafb7ee5e8101cf263b6de8101cea63b69e8101ce2636e9e8101ee32f6a1e8101cd2632e9e81019ffb6ff5ac101c97a5ff5ac101c8f25ff5ac101d85cb261ff5ac1019dfb73edac1019d7b5fedac1019cfb6fe9ac1019c7b67e9ac1019bfb5fe9ac101bd765fe9ac101bcee5fe9ac101cc5bf261fe9ac101bbf25fb5ac101cb721fb5ac101cadbda61fb5ac101ca721fa9ac101c9e1fb6da8101c961fb69a8101c8e1fb65a8101b8725f6dac101bff21f6dac101bf5ba261f6dac101da32eb69ac101d9b2e769ac101d932e369ac101d8b2df69ac101acf25f69ac101ac6e5f69ac101bbf21f69ac101bb6e1f69ac101badada61f69ac101ba61f729a8101a9e5f6e9a8101b961f6e9a8101b8e1f6e5a8101b85ab261f2dac101afdaaa61f29ac1019ee632e9a81019ee5f2e9a8101ae61f2e9a8101ade1f2e5a8101ad5a8261ee9ac101ace1eea1a8101ac59f261e9dac10179fb6fe56c101797b63e56c10178fb6fd96c101787b6bd96c1016ffb67d96c1016f7b7ed968101a8e1dbb56c101a861db6d6c101bb32e7696c101bab2eb656c1 (cond (Nat.blt j 8) 0x10ab0a90aa5b57ab46f7a54a147d0feb988043fb262010a60a2064402b41c1ef55ac1fdda1d99cf94dd4d49bc2e1d06015ae132b4c973a04a16b07822907a116aca9551cc86816672105cc82810018ad0873218042e1cc6011ea5cc42416b60043102041d42d5042010178dccd581ec890b7621804c5a1973a62b06d321ce816b0165016fde801d1fe988c01d94d414bd4b507100eba9104fd018740fec8780402dd8d010b763080510ca87380510e200fea9505cc1ca02dcc86010065300049d7fa54c241260324c76e95b0721ba56c149db2a16816b60fec74806d3218e81da8532904ca18e14868174c853a0598f217a4ac1016adce9db0c06a7e65ef5b34a2791f8f882dd8c6010ca8748043faa1e0100b863605bfdbdc0194c4012650b83218048c2d32a0e81a83ed2b071db656c162a953d21b04072a3ff000005f053f10d1000fea940418646f86f66f46ee4e54e11ff0b84218054f83983fa612010fe98580403fa6101984a63b0661298ac1a985439043fa1d2015650e5da65439059946cae32996810b87548042e150601547621a0405ac6b037f2290b873280400c6a50d402cc000007f056c11e528ce8f2bb662810a9321805ae949478c05690fecb9805bf4fd43fb2ea016f60fecb8804f943fb29e010feca8804032a6041000003f051bf729d9641782e9d8e0100ba8760406e9 0x1dba9659076ea54241749521a047edd2a58a814787a533074a621a06e9b54ac10cba648040062e9a99a9c18275b80edb98805ba92f5fe83a4193d5a700feb8405ff4af36e54ca4136312f2756a6b94d53b0402e5d001087410805d24c8681076410806dd354ec100db95504036d4cc11e957f0edb84805fb5fc42b58a8025d94c100ba7420402e9d001baedb7a043faea20157fa84b53b042a1d02010ec0a84108072bb6e2810feca4804aa4b963a05d258c68153ea4cb93a06e4f54ac1b93ed2b05b91bd0c5948281b93d21b05d24c428100036e54c16601803b549416be6ee749520a057b17a832e592011b5964d21b040063bcda4d946ce932d8e816a136242e84b621a04056c0f213c00ba87404008754280662dd52817730984218040541760b05d5298ec109854180662e9d68100010c4001415320a06a54c4241a9753290421d4c6010212dc868184a621a04cadbc00062d0029cc8c12e3063007b13812a1fd861d1f0566f5e000da73404029cc0c1062c02e1cc2012bf007a12f1291fc83f2e5e01cbeda9a051d9ded5a802e1d0810fcb74805ff028ddeea5950e4127306a5bf54b873a043f2d520122d2272730b5321804422a1a6fa65439072fb66281136001f01866a65da3b055b88d9d4e98ac10b8753804076626d2395ad74a321a0400fecb48043fb2d6010fecb68043fb2de01)) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x14edfb69a814eb4ce8c1d42e81dddd81d80064c1bf58b81e028458019b42ee6ff0a226a761534061d41e8ef028c02e610810b65f7061b818726ab0a36250a81740aa0ab849321a042ac45ea6a284b963a06125486810b87f301bdd0242ac2c42b02b42a9dc1e802b82bc2c00064a9bddbd8f73b52e061bd8a01c84e819ae32e0743b65fa07d5f2061a5a981f8e76f2402ea1c8116e00ba84704290296932dce81b73d52b044a83735102981d36e4c8241012e900a20cb9748056fc01a45ec063f17e0688ca90dba76590418832e9d2013002a5d08101badba8186b5ec06772f5220618d7f01984b819a23220683aa1762382bc6ed36e5ee060f419af67a5849c8763416520a0428001d904810cb64180460c8741805ab17c05e8a8a9ad8c6811c0299040120a01b917d5f7284fb060e049c197b2b56e6062063060f0184e8c1836102a1d060113b741950b0418c1c5c901d81c81d40063d1b85c953e019a50fd124065e0ac9b8c18390641765f270e060cc1a17a85d0bf03b6ea2015a500dba75052ba4d53b05222d06674a963a0432e906014a5631950b04f81068c828100a631206e8f54ac10cba318040063a5ad818365e745be93b4182a0f9065b56dd2060b8bb533751612a76b851569b4eb0874218045a8036ea4416d43802a1d081a74b53b05d2a54e811640edba78076ea54a41574 0x10ff7b40065210042a588601068e40364c9417ed5e0064859a01a3200a763005dec1ac1a6e9f64ec100cba640431d8c6010cb631805d32e8e810b747a74a521a071fb6da810ec741804077f6aa064f0032ea10100dba81049d0032e9d810787e05b3063c9afc02ea10c16a400cba8604329d8e0100a7653056f43b729e016a417decbf98b049a418e8063b86e419e4068b4eddc940219480100985230418a26fddca8529041869009532105bdc31948601a76b85b05cac1a329b656c10e00a306c0ca621806e9364ec1642edd2a14e81067dc2c5d2e98e810e4066a002a1048100a864004728fc03fb19201c6eda5a0695364ec1a53d92b0432e952011007627fd7b54b8841920b043900761ba3d92b06e9764ac10a963a521a040294c481076310806614c424101afdde929548429d886014f452622eb658a8101cdfb29d96411f70f877a33532fba6d95b072bb61e810b85218053c032e88601bad852a06eb654a812f7060c001a276a852a06ea3656c10cba87805cf8c8d2edd2e94a8101ca85b419e1062a8722ddb656c1b76ed5b0403654cc17290019397260cb7638046e818a56360a007276953c061ec187d137168066f18882b18a1898cf02ac284288f906c0bd9c9db0edb748043fadd2010cb74180432dd02012c50622e23002ea1081073064bc6cccee12a58e81481c57901cc19ac) (cond (Nat.blt j 12) 0x158fe4fd500b844f67d061a032ea5e010cba988041d4ae9ed5dfc32e61601654ba3b048ec3721d2012bf37836e326c8db65a043b71d2010c852180432150601c7db65a04185eedfa97542904afd85ae37085db62a04ca43b61520100182c0720e9065b01af2066981ab50ed54cba3a0431508601a54d92b04029d8c817fb00ba76504032e9d01122065f82912b4ef4f84f9432e996014fe65a1a006600b9520041c092b97b372f76cba5a050e2ddb696c100ba955042c43b1d8e010edb878050e83d028f6ebe62c12f5ecfdb7a042dc2d8037f2bb589f819f7067acae9d8d9654b92b047f08802883b21d2010cb96580432e5d6010edb658076e7e9ac10cb874804036e5841a97543904de8cb8321d5201ecfdb8a05df098431d48601c7ed95a0407ee50032e95010cb5218042a432e94e01068cc02994c014c0299500122c632000004f0400001bc100a985506616992c100cba94041930954a63b0432e5520100b952704036e48c100edb94043b6552010ed92180490095212040067b99e81f4c0aa350399c8f27a1627ff7e376a12e5f24429948601064c91069a4036589414490cba63804292e9b64ac100d9535040365494100d9527051cd3fc1f07cee9f65ac16aa0e712a1211330e87418042c43c8006791ec41cc0294848107f00dba2304036a484100ba92404036a498166326b133 0x727b6de810ed0fec92804077e13c13907436906d8819fd0e35f206ccc1a2900a5321041a3c1a736e84cba3a0504429400c87528041ab476c0cba84805df432ea52010740fe36306cb6952d8ec15e4a9506813002e9d5010cba72804029d4cc1065f021d4ca010a0067f40354c941068c01a2ec94d53b04d84032610010cb9848043b2612010fec84805d901d40063c0cd87d8a36129d4a8194a752a06629d4a8135ab832e60a0127406eb09e4012212173c3ba98cba5a0403b725010edc938047bae9f596c1ba5d63b043ba4f2e8a8192a751a064a94c6816a60093212076dd4424106e9419e70b75328054c5d82c1003a614a012826150a0100ed98705cb019b70e30edc948040250848194cba2a0404e20678401d50c010679819e20b6ba5d64b0432614a010cba52804e88029d4881dba753904006a9418740ba0aa1316c1abc0ab0bd0a70ac2b700dba6504036e98c16bb009865704261486010a90aa567067d82ea596010698018ab7265284b60ac0cba92804036a58416f60e2066cd700d96270432ea16010bd6fa06baa172e8a810ac0edb958042b43b6616015f90ad6f3061fbf6e982410b395cba2a043f6552010edc95806552d8ec16f0066f43b261601671ecfdb9a06169cca810c87328043fb21601ba7d63b0723b69e81170a74d63b04006b8c197a060b43ec1b20066d019b2)))) (cond (Nat.blt j 19) (cond (Nat.blt j 16) (cond (Nat.blt j 14) 0x17365665a2066bc8f07ec8ec3b2e92016ad1fb1af27a2322a872323e235262236cbed87a054b000659018508c4b4d060fc6943c56941a72066a1dece00cb974041c3523fdba910904a952a91b06e5764ac11ac57b76cb95a048dc8d0031d8d010edb738049fc8c431cc860100ba73205cea14a81001b6c58fe0197d76e77006ac4488036ea5411790cb9218042cae4f64ac174cb93a0431d0860106ae8aec182100db963053c03b721e0106aa0024c8401064ef21364ec106a8879032e58a01060a8980186000cb98404036ea4c10ba070959e162d9eb6e5442412e6138133266065b07cc182f26b6f923f2b20c841080431d8860123e00ba8400612a5468127ffdba95905fb09fc4de12e98e813765ffc7eda6a0400b13a67bf06dfc584c068d01a2e0cb95280421654f02bd001aa80af06fe9ef42d4193e3a406db81b7d068d01afd00652130419f500d9620041b7f7b717517206bc5ea42d81a2c72b068d94f4361d4a0177c0fb62a738dba6409041b730a4854a63b041f01bc3b72620100dc923041aea562069865d298ec1068b84917c580a90cba958041a2300d9520044d43b65d20113b00d97250403725dc16a6009721204192a0ae44032e948107d067c41f80329d54100da755045d82d832dd4a01096068c8a06999dfcde1a025d698ec1c75d63b06dd758ec10c97528043b1d4a01 (cond (Nat.blt j 15) 0x1dbed92a0403b6e54174a863a072fb64a816a676db95a065532cac10ed8648041ae2fb9541905db725681648521a0499c03eea54100edc9506a1764ac1c6ed95a048f72b6e628163b42126b1b3ecfba7a040066c04f5746f17906fa419f4062ed7c41e56062f5f9c1abe1f406c884ac8a09901aced832e14a0100b875104a06f06ac07e81a17972dfa56c1b8ed95a05dbb656815e62a70feb87804039d8d0127e2a1ebaf98b0439cc860127b2e90eba738041b4006ee019a5311905b8b062c819e97bc06bdc7a44807f48e4180eadee81afb84ed93a043a10860106bedd3b64e810e7421804f901c383282f47e46ec0aa31bb86b418a432707963c84a953a04a8a12a58a812b20792f367a76876c2b34f00760e87408047b71fb65a8174a320a04bcc8f4bd07e94dcfb068c6b004c30049cff01dc1bf57e306ac05d8006eb019790a26e406c986cdef01b6ea764ac12ff066f0eed500a952004ba818647ae7ac070b84841aef06ba40254c9410bd00dba53058d0ae0b8502c19b523c4352a81fa2a9a74d53b04ba9d2a54a812e100da87505cfc02ea54c1060db2fb6a281067fecb959045ec9a81872feba95904337a2e522f2e61ecc7eba6a04ef402ec1bb26b2a900036a544123b6af2391b37272360019690f65aa069dceb01c2000853250419ac77f06ae81ae0069a06d2ea548641 0x4196b071e42bdc84a881b0a841d81c293b64e8106bec1b01b81d81c03a90860106906c076070071068181b6a06cf01b6406d882859cce0a507e2e40a80edba48048f4e6f2a4b852a04f332633db8f95b05d32e0e8140898fa12dc8f08e40068d81a37069ec186e6fa071c8a8c1bc1c01c41b41c81cc2b41d01d439d902010065402058c819c1a18d01962063064478073b0b90ab41bad0b427806e9c1ca30658019e4068f4aac9f02d9486012e40e76218069bb6568162d0a00cb6218041cb6726954cb3b041e41f0b075667a76b95b041c4add5228231caed97a043fa98e01b83d92b043b298e012bd0edca4805ade932e0e81c76d92b053f7abf71e81001a2506899c469072f4ad49f89c819370e706eb95410906552c42c137fdafb98a0439d0420106a91d2148681073801b8900a7640043b69d2010fea648069db656c1eafb98a043a9d8e0100ea874040067e41a3d060c01b71064aa9d32c6c1a74d93b04a84199a81198ac07e3b3f69e810019f4067d49848bc1c30068e4182c06db50e01cac2a423906acc02a4c9415f30648403b661010ed8748061d2a4ec1070fc8d2ea550e415ed00ed974043b5d8e0176da95a0403b6a5410eda87806a1b656c16ad86ed95a0403a18d810e8321806a0f64ac1007654505b0e7641804019504810718018f4065c9433400cba7204bd83b2e9e01)) (cond (Nat.blt j 17) 0x125ba0006ac018f32ea2fc6af06bd018e7070a13cc1d670661402ea1c0100ba87705ba7eea54a411d699db02f0006ab01aab2e6066dd5fc1a3b33cc6db85a04031d9081063b41aee063841c224ed0758436e1d2010db873805d9eea54ca416e2c6da95a053286fb95329071b6e56812e5853b92b06a16e4ac1337001aa106b9418b806fe53901d38066c95f15a3b3ee62810b63390edc6ed85a04cd214f64ac1001a7d06a94be53e05801ae1062d01bf5072e13c1ce1486810bf0c7310804ab953109040069e4acc1c2cc95d92b05aac59f20f64ac11276b26ae2e306aec18ae06fa41bef4ba074b818ac6b8066881cb206e941b7713000c8530043b714e013c18b856863a06a9436ea1e0100dcb5105fdaa1ae56c100b532505d36d4e81a4cb53a05d32d4e810d74218041908ef2b6e1e814eb2f47836e9d20174a862a04bfc1b60ba8f95b045815a1db6d4a8107b001a672a14aa073f9aa01b7512006d9c3dda899f81aab061f81bb72f62bf6e02b306efc1972065d09a5c1d906b3b80b8069e55918f9fd82ea14a0100a532505d2e94e813610708ccf138cd809955b54ef6a3e56c1cbeda7a041b51c00069841aa5061e01bb306ee5488ba508c2c876f8a4b853a04ce18e48caedb7a0485c8b4fbd2f898c9800068f89e12841cf52ed2b62aa63b63d06a88187506ec01bb6072b0187367f (cond (Nat.blt j 18) 0x10a86218041db74a9db2d6c1a76db5b0448858cd006531204dec6c76db5b04ea0bb05b4a56d20932ea14ca41648531a041b6a47e841b20b04006be94f41db1069956fd8163001b3d064c01c71068a803b729411672e60ca86480432a1060174ca83a04ecc4c0006bd14dc1dab070068943c97bc1aa317f06ff0e901c7606306ce0192b071b0e07b06e801b7e3b94aa0f6cac156613ca85db2b056dce9cdf1116107477b5613ab2f30fd001af1068894d01da872806d5ec4c1b35064a01c69874b53b07b6d4ca416e200ed874044841af26ff069f45e41bf6335071c1d0087435041c3f06bd4dd43ccb98029d8d010a7630805200ca874043c54d55944e43be54ec42c1953b20b0654ec86c106e0bb06da41b3506dcc29cc4201a6ed85a0654f6c6c1953cb2b04183a068853db2b042c44ac1b7c5a70b91b1a4c853a0721764ac1001abf06af94881d7616a067a819ec067c02ea1d20142c5bb0bf3f24370d6c566f500b9523059068f16e1ac03b0006af13fc1d7316706c8018f3070b819e9067b41a6b06b910dd0e5bcc2b8ba03ae1d2014ba0a7631804edd4d447711750a04e012b068fc1b2c3a6009520304299482010019e43ae3afebfd98a07f654c641001af8063ac1c26070b019e106795dcd4b048c407aa4b953a041a3afdb9529051b06941a372be568066d5188b880066f16901972 0x59c81a3e069e0361c86010d8640807eea596410da9648040321d08187a962a06592d42c1360064ff1f6e5a81268001da33aa06ed019a50669c1ce8060bd2f01a6d4a5009742306a52d4ac1237060bc1ce406bf53d41a291b517d075cdbfdbf41a63062ac18a94b2493a96b51b0432a50601009641004b063e14849621a053a92903b5d06010ed8418051fc1a6774db63a05d3698e8100dc842041bbd063c01a3045064c82810eda98806a4f54ac1001d3606e941978072dc1de232132d8e8134e068fc0075c81b3f27e3e737973206e8c1976072d41a3c4e64730ca7418051c51fc2b81a2706df01abd6ef061ed18372a59641a96b52b06a5ad42c10ca97280432a5d201749621a0418fb4b906396a4ed4ac187db62a06132a4e810c87218043b721201068c8006cc81b3136c069845f57d48dc1a630fb9848058b01b75065a01ca7072a55d01de806ce41d6c1bc0ab4ae953b92b0654ed4ac12f7254ca41070d9da52a45f41aad06b8dd84e903eea1e010647201fc3b5060c86db5b04d13f0c86218044fc1de05f216112d20916e59560d3a70e7631804d57948e1a03e54f6cac14ab06ddcfa002e480c1001b2706c981ca976206956a076f86c81b6b064f81c7d071fc1a3806cbc1d6273e6002e1d141070b81d654eccac10a106ca5737b06ae9881be181381395ec13ba84db3b06a1b6d6c1))) (cond (Nat.blt j 22) (cond (Nat.blt j 20) 0x10c985480661698ac106db19fc1ce17ae072fdde01dea0738c1cbd56a7723f876a85b962a0552e58a810cb8548043b6d5201069a99f01d3b62106ea98b045f10ed9758057e1ca7b3f66281001a3f7237f3b5d962a04ff0053d07aa01d600768c3b6e16013e756b00cb8760556a33fe66606d843b6ea601db6543904036ea14100ba85204577f7f906ecf6e98824128fb8b8c32150201547620a04006ce4acd8f81e7e074d802e614815364e06650d9acfa9fe199e995042412b62b0180007541204ea0021d50c100c8754040076c01e77074bd8dd6d81b32984a21b041ac021504810719598ee5b68ac13e187b965a04066506ab41ab97eb4ab4e54f1263522063ed5b0a9c9931dbb56c15270709c006eb8ed5b076ccfa01abf52906fc819e5074997c41e6500edb6204036e19c100db76704036e180100eb86504eac03b2e1817bf525093d93e01ab14e94fa2a2063ccee09fd7e10a0006e98ea5ef83b6d920100b7640041ab652000db96504ead106fa019bb073d94b13993941aad5fc5330eca7480425335f3060c108c02343b2a7cb96a043c11a418ec001db33ba06f9019b5066dc1cf8060fd3b01a7d74a972a041a3a63206aa0af802a610814213aa7b906a8c183f52500b9651041aae076e13e01a6600edb55041bba06e881afb00b95030418b406598c00eda840403b72101067d81a6a (cond (Nat.blt j 21) 0x429552e14e81853a92b05daea16817692bd0edba68056f0197e23d2614f322d0003f2e4c1764a6cb95a04abc6901d702b21a71a91a8001f29076f41eb7064b819707f272a36c135c95db2b0613254e8184c963a058c725b6cac15e312c005975db2b05952c86c1073a8033f075cc1d3197db65a065d298ac1367001e730ed8758041af606bb9c99dd1ec81901a81c777ea06ea01c6906dc05076d41db3076c476e506e8843710dc975804325d520106991c899bdf35eb94127001e2d7eb7ab7f133d069dc0078b1fa81d77069992825ee98e81069d5933b7a9001e6c0875418041e297e707be81dae076b01daa005421005af41b7a974ba3b0580a0085410805e99fb03a837210601069be136d8e81334066b1e88325d0601259965cee8ac1001c2b072a81e217bf564417620a06e990424100b6203041c77079e419326600dca648065cf6cac16ea84c973a04cadde4007091df001d951c143e6f10ed9848041df87b6290f01ba0070fc015085816b2073d01ea9754a62b05aa41d77074fc1a3097db63a043e9cca010c97328069f2d8e817700dca75804c85afc006fe801d950014330ec87580419053e80036e616013b07b66e400fba63040070c4321d0a01068854b81aa706dc41dbb08542180446c56a3073841ce57b20daf9cb036e5d6017336ed2213e67a13e5070801971001db8 0x48c09d0ac559c0072f818f13ad074881af5078d87a9cc87fdcc42a1486012247e9db256c1566001cbb071a948818f2073fc1af2078b41e336fe07dc81be60738c1ef64bd07162c2a1b86d95b0419eb2ac065c692e18e815612bf1ee1ef2205b106ac01d3f27b1f473472c37d5b6074f43b29920173b521a06e1764ac1568066a69b2e168174b853a04aadea614f646c1065809971db616c1b53d92b04aae9bb6d6812b301d90cfc18ea073cc1ae6078841e2706ef0196e1fd1ff1f22757ac320001cae07985bc41f65073c81ae507ba5d8cce468654f64ac1235063801f600c8321804dec03218d0118007af41bbb2f972206ecd8c44b9cfdde4187d16c12b001ca9070e14e4300db927041e3f22536a34e001ca76ea07cf85fc1ee207bdc79418ba376c86d95b041c350065212045ec1ef70759c9c818a027500db625041f394eb536534073a01abb077f1ce4cd018bf1e61b8062ec1bb33a906ebcea8b07891ddc1ae723923152c2fd2760eba7480460c032e48c14e33641ff207001ca1073941ab8077e5b901f38a83b92b047f94d72a3656c11fe1ab22346d6fe001c7e078ec7d1db2e16810edc63804031d8c81001c7a062c5af41ee807cc41ba706eadcbd7d43b6c860147b0edb63805794036e494100b52120402dc848100db8250402dd8c8100da92304036d494100b852704036dc941)) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x418f1660073cc1d22075e00298c50166263663b664001cfe075881b35079d9ecdd841fb5064e49e019bd072b41e85069a4fd443ae7b1070941f2b06d849b81c7d53306eec3b72a20117e7bd2b31bffba765904cadfd40070981f301fe064b139c6a1fb13a40073e81d3e06cc41e727af73d07ec49d019b966ca95b52b049b58e81c787f2063b0ca00073e01d3c06cbc1e7073b07ebc1ca707ccdeb588c8ed7b419b707a9c032ea4c13a2070cbf654ca41077eb2ebb66c10717260ecb878043b2dd201ecafd9b041be5383b2a1e010b862180772a0ca4107e900073b9e8d8ec1f54bc1ea1074c81b2507999cc41fa506fe41c7d07ca4192537e060064a4de478418818419212bb06a3bd063a41a47901fa32dac578c9edebc1e7d06cc4bc93c150d79828d7ac1c0289d2e18e81101a2e1f7001cec5e807a7f50ecb63805f88aa80073a8afddfc9dc1b2d5bf073f01d2e06c841e620ba85380443247f25e55e15e659406389cf032e0c6015ad831a90b04007399dec9cc1b29071d4acc18e1074a81afd078f8197b74ba83a057f9788cbd6f4cc9785fb80073901c7306007bfc18f73b37c6e81f79574074a01afb078f1c9c1f7b06fbc1bf17797e10653352a729edc19c988374c863a046001ce1073881bed7b5063e41d2606be41e3477700c7640052bc3b71920173f4e1065b403b21d012b6 0x10d8901aa7069af6e5482412a8077ddbc4306ac89d8007db5bd01d7e06dc41eac073a5b842d81e3e06aa69321ce816e9569fdb965907f6e5424183b962a041b230040659878948c1c62141832070f9a8d9a5eb41c663275e623500cb8550403729d011b153f3a2070d81bf46e2001c3d06fbc18230658d3f807e627407cf8a06dd042e758182a0c1bee00edc850419614fc001f6227207cf1f90806dc822e550182833e6b6065a8efc6cdf881c364dfbc7c40074b8727e7e377107f949c419692a83be065b41c35081f35064fd406fad21af001f60074b4627d270065a14069e1f89dc01fe42a73bd065b01c32070d01c386b44f91ba00ca87105ff40372a1014f90a21ac33a22e1b2060910881bf0fba9509046d41af70da962804007cec9adeec1c2f5af534070ad19c196307cd41f68075b01b3f079f9abdef59a403b6e10167a63a42167b36e62963b07ed01af4106d00321d10152d0c87408058fc5e14d4581dd4007cdc1c3567f2677b7463075a01b3b079e9aadee59959dd8981cfd07cc58dd8e01eaa0658c193f3b41a8070ad6ad4c01f2d06fec40709c3b2ea2010708818e01f13b5cb9ed5b050f81dfc66b3b772e001f3407484193c201d6506ce01e797b676407ee09ec19e07b446007cb81e73079dc1bfe072c1aa04662674634623635639521a058d59d5a818e95bd7fc18bb) (cond (Nat.blt j 25) 0x41ca61fabf72281001fb807f801cb207506288032e9081077a01bbb07bd81af50ec071dd6c01ca7072d466ff071fc1cad0ea874805b85bc5ca81c7206c6b4736eafdb8a05c8dbdc3fa9d201735a76ed5b041e7a001d7e075fcf07ed01cae06e4a4071e01bc1ca86ed072a818418763a17e207fb4b8402550d417f600a874405aec5e8021d5001077801bb307bb81cad07edc186f2ec221076e81cfb0db854804bcc1f320db98480436e552013e81ff2bd06ac802e1944136f071869325ce8107db1cdc1ff806c881b2463fa7db96a041ab3a4c963a0437237ac6b4973b52b05a94067b22a079b725b54ac1001d71060061071e9fa41db506ea01ee37b40a0a01ca208b84f80da019fe3230772a3001d70075e1c2b77eb076d01ba72a5441c7f066855dc03b2610179f071e0ac41ee107281ba856f330d997a4c953a04c801abdc95ed2b06d4f486c1077d0007df81d6a075ac1c7c6e65d7cc1c786c1868071d1ae4db1b90ab41daf06e881ebd7ae07ee41c76073e9bc819a20bd54b953a0402e54c812b757500d9824043b2d52012f932d5f276d6f7070d01db962e0098203058c98c0021480c12ae001d64071d5afc1da806dec1f7f501c6d7bca86cb5b04f53c00a8636042a0c86012760a7321804a9c19715672a20da8748041eb1073b802e615812d5a81c6100dba8705bb03b6e0e01 0x1073b818be078941bf807ccdda0bd9aa42881b300dd9c1ce45eda4b873a04e991ed1d9f981cad6a7001ff20c1e2306fd02bc1ce806328c841bf607cd5d9a12e54e8134007fc01cec0ad073981fc2b053b400dca87041cbb5e306e073b5e73706c078801bf10601c18342fe72a7634af00cb9560579c1cbe07f76a76132823976b06c98187b5ebfec950905a8828c1ba7280076e41cea6dcd01cb40690a907388bedd99bddc9c1ce6062d81dfd06fc01f2b075a0e58c9c307f2fd0758056ea76ccb5ed2b041e6076f77076e2ff76a238076c4007fa829c1ce02f9077ec1bee07ca41ce4062d14325073a19732072c819c1bec6c2a1086016f407595cf41ff106c9c80fe072a57881cb973c1c4c850ecb98805b99da1cd9da41eaf07ab419a623b2ff56c1060fc03fb2101001ca1077d212e58a8106df80077d01be707c881b21a4c863a041afa07f072e0bc41cbc062b0c2fd6fd10d07fa99dcb22f071c834321bb56c1396d49072b40076b01fed3c1fe8072e81f418aa281df106f901eff06bf83d41ca05b9072c029cfd01af8675072d8bbcbedbec0329d101208b01c6f141cbd7326b16ea6e4401d3b0c207a981e246b46e373a001aae06ab1dac0301cad730077b81be107bf01a61072841e81cb32ec2f839ba1d2d8868176a6a60b77376b343b00a078072c466f6060f47ee9fb6da81))))) (cond (Nat.blt j 39) (cond (Nat.blt j 32) (cond (Nat.blt j 29) (cond (Nat.blt j 27) 0x14ef441e60070cc1f74601abb060fc28b3074ac1fa25212ef074a52dc1d6d063e46067d4300b7644045a06c06bc0077e41dfa078f81c3107dc9606ae4183d0a2c41d2907e813fcbb41a2d074addd5ddc4b52941f6a0749c1da96f727607ee43b2d9201061e019f45fa06a90f984ec18270095213048c01eb0001df6077dc18ac060e828ae078ec1c2e07dbd306ad8dc41a32352881ab432b0a1941d24076981dff07bec488480f90e074f01cee060909cc183d060f8186e22f1260feb648040258c0c1061c0496dbb25681b6ec85a07fb24c241d9531090615324ec10b73108042ea1520137367c001ded062881cfe4e000cba9105d9c1f72060bc28a3078c01c2307d90806aadda43fdce4d981a27073e5dd5ba447f24214a73ee063a5eb83aea1e01062b0fbc18ab0f6269ebafd9b043e5fdc0077a41de8060b028a0078b41c2007d84506aa11d01d78ed95329041e3a07a89b80cc01b3b0b7641805bf82dd04201001de4078a41bfc07cdc1cf2073d81d740b5063881cee7330a73273e673e0b406776034ef0a073917b09081d6c332067f04dcccd7c5281fac1d6a078ddac4cb4cb800b330eec1981cf10b4063841ced7326f8060f01e2806fec1f3607ffc1b3509bdc18a43aa26212c773072dc1ce75f0001ff6077881de306cb81947802cc1cec73100a7540041ced0a4062e43b695201 (cond (Nat.blt j 28) 0x5eb9ec01a6a6350a1b85e832e18a0107ca032e18e01075801fb7536324069909b9cb5ca44f859018e63ab069b01fa3071981a72074f81de06b943736737800a764205be0fc90dc1c2306ea41ea207ba32fb656814a500fdb9504d069f50c4fccff59d41f3c18036e154107ca5db2d4a81a4cb52a058b1eed8bc0078a81fb0079b81c6107e881981ae9061b428e1074e54bcbf41a3d4f9074ede95e9c4f418bf3a40699454b507df01a6b074dc2865073f53f41de7101fbb1e077b3f006aecff01ae11724303603710a2ed0c41bfd06e8c1f20079f01ee26f2060c09063910b4988307ce01f2e76b852a041a22001e280a18c1cfb079b01c3f07de85c0186b0a2fc1db766f061ec8076c493e9001e270a1881cfa079ac1c3e07df41d6a07eb41f7f06306b98186a0a2f81d3652c2fa068e93d81d387a27a4062f0e841a620095323052c41f78074cc1db507ecc800ba846041d6606af05b5ae4032ea041076fc18ba060a818bc4640ecba6804fd5d941db442936a6fb42a07c9c4bbabf66281669061d48e90941daba6ec85a04f8b7214ca41001dff077f81d3077a07e9418620a2d81e63070d81f776c1abe77c132062d0de41a3a4aa074a81d2c076b9300a764407729d0e41081823581e6f067d90841bee06fc8fa9bac19f867f132075b818fa073d06c9bf46c45a80077f01dfb062c41d2d 0x1381f706b3177077c418c5e41d7b07fc95c4cfc1a7f06484f981aa707ef81d79079d1c0dbd0ecdd3a30639c18bf0648818ec1b507bd08949062c5ff3217b4ac13ab001e6a062b4292107ab81ca107f882981b29075edf95f9c1aa166c236e14ca410a2901d7807fbd5b8cf01a7c0602a6063f8f8c1aa42c5c8fe01df84f407db4794da028fe077b81d76205d85d45d0df50ee9f2e1a817b977c276ea0ca416fc3b2dba852904fa94a31fae1a81ecbfd9b0418b406480dc018fa001e620798c18a60a3e81ea7071e81fbb07f06c893b85077a01d70075c81fe9568336069d9a2a0063e0ef41a7e16cbaed98a041df107d99bc9aa45b41d737bd7bf1ae1e66633b91a427a0feca6805be818f728de0eb1ba43fae9e01432001e3e078fc1ea3071d81fb707b06bf818a20a3d81d6e07f95590cc81a72589f1cec1d707ba7bc069d85b19845c818f43b9069e81c7406a801d6a075b01dee0799c287a1a67373832e192013803b6dc8173a07cccb42f7ae7e5205a52cdcc83f9d8e0133300e7644050a58f9cbc03fadd01062d41bb34ba72c6ef07bc81f68db8531904e91ba46f71bae16816391be63c0fec638040078d8d061e428ed079e81c6d07eb81c81af50759dec5ecc1a6d63807ef05a510a1cc1fac077c5bd2e1364ec10cb8418040078c81e332818760a3a81e77071a81fab06f06bc81d64)) (cond (Nat.blt j 30) 0x4dfc29357306e72c2e41dab065cced01daf5a52233730d1c87950d9ca938c7e08801eee077bcde53941c730d76308040079f81ee2072d41ff60ba06cf418e10a4d490b70a2e41da93c19710a0ec19333f806ae41ce142b378115b47e4307fc1c999dced10cc37298e014742360ef0a0d01c701b007bbc0079f01e7b07b801cb307fd02e01b3b062fc29331c2d41da734196f0a0e419313f606adc1cbf42937600cb87204286807ff41fff52607fb41dac078a828b63f700b953304036e544107e84da0197a079f5b812b0e815a1c8d1c03b729a0136d3780ea47e6713ae0a76418047063881c6a46b3b007ba41ee506dd08b80079d81eba072b41fee0b206cd47064ac18b90a4b4fc01ab1072e508cdc0286307684196900db87404036e5c010a0953fc1e234374b64a600db9220529802e548414b7077c4fb81f7a0a29cd84de5ae5bf0dc91e19acea3abee5e81062f1194ea91801ebf369001e700649418b30a49c1eb40729c1fe80ac06cbcfa81aab4fb07f882934075f41d7f076841dff079e028ab07fd9fad5d5fb4d8c1aa706a8d9c819cab45f5207dd01df517b1796b73ff388141e23079ac02a190813790a86318052c41924063a46dc1f818ee227062a81ef62c29d04201062c9ff51b433ad001e6c079ac18af0a48c1eb00728c1fe40a806cac1d7d7e77e906a8d9b8a101dfb4f7 (cond (Nat.blt j 31) 0x1072a0006c06a078941b2f3620a180197e069b4006b06689bf42869078e000620630e00a3ec1a6f0a5a4297d08752180432e1d60175b962a041a740cb753804032dd501327061c616e592817f10a0d828660a18152e58e81532760b0428282fe0cb532806d7698e8101841b7d2073c17941ffb07ee41b220a5c8293e1870a3b81d6453721c801fef2978c19b0141a64069817da1ee59281b7da65a0428297e074b963a04038c6d42d0541cec07fdc1afe0087522042e1d4a01074f94c402e614016f907fa16f01d390b975280436e54a010669c1fec5bc07eb029635ef62207ff959c28320ff061883b2e1201062e41ef106a9a5d6982c1071c6e3694a81072f032e0860100f0a48c038293100f069e00381d6700d075a00301d6900b075a80281e2d00907ab00201eea0070a1f0018287d0050a29801028a7003064ac00db880081966001ea6064ec1eea063a41db7076c41ae7072f4293d07ff81ff80e206d954c50801ae15c1979073a428634333a03112c45751c1fb4071ec1fa653f07be06e53af236e56814b83e547c43a4f472d0ca8528051d90f019a3001ea3201dae5019760a1801ee7072e81ffb0bf06d88193806398293a3fd06af81ce643037d241ce4065d159403721d010dc763804007a8019350638c293707b901cb707fe02f01b3f3fa06aed10738d0b428bb150bc1e2f1fc 0x107bd01f243633ab32d07ef6dd368ec106a9c3b210601060ea132dce81075b41971b73da2b0658e882c107ea000a90a61270a58828ec07ab03b6a5601064d1dd019f107c0ecb758041efe060f01e7aebfda9a05707cac1832b7ec96a04007f0a807d0a60620a3a419fd076b428261818419050630a08829b91cb0828ac6c18fc002a81f41f82941f029029c1dac0610a09450600630a3a019fc10188282118a0a6e029be87b963a0429a976d0769428e50a1b0286a074fd454a0672c287c3018fa1d100a960304e07d9400a40790a80a2782822009652505c7c1da806aa01f6707ff429b40a6925d698ac106f941b730a1c98cc30a29828784216e5d2810028c1d81dc2901f81f41da50a6c429a106dc428706310b97428041d360b97548041be10a2fc19f3765075f428bd063c910a1902862074dc1ced06e8c1ba5342e9cca01c97d63b043b25d60126152e8ec133254b932a04ce4406cb03b69d60173707ce01b6d072eed768ca81001bc1e39da7f63b0418fdecfda9a0419b9001a81c01b01c41d78074b02e5cca010a0d828b30679cce03b2e1601063e41f3106d981cb4973a60b06e368ca81073f8188006507206c0670640a5fc1bb1070ec28af0678c1d73076a4286e064c419a0064e1ff552e5ce81061f5d32d063d41d6a07cb41b20b8da75a05cac32d5060132ab5da72a05521c8681))) (cond (Nat.blt j 35) (cond (Nat.blt j 33) 0x106788ad02e58860106c841ff807becde2df659681066f85068c400ed0f20fa0f60f40f80a4dc1a6b077841dfb0bc1700a6ac2c01bc2a620a3e828f80a3d819a107b9c02e594010ae7a90b15120743deb419647ae0e8754804dacf0a9a4d2c1afd06c941b2306bb432dd52010648d1ac18a41e007ff4196a063f460c9654a21b0470ba061e400a4942a3d0a3c428290a0b41c68b75da2b050ec1877cb6ea2b047c400ec0ecb65804a9402e5d0811ee974a21b041c600a09c00ed0e37b107bac292907ba41972068bc2e8187b66f07dac1f3d0ec9658041d800ec0eb0e80ea0e60e10ae0a20610a8d028ec065cc2842907a97520905dfc19360054203042a3b33d7ad06507b9c2925dc975290402a5d5410a3981eb50a3901ae907ba41ee3065b01a290b46691b107fa81f37064ec1c418ee0ec9748050d800e50bd0bb0a86c2a2e0a38828e40a3981de70a485ea402e5d401064067ec2e550601201ae507e90032e594106007cb81ee007af802e98d814c19667a60688c2b81b81fe407cc612e5ce8106406a337063dc9743907725cca410b9741804197b002d42f42ec2c02d02f02c82c42e52076f9c067cc28fa068b83b6dd6010eb9758041c42a230a2ec19620700a2e41ea80a2dc4c4296c77e00ba966042e9886010a7a81ef8241abe06b98b0fcb75804de818e4064f32ffaa681681864638 (cond (Nat.blt j 34) 0x41b29067dc013d069b5ffc29610a8ac283f0029ad0f56b5004b84e44c04bc4b44d84ec3f429780a5d81aac079b81881e60069c8293b301a6d06ff85069bc18af2c4066e419bf0a5078d01f3607eb01ff7079881d24071e9b972faa16810b872180419e17f4075d0fd43b0013613812f12d0a5cc1e6b7c1e3d069bc29380fa241a6a06fec02e1d501069ac18ab1c1a6777c079b8293507c9148c03ae61010828ac07cc41a6c0a70737fa07e942a42fc19e9004d44c04a81a6c0a4d41a6577a0a4ac2a62071d1afc19bd00b8734049d01a3606f8660e98ac1078f2d3260e810bb0679801311283e806998fa41a670a29c012f12d12e12312212812713112c1300a5b41aa1078d41a670a4b81efd066d418b30a4c019b70a5c4296b0798dfcc1e2306cfc1b3300da765041b3006ce802e18d0139eec02ea0d813e92650ba321804b066e03b65960176a2bf26b068ec1b300b762080419ef1402dd95010a28f27b69a81242a3bb5c963a041f38066c419b7068ececc5004904981a3d0a4901ef3066acae9ecc19e00a4981f63066dd95368ec1066e41bb03e3070806066bc1f36fd962090419b4068e0ec1d4e58ac1004803e83f84883f01a390a48952e18e810a3fc1eee066ec19a8077f850a1ec40b75218041f31068d1ed0efc1bb10a1d1eeed7698a81003e83f019a5103881abf066a400fd0f4 0x106f802f821d5020142752806ea6552882c1549321a06132e4e810a29ee4f68ac1006ac6b46bc6b81d485418746477ff6018700a68c1a3606b841873060f41c720aaf02975073e81d2406c07ff818644220a49429ab07fda552886c1549621a041b7a00da2130428ba00edb25051bc19ac0a090282a060b41b81a6477dc96ed2b04fb401a91a217c1a806f00cb95204e061b45a82e54860107af01bec00b985505f901e7500c98500436ea56012c1ce3061a029a40a5901e39071ce569cca817eb0dc9858041af10edc85807236e9e8106deee9fd8ec10a0e41af2076ba9ced82c17bd98db32a041e280c9821804007ab81bb47be079a0016f07fac02e98cc1201fe27b806dd8017617216d16f178177781f31741e7d060f43b2e560113900cb98005f9832e60601060d990a59c021d518106a9801d50cc10609c183706088ffc2aa00a4e42875072f9007f901fe20a3a4296f07ee803b6a50106aa01b3f42f3e84660be3a629906812dbf03435065c9207fa81a2e7f3db973290533f1068a41b3b0059829350a5ac297700edba50428623403b6d94100fdba70436e99601641b20b076fad8a8106d88f925f6d92813e1001f384f6073d837299601001fea00da633041fab07ecc1c3bda641090419211003b6d9c107df76fad8e810a9a8013f424065841fb9db9743905f84ee3b2ff6ac1)) (cond (Nat.blt j 37) (cond (Nat.blt j 36) 0x41af2009a8287b008e8287c009a028ad009841abe00998293800996a610c241008f6a5d0c241008ec5dc023aa973209040238a97410904023ad654109040238527008a829ef008a429f0008a029f3008d029f40089429fd008a83b72a601008c53d802300ecba9804022e7bd008b43eea5201008adfc802227a8008a418ed007ec18a90089c02ea55810089402ea54810089018e5007f402a5d4c1008881a801fe00a65430401f800a97330400a289d9401eb00f65350401e900d65350401e700b65350401e500a65350401e400b65250401e200b65210401e000a65210401be773006f00194c0c1007a86f41b3b0a6c029e807edc29e60abdc2c018787018c18af1ac2d606fd46883cc361d5201590f01bbe5dc0a2fc9549630a0457030a1e81eada63cb0b041c2806fe0283e06cc00060a54eb25b68ac1428002a6d0a4f0293806fe41ba306e9c28780ed7548041de875db62a0401e0074e01d740b70a3ec1b34007806cc29990661a2060c93cc187500dc984041ff006cb81876060cf1f6e5681006e46dc6f46ec6f829bb07ea828c1a64061ad606300cb986045c8e06fa432e54e0117d0a79dfe41be472f061a81972061bc64ee061a0cf41870974a20b041feb07df41c7d061c41d4c860106990031d9501061a41b79061b81aae73a061c028ae953da2b0400a6c8807c061ee1f2e5681 0x15ad5aa0b3003a42af917716a0a11291f91ac0e000c9750044aca0edc7580419bf0c1ea807b9089da0a6a01a29c7dba6a0401f51a81280e50abd45cc5982f07065c85ac19bd00b96230429270b7582b2c0b90aca82c781a0074f4bc05a41d290c963180553258e815b80c54108042dc1bed2fe98c42410028fa07fb9007ae15d81d6800ba65504297f1e3071c4032156700c915ac02f62ff56d00c915bc032357500be55f403205b000c80192c00bf41b6900bdc1b6c00bdc1b7000bf01b7800bec1c3200bb41c6900bb01c6a00bdc1c6b00bdbb3eea68100ba81b7900b9ae9ff5ac100b92e9fedac100bc01db300bbc1dbc00bb819b000bb6629d528100ba4193c00baa6129cec100ba01e2700b9e61698ec100afc187e00b901bf200af4187000b81952e8ac100b801ea900afd5dc02b823900adc1ba300af018b200aee629cca8100acc7ac02b61e300ade629d068100ad6629cc68100aa81be900aa54dd8868100aa88f402a90f600ab1952882c100ab2629cc28100a8d50dd82c100a8499c02a006bd8027f07cdc027e07ce0027d07ce4027a56d009e53f8027f541620b04027107de00270fdba76904026e07ddc027607e98027507e9c027407ea002780a0c402670a0f002760a18c027506e94026e064a00271fd6543904026ffb6543904026d06be8026c06e80026bba65439040267269) (cond (Nat.blt j 38) 0x42b3b0b18c29c2b610ad9c2a02b652c1ec287a0acd42b370aeb03e81e760a8cc286495ba74a041fb306781d0e982c195ba32a0428350e952180419a800e98540616e8ca81073e98c41e60b84d63b04bf01ffd33d00283a074076987b00202b3e0adb02b320b0e81fc2b3c95ba64a042903a019b30087322042b2e0b0d81d79075d4e0d98328042be498cb63a06172d92811e61e706e002161008ac2006f47a86d820ad902b360aca83842c3207d066b01dc1d6f1e01e31e406b002229068a030689c01b422813f134066c81d610769c0227084f84cc19b10a6f01da6002b260b1b43d88986905dc3b419ef082ab80aad01da50749dd0738400f50ac9468c5d83b06c48946e04e17066881d662e10e80acf43a82b3b0b1b81d6e3210ad18325886012370a5ec300dba610429b407be81997e8197c283a56d97a56cc1d6871ac400f20ac886805cc2a84c86b88886d44d43a54065fc1d632cc0ad8819eb0a0ec3942ca80ace839c1b2e0ace0bf81da13419ac0a4bc3a25d2e8ac15e75b10d6d01d6611abd85bc0a8ed6d41bf8003c02b2017e1710a81302201b30e7244cd2282b60067a42839067a0d0a4cc8101d7f2c19aa0a4b429ee0a3d439980d854180763ae5681006a47f46c04c0f065e81d3e0abf42b350b1902c660759900a6b83b6996017c29730a8b17cc197500a6203065d368ec10e0 0x106c488e01db30ade069c8e41ea70a9c8f23a07f9c28630e123d067dc8f000720730aedc4d02ba70ade42ca148f0aeac5802ba90adf42ca50ea0a3a819e637e132408d419fc443a42ba30f5301b43c019ff00b9545042b760688018c1a221c1a2130a067fc325d0a0100c974404286b067e832508601dbaf63b0419f294ba32a041ff0001942bb00adc02a6c07a841fef00dba330432e8ca01001a01a42bad0adbc2b730b1ec2fc2b790adf44a82c772050ae844d82b7f0e00a38019bc374128188ac19f76819f9067c87b95d64b0418839419f4067df27b69e81067d18d019f10fc067ac00660650aea849c2b7a0adb02c7417257592c10adf44c82b7b0adbc2c770bc0a2f019b83701240c952180489838419f0700326148122707689d0a1d82a6122822a001882b780ae982b6c0b1d02e5a1730b80adc82fc48c361cca010a2a02ac28aa0ad9c2c6f0add41e700ada4197f064c019e8067906076891074d872329f58ec11019eb066ec3b614a010fe0a1982905c8287a0a8f6176dd2812c0742b730ae842b670b1bc2d1516e067902b710ad942cc2b6d064b029c28a695cb84a04c074c69d2d8ec195ca74a0403729cc10ff065dc19bc075e848e572a12810799c2b3c066e03b6a1601123a84b63b045a42b640a1c41e690a8d2636dd28107ea1d0ed82c1a8db32a0428260ca8218040442b75)))) (cond (Nat.blt j 46) (cond (Nat.blt j 42) (cond (Nat.blt j 40) 0x1381cba3c00685c7b02be622c131067b02be207c846941e65071c82abe071c0283f65c684881da9066ec00bb0aefc1ef00af8489c1ea80af942ced1310afac4f41bb622bb9da65a06e5f58ec10aae4287c0a0f0196db9da32a040063c9da75a04183f071a8c9000b506122107a882c251e607607be85f82a03b68ca0100da731041eea19537f582e9d5201071a26329d681170754d63b053981b727b5d6812b6072b000ae687e81e7b0b3804902bbe13006ea44075f41c6230b4e406fcc183700db97504bec19ac002b180aed84a45b41a38077ec6f07f048419bc0f60a3d4efc2bb21f8079e42bb01720aab01ee198da75a04282ec8da32a066368ca8137b070f43b2086010678c1bf8c8edb7a047066983b400a50a6486d82bb01f60fb066d83c028ef3b90b2e03f02bb60aeb07c81e7307bac1aae1231670aea82bae16f068e802615181078b82aa70a0a262e8ca810e98218044075c81eb83756a906fce152d8ec184ba32a0419ec070c86c00a75d63b041a2f0ba7528042e9d0a0113c13d067e025508601072548732a059e800c2c3d0020b19000c1e002e59501002170001d42bb90aeb42bab0aea42b7f0adec5882ca70b28c1bc3b140a3b11067a0e804d1208307ae82a7706807fe000730aee04d42ba80ade82ca24d00aeb05842baa0adf82ca60eb0a3ac19e737f133448d83c41a20 (cond (Nat.blt j 41) 0x10a9ec68000b1bc2da01ac1b0074c81a631b70a5d02e5cc201007d81b81ac5d82ab00b1b49807e42ce207ad81fa63029760a9b81d301b51440b5d82ab8079832ebb5ac1075ec3a61060143b078901bf60aee41cea004a82d81eb30a9ac1a07cc1ac5cc2aad07e8c1d2d1b20e9730804325cc20100732070401cc814100a7327042b270a2906a8021cc0810a4e42ae30a5f43b6e52010b2e0296c0b18e612e8ec117c07c941af60b2fe552e8ec10b0fc9b41eec94ba53a040294c9c10a280fed7067b5bf8f341cbb53a621a0652dd4e810800aebadd718ac10cb73080460e98308041d68077cba7f71e810ae9b1d758ac13a631d4e81067e01a2b001e28077882ba5b75d62b040007530304d001f419bf2241bd0b1845be14e98ac107295bac3e6152010e9854806e1758ec1072982964077a81e20076e81c3d0984108041a3906edc1cab072a42b7c94cb73a06dcf58ac1007f06d5399bd0f85bbc255042010bf418720a051f80098530804214c8601071e81cb7006b041f30afb42be90af9c5808cc1f280a2c84e019f37830a4f01e6c201aef0ab9402e610c1070c828656aa0b194e5c00e106d0af9c8b41eae0afac2cf31370afc458c1bbc1f1231136067c44ac292a1a20af946a82e9cc2010b0c0abd3d81c25066bc8b95d63b0531428a20c953280419bd065c88b9d732a05f3a907bd0c2e4 0x184a732a041b2500aa42ce6072881a78079ac1d73069941b64069b03b1d5201069cc00b1e049c1af812b0a3dc02a60acc062ae0b38ca901cb80cb9808041aa60e622b1f30b2c8a882c780a5dc1aa213306c836e984241069c01be00cba75805d52986c13bd005b83e82cbe27f2370af0ac0b2c02cae0b2b06dc8f401d0c0c10abc01b41841cb20b3a829e47c2aae401d7009732180419fb1e92b50ac95b5a20c1eb90b40aec898c2aff0abde5ee99681372370075a01d6c079e8291bf41d6b005a83cc3d879c2ce70a7842b2d0abb41a81b3d071948ec7072d030b09098500abf46fcdc41b630759e1f258e814401681f40b8882bcab49d81ca7b95da2b042ba10af841ea0068b4db81dbca5e874a04ecc1da057ec87ea5b05ef00164070fc1b3726b06df440ab079f49bc2ae5009541204e0cb94180400ed1602321be0ae9c8e06d8021d4d016f700975310469c00e713e0ea13d2b40b2ec29b50ac842ae1789bc8ed90748c321cc2010e873080429a5346f42af52d5c851b10a30afd80369894133c0abb82ae6362079b01d38069c41e6a6e250cc01b2e070d88b1bc830729468c991b8727b5968100795fb0bc8bd02bab003908bc1ea7079c41ea57f00aae432e5ca012ebb94da3b04025cc8410cb940804ba4025500810adb47a800bb1320be079dee7299681228004c01a6406ffc1eef460)) (cond (Nat.blt j 44) (cond (Nat.blt j 43) 0x41841eb8073841ab2141af806dcf25f596c10bb26a142b2106db01b7106be000adf88f8294ab41aea07bd01ef20e984080418c1801eb500c9842041af406bd41eee06da42e3f6e98a41266006f05a4ad01ba30ade81be50f623a2a906b981d7126f06e082e260b38c2c6b0b3f41de007ae88f9d063060005a0acc1ba20ade41d7006d073a02ea00acdc8c81cf20075427049e88e029aa2a706b901b3b12c06da4c882964782d01c74101dbe26506d9aeb5cca810b2f84e01b3507fc663b5d681006dc590abc1b7e0add41be00f12a406ce01aa62790b3e02cf423946e9358ec10c9840804261502010cba408041af100a5402076e950641004f42a2a0af2e40642a806ddc2b6e22e2262e5097540805d883a5d5201602cef076c88c0390234807a901ab106b9000b7dc2b3907b841ebd077f403a6110106b881ea600fec94043a50420107ca02c39fecb6290652d88681004d09fc1b6e0ad948a42f42b231fe0b2e0b846079f41b6d072983f26120100c9844041abb0ad06cd81ea10c94108044fc2f02c330ab925298868100bbc9bc1aac07d0b986129c8681dba7329041ae1ba7d62b05529cc28184a730a06129cc68184a753a041c230f984080401cc414106aec1e770a53108042c2722c00aac2b350abcc7b82ca81fa0a7c41ba4069b09901aa12a80b1f88e41aa8143069dcf986f81b3d 0x4c1a82c7eccbca1c2d790a9cc2bbf20bb42daf24bec2d6c632073dc32e5ce0127d2fd0b9b02d250b4ec1dfe32008bc82cb50e10aeb8ff09c10882ba606fd1ec81df807cb01b317a20e30759498cc91e843880287e8927c0b4902d3a0b9b4025d0cc1160327082c82dea33d06fc81bf42f4006907e07db95439041cfb070c038001f61a21802e5d5012e6330181cf00068043270a718cbc1be7073bc3b6e5e012e410008b8400b4cc2d210b3ec99c2e23005f05e47c0af01c3d4ea2bf2720aeb41bb607dd4bf8b9cb98186706f85ad81cf406fa41d2f07d841be506fa8a98bac2a81e2a06fac2c2a33406ad8017b0a232230b981bb50aeb09b0b0a9a020b3d42b7a0b4bc1df23c9c0017a2cc3210a12e506ed02bab26b418730a0440b4b42d29077c09b970c98418041cfb07b85069cc28106b005d861c82fd07d2e106ec02b652600b3e81f81da20712b606da82ba706ae08fcbe81afa26a088c41cddf001752f906be4aa82ced2b506bc832ea0601073d01b7606b9c297181a730a049dc1c41ca00e98108048b0d2a413707ff41d7b3801712f807808af01bab0ae888e8c801d01af907327e26677c0b4941d790b3ac1d81b7300bdc1b3d07cc41f6d074a4016f1e20762f60b4ccae88e01ba90ae802b3e26006fac8e429c3f02cf30710a8f073744c98c1af32f30b48c1de62640f80c2b6e2b1) (cond (Nat.blt j 45) 0x5d4e982c174ba32a041d2006ce01b34181d7e0fcb988045eb2ff69e810a7f3697d8ec106baae7694a81007802d3a0a1f4bd4d91707132b2a90b7ac2a7d0b6906c49e83b660a0184b732a0613294a810768558418e9165066e82614ca010a8846940481b0e9c2ce90ba80cf01ffa0a9d02d6f0b5b4014c84812af06d882aa707edc4b02c3012f0a6bc19b4006e5006a3242a20a9c8d8038c2bea2ad06cf4cf42d6d0b5acab81b610aa984acb28ad14a420b0bc1ff80a6b84b819b3006e0f0693232a124acd4a0ce1932b33f0e20afa4ab01b3c33c078bcad0db8a06db02a710b5b0ab41b600aa94b070942d7c07c841d2a06bec1b81b6106b00c973404324c860110306d801bb406ebb6ebd96c10a6a81b7d01807ce41bb70aecc1bb8006cca0642fe27c10ab948cccc2a6c33a0bd0af90a9c1b373370b59caa01b3b0aa803b6e4e010b0981fbb0a69c1a7c93ba52a0401b050d98cdc206d9070a9a4184bec2e82be12792a406cd0cd02d642a506ce02a7d0c1bfd0ad942b6306707be41d2206606ce41bae06ce81f3506ecc2baf06ed001af182a683360602fa0b90af809e0a8c1b333330b58ca901b370a9f2e5d50e4106fecd90036e99c12fd32e2f307cc93f403f6d9412a7dba7529042b6007bd01841b3406cd41ba9007f869c6a8a0c2b6f07fac1f63009752304ca8bd13e49c801fc1a5 0x10b7b0be81e321b9078c01e6f060b83b825d4c60117f17e1a707ba86901f740b4a46a06941b7d94c753a041baf06f9c2af1008949e1536207c0b63702ee3ac0790a60bd842f253a90b68c2d7f0b5f4ce8014c84410b4b81ba80728028bd53c3ccb429fb731a60b04365cca010aadc91f306412616d8ac10085212046e47807a41de40b7dc01ff0760b8a82abc0a03720985318041bed00854310499c1877061c09a07dc32e10a011f5428731a04026d26e1fa282d740a2cc50a7c49848ac1c42ab33ba0a0e42e94860100a95270429e706c80180475ba32a041e0cd0cb14bc1e2f0a83622e037b06dec2d6f0b5d41db06a1282de81af1b40b1fc2c7b1b51ed5371ba4721bc079a06f4026a1f633332b52e06d0a73612bf37a06de82ef60b4902d6e0b5c02d747860975218042aae0760b1ac2c6907fc9d6e98a8195ba63a041dac67d186a82de41b11e953300da733046d51b42c7a1b70798c6e001f11ed32e641a0288cf0ae82aaa3243bd3721e806d942cff0a0c02eb65cdd42d6b06dd42e94ca010a2a479850b1982c6407fb5d6e98e811fd67900cb982041b3d078fffb2dda41001c07b09802db03710b59b29758ec106207c3362b436f06dbc7842d633727cedc2cf50baaa5d2d8ec1482cf80babc1df2097542804db025d086012fb0d97528042a7c0b7c82aa4566069dc2aa00a6f829bc))) (cond (Nat.blt j 49) (cond (Nat.blt j 47) 0x1009a49943b0fc0ea49070f43803e8ed01ca30b1e81bab06f98fc42c4cc82f42f260b78c2c680b7f41ff0cb7ed6b04cf47bc1f2b1b233a1f91818e8079ec2d720b5a81fb50e97528043a5d4e0112c37907ab5d4ed8ac1062a45aa632dd68107fa4ca43e81bed32606fb802630ba0abf0fa83d0eb83071f42c740b6f42df733806fac2b301b53a3070dc1ba50b1881fea1ad063bc3e0021500813ea0aa37837a061a04a04a402b52610a90b80f20abe9d0b7d43077e9bac1d01be90bf3360bc982c684b60b5bd2f02c6007ac81fe400c97540418661cd98023f0b60b9a82afc0a0f0032e99410b1854082c3d07f9469c7956888c402b00e023d4d90a0e82cb30afc8cd8de82def0aca86bd40be73a620a04ebc1eb3502a2f0a406c068542bfd1b125f732a60b04f882c6c072dc2def0b20b9982af80b7fc4062b95fdbf969c6902ced0798c32550601a73d62b0431f8341bfa002dec32d0b93ab07abc2dea3bf378062dc6f000ae0b9882af4062c418aa2a2b83d62b0568998478d060c8281002d4e9c1eab0b7982ac2e3f0abc42df8538721a054c6982c10e985380402614d010c98538041fb607dc0260c42010abe42ce01b906fbe532e0e811b783b721a042969008ac2af817d1c2dbd0736d70ac37e07a88da252e9ce8100a732504029d48410afa45f42dbc3af0a0942c392fd0aac42bbd (cond (Nat.blt j 48) 0x41cf61686e1298828100a9c4ac3bc7142b3c1018e3062b5f46742e3e70670709032ea0a010fd1373f136f0b9a90ac5070e81d6907fbc1df856812f174070bc1caa07ae41ff506ff0ad02da80b3e889c2a775f64e34260a9ee63694a810a2b802a40ec062a8365d52016d18d0a83e84d0fb818c1cbd0b2d0db02e6742837836f0b8df29f596c14261a3075941c261a156406fd402f42a1650a03e04c8fb01841cbb0b2c81cfd1223b007aa4998698b0c9c4dc02e350aba0ed8dfd2f89ce632e928113c13e0b4a02a7f13b076b402f227f5d0983d84c0fa9f072e42cb0073ecefcb0b884c13d0788830becd069882813a422b004804849f49e464243bd741bfa0fe0f412e3e8072dc2cae07a946887215242dff284ecb30ec41ea217b3b20b8bc394d981c7106efc4dcec018e10f100db63305d52d8ec14230b8fcd0ad981c3c94cba3a06e8f58ac10b4ac2820488816003f09e0ffcee1806fd43e43bc4a4f8c1cb20b2a41ea017ddba7309076e9d0e413832ea0e010b7dc02a10c411320cba42804029d08813a6079dc5c0e9c1df50075435041c6506ece128c86811f9077d4e88e841e79221362009bc3982b2806fdc2b3c3f600dba7304ea0ea463ae381c620ff3b9072a02c7f06ec01beb062f43dc4901bf736884a521a041c6b071e81bf707fcb23b696810b3fa95358ec1ba5d62b041d65 0x42c7f0a6fc1cea074473072bc02e180c1070f02a90ad0801cbc2832a10a010dba848041a340acaaa16d8ac12e30ca854804b8cff82e7b94ca83a049caa0ed8ac1732b60b042c9520c86812720102892e43524290aebc28b50ada41c76064e42ee70adfc2ce706a070ccfdc2841cb3072951a51d14901c6c0a6d42ef70b1d4282f0b4d82e663ff3230dba858041c2507bb01cf53e93f585db72a042de426b0aa946d729f58ac10c2e390aaa0296885db32a0400b9c41f3694ca73a069ced8ac10050baf40142eb00071403fb2c410062b40ad9c014ddc0102e740030b9d40082e7a00acd0e8fcc4a8590ff81cc1ca7073b42ce406fd41ac70bdf019330bea82fb91710b9b45d0ea033e9072173175172071936e950e4100ac44d50e04a0588ff01c41ceb0b3885064c42fb70b9ace982c640694710f9062dc2071941ffa0788c1c3a072d4afc02b04371271613fb070073a82ce11019300bed82e6a3a50f8097541804f9c8e02dbf0673ef070b06a043b6076aa1294c6810718c02ad2a906512413e3f806d0739d0d0fb59070a90d43d4dd82b660b9c4d062cca0b8bc1c35686a85ac2e3f078c072701a600a7542041e2c0769c1bff071855b8294c86010643bc0c2b76071b12082d3d4dc078c08d000bef8d07af48cc02a94303e9069070983c490e142c181eae0c1c353bc26c12013a3f4372)) (cond (Nat.blt j 51) (cond (Nat.blt j 50) 0x51b91a829260a48802e61501065b11b000733271aa1ab0750a2f0422c07cbc2ea50e0ac1eb11e143a0baefe9d50e410a1bd1ad19cf9c03f6e8c1065e81cfc0a3c0193f4694710a9e82aa2065a41933066c42cf80a2e04064d0ef019360a2d81c680b2b828260a9b15e003241a70721a84694654b428e142fe70b2d490b3dc2f370a2e4fe42fa40a3d42fe90b4cc2aab0b8d0f950dd0a81979073ec3b660601974db3b051981966064c019ae0a2d419313b9424064ce9d32cec10a2c8196407190282200dd0c801941b81a464b042f0befc2a75073f0298fd4bc01c6f0bad02b670bd4330b9e10d54f429a73fe53a3e10768430b5c82ae795db32a04cc0e071882ba40a08019610658803722fe0bef41cfa3bf075fd3902f313c196032f06587276d968107ff81c60001a8bf02cad0bcbc28edba75439052ad0a91802eaf0ad882ffb0b9dd0c14e02e234bd54db63a04fe0fdcf869fed8e810a4990b0ee83b550601065b419320018dd06517a2f74324a743c438071fca0dc9848046b032610a013b406884021d08811ae427082ca50a2a428a7064c019383b54330b48d2070d803672f3701842fb20a9982a68073bc1e7276dd681c8db75a042e0c881cfe0f1065801c3363d073950c0ec81d7295db62a06576dca810b5842ab201a51c3622ee2e94c1c764290aee428bf0bc842cf10adcc2d60 0x51853c41cf1007c1d0a4f54c10d41db90bec51890ac2bf90770dc974804371d4a0143f97cb65a05d72d8e810bbf025d4ca014eb0170bde4293752a42f076cc2fab110942bf30710dc7548050e9d72d8a810bbe02e6c0e1900502f760a4d149d0b01db00a3d81ca6069bc28f41f9065a50e10dd2ec2efd0739c014c80c1002a02b42acd847911482bccf82b16b803f2e9c10baf82d6b0b59c2d6f0e1902ef40a4cc293d066b018254b4101d7a0a4e53892a81d6a068ac1eb8067981dad0a2dfae7e9ac1dceb98a041d6a43f4ad0b8c01dad435075b403b10ab33d382ebb0bbc438220e0902f2c0aee82d340b3a02da907280ac50ac30a2d129c2e690b7d509b276996815280659c31c01bf302f6e7c3b2552011210c1a3974cb63a041a650759428ec075a01da64a8422076a12ec01bb702f6b0bfdc2af35200abd42af70d29e1f2d9681076981a22075981d6300ccc70a03a91b90a3d4193c0aa841da36a60a3e65d6e8ac10698436e5d201064bc192e3f007bc89c01a3b52800407c0db7548040086d1fd0033007a0760750791b33a407e4714751c2eff0aeb42bb70b28c292d2a4754ba3b05fd05880261504100cb752041c7c071c0ed5181c065c4cf83d003721c4195ba62a050c42be60b8dcf80007832a1c8bc1f32095a82d390b4ac400df46b0ca4622e07cc42ea70e0b41eb31e343c) (cond (Nat.blt j 52) 0x175dc63a041d360152340ff0a2515d51e81fb453407cec3ee98e01073cc20b5841b82961720066d91900233482801cf24a5073dd5d420a58019b0066d4007e0fc07c341fc386d073c54cc19fd4a05724770b8817e82dad154c938c1d324a2753b60b0419b30afc81817aa9d6d8ec14aa0ca754804f80007a07834c243e019f947c56e4730bcf82f3c33b47f1660679a529d4e810a3ba9d6d82c1a75b62b042be86f75e45270adb029ae98db52a0400c2fba0020bf84018e898c40183b81f80143a003f2e8c100352a00243f008843ac1ac39dd56147306a0c2f6c0b090297a1af2a7061897849753a054802f300039c1b0dec3a43801a5b53f464066991b038215e84ba073e01f3206790700fda6705380e0b7b02d2b00ba6230434fe102c640a3881d3a1880bcb42f2b0bb07fc11b8c8c3e002dcc9410b32710acec4d01fa532107eac9ac2e7a0b800ddc3941a0b0b4a02d784bf53b460077902fbc0aff02c243135000670e40660645819e54680bff01f2d00fba650490b4982bfc4b4073c94e50f81de2072e0646a22b06a856b803ee9d410cc944c09b46fba7529053cdb8c00604f60bba81cf6b75f63b040061414d10e42f240bbc93d02ee843c073d14bae9fd96c1463c9dba7a04197400db5e4b5531436076e82fa00a480293e21af54e42e750e0b02072c01a790a3f81a6c065cc2f21 0x10040c9bc3f61d2010040690a6dc00c1941b763ee9a810023e75330024af00194f94c0b6068438063268069133341e32067c16d429be5316250ba842ef50b7a02de60e3c16c429b60a5e1cd46074a02976067ac423d478537074b421d4c2014765b10b9c298ec82c10093e20620b3204b0a435060265066130078bc29bb6220b78c2de50a6cd4b83074942973067a029750bbc96b82b3f0b6d42e7e0e3b42b2b5b2067b4507fbc1fa01843f30af4e247400ba213042ea90019080b5a428e10ac9d8cc01857c2c018874327498818c4b419ea078b029b80b9ec1fec07df4254c86010bbb96a9cb97f82dbf0a5c42de10a6bc2b3b0b6c438e95ae0a5bf2576cec10678cfb91c01d25974b21b051b82ea40030bce4008387f01d0aa6449cee42a43f9b0a74aa57d2928819e41c2ca40a6a829220bfb02c3e0b8ac29246250b5a94f81d7a4ff0b6e01853dc3c430bdb42f6b0a0c03ed2b8d8cfd44e01883d13cd10adf05d4da81fe6a85d63b04d84407facaac2eba0f80170a71250a50a85850a6a02c3c53c4f50ef0bfa988c2db60b8a42dba0a4815ed2801fba53a53b0bcbd3b02b7e074ec2a3e2cc0da754804c4a24f03eb07eecad03b03b6a1201a85b63b04fd82bf93f70100a457747c0c2dfd472742f829280a4992a16a42f6d0bd9c2b6c537))))))

theorem ok : empty (outer blk 53 700 54 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_case2Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 53 700 54 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v566 : CC8.value h 566 = h 2 3 6 := CC8.value_turn h 2 3 6
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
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
        exists_eq_left, v3021, v3038]
      cases h 11 12 13 <;> cases h 11 13 14 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021]
      cases h 11 12 13 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 2 3 4 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v566, v3567]
      cases h 2 3 6 <;> cases h 13 14 15 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v566]
      cases h 2 3 6 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18]
      cases h 0 1 2 <;> decide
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


theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H4 :=
  OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.main OMACombCase1.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_case1Proof OMACombCase2.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_case2Proof
