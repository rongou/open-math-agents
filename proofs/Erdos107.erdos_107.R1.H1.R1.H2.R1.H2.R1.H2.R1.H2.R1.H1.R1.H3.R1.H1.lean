import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-! Split the case by a decision list of fixed values: part i assumes that the first i - 1 listed
conditions fail and the i-th holds; the last part assumes that all of them fail. -/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1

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
  h 2 3 7 = true ∧ h 7 8 11 = true →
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
  h 2 3 7 = true ∧ h 7 8 11 = true →
  ¬ (h 11 13 14 = true) →
  cupCap6 h

theorem main :
    H1 → H2 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro p1 p2 g
  dsimp only
  intro hp h67 h78 hl hr d1 d2 d3 d4 d5
  by_cases c0 : g 11 13 14 = true
  · exact p1 g hp h67 h78 hl hr d1 d2 d3 d4 d5 c0
  exact p2 g hp h67 h78 hl hr d1 d2 d3 d4 d5 c0

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1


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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,false)],[(2475,false)],[(291,false),(3038,false)],[(291,false)],[(564,true)],[(567,true)],[(1931,true)],[(3038,true)]]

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
  (cond (Nat.blt j 16) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x44bc371cca01004b432dcca01004ac2e9cca01004a42e5cca010049c2a5cca010031240030f50020f600488380261cca010049c3710ca01004942e50ca010048c2a50ca01004843610ca01003fc3210ca01003f42e10ca01003ec2a10ca01003e42610ca01003dc31d0ca01003d42dd0ca01003cc29d0ca01003c425d0ca01003bc2d90ca01003b42990ca01003ac2d50ca01003a42950ca010039c2550ca01003942150ca01002c01e8261d8601001e0261d4601001d8261d0601001d0261c8601002ec150c820101a00edcb50406003b72c0101600edba40405003b6e501001e4036ea4c1001dc036ea441001d4032ea441001cc02ea6141001c402ea60c1001bc02ea5cc101700ba8730406803661c010000002fc100edb6404006600ba9670402c02ea18c101000b976404006500d876204006300c876204006100c87600407c400b87640407400002bc100b87620406802a1d801018000001f040261d88101000ba9570403802ea54c101400a654104048025950c1010009654104038021950c100c0076541040000005f0402ea4cc10040087636040000000f04021d8d0100000013c1006542704020031cc881006009732404010025cc88100000027c10076323040180210c8810040084320040000008f040150c801008008321504018010c84410040032107040000007f0400c840c1 0x40162fd87309040160ed8730904013efc8730904013cdc873090400e1dcb810904006ddb73109040136f873109040134d873109040132c8731090400f076521090400f3764210904023dfe3210904023bfd32109040239ed32109040237fc32109040235dc32109040233cb32109040231e93210904022fd93210904022df83210904022bd832109040229c83210904017f0fedba804017d0fedb9804017b0fedb680401790edba680401770edb9680401a51750edb7680401a30fcb7680401a10ecb76804017f0dcb7680400750eda7680400730dca7680400710fba76804006f0eba76804006d0dba76804006b0cba7680401760ed97680401740ec97680401720dc97680401700eb976804016e0cb976804016c0ea976804016a0da97680401680ca976804017d0fd876804017b0ed87680401790fc87680401770ec87680401750dc87680401731380eb87680401711360db876804016f1340cb876804016d2836a1da01005ac80ca87680401691330d987680401671310c987680400c4b000c3cc0083ec00c3ac0083b0016012a0a987680400f20fedb580400f00edba580400ee0edb9580400ec0edb65804013612009876580400e80edb948040084a801310fb09876480400e30edb9280400e10edb62804012b0f509876280400bd0edb5280400f109875280400ef0987428040) (cond (Nat.blt j 3) 0x4d932ea6124100d8b6ea5d24100d832ea5d24100cfb6ea55241007cf72e1524100880ceaea615241008b372dd5241008ab6e9d5241008a3725d52410089b6e5d524100890cc2ea5d52410088bf61d524100883b61d5241007fbf21d5241007f3721d524100cbb6e99524100cb32e99524100cab6e59524100ca07c371d95241006d7fb2e0e410078772e60e4100780beb6ea60e41006f8be32ea60e4100bdb6ea5ce4100893fb61ce410088bfb21ce4100883f721ce41007fbb721ce41007ebb7218e4100bab2ea54e4100ba36ea50e41005e7fae10e41005ef72e10e41006a0b8aea610e4100b82ea5d0e41006cb61d50e41006c321d50e4100b8b69950e4100b82e9950e4100afb65950e4100af06935d950e41005e0acb2ea60a41005b7fb660641005cf72e60641005c8ab36ea60641005c0aab2ea60641004ff72e10641005b0a9aea61064100a92ea5d0641004e772e0c64100598a82ea60c641009faea5cc641006b3fa1cc641006abf61cc641006a3b61cc6410069bf21cc64100693721cc641004a72e10c641002d76dd0c641009d84f9d950c6410048f2e10864100aaffb4c864100aa7b60c864100a9f720c8641004a7f2e602410049f72e60241004989836ea60241004908fb2ea60241003cf72e10241004808eaea610241003bf72e0c241003f08daea60c24100593fa1cc241 0x404b185d432a0404a896c732a0404a6b5c732a0404a4a5c732a0404a265c732a0404a0b4c732a04047ea4c732a0404a387c432a0404a185c432a04047f75c432a04042fa6b872a04042d96b872a04042ba5b872a04042995b872a04043da9b832a04046c96b732a04046aa5b732a04046895b732a04046694b732a04046464b732a040469a6b432a04046796b432a0402f398a652a04043c65a732a04046165a432a0403f6659872a0403f4649872a040434659732a040439659432a040437758432a040435658432a040090c8042b4222ea654732b0404302e8657432a04023bb73d81b040324873d41b040237b72d31b040320873c41b0402fe873c31b0403f42bc654731b0402ba652731b0402bd642731b0402e1627531a0402bf627431a0402b2657421a040421321c80b0402ee873c30b0402ec873c10b0403e2654980b0403f9321980b0402e6731840b0402e4738410a0402ad621740b0402a0652730b0402a3642730b04027c651730b04027f641730b0402a3621730b040276652710b0402fa617430a0403b3272657320a04027b627410a04026e657310a040277627310a04026a657210a040233fedca89040235fedc98904023afeda989040238edca989040236370dcba98904023436edba9859040225feda849040227fed984904022ddcb984904022c366dba984904022a)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x1015e56bea6e1d681015de9ae1d681015d65ae1d681011832e3b52c1011b2e63b52c1011aea63b52c1014f16ad97b6d2810119ea63712c1011ccf92dd7712c1011c65d7712c1011be1d7712c101686597712c1015fed97652c1015d6ea7612c10119cee2dd7612c1011969d7612c10118e5d7612c1015d6d97612c1015ce997612c100ebadf725281015bd9772528100eaadf7212810158eea7212c1010d69d7212c1010ce5d7212c101596d97212c10158e997212c101586597212c1014fd972e9281014f5972a5281014cea5ee12c1014c6a56e12c10108e9d6e12c1010865d6e12c1014ce996e12c1014c6596e12c10149ea56dd2c1014b6996dd2c1014ae596dd2c1014a596e5d281013a69ae1d2810139e5ae1d2810139696e1d2810138e56e1d281013853fd96e1d281013f596a5d28100ed53ed96a1d281013813e59661d28100e9b2e3f8ec100ff761ff8ec100fef61ff4ec100e832e3b4ec100eb6a6370ec100caadd370ec100ca2dd760ec100c9add360ec100ddb2e350ec100e8ea6350ec100c82dd750ec1012e6ea720ec1012fd95320ec1012d6ea71cec100daae1710ec1012c6a5ee0ec1012bea56e0ec1012d5952e0ec1012cd95260ec1012a6ea74cac100cfb2e34cac100baadd34cac1012eee750ca81012e6a750ca81012dcb92df50ca81012d65f50ca81012ce1f50ca81 0x432d50a010cb520804a054210804afbf9d086410a964280402990901d96e74b0429884201b5d962a058a60c681003ad1b9289e2f634299086010a96218049df65b8cac1b5d964a0405a836d577350c4ccd6e0dfc6a19660ca8100d874505ded8430907b610c6414019484201478217430a0761f8cac15ed016809dc2f92accad6c03f2e96010fcba6804da42c802a5958100d8735042a550a01341c4fd0d815a880a6520804299486013949cc4281178ed8310904e00843130549d0c681009acfb50d49b49ecb56516a00a542404295086010a5210805085cc2c1002b51f03f2e56010fcb96804594cf02a594a010fa965804991fed87439040639bafed9a040637bafec9a040635bafdc9a040633baedc9a0405eacaedb9a0404f4cb9fe8b0404f362dba9fe8b0404e2ecbfd8b0404e8ec9fd8b0404eceb9fd8b0404eacb9fd8b0404e0ed9fc8b0404e7621ba9fc8b0404b6cbfed8a0404e3a9fed8a0404e0cb9ed8b0404bfca9ed8b0404bd5f7ba9ed8b0404bab9edc8a0404b9a9edc8a0404b75f1ba9dc8b0405efba9d87b0405edba9c87b0405f0edf876a0405eedce876a0405eccae876a0405ead9e876a0405e8c9e876a0405e6cbd876a0405e4cad876a0405e2bad876a0405e0c9d876a0405beb9d876a0405bcbac876a0400d3882a58ca01016e15f56cea6e1da81016c6ea7216c1) (cond (Nat.blt j 7) 0x15693bd0fecba8042f145ac0c382e5f60ec113c635005dd6a84ad59159938803b60d41202805b060c3b41a909c032e590100cb45d12bd3dd5850b558ccbc2c03b432e596012290a333e0a137e52e0abb96d32b0403f862253e3be66356200ba650048b06d82fc3a42bc2e82f8016f1234ba53c3bc66142856000a965204fec8b89d82a8032e99010611b30ab0ac382e443f40a80e65fe2310974308042ea5ee0ca813bc0ab5c2b005393eb53753b5a512e7c03f60d41227062db9743905f0a85210a9b97d32b05300bf83e94ccea55bcf8d83b36383ff4b95370f40eacbfed9a041a84ec4a44dc32e98a0106e62122200a9756041ac025d4c4126adcb95390418c150c4201731980b05d3032d8860100ed833052a0e00fe835041e13cd01a207a215430a0429d48601759832a06db65d681ed974390765f8cac10770a972180405213a162652500d843505417965a731a0432d9460100ba13f43d0eb429d4ca013e852047afd83109041a832d94a0106db6d875a054a60c681752831b069ee54a810a975280429c84201ed9753905ca60c681b6d972a04012300a962204eed762a731a041b6e9f60ec100db17c5099e743981b06e9f612c15f5016f8ad43f13a4ed55d818d1fc03b61cc14363a21e100fe875043f9500a9650042a59420106f0cba65804cb0ac8be819818c1c0032e95015a91aa 0x10fc0b621080403b43b55e94b50a37c6f91a5bb818d38538ddcc1887e17ac181ce90f51855587f85917b41909c819570751e26b926c6e467600dcb5204ed9d1230790701a11774c657a53207d3e2a6c874a06d721d2810ba6418042d50420142000ebc7d82a5946013b0406dd2b93f07947843725960106bfdc973907f7250e41443d5d260ca813e210260c42010b1edc831904f006c129d5842c0edcfa5c832a0697250a81dc83109050a60c68101aa0e887a4e856d81c0f1ab312b87950b82614ca01edc8539047a490ef06516316d0f03f85b62dc950a1c3a24346b9396e0f23d402e950a011ac6a30ba6328052b1cf0a4ec53863f401af29ba0ec1c97e83b05aa5c974a05fa54c83b04391b8428950a30ba521804ea4037837a0660fedcb8056b40372e4816fb3fe5be5aa17f4a47340fec768040372e8814a01b74286adedc8439056ac0372d88122f00ba656045f91c52fd4ad8c89e8b803d194a602c16e76b7dc83209042e948201b5dca4a069d320ec12ad1c8ac9c4cf596a4ca8165a742a043fb29a01ca4e93b055c9d0a606c10bc00b0dca658044c8e485e31d3a0ec10feca5806d771d2812e93800fdc768043f7296010fdca68069721d2811fc0fba658042e9942010ba65280449c3fcec8cf3b7255241fe87439045a43f71960100c965004afc2e771fa0ec1fe8320904063c567))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x54acde85e839d4dc9b92fdd902e4824a47d421830b042e988601a6c842a040426427060658f5e802c9eb12bd8ec2d08c12cc29c2a09c149cdd85d838d2edd802d58fc2d8b902d94ca010065431054c49a1b981c8d3002d509010b5421804c0b52108057f8042110015085816e165277906d6342294d4801e04a0010c40813c707000ff5c91c9cff8d5d06347770a97a34a66320ab22752a22b7222610a14aa07e07f2676bf06b455b16e10b994a606c1526431a04021cc4c112416a2c48c2de99320ec1b54c83b042e990a010b5420805098c4281462a63c81b05ce604281edc81090402392c462876b07d77747a63a62607f1fb4fe1ff6f64a672b0a062a0a12af2353054f25605ac1b0342e4f410c8d84ac4bdd24d41380c4f1a0fa0ff0fb745b84dffb20c6416c29806241f94a47292403fb710107d62776807e2ac34c62507a7744776372a807c2a66fe00edc83054f16a1cb516ee4c68d49d0c281431980b050e60428117dfec8109069cf206c1008bd7f11f1c847c53a16897f98802d81c81dc1cc1d41d803b721414f32a476c22a1f446f6eb62f2a04c69402d949010ad0fb6528042d9482010b652180508ccc8a88ba003ee990100542000437298a010781ad742980b0466feba7c84b0729fa12c10ba752807fa10c641170014a15d0491d0e602c1eca7439043803942e9d0a010e0 0x429daadfb8481fe93f5af5aa49f82a18575736075062b1f7bc18037298811300feda68045b51887d84945804a369fa0ec1b5da74a0400a96a42790a20a34c1fd1c95f1cc5fa42f5a7b70bf1390700629c3f49f5dd0acd491ea43f8c9d8a8cbc4d48c4a947c514b23c90a9421804025909c1621980b041969b20ca81a6c932a044e365fa0ec1dc9e83b05c6bf14007746a67c0a107a7e10f52714fc7a10f62ff7775742752ab4d8899921d084241421980b041bd40ae06d974c83b048590c2816ba702ea9b250a81019d81ec1d1eec3bc9ad5b8a953d9dec3c0c8449c88c2e9946013165f5351011819d01e41c9ee43b49a55b0a8c4948844981bd1881e9c842b4a7a70af2207fa0fed76805f06207200fec85046cdd4be3e31ffa0c42410083103075d3a0ec1127072b5d742a043e5d0b206c10019d0e99b01c41a9ec43949855909954e1be4517b187169010d89f90dd7681990e41c01a59b5ec0389ef12fd9ac39098158c9909e938c2dc2e0a81be029003fb71815363a51a51a60a90fb0f21f7402ccb5eadc8fe3b0490a4146a944b5742831b045dc2a5d0a01b5d972a0458c073a1d9941a818dea82f88e94f48f89d1395da82fd4c5bc928d8bc92a9b21ca811dc860c2c14671620a6161b5d974a04042c73642d6612360667c7edc830904021cc0c16617a40b67b04b30b84b70ab0ac274) (cond (Nat.blt j 11) 0x4d94195fa6972dd2814e6dcb73190403f642673b32c0018295203670a9743810b042a4021cc5410087103041c0ac41a5e87fb60c6410a3070c87431905e97e1d0c6416a46a6061940150808156d742810b04ad8025d08810e50b9742804365d0a013ec3221dcc41dcc0760730cb9428054a50c281b94d83b0407fa72f07a7a97a100db97107b67e1ec14b40ed942804185dc81899e818396783e100c981304032e04c1943b81b0453e24e472727bb95d84b04206801b529310a04032e32c2a51bc328963b81b05ead498c42814a80a9520804006c06d66f060b019819c1a07a5dc74a0528c3b694a01001a5da837294a011800000fc1562061722734b73c81b04547e7e10dcba5804ba400647653ba17f77e0edca5804b954f9d7be730973c81b0402ff06100ca964056f422b801f0606627ff5bc636d87431904ae0ed05e448c3ae992011722f72a30ecba580402f52bf0eba65805ed49e325f60ec101ee18008743107fb610e41643981b05fc54a604281fed810904037204c1943d81b06e4f606c131ed032e4ca01a6dc74a072e7612c120600c0cb9528043b654a01cb9d87b043b72ea01fedc81907b73e1ec1743c81b065771d2810031e4974d83b0578dbac07396ac5e62a10b10aa7f15a41252bb2a577c0a747a1189078801d0c4c17be37c06a13ced97319048dc02bc0a44770ae 0x106a7e600db97207725cc64100dcb97040061ddff8ed45d1b981c4db5fa01965ced06c17a943e00cb84505af802e10dc1ecb410904021d04415345e30a962080400f015b8df957b5eb46569062983a43b72da016b65fc061ff7210c6413fc1a8422061d018657b11a2a73d81b04d9c2ec2e05e8fb45e06a400ec5e70e67b90ab00186b7fa0eb6ee062a43b019523c1d8ab035ec36f061982a83725d20155795401fc018697f877e0e96ea401d0aa8c0ac0600670ea06335fa81d5bb018a97b02b118df470608d61420a178407e0e200e98186337a7032994a01694d4006199dec399fb5fd4e9090a96e906298d0712a76e774ab8de818204c2f8dd839c1ca5cee06c10658c18deb0036e9c41edaf87b043b699601874310905b15f896a5cb64a06972e5281553f4198ab40060f8df02f82fd8140321c5416e0061ec187d43d43b4331f81a34036a596017f60745b900edca50455bc2a336f42d63807b3330c03780ba0bb6bd061e0187a0d0e90e10c0d7f433a6b70b41a0116eca88db90b18dc1e8cc83b2992010018380b86bb061e9ae5088288b8c2e41876061e01ed57b37b95029c2c82d8299006c3cafca060cdebc45b907e0edcb5806d725d28100c0ae27d3697efa5b974a076e5cc64100b973304bcb2df60ec10eca65804536206e00db418b13336a20a84fd0a70ca9658047eb2a761ec1)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x4016f67c43f168fedc4190405e316d3ed060c92ad2bc18603242fd3eb975dc3b07fb70c6410018ea5e0061c45a879c28178c1922067d81ac19e606395aad9ed9e52a1cddd06291fec032e10c107576e768fedc8490419ed063e0585dfdccd9c5cdf72d0c641622a5b832a0419f63762418615e31f61d48641875d43b05f4bfb50c6414ea5fb52c15240ea95280403fe160375062bd0990903b2e5a0136642760800ff1fcc4f96d019ee074063d818b966d7ef067a91f1d8c19e3a6b832a04cb819310eda6280419ba12e73b063c0036dd14100db841059ecd066d96ccdbdadc2d803b611412ffb50424114fea9b61d6813fd0a9532805fa6e4f506c1444accf0394006391bfd698f009752004194c420109531080449e596e0ec131f8c05a53ed0650639c18aa46d72e062fdbe819bb734066d18f9f819c025d4ca016fb5ff5eb7a5e98828156f7e0b9d832a0432e48201009720005ca1042811d49d04281529730a0418760fd753841b06e5760ec1629531a040655f1c9818e763a098520804ca4021d49c13e50018a01200609cef81e85f5657933545bbc507c09fc41b81bcb7b30704687b931ba4d38f5625f14000ff5418b76207e62bf7b0578062cd8a1b8818af6fe0ea4653fdcb7d84b043c8c9432dd4a01061c818a11a85781aa0eb0018295fd00ed98505fd9f91bc857b4261071363 0x57fc2901b55cd2bc03710cc173b69fd4021d00c16e46ea0659c1a600696363f27e006685bd0ad06d81bc1dbfb710241062f43720ca015e10b918192a0a596d875a04f8cf883b658a01831c40b05485d02c13aa3a8016f019a200c8755061d710ec1853c41b0614f102c163d217530a04e88046e6261b00e66293e5065901966065a0eec0210c5417ae4ed4f70629018626ac061b170e24e7403b725a011418fd3656ed6eb061fc18790c9a13c069ccf8212a114f02c42c80062a108dbc0bccfd401ac061bc9a10992b3fb61064100b482f438019627a94e8062856623065805060ecba138043b323e4be0bc6ab061c43b2e9a0136936b421fd8431904adcfb807b8148cd28c192d0119019260bc008743404d0b800c87450455fd3b97a34ec060dd0064e0193c43e4ea17d3ab3add8431090480a6b97d84b041839061cdebf2e7e12c122d0649401a0202cc2d8193877f4be317e4193413a67b061b52a3fb7202411794b1943c81b04cd419244ac0dcba680538ce90e9be10c4241431c80b07b73e12c1063f00179778142bd7c8192d064c5294fe7f210c641c8431090610f0c6c10609cf912f0183f37d28dfc0061f10cc5d42ad7b81929064b4c00dcb850418754a03f476f5f75f5065a018253e20eda96804183c1419237724b14b91c18ee06198dea5cf706c13f01fdfedc1090610f042c1) (cond (Nat.blt j 15) 0x14e84e600edc45043aa58a01063ac7d772e5d2410b50bd63d019c12e09063d41ac19aa069f42984c19cd0bdff419be7312f111c8d6b08062b538120b700d8755044a4fbda91bbb614c4241019b419774b5062b07dc1a019a7722062a06063c97b43d44b419ab0bd658dc19a56fc0a55ab4e7681cc182e6dbf9c9019a1069e828d9c10b019a97fa066edcb8bb87c02a7fb71d2410af6c03721c016c18019644b95ff3fe3fd96dc75a05d79c3e73e5001973062a12c59a44a59b10a1d8819019a36fe0629019a70b9558cc2063b81bc182a5c1fc18e415cc920e61c2c0f9019624b774fec00629c7c99a018c19a26f9062edbf418a3060a4197a07e128066982e1fd419b67292e976ffed8539042e42bd35e563149be818e23998c2fc79c84a95bfb97d85b04f3832e58a010cb9218043858a5cc681753840b04ef48654c28101980196a1ea4a86c763c065c82c82a0b57c065e1bbc1e16e8480198197a06084e069b41d9fb419ae7212e1064c4187d96b832a043e4efdaf9aa14c6102c10a92108059ca4adcc68157ccb7d43b043a404a2061e47918e95065d056ed062d419726e96ef061d43e819780aa065b02b028866240a976107063d3f94a60ae4aa0af3ec061dee5750ec1b97d43b046e14a5cc681018d8196047e061d47811065b9b9419706eb061c43d819740a6065a02a01f8036d0cc1 0x1964c83b050fc00736fd5e6a5b964a0761d0c241dc9643904a84006f067b14a9b8c9b1be48d9fe5bc5db540a05ac0654c7061ec9dc64324a14346f347c47a086e419a62315204e27e9001b819eb6e226b064063f85d372588641103b2596016ee07d401878274435060b1bd88cdfe1da80261d00137919f9454be4b03ae001a9af899dbb01ec180e061d89c90cc182adcb973905eec18f916f6f37675e662c06898b377dc974390419300df8bf61d0e414ba4ac3aa0019e36ba2630666e807770a061c89b90bdbb1ee10d9bc08b5fc98a610681763064a4193d4f20b81be0cb6428057c432dd0a011b062b731a0402e9ccc10669cff158ad9360ec13b83ef2b94f146d065dd9d400648c02ea5c411bd1a85b71819754234ef01d066e9ac418ed6e72247e7629541a055e4192a3a50fb5b93b03a0db97309058a5d06817204232c327bd87421904f9c192f008d56d46d89e8d1b97b05f506398186e5bd57b741830b07fb4c424143a005410206e534c6c10a95108054a504281b95d31b048900416b4eb17cf6e550e417fd7a3222748310a049bc18bc529740a05965d0a8156f43000b066a1399ad47c9ed55c023ef6fb00192e962b81b0658acc6c100cb81504186bdcb31090402cc40c1008310104032e0dc1b1c830a040064947f92f04d019b606f066b819ac066a9cadc8c4a82b13b850bc4ea)))) (cond (Nat.blt j 24) (cond (Nat.blt j 20) (cond (Nat.blt j 18) (cond (Nat.blt j 17) 0x16213d22755802990941763009642505300a96460529139cb84c841a88570067e93e1bd08a4556a276001a7d0ba068dd5d4adca5677b806c47443256b067c48066c9d90a8418645fd4bb1e77ac2ce2710064212041d842232ae0e856e5fe067c93d93ac89dcf55a0b2746e86f00c8c863ff2fa2ff0a44e6735a5cb72a05a640664224229002d9ca81a335711958c19ae06876027d061801a734e1099dd88c18ec2ab3200e577c5fb4e34e873a01ca4ac81a3206bdc1a6e4e0067c11901d9ce7fb60c2414e12fe77a01c9d8a989819ee4bfb6d874a05ce01bc0069d02c41a2e2ae56c72573b278060edebc18d1ad0a57d12c92d06f9e8c32a58a0110182a525502fd7d5389cd02a54860138262047a7354784bb775622063ac54f23e1001960069c42b81a2b067d95a5ce09d418380076211040372ddc17fa7aa066713bceb0ef8032e948114e2bc008742505ae401d90841067891d36e590e4101beca911fd1c12d01be96e10a81a5c742a0610b4c6c1c74ed3b041b806f6064e03b2e5601dcb7439057d5abe56dd0a81d8721090419919c0066854e01f419fa6f027a5367f77272640609ddecf4373f55e00a653280449b72e58e4100dcb95053b4ef48f296e58a81117db72594e41483b258a014bc0019f36ea5314a86fa4a373c2e0062c818b84bb065c8bfec830904306add2841a2e6fb 0x15206ec46d06b9819f7064d72e760ec106dd037be43265b932a053b01a625b8181a3e067b4932301de93bd3d03a10d10c564eb01de5ac965b24a30608d3a11b802e594814e9064c0be41a3f5b5b6d832a041a3a07114bfc19e9093b13c50c5300bfdee019a4b6d932a07b67e0ec101dcc9f89a54a94ad4b0cb40772069ed6e4beddd0b9418a83d3c472018782b500ba960056c9989ca25ae10a8172f63f06bbc1a354e03e326c0ed965805fad4e09a56a8ad83064c41a2552e0ec106406adc05b4069d8bd9db5f953b0025948410095424059b1db4af818a1634008310504e36096d832a05edd0ec38c18f90e010d80ced485e8656dc86816bdcb7d32b0499407664bb7e64e04ff33376ea6b742a05a072001ab30f05ab069a9d8c1a6d2ed7ee06477a2b7061e82892a87f41851a077e2633075060067a15f5684ae01a274c025908010ac58025d08c12863387b4110d02e5da837724fb076a5b742a046956881b94a819a358183d3ff0169d3f91ed8c57b4d068c800699419ed006320204020c814100db833058ae0c28117f068b53d2d9760ec176a475001a2d2e20e576f009743304025d8841063e50974b83b04af81aee066c296e5ca810669c02e58881063b3fb650e4106894ded6d82811b8ce0bc13b0006a842f81a3b068995e5cc8aece56b7bc07047843656f067d4c066d9da0a941868) (cond (Nat.blt j 19) 0x1001a6b06b981aa66247bc3661693085727bf57b06be95ac1a610a200a7651055a43b5ea53d48c08d9bcc19f8269261268330203061b8633b001a71069a41ae46221677ba28657006acc1afa07853a569068fc281425aa81be71d4a10c68100d843004197717a009832404894186a00985200419f3531068c4cd88d4187f17e173233176175001a6406afd7f458857b806bd41cd4d55901a3a07b567101be20984318045d818690619c19f1067bc1a2f622061f5ec025d4860100cf0183d0688c18e93276a24fe067b40067c01abb069a0b560060f01a22278a74d83b04f06da41a2b063f427e154006ae4ce4e068a819686e953e5e9060e93adaa4ce0fe01a22215854dc319486016a47f1672067a6e9360ec121a430a0432e88601bad832a06eb64ca81066e1700cc97c01a3f06ac9ea470688c19615375e24e46a23f100d983305599bdc1af1063d01a2c2fb2fc6e1065060c819f80054212052d11854843c418ca8019e10f3ba5d84b054a9cc6810cba528040068c41aac32c7a35ea5310689cbd8bdc18b96bc06832406e2a3530532095854d19d019bf2ba47332216c001aab53032306899ec91066f91dd1c9de4032a4019bd7a30629c182b067c419650658c1ea9d2e0ec1100260c581063ac025cc481067e11b805e477d06a99dfdad819b92f0062cda4fc4936665b64a70609c56a6774 0x11ae3ab58196452a6f1067801866065281aa60fb3f8238381bf6fed854904037214c16f526f270271064d81b018b2069e82f55fc18be36306724a96c852a041a3b5790ca6218047e818e6b9d852a054aa9b25d6811b82f25f50ec1219730a04006ad5980695fe0e88d6e8064bc19418ab069cc193b521066dc183d0b6578141bed062dd9986a8406096b852a069ae14a81068cc9895c418bf668524273188f4006bfc1ab21a237f63d29b94192c062062a01a7000a865205fc8da01be9062d5989fc02614860157b0b7521804181dd018b5062ec1a35068bd993fb50c241ed4fd3b048610c2810619819f00a9610805d8a5ae08681018d01af6179061dc1ba1241a271ee00cba62054f41a282418a06f306ef81b25062a019221c1a705eb57a57006999ae4306cb5fb9acc1a6c52c5ed5a14a45735bb063a019fcfd84309053a15cd3f8006bcd8c45d97a41a64063a9391ce53c81a6e067815e1bc53a84c0499bbd6e418ee4a27e15eb0ca9528046c95c1b067e5ab818fb219430a0432a486017387a4067a5be0062d17236f0688018e6061c14dd381cd53b832e9920100a9642041bb606280187806bf4197e06ec818ea338497bdf06ba1ba41853b402a5488118ba02f01975520749830a055950e55a4869d02810a742180553b7bad842a04006b9c5a95b01a62341afd08c10a067e01872)) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x55b048029838c4f55b419f50f15e64ba4b60ec061ec1b2a43ab6d842a04006da9aa018613ea4c1a7d717b97c17c818633b4281ae53b537846206aed4d832e54601560769060dc18331e13375300e0532432742830b0419ef560659721a04299442011b5519420a046cae534cac100974120432e5060100f841a74060e8193e10263706ac94b54e1d846e51001b6067e060dc1c70068b43d16d81a732e90f25b4cac15e406998183806381494e90a8419345b917762717c067f81b307355f05ee001ae53be06cf99f01835071b81a2b0f25b406f900361ccc100d9737041a3f5e10698c1939060d418bd269068d41a335320d488e849f989019315b617496c832a04c06ae81a20201b2c7315ec5ea018c1d89498eb002e60c415b3019d19d81c681610c1af413b670b96d83b041a24068f83ad6b54907bc1a3073f00182d06cd99d01abd216f8182f3a00658dbf92801c665ba12b5bc062dc98dcba56e10a817efdc874390419fd06acc3a01b82e96a81a3b06abc7b16bc032e0cc1d842109041861874d32b041a2a068a1ce7b23f4ec14f6001ae2069901b2f1b23af66d6926fb065a1bd59cc1bfa27552e27606790193c06084186a3790720608c1a418b806a80e06aa862774f8066d9de455ad0075212053072cb7d85b0418ec0cb7218041a3f77e494061e56540669069801abe06ac81b2b 0x5b81b8819f55a37ea0643108055a4fa12a99ad11bb0a54208077258c6411b14a35ef001b2706d8018766be06cd488d080197d281c82f16c06a019212ad1340629d8d4715e817c461002e60cc12f07e506ac968c6c81bb762b06db819682bc06bf0295bacaf81baf5b6fc8430904193d73006bbc1ae927201aec1b7d3fd22006f1c18a40ea65280403aa590112f00a6524057ac1a337ac467521730b041b68066b15f40210c0c107e0bb6e400186e06dddad4fdc1a57ed7f57fc5b018703e106690c5e324873f5be063b8706bc85e43072851d04ac18ea5ed060948be1cb4c6c177e1e4001aaa061b01b756b32819d7f4186e3bf06689784719cf56f018ec5f95fb16a141af01775fa36866d16d0659818f606790216e52a63b067b169818e800186b1f762462206091daa952e0ec1fd87219055c58e13d549c5bc06af061a0fc41b711f40635f9196f43098857d57dc1f0196e0f76a56a946e06cac1b2d0678018290fb068e95c003f006b84186906a8d4f159ddc0183e1e85371bb43406bacdb000619845ff5fd5bb0615f7061a018f0081aea66506aa0ed05cdd944986e8006db818653ee066c419630d7f97f16e81817d818673b8079065acee5a88f98f881b2833ba5b942a053f9388490da5df4006db0fb1aa9e5f406194ed81dc1c7c54c06b9d9f1a80edc1b260c1961067ecf901b65) (cond (Nat.blt j 23) 0x14642eb57f743c80b0402c9a81bef3e919b95180037210c1069e6e97212c15240eba518041bfa670520ba7e84b040265462064f49981b2fc974309059b42e5d4a0177273406306ca5ab800c1afa002070c0006dc01b7306ef50f5bec2bc500a985304199106cdc74b91700f60638c6b19c418d8b460098522042431066c01964060841beb5bf0640018b006db418b106ee9be10e854b716e6300ac00a8656042a150a01065b4d06ccc3c86a018818bf7d8a54860c2c10b706ba98ecc898f4f948b09d4bfd6ec2f40062b50d9bd08e4b6e606cc418049c2a0fc00210c48106890ec419e20ef1c1bf55b4471069f0606c98436e3f3376642b81b05888206b9ddf0d6694b001bc418a943323610506fccfb4294806cb8ebc3b56c81b24b97310904dacfc0dd1c6362fd32e3b8428529431a040430233096bc506caceb03a81a3f4285b006ea4006295bb41bac062990bc406ca8eac3a419fe0ba6e306da5afc32d8ca01603fc2818c98d06d92844e1fc9c06da81b6c5e035b987c9f1ee067c41a3d426063c41ba74b25ae3fc4b0b63d81b04006ccc1bac42c22f6e86ea0628c1f98c18c8192d2b9070066a4d4a9068a41a790688ffb5cc641067f019fa06ca96a89067a04d5fc41b6737e3346a3dc954390476a067057653f0fec95806592e0ec1db963190727b5da815f4a5c964a0529c40089c187b 0x52f01c3401df819672f46f50dc962805fdc006dcd2f919ae5f70ec1a97c83b07fb65ce4137124c8c1bbc2a5874c31b0402bc7774b9066d01ba6068d9db41bf3638071dc1c79070c909b25cc4241325d310ec1064f9883fb710e416eb2a47ae08006f892d4036610c1066bc1ba14e7fedc839041bb4b5dc84a04772006decbe9ed25d370ec1974d31b049bc1c7fb70c2413a8841c30b0400714ad4ac06dd9beff21d0e4106eb5d9803720cc14a44be066981b78001b3b5e806aec193162a00ab1e9c1c3f064d9ad59e95969add4a8166a06ce40063f818fd2aa06b4a7068901c670728419a4073a84f10fa9761d28100b9522041bf20eb952804d9003fb61410719c19ba57a071845d12d189d0180361d18146d00d7433045903210c6016ac066b5dc0cc81bef4793242e32e5339a6b952a04ba81ba00018f42a147e071e0197b06cec1c2677c77e00d843607fa10c2410b753280503fd0c197606da1b6a771eb65d760ec107d06d8dba00749f03b50c6016f647100edc4405206aa9e94ae94d81bfd00c9433041c2c6a2ba7c94b054c40063ad1d182775f81654a50052103041c31070cc1c6d065c01b300f900d430504ce803b611c100d8402041bf87700084301046fc43f124e00a75120519c1aa152d751980b059e4e01046c5b3b97e84b041be60708f21d0c241f874309041b6a6ed462))) (cond (Nat.blt j 28) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x41c74061e5cd1cc800728819797e0241bab11e881cf63b0062b1bf01bb3070f0197b076c81b7122b0c1bfd874dc3b041873061dc1cbd7303419aa6ef014801ca07be1c1ba900dc83505dfc1cf33ad062a5be48a01a7c17b63f0ec126e06de55ae5b70ca8106799bcc07ba7312c18e2001c7b065c9ee41dab06da80321cd4106e8c03721cc1779073b4e9c18a3070cc19726f32222286ef0c186f96d874a05c9db9819a1001cbd07189ed49bb21c842410ad27052a271964dc3b05b8c0065addd01c2e06fd5b81c9321d0864122a01ec13c81cb6068a5dc81ce63a006e8c1bf30cfc5be439948201060dded5efcee0cf418f971f85f9c1ca106fb12f002f306599eb93c1c941cb40689d79c1bf166f06cfddc01c2a072c0186607390df81ba1241c3f33c068ddcf81bb9185072a033353a36e14b102c133a062b45c007e2a97dc4b05a9004ec76c070981cac061881b7d06fb428c85def85c41959c1af407a92ee4eb070e81a3273906ed019e40dca9680419771957bc7e27be3320ab6a12fe96b752a041a7a06df0c01e98193f2eb071a13a01be9768070881ca8060f919f21d082416fc66606cd81cbb37506de321d482417aa0ed6ee6f24b007d874c43b05a069d19a507336b67bd06eb8cb4a90be43a97dc3b0545290138cd81537958a3bc00b9538819bd07d40d91781984306cb5cc7202c1 0x41be7b97c32b05fa5b941c3e19ee40073b8182c0750707ee075881bff3fc2018f81730731747ec001ced060ac4c55b4a7a2063b4fa81d003720c411c606ff4fc01a777ec073f01d06e77210c24106ba01d2376a7e5069f01d370feba6805bd321f4cac106bd25ee10a8106efc1c376be7b2004ac1ab406c80182b56007606ac0006090da4377b063985addb85b027e406abc6cc1cb5772001ce556508306ba02dc1d0b06be85b41cb4004981caf07391590182200c873304032dcdc106f851066ed4b0031d0c4106bc1f06ef91074a5e3cef82d86ba1d30cac17b07e0070841bf1a65b32b048c8421090596610a810ea965804995ee829c2b8031cc0c1421c30b041a2396dc42a05cbc0072e03f14e14881ae709842180419e61ef172cba74390545d0828152e842c30b042980072cc1c7e0f7066a94cdfc43d81c62007652105006ebe1d70cac17f3737601bba0728818b1062bc18a9071b4372e560125cfc18a6071a81aa77b0601ab106dd41aad067e5ea9c993dc3fae9601b96c32b0418a000fecb404972206ab1ddfaff72681649832a0403b26141062c03b25920106e805ac07e6528076e01b77066c75d0842417386f5b96d74b041b6b066e43ae596017a1077001c31524065ed0a9dc81aa107906d9cc071d5cd5e91ccc1c3e061e800728d48c197a065f0a15e8c1c3d09dc41e01b66) (cond (Nat.blt j 27) 0x1064bd3d01aac4ee77d96c874a059e41aa95a7061a15d58b81828a6d874a041b2a001a231705ac14777806498372d9601b6c874a041d64064a1ee9881ee17f819206e56705664f4061901aa30f86bd562628068cd8a80101ca8003072a40081dba001d26067f45a969818640ad4ddc90067fc9fedc879042b41b2600dc875047c41ba157d4ee06c841d6e073d41924064881a2d068ac1afd7fe00742110771d086417697707b25f8569dc8721906e9b1d2c1069cc18f4066c019ac074f19d01f01c9dc5dcc1d6d7258a813330019f5060f0183a57e20b7fe072e01c2f0c18fe063d018f00637ac17d074e9ff1eb81a25068841b7906fb50d1fb0a9c2a9db18801a61963dc1b041a3242d0019f30739d5f0183a37f1819f525da02a83c4bddfa9da81c650819280ec0a93745f82a50a8001cfb060e55edfec1cb5148643762060069c9fe50c46872c31b041a21066a9ea80073e419f057919d9429cfd83067c958c1b2874dc610b0c6c106df418b642e071adfd80060d4de81cf75771157ac2818f70dfdc1c2845df85f85f1da05f41a247f55610ec42d0a606c99f94031cc4c106cc42b0ef82d0cd40060ccde1ea818f509dcc1abe1e207391e840073d0183213857407b45ea418f43f11c1bf124f21538021d09c1581d7e07090fdc1f825d086010dcb96805fc41aa2079c84d32b05be81aed 0x58acab699360ec1366001d755f55bf5e0a6d842a069b650a81661338363072f17c8006d1b6069a57c97ac1c2506aac18ac06dad4f199c1aa133d53d6616e0a6d932a041c78071d97c0bd41cba001d6d1b406b062b01a675f05e9061d01d6b00c97310403258d410edcb480419ef066a41e67073881aea0629db9c1bb4070813fd4ded930cac100ba6460487b76600eb4218042e90860106a8803ae9101067b192a4ca81061843b729201b5ca64a041b62061dc0074bc1a3b5e433f069b590a606c13ae76300a964006d7259281072f03b6992016615606625ae440680321d0812450edc748043b70ca0100dc735041e35001d3a4c1876541a315ba0defcc064e81ab506acd6d10f1a94909e981a635771b963c070943e96d41d2d001877074e525b9068c01ab4072990ec03720dc17bd281936064e13f41ab54f7070ac1a697e7a6dc32a04192d073c4186b060e58981d3206a804001a2d17a44f5b6061d08064d842c1c297e562b064b19f15c9480183a06ac44910e3b73e0ec1074c01ca26a0973c80b041c39069f47e9ea8030186f381a2a5b3141933068e8306ab81aac5ad46967e56b963c81b05d6ed074946c56b58d01bfd00186f175301d2e068a16c43064bc19314f606ab93c16a93ec1b78060d4186b677074b1aad5e18c84a0182b069d18cd8d698f606c157e00186d173296bc192d)) (cond (Nat.blt j 30) (cond (Nat.blt j 29) 0x41b30063b41c6606ab17f5acc606bb0566a5fa572062b4187106ec17f843a377c6a0070e81afc6a2a6d872a05f67b6a07bc061c97d32b0406301f40ab629063a97dc18aa062d01d2506cb55bd99dac01dab501c635626d7d81dea7cd6626ef719919fc0063b42a01ba87a073c060a419e7070e801f20a906a9418ec0a762e627062c81d2306cac1ceb063a01cbf06a9c1da9481bb706e9c1bf57fa0d5b5dfd96a50a81069cc19a90609dc89cf81c3873b18bd01cf05a90629c01f0063a98b02958941beb0982108041ba415df01a71a65d82b041be106093fb608641077ddcc818a3ba7c83b041ceb002847ac1a7e6270a242a7f3620063841bee0edc768054e15c01a7f5ed0628055a2c74d83b0505eb076fda86db25d28167a735b5c742a040069e47981f41da25fb062f1cfc1af95e906181fb818a606ded5b01901a7b67f6667bc06aa599d9e0efad725ca81001a76062f07901ed08c1da06205f9062e81cb1069e418a4075ec406ea41cf506bf450096531041ba606f995a418419fb419fc267506a999e99ed9f1f957994f81879295ec0075ec1a741e20795fe5f7062e01801caf069dc18a2075e4025d0c4106e98e67d006532405bd802994c41ba5c73b0559019f6066d80325ccc1073b81af606dc81c2c071a81ab20eb521805c9403ae950162e536061c4662962863c6b60d9981ab6 0x4192b66d201ce0060ed71bb06da01ae6074e9a802bd9f9195ce0ff42990c60149dc1365b742a041da900dba66057b53b1087202c1076f18f04a48886d19f4183f2af131073b8dcb1d3e0ec1ed9fc7b040075b41de622a064901db1064883848a19982fc1abd06afd8c106f76316605f24e806cfc1b610a8060c8c0dcba480588690ae06c11c500a64260418310dc96480418333bd06bac2c7e1d086415765f95fc63c069e41db4061c4684681b8c98000759c1d6f0b966006adc8903077f0182c197f0a1ae06ae41b3b074b59cd8e97acab82888e4fc09c5cac1aae6bbb97c83b04d900075941ab52220b746122063e06adc81ac1428063fb06ce41d2b6715b5060a84762078c95f57e9388ab18e2992e0ec16b9061b41a7537400cb733059ec562f007f42d82d18ec1ab4146a6dd320ec107cedcfd8b04fd81b34074999b16c18cc18bd063cc1db4074b99f95b81841b3667806b8bfb71ce415776b862b007ec2c42c81db4637076881aae07906ac18c16852071a81bfe062ec18f1076c81d2c731073a1b06cd01be06053b2101823281ae00744220fba64807f71cc641063ac1871007e01aab0af634098b418b8074a41b31063b81bad0719d5f81aad0729c1aed6a9197ed5cc18ae061c81bb1063a81d04a8df01cbb072e58fd7e9a8d5fc1918ccce01cfd007dc2b81db363362c062dc1d28) (cond (Nat.blt j 31) 0x159d66a63c078dc59c19b176c004f81b750a9072ac2bc7986a81d8399a06d0ab0a87aa5720ec10b6075b11c0e4b8681de8066064068cc1bcb282ac1be4006210305195c87202c1285995961c80b059371ca81381e7206cc697b5928133aa7e1ec1078c43fa94601067066b296e58681001b6b0bc50c134152bd1076fdc959a41fdb068a819d2631742b41ba30758c1acce01d7707c2c4f07d9d84feca1c1941c4fdc013306da81f81ca00a41bb17f0ac0bb154f872109041aea0a0069005a08b801676ee0b601bb5ba006ec67500598196f01ba819700059019a301ba04d002a90ae013a4ad802a7b73c80b0406e306ef006e206ef406e106ef801396e0579004e1afc8b406be0a701af41c3a01af108406bb6a6004cbfb210e41004c5ef406b7633004bdad94e0012e7a9009e1ab402775e5009d94d8027516100196e1e7004a42a8027266a00196b17200196a5f1009bc372d4a01001967062f8006598187e001afe062d804a906094006bf018710099c5e000fc734001d3762a003e803721dc10098c0372d90100985e8c00f5237001da2533001da12e8001da800c9833040077dc03e1cd41001931077001df463e001931060c0006ba01dc0078dcfa00075fc032600c10039d9b8192c2581bc06b9c1b69074eda842c01ce167f060f1199ce4ff826695c8981a686a206190022f2310e6470 (cond (Nat.blt j 32) 0x1081f2700206806cb000ed072f829c2c805ce0682474c2a81a642bc0a807c903062899f80299488136a07b067d5bf019340b00b60750a20a5125078c1ac1dd805565cd18c1470bd07c881f42a01a622ba0a606aa01a78069a01df30b16270749c1cb90679018f607af41abe0ae0ac0638818737754297610608c1e2f078ac4ec18fe0a10a7435060902c03b729a01ca5d94b06db294a81003062064f00082e4044f060405069c02a83802f81ec1f82e81f64101e290a00a20ed6528041af507bec20658c1aa1077b10b419bd541eb607e16301e3ca183069b82a01f02f037194a0106bcc2903a82dd12b301c68811fb4e060fc1c02941e82d828c3803a41afe40ac80081df400407600454ab95c84b0400c1f2d0030a2002077900112069e000cf069bc00c1eb80020b3002c41b41e41c3906407af01cc1c82a419a61e300d3c1e65072881af107e063074f01f6c0799df803ad94a01521980b0403ae99012a20668802c1e9d7c186506a8c1e6107bfc19c1de4070c81eb70a707900dca70041e2106506806707106c077cc1a30068d01bb773907ab01ebc943c80b0418e7064902e9c8601a7dc32a069f20ca816c1da700307da000c5c800c1dc0081f75001b7613f0e771f401a01dea0a50a45d2e82b9cc19d02e01bae0b007709fa08fc1b6b069ac18f772806af41db0076901da2077c81864 0x4008307c06f0031c1c000c1ac1aaa0030ad0030e20020e00030f0002067ac006320189c0646d4065281d154cb309682d02d81a702e835094bb0398606ad81aa6069d81e21635074d419f20fe07bac1aec0628450be401aa4ca5d84b0418210eca528041830060b01961b5ca74a042dd0d003df591060082c01ab2077f419ee06ba02c81a6c2e40ab0ae078e5dfc07957435c1bd014e06c19a20b9c3841eb86ff0b1069acb8c18a93720a3064f02e0032e958107c0ac2b212c003e81d7c0b40b600307c980))))))

theorem ok : empty (outer blk 33 700 34 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_case1Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 33 700 34 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v567 : CC8.value h 567 = h 2 3 7 := CC8.value_turn h 2 3 7
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1931 : CC8.value h 1931 = h 7 8 11 := CC8.value_turn h 7 8 11
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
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
        exists_eq_left, v567]
      cases h 2 3 7 <;> cases h 7 8 11 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1931]
      cases h 2 3 7 <;> cases h 7 8 11 <;> decide
    · revert c5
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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,false)],[(2475,false)],[(291,false),(3038,false)],[(291,false)],[(564,true)],[(567,true)],[(1931,true)],[(3038,false)]]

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
  (cond (Nat.blt j 16) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1004a4365cca010049c325cca01004942e5cca010048c2a5cca010031200030f50020f6003f83e4261cca010049436d0ca010048c32d0ca01004843250ca01003fc2e50ca01003f42a50ca01003ec2e10ca01003e42610ca01003dc31d0ca01003d42dd0ca01003cc29d0ca01003c425d0ca01003bc3190ca01003b42990ca01003ac3150ca01003a42d50ca010039c2950ca01002d02dc261d8601002d4261c8601002cc261c8201002fc150c820101200edcb60404003b72d0100e00edcb10403003b6e5c100a00edb9504006e00cba9504006c00cba910401003b6e1410000002fc100edb8304006500ba98504006300ba98304050032e1c0101200ba8730403402ea18c100d00cb7600404802e5d901001ac0361d881001a40321d8810019c0321d80100194400b876404006300000af0402e1d8810018002a1d80101e061009876404071f0098762040740261d58101b0098752040000005f0402ea50c1013008764604030029950c100a009654504020025950c1006009654104010021950c100000013c1007654104010021d8d8100000003c10087634040000001f040261c9810040097322040000009f0401d8c8c100800b4320040180290c8010040074324040000008f040150c80100c008321504028020c84c100800732110401800c841c10040032105040000007f0400c840c1 0x400f3dcb84090400fe1ffba984090401fdba974090400eb1b5edb83090400ebdcb83090400f61f7ba983090401afedb73090401f3ba97309040130fe8730904012e0bded8730904012cfc8730904012aec873090401a3edb43090401e7ba943090400b3ed843090400b1ed832090400b3cb832090400af179edb81090400afdcb81090400a9ed871090400a7ed831090400a9cb831090400b4a9831090400f2f8731090400f0e8731090400eec8731090400b176421090401fdfe321090401fbed321090401f9ec321090401f7eb321090401f5cb321090401f3f8321090401f1e8321090401efc83210904016d0feb76804016b0fdb7680401690ecb7680401670dcb76804006d0eda76804006b0fca7680400690eca7680400670dca7680400650dba7680401620dc97680401600db976804013e0cb976804013c0fa976804013a0da97680401380ca97680401710fe876804016f0fd876804016d0fc876804016b0ec87680401690dc87680400c3a80083ac01651240db87680401631220cb87680401612032a1da01004fc5883e61da01004f45803261da010030fc0030e80020e90030e00020e1004d84e42a61da01004d04dc261d960100212c004c44d0261d9201004bc4c8261d8a01004c0261d4a01003b826194a01004b0261d0a01004bc36dcca01004b432dcca01004ac329cca01) (cond (Nat.blt j 3) 0x4baffb6e0e4100887fb2e0e41007ffb72e0e41007ffb72a0e410089cb8fb6e60e4100897b2e60e4100893b6a60e410088b72a60e4100880c87aea60e41007f8bff2ea60e4100adffb6dce4100ad7b6e5ce4100be7aea5ce4100bdf2ea5ce41008d078ffb61ce41008cbfb21ce41008c3b721ce4100aa7fb6d8e4100a9fb6e58e41008a3b7218e4100a8ffb6d0e4100a87b6e50e4100b97aea50e4100b8f2ea50e41006bffb610e41006bc9e7b6e10e41006bf72e10e41006e8aeeea610e41009cfb6dd0e4100adeea5d0e410068fb61d0e4100aceea550e41006849affb6e0a4100687b72e0a41005f499ffb6e0641005f7fb2e0641005efb72e064100694987b6e606410068fb2e606410068b72a6064100680a87aea60641005bc8e7b6e10641005bf72e10641005ac8d7b6e0c641005af72e0c641005d89deea60c641008bfb6dcc641009ceea5cc641006c3fa1cc641006b84f7b61cc641006b3f21cc641006abb21cc6410088fb6d0c6410099eea50c641004cfb610c641009c8591d950c64100986ea5c8641005831d948641004afb610864100ab7fb0c864100aac7cfb6cc864100aa7fa0c864100a9c48fb60c864100a97f20c8641004847affb6e024100487fb2e0241003ffb72e0241004a4797b6e602410049fb2e602410049b72a6024100490897aea60241003cc6f7b6e10241 0x404a6658432a0400928c047a46d33f654732b0404a133d657432a040379873c41b040438a93b81b0400a7a73b81b040434a93b41b040432a94b31b04043f331654731b04032f652731b040330642731b040330627531a040329657431a04032c627431a040325657421a040474321b80b040472321980b04033d731840b04046e321840b040339731810b0402f9652730b0402fa642730b0402f5651730b0402f6641730b0402f6621730b0402ef652710b0402f2627430a04036b617430a0402e9657420a0404222e7657320a0402ea627410a0402e3657310a0402e6627310a0402bf657210a0402ba376fedb9890402b8fecb9890402b6edcb9890402b5feda9890402b3feca9890402b1edca9890400899802ae3af369edba9890402ac3adecba9890402aa3abdcba989040279363fedb849040279edcb8490402a333fedb98490402a1ecb98490402a0dca984904027e37feba984904027c37dcba9849040335edb9749040379cba9749040267331edb8549040274375ba9854904027632dedb7549040274ecb7549040272ec97549040270cb9754904026e36bba9754904026cfe8754904026a235ed87549040268fc87549040266ec87549040370edc654904036e2f9edb654904036cecb654904036adca6549040368cba6549040366ec96549040364cb96549040362fe86549040221)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x1015dea56e12c1011e079a9d6e12c1011da5d6e12c101682996e12c1015fa596e12c1015f2596dd2c1015e996e5d281014f29ae1d281014ea5ae1d281014e296e1d281014da56e1d281015c196a5d281010e95b996a1d281015d15b19661d281011eba1ff8ec1011e361ff8ec1011db21ff8ec1013bfb6fe0ec1010a663fb4e81010853af6e3b0ec1010baa63b0ec1011b321fb0ec1013976e7a0ec10138f6dfa0ec1005e2e9fa0ec100fd52ff6e390ec1012f76df90ec101180fbf61f90ec1010fa1fb20e8100fd72636cec1005b2e9f20ec100fe2a6310ec1013dea5ee0ec1013d6a56e0ec1013cea52e0ec10058a9d2e0ec1013f9952e0ec1013b6a5ed0ec1013aea56d0ec1013e195260ec1013d99525cec100ed51ff6e38cac1011f76df8cac100ebf61f8cac100eb76138cac1004bf1b6e8a81014831b50ca81004aae9f20ac1012deea70cac1013eae710ca81013e2a710ca810048a9d2e0ac1012bea5eccac1012b6a52ccac1011fa5ae1ca81011f296e1ca81011ea56e1ca81011e292e1ca810128ea6e14a81003ca9ee10a81011fea6e0ca81003ba9ee0ca81012de5adcca81012d696dcca81012ce56dcca81012c596dcca81012e11cea6d0ca81012da9ad0ca81012d25ad0ca81012ca56d0ca810129d969cca81012819661ca810128d965cca81012a99650ca81012a1d610ca81 0x45a0029509010a542180429484201421730b040579dcbfe8b04057ddc9fe8b0405a1db9fe8b04057fcb9fe8b04057eca9fe8b04056d637edbfc8b04056bdbfec8a040578a9fec8a040576a9fdc8a040567dcbec8b04057162ddb9ec8b040570da9ec8b04056e66fba9ec8b040627edbf87b040625db9e87b040669ba9e87b040667ba9c87b040679edf876a040677caf876a040675dce876a0406735f9dbe876a040671cbe876a04066fdae876a04066dcae876a04066bbae876a040669d9e876a040667c9e876a040665b9e876a040621cbdb76a040661cbd876a04063fcad876a04063dc9d876a0405f9b9cb76a040639bac876a040637b9c876a0400d4f42a58ca01018cd7c97fea6e1da81009bf1b6e9681017b97eea6e1d681017b29ae1d681017aa5ae1d6810139f2e3f92c1016b7b6fe12c10138f2e3b52c1012fd6a76e3b12c101397263ad2c1012e761fad2c10168f6e7a12c1016876dfa12c1008dae9fa12c1012ef2636d2c1017c3197612c1017ba997612c1017b31975d2c1017aa9975d2c1008af176e928101799976a528101791976dd281017899769d281016c6ea7212c100882e9f212c1012c2dd7212c1016ead97212c1016e2997212c1016da597212c1016d1972e5281016c9972a5281016c1972dd281016b99729d281016b19725d281016a99721d281015e6a5ee12c1) (cond (Nat.blt j 7) 0x41d948c04a2eb97439057e72bfae68100be01a41a81a0eacc2fa5bb06652b42d0b30c3fae96011f0241b0bc01c03a91b81c8f6002f60fd5634e306b1f93241eb00ca64404329906014cd80c9831504201054210804329086011765a4ba4e32b04012e12c2ef66b4600cb965804185c0a94235217c181e3a10cba65804bbc1fe96e59281ca9d87b072e761ec1661a5b974a04025d0c41743980b050f88062005420204cb14990c281642980b04021cc0c10ca642805496992e0ec10296e50a81285b74e83b05394ba5b832a04ccd4890a60c28100aec36dd0a01c5db74a05d0a602c10c5420804027b43b1eba5b742a052f1d260ca8100d88acc3c83c0d99b6403f2e9014c394f0ca650805300ca65404ca0ac832950a011c6a032a5960106dcafdb9a07fa1d0e413fd0ab00b9652043f6d960100ce15b8aad0b912a017a212f0ef8fb194a602c1659832a056803294820106326bfe83209046e803330e356936f2c5c43a50958b89fcd84cf432a58a010fdb968065add4a8100cbc2fc61c846f37749794394c34e0ca652804e1a000ca964041e509ccec03e1d1413989fe10c424100ca97dc2e83f6e9a010fdba58043f2a5a013356223f71650fca658042a80361cd4146536d5bb20299482010a65218042a594a01527310a045cd3dcfec0210c4c1527431a04026f43e4be27127f3f85b8 0x107d06d217430a05981d660ca810a972180765f8cac1c6d975a0403a73e00a7532807ae94864113706b00a7526042a5d4a0106406bed9753904190194000c6524041c41a019800cba51804780029d44810c651080545d0c28101bdc6e90a44a4bc1ef09f1f801c13e89a89a09881cc32e98a0107176600a9622056c94dbae9d0e410610ed16d2750b2743981b07b65d0e410612032e94a011b600a9522043194820106352a430a054a60c681ba4e83b045013b88e13cae97a12c100e8435055d3fa0c42410b9749831a058a60c6810a7420804029d09010a7410807fa108241fe84109057232b65d681759842a0429d486011c29c8420121ca60c681c6d972a0403c03294901215430a04328842010c62108068ae106812ba01ad05dc399df4d4b71ff2394e16390f5e874319058c0150c42017578c8cc1b11ec32a54a0100ca954054a5cc681065210804319486010ca5218046b45c696e10a81d84fe3b04ab578406a916c32f0087431052ac500a9652047e0bf8c887e83fae9a0126146f0feb968051988989f828d06ed0a56220e600ca0ca8eedc0b20780790ca6518041e500914644830e600ca17f4c0b81ff1020e5241ec01646240782fc659830a049ad59c016232356a4ea26443e5286220762b2659742a05965c8681742831b04f2f5721830b0405f519412b6750db965806e5fa0ec1))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x142b0f81ba622fe4310907fad0c6417b109731080538cdddc9407a12644fc26876a6741b0062cd485cc2c14726b76a90a952180513a07e57e33ba007210105a9421b876b5ab710901d83c99ec18deb12ec077d42126037e3b47e11ac62a67000742100401d084812c021d05412a32ff2fd3b717112213212e5397ec2f334ecad964a04801ca5de0ff08ec5a994af5c5fc032e98814fe22e5364b800a9656046959a57a4bfde902a550a0162245689d88be8bd0bb82a5942011a60feb958051cd09df8d9f07429649832a04494315086014636a8c5d964a042a588601d96e32b0402307a70a96428042990860100a642407b6590e411a30c521080429884201c5d962a0428404e072e008743204fa80361d1411736602407621344790ba72d168060bd2b425230bd2b35670bb2c06f222472c060b92b05cc182a16700fdb8504ce5df09a41a9dd9dd095634caccaacaa46845fc2f1b8daf468cabdac403f29901060ca7d84b043f194a010b463a5bac6db95a0549d0c2811700a95208042b6e578cac1670007eceedd997ed1ed1e48dc2cdaec4e88852bcedc25d4ca01097520804025d4881753840b04290362d3a532b158a54c281010a14a10c2810ca6208069ae14a81007c5d89d90580c9d4c49eca849fc9dc2a82a5df88affa10c241fe8431904193a13f8ec1074310804f98f916d418cf347 0x42a0014c40813fd3f30975108059c001d484416a71c32a54201175009750204025d4801758310a048d71b61d68113301ec18bcdac5bc03ae114107d01eb8b85285ff9e855d43a0187477b23000feb850419295d9b99b19f99989d018f77f43f8063d032a4ca01060e05aca060c8d9725fad2c166000b843704416a2e13e7753841b04254c4201000261480146b0bb128214a1042814a3feb41090402b67f3776225062f05b3b5d0c6415f52f92f733d0feda680448c5876a7a1ec1529310a07176a52814786696f3529430a05d0e042c101fad1bcab91c51fc61641e400c9656057b432550a0133409db07818e119007e846c47c0087313058c09fb7194864100ca656053f18905fd94a606c17bf00a9650045ec7c72bfb668126fed973190466e66041a50ca64080468d926042814ab0701ad01191fd8cc6d974a043ac07b94ef0065213051bd184e525cee06c1a62b81b05498c42811b7a52b81b04036e94810feda58048f04178a6b974a045e03894990c681010d802990941271769928117e01eb09c90cc9983298ca01333331c5d874a046fc6905940315090117a6675eb1663250657a716f460478731980b05ce604281426310a05ab298ee06c101e9d0ac9a86d99e97e8cc0713a43d70277432c32a322506e45f84bc4fd29d0ed599fe4c81ac1b01485dbcd9d7e761ff92c15b227c063) (cond (Nat.blt j 11) 0x1c5d974a04aac8882f06db65fa0ec100cf94848d5a989c87f93d8881199e980060a93f8182b5ac33d061e96c49b04ec3d03b08b4cc4cbc1f81b1f00ba971048cd42700659080b3a97310905ba54f1581e8d1ccbbdcdddec18b43e13e3c5db94a0418ad1e7942b81b061d0c4241529431a0432a50a0146200cd5694182534193d5e95245262783096753e33bb3bd00dba620418a71e10a126a1e3529741a042850ef1b6a568100cb83505cdc68372cc4241741830b054a5042811fd4fb07e0001d484c1061dd3a0b33e330eb43109046e10f46e8032a0ca96480419312681320c9752804025d49011b4097210804eb99a0cd0cc050e0ed431090725f90ec1468629731a046ac0060fc6e13edca10c6811a9c6d872a0404e02ff4bf1ef2f3060ddefdbdd7ed5f59ec2c8186a4f063f26e0cb652804984ea0eb8eb16f8ef04e4036e5801165742981b043fb65a011068c4f10fcce5800d843705af1d811e1d4a0c6c117a13717b13817c00be05855d818636383a25f46f062a731a045bdcfdcf403610d41ca7d83b04518329d0a01060ed0890c6602c126501efdf80bc95988843c02a4b993065261235157b95c19b87a50a0183d3b017e6326ac13d37cca9d84b04cbc1862060e05803c418210ca7528049803cd2e50e60428173100bb92b88f418f4062d83fb5da017ad5a10f43401d4c4c1 0x1ca9d83b05f9803a9627063d1ba50cda94be02b0bb12fd0e59a519c2b42bc223a2293e70b423d7e37737fd1bf1e21f51e11be1e00189818f36e84327a0067dc8b8a8df8818f90b81a8063bc2e42d8be803a7567061dc19f60619c1fd8ec19af066806b80261508162e2dbb9ea10b001d50c4156800cb84505e89b996947521740b05486102c13c8a018a84fe22fdcb4309046ac32a486014b4219530a0400975218048b94e42e8037c062e54f4ac10f81d019a4064bc1836060f019eb37000987410418ee06398ac4191aeccbd08c8a032a546012019bf0f11c6748e8ad459de891991f08e5d0a0c2c17ef73f234c65d32b069974cac11bc0e4519420a043913a039805e52b82264230640620e30e2018a05f44c888de80037353406b065edaccfec880a9c183306789ef5eedee52a51ec1f818ec52b3b168890015084811f872e50842417a9700060f4183e531062b4dc17909fc5b849cd902c49803fd42200952108045954c8025509011202246ae3f62422656b62a252622e4762306f40178418a5060b59a5ba4260c42016f2090a8d27d2b75a90e80e900196252e4790097646041bc6d590a606c165a742a04190c420126723c2680149cd983e14a48d8192e07a33a2418266626e2141af175d0a81d74e83b05cb06e89fc2fc4b8abd6943807986c31765ca81001822061e90802a5d0a01)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x100cb324043f714a0137300cb52005486e02c1001a71532062f12b8196b65b832a065ae0ca8136e00cb96204a949943b80b041961dc9e84b048bba10c4241062f89065bcdb92888e8066b063e0fec18e9064e018e800dcba605bb999cca5bb19c802a60cc1062e4032a588133c0f032c1f6354811f83f725a01067fd2e54b529c192b5af065a91ff727a1ec13392a300e873507a1d0c24127f32a4a22a01352ac06188ab49f8a8c3f7196012a346f061cdcb55cc8650c2810730018bf062f96c8197a065e03fb716010fedc68043fb726010fedca805984bf07ac03f72d811b212d1a33be3e23e00fec968041f01a3a068e0195f8db9d9a4b897a8192317e0635ae2e5dca943905f2bf2a533500ca652045943fb1960134c323096ec6d06d45e46d8bf8ec80062d16a029c18ff1282e747d1712fd0087425061d084241feb973904eb86c4319086010a94218071bae52810fd96580428652e0ca81d97fe3b05f9018322a11f61f5015f81a2a7fb2fa07f07e13e1aa064c8182f2be2bd0019b357d0649dbf16ec1cc0261d0012b62f137b1090cb642807176d92812b72e40019af063d41bcb986916ccae047be2b7421830b0579a9ae10a81240a6b832a04ad4720006881fc5fbe5d2e0ec1061b32e760ec1a6b932a0592e4ca810ca621804ab88590c2812ae00eb1aa098d96a4ca812e6 0x1674480254848195c742a040065f01970661066912816710f9166332b0ad0767b4069b01901b9b9c193a7720ef55fd8299f0aa402a594601373289ba97258a810cdb8fd0d229007642104626f0019fb47c0076211041a7be872109043b8021d09c1964b83b04021908c12690019b36370a2962b81b041d801948441063d0fa8d92971d0a81e8742190405a7629067b8191d00196047019ba1adc192a4fc0760656e42374fe066066e53310b9cb9f99d88f3bf3be3bd5324e852000e8745041e432e58a010819e15c19a21671f23e03be073011b4196900b983304eed6894b970792ac01aed1ac03f72d010fdcba804ec8ec5cbd18dddc03f721013f0064b003ea59013ba0fa6528040065fc19356256264650730fdc628043718ca01069603f72960161cd1ae9ad9aa40372d94176f066a88a018fb06894032d888100cb6520538fb7210e414ec0fdc768055b42994ca0100c653104f32b20ea8ea4029949013a74b223106400c9622044066b019a6edc97490771fa12c1065ac90019b30a5a5c974a0480601332e00628cb8407aa5f75beedc743907b72dce4165c742a052bdd0ae06c101a9d9d818e94bb065e1e95c87b725ce411b24b012707d37e3a04c0063f50b5a9530fdca6805a807cd2e80372e1417394af6724a56fd7fd628621b80b047e49062ab72fa0ec1dc5e83b05972cca81) (cond (Nat.blt j 15) 0x5da9d2e7066fd38d2fc185373a1419a75fb2dd0e416a665b742a072dfa0ec13bc370013dd3e584683b042d7666402ea5801651f9aed6ec87439053c43fb2ea014bc68c6e92e861b9cad419b806b803fb1da0100b9633042a594e0100b6531041ab87e4061a3f72d4e415c5801e81a68a6c974a0470fb0e10dc9658052ec3fb2560106906e95b832a071d3a0ec1062d00068a13ad2b5ab8988186f1018bd0618511c19f92bd481d01a621a5a6cb74a05d0ee06c10019720dcb65807b2dcc6416700019e94e36a6069062dc183b2d80b6067ce972dd2812d62790138da91384de803fb70013f672f0dca658043ea5960146600a965404aa15ed5dcac4700ec873052912e83fb29601329721d281062b81832dcbe87b04d4303819e92706ae731b80b040067d99e92e403b21dc100e87330438c03b1cdc111aa4e981936064b8215ea10b82dc18e42a56e5012d52c6e5b0cac1063a0a8db8c00619c18614af42b0dcb9580400e10804b04ae6710b606f0667246f7060981b0546e115c95a8e9029508201424963b81b05598a81a8498c18fc00197d4ab4ad66e06306976b0b306c72100cba5205d3ff47e00cb65604285efc1a7706f66e0797230a027253927327446906085df42e0cd8c00cb96007b7258e4100c9653043f72560124032e540146552e0ec100a9624049cccc09063c8dd02a484201 0x108546f2819e40c006ba1ce17ed38cecd39c000ecb9504183b4c1a29061adaa41af0635ec97439045fd1ac772a2704e01393f83690018696a706ddfb2e55241632068a036e54a01ecb9749072e7a1ec1ecb9739041abf3f77243f84ba066e8fec0569068ec1b3972b56b0bb0aa061f555fb060d402e594c157200cb843041965063a418a97e10fecb9804182a724067c9a0dcb6280403b2e1417f400b86220418210b753280529402dd4881068b4aa0db42a5882013310dc962804372d4a0100dc84507723f92c162b530a058a10c681cb5e43b07f710c6412f4965c43b04194c4201014d5be01b27537061a41801afd0a70763ee0790b94a646b0786fa7a44bd077075061068854c54cc18961e64274ac7322f6413f41ec7064a418a7060a41f5cd25d2e0ac107312200b742505d2e0ca8113f00b76260419b306512a12b32296cb32a0406f25314f3067cc1cc780bc129908436a596010b23e7066e80372e58107e0690616b765b421a053e95dafec9a0403fa0d410fda65804197f4efcb4e32b04ace9772d281001a65134874eb3b050f61d38cac10669819a047e065e8372cca01074dc8fe3b05800cb83104006899488b0634a84716e5060313f0d4fe06418eb50e02c51e829819ac0710dcb94804bcc600b964104695b742a0592beecb643904aa404fd19e4a346c6e06c74f720ed1c431)))) (cond (Nat.blt j 24) (cond (Nat.blt j 20) (cond (Nat.blt j 18) (cond (Nat.blt j 17) 0x196c874a04006af018367a75e65357a947d6418f40f0129067e8197a00dc985041aef67b7b60f706cf0567f52e561dbfec9a05aa3b2590e413b57b64b37f2068dcecb25b8cac101e894d54d94dd4e006456a25c3ac03fb2d010fecb6804186006ca4f2070e8ec8431905e803015a15813f00060ac183d06c9818fb06cb81861069dd58418776adec84309041bb506b801994b018a046a5223ef068c94d8fc41a72b97c32b04000c87450403fb218100fec8404186f67dfc8743907f210c241fc84319041ab87755244623e7068981b33c87e32b04006080183206bec18b0069e96a95a0036e99010dba658053d919bf7210e4166b621b97c84b0436d94a010698d399cfd49c19736a3019b037fc060984141af5063a98e10524084f138018603bc581ba501da41ae30dcb96805fe8372e9a010608c1af20639d8d5716c061fdaf41b2206c90372e960106eb1706480197c068c15994e95a036d8ca0106aed1f82fdf0b400b96220484303371d3c85ac4065cb5e84b072d7a0ec13b33f84283fa3790002e5488152b731a04fc0298fd404b97280659829403af3e8cb7e84b041aeb01fdc1ae6062ed8a4b063d4963d06dfc1a311990e606c106bc43068f14b8eb0c9325fa12c1001828062e04a908c5f41aeb73b5fe4e506ac0ed93a3b25cc641004068b018267f206b8418b6061b9ab01af3422 0x15a4067b11909dcbe84b041b7806dcb6a7a12c1431b80b04df15fd9bd5f007ee06ca81afe17e16d0e45c89019200629818755a60669078c1b776b806ba08c148878402e604c17630a1468975b83b049881c326ee6b428e98606dfdac802e5d14146957d32043d943b81b065cae06c10b106db03725ca0122c01fa189cad8186e06b84197d063e419f973527653d5e516d0dc6528041b346a46a613e743b80b047d874b14ab2e5245b1cb484b4323191ccff19ec02994981001aff1b873906e801ba86e52837e653e7bb272067adcaf25fa0ec106b89b807b8186f1621665e8018852c52c95bd9dc3fb29a0115cb89bda81afb72ba1ec1ca9e87b04372a5a01001b6506dbc1b6d6a206af0186906abb29fa12c147042c5384300d0c8006cdc1b632265301ac53706db5ef50ae5ee0ca8167f4a943042e00186806cd5ee57e1d13706a881c594af17a56752f4bd06b7bb1324ae4c1ae25f206c1230730a60fd5ba2243d4b88955c84a8e005421604857b259064111399fc401908401069d43c0f901a6996c832a043c405f31a51a2520569267e84210904f865b210a81017c01b6f0a964180539401d904410a5410807a1d0424101eb01aef5eb7ae47627a37617a245bcef407ab5e85ea5396a413c0deec1978068e15903f04ec9631904eecdf807a95e853d53c06bc8853e067d81a3a5623ba0fa) (cond (Nat.blt j 19) 0x4183b5d8061acfc419fe7a4463060f5e06c90ca4ba58b8706ec81b3833a00b9733072e5cc641cb74219046c81a210ecb958076bb2e6811f13fe06fc89001bb1060d01835674063919c98d114818653eb067e1df90f4021cc541060d9777b060ac5914e0f84ff0fec806acc020c40c100871030418a24750d3f4b1edcb96319046fc0062fcfdc1af9068af2dd0c64106fae976dd281727067dc67f56691bc00182c06ea418bc66a3f4060f4f8c19f0060bc906bd994ae06c11be1a500653130461b966606ae8400543130721d0c64106f95c880060a199d3ccc86952e0ec11ef1b84383fb001ba20609598c18266651b800653240402594c41060d0ee819e776d42c06099bfc6fe54ae06c106efd19a976d928153d3e7cb6420904ca72dcc42414313ea964b73b0407fe06ce41b3863d062b4bb1030b06fa018a45b5066cc1af74402ea04c114ed8182d652a81b04ef95bc4b14bc19e93bf0ae3e0062a01b730dca62804ea05c0f8c0372948101fe41b346382c6061fc1af2064a87b419ae1d6c018b0068a8b9c1b605a7064901c3e6fa6e876edcbe86b05afc7a8ce818f710a995b57d45f5206d95ad45bd32284e34bd2f717e73f4e63350da9528050b4e907f4e8db90036e980101fd0700fedc40418ab6bd46e06494187a06bb4806df019a900fedc6056a81a2406e95ae0806da81af04703b6 0x41bfb17b0db932805a813c458990da6528058d1aad0d91c2e4f106c1b93c81b06976e5281edc810906e5320ec1433434070d540d95c006ff9b8418a10b40a5647069bda858c10e01a697f706995e8c18a606cc55b41e81c34184e8f941a819734cf9c1bf906fcd3a01967767d97ec4b044e90914543a65b43b05562c06f95600187e2a31a7c87531905b8c06bc77e76c068f1bb1080644186c063dc5ec006fe01ba8061edaed8a90c81a637f1068fc1be3073941965098532805df0fed306df01ba27ba66a06ca0187f00c8531055c55955901c2c1c9f8689d9dafffb14c641068e1ba0ff0ff4021d04c13018f2538410a045d418660975308055bae5fb16c101acc1bef622007653106596e0ec1a65b83b044a55a57f72e5d0641b97ec4b07fb10c641fec4109061d710ec1527410a041bb00018696a7061a81b7606f981f0198186c069a4187a067420068c41a2d7b34721c1a3706bdcfa803fb214106dc18e18d00321ccc1572fec73190420708d4c9d814c407bb22156a470b9ec76a0400618c1be006ef5a8c18f30619018743fa0689c18660600670766630ff281c6906ee41b3d06cec18e8069dc19fb62f4363fd066bffb20c6415395b90f51bc67c0ecba58047006543105bb64c83b047c436d90a010629d0cd0cad8f206c1fec810904006ccc19f306fe149d5d1398006edc183a678)) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x101ca01bf63c3b03ec19674e41e714036e11410699dcdc1c7208431080419a007a06af01bbe062dae5f10ec117e01c9018e4065d0b4e007c673074a83a03dc1c6d7ae7b453f17d43943a0a75108050ec606eef2e5c8641b97c83b04267166e7af3ee17b46e068841a293b606efc281abc006ee019b243b53e1b2060a32e550e4106a8d6ad9c006fe062f9ea14e41c670a73108059b01ba7067cdaa418333b207607c5a906086dd720ec10074313054b45d41c6a7a9733668119ac06fa070dc1c99a42f81ba40ed0e847106a881830141aee069c819746a6071941a26073068ebfb210e4106f8c1aa776b6b96ad16f070bdeb52b16954ad591cbc1c6a071a01c3e7697311730709436dd4a017a6b73c81b0599154fa429001c336f606e66546d069f8182c071cdee01cfc0ba0e90e406eb9c06a91606f80d1418f7b973109041af1edc8409041c2c7a477a6ac16d0719c5bae57212c13bc7a11a53bd3526b7411f006f2062c83942d81a99841baa06fe81cfc065f190e1481bbcfdc85390434f81cad86e8216a07a070a5aa45adbdddfd0d81a7101e81be01a70435001c2c06de4032e5c41465069c819a2b97c85b041c25166973c41b05101bac1c280709dba42f82e51881ba32c1bb5edc8319042b81890069e1aa98e41a72060801c67069b9eb190a8682fc58cfb81cee5720ec13ef074801c21 0x1068841a230e00a00725818291f2075fc18210738818274661f34e609c9c1c3716406a858a0006a90281cc07b418360019377770679c3bdb981d7d16a13b071fc1da1067fc1a210be07e07051ffc1ce0069b5c8c18ad0f007f073d17f55b83588420133d00d65240418234621ef4e23df94e7e15e352a731a0769fa0ec15e45e900193377206788de45d819bd00eca4405083fb10864100ca423041dad0dca32804183006fe003210cc100ca43104187200cb43104c4403b2110152a431a04187f0e20dba528041ce5ba5c84b0478418f553e5ed3a35782f90c1b3b6fb0b97428059841cb56b877e06f001bfd1f70615f4001c32072841924781b6006b901aa4774531840b0402150c415f8072b4e3419e4066f06f0c071e97c419f61f4569186ed646009a6b4571071a14e55b17a19062b0310f9003d0062aee5710ec1063b836e486010a95318054d5d88f815a00066b5cf4d905841be77650689ce2959c372e4a01293d8b062a2dd710ec1063ae596d0ec1063529216530a0418352b792b731a0400669dcdc1ca2066c41bef00fec450403fb10c133c13921cf5d4a106c117f10c42414eddb4310906a5f10ec1060ac18e156f520126064980071b5cc17988064a65ae14a814fe001d23071e419a806f9819b01a81a70db9628049009862207b10c4241fec4309054a10c6811ee5af538520) (cond (Nat.blt j 23) 0x17221a4475009742206a5fb0ec1062ed3401bb75514a5071f529889c9943840065cc1c6a65184fb91c90fc9902d03818e0dd721d0c241071ec0065c419707b0104a1bfc68c5d01cb8076e81a38068e83dc2dc2a41b41860073e41872070e90fc1ba406ca01aa673c0b800ec84704182136176f7632250618c18234b426922c0996aa073f9c85f9c2e001270669c562612d6241018a46b600196d7ad1256fc1a0171072d41db7068d41a370f40b40a606a060f41cf6061bd006698222a0a12677391260b56e306085db488c0065b4196c7ac17f1701246fb072d01db6068d01a360f30b30a5069073d4186e070d90ed2a8406c901aa273806ac18904942d04adb8988add320ec176b221060fdffd2c0995acd8adcc681062800065a5ea4196a0b04a717c438685b4485be01cb1076cc1a31068cc3c02881981839222073c8186b076bc1c33178177071842f029510a943fb25ce4100ec43505bd18a5d068100ec94407fb0c4241874c31b04032508c1071b036e50a011f5edc830906e530c6c10ad47123147200193f064f9df85885c45b43d9bb41ca6076a01a26068a03942941ddb060b87d403b2d10142c38032d08c1076e09e01da2060902a54ca011f4060956d81ce4060f4a072141c330609c3362227572cb9743905880ed90e81f109c8b00064e5de419e913d0f16e816c072841da3 0x1fe8421904fc0a0728a5d320ec10019ab77606b801b623c6f5ae9d813bdbddbb41810a60c68116801f9819a97e807494d1f206af86eddd01af430a16106be85a402550c41063f41aff5b13696fe321201e2c53e0c1beb6e60818a16bd6fd5b37a777b6e06f5067f819e26ed11ba9cf400669c6e5dc84fcb73a33873b22673c067bc1cf00dbf1e980066981abb063ec6e1dc44f81af1286d0681ba9ce9cec19b809e95bec7f80074841a3e074bddc03b059c59bfb20c2416e242d067cadb210a810db6218040073f419a11b3139141b6413f63617b1623ec7347357a0736163070c807bf068bd1d19ac010c408106d8818f41f26751792312397b8001a2c068b46c1da44d81ae9068dc1d2806cd41bb1086ac1b795ef7f3074893ac1e2c66d066818a038c1b6b7714a2071dc58c187b068908e08c1edc07bc065f06bc6804d01ce472b07798187e069981a641230e30b507907494186c2350f210c42413e04a4074b88c01c7306ebdfc53a41d2000197a7ba065ec5f84c9ca46b41ce2077901a62069904843842cc1dc186a2330748c187c077811a46a0b071c82b818660623a17272666b6256c52e02e8467cc87420907f20c4241071f80065ddedc5ec4bdc986a81cbf077841a3f069843f82f82c01d01867230201c6f0618df263782acdf86941dbd061e41d20196b924b50ea65280403aa5901))) (cond (Nat.blt j 28) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x41a26642b81b05e996dbfadcc6411f1075a76a7adec15b90019f0060bc8886a021fe1fd06b95d941833063c57e1bd018eb3770639d8840060b08841b607ba1a7081ce87227e206ac818f0764076840067b81aa7075e01b6d2207b913506ce41ba50721fb069d15062eca9df94187d063ac26fd6bd5324e6001a7c06a981d771ff7b81341fa069cc1b6c5018ba2a6061f01d7d070801b387e4063a9c9c187a075cc1b2206e90c53178029d08810dba428045068749830a051cc869d0281bac842a04d001a7672e9320ec1072ec8690c281edc9439049bac942a040067881a7106fd41a20069ec1d6c1f47ad1291ef069a01b612418af27b061c41d7206cb5ee418bf061bc1988ac1af7065063079b01ceb17a46038025d09c172e721980b041e66dc83209041be6fec82190530658c1cb300a721204a0dba21806eb24ca8101fdc19ba069a419b97f97888c1aef1ec7a506c95d1e706981b0728c1a3e17206cac1bed5e126c3be76707f7f3066f05e52075d818b36ef72f7b97ad074bdbc96b1bcc1b31077d90067e0a438009642705886602c15c2071e5cc9c94de419f20019b9076a41a63072a01a3d06bb29d320ec12c29d08601072a9c881bbc063a3727a0ec165b932a06db24ca8132b0019b306f91bac1a6a074ec78ddf03e05a46f819e3421980b0596e50a813282d188e36db250a81437 0x42069bd398d859840068c82d9d85f9d18a975d0a815305f95be00186f7be068c81e2d074dc184182f262073dc03fb2d4123c073e01be4061733061981d7c33f66009c00186d075c41a2e2601e67d063f3f10b23af62c33e508ec182b4a97e2081cf7070fc1b3f341a6a3a1076941c355bb4655f638f001deb061b01d70068b58f8fc08fc795e4d2a1f842c4eb98acf067d18d402e551414a627d27e00a964404cec8e01828060a81b76074d08e7fb2dce411f55f22292cf060cce1d92e0ca8164c832a041c6b064d4d914e5ca81c2b072ec2a50420194b721a06dd30cac1066803001a240618d8b41a7c3a562c066070ac2e4193995db74a04006185be08d08bddd41aae3a10a63a36207ff501cf9070cc1b33068f8c375069c01c2943939932cca8132977192810608d7a000758819ff060f98c0f89bd48c48b1dc81aab37e45c8c182c32f15ff81cf600db952047a0eb18a03fb65601070b01b2c06ec0e881826075a8a068e51e1ec6976592815e47ff5a9075cc6069a98a8743c201c23433001d26074ec19fb060e9fe803b61cc1301cf122c22700875450418fa063e0183c76c3296fd62106a9418f00609818f437862a6231e33a7070a01b2806eb0df81d66181a35072a9eb69761d2815e07fb5a5075be5cee02c10699589436988601436a6cb32a041bfc42c0019f4181ceb0787237a9) (cond (Nat.blt j 27) 0x4fd88cc1a2f7c0062981a674527f5069a43acfa19941e5dacddd9c09e5dd9ff01ae7101bfa098bc8c81834062881bb2001a6606bd41ce57f962d064fc500b8314048fc8cdcc01ae1236001af30699018a10628c3a1fe5fdd9b41ae477338f7f2069981abc3e566273a2f60767683742763f6281d650618c606ebc1d6d061fc187d3f206a2fe068adb22f62c5f02630726750dea10b02981c6b077e83e41979a6db74a040076f81c25065bd7e1d8c1abe7ae0fe06f9edcb0c6c1a5db72a040076ec187e068fc1d6a06bb85066079996c838dfd1fc99a01abf76e7ed06985cd01bbe07176336f27107598182c627626068a5d872a05cc321d08641235141ab3375d3b0ec10f8235141bff001db7061e81a3b06ba82fdfc1fb99901abb76a7e9068f5cc01bba06d73f36b26d06c075881828623622064d019f072d725429874ec3b061cb0c6c106abc3d48c90a0c428106fec0061d827e5068e49a499018203bc06800187572c2682637a906b88ed5f901a3806873a3663a3074b42e89901e33073fc1d3d0719c1b677ed06fac19d39018351cff87d81dec3ac2713ad721101c3d6eb4763626645354e962b831a05789faa976d8a815fc001d3e061c8994981f841a35078c01d3a0647297a606afcec81941d2a073f01b644e173710fec1de93a347d3a407190ea49b9a078e96981be836352f46a 0x10a96108041a2696b821a0400bd076884bc806df15b83078f41aad33f060e02070a81e3506a981b6c063c0d90006ce4c07bbcaf01e32065c419771f1156d81877636001e2506ce02ec62c1eee076804b4aeddf81c28065c04081836065d96d4d898d45c41876001e240ba281bb100db962057b01eec77c07098196e00da9540403b6a4411296a3075f05ac0372e4c106694ad81a7b069e5e8c78f2e5cc24107590c89ff4c1ff073a81be2066c836e546017a456933b07294196f329b94c32b05e855ac29944201001b2e062f018be0b11232b1420060b4ebde8d9f41aa106a0696586676662ae5b20ec1074fc26ac42a4be074d419ab001df9078ec18bc062e1dc81c20462c872109043074b5ab41973cb96439044a94b80069e8182e098421804197246002e570cac13ea074b819a4001a76062d41df2401801824069e1dac1bf50fa3f767467e4372a8424065c47141d7d00c873504bf81d36c84210904f9c1aae066861d30cac1071d80069c81dee062c4c743d8fcd9c1c420068e4032dcd41074b01a287ff069cdd981bf095b842a059e0196b2a23a00a2774258e10c49f41bbb228063075e6592ccac1093a93e0ec03b04900069b818ad060881aa80064212059ec326006912207493723b0ec10019a0072d01d2a37f06ad52ac1cfe0a95108041cad06795db256dc868100183506ecc18a3)) (cond (Nat.blt j 30) (cond (Nat.blt j 29) 0x419333a7001f21064b01bc0261948117007cd41bb5098521804021949c10c1d256d886102c16f7001e2345ac01f7406a067a43e81dbf16c2fa2f62f5079c019b73a0073e41bf9061fd2f0cb91b4306188cbc1aa77b81418750668419a5081de506795cf95d9cf1ce14a8be01e6e0019ac674079e4196e1cc881a32535001e21064943e01a019b51f92f82f337e073dc02e600c112e39ab419e606fd81dbc07dc45a4bcc187c32b063a03c11a81b21079b41da407689de53f03c4d7b50d65218041871065f419a1181e3b066a59c41e76065ac1a312ffb74f83b041a2e0668b72bedec15303250da921806a72cca8100bc4bb01cf006bec1bf021a9c3c41db60689ae5fe0ec1076f41dbb066efb2bee6c12ed56b076b01e63079b69f2cca814feda7e84b05cbc369c860101b0eb076c0bacb981abb06ac159c1a20076e019b606d950e00077cda0ea076bcba8b94e101aba0096525041aae2019a644dbd7f01be84ab565068b01831079cc1d76a5d974a056dc0063d01b642c1f615c19b607be839c1dac1392e72e32e200652120418616e207bd45078f019a3065ec19a136c0ecb96805ac4e5bf06f90186a0a563f2f9da5e84b058fdd981e29075c54b90976bae5681001dbd078b018ef2e22bd1e9073ac1c2f06d9c18ff06bc9e94da06e93c01a7f067a41d2500fe435041b23218430a041d61 0x107880700dcb3304aa5cb32a04059939c065cd8741b70060a91901bbc1c18380629c03729881061a41eaa13d06e85d857955cc9077c01a3c01540c59406cc9a49b06cd17801f75068841aa707c06ca418ac060c4fa95cc1ef607bb8be41a79076b400000fc1071c81e2e068b83b725a0106ee325f60ec10eda658054e43b729601cadb96a043060ec1b68175077a56f81a35a6db32a04025162153a061a43a000cc067d000d1072940241dfe00907ab80201e6000b98430401c1e3e4f7009078f4cd40241e3c7402418e100806e8401c1bb3006070a80141c65004072a000c1cab00207498032a080078c81af707cacc90c945ec4a41dee07907ce8c141826062b1f9818aa06be41aee06bd0af81c760679843af070a018e0062b81cacfdcb739053a9e5a4127329061c1fd57b41cfd526068ad1b0ba436990a016bd063e0006bd01d85e027e306bac1af60608c19f5126077acc986e88cdfcdfd42e0ac81dfb001932075125077a9c6bb1c1c06071c8506ba81ae8b97cb3b048c41dad076cc186c074e41c31070adfd0eac1def00da9640419be06a80369946017f0001e6b0c2071b84841b186b7071067c01de617332130187c066f0ea06dc1df6062f01ec1dec065d81db0066d01c6a07a845f94f4f069d81aae0769819fc001f22172120077941bbf5b106b0700c1e7806bac1ae906ebc187b) (cond (Nat.blt j 31) 0x106f061d818f34b0062901c28073590069dd5a1467f062d9339da8307384197106d941b63f8743090419347ad632002801e028c29819bd0a20a707be818f162c67d062d0365d0a0107ccc18734ad070941c1e981bf5062843aa5960107b9c4e802dd0c413b6073c02064c18b847a90615bb601e385c007407e07b0a3628679062f9422f0798c1aaa7b71e8106d1400a0066dd086e02c162a96db42a05e900079062e55881df0c74d83b04007a07cf874319053a41963062e40066b819b006b0780760755233e27a20064311041ba273307b9c206298da43001e01dc1dfa4f5065801eba001dd0a1489e062001d01c41d95f41a64535f874219041f22064f44a8006da81b419a806dac1c019aa07406f68186f4b7072e8d9cda01ab4639061e818ff76960197e3c1ebc116ad2f9de53e43fdb00dcb6304589ea5cb64a04006a066941b6806d06906307b9019a7070071061dd5065ec1ba4063f18d8186c4b4072dddc41be0fc83209041e240f300f84350403e1cd41069b81e6e066c01936ed9f87b0436d0860107ab8921dc41bb157900b642704d84c101f2a078affb720241b73c80b0400683c196e4e972d8a8101f06cf41897065065f0184198c061b0a065c01b79063c58ac186106cfd7acc9059c1bab76b57d077e81a6696db32a043b659601fed973907b7f2e6810a4cb7f83b0436948601 (cond (Nat.blt j 32) 0x1069c981a5d2ccac106da41ab90699c18f2069dc1b6d0094212059ec1b7a079e01dc1ae46ea76cca810eda9680400e006ee01ee7067dc2ec2c42f03859065981aa74700a85ed4446a6065941a6d4c18e706fd025d086012237b9069f1fd8707ad01b78070fc1e7407a881ae0a7db32a040067d01ee40b50b70ad0b80ae0bd0be58196306a911b57a8e0a52060a18df06fcc898d1ccb432e50a0107d981f6447f069e41a6907acc1eb13c1c3c7f3723079fc1f3a00b9431057d41d280609e9f6d0a810ca72180400b9067bc1ebf0b30a80aa0b70a944193e069fd1a179490a0061fc507d88f941a7507c9c1eaf060b5dcc19613e607cd9bfcb06994193c064fc2002e02a82dcf80193407cb419fa0019ed0b50b7064f01aaf5be0630669c197f0ed6528041a36002a82b82bc2d419eb0a50a60b00b134187b63a064e81ff1069ed1901f17b41f7257612c12be069c81b2006ab1aa9906bc8187675ba018797e1061de9b254a810638050029c2ac2c819e80ac07ae028828c2c42a42b82b58dc1af6281937069e11856f8037210c10782bb07fb41a6f06bf41aa94988c7c5a9c369d0a01103061b01826064d01a3c0edca680418bc069859981af15f4002b42b873e0065d818ec002a01f200ad06dbc1b63073e41e61a9db42a05f0eda95807b6be1ec1001e82882902942a419bf07dc01ba262e 0x10030819c00d600311c0020c1c340031c1c01a019dd384bc1843c01c6e06b002182b8007207e8c1a428a110f07fb0b983a02d9e06807d8cc068c41bdc065064392401a99650c681519430a046e4007eb8191cd8e29a79d060070e52067a018ad0649818ab00308007f060dc82818ab06b41c0019d406d38207eac1b314cb067841ca26d20657d00028b20664c1be2301c9006d09e14f6c1901ca1001901941ac1b33070a57e45bfe1c8424106ae82004e41a21001cc1a6a001c84a1388007137a004bc1af1004b81af8004901b8da4006d3a7004b01b6f004841b0012012a46d004a5994012853000484197d004a83f08b00129070f40129072a007c4a1c003e0188b9000fe4a9003f41ded003f03d92a400fb0789400fa079a800f30f94a501a4b0003e018fa001a34525003b01871003d4ac80068c41823003cc5c00068bdff800eb177001bee063f40068b018e30039419400e600c843504007cb16b0006fa1ad8007e941a260eb2c3a43c070e85ac009721205fd0b9d89ae720ca81063a7fb720e4106b941eedfc8742904006f8838c307cf83ac1f33063c4286e6b007c079fc1ec9dc1f81bb9066cc3fc1a6b00407ea40102e8032e5d410020e013b003801eec0b606ef43942dc38c3883841f390e6067f1e065ac1aac4750ad5f25896ab063b018ad0fa065a81bf9))))))

theorem ok : empty (outer blk 33 700 34 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_case2Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 33 700 34 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v567 : CC8.value h 567 = h 2 3 7 := CC8.value_turn h 2 3 7
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1931 : CC8.value h 1931 = h 7 8 11 := CC8.value_turn h 7 8 11
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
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
        exists_eq_left, v567]
      cases h 2 3 7 <;> cases h 7 8 11 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1931]
      cases h 2 3 7 <;> cases h 7 8 11 <;> decide
    · revert c5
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


theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 :=
  OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.main OMACombCase1.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_case1Proof OMACombCase2.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_case2Proof
